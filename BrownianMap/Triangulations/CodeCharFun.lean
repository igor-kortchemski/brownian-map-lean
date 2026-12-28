/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.CodeContour
public import BrownianMap.Triangulations.LabelCharFun
import BGW.ContinuumTrees.ContourCoding
import BrownianMap.Triangulations.CodedTable
import BrownianMap.Triangulations.ContourDistance
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BrownianMap.Limits.DistanceCompactness
import all BrownianMap.Snake.LabelConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Characteristic functions of the rescaled labels

The joint characteristic function of the rescaled labels, tested against a bounded continuous
function of the rescaled contour, converges to that of the Gaussian vector coded by the Brownian
excursion.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal BoundedContinuousFunction

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

/-! ### Tree-contour facts -/

private lemma contourMin_comm (t : PlaneTree) (i j : ℕ) :
    contourMin t i j = contourMin t j i := by
  simp only [contourMin, min_comm, max_comm]

/-- The depth of the LCA is the number of common nonempty prefixes. -/
private lemma lca_length_eq_sum_indicator (u v : List ℕ) :
    (lca u v).length =
      ∑ k ∈ Finset.range (min u.length v.length),
        if u.take (k + 1) = v.take (k + 1) then 1 else 0 := by
  let L := (lca u v).length
  have hLle : L ≤ min u.length v.length := by
    have hu := (lca_prefix_left u v).length_le
    have hv := (lca_prefix_right u v).length_le
    omega
  have hu_take : lca u v = u.take L := List.prefix_iff_eq_take.mp (lca_prefix_left u v)
  have hv_take : lca u v = v.take L := List.prefix_iff_eq_take.mp (lca_prefix_right u v)
  have hterm : ∀ k ∈ Finset.range (min u.length v.length),
      (if u.take (k + 1) = v.take (k + 1) then (1 : ℕ) else 0) =
        if k < L then 1 else 0 := by
    intro k hk
    have hk_lt : k < min u.length v.length := Finset.mem_range.mp hk
    by_cases hkL : k < L
    · simp only [hkL, ↓reduceIte]
      have hle : k + 1 ≤ L := by omega
      have h1 : u.take (k + 1) = (lca u v).take (k + 1) := by
        rw [hu_take, List.take_take, min_eq_left hle]
      have h2 : v.take (k + 1) = (lca u v).take (k + 1) := by
        rw [hv_take, List.take_take, min_eq_left hle]
      rw [h1, h2]
      simp
    · simp only [show ¬ k < L from hkL, ↓reduceIte]
      have hne : u.take (k + 1) ≠ v.take (k + 1) := by
        intro heq
        let w := u.take (k + 1)
        have hwlen : w.length = k + 1 := by
          dsimp [w]
          rw [List.length_take]
          have : k + 1 ≤ u.length := by omega
          exact min_eq_left this
        have hwu : w <+: u := List.take_prefix _ _
        have hwv : w <+: v := by
          rw [show w = v.take (k + 1) from heq]
          exact List.take_prefix _ _
        have hwl : w <+: lca u v := (prefix_lca_iff w u v).mpr ⟨hwu, hwv⟩
        have : w.length ≤ L := hwl.length_le
        omega
      simp [hne]
  rw [Finset.sum_congr rfl hterm]
  have hsum : ∑ k ∈ Finset.range (min u.length v.length),
      (if k < L then (1 : ℕ) else 0) =
      ((Finset.range (min u.length v.length)).filter (fun k => k < L)).card := by
    rw [Finset.card_filter]
  rw [hsum]
  have hfilter : (Finset.range (min u.length v.length)).filter (fun k => k < L) =
      Finset.range L := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilter, Finset.card_range]

/-- A quadratic form with a kernel of equal values is nonnegative. -/
private lemma sum_sq_nonneg_of_fun {p : ℕ} {β : Type*} [DecidableEq β]
    (a : Fin p → ℝ) (f : Fin p → β) :
    0 ≤ ∑ i, ∑ j, a i * a j * (if f i = f j then (1 : ℝ) else 0) := by
  classical
  let S : β → Finset (Fin p) := fun b => Finset.univ.filter (fun i => f i = b)
  have hinner : ∀ i, ∑ j, a j * (if f i = f j then (1 : ℝ) else 0) =
      ∑ j ∈ S (f i), a j := by
    intro i
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : f j = f i
    · simp [h]
    · have h' : f i ≠ f j := fun hh => h hh.symm
      simp [h, h']
  calc ∑ i, ∑ j, a i * a j * (if f i = f j then (1 : ℝ) else 0)
      = ∑ i, a i * ∑ j, a j * (if f i = f j then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ = ∑ i, a i * ∑ j ∈ S (f i), a j := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hinner i]
    _ = ∑ b ∈ Finset.univ.image f,
          ∑ i ∈ S b, a i * ∑ j ∈ S (f i), a j := by
          rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
            (t := Finset.univ.image f) (g := f)
            (fun i _ => Finset.mem_image_of_mem f (Finset.mem_univ i))
            (f := fun i => a i * ∑ j ∈ S (f i), a j)]
    _ = ∑ b ∈ Finset.univ.image f,
          ∑ i ∈ S b, a i * ∑ j ∈ S b, a j := by
          apply Finset.sum_congr rfl
          intro b _
          apply Finset.sum_congr rfl
          intro i hi
          have hf : f i = b := (Finset.mem_filter.mp hi).2
          rw [hf]
    _ = ∑ b ∈ Finset.univ.image f, (∑ i ∈ S b, a i) ^ 2 := by
          apply Finset.sum_congr rfl
          intro b _
          rw [sq, Finset.sum_mul]
    _ ≥ 0 := Finset.sum_nonneg fun b _ => sq_nonneg _

/-- Inside one grid cell, the polygonal contour varies by at most the step size one. -/
private lemma abs_contourFunction_sub_le_one_in_cell {t : PlaneTree} {i : ℕ}
    (hi : i < 2 * (t.size - 1)) {s r : I}
    (hs0 : (i : ℝ) ≤ ((2 * (t.size - 1) : ℕ) : ℝ) * (s : ℝ))
    (hs1 : ((2 * (t.size - 1) : ℕ) : ℝ) * (s : ℝ) ≤ (i : ℝ) + 1)
    (hr0 : (i : ℝ) ≤ ((2 * (t.size - 1) : ℕ) : ℝ) * (r : ℝ))
    (hr1 : ((2 * (t.size - 1) : ℕ) : ℝ) * (r : ℝ) ≤ (i : ℝ) + 1) :
    |t.contourFunction s - t.contourFunction r| ≤ 1 := by
  have hlen : t.contour.length = 2 * (t.size - 1) + 1 := PlaneTree.length_contour t
  have hN : ((t.contour.length - 1 : ℕ) : ℝ) = ((2 * (t.size - 1) : ℕ) : ℝ) := by
    rw [hlen]
    norm_num
  have hs0' : (i : ℝ) ≤ ((t.contour.length - 1 : ℕ) : ℝ) * (s : ℝ) := by rwa [hN]
  have hs1' : ((t.contour.length - 1 : ℕ) : ℝ) * (s : ℝ) ≤ (i : ℝ) + 1 := by rwa [hN]
  have hr0' : (i : ℝ) ≤ ((t.contour.length - 1 : ℕ) : ℝ) * (r : ℝ) := by rwa [hN]
  have hr1' : ((t.contour.length - 1 : ℕ) : ℝ) * (r : ℝ) ≤ (i : ℝ) + 1 := by rwa [hN]
  have hseg_s := PlaneTree.contourFunction_on_segment t i s (by omega) hs0' hs1'
  have hseg_r := PlaneTree.contourFunction_on_segment t i r (by omega) hr0' hr1'
  dsimp only at hseg_s hseg_r
  have hci : (t.contour[i]'(by omega) : ℝ) = (t.contourAt i : ℝ) := by
    rw [PlaneTree.contourAt]
    exact congrArg (fun x : ℕ => (x : ℝ))
      (List.getD_eq_getElem t.contour 0 (by omega)).symm
  have hci1 : (t.contour[i + 1]'(by omega) : ℝ) = (t.contourAt (i + 1) : ℝ) := by
    rw [PlaneTree.contourAt]
    exact congrArg (fun x : ℕ => (x : ℝ))
      (List.getD_eq_getElem t.contour 0 (by omega)).symm
  rw [hci, hci1] at hseg_s hseg_r
  rw [hN] at hseg_s hseg_r
  set θs : ℝ := ((2 * (t.size - 1) : ℕ) : ℝ) * (s : ℝ) - i
  set θr : ℝ := ((2 * (t.size - 1) : ℕ) : ℝ) * (r : ℝ) - i
  have hθs0 : 0 ≤ θs := by dsimp [θs]; linarith
  have hθs1 : θs ≤ 1 := by dsimp [θs]; linarith
  have hθr0 : 0 ≤ θr := by dsimp [θr]; linarith
  have hθr1 : θr ≤ 1 := by dsimp [θr]; linarith
  have hdiff : t.contourFunction s - t.contourFunction r =
      (θs - θr) * ((t.contourAt (i + 1) : ℝ) - (t.contourAt i : ℝ)) := by
    rw [hseg_s, hseg_r]
    dsimp [θs, θr]
    ring
  rw [hdiff, abs_mul]
  have hstep : |(t.contourAt (i + 1) : ℝ) - (t.contourAt i : ℝ)| = 1 := by
    have hZ := abs_contourAt_succ_sub t hi
    exact_mod_cast hZ
  rw [hstep, mul_one]
  rw [abs_le]
  constructor <;> linarith

/-- The continuous interval minimum at grid visits is the discrete contour minimum. -/
private lemma intervalMin_contourFunction_contourTime (t : PlaneTree) {i j : ℕ}
    (hi : i ≤ 2 * (t.size - 1)) (hj : j ≤ 2 * (t.size - 1)) :
    Coding.intervalMin t.contourFunction
      (t.contourTime ⟨i, by rw [PlaneTree.length_contour]; omega⟩)
      (t.contourTime ⟨j, by rw [PlaneTree.length_contour]; omega⟩) =
      (contourMin t i j : ℝ) := by
  have hai := getElem?_vertexContour_contourVertex t hi
  have haj := getElem?_vertexContour_contourVertex t hj
  rw [BGW.ContinuumTrees.ContourCoding.intervalMin_contourTime_of_vertices (t := t) _ _ hai haj,
    ← contourMin_eq_lca_length t hi hj]

private lemma contour_length_sub_one_decorated {n : ℕ} (T : DecoratedTree (n + 2)) :
    T.tree.contour.length - 1 = 2 * (n + 1) := by
  rw [PlaneTree.length_contour, T.size_eq]
  omega

/-- The last grid time at or before `s` on the grid of mesh `1 / (2 * (n + 1))`. -/
private noncomputable def contourFloor {n : ℕ} (T : DecoratedTree (n + 2)) (s : I) : I :=
  T.tree.contourTime ⟨⌊((2 * (n + 1) : ℕ) : ℝ) * (s : ℝ)⌋₊, by
    rw [PlaneTree.length_contour, T.size_eq]
    have hle : ((2 * (n + 1) : ℕ) : ℝ) * (s : ℝ) ≤ ((2 * (n + 1) : ℕ) : ℝ) := by
      calc ((2 * (n + 1) : ℕ) : ℝ) * (s : ℝ)
          ≤ ((2 * (n + 1) : ℕ) : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left s.2.2 (Nat.cast_nonneg _)
        _ = ((2 * (n + 1) : ℕ) : ℝ) := mul_one _
    have h := Nat.floor_le_of_le hle
    omega⟩

private lemma mul_contourFloor {n : ℕ} (T : DecoratedTree (n + 2)) (s : I) :
    ((2 * (n + 1) : ℕ) : ℝ) * (contourFloor T s : ℝ) =
      (⌊((2 * (n + 1) : ℕ) : ℝ) * (s : ℝ)⌋₊ : ℝ) := by
  have h := PlaneTree.duration_mul_contourTime T.tree
    ⟨⌊((2 * (n + 1) : ℕ) : ℝ) * (s : ℝ)⌋₊, by
      rw [PlaneTree.length_contour, T.size_eq]
      have hle : ((2 * (n + 1) : ℕ) : ℝ) * (s : ℝ) ≤ ((2 * (n + 1) : ℕ) : ℝ) := by
        calc ((2 * (n + 1) : ℕ) : ℝ) * (s : ℝ)
            ≤ ((2 * (n + 1) : ℕ) : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left s.2.2 (Nat.cast_nonneg _)
          _ = ((2 * (n + 1) : ℕ) : ℝ) := mul_one _
      have hle' := Nat.floor_le_of_le hle
      omega⟩
  rw [contour_length_sub_one_decorated T] at h
  exact h

private lemma contourFloor_le {n : ℕ} (T : DecoratedTree (n + 2)) (s : I) :
    contourFloor T s ≤ s := by
  have hMpos : (0 : ℝ) < ((2 * (n + 1) : ℕ) : ℝ) := by positivity
  have hmul : ((2 * (n + 1) : ℕ) : ℝ) * (contourFloor T s : ℝ) ≤
      ((2 * (n + 1) : ℕ) : ℝ) * (s : ℝ) := by
    rw [mul_contourFloor]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) s.2.1)
  exact (mul_le_mul_iff_of_pos_left hMpos).mp hmul

private lemma contourFloor_sub_le {n : ℕ} (T : DecoratedTree (n + 2)) (s : I) :
    (s : ℝ) - (contourFloor T s : ℝ) ≤ (((2 * (n + 1) : ℕ) : ℝ))⁻¹ := by
  have hMpos : (0 : ℝ) < ((2 * (n + 1) : ℕ) : ℝ) := by positivity
  have hMne : ((2 * (n + 1) : ℕ) : ℝ) ≠ 0 := hMpos.ne'
  have hlt : ((2 * (n + 1) : ℕ) : ℝ) * (s : ℝ) <
      (⌊((2 * (n + 1) : ℕ) : ℝ) * (s : ℝ)⌋₊ : ℝ) + 1 := by
    simpa using Nat.lt_floor_add_one (((2 * (n + 1) : ℕ) : ℝ) * (s : ℝ))
  rw [← mul_contourFloor T s] at hlt
  have hdiff : ((2 * (n + 1) : ℕ) : ℝ) * ((s : ℝ) - (contourFloor T s : ℝ)) < 1 := by
    linarith
  have hlt' : (s : ℝ) - (contourFloor T s : ℝ) < (((2 * (n + 1) : ℕ) : ℝ))⁻¹ := by
    calc (s : ℝ) - (contourFloor T s : ℝ)
        = (((2 * (n + 1) : ℕ) : ℝ) * ((s : ℝ) - (contourFloor T s : ℝ))) /
            ((2 * (n + 1) : ℕ) : ℝ) := by field_simp [hMne]
      _ < 1 / ((2 * (n + 1) : ℕ) : ℝ) := div_lt_div_of_pos_right hdiff hMpos
      _ = (((2 * (n + 1) : ℕ) : ℝ))⁻¹ := one_div _
  exact hlt'.le

private lemma contourFloor_mono {n : ℕ} (T : DecoratedTree (n + 2)) {s r : I} (hsr : s ≤ r) :
    contourFloor T s ≤ contourFloor T r := by
  have hMpos : (0 : ℝ) < ((2 * (n + 1) : ℕ) : ℝ) := by positivity
  have hmul : ((2 * (n + 1) : ℕ) : ℝ) * (contourFloor T s : ℝ) ≤
      ((2 * (n + 1) : ℕ) : ℝ) * (contourFloor T r : ℝ) := by
    rw [mul_contourFloor, mul_contourFloor]
    exact_mod_cast Nat.floor_mono
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hsr) (Nat.cast_nonneg _))
  exact (mul_le_mul_iff_of_pos_left hMpos).mp hmul

/-- Any two points of a floor cell differ in the rescaled contour by at most the scale. -/
private lemma abs_scaledContour_sub_le_of_mem_floor_cell {n : ℕ} (T : DecoratedTree (n + 2))
    {s x y : I} (hxs : contourFloor T s ≤ x) (hxs' : x ≤ s)
    (hys : contourFloor T s ≤ y) (hys' : y ≤ s) :
    |T.scaledContour x - T.scaledContour y| ≤ triangulationScale (n + 3) ^ 2 / 2 := by
  let M : ℕ := 2 * (n + 1)
  let i : ℕ := ⌊(M : ℝ) * (s : ℝ)⌋₊
  have hsize : T.tree.size - 1 = n + 1 := by rw [T.size_eq]; omega
  have hM_eq : ((2 * (T.tree.size - 1) : ℕ) : ℝ) = (M : ℝ) := by
    simp [hsize, M]
  have hMpos : (0 : ℝ) < (M : ℝ) := by dsimp [M]; positivity
  have hfloor_eq : (contourFloor T s : ℝ) = (i : ℝ) / (M : ℝ) := by
    have hmul : (M : ℝ) * (contourFloor T s : ℝ) = (i : ℝ) := by
      simpa [M, i] using mul_contourFloor T s
    have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
    exact (eq_div_iff hMne).mpr (by rw [mul_comm]; exact hmul)
  have hx0 : (i : ℝ) ≤ (M : ℝ) * (x : ℝ) := by
    have hux : (contourFloor T s : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxs
    have := mul_le_mul_of_nonneg_left hux hMpos.le
    rw [mul_contourFloor T s] at this
    simpa [M, i, mul_comm] using this
  have hx1 : (M : ℝ) * (x : ℝ) ≤ (i : ℝ) + 1 := by
    have hxsx : (x : ℝ) ≤ (s : ℝ) := by exact_mod_cast hxs'
    have := mul_le_mul_of_nonneg_left hxsx hMpos.le
    have hslt : (M : ℝ) * (s : ℝ) < (i : ℝ) + 1 := by
      dsimp [i]
      exact Nat.lt_floor_add_one ((M : ℝ) * (s : ℝ))
    linarith
  have hy0 : (i : ℝ) ≤ (M : ℝ) * (y : ℝ) := by
    have huy : (contourFloor T s : ℝ) ≤ (y : ℝ) := by exact_mod_cast hys
    have := mul_le_mul_of_nonneg_left huy hMpos.le
    rw [mul_contourFloor T s] at this
    simpa [M, i, mul_comm] using this
  have hy1 : (M : ℝ) * (y : ℝ) ≤ (i : ℝ) + 1 := by
    have hysy : (y : ℝ) ≤ (s : ℝ) := by exact_mod_cast hys'
    have := mul_le_mul_of_nonneg_left hysy hMpos.le
    have hslt : (M : ℝ) * (s : ℝ) < (i : ℝ) + 1 := by
      dsimp [i]
      exact Nat.lt_floor_add_one ((M : ℝ) * (s : ℝ))
    linarith
  by_cases hiM : i = M
  · have hx1' : (x : ℝ) = 1 := by
      have hxle : (x : ℝ) ≤ 1 := x.2.2
      have hge : (M : ℝ) ≤ (M : ℝ) * (x : ℝ) := by simpa [hiM] using hx0
      have hxge : (1 : ℝ) ≤ (x : ℝ) :=
        (mul_le_mul_iff_of_pos_left hMpos).mp (by simpa using hge)
      linarith
    have hy1' : (y : ℝ) = 1 := by
      have hyle : (y : ℝ) ≤ 1 := y.2.2
      have hge : (M : ℝ) ≤ (M : ℝ) * (y : ℝ) := by simpa [hiM] using hy0
      have hyge : (1 : ℝ) ≤ (y : ℝ) :=
        (mul_le_mul_iff_of_pos_left hMpos).mp (by simpa using hge)
      linarith
    have hxy : x = y := Subtype.ext (by rw [hx1', hy1'])
    rw [hxy, sub_self, abs_zero]
    positivity
  · have hi_le : i ≤ M := Nat.floor_le_of_le (by
      simpa using mul_le_mul_of_nonneg_left s.2.2 (Nat.cast_nonneg M))
    have hi_lt : i < M := lt_of_le_of_ne hi_le hiM
    have hcell := abs_contourFunction_sub_le_one_in_cell (t := T.tree) (i := i) (s := x) (r := y)
      (by rw [hsize]; exact hi_lt)
      (by rw [hM_eq]; exact hx0) (by rw [hM_eq]; exact hx1)
      (by rw [hM_eq]; exact hy0) (by rw [hM_eq]; exact hy1)
    have hscale : T.scaledContour x - T.scaledContour y =
        (triangulationScale (n + 3) ^ 2 / 2) *
          (T.tree.contourFunction x - T.tree.contourFunction y) := by
      unfold DecoratedTree.scaledContour
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      ring
    rw [hscale, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hcell

private lemma intervalMin_scaledContour_contourTime {n : ℕ} (T : DecoratedTree (n + 2))
    {i j : ℕ} (hi : i ≤ 2 * (n + 1)) (hj : j ≤ 2 * (n + 1)) :
    Coding.intervalMin T.scaledContour
      (T.tree.contourTime ⟨i, by rw [PlaneTree.length_contour, T.size_eq]; omega⟩)
      (T.tree.contourTime ⟨j, by rw [PlaneTree.length_contour, T.size_eq]; omega⟩) =
      (triangulationScale (n + 3) ^ 2 / 2) * (contourMin T.tree i j : ℝ) := by
  have hsize : T.tree.size - 1 = n + 1 := by rw [T.size_eq]; omega
  rw [DecoratedTree.scaledContour, intervalMin_smul]
  · rw [intervalMin_contourFunction_contourTime T.tree (by rw [hsize]; exact hi)
      (by rw [hsize]; exact hj)]
  · positivity

/-- Replacing the times by their floor grid times changes each interval minimum by at most
the contour scale. -/
private lemma intervalMin_scaledContour_sub_le {n : ℕ} (T : DecoratedTree (n + 2))
    (s r : I) :
    |Coding.intervalMin T.scaledContour s r -
      Coding.intervalMin T.scaledContour (contourFloor T s) (contourFloor T r)| ≤
      triangulationScale (n + 3) ^ 2 / 2 := by
  let a := triangulationScale (n + 3) ^ 2 / 2
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  let e := T.scaledContour
  have hmain : ∀ {s r : I}, s ≤ r →
      |Coding.intervalMin e s r -
        Coding.intervalMin e (contourFloor T s) (contourFloor T r)| ≤ a := by
    intro s r hsr
    let us := contourFloor T s
    let ur := contourFloor T r
    have hus : us ≤ s := contourFloor_le T s
    have hur : ur ≤ r := contourFloor_le T r
    have hsu : us ≤ ur := contourFloor_mono T hsr
    have h1 : Coding.intervalMin e s r - a ≤ Coding.intervalMin e us ur := by
      refine Coding.le_intervalMin e us ur ?_
      intro x hx
      rw [Set.uIcc_of_le hsu] at hx
      have hxr : x ≤ r := hx.2.trans hur
      by_cases hxs : x ≤ s
      · have hxcell : |e x - e s| ≤ a :=
          abs_scaledContour_sub_le_of_mem_floor_cell T hx.1 hxs hus le_rfl
        have hle : Coding.intervalMin e s r ≤ e s := Coding.intervalMin_le_left e s r
        have hxge : e s - a ≤ e x := by
          have := (abs_le.mp hxcell).1
          linarith
        linarith
      · have hxs' : s ≤ x := le_of_not_ge hxs
        have hle : Coding.intervalMin e s r ≤ e x :=
          Coding.intervalMin_le e s r (Set.mem_uIcc.mpr (Or.inl ⟨hxs', hxr⟩))
        linarith
    have h2 : Coding.intervalMin e us ur - a ≤ Coding.intervalMin e s r := by
      refine Coding.le_intervalMin e s r ?_
      intro x hx
      rw [Set.uIcc_of_le hsr] at hx
      by_cases hxu : x ≤ ur
      · have hxmem : x ∈ Set.uIcc us ur := by
          rw [Set.uIcc_of_le hsu]
          exact ⟨hus.trans hx.1, hxu⟩
        have hle := Coding.intervalMin_le e us ur hxmem
        linarith
      · have hurx : ur ≤ x := le_of_not_ge hxu
        have hxcell : |e x - e ur| ≤ a :=
          abs_scaledContour_sub_le_of_mem_floor_cell T hurx hx.2 le_rfl hur
        have hle : Coding.intervalMin e us ur ≤ e ur := Coding.intervalMin_le_right e us ur
        have hxge : e ur - a ≤ e x := by
          have := (abs_le.mp hxcell).1
          linarith
        linarith
    rw [abs_le]
    constructor <;> linarith
  by_cases hsr : s ≤ r
  · exact hmain hsr
  · have hrs : r ≤ s := le_of_not_ge hsr
    rw [Coding.intervalMin_comm e s r, Coding.intervalMin_comm e (contourFloor T s)
      (contourFloor T r)]
    exact hmain hrs

/-- A child label differs from its parent by at most one. -/
private lemma abs_label_sub_le_of_prefix_succ {N : ℕ} {T : DecoratedTree N}
    {u v : T.tree.Vertex} (hpre : u.1 <+: v.1) (hlen : v.1.length = u.1.length + 1) :
    |T.label v - T.label u| ≤ 1 := by
  obtain ⟨rest, hv_addr⟩ := hpre
  have hrest : rest.length = 1 := by
    rw [← hv_addr] at hlen
    simp only [List.length_append] at hlen
    omega
  obtain ⟨c, hrest_eq⟩ : ∃ c, rest = [c] := by
    cases rest with
    | nil => simp at hrest
    | cons c s =>
      cases s with
      | nil => exact ⟨c, rfl⟩
      | cons _ _ => simp at hrest
  have hv_addr' : v.1 = u.1 ++ [c] := by rw [← hv_addr, hrest_eq]
  have hc : c < outdegree u := by
    have hv : T.tree.IsVertex (u.1 ++ [c]) := by rw [← hv_addr']; exact v.2
    simpa [outdegree] using (isVertex_append_singleton_iff (fringe_subtree u) c).mp hv
  have hv_eq : v = childVertex u ⟨c, hc⟩ := Subtype.ext (by rw [hv_addr']; rfl)
  rw [hv_eq, T.label_child u ⟨c, hc⟩]
  have hincrement : (increments (T.decoration u).1).getD c 0 = (T.decoration u).increment c := rfl
  rw [hincrement]
  rw [add_sub_cancel_left]
  exact Decoration.abs_increment_le (T.decoration u) c

/-- Vertices at graph distance one have labels differing by at most one. -/
private lemma abs_label_sub_le_of_graphDist_eq_one {N : ℕ} {T : DecoratedTree N}
    {u v : T.tree.Vertex} (h : graphDist u.1 v.1 = 1) :
    |T.label u - T.label v| ≤ 1 := by
  have hlu : (lca u.1 v.1).length ≤ u.1.length := (lca_prefix_left u.1 v.1).length_le
  have hlv : (lca u.1 v.1).length ≤ v.1.length := (lca_prefix_right u.1 v.1).length_le
  unfold graphDist at h
  by_cases hle : u.1.length ≤ v.1.length
  · have hvlen : v.1.length = u.1.length + 1 := by omega
    have hllca : (lca u.1 v.1).length = u.1.length := by omega
    have hlca_eq : lca u.1 v.1 = u.1 := by
      have hpre := lca_prefix_left u.1 v.1
      exact hpre.eq_of_length_le (by omega)
    have hpre : u.1 <+: v.1 := by
      have h := lca_prefix_right u.1 v.1
      rwa [hlca_eq] at h
    have hres := abs_label_sub_le_of_prefix_succ hpre hvlen
    rwa [abs_sub_comm] at hres
  · have hle' : v.1.length ≤ u.1.length := by omega
    have hulen : u.1.length = v.1.length + 1 := by omega
    have hllca : (lca u.1 v.1).length = v.1.length := by omega
    have hlca_eq : lca u.1 v.1 = v.1 := by
      have hpre := lca_prefix_right u.1 v.1
      exact hpre.eq_of_length_le (by omega)
    have hpre : v.1 <+: u.1 := by
      have h := lca_prefix_left u.1 v.1
      rwa [hlca_eq] at h
    exact abs_label_sub_le_of_prefix_succ hpre hulen

/-- Adjacent corner labels differ by at most one. -/
private lemma cornerLabel_step {n : ℕ} (T : DecoratedTree (n + 2)) {k : ℕ}
    (hk : k < 2 * (n + 1)) :
    |T.cornerLabel (k + 1) - T.cornerLabel k| ≤ 1 := by
  have hlen : T.tree.vertexContour.length = 2 * (n + 1) + 1 := by
    rw [length_vertexContour, T.size_eq]
    omega
  have hk_len : k < T.tree.vertexContour.length := by omega
  have hk1_len : k + 1 < T.tree.vertexContour.length := by omega
  have hget_k : T.tree.vertexContour[k]? = some (contourVertex T.tree k).1 := by
    refine getElem?_vertexContour_contourVertex T.tree (i := k) ?_
    rw [T.size_eq]
    omega
  have hget_k1 : T.tree.vertexContour[k + 1]? = some (contourVertex T.tree (k + 1)).1 := by
    refine getElem?_vertexContour_contourVertex T.tree (i := k + 1) ?_
    rw [T.size_eq]
    omega
  have hval_k : T.tree.vertexContour[k] = (contourVertex T.tree k).1 := by
    have h := hget_k
    rw [List.getElem?_eq_getElem hk_len] at h
    exact Option.some.inj h
  have hval_k1 : T.tree.vertexContour[k + 1] = (contourVertex T.tree (k + 1)).1 := by
    have h := hget_k1
    rw [List.getElem?_eq_getElem hk1_len] at h
    exact Option.some.inj h
  have hchain := List.isChain_iff_getElem.mp (isChain_vertexContour T.tree) k (by omega)
  rw [hval_k, hval_k1] at hchain
  have hdist : graphDist (contourVertex T.tree k).1 (contourVertex T.tree (k + 1)).1 = 1 :=
    hchain
  have hres := abs_label_sub_le_of_graphDist_eq_one (T := T) hdist
  rw [abs_sub_comm] at hres
  unfold DecoratedTree.cornerLabel
  change |T.label (contourVertex T.tree (k + 1)) - T.label (contourVertex T.tree k)| ≤ 1
  exact hres

/-! ### Interpolation bound -/

private lemma tent_eq_zero_of_ne_floor {N : ℕ} (s : I) {i : ℕ}
    (hik : i ≠ ⌊(N : ℝ) * (s : ℝ)⌋₊) (hik1 : i ≠ ⌊(N : ℝ) * (s : ℝ)⌋₊ + 1) :
    tent ((N : ℝ) * (s : ℝ) - i) = 0 := by
  let x := (N : ℝ) * (s : ℝ)
  let k := ⌊(N : ℝ) * (s : ℝ)⌋₊
  have hik' : i ≠ k := hik
  have hik1' : i ≠ k + 1 := hik1
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg N) s.2.1
  have hkx0 : (k : ℝ) ≤ x := Nat.floor_le hx0
  have hkx1 : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  apply tent_eq_zero_of_one_le_abs
  by_cases hlt : i < k
  · have hik_le : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
    have hge : (1 : ℝ) ≤ x - (i : ℝ) := by linarith
    rw [abs_of_nonneg (by linarith)]
    exact hge
  · have hgt : k + 1 < i := by
      have : k ≤ i := le_of_not_gt hlt
      omega
    have hle : (k : ℝ) + 2 ≤ (i : ℝ) := by exact_mod_cast hgt
    have hxle : x - (i : ℝ) ≤ -1 := by linarith
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- Interpolation at a fractional grid point differs from the preceding grid value by at most
the largest step. -/
private lemma abs_interpolate_sub_floor_le {N : ℕ} (a : ℕ → ℝ)
    (hstep : ∀ i < N, |a (i + 1) - a i| ≤ 1) (s : I) :
    |interpolate N a s - a ⌊(N : ℝ) * (s : ℝ)⌋₊| ≤ 1 := by
  let k := ⌊(N : ℝ) * (s : ℝ)⌋₊
  set x := (N : ℝ) * (s : ℝ)
  have hsum1 : ∑ i ∈ Finset.range (N + 1), tent (x - i) = 1 := sum_tent_grid N s
  have hdiff : interpolate N a s - a k =
      ∑ i ∈ Finset.range (N + 1), (a i - a k) * tent (x - i) := by
    have hinterp : interpolate N a s =
        ∑ i ∈ Finset.range (N + 1), a i * tent (x - i) := rfl
    rw [hinterp]
    have : ∑ i ∈ Finset.range (N + 1), (a i - a k) * tent (x - i) =
        (∑ i ∈ Finset.range (N + 1), a i * tent (x - i)) -
          a k * ∑ i ∈ Finset.range (N + 1), tent (x - i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [this, hsum1, mul_one]
  rw [hdiff]
  calc |∑ i ∈ Finset.range (N + 1), (a i - a k) * tent (x - i)|
      ≤ ∑ i ∈ Finset.range (N + 1), |(a i - a k) * tent (x - i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range (N + 1), |a i - a k| * tent (x - i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_mul, abs_of_nonneg (tent_nonneg _)]
    _ ≤ ∑ i ∈ Finset.range (N + 1), tent (x - i) := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases hik : i = k
        · simp [hik, tent_nonneg]
        · by_cases hik1 : i = k + 1
          · have hklt : k < N := by
              have hi_le : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              omega
            have h := hstep k hklt
            have hle : |a (k + 1) - a k| * tent (x - ((k + 1 : ℕ) : ℝ)) ≤
                tent (x - ((k + 1 : ℕ) : ℝ)) := by
              calc |a (k + 1) - a k| * tent (x - ((k + 1 : ℕ) : ℝ))
                  ≤ 1 * tent (x - ((k + 1 : ℕ) : ℝ)) :=
                    mul_le_mul_of_nonneg_right h (tent_nonneg _)
                _ = tent (x - ((k + 1 : ℕ) : ℝ)) := one_mul _
            simpa [hik1] using hle
          · have hzero : tent (x - i) = 0 := tent_eq_zero_of_ne_floor s hik hik1
            simp [hzero]
    _ = 1 := hsum1

/-- The rescaled labels at a fractional grid time differ from the preceding grid value by at
most the scale. -/
private lemma abs_scaledLabels_sub_floor_le {n : ℕ} (T : DecoratedTree (n + 2)) (s : I) :
    |T.scaledLabels s - triangulationScale (n + 3) *
      (T.cornerLabel ⌊((2 * (n + 1) : ℕ) : ℝ) * (s : ℝ)⌋₊ : ℝ)| ≤
      triangulationScale (n + 3) := by
  have hb0 : 0 ≤ triangulationScale (n + 3) := (triangulationScale_pos (by omega)).le
  have hstep : ∀ i < 2 * (n + 1),
      |(T.cornerLabel (i + 1) : ℝ) - (T.cornerLabel i : ℝ)| ≤ 1 := by
    intro i hi
    have hZ := cornerLabel_step T (k := i) hi
    exact_mod_cast hZ
  have hint := abs_interpolate_sub_floor_le (fun i => (T.cornerLabel i : ℝ)) hstep s
  rw [DecoratedTree.scaledLabels, ContinuousMap.smul_apply, smul_eq_mul]
  rw [← mul_sub, abs_mul, abs_of_nonneg hb0]
  simpa using mul_le_mul_of_nonneg_left hint hb0

/-! ### Asymptotics and measure identities -/

private theorem decoratedCodeLaw_fst_measure_eq (n : ℕ) :
    (((decoratedCodeLaw n).map Prod.fst : ProbabilityMeasure C(I, ℝ)) : Measure C(I, ℝ)) =
      ((uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2))).map
        (fun T : DecoratedTree (n + 2) => T.scaledContour)) := by
  exact congrArg ProbabilityMeasure.toMeasure (decoratedCodeLaw_fst_eq n)

private lemma integral_decoratedCodeLaw_eq (n : ℕ)
    (G : C(I, ℝ) × C(I, ℝ) → ℂ) (hG : Continuous G) :
    ∫ p, G p ∂(decoratedCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ))) =
      ∫ T : DecoratedTree (n + 2), G T.scaledCode
        ∂(uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2))) := by
  rw [decoratedCodeLaw, ProbabilityMeasure.toMeasure_map]
  exact integral_map measurable_from_top.aemeasurable hG.aestronglyMeasurable

private lemma integral_decoratedCodeLaw_fst {n : ℕ} (G : C(I, ℝ) →ᵇ ℂ) :
    ∫ e, G e ∂(((decoratedCodeLaw n).map Prod.fst : ProbabilityMeasure C(I, ℝ)) :
        Measure C(I, ℝ)) =
      ∫ T : DecoratedTree (n + 2), G T.scaledContour
        ∂(uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2))) := by
  rw [decoratedCodeLaw_fst_measure_eq n]
  exact integral_map measurable_from_top.aemeasurable G.continuous.aestronglyMeasurable

private lemma integral_planeTreeLaw_eq {m : ℕ} (F : PlaneTree → ℝ) :
    ∫ t : PlaneTreeWithEdges m, F t.1 ∂(planeTreeLaw m : Measure (PlaneTreeWithEdges m)) =
      ∫ T : DecoratedTree (m + 1), F T.tree
        ∂(uniformLaw (DecoratedTree (m + 1)) : Measure (DecoratedTree (m + 1))) := by
  rw [planeTreeLaw, ProbabilityMeasure.toMeasure_map]
  exact integral_map measurable_from_top.aemeasurable measurable_from_top.aestronglyMeasurable

private lemma integral_le_of_bound_on_compl {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {E : α → ℝ} {B : Set α}
    (hB : MeasurableSet B) (hEmeas : AEStronglyMeasurable E μ)
    (hE0 : ∀ x, 0 ≤ E x) {β C : ℝ} (hβ0 : 0 ≤ β)
    (hC : ∀ x, E x ≤ C) (hβ : ∀ x, x ∉ B → E x ≤ β) :
    ∫ x, E x ∂μ ≤ β + C * (μ.real B) := by
  classical
  have hint_E : Integrable E μ :=
    Integrable.of_bound hEmeas C (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hE0 x)]
      exact hC x)
  have hind : B.indicator (fun _ : α => (1 : ℝ)) = fun x => if x ∈ B then 1 else 0 := rfl
  have hbound : ∀ x, E x ≤ β + C * B.indicator (fun _ : α => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ B
    · simp [hx]
      linarith [hC x]
    · simp [hx, hβ x hx]
  have hmeas_ind : Measurable (B.indicator (fun _ : α => (1 : ℝ))) :=
    measurable_const.indicator hB
  have hint_ind : Integrable (B.indicator (fun _ : α => (1 : ℝ))) μ :=
    Integrable.of_bound hmeas_ind.aestronglyMeasurable 1 (by
      filter_upwards with x
      by_cases hx : x ∈ B
      · simp [hx]
      · simp [hx])
  have hint_rhs : Integrable (fun x => β + C * B.indicator (fun _ : α => (1 : ℝ)) x) μ :=
    (integrable_const β).add (hint_ind.const_mul C)
  have hle := integral_mono hint_E hint_rhs hbound
  have heq : ∫ x, (β + C * B.indicator (fun _ : α => (1 : ℝ)) x) ∂μ =
      β + C * (μ.real B) := by
    rw [integral_add (integrable_const β) (hint_ind.const_mul C),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_indicator_const _ hB, smul_eq_mul, mul_one]
  rw [heq] at hle
  exact hle

/-- The quadratic form of the tree-contour minima is nonnegative: it is the covariance form of
the shared-prefix kernel. -/
private lemma contourMin_quadratic_nonneg (t : PlaneTree) {p : ℕ} (i : Fin p → ℕ)
    (hi : ∀ a, i a ≤ 2 * (t.size - 1)) (θ : Fin p → ℝ) :
    0 ≤ ∑ a, ∑ b, θ a * θ b * (contourMin t (i a) (i b) : ℝ) := by
  classical
  let u : Fin p → List ℕ := fun a => (contourVertex t (i a)).1
  let K : ℕ := 1 + ∑ a, (u a).length
  have hK : ∀ a, (u a).length < K := by
    intro a
    have hle : (u a).length ≤ ∑ b, (u b).length :=
      Finset.single_le_sum (f := fun b => (u b).length) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ a)
    dsimp [K]
    omega
  have hmin : ∀ a b, (contourMin t (i a) (i b) : ℝ) =
      ∑ k ∈ Finset.range (min (u a).length (u b).length),
        (if (u a).take (k + 1) = (u b).take (k + 1) then (1 : ℝ) else 0) := by
    intro a b
    rw [contourMin_eq_lca_length t (hi a) (hi b), lca_length_eq_sum_indicator (u a) (u b)]
    push_cast
    rfl
  calc ∑ a, ∑ b, θ a * θ b * (contourMin t (i a) (i b) : ℝ)
      = ∑ a, ∑ b, θ a * θ b *
          ∑ k ∈ Finset.range (min (u a).length (u b).length),
            (if (u a).take (k + 1) = (u b).take (k + 1) then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          rw [hmin a b]
    _ = ∑ a, ∑ b, ∑ k ∈ Finset.range K,
          θ a * θ b * (if k < min (u a).length (u b).length then
            (if (u a).take (k + 1) = (u b).take (k + 1) then (1 : ℝ) else 0) else 0) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.mul_sum]
          have hsub : Finset.range (min (u a).length (u b).length) ⊆ Finset.range K :=
            Finset.range_mono (by have := hK a; have := hK b; omega)
          rw [← Finset.sum_subset hsub]
          · apply Finset.sum_congr rfl
            intro k hk
            have hk' : k < min (u a).length (u b).length := Finset.mem_range.mp hk
            simp [hk']
          · intro k _ hknot
            simp only [Finset.mem_range, not_lt] at hknot
            have hnot : ¬ k < min (u a).length (u b).length := by omega
            simp [hnot]
    _ = ∑ k ∈ Finset.range K, ∑ a, ∑ b,
          θ a * θ b * (if k < min (u a).length (u b).length then
            (if (u a).take (k + 1) = (u b).take (k + 1) then (1 : ℝ) else 0) else 0) := by
          calc ∑ a, ∑ b, ∑ k ∈ Finset.range K,
                θ a * θ b * (if k < min (u a).length (u b).length then
                  (if (u a).take (k + 1) = (u b).take (k + 1) then (1 : ℝ) else 0) else 0)
              = ∑ a, ∑ k ∈ Finset.range K, ∑ b,
                  θ a * θ b * (if k < min (u a).length (u b).length then
                    (if (u a).take (k + 1) = (u b).take (k + 1) then (1 : ℝ) else 0) else 0) := by
                apply Finset.sum_congr rfl
                intro a _
                exact Finset.sum_comm
            _ = ∑ k ∈ Finset.range K, ∑ a, ∑ b,
                  θ a * θ b * (if k < min (u a).length (u b).length then
                    (if (u a).take (k + 1) = (u b).take (k + 1) then (1 : ℝ) else 0) else 0) :=
                Finset.sum_comm
    _ ≥ 0 := by
          apply Finset.sum_nonneg
          intro k _
          let A : Fin p → ℝ := fun a => if k < (u a).length then θ a else 0
          let g : Fin p → Option (List ℕ) := fun a =>
            if h : k < (u a).length then some ((u a).take (k + 1)) else none
          have heq : ∀ a b,
              θ a * θ b * (if k < min (u a).length (u b).length then
                (if (u a).take (k + 1) = (u b).take (k + 1) then (1 : ℝ) else 0) else 0) =
              A a * A b * (if g a = g b then (1 : ℝ) else 0) := by
            intro a b
            by_cases ha : k < (u a).length <;> by_cases hb : k < (u b).length <;>
              simp [A, g, ha, hb, lt_min_iff]
          have hcongr : ∑ a, ∑ b,
                θ a * θ b * (if k < min (u a).length (u b).length then
                  (if (u a).take (k + 1) = (u b).take (k + 1) then (1 : ℝ) else 0) else 0) =
              ∑ a, ∑ b, A a * A b * (if g a = g b then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro a _
            apply Finset.sum_congr rfl
            intro b _
            exact heq a b
          rw [hcongr]
          exact sum_sq_nonneg_of_fun A g

/-- The quadratic form at the floor grid times of a decorated tree. -/
private noncomputable def gridQuadratic {k : ℕ} {n : ℕ} (t : Fin k → I) (θ : Fin k → ℝ)
    (T : DecoratedTree (n + 2)) : ℝ :=
  ∑ i, ∑ j, θ i * θ j * Coding.intervalMin T.scaledContour
    (contourFloor T (t i)) (contourFloor T (t j))

private lemma intervalMin_scaledContour_contourFloor {n : ℕ} (T : DecoratedTree (n + 2))
    {k : ℕ} (t : Fin k → I) (i j : Fin k) :
    Coding.intervalMin T.scaledContour (contourFloor T (t i)) (contourFloor T (t j)) =
      (triangulationScale (n + 3) ^ 2 / 2) *
        (contourMin T.tree
          ⌊((2 * (n + 1) : ℕ) : ℝ) * (t i : ℝ)⌋₊
          ⌊((2 * (n + 1) : ℕ) : ℝ) * (t j : ℝ)⌋₊ : ℝ) := by
  have hR : ∀ l : Fin k, ⌊((2 * (n + 1) : ℕ) : ℝ) * (t l : ℝ)⌋₊ ≤ 2 * (n + 1) := by
    intro l
    refine Nat.floor_le_of_le ?_
    calc ((2 * (n + 1) : ℕ) : ℝ) * (t l : ℝ)
        ≤ ((2 * (n + 1) : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (t l).2.2 (Nat.cast_nonneg _)
      _ = ((2 * (n + 1) : ℕ) : ℝ) := mul_one _
  exact intervalMin_scaledContour_contourTime T (hR i) (hR j)

private lemma gridQuadratic_eq_contourMin {n k : ℕ} (T : DecoratedTree (n + 2))
    (t : Fin k → I) (θ : Fin k → ℝ) :
    gridQuadratic t θ T = (triangulationScale (n + 3) ^ 2 / 2) *
      ∑ i, ∑ j, θ i * θ j * (contourMin T.tree
        ⌊((2 * (n + 1) : ℕ) : ℝ) * (t i : ℝ)⌋₊
        ⌊((2 * (n + 1) : ℕ) : ℝ) * (t j : ℝ)⌋₊ : ℝ) := by
  unfold gridQuadratic
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalMin_scaledContour_contourFloor T t i j]
  ring

private lemma gridQuadratic_nonneg {n k : ℕ} (T : DecoratedTree (n + 2))
    (t : Fin k → I) (θ : Fin k → ℝ) : 0 ≤ gridQuadratic t θ T := by
  rw [gridQuadratic_eq_contourMin]
  have hR : ∀ j : Fin k, ⌊((2 * (n + 1) : ℕ) : ℝ) * (t j : ℝ)⌋₊ ≤
      2 * (T.tree.size - 1) := by
    intro j
    rw [T.size_eq]
    refine Nat.floor_le_of_le ?_
    calc ((2 * (n + 1) : ℕ) : ℝ) * (t j : ℝ)
        ≤ ((2 * (n + 1) : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (t j).2.2 (Nat.cast_nonneg _)
      _ = ((2 * (n + 1) : ℕ) : ℝ) := mul_one _
  apply mul_nonneg
  · positivity
  · exact contourMin_quadratic_nonneg T.tree _ hR θ

private lemma abs_gridQuadratic_sub_intervalMinForm {n k : ℕ} (T : DecoratedTree (n + 2))
    (t : Fin k → I) (θ : Fin k → ℝ) :
    |gridQuadratic t θ T - intervalMinForm t θ T.scaledContour| ≤
      (triangulationScale (n + 3) ^ 2 / 2) * (∑ i, |θ i|) ^ 2 := by
  let a := triangulationScale (n + 3) ^ 2 / 2
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hdiff : gridQuadratic t θ T - intervalMinForm t θ T.scaledContour =
      ∑ i, ∑ j, θ i * θ j *
        (Coding.intervalMin T.scaledContour (contourFloor T (t i)) (contourFloor T (t j)) -
          Coding.intervalMin T.scaledContour (t i) (t j)) := by
    unfold gridQuadratic intervalMinForm
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hdiff]
  calc |∑ i, ∑ j, θ i * θ j *
        (Coding.intervalMin T.scaledContour (contourFloor T (t i)) (contourFloor T (t j)) -
          Coding.intervalMin T.scaledContour (t i) (t j))|
      ≤ ∑ i, ∑ j, |θ i * θ j *
          (Coding.intervalMin T.scaledContour (contourFloor T (t i)) (contourFloor T (t j)) -
            Coding.intervalMin T.scaledContour (t i) (t j))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ i, ∑ j, |θ i| * |θ j| *
          |Coding.intervalMin T.scaledContour (contourFloor T (t i)) (contourFloor T (t j)) -
            Coding.intervalMin T.scaledContour (t i) (t j)| := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [abs_mul, abs_mul]
    _ ≤ ∑ i, ∑ j, |θ i| * |θ j| * a := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        rw [abs_sub_comm]
        exact intervalMin_scaledContour_sub_le T (t i) (t j)
    _ = a * (∑ i, |θ i|) ^ 2 := by
        calc ∑ i, ∑ j, |θ i| * |θ j| * a
            = ∑ i, |θ i| * ∑ j, |θ j| * a := by
                apply Finset.sum_congr rfl
                intro i _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro j _
                ring
          _ = ∑ i, |θ i| * (a * ∑ j, |θ j|) := by
                apply Finset.sum_congr rfl
                intro i _
                congr 1
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro j _
                ring
          _ = (∑ i, |θ i|) * (a * ∑ j, |θ j|) := by
                rw [Finset.sum_mul]
          _ = a * (∑ i, |θ i|) ^ 2 := by ring

/-- The rescaled contour of a plane tree with `n + 2` vertices. -/
private noncomputable def scaledContourOfTree {n : ℕ} (tree : PlaneTreeWithEdges (n + 1)) :
    C(I, ℝ) :=
  (triangulationScale (n + 3) ^ 2 / 2) • tree.1.contourFunction

/-- The last grid time at or before `s` for a plane tree with `n + 2` vertices. -/
private noncomputable def contourFloorOfTree {n : ℕ} (tree : PlaneTreeWithEdges (n + 1))
    (s : I) : I :=
  tree.1.contourTime ⟨⌊((2 * (n + 1) : ℕ) : ℝ) * (s : ℝ)⌋₊, by
    rw [PlaneTree.length_contour, tree.2]
    have hle : ((2 * (n + 1) : ℕ) : ℝ) * (s : ℝ) ≤ ((2 * (n + 1) : ℕ) : ℝ) := by
      calc ((2 * (n + 1) : ℕ) : ℝ) * (s : ℝ)
          ≤ ((2 * (n + 1) : ℕ) : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left s.2.2 (Nat.cast_nonneg _)
        _ = ((2 * (n + 1) : ℕ) : ℝ) := mul_one _
    have h := Nat.floor_le_of_le hle
    omega⟩

/-- The floor-grid quadratic form for a plane tree with `n + 2` vertices. -/
private noncomputable def gridQuadraticOfTree {n k : ℕ} (tt : Fin k → I) (θ : Fin k → ℝ)
    (tree : PlaneTreeWithEdges (n + 1)) : ℝ :=
  ∑ i, ∑ j, θ i * θ j * Coding.intervalMin (scaledContourOfTree tree)
    (contourFloorOfTree tree (tt i)) (contourFloorOfTree tree (tt j))

private lemma scaledContour_eq_ofTree {n : ℕ} (T : DecoratedTree (n + 2)) :
    T.scaledContour = scaledContourOfTree T.plane := rfl

private lemma contourFloor_eq_ofTree {n : ℕ} (T : DecoratedTree (n + 2)) (s : I) :
    contourFloor T s = contourFloorOfTree T.plane s := rfl

private lemma gridQuadratic_eq_ofTree {n k : ℕ} (T : DecoratedTree (n + 2))
    (tt : Fin k → I) (θ : Fin k → ℝ) :
    gridQuadratic tt θ T = gridQuadraticOfTree tt θ T.plane := by
  unfold gridQuadratic gridQuadraticOfTree
  simp only [scaledContour_eq_ofTree, contourFloor_eq_ofTree]

private lemma gridQuadraticOfTree_nonneg {n k : ℕ} (tree : PlaneTreeWithEdges (n + 1))
    (tt : Fin k → I) (θ : Fin k → ℝ) : 0 ≤ gridQuadraticOfTree tt θ tree := by
  let T : DecoratedTree (n + 2) := decoratedTreeOf tree (fun _ => Classical.arbitrary _)
  have hTplane : T.plane = tree := Subtype.ext rfl
  have h := gridQuadratic_eq_ofTree T tt θ
  rw [hTplane] at h
  rw [← h]
  exact gridQuadratic_nonneg T tt θ

/-- The Gaussian factor attached to the floor grid quadratic form. -/
private lemma abs_exp_neg_half_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x / 2) - Real.exp (-y / 2)| ≤ |x - y| / 2 := by
  have h := abs_exp_neg_sub_exp_neg_le (x := x / 2) (y := y / 2) (by linarith) (by linarith)
  have h1 : -(x / 2) = -x / 2 := by ring
  have h2 : -(y / 2) = -y / 2 := by ring
  rw [h1, h2] at h
  have h3 : |x / 2 - y / 2| = |x - y| / 2 := by
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rwa [h3] at h

/-- The rescaled contour is eventually bounded in probability. -/
private lemma exists_eventually_scaledContour_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop,
      (uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2))).real
        {T : DecoratedTree (n + 2) | M ≤ ‖T.scaledContour‖} < δ := by
  let μ : Measure C(I, ℝ) := (StandardBrownianExcursion.law : Measure C(I, ℝ))
  let V : ℕ → Set C(I, ℝ) := fun m => {e | ‖e‖ < (m : ℝ)}
  have hVmono : Monotone V := by
    intro m l hml e he
    dsimp [V] at he ⊢
    exact lt_of_lt_of_le he (by exact_mod_cast hml)
  have hVopen : ∀ m, IsOpen (V m) := fun m => by
    dsimp [V]
    exact isOpen_Iio.preimage (continuous_norm (E := C(I, ℝ)))
  have hVUnion : (⋃ m, V m) = Set.univ := by
    ext e
    constructor
    · intro _; trivial
    · intro _
      obtain ⟨m, hm⟩ := exists_nat_gt ‖e‖
      exact Set.mem_iUnion.mpr ⟨m, by dsimp [V]; exact hm⟩
  have hlimV : Tendsto (fun m => μ (V m)) atTop (𝓝 (μ (⋃ m, V m))) :=
    tendsto_measure_iUnion_atTop hVmono
  rw [hVUnion, measure_univ] at hlimV
  have hmem : ∀ᶠ m in atTop, ENNReal.ofReal (1 - δ) < μ (V m) := by
    refine hlimV.eventually (Ioi_mem_nhds ?_)
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  obtain ⟨m, hm⟩ := hmem.exists
  let m' := max m 1
  have hm' : ENNReal.ofReal (1 - δ) < μ (V m') :=
    lt_of_lt_of_le hm (measure_mono (hVmono (le_max_left m 1)))
  have hμreal' : 1 - δ < μ.real (V m') := by
    have hfin : μ (V m') ≠ ⊤ := measure_ne_top μ (V m')
    rw [← ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - δ)]
    exact (ENNReal.toReal_lt_toReal (ENNReal.ofReal_ne_top) hfin).mpr hm'
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    tendsto_decoratedCodeLaw_fst (hVopen m')
  have hliminf : ENNReal.ofReal (1 - δ) <
      atTop.liminf (fun n : ℕ => (((decoratedCodeLaw n).map Prod.fst :
        ProbabilityMeasure C(I, ℝ)) : Measure C(I, ℝ)) (V m')) := by
    have hle : μ (V m') ≤ atTop.liminf (fun n : ℕ =>
        (((decoratedCodeLaw n).map Prod.fst : ProbabilityMeasure C(I, ℝ)) :
          Measure C(I, ℝ)) (V m')) := hport
    exact hm'.trans_le hle
  have hev := eventually_lt_of_lt_liminf hliminf
  refine ⟨(m' : ℝ), by positivity, ?_⟩
  filter_upwards [hev] with n hn
  have hgood : (1 : ℝ) - δ <
      ((((decoratedCodeLaw n).map Prod.fst : ProbabilityMeasure C(I, ℝ)) :
        Measure C(I, ℝ))).real (V m') := by
    have hfin : (((decoratedCodeLaw n).map Prod.fst : ProbabilityMeasure C(I, ℝ)) :
        Measure C(I, ℝ)) (V m') ≠ ⊤ := measure_ne_top _ (V m')
    rw [← ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - δ)]
    exact (ENNReal.toReal_lt_toReal (ENNReal.ofReal_ne_top) hfin).mpr hn
  have hcompl : ((((decoratedCodeLaw n).map Prod.fst : ProbabilityMeasure C(I, ℝ)) :
      Measure C(I, ℝ))).real (V m')ᶜ =
      1 - ((((decoratedCodeLaw n).map Prod.fst : ProbabilityMeasure C(I, ℝ)) :
        Measure C(I, ℝ))).real (V m') := by
    rw [measureReal_compl (hVopen m').measurableSet, probReal_univ]
  have hbad : ((((decoratedCodeLaw n).map Prod.fst : ProbabilityMeasure C(I, ℝ)) :
      Measure C(I, ℝ))).real (V m')ᶜ < δ := by linarith
  have hmap : ((((decoratedCodeLaw n).map Prod.fst : ProbabilityMeasure C(I, ℝ)) :
      Measure C(I, ℝ))).real (V m')ᶜ =
      (uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2))).real
        {T : DecoratedTree (n + 2) | (m' : ℝ) ≤ ‖T.scaledContour‖} := by
    rw [decoratedCodeLaw_fst_measure_eq n]
    rw [measureReal_def, measureReal_def, Measure.map_apply measurable_from_top
      (hVopen m').measurableSet.compl]
    have hset : (fun T : DecoratedTree (n + 2) => T.scaledContour) ⁻¹' (V m')ᶜ =
        {T : DecoratedTree (n + 2) | (m' : ℝ) ≤ ‖T.scaledContour‖} := by
      ext T
      simp [V, not_lt]
    rw [hset]
  rwa [hmap] at hbad

/-- The interval-minimum quadratic form is nonnegative under the Brownian excursion law. -/
private lemma ae_intervalMinForm_nonneg_excursion {k : ℕ} (t : Fin k → I) (θ : Fin k → ℝ) :
    ∀ᵐ e ∂(StandardBrownianExcursion.law : Measure C(I, ℝ)), 0 ≤ intervalMinForm t θ e := by
  let S1 : ℝ := ∑ i, |θ i|
  have ha_tendsto : Tendsto
      (fun n : ℕ => (triangulationScale (n + 3) ^ 2 / 2) * S1 ^ 2) atTop (𝓝 0) := by
    have hb := tendsto_triangulationScale_zero
    have hsq : Tendsto (fun n : ℕ => triangulationScale (n + 3) ^ 2) atTop (𝓝 0) := by
      simpa using hb.pow 2
    have := (hsq.div_const 2).mul_const (S1 ^ 2)
    simpa using this
  have hU_null : ∀ m : ℕ,
      (StandardBrownianExcursion.law : Measure C(I, ℝ))
        {e | intervalMinForm t θ e < -(1 / ((m : ℝ) + 1))} = 0 := by
    intro m
    let ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := by dsimp [ε]; positivity
    let U : Set C(I, ℝ) := {e | intervalMinForm t θ e < -ε}
    have hUopen : IsOpen U := isOpen_Iio.preimage (continuous_intervalMinForm t θ)
    have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      tendsto_decoratedCodeLaw_fst hUopen
    have hzero_event : ∀ᶠ n in atTop,
        (((decoratedCodeLaw n).map Prod.fst : ProbabilityMeasure C(I, ℝ)) :
          Measure C(I, ℝ)) U = 0 := by
      filter_upwards [ha_tendsto.eventually (Iio_mem_nhds hε)] with n hn
      rw [decoratedCodeLaw_fst_measure_eq n]
      rw [Measure.map_apply measurable_from_top hUopen.measurableSet]
      have hpre : (fun T : DecoratedTree (n + 2) => T.scaledContour) ⁻¹' U = ∅ := by
        ext T
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hmem
        have hnonneg : 0 ≤ gridQuadratic t θ T := gridQuadratic_nonneg T t θ
        have habs := abs_gridQuadratic_sub_intervalMinForm T t θ
        have hn' : (triangulationScale (n + 3) ^ 2 / 2) * (∑ i, |θ i|) ^ 2 < ε := by
          simpa [S1] using hn
        have hlow : -((triangulationScale (n + 3) ^ 2 / 2) * (∑ i, |θ i|) ^ 2) ≤
            intervalMinForm t θ T.scaledContour := by
          have h1 := (abs_le.mp habs).2
          linarith
        have hmem' : intervalMinForm t θ T.scaledContour < -ε := hmem
        linarith
      rw [hpre, measure_empty]
    have htoward0 : Tendsto (fun n : ℕ =>
        (((decoratedCodeLaw n).map Prod.fst : ProbabilityMeasure C(I, ℝ)) :
          Measure C(I, ℝ)) U) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hzero_event.mono fun n hn => hn.symm)
    have hliminf : atTop.liminf (fun n : ℕ =>
        (((decoratedCodeLaw n).map Prod.fst : ProbabilityMeasure C(I, ℝ)) :
          Measure C(I, ℝ)) U) = 0 := htoward0.liminf_eq
    have hle : (StandardBrownianExcursion.law : Measure C(I, ℝ)) U ≤ 0 := by
      calc (StandardBrownianExcursion.law : Measure C(I, ℝ)) U
          ≤ atTop.liminf (fun n : ℕ =>
              (((decoratedCodeLaw n).map Prod.fst : ProbabilityMeasure C(I, ℝ)) :
                Measure C(I, ℝ)) U) := hport
        _ = 0 := hliminf
    exact le_antisymm hle bot_le
  have hbad : (StandardBrownianExcursion.law : Measure C(I, ℝ))
      {e | intervalMinForm t θ e < 0} = 0 := by
    let Bad : Set C(I, ℝ) := {e | intervalMinForm t θ e < 0}
    have hcover : Bad ⊆ ⋃ m : ℕ,
        {e | intervalMinForm t θ e < -(1 / ((m : ℝ) + 1))} := by
      intro e he
      have he' : intervalMinForm t θ e < 0 := he
      have hε : 0 < -intervalMinForm t θ e := by linarith
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      refine Set.mem_iUnion.mpr ⟨m, ?_⟩
      simp only [Set.mem_ofPred_eq] at hm ⊢
      linarith
    exact measure_mono_null hcover (measure_iUnion_null hU_null)
  exact ae_iff.mpr (by simpa using hbad)

private lemma abs_sub_max_zero_le {q r Δ : ℝ} (hq : 0 ≤ q) (_hΔ0 : 0 ≤ Δ)
    (h : |q - r| ≤ Δ) : |q - max 0 r| ≤ Δ := by
  rw [abs_le] at h ⊢
  constructor
  · by_cases hr : 0 ≤ r
    · rw [max_eq_right hr]; exact h.1
    · rw [max_eq_left (le_of_not_ge hr)]
      have hneg : r ≤ 0 := le_of_not_ge hr
      linarith [hq, _hΔ0, h.1]
  · by_cases hr : 0 ≤ r
    · rw [max_eq_right hr]; exact h.2
    · rw [max_eq_left (le_of_not_ge hr)]
      have hneg : r < 0 := lt_of_not_ge hr
      linarith [h.2, hneg]

private lemma inner_integral_sub_gaussian_le {n k : ℕ} (tt : Fin k → I) (θ : Fin k → ℝ)
    (f : C(I, ℝ) →ᵇ ℂ) (hnθ : ∑ j, |triangulationScale (n + 3) * θ j| ≤ 1)
    (tree : PlaneTreeWithEdges (n + 1)) :
    ‖∫ δ, f (scaledContourOfTree tree) * Complex.exp (Complex.I *
          (∑ j, (triangulationScale (n + 3) * θ j) *
            (decorationLabel tree.1 δ (contourVertex tree.1
              ⌊((2 * (n + 1) : ℕ) : ℝ) * (tt j : ℝ)⌋₊) : ℝ) : ℝ))
        ∂(decorationLaw tree.1 : Measure _) -
      f (scaledContourOfTree tree) *
        (Real.exp (-(gridQuadraticOfTree tt θ tree / 2)) : ℂ)‖ ≤
    min (2 * ‖f‖) (‖f‖ * ((∑ j, |triangulationScale (n + 3) * θ j|) ^ 2 +
      (∑ j, |triangulationScale (n + 3) * θ j|) ^ 3 *
        ∑ j, (tree.1.contourAt ⌊((2 * (n + 1) : ℕ) : ℝ) * (tt j : ℝ)⌋₊ : ℝ))) := by
  let b : ℝ := triangulationScale (n + 3)
  let idx : Fin k → ℕ := fun j => ⌊((2 * (n + 1) : ℕ) : ℝ) * (tt j : ℝ)⌋₊
  have hb0 : 0 ≤ b := (triangulationScale_pos (by omega)).le
  have hR : ∀ j, idx j ≤ 2 * (tree.1.size - 1) := by
    intro j
    rw [tree.2]
    have hle : ((2 * (n + 1) : ℕ) : ℝ) * (tt j : ℝ) ≤ ((2 * (n + 1) : ℕ) : ℝ) := by
      calc ((2 * (n + 1) : ℕ) : ℝ) * (tt j : ℝ)
          ≤ ((2 * (n + 1) : ℕ) : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (tt j).2.2 (Nat.cast_nonneg _)
        _ = ((2 * (n + 1) : ℕ) : ℝ) := mul_one _
    exact Nat.floor_le_of_le hle
  let T0 : DecoratedTree (n + 2) := decoratedTreeOf tree (fun _ => Classical.arbitrary _)
  have hT0plane : T0.plane = tree := Subtype.ext rfl
  have htree_eq : T0.tree = tree.1 := rfl
  have hquad_eq : gridQuadraticOfTree tt θ tree = (b ^ 2 / 2) *
      ∑ i, ∑ j, θ i * θ j * (contourMin tree.1 (idx i) (idx j) : ℝ) := by
    have h1 : gridQuadraticOfTree tt θ tree = gridQuadratic tt θ T0 := by
      rw [gridQuadratic_eq_ofTree T0 tt θ, hT0plane]
    rw [h1, gridQuadratic_eq_contourMin]
    rfl
  have hexp_eq : -(∑ i, ∑ j, (b * θ i) * (b * θ j) *
      (contourMin tree.1 (idx i) (idx j) : ℝ)) / 4 =
      -(gridQuadraticOfTree tt θ tree / 2) := by
    rw [hquad_eq]
    have hsum : ∑ i, ∑ j, (b * θ i) * (b * θ j) *
        (contourMin tree.1 (idx i) (idx j) : ℝ) =
        b ^ 2 * ∑ i, ∑ j, θ i * θ j * (contourMin tree.1 (idx i) (idx j) : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum]
    ring
  let Iinner : ℂ := ∫ δ, Complex.exp (Complex.I *
      (∑ j, (b * θ j) * (decorationLabel tree.1 δ (contourVertex tree.1 (idx j)) : ℝ) : ℝ))
      ∂(decorationLaw tree.1 : Measure _)
  let E : ℂ := (Real.exp (-(gridQuadraticOfTree tt θ tree / 2)) : ℂ)
  have hmain : ‖Iinner - E‖ ≤
      (∑ j, |b * θ j|) ^ 2 + (∑ j, |b * θ j|) ^ 3 *
        ∑ j, (tree.1.contourAt (idx j) : ℝ) := by
    have h := norm_integral_cexp_label_sub_le tree.1 idx hR (fun j => b * θ j) hnθ
    rw [hexp_eq] at h
    exact h
  have hI_le : ‖Iinner‖ ≤ 1 := by
    change ‖∫ δ : (∀ u : tree.1.Vertex, Decoration (outdegree u)),
        Complex.exp (Complex.I * (∑ j, (b * θ j) *
          (decorationLabel tree.1 δ (contourVertex tree.1 (idx j)) : ℝ) : ℝ))
        ∂(decorationLaw tree.1 : Measure _)‖ ≤ 1
    refine (norm_integral_le_of_norm_le_const (C := 1)
      (Filter.Eventually.of_forall fun δ => ?_)).trans ?_
    · rw [Complex.norm_exp_I_mul_ofReal]
    · simp
  have hE_le : ‖E‖ ≤ 1 := by
    simpa [E, neg_div] using norm_exp_neg_half_le_one (gridQuadraticOfTree_nonneg tree tt θ)
  have hI_sub_E : ‖Iinner - E‖ ≤ 2 := by
    calc ‖Iinner - E‖ ≤ ‖Iinner‖ + ‖E‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add hI_le hE_le
      _ = 2 := by norm_num
  have hf_eq : (∫ δ, f (scaledContourOfTree tree) * Complex.exp (Complex.I *
        (∑ j, (b * θ j) * (decorationLabel tree.1 δ (contourVertex tree.1 (idx j)) : ℝ) : ℝ))
        ∂(decorationLaw tree.1 : Measure _)) = f (scaledContourOfTree tree) * Iinner := by
    rw [integral_const_mul]
  change ‖(∫ δ, f (scaledContourOfTree tree) * Complex.exp (Complex.I *
        (∑ j, (triangulationScale (n + 3) * θ j) *
          (decorationLabel tree.1 δ (contourVertex tree.1
            ⌊((2 * (n + 1) : ℕ) : ℝ) * (tt j : ℝ)⌋₊) : ℝ) : ℝ))
        ∂(decorationLaw tree.1 : Measure _)) -
      f (scaledContourOfTree tree) * E‖ ≤ _
  rw [hf_eq, ← mul_sub, norm_mul]
  apply le_min
  · calc ‖f (scaledContourOfTree tree)‖ * ‖Iinner - E‖
        ≤ ‖f‖ * 2 := by
          apply mul_le_mul (f.norm_coe_le_norm _) hI_sub_E (norm_nonneg _) (norm_nonneg _)
      _ = 2 * ‖f‖ := by ring
  · have hmain' : ‖Iinner - E‖ ≤
        (∑ j, |triangulationScale (n + 3) * θ j|) ^ 2 +
        (∑ j, |triangulationScale (n + 3) * θ j|) ^ 3 *
          ∑ j, (tree.1.contourAt ⌊((2 * (n + 1) : ℕ) : ℝ) * (tt j : ℝ)⌋₊ : ℝ) := by
      simpa [b, idx] using hmain
    calc ‖f (scaledContourOfTree tree)‖ * ‖Iinner - E‖
        ≤ ‖f‖ * ‖Iinner - E‖ :=
          mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)
      _ ≤ ‖f‖ * ((∑ j, |triangulationScale (n + 3) * θ j|) ^ 2 +
            (∑ j, |triangulationScale (n + 3) * θ j|) ^ 3 *
              ∑ j, (tree.1.contourAt ⌊((2 * (n + 1) : ℕ) : ℝ) * (tt j : ℝ)⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left hmain' (norm_nonneg _)

private lemma norm_cexp_sub_cexp_le (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ |x - y| := by
  have hfactor : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ)) =
      Complex.exp (Complex.I * (y : ℂ)) *
        (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfactor, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  simpa [Complex.norm_real, Real.norm_eq_abs] using
    Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)

private lemma norm_integrand_sub_grid_le {n k : ℕ} (tt : Fin k → I) (θ : Fin k → ℝ)
    (f : C(I, ℝ) →ᵇ ℂ) (T : DecoratedTree (n + 2)) :
    ‖f T.scaledContour * Complex.exp (Complex.I * (∑ j, θ j * T.scaledLabels (tt j) : ℝ)) -
      f T.scaledContour * Complex.exp (Complex.I * (∑ j, (triangulationScale (n + 3) * θ j) *
        (T.cornerLabel ⌊((2 * (n + 1) : ℕ) : ℝ) * (tt j : ℝ)⌋₊ : ℝ) : ℝ))‖ ≤
      ‖f‖ * (triangulationScale (n + 3) * (∑ j, |θ j|)) := by
  let b : ℝ := triangulationScale (n + 3)
  have hb0 : 0 ≤ b := (triangulationScale_pos (by omega)).le
  let x1 : ℝ := ∑ j, θ j * T.scaledLabels (tt j)
  let x2 : ℝ := ∑ j, (b * θ j) *
    (T.cornerLabel ⌊((2 * (n + 1) : ℕ) : ℝ) * (tt j : ℝ)⌋₊ : ℝ)
  have hfactor :
      f T.scaledContour * Complex.exp (Complex.I * (∑ j, θ j * T.scaledLabels (tt j) : ℝ)) -
        f T.scaledContour * Complex.exp (Complex.I * (∑ j, (triangulationScale (n + 3) * θ j) *
          (T.cornerLabel ⌊((2 * (n + 1) : ℕ) : ℝ) * (tt j : ℝ)⌋₊ : ℝ) : ℝ)) =
      f T.scaledContour * (Complex.exp (Complex.I * (x1 : ℂ)) -
        Complex.exp (Complex.I * (x2 : ℂ))) := by
    dsimp [x1, x2, b]
    ring
  rw [hfactor, norm_mul]
  have hexp_le := norm_cexp_sub_cexp_le x1 x2
  have hdiff_le : |x1 - x2| ≤ b * (∑ j, |θ j|) := by
    dsimp [x1, x2]
    rw [← Finset.sum_sub_distrib]
    calc |∑ j, (θ j * T.scaledLabels (tt j) - (b * θ j) *
            (T.cornerLabel ⌊((2 * (n + 1) : ℕ) : ℝ) * (tt j : ℝ)⌋₊ : ℝ))|
        ≤ ∑ j, |θ j * T.scaledLabels (tt j) - (b * θ j) *
            (T.cornerLabel ⌊((2 * (n + 1) : ℕ) : ℝ) * (tt j : ℝ)⌋₊ : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |θ j| * b := by
          apply Finset.sum_le_sum
          intro j _
          have h := abs_scaledLabels_sub_floor_le T (tt j)
          have hrewrite : θ j * T.scaledLabels (tt j) - (b * θ j) *
              (T.cornerLabel ⌊((2 * (n + 1) : ℕ) : ℝ) * (tt j : ℝ)⌋₊ : ℝ) =
              θ j * (T.scaledLabels (tt j) - b *
                (T.cornerLabel ⌊((2 * (n + 1) : ℕ) : ℝ) * (tt j : ℝ)⌋₊ : ℝ)) := by ring
          rw [hrewrite, abs_mul]
          exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = b * (∑ j, |θ j|) := by
          rw [← Finset.sum_mul]
          ring
  calc ‖f T.scaledContour‖ * ‖Complex.exp (Complex.I * (x1 : ℂ)) -
        Complex.exp (Complex.I * (x2 : ℂ))‖
      ≤ ‖f‖ * |x1 - x2| := by
        exact mul_le_mul (f.norm_coe_le_norm _) hexp_le (norm_nonneg _) (norm_nonneg _)
    _ ≤ ‖f‖ * (b * (∑ j, |θ j|)) := by
        exact mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg _)

private lemma norm_U_sub_Ugrid_le {k : ℕ} (tt : Fin k → I) (θ : Fin k → ℝ)
    (f : C(I, ℝ) →ᵇ ℂ) (n : ℕ) :
    ‖(∫ T : DecoratedTree (n + 2), f T.scaledContour *
        Complex.exp (Complex.I * (∑ j, θ j * T.scaledLabels (tt j) : ℝ))
        ∂(uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2)))) -
      (∫ T : DecoratedTree (n + 2), f T.scaledContour *
        Complex.exp (Complex.I * (∑ j, (triangulationScale (n + 3) * θ j) *
          (T.cornerLabel ⌊((2 * (n + 1) : ℕ) : ℝ) * (tt j : ℝ)⌋₊ : ℝ) : ℝ))
        ∂(uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2))))‖ ≤
    ‖f‖ * (triangulationScale (n + 3) * (∑ j, |θ j|)) := by
  let μ : Measure (DecoratedTree (n + 2)) := uniformLaw (DecoratedTree (n + 2))
  let F : DecoratedTree (n + 2) → ℂ := fun T => f T.scaledContour *
    Complex.exp (Complex.I * (∑ j, θ j * T.scaledLabels (tt j) : ℝ))
  let G : DecoratedTree (n + 2) → ℂ := fun T => f T.scaledContour *
    Complex.exp (Complex.I * (∑ j, (triangulationScale (n + 3) * θ j) *
      (T.cornerLabel ⌊((2 * (n + 1) : ℕ) : ℝ) * (tt j : ℝ)⌋₊ : ℝ) : ℝ))
  calc ‖(∫ T, F T ∂μ) - (∫ T, G T ∂μ)‖
      = ‖∫ T, (F T - G T) ∂μ‖ := by
        rw [integral_sub (Integrable.of_finite) (Integrable.of_finite)]
    _ ≤ ∫ T, ‖F T - G T‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ T, ‖f‖ * (triangulationScale (n + 3) * (∑ j, |θ j|)) ∂μ := by
        apply integral_mono Integrable.of_finite Integrable.of_finite
        intro T
        exact norm_integrand_sub_grid_le tt θ f T
    _ = ‖f‖ * (triangulationScale (n + 3) * (∑ j, |θ j|)) := by
        rw [integral_const, probReal_univ, one_smul]

private lemma norm_Ugrid_sub_V_le {k : ℕ} (tt : Fin k → I) (θ : Fin k → ℝ)
    (f : C(I, ℝ) →ᵇ ℂ) (n : ℕ)
    (hnθ : ∑ j, |triangulationScale (n + 3) * θ j| ≤ 1) :
    ‖(∫ T : DecoratedTree (n + 2), f T.scaledContour *
        Complex.exp (Complex.I * (∑ j, (triangulationScale (n + 3) * θ j) *
          (T.cornerLabel ⌊((2 * (n + 1) : ℕ) : ℝ) * (tt j : ℝ)⌋₊ : ℝ) : ℝ))
        ∂(uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2)))) -
      (∫ T : DecoratedTree (n + 2), f T.scaledContour *
        (Real.exp (-(gridQuadratic tt θ T / 2)) : ℂ)
        ∂(uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2))))‖ ≤
    ∫ T : DecoratedTree (n + 2),
      min (2 * ‖f‖) (‖f‖ * ((∑ j, |triangulationScale (n + 3) * θ j|) ^ 2 +
        (∑ j, |triangulationScale (n + 3) * θ j|) ^ 3 *
          ∑ j, (T.tree.contourAt ⌊((2 * (n + 1) : ℕ) : ℝ) * (tt j : ℝ)⌋₊ : ℝ)))
      ∂(uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2))) := by
  let μ : Measure (DecoratedTree (n + 2)) := uniformLaw (DecoratedTree (n + 2))
  let ν : Measure (PlaneTreeWithEdges (n + 1)) := planeTreeLaw (n + 1)
  let UgridInt : DecoratedTree (n + 2) → ℂ := fun T => f T.scaledContour *
    Complex.exp (Complex.I * (∑ j, (triangulationScale (n + 3) * θ j) *
      (T.cornerLabel ⌊((2 * (n + 1) : ℕ) : ℝ) * (tt j : ℝ)⌋₊ : ℝ) : ℝ))
  let VInt : DecoratedTree (n + 2) → ℂ := fun T =>
    f T.scaledContour * (Real.exp (-(gridQuadratic tt θ T / 2)) : ℂ)
  let F1 : PlaneTreeWithEdges (n + 1) → ℂ := fun tree =>
    ∫ δ, f (scaledContourOfTree tree) * Complex.exp (Complex.I * (∑ j,
      (triangulationScale (n + 3) * θ j) *
        (decorationLabel tree.1 δ (contourVertex tree.1
          ⌊((2 * (n + 1) : ℕ) : ℝ) * (tt j : ℝ)⌋₊) : ℝ) : ℝ))
      ∂(decorationLaw tree.1 : Measure _)
  let F2 : PlaneTreeWithEdges (n + 1) → ℂ := fun tree =>
    f (scaledContourOfTree tree) * (Real.exp (-(gridQuadraticOfTree tt θ tree / 2)) : ℂ)
  have hUstep : ∀ (tree : PlaneTreeWithEdges (n + 1))
      (δ : ∀ u : tree.1.Vertex, Decoration (outdegree u)),
      UgridInt (decoratedTreeOf tree δ) = f (scaledContourOfTree tree) *
        Complex.exp (Complex.I * (∑ j, (triangulationScale (n + 3) * θ j) *
          (decorationLabel tree.1 δ (contourVertex tree.1
            ⌊((2 * (n + 1) : ℕ) : ℝ) * (tt j : ℝ)⌋₊) : ℝ) : ℝ)) := by
    intro tree δ
    rfl
  have hVstep : ∀ (tree : PlaneTreeWithEdges (n + 1))
      (δ : ∀ u : tree.1.Vertex, Decoration (outdegree u)),
      VInt (decoratedTreeOf tree δ) = F2 tree := by
    intro tree δ
    rfl
  have hUgrid_eq : (∫ T, UgridInt T ∂μ) = ∫ tree, F1 tree ∂ν := by
    dsimp [μ, ν]
    rw [integral_uniformLaw_decoratedTree (n + 1)]
    apply integral_congr_ae
    filter_upwards with tree
    apply integral_congr_ae
    filter_upwards with δ
    exact hUstep tree δ
  have hV_eq : (∫ T, VInt T ∂μ) = ∫ tree, F2 tree ∂ν := by
    dsimp [μ, ν]
    rw [integral_uniformLaw_decoratedTree (n + 1)]
    apply integral_congr_ae
    filter_upwards with tree
    have hconst : (fun δ : (∀ u : tree.1.Vertex, Decoration (outdegree u)) =>
        VInt (decoratedTreeOf tree δ)) = fun _ => F2 tree := by
      funext δ
      exact hVstep tree δ
    rw [hconst, integral_const, probReal_univ, one_smul]
  have hmono : (∫ tree, ‖F1 tree - F2 tree‖ ∂ν) ≤
      ∫ tree : PlaneTreeWithEdges (n + 1),
        min (2 * ‖f‖) (‖f‖ * ((∑ j, |triangulationScale (n + 3) * θ j|) ^ 2 +
          (∑ j, |triangulationScale (n + 3) * θ j|) ^ 3 *
            ∑ j, (tree.1.contourAt ⌊((2 * (n + 1) : ℕ) : ℝ) * (tt j : ℝ)⌋₊ : ℝ)))
        ∂ν := by
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro tree
    exact inner_integral_sub_gaussian_le tt θ f hnθ tree
  calc ‖(∫ T, UgridInt T ∂μ) - (∫ T, VInt T ∂μ)‖
      = ‖(∫ tree, F1 tree ∂ν) - (∫ tree, F2 tree ∂ν)‖ := by rw [hUgrid_eq, hV_eq]
    _ = ‖∫ tree, (F1 tree - F2 tree) ∂ν‖ := by
        rw [integral_sub (Integrable.of_finite) (Integrable.of_finite)]
    _ ≤ ∫ tree, ‖F1 tree - F2 tree‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ tree : PlaneTreeWithEdges (n + 1),
          min (2 * ‖f‖) (‖f‖ * ((∑ j, |triangulationScale (n + 3) * θ j|) ^ 2 +
            (∑ j, |triangulationScale (n + 3) * θ j|) ^ 3 *
              ∑ j, (tree.1.contourAt ⌊((2 * (n + 1) : ℕ) : ℝ) * (tt j : ℝ)⌋₊ : ℝ)))
          ∂ν := hmono
    _ = ∫ T : DecoratedTree (n + 2),
          min (2 * ‖f‖) (‖f‖ * ((∑ j, |triangulationScale (n + 3) * θ j|) ^ 2 +
            (∑ j, |triangulationScale (n + 3) * θ j|) ^ 3 *
              ∑ j, (T.tree.contourAt ⌊((2 * (n + 1) : ℕ) : ℝ) * (tt j : ℝ)⌋₊ : ℝ)))
          ∂μ := by
        dsimp [μ, ν]
        rw [integral_planeTreeLaw_eq (m := n + 1) (fun tree : PlaneTree =>
          min (2 * ‖f‖) (‖f‖ * ((∑ j, |triangulationScale (n + 3) * θ j|) ^ 2 +
            (∑ j, |triangulationScale (n + 3) * θ j|) ^ 3 *
              ∑ j, (tree.contourAt ⌊((2 * (n + 1) : ℕ) : ℝ) * (tt j : ℝ)⌋₊ : ℝ))))]

private lemma scaledContour_contourFloor {n : ℕ} (T : DecoratedTree (n + 2)) (s : I) :
    T.scaledContour (contourFloor T s) =
      (triangulationScale (n + 3) ^ 2 / 2) *
        (T.tree.contourAt ⌊((2 * (n + 1) : ℕ) : ℝ) * (s : ℝ)⌋₊ : ℝ) := by
  have hlen : T.tree.contour.length = 2 * (n + 1) + 1 := by
    rw [PlaneTree.length_contour, T.size_eq]
    omega
  have hi_lt : ⌊((2 * (n + 1) : ℕ) : ℝ) * (s : ℝ)⌋₊ < T.tree.contour.length := by
    rw [hlen]
    have hle : ((2 * (n + 1) : ℕ) : ℝ) * (s : ℝ) ≤ ((2 * (n + 1) : ℕ) : ℝ) := by
      calc ((2 * (n + 1) : ℕ) : ℝ) * (s : ℝ)
          ≤ ((2 * (n + 1) : ℕ) : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left s.2.2 (Nat.cast_nonneg _)
        _ = ((2 * (n + 1) : ℕ) : ℝ) := mul_one _
    have h := Nat.floor_le_of_le hle
    omega
  unfold DecoratedTree.scaledContour contourFloor
  rw [ContinuousMap.smul_apply, smul_eq_mul, PlaneTree.contourFunction_contourTime]
  congr 2
  rw [PlaneTree.contourAt]
  exact (List.getD_eq_getElem T.tree.contour 0 hi_lt).symm

private lemma norm_V_sub_K_le {k : ℕ} (tt : Fin k → I) (θ : Fin k → ℝ)
    (f : C(I, ℝ) →ᵇ ℂ) (g : C(I, ℝ) →ᵇ ℂ)
    (hg : ∀ e, g e = f e * (Real.exp (-(max 0 (intervalMinForm tt θ e)) / 2) : ℂ))
    (n : ℕ) :
    ‖(∫ T : DecoratedTree (n + 2), f T.scaledContour *
        (Real.exp (-(gridQuadratic tt θ T / 2)) : ℂ)
        ∂(uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2)))) -
      (∫ T : DecoratedTree (n + 2), g T.scaledContour
        ∂(uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2))))‖ ≤
    ‖f‖ * ((triangulationScale (n + 3) ^ 2 / 2) * (∑ j, |θ j|) ^ 2 / 2) := by
  let Δ : ℝ := (triangulationScale (n + 3) ^ 2 / 2) * (∑ j, |θ j|) ^ 2
  have hΔ0 : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hpoint : ∀ T : DecoratedTree (n + 2),
      ‖f T.scaledContour * (Real.exp (-(gridQuadratic tt θ T / 2)) : ℂ) -
        g T.scaledContour‖ ≤ ‖f‖ * (Δ / 2) := by
    intro T
    have hq : 0 ≤ gridQuadratic tt θ T := gridQuadratic_nonneg T tt θ
    have hr0 : 0 ≤ max 0 (intervalMinForm tt θ T.scaledContour) := le_max_left _ _
    have hab : |gridQuadratic tt θ T - intervalMinForm tt θ T.scaledContour| ≤ Δ :=
      abs_gridQuadratic_sub_intervalMinForm T tt θ
    have hmax : |gridQuadratic tt θ T -
        max 0 (intervalMinForm tt θ T.scaledContour)| ≤ Δ :=
      abs_sub_max_zero_le hq hΔ0 hab
    have hexp : ‖(Real.exp (-(gridQuadratic tt θ T / 2)) : ℂ) -
        (Real.exp (-(max 0 (intervalMinForm tt θ T.scaledContour)) / 2) : ℂ)‖ ≤ Δ / 2 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h2 : |gridQuadratic tt θ T -
          max 0 (intervalMinForm tt θ T.scaledContour)| / 2 ≤ Δ / 2 :=
        div_le_div_of_nonneg_right hmax (by norm_num)
      simpa only [neg_div] using (abs_exp_neg_half_sub_le hq hr0).trans h2
    rw [hg T.scaledContour]
    rw [← mul_sub, norm_mul]
    exact mul_le_mul (f.norm_coe_le_norm _) hexp (norm_nonneg _) (norm_nonneg _)
  let μ : Measure (DecoratedTree (n + 2)) := uniformLaw (DecoratedTree (n + 2))
  calc ‖(∫ T, f T.scaledContour * (Real.exp (-(gridQuadratic tt θ T / 2)) : ℂ) ∂μ) -
        (∫ T, g T.scaledContour ∂μ)‖
      = ‖∫ T, (f T.scaledContour * (Real.exp (-(gridQuadratic tt θ T / 2)) : ℂ) -
          g T.scaledContour) ∂μ‖ := by
        rw [integral_sub (Integrable.of_finite) (Integrable.of_finite)]
    _ ≤ ∫ T, ‖f T.scaledContour * (Real.exp (-(gridQuadratic tt θ T / 2)) : ℂ) -
          g T.scaledContour‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ T, ‖f‖ * (Δ / 2) ∂μ := by
        apply integral_mono Integrable.of_finite Integrable.of_finite
        intro T
        exact hpoint T
    _ = ‖f‖ * (Δ / 2) := by
        rw [integral_const, probReal_univ, one_smul]

/-- **Characteristic functions of the rescaled labels of decorated trees.** The joint mean of a
bounded continuous function of the contour and the characteristic function of the rescaled labels
converges to that for the Brownian excursion and the Gaussian vector with covariance `min e` over
the intervals between times. -/
theorem tendsto_integral_decoratedCode_cexp {k : ℕ} (t : Fin k → I) (θ : Fin k → ℝ)
    (f : BoundedContinuousFunction C(I, ℝ) ℂ) :
    Tendsto (fun n : ℕ => ∫ p, f p.1 * Complex.exp (Complex.I * (∑ j, θ j * p.2 (t j) : ℝ))
        ∂(decoratedCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ))))
      atTop (𝓝 (∫ e, f e *
        (Real.exp (-(∑ i, ∑ j, θ i * θ j * intervalMin e (t i) (t j)) / 2) : ℂ)
        ∂(StandardBrownianExcursion.law : Measure C(I, ℝ)))) := by
  let μ : Measure C(I, ℝ) := (StandardBrownianExcursion.law : Measure C(I, ℝ))
  let S1 : ℝ := ∑ j, |θ j|
  let b : ℕ → ℝ := fun n => triangulationScale (n + 3)
  let J : ℕ → ℂ := fun n =>
    ∫ p, f p.1 * Complex.exp (Complex.I * (∑ j, θ j * p.2 (t j) : ℝ))
      ∂(decoratedCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ)))
  let U : ℕ → ℂ := fun n =>
    ∫ T : DecoratedTree (n + 2), f T.scaledContour *
      Complex.exp (Complex.I * (∑ j, θ j * T.scaledLabels (t j) : ℝ))
      ∂(uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2)))
  let Ugrid : ℕ → ℂ := fun n =>
    ∫ T : DecoratedTree (n + 2), f T.scaledContour *
      Complex.exp (Complex.I * (∑ j, (b n * θ j) *
        (T.cornerLabel ⌊((2 * (n + 1) : ℕ) : ℝ) * (t j : ℝ)⌋₊ : ℝ) : ℝ))
      ∂(uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2)))
  let V : ℕ → ℂ := fun n =>
    ∫ T : DecoratedTree (n + 2), f T.scaledContour *
      (Real.exp (-(gridQuadratic t θ T / 2)) : ℂ)
      ∂(uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2)))
  obtain ⟨g, hg⟩ := phiPlus_bcf t θ f
  let K : ℕ → ℂ := fun n =>
    ∫ T : DecoratedTree (n + 2), g T.scaledContour
      ∂(uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2)))
  let L : ℂ := ∫ e, f e * (Real.exp (-(intervalMinForm t θ e) / 2) : ℂ) ∂μ
  change Tendsto J atTop (𝓝 L)
  have hJU : ∀ n, J n = U n := by
    intro n
    have hGcont : Continuous (fun p : C(I, ℝ) × C(I, ℝ) =>
        f p.1 * Complex.exp (Complex.I * (∑ j, θ j * p.2 (t j) : ℝ))) := by
      refine (f.continuous.comp continuous_fst).mul ?_
      exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_finsetSum _ fun j _ =>
            continuous_const.mul ((continuous_eval_const (t j)).comp continuous_snd))))
    have h := integral_decoratedCodeLaw_eq n
      (fun p : C(I, ℝ) × C(I, ℝ) =>
        f p.1 * Complex.exp (Complex.I * (∑ j, θ j * p.2 (t j) : ℝ))) hGcont
    simpa [J, U, DecoratedTree.scaledCode] using h
  have hKlim_raw := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto
    (Ω := C(I, ℝ)) ℂ).mp tendsto_decoratedCodeLaw_fst g
  have hKlim : Tendsto (fun n : ℕ =>
      ∫ T : DecoratedTree (n + 2), g T.scaledContour
        ∂(uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2))))
      atTop (𝓝 (∫ e, g e ∂μ)) := by
    refine hKlim_raw.congr' (Filter.Eventually.of_forall fun n => ?_)
    exact integral_decoratedCodeLaw_fst (n := n) g
  have hL_eq : (∫ e, g e ∂μ) = L := by
    apply integral_congr_ae
    filter_upwards [ae_intervalMinForm_nonneg_excursion t θ] with e he
    rw [hg e]
    have hmax : max 0 (intervalMinForm t θ e) = intervalMinForm t θ e := max_eq_right he
    rw [hmax]
  have hKlim_L : Tendsto (fun n : ℕ =>
      ∫ T : DecoratedTree (n + 2), g T.scaledContour
        ∂(uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2))))
      atTop (𝓝 L) := by
    rwa [hL_eq] at hKlim
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hb_tendsto : Tendsto b atTop (𝓝 0) := by
    simpa [b] using tendsto_triangulationScale_zero
  have hbS_tendsto : Tendsto (fun n => b n * S1) atTop (𝓝 0) := by
    simpa using hb_tendsto.mul_const S1
  have hb2_tendsto : Tendsto (fun n => (b n) ^ 2) atTop (𝓝 0) := by
    simpa using hb_tendsto.pow 2
  have hev_hnθ : ∀ᶠ n in atTop, b n * S1 ≤ 1 := by
    filter_upwards [hbS_tendsto.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with n hn
    exact hn.le
  have hev_U : ∀ᶠ n in atTop, ‖f‖ * (b n * S1) < ε / 5 := by
    have h : Tendsto (fun n => ‖f‖ * (b n * S1)) atTop (𝓝 0) := by
      simpa using hbS_tendsto.const_mul ‖f‖
    exact h.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 5))
  have hev_VK : ∀ᶠ n in atTop, ‖f‖ * ((b n ^ 2 / 2) * S1 ^ 2 / 2) < ε / 5 := by
    have hb2S : Tendsto (fun n => (b n) ^ 2 * S1 ^ 2) atTop (𝓝 0) := by
      simpa using hb2_tendsto.mul_const (S1 ^ 2)
    have h : Tendsto (fun n => ‖f‖ * ((b n ^ 2 / 2) * S1 ^ 2 / 2)) atTop (𝓝 0) := by
      have hb2' : Tendsto (fun n => (b n) ^ 2 / 2) atTop (𝓝 0) := by
        simpa using hb2_tendsto.div_const 2
      have h0 := hb2'.mul_const (S1 ^ 2 / 2)
      have h' : Tendsto (fun n => ‖f‖ * ((b n ^ 2 / 2) * (S1 ^ 2 / 2))) atTop (𝓝 0) := by
        simpa using h0.const_mul ‖f‖
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h'
    exact h.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 5))
  let C : ℝ := 2 * ‖f‖
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  let δ : ℝ := min (1 / 2) (ε / (10 * (C + 1)))
  have hδ0 : 0 < δ := by
    dsimp [δ]
    exact lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hCδ : C * δ < ε / 10 := by
    have h1 : C * δ ≤ C * (ε / (10 * (C + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hC0
    have h2 : C * (ε / (10 * (C + 1))) < ε / 10 := by
      have heq : C * (ε / (10 * (C + 1))) = (C / (C + 1)) * (ε / 10) := by
        field_simp
      rw [heq]
      have hratio : C / (C + 1) < 1 := by
        rw [div_lt_one (by positivity : (0 : ℝ) < C + 1)]
        linarith
      simpa using mul_lt_mul_of_pos_right hratio (by positivity : (0 : ℝ) < ε / 10)
    exact lt_of_le_of_lt h1 h2
  obtain ⟨M, hM0, hev_M⟩ := exists_eventually_scaledContour_bound hδ0 hδ1
  let β : ℕ → ℝ := fun n => ‖f‖ * ((b n) ^ 2 * S1 ^ 2 +
    2 * (b n) * S1 ^ 3 * (k : ℝ) * M)
  have hβ_tendsto : Tendsto β atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (b n) ^ 2 * S1 ^ 2) atTop (𝓝 0) := by
      simpa using hb2_tendsto.mul_const (S1 ^ 2)
    have h2 : Tendsto (fun n => 2 * (b n) * S1 ^ 3 * (k : ℝ) * M) atTop (𝓝 0) := by
      have h := hb_tendsto.mul_const (2 * S1 ^ 3 * (k : ℝ) * M)
      simpa [mul_assoc, mul_comm, mul_left_comm] using h
    have := (h1.add h2).const_mul ‖f‖
    simpa [β, mul_add] using this
  have hev_β : ∀ᶠ n in atTop, β n < ε / 10 :=
    hβ_tendsto.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 10))
  have hev_K : ∀ᶠ n in atTop, dist (∫ T : DecoratedTree (n + 2), g T.scaledContour
      ∂(uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2)))) L < ε / 5 :=
    hKlim_L.eventually (Metric.ball_mem_nhds L (by positivity : (0 : ℝ) < ε / 5))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hev_hnθ.and (hev_U.and (hev_VK.and (hev_M.and (hev_β.and hev_K)))))
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨hnθ_le, hU_bound, hVK_bound, hMbad, hβn, hKdist⟩
  have hb_nonneg : 0 ≤ b n := (triangulationScale_pos (by omega)).le
  have hS1_nonneg : 0 ≤ S1 := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hsum_abs : ∑ j, |b n * θ j| = b n * S1 := by
    rw [show S1 = ∑ j, |θ j| from rfl, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [abs_mul, abs_of_nonneg hb_nonneg]
  have hnθ : ∑ j, |b n * θ j| ≤ 1 := by
    rw [hsum_abs]
    exact hnθ_le
  have hU_Ugrid : ‖U n - Ugrid n‖ < ε / 5 := by
    have h := norm_U_sub_Ugrid_le t θ f n
    have h' : ‖U n - Ugrid n‖ ≤ ‖f‖ * (b n * S1) := by
      simpa [U, Ugrid, b, S1] using h
    exact lt_of_le_of_lt h' hU_bound
  let idx : Fin k → ℕ := fun j => ⌊((2 * (n + 1) : ℕ) : ℝ) * (t j : ℝ)⌋₊
  let E : DecoratedTree (n + 2) → ℝ := fun T =>
    min (2 * ‖f‖) (‖f‖ * ((∑ j, |b n * θ j|) ^ 2 +
      (∑ j, |b n * θ j|) ^ 3 * ∑ j, (T.tree.contourAt (idx j) : ℝ)))
  have hscaled_sum : ∀ T : DecoratedTree (n + 2),
      (b n * S1) ^ 3 * ∑ j, (T.tree.contourAt (idx j) : ℝ) =
        2 * (b n) * S1 ^ 3 * ∑ j, T.scaledContour (contourFloor T (t j)) := by
    intro T
    have hL : (b n * S1) ^ 3 * ∑ j, (T.tree.contourAt (idx j) : ℝ) =
        ∑ j, (b n * S1) ^ 3 * (T.tree.contourAt (idx j) : ℝ) :=
      Finset.mul_sum _ _ _
    have hR : 2 * (b n) * S1 ^ 3 * ∑ j, T.scaledContour (contourFloor T (t j)) =
        ∑ j, 2 * (b n) * S1 ^ 3 * T.scaledContour (contourFloor T (t j)) :=
      Finset.mul_sum _ _ _
    rw [hL, hR]
    apply Finset.sum_congr rfl
    intro j _
    have h := scaledContour_contourFloor T (t j)
    dsimp [idx]
    rw [h]
    ring
  have hE_point : ∀ T : DecoratedTree (n + 2),
      E T = min (2 * ‖f‖) (‖f‖ * ((b n * S1) ^ 2 +
        2 * (b n) * S1 ^ 3 * ∑ j, T.scaledContour (contourFloor T (t j)))) := by
    intro T
    dsimp [E]
    rw [hsum_abs, hscaled_sum T]
  have hμ_n_prob : ∀ T : DecoratedTree (n + 2), ∀ x : I, 0 ≤ T.scaledContour x := by
    intro T x
    unfold DecoratedTree.scaledContour
    rw [ContinuousMap.smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity : (0 : ℝ) ≤ triangulationScale (n + 3) ^ 2 / 2)
      (PlaneTree.contourFunction_nonneg T.tree x)
  let B : Set (DecoratedTree (n + 2)) := {T | M ≤ ‖T.scaledContour‖}
  have hB : MeasurableSet B := MeasurableSet.of_discrete
  have hEmeas : AEStronglyMeasurable E
      (uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2))) :=
    Measurable.of_discrete.aestronglyMeasurable
  have hE0 : ∀ T, 0 ≤ E T := by
    intro T
    rw [hE_point T]
    apply le_min
    · positivity
    · apply mul_nonneg (norm_nonneg _)
      apply add_nonneg (sq_nonneg _)
      apply mul_nonneg
      · positivity
      · apply Finset.sum_nonneg
        intro j _
        exact hμ_n_prob T _
  have hβ0 : 0 ≤ β n := by
    dsimp [β]
    apply mul_nonneg (norm_nonneg _)
    apply add_nonneg
    · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    · have h2b : 0 ≤ 2 * b n := by positivity
      have hSb : 0 ≤ S1 ^ 3 := pow_nonneg hS1_nonneg 3
      have hkM : 0 ≤ (k : ℝ) * M := mul_nonneg (Nat.cast_nonneg k) hM0.le
      have hprod : 0 ≤ (2 * b n) * S1 ^ 3 := mul_nonneg h2b hSb
      have hprod2 : 0 ≤ ((2 * b n) * S1 ^ 3) * ((k : ℝ) * M) := mul_nonneg hprod hkM
      simpa [mul_assoc] using hprod2
  have hE_good : ∀ T, T ∉ B → E T ≤ β n := by
    intro T hTnot
    dsimp [B] at hTnot
    have hTlt : ‖T.scaledContour‖ < M := lt_of_not_ge hTnot
    have hsum_le : ∑ j, T.scaledContour (contourFloor T (t j)) ≤ (k : ℝ) * M := by
      calc ∑ j, T.scaledContour (contourFloor T (t j))
          ≤ ∑ _j : Fin k, M := by
              apply Finset.sum_le_sum
              intro j _
              have hle : T.scaledContour (contourFloor T (t j)) ≤ ‖T.scaledContour‖ := by
                have hnorm := T.scaledContour.norm_coe_le_norm (contourFloor T (t j))
                rw [Real.norm_eq_abs, abs_of_nonneg (hμ_n_prob T _)] at hnorm
                exact hnorm
              exact hle.trans hTlt.le
        _ = (k : ℝ) * M := by simp
    rw [hE_point T]
    refine (min_le_right _ _).trans ?_
    dsimp [β]
    apply mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hcoef : 0 ≤ 2 * (b n) * S1 ^ 3 := by positivity
    have hterm : 2 * (b n) * S1 ^ 3 * ∑ j, T.scaledContour (contourFloor T (t j)) ≤
        2 * (b n) * S1 ^ 3 * ((k : ℝ) * M) :=
      mul_le_mul_of_nonneg_left hsum_le hcoef
    linarith
  have hUgrid_V_le : ‖Ugrid n - V n‖ ≤
      ∫ T : DecoratedTree (n + 2), E T
        ∂(uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2))) := by
    have h := norm_Ugrid_sub_V_le t θ f n hnθ
    have hint_eq : (∫ T : DecoratedTree (n + 2), E T
          ∂(uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2)))) =
        ∫ T : DecoratedTree (n + 2),
          min (2 * ‖f‖) (‖f‖ * ((∑ j, |triangulationScale (n + 3) * θ j|) ^ 2 +
            (∑ j, |triangulationScale (n + 3) * θ j|) ^ 3 *
              ∑ j, (T.tree.contourAt ⌊((2 * (n + 1) : ℕ) : ℝ) * (t j : ℝ)⌋₊ : ℝ)))
          ∂(uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2))) := by
      apply integral_congr_ae
      filter_upwards with T
      dsimp [E, b, idx]
    rw [hint_eq]
    simpa [Ugrid, V, b] using h
  have hInt_le : (∫ T : DecoratedTree (n + 2), E T
        ∂(uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2)))) ≤
      β n + (2 * ‖f‖) *
        (uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2))).real B :=
    integral_le_of_bound_on_compl (C := 2 * ‖f‖) hB hEmeas hE0 hβ0
      (fun T => min_le_left _ _) hE_good
  have hInt_lt : (∫ T : DecoratedTree (n + 2), E T
        ∂(uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2)))) < ε / 5 := by
    have hC_le : (2 * ‖f‖) *
          (uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2))).real B ≤
        (2 * ‖f‖) * δ :=
      mul_le_mul_of_nonneg_left hMbad.le (by positivity)
    have h2 : β n + (2 * ‖f‖) * δ < ε / 5 := by
      have hC_eq : (2 * ‖f‖) = C := rfl
      rw [hC_eq]
      linarith
    linarith
  have hUgrid_V : ‖Ugrid n - V n‖ < ε / 5 := lt_of_le_of_lt hUgrid_V_le hInt_lt
  have hV_K : ‖V n - K n‖ < ε / 5 := by
    have h := norm_V_sub_K_le t θ f g hg n
    have h' : ‖V n - K n‖ ≤ ‖f‖ * ((b n ^ 2 / 2) * S1 ^ 2 / 2) := by
      simpa [V, K, b, S1] using h
    exact lt_of_le_of_lt h' hVK_bound
  have hK_L : ‖K n - L‖ < ε / 5 := by
    have h : dist (K n) L < ε / 5 := by
      simpa [K] using hKdist
    rwa [dist_eq_norm] at h
  calc dist (J n) L
      = dist (U n) L := by rw [hJU n]
    _ ≤ ‖U n - Ugrid n‖ + ‖Ugrid n - V n‖ + ‖V n - K n‖ + ‖K n - L‖ := by
        rw [dist_eq_norm]
        have hdecomp : U n - L =
            (U n - Ugrid n) + (Ugrid n - V n) + (V n - K n) + (K n - L) := by ring
        rw [hdecomp]
        have h1 := norm_add_le ((U n - Ugrid n) + (Ugrid n - V n) + (V n - K n))
          (K n - L)
        have h2 := norm_add_le ((U n - Ugrid n) + (Ugrid n - V n)) (V n - K n)
        have h3 := norm_add_le (U n - Ugrid n) (Ugrid n - V n)
        linarith
    _ < ε / 5 + ε / 5 + ε / 5 + ε / 5 := by linarith [hU_Ugrid, hUgrid_V, hV_K, hK_L]
    _ < ε := by linarith

end BrownianMap
