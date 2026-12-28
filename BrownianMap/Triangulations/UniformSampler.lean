/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.FirstVisit
import BrownianMap.Triangulations.CodeContour

/-!
# Sampling a uniform vertex with a uniform time

A uniform time in `[0,1]` falls into one of `N` cells of equal length. The first visit of the
corresponding vertex in the contour, rescaled by the duration of the contour, is close to that
time.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

/-! ### The cells of the unit interval -/

/-- The index of the cell of length `1 / N` containing the time `t`; the time `1` belongs to the
last cell. -/
noncomputable def cellIndex (N : ℕ) (t : I) : ℕ :=
  min ⌊(N : ℝ) * (t : ℝ)⌋₊ (N - 1)

/-- The index of a cell is smaller than the number of cells. -/
theorem cellIndex_lt (N : ℕ) (hN : 0 < N) (t : I) : cellIndex N t < N := by
  unfold cellIndex
  exact lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN Nat.zero_lt_one)

/-- The left end of the cell of `t` is at most `t`, after multiplication by `N`. -/
theorem cellIndex_cast_le (N : ℕ) (t : I) :
    (cellIndex N t : ℝ) ≤ (N : ℝ) * (t : ℝ) := by
  unfold cellIndex
  refine (Nat.cast_le.mpr (min_le_left _ _)).trans ?_
  exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (unitInterval.nonneg t))

/-- The time `t` is at most the right end of its cell, after multiplication by `N`. -/
theorem cellIndex_le_succ (N : ℕ) (hN : 0 < N) (t : I) :
    (N : ℝ) * (t : ℝ) ≤ (cellIndex N t : ℝ) + 1 := by
  set x : ℝ := (N : ℝ) * (t : ℝ)
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg N) (unitInterval.nonneg t)
  have hxN : x ≤ (N : ℝ) := by
    calc x ≤ (N : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (unitInterval.le_one t) (Nat.cast_nonneg N)
      _ = N := mul_one _
  set j : ℕ := ⌊x⌋₊
  have hjN : j ≤ N := by
    have : (j : ℝ) ≤ (N : ℝ) := (Nat.floor_le hx0).trans hxN
    exact_mod_cast this
  unfold cellIndex
  by_cases hj : j ≤ N - 1
  · have hmin : min j (N - 1) = j := min_eq_left hj
    rw [hmin]
    have hlt := Nat.lt_floor_add_one x
    have hcast : x < (j : ℝ) + 1 := by simpa [j] using hlt
    linarith
  · have hjge : N - 1 ≤ j := by omega
    have hmin : min j (N - 1) = N - 1 := min_eq_right hjge
    rw [hmin]
    have hN1 : (1 : ℕ) ≤ N := hN
    have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      rw [Nat.cast_sub hN1]
      norm_num
    linarith

private lemma abs_cellIndex_div_sub_le (N : ℕ) (hN : 0 < N) (t : I) :
    |(cellIndex N t : ℝ) / (N : ℝ) - (t : ℝ)| ≤ (N : ℝ)⁻¹ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1 : (cellIndex N t : ℝ) ≤ (N : ℝ) * (t : ℝ) := cellIndex_cast_le N t
  have h2 : (N : ℝ) * (t : ℝ) ≤ (cellIndex N t : ℝ) + 1 := cellIndex_le_succ N hN t
  have h3 : (cellIndex N t : ℝ) / (N : ℝ) ≤ (t : ℝ) := by
    rw [div_le_iff₀ hNpos]
    simpa [mul_comm] using h1
  have h4' : (t : ℝ) ≤ ((cellIndex N t : ℝ) + 1) / (N : ℝ) := by
    rw [le_div_iff₀ hNpos]
    linarith
  have h4 : (t : ℝ) ≤ (cellIndex N t : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ := by
    have heq : ((cellIndex N t : ℝ) + 1) / (N : ℝ) =
        (cellIndex N t : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ := by
      field_simp
    linarith
  have h5 : (cellIndex N t : ℝ) / (N : ℝ) - (t : ℝ) ≤ 0 := by linarith
  rw [abs_of_nonpos h5]
  linarith

private lemma cellIndex_eq_iff_lt {N : ℕ} (hN : 0 < N) (t : I) {k : ℕ} (hk : k + 1 < N) :
    cellIndex N t = k ↔
      (k : ℝ) / (N : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) < ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
  set x : ℝ := (N : ℝ) * (t : ℝ)
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg N) (unitInterval.nonneg t)
  set j : ℕ := ⌊x⌋₊
  unfold cellIndex
  have hmin_eq : min j (N - 1) = k ↔ j = k := by
    constructor
    · intro h
      rcases lt_trichotomy j k with hjk | hjk | hjk
      · have : min j (N - 1) ≤ j := min_le_left _ _
        omega
      · exact hjk
      · have hkN : N - 1 ≤ k := by omega
        have : min j (N - 1) ≤ N - 1 := min_le_right _ _
        omega
    · intro h; subst h; exact min_eq_left (by omega)
  rw [hmin_eq]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  constructor
  · intro hj
    have hfl := (Nat.floor_eq_iff hx0).mp hj
    constructor
    · rw [div_le_iff₀ hNpos]
      simpa [x, mul_comm] using hfl.1
    · rw [lt_div_iff₀ hNpos]
      simpa [x, mul_comm] using hfl.2
  · rintro ⟨h1, h2⟩
    apply (Nat.floor_eq_iff hx0).mpr
    have h1' : (k : ℝ) ≤ x := by
      rw [← mul_div_cancel₀ (k : ℝ) hNpos.ne']
      exact mul_le_mul_of_nonneg_left h1 hNpos.le
    have h2' : x < (k : ℝ) + 1 := by
      have h2'' : x < ((k + 1 : ℕ) : ℝ) := by
        have hm := mul_lt_mul_of_pos_left h2 hNpos
        rwa [mul_div_cancel₀ _ hNpos.ne'] at hm
      simpa using h2''
    exact ⟨h1', h2'⟩

private lemma cellIndex_eq_iff_last (N : ℕ) (t : I) :
    cellIndex N t = N - 1 ↔ (N - 1 : ℕ) ≤ ⌊(N : ℝ) * (t : ℝ)⌋₊ := by
  unfold cellIndex
  constructor
  · intro h
    have : min ⌊(N : ℝ) * (t : ℝ)⌋₊ (N - 1) ≤ ⌊(N : ℝ) * (t : ℝ)⌋₊ := min_le_left _ _
    omega
  · intro h
    exact min_eq_right h

/-- The point `k / N` of the unit interval. -/
noncomputable def uniformGridPoint (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : k ≤ N) : I :=
  ⟨(k : ℝ) / (N : ℝ), by
    constructor
    · positivity
    · rw [div_le_one (Nat.cast_pos.mpr hN)]
      exact_mod_cast hk⟩

/-- The real value of the point `k / N`. -/
theorem coe_uniformGridPoint (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : k ≤ N) :
    (uniformGridPoint N hN k hk : ℝ) = (k : ℝ) / (N : ℝ) := rfl

/-- Multiplying the point `k / N` by `N` gives `k`. -/
theorem mul_uniformGridPoint (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : k ≤ N) :
    (N : ℝ) * (uniformGridPoint N hN k hk : ℝ) = (k : ℝ) := by
  rw [coe_uniformGridPoint]
  field_simp [Nat.cast_ne_zero.mpr hN.ne']

private lemma levelSet_eq_Ico {N : ℕ} (hN : 0 < N) (t : I) {k : ℕ} (hk : k + 1 < N) :
    cellIndex N t = k ↔
      t ∈ Set.Ico (uniformGridPoint N hN k (by omega))
        (uniformGridPoint N hN (k + 1) (by omega)) := by
  rw [cellIndex_eq_iff_lt hN t hk]
  exact Iff.rfl

private lemma levelSet_eq_Ici {N : ℕ} (hN : 0 < N) (t : I) :
    cellIndex N t = N - 1 ↔ t ∈ Set.Ici (uniformGridPoint N hN (N - 1) (Nat.sub_le N 1)) := by
  rw [cellIndex_eq_iff_last N t]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  constructor
  · intro h
    rw [Set.mem_Ici, ← Subtype.coe_le_coe, coe_uniformGridPoint]
    rw [div_le_iff₀ hNpos]
    have hle : ((N - 1 : ℕ) : ℝ) ≤ ((⌊(N : ℝ) * (t : ℝ)⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast h
    have hfloor : ((⌊(N : ℝ) * (t : ℝ)⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) * (t : ℝ) :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (unitInterval.nonneg t))
    have h' : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) * (t : ℝ) := hle.trans hfloor
    simpa [mul_comm] using h'
  · intro h
    rw [Set.mem_Ici, ← Subtype.coe_le_coe, coe_uniformGridPoint, div_le_iff₀ hNpos] at h
    have h' : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) * (t : ℝ) := by simpa [mul_comm] using h
    exact (Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg N) (unitInterval.nonneg t))).mpr h'

/-- Every cell has length `1 / N`. -/
theorem volume_cellIndex_eq {N : ℕ} (hN : 0 < N) (k : Fin N) :
    volume {t : I | cellIndex N t = k.1} = ENNReal.ofReal ((N : ℝ)⁻¹) := by
  have hklt : k.1 < N := k.2
  by_cases hlast : k.1 + 1 < N
  · have hset : {t : I | cellIndex N t = k.1} =
        Set.Ico (uniformGridPoint N hN k.1 (by omega))
          (uniformGridPoint N hN (k.1 + 1) (by omega)) := by
      ext t; exact levelSet_eq_Ico hN t hlast
    rw [hset, unitInterval.volume_Ico, coe_uniformGridPoint, coe_uniformGridPoint]
    congr 1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have h1 : (k.1 : ℝ) + 1 = ((k.1 + 1 : ℕ) : ℝ) := by norm_num
    rw [← h1]
    field_simp [hNpos.ne']
    ring
  · have hkeq : k.1 = N - 1 := by omega
    have hset : {t : I | cellIndex N t = k.1} =
        Set.Ici (uniformGridPoint N hN (N - 1) (Nat.sub_le N 1)) := by
      ext t
      rw [hkeq]
      exact levelSet_eq_Ici hN t
    rw [hset, unitInterval.volume_Ici, coe_uniformGridPoint]
    congr 1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hNcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub hN]
      norm_num
    rw [hNcast]
    field_simp [hNpos.ne']
    ring

/-- Every cell is measurable. -/
theorem measurableSet_cellIndex_eq {N : ℕ} (hN : 0 < N) (k : Fin N) :
    MeasurableSet {t : I | cellIndex N t = k.1} := by
  by_cases hlast : k.1 + 1 < N
  · have hset : {t : I | cellIndex N t = k.1} =
        Set.Ico (uniformGridPoint N hN k.1 (by omega))
          (uniformGridPoint N hN (k.1 + 1) (by omega)) := by
      ext t
      exact levelSet_eq_Ico hN t hlast
    rw [hset]
    exact measurableSet_Ico
  · have hkeq : k.1 = N - 1 := by omega
    have hset : {t : I | cellIndex N t = k.1} =
        Set.Ici (uniformGridPoint N hN (N - 1) (Nat.sub_le N 1)) := by
      ext t
      have hk : k = ⟨N - 1, by omega⟩ := Fin.ext hkeq
      rw [hk]
      exact levelSet_eq_Ici hN t
    rw [hset]
    exact measurableSet_Ici

/-- The index of the cell is a measurable function of the time. -/
theorem measurable_cellIndex (N : ℕ) (hN : 0 < N) : Measurable (cellIndex N) := by
  apply measurable_to_countable'
  intro i
  by_cases hi : i < N
  · exact measurableSet_cellIndex_eq hN ⟨i, hi⟩
  · have hempty : cellIndex N ⁻¹' {i} = ∅ := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hi (h ▸ cellIndex_lt N hN t)
    rw [hempty]
    exact MeasurableSet.empty

/-! ### First visit times -/

/-- In a tree with `N` vertices every first visit occurs during the contour. -/
theorem firstVisit_le_of_size {t : PlaneTree} {N : ℕ} (ht : t.size = N)
    (hN : 2 ≤ N) (i : ℕ) : firstVisit t i ≤ 2 * (N - 1) := by
  by_cases hi : i < t.size
  · have h := (firstVisit_add_contourAt t hi).2
    omega
  · have hget : t.vertices.getD i [] = [] := by
      rw [List.getD_eq_default]
      simpa [length_vertices] using Nat.le_of_not_gt hi
    have hget0 : t.vertices.getD 0 [] = [] := by
      cases t with
      | node ts => simp
    have hzero : firstVisit t 0 = 0 := by
      have h := (firstVisit_add_contourAt t (size_pos t)).1
      omega
    have hEq : firstVisit t i = firstVisit t 0 := by
      unfold firstVisit
      rw [hget, hget0]
    rw [hEq, hzero]
    omega

/-- The time of the first visit of the `i`-th vertex, rescaled by the duration of the contour. -/
noncomputable def firstVisitTime (t : PlaneTree) (N : ℕ) (ht : t.size = N)
    (hN : 2 ≤ N) (i : ℕ) : I :=
  ⟨(firstVisit t i : ℝ) / ((2 * (N - 1) : ℕ) : ℝ), by
    have hMpos : (0 : ℝ) < ((2 * (N - 1) : ℕ) : ℝ) := by
      have : 0 < 2 * (N - 1) := by omega
      exact_mod_cast this
    constructor
    · positivity
    · rw [div_le_one hMpos]
      exact_mod_cast firstVisit_le_of_size ht hN i⟩

private lemma firstVisitTime_coe (t : PlaneTree) (N : ℕ) (ht : t.size = N) (hN : 2 ≤ N)
    (i : ℕ) :
    (firstVisitTime t N ht hN i : ℝ) = (firstVisit t i : ℝ) / ((2 * (N - 1) : ℕ) : ℝ) := rfl

/-- Multiplying the rescaled first visit time by the duration gives the first visit. -/
theorem mul_firstVisitTime (t : PlaneTree) (N : ℕ) (ht : t.size = N) (hN : 2 ≤ N)
    (i : ℕ) :
    ((2 * (N - 1) : ℕ) : ℝ) * (firstVisitTime t N ht hN i : ℝ) = (firstVisit t i : ℝ) := by
  rw [firstVisitTime_coe]
  have hMpos : (0 : ℝ) < ((2 * (N - 1) : ℕ) : ℝ) := by
    have : 0 < 2 * (N - 1) := by omega
    exact_mod_cast this
  field_simp

private lemma contourAt_le_norm_contourFunction (t : PlaneTree) (m : ℕ) :
    (t.contourAt m : ℝ) ≤ ‖t.contourFunction‖ := by
  by_cases hm : m < t.contour.length
  · have hval : t.contourFunction (t.contourTime ⟨m, hm⟩) = (t.contourAt m : ℝ) := by
      rw [t.contourFunction_contourTime]
      simp only [BGW.PlaneTree.contourAt, List.getD_eq_getElem _ _ hm]
    have hnorm := ContinuousMap.norm_coe_le_norm t.contourFunction (t.contourTime ⟨m, hm⟩)
    rw [Real.norm_eq_abs, hval] at hnorm
    have hnonneg : (0 : ℝ) ≤ (t.contourAt m : ℝ) := Nat.cast_nonneg _
    rwa [abs_of_nonneg hnonneg] at hnorm
  · have hzero : t.contourAt m = 0 := by
      unfold BGW.PlaneTree.contourAt
      exact List.getD_eq_default _ _ (Nat.le_of_not_gt hm)
    rw [hzero, Nat.cast_zero]
    exact norm_nonneg _

private lemma abs_firstVisitTime_sub_grid {t : PlaneTree} {N : ℕ} (ht : t.size = N)
    (hN : 2 ≤ N) {i : ℕ} (hi : i < N) :
    |(firstVisitTime t N ht hN i : ℝ) - (i : ℝ) / (N : ℝ)| ≤
      1 / (N : ℝ) + ‖t.contourFunction‖ / ((2 * (N - 1) : ℕ) : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hMnat : 0 < 2 * (N - 1) := by omega
  have hMpos : (0 : ℝ) < ((2 * (N - 1) : ℕ) : ℝ) := by exact_mod_cast hMnat
  have hi' : i < t.size := by omega
  have hadd := (firstVisit_add_contourAt t hi').1
  set H : ℝ := (t.contourAt (firstVisit t i) : ℝ) with hH
  have hHnonneg : 0 ≤ H := Nat.cast_nonneg _
  have hHle : H ≤ ‖t.contourFunction‖ := contourAt_le_norm_contourFunction t _
  have hfirst : (firstVisit t i : ℝ) = 2 * (i : ℝ) - H := by
    have hcast : (firstVisit t i : ℝ) + H = 2 * (i : ℝ) := by
      rw [hH]
      exact_mod_cast hadd
    linarith
  have hdeneq : ((2 * (N - 1) : ℕ) : ℝ) = 2 * ((N : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, Nat.cast_ofNat]
  have hN1pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    linarith
  have hdiff : (firstVisitTime t N ht hN i : ℝ) - (i : ℝ) / (N : ℝ) =
      (i : ℝ) / ((N : ℝ) - 1) - (i : ℝ) / (N : ℝ) - H / (2 * ((N : ℝ) - 1)) := by
    rw [firstVisitTime_coe, hfirst, hdeneq]
    field_simp
    ring
  have hA : (i : ℝ) / ((N : ℝ) - 1) - (i : ℝ) / (N : ℝ) =
      (i : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := by
    field_simp
    ring
  have hA0 : 0 ≤ (i : ℝ) / ((N : ℝ) - 1) - (i : ℝ) / (N : ℝ) := by
    rw [hA]
    positivity
  have hAle : (i : ℝ) / ((N : ℝ) - 1) - (i : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) := by
    rw [hA, div_le_div_iff₀ (by positivity) hNpos]
    have hiR : (i : ℝ) ≤ (N : ℝ) - 1 := by
      have h1 : (i : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show i ≤ N - 1 by omega)
      rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at h1
    nlinarith [hNpos]
  rw [hdiff]
  calc |(i : ℝ) / ((N : ℝ) - 1) - (i : ℝ) / (N : ℝ) - H / (2 * ((N : ℝ) - 1))|
      ≤ |(i : ℝ) / ((N : ℝ) - 1) - (i : ℝ) / (N : ℝ)| + |H / (2 * ((N : ℝ) - 1))| :=
        abs_sub _ _
    _ = ((i : ℝ) / ((N : ℝ) - 1) - (i : ℝ) / (N : ℝ)) + H / (2 * ((N : ℝ) - 1)) := by
        rw [abs_of_nonneg hA0, abs_of_nonneg (by positivity)]
    _ ≤ 1 / (N : ℝ) + ‖t.contourFunction‖ / (2 * ((N : ℝ) - 1)) := by
        have hHdiv : H / (2 * ((N : ℝ) - 1)) ≤
            ‖t.contourFunction‖ / (2 * ((N : ℝ) - 1)) :=
          div_le_div_of_nonneg_right hHle (by positivity)
        linarith
    _ = 1 / (N : ℝ) + ‖t.contourFunction‖ / ((2 * (N - 1) : ℕ) : ℝ) := by
        rw [hdeneq]

/-- The rescaled first visit time of the vertex sampled by `u` is close to `u`. -/
theorem abs_firstVisitTime_cellIndex_sub_le {t : PlaneTree} {N : ℕ} (ht : t.size = N)
    (hN : 2 ≤ N) (u : I) :
    |(firstVisitTime t N ht hN (cellIndex N u) : ℝ) - (u : ℝ)| ≤
      2 / (N : ℝ) + ‖t.contourFunction‖ / ((2 * (N - 1) : ℕ) : ℝ) := by
  have hNpos : 0 < N := by omega
  set i := cellIndex N u
  have hi : i < N := cellIndex_lt N hNpos u
  have h1 := abs_firstVisitTime_sub_grid ht hN hi
  have h2 := abs_cellIndex_div_sub_le N hNpos u
  have htri : |(firstVisitTime t N ht hN i : ℝ) - (u : ℝ)| ≤
      |(firstVisitTime t N ht hN i : ℝ) - (i : ℝ) / (N : ℝ)| +
        |(i : ℝ) / (N : ℝ) - (u : ℝ)| := by
    have heq : (firstVisitTime t N ht hN i : ℝ) - (u : ℝ) =
        ((firstVisitTime t N ht hN i : ℝ) - (i : ℝ) / (N : ℝ)) +
          ((i : ℝ) / (N : ℝ) - (u : ℝ)) := by ring
    rw [heq]
    exact abs_add_le _ _
  have h2' : |(i : ℝ) / (N : ℝ) - (u : ℝ)| ≤ 1 / (N : ℝ) := by
    simpa [one_div] using h2
  have hsum : |(firstVisitTime t N ht hN i : ℝ) - (u : ℝ)| ≤
      (1 / (N : ℝ) + ‖t.contourFunction‖ / ((2 * (N - 1) : ℕ) : ℝ)) + 1 / (N : ℝ) := by
    linarith
  calc |(firstVisitTime t N ht hN i : ℝ) - (u : ℝ)|
      ≤ (1 / (N : ℝ) + ‖t.contourFunction‖ / ((2 * (N - 1) : ℕ) : ℝ)) + 1 / (N : ℝ) := hsum
    _ = 2 / (N : ℝ) + ‖t.contourFunction‖ / ((2 * (N - 1) : ℕ) : ℝ) := by ring

/-! ### The error tends to zero along codes -/

private lemma norm_contourFunction_div {n : ℕ} (c : DecoratedTree (n + 2) × Bool) :
    ‖c.1.tree.contourFunction‖ / (2 * ((n + 1 : ℕ) : ℝ)) =
      ‖c.1.scaledContour‖ /
        ((triangulationScale (n + 3)) ^ 2 * ((n + 1 : ℕ) : ℝ)) := by
  have hs : 0 < triangulationScale (n + 3) := triangulationScale_pos (by omega)
  have hscaled : ‖c.1.scaledContour‖ =
      (triangulationScale (n + 3)) ^ 2 / 2 * ‖c.1.tree.contourFunction‖ := by
    unfold DecoratedTree.scaledContour
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hscaled]
  have hs2 : (triangulationScale (n + 3)) ^ 2 ≠ 0 := by positivity
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

private lemma tendsto_triangulationScale_sq_mul_atTop :
    Tendsto (fun n : ℕ => triangulationScale (n + 3) ^ 2 * ((n + 1 : ℕ) : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_)
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hbase : (0 : ℝ) ≤ 3 / ((n + 3 : ℕ) : ℝ) := by positivity
  change Real.sqrt n ≤ _
  rw [triangulationScale_sq_eq_sqrt (n + 3) (by omega), Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hbase, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n : ℝ)]

/-- Along codes whose rescaled contours converge, the bound on the distance between a uniform
time and the corresponding first visit time tends to zero. -/
theorem tendsto_firstVisit_error {φ : ℕ → ℕ}
    {c : ∀ k, DecoratedTree (φ k + 2) × Bool} {e : C(I, ℝ)} (hφ : StrictMono φ)
    (hsc : Tendsto (fun k => (c k).1.scaledContour) atTop (𝓝 e)) :
    Tendsto (fun k => 2 / ((φ k + 2 : ℕ) : ℝ) +
      ‖(c k).1.tree.contourFunction‖ / (2 * ((φ k + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
  have hden2 : Tendsto (fun k => φ k + 2) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right (φ k) 2) hφ.tendsto_atTop
  have h2 : Tendsto (fun k => (2 : ℝ) / ((φ k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp hden2
  have hnum : Tendsto (fun k => ‖(c k).1.scaledContour‖) atTop (𝓝 ‖e‖) := hsc.norm
  have hden : Tendsto (fun k => triangulationScale (φ k + 3) ^ 2 *
      ((φ k + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_triangulationScale_sq_mul_atTop.comp hφ.tendsto_atTop
  have hquot : Tendsto (fun k => ‖(c k).1.scaledContour‖ /
      (triangulationScale (φ k + 3) ^ 2 * ((φ k + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
    hnum.div_atTop hden
  have hfn : (fun k => 2 / ((φ k + 2 : ℕ) : ℝ) +
      ‖(c k).1.tree.contourFunction‖ / (2 * ((φ k + 1 : ℕ) : ℝ))) =
      fun k => 2 / ((φ k + 2 : ℕ) : ℝ) +
        ‖(c k).1.scaledContour‖ /
          (triangulationScale (φ k + 3) ^ 2 * ((φ k + 1 : ℕ) : ℝ)) := by
    funext k
    rw [norm_contourFunction_div (c k)]
  rw [hfn]
  simpa using h2.add hquot

end BrownianMap
