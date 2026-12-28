/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.CodeContour
public import BrownianMap.Triangulations.ContourHolder
public import BrownianMap.Triangulations.LabelMoments
public import BrownianMap.Triangulations.ContourDistance
import BrownianMap.Probability.GridMoments
import all BrownianMap.Snake.LabelConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Tightness of the rescaled contour and labels

The laws of the rescaled contour and labels of uniform decorated trees form a tight family.
The contour is tight because it converges, and the label moment bounds extend from the grid to
polygonal interpolants.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

/-! ### Grid-affine helpers -/

private lemma scaledLabels_gridAffine {n : ℕ} (T : DecoratedTree (n + 2)) :
    IsGridAffine (2 * (n + 1)) T.scaledLabels := by
  rw [DecoratedTree.scaledLabels]
  exact gridAffine_smul (interpolate_gridAffine (2 * (n + 1)) _) _

private lemma scaledLabels_apply_of_eq {n : ℕ} (T : DecoratedTree (n + 2)) {i : ℕ}
    (hi : i ≤ 2 * (n + 1)) {s : I} (hs : ((2 * (n + 1) : ℕ) : ℝ) * (s : ℝ) = i) :
    T.scaledLabels s = triangulationScale (n + 3) * (T.cornerLabel i : ℝ) := by
  rw [DecoratedTree.scaledLabels, ContinuousMap.smul_apply, smul_eq_mul,
    interpolate_apply_of_eq (fun k => (T.cornerLabel k : ℝ)) hi hs]

private lemma cornerLabel_zero {n : ℕ} (T : DecoratedTree (n + 2)) : T.cornerLabel 0 = 0 := by
  have hhead : T.tree.vertexContour.head? = some [] := PlaneTree.head?_vertexContour T.tree
  rw [List.head?_eq_getElem?] at hhead
  have hget : T.tree.vertexContour[0]? = some [] := hhead
  have hgetD : T.tree.vertexContour.getD 0 [] = [] := by
    rw [List.getD_eq_getElem?_getD, hget]
    rfl
  have hcorner : T.corner 0 = ⟨[], isVertex_nil T.tree⟩ := by
    apply Subtype.ext
    exact hgetD
  unfold DecoratedTree.cornerLabel
  rw [hcorner]
  exact T.label_root

private lemma scaledLabels_zero (n : ℕ) (T : DecoratedTree (n + 2)) : T.scaledLabels 0 = 0 := by
  have hs : ((2 * (n + 1) : ℕ) : ℝ) * ((0 : I) : ℝ) = (0 : ℕ) := by simp
  rw [scaledLabels_apply_of_eq T (i := 0) (by omega) hs, cornerLabel_zero]
  simp

private lemma cornerLabel_decoratedTreeOf {n : ℕ} (t : PlaneTreeWithEdges (n + 1))
    (δ : ∀ u : t.1.Vertex, Decoration (outdegree u)) (i : ℕ) :
    (decoratedTreeOf t δ).cornerLabel i =
      decorationLabel t.1 δ (contourVertex t.1 i) := rfl

/-! ### Measurability and law helpers -/

private lemma measurable_edist_eval_rpow (s u : I) (p : ℝ) :
    Measurable (fun f : C(I, ℝ) => edist (f s) (f u) ^ p) :=
  ((ENNReal.continuous_rpow_const (y := p)).comp
    ((continuous_eval_const s).edist (continuous_eval_const u))).measurable

private lemma lintegral_ofReal_eq_integral_of_finite {α : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {μ : Measure α} [IsFiniteMeasure μ]
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∫⁻ a, ENNReal.ofReal (f a) ∂μ = ENNReal.ofReal (∫ a, f a ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (ae_of_all _ hf)).symm

private lemma decoratedCodeLaw_snd_eq_map (n : ℕ) :
    (((decoratedCodeLaw n).map Prod.snd : ProbabilityMeasure C(I, ℝ)) : Measure C(I, ℝ)) =
      (uniformLaw (DecoratedTree (n + 2)) : Measure _).map
        (fun T : DecoratedTree (n + 2) => T.scaledLabels) := by
  rw [ProbabilityMeasure.toMeasure_map, decoratedCodeLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_snd (Measurable.of_discrete)]
  rfl

/-! ### Truncated label laws -/

open scoped Classical in
/-- The rescaled labels, replaced by zero outside the contour Hölder event. -/
private noncomputable def truncatedLabels (B : ℝ) (n : ℕ)
    (T : DecoratedTree (n + 2)) : C(I, ℝ) :=
  if ContourHolder T.tree (1 / 4 : ℝ)
      (B * ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) then T.scaledLabels else 0

/-- The law of the truncated rescaled labels. -/
private noncomputable def truncatedLabelLaw (B : ℝ) (n : ℕ) : ProbabilityMeasure C(I, ℝ) :=
  (uniformLaw (DecoratedTree (n + 2))).map (truncatedLabels B n)

private lemma truncatedLabelLaw_apply_map (B : ℝ) (n : ℕ) :
    (truncatedLabelLaw B n : Measure C(I, ℝ)) =
      (uniformLaw (DecoratedTree (n + 2)) : Measure _).map (truncatedLabels B n) := by
  rw [truncatedLabelLaw, ProbabilityMeasure.toMeasure_map]

/-! ### Tightness from convergence -/

private lemma isTightMeasureSet_range_of_tendsto {E : Type*} [PseudoMetricSpace E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {P : ℕ → ProbabilityMeasure E} {π : ProbabilityMeasure E}
    (h : Tendsto P atTop (𝓝 π)) :
    IsTightMeasureSet (Set.range fun n => (P n : Measure E)) := by
  have hcomp : IsCompact (Set.insert π (Set.range P)) := h.isCompact_insert_range
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure E) : Measure E) | μ ∈ Set.insert π (Set.range P)} :=
    isTightMeasureSet_of_isCompact_closure (by rw [hcomp.isClosed.closure_eq]; exact hcomp)
  refine htight.subset ?_
  rintro μ ⟨n, rfl⟩
  exact ⟨P n, Set.mem_insert_of_mem _ (Set.mem_range_self n), rfl⟩

/-! ### Graph distance and contour Hölder bounds -/

private lemma graphDist_contourVertex_le {t : PlaneTree} {α B : ℝ} (hα : 0 < α)
    (hB : 0 ≤ B) (hgood : ContourHolder t α B) {i j : ℕ}
    (hi : i ≤ 2 * (t.size - 1)) (hj : j ≤ 2 * (t.size - 1)) :
    (graphDist (contourVertex t i).1 (contourVertex t j).1 : ℝ) ≤
      2 * B * |(j : ℝ) - (i : ℝ)| ^ α := by
  obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.Icc (min i j) (max i j)) ⟨min i j, by simp⟩ t.contourAt
  rw [Finset.mem_Icc] at hk_mem
  have hk_le : k ≤ 2 * (t.size - 1) := hk_mem.2.trans (max_le hi hj)
  have habs_le : ∀ x y : ℕ, x ≤ 2 * (t.size - 1) → y ≤ 2 * (t.size - 1) →
      |(t.contourAt x : ℝ) - (t.contourAt y : ℝ)| ≤ B * |(y : ℝ) - (x : ℝ)| ^ α := by
    intro x y hx hy
    rcases le_total x y with hxy | hyx
    · have h := hgood x y hxy hy
      have hxyR : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast hxy
      rw [abs_of_nonneg (sub_nonneg.mpr hxyR)]
      exact h
    · have h := hgood y x hyx hx
      rw [abs_sub_comm ((t.contourAt y : ℝ))] at h
      have h' : |(y : ℝ) - (x : ℝ)| = (x : ℝ) - (y : ℝ) := by
        rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hyx))]
        ring
      rwa [h']
  have hik_le : |(k : ℝ) - (i : ℝ)| ≤ |(j : ℝ) - (i : ℝ)| := by
    rcases le_total i j with hij | hji
    · have hmin : min i j = i := min_eq_left hij
      have hmax : max i j = j := max_eq_right hij
      rw [hmin, hmax] at hk_mem
      have h1 : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_mem.1
      have h2 : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hk_mem.2
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · have hmin : min i j = j := min_eq_right hji
      have hmax : max i j = i := max_eq_left hji
      rw [hmin, hmax] at hk_mem
      have h1 : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_mem.1
      have h2 : (k : ℝ) ≤ (i : ℝ) := by exact_mod_cast hk_mem.2
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  have hjk_le : |(j : ℝ) - (k : ℝ)| ≤ |(j : ℝ) - (i : ℝ)| := by
    rcases le_total i j with hij | hji
    · have hmin : min i j = i := min_eq_left hij
      have hmax : max i j = j := max_eq_right hij
      rw [hmin, hmax] at hk_mem
      have h1 : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_mem.1
      have h2 : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hk_mem.2
      have h3 : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · have hmin : min i j = j := min_eq_right hji
      have hmax : max i j = i := max_eq_left hji
      rw [hmin, hmax] at hk_mem
      have h1 : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_mem.1
      have h2 : (k : ℝ) ≤ (i : ℝ) := by exact_mod_cast hk_mem.2
      rw [abs_of_nonpos (by linarith : (j : ℝ) - (k : ℝ) ≤ 0),
        abs_of_nonpos (by linarith : (j : ℝ) - (i : ℝ) ≤ 0)]
      linarith
  have hik := habs_le i k hi hk_le
  have hjk := habs_le j k hj hk_le
  have hterm_i : |(t.contourAt i : ℝ) - (t.contourAt k : ℝ)| ≤
      B * |(j : ℝ) - (i : ℝ)| ^ α := by
    calc |(t.contourAt i : ℝ) - (t.contourAt k : ℝ)|
        ≤ B * |(k : ℝ) - (i : ℝ)| ^ α := hik
      _ ≤ B * |(j : ℝ) - (i : ℝ)| ^ α :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hik_le hα.le) hB
  have hterm_j : |(t.contourAt j : ℝ) - (t.contourAt k : ℝ)| ≤
      B * |(j : ℝ) - (i : ℝ)| ^ α := by
    calc |(t.contourAt j : ℝ) - (t.contourAt k : ℝ)|
        ≤ B * |(k : ℝ) - (j : ℝ)| ^ α := hjk
      _ = B * |(j : ℝ) - (k : ℝ)| ^ α := by rw [abs_sub_comm ((k : ℝ))]
      _ ≤ B * |(j : ℝ) - (i : ℝ)| ^ α :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hjk_le hα.le) hB
  have hgk := graphDist_contourVertex t hi hj
  have hmin_eq : contourMin t i j = t.contourAt k := hk_eq
  have hgkR : (graphDist (contourVertex t i).1 (contourVertex t j).1 : ℝ) +
      2 * (t.contourAt k : ℝ) = (t.contourAt i : ℝ) + (t.contourAt j : ℝ) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) hgk
    simpa [hmin_eq] using this
  have hgeom : (graphDist (contourVertex t i).1 (contourVertex t j).1 : ℝ) =
      ((t.contourAt i : ℝ) - (t.contourAt k : ℝ)) +
      ((t.contourAt j : ℝ) - (t.contourAt k : ℝ)) := by
    linarith
  rw [hgeom]
  calc ((t.contourAt i : ℝ) - (t.contourAt k : ℝ)) +
        ((t.contourAt j : ℝ) - (t.contourAt k : ℝ))
      ≤ |(t.contourAt i : ℝ) - (t.contourAt k : ℝ)| +
          |(t.contourAt j : ℝ) - (t.contourAt k : ℝ)| :=
        add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ B * |(j : ℝ) - (i : ℝ)| ^ α + B * |(j : ℝ) - (i : ℝ)| ^ α :=
        add_le_add hterm_i hterm_j
    _ = 2 * B * |(j : ℝ) - (i : ℝ)| ^ α := by ring

private lemma scaled_grid_factor_le (n : ℕ) :
    (triangulationScale (n + 3)) ^ (10 : ℕ) *
        (((n + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 4)) *
        (((2 * (n + 1) : ℕ) : ℝ) ^ ((5 : ℝ) / 4)) ≤ 324 := by
  have h3pos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
  have h20 : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by positivity
  have h10 : (0 : ℝ) ≤ ((2 * (n + 1) : ℕ) : ℝ) := by positivity
  have hbase_pos : (0 : ℝ) < 3 / ((n + 3 : ℕ) : ℝ) := by positivity
  have hscale : (triangulationScale (n + 3)) ^ (10 : ℕ) =
      (3 / ((n + 3 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2) := by
    rw [triangulationScale, ← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]
    congr 1
    norm_num
  have hsq : (3 / ((n + 3 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2) =
      ((3 / ((n + 3 : ℕ) : ℝ)) ^ 2) ^ ((5 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]
    congr 1
    norm_num
  have hsq_eq : (3 / ((n + 3 : ℕ) : ℝ)) ^ 2 =
      9 / (((n + 3 : ℕ) : ℝ)) ^ 2 := by
    field_simp
    ring
  have hprod : (((n + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 4)) *
      (((2 * (n + 1) : ℕ) : ℝ) ^ ((5 : ℝ) / 4)) =
      ((((n + 2 : ℕ) : ℝ) * ((2 * (n + 1) : ℕ) : ℝ))) ^ ((5 : ℝ) / 4) := by
    rw [Real.mul_rpow h20 h10]
  have hcombine : ((3 / ((n + 3 : ℕ) : ℝ)) ^ 2) ^ ((5 : ℝ) / 4) *
      ((((n + 2 : ℕ) : ℝ) * ((2 * (n + 1) : ℕ) : ℝ))) ^ ((5 : ℝ) / 4) =
      (((3 / ((n + 3 : ℕ) : ℝ)) ^ 2) *
        (((n + 2 : ℕ) : ℝ) * ((2 * (n + 1) : ℕ) : ℝ))) ^ ((5 : ℝ) / 4) := by
    exact (Real.mul_rpow (by positivity) (by positivity)).symm
  have hbase_le : ((3 / ((n + 3 : ℕ) : ℝ)) ^ 2) *
      (((n + 2 : ℕ) : ℝ) * ((2 * (n + 1) : ℕ) : ℝ)) ≤ 18 := by
    rw [hsq_eq]
    have hnum : ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ ((n + 3 : ℕ) : ℝ) ^ 2 := by
      push_cast
      nlinarith
    have hden : (0 : ℝ) < (((n + 3 : ℕ) : ℝ)) ^ 2 := by positivity
    have hcalc : 9 / (((n + 3 : ℕ) : ℝ)) ^ 2 *
        (((n + 2 : ℕ) : ℝ) * ((2 * (n + 1) : ℕ) : ℝ)) =
        18 * ((((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) / (((n + 3 : ℕ) : ℝ)) ^ 2) := by
      push_cast
      field_simp
      ring
    rw [hcalc]
    have hdiv : (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) / (((n + 3 : ℕ) : ℝ)) ^ 2 ≤ 1 :=
      (div_le_one hden).mpr hnum
    nlinarith
  calc (triangulationScale (n + 3)) ^ (10 : ℕ) *
        (((n + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 4)) *
        (((2 * (n + 1) : ℕ) : ℝ) ^ ((5 : ℝ) / 4))
      = ((3 / ((n + 3 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2)) *
          ((((n + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 4)) *
            (((2 * (n + 1) : ℕ) : ℝ) ^ ((5 : ℝ) / 4))) := by rw [hscale]; ring
    _ = ((3 / ((n + 3 : ℕ) : ℝ)) ^ 2) ^ ((5 : ℝ) / 4) *
          ((((n + 2 : ℕ) : ℝ) * ((2 * (n + 1) : ℕ) : ℝ))) ^ ((5 : ℝ) / 4) := by
        rw [hsq, hprod]
    _ = (((3 / ((n + 3 : ℕ) : ℝ)) ^ 2) *
          (((n + 2 : ℕ) : ℝ) * ((2 * (n + 1) : ℕ) : ℝ))) ^ ((5 : ℝ) / 4) :=
        hcombine
    _ ≤ (18 : ℝ) ^ ((5 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) hbase_le (by norm_num)
    _ ≤ (18 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 324 := by norm_num

private lemma scaled_graphDist_pow_five_le {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {i j : ℕ} {a b : I}
    (ha : ((2 * (n + 1) : ℕ) : ℝ) * (a : ℝ) = i)
    (hb : ((2 * (n + 1) : ℕ) : ℝ) * (b : ℝ) = j)
    {g : ℝ} (hg : 0 ≤ g)
    (hgle : g ≤ 2 * (B * ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) *
      |(j : ℝ) - (i : ℝ)| ^ (1 / 4 : ℝ)) :
    (triangulationScale (n + 3)) ^ (10 : ℕ) * g ^ (5 : ℕ) ≤
      (2 * B) ^ (5 : ℕ) * 324 * |(a : ℝ) - (b : ℝ)| ^ ((5 : ℝ) / 4) := by
  let N : ℝ := ((n + 2 : ℕ) : ℝ)
  let M : ℝ := ((2 * (n + 1) : ℕ) : ℝ)
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hN0 : 0 ≤ N := by dsimp [N]; positivity
  have hM0 : 0 ≤ M := hMpos.le
  let s : ℝ := triangulationScale (n + 3)
  have hs0 : 0 ≤ s := (triangulationScale_pos (by omega)).le
  have hg5 : g ^ (5 : ℕ) ≤
      (2 * (B * N ^ (1 / 4 : ℝ)) * |(j : ℝ) - (i : ℝ)| ^ (1 / 4 : ℝ)) ^ (5 : ℕ) :=
    pow_le_pow_left₀ hg hgle 5
  have hji_eq : |(j : ℝ) - (i : ℝ)| = M * |(a : ℝ) - (b : ℝ)| := by
    dsimp [M]
    rw [← hb, ← ha]
    rw [show (((2 * (n + 1) : ℕ) : ℝ)) * (b : ℝ) -
        (((2 * (n + 1) : ℕ) : ℝ)) * (a : ℝ) =
        (((2 * (n + 1) : ℕ) : ℝ)) * ((b : ℝ) - (a : ℝ)) by ring]
    rw [abs_mul, abs_of_nonneg hMpos.le, abs_sub_comm]
  have hji_rpow : |(j : ℝ) - (i : ℝ)| ^ ((5 : ℝ) / 4) =
      M ^ ((5 : ℝ) / 4) * |(a : ℝ) - (b : ℝ)| ^ ((5 : ℝ) / 4) := by
    rw [hji_eq, Real.mul_rpow hM0 (abs_nonneg _)]
  have hN5 : (N ^ (1 / 4 : ℝ)) ^ (5 : ℕ) = N ^ ((5 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
    congr 1
    norm_num
  have hX5 : (|(j : ℝ) - (i : ℝ)| ^ (1 / 4 : ℝ)) ^ (5 : ℕ) =
      |(j : ℝ) - (i : ℝ)| ^ ((5 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    norm_num
  have hexpand :
      (2 * (B * N ^ (1 / 4 : ℝ)) * |(j : ℝ) - (i : ℝ)| ^ (1 / 4 : ℝ)) ^ (5 : ℕ) =
      (2 * B) ^ (5 : ℕ) * N ^ ((5 : ℝ) / 4) * |(j : ℝ) - (i : ℝ)| ^ ((5 : ℝ) / 4) := by
    rw [show 2 * (B * N ^ (1 / 4 : ℝ)) * |(j : ℝ) - (i : ℝ)| ^ (1 / 4 : ℝ) =
        (2 * B) * (N ^ (1 / 4 : ℝ) * |(j : ℝ) - (i : ℝ)| ^ (1 / 4 : ℝ)) by ring]
    rw [mul_pow, mul_pow, mul_pow, hN5, hX5]
    ring
  calc s ^ (10 : ℕ) * g ^ (5 : ℕ)
      ≤ s ^ (10 : ℕ) *
          (2 * (B * N ^ (1 / 4 : ℝ)) * |(j : ℝ) - (i : ℝ)| ^ (1 / 4 : ℝ)) ^ (5 : ℕ) :=
        mul_le_mul_of_nonneg_left hg5 (pow_nonneg hs0 _)
    _ = (2 * B) ^ (5 : ℕ) * (s ^ (10 : ℕ) * N ^ ((5 : ℝ) / 4) * M ^ ((5 : ℝ) / 4)) *
          |(a : ℝ) - (b : ℝ)| ^ ((5 : ℝ) / 4) := by
        rw [hexpand, hji_rpow]
        ring
    _ ≤ (2 * B) ^ (5 : ℕ) * 324 * |(a : ℝ) - (b : ℝ)| ^ ((5 : ℝ) / 4) := by
        gcongr
        dsimp only [s, N, M]
        exact scaled_grid_factor_le n

private lemma exists_integral_label_sub_pow_ten :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : PlaneTree) (u v : t.Vertex),
      ∫ δ, ((decorationLabel t δ u : ℝ) - decorationLabel t δ v) ^ (10 : ℕ)
          ∂(decorationLaw t : Measure _) ≤ C * (graphDist u.1 v.1 : ℝ) ^ (5 : ℕ) := by
  obtain ⟨C, hC0, hC⟩ := exists_integral_label_sub_pow_le 5
  refine ⟨C, hC0, fun t u v => ?_⟩
  simpa using hC t u v

private lemma decorationLaw_lintegral_scaledLabels_grid_le
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hCbound : ∀ (t : PlaneTree) (u v : t.Vertex),
      ∫ δ, ((decorationLabel t δ u : ℝ) - decorationLabel t δ v) ^ (10 : ℕ)
          ∂(decorationLaw t : Measure _) ≤ C * (graphDist u.1 v.1 : ℝ) ^ (5 : ℕ))
    {n : ℕ} (t : PlaneTreeWithEdges (n + 1))
    (hgood : ContourHolder t.1 (1 / 4 : ℝ) (B * ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)))
    {i j : ℕ} (hi : i ≤ 2 * (n + 1)) (hj : j ≤ 2 * (n + 1)) {a b : I}
    (ha : ((2 * (n + 1) : ℕ) : ℝ) * (a : ℝ) = i)
    (hb : ((2 * (n + 1) : ℕ) : ℝ) * (b : ℝ) = j) :
    ∫⁻ δ, edist ((decoratedTreeOf t δ).scaledLabels a)
        ((decoratedTreeOf t δ).scaledLabels b) ^ (10 : ℝ)
        ∂(decorationLaw t.1 : Measure _)
      ≤ ENNReal.ofReal (C * (2 * B) ^ (5 : ℕ) * 324) * edist a b ^ ((5 : ℝ) / 4) := by
  let u := contourVertex t.1 i
  let v := contourVertex t.1 j
  let s := triangulationScale (n + 3)
  have hs0 : 0 ≤ s := (triangulationScale_pos (by omega)).le
  have hi' : i ≤ 2 * (t.1.size - 1) := by rw [t.2]; omega
  have hj' : j ≤ 2 * (t.1.size - 1) := by rw [t.2]; omega
  have hpoint : ∀ δ : ∀ w : t.1.Vertex, Decoration (outdegree w),
      edist ((decoratedTreeOf t δ).scaledLabels a)
          ((decoratedTreeOf t δ).scaledLabels b) ^ (10 : ℝ) =
        ENNReal.ofReal (s ^ (10 : ℕ) *
          (((decorationLabel t.1 δ u : ℤ) : ℝ) -
            ((decorationLabel t.1 δ v : ℤ) : ℝ)) ^ (10 : ℕ)) := by
    intro δ
    have hsa := scaledLabels_apply_of_eq (decoratedTreeOf t δ) hi ha
    have hsb := scaledLabels_apply_of_eq (decoratedTreeOf t δ) hj hb
    rw [hsa, hsb, cornerLabel_decoratedTreeOf, cornerLabel_decoratedTreeOf]
    dsimp only [u, v, s]
    rw [edist_dist, Real.dist_eq]
    have hmul : triangulationScale (n + 3) *
          ((decorationLabel t.1 δ (contourVertex t.1 i) : ℤ) : ℝ) -
        triangulationScale (n + 3) *
          ((decorationLabel t.1 δ (contourVertex t.1 j) : ℤ) : ℝ) =
        triangulationScale (n + 3) *
          (((decorationLabel t.1 δ (contourVertex t.1 i) : ℤ) : ℝ) -
            ((decorationLabel t.1 δ (contourVertex t.1 j) : ℤ) : ℝ)) := by
      ring
    rw [hmul, abs_mul, abs_of_nonneg hs0,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hs0 (abs_nonneg _)) (by norm_num : (0 : ℝ) ≤ 10)]
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
    congr 1
    have hxpow : |((decorationLabel t.1 δ (contourVertex t.1 i) : ℤ) : ℝ) -
        ((decorationLabel t.1 δ (contourVertex t.1 j) : ℤ) : ℝ)| ^ (10 : ℕ) =
        (((decorationLabel t.1 δ (contourVertex t.1 i) : ℤ) : ℝ) -
          ((decorationLabel t.1 δ (contourVertex t.1 j) : ℤ) : ℝ)) ^ (10 : ℕ) := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, sq_abs, ← pow_mul]
    exact congrArg (fun y : ℝ => s ^ (10 : ℕ) * y) hxpow
  rw [lintegral_congr hpoint]
  rw [lintegral_ofReal_eq_integral_of_finite]
  swap
  · intro δ
    positivity
  have hRHS : ENNReal.ofReal (C * (2 * B) ^ (5 : ℕ) * 324) * edist a b ^ ((5 : ℝ) / 4) =
      ENNReal.ofReal (C * (2 * B) ^ (5 : ℕ) * 324 * |(a : ℝ) - (b : ℝ)| ^ ((5 : ℝ) / 4)) := by
    rw [edist_dist, Subtype.dist_eq, Real.dist_eq,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ (5 : ℝ) / 4),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ C * (2 * B) ^ (5 : ℕ) * 324)]
  rw [hRHS]
  apply ENNReal.ofReal_le_ofReal
  have hCstep : ∫ δ, s ^ (10 : ℕ) *
      (((decorationLabel t.1 δ u : ℤ) : ℝ) - ((decorationLabel t.1 δ v : ℤ) : ℝ)) ^ (10 : ℕ)
      ∂(decorationLaw t.1 : Measure _) =
      s ^ (10 : ℕ) * ∫ δ,
      (((decorationLabel t.1 δ u : ℤ) : ℝ) - ((decorationLabel t.1 δ v : ℤ) : ℝ)) ^ (10 : ℕ)
      ∂(decorationLaw t.1 : Measure _) := by
    rw [integral_const_mul]
  rw [hCstep]
  have hlab := hCbound t.1 u v
  have hstep : s ^ (10 : ℕ) * ∫ δ,
      (((decorationLabel t.1 δ u : ℤ) : ℝ) - ((decorationLabel t.1 δ v : ℤ) : ℝ)) ^ (10 : ℕ)
      ∂(decorationLaw t.1 : Measure _) ≤
      s ^ (10 : ℕ) * (C * (graphDist u.1 v.1 : ℝ) ^ (5 : ℕ)) :=
    mul_le_mul_of_nonneg_left hlab (pow_nonneg hs0 _)
  have hgdist_le : (graphDist u.1 v.1 : ℝ) ≤
      2 * (B * ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) * |(j : ℝ) - (i : ℝ)| ^ (1 / 4 : ℝ) := by
    have h := graphDist_contourVertex_le (α := (1 / 4 : ℝ))
      (B := B * ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) (by norm_num) (by positivity) hgood hi' hj'
    simpa [u, v] using h
  have hg0 : 0 ≤ (graphDist u.1 v.1 : ℝ) := Nat.cast_nonneg _
  have hscaled := scaled_graphDist_pow_five_le (B := B) hB ha hb hg0 hgdist_le
  calc s ^ (10 : ℕ) * ∫ δ,
        (((decorationLabel t.1 δ u : ℤ) : ℝ) - ((decorationLabel t.1 δ v : ℤ) : ℝ)) ^ (10 : ℕ)
        ∂(decorationLaw t.1 : Measure _)
      ≤ s ^ (10 : ℕ) * (C * (graphDist u.1 v.1 : ℝ) ^ (5 : ℕ)) := hstep
    _ = C * (s ^ (10 : ℕ) * (graphDist u.1 v.1 : ℝ) ^ (5 : ℕ)) := by ring
    _ ≤ C * ((2 * B) ^ (5 : ℕ) * 324 * |(a : ℝ) - (b : ℝ)| ^ ((5 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hscaled hC
    _ = C * (2 * B) ^ (5 : ℕ) * 324 * |(a : ℝ) - (b : ℝ)| ^ ((5 : ℝ) / 4) := by ring

private lemma truncatedLabelLaw_grid_moment_le
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hCbound : ∀ (t : PlaneTree) (u v : t.Vertex),
      ∫ δ, ((decorationLabel t δ u : ℝ) - decorationLabel t δ v) ^ (10 : ℕ)
          ∂(decorationLaw t : Measure _) ≤ C * (graphDist u.1 v.1 : ℝ) ^ (5 : ℕ))
    {n : ℕ} {a b : I}
    (ha : ∃ i : ℕ, ((2 * (n + 1) : ℕ) : ℝ) * (a : ℝ) = i)
    (hb : ∃ j : ℕ, ((2 * (n + 1) : ℕ) : ℝ) * (b : ℝ) = j) :
    ∫⁻ f, edist (f a) (f b) ^ (10 : ℝ) ∂(truncatedLabelLaw B n : Measure C(I, ℝ)) ≤
      ENNReal.ofReal (C * (2 * B) ^ (5 : ℕ) * 324) * edist a b ^ ((5 : ℝ) / 4) := by
  classical
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  have hMpos : (0 : ℝ) < ((2 * (n + 1) : ℕ) : ℝ) := by positivity
  have hi_le : i ≤ 2 * (n + 1) := by
    have h : (i : ℝ) ≤ ((2 * (n + 1) : ℕ) : ℝ) := by
      rw [← hi]
      exact mul_le_of_le_one_right hMpos.le (by exact_mod_cast a.2.2)
    exact_mod_cast h
  have hj_le : j ≤ 2 * (n + 1) := by
    have h : (j : ℝ) ≤ ((2 * (n + 1) : ℕ) : ℝ) := by
      rw [← hj]
      exact mul_le_of_le_one_right hMpos.le (by exact_mod_cast b.2.2)
    exact_mod_cast h
  let good : DecoratedTree (n + 2) → Prop := fun T =>
    ContourHolder T.tree (1 / 4 : ℝ) (B * ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))
  rw [truncatedLabelLaw_apply_map,
    lintegral_map (measurable_edist_eval_rpow a b 10) Measurable.of_discrete]
  have hpoint : ∀ T : DecoratedTree (n + 2),
      edist (truncatedLabels B n T a) (truncatedLabels B n T b) ^ (10 : ℝ) =
        ENNReal.ofReal (if good T then
          |T.scaledLabels a - T.scaledLabels b| ^ (10 : ℕ) else 0) := by
    intro T
    by_cases hg : good T
    · have hg' : ContourHolder T.tree (1 / 4 : ℝ)
          (B * ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := hg
      rw [truncatedLabels, ite_eq_left hg', ite_eq_left hg']
      rw [edist_dist, Real.dist_eq,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 10)]
      congr 1
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    · have hg' : ¬ ContourHolder T.tree (1 / 4 : ℝ)
          (B * ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := hg
      rw [truncatedLabels, ite_eq_right hg', ite_eq_right hg']
      simp
  rw [lintegral_congr hpoint]
  rw [lintegral_uniformLaw_ofReal_eq_integral]
  swap
  · intro T
    split_ifs <;> positivity
  have hRHS : ENNReal.ofReal (C * (2 * B) ^ (5 : ℕ) * 324) * edist a b ^ ((5 : ℝ) / 4) =
      ENNReal.ofReal (C * (2 * B) ^ (5 : ℕ) * 324 * |(a : ℝ) - (b : ℝ)| ^ ((5 : ℝ) / 4)) := by
    rw [edist_dist, Subtype.dist_eq, Real.dist_eq,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ (5 : ℝ) / 4),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ C * (2 * B) ^ (5 : ℕ) * 324)]
  rw [hRHS]
  apply ENNReal.ofReal_le_ofReal
  let F : DecoratedTree (n + 2) → ℝ := fun T =>
    if good T then |T.scaledLabels a - T.scaledLabels b| ^ (10 : ℕ) else 0
  change ∫ T : DecoratedTree (n + 2), F T
      ∂(uniformLaw (DecoratedTree (n + 2)) : Measure _) ≤
    C * (2 * B) ^ (5 : ℕ) * 324 * |(a : ℝ) - (b : ℝ)| ^ ((5 : ℝ) / 4)
  rw [integral_uniformLaw_decoratedTree (n + 1) F]
  have hbound : ∀ t : PlaneTreeWithEdges (n + 1),
      ∫ δ, F (decoratedTreeOf t δ) ∂(decorationLaw t.1 : Measure _) ≤
        C * (2 * B) ^ (5 : ℕ) * 324 * |(a : ℝ) - (b : ℝ)| ^ ((5 : ℝ) / 4) := by
    intro t
    by_cases hg : ContourHolder t.1 (1 / 4 : ℝ) (B * ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))
    · have hFeq : ∀ δ : ∀ w : t.1.Vertex, Decoration (outdegree w),
          F (decoratedTreeOf t δ) = |(decoratedTreeOf t δ).scaledLabels a -
            (decoratedTreeOf t δ).scaledLabels b| ^ (10 : ℕ) := by
        intro δ
        have hg' : good (decoratedTreeOf t δ) := by
          dsimp [good, decoratedTreeOf]
          exact hg
        dsimp only [F]
        rw [ite_eq_left hg']
      rw [integral_congr_ae (Filter.Eventually.of_forall hFeq)]
      have hnonneg : ∀ δ : ∀ w : t.1.Vertex, Decoration (outdegree w),
          0 ≤ |(decoratedTreeOf t δ).scaledLabels a -
            (decoratedTreeOf t δ).scaledLabels b| ^ (10 : ℕ) := fun _ => by positivity
      have hlint_eq : ∫⁻ δ, ENNReal.ofReal (|(decoratedTreeOf t δ).scaledLabels a -
            (decoratedTreeOf t δ).scaledLabels b| ^ (10 : ℕ))
            ∂(decorationLaw t.1 : Measure _) =
          ENNReal.ofReal (∫ δ, |(decoratedTreeOf t δ).scaledLabels a -
            (decoratedTreeOf t δ).scaledLabels b| ^ (10 : ℕ)
            ∂(decorationLaw t.1 : Measure _)) :=
        lintegral_ofReal_eq_integral_of_finite _ hnonneg
      have hlint_edist : ∫⁻ δ, ENNReal.ofReal (|(decoratedTreeOf t δ).scaledLabels a -
            (decoratedTreeOf t δ).scaledLabels b| ^ (10 : ℕ))
            ∂(decorationLaw t.1 : Measure _) =
          ∫⁻ δ, edist ((decoratedTreeOf t δ).scaledLabels a)
            ((decoratedTreeOf t δ).scaledLabels b) ^ (10 : ℝ)
            ∂(decorationLaw t.1 : Measure _) := by
        apply lintegral_congr
        intro δ
        rw [edist_dist, Real.dist_eq,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 10)]
        congr 1
        rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hlin := decorationLaw_lintegral_scaledLabels_grid_le hC hB hCbound t hg hi_le hj_le hi hj
      rw [hRHS] at hlin
      rw [← hlint_edist, hlint_eq] at hlin
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlin
    · have hFzero : ∀ δ : ∀ w : t.1.Vertex, Decoration (outdegree w),
          F (decoratedTreeOf t δ) = 0 := by
        intro δ
        have hg' : ¬ good (decoratedTreeOf t δ) := by
          dsimp [good, decoratedTreeOf]
          exact hg
        dsimp only [F]
        rw [ite_eq_right hg']
      rw [integral_congr_ae (Filter.Eventually.of_forall hFzero)]
      simp only [integral_zero]
      positivity
  calc ∫ t : PlaneTreeWithEdges (n + 1),
        ∫ δ, F (decoratedTreeOf t δ) ∂(decorationLaw t.1 : Measure _)
          ∂(planeTreeLaw (n + 1) : Measure _)
      ≤ ∫ _ : PlaneTreeWithEdges (n + 1),
          (C * (2 * B) ^ (5 : ℕ) * 324 * |(a : ℝ) - (b : ℝ)| ^ ((5 : ℝ) / 4))
          ∂(planeTreeLaw (n + 1) : Measure _) :=
        integral_mono_ae Integrable.of_finite (integrable_const _)
          (Filter.Eventually.of_forall hbound)
    _ = C * (2 * B) ^ (5 : ℕ) * 324 * |(a : ℝ) - (b : ℝ)| ^ ((5 : ℝ) / 4) := by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma truncatedLabelLaw_zero (B : ℝ) (n : ℕ) :
    ∀ᵐ f ∂(truncatedLabelLaw B n : Measure C(I, ℝ)), f 0 = 0 := by
  classical
  rw [truncatedLabelLaw_apply_map]
  have hclosed : IsClosed {f : C(I, ℝ) | f 0 = 0} :=
    isClosed_eq (continuous_eval_const 0) continuous_const
  rw [MeasureTheory.ae_map_iff (hf := Measurable.of_discrete.aemeasurable)
    (hp := hclosed.measurableSet)]
  refine Filter.Eventually.of_forall fun T => ?_
  unfold truncatedLabels
  by_cases hg : ContourHolder T.tree (1 / 4 : ℝ)
      (B * ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))
  · rw [ite_eq_left hg]
    exact scaledLabels_zero n T
  · rw [ite_eq_right hg]
    simp

private lemma truncatedLabelLaw_moment_le {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hCbound : ∀ (t : PlaneTree) (u v : t.Vertex),
      ∫ δ, ((decorationLabel t δ u : ℝ) - decorationLabel t δ v) ^ (10 : ℕ)
          ∂(decorationLaw t : Measure _) ≤ C * (graphDist u.1 v.1 : ℝ) ^ (5 : ℕ)) :
    ∃ M : ℝ≥0, ∀ (n : ℕ) (s u : I),
      ∫⁻ f, edist (f s) (f u) ^ (10 : ℝ) ∂(truncatedLabelLaw B n : Measure C(I, ℝ))
        ≤ (M : ℝ≥0∞) * edist s u ^ ((5 : ℝ) / 4) := by
  obtain ⟨Cgrid, hgrid⟩ := exists_lintegral_edist_le_of_grid
    (p := (10 : ℝ)) (q := ((5 : ℝ) / 4)) (by norm_num) (by norm_num)
  let M₀ : ℝ≥0 := ⟨C * (2 * B) ^ (5 : ℕ) * 324, by positivity⟩
  refine ⟨Cgrid * M₀, ?_⟩
  intro n s u
  let P : Measure C(I, ℝ) := (truncatedLabelLaw B n : Measure C(I, ℝ))
  have haff : ∀ᵐ f ∂P, IsGridAffine (2 * (n + 1)) f := by
    rw [show P = (uniformLaw (DecoratedTree (n + 2)) : Measure _).map (truncatedLabels B n) from
      truncatedLabelLaw_apply_map B n]
    have hclosed := isClosed_isGridAffine (2 * (n + 1))
    rw [MeasureTheory.ae_map_iff (hf := Measurable.of_discrete.aemeasurable)
      (hp := hclosed.measurableSet)]
    refine Filter.Eventually.of_forall fun T => ?_
    unfold truncatedLabels
    by_cases hg : ContourHolder T.tree (1 / 4 : ℝ)
        (B * ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))
    · rw [ite_eq_left hg]
      exact scaledLabels_gridAffine T
    · rw [ite_eq_right hg]
      intro i hi a b s ha hb has hsb
      simp
  have hint : ∀ a b : I,
      (∃ i : ℕ, ((2 * (n + 1) : ℕ) : ℝ) * (a : ℝ) = i) →
      (∃ j : ℕ, ((2 * (n + 1) : ℕ) : ℝ) * (b : ℝ) = j) →
      ∫⁻ f, edist (f a) (f b) ^ (10 : ℝ) ∂P ≤
        (M₀ : ℝ≥0∞) * edist a b ^ ((5 : ℝ) / 4) := by
    intro a b ha hb
    have h := truncatedLabelLaw_grid_moment_le hC hB hCbound ha hb
    have hM₀ : ENNReal.ofReal (C * (2 * B) ^ (5 : ℕ) * 324) = (M₀ : ℝ≥0∞) :=
      ENNReal.ofReal_coe_nnreal (p := M₀)
    simpa [P, hM₀] using h
  have hPbound := hgrid (2 * (n + 1)) P (M₀ : ℝ≥0) (by omega) haff hint s u
  simpa [P] using hPbound

private lemma isTightMeasureSet_range_snd_decoratedCodeLaw :
    IsTightMeasureSet (Set.range fun n =>
      (((decoratedCodeLaw n).map Prod.snd : ProbabilityMeasure C(I, ℝ)) : Measure C(I, ℝ))) := by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · refine ⟨∅, isCompact_empty, fun μ hμ => ?_⟩
    rcases hμ with ⟨n, rfl⟩
    rw [Set.compl_empty, measure_univ]
    exact hε1
  · have hε_lt : ε < 1 := lt_of_not_ge hε1
    have hε_ne_top : ε ≠ ∞ := ne_top_of_lt (lt_of_lt_of_le hε_lt le_top)
    have hε_pos4 : 0 < ε / 4 := ENNReal.div_pos hε.ne' (by simp)
    have hε4_ne_top : ε / 4 ≠ ∞ := by
      rw [div_eq_mul_inv]
      exact ENNReal.mul_ne_top hε_ne_top (by norm_num)
    let η : ℝ := (ε / 4).toReal
    have hη_pos : 0 < η := by
      rw [ENNReal.toReal_pos_iff]
      exact ⟨hε_pos4, lt_of_le_of_ne le_top hε4_ne_top⟩
    have hη_ofReal : ENNReal.ofReal η = ε / 4 := ENNReal.ofReal_toReal hε4_ne_top
    obtain ⟨B, hBpos, hcontour⟩ :=
      isRegularOffspring_triangulationOffspring.exists_contourHolder
        (α := (1 / 4 : ℝ)) (by norm_num) (by norm_num) hη_pos
    obtain ⟨C, hC0, hC⟩ := exists_integral_label_sub_pow_ten
    obtain ⟨M, hM⟩ := truncatedLabelLaw_moment_le hC0 hBpos.le hC
    have hQtight : IsTightMeasureSet (Set.range fun n =>
        (truncatedLabelLaw B n : Measure C(I, ℝ))) := by
      refine isTightMeasureSet_range_of_lintegral_edist_le
        (p := (10 : ℝ)) (q := ((5 : ℝ) / 4)) (by norm_num) (by norm_num)
        (fun n => truncatedLabelLaw B n) M ?_ ?_
      · intro n
        exact truncatedLabelLaw_zero B n
      · intro n s u
        exact hM n s u
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hQtight
    obtain ⟨K, hKcompact, hKle⟩ := hQtight (ε / 2) (ENNReal.div_pos hε.ne' (by simp))
    have hKmeas : MeasurableSet Kᶜ := hKcompact.isClosed.measurableSet.compl
    refine ⟨K, hKcompact, fun μ hμ => ?_⟩
    rcases hμ with ⟨n, rfl⟩
    let μn : Measure (DecoratedTree (n + 2)) := uniformLaw (DecoratedTree (n + 2))
    have hbad : μn {T | ¬ ContourHolder T.tree (1 / 4 : ℝ)
        (B * ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))} ≤ ENNReal.ofReal η := by
      have hc := hcontour (n + 2) (by omega)
      have hpow : ((n + 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / 4) =
          ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
        congr 1
        norm_num
      rw [hpow] at hc
      have htree := uniformLaw_decoratedTree_tree (n + 1)
        {t : PlaneTree | ¬ ContourHolder t (1 / 4 : ℝ)
          (B * ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))}
      have htree' : μn {T | ¬ ContourHolder T.tree (1 / 4 : ℝ)
          (B * ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))} =
          (exactPlaneTreeLaw triangulationOffspring (n + 2) : Measure PlaneTree)
            {t | ¬ ContourHolder t (1 / 4 : ℝ)
              (B * ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))} := by
        simpa [μn] using htree
      rw [htree']
      exact hc
    have hcompare : (((decoratedCodeLaw n).map Prod.snd : ProbabilityMeasure C(I, ℝ)) :
        Measure C(I, ℝ)) (Kᶜ) ≤
        (truncatedLabelLaw B n : Measure C(I, ℝ)) (Kᶜ) + ENNReal.ofReal η := by
      rw [decoratedCodeLaw_snd_eq_map, truncatedLabelLaw_apply_map,
        Measure.map_apply_of_aemeasurable Measurable.of_discrete.aemeasurable hKmeas,
        Measure.map_apply_of_aemeasurable Measurable.of_discrete.aemeasurable hKmeas]
      have hsub : {T : DecoratedTree (n + 2) | T.scaledLabels ∈ Kᶜ} ⊆
          {T : DecoratedTree (n + 2) | truncatedLabels B n T ∈ Kᶜ} ∪
          {T : DecoratedTree (n + 2) | ¬ ContourHolder T.tree (1 / 4 : ℝ)
            (B * ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))} := by
        intro T hT
        by_cases hg : ContourHolder T.tree (1 / 4 : ℝ)
            (B * ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))
        · left
          change (if ContourHolder T.tree (1 / 4 : ℝ)
              (B * ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) then T.scaledLabels else
                (0 : C(I, ℝ))) ∈ Kᶜ
          rw [ite_eq_left hg]
          exact hT
        · exact Or.inr hg
      calc μn {T | T.scaledLabels ∈ Kᶜ}
          ≤ μn ({T | truncatedLabels B n T ∈ Kᶜ} ∪
              {T | ¬ ContourHolder T.tree (1 / 4 : ℝ)
                (B * ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))}) :=
            measure_mono hsub
        _ ≤ μn {T | truncatedLabels B n T ∈ Kᶜ} +
              μn {T | ¬ ContourHolder T.tree (1 / 4 : ℝ)
                (B * ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))} := measure_union_le _ _
        _ ≤ μn {T | truncatedLabels B n T ∈ Kᶜ} + ENNReal.ofReal η := by
            gcongr
    calc (((decoratedCodeLaw n).map Prod.snd : ProbabilityMeasure C(I, ℝ)) :
          Measure C(I, ℝ)) (Kᶜ)
        ≤ (truncatedLabelLaw B n : Measure C(I, ℝ)) (Kᶜ) + ENNReal.ofReal η := hcompare
      _ ≤ ε / 2 + ε / 4 := by
          gcongr
          · exact hKle _ ⟨n, rfl⟩
          · rw [hη_ofReal]
      _ ≤ ε := by
          have h42 : ε / 4 ≤ ε / 2 := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left
              (by norm_num : (4 : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹) (le_of_lt hε)
          calc ε / 2 + ε / 4 ≤ ε / 2 + ε / 2 := by
                gcongr
              _ = ε := ENNReal.add_halves ε

/-- The laws of the rescaled contour and labels of uniform decorated trees form a tight family. -/
theorem isTightMeasureSet_range_decoratedCodeLaw :
    IsTightMeasureSet (Set.range fun n => (decoratedCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ)))) := by
  let S := Set.range fun n => (decoratedCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ)))
  let P₁ : ℕ → ProbabilityMeasure (C(I, ℝ)) := fun n => (decoratedCodeLaw n).map Prod.fst
  let P₂ : ℕ → ProbabilityMeasure (C(I, ℝ)) := fun n => (decoratedCodeLaw n).map Prod.snd
  have hfst_image : Measure.fst '' S = Set.range fun n => (P₁ n : Measure C(I, ℝ)) := by
    ext μ
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, by simp [P₁, Measure.fst]⟩
    · rintro ⟨n, rfl⟩
      exact ⟨(decoratedCodeLaw n : Measure _), ⟨n, rfl⟩, by simp [P₁, Measure.fst]⟩
  have hsnd_image : Measure.snd '' S = Set.range fun n => (P₂ n : Measure C(I, ℝ)) := by
    ext μ
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, by simp [P₂, Measure.snd]⟩
    · rintro ⟨n, rfl⟩
      exact ⟨(decoratedCodeLaw n : Measure _), ⟨n, rfl⟩, by simp [P₂, Measure.snd]⟩
  have h₁_tight : IsTightMeasureSet (Set.range fun n => (P₁ n : Measure C(I, ℝ))) :=
    isTightMeasureSet_range_of_tendsto tendsto_decoratedCodeLaw_fst
  have h₂_tight : IsTightMeasureSet (Set.range fun n => (P₂ n : Measure C(I, ℝ))) :=
    isTightMeasureSet_range_snd_decoratedCodeLaw
  exact IsTightMeasureSet.prodMk (by rwa [hfst_image]) (by rwa [hsnd_image])

end BrownianMap
