/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.CodeDefs
public import BrownianMap.Triangulations.DecoratedLaw
import all BrownianMap.Quadrangulations.TreeLaw

/-!
# Convergence of the rescaled contour
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

/-- The coefficient `B (k + 2) / (k + 2)` for `B n = (√3 / 2) √n`. -/
private noncomputable def contourCoefficient (k : ℕ) : ℝ :=
  (Real.sqrt 3 / 2) * Real.sqrt ((k + 2 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)

/-- The ratio `√((k + 2) / (k + 3))` comparing the two contour amplitudes. -/
private noncomputable def contourRatio (k : ℕ) : ℝ :=
  Real.sqrt (((k + 2 : ℕ) : ℝ) / ((k + 3 : ℕ) : ℝ))

/-- The square of the triangulation scale is `√(3 / m)`. -/
theorem triangulationScale_sq_eq_sqrt (m : ℕ) (hm : 0 < m) :
    (triangulationScale m) ^ 2 = Real.sqrt (3 / (m : ℝ)) := by
  unfold triangulationScale
  have hx : 0 ≤ (3 : ℝ) / (m : ℝ) := by positivity
  rw [Real.sqrt_eq_rpow]
  conv_lhs => rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- The triangulation scale tends to zero. -/
theorem tendsto_triangulationScale_zero :
    Tendsto (fun n : ℕ => triangulationScale (n + 3)) atTop (𝓝 0) := by
  have h3 : Tendsto (fun n : ℕ => (3 : ℝ) / ((n + 3 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ)).comp (tendsto_add_atTop_nat 3)
  have h := ((Real.continuous_rpow_const (q := (1 / 4 : ℝ)) (by norm_num)).tendsto 0).comp h3
  simpa [triangulationScale, Function.comp_def,
    Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using h

/-- The two contour amplitudes differ by the factor `contourRatio`. -/
private theorem contourRatio_mul (k : ℕ) :
    contourRatio k * contourCoefficient k = (triangulationScale (k + 3)) ^ 2 / 2 := by
  unfold contourRatio contourCoefficient
  rw [triangulationScale_sq_eq_sqrt (k + 3) (by omega)]
  have hx : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hy : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) := by positivity
  rw [Real.sqrt_div (le_of_lt hx), Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
  have hx0 : ((k + 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hx
  have hy0 : ((k + 3 : ℕ) : ℝ) ≠ 0 := ne_of_gt hy
  have hsx : Real.sqrt ((k + 2 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hsy : Real.sqrt ((k + 3 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  field_simp
  ring_nf
  rw [Real.sq_sqrt (show (0 : ℝ) ≤ ((2 + k : ℕ) : ℝ) by positivity)]

/-- The ratio `contourRatio` tends to `1`. -/
private theorem tendsto_contourRatio : Tendsto contourRatio atTop (𝓝 1) := by
  have hnat : Tendsto (fun k : ℕ => ((k + 3 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  have hinv : Tendsto (fun k : ℕ => ((k + 3 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hnat
  have hbase : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ) / ((k + 3 : ℕ) : ℝ))
      atTop (𝓝 1) := by
    have heq : (fun k : ℕ => ((k + 2 : ℕ) : ℝ) / ((k + 3 : ℕ) : ℝ)) =
        fun k : ℕ => 1 - ((k + 3 : ℕ) : ℝ)⁻¹ := by
      funext k
      have hk : ((k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      push_cast
      ring
    rw [heq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hcomp : Tendsto
      (fun k : ℕ => Real.sqrt (((k + 2 : ℕ) : ℝ) / ((k + 3 : ℕ) : ℝ)))
      atTop (𝓝 (Real.sqrt 1)) := (Real.continuous_sqrt.tendsto 1).comp hbase
  rw [Real.sqrt_one] at hcomp
  exact hcomp

/-- The first marginal of the decorated code law is the scaled contour of the plane tree. -/
theorem decoratedCodeLaw_fst_eq (n : ℕ) :
    (decoratedCodeLaw n).map Prod.fst =
      (uniformLaw (DecoratedTree (n + 2))).map
        (fun T : DecoratedTree (n + 2) =>
          (triangulationScale (n + 3) ^ 2 / 2) • T.tree.contourFunction) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [decoratedCodeLaw, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_fst (measurable_from_top)]
  rfl

/-- The contour depends only on the plane tree, so its law under the decorated tree equals
its law under the exact plane-tree law. -/
private theorem uniformLaw_decoratedTree_contour_eq (n : ℕ) (a : ℝ) :
    (uniformLaw (DecoratedTree (n + 2))).map
        (fun T : DecoratedTree (n + 2) => a • T.tree.contourFunction) =
      (exactPlaneTreeLaw triangulationOffspring (n + 2)).map
        (fun t : PlaneTree => a • t.contourFunction) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_from_top hs, Measure.map_apply measurable_from_top hs]
  exact uniformLaw_decoratedTree_tree (n + 1)
    {t : PlaneTree | a • t.contourFunction ∈ s}

/-- The second marginal of the height-contour law is the scaled contour of the exact plane
tree. -/
private theorem exactHeightLibContourLaw_snd {μ : PMF ℕ} {B : ℕ → ℝ} {N : ℕ}
    (hN : Admissible μ N) :
    (BGW.StableTrees.ExactContour.exactHeightLibContourLaw μ B N hN).map Prod.snd =
      (exactPlaneTreeLaw μ N).map
        (fun t : PlaneTree => (B N / (N : ℝ)) • t.contourFunction) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
  change Measure.map Prod.snd (Measure.map
      (BGW.StableTrees.ExactContour.heightLibContourPath B N)
      (BGW.StableTrees.DiscreteForest.exactTreeLaw μ N :
        Measure BGW.LocallyFinite.Tree)) =
    Measure.map (fun t : PlaneTree => (B N / (N : ℝ)) • t.contourFunction)
      (Measure.map finiteTreeOrLeaf
        (BGW.StableTrees.DiscreteForest.exactTreeLaw μ N :
          Measure BGW.LocallyFinite.Tree))
  rw [Measure.map_map measurable_snd
      (BGW.StableTrees.ExactContour.measurable_heightLibContourPath B N),
    Measure.map_map measurable_from_top measurable_finiteTreeOrLeaf]
  apply Measure.map_congr
  filter_upwards [ae_exactTreeLaw_finite_size hN] with τ hτ
  simp only [Function.comp_apply, BGW.StableTrees.ExactContour.heightLibContourPath,
    hτ.1, dite_eq_left, finiteTreeOrLeaf]

/-- Pairing the contour with the amplitude ratio, then scaling, gives the contour with the
triangulation amplitude. -/
private theorem pair_smul_eq_scaled (k : ℕ) :
    (((uniformLaw (DecoratedTree (k + 2))).map
        (fun T : DecoratedTree (k + 2) =>
          (contourCoefficient k • T.tree.contourFunction, contourRatio k))).map
      (fun p : C(I, ℝ) × ℝ => p.2 • p.1)) =
    (uniformLaw (DecoratedTree (k + 2))).map
      (fun T : DecoratedTree (k + 2) =>
        (triangulationScale (k + 3) ^ 2 / 2) • T.tree.contourFunction) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (by fun_prop) (measurable_from_top)]
  apply Measure.map_congr
  filter_upwards with T
  simp only [Function.comp_apply, smul_smul]
  rw [contourRatio_mul]

/-- The rescaled contour of a uniform decorated tree converges in law to the standard Brownian
excursion. -/
theorem tendsto_decoratedCodeLaw_fst :
    Tendsto (fun n => (decoratedCodeLaw n).map Prod.fst) atTop
      (𝓝 StandardBrownianExcursion.law) := by
  have hreg := isRegularOffspring_triangulationOffspring
  have hc : IsCritical triangulationOffspring := hreg.critical
  have hmem : MemLp (fun j : ℕ => (j : ℝ)) 2 triangulationOffspring.toMeasure :=
    hreg.memLp 2
  have hvar : ∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw triangulationOffspring = 3 :=
    integral_sq_stepLaw_triangulationOffspring
  have hq : ∀ k : ℕ, Admissible triangulationOffspring (k + 2) :=
    fun k => hreg.admissible (by omega)
  have hmain :=
    BGW.StableTrees.ExactContour.tendsto_exactHeightLibContour_finiteVariance hc
      hreg.apply_one_ne_one hmem (tendsto_add_atTop_nat 2) hq
  dsimp only at hmain
  simp only [hvar] at hmain
  have h2 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hmain continuous_snd
  rw [vervaatBridge_diag_snd] at h2
  let Q : ℕ → ProbabilityMeasure (C(I, ℝ)) := fun k =>
    (uniformLaw (DecoratedTree (k + 2))).map
      (fun T : DecoratedTree (k + 2) => contourCoefficient k • T.tree.contourFunction)
  have h3 : Tendsto Q atTop (𝓝 BGW.ContinuumTrees.VervaatBridge.law) := by
    refine h2.congr' ?_
    filter_upwards with k
    calc
      (BGW.StableTrees.ExactContour.exactHeightLibContourLaw triangulationOffspring
          (fun n : ℕ => (Real.sqrt 3 / 2) * Real.sqrt (n : ℝ)) (k + 2) (hq k)).map Prod.snd
          = (exactPlaneTreeLaw triangulationOffspring (k + 2)).map
              (fun t : PlaneTree => contourCoefficient k • t.contourFunction) := by
            simpa only [contourCoefficient] using
              exactHeightLibContourLaw_snd (B := fun n : ℕ =>
                (Real.sqrt 3 / 2) * Real.sqrt (n : ℝ)) (N := k + 2) (hq k)
      _ = Q k := (uniformLaw_decoratedTree_contour_eq k (contourCoefficient k)).symm
  have herr : ∀ ε > 0, Tendsto (fun k : ℕ =>
      ((uniformLaw (DecoratedTree (k + 2)) :
          Measure (DecoratedTree (k + 2))).real
        {ω : DecoratedTree (k + 2) | ε < dist (contourRatio k) 1}))
      atTop (𝓝 0) := by
    intro ε hε
    have hev : ∀ᶠ k in atTop, dist (contourRatio k) 1 < ε :=
      tendsto_contourRatio.eventually (Metric.ball_mem_nhds (1 : ℝ) hε)
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hev] with k hk
    have hset : {ω : DecoratedTree (k + 2) | ε < dist (contourRatio k) 1} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact hk.le
    simp [hset]
  have hslutsky := BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error
    (Ω := fun k : ℕ => DecoratedTree (k + 2))
    (μ := fun k : ℕ => uniformLaw (DecoratedTree (k + 2)))
    (X := fun k (T : DecoratedTree (k + 2)) =>
      contourCoefficient k • T.tree.contourFunction)
    (Y := fun k (_ : DecoratedTree (k + 2)) => contourRatio k)
    (P := BGW.ContinuumTrees.VervaatBridge.law) (c := (1 : ℝ))
    (fun k => measurable_from_top) (fun k => measurable_const)
    (by simpa only [Q] using h3) herr
  have hsmul : Continuous (fun p : C(I, ℝ) × ℝ => p.2 • p.1) :=
    continuous_smul.comp (continuous_snd.prodMk continuous_fst)
  have h5 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hslutsky hsmul
  rw [map_pair_smul_limit] at h5
  have h6 : Tendsto (fun k : ℕ => (decoratedCodeLaw k).map Prod.fst) atTop
      (𝓝 BGW.ContinuumTrees.VervaatBridge.law) := by
    refine h5.congr' ?_
    filter_upwards with k
    rw [pair_smul_eq_scaled k, ← decoratedCodeLaw_fst_eq k]
  simpa only [BGW.ContinuumTrees.StandardBrownianExcursion.law_eq_vervaatBridge] using h6

end BrownianMap

