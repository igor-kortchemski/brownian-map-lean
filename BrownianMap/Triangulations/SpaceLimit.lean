/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.TripleLimit
public import BrownianMap.Triangulations.SpaceConvergence

/-!
# The space of a uniform triangulation converges to the Brownian sphere
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

private lemma ae_map_sphereTriple (L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))) :
    ∀ᵐ x ∂((L : Measure (C(I, ℝ) × C(I, ℝ))).map sphereTriple),
      x.2.2 = (sphereTriple (x.1, x.2.1)).2.2 := by
  have h₁ : Measurable fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => (x.1, x.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have h₂ := (measurable_sphereTriple.comp h₁).snd.snd
  have h₃ : Measurable fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => x.2.2 := measurable_snd.snd
  exact (ae_map_iff measurable_sphereTriple.aemeasurable (measurableSet_eq_fun h₃ h₂)).2
    (.of_forall fun _ => rfl)

/-- **Convergence of the spaces for uniform codes.** -/
theorem tendsto_spaceLaw (Φ : ∀ n, TriangulationCoding n)
    {L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hL : IsLabelledExcursionLaw L) :
    Tendsto (fun n => (uniformLaw (DecoratedTree (n + 2) × Bool)).map (Φ n).space) atTop
      (𝓝 (sphereLaw L)) := by
  have hc : Measurable (fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => (x.1, x.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hL' : sphereLaw L = (L.map sphereTriple).map fun x => sphere (x.1, x.2.1) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [sphereLaw, ProbabilityMeasure.toMeasure_map]
    exact (Measure.map_map (measurable_sphere.comp hc) measurable_sphereTriple).symm
  rw [hL']
  refine tendsto_map_of_forall_tendsto (X := fun n => (Φ n).triple) (fun _ => .of_discrete)
    (fun _ => .of_discrete) (tendsto_tripleLaw Φ hL) (measurable_sphere.comp hc) ?_
  rw [ProbabilityMeasure.toMeasure_map]
  refine (ae_map_sphereTriple L).mono fun x hx φ hφ ω hω => ?_
  replace hx : x.2.2 = (dStarCode x.1 x.2.1).1 := hx
  have hD : IsPseudometricCode x.2.2 := hx ▸ (dStarCode x.1 x.2.1).2
  have hs : sphere (x.1, x.2.1) = PseudometricCode.space ⟨x.2.2, hD⟩ :=
    congrArg PseudometricCode.space (Subtype.ext hx.symm)
  rw [hs]
  exact tendsto_space Φ (φ := φ) (e := x.1) (z := x.2.1) (D := x.2.2) ω hφ hω hD

/-- A function of the measured metric space does not depend on the names of the darts or on the
root. -/
theorem isMapInvariant_space {n : ℕ} (g : BoundedContinuousFunction MeasuredGHSpace.{0} ℝ) :
    IsMapInvariant fun R : RawPointedPlanarMap (3 * (n + 3 - 2)) =>
      g (MeasuredGHSpace.scale (triangulationScale (n + 3)) (triangulationScale_pos (by omega))
        (planarSpace R.rotation)) where
  iso R S h := by
    obtain ⟨e, h₁, h₂, h₃, -⟩ := h
    rw [planarSpace_congr R.toRawBoundaryMap S.toRawBoundaryMap
      (rawBoundaryMapIso_iff.2 ⟨e, h₁, h₂, h₃⟩)]
  root _ _ := rfl

/-- The mean of a function of the rescaled space over uniform pointed triangulations is its integral
for the law of the space of a uniform triangulation. -/
theorem triangulationMean_space (n : ℕ) (g : BoundedContinuousFunction MeasuredGHSpace.{0} ℝ) :
    triangulationMean n (fun R => g (MeasuredGHSpace.scale (triangulationScale (n + 3))
      (triangulationScale_pos (by omega)) (planarSpace R.rotation))) =
      ∫ X, g X ∂(triangulationSpaceLaw n : Measure MeasuredGHSpace.{0}) := by
  rw [triangulationSpaceLaw, ProbabilityMeasure.toMeasure_map,
    integral_map .of_discrete g.continuous.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun M => ?_)
  have h : triangulationSpace M = planarSpace M.1.out.rotation := by
    unfold triangulationSpace
    conv_lhs => rw [← Quotient.out_eq M.1]
    rfl
  simp only [pointedMean, h]
  simp

/-- The statement of `uniformTriangulation_tendsto_ghp`. -/
theorem uniformTriangulation_tendsto_ghp_proof :
    ∃ L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)), IsLabelledExcursionLaw L ∧
      Tendsto triangulationSpaceLaw atTop (𝓝 (sphereLaw L)) := by
  obtain ⟨L, hL⟩ := exists_isLabelledExcursionLaw
  refine ⟨L, hL, ?_⟩
  let Φ (n : ℕ) : TriangulationCoding n := (nonempty_triangulationCoding n).some
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun g => ?_
  have h₁ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (tendsto_spaceLaw Φ hL) g
  have h₂ := tendsto_transferError.const_mul ‖g‖
  rw [mul_zero] at h₂
  have h₃ : Tendsto (fun n => ∫ X, g X ∂(triangulationSpaceLaw n : Measure MeasuredGHSpace.{0}) -
      ∫ X, g X ∂((uniformLaw (DecoratedTree (n + 2) × Bool)).map (Φ n).space :
        Measure MeasuredGHSpace.{0})) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) h₂
    have h := (Φ n).abs_triangulationMean_sub_le (isMapInvariant_space g)
      (B := ‖g‖) fun R => g.norm_coe_le_norm _
    rw [triangulationMean_space] at h
    rw [ProbabilityMeasure.toMeasure_map (uniformLaw (DecoratedTree (n + 2) × Bool)),
      integral_map .of_discrete g.continuous.aestronglyMeasurable, Real.norm_eq_abs]
    exact h
  have h₄ := h₃.add h₁
  rw [zero_add] at h₄
  exact h₄.congr fun n => sub_add_cancel _ _

end BrownianMap
