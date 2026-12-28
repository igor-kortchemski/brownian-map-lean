/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.Transfer
public import BrownianMap.Triangulations.MapIsometry

/-!
# Distances between uniform vertices of uniform triangulations
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

private lemma integral_uniformLaw_isometryEquiv {m : ℕ} {R S : PlanarRotationSystem m}
    (e : PlanarVertex R ≃ᵢ PlanarVertex S) (f : PlanarVertex S → ℝ) :
    ∫ y, f y ∂(uniformLaw (PlanarVertex S) : Measure (PlanarVertex S)) =
      ∫ x, f (e x) ∂(uniformLaw (PlanarVertex R) : Measure (PlanarVertex R)) := by
  have h : (uniformLaw (PlanarVertex R)).map e = uniformLaw (PlanarVertex S) :=
    uniformLaw_map_equiv e.toEquiv e.continuous.measurable
  rw [← h, ProbabilityMeasure.toMeasure_map,
    integral_map e.continuous.measurable.aemeasurable .of_discrete]

/-- The mean for two uniform vertices depends neither on the names of the darts nor on the root. -/
theorem isMapInvariant_twoPoint {m : ℕ} (s : ℝ) (h : BoundedContinuousFunction ℝ ℝ) :
    IsMapInvariant (twoPoint (m := m) s h) where
  iso R S hRS := by
    obtain ⟨e, -⟩ := hRS.exists_isometryEquiv
    unfold twoPoint
    rw [integral_uniformLaw_isometryEquiv e]
    refine integral_congr_ae (.of_forall fun x => ?_)
    beta_reduce
    rw [integral_uniformLaw_isometryEquiv e]
    simp only [e.dist_eq]
  root _ _ := rfl

/-- The mean for one uniform vertex depends neither on the names of the darts nor on the root. -/
theorem isMapInvariant_onePoint {m : ℕ} (s : ℝ) (h : BoundedContinuousFunction ℝ ℝ) :
    IsMapInvariant (onePoint (m := m) s h) where
  iso R S hRS := by
    obtain ⟨e, he⟩ := hRS.exists_isometryEquiv
    unfold onePoint
    rw [integral_uniformLaw_isometryEquiv e]
    simp_rw [← he, e.dist_eq]
  root _ _ := rfl

private lemma abs_integral_le_of_abs_le {α : Type*} [MeasurableSpace α] (μ : ProbabilityMeasure α)
    {f : α → ℝ} {B : ℝ} (hf : ∀ x, |f x| ≤ B) : |∫ x, f x ∂(μ : Measure α)| ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := (μ : Measure α)) (f := f) (C := B)
    (.of_forall fun x => (Real.norm_eq_abs _).trans_le (hf x))
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h

/-- The mean for two uniform vertices is bounded like the function. -/
theorem abs_twoPoint_le {m : ℕ} (s : ℝ) (h : BoundedContinuousFunction ℝ ℝ)
    (R : RawPointedPlanarMap m) : |twoPoint s h R| ≤ ‖h‖ :=
  abs_integral_le_of_abs_le _ fun _ => abs_integral_le_of_abs_le _ fun _ => h.norm_coe_le_norm _

/-- The mean for one uniform vertex is bounded like the function. -/
theorem abs_onePoint_le {m : ℕ} (s : ℝ) (h : BoundedContinuousFunction ℝ ℝ)
    (R : RawPointedPlanarMap m) : |onePoint s h R| ≤ ‖h‖ :=
  abs_integral_le_of_abs_le _ fun _ => h.norm_coe_le_norm _

/-- Under `pointedMean` the distinguished vertex is uniform, so that the two-point function has the
same mean as the one-point function. -/
theorem pointedMean_twoPoint {m : ℕ} (s : ℝ) (h : BoundedContinuousFunction ℝ ℝ)
    (R : RawBoundaryMap m) : pointedMean (twoPoint s h) R = pointedMean (onePoint s h) R := by
  have h₁ : pointedMean (twoPoint s h) R =
      ∫ x : PlanarVertex R.rotation, ∫ y : PlanarVertex R.rotation, h (s * dist x y)
        ∂(uniformLaw (PlanarVertex R.rotation) : Measure (PlanarVertex R.rotation))
        ∂(uniformLaw (PlanarVertex R.rotation) : Measure (PlanarVertex R.rotation)) := by
    have h₀ : pointedMean (twoPoint s h) R = ∫ _ : PlanarVertex R.rotation,
        (∫ x : PlanarVertex R.rotation, ∫ y : PlanarVertex R.rotation, h (s * dist x y)
          ∂(uniformLaw (PlanarVertex R.rotation) : Measure (PlanarVertex R.rotation))
          ∂(uniformLaw (PlanarVertex R.rotation) : Measure (PlanarVertex R.rotation)))
        ∂(uniformLaw (PlanarVertex R.rotation) : Measure (PlanarVertex R.rotation)) := rfl
    rw [h₀, integral_const, probReal_univ, one_smul]
  rw [h₁]
  refine integral_congr_ae (.of_forall fun v => integral_congr_ae (.of_forall fun y => ?_))
  change h (s * dist v y) = h (s * dist y v)
  rw [dist_comm]

/-- Under the uniform law on codes, the two means are almost equal. -/
theorem TriangulationCoding.abs_integral_twoPoint_sub_le {n : ℕ} (Φ : TriangulationCoding n)
    (s : ℝ) (h : BoundedContinuousFunction ℝ ℝ) :
    |∫ c, twoPoint s h (Φ.map c)
          ∂(uniformLaw (DecoratedTree (n + 2) × Bool) : Measure (DecoratedTree (n + 2) × Bool)) -
      ∫ c, onePoint s h (Φ.map c)
          ∂(uniformLaw (DecoratedTree (n + 2) × Bool) : Measure (DecoratedTree (n + 2) × Bool))| ≤
        2 * ‖h‖ * transferError n := by
  have h₁ := Φ.abs_triangulationMean_sub_le (isMapInvariant_twoPoint s h) (abs_twoPoint_le s h)
  have h₂ := Φ.abs_triangulationMean_sub_le (isMapInvariant_onePoint s h) (abs_onePoint_le s h)
  have h₃ : triangulationMean n (twoPoint s h) = triangulationMean n (onePoint s h) := by
    unfold triangulationMean
    simp_rw [pointedMean_twoPoint]
  rw [h₃] at h₁
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

end BrownianMap
