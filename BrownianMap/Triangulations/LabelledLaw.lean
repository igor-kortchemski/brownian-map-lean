/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Snake.LabelledExcursion
public import BrownianMap.Snake.ExcursionRegularity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import all BrownianMap.Snake.CodeLimit

/-!
# Characteristic functions determine the law of the labelled excursion
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

namespace BrownianMap

/-- A law with the marginal and the characteristic functions of the limit is the law of the
labelled excursion. -/
theorem isLabelledExcursionLaw_of_integral_cexp {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}
    (hfst : π.map Prod.fst = StandardBrownianExcursion.law)
    (h : ∀ (k : ℕ) (t : Fin k → I) (θ : Fin k → ℝ) (f : BoundedContinuousFunction C(I, ℝ) ℂ),
      ∫ p, f p.1 * Complex.exp (Complex.I * (∑ j, θ j * p.2 (t j) : ℝ))
          ∂(π : Measure (C(I, ℝ) × C(I, ℝ))) =
        ∫ e, f e * (Real.exp (-(∑ i, ∑ j, θ i * θ j * intervalMin e (t i) (t j)) / 2) : ℂ)
          ∂(StandardBrownianExcursion.law : Measure C(I, ℝ))) :
    IsLabelledExcursionLaw π := by
  let μ : Measure (C(I, ℝ) × C(I, ℝ)) := π
  have hfst' : μ.fst = (StandardBrownianExcursion.law : Measure C(I, ℝ)) := by
    rw [Measure.fst, ← ProbabilityMeasure.toMeasure_map, hfst]
  have hae := ae_isGaussianProcess_condKernel
    (μ := μ)
    (c := fun e s t => Coding.intervalMin e s t)
    (fun s t => (continuous_intervalMin_eval s t).measurable)
    (fun e => Coding.continuous_intervalMin e)
    (fun e s t => Coding.intervalMin_comm e s t)
    (by
      intro k t θ
      rw [hfst']
      exact ae_intervalMin_form_nonneg t θ)
    (by
      intro k t θ f
      rw [hfst']
      exact h k t θ f)
  rw [hfst'] at hae
  refine ⟨μ.condKernel, inferInstance, ?_, ?_⟩
  · rw [← hfst']
    exact (μ.disintegrate μ.condKernel).symm
  · filter_upwards [hae] with e he
    exact ⟨he.1, he.2.1, he.2.2⟩

end BrownianMap
