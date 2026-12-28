/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.CodeTight
public import BrownianMap.Triangulations.CodeCharFun
public import BrownianMap.Triangulations.LabelledLaw
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Convergence of the rescaled contour and labels
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

private lemma tendsto_integral_code_of_tendsto {P : ℕ → ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (h : Tendsto P atTop (𝓝 π)) {k : ℕ}
    (t : Fin k → I) (θ : Fin k → ℝ) (f : BoundedContinuousFunction C(I, ℝ) ℂ) :
    Tendsto (fun n : ℕ => ∫ p, f p.1 * Complex.exp (Complex.I * (∑ j, θ j * p.2 (t j) : ℝ))
        ∂(P n : Measure (C(I, ℝ) × C(I, ℝ))))
      atTop (𝓝 (∫ p, f p.1 * Complex.exp (Complex.I * (∑ j, θ j * p.2 (t j) : ℝ))
        ∂(π : Measure (C(I, ℝ) × C(I, ℝ))))) := by
  have hc : Continuous fun p : C(I, ℝ) × C(I, ℝ) =>
      f p.1 * Complex.exp (Complex.I * (∑ j, θ j * p.2 (t j) : ℝ)) := by
    have h₁ : Continuous fun p : C(I, ℝ) × C(I, ℝ) => ∑ j, θ j * p.2 (t j) :=
      continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((continuous_eval_const (t j)).comp continuous_snd)
    exact (f.continuous.comp continuous_fst).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp h₁)))
  let F : BoundedContinuousFunction (C(I, ℝ) × C(I, ℝ)) ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ hc ‖f‖ fun p => by
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact f.norm_coe_le_norm _
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 h F

/-- Every limit of the laws of the rescaled contour and labels is the labelled excursion. -/
theorem isLabelledExcursionLaw_of_tendsto {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}
    (h : Tendsto (fun k => decoratedCodeLaw (φ k)) atTop (𝓝 π)) : IsLabelledExcursionLaw π :=
  isLabelledExcursionLaw_of_integral_cexp
    (tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h continuous_fst)
      (tendsto_decoratedCodeLaw_fst.comp hφ))
    fun _ t θ f => tendsto_nhds_unique (tendsto_integral_code_of_tendsto h t θ f)
      ((tendsto_integral_decoratedCode_cexp t θ f).comp hφ)

/-- A tight sequence of laws has a convergent subsequence along every sequence of indices. -/
theorem exists_tendsto_subseq {E : Type*} [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {P : ℕ → ProbabilityMeasure E}
    (h : IsTightMeasureSet (Set.range fun n => (P n : Measure E))) (φ : ℕ → ℕ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ π, Tendsto (fun k => P (φ (ψ k))) atTop (𝓝 π) := by
  have htight : IsTightMeasureSet
      {((ν : ProbabilityMeasure E) : Measure E) | ν ∈ Set.range fun k => P (φ k)} := by
    refine h.subset ?_
    rintro μ ⟨ν, ⟨k, rfl⟩, rfl⟩
    exact ⟨φ k, rfl⟩
  obtain ⟨π, _, ψ, hψ, hlim⟩ := (isCompact_closure_of_isTightMeasureSet htight).tendsto_subseq
    (fun k => subset_closure (Set.mem_range_self k))
  exact ⟨ψ, hψ, π, hlim⟩

/-- **Convergence of the rescaled contour and labels.** -/
theorem tendsto_decoratedCodeLaw {L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}
    (hL : IsLabelledExcursionLaw L) : Tendsto decoratedCodeLaw atTop (𝓝 L) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ψ, hψ, π, hπ⟩ := exists_tendsto_subseq isTightMeasureSet_range_decoratedCodeLaw ns
  have := (isLabelledExcursionLaw_of_tendsto (hns.comp hψ.tendsto_atTop) hπ).eq hL
  exact ⟨ψ, this ▸ hπ⟩

end BrownianMap
