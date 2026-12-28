/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Probability.Uniform
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Real

/-!
# Atoms, sets and integrals of the uniform law
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace BrownianMap

/-- The uniform law gives to every point the inverse of the number of points. -/
theorem uniformLaw_atom_eq_inv_card {α : Type*} [Finite α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (a : α) :
    (uniformLaw α : Measure α) {a} = (Nat.card α : ℝ≥0∞)⁻¹ := by
  let _ := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]
  change @Measure.uniformOfFinset α _ (@Finset.univ α (Fintype.ofFinite α)) {a} = _
  rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ a), Finset.card_univ]

/-- The mass of a set under the uniform law is its cardinality divided by the total
cardinality. -/
theorem uniformLaw_set_eq_card_div {α : Type*} [Finite α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Set α) :
    (uniformLaw α : Measure α) s = (Nat.card s : ℝ≥0∞) / Nat.card α := by
  classical
  let _ := Fintype.ofFinite α
  have hcard : Nat.card s = Fintype.card s := Nat.card_eq_fintype_card
  have hcardα : Nat.card α = Fintype.card α := Nat.card_eq_fintype_card
  rw [hcard, hcardα]
  change @Measure.uniformOfFinset α _ (@Finset.univ α (Fintype.ofFinite α)) s = _
  rw [Measure.uniformOfFinset_apply]
  have hfilt : (Finset.univ.filter (fun x : α => x ∈ s)) = s.toFinset := by
    ext x
    simp
  have hu : (Finset.univ : Finset α).card = Fintype.card α := Finset.card_univ
  rw [hu]
  congr 1
  rw [← Set.toFinset_card s, ← hfilt]

/-- The integral of a real function for the uniform law is the mean of its values. -/
theorem integral_uniformLaw_eq_inv_mul_sum {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (f : α → ℝ) :
    ∫ a, f a ∂(uniformLaw α : Measure α) = (Fintype.card α : ℝ)⁻¹ * ∑ a, f a := by
  rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [measureReal_def, uniformLaw_atom_eq_inv_card, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Nat.card_eq_fintype_card, smul_eq_mul]

/-- The integral of a real function for the uniform law, written with `Nat.card` and `finsum`. -/
theorem integral_uniformLaw_eq_inv_mul_finsum {α : Type*} [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (f : α → ℝ) :
    ∫ a, f a ∂(uniformLaw α : Measure α) = (Nat.card α : ℝ)⁻¹ * ∑ᶠ a, f a := by
  let _ := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, integral_uniformLaw_eq_inv_mul_sum]

end BrownianMap
