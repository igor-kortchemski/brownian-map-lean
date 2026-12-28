/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.OffspringLaw
import BGW.StableTrees.Scalar.Bounds
import BGW.StableTrees.Scalar.FiniteVariance
import BGW.StableTrees.Scalar.ForestBounds
import BGW.StableTrees.Scalar.WalkVector
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Windows of a bridge have a bounded density

A window of at most half of a bridge has a bounded density with respect to independent steps,
uniformly over the window and the test function.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.StableTrees BGW.Looptrees
open scoped ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

private lemma exists_walkProb_ratio_le {μ : PMF ℕ} (h : IsRegularOffspring μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N m : ℕ, 1 ≤ m → m ≤ N → N ≤ 2 * m → ∀ z : ℤ,
      walkProb μ (m : ℤ) z ≤ C * walkProb μ (N : ℤ) (-1) := by
  have hne1 : μ 1 ≠ 1 := h.apply_one_ne_one
  let I : ℝ := ∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw μ
  let K : ℝ := Real.sqrt I / Real.sqrt 2
  let a : ℕ → ℝ := fun n => K * Real.sqrt n
  have hdom : StableDomain μ 2 a := by
    have hd := Scalar.stableDomain_of_finiteVariance h.critical hne1 (h.memLp 2)
    simpa [a, K, I] using hd
  have hK : 0 < K := by
    have h1 := hdom.pos 1 le_rfl
    simpa [a] using h1
  obtain ⟨C₀, hC₀⟩ := Scalar.exists_walkProb_le hdom
  let C₁ : ℝ := max C₀ 0
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  have hC₀le : ∀ m : ℕ, 1 ≤ m → ∀ z : ℤ, walkProb μ (m : ℤ) z ≤ C₁ / a m := by
    intro m hm z
    have h1 := hC₀ m hm z
    have ham : 0 < a m := hdom.pos m hm
    exact h1.trans (div_le_div_of_nonneg_right (le_max_left C₀ 0) ham.le)
  obtain ⟨c, hc, hlow⟩ := h.exists_le_walkProb
  let C : ℝ := C₁ * Real.sqrt 2 / (K * c)
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, fun N m hm hmN hN2m z => ?_⟩
  have hN : 1 ≤ N := le_trans hm hmN
  have hsn : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hsqrt : Real.sqrt N ≤ Real.sqrt 2 * Real.sqrt m := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hN2m)
  have h1 : walkProb μ (m : ℤ) z ≤ C₁ / (K * Real.sqrt m) := by
    simpa [a] using hC₀le m hm z
  have hle : 1 / Real.sqrt m ≤ Real.sqrt 2 / Real.sqrt N := by
    rw [div_le_div_iff₀ hsn hsN]
    simpa using hsqrt
  have h2 : C₁ / (K * Real.sqrt m) ≤ C * (c / Real.sqrt N) := by
    calc C₁ / (K * Real.sqrt m) = (C₁ / K) * (1 / Real.sqrt m) := by field_simp
      _ ≤ (C₁ / K) * (Real.sqrt 2 / Real.sqrt N) := by
            exact mul_le_mul_of_nonneg_left hle (div_nonneg hC₁ hK.le)
      _ = C * (c / Real.sqrt N) := by
            simp only [C]
            field_simp [hK.ne', hc.ne', hsN.ne']
  have h3 : c / Real.sqrt N ≤ walkProb μ (N : ℤ) (-1) := hlow N hN
  have h4 : C * (c / Real.sqrt N) ≤ C * walkProb μ (N : ℤ) (-1) :=
    mul_le_mul_of_nonneg_left h3 hC
  exact h1.trans (h2.trans h4)

private lemma cyclicWindow_ofFn_eq {N r a : ℕ} (hN : 0 < N) (hr : r ≤ N) (x : Fin N → ℕ) :
    cyclicWindow (List.ofFn x) a r =
      List.ofFn (fun i : Fin r =>
        x (finCycle (⟨a % N, Nat.mod_lt a hN⟩ : Fin N) (Fin.castLE hr i))) := by
  apply List.ext_getElem
  · simp [cyclicWindow]
  · intro i hi hj
    have hir : i < r := by simpa [cyclicWindow] using hi
    have hlen : (List.ofFn x).length = N := List.length_ofFn
    have hmod : (a + i) % N < (List.ofFn x).length := by
      rw [hlen]; exact Nat.mod_lt _ hN
    simp only [cyclicWindow, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [hlen, List.getD_eq_getElem (List.ofFn x) 0 hmod, List.getElem_ofFn]
    congr 1
    apply Fin.ext
    simp only [finCycle_apply, Fin.val_add, Fin.val_castLE]
    rw [add_comm i (a % N)]
    exact (Nat.mod_add_mod a N i).symm

private lemma lintegral_bridgeSet_reindex {μ : PMF ℕ} {N : ℕ} (e : Equiv.Perm (Fin N))
    (F : (Fin N → ℕ) → ℝ≥0∞) :
    ∫⁻ x in bridgeSet N, F (fun i => x (e i)) ∂(Measure.pi fun _ : Fin N => μ.toMeasure) =
      ∫⁻ x in bridgeSet N, F x ∂(Measure.pi fun _ : Fin N => μ.toMeasure) := by
  let ν := Measure.pi (fun _ : Fin N => μ.toMeasure)
  let τ := MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℕ) e.symm
  have hτ (ω : Fin N → ℕ) : τ ω = fun i => ω (e i) := by
    funext i
    change Equiv.piCongrLeft (fun _ : Fin N => ℕ) e.symm ω i = ω (e i)
    rw [Equiv.piCongrLeft_apply]
    simp
  have hmap : ν.map τ = ν := Measure.pi_map_piCongrLeft e.symm (fun _ => μ.toMeasure)
  have hind : (fun x => (bridgeSet N).indicator (fun y => F (fun i => y (e i))) x) =
      fun x => ((bridgeSet N).indicator F) (τ x) := by
    funext x
    rw [hτ]
    have hmem : (fun i => x (e i)) ∈ bridgeSet N ↔ x ∈ bridgeSet N := by
      simp only [bridgeSet, Set.mem_ofPred_eq]
      rw [Equiv.sum_comp e]
    by_cases hx : x ∈ bridgeSet N
    · have hx' : (fun i => x (e i)) ∈ bridgeSet N := hmem.mpr hx
      simp [Set.indicator, hx, hx']
    · have hx' : (fun i => x (e i)) ∉ bridgeSet N := fun h => hx (hmem.mp h)
      simp [Set.indicator, hx, hx']
  have hF_meas : Measurable ((bridgeSet N).indicator F) := measurable_of_countable _
  have h1 : ∫⁻ x, ((bridgeSet N).indicator F) (τ x) ∂ν =
      ∫⁻ x, ((bridgeSet N).indicator F) x ∂ν := by
    rw [← lintegral_map hF_meas τ.measurable, hmap]
  have hbridge_meas : MeasurableSet (bridgeSet N) := (Set.to_countable _).measurableSet
  calc ∫⁻ x in bridgeSet N, F (fun i => x (e i)) ∂ν
      = ∫⁻ x, (bridgeSet N).indicator (fun y => F (fun i => y (e i))) x ∂ν := by
          rw [lintegral_indicator hbridge_meas]
    _ = ∫⁻ x, (bridgeSet N).indicator F (τ x) ∂ν := by rw [hind]
    _ = ∫⁻ x, (bridgeSet N).indicator F x ∂ν := h1
    _ = ∫⁻ x in bridgeSet N, F x ∂ν := by rw [lintegral_indicator hbridge_meas]

private lemma pi_map_split (μ : PMF ℕ) (r m : ℕ) :
    (Measure.pi fun _ : Fin (r + m) => μ.toMeasure).map
        (fun x => ((fun i : Fin r => x (Fin.castAdd m i)),
                   (fun j : Fin m => x (Fin.natAdd r j)))) =
      (Measure.pi fun _ : Fin r => μ.toMeasure).prod
        (Measure.pi fun _ : Fin m => μ.toMeasure) := by
  refine Measure.ext_of_singleton fun p => ?_
  obtain ⟨a, b⟩ := p
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hpre : (fun x : Fin (r + m) → ℕ =>
      ((fun i : Fin r => x (Fin.castAdd m i)), (fun j : Fin m => x (Fin.natAdd r j)))) ⁻¹'
        {(a, b)} = {Fin.append a b} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact Fin.append_castAdd_natAdd.symm
    · rintro rfl
      exact ⟨funext fun i => Fin.append_left a b i, funext fun j => Fin.append_right a b j⟩
  rw [hpre, ← Set.singleton_prod_singleton, Measure.prod_prod,
    Measure.pi_singleton, Measure.pi_singleton, Measure.pi_singleton, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

private lemma sum_fin_append (r m : ℕ) (η : Fin r → ℕ) (ξ : Fin m → ℕ) :
    (∑ i : Fin (r + m), Fin.append η ξ i) = (∑ i : Fin r, η i) + (∑ i : Fin m, ξ i) := by
  rw [← List.sum_ofFn, ← List.sum_ofFn, ← List.sum_ofFn]
  have h : List.ofFn (Fin.append η ξ) = List.ofFn η ++ List.ofFn ξ := by
    rw [List.ofFn_add]
    congr 1
    · congr 1
      funext i
      have hi : Fin.castLE (Nat.le_add_right r m) i = Fin.castAdd m i := rfl
      rw [hi, Fin.append_left]
    · congr 1
      funext j
      rw [Fin.append_right]
  rw [h, List.sum_append]

private lemma lintegral_bridgeSet_split {μ : PMF ℕ} (r m : ℕ) (G : List ℕ → ℝ≥0∞) :
    ∫⁻ x in bridgeSet (r + m),
        G (List.ofFn (fun i : Fin r => x (Fin.castLE (Nat.le_add_right r m) i)))
        ∂(Measure.pi fun _ : Fin (r + m) => μ.toMeasure) =
      ∫⁻ η : Fin r → ℕ,
        G (List.ofFn η) *
          (Measure.pi fun _ : Fin m => μ.toMeasure)
            {ξ : Fin m → ℕ | (∑ i : Fin r, η i) + (∑ j : Fin m, ξ j) + 1 = r + m}
        ∂(Measure.pi fun _ : Fin r => μ.toMeasure) := by
  classical
  let P := Measure.pi (fun _ : Fin (r + m) => μ.toMeasure)
  let Pr := Measure.pi (fun _ : Fin r => μ.toMeasure)
  let Pm := Measure.pi (fun _ : Fin m => μ.toMeasure)
  let split : (Fin (r + m) → ℕ) → (Fin r → ℕ) × (Fin m → ℕ) :=
    fun x => ((fun i : Fin r => x (Fin.castAdd m i)), (fun j : Fin m => x (Fin.natAdd r j)))
  have hmap : P.map split = Pr.prod Pm := pi_map_split μ r m
  let H : (Fin r → ℕ) → ℝ≥0∞ := fun η => G (List.ofFn η)
  let f : (Fin r → ℕ) × (Fin m → ℕ) → ℝ≥0∞ := fun p =>
    if Fin.append p.1 p.2 ∈ bridgeSet (r + m) then H p.1 else 0
  have hf_meas : Measurable f := measurable_of_countable f
  have h1 : ∫⁻ p, f p ∂(Pr.prod Pm) = ∫⁻ x, f (split x) ∂P := by
    rw [← hmap]
    exact lintegral_map hf_meas (measurable_of_countable split)
  have hf_split : ∀ x : Fin (r + m) → ℕ, f (split x) = (bridgeSet (r + m)).indicator
      (fun y => G (List.ofFn (fun i : Fin r => y (Fin.castLE (Nat.le_add_right r m) i)))) x := by
    intro x
    simp only [f, split, H]
    have happ : Fin.append (fun i : Fin r => x (Fin.castAdd m i))
        (fun j : Fin m => x (Fin.natAdd r j)) = x := Fin.append_castAdd_natAdd
    rw [happ]
    by_cases hx : x ∈ bridgeSet (r + m)
    · have hpre : (fun i : Fin r => x (Fin.castAdd m i)) =
          (fun i : Fin r => x (Fin.castLE (Nat.le_add_right r m) i)) := rfl
      simp [Set.indicator, hx, hpre]
    · simp [Set.indicator, hx]
  have h2 : ∫⁻ x, f (split x) ∂P =
      ∫⁻ x in bridgeSet (r + m),
        G (List.ofFn (fun i : Fin r => x (Fin.castLE (Nat.le_add_right r m) i))) ∂P := by
    simp_rw [hf_split]
    rw [lintegral_indicator (Set.to_countable _).measurableSet]
  have h3 : ∫⁻ p, f p ∂(Pr.prod Pm) =
      ∫⁻ η : Fin r → ℕ, ∫⁻ ξ : Fin m → ℕ, f (η, ξ) ∂Pm ∂Pr := by
    rw [lintegral_prod]
    exact hf_meas.aemeasurable
  have hinner : ∀ η : Fin r → ℕ,
      (∫⁻ ξ : Fin m → ℕ, f (η, ξ) ∂Pm) =
        H η * Pm {ξ : Fin m → ℕ | (∑ i : Fin r, η i) + (∑ j : Fin m, ξ j) + 1 = r + m} := by
    intro η
    let S : Set (Fin m → ℕ) := {ξ | (∑ i : Fin r, η i) + (∑ j : Fin m, ξ j) + 1 = r + m}
    have hf_eq : (fun ξ : Fin m → ℕ => f (η, ξ)) =
        fun ξ => H η * S.indicator (1 : (Fin m → ℕ) → ℝ≥0∞) ξ := by
      funext ξ
      have hmem : Fin.append η ξ ∈ bridgeSet (r + m) ↔
          (∑ i : Fin r, η i) + (∑ j : Fin m, ξ j) + 1 = r + m := by
        simp only [bridgeSet, Set.mem_ofPred_eq, sum_fin_append]
      by_cases h : (∑ i : Fin r, η i) + (∑ j : Fin m, ξ j) + 1 = r + m
      · have hmem' : Fin.append η ξ ∈ bridgeSet (r + m) := hmem.mpr h
        have hξ : ξ ∈ S := h
        simp only [f, Set.indicator, hmem', hξ, ite_true]
        simp
      · have hmem' : Fin.append η ξ ∉ bridgeSet (r + m) := fun hh => h (hmem.mp hh)
        have hξ : ξ ∉ S := h
        simp only [f, Set.indicator, hmem', hξ, ite_false, mul_zero]
    rw [hf_eq]
    calc ∫⁻ ξ : Fin m → ℕ, H η * S.indicator (1 : (Fin m → ℕ) → ℝ≥0∞) ξ ∂Pm
        = H η * ∫⁻ ξ : Fin m → ℕ, S.indicator (1 : (Fin m → ℕ) → ℝ≥0∞) ξ ∂Pm :=
          lintegral_const_mul (H η) (Measurable.indicator measurable_const
            (Set.to_countable S).measurableSet)
      _ = H η * Pm {ξ : Fin m → ℕ | (∑ i : Fin r, η i) + (∑ j : Fin m, ξ j) + 1 = r + m} := by
          congr 1
          exact lintegral_indicator_one (μ := Pm) (Set.to_countable S).measurableSet
  rw [← h2, ← h1, h3]
  simp_rw [hinner]
  rfl

private lemma measure_split_set_le {μ : PMF ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hratio : ∀ N m : ℕ, 1 ≤ m → m ≤ N → N ≤ 2 * m → ∀ z : ℤ,
      walkProb μ (m : ℤ) z ≤ C * walkProb μ (N : ℤ) (-1))
    {r m : ℕ} (hm : 1 ≤ m) (hrm : r ≤ m) (η : Fin r → ℕ) :
    (Measure.pi fun _ : Fin m => μ.toMeasure)
        {ξ : Fin m → ℕ | (∑ i : Fin r, η i) + (∑ j : Fin m, ξ j) + 1 = r + m} ≤
      ENNReal.ofReal (C * walkProb μ ((r + m : ℕ) : ℤ) (-1)) := by
  classical
  let Pm := Measure.pi (fun _ : Fin m => μ.toMeasure)
  let S : Set (Fin m → ℕ) := {ξ | (∑ i : Fin r, η i) + (∑ j : Fin m, ξ j) + 1 = r + m}
  let z : ℤ := -1 - ∑ i : Fin r, ((η i : ℤ) - 1)
  have hSe : S = {ξ : Fin m → ℕ | ∑ j : Fin m, ((ξ j : ℤ) - 1) = z} := by
    ext ξ
    simp only [S, Set.mem_ofPred_eq, z]
    have hη : (∑ i : Fin r, ((η i : ℤ) - 1)) = (∑ i : Fin r, η i : ℤ) - r := by
      rw [Finset.sum_sub_distrib]
      simp
    have hξ : (∑ j : Fin m, ((ξ j : ℤ) - 1)) = (∑ j : Fin m, ξ j : ℤ) - m := by
      rw [Finset.sum_sub_distrib]
      simp
    rw [hη, hξ]
    constructor
    · intro h
      have hz :
          (((∑ i : Fin r, η i) + (∑ j : Fin m, ξ j) + 1 : ℕ) : ℤ) = ((r + m : ℕ) : ℤ) := by
        rw [h]
      push_cast at hz
      linarith
    · intro h
      have h' : ((∑ i : Fin r, η i : ℤ) + (∑ j : Fin m, ξ j : ℤ) + 1) = (r : ℤ) + m := by
        linarith
      have h'' : ((∑ i : Fin r, η i) + (∑ j : Fin m, ξ j) + 1 : ℕ) = r + m := by
        exact_mod_cast h'
      exact h''
  have hmeasure : Pm S = walkLaw μ m {z} := by
    rw [hSe, Scalar.walkLaw_eq_map_offspring_sum,
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    rfl
  have hofReal : walkLaw μ m {z} = ENNReal.ofReal (walkProb μ (m : ℤ) z) := by
    have hfin : walkLaw μ m {z} ≠ ∞ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin]
    congr 1
  have hle : walkProb μ (m : ℤ) z ≤ C * walkProb μ ((r + m : ℕ) : ℤ) (-1) :=
    hratio (r + m) m hm (by omega) (by omega) z
  rw [hmeasure, hofReal, ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hC (Scalar.walkProb_nonneg μ _ _))]
  exact hle

/-- A window of at most half the bridge has a bounded density with respect to independent
steps. -/
theorem IsRegularOffspring.exists_lintegral_window_le {μ : PMF ℕ} (h : IsRegularOffspring μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N r a : ℕ, 2 * r ≤ N → ∀ G : List ℕ → ℝ≥0∞,
      ∫⁻ x in bridgeSet N, G (cyclicWindow (List.ofFn x) a r)
          ∂(Measure.pi fun _ : Fin N => μ.toMeasure) ≤
        ENNReal.ofReal (C * walkProb μ N (-1)) *
          ∫⁻ y, G (List.ofFn y) ∂(Measure.pi fun _ : Fin r => μ.toMeasure) := by
  obtain ⟨C, hC, hratio⟩ := exists_walkProb_ratio_le h
  refine ⟨C, hC, fun N r a h2r G => ?_⟩
  by_cases hN0 : N = 0
  · subst hN0
    have hr0 : r = 0 := by omega
    subst hr0
    have hempty : bridgeSet 0 = ∅ := by
      ext x
      simp [bridgeSet]
    have hw0 : walkProb μ ((0 : ℕ) : ℤ) (-1) = 0 := by
      simp [walkProb, walkLaw]
    rw [hempty, Measure.restrict_empty, lintegral_zero_measure, hw0, mul_zero,
      ENNReal.ofReal_zero, zero_mul]
  · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
    have hrN : r ≤ N := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hrN
    have hrm : r ≤ m := by omega
    have hm : 1 ≤ m := by omega
    have hNpos : 0 < r + m := by omega
    let e : Equiv.Perm (Fin (r + m)) :=
      finCycle (⟨a % (r + m), Nat.mod_lt a hNpos⟩ : Fin (r + m))
    let F : (Fin (r + m) → ℕ) → ℝ≥0∞ := fun y =>
      G (List.ofFn (fun i : Fin r => y (Fin.castLE (Nat.le_add_right r m) i)))
    have hrot := lintegral_bridgeSet_reindex (μ := μ) e F
    have hcyc : ∀ x : Fin (r + m) → ℕ,
        G (cyclicWindow (List.ofFn x) a r) = F (fun i => x (e i)) := by
      intro x
      congr 1
      exact cyclicWindow_ofFn_eq hNpos (Nat.le_add_right r m) x
    simp_rw [hcyc]
    rw [hrot]
    rw [lintegral_bridgeSet_split (μ := μ) r m G]
    let Pr := Measure.pi (fun _ : Fin r => μ.toMeasure)
    let K : ℝ≥0∞ := ENNReal.ofReal (C * walkProb μ ((r + m : ℕ) : ℤ) (-1))
    calc ∫⁻ η : Fin r → ℕ,
          G (List.ofFn η) *
            (Measure.pi fun _ : Fin m => μ.toMeasure)
              {ξ : Fin m → ℕ | (∑ i : Fin r, η i) + (∑ j : Fin m, ξ j) + 1 = r + m}
          ∂Pr
        ≤ ∫⁻ η : Fin r → ℕ, G (List.ofFn η) * K ∂Pr := by
          refine lintegral_mono fun η => ?_
          gcongr
          exact measure_split_set_le hC hratio hm hrm η
      _ = (∫⁻ η : Fin r → ℕ, G (List.ofFn η) ∂Pr) * K := by
          exact lintegral_mul_const K (measurable_of_countable _)
      _ = K * ∫⁻ y, G (List.ofFn y) ∂(Measure.pi fun _ : Fin r => μ.toMeasure) := by
          rw [mul_comm]

end BrownianMap
