/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.ContourDefs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The maximum of a centred random walk
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.StableTrees
open scoped ENNReal NNReal

namespace BrownianMap

private lemma exp_le_one_add_add_sq_exp_abs (u : ℝ) :
    Real.exp u ≤ 1 + u + u ^ 2 * Real.exp |u| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (u : ℂ) 2
  have hsum : (∑ m ∈ Finset.range 2, (u : ℂ) ^ m / (m.factorial : ℂ)) = (1 + u : ℂ) := by
    simp [Finset.sum_range_succ]
  rw [hsum] at h
  have hnorm : Complex.exp (u : ℂ) - (1 + u : ℂ) = ((Real.exp u - (1 + u) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_exp]
  have hnormu : ‖(u : ℂ)‖ = |u| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hnorm1 : ‖((Real.exp u - (1 + u) : ℝ) : ℂ)‖ = |Real.exp u - (1 + u)| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, hnorm1, hnormu, sq_abs] at h
  have h1 : Real.exp u - (1 + u) ≤ |Real.exp u - (1 + u)| := le_abs_self _
  linarith

private lemma tsum_mul_toReal_eq_one {μ : PMF ℕ} (hc : IsCritical μ) :
    ∑' k : ℕ, (k : ℝ) * (μ k).toReal = 1 := by
  have hne : ∀ k : ℕ, (k : ℝ≥0∞) * μ k ≠ ∞ := fun k =>
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (PMF.apply_ne_top μ k)
  have h := ENNReal.tsum_toReal_eq (f := fun k : ℕ => (k : ℝ≥0∞) * μ k) hne
  rw [hc] at h
  simp only [ENNReal.toReal_one] at h
  rw [h]
  apply tsum_congr
  intro k
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]

private lemma integrable_pmf_iff_summable {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] (μ : PMF α) (f : α → ℝ) :
    Integrable f μ.toMeasure ↔ Summable (fun k : α => (μ k).toReal * ‖f k‖) := by
  have hμ : μ.toMeasure = Measure.sum (fun a : α => μ a • Measure.dirac a) := by
    conv_lhs => rw [← Measure.sum_smul_dirac μ.toMeasure]
    refine congrArg Measure.sum (funext fun a => ?_)
    rw [PMF.toMeasure_apply_singleton μ a (measurableSet_singleton a)]
  rw [hμ]
  exact integrable_sum_dirac_iff (fun a => PMF.apply_ne_top μ a)

private lemma sq_succ_cast_le_exp_mul (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ((k : ℝ) + 1) ^ 2 ≤ (4 / δ ^ 2 + 2) * Real.exp (δ * k) := by
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hδ0 : 0 ≤ δ := hδ.le
  have hexp := Real.quadratic_le_exp_of_nonneg (mul_nonneg hδ0 hk0)
  have hsq : (δ * (k : ℝ)) ^ 2 ≤ 2 * Real.exp (δ * k) := by nlinarith
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hk_sq : (k : ℝ) ^ 2 ≤ (2 / δ ^ 2) * Real.exp (δ * k) := by
    calc
      (k : ℝ) ^ 2 = (δ * (k : ℝ)) ^ 2 / δ ^ 2 := by field_simp
      _ ≤ (2 * Real.exp (δ * k)) / δ ^ 2 := by gcongr
      _ = (2 / δ ^ 2) * Real.exp (δ * k) := by ring
  have h1 : 1 ≤ Real.exp (δ * k) := Real.one_le_exp (mul_nonneg hδ0 hk0)
  have hlin : 2 * (k : ℝ) ≤ (k : ℝ) ^ 2 + 1 := by
    nlinarith [sq_nonneg ((k : ℝ) - 1)]
  calc
    ((k : ℝ) + 1) ^ 2 = (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1 := by ring
    _ ≤ 2 * (k : ℝ) ^ 2 + 2 := by nlinarith
    _ ≤ 2 * ((2 / δ ^ 2) * Real.exp (δ * k)) + 2 * Real.exp (δ * k) := by
      have hk_sq' := hk_sq
      nlinarith
    _ = (4 / δ ^ 2 + 2) * Real.exp (δ * k) := by ring

private def walkStep {r : ℕ} (y : Fin r → ℕ) (i : ℕ) : ℤ :=
  if h : i < r then (y ⟨i, h⟩ : ℤ) - 1 else -1

private lemma cyclicWalk_list_ofFn_eq_sum {r : ℕ} (y : Fin r → ℕ) {k : ℕ} (hk : k ≤ r) :
    cyclicWalk (List.ofFn y) k = ∑ i ∈ Finset.range k, walkStep y i := by
  rw [cyclicWalk_eq_sum_getD _ (by simpa using hk)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hir : i < r := lt_of_lt_of_le (Finset.mem_range.1 hi) hk
  rw [List.getD_eq_getElem _ _ (by simpa using hir), List.getElem_ofFn]
  simp [walkStep, hir]

private lemma cyclicWalk_piFinSuccAbove_symm_succ {n : ℕ} (a : ℕ) (z : Fin n → ℕ)
    {j : ℕ} (hj : j ≤ n) :
    cyclicWalk (List.ofFn
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℕ) 0).symm (a, z))) (j + 1) =
      ((a : ℤ) - 1) + cyclicWalk (List.ofFn z) j := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℕ) 0
  have hcons0 : e.symm (a, z) 0 = a := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hconssucc : ∀ i : Fin n, e.symm (a, z) i.succ = z i := by
    intro i
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [cyclicWalk_list_ofFn_eq_sum _ (Nat.succ_le_succ hj), Finset.sum_range_succ']
  have h0 : walkStep (e.symm (a, z)) 0 = (a : ℤ) - 1 := by
    simp [walkStep, hcons0]
  have htail : ∑ i ∈ Finset.range j, walkStep (e.symm (a, z)) (i + 1) =
      ∑ i ∈ Finset.range j, walkStep z i := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi_lt_n : i < n := lt_of_lt_of_le (Finset.mem_range.1 hi) hj
    have hlt : i + 1 < n + 1 := Nat.succ_lt_succ hi_lt_n
    have hsucc : e.symm (a, z) ⟨i + 1, hlt⟩ = z ⟨i, hi_lt_n⟩ := by
      simpa [Nat.succ_eq_add_one] using hconssucc ⟨i, hi_lt_n⟩
    simp [walkStep, hi_lt_n, hsucc, hlt]
  rw [h0, htail, ← cyclicWalk_list_ofFn_eq_sum z hj]
  ring

private abbrev maxEvent (r : ℕ) (x : ℝ) : Set (Fin r → ℕ) :=
  {y | ∃ k ≤ r, x ≤ (cyclicWalk (List.ofFn y) k : ℝ)}

private lemma mem_maxEvent_succ_iff {n : ℕ} {x : ℝ} (hx : 0 < x) (a : ℕ) (z : Fin n → ℕ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℕ) 0).symm (a, z) ∈
        maxEvent (n + 1) x ↔
      z ∈ maxEvent n (x - ((a : ℝ) - 1)) := by
  constructor
  · rintro ⟨k, hk, hxk⟩
    cases k with
    | zero =>
      simp [cyclicWalk] at hxk
      linarith
    | succ j =>
      have hjn : j ≤ n := Nat.le_of_succ_le_succ hk
      refine ⟨j, hjn, ?_⟩
      have hwalk := cyclicWalk_piFinSuccAbove_symm_succ a z hjn
      rw [hwalk] at hxk
      push_cast at hxk
      linarith
  · rintro ⟨j, hjn, hxj⟩
    refine ⟨j + 1, Nat.succ_le_succ hjn, ?_⟩
    have hwalk := cyclicWalk_piFinSuccAbove_symm_succ a z hjn
    rw [hwalk]
    push_cast
    linarith

private lemma measure_maxEvent_le {μ : PMF ℕ} {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K)
    (hsum : Summable (fun k : ℕ => (μ k).toReal * Real.exp (s * ((k : ℝ) - 1))))
    (hmgf : ∑' k : ℕ, (μ k).toReal * Real.exp (s * ((k : ℝ) - 1)) ≤
      Real.exp (K * s ^ 2)) :
    ∀ (r : ℕ) (x : ℝ),
      (Measure.pi fun _ : Fin r => μ.toMeasure) (maxEvent r x) ≤
        ENNReal.ofReal (Real.exp (-s * x + K * s ^ 2 * r)) := by
  intro r
  induction r with
  | zero =>
    intro x
    by_cases hx : 0 < x
    · have hempty : maxEvent 0 x = ∅ := by
        ext y
        simp only [maxEvent, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
          not_and]
        intro k hk hxk
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst hk0
        simp [cyclicWalk] at hxk
        linarith
      rw [hempty, measure_empty]
      exact bot_le
    · have hxle : x ≤ 0 := le_of_not_gt hx
      calc
        (Measure.pi fun _ : Fin 0 => μ.toMeasure) (maxEvent 0 x) ≤ 1 := by
          have hmono : (Measure.pi fun _ : Fin 0 => μ.toMeasure) (maxEvent 0 x) ≤
              (Measure.pi fun _ : Fin 0 => μ.toMeasure) Set.univ :=
            measure_mono (Set.subset_univ (maxEvent 0 x))
          simpa using hmono
        _ ≤ ENNReal.ofReal (Real.exp (-s * x + K * s ^ 2 * (0 : ℕ))) := by
          rw [ENNReal.one_le_ofReal]
          have harg : 0 ≤ -s * x + K * s ^ 2 * (0 : ℕ) := by
            simp only [Nat.cast_zero, mul_zero, add_zero]
            nlinarith
          exact Real.one_le_exp harg
  | succ n ih =>
    intro x
    by_cases hx : 0 < x
    · let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℕ) 0
      have hpre : e.symm ⁻¹' maxEvent (n + 1) x =
          {p : ℕ × (Fin n → ℕ) | p.2 ∈ maxEvent n (x - ((p.1 : ℝ) - 1))} := by
        ext ⟨a, z⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        exact mem_maxEvent_succ_iff hx a z
      have hmp : MeasurePreserving e.symm
          ((μ.toMeasure).prod (Measure.pi fun _ : Fin n => μ.toMeasure))
          (Measure.pi fun _ : Fin (n + 1) => μ.toMeasure) :=
        MeasurePreserving.symm e
          (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ.toMeasure) 0)
      have hmeas : MeasurableSet
          {p : ℕ × (Fin n → ℕ) | p.2 ∈ maxEvent n (x - ((p.1 : ℝ) - 1))} :=
        (Set.to_countable _).measurableSet
      rw [← hmp.measure_preimage_equiv, hpre, Measure.prod_apply hmeas]
      have hfib : ∀ a : ℕ,
          (Measure.pi fun _ : Fin n => μ.toMeasure)
              (Prod.mk a ⁻¹'
                {p : ℕ × (Fin n → ℕ) | p.2 ∈ maxEvent n (x - ((p.1 : ℝ) - 1))}) =
            (Measure.pi fun _ : Fin n => μ.toMeasure) (maxEvent n (x - ((a : ℝ) - 1))) := by
        intro a
        rfl
      simp_rw [hfib]
      have hmain :
          (∫⁻ a : ℕ, (Measure.pi fun _ : Fin n => μ.toMeasure)
              (maxEvent n (x - ((a : ℝ) - 1))) ∂μ.toMeasure) ≤
            ENNReal.ofReal (Real.exp (-s * x + K * s ^ 2 * n)) *
              ENNReal.ofReal (Real.exp (K * s ^ 2)) := by
        calc
          (∫⁻ a : ℕ, (Measure.pi fun _ : Fin n => μ.toMeasure)
                (maxEvent n (x - ((a : ℝ) - 1))) ∂μ.toMeasure)
            ≤ ∫⁻ a : ℕ, ENNReal.ofReal
                (Real.exp (-s * (x - ((a : ℝ) - 1)) + K * s ^ 2 * n)) ∂μ.toMeasure := by
              apply lintegral_mono
              intro a
              exact ih (x - ((a : ℝ) - 1))
          _ = ∫⁻ a : ℕ,
              ENNReal.ofReal (Real.exp (-s * x + K * s ^ 2 * n)) *
                ENNReal.ofReal (Real.exp (s * ((a : ℝ) - 1))) ∂μ.toMeasure := by
              apply lintegral_congr
              intro a
              rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
              congr 1
              rw [← Real.exp_add, Real.exp_eq_exp]
              ring
          _ = ENNReal.ofReal (Real.exp (-s * x + K * s ^ 2 * n)) *
              ∫⁻ a : ℕ, ENNReal.ofReal (Real.exp (s * ((a : ℝ) - 1))) ∂μ.toMeasure := by
              rw [lintegral_const_mul _ (measurable_of_countable _)]
          _ = ENNReal.ofReal (Real.exp (-s * x + K * s ^ 2 * n)) *
              ∑' a : ℕ, ENNReal.ofReal (Real.exp (s * ((a : ℝ) - 1))) *
                μ.toMeasure {a} := by
              rw [lintegral_countable']
          _ = ENNReal.ofReal (Real.exp (-s * x + K * s ^ 2 * n)) *
              ∑' a : ℕ, ENNReal.ofReal
                (Real.exp (s * ((a : ℝ) - 1)) * (μ a).toReal) := by
              congr 1
              apply tsum_congr
              intro a
              rw [PMF.toMeasure_apply_singleton μ a (measurableSet_singleton a)]
              have hμa1 : ENNReal.ofReal (Real.exp (s * ((a : ℝ) - 1))) * μ a =
                  ENNReal.ofReal (Real.exp (s * ((a : ℝ) - 1))) *
                    ENNReal.ofReal (μ a).toReal :=
                congrArg
                  (fun u => ENNReal.ofReal (Real.exp (s * ((a : ℝ) - 1))) * u)
                  (ENNReal.ofReal_toReal (PMF.apply_ne_top μ a)).symm
              rw [hμa1, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
          _ = ENNReal.ofReal (Real.exp (-s * x + K * s ^ 2 * n)) *
              ENNReal.ofReal
                (∑' a : ℕ, Real.exp (s * ((a : ℝ) - 1)) * (μ a).toReal) := by
              rw [← ENNReal.ofReal_tsum_of_nonneg
                (f := fun a : ℕ => Real.exp (s * ((a : ℝ) - 1)) * (μ a).toReal)
                (fun a => mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg)
                (by simpa [mul_comm] using hsum)]
          _ ≤ ENNReal.ofReal (Real.exp (-s * x + K * s ^ 2 * n)) *
                ENNReal.ofReal (Real.exp (K * s ^ 2)) := by
                refine mul_le_mul_of_nonneg_left ?_ bot_le
                apply ENNReal.ofReal_le_ofReal
                simpa [mul_comm] using hmgf
      have hlast : ENNReal.ofReal (Real.exp (-s * x + K * s ^ 2 * n)) *
            ENNReal.ofReal (Real.exp (K * s ^ 2)) =
          ENNReal.ofReal (Real.exp (-s * x + K * s ^ 2 * ((n + 1 : ℕ) : ℝ))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 1
        rw [Real.exp_eq_exp]
        push_cast
        ring
      exact hmain.trans (le_of_eq hlast)
    · have hxle : x ≤ 0 := le_of_not_gt hx
      have huniv : maxEvent (n + 1) x = Set.univ := by
        ext y
        simp only [maxEvent, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        refine ⟨0, Nat.zero_le _, ?_⟩
        simp [cyclicWalk]
        linarith
      rw [huniv, measure_univ, ENNReal.one_le_ofReal]
      have h1 : 0 ≤ -s * x := by nlinarith
      have h2 : 0 ≤ K * s ^ 2 * ((n + 1 : ℕ) : ℝ) := by positivity
      exact Real.one_le_exp (by linarith)

private lemma exists_exp_bound {μ : PMF ℕ} (h : IsRegularOffspring μ) :
    ∃ s0 > 0, ∃ K ≥ 0, ∀ s, 0 ≤ s → s ≤ s0 →
      Summable (fun k : ℕ => (μ k).toReal * Real.exp (s * ((k : ℝ) - 1))) ∧
      ∑' k : ℕ, (μ k).toReal * Real.exp (s * ((k : ℝ) - 1)) ≤ Real.exp (K * s ^ 2) := by
  obtain ⟨a, ha_pos, ha_int⟩ := h.exp_moment
  have hmean : ∑' k : ℕ, (k : ℝ) * (μ k).toReal = 1 :=
    tsum_mul_toReal_eq_one h.critical
  have hexp_sum : Summable (fun k : ℕ => (μ k).toReal * Real.exp (a * k)) := by
    have h := (integrable_pmf_iff_summable μ (fun k : ℕ => Real.exp (a * k))).1 ha_int
    simpa [abs_of_pos (Real.exp_pos _)] using h
  have hk_int : Integrable (fun k : ℕ => (k : ℝ)) μ.toMeasure := by
    rw [integrable_pmf_iff_summable]
    refine Summable.of_nonneg_of_le
      (fun k => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)) (fun k => ?_)
      (hexp_sum.mul_left (a⁻¹))
    have hk_le : (k : ℝ) ≤ Real.exp (a * k) / a := by
      rw [le_div_iff₀ ha_pos]
      have h1 : a * (k : ℝ) ≤ Real.exp (a * k) := by
        linarith [Real.add_one_le_exp (a * k)]
      simpa [mul_comm] using h1
    calc
      (μ k).toReal * |(k : ℝ)| = (μ k).toReal * (k : ℝ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg k)]
      _ ≤ (μ k).toReal * (Real.exp (a * k) / a) := by gcongr
      _ = a⁻¹ * ((μ k).toReal * Real.exp (a * k)) := by ring
  have hk_eq : (∫ k : ℕ, (k : ℝ) ∂μ.toMeasure) = 1 := by
    rw [PMF.integral_eq_tsum μ (fun k : ℕ => (k : ℝ)) hk_int]
    calc
      (∑' k : ℕ, (μ k).toReal • (k : ℝ)) = ∑' k : ℕ, (k : ℝ) * (μ k).toReal := by
        apply tsum_congr
        intro k
        rw [smul_eq_mul, mul_comm]
      _ = 1 := hmean
  let δ : ℝ := 3 * a / 4
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let s0 : ℝ := a / 4
  have hs0_pos : 0 < s0 := by dsimp [s0]; linarith
  let Cδ : ℝ := 4 / δ ^ 2 + 2
  have hCδ_nonneg : 0 ≤ Cδ := by dsimp [Cδ]; positivity
  let A : ℝ := ∫ k : ℕ, Real.exp (a * k) ∂μ.toMeasure
  have hA_nonneg : 0 ≤ A := integral_nonneg (fun k => Real.exp_nonneg _)
  let K : ℝ := Real.exp s0 * Cδ * A
  have hK_nonneg : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) hCδ_nonneg) hA_nonneg
  refine ⟨s0, hs0_pos, K, hK_nonneg, ?_⟩
  intro s hs_nonneg hs_le
  have hsa : s + δ ≤ a := by dsimp [s0, δ] at hs_le ⊢; linarith
  have hpoly_le : ∀ k : ℕ,
      ((k : ℝ) + 1) ^ 2 * Real.exp (s * k) ≤ Cδ * Real.exp (a * k) := by
    intro k
    have hsq := sq_succ_cast_le_exp_mul k hδ_pos
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    calc
      ((k : ℝ) + 1) ^ 2 * Real.exp (s * k)
          ≤ (Cδ * Real.exp (δ * k)) * Real.exp (s * k) :=
            mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)
      _ = Cδ * (Real.exp (δ * k) * Real.exp (s * k)) := by ring
      _ = Cδ * Real.exp ((s + δ) * k) := by
            rw [← Real.exp_add]
            ring_nf
      _ ≤ Cδ * Real.exp (a * k) :=
            mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsa hk0)) hCδ_nonneg
  have h_meas (f : ℕ → ℝ) : AEStronglyMeasurable f μ.toMeasure :=
    (measurable_of_countable f).aestronglyMeasurable
  have hint_poly_s : Integrable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * Real.exp (s * k))
      μ.toMeasure := by
    refine Integrable.mono' (ha_int.const_mul Cδ) (h_meas _) ?_
    filter_upwards with k
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpoly_le k
  have hint_shift : Integrable (fun k : ℕ => ((k : ℝ) - 1)) μ.toMeasure := by
    refine Integrable.mono' hint_poly_s (h_meas _) ?_
    filter_upwards with k
    rw [Real.norm_eq_abs]
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : |(k : ℝ) - 1| ≤ (k : ℝ) + 1 := by
      rw [abs_le]; constructor <;> linarith
    have h2 : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
    have h3 : 1 ≤ Real.exp (s * k) := Real.one_le_exp (mul_nonneg hs_nonneg hk0)
    calc
      |(k : ℝ) - 1| ≤ (k : ℝ) + 1 := h1
      _ ≤ ((k : ℝ) + 1) ^ 2 := h2
      _ = ((k : ℝ) + 1) ^ 2 * 1 := (mul_one _).symm
      _ ≤ ((k : ℝ) + 1) ^ 2 * Real.exp (s * k) := by gcongr
  have hint_exp_s : Integrable (fun k : ℕ => Real.exp (s * ((k : ℝ) - 1)))
      μ.toMeasure := by
    refine Integrable.mono' hint_poly_s (h_meas _) ?_
    filter_upwards with k
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : s * ((k : ℝ) - 1) ≤ s * k := by
      have : (k : ℝ) - 1 ≤ k := by linarith
      exact mul_le_mul_of_nonneg_left this hs_nonneg
    have h2 : Real.exp (s * ((k : ℝ) - 1)) ≤ Real.exp (s * k) := Real.exp_le_exp.mpr h1
    have h3 : 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
    calc
      Real.exp (s * ((k : ℝ) - 1)) ≤ Real.exp (s * k) := h2
      _ = 1 * Real.exp (s * k) := (one_mul _).symm
      _ ≤ ((k : ℝ) + 1) ^ 2 * Real.exp (s * k) := by gcongr
  have hcorr_point : ∀ k : ℕ,
      ((k : ℝ) - 1) ^ 2 * Real.exp (s * ((k : ℝ) + 1)) ≤
        (Real.exp s0 * Cδ) * Real.exp (a * k) := by
    intro k
    have hsq : ((k : ℝ) - 1) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by
      have h1 : |(k : ℝ) - 1| ≤ (k : ℝ) + 1 := by rw [abs_le]; constructor <;> linarith
      nlinarith [sq_abs ((k : ℝ) - 1)]
    have hexp_split : Real.exp (s * ((k : ℝ) + 1)) = Real.exp s * Real.exp (s * k) := by
      rw [← Real.exp_add]
      ring_nf
    have h_exp_s : Real.exp s ≤ Real.exp s0 := Real.exp_le_exp.mpr hs_le
    calc
      ((k : ℝ) - 1) ^ 2 * Real.exp (s * ((k : ℝ) + 1))
          ≤ ((k : ℝ) + 1) ^ 2 * Real.exp (s * ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)
      _ = Real.exp s * (((k : ℝ) + 1) ^ 2 * Real.exp (s * k)) := by
            rw [hexp_split]; ring
      _ ≤ Real.exp s0 * (((k : ℝ) + 1) ^ 2 * Real.exp (s * k)) :=
            mul_le_mul_of_nonneg_right h_exp_s (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
      _ ≤ Real.exp s0 * (Cδ * Real.exp (a * k)) :=
            mul_le_mul_of_nonneg_left (hpoly_le k) (Real.exp_nonneg _)
      _ = (Real.exp s0 * Cδ) * Real.exp (a * k) := by ring
  have hint_corr : Integrable (fun k : ℕ =>
      ((k : ℝ) - 1) ^ 2 * Real.exp (s * ((k : ℝ) + 1))) μ.toMeasure := by
    refine Integrable.mono' (ha_int.const_mul (Real.exp s0 * Cδ)) (h_meas _) ?_
    filter_upwards with k
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    exact hcorr_point k
  have hpoint : ∀ k : ℕ,
      Real.exp (s * ((k : ℝ) - 1)) ≤
        1 + s * ((k : ℝ) - 1) +
          s ^ 2 * (((k : ℝ) - 1) ^ 2 * Real.exp (s * ((k : ℝ) + 1))) := by
    intro k
    have h1 := exp_le_one_add_add_sq_exp_abs (s * ((k : ℝ) - 1))
    have h_abs : |(k : ℝ) - 1| ≤ (k : ℝ) + 1 := by
      rw [abs_le]; constructor <;> linarith
    have h_exp_mono : Real.exp |s * ((k : ℝ) - 1)| ≤
        Real.exp (s * ((k : ℝ) + 1)) := by
      apply Real.exp_le_exp.mpr
      rw [abs_mul, abs_of_nonneg hs_nonneg]
      exact mul_le_mul_of_nonneg_left h_abs hs_nonneg
    have hsq : (s * ((k : ℝ) - 1)) ^ 2 = s ^ 2 * ((k : ℝ) - 1) ^ 2 := by ring
    calc
      Real.exp (s * ((k : ℝ) - 1))
          ≤ 1 + s * ((k : ℝ) - 1) +
              (s * ((k : ℝ) - 1)) ^ 2 * Real.exp |s * ((k : ℝ) - 1)| := h1
      _ ≤ 1 + s * ((k : ℝ) - 1) +
              (s ^ 2 * ((k : ℝ) - 1) ^ 2) * Real.exp (s * ((k : ℝ) + 1)) := by
            rw [hsq]
            gcongr
      _ = 1 + s * ((k : ℝ) - 1) +
              s ^ 2 * (((k : ℝ) - 1) ^ 2 * Real.exp (s * ((k : ℝ) + 1))) := by ring
  have h_rhs_int : Integrable (fun k : ℕ =>
      1 + s * ((k : ℝ) - 1) +
        s ^ 2 * (((k : ℝ) - 1) ^ 2 * Real.exp (s * ((k : ℝ) + 1)))) μ.toMeasure := by
    let M : ℝ := (1 + s0) * Cδ + s0 ^ 2 * Real.exp s0 * Cδ
    refine Integrable.mono' (ha_int.const_mul M) (h_meas _) ?_
    filter_upwards with k
    rw [Real.norm_eq_abs]
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : |1 + s * ((k : ℝ) - 1)| ≤ (1 + s0) * Cδ * Real.exp (a * k) := by
      have htri : |1 + s * ((k : ℝ) - 1)| ≤ 1 + s * |(k : ℝ) - 1| := by
        calc
          |1 + s * ((k : ℝ) - 1)| ≤ |(1 : ℝ)| + |s * ((k : ℝ) - 1)| := abs_add_le _ _
          _ = 1 + s * |(k : ℝ) - 1| := by
                rw [abs_one, abs_mul, abs_of_nonneg hs_nonneg]
      have habs : |(k : ℝ) - 1| ≤ (k : ℝ) + 1 := by
        rw [abs_le]; constructor <;> linarith
      have hstep1 : 1 + s * |(k : ℝ) - 1| ≤ 1 + s0 * ((k : ℝ) + 1) := by
        gcongr
      have hstep2 : 1 + s0 * ((k : ℝ) + 1) ≤ (1 + s0) * ((k : ℝ) + 1) := by
        nlinarith [hk0, hs0_pos]
      have hstep3 : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [hk0]
      have hstep4 : ((k : ℝ) + 1) ^ 2 ≤ Cδ * Real.exp (a * k) := by
        have hδa : δ ≤ a := by dsimp [δ]; linarith
        calc
          ((k : ℝ) + 1) ^ 2 ≤ Cδ * Real.exp (δ * k) := sq_succ_cast_le_exp_mul k hδ_pos
          _ ≤ Cδ * Real.exp (a * k) :=
                mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hδa hk0)) hCδ_nonneg
      calc
        |1 + s * ((k : ℝ) - 1)| ≤ 1 + s * |(k : ℝ) - 1| := htri
        _ ≤ 1 + s0 * ((k : ℝ) + 1) := hstep1
        _ ≤ (1 + s0) * ((k : ℝ) + 1) := hstep2
        _ ≤ (1 + s0) * ((k : ℝ) + 1) ^ 2 :=
              mul_le_mul_of_nonneg_left hstep3 (by positivity)
        _ ≤ (1 + s0) * (Cδ * Real.exp (a * k)) :=
              mul_le_mul_of_nonneg_left hstep4 (by positivity)
        _ = (1 + s0) * Cδ * Real.exp (a * k) := by ring
    have h2 : s ^ 2 * (((k : ℝ) - 1) ^ 2 * Real.exp (s * ((k : ℝ) + 1))) ≤
        s0 ^ 2 * Real.exp s0 * Cδ * Real.exp (a * k) := by
      have hs2 : s ^ 2 ≤ s0 ^ 2 := pow_le_pow_left₀ hs_nonneg hs_le 2
      calc
        s ^ 2 * (((k : ℝ) - 1) ^ 2 * Real.exp (s * ((k : ℝ) + 1)))
            ≤ s0 ^ 2 * (((k : ℝ) - 1) ^ 2 * Real.exp (s * ((k : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_right hs2 (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
        _ ≤ s0 ^ 2 * ((Real.exp s0 * Cδ) * Real.exp (a * k)) :=
              mul_le_mul_of_nonneg_left (hcorr_point k) (sq_nonneg _)
        _ = s0 ^ 2 * Real.exp s0 * Cδ * Real.exp (a * k) := by ring
    calc
      |1 + s * ((k : ℝ) - 1) +
          s ^ 2 * (((k : ℝ) - 1) ^ 2 * Real.exp (s * ((k : ℝ) + 1)))|
          ≤ |1 + s * ((k : ℝ) - 1)| +
              |s ^ 2 * (((k : ℝ) - 1) ^ 2 * Real.exp (s * ((k : ℝ) + 1)))| :=
            abs_add_le _ _
      _ = |1 + s * ((k : ℝ) - 1)| +
              s ^ 2 * (((k : ℝ) - 1) ^ 2 * Real.exp (s * ((k : ℝ) + 1))) := by
            rw [abs_of_nonneg
              (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)))]
      _ ≤ (1 + s0) * Cδ * Real.exp (a * k) +
              s0 ^ 2 * Real.exp s0 * Cδ * Real.exp (a * k) := add_le_add h1 h2
      _ = M * Real.exp (a * k) := by dsimp [M]; ring
  have h_int_le :
      (∫ k : ℕ, Real.exp (s * ((k : ℝ) - 1)) ∂μ.toMeasure) ≤
        ∫ k : ℕ, (1 + s * ((k : ℝ) - 1) +
          s ^ 2 * (((k : ℝ) - 1) ^ 2 * Real.exp (s * ((k : ℝ) + 1)))) ∂μ.toMeasure :=
    integral_mono hint_exp_s h_rhs_int hpoint
  have h_shift_zero : (∫ k : ℕ, ((k : ℝ) - 1) ∂μ.toMeasure) = 0 := by
    rw [integral_sub hk_int (integrable_const (1 : ℝ)), hk_eq]
    simp [measureReal_def]
  have h_rhs_eq :
      (∫ k : ℕ, (1 + s * ((k : ℝ) - 1) +
          s ^ 2 * (((k : ℝ) - 1) ^ 2 * Real.exp (s * ((k : ℝ) + 1)))) ∂μ.toMeasure) =
        1 + s ^ 2 * (∫ k : ℕ,
          ((k : ℝ) - 1) ^ 2 * Real.exp (s * ((k : ℝ) + 1)) ∂μ.toMeasure) := by
    have hshift2 : Integrable (fun k : ℕ => 1 + s * ((k : ℝ) - 1)) μ.toMeasure :=
      (integrable_const (1 : ℝ)).add (hint_shift.const_mul s)
    rw [integral_add hshift2 (hint_corr.const_mul (s ^ 2))]
    rw [integral_add (integrable_const (1 : ℝ)) (hint_shift.const_mul s)]
    rw [integral_const_mul, integral_const_mul, integral_const, h_shift_zero]
    simp [measureReal_def]
  have h_corr_le :
      (∫ k : ℕ, ((k : ℝ) - 1) ^ 2 * Real.exp (s * ((k : ℝ) + 1)) ∂μ.toMeasure) ≤
        (Real.exp s0 * Cδ) * A := by
    calc
      _ ≤ ∫ k : ℕ, (Real.exp s0 * Cδ) * Real.exp (a * k) ∂μ.toMeasure :=
            integral_mono hint_corr (ha_int.const_mul (Real.exp s0 * Cδ)) hcorr_point
      _ = (Real.exp s0 * Cδ) * A := by rw [integral_const_mul]
  have h_bound_int : (∫ k : ℕ, Real.exp (s * ((k : ℝ) - 1)) ∂μ.toMeasure) ≤
      Real.exp (K * s ^ 2) := by
    calc
      (∫ k : ℕ, Real.exp (s * ((k : ℝ) - 1)) ∂μ.toMeasure)
          ≤ ∫ k : ℕ, (1 + s * ((k : ℝ) - 1) +
              s ^ 2 * (((k : ℝ) - 1) ^ 2 * Real.exp (s * ((k : ℝ) + 1)))) ∂μ.toMeasure :=
            h_int_le
      _ = 1 + s ^ 2 * (∫ k : ℕ,
          ((k : ℝ) - 1) ^ 2 * Real.exp (s * ((k : ℝ) + 1)) ∂μ.toMeasure) := h_rhs_eq
      _ ≤ 1 + s ^ 2 * ((Real.exp s0 * Cδ) * A) := by
            gcongr
      _ = 1 + K * s ^ 2 := by dsimp [K]; ring
      _ ≤ Real.exp (K * s ^ 2) := by
            simpa [add_comm] using Real.add_one_le_exp (K * s ^ 2)
  have h_tsum_eq :
      (∫ k : ℕ, Real.exp (s * ((k : ℝ) - 1)) ∂μ.toMeasure) =
        ∑' k : ℕ, (μ k).toReal * Real.exp (s * ((k : ℝ) - 1)) := by
    rw [PMF.integral_eq_tsum μ (fun k : ℕ => Real.exp (s * ((k : ℝ) - 1))) hint_exp_s]
    apply tsum_congr
    intro k
    rw [smul_eq_mul, mul_comm]
  have h_sum : Summable (fun k : ℕ => (μ k).toReal * Real.exp (s * ((k : ℝ) - 1))) := by
    have h := (integrable_pmf_iff_summable μ
      (fun k : ℕ => Real.exp (s * ((k : ℝ) - 1)))).1 hint_exp_s
    simpa [abs_of_pos (Real.exp_pos _)] using h
  exact ⟨h_sum, by rw [← h_tsum_eq]; exact h_bound_int⟩

private lemma pow_mul_exp_neg_le_factorial (q : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t ^ q * Real.exp (-t) ≤ ((q + 1).factorial : ℝ) := by
  by_cases ht1 : t ≤ 1
  · have htq : t ^ q ≤ 1 := pow_le_one₀ ht ht1
    have hexp : Real.exp (-t) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have hprod : t ^ q * Real.exp (-t) ≤ 1 := by
      calc
        t ^ q * Real.exp (-t) ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1
    have hfac : (1 : ℝ) ≤ ((q + 1).factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (q + 1))
    exact hprod.trans hfac
  · have ht1' : 1 < t := lt_of_not_ge ht1
    have htpos : 0 < t := by linarith
    have hfac_pos : 0 < ((q + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (q + 1)
    have hle : t ^ (q + 1) / ((q + 1).factorial : ℝ) ≤ Real.exp t :=
      Real.pow_div_factorial_le_exp (x := t) ht (q + 1)
    have hmul : t ^ (q + 1) ≤ ((q + 1).factorial : ℝ) * Real.exp t := by
      calc
        t ^ (q + 1) ≤ Real.exp t * ((q + 1).factorial : ℝ) := by
          rwa [div_le_iff₀ hfac_pos] at hle
        _ = ((q + 1).factorial : ℝ) * Real.exp t := by ring
    have h2 : t ^ (q + 1) * Real.exp (-t) ≤ ((q + 1).factorial : ℝ) := by
      calc
        t ^ (q + 1) * Real.exp (-t)
            ≤ (((q + 1).factorial : ℝ) * Real.exp t) * Real.exp (-t) :=
              mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg _)
        _ = ((q + 1).factorial : ℝ) * (Real.exp t * Real.exp (-t)) := by ring
        _ = ((q + 1).factorial : ℝ) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [show t ^ q * Real.exp (-t) = (t ^ (q + 1) * Real.exp (-t)) / t by
      rw [pow_succ]
      field_simp [htpos.ne']]
    calc
      (t ^ (q + 1) * Real.exp (-t)) / t ≤ ((q + 1).factorial : ℝ) / t :=
        div_le_div_of_nonneg_right h2 htpos.le
      _ ≤ ((q + 1).factorial : ℝ) / 1 := by gcongr
      _ = ((q + 1).factorial : ℝ) := div_one _

private lemma sqrt_div_pow_bound (q : ℕ) {b r x : ℝ} (hb : 0 < b) (hr : 1 ≤ r) (hx : 0 < x) :
    Real.exp (-(b * (x / Real.sqrt r))) ≤
      (((q + 1).factorial : ℝ) / b ^ q) * (Real.sqrt r / x) ^ q := by
  let t : ℝ := b * (x / Real.sqrt r)
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (by linarith)
  have ht_pos : 0 < t := by
    dsimp [t]
    exact mul_pos hb (div_pos hx hsqrt_pos)
  have h1 := pow_mul_exp_neg_le_factorial q ht_pos.le
  have htq_pos : 0 < t ^ q := pow_pos ht_pos q
  have h2 : Real.exp (-t) ≤ ((q + 1).factorial : ℝ) / t ^ q := by
    rw [le_div_iff₀ htq_pos]
    calc
      Real.exp (-t) * t ^ q = t ^ q * Real.exp (-t) := by ring
      _ ≤ ((q + 1).factorial : ℝ) := h1
  have hratio : ((q + 1).factorial : ℝ) / t ^ q =
      (((q + 1).factorial : ℝ) / b ^ q) * (Real.sqrt r / x) ^ q := by
    dsimp [t]
    have hbq : b ^ q ≠ 0 := pow_ne_zero q hb.ne'
    have hxq : x ^ q ≠ 0 := pow_ne_zero q hx.ne'
    have hsrq : Real.sqrt r ^ q ≠ 0 := pow_ne_zero q hsqrt_pos.ne'
    rw [mul_pow, div_pow, div_pow]
    field_simp [hbq, hxq, hsrq]
  rwa [hratio] at h2

/-- The maximum of the walk over `r` steps is at most of order `√r`, with all its moments. -/
theorem IsRegularOffspring.exists_measure_max_le {μ : PMF ℕ} (h : IsRegularOffspring μ) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℕ) (x : ℝ), 0 < x →
      (Measure.pi fun _ : Fin r => μ.toMeasure)
          {y | ∃ k ≤ r, x ≤ (cyclicWalk (List.ofFn y) k : ℝ)} ≤
        ENNReal.ofReal (C * (√r / x) ^ q) := by
  obtain ⟨s0, hs0_pos, K, hK_nonneg, hbound⟩ := exists_exp_bound h
  let b : ℝ := min s0 1
  have hb_pos : 0 < b := lt_min hs0_pos one_pos
  have hb_le_s0 : b ≤ s0 := min_le_left _ _
  have hb_le_one : b ≤ 1 := min_le_right _ _
  let C : ℝ := Real.exp (K * b ^ 2) * (((q + 1).factorial : ℝ) / b ^ q)
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    have hfac : 0 ≤ ((q + 1).factorial : ℝ) := by positivity
    have hbq : 0 < b ^ q := pow_pos hb_pos q
    exact mul_nonneg (Real.exp_nonneg _) (div_nonneg hfac hbq.le)
  refine ⟨C, hC_nonneg, ?_⟩
  intro r x hx
  by_cases hr : r = 0
  · subst hr
    have hempty : (Measure.pi fun _ : Fin 0 => μ.toMeasure)
        {y | ∃ k ≤ 0, x ≤ (cyclicWalk (List.ofFn y) k : ℝ)} = 0 := by
      have hset : {y : Fin 0 → ℕ | ∃ k ≤ 0, x ≤ (cyclicWalk (List.ofFn y) k : ℝ)} = ∅ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro k hk hxk
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst hk0
        simp [cyclicWalk] at hxk
        linarith
      rw [hset, measure_empty]
    rw [hempty]
    exact bot_le
  · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
    have hr_pos : 0 < (r : ℝ) := by exact_mod_cast hr1
    have hsqrt_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
    let s : ℝ := b / Real.sqrt (r : ℝ)
    have hs_nonneg : 0 ≤ s := div_nonneg hb_pos.le hsqrt_pos.le
    have hsqrt_ge_one : 1 ≤ Real.sqrt (r : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hr1)
    have hs_le_s0 : s ≤ s0 := (div_le_self hb_pos.le hsqrt_ge_one).trans hb_le_s0
    obtain ⟨hsum, hmgf⟩ := hbound s hs_nonneg hs_le_s0
    have hle := measure_maxEvent_le hs_nonneg hK_nonneg hsum hmgf r x
    have hmax : maxEvent r x =
        {y : Fin r → ℕ | ∃ k ≤ r, x ≤ (cyclicWalk (List.ofFn y) k : ℝ)} := rfl
    rw [← hmax]
    refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
    have hsqr : Real.sqrt (r : ℝ) ^ 2 = (r : ℝ) := Real.sq_sqrt hr_pos.le
    have hexp : -s * x + K * s ^ 2 * (r : ℝ) =
        K * b ^ 2 - b * (x / Real.sqrt (r : ℝ)) := by
      dsimp [s]
      field_simp [hsqrt_pos.ne']
      rw [mul_sub]
      have hmul : Real.sqrt (r : ℝ) * (b * Real.sqrt (r : ℝ) * K) =
          b * K * (Real.sqrt (r : ℝ)) ^ 2 := by ring
      rw [hmul, hsqr]
      ring
    rw [hexp, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    calc
      Real.exp (K * b ^ 2) * Real.exp (-(b * (x / Real.sqrt (r : ℝ))))
          ≤ Real.exp (K * b ^ 2) *
              ((((q + 1).factorial : ℝ) / b ^ q) *
                (Real.sqrt (r : ℝ) / x) ^ q) :=
            mul_le_mul_of_nonneg_left
              (sqrt_div_pow_bound q hb_pos (by exact_mod_cast hr1) hx)
              (Real.exp_nonneg _)
      _ = C * (Real.sqrt (r : ℝ) / x) ^ q := by dsimp [C]; ring

end BrownianMap
