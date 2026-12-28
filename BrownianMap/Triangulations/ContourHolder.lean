/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.CycleLemma
public import BrownianMap.Triangulations.RecordCount
public import BrownianMap.Triangulations.RecordTail
public import BrownianMap.Triangulations.WalkMaximum
public import BrownianMap.Triangulations.WindowBound
public import BrownianMap.Triangulations.ContourRecords

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Hölder bound for the contour of a conditioned tree

We prove moment bounds for the record count of a random walk, a dyadic bound for bridges
outside a small event, the resulting interval bound for a conditioned plane tree, and the
Hölder tightness of its contour.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.StableTrees BGW.Looptrees
open scoped ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

private def powDiff (q y : ℕ) : ℝ := ((y + 1 : ℕ) : ℝ) ^ q - (y : ℝ) ^ q

private lemma powDiff_nonneg (q y : ℕ) : (0 : ℝ) ≤ powDiff q y := by
  unfold powDiff
  have hcast : ((y + 1 : ℕ) : ℝ) = (y : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hle : (y : ℝ) ^ q ≤ ((y : ℝ) + 1) ^ q :=
    pow_le_pow_left₀ (Nat.cast_nonneg y) (by linarith) q
  linarith

private lemma powDiff_le (q y : ℕ) :
    powDiff q y ≤ (q : ℝ) * ((y + 1 : ℕ) : ℝ) ^ (q - 1) := by
  unfold powDiff
  induction q with
  | zero => simp
  | succ q ih =>
      have hstep : ((y + 1 : ℕ) : ℝ) ^ (q + 1) - (y : ℝ) ^ (q + 1) =
          (((y + 1 : ℕ) : ℝ) ^ q - (y : ℝ) ^ q) * ((y : ℝ) + 1) + (y : ℝ) ^ q := by
        push_cast
        ring
      have hyq_le : (y : ℝ) ^ q ≤ ((y : ℝ) + 1) ^ q := by
        exact pow_le_pow_left₀ (Nat.cast_nonneg y) (by linarith) q
      have hcast : ((y + 1 : ℕ) : ℝ) = (y : ℝ) + 1 := by push_cast; ring
      calc
        ((y + 1 : ℕ) : ℝ) ^ (q + 1) - (y : ℝ) ^ (q + 1)
            = (((y + 1 : ℕ) : ℝ) ^ q - (y : ℝ) ^ q) * ((y : ℝ) + 1) + (y : ℝ) ^ q := hstep
        _ ≤ ((q : ℝ) * ((y + 1 : ℕ) : ℝ) ^ (q - 1)) * ((y : ℝ) + 1) + (y : ℝ) ^ q := by
              gcongr
        _ = (q : ℝ) * (((y + 1 : ℕ) : ℝ) ^ q) + (y : ℝ) ^ q := by
              rw [hcast]
              cases q with
              | zero => simp
              | succ q => simp [pow_succ, mul_comm, mul_left_comm]
        _ ≤ (q : ℝ) * (((y + 1 : ℕ) : ℝ) ^ q) + ((y + 1 : ℕ) : ℝ) ^ q := by
              rw [hcast]; gcongr
        _ = ((q + 1 : ℕ) : ℝ) * ((y + 1 : ℕ) : ℝ) ^ q := by
              push_cast; ring

private lemma recordCount_le_sub (W : ℕ → ℤ) (i j : ℕ) : recordCount W i j ≤ j - i := by
  classical
  unfold recordCount
  calc ((Finset.Ioc i j).filter _).card ≤ (Finset.Ioc i j).card := Finset.card_filter_le _ _
    _ = j - i := by simp

private lemma sum_range_powDiff (q M : ℕ) (hq : 1 ≤ q) :
    ∑ y ∈ Finset.range M, powDiff q y = (M : ℝ) ^ q := by
  have h0 : (0 : ℝ) ^ q = 0 := zero_pow (by omega)
  have h := Finset.sum_range_sub (fun y : ℕ => (y : ℝ) ^ q) M
  simpa [powDiff, h0] using h

private lemma inv_cube_le_sub_inv_sq {y : ℕ} (hy : 2 ≤ y) :
    (1 : ℝ) / (y : ℝ) ^ 3 ≤ 1 / (y : ℝ) ^ 2 - 1 / ((y + 1 : ℕ) : ℝ) ^ 2 := by
  have hy0 : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  have hcast : ((y + 1 : ℕ) : ℝ) = (y : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hy10 : (0 : ℝ) < (y : ℝ) + 1 := by linarith
  have h1 : (0 : ℝ) < (y : ℝ) ^ 2 := pow_pos hy0 2
  have h2 : (0 : ℝ) < ((y : ℝ) + 1) ^ 2 := pow_pos hy10 2
  rw [div_sub_div _ _ (by positivity) (by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hy2 : (2 : ℝ) ≤ y := by exact_mod_cast hy
  nlinarith [sq_nonneg ((y : ℝ) - 1), hy2, hy0]

private lemma sum_range_inv_cube_ceil_sqrt_le {r : ℕ} (hr : 1 ≤ r) :
    ∑ k ∈ Finset.range (r - ⌈√(r : ℝ)⌉₊),
        (1 : ℝ) / (((⌈√(r : ℝ)⌉₊ + k : ℕ) : ℝ) ^ 3) ≤ 1 / (r : ℝ) := by
  let M := ⌈√(r : ℝ)⌉₊
  change ∑ k ∈ Finset.range (r - M), (1 : ℝ) / (((M + k : ℕ) : ℝ) ^ 3) ≤ 1 / (r : ℝ)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hM_ge_one : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := Real.one_le_sqrt.mpr hr1
    have h2 : (1 : ℝ) ≤ (M : ℝ) := le_trans h1 (Nat.le_ceil _)
    exact_mod_cast h2
  have hM_le : M ≤ r := by
    apply Nat.ceil_le.mpr
    rw [Real.sqrt_le_left hr0.le]
    nlinarith
  by_cases hM1 : M = 1
  · have hr_le_one : r ≤ 1 := by
      have hceil : ⌈√(r : ℝ)⌉₊ ≤ 1 := by simpa [M] using hM1.le
      have hsqrt : Real.sqrt (r : ℝ) ≤ 1 := by simpa using Nat.ceil_le.mp hceil
      have hsq : (Real.sqrt (r : ℝ)) ^ 2 = (r : ℝ) := Real.sq_sqrt hr0.le
      have : (r : ℝ) ≤ 1 := by nlinarith [Real.sqrt_nonneg (r : ℝ), hsqrt, hsq]
      exact_mod_cast this
    have hr_eq : r = 1 := le_antisymm hr_le_one hr
    have : r - M = 0 := by omega
    simp [this]
  · have hM2 : 2 ≤ M := by omega
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hM_sq_ge : (r : ℝ) ≤ (M : ℝ) ^ 2 := by
      have hle := Nat.le_ceil (Real.sqrt (r : ℝ))
      have hsq : (Real.sqrt (r : ℝ)) ^ 2 = (r : ℝ) := Real.sq_sqrt hr0.le
      nlinarith [Real.sqrt_nonneg (r : ℝ), hle, hsq]
    have hsum_le : ∑ k ∈ Finset.range (r - M), (1 : ℝ) / (((M + k : ℕ) : ℝ) ^ 3) ≤
        ∑ k ∈ Finset.range (r - M),
          (1 / ((M + k : ℕ) : ℝ) ^ 2 - 1 / ((M + k + 1 : ℕ) : ℝ) ^ 2) := by
      apply Finset.sum_le_sum
      intro k hk
      have : 2 ≤ M + k := by omega
      exact inv_cube_le_sub_inv_sq this
    have hMsub : M + (r - M) = r := Nat.add_sub_of_le hM_le
    have htelesc : ∑ k ∈ Finset.range (r - M),
          (1 / ((M + k : ℕ) : ℝ) ^ 2 - 1 / ((M + k + 1 : ℕ) : ℝ) ^ 2) =
        1 / (M : ℝ) ^ 2 - 1 / (r : ℝ) ^ 2 := by
      have h := Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / ((M + k : ℕ) : ℝ) ^ 2) (r - M)
      simpa [hMsub, add_assoc] using h
    have h1 : 1 / (M : ℝ) ^ 2 ≤ 1 / (r : ℝ) := by
      rw [one_div, one_div, inv_le_inv₀ (pow_pos hMpos 2) hr0]
      exact hM_sq_ge
    calc
      ∑ k ∈ Finset.range (r - M), (1 : ℝ) / (((M + k : ℕ) : ℝ) ^ 3)
          ≤ 1 / (M : ℝ) ^ 2 - 1 / (r : ℝ) ^ 2 := hsum_le.trans_eq htelesc
      _ ≤ 1 / (M : ℝ) ^ 2 := by
            have hpos : (0 : ℝ) ≤ 1 / (r : ℝ) ^ 2 := by positivity
            linarith
      _ ≤ 1 / (r : ℝ) := h1

private lemma sum_succ_le_tsum {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) (hsum : Summable g)
    (s : Finset ℕ) : ∑ y ∈ s, g (y + 1) ≤ ∑' n : ℕ, g n := by
  let t : Finset ℕ := s.image (fun y => y + 1)
  have h1 : ∑ y ∈ s, g (y + 1) = ∑ n ∈ t, g n := by
    rw [Finset.sum_image]
    intro x _ y _ hxy
    simp only at hxy
    omega
  rw [h1]
  exact hsum.sum_le_tsum t (fun n _ => hg n)

private lemma sum_mul_exp_le_tsum (q : ℕ) (hq : 1 ≤ q) {c : ℝ} (hc : 0 < c)
    (s : Finset ℕ) :
    ∑ y ∈ s, powDiff q y * Real.exp (-(c * (y : ℝ))) ≤
      (q : ℝ) * Real.exp c * (∑' n : ℕ, (n : ℝ) ^ (q - 1) * Real.exp (-c * (n : ℝ))) := by
  let g : ℕ → ℝ := fun n => (n : ℝ) ^ (q - 1) * Real.exp (-c * (n : ℝ))
  have hg_nonneg : ∀ n, 0 ≤ g n := by
    intro n
    positivity
  have hsummable : Summable g := by
    simpa [g] using Real.summable_pow_mul_exp_neg_nat_mul (q - 1) hc
  have hterm : ∀ y : ℕ, powDiff q y * Real.exp (-(c * (y : ℝ))) ≤
      (q : ℝ) * Real.exp c * g (y + 1) := by
    intro y
    have h1 := powDiff_le q y
    have h2 : (0 : ℝ) ≤ Real.exp (-(c * (y : ℝ))) := Real.exp_nonneg _
    have h3 : powDiff q y * Real.exp (-(c * (y : ℝ))) ≤
        ((q : ℝ) * ((y + 1 : ℕ) : ℝ) ^ (q - 1)) * Real.exp (-(c * (y : ℝ))) :=
      mul_le_mul_of_nonneg_right h1 h2
    have h4 : Real.exp (-(c * (y : ℝ))) = Real.exp c * Real.exp (-c * ((y + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    dsimp [g]
    calc
      powDiff q y * Real.exp (-(c * (y : ℝ)))
          ≤ ((q : ℝ) * ((y + 1 : ℕ) : ℝ) ^ (q - 1)) * Real.exp (-(c * (y : ℝ))) := h3
      _ = ((q : ℝ) * ((y + 1 : ℕ) : ℝ) ^ (q - 1)) *
              (Real.exp c * Real.exp (-c * ((y + 1 : ℕ) : ℝ))) := by rw [h4]
      _ = (q : ℝ) * Real.exp c * (((y + 1 : ℕ) : ℝ) ^ (q - 1) *
              Real.exp (-c * ((y + 1 : ℕ) : ℝ))) := by ring
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hexp0 : (0 : ℝ) ≤ Real.exp c := Real.exp_nonneg c
  calc
    ∑ y ∈ s, powDiff q y * Real.exp (-(c * (y : ℝ)))
        ≤ ∑ y ∈ s, (q : ℝ) * Real.exp c * g (y + 1) := Finset.sum_le_sum fun y _ => hterm y
    _ = (q : ℝ) * Real.exp c * ∑ y ∈ s, g (y + 1) := by
          rw [Finset.mul_sum]
    _ ≤ (q : ℝ) * Real.exp c * ∑' n : ℕ, g n := by
          gcongr
          exact sum_succ_le_tsum hg_nonneg hsummable s

private lemma lintegral_recordCount_pow_eq_sum {μ : PMF ℕ} (q : ℕ) (hq : 1 ≤ q) (r : ℕ) :
    ∫⁻ x, (recordCount (cyclicWalk (List.ofFn x)) 0 r : ℝ≥0∞) ^ q
        ∂(Measure.pi fun _ : Fin r => μ.toMeasure) =
      ∑ y ∈ Finset.range r,
        ENNReal.ofReal (powDiff q y) *
          (Measure.pi fun _ : Fin r => μ.toMeasure)
            {x : Fin r → ℕ | y < recordCount (cyclicWalk (List.ofFn x)) 0 r} := by
  classical
  let P := Measure.pi fun _ : Fin r => μ.toMeasure
  let R : (Fin r → ℕ) → ℕ := fun x => recordCount (cyclicWalk (List.ofFn x)) 0 r
  have hpow : ∀ x : Fin r → ℕ,
      (R x : ℝ≥0∞) ^ q =
        ∑ y ∈ Finset.range r, if y < R x then ENNReal.ofReal (powDiff q y) else 0 := by
    intro x
    have hRle : R x ≤ r := recordCount_le_sub _ _ _
    have hreal : ((R x : ℕ) : ℝ) ^ q =
        ∑ y ∈ Finset.range r, if y < R x then powDiff q y else 0 := by
      have h1 : ∑ y ∈ Finset.range r, (if y < R x then powDiff q y else 0) =
          ∑ y ∈ (Finset.range r).filter (fun y => y < R x), powDiff q y := by
        rw [Finset.sum_filter]
      rw [h1]
      have hfil : (Finset.range r).filter (fun y => y < R x) = Finset.range (R x) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor <;> intro h
        · omega
        · exact ⟨lt_of_lt_of_le h hRle, h⟩
      rw [hfil, sum_range_powDiff q (R x) hq]
    have hcoe : ((R x : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((R x : ℕ) : ℝ) := by
      simp
    rw [hcoe, ← ENNReal.ofReal_pow (Nat.cast_nonneg (R x)) q, hreal,
      ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro y hy
      by_cases hlt : y < R x <;> simp [hlt]
    · intro y hy
      by_cases hlt : y < R x <;> simp [hlt, powDiff_nonneg]
  change ∫⁻ x, (R x : ℝ≥0∞) ^ q ∂P =
    ∑ y ∈ Finset.range r, ENNReal.ofReal (powDiff q y) * P {x : Fin r → ℕ | y < R x}
  simp_rw [hpow]
  rw [lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro y hy
    have hmeas : MeasurableSet {x : Fin r → ℕ | y < R x} := MeasurableSet.of_discrete
    have hfun : (fun x : Fin r → ℕ => if y < R x then ENNReal.ofReal (powDiff q y) else 0) =
        {x : Fin r → ℕ | y < R x}.indicator (fun _ => ENNReal.ofReal (powDiff q y)) := by
      funext x
      by_cases hx : y < R x <;> simp [Set.indicator, hx]
    rw [hfun, lintegral_indicator hmeas, setLIntegral_const]
  · intro y hy
    exact Measurable.of_discrete

private lemma sqrt_pow_eq_rpow (r q : ℕ) :
    (Real.sqrt (r : ℝ)) ^ q = (r : ℝ) ^ ((q : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((r : ℝ) ^ (1 / 2 : ℝ)) q,
    ← Real.rpow_mul (Nat.cast_nonneg r)]
  congr 1
  ring

/-- Moments of the number of records for independent steps. -/
theorem IsRegularOffspring.exists_lintegral_recordCount_le {μ : PMF ℕ}
    (h : IsRegularOffspring μ) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      ∫⁻ x, (recordCount (cyclicWalk (List.ofFn x)) 0 r : ℝ≥0∞) ^ q
          ∂(Measure.pi fun _ : Fin r => μ.toMeasure) ≤
        ENNReal.ofReal (C * (r : ℝ) ^ (q / 2 : ℝ)) := by
  classical
  by_cases hq0 : q = 0
  · subst hq0
    refine ⟨1, by norm_num, fun r => ?_⟩
    have hpow : ∀ x : Fin r → ℕ,
        (recordCount (cyclicWalk (List.ofFn x)) 0 r : ℝ≥0∞) ^ (0 : ℕ) = 1 := by
      intro x; simp
    simp_rw [hpow]
    rw [lintegral_one]
    have hP : (Measure.pi fun _ : Fin r => μ.toMeasure) Set.univ = 1 := by
      rw [Measure.pi_univ]
      simp [measure_univ]
    rw [hP]
    simp [Real.rpow_zero]
  · have hq : 1 ≤ q := by omega
    obtain ⟨c, hcpos, hrec⟩ := h.exists_measure_recordCount_le
    obtain ⟨Cmax, hCmax, hmax⟩ := h.exists_measure_max_le (q + 2)
    let Cexp : ℝ := (q : ℝ) * Real.exp c *
      (∑' n : ℕ, (n : ℝ) ^ (q - 1) * Real.exp (-c * (n : ℝ)))
    let Cmark : ℝ := Cmax * (q : ℝ) * (2 : ℝ) ^ (q - 1) / (c : ℝ) ^ (q + 2)
    let C : ℝ := 1 + 2 * Cexp + (2 : ℝ) ^ q + Cmark
    have hCexp_nonneg : 0 ≤ Cexp := by
      dsimp [Cexp]
      have hsummand : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (q - 1) * Real.exp (-c * (n : ℝ)) := by
        intro n; positivity
      have hsum_nonneg : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ (q - 1) * Real.exp (-c * (n : ℝ)) :=
        tsum_nonneg hsummand
      positivity
    have hCmark_nonneg : 0 ≤ Cmark := by
      dsimp [Cmark]
      have hden : (0 : ℝ) < (c : ℝ) ^ (q + 2) := pow_pos hcpos (q + 2)
      positivity
    have hC_nonneg : 0 ≤ C := by
      dsimp [C]
      have h2q : (0 : ℝ) ≤ (2 : ℝ) ^ q := by positivity
      linarith
    refine ⟨C, hC_nonneg, fun r => ?_⟩
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · have hzero : ∀ x : Fin 0 → ℕ,
          (recordCount (cyclicWalk (List.ofFn x)) 0 0 : ℝ≥0∞) ^ q = 0 := by
        intro x
        have hR0 : recordCount (cyclicWalk (List.ofFn x)) 0 0 = 0 := by
          unfold recordCount
          simp
        rw [hR0]
        have h0coe : ((0 : ℕ) : ℝ≥0∞) = 0 := Nat.cast_zero
        rw [h0coe]
        exact zero_pow (by omega)
      simp_rw [hzero]
      rw [lintegral_zero]
      exact bot_le
    · let P := Measure.pi fun _ : Fin r => μ.toMeasure
      let R : (Fin r → ℕ) → ℕ := fun x => recordCount (cyclicWalk (List.ofFn x)) 0 r
      let S : ℕ → ℝ≥0∞ := fun y => ENNReal.ofReal (powDiff q y) * P {x : Fin r → ℕ | y < R x}
      have hP_univ : P Set.univ = 1 := by
        dsimp [P]
        rw [Measure.pi_univ]
        simp [measure_univ]
      have hP_le_one : ∀ s : Set (Fin r → ℕ), P s ≤ 1 := by
        intro s
        rw [← hP_univ]
        exact measure_mono (Set.subset_univ s)
      have hId : ∫⁻ x, (recordCount (cyclicWalk (List.ofFn x)) 0 r : ℝ≥0∞) ^ q ∂P =
          ∑ y ∈ Finset.range r, S y := by
        simpa [P, R, S] using lintegral_recordCount_pow_eq_sum (μ := μ) q hq r
      let M : ℕ := ⌈√(r : ℝ)⌉₊
      have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hrpos
      have hM_le : M ≤ r := by
        dsimp [M]
        apply Nat.ceil_le.mpr
        rw [Real.sqrt_le_left hr0.le]
        nlinarith
      have hM_ge_one : 1 ≤ M := by
        have h1 : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := Real.one_le_sqrt.mpr hr1
        have h2 : (1 : ℝ) ≤ (M : ℝ) := by
          dsimp [M]
          exact le_trans h1 (Nat.le_ceil _)
        exact_mod_cast h2
      have hsqrt_pow : (Real.sqrt (r : ℝ)) ^ q = (r : ℝ) ^ ((q : ℝ) / 2) :=
        sqrt_pow_eq_rpow r q
      have hM_bound : (M : ℝ) ≤ 2 * Real.sqrt (r : ℝ) := by
        have hlt : (M : ℝ) < Real.sqrt (r : ℝ) + 1 := by
          dsimp [M]
          exact Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
        have h1le : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := Real.one_le_sqrt.mpr hr1
        linarith
      have hrpow_nonneg : (0 : ℝ) ≤ (r : ℝ) ^ ((q : ℝ) / 2) :=
        Real.rpow_nonneg (Nat.cast_nonneg r) _
      have hpart1 : ∑ y ∈ Finset.range M, S y ≤
          ENNReal.ofReal (Cexp + (2 : ℝ) ^ q * (r : ℝ) ^ ((q : ℝ) / 2)) := by
        have hterm : ∀ y ∈ Finset.range M, S y ≤
            ENNReal.ofReal (powDiff q y * (Real.exp (-(c * (y : ℝ))) + 1)) := by
          intro y hy
          have hset : {x : Fin r → ℕ | y < R x} = {x : Fin r → ℕ | y + 1 ≤ R x} := by
            ext x
            simp only [Set.mem_ofPred_eq, Nat.lt_iff_add_one_le]
          have hmeas1 : ENNReal.ofReal (powDiff q y) * P {x : Fin r → ℕ | y + 1 ≤ R x} ≤
              ENNReal.ofReal (powDiff q y) *
                (ENNReal.ofReal (Real.exp (-(c * (y : ℝ)))) + 1) := by
            have hsplit := hrec r y
            have hbound : P {x : Fin r → ℕ | y + 1 ≤ R x} ≤
                ENNReal.ofReal (Real.exp (-(c * (y : ℝ)))) + 1 := by
              calc
                P {x : Fin r → ℕ | y + 1 ≤ R x}
                    ≤ ENNReal.ofReal (Real.exp (-(c * (y : ℝ)))) +
                        P {x : Fin r → ℕ | ∃ k ≤ r,
                          c * (y : ℝ) ≤ (cyclicWalk (List.ofFn x) k : ℝ)} := hsplit
                _ ≤ ENNReal.ofReal (Real.exp (-(c * (y : ℝ)))) + 1 :=
                      add_le_add le_rfl (hP_le_one _)
            gcongr
          calc
            S y = ENNReal.ofReal (powDiff q y) * P {x : Fin r → ℕ | y + 1 ≤ R x} := by
              dsimp [S]; rw [hset]
            _ ≤ ENNReal.ofReal (powDiff q y) *
                  (ENNReal.ofReal (Real.exp (-(c * (y : ℝ)))) + 1) := hmeas1
            _ = ENNReal.ofReal (powDiff q y) *
                  ENNReal.ofReal (Real.exp (-(c * (y : ℝ))) + 1) := by
                rw [ENNReal.ofReal_add (Real.exp_nonneg _) zero_le_one, ENNReal.ofReal_one]
            _ = ENNReal.ofReal (powDiff q y * (Real.exp (-(c * (y : ℝ))) + 1)) := by
                rw [ENNReal.ofReal_mul (powDiff_nonneg q y)]
        have hsum := Finset.sum_le_sum hterm
        have hreal_sum : ∑ y ∈ Finset.range M, powDiff q y *
              (Real.exp (-(c * (y : ℝ))) + 1) =
            (∑ y ∈ Finset.range M, powDiff q y * Real.exp (-(c * (y : ℝ)))) +
              ∑ y ∈ Finset.range M, powDiff q y := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro y hy
          ring
        have h1 : ∑ y ∈ Finset.range M, powDiff q y * Real.exp (-(c * (y : ℝ))) ≤ Cexp := by
          dsimp [Cexp]
          exact sum_mul_exp_le_tsum q hq hcpos (Finset.range M)
        have h2 : ∑ y ∈ Finset.range M, powDiff q y = (M : ℝ) ^ q :=
          sum_range_powDiff q M hq
        have h3 : (M : ℝ) ^ q ≤ (2 : ℝ) ^ q * (r : ℝ) ^ ((q : ℝ) / 2) := by
          have hMnonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
          have hpow_le : (M : ℝ) ^ q ≤ (2 * Real.sqrt (r : ℝ)) ^ q :=
            pow_le_pow_left₀ hMnonneg hM_bound q
          have hmul : (2 * Real.sqrt (r : ℝ)) ^ q =
              (2 : ℝ) ^ q * (Real.sqrt (r : ℝ)) ^ q := by rw [mul_pow]
          rw [hmul, hsqrt_pow] at hpow_le
          exact hpow_le
        have hsum_real : ∑ y ∈ Finset.range M, powDiff q y *
              (Real.exp (-(c * (y : ℝ))) + 1) ≤
            Cexp + (2 : ℝ) ^ q * (r : ℝ) ^ ((q : ℝ) / 2) := by
          rw [hreal_sum, h2]
          linarith
        calc
          ∑ y ∈ Finset.range M, S y
              ≤ ∑ y ∈ Finset.range M,
                  ENNReal.ofReal (powDiff q y * (Real.exp (-(c * (y : ℝ))) + 1)) := hsum
          _ = ENNReal.ofReal (∑ y ∈ Finset.range M,
                  powDiff q y * (Real.exp (-(c * (y : ℝ))) + 1)) := by
                rw [ENNReal.ofReal_sum_of_nonneg]
                intro y hy
                exact mul_nonneg (powDiff_nonneg q y) (by positivity)
          _ ≤ ENNReal.ofReal (Cexp + (2 : ℝ) ^ q * (r : ℝ) ^ ((q : ℝ) / 2)) :=
                ENNReal.ofReal_le_ofReal hsum_real
      have hpart2 : ∑ k ∈ Finset.range (r - M), S (M + k) ≤
          ENNReal.ofReal (Cexp + Cmark * (r : ℝ) ^ ((q : ℝ) / 2)) := by
        have hterm : ∀ k ∈ Finset.range (r - M), S (M + k) ≤
            ENNReal.ofReal (powDiff q (M + k) *
              (Real.exp (-(c * ((M + k : ℕ) : ℝ))) +
                Cmax * (Real.sqrt (r : ℝ) / (c * ((M + k : ℕ) : ℝ))) ^ (q + 2))) := by
          intro k hk
          have hset : {x : Fin r → ℕ | M + k < R x} =
              {x : Fin r → ℕ | M + k + 1 ≤ R x} := by
            ext x
            simp only [Set.mem_ofPred_eq, Nat.lt_iff_add_one_le]
          have hy_ge : (1 : ℝ) ≤ ((M + k : ℕ) : ℝ) := by
            have : 1 ≤ M + k := le_trans hM_ge_one (Nat.le_add_right _ _)
            exact_mod_cast this
          have hposx : 0 < c * ((M + k : ℕ) : ℝ) := mul_pos hcpos (by linarith)
          have hsplit := hrec r (M + k)
          have hmax_app := hmax r (c * ((M + k : ℕ) : ℝ)) hposx
          have hbound : P {x : Fin r → ℕ | M + k + 1 ≤ R x} ≤
              ENNReal.ofReal (Real.exp (-(c * ((M + k : ℕ) : ℝ)))) +
                ENNReal.ofReal (Cmax *
                  (Real.sqrt (r : ℝ) / (c * ((M + k : ℕ) : ℝ))) ^ (q + 2)) := by
            have h1 : P {x : Fin r → ℕ | M + k + 1 ≤ R x} ≤
                ENNReal.ofReal (Real.exp (-(c * ((M + k : ℕ) : ℝ)))) +
                  P {x : Fin r → ℕ | ∃ j ≤ r,
                    c * ((M + k : ℕ) : ℝ) ≤ (cyclicWalk (List.ofFn x) j : ℝ)} := hsplit
            exact h1.trans (add_le_add le_rfl hmax_app)
          calc
            S (M + k) = ENNReal.ofReal (powDiff q (M + k)) *
                P {x : Fin r → ℕ | M + k + 1 ≤ R x} := by
              dsimp [S]; rw [hset]
            _ ≤ ENNReal.ofReal (powDiff q (M + k)) *
                (ENNReal.ofReal (Real.exp (-(c * ((M + k : ℕ) : ℝ)))) +
                  ENNReal.ofReal (Cmax *
                    (Real.sqrt (r : ℝ) / (c * ((M + k : ℕ) : ℝ))) ^ (q + 2))) := by
              gcongr
            _ = ENNReal.ofReal (powDiff q (M + k) *
                  (Real.exp (-(c * ((M + k : ℕ) : ℝ))) +
                    Cmax * (Real.sqrt (r : ℝ) / (c * ((M + k : ℕ) : ℝ))) ^ (q + 2))) := by
              rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity),
                ← ENNReal.ofReal_mul (powDiff_nonneg q (M + k))]
        have hsum := Finset.sum_le_sum hterm
        have hreal_sum : ∑ k ∈ Finset.range (r - M), powDiff q (M + k) *
              (Real.exp (-(c * ((M + k : ℕ) : ℝ))) +
                Cmax * (Real.sqrt (r : ℝ) / (c * ((M + k : ℕ) : ℝ))) ^ (q + 2)) =
            (∑ k ∈ Finset.range (r - M), powDiff q (M + k) *
                Real.exp (-(c * ((M + k : ℕ) : ℝ)))) +
              ∑ k ∈ Finset.range (r - M), powDiff q (M + k) * Cmax *
                (Real.sqrt (r : ℝ) / (c * ((M + k : ℕ) : ℝ))) ^ (q + 2) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k hk
          ring
        have hexp_part : ∑ k ∈ Finset.range (r - M), powDiff q (M + k) *
              Real.exp (-(c * ((M + k : ℕ) : ℝ))) ≤ Cexp := by
          let s : Finset ℕ := (Finset.range (r - M)).image (fun k => M + k)
          have hs : ∑ k ∈ Finset.range (r - M), powDiff q (M + k) *
                Real.exp (-(c * ((M + k : ℕ) : ℝ))) =
              ∑ y ∈ s, powDiff q y * Real.exp (-(c * (y : ℝ))) := by
            rw [Finset.sum_image]
            intro k1 _ k2 _ h
            simp only at h
            omega
          rw [hs]
          dsimp [Cexp]
          exact sum_mul_exp_le_tsum q hq hcpos s
        have hmark_part : ∑ k ∈ Finset.range (r - M), powDiff q (M + k) * Cmax *
              (Real.sqrt (r : ℝ) / (c * ((M + k : ℕ) : ℝ))) ^ (q + 2) ≤
            Cmark * (r : ℝ) ^ ((q : ℝ) / 2) := by
          have hterm2 : ∀ k ∈ Finset.range (r - M),
              powDiff q (M + k) * Cmax *
                (Real.sqrt (r : ℝ) / (c * ((M + k : ℕ) : ℝ))) ^ (q + 2) ≤
              Cmark * ((r : ℝ) ^ ((q : ℝ) / 2) * (r : ℝ)) *
                (1 / (((M + k : ℕ) : ℝ) ^ 3)) := by
            intro k hk
            let y : ℕ := M + k
            have hy1 : (1 : ℝ) ≤ y := by
              have h1 : 1 ≤ y := le_trans hM_ge_one (Nat.le_add_right _ _)
              exact_mod_cast h1
            have hy0 : (0 : ℝ) < y := by linarith
            have hpow_le : powDiff q y ≤ (q : ℝ) * (2 : ℝ) ^ (q - 1) * (y : ℝ) ^ (q - 1) := by
              have h1 := powDiff_le q y
              have hyplus : ((y + 1 : ℕ) : ℝ) ≤ 2 * (y : ℝ) := by
                push_cast
                linarith
              have h2 : ((y + 1 : ℕ) : ℝ) ^ (q - 1) ≤ (2 * (y : ℝ)) ^ (q - 1) :=
                pow_le_pow_left₀ (Nat.cast_nonneg (y + 1)) hyplus (q - 1)
              have h3 : (2 * (y : ℝ)) ^ (q - 1) = (2 : ℝ) ^ (q - 1) * (y : ℝ) ^ (q - 1) :=
                mul_pow _ _ _
              have hqcast : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
              calc
                powDiff q y ≤ (q : ℝ) * ((y + 1 : ℕ) : ℝ) ^ (q - 1) := h1
                _ ≤ (q : ℝ) * ((2 : ℝ) ^ (q - 1) * (y : ℝ) ^ (q - 1)) := by
                    rw [← h3]
                    exact mul_le_mul_of_nonneg_left h2 hqcast
                _ = (q : ℝ) * (2 : ℝ) ^ (q - 1) * (y : ℝ) ^ (q - 1) := by ring
            have hratio : (Real.sqrt (r : ℝ) / (c * (y : ℝ))) ^ (q + 2) =
                (Real.sqrt (r : ℝ)) ^ (q + 2) / ((c : ℝ) ^ (q + 2) * (y : ℝ) ^ (q + 2)) := by
              rw [div_pow, mul_pow]
            have hsqrt_q2 : (Real.sqrt (r : ℝ)) ^ (q + 2) =
                (r : ℝ) ^ ((q : ℝ) / 2) * (r : ℝ) := by
              have : (Real.sqrt (r : ℝ)) ^ (q + 2) =
                  (Real.sqrt (r : ℝ)) ^ q * (Real.sqrt (r : ℝ)) ^ 2 := by
                rw [pow_add]
              rw [this, hsqrt_pow]
              have hsq : (Real.sqrt (r : ℝ)) ^ 2 = (r : ℝ) := Real.sq_sqrt hr0.le
              rw [hsq]
            calc
              powDiff q y * Cmax * (Real.sqrt (r : ℝ) / (c * (y : ℝ))) ^ (q + 2)
                  ≤ ((q : ℝ) * (2 : ℝ) ^ (q - 1) * (y : ℝ) ^ (q - 1)) * Cmax *
                      (Real.sqrt (r : ℝ) / (c * (y : ℝ))) ^ (q + 2) := by
                    gcongr
              _ = ((q : ℝ) * (2 : ℝ) ^ (q - 1) * (y : ℝ) ^ (q - 1)) * Cmax *
                      ((r : ℝ) ^ ((q : ℝ) / 2) * (r : ℝ) /
                        ((c : ℝ) ^ (q + 2) * (y : ℝ) ^ (q + 2))) := by
                    rw [hratio, hsqrt_q2]
              _ = Cmark * ((r : ℝ) ^ ((q : ℝ) / 2) * (r : ℝ)) * (1 / (y : ℝ) ^ 3) := by
                    dsimp [Cmark]
                    field_simp [hcpos.ne', hy0.ne']
                    rw [mul_right_comm, ← pow_add, show q - 1 + 3 = q + 2 by omega]
                    ring
          have hsum2 := Finset.sum_le_sum hterm2
          have hfactor : ∑ k ∈ Finset.range (r - M),
                Cmark * ((r : ℝ) ^ ((q : ℝ) / 2) * (r : ℝ)) *
                  (1 / (((M + k : ℕ) : ℝ) ^ 3)) =
              Cmark * ((r : ℝ) ^ ((q : ℝ) / 2) * (r : ℝ)) *
                ∑ k ∈ Finset.range (r - M), (1 / (((M + k : ℕ) : ℝ) ^ 3)) := by
            rw [Finset.mul_sum]
          rw [hfactor] at hsum2
          have hcube := sum_range_inv_cube_ceil_sqrt_le (r := r) hrpos
          change ∑ k ∈ Finset.range (r - M),
              (1 : ℝ) / (((M + k : ℕ) : ℝ) ^ 3) ≤ 1 / (r : ℝ) at hcube
          calc
            ∑ k ∈ Finset.range (r - M), powDiff q (M + k) * Cmax *
                (Real.sqrt (r : ℝ) / (c * ((M + k : ℕ) : ℝ))) ^ (q + 2)
                ≤ Cmark * ((r : ℝ) ^ ((q : ℝ) / 2) * (r : ℝ)) *
                    ∑ k ∈ Finset.range (r - M), (1 / (((M + k : ℕ) : ℝ) ^ 3)) := hsum2
            _ ≤ Cmark * ((r : ℝ) ^ ((q : ℝ) / 2) * (r : ℝ)) * (1 / (r : ℝ)) := by
                  gcongr
            _ = Cmark * (r : ℝ) ^ ((q : ℝ) / 2) := by
                  field_simp [hr0.ne']
        have hsum_real : ∑ k ∈ Finset.range (r - M), powDiff q (M + k) *
              (Real.exp (-(c * ((M + k : ℕ) : ℝ))) +
                Cmax * (Real.sqrt (r : ℝ) / (c * ((M + k : ℕ) : ℝ))) ^ (q + 2)) ≤
            Cexp + Cmark * (r : ℝ) ^ ((q : ℝ) / 2) := by
          rw [hreal_sum]
          linarith
        calc
          ∑ k ∈ Finset.range (r - M), S (M + k)
              ≤ ∑ k ∈ Finset.range (r - M),
                  ENNReal.ofReal (powDiff q (M + k) *
                    (Real.exp (-(c * ((M + k : ℕ) : ℝ))) +
                      Cmax * (Real.sqrt (r : ℝ) / (c * ((M + k : ℕ) : ℝ))) ^ (q + 2))) :=
                hsum
          _ = ENNReal.ofReal (∑ k ∈ Finset.range (r - M), powDiff q (M + k) *
                  (Real.exp (-(c * ((M + k : ℕ) : ℝ))) +
                    Cmax * (Real.sqrt (r : ℝ) / (c * ((M + k : ℕ) : ℝ))) ^ (q + 2))) := by
                rw [ENNReal.ofReal_sum_of_nonneg]
                intro k hk
                exact mul_nonneg (powDiff_nonneg q (M + k)) (by positivity)
          _ ≤ ENNReal.ofReal (Cexp + Cmark * (r : ℝ) ^ ((q : ℝ) / 2)) :=
                ENNReal.ofReal_le_ofReal hsum_real
      have hcombine : ∑ y ∈ Finset.range r, S y =
          (∑ y ∈ Finset.range M, S y) + ∑ k ∈ Finset.range (r - M), S (M + k) := by
        have hr_eq : r = M + (r - M) := by omega
        conv_lhs => rw [hr_eq]
        rw [Finset.sum_range_add]
      rw [hId, hcombine]
      have htotal : (∑ y ∈ Finset.range M, S y) + ∑ k ∈ Finset.range (r - M), S (M + k) ≤
          ENNReal.ofReal (2 * Cexp + ((2 : ℝ) ^ q + Cmark) * (r : ℝ) ^ ((q : ℝ) / 2)) := by
        calc
          (∑ y ∈ Finset.range M, S y) + ∑ k ∈ Finset.range (r - M), S (M + k)
              ≤ ENNReal.ofReal (Cexp + (2 : ℝ) ^ q * (r : ℝ) ^ ((q : ℝ) / 2)) +
                ENNReal.ofReal (Cexp + Cmark * (r : ℝ) ^ ((q : ℝ) / 2)) :=
                add_le_add hpart1 hpart2
          _ = ENNReal.ofReal ((Cexp + (2 : ℝ) ^ q * (r : ℝ) ^ ((q : ℝ) / 2)) +
                (Cexp + Cmark * (r : ℝ) ^ ((q : ℝ) / 2))) := by
                rw [ENNReal.ofReal_add
                  (add_nonneg hCexp_nonneg (mul_nonneg (by positivity) hrpow_nonneg))
                  (add_nonneg hCexp_nonneg (mul_nonneg hCmark_nonneg hrpow_nonneg))]
          _ ≤ ENNReal.ofReal (2 * Cexp + ((2 : ℝ) ^ q + Cmark) * (r : ℝ) ^ ((q : ℝ) / 2)) := by
                apply ENNReal.ofReal_le_ofReal
                ring_nf
                linarith
      refine htotal.trans (ENNReal.ofReal_le_ofReal ?_)
      have hrpow_ge : (1 : ℝ) ≤ (r : ℝ) ^ ((q : ℝ) / 2) :=
        Real.one_le_rpow hr1 (by positivity)
      have hC_eq : 2 * Cexp + ((2 : ℝ) ^ q + Cmark) * (r : ℝ) ^ ((q : ℝ) / 2) ≤
          C * (r : ℝ) ^ ((q : ℝ) / 2) := by
        dsimp [C]
        have h2Cexp : 0 ≤ 2 * Cexp := by linarith
        have hcomb_nonneg : 0 ≤ (1 + 2 * Cexp) * ((r : ℝ) ^ ((q : ℝ) / 2) - 1) := by positivity
        nlinarith [hrpow_ge, h2Cexp, hcomb_nonneg]
      exact hC_eq

private lemma measure_iUnion_finset_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (t : ι → Set α) :
    μ (⋃ i ∈ s, t i) ≤ ∑ i ∈ s, μ (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      calc
        μ (t a ∪ ⋃ i ∈ s, t i) ≤ μ (t a) + μ (⋃ i ∈ s, t i) := measure_union_le _ _
        _ ≤ μ (t a) + ∑ i ∈ s, μ (t i) := add_le_add le_rfl ih

private lemma pow_two_rpow (r : ℕ) (β : ℝ) :
    ((2 : ℝ) ^ r) ^ β = ((2 : ℝ) ^ β) ^ r := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ β) r,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [mul_comm β (r : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

private lemma sum_range_pow_two_rpow_le {β : ℝ} (hβ : 0 < β) {R N : ℕ}
    (hRN : 2 ^ R ≤ N) :
    ∑ r ∈ Finset.range R, ((2 : ℝ) ^ r) ^ β ≤ (N : ℝ) ^ β / ((2 : ℝ) ^ β - 1) := by
  let X : ℝ := (2 : ℝ) ^ β
  have hX1 : 1 < X := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hβ
  have hXne : X ≠ 1 := ne_of_gt hX1
  have hXpos : 0 < X - 1 := by linarith
  have hsum : ∑ r ∈ Finset.range R, ((2 : ℝ) ^ r) ^ β = ∑ r ∈ Finset.range R, X ^ r := by
    apply Finset.sum_congr rfl
    intro r hr
    exact pow_two_rpow r β
  rw [hsum, geom_sum_eq hXne R]
  have hXR : X ^ R = ((2 : ℝ) ^ R) ^ β := (pow_two_rpow R β).symm
  have hXR_le : X ^ R ≤ (N : ℝ) ^ β := by
    rw [hXR]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hRN) hβ.le
  have hnum : X ^ R - 1 ≤ X ^ R := by linarith
  calc
    (X ^ R - 1) / (X - 1) ≤ X ^ R / (X - 1) := by
      exact div_le_div_of_nonneg_right hnum hXpos.le
    _ ≤ (N : ℝ) ^ β / (X - 1) := by
      exact div_le_div_of_nonneg_right hXR_le hXpos.le
    _ = (N : ℝ) ^ β / ((2 : ℝ) ^ β - 1) := rfl

private lemma rpow_inv_natCast_pow {D : ℝ} (hD : 0 ≤ D) {q : ℕ} (hq : 0 < q) :
    (D ^ (1 / (q : ℝ))) ^ q = D := by
  rw [← Real.rpow_natCast (D ^ (1 / (q : ℝ))) q, ← Real.rpow_mul hD]
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [one_div, inv_mul_cancel₀ hq0, Real.rpow_one]

private lemma rval_mul_count_eq {N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {cst B α : ℝ} (hB : 0 < B) (q : ℕ) :
    (2 * (N : ℝ) / (L : ℝ)) * (cst * (L : ℝ) ^ ((q : ℝ) / 2) /
        ((B * (N : ℝ) ^ (1 / 2 - α) * (L : ℝ) ^ α) ^ q)) =
      2 * (cst / B ^ q) * (((L : ℝ) ^ ((q : ℝ) * (1 / 2 - α) - 1)) /
        ((N : ℝ) ^ ((q : ℝ) * (1 / 2 - α) - 1))) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hBq : (0 : ℝ) < B ^ q := pow_pos hB q
  -- rewrite the power of the denominator
  have hden : (B * (N : ℝ) ^ (1 / 2 - α) * (L : ℝ) ^ α) ^ q =
      B ^ q * (N : ℝ) ^ ((1 / 2 - α) * (q : ℝ)) *
        (L : ℝ) ^ (α * (q : ℝ)) := by
    rw [mul_pow, mul_pow]
    congr 1
    · rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 - α)) q,
        ← Real.rpow_mul hN0.le]
    · rw [← Real.rpow_natCast ((L : ℝ) ^ α) q, ← Real.rpow_mul hL0.le]
  have hexp1 : (q : ℝ) / 2 - α * (q : ℝ) = (q : ℝ) * (1 / 2 - α) := by ring
  have hLpow : (L : ℝ) ^ ((q : ℝ) / 2) / (L : ℝ) ^ (α * (q : ℝ)) =
      (L : ℝ) ^ ((q : ℝ) * (1 / 2 - α)) := by
    rw [← Real.rpow_sub hL0, hexp1]
  have hLsub : (L : ℝ) ^ ((q : ℝ) * (1 / 2 - α)) / (L : ℝ) =
      (L : ℝ) ^ ((q : ℝ) * (1 / 2 - α) - 1) := by
    rw [Real.rpow_sub hL0 ((q : ℝ) * (1 / 2 - α)) 1, Real.rpow_one]
  have hNsub : (N : ℝ) ^ ((q : ℝ) * (1 / 2 - α)) / (N : ℝ) =
      (N : ℝ) ^ ((q : ℝ) * (1 / 2 - α) - 1) := by
    rw [Real.rpow_sub hN0 ((q : ℝ) * (1 / 2 - α)) 1, Real.rpow_one]
  calc
    (2 * (N : ℝ) / (L : ℝ)) * (cst * (L : ℝ) ^ ((q : ℝ) / 2) /
        ((B * (N : ℝ) ^ (1 / 2 - α) * (L : ℝ) ^ α) ^ q))
        = (2 * (N : ℝ) / (L : ℝ)) * (cst * (L : ℝ) ^ ((q : ℝ) * (1 / 2 - α)) /
            (B ^ q * (N : ℝ) ^ ((1 / 2 - α) * (q : ℝ)))) := by
          rw [hden, ← hLpow]
          have hLne : (L : ℝ) ≠ 0 := hL0.ne'
          have hBqne : B ^ q ≠ 0 := hBq.ne'
          have hNne : (N : ℝ) ≠ 0 := hN0.ne'
          have hLp : (L : ℝ) ^ (α * (q : ℝ)) ≠ 0 :=
            (Real.rpow_pos_of_pos hL0 _).ne'
          field_simp [hLne, hBqne, hNne, hLp]
    _ = 2 * (cst / B ^ q) *
          (((L : ℝ) ^ ((q : ℝ) * (1 / 2 - α)) / (L : ℝ)) /
            ((N : ℝ) ^ ((q : ℝ) * (1 / 2 - α)) / (N : ℝ))) := by
          have hLne : (L : ℝ) ≠ 0 := hL0.ne'
          have hBqne : B ^ q ≠ 0 := hBq.ne'
          have hNne : (N : ℝ) ≠ 0 := hN0.ne'
          field_simp [hLne, hBqne, hNne]
    _ = 2 * (cst / B ^ q) *
          (((L : ℝ) ^ ((q : ℝ) * (1 / 2 - α) - 1)) /
            ((N : ℝ) ^ ((q : ℝ) * (1 / 2 - α) - 1))) := by
          rw [hLsub, hNsub]

end BrownianMap

namespace BrownianMap

private lemma measure_lt_pow_mul_le {N : ℕ} {μ : PMF ℕ} {s : Set (Fin N → ℕ)}
    (hs : MeasurableSet s) {f : (Fin N → ℕ) → ℕ} {q : ℕ} {lam : ℝ}
    (hlam : 0 < lam) :
    (Measure.pi fun _ : Fin N => μ.toMeasure) (s ∩ {x | lam < (f x : ℝ)}) *
        ENNReal.ofReal (lam ^ q) ≤
      ∫⁻ x in s, (f x : ℝ≥0∞) ^ q ∂(Measure.pi fun _ : Fin N => μ.toMeasure) := by
  let P := Measure.pi fun _ : Fin N => μ.toMeasure
  let A : Set (Fin N → ℕ) := s ∩ {x | lam < (f x : ℝ)}
  have hAmeas : MeasurableSet A := hs.inter MeasurableSet.of_discrete
  have h1 : ∫⁻ x, A.indicator (fun _ => ENNReal.ofReal (lam ^ q)) x ∂P =
      ENNReal.ofReal (lam ^ q) * P A := by
    rw [lintegral_indicator hAmeas, setLIntegral_const, mul_comm]
  have h2 : ∫⁻ x, A.indicator (fun _ => ENNReal.ofReal (lam ^ q)) x ∂P ≤
      ∫⁻ x, s.indicator (fun x => (f x : ℝ≥0∞) ^ q) x ∂P := by
    apply lintegral_mono
    intro x
    by_cases hxA : x ∈ A
    · rw [Set.indicator_of_mem hxA, Set.indicator_of_mem hxA.1]
      have hxlt : lam < (f x : ℝ) := hxA.2
      have hle : ENNReal.ofReal lam ≤ (f x : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_natCast (f x)]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hxlt)
      have hpow : ENNReal.ofReal (lam ^ q) = (ENNReal.ofReal lam) ^ q :=
        ENNReal.ofReal_pow hlam.le q
      rw [hpow]
      exact pow_le_pow_left₀ zero_le hle q
    · rw [Set.indicator_of_notMem hxA]
      exact zero_le
  rw [lintegral_indicator hs] at h2
  calc
    P A * ENNReal.ofReal (lam ^ q) = ENNReal.ofReal (lam ^ q) * P A := mul_comm _ _
    _ = ∫⁻ x, A.indicator (fun _ => ENNReal.ofReal (lam ^ q)) x ∂P := h1.symm
    _ ≤ ∫⁻ x in s, (f x : ℝ≥0∞) ^ q ∂P := h2


/-- The dyadic bound holds for the bridge outside a small event. -/
theorem IsRegularOffspring.exists_dyadicBound_bridge {μ : PMF ℕ} (h : IsRegularOffspring μ)
    {α : ℝ} (hα : 0 < α) (hα' : α < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ B > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      (Measure.pi fun _ : Fin N => μ.toMeasure) {x | x ∈ bridgeSet N ∧
          ¬ DyadicBound (cyclicWalk (List.ofFn x)) N α (B * (N : ℝ) ^ (1 / 2 - α))} ≤
        ENNReal.ofReal (η * walkProb μ N (-1)) := by
  classical
  let δ : ℝ := 1 / 2 - α
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨q, hqgt⟩ := exists_nat_gt (1 / δ)
  have hqδ : 1 < (q : ℝ) * δ := by
    have h1 : (1 / δ) * δ = 1 := by field_simp [hδ.ne']
    nlinarith [hqgt, hδ]
  have hq1 : 1 ≤ q := by
    by_contra hlt
    have hq0 : q = 0 := by omega
    subst hq0
    exact absurd hqδ (by norm_num)
  let β : ℝ := (q : ℝ) * δ - 1
  have hβ : 0 < β := by dsimp [β]; linarith
  obtain ⟨Cwin, hCwin, hwin⟩ := h.exists_lintegral_window_le
  obtain ⟨Cq, hCq, hlin⟩ := h.exists_lintegral_recordCount_le q
  have h2β : 1 < (2 : ℝ) ^ β := Real.one_lt_rpow (by norm_num) hβ
  have hden2 : 0 < (2 : ℝ) ^ β - 1 := by linarith
  let D : ℝ := 2 * Cwin * Cq / (η * ((2 : ℝ) ^ β - 1))
  have hD_nonneg : 0 ≤ D := by
    dsimp [D]
    have hCwinCq : 0 ≤ Cwin * Cq := mul_nonneg hCwin hCq
    positivity
  let B : ℝ := max 1 (D ^ (1 / (q : ℝ)))
  have hB_pos : 0 < B := by
    dsimp [B]
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB_pow_ge : D ≤ B ^ q := by
    have hDpow : (D ^ (1 / (q : ℝ))) ^ q = D := rpow_inv_natCast_pow hD_nonneg (by omega)
    have hle : (D ^ (1 / (q : ℝ))) ≤ B := le_max_right _ _
    have hpow_le : (D ^ (1 / (q : ℝ))) ^ q ≤ B ^ q :=
      pow_le_pow_left₀ (Real.rpow_nonneg hD_nonneg _) hle q
    rwa [hDpow] at hpow_le
  refine ⟨B, hB_pos, fun N hN => ?_⟩
  let P := Measure.pi fun _ : Fin N => μ.toMeasure
  let W : (Fin N → ℕ) → (ℕ → ℤ) := fun x => cyclicWalk (List.ofFn x)
  let bd : ℝ := B * (N : ℝ) ^ (1 / 2 - α)
  let Aset : Set (Fin N → ℕ) :=
    {x | x ∈ bridgeSet N ∧ ¬ DyadicBound (W x) N α bd}
  have htarget : Aset = {x | x ∈ bridgeSet N ∧
      ¬ DyadicBound (cyclicWalk (List.ofFn x)) N α (B * (N : ℝ) ^ (1 / 2 - α))} := rfl
  rw [← htarget]
  by_cases hN1 : N = 1
  · have hAempty : Aset = ∅ := by
      ext x
      simp only [Aset, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hx hnot
      apply hnot
      intro r a hr ha
      have h2 : 2 ≤ 2 ^ (r + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [hAempty, measure_empty]
    exact bot_le
  · have hN2 : 2 ≤ N := by omega
    have hNpos : 0 < N := by omega
    have hrposN : (0 : ℝ) < N := by exact_mod_cast hNpos
    let R : ℕ := Nat.log 2 N
    have h2R_le : 2 ^ R ≤ N := Nat.pow_log_le_self 2 (by omega)
    let A : ℕ → ℕ → Set (Fin N → ℕ) := fun r a =>
      {x : Fin N → ℕ | x ∈ bridgeSet N ∧
        bd * ((2 : ℝ) ^ r) ^ α <
          (recordCount (W x) (a * 2 ^ r) ((a + 1) * 2 ^ r) : ℝ)}
    have hsub : Aset ⊆ ⋃ r ∈ Finset.range R,
        ⋃ a ∈ Finset.range (2 * N / 2 ^ r), A r a := by
      intro x hx
      have hx2 := hx.2
      unfold DyadicBound at hx2
      push Not at hx2
      obtain ⟨r, a, hrN, haN, hgt⟩ := hx2
      have hrlt : r < R := by
        have hle : r + 1 ≤ R := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hrN
        omega
      have halt : a < 2 * N / 2 ^ r := by
        have hpowpos : 0 < 2 ^ r := pow_pos (by norm_num) r
        have hle : a + 1 ≤ 2 * N / 2 ^ r := by
          rw [Nat.le_div_iff_mul_le hpowpos]
          exact haN
        exact Nat.lt_of_succ_le hle
      simp only [Set.mem_iUnion, Finset.mem_range]
      exact ⟨r, hrlt, a, halt, hx.1, hgt⟩
    have hmeas_bridge : MeasurableSet (bridgeSet N) := MeasurableSet.of_discrete
    let cst : ℝ := Cwin * Cq * walkProb μ N (-1)
    have hcst_nonneg : 0 ≤ cst := by
      dsimp [cst]
      exact mul_nonneg (mul_nonneg hCwin hCq) (Scalar.walkProb_nonneg μ _ _)
    have hwalk_nonneg : 0 ≤ walkProb μ N (-1) := Scalar.walkProb_nonneg μ _ _
    have hinner : ∀ r ∈ Finset.range R,
        ∑ a ∈ Finset.range (2 * N / 2 ^ r), P (A r a) ≤
          ENNReal.ofReal (2 * (cst / B ^ q) *
            (((2 : ℝ) ^ r) ^ β / (N : ℝ) ^ β)) := by
      intro r hr
      have hrlt : r < R := Finset.mem_range.mp hr
      let L : ℕ := 2 ^ r
      have hLpos : 0 < L := pow_pos (by norm_num) r
      have hL_ge_one : (1 : ℝ) ≤ L := by
        have h1 : 1 ≤ L := by
          dsimp [L]
          exact Nat.succ_le_of_lt (pow_pos (by norm_num) r)
        exact_mod_cast h1
      have hL2N : 2 * L ≤ N := by
        have hpow : 2 ^ (r + 1) ≤ 2 ^ R :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ (r + 1) = 2 * L := by
          dsimp [L]; rw [pow_succ]; ring
        omega
      have hA_bounds : ∀ a ∈ Finset.range (2 * N / L),
          P (A r a) ≤ ENNReal.ofReal (cst * (L : ℝ) ^ ((q : ℝ) / 2) /
            ((bd * (L : ℝ) ^ α) ^ q)) := by
        intro a ha
        -- integral bound
        let G : List ℕ → ℝ≥0∞ := fun l => (recordCount (cyclicWalk l) 0 L : ℝ≥0∞) ^ q
        have hwin_app := hwin N L (a * L) (by simpa [L] using hL2N) G
        have hcongr : ∫⁻ x in bridgeSet N,
            (recordCount (W x) (a * L) ((a + 1) * L) : ℝ≥0∞) ^ q ∂P =
            ∫⁻ x in bridgeSet N, G (cyclicWindow (List.ofFn x) (a * L) L) ∂P := by
          apply lintegral_congr
          intro x
          have hrc := recordCount_cyclicWalk (List.ofFn x) (a * L) L
          have hsum : a * L + L = (a + 1) * L := by ring
          dsimp [G, W]
          rw [← hsum, hrc]
        have hint : ∫⁻ x in bridgeSet N,
            (recordCount (W x) (a * L) ((a + 1) * L) : ℝ≥0∞) ^ q ∂P ≤
            ENNReal.ofReal (cst * (L : ℝ) ^ ((q : ℝ) / 2)) := by
          rw [hcongr]
          calc
            ∫⁻ x in bridgeSet N, G (cyclicWindow (List.ofFn x) (a * L) L) ∂P
                ≤ ENNReal.ofReal (Cwin * walkProb μ N (-1)) *
                    ∫⁻ y, G (List.ofFn y) ∂(Measure.pi fun _ : Fin L => μ.toMeasure) :=
                  hwin_app
            _ ≤ ENNReal.ofReal (Cwin * walkProb μ N (-1)) *
                  ENNReal.ofReal (Cq * (L : ℝ) ^ ((q : ℝ) / 2)) := by
                  gcongr
                  simpa [G] using hlin L
            _ = ENNReal.ofReal (Cwin * Cq * walkProb μ N (-1) * (L : ℝ) ^ ((q : ℝ) / 2)) := by
                  rw [← ENNReal.ofReal_mul
                    (mul_nonneg hCwin (Scalar.walkProb_nonneg μ _ _))]
                  congr 1
                  ring
            _ = ENNReal.ofReal (cst * (L : ℝ) ^ ((q : ℝ) / 2)) := by
                  dsimp [cst]
        have hbd_pos : 0 < bd := by
          dsimp [bd]
          exact mul_pos hB_pos (Real.rpow_pos_of_pos hrposN _)
        have hlam_pos : 0 < bd * (L : ℝ) ^ α :=
          mul_pos hbd_pos (Real.rpow_pos_of_pos (by linarith) α)
        have hmark := measure_lt_pow_mul_le (μ := μ) (s := bridgeSet N) hmeas_bridge
          (f := fun x => recordCount (W x) (a * L) ((a + 1) * L)) (q := q) hlam_pos
        have hAeq : A r a = bridgeSet N ∩
            {x : Fin N → ℕ | bd * (L : ℝ) ^ α <
              (recordCount (W x) (a * L) ((a + 1) * L) : ℝ)} := by
          ext x
          simp [A, L]
        rw [← hAeq] at hmark
        have hprod := hmark.trans hint
        have hlamq_pos : 0 < (bd * (L : ℝ) ^ α) ^ q := pow_pos hlam_pos q
        have hne0 : ENNReal.ofReal ((bd * (L : ℝ) ^ α) ^ q) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr hlamq_pos).ne'
        have hnetop : ENNReal.ofReal ((bd * (L : ℝ) ^ α) ^ q) ≠ ⊤ :=
          ENNReal.ofReal_ne_top
        rw [← ENNReal.mul_le_mul_iff_left hne0 hnetop]
        calc
          P (A r a) * ENNReal.ofReal ((bd * (L : ℝ) ^ α) ^ q)
              ≤ ENNReal.ofReal (cst * (L : ℝ) ^ ((q : ℝ) / 2)) := hprod
          _ = ENNReal.ofReal (cst * (L : ℝ) ^ ((q : ℝ) / 2) /
                ((bd * (L : ℝ) ^ α) ^ q)) *
                ENNReal.ofReal ((bd * (L : ℝ) ^ α) ^ q) := by
              rw [← ENNReal.ofReal_mul]
              · congr 1
                field_simp [hlamq_pos.ne']
              · exact div_nonneg (mul_nonneg hcst_nonneg
                  (Real.rpow_nonneg (Nat.cast_nonneg L) _)) hlamq_pos.le
      have hsum_a : ∑ a ∈ Finset.range (2 * N / L), P (A r a) ≤
          ENNReal.ofReal ((2 * (N : ℝ) / (L : ℝ)) *
            (cst * (L : ℝ) ^ ((q : ℝ) / 2) / ((bd * (L : ℝ) ^ α) ^ q))) := by
        calc
          ∑ a ∈ Finset.range (2 * N / L), P (A r a)
              ≤ ∑ a ∈ Finset.range (2 * N / L),
                  ENNReal.ofReal (cst * (L : ℝ) ^ ((q : ℝ) / 2) /
                    ((bd * (L : ℝ) ^ α) ^ q)) :=
                Finset.sum_le_sum hA_bounds
          _ = ((2 * N / L : ℕ) : ℝ≥0∞) *
                ENNReal.ofReal (cst * (L : ℝ) ^ ((q : ℝ) / 2) /
                  ((bd * (L : ℝ) ^ α) ^ q)) := by
                simp [Finset.sum_const, nsmul_eq_mul]
          _ = ENNReal.ofReal (((2 * N / L : ℕ) : ℝ) *
                (cst * (L : ℝ) ^ ((q : ℝ) / 2) / ((bd * (L : ℝ) ^ α) ^ q))) := by
                rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          _ ≤ ENNReal.ofReal ((2 * (N : ℝ) / (L : ℝ)) *
                (cst * (L : ℝ) ^ ((q : ℝ) / 2) / ((bd * (L : ℝ) ^ α) ^ q))) := by
                apply ENNReal.ofReal_le_ofReal
                have hnonneg : 0 ≤ cst * (L : ℝ) ^ ((q : ℝ) / 2) /
                    ((bd * (L : ℝ) ^ α) ^ q) := by
                  apply div_nonneg
                  · exact mul_nonneg hcst_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) _)
                  · exact pow_nonneg (by positivity) q
                gcongr
                have hle := Nat.cast_div_le (α := ℝ) (m := 2 * N) (n := L)
                simpa using hle
      refine hsum_a.trans (ENNReal.ofReal_le_ofReal ?_)
      have heq := rval_mul_count_eq (N := N) (L := L) hNpos hLpos
        (cst := cst) (B := B) (α := α) hB_pos q
      have hbd_eq : bd = B * (N : ℝ) ^ (1 / 2 - α) := rfl
      rw [hbd_eq]
      -- heq is an equality, replace β
      have hβdef : β = (q : ℝ) * (1 / 2 - α) - 1 := by dsimp [β, δ]
      rw [hβdef]
      simpa [L] using le_of_eq heq
    have hsum_r : ∑ r ∈ Finset.range R,
        ∑ a ∈ Finset.range (2 * N / 2 ^ r), P (A r a) ≤
        ENNReal.ofReal (2 * (cst / B ^ q) / ((2 : ℝ) ^ β - 1)) := by
      calc
        ∑ r ∈ Finset.range R, ∑ a ∈ Finset.range (2 * N / 2 ^ r), P (A r a)
            ≤ ∑ r ∈ Finset.range R, ENNReal.ofReal (2 * (cst / B ^ q) *
                (((2 : ℝ) ^ r) ^ β / (N : ℝ) ^ β)) :=
              Finset.sum_le_sum hinner
        _ = ENNReal.ofReal (∑ r ∈ Finset.range R, 2 * (cst / B ^ q) *
                (((2 : ℝ) ^ r) ^ β / (N : ℝ) ^ β)) := by
              rw [ENNReal.ofReal_sum_of_nonneg]
              intro r hr
              have hBqne : 0 ≤ cst / B ^ q := div_nonneg hcst_nonneg (pow_nonneg hB_pos.le q)
              positivity
        _ ≤ ENNReal.ofReal (2 * (cst / B ^ q) / ((2 : ℝ) ^ β - 1)) := by
              apply ENNReal.ofReal_le_ofReal
              have hNposβ : (0 : ℝ) < (N : ℝ) ^ β := Real.rpow_pos_of_pos hrposN β
              have hsum_le := sum_range_pow_two_rpow_le hβ h2R_le
              have hfactor : ∑ r ∈ Finset.range R, 2 * (cst / B ^ q) *
                    (((2 : ℝ) ^ r) ^ β / (N : ℝ) ^ β) =
                  (2 * (cst / B ^ q) / (N : ℝ) ^ β) *
                    ∑ r ∈ Finset.range R, ((2 : ℝ) ^ r) ^ β := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro r hr
                ring
              rw [hfactor]
              calc
                (2 * (cst / B ^ q) / (N : ℝ) ^ β) *
                      ∑ r ∈ Finset.range R, ((2 : ℝ) ^ r) ^ β
                    ≤ (2 * (cst / B ^ q) / (N : ℝ) ^ β) *
                        ((N : ℝ) ^ β / ((2 : ℝ) ^ β - 1)) := by
                      gcongr
                _ = 2 * (cst / B ^ q) / ((2 : ℝ) ^ β - 1) := by
                      field_simp [hNposβ.ne', hden2.ne']
    calc
      P Aset
          ≤ ∑ r ∈ Finset.range R, ∑ a ∈ Finset.range (2 * N / 2 ^ r), P (A r a) := by
            calc
              P Aset ≤ P (⋃ r ∈ Finset.range R,
                  ⋃ a ∈ Finset.range (2 * N / 2 ^ r), A r a) := measure_mono hsub
              _ ≤ ∑ r ∈ Finset.range R,
                    P (⋃ a ∈ Finset.range (2 * N / 2 ^ r), A r a) :=
                  measure_iUnion_finset_le _ _
              _ ≤ ∑ r ∈ Finset.range R,
                    ∑ a ∈ Finset.range (2 * N / 2 ^ r), P (A r a) := by
                  apply Finset.sum_le_sum
                  intro r hr
                  exact measure_iUnion_finset_le _ _
      _ ≤ ENNReal.ofReal (2 * (cst / B ^ q) / ((2 : ℝ) ^ β - 1)) := hsum_r
      _ ≤ ENNReal.ofReal (η * walkProb μ N (-1)) := by
            apply ENNReal.ofReal_le_ofReal
            have hBq_pos : 0 < B ^ q := pow_pos hB_pos q
            have hcst_eq : cst = Cwin * Cq * walkProb μ N (-1) := rfl
            have hineq : 2 * (cst / B ^ q) / ((2 : ℝ) ^ β - 1) ≤
                η * walkProb μ N (-1) := by
              rw [hcst_eq, div_le_iff₀ hden2, ← mul_div_assoc, div_le_iff₀ hBq_pos]
              have hDmul : D * (η * ((2 : ℝ) ^ β - 1)) = 2 * Cwin * Cq := by
                dsimp [D]
                field_simp [hη.ne', hden2.ne']
              have hBq_mul : 2 * Cwin * Cq ≤ B ^ q * (η * ((2 : ℝ) ^ β - 1)) := by
                rw [← hDmul]
                exact mul_le_mul_of_nonneg_right hB_pow_ge (mul_nonneg hη.le hden2.le)
              have hfinal : 2 * (Cwin * Cq * walkProb μ N (-1)) ≤
                  η * walkProb μ N (-1) * ((2 : ℝ) ^ β - 1) * B ^ q := by
                have := mul_le_mul_of_nonneg_right hBq_mul hwalk_nonneg
                nlinarith [this]
              linarith [hfinal]
            exact hineq


private lemma cyclicWalk_rotate_add (l : List ℕ) (s k : ℕ) :
    cyclicWalk (l.rotate s) k = cyclicWalk l (s + k) - cyclicWalk l s := by
  classical
  let step : List ℕ → ℕ → ℤ := fun L i => ((L.getD (i % L.length) 0 : ℤ) - 1)
  have hstep : ∀ i : ℕ, step (l.rotate s) i = step l (s + i) := by
    intro i
    dsimp [step]
    by_cases hlen : l.length = 0
    · have hl0 : l = [] := List.eq_nil_of_length_eq_zero hlen
      subst hl0
      simp
    · have hpos : 0 < l.length := Nat.pos_of_ne_zero hlen
      have hpos' : 0 < (l.rotate s).length := by rwa [List.length_rotate]
      have hlt : i % (l.rotate s).length < (l.rotate s).length := Nat.mod_lt i hpos'
      have hlt2 : (i % (l.rotate s).length + s) % l.length < l.length :=
        Nat.mod_lt _ hpos
      have hL : (l.rotate s).getD (i % (l.rotate s).length) 0 =
          l.getD ((i % (l.rotate s).length + s) % l.length) 0 := by
        rw [List.getD_eq_getElem (l.rotate s) 0 hlt, List.getElem_rotate,
          List.getD_eq_getElem l 0 hlt2]
      have hidx1 : (i % (l.rotate s).length + s) % l.length =
          (i % l.length + s) % l.length := by
        rw [List.length_rotate]
      have hidx : (i % l.length + s) % l.length = (s + i) % l.length := by
        rw [Nat.mod_add_mod, add_comm i s]
      rw [hL, hidx1, hidx]
  have hmain : ∑ i ∈ Finset.range k, step (l.rotate s) i =
      ∑ i ∈ Finset.range k, step l (s + i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hstep i
  unfold cyclicWalk
  change ∑ i ∈ Finset.range k, step (l.rotate s) i =
    (∑ j ∈ Finset.range (s + k), step l j) - ∑ j ∈ Finset.range s, step l j
  rw [hmain]
  have hsplit : ∑ j ∈ Finset.range (s + k), step l j =
      ∑ j ∈ Finset.range s, step l j + ∑ i ∈ Finset.range k, step l (s + i) :=
    Finset.sum_range_add (step l) s k
  rw [hsplit]
  ring

private lemma recordCount_rotate (l : List ℕ) (s i j : ℕ) :
    recordCount (cyclicWalk (l.rotate s)) i j =
      recordCount (cyclicWalk l) (s + i) (s + j) := by
  let W := cyclicWalk l
  have h1 : recordCount (cyclicWalk (l.rotate s)) i j =
      recordCount (fun m => W (s + m) + (-(W s))) i j := by
    apply recordCount_congr
    intro k hik hkj
    dsimp [W]
    rw [cyclicWalk_rotate_add]
    ring
  rw [h1, recordCount_add_const, recordCount_shift W s i j]

private lemma list_sum_eq_sum_range (l : List ℕ) :
    (∑ i ∈ Finset.range l.length, l.getD i 0) = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.sum_cons]
      rw [ih]
      ring

private lemma cyclicWalk_add_length (l : List ℕ) (k : ℕ) :
    cyclicWalk l (l.length + k) = cyclicWalk l l.length + cyclicWalk l k := by
  unfold cyclicWalk
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hmod : (l.length + i) % l.length = i % l.length := by
    rw [Nat.add_comm, Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]
  rw [hmod]

private lemma cyclicWalk_degrees_length (t : PlaneTree) :
    cyclicWalk t.degrees t.size = -1 := by
  unfold cyclicWalk
  have hlen : t.degrees.length = t.size := length_degrees t
  have hget : ∀ i ∈ Finset.range t.size,
      t.degrees.getD (i % t.degrees.length) 0 = t.degrees.getD i 0 := by
    intro i hi
    have hi' : i < t.degrees.length := by rw [hlen]; exact Finset.mem_range.mp hi
    rw [Nat.mod_eq_of_lt hi']
  have hsum : ∑ i ∈ Finset.range t.size,
      ((t.degrees.getD (i % t.degrees.length) 0 : ℤ) - 1) =
      ∑ i ∈ Finset.range t.size, ((t.degrees.getD i 0 : ℤ) - 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hget i hi]
  rw [hsum]
  have h1 : ∑ i ∈ Finset.range t.size, ((t.degrees.getD i 0 : ℤ) - 1) =
      (∑ i ∈ Finset.range t.size, (t.degrees.getD i 0 : ℤ)) - (t.size : ℤ) := by
    rw [Finset.sum_sub_distrib]
    simp
  rw [h1]
  have h2 : ∑ i ∈ Finset.range t.size, t.degrees.getD i 0 = t.degrees.sum := by
    rw [← hlen]
    exact list_sum_eq_sum_range t.degrees
  have h3 : t.degrees.sum + 1 = t.size := sum_degrees_add_one t
  have h4 : (∑ i ∈ Finset.range t.size, (t.degrees.getD i 0 : ℤ)) = (t.degrees.sum : ℤ) := by
    rw [← h2]
    push_cast
    rfl
  rw [h4]
  omega

private lemma cyclicWalk_degrees_periodic (t : PlaneTree) (k : ℕ) :
    cyclicWalk t.degrees (t.size + k) = cyclicWalk t.degrees k - 1 := by
  have hlen : t.degrees.length = t.size := length_degrees t
  have h := cyclicWalk_add_length t.degrees k
  rw [hlen] at h
  rw [h, cyclicWalk_degrees_length]
  ring

private lemma recordCount_degrees_add_size (t : PlaneTree) (i j : ℕ) :
    recordCount (cyclicWalk t.degrees) (t.size + i) (t.size + j) =
      recordCount (cyclicWalk t.degrees) i j := by
  let W := cyclicWalk t.degrees
  have h1 : recordCount W (t.size + i) (t.size + j) =
      recordCount (fun m => W (t.size + m)) i j :=
    (recordCount_shift W t.size i j).symm
  rw [h1]
  have h2 : recordCount (fun m => W (t.size + m)) i j =
      recordCount (fun m => W m + (-1)) i j := by
    apply recordCount_congr
    intro k hik hkj
    exact cyclicWalk_degrees_periodic t k
  rw [h2, recordCount_add_const]

private lemma forall_rotate_iff (l : List ℕ) (m : ℕ) (P : List ℕ → Prop) :
    (∀ k : ℕ, P ((l.rotate m).rotate k)) ↔ (∀ k : ℕ, P (l.rotate k)) := by
  constructor
  · intro h j
    by_cases hlen : l.length = 0
    · have hl0 : l = [] := List.eq_nil_of_length_eq_zero hlen
      subst hl0
      simpa using h 0
    · have hpos : 0 < l.length := Nat.pos_of_ne_zero hlen
      let t := m + 1
      have hge : m ≤ j + l.length * t := by
        have h1 : t ≤ l.length * t := Nat.le_mul_of_pos_left t hpos
        omega
      let k := j + l.length * t - m
      have hk : m + k = j + l.length * t := by omega
      have hrot : (l.rotate m).rotate k = l.rotate j := by
        rw [List.rotate_rotate, hk, ← List.rotate_rotate, ← List.length_rotate l j,
          List.rotate_length_mul]
      rw [← hrot]
      exact h k
  · intro h k
    rw [List.rotate_rotate]
    exact h (m + k)


private lemma recordCount_bound_of_exists_dyadic {t : PlaneTree} {N : ℕ}
    (hsize : t.size = N) (hN : 2 ≤ N) {α : ℝ}
    {C B' : ℝ} (hB' : 0 ≤ B')
    (hchain : ∀ (W : ℕ → ℤ) (B : ℝ), 0 ≤ B →
      DyadicBound W N α B → ∀ i j : ℕ, i ≤ j → j ≤ i + N → j ≤ 2 * N →
        (recordCount W i j : ℝ) ≤ C * B * ((j : ℝ) - i) ^ α)
    (s : ℕ) (hD : DyadicBound (cyclicWalk (t.degrees.rotate s)) N α
      (B' * (N : ℝ) ^ (1 / 2 - α))) :
    ∀ i j : ℕ, i ≤ j → j ≤ N →
      (recordCount (cyclicWalk t.degrees) i j : ℝ) ≤
        (C * B') * (N : ℝ) ^ (1 / 2 - α) * ((j : ℝ) - i) ^ α := by
  intro i j hij hjN
  let l := t.degrees
  let W := cyclicWalk l
  let s₀ := s % N
  have hlen : l.length = N := by dsimp [l]; rw [length_degrees, hsize]
  have hrot_eq : l.rotate s = l.rotate s₀ := by
    dsimp [s₀]
    rw [← hlen]
    exact (List.rotate_mod l s).symm
  have hD₀ : DyadicBound (cyclicWalk (l.rotate s₀)) N α (B' * (N : ℝ) ^ (1 / 2 - α)) := by
    simpa [l, hrot_eq] using hD
  have hs₀_lt : s₀ < N := by
    dsimp [s₀]
    exact Nat.mod_lt s (by omega)
  let Bdy : ℝ := B' * (N : ℝ) ^ (1 / 2 - α)
  have hBdy : 0 ≤ Bdy :=
    mul_nonneg hB' (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  by_cases hle : s₀ ≤ i
  · let i' := i - s₀
    let j' := j - s₀
    have hi'j' : i' ≤ j' := by dsimp [i', j']; omega
    have hj'i'N : j' ≤ i' + N := by dsimp [i', j']; omega
    have hj'2N : j' ≤ 2 * N := by dsimp [i', j']; omega
    have hchain_app := hchain (cyclicWalk (l.rotate s₀)) Bdy hBdy hD₀
      i' j' hi'j' hj'i'N hj'2N
    have hrc : recordCount (cyclicWalk (l.rotate s₀)) i' j' = recordCount W i j := by
      rw [recordCount_rotate l s₀ i' j']
      dsimp [W]
      rw [show s₀ + i' = i by dsimp [i']; omega,
        show s₀ + j' = j by dsimp [j']; omega]
    have hdiff : ((j' : ℝ) - i') = (j : ℝ) - i := by
      have hsub : j' - i' = j - i := by dsimp [i', j']; omega
      rw [← Nat.cast_sub hi'j', ← Nat.cast_sub hij, hsub]
    rw [← hrc]
    calc
      (recordCount (cyclicWalk (l.rotate s₀)) i' j' : ℝ)
          ≤ C * Bdy * ((j' : ℝ) - i') ^ α := hchain_app
      _ = (C * B') * (N : ℝ) ^ (1 / 2 - α) * ((j : ℝ) - i) ^ α := by
            rw [hdiff]
            dsimp [Bdy]
            ring
  · have hs₀_gt_i : i < s₀ := by omega
    let i' := N + i - s₀
    let j' := N + j - s₀
    have hi'j' : i' ≤ j' := by dsimp [i', j']; omega
    have hj'i'N : j' ≤ i' + N := by dsimp [i', j']; omega
    have hj'2N : j' ≤ 2 * N := by dsimp [i', j']; omega
    have hchain_app := hchain (cyclicWalk (l.rotate s₀)) Bdy hBdy hD₀
      i' j' hi'j' hj'i'N hj'2N
    have hrc : recordCount (cyclicWalk (l.rotate s₀)) i' j' = recordCount W i j := by
      rw [recordCount_rotate l s₀ i' j']
      have hsi : s₀ + i' = N + i := by dsimp [i']; omega
      have hsj : s₀ + j' = N + j := by dsimp [j']; omega
      rw [hsi, hsj]
      have hper := recordCount_degrees_add_size t i j
      rw [hsize] at hper
      simpa [W, l] using hper
    have hdiff : ((j' : ℝ) - i') = (j : ℝ) - i := by
      have hsub : j' - i' = j - i := by dsimp [i', j']; omega
      rw [← Nat.cast_sub hi'j', ← Nat.cast_sub hij, hsub]
    rw [← hrc]
    calc
      (recordCount (cyclicWalk (l.rotate s₀)) i' j' : ℝ)
          ≤ C * Bdy * ((j' : ℝ) - i') ^ α := hchain_app
      _ = (C * B') * (N : ℝ) ^ (1 / 2 - α) * ((j : ℝ) - i) ^ α := by
            rw [hdiff]
            dsimp [Bdy]
            ring


/-- The bound for all the intervals of the walk of a tree. -/
theorem IsRegularOffspring.exists_recordCount_degrees_le {μ : PMF ℕ} (h : IsRegularOffspring μ)
    {α : ℝ} (hα : 0 < α) (hα' : α < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ B > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → (exactPlaneTreeLaw μ N : Measure PlaneTree)
        {t | ¬ ∀ i j : ℕ, i ≤ j → j ≤ N → (recordCount (cyclicWalk t.degrees) i j : ℝ) ≤
          B * (N : ℝ) ^ (1 / 2 - α) * ((j : ℝ) - i) ^ α} ≤ ENNReal.ofReal η := by
  classical
  obtain ⟨B', hB'pos, hdyad⟩ := h.exists_dyadicBound_bridge hα hα' (half_pos hη)
  obtain ⟨C, hC, hchain⟩ := exists_recordCount_le_of_dyadicBound hα
  let B : ℝ := max 1 (C * B')
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCB : C * B' ≤ B := le_max_right _ _
  have hB'nonneg : 0 ≤ B' := hB'pos.le
  refine ⟨B, hBpos, fun N hN => ?_⟩
  by_cases hN1 : N = 1
  · subst N
    have hempty : {t : PlaneTree | ¬ ∀ i j : ℕ, i ≤ j → j ≤ 1 →
          (recordCount (cyclicWalk t.degrees) i j : ℝ) ≤
            B * ((1 : ℕ) : ℝ) ^ (1 / 2 - α) * ((j : ℝ) - i) ^ α} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      intro i j hij hj
      rcases Nat.lt_or_ge i j with hlt | hge
      · have hi0 : i = 0 := by omega
        have hj1 : j = 1 := by omega
        subst hi0
        subst hj1
        have hrc : (recordCount (cyclicWalk t.degrees) 0 1 : ℝ) ≤ 1 := by
          have hcard : recordCount (cyclicWalk t.degrees) 0 1 ≤ 1 := by
            unfold recordCount
            have hle := Finset.card_filter_le (Finset.Ioc 0 1)
              (fun k => ∀ l ∈ Finset.Icc k 1,
                cyclicWalk t.degrees k ≤ cyclicWalk t.degrees l)
            simpa using hle
          exact_mod_cast hcard
        have hB1 : (1 : ℝ) ≤ B := le_trans (by norm_num) (le_max_left _ _)
        have hrhs : B * ((1 : ℕ) : ℝ) ^ (1 / 2 - α) *
            (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) ^ α = B := by
          rw [Nat.cast_one, Nat.cast_zero, Real.one_rpow, sub_zero, Real.one_rpow,
            mul_one, mul_one]
        rw [hrhs]
        exact hrc.trans hB1
      · have hji : j = i := by omega
        subst hji
        have hrc0 : (recordCount (cyclicWalk t.degrees) j j : ℝ) = 0 := by
          have hzero : recordCount (cyclicWalk t.degrees) j j = 0 := by
            unfold recordCount
            simp
          simp [hzero]
        rw [hrc0]
        have hrhs : B * ((1 : ℕ) : ℝ) ^ (1 / 2 - α) *
            ((j : ℝ) - (j : ℝ)) ^ α = 0 := by
          rw [Nat.cast_one, Real.one_rpow, sub_self, Real.zero_rpow hα.ne']
          simp
        rw [hrhs]
    rw [hempty, measure_empty]
    exact bot_le
  · have hN2 : 2 ≤ N := by omega
    let Dbound : ℝ := B' * (N : ℝ) ^ (1 / 2 - α)
    let G : List ℕ → ℝ≥0∞ := fun l =>
      if l.length ≠ N then 1
      else if ∀ k : ℕ, ¬ DyadicBound (cyclicWalk (l.rotate k)) N α Dbound then 1 else 0
    have hG01 : ∀ l : List ℕ, G l = 1 ∨ G l = 0 := by
      intro l
      dsimp [G]
      split_ifs <;> simp
    have hG_rot : ∀ l k, G (l.rotate k) = G l := by
      intro l k
      have hlen : (l.rotate k).length = l.length := List.length_rotate l k
      have hiff : (∀ j : ℕ, ¬ DyadicBound (cyclicWalk ((l.rotate k).rotate j)) N α Dbound) ↔
          (∀ j : ℕ, ¬ DyadicBound (cyclicWalk (l.rotate j)) N α Dbound) :=
        forall_rotate_iff l k (fun l' => ¬ DyadicBound (cyclicWalk l') N α Dbound)
      dsimp [G]
      rw [hlen]
      by_cases hneq : l.length ≠ N
      · simp [hneq]
      · simp only [hneq, ite_false]
        rw [hiff]
    have hBad_to_G : ∀ t : PlaneTree,
        (¬ ∀ i j : ℕ, i ≤ j → j ≤ N →
          (recordCount (cyclicWalk t.degrees) i j : ℝ) ≤
            B * (N : ℝ) ^ (1 / 2 - α) * ((j : ℝ) - i) ^ α) →
        G t.degrees = 1 := by
      intro t ht
      by_cases hlen : t.degrees.length ≠ N
      · have hsize_ne : t.size ≠ N := by rwa [length_degrees t] at hlen
        dsimp [G]
        simp [length_degrees, hsize_ne]
      · have hlen_eq : t.degrees.length = N := by omega
        have hsize : t.size = N := by rw [← length_degrees t]; exact hlen_eq
        have hbad : ∃ i j : ℕ, i ≤ j ∧ j ≤ N ∧
            B * (N : ℝ) ^ (1 / 2 - α) * ((j : ℝ) - i) ^ α <
              (recordCount (cyclicWalk t.degrees) i j : ℝ) := by
          push Not at ht
          exact ht
        obtain ⟨i, j, hij, hjN, hgt⟩ := hbad
        have hforall : ∀ s : ℕ, ¬ DyadicBound (cyclicWalk (t.degrees.rotate s)) N α Dbound := by
          intro s hD
          have hbound := recordCount_bound_of_exists_dyadic hsize hN2 hB'nonneg
            (fun W B hB hDW => hchain N hN2 W B hB hDW) s hD i j hij hjN
          have hpow_nonneg : 0 ≤ ((j : ℝ) - i) ^ α :=
            Real.rpow_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij)) _
          have hNrpow_nonneg : 0 ≤ (N : ℝ) ^ (1 / 2 - α) :=
            Real.rpow_nonneg (Nat.cast_nonneg N) _
          have hbound' : (recordCount (cyclicWalk t.degrees) i j : ℝ) ≤
              B * (N : ℝ) ^ (1 / 2 - α) * ((j : ℝ) - i) ^ α := by
            calc
              (recordCount (cyclicWalk t.degrees) i j : ℝ)
                  ≤ (C * B') * (N : ℝ) ^ (1 / 2 - α) * ((j : ℝ) - i) ^ α := hbound
              _ ≤ B * (N : ℝ) ^ (1 / 2 - α) * ((j : ℝ) - i) ^ α := by
                    apply mul_le_mul_of_nonneg_right _ hpow_nonneg
                    exact mul_le_mul_of_nonneg_right hCB hNrpow_nonneg
          linarith
        change (if t.degrees.length ≠ N then (1 : ℝ≥0∞) else
          if ∀ k : ℕ, ¬ DyadicBound (cyclicWalk (t.degrees.rotate k)) N α Dbound
          then 1 else 0) = 1
        rw [ite_eq_right hlen, ite_eq_left hforall]
    have hG_meas : MeasurableSet {t : PlaneTree | G t.degrees = 1} := MeasurableSet.of_discrete
    have hG_int : ∫⁻ t, G t.degrees ∂(exactPlaneTreeLaw μ N : Measure PlaneTree) =
        (exactPlaneTreeLaw μ N : Measure PlaneTree) {t : PlaneTree | G t.degrees = 1} := by
      rw [← lintegral_indicator_one hG_meas]
      apply lintegral_congr
      intro t
      by_cases h1 : G t.degrees = 1
      · simp [Set.indicator, h1]
      · rcases hG01 t.degrees with hg1 | hg0
        · exact absurd hg1 h1
        · simp [Set.indicator, hg0]
    let P := Measure.pi fun _ : Fin N => μ.toMeasure
    let Dset : Set (Fin N → ℕ) := {x | x ∈ bridgeSet N ∧
      ¬ DyadicBound (cyclicWalk (List.ofFn x)) N α Dbound}
    have hG_bridge : ∀ x : Fin N → ℕ, G (List.ofFn x) = 1 →
        ¬ DyadicBound (cyclicWalk (List.ofFn x)) N α Dbound := by
      intro x hgx
      have hlen : (List.ofFn x).length = N := List.length_ofFn
      dsimp [G] at hgx
      rw [ite_eq_right (by simp [hlen])] at hgx
      by_cases hfor : ∀ k : ℕ,
          ¬ DyadicBound (cyclicWalk ((List.ofFn x).rotate k)) N α Dbound
      · have h0 := hfor 0
        simpa using h0
      · simp [hfor] at hgx
    have hbridge : ∫⁻ x in bridgeSet N, G (List.ofFn x) ∂P ≤ P Dset := by
      calc
        ∫⁻ x in bridgeSet N, G (List.ofFn x) ∂P
            = ∫⁻ x, (bridgeSet N).indicator (fun x => G (List.ofFn x)) x ∂P := by
              rw [lintegral_indicator (MeasurableSet.of_discrete)]
        _ ≤ ∫⁻ x, Dset.indicator (fun _ => 1) x ∂P := by
              apply lintegral_mono
              intro x
              by_cases hx : x ∈ bridgeSet N
              · rw [Set.indicator_of_mem hx]
                by_cases hgx : G (List.ofFn x) = 1
                · have hmem : x ∈ Dset := ⟨hx, hG_bridge x hgx⟩
                  have hind : Dset.indicator (fun _ => (1 : ℝ≥0∞)) x = 1 := by
                    simpa using Set.indicator_of_mem (s := Dset) hmem (fun _ => (1 : ℝ≥0∞))
                  rw [hind, hgx]
                · rcases hG01 (List.ofFn x) with hg1 | hg0
                  · exact absurd hg1 hgx
                  · rw [hg0]
                    exact zero_le
              · rw [Set.indicator_of_notMem hx]
                exact zero_le
        _ = P Dset := lintegral_indicator_one (μ := P) (s := Dset) (MeasurableSet.of_discrete)
    have hadm : Admissible μ N := h.admissible hN
    have hcyc := lintegral_degrees_exactPlaneTreeLaw (μ := μ) (N := N) hadm G hG_rot
    obtain ⟨c, hcpos, hlow⟩ := h.exists_le_walkProb
    have hNrealpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hsqrtpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNrealpos
    have hwpos : 0 < walkProb μ N (-1) :=
      lt_of_lt_of_le (div_pos hcpos hsqrtpos) (hlow N hN)
    have hOfReal_ne0 : ENNReal.ofReal (walkProb μ N (-1)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hwpos).ne'
    have hOfReal_netop : ENNReal.ofReal (walkProb μ N (-1)) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hInt_le : ∫⁻ t, G t.degrees ∂(exactPlaneTreeLaw μ N : Measure PlaneTree) ≤
        ENNReal.ofReal (η / 2) := by
      rw [← ENNReal.mul_le_mul_iff_left hOfReal_ne0 hOfReal_netop]
      calc
        (∫⁻ t, G t.degrees ∂(exactPlaneTreeLaw μ N : Measure PlaneTree)) *
              ENNReal.ofReal (walkProb μ N (-1))
            = ∫⁻ x in bridgeSet N, G (List.ofFn x) ∂P := hcyc
        _ ≤ P Dset := hbridge
        _ ≤ ENNReal.ofReal ((η / 2) * walkProb μ N (-1)) := hdyad N hN
        _ = ENNReal.ofReal (η / 2) * ENNReal.ofReal (walkProb μ N (-1)) := by
              rw [ENNReal.ofReal_mul (by linarith)]
    have hBad_le : (exactPlaneTreeLaw μ N : Measure PlaneTree)
        {t | ¬ ∀ i j : ℕ, i ≤ j → j ≤ N →
          (recordCount (cyclicWalk t.degrees) i j : ℝ) ≤
            B * (N : ℝ) ^ (1 / 2 - α) * ((j : ℝ) - i) ^ α} ≤
        (exactPlaneTreeLaw μ N : Measure PlaneTree) {t | G t.degrees = 1} := by
      apply measure_mono
      intro t ht
      exact hBad_to_G t ht
    calc
      (exactPlaneTreeLaw μ N : Measure PlaneTree)
          {t | ¬ ∀ i j : ℕ, i ≤ j → j ≤ N →
            (recordCount (cyclicWalk t.degrees) i j : ℝ) ≤
              B * (N : ℝ) ^ (1 / 2 - α) * ((j : ℝ) - i) ^ α}
          ≤ (exactPlaneTreeLaw μ N : Measure PlaneTree) {t | G t.degrees = 1} := hBad_le
      _ = ∫⁻ t, G t.degrees ∂(exactPlaneTreeLaw μ N : Measure PlaneTree) := hG_int.symm
      _ ≤ ENNReal.ofReal (η / 2) := hInt_le
      _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal (by linarith)



private lemma exactPlaneTreeLaw_size_ne_zero {μ : PMF ℕ} {N : ℕ} (hN : Admissible μ N)
    (hwpos : 0 < walkProb μ N (-1)) :
    (exactPlaneTreeLaw μ N : Measure PlaneTree) {t : PlaneTree | t.size ≠ N} = 0 := by
  classical
  let G : List ℕ → ℝ≥0∞ := fun l => if l.length ≠ N then 1 else 0
  have hG_rot : ∀ l k, G (l.rotate k) = G l := by
    intro l k
    have hlen : (l.rotate k).length = l.length := List.length_rotate l k
    dsimp [G]
    rw [hlen]
  have hG_meas : MeasurableSet {t : PlaneTree | t.size ≠ N} := MeasurableSet.of_discrete
  have hInt_eq : (exactPlaneTreeLaw μ N : Measure PlaneTree) {t : PlaneTree | t.size ≠ N} =
      ∫⁻ t, G t.degrees ∂(exactPlaneTreeLaw μ N : Measure PlaneTree) := by
    rw [← lintegral_indicator_one hG_meas]
    apply lintegral_congr
    intro t
    by_cases h : t.degrees.length ≠ N
    · have hsize : t.size ≠ N := by rwa [length_degrees t] at h
      simp [G, Set.indicator, hsize]
    · have hsize : ¬ t.size ≠ N := by rw [← length_degrees t]; exact h
      simp [G, Set.indicator, hsize]
  rw [hInt_eq]
  have hcyc := lintegral_degrees_exactPlaneTreeLaw (μ := μ) (N := N) hN G hG_rot
  have hbridge : ∫⁻ x in bridgeSet N, G (List.ofFn x)
      ∂(Measure.pi fun _ : Fin N => μ.toMeasure) = 0 := by
    have hzero : ∀ x : Fin N → ℕ, G (List.ofFn x) = 0 := by
      intro x
      have hlen : (List.ofFn x).length = N := List.length_ofFn
      dsimp [G]
      simp [hlen]
    simp [hzero]
  have hprod : (∫⁻ t, G t.degrees ∂(exactPlaneTreeLaw μ N : Measure PlaneTree)) *
      ENNReal.ofReal (walkProb μ N (-1)) = 0 := by
    rw [hcyc, hbridge]
  have hne0 : ENNReal.ofReal (walkProb μ N (-1)) ≠ 0 := (ENNReal.ofReal_pos.mpr hwpos).ne'
  have hnetop : ENNReal.ofReal (walkProb μ N (-1)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hle : (∫⁻ t, G t.degrees ∂(exactPlaneTreeLaw μ N : Measure PlaneTree)) ≤ 0 := by
    rw [← ENNReal.mul_le_mul_iff_left hne0 hnetop]
    simp [hprod]
  exact le_antisymm hle zero_le

private lemma finiteTreeOrLeaf_treeMirror (τ : BGW.LocallyFinite.Tree) :
    finiteTreeOrLeaf (ExactContour.treeMirror τ) = (finiteTreeOrLeaf τ).mirror := by
  by_cases hfin : BGW.LocallyFinite.FiniteVertices τ
  · obtain ⟨t, rfl⟩ := (BGW.LocallyFinite.exists_toLocallyFinite_iff τ).mpr hfin
    rw [ExactContour.treeMirror_toLocallyFinite, finiteTreeOrLeaf_toLocallyFinite,
      finiteTreeOrLeaf_toLocallyFinite]
  · have htm : ExactContour.treeMirror τ = τ := by
      unfold ExactContour.treeMirror
      simp [dite_eq_right hfin]
    rw [htm]
    have hleaf : finiteTreeOrLeaf τ = PlaneTree.leaf := by
      unfold finiteTreeOrLeaf
      simp [dite_eq_right hfin]
    rw [hleaf]
    simp [PlaneTree.leaf, PlaneTree.mirror_node]

private lemma nat_sub_cast_le_nat_sub_cast {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : b - a ≤ d - c) : (b : ℝ) - a ≤ (d : ℝ) - c := by
  rw [← Nat.cast_sub hab, ← Nat.cast_sub hcd]
  exact_mod_cast h

private lemma map_mirror_exactPlaneTreeLaw (μ : PMF ℕ) (N : ℕ) :
    Measure.map PlaneTree.mirror (exactPlaneTreeLaw μ N : Measure PlaneTree) =
      (exactPlaneTreeLaw μ N : Measure PlaneTree) := by
  have hcomp : PlaneTree.mirror ∘ finiteTreeOrLeaf =
      finiteTreeOrLeaf ∘ ExactContour.treeMirror := by
    funext τ
    exact (finiteTreeOrLeaf_treeMirror τ).symm
  calc
    Measure.map PlaneTree.mirror (exactPlaneTreeLaw μ N : Measure PlaneTree)
        = Measure.map (PlaneTree.mirror ∘ finiteTreeOrLeaf)
            (BGW.StableTrees.DiscreteForest.exactTreeLaw μ N : Measure LocallyFinite.Tree) := by
          change Measure.map PlaneTree.mirror
            (Measure.map finiteTreeOrLeaf
              (BGW.StableTrees.DiscreteForest.exactTreeLaw μ N : Measure LocallyFinite.Tree)) = _
          rw [Measure.map_map (Measurable.of_discrete) measurable_finiteTreeOrLeaf]
    _ = Measure.map (finiteTreeOrLeaf ∘ ExactContour.treeMirror)
            (BGW.StableTrees.DiscreteForest.exactTreeLaw μ N :
              Measure LocallyFinite.Tree) := by rw [hcomp]
    _ = Measure.map finiteTreeOrLeaf
            ((BGW.StableTrees.DiscreteForest.exactTreeLaw μ N :
              Measure LocallyFinite.Tree).map ExactContour.treeMirror) := by
          rw [Measure.map_map measurable_finiteTreeOrLeaf ExactContour.measurable_treeMirror]
    _ = Measure.map finiteTreeOrLeaf
            (BGW.StableTrees.DiscreteForest.exactTreeLaw μ N : Measure LocallyFinite.Tree) := by
          have hmt : Measure.map ExactContour.treeMirror
              (BGW.StableTrees.DiscreteForest.exactTreeLaw μ N : Measure LocallyFinite.Tree) =
              (BGW.StableTrees.DiscreteForest.exactTreeLaw μ N : Measure LocallyFinite.Tree) := by
            simpa using congrArg ProbabilityMeasure.toMeasure
              (ExactContour.map_treeMirror_exactTreeLaw μ N)
          rw [hmt]
    _ = (exactPlaneTreeLaw μ N : Measure PlaneTree) := rfl

private lemma contourHolder_of_recordBound {t : PlaneTree} {N : ℕ} (hsize : t.size = N)
    {α : ℝ} (hα : 0 < α) {B : ℝ} (hB : 0 ≤ B)
    (hgood : ∀ i j : ℕ, i ≤ j → j ≤ N →
      (recordCount (cyclicWalk t.degrees) i j : ℝ) ≤
        B * (N : ℝ) ^ (1 / 2 - α) * ((j : ℝ) - i) ^ α)
    (hgood_mirror : ∀ i j : ℕ, i ≤ j → j ≤ N →
      (recordCount (cyclicWalk t.mirror.degrees) i j : ℝ) ≤
        B * (N : ℝ) ^ (1 / 2 - α) * ((j : ℝ) - i) ^ α) :
    ContourHolder t α (B * (N : ℝ) ^ (1 / 2 - α)) := by
  intro i j hij hj
  let Bc : ℝ := B * (N : ℝ) ^ (1 / 2 - α)
  have hBc_nonneg : 0 ≤ Bc :=
    mul_nonneg hB (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hplus : (t.contourAt j : ℝ) - t.contourAt i ≤ Bc * ((j : ℝ) - i) ^ α := by
    obtain ⟨i', j', hi'j', hj'lt, hji, hle⟩ :=
      exists_contourAt_le_add_recordCount t hij hj
    have hj'N : j' ≤ N := by omega
    have hrec := hgood i' j' hi'j' hj'N
    have hdiff : (j' : ℝ) - i' ≤ (j : ℝ) - i :=
      nat_sub_cast_le_nat_sub_cast hi'j' hij hji
    have hpow_le : ((j' : ℝ) - i') ^ α ≤ ((j : ℝ) - i) ^ α :=
      Real.rpow_le_rpow (sub_nonneg.mpr (Nat.cast_le.mpr hi'j')) hdiff hα.le
    have hrec_le : (recordCount (cyclicWalk t.degrees) i' j' : ℝ) ≤
        Bc * ((j : ℝ) - i) ^ α := by
      calc
        (recordCount (cyclicWalk t.degrees) i' j' : ℝ)
            ≤ B * (N : ℝ) ^ (1 / 2 - α) * ((j' : ℝ) - i') ^ α := hrec
        _ ≤ B * (N : ℝ) ^ (1 / 2 - α) * ((j : ℝ) - i) ^ α := by
              apply mul_le_mul_of_nonneg_left hpow_le
              exact mul_nonneg hB (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    have hleR : (t.contourAt j : ℝ) ≤ (t.contourAt i : ℝ) +
        (recordCount (cyclicWalk t.degrees) i' j' : ℝ) := by
      exact_mod_cast hle
    linarith
  have hminus : (t.contourAt i : ℝ) - t.contourAt j ≤ Bc * ((j : ℝ) - i) ^ α := by
    let m := 2 * (t.size - 1) - j
    let m' := 2 * (t.size - 1) - i
    have hmle : m ≤ m' := by dsimp [m, m']; omega
    have hm'le : m' ≤ 2 * (t.mirror.size - 1) := by
      rw [size_mirror]; dsimp [m']; omega
    obtain ⟨i', j', hi'j', hj'lt, hji, hle⟩ :=
      exists_contourAt_le_add_recordCount t.mirror hmle hm'le
    have hsize_m : t.mirror.size = N := by rw [size_mirror, hsize]
    have hj'N : j' ≤ N := by omega
    have hrec := hgood_mirror i' j' hi'j' hj'N
    have hdiff_m : (j' : ℝ) - i' ≤ ((m' : ℝ) - m) :=
      nat_sub_cast_le_nat_sub_cast hi'j' hmle hji
    have hm_m' : ((m' : ℝ) - m) = (j : ℝ) - i := by
      have hsub : m' - m = j - i := by dsimp [m, m']; omega
      rw [← Nat.cast_sub hmle, ← Nat.cast_sub hij, hsub]
    rw [hm_m'] at hdiff_m
    have hpow_le : ((j' : ℝ) - i') ^ α ≤ ((j : ℝ) - i) ^ α :=
      Real.rpow_le_rpow (sub_nonneg.mpr (Nat.cast_le.mpr hi'j')) hdiff_m hα.le
    have hrec_le : (recordCount (cyclicWalk t.mirror.degrees) i' j' : ℝ) ≤
        Bc * ((j : ℝ) - i) ^ α := by
      calc
        (recordCount (cyclicWalk t.mirror.degrees) i' j' : ℝ)
            ≤ B * (N : ℝ) ^ (1 / 2 - α) * ((j' : ℝ) - i') ^ α := hrec
        _ ≤ B * (N : ℝ) ^ (1 / 2 - α) * ((j : ℝ) - i) ^ α := by
              apply mul_le_mul_of_nonneg_left hpow_le
              exact mul_nonneg hB (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    have hleR : (t.mirror.contourAt m' : ℝ) ≤ (t.mirror.contourAt m : ℝ) +
        (recordCount (cyclicWalk t.mirror.degrees) i' j' : ℝ) := by
      exact_mod_cast hle
    have hm'_eq : t.mirror.contourAt m' = t.contourAt i := by
      have := contourAt_mirror t (m := m') (by dsimp [m']; omega)
      rw [this]
      congr 1
      dsimp [m']; omega
    have hm_eq : t.mirror.contourAt m = t.contourAt j := by
      have := contourAt_mirror t (m := m) (by dsimp [m]; omega)
      rw [this]
      congr 1
      dsimp [m]; omega
    rw [hm'_eq, hm_eq] at hleR
    linarith
  rw [abs_le]
  exact ⟨by linarith [hplus], hminus⟩


/-- **Hölder tightness of the contour.** -/
theorem IsRegularOffspring.exists_contourHolder {μ : PMF ℕ} (h : IsRegularOffspring μ)
    {α : ℝ} (hα : 0 < α) (hα' : α < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ B > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → (exactPlaneTreeLaw μ N : Measure PlaneTree)
      {t | ¬ ContourHolder t α (B * (N : ℝ) ^ (1 / 2 - α))} ≤ ENNReal.ofReal η := by
  classical
  obtain ⟨B, hBpos, hrecbound⟩ := h.exists_recordCount_degrees_le hα hα' (half_pos hη)
  refine ⟨B, hBpos, fun N hN => ?_⟩
  let Good : PlaneTree → Prop := fun t =>
    ∀ i j : ℕ, i ≤ j → j ≤ N →
      (recordCount (cyclicWalk t.degrees) i j : ℝ) ≤
        B * (N : ℝ) ^ (1 / 2 - α) * ((j : ℝ) - i) ^ α
  have hrecpos : 0 < walkProb μ N (-1) := by
    obtain ⟨c, hcpos, hlow⟩ := h.exists_le_walkProb
    have hNreal : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hsqrtpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNreal
    exact lt_of_lt_of_le (div_pos hcpos hsqrtpos) (hlow N hN)
  have hsize_zero : (exactPlaneTreeLaw μ N : Measure PlaneTree) {t : PlaneTree | t.size ≠ N} = 0 :=
    exactPlaneTreeLaw_size_ne_zero (h.admissible hN) hrecpos
  have hmirror_measure : (exactPlaneTreeLaw μ N : Measure PlaneTree)
      {t : PlaneTree | ¬ Good t.mirror} =
      (exactPlaneTreeLaw μ N : Measure PlaneTree) {t : PlaneTree | ¬ Good t} := by
    have hpre : {t : PlaneTree | ¬ Good t.mirror} =
        PlaneTree.mirror ⁻¹' {t : PlaneTree | ¬ Good t} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [hpre, ← Measure.map_apply (Measurable.of_discrete) (MeasurableSet.of_discrete)]
    rw [map_mirror_exactPlaneTreeLaw]
  have hBad_le : (exactPlaneTreeLaw μ N : Measure PlaneTree)
      {t : PlaneTree | ¬ ContourHolder t α (B * (N : ℝ) ^ (1 / 2 - α))} ≤
      (exactPlaneTreeLaw μ N : Measure PlaneTree) {t : PlaneTree | t.size = N ∧
        ¬ ContourHolder t α (B * (N : ℝ) ^ (1 / 2 - α))} +
      (exactPlaneTreeLaw μ N : Measure PlaneTree) {t : PlaneTree | t.size ≠ N} := by
    calc
      (exactPlaneTreeLaw μ N : Measure PlaneTree)
          {t : PlaneTree | ¬ ContourHolder t α (B * (N : ℝ) ^ (1 / 2 - α))}
          ≤ (exactPlaneTreeLaw μ N : Measure PlaneTree)
              ({t : PlaneTree | t.size = N ∧
                ¬ ContourHolder t α (B * (N : ℝ) ^ (1 / 2 - α))} ∪
                {t : PlaneTree | t.size ≠ N}) := by
            apply measure_mono
            intro t ht
            by_cases h : t.size = N
            · exact Or.inl ⟨h, ht⟩
            · exact Or.inr h
      _ ≤ _ := measure_union_le _ _
  have hsplit : (exactPlaneTreeLaw μ N : Measure PlaneTree)
      {t : PlaneTree | t.size = N ∧
        ¬ ContourHolder t α (B * (N : ℝ) ^ (1 / 2 - α))} ≤
      (exactPlaneTreeLaw μ N : Measure PlaneTree) {t : PlaneTree | ¬ Good t} +
      (exactPlaneTreeLaw μ N : Measure PlaneTree) {t : PlaneTree | ¬ Good t.mirror} := by
    calc
      (exactPlaneTreeLaw μ N : Measure PlaneTree) {t : PlaneTree | t.size = N ∧
            ¬ ContourHolder t α (B * (N : ℝ) ^ (1 / 2 - α))}
          ≤ (exactPlaneTreeLaw μ N : Measure PlaneTree)
              ({t : PlaneTree | ¬ Good t} ∪ {t : PlaneTree | ¬ Good t.mirror}) := by
            apply measure_mono
            intro t ht
            by_contra hnot
            simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
            have hcont := contourHolder_of_recordBound ht.1 hα hBpos.le hnot.1 hnot.2
            exact ht.2 hcont
      _ ≤ _ := measure_union_le _ _
  have hrec_le1 : (exactPlaneTreeLaw μ N : Measure PlaneTree) {t : PlaneTree | ¬ Good t} ≤
      ENNReal.ofReal (η / 2) := by
    simpa [Good] using hrecbound N hN
  have hrec_le2 : (exactPlaneTreeLaw μ N : Measure PlaneTree) {t : PlaneTree | ¬ Good t.mirror} ≤
      ENNReal.ofReal (η / 2) := by
    rw [hmirror_measure]
    exact hrec_le1
  calc
    (exactPlaneTreeLaw μ N : Measure PlaneTree)
        {t : PlaneTree | ¬ ContourHolder t α (B * (N : ℝ) ^ (1 / 2 - α))}
        ≤ (exactPlaneTreeLaw μ N : Measure PlaneTree) {t : PlaneTree | t.size = N ∧
            ¬ ContourHolder t α (B * (N : ℝ) ^ (1 / 2 - α))} +
          (exactPlaneTreeLaw μ N : Measure PlaneTree) {t : PlaneTree | t.size ≠ N} := hBad_le
    _ = (exactPlaneTreeLaw μ N : Measure PlaneTree) {t : PlaneTree | t.size = N ∧
            ¬ ContourHolder t α (B * (N : ℝ) ^ (1 / 2 - α))} := by
          rw [hsize_zero, add_zero]
    _ ≤ (exactPlaneTreeLaw μ N : Measure PlaneTree) {t : PlaneTree | ¬ Good t} +
          (exactPlaneTreeLaw μ N : Measure PlaneTree) {t : PlaneTree | ¬ Good t.mirror} := hsplit
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hrec_le1 hrec_le2
    _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
          congr 1
          ring


end BrownianMap
