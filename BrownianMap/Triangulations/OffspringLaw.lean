/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.ContourDefs
import BGW.LocallyFinite.SizeConditioning
import BGW.StableTrees.Attraction.SizeProbability
import BGW.StableTrees.ForestLocalLimitDefs
import BGW.StableTrees.Scalar.FiniteVariance
import BGW.StableTrees.Scalar.ForestBridgeBounds
import BGW.Tree.Weight
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Central
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# The offspring law of the tree that codes a triangulation
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.StableTrees Polynomial
open scoped ENNReal NNReal

namespace BrownianMap

/-- The offspring law `μ k = (2k choose k) 6^{-k} / √3`. -/
noncomputable def triangulationOffspring : PMF ℕ :=
  PMF.normalize (fun k => ((2 * k).choose k : ℝ≥0∞) * (6⁻¹ : ℝ≥0∞) ^ k)
    (fun h => by simpa using ENNReal.tsum_eq_zero.1 h 0)
    (by
      have h (k : ℕ) : ((2 * k).choose k : ℝ≥0∞) * (6⁻¹ : ℝ≥0∞) ^ k ≤ (4 * 6⁻¹ : ℝ≥0∞) ^ k := by
        rw [mul_pow]
        gcongr
        have := Nat.choose_le_two_pow (2 * k) k
        rw [pow_mul] at this
        exact_mod_cast this
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h)
      rw [ENNReal.tsum_geometric]
      refine ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 ?_).ne'
      rw [← div_eq_mul_inv]
      exact (ENNReal.div_lt_iff (by simp) (by simp)).2 (by norm_num))

/-- The central binomial coefficient term of the generating function at `1 / 6`. -/
private noncomputable def cbTerm (k : ℕ) : ℝ := ((2 * k).choose k : ℝ) * (1 / 6) ^ k

/-- The first-moment central binomial term at `1 / 6`. -/
private noncomputable def cbTerm1 (k : ℕ) : ℝ := (k : ℝ) * cbTerm k

/-- The second-moment central binomial term at `1 / 6`. -/
private noncomputable def cbTerm2 (k : ℕ) : ℝ := (k : ℝ) ^ 2 * cbTerm k

private lemma choose_neg_half_succ (k : ℕ) :
    Ring.choose (-1 / 2 : ℝ) (k + 1) * (k + 1 : ℝ) =
      Ring.choose (-1 / 2 : ℝ) k * (-(1 / 2) - k) := by
  have hdp : (descPochhammer ℤ (k + 1)).smeval (-1 / 2 : ℝ) =
      (descPochhammer ℤ k).smeval (-1 / 2 : ℝ) * (-1 / 2 - k) := by
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast]
    norm_num
  have hdp' : (descPochhammer ℤ (k + 1)).smeval (-1 / 2 : ℝ) =
      (descPochhammer ℤ k).smeval (-1 / 2 : ℝ) * (-(1 / 2) - k) := by
    rw [hdp]
    ring
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul]
  simp only [smul_eq_mul]
  rw [Nat.factorial_succ, Nat.cast_mul, hdp']
  have hfac : ((k.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

private lemma centralBinom_eq_choose_neg_half (k : ℕ) :
    ((2 * k).choose k : ℝ) = Ring.choose (-1 / 2 : ℝ) k * (-4) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnat : (k + 1) * Nat.centralBinom (k + 1) =
        2 * (2 * k + 1) * Nat.centralBinom k := Nat.succ_mul_centralBinom_succ k
    have h1 : ((2 * (k + 1)).choose (k + 1) : ℝ) * (k + 1) =
        2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
      have h := congrArg (fun n : ℕ => (n : ℝ)) hnat
      simpa [Nat.centralBinom, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
        mul_assoc, mul_comm, mul_left_comm] using h
    have hrec := choose_neg_half_succ k
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    apply mul_right_cancel₀ hk1
    calc ((2 * (k + 1)).choose (k + 1) : ℝ) * (k + 1)
        = 2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := h1
      _ = 2 * (2 * (k : ℝ) + 1) * (Ring.choose (-1 / 2 : ℝ) k * (-4) ^ k) := by rw [ih]
      _ = (Ring.choose (-1 / 2 : ℝ) k * (-(1 / 2) - k)) * (-4) ^ k * (-4) := by ring
      _ = (Ring.choose (-1 / 2 : ℝ) (k + 1) * (k + 1)) * (-4) ^ k * (-4) := by
            rw [← hrec]
      _ = Ring.choose (-1 / 2 : ℝ) (k + 1) * (-4) ^ (k + 1) * (k + 1) := by
            rw [pow_succ]; ring

private lemma hasSum_centralBinom_sixth :
    HasSum (fun k : ℕ => ((2 * k).choose k : ℝ) * (1 / 6) ^ k) √3 := by
  have hball : (-2 / 3 : ℝ) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.enorm_eq_ofReal_abs]
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (-1 / 2 : ℝ))).hasSum_sub hball
  have hterm : ∀ k : ℕ, binomialSeries (𝕂 := ℝ) ℝ (-1 / 2) k (fun _ : Fin k => (-2 / 3 : ℝ)) =
      ((2 * k).choose k : ℝ) * (1 / 6) ^ k := by
    intro k
    rw [binomialSeries_apply (𝕂 := ℝ), smul_eq_mul]
    have hprod : (List.ofFn (fun _ : Fin k => (-2 / 3 : ℝ))).prod = (-2 / 3) ^ k := by
      simp
    rw [hprod, centralBinom_eq_choose_neg_half k]
    have hmul : (-4 : ℝ) ^ k * (1 / 6) ^ k = (-2 / 3) ^ k := by
      rw [← mul_pow]; norm_num
    rw [mul_assoc, hmul]
  have hval : (1 + (-2 / 3 : ℝ)) ^ (-1 / 2 : ℝ) = √3 := by
    have h1 : (1 + (-2 / 3 : ℝ)) = (1 / 3 : ℝ) := by norm_num
    have h2 : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    rw [h1, h2, Real.rpow_neg_eq_inv_rpow, inv_div, ← Real.sqrt_eq_rpow]
    norm_num
  have hterm' : ∀ k : ℕ,
      binomialSeries (𝕂 := ℝ) ℝ (-1 / 2) k (fun _ : Fin k => (-2 / 3 : ℝ) - 0) =
      ((2 * k).choose k : ℝ) * (1 / 6) ^ k := by
    intro k
    simpa [sub_zero] using hterm k
  rw [← hval]
  exact h.congr_fun (fun k => (hterm' k).symm)

private lemma cbTerm_nonneg (k : ℕ) : 0 ≤ cbTerm k := by
  unfold cbTerm; positivity

private lemma cbTerm1_nonneg (k : ℕ) : 0 ≤ cbTerm1 k := by
  unfold cbTerm1
  exact mul_nonneg (Nat.cast_nonneg k) (cbTerm_nonneg k)

private lemma cbTerm2_nonneg (k : ℕ) : 0 ≤ cbTerm2 k := by
  unfold cbTerm2
  exact mul_nonneg (sq_nonneg (k : ℝ)) (cbTerm_nonneg k)

private lemma cbTerm_le_geom (k : ℕ) : cbTerm k ≤ (2 / 3 : ℝ) ^ k := by
  unfold cbTerm
  have hc : ((2 * k).choose k : ℝ) ≤ (4 : ℝ) ^ k := by
    exact_mod_cast Nat.centralBinom_le_four_pow k
  calc ((2 * k).choose k : ℝ) * (1 / 6) ^ k
      ≤ (4 : ℝ) ^ k * (1 / 6) ^ k := by gcongr
    _ = (2 / 3 : ℝ) ^ k := by rw [← mul_pow]; norm_num

private lemma summable_cbTerm : Summable cbTerm :=
  Summable.of_nonneg_of_le cbTerm_nonneg cbTerm_le_geom
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private lemma cbTerm1_le_geom (k : ℕ) : cbTerm1 k ≤ (k : ℝ) * (2 / 3 : ℝ) ^ k := by
  unfold cbTerm1
  gcongr
  exact cbTerm_le_geom k

private lemma summable_cbTerm1 : Summable cbTerm1 := by
  refine Summable.of_nonneg_of_le cbTerm1_nonneg (fun k => ?_)
    (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (2 / 3 : ℝ)) (by norm_num))
  simpa using cbTerm1_le_geom k

private lemma cbTerm2_le_geom (k : ℕ) : cbTerm2 k ≤ (k : ℝ) ^ 2 * (2 / 3 : ℝ) ^ k := by
  unfold cbTerm2
  gcongr
  exact cbTerm_le_geom k

private lemma summable_cbTerm2 : Summable cbTerm2 := by
  refine Summable.of_nonneg_of_le cbTerm2_nonneg (fun k => ?_)
    (summable_pow_mul_geometric_of_norm_lt_one 2 (r := (2 / 3 : ℝ)) (by norm_num))
  simpa using cbTerm2_le_geom k

private lemma cbTerm1_succ (k : ℕ) :
    cbTerm1 (k + 1) = (1 / 3 : ℝ) * (2 * cbTerm1 k + cbTerm k) := by
  unfold cbTerm1 cbTerm
  have hnat : (k + 1) * Nat.centralBinom (k + 1) =
      2 * (2 * k + 1) * Nat.centralBinom k := Nat.succ_mul_centralBinom_succ k
  have hcast : ((k + 1 : ℕ) : ℝ) * ((2 * (k + 1)).choose (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hnat
    simpa [Nat.centralBinom, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
      mul_assoc, mul_comm, mul_left_comm] using h
  rw [pow_succ]
  calc ((k + 1 : ℕ) : ℝ) * (((2 * (k + 1)).choose (k + 1) : ℝ) * ((1 / 6) ^ k * (1 / 6)))
      = (((k + 1 : ℕ) : ℝ) * ((2 * (k + 1)).choose (k + 1) : ℝ)) *
          ((1 / 6) ^ k * (1 / 6)) := by ring
    _ = (2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ)) * ((1 / 6) ^ k * (1 / 6)) := by
          rw [hcast]
    _ = (1 / 3 : ℝ) * (2 * ((k : ℝ) * (((2 * k).choose k : ℝ) * (1 / 6) ^ k)) +
          ((2 * k).choose k : ℝ) * (1 / 6) ^ k) := by ring

private lemma cbTerm2_succ (k : ℕ) :
    cbTerm2 (k + 1) = (1 / 3 : ℝ) * (2 * cbTerm2 k + 3 * cbTerm1 k + cbTerm k) := by
  unfold cbTerm2 cbTerm1 cbTerm
  have hnat : (k + 1) * Nat.centralBinom (k + 1) =
      2 * (2 * k + 1) * Nat.centralBinom k := Nat.succ_mul_centralBinom_succ k
  have hcast : ((k + 1 : ℕ) : ℝ) * ((2 * (k + 1)).choose (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hnat
    simpa [Nat.centralBinom, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
      mul_assoc, mul_comm, mul_left_comm] using h
  rw [pow_succ]
  calc (((k + 1 : ℕ) : ℝ) ^ 2) *
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((1 / 6) ^ k * (1 / 6)))
      = (k + 1 : ℝ) * ((((k + 1 : ℕ) : ℝ) * ((2 * (k + 1)).choose (k + 1) : ℝ)) *
          ((1 / 6) ^ k * (1 / 6))) := by push_cast; ring
    _ = (k + 1 : ℝ) * ((2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ)) *
          ((1 / 6) ^ k * (1 / 6))) := by rw [hcast]
    _ = (1 / 3 : ℝ) * (2 * ((k : ℝ) ^ 2 *
          (((2 * k).choose k : ℝ) * (1 / 6) ^ k)) +
        3 * ((k : ℝ) * (((2 * k).choose k : ℝ) * (1 / 6) ^ k)) +
        ((2 * k).choose k : ℝ) * (1 / 6) ^ k) := by ring

private lemma hasSum_cbTerm1 : HasSum cbTerm1 √3 := by
  set S : ℝ := ∑' k : ℕ, cbTerm1 k with hSdef
  have hf : Summable cbTerm1 := summable_cbTerm1
  have hg2 : Summable (fun k : ℕ => (2 : ℝ) * cbTerm1 k) := Summable.mul_left 2 hf
  have hgc : Summable cbTerm := hasSum_centralBinom_sixth.summable
  have hts0 : (∑' k : ℕ, cbTerm k) = √3 := hasSum_centralBinom_sixth.tsum_eq
  have hval : S = (1 / 3 : ℝ) * (2 * S + √3) := by
    calc S = ∑' k, cbTerm1 k := hSdef
      _ = ∑' k, cbTerm1 (k + 1) := by
          rw [hf.tsum_eq_zero_add]
          simp [cbTerm1]
      _ = ∑' k, (1 / 3 : ℝ) * (2 * cbTerm1 k + cbTerm k) := tsum_congr cbTerm1_succ
      _ = (1 / 3 : ℝ) * (∑' k, (2 * cbTerm1 k + cbTerm k)) := tsum_mul_left
      _ = (1 / 3 : ℝ) * ((∑' k, (2 : ℝ) * cbTerm1 k) + (∑' k, cbTerm k)) := by
            rw [Summable.tsum_add hg2 hgc]
      _ = (1 / 3 : ℝ) * (2 * S + √3) := by
            rw [hf.tsum_mul_left 2, ← hSdef, hts0]
  have hS : S = √3 := by
    have h1 : (1 / 3 : ℝ) * (2 * S + √3) = (1 / 3) * (2 * S) + (1 / 3) * √3 := by ring
    rw [h1] at hval
    have h2 : S - (1 / 3 : ℝ) * (2 * S) = (1 / 3) * √3 := by
      nth_rw 1 [hval]
      ring
    have h3 : (1 / 3 : ℝ) * S = (1 / 3) * √3 := by
      calc (1 / 3 : ℝ) * S = S - (1 / 3) * (2 * S) := by ring
        _ = (1 / 3) * √3 := h2
    exact mul_left_cancel₀ (by norm_num : (1 / 3 : ℝ) ≠ 0) h3
  have hsum : HasSum cbTerm1 S := by
    simpa only [← hSdef] using hf.hasSum
  rw [hS] at hsum
  exact hsum

private lemma hasSum_cbTerm2 : HasSum cbTerm2 (4 * √3) := by
  set S : ℝ := ∑' k : ℕ, cbTerm2 k with hSdef
  have hf : Summable cbTerm2 := summable_cbTerm2
  have hg2 : Summable (fun k : ℕ => (2 : ℝ) * cbTerm2 k) := Summable.mul_left 2 hf
  have hg31 : Summable (fun k : ℕ => (3 : ℝ) * cbTerm1 k) :=
    Summable.mul_left 3 summable_cbTerm1
  have hgc : Summable cbTerm := hasSum_centralBinom_sixth.summable
  have hts0 : (∑' k : ℕ, cbTerm k) = √3 := hasSum_centralBinom_sixth.tsum_eq
  have hts1 : (∑' k : ℕ, cbTerm1 k) = √3 := hasSum_cbTerm1.tsum_eq
  have hval : S = (1 / 3 : ℝ) * (2 * S + 3 * √3 + √3) := by
    calc S = ∑' k, cbTerm2 k := hSdef
      _ = ∑' k, cbTerm2 (k + 1) := by
          rw [hf.tsum_eq_zero_add]
          simp [cbTerm2]
      _ = ∑' k, (1 / 3 : ℝ) * (2 * cbTerm2 k + 3 * cbTerm1 k + cbTerm k) :=
            tsum_congr cbTerm2_succ
      _ = (1 / 3 : ℝ) * (∑' k, (2 * cbTerm2 k + 3 * cbTerm1 k + cbTerm k)) := tsum_mul_left
      _ = (1 / 3 : ℝ) * ((∑' k, (2 : ℝ) * cbTerm2 k) +
            (∑' k, (3 : ℝ) * cbTerm1 k) + (∑' k, cbTerm k)) := by
            rw [Summable.tsum_add (hg2.add hg31) hgc, Summable.tsum_add hg2 hg31]
      _ = (1 / 3 : ℝ) * (2 * S + 3 * √3 + √3) := by
            rw [hf.tsum_mul_left 2, ← hSdef, summable_cbTerm1.tsum_mul_left 3, hts1, hts0]
  have hS : S = 4 * √3 := by
    have h1 : (1 / 3 : ℝ) * (2 * S + 3 * √3 + √3) =
        (1 / 3) * (2 * S) + (1 / 3) * (4 * √3) := by ring
    rw [h1] at hval
    have h2 : S - (1 / 3 : ℝ) * (2 * S) = (1 / 3) * (4 * √3) := by
      nth_rw 1 [hval]
      ring
    have h3 : (1 / 3 : ℝ) * S = (1 / 3) * (4 * √3) := by
      calc (1 / 3 : ℝ) * S = S - (1 / 3) * (2 * S) := by ring
        _ = (1 / 3) * (4 * √3) := h2
    exact mul_left_cancel₀ (by norm_num : (1 / 3 : ℝ) ≠ 0) h3
  have hsum : HasSum cbTerm2 S := by
    simpa only [← hSdef] using hf.hasSum
  rw [hS] at hsum
  exact hsum

private lemma ennreal_inv_six :
    (6⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 6 : ℝ) := by
  rw [show (1 / 6 : ℝ) = (6 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- The normalising constant is `√3`. -/
theorem triangulationOffspring_apply (k : ℕ) :
    triangulationOffspring k = ENNReal.ofReal ((2 * k).choose k * (1 / 6) ^ k / √3) := by
  have htsum : (∑' j : ℕ, ((2 * j).choose j : ℝ≥0∞) * (6⁻¹ : ℝ≥0∞) ^ j) =
      ENNReal.ofReal √3 := by
    have hsummable : Summable (fun j : ℕ => ((2 * j).choose j : ℝ) * (1 / 6) ^ j) :=
      hasSum_centralBinom_sixth.summable
    have hnn : ∀ j : ℕ, 0 ≤ ((2 * j).choose j : ℝ) * (1 / 6) ^ j := fun j => by positivity
    rw [← hasSum_centralBinom_sixth.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg hnn hsummable]
    apply tsum_congr
    intro j
    rw [ennreal_inv_six, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 6),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hterm : ((2 * k).choose k : ℝ≥0∞) * (6⁻¹ : ℝ≥0∞) ^ k =
      ENNReal.ofReal (((2 * k).choose k : ℝ) * (1 / 6) ^ k) := by
    rw [ennreal_inv_six, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 6),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [triangulationOffspring, PMF.normalize_apply, hterm, htsum,
    ← ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < √3)]
  rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((2 * k).choose k : ℝ) * (1 / 6) ^ k)]
  congr 1

private lemma rpow_le_mul_exp {p : ℝ≥0} {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → x ^ (p : ℝ) ≤ C * Real.exp (a * x) := by
  by_cases hp0 : p = 0
  · refine ⟨1, by norm_num, fun x hx => ?_⟩
    have hp' : (p : ℝ) = 0 := by exact_mod_cast hp0
    rw [hp', Real.rpow_zero, one_mul]
    exact Real.one_le_exp (mul_nonneg ha.le hx)
  · have hp : 0 < (p : ℝ) := by
      have : 0 < p := lt_of_le_of_ne bot_le (Ne.symm hp0)
      exact_mod_cast this
    have hpa : 0 < (p : ℝ) / a := div_pos hp ha
    let C : ℝ := ((p : ℝ) / (a * Real.exp 1)) ^ (p : ℝ)
    have hbase : 0 < (p : ℝ) / (a * Real.exp 1) := by positivity
    have hCpos : 0 < C := Real.rpow_pos_of_pos hbase (p : ℝ)
    refine ⟨C, hCpos.le, fun x hx => ?_⟩
    rcases eq_or_lt_of_le hx with hx0 | hxpos
    · rw [← hx0, Real.zero_rpow hp.ne']
      exact mul_nonneg hCpos.le (Real.exp_pos _).le
    · have hlogx : Real.log x = Real.log ((p : ℝ) / a) + Real.log (a * x / (p : ℝ)) := by
        rw [← Real.log_mul hpa.ne' (by positivity : a * x / (p : ℝ) ≠ 0)]
        congr 1
        field_simp
      have hlog_le : Real.log (a * x / (p : ℝ)) ≤ a * x / (p : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity : 0 < a * x / (p : ℝ))
      have hlogC : Real.log C = (p : ℝ) * Real.log ((p : ℝ) / a) - (p : ℝ) := by
        unfold C
        rw [Real.log_rpow hbase]
        have hbase_eq : (p : ℝ) / (a * Real.exp 1) = ((p : ℝ) / a) / Real.exp 1 := by field_simp
        rw [hbase_eq, Real.log_div hpa.ne' (Real.exp_pos 1).ne', Real.log_exp]
        ring
      rw [Real.rpow_def_of_pos hxpos, ← Real.exp_log (mul_pos hCpos (Real.exp_pos _))]
      apply Real.exp_le_exp.mpr
      rw [Real.log_mul hCpos.ne' (Real.exp_pos _).ne', Real.log_exp, hlogC]
      have hmul := mul_le_mul_of_nonneg_left hlog_le hp.le
      calc Real.log x * (p : ℝ) =
            (p : ℝ) * (Real.log ((p : ℝ) / a) + Real.log (a * x / (p : ℝ))) := by
              rw [hlogx]; ring
        _ = (p : ℝ) * Real.log ((p : ℝ) / a) + (p : ℝ) * Real.log (a * x / (p : ℝ)) := by ring
        _ ≤ (p : ℝ) * Real.log ((p : ℝ) / a) + (p : ℝ) * (a * x / (p : ℝ) - 1) := by linarith
        _ = (p : ℝ) * Real.log ((p : ℝ) / a) - (p : ℝ) + a * x := by field_simp; ring

private lemma integrable_rpow_of_exp_moment {μ : PMF ℕ} {a : ℝ} (ha : 0 < a) (p : ℝ≥0)
    (h : Integrable (fun k : ℕ => Real.exp (a * k)) μ.toMeasure) :
    Integrable (fun k : ℕ => (k : ℝ) ^ (p : ℝ)) μ.toMeasure := by
  obtain ⟨C, hC, hbound⟩ := rpow_le_mul_exp (p := p) ha
  have hint : Integrable (fun k : ℕ => C * Real.exp (a * k)) μ.toMeasure := h.const_mul C
  refine hint.mono' (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun k => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)]
  exact hbound k (Nat.cast_nonneg k)

private lemma memLp_of_exp_moment {μ : PMF ℕ} {a : ℝ} (ha : 0 < a)
    (h : Integrable (fun k : ℕ => Real.exp (a * k)) μ.toMeasure) (p : ℝ≥0) :
    MemLp (fun k : ℕ => (k : ℝ)) p μ.toMeasure := by
  have hmeas : AEStronglyMeasurable (fun k : ℕ => (k : ℝ)) μ.toMeasure :=
    (measurable_of_countable _).aestronglyMeasurable
  by_cases hp : p = 0
  · subst hp
    exact memLp_zero_iff_aestronglyMeasurable.2 hmeas
  · have hp0 : (p : ℝ≥0∞) ≠ 0 := by
      simp [hp]
    have htop : (p : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 htop hmeas]
    have hint := integrable_rpow_of_exp_moment ha p h
    have hcongr : (fun k : ℕ => ‖(k : ℝ)‖ₑ ^ ((p : ℝ≥0∞).toReal)) =
        (fun k : ℕ => ENNReal.ofReal ((k : ℝ) ^ (p : ℝ))) := by
      funext k
      rw [ENNReal.coe_toReal, Real.enorm_eq_ofReal (Nat.cast_nonneg k),
        ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg k) (NNReal.coe_nonneg p)]
    rw [hcongr]
    have hEq : (fun k : ℕ => ENNReal.ofReal ((k : ℝ) ^ (p : ℝ))) =
        (fun k : ℕ => ‖(k : ℝ) ^ (p : ℝ)‖ₑ) := by
      funext k
      rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (Nat.cast_nonneg k) _)]
    rw [hEq]
    exact hint.hasFiniteIntegral

private lemma isCritical_triangulationOffspring : IsCritical triangulationOffspring := by
  unfold IsCritical
  have hsum : Summable (fun k : ℕ => (k : ℝ) * cbTerm k) := summable_cbTerm1
  have hsum' : Summable (fun k : ℕ => (k : ℝ) * (cbTerm k / √3)) := by
    have h := hsum.mul_right (1 / √3 : ℝ)
    convert h using 1
    ext k
    ring
  have hreal : (∑' k : ℕ, (k : ℝ) * (cbTerm k / √3)) = 1 := by
    have h1 : ∀ k : ℕ, (k : ℝ) * (cbTerm k / √3) = ((k : ℝ) * cbTerm k) / √3 := by
      intro k; ring
    simp_rw [h1]
    rw [tsum_div_const]
    have hts : (∑' k : ℕ, (k : ℝ) * cbTerm k) = √3 := by
      simpa [cbTerm1] using hasSum_cbTerm1.tsum_eq
    rw [hts]
    exact div_self (by positivity)
  calc (∑' k : ℕ, (k : ℝ≥0∞) * triangulationOffspring k)
      = ∑' k : ℕ, ENNReal.ofReal ((k : ℝ) * (cbTerm k / √3)) := by
        apply tsum_congr
        intro k
        rw [triangulationOffspring_apply, cbTerm,
          show (k : ℝ≥0∞) = ENNReal.ofReal (k : ℝ) by rw [ENNReal.ofReal_natCast],
          ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    _ = ENNReal.ofReal (∑' k : ℕ, (k : ℝ) * (cbTerm k / √3)) := by
        rw [ENNReal.ofReal_tsum_of_nonneg
          (fun k => mul_nonneg (Nat.cast_nonneg k)
            (div_nonneg (cbTerm_nonneg k) (Real.sqrt_nonneg 3))) hsum']
    _ = 1 := by rw [hreal, ENNReal.ofReal_one]

private lemma exp_moment_triangulationOffspring :
    ∃ a > (0 : ℝ), Integrable (fun k : ℕ => Real.exp (a * k)) triangulationOffspring.toMeasure := by
  let a : ℝ := Real.log (3 / 2) / 2
  have ha : 0 < a := by positivity
  have hexpa : Real.exp a = Real.sqrt (3 / 2) := by
    rw [show a = Real.log (3 / 2) / 2 from rfl, Real.exp_half, Real.exp_log (by norm_num)]
  let r : ℝ := Real.sqrt (3 / 2) * (2 / 3)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have hr2 : r ^ 2 = 2 / 3 := by
      unfold r
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      norm_num
    nlinarith [hr0, hr2]
  have hbound_term (k : ℕ) :
      ‖Real.exp (a * k)‖ₑ * triangulationOffspring k ≤
        ENNReal.ofReal ((1 / √3 : ℝ) * r ^ k) := by
    rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
    have hμ : triangulationOffspring k ≤ ENNReal.ofReal ((2 / 3 : ℝ) ^ k / √3) := by
      rw [triangulationOffspring_apply, ENNReal.ofReal_le_ofReal_iff (by positivity)]
      have hc : ((2 * k).choose k : ℝ) ≤ (4 : ℝ) ^ k := by
        exact_mod_cast Nat.centralBinom_le_four_pow k
      calc ((2 * k).choose k : ℝ) * (1 / 6) ^ k / √3
          ≤ (4 : ℝ) ^ k * (1 / 6) ^ k / √3 := by gcongr
        _ = (2 / 3 : ℝ) ^ k / √3 := by rw [← mul_pow]; norm_num
    calc ENNReal.ofReal (Real.exp (a * k)) * triangulationOffspring k
        ≤ ENNReal.ofReal (Real.exp (a * k)) *
            ENNReal.ofReal ((2 / 3 : ℝ) ^ k / √3) := by gcongr
      _ = ENNReal.ofReal (Real.exp (a * k) * ((2 / 3 : ℝ) ^ k / √3)) := by
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      _ = ENNReal.ofReal ((1 / √3 : ℝ) * r ^ k) := by
            congr 1
            have hexp : Real.exp (a * k) = (Real.sqrt (3 / 2)) ^ k := by
              rw [mul_comm, Real.exp_nat_mul, hexpa]
            rw [hexp]
            calc (Real.sqrt (3 / 2)) ^ k * ((2 / 3 : ℝ) ^ k / √3)
                = ((Real.sqrt (3 / 2) * (2 / 3 : ℝ)) ^ k) / √3 := by
                    rw [mul_pow]; ring
              _ = (1 / √3 : ℝ) * r ^ k := by
                    unfold r
                    ring
  refine ⟨a, ha, ?_⟩
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_countable']
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  calc (∑' k : ℕ, ‖Real.exp (a * k)‖ₑ * triangulationOffspring k)
      ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / √3 : ℝ) * r ^ k) :=
        ENNReal.tsum_le_tsum hbound_term
    _ = ENNReal.ofReal (∑' k : ℕ, (1 / √3 : ℝ) * r ^ k) := by
        have hgeom : Summable (fun k : ℕ => (1 / √3 : ℝ) * r ^ k) :=
          (summable_geometric_of_lt_one hr0 hr1).mul_left (1 / √3 : ℝ)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hgeom]
    _ < ∞ := by
        rw [lt_top_iff_ne_top]
        exact ENNReal.ofReal_ne_top

/-- The offspring law of uniform triangulations is regular. -/
theorem isRegularOffspring_triangulationOffspring :
    IsRegularOffspring triangulationOffspring := by
  refine ⟨isCritical_triangulationOffspring, ?_, exp_moment_triangulationOffspring⟩
  intro k
  rw [triangulationOffspring_apply]
  exact (ENNReal.ofReal_pos.mpr (by
    have hc : 0 < ((2 * k).choose k : ℝ) := by exact_mod_cast Nat.centralBinom_pos k
    positivity)).ne'

/-- The variance is `3`. -/
theorem integral_sq_stepLaw_triangulationOffspring :
    ∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw triangulationOffspring = 3 := by
  obtain ⟨a, ha, hint⟩ := exp_moment_triangulationOffspring
  have h2 : Integrable (fun k : ℕ => (k : ℝ) ^ (2 : ℝ)) triangulationOffspring.toMeasure :=
    integrable_rpow_of_exp_moment ha 2 hint
  have h1 : Integrable (fun k : ℕ => (k : ℝ)) triangulationOffspring.toMeasure := by
    have := integrable_rpow_of_exp_moment ha 1 hint
    simpa using this
  have hsq : Integrable (fun k : ℕ => (k : ℝ) ^ 2) triangulationOffspring.toMeasure := by
    simpa using h2
  have hcomb : Integrable (fun k : ℕ => (k : ℝ) ^ 2 - 2 * (k : ℝ) + 1)
      triangulationOffspring.toMeasure :=
    (hsq.sub (h1.const_mul 2)).add (integrable_const 1)
  have hInt : Integrable (fun k : ℕ => ((k : ℝ) - 1) ^ 2)
      triangulationOffspring.toMeasure := by
    have hEq : (fun k : ℕ => ((k : ℝ) - 1) ^ 2) =
        fun k : ℕ => (k : ℝ) ^ 2 - 2 * (k : ℝ) + 1 := by ext k; ring
    rw [hEq]
    exact hcomb
  rw [stepLaw, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
  rw [PMF.integral_eq_tsum triangulationOffspring _ hInt]
  simp_rw [smul_eq_mul]
  have htoReal (k : ℕ) : (triangulationOffspring k).toReal = cbTerm k / √3 := by
    rw [triangulationOffspring_apply, cbTerm, ENNReal.toReal_ofReal (by positivity)]
  simp_rw [htoReal]
  have hcombHasSum : HasSum (fun k : ℕ =>
      (k : ℝ) ^ 2 * cbTerm k - 2 * ((k : ℝ) * cbTerm k) + cbTerm k) (3 * √3) := by
    have h2' := hasSum_cbTerm2
    have h1' := hasSum_cbTerm1.mul_left 2
    have h0' := hasSum_centralBinom_sixth
    have hadd := (h2'.sub h1').add h0'
    have hsum_eq : 4 * √3 - 2 * √3 + √3 = 3 * √3 := by ring
    rw [hsum_eq] at hadd
    simpa [cbTerm1, cbTerm2, cbTerm] using hadd
  have hterm_eq : ∀ k : ℕ, (cbTerm k / √3) * ((k : ℝ) - 1) ^ 2 =
      (1 / √3 : ℝ) * ((k : ℝ) ^ 2 * cbTerm k - 2 * ((k : ℝ) * cbTerm k) + cbTerm k) := by
    intro k; ring
  have hscaled : HasSum (fun k : ℕ => (1 / √3 : ℝ) *
      ((k : ℝ) ^ 2 * cbTerm k - 2 * ((k : ℝ) * cbTerm k) + cbTerm k))
      ((1 / √3 : ℝ) * (3 * √3)) := hcombHasSum.mul_left (1 / √3 : ℝ)
  have hval : (1 / √3 : ℝ) * (3 * √3) = 3 := by
    have h3 : (√3 : ℝ) ≠ 0 := by positivity
    field_simp
  have hscaled' := hscaled.congr_fun (fun k => hterm_eq k)
  rw [hval] at hscaled'
  exact hscaled'.tsum_eq

/-- Every moment of a regular offspring law is finite. -/
theorem IsRegularOffspring.memLp {μ : PMF ℕ} (h : IsRegularOffspring μ) (p : ℝ≥0) :
    MemLp (fun k : ℕ => (k : ℝ)) p μ.toMeasure := by
  obtain ⟨a, ha, hexp⟩ := h.exp_moment
  exact memLp_of_exp_moment ha hexp p

/-- The star tree with `n` leaves has size `n + 1`. -/
private def starTree (n : ℕ) : PlaneTree :=
  PlaneTree.node (List.replicate n PlaneTree.leaf)

private lemma starTree_size (n : ℕ) : (starTree n).size = n + 1 := by
  simp [starTree]
  omega

private lemma starTree_degrees (n : ℕ) :
    (starTree n).degrees = n :: List.replicate n 0 := by
  have hleaf : PlaneTree.leaf.degrees = [0] := by
    simp [PlaneTree.leaf, PlaneTree.degrees_node]
  simp [starTree, PlaneTree.degrees_node, hleaf]

private lemma starTree_weight_ne_zero {μ : PMF ℕ} (hμ : ∀ k, μ k ≠ 0) (n : ℕ) :
    PlaneTree.weight (fun d => μ.toMeasure {d}) (starTree n) ≠ 0 := by
  rw [PlaneTree.weight_ne_zero_iff]
  intro d hd
  rw [starTree_degrees, List.mem_cons] at hd
  rcases hd with hdn | hd
  · rw [hdn, PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]
    exact hμ n
  · have hd0 : d = 0 := List.eq_of_mem_replicate hd
    subst hd0
    rw [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]
    exact hμ 0

/-- Every positive size is admissible for a regular offspring law. -/
theorem IsRegularOffspring.admissible {μ : PMF ℕ} (h : IsRegularOffspring μ) {N : ℕ}
    (hN : 1 ≤ N) : Admissible μ N := by
  unfold Admissible
  rw [BGW.LocallyFinite.bienaymeLaw_sizeEvent]
  intro hzero
  have hterm := (ENNReal.tsum_eq_zero.1 hzero) (starTree (N - 1))
  have hsize : (starTree (N - 1)).size = N := by
    rw [starTree_size]
    omega
  have hw := starTree_weight_ne_zero h.ne_zero (N - 1)
  rw [ite_eq_left hsize] at hterm
  exact hw hterm

/-- A regular offspring law is not the Dirac mass at `1`. -/
theorem IsRegularOffspring.apply_one_ne_one {μ : PMF ℕ} (h : IsRegularOffspring μ) :
    μ 1 ≠ 1 := by
  intro h1
  have hsupp : μ.support = {1} := (PMF.apply_eq_one_iff μ 1).1 h1
  have h0 : μ 0 = 0 := by
    have hmem : (0 : ℕ) ∉ μ.support := by simp [hsupp]
    simpa [PMF.mem_support_iff] using hmem
  exact h.ne_zero 0 h0

private lemma IsRegularOffspring.latticeSpan_eq_one {μ : PMF ℕ} (h : IsRegularOffspring μ) :
    Scalar.latticeSpan μ = 1 := by
  have hdvd : (Scalar.latticeSpan μ : ℤ) ∣ (1 : ℤ) := by
    have h := Scalar.latticeSpan_dvd μ (h.ne_zero 1) (h.ne_zero 0)
    simpa using h
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hdvd)

private lemma IsRegularOffspring.walkProb_neg_one_pos {μ : PMF ℕ} (h : IsRegularOffspring μ)
    {n : ℕ} (hn : 1 ≤ n) : 0 < walkProb μ n (-1) := by
  have hadm : Admissible μ n := h.admissible hn
  have hpos : 0 < (BGW.LocallyFinite.bienaymeLaw μ.toMeasure).real
      (BGW.LocallyFinite.sizeEvent n) := by
    have hne : BGW.LocallyFinite.bienaymeLaw μ.toMeasure
        (BGW.LocallyFinite.sizeEvent n) ≠ 0 := hadm
    exact ENNReal.toReal_pos hne (measure_ne_top _ _)
  have hkem := BGW.StableTrees.Attraction.nat_mul_sizeProb (μ := μ) hn
  rw [← hkem]
  exact mul_pos (by exact_mod_cast hn) hpos

/-- The bridge has a probability of order at least `N^{-1/2}`, for all `N ≥ 1`. -/
theorem IsRegularOffspring.exists_le_walkProb {μ : PMF ℕ} (h : IsRegularOffspring μ) :
    ∃ c > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → c / √N ≤ walkProb μ N (-1) := by
  have hne1 : μ 1 ≠ 1 := h.apply_one_ne_one
  have hspan : Scalar.latticeSpan μ = 1 := h.latticeSpan_eq_one
  let I : ℝ := ∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw μ
  let K : ℝ := Real.sqrt I / Real.sqrt 2
  let a : ℕ → ℝ := fun n => K * Real.sqrt n
  have hdom : StableDomain μ 2 a := by
    have hd := Scalar.stableDomain_of_finiteVariance h.critical hne1 (h.memLp 2)
    simpa [a, K, I] using hd
  have hK : 0 < K := by
    have h1 := hdom.pos 1 le_rfl
    simpa [a] using h1
  have hM : 0 < 1 / a 1 := by
    have h1 : 0 < a 1 := hdom.pos 1 le_rfl
    positivity
  obtain ⟨c₂, hc₂, N₀, hlow⟩ :=
    Scalar.exists_walkProb_neg_lower hdom hspan (M := 1 / a 1) hM
  let c₂K : ℝ := c₂ / K
  have hc₂K : 0 < c₂K := div_pos hc₂ hK
  let N₁ : ℕ := max N₀ 1
  have hN₁ : 1 ≤ N₁ := le_max_right _ _
  have hlow_large (n : ℕ) (hn : N₁ ≤ n) : c₂K / Real.sqrt n ≤ walkProb μ n (-1) := by
    have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans hN₁ hn
    have hMa : (1 : ℝ) ≤ (1 / a 1) * a n := by
      have h1 : 0 < a 1 := hdom.pos 1 le_rfl
      have hle : a 1 ≤ a n := hdom.monotone hn1
      rw [one_div_mul_eq_div]
      exact (one_le_div h1).2 hle
    have hres := hlow n 1 hnN le_rfl (by simpa using hMa)
    have hratio : c₂K / Real.sqrt n = c₂ / a n := by
      have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
      rw [show a n = K * Real.sqrt n from rfl]
      dsimp only [c₂K]
      field_simp [hK.ne', hsn.ne']
    rw [hratio]
    simpa using hres
  let S : Finset ℕ := Finset.Icc 1 N₁
  have hSne : S.Nonempty := ⟨1, by simp [S, hN₁]⟩
  let w : ℕ → ℝ := fun n => walkProb μ n (-1) * Real.sqrt n
  let c₁ : ℝ := S.inf' hSne w
  have hc₁_pos : 0 < c₁ := by
    rw [show c₁ = S.inf' hSne w from rfl, Finset.lt_inf'_iff]
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    exact mul_pos (h.walkProb_neg_one_pos hn1)
      (Real.sqrt_pos.mpr (by exact_mod_cast hn1))
  let c : ℝ := min c₁ c₂K
  have hc_pos : 0 < c := lt_min hc₁_pos hc₂K
  refine ⟨c, hc_pos, fun N hN => ?_⟩
  by_cases hNle : N ≤ N₁
  · have hmem : N ∈ S := Finset.mem_Icc.2 ⟨hN, hNle⟩
    have hle : c ≤ w N := by
      have hc_le : c ≤ c₁ := min_le_left _ _
      have hc₁le : c₁ ≤ w N := by
        rw [show c₁ = S.inf' hSne w from rfl, Finset.inf'_le_iff]
        exact ⟨N, hmem, le_rfl⟩
      exact le_trans hc_le hc₁le
    have hsn : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
    rw [div_le_iff₀ hsn]
    simpa [w] using hle
  · have hNgt : N₁ < N := lt_of_not_ge hNle
    have hle : c ≤ c₂K := min_le_right _ _
    have hsn : 0 ≤ Real.sqrt N := Real.sqrt_nonneg N
    calc c / Real.sqrt N ≤ c₂K / Real.sqrt N := div_le_div_of_nonneg_right hle hsn
      _ ≤ walkProb μ N (-1) := hlow_large N (le_of_lt hNgt)

end BrownianMap

