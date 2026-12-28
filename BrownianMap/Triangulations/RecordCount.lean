/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.ContourDefs
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Records on dyadic intervals
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.StableTrees
open scoped ENNReal NNReal

namespace BrownianMap

/-- The number of records is subadditive when an interval is split. -/
theorem recordCount_le_add (W : ℕ → ℤ) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    recordCount W i k ≤ recordCount W i j + recordCount W j k := by
  classical
  unfold recordCount
  let S := (Finset.Ioc i k).filter fun t => ∀ l ∈ Finset.Icc t k, W t ≤ W l
  let A := (Finset.Ioc i j).filter fun t => ∀ l ∈ Finset.Icc t j, W t ≤ W l
  let B := (Finset.Ioc j k).filter fun t => ∀ l ∈ Finset.Icc t k, W t ≤ W l
  change S.card ≤ A.card + B.card
  have _hik : i ≤ k := hij.trans hjk
  have hsub : S ⊆ A ∪ B := by
    intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨htI, hmin⟩ := ht
    have hit : i < t := (Finset.mem_Ioc.mp htI).1
    have htk : t ≤ k := (Finset.mem_Ioc.mp htI).2
    by_cases htj : t ≤ j
    · refine Finset.mem_union_left _ ?_
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_Ioc.mpr ⟨hit, htj⟩, ?_⟩
      intro l hl
      have hl' := Finset.mem_Icc.mp hl
      exact hmin l (Finset.mem_Icc.mpr ⟨hl'.1, hl'.2.trans hjk⟩)
    · have hjt : j < t := Nat.lt_of_not_ge htj
      refine Finset.mem_union_right _ ?_
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_Ioc.mpr ⟨hjt, htk⟩, hmin⟩
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le A B)

private lemma cyclicWindow_length (l : List ℕ) (a r : ℕ) :
    (cyclicWindow l a r).length = r := by
  simp [cyclicWindow]

private lemma cyclicWindow_getD (l : List ℕ) (a r i : ℕ) (hi : i < r) :
    (cyclicWindow l a r).getD i 0 = l.getD ((a + i) % l.length) 0 := by
  have hlen : i < (cyclicWindow l a r).length := by
    simp [cyclicWindow, hi]
  rw [List.getD_eq_getElem (cyclicWindow l a r) 0 hlen]
  simp [cyclicWindow]

private lemma cyclicWalk_window_add (l : List ℕ) (a r m : ℕ) (hm : m ≤ r) :
    cyclicWalk l (a + m) = cyclicWalk l a + cyclicWalk (cyclicWindow l a r) m := by
  unfold cyclicWalk
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have him : i < m := Finset.mem_range.mp hi
  have hir : i < r := lt_of_lt_of_le him hm
  have hlen : i < (cyclicWindow l a r).length := by
    simpa [cyclicWindow_length] using hir
  rw [Nat.mod_eq_of_lt hlen, cyclicWindow_getD l a r i hir]

/-- The number of records on `(i, j]` depends only on the values of the walk there. -/
theorem recordCount_congr {U V : ℕ → ℤ} {i j : ℕ}
    (h : ∀ k, i < k → k ≤ j → U k = V k) :
    recordCount U i j = recordCount V i j := by
  classical
  unfold recordCount
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
  refine and_congr_right fun hk => ?_
  obtain ⟨hik, hkj⟩ := hk
  constructor
  · intro hmin l hl
    rw [← h k hik hkj, ← h l (lt_of_lt_of_le hik hl.1) hl.2]
    exact hmin l hl
  · intro hmin l hl
    rw [h k hik hkj, h l (lt_of_lt_of_le hik hl.1) hl.2]
    exact hmin l hl

/-- Adding a constant to a walk does not change its numbers of records. -/
theorem recordCount_add_const (U : ℕ → ℤ) (c : ℤ) (i j : ℕ) :
    recordCount (fun k => U k + c) i j = recordCount U i j := by
  classical
  unfold recordCount
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
  refine and_congr_right fun _hk => ?_
  constructor
  · intro hmin l hl
    have h' := hmin l hl
    omega
  · intro hmin l hl
    have h' := hmin l hl
    omega

/-- The records of a walk read from time `a` on are those of the walk in the shifted window. -/
theorem recordCount_shift (W : ℕ → ℤ) (a i j : ℕ) :
    recordCount (fun m => W (a + m)) i j = recordCount W (a + i) (a + j) := by
  classical
  unfold recordCount
  refine Finset.card_bij (fun k _ => a + k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hk ⊢
    obtain ⟨⟨hik, hkj⟩, hmin⟩ := hk
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    intro u hu
    obtain ⟨hau, huR⟩ := hu
    have hul : k ≤ u - a ∧ u - a ≤ j := by omega
    have hmin' := hmin (u - a) hul
    have hu' : a + (u - a) = u := by omega
    simpa [hu'] using hmin'
  · intro k1 _hk1 k2 _hk2 heq
    omega
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hu
    obtain ⟨⟨hau, hur⟩, hmin⟩ := hu
    refine ⟨u - a, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    intro l hl
    obtain ⟨hkl, hlr⟩ := hl
    have hmem : u ≤ a + l ∧ a + l ≤ a + j := by omega
    have hmin' := hmin (a + l) hmem
    have hu' : a + (u - a) = u := by omega
    simpa [hu'] using hmin'

/-- The records of a periodic walk in the window that starts at `a` are those of the walk whose
steps are read from `a` on, in the window that starts at `0`. -/
theorem recordCount_cyclicWalk (l : List ℕ) (a r : ℕ) :
    recordCount (cyclicWalk l) a (a + r) = recordCount (cyclicWalk (cyclicWindow l a r)) 0 r := by
  let U : ℕ → ℤ := fun m => cyclicWalk l (a + m)
  let c : ℤ := cyclicWalk l a
  have h1 : recordCount (cyclicWalk (cyclicWindow l a r)) 0 r =
      recordCount (fun m => U m - c) 0 r := by
    apply recordCount_congr
    intro m _hm0 hmr
    have hw := cyclicWalk_window_add l a r m hmr
    dsimp [U, c]
    omega
  calc
    recordCount (cyclicWalk l) a (a + r) = recordCount U 0 r :=
      (recordCount_shift (cyclicWalk l) a 0 r).symm
    _ = recordCount (fun m => U m + (-c)) 0 r :=
      (recordCount_add_const U (-c) 0 r).symm
    _ = recordCount (fun m => U m - c) 0 r := by simp [sub_eq_add_neg]
    _ = recordCount (cyclicWalk (cyclicWindow l a r)) 0 r := h1.symm

private noncomputable def dyadicSum (α B : ℝ) (r : ℕ) : ℝ :=
  ∑ s ∈ Finset.range r, B * ((2 : ℝ) ^ s) ^ α

private lemma dyadicTerm_nonneg {α B : ℝ} (hB : 0 ≤ B) (r : ℕ) :
    0 ≤ B * ((2 : ℝ) ^ r) ^ α :=
  mul_nonneg hB (Real.rpow_nonneg (pow_nonneg (by norm_num) r) α)

private lemma dyadicSum_nonneg {α B : ℝ} (hB : 0 ≤ B) (r : ℕ) :
    0 ≤ dyadicSum α B r := by
  unfold dyadicSum
  exact Finset.sum_nonneg fun s _ => dyadicTerm_nonneg hB s

private lemma dyadicSum_mono {α B : ℝ} (hB : 0 ≤ B) {r t : ℕ} (h : r ≤ t) :
    dyadicSum α B r ≤ dyadicSum α B t := by
  unfold dyadicSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    fun s _ _ => dyadicTerm_nonneg hB s

private lemma dyadicSum_succ (α B : ℝ) (r : ℕ) :
    dyadicSum α B (r + 1) = dyadicSum α B r + B * ((2 : ℝ) ^ r) ^ α := by
  unfold dyadicSum
  rw [Finset.sum_range_succ]

private lemma dyadicSum_le_geom {α : ℝ} (hα : 0 < α) {B : ℝ} (hB : 0 ≤ B) (r : ℕ) :
    dyadicSum α B (r + 1) ≤
      B * (((2 : ℝ) ^ r) ^ α / (1 - (2 : ℝ) ^ (-α))) := by
  have hX1 : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have hXpos : 0 < (2 : ℝ) ^ α := lt_trans zero_lt_one hX1
  have hYnonneg : 0 ≤ ((2 : ℝ) ^ α)⁻¹ := inv_nonneg.mpr hXpos.le
  have hYlt : ((2 : ℝ) ^ α)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hX1
  have hterm (s : ℕ) : ((2 : ℝ) ^ s) ^ α = ((2 : ℝ) ^ α) ^ s := by
    rw [← Real.rpow_natCast (2 : ℝ) s]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [mul_comm (s : ℝ) α]
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Real.rpow_natCast]
  have hfac (j : ℕ) (hj : j < r + 1) :
      ((2 : ℝ) ^ α) ^ (r - j) =
        ((2 : ℝ) ^ α) ^ r * (((2 : ℝ) ^ α)⁻¹) ^ j := by
    have hjr : j ≤ r := by omega
    rw [pow_sub₀ ((2 : ℝ) ^ α) hXpos.ne' hjr]
    rw [inv_pow]
  have hsum :
      ∑ s ∈ Finset.range (r + 1), ((2 : ℝ) ^ s) ^ α ≤
        ((2 : ℝ) ^ α) ^ r / (1 - ((2 : ℝ) ^ α)⁻¹) := by
    calc
      ∑ s ∈ Finset.range (r + 1), ((2 : ℝ) ^ s) ^ α
          = ∑ s ∈ Finset.range (r + 1), ((2 : ℝ) ^ α) ^ s :=
              Finset.sum_congr rfl fun s _ => hterm s
      _ = ∑ j ∈ Finset.range (r + 1), ((2 : ℝ) ^ α) ^ (r + 1 - 1 - j) :=
              (Finset.sum_range_reflect (fun j => ((2 : ℝ) ^ α) ^ j) (r + 1)).symm
      _ = ∑ j ∈ Finset.range (r + 1), ((2 : ℝ) ^ α) ^ (r - j) := by
              apply Finset.sum_congr rfl
              intro j hj
              rfl
      _ = ∑ j ∈ Finset.range (r + 1),
              ((2 : ℝ) ^ α) ^ r * (((2 : ℝ) ^ α)⁻¹) ^ j :=
              Finset.sum_congr rfl fun j hj => hfac j (Finset.mem_range.mp hj)
      _ = ((2 : ℝ) ^ α) ^ r * ∑ j ∈ Finset.range (r + 1), (((2 : ℝ) ^ α)⁻¹) ^ j := by
              rw [Finset.mul_sum]
      _ ≤ ((2 : ℝ) ^ α) ^ r * (1 / (1 - ((2 : ℝ) ^ α)⁻¹)) := by
              apply mul_le_mul_of_nonneg_left _ (pow_nonneg hXpos.le r)
              have hg := geom_sum_Ico_le_of_lt_one (x := ((2 : ℝ) ^ α)⁻¹)
                hYnonneg hYlt (m := 0) (n := r + 1)
              simpa using hg
      _ = ((2 : ℝ) ^ α) ^ r / (1 - ((2 : ℝ) ^ α)⁻¹) := by
              rw [mul_one_div]
  calc
    dyadicSum α B (r + 1)
        = B * ∑ s ∈ Finset.range (r + 1), ((2 : ℝ) ^ s) ^ α := by
            unfold dyadicSum
            rw [Finset.mul_sum]
    _ ≤ B * (((2 : ℝ) ^ α) ^ r / (1 - ((2 : ℝ) ^ α)⁻¹)) :=
            mul_le_mul_of_nonneg_left hsum hB
    _ = B * (((2 : ℝ) ^ r) ^ α / (1 - (2 : ℝ) ^ (-α))) := by
            rw [← hterm r, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) α]

private lemma recordCount_aligned_left_strict
    (W : ℕ → ℤ) {N : ℕ} {α B : ℝ} (hD : DyadicBound W N α B) (hB : 0 ≤ B)
    {r a j : ℕ} (hrN : 2 ^ r ≤ N) (hi : a * 2 ^ r ≤ j)
    (hj : j < a * 2 ^ r + 2 ^ r) (hjN : j ≤ 2 * N) :
    (recordCount W (a * 2 ^ r) j : ℝ) ≤ dyadicSum α B r := by
  induction r generalizing a j with
  | zero =>
      have hj_eq : j = a * 2 ^ 0 := by
        norm_num at hi hj ⊢
        omega
      rw [hj_eq]
      simp [recordCount, dyadicSum]
  | succ r ih =>
      have hrN' : 2 ^ r ≤ N :=
        le_trans (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_succ r)) hrN
      let b : ℕ := 2 * a
      have hb_eq : a * 2 ^ (r + 1) = b * 2 ^ r := by
        dsimp [b]
        rw [pow_succ]
        ring
      have hpow_succ : 2 ^ (r + 1) = 2 * 2 ^ r := by
        rw [pow_succ]
        ring
      have hlt_m : j < b * 2 ^ r + 2 ^ r + 2 ^ r := by
        calc
          j < a * 2 ^ (r + 1) + 2 ^ (r + 1) := hj
          _ = b * 2 ^ r + 2 ^ r + 2 ^ r := by
                rw [hb_eq, hpow_succ]
                ring
      by_cases hjm : j < b * 2 ^ r + 2 ^ r
      · have h := ih hrN'
          (a := b) (j := j) (by simpa [hb_eq] using hi) hjm hjN
        calc
          (recordCount W (a * 2 ^ (r + 1)) j : ℝ)
              = (recordCount W (b * 2 ^ r) j : ℝ) := by rw [hb_eq]
          _ ≤ dyadicSum α B r := h
          _ ≤ dyadicSum α B (r + 1) := dyadicSum_mono hB (Nat.le_succ r)
      · have hmj : b * 2 ^ r + 2 ^ r ≤ j := le_of_not_gt hjm
        have hm_eq : (b + 1) * 2 ^ r = b * 2 ^ r + 2 ^ r := by
          rw [Nat.add_mul, one_mul]
        rcases lt_or_eq_of_le hmj with hjlt | hjeq
        · have hsubNat := recordCount_le_add W (i := a * 2 ^ (r + 1))
              (j := b * 2 ^ r + 2 ^ r) (k := j)
              (by rw [hb_eq]; exact Nat.le_add_right _ _) (le_of_lt hjlt)
          have hsub : (recordCount W (a * 2 ^ (r + 1)) j : ℝ) ≤
              (recordCount W (a * 2 ^ (r + 1)) (b * 2 ^ r + 2 ^ r) : ℝ) +
                (recordCount W (b * 2 ^ r + 2 ^ r) j : ℝ) := by
            exact_mod_cast hsubNat
          have hfullD := hD r b hrN (by
            rw [hm_eq]
            exact le_trans (le_of_lt hjlt) hjN)
          have hfull : (recordCount W (a * 2 ^ (r + 1)) (b * 2 ^ r + 2 ^ r) : ℝ) ≤
              B * ((2 : ℝ) ^ r) ^ α := by
            rw [hb_eq]
            simpa [hm_eq] using hfullD
          have hrest : (recordCount W (b * 2 ^ r + 2 ^ r) j : ℝ) ≤
              dyadicSum α B r := by
            have h := ih hrN'
              (a := b + 1) (j := j) (by
                rw [hm_eq]
                exact le_of_lt hjlt) (by
                rw [hm_eq]
                exact hlt_m) hjN
            simpa [hm_eq] using h
          rw [dyadicSum_succ]
          linarith [dyadicSum_nonneg (α := α) hB r]
        · have hdir := hD r b hrN (by
            rw [hm_eq]
            exact le_trans (le_of_eq hjeq) hjN)
          have hdir' : (recordCount W (b * 2 ^ r) j : ℝ) ≤ B * ((2 : ℝ) ^ r) ^ α := by
            rw [hm_eq, hjeq] at hdir
            exact hdir
          rw [hb_eq, dyadicSum_succ]
          linarith [hdir', dyadicSum_nonneg (α := α) hB r]

private lemma recordCount_aligned_right_strict
    (W : ℕ → ℤ) {N : ℕ} {α B : ℝ} (hD : DyadicBound W N α B) (hB : 0 ≤ B)
    {r a i : ℕ} (hrN : 2 ^ r ≤ N) (hi : i ≤ a * 2 ^ r)
    (hj : a * 2 ^ r < i + 2 ^ r) (hjN : a * 2 ^ r ≤ 2 * N) :
    (recordCount W i (a * 2 ^ r) : ℝ) ≤ dyadicSum α B r := by
  induction r generalizing a i with
  | zero =>
      have hi_eq : i = a * 2 ^ 0 := by
        norm_num at hi hj ⊢
        omega
      rw [hi_eq]
      simp [recordCount, dyadicSum]
  | succ r ih =>
      have hrN' : 2 ^ r ≤ N :=
        le_trans (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_succ r)) hrN
      by_cases ha0 : a = 0
      · subst ha0
        have hi0 : i = 0 := by
          norm_num at hi ⊢
          omega
        subst hi0
        simpa [recordCount] using dyadicSum_nonneg (α := α) hB (r + 1)
      · have hapos : 0 < a := Nat.pos_of_ne_zero ha0
        let b : ℕ := 2 * a - 1
        have hb1 : b + 1 = 2 * a := by
          dsimp [b]
          omega
        have hpow_succ : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by
          rw [pow_succ]
          ring
        have hb_eq : a * 2 ^ (r + 1) = (b + 1) * 2 ^ r := by
          rw [hb1, pow_succ]
          ring
        have hm_eq : (b + 1) * 2 ^ r = b * 2 ^ r + 2 ^ r := by
          rw [Nat.add_mul, one_mul]
        have hij : i ≤ b * 2 ^ r + 2 ^ r := by
          rw [← hm_eq, ← hb_eq]
          exact hi
        have hcond_m : b * 2 ^ r < i + 2 ^ r := by
          rw [hb_eq, hm_eq, hpow_succ] at hj
          omega
        have hconstraint_b : b * 2 ^ r ≤ 2 * N := by
          calc
            b * 2 ^ r ≤ b * 2 ^ r + 2 ^ r := Nat.le_add_right _ _
            _ = (b + 1) * 2 ^ r := hm_eq.symm
            _ = a * 2 ^ (r + 1) := hb_eq.symm
            _ ≤ 2 * N := hjN
        have hconstraint_b1 : (b + 1) * 2 ^ r ≤ 2 * N := by
          simpa [hb_eq] using hjN
        by_cases hmi : b * 2 ^ r < i
        · have h := ih hrN'
            (a := b + 1) (i := i) (by rw [hm_eq]; exact hij)
            (by
              rw [hm_eq]
              exact Nat.add_lt_add_right hmi (2 ^ r)) (by simpa [hb_eq] using hjN)
          have h' : (recordCount W i (a * 2 ^ (r + 1)) : ℝ) ≤ dyadicSum α B r := by
            simpa [hb_eq] using h
          exact le_trans h' (dyadicSum_mono hB (Nat.le_succ r))
        · have hmi_le : i ≤ b * 2 ^ r := le_of_not_gt hmi
          rcases eq_or_lt_of_le hmi_le with hieq | hilt
          · have hDarg := hD r b hrN hconstraint_b1
            have hDarg' : (recordCount W i (a * 2 ^ (r + 1)) : ℝ) ≤
                B * ((2 : ℝ) ^ r) ^ α := by
              rw [← hieq, ← hb_eq] at hDarg
              exact hDarg
            have hterm_le : B * ((2 : ℝ) ^ r) ^ α ≤ dyadicSum α B (r + 1) := by
              rw [dyadicSum_succ]
              linarith [dyadicSum_nonneg (α := α) hB r]
            exact le_trans hDarg' hterm_le
          · have hsubNat := recordCount_le_add W
                (i := i) (j := b * 2 ^ r) (k := a * 2 ^ (r + 1))
                hmi_le (by rw [hb_eq, hm_eq]; exact Nat.le_add_right _ _)
            have hsub : (recordCount W i (a * 2 ^ (r + 1)) : ℝ) ≤
                (recordCount W i (b * 2 ^ r) : ℝ) +
                  (recordCount W (b * 2 ^ r) (a * 2 ^ (r + 1)) : ℝ) := by
              exact_mod_cast hsubNat
            have hleft := ih hrN'
              (a := b) (i := i) (le_of_lt hilt) hcond_m hconstraint_b
            have hrightD := hD r b hrN hconstraint_b1
            have hright : (recordCount W (b * 2 ^ r) (a * 2 ^ (r + 1)) : ℝ) ≤
                B * ((2 : ℝ) ^ r) ^ α := by
              rw [hb_eq]
              exact hrightD
            rw [dyadicSum_succ]
            linarith [dyadicSum_nonneg (α := α) hB r]

private lemma recordCount_mul_blocks_le
    (W : ℕ → ℤ) {N : ℕ} {α B : ℝ} (hD : DyadicBound W N α B)
    {r a t : ℕ} (hr : 2 ^ (r + 1) ≤ N)
    (htN : (a + t) * 2 ^ r ≤ 2 * N) :
    (recordCount W (a * 2 ^ r) ((a + t) * 2 ^ r) : ℝ) ≤
      (t : ℝ) * (B * ((2 : ℝ) ^ r) ^ α) := by
  induction t generalizing a with
  | zero =>
      simp [recordCount]
  | succ t ih =>
      have hcoeff : a + (t + 1) = a + t + 1 := by omega
      have htN' : (a + t) * 2 ^ r ≤ 2 * N := by
        exact le_trans (Nat.mul_le_mul_right _ (by omega)) htN
      have htN2 : (a + t + 1) * 2 ^ r ≤ 2 * N := by
        simpa [hcoeff] using htN
      have h1 := ih (a := a) htN'
      have hlast : (recordCount W ((a + t) * 2 ^ r) ((a + t + 1) * 2 ^ r) : ℝ) ≤
          B * ((2 : ℝ) ^ r) ^ α := hD r (a + t) hr htN2
      have hsplitNat := recordCount_le_add W
        (i := a * 2 ^ r) (j := (a + t) * 2 ^ r) (k := (a + t + 1) * 2 ^ r)
        (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
      have hsplit : (recordCount W (a * 2 ^ r) ((a + t + 1) * 2 ^ r) : ℝ) ≤
          (recordCount W (a * 2 ^ r) ((a + t) * 2 ^ r) : ℝ) +
            (recordCount W ((a + t) * 2 ^ r) ((a + t + 1) * 2 ^ r) : ℝ) := by
        exact_mod_cast hsplitNat
      rw [hcoeff]
      push_cast
      linarith

private lemma recordCount_multiple_right_le
    (W : ℕ → ℤ) {N : ℕ} {α B : ℝ} (hD : DyadicBound W N α B) (hB : 0 ≤ B)
    {r a i : ℕ} (hrN : 2 ^ (r + 1) ≤ N) (hi : i ≤ a * 2 ^ r)
    (hlen : a * 2 ^ r ≤ i + 2 ^ r) (hjN : a * 2 ^ r ≤ 2 * N) :
    (recordCount W i (a * 2 ^ r) : ℝ) ≤ dyadicSum α B (r + 1) := by
  have hrN' : 2 ^ r ≤ N :=
    le_trans (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_succ r)) hrN
  have hd : a * 2 ^ r - i ≤ 2 ^ r := by omega
  rcases lt_or_eq_of_le hd with hlt | heq
  · have hstrict := recordCount_aligned_right_strict W hD hB hrN' hi (by omega) hjN
    exact le_trans hstrict (dyadicSum_mono hB (Nat.le_succ r))
  · have hqpos : 0 < 2 ^ r := pow_pos (by norm_num) r
    have ha_ne : a ≠ 0 := by
      intro ha
      subst ha
      simp at heq
      omega
    have ha_eq : a = (a - 1) + 1 := by omega
    have hj_eq : a * 2 ^ r = i + 2 ^ r := by omega
    have hi_eq : i = (a - 1) * 2 ^ r := by
      calc
        i = a * 2 ^ r - 2 ^ r := by omega
        _ = (a - 1) * 2 ^ r := by rw [Nat.sub_mul, one_mul]
    have hconstraint : ((a - 1) + 1) * 2 ^ r ≤ 2 * N := by
      rwa [← ha_eq]
    have hDarg := hD r (a - 1) hrN hconstraint
    rw [← hi_eq, ← ha_eq] at hDarg
    have hterm_le : B * ((2 : ℝ) ^ r) ^ α ≤ dyadicSum α B (r + 1) := by
      rw [dyadicSum_succ]
      linarith [dyadicSum_nonneg (α := α) hB r]
    exact le_trans hDarg hterm_le

private lemma recordCount_multiple_left_le
    (W : ℕ → ℤ) {N : ℕ} {α B : ℝ} (hD : DyadicBound W N α B) (hB : 0 ≤ B)
    {r a j : ℕ} (hrN : 2 ^ (r + 1) ≤ N) (hi : a * 2 ^ r ≤ j)
    (hlen : j ≤ a * 2 ^ r + 2 ^ r) (hjN : j ≤ 2 * N) :
    (recordCount W (a * 2 ^ r) j : ℝ) ≤ dyadicSum α B (r + 1) := by
  have hrN' : 2 ^ r ≤ N :=
    le_trans (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_succ r)) hrN
  have hd : j - a * 2 ^ r ≤ 2 ^ r := by omega
  rcases lt_or_eq_of_le hd with hlt | heq
  · have hstrict := recordCount_aligned_left_strict W hD hB hrN' hi (by omega) hjN
    exact le_trans hstrict (dyadicSum_mono hB (Nat.le_succ r))
  · have hj_eq : j = (a + 1) * 2 ^ r := by
      have h' : j = a * 2 ^ r + 2 ^ r := by omega
      rw [h', Nat.add_mul, one_mul]
    have hconstraint : (a + 1) * 2 ^ r ≤ 2 * N := by
      rwa [← hj_eq]
    have hDarg := hD r a hrN hconstraint
    rw [← hj_eq] at hDarg
    have hterm_le : B * ((2 : ℝ) ^ r) ^ α ≤ dyadicSum α B (r + 1) := by
      rw [dyadicSum_succ]
      linarith [dyadicSum_nonneg (α := α) hB r]
    exact le_trans hDarg hterm_le

private lemma recordCount_lt_four_blocks
    (W : ℕ → ℤ) {N : ℕ} {α B : ℝ} (hD : DyadicBound W N α B) (hB : 0 ≤ B)
    {r i j : ℕ} (hrN : 2 ^ (r + 1) ≤ N) (hij : i ≤ j)
    (hid : 2 ^ r ≤ j - i) (hjd : j - i < 4 * 2 ^ r) (hjN : j ≤ 2 * N) :
    (recordCount W i j : ℝ) ≤ 6 * dyadicSum α B (r + 1) := by
  classical
  let q := 2 ^ r
  have hqpos : 0 < q := by
    dsimp [q]
    exact pow_pos (by norm_num) r
  let a0 : ℕ := i / q + 1
  let m : ℕ := a0 * q
  have him : i < m := by
    have h := Nat.lt_mul_div_succ i hqpos
    dsimp [m, a0]
    rw [mul_comm]
    exact h
  have hmi : m ≤ i + q := by
    dsimp [m, a0]
    calc
      (i / q + 1) * q = i / q * q + q := by rw [Nat.add_mul, one_mul]
      _ ≤ i + q := Nat.add_le_add_right (Nat.div_mul_le_self i q) q
  have hmj : m ≤ j := by
    have hq_le : q ≤ j - i := by
      dsimp [q]
      exact hid
    have hiq : i + q ≤ j := by omega
    exact hmi.trans hiq
  have hm_eq : m = a0 * 2 ^ r := by
    dsimp [m, q]
  have hleft : (recordCount W i m : ℝ) ≤ dyadicSum α B (r + 1) := by
    have h := recordCount_multiple_right_le W hD hB (r := r) (a := a0) (i := i)
      hrN (by rw [← hm_eq]; exact le_of_lt him)
      (by rw [← hm_eq]; exact hmi)
      (by rw [← hm_eq]; exact hmj.trans hjN)
    simpa [hm_eq] using h
  let d0 : ℕ := j - m
  let t : ℕ := d0 / q
  let e : ℕ := (a0 + t) * q
  have he_eq : e = m + t * q := by
    dsimp [e, m]
    rw [Nat.add_mul]
  have hej : e ≤ j := by
    rw [he_eq]
    have hdiv : t * q ≤ d0 := by
      dsimp [t]
      exact Nat.div_mul_le_self d0 q
    have hd0 : d0 = j - m := rfl
    omega
  have htail : j - e < q := by
    have hsub : j - e = d0 - t * q := by
      rw [he_eq]
      dsimp [d0]
      omega
    have hmod : d0 - t * q = d0 % q := by
      dsimp [t]
      rw [Nat.mod_eq_sub_div_mul]
    rw [hsub, hmod]
    exact Nat.mod_lt d0 hqpos
  have hblocks := recordCount_mul_blocks_le W hD (r := r) (a := a0) (t := t) hrN
    (by
      have hle : e ≤ 2 * N := hej.trans hjN
      simpa [e, q] using hle)
  have hblocks' : (recordCount W m e : ℝ) ≤
      (t : ℝ) * (B * ((2 : ℝ) ^ r) ^ α) := by
    simpa [m, e, q] using hblocks
  have htailbound : (recordCount W e j : ℝ) ≤ dyadicSum α B r := by
    have hrN' : 2 ^ r ≤ N :=
      le_trans (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_succ r)) hrN
    have h := recordCount_aligned_left_strict W hD hB (r := r) (a := a0 + t) (j := j)
      hrN' (by simpa [e, q] using hej)
      (by
        have h' : j < e + q := by omega
        simpa [e, q] using h') hjN
    exact h
  have hsub1 : (recordCount W i j : ℝ) ≤
      (recordCount W i e : ℝ) + (recordCount W e j : ℝ) := by
    have hie : i ≤ e := le_trans (le_of_lt him) (by rw [he_eq]; exact Nat.le_add_right _ _)
    exact_mod_cast recordCount_le_add W hie hej
  have hsub2 : (recordCount W i e : ℝ) ≤
      (recordCount W i m : ℝ) + (recordCount W m e : ℝ) := by
    have hme : m ≤ e := by rw [he_eq]; exact Nat.le_add_right _ _
    exact_mod_cast recordCount_le_add W (le_of_lt him) hme
  have ht4 : t < 4 := by
    dsimp [t]
    rw [Nat.div_lt_iff_lt_mul hqpos]
    have hdm : d0 < 4 * q := by
      dsimp [d0]
      have hlt : j - m < j - i := by omega
      have h4 : j - i < 4 * q := by simpa [q] using hjd
      exact lt_trans hlt h4
    exact hdm
  have ht3 : t ≤ 3 := by omega
  have ht3R : (t : ℝ) ≤ 3 := by exact_mod_cast ht3
  have hterm_nonneg : 0 ≤ B * ((2 : ℝ) ^ r) ^ α := dyadicTerm_nonneg hB r
  have hsum : (recordCount W i j : ℝ) ≤
      dyadicSum α B (r + 1) + (t : ℝ) * (B * ((2 : ℝ) ^ r) ^ α) +
        dyadicSum α B r := by
    linarith
  have htterm : (t : ℝ) * (B * ((2 : ℝ) ^ r) ^ α) ≤
      3 * (B * ((2 : ℝ) ^ r) ^ α) :=
    mul_le_mul_of_nonneg_right ht3R hterm_nonneg
  rw [dyadicSum_succ α B r] at hsum
  rw [dyadicSum_succ]
  linarith [hsum, htterm, dyadicSum_nonneg (α := α) hB r, hterm_nonneg]

/-- Chaining: dyadic intervals suffice. -/
theorem exists_recordCount_le_of_dyadicBound {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ (W : ℕ → ℤ) (B : ℝ), 0 ≤ B → DyadicBound W N α B →
      ∀ i j : ℕ, i ≤ j → j ≤ i + N → j ≤ 2 * N →
        (recordCount W i j : ℝ) ≤ C * B * ((j : ℝ) - i) ^ α := by
  let C : ℝ := 6 / (1 - (2 : ℝ) ^ (-α))
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-α) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) α]
    have hX1 : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
    have hinv : ((2 : ℝ) ^ α)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hX1
    linarith
  have hC : 0 ≤ C := div_nonneg (by norm_num) hden_pos.le
  refine ⟨C, hC, ?_⟩
  intro N hN W B hB hD i j hij hjN1 hjN2
  by_cases hd0 : j - i = 0
  · have hji : j = i := by omega
    subst hji
    simp [recordCount, Real.zero_rpow hα.ne']
  · have hLpos : 0 < Nat.log 2 N := Nat.log_pos (by norm_num) hN
    let R : ℕ := Nat.log 2 N - 1
    have hR1 : R + 1 = Nat.log 2 N := by
      dsimp [R]
      omega
    have hpowR : 2 ^ (R + 1) ≤ N := by
      rw [hR1]
      exact Nat.pow_log_le_self 2 (by omega)
    have hNlt : N < 2 ^ (R + 2) := by
      have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
      have hR2 : R + 2 = (Nat.log 2 N) + 1 := by
        dsimp [R]
        omega
      rwa [hR2]
    let d : ℕ := j - i
    have hdpos : 0 < d := by
      dsimp [d]
      omega
    let k : ℕ := Nat.log 2 d
    let r : ℕ := min k R
    have hrR : r ≤ R := Nat.min_le_right k R
    have hrk : r ≤ k := Nat.min_le_left k R
    have h2r_le_d : 2 ^ r ≤ d := by
      exact le_trans (Nat.pow_le_pow_right (by norm_num : 0 < 2) hrk)
        (Nat.pow_log_le_self 2 (by omega))
    have hd_lt_4q : d < 4 * 2 ^ r := by
      by_cases hle : k ≤ R
      · have hrk_eq : r = k := by
          dsimp [r]
          omega
        have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
        rw [hrk_eq]
        calc
          d < 2 ^ (k + 1) := h
          _ = 2 * 2 ^ k := by rw [pow_succ]; ring
          _ < 4 * 2 ^ k := Nat.mul_lt_mul_of_pos_right (by norm_num : 2 < 4)
            (pow_pos (by norm_num) k)
      · have hR_eq : r = R := by
          dsimp [r]
          omega
        have hdN : d ≤ N := by
          dsimp [d]
          omega
        rw [hR_eq]
        calc
          d ≤ N := hdN
          _ < 2 ^ (R + 2) := hNlt
          _ = 4 * 2 ^ R := by rw [pow_add]; ring
    have hrN : 2 ^ (r + 1) ≤ N := by
      exact le_trans (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_succ hrR)) hpowR
    have hgen : (recordCount W i j : ℝ) ≤ 6 * dyadicSum α B (r + 1) :=
      recordCount_lt_four_blocks W hD hB hrN hij
        (by simpa [d] using h2r_le_d) (by simpa [d] using hd_lt_4q) hjN2
    have hgeom := dyadicSum_le_geom hα hB r
    have hmul1 : 6 * dyadicSum α B (r + 1) ≤
        6 * (B * (((2 : ℝ) ^ r) ^ α / (1 - (2 : ℝ) ^ (-α)))) :=
      mul_le_mul_of_nonneg_left hgeom (by norm_num)
    have hrewrite : 6 * (B * (((2 : ℝ) ^ r) ^ α / (1 - (2 : ℝ) ^ (-α)))) =
        C * B * (((2 : ℝ) ^ r) ^ α) := by
      dsimp [C]
      field_simp [hden_pos.ne']
    have hq_le_dR : ((2 : ℝ) ^ r) ≤ (d : ℝ) := by
      simpa using (Nat.cast_le (α := ℝ).mpr h2r_le_d)
    have hpow_le : (((2 : ℝ) ^ r) ^ α) ≤ (d : ℝ) ^ α :=
      Real.rpow_le_rpow (pow_nonneg (by norm_num) r) hq_le_dR hα.le
    have hmul2 : C * B * (((2 : ℝ) ^ r) ^ α) ≤ C * B * (d : ℝ) ^ α :=
      mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hC hB)
    have hd_cast : (d : ℝ) = (j : ℝ) - i := by
      dsimp [d]
      exact Nat.cast_sub hij
    calc
      (recordCount W i j : ℝ) ≤ 6 * dyadicSum α B (r + 1) := hgen
      _ ≤ 6 * (B * (((2 : ℝ) ^ r) ^ α / (1 - (2 : ℝ) ^ (-α)))) := hmul1
      _ = C * B * (((2 : ℝ) ^ r) ^ α) := hrewrite
      _ ≤ C * B * (d : ℝ) ^ α := hmul2
      _ = C * B * ((j : ℝ) - i) ^ α := by rw [hd_cast]

end BrownianMap
