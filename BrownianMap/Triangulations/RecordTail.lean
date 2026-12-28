/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.ContourDefs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.List.GetD
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# The number of records of a random walk
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.StableTrees
open scoped Classical ENNReal NNReal

namespace BrownianMap

noncomputable section

/-! ### Combinatorics of the record recursion -/

private def walkList (l : List ℕ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, ((l.getD i 0 : ℤ) - 1)

private def weakRecord (l : List ℕ) (m : ℕ) : Prop :=
  ∀ n ≤ m, walkList l n ≤ walkList l m

private def recStats (d : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | k :: l =>
      if ((k : ℤ) - 1) < (d : ℤ) then
        recStats ((d : ℤ) - ((k : ℤ) - 1)).toNat l
      else
        let rest := recStats 0 l
        (rest.1 + 1, (((k : ℤ) - 1) - (d : ℤ)).toNat + rest.2)

private def recCount (d : ℕ) (l : List ℕ) : ℕ := (recStats d l).1

private def maxGrow (d : ℕ) (l : List ℕ) : ℕ := (recStats d l).2

private lemma walkList_zero (l : List ℕ) : walkList l 0 = 0 := by
  simp [walkList]

private lemma walkList_cons_succ (k : ℕ) (t : List ℕ) (m : ℕ) :
    walkList (k :: t) (m + 1) = ((k : ℤ) - 1) + walkList t m := by
  unfold walkList
  rw [Finset.sum_range_succ']
  have h0 : (k :: t).getD 0 0 = k := rfl
  rw [h0]
  simp only [List.getD_cons_succ]
  rw [add_comm]

private lemma weakRecord_zero (l : List ℕ) : weakRecord l 0 := by
  intro n hn
  rw [Nat.eq_zero_of_le_zero hn]

private lemma recStats_cons (d k : ℕ) (t : List ℕ) :
    recStats d (k :: t) =
      if ((k : ℤ) - 1) < (d : ℤ) then
        recStats ((d : ℤ) - ((k : ℤ) - 1)).toNat t
      else
        let rest := recStats 0 t
        (rest.1 + 1, (((k : ℤ) - 1) - (d : ℤ)).toNat + rest.2) := by
  rw [recStats]

private lemma recCount_cons_of_lt {k : ℕ} {t : List ℕ} {d : ℕ}
    (h : ((k : ℤ) - 1) < (d : ℤ)) :
    recCount d (k :: t) = recCount ((d : ℤ) - ((k : ℤ) - 1)).toNat t := by
  unfold recCount
  rw [recStats_cons]
  simp [h]

private lemma recCount_cons_of_ge {k : ℕ} {t : List ℕ} {d : ℕ}
    (h : ¬ ((k : ℤ) - 1) < (d : ℤ)) :
    recCount d (k :: t) = 1 + recCount 0 t := by
  unfold recCount
  rw [recStats_cons]
  simp [h, add_comm]

private lemma maxGrow_cons_of_lt {k : ℕ} {t : List ℕ} {d : ℕ}
    (h : ((k : ℤ) - 1) < (d : ℤ)) :
    maxGrow d (k :: t) = maxGrow ((d : ℤ) - ((k : ℤ) - 1)).toNat t := by
  unfold maxGrow
  rw [recStats_cons]
  simp [h]

private lemma maxGrow_cons_of_ge {k : ℕ} {t : List ℕ} {d : ℕ}
    (h : ¬ ((k : ℤ) - 1) < (d : ℤ)) :
    maxGrow d (k :: t) = (((k : ℤ) - 1) - (d : ℤ)).toNat + maxGrow 0 t := by
  unfold maxGrow
  rw [recStats_cons]
  simp [h]

private lemma recCount_le_length (d : ℕ) (l : List ℕ) : recCount d l ≤ l.length := by
  induction l generalizing d with
  | nil => simp [recCount, recStats]
  | cons k t ih =>
      by_cases h : ((k : ℤ) - 1) < (d : ℤ)
      · rw [recCount_cons_of_lt h]
        have := ih ((d : ℤ) - ((k : ℤ) - 1)).toNat
        simp only [List.length_cons]
        omega
      · rw [recCount_cons_of_ge h]
        have := ih 0
        simp only [List.length_cons]
        omega

private lemma weakRecord_cons_iff {k : ℕ} {t : List ℕ} {j : ℕ} :
    weakRecord (k :: t) (j + 1) ↔
      ((0 : ℤ) ≤ ((k : ℤ) - 1) + walkList t j) ∧ weakRecord t j := by
  unfold weakRecord
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := h 0 (Nat.zero_le _)
      rw [walkList_zero, walkList_cons_succ] at this
      exact this
    · intro m hm
      have := h (m + 1) (by omega)
      rw [walkList_cons_succ, walkList_cons_succ] at this
      exact add_le_add_iff_left _ |>.mp this
  · rintro ⟨h0, hrec⟩ n hn
    rcases n with _ | m
    · rw [walkList_zero, walkList_cons_succ]
      exact h0
    · have hm : m ≤ j := by omega
      rw [walkList_cons_succ, walkList_cons_succ]
      exact (add_le_add_iff_left _).mpr (hrec m hm)

private lemma cons_gap_iff {k : ℕ} {t : List ℕ} {j d : ℕ} (hrec : weakRecord t j) :
    ((d : ℤ) ≤ ((k : ℤ) - 1) + walkList t j) ↔
      (((if ((k : ℤ) - 1) < (d : ℤ) then ((d : ℤ) - ((k : ℤ) - 1)).toNat else 0 : ℕ)
        : ℤ) ≤ walkList t j) := by
  have hV0 : (0 : ℤ) ≤ walkList t j := by
    have := hrec 0 (Nat.zero_le _)
    rw [walkList_zero] at this
    exact this
  split_ifs with hlt
  · have htoNat : (((d : ℤ) - ((k : ℤ) - 1)).toNat : ℤ) = (d : ℤ) - ((k : ℤ) - 1) := by
      rw [Int.toNat_of_nonneg]
      omega
    rw [htoNat]
    constructor <;> intro h <;> omega
  · constructor
    · intro _; omega
    · intro _; omega

private lemma recCount_eq_card (d : ℕ) (l : List ℕ) :
    recCount d l =
      ((Finset.range l.length).filter fun i =>
        weakRecord l (i + 1) ∧ (d : ℤ) ≤ walkList l (i + 1)).card := by
  induction l generalizing d with
  | nil => simp [recCount, recStats]
  | cons k t ih =>
      let ξ : ℤ := (k : ℤ) - 1
      let d' : ℕ := if ξ < (d : ℤ) then ((d : ℤ) - ξ).toNat else 0
      have hstep : recCount d (k :: t) =
          (if ξ < (d : ℤ) then 0 else 1) + recCount d' t := by
        by_cases h : ξ < (d : ℤ)
        · have hrec := recCount_cons_of_lt (k := k) (t := t) (d := d) h
          have hd' : d' = ((d : ℤ) - ξ).toNat := by simp [d', h]
          rw [hrec, hd']
          simp only [h, ite_true, zero_add]
          rfl
        · have hrec := recCount_cons_of_ge (k := k) (t := t) (d := d) h
          have hd' : d' = 0 := by simp [d', h]
          rw [hrec, hd']
          simp only [h, ite_false]
      have hcard : ((Finset.range (k :: t).length).filter fun i =>
          weakRecord (k :: t) (i + 1) ∧ (d : ℤ) ≤ walkList (k :: t) (i + 1)).card
          = (if ξ < (d : ℤ) then 0 else 1) +
            ((Finset.range t.length).filter fun j =>
              weakRecord t (j + 1) ∧ (d' : ℤ) ≤ walkList t (j + 1)).card := by
        rw [List.length_cons, Finset.card_filter, Finset.card_filter,
          Finset.sum_range_succ', add_comm]
        have hfirst : (if weakRecord (k :: t) (0 + 1) ∧
            (d : ℤ) ≤ walkList (k :: t) (0 + 1) then (1 : ℕ) else 0)
            = if ξ < (d : ℤ) then 0 else 1 := by
          have hw1 : walkList (k :: t) 1 = ξ := by
            rw [show (1 : ℕ) = 0 + 1 by rfl, walkList_cons_succ, walkList_zero, add_zero]
          rw [Nat.zero_add, hw1]
          rw [weakRecord_cons_iff (j := 0)]
          simp only [walkList_zero, add_zero, weakRecord_zero, and_true, ξ]
          split_ifs <;> omega
        have hrest : (∑ x ∈ Finset.range t.length,
            (if weakRecord (k :: t) (x + 1 + 1) ∧
                (d : ℤ) ≤ walkList (k :: t) (x + 1 + 1) then (1 : ℕ) else 0))
            = ∑ x ∈ Finset.range t.length,
              (if weakRecord t (x + 1) ∧ (d' : ℤ) ≤ walkList t (x + 1) then (1 : ℕ) else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          have hterm :
              (weakRecord (k :: t) (j + 1 + 1) ∧
                  (d : ℤ) ≤ walkList (k :: t) (j + 1 + 1)) ↔
                (weakRecord t (j + 1) ∧ (d' : ℤ) ≤ walkList t (j + 1)) := by
            rw [show j + 1 + 1 = (j + 1) + 1 by omega]
            rw [weakRecord_cons_iff (j := j + 1)]
            have hw : walkList (k :: t) ((j + 1) + 1) =
                ξ + walkList t (j + 1) := by
              simpa [ξ] using walkList_cons_succ k t (j + 1)
            rw [hw]
            constructor
            · rintro ⟨⟨_, hrec⟩, hd⟩
              exact ⟨hrec, (cons_gap_iff hrec).mp hd⟩
            · rintro ⟨hrec, hd'⟩
              have hd := (cons_gap_iff hrec).mpr hd'
              have hV0 : (0 : ℤ) ≤ walkList t (j + 1) := by
                have := hrec 0 (Nat.zero_le _)
                rw [walkList_zero] at this
                exact this
              have hnonneg : (0 : ℤ) ≤ ξ + walkList t (j + 1) := by
                unfold d' at hd'
                split_ifs at hd' with hlt
                · have hcast : (((d : ℤ) - ξ).toNat : ℤ) = (d : ℤ) - ξ := by
                    rw [Int.toNat_of_nonneg]
                    omega
                  rw [hcast] at hd'
                  omega
                · omega
              exact ⟨⟨hnonneg, hrec⟩, hd⟩
          by_cases hterm' : weakRecord (k :: t) (j + 1 + 1) ∧
              (d : ℤ) ≤ walkList (k :: t) (j + 1 + 1)
          · simp only [hterm', hterm.mp hterm']
          · simp only [hterm', mt hterm.mpr hterm']
        rw [hfirst]
        rw [hrest]
      rw [hstep, hcard, ih d']

private lemma recCount_zero_eq_card (l : List ℕ) :
    recCount 0 l = ((Finset.range l.length).filter fun i => weakRecord l (i + 1)).card := by
  rw [recCount_eq_card]
  congr 1
  ext i
  simp only [Finset.mem_filter]
  constructor
  · intro h; exact ⟨h.1, h.2.1⟩
  · intro h
    refine ⟨h.1, h.2, ?_⟩
    have := h.2 0 (Nat.zero_le _)
    rw [walkList_zero] at this
    simpa using this

private lemma walkList_sub_le_maxGrow (d : ℕ) (l : List ℕ) {m : ℕ} (hm : m ≤ l.length) :
    walkList l m - (d : ℤ) ≤ (maxGrow d l : ℤ) := by
  induction l generalizing d m with
  | nil =>
      have hm0 : m = 0 := by simpa using hm
      subst hm0
      simp [maxGrow, recStats, walkList]
  | cons k t ih =>
      cases m with
      | zero =>
          rw [walkList_zero]
          have h : (0 : ℤ) ≤ (maxGrow d (k :: t) : ℤ) := by positivity
          omega
      | succ m =>
          have hm' : m ≤ t.length := by simpa using hm
          by_cases hlt : ((k : ℤ) - 1) < (d : ℤ)
          · rw [walkList_cons_succ, maxGrow_cons_of_lt hlt]
            have hcast : ((((d : ℤ) - ((k : ℤ) - 1)).toNat : ℕ) : ℤ) =
                (d : ℤ) - ((k : ℤ) - 1) := by
              rw [Int.toNat_of_nonneg]
              omega
            have := ih (((d : ℤ) - ((k : ℤ) - 1)).toNat) hm'
            omega
          · have hge : (d : ℤ) ≤ (k : ℤ) - 1 := by omega
            rw [walkList_cons_succ, maxGrow_cons_of_ge hlt]
            have hcast : (((((k : ℤ) - 1) - (d : ℤ)).toNat : ℕ) : ℤ) =
                ((k : ℤ) - 1) - (d : ℤ) := by
              rw [Int.toNat_of_nonneg]
              omega
            have h0 := ih 0 hm'
            omega

private lemma maxGrow_le_of_bound (d : ℕ) (l : List ℕ) {B : ℤ} (hB : 0 ≤ B)
    (h : ∀ m ≤ l.length, walkList l m - (d : ℤ) ≤ B) :
    (maxGrow d l : ℤ) ≤ B := by
  induction l generalizing d B with
  | nil => simpa [maxGrow, recStats] using hB
  | cons k t ih =>
      by_cases hlt : ((k : ℤ) - 1) < (d : ℤ)
      · rw [maxGrow_cons_of_lt hlt]
        apply ih (d := ((d : ℤ) - ((k : ℤ) - 1)).toNat) (B := B) hB
        intro m hm
        have hh := h (m + 1) (by simpa [Nat.succ_le_succ_iff] using hm)
        rw [walkList_cons_succ] at hh
        have hcast : ((((d : ℤ) - ((k : ℤ) - 1)).toNat : ℕ) : ℤ) =
            (d : ℤ) - ((k : ℤ) - 1) := by
          rw [Int.toNat_of_nonneg]
          omega
        rw [hcast]
        omega
      · have hge : (d : ℤ) ≤ (k : ℤ) - 1 := by omega
        rw [maxGrow_cons_of_ge hlt]
        have hcast : (((((k : ℤ) - 1) - (d : ℤ)).toNat : ℕ) : ℤ) =
            ((k : ℤ) - 1) - (d : ℤ) := by
          rw [Int.toNat_of_nonneg]
          omega
        have h1 : ((k : ℤ) - 1) - (d : ℤ) ≤ B := by
          have := h 1 (by simp)
          rwa [walkList_cons_succ, walkList_zero, add_zero] at this
        have hB' : 0 ≤ B - (((k : ℤ) - 1) - (d : ℤ)) := by omega
        have hih := ih (d := 0) (B := B - (((k : ℤ) - 1) - (d : ℤ))) hB' ?_
        · rw [Nat.cast_add, hcast]
          omega
        · intro m hm
          have hh := h (m + 1) (by simpa [Nat.succ_le_succ_iff] using hm)
          rw [walkList_cons_succ] at hh
          omega

private lemma exists_walkList_eq_maxGrow_zero (l : List ℕ) :
    maxGrow 0 l = 0 ∨ ∃ m ≤ l.length, walkList l m = (maxGrow 0 l : ℤ) := by
  by_cases h0 : maxGrow 0 l = 0
  · exact Or.inl h0
  · right
    have hpos : (0 : ℤ) < (maxGrow 0 l : ℤ) := by
      have : 0 < maxGrow 0 l := Nat.pos_of_ne_zero h0
      exact_mod_cast this
    by_contra hno
    push Not at hno
    have hbound : ∀ m ≤ l.length, walkList l m - (0 : ℤ) ≤ (maxGrow 0 l : ℤ) - 1 := by
      intro m hm
      have hle := walkList_sub_le_maxGrow 0 l hm
      have hne : walkList l m ≠ (maxGrow 0 l : ℤ) := hno m hm
      omega
    have := maxGrow_le_of_bound 0 l (by omega) hbound
    omega

/-! ### Reversal of the walk -/

private lemma walkList_reverse_eq {l : List ℕ} {m : ℕ} (hm : m ≤ l.length) :
    walkList l.reverse m = walkList l l.length - walkList l (l.length - m) := by
  have hrev : walkList l.reverse m =
      ∑ j ∈ Finset.range m, ((l.getD (l.length - 1 - j) 0 : ℤ) - 1) := by
    unfold walkList
    apply Finset.sum_congr rfl
    intro j hj
    have hjr : j < l.length := lt_of_lt_of_le (Finset.mem_range.mp hj) hm
    rw [List.getD_reverse j hjr]
  have hrefl : (∑ j ∈ Finset.range m, ((l.getD (l.length - 1 - j) 0 : ℤ) - 1))
      = ∑ i ∈ Finset.range m, ((l.getD (l.length - m + i) 0 : ℤ) - 1) := by
    have h := Finset.sum_range_reflect
      (fun i => ((l.getD (l.length - m + i) 0 : ℤ) - 1)) m
    rw [← h]
    apply Finset.sum_congr rfl
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hidx : l.length - 1 - j = l.length - m + (m - 1 - j) := by omega
    rw [hidx]
  have hsplit : walkList l l.length =
      walkList l (l.length - m) +
        ∑ i ∈ Finset.range m, ((l.getD (l.length - m + i) 0 : ℤ) - 1) := by
    unfold walkList
    have hsub : l.length = (l.length - m) + m := (Nat.sub_add_cancel hm).symm
    conv_lhs => rw [hsub]
    rw [Finset.sum_range_add]
  rw [hrev, hrefl]
  omega

private lemma ofFn_rev_eq_reverse {r : ℕ} (y : Fin r → ℕ) :
    List.ofFn (fun i : Fin r => y (Fin.rev i)) = (List.ofFn y).reverse := by
  apply List.ext_getElem
  · simp [List.length_ofFn]
  · intro i h1 h2
    have h2' : i < r := by simpa using h2
    rw [List.getElem_ofFn]
    rw [List.getElem_reverse]
    rw [List.getElem_ofFn]
    congr 1
    apply Fin.ext
    simp [Fin.rev]
    omega

private lemma recordCount_le_recCount_reverse {r : ℕ} (y : Fin r → ℕ) :
    recordCount (cyclicWalk (List.ofFn y)) 0 r ≤
      1 + recCount 0 (List.ofFn (fun i : Fin r => y (Fin.rev i))) := by
  let l := List.ofFn y
  let lr := List.ofFn (fun i : Fin r => y (Fin.rev i))
  have hlen : l.length = r := by simp [l]
  have hlrlen : lr.length = r := by simp [lr]
  have hlr : lr = l.reverse := ofFn_rev_eq_reverse y
  let S := (Finset.Ioc 0 r).filter fun k =>
    ∀ l' ∈ Finset.Icc k r, cyclicWalk l k ≤ cyclicWalk l l'
  let T := insert r ((Finset.range r).filter fun i => weakRecord lr (i + 1))
  let φ : ℕ → ℕ := fun k => if k = r then r else r - k - 1
  have hmap : ∀ k ∈ S, φ k ∈ T := by
    intro k hk
    have hkf := Finset.mem_filter.mp hk
    have hkI := Finset.mem_Ioc.mp hkf.1
    have hkprop := hkf.2
    have hk1 : 1 ≤ k := hkI.1
    have hk2 : k ≤ r := hkI.2
    have hlrwalk : ∀ n ≤ r, walkList lr n = walkList l r - walkList l (r - n) := by
      intro n hn
      rw [hlr, walkList_reverse_eq (m := n) (by simpa [hlen] using hn), hlen]
    by_cases hkr : k = r
    · have hφ : φ k = r := by simp [φ, hkr]
      rw [hφ]; exact Finset.mem_insert_self _ _
    · have hlt : k < r := by omega
      have hm1 : 1 ≤ r - k := by omega
      have hφ : φ k = r - k - 1 := by simp [φ, hkr]
      rw [hφ]
      apply Finset.mem_insert_of_mem
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      have hidx : r - k - 1 + 1 = r - k := by omega
      rw [hidx]
      show weakRecord lr (r - k)
      intro n hn
      rw [hlrwalk n (by omega), hlrwalk (r - k) (by omega)]
      have hkn : r - n ∈ Finset.Icc k r := by
        rw [Finset.mem_Icc]; omega
      have hle := hkprop (r - n) hkn
      have hkword : cyclicWalk l k = walkList l k :=
        cyclicWalk_eq_sum_getD l (by omega)
      have hnword : cyclicWalk l (r - n) = walkList l (r - n) :=
        cyclicWalk_eq_sum_getD l (by omega)
      rw [hkword, hnword] at hle
      have hk_eq : r - (r - k) = k := by omega
      rw [← hk_eq] at hle
      omega
  have hinj : Set.InjOn φ (S : Set ℕ) := by
    intro a ha b hb hab
    have haI := Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1
    have hbI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1
    have ha1 : 1 ≤ a := haI.1
    have hb1 : 1 ≤ b := hbI.1
    have ha2 : a ≤ r := haI.2
    have hb2 : b ≤ r := hbI.2
    by_cases har : a = r
    · by_cases hbr : b = r
      · rw [har, hbr]
      · exfalso
        have hφa : φ a = r := by simp [φ, har]
        have hφb : φ b = r - b - 1 := by simp [φ, hbr]
        rw [hφa, hφb] at hab
        omega
    · by_cases hbr : b = r
      · exfalso
        have hφa : φ a = r - a - 1 := by simp [φ, har]
        have hφb : φ b = r := by simp [φ, hbr]
        rw [hφa, hφb] at hab
        omega
      · have hφa : φ a = r - a - 1 := by simp [φ, har]
        have hφb : φ b = r - b - 1 := by simp [φ, hbr]
        rw [hφa, hφb] at hab
        omega
  have hcard : S.card ≤ T.card :=
    Finset.card_le_card_of_injOn φ hmap hinj
  have hT : T.card ≤ 1 + ((Finset.range r).filter fun i => weakRecord lr (i + 1)).card := by
    have := Finset.card_insert_le r
      ((Finset.range r).filter fun i => weakRecord lr (i + 1))
    simp only [T]
    omega
  have hT2 : ((Finset.range r).filter fun i => weakRecord lr (i + 1)).card =
      recCount 0 lr := by
    rw [recCount_zero_eq_card lr, hlrlen]
  calc
    recordCount (cyclicWalk (List.ofFn y)) 0 r = S.card := rfl
    _ ≤ T.card := hcard
    _ ≤ ((Finset.range r).filter fun i => weakRecord lr (i + 1)).card + 1 := by
        simpa [add_comm] using hT
    _ = 1 + recCount 0 lr := by rw [hT2]; omega

private lemma measurePreserving_rev (μ : PMF ℕ) (r : ℕ) :
    MeasurePreserving (fun y : Fin r → ℕ => fun i => y (Fin.rev i))
      (Measure.pi fun _ : Fin r => μ.toMeasure)
      (Measure.pi fun _ : Fin r => μ.toMeasure) := by
  let e : MeasurableEquiv (Fin r → ℕ) (Fin r → ℕ) :=
    MeasurableEquiv.arrowCongr' (Fin.revPerm : Equiv.Perm (Fin r)) (MeasurableEquiv.refl ℕ)
  have hmp : MeasurePreserving e
      (Measure.pi fun _ : Fin r => μ.toMeasure)
      (Measure.pi fun _ : Fin r => μ.toMeasure) :=
    measurePreserving_arrowCongr' (fun _ : Fin r => μ.toMeasure)
      (fun _ : Fin r => μ.toMeasure) (Fin.revPerm : Equiv.Perm (Fin r))
      (MeasurableEquiv.refl ℕ) (fun _ => MeasurePreserving.id (μ.toMeasure))
  have hfun : (fun y : Fin r → ℕ => fun i => y (Fin.rev i)) = ⇑e := by
    funext y i
    simp [e, MeasurableEquiv.arrowCongr', Equiv.arrowCongr', Fin.revPerm]
  rw [hfun]
  exact hmp

private lemma measure_pi_recordCount_le (μ : PMF ℕ) (r x : ℕ) :
    (Measure.pi fun _ : Fin r => μ.toMeasure)
        {y | x + 1 ≤ recordCount (cyclicWalk (List.ofFn y)) 0 r} ≤
      (Measure.pi fun _ : Fin r => μ.toMeasure)
        {y | x ≤ recCount 0 (List.ofFn y)} := by
  let P := Measure.pi fun _ : Fin r => μ.toMeasure
  let rev : (Fin r → ℕ) → (Fin r → ℕ) := fun y i => y (Fin.rev i)
  let A := {y : Fin r → ℕ | x + 1 ≤ recordCount (cyclicWalk (List.ofFn y)) 0 r}
  let B := {y : Fin r → ℕ | x ≤ recCount 0 (List.ofFn y)}
  have hrev : MeasurePreserving rev P P := measurePreserving_rev μ r
  have hpre : P (rev ⁻¹' A) = P A := by
    rw [← Measure.map_apply (Measurable.of_discrete) (MeasurableSet.of_discrete)]
    rw [hrev.map_eq]
  have hsub : rev ⁻¹' A ⊆ B := by
    intro y hy
    have hy' : x + 1 ≤ recordCount (cyclicWalk (List.ofFn (rev y))) 0 r := hy
    have hle := recordCount_le_recCount_reverse (rev y)
    have hfun : (fun i : Fin r => (rev y) (Fin.rev i)) = y := by
      funext i
      simp [rev]
    rw [hfun] at hle
    change x ≤ recCount 0 (List.ofFn y)
    omega
  calc
    P A = P (rev ⁻¹' A) := hpre.symm
    _ ≤ P B := measure_mono hsub

/-! ### The exponential weight and its integral bound -/

private def stepGap (d k : ℕ) : ℕ :=
  if ((k : ℤ) - 1) < (d : ℤ) then ((d : ℤ) - ((k : ℤ) - 1)).toNat else 0

private def stepWeight (θ lam : ℝ) (d k : ℕ) : ℝ :=
  if ((k : ℤ) - 1) < (d : ℤ) then 1
  else Real.exp (θ - lam * ((((((k : ℤ) - 1) - (d : ℤ)).toNat : ℕ) : ℝ)))

private lemma stepWeight_nonneg (θ lam : ℝ) (d k : ℕ) : 0 ≤ stepWeight θ lam d k := by
  unfold stepWeight
  split_ifs with h
  · norm_num
  · exact (Real.exp_pos _).le

private lemma stepWeight_of_lt {θ lam : ℝ} {d k : ℕ}
    (h : ((k : ℤ) - 1) < (d : ℤ)) : stepWeight θ lam d k = 1 := by
  unfold stepWeight
  simp [h]

private lemma stepWeight_of_ge {θ lam : ℝ} {d k : ℕ}
    (h : ¬ ((k : ℤ) - 1) < (d : ℤ)) :
    stepWeight θ lam d k =
      Real.exp (θ - lam * ((((((k : ℤ) - 1) - (d : ℤ)).toNat : ℕ) : ℝ))) := by
  unfold stepWeight
  simp [h]

private lemma stepGap_of_lt {d k : ℕ} (h : ((k : ℤ) - 1) < (d : ℤ)) :
    stepGap d k = ((d : ℤ) - ((k : ℤ) - 1)).toNat := by
  unfold stepGap
  simp [h]

private lemma stepGap_of_ge {d k : ℕ} (h : ¬ ((k : ℤ) - 1) < (d : ℤ)) :
    stepGap d k = 0 := by
  unfold stepGap
  simp [h]

private noncomputable def Fstat (θ lam : ℝ) (d : ℕ) (l : List ℕ) : ℝ :=
  Real.exp (θ * (recCount d l : ℝ) - lam * (maxGrow d l : ℝ))

private lemma Fstat_cons (θ lam : ℝ) (d k : ℕ) (t : List ℕ) :
    Fstat θ lam d (k :: t) =
      stepWeight θ lam d k * Fstat θ lam (stepGap d k) t := by
  unfold Fstat
  by_cases h : ((k : ℤ) - 1) < (d : ℤ)
  · have hgap : stepGap d k = ((d : ℤ) - ((k : ℤ) - 1)).toNat := stepGap_of_lt h
    have hweight : stepWeight θ lam d k = 1 := stepWeight_of_lt h
    have hrec := recCount_cons_of_lt (k := k) (t := t) (d := d) h
    have hmax := maxGrow_cons_of_lt (k := k) (t := t) (d := d) h
    rw [hrec, hmax, hgap, hweight, one_mul]
  · have hgap : stepGap d k = 0 := stepGap_of_ge h
    have hweight : stepWeight θ lam d k =
        Real.exp (θ - lam * ((((((k : ℤ) - 1) - (d : ℤ)).toNat : ℕ) : ℝ))) :=
      stepWeight_of_ge h
    have hrec := recCount_cons_of_ge (k := k) (t := t) (d := d) h
    have hmax := maxGrow_cons_of_ge (k := k) (t := t) (d := d) h
    rw [hrec, hmax, hgap, hweight]
    have hexp : θ * ((1 + recCount 0 t : ℕ) : ℝ) -
          lam * ((((((k : ℤ) - 1) - (d : ℤ)).toNat) + maxGrow 0 t : ℕ) : ℝ) =
        (θ - lam * ((((((k : ℤ) - 1) - (d : ℤ)).toNat : ℕ) : ℝ))) +
          (θ * (recCount 0 t : ℝ) - lam * (maxGrow 0 t : ℝ)) := by
      push_cast
      ring
    rw [hexp, Real.exp_add]

private lemma Fstat_bounds {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 < lam) (d : ℕ)
    (l : List ℕ) :
    0 < Fstat θ lam d l ∧ Fstat θ lam d l ≤ Real.exp (θ * (l.length : ℝ)) := by
  have hR : recCount d l ≤ l.length := recCount_le_length d l
  have hM : (0 : ℝ) ≤ (maxGrow d l : ℝ) := Nat.cast_nonneg _
  unfold Fstat
  constructor
  · exact Real.exp_pos _
  · apply Real.exp_le_exp.mpr
    have h1 : θ * (recCount d l : ℝ) ≤ θ * (l.length : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hθ.le
      exact_mod_cast hR
    have h2 : 0 ≤ lam * (maxGrow d l : ℝ) := mul_nonneg hlam.le hM
    linarith

private lemma integrable_of_nonneg_le {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {m : Measure α} [IsFiniteMeasure m] {f : α → ℝ} {C : ℝ}
    (h0 : ∀ x, 0 ≤ f x) (hC : ∀ x, f x ≤ C) : Integrable f m := by
  refine Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) C ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]
  exact hC x

private noncomputable def Z (μ : PMF ℕ) (θ lam : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n + 1, d =>
      ∑' k : ℕ, (μ k).toReal * (stepWeight θ lam d k * Z μ θ lam n (stepGap d k))

private lemma Z_nonneg (μ : PMF ℕ) (θ lam : ℝ) : ∀ n d, 0 ≤ Z μ θ lam n d := by
  intro n
  induction n with
  | zero => intro d; simp [Z]
  | succ n ih =>
      intro d
      unfold Z
      apply tsum_nonneg
      intro k
      exact mul_nonneg ENNReal.toReal_nonneg
        (mul_nonneg (stepWeight_nonneg θ lam d k) (ih _))

private lemma pmf_hasSum_toReal (μ : PMF ℕ) :
    HasSum (fun k : ℕ => (μ k).toReal) 1 := by
  have hsum : (∑' k : ℕ, μ k) ≠ ∞ := by
    rw [μ.tsum_coe]; exact ENNReal.one_ne_top
  have hfin : ∀ k : ℕ, μ k ≠ ∞ := fun k =>
    ne_of_lt (lt_of_le_of_lt (μ.coe_le_one k) ENNReal.one_lt_top)
  have hval : (∑' k : ℕ, (μ k).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq hfin, μ.tsum_coe]
    simp
  have h := ENNReal.hasSum_toReal hsum
  rwa [hval] at h

private lemma pmf_summable_toReal (μ : PMF ℕ) :
    Summable (fun k : ℕ => (μ k).toReal) :=
  (pmf_hasSum_toReal μ).summable

private lemma pmf_tsum_toReal (μ : PMF ℕ) :
    (∑' k : ℕ, (μ k).toReal) = 1 :=
  (pmf_hasSum_toReal μ).tsum_eq

private noncomputable def tailMass (μ : PMF ℕ) : ℝ :=
  ∑' k : ℕ, (μ k).toReal * (if 2 ≤ k then (1 : ℝ) else 0)

private lemma tailMass_summable (μ : PMF ℕ) :
    Summable (fun k : ℕ => (μ k).toReal * (if 2 ≤ k then (1 : ℝ) else 0)) := by
  apply Summable.of_nonneg_of_le (f := fun k : ℕ => (μ k).toReal)
  · intro k
    exact mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
  · intro k
    have hμ : 0 ≤ (μ k).toReal := ENNReal.toReal_nonneg
    split_ifs <;> simp
  · exact pmf_summable_toReal μ

private lemma tailMass_nonneg (μ : PMF ℕ) : 0 ≤ tailMass μ := by
  unfold tailMass
  apply tsum_nonneg
  intro k
  exact mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)

private lemma tailMass_le_one (μ : PMF ℕ) : tailMass μ ≤ 1 := by
  have hs := tailMass_summable μ
  have hle : ∀ k : ℕ, (μ k).toReal * (if 2 ≤ k then (1 : ℝ) else 0) ≤ (μ k).toReal := by
    intro k
    have h0 : 0 ≤ (μ k).toReal := ENNReal.toReal_nonneg
    split_ifs <;> simp [h0]
  calc
    tailMass μ ≤ ∑' k : ℕ, (μ k).toReal := hs.tsum_le_tsum hle (pmf_summable_toReal μ)
    _ = 1 := pmf_tsum_toReal μ

private lemma tailMass_pos {μ : PMF ℕ} (hne : ∀ k, μ k ≠ 0) : 0 < tailMass μ := by
  have h2ne : μ 2 ≠ 0 := hne 2
  have h2top : μ 2 ≠ ∞ := ne_of_lt (lt_of_le_of_lt (μ.coe_le_one 2) ENNReal.one_lt_top)
  have h2 : 0 < (μ 2).toReal := ENNReal.toReal_pos h2ne h2top
  have hterm : (μ 2).toReal * (if 2 ≤ (2 : ℕ) then (1 : ℝ) else 0) = (μ 2).toReal := by
    norm_num
  have hle : (μ 2).toReal * (if 2 ≤ (2 : ℕ) then (1 : ℝ) else 0) ≤ tailMass μ := by
    have hs := tailMass_summable μ
    have hnonneg : ∀ j ≠ (2 : ℕ), 0 ≤ (μ j).toReal * (if 2 ≤ j then (1 : ℝ) else 0) := by
      intro j _
      exact mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
    exact hs.le_tsum 2 hnonneg
  rw [hterm] at hle
  linarith

private noncomputable def wbar (lam : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else Real.exp (-(lam * ((k : ℝ) - 1)))

private lemma wbar_nonneg (lam : ℝ) (k : ℕ) : 0 ≤ wbar lam k := by
  unfold wbar
  split_ifs with hk
  · norm_num
  · exact (Real.exp_pos _).le

private lemma wbar_le_one {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) : wbar lam k ≤ 1 := by
  unfold wbar
  split_ifs with hk
  · norm_num
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk)
    have hx : -(lam * ((k : ℝ) - 1)) ≤ 0 := by
      have : 0 ≤ lam * ((k : ℝ) - 1) := mul_nonneg hlam (by linarith)
      linarith
    simpa using Real.exp_le_exp.mpr hx

private lemma wbar_le {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    wbar lam k ≤ 1 - (1 - Real.exp (-lam)) * (if 2 ≤ k then (1 : ℝ) else 0) := by
  unfold wbar
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · have hw : (if k = 0 then (1 : ℝ) else Real.exp (-(lam * ((k : ℝ) - 1)))) =
        Real.exp (-(lam * ((k : ℝ) - 1))) := by simp [hk0]
    rw [hw]
    by_cases hk2 : 2 ≤ k
    · have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hx : -(lam * ((k : ℝ) - 1)) ≤ -lam := by nlinarith [hlam]
      have hexp := Real.exp_le_exp.mpr hx
      have hif2 : (if 2 ≤ k then (1 : ℝ) else 0) = 1 := by simp [hk2]
      rw [hif2]
      have hsimp : 1 - (1 - Real.exp (-lam)) * (1 : ℝ) = Real.exp (-lam) := by ring
      rw [hsimp]
      exact hexp
    · have hk1 : k = 1 := by omega
      subst hk1
      simp

private lemma tailMass_weighted_sum_le (μ : PMF ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (∑' k : ℕ, (μ k).toReal * wbar lam k) ≤
      1 - (1 - Real.exp (-lam)) * tailMass μ := by
  have hwle := wbar_le hlam
  have hsum_lhs : Summable (fun k : ℕ => (μ k).toReal * wbar lam k) := by
    apply Summable.of_nonneg_of_le (f := fun k : ℕ => (μ k).toReal) (fun k => ?_) (fun k => ?_)
      (pmf_summable_toReal μ)
    · exact mul_nonneg ENNReal.toReal_nonneg (wbar_nonneg lam k)
    · have h0 : 0 ≤ (μ k).toReal := ENNReal.toReal_nonneg
      calc
        (μ k).toReal * wbar lam k ≤ (μ k).toReal * 1 :=
          mul_le_mul_of_nonneg_left (wbar_le_one hlam.le k) h0
        _ = (μ k).toReal := mul_one _
  have hfac_nonneg : ∀ k : ℕ,
      0 ≤ 1 - (1 - Real.exp (-lam)) * (if 2 ≤ k then (1 : ℝ) else 0) := by
    intro k
    split_ifs with hk
    · have hpos : 0 < Real.exp (-lam) := Real.exp_pos _
      linarith
    · norm_num
  have hfac_le : ∀ k : ℕ,
      1 - (1 - Real.exp (-lam)) * (if 2 ≤ k then (1 : ℝ) else 0) ≤ 1 := by
    have hle1 : Real.exp (-lam) ≤ 1 := by
      have hneg : -lam ≤ 0 := by linarith
      simpa using Real.exp_le_exp.mpr hneg
    intro k
    split_ifs with hk
    · nlinarith [hle1]
    · norm_num
  have hsum_rhs : Summable (fun k : ℕ =>
      (μ k).toReal * (1 - (1 - Real.exp (-lam)) * (if 2 ≤ k then (1 : ℝ) else 0))) := by
    apply Summable.of_nonneg_of_le (f := fun k : ℕ => (μ k).toReal) (fun k => ?_) (fun k => ?_)
      (pmf_summable_toReal μ)
    · exact mul_nonneg ENNReal.toReal_nonneg (hfac_nonneg k)
    · have h0 : 0 ≤ (μ k).toReal := ENNReal.toReal_nonneg
      calc
        (μ k).toReal * (1 - (1 - Real.exp (-lam)) * (if 2 ≤ k then (1 : ℝ) else 0))
            ≤ (μ k).toReal * 1 := mul_le_mul_of_nonneg_left (hfac_le k) h0
        _ = (μ k).toReal := mul_one _
  have hle1 : (∑' k : ℕ, (μ k).toReal * wbar lam k) ≤
      ∑' k : ℕ, (μ k).toReal *
        (1 - (1 - Real.exp (-lam)) * (if 2 ≤ k then (1 : ℝ) else 0)) :=
    hsum_lhs.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (hwle k) ENNReal.toReal_nonneg)
      hsum_rhs
  have hsplit : (∑' k : ℕ, (μ k).toReal *
        (1 - (1 - Real.exp (-lam)) * (if 2 ≤ k then (1 : ℝ) else 0)))
      = (∑' k : ℕ, (μ k).toReal) -
        (1 - Real.exp (-lam)) * tailMass μ := by
    have hterm : ∀ k : ℕ,
        (μ k).toReal * (1 - (1 - Real.exp (-lam)) * (if 2 ≤ k then (1 : ℝ) else 0))
          = (μ k).toReal - (1 - Real.exp (-lam)) *
              ((μ k).toReal * (if 2 ≤ k then (1 : ℝ) else 0)) := by
      intro k; ring
    rw [tsum_congr hterm]
    rw [(pmf_summable_toReal μ).tsum_sub ((tailMass_summable μ).mul_left _)]
    rw [(tailMass_summable μ).tsum_mul_left (1 - Real.exp (-lam))]
    rfl
  calc
    (∑' k : ℕ, (μ k).toReal * wbar lam k)
        ≤ (∑' k : ℕ, (μ k).toReal) -
            (1 - Real.exp (-lam)) * tailMass μ := by
          rw [← hsplit]; exact hle1
    _ = 1 - (1 - Real.exp (-lam)) * tailMass μ := by rw [pmf_tsum_toReal μ]

private lemma Z_succ_succ_le (μ : PMF ℕ) {θ lam : ℝ} (hlam : 0 < lam)
    (n d : ℕ) (ih0 : Z μ θ lam n 0 ≤ 1) (ihd : ∀ d, Z μ θ lam n d ≤ Real.exp θ)
    (hz : ∀ d, 0 ≤ Z μ θ lam n d) :
    Z μ θ lam (n + 1) (d + 1) ≤ Real.exp θ := by
  have hterm_le : ∀ k : ℕ,
      (μ k).toReal * (stepWeight θ lam (d + 1) k * Z μ θ lam n (stepGap (d + 1) k)) ≤
        (μ k).toReal * Real.exp θ := by
    intro k
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    by_cases hlt : ((k : ℤ) - 1) < ((d + 1 : ℕ) : ℤ)
    · have hw : stepWeight θ lam (d + 1) k = 1 := stepWeight_of_lt hlt
      rw [hw, one_mul]
      exact ihd _
    · have hw_le : stepWeight θ lam (d + 1) k ≤ Real.exp θ := by
        rw [stepWeight_of_ge hlt]
        apply Real.exp_le_exp.mpr
        have hG : (0 : ℝ) ≤ (((((k : ℤ) - 1) - ((d + 1 : ℕ) : ℤ)).toNat : ℕ) : ℝ) :=
          Nat.cast_nonneg _
        nlinarith [hlam, hG]
      have hgap : stepGap (d + 1) k = 0 := stepGap_of_ge hlt
      have hZle : Z μ θ lam n (stepGap (d + 1) k) ≤ 1 := by
        rw [hgap]; exact ih0
      have hZ0 : 0 ≤ Z μ θ lam n (stepGap (d + 1) k) := hz _
      have hw0 : 0 ≤ stepWeight θ lam (d + 1) k := stepWeight_nonneg θ lam (d + 1) k
      calc
        stepWeight θ lam (d + 1) k * Z μ θ lam n (stepGap (d + 1) k)
            ≤ stepWeight θ lam (d + 1) k * 1 := mul_le_mul_of_nonneg_left hZle hw0
        _ = stepWeight θ lam (d + 1) k := mul_one _
        _ ≤ Real.exp θ := hw_le
  have hsum_rhs : Summable (fun k : ℕ => (μ k).toReal * Real.exp θ) :=
    (pmf_summable_toReal μ).mul_right (Real.exp θ)
  have hsum_lhs : Summable (fun k : ℕ =>
      (μ k).toReal * (stepWeight θ lam (d + 1) k * Z μ θ lam n (stepGap (d + 1) k))) := by
    apply Summable.of_nonneg_of_le (f := fun k : ℕ => (μ k).toReal * Real.exp θ)
      (fun k => ?_) hterm_le hsum_rhs
    exact mul_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (stepWeight_nonneg θ lam (d + 1) k) (hz _))
  calc
    Z μ θ lam (n + 1) (d + 1)
        = ∑' k : ℕ, (μ k).toReal *
            (stepWeight θ lam (d + 1) k * Z μ θ lam n (stepGap (d + 1) k)) := rfl
    _ ≤ ∑' k : ℕ, (μ k).toReal * Real.exp θ :=
        hsum_lhs.tsum_le_tsum hterm_le hsum_rhs
    _ = (∑' k : ℕ, (μ k).toReal) * Real.exp θ := by
        rw [tsum_mul_right]
    _ = Real.exp θ := by rw [pmf_tsum_toReal μ, one_mul]

private lemma Z_succ_zero_le (μ : PMF ℕ) {θ lam : ℝ} (hlam : 0 < lam) (n : ℕ)
    (ih0 : Z μ θ lam n 0 ≤ 1) (ihd : ∀ d, Z μ θ lam n d ≤ Real.exp θ)
    (hz : ∀ d, 0 ≤ Z μ θ lam n d) :
    Z μ θ lam (n + 1) 0 ≤
      Real.exp θ * (1 - (1 - Real.exp (-lam)) * tailMass μ) := by
  have hterm_le : ∀ k : ℕ,
      (μ k).toReal * (stepWeight θ lam 0 k * Z μ θ lam n (stepGap 0 k)) ≤
        (μ k).toReal * (Real.exp θ * wbar lam k) := by
    intro k
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    by_cases hk : k = 0
    · subst hk
      have hlt : (((0 : ℕ) : ℤ) - 1) < (0 : ℤ) := by norm_num
      have hgap : stepGap 0 0 = 1 := by
        rw [stepGap_of_lt hlt]
        norm_num
      have hw : stepWeight θ lam 0 0 = 1 := stepWeight_of_lt hlt
      have hwb : wbar lam 0 = 1 := by simp [wbar]
      rw [hgap, hw, hwb, one_mul, mul_one]
      exact ihd 1
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hnotlt : ¬ (((m + 1 : ℕ) : ℤ) - 1) < (0 : ℤ) := by omega
      have hgap : stepGap 0 (m + 1) = 0 := stepGap_of_ge hnotlt
      have hG : Int.toNat (((m + 1 : ℕ) : ℤ) - 1 - ((0 : ℕ) : ℤ)) = m := by
        have hnonneg : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) - 1 - ((0 : ℕ) : ℤ) := by omega
        have hcast : (Int.toNat (((m + 1 : ℕ) : ℤ) - 1 - ((0 : ℕ) : ℤ)) : ℤ) = (m : ℤ) := by
          rw [Int.toNat_of_nonneg hnonneg]
          omega
        exact_mod_cast hcast
      have hweight : stepWeight θ lam 0 (m + 1) = Real.exp (θ - lam * (m : ℝ)) := by
        rw [stepWeight_of_ge hnotlt, hG]
      have hwb : wbar lam (m + 1) = Real.exp (-(lam * (m : ℝ))) := by
        simp [wbar]
      rw [hgap, hweight, hwb]
      have hZge : 0 ≤ Z μ θ lam n 0 := hz 0
      have hZle : Z μ θ lam n 0 ≤ 1 := ih0
      have hexp : Real.exp (θ - lam * (m : ℝ)) =
          Real.exp θ * Real.exp (-(lam * (m : ℝ))) := by
        rw [show θ - lam * (m : ℝ) = θ + (-(lam * (m : ℝ))) by ring, Real.exp_add]
      rw [hexp]
      calc
        Real.exp θ * Real.exp (-(lam * (m : ℝ))) * Z μ θ lam n 0
            ≤ Real.exp θ * Real.exp (-(lam * (m : ℝ))) * 1 :=
              mul_le_mul_of_nonneg_left hZle
                (mul_nonneg (Real.exp_pos θ).le (Real.exp_pos _).le)
        _ = Real.exp θ * Real.exp (-(lam * (m : ℝ))) := mul_one _
  have hsum_rhs : Summable (fun k : ℕ => (μ k).toReal * (Real.exp θ * wbar lam k)) := by
    apply Summable.of_nonneg_of_le (f := fun k : ℕ => (μ k).toReal * Real.exp θ)
      (fun k => ?_) (fun k => ?_) ((pmf_summable_toReal μ).mul_right (Real.exp θ))
    · exact mul_nonneg ENNReal.toReal_nonneg
        (mul_nonneg (Real.exp_pos θ).le (wbar_nonneg lam k))
    · have h0 : 0 ≤ (μ k).toReal := ENNReal.toReal_nonneg
      have hwb1 : wbar lam k ≤ 1 := wbar_le_one hlam.le k
      have hexp1 : 0 ≤ Real.exp θ := (Real.exp_pos θ).le
      have hmul : Real.exp θ * wbar lam k ≤ Real.exp θ * 1 :=
        mul_le_mul_of_nonneg_left hwb1 hexp1
      calc
        (μ k).toReal * (Real.exp θ * wbar lam k) ≤ (μ k).toReal * (Real.exp θ * 1) :=
          mul_le_mul_of_nonneg_left hmul h0
        _ = (μ k).toReal * Real.exp θ := by rw [mul_one]
  have hsum_lhs : Summable (fun k : ℕ =>
      (μ k).toReal * (stepWeight θ lam 0 k * Z μ θ lam n (stepGap 0 k))) := by
    apply Summable.of_nonneg_of_le
      (f := fun k : ℕ => (μ k).toReal * (Real.exp θ * wbar lam k))
      (fun k => ?_) hterm_le hsum_rhs
    exact mul_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (stepWeight_nonneg θ lam 0 k) (hz _))
  calc
    Z μ θ lam (n + 1) 0
        = ∑' k : ℕ, (μ k).toReal *
            (stepWeight θ lam 0 k * Z μ θ lam n (stepGap 0 k)) := rfl
    _ ≤ ∑' k : ℕ, (μ k).toReal * (Real.exp θ * wbar lam k) :=
        hsum_lhs.tsum_le_tsum hterm_le hsum_rhs
    _ = Real.exp θ * ∑' k : ℕ, (μ k).toReal * wbar lam k := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro k
        ring
    _ ≤ Real.exp θ * (1 - (1 - Real.exp (-lam)) * tailMass μ) :=
        mul_le_mul_of_nonneg_left (tailMass_weighted_sum_le μ hlam) (Real.exp_pos θ).le

private lemma Z_bounds (μ : PMF ℕ) {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 < lam)
    (hθ_exp : Real.exp θ = 1 / (1 - (1 - Real.exp (-lam)) * tailMass μ)) :
    ∀ n : ℕ, Z μ θ lam n 0 ≤ 1 ∧ ∀ d : ℕ, Z μ θ lam n d ≤ Real.exp θ := by
  have h1c0 : 0 < 1 - (1 - Real.exp (-lam)) * tailMass μ := by
    have hpos : 0 < 1 / (1 - (1 - Real.exp (-lam)) * tailMass μ) := by
      rw [← hθ_exp]; exact Real.exp_pos θ
    by_contra hle
    push Not at hle
    have hnonpos : 1 / (1 - (1 - Real.exp (-lam)) * tailMass μ) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (by norm_num) hle
    linarith
  have hmul : Real.exp θ * (1 - (1 - Real.exp (-lam)) * tailMass μ) = 1 := by
    rw [hθ_exp]
    exact div_mul_cancel₀ 1 (ne_of_gt h1c0)
  have hone : (1 : ℝ) ≤ Real.exp θ := by
    simpa using Real.exp_le_exp.mpr hθ.le
  intro n
  induction n with
  | zero =>
      refine ⟨?_, ?_⟩
      · simp [Z]
      · intro d
        simp [Z]
        exact hθ.le
  | succ n ih =>
      rcases ih with ⟨ih0, ihd⟩
      have hz := Z_nonneg μ θ lam n
      refine ⟨?_, ?_⟩
      · have h := Z_succ_zero_le μ hlam n ih0 ihd hz
        calc
          Z μ θ lam (n + 1) 0 ≤
              Real.exp θ * (1 - (1 - Real.exp (-lam)) * tailMass μ) := h
          _ = 1 := hmul
      · intro d
        cases d with
        | zero =>
            have h := Z_succ_zero_le μ hlam n ih0 ihd hz
            rw [hmul] at h
            linarith
        | succ d => exact Z_succ_succ_le μ hlam n d ih0 ihd hz

private lemma Z_le_pow_exp (μ : PMF ℕ) {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 < lam) :
    ∀ n d, Z μ θ lam n d ≤ (Real.exp θ) ^ (n + 1) := by
  have hstep_le : ∀ (d : ℕ) (k : ℕ), stepWeight θ lam d k ≤ Real.exp θ := by
    intro d k
    by_cases hlt : ((k : ℤ) - 1) < (d : ℤ)
    · rw [stepWeight_of_lt hlt]
      simpa using Real.exp_le_exp.mpr hθ.le
    · rw [stepWeight_of_ge hlt]
      apply Real.exp_le_exp.mpr
      have hG : (0 : ℝ) ≤ (((((k : ℤ) - 1) - (d : ℤ)).toNat : ℕ) : ℝ) :=
        Nat.cast_nonneg _
      nlinarith [hlam, hG]
  intro n
  induction n with
  | zero =>
      intro d
      simp [Z]
      simpa using Real.exp_le_exp.mpr hθ.le
  | succ n ih =>
      intro d
      have hterm_le : ∀ k : ℕ,
          (μ k).toReal * (stepWeight θ lam d k * Z μ θ lam n (stepGap d k)) ≤
            (μ k).toReal * (Real.exp θ * (Real.exp θ) ^ (n + 1)) := by
        intro k
        apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        have hw := hstep_le d k
        have hZle := ih (stepGap d k)
        have hZ0 := Z_nonneg μ θ lam n (stepGap d k)
        exact mul_le_mul hw hZle hZ0 (Real.exp_pos θ).le
      have hsum_rhs : Summable (fun k : ℕ =>
          (μ k).toReal * (Real.exp θ * (Real.exp θ) ^ (n + 1))) :=
        (pmf_summable_toReal μ).mul_right _
      have hsum_lhs : Summable (fun k : ℕ =>
          (μ k).toReal * (stepWeight θ lam d k * Z μ θ lam n (stepGap d k))) := by
        apply Summable.of_nonneg_of_le
          (f := fun k : ℕ => (μ k).toReal * (Real.exp θ * (Real.exp θ) ^ (n + 1)))
          (fun k => ?_) hterm_le hsum_rhs
        exact mul_nonneg ENNReal.toReal_nonneg
          (mul_nonneg (stepWeight_nonneg θ lam d k) (Z_nonneg μ θ lam n _))
      calc
        Z μ θ lam (n + 1) d
            = ∑' k : ℕ, (μ k).toReal *
                (stepWeight θ lam d k * Z μ θ lam n (stepGap d k)) := rfl
        _ ≤ ∑' k : ℕ, (μ k).toReal * (Real.exp θ * (Real.exp θ) ^ (n + 1)) :=
            hsum_lhs.tsum_le_tsum hterm_le hsum_rhs
        _ = (∑' k : ℕ, (μ k).toReal) * (Real.exp θ * (Real.exp θ) ^ (n + 1)) := by
            rw [tsum_mul_right]
        _ = (Real.exp θ) ^ (n + 2) := by
            rw [pmf_tsum_toReal μ, one_mul, pow_succ]
            ring

private lemma integral_exp_stats_le_Z (μ : PMF ℕ) {θ lam : ℝ}
    (hθ : 0 < θ) (hlam : 0 < lam) :
    ∀ n d : ℕ,
      ∫ y : Fin n → ℕ, Fstat θ lam d (List.ofFn y)
        ∂(Measure.pi fun _ : Fin n => μ.toMeasure) ≤ Z μ θ lam n d := by
  intro n
  induction n with
  | zero =>
      intro d
      simp only [Z]
      have hfun : (fun y : Fin 0 → ℕ => Fstat θ lam d (List.ofFn y)) = fun _ => (1 : ℝ) := by
        funext y
        have hnil : List.ofFn y = [] := List.ofFn_eq_nil_iff.mpr (by simp)
        rw [hnil]
        simp [Fstat, recCount, maxGrow, recStats]
      rw [hfun]
      simp
  | succ n ih =>
      intro d
      let ν := μ.toMeasure
      let Pn : Measure (Fin n → ℕ) := Measure.pi fun _ : Fin n => ν
      let Pn1 : Measure (Fin (n + 1) → ℕ) := Measure.pi fun _ : Fin (n + 1) => ν
      let e : (Fin (n + 1) → ℕ) ≃ᵐ ℕ × (Fin n → ℕ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℕ) 0
      have hMP : MeasurePreserving e Pn1 (ν.prod Pn) := by
        simpa [e, Pn1, Pn] using
          measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) (0 : Fin (n + 1))
      have hsymm (k : ℕ) (tail : Fin n → ℕ) :
          e.symm (k, tail) = Fin.cons k tail := by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.insertNth_zero']
      have hbound : ∀ z : ℕ × (Fin n → ℕ),
          0 ≤ Fstat θ lam d (List.ofFn (e.symm z)) ∧
            Fstat θ lam d (List.ofFn (e.symm z)) ≤ Real.exp (θ * ((n + 1 : ℕ) : ℝ)) := by
        intro z
        have hb := Fstat_bounds hθ hlam d (List.ofFn (e.symm z))
        have hlen : (List.ofFn (e.symm z)).length = n + 1 := by simp
        exact ⟨hb.1.le, by simpa [hlen] using hb.2⟩
      have hint_prod : Integrable (fun z : ℕ × (Fin n → ℕ) =>
          Fstat θ lam d (List.ofFn (e.symm z))) (ν.prod Pn) :=
        integrable_of_nonneg_le (fun z => (hbound z).1) (fun z => (hbound z).2)
      have hinner (k : ℕ) :
          ∫ tail : Fin n → ℕ, Fstat θ lam d (List.ofFn (e.symm (k, tail))) ∂Pn
            = stepWeight θ lam d k *
                ∫ tail : Fin n → ℕ, Fstat θ lam (stepGap d k) (List.ofFn tail) ∂Pn := by
        have hfun : (fun tail : Fin n → ℕ => Fstat θ lam d (List.ofFn (e.symm (k, tail))))
            = fun tail : Fin n → ℕ =>
                stepWeight θ lam d k * Fstat θ lam (stepGap d k) (List.ofFn tail) := by
          funext tail
          rw [hsymm, List.ofFn_cons, Fstat_cons]
        rw [hfun, integral_const_mul]
      have hstep_le : ∀ k : ℕ, stepWeight θ lam d k ≤ Real.exp θ := by
        intro k
        by_cases hlt : ((k : ℤ) - 1) < (d : ℤ)
        · rw [stepWeight_of_lt hlt]
          simpa using Real.exp_le_exp.mpr hθ.le
        · rw [stepWeight_of_ge hlt]
          apply Real.exp_le_exp.mpr
          have hG : (0 : ℝ) ≤ (((((k : ℤ) - 1) - (d : ℤ)).toNat : ℕ) : ℝ) :=
            Nat.cast_nonneg _
          nlinarith [hlam, hG]
      have hZle_all : ∀ d' : ℕ, Z μ θ lam n d' ≤ (Real.exp θ) ^ (n + 1) :=
        Z_le_pow_exp μ hθ hlam n
      have hInt_lhs : Integrable (fun k : ℕ =>
          stepWeight θ lam d k *
            ∫ tail : Fin n → ℕ, Fstat θ lam (stepGap d k) (List.ofFn tail) ∂Pn) ν := by
        apply integrable_of_nonneg_le (C := Real.exp θ * (Real.exp θ) ^ (n + 1))
        · intro k
          apply mul_nonneg (stepWeight_nonneg θ lam d k)
          exact integral_nonneg fun tail =>
            (Fstat_bounds hθ hlam (stepGap d k) (List.ofFn tail)).1.le
        · intro k
          have hinner_nonneg : 0 ≤
              ∫ tail : Fin n → ℕ, Fstat θ lam (stepGap d k) (List.ofFn tail) ∂Pn :=
            integral_nonneg fun tail =>
              (Fstat_bounds hθ hlam (stepGap d k) (List.ofFn tail)).1.le
          have hinner_le : (∫ tail : Fin n → ℕ,
              Fstat θ lam (stepGap d k) (List.ofFn tail) ∂Pn) ≤ Z μ θ lam n (stepGap d k) :=
            ih (stepGap d k)
          calc
            stepWeight θ lam d k *
                (∫ tail : Fin n → ℕ, Fstat θ lam (stepGap d k) (List.ofFn tail) ∂Pn)
                ≤ Real.exp θ * Z μ θ lam n (stepGap d k) :=
                  mul_le_mul (hstep_le k) hinner_le hinner_nonneg (Real.exp_pos θ).le
            _ ≤ Real.exp θ * (Real.exp θ) ^ (n + 1) :=
                mul_le_mul_of_nonneg_left (hZle_all _) (Real.exp_pos θ).le
      have hInt_rhs : Integrable (fun k : ℕ =>
          stepWeight θ lam d k * Z μ θ lam n (stepGap d k)) ν := by
        apply integrable_of_nonneg_le (C := Real.exp θ * (Real.exp θ) ^ (n + 1))
        · intro k
          exact mul_nonneg (stepWeight_nonneg θ lam d k) (Z_nonneg μ θ lam n _)
        · intro k
          exact mul_le_mul (hstep_le k) (hZle_all _)
            (Z_nonneg μ θ lam n _) (Real.exp_pos θ).le
      calc
        ∫ y : Fin (n + 1) → ℕ, Fstat θ lam d (List.ofFn y) ∂Pn1
            = ∫ z : ℕ × (Fin n → ℕ), Fstat θ lam d (List.ofFn (e.symm z)) ∂(ν.prod Pn) := by
                rw [← hMP.symm.integral_comp']
        _ = ∫ k : ℕ, ∫ tail : Fin n → ℕ,
              Fstat θ lam d (List.ofFn (e.symm (k, tail))) ∂Pn ∂ν := by
                rw [integral_prod _ hint_prod]
        _ = ∫ k : ℕ, stepWeight θ lam d k *
              (∫ tail : Fin n → ℕ, Fstat θ lam (stepGap d k) (List.ofFn tail) ∂Pn) ∂ν := by
                simp_rw [hinner]
        _ ≤ ∫ k : ℕ, stepWeight θ lam d k * Z μ θ lam n (stepGap d k) ∂ν := by
                apply integral_mono hInt_lhs hInt_rhs
                intro k
                exact mul_le_mul_of_nonneg_left (ih (stepGap d k))
                  (stepWeight_nonneg θ lam d k)
        _ = ∑' k : ℕ, (μ k).toReal * (stepWeight θ lam d k * Z μ θ lam n (stepGap d k)) := by
                rw [PMF.integral_eq_tsum μ _ hInt_rhs]
                simp [smul_eq_mul]
        _ = Z μ θ lam (n + 1) d := rfl

private lemma measure_markov_event_le (μ : PMF ℕ) {θ lam c : ℝ}
    (hθ : 0 < θ) (hlam : 0 < lam) (hc : θ - lam * c = c)
    (hZ : ∀ r : ℕ, Z μ θ lam r 0 ≤ 1) (r x : ℕ) :
    (Measure.pi fun _ : Fin r => μ.toMeasure)
      {y | x ≤ recCount 0 (List.ofFn y) ∧
        ∀ k ≤ r, (cyclicWalk (List.ofFn y) k : ℝ) < c * x} ≤
      ENNReal.ofReal (Real.exp (-(c * x))) := by
  let P := Measure.pi fun _ : Fin r => μ.toMeasure
  let f : (Fin r → ℕ) → ℝ := fun y => Fstat θ lam 0 (List.ofFn y)
  let E := {y : Fin r → ℕ | x ≤ recCount 0 (List.ofFn y) ∧
    ∀ k ≤ r, (cyclicWalk (List.ofFn y) k : ℝ) < c * x}
  have hc_pos : 0 < c := by
    have h1 : (1 + lam) * c = θ := by linarith
    by_contra hc0
    push Not at hc0
    have h2 : (1 + lam) * c ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hc0
    linarith
  have hf_nonneg : 0 ≤ᵐ[P] f :=
    ae_of_all _ fun y => (Fstat_bounds hθ hlam 0 (List.ofFn y)).1.le
  have hf_int : Integrable f P := by
    apply integrable_of_nonneg_le (C := Real.exp (θ * (r : ℝ)))
    · intro y
      exact (Fstat_bounds hθ hlam 0 (List.ofFn y)).1.le
    · intro y
      have hb := Fstat_bounds hθ hlam 0 (List.ofFn y)
      have hlen : (List.ofFn y).length = r := by simp
      simpa [hlen] using hb.2
  have hint_le : ∫ y, f y ∂P ≤ 1 := by
    calc
      ∫ y, f y ∂P ≤ Z μ θ lam r 0 := integral_exp_stats_le_Z μ hθ hlam r 0
      _ ≤ 1 := hZ r
  have hsub : E ⊆ {y : Fin r → ℕ | Real.exp (c * x) ≤ f y} := by
    intro y hy
    have hyE : x ≤ recCount 0 (List.ofFn y) ∧
        ∀ k ≤ r, (cyclicWalk (List.ofFn y) k : ℝ) < c * x := hy
    rcases hyE with ⟨hR, hmax⟩
    let l := List.ofFn y
    have hlen : l.length = r := by simp [l]
    have hMle : (maxGrow 0 l : ℝ) ≤ c * x := by
      rcases exists_walkList_eq_maxGrow_zero l with hM0 | ⟨m, hm, heq⟩
      · rw [hM0]
        simpa using mul_nonneg hc_pos.le (Nat.cast_nonneg x)
      · have hmr : m ≤ r := by simpa [hlen] using hm
        have hcyc := hmax m hmr
        have hword : cyclicWalk (List.ofFn y) m = walkList l m :=
          cyclicWalk_eq_sum_getD l (by omega)
        rw [hword] at hcyc
        have hM_eq : (maxGrow 0 l : ℝ) = (walkList l m : ℝ) := by
          rw [heq]
          norm_num
        rw [hM_eq]
        exact le_of_lt hcyc
    have hRr : (x : ℝ) ≤ (recCount 0 l : ℝ) := by exact_mod_cast hR
    have hterm1 : θ * (x : ℝ) ≤ θ * (recCount 0 l : ℝ) :=
      mul_le_mul_of_nonneg_left hRr hθ.le
    have hterm2 : lam * (maxGrow 0 l : ℝ) ≤ lam * (c * x) :=
      mul_le_mul_of_nonneg_left hMle hlam.le
    have hc' : θ * (x : ℝ) - lam * (c * x) = c * x := by
      rw [show θ * (x : ℝ) - lam * (c * x) = (θ - lam * c) * x by ring, hc]
    have hexp_le : c * x ≤ θ * (recCount 0 l : ℝ) - lam * (maxGrow 0 l : ℝ) := by
      linarith
    exact Real.exp_le_exp.mpr hexp_le
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := f) hf_nonneg hf_int
    (Real.exp (c * x))
  have hreal_bound : P.real {y : Fin r → ℕ | Real.exp (c * x) ≤ f y} ≤
      Real.exp (-(c * x)) := by
    have hεpos : 0 < Real.exp (c * x) := Real.exp_pos _
    have h1 : Real.exp (c * x) * P.real {y : Fin r → ℕ | Real.exp (c * x) ≤ f y} ≤ 1 :=
      hmarkov.trans hint_le
    have h2 : P.real {y : Fin r → ℕ | Real.exp (c * x) ≤ f y} ≤
        1 / Real.exp (c * x) := by
      apply (le_div_iff₀ hεpos).mpr
      rwa [mul_comm] at h1
    calc
      P.real {y : Fin r → ℕ | Real.exp (c * x) ≤ f y} ≤ 1 / Real.exp (c * x) := h2
      _ = Real.exp (-(c * x)) := by rw [one_div, ← Real.exp_neg]
  have hrealE : P.real E ≤ Real.exp (-(c * x)) :=
    (measureReal_mono hsub).trans hreal_bound
  have hfin : P E ≠ ∞ := measure_ne_top P E
  rw [← ofReal_measureReal (μ := P) (s := E) hfin]
  exact ENNReal.ofReal_le_ofReal hrealE

/-- The probability of more than `x` records in `r` steps is at most the probability that the walk
reaches height `c x` within `r` steps, plus `exp (-c x)`. The proof compares the walk with the
reversed one, whose gains at successive records are independent. -/
theorem IsRegularOffspring.exists_measure_recordCount_le {μ : PMF ℕ}
    (h : IsRegularOffspring μ) :
    ∃ c > (0 : ℝ), ∀ r x : ℕ,
      (Measure.pi fun _ : Fin r => μ.toMeasure)
          {y | x + 1 ≤ recordCount (cyclicWalk (List.ofFn y)) 0 r} ≤
        ENNReal.ofReal (Real.exp (-(c * x))) +
          (Measure.pi fun _ : Fin r => μ.toMeasure)
            {y | ∃ k ≤ r, c * x ≤ (cyclicWalk (List.ofFn y) k : ℝ)} := by
  let lam : ℝ := 1
  have hlam : 0 < lam := by norm_num [lam]
  let p : ℝ := tailMass μ
  have hp_pos : 0 < p := tailMass_pos h.ne_zero
  have hp_le : p ≤ 1 := tailMass_le_one μ
  let c0 : ℝ := (1 - Real.exp (-lam)) * p
  have hc0_pos : 0 < c0 := by
    have h1 : 0 < 1 - Real.exp (-lam) := by
      have hlt : Real.exp (-lam) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num [lam])
      simpa using hlt
    exact mul_pos h1 hp_pos
  have hc0_lt : c0 < 1 := by
    have h1 : 1 - Real.exp (-lam) < 1 := by
      have hpos : 0 < Real.exp (-lam) := Real.exp_pos _
      linarith
    have hnonneg : 0 ≤ 1 - Real.exp (-lam) := by
      have hle1 : Real.exp (-lam) ≤ 1 := by
        have hneg : -lam ≤ 0 := by linarith
        simpa using Real.exp_le_exp.mpr hneg
      linarith
    calc
      c0 = (1 - Real.exp (-lam)) * p := rfl
      _ ≤ (1 - Real.exp (-lam)) * 1 := mul_le_mul_of_nonneg_left hp_le hnonneg
      _ = 1 - Real.exp (-lam) := mul_one _
      _ < 1 := h1
  let θ : ℝ := Real.log (1 / (1 - c0))
  have h1c0 : 0 < 1 - c0 := by linarith
  have hθ_exp : Real.exp θ = 1 / (1 - c0) := Real.exp_log (one_div_pos.mpr h1c0)
  have hθ_pos : 0 < θ := by
    apply Real.log_pos
    rw [lt_div_iff₀ h1c0]
    linarith
  let c : ℝ := θ / (1 + lam)
  have hc_pos : 0 < c := div_pos hθ_pos (by norm_num [lam])
  have hc_eq : θ - lam * c = c := by
    simp only [c, lam]
    ring
  have hZb := Z_bounds μ hθ_pos hlam (by simpa [θ, c0, p] using hθ_exp)
  have hZ : ∀ r : ℕ, Z μ θ lam r 0 ≤ 1 := fun r => (hZb r).1
  refine ⟨c, hc_pos, fun r x => ?_⟩
  let P := Measure.pi fun _ : Fin r => μ.toMeasure
  let A := {y : Fin r → ℕ | x + 1 ≤ recordCount (cyclicWalk (List.ofFn y)) 0 r}
  let B := {y : Fin r → ℕ | x ≤ recCount 0 (List.ofFn y)}
  let D := {y : Fin r → ℕ | ∃ k ≤ r, c * x ≤ (cyclicWalk (List.ofFn y) k : ℝ)}
  let E := {y : Fin r → ℕ | x ≤ recCount 0 (List.ofFn y) ∧
    ∀ k ≤ r, (cyclicWalk (List.ofFn y) k : ℝ) < c * x}
  change P A ≤ ENNReal.ofReal (Real.exp (-(c * x))) + P D
  have hA : P A ≤ P B := measure_pi_recordCount_le μ r x
  have hB : P B ≤ P E + P D := by
    calc
      P B ≤ P (E ∪ D) := by
        apply measure_mono
        intro y hy
        have hyB : x ≤ recCount 0 (List.ofFn y) := hy
        by_cases hD : y ∈ D
        · exact Or.inr hD
        · left
          change x ≤ recCount 0 (List.ofFn y) ∧
            ∀ k ≤ r, (cyclicWalk (List.ofFn y) k : ℝ) < c * x
          refine ⟨hyB, ?_⟩
          intro k hk
          by_contra hnot
          exact hD ⟨k, hk, le_of_not_gt hnot⟩
      _ ≤ P E + P D := measure_union_le E D
  have hE : P E ≤ ENNReal.ofReal (Real.exp (-(c * x))) :=
    measure_markov_event_le μ hθ_pos hlam hc_eq hZ r x
  calc
    P A ≤ P B := hA
    _ ≤ P E + P D := hB
    _ ≤ ENNReal.ofReal (Real.exp (-(c * x))) + P D := add_le_add hE le_rfl

end

end BrownianMap

