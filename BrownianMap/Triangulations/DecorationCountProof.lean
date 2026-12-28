/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.DecoratedTree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting the decorations of a vertex
-/

@[expose] public section

open Finset
open Finset.HasAntidiagonal.antidiagonal (fst_le snd_le)

noncomputable section

namespace BrownianMap

/-- Equality of group trees is decidable, by classical logic. -/
local instance r12DecidableEqGroupTree : DecidableEq GroupTree :=
  Classical.decEq GroupTree

/-- The number of leaves of a group tree. -/
private def groupLeaves : GroupTree → ℕ
  | .leaf _ => 1
  | .node l r => groupLeaves l + groupLeaves r

private theorem groupLeaves_pos (g : GroupTree) : 0 < groupLeaves g := by
  induction g with
  | leaf _ => simp [groupLeaves]
  | node l r ihl ihr =>
    simp only [groupLeaves]
    omega

private theorem length_steps (g : GroupTree) : g.steps.length = groupLeaves g := by
  induction g with
  | leaf down => cases down <;> rfl
  | node l r ihl ihr =>
    simp only [GroupTree.steps, List.length_append, ihl, ihr, groupLeaves]

private theorem length_groupIncrements (g : Bool × GroupTree) :
    (groupIncrements g).length = groupLeaves g.2 := by
  rcases g with ⟨a, t⟩
  simp only [groupIncrements, List.length_map, length_steps]

private theorem length_increments (gs : List (Bool × GroupTree)) :
    (increments gs).length = (gs.map fun g => groupLeaves g.2).sum := by
  rw [increments, List.length_flatten, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun g _ => length_groupIncrements g)

private theorem sum_map_groupLeaves_eq_zero_iff (gs : List (Bool × GroupTree)) :
    (gs.map fun g => groupLeaves g.2).sum = 0 ↔ gs = [] := by
  cases gs with
  | nil => simp
  | cons g rest =>
    simp only [List.map_cons, List.sum_cons]
    have hpos : 0 < groupLeaves g.2 := groupLeaves_pos g.2
    constructor
    · intro h
      exact absurd h (by omega)
    · intro h
      exact absurd h (List.cons_ne_nil g rest)

/-- Group trees with a given number of leaves. -/
private def groupTreeFinset : ℕ → Finset GroupTree
  | 0 => ∅
  | 1 => {GroupTree.leaf true, GroupTree.leaf false}
  | n + 2 =>
      ((Finset.antidiagonal n).attach.sigma fun ijh =>
        (groupTreeFinset (ijh.1.1 + 1)) ×ˢ (groupTreeFinset (ijh.1.2 + 1))).image
          fun p => GroupTree.node p.2.1 p.2.2
termination_by L => L
decreasing_by
  · simp_wf
    have h := fst_le ijh.2
    omega
  · simp_wf
    have h := snd_le ijh.2
    omega

private theorem groupTreeFinset_add_two_mem (n : ℕ) (g : GroupTree) :
    g ∈ groupTreeFinset (n + 2) ↔
      ∃ ijh : {ij : ℕ × ℕ // ij ∈ Finset.antidiagonal n},
        ∃ a ∈ groupTreeFinset (ijh.1.1 + 1),
          ∃ b ∈ groupTreeFinset (ijh.1.2 + 1), GroupTree.node a b = g := by
  rw [groupTreeFinset]
  simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_attach, Finset.mem_product,
    true_and]
  constructor
  · rintro ⟨⟨ijh, a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact ⟨ijh, a, ha, b, hb, rfl⟩
  · rintro ⟨ijh, a, ha, b, hb, rfl⟩
    exact ⟨⟨ijh, a, b⟩, ⟨ha, hb⟩, rfl⟩

private theorem mem_groupTreeFinset (L : ℕ) :
    ∀ g : GroupTree, g ∈ groupTreeFinset L ↔ groupLeaves g = L := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro g
    match L with
    | 0 =>
      rw [groupTreeFinset]
      constructor
      · intro h
        exact absurd h (Finset.notMem_empty g)
      · intro h
        have hpos := groupLeaves_pos g
        omega
    | 1 =>
      cases g with
      | leaf down =>
        cases down <;> simp [groupTreeFinset, groupLeaves]
      | node l r =>
        rw [groupTreeFinset]
        have hl := groupLeaves_pos l
        have hr := groupLeaves_pos r
        constructor
        · intro h
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h <;> simp at h
        · intro h
          simp only [groupLeaves] at h
          omega
    | n + 2 =>
      rw [groupTreeFinset_add_two_mem]
      constructor
      · rintro ⟨ijh, a, ha, b, hb, hnode⟩
        have hleaves_a : groupLeaves a = ijh.1.1 + 1 :=
          (ih (ijh.1.1 + 1) (by have := fst_le ijh.2; omega) a).mp ha
        have hleaves_b : groupLeaves b = ijh.1.2 + 1 :=
          (ih (ijh.1.2 + 1) (by have := snd_le ijh.2; omega) b).mp hb
        have hsum : ijh.1.1 + ijh.1.2 = n := Finset.mem_antidiagonal.mp ijh.2
        rw [← hnode]
        simp only [groupLeaves]
        omega
      · intro h
        cases g with
        | leaf _ =>
          simp only [groupLeaves] at h
          omega
        | node l r =>
          simp only [groupLeaves] at h
          have hl := groupLeaves_pos l
          have hr := groupLeaves_pos r
          let i := groupLeaves l - 1
          let j := groupLeaves r - 1
          have hsum : i + j = n := by omega
          have hil : groupLeaves l = i + 1 := by omega
          have hjr : groupLeaves r = j + 1 := by omega
          let ijh : {ij : ℕ × ℕ // ij ∈ Finset.antidiagonal n} :=
            ⟨(i, j), Finset.mem_antidiagonal.mpr hsum⟩
          refine ⟨ijh, l, ?_, r, ?_, rfl⟩
          · exact (ih (i + 1) (by omega) l).mpr hil
          · exact (ih (j + 1) (by omega) r).mpr hjr

private theorem groupTree_image_injOn (n : ℕ) :
    Set.InjOn (fun p : (Σ _ : {ij : ℕ × ℕ // ij ∈ Finset.antidiagonal n},
      GroupTree × GroupTree) => GroupTree.node p.2.1 p.2.2)
      (((Finset.antidiagonal n).attach.sigma fun ijh =>
        (groupTreeFinset (ijh.1.1 + 1)) ×ˢ (groupTreeFinset (ijh.1.2 + 1))) :
        Finset (Σ _ : {ij : ℕ × ℕ // ij ∈ Finset.antidiagonal n},
          GroupTree × GroupTree)) := by
  rintro ⟨ijh, a, b⟩ hx ⟨ijh', a', b'⟩ hy h
  simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, Finset.mem_attach,
    true_and] at hx hy
  simp only [GroupTree.node.injEq] at h
  rcases hx with ⟨ha, hb⟩
  rcases hy with ⟨ha', hb'⟩
  rcases h with ⟨rfl, rfl⟩
  have h1 : groupLeaves a = ijh.1.1 + 1 := (mem_groupTreeFinset _ _).mp ha
  have h2 : groupLeaves a = ijh'.1.1 + 1 := (mem_groupTreeFinset _ _).mp ha'
  have h3 : groupLeaves b = ijh.1.2 + 1 := (mem_groupTreeFinset _ _).mp hb
  have h4 : groupLeaves b = ijh'.1.2 + 1 := (mem_groupTreeFinset _ _).mp hb'
  have hfst : ijh.1.1 = ijh'.1.1 := by omega
  have hsnd : ijh.1.2 = ijh'.1.2 := by omega
  have hij : ijh = ijh' := Subtype.ext (Prod.ext hfst hsnd)
  subst hij
  rfl

private theorem card_groupTreeFinset (L : ℕ) (hL : 1 ≤ L) :
    (groupTreeFinset L).card = 2 ^ L * catalan (L - 1) := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    match L with
    | 0 => omega
    | 1 =>
      simp [groupTreeFinset]
    | n + 2 =>
      rw [groupTreeFinset, Finset.card_image_of_injOn (groupTree_image_injOn n)]
      rw [Finset.card_sigma]
      have hsum :
          ∑ ijh ∈ (Finset.antidiagonal n).attach,
              ((groupTreeFinset (ijh.1.1 + 1)) ×ˢ
                (groupTreeFinset (ijh.1.2 + 1))).card =
            ∑ ij ∈ Finset.antidiagonal n,
              ((groupTreeFinset (ij.1 + 1)) ×ˢ
                (groupTreeFinset (ij.2 + 1))).card := by
        rw [← Finset.sum_attach (s := Finset.antidiagonal n)
          (f := fun ij : ℕ × ℕ =>
            ((groupTreeFinset (ij.1 + 1)) ×ˢ
              (groupTreeFinset (ij.2 + 1))).card)]
      rw [hsum]
      have hterm : ∀ ij ∈ Finset.antidiagonal n,
          ((groupTreeFinset (ij.1 + 1)) ×ˢ
            (groupTreeFinset (ij.2 + 1))).card =
            2 ^ (n + 2) * (catalan ij.1 * catalan ij.2) := by
        intro ij hij
        rw [Finset.card_product]
        have hfst : ij.1 + 1 < n + 2 := by
          have := fst_le hij
          omega
        have hsnd : ij.2 + 1 < n + 2 := by
          have := snd_le hij
          omega
        rw [ih (ij.1 + 1) (by omega) (by omega),
          ih (ij.2 + 1) (by omega) (by omega)]
        rw [show ij.1 + 1 - 1 = ij.1 by omega,
          show ij.2 + 1 - 1 = ij.2 by omega]
        have hsum' : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
        have hpow : 2 ^ (ij.1 + 1) * 2 ^ (ij.2 + 1) = 2 ^ (n + 2) := by
          rw [← pow_add]
          congr 1
          omega
        rw [← hpow]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← catalan_succ' n]
      rw [show n + 2 - 1 = n + 1 by omega]

/-- Lists of groups whose total number of leaves is a given natural number. -/
private def decorationListFinset : ℕ → Finset (List (Bool × GroupTree))
  | 0 => {[]}
  | n + 1 =>
      ((Finset.antidiagonal n).attach.sigma fun ijh =>
        ((Finset.univ : Finset Bool) ×ˢ (groupTreeFinset (ijh.1.1 + 1))) ×ˢ
          decorationListFinset ijh.1.2).image
        fun p => p.2.1 :: p.2.2
termination_by k => k
decreasing_by
  simp_wf
  have h := snd_le ijh.2
  omega

private theorem decorationListFinset_add_one_mem (n : ℕ) (gs : List (Bool × GroupTree)) :
    gs ∈ decorationListFinset (n + 1) ↔
      ∃ ijh : {ij : ℕ × ℕ // ij ∈ Finset.antidiagonal n},
        ∃ a : Bool, ∃ t : GroupTree,
          t ∈ groupTreeFinset (ijh.1.1 + 1) ∧
          ∃ rest ∈ decorationListFinset ijh.1.2, (a, t) :: rest = gs := by
  rw [decorationListFinset]
  simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_attach, Finset.mem_product,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨ijh, ⟨⟨a, t⟩, rest⟩⟩, ⟨ht, hrest⟩, rfl⟩
    exact ⟨ijh, a, t, ht, rest, hrest, rfl⟩
  · rintro ⟨ijh, a, t, ht, rest, hrest, rfl⟩
    exact ⟨⟨ijh, ⟨⟨a, t⟩, rest⟩⟩, ⟨ht, hrest⟩, rfl⟩

private theorem mem_decorationListFinset (k : ℕ) :
    ∀ gs : List (Bool × GroupTree),
      gs ∈ decorationListFinset k ↔ (gs.map fun g => groupLeaves g.2).sum = k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro gs
    match k with
    | 0 =>
      rw [decorationListFinset]
      simp only [Finset.mem_singleton]
      exact (sum_map_groupLeaves_eq_zero_iff gs).symm
    | n + 1 =>
      rw [decorationListFinset_add_one_mem]
      constructor
      · rintro ⟨ijh, a, t, ht, rest, hrest, rfl⟩
        have hleaves : groupLeaves t = ijh.1.1 + 1 :=
          (mem_groupTreeFinset (ijh.1.1 + 1) t).mp ht
        have hsum_rest : (rest.map fun g => groupLeaves g.2).sum = ijh.1.2 :=
          (ih ijh.1.2 (by have := snd_le ijh.2; omega) rest).mp hrest
        have hadd : ijh.1.1 + ijh.1.2 = n := Finset.mem_antidiagonal.mp ijh.2
        simp only [List.map_cons, List.sum_cons, hleaves, hsum_rest]
        omega
      · intro h
        cases gs with
        | nil =>
          simp only [List.map_nil, List.sum_nil] at h
          omega
        | cons g rest =>
          rcases g with ⟨a, t⟩
          simp only [List.map_cons, List.sum_cons] at h
          let j := (rest.map fun g => groupLeaves g.2).sum
          have htpos : 0 < groupLeaves t := groupLeaves_pos t
          let i := groupLeaves t - 1
          have hsum : i + j = n := by omega
          have hil : groupLeaves t = i + 1 := by omega
          have hjlt : j < n + 1 := by omega
          let ijh : {ij : ℕ × ℕ // ij ∈ Finset.antidiagonal n} :=
            ⟨(i, j), Finset.mem_antidiagonal.mpr hsum⟩
          refine ⟨ijh, a, t, ?_, rest, ?_, rfl⟩
          · exact (mem_groupTreeFinset (i + 1) t).mpr hil
          · exact (ih j hjlt rest).mpr rfl

private theorem decoration_image_injOn (n : ℕ) :
    Set.InjOn (fun p : (Σ _ : {ij : ℕ × ℕ // ij ∈ Finset.antidiagonal n},
      (Bool × GroupTree) × List (Bool × GroupTree)) => p.2.1 :: p.2.2)
      (((Finset.antidiagonal n).attach.sigma fun ijh =>
        ((Finset.univ : Finset Bool) ×ˢ (groupTreeFinset (ijh.1.1 + 1))) ×ˢ
          decorationListFinset ijh.1.2) :
        Finset (Σ _ : {ij : ℕ × ℕ // ij ∈ Finset.antidiagonal n},
          (Bool × GroupTree) × List (Bool × GroupTree))) := by
  rintro ⟨ijh, ⟨a, t⟩, rest⟩ hx ⟨ijh', ⟨a', t'⟩, rest'⟩ hy h
  simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, Finset.mem_attach,
    Finset.mem_univ, true_and] at hx hy
  simp only [List.cons.injEq, Prod.mk.injEq] at h
  rcases hx with ⟨ht, hrest⟩
  rcases hy with ⟨ht', hrest'⟩
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
  have h1 : groupLeaves t = ijh.1.1 + 1 := (mem_groupTreeFinset _ _).mp ht
  have h2 : groupLeaves t = ijh'.1.1 + 1 := (mem_groupTreeFinset _ _).mp ht'
  have h3 : (rest.map fun g => groupLeaves g.2).sum = ijh.1.2 :=
    (mem_decorationListFinset _ _).mp hrest
  have h4 : (rest.map fun g => groupLeaves g.2).sum = ijh'.1.2 :=
    (mem_decorationListFinset _ _).mp hrest'
  have hfst : ijh.1.1 = ijh'.1.1 := by omega
  have hsnd : ijh.1.2 = ijh'.1.2 := by omega
  have hij : ijh = ijh' := Subtype.ext (Prod.ext hfst hsnd)
  subst hij
  rfl

private theorem card_decorationListFinset_succ (n : ℕ) :
    (decorationListFinset (n + 1)).card =
      ∑ ij ∈ Finset.antidiagonal n,
        2 * (2 ^ (ij.1 + 1) * catalan ij.1) * (decorationListFinset ij.2).card := by
  rw [decorationListFinset, Finset.card_image_of_injOn (decoration_image_injOn n)]
  rw [Finset.card_sigma]
  have hsum :
      ∑ ijh ∈ (Finset.antidiagonal n).attach,
          (((Finset.univ : Finset Bool) ×ˢ (groupTreeFinset (ijh.1.1 + 1))) ×ˢ
            decorationListFinset ijh.1.2).card =
        ∑ ij ∈ Finset.antidiagonal n,
          (((Finset.univ : Finset Bool) ×ˢ (groupTreeFinset (ij.1 + 1))) ×ˢ
            decorationListFinset ij.2).card := by
    rw [← Finset.sum_attach (s := Finset.antidiagonal n)
      (f := fun ij : ℕ × ℕ =>
        (((Finset.univ : Finset Bool) ×ˢ (groupTreeFinset (ij.1 + 1))) ×ˢ
          decorationListFinset ij.2).card)]
  rw [hsum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_bool,
    card_groupTreeFinset (ij.1 + 1) (by omega)]
  rw [show ij.1 + 1 - 1 = ij.1 by omega]

private theorem two_mul_sum_catalan_mul_centralBinom (n : ℕ) :
    2 * (∑ ij ∈ Finset.antidiagonal n,
          catalan ij.1 * Nat.centralBinom ij.2) = Nat.centralBinom (n + 1) := by
  set S := ∑ ij ∈ Finset.antidiagonal n, catalan ij.1 * Nat.centralBinom ij.2 with hS
  let f : ℕ × ℕ → ℕ := fun ij => (ij.2 + 1) * (catalan ij.1 * catalan ij.2)
  let g : ℕ × ℕ → ℕ := fun ij => (ij.1 + 1) * (catalan ij.1 * catalan ij.2)
  have hSf : S = ∑ ij ∈ Finset.antidiagonal n, f ij := by
    rw [hS]
    refine Finset.sum_congr rfl fun ij _ => ?_
    simp only [f]
    rw [← succ_mul_catalan_eq_centralBinom ij.2]
    ring
  have hfg : ∑ ij ∈ Finset.antidiagonal n, f ij =
      ∑ ij ∈ Finset.antidiagonal n, g ij := by
    have hswap := Finset.Nat.sum_antidiagonal_swap (n := n) (f := f)
    simpa [f, g, Prod.swap, mul_comm, mul_left_comm, mul_assoc] using hswap.symm
  have hFG : (∑ ij ∈ Finset.antidiagonal n, f ij) +
      (∑ ij ∈ Finset.antidiagonal n, g ij) = (n + 2) * catalan (n + 1) := by
    calc
      (∑ ij ∈ Finset.antidiagonal n, f ij) +
          (∑ ij ∈ Finset.antidiagonal n, g ij)
          = ∑ ij ∈ Finset.antidiagonal n,
              ((ij.2 + 1) + (ij.1 + 1)) * (catalan ij.1 * catalan ij.2) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun ij _ => ?_
                simp only [f, g]
                ring
      _ = ∑ ij ∈ Finset.antidiagonal n,
            (n + 2) * (catalan ij.1 * catalan ij.2) := by
              refine Finset.sum_congr rfl fun ij hij => ?_
              have h := Finset.mem_antidiagonal.mp hij
              rw [show (ij.2 + 1) + (ij.1 + 1) = n + 2 by omega]
      _ = (n + 2) * catalan (n + 1) := by
            rw [← Finset.mul_sum, ← catalan_succ' n]
  calc
    2 * S = 2 * ∑ ij ∈ Finset.antidiagonal n, f ij := by rw [hSf]
    _ = (∑ ij ∈ Finset.antidiagonal n, f ij) +
          (∑ ij ∈ Finset.antidiagonal n, f ij) := by ring
    _ = (∑ ij ∈ Finset.antidiagonal n, f ij) +
          (∑ ij ∈ Finset.antidiagonal n, g ij) := by rw [hfg]
    _ = (n + 2) * catalan (n + 1) := hFG
    _ = Nat.centralBinom (n + 1) := by
          have h := succ_mul_catalan_eq_centralBinom (n + 1)
          rw [show n + 2 = (n + 1) + 1 by omega]
          exact h

private theorem card_decorationListFinset_eq (k : ℕ) :
    (decorationListFinset k).card = 2 ^ k * Nat.centralBinom k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      simp [decorationListFinset]
    | n + 1 =>
      rw [card_decorationListFinset_succ n]
      have hterm : ∀ ij ∈ Finset.antidiagonal n,
          2 * (2 ^ (ij.1 + 1) * catalan ij.1) * (decorationListFinset ij.2).card =
            2 ^ (n + 2) * (catalan ij.1 * Nat.centralBinom ij.2) := by
        intro ij hij
        have hsj : ij.2 < n + 1 := by
          have := snd_le hij
          omega
        rw [ih ij.2 hsj]
        have hsum : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
        have hpow : 2 * 2 ^ (ij.1 + 1) * 2 ^ ij.2 = 2 ^ (n + 2) := by
          have hstep : 2 * 2 ^ (ij.1 + 1) = 2 ^ (ij.1 + 2) := by
            rw [mul_comm, ← pow_succ]
          rw [hstep, ← pow_add]
          congr 1
          omega
        calc
          2 * (2 ^ (ij.1 + 1) * catalan ij.1) *
              (2 ^ ij.2 * Nat.centralBinom ij.2)
              = (2 * 2 ^ (ij.1 + 1) * 2 ^ ij.2) *
                  (catalan ij.1 * Nat.centralBinom ij.2) := by ring
          _ = 2 ^ (n + 2) * (catalan ij.1 * Nat.centralBinom ij.2) := by rw [hpow]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have h2S := two_mul_sum_catalan_mul_centralBinom n
      calc
        2 ^ (n + 2) * (∑ ij ∈ Finset.antidiagonal n,
            catalan ij.1 * Nat.centralBinom ij.2)
            = 2 ^ (n + 1) * (2 * (∑ ij ∈ Finset.antidiagonal n,
                catalan ij.1 * Nat.centralBinom ij.2)) := by
                  rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
                  ring
        _ = 2 ^ (n + 1) * Nat.centralBinom (n + 1) := by rw [h2S]

/-- A vertex with `k` children has `2^k (2k choose k)` decorations. -/
theorem natCard_decoration (k : ℕ) : Nat.card (Decoration k) = 2 ^ k * (2 * k).choose k := by
  have hmem : ∀ gs : List (Bool × GroupTree),
      gs ∈ decorationListFinset k ↔ (increments gs).length = k := by
    intro gs
    have h := mem_decorationListFinset k gs
    rw [length_increments]
    exact h
  have hcard : Nat.card (Decoration k) = (decorationListFinset k).card :=
    Nat.subtype_card (decorationListFinset k) hmem
  rw [hcard, card_decorationListFinset_eq k, Nat.centralBinom_eq_two_mul_choose k]

end BrownianMap
