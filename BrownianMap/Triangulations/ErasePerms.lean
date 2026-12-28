/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.SplitPermDefs
public import BrownianMap.Triangulations.CodingDefs
public import BrownianMap.Triangulations.OrbitTransport
import Mathlib.Algebra.Group.End
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Erasing marked vertices

A vertex permutation whose marked orbits have size two restricts to a permutation of unmarked
darts, and the edge involution composes with it across each marked orbit.
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps

namespace BrownianMap.TriCoding

noncomputable section

private lemma orbit_deg_two {α : Type*} [Finite α] (f : Equiv.Perm α) (x : α)
    (h : Nat.card {y // f.SameCycle x y} = 2) :
    f x ≠ x ∧ f (f x) = x := by
  let S : Set α := {y | f.SameCycle x y}
  have hS : S.ncard = 2 := h
  have h1 : f x ≠ x := by
    intro hx
    have hsub : S ⊆ {x} := fun y hy => by
      exact Set.mem_singleton_iff.mpr (hy.eq_of_left hx).symm
    have hle := Set.ncard_le_ncard hsub
    rw [Set.ncard_singleton] at hle
    omega
  refine ⟨h1, ?_⟩
  by_contra h2
  have h3 : f (f x) ≠ f x := fun h => h1 (f.injective h)
  have hsub : ({x, f x, f (f x)} : Set α) ⊆ S := by
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)
    · exact Equiv.Perm.sameCycle_apply_right.mpr
        (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _))
  have hcard : ({x, f x, f (f x)} : Set α).ncard = 3 := by
    have hmem : x ∉ ({f x, f (f x)} : Set α) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨h1.symm, fun hx => h2 hx.symm⟩
    rw [Set.ncard_insert_of_notMem hmem, Set.ncard_pair h3.symm]
  have hle := Set.ncard_le_ncard hsub
  omega

private lemma src_eq_iff_sameCycle {m : ℕ} (B : Bip m) (d e : Dart m) :
    src B d = src B e ↔ B.rotation.vertex.SameCycle d e :=
  orbit_eq_iff_sameCycle _ d e

private lemma marked_orbit_card {m : ℕ} (B : Bip m) (M : BV B → Prop)
    (degree : ∀ v, M v → Nat.card {d // src B d = v} = 2)
    {u : Dart m} (hu : M (src B u)) :
    Nat.card {d // B.rotation.vertex.SameCycle u d} = 2 := by
  let e : {d : Dart m // src B d = src B u} ≃
      {d : Dart m // B.rotation.vertex.SameCycle u d} :=
    Equiv.subtypeEquivRight fun d => by
      rw [src_eq_iff_sameCycle]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
  rw [← Nat.card_congr e]
  exact degree (src B u) hu

private lemma marked_vertex_apply {m : ℕ} (B : Bip m) (M : BV B → Prop)
    (degree : ∀ v, M v → Nat.card {d // src B d = v} = 2)
    {u : Dart m} (hu : M (src B u)) :
    B.rotation.vertex u ≠ u ∧ B.rotation.vertex (B.rotation.vertex u) = u :=
  orbit_deg_two B.rotation.vertex u (marked_orbit_card B M degree hu)

private def eraseEdgeFun {m : ℕ} (B : Bip m) (M : BV B → Prop)
    (hsep : ∀ d, M (src B d) → ¬ M (src B (B.rotation.edge d))) :
    {d : Dart m // ¬ M (src B d)} → {d : Dart m // ¬ M (src B d)} := by
  classical
  intro x
  let u := B.rotation.edge x.1
  exact if hu : M (src B u) then
    ⟨B.rotation.edge (B.rotation.vertex u), by
      apply hsep (B.rotation.vertex u)
      rw [src_vertex]
      exact hu⟩
  else
    ⟨u, hu⟩

private lemma eraseEdgeFun_direct {m : ℕ} (B : Bip m) (M : BV B → Prop)
    (hsep : ∀ d, M (src B d) → ¬ M (src B (B.rotation.edge d)))
    (x : {d : Dart m // ¬ M (src B d)})
    (hx : ¬ M (src B (B.rotation.edge x.1))) :
    (eraseEdgeFun B M hsep x).1 = B.rotation.edge x.1 := by
  simp [eraseEdgeFun, hx]

private lemma eraseEdgeFun_across {m : ℕ} (B : Bip m) (M : BV B → Prop)
    (hsep : ∀ d, M (src B d) → ¬ M (src B (B.rotation.edge d)))
    (x : {d : Dart m // ¬ M (src B d)})
    (hx : M (src B (B.rotation.edge x.1))) :
    (eraseEdgeFun B M hsep x).1 =
      B.rotation.edge (B.rotation.vertex (B.rotation.edge x.1)) := by
  simp [eraseEdgeFun, hx]

private lemma eraseEdgeFun_involutive {m : ℕ} (B : Bip m) (M : BV B → Prop)
    (degree : ∀ v, M v → Nat.card {d // src B d = v} = 2)
    (hsep : ∀ d, M (src B d) → ¬ M (src B (B.rotation.edge d))) :
    Function.Involutive (eraseEdgeFun B M hsep) := by
  intro x
  by_cases hx : M (src B (B.rotation.edge x.1))
  · have hσ := marked_vertex_apply B M degree hx
    have hxval := eraseEdgeFun_across B M hsep x hx
    have hx2 : M (src B (B.rotation.edge (eraseEdgeFun B M hsep x).1)) := by
      rw [hxval, B.rotation.edge_involutive, src_vertex]
      exact hx
    have hval2 := eraseEdgeFun_across B M hsep (eraseEdgeFun B M hsep x) hx2
    apply Subtype.ext
    rw [hval2, hxval, B.rotation.edge_involutive, hσ.2]
    exact B.rotation.edge_involutive x.1
  · have hxval := eraseEdgeFun_direct B M hsep x hx
    have hx2 : ¬ M (src B (B.rotation.edge (eraseEdgeFun B M hsep x).1)) := by
      rw [hxval, B.rotation.edge_involutive]
      exact x.2
    have hval2 := eraseEdgeFun_direct B M hsep (eraseEdgeFun B M hsep x) hx2
    apply Subtype.ext
    rw [hval2, hxval, B.rotation.edge_involutive]

/-- Skipping each marked vertex orbit of size two gives a split permutation pair; the edge
permutation across a marked orbit has no fixed unmarked dart. -/
theorem erasePerms {m : ℕ} (B : Bip m) (M : BV B → Prop)
    (degree : ∀ v, M v → Nat.card {d // src B d = v} = 2)
    (separate : ∀ d, M (src B d) → ¬ M (src B (B.rotation.edge d))) :
    ∃ β τ : Equiv.Perm {d // ¬ M (src B d)},
      SplitPerm B.rotation.edge B.rotation.vertex β τ (fun d => M (src B d)) (Equiv.refl _) ∧
      ∀ x, β x ≠ x := by
  let E := {d : Dart m // ¬ M (src B d)}
  let β : Equiv.Perm E :=
    Function.Involutive.toPerm (eraseEdgeFun B M separate)
      (eraseEdgeFun_involutive B M degree separate)
  have hβ : ∀ x : E, β x = eraseEdgeFun B M separate x := fun _ => rfl
  have hp : ∀ d, (¬ M (src B (B.rotation.vertex d))) ↔ ¬ M (src B d) := by
    intro d
    rw [src_vertex]
  let τ : Equiv.Perm E :=
    B.rotation.vertex.subtypePerm (p := fun d => ¬ M (src B d)) hp
  refine ⟨β, τ, ?_, ?_⟩
  · refine
      { invol := B.rotation.edge_involutive
        turn := ?_
        two := ?_
        separate := separate
        direct := ?_
        across := ?_ }
    · intro x
      rfl
    · intro d hd
      exact marked_vertex_apply B M degree hd
    · intro x hx
      change (β x).1 = B.rotation.edge x.1
      rw [hβ]
      exact eraseEdgeFun_direct B M separate x hx
    · intro x hx
      change (β x).1 = B.rotation.edge (B.rotation.vertex (B.rotation.edge x.1))
      rw [hβ]
      exact eraseEdgeFun_across B M separate x hx
  · intro x hfix
    have hfixval : (eraseEdgeFun B M separate x).1 = x.1 :=
      congrArg Subtype.val (hβ x |>.trans hfix)
    by_cases hx : M (src B (B.rotation.edge x.1))
    · have hσ := marked_vertex_apply B M degree hx
      have hxval := eraseEdgeFun_across B M separate x hx
      have hEdge : B.rotation.edge (B.rotation.vertex (B.rotation.edge x.1)) = x.1 :=
        hxval.symm.trans hfixval
      have hEq : B.rotation.vertex (B.rotation.edge x.1) = B.rotation.edge x.1 := by
        have hc := congrArg B.rotation.edge hEdge
        simpa only [B.rotation.edge_involutive] using hc
      exact hσ.1 hEq
    · have hxval := eraseEdgeFun_direct B M separate x hx
      have hEdge : B.rotation.edge x.1 = x.1 := hxval.symm.trans hfixval
      exact B.rotation.edge_fixedPointFree x.1 hEdge

end

end BrownianMap.TriCoding
