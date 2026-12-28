/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.SplitPermDefs
public import BrownianMap.Triangulations.CodingDefs
public import BrownianMap.Triangulations.OrbitTransport
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Numbering the darts of a planar system

Any finite connected genus-zero rotation system on `2 * k` darts can be numbered by `Fin (2 * k)`,
and a bipartite one carries a compatible Boolean colouring in that numbering.
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps

namespace BrownianMap.TriCoding

noncomputable section

private lemma foldl_map_permCongr {D E : Type*} (e : D ≃ E)
    (gs : List (Equiv.Perm D)) (x : D) :
    (gs.map e.permCongr).foldl (fun y g => g y) (e x) =
      e (gs.foldl (fun y g => g y) x) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons, Equiv.permCongr_apply,
      Equiv.symm_apply_apply]
    exact ih (g x)

private theorem exists_planarRotation {D : Type*} [Finite D] {k : ℕ}
    (α σ : Equiv.Perm D) (hD : Nat.card D = 2 * k)
    (h₁ : ∀ d, α (α d) = d) (h₂ : ∀ d, α d ≠ d)
    (h₃ : RotationConnected α σ)
    (h₄ : Nat.card (OrbitClass σ) + Nat.card (OrbitClass (α.trans σ)) = k + 2) :
    ∃ (R : PlanarRotationSystem k) (e : D ≃ Dart k),
      (∀ d, e (α d) = R.edge (e d)) ∧ ∀ d, e (σ d) = R.vertex (e d) := by
  let e : D ≃ Dart k := Finite.equivFinOfCardEq hD
  let edge : Equiv.Perm (Dart k) := e.permCongr α
  let vertex : Equiv.Perm (Dart k) := e.permCongr σ
  have hedge : ∀ d, e (α d) = edge (e d) := by
    intro d
    simp [edge, Equiv.permCongr_apply]
  have hvertex : ∀ d, e (σ d) = vertex (e d) := by
    intro d
    simp [vertex, Equiv.permCongr_apply]
  have edge_involutive : ∀ d, edge (edge d) = d := by
    intro d
    simp only [edge, Equiv.permCongr_apply]
    rw [e.symm_apply_apply, h₁, e.apply_symm_apply]
  have edge_fixedPointFree : ∀ d, edge d ≠ d := by
    intro d hd
    have h : α (e.symm d) = e.symm d := by
      apply e.injective
      simpa [edge, Equiv.permCongr_apply] using hd
    exact h₂ (e.symm d) h
  have connected : RotationConnected edge vertex := by
    intro x y
    obtain ⟨gs, hgs, hfold⟩ := h₃ (e.symm x) (e.symm y)
    refine ⟨gs.map e.permCongr, ?_, ?_⟩
    · intro g hg
      obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      rcases hgs g' hg' with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · right; left
        dsimp only [edge]
        apply Equiv.ext
        intro z
        rw [Equiv.eq_symm_apply (e := e.permCongr α)]
        simp [Equiv.permCongr_apply]
      · exact Or.inr (Or.inr (Or.inl rfl))
      · right; right; right
        dsimp only [vertex]
        apply Equiv.ext
        intro z
        rw [Equiv.eq_symm_apply (e := e.permCongr σ)]
        simp [Equiv.permCongr_apply]
    · rw [← e.apply_symm_apply x, foldl_map_permCongr e gs (e.symm x), hfold,
        e.apply_symm_apply]
  have hface : ∀ d, e ((α.trans σ) d) = (edge.trans vertex) (e d) := by
    intro d
    change e (σ (α d)) = vertex (edge (e d))
    rw [hvertex, hedge]
  have hgenus : Nat.card (OrbitClass vertex) +
      Nat.card (OrbitClass (edge.trans vertex)) = k + 2 := by
    rw [← Nat.card_congr (orbitEquivOfConj e hvertex),
      ← Nat.card_congr (orbitEquivOfConj e hface)]
    exact h₄
  exact
    ⟨{ edge := edge
       vertex := vertex
       edge_involutive := edge_involutive
       edge_fixedPointFree := edge_fixedPointFree
       connected := connected
       genus_zero := hgenus },
      e, hedge, hvertex⟩

/-- Every finite connected genus-zero rotation system on `2 * k` darts can be numbered by
`Fin (2 * k)` so that its edge and vertex permutations are those of a `PlanarRotationSystem k`. -/
theorem planarOfPerms {D : Type*} [Finite D] {k : ℕ} (α σ : Equiv.Perm D)
    (hD : Nat.card D = 2 * k) (h₁ : ∀ d, α (α d) = d) (h₂ : ∀ d, α d ≠ d)
    (h₃ : RotationConnected α σ)
    (h₄ : Nat.card (OrbitClass σ) + Nat.card (OrbitClass (α.trans σ)) = k + 2) :
    ∃ (R : PlanarRotationSystem k) (e : D ≃ Dart k),
      (∀ d, e (α d) = R.edge (e d)) ∧ ∀ d, e (σ d) = R.vertex (e d) :=
  exists_planarRotation α σ hD h₁ h₂ h₃ h₄

/-- Every finite connected genus-zero rotation system on `2 * k` darts with a Boolean colouring
complemented along edges and constant around vertices can be numbered by `Fin (2 * k)` so that its
edge and vertex permutations are those of a `BDGJSRotationSystem k`. -/
theorem bipOfPerms {D : Type*} [Finite D] {k : ℕ} (α σ : Equiv.Perm D)
    (hD : Nat.card D = 2 * k) (h₁ : ∀ d, α (α d) = d) (h₂ : ∀ d, α d ≠ d)
    (h₃ : RotationConnected α σ)
    (h₄ : Nat.card (OrbitClass σ) + Nat.card (OrbitClass (α.trans σ)) = k + 2)
    (c : D → Bool) (h₅ : ∀ d, c (α d) = !c d) (h₆ : ∀ d, c (σ d) = c d) :
    ∃ (R : BDGJSRotationSystem k) (e : D ≃ Dart k),
      (∀ d, e (α d) = R.edge (e d)) ∧ ∀ d, e (σ d) = R.vertex (e d) := by
  obtain ⟨P, e, hα, hσ⟩ := exists_planarRotation α σ hD h₁ h₂ h₃ h₄
  let c' : Dart k → Bool := fun x => c (e.symm x)
  have hedge_symm : ∀ x : Dart k, e.symm (P.edge x) = α (e.symm x) := by
    intro x
    have h := congrArg e.symm (hα (e.symm x))
    simpa using h.symm
  have hvertex_symm : ∀ x : Dart k, e.symm (P.vertex x) = σ (e.symm x) := by
    intro x
    have h := congrArg e.symm (hσ (e.symm x))
    simpa using h.symm
  have hc_edge : ∀ x : Dart k, c' (P.edge x) = !c' x := by
    intro x
    dsimp [c']
    rw [hedge_symm x, h₅]
  have hc_vertex : ∀ x : Dart k, c' (P.vertex x) = c' x := by
    intro x
    dsimp [c']
    rw [hvertex_symm x, h₆]
  exact
    ⟨{ edge := P.edge
       vertex := P.vertex
       edge_involutive := P.edge_involutive
       edge_fixedPointFree := P.edge_fixedPointFree
       bipartite := ⟨c', hc_edge, hc_vertex⟩
       connected := P.connected
       genus_zero := P.genus_zero },
      e, hα, hσ⟩

end

end BrownianMap.TriCoding
