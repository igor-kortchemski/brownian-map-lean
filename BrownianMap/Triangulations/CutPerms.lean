/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.SplitPermDefs
public import BrownianMap.Triangulations.CodingDefs

/-!
# Cutting the flat edges

For a pointed planar map, the flat edges are cut into pairs of darts: `cutPerms` builds the
split edge and vertex permutations together with the inclusion of the original darts.
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps
open scoped Classical

namespace BrownianMap.TriCoding

noncomputable section

/-- Flatness of an edge is unchanged when its dart is reversed. -/
lemma flat_edge_iff {k : ℕ} (R : RawPointedPlanarMap k) (d : Dart k) :
    flat R (R.rotation.edge d) ↔ flat R d := by
  simp only [flat, R.rotation.edge_involutive]
  exact eq_comm

/-- The involution on the original darts and the midpoint darts, one for each flat dart. -/
private def cutAlphaFun {k : ℕ} (R : RawPointedPlanarMap k)
    (d : Dart k ⊕ {d // flat R d}) : Dart k ⊕ {d // flat R d} :=
  match d with
  | .inl x => if h : flat R x then .inr ⟨x, h⟩ else .inl (R.rotation.edge x)
  | .inr d => .inl d.1

private lemma cutAlphaFun_invol {k : ℕ} (R : RawPointedPlanarMap k) :
    Function.Involutive (cutAlphaFun R) := by
  intro d
  cases d with
  | inl x =>
    by_cases hx : flat R x
    · simp only [cutAlphaFun, dite_eq_left hx]
    · have hxe : ¬ flat R (R.rotation.edge x) := fun h =>
          hx ((flat_edge_iff R x).mp h)
      simp only [cutAlphaFun, dite_eq_right hx, dite_eq_right hxe, R.rotation.edge_involutive]
  | inr y =>
    simp only [cutAlphaFun, dite_eq_left y.2]

/-- The involution `α` on the original darts and the midpoint darts. -/
private def cutAlpha {k : ℕ} (R : RawPointedPlanarMap k) :
    Equiv.Perm (Dart k ⊕ {d // flat R d}) where
  toFun := cutAlphaFun R
  invFun := cutAlphaFun R
  left_inv := cutAlphaFun_invol R
  right_inv := cutAlphaFun_invol R

private lemma cutAlpha_inl_flat {k : ℕ} (R : RawPointedPlanarMap k) {x : Dart k}
    (hx : flat R x) : cutAlpha R (.inl x) = .inr ⟨x, hx⟩ := by
  change cutAlphaFun R (.inl x) = .inr ⟨x, hx⟩
  simp only [cutAlphaFun, dite_eq_left hx]

private lemma cutAlpha_inl_not_flat {k : ℕ} (R : RawPointedPlanarMap k) {x : Dart k}
    (hx : ¬ flat R x) : cutAlpha R (.inl x) = .inl (R.rotation.edge x) := by
  change cutAlphaFun R (.inl x) = .inl (R.rotation.edge x)
  simp only [cutAlphaFun, dite_eq_right hx]

private lemma cutAlpha_inr {k : ℕ} (R : RawPointedPlanarMap k) (x : {d // flat R d}) :
    cutAlpha R (.inr x) = .inl x.1 := rfl

/-- The rotation `σ` on the original darts and the midpoint darts: it exchanges the two midpoint
darts of a flat edge. -/
private def cutSigmaFun {k : ℕ} (R : RawPointedPlanarMap k)
    (d : Dart k ⊕ {d // flat R d}) : Dart k ⊕ {d // flat R d} :=
  match d with
  | .inl x => .inl (R.rotation.vertex x)
  | .inr x => .inr ⟨R.rotation.edge x.1, (flat_edge_iff R x.1).mpr x.2⟩

/-- The inverse of `cutSigmaFun`. -/
private def cutSigmaInvFun {k : ℕ} (R : RawPointedPlanarMap k)
    (d : Dart k ⊕ {d // flat R d}) : Dart k ⊕ {d // flat R d} :=
  match d with
  | .inl x => .inl (R.rotation.vertex.symm x)
  | .inr x => .inr ⟨R.rotation.edge x.1, (flat_edge_iff R x.1).mpr x.2⟩

private lemma cutSigma_left_inv {k : ℕ} (R : RawPointedPlanarMap k) :
    Function.LeftInverse (cutSigmaInvFun R) (cutSigmaFun R) := by
  intro d
  cases d with
  | inl x => simp [cutSigmaFun, cutSigmaInvFun]
  | inr x =>
    simp only [cutSigmaFun, cutSigmaInvFun]
    refine congrArg Sum.inr (Subtype.ext ?_)
    exact R.rotation.edge_involutive x.1

private lemma cutSigma_right_inv {k : ℕ} (R : RawPointedPlanarMap k) :
    Function.RightInverse (cutSigmaInvFun R) (cutSigmaFun R) := by
  intro d
  cases d with
  | inl x => simp [cutSigmaFun, cutSigmaInvFun]
  | inr x =>
    simp only [cutSigmaFun, cutSigmaInvFun]
    refine congrArg Sum.inr (Subtype.ext ?_)
    exact R.rotation.edge_involutive x.1

private def cutSigma {k : ℕ} (R : RawPointedPlanarMap k) :
    Equiv.Perm (Dart k ⊕ {d // flat R d}) where
  toFun := cutSigmaFun R
  invFun := cutSigmaInvFun R
  left_inv := cutSigma_left_inv R
  right_inv := cutSigma_right_inv R

private lemma cutSigma_inr {k : ℕ} (R : RawPointedPlanarMap k) (x : {d // flat R d}) :
    cutSigma R (.inr x) =
      .inr ⟨R.rotation.edge x.1, (flat_edge_iff R x.1).mpr x.2⟩ := rfl

/-- The inclusion of the original darts among the darts on the left of the sum. -/
private def cutEmbedding (α β : Type*) :
    α ≃ {d : α ⊕ β // ¬ d.isRight = true} where
  toFun x := ⟨.inl x, by simp⟩
  invFun d :=
    match h : d.1 with
    | .inl x => x
    | .inr _ => False.elim (d.2 (by rw [h]; rfl))
  left_inv _ := rfl
  right_inv d := by
    rcases d with ⟨d, hd⟩
    cases d with
    | inl _ => rfl
    | inr _ => exact (hd rfl).elim

private lemma cutEmbedding_val {α β : Type*} (x : α) :
    (cutEmbedding α β x).1 = .inl x := rfl

/-- For every pointed planar map `R`, there exist permutations `α` and `σ` of the original darts
together with one midpoint dart for each flat dart, and an embedding `i` of the original darts, such
that `SplitPerm α σ R.rotation.edge R.rotation.vertex (fun d => d.isRight = true) i` holds.
Moreover, `α` has no fixed points, sends each midpoint dart to its original dart and each flat
original dart to its midpoint dart, sends a non-flat original dart to the opposite dart of its edge,
and `i` sends each original dart to itself. -/
theorem cutPerms {k : ℕ} (R : RawPointedPlanarMap k) :
    ∃ (α σ : Equiv.Perm (Dart k ⊕ {d // flat R d}))
      (i : Dart k ≃ {d : Dart k ⊕ {d // flat R d} // ¬ d.isRight = true}),
      SplitPerm α σ R.rotation.edge R.rotation.vertex (fun d => d.isRight = true) i ∧
      (∀ d, α d ≠ d) ∧ (∀ x, (i x).1 = .inl x) ∧ (∀ d, α (.inr d) = .inl d.1) ∧
      ∀ x, (α (.inl x)).isRight = true ↔ flat R x := by
  refine ⟨cutAlpha R, cutSigma R, cutEmbedding (Dart k) {d // flat R d}, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine
      { invol := fun d => cutAlphaFun_invol R d
        turn := fun x => rfl
        two := ?_
        separate := ?_
        direct := ?_
        across := ?_ }
    · intro d hd
      cases d with
      | inl _ => exact (Bool.false_ne_true hd).elim
      | inr y =>
        constructor
        · intro h
          rw [cutSigma_inr] at h
          have hy : R.rotation.edge y.1 = y.1 := by
            have hs : (⟨R.rotation.edge y.1, (flat_edge_iff R y.1).mpr y.2⟩ :
                {d // flat R d}) = y := Sum.inr.inj h
            exact congrArg Subtype.val hs
          exact R.rotation.edge_fixedPointFree y.1 hy
        · rw [cutSigma_inr, cutSigma_inr]
          exact congrArg Sum.inr (Subtype.ext (R.rotation.edge_involutive y.1))
    · intro d hd
      cases d with
      | inl _ => exact (Bool.false_ne_true hd).elim
      | inr y =>
        rw [cutAlpha_inr]
        simp
    · intro x h
      simp only [cutEmbedding_val] at h
      by_cases hx : flat R x
      · simp only [cutAlpha_inl_flat R hx] at h
        exact (h rfl).elim
      · simp only [cutEmbedding_val, cutAlpha_inl_not_flat R hx]
    · intro x h
      simp only [cutEmbedding_val] at h
      by_cases hx : flat R x
      · simp only [cutEmbedding_val, cutAlpha_inl_flat R hx, cutSigma_inr,
          cutAlpha_inr]
      · simp only [cutAlpha_inl_not_flat R hx] at h
        simp at h
  · intro d
    cases d with
    | inl x =>
      by_cases hx : flat R x
      · rw [cutAlpha_inl_flat R hx]
        simp
      · rw [cutAlpha_inl_not_flat R hx]
        intro h
        exact R.rotation.edge_fixedPointFree x (Sum.inl.inj h)
    | inr y =>
      rw [cutAlpha_inr]
      simp
  · intro x
    rfl
  · intro d
    exact cutAlpha_inr R d
  · intro x
    by_cases hx : flat R x
    · rw [cutAlpha_inl_flat R hx]
      simp [hx]
    · rw [cutAlpha_inl_not_flat R hx]
      simp [hx]

end

end BrownianMap.TriCoding
