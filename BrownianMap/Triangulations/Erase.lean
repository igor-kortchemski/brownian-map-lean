/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.SplitPermFaces
public import BrownianMap.Triangulations.DartNumbering
public import BrownianMap.Triangulations.ErasePerms
public import BrownianMap.Triangulations.SplitMetric
public import BrownianMap.Triangulations.CodingFrame
import Mathlib.Logic.Equiv.Sum
import Mathlib.SetTheory.Cardinal.Finite
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxReconstruction
import all BGW.RandomMaps.LabelledMobileAuxInverseIncidence
import all BGW.RandomMaps.LabelledMobileAuxFaceDegree
import all BGW.RandomMaps.LabelledMobile

/-!
# Erasing the midpoints

Erasing the marked vertices of a marked bipartite map gives a pointed triangulation whose root
edge is not flat. The face degrees and Euler's formula give its number of edges.
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps

namespace BrownianMap.TriCoding

noncomputable section

/-! ### Orbits and fibres -/

/-- A map between finite types whose fibres all have `c` elements. -/
private theorem card_eq_card_mul {X Y : Type*} [Finite X] [Finite Y] (g : X → Y) (c : ℕ)
    (h : ∀ y, Nat.card {x // g x = y} = c) : Nat.card X = Nat.card Y * c := by
  classical
  have : Fintype Y := Fintype.ofFinite Y
  have h' := Nat.card_sigma (β := fun y => {x // g x = y})
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv g)] at h'
  rw [h', Finset.sum_congr rfl fun y _ => h y]
  simp [Nat.card_eq_fintype_card]

private theorem card_add_card_not {X : Type*} [Finite X] (p : X → Prop) :
    Nat.card X = Nat.card {x // p x} + Nat.card {x // ¬ p x} := by
  classical
  rw [Nat.card_congr (Equiv.sumCompl p).symm, Nat.card_sum]

/-! ### Marked darts -/

/-- The marked darts of a face and the marked darts with this face on their right are in
bijection by the vertex permutation. -/
private theorem card_marked_face {n m : ℕ} {B : Bip m} {M : BV B → Prop} (hM : Good n B M)
    (f : BF B) : Nat.card {d // M (src B d) ∧ orbit (facePerm B.rotation) d = f} =
      Nat.card {d // incident B f d ∧ M (src B d)} := by
  refine (Nat.card_congr (B.rotation.vertex.subtypeEquiv fun d => ?_)).symm
  have hf : orbit (facePerm B.rotation) (B.rotation.vertex d) = rightFace B d := by
    have h := orbit_perm_apply (facePerm B.rotation) (B.rotation.edge d)
    have h' : facePerm B.rotation (B.rotation.edge d) = B.rotation.vertex d :=
      congrArg B.rotation.vertex (B.rotation.edge_involutive d)
    rw [h'] at h
    exact h
  rw [src_vertex, hf]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hM.down d h.1, h.2⟩, h.1⟩⟩

/-- Half of the darts of a face have this face on the right of their descending opposite. -/
private theorem two_mul_card_incident {m : ℕ} (B : Bip m) (f : BF B) :
    faceDegree f = 2 * Nat.card {d // incident B f d} := by
  rw [faceDegree_eq_natCard_orbit, face_card_twice_ascents B f]
  congr 1
  refine (Nat.card_congr (B.rotation.edge.subtypeEquiv fun d => ?_)).symm
  rw [isDescent_edge, Bool.not_eq_false']
  exact and_comm.trans
    (and_congr_right' (decide_eq_true_iff.trans (desc_iff_radial_eq_succ B d)).symm)

/-- Erasing the marked darts of a face leaves three darts. -/
private theorem card_face_eq {n m : ℕ} {B : Bip m} {M : BV B → Prop} (hM : Good n B M)
    (f : BF B) : Nat.card {d // orbit (facePerm B.rotation) d = f} =
      3 + Nat.card {d // M (src B d) ∧ orbit (facePerm B.rotation) d = f} := by
  rw [card_marked_face hM, ← faceDegree_eq_natCard_orbit]
  rcases hM.faces f with ⟨h4, d, hd, hu⟩ | ⟨h6, ha⟩
  · have h1 : Nat.card {d // incident B f d ∧ M (src B d)} = 1 :=
      Nat.card_eq_one_iff_exists.2 ⟨⟨d, hd⟩, fun y => Subtype.ext (hu y.1 y.2)⟩
    omega
  · have h3 : Nat.card {d // incident B f d ∧ M (src B d)} = Nat.card {d // incident B f d} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun d => and_iff_left_of_imp (ha d))
    have h := two_mul_card_incident B f
    omega

/-- There are two marked darts for each marked vertex. -/
private theorem card_marked_darts {n m : ℕ} {B : Bip m} {M : BV B → Prop} (hM : Good n B M) :
    Nat.card {d // M (src B d)} = Nat.card {v // M v} * 2 := by
  refine card_eq_card_mul (fun d => (⟨src B d.1, d.2⟩ : {v // M v})) 2 fun v => ?_
  rw [← hM.degree v.1 v.2]
  exact Nat.card_congr
    { toFun := fun d => ⟨d.1.1, congrArg Subtype.val d.2⟩
      invFun := fun d => ⟨⟨d.1, d.2.symm ▸ v.2⟩, Subtype.ext d.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-! ### The permutations on the unmarked darts -/

/-- The faces have degree three, and Euler's formula gives the numbers of vertices and darts. -/
private theorem erased_counts {n m : ℕ} (hn : 3 ≤ n) {B : Bip m} {M : BV B → Prop}
    (hM : Good n B M) {β τ : Equiv.Perm {d // ¬ M (src B d)}}
    (h : SplitPerm B.rotation.edge B.rotation.vertex β τ (fun d => M (src B d))
      (Equiv.refl _)) :
    (∀ f, Nat.card {x // orbit (β.trans τ) x = f} = 3) ∧
      Nat.card {d // ¬ M (src B d)} = 2 * (3 * (n - 2)) ∧
      Nat.card (OrbitClass τ) + Nat.card (OrbitClass (β.trans τ)) = 3 * (n - 2) + 2 := by
  obtain ⟨F, -, hF⟩ := h.faces
  have h3 : ∀ f, Nat.card {x // orbit (β.trans τ) x = f} = 3 := by
    intro f
    have h₁ : Nat.card {d // orbit (facePerm B.rotation) d = F f} =
        Nat.card {x // orbit (β.trans τ) x = f} +
          Nat.card {d // M (src B d) ∧ orbit (facePerm B.rotation) d = F f} := hF f
    have h₂ := card_face_eq hM (F f)
    omega
  have hE := card_eq_card_mul (orbit (β.trans τ)) 3 h3
  have hFc : Nat.card (OrbitClass (β.trans τ)) =
      Nat.card (OrbitClass (B.rotation.edge.trans B.rotation.vertex)) := Nat.card_congr F
  have hV : 2 * Nat.card (BV B) =
      2 * Nat.card (OrbitClass τ) + Nat.card {d // M (src B d)} := h.vertices
  have hD := card_marked_darts hM
  have hV' := card_add_card_not M
  have hD' := card_add_card_not fun d : Dart m => M (src B d)
  rw [Nat.card_fin] at hD'
  have hO := hM.originals
  have hG : Nat.card (BV B) +
      Nat.card (OrbitClass (B.rotation.edge.trans B.rotation.vertex)) = m + 2 :=
    B.rotation.genus_zero
  refine ⟨h3, ?_, ?_⟩ <;> omega

/-! ### The triangulation -/

/-- The triangulation obtained by numbering the unmarked darts. -/
private theorem exists_split {n m : ℕ} (hn : 3 ≤ n) (B : Bip m) (M : BV B → Prop)
    (hM : Good n B M) : ∃ R : Tri n, IsTriangulated R.rotation ∧ Nonempty (Split R B M) := by
  obtain ⟨β, τ, h, hfix⟩ := erasePerms B M hM.degree hM.separate
  obtain ⟨h3, hcard, hgenus⟩ := erased_counts hn hM h
  have hconn : RotationConnected β τ := h.connected_iff.1 B.rotation.connected
  obtain ⟨P, e, hedge, hvertex⟩ :=
    planarOfPerms β τ hcard h.beta_invol hfix hconn hgenus
  have hedge' : ∀ d, e.symm (P.edge d) = β (e.symm d) := fun d => by
    rw [Equiv.symm_apply_eq, hedge, Equiv.apply_symm_apply]
  have hvertex' : ∀ d, e.symm (P.vertex d) = τ (e.symm d) := fun d => by
    rw [Equiv.symm_apply_eq, hvertex, Equiv.apply_symm_apply]
  have hturn : ∀ d, (e.symm (P.vertex d)).1 = B.rotation.vertex (e.symm d).1 := fun d => by
    rw [hvertex']
    exact h.turn (e.symm d)
  obtain ⟨p, hp⟩ : ∃ p, src B p = B.point := Quotient.exists_rep B.point
  have hpM : ¬ M (src B p) := hp.symm ▸ hM.point
  refine ⟨⟨⟨P, e ⟨B.rootDart, hM.root⟩⟩, orbit P.vertex (e ⟨p, hpM⟩)⟩, ?_, ⟨?_⟩⟩
  · intro f
    induction f using Quotient.inductionOn with
    | _ d =>
      refine (Nat.card_congr (e.symm.subtypeEquiv fun x => ?_)).trans
        (h3 (orbit (β.trans τ) (e.symm d)))
      refine (orbit_eq_iff_of_injective e.symm.injective (fun y => ?_) x d).symm
      change e.symm (P.vertex (P.edge y)) = τ (β (e.symm y))
      rw [hvertex', hedge']
  · exact
      { keep := e.symm
        root := congrArg Subtype.val (e.symm_apply_apply _)
        point := fun d => by
          have hi := orbit_eq_iff_of_injective (f := P.vertex) (g := B.rotation.vertex)
            (j := fun x => (e.symm x).1) (Subtype.val_injective.comp e.symm.injective)
            hturn d (e ⟨p, hpM⟩)
          simp only [Equiv.symm_apply_apply] at hi
          rw [← hp]
          exact hi.symm
        turn := hturn
        direct := fun d hd => by
          change (e.symm (P.edge d)).1 = _
          rw [hedge']
          exact h.direct (e.symm d) hd
        across := fun d hd => by
          change (e.symm (P.edge d)).1 = _
          rw [hedge']
          exact h.across (e.symm d) hd }

/-- The root edge is an edge of the bipartite map, so its ends are at different distances. -/
private theorem rootNotFlat_of_good {n m : ℕ} {R : Tri n} {B : Bip m} {M : BV B → Prop}
    (s : Split R B M) (hM : Good n B M) : R.RootNotFlat := by
  intro hflat
  have h := ((splitMetric s (.inr hM)).test R.rootDart).1 hflat
  rw [s.root] at h
  exact hM.opposite h

/-- Erasing the marked vertices of a marked bipartite map gives a pointed triangulation with `n`
vertices whose root edge is not flat, of which the bipartite map is the subdivision. Reversing the
root edge of the triangulation corresponds to reversing the root edge of the bipartite map. -/
theorem erase {n m : ℕ} (hn : 3 ≤ n) (B : Bip m) (M : BV B → Prop) (hM : Good n B M) :
    ∃ R : Tri n, Valid R ∧ Nonempty (Split R B M) ∧
      Valid (oriented R false) ∧
      ∃ M', Good n B.reverse M' ∧ Nonempty (Split (oriented R false) B.reverse M') := by
  obtain ⟨R, hR, ⟨s⟩⟩ := exists_split hn B M hM
  have hB : B.reverse = ⟨B.rotation, B.rotation.edge B.rootDart, B.point⟩ := rfl
  have hM' : Good n (⟨B.rotation, B.rotation.edge B.rootDart, B.point⟩ : Bip m) M :=
    { point := hM.point
      root := hM.opposite
      opposite := by
        change ¬ M (src B (B.rotation.edge (B.rotation.edge B.rootDart)))
        rw [B.rotation.edge_involutive]
        exact hM.root
      originals := hM.originals
      degree := hM.degree
      down := hM.down
      faces := hM.faces }
  have s' : Split (oriented R false)
      (⟨B.rotation, B.rotation.edge B.rootDart, B.point⟩ : Bip m) M :=
    { keep := s.keep
      root := by
        have h := s.direct R.rootDart (by rw [s.root]; exact hM.opposite)
        rw [s.root] at h
        exact h
      point := s.point
      turn := s.turn
      direct := s.direct
      across := s.across }
  refine ⟨R, ⟨hR, rootNotFlat_of_good s hM⟩, ⟨s⟩, ⟨hR, rootNotFlat_of_good s' hM'⟩, ?_⟩
  rw [hB]
  exact ⟨M, hM', ⟨s'⟩⟩

end

end BrownianMap.TriCoding
