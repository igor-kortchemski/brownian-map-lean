/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.CodingDefs
public import BrownianMap.Triangulations.OrbitTransport
import Mathlib.Combinatorics.SimpleGraph.Metric
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxContour

/-!
# Isomorphisms after adding midpoints

Two pointed triangulations are isomorphic if and only if the bipartite maps obtained by adding a
midpoint to each flat edge are isomorphic.
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps

namespace BrownianMap.TriCoding

noncomputable section

/-! ## Renamings and orbits -/

/-- A pointed renaming of a planar map preserves flat darts. -/
private lemma flat_iff {k : ℕ} {R S : RawPointedPlanarMap k} (e : Dart k ≃ Dart k)
    (hα : ∀ d, e (R.rotation.edge d) = S.rotation.edge (e d))
    (hσ : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d))
    (hp : ∀ d, orbit R.rotation.vertex d = R.point ↔ orbit S.rotation.vertex (e d) = S.point)
    (d : Dart k) : flat R d ↔ flat S (e d) := by
  have hV : orbitEquivOfConj e hσ R.point = S.point := by
    obtain ⟨a, ha⟩ := Quotient.exists_rep R.point
    rw [← ha]
    exact (hp a).1 ha
  have hd : ∀ d, (planarGraph S.rotation).dist (orbit S.rotation.vertex (e d)) S.point =
      (planarGraph R.rotation).dist (orbit R.rotation.vertex d) R.point := fun d => by
    rw [← hV]
    exact dist_planarGraph_of_conj e hα hσ (orbit R.rotation.vertex d) R.point
  unfold flat
  rw [← hα, hd, hd]

/-- A pointed renaming of a bipartite map preserves the distances to the marked point. -/
private lemma radial_congr {m : ℕ} {B C : Bip m} (E : Dart m ≃ Dart m)
    (hα : ∀ d, E (B.rotation.edge d) = C.rotation.edge (E d))
    (hσ : ∀ d, E (B.rotation.vertex d) = C.rotation.vertex (E d))
    (hp : orbitEquivOfConj E hσ B.point = C.point) (x : BV B) :
    radial C (orbitEquivOfConj E hσ x) = radial B x := by
  let F : mapSimpleGraph B.rotation ≃g mapSimpleGraph C.rotation :=
    ⟨orbitEquivOfConj E hσ, fun {v w} => exists_dart_iff_of_conj E hα hσ v w⟩
  unfold radial
  rw [← hp]
  exact dist_graphIso_apply (mapSimpleGraph_connected _) (mapSimpleGraph_connected _) F _ _

private lemma desc_iff {m : ℕ} {B C : Bip m} (E : Dart m ≃ Dart m)
    (hα : ∀ d, E (B.rotation.edge d) = C.rotation.edge (E d))
    (hσ : ∀ d, E (B.rotation.vertex d) = C.rotation.vertex (E d))
    (hp : orbitEquivOfConj E hσ B.point = C.point) (d : Dart m) :
    desc B d ↔ desc C (E d) := by
  have h : ∀ d, radial C (src C (E d)) = radial B (src B d) := fun d =>
    radial_congr E hα hσ hp (src B d)
  unfold desc
  rw [← hα, h, h]

/-- The pull back of a good set of vertices along a renaming is good. -/
private lemma good_pullback {n m : ℕ} {B C : Bip m} {U : BV C → Prop} (E : Dart m ≃ Dart m)
    (hα : ∀ d, E (B.rotation.edge d) = C.rotation.edge (E d))
    (hσ : ∀ d, E (B.rotation.vertex d) = C.rotation.vertex (E d))
    (hr : E B.rootDart = C.rootDart) (hp : orbitEquivOfConj E hσ B.point = C.point)
    (hU : Good n C U) : Good n B (fun v => U (orbitEquivOfConj E hσ v)) where
  point := by
    rw [hp]
    exact hU.point
  root := by
    change ¬ U (src C (E B.rootDart))
    rw [hr]
    exact hU.root
  opposite := by
    change ¬ U (src C (E (B.rotation.edge B.rootDart)))
    rw [hα, hr]
    exact hU.opposite
  originals :=
    (Nat.card_congr ((orbitEquivOfConj E hσ).subtypeEquiv fun _ => Iff.rfl)).trans hU.originals
  degree v hv := (natCard_fibre_of_conj E hσ v).trans (hU.degree _ hv)
  down d hd := (desc_iff E hα hσ hp d).2 (hU.down (E d) hd)
  faces f := by
    have hF : ∀ d, E (facePerm B.rotation d) = facePerm C.rotation (E d) := fun d => by
      change E (B.rotation.vertex (B.rotation.edge d)) =
        C.rotation.vertex (C.rotation.edge (E d))
      rw [hσ, hα]
    have hdeg : faceDegree f = faceDegree (orbitEquivOfConj E hF f) := by
      rw [faceDegree_eq_natCard_orbit, faceDegree_eq_natCard_orbit]
      exact natCard_fibre_of_conj E hF f
    have hinc : ∀ d, incident B f d ↔ incident C (orbitEquivOfConj E hF f) (E d) := fun d => by
      unfold incident rightFace
      rw [← desc_iff E hα hσ hp d, ← hα, ← orbitEquivOfConj_orbit E hF,
        (orbitEquivOfConj E hF).injective.eq_iff]
    rw [hdeg]
    refine (hU.faces (orbitEquivOfConj E hF f)).imp (fun h => ⟨h.1, ?_⟩)
      fun h => ⟨h.1, fun d hd => ?_⟩
    · exact (E.existsUnique_congr fun {d} => and_congr (hinc d) Iff.rfl).2 h.2
    · exact h.2 (E d) ((hinc d).1 hd)

/-! ## Extension to the new darts -/

section Extend

variable {k m l : ℕ} {R S : RawPointedPlanarMap k} {B : Bip m} {C : Bip l}
  {M : BV B → Prop} {U : BV C → Prop}

/-- Every dart is kept, or is the opposite of a kept dart on a split edge. -/
private lemma dart_cases (s : Split R B M)
    (hB : ∀ d, M (src B d) → ¬ M (src B (B.rotation.edge d))) (d : Dart m) :
    (∃ r, d = (s.keep r).1) ∨
      ∃ r, M (src B (B.rotation.edge (s.keep r).1)) ∧ d = B.rotation.edge (s.keep r).1 := by
  by_cases h : M (src B d)
  · refine .inr ⟨s.keep.symm ⟨B.rotation.edge d, hB d h⟩, ?_⟩
    rw [Equiv.apply_symm_apply, B.rotation.edge_involutive]
    exact ⟨h, rfl⟩
  · exact .inl ⟨s.keep.symm ⟨d, h⟩, by rw [Equiv.apply_symm_apply]⟩

open Classical in
/-- Extend a renaming of the old darts: a new dart follows its opposite, which is an old one. -/
private def extend (s : Split R B M) (t : Split S C U)
    (hB : ∀ d, M (src B d) → ¬ M (src B (B.rotation.edge d))) (e : Dart k ≃ Dart k)
    (d : Dart m) : Dart l :=
  if h : M (src B d) then
    C.rotation.edge (t.keep (e (s.keep.symm ⟨B.rotation.edge d, hB d h⟩))).1
  else (t.keep (e (s.keep.symm ⟨d, h⟩))).1

private lemma extend_keep (s : Split R B M) (t : Split S C U)
    (hB : ∀ d, M (src B d) → ¬ M (src B (B.rotation.edge d))) (e : Dart k ≃ Dart k)
    (r : Dart k) : extend s t hB e (s.keep r).1 = (t.keep (e r)).1 := by
  simp [extend, (s.keep r).2]

private lemma extend_opposite (s : Split R B M) (t : Split S C U)
    (hB : ∀ d, M (src B d) → ¬ M (src B (B.rotation.edge d))) (e : Dart k ≃ Dart k)
    (r : Dart k) (h : M (src B (B.rotation.edge (s.keep r).1))) :
    extend s t hB e (B.rotation.edge (s.keep r).1) = C.rotation.edge (t.keep (e r)).1 := by
  have hr : s.keep.symm ⟨B.rotation.edge (B.rotation.edge (s.keep r).1), hB _ h⟩ = r := by
    rw [Equiv.symm_apply_eq]
    exact Subtype.ext (B.rotation.edge_involutive _)
  simp only [extend, h, ↓reduceDIte, hr]

/-- The extension is a bijection when the renaming preserves the split edges. -/
private def extendEquiv (s : Split R B M) (t : Split S C U)
    (hB : ∀ d, M (src B d) → ¬ M (src B (B.rotation.edge d)))
    (hC : ∀ d, U (src C d) → ¬ U (src C (C.rotation.edge d))) (e : Dart k ≃ Dart k)
    (he : ∀ r, M (src B (B.rotation.edge (s.keep r).1)) ↔
      U (src C (C.rotation.edge (t.keep (e r)).1))) : Dart m ≃ Dart l where
  toFun := extend s t hB e
  invFun := extend t s hC e.symm
  left_inv d := by
    obtain ⟨r, rfl⟩ | ⟨r, h, rfl⟩ := dart_cases s hB d
    · rw [extend_keep, extend_keep, e.symm_apply_apply]
    · rw [extend_opposite s t hB e r h, extend_opposite t s hC e.symm _ ((he r).1 h),
        e.symm_apply_apply]
  right_inv d := by
    obtain ⟨r, rfl⟩ | ⟨r, h, rfl⟩ := dart_cases t hC d
    · rw [extend_keep, extend_keep, e.apply_symm_apply]
    · have h' : M (src B (B.rotation.edge (s.keep (e.symm r)).1)) :=
        (he _).2 (by rwa [e.apply_symm_apply])
      rw [extend_opposite t s hC e.symm r h, extend_opposite s t hB e _ h', e.apply_symm_apply]

end Extend

/-- An isomorphism of the triangulations extends to the bipartite maps. -/
private lemma key_eq_of_iso {n m l : ℕ} {R S : Tri n} {B : Bip m} {C : Bip l}
    {M : BV B → Prop} {U : BV C → Prop} (hM : Good n B M) (hU : Good n C U)
    (s : Split R B M) (t : Split S C U) (hs : FlatTest s) (ht : FlatTest t) (h : R.Iso S) :
    key B = key C := by
  obtain ⟨e, hα, hσ, hr, hp⟩ := h
  have hB := hM.separate
  have hC := hU.separate
  have he : ∀ r, M (src B (B.rotation.edge (s.keep r).1)) ↔
      U (src C (C.rotation.edge (t.keep (e r)).1)) := fun r =>
    (hs r).symm.trans ((flat_iff e hα hσ hp r).trans (ht (e r)))
  let E := extendEquiv s t hB hC e he
  have hk : ∀ r, E (s.keep r).1 = (t.keep (e r)).1 := extend_keep s t hB e
  have ho : ∀ r, M (src B (B.rotation.edge (s.keep r).1)) →
      E (B.rotation.edge (s.keep r).1) = C.rotation.edge (t.keep (e r)).1 :=
    extend_opposite s t hB e
  clear_value E
  have hml : m = l := by
    have h := Fin.equiv_iff_eq.1 ⟨E⟩
    omega
  subst hml
  refine congrArg (Sigma.mk m) (OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.2
    (OrientedRootedPointedBipartiteMap.rawOrientedMapIso_iff.2 ⟨E, ?_, ?_, ?_, ?_⟩))
  · intro d
    obtain ⟨r, rfl⟩ | ⟨r, h, rfl⟩ := dart_cases s hB d
    · by_cases h : M (src B (B.rotation.edge (s.keep r).1))
      · rw [ho r h, hk]
      · rw [← s.direct r h, hk, hk, hα, t.direct _ fun h' => h ((he r).2 h')]
    · rw [ho r h, B.rotation.edge_involutive, C.rotation.edge_involutive, hk]
  · intro d
    obtain ⟨r, rfl⟩ | ⟨r, h, rfl⟩ := dart_cases s hB d
    · rw [← s.turn, hk, hk, hσ, t.turn]
    · have hv : B.rotation.vertex (B.rotation.edge (s.keep r).1) =
          B.rotation.edge (s.keep (R.rotation.edge r)).1 := by
        rw [s.across r h, B.rotation.edge_involutive]
      have h' : M (src B (B.rotation.edge (s.keep (R.rotation.edge r)).1)) := by
        rw [← hs] at h ⊢
        unfold flat at h ⊢
        rw [R.rotation.edge_involutive]
        exact h.symm
      rw [hv, ho _ h', ho r h, hα, t.across _ ((he r).1 h), C.rotation.edge_involutive]
  · rw [← s.root, hk, hr, t.root]
  · intro d hd
    obtain ⟨r, rfl⟩ | ⟨r, h, rfl⟩ := dart_cases s hB d
    · rw [hk]
      exact (t.point _).1 ((hp r).1 ((s.point r).2 hd))
    · exact absurd (hd ▸ h : M B.point) hM.point

/-- An isomorphism of the bipartite maps that preserves the midpoints restricts to the
triangulations. -/
private lemma iso_of_key_eq {n m l : ℕ} {R S : Tri n} {B : Bip m} {C : Bip l}
    {M : BV B → Prop} {U : BV C → Prop} (hU : Good n C U) (s : Split R B M) (t : Split S C U)
    (hu : ∀ M', Good n B M' → M = M') (h : key B = key C) : R.Iso S := by
  obtain ⟨hml, h⟩ := Sigma.mk.inj_iff.1 h
  subst hml
  obtain ⟨E, hα, hσ, hr, hp⟩ := OrientedRootedPointedBipartiteMap.rawOrientedMapIso_iff.1
    (OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.1 (eq_of_heq h))
  have hV : orbitEquivOfConj E hσ B.point = C.point := by
    obtain ⟨a, ha⟩ := Quotient.exists_rep B.point
    rw [← ha]
    exact hp ha
  have hm : ∀ d, M (src B d) ↔ U (src C (E d)) := fun d =>
    iff_of_eq (congrFun (hu _ (good_pullback E hα hσ hr hV hU)) (src B d))
  let e : Dart (3 * (n - 2)) ≃ Dart (3 * (n - 2)) :=
    s.keep.trans ((E.subtypeEquiv fun d => not_congr (hm d)).trans t.keep.symm)
  have hk : ∀ r, (t.keep (e r)).1 = E (s.keep r).1 := fun r => by simp [e]
  refine ⟨e, fun d => t.keep.injective (Subtype.ext ?_),
    fun d => t.keep.injective (Subtype.ext ?_), t.keep.injective (Subtype.ext ?_), fun d => ?_⟩
  · have hd : M (src B (B.rotation.edge (s.keep d).1)) ↔
        U (src C (C.rotation.edge (t.keep (e d)).1)) := by
      rw [hk, ← hα]
      exact hm _
    by_cases h : M (src B (B.rotation.edge (s.keep d).1))
    · rw [t.across _ (hd.1 h), hk, hk, s.across d h, hα, hσ, hα]
    · rw [t.direct _ fun h' => h (hd.2 h'), hk, hk, s.direct d h, hα]
  · rw [t.turn, hk, hk, s.turn, hσ]
  · rw [hk, s.root, hr, t.root]
  · rw [s.point, t.point, hk, ← hV]
    exact (orbitEquivOfConj E hσ).injective.eq_iff.symm

/-- Let `B` and `C` be the bipartite maps obtained from two pointed triangulations `R` and `S` by
adding a midpoint to each flat edge. If the set of midpoints of `B` is the only good one, then `R`
and `S` are isomorphic if and only if `B` and `C` have the same isomorphism class. -/
theorem splitIso {n m l : ℕ} {R S : Tri n} {B : Bip m} {C : Bip l}
    {M : BV B → Prop} {U : BV C → Prop}
    (hM : Good n B M) (hU : Good n C U) (s : Split R B M) (t : Split S C U)
    (hs : FlatTest s) (ht : FlatTest t) (hu : ∀ M', Good n B M' → M = M') :
    R.Iso S ↔ key B = key C :=
  ⟨key_eq_of_iso hM hU s t hs ht, iso_of_key_eq hU s t hu⟩

end

end BrownianMap.TriCoding
