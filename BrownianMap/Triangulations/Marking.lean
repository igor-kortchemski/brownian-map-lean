/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.CodingDefs
public import BrownianMap.Triangulations.CodingFrame
public import BrownianMap.Triangulations.OrbitTransport
import Mathlib.Logic.Equiv.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxReconstruction

/-!
# Marks on a mobile and on its map

A marking of a bipartite map that leaves the distinguished point unmarked is good exactly when its
pullback to the associated mobile, with the distinguished point deleted, is a profile. The proof
matches the face and degree conditions on the map with the combinatorics of the mobile.
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps

namespace BrownianMap.TriCoding

noncomputable section

/-! ## The cyclic targets of the white contour -/

private lemma cyclicTarget_of_strictDrop {L : Mobile} (hN : 0 < period L) {i : ℕ}
    (hi : i < period L) (hdrop : height L (i + 1) = height L i - 1) :
    IsCyclicTarget (white L) (period L) (fun u => L.label u.1) i
      (some (white L (i + 1))) := by
  refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, ?_, ?_, ?_⟩
  · by_cases hlt : i + 1 < period L
    · rw [Nat.mod_eq_of_lt hlt]
    · have heq : i + 1 = period L := by omega
      rw [heq, Nat.mod_self, white_period]
  · unfold height at hdrop
    exact hdrop
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    have hmod : (i + 0) % period L = i := by
      rw [Nat.add_zero, Nat.mod_eq_of_lt hi]
    rw [hmod]

private lemma strictDrop_of_cyclicTarget {L : Mobile} (hN : 0 < period L)
    {i : Fin (period L)} {v : White L}
    (h : IsCyclicTarget (white L) (period L) (fun u => L.label u.1) i (some v)) :
    ∃ p : Fin (period L), white L p.1 = v ∧
      height L ((p.1 + period L - 1) % period L) = height L p.1 + 1 := by
  obtain ⟨m, hm, hc, hlab, hmin⟩ := h
  obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
  let p : Fin (period L) := ⟨(i.1 + m) % period L, Nat.mod_lt _ hN⟩
  have hpv : white L p.1 = v := hc
  let q := m - 1
  have hq : q < m := by omega
  let r : Fin (period L) := ⟨(i.1 + q) % period L, Nat.mod_lt _ hN⟩
  have hmod : (r.1 + 1) % period L = p.1 := by
    unfold r p q
    rw [Nat.mod_add_mod, show i.1 + (m - 1) + 1 = i.1 + m by omega]
  have hrp : (p.1 + period L - 1) % period L = r.1 := by
    have hpN : (i.1 + m) % period L + period L - 1 =
        (i.1 + m) % period L + (period L - 1) := by omega
    unfold p r q
    rw [hpN, Nat.mod_add_mod,
      show i.1 + m + (period L - 1) = i.1 + (m - 1) + period L by omega,
      Nat.add_mod_right]
  have hminq : height L i.1 ≤ height L r.1 := by
    simpa [height, r] using hmin q hq
  have hcyc : height L r.1 - 1 ≤ height L p.1 := by
    have hstep := height_cyclic_step L r
    rwa [hmod] at hstep
  have hlab' : height L p.1 = height L i.1 - 1 := by
    simpa [height, hpv] using hlab
  have hreq : height L r.1 = height L p.1 + 1 := by omega
  exact ⟨p, hpv, by rw [hrp]; exact hreq⟩

private lemma marked_successor_false {N : ℕ} {L : Mobile} {P : White L → Prop}
    (hP : Profile N L P) (hN : 0 < period L) {i : Fin (period L)} {u : White L}
    (ht : IsCyclicTarget (white L) (period L) (fun v => L.label v.1) i (some u))
    (hu : P u) : False := by
  obtain ⟨p, hpv, hdrop⟩ := strictDrop_of_cyclicTarget hN ht
  by_cases hp0 : p.1 = 0
  · apply hP.root
    rw [← hp0, hpv]
    exact hu
  · let k := p.1 - 1
    have hk : k < period L := by have := p.2; omega
    have hk1 : k + 1 = p.1 := by omega
    have hpr : (p.1 + period L - 1) % period L = k := by
      rw [show p.1 + period L - 1 = k + period L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hk]
    have hu' : P (white L (k + 1)) := by
      rw [hk1, hpv]
      exact hu
    have hpeak := hP.peak k hk hu'
    rw [hpr, ← hk1] at hdrop
    omega

/-! ## Darts and their descents -/

private lemma desc_or_desc_edge {m : ℕ} (B : Bip m) (d : Dart m) :
    desc B d ∨ desc B (B.rotation.edge d) := by
  have h := mapDistance_step B d
  have h₁ : rawDistance B d = (radial B (src B d) : ℤ) := rfl
  have h₂ : rawDistance B (B.rotation.edge d) =
      (radial B (src B (B.rotation.edge d)) : ℤ) := rfl
  rw [h₁, h₂] at h
  unfold desc
  rw [B.rotation.edge_involutive]
  rcases h with h | h
  · left; omega
  · right; omega

private lemma not_desc_edge {m : ℕ} (B : Bip m) (d : Dart m) (h : desc B d) :
    ¬ desc B (B.rotation.edge d) := by
  unfold desc at h ⊢
  rw [B.rotation.edge_involutive]
  exact fun h' => Nat.lt_asymm h h'

/-! ## Frame fibres -/

private lemma frame_source_iff {L : Mobile} {b : Bool} {m : ℕ} {B : Bip m}
    (F : Frame L b B) (i : Fin (period L)) (u : White L) :
    src B (F.dart i).1 = F.vertex (some u) ↔ white L i = u := by
  rw [F.start i]
  constructor
  · intro h
    exact Option.some.inj (F.vertex.injective h)
  · intro h
    rw [h]

private def sourceFibre {L : Mobile} {b : Bool} {m : ℕ} {B : Bip m}
    (F : Frame L b B) (u : White L) :
    {i : Fin (period L) // white L i = u} ≃
      {d : {d // desc B d} // src B d.1 = F.vertex (some u)} :=
  Equiv.subtypeEquiv F.dart (fun i => (frame_source_iff F i u).symm)

private lemma eq_some_of_ne_point {L : Mobile} {b : Bool} {m : ℕ} {B : Bip m}
    (F : Frame L b B) {v : BV B} (hv : v ≠ B.point) :
    ∃ u : White L, v = F.vertex (some u) := by
  cases h : F.vertex.symm v with
  | none =>
    exfalso
    have ho : F.vertex none = v := by
      have := F.vertex.apply_symm_apply v
      rwa [h] at this
    exact hv (ho.symm.trans F.point)
  | some u =>
    refine ⟨u, ?_⟩
    have ho : F.vertex (some u) = v := by
      have := F.vertex.apply_symm_apply v
      rwa [h] at this
    exact ho.symm

private lemma card_unmarked_eq {L : Mobile} {b : Bool} {m : ℕ} {B : Bip m}
    (F : Frame L b B) (M : BV B → Prop) (hp : ¬ M B.point) :
    Nat.card {v : BV B // ¬ M v} =
      Nat.card {u : White L // ¬ M (F.vertex (some u))} + 1 := by
  let e₁ : {v : BV B // ¬ M v} ≃ {o : Option (White L) // ¬ M (F.vertex o)} :=
    (Equiv.subtypeEquiv F.vertex (fun _ => Iff.rfl)).symm
  let e₂ : {o : Option (White L) // ¬ M (F.vertex o)} ≃
      Option {u : White L // ¬ M (F.vertex (some u))} :=
    { toFun := fun o => match o with
        | ⟨none, _⟩ => none
        | ⟨some u, h⟩ => some ⟨u, h⟩
      invFun := fun o => match o with
        | none => ⟨none, by rw [F.point]; exact hp⟩
        | some ⟨u, h⟩ => ⟨some u, h⟩
      left_inv := fun o => by rcases o with ⟨_ | u, _⟩ <;> rfl
      right_inv := fun o => by cases o <;> rfl }
  rw [Nat.card_congr (e₁.trans e₂)]
  exact Finite.card_option

/-! ## Faces -/

private lemma existsUnique_and_subtype {α : Type*} {p q : α → Prop} :
    (∃! x : α, p x ∧ q x) ↔ ∃! x : {x // p x}, q x.1 := by
  constructor
  · rintro ⟨x, ⟨hpx, hqx⟩, huniq⟩
    refine ⟨⟨x, hpx⟩, hqx, ?_⟩
    rintro ⟨y, hyp⟩ hyq
    exact Subtype.ext (huniq y ⟨hyp, hyq⟩)
  · rintro ⟨⟨x, hpx⟩, hqx, huniq⟩
    refine ⟨x, ⟨hpx, hqx⟩, ?_⟩
    rintro y ⟨hpy, hyq⟩
    exact congrArg Subtype.val (huniq ⟨y, hpy⟩ hyq)

private lemma face_existsUnique_iff {L : Mobile} {b : Bool} {m : ℕ} {B : Bip m}
    (F : Frame L b B) (M : BV B → Prop) (a : InternalVertex L.tree) :
    (∃! d : Dart m, incident B (F.face a) d ∧ M (src B d)) ↔
    (∃! i : Fin (period L), owner L i = a.1.1 ∧
      M (F.vertex (some (white L i)))) := by
  have h₁ : (∃! d : Dart m, incident B (F.face a) d ∧ M (src B d)) ↔
      (∃! d : Dart m, desc B d ∧ (rightFace B d = F.face a ∧ M (src B d))) := by
    exact (Equiv.refl _).existsUnique_congr (fun d => by unfold incident; exact and_assoc)
  have h₂ : (∃! d : Dart m, desc B d ∧ (rightFace B d = F.face a ∧ M (src B d))) ↔
      (∃! d : {d // desc B d}, rightFace B d.1 = F.face a ∧ M (src B d.1)) :=
    existsUnique_and_subtype
  have h₃ : (∃! d : {d // desc B d}, rightFace B d.1 = F.face a ∧ M (src B d.1)) ↔
      (∃! i : Fin (period L), owner L i = a.1.1 ∧
        M (F.vertex (some (white L i)))) := by
    refine (F.dart.existsUnique_congr (fun i => ?_)).symm
    constructor
    · rintro ⟨ho, hm⟩
      exact ⟨(F.incidence i a).mpr ho, by rw [F.start i]; exact hm⟩
    · rintro ⟨hr, hm⟩
      exact ⟨(F.incidence i a).mp hr, by rw [F.start i] at hm; exact hm⟩
  exact h₁.trans (h₂.trans h₃)

private lemma faceSpec_iff {L : Mobile} {b : Bool} {m : ℕ} {B : Bip m}
    (F : Frame L b B) (M : BV B → Prop) (a : InternalVertex L.tree) :
    (faceDegree (F.face a) = 4 ∧ ∃! d, incident B (F.face a) d ∧ M (src B d)) ∨
      (faceDegree (F.face a) = 6 ∧ ∀ d, incident B (F.face a) d → M (src B d)) ↔
    (outdegree a.1 = 2 ∧ ∃! i : Fin (period L), owner L i = a.1.1 ∧
      M (F.vertex (some (white L i)))) ∨
      (outdegree a.1 = 3 ∧ ∀ i : Fin (period L), owner L i = a.1.1 →
        M (F.vertex (some (white L i)))) := by
  have hdeg := F.degrees a
  have hfour : (faceDegree (F.face a) = 4) ↔ (outdegree a.1 = 2) := by omega
  have hsix : (faceDegree (F.face a) = 6) ↔ (outdegree a.1 = 3) := by omega
  have huniq := face_existsUnique_iff F M a
  have hforall : (∀ d, incident B (F.face a) d → M (src B d)) ↔
      (∀ i : Fin (period L), owner L i = a.1.1 →
        M (F.vertex (some (white L i)))) := by
    constructor
    · intro h i hi
      have hinc : incident B (F.face a) (F.dart i).1 :=
        ⟨(F.dart i).2, (F.incidence i a).mpr hi⟩
      have hm := h (F.dart i).1 hinc
      rwa [F.start i] at hm
    · intro h d hd
      obtain ⟨hdesc, hrf⟩ := hd
      let i : Fin (period L) := F.dart.symm ⟨d, hdesc⟩
      have hi : (F.dart i).1 = d :=
        congrArg Subtype.val (F.dart.apply_symm_apply ⟨d, hdesc⟩)
      have hface : rightFace B (F.dart i).1 = F.face a := by
        rw [hi]
        exact hrf
      have ho : owner L i = a.1.1 := (F.incidence i a).mp hface
      have hm := h i ho
      rw [← F.start i, hi] at hm
      exact hm
  rw [hfour, hsix, huniq, hforall]

/-! ## Marking equivalences -/

private lemma profile_peak_of_good {N : ℕ} {L : Mobile} {b : Bool} {m : ℕ} {B : Bip m}
    (F : Frame L b B) (M : BV B → Prop) (hG : Good N B M) :
    ∀ i < period L, M (F.vertex (some (white L (i + 1)))) →
      height L i ≤ height L (i + 1) := by
  intro i hi hP
  by_contra hlt
  have hstep := height_step L hi
  have hdrop : height L (i + 1) = height L i - 1 := by omega
  let iFin : Fin (period L) := ⟨i, hi⟩
  have hcyc : IsCyclicTarget (white L) (period L) (fun u => L.label u.1) i
      (some (white L (i + 1))) := cyclicTarget_of_strictDrop F.pos hi hdrop
  have hfin := F.finish iFin
  have huniq := hfin.unique hcyc
  have hsrc : src B (B.rotation.edge (F.dart iFin).1) =
      F.vertex (some (white L (i + 1))) := by
    have h := congrArg F.vertex huniq
    simpa using h
  have hdown := hG.down (B.rotation.edge (F.dart iFin).1) (by rw [hsrc]; exact hP)
  exact not_desc_edge B (F.dart iFin).1 (F.dart iFin).2 hdown

private lemma profile_twice_of_good {N : ℕ} {L : Mobile} {b : Bool} {m : ℕ} {B : Bip m}
    (F : Frame L b B) (M : BV B → Prop) (hG : Good N B M) (u : White L)
    (hu : M (F.vertex (some u))) :
    Nat.card {i : Fin (period L) // white L i = u} = 2 := by
  let v := F.vertex (some u)
  have hdeg := hG.degree v hu
  have hdown : ∀ {d : Dart m}, src B d = v → desc B d := by
    intro d hd
    exact hG.down d (by rw [hd]; exact hu)
  let e : {i : Fin (period L) // white L i = u} ≃ {d : Dart m // src B d = v} :=
    (sourceFibre F u).trans
      (Equiv.subtypeSubtypeEquivSubtype (p := desc B) (q := fun d => src B d = v) hdown)
  rw [Nat.card_congr e, hdeg]

private lemma good_down_of_profile {N : ℕ} {L : Mobile} {b : Bool} {m : ℕ} {B : Bip m}
    (F : Frame L b B) (M : BV B → Prop) (hp : ¬ M B.point)
    (hP : Profile N L (fun u => M (F.vertex (some u)))) :
    ∀ d, M (src B d) → desc B d := by
  intro d hd
  by_contra hnd
  have hdesc' : desc B (B.rotation.edge d) := (desc_or_desc_edge B d).resolve_left hnd
  let i : Fin (period L) := F.dart.symm ⟨B.rotation.edge d, hdesc'⟩
  have hi : (F.dart i).1 = B.rotation.edge d :=
    congrArg Subtype.val (F.dart.apply_symm_apply ⟨B.rotation.edge d, hdesc'⟩)
  have hfin := F.finish i
  have hsrc : src B (B.rotation.edge (F.dart i).1) = src B d := by
    rw [hi, B.rotation.edge_involutive]
  rw [hsrc] at hfin
  have hne : src B d ≠ B.point := fun hpt => hp (by rw [← hpt]; exact hd)
  obtain ⟨u, hu⟩ := eq_some_of_ne_point F hne
  have hfin' : IsCyclicTarget (white L) (period L) (fun v => L.label v.1) i (some u) := by
    rw [hu, F.vertex.symm_apply_apply] at hfin
    exact hfin
  have huM : M (F.vertex (some u)) := by
    rw [← hu]
    exact hd
  exact marked_successor_false hP F.pos hfin' huM

private lemma good_degree_of_profile {N : ℕ} {L : Mobile} {b : Bool} {m : ℕ} {B : Bip m}
    (F : Frame L b B) (M : BV B → Prop) (hp : ¬ M B.point)
    (hP : Profile N L (fun u => M (F.vertex (some u))))
    (hdown : ∀ d, M (src B d) → desc B d) (v : BV B) (hv : M v) :
    Nat.card {d // src B d = v} = 2 := by
  have hvne : v ≠ B.point := fun h => hp (by rwa [h] at hv)
  obtain ⟨u, hu⟩ := eq_some_of_ne_point F hvne
  have huP : M (F.vertex (some u)) := by
    rw [← hu]
    exact hv
  rw [hu]
  have htwice := hP.twice u huP
  let e : {i : Fin (period L) // white L i = u} ≃
      {d : Dart m // src B d = F.vertex (some u)} :=
    (sourceFibre F u).trans
      (Equiv.subtypeSubtypeEquivSubtype (p := desc B)
        (q := fun d => src B d = F.vertex (some u))
        (fun {d} hsd => hdown d (by rw [hsd]; exact huP)))
  rw [← Nat.card_congr e, htwice]

private lemma other_endpoint_unmarked {N : ℕ} {L : Mobile} {b : Bool} {m : ℕ} {B : Bip m}
    (F : Frame L b B) (M : BV B → Prop) (hp : ¬ M B.point)
    (hP : Profile N L (fun u => M (F.vertex (some u)))) :
    ¬ M (src B (B.rotation.edge (F.dart ⟨0, F.pos⟩).1)) := by
  let i₀ : Fin (period L) := ⟨0, F.pos⟩
  have hfin := F.finish i₀
  cases hw : F.vertex.symm (src B (B.rotation.edge (F.dart i₀).1)) with
  | none =>
    intro hm
    have hpt : src B (B.rotation.edge (F.dart i₀).1) = B.point := by
      have h := F.vertex.apply_symm_apply (src B (B.rotation.edge (F.dart i₀).1))
      rw [hw, F.point] at h
      exact h.symm
    exact hp (by rwa [hpt] at hm)
  | some u =>
    intro hm
    rw [hw] at hfin
    have hu : M (F.vertex (some u)) := by
      have h := F.vertex.apply_symm_apply (src B (B.rotation.edge (F.dart i₀).1))
      rw [hw] at h
      rw [h]
      exact hm
    exact marked_successor_false hP F.pos hfin hu

/-- A marking of a bipartite map that leaves the distinguished point unmarked is good if and only if
its pullback to the associated mobile, with the unmarked count reduced by one for the distinguished
point, is a profile. -/
theorem marking {n m : ℕ} (hn : 3 ≤ n) {L : Mobile} {b : Bool} {B : Bip m}
    (F : Frame L b B) (M : BV B → Prop) (hp : ¬ M B.point) :
    Good n B M ↔ Profile (n - 1) L (fun u => M (F.vertex (some u))) := by
  classical
  constructor
  · intro hG
    have hroot : ¬ M (F.vertex (some (white L 0))) := by
      have hstart := F.start ⟨0, F.pos⟩
      rw [← hstart]
      cases b with
      | true =>
        have hr : (F.dart ⟨0, F.pos⟩).1 = B.rootDart := by simpa using F.root
        rw [hr]
        exact hG.root
      | false =>
        have hr : (F.dart ⟨0, F.pos⟩).1 = B.rotation.edge B.rootDart := by
          simpa using F.root
        rw [hr]
        exact hG.opposite
    have horig : Nat.card {u : White L // ¬ M (F.vertex (some u))} = n - 1 := by
      have hcard := card_unmarked_eq F M hp
      have hg := hG.originals
      omega
    have htwice : ∀ u : White L, M (F.vertex (some u)) →
        Nat.card {i : Fin (period L) // white L i = u} = 2 :=
      profile_twice_of_good F M hG
    have hpeak : ∀ i < period L, M (F.vertex (some (white L (i + 1)))) →
        height L i ≤ height L (i + 1) :=
      profile_peak_of_good F M hG
    have hfaces : ∀ a : InternalVertex L.tree,
        (outdegree a.1 = 2 ∧ ∃! i : Fin (period L), owner L i = a.1.1 ∧
          M (F.vertex (some (white L i)))) ∨
          (outdegree a.1 = 3 ∧ ∀ i : Fin (period L), owner L i = a.1.1 →
            M (F.vertex (some (white L i)))) :=
      fun a => (faceSpec_iff F M a).mp (hG.faces (F.face a))
    exact ⟨hroot, horig, htwice, hpeak, hfaces⟩
  · intro hP
    have hroot : ¬ M (F.vertex (some (white L 0))) := hP.root
    let i₀ : Fin (period L) := ⟨0, F.pos⟩
    have hstart0 : ¬ M (src B (F.dart i₀).1) := by
      rw [F.start i₀]
      exact hroot
    have hother : ¬ M (src B (B.rotation.edge (F.dart i₀).1)) :=
      other_endpoint_unmarked F M hp hP
    have hrootOpp : ¬ M (src B B.rootDart) ∧
        ¬ M (src B (B.rotation.edge B.rootDart)) := by
      cases b with
      | true =>
        have hr : (F.dart i₀).1 = B.rootDart := by simpa using F.root
        exact ⟨by rwa [← hr], by rwa [← hr]⟩
      | false =>
        have hr : (F.dart i₀).1 = B.rotation.edge B.rootDart := by simpa using F.root
        have hb : src B B.rootDart = src B (B.rotation.edge (F.dart i₀).1) := by
          rw [hr, B.rotation.edge_involutive]
        exact ⟨by rw [hb]; exact hother, by rwa [← hr]⟩
    have horig : Nat.card {v : BV B // ¬ M v} = n := by
      have hcard := card_unmarked_eq F M hp
      have hPcard := hP.originals
      omega
    have hdown : ∀ d, M (src B d) → desc B d := good_down_of_profile F M hp hP
    have hdeg : ∀ v, M v → Nat.card {d // src B d = v} = 2 :=
      good_degree_of_profile F M hp hP hdown
    have hfaces : ∀ f : BF B,
        (faceDegree f = 4 ∧ ∃! d, incident B f d ∧ M (src B d)) ∨
          (faceDegree f = 6 ∧ ∀ d, incident B f d → M (src B d)) := by
      intro f
      let a := F.face.symm f
      have ha : F.face a = f := F.face.apply_symm_apply f
      have h := (faceSpec_iff F M a).mpr (hP.faces a)
      rwa [ha] at h
    exact ⟨hp, hrootOpp.1, hrootOpp.2, horig, hdeg, hdown, hfaces⟩

end

end BrownianMap.TriCoding
