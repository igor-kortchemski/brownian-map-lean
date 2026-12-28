/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.CodingDefs
public import BrownianMap.Triangulations.OrbitTransport
import Mathlib.Combinatorics.SimpleGraph.Metric
import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxReconstruction

/-!
# Distances after adding midpoints

The subdivided bipartite map and the triangulation obtained by erasing its midpoint vertices give
the same distances from the original vertices to the distinguished vertex. Between two original
vertices, the distance in the triangulation is at most the distance in the bipartite map.
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps

namespace BrownianMap.TriCoding

noncomputable section

private lemma notM_src_vertex_iff {m : ℕ} (B : Bip m) (M : BV B → Prop) (d : Dart m) :
    ¬ M (src B (B.rotation.vertex d)) ↔ ¬ M (src B d) := by
  rw [src_vertex B d]

private lemma keep_perm_subtype {k m : ℕ} {R : RawPointedPlanarMap k} {B : Bip m}
    {M : BV B → Prop} (s : Split R B M) :
    s.keep.permCongr R.rotation.vertex =
      B.rotation.vertex.subtypePerm (fun d => notM_src_vertex_iff B M d) := by
  apply Equiv.ext
  intro x
  obtain ⟨d, rfl⟩ := s.keep.surjective x
  apply Subtype.ext
  simpa [Equiv.permCongr_apply] using s.turn d

private def vertexMap {k m : ℕ} {R : RawPointedPlanarMap k} {B : Bip m}
    {M : BV B → Prop} (s : Split R B M) : RV R → {v // ¬ M v} :=
  Quotient.lift
    (fun d : Dart k => (⟨src B (s.keep d).1, (s.keep d).2⟩ : {v // ¬ M v}))
    (by
      intro d e h
      apply Subtype.ext
      let g : Equiv.Perm {d : Dart m // ¬ M (src B d)} :=
        s.keep.permCongr R.rotation.vertex
      have hsc : g.SameCycle (s.keep d) (s.keep e) :=
        sameCycle_of_conj s.keep (g := g) (fun x => by
          simp [g, Equiv.permCongr_apply]) h
      dsimp [g] at hsc
      rw [keep_perm_subtype s] at hsc
      exact Quotient.sound ((Equiv.Perm.sameCycle_subtypePerm).1 hsc))

private lemma vertexMap_orbit {k m : ℕ} {R : RawPointedPlanarMap k} {B : Bip m}
    {M : BV B → Prop} (s : Split R B M) (d : Dart k) :
    vertexMap s (orbit R.rotation.vertex d) =
      (⟨src B (s.keep d).1, (s.keep d).2⟩ : {v // ¬ M v}) := rfl

private lemma keep_sameCycle_backward {k m : ℕ} {R : RawPointedPlanarMap k} {B : Bip m}
    {M : BV B → Prop} (s : Split R B M) {x y : {d : Dart m // ¬ M (src B d)}}
    (h : B.rotation.vertex.SameCycle x.1 y.1) :
    R.rotation.vertex.SameCycle (s.keep.symm x) (s.keep.symm y) := by
  let g : Equiv.Perm {d : Dart m // ¬ M (src B d)} :=
    B.rotation.vertex.subtypePerm (fun d => notM_src_vertex_iff B M d)
  have hgsc : g.SameCycle x y := (Equiv.Perm.sameCycle_subtypePerm).2 h
  have hcomm : ∀ z : {d : Dart m // ¬ M (src B d)},
      s.keep.symm (g z) = R.rotation.vertex (s.keep.symm z) := by
    intro z
    apply s.keep.injective
    apply Subtype.ext
    change (s.keep (s.keep.symm (g z))).1 =
      (s.keep (R.rotation.vertex (s.keep.symm z))).1
    rw [Equiv.apply_symm_apply]
    change (B.rotation.vertex z.1) =
      (s.keep (R.rotation.vertex (s.keep.symm z))).1
    exact (by simpa using (s.turn (s.keep.symm z)).symm)
  exact sameCycle_of_conj s.keep.symm (g := R.rotation.vertex) hcomm hgsc

private noncomputable def vertexInv {k m : ℕ} {R : RawPointedPlanarMap k} {B : Bip m}
    {M : BV B → Prop} (s : Split R B M) (v : {v // ¬ M v}) : RV R :=
  let d : Dart m := Quotient.out v.1
  have hd : src B d = v.1 := by
    unfold src d
    exact Quotient.out_eq v.1
  orbit R.rotation.vertex (s.keep.symm ⟨d, by simpa [hd] using v.2⟩)

private def vertexEquiv {k m : ℕ} {R : RawPointedPlanarMap k} {B : Bip m}
    {M : BV B → Prop} (s : Split R B M) : RV R ≃ {v // ¬ M v} where
  toFun := vertexMap s
  invFun := vertexInv s
  left_inv := by
    intro x
    induction x using Quotient.inductionOn with
    | _ d =>
      let v : {v // ¬ M v} := vertexMap s (orbit R.rotation.vertex d)
      let d₀ : Dart m := Quotient.out v.1
      have hout : orbit B.rotation.vertex d₀ = src B (s.keep d).1 := by
        change orbit B.rotation.vertex (Quotient.out v.1) = v.1
        exact Quotient.out_eq v.1
      have hnot : ¬ M (src B d₀) := by
        change ¬ M (orbit B.rotation.vertex d₀)
        rw [hout]
        exact (s.keep d).2
      have hsc : R.rotation.vertex.SameCycle d (s.keep.symm ⟨d₀, hnot⟩) := by
        have hb := keep_sameCycle_backward s (x := s.keep d) (y := ⟨d₀, hnot⟩)
          (Quotient.exact hout).symm
        simpa using hb
      change orbit R.rotation.vertex (s.keep.symm ⟨d₀, hnot⟩) =
        orbit R.rotation.vertex d
      exact (Quotient.sound hsc).symm
  right_inv := by
    intro v
    let d : Dart m := Quotient.out v.1
    have hd : src B d = v.1 := by
      change orbit B.rotation.vertex (Quotient.out v.1) = v.1
      exact Quotient.out_eq v.1
    have hnot : ¬ M (src B d) := by
      rw [hd]
      exact v.2
    change vertexMap s (orbit R.rotation.vertex (s.keep.symm ⟨d, hnot⟩)) = v
    rw [vertexMap_orbit]
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    exact hd

private lemma vertexEquiv_apply {k m : ℕ} {R : RawPointedPlanarMap k} {B : Bip m}
    {M : BV B → Prop} (s : Split R B M) (d : Dart k) :
    (vertexEquiv s (orbit R.rotation.vertex d)).1 = src B (s.keep d).1 := rfl


private lemma vertexEquiv_point {k m : ℕ} {R : RawPointedPlanarMap k} {B : Bip m}
    {M : BV B → Prop} (s : Split R B M) :
    (vertexEquiv s R.point).1 = B.point := by
  let d : Dart k := Quotient.out R.point
  have hd : orbit R.rotation.vertex d = R.point := Quotient.out_eq R.point
  have h : (vertexEquiv s R.point).1 = src B (s.keep d).1 := by
    rw [← hd]
    exact vertexEquiv_apply s d
  rw [h]
  exact (s.point d).mp hd

private lemma vertexEquiv_orbit_eq {k m : ℕ} {R : RawPointedPlanarMap k} {B : Bip m}
    {M : BV B → Prop} (s : Split R B M) {d : Dart k} {x : {v // ¬ M v}}
    (h : src B (s.keep d).1 = x.1) :
    vertexEquiv s (orbit R.rotation.vertex d) = x := by
  apply Subtype.ext
  rw [vertexEquiv_apply]
  exact h

private lemma vertexEquiv_symm_eq {k m : ℕ} {R : RawPointedPlanarMap k} {B : Bip m}
    {M : BV B → Prop} (s : Split R B M) {d : Dart k} {x : {v // ¬ M v}}
    (h : vertexEquiv s (orbit R.rotation.vertex d) = x) :
    (vertexEquiv s).symm x = orbit R.rotation.vertex d := by
  rw [← h]
  exact (vertexEquiv s).symm_apply_apply _

private lemma mapSimpleGraph_adj_dart {m : ℕ} (B : Bip m) (d : Dart m) :
    (mapSimpleGraph B.rotation).Adj (src B d) (src B (B.rotation.edge d)) :=
  ⟨d, rfl, rfl⟩

private lemma radial_adj_le {m : ℕ} (B : Bip m) {u v : BV B}
    (h : (mapSimpleGraph B.rotation).Adj u v) :
    radial B v ≤ radial B u + 1 ∧ radial B u ≤ radial B v + 1 := by
  have hdist : (mapSimpleGraph B.rotation).dist u v = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr h
  constructor
  · have h1 := h.symm.reachable.dist_triangle_left B.point
    have hduv : (mapSimpleGraph B.rotation).dist v u = 1 := by
      rw [SimpleGraph.dist_comm]
      exact hdist
    change (mapSimpleGraph B.rotation).dist v B.point ≤
      (mapSimpleGraph B.rotation).dist u B.point + 1
    calc
      (mapSimpleGraph B.rotation).dist v B.point ≤
          (mapSimpleGraph B.rotation).dist v u +
            (mapSimpleGraph B.rotation).dist u B.point := h1
      _ = (mapSimpleGraph B.rotation).dist u B.point + 1 := by
        rw [hduv, add_comm]
  · have h2 := h.reachable.dist_triangle_left B.point
    change (mapSimpleGraph B.rotation).dist u B.point ≤
      (mapSimpleGraph B.rotation).dist v B.point + 1
    calc
      (mapSimpleGraph B.rotation).dist u B.point ≤
          (mapSimpleGraph B.rotation).dist u v +
            (mapSimpleGraph B.rotation).dist v B.point := h2
      _ = (mapSimpleGraph B.rotation).dist v B.point + 1 := by
        rw [hdist, add_comm]

private lemma dart_src_ne_target {m : ℕ} (B : Bip m) (d : Dart m) :
    src B d ≠ src B (B.rotation.edge d) := by
  intro h
  have hadj := mapSimpleGraph_adj_dart B d
  rw [h] at hadj
  exact SimpleGraph.irrefl (mapSimpleGraph B.rotation) hadj

private lemma planarGraph_adj_of_dart {k : ℕ} (R : RawPointedPlanarMap k) (d : Dart k)
    (hne : orbit R.rotation.vertex d ≠ orbit R.rotation.vertex (R.rotation.edge d)) :
    (planarGraph R.rotation).Adj (orbit R.rotation.vertex d)
      (orbit R.rotation.vertex (R.rotation.edge d)) := by
  unfold planarGraph
  exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl ⟨d, rfl, rfl⟩⟩

private lemma vertex_eq_of_fiber_card_two {m : ℕ} (B : Bip m) {v : BV B}
    (hcard : Nat.card {d : Dart m // src B d = v} = 2)
    {x y : Dart m} (hx : src B x = v) (hy : src B y = v) (hne : x ≠ y) :
    B.rotation.vertex x = y := by
  classical
  let F : Finset (Dart m) := Finset.univ.filter (fun d => src B d = v)
  have hFcard : F.card = 2 := by
    have h1 : Nat.card {d : Dart m // src B d = v} = 2 := hcard
    rw [Nat.card_eq_fintype_card] at h1
    change (Finset.univ.filter (fun d : Dart m => src B d = v)).card = 2
    rw [← Fintype.card_subtype]
    exact h1
  have hxmem : x ∈ F := by simp [F, hx]
  have hymem : y ∈ F := by simp [F, hy]
  have hfxmem : B.rotation.vertex x ∈ F := by
    simp [F, src_vertex, hx]
  have hfxne : B.rotation.vertex x ≠ x := by
    intro hfix
    have hsc : B.rotation.vertex.SameCycle x y :=
      Quotient.exact (show orbit B.rotation.vertex x = orbit B.rotation.vertex y from
        hx.trans hy.symm)
    exact hne (hsc.eq_of_left hfix)
  by_contra hfy
  have hErase : (F.erase x).card = 1 := by
    rw [Finset.card_erase_of_mem hxmem, hFcard]
  have hyE : y ∈ F.erase x := Finset.mem_erase.mpr ⟨hne.symm, hymem⟩
  have hfxE : B.rotation.vertex x ∈ F.erase x := Finset.mem_erase.mpr ⟨hfxne, hfxmem⟩
  have heq : y = B.rotation.vertex x :=
    Finset.card_le_one.1 (by omega) y hyE (B.rotation.vertex x) hfxE
  exact hfy heq.symm

private noncomputable def outDart {m : ℕ} (B : Bip m) (v : BV B) : Dart m :=
  Quotient.out v

private lemma src_outDart {m : ℕ} (B : Bip m) (v : BV B) :
    src B (outDart B v) = v := by
  change orbit B.rotation.vertex (Quotient.out v) = v
  exact Quotient.out_eq v

private noncomputable def projVertex {k m : ℕ} {R : RawPointedPlanarMap k} {B : Bip m}
    {M : BV B → Prop} (s : Split R B M)
    (hsep : ∀ d, M (src B d) → ¬ M (src B (B.rotation.edge d))) (v : BV B) : RV R := by
  classical
  exact if hv : M v then
    (vertexEquiv s).symm ⟨src B (B.rotation.edge (outDart B v)),
      hsep (outDart B v) (by rw [src_outDart]; exact hv)⟩
  else
    (vertexEquiv s).symm ⟨v, hv⟩

private lemma projVertex_of_notM {k m : ℕ} {R : RawPointedPlanarMap k} {B : Bip m}
    {M : BV B → Prop} (s : Split R B M)
    (hsep : ∀ d, M (src B d) → ¬ M (src B (B.rotation.edge d)))
    {v : BV B} (hv : ¬ M v) :
    projVertex s hsep v = (vertexEquiv s).symm ⟨v, hv⟩ := by
  simp [projVertex, hv]

private lemma projVertex_of_M {k m : ℕ} {R : RawPointedPlanarMap k} {B : Bip m}
    {M : BV B → Prop} (s : Split R B M)
    (hsep : ∀ d, M (src B d) → ¬ M (src B (B.rotation.edge d)))
    {v : BV B} (hv : M v) :
    vertexEquiv s (projVertex s hsep v) =
      (⟨src B (B.rotation.edge (outDart B v)),
        hsep (outDart B v) (by rw [src_outDart]; exact hv)⟩ : {v // ¬ M v}) := by
  simp [projVertex, hv]

private lemma projVertex_adj_nonM {k m : ℕ} {R : RawPointedPlanarMap k} {B : Bip m}
    {M : BV B → Prop} (s : Split R B M)
    (hsep : ∀ d, M (src B d) → ¬ M (src B (B.rotation.edge d)))
    (d : Dart m) (hu : ¬ M (src B d)) (hv : ¬ M (src B (B.rotation.edge d))) :
    (planarGraph R.rotation).Adj
      (projVertex s hsep (src B d))
      (projVertex s hsep (src B (B.rotation.edge d))) := by
  let dR : Dart k := s.keep.symm ⟨d, hu⟩
  have hk : (s.keep dR).1 = d := by
    simp [dR]
  have hdirect : (s.keep (R.rotation.edge dR)).1 = B.rotation.edge d := by
    have hnot : ¬ M (src B (B.rotation.edge (s.keep dR).1)) := by
      simpa [hk] using hv
    simpa [hk] using s.direct dR hnot
  have hEu : vertexEquiv s (orbit R.rotation.vertex dR) = ⟨src B d, hu⟩ := by
    apply vertexEquiv_orbit_eq
    simp [hk]
  have hEv : vertexEquiv s (orbit R.rotation.vertex (R.rotation.edge dR)) =
      ⟨src B (B.rotation.edge d), hv⟩ := by
    apply vertexEquiv_orbit_eq
    simp [hdirect]
  have hprojU : projVertex s hsep (src B d) = orbit R.rotation.vertex dR := by
    rw [projVertex_of_notM s hsep hu]
    exact vertexEquiv_symm_eq s hEu
  have hprojV : projVertex s hsep (src B (B.rotation.edge d)) =
      orbit R.rotation.vertex (R.rotation.edge dR) := by
    rw [projVertex_of_notM s hsep hv]
    exact vertexEquiv_symm_eq s hEv
  have hneR : orbit R.rotation.vertex dR ≠
      orbit R.rotation.vertex (R.rotation.edge dR) := by
    intro heq
    apply dart_src_ne_target B d
    have hEq : (⟨src B d, hu⟩ : {v // ¬ M v}) =
        ⟨src B (B.rotation.edge d), hv⟩ := by
      rw [← hEu, ← hEv, heq]
    exact congrArg Subtype.val hEq
  rw [hprojU, hprojV]
  exact planarGraph_adj_of_dart R dR hneR

private lemma projVertex_adj_of_M_left {k m : ℕ} {R : RawPointedPlanarMap k} {B : Bip m}
    {M : BV B → Prop} (s : Split R B M)
    (hdeg : ∀ v, M v → Nat.card {d : Dart m // src B d = v} = 2)
    (hsep : ∀ d, M (src B d) → ¬ M (src B (B.rotation.edge d)))
    (d : Dart m) (hu : M (src B d)) :
    projVertex s hsep (src B d) = projVertex s hsep (src B (B.rotation.edge d)) ∨
      (planarGraph R.rotation).Adj
        (projVertex s hsep (src B d))
        (projVertex s hsep (src B (B.rotation.edge d))) := by
  let v := src B d
  let w := src B (B.rotation.edge d)
  have hw : ¬ M w := hsep d hu
  let p := outDart B v
  have hp : src B p = v := src_outDart B v
  have hsep_p : ¬ M (src B (B.rotation.edge p)) := hsep p (by rw [hp]; exact hu)
  have hMproj : vertexEquiv s (projVertex s hsep v) =
      (⟨src B (B.rotation.edge p), hsep_p⟩ : {v // ¬ M v}) := by
    simpa [p] using projVertex_of_M s hsep (by simpa [v] using hu)
  have hwproj : vertexEquiv s (projVertex s hsep w) =
      (⟨w, hw⟩ : {v // ¬ M v}) := by
    rw [projVertex_of_notM s hsep hw]
    exact (vertexEquiv s).apply_symm_apply _
  by_cases hEq : src B (B.rotation.edge p) = w
  · left
    apply (vertexEquiv s).injective
    rw [hMproj, hwproj]
    apply Subtype.ext
    exact hEq
  · right
    have hpd : p ≠ d := by
      intro hpd
      apply hEq
      change src B (B.rotation.edge p) = src B (B.rotation.edge d)
      rw [hpd]
    have hcard : Nat.card {e : Dart m // src B e = v} = 2 :=
      hdeg v (by simpa [v] using hu)
    have hvertex : B.rotation.vertex p = d :=
      vertex_eq_of_fiber_card_two B hcard hp rfl hpd
    let dR : Dart k := s.keep.symm ⟨B.rotation.edge p, hsep_p⟩
    have hkeep : (s.keep dR).1 = B.rotation.edge p := by
      simp [dR]
    have hcond : M (src B (B.rotation.edge (s.keep dR).1)) := by
      rw [hkeep]
      rw [B.rotation.edge_involutive]
      simpa [v, hp]
    have hacross := s.across dR hcond
    have hdirect : (s.keep (R.rotation.edge dR)).1 = B.rotation.edge d := by
      calc
        (s.keep (R.rotation.edge dR)).1 =
            B.rotation.edge (B.rotation.vertex (B.rotation.edge (s.keep dR).1)) := hacross
        _ = B.rotation.edge (B.rotation.vertex (B.rotation.edge (B.rotation.edge p))) := by
          rw [hkeep]
        _ = B.rotation.edge (B.rotation.vertex p) := by
          rw [B.rotation.edge_involutive]
        _ = B.rotation.edge d := by rw [hvertex]
    have hEu : vertexEquiv s (orbit R.rotation.vertex dR) =
        (⟨src B (B.rotation.edge p), hsep_p⟩ : {v // ¬ M v}) := by
      apply vertexEquiv_orbit_eq
      rw [hkeep]
    have hEv : vertexEquiv s (orbit R.rotation.vertex (R.rotation.edge dR)) =
        (⟨w, hw⟩ : {v // ¬ M v}) := by
      apply vertexEquiv_orbit_eq
      rw [hdirect]
    have hprojV : projVertex s hsep v = orbit R.rotation.vertex dR := by
      rw [← (vertexEquiv s).symm_apply_apply (projVertex s hsep v), hMproj]
      exact vertexEquiv_symm_eq s hEu
    have hprojW : projVertex s hsep w = orbit R.rotation.vertex (R.rotation.edge dR) := by
      rw [projVertex_of_notM s hsep hw]
      exact vertexEquiv_symm_eq s hEv
    have hneR : orbit R.rotation.vertex dR ≠
        orbit R.rotation.vertex (R.rotation.edge dR) := by
      intro heq
      have hEqsub : (⟨src B (B.rotation.edge p), hsep_p⟩ : {v // ¬ M v}) =
          ⟨w, hw⟩ := by
        rw [← hEu, ← hEv, heq]
      exact hEq (congrArg Subtype.val hEqsub)
    rw [hprojV, hprojW]
    exact planarGraph_adj_of_dart R dR hneR

private lemma projVertex_adj {k m : ℕ} {R : RawPointedPlanarMap k} {B : Bip m}
    {M : BV B → Prop} (s : Split R B M)
    (hdeg : ∀ v, M v → Nat.card {d : Dart m // src B d = v} = 2)
    (hsep : ∀ d, M (src B d) → ¬ M (src B (B.rotation.edge d)))
    {u v : BV B} (h : (mapSimpleGraph B.rotation).Adj u v) :
    projVertex s hsep u = projVertex s hsep v ∨
      (planarGraph R.rotation).Adj
        (projVertex s hsep u) (projVertex s hsep v) := by
  change ∃ d : Dart m, src B d = u ∧ src B (B.rotation.edge d) = v at h
  obtain ⟨d, rfl, rfl⟩ := h
  by_cases hu : M (src B d)
  · exact projVertex_adj_of_M_left s hdeg hsep d hu
  · by_cases hv : M (src B (B.rotation.edge d))
    · have hsym := projVertex_adj_of_M_left s hdeg hsep (B.rotation.edge d) hv
      rw [B.rotation.edge_involutive] at hsym
      rcases hsym with heq | hadj
      · exact Or.inl heq.symm
      · exact Or.inr hadj.symm
    · exact Or.inr (projVertex_adj_nonM s hsep d hu hv)

private lemma exists_planar_walk_of_bip_walk {k m : ℕ} {R : RawPointedPlanarMap k}
    {B : Bip m} {M : BV B → Prop} (s : Split R B M)
    (hdeg : ∀ v, M v → Nat.card {d : Dart m // src B d = v} = 2)
    (hsep : ∀ d, M (src B d) → ¬ M (src B (B.rotation.edge d)))
    {u w : BV B} (q : (mapSimpleGraph B.rotation).Walk u w) :
    ∃ p : (planarGraph R.rotation).Walk (projVertex s hsep u) (projVertex s hsep w),
      p.length ≤ q.length := by
  induction q with
  | nil => exact ⟨.nil, le_rfl⟩
  | @cons u v w h q ih =>
    obtain ⟨p, hp⟩ := ih
    rcases projVertex_adj s hdeg hsep h with heq | hadj
    · rw [heq]
      refine ⟨p, ?_⟩
      simpa [SimpleGraph.Walk.length_cons] using (hp.trans (Nat.le_succ q.length))
    · refine ⟨.cons hadj p, ?_⟩
      simp only [SimpleGraph.Walk.length_cons]
      omega

private lemma contraction {k m : ℕ} {R : RawPointedPlanarMap k} {B : Bip m}
    {M : BV B → Prop} (s : Split R B M)
    (hdeg : ∀ v, M v → Nat.card {d : Dart m // src B d = v} = 2)
    (hsep : ∀ d, M (src B d) → ¬ M (src B (B.rotation.edge d))) :
    ∀ x y : RV R, (planarGraph R.rotation).dist x y ≤
      (mapSimpleGraph B.rotation).dist (vertexEquiv s x).1 (vertexEquiv s y).1 := by
  intro x y
  obtain ⟨q, hq⟩ := (mapSimpleGraph_connected B.rotation).exists_walk_length_eq_dist
    (vertexEquiv s x).1 (vertexEquiv s y).1
  have hprojx : projVertex s hsep (vertexEquiv s x).1 = x := by
    rw [projVertex_of_notM s hsep (vertexEquiv s x).2]
    exact (vertexEquiv s).symm_apply_apply x
  have hprojy : projVertex s hsep (vertexEquiv s y).1 = y := by
    rw [projVertex_of_notM s hsep (vertexEquiv s y).2]
    exact (vertexEquiv s).symm_apply_apply y
  obtain ⟨p, hp⟩ := exists_planar_walk_of_bip_walk s hdeg hsep q
  conv_lhs => rw [← hprojx, ← hprojy]
  calc
    (planarGraph R.rotation).dist (projVertex s hsep (vertexEquiv s x).1)
        (projVertex s hsep (vertexEquiv s y).1) ≤ p.length := SimpleGraph.dist_le p
    _ ≤ q.length := hp
    _ = (mapSimpleGraph B.rotation).dist (vertexEquiv s x).1 (vertexEquiv s y).1 := hq


private lemma geodesic_cons_tail {V : Type*} {G : SimpleGraph V} {x v y : V}
    (h : G.Adj x v) (q : G.Walk v y)
    (hp : (SimpleGraph.Walk.cons h q).length = G.dist x y) :
    q.length = G.dist v y ∧ G.dist x y = G.dist v y + 1 := by
  have hlen : q.length + 1 = G.dist x y := by
    simpa [SimpleGraph.Walk.length_cons] using hp
  have hxv : G.dist x v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h
  have htri : G.dist x y ≤ 1 + G.dist v y := by
    have hreach := h.reachable.dist_triangle_left y
    simpa [hxv] using hreach
  have hwalk : G.dist v y ≤ q.length := SimpleGraph.dist_le q
  constructor <;> omega

private lemma mapSimpleGraph_adj_of_direct {k m : ℕ} {R : RawPointedPlanarMap k}
    {B : Bip m} {M : BV B → Prop} (s : Split R B M) (d : Dart k)
    (hdir : (s.keep (R.rotation.edge d)).1 =
      B.rotation.edge (s.keep d).1) :
    (mapSimpleGraph B.rotation).Adj
      (vertexEquiv s (orbit R.rotation.vertex d)).1
      (vertexEquiv s (orbit R.rotation.vertex (R.rotation.edge d))).1 := by
  have hb := mapSimpleGraph_adj_dart B (s.keep d).1
  have hleft : (vertexEquiv s (orbit R.rotation.vertex d)).1 =
      src B (s.keep d).1 := vertexEquiv_apply s d
  have hright : (vertexEquiv s (orbit R.rotation.vertex (R.rotation.edge d))).1 =
      src B (B.rotation.edge (s.keep d).1) := by
    rw [vertexEquiv_apply, hdir]
  simpa [hleft, hright] using hb

private lemma bip_adj_of_planar_adj_neq {k m : ℕ} {R : RawPointedPlanarMap k}
    {B : Bip m} {M : BV B → Prop} (s : Split R B M) (hflat : FlatTest s)
    {u v : RV R} (hadj : (planarGraph R.rotation).Adj u v)
    (hdist : (planarGraph R.rotation).dist u R.point ≠
      (planarGraph R.rotation).dist v R.point) :
    (mapSimpleGraph B.rotation).Adj (vertexEquiv s u).1 (vertexEquiv s v).1 := by
  rw [planarGraph, SimpleGraph.fromRel_adj] at hadj
  rcases hadj with ⟨_, ⟨d, rfl, rfl⟩ | ⟨d, rfl, rfl⟩⟩
  · have hnotflat : ¬ flat R d := by
      intro hf
      exact hdist hf
    have hnotM : ¬ M (src B (B.rotation.edge (s.keep d).1)) :=
      fun hM => hnotflat ((hflat d).mpr hM)
    exact mapSimpleGraph_adj_of_direct s d (s.direct d hnotM)
  · have hnotflat : ¬ flat R d := by
      intro hf
      exact hdist hf.symm
    have hnotM : ¬ M (src B (B.rotation.edge (s.keep d).1)) :=
      fun hM => hnotflat ((hflat d).mpr hM)
    exact (mapSimpleGraph_adj_of_direct s d (s.direct d hnotM)).symm

private lemma exists_bip_walk_of_geodesic_aux {k m : ℕ} {R : RawPointedPlanarMap k}
    {B : Bip m} {M : BV B → Prop} (s : Split R B M) (hflat : FlatTest s) :
    ∀ {x y : RV R} (p : (planarGraph R.rotation).Walk x y), y = R.point →
      p.length = (planarGraph R.rotation).dist x y →
      ∃ q : (mapSimpleGraph B.rotation).Walk
        (vertexEquiv s x).1 (vertexEquiv s R.point).1, q.length = p.length := by
  intro x y p
  induction p with
  | nil =>
      intro hy _
      subst hy
      exact ⟨.nil, rfl⟩
  | @cons u v w h q ih =>
      intro hw hp
      obtain ⟨hq, hd⟩ := geodesic_cons_tail h q hp
      rw [hw] at hd
      have hadjB := bip_adj_of_planar_adj_neq s hflat h (by omega)
      obtain ⟨q', hlen⟩ := ih hw hq
      refine ⟨.cons hadjB q', ?_⟩
      simp only [SimpleGraph.Walk.length_cons, hlen]

private lemma exists_bip_walk_of_geodesic {k m : ℕ} {R : RawPointedPlanarMap k}
    {B : Bip m} {M : BV B → Prop} (s : Split R B M) (hflat : FlatTest s)
    {x : RV R} (p : (planarGraph R.rotation).Walk x R.point)
    (hp : p.length = (planarGraph R.rotation).dist x R.point) :
    ∃ q : (mapSimpleGraph B.rotation).Walk
      (vertexEquiv s x).1 (vertexEquiv s R.point).1, q.length = p.length :=
  exists_bip_walk_of_geodesic_aux s hflat p rfl hp

private lemma radial_le_dist_of_flatTest {k m : ℕ} {R : RawPointedPlanarMap k}
    {B : Bip m} {M : BV B → Prop} (s : Split R B M) (hflat : FlatTest s)
    (x : RV R) :
    radial B (vertexEquiv s x).1 ≤ (planarGraph R.rotation).dist x R.point := by
  obtain ⟨p, hp⟩ := (connected_planarGraph R.rotation).exists_walk_length_eq_dist x R.point
  obtain ⟨q, hq⟩ := exists_bip_walk_of_geodesic s hflat p hp
  have hpt : (vertexEquiv s R.point).1 = B.point := vertexEquiv_point s
  have hwalkle : radial B (vertexEquiv s x).1 ≤ q.length := by
    simpa [radial, hpt] using SimpleGraph.dist_le q
  calc
    radial B (vertexEquiv s x).1 ≤ q.length := hwalkle
    _ = p.length := hq
    _ = (planarGraph R.rotation).dist x R.point := hp

private lemma radial_eq_of_flatTest {k m : ℕ} {R : RawPointedPlanarMap k}
    {B : Bip m} {M : BV B → Prop} (s : Split R B M) (hflat : FlatTest s)
    (hdeg : ∀ v, M v → Nat.card {d : Dart m // src B d = v} = 2)
    (hsep : ∀ d, M (src B d) → ¬ M (src B (B.rotation.edge d)))
    (x : RV R) :
    (planarGraph R.rotation).dist x R.point = radial B (vertexEquiv s x).1 := by
  apply le_antisymm
  · calc
      (planarGraph R.rotation).dist x R.point ≤
          (mapSimpleGraph B.rotation).dist (vertexEquiv s x).1 (vertexEquiv s R.point).1 :=
        contraction s hdeg hsep x R.point
      _ = radial B (vertexEquiv s x).1 := by
        rw [vertexEquiv_point s]
        rfl
  · exact radial_le_dist_of_flatTest s hflat x


private lemma target_radial_vertex_eq {k m : ℕ} {R : RawPointedPlanarMap k}
    {B : Bip m} {M : BV B → Prop} (s : Split R B M) (hflat : FlatTest s)
    (hrad : ∀ x : RV R, (planarGraph R.rotation).dist x R.point =
      radial B (vertexEquiv s x).1)
    (hsep : ∀ d, M (src B d) → ¬ M (src B (B.rotation.edge d)))
    (x : Dart m) (hx : M (src B x)) :
    radial B (src B (B.rotation.edge x)) =
      radial B (src B (B.rotation.edge (B.rotation.vertex x))) := by
  let y := B.rotation.edge x
  have hy : ¬ M (src B y) := hsep x hx
  let dR : Dart k := s.keep.symm ⟨y, hy⟩
  have hkeep : (s.keep dR).1 = y := by
    simp [dR]
  have htgtM : M (src B (B.rotation.edge (s.keep dR).1)) := by
    rw [hkeep]
    change M (src B (B.rotation.edge (B.rotation.edge x)))
    rw [B.rotation.edge_involutive]
    exact hx
  have hflat_d : (planarGraph R.rotation).dist (orbit R.rotation.vertex dR) R.point =
      (planarGraph R.rotation).dist
        (orbit R.rotation.vertex (R.rotation.edge dR)) R.point :=
    (hflat dR).mpr htgtM
  have hL : radial B (vertexEquiv s (orbit R.rotation.vertex dR)).1 =
      radial B (src B (B.rotation.edge x)) := by
    rw [vertexEquiv_apply, hkeep]
  have hR : radial B (vertexEquiv s (orbit R.rotation.vertex (R.rotation.edge dR))).1 =
      radial B (src B (B.rotation.edge (B.rotation.vertex x))) := by
    rw [vertexEquiv_apply]
    have hacross := s.across dR htgtM
    rw [hacross, hkeep]
    have hedge : B.rotation.edge y = x := B.rotation.edge_involutive x
    rw [hedge]
  calc
    radial B (src B (B.rotation.edge x))
        = radial B (vertexEquiv s (orbit R.rotation.vertex dR)).1 := hL.symm
    _ = (planarGraph R.rotation).dist (orbit R.rotation.vertex dR) R.point :=
      (hrad (orbit R.rotation.vertex dR)).symm
    _ = (planarGraph R.rotation).dist
          (orbit R.rotation.vertex (R.rotation.edge dR)) R.point := hflat_d
    _ = radial B (vertexEquiv s (orbit R.rotation.vertex (R.rotation.edge dR))).1 :=
      hrad (orbit R.rotation.vertex (R.rotation.edge dR))
    _ = radial B (src B (B.rotation.edge (B.rotation.vertex x))) := hR

private lemma src_vertex_symm {m : ℕ} (B : Bip m) (d : Dart m) :
    src B (B.rotation.vertex.symm d) = src B d := by
  simpa using (src_vertex B (B.rotation.vertex.symm d)).symm

private lemma target_radial_zpow {k m : ℕ} {R : RawPointedPlanarMap k}
    {B : Bip m} {M : BV B → Prop} (s : Split R B M) (hflat : FlatTest s)
    (hrad : ∀ x : RV R, (planarGraph R.rotation).dist x R.point =
      radial B (vertexEquiv s x).1)
    (hsep : ∀ d, M (src B d) → ¬ M (src B (B.rotation.edge d)))
    (x : Dart m) (hx : M (src B x)) (i : ℤ) :
    radial B (src B (B.rotation.edge ((B.rotation.vertex ^ i) x))) =
      radial B (src B (B.rotation.edge x)) := by
  induction i using Int.induction_on generalizing x with
  | zero => simp
  | succ i ih =>
      rw [zpow_add_one, Equiv.Perm.mul_apply]
      have hx' : M (src B (B.rotation.vertex x)) := by rwa [src_vertex]
      calc
        radial B (src B (B.rotation.edge
            ((B.rotation.vertex ^ i) (B.rotation.vertex x)))) =
            radial B (src B (B.rotation.edge (B.rotation.vertex x))) := ih _ hx'
        _ = radial B (src B (B.rotation.edge x)) :=
          (target_radial_vertex_eq s hflat hrad hsep x hx).symm
  | pred i ih =>
      rw [zpow_sub_one, Equiv.Perm.mul_apply]
      have hx' : M (src B (B.rotation.vertex.symm x)) := by
        rwa [src_vertex_symm]
      calc
        radial B (src B (B.rotation.edge
            ((B.rotation.vertex ^ (-(i : ℤ))) (B.rotation.vertex.symm x)))) =
            radial B (src B (B.rotation.edge (B.rotation.vertex.symm x))) := ih _ hx'
        _ = radial B (src B (B.rotation.edge
              (B.rotation.vertex (B.rotation.vertex.symm x)))) :=
          target_radial_vertex_eq s hflat hrad hsep (B.rotation.vertex.symm x) hx'
        _ = radial B (src B (B.rotation.edge x)) := by simp

private lemma target_radial_eq_of_src_eq {k m : ℕ} {R : RawPointedPlanarMap k}
    {B : Bip m} {M : BV B → Prop} (s : Split R B M) (hflat : FlatTest s)
    (hrad : ∀ x : RV R, (planarGraph R.rotation).dist x R.point =
      radial B (vertexEquiv s x).1)
    (hsep : ∀ d, M (src B d) → ¬ M (src B (B.rotation.edge d)))
    (x y : Dart m) (hx : M (src B x)) (hsrc : src B y = src B x) :
    radial B (src B (B.rotation.edge y)) = radial B (src B (B.rotation.edge x)) := by
  have hsc : B.rotation.vertex.SameCycle x y := by
    exact Quotient.exact hsrc.symm
  obtain ⟨i, hi⟩ := hsc
  rw [← hi]
  exact target_radial_zpow s hflat hrad hsep x hx i

private lemma down_of_flat_radial {k m : ℕ} {R : RawPointedPlanarMap k}
    {B : Bip m} {M : BV B → Prop} (s : Split R B M) (hflat : FlatTest s)
    (hrad : ∀ x : RV R, (planarGraph R.rotation).dist x R.point =
      radial B (vertexEquiv s x).1)
    (hsep : ∀ d, M (src B d) → ¬ M (src B (B.rotation.edge d)))
    (hpoint : ¬ M B.point) (d : Dart m) (hd : M (src B d)) :
    desc B d := by
  let v := src B d
  let l := radial B (src B (B.rotation.edge d))
  have hneighbor : ∀ y : Dart m, src B y = v →
      radial B (src B (B.rotation.edge y)) = l := by
    intro y hy
    have hx : M (src B d) := by simpa [v] using hd
    have h := target_radial_eq_of_src_eq s hflat hrad hsep d y hx (by simpa [v] using hy)
    simpa [l] using h
  have hvpoint : v ≠ B.point := by
    intro hvp
    exact hpoint (by simpa [v, hvp] using hd)
  obtain ⟨p, hp⟩ := (mapSimpleGraph_connected B.rotation).exists_walk_length_eq_dist v B.point
  have hlen_ne : p.length ≠ 0 := by
    intro h0
    have hd0 : (mapSimpleGraph B.rotation).dist v B.point = 0 := by
      rw [← hp]
      exact h0
    exact hvpoint ((mapSimpleGraph_connected B.rotation).dist_eq_zero_iff.mp hd0)
  have hnotnil : ¬ p.Nil := by
    intro hnil
    exact hlen_ne hnil.length_eq_zero
  obtain ⟨w, h, q, hp_eq⟩ := SimpleGraph.Walk.not_nil_iff.mp hnotnil
  rw [hp_eq] at hp
  have hvle : radial B v ≤ radial B w + 1 := (radial_adj_le B h).2
  have hplen : q.length + 1 = radial B v := by
    simpa [SimpleGraph.Walk.length_cons, radial] using hp
  have hwle : radial B w ≤ q.length := by
    simpa [radial] using SimpleGraph.dist_le q
  change ∃ y : Dart m, src B y = v ∧ src B (B.rotation.edge y) = w at h
  obtain ⟨y, hyv, hyw⟩ := h
  have hyl : radial B w = l := by
    rw [← hyw]
    exact hneighbor y hyv
  have hrveq : radial B v = l + 1 := by omega
  unfold desc
  change radial B (src B (B.rotation.edge d)) < radial B v
  rw [hrveq]
  exact Nat.lt_succ_self l


private lemma nonFlatEdges_eq_desc_card {k m : ℕ} {R : RawPointedPlanarMap k}
    {B : Bip m} {M : BV B → Prop} (s : Split R B M)
    (hflat : FlatTest s)
    (hrad : ∀ x : RV R, (planarGraph R.rotation).dist x R.point =
      radial B (vertexEquiv s x).1)
    (hdown : ∀ d, M (src B d) → desc B d) :
    R.nonFlatEdges = Nat.card {d : Dart m // desc B d ∧ ¬ M (src B d)} := by
  classical
  let A := {d : Dart k //
    (planarGraph R.rotation).dist
        (orbit R.rotation.vertex (R.rotation.edge d)) R.point <
      (planarGraph R.rotation).dist (orbit R.rotation.vertex d) R.point}
  let C := {d : Dart m // desc B d ∧ ¬ M (src B d)}
  let F : A → C := fun ⟨d, hd⟩ =>
    let k := s.keep d
    have hdesc : desc B k.1 := by
      by_cases hm : M (src B (B.rotation.edge k.1))
      · exfalso
        have hflatd : flat R d := (hflat d).mpr hm
        rw [hflatd] at hd
        exact Nat.lt_irrefl _ hd
      · have hdir := s.direct d hm
        have hradSrc : radial B (src B k.1) =
            (planarGraph R.rotation).dist (orbit R.rotation.vertex d) R.point :=
          (hrad (orbit R.rotation.vertex d)).symm
        have hradTgt : radial B (src B (B.rotation.edge k.1)) =
            (planarGraph R.rotation).dist
              (orbit R.rotation.vertex (R.rotation.edge d)) R.point := by
          rw [← hdir]
          exact (hrad (orbit R.rotation.vertex (R.rotation.edge d))).symm
        unfold desc
        rw [hradTgt, hradSrc]
        exact hd
    ⟨k.1, hdesc, k.2⟩
  let G : C → A := fun ⟨d, hdesc, hnotM⟩ =>
    let dR := s.keep.symm ⟨d, hnotM⟩
    have hkm : ¬ M (src B (B.rotation.edge d)) := by
      intro hm
      have hback : radial B (src B d) < radial B (src B (B.rotation.edge d)) := by
        have hde := hdown (B.rotation.edge d) hm
        unfold desc at hde
        simpa [src, B.rotation.edge_involutive] using hde
      have hdesc' : radial B (src B (B.rotation.edge d)) < radial B (src B d) := by
        simpa [desc] using hdesc
      exact Nat.lt_asymm hdesc' hback
    have hdirect : (s.keep (R.rotation.edge dR)).1 = B.rotation.edge d := by
      have hnot : ¬ M (src B (B.rotation.edge (s.keep dR).1)) := by
        simpa [dR] using hkm
      simpa [dR] using s.direct dR hnot
    have hsrcR : radial B (src B d) =
        (planarGraph R.rotation).dist (orbit R.rotation.vertex dR) R.point := by
      have hk : (s.keep dR).1 = d := by
        simp [dR]
      calc
        radial B (src B d) =
            radial B (vertexEquiv s (orbit R.rotation.vertex dR)).1 := by
          rw [vertexEquiv_apply, hk]
        _ = (planarGraph R.rotation).dist (orbit R.rotation.vertex dR) R.point :=
          (hrad (orbit R.rotation.vertex dR)).symm
    have htgtR : radial B (src B (B.rotation.edge d)) =
        (planarGraph R.rotation).dist
          (orbit R.rotation.vertex (R.rotation.edge dR)) R.point := by
      calc
        radial B (src B (B.rotation.edge d)) =
            radial B (vertexEquiv s (orbit R.rotation.vertex (R.rotation.edge dR))).1 := by
          rw [vertexEquiv_apply, hdirect]
        _ = (planarGraph R.rotation).dist
              (orbit R.rotation.vertex (R.rotation.edge dR)) R.point :=
          (hrad (orbit R.rotation.vertex (R.rotation.edge dR))).symm
    have hRdesc : (planarGraph R.rotation).dist
        (orbit R.rotation.vertex (R.rotation.edge dR)) R.point <
        (planarGraph R.rotation).dist (orbit R.rotation.vertex dR) R.point := by
      rw [← htgtR, ← hsrcR]
      simpa [desc] using hdesc
    ⟨dR, hRdesc⟩
  let E : A ≃ C :=
    { toFun := F
      invFun := G
      left_inv := by
        rintro ⟨d, hd⟩
        apply Subtype.ext
        dsimp [F, G]
        exact s.keep.symm_apply_apply d
      right_inv := by
        rintro ⟨d, hdesc, hnotM⟩
        apply Subtype.ext
        dsimp [F, G]
        exact congrArg Subtype.val (s.keep.apply_symm_apply ⟨d, hnotM⟩) }
  unfold RawPointedPlanarMap.nonFlatEdges
  exact Nat.card_congr E


private lemma bipartite_radial_ne {m : ℕ} (B : Bip m) (d : Dart m) :
    radial B (src B d) ≠ radial B (src B (B.rotation.edge d)) := by
  have h := mapDistance_step B d
  change (radial B (src B d) : ℤ) = radial B (src B (B.rotation.edge d)) + 1 ∨
    (radial B (src B (B.rotation.edge d)) : ℤ) = radial B (src B d) + 1 at h
  omega

private lemma good_level_eq_of_M_target {n k m : ℕ} {R : RawPointedPlanarMap k}
    {B : Bip m} {M : BV B → Prop} (s : Split R B M) (hG : Good n B M)
    (d : Dart k)
    (hm : M (src B (B.rotation.edge (s.keep d).1))) :
    radial B (vertexEquiv s (orbit R.rotation.vertex d)).1 =
      radial B (vertexEquiv s (orbit R.rotation.vertex (R.rotation.edge d))).1 := by
  let k0 := (s.keep d).1
  let u := src B k0
  let m := src B (B.rotation.edge k0)
  let k2 := B.rotation.vertex (B.rotation.edge k0)
  let v := src B (B.rotation.edge k2)
  have hm' : M m := hm
  have hdown1 : radial B u < radial B m := by
    have h := hG.down (B.rotation.edge k0) hm'
    unfold desc at h
    simpa [B.rotation.edge_involutive, u, m] using h
  have hmu_le : radial B m ≤ radial B u + 1 := by
    have h := radial_adj_le B (mapSimpleGraph_adj_dart B k0)
    simpa [u, m] using h.1
  have hmu : radial B m = radial B u + 1 := by omega
  have hsrc2 : src B k2 = m := by
    simp [k2, m, src_vertex]
  have hm2 : M (src B k2) := by rwa [hsrc2]
  have hdown2 : radial B v < radial B m := by
    have h := hG.down k2 hm2
    unfold desc at h
    rw [hsrc2] at h
    exact h
  have hmv_le : radial B m ≤ radial B v + 1 := by
    have hadj : (mapSimpleGraph B.rotation).Adj m v := by
      have h := mapSimpleGraph_adj_dart B k2
      simpa [v, hsrc2] using h
    exact (radial_adj_le B hadj).2
  have hmv : radial B m = radial B v + 1 := by omega
  have hsrcE : (vertexEquiv s (orbit R.rotation.vertex d)).1 = u := by
    simpa [u, k0] using vertexEquiv_apply s d
  have htgtE : (vertexEquiv s (orbit R.rotation.vertex (R.rotation.edge d))).1 = v := by
    rw [vertexEquiv_apply]
    have hacross := s.across d hm
    change src B (s.keep (R.rotation.edge d)).1 = v
    rw [hacross]
  rw [hsrcE, htgtE]
  omega

private lemma good_level_ne_of_notM_target {k m : ℕ} {R : RawPointedPlanarMap k}
    {B : Bip m} {M : BV B → Prop} (s : Split R B M)
    (d : Dart k)
    (hm : ¬ M (src B (B.rotation.edge (s.keep d).1))) :
    radial B (vertexEquiv s (orbit R.rotation.vertex d)).1 ≠
        radial B (vertexEquiv s (orbit R.rotation.vertex (R.rotation.edge d))).1 ∧
      radial B (vertexEquiv s (orbit R.rotation.vertex d)).1 ≤
        radial B (vertexEquiv s (orbit R.rotation.vertex (R.rotation.edge d))).1 + 1 ∧
      radial B (vertexEquiv s (orbit R.rotation.vertex (R.rotation.edge d))).1 ≤
        radial B (vertexEquiv s (orbit R.rotation.vertex d)).1 + 1 := by
  let k0 := (s.keep d).1
  have hdir : (s.keep (R.rotation.edge d)).1 = B.rotation.edge k0 := s.direct d hm
  have hsrcE : (vertexEquiv s (orbit R.rotation.vertex d)).1 = src B k0 :=
    vertexEquiv_apply s d
  have htgtE : (vertexEquiv s (orbit R.rotation.vertex (R.rotation.edge d))).1 =
      src B (B.rotation.edge k0) := by
    rw [vertexEquiv_apply]
    rw [hdir]
  have hne : radial B (src B k0) ≠ radial B (src B (B.rotation.edge k0)) :=
    bipartite_radial_ne B k0
  have hle := radial_adj_le B (mapSimpleGraph_adj_dart B k0)
  refine ⟨?_, ?_, ?_⟩
  · rw [hsrcE, htgtE]
    exact hne
  · rw [hsrcE, htgtE]
    exact hle.2
  · rw [hsrcE, htgtE]
    exact hle.1

private lemma good_level_dart_le {n k m : ℕ} {R : RawPointedPlanarMap k}
    {B : Bip m} {M : BV B → Prop} (s : Split R B M) (hG : Good n B M)
    (d : Dart k) :
    radial B (vertexEquiv s (orbit R.rotation.vertex d)).1 ≤
        radial B (vertexEquiv s (orbit R.rotation.vertex (R.rotation.edge d))).1 + 1 ∧
      radial B (vertexEquiv s (orbit R.rotation.vertex (R.rotation.edge d))).1 ≤
        radial B (vertexEquiv s (orbit R.rotation.vertex d)).1 + 1 := by
  by_cases hm : M (src B (B.rotation.edge (s.keep d).1))
  · have heq := good_level_eq_of_M_target s hG d hm
    rw [heq]
    omega
  · exact (good_level_ne_of_notM_target s d hm).2


private lemma good_level_adj_le {n k m : ℕ} {R : RawPointedPlanarMap k}
    {B : Bip m} {M : BV B → Prop} (s : Split R B M) (hG : Good n B M)
    {u v : RV R} (h : (planarGraph R.rotation).Adj u v) :
    radial B (vertexEquiv s u).1 ≤ radial B (vertexEquiv s v).1 + 1 := by
  rw [planarGraph, SimpleGraph.fromRel_adj] at h
  rcases h with ⟨_, ⟨d, rfl, rfl⟩ | ⟨d, rfl, rfl⟩⟩
  · exact (good_level_dart_le s hG d).1
  · exact (good_level_dart_le s hG d).2

private lemma good_level_walk_le {n k m : ℕ} {R : RawPointedPlanarMap k}
    {B : Bip m} {M : BV B → Prop} (s : Split R B M) (hG : Good n B M)
    {x y : RV R} (p : (planarGraph R.rotation).Walk x y) :
    radial B (vertexEquiv s x).1 ≤ radial B (vertexEquiv s y).1 + p.length := by
  induction p with
  | nil => simp
  | @cons u v w h q ih =>
      have hstep := good_level_adj_le s hG h
      calc
        radial B (vertexEquiv s u).1 ≤ radial B (vertexEquiv s v).1 + 1 := hstep
        _ ≤ (radial B (vertexEquiv s w).1 + q.length) + 1 :=
          Nat.add_le_add_right ih 1
        _ = radial B (vertexEquiv s w).1 + (q.length + 1) := by omega

private lemma good_level_point {k m : ℕ} {R : RawPointedPlanarMap k}
    {B : Bip m} {M : BV B → Prop} (s : Split R B M) :
    radial B (vertexEquiv s R.point).1 = 0 := by
  rw [vertexEquiv_point s]
  simp [radial]

private lemma good_level_le_dist {n k m : ℕ} {R : RawPointedPlanarMap k}
    {B : Bip m} {M : BV B → Prop} (s : Split R B M) (hG : Good n B M)
    (x : RV R) :
    radial B (vertexEquiv s x).1 ≤ (planarGraph R.rotation).dist x R.point := by
  obtain ⟨p, hp⟩ := (connected_planarGraph R.rotation).exists_walk_length_eq_dist x R.point
  have hwalk := good_level_walk_le s hG p
  have hpoint := good_level_point (s := s) (B := B)
  rw [hpoint] at hwalk
  simpa [hp] using hwalk

private lemma good_radial_eq {n k m : ℕ} {R : RawPointedPlanarMap k}
    {B : Bip m} {M : BV B → Prop} (s : Split R B M) (hG : Good n B M)
    (x : RV R) :
    (planarGraph R.rotation).dist x R.point = radial B (vertexEquiv s x).1 := by
  have hdeg : ∀ v, M v → Nat.card {d : Dart m // src B d = v} = 2 := hG.degree
  have hsep := hG.separate
  apply le_antisymm
  · calc
      (planarGraph R.rotation).dist x R.point ≤
          (mapSimpleGraph B.rotation).dist
            (vertexEquiv s x).1 (vertexEquiv s R.point).1 :=
        contraction s hdeg hsep x R.point
      _ = radial B (vertexEquiv s x).1 := by
        rw [vertexEquiv_point s]
        rfl
  · exact good_level_le_dist s hG x

private lemma good_flatTest {n k m : ℕ} {R : RawPointedPlanarMap k}
    {B : Bip m} {M : BV B → Prop} (s : Split R B M) (hG : Good n B M) :
    FlatTest s := by
  intro d
  have hiff : flat R d ↔
      radial B (vertexEquiv s (orbit R.rotation.vertex d)).1 =
        radial B (vertexEquiv s (orbit R.rotation.vertex (R.rotation.edge d))).1 := by
    unfold flat
    rw [good_radial_eq s hG, good_radial_eq s hG]
  by_cases hm : M (src B (B.rotation.edge (s.keep d).1))
  · refine ⟨fun _ => hm, fun _ => ?_⟩
    rw [hiff]
    exact good_level_eq_of_M_target s hG d hm
  · have hne := (good_level_ne_of_notM_target s d hm).1
    refine ⟨fun hf => ?_, fun hM => False.elim (hm hM)⟩
    rw [hiff] at hf
    exact False.elim (hne hf)


private lemma metricData_of_data {k m : ℕ} {R : RawPointedPlanarMap k} {B : Bip m}
    {M : BV B → Prop} (s : Split R B M) (hflat : FlatTest s)
    (hrad : ∀ x : RV R, (planarGraph R.rotation).dist x R.point =
      radial B (vertexEquiv s x).1)
    (hdown : ∀ d, M (src B d) → desc B d)
    (hdeg : ∀ v, M v → Nat.card {d : Dart m // src B d = v} = 2)
    (hsep : ∀ d, M (src B d) → ¬ M (src B (B.rotation.edge d))) :
    MetricData s where
  test := hflat
  down := hdown
  count := nonFlatEdges_eq_desc_card s hflat hrad hdown
  vertices :=
    ⟨vertexEquiv s, fun d => vertexEquiv_apply s d, hrad, contraction s hdeg hsep⟩

/-- For a split triangulation whose midpoint vertices are either inserted or recognised by the
bipartite map, the distances to the distinguished vertex agree on the original vertices, the other
distances do not decrease in the bipartite map, and the non-flat edges correspond to the descending
darts that start at an original vertex. -/
theorem splitMetric {n m : ℕ} {R : Tri n} {B : Bip m} {M : BV B → Prop}
    (s : Split R B M) (h : Inserted s ∨ Good n B M) : MetricData s := by
  rcases h with hI | hG
  · have hdeg : ∀ v, M v → Nat.card {d : Dart m // src B d = v} = 2 := hI.degree
    have hsep : ∀ d, M (src B d) → ¬ M (src B (B.rotation.edge d)) := hI.separate
    have hrad : ∀ x : RV R, (planarGraph R.rotation).dist x R.point =
        radial B (vertexEquiv s x).1 :=
      fun x => radial_eq_of_flatTest s hI.test hdeg hsep x
    have hdown : ∀ d, M (src B d) → desc B d :=
      down_of_flat_radial s hI.test hrad hsep hI.point
    exact metricData_of_data s hI.test hrad hdown hdeg hsep
  · have hdeg : ∀ v, M v → Nat.card {d : Dart m // src B d = v} = 2 := hG.degree
    have hsep : ∀ d, M (src B d) → ¬ M (src B (B.rotation.edge d)) := hG.separate
    have hflat : FlatTest s := good_flatTest s hG
    have hrad : ∀ x : RV R, (planarGraph R.rotation).dist x R.point =
        radial B (vertexEquiv s x).1 := good_radial_eq s hG
    exact metricData_of_data s hflat hrad hG.down hdeg hsep

end

end BrownianMap.TriCoding
