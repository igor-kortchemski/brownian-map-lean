/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Probability.Uniform
public import BGW.MetricMeasure.MeasuredScaling
public import BGW.RandomMaps.LabelledMobile
public import BGW.RandomMaps.MapComputation
public import BGW.RandomMaps.ScoopAuxSplitBase

/-!
# Rooted triangulations of the sphere

Planar maps with loops and multiple edges, their graph distance and their measured metric space, and
rooted triangulations with a given number of vertices, up to root-preserving isomorphism.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open scoped unitInterval

namespace BrownianMap

/-- The graph of a planar map: two vertices are adjacent when they are distinct and joined by an
edge. Loops and multiple edges do not change the distances. -/
def planarGraph {m : ℕ} (R : PlanarRotationSystem m) : SimpleGraph (OrbitClass R.vertex) :=
  SimpleGraph.fromRel fun x y => ∃ d, orbit R.vertex d = x ∧ orbit R.vertex (R.edge d) = y

/-- A dart exists in every rotation system, by Euler's formula. -/
private theorem exists_dart {m : ℕ} (R : PlanarRotationSystem m) : Nonempty (Fin (2 * m)) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hv : IsEmpty (OrbitClass R.vertex) := ⟨fun q => Quotient.inductionOn q fun d => h.elim d⟩
  have hf : IsEmpty (OrbitClass (R.edge.trans R.vertex)) :=
    ⟨fun q => Quotient.inductionOn q fun d => h.elim d⟩
  have h₁ := R.genus_zero
  rw [@Nat.card_of_isEmpty _ hv, @Nat.card_of_isEmpty _ hf] at h₁
  omega

private theorem reachable_edge {m : ℕ} (R : PlanarRotationSystem m) (d : Fin (2 * m)) :
    (planarGraph R).Reachable (orbit R.vertex d) (orbit R.vertex (R.edge d)) := by
  by_cases h : orbit R.vertex d = orbit R.vertex (R.edge d)
  · rw [h]
  · exact SimpleGraph.Adj.reachable
      ((SimpleGraph.fromRel_adj _ _ _).2 ⟨h, .inl ⟨d, rfl, rfl⟩⟩)

/-- The graph of a planar map is connected. -/
theorem connected_planarGraph {m : ℕ} (R : PlanarRotationSystem m) :
    (planarGraph R).Connected := by
  obtain ⟨d₀⟩ := exists_dart R
  have hrot : ∀ d, orbit R.vertex (R.vertex d) = orbit R.vertex d := fun d =>
    Quotient.sound (show R.vertex.SameCycle (R.vertex d) d from ⟨-1, by simp⟩)
  have hstep : ∀ g : Equiv.Perm (Fin (2 * m)),
      g = R.edge ∨ g = R.edge.symm ∨ g = R.vertex ∨ g = R.vertex.symm →
      ∀ d, (planarGraph R).Reachable (orbit R.vertex d) (orbit R.vertex (g d)) := by
    rintro g (rfl | rfl | rfl | rfl) d
    · exact reachable_edge R d
    · simpa using (reachable_edge R (R.edge.symm d)).symm
    · rw [hrot]
    · have h := hrot (R.vertex.symm d)
      rw [Equiv.apply_symm_apply] at h
      rw [h]
  have hword : ∀ gs : List (Equiv.Perm (Fin (2 * m))),
      (∀ g ∈ gs, g = R.edge ∨ g = R.edge.symm ∨ g = R.vertex ∨ g = R.vertex.symm) →
      ∀ d, (planarGraph R).Reachable (orbit R.vertex d)
        (orbit R.vertex (gs.foldl (fun x g => g x) d)) := by
    intro gs
    induction gs with
    | nil => exact fun _ _ => .rfl
    | cons g gs ih =>
      intro h d
      exact (hstep g (h g List.mem_cons_self) d).trans
        (ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) (g d))
  refine { nonempty := ⟨orbit R.vertex d₀⟩, preconnected := fun v w => ?_ }
  induction v using Quotient.inductionOn with
  | _ d =>
    induction w using Quotient.inductionOn with
    | _ d' =>
      obtain ⟨gs, hgs, rfl⟩ := R.connected d d'
      exact hword gs hgs d

/-- The vertices of a planar map, a type of its own that carries the graph distance. -/
@[ext]
structure PlanarVertex {m : ℕ} (R : PlanarRotationSystem m) where
  /-- The vertex, as an orbit of darts. -/
  vertex : OrbitClass R.vertex

namespace PlanarVertex

variable {m : ℕ} (R : PlanarRotationSystem m)

instance instFinite : Finite (PlanarVertex R) :=
  Finite.of_injective (fun v : PlanarVertex R => v.vertex) fun _ _ h => PlanarVertex.ext h

instance instNonempty : Nonempty (PlanarVertex R) := ⟨⟨(connected_planarGraph R).nonempty.some⟩⟩

/-- The graph distance on the vertices of a planar map. -/
noncomputable instance instMetricSpace : MetricSpace (PlanarVertex R) where
  dist u v := (planarGraph R).dist u.vertex v.vertex
  dist_self u := by simp
  dist_comm u v := by rw [SimpleGraph.dist_comm]
  dist_triangle u v w := mod_cast (connected_planarGraph R).dist_triangle
  eq_of_dist_eq_zero {u v} h :=
    PlanarVertex.ext ((connected_planarGraph R).dist_eq_zero_iff.1 (Nat.cast_eq_zero.1 h))

noncomputable instance instMeasurableSpace : MeasurableSpace (PlanarVertex R) := borel _

instance instBorelSpace : BorelSpace (PlanarVertex R) := ⟨rfl⟩

end PlanarVertex

/-- The vertices of a planar map with the graph distance and the uniform probability measure. -/
noncomputable def planarSpace {m : ℕ} (R : PlanarRotationSystem m) : MeasuredGHSpace.{0} :=
  toMeasuredGHSpace (CompactMeasuredSpace.of (PlanarVertex R) (uniformLaw (PlanarVertex R)))

/-- All faces have degree `3`. Loops and multiple edges are allowed. -/
def IsTriangulated {m : ℕ} (R : PlanarRotationSystem m) : Prop :=
  ∀ f : OrbitClass R.facePerm, R.faceDegree f = 3

/-- Rooted triangulations of the sphere with `n` vertices, for `n ≥ 3`, up to root-preserving
isomorphism. Loops and multiple edges are allowed. They have `3 (n - 2)` edges, and this number of
edges forces the number of vertices. -/
def RootedTriangulation (n : ℕ) :=
  {M : Quotient (boundaryMapSetoid (3 * (n - 2))) //
    ∃ R, Quotient.mk _ R = M ∧ IsTriangulated R.rotation}

/-- A rooted triangulation with `n` vertices has `n` vertices. -/
theorem card_vertex_of_isTriangulated {n : ℕ} (hn : 3 ≤ n)
    (R : PlanarRotationSystem (3 * (n - 2))) (hR : IsTriangulated R) :
    Nat.card (OrbitClass R.vertex) = n := by
  classical
  have hF : Nat.card (OrbitClass R.facePerm) * 3 = 2 * (3 * (n - 2)) := by
    have h := Nat.card_sigma (β := fun f : OrbitClass R.facePerm =>
      {d // orbit R.facePerm d = f})
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv (orbit R.facePerm)), Nat.card_fin] at h
    have h' : ∑ f : OrbitClass R.facePerm, Nat.card {d // orbit R.facePerm d = f} =
        Nat.card (OrbitClass R.facePerm) * 3 := by
      refine (Finset.sum_congr rfl fun f _ => hR f).trans ?_
      simp [Nat.card_eq_fintype_card]
    exact (h.trans h').symm
  have h := R.genus_zero
  change _ + Nat.card (OrbitClass R.facePerm) = _ at h
  omega

instance RootedTriangulation.instFinite (n : ℕ) : Finite (RootedTriangulation n) := by
  have h₁ : Finite (PlanarRotationSystem (3 * (n - 2))) :=
    Finite.of_injective (fun R => (R.edge, R.vertex)) fun R S h => by
      cases R
      cases S
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl
  have h₂ : Finite (RawBoundaryMap (3 * (n - 2))) :=
    Finite.of_injective (fun R => (R.rotation, R.rootDart)) fun R S h => by
      cases R
      cases S
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl
  exact Subtype.finite

instance RootedTriangulation.instMeasurableSpace (n : ℕ) :
    MeasurableSpace (RootedTriangulation n) := ⊤

private theorem sameCycle_map {D : Type*} {f g : Equiv.Perm D} (e : D ≃ D)
    (h : ∀ d, e (f d) = g (e d)) {a b : D} (hab : f.SameCycle a b) : g.SameCycle (e a) (e b) := by
  obtain ⟨i, rfl⟩ := hab
  refine ⟨i, ?_⟩
  have hc : ∀ i : ℤ, (g ^ i) (e a) = e ((f ^ i) a) := by
    have : g = e.permCongr f := by
      ext d
      simp [h]
    intro i
    rw [this, ← Equiv.permCongrHom_coe, ← map_zpow]
    simp
  exact hc i

private def orbitCongr {D : Type*} {f g : Equiv.Perm D} (e : D ≃ D) (h : ∀ d, e (f d) = g (e d)) :
    OrbitClass f ≃ OrbitClass g :=
  Quotient.congr e fun a b => ⟨sameCycle_map e h, fun hab => by
    have hab' := sameCycle_map e.symm (f := g) (g := f) (fun d => e.injective (by simp [h])) hab
    rwa [e.symm_apply_apply, e.symm_apply_apply] at hab'⟩

private theorem dist_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected)
    (hH : H.Connected) (f : G ≃g H) (u v : V) : H.dist (f u) (f v) = G.dist u v := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  obtain ⟨q, hq⟩ := hH.exists_walk_length_eq_dist (f u) (f v)
  refine le_antisymm ?_ ?_
  · simpa [hp] using H.dist_le (p.map f.toHom)
  · simpa [hq] using G.dist_le (q.map f.symm.toHom)

/-- The measured metric space of a rooted map does not depend on the names of the darts. -/
theorem planarSpace_congr {m : ℕ} (R S : RawBoundaryMap m) (h : RawBoundaryMapIso R S) :
    planarSpace R.rotation = planarSpace S.rotation := by
  obtain ⟨e, hedge, hvertex, -⟩ := rawBoundaryMapIso_iff.1 h
  let E : OrbitClass R.rotation.vertex ≃ OrbitClass S.rotation.vertex := orbitCongr e hvertex
  have hE : ∀ d, E (orbit R.rotation.vertex d) = orbit S.rotation.vertex (e d) := fun _ => rfl
  have hrel : ∀ v w, (∃ d, orbit S.rotation.vertex d = E v ∧
      orbit S.rotation.vertex (S.rotation.edge d) = E w) ↔
      ∃ d, orbit R.rotation.vertex d = v ∧ orbit R.rotation.vertex (R.rotation.edge d) = w := by
    intro v w
    constructor
    · rintro ⟨d, hv, hw⟩
      refine ⟨e.symm d, E.injective ?_, E.injective ?_⟩
      · rw [hE, e.apply_symm_apply, hv]
      · rw [hE, hedge, e.apply_symm_apply, hw]
    · rintro ⟨d, rfl, rfl⟩
      exact ⟨e d, hE d, by rw [hE, hedge]⟩
  have hadj : ∀ {v w}, (planarGraph S.rotation).Adj (E v) (E w) ↔
      (planarGraph R.rotation).Adj v w := by
    intro v w
    simp only [planarGraph, SimpleGraph.fromRel_adj, hrel, ne_eq, E.injective.eq_iff]
  let F : planarGraph R.rotation ≃g planarGraph S.rotation := ⟨E, hadj⟩
  let iso : PlanarVertex R.rotation ≃ᵢ PlanarVertex S.rotation :=
    { toFun := fun v => ⟨E v.vertex⟩
      invFun := fun v => ⟨E.symm v.vertex⟩
      left_inv := fun v => PlanarVertex.ext (E.symm_apply_apply _)
      right_inv := fun v => PlanarVertex.ext (E.apply_symm_apply _)
      isometry_toFun := Isometry.of_dist_eq fun u v => congrArg (Nat.cast (R := ℝ))
        (dist_iso (connected_planarGraph R.rotation) (connected_planarGraph S.rotation) F
          u.vertex v.vertex) }
  rw [planarSpace, planarSpace, MeasuredGHSpace.toMeasuredGHSpace_eq_iff]
  exact ⟨iso, congrArg Subtype.val
    (uniformLaw_map_equiv iso.toEquiv iso.continuous.measurable)⟩

/-- The measured metric space of a rooted triangulation. The root is forgotten. -/
noncomputable def triangulationSpace {n : ℕ} (M : RootedTriangulation n) : MeasuredGHSpace.{0} :=
  Quotient.lift (fun R : RawBoundaryMap (3 * (n - 2)) => planarSpace R.rotation)
    planarSpace_congr M.1

/-- A rooted planar map with a distinguished vertex. -/
structure RawPointedPlanarMap (m : ℕ) extends RawBoundaryMap m where
  /-- The distinguished vertex. -/
  point : OrbitClass rotation.vertex

/-- Renamings of the darts that preserve the map, the root and the distinguished vertex. -/
def RawPointedPlanarMap.Iso {m : ℕ} (R S : RawPointedPlanarMap m) : Prop :=
  ∃ e : Fin (2 * m) ≃ Fin (2 * m), (∀ d, e (R.rotation.edge d) = S.rotation.edge (e d)) ∧
    (∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)) ∧ e R.rootDart = S.rootDart ∧
    ∀ d, orbit R.rotation.vertex d = R.point ↔ orbit S.rotation.vertex (e d) = S.point

/-- The two ends of the root edge are at different distances from the distinguished vertex. -/
def RawPointedPlanarMap.RootNotFlat {m : ℕ} (R : RawPointedPlanarMap m) : Prop :=
  (planarGraph R.rotation).dist (orbit R.rotation.vertex R.rootDart) R.point ≠
    (planarGraph R.rotation).dist (orbit R.rotation.vertex (R.rotation.edge R.rootDart)) R.point

/-- The number of edges whose ends are at different distances from the distinguished vertex. Such an
edge has exactly one dart that goes towards it. -/
noncomputable def RawPointedPlanarMap.nonFlatEdges {m : ℕ} (R : RawPointedPlanarMap m) : ℕ :=
  Nat.card {d //
    (planarGraph R.rotation).dist (orbit R.rotation.vertex (R.rotation.edge d)) R.point <
    (planarGraph R.rotation).dist (orbit R.rotation.vertex d) R.point}

end BrownianMap
