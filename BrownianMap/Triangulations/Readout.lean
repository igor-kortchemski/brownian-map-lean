/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.CodingDefs
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Logic.Equiv.Basic

/-!
# The properties of the coded triangulation

The number of non-flat edges, the root and the distances of a pointed triangulation are read from
its decorated tree, through the bipartite map obtained by adding the midpoints.
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps

namespace BrownianMap.TriCoding

noncomputable section

private lemma exists_dist_eq_one {V : Type*} {G : SimpleGraph V} (hG : G.Connected) {x y : V}
    (h : x ≠ y) : ∃ z, G.dist z y = 1 := by
  obtain ⟨p⟩ := hG.preconnected y x
  cases p with
  | nil => exact absurd rfl h
  | cons hadj q => exact ⟨_, SimpleGraph.dist_eq_one_iff_adj.2 hadj.symm⟩

/-- The original vertices of the bipartite map: the marked point and the vertices of the tree. -/
private def originalMap {N m : ℕ} {B : Bip m} {M : BV B → Prop} {L : Mobile} {b : Bool}
    {T : DecoratedTree N} (F : Frame L b B) (hp : ¬ M B.point)
    (t : Trace T L (fun u => M (F.vertex (some u)))) : Option T.tree.Vertex → {v // ¬ M v}
  | none => ⟨B.point, hp⟩
  | some u => ⟨F.vertex (some (t.embed u).1), (t.embed u).2⟩

private lemma originalMap_bijective {N m : ℕ} {B : Bip m} {M : BV B → Prop} {L : Mobile}
    {b : Bool} {T : DecoratedTree N} (F : Frame L b B) (hp : ¬ M B.point)
    (t : Trace T L (fun u => M (F.vertex (some u)))) :
    Function.Bijective (originalMap F hp t) := by
  constructor
  · rintro (_ | x) (_ | y) h
    · rfl
    · have h' : B.point = F.vertex (some (t.embed y).1) := congrArg Subtype.val h
      rw [← F.point] at h'
      exact absurd (F.vertex.injective h') (by simp)
    · have h' : F.vertex (some (t.embed x).1) = B.point := congrArg Subtype.val h
      rw [← F.point] at h'
      exact absurd (F.vertex.injective h') (by simp)
    · have h' : F.vertex (some (t.embed x).1) = F.vertex (some (t.embed y).1) :=
        congrArg Subtype.val h
      exact congrArg some
        (t.embed.injective (Subtype.ext (Option.some.inj (F.vertex.injective h'))))
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := F.vertex.surjective y
    cases z with
    | none => exact ⟨none, Subtype.ext F.point.symm⟩
    | some z =>
      obtain ⟨u, hu⟩ := t.embed.surjective ⟨z, hy⟩
      refine ⟨some u, Subtype.ext ?_⟩
      change F.vertex (some (t.embed u).1) = _
      rw [hu]

private lemma card_unmarked_desc {N m : ℕ} {B : Bip m} {M : BV B → Prop} {L : Mobile} {b : Bool}
    {T : DecoratedTree N} (F : Frame L b B)
    (t : Trace T L (fun u => M (F.vertex (some u)))) :
    Nat.card {d // desc B d ∧ ¬ M (src B d)} = N - 1 + T.groupCount := by
  rw [← t.count]
  refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (desc B)
    fun d => ¬ M (src B d)).symm.trans (F.dart.subtypeEquiv fun i => ?_).symm)
  rw [F.start i]

/-- The descending dart of the root corner is the image of the root dart, or of its opposite. -/
private lemma keep_root {k m n : ℕ} {R : RawPointedPlanarMap k} {B : Bip m} {M : BV B → Prop}
    {L : Mobile} {b : Bool} (F : Frame L b B) (hM : Good n B M) (s : Split R B M) :
    let d := if b then R.rootDart else R.rotation.edge R.rootDart
    (s.keep d).1 = (F.dart ⟨0, F.pos⟩).1 ∧
      (s.keep (R.rotation.edge d)).1 = B.rotation.edge (F.dart ⟨0, F.pos⟩).1 := by
  have hopp : (s.keep (R.rotation.edge R.rootDart)).1 = B.rotation.edge B.rootDart := by
    rw [s.direct _ (by rw [s.root]; exact hM.opposite), s.root]
  rw [F.root]
  cases b with
  | true => exact ⟨s.root, hopp⟩
  | false =>
    refine ⟨hopp, ?_⟩
    change (s.keep (R.rotation.edge (R.rotation.edge R.rootDart))).1 =
      B.rotation.edge (B.rotation.edge B.rootDart)
    rw [R.rotation.edge_involutive, B.rotation.edge_involutive, s.root]

/-- A triangulation and its decorated tree: the number of non-flat edges is `n - 2` plus the number
of groups, and the vertices other than the point are those of the tree. The root of the tree is the
end of the root edge farther from the point, the labels give the distances to the point, and the
distance between two corners is bounded by the labels along an arc of the contour. -/
theorem readout {n l : ℕ} {R : Tri n} {B : Bip l} {M : BV B → Prop}
    {L : Mobile} {b : Bool} {T : DecoratedTree (n - 1)}
    (F : Frame L b B) (hM : Good n B M) (s : Split R B M)
    (t : Trace T L (fun u => M (F.vertex (some u))))
    (hm : MetricData s) (hu : Transferred F t) :
        R.nonFlatEdges = n - 2 + T.groupCount ∧
        ∃ v : Option T.tree.Vertex ≃ OrbitClass R.rotation.vertex,
          v none = R.point ∧
          (let d := if b then R.rootDart else R.rotation.edge R.rootDart;
            orbit R.rotation.vertex d = v (some ⟨[], isVertex_nil T.tree⟩) ∧
              (planarGraph R.rotation).dist
                  (orbit R.rotation.vertex (R.rotation.edge d)) (v none) <
                (planarGraph R.rotation).dist
                  (orbit R.rotation.vertex d) (v none)) ∧
          (∀ u w, (∀ x, T.label w ≤ T.label x) →
            ((planarGraph R.rotation).dist (v (some u)) (v none) : ℤ) =
              T.label u - T.label w + 1) ∧
          ∀ (K i j : ℕ) (m : ℤ), (∀ u : T.tree.Vertex, outdegree u ≤ K) →
            i ≤ j → j ≤ 2 * (n - 2) →
            ((∀ k, i ≤ k → k ≤ j → m ≤ T.label (T.corner k)) ∨
              ∀ k ≤ 2 * (n - 2), k ≤ i ∨ j ≤ k → m ≤ T.label (T.corner k)) →
            ((planarGraph R.rotation).dist (v (some (T.corner i)))
              (v (some (T.corner j))) : ℤ) ≤
                T.label (T.corner i) + T.label (T.corner j) - 2 * m + 2 * K + 10 := by
  have hstop : stopIndex (n - 1) = 2 * (n - 2) := by unfold stopIndex; omega
  refine ⟨?_, ?_⟩
  · rw [hm.count, card_unmarked_desc F t]
    omega
  obtain ⟨e, he, hrad, hle⟩ := hm.vertices
  let v : Option T.tree.Vertex ≃ OrbitClass R.rotation.vertex :=
    (Equiv.ofBijective _ (originalMap_bijective F hM.point t)).trans e.symm
  have hev : ∀ x, e (v x) = originalMap F hM.point t x := fun x => e.apply_symm_apply _
  have hsome : ∀ u, (e (v (some u))).1 = F.vertex (some (t.embed u).1) := fun u => by
    rw [hev]; rfl
  have hnone : v none = R.point := by
    apply e.injective
    rw [hev]
    apply Subtype.ext
    obtain ⟨d, hd⟩ := Quotient.exists_rep R.point
    have hd' : orbit R.rotation.vertex d = R.point := hd
    rw [← hd', he d]
    exact ((s.point d).1 hd').symm
  refine ⟨v, hnone, ?_, ?_, ?_⟩
  · intro d
    obtain ⟨h₁, h₂⟩ := keep_root F hM s
    refine ⟨e.injective (Subtype.ext ?_), ?_⟩
    · calc (e (orbit R.rotation.vertex d)).1 = src B (s.keep d).1 := he d
        _ = src B (F.dart ⟨0, F.pos⟩).1 := congrArg (src B) h₁
        _ = F.vertex (some (white L 0)) := F.start ⟨0, F.pos⟩
        _ = F.vertex (some (t.embed ⟨[], isVertex_nil T.tree⟩).1) := by rw [t.root]
        _ = _ := (hsome _).symm
    · rw [hnone, hrad, hrad, he, he]
      have h : desc B (F.dart ⟨0, F.pos⟩).1 := (F.dart ⟨0, F.pos⟩).2
      exact (congrArg (fun x => radial B (src B x)) h₂).trans_lt
        (h.trans_eq (congrArg (fun x => radial B (src B x)) h₁).symm)
  · obtain ⟨c, hc⟩ := F.levels
    have hdist : ∀ u, ((planarGraph R.rotation).dist (v (some u)) (v none) : ℤ) =
        T.label u + c := fun u => by
      rw [hnone, hrad, hsome, hc, t.label]
    intro u w hw
    have hconn := connected_planarGraph R.rotation
    have hpos : 0 < (planarGraph R.rotation).dist (v (some w)) (v none) :=
      hconn.pos_dist_of_ne fun h => by simpa using v.injective h
    obtain ⟨z, hz⟩ := exists_dist_eq_one hconn
      (fun h => by simpa using v.injective h : v (some w) ≠ v none)
    obtain ⟨x, rfl⟩ := v.surjective z
    cases x with
    | none => simp at hz
    | some x =>
      have h₁ := hdist u
      have h₂ := hdist w
      have h₃ := hdist x
      have h₄ := hw x
      omega
  · intro K i j m hK hij hj harc
    have h := hu K i j m hK hij (hstop ▸ hj) (by unfold Arc; rw [hstop]; exact harc)
    have h' := hle (v (some (T.corner i))) (v (some (T.corner j)))
    rw [hsome, hsome] at h'
    unfold whiteDist at h
    exact (Int.ofNat_le.2 h').trans h

end

end BrownianMap.TriCoding
