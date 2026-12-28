/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.CodingDefs
public import BrownianMap.Triangulations.RecordFacts
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxWhite
import all BGW.RandomMaps.LabelledMobileAuxContour

/-!
# The syntax tree of a mobile

The marks of a mobile with the local constraints of a subdivided triangulation are determined by
the root, and such a mobile is the reading of exactly one syntax tree.
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps

namespace BrownianMap.TriCoding

noncomputable section

/-! ## Rightmost leaves of addresses -/

private theorem projected_of_fringe {t s : PlaneTree} {a : List ℕ} (h : t.fringe? a = some s) :
    projectedAddress t a = a ++ rightmostLeafAddress s := by
  simp [projectedAddress, h]

private theorem projected_last {t s : PlaneTree} {a : List ℕ} {ts : List PlaneTree}
    (h : t.fringe? a = some (node (ts ++ [s]))) :
    projectedAddress t (a ++ [ts.length]) = projectedAddress t a := by
  have hc : t.fringe? (a ++ [ts.length]) = some s := by
    simpa using fringe_child h ts.length (by simp)
  rw [projected_of_fringe hc, projected_of_fringe h, rightmostLeafAddress_node]
  simp

/-- The parent of the rightmost leaf has it as its last child. -/
private theorem length_of_rightmost (s : PlaneTree) : ∀ (r : List ℕ) (k : ℕ)
    (ts : List PlaneTree), rightmostLeafAddress s = r ++ [k] → s.fringe? r = some (node ts) →
      ts.length = k + 1 := by
  induction s with
  | node ss ih =>
    intro r k ts hr hf
    cases ss using List.reverseRecOn with
    | nil =>
      have h0 : rightmostLeafAddress (node []) = [] := rfl
      rw [h0] at hr
      simp at hr
    | append_singleton ss s =>
      rw [rightmostLeafAddress_node] at hr
      cases r with
      | nil =>
        rw [fringe?_nil, Option.some.injEq, node_inj] at hf
        rw [List.nil_append, List.cons.injEq] at hr
        rw [← hf, ← hr.1]
        simp
      | cons x r =>
        rw [List.cons_append, List.cons.injEq] at hr
        rw [← hr.1, fringe?_node_cons] at hf
        exact ih s (by simp) r k ts hr.2 (by simpa using hf)

/-- A leaf that is not a last child is the rightmost leaf of no other vertex. -/
private theorem eq_of_projected {t : PlaneTree} {a b : List ℕ} {ts : List PlaneTree} {j : ℕ}
    (ha : t.fringe? a = some (node ts)) (hj : j + 1 < ts.length)
    (hl : t.fringe? (a ++ [j]) = some (node [])) (hb : t.IsVertex b)
    (h : projectedAddress t b = projectedAddress t (a ++ [j])) : b = a ++ [j] := by
  obtain ⟨s, hs⟩ := hb
  have h0 : rightmostLeafAddress (node []) = [] := rfl
  rw [projected_of_fringe hs, projected_of_fringe hl, h0, List.append_nil] at h
  rcases List.eq_nil_or_concat (rightmostLeafAddress s) with hr | ⟨r, k, hr⟩
  · rwa [hr, List.append_nil] at h
  · rw [List.concat_eq_append] at hr
    rw [hr, ← List.append_assoc] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    have hk : k = j := by simpa using h2
    rw [← h1, fringe?_append, hs, Option.bind_some] at ha
    have := length_of_rightmost s r k ts hr ha
    omega

/-! ## Marks and labels at addresses -/

/-- The mark of the white vertex at the end of the last-child chain of an address. -/
private def mark (L : Mobile) (P : White L → Prop) (a : List ℕ) : Prop :=
  ∃ w : White L, w.1.1 = projectedAddress L.tree a ∧ P w

private theorem mark_iff {L : Mobile} {P : White L → Prop} (w : White L) {a : List ℕ}
    (h : w.1.1 = projectedAddress L.tree a) : mark L P a ↔ P w := by
  constructor
  · rintro ⟨v, hv, hP⟩
    have hvw : v = w := Subtype.ext (Subtype.ext (hv.trans h.symm))
    rwa [← hvw]
  · exact fun hP => ⟨w, h, hP⟩

private theorem mark_congr {L : Mobile} {P : White L → Prop} {a b : List ℕ}
    (h : projectedAddress L.tree a = projectedAddress L.tree b) : mark L P a ↔ mark L P b := by
  unfold mark
  rw [h]

private theorem leaf_projected {L : Mobile} (w : White L) :
    w.1.1 = projectedAddress L.tree w.1.1 := by
  have h : L.tree.fringe? w.1.1 = some leaf := w.2
  have h0 : rightmostLeafAddress leaf = [] := rfl
  rw [projected_of_fringe h, h0, List.append_nil]

private theorem white_val (L : Mobile) (i : ℕ) (hi : i < L.tree.size) :
    (white L i).1.1 = projectedAddress L.tree (L.tree.dfsEquiv ⟨i, hi⟩).1 := by
  rw [projected_of_fringe (fringe_subtree _)]
  unfold white
  rw [dite_eq_left hi]
  rfl

private theorem height_val (L : Mobile) (i : ℕ) (hi : i < L.tree.size) :
    height L i = addressLabel L (L.tree.dfsEquiv ⟨i, hi⟩).1 := by
  rw [addressLabel_of_vertex]
  unfold height white
  rw [dite_eq_left hi]
  exact label_rightmostLeaf L (L.tree.dfsEquiv ⟨i, hi⟩)

private theorem label_projected (L : Mobile) {a : List ℕ} (ha : L.tree.IsVertex a) :
    addressLabel L (projectedAddress L.tree a) = addressLabel L a := by
  let u : L.tree.Vertex := ⟨a, ha⟩
  rw [projected_of_fringe (fringe_subtree u)]
  have h1 := addressLabel_of_vertex L
    ⟨u.1 ++ rightmostLeafAddress (subtree u), isVertex_rightmostLeaf u⟩
  exact h1.trans ((label_rightmostLeaf L u).trans (addressLabel_of_vertex L u).symm)

/-! ## The gaps around a vertex -/

private theorem steps_node (ts : List PlaneTree) (j : ℕ) (hj : j < ts.length) :
    ∃ p q x, (node ts).vertices = p ++ x :: [j] :: q ∧
      projectedAddress (node ts) x = projectedAddress (node ts) (prevAddress [] j) := by
  have first (t : PlaneTree) : ∃ l, t.vertices = [] :: l := by
    cases t with
    | node ts => exact ⟨_, vertices_node ts⟩
  cases j with
  | zero =>
    obtain ⟨t, r, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hj)
    obtain ⟨l, hl⟩ := first t
    refine ⟨[], ?_, [], ?_, rfl⟩
    rotate_left
    · rw [vertices_node, List.mapIdx_cons, hl]
      simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append]
      rfl
  | succ k =>
    have hk : k < ts.length := by omega
    obtain ⟨l, hl⟩ := first ts[k + 1]
    obtain ⟨m, hm⟩ := List.getLast?_eq_some_iff.mp (vertices_last_rightmostLeaf ts[k])
    have hs : ts = ts.take k ++ ts[k] :: ts[k + 1] :: ts.drop (k + 2) := by
      rw [List.getElem_cons_drop, List.getElem_cons_drop, List.take_append_drop]
    have hlen : (ts.take k).length = k := by simp; omega
    have hf : (node ts).fringe? [k] = some ts[k] := fringe_child (a := []) rfl k hk
    refine ⟨[] :: (((ts.take k).mapIdx (fun i t => t.vertices.map (fun u => i :: u))).flatten ++
      m.map (k :: ·)), ?_, k :: rightmostLeafAddress ts[k], ?_, ?_⟩
    rotate_left
    · conv_lhs => rw [hs]
      rw [vertices_node, List.mapIdx_append, List.mapIdx_cons, List.mapIdx_cons, hlen]
      simp only [Nat.zero_add, hl, hm, Nat.add_comm 1 k, List.map_cons, List.map_append,
        List.map_nil, List.flatten_append, List.flatten_cons, List.cons_append,
        List.append_assoc, List.nil_append]
      rfl
    · have hx : (node ts).fringe? (k :: rightmostLeafAddress ts[k]) = some leaf := by
        rw [← List.singleton_append, fringe?_append, hf, Option.bind_some,
          fringe_rightmostLeafAddress]
      have h0 : rightmostLeafAddress leaf = [] := rfl
      change _ = projectedAddress (node ts) [k]
      rw [projected_of_fringe hx, projected_of_fringe hf, h0]
      simp

private theorem projected_append {t s : PlaneTree} {a : List ℕ} (h : t.fringe? a = some s)
    (b : List ℕ) : projectedAddress t (a ++ b) = a ++ projectedAddress s b := by
  simp [projectedAddress, fringe?_append, h]

/-- The gap before the child `j` of `a`. -/
private theorem gap (L : Mobile) {a : List ℕ} {ts : List PlaneTree}
    (ha : L.tree.fringe? a = some (node ts)) (j : ℕ) (hj : j < ts.length) :
    ∃ (i : Fin (period L)) (h : i.1 + 1 < L.tree.size),
      (L.tree.dfsEquiv ⟨i.1 + 1, h⟩).1 = a ++ [j] ∧
      (white L i).1.1 = projectedAddress L.tree (prevAddress a j) := by
  obtain ⟨p, q, x, hv, hx⟩ := steps_node ts j hj
  let u : L.tree.Vertex := ⟨a, ⟨_, ha⟩⟩
  let n := L.tree.dfsEquiv.symm u
  have hn : L.tree.vertices[n.1]? = some a := by
    rw [getElem?_vertices_dfsEquiv, Equiv.apply_symm_apply]
  obtain ⟨rest, hrest⟩ := vertices_fringe_prefix hn ha
  let p' := L.tree.vertices.take n.1 ++ p.map (a ++ ·)
  have hall : L.tree.vertices =
      p' ++ (a ++ x) :: (a ++ [j]) :: (q.map (a ++ ·) ++ rest) := by
    rw [← List.take_append_drop n.1 L.tree.vertices, ← hrest, hv]
    simp [p']
  have hsize : p'.length + 1 < L.tree.size := by
    rw [← length_vertices, hall]
    simp
  have h0 : L.tree.vertices[p'.length]? = some (a ++ x) := by
    rw [hall]
    simp
  have h1 : L.tree.vertices[p'.length + 1]? = some (a ++ [j]) := by
    rw [hall, List.getElem?_append_right (by omega)]
    simp
  refine ⟨⟨p'.length, by unfold period; omega⟩, hsize, ?_, ?_⟩
  · exact Option.some.inj ((getElem?_vertices_dfsEquiv L.tree ⟨_, hsize⟩).symm.trans h1)
  · have hlt : p'.length < L.tree.size := by omega
    have he : (L.tree.dfsEquiv ⟨p'.length, hlt⟩).1 = a ++ x :=
      Option.some.inj ((getElem?_vertices_dfsEquiv L.tree ⟨_, hlt⟩).symm.trans h0)
    rw [white_val L _ hlt, he, projected_append ha, hx, ← projected_append ha]
    cases j <;> simp [prevAddress]

private theorem child_of_owner {L : Mobile} {a : List ℕ} {ts : List PlaneTree}
    (ha : L.tree.fringe? a = some (node ts)) {i : Fin (period L)} (hi : i.1 + 1 < L.tree.size)
    (h : owner L i = a) : ∃ j < ts.length, (L.tree.dfsEquiv ⟨i.1 + 1, hi⟩).1 = a ++ [j] := by
  let w := L.tree.dfsEquiv ⟨i.1 + 1, hi⟩
  have hne : w.1 ≠ [] := by
    intro h0
    have := L.tree.dfsEquiv.injective (Subtype.ext (h0.trans (dfsEquiv_zero_val L.tree).symm))
    simp at this
  have hw : w.1 = a ++ [w.1.getLast hne] := by
    have hd : w.1.dropLast = a := h
    conv_lhs => rw [← List.dropLast_append_getLast hne, hd]
  refine ⟨w.1.getLast hne, ?_, hw⟩
  have hv : L.tree.IsVertex (a ++ [w.1.getLast hne]) := hw ▸ w.2
  simpa using (isVertex_append_singleton_iff ha _).mp hv

/-! ## The local rules -/

section Rules

variable {N : ℕ} {L : Mobile} {P : White L → Prop}

private theorem kids (h : Profile N L P) {a : List ℕ} {ts : List PlaneTree}
    (ha : L.tree.fringe? a = some (node ts)) :
    ts = [] ∨ (∃ t₀ t₁, ts = [t₀, t₁]) ∨ ∃ t₀ t₁ t₂, ts = [t₀, t₁, t₂] := by
  by_cases h0 : ts = []
  · exact Or.inl h0
  right
  have hd := outdegree_of_fringe ha ⟨_, ha⟩
  have hpos := List.length_pos_of_ne_nil h0
  rcases h.faces ⟨⟨a, ⟨_, ha⟩⟩, by omega⟩ with h2 | h3
  · exact Or.inl (List.length_eq_two.mp (hd.symm.trans h2.1))
  · exact Or.inr (List.length_eq_three.mp (hd.symm.trans h3.1))

private theorem mark_two (h : Profile N L P) {a : List ℕ} {t₀ t₁ : PlaneTree}
    (ha : L.tree.fringe? a = some (node [t₀, t₁])) : mark L P (a ++ [0]) ↔ ¬ mark L P a := by
  obtain ⟨i₀, h₀, e₀, p₀⟩ := gap L ha 0 (by simp)
  obtain ⟨i₁, h₁, e₁, p₁⟩ := gap L ha 1 (by simp)
  have o₀ : owner L i₀ = a := by unfold owner; rw [e₀]; simp
  have o₁ : owner L i₁ = a := by unfold owner; rw [e₁]; simp
  have m₀ : mark L P a ↔ P (white L i₀) := mark_iff _ p₀
  have m₁ : mark L P (a ++ [0]) ↔ P (white L i₁) := mark_iff _ p₁
  have hd := outdegree_of_fringe ha ⟨_, ha⟩
  rw [List.length_cons, List.length_singleton] at hd
  rcases h.faces ⟨⟨a, ⟨_, ha⟩⟩, by omega⟩ with ⟨-, u, ⟨ou, pu⟩, hu⟩ | h3
  · rw [m₀, m₁]
    constructor
    · intro h1 h0
      have he : i₀ = i₁ := (hu i₀ ⟨o₀, h0⟩).trans (hu i₁ ⟨o₁, h1⟩).symm
      subst he
      simp [e₀] at e₁
    · intro h0
      have hs : u.1 + 1 < L.tree.size := by have := u.2; unfold period at this; omega
      obtain ⟨j, hj, ej⟩ := child_of_owner ha hs ou
      have key (i : Fin (period L)) (hi : i.1 + 1 < L.tree.size)
          (e : (L.tree.dfsEquiv ⟨i.1 + 1, hi⟩).1 = a ++ [j]) : u = i := by
        have := L.tree.dfsEquiv.injective (Subtype.ext (ej.trans e.symm))
        exact Fin.ext (by simpa using this)
      have hj' : j = 0 ∨ j = 1 := by simp at hj; omega
      rcases hj' with rfl | rfl
      · exact absurd (key i₀ h₀ e₀ ▸ pu) h0
      · exact key i₁ h₁ e₁ ▸ pu
  · exact absurd (hd.symm.trans h3.1) (by decide)

private theorem mark_three (h : Profile N L P) {a : List ℕ} {t₀ t₁ t₂ : PlaneTree}
    (ha : L.tree.fringe? a = some (node [t₀, t₁, t₂])) (j : ℕ) (hj : j < 3) :
    mark L P (prevAddress a j) := by
  obtain ⟨i, hi, e, p⟩ := gap L ha j (by simpa using hj)
  have o : owner L i = a := by unfold owner; rw [e]; simp
  have hd := outdegree_of_fringe ha ⟨_, ha⟩
  simp only [List.length_cons, List.length_nil] at hd
  rcases h.faces ⟨⟨a, ⟨_, ha⟩⟩, by omega⟩ with h2 | h3
  · exact absurd (hd.symm.trans h2.1) (by decide)
  · exact (mark_iff _ p).mpr (h3.2 i o)

private theorem label_peak (h : Profile N L P) {a : List ℕ} {ts : List PlaneTree}
    (ha : L.tree.fringe? a = some (node ts)) (j : ℕ) (hj : j < ts.length)
    (hm : mark L P (a ++ [j])) : addressLabel L (prevAddress a j) ≤ addressLabel L (a ++ [j]) := by
  obtain ⟨i, hi, e, p⟩ := gap L ha j hj
  have hP : P (white L (i.1 + 1)) := by
    refine (mark_iff _ ?_).mp hm
    rw [white_val L _ hi, e]
  have hp := h.peak i.1 i.2 hP
  rw [height_val L _ hi, e] at hp
  have hv : L.tree.IsVertex (prevAddress a j) := by
    cases j with
    | zero => exact ⟨_, ha⟩
    | succ j => exact ⟨_, fringe_child ha j (by omega)⟩
  have hl : height L i.1 = addressLabel L (prevAddress a j) := by
    rw [← label_projected L hv, ← p]
    exact (addressLabel_of_vertex L _).symm
  rwa [hl] at hp

private theorem label_step (L : Mobile) {a : List ℕ} {ts : List PlaneTree}
    (ha : L.tree.fringe? a = some (node ts)) (j : ℕ) (hj : j < ts.length) :
    addressLabel L (prevAddress a j) - 1 ≤ addressLabel L (a ++ [j]) := by
  let u : L.tree.Vertex := ⟨a, ⟨_, ha⟩⟩
  have hd : outdegree u = ts.length := outdegree_of_fringe ha _
  have hc (k : ℕ) (hk : k < outdegree u) :
      addressLabel L (a ++ [k]) = L.label (childVertex u ⟨k, hk⟩) :=
    addressLabel_of_vertex L (childVertex u ⟨k, hk⟩)
  cases j with
  | zero =>
    rw [hc 0 (by omega)]
    exact (addressLabel_of_vertex L u).symm ▸ L.label_first u (by omega)
  | succ j =>
    change addressLabel L (a ++ [j]) - 1 ≤ _
    rw [hc (j + 1) (by omega), hc j (by omega)]
    exact L.label_step u j (by omega)

private theorem label_last (L : Mobile) {a : List ℕ} {ts : List PlaneTree} {s : PlaneTree}
    (ha : L.tree.fringe? a = some (node (ts ++ [s]))) :
    addressLabel L (a ++ [ts.length]) = addressLabel L a := by
  rw [← label_projected L ⟨_, fringe_child ha ts.length (by simp)⟩, projected_last ha,
    label_projected L ⟨_, ha⟩]

private theorem mark_nil : mark L P [] ↔ P (white L 0) := by
  refine mark_iff _ ?_
  rw [white_val L 0 L.tree.size_pos, dfsEquiv_zero_val]

/-! ## The two visits of a marked vertex -/

private theorem visit_index (h : Profile N L P) {w : White L} (hw : P w) {b : List ℕ}
    (hb : L.tree.IsVertex b) (e : w.1.1 = projectedAddress L.tree b) :
    ∃ (i : {i : Fin (period L) // white L i = w}) (hi : i.1.1 < L.tree.size),
      (L.tree.dfsEquiv ⟨i.1.1, hi⟩).1 = b := by
  let k := L.tree.dfsEquiv.symm ⟨b, hb⟩
  have hk : (L.tree.dfsEquiv ⟨k.1, k.2⟩).1 = b :=
    congrArg Subtype.val (L.tree.dfsEquiv.apply_symm_apply ⟨b, hb⟩)
  have hkw : white L k.1 = w := by
    apply Subtype.ext
    apply Subtype.ext
    rw [white_val L k.1 k.2, hk, e]
  have hlt : k.1 < period L := by
    by_contra hge
    have hlast : k.1 = L.tree.size - 1 := by have := k.2; unfold period at hge; omega
    have h0 : white L k.1 = white L 0 := by
      have hs := L.tree.size_pos
      rw [hlast]
      unfold white
      rw [dite_eq_left (by omega), dite_eq_left hs]
      exact rightmostLeafProjection_terminal L
    exact h.root (h0 ▸ hkw ▸ hw)
  exact ⟨⟨⟨k.1, hlt⟩, hkw⟩, k.2, hk⟩

/-- A marked vertex shares its rightmost leaf with another vertex. -/
private theorem exists_other (h : Profile N L P) {a : List ℕ} (hm : mark L P a) :
    ∃ b ≠ a, L.tree.IsVertex b ∧ projectedAddress L.tree b = projectedAddress L.tree a := by
  obtain ⟨w, hw, hP⟩ := hm
  obtain ⟨x, y, hxy, -⟩ := Nat.card_eq_two_iff.mp (h.twice w hP)
  have hs (i : Fin (period L)) : i.1 < L.tree.size := by
    have := i.2
    unfold period at this
    omega
  have hp (i : {i : Fin (period L) // white L i = w}) :
      projectedAddress L.tree (L.tree.dfsEquiv ⟨i.1.1, hs i.1⟩).1 = projectedAddress L.tree a := by
    rw [← white_val L _ (hs i.1), i.2, hw]
  by_cases hx : (L.tree.dfsEquiv ⟨x.1.1, hs x.1⟩).1 = a
  · refine ⟨_, ?_, (L.tree.dfsEquiv ⟨y.1.1, hs y.1⟩).2, hp y⟩
    intro hy
    have := L.tree.dfsEquiv.injective (Subtype.ext (hx.trans hy.symm))
    exact hxy (Subtype.ext (Fin.ext (by simpa using this)))
  · exact ⟨_, hx, (L.tree.dfsEquiv ⟨x.1.1, hs x.1⟩).2, hp x⟩

/-- The last child of a marked internal vertex is a leaf. -/
private theorem last_leaf (h : Profile N L P) {a : List ℕ} {ts : List PlaneTree} {s : PlaneTree}
    (ha : L.tree.fringe? a = some (node (ts ++ [s]))) (hm : mark L P a) : s = node [] := by
  have hc : L.tree.fringe? (a ++ [ts.length]) = some s := by
    simpa using fringe_child ha ts.length (by simp)
  cases s with
  | node ss =>
    cases ss using List.reverseRecOn with
    | nil => rfl
    | append_singleton ss r =>
      exfalso
      have hc' := fringe_child hc ss.length (by simp)
      have e1 := projected_last ha
      have e2 := (projected_last hc).trans e1
      obtain ⟨w, hw, hP⟩ := hm
      obtain ⟨i, hi, ei⟩ := visit_index h hP ⟨_, ha⟩ hw
      obtain ⟨j, hj, ej⟩ := visit_index h hP ⟨_, hc⟩ (hw.trans e1.symm)
      obtain ⟨k, hk, ek⟩ := visit_index h hP ⟨_, hc'⟩ (hw.trans e2.symm)
      have hij : i ≠ j := by rintro rfl; simp [ei] at ej
      have hik : i ≠ k := by rintro rfl; simp [ei] at ek
      have hjk : j ≠ k := by rintro rfl; simp [ej] at ek
      obtain ⟨x, y, -, hu⟩ := Nat.card_eq_two_iff.mp (h.twice w hP)
      have hmem (z : {i : Fin (period L) // white L i = w}) : z = x ∨ z = y := by
        have hz : z ∈ ({x, y} : Set _) := hu ▸ Set.mem_univ z
        simpa using hz
      rcases hmem i with hi | hi <;> rcases hmem j with hj | hj <;> rcases hmem k with hk | hk
      all_goals first
        | exact hij (hi.trans hj.symm)
        | exact hik (hi.trans hk.symm)
        | exact hjk (hj.trans hk.symm)

/-- The marks are determined by the root. -/
private theorem mark_unique {Q : White L → Prop} (h : Profile N L P) (h' : Profile N L Q)
    (a : List ℕ) : L.tree.IsVertex a → (mark L P a ↔ mark L Q a) := by
  induction a using List.reverseRecOn with
  | nil =>
    intro _
    rw [mark_nil, mark_nil]
    exact iff_of_false h.root h'.root
  | append_singleton a j ih =>
    intro hv
    obtain ⟨t, ht⟩ : L.tree.IsVertex a := hv.prefix
    have hj := (isVertex_append_singleton_iff ht j).mp hv
    have iha := ih ⟨_, ht⟩
    cases t with
    | node ts =>
      rw [rootDegree_node] at hj
      rcases kids h ht with rfl | ⟨t₀, t₁, rfl⟩ | ⟨t₀, t₁, t₂, rfl⟩
      · simp at hj
      · have hj' : j = 0 ∨ j = 1 := by simp at hj; omega
        rcases hj' with rfl | rfl
        · rw [mark_two h ht, mark_two h' ht, iha]
        · have e := projected_last (ts := [t₀]) ht
          exact (mark_congr e).trans (iha.trans (mark_congr e).symm)
      · have hj' : j + 1 < 3 ∨ j = 2 := by simp at hj; omega
        rcases hj' with hj' | rfl
        · exact iff_of_true (mark_three h ht (j + 1) hj') (mark_three h' ht (j + 1) hj')
        · have e := projected_last (ts := [t₀, t₁]) ht
          exact (mark_congr e).trans (iha.trans (mark_congr e).symm)

end Rules

/-! ## Records and counts along the tree -/

/-- The record of the labels below an address. -/
private def recAt (L : Mobile) (a : List ℕ) (t : PlaneTree) : Record ℤ :=
  ⟨t, t.vertices.map fun b => addressLabel L (a ++ b)⟩

private theorem recAt_leaf (L : Mobile) (a : List ℕ) :
    recAt L a (node []) = recordNode (addressLabel L a) [] := by
  simp [recAt, recordNode]

private theorem recAt_two (L : Mobile) (a : List ℕ) (t₀ t₁ : PlaneTree) :
    recAt L a (node [t₀, t₁]) =
      recordNode (addressLabel L a) [recAt L (a ++ [0]) t₀, recAt L (a ++ [1]) t₁] := by
  simp [recAt, recordNode, Function.comp_def]

private theorem recAt_three (L : Mobile) (a : List ℕ) (t₀ t₁ t₂ : PlaneTree) :
    recAt L a (node [t₀, t₁, t₂]) = recordNode (addressLabel L a)
      [recAt L (a ++ [0]) t₀, recAt L (a ++ [1]) t₁, recAt L (a ++ [2]) t₂] := by
  simp [recAt, recordNode, Function.comp_def]

/-- An unmarked leaf. -/
private def real (L : Mobile) (P : White L → Prop) (a : List ℕ) : Prop :=
  L.tree.IsLeaf a ∧ ¬ mark L P a

/-- The number of vertices with a property below an address. -/
private def tally (M : List ℕ → Prop) (a : List ℕ) (t : PlaneTree) : ℕ := by
  classical exact t.vertices.countP fun b => decide (M (a ++ b))

private theorem tally_leaf_pos {M : List ℕ → Prop} {a : List ℕ} (h : M a) :
    tally M a (node []) = 1 := by
  simp [tally, h]

private theorem tally_leaf_neg {M : List ℕ → Prop} {a : List ℕ} (h : ¬ M a) :
    tally M a (node []) = 0 := by
  simp [tally, h]

private theorem tally_two {M : List ℕ → Prop} {a : List ℕ} (h : ¬ M a) (t₀ t₁ : PlaneTree) :
    tally M a (node [t₀, t₁]) = tally M (a ++ [0]) t₀ + tally M (a ++ [1]) t₁ := by
  simp only [tally, vertices_node, List.mapIdx_cons, List.mapIdx_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.countP_cons, List.countP_append, List.countP_map,
    h, decide_false, Bool.false_eq_true, ite_false, add_zero]
  refine congrArg₂ (· + ·) ?_ ?_ <;>
    exact List.countP_congr fun b _ => by simp

private theorem tally_three {M : List ℕ → Prop} {a : List ℕ} (h : ¬ M a)
    (t₀ t₁ t₂ : PlaneTree) : tally M a (node [t₀, t₁, t₂]) =
      tally M (a ++ [0]) t₀ + (tally M (a ++ [1]) t₁ + tally M (a ++ [2]) t₂) := by
  simp only [tally, vertices_node, List.mapIdx_cons, List.mapIdx_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.countP_cons, List.countP_append, List.countP_map,
    h, decide_false, Bool.false_eq_true, ite_false, add_zero]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_) <;>
    exact List.countP_congr fun b _ => by simp

mutual
  /-- The number of ends of stems in a stem. -/
  private def stemStops : Stem → ℕ
    | .stop => 1
    | .more _ g s => branchStops g + stemStops s

  /-- The number of ends of stems in a branch. -/
  private def branchStops : Branch → ℕ
    | .tip _ s => stemStops s
    | .fork g h => branchStops g + branchStops h
end

private theorem size_closeRoot (a : OpenRoot) :
    (closeRoot a).tree.size = 1 + (a.2.map fun r => r.tree.size).sum := by
  simp [closeRoot, recordNode, Function.comp_def]

mutual
  private theorem stem_size : ∀ s : Stem,
      1 + (s.unroll.2.map fun r => r.tree.size).sum = stemStops s
    | .stop => by simp [Stem.unroll, stemStops]
    | .more a g s => by
      have h1 := branch_size g
      have h2 := stem_size s
      simp only [Stem.unroll, stemStops, List.map_append, List.sum_append]
      omega

  private theorem branch_size : ∀ g : Branch,
      (g.unroll.2.map fun r => r.tree.size).sum = branchStops g
    | .tip b s => by
      have h := stem_size s
      simp only [Branch.unroll, branchStops, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, size_closeRoot]
      omega
    | .fork g h => by
      have h1 := branch_size g
      have h2 := branch_size h
      simp only [Branch.unroll, branchStops, List.map_append, List.sum_append]
      omega
end

/-! ## Parsing -/

private theorem parse {N : ℕ} {L : Mobile} {P : White L → Prop} (h : Profile N L P)
    (t : PlaneTree) : ∀ a, L.tree.fringe? a = some t →
      (¬ mark L P a → ∃ s : Stem, recAt L a t = s.collapse (addressLabel L a) ∧
        tally (real L P) a t = stemStops s) ∧
      (mark L P a → (∃ b ts j, L.tree.fringe? b = some (node ts) ∧ j + 1 < ts.length ∧
          a = b ++ [j]) →
        ∃ g : Branch, recAt L a t = g.collapse (addressLabel L a) ∧
          tally (real L P) a t = branchStops g) := by
  induction t with
  | node ts ih =>
    intro a ha
    have inner (hts : ts ≠ []) : ¬ real L P a := by
      rintro ⟨hl, -⟩
      have hl' : L.tree.fringe? a = some (node []) := hl
      rw [ha, Option.some.injEq, node_inj] at hl'
      exact hts hl'
    have ends {b : List ℕ} (hb : mark L P b) : ¬ real L P b := fun hr => hr.2 hb
    rcases kids h ha with rfl | ⟨t₀, t₁, rfl⟩ | ⟨t₀, t₁, t₂, rfl⟩
    · refine ⟨fun hm => ⟨.stop, ?_, ?_⟩, ?_⟩
      · rw [recAt_leaf, Stem.collapse]
      · exact tally_leaf_pos ⟨ha, hm⟩
      · rintro hm ⟨b, ts, j, hb, hj, rfl⟩
        obtain ⟨c, hne, hc, he⟩ := exists_other h hm
        exact absurd (eq_of_projected hb hj ha hc he) hne
    · have h0 : L.tree.fringe? (a ++ [0]) = some t₀ := fringe_child ha 0 (by simp)
      have h1 : L.tree.fringe? (a ++ [1]) = some t₁ := fringe_child ha 1 (by simp)
      have m0 := mark_two h ha
      have m1 : mark L P (a ++ [1]) ↔ mark L P a := mark_congr (projected_last (ts := [t₀]) ha)
      have l1 : addressLabel L (a ++ [1]) = addressLabel L a := label_last L (ts := [t₀]) ha
      have s0 : addressLabel L a - 1 ≤ addressLabel L (a ++ [0]) := label_step L ha 0 (by simp)
      have s1 : addressLabel L (a ++ [0]) - 1 ≤ addressLabel L (a ++ [1]) :=
        label_step L ha 1 (by simp)
      constructor
      · intro hm
        obtain ⟨g, hg, cg⟩ := (ih t₀ (by simp) _ h0).2 (m0.mpr hm) ⟨a, _, 0, ha, by simp, rfl⟩
        obtain ⟨s, hs, cs⟩ := (ih t₁ (by simp) _ h1).1 (fun hx => hm (m1.mp hx))
        have p0 : addressLabel L a ≤ addressLabel L (a ++ [0]) :=
          label_peak h ha 0 (by simp) (m0.mpr hm)
        have hc : tally (real L P) a (node [t₀, t₁]) = branchStops g + stemStops s := by
          rw [tally_two (inner (by simp)), cg, cs]
        have hl : addressLabel L (a ++ [0]) = addressLabel L a ∨
            addressLabel L (a ++ [0]) = addressLabel L a + 1 := by omega
        rcases hl with hl | hl
        · refine ⟨.more false g s, ?_, hc⟩
          rw [recAt_two, hg, hs, hl, l1, Stem.collapse]
          simp
        · refine ⟨.more true g s, ?_, hc⟩
          rw [recAt_two, hg, hs, hl, l1, Stem.collapse]
          simp
      · intro hm _
        have ht : t₁ = node [] := last_leaf h (ts := [t₀]) ha hm
        obtain ⟨s, hs, cs⟩ := (ih t₀ (by simp) _ h0).1 (fun hx => m0.mp hx hm)
        have p1 : addressLabel L (a ++ [0]) ≤ addressLabel L (a ++ [1]) :=
          label_peak h ha 1 (by simp) (m1.mpr hm)
        have hc : tally (real L P) a (node [t₀, t₁]) = stemStops s := by
          rw [tally_two (inner (by simp)), cs, ht, tally_leaf_neg (ends (m1.mpr hm)), add_zero]
        have hl : addressLabel L (a ++ [0]) = addressLabel L a ∨
            addressLabel L (a ++ [0]) = addressLabel L a - 1 := by omega
        rcases hl with hl | hl
        · refine ⟨.tip false s, ?_, hc⟩
          rw [recAt_two, hs, ht, recAt_leaf, hl, l1, Branch.collapse]
          simp
        · refine ⟨.tip true s, ?_, hc⟩
          rw [recAt_two, hs, ht, recAt_leaf, hl, l1, Branch.collapse]
          simp
    · have h0 : L.tree.fringe? (a ++ [0]) = some t₀ := fringe_child ha 0 (by simp)
      have h1 : L.tree.fringe? (a ++ [1]) = some t₁ := fringe_child ha 1 (by simp)
      have hm : mark L P a := mark_three h ha 0 (by omega)
      have m0 : mark L P (a ++ [0]) := mark_three h ha 1 (by omega)
      have m1 : mark L P (a ++ [1]) := mark_three h ha 2 (by omega)
      have m2 : mark L P (a ++ [2]) := (mark_congr (projected_last (ts := [t₀, t₁]) ha)).mpr hm
      have l2 : addressLabel L (a ++ [2]) = addressLabel L a := label_last L (ts := [t₀, t₁]) ha
      have p0 : addressLabel L a ≤ addressLabel L (a ++ [0]) := label_peak h ha 0 (by simp) m0
      have p1 : addressLabel L (a ++ [0]) ≤ addressLabel L (a ++ [1]) :=
        label_peak h ha 1 (by simp) m1
      have p2 : addressLabel L (a ++ [1]) ≤ addressLabel L (a ++ [2]) :=
        label_peak h ha 2 (by simp) m2
      have l0 : addressLabel L (a ++ [0]) = addressLabel L a := by omega
      have l1 : addressLabel L (a ++ [1]) = addressLabel L a := by omega
      refine ⟨fun hx => absurd hm hx, fun _ _ => ?_⟩
      have ht : t₂ = node [] := last_leaf h (ts := [t₀, t₁]) ha hm
      obtain ⟨g, hg, cg⟩ := (ih t₀ (by simp) _ h0).2 m0 ⟨a, _, 0, ha, by simp, rfl⟩
      obtain ⟨g', hg', cg'⟩ := (ih t₁ (by simp) _ h1).2 m1 ⟨a, _, 1, ha, by simp, rfl⟩
      refine ⟨.fork g g', ?_, ?_⟩
      · rw [recAt_three, hg, hg', ht, recAt_leaf, l0, l1, l2, Branch.collapse]
      · rw [tally_three (inner (by simp)), cg, cg', ht, tally_leaf_neg (ends m2), add_zero]
        rfl

private theorem tally_eq_card (L : Mobile) (P : White L → Prop) :
    tally (real L P) [] L.tree = Nat.card {u // ¬ P u} := by
  classical
  let E : {u // ¬ P u} ≃ {a // a ∈ L.tree.vertices.toFinset.filter (real L P)} :=
    { toFun := fun u => ⟨u.1.1.1, Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr ((mem_vertices_iff _ _).mpr u.1.1.2),
          u.1.2, fun hm => u.2 ((mark_iff u.1 (leaf_projected u.1)).mp hm)⟩⟩
      invFun := fun a =>
        have ha := Finset.mem_filter.mp a.2
        ⟨⟨⟨a.1, (mem_vertices_iff _ _).mp (List.mem_toFinset.mp ha.1)⟩, ha.2.1⟩,
          fun hP => ha.2.2 ((mark_iff _ (leaf_projected _)).mpr hP)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_coe,
    (nodup_vertices L.tree).card_eq_countP]
  simp [tally]

private theorem recAt_root (L : Mobile) : recAt L [] L.tree = labels L := by
  unfold recAt labels
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hs : i < L.tree.size := by simpa using hj
    rw [List.getElem_map, List.getElem_ofFn, List.nil_append,
      ← dfsEquiv_apply_val L.tree ⟨i, hs⟩, addressLabel_of_vertex]

/-! ## Uniqueness of the syntax tree -/

mutual
  private theorem stem_full : ∀ (s : Stem) (z : ℤ), RecordWF (s.collapse z)
    | .stop, z => recordNode_wf z [] (by simp)
    | .more a g s, z => by
      rw [Stem.collapse]
      exact recordNode_wf z _ (by simp [branch_full g, stem_full s])

  private theorem branch_full : ∀ (g : Branch) (z : ℤ), RecordWF (g.collapse z)
    | .tip b s, z => by
      rw [Branch.collapse]
      exact recordNode_wf z _ (by simp [stem_full s, recordNode_wf z [] (by simp)])
    | .fork g h, z => by
      rw [Branch.collapse]
      exact recordNode_wf z _
        (by simp [branch_full g, branch_full h, recordNode_wf z [] (by simp)])
end

private theorem forest_inj : ∀ rs ss : List (Record ℤ), (∀ r ∈ rs, RecordWF r) →
    (∀ r ∈ ss, RecordWF r) → rs.map Record.tree = ss.map Record.tree →
      rs.flatMap Record.data = ss.flatMap Record.data → rs = ss
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | r :: rs, s :: ss, hr, hs, ht, hd => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at ht
    rw [List.flatMap_cons, List.flatMap_cons] at hd
    have hl : r.data.length = s.data.length := by
      have h1 : r.data.length = r.tree.size := hr r (by simp)
      have h2 : s.data.length = s.tree.size := hs s (by simp)
      rw [h1, h2, ht.1]
    obtain ⟨h1, h2⟩ := List.append_inj hd hl
    have he : r = s := by
      cases r
      cases s
      exact congrArg₂ Record.mk ht.1 h1
    rw [he, forest_inj rs ss (fun q hq => hr q (by simp [hq])) (fun q hq => hs q (by simp [hq]))
      ht.2 h2]

private theorem recordNode_inj {x y : ℤ} {rs ss : List (Record ℤ)} (hr : ∀ r ∈ rs, RecordWF r)
    (hs : ∀ r ∈ ss, RecordWF r) (h : recordNode x rs = recordNode y ss) : rs = ss := by
  have ht := congrArg Record.tree h
  have hd := congrArg Record.data h
  exact forest_inj rs ss hr hs (node_inj.mp ht) (List.cons.inj hd).2

private theorem branch_head (g : Branch) (z : ℤ) : (g.collapse z).data.head? = some z := by
  cases g <;> rfl

private theorem stem_head (s : Stem) (z : ℤ) : (s.collapse z).data.head? = some z := by
  cases s <;> rfl

mutual
  private theorem stem_inj : ∀ (s s' : Stem) (z : ℤ), s.collapse z = s'.collapse z → s = s'
    | .stop, .stop, _, _ => rfl
    | .stop, .more b g' s', z, h => by
      rw [Stem.collapse, Stem.collapse] at h
      have := recordNode_inj (by simp) (by simp [branch_full, stem_full]) h
      simp at this
    | .more a g s, .stop, z, h => by
      rw [Stem.collapse, Stem.collapse] at h
      have := recordNode_inj (by simp [branch_full, stem_full]) (by simp) h
      simp at this
    | .more a g s, .more b g' s', z, h => by
      rw [Stem.collapse, Stem.collapse] at h
      have h' := recordNode_inj (by simp [branch_full, stem_full])
        (by simp [branch_full, stem_full]) h
      rw [List.cons.injEq, List.cons.injEq] at h'
      obtain ⟨hg, hs, -⟩ := h'
      have hz := congrArg (fun r => r.data.head?) hg
      simp only [branch_head, Option.some.injEq] at hz
      have hab : a = b := by
        cases a <;> cases b <;> first | rfl | simp at hz
      subst hab
      rw [branch_inj g g' _ hg, stem_inj s s' z hs]

  private theorem branch_inj : ∀ (g g' : Branch) (z : ℤ), g.collapse z = g'.collapse z → g = g'
    | .tip a s, .tip b s', z, h => by
      rw [Branch.collapse, Branch.collapse] at h
      have h' := recordNode_inj (by simp [stem_full, recordNode_wf])
        (by simp [stem_full, recordNode_wf]) h
      rw [List.cons.injEq] at h'
      have hs := h'.1
      have hz := congrArg (fun r => r.data.head?) hs
      simp only [stem_head, Option.some.injEq] at hz
      have hab : a = b := by
        cases a <;> cases b <;> first | rfl | (simp at hz; done) | (simp at hz; omega)
      subst hab
      rw [stem_inj s s' _ hs]
    | .tip a s, .fork g' h', z, h => by
      rw [Branch.collapse, Branch.collapse] at h
      have := recordNode_inj (by simp [stem_full, recordNode_wf])
        (by simp [branch_full, recordNode_wf]) h
      simp at this
    | .fork g k, .tip b s', z, h => by
      rw [Branch.collapse, Branch.collapse] at h
      have := recordNode_inj (by simp [branch_full, recordNode_wf])
        (by simp [stem_full, recordNode_wf]) h
      simp at this
    | .fork g k, .fork g' k', z, h => by
      rw [Branch.collapse, Branch.collapse] at h
      have h' := recordNode_inj (by simp [branch_full, recordNode_wf])
        (by simp [branch_full, recordNode_wf]) h
      rw [List.cons.injEq, List.cons.injEq] at h'
      rw [branch_inj g g' z h'.1, branch_inj k k' z h'.2.1]
end

/-! ## The theorem -/

/-- A mobile that satisfies the local constraints of a subdivided triangulation does so for only
one set of marked white vertices, and its labelled tree is the reading of exactly one syntax tree
whose decorated tree has `N` vertices. -/
theorem parseMobile {N : ℕ} (L : Mobile) (P : White L → Prop) (h : Profile N L P) :
    (∀ Q, Profile N L Q → P = Q) ∧
    ∃! s : SyntaxTree N, labels L = s.1.collapse 0 := by
  constructor
  · intro Q hQ
    funext w
    have hw := leaf_projected w
    exact propext ((mark_iff w hw).symm.trans
      ((mark_unique h hQ w.1.1 w.1.2).trans (mark_iff w hw)))
  · obtain ⟨s, hs, hc⟩ := (parse h L.tree [] (fringe?_nil _)).1
      (fun hm => h.root (mark_nil.mp hm))
    have h0 : addressLabel L [] = 0 :=
      (addressLabel_of_vertex L ⟨[], isVertex_nil L.tree⟩).trans L.label_root
    rw [recAt_root, h0] at hs
    have hN : s.plain.tree.size = N := by
      rw [Stem.plain, size_closeRoot, stem_size, ← hc, tally_eq_card, h.originals]
    refine ⟨⟨s, hN⟩, hs, ?_⟩
    rintro ⟨s', hN'⟩ hs'
    exact Subtype.ext (stem_inj s' s 0 (hs'.symm.trans hs))

end

end BrownianMap.TriCoding
