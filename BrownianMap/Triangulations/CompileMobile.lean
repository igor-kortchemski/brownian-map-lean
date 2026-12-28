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
# The mobile of a syntax tree

The labelled tree obtained by collapsing a syntax tree is a mobile, and the leaves that end the
branches are its midpoints. Labels and marks are read as functions of the address.
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps

namespace BrownianMap.TriCoding

noncomputable section

/-! ## Consecutive vertices in depth-first order -/

private theorem exists_fringe_node {t : PlaneTree} (u : t.Vertex) :
    ∃ ts, t.fringe? u.1 = some (PlaneTree.node ts) := by
  cases h : subtree u with
  | node ts => exact ⟨ts, by rw [fringe_subtree, h]⟩

/-- `y` is the child number `j` of `u`; `x` is `u` if `j = 0`, and otherwise the last leaf below
the previous child. -/
private def Step (T : PlaneTree) (x y : List ℕ) : Prop :=
  ∃ u ts j, T.fringe? u = some (PlaneTree.node ts) ∧ j < ts.length ∧ y = u ++ [j] ∧
    ((j = 0 ∧ x = u) ∨ ∃ k s, j = k + 1 ∧ T.fringe? (u ++ [k]) = some s ∧
      x = (u ++ [k]) ++ rightmostLeafAddress s)

private theorem chain_step (T t : PlaneTree) :
    ∀ a, T.fringe? a = some t → (t.vertices.map (a ++ ·)).IsChain (Step T) := by
  induction t with
  | node ts ih =>
    intro a ha
    let block (i : ℕ) (s : PlaneTree) := s.vertices.map ((a ++ [i]) ++ ·)
    let blocks := [a] :: ts.mapIdx block
    have hflatten : ((PlaneTree.node ts).vertices.map (a ++ ·)) = blocks.flatten := by
      simp only [vertices_node, blocks, List.map_cons, List.append_nil, List.map_flatten,
        List.flatten_cons, List.singleton_append]
      congr 1
      apply congrArg List.flatten
      apply List.ext_getElem (by simp)
      intro i _ _
      simp only [List.getElem_map, List.getElem_mapIdx, List.map_map, block,
        Function.comp_def, List.append_assoc, List.singleton_append]
    have hhead (i : ℕ) (hi : i < ts.length) :
        (block i ts[i]).head? = some (a ++ [i]) := by
      have h (s : PlaneTree) : s.vertices.head? = some [] := by cases s; simp
      simp [block, List.head?_map, h]
    have hlast (i : ℕ) (hi : i < ts.length) :
        (block i ts[i]).getLast? = some ((a ++ [i]) ++ rightmostLeafAddress ts[i]) := by
      simp [block, List.getLast?_map, vertices_last_rightmostLeaf]
    have hne : [] ∉ blocks := by
      intro hb
      rcases List.mem_cons.mp hb with he | he
      · simp at he
      · obtain ⟨i, hi, heq⟩ := List.mem_mapIdx.mp he
        have hh := hhead i hi
        rw [heq] at hh
        simp at hh
    rw [hflatten]
    apply (List.isChain_flatten hne).mpr
    constructor
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact List.IsChain.singleton a
      · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hb
        exact ih ts[i] (List.getElem_mem hi) _ (fringe_child ha i hi)
    · apply List.isChain_iff_getElem.mpr
      intro i hi x hx y hy
      have hi' : i < ts.length := by simpa [blocks] using hi
      have hy' : y = a ++ [i] := by
        rw [show blocks[i + 1] = block i ts[i] from by
          simp only [blocks, List.getElem_cons_succ, List.getElem_mapIdx], hhead i hi'] at hy
        simpa [eq_comm] using hy
      refine ⟨a, ts, i, ha, hi', hy', ?_⟩
      cases i with
      | zero =>
        change x ∈ (some a : Option (List ℕ)) at hx
        exact Or.inl ⟨rfl, by simpa [eq_comm] using hx⟩
      | succ i =>
        have hi₀ : i < ts.length := by omega
        rw [show blocks[i + 1] = block i ts[i] from by
          simp only [blocks, List.getElem_cons_succ, List.getElem_mapIdx], hlast i hi₀] at hx
        exact Or.inr ⟨i, ts[i], rfl, fringe_child ha i hi₀, by simpa [eq_comm] using hx⟩

private theorem step_dfs (T : PlaneTree) {i : ℕ} (hi : i + 1 < T.size) :
    Step T (T.dfsEquiv ⟨i, by omega⟩).1 (T.dfsEquiv ⟨i + 1, hi⟩).1 := by
  have hc : T.vertices.IsChain (Step T) := by
    simpa using chain_step T T [] (PlaneTree.fringe?_nil T)
  exact List.isChain_iff_getElem.mp hc i (by rw [length_vertices]; exact hi)

/-- A function that agrees at a vertex and at its last child agrees at a vertex and at the last
leaf below it. -/
private theorem apply_rightmost {α : Type*} (T : PlaneTree) (f : List ℕ → α)
    (hf : ∀ u ts t, T.fringe? u = some (PlaneTree.node (ts ++ [t])) →
      f (u ++ [ts.length]) = f u) (t : PlaneTree) :
    ∀ u, T.fringe? u = some t → f (u ++ rightmostLeafAddress t) = f u := by
  induction t with
  | node ts ih =>
    intro u hu
    cases ts using List.reverseRecOn with
    | nil =>
      change f (u ++ []) = f u
      rw [List.append_nil]
    | append_singleton ts t =>
      have hfr : T.fringe? (u ++ [ts.length]) = some t := by
        rw [fringe_child hu ts.length (by simp)]
        simp
      rw [rightmostLeafAddress_node, List.append_cons, ih t (by simp) _ hfr, hf u ts t hu]

/-! ## Local rules for labels and marks -/

/-- The rules at a vertex `u` with `k` children, for a label and a mark given by addresses. -/
private def NodeOK (lab : List ℕ → ℤ) (mid : List ℕ → Prop) (u : List ℕ) (k : ℕ) : Prop :=
  k = 0 ∨
  (k = 2 ∧ lab u ≤ lab (u ++ [0]) + 1 ∧ lab (u ++ [0]) ≤ lab u + 1 ∧ lab (u ++ [1]) = lab u ∧
    (mid (u ++ [0]) ↔ ¬ mid u) ∧ (mid (u ++ [1]) ↔ mid u) ∧
    (mid (u ++ [0]) → lab u ≤ lab (u ++ [0])) ∧ (mid u → lab (u ++ [0]) ≤ lab u)) ∨
  (k = 3 ∧ lab (u ++ [0]) = lab u ∧ lab (u ++ [1]) = lab u ∧ lab (u ++ [2]) = lab u ∧
    mid u ∧ mid (u ++ [0]) ∧ mid (u ++ [1]) ∧ mid (u ++ [2]))

private def Nodes (T : PlaneTree) (lab : List ℕ → ℤ) (mid : List ℕ → Prop) : Prop :=
  ∀ u ts, T.fringe? u = some (PlaneTree.node ts) → NodeOK lab mid u ts.length

private theorem nodes_node {cs : List PlaneTree} {lab : List ℕ → ℤ} {mid : List ℕ → Prop}
    (h0 : NodeOK lab mid [] cs.length)
    (h : ∀ i (hi : i < cs.length), Nodes cs[i] (fun v => lab (i :: v)) (fun v => mid (i :: v))) :
    Nodes (PlaneTree.node cs) lab mid := by
  intro u ts hu
  cases u with
  | nil =>
    rw [PlaneTree.fringe?_nil, Option.some.injEq, PlaneTree.node_inj] at hu
    rw [← hu]
    exact h0
  | cons i v =>
    rw [PlaneTree.fringe?_node_cons] at hu
    by_cases hi : i < cs.length
    · rw [List.getElem?_eq_getElem hi, Option.bind_some] at hu
      exact h i hi v ts hu
    · rw [List.getElem?_eq_none (by omega)] at hu
      simp at hu

private theorem Nodes.lab_last {T : PlaneTree} {lab : List ℕ → ℤ} {mid : List ℕ → Prop}
    (h : Nodes T lab mid) {u : List ℕ} {t : PlaneTree} (hu : T.fringe? u = some t) :
    lab (u ++ rightmostLeafAddress t) = lab u := by
  refine apply_rightmost T lab (fun u ts t hu => ?_) t u hu
  have hk := h u _ hu
  rw [List.length_append, List.length_singleton] at hk
  rcases hk with hk | ⟨hk, -, -, h1, -⟩ | ⟨hk, -, -, h2, -⟩
  · omega
  · rwa [show ts.length = 1 by omega]
  · rwa [show ts.length = 2 by omega]

private theorem Nodes.mid_last {T : PlaneTree} {lab : List ℕ → ℤ} {mid : List ℕ → Prop}
    (h : Nodes T lab mid) {u : List ℕ} {t : PlaneTree} (hu : T.fringe? u = some t) :
    mid (u ++ rightmostLeafAddress t) = mid u := by
  refine apply_rightmost T mid (fun u ts t hu => ?_) t u hu
  have hk := h u _ hu
  rw [List.length_append, List.length_singleton] at hk
  rcases hk with hk | ⟨hk, -, -, -, -, h1, -⟩ | ⟨hk, -, -, -, h0, -, -, h2⟩
  · omega
  · rw [show ts.length = 1 by omega]
    exact propext h1
  · rw [show ts.length = 2 by omega]
    exact propext ⟨fun _ => h0, fun _ => h2⟩

private theorem step_val {T : PlaneTree} {lab : List ℕ → ℤ} {mid : List ℕ → Prop}
    (h : Nodes T lab mid) {i : ℕ} (hi : i + 1 < T.size) :
    ∃ u ts j, T.fringe? u = some (PlaneTree.node ts) ∧ j < ts.length ∧
      (T.dfsEquiv ⟨i + 1, hi⟩).1 = u ++ [j] ∧
      lab (T.dfsEquiv ⟨i, by omega⟩).1 = lab (prevAddress u j) ∧
      (mid (T.dfsEquiv ⟨i, by omega⟩).1 ↔ mid (prevAddress u j)) := by
  obtain ⟨u, ts, j, hu, hj, hy, ⟨rfl, hx⟩ | ⟨k, s, rfl, hs, hx⟩⟩ := step_dfs T hi
  · exact ⟨u, ts, 0, hu, hj, hy, by rw [hx]; rfl, by rw [hx]; rfl⟩
  · refine ⟨u, ts, k + 1, hu, hj, hy, ?_, ?_⟩
    · rw [hx]
      exact h.lab_last hs
    · rw [hx]
      exact iff_of_eq (h.mid_last hs)

/-! ## Counting visits and leaves -/

private theorem isLeaf_cons (ts : List PlaneTree) (i : ℕ) (hi : i < ts.length) (v : List ℕ) :
    (PlaneTree.node ts).IsLeaf (i :: v) ↔ ts[i].IsLeaf v := by
  unfold PlaneTree.IsLeaf
  rw [PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem hi, Option.bind_some]

private theorem not_isLeaf_nil (s : PlaneTree) (ts : List PlaneTree) :
    ¬ (PlaneTree.node (s :: ts)).IsLeaf [] := by
  simp [PlaneTree.IsLeaf, PlaneTree.leaf, PlaneTree.node_inj]

private theorem isLeaf_leaf {v : List ℕ} (h : (PlaneTree.node []).IsLeaf v) : v = [] := by
  cases v with
  | nil => rfl
  | cons i v => simp [PlaneTree.IsLeaf] at h

open scoped Classical in
/-- The number of leaves without a mark. -/
private def origs (t : PlaneTree) (mid : List ℕ → Prop) : ℕ :=
  t.vertices.countP fun a => decide (t.IsLeaf a ∧ ¬ mid a)

private theorem card_origs (t : PlaneTree) (mid : List ℕ → Prop) :
    Nat.card {u : LeafVertex t // ¬ mid u.1.1} = origs t mid := by
  classical
  let E : {u : LeafVertex t // ¬ mid u.1.1} ≃
      {u // u ∈ t.vertices.toFinset.filter (fun u => t.IsLeaf u ∧ ¬ mid u)} :=
    { toFun := fun v => ⟨v.1.1.1, Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr ((mem_vertices_iff t v.1.1.1).mpr v.1.1.2), v.1.2, v.2⟩⟩
      invFun := fun u =>
        have hu := Finset.mem_filter.mp u.2
        ⟨⟨⟨u.1, (mem_vertices_iff t u.1).mp (List.mem_toFinset.mp hu.1)⟩, hu.2.1⟩, hu.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_coe]
  refine ((nodup_vertices t).card_eq_countP).trans ?_
  unfold origs
  apply List.countP_congr
  intro a _
  simp

private theorem origs_child (ts : List PlaneTree) (i : ℕ) (hi : i < ts.length)
    (mid : List ℕ → Prop) (p : List ℕ → Bool)
    (hp : ∀ a, p a = true ↔ (PlaneTree.node ts).IsLeaf a ∧ ¬ mid a) :
    (ts[i].vertices.map (i :: ·)).countP p = origs ts[i] (fun v => mid (i :: v)) := by
  classical
  rw [List.countP_map]
  unfold origs
  apply List.countP_congr
  intro a _
  simp only [Function.comp_apply, hp, isLeaf_cons ts i hi a, decide_eq_true_eq]

private theorem vertices_two (a b : PlaneTree) : (PlaneTree.node [a, b]).vertices =
    [] :: (a.vertices.map (0 :: ·) ++ b.vertices.map (1 :: ·)) := by
  simp [vertices_node, List.mapIdx_cons]

private theorem vertices_three (a b c : PlaneTree) : (PlaneTree.node [a, b, c]).vertices =
    [] :: (a.vertices.map (0 :: ·) ++ (b.vertices.map (1 :: ·) ++ c.vertices.map (2 :: ·))) := by
  simp [vertices_node, List.mapIdx_cons]

private theorem origs_two (a b : PlaneTree) (mid : List ℕ → Prop) :
    origs (PlaneTree.node [a, b]) mid =
      origs a (fun v => mid (0 :: v)) + origs b (fun v => mid (1 :: v)) := by
  classical
  have hp (x : List ℕ) : decide ((PlaneTree.node [a, b]).IsLeaf x ∧ ¬ mid x) = true ↔
      (PlaneTree.node [a, b]).IsLeaf x ∧ ¬ mid x := decide_eq_true_iff
  have h0 := origs_child [a, b] 0 (by simp) mid _ hp
  have h1 := origs_child [a, b] 1 (by simp) mid _ hp
  rw [origs, vertices_two,
    List.countP_cons_of_neg (by exact fun hx => not_isLeaf_nil _ _ ((hp _).1 hx).1),
    List.countP_append]
  exact congrArg₂ (· + ·) h0 h1

private theorem origs_three (a b c : PlaneTree) (mid : List ℕ → Prop) :
    origs (PlaneTree.node [a, b, c]) mid = origs a (fun v => mid (0 :: v)) +
      (origs b (fun v => mid (1 :: v)) + origs c (fun v => mid (2 :: v))) := by
  classical
  have hp (x : List ℕ) : decide ((PlaneTree.node [a, b, c]).IsLeaf x ∧ ¬ mid x) = true ↔
      (PlaneTree.node [a, b, c]).IsLeaf x ∧ ¬ mid x := decide_eq_true_iff
  have h0 := origs_child [a, b, c] 0 (by simp) mid _ hp
  have h1 := origs_child [a, b, c] 1 (by simp) mid _ hp
  have h2 := origs_child [a, b, c] 2 (by simp) mid _ hp
  rw [origs, vertices_three,
    List.countP_cons_of_neg (by exact fun hx => not_isLeaf_nil _ _ ((hp _).1 hx).1),
    List.countP_append, List.countP_append]
  exact congrArg₂ (· + ·) h0 (congrArg₂ (· + ·) h1 h2)

private theorem origs_leaf (mid : List ℕ → Prop) (h : ¬ mid []) :
    origs (PlaneTree.node []) mid = 1 := by
  simp [origs, vertices_node, PlaneTree.IsLeaf, PlaneTree.leaf, h]

private theorem origs_leaf_mid (mid : List ℕ → Prop) (h : mid []) :
    origs (PlaneTree.node []) mid = 0 := by
  simp [origs, vertices_node, h]

private theorem count_map_same (i : ℕ) (v : List ℕ) (l : List (List ℕ)) :
    (l.map (i :: ·)).count (i :: v) = l.count v :=
  List.count_map_of_injective l (i :: ·) List.cons_injective v

private theorem count_map_ne {i j : ℕ} (h : i ≠ j) (v : List ℕ) (l : List (List ℕ)) :
    (l.map (i :: ·)).count (j :: v) = 0 := by
  apply List.count_eq_zero.mpr
  intro hm
  obtain ⟨w, -, hw⟩ := List.mem_map.mp hm
  exact h (List.cons.inj hw).1

private theorem rightmost_two (a b : PlaneTree) :
    rightmostLeafAddress (PlaneTree.node [a, b]) = 1 :: rightmostLeafAddress b := by
  simpa using rightmostLeafAddress_node [a] b

private theorem rightmost_three (a b c : PlaneTree) :
    rightmostLeafAddress (PlaneTree.node [a, b, c]) = 2 :: rightmostLeafAddress c := by
  simpa using rightmostLeafAddress_node [a, b] c

private theorem projected_two (a b : PlaneTree) : projectedDFS (PlaneTree.node [a, b]) =
    (1 :: rightmostLeafAddress b) ::
      ((projectedDFS a).map (0 :: ·) ++ (projectedDFS b).map (1 :: ·)) := by
  rw [projectedDFS_node, rightmost_two]
  simp [List.mapIdx_cons]

private theorem projected_three (a b c : PlaneTree) : projectedDFS (PlaneTree.node [a, b, c]) =
    (2 :: rightmostLeafAddress c) :: ((projectedDFS a).map (0 :: ·) ++
      ((projectedDFS b).map (1 :: ·) ++ (projectedDFS c).map (2 :: ·))) := by
  rw [projectedDFS_node, rightmost_three]
  simp [List.mapIdx_cons]

private theorem projected_leaf : projectedDFS (PlaneTree.node []) = [[]] := by
  rw [projectedDFS_node]
  rfl

private theorem card_filter_getElem? (l : List (List ℕ)) (a : List ℕ) :
    ((Finset.range l.length).filter fun i => l[i]? = some a).card = l.count a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [Finset.card_filter, List.length_cons, Finset.sum_range_succ', List.count_cons, ← ih,
      Finset.card_filter]
    simp

/-! ## From the local rules to the profile -/

private theorem white_address (L : Mobile) (i : ℕ) (hi : i < L.tree.size) :
    (white L i).1.1 = (L.tree.dfsEquiv ⟨i, hi⟩).1 ++
      rightmostLeafAddress (subtree (L.tree.dfsEquiv ⟨i, hi⟩)) := by
  unfold white
  rw [dite_eq_left hi]
  rfl

private theorem projected_getElem? (L : Mobile) (i : ℕ) (hi : i < L.tree.size) :
    (projectedDFS L.tree)[i]? = some (white L i).1.1 := by
  rw [white_address L i hi, projectedDFS, List.getElem?_map,
    getElem?_vertices_dfsEquiv L.tree ⟨i, hi⟩, Option.map_some, projectedAddress,
    fringe_subtree]
  rfl

private theorem length_projected (t : PlaneTree) : (projectedDFS t).length = t.size := by
  rw [projectedDFS, List.length_map, length_vertices]

private theorem card_visits (L : Mobile) (u : White L) (h0 : white L 0 ≠ u) :
    Nat.card {i : Fin (period L) // white L i = u} = (projectedDFS L.tree).count u.1.1 := by
  classical
  let E : {i : Fin (period L) // white L i = u} ≃
      {i // i ∈ (Finset.range (projectedDFS L.tree).length).filter
        fun i => (projectedDFS L.tree)[i]? = some u.1.1} :=
    { toFun := fun i => ⟨i.1.1, by
        have hi : i.1.1 < L.tree.size - 1 := i.1.2
        rw [Finset.mem_filter, Finset.mem_range, length_projected,
          projected_getElem? L i.1.1 (by omega), i.2]
        exact ⟨by omega, rfl⟩⟩
      invFun := fun i =>
        have hi := Finset.mem_filter.mp i.2
        have hlt : i.1 < L.tree.size :=
          (Finset.mem_range.mp hi.1).trans_eq (length_projected L.tree)
        have hw : white L i.1 = u := by
          have h := hi.2
          rw [projected_getElem? L i.1 hlt] at h
          exact Subtype.ext (Subtype.ext (Option.some.inj h))
        ⟨⟨i.1, by
          change i.1 < L.tree.size - 1
          by_contra hge
          have he : i.1 = L.tree.size - 1 := by omega
          rw [he, white_period] at hw
          exact h0 hw⟩, hw⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_coe, card_filter_getElem?]

private theorem profile_of_nodes {N : ℕ} (L : Mobile) (lab : List ℕ → ℤ) (mid : List ℕ → Prop)
    (hL : ∀ u, L.label u = lab u.1) (h : Nodes L.tree lab mid) (h0 : ¬ mid [])
    (horig : origs L.tree mid = N)
    (htwice : ∀ v, mid v → L.tree.IsLeaf v → (projectedDFS L.tree).count v = 2) :
    Profile N L (fun u => mid u.1.1) := by
  have hm (i : ℕ) (hi : i < L.tree.size) :
      mid (white L i).1.1 = mid (L.tree.dfsEquiv ⟨i, hi⟩).1 := by
    rw [white_address L i hi]
    exact h.mid_last (fringe_subtree _)
  have hh (i : ℕ) (hi : i < L.tree.size) :
      height L i = lab (L.tree.dfsEquiv ⟨i, hi⟩).1 := by
    unfold height
    rw [hL, white_address L i hi]
    exact h.lab_last (fringe_subtree _)
  have hroot : ¬ mid (white L 0).1.1 := by
    rw [hm 0 L.tree.size_pos, dfsEquiv_zero_val]
    exact h0
  refine ⟨hroot, (card_origs L.tree mid).trans horig, ?_, ?_, ?_⟩
  · intro u hu
    rw [card_visits L u (fun he => hroot (by rw [he]; exact hu))]
    exact htwice _ hu u.2
  · intro i hi hp
    have hi' : i + 1 < L.tree.size := by
      have : i < L.tree.size - 1 := hi
      omega
    obtain ⟨u, ts, j, hu, hj, hy, hx, -⟩ := step_val h hi'
    replace hp : mid (white L (i + 1)).1.1 := hp
    rw [hm _ hi', hy] at hp
    rw [hh i (by omega), hh (i + 1) hi', hx, hy]
    rcases h u ts hu with hk | ⟨hk, -, -, h3, -, h5, h6, h7⟩ | ⟨hk, h1, h2, h3, -⟩
    · omega
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact h6 hp
      · rw [h3]
        exact h7 (h5.1 hp)
    · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      · exact h1.ge
      · exact (h1.trans h2.symm).le
      · exact (h2.trans h3.symm).le
  · intro a
    obtain ⟨ts, hts⟩ := exists_fringe_node a.1
    have hd : outdegree a.1 = ts.length := outdegree_of_fringe hts a.1.2
    have hpos := a.2
    have hb (i : Fin (period L)) : i.1 + 1 < L.tree.size := by
      have : i.1 < L.tree.size - 1 := i.2
      omega
    have key (i : Fin (period L)) (hi : owner L i = a.1.1) : ∃ j, j < ts.length ∧
        (L.tree.dfsEquiv ⟨i.1 + 1, hb i⟩).1 = a.1.1 ++ [j] ∧
        (mid (white L i).1.1 ↔ mid (prevAddress a.1.1 j)) := by
      obtain ⟨u, ts', j, hu, hj, hy, -, hx⟩ := step_val h (hb i)
      have hua : u = a.1.1 := by
        rw [← hi]
        unfold owner
        rw [hy, List.dropLast_concat]
      subst hua
      rw [hts, Option.some.injEq, PlaneTree.node_inj] at hu
      subst hu
      exact ⟨j, hj, hy, (iff_of_eq (hm i.1 (by have := hb i; omega))).trans hx⟩
    have ex (j : ℕ) (hj : j < ts.length) : ∃ i : Fin (period L),
        (L.tree.dfsEquiv ⟨i.1 + 1, hb i⟩).1 = a.1.1 ++ [j] := by
      let v : L.tree.Vertex := ⟨a.1.1 ++ [j], ⟨_, fringe_child hts j hj⟩⟩
      obtain ⟨⟨k, hk⟩, hkv⟩ := L.tree.dfsEquiv.surjective v
      cases k with
      | zero =>
        have he := congrArg Subtype.val hkv
        rw [dfsEquiv_zero_val] at he
        simp [v] at he
      | succ k =>
        exact ⟨⟨k, by change k < L.tree.size - 1; omega⟩, congrArg Subtype.val hkv⟩
    have hown {i : Fin (period L)} {j : ℕ}
        (hi : (L.tree.dfsEquiv ⟨i.1 + 1, hb i⟩).1 = a.1.1 ++ [j]) : owner L i = a.1.1 := by
      unfold owner
      rw [hi, List.dropLast_concat]
    have huniq (j : ℕ) (hj : j < ts.length) (hmid : mid (prevAddress a.1.1 j))
        (hother : ∀ j' < ts.length, mid (prevAddress a.1.1 j') → j' = j) :
        ∃! i : Fin (period L), owner L i = a.1.1 ∧ mid (white L i).1.1 := by
      obtain ⟨i, hi⟩ := ex j hj
      refine ⟨i, ⟨hown hi, ?_⟩, ?_⟩
      · obtain ⟨j', -, hj', hx⟩ := key i (hown hi)
        have : j = j' := by
          rw [hi] at hj'
          simpa using hj'
        subst this
        exact hx.2 hmid
      · rintro i' ⟨ho, hP⟩
        obtain ⟨j', hlt, hj', hx⟩ := key i' ho
        obtain rfl := hother j' hlt (hx.1 hP)
        have he := L.tree.dfsEquiv.injective (Subtype.ext (hj'.trans hi.symm))
        have hv := congrArg Fin.val he
        exact Fin.ext (by simpa using hv)
    rcases h a.1.1 ts hts with hk | ⟨hk, -, -, -, h4, -⟩ | ⟨hk, -, -, -, h4, h5, h6, -⟩
    · omega
    · refine Or.inl ⟨hd.trans hk, ?_⟩
      by_cases hma : mid a.1.1
      · refine huniq 0 (by omega) hma fun j' hj' hj'm => ?_
        obtain rfl | rfl : j' = 0 ∨ j' = 1 := by omega
        · rfl
        · exact absurd hma (h4.1 hj'm)
      · refine huniq 1 (by omega) (h4.2 hma) fun j' hj' hj'm => ?_
        obtain rfl | rfl : j' = 0 ∨ j' = 1 := by omega
        · exact absurd hj'm hma
        · rfl
    · refine Or.inr ⟨hd.trans hk, fun i hi => ?_⟩
      obtain ⟨j, hj, -, hx⟩ := key i hi
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      · exact hx.2 h4
      · exact hx.2 h5
      · exact hx.2 h6

/-! ## Labels and marks of a syntax tree -/

mutual
  /-- The label at an address of the collapsed stem. -/
  private def stemLab : Stem → ℤ → List ℕ → ℤ
    | .stop, z, _ => z
    | .more x g _, z, 0 :: v => branchLab g (z + if x then 1 else 0) v
    | .more _ _ r, z, 1 :: v => stemLab r z v
    | .more _ _ _, z, _ => z

  /-- The label at an address of the collapsed branch. -/
  private def branchLab : Branch → ℤ → List ℕ → ℤ
    | .tip b s, y, 0 :: v => stemLab s (y - if b then 1 else 0) v
    | .tip _ _, y, _ => y
    | .fork g _, y, 0 :: v => branchLab g y v
    | .fork _ h, y, 1 :: v => branchLab h y v
    | .fork _ _, y, _ => y
end

mutual
  /-- The last leaf below this address of the collapsed stem ends a branch. -/
  private def stemMid : Stem → List ℕ → Prop
    | .stop, _ => False
    | .more _ g _, 0 :: v => branchMid g v
    | .more _ _ r, 1 :: v => stemMid r v
    | .more _ _ _, _ => False

  /-- The last leaf below this address of the collapsed branch ends a branch. -/
  private def branchMid : Branch → List ℕ → Prop
    | .tip _ s, 0 :: v => stemMid s v
    | .tip _ _, _ => True
    | .fork g _, 0 :: v => branchMid g v
    | .fork _ h, 1 :: v => branchMid h v
    | .fork _ _, _ => True
end

private theorem stemLab_nil (s : Stem) (z : ℤ) : stemLab s z [] = z := by
  cases s <;> simp [stemLab]

private theorem branchLab_nil (g : Branch) (y : ℤ) : branchLab g y [] = y := by
  cases g <;> simp [branchLab]

private theorem stemMid_nil (s : Stem) : ¬ stemMid s [] := by
  cases s <;> simp [stemMid]

private theorem branchMid_nil (g : Branch) : branchMid g [] := by
  cases g <;> simp [branchMid]

private theorem more_tree (x : Bool) (g : Branch) (r : Stem) (z : ℤ) :
    ((Stem.more x g r).collapse z).tree =
      PlaneTree.node [(g.collapse (z + if x then 1 else 0)).tree, (r.collapse z).tree] := by
  simp [Stem.collapse, recordNode]

private theorem tip_tree (b : Bool) (s : Stem) (y : ℤ) :
    ((Branch.tip b s).collapse y).tree =
      PlaneTree.node [(s.collapse (y - if b then 1 else 0)).tree, PlaneTree.node []] := by
  simp [Branch.collapse, recordNode]

private theorem fork_tree (g h : Branch) (y : ℤ) :
    ((Branch.fork g h).collapse y).tree =
      PlaneTree.node [(g.collapse y).tree, (h.collapse y).tree, PlaneTree.node []] := by
  simp [Branch.collapse, recordNode]

private theorem stop_tree (z : ℤ) : (Stem.stop.collapse z).tree = PlaneTree.node [] := by
  simp [Stem.collapse, recordNode]

private theorem nodes_leaf (lab : List ℕ → ℤ) (mid : List ℕ → Prop) :
    Nodes (PlaneTree.node []) lab mid :=
  nodes_node (Or.inl rfl) fun i hi => absurd hi (by simp)

mutual
  private theorem stem_nodes : ∀ (s : Stem) (z : ℤ),
      Nodes (s.collapse z).tree (stemLab s z) (stemMid s)
    | .stop, z => by
      rw [stop_tree]
      exact nodes_leaf _ _
    | .more x g r, z => by
      rw [more_tree]
      refine nodes_node (Or.inr (Or.inl ⟨rfl, ?_⟩)) ?_
      · simp only [List.nil_append, stemLab, stemMid, branchLab_nil, stemLab_nil,
          branchMid_nil, stemMid_nil]
        cases x
        · simp
        · simp
          omega
      · intro i hi
        rcases i with _ | _ | i
        · exact branch_nodes g (z + if x then 1 else 0)
        · exact stem_nodes r z
        · simp at hi

  private theorem branch_nodes : ∀ (g : Branch) (y : ℤ),
      Nodes (g.collapse y).tree (branchLab g y) (branchMid g)
    | .tip b s, y => by
      rw [tip_tree]
      refine nodes_node (Or.inr (Or.inl ⟨rfl, ?_⟩)) ?_
      · simp only [List.nil_append, branchLab, branchMid, stemLab_nil, stemMid_nil]
        cases b
        · simp
        · simp
          omega
      · intro i hi
        rcases i with _ | _ | i
        · exact stem_nodes s (y - if b then 1 else 0)
        · exact nodes_leaf _ _
        · simp at hi
    | .fork g h, y => by
      rw [fork_tree]
      refine nodes_node (Or.inr (Or.inr ⟨rfl, ?_⟩)) ?_
      · simp [branchLab, branchMid, branchLab_nil, branchMid_nil]
      · intro i hi
        rcases i with _ | _ | _ | i
        · exact branch_nodes g y
        · exact branch_nodes h y
        · exact nodes_leaf _ _
        · simp only [List.length_cons, List.length_nil] at hi
          omega
end

mutual
  private theorem stem_data : ∀ (s : Stem) (z : ℤ),
      (s.collapse z).data = (s.collapse z).tree.vertices.map (stemLab s z)
    | .stop, z => by simp [Stem.collapse, recordNode, vertices_node, stemLab]
    | .more x g r, z => by
      rw [more_tree, vertices_two]
      simp [Stem.collapse, recordNode, stemLab, Function.comp_def, stem_data r z,
        branch_data g (z + if x then 1 else 0)]

  private theorem branch_data : ∀ (g : Branch) (y : ℤ),
      (g.collapse y).data = (g.collapse y).tree.vertices.map (branchLab g y)
    | .tip b s, y => by
      rw [tip_tree, vertices_two]
      simp [Branch.collapse, recordNode, branchLab, Function.comp_def, vertices_node,
        stem_data s (y - if b then 1 else 0)]
    | .fork g h, y => by
      rw [fork_tree, vertices_three]
      simp [Branch.collapse, recordNode, branchLab, Function.comp_def, vertices_node,
        branch_data g y, branch_data h y]
end

mutual
  private theorem stem_origs : ∀ (s : Stem) (z : ℤ),
      origs (s.collapse z).tree (stemMid s) =
        1 + (s.unroll.2.map fun c => c.tree.size).sum
    | .stop, z => by
      rw [stop_tree, origs_leaf _ (stemMid_nil _)]
      simp [Stem.unroll]
    | .more x g r, z => by
      rw [more_tree, origs_two]
      simp only [stemMid]
      rw [branch_origs g, stem_origs r]
      simp only [Stem.unroll, List.map_append, List.sum_append]
      omega

  private theorem branch_origs : ∀ (g : Branch) (y : ℤ),
      origs (g.collapse y).tree (branchMid g) = (g.unroll.2.map fun c => c.tree.size).sum
    | .tip b s, y => by
      rw [tip_tree, origs_two]
      simp only [branchMid]
      rw [stem_origs s, origs_leaf_mid _ trivial]
      simp [Branch.unroll, closeRoot, recordNode, PlaneTree.size_node, Function.comp_def]
    | .fork g h, y => by
      rw [fork_tree, origs_three]
      simp only [branchMid]
      rw [branch_origs g, branch_origs h, origs_leaf_mid _ trivial]
      simp only [Branch.unroll, List.map_append, List.sum_append]
      omega
end

private theorem stem_rightmost : ∀ (s : Stem) (z : ℤ),
    ¬ stemMid s (rightmostLeafAddress (s.collapse z).tree)
  | .stop, z => by simp [stemMid]
  | .more x g r, z => by
    rw [more_tree, rightmost_two]
    simpa only [stemMid] using stem_rightmost r z

private theorem count_leaf {v : List ℕ} (hl : (PlaneTree.node []).IsLeaf v) :
    (projectedDFS (PlaneTree.node [])).count v = 1 := by
  rw [isLeaf_leaf hl, projected_leaf]
  simp

mutual
  private theorem stem_count : ∀ (s : Stem) (z : ℤ) (v : List ℕ), stemMid s v →
      (s.collapse z).tree.IsLeaf v → (projectedDFS (s.collapse z).tree).count v = 2
    | .stop, z, v, hm, _ => by simp [stemMid] at hm
    | .more x g r, z, v, hm, hl => by
      rw [more_tree] at hl ⊢
      rw [projected_two]
      match v, hm, hl with
      | [], hm, _ => simp [stemMid] at hm
      | 0 :: v, hm, hl =>
        simp only [stemMid] at hm
        rw [List.count_cons_of_ne (by simp), List.count_append, count_map_same,
          count_map_ne (by omega)]
        exact branch_count g _ v hm ((isLeaf_cons _ 0 (by simp) v).1 hl)
      | 1 :: v, hm, hl =>
        simp only [stemMid] at hm
        have hne : 1 :: rightmostLeafAddress (r.collapse z).tree ≠ 1 :: v := by
          intro he
          apply stem_rightmost r z
          rwa [(List.cons.inj he).2]
        rw [List.count_cons_of_ne hne, List.count_append, count_map_same,
          count_map_ne (by omega), Nat.zero_add]
        exact stem_count r _ v hm ((isLeaf_cons _ 1 (by simp) v).1 hl)
      | (i + 2) :: v, hm, _ => simp [stemMid] at hm

  private theorem branch_count : ∀ (g : Branch) (y : ℤ) (v : List ℕ), branchMid g v →
      (g.collapse y).tree.IsLeaf v → (projectedDFS (g.collapse y).tree).count v = 2
    | .tip b s, y, v, hm, hl => by
      rw [tip_tree] at hl ⊢
      rw [projected_two]
      match v, hm, hl with
      | [], _, hl => exact absurd hl (not_isLeaf_nil _ _)
      | 0 :: v, hm, hl =>
        simp only [branchMid] at hm
        rw [List.count_cons_of_ne (by simp), List.count_append, count_map_same,
          count_map_ne (by omega)]
        exact stem_count s _ v hm ((isLeaf_cons _ 0 (by simp) v).1 hl)
      | 1 :: v, _, hl =>
        have hv : (PlaneTree.node []).IsLeaf v := (isLeaf_cons _ 1 (by simp) v).1 hl
        rw [List.count_cons, List.count_append, count_map_same, count_map_ne (by omega),
          count_leaf hv, isLeaf_leaf hv]
        rfl
      | (i + 2) :: v, _, hl => simp [PlaneTree.IsLeaf] at hl
    | .fork g h, y, v, hm, hl => by
      rw [fork_tree] at hl ⊢
      rw [projected_three]
      match v, hm, hl with
      | [], _, hl => exact absurd hl (not_isLeaf_nil _ _)
      | 0 :: v, hm, hl =>
        simp only [branchMid] at hm
        rw [List.count_cons_of_ne (by simp), List.count_append, List.count_append,
          count_map_same, count_map_ne (by omega), count_map_ne (by omega)]
        exact branch_count g _ v hm ((isLeaf_cons _ 0 (by simp) v).1 hl)
      | 1 :: v, hm, hl =>
        simp only [branchMid] at hm
        rw [List.count_cons_of_ne (by simp), List.count_append, List.count_append,
          count_map_same, count_map_ne (by omega), count_map_ne (by omega), Nat.zero_add]
        exact branch_count h _ v hm ((isLeaf_cons _ 1 (by simp) v).1 hl)
      | 2 :: v, _, hl =>
        have hv : (PlaneTree.node []).IsLeaf v := (isLeaf_cons _ 2 (by simp) v).1 hl
        rw [List.count_cons, List.count_append, List.count_append, count_map_same,
          count_map_ne (by omega), count_map_ne (by omega), count_leaf hv, isLeaf_leaf hv]
        rfl
      | (i + 3) :: v, _, hl => simp [PlaneTree.IsLeaf] at hl
end

/-! ## The mobile -/

private def mobileOf {T : PlaneTree} {lab : List ℕ → ℤ} {mid : List ℕ → Prop}
    (h : Nodes T lab mid) (h0 : lab [] = 0) : Mobile where
  tree := T
  label u := lab u.1
  label_root := h0
  label_first u hu := by
    obtain ⟨ts, hts⟩ := exists_fringe_node u
    have hd : outdegree u = ts.length := outdegree_of_fringe hts u.2
    change lab (u.1 ++ [0]) ≥ lab u.1 - 1
    rcases h u.1 ts hts with hk | ⟨hk, h1, -⟩ | ⟨hk, h1, -⟩ <;> omega
  label_step u i hi := by
    obtain ⟨ts, hts⟩ := exists_fringe_node u
    have hd : outdegree u = ts.length := outdegree_of_fringe hts u.2
    change lab (u.1 ++ [i + 1]) ≥ lab (u.1 ++ [i]) - 1
    rcases h u.1 ts hts with hk | ⟨hk, h1, h2, h3, -⟩ | ⟨hk, h1, h2, h3, -⟩
    · omega
    · obtain rfl : i = 0 := by omega
      change lab (u.1 ++ [1]) ≥ _
      omega
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · change lab (u.1 ++ [1]) ≥ _
        omega
      · change lab (u.1 ++ [2]) ≥ _
        omega
  label_last u hu := by
    obtain ⟨ts, hts⟩ := exists_fringe_node u
    have hd : outdegree u = ts.length := outdegree_of_fringe hts u.2
    change lab (u.1 ++ [outdegree u - 1]) = lab u.1
    rcases h u.1 ts hts with hk | ⟨hk, -, -, h3, -⟩ | ⟨hk, -, -, h3, -⟩
    · omega
    · rwa [show outdegree u - 1 = 1 by omega]
    · rwa [show outdegree u - 1 = 2 by omega]

private theorem ofFn_dfs (T : PlaneTree) (f : List ℕ → ℤ) :
    (List.ofFn fun i : Fin T.size => f (T.dfsEquiv i).1) = T.vertices.map f := by
  apply List.ext_getElem
  · simp [length_vertices]
  · intro i _ _
    simp [dfsEquiv_apply_val]

private theorem labels_injective {L L' : Mobile} (h : labels L = labels L') : L = L' := by
  obtain ⟨t, l, _, _, _, _⟩ := L
  obtain ⟨t', l', _, _, _, _⟩ := L'
  obtain rfl : t = t' := congrArg Record.tree h
  have hd := List.ofFn_injective (congrArg Record.data h)
  obtain rfl : l = l' := by
    funext u
    have hu := congrFun hd (t.dfsEquiv.symm u)
    simpa using hu
  rfl

/-- The collapse of a syntax tree with `N` original vertices is the labelled tree of exactly one
mobile. Marking the leaves that end the branches gives this mobile the profile of a subdivided
triangulation with `N` original vertices. -/
theorem compileStem {N : ℕ} (s : SyntaxTree N) :
    ∃! L : Mobile, labels L = s.1.collapse 0 ∧ ∃ P, Profile N L P := by
  let L : Mobile := mobileOf (stem_nodes s.1 0) (stemLab_nil s.1 0)
  have hl : labels L = s.1.collapse 0 :=
    congrArg (Record.mk (s.1.collapse 0).tree)
      ((ofFn_dfs (s.1.collapse 0).tree (stemLab s.1 0)).trans (stem_data s.1 0).symm)
  have hN : origs L.tree (stemMid s.1) = N := by
    refine (stem_origs s.1 0).trans (Eq.trans ?_ s.2)
    simp [Stem.plain, closeRoot, recordNode, PlaneTree.size_node, Function.comp_def]
  refine ⟨L, ⟨hl, _, profile_of_nodes L (stemLab s.1 0) (stemMid s.1) (fun _ => rfl)
    (stem_nodes s.1 0) (stemMid_nil s.1) hN (stem_count s.1 0)⟩, ?_⟩
  rintro L' ⟨hl', -⟩
  exact labels_injective (hl'.trans hl.symm)

end

end BrownianMap.TriCoding
