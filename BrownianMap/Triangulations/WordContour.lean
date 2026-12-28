/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.WordDefs
public import BrownianMap.Triangulations.RecordFacts
public import BrownianMap.Triangulations.WordFacts

import all BGW.RandomMaps.LabelledMobileAuxBase

/-!
# The contour of the decorated tree read on the word
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps

namespace BrownianMap.TriCoding

noncomputable section

private def relabelAddress (u : List ℕ) (k : ℕ) : List ℕ → List ℕ
  | [] => u
  | i :: v => u ++ (k + i) :: v

private theorem relabelAddress_nil (u : List ℕ) (k : ℕ) :
    relabelAddress u k [] = u := rfl

private theorem relabelAddress_cons' (u : List ℕ) (k i : ℕ) (v : List ℕ) :
    relabelAddress u k (i :: v) = u ++ (k + i) :: v := rfl

private theorem relabelAddress_cons (u : List ℕ) (k i : ℕ) (v : List ℕ) :
    relabelAddress u k (i :: v) = (u ++ [k + i]) ++ v := by
  rw [relabelAddress_cons']
  simp [List.append_assoc]

private theorem relabelAddress_zero (u v : List ℕ) :
    relabelAddress u 0 v = u ++ v := by
  cases v with
  | nil => rw [relabelAddress_nil]; simp
  | cons i v => rw [relabelAddress_cons']; simp

private def decorAt {N : ℕ} (T : DecoratedTree N) (a : List ℕ) : Groups :=
  match h : T.tree.fringe? a with
  | some t => (T.decoration ⟨a, ⟨t, h⟩⟩).1
  | none => []

private def labelAt {N : ℕ} (T : DecoratedTree N) (a : List ℕ) : ℤ :=
  match h : T.tree.fringe? a with
  | some t => T.label ⟨a, ⟨t, h⟩⟩
  | none => 0

private theorem decorAt_eq {N : ℕ} (T : DecoratedTree N) {a : List ℕ} {t : PlaneTree}
    (h : T.tree.fringe? a = some t) :
    decorAt T a = (T.decoration ⟨a, ⟨t, h⟩⟩).1 := by
  unfold decorAt
  split
  · next t' ht' =>
    have ht : t' = t := Option.some.inj (ht'.symm.trans h)
    subst ht
    rfl
  · next ht' => simp [h] at ht'

private theorem labelAt_eq {N : ℕ} (T : DecoratedTree N) {a : List ℕ} {t : PlaneTree}
    (h : T.tree.fringe? a = some t) :
    labelAt T a = T.label ⟨a, ⟨t, h⟩⟩ := by
  unfold labelAt
  split
  · next t' ht' =>
    have ht : t' = t := Option.some.inj (ht'.symm.trans h)
    subst ht
    rfl
  · next ht' => simp [h] at ht'

private structure SubMatch {N : ℕ} (T : DecoratedTree N) (u : List ℕ)
    (r : Record Groups) : Prop where
  fringe : T.tree.fringe? u = some r.tree
  data : r.data = preorderList r.tree (fun v => decorAt T (u ++ v.1))



private theorem stem_induction {P : Stem → Prop} {Q : Branch → Prop}
    (hstop : P .stop)
    (hmore : ∀ up g r, Q g → P r → P (.more up g r))
    (htip : ∀ down s, P s → Q (.tip down s))
    (hfork : ∀ g h, Q g → Q h → Q (.fork g h))
    (s : Stem) : P s :=
  Stem.rec hstop hmore htip hfork s

private theorem branch_induction {P : Stem → Prop} {Q : Branch → Prop}
    (hstop : P .stop)
    (hmore : ∀ up g r, Q g → P r → P (.more up g r))
    (htip : ∀ down s, P s → Q (.tip down s))
    (hfork : ∀ g h, Q g → Q h → Q (.fork g h))
    (g : Branch) : Q g :=
  Branch.rec hstop hmore htip hfork g

private def Branch.stepList : Branch → List ℤ
  | .tip b _ => [if b then (-1 : ℤ) else 0]
  | .fork g h => g.stepList ++ h.stepList

private theorem branch_unroll_fst_steps (g : Branch) :
    (Branch.unroll g).1.steps = g.stepList := by
  refine branch_induction (P := fun _ => True)
    (Q := fun g => (Branch.unroll g).1.steps = g.stepList) ?_ ?_ ?_ ?_ g
  · trivial
  · intro up group rest _ _; trivial
  · intro down child _
    simp [Branch.unroll, Branch.stepList, GroupTree.steps]
  · intro left right ihl ihr
    simp [Branch.unroll, Branch.stepList, GroupTree.steps, ihl, ihr]

private theorem branch_length_stepList (g : Branch) :
    g.stepList.length = g.leaves := by
  refine branch_induction (P := fun _ => True)
    (Q := fun g => g.stepList.length = g.leaves) ?_ ?_ ?_ ?_ g
  · trivial
  · intro up group rest _ _; trivial
  · intro down child _
    simp [Branch.stepList, Branch.leaves]
  · intro left right ihl ihr
    simp [Branch.stepList, Branch.leaves, ihl, ihr]

private theorem branch_length_unroll_children (g : Branch) :
    (Branch.unroll g).2.length = g.leaves := by
  refine branch_induction (P := fun _ => True)
    (Q := fun g => (Branch.unroll g).2.length = g.leaves) ?_ ?_ ?_ ?_ g
  · trivial
  · intro up group rest _ _; trivial
  · intro down child _
    simp [Branch.unroll, Branch.leaves]
  · intro left right ihl ihr
    simp [Branch.unroll, Branch.leaves, ihl, ihr]

private theorem stem_wf_plain_and_unroll (s : Stem) :
    RecordWF s.plain ∧ ∀ r ∈ s.unroll.2, RecordWF r := by
  refine stem_induction (P := fun s => RecordWF s.plain ∧ ∀ r ∈ s.unroll.2, RecordWF r)
    (Q := fun g => ∀ r ∈ g.unroll.2, RecordWF r) ?_ ?_ ?_ ?_ s
  · constructor
    · simp [RecordWF, Stem.plain, closeRoot, recordNode, Stem.unroll]
    · simp [Stem.unroll]
  · intro up g r hg hr
    have hall : ∀ q ∈ (Stem.unroll (.more up g r)).2, RecordWF q := by
      intro q hq
      simp only [Stem.unroll] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hg q hq
      · exact hr.2 q hq
    constructor
    · simp only [Stem.plain, closeRoot]
      exact recordNode_wf _ _ hall
    · exact hall
  · intro down child hchild q hq
    have hq' : q = child.plain := by
      simpa [Branch.unroll, Stem.plain, closeRoot] using hq
    subst hq'
    exact hchild.1
  · intro left right ihl ihr q hq
    simp only [Branch.unroll] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact ihl q hq
    · exact ihr q hq

private theorem stem_children_length (s : Stem) :
    (Stem.unroll s).2.length = (increments (Stem.unroll s).1).length := by
  refine stem_induction
    (P := fun s => (Stem.unroll s).2.length = (increments (Stem.unroll s).1).length)
    (Q := fun _ => True) ?_ ?_ ?_ ?_ s
  · simp [Stem.unroll, increments]
  · intro up g r _ ihr
    have hg : (Branch.unroll g).2.length = g.leaves := branch_length_unroll_children g
    have hstep : g.stepList.length = g.leaves := branch_length_stepList g
    have hst : (Branch.unroll g).1.steps = g.stepList := branch_unroll_fst_steps g
    simp only [Stem.unroll, increments, List.map_cons, List.flatten_cons,
      List.length_append, groupIncrements, List.length_map, hg, hst, hstep]
    rw [ihr]
    simp only [increments]
  · intro down child _; trivial
  · intro left right _ _; trivial


private theorem list_eq_of_flatten_eq {α : Type} (l₁ l₂ : List (List α))
    (hlen : l₁.length = l₂.length)
    (hblock : ∀ i (hi : i < l₁.length),
      (l₁[i]).length = (l₂[i]'(by omega)).length)
    (hflat : l₁.flatten = l₂.flatten) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.flatten_cons] at hflat
      have hlen_heads : a.length = b.length := hblock 0 (by simp)
      have hab : a = b := List.append_inj_left hflat hlen_heads
      have htail_eq : as.flatten = bs.flatten := List.append_inj_right hflat hlen_heads
      have htail_len : as.length = bs.length := by simpa using hlen
      have htail_block : ∀ i (hi : i < as.length),
          (as[i]).length = (bs[i]'(by omega)).length := by
        intro i hi
        have hb := hblock (i + 1) (by simp [hi])
        simpa using hb
      have htail : as = bs := ih bs htail_len htail_block htail_eq
      subst hab
      subst htail
      rfl

private theorem subMatch_recordNode {N : ℕ} (T : DecoratedTree N) {u : List ℕ}
    {gs : Groups} {cs : List (Record Groups)}
    (h : SubMatch T u (recordNode gs cs))
    (hw : ∀ r ∈ cs, RecordWF r) :
    gs = decorAt T u ∧
      ∀ j (hj : j < cs.length), SubMatch T (u ++ [j]) (cs[j]) := by
  have hd := h.data
  simp only [recordNode] at hd
  rw [preorderList_recordNode cs (fun v => decorAt T (u ++ v.1))] at hd
  simp only [List.append_nil] at hd
  obtain ⟨hhead, htail⟩ := List.cons.inj hd
  have hflat : (cs.map Record.data).flatten =
      (List.ofFn fun i : Fin cs.length =>
        preorderList (cs[i]).tree (fun v => decorAt T (u ++ (i.1 :: v.1)))).flatten := by
    simpa [List.flatMap_def] using htail
  have hlen : (cs.map Record.data).length =
      (List.ofFn fun i : Fin cs.length =>
        preorderList (cs[i]).tree (fun v => decorAt T (u ++ (i.1 :: v.1)))).length := by
    simp [List.length_ofFn]
  have hblock : ∀ i (hi : i < (cs.map Record.data).length),
      ((cs.map Record.data)[i]).length =
        ((List.ofFn fun j : Fin cs.length =>
          preorderList (cs[j]).tree (fun v => decorAt T (u ++ (j.1 :: v.1))))[
            i]'(by omega)).length := by
    intro i hi
    have hi' : i < cs.length := by simpa using hi
    rw [List.getElem_map, List.getElem_ofFn]
    simp only [preorderList, List.length_ofFn, Fin.getElem_fin]
    exact hw (cs[i]) (List.getElem_mem hi')
  have hblocks := list_eq_of_flatten_eq _ _ hlen hblock hflat
  refine ⟨hhead, ?_⟩
  intro j hj
  have hdata : cs[j].data =
      preorderList (cs[j]).tree (fun v => decorAt T (u ++ (j :: v.1))) := by
    have h := congrArg (fun l : List (List Groups) => l[j]?) hblocks
    simpa [List.getElem?_eq_getElem, hj, List.getElem?_map, List.getElem?_ofFn] using h
  refine ⟨?_, ?_⟩
  · rw [PlaneTree.fringe?_append, h.fringe]
    change (recordNode gs cs).tree.fringe? [j] = some cs[j].tree
    change (PlaneTree.node (cs.map Record.tree)).fringe? [j] = some cs[j].tree
    rw [PlaneTree.fringe?_node_cons]
    simp only [PlaneTree.fringe?_nil]
    rw [List.getElem?_map, List.getElem?_eq_getElem hj]
    rfl
  · rw [hdata]
    apply congrArg (preorderList (cs[j]).tree)
    funext v
    simp [List.append_assoc]


private theorem map_mapIdx {α β γ : Type} (l : List α) (f : ℕ → α → β) (g : β → γ) :
    (l.mapIdx f).map g = l.mapIdx fun i a => g (f i a) := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.getElem_map, List.getElem_mapIdx]

private theorem mapIdx_map {α β γ : Type} (l : List α) (f : α → β)
    (g : ℕ → β → γ) :
    (l.map f).mapIdx g = l.mapIdx fun i a => g i (f a) := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.getElem_mapIdx, List.getElem_map]

private theorem flatten_mapIdx_append {α β : Type} (l : List α)
    (f : ℕ → α → List β) (v : List β) :
    (l.mapIdx fun i a => f i a ++ v).flatten =
      (l.mapIdx f).flatMap fun b => b ++ v := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mapIdx_cons, List.flatten_cons, List.flatMap_cons]
    congr 1
    exact ih (fun i => f (i + 1))

private def intercalate (u : List ℕ) : List (List (List ℕ)) → List (List ℕ)
  | [] => []
  | b :: bs => b ++ bs.flatMap fun c => u :: c

private theorem flatMap_cons_intercalate (u : List ℕ) (bs : List (List (List ℕ)))
    (hb : bs ≠ []) :
    bs.flatMap (fun b => u :: b) = [u] ++ intercalate u bs := by
  cases bs with
  | nil => exact (hb rfl).elim
  | cons b bs => simp [intercalate]

private theorem intercalate_cons_nonempty (u : List ℕ) (b : List (List ℕ))
    (bs : List (List (List ℕ))) (hb : bs ≠ []) :
    intercalate u (b :: bs) = b ++ [u] ++ intercalate u bs := by
  cases bs with
  | nil => exact (hb rfl).elim
  | cons c cs => simp [intercalate, List.append_assoc]

private theorem intercalate_append (u : List ℕ) (bs cs : List (List (List ℕ)))
    (hb : bs ≠ []) (hc : cs ≠ []) :
    intercalate u (bs ++ cs) = intercalate u bs ++ [u] ++ intercalate u cs := by
  induction bs with
  | nil => exact (hb rfl).elim
  | cons b bs ih =>
    cases bs with
    | nil =>
      simp only [List.singleton_append]
      rw [intercalate_cons_nonempty u b cs hc]
      simp [intercalate]
    | cons c cs' =>
      rw [List.cons_append]
      rw [intercalate_cons_nonempty u b (c :: cs' ++ cs) (List.cons_ne_nil _ _)]
      rw [intercalate_cons_nonempty u b (c :: cs') (List.cons_ne_nil _ _)]
      rw [ih (List.cons_ne_nil c cs')]
      simp only [List.append_assoc]

private theorem intercalate_append_u (u : List ℕ) (bs : List (List (List ℕ)))
    (hb : bs ≠ []) :
    intercalate u bs ++ [u] = bs.flatMap fun b => b ++ [u] := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    cases bs with
    | nil => simp [intercalate]
    | cons c cs =>
      have hbs : (c :: cs) ≠ [] := List.cons_ne_nil _ _
      rw [intercalate_cons_nonempty u b (c :: cs) hbs]
      rw [List.append_assoc, ih hbs]
      simp only [List.flatMap_cons, List.append_assoc]

private def recordBlocks (cs : List (Record Groups)) (u : List ℕ) (k : ℕ) :
    List (List (List ℕ)) :=
  cs.mapIdx fun i r => r.tree.vertexContour.map fun v => (u ++ [k + i]) ++ v

private theorem recordBlocks_append (cs₁ cs₂ : List (Record Groups)) (u : List ℕ) (k : ℕ) :
    recordBlocks (cs₁ ++ cs₂) u k =
      recordBlocks cs₁ u k ++ recordBlocks cs₂ u (k + cs₁.length) := by
  simp only [recordBlocks, List.mapIdx_append]
  congr 1
  apply mapIdx_congr
  intro i r
  apply congrArg (r.tree.vertexContour.map)
  funext v
  rw [show k + (i + cs₁.length) = k + cs₁.length + i by omega]

private theorem recordBlocks_ne_nil (cs : List (Record Groups)) (h : cs ≠ [])
    (u : List ℕ) (k : ℕ) : recordBlocks cs u k ≠ [] := by
  intro hnil
  have hcs : cs = [] := by
    simpa [recordBlocks] using (List.mapIdx_eq_nil_iff.mp hnil)
  exact h hcs

private theorem vertexContour_node_relabel (ts : List PlaneTree) (u : List ℕ) (k : ℕ) :
    (PlaneTree.node ts).vertexContour.map (relabelAddress u k) =
      u :: (ts.mapIdx fun j t =>
        (t.vertexContour.map fun v => (u ++ [k + j]) ++ v) ++ [u]).flatten := by
  rw [vertexContour_node, List.map_cons, relabelAddress_nil]
  congr 1
  rw [List.map_flatten]
  congr 1
  rw [map_mapIdx]
  apply mapIdx_congr
  intro i t
  rw [List.map_append, List.map_map]
  congr 1
  apply congrArg (t.vertexContour.map)
  funext v
  exact relabelAddress_cons u k i v


private theorem plain_vertexContour_map (s : Stem) (u : List ℕ) (k : ℕ) :
    (s.plain.tree.vertexContour).map (relabelAddress u k) =
      u :: (recordBlocks s.unroll.2 u k).flatMap fun b => b ++ [u] := by
  have htree : s.plain.tree = PlaneTree.node (s.unroll.2.map Record.tree) := rfl
  rw [htree, vertexContour_node_relabel]
  congr 1
  rw [mapIdx_map]
  rw [flatten_mapIdx_append (l := s.unroll.2)
    (f := fun i r => r.tree.vertexContour.map fun v => (u ++ [k + i]) ++ v) (v := [u])]
  rfl

mutual
  private def stemContourL : Stem → ℤ → List ℕ → ℕ → List (List ℕ × ℤ)
    | .stop, z, u, _ => [(u, z)]
    | .more x g r, z, u, k =>
        (u, z) :: (branchContourL g z (z + (if x then (1 : ℤ) else 0)) u k ++
          stemContourL r z u (k + g.leaves))

  private def branchContourL : Branch → ℤ → ℤ → List ℕ → ℕ → List (List ℕ × ℤ)
    | .tip b s, _, y, u, k =>
        stemContourL s (y - (if b then (1 : ℤ) else 0)) (u ++ [k]) 0
    | .fork g h, z, y, u, k =>
        branchContourL g z y u k ++ [(u, z)] ++
          branchContourL h z y u (k + g.leaves)
end

private theorem stem_word_stop (z : ℤ) (u a : List ℕ) (k : ℕ) :
    Stem.word .stop z u a k = [.orig u a z] := rfl

private theorem stem_word_more (x : Bool) (g : Branch) (r : Stem) (z : ℤ)
    (u a : List ℕ) (k : ℕ) :
    Stem.word (.more x g r) z u a k =
      .orig u (a ++ 1 :: r.last) z ::
        (Branch.word g z (z + if x then (1 : ℤ) else 0) u (a ++ [0]) k ++
          Stem.word r z u (a ++ [1]) (k + g.leaves)) := rfl

private theorem branch_word_tip (b : Bool) (s : Stem) (z y : ℤ)
    (u a : List ℕ) (k : ℕ) :
    Branch.word (.tip b s) z y u a k =
      .mid (a ++ [1]) y ::
        (Stem.word s (y - if b then (1 : ℤ) else 0) (u ++ [k]) (a ++ [0]) 0 ++
          [.mid (a ++ [1]) y]) := rfl

private theorem branch_word_fork (g h : Branch) (z y : ℤ)
    (u a : List ℕ) (k : ℕ) :
    Branch.word (.fork g h) z y u a k =
      .mid (a ++ [2]) y ::
        (Branch.word g z y u (a ++ [0]) k ++ .miss u z ::
          (Branch.word h z y u (a ++ [1]) (k + g.leaves) ++ [.mid (a ++ [2]) y])) := rfl

private theorem filterMap_contour_orig_cons (u a : List ℕ) (z : ℤ) (l : List Letter) :
    List.filterMap Letter.contour (Letter.orig u a z :: l) =
      (u, z) :: List.filterMap Letter.contour l := rfl

private theorem filterMap_contour_mid_cons (a : List ℕ) (z : ℤ) (l : List Letter) :
    List.filterMap Letter.contour (Letter.mid a z :: l) =
      List.filterMap Letter.contour l := rfl

private theorem filterMap_contour_miss_cons (u : List ℕ) (z : ℤ) (l : List Letter) :
    List.filterMap Letter.contour (Letter.miss u z :: l) =
      (u, z) :: List.filterMap Letter.contour l := rfl

private theorem letter_contour_orig (u a : List ℕ) (z : ℤ) :
    Letter.contour (.orig u a z) = some (u, z) := rfl

private theorem letter_contour_mid (a : List ℕ) (z : ℤ) :
    Letter.contour (.mid a z) = none := rfl

private theorem letter_contour_miss (u : List ℕ) (z : ℤ) :
    Letter.contour (.miss u z) = some (u, z) := rfl

private theorem stem_word_contour (s : Stem) :
    ∀ (z : ℤ) (u a : List ℕ) (k : ℕ),
      (Stem.word s z u a k).filterMap Letter.contour = stemContourL s z u k := by
  refine stem_induction
    (P := fun s => ∀ z u a k,
      (Stem.word s z u a k).filterMap Letter.contour = stemContourL s z u k)
    (Q := fun g => ∀ z y u a k,
      (Branch.word g z y u a k).filterMap Letter.contour = branchContourL g z y u k)
    ?_ ?_ ?_ ?_ s
  · intro z u a k
    rw [stem_word_stop, filterMap_contour_orig_cons]
    rfl
  · intro up g r hg hr z u a k
    rw [stem_word_more, filterMap_contour_orig_cons, List.filterMap_append, hg]
    simp [stemContourL, hr]
  · intro down child hc z y u a k
    rw [branch_word_tip, filterMap_contour_mid_cons, List.filterMap_append, hc]
    simp [branchContourL, filterMap_contour_mid_cons]
  · intro left right hl hr z y u a k
    rw [branch_word_fork, filterMap_contour_mid_cons, List.filterMap_append, hl]
    rw [filterMap_contour_miss_cons, List.filterMap_append, hr]
    simp [branchContourL, filterMap_contour_mid_cons]

private theorem stemContourL_fst (s : Stem) :
    ∀ (z : ℤ) (u : List ℕ) (k : ℕ),
      (stemContourL s z u k).map Prod.fst =
        u :: (recordBlocks s.unroll.2 u k).flatMap fun b => b ++ [u] := by
  refine stem_induction
    (P := fun s => ∀ z u k, (stemContourL s z u k).map Prod.fst =
      u :: (recordBlocks s.unroll.2 u k).flatMap fun b => b ++ [u])
    (Q := fun g => ∀ z y u k, (branchContourL g z y u k).map Prod.fst =
      intercalate u (recordBlocks g.unroll.2 u k))
    ?_ ?_ ?_ ?_ s
  · intro z u k
    simp [stemContourL, Stem.unroll, recordBlocks]
  · intro up g r hg hr z u k
    have hglen : (Branch.unroll g).2.length = g.leaves := branch_length_unroll_children g
    have hgne : recordBlocks (Branch.unroll g).2 u k ≠ [] := by
      apply recordBlocks_ne_nil
      have hpos : 0 < (Branch.unroll g).2.length := by
        rw [branch_length_unroll_children g]
        exact Branch.leaves_pos g
      exact List.length_pos_iff.mp hpos
    have hreq : recordBlocks (Stem.unroll (.more up g r)).2 u k =
        recordBlocks (Branch.unroll g).2 u k ++
          recordBlocks (Stem.unroll r).2 u (k + g.leaves) := by
      simp only [Stem.unroll, recordBlocks_append]
      rw [hglen]
    simp only [stemContourL, List.map_cons, List.map_append, hg, hr]
    rw [hreq, List.flatMap_append]
    change u :: (intercalate u (recordBlocks (Branch.unroll g).2 u k) ++
      ([u] ++ (recordBlocks (Stem.unroll r).2 u (k + g.leaves)).flatMap
        (fun b => b ++ [u]))) =
      u :: ((recordBlocks (Branch.unroll g).2 u k).flatMap (fun b => b ++ [u]) ++
        (recordBlocks (Stem.unroll r).2 u (k + g.leaves)).flatMap (fun b => b ++ [u]))
    rw [← List.append_assoc, intercalate_append_u u _ hgne]
  · intro down child hc z y u k
    simp only [branchContourL, hc]
    have hplain := plain_vertexContour_map child (u ++ [k]) 0
    have hmap : List.map (relabelAddress (u ++ [k]) 0) child.plain.tree.vertexContour =
        List.map (fun v => (u ++ [k]) ++ v) child.plain.tree.vertexContour := by
      apply List.map_congr_left
      intro v _
      exact relabelAddress_zero (u ++ [k]) v
    rw [hmap] at hplain
    simpa [Stem.plain, Branch.unroll, recordBlocks, List.mapIdx_singleton, intercalate]
      using hplain.symm
  · intro left right hl hr z y u k
    have hglen : (Branch.unroll left).2.length = left.leaves := branch_length_unroll_children left
    have hglen' : (Branch.unroll right).2.length = right.leaves :=
      branch_length_unroll_children right
    have hgne : recordBlocks (Branch.unroll left).2 u k ≠ [] := by
      apply recordBlocks_ne_nil
      have hpos : 0 < (Branch.unroll left).2.length := by
        rw [branch_length_unroll_children left]
        exact Branch.leaves_pos left
      exact List.length_pos_iff.mp hpos
    have hhne : recordBlocks (Branch.unroll right).2 u (k + left.leaves) ≠ [] := by
      apply recordBlocks_ne_nil
      have hpos : 0 < (Branch.unroll right).2.length := by
        rw [branch_length_unroll_children right]
        exact Branch.leaves_pos right
      exact List.length_pos_iff.mp hpos
    have hreq : recordBlocks (Branch.unroll (.fork left right)).2 u k =
        recordBlocks (Branch.unroll left).2 u k ++
          recordBlocks (Branch.unroll right).2 u (k + left.leaves) := by
      simp only [Branch.unroll, recordBlocks_append]
      rw [hglen]
    simp only [branchContourL, List.map_append, List.map_cons, List.map_nil, hl, hr]
    rw [hreq, intercalate_append u _ _ hgne hhne]


private theorem increments_append (a b : Groups) :
    increments (a ++ b) = increments a ++ increments b := by
  induction a with
  | nil => simp [increments]
  | cons g a ih =>
    change groupIncrements g ++ increments (a ++ b) =
      (groupIncrements g ++ increments a) ++ increments b
    rw [ih, List.append_assoc]

private theorem groupIncrements_length (x : Bool) (gt : GroupTree) :
    (groupIncrements (x, gt)).length = gt.steps.length := by
  simp [groupIncrements]

private theorem getD_eq_getElem' {α : Type} (l : List α) (d : α) {i : ℕ}
    (hi : i < l.length) : l.getD i d = l[i] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem groupIncrements_getD (x : Bool) (gt : GroupTree) (j : ℕ)
    (hj : j < gt.steps.length) :
    (groupIncrements (x, gt)).getD j 0 =
      (if x then (1 : ℤ) else 0) + gt.steps.getD j 0 := by
  rw [getD_eq_getElem' _ 0 (by simpa [groupIncrements] using hj)]
  rw [getD_eq_getElem' _ 0 hj]
  simp [groupIncrements]

private theorem branch_groupIncrements_length (x : Bool) (g : Branch) :
    (groupIncrements (x, (Branch.unroll g).1)).length = (Branch.unroll g).2.length := by
  rw [groupIncrements_length, branch_unroll_fst_steps, branch_length_stepList,
    branch_length_unroll_children]

private theorem branch_groupIncrements_getD (x : Bool) (g : Branch) (j : ℕ)
    (hj : j < (Branch.unroll g).2.length) :
    (groupIncrements (x, (Branch.unroll g).1)).getD j 0 =
      (if x then (1 : ℤ) else 0) + g.stepList.getD j 0 := by
  have hlen : j < (Branch.unroll g).1.steps.length := by
    simpa [branch_unroll_fst_steps, branch_length_stepList,
      branch_length_unroll_children] using hj
  rw [groupIncrements_getD x _ j hlen, branch_unroll_fst_steps]

private theorem increments_snoc_length (pref : Groups) (x : Bool) (g : Branch) :
    (increments (pref ++ [(x, (Branch.unroll g).1)])).length =
      (increments pref).length + g.leaves := by
  rw [increments_append]
  have hg : (groupIncrements (x, (Branch.unroll g).1)).length = g.leaves := by
    rw [groupIncrements_length, branch_unroll_fst_steps, branch_length_stepList]
  simp only [increments, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.length_append, List.length_nil, Nat.add_zero, hg]

private theorem getD_increments_prefix_group (pref : Groups) (x : Bool) (gt : GroupTree)
    (rest : Groups) (j : ℕ) (hj : j < (groupIncrements (x, gt)).length) :
    (increments (pref ++ (x, gt) :: rest)).getD ((increments pref).length + j) 0 =
      (groupIncrements (x, gt)).getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rw [show pref ++ (x, gt) :: rest = pref ++ ((x, gt) :: rest) from rfl,
    increments_append]
  change ((increments pref ++ (groupIncrements (x, gt) ++ increments rest))[
      (increments pref).length + j]?).getD 0 =
    ((groupIncrements (x, gt))[j]?).getD 0
  rw [List.getElem?_append_right (Nat.le_add_right _ _)]
  rw [show (increments pref).length + j - (increments pref).length = j by omega]
  rw [List.getElem?_append_left hj]


private theorem getD_append_left' {α : Type} (a b : List α) (d : α) {i : ℕ}
    (hi : i < a.length) : (a ++ b).getD i d = a.getD i d := by
  rw [getD_eq_getElem' _ _ (by rw [List.length_append]; omega)]
  rw [getD_eq_getElem' _ _ hi]
  rw [List.getElem_append_left hi]

private theorem getD_append_right' {α : Type} (a b : List α) (d : α) {i : ℕ}
    (hi : i < b.length) : (a ++ b).getD (a.length + i) d = b.getD i d := by
  rw [getD_eq_getElem' _ _ (by rw [List.length_append]; omega)]
  rw [getD_eq_getElem' _ _ hi]
  rw [List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]

private theorem labelAt_eq_label {N : ℕ} (T : DecoratedTree N) {u : List ℕ}
    (hu : T.tree.IsVertex u) :
    labelAt T u = T.label ⟨u, hu⟩ := by
  obtain ⟨t, ht⟩ := hu
  rw [labelAt_eq T ht]

private theorem decorAt_eq_decor {N : ℕ} (T : DecoratedTree N) {u : List ℕ}
    (hu : T.tree.IsVertex u) :
    decorAt T u = (T.decoration ⟨u, hu⟩).1 := by
  obtain ⟨t, ht⟩ := hu
  rw [decorAt_eq T ht]

private structure StemMatch {N : ℕ} (T : DecoratedTree N) (u : List ℕ) (k : ℕ) (z : ℤ)
    (s : Stem) (pref : Groups) : Prop where
  isVertex : T.tree.IsVertex u
  label_u : labelAt T u = z
  dec_eq : decorAt T u = pref ++ s.unroll.1
  off_eq : k = (increments pref).length
  child : ∀ j (hj : j < s.unroll.2.length),
    SubMatch T (u ++ [k + j]) (s.unroll.2[j])

private structure BranchMatch {N : ℕ} (T : DecoratedTree N) (u : List ℕ) (k : ℕ) (z y : ℤ)
    (g : Branch) : Prop where
  isVertex : T.tree.IsVertex u
  label_u : labelAt T u = z
  child : ∀ j (hj : j < g.unroll.2.length),
    SubMatch T (u ++ [k + j]) (g.unroll.2[j])
  label_child : ∀ j (_hj : j < g.unroll.2.length),
    labelAt T (u ++ [k + j]) = y + g.stepList.getD j 0

private theorem stemMatch_of_subMatch {N : ℕ} (T : DecoratedTree N) {u : List ℕ}
    {s : Stem} (h : SubMatch T u s.plain) {z : ℤ} (hz : labelAt T u = z) :
    StemMatch T u 0 z s [] := by
  have h' : SubMatch T u (recordNode s.unroll.1 s.unroll.2) := by
    simpa [Stem.plain, closeRoot] using h
  have hwf : ∀ r ∈ s.unroll.2, RecordWF r := (stem_wf_plain_and_unroll s).2
  have hdec := subMatch_recordNode T h' hwf
  refine ⟨⟨s.plain.tree, h.fringe⟩, hz, ?_, rfl, ?_⟩
  · simpa using hdec.1.symm
  · intro j hj
    simpa [Nat.zero_add] using hdec.2 j hj

private theorem labelAt_group_child {N : ℕ} (T : DecoratedTree N) {u : List ℕ}
    (hu : T.tree.IsVertex u) {pref : Groups} {x : Bool} {g : Branch} {rest : Groups}
    {k j : ℕ}
    (hdec : (T.decoration ⟨u, hu⟩).1 =
      pref ++ (x, (Branch.unroll g).1) :: rest)
    (hk : k = (increments pref).length)
    (hj : j < (Branch.unroll g).2.length)
    (hchild : T.tree.IsVertex (u ++ [k + j])) :
    labelAt T (u ++ [k + j]) =
      T.label ⟨u, hu⟩ + (if x then (1 : ℤ) else 0) + g.stepList.getD j 0 := by
  have hglen : j < (groupIncrements (x, (Branch.unroll g).1)).length := by
    rw [groupIncrements_length, branch_unroll_fst_steps, branch_length_stepList,
      ← branch_length_unroll_children]
    exact hj
  let uv : T.tree.Vertex := ⟨u, hu⟩
  have hout : k + j < outdegree uv := by
    have hprop := (T.decoration uv).property
    change (increments (T.decoration uv).1).length = outdegree uv at hprop
    rw [hdec] at hprop
    rw [show pref ++ (x, (Branch.unroll g).1) :: rest =
      pref ++ ((x, (Branch.unroll g).1) :: rest) from rfl] at hprop
    rw [increments_append] at hprop
    change (increments pref ++
      (groupIncrements (x, (Branch.unroll g).1) ++ increments rest)).length =
        outdegree uv at hprop
    rw [List.length_append, List.length_append, ← hk] at hprop
    omega
  let i : Fin (outdegree uv) := ⟨k + j, hout⟩
  have hlabelAt : labelAt T (u ++ [k + j]) = T.label (childVertex uv i) := by
    obtain ⟨t, ht⟩ := hchild
    rw [labelAt_eq T ht]
    apply congrArg T.label
    apply Subtype.ext
    simp [childVertex, uv, i]
  rw [hlabelAt, T.label_child uv i]
  change T.label uv + (increments (T.decoration uv).1).getD (k + j) 0 =
    T.label ⟨u, hu⟩ + (if x then (1 : ℤ) else 0) + g.stepList.getD j 0
  have hdecuv : (T.decoration uv).1 = pref ++ (x, (Branch.unroll g).1) :: rest := hdec
  rw [hdecuv]
  have hget := getD_increments_prefix_group pref x (Branch.unroll g).1 rest j hglen
  rw [← hk] at hget
  rw [hget, branch_groupIncrements_getD x g j hj]
  change T.label uv + ((if x then (1 : ℤ) else 0) + g.stepList.getD j 0) =
    T.label ⟨u, hu⟩ + (if x then (1 : ℤ) else 0) + g.stepList.getD j 0
  rw [show T.label uv = T.label ⟨u, hu⟩ from rfl]
  ring


private theorem stem_unroll_more_fst (x : Bool) (g : Branch) (r : Stem) :
    (Stem.unroll (.more x g r)).1 =
      (x, (Branch.unroll g).1) :: (Stem.unroll r).1 := rfl

private theorem stem_unroll_more_snd (x : Bool) (g : Branch) (r : Stem) :
    (Stem.unroll (.more x g r)).2 =
      (Branch.unroll g).2 ++ (Stem.unroll r).2 := rfl

private theorem branchMatch_of_stemMatch_more {N : ℕ} (T : DecoratedTree N) {u : List ℕ}
    {k : ℕ} {z : ℤ} {x : Bool} {g : Branch} {r : Stem} {pref : Groups}
    (hm : StemMatch T u k z (.more x g r) pref) :
    BranchMatch T u k z (z + (if x then (1 : ℤ) else 0)) g := by
  refine ⟨hm.isVertex, hm.label_u, ?_, ?_⟩
  · intro j hj
    have hs : j < (Stem.unroll (.more x g r)).2.length := by
      rw [stem_unroll_more_snd, List.length_append]
      omega
    have hsub := hm.child j hs
    have hget : (Stem.unroll (.more x g r)).2[j] = (Branch.unroll g).2[j] := by
      change ((Branch.unroll g).2 ++ (Stem.unroll r).2)[j] = (Branch.unroll g).2[j]
      exact List.getElem_append_left hj
    rw [hget] at hsub
    exact hsub
  · intro j hj
    have hs : j < (Stem.unroll (.more x g r)).2.length := by
      rw [stem_unroll_more_snd, List.length_append]
      omega
    have hsub := hm.child j hs
    have hget : (Stem.unroll (.more x g r)).2[j] = (Branch.unroll g).2[j] := by
      change ((Branch.unroll g).2 ++ (Stem.unroll r).2)[j] = (Branch.unroll g).2[j]
      exact List.getElem_append_left hj
    rw [hget] at hsub
    have hchild : T.tree.IsVertex (u ++ [k + j]) := ⟨_, hsub.fringe⟩
    have hdec : (T.decoration ⟨u, hm.isVertex⟩).1 =
        pref ++ (x, (Branch.unroll g).1) :: (Stem.unroll r).1 := by
      rw [← decorAt_eq_decor T hm.isVertex]
      simpa [stem_unroll_more_fst] using hm.dec_eq
    have hl := labelAt_group_child T hm.isVertex hdec hm.off_eq hj hchild
    have hlu : T.label ⟨u, hm.isVertex⟩ = z := by
      rw [← labelAt_eq_label T hm.isVertex]
      exact hm.label_u
    rw [hl, hlu]

private theorem stemMatch_rest_of_more {N : ℕ} (T : DecoratedTree N) {u : List ℕ}
    {k : ℕ} {z : ℤ} {x : Bool} {g : Branch} {r : Stem} {pref : Groups}
    (hm : StemMatch T u k z (.more x g r) pref) :
    StemMatch T u (k + g.leaves) z r (pref ++ [(x, (Branch.unroll g).1)]) := by
  refine ⟨hm.isVertex, hm.label_u, ?_, ?_, ?_⟩
  · rw [hm.dec_eq, stem_unroll_more_fst]
    simp only [List.append_assoc, List.singleton_append]
  · rw [hm.off_eq, increments_snoc_length]
  · intro j hj
    have hglen : (Branch.unroll g).2.length = g.leaves := branch_length_unroll_children g
    have hj' : (Branch.unroll g).2.length + j <
        (Stem.unroll (.more x g r)).2.length := by
      rw [stem_unroll_more_snd, List.length_append]
      omega
    have hsub := hm.child ((Branch.unroll g).2.length + j) hj'
    have hget : (Stem.unroll (.more x g r)).2[(Branch.unroll g).2.length + j] =
        (Stem.unroll r).2[j] := by
      simp only [stem_unroll_more_snd, List.getElem_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
    rw [hget] at hsub
    have haddr : k + ((Branch.unroll g).2.length + j) = k + g.leaves + j := by
      rw [hglen]
      omega
    rw [haddr] at hsub
    exact hsub

private theorem branchMatch_fork_left {N : ℕ} (T : DecoratedTree N) {u : List ℕ}
    {k : ℕ} {z y : ℤ} {g h : Branch}
    (hm : BranchMatch T u k z y (.fork g h)) :
    BranchMatch T u k z y g := by
  refine ⟨hm.isVertex, hm.label_u, ?_, ?_⟩
  · intro j hj
    have hs : j < (Branch.unroll (.fork g h)).2.length := by
      rw [show (Branch.unroll (.fork g h)).2 =
        (Branch.unroll g).2 ++ (Branch.unroll h).2 from rfl, List.length_append]
      omega
    have hsub := hm.child j hs
    have hget : (Branch.unroll (.fork g h)).2[j] = (Branch.unroll g).2[j] := by
      change ((Branch.unroll g).2 ++ (Branch.unroll h).2)[j] = (Branch.unroll g).2[j]
      exact List.getElem_append_left hj
    rw [hget] at hsub
    exact hsub
  · intro j hj
    have hs : j < (Branch.unroll (.fork g h)).2.length := by
      rw [show (Branch.unroll (.fork g h)).2 =
        (Branch.unroll g).2 ++ (Branch.unroll h).2 from rfl, List.length_append]
      omega
    have hlc := hm.label_child j hs
    have hlen : j < g.stepList.length := by
      simpa [branch_length_stepList, branch_length_unroll_children] using hj
    rw [show Branch.stepList (.fork g h) = g.stepList ++ h.stepList from rfl,
      getD_append_left' g.stepList h.stepList 0 hlen] at hlc
    exact hlc

private theorem branchMatch_fork_right {N : ℕ} (T : DecoratedTree N) {u : List ℕ}
    {k : ℕ} {z y : ℤ} {g h : Branch}
    (hm : BranchMatch T u k z y (.fork g h)) :
    BranchMatch T u (k + g.leaves) z y h := by
  refine ⟨hm.isVertex, hm.label_u, ?_, ?_⟩
  · intro j hj
    have hglen : (Branch.unroll g).2.length = g.leaves := branch_length_unroll_children g
    have hj' : (Branch.unroll g).2.length + j <
        (Branch.unroll (.fork g h)).2.length := by
      rw [show (Branch.unroll (.fork g h)).2 =
        (Branch.unroll g).2 ++ (Branch.unroll h).2 from rfl, List.length_append]
      omega
    have hsub := hm.child ((Branch.unroll g).2.length + j) hj'
    have hget : (Branch.unroll (.fork g h)).2[(Branch.unroll g).2.length + j] =
        (Branch.unroll h).2[j] := by
      simp only [show (Branch.unroll (.fork g h)).2 =
        (Branch.unroll g).2 ++ (Branch.unroll h).2 from rfl,
        List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rw [hget] at hsub
    have haddr : k + ((Branch.unroll g).2.length + j) = k + g.leaves + j := by
      rw [hglen]
      omega
    rw [haddr] at hsub
    exact hsub
  · intro j hj
    have hglen : (Branch.unroll g).2.length = g.leaves := branch_length_unroll_children g
    have hstlen : g.stepList.length = (Branch.unroll g).2.length := by
      simp [branch_length_stepList, branch_length_unroll_children]
    have hj' : (Branch.unroll g).2.length + j <
        (Branch.unroll (.fork g h)).2.length := by
      rw [show (Branch.unroll (.fork g h)).2 =
        (Branch.unroll g).2 ++ (Branch.unroll h).2 from rfl, List.length_append]
      omega
    have hlc := hm.label_child ((Branch.unroll g).2.length + j) hj'
    have hlen : j < h.stepList.length := by
      simpa [branch_length_stepList, branch_length_unroll_children] using hj
    rw [show Branch.stepList (.fork g h) = g.stepList ++ h.stepList from rfl] at hlc
    rw [show (Branch.unroll g).2.length + j = g.stepList.length + j by
      rw [hstlen]] at hlc
    rw [getD_append_right' g.stepList h.stepList 0 hlen] at hlc
    have haddr : k + (g.stepList.length + j) = k + g.leaves + j := by
      rw [hstlen, hglen]
      omega
    rw [haddr] at hlc
    exact hlc

private theorem stemMatch_of_branchMatch_tip {N : ℕ} (T : DecoratedTree N) {u : List ℕ}
    {k : ℕ} {z y : ℤ} {b : Bool} {s : Stem}
    (hm : BranchMatch T u k z y (.tip b s)) :
    StemMatch T (u ++ [k]) 0 (y - (if b then (1 : ℤ) else 0)) s [] := by
  have hlen : 0 < (Branch.unroll (.tip b s)).2.length := by simp [Branch.unroll]
  have hsub := hm.child 0 hlen
  have hsb : SubMatch T (u ++ [k]) s.plain := by
    simpa [Stem.plain, Branch.unroll, Nat.add_zero] using hsub
  have hlc := hm.label_child 0 hlen
  have hz : labelAt T (u ++ [k]) = y - (if b then (1 : ℤ) else 0) := by
    rw [Nat.add_zero] at hlc
    rw [hlc]
    simp only [Branch.stepList, List.getD_cons_zero]
    split_ifs <;> ring
  exact stemMatch_of_subMatch T hsb hz

private theorem stemContourL_labels {N : ℕ} (T : DecoratedTree N) (s : Stem) :
    ∀ (z : ℤ) (u : List ℕ) (k : ℕ) (pref : Groups),
      StemMatch T u k z s pref →
      stemContourL s z u k =
        ((stemContourL s z u k).map Prod.fst).map fun v => (v, labelAt T v) := by
  refine stem_induction
    (P := fun s => ∀ z u k pref, StemMatch T u k z s pref →
      stemContourL s z u k =
        ((stemContourL s z u k).map Prod.fst).map fun v => (v, labelAt T v))
    (Q := fun g => ∀ z y u k, BranchMatch T u k z y g →
      branchContourL g z y u k =
        ((branchContourL g z y u k).map Prod.fst).map fun v => (v, labelAt T v))
    ?_ ?_ ?_ ?_ s
  · intro z u k pref hm
    simp [stemContourL, hm.label_u]
  · intro up g r hg hr z u k pref hm
    have hmg := branchMatch_of_stemMatch_more T hm
    have hmr := stemMatch_rest_of_more T hm
    have hgl := hg z (z + (if up then (1 : ℤ) else 0)) u k hmg
    have hr' := hr z u (k + g.leaves) (pref ++ [(up, (Branch.unroll g).1)]) hmr
    simp only [stemContourL]
    rw [hgl, hr']
    simp only [List.map_cons, List.map_append, List.map_map, Function.comp_def]
    simp [hm.label_u]
  · intro down child hc z y u k hm
    have hms := stemMatch_of_branchMatch_tip T hm
    have hci := hc (y - (if down then (1 : ℤ) else 0)) (u ++ [k]) 0 [] hms
    simpa [branchContourL] using hci
  · intro left right hl hr z y u k hm
    have hml := branchMatch_fork_left T hm
    have hmr := branchMatch_fork_right T hm
    have hil := hl z y u k hml
    have hir := hr z y u (k + left.leaves) hmr
    simp only [branchContourL]
    rw [hil, hir]
    simp [List.map_map, Function.comp_def, hm.label_u]


private def origOnly : Letter → Option Unit
  | .orig _ _ _ => some ()
  | _ => none

private theorem filterMap_origOnly_orig (u a : List ℕ) (z : ℤ) (l : List Letter) :
    (Letter.orig u a z :: l).filterMap origOnly = () :: l.filterMap origOnly := rfl

private theorem filterMap_origOnly_mid (a : List ℕ) (z : ℤ) (l : List Letter) :
    (Letter.mid a z :: l).filterMap origOnly = l.filterMap origOnly := rfl

private theorem filterMap_origOnly_miss (u : List ℕ) (z : ℤ) (l : List Letter) :
    (Letter.miss u z :: l).filterMap origOnly = l.filterMap origOnly := rfl

mutual
  private def stemOrig : Stem → ℕ
    | .stop => 1
    | .more _ g r => 1 + branchOrig g + stemOrig r

  private def branchOrig : Branch → ℕ
    | .tip _ s => stemOrig s
    | .fork g h => branchOrig g + branchOrig h
end

private theorem stem_origCount (s : Stem) :
    ∀ (z : ℤ) (u a : List ℕ) (k : ℕ),
      ((Stem.word s z u a k).filterMap origOnly).length = stemOrig s := by
  refine stem_induction
    (P := fun s => ∀ z u a k,
      ((Stem.word s z u a k).filterMap origOnly).length = stemOrig s)
    (Q := fun g => ∀ z y u a k,
      ((Branch.word g z y u a k).filterMap origOnly).length = branchOrig g)
    ?_ ?_ ?_ ?_ s
  · intro z u a k
    rw [stem_word_stop, filterMap_origOnly_orig]
    simp [stemOrig]
  · intro up g r hg hr z u a k
    rw [stem_word_more, filterMap_origOnly_orig, List.filterMap_append]
    simp only [List.length_cons, List.length_append]
    rw [hg, hr]
    simp [stemOrig]
    omega
  · intro down child hc z y u a k
    rw [branch_word_tip, filterMap_origOnly_mid, List.filterMap_append]
    simp only [List.length_append]
    rw [hc]
    simp [branchOrig, filterMap_origOnly_mid]
  · intro left right hl hr z y u a k
    rw [branch_word_fork, filterMap_origOnly_mid, List.filterMap_append]
    simp only [List.length_append]
    rw [hl, filterMap_origOnly_miss, List.filterMap_append]
    simp only [List.length_append]
    rw [hr]
    simp [branchOrig, filterMap_origOnly_mid]

private def groupCountRecord (r : Record Groups) : ℕ := (r.data.map List.length).sum

private theorem sum_map_length_flatMap (cs : List (Record Groups)) :
    ((cs.flatMap Record.data).map List.length).sum = (cs.map groupCountRecord).sum := by
  induction cs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, groupCountRecord]
    rw [ih]

private theorem groupCountRecord_recordNode (x : Groups) (cs : List (Record Groups)) :
    groupCountRecord (recordNode x cs) =
      x.length + (cs.map groupCountRecord).sum := by
  simp only [groupCountRecord, recordNode, List.map_cons, List.sum_cons]
  rw [sum_map_length_flatMap]

private theorem stem_branch_recordCount (s : Stem) :
    stemOrig s = s.plain.tree.size + groupCountRecord s.plain := by
  refine stem_induction
    (P := fun s => stemOrig s = s.plain.tree.size + groupCountRecord s.plain)
    (Q := fun g => branchOrig g =
      ((Branch.unroll g).2.map fun r => r.tree.size + groupCountRecord r).sum)
    ?_ ?_ ?_ ?_ s
  · simp [stemOrig, Stem.plain, closeRoot, recordNode, groupCountRecord, Stem.unroll]
  · intro up g r hg hr
    have hgc : groupCountRecord (Stem.plain (.more up g r)) =
        (1 + (Stem.unroll r).1.length) +
          ((Branch.unroll g).2.map groupCountRecord).sum +
          ((Stem.unroll r).2.map groupCountRecord).sum := by
      rw [show Stem.plain (.more up g r) =
        recordNode ((up, (Branch.unroll g).1) :: (Stem.unroll r).1)
          ((Branch.unroll g).2 ++ (Stem.unroll r).2) from rfl,
        groupCountRecord_recordNode]
      simp only [List.length_cons, List.map_append, List.sum_append]
      omega
    have hsize : (Stem.plain (.more up g r)).tree.size =
        1 + ((Branch.unroll g).2.map fun q => q.tree.size).sum +
          ((Stem.unroll r).2.map fun q => q.tree.size).sum := by
      simp [Stem.plain, closeRoot, recordNode, Stem.unroll, size_node, List.map_append,
        List.sum_append, List.map_map, Function.comp_def]
      omega
    have hr' : stemOrig r =
        (1 + ((Stem.unroll r).2.map fun q => q.tree.size).sum) +
          ((Stem.unroll r).1.length +
            ((Stem.unroll r).2.map groupCountRecord).sum) := by
      have hsize_r : r.plain.tree.size =
          1 + ((Stem.unroll r).2.map fun q => q.tree.size).sum := by
        simp [Stem.plain, closeRoot, recordNode, size_node, List.map_map,
          Function.comp_def]
      have hgc_r := groupCountRecord_recordNode (Stem.unroll r).1 (Stem.unroll r).2
      rw [hr, hsize_r]
      change (1 + ((Stem.unroll r).2.map fun q => q.tree.size).sum) +
        groupCountRecord (recordNode (Stem.unroll r).1 (Stem.unroll r).2) = _
      rw [hgc_r]
    have hsplit : ((Branch.unroll g).2.map fun q =>
        q.tree.size + groupCountRecord q).sum =
        ((Branch.unroll g).2.map fun q => q.tree.size).sum +
          ((Branch.unroll g).2.map groupCountRecord).sum := by
      rw [← List.sum_map_add]
    rw [stemOrig, hg, hsplit, hr', hsize, hgc]
    omega
  · intro down child hc
    simp only [branchOrig, Branch.unroll, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    exact hc
  · intro left right hl hr
    simp only [branchOrig, Branch.unroll, List.map_append, List.sum_append, hl, hr]

private theorem stem_recordCount (s : Stem) :
    stemOrig s = s.plain.tree.size + groupCountRecord s.plain :=
  stem_branch_recordCount s

private theorem groupCountRecord_decorations {N : ℕ} (T : DecoratedTree N) :
    groupCountRecord (decorations T) = T.groupCount := by
  rw [DecoratedTree.groupCount, finsum_eq_sum_of_fintype]
  simp only [groupCountRecord, decorations, List.map_ofFn]
  rw [Fin.sum_ofFn]
  rw [← Equiv.sum_comp T.tree.dfsEquiv
    (fun u : T.tree.Vertex => (T.decoration u).1.length)]
  rfl


private theorem labelAt_nil {N : ℕ} (T : DecoratedTree N) : labelAt T [] = 0 := by
  rw [labelAt_eq_label T (PlaneTree.isVertex_nil T.tree)]
  exact T.label_root

private theorem subMatch_of_decorations {N : ℕ} (T : DecoratedTree N) (s : Stem)
    (ht : decorations T = s.plain) : SubMatch T [] s.plain := by
  cases T with
  | mk tree size_eq decoration label label_root label_child =>
    have htree : tree = s.plain.tree := congrArg Record.tree ht
    subst htree
    refine ⟨rfl, ?_⟩
    have hdata : s.plain.data = List.ofFn fun i : Fin s.plain.tree.size =>
        (decoration (s.plain.tree.dfsEquiv i)).1 := by
      rw [← congrArg Record.data ht]
      rfl
    rw [hdata]
    simp only [preorderList]
    apply congrArg List.ofFn
    funext i
    have hdecor := decorAt_eq_decor
      ({ tree := s.plain.tree
         size_eq := size_eq
         decoration := decoration
         label := label
         label_root := label_root
         label_child := label_child } : DecoratedTree N)
      (s.plain.tree.dfsEquiv i).2
    have hv : (⟨(s.plain.tree.dfsEquiv i).1,
        (s.plain.tree.dfsEquiv i).2⟩ : s.plain.tree.Vertex) =
        s.plain.tree.dfsEquiv i := Subtype.ext rfl
    simp only [List.nil_append]
    rw [hdecor, ← hv]

private theorem contour_pairs_eq_ofFn {N : ℕ} (T : DecoratedTree N) :
    T.tree.vertexContour.map (fun a => (a, labelAt T a)) =
      List.ofFn fun i : Fin (stopIndex N + 1) =>
        ((T.corner i).1, T.label (T.corner i)) := by
  apply List.ext_getElem
  · simp [length_vertexContour, T.size_eq, stopIndex]
  · intro i hi _
    have hi' : i < T.tree.vertexContour.length := by simpa using hi
    have hidx : i < stopIndex N + 1 := by
      simpa [length_vertexContour, T.size_eq, stopIndex] using hi'
    simp only [List.getElem_map, List.getElem_ofFn]
    have hcorner : (T.corner i).1 = T.tree.vertexContour[i] := by
      simp [DecoratedTree.corner, List.getElem?_eq_getElem hi']
    rw [← hcorner]
    rw [labelAt_eq_label T (T.corner i).2]
    congr 1


private theorem stemContourL_fst_nil (s : Stem) :
    (stemContourL s 0 [] 0).map Prod.fst = s.plain.tree.vertexContour := by
  rw [stemContourL_fst]
  have hplain := plain_vertexContour_map s [] 0
  rw [← hplain]
  rw [List.map_congr_left (fun v _ => by rw [relabelAddress_zero, List.nil_append])]
  simp

/-- The contour of the decorated tree, read by dropping the midpoint letters and keeping the
original and missing ones, is the list of pairs formed by the corner addresses and labels of `T`. -/
theorem word_contour {N : ℕ} (T : DecoratedTree N) (s : Stem) (ht : decorations T = s.plain) :
    (s.word 0 [] [] 0).filterMap Letter.contour =
      List.ofFn fun i : Fin (stopIndex N + 1) => ((T.corner i).1, T.label (T.corner i)) := by
  have hsub := subMatch_of_decorations T s ht
  have hm := stemMatch_of_subMatch T hsub (labelAt_nil T)
  rw [stem_word_contour s 0 [] [] 0]
  rw [stemContourL_labels T s 0 [] 0 [] hm]
  have htree : s.plain.tree = T.tree := (congrArg Record.tree ht).symm
  have hfst : (stemContourL s 0 [] 0).map Prod.fst = T.tree.vertexContour := by
    rw [stemContourL_fst_nil s, htree]
  rw [hfst]
  exact contour_pairs_eq_ofFn T

/-- The word of a stem has `N + T.groupCount` original letters. -/
theorem word_count {N : ℕ} (T : DecoratedTree N) (s : Stem) (ht : decorations T = s.plain) :
    ((s.word 0 [] [] 0).filterMap fun l => match l with
      | .orig _ _ _ => some () | _ => none).length = N + T.groupCount := by
  change ((s.word 0 [] [] 0).filterMap origOnly).length = N + T.groupCount
  rw [stem_origCount s 0 [] [] 0]
  rw [stem_recordCount s]
  have htree : s.plain.tree = T.tree := (congrArg Record.tree ht).symm
  have hsize : s.plain.tree.size = N := by
    rw [htree]
    exact T.size_eq
  have hgc : groupCountRecord s.plain = T.groupCount := by
    rw [← ht, groupCountRecord_decorations]
  rw [hsize, hgc]

end

end BrownianMap.TriCoding








