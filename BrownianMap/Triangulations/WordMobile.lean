/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.WordDefs
public import BrownianMap.Triangulations.RecordFacts
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxWhite
import all BGW.RandomMaps.LabelledMobileAuxContour

/-!
# The mobile read on the word

Filtering the common word by the mobile reading recovers the preorder rightmost-leaf view of the
mobile, including the marked midpoints selected by the profile.
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps

namespace BrownianMap.TriCoding

noncomputable section

/-! ## The projected preorder list of a record -/

private def recPairs (r : Record ℤ) (base : List ℕ) : List (List ℕ × ℤ) :=
  List.zipWith (fun a z => (base ++ a, z)) (projectedDFS r.tree) r.data

private theorem zipWith_flatten_blocks {α β γ : Type*} (f : α → β → γ) :
    ∀ (xs : List (List α)) (ys : List (List β)) (h : xs.length = ys.length),
      (∀ i (hi : i < xs.length),
        (xs[i]'hi).length = (ys[i]'(by rw [← h]; exact hi)).length) →
      List.zipWith f xs.flatten ys.flatten =
        (List.zipWith (fun a b => List.zipWith f a b) xs ys).flatten
  | [], [], _, _ => by simp
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, h, hb => by
      have h0 : x.length = y.length := hb 0 (by simp)
      have htail : xs.length = ys.length := by simpa using h
      have hb' : ∀ i (hi : i < xs.length),
          (xs[i]'hi).length = (ys[i]'(by rw [← htail]; exact hi)).length := by
        intro i hi
        have hbi := hb (i + 1) (by simp [hi])
        simpa only [List.getElem_cons_succ] using hbi
      rw [List.flatten_cons, List.flatten_cons, List.zipWith_append h0,
        zipWith_flatten_blocks f xs ys htail hb']
      simp

private theorem length_projectedDFS (t : PlaneTree) :
    (projectedDFS t).length = t.size := by
  simp [projectedDFS, length_vertices]

private theorem recPairs_recordNode (x : ℤ) (cs : List (Record ℤ))
    (hcs : ∀ r ∈ cs, r.data.length = r.tree.size) (base : List ℕ) :
    recPairs (recordNode x cs) base =
      (base ++ rightmostLeafAddress (recordNode x cs).tree, x) ::
        (cs.mapIdx fun j r =>
          List.zipWith (fun a z => (base ++ a, z))
            ((projectedDFS r.tree).map (j :: ·)) r.data).flatten := by
  unfold recPairs recordNode
  simp only [projectedDFS_node]
  have hts : (cs.map Record.tree).mapIdx
      (fun j t => (projectedDFS t).map (j :: ·)) =
      cs.mapIdx (fun j r => (projectedDFS r.tree).map (j :: ·)) := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp
  rw [hts]
  rw [List.zipWith_cons_cons]
  congr 1
  have hlen : (cs.mapIdx (fun j r => (projectedDFS r.tree).map (j :: ·))).length =
      (cs.map Record.data).length := by simp
  have hblocks : ∀ i (hi : i <
      (cs.mapIdx (fun j r => (projectedDFS r.tree).map (j :: ·))).length),
      ((cs.mapIdx (fun j r => (projectedDFS r.tree).map (j :: ·)))[i]'hi).length =
        ((cs.map Record.data)[i]'(by simpa using hi)).length := by
    intro i hi
    have hi' : i < cs.length := by simpa using hi
    simp only [List.getElem_mapIdx, List.getElem_map, List.length_map]
    rw [length_projectedDFS]
    exact (hcs cs[i] (List.getElem_mem hi')).symm
  rw [show cs.flatMap Record.data = (cs.map Record.data).flatten by
    rw [List.flatMap_def]]
  rw [zipWith_flatten_blocks _ _ _ hlen hblocks]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi' : i < cs.length := by simpa using hi
    simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_zipWith]

/-! ## The mobile view of the syntax tree -/

mutual
  private def stemView : Stem → ℤ → List ℕ → List (List ℕ × ℤ × Prop)
    | .stop, z, a => [(a, z, False)]
    | .more x g r, z, a =>
      (a ++ 1 :: r.last, z, False) ::
        (branchView g (z + if x then 1 else 0) (a ++ [0]) ++
          stemView r z (a ++ [1]))

  private def branchView : Branch → ℤ → List ℕ → List (List ℕ × ℤ × Prop)
    | .tip b s, y, a =>
      (a ++ [1], y, True) ::
        (stemView s (y - if b then 1 else 0) (a ++ [0]) ++ [(a ++ [1], y, True)])
    | .fork g h, y, a =>
      (a ++ [2], y, True) ::
        (branchView g y (a ++ [0]) ++
          branchView h y (a ++ [1]) ++ [(a ++ [2], y, True)])
end

mutual
  private theorem stem_word_filter (s : Stem) (z : ℤ) (u a : List ℕ) (k : ℕ) :
      (s.word z u a k).filterMap Letter.mobile = stemView s z a := by
    cases s with
    | stop => simp [Stem.word, stemView, Letter.mobile]
    | more x g r =>
      simp [Stem.word, stemView, Letter.mobile, List.filterMap_append,
        branch_word_filter g z (z + if x then 1 else 0) u (a ++ [0]) k,
        stem_word_filter r z u (a ++ [1]) (k + g.leaves)]

  private theorem branch_word_filter (g : Branch) (z y : ℤ) (u a : List ℕ) (k : ℕ) :
      (g.word z y u a k).filterMap Letter.mobile = branchView g y a := by
    cases g with
    | tip b s =>
      simp [Branch.word, branchView, Letter.mobile, List.filterMap_append,
        stem_word_filter s (y - if b then 1 else 0) (u ++ [k]) (a ++ [0]) 0]
    | fork g h =>
      have hmiss : Letter.mobile (Letter.miss u z) = none := rfl
      simp [Branch.word, branchView, Letter.mobile, List.filterMap_append,
        List.filterMap_cons_none hmiss,
        branch_word_filter g z y u (a ++ [0]) k,
        branch_word_filter h z y u (a ++ [1]) (k + g.leaves)]
end

private theorem WF_leaf_record (z : ℤ) : RecordWF (recordNode z []) := by
  simp [RecordWF, recordNode]

mutual
  private theorem WF_stem_collapse (s : Stem) (z : ℤ) : RecordWF (s.collapse z) := by
    cases s with
    | stop => simp [Stem.collapse, WF_leaf_record]
    | more x g r =>
      simp only [Stem.collapse]
      apply recordNode_wf
      intro r' hr'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr'
      rcases hr' with h | h
      · rw [h]; exact WF_branch_collapse g _
      · rw [h]; exact WF_stem_collapse r z

  private theorem WF_branch_collapse (g : Branch) (z : ℤ) : RecordWF (g.collapse z) := by
    cases g with
    | tip b s =>
      simp only [Branch.collapse]
      apply recordNode_wf
      intro r' hr'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr'
      rcases hr' with h | h
      · rw [h]; exact WF_stem_collapse s _
      · rw [h]; exact WF_leaf_record z
    | fork g h =>
      simp only [Branch.collapse]
      apply recordNode_wf
      intro r' hr'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr'
      rcases hr' with he | he | he
      · rw [he]; exact WF_branch_collapse g z
      · rw [he]; exact WF_branch_collapse h z
      · rw [he]; exact WF_leaf_record z
end

private theorem rightmost_node_zero : rightmostLeafAddress (PlaneTree.node []) = [] := rfl

private theorem rightmost_node_one (a : PlaneTree) :
    rightmostLeafAddress (PlaneTree.node [a]) = 0 :: rightmostLeafAddress a := by
  simpa using rightmostLeafAddress_node [] a

private theorem rightmost_node_two (a b : PlaneTree) :
    rightmostLeafAddress (PlaneTree.node [a, b]) = 1 :: rightmostLeafAddress b := by
  simpa using rightmostLeafAddress_node [a] b

private theorem rightmost_node_three (a b c : PlaneTree) :
    rightmostLeafAddress (PlaneTree.node [a, b, c]) = 2 :: rightmostLeafAddress c := by
  simpa using rightmostLeafAddress_node [a, b] c

private theorem stem_last_collapse : ∀ (s : Stem) (z : ℤ),
    s.last = rightmostLeafAddress (s.collapse z).tree
  | .stop, z => by simp [Stem.last, Stem.collapse, recordNode, rightmost_node_zero]
  | .more x g r, z => by
      simp [Stem.last, Stem.collapse, recordNode, rightmost_node_two, stem_last_collapse r z]

private theorem recPairs_prefixed (r : Record ℤ) (base : List ℕ) (j : ℕ) :
    List.zipWith (fun a z => (base ++ a, z))
      ((projectedDFS r.tree).map (j :: ·)) r.data = recPairs r (base ++ [j]) := by
  unfold recPairs
  rw [List.zipWith_map_left]
  apply List.ext_getElem
  · simp [length_projectedDFS]
  · intro i hi _
    simp only [List.getElem_zipWith]
    simp

private theorem recPairs_recordNode_two (x : ℤ) (r s : Record ℤ) (hr : RecordWF r)
    (hs : RecordWF s)
    (base : List ℕ) :
    recPairs (recordNode x [r, s]) base =
      (base ++ 1 :: rightmostLeafAddress s.tree, x) ::
        (recPairs r (base ++ [0]) ++ recPairs s (base ++ [1])) := by
  rw [recPairs_recordNode x [r, s] _ base]
  · simp [recordNode, rightmost_node_two, recPairs_prefixed r base 0, recPairs_prefixed s base 1]
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with h | h
    · rw [h]; exact hr
    · rw [h]; exact hs

private theorem recPairs_recordNode_three (x : ℤ) (r s t : Record ℤ)
    (hr : RecordWF r) (hs : RecordWF s) (ht : RecordWF t) (base : List ℕ) :
    recPairs (recordNode x [r, s, t]) base =
      (base ++ 2 :: rightmostLeafAddress t.tree, x) ::
        (recPairs r (base ++ [0]) ++
          recPairs s (base ++ [1]) ++ recPairs t (base ++ [2])) := by
  rw [recPairs_recordNode x [r, s, t] _ base]
  · simp [recordNode, List.append_assoc, rightmost_node_three,
      recPairs_prefixed r base 0, recPairs_prefixed s base 1, recPairs_prefixed t base 2]
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with h | h | h
    · rw [h]; exact hr
    · rw [h]; exact hs
    · rw [h]; exact ht

private theorem recPairs_recordNode_one (x : ℤ) (r : Record ℤ) (hr : RecordWF r)
    (base : List ℕ) :
    recPairs (recordNode x [r]) base =
      (base ++ 0 :: rightmostLeafAddress r.tree, x) :: recPairs r (base ++ [0]) := by
  rw [recPairs_recordNode x [r] _ base]
  · simp [recordNode, rightmost_node_one, recPairs_prefixed r base 0]
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rw [hq]; exact hr

private theorem recPairs_recordNode_zero (x : ℤ) (base : List ℕ) :
    recPairs (recordNode x []) base = [(base, x)] := by
  rw [recPairs_recordNode x [] _ base]
  · simp [recordNode, rightmost_node_zero]
  · simp

private def eraseFlag (p : List ℕ × ℤ × Prop) : List ℕ × ℤ := (p.1, p.2.1)

mutual
  private theorem stemView_pairs : ∀ (s : Stem) (z : ℤ) (a : List ℕ),
      (stemView s z a).map eraseFlag = recPairs (s.collapse z) a
    | .stop, z, a => by
        simp [stemView, Stem.collapse, eraseFlag, recPairs_recordNode_zero]
    | .more x g r, z, a => by
        simp only [stemView, eraseFlag, List.map_cons, List.map_append]
        rw [stemView_pairs r z (a ++ [1]),
          branchView_pairs g (z + if x then 1 else 0) (a ++ [0])]
        rw [Stem.collapse,
          recPairs_recordNode_two z (g.collapse (z + if x then 1 else 0))
            (r.collapse z) (WF_branch_collapse g _) (WF_stem_collapse r z) a]
        simp [stem_last_collapse r z]

  private theorem branchView_pairs : ∀ (g : Branch) (y : ℤ) (a : List ℕ),
      (branchView g y a).map eraseFlag = recPairs (g.collapse y) a
    | .tip b s, y, a => by
        simp only [branchView, eraseFlag, List.map_cons, List.map_append]
        rw [stemView_pairs s (y - if b then 1 else 0) (a ++ [0])]
        rw [Branch.collapse,
          recPairs_recordNode_two y (s.collapse (y - if b then 1 else 0))
            (recordNode y []) (WF_stem_collapse s _) (WF_leaf_record y) a]
        simp [recordNode, rightmost_node_zero]
        change [(a ++ [1], y)] = recPairs (recordNode y []) (a ++ [1])
        rw [recPairs_recordNode_zero]
    | .fork g h, y, a => by
        simp only [branchView, eraseFlag, List.map_cons, List.map_append]
        rw [branchView_pairs g y (a ++ [0]), branchView_pairs h y (a ++ [1])]
        rw [Branch.collapse,
          recPairs_recordNode_three y (g.collapse y) (h.collapse y) (recordNode y [])
            (WF_branch_collapse g y) (WF_branch_collapse h y) (WF_leaf_record y) a]
        simp [recordNode, rightmost_node_zero]
        change [(a ++ [2], y)] = recPairs (recordNode y []) (a ++ [2])
        rw [recPairs_recordNode_zero]
end

private theorem getElem?_flatten_block_start {α : Type*} (bs : List (List α))
    (hne : ∀ b ∈ bs, b ≠ []) :
    ∀ (j : ℕ) (hj : j < bs.length),
      bs.flatten[((bs.take j).map List.length).sum]? = (bs[j]'hj).head? := by
  intro j hj
  induction bs generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    have hbne : b ≠ [] := hne b List.mem_cons_self
    have hne' : ∀ c ∈ bs, c ≠ [] := fun c hc => hne c (List.mem_cons_of_mem b hc)
    cases j with
    | zero =>
      cases b with
      | nil => contradiction
      | cons a b' => simp
    | succ j =>
      have hj' : j < bs.length := by simpa using hj
      have hsum : (((b :: bs).take (j + 1)).map List.length).sum =
          b.length + ((bs.take j).map List.length).sum := by simp
      rw [hsum, List.flatten_cons]
      rw [List.getElem?_append_right (show b.length ≤ b.length +
        ((bs.take j).map List.length).sum by omega)]
      have hsub : b.length + ((bs.take j).map List.length).sum - b.length =
          ((bs.take j).map List.length).sum := by omega
      rw [hsub]
      exact ih hne' j hj'

private theorem getElem?_flatten_block_prev {α : Type*} (bs : List (List α))
    (hne : ∀ b ∈ bs, b ≠ []) :
    ∀ (j : ℕ) (h0 : 0 < j) (hj : j < bs.length),
      bs.flatten[((bs.take j).map List.length).sum - 1]? =
        (bs[j - 1]'(by omega)).getLast? := by
  intro j h0 hj
  induction bs generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    have hbne : b ≠ [] := hne b List.mem_cons_self
    have hblen : 0 < b.length := List.length_pos_of_ne_nil hbne
    cases j with
    | zero => omega
    | succ j =>
      cases j with
      | zero =>
        have hsum : (((b :: bs).take 1).map List.length).sum = b.length := by simp
        rw [hsum, List.flatten_cons]
        rw [List.getElem?_append_left (show b.length - 1 < b.length by omega)]
        exact (List.getLast?_eq_getElem?).symm
      | succ j =>
        have hj' : j + 1 < bs.length := by simpa using hj
        have hsum : (((b :: bs).take (j + 2)).map List.length).sum =
            b.length + ((bs.take (j + 1)).map List.length).sum := by simp
        have hpos : 0 < ((bs.take (j + 1)).map List.length).sum := by
          have hin : j + 1 ≤ bs.length := by omega
          have htake : bs.take (j + 1) ≠ [] := by
            intro h
            have hlen := congrArg List.length h
            simp only [List.length_take, List.length_nil] at hlen
            omega
          obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil htake
          have hmem_take : c ∈ bs.take (j + 1) := by
            rw [hc]
            exact List.mem_cons_self
          have hmem : c ∈ bs := List.mem_of_mem_take hmem_take
          have hcne : c ≠ [] := hne c (List.mem_cons_of_mem b hmem)
          have hcpos : 0 < c.length := List.length_pos_of_ne_nil hcne
          simp only [hc, List.map_cons, List.sum_cons]
          omega
        rw [hsum]
        have hidx : b.length + ((bs.take (j + 1)).map List.length).sum - 1 =
            b.length + (((bs.take (j + 1)).map List.length).sum - 1) := by omega
        rw [hidx, List.flatten_cons]
        rw [List.getElem?_append_right (show b.length ≤ b.length +
          (((bs.take (j + 1)).map List.length).sum - 1) by omega)]
        have hsub : b.length + (((bs.take (j + 1)).map List.length).sum - 1) - b.length =
            ((bs.take (j + 1)).map List.length).sum - 1 := by omega
        rw [hsub]
        have hne' : ∀ c ∈ bs, c ≠ [] := by
          intro c hc
          exact hne c (List.mem_cons_of_mem b hc)
        simpa [Nat.add_sub_cancel] using ih hne' (j + 1) (by omega) hj'

private theorem mapIdx_take_lengths_gen {α : Type*} (ts : List PlaneTree)
    (g : ℕ → PlaneTree → List α) (j : ℕ)
    (hg : ∀ k s, (g k s).length = s.size) :
    (((ts.mapIdx g).take j).map List.length).sum =
      ((ts.take j).map PlaneTree.size).sum := by
  induction ts generalizing j g with
  | nil => simp
  | cons s ss ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.mapIdx_cons, List.take_succ_cons, List.map_cons, List.sum_cons]
      rw [hg 0 s]
      congr 1
      exact ih (fun i => g (i + 1)) j (fun i t => hg (i + 1) t)

private theorem mapIdx_take_lengths (ts : List PlaneTree) (j : ℕ) :
    (((ts.mapIdx (fun k s => s.vertices.map (k :: ·))).take j).map List.length).sum =
      ((ts.take j).map PlaneTree.size).sum :=
  mapIdx_take_lengths_gen ts (fun k s => s.vertices.map (k :: ·)) j
    (fun k s => by simp [length_vertices])

private theorem block_head (k : ℕ) (s : PlaneTree) :
    (s.vertices.map (k :: ·)).head? = some [k] := by
  have h : s.vertices.head? = some [] := by cases s; simp
  simp [List.head?_map, h]

private theorem block_getLast (k : ℕ) (s : PlaneTree) :
    (s.vertices.map (k :: ·)).getLast? = some (k :: rightmostLeafAddress s) := by
  simp [List.getLast?_map, vertices_last_rightmostLeaf]

private theorem block_ne_nil (k : ℕ) (s : PlaneTree) :
    s.vertices.map (k :: ·) ≠ [] := by
  intro h
  have hlen : (s.vertices.map (k :: ·)).length = 0 := by rw [h]; rfl
  rw [List.length_map, length_vertices] at hlen
  have hp := PlaneTree.size_pos s
  omega


private theorem mapIdx_block_getElem (ts : List PlaneTree) (j : ℕ) (hj : j < ts.length) :
    (ts.mapIdx (fun k s => s.vertices.map (k :: ·)))[j]'(by simpa using hj) =
      ts[j].vertices.map (j :: ·) := by
  simp [List.getElem_mapIdx]

private theorem vertices_node_child (ts : List PlaneTree) (j : ℕ) (hj : j < ts.length) :
    (PlaneTree.node ts).vertices[1 + ((ts.take j).map PlaneTree.size).sum]? =
      some [j] := by
  rw [PlaneTree.vertices_node, Nat.add_comm 1 ((ts.take j).map PlaneTree.size).sum]
  simp only [List.getElem?_cons_succ]
  have hidx := mapIdx_take_lengths ts j
  rw [← hidx]
  have hne : ∀ b ∈ ts.mapIdx (fun k s => s.vertices.map (k :: ·)), b ≠ [] := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hb
    exact block_ne_nil i ts[i]
  rw [getElem?_flatten_block_start _ hne]
  exact (congrArg List.head? (mapIdx_block_getElem ts j hj)).trans (block_head j ts[j])

private theorem vertices_node_before_child (ts : List PlaneTree) (j : ℕ)
    (h0 : 0 < j) (hj : j < ts.length) :
    (PlaneTree.node ts).vertices[((ts.take j).map PlaneTree.size).sum]? =
      some ((j - 1) :: rightmostLeafAddress (ts[j - 1]'(by omega))) := by
  have hsumpos : 0 < ((ts.take j).map PlaneTree.size).sum := by
    have htake : ts.take j ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      simp only [List.length_take, List.length_nil] at hlen
      omega
    obtain ⟨s, ss, hs⟩ := List.exists_cons_of_ne_nil htake
    simp only [hs, List.map_cons, List.sum_cons]
    have hp := PlaneTree.size_pos s
    omega
  obtain ⟨k, hk⟩ : ∃ k, ((ts.take j).map PlaneTree.size).sum = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hsumpos)
  have hne : ∀ b ∈ ts.mapIdx (fun k s => s.vertices.map (k :: ·)), b ≠ [] := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hb
    exact block_ne_nil i ts[i]
  rw [hk, PlaneTree.vertices_node]
  simp only [List.getElem?_cons_succ]
  have hidx := mapIdx_take_lengths ts j
  have hlenidx : k = (((ts.mapIdx (fun k s => s.vertices.map (k :: ·))).take j).map
      List.length).sum - 1 := by
    rw [hidx]
    omega
  rw [hlenidx]
  rw [getElem?_flatten_block_prev _ hne]
  · have hjprev : j - 1 < ts.length := by omega
    exact (congrArg List.getLast? (mapIdx_block_getElem ts (j - 1) hjprev)).trans
      (block_getLast (j - 1) ts[j - 1])
  · omega
  · simpa using hj

private theorem white_fin (L : Mobile) (i : Fin L.tree.size) :
    white L i.1 = rightmostLeafProjection L i := by
  unfold white
  rw [dite_eq_left i.2]

private theorem rightmostLeafProjection_symm (L : Mobile) (u : L.tree.Vertex) :
    rightmostLeafProjection L (L.tree.dfsEquiv.symm u) =
      ⟨⟨u.1 ++ rightmostLeafAddress (subtree u), isVertex_rightmostLeaf u⟩,
        isLeaf_rightmostLeaf u⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  change (L.tree.dfsEquiv (L.tree.dfsEquiv.symm u)).1 ++
      rightmostLeafAddress (subtree (L.tree.dfsEquiv (L.tree.dfsEquiv.symm u))) = _
  rw [Equiv.apply_symm_apply]

private def markVertex (L : Mobile) (P : White L → Prop) (u : L.tree.Vertex) : Prop :=
  P (rightmostLeafProjection L (L.tree.dfsEquiv.symm u))

private theorem markVertex_eq_white (L : Mobile) (P : White L → Prop) (u : L.tree.Vertex) :
    markVertex L P u ↔ P (white L (L.tree.dfsEquiv.symm u).1) := by
  unfold markVertex
  rw [white_fin]

private theorem markVertex_lastChild (L : Mobile) (P : White L → Prop)
    (u : L.tree.Vertex) (hpos : 0 < outdegree u) :
    markVertex L P (childVertex u ⟨outdegree u - 1, Nat.sub_lt hpos zero_lt_one⟩) ↔
      markVertex L P u := by
  let c := childVertex u ⟨outdegree u - 1, Nat.sub_lt hpos zero_lt_one⟩
  obtain ⟨ts, hts⟩ : ∃ ts, subtree u = PlaneTree.node ts := by
    cases subtree u
    exact ⟨_, rfl⟩
  cases ts using List.reverseRecOn with
  | nil => simp [outdegree, hts] at hpos
  | append_singleton ts s =>
    have hd : outdegree u = ts.length + 1 := by simp [outdegree, hts]
    have hc : c.1 = u.1 ++ [ts.length] := by
      change u.1 ++ [outdegree u - 1] = _
      simp [hd]
    have hfr : L.tree.fringe? c.1 = some s := by
      rw [hc, fringe?_append, fringe_subtree, hts, Option.bind_some, fringe?_node_cons]
      simp
    have hsubc : subtree c = s := by
      have h := fringe_subtree c
      rw [hfr] at h
      exact (Option.some.inj h).symm
    have haddr : u.1 ++ rightmostLeafAddress (subtree u) =
        c.1 ++ rightmostLeafAddress (subtree c) := by
      rw [hts, hsubc, hc, rightmostLeafAddress_node]
      simp [List.append_assoc]
    have hleaf : rightmostLeafProjection L (L.tree.dfsEquiv.symm c) =
        rightmostLeafProjection L (L.tree.dfsEquiv.symm u) := by
      rw [rightmostLeafProjection_symm L c, rightmostLeafProjection_symm L u]
      apply Subtype.ext
      apply Subtype.ext
      exact haddr.symm
    simp only [markVertex]
    rw [hleaf]

private theorem dfsEquiv_symm_val_of_getElem? {t : PlaneTree} {k : ℕ} {addr : List ℕ}
    (hk : t.vertices[k]? = some addr) (hv : t.IsVertex addr) :
    (t.dfsEquiv.symm ⟨addr, hv⟩).1 = k := by
  have hklen : k < t.size := by
    have := (List.getElem?_eq_some_iff.mp hk).1
    simpa [length_vertices] using this
  have hk' : k < t.vertices.length := by simpa [length_vertices] using hklen
  have hval : (t.dfsEquiv ⟨k, hklen⟩).1 = addr := by
    rw [dfsEquiv_apply_val]
    rw [List.getElem?_eq_getElem hk'] at hk
    exact Option.some.inj hk
  have heq : t.dfsEquiv ⟨k, hklen⟩ = ⟨addr, hv⟩ := Subtype.ext hval
  have hcongr := congrArg (fun v : t.Vertex => (t.dfsEquiv.symm v).1) heq
  simpa using hcongr.symm

private theorem dfs_index_subtree {t : PlaneTree} (u : t.Vertex) {r : ℕ} {v : List ℕ}
    (hv : (subtree u).vertices[r]? = some v) :
    ∃ (h : t.IsVertex (u.1 ++ v)),
      (t.dfsEquiv.symm ⟨u.1 ++ v, h⟩).1 = (t.dfsEquiv.symm u).1 + r := by
  let i := (t.dfsEquiv.symm u).1
  have huopt : t.vertices[i]? = some u.1 := by
    rw [getElem?_vertices_dfsEquiv, Equiv.apply_symm_apply]
  have hprefix := vertices_fringe_prefix huopt (fringe_subtree u)
  obtain ⟨rest, hrest⟩ := hprefix
  have hrlt : r < (subtree u).size := by
    have := (List.getElem?_eq_some_iff.mp hv).1
    simpa [length_vertices] using this
  have hfold : ((subtree u).vertices.map (u.1 ++ ·))[r]? = some (u.1 ++ v) := by
    rw [List.getElem?_map, hv]
    rfl
  have hleft : ((subtree u).vertices.map (u.1 ++ ·))[r]? =
      ((subtree u).vertices.map (u.1 ++ ·) ++ rest)[r]? := by
    rw [List.getElem?_append_left]
    simp [length_vertices, hrlt]
  have hdrop : (t.vertices.drop i)[r]? = some (u.1 ++ v) := by
    rw [← hrest, ← hleft]
    exact hfold
  have hopt : t.vertices[i + r]? = some (u.1 ++ v) := by
    rw [← List.getElem?_drop]
    exact hdrop
  have hend := fringe_end_le_size huopt (fringe_subtree u)
  have hrlen : i + r < t.vertices.length := by
    rw [length_vertices]
    omega
  have hisenv : t.IsVertex (u.1 ++ v) :=
    (mem_vertices_iff t (u.1 ++ v)).mp (List.mem_of_getElem? hopt)
  refine ⟨hisenv, ?_⟩
  exact dfsEquiv_symm_val_of_getElem? hopt hisenv

private theorem child_dfs_index {t : PlaneTree} (u : t.Vertex) (j : Fin (outdegree u)) :
    (t.dfsEquiv.symm (childVertex u j)).1 =
      (t.dfsEquiv.symm u).1 + 1 +
        (((subtree u).children.take j.1).map PlaneTree.size).sum := by
  let ts := (subtree u).children
  have hts : subtree u = PlaneTree.node ts := (PlaneTree.node_children (subtree u)).symm
  have hjlt : j.1 < ts.length := by simpa [ts, outdegree, PlaneTree.rootDegree] using j.2
  have hv : (subtree u).vertices[1 + ((ts.take j.1).map PlaneTree.size).sum]? =
      some [j.1] := by
    rw [hts]
    exact vertices_node_child ts j.1 hjlt
  obtain ⟨h, hidx⟩ := dfs_index_subtree u hv
  have hchild : (⟨u.1 ++ [j.1], h⟩ : t.Vertex) = childVertex u j := by
    apply Subtype.ext
    rfl
  calc
    (t.dfsEquiv.symm (childVertex u j)).1 =
        (t.dfsEquiv.symm ⟨u.1 ++ [j.1], h⟩).1 := by rw [hchild]
    _ = (t.dfsEquiv.symm u).1 + (1 + ((ts.take j.1).map PlaneTree.size).sum) := hidx
    _ = (t.dfsEquiv.symm u).1 + 1 +
        (((subtree u).children.take j.1).map PlaneTree.size).sum := by
      dsimp [ts]
      omega

private theorem before_child_dfs_index {t : PlaneTree} (u : t.Vertex) (j : Fin (outdegree u))
    (hj : 0 < j.1) :
    ∃ (w : t.Vertex),
      w.1 = u.1 ++ ((j.1 - 1) :: rightmostLeafAddress
          ((subtree u).children[j.1 - 1]'(by
            have hjlt : j.1 < (subtree u).children.length := by
              simpa [outdegree, PlaneTree.rootDegree] using j.2
            omega))) ∧
      (t.dfsEquiv.symm w).1 = (t.dfsEquiv.symm u).1 +
        (((subtree u).children.take j.1).map PlaneTree.size).sum := by
  let ts := (subtree u).children
  have hjlt : j.1 < ts.length := by simpa [ts, outdegree, PlaneTree.rootDegree] using j.2
  have hjprev : j.1 - 1 < ts.length := by omega
  have hts : subtree u = PlaneTree.node ts := (PlaneTree.node_children (subtree u)).symm
  have hv : (subtree u).vertices[((ts.take j.1).map PlaneTree.size).sum]? =
      some ((j.1 - 1) :: rightmostLeafAddress ts[j.1 - 1]) := by
    rw [hts]
    exact vertices_node_before_child ts j.1 hj hjlt
  obtain ⟨h, hidx⟩ := dfs_index_subtree u hv
  refine ⟨⟨u.1 ++ ((j.1 - 1) :: rightmostLeafAddress ts[j.1 - 1]), h⟩, rfl, ?_⟩
  simpa [ts] using hidx

private theorem subtree_childVertex {t : PlaneTree} (u : t.Vertex) (j : Fin (outdegree u)) :
    subtree (childVertex u j) =
      (subtree u).children[j.1]'(by simpa [outdegree, PlaneTree.rootDegree] using j.2) := by
  let ts := (subtree u).children
  have hts : subtree u = PlaneTree.node ts := (PlaneTree.node_children (subtree u)).symm
  have hjlt : j.1 < ts.length := by simpa [ts, outdegree, PlaneTree.rootDegree] using j.2
  have hfr : t.fringe? (childVertex u j).1 = some ts[j.1] := by
    change t.fringe? (u.1 ++ [j.1]) = some ts[j.1]
    rw [fringe?_append, fringe_subtree, hts, Option.bind_some, fringe?_node_cons]
    simp [hjlt]
  have h := fringe_subtree (childVertex u j)
  rw [hfr] at h
  exact (Option.some.inj h).symm

private theorem dfs_index_lt_period_of_pos (L : Mobile) (u : L.tree.Vertex)
    (hpos : 0 < outdegree u) : (L.tree.dfsEquiv.symm u).1 < period L := by
  let i := (L.tree.dfsEquiv.symm u).1
  have huopt : L.tree.vertices[i]? = some u.1 := by
    rw [getElem?_vertices_dfsEquiv, Equiv.apply_symm_apply]
  have hend := fringe_end_le_size huopt (fringe_subtree u)
  have hsize : 2 ≤ (subtree u).size := by
    cases hsub : subtree u with
    | node ts =>
      have hlen : 0 < ts.length := by simpa [hsub, outdegree] using hpos
      rw [PlaneTree.size_node]
      have hsum : (ts.map PlaneTree.size).length ≤ (ts.map PlaneTree.size).sum := by
        apply List.length_le_sum_of_one_le
        intro n hn
        obtain ⟨s', _, rfl⟩ := List.mem_map.mp hn
        exact PlaneTree.size_pos s'
      rw [List.length_map] at hsum
      omega
  unfold period
  omega

private theorem markVertex_rightmostLeaf (L : Mobile) (P : White L → Prop)
    (u : L.tree.Vertex) :
    markVertex L P ⟨u.1 ++ rightmostLeafAddress (subtree u), isVertex_rightmostLeaf u⟩ ↔
      markVertex L P u := by
  let w : L.tree.Vertex := ⟨u.1 ++ rightmostLeafAddress (subtree u), isVertex_rightmostLeaf u⟩
  have hleaf : subtree w = PlaneTree.leaf := by
    have hfr := fringe_subtree w
    have hleafW : L.tree.fringe? w.1 = some PlaneTree.leaf := isLeaf_rightmostLeaf u
    rw [hleafW] at hfr
    exact (Option.some.inj hfr).symm
  have hraddr : rightmostLeafAddress (subtree w) = [] := by
    rw [hleaf]
    exact rightmost_node_zero
  have heq : rightmostLeafProjection L (L.tree.dfsEquiv.symm w) =
      rightmostLeafProjection L (L.tree.dfsEquiv.symm u) := by
    rw [rightmostLeafProjection_symm L w, rightmostLeafProjection_symm L u]
    apply Subtype.ext
    apply Subtype.ext
    change w.1 ++ rightmostLeafAddress (subtree w) = u.1 ++ rightmostLeafAddress (subtree u)
    rw [hraddr]
    simp [w]
  unfold markVertex
  rw [heq]

private theorem gap_zero (L : Mobile) (P : White L → Prop) (a : L.tree.Vertex)
    (hpos : 0 < outdegree a) :
    ∃ i : Fin (period L),
      i.1 = (L.tree.dfsEquiv.symm a).1 ∧
      owner L i = a.1 ∧
      (markVertex L P a ↔ P (white L i.1)) := by
  let i : Fin (period L) := ⟨(L.tree.dfsEquiv.symm a).1,
    dfs_index_lt_period_of_pos L a hpos⟩
  refine ⟨i, rfl, ?_, ?_⟩
  · let c0 := childVertex a ⟨0, hpos⟩
    have hc0idx := child_dfs_index a ⟨0, hpos⟩
    have hnext : i.1 + 1 = (L.tree.dfsEquiv.symm c0).1 := by
      dsimp [i, c0]
      rw [hc0idx]
      simp
    unfold owner
    have hfin : (⟨i.1 + 1, by unfold period at i; have hi := i.2; omega⟩ : Fin L.tree.size) =
        L.tree.dfsEquiv.symm c0 := Fin.ext hnext
    rw [hfin, Equiv.apply_symm_apply]
    simp [c0, childVertex]
  · dsimp [i]
    exact markVertex_eq_white L P a

private theorem gap_pos (L : Mobile) (P : White L → Prop) (a : L.tree.Vertex)
    (j : ℕ) (hj0 : 0 < j) (hjlt : j < outdegree a) :
    ∃ i : Fin (period L),
      i.1 = (L.tree.dfsEquiv.symm a).1 +
        (((subtree a).children.take j).map PlaneTree.size).sum ∧
      owner L i = a.1 ∧
      (markVertex L P (childVertex a ⟨j - 1, by omega⟩) ↔ P (white L i.1)) := by
  obtain ⟨w, hwaddr, hwidx⟩ := before_child_dfs_index a ⟨j, hjlt⟩ hj0
  have hjlen : j < (subtree a).children.length := by
    simpa [outdegree, PlaneTree.rootDegree] using hjlt
  have hjprevlen : j - 1 < (subtree a).children.length := by omega
  have hcjidx := child_dfs_index a ⟨j, hjlt⟩
  have hchildlt : (L.tree.dfsEquiv.symm (childVertex a ⟨j, hjlt⟩)).1 < L.tree.size :=
    (L.tree.dfsEquiv.symm (childVertex a ⟨j, hjlt⟩)).2
  have hwlt : (L.tree.dfsEquiv.symm w).1 < period L := by
    unfold period
    omega
  let i : Fin (period L) := ⟨(L.tree.dfsEquiv.symm w).1, hwlt⟩
  refine ⟨i, ?_, ?_, ?_⟩
  · dsimp [i]
    exact hwidx
  · have hnext : i.1 + 1 = (L.tree.dfsEquiv.symm (childVertex a ⟨j, hjlt⟩)).1 := by
      dsimp [i]
      omega
    unfold owner
    have hfin : (⟨i.1 + 1, by unfold period at i; have hi := i.2; omega⟩ : Fin L.tree.size) =
        L.tree.dfsEquiv.symm (childVertex a ⟨j, hjlt⟩) := Fin.ext hnext
    rw [hfin, Equiv.apply_symm_apply]
    simp [childVertex]
  · let cprev := childVertex a ⟨j - 1, by omega⟩
    have hsub : subtree cprev = (subtree a).children[j - 1]'hjprevlen := by
      simpa [cprev] using subtree_childVertex a ⟨j - 1, by omega⟩
    have haddr : w.1 = cprev.1 ++ rightmostLeafAddress (subtree cprev) := by
      rw [hwaddr]
      change a.1 ++ ((j - 1) :: rightmostLeafAddress
        ((subtree a).children[j - 1]'hjprevlen)) =
        cprev.1 ++ rightmostLeafAddress (subtree cprev)
      rw [hsub]
      simp [cprev, childVertex, List.append_assoc]
    have hwleaf : w = ⟨cprev.1 ++ rightmostLeafAddress (subtree cprev),
        isVertex_rightmostLeaf cprev⟩ := by
      apply Subtype.ext
      exact haddr
    have hwmark : markVertex L P w ↔ markVertex L P cprev := by
      rw [hwleaf]
      exact markVertex_rightmostLeaf L P cprev
    have hwwhite : markVertex L P w ↔ P (white L i.1) := by
      dsimp [i]
      exact markVertex_eq_white L P w
    exact hwmark.symm.trans hwwhite

private theorem owner_eq_gap_two (L : Mobile) (a : L.tree.Vertex) (hpos : 0 < outdegree a)
    (hdeg : outdegree a = 2) (i : Fin (period L)) (h : owner L i = a.1) :
    i.1 = (L.tree.dfsEquiv.symm a).1 ∨
      i.1 = (L.tree.dfsEquiv.symm a).1 +
        (((subtree a).children.take 1).map PlaneTree.size).sum := by
  let k : Fin L.tree.size := ⟨i.1 + 1, by unfold period at i; have := i.2; omega⟩
  let w := L.tree.dfsEquiv k
  have hw_ne : w.1 ≠ [] := by
    intro hw0
    let root : L.tree.Vertex := ⟨[], isVertex_nil L.tree⟩
    have hrootv : L.tree.dfsEquiv ⟨0, L.tree.size_pos⟩ = root :=
      Subtype.ext (dfsEquiv_zero_val L.tree)
    have hwroot : w = root := Subtype.ext hw0
    have hk0 : k = ⟨0, L.tree.size_pos⟩ := by
      apply L.tree.dfsEquiv.injective
      change w = L.tree.dfsEquiv ⟨0, L.tree.size_pos⟩
      rw [hwroot, hrootv]
    have hval := congrArg Fin.val hk0
    simp [k] at hval
  have hw_drop : w.1.dropLast = a.1 := by
    simpa [owner, k, w] using h
  have hw_eq : w.1 = a.1 ++ [w.1.getLast hw_ne] := by
    have hcat := List.dropLast_concat_getLast hw_ne
    rw [hw_drop] at hcat
    exact hcat.symm
  let j := w.1.getLast hw_ne
  have hw_addr : w.1 = a.1 ++ [j] := hw_eq
  have hjlt : j < outdegree a := by
    have hv : L.tree.IsVertex (a.1 ++ [j]) := by
      rw [← hw_addr]
      exact w.2
    have hlt := (isVertex_append_singleton_iff (fringe_subtree a) j).mp hv
    simpa [outdegree] using hlt
  have hj_cases : j = 0 ∨ j = 1 := by omega
  rcases hj_cases with hj0 | hj1
  · have hw_child : w = childVertex a ⟨0, hpos⟩ := by
      apply Subtype.ext
      rw [hw_addr, hj0]
      rfl
    have hk_eq : k = L.tree.dfsEquiv.symm (childVertex a ⟨0, hpos⟩) := by
      apply L.tree.dfsEquiv.injective
      change w = L.tree.dfsEquiv (L.tree.dfsEquiv.symm (childVertex a ⟨0, hpos⟩))
      rw [Equiv.apply_symm_apply]
      exact hw_child
    have hkval : i.1 + 1 = (L.tree.dfsEquiv.symm (childVertex a ⟨0, hpos⟩)).1 := by
      have := congrArg Fin.val hk_eq
      simpa [k] using this
    have hcidx := child_dfs_index a ⟨0, hpos⟩
    left
    simp at hcidx
    omega
  · have h1lt : 1 < outdegree a := by omega
    have hw_child : w = childVertex a ⟨1, h1lt⟩ := by
      apply Subtype.ext
      rw [hw_addr, hj1]
      rfl
    have hk_eq : k = L.tree.dfsEquiv.symm (childVertex a ⟨1, h1lt⟩) := by
      apply L.tree.dfsEquiv.injective
      change w = L.tree.dfsEquiv (L.tree.dfsEquiv.symm (childVertex a ⟨1, h1lt⟩))
      rw [Equiv.apply_symm_apply]
      exact hw_child
    have hkval : i.1 + 1 = (L.tree.dfsEquiv.symm (childVertex a ⟨1, h1lt⟩)).1 := by
      have := congrArg Fin.val hk_eq
      simpa [k] using this
    have hcidx := child_dfs_index a ⟨1, h1lt⟩
    right
    simp at hcidx
    rw [List.map_take]
    omega

private theorem degree_two_mark {N : ℕ} {L : Mobile} {P : White L → Prop}
    (hp : Profile N L P) (a : L.tree.Vertex) (hpos : 0 < outdegree a)
    (hdeg : outdegree a = 2) :
    markVertex L P (childVertex a ⟨0, hpos⟩) ↔ ¬ markVertex L P a := by
  obtain ⟨i0, hi0idx, hi0owner, hi0mark⟩ := gap_zero L P a hpos
  obtain ⟨i1, hi1idx, hi1owner, hi1mark⟩ := gap_pos L P a 1 (by omega) (by omega)
  have hi1mark' : markVertex L P (childVertex a ⟨0, hpos⟩) ↔ P (white L i1.1) := by
    simpa using hi1mark
  have hpos_sum : 0 < (((subtree a).children.take 1).map PlaneTree.size).sum := by
    have hlen : 0 < (subtree a).children.length := by
      simpa [outdegree, PlaneTree.rootDegree] using hpos
    obtain ⟨s, ss, hs⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hlen)
    simp [hs, PlaneTree.size_pos s]
  have hne : i0 ≠ i1 := by
    intro hEq
    have hval := congrArg Fin.val hEq
    rw [hi0idx, hi1idx] at hval
    omega
  have hfac := hp.faces ⟨a, hpos⟩
  have huniq' : ∃! i : Fin (period L), owner L i = a.1 ∧ P (white L i.1) := by
    rcases hfac with h2 | h3
    · exact h2.2
    · have h3deg : outdegree a = 3 := h3.1
      exfalso
      omega
  obtain ⟨iu, hiu_prop, hiu_unique⟩ := huniq'
  constructor
  · intro hchild hparent
    have hPi1 : P (white L i1.1) := hi1mark'.mp hchild
    have hPi0 : P (white L i0.1) := hi0mark.mp hparent
    have e1 : i1 = iu := hiu_unique i1 ⟨hi1owner, hPi1⟩
    have e0 : i0 = iu := hiu_unique i0 ⟨hi0owner, hPi0⟩
    exact hne (e0.trans e1.symm)
  · intro hparent_not
    have hPi0_not : ¬ P (white L i0.1) := fun h => hparent_not (hi0mark.mpr h)
    have hiu_owner : owner L iu = a.1 := hiu_prop.1
    have hcases := owner_eq_gap_two L a hpos hdeg iu hiu_owner
    rcases hcases with hval0 | hval1
    · have hval : iu.1 = i0.1 := by rw [hval0, hi0idx]
      have hPi0 : P (white L i0.1) := by simpa [hval] using hiu_prop.2
      exact (hPi0_not hPi0).elim
    · have hval : iu.1 = i1.1 := by rw [hval1, hi1idx]
      have hPi1 : P (white L i1.1) := by simpa [hval] using hiu_prop.2
      exact hi1mark'.mpr hPi1

private theorem degree_three_mark {N : ℕ} {L : Mobile} {P : White L → Prop}
    (hp : Profile N L P) (a : L.tree.Vertex) (hpos : 0 < outdegree a)
    (hdeg : outdegree a = 3) :
    markVertex L P (childVertex a ⟨0, by omega⟩) ∧
    markVertex L P (childVertex a ⟨1, by omega⟩) ∧
    markVertex L P (childVertex a ⟨2, by omega⟩) := by
  have hfac := hp.faces ⟨a, hpos⟩
  have hall : ∀ i : Fin (period L), owner L i = a.1 → P (white L i.1) := by
    rcases hfac with h2 | h3
    · have h2deg : outdegree a = 2 := h2.1
      exfalso
      omega
    · exact h3.2
  obtain ⟨i0, _, hi0owner, hi0mark⟩ := gap_zero L P a hpos
  obtain ⟨i1, _, hi1owner, hi1mark⟩ := gap_pos L P a 1 (by omega) (by omega)
  obtain ⟨i2, _, hi2owner, hi2mark⟩ := gap_pos L P a 2 (by omega) (by omega)
  have hparent : markVertex L P a := hi0mark.mpr (hall i0 hi0owner)
  have hchild0 : markVertex L P (childVertex a ⟨0, by omega⟩) := by
    have := hi1mark.mpr (hall i1 hi1owner)
    simpa using this
  have hchild1 : markVertex L P (childVertex a ⟨1, by omega⟩) := by
    have := hi2mark.mpr (hall i2 hi2owner)
    simpa using this
  have hchild2 : markVertex L P (childVertex a ⟨2, by omega⟩) := by
    have hlast := markVertex_lastChild L P a hpos
    have h2lt : 2 < outdegree a := by omega
    have hidx : (⟨outdegree a - 1, Nat.sub_lt hpos zero_lt_one⟩ : Fin (outdegree a)) =
        ⟨2, h2lt⟩ := Fin.ext (by dsimp; omega)
    have h := hlast.mpr hparent
    simpa [hidx] using h
  exact ⟨hchild0, hchild1, hchild2⟩

mutual
  private def stemFlags : Stem → List ℕ → List (List ℕ × Prop)
    | .stop, u => [(u, False)]
    | .more _ g r, u => (u, False) :: (branchFlags g (u ++ [0]) ++ stemFlags r (u ++ [1]))

  private def branchFlags : Branch → List ℕ → List (List ℕ × Prop)
    | .tip _ s, u => (u, True) :: (stemFlags s (u ++ [0]) ++ [(u ++ [1], True)])
    | .fork g h, u =>
      (u, True) :: (branchFlags g (u ++ [0]) ++ (branchFlags h (u ++ [1]) ++
        [(u ++ [2], True)]))
end

mutual
  private theorem stemView_flags : ∀ (s : Stem) (z : ℤ) (a : List ℕ),
      (stemView s z a).map (fun p => p.2.2) = (stemFlags s a).map Prod.snd
    | .stop, z, a => by simp [stemView, stemFlags]
    | .more x g r, z, a => by
        simp only [stemView, stemFlags, List.map_cons, List.map_append]
        rw [stemView_flags r z (a ++ [1]),
          branchView_flags g (z + if x then 1 else 0) (a ++ [0])]

  private theorem branchView_flags : ∀ (g : Branch) (y : ℤ) (a : List ℕ),
      (branchView g y a).map (fun p => p.2.2) = (branchFlags g a).map Prod.snd
    | .tip b s, y, a => by
        simp only [branchView, branchFlags, List.map_cons, List.map_append]
        rw [stemView_flags s (y - if b then 1 else 0) (a ++ [0])]
        simp
    | .fork g h, y, a => by
        simp only [branchView, branchFlags, List.map_cons, List.map_append]
        rw [branchView_flags g y (a ++ [0]), branchView_flags h y (a ++ [1])]
        simp
end

mutual
  private theorem stemFlags_vertices : ∀ (s : Stem) (z : ℤ) (a : List ℕ),
      (stemFlags s a).map Prod.fst = (s.collapse z).tree.vertices.map (a ++ ·)
    | .stop, z, a => by
        simp [stemFlags, Stem.collapse, recordNode]
    | .more x g r, z, a => by
        simp only [stemFlags, List.map_cons, List.map_append]
        rw [stemFlags_vertices r z (a ++ [1]),
          branchFlags_vertices g (z + if x then 1 else 0) (a ++ [0])]
        simp [Stem.collapse, recordNode, PlaneTree.vertices_node, List.mapIdx_cons,
          List.append_assoc, Function.comp_def]

  private theorem branchFlags_vertices : ∀ (g : Branch) (y : ℤ) (a : List ℕ),
      (branchFlags g a).map Prod.fst = (g.collapse y).tree.vertices.map (a ++ ·)
    | .tip b s, y, a => by
        simp only [branchFlags, List.map_cons, List.map_append]
        rw [stemFlags_vertices s (y - if b then 1 else 0) (a ++ [0])]
        simp [Branch.collapse, recordNode, PlaneTree.vertices_node, List.mapIdx_cons,
          List.append_assoc, Function.comp_def]
    | .fork g h, y, a => by
        simp only [branchFlags, List.map_cons, List.map_append]
        rw [branchFlags_vertices g y (a ++ [0]), branchFlags_vertices h y (a ++ [1])]
        simp [Branch.collapse, recordNode, PlaneTree.vertices_node, List.mapIdx_cons,
          List.append_assoc, Function.comp_def]
end

private theorem subtree_of_fringe {t : PlaneTree} {u : List ℕ} {s : PlaneTree}
    (h : t.fringe? u = some s) (hu : t.IsVertex u) : subtree ⟨u, hu⟩ = s := by
  have hfr := fringe_subtree ⟨u, hu⟩
  rw [h] at hfr
  exact (Option.some.inj hfr).symm

private theorem markVertex_addr {L : Mobile} {P : White L → Prop} {u v : L.tree.Vertex}
    (h : u.1 = v.1) : markVertex L P u ↔ markVertex L P v := by
  have huv : u = v := Subtype.ext h
  rw [huv]

mutual
  private theorem stemFlags_mark {N : ℕ} {L : Mobile} {P : White L → Prop}
      (hp : Profile N L P) : ∀ (s : Stem) (z : ℤ) (u : List ℕ)
        (hsub : L.tree.fringe? u = some (s.collapse z).tree),
        ¬ markVertex L P ⟨u, ⟨_, hsub⟩⟩ →
        ∀ p ∈ stemFlags s u, ∀ hw : L.tree.IsVertex p.1,
          markVertex L P ⟨p.1, hw⟩ ↔ p.2
    | .stop, z, u, hsub, hroot => by
        intro p hp_mem hw
        rcases p with ⟨w, flag⟩
        simp only [stemFlags, List.mem_singleton, Prod.mk.injEq] at hp_mem
        rcases hp_mem with ⟨rfl, rfl⟩
        exact ⟨fun h => hroot ((markVertex_addr (L := L) (P := P) (u := ⟨w, hw⟩)
          (v := ⟨w, ⟨_, hsub⟩⟩) rfl).mp h), fun h => h.elim⟩
    | .more x g r, z, u, hsub, hroot => by
        let tg := (g.collapse (z + if x then 1 else 0)).tree
        let tr := (r.collapse z).tree
        have hsub_tree : L.tree.fringe? u = some (PlaneTree.node [tg, tr]) := by
          simpa [Stem.collapse, recordNode, tg, tr] using hsub
        let a : L.tree.Vertex := ⟨u, ⟨_, hsub⟩⟩
        have hsubtree : subtree a = (Stem.collapse (.more x g r) z).tree :=
          subtree_of_fringe hsub a.2
        have hdeg : outdegree a = 2 := by
          rw [outdegree, hsubtree]
          simp [Stem.collapse, recordNode]
        have hpos : 0 < outdegree a := by omega
        have hfr0 : L.tree.fringe? (u ++ [0]) = some tg := by
          simpa [tg, tr] using fringe_child hsub_tree 0 (by simp)
        have hfr1 : L.tree.fringe? (u ++ [1]) = some tr := by
          simpa [tg, tr] using fringe_child hsub_tree 1 (by simp)
        let v0 : L.tree.Vertex := ⟨u ++ [0], ⟨tg, hfr0⟩⟩
        let v1 : L.tree.Vertex := ⟨u ++ [1], ⟨tr, hfr1⟩⟩
        have hroot_false : ¬ markVertex L P a := hroot
        have hmark_v0 : markVertex L P v0 := by
          have hcv := (degree_two_mark hp a hpos hdeg).mpr hroot_false
          exact (markVertex_addr (L := L) (P := P)
            (u := childVertex a ⟨0, hpos⟩) (v := v0) rfl).mp hcv
        have hmark_v1_false : ¬ markVertex L P v1 := by
          have hlast := markVertex_lastChild L P a hpos
          have hidx : (⟨outdegree a - 1, Nat.sub_lt hpos zero_lt_one⟩ : Fin (outdegree a)) =
              ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hcv : markVertex L P (childVertex a ⟨1, by omega⟩) ↔ markVertex L P a := by
            simpa [hidx] using hlast
          have hnot : ¬ markVertex L P (childVertex a ⟨1, by omega⟩) :=
            fun h => hroot_false (hcv.mp h)
          intro h
          exact hnot ((markVertex_addr (L := L) (P := P)
            (u := childVertex a ⟨1, by omega⟩) (v := v1) rfl).mpr h)
        have hbr := branchFlags_mark hp g (z + if x then 1 else 0) (u ++ [0]) hfr0 hmark_v0
        have hst := stemFlags_mark hp r z (u ++ [1]) hfr1 hmark_v1_false
        intro p hp_mem hw
        rcases p with ⟨w, flag⟩
        simp only [stemFlags, List.mem_cons, List.mem_append, Prod.mk.injEq] at hp_mem
        rcases hp_mem with ⟨rfl, rfl⟩ | hp_tail
        · exact ⟨fun h => hroot ((markVertex_addr (L := L) (P := P)
            (u := ⟨w, hw⟩) (v := ⟨w, ⟨_, hsub⟩⟩) rfl).mp h), fun h => h.elim⟩
        · rcases hp_tail with hbrp | hstp
          · exact hbr (w, flag) hbrp hw
          · exact hst (w, flag) hstp hw

  private theorem branchFlags_mark {N : ℕ} {L : Mobile} {P : White L → Prop}
      (hp : Profile N L P) : ∀ (g : Branch) (y : ℤ) (u : List ℕ)
        (hsub : L.tree.fringe? u = some (g.collapse y).tree),
        markVertex L P ⟨u, ⟨_, hsub⟩⟩ →
        ∀ p ∈ branchFlags g u, ∀ hw : L.tree.IsVertex p.1,
          markVertex L P ⟨p.1, hw⟩ ↔ p.2
    | .tip b s, y, u, hsub, hroot => by
        let ts := (s.collapse (y - if b then 1 else 0)).tree
        let tl := (recordNode y []).tree
        have hsub_tree : L.tree.fringe? u = some (PlaneTree.node [ts, tl]) := by
          simpa [Branch.collapse, recordNode, ts, tl] using hsub
        let a : L.tree.Vertex := ⟨u, ⟨_, hsub⟩⟩
        have hsubtree : subtree a = (Branch.collapse (.tip b s) y).tree :=
          subtree_of_fringe hsub a.2
        have hdeg : outdegree a = 2 := by
          rw [outdegree, hsubtree]
          simp [Branch.collapse, recordNode]
        have hpos : 0 < outdegree a := by omega
        have hfr0 : L.tree.fringe? (u ++ [0]) = some ts := by
          simpa [ts, tl] using fringe_child hsub_tree 0 (by simp)
        have hfr1 : L.tree.fringe? (u ++ [1]) = some tl := by
          simpa [ts, tl] using fringe_child hsub_tree 1 (by simp)
        let v0 : L.tree.Vertex := ⟨u ++ [0], ⟨ts, hfr0⟩⟩
        let v1 : L.tree.Vertex := ⟨u ++ [1], ⟨tl, hfr1⟩⟩
        have hmark_v0_false : ¬ markVertex L P v0 := by
          have hcv := degree_two_mark hp a hpos hdeg
          have hchild0_not : ¬ markVertex L P (childVertex a ⟨0, hpos⟩) :=
            fun h => hcv.mp h hroot
          intro h
          exact hchild0_not ((markVertex_addr (L := L) (P := P)
            (u := childVertex a ⟨0, hpos⟩) (v := v0) rfl).mpr h)
        have hmark_v1 : markVertex L P v1 := by
          have hlast := markVertex_lastChild L P a hpos
          have hidx : (⟨outdegree a - 1, Nat.sub_lt hpos zero_lt_one⟩ : Fin (outdegree a)) =
              ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hcv : markVertex L P (childVertex a ⟨1, by omega⟩) ↔ markVertex L P a := by
            simpa [hidx] using hlast
          have hcv' : markVertex L P (childVertex a ⟨1, by omega⟩) := hcv.mpr hroot
          exact (markVertex_addr (L := L) (P := P)
            (u := childVertex a ⟨1, by omega⟩) (v := v1) rfl).mp hcv'
        have hst := stemFlags_mark hp s (y - if b then 1 else 0) (u ++ [0]) hfr0 hmark_v0_false
        intro p hp_mem hw
        rcases p with ⟨w, flag⟩
        simp only [branchFlags, List.mem_cons, List.mem_append, List.not_mem_nil,
          Prod.mk.injEq] at hp_mem
        rcases hp_mem with ⟨rfl, rfl⟩ | hp_mid | ⟨rfl, rfl⟩ | hfalse
        · exact ⟨fun _ => trivial, fun _ => (markVertex_addr (L := L) (P := P)
            (u := ⟨w, hw⟩) (v := ⟨w, ⟨_, hsub⟩⟩) rfl).mpr hroot⟩
        · exact hst (w, flag) hp_mid hw
        · exact ⟨fun _ => trivial, fun _ => hmark_v1⟩
        · exact hfalse.elim

    | .fork g h, y, u, hsub, hroot => by
        let tg := (g.collapse y).tree
        let th := (h.collapse y).tree
        let tl := (recordNode y []).tree
        have hsub_tree : L.tree.fringe? u = some (PlaneTree.node [tg, th, tl]) := by
          simpa [Branch.collapse, recordNode, tg, th, tl] using hsub
        let a : L.tree.Vertex := ⟨u, ⟨_, hsub⟩⟩
        have hsubtree : subtree a = (Branch.collapse (.fork g h) y).tree :=
          subtree_of_fringe hsub a.2
        have hdeg : outdegree a = 3 := by
          rw [outdegree, hsubtree]
          simp [Branch.collapse, recordNode]
        have hpos : 0 < outdegree a := by omega
        have hfr0 : L.tree.fringe? (u ++ [0]) = some tg := by
          simpa [tg, th, tl] using fringe_child hsub_tree 0 (by simp)
        have hfr1 : L.tree.fringe? (u ++ [1]) = some th := by
          simpa [tg, th, tl] using fringe_child hsub_tree 1 (by simp)
        have hfr2 : L.tree.fringe? (u ++ [2]) = some tl := by
          simpa [tg, th, tl] using fringe_child hsub_tree 2 (by simp)
        let v0 : L.tree.Vertex := ⟨u ++ [0], ⟨tg, hfr0⟩⟩
        let v1 : L.tree.Vertex := ⟨u ++ [1], ⟨th, hfr1⟩⟩
        let v2 : L.tree.Vertex := ⟨u ++ [2], ⟨tl, hfr2⟩⟩
        have hthree := degree_three_mark hp a hpos hdeg
        have hmark_v0 : markVertex L P v0 :=
          (markVertex_addr (L := L) (P := P)
            (u := childVertex a ⟨0, by omega⟩) (v := v0) rfl).mp hthree.1
        have hmark_v1 : markVertex L P v1 :=
          (markVertex_addr (L := L) (P := P)
            (u := childVertex a ⟨1, by omega⟩) (v := v1) rfl).mp hthree.2.1
        have hmark_v2 : markVertex L P v2 :=
          (markVertex_addr (L := L) (P := P)
            (u := childVertex a ⟨2, by omega⟩) (v := v2) rfl).mp hthree.2.2
        have hgr := branchFlags_mark hp g y (u ++ [0]) hfr0 hmark_v0
        have hhr := branchFlags_mark hp h y (u ++ [1]) hfr1 hmark_v1
        intro p hp_mem hw
        rcases p with ⟨w, flag⟩
        simp only [branchFlags, List.mem_cons, List.mem_append, List.not_mem_nil,
          Prod.mk.injEq] at hp_mem
        rcases hp_mem with ⟨rfl, rfl⟩ | hgp | hhp | ⟨rfl, rfl⟩ | hfalse
        · exact ⟨fun _ => trivial, fun _ => (markVertex_addr (L := L) (P := P)
            (u := ⟨w, hw⟩) (v := ⟨w, ⟨_, hsub⟩⟩) rfl).mpr hroot⟩
        · exact hgr (w, flag) hgp hw
        · exact hhr (w, flag) hhp hw
        · exact ⟨fun _ => trivial, fun _ => hmark_v2⟩
        · exact hfalse.elim
end

private theorem length_zipWith_eq_of_WF (r : Record ℤ) (hWF : RecordWF r) (base : List ℕ) :
    (recPairs r base).length = r.tree.size := by
  unfold recPairs
  rw [List.length_zipWith, length_projectedDFS]
  have hdata : r.data.length = r.tree.size := hWF
  omega

private theorem recPairs_eq_ofFn (r : Record ℤ) (hWF : RecordWF r) (base : List ℕ) :
    recPairs r base = List.ofFn fun i : Fin r.tree.size =>
      (base ++ projectedAddress r.tree (r.tree.dfsEquiv i).1,
        r.data[i.1]'(by rw [hWF]; exact i.2)) := by
  unfold recPairs
  apply List.ext_getElem
  · simp [length_projectedDFS]
    have hWF' : r.data.length = r.tree.size := hWF
    omega
  · intro i hi _
    have hiT : i < r.tree.size := by
      have hlen := length_zipWith_eq_of_WF r hWF base
      rw [← hlen]
      exact hi
    simp only [List.getElem_zipWith, List.getElem_ofFn, projectedDFS, List.getElem_map]
    have hvert : (r.tree.dfsEquiv ⟨i, hiT⟩).1 =
        r.tree.vertices[i]'(by simpa [length_vertices] using hiT) :=
      dfsEquiv_apply_val r.tree ⟨i, hiT⟩
    simp [hvert]

private theorem projectedAddress_vertex (t : PlaneTree) (u : t.Vertex) :
    projectedAddress t u.1 = u.1 ++ rightmostLeafAddress (subtree u) := by
  simp [projectedAddress, fringe_subtree]

private theorem white_address (L : Mobile) (i : Fin L.tree.size) :
    (white L i.1).1.1 = projectedAddress L.tree (L.tree.dfsEquiv i).1 := by
  rw [white_fin, rightmostLeafProjection, projectedAddress_vertex]

private theorem height_eq_label (L : Mobile) (i : Fin L.tree.size) :
    height L i.1 = L.label (L.tree.dfsEquiv i) := by
  unfold height
  rw [white_fin]
  exact label_rightmostLeaf L (L.tree.dfsEquiv i)

private theorem markVertex_root_iff (L : Mobile) (P : White L → Prop) :
    markVertex L P (⟨[], isVertex_nil L.tree⟩ : L.tree.Vertex) ↔ P (white L 0) := by
  let root : L.tree.Vertex := ⟨[], isVertex_nil L.tree⟩
  change markVertex L P root ↔ P (white L 0)
  have hroot : L.tree.dfsEquiv ⟨0, L.tree.size_pos⟩ = root :=
    Subtype.ext (dfsEquiv_zero_val L.tree)
  have hcongr := congrArg (fun v : L.tree.Vertex => (L.tree.dfsEquiv.symm v).1) hroot
  have hindex : (L.tree.dfsEquiv.symm root).1 = 0 := by
    simpa using hcongr.symm
  rw [markVertex_eq_white, hindex]

private theorem stemView_length (s : Stem) (z : ℤ) (a : List ℕ) :
    (stemView s z a).length = (s.collapse z).tree.size := by
  have h1 := congrArg List.length (stemView_flags s z a)
  rw [List.length_map, List.length_map] at h1
  have h2 := congrArg List.length (stemFlags_vertices s z a)
  rw [List.length_map, List.length_map] at h2
  rw [h1, h2]
  exact length_vertices _

/-- Filtering the common word by the mobile reading gives the rightmost-leaf address, the label
and the mark of the white vertex at each depth-first position of the mobile. -/
theorem word_mobile {N : ℕ} (s : Stem) (L : Mobile) (P : White L → Prop)
    (hl : labels L = s.collapse 0) (hp : Profile N L P) :
    (s.word 0 [] [] 0).filterMap Letter.mobile =
      List.ofFn fun i : Fin L.tree.size => ((white L i).1.1, height L i, P (white L i)) := by
  rw [stem_word_filter]
  let r : Record ℤ := s.collapse 0
  have hTree : L.tree = r.tree := congrArg Record.tree hl
  have hWF_L : RecordWF (labels L) := by
    simp [RecordWF, labels]
  have hsub_root : L.tree.fringe? [] = some r.tree := by
    simp [hTree]
  have hroot : ¬ markVertex L P (⟨[], ⟨r.tree, hsub_root⟩⟩ : L.tree.Vertex) := by
    intro hm
    have hm0 : markVertex L P (⟨[], isVertex_nil L.tree⟩ : L.tree.Vertex) :=
      (markVertex_addr (L := L) (P := P)
        (u := ⟨[], ⟨r.tree, hsub_root⟩⟩)
        (v := ⟨[], isVertex_nil L.tree⟩) rfl).mp hm
    exact hp.root ((markVertex_root_iff L P).mp hm0)
  have hmark := stemFlags_mark hp s 0 [] hsub_root hroot
  apply List.ext_getElem
  · rw [stemView_length, List.length_ofFn]
    exact congrArg PlaneTree.size hTree.symm
  · intro i hi _
    have hiR : i < (s.collapse 0).tree.size := by
      rw [← stemView_length s 0 []]
      exact hi
    have hiL : i < L.tree.size := by
      rw [hTree]
      exact hiR
    let fi : Fin L.tree.size := ⟨i, hiL⟩
    have hflags_len : (stemView s 0 []).length = (stemFlags s []).length := by
      have h := congrArg List.length (stemView_flags s 0 [])
      simpa using h
    have hiS : i < (stemFlags s []).length := by
      rwa [hflags_len] at hi
    have hflag_eq :
        ((stemView s 0 [])[i]'hi).2.2 = ((stemFlags s [])[i]'hiS).2 := by
      have h := congrArg (fun l : List Prop => l[i]?) (stemView_flags s 0 [])
      rw [List.getElem?_map, List.getElem?_map,
        List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hiS] at h
      simpa using h
    have hnode_addr : ((stemFlags s [])[i]'hiS).1 = (L.tree.dfsEquiv fi).1 := by
      have h := congrArg (fun l : List (List ℕ) => l[i]?) (stemFlags_vertices s 0 [])
      have hiVerts : i < (s.collapse 0).tree.vertices.length := by
        rw [length_vertices]
        exact hiR
      rw [List.getElem?_map, List.getElem?_map,
        List.getElem?_eq_getElem hiS, List.getElem?_eq_getElem hiVerts] at h
      simp only [Option.map_some, Option.some.injEq] at h
      have hiLVerts : i < L.tree.vertices.length := by
        rw [length_vertices]
        exact hiL
      have hgetsame : (s.collapse 0).tree.vertices[i]? = L.tree.vertices[i]? := by
        rw [show (s.collapse 0).tree.vertices = L.tree.vertices from
          congrArg PlaneTree.vertices hTree.symm]
      have hsome : some ((s.collapse 0).tree.vertices[i]'hiVerts) =
          some (L.tree.vertices[i]'hiLVerts) := by
        rw [← List.getElem?_eq_getElem hiVerts,
          ← List.getElem?_eq_getElem hiLVerts, hgetsame]
      have hval_eq : (s.collapse 0).tree.vertices[i]'hiVerts =
          L.tree.vertices[i]'hiLVerts := Option.some.inj hsome
      have h' := h
      simp only [List.nil_append] at h'
      rw [h', hval_eq]
      exact (dfsEquiv_apply_val L.tree fi).symm
    let p : List ℕ × Prop := (stemFlags s [])[i]'hiS
    have hmem_p : p ∈ stemFlags s [] := List.getElem_mem hiS
    have hw_p : L.tree.IsVertex p.1 := by
      rw [show p.1 = (L.tree.dfsEquiv fi).1 from hnode_addr]
      exact (L.tree.dfsEquiv fi).2
    have hmark_p : markVertex L P ⟨p.1, hw_p⟩ ↔ p.2 := hmark p hmem_p hw_p
    have hwhite_mark : markVertex L P (L.tree.dfsEquiv fi) ↔ P (white L fi.1) := by
      have h := markVertex_eq_white L P (L.tree.dfsEquiv fi)
      simpa using h
    have hprop : ((stemView s 0 [])[i]'hi).2.2 ↔ P (white L fi.1) := by
      rw [hflag_eq]
      change p.2 ↔ P (white L fi.1)
      exact (hmark_p.symm.trans ((markVertex_addr (L := L) (P := P)
        (u := ⟨p.1, hw_p⟩) (v := L.tree.dfsEquiv fi) hnode_addr).trans hwhite_mark))
    have hpairs := stemView_pairs s 0 []
    rw [← hl] at hpairs
    rw [recPairs_eq_ofFn (labels L) hWF_L []] at hpairs
    simp only [labels] at hpairs
    have hpair := congrArg (fun l : List (List ℕ × ℤ) => l[i]?) hpairs
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
      List.getElem?_ofFn, List.getElem_ofFn, Option.map_some, hiL, ↓reduceDIte,
      Option.some.injEq] at hpair
    have haddr_eq : ((stemView s 0 [])[i]'hi).1 =
        projectedAddress L.tree (L.tree.dfsEquiv fi).1 := by
      have h := congrArg Prod.fst hpair
      simp only [eraseFlag, List.nil_append] at h
      convert h using 2
    have hlabel_eq : ((stemView s 0 [])[i]'hi).2.1 =
        L.label (L.tree.dfsEquiv fi) := by
      have h := congrArg (fun q : List ℕ × ℤ => q.2) hpair
      simp only [eraseFlag] at h
      convert h using 2
    simp only [List.getElem_ofFn]
    apply Prod.ext
    · exact haddr_eq.trans (white_address L fi).symm
    · apply Prod.ext
      · exact hlabel_eq.trans (height_eq_label L fi).symm
      · exact propext hprop

end

end BrownianMap.TriCoding
