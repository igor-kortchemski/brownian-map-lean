/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.CodingDefs
public import BrownianMap.Triangulations.RecordFacts

import all BGW.RandomMaps.LabelledMobileAuxBase
import Mathlib.Data.List.OfFn

/-!
# Decorated trees and syntax trees

Every decorated tree determines a unique syntax tree with the same preorder record of groups,
and conversely its labels are recovered from the root and the decoration increments.
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps

namespace BrownianMap.TriCoding

noncomputable section

/-! ## Reading a syntax tree back from its preorder record -/

private def branchShape : Branch → GroupTree
  | .tip down _ => .leaf down
  | .fork left right => .node (branchShape left) (branchShape right)

private def stemGroups : Stem → Groups
  | .stop => []
  | .more up branch rest => (up, branchShape branch) :: stemGroups rest

private def groupTreeLeaves : GroupTree → ℕ
  | .leaf _ => 1
  | .node left right => groupTreeLeaves left + groupTreeLeaves right

private theorem steps_length (g : GroupTree) : g.steps.length = groupTreeLeaves g := by
  induction g with
  | leaf down => cases down <;> rfl
  | node l r ihl ihr => simp [GroupTree.steps, groupTreeLeaves, ihl, ihr]

private theorem groupIncrements_length (g : Bool × GroupTree) :
    (groupIncrements g).length = groupTreeLeaves g.2 := by
  rcases g with ⟨a, t⟩
  simp [groupIncrements, steps_length]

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

private theorem branch_unroll_fst (g : Branch) :
    (Branch.unroll g).1 = branchShape g := by
  refine branch_induction (P := fun _ => True)
    (Q := fun g => (Branch.unroll g).1 = branchShape g) trivial ?_ ?_ ?_ g
  · intro up g r _ _
    trivial
  · intro down child _
    rfl
  · intro left right ihl ihr
    simp [Branch.unroll, branchShape, ihl, ihr]

private theorem branch_unroll_snd (g : Branch) :
    (Branch.unroll g).2 = (Branch.childStems g).map Stem.plain := by
  refine branch_induction (P := fun _ => True)
    (Q := fun g => (Branch.unroll g).2 = (Branch.childStems g).map Stem.plain) trivial ?_ ?_ ?_ g
  · intro up g r _ _
    trivial
  · intro down child _
    rfl
  · intro left right ihl ihr
    simp [Branch.unroll, Branch.childStems, ihl, ihr, List.map_append]

private theorem stem_unroll_eq (s : Stem) :
    (Stem.unroll s).1 = stemGroups s ∧
      (Stem.unroll s).2 = (Stem.childStems s).map Stem.plain := by
  refine stem_induction (P := fun s => (Stem.unroll s).1 = stemGroups s ∧
      (Stem.unroll s).2 = (Stem.childStems s).map Stem.plain)
    (Q := fun _ => True) ?_ ?_ ?_ ?_ s
  · simp [Stem.unroll, stemGroups, Stem.childStems]
  · intro up g r _ ih
    simp only [Stem.unroll]
    constructor
    · simp [stemGroups, ih.1, branch_unroll_fst]
    · simp only [Stem.childStems, List.map_append, branch_unroll_snd, ih.2]
  · intro down child _
    trivial
  · intro left right _ _
    trivial

private theorem stemChildren_length (s : Stem) :
    (Stem.unroll s).2.length = (increments (Stem.unroll s).1).length := by
  have hfun : (sm : Stem) → (Stem.childStems sm).length = (increments (stemGroups sm)).length :=
    stem_induction
      (P := fun sm => (Stem.childStems sm).length = (increments (stemGroups sm)).length)
      (Q := fun g => (Branch.childStems g).length = (branchShape g).steps.length)
      (by simp [Stem.childStems, stemGroups, increments])
      (by
        intro up g r hg hr
        have hgl := groupIncrements_length (up, branchShape g)
        have hst := steps_length (branchShape g)
        simp only [Stem.childStems, stemGroups, increments, List.map_cons, List.flatten_cons,
          List.length_append] at hg hr hgl hst ⊢
        omega)
      (by
        intro down child _
        cases down <;> rfl)
      (by
        intro left right hl hr
        simp [Branch.childStems, branchShape, GroupTree.steps, hl, hr])
  obtain ⟨h1, h2⟩ := stem_unroll_eq s
  rw [h1, h2]
  simpa using hfun s

/-! ## Splitting the ordered child stream -/

private def parseBranch : GroupTree → List Stem → Option (Branch × List Stem)
  | .leaf _down, [] => none
  | .leaf down, child :: rest => some (.tip down child, rest)
  | .node left right, cs =>
      match parseBranch left cs with
      | none => none
      | some (bl, cs₁) =>
          match parseBranch right cs₁ with
          | none => none
          | some (br, cs₂) => some (.fork bl br, cs₂)

private def parseGroups : Groups → List Stem → Option (Stem × List Stem)
  | [], cs => some (.stop, cs)
  | (up, g) :: rest, cs =>
      match parseBranch g cs with
      | none => none
      | some (b, cs₁) =>
          match parseGroups rest cs₁ with
          | none => none
          | some (s, cs₂) => some (.more up b s, cs₂)

private theorem list_length_le_sum_sizes (ts : List PlaneTree) :
    ts.length ≤ (ts.map PlaneTree.size).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have ht : 1 ≤ t.size := PlaneTree.size_pos t
      omega

mutual
private def parseTree (t : PlaneTree) (data : List Groups) : Option Stem :=
  match data with
  | [] => none
  | gs :: rest =>
      match parseForest t.children rest with
      | none => none
      | some (cs, _) =>
          match parseGroups gs cs with
          | none => none
          | some (s, rem) => if rem = [] then some s else none
termination_by (t.size, t.size)
decreasing_by
  have hsize : t.size = 1 + (t.children.map PlaneTree.size).sum := by
    conv_lhs => rw [← PlaneTree.node_children t]
    exact PlaneTree.size_node t.children
  have hlen := list_length_le_sum_sizes t.children
  rw [Prod.lex_def]
  omega

private def parseForest (ts : List PlaneTree) (data : List Groups) :
    Option (List Stem × List Groups) :=
  match ts with
  | [] => some ([], data)
  | t :: ts =>
      match parseTree t data with
      | none => none
      | some s =>
          match parseForest ts (data.drop t.size) with
          | none => none
          | some (ss, rest) => some (s :: ss, rest)
termination_by ((ts.map PlaneTree.size).sum + 1, ts.length)
decreasing_by
  all_goals
    rw [Prod.lex_def]
    left
    simp only [List.map_cons, List.sum_cons]
    have ht : 0 < t.size := PlaneTree.size_pos t
    omega
end

private theorem parseBranch_spec (g : GroupTree) (cs rest : List Stem)
    (hlen : cs.length = g.steps.length) :
    ∃ b, parseBranch g (cs ++ rest) = some (b, rest) ∧
      (Branch.unroll b).1 = g ∧ (Branch.unroll b).2 = cs.map Stem.plain := by
  induction g generalizing cs rest with
  | leaf down =>
      cases cs with
      | nil => simp [GroupTree.steps] at hlen
      | cons c cs =>
          have hs : cs = [] := by simpa [GroupTree.steps] using hlen
          subst hs
          refine ⟨.tip down c, by simp [parseBranch], rfl, rfl⟩
  | node left right ihleft ihright =>
      let k := left.steps.length
      let cs₁ := cs.take k
      let cs₂ := cs.drop k
      have hcs_eq : cs = cs₁ ++ cs₂ := (List.take_append_drop k cs).symm
      have htot : cs.length = left.steps.length + right.steps.length := by
        simpa [GroupTree.steps] using hlen
      have hlen₁ : cs₁.length = left.steps.length := by
        have hk : k ≤ cs.length := by omega
        simp [cs₁, k, List.length_take_of_le hk]
      have hlen₂ : cs₂.length = right.steps.length := by
        simp [cs₂, k, List.length_drop, htot]
      obtain ⟨bl, hbl, hbl_fst, hbl_snd⟩ :=
        ihleft cs₁ (cs₂ ++ rest) hlen₁
      obtain ⟨br, hbr, hbr_fst, hbr_snd⟩ :=
        ihright cs₂ rest hlen₂
      refine ⟨.fork bl br, ?_, ?_, ?_⟩
      · rw [hcs_eq, List.append_assoc]
        simp only [parseBranch]
        rw [hbl]
        dsimp only
        rw [hbr]
      · simp [Branch.unroll, hbl_fst, hbr_fst]
      · simp [Branch.unroll, hbl_snd, hbr_snd, hcs_eq, List.map_append]

private theorem parseGroups_spec (gs : Groups) (cs rest : List Stem)
    (hlen : cs.length = (increments gs).length) :
    ∃ s, parseGroups gs (cs ++ rest) = some (s, rest) ∧
      (Stem.unroll s).1 = gs ∧ (Stem.unroll s).2 = cs.map Stem.plain := by
  induction gs generalizing cs rest with
  | nil =>
      have hcs : cs = [] := by simpa [increments] using hlen
      subst hcs
      exact ⟨.stop, by simp [parseGroups], by simp [Stem.unroll], rfl⟩
  | cons a restGs ih =>
      rcases a with ⟨up, g⟩
      let k := (groupIncrements (up, g)).length
      let cs₁ := cs.take k
      let cs₂ := cs.drop k
      have hcs_eq : cs = cs₁ ++ cs₂ := (List.take_append_drop k cs).symm
      have htot : cs.length = (groupIncrements (up, g)).length +
          (increments restGs).length := by
        simpa [increments] using hlen
      have hlen₁ : cs₁.length = (groupIncrements (up, g)).length := by
        have hk : k ≤ cs.length := by omega
        simp [cs₁, k, List.length_take_of_le hk]
      have hlen₁' : cs₁.length = g.steps.length := by
        rw [hlen₁, groupIncrements_length, ← steps_length g]
      have hlen₂ : cs₂.length = (increments restGs).length := by
        simp [cs₂, k, List.length_drop, htot]
      obtain ⟨b, hb, hb_fst, hb_snd⟩ := parseBranch_spec g cs₁ (cs₂ ++ rest) hlen₁'
      obtain ⟨s, hs, hs_fst, hs_snd⟩ := ih cs₂ rest hlen₂
      refine ⟨.more up b s, ?_, ?_, ?_⟩
      · rw [hcs_eq, List.append_assoc]
        simp only [parseGroups]
        rw [hb]
        dsimp only
        rw [hs]
      · simp [Stem.unroll, hb_fst, hs_fst]
      · simp [Stem.unroll, hb_snd, hs_snd, hcs_eq, List.map_append]

private theorem parseBranch_of_branch (g : Branch) :
    ∀ rest, parseBranch (Branch.unroll g).1 (Branch.childStems g ++ rest) = some (g, rest) := by
  refine branch_induction (P := fun _ => True)
    (Q := fun g => ∀ rest,
      parseBranch (Branch.unroll g).1 (Branch.childStems g ++ rest) = some (g, rest))
    trivial ?_ ?_ ?_ g
  · intro up g' r _ _
    trivial
  · intro down child _ rest
    rfl
  · intro left right ihl ihr rest
    simp only [Branch.unroll, Branch.childStems, List.append_assoc, parseBranch]
    rw [ihl (Branch.childStems right ++ rest)]
    dsimp only
    rw [ihr rest]

private theorem parseGroups_of_stem (s : Stem) (rest : List Stem) :
    parseGroups (Stem.unroll s).1 (Stem.childStems s ++ rest) = some (s, rest) := by
  refine stem_induction
    (P := fun s => parseGroups (Stem.unroll s).1 (Stem.childStems s ++ rest) = some (s, rest))
    (Q := fun _ => True) ?_ ?_ ?_ ?_ s
  · simp [Stem.unroll, Stem.childStems, parseGroups]
  · intro up g r _ ih
    simp only [Stem.unroll, Stem.childStems, List.append_assoc, parseGroups]
    rw [parseBranch_of_branch g (Stem.childStems r ++ rest)]
    dsimp only
    rw [ih]
  · intro down child _
    trivial
  · intro left right _ _
    trivial

/-! ## Addresses and preorder records -/

private theorem isVertex_node_cons_iff {ts : List PlaneTree} {i : ℕ} {v : List ℕ} :
    (PlaneTree.node ts).IsVertex (i :: v) ↔
      ∃ hi : i < ts.length, (ts[i]).IsVertex v := by
  constructor
  · intro h
    unfold PlaneTree.IsVertex at h
    obtain ⟨s, hs⟩ := h
    simp only [PlaneTree.fringe?_node_cons] at hs
    cases hc : ts[i]? with
    | none => simp [hc] at hs
    | some t =>
        have hi : i < ts.length := by
          by_contra hlt
          have hnone : ts[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
          rw [hnone] at hc
          contradiction
        have hs' : t.fringe? v = some s := by simpa [hc] using hs
        have ht : t = ts[i] := by
          rw [List.getElem?_eq_getElem hi] at hc
          exact Option.some.inj hc.symm
        subst ht
        exact ⟨hi, s, hs'⟩
  · rintro ⟨hi, s, hs⟩
    refine ⟨s, ?_⟩
    rw [PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem hi]
    simpa using hs

private theorem isVertex_node_cons_back {ts : List PlaneTree} {i : ℕ} (hi : i < ts.length)
    {v : List ℕ} (hv : (ts[i]).IsVertex v) : (PlaneTree.node ts).IsVertex (i :: v) :=
  isVertex_node_cons_iff.mpr ⟨hi, hv⟩

private theorem isVertex_recordNode_cons_iff {cs : List (Record Groups)} {i : ℕ} {v : List ℕ} :
    (PlaneTree.node (cs.map Record.tree)).IsVertex (i :: v) ↔
      ∃ hi : i < cs.length, (cs[i]).tree.IsVertex v := by
  rw [isVertex_node_cons_iff]
  constructor
  · rintro ⟨hi, hv⟩
    refine ⟨by simpa using hi, ?_⟩
    simpa [List.getElem_map] using hv
  · rintro ⟨hi, hv⟩
    refine ⟨by simpa using hi, ?_⟩
    simpa [List.getElem_map] using hv

private theorem isVertex_recordNode_cons_back {cs : List (Record Groups)} {i : ℕ}
    (hi : i < cs.length) {v : List ℕ} (hv : (cs[i]).tree.IsVertex v) :
    (PlaneTree.node (cs.map Record.tree)).IsVertex (i :: v) :=
  isVertex_recordNode_cons_iff.mpr ⟨hi, hv⟩

private theorem subtree_node_cons {ts : List PlaneTree} {i : ℕ} (hi : i < ts.length)
    (v : (ts[i]).Vertex) :
    subtree (⟨i :: v.1, isVertex_node_cons_back hi v.2⟩ : (PlaneTree.node ts).Vertex) =
      subtree v := by
  have hu := fringe_subtree
    (⟨i :: v.1, isVertex_node_cons_back hi v.2⟩ : (PlaneTree.node ts).Vertex)
  have hv := fringe_subtree v
  rw [PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem hi] at hu
  simp only [Option.bind_some] at hu
  exact Option.some.inj (hu.symm.trans hv)

private theorem outdegree_node_cons {ts : List PlaneTree} {i : ℕ} (hi : i < ts.length)
    (v : (ts[i]).Vertex) :
    outdegree (⟨i :: v.1, isVertex_node_cons_back hi v.2⟩ : (PlaneTree.node ts).Vertex) =
      outdegree v := by
  exact congrArg PlaneTree.rootDegree (subtree_node_cons hi v)

private theorem outdegree_tree_eq {t s : PlaneTree} (h : t = s) (v : List ℕ)
    (hv : t.IsVertex v) :
    outdegree (⟨v, hv⟩ : t.Vertex) = outdegree (⟨v, h ▸ hv⟩ : s.Vertex) := by
  subst h
  rfl

private theorem subtree_root (t : PlaneTree) :
    subtree (⟨[], PlaneTree.isVertex_nil t⟩ : t.Vertex) = t := by
  have h := fringe_subtree (⟨[], PlaneTree.isVertex_nil t⟩ : t.Vertex)
  simp only [PlaneTree.fringe?_nil] at h
  exact Option.some.inj h.symm

private theorem outdegree_root (t : PlaneTree) :
    outdegree (⟨[], PlaneTree.isVertex_nil t⟩ : t.Vertex) = t.rootDegree := by
  change (subtree (⟨[], PlaneTree.isVertex_nil t⟩ : t.Vertex)).rootDegree = t.rootDegree
  rw [subtree_root]

private def RecordGood (r : Record Groups) : Prop :=
  ∃ f : r.tree.Vertex → Groups,
    r.data = preorderList r.tree f ∧
    ∀ u : r.tree.Vertex, (increments (f u)).length = outdegree u

private noncomputable def recordNodeGroups (gs : Groups) (cs : List (Record Groups))
    (f : ∀ j : Fin cs.length, (cs[j]).tree.Vertex → Groups)
    (u : (PlaneTree.node (cs.map Record.tree)).Vertex) : Groups :=
  match h : u.1 with
  | [] => gs
  | j :: v =>
      if hj : j < cs.length then
        f ⟨j, hj⟩ ⟨v, by
          have huv : (PlaneTree.node (cs.map Record.tree)).IsVertex (j :: v) := by
            rw [← h]
            exact u.2
          obtain ⟨_, hv⟩ := isVertex_recordNode_cons_iff.mp huv
          exact hv⟩
      else gs

private theorem recordNodeGroups_root (gs : Groups) (cs : List (Record Groups))
    (f : ∀ j : Fin cs.length, (cs[j]).tree.Vertex → Groups) :
    recordNodeGroups gs cs f ⟨[], PlaneTree.isVertex_nil _⟩ = gs := by
  simp [recordNodeGroups]

private theorem recordNodeGroups_child (gs : Groups) (cs : List (Record Groups))
    (f : ∀ j : Fin cs.length, (cs[j]).tree.Vertex → Groups)
    (i : Fin cs.length) (v : (cs[i]).tree.Vertex) :
    recordNodeGroups gs cs f
      ⟨i.1 :: v.1, isVertex_recordNode_cons_back i.isLt v.2⟩ = f i v := by
  simp only [recordNodeGroups, i.isLt, dite_eq_left]
  congr 2

private theorem recordNode_data_eq_preorderList (gs : Groups) (cs : List (Record Groups))
    (f : ∀ j : Fin cs.length, (cs[j]).tree.Vertex → Groups)
    (hf : ∀ j, (cs[j]).data = preorderList (cs[j]).tree (f j)) :
    (recordNode gs cs).data =
      preorderList (recordNode gs cs).tree (recordNodeGroups gs cs f) := by
  let F := recordNodeGroups gs cs f
  change gs :: cs.flatMap Record.data =
    preorderList (PlaneTree.node (cs.map Record.tree)) F
  rw [preorderList_recordNode]
  have hroot : F ⟨[], PlaneTree.isVertex_nil _⟩ = gs := recordNodeGroups_root gs cs f
  rw [hroot]
  congr 1
  have hblocks :
      (List.ofFn fun i : Fin cs.length =>
        preorderList (cs[i]).tree (fun v =>
          F ⟨i.1 :: v.1, isVertex_recordNode_cons_back i.isLt v.2⟩)) =
      (List.ofFn fun j : Fin cs.length => (cs[j]).data) := by
    apply congrArg List.ofFn
    funext i
    rw [hf i]
    apply congrArg (preorderList (cs[i]).tree)
    funext v
    exact recordNodeGroups_child gs cs f i v
  have hflat : (List.ofFn fun j : Fin cs.length => (cs[j]).data) = cs.map Record.data := by
    apply List.ext_getElem
    · simp
    · intro k hk _
      simp
  rw [hblocks, hflat, List.flatMap_def]

private theorem recordNode_good (gs : Groups) (cs : List (Record Groups))
    (hlen : (increments gs).length = cs.length)
    (hcs : ∀ r ∈ cs, RecordGood r) :
    RecordGood (recordNode gs cs) := by
  classical
  let f : ∀ j : Fin cs.length, (cs[j]).tree.Vertex → Groups :=
    fun j => Classical.choose (hcs (cs[j]) (List.getElem_mem j.isLt))
  have hf_data : ∀ j, (cs[j]).data = preorderList (cs[j]).tree (f j) := fun j =>
    (Classical.choose_spec (hcs (cs[j]) (List.getElem_mem j.isLt))).1
  have hf_inc : ∀ j (v : (cs[j]).tree.Vertex),
      (increments (f j v)).length = outdegree v := fun j =>
    (Classical.choose_spec (hcs (cs[j]) (List.getElem_mem j.isLt))).2
  let F := recordNodeGroups gs cs f
  refine ⟨F, recordNode_data_eq_preorderList gs cs f hf_data, ?_⟩
  change ∀ u : (PlaneTree.node (cs.map Record.tree)).Vertex,
    (increments (F u)).length = outdegree u
  intro u
  rcases u with ⟨addr, haddr⟩
  cases addr with
  | nil =>
      have hF : F ⟨[], haddr⟩ = gs := recordNodeGroups_root gs cs f
      rw [hF, outdegree_root]
      simp only [PlaneTree.rootDegree, PlaneTree.children_node, List.length_map]
      exact hlen
  | cons j v =>
      obtain ⟨hi, hv⟩ := isVertex_recordNode_cons_iff.mp haddr
      let jj : Fin cs.length := ⟨j, hi⟩
      have hF : F ⟨j :: v, haddr⟩ = f jj ⟨v, hv⟩ :=
        recordNodeGroups_child gs cs f jj ⟨v, hv⟩
      rw [hF]
      have hout : outdegree (⟨j :: v, haddr⟩ :
          (PlaneTree.node (cs.map Record.tree)).Vertex) =
          outdegree (⟨v, hv⟩ : (cs[jj]).tree.Vertex) := by
        have hi' : j < (cs.map Record.tree).length := by simpa using hi
        have hv' : ((cs.map Record.tree)[j]'hi').IsVertex v := by
          simpa [List.getElem_map] using hv
        have hout' := outdegree_node_cons (ts := cs.map Record.tree) hi' ⟨v, hv'⟩
        have hget : (cs.map Record.tree)[j] = (cs[jj]).tree := by
          simp [jj]
        rw [hout']
        rw [outdegree_tree_eq hget v hv']
      rw [hout]
      exact hf_inc jj ⟨v, hv⟩

private theorem plain_good_mutual :
    (∀ s : Stem, RecordGood s.plain) ∧
      (∀ g : Branch, ∀ r ∈ (Branch.unroll g).2, RecordGood r) := by
  let P := fun s => RecordGood s.plain ∧ ∀ r ∈ (Stem.unroll s).2, RecordGood r
  let Q := fun g => ∀ r ∈ (Branch.unroll g).2, RecordGood r
  have hstop : P .stop := by
    constructor
    · have hgood : RecordGood (recordNode [] []) :=
        recordNode_good [] [] (by simp [increments]) (by simp)
      simpa [Stem.plain, closeRoot, Stem.unroll] using hgood
    · simp [Stem.unroll]
  have hmore : ∀ up g r, Q g → P r → P (.more up g r) := by
    intro up g r hg hr
    have hchildren : ∀ q ∈ (Stem.unroll (.more up g r)).2, RecordGood q := by
      intro q hq
      simp only [Stem.unroll] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hg q hq
      · exact hr.2 q hq
    constructor
    · have hlen := stemChildren_length (.more up g r)
      have hgood := recordNode_good (Stem.unroll (.more up g r)).1
        (Stem.unroll (.more up g r)).2 hlen.symm hchildren
      simpa only [Stem.plain, closeRoot] using hgood
    · exact hchildren
  have htip : ∀ down s, P s → Q (.tip down s) := by
    intro down child hc q hq
    have hq' : q = child.plain := by
      simpa [Branch.unroll, Stem.plain] using hq
    subst hq'
    exact hc.1
  have hfork : ∀ g h, Q g → Q h → Q (.fork g h) := by
    intro left right hl hr q hq
    simp only [Branch.unroll] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hl q hq
    · exact hr q hq
  have hP : ∀ s, P s := fun s => stem_induction hstop hmore htip hfork s
  have hQ : ∀ g, Q g := fun g => branch_induction hstop hmore htip hfork g
  exact ⟨fun s => (hP s).1, hQ⟩

private theorem plain_good (s : Stem) : RecordGood s.plain := plain_good_mutual.1 s

private theorem decorations_good {N : ℕ} (T : DecoratedTree N) :
    RecordGood (decorations T) :=
  ⟨fun u => (T.decoration u).1, rfl, fun u => (T.decoration u).2⟩

private theorem RecordGood.data_length {r : Record Groups} (h : RecordGood r) :
    r.data.length = r.tree.size := by
  rcases h with ⟨f, hdata, _⟩
  rw [hdata]
  simp [preorderList]

private theorem plain_wf (s : Stem) : RecordWF s.plain := (plain_good s).data_length

private theorem parseForest_records (rs : List (Record Groups))
    (hgood : ∀ r ∈ rs, RecordGood r)
    (hparse : ∀ r ∈ rs, ∀ extra : List Groups,
      ∃ s, parseTree r.tree (r.data ++ extra) = some s ∧ s.plain = r) :
    ∀ extra : List Groups,
      ∃ ss, parseForest (rs.map Record.tree) (rs.flatMap Record.data ++ extra) =
        some (ss, extra) ∧
        ss.map Stem.plain = rs ∧ ss.length = rs.length := by
  induction rs with
  | nil =>
      intro extra
      refine ⟨[], ?_, rfl, rfl⟩
      rw [parseForest.eq_def]
      rfl
  | cons r rs ih =>
      intro extra
      have hgood_r := hgood r (by simp)
      have hgood_rest : ∀ q ∈ rs, RecordGood q := fun q hq => hgood q (by simp [hq])
      have hparse_rest : ∀ q ∈ rs, ∀ extra',
          ∃ s, parseTree q.tree (q.data ++ extra') = some s ∧ s.plain = q :=
        fun q hq extra' => hparse q (by simp [hq]) extra'
      obtain ⟨s, hs, hs_plain⟩ :=
        hparse r (by simp) (rs.flatMap Record.data ++ extra)
      obtain ⟨ss, hss, hss_plain, hss_len⟩ := ih hgood_rest hparse_rest extra
      have hs' : parseTree r.tree (r.data ++ List.flatMap Record.data rs ++ extra) = some s := by
        simpa [List.append_assoc] using hs
      have hdrop : (r.data ++ List.flatMap Record.data rs ++ extra).drop r.tree.size =
          List.flatMap Record.data rs ++ extra := by
        rw [show r.data ++ List.flatMap Record.data rs ++ extra =
          (r.data ++ (List.flatMap Record.data rs ++ extra)) by
            simp [List.append_assoc]]
        rw [← RecordGood.data_length hgood_r]
        simp
      refine ⟨s :: ss, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.flatMap_cons]
        rw [parseForest.eq_def]
        dsimp only
        rw [hs']
        dsimp only
        rw [hdrop]
        rw [hss]
      · simp [hs_plain, hss_plain]
      · simp [hss_len]

private theorem parseTree_good_aux (t : PlaneTree) :
    ∀ (data extra : List Groups), RecordGood ⟨t, data⟩ →
      ∃ s, parseTree t (data ++ extra) = some s ∧ s.plain = ⟨t, data⟩ := by
  induction t using PlaneTree.induction_on with
  | node ts ih =>
      intro data extra hgood
      rcases hgood with ⟨f, hdata, hinc⟩
      let root : (PlaneTree.node ts).Vertex := ⟨[], PlaneTree.isVertex_nil _⟩
      let gs : Groups := f root
      let childRecord : Fin ts.length → Record Groups := fun i =>
        ⟨ts[i], preorderList ts[i] (fun v =>
          f ⟨i.1 :: v.1, isVertex_node_cons_back i.isLt v.2⟩)⟩
      let rs : List (Record Groups) := List.ofFn childRecord
      have hgood_rs : ∀ r ∈ rs, RecordGood r := by
        intro r hr
        rw [List.mem_ofFn] at hr
        rcases hr with ⟨i, hi⟩
        subst r
        refine ⟨fun v => f ⟨i.1 :: v.1, isVertex_node_cons_back i.isLt v.2⟩, rfl, ?_⟩
        intro v
        have h := hinc ⟨i.1 :: v.1, isVertex_node_cons_back i.isLt v.2⟩
        rw [← outdegree_node_cons i.isLt v]
        exact h
      have hparse_rs : ∀ r ∈ rs, ∀ extra',
          ∃ s, parseTree r.tree (r.data ++ extra') = some s ∧ s.plain = r := by
        intro r hr extra'
        rw [List.mem_ofFn] at hr
        rcases hr with ⟨i, hi⟩
        subst r
        have hri : childRecord i ∈ rs := List.mem_ofFn.mpr ⟨i, rfl⟩
        obtain ⟨s, hs, hsp⟩ := ih ts[i] (List.getElem_mem i.isLt) (childRecord i).data extra'
          (hgood_rs (childRecord i) hri)
        refine ⟨s, hs, ?_⟩
        simpa [childRecord] using hsp
      obtain ⟨ss, hforest, hss_plain, _⟩ := parseForest_records rs hgood_rs hparse_rs extra
      have hrsmap : rs.map Record.tree = ts := by
        trans List.ofFn (fun i : Fin ts.length => ts[i])
        · simp [rs, childRecord, List.map_ofFn, Function.comp_def]
        · simp
      have hdata_eq : data = preorderList (PlaneTree.node ts) f := by simpa using hdata
      have hdata' : data = gs :: rs.flatMap Record.data := by
        rw [hdata_eq, preorderList_node ts f]
        congr 1
        have hblocks :
            (List.ofFn fun i : Fin ts.length =>
              preorderList (ts[i]) (fun v =>
                f ⟨i.1 :: v.1, isVertex_node_cons_back i.isLt v.2⟩)) =
            (List.ofFn fun i : Fin ts.length => (childRecord i).data) := by
          apply congrArg List.ofFn
          funext i
          rfl
        have hofn_map : (List.ofFn fun i : Fin ts.length => (childRecord i).data) =
            rs.map Record.data := by
          simp [rs, List.map_ofFn, Function.comp_def]
        rw [hblocks, hofn_map, List.flatMap_def]
      have hlen : ss.length = (increments gs).length := by
        have hss_len : ss.length = rs.length := by
          simpa using congrArg List.length hss_plain
        have hrs_len : rs.length = ts.length := by
          rw [← List.length_map Record.tree, hrsmap]
        calc
          ss.length = ts.length := by rw [hss_len, hrs_len]
          _ = (PlaneTree.node ts).rootDegree := by simp [PlaneTree.rootDegree]
          _ = outdegree root := (outdegree_root _).symm
          _ = (increments gs).length := (hinc root).symm
      obtain ⟨s, hgroups, hunroll1, hunroll2⟩ := parseGroups_spec gs ss [] hlen
      have hgroups' : parseGroups gs ss = some (s, []) := by simpa using hgroups
      have hchildrec : (Stem.unroll s).2 = rs := by
        rw [hunroll2]
        simpa using hss_plain
      have hplain_eq : s.plain = ⟨PlaneTree.node ts, data⟩ := by
        have hrec : s.plain = recordNode gs rs := by
          simp only [Stem.plain, closeRoot]
          rw [hunroll1, hchildrec]
        rw [hrec]
        simp only [recordNode]
        rw [hrsmap, hdata']
      refine ⟨s, ?_, hplain_eq⟩
      have hforest_ts : parseForest ts (rs.flatMap Record.data ++ extra) = some (ss, extra) := by
        rw [← hrsmap]
        exact hforest
      rw [hdata']
      simp only [List.cons_append]
      rw [parseTree]
      simp only [PlaneTree.children_node]
      rw [hforest_ts]
      dsimp only
      rw [hgroups']
      simp

private theorem plain_eq_recordNode (s : Stem) :
    s.plain = recordNode (stemGroups s) ((Stem.childStems s).map Stem.plain) := by
  obtain ⟨h1, h2⟩ := stem_unroll_eq s
  simp only [Stem.plain, closeRoot]
  rw [h1, h2]

private theorem parseGroups_stemGroups (s : Stem) :
    parseGroups (stemGroups s) (Stem.childStems s) = some (s, []) := by
  obtain ⟨h1, _⟩ := stem_unroll_eq s
  rw [← h1]
  simpa using parseGroups_of_stem s []

private theorem parseForest_nil_extra (extra : List Groups) :
    parseForest [] extra = some ([], extra) := by
  rw [parseForest.eq_def]

private theorem parseForest_plain_aux (cs : List Stem)
    (h : ∀ t ∈ cs, ∀ extra : List Groups,
      parseTree t.plain.tree (t.plain.data ++ extra) = some t) :
    ∀ extra : List Groups,
      parseForest (cs.map fun t => t.plain.tree)
        ((cs.flatMap fun t => t.plain.data) ++ extra) = some (cs, extra) := by
  induction cs with
  | nil =>
      intro extra
      simpa using parseForest_nil_extra extra
  | cons t ts ih =>
      intro extra
      have ih' := ih (fun q hq => h q (by simp [hq]))
      let rest := (ts.flatMap fun q => q.plain.data) ++ extra
      have ht := h t (by simp) rest
      have hsplit : ((t :: ts).flatMap fun q => q.plain.data) ++ extra =
          t.plain.data ++ rest := by
        simp [rest, List.flatMap_cons, List.append_assoc]
      rw [hsplit]
      simp only [List.map_cons]
      rw [parseForest.eq_def]
      dsimp only
      rw [ht]
      dsimp only
      have hdrop : (t.plain.data ++ rest).drop t.plain.tree.size = rest := by
        rw [← plain_wf t, List.drop_append_length]
      rw [hdrop]
      have ih'' : parseForest (ts.map fun q => q.plain.tree) rest = some (ts, extra) := ih' extra
      rw [ih'']

private theorem parseTree_plain_mutual :
    (∀ s : Stem, ∀ extra : List Groups,
      parseTree s.plain.tree (s.plain.data ++ extra) = some s ∧
      ∀ t ∈ Stem.childStems s, ∀ extra' : List Groups,
        parseTree t.plain.tree (t.plain.data ++ extra') = some t) ∧
    (∀ g : Branch, ∀ t ∈ Branch.childStems g, ∀ extra : List Groups,
      parseTree t.plain.tree (t.plain.data ++ extra) = some t) := by
  let P := fun s : Stem =>
    (∀ extra : List Groups, parseTree s.plain.tree (s.plain.data ++ extra) = some s) ∧
    (∀ t ∈ Stem.childStems s, ∀ extra : List Groups,
      parseTree t.plain.tree (t.plain.data ++ extra) = some t)
  let Q := fun g : Branch =>
    ∀ t ∈ Branch.childStems g, ∀ extra : List Groups,
      parseTree t.plain.tree (t.plain.data ++ extra) = some t
  have hstop : P .stop := by
    constructor
    · intro extra
      have hplain : Stem.plain .stop = recordNode [] [] := rfl
      rw [hplain]
      change parseTree (PlaneTree.node ([] : List PlaneTree))
        (([] : Groups) :: (extra : List Groups)) = some .stop
      rw [parseTree.eq_def]
      simp only [PlaneTree.children_node]
      rw [parseForest_nil_extra]
      dsimp only
      simp [parseGroups]
    · simp [Stem.childStems]
  have hmore : ∀ up g r, Q g → P r → P (.more up g r) := by
    intro up g r hg hr
    have hchild : ∀ t ∈ Stem.childStems (.more up g r), ∀ extra : List Groups,
        parseTree t.plain.tree (t.plain.data ++ extra) = some t := by
      intro t ht extra
      simp only [Stem.childStems] at ht
      rcases List.mem_append.mp ht with ht | ht
      · exact hg t ht extra
      · exact hr.2 t ht extra
    constructor
    · intro extra
      let cs := Stem.childStems (.more up g r)
      let gs := stemGroups (.more up g r)
      have hplain := plain_eq_recordNode (.more up g r)
      rw [hplain]
      simp only [recordNode, List.map_map, Function.comp_def, List.flatMap_map]
      change parseTree (PlaneTree.node (cs.map fun t => t.plain.tree))
        ((gs :: cs.flatMap fun t => t.plain.data) ++ extra) = some (.more up g r)
      simp only [List.cons_append]
      rw [parseTree.eq_def]
      simp only [PlaneTree.children_node]
      rw [parseForest_plain_aux cs hchild extra]
      dsimp only
      rw [show gs = stemGroups (.more up g r) from rfl]
      rw [parseGroups_stemGroups]
      simp
    · exact hchild
  have htip : ∀ down s, P s → Q (.tip down s) := by
    intro down child hc t ht extra
    simp only [Branch.childStems, List.mem_singleton] at ht
    subst ht
    exact hc.1 extra
  have hfork : ∀ g h, Q g → Q h → Q (.fork g h) := by
    intro left right hl hr t ht extra
    simp only [Branch.childStems, List.mem_append] at ht
    rcases ht with ht | ht
    · exact hl t ht extra
    · exact hr t ht extra
  have hP : ∀ s, P s := fun s => stem_induction hstop hmore htip hfork s
  have hQ : ∀ g, Q g := fun g => branch_induction hstop hmore htip hfork g
  refine ⟨?_, hQ⟩
  intro s extra
  exact ⟨(hP s).1 extra, (hP s).2⟩

private theorem parseTree_plain (s : Stem) (extra : List Groups) :
    parseTree s.plain.tree (s.plain.data ++ extra) = some s :=
  (parseTree_plain_mutual.1 s extra).1

private theorem record_eta (r : Record Groups) :
    (⟨r.tree, r.data⟩ : Record Groups) = r := by
  cases r
  rfl

private theorem parseTree_decorations {N : ℕ} (T : DecoratedTree N) :
    ∃ s, parseTree T.tree (decorations T).data = some s ∧ s.plain = decorations T := by
  obtain ⟨s, hs, hsp⟩ :=
    parseTree_good_aux T.tree (decorations T).data [] (decorations_good T)
  refine ⟨s, by simpa using hs, ?_⟩
  rw [hsp]
  exact record_eta (decorations T)

/-! ## Recovering labels from the decoration increments -/

private noncomputable def recoverLabel (t : PlaneTree) (f : t.Vertex → Groups)
    (a : List ℕ) (ha : t.IsVertex a) : ℤ :=
  if h : a = [] then 0
  else
    let hdrop : t.IsVertex a.dropLast := PlaneTree.isVertex_dropLast ha
    recoverLabel t f a.dropLast hdrop +
      (increments (f ⟨a.dropLast, hdrop⟩)).getD (a.getLast h) 0
termination_by a.length
decreasing_by
  simp only [List.length_dropLast]
  have hpos : 0 < a.length := List.length_pos_iff.mpr h
  omega

private theorem recoverLabel_eq (t : PlaneTree) (f : t.Vertex → Groups)
    (a : List ℕ) (ha : t.IsVertex a) :
    recoverLabel t f a ha =
      if h : a = [] then 0
      else
        let hdrop : t.IsVertex a.dropLast := PlaneTree.isVertex_dropLast ha
        recoverLabel t f a.dropLast hdrop +
          (increments (f ⟨a.dropLast, hdrop⟩)).getD (a.getLast h) 0 := by
  rw [recoverLabel]

private theorem recoverLabel_root (t : PlaneTree) (f : t.Vertex → Groups) :
    recoverLabel t f [] (PlaneTree.isVertex_nil t) = 0 := by
  rw [recoverLabel_eq]
  simp

private theorem recoverLabel_child (t : PlaneTree) (f : t.Vertex → Groups)
    (u : t.Vertex) (i : Fin (outdegree u)) :
    recoverLabel t f (u.1 ++ [i.1]) (childVertex u i).2 =
      recoverLabel t f u.1 u.2 + (increments (f u)).getD i.1 0 := by
  rw [recoverLabel_eq t f (u.1 ++ [i.1]) (childVertex u i).2]
  have hne : u.1 ++ [i.1] ≠ [] := by simp
  rw [dite_eq_right hne]
  simp only [List.dropLast_concat, List.getLast_append_singleton]
  have hdropvis : t.IsVertex u.1 := by
    simpa [childVertex] using PlaneTree.isVertex_dropLast (childVertex u i).2
  have hfu : f ⟨u.1, hdropvis⟩ = f u := by
    congr 1
  rw [hfu]

private theorem label_eq_recoverLabel {t : PlaneTree} (f : t.Vertex → Groups)
    (l : t.Vertex → ℤ)
    (hroot : l ⟨[], PlaneTree.isVertex_nil t⟩ = 0)
    (hchild : ∀ (u : t.Vertex) (i : Fin (outdegree u)),
      l (childVertex u i) = l u + (increments (f u)).getD i.1 0) :
    ∀ u, l u = recoverLabel t f u.1 u.2 := by
  suffices ∀ n, ∀ u : t.Vertex, u.1.length = n → l u = recoverLabel t f u.1 u.2 from
    fun u => this u.1.length u rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro u hlen
      by_cases hnil : u.1 = []
      · have hu : u = ⟨[], PlaneTree.isVertex_nil t⟩ := Subtype.ext hnil
        subst hu
        simp [hroot, recoverLabel_root]
      · let a : List ℕ := u.1.dropLast
        let ha : t.IsVertex a := PlaneTree.isVertex_dropLast u.2
        have hp_len : a.length < n := by
          have hpos : 0 < u.1.length := List.length_pos_iff.mpr hnil
          simp only [a, List.length_dropLast]
          omega
        let j := u.1.getLast hnil
        have hu_eq : u.1 = a ++ [j] := by
          exact (List.dropLast_append_getLast hnil).symm
        have hj : j < outdegree ⟨a, ha⟩ := by
          have hvis : t.IsVertex (a ++ [j]) := by rw [← hu_eq]; exact u.2
          have hiff := PlaneTree.isVertex_append_singleton_iff (fringe_subtree ⟨a, ha⟩) j
          have hlt := hiff.mp hvis
          simpa [outdegree] using hlt
        let c : t.Vertex := childVertex ⟨a, ha⟩ ⟨j, hj⟩
        have hcu : c.1 = u.1 := by
          simp only [c, childVertex]
          exact hu_eq.symm
        have hcu' : c = u := Subtype.ext hcu
        calc
          l u = l c := by rw [← hcu']
          _ = l ⟨a, ha⟩ + (increments (f ⟨a, ha⟩)).getD j 0 := hchild ⟨a, ha⟩ ⟨j, hj⟩
          _ = recoverLabel t f a ha + (increments (f ⟨a, ha⟩)).getD j 0 := by
                rw [ih a.length hp_len ⟨a, ha⟩ rfl]
          _ = recoverLabel t f u.1 u.2 := by
                rw [recoverLabel_eq t f u.1 u.2]
                rw [dite_eq_right hnil]

/-! ## The two inverse constructions -/

private noncomputable def plainGroups (s : Stem) : s.plain.tree.Vertex → Groups :=
  Classical.choose (plain_good s)

private theorem plainGroups_data (s : Stem) :
    s.plain.data = preorderList s.plain.tree (plainGroups s) :=
  (Classical.choose_spec (plain_good s)).1

private theorem plainGroups_increments (s : Stem) (u : s.plain.tree.Vertex) :
    (increments (plainGroups s u)).length = outdegree u :=
  (Classical.choose_spec (plain_good s)).2 u

private noncomputable def decoratedOfSyntax {N : ℕ} (s : SyntaxTree N) : DecoratedTree N where
  tree := s.1.plain.tree
  size_eq := s.2
  decoration u := ⟨plainGroups s.1 u, plainGroups_increments s.1 u⟩
  label u := recoverLabel s.1.plain.tree (plainGroups s.1) u.1 u.2
  label_root := recoverLabel_root _ _
  label_child := by
    intro u i
    exact recoverLabel_child _ _ u i

private theorem decorations_decoratedOfSyntax {N : ℕ} (s : SyntaxTree N) :
    decorations (decoratedOfSyntax s) = s.1.plain := by
  have hdata := plainGroups_data s.1
  rw [← record_eta s.1.plain]
  change (⟨s.1.plain.tree, preorderList s.1.plain.tree (plainGroups s.1)⟩ : Record Groups) =
    ⟨s.1.plain.tree, s.1.plain.data⟩
  rw [← hdata]

private noncomputable def toSyntax {N : ℕ} (T : DecoratedTree N) : SyntaxTree N :=
  let h := parseTree_decorations T
  ⟨Classical.choose h, by
    have hs := (Classical.choose_spec h).2
    rw [hs]
    exact T.size_eq
  ⟩

private theorem toSyntax_spec {N : ℕ} (T : DecoratedTree N) :
    parseTree T.tree (decorations T).data = some (toSyntax T).1 ∧
      (toSyntax T).1.plain = decorations T := by
  unfold toSyntax
  exact Classical.choose_spec (parseTree_decorations T)

private theorem decorations_injective {N : ℕ} {T₁ T₂ : DecoratedTree N}
    (h : decorations T₁ = decorations T₂) : T₁ = T₂ := by
  have htree : T₁.tree = T₂.tree := congrArg Record.tree h
  have hlist : preorderList T₁.tree (fun u => (T₁.decoration u).1) =
      preorderList T₂.tree (fun u => (T₂.decoration u).1) := congrArg Record.data h
  cases T₁ with
  | mk tree₁ size₁ dec₁ label₁ root₁ child₁ =>
      cases T₂ with
      | mk tree₂ size₂ dec₂ label₂ root₂ child₂ =>
          dsimp only at htree hlist
          subst tree₂
          have hdec : ∀ u : tree₁.Vertex, (dec₁ u).1 = (dec₂ u).1 := by
            intro u
            let i : Fin tree₁.size := tree₁.dfsEquiv.symm u
            have hi : tree₁.dfsEquiv i = u := Equiv.apply_symm_apply tree₁.dfsEquiv u
            have hget := congrArg (fun l : List Groups => l[i.1]?) hlist
            simp only [preorderList, List.getElem?_ofFn, dite_eq_left i.isLt] at hget
            have hval : (dec₁ (tree₁.dfsEquiv i)).1 = (dec₂ (tree₁.dfsEquiv i)).1 :=
              Option.some.inj hget
            rw [hi] at hval
            exact hval
          have hdec_fun : dec₁ = dec₂ := by
            funext u
            exact Subtype.ext (hdec u)
          have hlabel : label₁ = label₂ := by
            funext u
            have h₁ := label_eq_recoverLabel (fun v => (dec₁ v).1) label₁ root₁ child₁ u
            have h₂ := label_eq_recoverLabel (fun v => (dec₁ v).1) label₂ root₂
              (by
                intro v j
                have hc := child₂ v j
                have hdv : (dec₂ v).1 = (dec₁ v).1 :=
                  (congrArg Subtype.val (congrFun hdec_fun v)).symm
                rw [hdv] at hc
                exact hc)
              u
            rw [h₁, h₂]
          cases hdec_fun
          cases hlabel
          rfl

private noncomputable def plainEquivEquiv (N : ℕ) : DecoratedTree N ≃ SyntaxTree N where
  toFun := toSyntax
  invFun := decoratedOfSyntax
  left_inv := by
    intro T
    apply decorations_injective
    rw [decorations_decoratedOfSyntax, (toSyntax_spec T).2]
  right_inv := by
    intro s
    let s' := toSyntax (decoratedOfSyntax s)
    have hparse1 : parseTree s.1.plain.tree (s.1.plain.data ++ []) = some s'.1 := by
      have h := (toSyntax_spec (decoratedOfSyntax s)).1
      rw [decorations_decoratedOfSyntax] at h
      simpa [s', decoratedOfSyntax] using h
    have hparse2 : parseTree s.1.plain.tree (s.1.plain.data ++ []) = some s.1 :=
      parseTree_plain s.1 []
    have hs_eq : s'.1 = s.1 := by
      rw [hparse2] at hparse1
      exact (Option.some.inj hparse1).symm
    exact Subtype.ext hs_eq

/-- The decorated trees with `N` vertices are equivalent to the syntax trees with `N` vertices,
and the equivalence preserves the preorder record of groups. -/
theorem plainEquiv (N : ℕ) :
    ∃ e : DecoratedTree N ≃ SyntaxTree N, ∀ T, decorations T = (e T).1.plain := by
  refine ⟨plainEquivEquiv N, ?_⟩
  intro T
  exact (toSyntax_spec T).2.symm

end

end BrownianMap.TriCoding
