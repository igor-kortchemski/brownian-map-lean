/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.CodingDefs

import all BGW.RandomMaps.LabelledMobileAuxBase
import Mathlib.Data.List.Indexes
import Mathlib.Data.List.OfFn

/-!
# Preorder records

The data of the vertices of a plane tree listed in depth-first order, its decomposition at the
root, and two facts on the fringe subtrees of the children of a vertex.
-/

@[expose] public section

open BGW BGW.PlaneTree

namespace BrownianMap.TriCoding

noncomputable section

/-- The fringe subtree at a child is the corresponding child of the fringe subtree. -/
theorem fringe_child {t : PlaneTree} {a : List ℕ} {ts : List PlaneTree}
    (h : t.fringe? a = some (PlaneTree.node ts)) (j : ℕ) (hj : j < ts.length) :
    t.fringe? (a ++ [j]) = some ts[j] := by
  rw [PlaneTree.fringe?_append, h, Option.bind_some, PlaneTree.fringe?_node_cons,
    List.getElem?_eq_getElem hj]
  rfl

/-- The out-degree of a vertex is the number of subtrees of its fringe subtree. -/
theorem outdegree_of_fringe {t : PlaneTree} {a : List ℕ} {ts : List PlaneTree}
    (h : t.fringe? a = some (PlaneTree.node ts)) (ha : t.IsVertex a) :
    BGW.RandomMaps.outdegree (⟨a, ha⟩ : t.Vertex) = ts.length := by
  have hs := (BGW.RandomMaps.fringe_subtree (⟨a, ha⟩ : t.Vertex)).symm.trans h
  simp [BGW.RandomMaps.outdegree, Option.some.inj hs]

/-- A record is well formed when it has one datum for each vertex of its tree. -/
def RecordWF {α : Type} (r : Record α) : Prop := r.data.length = r.tree.size

/-- Attaching a root to well formed records gives a well formed record. -/
theorem recordNode_wf {α : Type} (x : α) (cs : List (Record α))
    (h : ∀ r ∈ cs, RecordWF r) : RecordWF (recordNode x cs) := by
  simp only [RecordWF, recordNode, List.length_cons, List.length_flatMap,
    PlaneTree.size_node, List.map_map, Function.comp_def]
  rw [List.map_congr_left fun r hr => h r hr]
  omega

/-- The values of a function on the vertices of a plane tree, in depth-first order. -/
def preorderList {α : Type} (t : PlaneTree) (f : t.Vertex → α) : List α :=
  List.ofFn fun i : Fin t.size => f (t.dfsEquiv i)

/-- The depth-first list of values, read along the list of vertex addresses. -/
theorem preorderList_eq_pmap {α : Type} (t : PlaneTree) (f : t.Vertex → α) :
    preorderList t f =
      t.vertices.pmap (fun u hu => f ⟨u, (mem_vertices_iff t u).1 hu⟩) (fun _ hu => hu) := by
  apply List.ext_getElem
  · simp [preorderList, length_vertices]
  · intro i hi _
    simp only [preorderList, List.getElem_ofFn, List.getElem_pmap]
    apply congrArg f
    apply Subtype.ext
    simp only [dfsEquiv_apply_val]

/-- Two indexed maps of a list agree when the two functions agree everywhere. -/
theorem mapIdx_congr {α β : Type} (f g : ℕ → α → β) (l : List α)
    (h : ∀ i a, f i a = g i a) : l.mapIdx f = l.mapIdx g := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mapIdx_cons]
    rw [h 0 a]
    exact congrArg (g 0 a :: ·) (ih (fun i => f (i + 1)) (fun i => g (i + 1))
      (fun i b => h (i + 1) b))

private def blocksFrom (ts : List PlaneTree) (k : ℕ) : List (List (List ℕ)) :=
  match ts with
  | [] => []
  | t :: ts => (t.vertices.map (List.cons k)) :: blocksFrom ts (k + 1)

private theorem mapIdx_vertices_eq_blocks (ts : List PlaneTree) (k : ℕ) :
    (ts.mapIdx fun i t => t.vertices.map (List.cons (k + i))) = blocksFrom ts k := by
  induction ts generalizing k with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.mapIdx_cons, blocksFrom]
    congr 1
    rw [show (ts.mapIdx fun i t => t.vertices.map (List.cons (k + (i + 1)))) =
      ts.mapIdx fun i t => t.vertices.map (List.cons (k + 1 + i)) by
        apply mapIdx_congr
        intro i t
        rw [show k + (i + 1) = k + 1 + i by omega]]
    exact ih (k + 1)

private theorem blocksFrom_ofFn (ts : List PlaneTree) (k : ℕ) :
    blocksFrom ts k =
      List.ofFn fun i : Fin ts.length => ts[i].vertices.map (List.cons (k + i.1)) := by
  induction ts generalizing k with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.length_cons, List.ofFn_succ, blocksFrom]
    congr 1
    rw [ih (k + 1)]
    apply congrArg List.ofFn
    funext i
    simp only [Fin.val_succ]
    have hget : (t :: ts)[i.succ] = ts[i] := rfl
    rw [hget, show k + (i.1 + 1) = k + 1 + i.1 by omega]

private theorem blocksFrom_map_tree {α : Type} (cs : List (Record α)) (k : ℕ) :
    blocksFrom (cs.map Record.tree) k =
      List.ofFn fun i : Fin cs.length =>
        (cs[i]).tree.vertices.map (List.cons (k + i.1)) := by
  induction cs generalizing k with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.length_cons, List.ofFn_succ, blocksFrom]
    congr 1
    rw [ih (k + 1)]
    apply congrArg List.ofFn
    funext i
    have hget : (r :: rs)[i.succ] = rs[i] := by
      simp [Fin.succ, List.getElem_cons_succ]
    simp only [hget, Fin.val_succ]
    rw [show k + (i.1 + 1) = k + 1 + i.1 by omega]

private theorem pmap_flatten {α β : Type} {P : α → Prop} (f : ∀ a, P a → β)
    (ls : List (List α)) (h : ∀ a ∈ ls.flatten, P a) :
    ls.flatten.pmap f h =
      (ls.pmap (fun l hl => l.pmap f (fun a ha => h a (List.mem_flatten.mpr ⟨l, hl, ha⟩)))
        (fun _ l => l)).flatten := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have htail : ∀ a ∈ ls.flatten, P a := fun a ha =>
      h a (by simp only [List.flatten_cons]; exact List.mem_append_right _ ha)
    simp only [List.flatten_cons, List.pmap_append, List.pmap_cons]
    congr 1
    rw [ih htail]
    apply congrArg List.flatten
    apply List.pmap_congr_left
    intro l' hl' h₁ h₂
    apply List.pmap_congr_left
    intro a ha h₃ h₄
    rfl

private theorem pmap_ofFn {α β : Type} {P : α → Prop} (f : ∀ a, P a → β)
    {n : ℕ} (g : Fin n → α) :
    ∀ (h : ∀ a ∈ List.ofFn g, P a),
      (List.ofFn g).pmap f h =
        List.ofFn fun i => f (g i) (h (g i) (List.mem_ofFn.mpr ⟨i, rfl⟩)) := by
  intro h
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.getElem_pmap, List.getElem_ofFn]

/-- The depth-first list at a root is the root value followed by the lists of the subtrees. -/
theorem preorderList_node {α : Type} (ts : List PlaneTree)
    (f : (PlaneTree.node ts).Vertex → α) :
    preorderList (PlaneTree.node ts) f =
      f ⟨[], isVertex_nil _⟩ ::
        (List.ofFn fun i : Fin ts.length =>
          preorderList (ts[i]) (fun v =>
            f ⟨i.1 :: v.1, by
              obtain ⟨s, hs⟩ := v.2
              refine ⟨s, ?_⟩
              rw [PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem i.isLt]
              simpa using hs⟩)).flatten := by
  rw [preorderList_eq_pmap]
  simp only [vertices_node, List.pmap_cons]
  rw [pmap_flatten]
  congr 1
  have hblocks : (List.mapIdx (fun i t => t.vertices.map (fun u => i :: u)) ts) =
      blocksFrom ts 0 := by
    simpa using mapIdx_vertices_eq_blocks ts 0
  simp only [hblocks, blocksFrom_ofFn, Nat.zero_add]
  apply congrArg List.flatten
  rw [pmap_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [List.pmap_map]
  rw [preorderList_eq_pmap]
  apply List.pmap_congr_left
  intro u hu h₁ h₂
  rfl

/-- `preorderList_node` for the tree underlying a list of records. -/
theorem preorderList_recordNode {α : Type} (cs : List (Record α))
    (f : (PlaneTree.node (cs.map Record.tree)).Vertex → α) :
    preorderList (PlaneTree.node (cs.map Record.tree)) f =
      f ⟨[], isVertex_nil _⟩ ::
        (List.ofFn fun i : Fin cs.length =>
          preorderList (cs[i]).tree (fun v =>
            f ⟨i.1 :: v.1, by
              obtain ⟨s, hs⟩ := v.2
              refine ⟨s, ?_⟩
              rw [PlaneTree.fringe?_node_cons, List.getElem?_map,
                List.getElem?_eq_getElem i.isLt]
              simpa using hs⟩)).flatten := by
  rw [preorderList_eq_pmap]
  simp only [vertices_node, List.pmap_cons]
  rw [pmap_flatten]
  congr 1
  have hblocks : (List.mapIdx (fun i t => List.map (fun u => i :: u) t.vertices)
      (List.map Record.tree cs)) = blocksFrom (List.map Record.tree cs) 0 := by
    simpa using mapIdx_vertices_eq_blocks (List.map Record.tree cs) 0
  simp only [hblocks, blocksFrom_map_tree, Nat.zero_add]
  apply congrArg List.flatten
  rw [pmap_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [List.pmap_map]
  rw [preorderList_eq_pmap]
  apply List.pmap_congr_left
  intro u hu h₁ h₂
  rfl

end

end BrownianMap.TriCoding
