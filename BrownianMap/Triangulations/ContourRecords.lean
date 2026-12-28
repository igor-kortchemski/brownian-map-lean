/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.ContourDefs
import all BGW.Tree.ContourBracket

/-!
# Increments of the contour and records
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.StableTrees
open scoped ENNReal NNReal

namespace BrownianMap

private lemma cyclicWalk_degrees_eq_lukasiewicz (t : PlaneTree) {k : ℕ} (hk : k ≤ t.size) :
    cyclicWalk t.degrees k = t.lukasiewicz k := by
  induction k with
  | zero => simp [cyclicWalk, lukasiewicz]
  | succ k ih =>
    have hk' : k < t.size := by omega
    have hle : k ≤ t.size := by omega
    rw [cyclicWalk, Finset.sum_range_succ]
    change (∑ i ∈ Finset.range k, ((t.degrees.getD (i % t.degrees.length) 0 : ℤ) - 1)) +
        ((t.degrees.getD (k % t.degrees.length) 0 : ℤ) - 1) = t.lukasiewicz (k + 1)
    rw [show (∑ i ∈ Finset.range k,
        ((t.degrees.getD (i % t.degrees.length) 0 : ℤ) - 1)) =
        cyclicWalk t.degrees k from rfl, ih hle]
    change t.lukasiewicz k + ((t.degrees.getD (k % t.degrees.length) 0 : ℤ) - 1) =
      (t.increments.take (k + 1)).sum
    rw [List.sum_take_succ t.increments k (by simpa [length_increments] using hk')]
    unfold lukasiewicz increments
    have hdeg : k < t.degrees.length := by rwa [length_degrees]
    have hmod : k % t.degrees.length = k := Nat.mod_eq_of_lt hdeg
    rw [hmod, List.getD_eq_getElem _ _ hdeg, List.getElem_map]


private lemma recordCount_cyclicWalk_eq (t : PlaneTree) {i j : ℕ} (hj : j < t.size) :
    recordCount (cyclicWalk t.degrees) i j = recordCount t.lukasiewicz i j := by
  unfold recordCount
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨hk, hpred⟩
    refine ⟨hk, fun l hl => ?_⟩
    have hl' := Finset.mem_Icc.mp hl
    have hk_le : k ≤ t.size := by omega
    have hl_le : l ≤ t.size := by omega
    have h1 := cyclicWalk_degrees_eq_lukasiewicz t hk_le
    have h2 := cyclicWalk_degrees_eq_lukasiewicz t hl_le
    have hp := hpred l (Finset.mem_Icc.mpr hl')
    rwa [h1, h2] at hp
  · rintro ⟨hk, hpred⟩
    refine ⟨hk, fun l hl => ?_⟩
    have hl' := Finset.mem_Icc.mp hl
    have hk_le : k ≤ t.size := by omega
    have hl_le : l ≤ t.size := by omega
    have h1 := cyclicWalk_degrees_eq_lukasiewicz t hk_le
    have h2 := cyclicWalk_degrees_eq_lukasiewicz t hl_le
    rw [h1, h2]
    exact hpred l (Finset.mem_Icc.mpr hl')


/-- First visit time of the vertex at DFS index `k`. -/
private def discovery (t : PlaneTree) (k : ℕ) : ℕ := 2 * k - t.heightSeq k

private lemma heightSeq_zero (t : PlaneTree) : t.heightSeq 0 = 0 := by
  have hpos := size_pos t
  rw [heightSeq_of_lt t hpos]
  cases t with
  | node ts => simp [PlaneTree.height]

private lemma discovery_zero (t : PlaneTree) : discovery t 0 = 0 := by
  simp [discovery, heightSeq_zero]

private lemma discovery_succ_le (t : PlaneTree) (k : ℕ) :
    discovery t k + 1 ≤ discovery t (k + 1) := by
  have h1 := heightSeq_le t k
  have h2 := heightSeq_le t (k + 1)
  have hstep := heightSeq_succ_le t k
  unfold discovery
  omega

private lemma discovery_add_le (t : PlaneTree) {a b : ℕ} (hab : a ≤ b) :
    discovery t a + (b - a) ≤ discovery t b := by
  have aux : ∀ d a, discovery t a + d ≤ discovery t (a + d) := by
    intro d
    induction d with
    | zero => intro a; simp
    | succ d ih =>
      intro a
      have h1 := ih a
      have h2 := discovery_succ_le t (a + d)
      rw [show a + (d + 1) = (a + d) + 1 by omega]
      omega
  have h := aux (b - a) a
  rwa [Nat.add_sub_of_le hab] at h

/-- DFS indices of vertices discovered by time `s`. -/
private def discoveredSet (t : PlaneTree) (s : ℕ) : Finset ℕ :=
  (Finset.range t.size).filter fun k => discovery t k ≤ s

/-- Largest DFS index of a vertex discovered by time `s`, when the tree is nonempty. -/
private def lastDiscovered (t : PlaneTree) (s : ℕ) : ℕ := (discoveredSet t s).card - 1

private lemma mem_discoveredSet_iff (t : PlaneTree) (s k : ℕ) :
    k ∈ discoveredSet t s ↔ k < t.size ∧ discovery t k ≤ s := by
  simp [discoveredSet, Finset.mem_range]

private lemma discoveredSet_downward (t : PlaneTree) (s : ℕ) {a b : ℕ} (hab : a ≤ b)
    (hb : b ∈ discoveredSet t s) : a ∈ discoveredSet t s := by
  rw [mem_discoveredSet_iff] at hb ⊢
  by_cases hba : b = a
  · subst hba
    exact hb
  · have hle : discovery t a + (b - a) ≤ discovery t b :=
      discovery_add_le t hab
    have hpos : 0 < b - a := by omega
    omega

private lemma discoveredSet_nonempty (t : PlaneTree) (s : ℕ) : 0 ∈ discoveredSet t s := by
  rw [mem_discoveredSet_iff]
  exact ⟨size_pos t, by rw [discovery_zero]; exact Nat.zero_le s⟩

private lemma discoveredSet_eq_range (t : PlaneTree) (s : ℕ) :
    discoveredSet t s = Finset.range (lastDiscovered t s + 1) := by
  let S := discoveredSet t s
  have hdown : ∀ {a b : ℕ}, a ≤ b → b ∈ S → a ∈ S :=
    fun hab hb => discoveredSet_downward t s hab hb
  have h0 : 0 ∈ S := discoveredSet_nonempty t s
  have hcardpos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hS : lastDiscovered t s + 1 = S.card := by
    have hpos' : 0 < (discoveredSet t s).card := hcardpos
    change (discoveredSet t s).card - 1 + 1 = (discoveredSet t s).card
    omega
  ext x
  constructor
  · intro hx
    have hsub : Finset.range (x + 1) ⊆ S := by
      intro y hy
      rw [Finset.mem_range] at hy
      exact hdown (by omega) hx
    have hcard : x + 1 ≤ S.card := by
      simpa [Finset.card_range] using Finset.card_le_card hsub
    rw [Finset.mem_range]
    omega
  · intro hx
    rw [Finset.mem_range] at hx
    by_contra hnot
    have hsub : S ⊆ Finset.range x := by
      intro y hy
      rw [Finset.mem_range]
      by_contra hyx
      exact hnot (hdown (by omega : x ≤ y) hy)
    have hcard : S.card ≤ x := by
      simpa [Finset.card_range] using Finset.card_le_card hsub
    omega

private lemma discovery_le_iff_le_lastDiscovered (t : PlaneTree) {s k : ℕ} (hk : k < t.size) :
    discovery t k ≤ s ↔ k ≤ lastDiscovered t s := by
  rw [show k ≤ lastDiscovered t s ↔ k < lastDiscovered t s + 1 from Nat.lt_succ_iff.symm]
  rw [← Finset.mem_range, ← discoveredSet_eq_range, mem_discoveredSet_iff, and_iff_right hk]

private lemma lastDiscovered_lt (t : PlaneTree) (s : ℕ) : lastDiscovered t s < t.size := by
  have hsub : discoveredSet t s ⊆ Finset.range t.size := Finset.filter_subset _ _
  have hpos : 0 < (discoveredSet t s).card :=
    Finset.card_pos.mpr ⟨0, discoveredSet_nonempty t s⟩
  have hle : (discoveredSet t s).card ≤ t.size := by
    simpa [Finset.card_range] using Finset.card_le_card hsub
  unfold lastDiscovered
  omega

private lemma lastDiscovered_mono (t : PlaneTree) {s s' : ℕ} (h : s ≤ s') :
    lastDiscovered t s ≤ lastDiscovered t s' := by
  unfold lastDiscovered
  apply Nat.sub_le_sub_right
  apply Finset.card_le_card
  intro k hk
  rw [mem_discoveredSet_iff] at hk ⊢
  exact ⟨hk.1, le_trans hk.2 h⟩

private lemma lastDiscovered_growth (t : PlaneTree) {s s' : ℕ} (h : s ≤ s') :
    lastDiscovered t s' - lastDiscovered t s ≤ s' - s := by
  let i := lastDiscovered t s
  let j := lastDiscovered t s'
  have hi : i < t.size := lastDiscovered_lt t s
  have hj : j < t.size := lastDiscovered_lt t s'
  have hij : i ≤ j := lastDiscovered_mono t h
  by_contra hlt
  have hk_le : i + (s' - s) + 1 ≤ j := by omega
  let k := i + (s' - s) + 1
  have hklt : k < t.size := lt_of_le_of_lt hk_le hj
  have hDk_le : discovery t k ≤ s' :=
    (discovery_le_iff_le_lastDiscovered t hklt).mpr hk_le
  have hD1_gt : s < discovery t (i + 1) := by
    by_contra hnot
    have hle : discovery t (i + 1) ≤ s := by omega
    have := (discovery_le_iff_le_lastDiscovered t (s := s) (k := i + 1) (by omega)).mp hle
    omega
  have hstep := discovery_add_le t (a := i + 1) (b := k) (by omega)
  have hdiff : k - (i + 1) = s' - s := by dsimp [k]; omega
  rw [hdiff] at hstep
  omega

private lemma lastDiscovered_step_bound (t : PlaneTree) {s s' : ℕ} (h : s ≤ s') :
    lastDiscovered t s + (s' - s) ≥ lastDiscovered t s' := by
  have := lastDiscovered_growth t h
  omega


/-- The contour block of child `i` inside the contour of a parent node. -/
private def blockOf (i : ℕ) (s : PlaneTree) : List (List ℕ) :=
  s.vertexContour.map (List.cons i) ++ [[]]

/-- Contour blocks of a list of children, with child indices shifted by `k`. -/
private def contourBlocksFrom (k : ℕ) (ts : List PlaneTree) : List (List ℕ) :=
  (ts.mapIdx fun i s => blockOf (k + i) s).flatten

/-- Contour blocks of a list of children, with root-first indices. -/
private def contourBlocks (ts : List PlaneTree) : List (List ℕ) := contourBlocksFrom 0 ts

/-- Position of the first vertex of child `i` in `ts.map size`, in block units. -/
private def vblockStart (ts : List PlaneTree) (i : ℕ) : ℕ :=
  ((ts.take i).map PlaneTree.size).sum

/-- Twice the position of child `i`, the contour-time offset of its block. -/
private def blockStart (ts : List PlaneTree) (i : ℕ) : ℕ :=
  ((ts.take i).map fun s => 2 * s.size).sum

private lemma length_blockOf (i : ℕ) (s : PlaneTree) :
    (blockOf i s).length = 2 * s.size := by
  rw [blockOf, List.length_append, List.length_map, List.length_singleton]
  exact length_vertexContour_add_one s

private lemma contourBlocksFrom_cons (k : ℕ) (a : PlaneTree) (l : List PlaneTree) :
    contourBlocksFrom k (a :: l) = blockOf k a ++ contourBlocksFrom (k + 1) l := by
  have hblocks : (List.mapIdx (fun i => fun s => blockOf (k + i) s) (a :: l)) =
      blockOf k a :: (List.mapIdx fun i s => blockOf (k + 1 + i) s) l := by
    rw [List.mapIdx_cons]
    congr 1
    apply List.ext_getElem (by simp)
    intro j _ _
    simp only [List.getElem_mapIdx]
    have harg : k + (j + 1) = k + 1 + j := by omega
    rw [harg]
  unfold contourBlocksFrom
  rw [hblocks, List.flatten_cons]

private lemma length_contourBlocksFrom (k : ℕ) (ts : List PlaneTree) :
    (contourBlocksFrom k ts).length = 2 * (ts.map PlaneTree.size).sum := by
  induction ts generalizing k with
  | nil => simp [contourBlocksFrom]
  | cons a l ih =>
    rw [contourBlocksFrom_cons, List.length_append, length_blockOf, ih (k + 1)]
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.mul_add]

private lemma blockStart_eq_two_mul_vblockStart (ts : List PlaneTree) (i : ℕ) :
    blockStart ts i = 2 * vblockStart ts i := by
  unfold blockStart vblockStart
  rw [List.sum_map_mul_left]

private lemma blockStart_cons_zero (a : PlaneTree) (l : List PlaneTree) :
    blockStart (a :: l) 0 = 0 := by simp [blockStart]

private lemma blockStart_cons_succ (a : PlaneTree) (l : List PlaneTree) (i : ℕ) :
    blockStart (a :: l) (i + 1) = 2 * a.size + blockStart l i := by
  simp [blockStart, List.take_succ_cons, List.sum_cons]

private lemma contourBlocksFrom_getElem?_block (k : ℕ) (ts : List PlaneTree) {i : ℕ}
    (hi : i < ts.length) {r : ℕ} (hr : r < 2 * ts[i].size) :
    (contourBlocksFrom k ts)[blockStart ts i + r]? = (blockOf (k + i) ts[i])[r]? := by
  induction ts generalizing k i with
  | nil => simp at hi
  | cons a l ih =>
    rw [contourBlocksFrom_cons]
    cases i with
    | zero =>
      have hlen : (blockOf k a).length = 2 * a.size := length_blockOf k a
      rw [blockStart_cons_zero, Nat.zero_add]
      have hr0 : r < 2 * a.size := by simpa using hr
      rw [List.getElem?_append_left (by omega)]
      simp
    | succ i' =>
      rw [blockStart_cons_succ]
      have hlen : (blockOf k a).length = 2 * a.size := length_blockOf k a
      have hge : (blockOf k a).length ≤ 2 * a.size + blockStart l i' + r := by omega
      rw [List.getElem?_append_right hge]
      have hsub : 2 * a.size + blockStart l i' + r - (blockOf k a).length =
          blockStart l i' + r := by omega
      rw [hsub]
      have hi' : i' < l.length := by simpa using hi
      have hr' : r < 2 * (l[i']'(by simpa using hi')).size := by
        simpa using hr
      have h := ih (k + 1) hi' hr'
      have hli : (a :: l)[i' + 1] = l[i']'(by simpa using hi') := by simp
      have hk : k + (i' + 1) = k + 1 + i' := by omega
      simpa [hli, hk] using h

private lemma exists_block_index_from (k : ℕ) (ts : List PlaneTree) {m : ℕ}
    (hm : m < (contourBlocksFrom k ts).length) :
    ∃ i, ∃ hi : i < ts.length, ∃ r, r < 2 * (ts[i]'hi).size ∧ blockStart ts i + r = m := by
  induction ts generalizing k m with
  | nil => simp [contourBlocksFrom] at hm
  | cons a l ih =>
    rw [contourBlocksFrom_cons, List.length_append, length_blockOf] at hm
    by_cases hsmall : m < 2 * a.size
    · refine ⟨0, by simp, m, hsmall, ?_⟩
      rw [blockStart_cons_zero, Nat.zero_add]
    · have hge : 2 * a.size ≤ m := by omega
      let m' := m - 2 * a.size
      have hm' : m' < (contourBlocksFrom (k + 1) l).length := by omega
      obtain ⟨i', hi', r, hr, hsum⟩ := ih (k + 1) hm'
      have hi'' : i' + 1 < (a :: l).length := by simpa using hi'
      refine ⟨i' + 1, hi'', r, ?_, ?_⟩
      · have hidx : (a :: l)[i' + 1] = l[i']'(by simpa using hi') := by simp
        rw [hidx]
        exact hr
      · rw [blockStart_cons_succ]
        omega

/-- The vertex block of child `i`. -/
private def vblockOf (i : ℕ) (s : PlaneTree) : List (List ℕ) :=
  s.vertices.map (List.cons i)

/-- Vertex blocks of a list of children, with child indices shifted by `k`. -/
private def vertexBlocksFrom (k : ℕ) (ts : List PlaneTree) : List (List ℕ) :=
  (ts.mapIdx fun i s => vblockOf (k + i) s).flatten

/-- Vertex blocks of a list of children, with root-first indices. -/
private def vertexBlocks (ts : List PlaneTree) : List (List ℕ) := vertexBlocksFrom 0 ts

private lemma length_vblockOf (i : ℕ) (s : PlaneTree) :
    (vblockOf i s).length = s.size := by
  simp [vblockOf, length_vertices]

private lemma vertexBlocksFrom_cons (k : ℕ) (a : PlaneTree) (l : List PlaneTree) :
    vertexBlocksFrom k (a :: l) = vblockOf k a ++ vertexBlocksFrom (k + 1) l := by
  have hblocks : (List.mapIdx (fun i => fun s => vblockOf (k + i) s) (a :: l)) =
      vblockOf k a :: (List.mapIdx fun i s => vblockOf (k + 1 + i) s) l := by
    rw [List.mapIdx_cons]
    congr 1
    apply List.ext_getElem (by simp)
    intro j _ _
    simp only [List.getElem_mapIdx]
    have harg : k + (j + 1) = k + 1 + j := by omega
    rw [harg]
  unfold vertexBlocksFrom
  rw [hblocks, List.flatten_cons]

private lemma length_vertexBlocksFrom (k : ℕ) (ts : List PlaneTree) :
    (vertexBlocksFrom k ts).length = (ts.map PlaneTree.size).sum := by
  induction ts generalizing k with
  | nil => simp [vertexBlocksFrom]
  | cons a l ih =>
    rw [vertexBlocksFrom_cons, List.length_append, length_vblockOf, ih (k + 1)]
    simp

private lemma vblockStart_cons_zero (a : PlaneTree) (l : List PlaneTree) :
    vblockStart (a :: l) 0 = 0 := by simp [vblockStart]

private lemma vblockStart_cons_succ (a : PlaneTree) (l : List PlaneTree) (i : ℕ) :
    vblockStart (a :: l) (i + 1) = a.size + vblockStart l i := by
  simp [vblockStart, List.take_succ_cons, List.sum_cons]

private lemma vertexBlocksFrom_getElem?_block (k : ℕ) (ts : List PlaneTree) {i : ℕ}
    (hi : i < ts.length) {r : ℕ} (hr : r < ts[i].size) :
    (vertexBlocksFrom k ts)[vblockStart ts i + r]? = (vblockOf (k + i) ts[i])[r]? := by
  induction ts generalizing k i with
  | nil => simp at hi
  | cons a l ih =>
    rw [vertexBlocksFrom_cons]
    cases i with
    | zero =>
      have hlen : (vblockOf k a).length = a.size := length_vblockOf k a
      rw [vblockStart_cons_zero, Nat.zero_add]
      have hr0 : r < a.size := by simpa using hr
      rw [List.getElem?_append_left (by omega)]
      simp
    | succ i' =>
      rw [vblockStart_cons_succ]
      have hlen : (vblockOf k a).length = a.size := length_vblockOf k a
      have hge : (vblockOf k a).length ≤ a.size + vblockStart l i' + r := by omega
      rw [List.getElem?_append_right hge]
      have hsub : a.size + vblockStart l i' + r - (vblockOf k a).length =
          vblockStart l i' + r := by omega
      rw [hsub]
      have hi' : i' < l.length := by simpa using hi
      have hr' : r < (l[i']'(by simpa using hi')).size := by
        simpa using hr
      have h := ih (k + 1) hi' hr'
      have hli : (a :: l)[i' + 1] = l[i']'(by simpa using hi') := by simp
      have hk : k + (i' + 1) = k + 1 + i' := by omega
      simpa [hli, hk] using h

private lemma exists_vblock_index_from (k : ℕ) (ts : List PlaneTree) {m : ℕ}
    (hm : m < (vertexBlocksFrom k ts).length) :
    ∃ i, ∃ hi : i < ts.length, ∃ r, r < (ts[i]'hi).size ∧
      vblockStart ts i + r = m := by
  induction ts generalizing k m with
  | nil => simp [vertexBlocksFrom] at hm
  | cons a l ih =>
    rw [vertexBlocksFrom_cons, List.length_append, length_vblockOf] at hm
    by_cases hsmall : m < a.size
    · refine ⟨0, by simp, m, hsmall, ?_⟩
      rw [vblockStart_cons_zero, Nat.zero_add]
    · have hge : a.size ≤ m := by omega
      let m' := m - a.size
      have hm' : m' < (vertexBlocksFrom (k + 1) l).length := by omega
      obtain ⟨i', hi', r, hr, hsum⟩ := ih (k + 1) hm'
      have hi'' : i' + 1 < (a :: l).length := by simpa using hi'
      refine ⟨i' + 1, hi'', r, ?_, ?_⟩
      · have hidx : (a :: l)[i' + 1] = l[i']'(by simpa using hi') := by simp
        rw [hidx]
        exact hr
      · rw [vblockStart_cons_succ]
        omega


private lemma vertexContour_node_eq_cons (ts : List PlaneTree) :
    (node ts).vertexContour = [] :: contourBlocks ts := by
  rw [vertexContour_node]
  show [] :: (ts.mapIdx fun i t => blockOf i t).flatten =
    [] :: (ts.mapIdx fun i s => blockOf (0 + i) s).flatten
  have hmap : (ts.mapIdx fun i t => blockOf i t) =
      (ts.mapIdx fun i s => blockOf (0 + i) s) := by
    apply List.ext_getElem (by simp)
    intro j _ _
    simp only [List.getElem_mapIdx]
    have harg : 0 + j = j := by omega
    rw [harg]
  rw [hmap]

private lemma vertices_node_eq_cons (ts : List PlaneTree) :
    (node ts).vertices = [] :: vertexBlocks ts := by
  rw [vertices_node]
  show [] :: (ts.mapIdx fun i t => vblockOf i t).flatten =
    [] :: (ts.mapIdx fun i s => vblockOf (0 + i) s).flatten
  have hmap : (ts.mapIdx fun i t => vblockOf i t) =
      (ts.mapIdx fun i s => vblockOf (0 + i) s) := by
    apply List.ext_getElem (by simp)
    intro j _ _
    simp only [List.getElem_mapIdx]
    have harg : 0 + j = j := by omega
    rw [harg]
  rw [hmap]

private lemma heightSeq_eq_getD (t : PlaneTree) (k : ℕ) :
    t.heightSeq k = (t.vertices.getD k []).length := by
  unfold heightSeq
  by_cases hk : k < t.size
  · have hkl : k < t.vertices.length := by simpa [length_vertices] using hk
    rw [List.getD_eq_getElem _ _ hkl, List.getElem?_eq_getElem hkl]
    simp
  · have hkl : t.vertices.length ≤ k := by simpa [length_vertices] using Nat.le_of_not_gt hk
    rw [List.getD_eq_default _ _ hkl, List.getElem?_eq_none hkl]
    simp

private lemma vertices_getD_eq_getElem (t : PlaneTree) {k : ℕ} (hk : k < t.size) :
    t.vertices.getD k [] = t.vertices[k]'(by simpa [length_vertices] using hk) := by
  exact List.getD_eq_getElem _ _ (by simpa [length_vertices] using hk)

private lemma vertices_getD_mem (t : PlaneTree) {k : ℕ} (hk : k < t.size) :
    t.vertices.getD k [] ∈ t.vertices := by
  rw [vertices_getD_eq_getElem t hk]
  exact List.getElem_mem _

private lemma length_le_idxOf_vertices_getD (t : PlaneTree) {k : ℕ} (_hk : k < t.size) :
    (t.vertices.getD k []).length ≤ k := by
  rw [← heightSeq_eq_getD]
  exact heightSeq_le t k

private lemma idxOf_vertices_getD (t : PlaneTree) {k : ℕ} (hk : k < t.size) :
    t.vertices.idxOf (t.vertices.getD k []) = k := by
  rw [vertices_getD_eq_getElem t hk]
  exact (nodup_vertices t).idxOf_getElem k (by simpa [length_vertices] using hk)

private lemma vertices_node_getElem?_child (ts : List PlaneTree) {i : ℕ} (hi : i < ts.length)
    {r : ℕ} (hr : r < ts[i].size) :
    (node ts).vertices[1 + vblockStart ts i + r]? =
      (ts[i].vertices.map (List.cons i))[r]? := by
  have hidx : 1 + vblockStart ts i + r = (vblockStart ts i + r) + 1 := by omega
  rw [vertices_node_eq_cons, hidx, List.getElem?_cons_succ]
  change (vertexBlocks ts)[vblockStart ts i + r]? = _
  have h := vertexBlocksFrom_getElem?_block (k := 0) (ts := ts) (i := i) hi
    (by simpa using hr)
  simpa [vertexBlocks, vblockOf] using h

private lemma idxOf_vertices_node_cons (ts : List PlaneTree) {i : ℕ} (hi : i < ts.length)
    {u : List ℕ} (hu : u ∈ ts[i].vertices) :
    (node ts).vertices.idxOf (i :: u) =
      1 + vblockStart ts i + ts[i].vertices.idxOf u := by
  let r := ts[i].vertices.idxOf u
  have hr_lt : r < ts[i].vertices.length := List.idxOf_lt_length_of_mem hu
  have hr : r < ts[i].size := by simpa [r, length_vertices] using hr_lt
  have hget : ts[i].vertices[r]? = some u := by
    have := List.getElem?_idxOf hu
    simpa [r] using this
  have htarget : (node ts).vertices[1 + vblockStart ts i + r]? = some (i :: u) := by
    rw [vertices_node_getElem?_child ts hi hr, List.getElem?_map, hget]
    rfl
  have hmem : i :: u ∈ (node ts).vertices := List.mem_of_getElem? htarget
  have hlt : 1 + vblockStart ts i + r < (node ts).vertices.length :=
    (List.getElem?_eq_some_iff.mp htarget).1
  have hidx_lt : (node ts).vertices.idxOf (i :: u) < (node ts).vertices.length :=
    List.idxOf_lt_length_of_mem hmem
  have h1 : (node ts).vertices[(node ts).vertices.idxOf (i :: u)]'(hidx_lt) = i :: u :=
    List.getElem_idxOf hidx_lt
  have h2 : (node ts).vertices[1 + vblockStart ts i + r]'(hlt) = i :: u :=
    (List.getElem?_eq_some_iff.mp htarget).2
  exact (nodup_vertices (node ts)).eq_of_getElem_eq hidx_lt hlt (h1.trans h2.symm)



private lemma length_le_idxOf_of_mem (t : PlaneTree) {u : List ℕ} (hu : u ∈ t.vertices) :
    u.length ≤ t.vertices.idxOf u := by
  have hidx_lt : t.vertices.idxOf u < t.size := by
    have := List.idxOf_lt_length_of_mem hu
    simpa [length_vertices] using this
  have hltv : t.vertices.idxOf u < t.vertices.length := by
    simpa [length_vertices] using hidx_lt
  have hidx_eq : t.vertices[t.vertices.idxOf u]'(hltv) = u := List.getElem_idxOf hltv
  have h := length_le_idxOf_vertices_getD t hidx_lt
  rw [vertices_getD_eq_getElem t hidx_lt, hidx_eq] at h
  exact h

private lemma fringe_time_upper (t : PlaneTree) {u : List ℕ} {s : PlaneTree}
    (hu : u ∈ t.vertices) (hs : t.fringe? u = some s) :
    2 * t.vertices.idxOf u - u.length + 2 * (s.size - 1) ≤ 2 * (t.size - 1) := by
  have hlookup : t.vertices[t.vertices.idxOf u]? = some u := List.getElem?_idxOf hu
  have hend := fringe_end_le_size hlookup hs
  have hle := length_le_idxOf_of_mem t hu
  have hpos := size_pos s
  have hlen_lt := List.idxOf_lt_length_of_mem hu
  rw [length_vertices] at hlen_lt
  omega

private lemma blockStart_zero (ts : List PlaneTree) : blockStart ts 0 = 0 := by
  simp [blockStart]

private lemma blockStart_succ (ts : List PlaneTree) {i : ℕ} (hi : i < ts.length) :
    blockStart ts (i + 1) = blockStart ts i + 2 * ts[i].size := by
  induction ts generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      rw [blockStart_cons_succ, blockStart_cons_zero, blockStart_zero]
      simp
    | succ i' =>
      have hi' : i' < l.length := by simpa using hi
      rw [show i' + 1 + 1 = (i' + 1) + 1 by omega, blockStart_cons_succ, blockStart_cons_succ,
        ih hi']
      have hidx : (a :: l)[i' + 1] = l[i'] := by simp
      rw [hidx]
      omega

private lemma blockStart_step_le (ts : List PlaneTree) (i : ℕ) :
    blockStart ts i ≤ blockStart ts (i + 1) := by
  by_cases hi : i < ts.length
  · rw [blockStart_succ ts hi]
    omega
  · have htake : ts.take (i + 1) = ts.take i := by
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    simp [blockStart, htake]

private lemma blockStart_mono (ts : List PlaneTree) {i j : ℕ} (hij : i ≤ j) :
    blockStart ts i ≤ blockStart ts j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · rfl
    · exact le_trans (ih (by omega)) (blockStart_step_le ts j)

private lemma blockStart_lt_of_lt_of_offset (ts : List PlaneTree) {p i r : ℕ}
    (hp : p < ts.length) (hpi : p < i) (hr : r < 2 * ts[p].size) :
    blockStart ts p + r < blockStart ts i := by
  have hsucc : blockStart ts p + 2 * ts[p].size = blockStart ts (p + 1) :=
    (blockStart_succ ts hp).symm
  have hmono : blockStart ts (p + 1) ≤ blockStart ts i := blockStart_mono ts hpi
  omega

private lemma blockStart_ge_of_lt (ts : List PlaneTree) {i p : ℕ} (hi : i < ts.length)
    (hip : i < p) : blockStart ts i + 2 * ts[i].size ≤ blockStart ts p := by
  rw [← blockStart_succ ts hi]
  exact blockStart_mono ts hip


private lemma prefix_vertexContour_iff (t : PlaneTree) :
    ∀ (u : List ℕ) (s : PlaneTree), t.fringe? u = some s →
    ∀ m (_hm : m < t.vertexContour.length) (v : List ℕ),
      t.vertexContour[m]? = some v →
      (u <+: v ↔
        2 * t.vertices.idxOf u - u.length ≤ m ∧
        m ≤ 2 * t.vertices.idxOf u - u.length + 2 * (s.size - 1)) := by
  induction t using PlaneTree.induction_on with
  | node ts ih =>
    intro u s hs
    cases u with
    | nil =>
      have hs' : node ts = s := by simpa using hs
      subst s
      have hidx : (node ts).vertices.idxOf [] = 0 := by
        rw [vertices_node_eq_cons]
        simp
      intro m hm v _hv
      rw [hidx]
      simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero]
      constructor
      · intro _
        refine ⟨Nat.zero_le m, ?_⟩
        have hlen := length_vertexContour (node ts)
        omega
      · intro _
        exact List.nil_prefix
    | cons i u' =>
      rw [fringe?_node_cons] at hs
      cases hi : ts[i]? with
      | none => simp [hi] at hs
      | some sub =>
        rw [hi, Option.bind_some] at hs
        have hi_lt : i < ts.length := (List.getElem?_eq_some_iff.mp hi).1
        have hsub_eq : ts[i] = sub := (List.getElem?_eq_some_iff.mp hi).2
        subst sub
        have hfringe : ts[i].fringe? u' = some s := hs
        have hu_sub : u' ∈ ts[i].vertices :=
          (mem_vertices_iff ts[i] u').mpr ⟨s, hfringe⟩
        have hidx_cons : (node ts).vertices.idxOf (i :: u') =
            1 + vblockStart ts i + ts[i].vertices.idxOf u' :=
          idxOf_vertices_node_cons ts hi_lt hu_sub
        let Fsub := 2 * ts[i].vertices.idxOf u' - u'.length
        have hF : 2 * (node ts).vertices.idxOf (i :: u') - (i :: u').length =
            1 + blockStart ts i + Fsub := by
          rw [hidx_cons, blockStart_eq_two_mul_vblockStart]
          have hlen_le := length_le_idxOf_of_mem ts[i] hu_sub
          simp only [List.length_cons]
          dsimp [Fsub]
          omega
        have hF_upper : Fsub + 2 * (s.size - 1) ≤ 2 * (ts[i].size - 1) := by
          dsimp [Fsub]
          exact fringe_time_upper ts[i] hu_sub hfringe
        intro m hm v hv
        cases m with
        | zero =>
          have hv0 : v = [] := by
            rw [vertexContour_node_eq_cons] at hv
            simpa using hv.symm
          subst v
          rw [hF]
          constructor
          · intro hp
            exact (List.cons_ne_nil i u' (List.eq_nil_of_prefix_nil hp)).elim
          · intro hR
            exfalso
            omega
        | succ k =>
          have hlen_eq : (node ts).vertexContour.length =
              (contourBlocks ts).length + 1 := by
            rw [vertexContour_node_eq_cons]
            simp
          have hklt : k < (contourBlocks ts).length := by omega
          obtain ⟨p, hp, r, hr, hpr⟩ := exists_block_index_from 0 ts (by
            simpa [contourBlocks] using hklt)
          have hvc_block : (node ts).vertexContour[k + 1]? =
              (blockOf p ts[p])[r]? := by
            rw [vertexContour_node_eq_cons]
            rw [show k + 1 = k + 1 from rfl, List.getElem?_cons_succ]
            rw [← hpr]
            have h := contourBlocksFrom_getElem?_block (k := 0) (ts := ts) hp
              (by simpa using hr)
            simpa [contourBlocks] using h
          have hblock_opt : (blockOf p ts[p])[r]? = some v :=
            hvc_block.symm.trans hv
          have hrblock : r < (blockOf p ts[p]).length := by
            rw [length_blockOf]
            exact hr
          rcases Nat.lt_or_ge r ts[p].vertexContour.length with hrlt | hrge
          · have hopt : (blockOf p ts[p])[r]? = some (p :: ts[p].vertexContour[r]'(hrlt)) := by
              unfold blockOf
              have hlen_map : r < (ts[p].vertexContour.map (List.cons p)).length := by
                simpa [List.length_map] using hrlt
              rw [List.getElem?_append_left hlen_map, List.getElem?_map,
                List.getElem?_eq_getElem hrlt]
              rfl
            have hv_eq : v = p :: ts[p].vertexContour[r]'(hrlt) :=
              Option.some.inj (hblock_opt.symm.trans hopt)
            rw [hv_eq, hF]
            by_cases hpi : p = i
            · subst i
              simp only [List.cons_prefix_cons, true_and]
              have hIH := ih ts[p] (List.getElem_mem hp) u' s hfringe r hrlt
                (ts[p].vertexContour[r]'(hrlt)) (List.getElem?_eq_getElem hrlt)
              have hIH' : u' <+: ts[p].vertexContour[r]'(hrlt) ↔
                  Fsub ≤ r ∧ r ≤ Fsub + 2 * (s.size - 1) := by
                simpa [Fsub] using hIH
              rw [hIH']
              constructor
              · rintro ⟨h1, h2⟩
                exact ⟨by omega, by omega⟩
              · rintro ⟨h1, h2⟩
                exact ⟨by omega, by omega⟩
            · have hL : ¬ (i :: u' <+: p :: ts[p].vertexContour[r]'(hrlt)) := by
                intro hp'
                exact hpi (List.cons_prefix_cons.mp hp').1.symm
              constructor
              · intro h; exact (hL h).elim
              · intro hR
                rcases lt_or_gt_of_ne hpi with hplt | hgt
                · have hlt := blockStart_lt_of_lt_of_offset ts hp hplt hr
                  omega
                · have hge := blockStart_ge_of_lt ts hi_lt hgt
                  have hspos := size_pos ts[i]
                  omega
          · have hr_eq : r = ts[p].vertexContour.length := by
              have hlen : ts[p].vertexContour.length = 2 * ts[p].size - 1 := by
                have h := length_vertexContour ts[p]
                have hpos := size_pos ts[p]
                omega
              omega
            have hopt : (blockOf p ts[p])[r]? = some [] := by
              unfold blockOf
              have hlen_map : r = (ts[p].vertexContour.map (List.cons p)).length := by
                simp [hr_eq, List.length_map]
              rw [List.getElem?_append_right (by omega)]
              have hsub : r - (ts[p].vertexContour.map (List.cons p)).length = 0 := by
                omega
              rw [hsub]
              simp
            have hv_eq : v = [] := Option.some.inj (hblock_opt.symm.trans hopt)
            subst v
            rw [hF]
            constructor
            · intro hp'
              exact (List.cons_ne_nil i u' (List.eq_nil_of_prefix_nil hp')).elim
            · intro hR
              exfalso
              rcases lt_trichotomy p i with hplt | hpeq | hgt
              · have hlt := blockStart_lt_of_lt_of_offset ts hp hplt hr
                omega
              · subst i
                have hlen : ts[p].vertexContour.length = 2 * ts[p].size - 1 := by
                  have h := length_vertexContour ts[p]
                  have hpos := size_pos ts[p]
                  omega
                have hpos := size_pos ts[p]
                omega
              · have hge := blockStart_ge_of_lt ts hi_lt hgt
                have hspos := size_pos ts[i]
                omega


private lemma prefix_vertexContour_getElem_iff (t : PlaneTree) {u : List ℕ} {s : PlaneTree}
    (hs : t.fringe? u = some s) {m : ℕ} (hm : m < t.vertexContour.length) :
    u <+: t.vertexContour[m]'(hm) ↔
      2 * t.vertices.idxOf u - u.length ≤ m ∧
      m ≤ 2 * t.vertices.idxOf u - u.length + 2 * (s.size - 1) :=
  prefix_vertexContour_iff t u s hs m hm _ (List.getElem?_eq_getElem hm)

private lemma vertices_getD_idxOf (t : PlaneTree) {u : List ℕ} (hu : u ∈ t.vertices) :
    t.vertices.getD (t.vertices.idxOf u) [] = u := by
  have hget := List.getElem?_idxOf hu
  rw [List.getD_eq_getElem?_getD, hget]
  rfl

private lemma discovery_idxOf (t : PlaneTree) {u : List ℕ} (hu : u ∈ t.vertices) :
    2 * t.vertices.idxOf u - u.length = discovery t (t.vertices.idxOf u) := by
  have hlt : t.vertices.idxOf u < t.size := by
    have := List.idxOf_lt_length_of_mem hu
    simpa [length_vertices] using this
  have hlen : (t.vertices.getD (t.vertices.idxOf u) []).length = u.length := by
    rw [vertices_getD_idxOf t hu]
  unfold discovery
  rw [heightSeq_eq_getD, hlen]

private lemma vertexContour_getElem?_discovery (t : PlaneTree) {k : ℕ} (hk : k < t.size) :
    t.vertexContour[discovery t k]? = some (t.vertices.getD k []) := by
  have hk' : k < t.vertices.length := by simpa [length_vertices] using hk
  let u := t.vertices[k]'(hk')
  have hget : t.vertices[k]? = some u := List.getElem?_eq_getElem hk'
  have hfirst := vertexContour_getElem?_firstVisit hget
  have hheight : t.heightSeq k = u.length := by
    rw [heightSeq_of_lt t hk]
    rfl
  have hgetD : t.vertices.getD k [] = u := vertices_getD_eq_getElem t hk
  rw [discovery, hheight, hgetD]
  exact hfirst



private lemma card_prefix_indices (t : PlaneTree) {m : ℕ}
    (hmlen : m < t.vertexContour.length) :
    ((Finset.range t.size).filter
      (fun k => t.vertices.getD k [] <+: t.vertexContour[m]'(hmlen))).card =
      t.contourAt m + 1 := by
  let w := t.vertexContour[m]'(hmlen)
  have hw_vertex : t.IsVertex w :=
    (mem_vertexContour_iff t w).mp (List.getElem_mem hmlen)
  have htake_vertex : ∀ l ≤ w.length, t.IsVertex (w.take l) := by
    intro l hl
    have h := List.take_append_drop l w
    apply IsVertex.prefix (v := w.drop l)
    rw [h]
    exact hw_vertex
  have hmem_take : ∀ l ≤ w.length, w.take l ∈ t.vertices := fun l hl =>
    (mem_vertices_iff t _).mpr (htake_vertex l hl)
  let S := (Finset.range t.size).filter (fun k => t.vertices.getD k [] <+: w)
  have hcard : (Finset.range (w.length + 1)).card = S.card := by
    apply Finset.card_bij (fun l _ => t.vertices.idxOf (w.take l))
    · intro l hl
      rw [Finset.mem_range] at hl
      have hl' : l ≤ w.length := by omega
      have hmem := hmem_take l hl'
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · have := List.idxOf_lt_length_of_mem hmem
        simpa [length_vertices] using this
      · rw [vertices_getD_idxOf t hmem]
        exact List.take_prefix l w
    · intro l1 hl1 l2 hl2 heq
      rw [Finset.mem_range] at hl1 hl2
      have h1 := hmem_take l1 (by omega)
      have h2 := hmem_take l2 (by omega)
      have htake_eq : w.take l1 = w.take l2 := by
        rw [← vertices_getD_idxOf t h1, ← vertices_getD_idxOf t h2, heq]
      have hlen1 : (w.take l1).length = l1 := List.length_take_of_le (by omega)
      have hlen2 : (w.take l2).length = l2 := List.length_take_of_le (by omega)
      rw [← hlen1, htake_eq, hlen2]
    · intro k hk
      replace hk : k ∈ S := hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨hklt, hkpref⟩ := hk
      let l := (t.vertices.getD k []).length
      have htake : w.take l = t.vertices.getD k [] :=
        (List.prefix_iff_eq_take.mp hkpref).symm
      refine ⟨l, ?_, ?_⟩
      · rw [Finset.mem_range]
        have := hkpref.length_le
        dsimp [l]
        omega
      · rw [htake]
        exact idxOf_vertices_getD t hklt
  rw [Finset.card_range] at hcard
  have hdepth : t.contourAt m = w.length := vertexContour_depth_eq_contourAt t hmlen
  change S.card = t.contourAt m + 1
  omega



private lemma contour_vertex_prefix_lastDiscovered (t : PlaneTree) {s' : ℕ}
    (hs' : s' ≤ 2 * (t.size - 1)) :
    t.vertexContour[s']'(by rw [length_vertexContour]; omega) <+:
      t.vertices.getD (lastDiscovered t s') [] := by
  let hmlen : s' < t.vertexContour.length := by
    rw [length_vertexContour]
    omega
  let j := lastDiscovered t s'
  let v := t.vertexContour[s']'(hmlen)
  let u := t.vertices.getD j []
  change v <+: u
  have hj : j < t.size := lastDiscovered_lt t s'
  have hu_mem : u ∈ t.vertices := vertices_getD_mem t hj
  have hu_vertex : t.IsVertex u := (mem_vertices_iff t u).mp hu_mem
  obtain ⟨s_u, h_u_fringe⟩ := hu_vertex
  have hv_mem : v ∈ t.vertices := by
    exact (mem_vertices_iff t v).mpr ((mem_vertexContour_iff t v).mp (List.getElem_mem hmlen))
  have hv_vertex : t.IsVertex v := (mem_vertices_iff t v).mp hv_mem
  obtain ⟨s_v, h_v_fringe⟩ := hv_vertex
  have hD_j_le : discovery t j ≤ s' := by
    have h := (discovery_le_iff_le_lastDiscovered t (s := s') (k := j) hj).mpr (le_refl j)
    simpa [j] using h
  have hD_j_len : discovery t j < t.vertexContour.length := by
    rw [length_vertexContour]
    omega
  have hD_j_vertex : t.vertexContour[discovery t j]'(hD_j_len) = u := by
    have h1 : t.vertexContour[discovery t j]? =
        some (t.vertexContour[discovery t j]'(hD_j_len)) :=
      List.getElem?_eq_getElem hD_j_len
    have h2 : t.vertexContour[discovery t j]? = some u := by
      have h := vertexContour_getElem?_discovery t hj
      simpa [u] using h
    exact Option.some.inj (h1.symm.trans h2)
  by_contra hnot
  have hnot_uv : ¬ u <+: v := by
    intro huv
    have hne : v ≠ u := by
      intro hvu
      exact hnot (hvu ▸ List.prefix_refl u)
    let k := t.vertices.idxOf v
    have hk_lt : k < t.size := by
      have := List.idxOf_lt_length_of_mem hv_mem
      simpa [k, length_vertices] using this
    have hj_lt_k : j < k := by
      have hidx_u : t.vertices.idxOf u = j := by
        dsimp [u, j]
        exact idxOf_vertices_getD t hj
      have hlookup_j : t.vertices[j]? = some u := by
        rw [← hidx_u]
        exact List.getElem?_idxOf hu_mem
      have hlookup_k : t.vertices[k]? = some v := by
        dsimp [k]
        exact List.getElem?_idxOf hv_mem
      have hf := (isPrefix_iff_dfs_in_fringe hlookup_j hlookup_k h_u_fringe).mp huv
      have hkj : k ≠ j := by
        intro hkj
        apply hne
        rw [hkj] at hlookup_k
        exact Option.some.inj (hlookup_k.symm.trans hlookup_j)
      omega
    have hFv_le : 2 * t.vertices.idxOf v - v.length ≤ s' := by
      have h := (prefix_vertexContour_getElem_iff t h_v_fringe hmlen).mp
        (List.prefix_refl v)
      exact h.1
    have hDk_le : discovery t k ≤ s' := by
      have hdisc := discovery_idxOf t hv_mem
      dsimp [k]
      omega
    have hk_le : k ≤ lastDiscovered t s' :=
      (discovery_le_iff_le_lastDiscovered t hk_lt).mp hDk_le
    omega
  let l := lca v u
  have hlv : l <+: v := lca_prefix_left v u
  have hlu : l <+: u := lca_prefix_right v u
  have hlv_ne : l ≠ v := by
    intro heq
    exact hnot (by rwa [heq] at hlu)
  have hul_ne : u ≠ l := by
    intro heq
    exact hnot_uv (by rwa [← heq] at hlv)
  have ha_v : l.length < v.length := by
    have hle := hlv.length_le
    by_contra hge
    exact hlv_ne (hlv.eq_of_length (by omega))
  have ha_u : l.length < u.length := by
    have hle := hlu.length_le
    by_contra hge
    have heq : l.length = u.length := by omega
    exact hul_ne (hlu.eq_of_length heq).symm
  let c := v.take (l.length + 1)
  let c0 := u.take (l.length + 1)
  have hc_len : c.length = l.length + 1 := by
    dsimp [c]
    exact List.length_take_of_le (by omega)
  have hc0_len : c0.length = l.length + 1 := by
    dsimp [c0]
    exact List.length_take_of_le (by omega)
  have hc_v : c <+: v := List.take_prefix _ _
  have hc0_u : c0 <+: u := List.take_prefix _ _
  have hc_vertex : t.IsVertex c := by
    have h := List.take_append_drop (l.length + 1) v
    apply IsVertex.prefix (v := v.drop (l.length + 1))
    rw [h]
    exact (mem_vertices_iff t v).mp hv_mem
  have hc0_vertex : t.IsVertex c0 := by
    have h := List.take_append_drop (l.length + 1) u
    apply IsVertex.prefix (v := u.drop (l.length + 1))
    rw [h]
    exact (mem_vertices_iff t u).mp hu_mem
  have hc_mem : c ∈ t.vertices := (mem_vertices_iff t c).mpr hc_vertex
  have hc0_mem : c0 ∈ t.vertices := (mem_vertices_iff t c0).mpr hc0_vertex
  obtain ⟨s_c, h_c_fringe⟩ := hc_vertex
  obtain ⟨s_c0, h_c0_fringe⟩ := hc0_vertex
  let Fc := 2 * t.vertices.idxOf c - c.length
  let Lc := Fc + 2 * (s_c.size - 1)
  let F0 := 2 * t.vertices.idxOf c0 - c0.length
  let L0 := F0 + 2 * (s_c0.size - 1)
  have hc_s' : Fc ≤ s' ∧ s' ≤ Lc := by
    have h := (prefix_vertexContour_getElem_iff t h_c_fringe hmlen).mp hc_v
    simpa [Fc, Lc] using h
  have hc0_Dj : F0 ≤ discovery t j ∧ discovery t j ≤ L0 := by
    have hpref : c0 <+: t.vertexContour[discovery t j]'(hD_j_len) := by
      rw [hD_j_vertex]
      exact hc0_u
    have h := (prefix_vertexContour_getElem_iff t h_c0_fringe hD_j_len).mp hpref
    simpa [F0, L0] using h
  have hFc_upper : Lc ≤ 2 * (t.size - 1) := by
    dsimp [Lc, Fc]
    exact fringe_time_upper t hc_mem h_c_fringe
  have hF0_upper : L0 ≤ 2 * (t.size - 1) := by
    dsimp [L0, F0]
    exact fringe_time_upper t hc0_mem h_c0_fringe
  have hneq_c : c ≠ c0 := by
    intro heq
    have hc_l : c <+: l := (prefix_lca_iff c v u).mpr ⟨hc_v, by rwa [← heq] at hc0_u⟩
    have := hc_l.length_le
    rw [hc_len] at this
    omega
  have incomp1 : ¬ c <+: c0 := by
    intro hpref
    exact hneq_c (hpref.eq_of_length (by rw [hc_len, hc0_len]))
  have incomp2 : ¬ c0 <+: c := by
    intro hpref
    exact hneq_c (hpref.eq_of_length (by rw [hc_len, hc0_len])).symm
  have hL0_lt_Fc : L0 < Fc := by
    by_contra hnotlt
    have hFc_le_L0 : Fc ≤ L0 := by omega
    let m := max Fc F0
    have hm_le_Lc : m ≤ Lc := by
      dsimp [m]
      apply max_le
      · omega
      · have h1 := hc0_Dj.1
        have h2 := hc_s'.2
        omega
    have hm_le_L0 : m ≤ L0 := by
      dsimp [m]
      exact max_le hFc_le_L0 (le_trans hc0_Dj.1 hc0_Dj.2)
    have hm_len : m < t.vertexContour.length := by
      rw [length_vertexContour]
      omega
    have hm_ge_Fc : Fc ≤ m := le_max_left _ _
    have hm_ge_F0 : F0 ≤ m := le_max_right _ _
    have hpref_c : c <+: t.vertexContour[m]'(hm_len) :=
      (prefix_vertexContour_getElem_iff t h_c_fringe hm_len).mpr ⟨hm_ge_Fc, hm_le_Lc⟩
    have hpref_c0 : c0 <+: t.vertexContour[m]'(hm_len) :=
      (prefix_vertexContour_getElem_iff t h_c0_fringe hm_len).mpr ⟨hm_ge_F0, hm_le_L0⟩
    rcases List.prefix_or_prefix_of_prefix hpref_c hpref_c0 with h | h
    · exact incomp1 h
    · exact incomp2 h
  have hDj_lt_Fc : discovery t j < Fc := by
    have := hc0_Dj.2
    omega
  let kc := t.vertices.idxOf c
  have hFc_eq : Fc = discovery t kc := by
    dsimp [Fc, kc]
    exact discovery_idxOf t hc_mem
  have hkc_lt : kc < t.size := by
    have := List.idxOf_lt_length_of_mem hc_mem
    simpa [kc, length_vertices] using this
  have hjk : j < kc := by
    by_contra hle
    have hle' : kc ≤ j := by omega
    have hstep := discovery_add_le t hle'
    omega
  have hkc_le_s' : discovery t kc ≤ s' := by
    rw [← hFc_eq]
    exact hc_s'.1
  have hj1_le_kc : j + 1 ≤ kc := by omega
  have hD_next_le : discovery t (j + 1) ≤ s' := by
    have hstep := discovery_add_le t hj1_le_kc
    omega
  have hj1_lt : j + 1 < t.size := by omega
  have hle_last :=
    (discovery_le_iff_le_lastDiscovered t (s := s') (k := j + 1) hj1_lt).mp hD_next_le
  omega


/-- One-sided increments of the contour are at most numbers of records. -/
theorem exists_contourAt_le_add_recordCount (t : PlaneTree) {s s' : ℕ} (h : s ≤ s')
    (h' : s' ≤ 2 * (t.size - 1)) :
    ∃ i j : ℕ, i ≤ j ∧ j < t.size ∧ j - i ≤ s' - s ∧
      t.contourAt s' ≤ t.contourAt s + recordCount (cyclicWalk t.degrees) i j := by
  let i := lastDiscovered t s
  let j := lastDiscovered t s'
  have hi_lt : i < t.size := lastDiscovered_lt t s
  have hj_lt : j < t.size := lastDiscovered_lt t s'
  have hij : i ≤ j := lastDiscovered_mono t h
  have hji : j - i ≤ s' - s := lastDiscovered_growth t h
  have hmlen_s : s < t.vertexContour.length := by
    rw [length_vertexContour]
    omega
  have hmlen_s' : s' < t.vertexContour.length := by
    rw [length_vertexContour]
    omega
  let vs := t.vertexContour[s]'(hmlen_s)
  let vs' := t.vertexContour[s']'(hmlen_s')
  let A' := (Finset.range t.size).filter (fun k => t.vertices.getD k [] <+: vs')
  let B := (Finset.range t.size).filter (fun k => t.vertices.getD k [] <+: vs)
  let R := (Finset.Ioc i j).filter
    (fun k => ∀ l ∈ Finset.Icc k j,
      cyclicWalk t.degrees k ≤ cyclicWalk t.degrees l)
  have hA'_card : A'.card = t.contourAt s' + 1 := by
    simpa [A', vs'] using card_prefix_indices t hmlen_s'
  have hB_card : B.card = t.contourAt s + 1 := by
    simpa [B, vs] using card_prefix_indices t hmlen_s
  have hR_card : R.card = recordCount (cyclicWalk t.degrees) i j := by
    rfl
  let Aold := A'.filter (fun k => discovery t k ≤ s)
  let Anew := A'.filter (fun k => ¬ discovery t k ≤ s)
  have hpart : Aold.card + Anew.card = A'.card :=
    Finset.card_filter_add_card_filter_not (s := A')
      (p := fun k => discovery t k ≤ s)
  have hAold_sub : Aold ⊆ B := by
    intro k hk
    rw [Finset.mem_filter] at hk
    obtain ⟨hkA, hDk⟩ := hk
    obtain ⟨hkrange, hwpref⟩ := Finset.mem_filter.mp hkA
    have hk_lt : k < t.size := Finset.mem_range.mp hkrange
    have hw_mem : t.vertices.getD k [] ∈ t.vertices := vertices_getD_mem t hk_lt
    have hw_vertex : t.IsVertex (t.vertices.getD k []) :=
      (mem_vertices_iff t _).mp hw_mem
    obtain ⟨s_w, h_w_fringe⟩ := hw_vertex
    have h_idx := idxOf_vertices_getD t hk_lt
    have hFw_eq : 2 * t.vertices.idxOf (t.vertices.getD k []) -
        (t.vertices.getD k []).length = discovery t k := by
      have h := discovery_idxOf t hw_mem
      rw [h_idx] at h ⊢
      exact h
    have hpref' := (prefix_vertexContour_getElem_iff t h_w_fringe hmlen_s').mp hwpref
    have hFw_le_s : 2 * t.vertices.idxOf (t.vertices.getD k []) -
        (t.vertices.getD k []).length ≤ s := by
      rw [hFw_eq]
      exact hDk
    have hLw_ge_s : s ≤ 2 * t.vertices.idxOf (t.vertices.getD k []) -
        (t.vertices.getD k []).length + 2 * (s_w.size - 1) := by
      omega
    have hpref_s : t.vertices.getD k [] <+: vs :=
      (prefix_vertexContour_getElem_iff t h_w_fringe hmlen_s).mpr
        ⟨hFw_le_s, hLw_ge_s⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hpref_s⟩
  have hAnew_sub : Anew ⊆ R := by
    intro k hk
    rw [Finset.mem_filter] at hk
    obtain ⟨hkA, hnotD⟩ := hk
    obtain ⟨hkrange, hwpref⟩ := Finset.mem_filter.mp hkA
    have hk_lt : k < t.size := Finset.mem_range.mp hkrange
    have hs_lt_D : s < discovery t k := by omega
    have hw_mem : t.vertices.getD k [] ∈ t.vertices := vertices_getD_mem t hk_lt
    have hw_vertex : t.IsVertex (t.vertices.getD k []) :=
      (mem_vertices_iff t _).mp hw_mem
    obtain ⟨s_w, h_w_fringe⟩ := hw_vertex
    have h_idx := idxOf_vertices_getD t hk_lt
    have hFw_eq : 2 * t.vertices.idxOf (t.vertices.getD k []) -
        (t.vertices.getD k []).length = discovery t k := by
      have h := discovery_idxOf t hw_mem
      rw [h_idx] at h ⊢
      exact h
    have hpref' := (prefix_vertexContour_getElem_iff t h_w_fringe hmlen_s').mp hwpref
    have hDk_le : discovery t k ≤ s' := by
      rw [← hFw_eq]
      exact hpref'.1
    have hkj : k ≤ j := (discovery_le_iff_le_lastDiscovered t hk_lt).mp hDk_le
    have hik : i < k := by
      by_contra hle
      have hle' : k ≤ i := by omega
      have hle'' : k ≤ lastDiscovered t s := by simpa [i] using hle'
      have hDk_le_s := (discovery_le_iff_le_lastDiscovered t (s := s) (k := k) hk_lt).mpr
        hle''
      omega
    have hvs'_prefix : vs' <+: t.vertices.getD j [] := by
      simpa [vs', j, hmlen_s'] using contour_vertex_prefix_lastDiscovered t h'
    have hw_u : t.vertices.getD k [] <+: t.vertices.getD j [] :=
      hwpref.trans hvs'_prefix
    have hlookup_w : t.vertices[k]? = some (t.vertices.getD k []) := by
      have h := List.getElem?_idxOf hw_mem
      rwa [h_idx] at h
    have h_idxj : t.vertices.idxOf (t.vertices.getD j []) = j :=
      idxOf_vertices_getD t hj_lt
    have hlookup_j : t.vertices[j]? = some (t.vertices.getD j []) := by
      have h := List.getElem?_idxOf (vertices_getD_mem t hj_lt)
      rwa [h_idxj] at h
    have hrecord_iff := isPrefix_iff_lukasiewicz_recordMin
      (hj := hlookup_w) (hi := hlookup_j) hkj
    have hrecord : ∀ l, k ≤ l → l ≤ j → t.lukasiewicz k ≤ t.lukasiewicz l :=
      hrecord_iff.mp hw_u
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_Ioc.mpr ⟨hik, hkj⟩, ?_⟩
    intro l hl
    have hl' := Finset.mem_Icc.mp hl
    have hk_le_size : k ≤ t.size := by omega
    have hl_le_size : l ≤ t.size := by omega
    rw [cyclicWalk_degrees_eq_lukasiewicz t hk_le_size,
      cyclicWalk_degrees_eq_lukasiewicz t hl_le_size]
    exact hrecord l hl'.1 hl'.2
  have hAold_le : Aold.card ≤ B.card := Finset.card_le_card hAold_sub
  have hAnew_le : Anew.card ≤ R.card := Finset.card_le_card hAnew_sub
  refine ⟨i, j, hij, hj_lt, hji, ?_⟩
  omega


end BrownianMap
