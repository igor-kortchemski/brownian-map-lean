/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.DecorationLaw
import BrownianMap.Triangulations.UniformFacts
import Mathlib.Data.List.GetD

/-!
# Increments of the labels in one family

Absolute values, mean, second moment and cross moments of the increments of the labels of a
uniform decoration.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

private def bit (a : Bool) : ℤ := if a then 1 else 0

private lemma mem_steps {t : GroupTree} {x : ℤ} (hx : x ∈ t.steps) : x = -1 ∨ x = 0 := by
  induction t with
  | leaf d => cases d <;> simp_all [GroupTree.steps]
  | node l r ihl ihr =>
      simp only [GroupTree.steps, List.mem_append] at hx
      rcases hx with hx | hx
      · exact ihl hx
      · exact ihr hx

private def GroupTree.flip : GroupTree → GroupTree
  | .leaf d => .leaf (!d)
  | .node l r => .node l.flip r.flip

private lemma GroupTree.flip_flip (t : GroupTree) : t.flip.flip = t := by
  induction t with
  | leaf d => cases d <;> rfl
  | node l r ihl ihr => simp [GroupTree.flip, ihl, ihr]

private lemma steps_flip (t : GroupTree) :
    t.flip.steps = t.steps.map (fun x => -1 - x) := by
  induction t with
  | leaf d => cases d <;> rfl
  | node l r ihl ihr =>
      simp [GroupTree.flip, GroupTree.steps, ihl, ihr, List.map_append]

private def flipWholeGroup (g : Bool × GroupTree) : Bool × GroupTree := (!g.1, g.2.flip)

private lemma flipWholeGroup_flipWholeGroup (g : Bool × GroupTree) :
    flipWholeGroup (flipWholeGroup g) = g := by
  rcases g with ⟨a, t⟩
  cases a <;> simp [flipWholeGroup, GroupTree.flip_flip]

private lemma groupIncrements_flipWholeGroup (a : Bool) (t : GroupTree) :
    groupIncrements (flipWholeGroup (a, t)) =
      (groupIncrements (a, t)).map (fun x => -x) := by
  unfold groupIncrements flipWholeGroup
  rw [steps_flip, List.map_map, List.map_map]
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp_apply]
  have hx' := mem_steps hx
  rcases hx' with rfl | rfl <;> cases a <;> simp

private lemma groupIncrements_flipWholeGroup' (g : Bool × GroupTree) :
    groupIncrements (flipWholeGroup g) = (groupIncrements g).map (fun x => -x) := by
  rcases g with ⟨a, t⟩
  exact groupIncrements_flipWholeGroup a t

private lemma length_groupIncrements (g : Bool × GroupTree) :
    (groupIncrements g).length = g.2.steps.length := by
  rcases g with ⟨a, t⟩
  simp [groupIncrements]

private lemma length_groupIncrements_flipWholeGroup (g : Bool × GroupTree) :
    (groupIncrements (flipWholeGroup g)).length = (groupIncrements g).length := by
  simp [groupIncrements_flipWholeGroup']

private lemma increments_cons (g : Bool × GroupTree) (rest : List (Bool × GroupTree)) :
    increments (g :: rest) = groupIncrements g ++ increments rest := by
  simp [increments]

private lemma abs_increment_le_aux (gs : List (Bool × GroupTree)) (i : ℕ) :
    |(increments gs).getD i 0| ≤ 1 := by
  have hmem : ∀ x ∈ increments gs, |x| ≤ 1 := by
    intro x hx
    rw [increments] at hx
    rcases List.mem_flatten.mp hx with ⟨l, hl, hxl⟩
    rcases List.mem_map.mp hl with ⟨g, _, rfl⟩
    rcases g with ⟨a, t⟩
    have hxsteps : x ∈ t.steps.map (fun b => bit a + b) := by
      simpa [groupIncrements, bit] using hxl
    rcases List.mem_map.mp hxsteps with ⟨s, hs, rfl⟩
    have hs' := mem_steps hs
    rcases hs' with rfl | rfl <;> cases a <;> simp [bit]
  by_cases hi : i < (increments gs).length
  · rw [List.getD_eq_getElem (increments gs) 0 hi]
    exact hmem _ (List.getElem_mem hi)
  · rw [List.getD_eq_default (increments gs) 0 (by omega)]
    simp

/-- The absolute value of the increment of the label of child `i` is at most `1`. -/
theorem Decoration.abs_increment_le {k : ℕ} (δ : Decoration k) (i : ℕ) : |δ.increment i| ≤ 1 := by
  exact abs_increment_le_aux δ.1 i

private def GroupTree.flipLeafAt (j : ℕ) : GroupTree → GroupTree
  | .leaf d => if j = 0 then .leaf (!d) else .leaf d
  | .node l r =>
      if j < l.steps.length then .node (l.flipLeafAt j) r
      else .node l (r.flipLeafAt (j - l.steps.length))

private lemma length_steps_flipLeafAt (t : GroupTree) (j : ℕ) :
    (t.flipLeafAt j).steps.length = t.steps.length := by
  induction t generalizing j with
  | leaf d =>
      cases j with
      | zero => cases d <;> simp [GroupTree.flipLeafAt, GroupTree.steps]
      | succ k => simp [GroupTree.flipLeafAt]
  | node l r ihl ihr =>
      by_cases h : j < l.steps.length
      · have h1 : (GroupTree.node l r).flipLeafAt j =
            GroupTree.node (l.flipLeafAt j) r := by simp [GroupTree.flipLeafAt, h]
        rw [h1]
        simp [GroupTree.steps, ihl]
      · have h1 : (GroupTree.node l r).flipLeafAt j =
            GroupTree.node l (r.flipLeafAt (j - l.steps.length)) := by
          simp [GroupTree.flipLeafAt, h]
        rw [h1]
        simp [GroupTree.steps, ihr]

private lemma flipLeafAt_flipLeafAt (t : GroupTree) (j : ℕ) :
    (t.flipLeafAt j).flipLeafAt j = t := by
  induction t generalizing j with
  | leaf d =>
      cases j with
      | zero => cases d <;> simp [GroupTree.flipLeafAt]
      | succ k => simp [GroupTree.flipLeafAt]
  | node l r ihl ihr =>
      have hleft : (l.flipLeafAt j).steps.length = l.steps.length :=
        length_steps_flipLeafAt l j
      by_cases h : j < l.steps.length
      · have h1 : (GroupTree.node l r).flipLeafAt j =
            GroupTree.node (l.flipLeafAt j) r := by simp [GroupTree.flipLeafAt, h]
        have h2 : (GroupTree.node (l.flipLeafAt j) r).flipLeafAt j =
            GroupTree.node ((l.flipLeafAt j).flipLeafAt j) r := by
          have h' : j < (l.flipLeafAt j).steps.length := by rw [hleft]; exact h
          simp [GroupTree.flipLeafAt, h']
        rw [h1, h2, ihl j]
      · have h1 : (GroupTree.node l r).flipLeafAt j =
            GroupTree.node l (r.flipLeafAt (j - l.steps.length)) := by
          simp [GroupTree.flipLeafAt, h]
        have h2 : (GroupTree.node l (r.flipLeafAt (j - l.steps.length))).flipLeafAt j =
            GroupTree.node l ((r.flipLeafAt (j - l.steps.length)).flipLeafAt
              (j - l.steps.length)) := by
          simp [GroupTree.flipLeafAt, h]
        rw [h1, h2, ihr (j - l.steps.length)]

private lemma steps_flipLeafAt_self {t : GroupTree} {j : ℕ} (hj : j < t.steps.length) :
    (t.flipLeafAt j).steps = t.steps.set j (-1 - t.steps[j]) := by
  induction t generalizing j with
  | leaf d =>
      have hj0 : j = 0 := by simp [GroupTree.steps] at hj; omega
      subst hj0
      cases d <;> rfl
  | node l r ihl ihr =>
      by_cases h : j < l.steps.length
      · have hflip : (GroupTree.node l r).flipLeafAt j =
            GroupTree.node (l.flipLeafAt j) r := by simp [GroupTree.flipLeafAt, h]
        have hget : (l.steps ++ r.steps)[j] = l.steps[j] := List.getElem_append_left h
        rw [hflip]
        change (l.flipLeafAt j).steps ++ r.steps =
          (l.steps ++ r.steps).set j (-1 - (l.steps ++ r.steps)[j])
        rw [hget, ihl h, List.set_append_left j _ h]
      · have hnot : l.steps.length ≤ j := Nat.le_of_not_lt h
        have hjlt : j - l.steps.length < r.steps.length := by
          have hj' : j < (l.steps ++ r.steps).length := by
            simpa [GroupTree.steps] using hj
          rw [List.length_append] at hj'
          omega
        have hflip : (GroupTree.node l r).flipLeafAt j =
            GroupTree.node l (r.flipLeafAt (j - l.steps.length)) := by
          simp [GroupTree.flipLeafAt, h]
        have hget : (l.steps ++ r.steps)[j] = r.steps[j - l.steps.length] :=
          List.getElem_append_right hnot
        rw [hflip]
        change l.steps ++ (r.flipLeafAt (j - l.steps.length)).steps =
          (l.steps ++ r.steps).set j (-1 - (l.steps ++ r.steps)[j])
        rw [hget, ihr hjlt, List.set_append_right j _ hnot]

private def flipLeafGroupAt (j : ℕ) (g : Bool × GroupTree) : Bool × GroupTree :=
  (g.1, g.2.flipLeafAt j)

private lemma length_groupIncrements_flipLeafGroupAt (j : ℕ) (g : Bool × GroupTree) :
    (groupIncrements (flipLeafGroupAt j g)).length = (groupIncrements g).length := by
  simp [flipLeafGroupAt, length_groupIncrements, length_steps_flipLeafAt]

private lemma groupIncrements_flipLeafAt_self (a : Bool) (t : GroupTree) {j : ℕ}
    (hj : j < (groupIncrements (a, t)).length) :
    (groupIncrements (flipLeafGroupAt j (a, t))).getD j 0 =
      (2 * bit a - 1) - (groupIncrements (a, t)).getD j 0 := by
  have hj' : j < t.steps.length := by simpa [groupIncrements] using hj
  have hlen : (groupIncrements (flipLeafGroupAt j (a, t))).length =
      (groupIncrements (a, t)).length :=
    length_groupIncrements_flipLeafGroupAt j (a, t)
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hj), List.getD_eq_getElem _ _ hj]
  simp only [flipLeafGroupAt, groupIncrements, List.getElem_map, steps_flipLeafAt_self hj',
    List.getElem_set_self]
  cases a
  · simp [bit]
  · simp [bit]
    omega

private lemma groupIncrements_flipLeafAt_ne (a : Bool) (t : GroupTree) {i j : ℕ}
    (hij : j ≠ i) (hi : i < (groupIncrements (a, t)).length) :
    (groupIncrements (flipLeafGroupAt i (a, t))).getD j 0 =
      (groupIncrements (a, t)).getD j 0 := by
  have hi' : i < t.steps.length := by simpa [groupIncrements] using hi
  have hlen : (groupIncrements (flipLeafGroupAt i (a, t))).length =
      (groupIncrements (a, t)).length :=
    length_groupIncrements_flipLeafGroupAt i (a, t)
  by_cases hj : j < (groupIncrements (a, t)).length
  · have hj' : j < t.steps.length := by simpa [groupIncrements] using hj
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hj), List.getD_eq_getElem _ _ hj]
    cases a <;> simp [flipLeafGroupAt, groupIncrements, steps_flipLeafAt_self hi',
      List.getElem_set_of_ne (Ne.symm hij)]
  · rw [List.getD_eq_default _ _ (by rw [hlen]; omega), List.getD_eq_default _ _ (by omega)]

private lemma groupIncrements_flipLeafAt_sq (a : Bool) (t : GroupTree) {j : ℕ}
    (hj : j < (groupIncrements (a, t)).length) :
    (groupIncrements (flipLeafGroupAt j (a, t))).getD j 0 ^ 2 +
      (groupIncrements (a, t)).getD j 0 ^ 2 = 1 := by
  have hj' : j < t.steps.length := by simpa [groupIncrements] using hj
  rw [groupIncrements_flipLeafAt_self a t hj]
  rw [List.getD_eq_getElem _ _ hj]
  simp only [groupIncrements, List.getElem_map]
  have hmem := mem_steps (List.getElem_mem hj')
  rcases hmem with hs | hs <;> cases a <;> simp [bit, hs]

private def flipAllList (gs : List (Bool × GroupTree)) : List (Bool × GroupTree) :=
  gs.map flipWholeGroup

private lemma flipAllList_flipAllList (gs : List (Bool × GroupTree)) :
    flipAllList (flipAllList gs) = gs := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
      change flipWholeGroup (flipWholeGroup g) :: flipAllList (flipAllList rest) = g :: rest
      rw [flipWholeGroup_flipWholeGroup, ih]

private lemma length_increments_flipAllList (gs : List (Bool × GroupTree)) :
    (increments (flipAllList gs)).length = (increments gs).length := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
      change (increments (flipWholeGroup g :: flipAllList rest)).length =
        (increments (g :: rest)).length
      rw [increments_cons, increments_cons, List.length_append, List.length_append, ih]
      rw [length_groupIncrements_flipWholeGroup]

private lemma increment_flipAllList (gs : List (Bool × GroupTree)) (i : ℕ) :
    (increments (flipAllList gs)).getD i 0 = -((increments gs).getD i 0) := by
  induction gs generalizing i with
  | nil => simp [flipAllList, increments]
  | cons g rest ih =>
      have hcons : flipAllList (g :: rest) = flipWholeGroup g :: flipAllList rest := rfl
      rw [hcons, increments_cons, increments_cons]
      change (groupIncrements (flipWholeGroup g) ++ increments (flipAllList rest)).getD i 0 =
        -((groupIncrements g ++ increments rest).getD i 0)
      rw [groupIncrements_flipWholeGroup']
      by_cases hi : i < (groupIncrements g).length
      · rw [List.getD_append _ _ _ _ (by simpa using hi)]
        rw [List.getD_append _ _ _ _ hi]
        have hmapd : (List.map (fun x : ℤ => -x) (groupIncrements g)).getD i 0 =
            -((groupIncrements g).getD i 0) := by
          simpa using List.getD_map (groupIncrements g) 0 (fun x : ℤ => -x) (n := i)
        exact hmapd
      · have hlen : (groupIncrements g).length ≤ i := by omega
        rw [List.getD_append_right _ _ _ _ (by simpa using hlen)]
        rw [List.getD_append_right _ _ _ _ hlen]
        simpa [Nat.add_sub_cancel_left] using ih (i - (groupIncrements g).length)

/-- The mean of the increment of child `i` is zero. -/
theorem integral_increment {k i : ℕ} :
    ∫ δ, (δ.increment i : ℝ) ∂(uniformLaw (Decoration k) : Measure (Decoration k)) = 0 := by
  let _ : Fintype (Decoration k) := Fintype.ofFinite (Decoration k)
  rw [integral_uniformLaw_eq_inv_mul_sum]
  have hflip : ∀ δ : Decoration k, flipAllList δ.1 ∈ {gs : List (Bool × GroupTree) |
      (increments gs).length = k} := by
    intro δ
    show (increments (flipAllList δ.1)).length = k
    rw [length_increments_flipAllList]
    exact δ.2
  let e : Decoration k ≃ Decoration k :=
    { toFun := fun δ => ⟨flipAllList δ.1, hflip δ⟩
      invFun := fun δ => ⟨flipAllList δ.1, hflip δ⟩
      left_inv := fun δ => Subtype.ext (flipAllList_flipAllList δ.1)
      right_inv := fun δ => Subtype.ext (flipAllList_flipAllList δ.1) }
  have hsum : ∑ δ : Decoration k, (δ.increment i : ℝ) = 0 := by
    have hneg : ∑ δ : Decoration k, (δ.increment i : ℝ) =
        -∑ δ : Decoration k, (δ.increment i : ℝ) := by
      calc
        ∑ δ : Decoration k, (δ.increment i : ℝ)
            = ∑ δ : Decoration k, ((e δ).increment i : ℝ) := by
              exact (Equiv.sum_comp e
                (fun δ : Decoration k => (δ.increment i : ℝ))).symm
        _ = ∑ δ : Decoration k, -((δ.increment i : ℝ)) := by
              apply Finset.sum_congr rfl
              intro δ _
              have hval : (increments (e δ).1).getD i 0 = -(increments δ.1).getD i 0 := by
                change (increments (flipAllList δ.1)).getD i 0 =
                  -(increments δ.1).getD i 0
                exact increment_flipAllList δ.1 i
              change (((increments (e δ).1).getD i 0 : ℤ) : ℝ) =
                -(((increments δ.1).getD i 0 : ℤ) : ℝ)
              rw [hval]
              exact Int.cast_neg _
        _ = -∑ δ : Decoration k, (δ.increment i : ℝ) := by
              rw [Finset.sum_neg_distrib]
    have h2 : (2 : ℝ) * ∑ δ : Decoration k, (δ.increment i : ℝ) = 0 := by
      linear_combination hneg
    have hS := (mul_eq_zero.mp h2)
    rcases hS with h | h
    · norm_num at h
    · exact h
  rw [hsum, mul_zero]


private def modifyGroupAt (f : Bool × GroupTree → ℕ → Bool × GroupTree) :
    ℕ → List (Bool × GroupTree) → List (Bool × GroupTree)
  | _, [] => []
  | i, g :: rest =>
      if i < (groupIncrements g).length then f g i :: rest
      else g :: modifyGroupAt f (i - (groupIncrements g).length) rest

private def flipLeafListAt (i : ℕ) (gs : List (Bool × GroupTree)) : List (Bool × GroupTree) :=
  modifyGroupAt (fun g j => flipLeafGroupAt j g) i gs

private def flipWholeGroupAt (i : ℕ) (gs : List (Bool × GroupTree)) :
    List (Bool × GroupTree) :=
  modifyGroupAt (fun g _ => flipWholeGroup g) i gs

private lemma length_increments_modifyGroupAt
    (f : Bool × GroupTree → ℕ → Bool × GroupTree)
    (hf : ∀ g j, (groupIncrements (f g j)).length = (groupIncrements g).length)
    (i : ℕ) (gs : List (Bool × GroupTree)) :
    (increments (modifyGroupAt f i gs)).length = (increments gs).length := by
  induction gs generalizing i with
  | nil => rfl
  | cons g rest ih =>
      have h1 : modifyGroupAt f i (g :: rest) =
          if i < (groupIncrements g).length then f g i :: rest
          else g :: modifyGroupAt f (i - (groupIncrements g).length) rest := by
        simp [modifyGroupAt]
      rw [h1]
      by_cases h : i < (groupIncrements g).length
      · rw [ite_eq_left h, increments_cons, increments_cons, List.length_append,
          List.length_append, hf g i]
      · rw [ite_eq_right h, increments_cons, increments_cons, List.length_append,
          List.length_append, ih (i - (groupIncrements g).length)]

private lemma length_increments_flipLeafListAt (i : ℕ) (gs : List (Bool × GroupTree)) :
    (increments (flipLeafListAt i gs)).length = (increments gs).length :=
  length_increments_modifyGroupAt (fun g j => flipLeafGroupAt j g)
    (fun g j => length_groupIncrements_flipLeafGroupAt j g) i gs

private lemma length_increments_flipWholeGroupAt (i : ℕ) (gs : List (Bool × GroupTree)) :
    (increments (flipWholeGroupAt i gs)).length = (increments gs).length :=
  length_increments_modifyGroupAt (fun g _ => flipWholeGroup g)
    (fun g _ => length_groupIncrements_flipWholeGroup g) i gs

private lemma flipLeafListAt_involutive (i : ℕ) (gs : List (Bool × GroupTree)) :
    flipLeafListAt i (flipLeafListAt i gs) = gs := by
  induction gs generalizing i with
  | nil => rfl
  | cons g rest ih =>
      have h1 : flipLeafListAt i (g :: rest) =
          if i < (groupIncrements g).length then flipLeafGroupAt i g :: rest
          else g :: flipLeafListAt (i - (groupIncrements g).length) rest := by
        simp [flipLeafListAt, modifyGroupAt]
      rw [h1]
      by_cases h : i < (groupIncrements g).length
      · rw [ite_eq_left h]
        have hlen : i < (groupIncrements (flipLeafGroupAt i g)).length := by
          rwa [length_groupIncrements_flipLeafGroupAt]
        have h2 : flipLeafListAt i (flipLeafGroupAt i g :: rest) =
            flipLeafGroupAt i (flipLeafGroupAt i g) :: rest := by
          simp [flipLeafListAt, modifyGroupAt, hlen]
        have hgg : flipLeafGroupAt i (flipLeafGroupAt i g) = g := by
          rcases g with ⟨a, t⟩
          simp [flipLeafGroupAt, flipLeafAt_flipLeafAt]
        rw [h2, hgg]
      · rw [ite_eq_right h]
        have h2 : flipLeafListAt i (g :: flipLeafListAt (i - (groupIncrements g).length) rest) =
            g :: flipLeafListAt (i - (groupIncrements g).length)
              (flipLeafListAt (i - (groupIncrements g).length) rest) := by
          simp [flipLeafListAt, modifyGroupAt, h]
        rw [h2, ih]

private lemma flipWholeGroupAt_involutive (i : ℕ) (gs : List (Bool × GroupTree)) :
    flipWholeGroupAt i (flipWholeGroupAt i gs) = gs := by
  induction gs generalizing i with
  | nil => rfl
  | cons g rest ih =>
      have h1 : flipWholeGroupAt i (g :: rest) =
          if i < (groupIncrements g).length then flipWholeGroup g :: rest
          else g :: flipWholeGroupAt (i - (groupIncrements g).length) rest := by
        simp [flipWholeGroupAt, modifyGroupAt]
      rw [h1]
      by_cases h : i < (groupIncrements g).length
      · rw [ite_eq_left h]
        have hlen : i < (groupIncrements (flipWholeGroup g)).length := by
          rwa [length_groupIncrements_flipWholeGroup]
        have h2 : flipWholeGroupAt i (flipWholeGroup g :: rest) =
            flipWholeGroup (flipWholeGroup g) :: rest := by
          simp [flipWholeGroupAt, modifyGroupAt, hlen]
        rw [h2, flipWholeGroup_flipWholeGroup]
      · rw [ite_eq_right h]
        have h2 : flipWholeGroupAt i
            (g :: flipWholeGroupAt (i - (groupIncrements g).length) rest) =
            g :: flipWholeGroupAt (i - (groupIncrements g).length)
              (flipWholeGroupAt (i - (groupIncrements g).length) rest) := by
          simp [flipWholeGroupAt, modifyGroupAt, h]
        rw [h2, ih]

private def groupBitAt : ℕ → List (Bool × GroupTree) → Option Bool
  | _, [] => none
  | i, g :: rest =>
      if i < (groupIncrements g).length then some g.1
      else groupBitAt (i - (groupIncrements g).length) rest

private def groupSignValue (i : ℕ) (gs : List (Bool × GroupTree)) : ℤ :=
  match groupBitAt i gs with
  | some a => 2 * bit a - 1
  | none => 0

private def sameGroup (i j : ℕ) : List (Bool × GroupTree) → Prop
  | [] => False
  | g :: rest =>
      if i < (groupIncrements g).length then j < (groupIncrements g).length
      else if j < (groupIncrements g).length then False
      else sameGroup (i - (groupIncrements g).length)
        (j - (groupIncrements g).length) rest

private lemma sameGroup_comm (gs : List (Bool × GroupTree)) (i j : ℕ) :
    sameGroup i j gs ↔ sameGroup j i gs := by
  induction gs generalizing i j with
  | nil => simp [sameGroup]
  | cons g rest ih =>
      simp only [sameGroup]
      by_cases hi : i < (groupIncrements g).length <;>
        by_cases hj : j < (groupIncrements g).length <;>
        simp [hi, hj, ih]

private lemma sameGroup_modifyGroupAt
    (f : Bool × GroupTree → ℕ → Bool × GroupTree)
    (hf : ∀ g j, (groupIncrements (f g j)).length = (groupIncrements g).length)
    (gs : List (Bool × GroupTree)) (k i j : ℕ) :
    sameGroup i j (modifyGroupAt f k gs) ↔ sameGroup i j gs := by
  induction gs generalizing k i j with
  | nil => rfl
  | cons g rest ih =>
      have h1 : modifyGroupAt f k (g :: rest) =
          if k < (groupIncrements g).length then f g k :: rest
          else g :: modifyGroupAt f (k - (groupIncrements g).length) rest := by
        simp [modifyGroupAt]
      rw [h1]
      by_cases hk : k < (groupIncrements g).length
      · rw [ite_eq_left hk]
        simp only [sameGroup]
        rw [hf g k]
      · rw [ite_eq_right hk]
        simp only [sameGroup]
        by_cases hi : i < (groupIncrements g).length
        · simp [hi]
        · by_cases hj : j < (groupIncrements g).length
          · simp [hi, hj]
          · simp [hi, hj, ih (k - (groupIncrements g).length)
              (i - (groupIncrements g).length) (j - (groupIncrements g).length)]

private lemma sameGroup_flipLeafListAt (gs : List (Bool × GroupTree)) (k i j : ℕ) :
    sameGroup i j (flipLeafListAt k gs) ↔ sameGroup i j gs :=
  sameGroup_modifyGroupAt (fun g j => flipLeafGroupAt j g)
    (fun g j => length_groupIncrements_flipLeafGroupAt j g) gs k i j

private lemma sameGroup_flipWholeGroupAt (gs : List (Bool × GroupTree)) (k i j : ℕ) :
    sameGroup i j (flipWholeGroupAt k gs) ↔ sameGroup i j gs :=
  sameGroup_modifyGroupAt (fun g _ => flipWholeGroup g)
    (fun g _ => length_groupIncrements_flipWholeGroup g) gs k i j

private lemma groupBitAt_modifyGroupAt
    (f : Bool × GroupTree → ℕ → Bool × GroupTree)
    (hf_len : ∀ g j, (groupIncrements (f g j)).length = (groupIncrements g).length)
    (hf_bit : ∀ g j, (f g j).1 = g.1)
    (gs : List (Bool × GroupTree)) (k i : ℕ) :
    groupBitAt i (modifyGroupAt f k gs) = groupBitAt i gs := by
  induction gs generalizing k i with
  | nil => rfl
  | cons g rest ih =>
      have h1 : modifyGroupAt f k (g :: rest) =
          if k < (groupIncrements g).length then f g k :: rest
          else g :: modifyGroupAt f (k - (groupIncrements g).length) rest := by
        simp [modifyGroupAt]
      rw [h1]
      by_cases hk : k < (groupIncrements g).length
      · rw [ite_eq_left hk]
        simp only [groupBitAt]
        by_cases hi : i < (groupIncrements g).length
        · rw [ite_eq_left (by rw [hf_len g k]; exact hi), ite_eq_left hi, hf_bit g k]
        · rw [ite_eq_right (by rw [hf_len g k]; exact hi), ite_eq_right hi, hf_len g k]
      · rw [ite_eq_right hk]
        simp only [groupBitAt]
        by_cases hi : i < (groupIncrements g).length
        · rw [ite_eq_left hi, ite_eq_left hi]
        · rw [ite_eq_right hi, ite_eq_right hi, ih (k - (groupIncrements g).length)
            (i - (groupIncrements g).length)]

private lemma groupBitAt_flipLeafListAt (i k : ℕ) (gs : List (Bool × GroupTree)) :
    groupBitAt i (flipLeafListAt k gs) = groupBitAt i gs :=
  groupBitAt_modifyGroupAt (fun g j => flipLeafGroupAt j g)
    (fun g j => length_groupIncrements_flipLeafGroupAt j g) (fun _ _ => rfl) gs k i

private lemma groupBitAt_eq_of_sameGroup (gs : List (Bool × GroupTree)) {i j : ℕ}
    (h : sameGroup i j gs) : groupBitAt i gs = groupBitAt j gs := by
  induction gs generalizing i j with
  | nil => simp [sameGroup] at h
  | cons g rest ih =>
      simp only [sameGroup] at h
      by_cases hi : i < (groupIncrements g).length
      · have hj : j < (groupIncrements g).length := by simpa [hi] using h
        simp [groupBitAt, hi, hj]
      · by_cases hj : j < (groupIncrements g).length
        · simp [hi, hj] at h
        · simp only [groupBitAt]
          rw [ite_eq_right hi, ite_eq_right hj]
          apply ih
          simpa [hi, hj] using h

private lemma groupBitAt_eq_some_of_sameGroup (gs : List (Bool × GroupTree)) {i j : ℕ}
    (h : sameGroup i j gs) : ∃ a, groupBitAt i gs = some a := by
  induction gs generalizing i j with
  | nil => simp [sameGroup] at h
  | cons g rest ih =>
      simp only [sameGroup] at h
      by_cases hi : i < (groupIncrements g).length
      · exact ⟨g.1, by simp [groupBitAt, hi]⟩
      · by_cases hj : j < (groupIncrements g).length
        · simp [hi, hj] at h
        · simp only [groupBitAt]
          rw [ite_eq_right hi]
          exact ih (by simpa [hi, hj] using h)

private lemma groupSignValue_eq_of_sameGroup (gs : List (Bool × GroupTree)) {i j : ℕ}
    (h : sameGroup i j gs) : groupSignValue i gs = groupSignValue j gs := by
  unfold groupSignValue
  rw [groupBitAt_eq_of_sameGroup gs h]

private lemma groupSignValue_sq_of_sameGroup (gs : List (Bool × GroupTree)) {i j : ℕ}
    (h : sameGroup i j gs) : (groupSignValue i gs : ℝ) ^ 2 = 1 := by
  rcases groupBitAt_eq_some_of_sameGroup gs h with ⟨a, ha⟩
  unfold groupSignValue
  rw [ha]
  cases a <;> norm_num [bit]

private lemma increment_flipLeafListAt_self (gs : List (Bool × GroupTree)) {i : ℕ}
    (hi : i < (increments gs).length) :
    (increments (flipLeafListAt i gs)).getD i 0 =
      groupSignValue i gs - (increments gs).getD i 0 := by
  induction gs generalizing i with
  | nil => simp [increments] at hi
  | cons g rest ih =>
      have h1 : flipLeafListAt i (g :: rest) =
          if i < (groupIncrements g).length then flipLeafGroupAt i g :: rest
          else g :: flipLeafListAt (i - (groupIncrements g).length) rest := by
        simp [flipLeafListAt, modifyGroupAt]
      rw [h1]
      by_cases h : i < (groupIncrements g).length
      · rw [ite_eq_left h]
        have h2 : (increments (flipLeafGroupAt i g :: rest)).getD i 0 =
            (groupIncrements (flipLeafGroupAt i g)).getD i 0 := by
          rw [increments_cons]
          exact List.getD_append _ _ _ _
            (by rw [length_groupIncrements_flipLeafGroupAt]; exact h)
        have h3 : (increments (g :: rest)).getD i 0 = (groupIncrements g).getD i 0 := by
          rw [increments_cons]
          exact List.getD_append _ _ _ _ h
        have h4 : groupSignValue i (g :: rest) = 2 * bit g.1 - 1 := by
          simp [groupSignValue, groupBitAt, h]
        rw [h2, h3, h4]
        exact groupIncrements_flipLeafAt_self g.1 g.2 h
      · rw [ite_eq_right h]
        have hle : (groupIncrements g).length ≤ i := Nat.le_of_not_lt h
        have hrest : i - (groupIncrements g).length < (increments rest).length := by
          rw [increments_cons, List.length_append] at hi
          omega
        have h2 :
            (increments (g :: flipLeafListAt (i - (groupIncrements g).length) rest)).getD i 0 =
            (increments (flipLeafListAt (i - (groupIncrements g).length) rest)).getD
              (i - (groupIncrements g).length) 0 := by
          rw [increments_cons]
          exact List.getD_append_right _ _ _ _ hle
        have h3 : (increments (g :: rest)).getD i 0 =
            (increments rest).getD (i - (groupIncrements g).length) 0 := by
          rw [increments_cons]
          exact List.getD_append_right _ _ _ _ hle
        have h4 : groupSignValue i (g :: rest) =
            groupSignValue (i - (groupIncrements g).length) rest := by
          simp [groupSignValue, groupBitAt, h]
        rw [h2, h3, h4]
        exact ih hrest

private lemma increment_flipLeafListAt_ne (gs : List (Bool × GroupTree)) {i j : ℕ}
    (hij : j ≠ i) (hi : i < (increments gs).length) :
    (increments (flipLeafListAt i gs)).getD j 0 = (increments gs).getD j 0 := by
  induction gs generalizing i j with
  | nil => simp [flipLeafListAt, modifyGroupAt, increments]
  | cons g rest ih =>
      have h1 : flipLeafListAt i (g :: rest) =
          if i < (groupIncrements g).length then flipLeafGroupAt i g :: rest
          else g :: flipLeafListAt (i - (groupIncrements g).length) rest := by
        simp [flipLeafListAt, modifyGroupAt]
      rw [h1]
      by_cases h : i < (groupIncrements g).length
      · rw [ite_eq_left h]
        by_cases hj : j < (groupIncrements g).length
        · have h2 : (increments (flipLeafGroupAt i g :: rest)).getD j 0 =
              (groupIncrements (flipLeafGroupAt i g)).getD j 0 := by
            rw [increments_cons]
            exact List.getD_append _ _ _ _
              (by rw [length_groupIncrements_flipLeafGroupAt]; exact hj)
          have h3 : (increments (g :: rest)).getD j 0 = (groupIncrements g).getD j 0 := by
            rw [increments_cons]
            exact List.getD_append _ _ _ _ hj
          rw [h2, h3]
          exact groupIncrements_flipLeafAt_ne g.1 g.2 hij h
        · have hle : (groupIncrements g).length ≤ j := Nat.le_of_not_lt hj
          have hlen : (groupIncrements (flipLeafGroupAt i g)).length =
              (groupIncrements g).length := length_groupIncrements_flipLeafGroupAt i g
          have h2 : (increments (flipLeafGroupAt i g :: rest)).getD j 0 =
              (increments rest).getD (j - (groupIncrements g).length) 0 := by
            rw [increments_cons]
            rw [List.getD_append_right _ _ _ _ (by rw [hlen]; exact hle)]
            simp [hlen]
          have h3 : (increments (g :: rest)).getD j 0 =
              (increments rest).getD (j - (groupIncrements g).length) 0 := by
            rw [increments_cons]
            exact List.getD_append_right _ _ _ _ hle
          rw [h2, h3]
      · rw [ite_eq_right h]
        by_cases hj : j < (groupIncrements g).length
        · have h2 : (increments (g :: flipLeafListAt (i - (groupIncrements g).length) rest)).getD
              j 0 = (groupIncrements g).getD j 0 := by
            rw [increments_cons]
            exact List.getD_append _ _ _ _ hj
          have h3 : (increments (g :: rest)).getD j 0 = (groupIncrements g).getD j 0 := by
            rw [increments_cons]
            exact List.getD_append _ _ _ _ hj
          rw [h2, h3]
        · have hle : (groupIncrements g).length ≤ j := Nat.le_of_not_lt hj
          have h2 : (increments (g :: flipLeafListAt (i - (groupIncrements g).length) rest)).getD
              j 0 = (increments (flipLeafListAt (i - (groupIncrements g).length) rest)).getD
                (j - (groupIncrements g).length) 0 := by
            rw [increments_cons]
            exact List.getD_append_right _ _ _ _ hle
          have h3 : (increments (g :: rest)).getD j 0 =
              (increments rest).getD (j - (groupIncrements g).length) 0 := by
            rw [increments_cons]
            exact List.getD_append_right _ _ _ _ hle
          have hi' : i - (groupIncrements g).length < (increments rest).length := by
            rw [increments_cons, List.length_append] at hi
            have hle_i : (groupIncrements g).length ≤ i := Nat.le_of_not_lt h
            omega
          have hij' : j - (groupIncrements g).length ≠ i - (groupIncrements g).length := by
            have hle_j : (groupIncrements g).length ≤ j := Nat.le_of_not_lt hj
            omega
          rw [h2, h3]
          exact ih hij' hi'

private lemma increment_flipLeafListAt_sq (gs : List (Bool × GroupTree)) {i : ℕ}
    (hi : i < (increments gs).length) :
    (increments (flipLeafListAt i gs)).getD i 0 ^ 2 +
      (increments gs).getD i 0 ^ 2 = 1 := by
  induction gs generalizing i with
  | nil => simp [increments] at hi
  | cons g rest ih =>
      have h1 : flipLeafListAt i (g :: rest) =
          if i < (groupIncrements g).length then flipLeafGroupAt i g :: rest
          else g :: flipLeafListAt (i - (groupIncrements g).length) rest := by
        simp [flipLeafListAt, modifyGroupAt]
      rw [h1]
      by_cases h : i < (groupIncrements g).length
      · rw [ite_eq_left h]
        have h2 : (increments (flipLeafGroupAt i g :: rest)).getD i 0 =
            (groupIncrements (flipLeafGroupAt i g)).getD i 0 := by
          rw [increments_cons]
          exact List.getD_append _ _ _ _
            (by rw [length_groupIncrements_flipLeafGroupAt]; exact h)
        have h3 : (increments (g :: rest)).getD i 0 = (groupIncrements g).getD i 0 := by
          rw [increments_cons]
          exact List.getD_append _ _ _ _ h
        rw [h2, h3]
        exact groupIncrements_flipLeafAt_sq g.1 g.2 h
      · rw [ite_eq_right h]
        have hle : (groupIncrements g).length ≤ i := Nat.le_of_not_lt h
        have hrest : i - (groupIncrements g).length < (increments rest).length := by
          rw [increments_cons, List.length_append] at hi
          omega
        have h2 :
            (increments (g :: flipLeafListAt (i - (groupIncrements g).length) rest)).getD i 0 =
            (increments (flipLeafListAt (i - (groupIncrements g).length) rest)).getD
              (i - (groupIncrements g).length) 0 := by
          rw [increments_cons]
          exact List.getD_append_right _ _ _ _ hle
        have h3 : (increments (g :: rest)).getD i 0 =
            (increments rest).getD (i - (groupIncrements g).length) 0 := by
          rw [increments_cons]
          exact List.getD_append_right _ _ _ _ hle
        rw [h2, h3]
        exact ih hrest

private lemma increment_flipWholeGroupAt_self (gs : List (Bool × GroupTree)) {i : ℕ}
    (hi : i < (increments gs).length) :
    (increments (flipWholeGroupAt i gs)).getD i 0 = -((increments gs).getD i 0) := by
  induction gs generalizing i with
  | nil => simp [increments] at hi
  | cons g rest ih =>
      have h1 : flipWholeGroupAt i (g :: rest) =
          if i < (groupIncrements g).length then flipWholeGroup g :: rest
          else g :: flipWholeGroupAt (i - (groupIncrements g).length) rest := by
        simp [flipWholeGroupAt, modifyGroupAt]
      rw [h1]
      by_cases h : i < (groupIncrements g).length
      · rw [ite_eq_left h]
        have h2 : (increments (flipWholeGroup g :: rest)).getD i 0 =
            (groupIncrements (flipWholeGroup g)).getD i 0 := by
          rw [increments_cons]
          exact List.getD_append _ _ _ _
            (by rw [length_groupIncrements_flipWholeGroup]; exact h)
        have h3 : (increments (g :: rest)).getD i 0 = (groupIncrements g).getD i 0 := by
          rw [increments_cons]
          exact List.getD_append _ _ _ _ h
        rw [h2, h3, groupIncrements_flipWholeGroup']
        have hmapd : (List.map (fun x : ℤ => -x) (groupIncrements g)).getD i 0 =
            -((groupIncrements g).getD i 0) := by
          simpa using List.getD_map (groupIncrements g) 0 (fun x : ℤ => -x) (n := i)
        exact hmapd
      · rw [ite_eq_right h]
        have hle : (groupIncrements g).length ≤ i := Nat.le_of_not_lt h
        have hrest : i - (groupIncrements g).length < (increments rest).length := by
          rw [increments_cons, List.length_append] at hi
          omega
        have h2 : (increments (g :: flipWholeGroupAt (i - (groupIncrements g).length) rest)).getD
            i 0 = (increments (flipWholeGroupAt (i - (groupIncrements g).length) rest)).getD
              (i - (groupIncrements g).length) 0 := by
          rw [increments_cons]
          exact List.getD_append_right _ _ _ _ hle
        have h3 : (increments (g :: rest)).getD i 0 =
            (increments rest).getD (i - (groupIncrements g).length) 0 := by
          rw [increments_cons]
          exact List.getD_append_right _ _ _ _ hle
        rw [h2, h3]
        simpa using ih hrest

private lemma increment_flipWholeGroupAt_ne_not_sameGroup (gs : List (Bool × GroupTree)) {i j : ℕ}
    (hnot : ¬ sameGroup i j gs) :
    (increments (flipWholeGroupAt i gs)).getD j 0 = (increments gs).getD j 0 := by
  induction gs generalizing i j with
  | nil => simp [flipWholeGroupAt, modifyGroupAt, increments]
  | cons g rest ih =>
      have h1 : flipWholeGroupAt i (g :: rest) =
          if i < (groupIncrements g).length then flipWholeGroup g :: rest
          else g :: flipWholeGroupAt (i - (groupIncrements g).length) rest := by
        simp [flipWholeGroupAt, modifyGroupAt]
      rw [h1]
      by_cases h : i < (groupIncrements g).length
      · rw [ite_eq_left h]
        have hj : ¬ j < (groupIncrements g).length := by
          intro hj
          exact hnot (by simp [sameGroup, h, hj])
        have hle : (groupIncrements g).length ≤ j := Nat.le_of_not_lt hj
        have hlen : (groupIncrements (flipWholeGroup g)).length =
            (groupIncrements g).length := length_groupIncrements_flipWholeGroup g
        have h2 : (increments (flipWholeGroup g :: rest)).getD j 0 =
            (increments rest).getD (j - (groupIncrements g).length) 0 := by
          rw [increments_cons]
          rw [List.getD_append_right _ _ _ _ (by rw [hlen]; exact hle)]
          simp [hlen]
        have h3 : (increments (g :: rest)).getD j 0 =
            (increments rest).getD (j - (groupIncrements g).length) 0 := by
          rw [increments_cons]
          exact List.getD_append_right _ _ _ _ hle
        rw [h2, h3]
      · rw [ite_eq_right h]
        by_cases hj : j < (groupIncrements g).length
        · have h2 : (increments (g :: flipWholeGroupAt (i - (groupIncrements g).length) rest)).getD
              j 0 = (groupIncrements g).getD j 0 := by
            rw [increments_cons]
            exact List.getD_append _ _ _ _ hj
          have h3 : (increments (g :: rest)).getD j 0 = (groupIncrements g).getD j 0 := by
            rw [increments_cons]
            exact List.getD_append _ _ _ _ hj
          rw [h2, h3]
        · have hle : (groupIncrements g).length ≤ j := Nat.le_of_not_lt hj
          have hnot' : ¬ sameGroup (i - (groupIncrements g).length)
              (j - (groupIncrements g).length) rest := by
            simpa [sameGroup, h, hj] using hnot
          have h2 : (increments (g :: flipWholeGroupAt (i - (groupIncrements g).length) rest)).getD
              j 0 = (increments (flipWholeGroupAt (i - (groupIncrements g).length) rest)).getD
                (j - (groupIncrements g).length) 0 := by
            rw [increments_cons]
            exact List.getD_append_right _ _ _ _ hle
          have h3 : (increments (g :: rest)).getD j 0 =
              (increments rest).getD (j - (groupIncrements g).length) 0 := by
            rw [increments_cons]
            exact List.getD_append_right _ _ _ _ hle
          rw [h2, h3]
          exact ih hnot'


private def decorationEquivFlipLeaf (k i : ℕ) : Decoration k ≃ Decoration k where
  toFun δ := ⟨flipLeafListAt i δ.1, by rw [length_increments_flipLeafListAt, δ.2]⟩
  invFun δ := ⟨flipLeafListAt i δ.1, by rw [length_increments_flipLeafListAt, δ.2]⟩
  left_inv δ := Subtype.ext (flipLeafListAt_involutive i δ.1)
  right_inv δ := Subtype.ext (flipLeafListAt_involutive i δ.1)

private def decorationEquivFlipWholeGroup (k i : ℕ) : Decoration k ≃ Decoration k where
  toFun δ := ⟨flipWholeGroupAt i δ.1, by rw [length_increments_flipWholeGroupAt, δ.2]⟩
  invFun δ := ⟨flipWholeGroupAt i δ.1, by rw [length_increments_flipWholeGroupAt, δ.2]⟩
  left_inv δ := Subtype.ext (flipWholeGroupAt_involutive i δ.1)
  right_inv δ := Subtype.ext (flipWholeGroupAt_involutive i δ.1)

private lemma groupSignValue_flipLeafListAt (k i : ℕ) (gs : List (Bool × GroupTree)) :
    groupSignValue i (flipLeafListAt k gs) = groupSignValue i gs := by
  unfold groupSignValue
  rw [groupBitAt_flipLeafListAt i k gs]

private lemma decoration_increment_flipLeaf_self {k : ℕ} (i : ℕ) (hi : i < k)
    (δ : Decoration k) :
    ((decorationEquivFlipLeaf k i δ).increment i : ℝ) =
      (groupSignValue i δ.1 : ℝ) - (δ.increment i : ℝ) := by
  have hiδ : i < (increments δ.1).length := by rw [δ.2]; exact hi
  have h := increment_flipLeafListAt_self δ.1 hiδ
  change (((increments (flipLeafListAt i δ.1)).getD i 0 : ℤ) : ℝ) =
    (groupSignValue i δ.1 : ℝ) - (((increments δ.1).getD i 0 : ℤ) : ℝ)
  exact_mod_cast h

private lemma decoration_increment_flipLeaf_ne {k : ℕ} {i j : ℕ} (hij : j ≠ i)
    (hi : i < k) (δ : Decoration k) :
    ((decorationEquivFlipLeaf k i δ).increment j : ℝ) = (δ.increment j : ℝ) := by
  have hiδ : i < (increments δ.1).length := by rw [δ.2]; exact hi
  have h := increment_flipLeafListAt_ne δ.1 hij hiδ
  change (((increments (flipLeafListAt i δ.1)).getD j 0 : ℤ) : ℝ) =
    (((increments δ.1).getD j 0 : ℤ) : ℝ)
  exact_mod_cast h


/-- The second moment of the increment of child `i` is `1/2`. -/
theorem integral_increment_sq {k i : ℕ} (hi : i < k) :
    ∫ δ, (δ.increment i : ℝ) ^ 2 ∂(uniformLaw (Decoration k) : Measure (Decoration k)) = 1 / 2 := by
  let _ : Fintype (Decoration k) := Fintype.ofFinite (Decoration k)
  rw [integral_uniformLaw_eq_inv_mul_sum]
  let e := decorationEquivFlipLeaf k i
  have hpoint : ∀ δ : Decoration k,
      ((e δ).increment i : ℝ) ^ 2 + ((δ.increment i : ℝ)) ^ 2 = 1 := by
    intro δ
    have hiδ : i < (increments δ.1).length := by rw [δ.2]; exact hi
    have h := increment_flipLeafListAt_sq δ.1 hiδ
    have h' : (((increments (e δ).1).getD i 0 : ℤ) : ℝ) ^ 2 +
        (((increments δ.1).getD i 0 : ℤ) : ℝ) ^ 2 = 1 := by
      exact_mod_cast h
    exact h'
  have hreindex : ∑ δ : Decoration k, ((e δ).increment i : ℝ) ^ 2 =
      ∑ δ : Decoration k, ((δ.increment i : ℝ)) ^ 2 :=
    Equiv.sum_comp e (fun δ : Decoration k => ((δ.increment i : ℝ)) ^ 2)
  have hdouble : (2 : ℝ) * ∑ δ : Decoration k, ((δ.increment i : ℝ)) ^ 2 =
      (Fintype.card (Decoration k) : ℝ) := by
    calc
      (2 : ℝ) * ∑ δ : Decoration k, ((δ.increment i : ℝ)) ^ 2
          = (∑ δ : Decoration k, ((e δ).increment i : ℝ) ^ 2) +
              (∑ δ : Decoration k, ((δ.increment i : ℝ)) ^ 2) := by
            rw [hreindex]; ring
      _ = ∑ δ : Decoration k, (((e δ).increment i : ℝ) ^ 2 +
            ((δ.increment i : ℝ)) ^ 2) := by
            rw [Finset.sum_add_distrib]
      _ = ∑ δ : Decoration k, (1 : ℝ) := by
            exact Finset.sum_congr rfl fun δ _ => hpoint δ
      _ = (Fintype.card (Decoration k) : ℝ) := by simp
  have hsum : ∑ δ : Decoration k, ((δ.increment i : ℝ)) ^ 2 =
      (Fintype.card (Decoration k) : ℝ) / 2 := by
    linarith
  rw [hsum]
  have hcard : (Fintype.card (Decoration k) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp [hcard]


private def decorationEquivFlipLeafIJ (k i j : ℕ) : Decoration k ≃ Decoration k :=
  (decorationEquivFlipLeaf k i).trans (decorationEquivFlipLeaf k j)

private lemma decoration_increment_flipWholeGroup_self {k : ℕ} (i : ℕ) (hi : i < k)
    (δ : Decoration k) :
    ((decorationEquivFlipWholeGroup k i δ).increment i : ℝ) = -(δ.increment i : ℝ) := by
  have hiδ : i < (increments δ.1).length := by rw [δ.2]; exact hi
  have h := increment_flipWholeGroupAt_self δ.1 hiδ
  change (((increments (flipWholeGroupAt i δ.1)).getD i 0 : ℤ) : ℝ) =
    -(((increments δ.1).getD i 0 : ℤ) : ℝ)
  exact_mod_cast h

private lemma decoration_increment_flipWholeGroup_ne_not_sameGroup {k : ℕ} {i j : ℕ}
    (δ : Decoration k) (hnot : ¬ sameGroup i j δ.1) :
    ((decorationEquivFlipWholeGroup k i δ).increment j : ℝ) = (δ.increment j : ℝ) := by
  have h := increment_flipWholeGroupAt_ne_not_sameGroup δ.1 hnot
  change (((increments (flipWholeGroupAt i δ.1)).getD j 0 : ℤ) : ℝ) =
    (((increments δ.1).getD j 0 : ℤ) : ℝ)
  exact_mod_cast h

/-- The product of two distinct increments has mean in `[0, 1/4]`. -/
theorem integral_increment_mul_mem {k i j : ℕ} (hi : i < k) (hj : j < k) (hij : i ≠ j) :
    ∫ δ, (δ.increment i : ℝ) * δ.increment j ∂(uniformLaw (Decoration k) : Measure (Decoration k)) ∈
      Set.Icc (0 : ℝ) (1 / 4) := by
  classical
  let _ : Fintype (Decoration k) := Fintype.ofFinite (Decoration k)
  rw [integral_uniformLaw_eq_inv_mul_sum]
  let X : Decoration k → ℝ := fun δ => (δ.increment i : ℝ)
  let Y : Decoration k → ℝ := fun δ => (δ.increment j : ℝ)
  let w : Decoration k → ℝ := fun δ => if sameGroup i j δ.1 then 1 else 0
  let eW := decorationEquivFlipWholeGroup k i
  let eI := decorationEquivFlipLeaf k i
  let eJ := decorationEquivFlipLeaf k j
  let eIJ := decorationEquivFlipLeafIJ k i j
  change ((Fintype.card (Decoration k) : ℝ))⁻¹ * (∑ δ : Decoration k, X δ * Y δ) ∈
    Set.Icc (0 : ℝ) (1 / 4)
  have hw_eW : ∀ δ : Decoration k, w (eW δ) = w δ := by
    intro δ
    dsimp only [w]
    have h : (eW δ).1 = flipWholeGroupAt i δ.1 := rfl
    rw [h, sameGroup_flipWholeGroupAt δ.1 i i j]
  have hw_eI : ∀ δ : Decoration k, w (eI δ) = w δ := by
    intro δ
    dsimp only [w]
    have h : (eI δ).1 = flipLeafListAt i δ.1 := rfl
    rw [h, sameGroup_flipLeafListAt δ.1 i i j]
  have hw_eJ : ∀ δ : Decoration k, w (eJ δ) = w δ := by
    intro δ
    dsimp only [w]
    have h : (eJ δ).1 = flipLeafListAt j δ.1 := rfl
    rw [h, sameGroup_flipLeafListAt δ.1 j i j]
  have hw_eIJ : ∀ δ : Decoration k, w (eIJ δ) = w δ := by
    intro δ
    have h1 : w (eJ (eI δ)) = w (eI δ) := hw_eJ (eI δ)
    have h2 : w (eI δ) = w δ := hw_eI δ
    exact h1.trans h2
  let Sdiff : ℝ := ∑ δ : Decoration k, (1 - w δ) * (X δ * Y δ)
  have hdiff : Sdiff = 0 := by
    have hpoint : ∀ δ : Decoration k,
        (1 - w (eW δ)) * (X (eW δ) * Y (eW δ)) =
          -((1 - w δ) * (X δ * Y δ)) := by
      intro δ
      by_cases hsg : sameGroup i j δ.1
      · have hwδ : w δ = 1 := by simp [w, hsg]
        have hwew : w (eW δ) = 1 := by rw [hw_eW δ, hwδ]
        rw [hwew, hwδ]
        ring
      · have hwδ : w δ = 0 := by simp [w, hsg]
        have hwew : w (eW δ) = 0 := by rw [hw_eW δ, hwδ]
        rw [hwew, hwδ]
        have hX' : X (eW δ) = -X δ := by
          dsimp [X, eW]
          exact decoration_increment_flipWholeGroup_self i hi δ
        have hY' : Y (eW δ) = Y δ := by
          dsimp [Y, eW]
          exact decoration_increment_flipWholeGroup_ne_not_sameGroup δ hsg
        rw [hX', hY']
        ring
    have hreindex : Sdiff =
        ∑ δ : Decoration k, (1 - w (eW δ)) * (X (eW δ) * Y (eW δ)) := by
      dsimp [Sdiff]
      exact (Equiv.sum_comp eW (fun δ : Decoration k =>
        (1 - w δ) * (X δ * Y δ))).symm
    have hSdiff_eq : Sdiff = -Sdiff := by
      calc
        Sdiff = ∑ δ : Decoration k, (1 - w (eW δ)) * (X (eW δ) * Y (eW δ)) := hreindex
        _ = ∑ δ : Decoration k, -((1 - w δ) * (X δ * Y δ)) := by
          exact Finset.sum_congr rfl fun δ _ => hpoint δ
        _ = -Sdiff := by rw [Finset.sum_neg_distrib]
    linarith
  have hXeI : ∀ δ : Decoration k, X (eI δ) = (groupSignValue i δ.1 : ℝ) - X δ := by
    intro δ
    dsimp [X, eI]
    exact decoration_increment_flipLeaf_self i hi δ
  have hYeI : ∀ δ : Decoration k, Y (eI δ) = Y δ := by
    intro δ
    dsimp [Y, eI]
    exact decoration_increment_flipLeaf_ne (Ne.symm hij) hi δ
  have hXeJ : ∀ δ : Decoration k, X (eJ δ) = X δ := by
    intro δ
    dsimp [X, eJ]
    exact decoration_increment_flipLeaf_ne hij hj δ
  have hYeJ : ∀ δ : Decoration k, Y (eJ δ) = (groupSignValue j δ.1 : ℝ) - Y δ := by
    intro δ
    dsimp [Y, eJ]
    exact decoration_increment_flipLeaf_self j hj δ
  have hXeIJ : ∀ δ : Decoration k, X (eIJ δ) = X (eI δ) := by
    intro δ
    dsimp [X, eIJ, decorationEquivFlipLeafIJ]
    exact decoration_increment_flipLeaf_ne hij hj (eI δ)
  have hYeIJ : ∀ δ : Decoration k, Y (eIJ δ) =
      (groupSignValue j (eI δ).1 : ℝ) - Y (eI δ) := by
    intro δ
    dsimp [Y, eIJ, decorationEquivFlipLeafIJ]
    exact decoration_increment_flipLeaf_self j hj (eI δ)
  have hpoint_same : ∀ δ : Decoration k,
      w δ * (X δ * Y δ + X (eI δ) * Y (eI δ) +
        X (eJ δ) * Y (eJ δ) + X (eIJ δ) * Y (eIJ δ)) = w δ := by
    intro δ
    by_cases hsg : sameGroup i j δ.1
    · have hw : w δ = 1 := by simp [w, hsg]
      rw [hw, one_mul]
      have hs_eq : groupSignValue j δ.1 = groupSignValue i δ.1 :=
        groupSignValue_eq_of_sameGroup δ.1 ((sameGroup_comm δ.1 i j).mp hsg)
      have hj_eI : groupSignValue j (eI δ).1 = groupSignValue j δ.1 := by
        dsimp [eI, decorationEquivFlipLeaf]
        exact groupSignValue_flipLeafListAt i j δ.1
      have hX1 : X (eI δ) = (groupSignValue i δ.1 : ℝ) - X δ := hXeI δ
      have hY1 : Y (eI δ) = Y δ := hYeI δ
      have hX2 : X (eJ δ) = X δ := hXeJ δ
      have hY2 : Y (eJ δ) = (groupSignValue i δ.1 : ℝ) - Y δ := by
        rw [hYeJ δ, hs_eq]
      have hX3 : X (eIJ δ) = (groupSignValue i δ.1 : ℝ) - X δ := by
        rw [hXeIJ δ, hX1]
      have hY3 : Y (eIJ δ) = (groupSignValue i δ.1 : ℝ) - Y δ := by
        rw [hYeIJ δ, hj_eI, hs_eq, hY1]
      rw [hX1, hY1, hX2, hY2, hX3, hY3]
      have hsq : (groupSignValue i δ.1 : ℝ) ^ 2 = 1 :=
        groupSignValue_sq_of_sameGroup δ.1 hsg
      linear_combination hsq
    · have hw : w δ = 0 := by simp [w, hsg]
      rw [hw, zero_mul]
  let Ssame : ℝ := ∑ δ : Decoration k, w δ * (X δ * Y δ)
  let SI : ℝ := ∑ δ : Decoration k, w δ * (X (eI δ) * Y (eI δ))
  let SJ : ℝ := ∑ δ : Decoration k, w δ * (X (eJ δ) * Y (eJ δ))
  let SIJ : ℝ := ∑ δ : Decoration k, w δ * (X (eIJ δ) * Y (eIJ δ))
  have hsameI : Ssame = SI := by
    have h := (Equiv.sum_comp eI (fun δ : Decoration k =>
      w δ * (X δ * Y δ))).symm
    dsimp [Ssame, SI]
    calc
      ∑ δ : Decoration k, w δ * (X δ * Y δ) =
          ∑ δ : Decoration k, w (eI δ) * (X (eI δ) * Y (eI δ)) := h
      _ = ∑ δ : Decoration k, w δ * (X (eI δ) * Y (eI δ)) := by
        exact Finset.sum_congr rfl fun δ _ => by rw [hw_eI δ]
  have hsameJ : Ssame = SJ := by
    have h := (Equiv.sum_comp eJ (fun δ : Decoration k =>
      w δ * (X δ * Y δ))).symm
    dsimp [Ssame, SJ]
    calc
      ∑ δ : Decoration k, w δ * (X δ * Y δ) =
          ∑ δ : Decoration k, w (eJ δ) * (X (eJ δ) * Y (eJ δ)) := h
      _ = ∑ δ : Decoration k, w δ * (X (eJ δ) * Y (eJ δ)) := by
        exact Finset.sum_congr rfl fun δ _ => by rw [hw_eJ δ]
  have hsameIJ : Ssame = SIJ := by
    have h := (Equiv.sum_comp eIJ (fun δ : Decoration k =>
      w δ * (X δ * Y δ))).symm
    dsimp [Ssame, SIJ]
    calc
      ∑ δ : Decoration k, w δ * (X δ * Y δ) =
          ∑ δ : Decoration k, w (eIJ δ) * (X (eIJ δ) * Y (eIJ δ)) := h
      _ = ∑ δ : Decoration k, w δ * (X (eIJ δ) * Y (eIJ δ)) := by
        exact Finset.sum_congr rfl fun δ _ => by rw [hw_eIJ δ]
  have hsum_same : Ssame + SI + SJ + SIJ = ∑ δ : Decoration k, w δ := by
    calc
      Ssame + SI + SJ + SIJ =
          ∑ δ : Decoration k, (w δ * (X δ * Y δ) +
            w δ * (X (eI δ) * Y (eI δ)) +
            w δ * (X (eJ δ) * Y (eJ δ)) +
            w δ * (X (eIJ δ) * Y (eIJ δ))) := by
            dsimp [Ssame, SI, SJ, SIJ]
            simp only [Finset.sum_add_distrib]
      _ = ∑ δ : Decoration k, w δ * (X δ * Y δ + X (eI δ) * Y (eI δ) +
            X (eJ δ) * Y (eJ δ) + X (eIJ δ) * Y (eIJ δ)) := by
            exact Finset.sum_congr rfl fun δ _ => by ring
      _ = ∑ δ : Decoration k, w δ := by
            exact Finset.sum_congr rfl fun δ _ => hpoint_same δ
  have h4 : Ssame + SI + SJ + SIJ = 4 * Ssame := by
    rw [← hsameI, ← hsameJ, ← hsameIJ]
    ring
  have h4W : (4 : ℝ) * Ssame = ∑ δ : Decoration k, w δ := by
    rw [← h4, hsum_same]
  have hSsame : Ssame = (∑ δ : Decoration k, w δ) / 4 := by
    linarith
  have hSsplit : ∑ δ : Decoration k, X δ * Y δ = Ssame + Sdiff := by
    dsimp [Ssame, Sdiff]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun δ _ => by ring
  have hS : ∑ δ : Decoration k, X δ * Y δ = (∑ δ : Decoration k, w δ) / 4 := by
    rw [hSsplit, hSsame, hdiff, add_zero]
  have hW_nonneg : 0 ≤ ∑ δ : Decoration k, w δ := by
    apply Finset.sum_nonneg
    intro δ _
    dsimp [w]
    split_ifs <;> norm_num
  have hW_le : ∑ δ : Decoration k, w δ ≤ (Fintype.card (Decoration k) : ℝ) := by
    calc
      ∑ δ : Decoration k, w δ ≤ ∑ _δ : Decoration k, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro δ _
        dsimp [w]
        split_ifs <;> norm_num
      _ = (Fintype.card (Decoration k) : ℝ) := by simp
  have hNpos : (0 : ℝ) < (Fintype.card (Decoration k) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  rw [hS]
  constructor
  · have hinv : 0 ≤ ((Fintype.card (Decoration k) : ℝ))⁻¹ := inv_nonneg.mpr hNpos.le
    exact mul_nonneg hinv (div_nonneg hW_nonneg (by norm_num))
  · have hinv : 0 ≤ ((Fintype.card (Decoration k) : ℝ))⁻¹ := inv_nonneg.mpr hNpos.le
    have hle : (∑ δ : Decoration k, w δ) / 4 ≤ (Fintype.card (Decoration k) : ℝ) / 4 :=
      div_le_div_of_nonneg_right hW_le (by norm_num)
    calc
      ((Fintype.card (Decoration k) : ℝ))⁻¹ * ((∑ δ : Decoration k, w δ) / 4)
          ≤ ((Fintype.card (Decoration k) : ℝ))⁻¹ *
              ((Fintype.card (Decoration k) : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hle hinv
      _ = 1 / 4 := by
            field_simp [ne_of_gt hNpos]

end BrownianMap
