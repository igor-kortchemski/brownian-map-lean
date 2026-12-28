/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.CodingDefs
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxInsertion
import all BGW.RandomMaps.LabelledMobileAuxForward
import all BGW.RandomMaps.LabelledMobileAuxForwardFaces
import all BGW.RandomMaps.LabelledMobileAuxGeometry
import all BGW.RandomMaps.LabelledMobileAuxInverseContour
import all BGW.RandomMaps.LabelledMobileAuxReconstruction
import all BGW.RandomMaps.LabelledMobile

/-!
# The correspondence between a mobile and its bipartite map
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps

namespace BrownianMap.TriCoding

noncomputable section

/-! ## The white contour -/

private theorem whiteContourLabel_eq_height (L : Mobile) (i : Fin (period L)) :
    whiteContourLabel L i = height L i.1 := by
  rw [height, white_of_lt L (show i.1 < L.tree.size by have := i.2; unfold period at this; omega),
    ← bdgjs_whiteContour_projection]
  rfl

/-- Along the white contour, read cyclically, the height drops by at most one at each step. -/
theorem height_cyclic_step (L : Mobile) (i : Fin (period L)) :
    height L i.1 - 1 ≤ height L ((i.1 + 1) % period L) := by
  have h := whiteContourLabel_cyclic_step L i
  rwa [whiteContourLabel_eq_height, whiteContourLabel_eq_height] at h

/-- Before the period, the height of the white contour drops by at most one at each step. -/
theorem height_step (L : Mobile) {i : ℕ} (hi : i < period L) :
    height L i - 1 ≤ height L (i + 1) := by
  have h := height_cyclic_step L ⟨i, hi⟩
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hlt | heq
  · rwa [Nat.mod_eq_of_lt hlt] at h
  · rw [show i + 1 = period L from heq, height, height, white_period]
    rwa [show i + 1 = period L from heq, Nat.mod_self] at h

/-! ## The descent test -/

/-- A dart is descending exactly when the distance to the marked point is one larger at its origin
than at its end. This is the descent test of `bgw`, stated without its private names. -/
theorem desc_iff_radial_eq_succ {m : ℕ} (B : Bip m) (d : Dart m) :
    (radial B (src B d) : ℤ) = radial B (src B (B.rotation.edge d)) + 1 ↔ desc B d := by
  have h := mapDistance_step B d
  change (radial B (src B d) : ℤ) = radial B (src B (B.rotation.edge d)) + 1 ∨
    (radial B (src B (B.rotation.edge d)) : ℤ) = radial B (src B d) + 1 at h
  unfold desc
  omega

/-! ## The frame -/

/-- The face of every gap, on an arbitrary raw representative of the image. -/
private theorem face_eq_iff_parent {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) (ε : Bool)
    (R : RawOrientedPointedMap (n - 1))
    (hR : OrientedRootedPointedBipartiteMap.ofRaw R = (bdgjsMap hn T ε).1) (i j : Fin (n - 1)) :
    orbit (facePerm R.rotation) (R.rotation.edge (bdgjsSourceDart R i)) =
        orbit (facePerm R.rotation) (R.rotation.edge (bdgjsSourceDart R j)) ↔
      (childAtDFS T i).1 = (childAtDFS T j).1 := by
  let S := bdgjsRawMap hn T ε
  have hSR : OrientedRootedPointedBipartiteMap.ofRaw S =
      OrientedRootedPointedBipartiteMap.ofRaw R := hR.symm
  obtain ⟨p, hα, hσ, hr, hp⟩ := OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mp hSR
  have he : (rawMobileData S).contourDarts.map p = (rawMobileData R).contourDarts := by
    have hc := (rawMobileDataAux_iso p hα hσ hp (n - 1) true true (rawRootSource S)).2
    rw [rawRootSource_iso p hα hσ hr hp] at hc
    exact hc
  have hs (i : Fin (n - 1)) : p (bdgjsSourceDart S i) = bdgjsSourceDart R i :=
    bdgjsSourceDart_map p he i
  have ht (i : Fin (n - 1)) : R.rotation.edge (bdgjsSourceDart R i) = p (targetDart i) := by
    rw [← hs, ← hα, rawContourSource_forward hn T ε]
    exact congrArg p (paired_source i)
  let F : OrbitClass (facePerm S.rotation) ≃ OrbitClass (facePerm R.rotation) :=
    orbitEquiv p (facePerm_congr p hα hσ)
  have hF (d) : orbit (facePerm R.rotation) (p d) = F (orbit (facePerm S.rotation) d) := rfl
  rw [ht, ht, hF, hF, F.injective.eq_iff]
  exact forwardFace_eq_iff_parent hn T ε i j

private theorem target_some (L : Mobile) (i j : Fin (L.tree.size - 1))
    (h : bdgjsSuccessor L i = some j) :
    IsCyclicTarget (white L) (period L) (fun u => L.label u.1) i (some (white L j)) := by
  have hN : 0 < L.tree.size - 1 := Nat.zero_lt_of_lt i.2
  have hl (k : Fin (L.tree.size - 1)) : whiteContourLabel L k = L.label (white L k).1 :=
    whiteContourLabel_eq_height L k
  unfold bdgjsSuccessor at h
  split_ifs at h with hmin
  obtain ⟨hj, s, hs, hsj, hb⟩ := List.find?_eq_some_iff_getElem.mp h
  have hj' := of_decide_eq_true hj
  have hsN : s < L.tree.size - 1 := by simpa [cyclicWhiteContour] using hs
  have hget (r : ℕ) (hr : r < (cyclicWhiteContour L i).length) :
      (cyclicWhiteContour L i)[r].1 = (i.1 + 1 + r) % (L.tree.size - 1) := by
    simp [cyclicWhiteContour]
  let f (k : ℕ) : ℤ := whiteContourLabel L ⟨(i.1 + k) % (L.tree.size - 1), Nat.mod_lt _ hN⟩
  have hf0 : f 0 = whiteContourLabel L i := by simp [f, Nat.mod_eq_of_lt i.2]
  have hf (k : ℕ) : f (k + 1) ≥ f k - 1 := by
    have h := whiteContourLabel_cyclic_step L ⟨(i.1 + k) % (L.tree.size - 1), Nat.mod_lt _ hN⟩
    simpa only [f, Nat.mod_add_mod, Nat.add_assoc] using h
  have hge (k : ℕ) (hk : k < s + 1) : f 0 ≤ f k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have h₁ := ih (by omega)
      have h₂ := hf k
      have hks : k < (cyclicWhiteContour L i).length := by omega
      have h₃ := hb k (by omega)
      have he : whiteContourLabel L (cyclicWhiteContour L i)[k] = f (k + 1) := by
        congr 1
        apply Fin.ext
        rw [hget k hks]
        dsimp only
        congr 1
        omega
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, he] at h₃
      omega
  have hjv : j.1 = (i.1 + (s + 1)) % (L.tree.size - 1) := by
    rw [← hsj, hget s hs]
    congr 1
    omega
  refine ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by unfold period; omega⟩, ?_, ?_, ?_⟩
  · exact congrArg (white L) hjv.symm
  · dsimp only
    rw [← hl, ← hl]
    exact hj'
  · intro k hk
    have := hge k hk
    rw [hf0] at this
    dsimp only
    rw [← hl]
    exact this.trans_eq (hl ⟨(i.1 + k) % (L.tree.size - 1), Nat.mod_lt _ hN⟩)

private theorem target_none (L : Mobile) (i : Fin (L.tree.size - 1))
    (h : bdgjsSuccessor L i = none) :
    IsCyclicTarget (white L) (period L) (fun u => L.label u.1) i none := by
  intro u
  have h' := (bdgjsSuccessor_none_iff L i).mp h
  rw [bdgjs_whiteContour_projection] at h'
  dsimp only
  rw [white_of_lt L (by omega), h']
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨u.1, Finset.mem_univ _, rfl⟩)

/-- A bipartite map that is the image of a mobile comes with the full correspondence `Frame`:
vertices, descending darts, faces, root and distances. -/
theorem bgwFrame {m : ℕ} (B : Bip m) (L : Mobile) (h : 0 < period L) (b : Bool)
    (he : key B = image L h b) : Nonempty (Frame L b B) := by
  classical
  obtain ⟨hm, hB⟩ := Sigma.mk.inj_iff.mp he
  subst hm
  have hn : 2 ≤ L.tree.size := by unfold period at h; omega
  let T : LabelledMobileCell L.tree.size (L.tree.degreeCount 0) := ⟨L, rfl, rfl⟩
  have hR : OrientedRootedPointedBipartiteMap.ofRaw B = (bdgjsMap hn T b).1 := eq_of_heq hB
  obtain ⟨e, f, v, hface, hdeg, hdist, hedge, -, hroot⟩ := bdgjs_geometry hn T b B hR
  let V := (Equiv.optionSubtype B.point).symm v
  have hV (u : White L) : V.1 (some u) = (v u).1 := rfl
  let D : Fin (period L) ≃ {d // desc B d} :=
    (rawContourDescentEquiv B).trans (Equiv.subtypeEquivRight fun d =>
      decide_eq_true_iff.trans (desc_iff_radial_eq_succ B d))
  have hD (i : Fin (period L)) : (D i).1 = bdgjsSourceDart B i := rfl
  refine ⟨{ pos := h, vertex := V.1, point := V.2, dart := D, face := f, start := ?_, finish := ?_,
            root := ?_, levels := ⟨1 - minLabel L, ?_⟩, degrees := hdeg, incidence := ?_ }⟩
  · intro i
    have hi : i.1 < L.tree.size := by have := i.2; unfold period at this; omega
    rw [hD, hV, white_of_lt L hi]
    exact (hedge i).2.1
  · intro i
    have ht := (hedge i).2.2
    split at ht
    · rename_i j hs
      have hx : V.1.symm (src B (B.rotation.edge (D i).1)) = some (white L j) := by
        rw [white_of_lt L (show j.1 < L.tree.size from by
          have := j.2; dsimp only [T] at this; omega)]
        exact V.1.symm_apply_eq.mpr ht
      rw [hx]
      exact target_some L i j hs
    · rename_i hs
      have hx : V.1.symm (src B (B.rotation.edge (D i).1)) = none :=
        V.1.symm_apply_eq.mpr (ht.trans V.2.symm)
      rw [hx]
      exact target_none L i hs
  · have hr := (hroot h).1
    cases b
    · have hr' : B.rootDart = B.rotation.edge (D ⟨0, h⟩).1 := hr
      exact ((congrArg B.rotation.edge hr').trans (B.rotation.edge_involutive _)).symm
    · exact hr.symm
  · intro u
    have hu : shiftedLabel L u.1 = (radial B (V.1 (some u)) : ℤ) := hdist u
    rw [← hu, shiftedLabel_eq]
    ring
  · intro i a
    have hc : (⟨(L.tree.dfsEquiv.symm a.1).1 % (L.tree.size - 1), Nat.mod_lt _ (by omega)⟩ :
        Fin (L.tree.size - 1)) = firstChildCorner T a :=
      Fin.ext (Nat.mod_eq_of_lt (firstChildCorner T a).2)
    have ha : f a = orbit (facePerm B.rotation)
        (B.rotation.edge (bdgjsSourceDart B (firstChildCorner T a))) :=
      (hface a).trans (congrArg (fun j => orbit (facePerm B.rotation)
        (B.rotation.edge (bdgjsSourceDart B j))) hc)
    have hq : (rightFace B (D i).1 = f a) = (orbit (facePerm B.rotation)
        (B.rotation.edge (bdgjsSourceDart B i)) = orbit (facePerm B.rotation)
        (B.rotation.edge (bdgjsSourceDart B (firstChildCorner T a)))) :=
      congrArg (fun x => rightFace B (D i).1 = x) ha
    refine (Iff.of_eq hq).trans ((face_eq_iff_parent hn T b B hR i _).trans ?_)
    rw [childAtDFS_first]
    constructor
    · intro hh
      exact congrArg (fun u : InternalVertex L.tree => u.1.1) hh
    · intro hh
      exact Subtype.ext (Subtype.ext hh)

end

end BrownianMap.TriCoding
