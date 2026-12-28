/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.CodingDefs
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobile

/-!
# The signed bijection between mobiles and pointed bipartite maps, for all sizes
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps

namespace BrownianMap.TriCoding

noncomputable section

private theorem cell_surj {n K : ℕ} (hn : 2 ≤ n) (M : OrientedPointedMapCell n K) :
    ∃ L h b, (⟨n - 1, M.1⟩ : Key) = image L h b := by
  obtain ⟨⟨⟨L, rfl, rfl⟩, b⟩, rfl⟩ := (bdgjs_orientedEquiv hn).surjective M
  exact ⟨L, by unfold period; omega, b, rfl⟩

private theorem cell_inj {n K n' K' : ℕ} (hn : 2 ≤ n) (hn' : 2 ≤ n') (T : LabelledMobileCell n K)
    (T' : LabelledMobileCell n' K') (b b' : Bool)
    (h : (⟨n - 1, (bdgjsMap hn T b).1⟩ : Key) = ⟨n' - 1, (bdgjsMap hn' T' b').1⟩) :
    T.1 = T'.1 ∧ b = b' := by
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.mp h
  obtain rfl : n = n' := by omega
  have h₃ := eq_of_heq h₂
  obtain rfl : K = K' := by
    have h₄ := (bdgjsMap hn T b).2
    rw [h₃, (bdgjsMap hn' T' b').2] at h₄
    omega
  have h₅ := (bdgjs_orientedEquiv hn).injective (Subtype.ext h₃ : bdgjs_orientedEquiv hn (T, b) =
    bdgjs_orientedEquiv hn (T', b'))
  exact ⟨congrArg (fun x => x.1.1) h₅, congrArg Prod.snd h₅⟩

/-- The bijection of `bgw` between mobiles with a sign and rooted pointed bipartite maps, for all
sizes together: it is surjective, it is injective, and the sign reverses the root edge. -/
theorem bgwIndex :
    (∀ m (B : Bip m), ∃ L h b, key B = image L h b) ∧
    (∀ L h L' h' b b', image L h b = image L' h' b' → L = L' ∧ b = b') ∧
    (∀ m (B : Bip m) L h, key B = image L h true → key B.reverse = image L h false) := by
  refine ⟨fun m B => ?_, fun L h L' h' b b' he => ?_, fun m B L h he => ?_⟩
  · have hm : 0 < m := by have := B.rootDart.2; omega
    have hv : 0 < Nat.card (OrbitClass B.rotation.vertex) := by
      have : Nonempty (OrbitClass B.rotation.vertex) := ⟨B.point⟩
      exact Nat.card_pos
    exact cell_surj (n := m + 1) (K := Nat.card (OrbitClass B.rotation.vertex) - 1) (by omega)
      ⟨OrientedRootedPointedBipartiteMap.ofRaw B, by
        change Nat.card (OrbitClass B.rotation.vertex) = _
        omega⟩
  · exact cell_inj _ _ ⟨L, rfl, rfl⟩ ⟨L', rfl, rfl⟩ b b' he
  · have hn : 2 ≤ L.tree.size := by unfold period at h; omega
    have hr := bdgjsMap_not hn (⟨L, rfl, rfl⟩ : LabelledMobileCell L.tree.size _) true
    have hg := congrArg (fun k : Key => (⟨k.1, reverseRootOrientation k.2⟩ : Key)) he
    exact hg.trans (congrArg (Sigma.mk (L.tree.size - 1)) hr.symm)

end

end BrownianMap.TriCoding
