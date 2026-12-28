/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.Basic
public import BrownianMap.Triangulations.DecoratedTree
import BrownianMap.Triangulations.CodingFrame
import BrownianMap.Triangulations.CodingIndex
import BrownianMap.Triangulations.CompileMobile
import BrownianMap.Triangulations.ContourBound
import BrownianMap.Triangulations.Erase
import BrownianMap.Triangulations.Marking
import BrownianMap.Triangulations.ParseMobile
import BrownianMap.Triangulations.Readout
import BrownianMap.Triangulations.SplitIso
import BrownianMap.Triangulations.SplitMetric
import BrownianMap.Triangulations.Subdivide
import BrownianMap.Triangulations.SyntaxEquiv
import BrownianMap.Triangulations.TraceOfStem
import BrownianMap.Triangulations.WhiteBounds

/-!
# Proof of the coding of pointed triangulations

A decorated tree is a syntax tree, a syntax tree gives a mobile, and `bgw` gives the bipartite map
of the mobile. Erasing the midpoints gives the triangulation.
-/

public section

open BGW BGW.PlaneTree BGW.RandomMaps

namespace BrownianMap

namespace TriCoding

noncomputable section

private theorem period_pos {n : ℕ} (hn : 3 ≤ n) {L : Mobile} {P : White L → Prop}
    (h : Profile (n - 1) L P) : 0 < period L := by
  let f : {u // ¬ P u} → Fin L.tree.size := fun u => L.tree.dfsEquiv.symm u.1.1
  have hf : Function.Injective f := fun _ _ he =>
    Subtype.ext (Subtype.ext (L.tree.dfsEquiv.symm.injective he))
  have hc := Nat.card_le_card_of_injective f hf
  rw [h.originals, Nat.card_fin] at hc
  unfold period
  omega

private theorem uniqueMark {n m : ℕ} (hn : 3 ≤ n) {B : Bip m} {M : BV B → Prop}
    (hM : Good n B M) : ∀ M', Good n B M' → M = M' := by
  obtain ⟨L, h, b, he⟩ := bgwIndex.1 m B
  obtain ⟨F⟩ := bgwFrame B L h b he
  intro M' hM'
  have p := (marking hn F M hM.point).mp hM
  have q := (marking hn F M' hM'.point).mp hM'
  have e := (parseMobile L _ p).1 _ q
  funext x
  obtain ⟨_ | u, rfl⟩ := F.vertex.surjective x
  · rw [F.point]
    exact propext (iff_of_false hM.point hM'.point)
  · exact congrFun e u

private def Presents {n : ℕ} (R : Tri n) (k : Key) : Prop :=
  Valid R ∧ ∃ (m : ℕ) (B : Bip m) (M : BV B → Prop),
    Good n B M ∧ Nonempty (Split R B M) ∧ key B = k

private theorem presents_iff {n : ℕ} (hn : 3 ≤ n) {R S : Tri n} {k k' : Key}
    (p : Presents (n := n) R k) (q : Presents (n := n) S k') : R.Iso S ↔ k = k' := by
  obtain ⟨_, _, B, M, hM, ⟨s⟩, rfl⟩ := p
  obtain ⟨_, _, C, U, hU, ⟨t⟩, rfl⟩ := q
  exact splitIso hM hU s t (splitMetric s (.inr hM)).test (splitMetric t (.inr hU)).test
    (uniqueMark hn hM)

private theorem realize {n : ℕ} (hn : 3 ≤ n) (L : Mobile) (h : 0 < period L)
    (hp : ∃ P, Profile (n - 1) L P) :
    ∃ R : Tri n, ∀ b, Presents (n := n) (oriented R b) (image L h b) := by
  obtain ⟨P, hP⟩ := hp
  obtain ⟨B, he⟩ := OrientedRootedPointedBipartiteMap.ofRaw_surjective (image L h true).2
  have hk : key B = image L h true := congrArg (Sigma.mk (image L h true).1) he
  obtain ⟨F⟩ := bgwFrame B L h true hk
  let M : BV B → Prop := fun v => ∃ u, F.vertex (some u) = v ∧ P u
  have hpt : ¬ M B.point := by
    rintro ⟨u, hu, _⟩
    cases F.vertex.injective (hu.trans F.point.symm)
  have hM : Good n B M := by
    apply (marking hn F M hpt).mpr
    have e : (fun u => M (F.vertex (some u))) = P := by
      funext u
      apply propext
      constructor
      · rintro ⟨w, hw, hPw⟩
        exact (Option.some.inj (F.vertex.injective hw)) ▸ hPw
      · exact fun hu => ⟨u, rfl, hu⟩
    rwa [e]
  obtain ⟨R, hv, s, hv', M', hM', s'⟩ := erase hn B M hM
  refine ⟨R, ?_⟩
  intro b
  cases b
  · exact ⟨hv', _, B.reverse, M', hM', s', bgwIndex.2.2 _ B L h hk⟩
  · exact ⟨hv, _, B, M, hM, s, hk⟩

end
end TriCoding

open TriCoding

/-- The statement of `exists_triangulation_coding`. -/
theorem exists_triangulation_coding_proof :
    ∀ n : ℕ, 3 ≤ n → ∃ Φ : DecoratedTree (n - 1) × Bool → RawPointedPlanarMap (3 * (n - 2)),
      (∀ c, IsTriangulated (Φ c).rotation ∧ (Φ c).RootNotFlat) ∧
      (∀ c c', (Φ c).Iso (Φ c') → c = c') ∧
      (∀ R : RawPointedPlanarMap (3 * (n - 2)), IsTriangulated R.rotation → R.RootNotFlat →
        ∃ c, (Φ c).Iso R) ∧
      (∀ T, Φ (T, false) = { Φ (T, true) with
        rootDart := (Φ (T, true)).rotation.edge (Φ (T, true)).rootDart }) ∧
      ∀ (T : DecoratedTree (n - 1)) (b : Bool),
        (Φ (T, b)).nonFlatEdges = n - 2 + T.groupCount ∧
        ∃ v : Option T.tree.Vertex ≃ OrbitClass (Φ (T, b)).rotation.vertex,
          v none = (Φ (T, b)).point ∧
          (let d := if b then (Φ (T, b)).rootDart else (Φ (T, b)).rotation.edge (Φ (T, b)).rootDart;
            orbit (Φ (T, b)).rotation.vertex d = v (some ⟨[], isVertex_nil T.tree⟩) ∧
              (planarGraph (Φ (T, b)).rotation).dist
                  (orbit (Φ (T, b)).rotation.vertex ((Φ (T, b)).rotation.edge d)) (v none) <
                (planarGraph (Φ (T, b)).rotation).dist
                  (orbit (Φ (T, b)).rotation.vertex d) (v none)) ∧
          (∀ u w, (∀ x, T.label w ≤ T.label x) →
            ((planarGraph (Φ (T, b)).rotation).dist (v (some u)) (v none) : ℤ) =
              T.label u - T.label w + 1) ∧
          ∀ (K i j : ℕ) (m : ℤ), (∀ u : T.tree.Vertex, outdegree u ≤ K) →
            i ≤ j → j ≤ 2 * (n - 2) →
            ((∀ k, i ≤ k → k ≤ j → m ≤ T.label (T.corner k)) ∨
              ∀ k ≤ 2 * (n - 2), k ≤ i ∨ j ≤ k → m ≤ T.label (T.corner k)) →
            ((planarGraph (Φ (T, b)).rotation).dist (v (some (T.corner i)))
              (v (some (T.corner j))) : ℤ) ≤
                T.label (T.corner i) + T.label (T.corner j) - 2 * m + 2 * K + 10 := by
  intro n hn
  obtain ⟨e, he⟩ := plainEquiv (n - 1)
  choose L hL using fun T => (compileStem (e T)).exists
  let pos := fun T => period_pos hn (hL T).2.choose_spec
  choose R hR using fun T => realize hn (L T) (pos T) (hL T).2
  refine ⟨fun c => oriented (R c.1) c.2, fun c => (hR c.1 c.2).1, ?_, ?_, fun _ => rfl, ?_⟩
  · rintro ⟨T, b⟩ ⟨U, c⟩ hiso
    have hk := (presents_iff hn (hR T b) (hR U c)).mp hiso
    obtain ⟨hl, rfl⟩ := bgwIndex.2.1 _ _ _ _ _ _ hk
    obtain ⟨P, hp⟩ := (hL T).2
    have htu : e T = e U := (parseMobile _ _ hp).2.unique (hL T).1
      (by rw [hl]; exact (hL U).1)
    exact Prod.ext (e.injective htu) rfl
  · intro S hs hr
    obtain ⟨m, B, M, hM, s⟩ := subdivide hn S ⟨hs, hr⟩
    obtain ⟨A, h, b, hk⟩ := bgwIndex.1 m B
    obtain ⟨F⟩ := bgwFrame B A h b hk
    have p := (marking hn F M hM.point).mp hM
    obtain ⟨a, ha, _⟩ := (parseMobile A _ p).2
    let T := e.symm a
    have heT : e T = a := e.apply_symm_apply a
    have hl : L T = A := (compileStem (e T)).unique (hL T)
      ⟨by rw [heT]; exact ha, _, p⟩
    have ps : Presents (n := n) S (image A h b) := ⟨⟨hs, hr⟩, m, B, M, hM, s, hk⟩
    refine ⟨(T, b), (presents_iff hn (hR T b) ps).mpr ?_⟩
    subst A
    rfl
  · intro T b
    obtain ⟨_, m, B, M, hM, ⟨s⟩, hk⟩ := hR T b
    obtain ⟨F⟩ := bgwFrame B (L T) (pos T) b hk
    have p := (marking hn F M hM.point).mp hM
    obtain ⟨t⟩ := traceOfStem T (e T) (he T) (L T) _ (hL T).1 p
    exact readout F hM s t (splitMetric s (.inr hM)) (transfer F t (whiteBounds F))

end BrownianMap
