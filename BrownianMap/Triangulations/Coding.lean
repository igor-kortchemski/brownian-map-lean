/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.Basic
public import BrownianMap.Triangulations.DecoratedTree
import BrownianMap.Triangulations.CodingProof

/-!
# The coding of pointed triangulations by decorated trees
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open scoped unitInterval

namespace BrownianMap

/-- **Coding of pointed triangulations.** For `n ≥ 3`, decorated trees with `n - 1` vertices and a
sign code the rooted pointed triangulations with `n` vertices whose root edge is not flat: every
such map is coded, two codes give isomorphic maps only if they are equal, and the vertices other
than the distinguished one correspond to those of the tree. The number of non-flat edges is `n - 2`
plus the number of groups. The root edge joins the root of the tree to a vertex closer to the
distinguished one, and the sign gives its orientation. The distance to the distinguished
vertex is the label minus the least label plus one, and the distance between two corners has the
usual upper bound on each of the two arcs, up to a term that depends on the largest number of
children `K` only. -/
theorem exists_triangulation_coding :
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
  exact exists_triangulation_coding_proof

end BrownianMap
