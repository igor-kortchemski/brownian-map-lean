/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.CodeDefs
import all BGW.RandomMaps.LabelledMobileAuxBase

/-!
# From codes to uniform triangulations: definitions
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

/-- The properties of the coding of pointed triangulations with `n + 3` vertices that are used. -/
structure TriangulationCoding (n : ℕ) where
  /-- The pointed map given by a decorated tree and a sign. -/
  map : DecoratedTree (n + 2) × Bool → RawPointedPlanarMap (3 * (n + 3 - 2))
  /-- The vertices of the map: the distinguished one, and those of the tree. -/
  vertex : ∀ c, Option c.1.tree.Vertex ≃ OrbitClass (map c).rotation.vertex
  isTriangulated : ∀ c, IsTriangulated (map c).rotation
  rootNotFlat : ∀ c, (map c).RootNotFlat
  injective : ∀ c c', (map c).Iso (map c') → c = c'
  surjective : ∀ R : RawPointedPlanarMap (3 * (n + 3 - 2)), IsTriangulated R.rotation →
    R.RootNotFlat → ∃ c, (map c).Iso R
  nonFlatEdges_eq : ∀ c, (map c).nonFlatEdges = n + 1 + c.1.groupCount
  vertex_none : ∀ c, vertex c none = (map c).point
  dist_point : ∀ c u w, (∀ x, c.1.label w ≤ c.1.label x) →
    ((planarGraph (map c).rotation).dist (vertex c (some u)) (vertex c none) : ℤ) =
      c.1.label u - c.1.label w + 1
  dist_le : ∀ c (i j : ℕ) (m : ℤ), i ≤ j → j ≤ 2 * (n + 1) →
    ((∀ k, i ≤ k → k ≤ j → m ≤ c.1.cornerLabel k) ∨
      ∀ k ≤ 2 * (n + 1), k ≤ i ∨ j ≤ k → m ≤ c.1.cornerLabel k) →
    ((planarGraph (map c).rotation).dist (vertex c (some (c.1.corner i)))
      (vertex c (some (c.1.corner j))) : ℤ) ≤
        c.1.cornerLabel i + c.1.cornerLabel j - 2 * m + 2 * maxOutdegree c.1.tree + 10

/-- A function of a pointed map that depends neither on the names of the darts nor on the root. -/
structure IsMapInvariant {m : ℕ} (F : RawPointedPlanarMap m → ℝ) : Prop where
  iso : ∀ R S, R.Iso S → F R = F S
  root : ∀ (R : RawPointedPlanarMap m) (d : Fin (2 * m)), F { R with rootDart := d } = F R

/-- The mean of a function of a pointed map, for a uniform distinguished vertex. -/
noncomputable def pointedMean {m : ℕ} (F : RawPointedPlanarMap m → ℝ) (R : RawBoundaryMap m) : ℝ :=
  ∫ v : PlanarVertex R.rotation, F { toRawBoundaryMap := R, point := v.vertex }
    ∂(uniformLaw (PlanarVertex R.rotation) : Measure (PlanarVertex R.rotation))

/-- The mean of a function of a pointed map, for a uniform rooted triangulation with `n + 3`
vertices and a uniform vertex. -/
noncomputable def triangulationMean (n : ℕ) (F : RawPointedPlanarMap (3 * (n + 3 - 2)) → ℝ) : ℝ :=
  ∫ M : RootedTriangulation (n + 3), pointedMean F M.1.out
    ∂(uniformLaw (RootedTriangulation (n + 3)) : Measure (RootedTriangulation (n + 3)))

/-- The inverse of the number of non-flat edges. -/
noncomputable def DecoratedTree.rootWeight {n : ℕ} (T : DecoratedTree (n + 2)) : ℝ :=
  ((n + 1 + T.groupCount : ℕ) : ℝ)⁻¹

/-- The mean of the inverse of the number of non-flat edges. -/
noncomputable def meanRootWeight (n : ℕ) : ℝ :=
  ∫ T : DecoratedTree (n + 2), T.rootWeight ∂(uniformLaw (DecoratedTree (n + 2)) : Measure _)

/-- There are finitely many planar rotation systems with `m` edges. -/
instance PlanarRotationSystem.instFinite (m : ℕ) : Finite (PlanarRotationSystem m) :=
  Finite.of_injective (fun R => (R.edge, R.vertex)) fun R S h => by
    cases R
    cases S
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl

/-- There are finitely many rooted maps with `m` edges. -/
instance RawBoundaryMap.instFinite (m : ℕ) : Finite (RawBoundaryMap m) :=
  Finite.of_injective (fun R => (R.rotation, R.rootDart)) fun R S h => by
    cases R
    cases S
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl

instance RawPointedPlanarMap.instFinite (m : ℕ) : Finite (RawPointedPlanarMap m) :=
  Finite.of_surjective
    (fun p : Σ R : RawBoundaryMap m, OrbitClass R.rotation.vertex =>
      ({ toRawBoundaryMap := p.1, point := p.2 } : RawPointedPlanarMap m))
    fun R => ⟨⟨R.toRawBoundaryMap, R.point⟩, rfl⟩

/-- The bound for the error in the transfer. -/
noncomputable def transferError (n : ℕ) : ℝ :=
  ∫ T : DecoratedTree (n + 2), |T.rootWeight / meanRootWeight n - 1|
    ∂(uniformLaw (DecoratedTree (n + 2)) : Measure _)

/-- The first coordinate of a uniform pair is uniform. -/
theorem uniformLaw_map_fst {α β : Type*} [Finite α] [Nonempty α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Finite β] [Nonempty β] [MeasurableSpace β]
    [DiscreteMeasurableSpace β] :
    (uniformLaw (α × β)).map Prod.fst = uniformLaw α := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf measurable_fst, lintegral_uniformLaw, lintegral_uniformLaw,
    Fintype.sum_prod_type, Fintype.card_prod]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, Nat.cast_mul, mul_comm (Fintype.card α : ℝ≥0∞)]
  exact ENNReal.mul_div_mul_left _ _ (by simp) (by simp)

/-- The weight of a decorated tree is positive. -/
theorem DecoratedTree.rootWeight_pos {n : ℕ} (T : DecoratedTree (n + 2)) : 0 < T.rootWeight := by
  unfold DecoratedTree.rootWeight
  positivity

/-- The mean weight is positive. -/
theorem meanRootWeight_pos (n : ℕ) : 0 < meanRootWeight n := by
  refine (integral_pos_iff_support_of_nonneg (fun T => T.rootWeight_pos.le) .of_finite).2 ?_
  have : (Function.support fun T : DecoratedTree (n + 2) => T.rootWeight) = Set.univ :=
    Set.eq_univ_of_forall fun T => T.rootWeight_pos.ne'
  rw [this, measure_univ]
  exact one_pos

end BrownianMap
