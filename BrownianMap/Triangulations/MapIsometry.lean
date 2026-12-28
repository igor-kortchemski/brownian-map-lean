/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.TwoPointDefs
public import BrownianMap.Triangulations.OrbitTransport

/-!
# Isomorphisms of pointed maps are isometries

A renaming of the darts that preserves a pointed planar map induces a bijection between the
vertices, which preserves the graph distance and the distinguished vertex.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

/-- An isomorphism of pointed maps is an isometry that respects the distinguished vertices. -/
theorem RawPointedPlanarMap.Iso.exists_isometryEquiv {m : ℕ} {R S : RawPointedPlanarMap m}
    (h : R.Iso S) : ∃ e : PlanarVertex R.rotation ≃ᵢ PlanarVertex S.rotation,
      e ⟨R.point⟩ = ⟨S.point⟩ := by
  obtain ⟨e, hedge, hvertex, -, hpoint⟩ := h
  let E : OrbitClass R.rotation.vertex ≃ OrbitClass S.rotation.vertex :=
    orbitEquivOfConj e hvertex
  have hE : ∀ d, E (orbit R.rotation.vertex d) = orbit S.rotation.vertex (e d) := fun _ => rfl
  have hEpoint : E R.point = S.point := by
    obtain ⟨d, hd⟩ : ∃ d, orbit R.rotation.vertex d = R.point := Quotient.exists_rep R.point
    rw [← hd, hE]
    exact (hpoint d).1 hd
  exact ⟨{
    toFun := fun v => ⟨E v.vertex⟩
    invFun := fun v => ⟨E.symm v.vertex⟩
    left_inv := fun v => PlanarVertex.ext (E.symm_apply_apply _)
    right_inv := fun v => PlanarVertex.ext (E.apply_symm_apply _)
    isometry_toFun := Isometry.of_dist_eq fun u v => congrArg (Nat.cast (R := ℝ))
      (dist_planarGraph_of_conj e hedge hvertex u.vertex v.vertex) },
    PlanarVertex.ext hEpoint⟩

end BrownianMap
