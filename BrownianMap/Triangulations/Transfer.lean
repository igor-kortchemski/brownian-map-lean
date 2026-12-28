/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.TransferMean
public import BrownianMap.Triangulations.TransferError
import BrownianMap.Triangulations.Coding
import BrownianMap.Triangulations.MaxOutdegree

/-!
# Transfer from codes to uniform triangulations
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

/-- The coding of pointed triangulations exists for every size. -/
theorem nonempty_triangulationCoding (n : ℕ) : Nonempty (TriangulationCoding n) := by
  obtain ⟨Φ, h₁, h₂, h₃, -, h₅⟩ := exists_triangulation_coding (n + 3) (by omega)
  choose v hv using fun c : DecoratedTree (n + 2) × Bool => (h₅ c.1 c.2).2
  exact ⟨{
    map := Φ
    vertex := v
    isTriangulated := fun c => (h₁ c).1
    rootNotFlat := fun c => (h₁ c).2
    injective := h₂
    surjective := h₃
    nonFlatEdges_eq := fun c => (h₅ c.1 c.2).1
    vertex_none := fun c => (hv c).1
    dist_point := fun c => (hv c).2.2.1
    dist_le := fun c i j m => (hv c).2.2.2 _ i j m (outdegree_le_maxOutdegree c.1.tree) }⟩

private lemma integral_uniformLaw_prod_fst {α β : Type*} [Finite α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [Finite β] [Nonempty β] [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (f : α → ℝ) :
    ∫ c, f c.1 ∂(uniformLaw (α × β) : Measure (α × β)) = ∫ a, f a ∂(uniformLaw α : Measure α) := by
  have h : (uniformLaw α : Measure α) = (uniformLaw (α × β) : Measure (α × β)).map Prod.fst := by
    rw [← ProbabilityMeasure.toMeasure_map, uniformLaw_map_fst]
  rw [h, integral_map measurable_fst.aemeasurable .of_discrete]

/-- **Transfer.** The mean of a bounded function that does not depend on the root is almost the
same for a uniform triangulation with a uniform vertex and for a uniform code. The error is
uniform over the functions bounded by a given `B`. -/
theorem TriangulationCoding.abs_triangulationMean_sub_le {n : ℕ} (Φ : TriangulationCoding n)
    {F : RawPointedPlanarMap (3 * (n + 3 - 2)) → ℝ} (hF : IsMapInvariant F) {B : ℝ}
    (hB : ∀ R, |F R| ≤ B) :
    |triangulationMean n F - ∫ c, F (Φ.map c) ∂(uniformLaw (DecoratedTree (n + 2) × Bool) :
      Measure (DecoratedTree (n + 2) × Bool))| ≤ B * transferError n := by
  have hW := meanRootWeight_pos n
  have h₁ : triangulationMean n F = ∫ c, F (Φ.map c) * (c.1.rootWeight / meanRootWeight n)
      ∂(uniformLaw (DecoratedTree (n + 2) × Bool) : Measure (DecoratedTree (n + 2) × Bool)) := by
    rw [eq_comm]
    simp_rw [← mul_div_assoc]
    rw [integral_div, ← Φ.triangulationMean_mul hF, mul_div_assoc, div_self hW.ne', mul_one]
  have h₂ : transferError n = ∫ c : DecoratedTree (n + 2) × Bool,
      |c.1.rootWeight / meanRootWeight n - 1| ∂(uniformLaw (DecoratedTree (n + 2) × Bool) :
        Measure (DecoratedTree (n + 2) × Bool)) :=
    (integral_uniformLaw_prod_fst (β := Bool)
      fun T : DecoratedTree (n + 2) => |T.rootWeight / meanRootWeight n - 1|).symm
  rw [h₁, h₂, ← integral_sub .of_finite .of_finite, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono .of_finite .of_finite fun c => ?_)
  change |F (Φ.map c) * (c.1.rootWeight / meanRootWeight n) - F (Φ.map c)| ≤ _
  rw [← mul_sub_one, abs_mul]
  exact mul_le_mul_of_nonneg_right (hB _) (abs_nonneg _)

end BrownianMap
