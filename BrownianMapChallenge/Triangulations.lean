/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Excerpts on Brownian motion: copyright (c) 2023, 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski; for the excerpts, Rémy Degenne and Peter Pfaffelhuber
-/
module

public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Statement-only Challenge for uniform triangulations

This file restates, using only Mathlib, two theorems of the library `BrownianMap` on uniform rooted
triangulations of the sphere, with loops and multiple edges, together with every definition outside
Mathlib that their statements reach:

* `BrownianMap.uniformTriangulation_tendsto_ghp`: with rescaled graph distances and the uniform
  probability measure on their vertices, they converge in law to the Brownian map (also called the
  Brownian sphere) for the Gromov–Hausdorff–Prokhorov topology;
* `BrownianMap.uniformTriangulation_exists_forall_ball_card_ge`: for all `ε, η > 0` there is `δ > 0`
  such that, for every number `n ≥ 3` of vertices, with probability at least `1 - η` all closed
  balls of radius `ε n^{1/4}` have at least `δ n` vertices.

Sources. The first theorem is Le Gall, *Uniqueness and universality of the Brownian map*
(arXiv:1105.4842), Theorem 1.1 for triangulations, which is stated for the Gromov–Hausdorff topology
and counts faces: there are `2 (n - 2)` of them, and the scale `6^{1/4} (2 (n - 2))^{-1/4}` is
equivalent to `(3 / n)^{1/4}`. The Gromov–Hausdorff–Prokhorov form is (39) of Bertoin, Curien and
Kortchemski, *Random planar maps and growth-fragmentations* (arXiv:1507.02265). The second theorem
is Proposition 23 of the latter.

The proofs of these theorems, and of the facts used inside the definitions, are deliberate holes
(`sorry`). `BrownianMapSolution.Triangulations` proves them and does not import this file. The names
ending in `._proof_1` and the like are those that Lean generates in the library for proofs inside
definitions. The convergence of uniform quadrangulations is in `BrownianMapChallenge`.
-/

@[expose] public section
set_option autoImplicit false
set_option linter.auxLemma false
open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory
variable {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ J : Finset ι, Measure (Π j : J, α j)}

section CompletelyPseudoMetrizable
variable [∀ i, TopologicalSpace (α i)] [∀ i, SecondCountableTopology (α i)]
  [∀ i, TopologicalSpace.IsCompletelyPseudoMetrizableSpace (α i)] [∀ i, BorelSpace (α i)]
  [∀ I, IsFiniteMeasure (P I)]
/-- The content `projectiveFamilyContent hP` is σ-subadditive. -/
theorem isSigmaSubadditive_projectiveFamilyContent (hP : IsProjectiveMeasureFamily P) :
    (projectiveFamilyContent hP).IsSigmaSubadditive := sorry -- construction hole
/-- The projective limit of a projective family of finite measures on products of second-countable
completely pseudo-metrizable spaces. -/
noncomputable def projectiveLimit (P : ∀ J : Finset ι, Measure (Π j : J, α j))
    [∀ i, IsFiniteMeasure (P i)] (hP : IsProjectiveMeasureFamily P) : Measure (Π i, α i) :=
  (projectiveFamilyContent hP).measure isSetSemiring_measurableCylinders
    generateFrom_measurableCylinders.symm.le (isSigmaSubadditive_projectiveFamilyContent hP)
end CompletelyPseudoMetrizable
end MeasureTheory

namespace ProbabilityTheory
variable {T : Type*} {Ω : Type*} {E : Type*} {mΩ : MeasurableSpace Ω}
  {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
/-- If `X` is a pre-Brownian process then there exists a modification of `X` which is measurable
and locally β-Hölder for `0 < β < 1/2` (and thus continuous). -/
theorem IsPreBrownianReal.exists_continuous_modification (h : IsPreBrownianReal X P) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ (∀ t, Y t =ᵐ[P] X t)
      ∧ ∀ ω t (β : ℝ≥0) (_ : 0 < β) (_ : β < ⨆ n, (((n + 2 : ℕ) : ℝ) - 1) / (2 * (n + 2 : ℕ))),
        ∃ U ∈ 𝓝 t, ∃ C, HolderOnWith C β (Y · ω) U := sorry -- construction hole
/-- If `h : IsPreBrownianReal X P`, then `h.mk X` is a continuous modification of `X`. -/
protected noncomputable def IsPreBrownianReal.mk (X) (h : IsPreBrownianReal X P) : ℝ≥0 → Ω → ℝ :=
  h.exists_continuous_modification.choose
/-- The covariance matrix of the finite-dimensional distributions of Brownian motion. -/
def brownianCovMatrix (I : Finset ℝ≥0) : Matrix I I ℝ := Matrix.of fun s t ↦ min s.1 t.1
theorem gaussianProjectiveFamily._proof_1 : (1 + 1).AtLeastTwo := sorry -- construction hole

section
attribute [local instance high] gaussianProjectiveFamily._proof_1
/-- The centred Gaussian measure on `I → ℝ` with covariance matrix `min s t`. -/
noncomputable
def gaussianProjectiveFamily (I : Finset ℝ≥0) : Measure (I → ℝ) :=
  multivariateGaussian 0 (brownianCovMatrix I) |>.map (MeasurableEquiv.toLp 2 (I → ℝ)).symm
end

/-- The Brownian covariance family is a projective family of measures. -/
theorem isProjectiveMeasureFamily_gaussianProjectiveFamily :
  IsProjectiveMeasureFamily (α := fun _ ↦ ℝ) gaussianProjectiveFamily := sorry -- construction hole
theorem gaussianLimit._proof_1 :
    ∀ (i : ℝ≥0), TopologicalSpace.IsCompletelyPseudoMetrizableSpace ℝ := sorry -- construction hole
theorem gaussianLimit._proof_2 : ∀ (i : Finset ℝ≥0),
  MeasureTheory.IsFiniteMeasure (gaussianProjectiveFamily i) := sorry -- construction hole
/-- The projective limit of the Brownian covariance family, a measure on paths `ℝ≥0 → ℝ`. -/
noncomputable
def gaussianLimit : Measure (ℝ≥0 → ℝ) :=
  @projectiveLimit ℝ≥0 (fun _ : ℝ≥0 => ℝ)
    (fun _ : ℝ≥0 => Real.measurableSpace)
    (fun _ : ℝ≥0 =>
    @UniformSpace.toTopologicalSpace ℝ (@PseudoMetricSpace.toUniformSpace ℝ Real.pseudoMetricSpace))
    (fun _ : ℝ≥0 => instSecondCountableTopologyReal)
    gaussianLimit._proof_1
    (fun _ : ℝ≥0 => Real.borelSpace)
    gaussianProjectiveFamily
    gaussianLimit._proof_2
    isProjectiveMeasureFamily_gaussianProjectiveFamily
/-- Evaluation of a path at a nonnegative time, the pre-Brownian process. -/
def preBrownian : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦ ω t
/-- The evaluation process is pre-Brownian under the Gaussian limit measure. -/
theorem isPreBrownianReal_preBrownian :
  IsPreBrownianReal preBrownian gaussianLimit := sorry -- construction hole
/-- A continuous modification of `preBrownian` under `gaussianLimit`. -/
noncomputable
def brownian : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := isPreBrownianReal_preBrownian.mk
end ProbabilityTheory

open Set

namespace BGW.ContinuumTrees.Coding
/-- The minimum of the coding function on the unordered closed interval between two times. -/
noncomputable def intervalMin (g : C(unitInterval, ℝ)) (s t : unitInterval) : ℝ :=
  sInf (g '' Set.uIcc s t)
theorem codingDist._proof_1 : (1 + 1).AtLeastTwo := sorry -- construction hole

section
attribute [local instance high] codingDist._proof_1
/-- The real-valued pseudodistance coded by `g`. -/
noncomputable def codingDist (g : C(unitInterval, ℝ)) (s t : unitInterval) : ℝ :=
  g s + g t - 2 * intervalMin g s t
end
end BGW.ContinuumTrees.Coding


open MeasureTheory ProbabilityTheory

namespace BGW.ContinuumTrees.BrownianBridge
/-- A unit-interval time viewed as a nonnegative real Brownian time. -/
def time (t : unitInterval) : ℝ≥0 := ⟨(t : ℝ), unitInterval.nonneg t⟩
theorem path._proof_1 (ω : ℝ≥0 → ℝ) :
    Continuous fun t =>
      brownian (time t) ω - brownian 0 ω -
        (t : ℝ) * (brownian 1 ω - brownian 0 ω) := sorry -- construction hole
/-- The Brownian bridge `t ↦ B_t - B_0 - t (B_1 - B_0)` on `[0, 1]`, built from the Brownian
motion `B`. -/
noncomputable def path (ω : ℝ≥0 → ℝ) : C(unitInterval, ℝ) where
  toFun t := brownian (time t) ω - brownian 0 ω -
    (t : ℝ) * (brownian 1 ω - brownian 0 ω)
  continuous_toFun := path._proof_1 ω
theorem law._proof_1 :
  MeasureTheory.IsProbabilityMeasure (Measure.map path gaussianLimit) := sorry -- construction hole
/-- The law of the standard Brownian bridge on `[0, 1]`. -/
noncomputable def law : ProbabilityMeasure C(unitInterval, ℝ) :=
  ⟨Measure.map path gaussianLimit, law._proof_1⟩
end BGW.ContinuumTrees.BrownianBridge

namespace BGW.ContinuumTrees.StandardBrownianExcursion
theorem radialPath._proof_1 (b : Fin 3 → C(unitInterval, ℝ)) : Continuous fun t =>
  Real.sqrt ((b 0 t) ^ 2 + (b 1 t) ^ 2 + (b 2 t) ^ 2) := sorry -- construction hole
theorem radialPath._proof_2 :
  @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (2 + 1) := sorry -- construction hole

section
attribute [local instance high] radialPath._proof_2
/-- The continuous path of Euclidean radii of three real paths. -/
noncomputable def radialPath (b : Fin 3 → C(unitInterval, ℝ)) : C(unitInterval, ℝ) where
  toFun t := Real.sqrt ((b 0 t) ^ 2 + (b 1 t) ^ 2 + (b 2 t) ^ 2)
  continuous_toFun := radialPath._proof_1 b
end

theorem law._proof_1 : MeasureTheory.IsProbabilityMeasure (Measure.pi fun _ : Fin 3 =>
  (BrownianBridge.law : Measure C(unitInterval, ℝ))) := sorry -- construction hole
/-- The law of the normalised Brownian excursion, of duration one: the Euclidean norm of three
independent standard Brownian bridges (the BES(3) bridge from zero to zero). -/
noncomputable def law : ProbabilityMeasure C(unitInterval, ℝ) :=
  let bridges : ProbabilityMeasure (Fin 3 → C(unitInterval, ℝ)) :=
    ⟨Measure.pi (fun _ : Fin 3 => (BrownianBridge.law : Measure C(unitInterval, ℝ))),
      law._proof_1⟩
  bridges.map radialPath
end BGW.ContinuumTrees.StandardBrownianExcursion

open Finset
open scoped unitInterval

namespace BrownianMap
theorem uniformLaw._proof_2 (α : Type*) [Finite α] [Nonempty α] [MeasurableSpace α] :
    IsProbabilityMeasure
      (Measure.uniformOfFinset (@Finset.univ α (Fintype.ofFinite α))) := sorry -- construction hole
open MeasureTheory in
/-- The uniform probability measure on a finite nonempty type. -/
noncomputable def uniformLaw (α : Type*) [Finite α] [Nonempty α] [MeasurableSpace α] :
    ProbabilityMeasure α :=
  ⟨Measure.uniformOfFinset (@Finset.univ α (Fintype.ofFinite α)), uniformLaw._proof_2 α⟩
open Set BGW.ContinuumTrees.Coding
theorem cyclicMin._proof_1 : Std.MinEqOr ℝ := sorry -- construction hole
theorem cyclicMin._proof_2 : Std.MaxEqOr ℝ := sorry -- construction hole

section
attribute [local instance high] cyclicMin._proof_1 cyclicMin._proof_2
/-- The larger of the minima of `z` on the two closed arcs of the circle joining `s` and `t`. -/
noncomputable def cyclicMin (z : C(I, ℝ)) (s t : I) : ℝ :=
  max (intervalMin z s t) (min (intervalMin z 0 (min s t)) (intervalMin z (max s t) 1))
end

theorem cyclicCost._proof_1 : (1 + 1).AtLeastTwo := sorry -- construction hole

section
attribute [local instance high] cyclicCost._proof_1
/-- The cyclic label cost `z s + z t - 2 max (min_{[s,t]} z, min_{[0,s] ∪ [t,1]} z)` for `s ≤ t`,
extended by symmetry. -/
noncomputable def cyclicCost (z : C(I, ℝ)) (s t : I) : ℝ :=
  z s + z t - 2 * cyclicMin z s t
end

open scoped Classical in
/-- The cost of one link: free between two times of the same vertex of the tree coded by `e`,
the cyclic label cost otherwise. -/
noncomputable def chainLink (e z : C(I, ℝ)) (s t : I) : ℝ :=
  if codingDist e s t = 0 then 0 else cyclicCost z s t
/-- The distance `D*` of Le Gall: the infimum of the costs of the finite chains
`s, r₁, …, r_k, t`. -/
noncomputable def dStar (e z : C(I, ℝ)) (s t : I) : ℝ :=
  ⨅ l : List I, ((s :: l).zipWith (chainLink e z) (l ++ [t])).sum
open MeasureTheory ProbabilityTheory BGW.ContinuumTrees
/-- The law `ν` on label paths is that of a centred Gaussian process with covariance
`min_{[s,t]} e`. -/
structure IsBrownianLabelLaw (e : C(I, ℝ)) (ν : Measure C(I, ℝ)) : Prop where
  gaussian : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν
  mean : ∀ t, ∫ z, z t ∂ν = 0
  covariance : ∀ s t, ∫ z, z s * z t ∂ν = Coding.intervalMin e s t
/-- `L` is the law of the standard Brownian excursion together with its Brownian labels. -/
def IsLabelledExcursionLaw (L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))) : Prop :=
  ∃ κ : Kernel C(I, ℝ) C(I, ℝ), IsMarkovKernel κ ∧
    (L : Measure (C(I, ℝ) × C(I, ℝ))) = (StandardBrownianExcursion.law : Measure C(I, ℝ)) ⊗ₘ κ ∧
    ∀ᵐ e ∂(StandardBrownianExcursion.law : Measure C(I, ℝ)), IsBrownianLabelLaw e (κ e)

end BrownianMap

/-! ## The Gromov–Hausdorff–Prokhorov space -/
namespace BGW.MetricMeasure
universe u u_1
/-- Over all common ambient metric spaces, the sum of the Lévy–Prokhorov distance of the image
measures and the Hausdorff distance of the images, for isometric embeddings of the two spaces. -/
@[nolint unusedArguments]
def ghpCosts {X Y : Type u} [MetricSpace X] [MeasurableSpace X] [MetricSpace Y]
    [MeasurableSpace Y] [CompactSpace X] [BorelSpace X] [CompactSpace Y] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y) : Set ℝ :=
  {r | ∃ Z : Type u, ∃ m : MetricSpace Z,
    letI := m
    letI : TopologicalSpace Z := m.toUniformSpace.toTopologicalSpace
    letI : MeasurableSpace Z := borel Z
    ∃ i : X → Z, ∃ j : Y → Z, Isometry i ∧ Isometry j ∧
      r = MeasureTheory.levyProkhorovDist (μ.map i) (ν.map j) +
        Metric.hausdorffDist (Set.range i) (Set.range j)}
/-- The Gromov–Hausdorff–Prokhorov infimum on represented compact measured spaces. -/
noncomputable def ghpDistance {X Y : Type u} [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [CompactSpace X] [BorelSpace X]
    [CompactSpace Y] [BorelSpace Y] (μ : Measure X) (ν : Measure Y) : ℝ :=
  sInf (ghpCosts μ ν)
/-- A carrier whose distances are multiplied by one fixed positive real number. -/
def ScaledMetric (_c : Set.Ioi (0 : ℝ)) (X : Type u) : Type u := X

namespace ScaledMetric
variable (c : Set.Ioi (0 : ℝ)) {X : Type u}
/-- View a point in the carrier whose distances are scaled by `c`. -/
def toScaled (x : X) : ScaledMetric c X := x
/-- Recover the original point from the scaled carrier. -/
def ofScaled (x : ScaledMetric c X) : X := x
instance instTopologicalSpace [TopologicalSpace X] : TopologicalSpace (ScaledMetric c X) :=
  inferInstanceAs (TopologicalSpace X)
instance instMeasurableSpace [MeasurableSpace X] : MeasurableSpace (ScaledMetric c X) :=
  inferInstanceAs (MeasurableSpace X)
theorem instMetricSpace._proof_1 (c : Set.Ioi (0 : ℝ)) {X : Type u_1} [MetricSpace X]
    (x : ScaledMetric c X) :
    (c : ℝ) * dist (ofScaled c x) (ofScaled c x) = 0 := sorry -- construction hole
theorem instMetricSpace._proof_2 (c : Set.Ioi (0 : ℝ)) {X : Type u_1} [MetricSpace X]
    (x y : ScaledMetric c X) :
    (c : ℝ) * dist (ofScaled c x) (ofScaled c y) =
      (c : ℝ) * dist (ofScaled c y) (ofScaled c x) := sorry -- construction hole
theorem instMetricSpace._proof_3 (c : Set.Ioi (0 : ℝ)) {X : Type u_1} [MetricSpace X]
    (x y z : ScaledMetric c X) :
    (c : ℝ) * dist (ofScaled c x) (ofScaled c z) ≤
      (c : ℝ) * dist (ofScaled c x) (ofScaled c y) +
        (c : ℝ) * dist (ofScaled c y) (ofScaled c z) := sorry -- construction hole
theorem instMetricSpace._proof_4 (c : Set.Ioi (0 : ℝ)) {X : Type u_1} [MetricSpace X]
    (s : Set (ScaledMetric c X)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ (y : ScaledMetric c X),
      (c : ℝ) * dist (ofScaled c x) (ofScaled c y) < ε → y ∈ s := sorry -- construction hole
theorem instMetricSpace._proof_5 (c : Set.Ioi (0 : ℝ)) {X : Type u_1} [MetricSpace X]
    (x y : ScaledMetric c X) :
    (c : ℝ) * dist (ofScaled c x) (ofScaled c y) = 0 → x = y := sorry -- construction hole
/-- The distance is `c` times the distance of `X`, and the topology is that of `X`. -/
noncomputable instance instMetricSpace [MetricSpace X] : MetricSpace (ScaledMetric c X) :=
  MetricSpace.ofDistTopology (fun x y => (c : ℝ) * dist (ofScaled c x) (ofScaled c y))
    (instMetricSpace._proof_1 c) (instMetricSpace._proof_2 c)
    (instMetricSpace._proof_3 c) (instMetricSpace._proof_4 c)
    (instMetricSpace._proof_5 c)
end ScaledMetric
/-- A nonempty compact metric space equipped with a Borel probability measure. -/
structure CompactMeasuredSpace where
  /-- The whole underlying space, including points outside the measure support. -/
  carrier : Type u
  /-- The metric structure on the carrier. -/
  metric : MetricSpace carrier
  nonempty : Nonempty carrier
  compact : @CompactSpace carrier metric.toUniformSpace.toTopologicalSpace
  /-- The measurable structure, required below to be the Borel structure. -/
  measurable : MeasurableSpace carrier
  borel : @BorelSpace carrier metric.toUniformSpace.toTopologicalSpace measurable
  /-- The probability measure on the carrier, without a full-support requirement. -/
  law : @ProbabilityMeasure carrier measurable

namespace CompactMeasuredSpace
instance instMetricSpaceCarrier (X : CompactMeasuredSpace.{u_1}) : MetricSpace X.carrier :=
  X.metric
instance instCompactSpaceCarrier (X : CompactMeasuredSpace.{u_1}) : CompactSpace X.carrier :=
  X.compact
instance instMeasurableSpaceCarrier (X : CompactMeasuredSpace.{u_1}) :
    MeasurableSpace X.carrier := X.measurable
instance instBorelSpaceCarrier (X : CompactMeasuredSpace.{u_1}) : BorelSpace X.carrier := X.borel
/-- Measure-preserving isometry of the whole compact space. -/
def MeasuredIsometry (X Y : CompactMeasuredSpace.{u}) : Prop :=
  ∃ e : X.carrier ≃ᵢ Y.carrier,
    (X.law : Measure X.carrier).map e = (Y.law : Measure Y.carrier)
theorem measuredIsometrySetoid._proof_1 :
    Equivalence MeasuredIsometry.{u_1} := sorry -- construction hole
/-- The whole-space measured-isometry equivalence relation on compact measured spaces. -/
def measuredIsometrySetoid : Setoid CompactMeasuredSpace.{u} :=
  Setoid.mk MeasuredIsometry measuredIsometrySetoid._proof_1
/-- The GHP infimum on represented spaces. -/
noncomputable def distance (X Y : CompactMeasuredSpace.{u}) : ℝ :=
  ghpDistance (X.law : Measure X.carrier) (Y.law : Measure Y.carrier)
theorem distance_congr {X Y X' Y' : CompactMeasuredSpace.{u}}
    (hX : MeasuredIsometry X X') (hY : MeasuredIsometry Y Y') :
    distance X Y = distance X' Y' := sorry -- construction hole
theorem of._proof_1 (X : Type u_1) [Nonempty X] : Nonempty X := sorry -- construction hole
theorem of._proof_2 (X : Type u_1) [inst : MetricSpace X] [CompactSpace X] :
    @CompactSpace X (@UniformSpace.toTopologicalSpace X
      (@PseudoMetricSpace.toUniformSpace X
        (@MetricSpace.toPseudoMetricSpace X (@inferInstance (MetricSpace X) inst))))
   := sorry -- construction hole
theorem of._proof_3 (X : Type u_1) [inst : MetricSpace X] [inst_1 : MeasurableSpace X]
    [BorelSpace X] :
    @BorelSpace X (@UniformSpace.toTopologicalSpace X
      (@PseudoMetricSpace.toUniformSpace X
        (@MetricSpace.toPseudoMetricSpace X (@inferInstance (MetricSpace X) inst))))
      (@inferInstance (MeasurableSpace X) inst_1) := sorry -- construction hole
/-- Bundle an existing space and its actual probability measure. -/
def of (X : Type u) [MetricSpace X] [Nonempty X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) :
    CompactMeasuredSpace.{u} :=
  CompactMeasuredSpace.mk X inferInstance (of._proof_1 X) (of._proof_2 X)
    inferInstance (of._proof_3 X) μ
theorem scale._proof_1 :
    ∀ (factor : ℝ) (hfactor : 0 < factor) (X : CompactMeasuredSpace.{u_1}),
      Nonempty (ScaledMetric ⟨factor, hfactor⟩ X.carrier) := sorry -- construction hole
theorem scale._proof_2 :
    ∀ (factor : ℝ) (hfactor : 0 < factor) (X : CompactMeasuredSpace.{u_1}),
      CompactSpace (ScaledMetric ⟨factor, hfactor⟩ X.carrier) := sorry -- construction hole
theorem scale._proof_3 :
    ∀ (factor : ℝ) (hfactor : 0 < factor) (X : CompactMeasuredSpace.{u_1}),
      BorelSpace (ScaledMetric ⟨factor, hfactor⟩ X.carrier) := sorry -- construction hole
/-- Multiply distances by `factor > 0`, transporting the unchanged probability measure. -/
noncomputable def scale (factor : ℝ) (hfactor : 0 < factor) (X : CompactMeasuredSpace.{u}) :
    CompactMeasuredSpace.{u} :=
  @CompactMeasuredSpace.of (ScaledMetric ⟨factor, hfactor⟩ X.carrier)
    (ScaledMetric.instMetricSpace ⟨factor, hfactor⟩)
    (scale._proof_1 factor hfactor X) (scale._proof_2 factor hfactor X)
    (ScaledMetric.instMeasurableSpace ⟨factor, hfactor⟩)
    (scale._proof_3 factor hfactor X)
    (X.law.map (ScaledMetric.toScaled ⟨factor, hfactor⟩))
theorem measuredIsometry_scale (factor : ℝ) (hfactor : 0 < factor)
    {X Y : CompactMeasuredSpace.{u}} (h : MeasuredIsometry X Y) :
    MeasuredIsometry (CompactMeasuredSpace.scale factor hfactor X)
      (CompactMeasuredSpace.scale factor hfactor Y) := sorry -- construction hole
end CompactMeasuredSpace

/-- Compact measured spaces modulo measure-preserving isometry of the whole space. The distance
below is declared here as a pseudometric only. The library random-trees-lean proves that it vanishes
only between equal classes, so that it is a metric. -/
def MeasuredGHSpace : Type (u + 1) := Quotient CompactMeasuredSpace.measuredIsometrySetoid.{u}
/-- Take the class of a compact measured space under whole-space measured isometry. -/
def toMeasuredGHSpace (X : CompactMeasuredSpace.{u}) : MeasuredGHSpace.{u} :=
  Quotient.mk CompactMeasuredSpace.measuredIsometrySetoid X

namespace MeasuredGHSpace
theorem instPseudoMetricSpace._proof_1 :
    ∀ (X : MeasuredGHSpace.{u_1}), Quotient.lift₂ CompactMeasuredSpace.distance
  (fun _ _ _ _ a b => CompactMeasuredSpace.distance_congr a b) X X = 0 := sorry -- construction hole
theorem instPseudoMetricSpace._proof_2 :
    ∀ (X Y : MeasuredGHSpace.{u_1}), Quotient.lift₂ CompactMeasuredSpace.distance
  (fun _ _ _ _ a b => CompactMeasuredSpace.distance_congr a b) X Y =
    Quotient.lift₂ CompactMeasuredSpace.distance
  (fun _ _ _ _ a b => CompactMeasuredSpace.distance_congr a b) Y X := sorry -- construction hole
theorem instPseudoMetricSpace._proof_3 :
    ∀ (X Y Z : MeasuredGHSpace.{u_1}), Quotient.lift₂ CompactMeasuredSpace.distance
  (fun _ _ _ _ a b => CompactMeasuredSpace.distance_congr a b) X Z ≤
    Quotient.lift₂ CompactMeasuredSpace.distance
      (fun _ _ _ _ a b => CompactMeasuredSpace.distance_congr a b) X Y +
    Quotient.lift₂ CompactMeasuredSpace.distance
  (fun _ _ _ _ a b => CompactMeasuredSpace.distance_congr a b) Y Z := sorry -- construction hole
set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
theorem instPseudoMetricSpace._proof_4 :
    ∀ (x y : MeasuredGHSpace.{u_1}),
      ↑(NNReal.mk
        (Quotient.lift₂ CompactMeasuredSpace.distance
          (fun _ _ _ _ hX hY => CompactMeasuredSpace.distance_congr hX hY) x y)
        (@dist_nonneg' MeasuredGHSpace.{u_1} x y
          (Quotient.lift₂ CompactMeasuredSpace.distance
            (fun _ _ _ _ hX hY => CompactMeasuredSpace.distance_congr hX hY))
          (fun X => instPseudoMetricSpace._proof_1 X)
          (fun X Y => instPseudoMetricSpace._proof_2 X Y)
          (fun X Y Z => instPseudoMetricSpace._proof_3 X Y Z))) =
      ENNReal.ofReal (Quotient.lift₂ CompactMeasuredSpace.distance
    (fun _ _ _ _ a b => CompactMeasuredSpace.distance_congr a b) x y) := sorry -- construction hole
theorem instPseudoMetricSpace._proof_5 :
    @uniformity MeasuredGHSpace.{u_1}
        (UniformSpace.ofDist
          (Quotient.lift₂ CompactMeasuredSpace.distance
            (fun _ _ _ _ hX hY => CompactMeasuredSpace.distance_congr hX hY))
          (fun X => instPseudoMetricSpace._proof_1 X)
          (fun X Y => instPseudoMetricSpace._proof_2 X Y)
          (fun X Y Z => instPseudoMetricSpace._proof_3 X Y Z)) =
      ⨅ ε, ⨅ (_ : ε > 0), Filter.principal
        {p : MeasuredGHSpace.{u_1} × MeasuredGHSpace.{u_1} |
          Quotient.lift₂ CompactMeasuredSpace.distance
            (fun _ _ _ _ a b => CompactMeasuredSpace.distance_congr a b) p.1 p.2 < ε}
     := sorry -- construction hole
theorem instPseudoMetricSpace._proof_6 :
    (@Bornology.cobounded MeasuredGHSpace.{u_1}
      (Bornology.ofDist
        (Quotient.lift₂ CompactMeasuredSpace.distance
          (fun _ _ _ _ hX hY => CompactMeasuredSpace.distance_congr hX hY))
        (fun X Y => instPseudoMetricSpace._proof_2 X Y)
        (fun X Y Z => instPseudoMetricSpace._proof_3 X Y Z))).sets =
      {s | ∃ C, ∀ (x : MeasuredGHSpace.{u_1}), x ∈ sᶜ →
        ∀ (y : MeasuredGHSpace.{u_1}), y ∈ sᶜ →
          Quotient.lift₂ CompactMeasuredSpace.distance
            (fun _ _ _ _ hX hY => CompactMeasuredSpace.distance_congr hX hY) x y ≤ C}
     := sorry -- construction hole
theorem instPseudoMetricSpace._proof_7 :
    ∀ (x y : MeasuredGHSpace.{u_1}), 0 ≤ Quotient.lift₂ CompactMeasuredSpace.distance
  (fun _ _ _ _ a b => CompactMeasuredSpace.distance_congr a b) x y := sorry -- construction hole
/-- The quotient of compact measured spaces is a pseudometric space for the GHP distance. -/
noncomputable instance instPseudoMetricSpace : PseudoMetricSpace MeasuredGHSpace.{u} :=
  PseudoMetricSpace.mk
    (toDist := Dist.mk (Quotient.lift₂ CompactMeasuredSpace.distance
      (fun _ _ _ _ hX hY => CompactMeasuredSpace.distance_congr hX hY)))
    (fun X => instPseudoMetricSpace._proof_1 X)
    (fun X Y => instPseudoMetricSpace._proof_2 X Y)
    (fun X Y Z => instPseudoMetricSpace._proof_3 X Y Z)
    (fun x y => ↑(NNReal.mk
      (Quotient.lift₂ CompactMeasuredSpace.distance
        (fun _ _ _ _ hX hY => CompactMeasuredSpace.distance_congr hX hY) x y)
      (instPseudoMetricSpace._proof_7 x y)))
    instPseudoMetricSpace._proof_4
    (UniformSpace.ofDist
      (Quotient.lift₂ CompactMeasuredSpace.distance
        (fun _ _ _ _ hX hY => CompactMeasuredSpace.distance_congr hX hY))
      (fun X => instPseudoMetricSpace._proof_1 X)
      (fun X Y => instPseudoMetricSpace._proof_2 X Y)
      (fun X Y Z => instPseudoMetricSpace._proof_3 X Y Z))
    instPseudoMetricSpace._proof_5
    (Bornology.ofDist
      (Quotient.lift₂ CompactMeasuredSpace.distance
        (fun _ _ _ _ hX hY => CompactMeasuredSpace.distance_congr hX hY))
      (fun X Y => instPseudoMetricSpace._proof_2 X Y)
      (fun X Y Z => instPseudoMetricSpace._proof_3 X Y Z))
    instPseudoMetricSpace._proof_6
noncomputable instance instMeasurableSpace : MeasurableSpace MeasuredGHSpace.{u} :=
  borel MeasuredGHSpace.{u}
instance instBorelSpace : BorelSpace MeasuredGHSpace.{u} := ⟨rfl⟩
/-- Multiply the distances of a measured isometry class by `factor > 0`, keeping the measure. -/
noncomputable def scale (factor : ℝ) (hfactor : 0 < factor) :
    MeasuredGHSpace.{u} → MeasuredGHSpace.{u} :=
  Quotient.map (CompactMeasuredSpace.scale factor hfactor)
    (fun _ _ h => CompactMeasuredSpace.measuredIsometry_scale factor hfactor h)
end MeasuredGHSpace
end BGW.MetricMeasure

/-! ## Rooted planar maps, as rotation systems -/
namespace BGW.RandomMaps
universe u_1
/-- Permutation orbits, quotienting by Mathlib's `SameCycle` relation. -/
abbrev OrbitClass {D : Type u_1} (f : Equiv.Perm D) :=
  Quotient (Equiv.Perm.SameCycle.setoid f)
/-- The orbit containing a chosen dart. -/
def orbit {D : Type u_1} (f : Equiv.Perm D) (d : D) : OrbitClass f := Quotient.mk _ d
/-- Reachability by a finite word in `a`, `b`, and their inverses. -/
def RotationConnected {D : Type u_1} (a b : Equiv.Perm D) : Prop :=
  ∀ d e : D, ∃ gs : List (Equiv.Perm D),
    (∀ g ∈ gs, g = a ∨ g = a.symm ∨ g = b ∨ g = b.symm) ∧
      (gs.foldl (fun x g => g x) d = e)
/-- A connected genus-zero rotation system on `2 m` darts: a planar map with `m` edges, in which
loops and multiple edges are allowed. `edge` pairs the darts, `vertex` rotates them around their
origin, and faces are the orbits of `edge.trans vertex`. -/
structure PlanarRotationSystem (m : ℕ) where
  /-- Pairs each dart with its opposite dart along the same edge. -/
  edge : Equiv.Perm (Fin (2 * m))
  /-- Rotates darts around their common origin vertex. -/
  vertex : Equiv.Perm (Fin (2 * m))
  edge_involutive : ∀ d, edge (edge d) = d
  edge_fixedPointFree : ∀ d, edge d ≠ d
  connected : RotationConnected edge vertex
  genus_zero : Nat.card (OrbitClass vertex) +
    Nat.card (OrbitClass (edge.trans vertex)) = m + 2

namespace PlanarRotationSystem
/-- The face permutation, applying `edge` first and then `vertex`. -/
def facePerm {m : ℕ} (R : PlanarRotationSystem m) : Equiv.Perm (Fin (2 * m)) :=
  R.edge.trans R.vertex
/-- The degree of a face, counted with corner multiplicity. -/
noncomputable def faceDegree {m : ℕ} (R : PlanarRotationSystem m) (f : OrbitClass R.facePerm) : ℕ :=
  Nat.card {d // orbit R.facePerm d = f}
end PlanarRotationSystem

/-- A raw rooted planar map: a rotation system with a distinguished dart. -/
structure RawBoundaryMap (m : ℕ) where
  /-- The underlying planar rotation system. -/
  rotation : PlanarRotationSystem m
  /-- The oriented root dart. -/
  rootDart : Fin (2 * m)
/-- Isomorphism: a bijection of darts commuting with `edge` and `vertex` and preserving the root. -/
def RawBoundaryMapIso {m : ℕ} (R S : RawBoundaryMap m) : Prop :=
  ∃ (e : Fin (2 * m) ≃ Fin (2 * m))
    (_hα : ∀ d, e (R.rotation.edge d) = S.rotation.edge (e d))
    (_hσ : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)),
    e R.rootDart = S.rootDart
/-- Rooted isomorphism of raw maps is an equivalence relation. -/
theorem rawBoundaryMapIso_equivalence (m : ℕ) :
    Equivalence (@RawBoundaryMapIso m) := sorry -- construction hole
/-- The equivalence relation of rooted isomorphism on raw maps with `m` edges. -/
def boundaryMapSetoid (m : ℕ) : Setoid (RawBoundaryMap m) where
  r := RawBoundaryMapIso
  iseqv := rawBoundaryMapIso_equivalence m
end BGW.RandomMaps

open BGW.MetricMeasure BGW.RandomMaps

namespace BrownianMap
/-- The graph of a planar map: two vertices are adjacent when they are distinct and joined by an
edge. Loops and multiple edges do not change the distances. -/
def planarGraph {m : ℕ} (R : PlanarRotationSystem m) : SimpleGraph (OrbitClass R.vertex) :=
  SimpleGraph.fromRel fun x y => ∃ d, orbit R.vertex d = x ∧ orbit R.vertex (R.edge d) = y
/-- The graph of a planar map is connected. -/
theorem connected_planarGraph {m : ℕ} (R : PlanarRotationSystem m) :
    (planarGraph R).Connected := sorry -- construction hole
/-- The vertices of a planar map, a type of its own that carries the graph distance. -/
@[ext]
structure PlanarVertex {m : ℕ} (R : PlanarRotationSystem m) where
  /-- The vertex, as an orbit of darts. -/
  vertex : OrbitClass R.vertex

namespace PlanarVertex
variable {m : ℕ} (R : PlanarRotationSystem m)
instance instFinite : Finite (PlanarVertex R) := sorry -- construction hole
instance instNonempty : Nonempty (PlanarVertex R) := sorry -- construction hole
theorem instMetricSpace._proof_1 (u : PlanarVertex R) :
    ((planarGraph R).dist u.vertex u.vertex : ℝ) = 0 := sorry -- construction hole
theorem instMetricSpace._proof_2 (u v : PlanarVertex R) :
    ((planarGraph R).dist u.vertex v.vertex : ℝ) =
      ((planarGraph R).dist v.vertex u.vertex : ℝ) := sorry -- construction hole
set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
theorem instMetricSpace._proof_3 (x y : PlanarVertex R) :
    ↑(NNReal.mk ((fun u v => ((planarGraph R).dist u.vertex v.vertex : ℝ)) x y)
      (@dist_nonneg' (PlanarVertex R) x y
        (fun u v => ((planarGraph R).dist u.vertex v.vertex : ℝ))
        (fun u => instMetricSpace._proof_1 R u)
        (fun u v => instMetricSpace._proof_2 R u v)
        (fun u v w => mod_cast (connected_planarGraph R).dist_triangle))) =
    ENNReal.ofReal ((planarGraph R).dist x.vertex y.vertex : ℝ) := sorry -- construction hole
theorem instMetricSpace._proof_4 :
    @uniformity (PlanarVertex R)
        (UniformSpace.ofDist (fun u v => ((planarGraph R).dist u.vertex v.vertex : ℝ))
          (fun u => instMetricSpace._proof_1 R u)
          (fun u v => instMetricSpace._proof_2 R u v)
          (fun u v w => mod_cast (connected_planarGraph R).dist_triangle)) =
      ⨅ (ε : ℝ), ⨅ (_ : ε > 0), Filter.principal
        {p : PlanarVertex R × PlanarVertex R |
          ((planarGraph R).dist p.1.vertex p.2.vertex : ℝ) < ε} := sorry -- construction hole
theorem instMetricSpace._proof_5 :
    (@Bornology.cobounded (PlanarVertex R)
      (Bornology.ofDist (fun u v => ((planarGraph R).dist u.vertex v.vertex : ℝ))
        (fun u v => instMetricSpace._proof_2 R u v)
        (fun u v w => mod_cast (connected_planarGraph R).dist_triangle))).sets =
      {s | ∃ (C : ℝ), ∀ (x : PlanarVertex R), x ∈ sᶜ → ∀ (y : PlanarVertex R), y ∈ sᶜ →
        ((planarGraph R).dist x.vertex y.vertex : ℝ) ≤ C} := sorry -- construction hole
theorem instMetricSpace._proof_6 (u v w : PlanarVertex R) :
    ((planarGraph R).dist u.vertex w.vertex : ℝ) ≤
      ((planarGraph R).dist u.vertex v.vertex : ℝ) +
        ((planarGraph R).dist v.vertex w.vertex : ℝ) := sorry -- construction hole
theorem instMetricSpace._proof_7 (x y : PlanarVertex R) :
    (0 : ℝ) ≤ ((planarGraph R).dist x.vertex y.vertex : ℝ) := sorry -- construction hole
theorem instMetricSpace._proof_8 {u v : PlanarVertex R} :
    ((planarGraph R).dist u.vertex v.vertex : ℝ) = 0 → u = v := sorry -- construction hole
/-- The graph distance on the vertices of a planar map. -/
noncomputable instance instMetricSpace : MetricSpace (PlanarVertex R) :=
  @MetricSpace.mk (PlanarVertex R)
    (@PseudoMetricSpace.mk (PlanarVertex R)
      (@Dist.mk (PlanarVertex R) (fun u v : PlanarVertex R =>
        ((planarGraph R).dist u.vertex v.vertex : ℝ)))
      (fun u => instMetricSpace._proof_1 R u)
      (fun u v => instMetricSpace._proof_2 R u v)
      (instMetricSpace._proof_6 R)
      (fun (x y : PlanarVertex R) => ↑(NNReal.mk
        ((fun u v : PlanarVertex R => ((planarGraph R).dist u.vertex v.vertex : ℝ)) x y)
        (instMetricSpace._proof_7 R x y)))
      (instMetricSpace._proof_3 R)
      (UniformSpace.ofDist (fun u v : PlanarVertex R =>
          ((planarGraph R).dist u.vertex v.vertex : ℝ))
        (fun u => instMetricSpace._proof_1 R u)
        (fun u v => instMetricSpace._proof_2 R u v)
        (instMetricSpace._proof_6 R))
      (instMetricSpace._proof_4 R)
      (Bornology.ofDist (fun u v : PlanarVertex R =>
          ((planarGraph R).dist u.vertex v.vertex : ℝ))
        (fun u v => instMetricSpace._proof_2 R u v)
        (instMetricSpace._proof_6 R))
      (instMetricSpace._proof_5 R))
    (@instMetricSpace._proof_8 m R)
noncomputable instance instMeasurableSpace : MeasurableSpace (PlanarVertex R) :=
  borel (PlanarVertex R)
instance instBorelSpace : BorelSpace (PlanarVertex R) := ⟨rfl⟩
end PlanarVertex

theorem planarSpace._proof_1 {m : ℕ} (R : PlanarRotationSystem m) :
    CompactSpace (PlanarVertex R) := sorry -- construction hole
/-- The vertices of a planar map with the graph distance and the uniform probability measure, up to
measure-preserving isometry. -/
noncomputable def planarSpace {m : ℕ} (R : PlanarRotationSystem m) : MeasuredGHSpace.{0} :=
  toMeasuredGHSpace (@CompactMeasuredSpace.of (PlanarVertex R) (PlanarVertex.instMetricSpace R)
    (PlanarVertex.instNonempty R) (planarSpace._proof_1 R)
    (PlanarVertex.instMeasurableSpace R) (PlanarVertex.instBorelSpace R)
    (uniformLaw (PlanarVertex R)))
/-- All faces have degree `3`. Loops and multiple edges are allowed. -/
def IsTriangulated {m : ℕ} (R : PlanarRotationSystem m) : Prop :=
  ∀ f : OrbitClass R.facePerm, R.faceDegree f = 3
/-- Rooted triangulations of the sphere with `n` vertices, for `n ≥ 3`, up to root-preserving
isomorphism. Loops and multiple edges are allowed. They have `3 (n - 2)` edges; conversely, by
Euler's formula, a planar triangulation with `3 (n - 2)` edges has `n` vertices. -/
def RootedTriangulation (n : ℕ) :=
  {M : Quotient (boundaryMapSetoid (3 * (n - 2))) //
    ∃ R, Quotient.mk _ R = M ∧ IsTriangulated R.rotation}
instance RootedTriangulation.instFinite (n : ℕ) :
    Finite (RootedTriangulation n) := sorry -- construction hole
instance RootedTriangulation.instMeasurableSpace (n : ℕ) :
    MeasurableSpace (RootedTriangulation n) := ⊤
instance RootedTriangulation.instNonempty (n : ℕ) :
    Nonempty (RootedTriangulation (n + 3)) := sorry -- construction hole
/-- The measured metric space of a rooted map does not depend on the names of the darts. -/
theorem planarSpace_congr {m : ℕ} (R S : RawBoundaryMap m) (h : RawBoundaryMapIso R S) :
    planarSpace R.rotation = planarSpace S.rotation := sorry -- construction hole
/-- The measured metric space of a rooted triangulation. The root is forgotten. -/
noncomputable def triangulationSpace {n : ℕ} (M : RootedTriangulation n) : MeasuredGHSpace.{0} :=
  Quotient.lift (fun R : RawBoundaryMap (3 * (n - 2)) => planarSpace R.rotation)
    planarSpace_congr M.1
/-- The scale `(3 / n)^{1/4}` of distances in a triangulation with `n` vertices. -/
noncomputable def triangulationScale (n : ℕ) : ℝ := (3 / n) ^ (1 / 4 : ℝ)
theorem triangulationSpaceLaw._proof_3 (n : ℕ) :
    Finite (RootedTriangulation (n + 3)) := sorry -- construction hole
theorem triangulationSpaceLaw._proof_4 (n : ℕ) :
    0 < triangulationScale (n + 3) := sorry -- construction hole
/-- The law of the vertex set of a uniform rooted triangulation with `n + 3` vertices, with the
graph distance multiplied by `(3 / (n + 3))^{1/4}` and the uniform probability measure. -/
noncomputable def triangulationSpaceLaw (n : ℕ) : ProbabilityMeasure MeasuredGHSpace.{0} :=
  (@uniformLaw (RootedTriangulation (n + 3)) (triangulationSpaceLaw._proof_3 n)
    (RootedTriangulation.instNonempty n) (RootedTriangulation.instMeasurableSpace (n + 3))).map
    fun M => MeasuredGHSpace.scale (triangulationScale (n + 3)) (triangulationSpaceLaw._proof_4 n)
      (triangulationSpace M)
/-- A continuous function on the square that is a pseudometric on the unit interval. -/
structure IsPseudometricCode (c : C(I × I, ℝ)) : Prop where
  self : ∀ s, c (s, s) = 0
  comm : ∀ s t, c (s, t) = c (t, s)
  triangle : ∀ s t u, c (s, u) ≤ c (s, t) + c (t, u)
/-- The continuous pseudometrics on the unit interval, with the supremum distance. -/
abbrev PseudometricCode := {c : C(I × I, ℝ) // IsPseudometricCode c}

namespace PseudometricCode
/-- The unit interval, carrying the pseudometric `c` instead of its usual distance. -/
@[ext]
structure Point (c : PseudometricCode) where
  /-- The time represented by the point. -/
  time : I
set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
theorem Point.instPseudoMetricSpace._proof_1 (c : PseudometricCode) (x y : c.Point) :
    ↑(NNReal.mk ((fun p q => c.1 (p.time, q.time)) x y)
      (@dist_nonneg' (c.Point) x y (fun p q => c.1 (p.time, q.time))
        (fun p => c.2.self p.time)
        (fun p q => c.2.comm p.time q.time)
        (fun p q r => c.2.triangle p.time q.time r.time))) =
      ENNReal.ofReal (c.1 (x.time, y.time)) := sorry -- construction hole
theorem Point.instPseudoMetricSpace._proof_2 (c : PseudometricCode) :
    @uniformity c.Point
        (UniformSpace.ofDist (fun p q => c.1 (p.time, q.time))
          (fun p => c.2.self p.time)
          (fun p q => c.2.comm p.time q.time)
          (fun p q r => c.2.triangle p.time q.time r.time)) =
      ⨅ ε, ⨅ (_ : ε > 0), Filter.principal
        {p : c.Point × c.Point | c.1 (p.1.time, p.2.time) < ε} := sorry -- construction hole
theorem Point.instPseudoMetricSpace._proof_3 (c : PseudometricCode) :
    (@Bornology.cobounded c.Point
      (Bornology.ofDist (fun p q => c.1 (p.time, q.time))
        (fun p q => c.2.comm p.time q.time)
        (fun p q r => c.2.triangle p.time q.time r.time))).sets =
      {s | ∃ C, ∀ (x : c.Point), x ∈ sᶜ → ∀ (y : c.Point), y ∈ sᶜ →
        c.1 (x.time, y.time) ≤ C} := sorry -- construction hole
theorem Point.instPseudoMetricSpace._proof_4 (c : PseudometricCode) (p : c.Point) :
    c.1 (p.time, p.time) = 0 := sorry -- construction hole
theorem Point.instPseudoMetricSpace._proof_5 (c : PseudometricCode) (p q : c.Point) :
    c.1 (p.time, q.time) = c.1 (q.time, p.time) := sorry -- construction hole
theorem Point.instPseudoMetricSpace._proof_6 (c : PseudometricCode)
    (p q r : c.Point) : c.1 (p.time, r.time) ≤
      c.1 (p.time, q.time) + c.1 (q.time, r.time) := sorry -- construction hole
theorem Point.instPseudoMetricSpace._proof_7 (c : PseudometricCode) (x y : c.Point) :
    0 ≤ c.1 (x.time, y.time) := sorry -- construction hole
noncomputable instance Point.instPseudoMetricSpace (c : PseudometricCode) :
    PseudoMetricSpace (Point c) :=
  PseudoMetricSpace.mk
    (toDist := Dist.mk (fun p q => c.1 (p.time, q.time)))
    (Point.instPseudoMetricSpace._proof_4 c)
    (Point.instPseudoMetricSpace._proof_5 c)
    (Point.instPseudoMetricSpace._proof_6 c)
    (fun x y => ↑(NNReal.mk ((fun p q => c.1 (p.time, q.time)) x y)
      (Point.instPseudoMetricSpace._proof_7 c x y)))
    (Point.instPseudoMetricSpace._proof_1 c)
    (UniformSpace.ofDist (fun p q => c.1 (p.time, q.time))
      (Point.instPseudoMetricSpace._proof_4 c)
      (Point.instPseudoMetricSpace._proof_5 c)
      (Point.instPseudoMetricSpace._proof_6 c))
    (Point.instPseudoMetricSpace._proof_2 c)
    (Bornology.ofDist (fun p q => c.1 (p.time, q.time))
      (Point.instPseudoMetricSpace._proof_5 c)
      (Point.instPseudoMetricSpace._proof_6 c))
    (Point.instPseudoMetricSpace._proof_3 c)
/-- The metric space obtained from the unit interval by identifying times at zero distance. -/
abbrev Quotient (c : PseudometricCode) := SeparationQuotient (Point c)
instance Quotient.instCompactSpace (c : PseudometricCode) :
    CompactSpace c.Quotient := sorry -- construction hole
instance Quotient.instNonempty (c : PseudometricCode) :
    Nonempty c.Quotient := sorry -- construction hole
noncomputable instance Quotient.instMeasurableSpace (c : PseudometricCode) :
    MeasurableSpace c.Quotient := borel _
instance Quotient.instBorelSpace (c : PseudometricCode) : BorelSpace c.Quotient := ⟨rfl⟩
/-- The projection of times to the coded metric space. -/
noncomputable def proj (c : PseudometricCode) (s : I) : c.Quotient :=
  SeparationQuotient.mk ⟨s⟩
theorem mass._proof_1 (c : PseudometricCode) :
    @IsProbabilityMeasure c.Quotient (PseudometricCode.Quotient.instMeasurableSpace c)
      (@Measure.map I c.Quotient
        (@Subtype.instMeasurableSpace ℝ (fun x => x ∈ unitInterval) Real.measurableSpace)
        (PseudometricCode.Quotient.instMeasurableSpace c) c.proj
        (@volume I unitInterval.instMeasureSpaceElemReal)) := sorry -- construction hole
/-- The image of Lebesgue measure on the coded metric space. -/
noncomputable def mass (c : PseudometricCode) : ProbabilityMeasure c.Quotient :=
  ⟨(volume : Measure I).map c.proj, mass._proof_1 c⟩
/-- The compact measured metric space coded by a pseudometric on the unit interval. -/
noncomputable def compactMeasuredSpace (c : PseudometricCode) : CompactMeasuredSpace.{0} :=
  CompactMeasuredSpace.of c.Quotient c.mass
/-- The measured isometry class of the space coded by a pseudometric on the unit interval. -/
noncomputable def space (c : PseudometricCode) : MeasuredGHSpace.{0} :=
  toMeasuredGHSpace c.compactMeasuredSpace
end PseudometricCode

/-- The chain pseudometric is continuous for the usual topology of the time interval. -/
theorem continuous_dStar (e z : C(I, ℝ)) :
    Continuous fun p : I × I => dStar e z p.1 p.2 := sorry -- construction hole
theorem dStarCode._proof_1 (e z : C(I, ℝ)) :
    IsPseudometricCode (ContinuousMap.mk (fun p : I × I => dStar e z p.1 p.2)
      (continuous_dStar e z)) := sorry -- construction hole
/-- The chain pseudometric coded as a continuous pseudometric on the unit interval. -/
noncomputable def dStarCode (e z : C(I, ℝ)) : PseudometricCode :=
  ⟨⟨fun p => dStar e z p.1 p.2, continuous_dStar e z⟩, dStarCode._proof_1 e z⟩
/-- The compact measured metric space coded by a tree code and a label function. -/
noncomputable def sphere (p : C(I, ℝ) × C(I, ℝ)) : MeasuredGHSpace.{0} :=
  (dStarCode p.1 p.2).space
/-- The law of the coded space, for a law on pairs of codes. For the law of the labelled Brownian
excursion, this is the law of the Brownian map. -/
noncomputable def sphereLaw (L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))) :
    ProbabilityMeasure MeasuredGHSpace.{0} :=
  L.map sphere

/-! ## The theorems -/

/-- **Uniform triangulations converge to the Brownian map.** The vertex set of a uniform rooted
triangulation of the sphere with `n` vertices, loops and multiple edges being allowed (type I
triangulations), with the graph distance multiplied by `(3 / n)^{1/4}` and the uniform probability
measure, converges in law to the Brownian sphere, in the Gromov--Hausdorff--Prokhorov topology. -/
theorem uniformTriangulation_tendsto_ghp :
    ∃ L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)), IsLabelledExcursionLaw L ∧
      Tendsto triangulationSpaceLaw atTop (𝓝 (sphereLaw L)) := sorry

/-- **Small balls contain a number of vertices of order `n`.** For all `ε, η > 0` there is `δ > 0`
such that, for every `n ≥ 3`, with probability at least `1 - η` every closed ball of radius
`ε n^{1/4}` for the graph distance of a uniform rooted triangulation with `n` vertices has at least
`δ n` vertices. -/
theorem uniformTriangulation_exists_forall_ball_card_ge :
    ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ n : ℕ,
      (uniformLaw (RootedTriangulation (n + 3)) : Measure (RootedTriangulation (n + 3))).real
        {M | ∃ R : RawBoundaryMap (3 * (n + 3 - 2)), Quotient.mk _ R = M.1 ∧
          ∃ x : PlanarVertex R.rotation,
            ({y | dist x y ≤ ε * ((n + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ)}.ncard : ℝ) <
              δ * ((n + 3 : ℕ) : ℝ)} ≤ η := sorry

end BrownianMap
