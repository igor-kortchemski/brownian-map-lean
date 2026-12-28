/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.TwoPointTransfer
public import BrownianMap.Triangulations.TwoPoint
public import BrownianMap.Triangulations.TripleTight
public import BrownianMap.Triangulations.TableFibres
public import BrownianMap.Identification.SphereLimit
public import BrownianMap.Probability.MappingLimit

/-!
# The limit of the rescaled distances
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

/-- Convergence of the means of bounded functions, by convergence along sequences. -/
theorem tendsto_integral_of_forall_tendsto {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : ∀ n, ProbabilityMeasure (Ω n)} {X : ∀ n, Ω n → E} (hX : ∀ n, Measurable (X n))
    {Y : ∀ n, Ω n → ℝ} (hY : ∀ n, Measurable (Y n)) {μ : ProbabilityMeasure E}
    (h : Tendsto (fun n => (P n).map (X n)) atTop (𝓝 μ)) {g : E → ℝ} (hg : Measurable g)
    {B : ℝ} (hYB : ∀ n ω, |Y n ω| ≤ B) (hgB : ∀ x, |g x| ≤ B)
    (hXY : ∀ᵐ x ∂(μ : Measure E), ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ ω : ∀ k, Ω (φ k), Tendsto (fun k => X (φ k) (ω k)) atTop (𝓝 x) →
        Tendsto (fun k => Y (φ k) (ω k)) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ ω, Y n ω ∂(P n : Measure (Ω n))) atTop
      (𝓝 (∫ x, g x ∂(μ : Measure E))) := by
  have h₁ := tendsto_map_of_forall_tendsto hX hY h hg hXY
  let b : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => max (-B) (min B x)) (by fun_prop) |B| fun x => abs_le.2
      ⟨le_max_of_le_left (neg_le_neg (le_abs_self B)),
        max_le (neg_le_abs B) ((min_le_left _ _).trans (le_abs_self B))⟩
  have hb : ∀ x, |x| ≤ B → b x = x := fun x hx => by
    have hx := abs_le.1 hx
    change max (-B) (min B x) = x
    rw [min_eq_right hx.2, max_eq_right hx.1]
  have h₂ := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h₁) b
  have e₁ (n : ℕ) : ∫ y, b y ∂((P n).map (Y n) : Measure ℝ) =
      ∫ ω, Y n ω ∂(P n : Measure (Ω n)) := by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (hY n).aemeasurable b.continuous.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun ω => hb _ (hYB n ω))
  have e₂ : ∫ y, b y ∂(μ.map g : Measure ℝ) = ∫ x, g x ∂(μ : Measure E) := by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map hg.aemeasurable b.continuous.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun x => hb _ (hgB x))
  rw [e₂] at h₂
  exact h₂.congr e₁

private lemma measurable_dist_triple :
    Measurable fun x : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × I) => x.1.2.2 x.2 := by
  have h : Continuous fun x : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × I) => (x.1.2.2, x.2) := by
    fun_prop
  exact ((continuous_eval (F := C(I × I, ℝ))).comp h).measurable

private lemma measurable_label_triple :
    Measurable fun x : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × I) =>
      x.1.2.1 x.2.1 - ⨅ r, x.1.2.1 r := by
  have h : Continuous fun x : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × I) =>
      (x.1.2.1, x.2.1) := by fun_prop
  have h' : Continuous fun x : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × I) => x.1.2.1 := by
    fun_prop
  exact (((continuous_eval (F := C(I, ℝ))).comp h).sub
    (continuous_iInf_eval_code.comp h')).measurable

/-- The laws of the two distances, against bounded continuous functions. -/
theorem IsCodedLimit.integral_dist_eq {Φ : ∀ n, TriangulationCoding n}
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))} (h : IsCodedLimit Φ π)
    (f : BoundedContinuousFunction ℝ ℝ) :
    ∫ x, (∫ p : I × I, f (x.2.2 p)) ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))) =
      ∫ x, (∫ p : I × I, f (x.2.1 p.1 - ⨅ r, x.2.1 r))
        ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))) := by
  obtain ⟨φ, hφ, hlim⟩ := h
  have hb (g : I × I → ℝ) : |∫ p : I × I, f (g p)| ≤ ‖f‖ :=
    (norm_integral_le_of_norm_le_const (C := ‖f‖)
      (.of_forall fun p => f.norm_coe_le_norm _)).trans (by simp)
  have h₁ := tendsto_integral_of_forall_tendsto
    (P := fun k => uniformLaw (DecoratedTree (φ k + 2) × Bool))
    (X := fun k => (Φ (φ k)).triple) (fun _ => .of_discrete)
    (Y := fun k c => twoPoint (triangulationScale (φ k + 3)) f ((Φ (φ k)).map c))
    (fun _ => .of_discrete) hlim (g := fun x => ∫ p : I × I, f (x.2.2 p))
    ((f.continuous.measurable.comp
      measurable_dist_triple).stronglyMeasurable.integral_prod_right'.measurable)
    (fun _ _ => abs_twoPoint_le _ _ _) (fun _ => hb _)
    (.of_forall fun x χ hχ ω hω => tendsto_twoPoint Φ (φ := φ ∘ χ) ω (hφ.comp hχ) hω f)
  have h₂ := tendsto_integral_of_forall_tendsto
    (P := fun k => uniformLaw (DecoratedTree (φ k + 2) × Bool))
    (X := fun k => (Φ (φ k)).triple) (fun _ => .of_discrete)
    (Y := fun k c => onePoint (triangulationScale (φ k + 3)) f ((Φ (φ k)).map c))
    (fun _ => .of_discrete) hlim (g := fun x => ∫ p : I × I, f (x.2.1 p.1 - ⨅ r, x.2.1 r))
    ((f.continuous.measurable.comp
      measurable_label_triple).stronglyMeasurable.integral_prod_right'.measurable)
    (fun _ _ => abs_onePoint_le _ _ _) (fun _ => hb _)
    (.of_forall fun x χ hχ ω hω => tendsto_onePoint Φ (φ := φ ∘ χ) ω (hφ.comp hχ) hω f)
  have h₃ := (tendsto_transferError.comp hφ.tendsto_atTop).const_mul (2 * ‖f‖)
  rw [mul_zero] at h₃
  have h₄ := squeeze_zero_norm
    (fun k => (Real.norm_eq_abs _).trans_le
      ((Φ (φ k)).abs_integral_twoPoint_sub_le (triangulationScale (φ k + 3)) f)) h₃
  exact sub_eq_zero.1 (tendsto_nhds_unique (h₁.sub h₂) h₄)

/-- **The two-point law.** In a limit, the distance between two uniform times has the law of the
label of a uniform time minus the least label. -/
theorem IsCodedLimit.map_dist_eq {Φ : ∀ n, TriangulationCoding n}
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))} (h : IsCodedLimit Φ π) :
    ((π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))).prod (volume : Measure (I × I))).map
        (fun x => x.1.2.2 x.2) =
      ((π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))).prod (volume : Measure (I × I))).map
        (fun x => x.1.2.1 x.2.1 - ⨅ r, x.1.2.1 r) := by
  have hi {g : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × I) → ℝ} (hg : Measurable g)
      (f : BoundedContinuousFunction ℝ ℝ) : Integrable (fun x => f (g x))
        ((π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))).prod (volume : Measure (I × I))) :=
    .of_bound (f.continuous.measurable.comp hg).aestronglyMeasurable ‖f‖
      (.of_forall fun x => f.norm_coe_le_norm _)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map measurable_dist_triple.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map measurable_label_triple.aemeasurable f.continuous.aestronglyMeasurable,
    integral_prod _ (hi measurable_dist_triple f), integral_prod _ (hi measurable_label_triple f)]
  exact h.integral_dist_eq f

/-- In a limit, the distance is the chain pseudometric of the contour and the labels. -/
theorem IsCodedLimit.ae_eq_dStar {Φ : ∀ n, TriangulationCoding n}
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))} (h : IsCodedLimit Φ π)
    {L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hL : IsLabelledExcursionLaw L) :
    ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∀ s t : I, x.2.2 (s, t) = dStar x.1 x.2.1 s t := by
  have hcode : (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))).map (fun x => (x.1, x.2.1)) =
      (L : Measure (C(I, ℝ) × C(I, ℝ))) := by
    rw [← ProbabilityMeasure.toMeasure_map, h.map_code_eq hL]
  have hexc : (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))).map Prod.fst =
      (StandardBrownianExcursion.law : Measure C(I, ℝ)) := by
    have hc : Measurable (fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => (x.1, x.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    rw [← hL.map_fst, ProbabilityMeasure.toMeasure_map, ← hcode]
    exact (Measure.map_map measurable_fst hc).symm
  have hmult := ae_excursion_codingDist_multiplicity
  rw [← hexc] at hmult
  have hmult := ae_of_ae_map measurable_fst.aemeasurable hmult
  have htab := h.ae_isCodingTableLimit
  refine ae_forall_eq_dStar_of_map_eq measurable_fst.aemeasurable
    (measurable_fst.comp measurable_snd).aemeasurable
    (measurable_snd.comp measurable_snd).aemeasurable hL hcode ?_ ?_ ?_ h.map_dist_eq
  · filter_upwards [htab] with x hx using hx.isPseudometricCode.triangle
  · filter_upwards [htab] with x hx using hx.le_cyclicCost
  · filter_upwards [htab, hmult] with x hx hm s t hst using
      hx.eq_zero_of_codingDist_eq_zero hm hst

/-- The contour, the labels and the chain pseudometric. -/
noncomputable def sphereTriple (p : C(I, ℝ) × C(I, ℝ)) : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) :=
  (p.1, p.2, (dStarCode p.1 p.2).1)

/-- The map `sphereTriple` is measurable. -/
theorem measurable_sphereTriple : Measurable sphereTriple :=
  measurable_fst.prodMk (measurable_snd.prodMk
    (measurable_subtype_coe.comp measurable_dStarCode))

theorem IsCodedLimit.eq_map_sphereTriple {Φ : ∀ n, TriangulationCoding n}
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))} (h : IsCodedLimit Φ π)
    {L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hL : IsLabelledExcursionLaw L) :
    π = L.map sphereTriple := by
  apply ProbabilityMeasure.toMeasure_injective
  have hc : Measurable (fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => (x.1, x.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hae : (sphereTriple ∘ fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => (x.1, x.2.1))
      =ᵐ[(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))] id := by
    filter_upwards [h.ae_eq_dStar hL] with x hx
    exact Prod.ext rfl (Prod.ext rfl (ContinuousMap.ext fun p => (hx p.1 p.2).symm))
  rw [ProbabilityMeasure.toMeasure_map, ← h.map_code_eq hL, ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_sphereTriple hc, Measure.map_congr hae, Measure.map_id]

/-- **Convergence of the rescaled contour, labels and distances.** -/
theorem tendsto_tripleLaw (Φ : ∀ n, TriangulationCoding n)
    {L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hL : IsLabelledExcursionLaw L) :
    Tendsto (fun n => (Φ n).tripleLaw) atTop (𝓝 (L.map sphereTriple)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨χ, hχ, hnsχ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨ψ, hψ, π, hπ⟩ := exists_tendsto_subseq (isTightMeasureSet_range_tripleLaw Φ) (ns ∘ χ)
  have h : IsCodedLimit Φ π := ⟨ns ∘ χ ∘ ψ, hnsχ.comp hψ, hπ⟩
  exact ⟨χ ∘ ψ, h.eq_map_sphereTriple hL ▸ hπ⟩

end BrownianMap
