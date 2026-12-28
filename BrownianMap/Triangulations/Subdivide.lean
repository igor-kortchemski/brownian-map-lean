/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.SplitPermFaces
public import BrownianMap.Triangulations.DartNumbering
public import BrownianMap.Triangulations.CutPerms
public import BrownianMap.Triangulations.SplitMetric
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.ScoopAuxSplitBase
import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxReconstruction
import all BGW.RandomMaps.LabelledMobileAuxInverseIncidence
import all BGW.RandomMaps.LabelledMobileAuxFaceDegree
import all BGW.RandomMaps.LabelledMobile
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Adding a midpoint to each flat edge

Subdividing every flat edge of a pointed triangulation gives a bipartite planar map whose marked
vertices are the midpoints.
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps Equiv.Perm

namespace BrownianMap.TriCoding

noncomputable section

private lemma exists_flat_dart_of_isRight {k : ℕ} (R : RawPointedPlanarMap k)
    (x : Dart k ⊕ {d // flat R d}) (hx : x.isRight = true) :
    ∃ d, x = .inr d := by
  cases x with
  | inl d => exact (Bool.false_ne_true hx).elim
  | inr d => exact ⟨d, rfl⟩

private lemma card_flat_darts {k : ℕ} (R : RawPointedPlanarMap k) :
    let g : Equiv.Perm {d : Dart k // flat R d} :=
      R.rotation.edge.subtypePerm (flat_edge_iff R)
    Nat.card {d : Dart k // flat R d} = 2 * Nat.card (OrbitClass g) := by
  intro g
  refine card_eq_two_mul_card_orbitClass g ?_ ?_
  · intro x h
    have hv : R.rotation.edge x.1 = x.1 := congrArg Subtype.val h
    exact R.rotation.edge_fixedPointFree x.1 hv
  · intro x
    apply Subtype.ext
    exact R.rotation.edge_involutive x.1

private lemma dist_origin_edge_le {k : ℕ} (R : RawPointedPlanarMap k) (d : Dart k) :
    let G := planarGraph R.rotation
    let v := orbit R.rotation.vertex d
    let w := orbit R.rotation.vertex (R.rotation.edge d)
    G.dist w R.point ≤ G.dist v R.point + 1 ∧
      G.dist v R.point ≤ G.dist w R.point + 1 := by
  dsimp only
  let G := planarGraph R.rotation
  let v := orbit R.rotation.vertex d
  let w := orbit R.rotation.vertex (R.rotation.edge d)
  change G.dist w R.point ≤ G.dist v R.point + 1 ∧
    G.dist v R.point ≤ G.dist w R.point + 1
  by_cases hvw : v = w
  · rw [← hvw]
    exact ⟨Nat.le_succ _, Nat.le_succ _⟩
  · have hadj : G.Adj v w := by
      unfold G planarGraph
      exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hvw, Or.inl ⟨d, rfl, rfl⟩⟩
    have hdist : G.dist v w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    constructor
    · have h1 := hadj.symm.reachable.dist_triangle_left R.point
      have hwv : G.dist w v = 1 := by
        rw [SimpleGraph.dist_comm]
        exact hdist
      calc
        G.dist w R.point ≤ G.dist w v + G.dist v R.point := h1
        _ = G.dist v R.point + 1 := by rw [hwv, add_comm]
    · have h2 := hadj.reachable.dist_triangle_left R.point
      calc
        G.dist v R.point ≤ G.dist v w + G.dist w R.point := h2
        _ = G.dist w R.point + 1 := by rw [hdist, add_comm]

private lemma sameCycle_card_two {D : Type*} [Finite D] (f : Equiv.Perm D) (x : D)
    (hne : f x ≠ x) (hinv : f (f x) = x) :
    Nat.card {y : D // f.SameCycle x y} = 2 := by
  classical
  let a : {y : D // f.SameCycle x y} := ⟨x, Equiv.Perm.SameCycle.refl f x⟩
  have hfx : f.SameCycle x (f x) := ⟨1, by simp⟩
  let b : {y : D // f.SameCycle x y} := ⟨f x, hfx⟩
  have hba : b ≠ a := by
    intro h
    exact hne (congrArg Subtype.val h)
  have huniq : ∀ y : {y : D // f.SameCycle x y}, y ≠ a → y = b := by
    rintro ⟨z, hz⟩ hza
    obtain ⟨n, hn⟩ := hz.exists_nat_pow_eq
    have hpow : ∀ n : ℕ, (f ^ n) x = x ∨ (f ^ n) x = f x := by
      intro n
      induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with h | h
        · exact Or.inr (by rw [h])
        · exact Or.inl (by rw [h, hinv])
    rcases hpow n with h | h
    · rw [hn] at h
      exact False.elim (hza (Subtype.ext h))
    · rw [hn] at h
      exact Subtype.ext h
  exact (Nat.card_eq_two_iff' a).2 ⟨b, hba, huniq⟩

private lemma decide_mod_two_eq_one_succ (a : ℕ) :
    decide ((a + 1) % 2 = 1) = !decide (a % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h, Nat.add_mod]

private lemma pow_three_of_sameCycle_card_three {D : Type*} [Finite D] (f : Equiv.Perm D) (x : D)
    (hcard : Nat.card {y : D // f.SameCycle x y} = 3) :
    f (f (f x)) = x := by
  classical
  let S : Set D := {y | f.SameCycle x y}
  have hS : S.ncard = 3 := by
    change ({y : D | f.SameCycle x y} : Set D).ncard = 3
    exact hcard
  have h01 : x ≠ f x := by
    intro h
    have hfx : f x = x := h.symm
    have hsub : S = {x} := by
      ext y
      constructor
      · intro hy
        obtain ⟨n, hn⟩ := hy.exists_nat_pow_eq
        have hpow : ∀ n : ℕ, (f ^ n) x = x := by
          intro n
          induction n with
          | zero => simp
          | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfx]
        rw [← hn, hpow n]
        exact Set.mem_singleton x
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨0, rfl⟩
    rw [hsub] at hS
    simp at hS
  have h02 : x ≠ f (f x) := by
    intro h
    have hf2 : f (f x) = x := h.symm
    have hsub : S ⊆ {x, f x} := by
      intro y hy
      obtain ⟨n, hn⟩ := hy.exists_nat_pow_eq
      have hpow : ∀ n : ℕ, (f ^ n) x = x ∨ (f ^ n) x = f x := by
        intro n
        induction n with
        | zero => exact Or.inl rfl
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with h' | h'
          · exact Or.inr (by rw [h'])
          · exact Or.inl (by rw [h', hf2])
      rw [← hn]
      rcases hpow n with h' | h' <;> simp [h']
    have hle1 : S.ncard ≤ ({x, f x} : Set D).ncard := Set.ncard_le_ncard hsub
    have hle2 : ({x, f x} : Set D).ncard ≤ 2 := by
      have := Set.ncard_insert_le x ({f x} : Set D)
      simpa using this
    omega
  have h12 : f x ≠ f (f x) := by
    intro h
    exact h01 (f.injective h)
  let T : Set D := {x, f x, f (f x)}
  have hT : T.ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨x, f x, f (f x), h01, h02, h12, rfl⟩
  have hTS : T ⊆ S := by
    intro y hy
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simp⟩
    · exact ⟨(2 : ℤ), by simp [pow_succ]⟩
  have hST : S = T := by
    refine (Set.eq_of_subset_of_ncard_le hTS ?_).symm
    omega
  have hmem : f (f (f x)) ∈ S := ⟨(3 : ℤ), by simp [pow_succ]⟩
  rw [hST] at hmem
  simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h
  · exact h
  · have h' : f (f x) = x := f.injective h
    exact False.elim (h02 h'.symm)
  · have h1 : f (f x) = f x := f.injective h
    have h2 : f x = x := f.injective h1
    exact False.elim (h01 h2.symm)

private lemma face_flat_count {k : ℕ} (R : RawPointedPlanarMap k)
    (hR : IsTriangulated R.rotation) (d0 : Dart k) :
    let count := Nat.card {d : Dart k // flat R d ∧
      orbit (R.rotation.edge.trans R.rotation.vertex) d =
        orbit (R.rotation.edge.trans R.rotation.vertex) d0}
    (count = 1 ∨ count = 3) ∧
      (count = 3 → ∀ d : Dart k,
        orbit (R.rotation.edge.trans R.rotation.vertex) d =
          orbit (R.rotation.edge.trans R.rotation.vertex) d0 → flat R d) := by
  classical
  intro count
  let ψ : Equiv.Perm (Dart k) := R.rotation.edge.trans R.rotation.vertex
  let Fset : Set (Dart k) := {d | orbit ψ d = orbit ψ d0}
  let T : Set (Dart k) := {d0, ψ d0, ψ (ψ d0)}
  let Bset : Set (Dart k) := {d | flat R d ∧ orbit ψ d = orbit ψ d0}
  have hcardF : Nat.card {d : Dart k // orbit ψ d = orbit ψ d0} = 3 := by
    have h := hR (orbit R.rotation.facePerm d0)
    simpa [ψ, PlanarRotationSystem.faceDegree, PlanarRotationSystem.facePerm] using h
  have hFset : Fset.ncard = 3 := by
    change ({d : Dart k | orbit ψ d = orbit ψ d0} : Set (Dart k)).ncard = 3
    exact hcardF
  have hcardSC : Nat.card {y : Dart k // ψ.SameCycle d0 y} = 3 := by
    let e : {y : Dart k // ψ.SameCycle d0 y} ≃
        {d : Dart k // orbit ψ d = orbit ψ d0} :=
      Equiv.subtypeEquivRight (fun y => by
        rw [orbit_eq_iff_sameCycle]
        exact ⟨fun h => h.symm, fun h => h.symm⟩)
    rw [Nat.card_congr e]
    exact hcardF
  have hψ3 : ψ (ψ (ψ d0)) = d0 := pow_three_of_sameCycle_card_three ψ d0 hcardSC
  have hFT : Fset ⊆ T := by
    intro d hd
    have hsc : ψ.SameCycle d0 d := by
      rw [← orbit_eq_iff_sameCycle]
      exact hd.symm
    obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    have hpow : ∀ n : ℕ, (ψ ^ n) d0 ∈ T := by
      intro n
      induction n with
      | zero => simp [T]
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at ih ⊢
        rcases ih with h' | h' | h'
        · rw [h']; exact Or.inr (Or.inl rfl)
        · rw [h']; exact Or.inr (Or.inr rfl)
        · rw [h']; exact Or.inl hψ3
    rw [← hn]
    exact hpow n
  let oldDist : Dart k → ℕ := fun d =>
    (planarGraph R.rotation).dist (orbit R.rotation.vertex d) R.point
  have hEdgeFace : ∀ d : Dart k, oldDist (R.rotation.edge d) = oldDist (ψ d) := by
    intro d
    simp only [oldDist, ψ]
    change (planarGraph R.rotation).dist
      (orbit R.rotation.vertex (R.rotation.edge d)) R.point =
      (planarGraph R.rotation).dist
        (orbit R.rotation.vertex (R.rotation.vertex (R.rotation.edge d))) R.point
    rw [orbit_perm_apply]
  let A := oldDist d0
  let B := oldDist (ψ d0)
  let C := oldDist (ψ (ψ d0))
  have hflat0 : flat R d0 ↔ A = B := by
    unfold flat
    change oldDist d0 = oldDist (R.rotation.edge d0) ↔ A = B
    rw [hEdgeFace d0]
  have hflat1 : flat R (ψ d0) ↔ B = C := by
    unfold flat
    change oldDist (ψ d0) = oldDist (R.rotation.edge (ψ d0)) ↔ B = C
    rw [hEdgeFace (ψ d0)]
  have hflat2 : flat R (ψ (ψ d0)) ↔ C = A := by
    unfold flat
    change oldDist (ψ (ψ d0)) = oldDist (R.rotation.edge (ψ (ψ d0))) ↔ C = A
    rw [hEdgeFace (ψ (ψ d0)), hψ3]
  have hle0 := dist_origin_edge_le R d0
  change oldDist (R.rotation.edge d0) ≤ oldDist d0 + 1 ∧
    oldDist d0 ≤ oldDist (R.rotation.edge d0) + 1 at hle0
  have hle1 := dist_origin_edge_le R (ψ d0)
  change oldDist (R.rotation.edge (ψ d0)) ≤ oldDist (ψ d0) + 1 ∧
    oldDist (ψ d0) ≤ oldDist (R.rotation.edge (ψ d0)) + 1 at hle1
  have hle2 := dist_origin_edge_le R (ψ (ψ d0))
  change oldDist (R.rotation.edge (ψ (ψ d0))) ≤ oldDist (ψ (ψ d0)) + 1 ∧
    oldDist (ψ (ψ d0)) ≤ oldDist (R.rotation.edge (ψ (ψ d0))) + 1 at hle2
  rw [hEdgeFace d0] at hle0
  rw [hEdgeFace (ψ d0)] at hle1
  rw [hEdgeFace (ψ (ψ d0)), hψ3] at hle2
  have hcases : (A = B ∧ B = C) ∨ (A = B ∧ B ≠ C ∧ C ≠ A) ∨
      (A ≠ B ∧ A = C) ∨ (A ≠ B ∧ B = C) := by
    by_cases hAB : A = B
    · by_cases hBC : B = C
      · exact Or.inl ⟨hAB, hBC⟩
      · right; left
        refine ⟨hAB, hBC, ?_⟩
        intro hCA
        exact hBC (hAB.symm.trans hCA.symm)
    · have hACorBC : A = C ∨ B = C := by omega
      rcases hACorBC with hAC | hBC
      · exact Or.inr (Or.inr (Or.inl ⟨hAB, hAC⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hAB, hBC⟩))
  have hcount : count = Bset.ncard := by
    change Nat.card {d : Dart k // flat R d ∧ orbit ψ d = orbit ψ d0} =
      ({d : Dart k | flat R d ∧ orbit ψ d = orbit ψ d0} : Set (Dart k)).ncard
    rfl
  have hcount13 : Bset.ncard = 1 ∨ Bset.ncard = 3 := by
    rcases hcases with ⟨hAB, hBC⟩ | ⟨hAB, hBCne, hCAne⟩ |
        ⟨hABne, hAC⟩ | ⟨hABne, hBC⟩
    · right
      have hBset : Bset = Fset := by
        ext d
        constructor
        · intro hd; exact hd.2
        · intro hd
          refine ⟨?_, hd⟩
          have hdT : d = d0 ∨ d = ψ d0 ∨ d = ψ (ψ d0) := hFT hd
          rcases hdT with rfl | rfl | rfl
          · exact hflat0.mpr hAB
          · exact hflat1.mpr hBC
          · exact hflat2.mpr (hBC.symm.trans hAB.symm)
      rw [hBset]
      exact hFset
    · left
      have hBset : Bset = {d0} := by
        ext d
        constructor
        · intro hd
          have hdT : d = d0 ∨ d = ψ d0 ∨ d = ψ (ψ d0) := hFT hd.2
          rw [Set.mem_singleton_iff]
          rcases hdT with rfl | rfl | rfl
          · rfl
          · exact False.elim (hBCne (hflat1.mp hd.1))
          · exact False.elim (hCAne (hflat2.mp hd.1))
        · intro hd
          rw [Set.mem_singleton_iff] at hd
          subst hd
          exact ⟨hflat0.mpr hAB, rfl⟩
      rw [hBset]
      simp
    · left
      have hBset : Bset = {ψ (ψ d0)} := by
        ext d
        constructor
        · intro hd
          have hdT : d = d0 ∨ d = ψ d0 ∨ d = ψ (ψ d0) := hFT hd.2
          rw [Set.mem_singleton_iff]
          rcases hdT with rfl | rfl | rfl
          · exact False.elim (hABne (hflat0.mp hd.1))
          · have hBCeq : B = C := hflat1.mp hd.1
            exact False.elim (hABne (hBCeq.trans hAC.symm).symm)
          · rfl
        · intro hd
          rw [Set.mem_singleton_iff] at hd
          subst hd
          have horb : orbit ψ (ψ (ψ d0)) = orbit ψ d0 := by
            rw [orbit_perm_apply, orbit_perm_apply]
          exact ⟨hflat2.mpr hAC.symm, horb⟩
      rw [hBset]
      simp
    · left
      have hBset : Bset = {ψ d0} := by
        ext d
        constructor
        · intro hd
          have hdT : d = d0 ∨ d = ψ d0 ∨ d = ψ (ψ d0) := hFT hd.2
          rw [Set.mem_singleton_iff]
          rcases hdT with rfl | rfl | rfl
          · exact False.elim (hABne (hflat0.mp hd.1))
          · rfl
          · have hCA : C = A := hflat2.mp hd.1
            exact False.elim (hABne (hBC.trans hCA).symm)
        · intro hd
          rw [Set.mem_singleton_iff] at hd
          subst hd
          exact ⟨hflat1.mpr hBC, orbit_perm_apply ψ d0⟩
      rw [hBset]
      simp
  refine ⟨?_, ?_⟩
  · rw [hcount]
    exact hcount13
  · intro hcount3 d hd
    rw [hcount] at hcount3
    have hBsub : Bset ⊆ Fset := fun x hx => hx.2
    have hBeq : Bset = Fset :=
      Set.eq_of_subset_of_ncard_le hBsub (by omega)
    have hdB : d ∈ Bset := by
      have hdF : d ∈ Fset := hd
      rwa [← hBeq] at hdF
    exact hdB.1

/-- Adding a midpoint to every flat edge of a pointed triangulation gives a marked bipartite
map with `n` original vertices, whose faces have degree four or six and which splits the
triangulation. -/
theorem subdivide {n : ℕ} (hn : 3 ≤ n) (R : Tri n) (hR : Valid R) :
    ∃ (m : ℕ) (B : Bip m) (M : BV B → Prop), Good n B M ∧ Nonempty (Split R B M) := by
  classical
  let k := 3 * (n - 2)
  let E := Dart k ⊕ {d : Dart k // flat R d}
  let M0 : E → Prop := fun d => d.isRight = true
  obtain ⟨α, σ, i, hSP, hαne, hi_val, hαinr, hαflat⟩ := cutPerms R
  have hα_inl_of_flat : ∀ {x : Dart k} (hx : flat R x),
      α (.inl x) = .inr ⟨x, hx⟩ := by
    intro x hx
    have hright : (α (.inl x)).isRight = true := (hαflat x).2 hx
    obtain ⟨y, hy⟩ := exists_flat_dart_of_isRight R (α (.inl x)) hright
    have hinv := hSP.invol (.inl x)
    rw [hy, hαinr y] at hinv
    have hyx : y.1 = x := Sum.inl.inj hinv
    have hyeq : y = ⟨x, hx⟩ := Subtype.ext hyx
    rw [hy, hyeq]
  have hα_inl_of_not_flat : ∀ {x : Dart k} (hx : ¬ flat R x),
      α (.inl x) = .inl (R.rotation.edge x) := by
    intro x hx
    have hnotM : ¬ M0 (α (i x).1) := by
      rw [hi_val x]
      intro h
      exact hx ((hαflat x).mp h)
    have hdir := hSP.direct x hnotM
    rw [hi_val (R.rotation.edge x), hi_val x] at hdir
    exact hdir.symm
  have hsigma_inl : ∀ x : Dart k, σ (.inl x) = .inl (R.rotation.vertex x) := by
    intro x
    have h := hSP.turn x
    rw [hi_val x, hi_val (R.rotation.vertex x)] at h
    exact h.symm
  have hsigma_inr : ∀ x : {d : Dart k // flat R d},
      σ (.inr x) = .inr ⟨R.rotation.edge x.1, (flat_edge_iff R x.1).mpr x.2⟩ := by
    intro x
    have hmarked : M0 (σ (.inr x)) :=
      (hSP.sigma_marked_iff (.inr x)).2 (by simp)
    obtain ⟨y, hy⟩ := exists_flat_dart_of_isRight R (σ (.inr x)) hmarked
    have hαi : α (i x.1).1 = .inr x := by
      rw [hi_val x.1]
      exact hα_inl_of_flat x.2
    have hacc := hSP.across x.1 (by rw [hαi]; change (true : Bool) = true; rfl)
    rw [hi_val (R.rotation.edge x.1), hαi, hy, hαinr y] at hacc
    have hyeq : y = ⟨R.rotation.edge x.1, (flat_edge_iff R x.1).mpr x.2⟩ :=
      Subtype.ext (Sum.inl.inj hacc).symm
    rw [hy, hyeq]
  let gF : Equiv.Perm {d : Dart k // flat R d} :=
    R.rotation.edge.subtypePerm (flat_edge_iff R)
  let F := Nat.card (OrbitClass gF)
  let m := k + F
  have hFcard : Nat.card {d : Dart k // flat R d} = 2 * F := by
    have h := card_flat_darts R
    change Nat.card {d : Dart k // flat R d} = 2 * Nat.card (OrbitClass gF) at h
    exact h
  have hEcard : Nat.card E = 2 * m := by
    change Nat.card (Dart k ⊕ {d : Dart k // flat R d}) = 2 * (k + F)
    rw [Nat.card_sum, Nat.card_fin]
    omega
  let oldDist : Dart k → ℕ := fun d =>
    (planarGraph R.rotation).dist (orbit R.rotation.vertex d) R.point
  let baseColor : Dart k → Bool := fun d => decide (oldDist d % 2 = 1)
  let c : E → Bool := fun y =>
    match y with
    | .inl d => baseColor d
    | .inr x => !baseColor x.1
  have hbase_edge : ∀ d : Dart k, ¬ flat R d → baseColor (R.rotation.edge d) = !baseColor d := by
    intro d hd
    have hle := dist_origin_edge_le R d
    change oldDist (R.rotation.edge d) ≤ oldDist d + 1 ∧
      oldDist d ≤ oldDist (R.rotation.edge d) + 1 at hle
    have hne : oldDist d ≠ oldDist (R.rotation.edge d) := fun h => hd h
    have hcases : oldDist (R.rotation.edge d) = oldDist d + 1 ∨
        oldDist d = oldDist (R.rotation.edge d) + 1 := by omega
    rcases hcases with hc | hc
    · simp only [baseColor]
      rw [hc, decide_mod_two_eq_one_succ]
    · simp only [baseColor]
      rw [hc, decide_mod_two_eq_one_succ]
      simp
  have hc_alpha : ∀ y : E, c (α y) = !c y := by
    intro y
    cases y with
    | inl d =>
      by_cases hd : flat R d
      · rw [hα_inl_of_flat hd]
      · rw [hα_inl_of_not_flat hd]
        exact hbase_edge d hd
    | inr x =>
      rw [hαinr x]
      simp [c, baseColor]
  have hc_sigma : ∀ y : E, c (σ y) = c y := by
    intro y
    cases y with
    | inl d =>
      rw [hsigma_inl d]
      have hvert : oldDist (R.rotation.vertex d) = oldDist d := by
        simp only [oldDist, orbit_perm_apply]
      simp [c, baseColor, hvert]
    | inr x =>
      rw [hsigma_inr x]
      have hflat : oldDist (R.rotation.edge x.1) = oldDist x.1 := by
        exact (show oldDist x.1 = oldDist (R.rotation.edge x.1) from x.2).symm
      simp [c, baseColor, hflat]
  have hMcard : Nat.card {y : E // M0 y} = 2 * F := by
    let eqv : {y : E // M0 y} ≃ {d : Dart k // flat R d} :=
      { toFun := fun y =>
          match h : y.1 with
          | .inl _ => False.elim (Bool.false_ne_true (by simpa [M0, h] using y.2))
          | .inr d => ⟨d.1, d.2⟩
        invFun := fun d => ⟨.inr ⟨d.1, d.2⟩, by simp [M0]⟩
        left_inv := by
          rintro ⟨y, hy⟩
          cases y with
          | inl d => exact absurd hy (by change ¬ ((false : Bool) = true); simp)
          | inr d => rfl
        right_inv := by
          rintro ⟨d, hd⟩
          rfl }
    rw [Nat.card_congr eqv, hFcard]
  have hVert : Nat.card (OrbitClass σ) =
      Nat.card (OrbitClass R.rotation.vertex) + F := by
    have hv := hSP.vertices
    rw [hMcard] at hv
    omega
  obtain ⟨Fface, hFface_orbit, hFface⟩ := hSP.faces
  have hFaceCount : Nat.card (OrbitClass (α.trans σ)) =
      Nat.card (OrbitClass (R.rotation.edge.trans R.rotation.vertex)) :=
    (Nat.card_congr Fface).symm
  have hEuler : Nat.card (OrbitClass σ) + Nat.card (OrbitClass (α.trans σ)) = m + 2 := by
    have hRgenus := R.rotation.genus_zero
    rw [hVert, hFaceCount]
    omega
  have hconn : RotationConnected α σ := hSP.connected_iff.2 R.rotation.connected
  obtain ⟨R0, e, hedge, hvertex⟩ :=
    bipOfPerms α σ hEcard hSP.invol hαne hconn hEuler c hc_alpha hc_sigma
  obtain ⟨p, hp⟩ := Quotient.exists_rep R.point
  let B : Bip m :=
    { rotation := R0
      rootDart := e (.inl R.rootDart)
      point := orbit R0.vertex (e (.inl p)) }
  let M : BV B → Prop := fun v =>
    ∃ x : {d : Dart k // flat R d}, v = orbit R0.vertex (e (.inr x))
  have hM_src_iff : ∀ y : E, M (src B (e y)) ↔ M0 y := by
    intro y
    change (∃ x : {d : Dart k // flat R d},
      orbit R0.vertex (e y) = orbit R0.vertex (e (.inr x))) ↔ M0 y
    constructor
    · rintro ⟨x, hx⟩
      have hsc : R0.vertex.SameCycle (e y) (e (.inr x)) :=
        (orbit_eq_iff_sameCycle R0.vertex _ _).1 hx
      have hsc' : σ.SameCycle y (.inr x) :=
        (sameCycle_iff_of_conj e hvertex y (.inr x)).1 hsc
      exact (iff_of_sameCycle_of_invariant σ M0 hSP.sigma_marked_iff hsc').2
        (by change (true : Bool) = true; rfl)
    · intro hy
      obtain ⟨x, hx⟩ := exists_flat_dart_of_isRight R y hy
      refine ⟨x, ?_⟩
      rw [hx]
  have hToKeep : ∀ d : Dart k, ¬ M (src B (e (i d).1)) := by
    intro d
    rw [hM_src_iff]
    exact (i d).2
  have hInvKeep : ∀ z : {d : Dart m // ¬ M (src B d)}, ¬ M0 (e.symm z.1) := by
    intro z hy
    apply z.2
    have h := (hM_src_iff (e.symm z.1)).2 hy
    rwa [e.apply_symm_apply] at h
  let keep : Dart k ≃ {d : Dart m // ¬ M (src B d)} :=
    { toFun := fun d => ⟨e (i d).1, hToKeep d⟩
      invFun := fun z => i.symm ⟨e.symm z.1, hInvKeep z⟩
      left_inv := by
        intro d
        dsimp only
        have hsub : (⟨e.symm (e (i d).1), hInvKeep ⟨e (i d).1, hToKeep d⟩⟩ :
            {y : E // ¬ M0 y}) = i d :=
          Subtype.ext (e.symm_apply_apply (i d).1)
        rw [hsub, i.symm_apply_apply]
      right_inv := by
        intro z
        apply Subtype.ext
        dsimp only
        have hval := congrArg Subtype.val
          (i.apply_symm_apply (⟨e.symm z.1, hInvKeep z⟩ : {y : E // ¬ M0 y}))
        dsimp only at hval
        rw [hval, e.apply_symm_apply] }
  have keep_val : ∀ d : Dart k, (keep d).1 = e (.inl d) := by
    intro d
    dsimp [keep]
    rw [hi_val d]
  have hInlOrbit : ∀ a b : Dart k,
      orbit σ (.inl a) = orbit σ (.inl b) ↔
        orbit R.rotation.vertex a = orbit R.rotation.vertex b := by
    intro a b
    have h := orbit_eq_iff_of_injective (f := R.rotation.vertex) (g := σ) (j := Sum.inl)
      (by intro x y hxy; exact Sum.inl.inj hxy) (fun x => (hsigma_inl x).symm) a b
    simpa [orbit_eq_iff_sameCycle] using h
  let s : Split R B M :=
    { keep := keep
      root := by
        dsimp [B]
        rw [keep_val]
      point := by
        intro d
        rw [← hp, keep_val]
        dsimp [B, src]
        change orbit R.rotation.vertex d = orbit R.rotation.vertex p ↔
          orbit R0.vertex (e (.inl d)) = orbit R0.vertex (e (.inl p))
        exact (hInlOrbit d p).symm.trans
          (orbit_eq_iff_of_injective (f := σ) (g := R0.vertex) (j := e) e.injective hvertex
            (.inl d) (.inl p)).symm
      turn := by
        intro d
        rw [keep_val (R.rotation.vertex d), keep_val d]
        dsimp [B]
        rw [← hvertex (.inl d), hsigma_inl d]
      direct := by
        intro d hnotM
        have hR0 : B.rotation.edge (keep d).1 = e (α (.inl d)) := by
          dsimp [B]
          rw [keep_val d]
          exact (hedge (.inl d)).symm
        have hnotM' : ¬ M (src B (e (α (.inl d)))) := by
          rwa [hR0] at hnotM
        have hnotM0 : ¬ (α (.inl d)).isRight = true :=
          fun h => hnotM' ((hM_src_iff (α (.inl d))).2 h)
        have hdir := hSP.direct d (by simpa [hi_val d] using hnotM0)
        rw [hi_val (R.rotation.edge d), hi_val d] at hdir
        rw [keep_val (R.rotation.edge d), keep_val d]
        dsimp [B]
        rw [← hedge (.inl d), ← hdir]
      across := by
        intro d hM
        have hR0 : B.rotation.edge (keep d).1 = e (α (.inl d)) := by
          dsimp [B]
          rw [keep_val d]
          exact (hedge (.inl d)).symm
        have hM' : M (src B (e (α (.inl d)))) := by
          rwa [hR0] at hM
        have hM0 : (α (.inl d)).isRight = true :=
          (hM_src_iff (α (.inl d))).1 hM'
        have hacc := hSP.across d (by simpa [hi_val d] using hM0)
        rw [hi_val d, hi_val (R.rotation.edge d)] at hacc
        rw [keep_val (R.rotation.edge d), keep_val d]
        dsimp [B]
        rw [← hedge (.inl d), ← hvertex (α (.inl d)), ← hedge (σ (α (.inl d)))]
        exact congrArg e hacc }
  have hPoint : ¬ M B.point := by
    change ¬ (∃ x : {d : Dart k // flat R d},
      orbit R0.vertex (e (.inl p)) = orbit R0.vertex (e (.inr x)))
    rintro ⟨x, hx⟩
    have hsc : R0.vertex.SameCycle (e (.inl p)) (e (.inr x)) :=
      (orbit_eq_iff_sameCycle R0.vertex _ _).1 hx
    have hsc' : σ.SameCycle (.inl p) (.inr x) :=
      (sameCycle_iff_of_conj e hvertex (.inl p) (.inr x)).1 hsc
    have hM0p : ¬ M0 (.inl p) := by simp [M0]
    exact hM0p
      ((iff_of_sameCycle_of_invariant σ M0 hSP.sigma_marked_iff hsc').2
        (by change (true : Bool) = true; rfl))
  have hDegree : ∀ v : BV B, M v → Nat.card {d : Dart m // src B d = v} = 2 := by
    intro v hv
    rcases hv with ⟨x0, rfl⟩
    let f1 : {d : Dart m // src B d = orbit R0.vertex (e (.inr x0))} ≃
        {y : E // orbit R0.vertex (e y) = orbit R0.vertex (e (.inr x0))} :=
      e.symm.subtypeEquiv (fun d => by
        rw [e.apply_symm_apply]
        rfl)
    let f2 : {y : E // orbit R0.vertex (e y) = orbit R0.vertex (e (.inr x0))} ≃
        {y : E // orbit σ y = orbit σ (.inr x0)} :=
      Equiv.subtypeEquivRight (fun y => by
        rw [orbit_eq_iff_sameCycle, sameCycle_iff_of_conj e hvertex,
          ← orbit_eq_iff_sameCycle])
    let f3 : {y : E // orbit σ y = orbit σ (.inr x0)} ≃
        {y : E // σ.SameCycle (.inr x0) y} :=
      Equiv.subtypeEquivRight (fun y => by
        rw [orbit_eq_iff_sameCycle]
        exact ⟨fun h => h.symm, fun h => h.symm⟩)
    rw [Nat.card_congr f1, Nat.card_congr f2, Nat.card_congr f3]
    exact sameCycle_card_two σ (.inr x0) (hSP.two (.inr x0) (by simp)).1
      (hSP.two (.inr x0) (by simp)).2
  have hSeparate : ∀ d : Dart m, M (src B d) →
      ¬ M (src B (B.rotation.edge d)) := by
    intro d hd
    let y := e.symm d
    have hdy : d = e y := (e.apply_symm_apply d).symm
    have hM0y : M0 y := by
      apply (hM_src_iff y).1
      rwa [hdy] at hd
    have hnot := hSP.separate y hM0y
    intro hMd
    have hMd' : M (src B (e (α y))) := by
      rw [hdy, ← hedge y] at hMd
      exact hMd
    exact hnot ((hM_src_iff (α y)).1 hMd')
  have hTest : FlatTest s := by
    intro d
    have hR0 : B.rotation.edge (keep d).1 = e (α (.inl d)) := by
      dsimp [B]
      rw [keep_val d]
      exact (hedge (.inl d)).symm
    rw [hR0, hM_src_iff]
    exact (hαflat d).symm
  let hInserted : Inserted s :=
    { point := hPoint
      degree := hDegree
      separate := hSeparate
      test := hTest }
  let md : MetricData s := splitMetric s (Or.inl hInserted)
  have hRoot : ¬ M (src B B.rootDart) := by
    change ¬ M (src B (e (.inl R.rootDart)))
    rw [hM_src_iff]
    simp [M0]
  have hOpp : ¬ M (src B (B.rotation.edge B.rootDart)) := by
    change ¬ M (src B (R0.edge (e (.inl R.rootDart))))
    rw [← hedge (.inl R.rootDart), hM_src_iff]
    intro hM
    exact hR.2 ((hαflat R.rootDart).mp hM)
  have hOriginals : Nat.card {v : BV B // ¬ M v} = n := by
    obtain ⟨ev, -, -, -⟩ := md.vertices
    rw [← Nat.card_congr ev]
    exact card_vertex_of_isTriangulated hn R.rotation hR.1
  have hFaces : ∀ f : BF B,
      (faceDegree f = 4 ∧ ∃! d, incident B f d ∧ M (src B d)) ∨
      (faceDegree f = 6 ∧ ∀ d, incident B f d → M (src B d)) := by
    have hface_e : ∀ y : E, facePerm R0 (e y) = e ((α.trans σ) y) := by
      intro y
      change R0.vertex (R0.edge (e y)) = e (σ (α y))
      rw [← hedge y, ← hvertex (α y)]
    let eF : OrbitClass (α.trans σ) ≃ BF B := orbitEquivOfConj e (fun y => (hface_e y).symm)
    have hfaceDegTrans : ∀ c : OrbitClass (α.trans σ),
        faceDegree (eF c) = Nat.card {y : E // orbit (α.trans σ) y = c} := by
      intro c
      induction c using Quotient.inductionOn with
      | _ y0 =>
        dsimp only [faceDegree, eF, orbitEquivOfConj]
        change Nat.card {d : Dart m // orbit (facePerm R0) d =
            orbit (facePerm R0) (e y0)} =
          Nat.card {y : E // orbit (α.trans σ) y = orbit (α.trans σ) y0}
        refine Nat.card_congr (e.symm.subtypeEquiv ?_)
        intro d
        have h := orbit_eq_iff_of_injective (f := α.trans σ) (g := facePerm R0) (j := e)
          e.injective (fun y => (hface_e y).symm) (e.symm d) y0
        simpa using h
    have eF_orbit : ∀ y : E,
        eF (orbit (α.trans σ) y) = orbit (facePerm R0) (e y) := by
      intro y
      dsimp [eF, orbitEquivOfConj]
      rfl
    have hRightFace_e : ∀ y : E,
        rightFace B (e y) = eF (orbit (α.trans σ) (α y)) := by
      intro y
      rw [eF_orbit (α y)]
      unfold rightFace
      dsimp [B]
      rw [← hedge y]
    have hφ_inl_edge : ∀ (d : Dart k) (hd : flat R d),
        (α.trans σ) (.inl (R.rotation.edge d)) = .inr ⟨d, hd⟩ := by
      intro d hd
      have hflatedge : flat R (R.rotation.edge d) := (flat_edge_iff R d).mpr hd
      change σ (α (.inl (R.rotation.edge d))) = .inr ⟨d, hd⟩
      rw [hα_inl_of_flat hflatedge, hsigma_inr ⟨R.rotation.edge d, hflatedge⟩]
      apply congrArg Sum.inr
      apply Subtype.ext
      exact R.rotation.edge_involutive d
    have hRightFace_inl : ∀ d : Dart k,
        rightFace B (e (.inl d)) =
          eF (Fface (orbit (R.rotation.edge.trans R.rotation.vertex) (R.rotation.edge d))) := by
      intro d
      rw [hRightFace_e (.inl d)]
      apply congrArg eF
      rw [hFface_orbit (R.rotation.edge d), hi_val (R.rotation.edge d)]
      by_cases hd : flat R d
      · rw [hα_inl_of_flat hd, ← hφ_inl_edge d hd]
        exact orbit_perm_apply (α.trans σ) (.inl (R.rotation.edge d))
      · rw [hα_inl_of_not_flat hd]
    have hRightFace_inr : ∀ x : {d : Dart k // flat R d},
        rightFace B (e (.inr x)) =
          eF (Fface (orbit (R.rotation.edge.trans R.rotation.vertex) x.1)) := by
      intro x
      rw [hRightFace_e (.inr x)]
      apply congrArg eF
      rw [hFface_orbit x.1, hi_val x.1, hαinr x]
    have hOldDeg : ∀ d0 : Dart k,
        Nat.card {d : Dart k // orbit (R.rotation.edge.trans R.rotation.vertex) d =
          orbit (R.rotation.edge.trans R.rotation.vertex) d0} = 3 := by
      intro d0
      change R.rotation.faceDegree (orbit (R.rotation.edge.trans R.rotation.vertex) d0) = 3
      exact hR.1 (orbit (R.rotation.edge.trans R.rotation.vertex) d0)
    have hNewMarkedCard : ∀ d0 : Dart k,
        Nat.card {y : E // M0 y ∧ orbit (α.trans σ) y =
            Fface (orbit (R.rotation.edge.trans R.rotation.vertex) d0)} =
          Nat.card {d : Dart k // flat R d ∧
            orbit (R.rotation.edge.trans R.rotation.vertex) d =
              orbit (R.rotation.edge.trans R.rotation.vertex) d0} := by
      intro d0
      let NewM := {y : E // M0 y ∧ orbit (α.trans σ) y =
          Fface (orbit (R.rotation.edge.trans R.rotation.vertex) d0)}
      let OldF := {d : Dart k // flat R d ∧
          orbit (R.rotation.edge.trans R.rotation.vertex) d =
            orbit (R.rotation.edge.trans R.rotation.vertex) d0}
      let toOld : NewM → OldF := by
        intro y
        match h : y.1 with
        | .inl d => exact False.elim (Bool.false_ne_true (by simpa [M0, h] using y.2.1))
        | .inr x =>
          let d : Dart k := R.rotation.edge x.1
          have hflatd : flat R d := (flat_edge_iff R x.1).mpr x.2
          refine ⟨d, hflatd, ?_⟩
          apply Fface.injective
          rw [hFface_orbit d, hFface_orbit d0, hi_val d, hi_val d0]
          have hφ := hφ_inl_edge x.1 x.2
          have hy : y.1 = .inr x := h
          calc
            orbit (α.trans σ) (.inl d) = orbit (α.trans σ) (.inr x) := by
              rw [← hφ]
              exact (orbit_perm_apply (α.trans σ) (.inl d)).symm
            _ = orbit (α.trans σ) y.1 := by rw [hy]
            _ = Fface (orbit (R.rotation.edge.trans R.rotation.vertex) d0) := y.2.2
            _ = orbit (α.trans σ) (.inl d0) := by
              rw [hFface_orbit d0, hi_val d0]
      let ofOld : OldF → NewM := by
        intro d
        let x' : {d : Dart k // flat R d} :=
          ⟨R.rotation.edge d.1, (flat_edge_iff R d.1).mpr d.2.1⟩
        refine ⟨.inr x', by change (true : Bool) = true; rfl, ?_⟩
        have hφ : (α.trans σ) (.inl d.1) = .inr x' := by
          change σ (α (.inl d.1)) = .inr x'
          rw [hα_inl_of_flat d.2.1, hsigma_inr ⟨d.1, d.2.1⟩]
        calc
          orbit (α.trans σ) (.inr x') =
              orbit (α.trans σ) ((α.trans σ) (.inl d.1)) := by rw [hφ]
          _ = orbit (α.trans σ) (.inl d.1) :=
            orbit_perm_apply (α.trans σ) (.inl d.1)
          _ = Fface (orbit (R.rotation.edge.trans R.rotation.vertex) d.1) := by
            rw [hFface_orbit d.1, hi_val d.1]
          _ = Fface (orbit (R.rotation.edge.trans R.rotation.vertex) d0) := by rw [d.2.2]
      refine Nat.card_congr
        { toFun := toOld
          invFun := ofOld
          left_inv := ?_
          right_inv := ?_ }
      · rintro ⟨y, hyM, hyOrb⟩
        cases y with
        | inl d => simp [M0] at hyM
        | inr x =>
          apply Subtype.ext
          dsimp [ofOld, toOld]
          apply congrArg Sum.inr
          apply Subtype.ext
          exact R.rotation.edge_involutive x.1
      · intro d
        apply Subtype.ext
        dsimp [ofOld, toOld]
        exact R.rotation.edge_involutive d.1
    have hIncMarkedToRight : ∀ fB : BF B,
        Nat.card {d : Dart m // incident B fB d ∧ M (src B d)} =
        Nat.card {y : E // M0 y ∧ rightFace B (e y) = fB} := by
      intro fB
      refine Nat.card_congr (e.symm.subtypeEquiv ?_)
      intro d
      constructor
      · rintro ⟨hinc, hM⟩
        have hyM : M0 (e.symm d) := by
          apply (hM_src_iff (e.symm d)).1
          rwa [e.apply_symm_apply]
        have hright : rightFace B (e (e.symm d)) = fB := by
          rw [e.apply_symm_apply]
          exact hinc.2
        exact ⟨hyM, hright⟩
      · rintro ⟨hyM, hright⟩
        have hM : M (src B d) := by
          have hMd := (hM_src_iff (e.symm d)).2 hyM
          rwa [e.apply_symm_apply] at hMd
        have hdesc : desc B d := md.down d hM
        have hright' : rightFace B d = fB := by
          rw [← e.apply_symm_apply d]
          exact hright
        exact ⟨⟨hdesc, hright'⟩, hM⟩
    have hRightMarkedCard : ∀ d0 : Dart k,
        Nat.card {y : E // M0 y ∧ rightFace B (e y) =
            eF (Fface (orbit (R.rotation.edge.trans R.rotation.vertex) d0))} =
          Nat.card {d : Dart k // flat R d ∧
            orbit (R.rotation.edge.trans R.rotation.vertex) d =
              orbit (R.rotation.edge.trans R.rotation.vertex) d0} := by
      intro d0
      have h1 : Nat.card {y : E // M0 y ∧ rightFace B (e y) =
            eF (Fface (orbit (R.rotation.edge.trans R.rotation.vertex) d0))} =
          Nat.card {x : {d : Dart k // flat R d} //
            orbit (R.rotation.edge.trans R.rotation.vertex) x.1 =
              orbit (R.rotation.edge.trans R.rotation.vertex) d0} := by
        let toX : {y : E // M0 y ∧ rightFace B (e y) =
              eF (Fface (orbit (R.rotation.edge.trans R.rotation.vertex) d0))} →
            {x : {d : Dart k // flat R d} //
              orbit (R.rotation.edge.trans R.rotation.vertex) x.1 =
                orbit (R.rotation.edge.trans R.rotation.vertex) d0} := by
          intro y
          match h : y.1 with
          | .inl d => exact False.elim (Bool.false_ne_true (by simpa [M0, h] using y.2.1))
          | .inr x =>
            refine ⟨x, ?_⟩
            have hright := y.2.2
            rw [h, hRightFace_inr x] at hright
            exact Fface.injective (eF.injective hright)
        let ofX : {x : {d : Dart k // flat R d} //
              orbit (R.rotation.edge.trans R.rotation.vertex) x.1 =
                orbit (R.rotation.edge.trans R.rotation.vertex) d0} →
            {y : E // M0 y ∧ rightFace B (e y) =
              eF (Fface (orbit (R.rotation.edge.trans R.rotation.vertex) d0))} := by
          intro x
          refine ⟨.inr x.1, by change (true : Bool) = true; rfl, ?_⟩
          rw [hRightFace_inr x.1, x.2]
        refine Nat.card_congr
          { toFun := toX
            invFun := ofX
            left_inv := ?_
            right_inv := ?_ }
        · rintro ⟨y, hyM, hyRight⟩
          cases y with
          | inl d => simp [M0] at hyM
          | inr x =>
            apply Subtype.ext
            dsimp [ofX, toX]
        · intro x
          apply Subtype.ext
          dsimp [ofX, toX]
      have h2 : Nat.card {x : {d : Dart k // flat R d} //
            orbit (R.rotation.edge.trans R.rotation.vertex) x.1 =
              orbit (R.rotation.edge.trans R.rotation.vertex) d0} =
          Nat.card {d : Dart k // flat R d ∧
            orbit (R.rotation.edge.trans R.rotation.vertex) d =
              orbit (R.rotation.edge.trans R.rotation.vertex) d0} := by
        refine Nat.card_congr ?_
        exact
          { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
            invFun := fun d => ⟨⟨d.1, d.2.1⟩, d.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      exact h1.trans h2
    have hUnmarkedFlatNotDesc : ∀ d : Dart k, flat R d → ¬ desc B (e (.inl d)) := by
      intro d hd hdesc
      let x : {d : Dart k // flat R d} := ⟨d, hd⟩
      have hmarked : M (src B (e (.inr x))) :=
        (hM_src_iff (.inr x)).2 (by change (true : Bool) = true; rfl)
      have hdown := md.down (e (.inr x)) hmarked
      unfold desc at hdown hdesc
      have hedge_inr : B.rotation.edge (e (.inr x)) = e (.inl d) := by
        dsimp [B]
        rw [← hedge (.inr x), hαinr x]
      rw [hedge_inr] at hdown
      have hedge_inl : B.rotation.edge (e (.inl d)) = e (.inr x) := by
        dsimp [B]
        rw [← hedge (.inl d), hα_inl_of_flat hd]
      rw [hedge_inl] at hdesc
      exact Nat.lt_asymm hdesc hdown
    intro f
    let cNew := eF.symm f
    let fOld := Fface.symm cNew
    let d0 : Dart k := Quotient.out fOld
    have hd0 : orbit (R.rotation.edge.trans R.rotation.vertex) d0 = fOld :=
      Quotient.out_eq fOld
    have hf_eq : eF (Fface (orbit (R.rotation.edge.trans R.rotation.vertex) d0)) = f := by
      rw [hd0]
      dsimp [fOld, cNew]
      simp
    have hfaceDeg : faceDegree f = 3 + Nat.card {d : Dart k // flat R d ∧
        orbit (R.rotation.edge.trans R.rotation.vertex) d =
          orbit (R.rotation.edge.trans R.rotation.vertex) d0} := by
      rw [← hf_eq, hfaceDegTrans]
      have hFc := hFface (orbit (R.rotation.edge.trans R.rotation.vertex) d0)
      rw [hOldDeg d0] at hFc
      have hNew' : Nat.card {d : E // d.isRight = true ∧ orbit (α.trans σ) d =
            Fface (orbit (R.rotation.edge.trans R.rotation.vertex) d0)} =
          Nat.card {d : Dart k // flat R d ∧
            orbit (R.rotation.edge.trans R.rotation.vertex) d =
              orbit (R.rotation.edge.trans R.rotation.vertex) d0} := by
        simpa [M0] using hNewMarkedCard d0
      rw [hNew'] at hFc
      exact hFc
    have hIncCard :
        Nat.card {d : Dart m //
          incident B (eF (Fface (orbit (R.rotation.edge.trans R.rotation.vertex) d0))) d ∧
          M (src B d)} =
        Nat.card {d : Dart k // flat R d ∧
          orbit (R.rotation.edge.trans R.rotation.vertex) d =
            orbit (R.rotation.edge.trans R.rotation.vertex) d0} := by
      rw [hIncMarkedToRight, hRightMarkedCard d0]
    have hfc := face_flat_count R hR.1 d0
    dsimp only at hfc
    obtain ⟨hcount13, hflatAll⟩ := hfc
    have hcount_or : Nat.card {d : Dart k // flat R d ∧
          orbit (R.rotation.edge.trans R.rotation.vertex) d =
            orbit (R.rotation.edge.trans R.rotation.vertex) d0} = 1 ∨
        Nat.card {d : Dart k // flat R d ∧
          orbit (R.rotation.edge.trans R.rotation.vertex) d =
            orbit (R.rotation.edge.trans R.rotation.vertex) d0} = 3 := hcount13
    rcases hcount_or with hcount1 | hcount3
    · left
      refine ⟨?_, ?_⟩
      · rw [hfaceDeg, hcount1]
      · have hcardInc : Nat.card {d : Dart m //
            incident B (eF (Fface (orbit (R.rotation.edge.trans R.rotation.vertex) d0))) d ∧
              M (src B d)} = 1 := by
          rw [hIncCard, hcount1]
        obtain ⟨⟨d0B, hd0B⟩, huniq⟩ := Nat.card_eq_one_iff_exists.1 hcardInc
        rw [← hf_eq]
        refine ⟨d0B, hd0B, ?_⟩
        intro d hd
        exact congrArg Subtype.val (huniq ⟨d, hd⟩)
    · right
      refine ⟨?_, ?_⟩
      · rw [hfaceDeg, hcount3]
      · intro d hinc
        by_contra hnotM
        let y := e.symm d
        have hdy : d = e y := (e.apply_symm_apply d).symm
        have hnotM0 : ¬ M0 y := by
          intro hy
          have hMd : M (src B d) := by
            rw [hdy]
            exact (hM_src_iff y).2 hy
          exact hnotM hMd
        rcases hy : y with d' | x
        · have hdy' : d = e (.inl d') := by rw [hdy, hy]
          have hright := hinc.2
          rw [hdy', hRightFace_inl d'] at hright
          have hright' :
            eF (Fface (orbit (R.rotation.edge.trans R.rotation.vertex) (R.rotation.edge d'))) =
              eF (Fface (orbit (R.rotation.edge.trans R.rotation.vertex) d0)) := by
            rw [hf_eq]
            exact hright
          have horb : orbit (R.rotation.edge.trans R.rotation.vertex) (R.rotation.edge d') =
              orbit (R.rotation.edge.trans R.rotation.vertex) d0 :=
            Fface.injective (eF.injective hright')
          have hflatEdge := hflatAll hcount3 (R.rotation.edge d') horb
          have hflatd : flat R d' := (flat_edge_iff R d').mp hflatEdge
          have hdesc : desc B (e (.inl d')) := by
            have := hinc.1
            rwa [hdy'] at this
          exact hUnmarkedFlatNotDesc d' hflatd hdesc
        · have hyM : M0 (.inr x) := by change (true : Bool) = true; rfl
          exact hnotM0 (by simpa [hy] using hyM)
  refine ⟨m, B, M, ?_, ⟨s⟩⟩
  exact
    { point := hPoint
      root := hRoot
      opposite := hOpp
      originals := hOriginals
      degree := hDegree
      down := md.down
      faces := hFaces }


end

end BrownianMap.TriCoding
