/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.WordMobile
public import BrownianMap.Triangulations.WordContour
public import BrownianMap.Triangulations.WordFacts
import all BGW.RandomMaps.LabelledMobileAuxBase

/-!
# The comparison of the two contours

The contour of a decorated tree and the white contour of its mobile are two readings of one word.
The positions of the letters in the two readings give the comparison of the two contours.
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps

namespace BrownianMap.TriCoding

noncomputable section

/-! ## Positions in a filtered list -/

section Filter

variable {α β : Type*}

/-- The number of letters kept by `f` before position `n`. -/
private def kept (f : α → Option β) (w : List α) (n : ℕ) : ℕ :=
  ((w.take n).filterMap f).length

private theorem kept_zero (f : α → Option β) (w : List α) : kept f w 0 = 0 := by
  simp [kept]

private theorem kept_mono (f : α → Option β) (w : List α) {m n : ℕ} (h : m ≤ n) :
    kept f w m ≤ kept f w n := by
  have hs : (w.take m).Sublist (w.take n) := by
    have h' := List.take_sublist m (w.take n)
    rwa [List.take_take, Nat.min_eq_left h] at h'
  exact (hs.filterMap f).length_le

private theorem kept_succ_some {f : α → Option β} {w : List α} {n : ℕ} {l : α} {b : β}
    (h : w[n]? = some l) (hf : f l = some b) : kept f w (n + 1) = kept f w n + 1 := by
  simp [kept, List.take_add_one, h, hf]

private theorem kept_succ_none {f : α → Option β} {w : List α} {n : ℕ}
    (h : ∀ l, w[n]? = some l → f l = none) : kept f w (n + 1) = kept f w n := by
  cases hl : w[n]? with
  | none => simp [kept, List.take_add_one, hl]
  | some l => simp [kept, List.take_add_one, hl, h l hl]

private theorem kept_lt {f : α → Option β} {w : List α} {m n : ℕ} {l : α} {b : β}
    (hmn : m < n) (h : w[m]? = some l) (hf : f l = some b) : kept f w m < kept f w n := by
  have h1 := kept_succ_some h hf
  have h2 := kept_mono f w (show m + 1 ≤ n from hmn)
  omega

private theorem kept_next {f : α → Option β} {w : List α} {m n : ℕ} {l : α} {b : β}
    (hmn : m < n) (h : w[m]? = some l) (hf : f l = some b)
    (hno : ∀ k, m < k → k < n → ∀ l, w[k]? = some l → f l = none) :
    kept f w n = kept f w m + 1 := by
  induction n, hmn using Nat.le_induction with
  | base => exact kept_succ_some h hf
  | succ n hn ih =>
    rw [kept_succ_none (hno n hn (Nat.lt_succ_self n))]
    exact ih fun k h1 h2 => hno k h1 (by omega)

private theorem getElem?_kept {f : α → Option β} {w : List α} {n : ℕ} {l : α} {b : β}
    (h : w[n]? = some l) (hf : f l = some b) : (w.filterMap f)[kept f w n]? = some b := by
  induction w generalizing n with
  | nil => simp at h
  | cons a w ih =>
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [kept, hf]
    | succ n =>
      rw [List.getElem?_cons_succ] at h
      have := ih h
      cases ha : f a <;> simpa [kept, ha] using this

private theorem exists_kept {f : α → Option β} {w : List α} {p : ℕ} {b : β}
    (h : (w.filterMap f)[p]? = some b) :
    ∃ n l, w[n]? = some l ∧ f l = some b ∧ kept f w n = p := by
  induction w generalizing p with
  | nil => simp at h
  | cons a w ih =>
    cases ha : f a with
    | none =>
      rw [List.filterMap_cons_none ha] at h
      obtain ⟨n, l, h1, h2, h3⟩ := ih h
      exact ⟨n + 1, l, by simpa using h1, h2, by simpa [kept, ha] using h3⟩
    | some c =>
      rw [List.filterMap_cons_some ha] at h
      cases p with
      | zero => exact ⟨0, a, rfl, by simpa [ha] using h, kept_zero f _⟩
      | succ p =>
        rw [List.getElem?_cons_succ] at h
        obtain ⟨n, l, h1, h2, h3⟩ := ih h
        exact ⟨n + 1, l, by simpa using h1, h2, by simpa [kept, ha] using h3⟩

private theorem kept_last {f : α → Option β} {w : List α} {l : α} {b : β}
    (h : w.getLast? = some l) (hf : f l = some b) :
    kept f w (w.length - 1) + 1 = (w.filterMap f).length := by
  rw [List.getLast?_eq_getElem?] at h
  have hlt := (List.getElem?_eq_some_iff.mp h).1
  rw [← kept_succ_some h hf, show w.length - 1 + 1 = w.length by omega, kept, List.take_length]

end Filter

/-! ## Counting -/

private theorem card_fin_subtype (q : ℕ → Prop) [DecidablePred q] (n : ℕ) :
    Nat.card {i : Fin n // q i} = Nat.count q n := by
  let instCountSet := Nat.CountSet.fintype q n
  rw [Nat.count_eq_card_fintype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem countP_ofFn {α : Type*} (F : ℕ → α) (q : α → Prop) [DecidablePred q] (n : ℕ) :
    (List.ofFn fun i : Fin n => F i).countP (fun t => decide (q t)) =
      Nat.count (fun i => q (F i)) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ_last, List.countP_append, Nat.count_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    simp [List.countP_cons]

private theorem length_orig (g : Letter → Option Unit) (h1 : ∀ u a z, g (.orig u a z) = some ())
    (h2 : ∀ a z, g (.mid a z) = none) (h3 : ∀ u z, g (.miss u z) = none)
    (q : List ℕ × ℤ × Prop → Prop) [DecidablePred q] (hq : ∀ t, q t ↔ ¬ t.2.2) (w : List Letter) :
    (w.filterMap g).length = (w.filterMap Letter.mobile).countP (fun t => decide (q t)) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    cases l with
    | orig u a z =>
      rw [List.filterMap_cons_some (h1 u a z),
        List.filterMap_cons_some (show Letter.mobile (.orig u a z) = some (a, z, False) from rfl)]
      simp [ih, hq]
    | mid a z =>
      rw [List.filterMap_cons_none (h2 a z),
        List.filterMap_cons_some (show Letter.mobile (.mid a z) = some (a, z, True) from rfl)]
      simp [ih, hq]
    | miss u z =>
      rw [List.filterMap_cons_none (h3 u z),
        List.filterMap_cons_none (show Letter.mobile (.miss u z) = none from rfl), ih]

private theorem countP_children (t : PlaneTree) (u : t.Vertex) :
    t.vertices.countP (fun v => v.dropLast = u.1 ∧ v ≠ []) = outdegree u :=
  vertices_countP_dropLast t u.1 _ (fringe_subtree u)

private theorem card_vertices (t : PlaneTree) : Nat.card t.Vertex = t.size := by
  rw [← Nat.card_congr t.dfsEquiv, Nat.card_fin]

/-! ## Visits -/

private theorem orig_of_steps {w : List Letter} {p : ℕ} {x y : List ℕ} (h : Steps w p x y)
    (hy : ∃ (n : ℕ) (a : List ℕ) (z : ℤ), w[n]? = some (.orig y a z)) :
    ∃ (n : ℕ) (a : List ℕ) (z : ℤ), w[n]? = some (.orig x a z) := by
  cases h with
  | nil => exact hy
  | cons hn _ =>
    obtain ⟨i, _, a, _, z, _, _, hi, _⟩ := hn
    exact ⟨i, a, z, hi⟩

/-- The trace of a word with the properties proved in the three modules on words. -/
private theorem trace_of_word {N : ℕ} (T : DecoratedTree N) (L : Mobile) (P : White L → Prop)
    (hp : Profile N L P) (w : List Letter)
    (hM : w.filterMap Letter.mobile =
      List.ofFn fun i : Fin L.tree.size => ((white L i).1.1, height L i, P (white L i)))
    (hC : w.filterMap Letter.contour =
      List.ofFn fun i : Fin (stopIndex N + 1) => ((T.corner i).1, T.label (T.corner i)))
    (g : Letter → Option Unit) (h1 : ∀ u a z, g (.orig u a z) = some ())
    (h2 : ∀ a z, g (.mid a z) = none) (h3 : ∀ u z, g (.miss u z) = none)
    (hN : (w.filterMap g).length = N + T.groupCount)
    (hends : ∃ a, w[0]? = some (.orig [] a 0) ∧ w.getLast? = some (.orig [] a 0))
    (haddr : ∀ (u a : List ℕ) (z : ℤ) (u' a' : List ℕ) (z' : ℤ),
      Letter.orig u a z ∈ w → Letter.orig u' a' z' ∈ w → (u = u' ↔ a = a'))
    (hgap : ∀ (i j : ℕ) (u a : List ℕ) (z : ℤ) (b : List ℕ) (y : ℤ), i < j →
      w[i]? = some (.orig u a z) → w[j]? = some (.mid b y) →
      (∀ k, i < k → k < j → ∀ l : Letter, w[k]? = some l → ¬ l.IsOrig) → z ≤ y)
    (hmiss : ∀ (i : ℕ) (u : List ℕ) (z : ℤ), w[i]? = some (.miss u z) →
      ∃ (j : ℕ) (c a : List ℕ) (y : ℤ), j < i ∧ w[j]? = some (.orig c a y) ∧
        (∀ k, j < k → k < i → ∃ (b : List ℕ) (x : ℤ), w[k]? = some (.mid b x)) ∧ |z - y| ≤ 1 ∧
        ∃ p q, p + q ≤ T.tree.vertices.countP (fun v => v.dropLast = u ∧ v ≠ []) + 1 ∧
          Steps w p u c ∧ Steps w q c u) : Nonempty (Trace T L P) := by
  classical
  let mob : ℕ → ℕ := kept Letter.mobile w
  let con : ℕ → ℕ := kept Letter.contour w
  -- the letters read in the mobile
  have hMget : ∀ n l t, w[n]? = some l → l.mobile = some t → mob n < L.tree.size ∧
      (white L (mob n)).1.1 = t.1 ∧ height L (mob n) = t.2.1 ∧ P (white L (mob n)) = t.2.2 := by
    intro n l t hn hl
    have h := getElem?_kept hn hl
    rw [hM, List.getElem?_ofFn] at h
    split at h
    · next hlt =>
      have h := Option.some.inj h
      subst h
      exact ⟨hlt, rfl, rfl, rfl⟩
    · simp at h
  have hMorig : ∀ n u a z, w[n]? = some (.orig u a z) → mob n < L.tree.size ∧
      (white L (mob n)).1.1 = a ∧ height L (mob n) = z ∧ ¬ P (white L (mob n)) := by
    intro n u a z hn
    obtain ⟨h1, h2, h3, h4⟩ := hMget n _ (a, z, False) hn rfl
    exact ⟨h1, h2, h3, fun h => h4.mp h⟩
  have hMsurj : ∀ q < L.tree.size, ∃ n, mob n = q ∧
      ((∃ u a z, w[n]? = some (.orig u a z)) ∨ ∃ a z, w[n]? = some (.mid a z)) := by
    intro q hq
    have h : (w.filterMap Letter.mobile)[q]? =
        some ((white L q).1.1, height L q, P (white L q)) := by
      rw [hM, List.getElem?_ofFn]
      simp [hq]
    obtain ⟨n, l, hn, hl, hnq⟩ := exists_kept h
    refine ⟨n, hnq, ?_⟩
    cases l with
    | orig u a z => exact .inl ⟨u, a, z, hn⟩
    | mid a z => exact .inr ⟨a, z, hn⟩
    | miss u z => simp [Letter.mobile] at hl
  have hMlt : ∀ m n u a z, m < n → w[m]? = some (.orig u a z) → mob m < mob n :=
    fun m n u a z hmn hm => kept_lt hmn hm rfl
  -- the letters read in the contour
  have hCget : ∀ n l t, w[n]? = some l → l.contour = some t → con n ≤ stopIndex N ∧
      (T.corner (con n)).1 = t.1 ∧ T.label (T.corner (con n)) = t.2 := by
    intro n l t hn hl
    have h := getElem?_kept hn hl
    rw [hC, List.getElem?_ofFn] at h
    split at h
    · next hlt =>
      have h := Option.some.inj h
      subst h
      exact ⟨Nat.le_of_lt_succ hlt, rfl, rfl⟩
    · simp at h
  have hCorig : ∀ n u a z, w[n]? = some (.orig u a z) → con n ≤ stopIndex N ∧
      (T.corner (con n)).1 = u ∧ T.label (T.corner (con n)) = z :=
    fun n u a z hn => hCget n _ (u, z) hn rfl
  have hCsurj : ∀ i ≤ stopIndex N, ∃ n, con n = i ∧
      ((∃ u a z, w[n]? = some (.orig u a z)) ∨ ∃ u z, w[n]? = some (.miss u z)) := by
    intro i hi
    have h : (w.filterMap Letter.contour)[i]? =
        some ((T.corner i).1, T.label (T.corner i)) := by
      rw [hC, List.getElem?_ofFn]
      simp [Nat.lt_succ_of_le hi]
    obtain ⟨n, l, hn, hl, hni⟩ := exists_kept h
    refine ⟨n, hni, ?_⟩
    cases l with
    | orig u a z => exact .inl ⟨u, a, z, hn⟩
    | mid a z => simp [Letter.contour] at hl
    | miss u z => exact .inr ⟨u, z, hn⟩
  have hClt : ∀ m n u a z, m < n → w[m]? = some (.orig u a z) → con m < con n :=
    fun m n u a z hmn hm => kept_lt hmn hm rfl
  have hlt_of_con : ∀ m n, con m < con n → m < n := by
    intro m n h
    by_contra hnm
    exact absurd (kept_mono Letter.contour w (not_lt.mp hnm)) (not_le.mpr h)
  -- the two ends
  obtain ⟨a₀, hfirst, hlast⟩ := hends
  have hlast' : w[w.length - 1]? = some (.orig [] a₀ 0) := by
    rw [← List.getLast?_eq_getElem?]
    exact hlast
  have hsize := L.tree.size_pos
  have hmobLast : mob (w.length - 1) = period L := by
    have h := kept_last (f := Letter.mobile) hlast rfl
    rw [hM, List.length_ofFn] at h
    have h' : mob (w.length - 1) + 1 = L.tree.size := h
    unfold period
    omega
  have hconLast : con (w.length - 1) = stopIndex N := by
    have h := kept_last (f := Letter.contour) hlast rfl
    rw [hC, List.length_ofFn] at h
    exact Nat.succ.inj h
  have hPlast : ¬ P (white L (period L)) := by
    rw [← hmobLast]
    exact (hMorig _ _ _ _ hlast').2.2.2
  -- every vertex has an original visit
  have hvisit : ∀ v : T.tree.Vertex, ∃ (n : ℕ) (a : List ℕ) (z : ℤ),
      w[n]? = some (.orig v.1 a z) := by
    intro v
    obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem ((mem_vertexContour_iff T.tree v.1).mpr v.2)
    have hcv : (T.corner i).1 = v.1 := by
      rw [← hiv]
      simp [DecoratedTree.corner, List.getElem?_eq_getElem hi]
    have hi' : i ≤ stopIndex N := by
      rw [length_vertexContour, T.size_eq] at hi
      unfold stopIndex
      omega
    obtain ⟨n, hn, ⟨u, a, z, h⟩ | ⟨u, z, h⟩⟩ := hCsurj i hi'
    · have hu := (hCorig n u a z h).2.1
      rw [hn, hcv] at hu
      exact ⟨n, a, z, hu ▸ h⟩
    · have hu : (T.corner (con n)).1 = u := (hCget n _ (u, z) h rfl).2.1
      rw [hn, hcv] at hu
      obtain ⟨j, c, a, y, _, hj, _, _, p, q, _, hs, _⟩ := hmiss n u z h
      rw [hu]
      exact orig_of_steps hs ⟨j, a, y, hj⟩
  choose nn aa zz hnn using hvisit
  let φ : T.tree.Vertex → {u // ¬ P u} :=
    fun v => ⟨white L (mob (nn v)), (hMorig _ _ _ _ (hnn v)).2.2.2⟩
  have hφ : ∀ n u a z (v : T.tree.Vertex), w[n]? = some (.orig u a z) → v.1 = u →
      (φ v).1 = white L (mob n) := by
    intro n u a z v hn hv
    apply Subtype.ext
    apply Subtype.ext
    rw [(hMorig _ _ _ _ hn).2.1]
    refine (hMorig _ _ _ _ (hnn v)).2.1.trans ?_
    exact (haddr _ _ _ _ _ _ (List.mem_of_getElem? (hnn v)) (List.mem_of_getElem? hn)).mp hv
  have hφinj : Function.Injective φ := by
    intro v v' h
    have h' : white L (mob (nn v)) = white L (mob (nn v')) := congrArg Subtype.val h
    have ha : aa v = aa v' := by
      rw [← (hMorig _ _ _ _ (hnn v)).2.1, ← (hMorig _ _ _ _ (hnn v')).2.1, h']
    exact Subtype.ext ((haddr _ _ _ _ _ _ (List.mem_of_getElem? (hnn v))
      (List.mem_of_getElem? (hnn v'))).mpr ha)
  have hfin : Finite L.tree.Vertex := Finite.of_equiv _ L.tree.dfsEquiv
  have hφbij : Function.Bijective φ := by
    rw [Nat.bijective_iff_injective_and_card]
    exact ⟨hφinj, by rw [card_vertices, T.size_eq, hp.originals]⟩
  -- between two successive original visits the heights are at least the first one
  have hlow : ∀ i j u a z u' a' z', w[i]? = some (.orig u a z) → w[j]? = some (.orig u' a' z') →
      (∀ k, i < k → k < j → ∀ l : Letter, w[k]? = some l → ¬ l.IsOrig) →
      ∀ k, mob i ≤ k → k < mob j → height L (mob i) ≤ height L k := by
    intro i j u a z u' a' z' hi hj hno k hik hkj
    obtain ⟨n, hnk, hl⟩ := hMsurj k (hkj.trans (hMorig _ _ _ _ hj).1)
    have hnj : n < j := by
      by_contra hcon
      have h : mob j ≤ mob n := kept_mono Letter.mobile w (not_lt.mp hcon)
      omega
    rcases Nat.lt_trichotomy n i with hlt | heq | hgt
    · have h : mob n < mob i := by
        rcases hl with ⟨u, a, z, h⟩ | ⟨a, z, h⟩
        · exact kept_lt hlt h rfl
        · exact kept_lt hlt h rfl
      omega
    · rw [← hnk, heq]
    · rcases hl with ⟨u, a, z, h⟩ | ⟨b, y, h⟩
      · exact absurd ⟨u, a, z, rfl⟩ (hno n hgt hnj _ h)
      · rw [← hnk, (hMorig _ _ _ _ hi).2.2.1, (hMget n _ (b, y, True) h rfl).2.2.1]
        exact hgap i n _ _ _ _ _ hgt hi h fun k' h1 h2 => hno k' h1 (h2.trans hnj)
  -- a step of the word is a hop of the mobile
  have hhops : ∀ (r : ℕ) (x y : List ℕ), Steps w r x y → ∀ v v' : T.tree.Vertex,
      v.1 = x → v'.1 = y → Hops L r (φ v).1 (φ v').1 := by
    intro r x y h
    induction h with
    | nil x =>
      intro v v' hv hv'
      have hvv : v = v' := Subtype.ext (hv.trans hv'.symm)
      subst hvv
      exact Hops.nil _
    | cons hn _ ih =>
      intro v v' hv hv'
      obtain ⟨i, j, a, b, z, z', hij, hi, hj, hno⟩ := hn
      have hc := (hCorig _ _ _ _ hj).2.1
      refine Hops.cons ?_ (ih (T.corner (con j)) v' hc hv')
      refine ⟨mob i, mob j, hMlt _ _ _ _ _ hij hi, ?_, (hφ _ _ _ _ v hi hv).symm,
        (hφ _ _ _ _ _ hj hc).symm, ?_⟩
      · have := (hMorig _ _ _ _ hj).1
        unfold period
        omega
      · exact hlow i j _ _ _ _ _ _ hi hj hno
  -- the position in the mobile of an original visit
  let real : ℕ → Prop := fun i => ∃ n u a z, w[n]? = some (.orig u a z) ∧ con n = i
  have hpos : ∀ i, ∃ q, ∀ n u a z, w[n]? = some (.orig u a z) → con n = i → q = mob n := by
    intro i
    by_cases hi : real i
    · obtain ⟨n, u, a, z, hn, hni⟩ := hi
      refine ⟨mob n, fun m u' a' z' hm hmi => ?_⟩
      rcases Nat.lt_trichotomy n m with h | h | h
      · have := hClt _ _ _ _ _ h hn
        omega
      · rw [h]
      · have := hClt _ _ _ _ _ h hm
        omega
    · exact ⟨0, fun n u a z hn hni => absurd ⟨n, u, a, z, hn, hni⟩ hi⟩
  choose pos hpos using hpos
  refine ⟨{
    embed := Equiv.ofBijective φ hφbij
    label := ?_
    root := ?_
    count := ?_
    real := real
    pos := pos
    first := ⟨⟨0, _, _, _, hfirst, kept_zero _ _⟩,
      (hpos 0 0 _ _ _ hfirst (kept_zero _ _)).trans (kept_zero _ _)⟩
    last := ⟨⟨_, _, _, _, hlast', hconLast⟩,
      (hpos _ _ _ _ _ hlast' hconLast).trans hmobLast⟩
    mono := ?_
    visit := ?_
    gap := ?_
    missing := ?_ }⟩
  · intro v
    have hc := hCorig _ _ _ _ (hnn v)
    have hcv : T.corner (con (nn v)) = v := Subtype.ext hc.2.1
    have h := hc.2.2
    rw [hcv] at h
    rw [h]
    exact (hMorig _ _ _ _ (hnn v)).2.2.1
  · have h := hφ 0 _ _ _ ⟨[], isVertex_nil T.tree⟩ hfirst rfl
    rwa [show mob 0 = 0 from kept_zero _ _] at h
  · have hNpos : 0 < N := T.size_eq ▸ T.tree.size_pos
    rw [length_orig g h1 h2 h3 (fun t => ¬ t.2.2) (fun _ => Iff.rfl) w, hM,
      countP_ofFn (fun i => ((white L i).1.1, height L i, P (white L i))),
      show L.tree.size = period L + 1 by unfold period; omega, Nat.count_succ,
      ite_eq_left hPlast] at hN
    have hN' : Nat.count (fun i => ¬ P (white L i)) (period L) + 1 = N + T.groupCount := hN
    rw [card_fin_subtype (fun i => ¬ P (white L i))]
    omega
  · rintro i j hij - ⟨n, u, a, z, hn, rfl⟩ ⟨m, u', a', z', hm, rfl⟩
    rw [hpos _ _ _ _ _ hn rfl, hpos _ _ _ _ _ hm rfl]
    exact hMlt _ _ _ _ _ (hlt_of_con _ _ hij) hn
  · rintro i - ⟨n, u, a, z, hn, rfl⟩
    rw [hpos _ _ _ _ _ hn rfl]
    exact (hφ _ _ _ _ _ hn (hCorig _ _ _ _ hn).2.1).symm
  · rintro i j hij - ⟨n, u, a, z, hn, rfl⟩ ⟨m, u', a', z', hm, rfl⟩ hno q hq hq'
    rw [hpos _ _ _ _ _ hn rfl] at hq ⊢
    rw [hpos _ _ _ _ _ hm rfl] at hq'
    refine hlow n m _ _ _ _ _ _ hn hm ?_ q hq hq'
    rintro k h1 h2 l hl ⟨x, b, y, rfl⟩
    exact hno (con k) (hClt _ _ _ _ _ h1 hn) (hClt _ _ _ _ _ h2 hl) ⟨k, x, b, y, hl, rfl⟩
  · intro i hi hr
    obtain ⟨n, rfl, ⟨u, a, z, h⟩ | ⟨u, z, h⟩⟩ := hCsurj i hi
    · exact absurd ⟨n, u, a, z, h, rfl⟩ hr
    · have hu := hCget n _ (u, z) h rfl
      obtain ⟨j, c, a, y, hjn, hj, hmid, habs, p, q, hpq, hs1, hs2⟩ := hmiss n u z h
      have hcon : con n = con j + 1 := by
        refine kept_next hjn hj rfl fun k h1 h2 l hl => ?_
        obtain ⟨b, x, hk⟩ := hmid k h1 h2
        rw [hk] at hl
        cases hl
        rfl
      have hcj := hCorig _ _ _ _ hj
      rw [show con n - 1 = con j by omega]
      refine ⟨⟨j, c, a, y, hj, rfl⟩, ?_, p, q, ?_, hhops _ _ _ hs1 _ _ hu.2.1 hcj.2.1,
        hhops _ _ _ hs2 _ _ hcj.2.1 hu.2.1⟩
      · rw [hu.2.2, hcj.2.2]
        exact habs
      · rw [← countP_children, hu.2.1]
        exact hpq

/-- If the syntax tree `s` gives both the decorated tree `T` and the mobile `L`, whose marked white
vertices `P` satisfy `Profile`, then the contours of `T` and of `L` are compared by a `Trace`. -/
theorem traceOfStem {N : ℕ} (T : DecoratedTree N) (s : SyntaxTree N)
    (ht : decorations T = s.1.plain) (L : Mobile) (P : White L → Prop)
    (hl : labels L = s.1.collapse 0) (hp : Profile N L P) : Nonempty (Trace T L P) := by
  obtain ⟨hends, haddr, hgap, hmiss⟩ := word_facts s.1
  have hst : s.1.plain.tree = T.tree := (congrArg Record.tree ht).symm
  rw [hst] at hmiss
  exact trace_of_word T L P hp _ (word_mobile s.1 L P hl hp) (word_contour T s.1 ht) _
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (word_count T s.1 ht)
    hends haddr hgap hmiss

end

end BrownianMap.TriCoding
