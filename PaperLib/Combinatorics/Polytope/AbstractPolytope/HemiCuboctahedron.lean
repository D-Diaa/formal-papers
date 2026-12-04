/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Polytope.AbstractPolytope.Automorphism
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.GroupTheory.Perm.Fin

/-!
# The Hemi-Cuboctahedron: A Concrete Two-Orbit Abstract 3-Polytope

This module constructs the **hemi-cuboctahedron** $\{3, 4\}/2$ (also denoted $\{3, 4\}_3$), the
projective quotient of the cuboctahedron by its central inversion. Its 27-element face poset is
modeled $S_4$-equivariantly over `Fin 4`:
- `bot`: the least face of rank `-1`,
- `vertex v` (`v : HemiVertex`): the 6 vertices (2-element subsets of `Fin 4`),
- `edge e` (`e : HemiEdge`): the 12 edges (ordered pairs `(x, d)` of distinct elements of
  `Fin 4`, joining the two 2-subsets containing `x` and omitting `d`),
- `tri d` (`d : Fin 4`): the 4 triangular facets (containing vertices omitting `d` and edges
  `(x, d)`),
- `sq k` (`k : Fin 3`): the 3 square facets corresponding to the 3 bipartitions
  `{{0, k+1}, Fin 4 \ {0, k+1}}` of `Fin 4`,
- `top`: the greatest face of rank `3`.

We prove that `HemiCuboctahedron` is a concrete abstract $3$-polytope (`IsAbstractPolytope _ 3`),
has exactly two flag orbits under its automorphism group (`IsTwoOrbit HemiCuboctahedron`), is not
regular, and is not $2$-face-transitive.

## Main definitions

- `PaperLib.AbstractPolytope.HemiVertex`, `PaperLib.AbstractPolytope.HemiEdge`: vertices and
  edges of the hemi-cuboctahedron.
- `PaperLib.AbstractPolytope.HemiCuboctahedron`: the 27-element face poset of the
  hemi-cuboctahedron.
- `PaperLib.AbstractPolytope.HemiCuboctahedron.HemiTriple`,
  `PaperLib.AbstractPolytope.HemiCuboctahedron.mkFlag`: flag parameterization by ordered
  triples and facet type.
- `PaperLib.AbstractPolytope.HemiCuboctahedron.permAut`: action of `Equiv.Perm (Fin 4)` by poset
  automorphisms.

## Main results

- `PaperLib.AbstractPolytope.HemiCuboctahedron.instIsAbstractPolytope`: `IsAbstractPolytope
  HemiCuboctahedron 3`.
- `PaperLib.AbstractPolytope.HemiCuboctahedron.eq_mkFlag_of_flag`: every flag is of the form
  `mkFlag t b`.
- `PaperLib.AbstractPolytope.HemiCuboctahedron.isTwoOrbit`: `IsTwoOrbit HemiCuboctahedron`.
- `PaperLib.AbstractPolytope.HemiCuboctahedron.not_isRegular`,
  `PaperLib.AbstractPolytope.HemiCuboctahedron.not_isFaceTransitive_two`: non-regularity and
  failure of $2$-face transitivity.

## References

* P. McMullen and E. Schulte, *Abstract Regular Polytopes*, Encyclopedia of Mathematics and
  its Applications **92**, Cambridge University Press (2002), Ch. 6.
-/

public section

namespace PaperLib.AbstractPolytope

/-- The 6 vertices of the hemi-cuboctahedron: 2-element subsets of `Fin 4`. -/
abbrev HemiVertex : Type := {s : Finset (Fin 4) // s.card = 2}

/-- The 12 edges of the hemi-cuboctahedron: ordered pairs of distinct elements of `Fin 4`. -/
@[ext]
structure HemiEdge : Type where
  /-- First index `x` of the edge `(x, d)`. -/
  fst : Fin 4
  /-- Omitted triangle index `d` of the edge `(x, d)`. -/
  snd : Fin 4
  /-- Distinctness of the two indices. -/
  ne : fst ≠ snd
  deriving DecidableEq

instance : Fintype HemiEdge :=
  Fintype.ofEquiv {p : Fin 4 × Fin 4 // p.1 ≠ p.2}
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun e ↦ ⟨(e.fst, e.snd), e.ne⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Index `k : Fin 3` of the unique bipartition `{{0, k+1}, complement}` of `Fin 4` containing a
2-element subset `s`. -/
@[expose] def hemiBipartitionOfPair (s : Finset (Fin 4)) : Fin 3 :=
  if ({(0 : Fin 4), 1} : Finset (Fin 4)) = s ∨ ({(2 : Fin 4), 3} : Finset (Fin 4)) = s then 0
  else if ({(0 : Fin 4), 2} : Finset (Fin 4)) = s ∨ ({(1 : Fin 4), 3} : Finset (Fin 4)) = s then 1
  else 2

/-- The 27-element face poset of the hemi-cuboctahedron. -/
inductive HemiCuboctahedron : Type
  | bot : HemiCuboctahedron
  | vertex : HemiVertex → HemiCuboctahedron
  | edge : HemiEdge → HemiCuboctahedron
  | tri : Fin 4 → HemiCuboctahedron
  | sq : Fin 3 → HemiCuboctahedron
  | top : HemiCuboctahedron
  deriving DecidableEq

namespace HemiCuboctahedron

/-- Equivalence witnessing `Fintype HemiCuboctahedron` (27 elements). -/
@[expose] def equivSum :
    HemiCuboctahedron ≃ Unit ⊕ HemiVertex ⊕ HemiEdge ⊕ Fin 4 ⊕ Fin 3 ⊕ Unit where
  toFun
    | .bot => .inl ()
    | .vertex v => .inr (.inl v)
    | .edge e => .inr (.inr (.inl e))
    | .tri d => .inr (.inr (.inr (.inl d)))
    | .sq k => .inr (.inr (.inr (.inr (.inl k))))
    | .top => .inr (.inr (.inr (.inr (.inr ()))))
  invFun
    | .inl () => .bot
    | .inr (.inl v) => .vertex v
    | .inr (.inr (.inl e)) => .edge e
    | .inr (.inr (.inr (.inl d))) => .tri d
    | .inr (.inr (.inr (.inr (.inl k)))) => .sq k
    | .inr (.inr (.inr (.inr (.inr ())))) => .top
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | v | e | d | k | ⟨⟩ <;> rfl

instance : Fintype HemiCuboctahedron :=
  Fintype.ofEquiv _ equivSum.symm

/-- Decidable incidence relation on `HemiCuboctahedron`. -/
@[expose] def leBool : HemiCuboctahedron → HemiCuboctahedron → Bool
  | .bot, _ => true
  | _, .top => true
  | .vertex v, .vertex w => decide (v = w)
  | .edge e₁, .edge e₂ => decide (e₁ = e₂)
  | .tri d₁, .tri d₂ => decide (d₁ = d₂)
  | .sq k₁, .sq k₂ => decide (k₁ = k₂)
  | .vertex v, .edge e => decide (e.fst ∈ v.1 ∧ e.snd ∉ v.1)
  | .vertex v, .tri d => decide (d ∉ v.1)
  | .vertex v, .sq k => decide (hemiBipartitionOfPair v.1 ≠ k)
  | .edge e, .tri d => decide (e.snd = d)
  | .edge e, .sq k => decide (hemiBipartitionOfPair {e.fst, e.snd} = k)
  | _, _ => false

lemma leBool_refl : ∀ x : HemiCuboctahedron, leBool x x = true := by decide

private lemma vertex_edge_sq_trans :
    ∀ (v : HemiVertex) (e : HemiEdge) (k : Fin 3),
      (e.fst ∈ v.1 ∧ e.snd ∉ v.1) →
      hemiBipartitionOfPair {e.fst, e.snd} = k →
      hemiBipartitionOfPair v.1 ≠ k := by decide

lemma leBool_trans : ∀ a b c : HemiCuboctahedron,
    leBool a b = true → leBool b c = true → leBool a c = true := by
  intro a b c hab hbc
  cases a <;> cases b <;> cases c <;>
    simp only [leBool, decide_eq_true_eq, Bool.false_eq_true] at hab hbc ⊢
  · exact hab.trans hbc
  · rwa [hab]
  · rwa [hab]
  · rwa [hab]
  · rwa [← hbc]
  · rw [← hbc]; exact hab.2
  · exact vertex_edge_sq_trans _ _ _ hab hbc
  · rwa [← hbc]
  · rwa [← hbc]
  · exact hab.trans hbc
  · rwa [hab]
  · rwa [hab]
  · rwa [← hbc]
  · rwa [← hbc]
  · exact hab.trans hbc
  · exact hab.trans hbc

lemma leBool_antisymm : ∀ a b : HemiCuboctahedron,
    leBool a b = true → leBool b a = true → a = b := by
  intro a b hab hba
  cases a <;> cases b <;>
    simp only [leBool, decide_eq_true_eq, Bool.false_eq_true] at hab hba
  · rfl
  · exact congrArg vertex hab
  · exact congrArg edge hab
  · exact congrArg tri hab
  · exact congrArg sq hab
  · rfl

instance : PartialOrder HemiCuboctahedron where
  le a b := leBool a b = true
  le_refl := leBool_refl
  le_trans := leBool_trans
  le_antisymm := leBool_antisymm

instance : DecidableRel ((· ≤ ·) : HemiCuboctahedron → HemiCuboctahedron → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (leBool a b = true))

instance : BoundedOrder HemiCuboctahedron where
  bot := .bot
  bot_le x := by cases x <;> rfl
  top := .top
  le_top x := by cases x <;> rfl

/-- Rank function on `HemiCuboctahedron`. -/
@[expose] def rawRank : HemiCuboctahedron → ℤ
  | .bot => -1
  | .vertex _ => 0
  | .edge _ => 1
  | .tri _ => 2
  | .sq _ => 2
  | .top => 3

@[simp]
theorem rawRank_bot : rawRank .bot = -1 := rfl

@[simp]
theorem rawRank_vertex (v : HemiVertex) : rawRank (.vertex v) = 0 := rfl

@[simp]
theorem rawRank_edge (e : HemiEdge) : rawRank (.edge e) = 1 := rfl

@[simp]
theorem rawRank_tri (d : Fin 4) : rawRank (.tri d) = 2 := rfl

@[simp]
theorem rawRank_sq (k : Fin 3) : rawRank (.sq k) = 2 := rfl

@[simp]
theorem rawRank_top : rawRank .top = 3 := rfl

theorem rawRank_strictMono : StrictMono rawRank := by
  intro a b hab
  have hle : leBool a b = true := hab.le
  have hne : a ≠ b := hab.ne
  cases a <;> cases b <;>
    simp only [leBool, decide_eq_true_eq, Bool.false_eq_true, rawRank] at hle ⊢
  all_goals try omega
  · exact absurd rfl hne
  · exact absurd (congrArg vertex hle) hne
  · exact absurd (congrArg edge hle) hne
  · exact absurd (congrArg tri hle) hne
  · exact absurd (congrArg sq hle) hne
  · exact absurd rfl hne

/-- An ordered triple `(x, y, d)` of pairwise distinct elements of `Fin 4`. -/
@[ext]
structure HemiTriple : Type where
  /-- First index `x`. -/
  fst : Fin 4
  /-- Second index `y`. -/
  snd : Fin 4
  /-- Omitted triangle index `d`. -/
  thd : Fin 4
  /-- Distinctness of `fst` and `snd`. -/
  ne₁₂ : fst ≠ snd
  /-- Distinctness of `fst` and `thd`. -/
  ne₁₃ : fst ≠ thd
  /-- Distinctness of `snd` and `thd`. -/
  ne₂₃ : snd ≠ thd
  deriving DecidableEq

instance : Fintype HemiTriple :=
  Fintype.ofEquiv {t : Fin 4 × Fin 4 × Fin 4 // t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}
    { toFun := fun t ↦ ⟨t.1.1, t.1.2.1, t.1.2.2, t.2.1, t.2.2.1, t.2.2.2⟩
      invFun := fun t ↦ ⟨(t.fst, t.snd, t.thd), t.ne₁₂, t.ne₁₃, t.ne₂₃⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The vertex `{x, y}` determined by `(x, y, d) : HemiTriple`. -/
@[expose] def tripleVertex (t : HemiTriple) : HemiVertex :=
  ⟨{t.fst, t.snd}, Finset.card_pair t.ne₁₂⟩

/-- The edge `(x, d)` determined by `(x, y, d) : HemiTriple`. -/
@[expose] def tripleEdge (t : HemiTriple) : HemiEdge :=
  ⟨t.fst, t.thd, t.ne₁₃⟩

/-- The 24 triangular flags (`b = false`) and 24 square flags (`b = true`) of
`HemiCuboctahedron`, parameterized by `HemiTriple × Bool`. -/
@[expose] def mkFlagSet (t : HemiTriple) (b : Bool) : Set HemiCuboctahedron :=
  {.bot, .vertex (tripleVertex t), .edge (tripleEdge t),
    if b then .sq (hemiBipartitionOfPair {t.fst, t.thd}) else .tri t.thd, .top}

private lemma mkFlagSet_incidences :
    ∀ (t : HemiTriple) (b : Bool),
      leBool (.vertex (tripleVertex t)) (.edge (tripleEdge t)) = true ∧
      leBool (.edge (tripleEdge t))
        (if b then .sq (hemiBipartitionOfPair {t.fst, t.thd}) else .tri t.thd) = true := by
  decide

private lemma exists_triple_of_ve :
    ∀ (v : HemiVertex) (e : HemiEdge),
      leBool (.vertex v) (.edge e) = true →
      ∃ t : HemiTriple, tripleVertex t = v ∧ tripleEdge t = e := by
  intro ⟨v, hv⟩ ⟨x, d, hxd⟩ hve
  simp only [leBool, decide_eq_true_eq] at hve
  rcases hve with ⟨hxv, hdv⟩
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (show (v.erase x).card = 1 by
    rw [Finset.card_erase_of_mem hxv, hv])
  have hy_mem : y ∈ v.erase x := by rw [hy]; simp
  have hyx : y ≠ x := (Finset.mem_erase.mp hy_mem).1
  have hyv : y ∈ v := (Finset.mem_erase.mp hy_mem).2
  have hyd : y ≠ d := fun h ↦ hdv (h ▸ hyv)
  refine ⟨⟨x, y, d, hyx.symm, hxd, hyd⟩, ?_, rfl⟩
  apply Subtype.ext
  ext z
  simp only [tripleVertex, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact hxv
    · exact hyv
  · intro hzv
    by_cases hzx : z = x
    · exact Or.inl hzx
    · right
      have hze : z ∈ v.erase x := Finset.mem_erase.mpr ⟨hzx, hzv⟩
      rw [hy, Finset.mem_singleton] at hze
      exact hze

private lemma exists_edge_of_v :
    ∀ v : HemiVertex, ∃ e : HemiEdge, leBool (.vertex v) (.edge e) = true := by
  decide

private lemma exists_edge_of_vf :
    ∀ (v : HemiVertex) (f : HemiCuboctahedron),
      rawRank f = 2 → leBool (.vertex v) f = true →
      ∃ e : HemiEdge, leBool (.vertex v) (.edge e) = true ∧ leBool (.edge e) f = true := by
  intro v f hrf hvf
  cases f with
  | tri d => revert v d hvf; decide
  | sq k => revert v k hvf; decide
  | _ => simp [rawRank] at hrf

private lemma exists_vertex_of_e :
    ∀ e : HemiEdge, ∃ v : HemiVertex, leBool (.vertex v) (.edge e) = true := by
  decide

private lemma exists_edge_of_f :
    ∀ f : HemiCuboctahedron, rawRank f = 2 → ∃ e : HemiEdge, leBool (.edge e) f = true := by
  intro f hrf
  cases f with
  | tri d => revert d; decide
  | sq k => revert k; decide
  | _ => simp [rawRank] at hrf

/-- Every `mkFlagSet t b` is a maximal chain (flag) of `HemiCuboctahedron`. -/
@[expose] def mkFlag (t : HemiTriple) (b : Bool) : Flag HemiCuboctahedron where
  val := mkFlagSet t b
  property := by
    have hinc := mkFlagSet_incidences t b
    let v : HemiCuboctahedron := .vertex (tripleVertex t)
    let e : HemiCuboctahedron := .edge (tripleEdge t)
    let f : HemiCuboctahedron :=
      if b then .sq (hemiBipartitionOfPair {t.fst, t.thd}) else .tri t.thd
    have hve : v ≤ e := hinc.1
    have hef : e ≤ f := hinc.2
    have hvf : v ≤ f := le_trans hve hef
    have hchain : IsChain (· ≤ ·) ({.bot, v, e, f, .top} : Set HemiCuboctahedron) := by
      rintro x hx y hy hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl | rfl | rfl
      all_goals
        try exact absurd rfl hne
        try exact Or.inl bot_le
        try exact Or.inr bot_le
        try exact Or.inl le_top
        try exact Or.inr le_top
      · exact Or.inl hve
      · exact Or.inl hvf
      · exact Or.inr hve
      · exact Or.inl hef
      · exact Or.inr hvf
      · exact Or.inr hef
    refine ⟨hchain, fun T hT hsub ↦ Set.Subset.antisymm hsub fun x hxT ↦ ?_⟩
    have hvT : v ∈ T := hsub (by simp [mkFlagSet, v])
    have heT : e ∈ T := hsub (by simp [mkFlagSet, e])
    have hfT : f ∈ T := hsub (by simp [mkFlagSet, f])
    have hrf : rawRank f = 2 := by dsimp [f]; cases b <;> rfl
    cases x with
    | bot | top => simp [mkFlagSet]
    | vertex w =>
      rcases hT.total hxT hvT with h1 | h2
      · have hw : vertex w = v := h1.eq_of_not_lt fun hlt ↦ by
          have := rawRank_strictMono hlt; simp [v, rawRank] at this
        rw [hw]; simp [mkFlagSet, v]
      · have hw : v = vertex w := h2.eq_of_not_lt fun hlt ↦ by
          have := rawRank_strictMono hlt; simp [v, rawRank] at this
        rw [← hw]; simp [mkFlagSet, v]
    | edge e' =>
      rcases hT.total hxT heT with h1 | h2
      · have he' : edge e' = e := h1.eq_of_not_lt fun hlt ↦ by
          have := rawRank_strictMono hlt; simp [e, rawRank] at this
        rw [he']; simp [mkFlagSet, e]
      · have he' : e = edge e' := h2.eq_of_not_lt fun hlt ↦ by
          have := rawRank_strictMono hlt; simp [e, rawRank] at this
        rw [← he']; simp [mkFlagSet, e]
    | tri d =>
      rcases hT.total hxT hfT with h1 | h2
      · have hd : tri d = f := h1.eq_of_not_lt fun hlt ↦ by
          have := rawRank_strictMono hlt; rw [hrf] at this; simp [rawRank] at this
        rw [hd]; simp [mkFlagSet, f]
      · have hd : f = tri d := h2.eq_of_not_lt fun hlt ↦ by
          have := rawRank_strictMono hlt; rw [hrf] at this; simp [rawRank] at this
        rw [← hd]; simp [mkFlagSet, f]
    | sq k =>
      rcases hT.total hxT hfT with h1 | h2
      · have hk : sq k = f := h1.eq_of_not_lt fun hlt ↦ by
          have := rawRank_strictMono hlt; rw [hrf] at this; simp [rawRank] at this
        rw [hk]; simp [mkFlagSet, f]
      · have hk : f = sq k := h2.eq_of_not_lt fun hlt ↦ by
          have := rawRank_strictMono hlt; rw [hrf] at this; simp [rawRank] at this
        rw [← hk]; simp [mkFlagSet, f]

/-- Every flag of `HemiCuboctahedron` equals `mkFlag t b` for some `(t, b) : HemiTriple × Bool`. -/
theorem eq_mkFlag_of_flag (Φ : Flag HemiCuboctahedron) :
    ∃ (t : HemiTriple) (b : Bool), Φ = mkFlag t b := by
  have hex_f : ∃ f ∈ Φ.1, rawRank f = 2 := by
    by_contra hno_f
    push Not at hno_f
    by_cases hex_e : ∃ e : HemiEdge, .edge e ∈ Φ.1
    · obtain ⟨e, he⟩ := hex_e
      let f : HemiCuboctahedron := .tri e.snd
      have hef : HemiCuboctahedron.edge e ≤ f := by simp [(· ≤ ·), leBool, f]
      have hchain_ins : IsChain (· ≤ ·) (insert f Φ.1) := by
        refine Φ.isChain.insert ?_
        intro x hx _
        cases x with
        | bot => exact Or.inr bot_le
        | top => exact Or.inl le_top
        | tri d => exact absurd rfl (hno_f (.tri d) hx)
        | sq k => exact absurd rfl (hno_f (.sq k) hx)
        | edge e' =>
          rcases Φ.le_or_le hx he with h1 | h2
          · exact Or.inr (h1.trans hef)
          · have heq : HemiCuboctahedron.edge e = .edge e' := h2.eq_of_not_lt fun hlt ↦ by
              have := rawRank_strictMono hlt; simp [rawRank] at this
            rw [← heq]; exact Or.inr hef
        | vertex v =>
          rcases Φ.le_or_le hx he with h1 | h2
          · exact Or.inr (h1.trans hef)
          · have := rawRank_strictMono.monotone h2; simp [rawRank] at this
      have hΦ_eq := Φ.2.2 hchain_ins (Set.subset_insert _ _)
      exact hno_f f (hΦ_eq ▸ Set.mem_insert _ _) rfl
    · push Not at hex_e
      by_cases hex_v : ∃ v : HemiVertex, .vertex v ∈ Φ.1
      · obtain ⟨v, hv⟩ := hex_v
        obtain ⟨e, hve⟩ := exists_edge_of_v v
        have hchain_ins : IsChain (· ≤ ·) (insert (.edge e) Φ.1) := by
          refine Φ.isChain.insert ?_
          intro x hx _
          cases x with
          | bot => exact Or.inr bot_le
          | top => exact Or.inl le_top
          | tri d => exact absurd rfl (hno_f (.tri d) hx)
          | sq k => exact absurd rfl (hno_f (.sq k) hx)
          | edge e' => exact absurd hx (hex_e e')
          | vertex w =>
            rcases Φ.le_or_le hx hv with h1 | h2
            · exact Or.inr (h1.trans hve)
            · have heq : HemiCuboctahedron.vertex v = .vertex w := h2.eq_of_not_lt fun hlt ↦ by
                have := rawRank_strictMono hlt; simp [rawRank] at this
              rw [← heq]; exact Or.inr hve
        have hΦ_eq := Φ.2.2 hchain_ins (Set.subset_insert _ _)
        exact hex_e e (hΦ_eq ▸ Set.mem_insert _ _)
      · push Not at hex_v
        let t₀ : HemiTriple := ⟨0, 1, 2, by decide, by decide, by decide⟩
        have hsub : Φ.1 ⊆ (mkFlag t₀ false).1 := by
          intro x hx
          cases x with
          | bot | top => simp [mkFlag, mkFlagSet]
          | vertex v => exact absurd hx (hex_v v)
          | edge e => exact absurd hx (hex_e e)
          | tri _ | sq _ => exact absurd rfl (hno_f _ hx)
        have hΦ_eq := Φ.2.2 (mkFlag t₀ false).isChain hsub
        have hin : HemiCuboctahedron.tri 2 ∈ Φ.1 := hΦ_eq ▸ by simp [mkFlag, mkFlagSet, t₀]
        exact hno_f (.tri 2) hin rfl
  obtain ⟨f, hfΦ, hrf⟩ := hex_f
  have hex_e : ∃ e : HemiEdge, .edge e ∈ Φ.1 := by
    by_contra hno_e
    push Not at hno_e
    by_cases hex_v : ∃ v : HemiVertex, .vertex v ∈ Φ.1
    · obtain ⟨v, hv⟩ := hex_v
      have hvf : HemiCuboctahedron.vertex v ≤ f := by
        rcases Φ.le_or_le hv hfΦ with h1 | h2
        · exact h1
        · have := rawRank_strictMono.monotone h2; rw [hrf] at this; simp [rawRank] at this
      obtain ⟨e, hve, hef⟩ := exists_edge_of_vf v f hrf hvf
      have hchain_ins : IsChain (· ≤ ·) (insert (.edge e) Φ.1) := by
        refine Φ.isChain.insert ?_
        intro x hx _
        cases x with
        | bot => exact Or.inr bot_le
        | top => exact Or.inl le_top
        | edge e' => exact absurd hx (hno_e e')
        | vertex w =>
          rcases Φ.le_or_le hx hv with h1 | h2
          · exact Or.inr (h1.trans hve)
          · have heq : HemiCuboctahedron.vertex v = .vertex w := h2.eq_of_not_lt fun hlt ↦ by
              have := rawRank_strictMono hlt; simp [rawRank] at this
            rw [← heq]; exact Or.inr hve
        | tri d =>
          rcases Φ.le_or_le hfΦ hx with h1 | h2
          · exact Or.inl (LE.le.trans hef h1)
          · have heq : HemiCuboctahedron.tri d = f := h2.eq_of_not_lt fun hlt ↦ by
              have := rawRank_strictMono hlt; rw [hrf] at this; simp [rawRank] at this
            rw [heq]; exact Or.inl hef
        | sq k =>
          rcases Φ.le_or_le hfΦ hx with h1 | h2
          · exact Or.inl (LE.le.trans hef h1)
          · have heq : HemiCuboctahedron.sq k = f := h2.eq_of_not_lt fun hlt ↦ by
              have := rawRank_strictMono hlt; rw [hrf] at this; simp [rawRank] at this
            rw [heq]; exact Or.inl hef
      have hΦ_eq := Φ.2.2 hchain_ins (Set.subset_insert _ _)
      exact hno_e e (hΦ_eq ▸ Set.mem_insert _ _)
    · push Not at hex_v
      obtain ⟨e, hef⟩ := exists_edge_of_f f hrf
      have hchain_ins : IsChain (· ≤ ·) (insert (.edge e) Φ.1) := by
        refine Φ.isChain.insert ?_
        intro x hx _
        cases x with
        | bot => exact Or.inr bot_le
        | top => exact Or.inl le_top
        | vertex w => exact absurd hx (hex_v w)
        | edge e' => exact absurd hx (hno_e e')
        | tri d =>
          rcases Φ.le_or_le hfΦ hx with h1 | h2
          · exact Or.inl (LE.le.trans hef h1)
          · have heq : HemiCuboctahedron.tri d = f := h2.eq_of_not_lt fun hlt ↦ by
              have := rawRank_strictMono hlt; rw [hrf] at this; simp [rawRank] at this
            rw [heq]; exact Or.inl hef
        | sq k =>
          rcases Φ.le_or_le hfΦ hx with h1 | h2
          · exact Or.inl (LE.le.trans hef h1)
          · have heq : HemiCuboctahedron.sq k = f := h2.eq_of_not_lt fun hlt ↦ by
              have := rawRank_strictMono hlt; rw [hrf] at this; simp [rawRank] at this
            rw [heq]; exact Or.inl hef
      have hΦ_eq := Φ.2.2 hchain_ins (Set.subset_insert _ _)
      exact hno_e e (hΦ_eq ▸ Set.mem_insert _ _)
  obtain ⟨e, heΦ⟩ := hex_e
  have hex_v : ∃ v : HemiVertex, .vertex v ∈ Φ.1 := by
    by_contra hno_v
    push Not at hno_v
    obtain ⟨v, hve⟩ := exists_vertex_of_e e
    have hchain_ins : IsChain (· ≤ ·) (insert (.vertex v) Φ.1) := by
      refine Φ.isChain.insert ?_
      intro x hx _
      cases x with
      | bot => exact Or.inr bot_le
      | top => exact Or.inl le_top
      | vertex w => exact absurd hx (hno_v w)
      | edge e' =>
        rcases Φ.le_or_le heΦ hx with h1 | h2
        · exact Or.inl (LE.le.trans hve h1)
        · have heq : HemiCuboctahedron.edge e' = .edge e := h2.eq_of_not_lt fun hlt ↦ by
            have := rawRank_strictMono hlt; simp [rawRank] at this
          rw [heq]; exact Or.inl hve
      | tri d =>
        have hef : HemiCuboctahedron.edge e ≤ .tri d := by
          rcases Φ.le_or_le heΦ hx with h1 | h2
          · exact h1
          · have := rawRank_strictMono.monotone h2; simp [rawRank] at this
        exact Or.inl (LE.le.trans hve hef)
      | sq k =>
        have hef : HemiCuboctahedron.edge e ≤ .sq k := by
          rcases Φ.le_or_le heΦ hx with h1 | h2
          · exact h1
          · have := rawRank_strictMono.monotone h2; simp [rawRank] at this
        exact Or.inl (LE.le.trans hve hef)
    have hΦ_eq := Φ.2.2 hchain_ins (Set.subset_insert _ _)
    exact hno_v v (hΦ_eq ▸ Set.mem_insert _ _)
  obtain ⟨v, hvΦ⟩ := hex_v
  have hve : leBool (.vertex v) (.edge e) = true := by
    rcases Φ.le_or_le hvΦ heΦ with h1 | h2
    · exact h1
    · have := rawRank_strictMono.monotone h2; simp [rawRank] at this
  have hef : leBool (.edge e) f = true := by
    rcases Φ.le_or_le heΦ hfΦ with h1 | h2
    · exact h1
    · have := rawRank_strictMono.monotone h2; rw [hrf] at this; simp [rawRank] at this
  obtain ⟨t, htv, hte⟩ := exists_triple_of_ve v e hve
  have hfacet : (f = .tri t.thd) ∨ (f = .sq (hemiBipartitionOfPair {t.fst, t.thd})) := by
    cases f with
    | tri d =>
      simp only [leBool, decide_eq_true_eq] at hef
      rw [← hte] at hef
      exact Or.inl (congrArg tri hef.symm)
    | sq k =>
      simp only [leBool, decide_eq_true_eq] at hef
      rw [← hte] at hef
      exact Or.inr (congrArg sq hef.symm)
    | _ => simp [rawRank] at hrf
  rcases hfacet with rfl | rfl
  · refine ⟨t, false, Flag.ext ?_⟩
    symm
    apply (mkFlag t false).2.2 Φ.isChain
    intro x hx
    simp only [mkFlag, mkFlagSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Φ.2.bot_mem
    · rwa [htv]
    · rwa [hte]
    · exact hfΦ
    · exact Φ.2.top_mem
  · refine ⟨t, true, Flag.ext ?_⟩
    symm
    apply (mkFlag t true).2.2 Φ.isChain
    intro x hx
    simp only [mkFlag, mkFlagSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Φ.2.bot_mem
    · rwa [htv]
    · rwa [hte]
    · exact hfΦ
    · exact Φ.2.top_mem

/-! ### Polytopality, $S_4$ Automorphism Action, and Two-Orbit Structure -/

/-- Decidable diamond verification on rank-2 intervals of `HemiCuboctahedron`. -/
private lemma diamond_bot_edge :
    ∀ e : HemiEdge, ∃ v₁ v₂ : HemiVertex, v₁ ≠ v₂ ∧
      ∀ v : HemiVertex, leBool (.vertex v) (.edge e) = true ↔ (v = v₁ ∨ v = v₂) := by
  decide

private lemma diamond_vertex_tri :
    ∀ (v : HemiVertex) (d : Fin 4), leBool (.vertex v) (.tri d) = true →
      ∃ e₁ e₂ : HemiEdge, e₁ ≠ e₂ ∧
        ∀ e : HemiEdge,
          (leBool (.vertex v) (.edge e) = true ∧ leBool (.edge e) (.tri d) = true) ↔
            (e = e₁ ∨ e = e₂) := by
  decide

private lemma diamond_vertex_sq :
    ∀ (v : HemiVertex) (k : Fin 3), leBool (.vertex v) (.sq k) = true →
      ∃ e₁ e₂ : HemiEdge, e₁ ≠ e₂ ∧
        ∀ e : HemiEdge,
          (leBool (.vertex v) (.edge e) = true ∧ leBool (.edge e) (.sq k) = true) ↔
            (e = e₁ ∨ e = e₂) := by
  decide

private lemma diamond_edge_top :
    ∀ e : HemiEdge, ∃ d : Fin 4, ∃ k : Fin 3,
      (∀ d' : Fin 4, leBool (.edge e) (.tri d') = true ↔ d' = d) ∧
      (∀ k' : Fin 3, leBool (.edge e) (.sq k') = true ↔ k' = k) := by
  decide

/-- Elementary flag-adjacency operations on `HemiTriple × Bool`. -/
private def swap0 (t : HemiTriple) : HemiTriple :=
  let z : Fin 4 :=
    if (0 : Fin 4) ≠ t.fst ∧ (0 : Fin 4) ≠ t.snd ∧ (0 : Fin 4) ≠ t.thd then 0
    else if (1 : Fin 4) ≠ t.fst ∧ (1 : Fin 4) ≠ t.snd ∧ (1 : Fin 4) ≠ t.thd then 1
    else if (2 : Fin 4) ≠ t.fst ∧ (2 : Fin 4) ≠ t.snd ∧ (2 : Fin 4) ≠ t.thd then 2
    else 3
  have hz : z ≠ t.fst ∧ z ≠ t.snd ∧ z ≠ t.thd := by revert t; decide
  ⟨t.fst, z, t.thd, hz.1.symm, t.ne₁₃, hz.2.2⟩

private def swap1 (t : HemiTriple) (b : Bool) : HemiTriple :=
  if b then
    let z : Fin 4 :=
      if (0 : Fin 4) ≠ t.fst ∧ (0 : Fin 4) ≠ t.snd ∧ (0 : Fin 4) ≠ t.thd then 0
      else if (1 : Fin 4) ≠ t.fst ∧ (1 : Fin 4) ≠ t.snd ∧ (1 : Fin 4) ≠ t.thd then 1
      else if (2 : Fin 4) ≠ t.fst ∧ (2 : Fin 4) ≠ t.snd ∧ (2 : Fin 4) ≠ t.thd then 2
      else 3
    have hz : z ≠ t.fst ∧ z ≠ t.snd ∧ z ≠ t.thd := by revert t; decide
    ⟨t.snd, t.fst, z, t.ne₁₂.symm, hz.2.1.symm, hz.1.symm⟩
  else
    ⟨t.snd, t.fst, t.thd, t.ne₁₂.symm, t.ne₂₃, t.ne₁₃⟩

private lemma adj_swap0 (t : HemiTriple) (b : Bool) :
    Adjacent (mkFlag t b) (mkFlag (swap0 t) b) := by
  have hcheck : tripleVertex t ≠ tripleVertex (swap0 t) ∧
      tripleEdge t = tripleEdge (swap0 t) ∧
      (if b then sq (hemiBipartitionOfPair {t.fst, t.thd}) else tri t.thd) =
      (if b then sq (hemiBipartitionOfPair {(swap0 t).fst, (swap0 t).thd})
        else tri (swap0 t).thd) := by
    revert t b; decide
  refine ⟨.vertex (tripleVertex t), by simp [mkFlag, mkFlagSet],
    .vertex (tripleVertex (swap0 t)), by simp [mkFlag, mkFlagSet],
    fun h ↦ hcheck.1 (by injection h), ?_⟩
  ext x
  simp only [mkFlag, mkFlagSet, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
    hcheck.2.1, hcheck.2.2]
  cases x with
  | bot | top | edge _ => simp
  | tri _ | sq _ => cases b <;> simp
  | vertex v =>
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, reduceCtorEq, or_false,
      false_or, vertex.injEq]
    · constructor <;> (rintro ⟨rfl, h⟩; exact absurd rfl h)
    · constructor <;> (rintro ⟨rfl, h⟩; exact absurd rfl h)

private lemma adj_swap1 (t : HemiTriple) (b : Bool) :
    Adjacent (mkFlag t b) (mkFlag (swap1 t b) b) := by
  have hcheck : tripleEdge t ≠ tripleEdge (swap1 t b) ∧
      tripleVertex t = tripleVertex (swap1 t b) ∧
      (if b then sq (hemiBipartitionOfPair {t.fst, t.thd}) else tri t.thd) =
      (if b then sq (hemiBipartitionOfPair {(swap1 t b).fst, (swap1 t b).thd})
        else tri (swap1 t b).thd) := by
    revert t b; decide
  refine ⟨.edge (tripleEdge t), by simp [mkFlag, mkFlagSet],
    .edge (tripleEdge (swap1 t b)), by simp [mkFlag, mkFlagSet],
    fun h ↦ hcheck.1 (by injection h), ?_⟩
  ext x
  simp only [mkFlag, mkFlagSet, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
    hcheck.2.1, hcheck.2.2]
  cases x with
  | bot | top | vertex _ => simp
  | tri _ | sq _ => cases b <;> simp
  | edge e =>
    simp only [reduceCtorEq, or_false, false_or, edge.injEq]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, reduceCtorEq, or_false]
    · constructor <;> (rintro ⟨rfl, h⟩; exact absurd rfl h)
    · constructor <;> (rintro ⟨rfl, h⟩; exact absurd rfl h)

private lemma adj_swap2 (t : HemiTriple) (b : Bool) :
    Adjacent (mkFlag t b) (mkFlag t (!b)) := by
  have hne : (if b then sq (hemiBipartitionOfPair {t.fst, t.thd}) else tri t.thd) ≠
      (if !b then sq (hemiBipartitionOfPair {t.fst, t.thd}) else tri t.thd) := by
    cases b <;> simp
  refine ⟨if b then sq (hemiBipartitionOfPair {t.fst, t.thd}) else tri t.thd,
    by simp [mkFlag, mkFlagSet],
    if !b then sq (hemiBipartitionOfPair {t.fst, t.thd}) else tri t.thd,
    by simp [mkFlag, mkFlagSet], hne, ?_⟩
  ext x
  simp only [mkFlag, mkFlagSet, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases b <;> cases x <;> simp

/-- Action of a permutation `σ : Equiv.Perm (Fin 4)` on the 27 faces of `HemiCuboctahedron`. -/
@[expose] def permFace (σ : Equiv.Perm (Fin 4)) : HemiCuboctahedron → HemiCuboctahedron
  | .bot => .bot
  | .vertex v => .vertex ⟨v.1.map σ.toEmbedding, by rw [Finset.card_map, v.2]⟩
  | .edge e => .edge ⟨σ e.fst, σ e.snd, fun h ↦ e.ne (σ.injective h)⟩
  | .tri d => .tri (σ d)
  | .sq k =>
    let pair : Finset (Fin 4) :=
      if k = 0 then {0, 1} else if k = 1 then {0, 2} else {0, 3}
    .sq (hemiBipartitionOfPair (pair.map σ.toEmbedding))
  | .top => .top

private lemma hemiBipartitionOfPair_map_eq (σ : Equiv.Perm (Fin 4)) (s : Finset (Fin 4))
    (hs : s.card = 2) :
    hemiBipartitionOfPair (s.map σ.toEmbedding) =
      hemiBipartitionOfPair
        ((if hemiBipartitionOfPair s = 0 then ({0, 1} : Finset (Fin 4))
          else if hemiBipartitionOfPair s = 1 then {0, 2} else {0, 3}).map σ.toEmbedding) := by
  have hpair : s = (if hemiBipartitionOfPair s = 0 then ({0, 1} : Finset (Fin 4))
      else if hemiBipartitionOfPair s = 1 then {0, 2} else {0, 3}) ∨
      s = Finset.univ \ (if hemiBipartitionOfPair s = 0 then ({0, 1} : Finset (Fin 4))
      else if hemiBipartitionOfPair s = 1 then {0, 2} else {0, 3}) := by
    revert s hs; decide
  rcases hpair with h | h
  · rw [← h]
  · have hcompl : ∀ (t : Finset (Fin 4)), t.card = 2 →
        hemiBipartitionOfPair (Finset.univ \ t) = hemiBipartitionOfPair t := by decide
    let p0 := if hemiBipartitionOfPair s = 0 then ({0, 1} : Finset (Fin 4))
      else if hemiBipartitionOfPair s = 1 then {0, 2} else {0, 3}
    have hmap_compl : (Finset.univ \ p0).map σ.toEmbedding =
        Finset.univ \ (p0.map σ.toEmbedding) := by
      ext z
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_sdiff, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨y, hy, rfl⟩ ⟨w, hw, hwz⟩
        exact hy ((σ.injective hwz) ▸ hw)
      · intro hz
        refine ⟨σ.symm z, fun hmem ↦ hz ⟨σ.symm z, hmem, σ.apply_symm_apply z⟩,
          σ.apply_symm_apply z⟩
    have hp0_card : (p0.map σ.toEmbedding).card = 2 := by
      rw [Finset.card_map]
      dsimp [p0]
      split_ifs <;> decide
    calc hemiBipartitionOfPair (s.map σ.toEmbedding)
        = hemiBipartitionOfPair ((Finset.univ \ p0).map σ.toEmbedding) := by rw [h]
      _ = hemiBipartitionOfPair (Finset.univ \ (p0.map σ.toEmbedding)) := by rw [hmap_compl]
      _ = hemiBipartitionOfPair (p0.map σ.toEmbedding) := hcompl _ hp0_card

private lemma permFace_comp (σ τ : Equiv.Perm (Fin 4)) (x : HemiCuboctahedron) :
    permFace τ (permFace σ x) = permFace (σ.trans τ) x := by
  cases x with
  | bot | top | tri _ | edge _ => rfl
  | vertex v =>
    apply congrArg vertex
    apply Subtype.ext
    simp [Finset.map_map]
  | sq k =>
    apply congrArg sq
    dsimp [permFace]
    let p0 : Finset (Fin 4) := if k = 0 then {0, 1} else if k = 1 then {0, 2} else {0, 3}
    have hp0_card : (p0.map σ.toEmbedding).card = 2 := by
      rw [Finset.card_map]; dsimp [p0]; split_ifs <;> decide
    have h1 := hemiBipartitionOfPair_map_eq τ (p0.map σ.toEmbedding) hp0_card
    rw [← h1]
    congr 1
    simp [Finset.map_map, p0]

private lemma permFace_one (x : HemiCuboctahedron) : permFace 1 x = x := by
  cases x with
  | bot | top | tri _ | edge _ => rfl
  | vertex v =>
    apply congrArg vertex
    apply Subtype.ext
    change v.1.map (Equiv.refl (Fin 4)).toEmbedding = v.1
    simp
  | sq k =>
    apply congrArg sq
    fin_cases k <;> decide

lemma permFace_le_iff (σ : Equiv.Perm (Fin 4)) (a b : HemiCuboctahedron) :
    permFace σ a ≤ permFace σ b ↔ a ≤ b := by
  have hmem : ∀ (v : Finset (Fin 4)) (x : Fin 4),
      σ x ∈ v.map σ.toEmbedding ↔ x ∈ v := fun _ _ ↦ by simp
  have hmap_pair : ∀ (x d : Fin 4),
      ({σ x, σ d} : Finset (Fin 4)) = ({x, d} : Finset (Fin 4)).map σ.toEmbedding := by
    intro x d
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨x, Or.inl rfl, rfl⟩
      · exact ⟨d, Or.inr rfl, rfl⟩
    · rintro ⟨w, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hsq_inj : ∀ k₁ k₂ : Fin 3,
      permFace σ (.sq k₁) = permFace σ (.sq k₂) ↔ k₁ = k₂ := by
    intro k₁ k₂
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have h' := congrArg (permFace σ⁻¹) h
    rw [permFace_comp, permFace_comp] at h'
    have hinv : σ.trans σ⁻¹ = 1 := Equiv.self_trans_symm σ
    rw [hinv, permFace_one, permFace_one] at h'
    injection h'
  have hbp_eq : ∀ (s : Finset (Fin 4)) (hs : s.card = 2) (k : Fin 3),
      hemiBipartitionOfPair (s.map σ.toEmbedding) =
        hemiBipartitionOfPair
          ((if k = 0 then ({0, 1} : Finset (Fin 4))
            else if k = 1 then {0, 2} else {0, 3}).map σ.toEmbedding) ↔
      hemiBipartitionOfPair s = k := by
    intro s hs k
    rw [hemiBipartitionOfPair_map_eq σ s hs]
    have hinj : ∀ a b : Fin 3,
        hemiBipartitionOfPair
          ((if a = 0 then ({0, 1} : Finset (Fin 4))
            else if a = 1 then {0, 2} else {0, 3}).map σ.toEmbedding) =
        hemiBipartitionOfPair
          ((if b = 0 then ({0, 1} : Finset (Fin 4))
            else if b = 1 then {0, 2} else {0, 3}).map σ.toEmbedding) ↔ a = b := by
      intro a b
      have := hsq_inj a b
      simpa [permFace] using this
    exact hinj (hemiBipartitionOfPair s) k
  cases a <;> cases b <;>
    simp only [LE.le, leBool, permFace, decide_eq_true_eq, Bool.false_eq_true]
  · simp only [Subtype.ext_iff]
    constructor
    · intro h; ext z; rw [← hmem _ z, h, hmem]
    · intro h; rw [h]
  · rw [hmem, hmem]
  · rw [hmem]
  · rename_i v k
    exact not_congr (hbp_eq v.1 v.2 k)
  · simp only [HemiEdge.ext_iff, EmbeddingLike.apply_eq_iff_eq]
  · simp only [EmbeddingLike.apply_eq_iff_eq]
  · rename_i e k
    rw [hmap_pair]
    exact hbp_eq {e.fst, e.snd} (Finset.card_pair e.ne) k
  · simp only [EmbeddingLike.apply_eq_iff_eq]
  · rename_i k₁ k₂
    have := hsq_inj k₁ k₂
    simpa [permFace] using this

/-- Every permutation `σ ∈ Equiv.Perm (Fin 4)` defines an automorphism of `HemiCuboctahedron`. -/
@[expose] def permAut (σ : Equiv.Perm (Fin 4)) : Aut HemiCuboctahedron where
  toOrderIso :=
    { toFun := permFace σ
      invFun := permFace σ⁻¹
      left_inv := fun x ↦ by
        rw [permFace_comp]
        have h : σ.trans σ⁻¹ = 1 := Equiv.self_trans_symm σ
        rw [h, permFace_one]
      right_inv := fun x ↦ by
        rw [permFace_comp]
        have h : σ⁻¹.trans σ = 1 := Equiv.symm_trans_self σ
        rw [h, permFace_one]
      map_rel_iff' := fun {a b} ↦ permFace_le_iff σ a b }

@[simp]
theorem actFace_permAut (x : HemiCuboctahedron) (σ : Equiv.Perm (Fin 4)) :
    actFace x (permAut σ) = permFace σ x :=
  rfl

private def hemiFacet (t : HemiTriple) (b : Bool) : HemiCuboctahedron :=
  if b then .sq (hemiBipartitionOfPair {t.fst, t.thd}) else .tri t.thd

private def hemiKeepCommon (a : HemiTriple) (ba : Bool) (c : HemiTriple) (bc : Bool)
    (x : HemiTriple) (bx : Bool) : Bool :=
  (if tripleVertex a = tripleVertex c then decide (tripleVertex x = tripleVertex a) else true) &&
  (if tripleEdge a = tripleEdge c then decide (tripleEdge x = tripleEdge a) else true) &&
  (if hemiFacet a ba = hemiFacet c bc then decide (hemiFacet x bx = hemiFacet a ba) else true)

private def addUnique {α : Type} [DecidableEq α] : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc => if x ∈ acc then addUnique xs acc else addUnique xs (x :: acc)

private lemma mem_addUnique {α : Type} [DecidableEq α] (xs acc : List α) {p : α}
    (hp : p ∈ addUnique xs acc) : p ∈ xs ∨ p ∈ acc := by
  induction xs generalizing acc with
  | nil => exact Or.inr hp
  | cons x xs ih =>
    dsimp only [addUnique] at hp
    split_ifs at hp with h
    · rcases ih acc hp with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem x h1)
      · exact Or.inr h2
    · rcases ih (x :: acc) hp with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem x h1)
      · rcases List.mem_cons.mp h2 with rfl | hacc
        · exact Or.inl (List.mem_cons_self ..)
        · exact Or.inr hacc

private def hemiReach (a : HemiTriple) (ba : Bool) (c : HemiTriple) (bc : Bool) :
    ℕ → List (HemiTriple × Bool) → List (HemiTriple × Bool) → List (HemiTriple × Bool)
  | 0, visited, _ => visited
  | m + 1, visited, frontier =>
    let rawNexts := frontier.flatMap fun cur ↦
      [(swap0 cur.1, cur.2), (swap1 cur.1 cur.2, cur.2), (cur.1, !cur.2)].filter
        fun nxt ↦ hemiKeepCommon a ba c bc nxt.1 nxt.2 && decide (nxt ∉ visited)
    let newFrontier := addUnique rawNexts []
    hemiReach a ba c bc m (newFrontier ++ visited) newFrontier

private lemma hemiReach_base96 :
    ∀ (ba : Bool) (c : HemiTriple) (bc : Bool),
      let t₀ : HemiTriple := ⟨0, 1, 2, by decide, by decide, by decide⟩
      (c, bc) ∈ hemiReach t₀ ba c bc 8 [(t₀, ba)] [(t₀, ba)] := by
  decide

private lemma permAut_mkFlag (σ : Equiv.Perm (Fin 4)) (t : HemiTriple) (b : Bool) :
    actFlag (mkFlag t b) (permAut σ) =
      mkFlag ⟨σ t.fst, σ t.snd, σ t.thd,
        fun h ↦ t.ne₁₂ (σ.injective h), fun h ↦ t.ne₁₃ (σ.injective h),
        fun h ↦ t.ne₂₃ (σ.injective h)⟩ b := by
  let t' : HemiTriple := ⟨σ t.fst, σ t.snd, σ t.thd,
    fun h ↦ t.ne₁₂ (σ.injective h), fun h ↦ t.ne₁₃ (σ.injective h),
    fun h ↦ t.ne₂₃ (σ.injective h)⟩
  apply Flag.ext
  symm
  apply (mkFlag t' b).2.2 (actFlag (mkFlag t b) (permAut σ)).isChain
  intro x hx
  simp only [mkFlag, mkFlagSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact (actFlag (mkFlag t b) (permAut σ)).2.bot_mem
  · have hv : actFace (.vertex (tripleVertex t)) (permAut σ) = .vertex (tripleVertex t') := by
      apply congrArg vertex
      apply Subtype.ext
      ext z
      simp only [tripleVertex, t', Finset.mem_map, Equiv.coe_toEmbedding,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨w, rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨t.fst, Or.inl rfl, rfl⟩
        · exact ⟨t.snd, Or.inr rfl, rfl⟩
    rw [← hv]
    exact actFace_mem_actFlag (Φ := mkFlag t b) (by simp [mkFlag, mkFlagSet]) (permAut σ)
  · have he : actFace (.edge (tripleEdge t)) (permAut σ) = .edge (tripleEdge t') := rfl
    rw [← he]
    exact actFace_mem_actFlag (Φ := mkFlag t b) (by simp [mkFlag, mkFlagSet]) (permAut σ)
  · have hf : actFace (hemiFacet t b) (permAut σ) = hemiFacet t' b := by
      rw [actFace_permAut]
      cases b
      · rfl
      · dsimp only [hemiFacet, ite_true, permFace]
        apply congrArg sq
        have hmap : ({t'.fst, t'.thd} : Finset (Fin 4)) =
            ({t.fst, t.thd} : Finset (Fin 4)).map σ.toEmbedding := by
          ext z
          simp only [t', Finset.mem_insert, Finset.mem_singleton, Finset.mem_map,
            Equiv.coe_toEmbedding]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨t.fst, Or.inl rfl, rfl⟩
            · exact ⟨t.thd, Or.inr rfl, rfl⟩
          · rintro ⟨w, rfl | rfl, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
        rw [hmap, hemiBipartitionOfPair_map_eq σ {t.fst, t.thd} (Finset.card_pair t.ne₁₃)]
    change hemiFacet t' b ∈ (actFlag (mkFlag t b) (permAut σ)).1
    rw [← hf]
    exact actFace_mem_actFlag (Φ := mkFlag t b)
      (by simp [mkFlag, mkFlagSet, hemiFacet]) (permAut σ)
  · exact (actFlag (mkFlag t b) (permAut σ)).2.top_mem

private lemma exists_perm_of_hemiTriple (t : HemiTriple) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = t.fst ∧ σ 1 = t.snd ∧ σ 2 = t.thd := by
  let z : Fin 4 :=
    if (0 : Fin 4) ≠ t.fst ∧ (0 : Fin 4) ≠ t.snd ∧ (0 : Fin 4) ≠ t.thd then 0
    else if (1 : Fin 4) ≠ t.fst ∧ (1 : Fin 4) ≠ t.snd ∧ (1 : Fin 4) ≠ t.thd then 1
    else if (2 : Fin 4) ≠ t.fst ∧ (2 : Fin 4) ≠ t.snd ∧ (2 : Fin 4) ≠ t.thd then 2
    else 3
  let f : Fin 4 → Fin 4 := fun i ↦
    if i = 0 then t.fst else if i = 1 then t.snd else if i = 2 then t.thd else z
  have hbij : Function.Bijective f := by
    have hinj : Function.Injective f := by
      have hz : z ≠ t.fst ∧ z ≠ t.snd ∧ z ≠ t.thd := by revert t; decide
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp [f] at hab <;>
        first | rfl | exact absurd hab t.ne₁₂ | exact absurd hab.symm t.ne₁₂
              | exact absurd hab t.ne₁₃ | exact absurd hab.symm t.ne₁₃
              | exact absurd hab t.ne₂₃ | exact absurd hab.symm t.ne₂₃
              | exact absurd hab.symm hz.1 | exact absurd hab hz.1
              | exact absurd hab.symm hz.2.1 | exact absurd hab hz.2.1
              | exact absurd hab.symm hz.2.2 | exact absurd hab hz.2.2
    exact Finite.injective_iff_bijective.mp hinj
  exact ⟨Equiv.ofBijective f hbij, rfl, rfl, rfl⟩

private lemma exists_mem_rawRank_eq (C : Set HemiCuboctahedron)
    (hC : IsMaxChain (· ≤ ·) C) {k : ℤ} (hk1 : -1 ≤ k) (hk2 : k ≤ 3) :
    ∃ x ∈ C, rawRank x = k := by
  obtain ⟨t, b, heq⟩ := eq_mkFlag_of_flag ⟨C, hC⟩
  have hC_eq : C = mkFlagSet t b := congrArg Subtype.val heq
  rw [hC_eq]
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl
  · exact ⟨.bot, by simp [mkFlagSet], rfl⟩
  · exact ⟨.vertex (tripleVertex t), by simp [mkFlagSet], rfl⟩
  · exact ⟨.edge (tripleEdge t), by simp [mkFlagSet], rfl⟩
  · refine ⟨if b then .sq (hemiBipartitionOfPair {t.fst, t.thd}) else .tri t.thd,
      by simp [mkFlagSet], ?_⟩
    cases b <;> rfl
  · exact ⟨.top, by simp [mkFlagSet], rfl⟩

/-- `HemiCuboctahedron` is a concrete abstract 3-polytope. -/
instance instIsAbstractPolytope : IsAbstractPolytope HemiCuboctahedron 3 where
  exists_rank := ⟨rawRank, rawRank_strictMono, fun x ↦ by cases x <;> simp [rawRank],
    fun C hC _ hk1 hk2 ↦ exists_mem_rawRank_eq C hC hk1 hk2⟩
  diamond := by
    intro F G hFG ⟨H, hFH, hHG⟩
    have h1 := rawRank_strictMono hFH.lt
    have h2 := rawRank_strictMono hHG.lt
    have hF_lo : -1 ≤ rawRank F := by cases F <;> simp [rawRank]
    have hG_hi : rawRank G ≤ 3 := by cases G <;> simp [rawRank]
    have hstep1 : rawRank H = rawRank F + 1 := by
      obtain ⟨Φ, hFΦ, hHΦ⟩ := exists_flag_mem_pair hFH.lt.le
      obtain ⟨t, b, rfl⟩ := eq_mkFlag_of_flag Φ
      by_contra hne
      have hlt2 : rawRank F + 1 < rawRank H := by omega
      have hmid_mem : ∃ M ∈ (mkFlag t b).1, rawRank M = rawRank F + 1 := by
        have hk : rawRank F + 1 = 0 ∨ rawRank F + 1 = 1 ∨ rawRank F + 1 = 2 := by omega
        rcases hk with h | h | h
        · exact ⟨.vertex (tripleVertex t), by simp [mkFlag, mkFlagSet], by rw [h]; rfl⟩
        · exact ⟨.edge (tripleEdge t), by simp [mkFlag, mkFlagSet], by rw [h]; rfl⟩
        · refine ⟨if b then .sq (hemiBipartitionOfPair {t.fst, t.thd}) else .tri t.thd,
            by simp [mkFlag, mkFlagSet], ?_⟩
          rw [h]; cases b <;> rfl
      obtain ⟨M, hMΦ, hrM⟩ := hmid_mem
      have hFM : F < M := by
        rcases (mkFlag t b).le_or_le hFΦ hMΦ with h | h
        · exact h.lt_of_ne fun heq ↦ by rw [heq] at hrM; omega
        · have := rawRank_strictMono.monotone h; omega
      have hMH : M < H := by
        rcases (mkFlag t b).le_or_le hMΦ hHΦ with h | h
        · exact h.lt_of_ne fun heq ↦ by rw [heq] at hrM; omega
        · have := rawRank_strictMono.monotone h; omega
      exact hFH.2 hFM hMH
    have hstep2 : rawRank G = rawRank H + 1 := by
      obtain ⟨Φ, hHΦ, hGΦ⟩ := exists_flag_mem_pair hHG.lt.le
      obtain ⟨t, b, rfl⟩ := eq_mkFlag_of_flag Φ
      by_contra hne
      have hlt2 : rawRank H + 1 < rawRank G := by omega
      have hmid_mem : ∃ M ∈ (mkFlag t b).1, rawRank M = rawRank H + 1 := by
        have hk : rawRank H + 1 = 0 ∨ rawRank H + 1 = 1 ∨ rawRank H + 1 = 2 := by omega
        rcases hk with h | h | h
        · exact ⟨.vertex (tripleVertex t), by simp [mkFlag, mkFlagSet], by rw [h]; rfl⟩
        · exact ⟨.edge (tripleEdge t), by simp [mkFlag, mkFlagSet], by rw [h]; rfl⟩
        · refine ⟨if b then .sq (hemiBipartitionOfPair {t.fst, t.thd}) else .tri t.thd,
            by simp [mkFlag, mkFlagSet], ?_⟩
          rw [h]; cases b <;> rfl
      obtain ⟨M, hMΦ, hrM⟩ := hmid_mem
      have hHM : H < M := by
        rcases (mkFlag t b).le_or_le hHΦ hMΦ with h | h
        · exact h.lt_of_ne fun heq ↦ by rw [heq] at hrM; omega
        · have := rawRank_strictMono.monotone h; omega
      have hMG : M < G := by
        rcases (mkFlag t b).le_or_le hMΦ hGΦ with h | h
        · exact h.lt_of_ne fun heq ↦ by rw [heq] at hrM; omega
        · have := rawRank_strictMono.monotone h; omega
      exact hHG.2 hHM hMG
    have hcases : (rawRank F = -1 ∧ rawRank G = 1) ∨
        (rawRank F = 0 ∧ rawRank G = 2) ∨ (rawRank F = 1 ∧ rawRank G = 3) := by omega
    rcases hcases with ⟨hrF, hrG⟩ | ⟨hrF, hrG⟩ | ⟨hrF, hrG⟩
    · have hFb : F = .bot := by cases F <;> simp [rawRank] at hrF ⊢
      subst hFb
      cases G with
      | edge e =>
        obtain ⟨v₁, v₂, hne, hbet⟩ := diamond_bot_edge e
        refine ⟨.vertex v₁, .vertex v₂, fun h ↦ hne (by injection h), fun K ↦ ?_⟩
        constructor
        · rintro ⟨hFK, hKG⟩
          have hrK : rawRank K = 0 := by
            have := rawRank_strictMono hFK; have := rawRank_strictMono hKG
            simp [rawRank] at *; omega
          cases K with
          | vertex v =>
            rcases (hbet v).mp hKG.le with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
          | _ => simp [rawRank] at hrK
        · rintro (rfl | rfl)
          · exact ⟨lt_of_le_of_ne rfl (by rintro ⟨⟩),
              lt_of_le_of_ne ((hbet v₁).mpr (Or.inl rfl)) (by rintro ⟨⟩)⟩
          · exact ⟨lt_of_le_of_ne rfl (by rintro ⟨⟩),
              lt_of_le_of_ne ((hbet v₂).mpr (Or.inr rfl)) (by rintro ⟨⟩)⟩
      | _ => simp [rawRank] at hrG
    · cases F with
      | vertex v =>
        cases G with
        | tri d =>
          obtain ⟨e₁, e₂, hne, hbet⟩ := diamond_vertex_tri v d hFG.le
          refine ⟨.edge e₁, .edge e₂, fun h ↦ hne (by injection h), fun K ↦ ?_⟩
          constructor
          · rintro ⟨hFK, hKG⟩
            have hrK : rawRank K = 1 := by
              have := rawRank_strictMono hFK; have := rawRank_strictMono hKG
              simp [rawRank] at *; omega
            cases K with
            | edge e =>
              rcases (hbet e).mp ⟨hFK.le, hKG.le⟩ with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
            | _ => simp [rawRank] at hrK
          · rintro (rfl | rfl)
            · have h := (hbet e₁).mpr (Or.inl rfl)
              exact ⟨lt_of_le_of_ne h.1 (by rintro ⟨⟩), lt_of_le_of_ne h.2 (by rintro ⟨⟩)⟩
            · have h := (hbet e₂).mpr (Or.inr rfl)
              exact ⟨lt_of_le_of_ne h.1 (by rintro ⟨⟩), lt_of_le_of_ne h.2 (by rintro ⟨⟩)⟩
        | sq k =>
          obtain ⟨e₁, e₂, hne, hbet⟩ := diamond_vertex_sq v k hFG.le
          refine ⟨.edge e₁, .edge e₂, fun h ↦ hne (by injection h), fun K ↦ ?_⟩
          constructor
          · rintro ⟨hFK, hKG⟩
            have hrK : rawRank K = 1 := by
              have := rawRank_strictMono hFK; have := rawRank_strictMono hKG
              simp [rawRank] at *; omega
            cases K with
            | edge e =>
              rcases (hbet e).mp ⟨hFK.le, hKG.le⟩ with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
            | _ => simp [rawRank] at hrK
          · rintro (rfl | rfl)
            · have h := (hbet e₁).mpr (Or.inl rfl)
              exact ⟨lt_of_le_of_ne h.1 (by rintro ⟨⟩), lt_of_le_of_ne h.2 (by rintro ⟨⟩)⟩
            · have h := (hbet e₂).mpr (Or.inr rfl)
              exact ⟨lt_of_le_of_ne h.1 (by rintro ⟨⟩), lt_of_le_of_ne h.2 (by rintro ⟨⟩)⟩
        | _ => simp [rawRank] at hrG
      | _ => simp [rawRank] at hrF
    · have hGt : G = .top := by cases G <;> simp [rawRank] at hrG ⊢
      subst hGt
      cases F with
      | edge e =>
        obtain ⟨d, k, hd, hk⟩ := diamond_edge_top e
        refine ⟨.tri d, .sq k, by rintro ⟨⟩, fun K ↦ ?_⟩
        constructor
        · rintro ⟨hFK, hKG⟩
          have hrK : rawRank K = 2 := by
            have := rawRank_strictMono hFK; have := rawRank_strictMono hKG
            simp [rawRank] at *; omega
          cases K with
          | tri d' => exact Or.inl (congrArg tri ((hd d').mp hFK.le))
          | sq k' => exact Or.inr (congrArg sq ((hk k').mp hFK.le))
          | _ => simp [rawRank] at hrK
        · rintro (rfl | rfl)
          · exact ⟨lt_of_le_of_ne ((hd d).mpr rfl) (by rintro ⟨⟩),
              lt_of_le_of_ne rfl (by rintro ⟨⟩)⟩
          · exact ⟨lt_of_le_of_ne ((hk k).mpr rfl) (by rintro ⟨⟩),
              lt_of_le_of_ne rfl (by rintro ⟨⟩)⟩
      | _ => simp [rawRank] at hrF
  stronglyFlagConnected := by
    intro Φ Ψ
    obtain ⟨t₁, b₁, rfl⟩ := eq_mkFlag_of_flag Φ
    obtain ⟨t₂, b₂, rfl⟩ := eq_mkFlag_of_flag Ψ
    let t₀ : HemiTriple := ⟨0, 1, 2, by decide, by decide, by decide⟩
    have hact_sfc : ∀ (g : Aut HemiCuboctahedron) (A B : Flag HemiCuboctahedron),
        Relation.ReflTransGen
          (fun Λ₁ Λ₂ ↦ Adjacent Λ₁ Λ₂ ∧ (A.1 ∩ B.1) ⊆ Λ₁.1 ∧ (A.1 ∩ B.1) ⊆ Λ₂.1) A B →
        Relation.ReflTransGen
          (fun Λ₁ Λ₂ ↦ Adjacent Λ₁ Λ₂ ∧
            ((actFlag A g).1 ∩ (actFlag B g).1) ⊆ Λ₁.1 ∧
            ((actFlag A g).1 ∩ (actFlag B g).1) ⊆ Λ₂.1) (actFlag A g) (actFlag B g) := by
      intro g A B h
      have hgen : ∀ {C : Flag HemiCuboctahedron},
          Relation.ReflTransGen
            (fun Λ₁ Λ₂ ↦ Adjacent Λ₁ Λ₂ ∧ (A.1 ∩ B.1) ⊆ Λ₁.1 ∧ (A.1 ∩ B.1) ⊆ Λ₂.1) A C →
          Relation.ReflTransGen
            (fun Λ₁ Λ₂ ↦ Adjacent Λ₁ Λ₂ ∧
              ((actFlag A g).1 ∩ (actFlag B g).1) ⊆ Λ₁.1 ∧
              ((actFlag A g).1 ∩ (actFlag B g).1) ⊆ Λ₂.1) (actFlag A g) (actFlag C g) := by
        intro C hAC
        induction hAC with
        | refl => exact Relation.ReflTransGen.refl
        | @tail Λ₁ Λ₂ _ hstep ih =>
          refine ih.tail ⟨?_, ?_, ?_⟩
          · rcases hstep.1 with ⟨x, hx1, y, hy2, hxy, hdiff⟩
            refine ⟨actFace x g, actFace_mem_actFlag hx1 g,
              actFace y g, actFace_mem_actFlag hy2 g,
              fun heq ↦ hxy (actFace_injective g heq), ?_⟩
            ext z
            simp only [Set.mem_sdiff, Set.mem_singleton_iff, mem_actFlag_iff]
            have h1 : (¬ actFace z g⁻¹ = x) ↔ (¬ z = actFace x g) :=
              ⟨fun h heq ↦ h (by rw [heq, actFace_inv]),
               fun h heq ↦ h (by rw [← heq, actFace_inv_right])⟩
            have h2 : (¬ actFace z g⁻¹ = y) ↔ (¬ z = actFace y g) :=
              ⟨fun h heq ↦ h (by rw [heq, actFace_inv]),
               fun h heq ↦ h (by rw [← heq, actFace_inv_right])⟩
            rw [← h1, ← h2]
            have hz := Set.ext_iff.mp hdiff (actFace z g⁻¹)
            simpa only [Set.mem_sdiff, Set.mem_singleton_iff] using hz
          · intro z ⟨hzA, hzB⟩
            rw [mem_actFlag_iff] at hzA hzB ⊢
            exact hstep.2.1 ⟨hzA, hzB⟩
          · intro z ⟨hzA, hzB⟩
            rw [mem_actFlag_iff] at hzA hzB ⊢
            exact hstep.2.2 ⟨hzA, hzB⟩
      exact hgen h
    obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_perm_of_hemiTriple t₁
    let t₂' : HemiTriple := ⟨σ⁻¹ t₂.fst, σ⁻¹ t₂.snd, σ⁻¹ t₂.thd,
      fun h ↦ t₂.ne₁₂ (σ⁻¹.injective h), fun h ↦ t₂.ne₁₃ (σ⁻¹.injective h),
      fun h ↦ t₂.ne₂₃ (σ⁻¹.injective h)⟩
    have ht1_eq : actFlag (mkFlag t₀ b₁) (permAut σ) = mkFlag t₁ b₁ := by
      rw [permAut_mkFlag]; congr 1; exact HemiTriple.ext hσ0 hσ1 hσ2
    have ht2_eq : actFlag (mkFlag t₂' b₂) (permAut σ) = mkFlag t₂ b₂ := by
      rw [permAut_mkFlag]; congr 1; ext <;> simp [t₂']
    rw [← ht1_eq, ← ht2_eq]
    apply hact_sfc (permAut σ) (mkFlag t₀ b₁) (mkFlag t₂' b₂)
    have hkeep_sub : ∀ (a : HemiTriple) (ba : Bool) (c : HemiTriple) (bc : Bool)
        (x : HemiTriple) (bx : Bool),
        hemiKeepCommon a ba c bc x bx = true →
        ((mkFlag a ba).1 ∩ (mkFlag c bc).1) ⊆ (mkFlag x bx).1 := by
      intro a ba c bc x bx hk z ⟨hzA, hzC⟩
      simp only [hemiKeepCommon, Bool.and_eq_true] at hk
      rcases hk with ⟨⟨hv, he⟩, hf⟩
      simp only [mkFlag, mkFlagSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hzA hzC ⊢
      cases z with
      | bot | top => simp
      | vertex v =>
        have h1 : v = tripleVertex a := by
          rcases hzA with h | h | h | h | h <;>
            first | exact vertex.inj h | cases h | (cases ba <;> cases h)
        have h2 : v = tripleVertex c := by
          rcases hzC with h | h | h | h | h <;>
            first | exact vertex.inj h | cases h | (cases bc <;> cases h)
        have hveq : tripleVertex a = tripleVertex c := h1.symm.trans h2
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hveq h), decide_eq_true_eq] at hv
        right; left; rw [h1, ← hv]
      | edge e =>
        have h1 : e = tripleEdge a := by
          rcases hzA with h | h | h | h | h <;>
            first | exact edge.inj h | cases h | (cases ba <;> cases h)
        have h2 : e = tripleEdge c := by
          rcases hzC with h | h | h | h | h <;>
            first | exact edge.inj h | cases h | (cases bc <;> cases h)
        have heeq : tripleEdge a = tripleEdge c := h1.symm.trans h2
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd heeq h), decide_eq_true_eq] at he
        right; right; left; rw [h1, ← he]
      | tri d =>
        have h1 : tri d = hemiFacet a ba := by
          rcases hzA with h | h | h | h | h <;> first | cases h | exact h
        have h2 : tri d = hemiFacet c bc := by
          rcases hzC with h | h | h | h | h <;> first | cases h | exact h
        have hfeq : hemiFacet a ba = hemiFacet c bc := h1.symm.trans h2
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hfeq h), decide_eq_true_eq] at hf
        right; right; right; left; exact h1.trans hf.symm
      | sq k =>
        have h1 : sq k = hemiFacet a ba := by
          rcases hzA with h | h | h | h | h <;> first | cases h | exact h
        have h2 : sq k = hemiFacet c bc := by
          rcases hzC with h | h | h | h | h <;> first | cases h | exact h
        have hfeq : hemiFacet a ba = hemiFacet c bc := h1.symm.trans h2
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hfeq h), decide_eq_true_eq] at hf
        right; right; right; left; exact h1.trans hf.symm
    have hsound : ∀ (a : HemiTriple) (ba : Bool) (c : HemiTriple) (bc : Bool) (m : ℕ)
        (visited frontier : List (HemiTriple × Bool)),
        (∀ p ∈ visited,
          Relation.ReflTransGen
            (fun Λ₁ Λ₂ ↦ Adjacent Λ₁ Λ₂ ∧
              ((mkFlag a ba).1 ∩ (mkFlag c bc).1) ⊆ Λ₁.1 ∧
              ((mkFlag a ba).1 ∩ (mkFlag c bc).1) ⊆ Λ₂.1)
            (mkFlag a ba) (mkFlag p.1 p.2) ∧
          hemiKeepCommon a ba c bc p.1 p.2 = true) →
        (∀ p ∈ frontier, p ∈ visited) →
        ∀ p ∈ hemiReach a ba c bc m visited frontier,
          Relation.ReflTransGen
            (fun Λ₁ Λ₂ ↦ Adjacent Λ₁ Λ₂ ∧
              ((mkFlag a ba).1 ∩ (mkFlag c bc).1) ⊆ Λ₁.1 ∧
              ((mkFlag a ba).1 ∩ (mkFlag c bc).1) ⊆ Λ₂.1)
            (mkFlag a ba) (mkFlag p.1 p.2) ∧
          hemiKeepCommon a ba c bc p.1 p.2 = true := by
      intro a ba c bc m
      induction m with
      | zero => intro visited _ hvis _; exact hvis
      | succ m ihm =>
        intro visited frontier hvis hsub_f
        dsimp only [hemiReach]
        apply ihm
        · intro p hp
          rw [List.mem_append] at hp
          rcases hp with hnew | hold
          · rcases mem_addUnique _ _ hnew with hraw | hnil
            · rw [List.mem_flatMap] at hraw
              rcases hraw with ⟨cur, hcur, hp_filt⟩
              rw [List.mem_filter] at hp_filt
              rcases hp_filt with ⟨hp_mem, hp_cond⟩
              simp only [Bool.and_eq_true] at hp_cond
              have hp_keep := hp_cond.1
              obtain ⟨hreach_cur, hkeep_cur⟩ := hvis cur (hsub_f cur hcur)
              have hsub_cur := hkeep_sub a ba c bc cur.1 cur.2 hkeep_cur
              have hsub_p := hkeep_sub a ba c bc p.1 p.2 hp_keep
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
              rcases hp_mem with rfl | rfl | rfl
              · exact ⟨hreach_cur.tail ⟨adj_swap0 cur.1 cur.2, hsub_cur, hsub_p⟩, hp_keep⟩
              · exact ⟨hreach_cur.tail ⟨adj_swap1 cur.1 cur.2, hsub_cur, hsub_p⟩, hp_keep⟩
              · exact ⟨hreach_cur.tail ⟨adj_swap2 cur.1 cur.2, hsub_cur, hsub_p⟩, hp_keep⟩
            · cases hnil
          · exact hvis p hold
        · intro p hp
          exact List.mem_append_left visited hp
    have hinit : ∀ p ∈ ([(t₀, b₁)] : List (HemiTriple × Bool)),
        Relation.ReflTransGen
          (fun Λ₁ Λ₂ ↦ Adjacent Λ₁ Λ₂ ∧
            ((mkFlag t₀ b₁).1 ∩ (mkFlag t₂' b₂).1) ⊆ Λ₁.1 ∧
            ((mkFlag t₀ b₁).1 ∩ (mkFlag t₂' b₂).1) ⊆ Λ₂.1)
          (mkFlag t₀ b₁) (mkFlag p.1 p.2) ∧
        hemiKeepCommon t₀ b₁ t₂' b₂ p.1 p.2 = true := by
      intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      refine ⟨Relation.ReflTransGen.refl, ?_⟩
      simp only [hemiKeepCommon, Bool.and_eq_true]
      split_ifs <;> simp
    exact (hsound t₀ b₁ t₂' b₂ 8 [(t₀, b₁)] [(t₀, b₁)] hinit (fun _ h ↦ h)
      (t₂', b₂) (hemiReach_base96 b₁ t₂' b₂)).1

/-- The rank function on `HemiCuboctahedron` equals `rawRank`. -/
theorem rank_eq_rawRank : rank HemiCuboctahedron = rawRank := by
  symm
  exact rank_unique (P := HemiCuboctahedron) (n := 3) rawRank_strictMono
    (fun x ↦ by cases x <;> simp [rawRank]) fun C hC _ hk1 hk2 ↦
    exists_mem_rawRank_eq C hC hk1 hk2

/-- Every triangular facet has 3 incident vertices, whereas every square facet has 4 incident
vertices; hence no automorphism maps a triangle to a square. -/
theorem not_actFace_tri_eq_sq (d : Fin 4) (k : Fin 3) (g : Aut HemiCuboctahedron) :
    actFace (.tri d) g ≠ .sq k := by
  intro heq
  let S₁ : Finset HemiCuboctahedron :=
    Finset.univ.filter (fun x ↦ rank HemiCuboctahedron x = 0 ∧ x ≤ .tri d)
  let S₂ : Finset HemiCuboctahedron :=
    Finset.univ.filter (fun x ↦ rank HemiCuboctahedron x = 0 ∧ x ≤ .sq k)
  have hbij : S₁.card = S₂.card := by
    refine Finset.card_bij (fun x _ ↦ actFace x g) ?_ ?_ ?_
    · intro x hx
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨by rw [rank_actFace]; exact hx.1, ?_⟩
      rw [← heq]
      exact (actFace_le_iff g).mpr hx.2
    · intro x₁ _ x₂ _ h
      exact actFace_injective g h
    · intro y hy
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨actFace y g⁻¹, ?_, actFace_inv_right y g⟩
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rw [rank_actFace]; exact hy.1, ?_⟩
      have h1 := (actFace_le_iff g⁻¹).mpr hy.2
      rwa [← heq, actFace_inv] at h1
  have hc1 : S₁.card = 3 := by
    have h' : ∀ d : Fin 4,
        (Finset.univ.filter (fun x : HemiCuboctahedron ↦ rawRank x = 0 ∧ x ≤ .tri d)).card = 3 := by
      decide
    simpa [S₁, rank_eq_rawRank] using h' d
  have hc2 : S₂.card = 4 := by
    have h' : ∀ k : Fin 3,
        (Finset.univ.filter (fun x : HemiCuboctahedron ↦ rawRank x = 0 ∧ x ≤ .sq k)).card = 4 := by
      decide
    simpa [S₂, rank_eq_rawRank] using h' k
  omega

/-- The hemi-cuboctahedron is not 2-face-transitive (triangles and squares cannot be mapped to one
another). -/
theorem not_isFaceTransitive_two : ¬ IsFaceTransitive HemiCuboctahedron (2 : Fin 3) := by
  intro h
  have htri : rank HemiCuboctahedron (.tri 0) = ((2 : Fin 3) : ℤ) := by
    rw [rank_eq_rawRank]; rfl
  have hsq : rank HemiCuboctahedron (.sq 0) = ((2 : Fin 3) : ℤ) := by
    rw [rank_eq_rawRank]; rfl
  obtain ⟨g, hg⟩ := h (.tri 0) (.sq 0) htri hsq
  exact not_actFace_tri_eq_sq 0 0 g hg

/-- The hemi-cuboctahedron is a concrete two-orbit abstract 3-polytope. -/
theorem isTwoOrbit : IsTwoOrbit HemiCuboctahedron := by
  rw [isTwoOrbit_iff_exists_flags]
  let t₀ : HemiTriple := ⟨0, 1, 2, by decide, by decide, by decide⟩
  refine ⟨mkFlag t₀ false, mkFlag t₀ true, ?_, ?_⟩
  · rintro ⟨g, hg⟩
    have h2 : (actFlag (mkFlag t₀ false) g).face 2 = (mkFlag t₀ true).face 2 := by rw [hg]
    rw [face_actFlag] at h2
    have hf1 : (mkFlag t₀ false).face 2 = .tri 2 := by
      refine Flag.face_eq_of_mem _ (by simp [mkFlag, mkFlagSet, t₀]) ?_
      rw [rank_eq_rawRank]; rfl
    have hf2 : (mkFlag t₀ true).face 2 = .sq (hemiBipartitionOfPair {0, 2}) := by
      refine Flag.face_eq_of_mem _ (by simp [mkFlag, mkFlagSet, t₀]) ?_
      rw [rank_eq_rawRank]; rfl
    rw [hf1, hf2] at h2
    exact not_actFace_tri_eq_sq 2 (hemiBipartitionOfPair {0, 2}) g h2
  · intro Ψ
    obtain ⟨t, b, rfl⟩ := eq_mkFlag_of_flag Ψ
    obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_perm_of_hemiTriple t
    have hact : actFlag (mkFlag t₀ b) (permAut σ) = mkFlag t b := by
      rw [permAut_mkFlag]; congr 1; exact HemiTriple.ext hσ0 hσ1 hσ2
    cases b
    · exact Or.inl ⟨permAut σ, hact⟩
    · exact Or.inr ⟨permAut σ, hact⟩

/-- The hemi-cuboctahedron is not regular. -/
theorem not_isRegular : ¬ IsRegular HemiCuboctahedron := by
  intro hreg
  have htwo := isTwoOrbit
  rw [isTwoOrbit_iff_exists_flags] at htwo
  rcases htwo with ⟨Φ₁, Φ₂, hne, _⟩
  exact hne (hreg Φ₁ Φ₂)

end HemiCuboctahedron

end PaperLib.AbstractPolytope
