module

public import PaperLib.Algebra.Lie.LyndonShirshov.CompositionDiamond

import Mathlib.Algebra.MonoidAlgebra.Support

/-!
# Boundary and Concrete Witnesses for Lie Gröbner–Shirshov Bases

This module constructs non-vacuous benchmark and counterexample witnesses for the Lie
Composition-Diamond theory:

1. **Empty relation set (`∅`)**: `FreeLieAlgebra.isLieGrobnerShirshovBasis_empty` and canonical
   basis equivalence `FreeLieAlgebra.lieIrrIdxEmptyEquiv`.
2. **Abelianization relations (`FreeLieAlgebra.abelianizationRelSet`)**:
   `{⁅of K y, of K x⁆ | x < y}` is a Lie Gröbner–Shirshov basis over any nontrivial commutative
   ring `K`, its irreducible basis identifies with `X`, and its quotient Lie algebra is abelian.
3. **Non-GSB failure and interreduction (`FreeLieAlgebra.nonGsbLieRelSet`)**:
   `{⁅of K y, ⁅of K y, of K x⁆⁆ - of K x, ⁅of K y, of K x⁆}` (`x < y`) has a nontrivial
   inclusion composition `- of K x`, fails `IsLieGrobnerShirshovBasis`, witnesses an irreducible
   word vanishing in the quotient, and collapses under interreduction to `{FreeLieAlgebra.of K x}`
   (`FreeLieAlgebra.isLieGrobnerShirshovBasis_singleton_of`).

## Main declarations

- `FreeLieAlgebra.isLieGrobnerShirshovBasis_empty`, `FreeLieAlgebra.lieIrrIdxEmptyEquiv`.
- `FreeLieAlgebra.abelianizationRelSet`, `FreeLieAlgebra.isLieMonicSet_abelianizationRelSet`,
  `FreeLieAlgebra.isLieGrobnerShirshovBasis_abelianizationRelSet`,
  `FreeLieAlgebra.lieIrrIdxAbelianizationRelSetEquiv`,
  `FreeLieAlgebra.lieIrrSet_abelianizationRelSet`,
  `FreeLieAlgebra.abelianizationRelSet_quotient_isLieAbelian`,
  `FreeLieAlgebra.abelianizationRelSetBasisQuotient`.
- `FreeLieAlgebra.nonGsbLieRelSet`, `FreeLieAlgebra.lieInclusionComp_nonGsbLieRelSet`,
  `FreeLieAlgebra.not_isLieGrobnerShirshovBasis_nonGsbLieRelSet`,
  `FreeLieAlgebra.nonGsbLieRelSet_fails_tfae`, `FreeLieAlgebra.lieSpan_nonGsbLieRelSet`,
  `FreeLieAlgebra.isLieGrobnerShirshovBasis_singleton_of`,
  `FreeLieAlgebra.lieIrrIdxSingletonOfFalseBoolEquiv`.
-/

@[expose] public section

namespace FreeLieAlgebra

/-! ### Boundary and concrete witnesses -/

section Witnesses

open scoped FreeMonoid.DegLex

/-- The empty relation set `∅` is trivially a Lie Gröbner–Shirshov basis over any ring `K`. -/
theorem isLieGrobnerShirshovBasis_empty (K : Type*) [CommRing K] {X : Type*} [LinearOrder X] :
    IsLieGrobnerShirshovBasis K (∅ : Set (FreeLieAlgebra K X)) :=
  ⟨isLieMonicSet_empty K, fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩

/-- Canonical equivalence `lieIrrIdx K ∅ ≃ {w : FreeMonoid X // FreeMonoid.IsALSW w}`. -/
def lieIrrIdxEmptyEquiv (K : Type*) [CommRing K] {X : Type*} [LinearOrder X] :
    lieIrrIdx K (∅ : Set (FreeLieAlgebra K X)) ≃ { w : FreeMonoid X // FreeMonoid.IsALSW w } where
  toFun u := ⟨u.1, u.2.1⟩
  invFun w := ⟨w.1, w.2, by simp⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The abelianization relation set `S_ab = {⁅of K y, of K x⁆ | x < y}` in `FreeLieAlgebra K X`. -/
def abelianizationRelSet (K : Type*) [CommRing K] (X : Type*) [LinearOrder X] :
    Set (FreeLieAlgebra K X) :=
  { p | ∃ x y : X, x < y ∧ p = ⁅FreeLieAlgebra.of K y, FreeLieAlgebra.of K x⁆ }

lemma abelianizationRelSet_def (K : Type*) [CommRing K] (X : Type*) [LinearOrder X] :
    abelianizationRelSet K X =
      { p | ∃ x y : X, x < y ∧ p = ⁅FreeLieAlgebra.of K y, FreeLieAlgebra.of K x⁆ } := rfl

@[simp, grind =] lemma mem_abelianizationRelSet_iff {K : Type*} [CommRing K] {X : Type*}
    [LinearOrder X] {p : FreeLieAlgebra K X} :
    p ∈ abelianizationRelSet K X ↔
      ∃ x y : X, x < y ∧ p = ⁅FreeLieAlgebra.of K y, FreeLieAlgebra.of K x⁆ := Iff.rfl

private lemma isLexDescending_of_mul_of {X : Type*} [LinearOrder X] {x y : X} (hxy : x < y) :
    (FreeMagma.of y * FreeMagma.of x).IsLexDescending :=
  (FreeMagma.isLexDescending_mul _ _).mpr ⟨trivial, trivial, FreeMonoid.isALSW_of y,
    FreeMonoid.isALSW_of x, by
      rw [FreeMagma.yield_of, FreeMagma.yield_of]
      simpa only [mul_one] using
        FreeMonoid.toShirshovLex_of_mul_lt_of_mul_iff (u := 1) (v := 1).mpr (Or.inl hxy)⟩

private lemma word_of_mul_of_eq (K : Type*) [CommRing K] {X : Type*} (y x : X) :
    TauCeti.FreeLieAlgebra.word K (FreeMagma.of y * FreeMagma.of x) =
      ⁅FreeLieAlgebra.of K y, FreeLieAlgebra.of K x⁆ := by
  rw [TauCeti.FreeLieAlgebra.word_mul, TauCeti.FreeLieAlgebra.word_of,
    TauCeti.FreeLieAlgebra.word_of]

private lemma toMonoidAlgebra_lie_of_ne_zero (K : Type*) [CommRing K] [Nontrivial K] {X : Type*}
    [LinearOrder X] {x y : X} (hxy : x < y) :
    toMonoidAlgebra K ⁅FreeLieAlgebra.of K y, FreeLieAlgebra.of K x⁆ ≠ 0 := by
  rw [← word_of_mul_of_eq]
  exact toMonoidAlgebra_word_ne_zero (R := K) (isLexDescending_of_mul_of hxy)

private lemma isMonicPoly_lie_of (K : Type*) [CommRing K] [Nontrivial K] {X : Type*}
    [LinearOrder X] {x y : X} (hxy : x < y) :
    (toMonoidAlgebra K ⁅FreeLieAlgebra.of K y, FreeLieAlgebra.of K x⁆).IsMonicPoly := by
  rw [← word_of_mul_of_eq]
  exact isMonicPoly_toMonoidAlgebra_word (R := K) (isLexDescending_of_mul_of hxy)

private lemma leadingWord_lie_of (K : Type*) [CommRing K] [Nontrivial K] {X : Type*}
    [LinearOrder X] {x y : X} (hxy : x < y)
    (h : toMonoidAlgebra K ⁅FreeLieAlgebra.of K y, FreeLieAlgebra.of K x⁆ ≠ 0) :
    (toMonoidAlgebra K ⁅FreeLieAlgebra.of K y, FreeLieAlgebra.of K x⁆).leadingWord h =
      FreeMonoid.of y * FreeMonoid.of x := by
  have h' : toMonoidAlgebra K (TauCeti.FreeLieAlgebra.word K (FreeMagma.of y * FreeMagma.of x)) ≠
      0 := by rwa [word_of_mul_of_eq]
  simpa only [word_of_mul_of_eq, FreeMagma.yield_mul, FreeMagma.yield_of] using
    leadingWord_toMonoidAlgebra_word (R := K) (isLexDescending_of_mul_of hxy) h'

private lemma isMonicPoly_of (K : Type*) [CommRing K] [Nontrivial K] {X : Type*} [LinearOrder X]
    (x : X) : (toMonoidAlgebra K (FreeLieAlgebra.of K x)).IsMonicPoly := by
  rw [← TauCeti.FreeLieAlgebra.word_of]
  exact isMonicPoly_toMonoidAlgebra_word (R := K) (t := FreeMagma.of x) trivial

private lemma leadingWord_of (K : Type*) [CommRing K] [Nontrivial K] {X : Type*} [LinearOrder X]
    (x : X) (h : toMonoidAlgebra K (FreeLieAlgebra.of K x) ≠ 0) :
    (toMonoidAlgebra K (FreeLieAlgebra.of K x)).leadingWord h = FreeMonoid.of x := by
  have h' : toMonoidAlgebra K (TauCeti.FreeLieAlgebra.word K (FreeMagma.of x)) ≠ 0 := by
    rwa [TauCeti.FreeLieAlgebra.word_of]
  simpa only [TauCeti.FreeLieAlgebra.word_of, FreeMagma.yield_of] using
    leadingWord_toMonoidAlgebra_word (R := K) (t := FreeMagma.of x) trivial h'

/-- Over any nontrivial ring `K`, `abelianizationRelSet K X` is monic. -/
theorem isLieMonicSet_abelianizationRelSet (K : Type*) [CommRing K] [Nontrivial K]
    (X : Type*) [LinearOrder X] : IsLieMonicSet K (abelianizationRelSet K X) := by
  rintro _ ⟨x, y, hxy, rfl⟩
  exact isMonicPoly_lie_of K hxy

/-- Over any nontrivial ring `K`, `abelianizationRelSet K X` is a Lie Gröbner–Shirshov basis. -/
theorem isLieGrobnerShirshovBasis_abelianizationRelSet (K : Type*) [CommRing K] [Nontrivial K]
    (X : Type*) [LinearOrder X] :
    IsLieGrobnerShirshovBasis K (abelianizationRelSet K X) := by
  refine ⟨isLieMonicSet_abelianizationRelSet K X, ?_, ?_⟩
  · rintro _ ⟨x₁, y₁, hxy₁, rfl⟩ hf _ ⟨x₂, y₂, hxy₂, rfl⟩ hg w a b ha hb hw₁ hw₂ hlen
    have hlf := leadingWord_lie_of K hxy₁ hf
    have hlg := leadingWord_lie_of K hxy₂ hg
    rw [hlf] at hw₁ hlen; rw [hlg] at hw₂ hlen
    have ha_pos := FreeMonoid.ne_one_iff_length_pos.mp ha
    have hb_pos := FreeMonoid.ne_one_iff_length_pos.mp hb
    have hweq := congrArg (fun z : FreeMonoid X ↦ z.toList.length) (hw₁.symm.trans hw₂)
    have hlen' : (FreeMonoid.of y₁ * FreeMonoid.of x₁ * b).toList.length < 4 := by
      simpa [← hw₁] using hlen
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
      List.length_singleton] at hweq hlen'
    obtain ⟨c₁, hc₁⟩ := List.length_eq_one_iff.mp (by omega : a.toList.length = 1)
    obtain ⟨c₂, hc₂⟩ := List.length_eq_one_iff.mp (by omega : b.toList.length = 1)
    have hlist := congrArg FreeMonoid.toList (hw₁.symm.trans hw₂)
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, hc₁, hc₂,
      List.singleton_append] at hlist
    have hlist' : [y₁, x₁, c₂] = [c₁, y₂, x₂] := hlist
    simp only [List.cons.injEq, and_true] at hlist'
    rcases hlist' with ⟨hc1_eq, hxy_eq, hc2_eq⟩
    subst hxy_eq; cases hc1_eq; cases hc2_eq
    have ha_eq : a = FreeMonoid.of y₁ := FreeMonoid.ext hc₁
    have hb_eq : b = FreeMonoid.of x₂ := FreeMonoid.ext hc₂
    subst ha_eq; subst hb_eq
    rw [isLieTrivialMod_iff, lieIntersectionComp_def,
      specialNormalWord_one_of_gt_gt K hxy₁ hxy₂ _ hf hlf,
      specialNormalWord_of_one_gt_gt K hxy₁ hxy₂ _ hg hlg]
    have hjac : ⁅⁅FreeLieAlgebra.of K y₁, FreeLieAlgebra.of K x₁⁆, FreeLieAlgebra.of K x₂⁆ -
        ⁅FreeLieAlgebra.of K y₁, ⁅FreeLieAlgebra.of K x₁, FreeLieAlgebra.of K x₂⁆⁆ =
        ⁅⁅FreeLieAlgebra.of K y₁, FreeLieAlgebra.of K x₂⁆, FreeLieAlgebra.of K x₁⁆ := by
      rw [leibniz_lie (FreeLieAlgebra.of K y₁), sub_add_eq_sub_sub, sub_self, zero_sub,
        ← lie_skew _ (FreeLieAlgebra.of K x₁)]
    rw [hjac]
    have hs'_mem : ⁅FreeLieAlgebra.of K y₁, FreeLieAlgebra.of K x₂⁆ ∈ abelianizationRelSet K X :=
      ⟨x₂, y₁, hxy₂.trans hxy₁, rfl⟩
    have hlex3 : ((FreeMagma.of y₁ * FreeMagma.of x₂) * FreeMagma.of x₁).IsLexDescending :=
      (FreeMagma.isLexDescending_mul _ _).mpr ⟨isLexDescending_of_mul_of (hxy₂.trans hxy₁),
        trivial, (isLexDescending_of_mul_of (hxy₂.trans hxy₁)).isALSW, FreeMonoid.isALSW_of x₁, by
          rw [FreeMagma.yield_mul, FreeMagma.yield_of, FreeMagma.yield_of, FreeMagma.yield_of]
          simpa only [mul_one] using FreeMonoid.toShirshovLex_of_mul_lt_of_mul_iff
            (u := 1) (v := FreeMonoid.of x₂).mpr (Or.inl hxy₁)⟩
    have hs'_ne := toMonoidAlgebra_lie_of_ne_zero K (hxy₂.trans hxy₁)
    have hs'_lw := leadingWord_lie_of K (hxy₂.trans hxy₁) hs'_ne
    have hctx_ne : toMonoidAlgebra K
        (evalCtx K [(true, FreeMagma.of x₁)] ⁅FreeLieAlgebra.of K y₁, FreeLieAlgebra.of K x₂⁆) ≠
        0 := by
      rw [evalCtx_cons_true, evalCtx_nil, ← word_of_mul_of_eq, ← TauCeti.FreeLieAlgebra.word_mul]
      exact toMonoidAlgebra_word_ne_zero (R := K) hlex3
    have hnorm : IsNormalSWord K ⁅FreeLieAlgebra.of K y₁, FreeLieAlgebra.of K x₂⁆ hs'_ne
        [(true, FreeMagma.of x₁)] := ⟨hctx_ne, by
      have hctx_ne' : toMonoidAlgebra K (TauCeti.FreeLieAlgebra.word K
          ((FreeMagma.of y₁ * FreeMagma.of x₂) * FreeMagma.of x₁)) ≠ 0 := by
        simpa [TauCeti.FreeLieAlgebra.word_mul, TauCeti.FreeLieAlgebra.word_of] using hctx_ne
      simpa only [evalCtx_cons_true, evalCtx_nil, TauCeti.FreeLieAlgebra.word_mul,
        TauCeti.FreeLieAlgebra.word_of, FreeMonoid.ctxYield_cons_true, FreeMonoid.ctxYield_nil,
        one_mul, FreeMagma.yield_mul, FreeMagma.yield_of, hs'_lw] using
        leadingWord_toMonoidAlgebra_word (R := K) hlex3 hctx_ne'⟩
    simpa only [evalCtx_cons_true, evalCtx_nil, TauCeti.FreeLieAlgebra.word_of] using
      evalCtx_mem_lieTrivialMod_of_lt hs'_mem hs'_ne hnorm (by
        simp only [FreeMonoid.ctxYield_cons_true, FreeMonoid.ctxYield_nil, one_mul,
          FreeMagma.yield_of, hs'_lw, hw₁]
        rw [degLex_lt_iff_toDegLex_lt, FreeMonoid.DegLex.lt_iff]
        refine Or.inr ⟨rfl, ?_⟩
        simp only [FreeMonoid.ofDegLex_toDegLex, FreeMonoid.toList_mul, FreeMonoid.toList_of,
          List.cons_append, List.nil_append]
        exact List.Lex.cons (List.Lex.rel hxy₂))
  · rintro _ ⟨x₁, y₁, hxy₁, rfl⟩ hf _ ⟨x₂, y₂, hxy₂, rfl⟩ hg w a b hw₁ hw₂
    have hlf := leadingWord_lie_of K hxy₁ hf
    have hlg := leadingWord_lie_of K hxy₂ hg
    have hlen := congrArg (fun z : FreeMonoid X ↦ z.toList.length) (hw₁.symm.trans hw₂)
    rw [hlf, hlg] at hlen
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
      List.length_singleton] at hlen
    obtain rfl : a = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
    obtain rfl : b = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
    have hlist := congrArg FreeMonoid.toList (hw₁.symm.trans hw₂)
    rw [hlf, hlg] at hlist
    simp only [one_mul, mul_one, FreeMonoid.toList_mul, FreeMonoid.toList_of,
      List.singleton_append, List.cons.injEq, and_true] at hlist
    rcases hlist with ⟨rfl, rfl⟩
    simp [isLieTrivialMod_iff, lieInclusionComp_def]

private lemma exists_adjacent_gt_of_isALSW {X : Type*} [LinearOrder X] {u : FreeMonoid X}
    (hu : FreeMonoid.IsALSW u) (hlen : 2 ≤ u.toList.length) :
    ∃ a b : FreeMonoid X, ∃ x y : X, x < y ∧ u = a * (FreeMonoid.of y * FreeMonoid.of x) * b := by
  cases hl : u.toList with
  | nil => simp [hl] at hlen
  | cons y t =>
    cases ht : t with
    | nil => simp [hl, ht] at hlen
    | cons c₀ t₀ =>
      have hu_eq : u = FreeMonoid.of y * FreeMonoid.ofList (c₀ :: t₀) :=
        FreeMonoid.ext (by simp [hl, ht])
      have hge : ∀ c ∈ c₀ :: t₀, c ≤ y := fun c hc ↦
        (hu_eq ▸ hu).head_ge_of_mem (by simpa using hc)
      have hlast_mem : (c₀ :: t₀).getLast (List.cons_ne_nil c₀ t₀) ∈ c₀ :: t₀ :=
        List.getLast_mem _
      have hlast_ne : (c₀ :: t₀).getLast (List.cons_ne_nil c₀ t₀) ≠ y := by
        intro heq
        have hbf := hu.isBifixFree
        rw [List.isBifixFree_iff] at hbf
        have hdrop := List.dropLast_append_getLast (List.cons_ne_nil c₀ t₀)
        refine hbf [y] (List.isProperBifix_iff.mpr ⟨List.cons_ne_nil y [], by simp [hl, ht],
          ⟨c₀ :: t₀, by simp [hl, ht]⟩, ⟨y :: (c₀ :: t₀).dropLast, ?_⟩⟩)
        rw [hl, ht, List.cons_append, List.cons.injEq]; refine ⟨rfl, ?_⟩
        conv_rhs => rw [← hdrop, heq]
      have hex_lt : ∃ c ∈ c₀ :: t₀, c < y :=
        ⟨_, hlast_mem, lt_of_le_of_ne (hge _ hlast_mem) hlast_ne⟩
      have hstep : ∀ (prev : X) (l : List X), (∀ c ∈ l, c ≤ prev) → (∃ c ∈ l, c < prev) →
          ∃ p q : List X, ∃ x y' : X, x < y' ∧ prev :: l = p ++ [y', x] ++ q := by
        intro prev l hle ⟨c, hc, hclt⟩
        induction l generalizing prev with
        | nil => simp at hc
        | cons a l' ih =>
          by_cases hlt : a < prev
          · exact ⟨[], l', a, prev, hlt, by simp⟩
          · have haeq : a = prev := le_antisymm (hle a (by simp)) (not_lt.mp hlt)
            subst haeq
            have hc' : c ∈ l' := (List.mem_cons.mp hc).resolve_left (fun h ↦ lt_irrefl _ (h ▸ hclt))
            obtain ⟨p, q, x, y', hxy, hpq⟩ := ih a (fun z hz ↦ hle z (by simp [hz])) hc' hclt
            exact ⟨a :: p, q, x, y', hxy, by simp [hpq]⟩
      obtain ⟨p, q, x, y', hxy, hpq⟩ := hstep y (c₀ :: t₀) hge hex_lt
      refine ⟨FreeMonoid.ofList p, FreeMonoid.ofList q, x, y', hxy, FreeMonoid.ext ?_⟩
      simpa [hl, ht, FreeMonoid.toList_mul] using hpq

/-- Over any nontrivial ring `K`, the `S_ab`-irreducible ALSWs are precisely the single letters
`FreeMonoid.of x` (`x : X`). -/
theorem mem_lieIrrIdx_abelianizationRelSet_iff {K : Type*} [CommRing K] [Nontrivial K]
    {X : Type*} [LinearOrder X] {u : FreeMonoid X} (hu : FreeMonoid.IsALSW u) :
    u ∈ MonoidAlgebra.shirshovIrreducibles (toMonoidAlgebra K '' abelianizationRelSet K X) ↔
      ∃ x : X, u = FreeMonoid.of x := by
  rw [mem_shirshovIrreducibles_image_toMonoidAlgebra_iff]
  constructor
  · intro h
    by_cases hlen : u.toList.length = 1
    · obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
      exact ⟨x, FreeMonoid.ext hx⟩
    · have hu_pos := hu.length_pos
      obtain ⟨a, b, x, y, hxy, rfl⟩ := exists_adjacent_gt_of_isALSW hu (by omega)
      have hs := toMonoidAlgebra_lie_of_ne_zero K hxy
      have hlw := leadingWord_lie_of K hxy hs
      exact False.elim (h _ ⟨x, y, hxy, rfl⟩ hs a b (by rw [hlw]))
  · rintro ⟨x, rfl⟩ _ ⟨x', y', hxy, rfl⟩ hs a b heq
    have hlw := leadingWord_lie_of K hxy hs
    have hlen := congrArg (fun z : FreeMonoid X ↦ z.toList.length) heq
    rw [hlw] at hlen
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
      List.length_singleton] at hlen
    omega

/-- Canonical equivalence `lieIrrIdx K (abelianizationRelSet K X) ≃ X` for nontrivial `K`. -/
def lieIrrIdxAbelianizationRelSetEquiv (K : Type*) [CommRing K] [Nontrivial K] (X : Type*)
    [LinearOrder X] : lieIrrIdx K (abelianizationRelSet K X) ≃ X where
  toFun u := (FreeMonoid.toList u.1).head (List.ne_nil_of_length_pos u.2.1.length_pos)
  invFun x := ⟨FreeMonoid.of x, FreeMonoid.isALSW_of x,
    (mem_lieIrrIdx_abelianizationRelSet_iff (FreeMonoid.isALSW_of x)).mpr ⟨x, rfl⟩⟩
  left_inv u := by
    obtain ⟨x, hx⟩ := (mem_lieIrrIdx_abelianizationRelSet_iff u.2.1).mp u.2.2
    exact Subtype.ext (by simp [hx])
  right_inv x := by simp

/-- `lieIrrSet K (abelianizationRelSet K X) = Set.range (FreeLieAlgebra.of K)`. -/
@[simp] theorem lieIrrSet_abelianizationRelSet (K : Type*) [CommRing K] [Nontrivial K]
    (X : Type*) [LinearOrder X] :
    lieIrrSet K (abelianizationRelSet K X) = Set.range (FreeLieAlgebra.of K (X := X)) := by
  ext f; simp only [mem_lieIrrSet_iff, Set.mem_range]
  constructor
  · rintro ⟨u, hu, hirr, rfl⟩
    obtain ⟨x, rfl⟩ := (mem_lieIrrIdx_abelianizationRelSet_iff hu).mp hirr
    exact ⟨x, by simp [lyndonShirshovWord_of]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨FreeMonoid.of x, FreeMonoid.isALSW_of x,
      (mem_lieIrrIdx_abelianizationRelSet_iff (FreeMonoid.isALSW_of x)).mpr ⟨x, rfl⟩,
      by simp [lyndonShirshovWord_of]⟩

/-- The quotient Lie algebra
`FreeLieAlgebra K X ⧸ LieSubmodule.lieSpan K _ (abelianizationRelSet K X)` is abelian. -/
instance abelianizationRelSet_quotient_isLieAbelian (K : Type*) [CommRing K] (X : Type*)
    [LinearOrder X] :
    IsLieAbelian (FreeLieAlgebra K X ⧸
      LieSubmodule.lieSpan K (FreeLieAlgebra K X) (abelianizationRelSet K X)) := by
  set I := LieSubmodule.lieSpan K (FreeLieAlgebra K X) (abelianizationRelSet K X)
  have hof_mem : ∀ a b : X, ⁅FreeLieAlgebra.of K a, FreeLieAlgebra.of K b⁆ ∈ I := by
    intro a b
    rcases lt_trichotomy a b with hab | rfl | hba
    · rw [← lie_skew (FreeLieAlgebra.of K a) (FreeLieAlgebra.of K b)]
      exact I.neg_mem (LieSubmodule.subset_lieSpan ⟨a, b, hab, rfl⟩)
    · simp
    · exact LieSubmodule.subset_lieSpan ⟨b, a, hba, rfl⟩
  have hmem : ∀ x y : FreeLieAlgebra K X, ⁅x, y⁆ ∈ I := by
    intro x
    have hx_sub : x ∈ (⊤ : LieSubalgebra K (FreeLieAlgebra K X)) := trivial
    rw [← TauCeti.FreeLieAlgebra.lieSpan_range_of_eq_top K X] at hx_sub
    induction hx_sub using LieSubalgebra.lieSpan_induction with
    | mem _ h =>
      rcases h with ⟨a, rfl⟩
      intro y
      have hy_sub : y ∈ (⊤ : LieSubalgebra K (FreeLieAlgebra K X)) := trivial
      rw [← TauCeti.FreeLieAlgebra.lieSpan_range_of_eq_top K X] at hy_sub
      induction hy_sub using LieSubalgebra.lieSpan_induction with
      | mem _ h => rcases h with ⟨b, rfl⟩; exact hof_mem a b
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [lie_add]; exact I.add_mem ih1 ih2
      | smul c _ _ ih => rw [lie_smul]; exact I.smul_mem c ih
      | lie _ _ _ _ ih1 ih2 =>
        rw [leibniz_lie]
        exact I.add_mem (by rw [← lie_skew]; exact I.neg_mem (I.lie_mem ih1)) (I.lie_mem ih2)
    | zero => intro y; simp
    | add _ _ _ _ ih1 ih2 => intro y; rw [add_lie]; exact I.add_mem (ih1 y) (ih2 y)
    | smul c _ _ ih => intro y; rw [smul_lie]; exact I.smul_mem c (ih y)
    | lie _ _ _ _ ih1 ih2 =>
      intro y; rw [lie_lie]; exact I.sub_mem (I.lie_mem (ih2 y)) (I.lie_mem (ih1 y))
  constructor
  intro q₁ q₂
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective I.toSubmodule q₁
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective I.toSubmodule q₂
  change I.toSubmodule.mkQ ⁅x, y⁆ = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact hmem x y

/-- Canonical free `K`-module basis indexed by `X` of the abelianization quotient. -/
noncomputable def abelianizationRelSetBasisQuotient (K : Type*) [CommRing K] [Nontrivial K]
    (X : Type*) [LinearOrder X] [WellFoundedLT X] :
    Module.Basis X K (FreeLieAlgebra K X ⧸
      LieSubmodule.lieSpan K (FreeLieAlgebra K X) (abelianizationRelSet K X)) :=
  (isLieGrobnerShirshovBasis_abelianizationRelSet K X).basisQuotient.reindex
    (lieIrrIdxAbelianizationRelSetEquiv K X)

/-- Non-GSB relation set `{⁅of K y, ⁅of K y, of K x⁆⁆ - of K x, ⁅of K y, of K x⁆}` for
`x < y`. -/
noncomputable def nonGsbLieRelSet (K : Type*) [CommRing K] {X : Type*} (x y : X) :
    Set (FreeLieAlgebra K X) :=
  {⁅FreeLieAlgebra.of K y, ⁅FreeLieAlgebra.of K y, FreeLieAlgebra.of K x⁆⁆ -
      FreeLieAlgebra.of K x,
    ⁅FreeLieAlgebra.of K y, FreeLieAlgebra.of K x⁆}

lemma nonGsbLieRelSet_def (K : Type*) [CommRing K] {X : Type*} (x y : X) :
    nonGsbLieRelSet K x y =
      {⁅FreeLieAlgebra.of K y, ⁅FreeLieAlgebra.of K y, FreeLieAlgebra.of K x⁆⁆ -
          FreeLieAlgebra.of K x,
        ⁅FreeLieAlgebra.of K y, FreeLieAlgebra.of K x⁆} := rfl

@[simp, grind =] lemma mem_nonGsbLieRelSet_iff {K : Type*} [CommRing K] {X : Type*} {x y : X}
    {p : FreeLieAlgebra K X} :
    p ∈ nonGsbLieRelSet K x y ↔
      p = ⁅FreeLieAlgebra.of K y, ⁅FreeLieAlgebra.of K y, FreeLieAlgebra.of K x⁆⁆ -
          FreeLieAlgebra.of K x ∨
        p = ⁅FreeLieAlgebra.of K y, FreeLieAlgebra.of K x⁆ := Iff.rfl

private lemma isLexDescending_yyx {X : Type*} [LinearOrder X] {x y : X} (hxy : x < y) :
    (FreeMagma.of y * (FreeMagma.of y * FreeMagma.of x)).IsLexDescending :=
  (FreeMagma.isLexDescending_mul _ _).mpr ⟨trivial, isLexDescending_of_mul_of hxy,
    FreeMonoid.isALSW_of y, (isLexDescending_of_mul_of hxy).isALSW, by
      rw [FreeMagma.yield_of, FreeMagma.yield_mul, FreeMagma.yield_of, FreeMagma.yield_of]
      exact FreeMonoid.toShirshovLex_mul_lt_left (FreeMonoid.of y) (FreeMonoid.of_ne_one x)⟩

private lemma nonGsb_f_monic {K : Type*} [CommRing K] [Nontrivial K] {X : Type*} [LinearOrder X]
    {x y : X} (hxy : x < y) :
    let f := ⁅FreeLieAlgebra.of K y, ⁅FreeLieAlgebra.of K y, FreeLieAlgebra.of K x⁆⁆ -
      FreeLieAlgebra.of K x
    (toMonoidAlgebra K f).IsMonicPoly ∧
      ∃ hf : toMonoidAlgebra K f ≠ 0,
        (toMonoidAlgebra K f).leadingWord hf =
          FreeMonoid.of y * (FreeMonoid.of y * FreeMonoid.of x) := by
  intro f
  set t := FreeMagma.of y * (FreeMagma.of y * FreeMagma.of x)
  have hlex := isLexDescending_yyx hxy
  set f₀ := TauCeti.FreeLieAlgebra.word K t
  have hf₀_lw : (toMonoidAlgebra K f₀).leadingWord (toMonoidAlgebra_word_ne_zero (R := K) hlex) =
      t.yield := leadingWord_toMonoidAlgebra_word (R := K) hlex _
  have hlt_x : FreeMonoid.of x < t.yield := by
    rw [degLex_lt_iff_toDegLex_lt, FreeMonoid.DegLex.lt_iff]
    left; simp [t]
  have hf₀_eq : f₀ = ⁅FreeLieAlgebra.of K y, ⁅FreeLieAlgebra.of K y, FreeLieAlgebra.of K x⁆⁆ := by
    simp [f₀, t, TauCeti.FreeLieAlgebra.word_mul, TauCeti.FreeLieAlgebra.word_of]
  have hf_eq : toMonoidAlgebra K f =
      toMonoidAlgebra K f₀ - MonoidAlgebra.single (FreeMonoid.of x) 1 := by
    simp [f, hf₀_eq, map_sub]
  have hcx0 : (MonoidAlgebra.single (FreeMonoid.of x) (1 : K)).coeff t.yield = 0 := by
    simp [ne_of_lt hlt_x]
  have hcf : (toMonoidAlgebra K f).coeff t.yield = 1 := by
    rw [hf_eq, MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
      coeff_toMonoidAlgebra_word_self K hlex, hcx0, sub_zero]
  have hne : toMonoidAlgebra K f ≠ 0 := fun h0 ↦ by
    rw [h0, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcf; exact one_ne_zero hcf.symm
  have hlw : (toMonoidAlgebra K f).leadingWord hne = t.yield := by
    rw [MonoidAlgebra.leadingWord_eq_iff]
    refine ⟨Finsupp.mem_support_iff.mpr (hcf ▸ one_ne_zero), fun z hz ↦ ?_⟩
    rw [hf_eq] at hz
    rcases Finset.mem_union.mp (Finsupp.support_sub hz) with hz0 | hzx
    · exact hf₀_lw ▸ (toMonoidAlgebra K f₀).le_leadingWord_of_mem_support _ hz0
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hzx)]
      exact hlt_x.le
  refine ⟨MonoidAlgebra.isMonicPoly_iff.mpr ⟨hne, ?_⟩, hne, by simpa [t] using hlw⟩
  rw [MonoidAlgebra.leadingCoeff_def, hlw, hcf]

/-- Over any nontrivial ring `K`, `nonGsbLieRelSet K x y` (`x < y`) is monic. -/
theorem isLieMonicSet_nonGsbLieRelSet (K : Type*) [CommRing K] [Nontrivial K] {X : Type*}
    [LinearOrder X] {x y : X} (hxy : x < y) :
    IsLieMonicSet K (nonGsbLieRelSet K x y) := by
  rintro p (rfl | rfl)
  · exact (nonGsb_f_monic hxy).1
  · exact isMonicPoly_lie_of K hxy

/-- The inclusion composition `(f, g)_{y²x}` in `nonGsbLieRelSet K x y` equals `- of K x`. -/
theorem lieInclusionComp_nonGsbLieRelSet (K : Type*) [CommRing K] [Nontrivial K] {X : Type*}
    [LinearOrder X] {x y : X} (hxy : x < y)
    (hg : toMonoidAlgebra K ⁅FreeLieAlgebra.of K y, FreeLieAlgebra.of K x⁆ ≠ 0) :
    let f := ⁅FreeLieAlgebra.of K y, ⁅FreeLieAlgebra.of K y, FreeLieAlgebra.of K x⁆⁆ -
      FreeLieAlgebra.of K x
    let g := ⁅FreeLieAlgebra.of K y, FreeLieAlgebra.of K x⁆
    lieInclusionComp K f g hg (FreeMonoid.of y) 1 = -FreeLieAlgebra.of K x := by
  intro f g
  have hlg := leadingWord_lie_of K hxy hg
  have hyx_al : FreeMonoid.IsALSW (FreeMonoid.of y * FreeMonoid.of x) :=
    (isLexDescending_of_mul_of hxy).isALSW
  have hyyx_al : FreeMonoid.IsALSW (FreeMonoid.of y * (FreeMagma.of y * FreeMagma.of x).yield) :=
    (isLexDescending_yyx hxy).isALSW
  have hnl : (FreeMagma.of y * (FreeMagma.of y * FreeMagma.of x)).IsNLSW :=
    (FreeMagma.isNLSW_mul_of y _).mpr
      ⟨hyyx_al, (FreeMagma.isNLSW_mul_of y _).mpr ⟨hyx_al, FreeMagma.isNLSW_of x⟩⟩
  have hstd : FreeMonoid.stdBracket (FreeMonoid.of y * (FreeMonoid.of y * FreeMonoid.of x) * 1)
      (by simpa only [FreeMagma.yield_mul, FreeMagma.yield_of, mul_one] using hnl.isALSW.ne_one) =
      FreeMagma.of y * (FreeMagma.of y * FreeMagma.of x) := by
    have heq := (FreeMonoid.eq_stdBracket_of_isNLSW hnl).symm
    generalize_proofs at heq
    simpa only [FreeMagma.yield_mul, FreeMagma.yield_of, mul_one] using heq
  have hsp : specialNormalWord K g hg (FreeMonoid.of y) 1 = ⁅FreeLieAlgebra.of K y, g⁆ := by
    rw [specialNormalWord_def, hlg, FreeMonoid.shirshovSpecialCtx_def]
    have hne : (FreeMonoid.of y * (FreeMonoid.of y * FreeMonoid.of x) * 1 : FreeMonoid X) ≠ 1 := by
      simp
    split_ifs with h0
    · exact False.elim (hne h0)
    · simp only [FreeMonoid.toList_of, List.length_singleton, FreeMonoid.toList_mul]
      rw [hstd]
      have hloc2 : FreeMonoid.locateMinimalCtx (FreeMagma.of y * FreeMagma.of x)
          (1 - (FreeMagma.of y).yield.toList.length) ([y] ++ [x]).length = ([], 1) := by
        have h3 : ¬ (1 - (FreeMagma.of y).yield.toList.length + ([y] ++ [x]).length ≤
            (FreeMagma.of y).yield.toList.length) := by simp
        have h4 : ¬ (FreeMagma.of y).yield.toList.length ≤
            1 - (FreeMagma.of y).yield.toList.length := by simp
        have hdef2 : FreeMonoid.locateMinimalCtx (FreeMagma.of y * FreeMagma.of x)
            (1 - (FreeMagma.of y).yield.toList.length) ([y] ++ [x]).length =
            if 1 - (FreeMagma.of y).yield.toList.length + ([y] ++ [x]).length ≤
                (FreeMagma.of y).yield.toList.length then
              let res := FreeMonoid.locateMinimalCtx (FreeMagma.of y)
                (1 - (FreeMagma.of y).yield.toList.length) ([y] ++ [x]).length
              ((true, FreeMagma.of x) :: res.1, res.2)
            else if (FreeMagma.of y).yield.toList.length ≤
                1 - (FreeMagma.of y).yield.toList.length then
              let res := FreeMonoid.locateMinimalCtx (FreeMagma.of x)
                (1 - (FreeMagma.of y).yield.toList.length - (FreeMagma.of y).yield.toList.length)
                ([y] ++ [x]).length
              ((false, FreeMagma.of y) :: res.1, res.2)
            else ([], FreeMonoid.ofList ((FreeMagma.of y * FreeMagma.of x).yield.toList.drop
              (1 - (FreeMagma.of y).yield.toList.length + ([y] ++ [x]).length))) := rfl
        rw [hdef2, ite_eq_right_iff.mpr (fun h ↦ False.elim (h3 h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (h4 h))]
        exact Prod.ext rfl (FreeMonoid.ext (by simp))
      have hloc1 : FreeMonoid.locateMinimalCtx (FreeMagma.of y * (FreeMagma.of y * FreeMagma.of x))
          1 ([y] ++ [x]).length = ([(false, FreeMagma.of y)], 1) := by
        have h1 : ¬ 1 + ([y] ++ [x]).length ≤ (FreeMagma.of y).yield.toList.length := by simp
        have h2 : (FreeMagma.of y).yield.toList.length ≤ 1 := by simp
        have hdef1 : FreeMonoid.locateMinimalCtx
            (FreeMagma.of y * (FreeMagma.of y * FreeMagma.of x)) 1 ([y] ++ [x]).length =
            if 1 + ([y] ++ [x]).length ≤ (FreeMagma.of y).yield.toList.length then
              let res := FreeMonoid.locateMinimalCtx (FreeMagma.of y) 1 ([y] ++ [x]).length
              ((true, FreeMagma.of y * FreeMagma.of x) :: res.1, res.2)
            else if (FreeMagma.of y).yield.toList.length ≤ 1 then
              let res := FreeMonoid.locateMinimalCtx (FreeMagma.of y * FreeMagma.of x)
                (1 - (FreeMagma.of y).yield.toList.length) ([y] ++ [x]).length
              ((false, FreeMagma.of y) :: res.1, res.2)
            else ([], FreeMonoid.ofList
              ((FreeMagma.of y * (FreeMagma.of y * FreeMagma.of x)).yield.toList.drop
                (1 + ([y] ++ [x]).length))) := rfl
        rw [hdef1, ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
          ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h2)), hloc2]
      rw [hloc1, FreeMonoid.cflFactor_one, show FreeMonoid.cflCtxAux ([] : List (FreeMonoid X)) = []
        from rfl, List.append_nil, evalCtx_cons_false, evalCtx_nil, TauCeti.FreeLieAlgebra.word_of]
  rw [lieInclusionComp_def, hsp]; simp [f, g]

/-- Over any nontrivial ring `K`, `nonGsbLieRelSet K x y` (`x < y`) is NOT a Lie Gröbner–Shirshov
basis: its inclusion composition `- of K x` fails `(S, y²x)`-triviality, fails leading-word
divisibility in `LieSubmodule.lieSpan K _ S`, and witnesses `of K x ∈ lieIrrSet` vanishing in the
quotient. -/
theorem not_isLieGrobnerShirshovBasis_nonGsbLieRelSet (K : Type*) [CommRing K] [Nontrivial K]
    {X : Type*} [LinearOrder X] {x y : X} (hxy : x < y) :
    ¬ IsLieGrobnerShirshovBasis K (nonGsbLieRelSet K x y) := by
  intro hgs
  set f := ⁅FreeLieAlgebra.of K y, ⁅FreeLieAlgebra.of K y, FreeLieAlgebra.of K x⁆⁆ -
    FreeLieAlgebra.of K x
  set g := ⁅FreeLieAlgebra.of K y, FreeLieAlgebra.of K x⁆
  set w := FreeMonoid.of y * (FreeMonoid.of y * FreeMonoid.of x)
  obtain ⟨_, hf, hlf⟩ := nonGsb_f_monic (K := K) hxy
  have hg := toMonoidAlgebra_lie_of_ne_zero K hxy
  have hlg := leadingWord_lie_of K hxy hg
  have htriv := hgs.inclusion_trivial (Or.inl rfl) hf (Or.inr rfl) hg hlf.symm
    (by rw [hlg, mul_one])
  rw [isLieTrivialMod_iff, lieInclusionComp_nonGsbLieRelSet K hxy hg] at htriv
  have hcoeff0 : ∀ p ∈ lieTrivialMod K (nonGsbLieRelSet K x y) w,
      (toMonoidAlgebra K p).coeff (FreeMonoid.of x) = 0 := by
    intro p hp
    refine lieTrivialMod_induction
      (motive := fun q ↦ (toMonoidAlgebra K q).coeff (FreeMonoid.of x) = 0)
      (fun s hsS hs ctx ⟨hne, hlw⟩ hlt ↦ ?_) (by simp)
      (fun a b ha hb ↦ by rw [map_add, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
        ha, hb, add_zero])
      (fun c a ha ↦ by rw [map_smul, MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul, ha, mul_zero]) hp
    rcases hsS with rfl | rfl
    · rw [hlf] at hlt
      have hlen_lt : ((FreeMonoid.ctxYield ctx).1 *
          (FreeMonoid.of y * (FreeMonoid.of y * FreeMonoid.of x)) *
          (FreeMonoid.ctxYield ctx).2).toList.length ≤ w.toList.length := by
        rw [degLex_lt_iff_toDegLex_lt, FreeMonoid.DegLex.lt_iff] at hlt
        rcases hlt with h | ⟨h, _⟩ <;> [exact h.le; exact h.le]
      simp only [w, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
        List.length_singleton] at hlen_lt
      have ha1 : (FreeMonoid.ctxYield ctx).1 = 1 :=
        FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
      have hb1 : (FreeMonoid.ctxYield ctx).2 = 1 :=
        FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
      rw [ha1, hb1, one_mul, mul_one] at hlt
      exact False.elim (lt_irrefl _ hlt)
    · have hword : evalCtx K ctx g = TauCeti.FreeLieAlgebra.word K
          (FreeMonoid.plugCtx ctx (FreeMagma.of y * FreeMagma.of x)) := by
        rw [show g = TauCeti.FreeLieAlgebra.word K (FreeMagma.of y * FreeMagma.of x) from
          (word_of_mul_of_eq K y x).symm]
        exact evalCtx_word K ctx (FreeMagma.of y * FreeMagma.of x)
      rw [hword]
      by_contra hmem
      have hsupp : FreeMonoid.of x ∈ (toMonoidAlgebra K (TauCeti.FreeLieAlgebra.word K
          (FreeMonoid.plugCtx ctx (FreeMagma.of y * FreeMagma.of x)))).coeff.support :=
        Finsupp.mem_support_iff.mpr hmem
      have hlen := length_eq_of_mem_support_toMonoidAlgebra_word K _ hsupp
      simp only [FreeMonoid.yield_plugCtx, FreeMagma.yield_mul, FreeMagma.yield_of,
        FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
        List.length_singleton] at hlen
      omega
  have hneg := hcoeff0 _ htriv
  simp [map_neg, FreeLieAlgebra.toMonoidAlgebra_of] at hneg

/-- Equivalence-failure witness for `nonGsbLieRelSet K x y`: `FreeLieAlgebra.of K x` lies in
`LieSubmodule.lieSpan K _ S` yet its leading word `FreeMonoid.of x` is not divisible by any
leading word of `S`, and `FreeLieAlgebra.of K x ∈ lieIrrSet K S` vanishes in the quotient. -/
theorem nonGsbLieRelSet_fails_tfae (K : Type*) [CommRing K] [Nontrivial K] {X : Type*}
    [LinearOrder X] {x y : X} (hxy : x < y) :
    FreeLieAlgebra.of K x ∈ LieSubmodule.lieSpan K (FreeLieAlgebra K X) (nonGsbLieRelSet K x y) ∧
      FreeLieAlgebra.of K x ∈ lieIrrSet K (nonGsbLieRelSet K x y) ∧
      (LieSubmodule.lieSpan K (FreeLieAlgebra K X) (nonGsbLieRelSet K x y)).mkQ
        (FreeLieAlgebra.of K x) = 0 ∧
      (∀ s ∈ nonGsbLieRelSet K x y, ∀ hs : toMonoidAlgebra K s ≠ 0, ∀ a b : FreeMonoid X,
        (toMonoidAlgebra K (FreeLieAlgebra.of K x)).leadingWord
          (by simp : toMonoidAlgebra K (FreeLieAlgebra.of K x) ≠ 0) ≠
          a * (toMonoidAlgebra K s).leadingWord hs * b) := by
  have hmem : FreeLieAlgebra.of K x ∈
      LieSubmodule.lieSpan K (FreeLieAlgebra K X) (nonGsbLieRelSet K x y) := by
    have hg := toMonoidAlgebra_lie_of_ne_zero K hxy
    have heq := lieInclusionComp_nonGsbLieRelSet K hxy hg
    have hcomp := lieInclusionComp_mem_lieSpan (S := nonGsbLieRelSet K x y)
      (Or.inl rfl) hg (Or.inr rfl) (FreeMonoid.of y) 1
    rw [heq] at hcomp
    simpa using neg_mem hcomp
  have hirr : FreeMonoid.of x ∈
      MonoidAlgebra.shirshovIrreducibles (toMonoidAlgebra K '' nonGsbLieRelSet K x y) := by
    rw [mem_shirshovIrreducibles_image_toMonoidAlgebra_iff]
    rintro s (rfl | rfl) hs a b heq
    · obtain ⟨_, hf', hlf⟩ := nonGsb_f_monic (K := K) hxy
      have hlen := congrArg (fun z : FreeMonoid X ↦ z.toList.length) heq
      rw [hlf] at hlen
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
        List.length_singleton] at hlen
      omega
    · have hlg := leadingWord_lie_of K hxy hs
      have hlen := congrArg (fun z : FreeMonoid X ↦ z.toList.length) heq
      rw [hlg] at hlen
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
        List.length_singleton] at hlen
      omega
  refine ⟨hmem, mem_lieIrrSet_iff.mpr ⟨FreeMonoid.of x, FreeMonoid.isALSW_of x, hirr,
    by simp [lyndonShirshovWord_of]⟩, ?_, ?_⟩
  · rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hmem
  · intro s hsS hs a b
    have hlw_x := leadingWord_of K x (by simp)
    rw [hlw_x]
    exact mem_shirshovIrreducibles_image_toMonoidAlgebra_iff.mp hirr s hsS hs a b

/-- Interreduction collapses `LieSubmodule.lieSpan K _ (nonGsbLieRelSet K x y)` to
`LieSubmodule.lieSpan K _ {FreeLieAlgebra.of K x}`. -/
theorem lieSpan_nonGsbLieRelSet (K : Type*) [CommRing K] [Nontrivial K] {X : Type*}
    [LinearOrder X] {x y : X} (hxy : x < y) :
    LieSubmodule.lieSpan K (FreeLieAlgebra K X) (nonGsbLieRelSet K x y) =
      LieSubmodule.lieSpan K (FreeLieAlgebra K X) {FreeLieAlgebra.of K x} := by
  apply le_antisymm
  · rw [LieSubmodule.lieSpan_le]
    rintro _ (rfl | rfl)
    · have hx : FreeLieAlgebra.of K x ∈
          LieSubmodule.lieSpan K (FreeLieAlgebra K X) {FreeLieAlgebra.of K x} :=
        LieSubmodule.subset_lieSpan rfl
      exact sub_mem ((LieSubmodule.lieSpan K (FreeLieAlgebra K X) {FreeLieAlgebra.of K x}).lie_mem
        ((LieSubmodule.lieSpan K (FreeLieAlgebra K X) {FreeLieAlgebra.of K x}).lie_mem hx)) hx
    · exact (LieSubmodule.lieSpan K (FreeLieAlgebra K X) {FreeLieAlgebra.of K x}).lie_mem
        (LieSubmodule.subset_lieSpan rfl)
  · rw [LieSubmodule.lieSpan_le, Set.singleton_subset_iff]
    exact (nonGsbLieRelSet_fails_tfae K hxy).1

/-- Any singleton generator `{FreeLieAlgebra.of K x}` is a Lie Gröbner–Shirshov basis over any
nontrivial commutative ring `K`. -/
theorem isLieGrobnerShirshovBasis_singleton_of (K : Type*) [CommRing K] [Nontrivial K]
    {X : Type*} [LinearOrder X] (x : X) :
    IsLieGrobnerShirshovBasis K {FreeLieAlgebra.of K x} := by
  have hmonic : IsLieMonicSet K {FreeLieAlgebra.of K x} := fun _ hs ↦ by
    obtain rfl := Set.mem_singleton_iff.mp hs
    exact isMonicPoly_of K x
  refine ⟨hmonic, ?_, ?_⟩
  · rintro _ hfS hf _ hgS hg w a b ha hb hw₁ hw₂ hlen
    obtain rfl := Set.mem_singleton_iff.mp hfS
    obtain rfl := Set.mem_singleton_iff.mp hgS
    have hlw := leadingWord_of K x hf
    have hlen' := congrArg (fun z : FreeMonoid X ↦ z.toList.length) hw₂
    rw [hlw] at hlen' hlen
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
      List.length_singleton] at hlen' hlen
    have ha_pos := FreeMonoid.ne_one_iff_length_pos.mp ha
    omega
  · rintro _ hfS hf _ hgS hg w a b hw₁ hw₂
    obtain rfl := Set.mem_singleton_iff.mp hfS
    obtain rfl := Set.mem_singleton_iff.mp hgS
    have hlw := leadingWord_of K x hf
    have hlen := congrArg (fun z : FreeMonoid X ↦ z.toList.length) (hw₁.symm.trans hw₂)
    rw [hlw] at hlen
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
      List.length_singleton] at hlen
    obtain rfl : a = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
    obtain rfl : b = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
    simp [isLieTrivialMod_iff, lieInclusionComp_def]

/-- On the two-letter alphabet `Bool` (`false < true`), `lieIrrIdx K {FreeLieAlgebra.of K false}`
has unique element `FreeMonoid.of true`. -/
def lieIrrIdxSingletonOfFalseBoolEquiv (K : Type*) [CommRing K] [Nontrivial K] :
    lieIrrIdx K {FreeLieAlgebra.of K false} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨FreeMonoid.of true, FreeMonoid.isALSW_of true, by
    rw [mem_shirshovIrreducibles_image_toMonoidAlgebra_iff]
    rintro s hsS hs a b heq
    obtain rfl := Set.mem_singleton_iff.mp hsS
    have hlw := leadingWord_of K false hs
    have hmem : false ∈ (FreeMonoid.of true : FreeMonoid Bool).toList := by
      rw [heq, hlw]; simp
    simp at hmem⟩
  left_inv u := by
    apply Subtype.ext
    have hirr := mem_shirshovIrreducibles_image_toMonoidAlgebra_iff.mp u.2.2
    have hno_false : false ∉ u.1.toList := by
      intro hf
      obtain ⟨p, q, hpq⟩ := List.mem_iff_append.mp hf
      have hs : toMonoidAlgebra K (FreeLieAlgebra.of K false) ≠ 0 := by simp
      have hlw := leadingWord_of K false hs
      exact hirr _ rfl hs (FreeMonoid.ofList p) (FreeMonoid.ofList q)
        (FreeMonoid.ext (by simp [hpq]))
    have hlen1 : u.1.toList.length = 1 := by
      by_contra hne
      have hpos := u.2.1.length_pos
      have h2 : 2 ≤ u.1.toList.length := by omega
      have hall : ∀ b ∈ u.1.toList, b = true := fun b hb ↦ by
        cases b
        · exact False.elim (hno_false hb)
        · rfl
      have hrep : u.1.toList = List.replicate u.1.toList.length true :=
        List.eq_replicate_iff.mpr ⟨rfl, hall⟩
      set v := FreeMonoid.ofList (List.replicate (u.1.toList.length - 1) true)
      have hv_ne : v ≠ 1 := FreeMonoid.ne_one_iff_length_pos.mpr (by simp [v]; omega)
      have huv : u.1 = FreeMonoid.of true * v := FreeMonoid.ext (by
        rw [hrep]
        conv_lhs => rw [show u.1.toList.length = (u.1.toList.length - 1) + 1 by omega]
        simp [v, List.replicate_succ])
      have huv' : u.1 = v * FreeMonoid.of true := FreeMonoid.ext (by
        rw [hrep]
        conv_lhs => rw [show u.1.toList.length = (u.1.toList.length - 1) + 1 by omega]
        simp [v, List.replicate_succ'])
      have hlt1 : FreeMonoid.toShirshovLex v < FreeMonoid.toShirshovLex u.1 :=
        u.2.1.lt_self_of_suffix (FreeMonoid.of_ne_one true) hv_ne huv
      have hlt2 : FreeMonoid.toShirshovLex u.1 < FreeMonoid.toShirshovLex v := by
        rw [huv']; exact FreeMonoid.toShirshovLex_mul_lt_left v (FreeMonoid.of_ne_one true)
      exact lt_asymm hlt1 hlt2
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hlen1
    cases b
    · exact False.elim (hno_false (by simp [hb]))
    · exact FreeMonoid.ext (by simp [hb])
  right_inv _ := rfl

end Witnesses

end FreeLieAlgebra

end
