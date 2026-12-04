module

public import PaperLib.RingTheory.Groebner.OperatedAlgebra.ContextOrder

import Mathlib.Data.Finset.Max

/-!
# Leading Words, Compositions, and Operated Gröbner–Shirshov Bases

This module develops leading operated words, leading coefficients, monic elements, intersection
and inclusion compositions, congruence modulo an operated set below a bound word, operated
Gröbner–Shirshov bases, and irreducible operated words for free non-unital associative operated
algebras:

1. **Leading words and monic elements (`leadingWord`, `leadingCoeff`, `IsMonic`)**: given a
   well-order `lt` on `OperatedWord X`, every nonzero element `f : FreeOperatedAlgebra R X` has a
   unique `lt`-greatest support word `leadingWord lt hf` with nonzero `leadingCoeff lt hf`. When
   `lt` is a monomial operated order (`IsMonomialOperatedOrder lt`), leading words commute with
   context substitution (`leadingWord_subst`) and left/right monomial multiplication, and context
   substitution preserves monicity (`IsMonic.subst`).
2. **Compositions and congruence (`intersectionComp`, `inclusionComp`, `CongruentMod`)**:
   intersection compositions `f * monomial μ 1 - monomial ν 1 * g` and inclusion compositions
   `f - q.subst g`, together with the `R`-module congruence relation `CongruentMod lt S w h₁ h₂`
   defined by membership of `h₁ - h₂` in the `R`-span of `{ q.subst s | q, s ∈ S, q[lc(s)] < w }`.
3. **Operated Gröbner–Shirshov bases (`IsOperatedGrobnerShirshovBasis`, `irrWords`)**: monic
   generating sets `S` whose intersection and inclusion compositions are congruent to `0` below
   the corresponding ambiguity word `w`, together with the set `irrWords lt S` of `S`-irreducible
   operated words.

## Main declarations

- `FreeOperatedAlgebra.leadingWord`, `FreeOperatedAlgebra.leadingCoeff`,
  `FreeOperatedAlgebra.IsMonic`, `FreeOperatedAlgebra.leadingWord_subst`,
  `FreeOperatedAlgebra.IsMonic.subst`: leading operated words, leading coefficients, monicity, and
  compatibility with context substitution.
- `FreeOperatedAlgebra.intersectionComp`, `FreeOperatedAlgebra.inclusionComp`,
  `FreeOperatedAlgebra.CongruentMod`, `FreeOperatedAlgebra.congruentMod_subst`,
  `FreeOperatedAlgebra.congruentMod_mono`,
  `FreeOperatedAlgebra.mem_ideal_span_of_congruentMod_zero`: operated compositions and congruence
  modulo `(S, w)`.
- `FreeOperatedAlgebra.IsOperatedGrobnerShirshovBasis`, `FreeOperatedAlgebra.irrWords`,
  `FreeOperatedAlgebra.isOperatedGrobnerShirshovBasis_monomial_one`: operated Gröbner–Shirshov
  bases, irreducible operated words, and a concrete monomial-basis witness.
-/

public section

universe u v w

namespace PaperLib.OperatedAlgebra

namespace OperatedContext

section NonZero

variable {R : Type u} {X : Type v} [Semiring R]

/-- Linear context substitution preserves nonzeroness of elements in `FreeOperatedAlgebra R X`. -/
lemma subst_ne_zero (q : OperatedContext X) {f : FreeOperatedAlgebra R X} (hf : f ≠ 0) :
    q.subst f ≠ 0 :=
  (q.subst_eq_zero).not.mpr hf

end NonZero

end OperatedContext

namespace FreeOperatedAlgebra

/-! ### 1. Leading words, leading coefficients, and monic elements -/

section LeadingWord

variable {R : Type u} {X : Type v} [Semiring R]

private lemma coeff_finset_sum_aux {ι : Type w}
    (t : Finset ι) (φ : ι → FreeOperatedAlgebra R X) (u : OperatedWord X) :
    (∑ i ∈ t, φ i).coeff u = ∑ i ∈ t, (φ i).coeff u := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (_ + ·) ih

private lemma eq_or_lt_finset_max' {lt : OperatedWord X → OperatedWord X → Prop}
    [IsWellOrder (OperatedWord X) lt] {s : Finset (OperatedWord X)} {u : OperatedWord X}
    (hu : u ∈ s) (hs : s.Nonempty) :
    u = @Finset.max' (OperatedWord X) (IsWellOrder.linearOrder lt) s hs ∨
      lt u (@Finset.max' (OperatedWord X) (IsWellOrder.linearOrder lt) s hs) := by
  have hle := @Finset.le_max' (OperatedWord X) (IsWellOrder.linearOrder lt) s u hu
  rcases trichotomous_of lt u
      (@Finset.max' (OperatedWord X) (IsWellOrder.linearOrder lt) s hs) with
    hlt | heq | hgt
  · exact Or.inr hlt
  · exact Or.inl heq
  · exact absurd hgt (@not_lt_of_ge _ (IsWellOrder.linearOrder lt).toPreorder _ _ hle)

/-- The `lt`-greatest operated word in the support of a nonzero element `f` of
`FreeOperatedAlgebra R X`. -/
noncomputable def leadingWord (lt : OperatedWord X → OperatedWord X → Prop)
    [IsWellOrder (OperatedWord X) lt] {f : FreeOperatedAlgebra R X} (hf : f ≠ 0) :
    OperatedWord X :=
  @Finset.max' (OperatedWord X) (IsWellOrder.linearOrder lt) f.coeff.support (by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
    exact hf (by ext u; exact DFunLike.congr_fun h u))

/-- The coefficient of `leadingWord lt hf` in a nonzero element `f` of `FreeOperatedAlgebra R X`. -/
noncomputable def leadingCoeff (lt : OperatedWord X → OperatedWord X → Prop)
    [IsWellOrder (OperatedWord X) lt] {f : FreeOperatedAlgebra R X} (hf : f ≠ 0) : R :=
  f.coeff (leadingWord lt hf)

lemma leadingCoeff_def (lt : OperatedWord X → OperatedWord X → Prop)
    [IsWellOrder (OperatedWord X) lt] {f : FreeOperatedAlgebra R X} (hf : f ≠ 0) :
    leadingCoeff lt hf = f.coeff (leadingWord lt hf) := by rfl

/-- An element `f : FreeOperatedAlgebra R X` is *monic* with respect to `lt` if `f ≠ 0` and its
leading coefficient equals `1`. -/
def IsMonic (lt : OperatedWord X → OperatedWord X → Prop)
    [IsWellOrder (OperatedWord X) lt] (f : FreeOperatedAlgebra R X) : Prop :=
  ∃ hf : f ≠ 0, leadingCoeff lt hf = 1

@[grind =]
lemma isMonic_iff (lt : OperatedWord X → OperatedWord X → Prop)
    [IsWellOrder (OperatedWord X) lt] (f : FreeOperatedAlgebra R X) :
    IsMonic lt f ↔ ∃ hf : f ≠ 0, leadingCoeff lt hf = 1 := by rfl

lemma IsMonic.ne_zero {lt : OperatedWord X → OperatedWord X → Prop}
    [IsWellOrder (OperatedWord X) lt] {f : FreeOperatedAlgebra R X} (hf : IsMonic lt f) : f ≠ 0 :=
  hf.1

lemma IsMonic.leadingCoeff_eq_one {lt : OperatedWord X → OperatedWord X → Prop}
    [IsWellOrder (OperatedWord X) lt] {f : FreeOperatedAlgebra R X} (hf : IsMonic lt f) :
    leadingCoeff lt hf.ne_zero = 1 := hf.2

/-- The leading word of a nonzero element belongs to its support. -/
lemma leadingWord_mem_support (lt : OperatedWord X → OperatedWord X → Prop)
    [IsWellOrder (OperatedWord X) lt] {f : FreeOperatedAlgebra R X} (hf : f ≠ 0) :
    leadingWord lt hf ∈ f.coeff.support :=
  @Finset.max'_mem (OperatedWord X) (IsWellOrder.linearOrder lt) f.coeff.support _

/-- The coefficient of the leading word of a nonzero element is nonzero. -/
lemma coeff_leadingWord_ne_zero (lt : OperatedWord X → OperatedWord X → Prop)
    [IsWellOrder (OperatedWord X) lt] {f : FreeOperatedAlgebra R X} (hf : f ≠ 0) :
    f.coeff (leadingWord lt hf) ≠ 0 :=
  Finsupp.mem_support_iff.mp (leadingWord_mem_support lt hf)

/-- The leading coefficient of a nonzero element is nonzero. -/
lemma leadingCoeff_ne_zero (lt : OperatedWord X → OperatedWord X → Prop)
    [IsWellOrder (OperatedWord X) lt] {f : FreeOperatedAlgebra R X} (hf : f ≠ 0) :
    leadingCoeff lt hf ≠ 0 := coeff_leadingWord_ne_zero lt hf

/-- Every word in the support of `f` either equals `leadingWord lt hf` or precedes it under `lt`. -/
lemma le_leadingWord_of_mem_support (lt : OperatedWord X → OperatedWord X → Prop)
    [IsWellOrder (OperatedWord X) lt] {f : FreeOperatedAlgebra R X} (hf : f ≠ 0)
    {u : OperatedWord X} (hu : u ∈ f.coeff.support) :
    u = leadingWord lt hf ∨ lt u (leadingWord lt hf) :=
  eq_or_lt_finset_max' hu _

/-- No word in the support of `f` can be strictly greater than `leadingWord lt hf`. -/
lemma not_lt_leadingWord_of_mem_support (lt : OperatedWord X → OperatedWord X → Prop)
    [IsWellOrder (OperatedWord X) lt] {f : FreeOperatedAlgebra R X} (hf : f ≠ 0)
    {u : OperatedWord X} (hu : u ∈ f.coeff.support) : ¬ lt (leadingWord lt hf) u := by
  rcases le_leadingWord_of_mem_support lt hf hu with rfl | hlt
  · exact irrefl_of lt _
  · exact asymm_of lt hlt

/-- Every word strictly greater than `leadingWord lt hf` has zero coefficient in `f`. -/
lemma coeff_eq_zero_of_lt_leadingWord (lt : OperatedWord X → OperatedWord X → Prop)
    [IsWellOrder (OperatedWord X) lt] {f : FreeOperatedAlgebra R X} (hf : f ≠ 0)
    {u : OperatedWord X} (hu : lt (leadingWord lt hf) u) : f.coeff u = 0 := by
  by_contra hc
  exact not_lt_leadingWord_of_mem_support lt hf (Finsupp.mem_support_iff.mpr hc) hu

/-- Characterization of `leadingWord lt hf` as the unique support element strictly dominating all
other support elements. -/
lemma leadingWord_eq_of_mem_support_of_forall_lt (lt : OperatedWord X → OperatedWord X → Prop)
    [IsWellOrder (OperatedWord X) lt] {f : FreeOperatedAlgebra R X} (hf : f ≠ 0)
    {w : OperatedWord X} (hw : w ∈ f.coeff.support)
    (hmax : ∀ u ∈ f.coeff.support, u ≠ w → lt u w) : leadingWord lt hf = w := by
  rcases le_leadingWord_of_mem_support lt hf hw with heq | hlt
  · exact heq.symm
  · refine absurd (hmax _ (leadingWord_mem_support lt hf) fun h ↦ ?_) (asymm_of lt hlt)
    rw [h] at hlt
    exact irrefl_of lt w hlt

/-- If `f.coeff w = 1` over a nontrivial semiring and every other word in `f.coeff.support` is
strictly below `w`, then `f` is monic and `leadingWord lt hf = w`. -/
theorem IsMonic.of_coeff_eq_one [Nontrivial R] (lt : OperatedWord X → OperatedWord X → Prop)
    [IsWellOrder (OperatedWord X) lt] {f : FreeOperatedAlgebra R X} {w : OperatedWord X}
    (hw : f.coeff w = 1) (hmax : ∀ u ∈ f.coeff.support, u ≠ w → lt u w) : IsMonic lt f := by
  have hw_supp : w ∈ f.coeff.support := Finsupp.mem_support_iff.mpr (hw ▸ one_ne_zero)
  have hf : f ≠ 0 := by
    intro h0
    rw [h0] at hw_supp
    simp at hw_supp
  refine ⟨hf, ?_⟩
  rw [leadingCoeff_def, leadingWord_eq_of_mem_support_of_forall_lt lt hf hw_supp hmax, hw]

/-- Under the hypotheses of `IsMonic.of_coeff_eq_one`, the leading word of `f` equals `w`. -/
lemma IsMonic.leadingWord_eq_of_coeff_eq_one [Nontrivial R]
    (lt : OperatedWord X → OperatedWord X → Prop) [IsWellOrder (OperatedWord X) lt]
    {f : FreeOperatedAlgebra R X} (hf : f ≠ 0) {w : OperatedWord X}
    (hw : f.coeff w = 1) (hmax : ∀ u ∈ f.coeff.support, u ≠ w → lt u w) : leadingWord lt hf = w :=
  leadingWord_eq_of_mem_support_of_forall_lt lt hf
    (Finsupp.mem_support_iff.mpr (hw ▸ one_ne_zero)) hmax

/-- The leading word of a nonzero monomial `monomial u r` is `u`. -/
@[simp]
lemma leadingWord_monomial (lt : OperatedWord X → OperatedWord X → Prop)
    [IsWellOrder (OperatedWord X) lt] {u : OperatedWord X} {r : R} (hr : r ≠ 0) :
    leadingWord lt (monomial_ne_zero (u := u) hr) = u := by
  apply leadingWord_eq_of_mem_support_of_forall_lt
  · rw [Finsupp.mem_support_iff, coeff_monomial_same]; exact hr
  · intro v hv hvu
    rw [Finsupp.mem_support_iff] at hv
    exact absurd (coeff_monomial_of_ne r hvu.symm) hv

/-- The leading coefficient of a nonzero monomial `monomial u r` is `r`. -/
@[simp]
lemma leadingCoeff_monomial (lt : OperatedWord X → OperatedWord X → Prop)
    [IsWellOrder (OperatedWord X) lt] {u : OperatedWord X} {r : R} (hr : r ≠ 0) :
    leadingCoeff lt (monomial_ne_zero (u := u) hr) = r := by
  rw [leadingCoeff_def, leadingWord_monomial lt hr, coeff_monomial_same]

/-- Every unit-coefficient monomial `monomial u 1` over a nontrivial semiring is monic. -/
theorem IsMonic.monomial_one [Nontrivial R] (lt : OperatedWord X → OperatedWord X → Prop)
    [IsWellOrder (OperatedWord X) lt] (u : OperatedWord X) : IsMonic lt (monomial u (1 : R)) :=
  ⟨monomial_ne_zero one_ne_zero, leadingCoeff_monomial lt one_ne_zero⟩

/-- Right multiplication of a nonzero element `f` by `monomial μ 1` is nonzero. -/
lemma mul_monomial_one_ne_zero {f : FreeOperatedAlgebra R X} (hf : f ≠ 0)
    (μ : OperatedWord X) : f * monomial μ (1 : R) ≠ 0 := by
  have hq : f * monomial μ (1 : R) = (OperatedContext.rightMul .hole μ).subst f := by simp
  rw [hq]; exact (OperatedContext.rightMul .hole μ).subst_ne_zero hf

/-- Left multiplication of a nonzero element `f` by `monomial ν 1` is nonzero. -/
lemma monomial_one_mul_ne_zero (ν : OperatedWord X)
    {f : FreeOperatedAlgebra R X} (hf : f ≠ 0) : monomial ν (1 : R) * f ≠ 0 := by
  have hq : monomial ν (1 : R) * f = (OperatedContext.leftMul ν .hole).subst f := by simp
  rw [hq]; exact (OperatedContext.leftMul ν .hole).subst_ne_zero hf

/-- Context substitution commutes with taking leading words under a monomial operated order. -/
@[simp]
lemma leadingWord_subst (lt : OperatedWord X → OperatedWord X → Prop)
    [IsMonomialOperatedOrder lt] (q : OperatedContext X)
    {f : FreeOperatedAlgebra R X} (hf : f ≠ 0) :
    leadingWord lt (q.subst_ne_zero hf) = q.substWord (leadingWord lt hf) := by
  apply leadingWord_eq_of_mem_support_of_forall_lt
  · rw [Finsupp.mem_support_iff, OperatedContext.coeff_subst_substWord]
    exact coeff_leadingWord_ne_zero lt hf
  · intro u hu hne
    have hex : ∃ v ∈ f.coeff.support, q.substWord v = u := by
      by_contra hno
      push Not at hno
      have hsum : q.subst f = ∑ v ∈ f.coeff.support, monomial (q.substWord v) (f.coeff v) := by
        conv_lhs => rw [← sum_support_monomial f, map_sum]
        exact Finset.sum_congr rfl fun v _ ↦ OperatedContext.subst_monomial q v (f.coeff v)
      have hzero : (q.subst f).coeff u = 0 := by
        rw [hsum, coeff_finset_sum_aux]
        exact Finset.sum_eq_zero fun v hv ↦ coeff_monomial_of_ne (f.coeff v) (hno v hv)
      exact Finsupp.mem_support_iff.mp hu hzero
    rcases hex with ⟨v, hv, rfl⟩
    have hvne : v ≠ leadingWord lt hf := fun h ↦ hne (congrArg q.substWord h)
    exact IsMonomialOperatedOrder.lt_substWord
      ((le_leadingWord_of_mem_support lt hf hv).resolve_left hvne)

/-- Context substitution preserves leading coefficients under a monomial operated order. -/
@[simp]
lemma leadingCoeff_subst (lt : OperatedWord X → OperatedWord X → Prop)
    [IsMonomialOperatedOrder lt] (q : OperatedContext X)
    {f : FreeOperatedAlgebra R X} (hf : f ≠ 0) :
    leadingCoeff lt (q.subst_ne_zero hf) = leadingCoeff lt hf := by
  rw [leadingCoeff_def, leadingWord_subst, OperatedContext.coeff_subst_substWord, leadingCoeff_def]

/-- Context substitution preserves monicity under a monomial operated order. -/
theorem IsMonic.subst (lt : OperatedWord X → OperatedWord X → Prop)
    [IsMonomialOperatedOrder lt] (q : OperatedContext X)
    {f : FreeOperatedAlgebra R X} (hf : IsMonic lt f) : IsMonic lt (q.subst f) :=
  ⟨q.subst_ne_zero hf.ne_zero, by rw [leadingCoeff_subst lt q hf.ne_zero, hf.leadingCoeff_eq_one]⟩

/-- Right multiplication by `monomial μ 1` multiplies the leading word on the right by `μ`. -/
@[simp]
lemma leadingWord_mul_monomial_one (lt : OperatedWord X → OperatedWord X → Prop)
    [IsMonomialOperatedOrder lt] {f : FreeOperatedAlgebra R X} (hf : f ≠ 0) (μ : OperatedWord X) :
    leadingWord lt (mul_monomial_one_ne_zero hf μ) = leadingWord lt hf * μ := by
  have hq : f * monomial μ (1 : R) = (OperatedContext.rightMul .hole μ).subst f := by simp
  have h1 : leadingWord lt (mul_monomial_one_ne_zero hf μ) =
      leadingWord lt ((OperatedContext.rightMul .hole μ).subst_ne_zero hf) := by congr 1
  rw [h1, leadingWord_subst lt (.rightMul .hole μ) hf]; simp

/-- Left multiplication by `monomial ν 1` multiplies the leading word on the left by `ν`. -/
@[simp]
lemma leadingWord_monomial_one_mul (lt : OperatedWord X → OperatedWord X → Prop)
    [IsMonomialOperatedOrder lt] (ν : OperatedWord X) {f : FreeOperatedAlgebra R X} (hf : f ≠ 0) :
    leadingWord lt (monomial_one_mul_ne_zero ν hf) = ν * leadingWord lt hf := by
  have hq : monomial ν (1 : R) * f = (OperatedContext.leftMul ν .hole).subst f := by simp
  have h1 : leadingWord lt (monomial_one_mul_ne_zero ν hf) =
      leadingWord lt ((OperatedContext.leftMul ν .hole).subst_ne_zero hf) := by congr 1
  rw [h1, leadingWord_subst lt (.leftMul ν .hole) hf]; simp

end LeadingWord

/-! ### 2. Operated compositions, congruence modulo `(S, w)`, and Gröbner–Shirshov bases -/

section Compositions

variable {R : Type u} {X : Type v} [Ring R]

/-- The *intersection composition* of `f` and `g` along right/left multipliers `μ, ν`,
defined as `f * monomial μ 1 - monomial ν 1 * g`. -/
noncomputable def intersectionComp (f g : FreeOperatedAlgebra R X)
    (μ ν : OperatedWord X) : FreeOperatedAlgebra R X :=
  f * monomial μ 1 - monomial ν 1 * g

lemma intersectionComp_def (f g : FreeOperatedAlgebra R X) (μ ν : OperatedWord X) :
    intersectionComp f g μ ν = f * monomial μ 1 - monomial ν 1 * g := by rfl

/-- The *inclusion composition* of `f` and `g` along an operated context `q`,
defined as `f - q.subst g`. -/
noncomputable def inclusionComp (f g : FreeOperatedAlgebra R X)
    (q : OperatedContext X) : FreeOperatedAlgebra R X :=
  f - q.subst g

lemma inclusionComp_def (f g : FreeOperatedAlgebra R X) (q : OperatedContext X) :
    inclusionComp f g q = f - q.subst g := by rfl

/-- Congruence modulo `S` strictly below `w`: `h₁ ≡ h₂ (mod S, w)` holds if `h₁ - h₂` lies in the
`R`-submodule spanned by all context substitutions `q.subst s` (`q : OperatedContext X`, `s ∈ S`)
satisfying `lt (q.substWord (leadingWord lt hs)) w`. -/
def CongruentMod (lt : OperatedWord X → OperatedWord X → Prop)
    [IsWellOrder (OperatedWord X) lt] (S : Set (FreeOperatedAlgebra R X))
    (w : OperatedWord X) (h₁ h₂ : FreeOperatedAlgebra R X) : Prop :=
  h₁ - h₂ ∈ Submodule.span R
    { g | ∃ (q : OperatedContext X) (s : FreeOperatedAlgebra R X) (_ : s ∈ S) (hs : s ≠ 0),
      lt (q.substWord (leadingWord lt hs)) w ∧ q.subst s = g }

@[grind =]
lemma congruentMod_iff (lt : OperatedWord X → OperatedWord X → Prop)
    [IsWellOrder (OperatedWord X) lt] (S : Set (FreeOperatedAlgebra R X))
    (w : OperatedWord X) (h₁ h₂ : FreeOperatedAlgebra R X) : CongruentMod lt S w h₁ h₂ ↔
      h₁ - h₂ ∈ Submodule.span R
        { g | ∃ (q : OperatedContext X) (s : FreeOperatedAlgebra R X) (_ : s ∈ S) (hs : s ≠ 0),
          lt (q.substWord (leadingWord lt hs)) w ∧ q.subst s = g } := by rfl

/-- `CongruentMod lt S w` is reflexive. -/
lemma congruentMod_refl (lt : OperatedWord X → OperatedWord X → Prop)
    [IsWellOrder (OperatedWord X) lt] (S : Set (FreeOperatedAlgebra R X))
    (w : OperatedWord X) (h : FreeOperatedAlgebra R X) : CongruentMod lt S w h h := by
  rw [congruentMod_iff, sub_self]; exact Submodule.zero_mem _

/-- `CongruentMod lt S w` is symmetric. -/
lemma congruentMod_symm {lt : OperatedWord X → OperatedWord X → Prop}
    [IsWellOrder (OperatedWord X) lt] {S : Set (FreeOperatedAlgebra R X)}
    {w : OperatedWord X} {h₁ h₂ : FreeOperatedAlgebra R X}
    (h : CongruentMod lt S w h₁ h₂) : CongruentMod lt S w h₂ h₁ := by
  rw [congruentMod_iff] at h ⊢; rw [← neg_sub]; exact Submodule.neg_mem _ h

/-- `CongruentMod lt S w` is transitive. -/
lemma congruentMod_trans {lt : OperatedWord X → OperatedWord X → Prop}
    [IsWellOrder (OperatedWord X) lt] {S : Set (FreeOperatedAlgebra R X)}
    {w : OperatedWord X} {h₁ h₂ h₃ : FreeOperatedAlgebra R X}
    (h₁₂ : CongruentMod lt S w h₁ h₂) (h₂₃ : CongruentMod lt S w h₂ h₃) :
    CongruentMod lt S w h₁ h₃ := by
  rw [congruentMod_iff] at h₁₂ h₂₃ ⊢
  rw [show h₁ - h₃ = (h₁ - h₂) + (h₂ - h₃) by rw [sub_add_sub_cancel]]
  exact Submodule.add_mem _ h₁₂ h₂₃

/-- `CongruentMod lt S w` is compatible with addition. -/
lemma congruentMod_add {lt : OperatedWord X → OperatedWord X → Prop}
    [IsWellOrder (OperatedWord X) lt] {S : Set (FreeOperatedAlgebra R X)}
    {w : OperatedWord X} {h₁ h₂ k₁ k₂ : FreeOperatedAlgebra R X}
    (hh : CongruentMod lt S w h₁ h₂) (hk : CongruentMod lt S w k₁ k₂) :
    CongruentMod lt S w (h₁ + k₁) (h₂ + k₂) := by
  rw [congruentMod_iff] at hh hk ⊢; rw [← sub_add_sub_comm]; exact Submodule.add_mem _ hh hk

/-- `CongruentMod lt S w` is compatible with subtraction. -/
lemma congruentMod_sub {lt : OperatedWord X → OperatedWord X → Prop}
    [IsWellOrder (OperatedWord X) lt] {S : Set (FreeOperatedAlgebra R X)}
    {w : OperatedWord X} {h₁ h₂ k₁ k₂ : FreeOperatedAlgebra R X}
    (hh : CongruentMod lt S w h₁ h₂) (hk : CongruentMod lt S w k₁ k₂) :
    CongruentMod lt S w (h₁ - k₁) (h₂ - k₂) := by
  rw [congruentMod_iff] at hh hk ⊢; rw [sub_sub_sub_comm]; exact Submodule.sub_mem _ hh hk

/-- `CongruentMod lt S w` is compatible with left scalar multiplication. -/
lemma congruentMod_smul {lt : OperatedWord X → OperatedWord X → Prop}
    [IsWellOrder (OperatedWord X) lt] {S : Set (FreeOperatedAlgebra R X)}
    {w : OperatedWord X} (r : R) {h₁ h₂ : FreeOperatedAlgebra R X}
    (hh : CongruentMod lt S w h₁ h₂) : CongruentMod lt S w (r • h₁) (r • h₂) := by
  rw [congruentMod_iff] at hh ⊢; rw [← smul_sub]; exact Submodule.smul_mem _ r hh

/-- Any context substitution `q.subst s` (`s ∈ S`) whose leading word lies strictly below `w` is
congruent to `0` modulo `(S, w)`. -/
lemma congruentMod_of_lt {lt : OperatedWord X → OperatedWord X → Prop}
    [IsWellOrder (OperatedWord X) lt] {S : Set (FreeOperatedAlgebra R X)}
    {w : OperatedWord X} (q : OperatedContext X) {s : FreeOperatedAlgebra R X}
    (hsS : s ∈ S) (hs : s ≠ 0) (hlt : lt (q.substWord (leadingWord lt hs)) w) :
    CongruentMod lt S w (q.subst s) 0 := by
  rw [congruentMod_iff, sub_zero]; exact Submodule.subset_span ⟨q, s, hsS, hs, hlt, rfl⟩

/-- `CongruentMod` is preserved under operated context substitution, shifting the bound word
from `w` to `q.substWord w`. -/
lemma congruentMod_subst {lt : OperatedWord X → OperatedWord X → Prop}
    [IsMonomialOperatedOrder lt] {S : Set (FreeOperatedAlgebra R X)}
    {w : OperatedWord X} (q : OperatedContext X) {h₁ h₂ : FreeOperatedAlgebra R X}
    (hh : CongruentMod lt S w h₁ h₂) :
    CongruentMod lt S (q.substWord w) (q.subst h₁) (q.subst h₂) := by
  rw [congruentMod_iff, ← map_sub]; rw [congruentMod_iff] at hh
  generalize hx : h₁ - h₂ = x at hh ⊢; clear hx
  induction hh using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨q', s, hsS, hs0, hlt, rfl⟩; rw [← OperatedContext.subst_comp]
    refine Submodule.subset_span ⟨q.comp q', s, hsS, hs0, ?_, rfl⟩
    rw [OperatedContext.comp_substWord]; exact IsMonomialOperatedOrder.lt_substWord hlt
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul r x _ ihx => rw [map_smul]; exact Submodule.smul_mem _ r ihx

/-- Enlarging the bound word `w₁ < w₂` weakens `CongruentMod lt S w₁`. -/
lemma congruentMod_mono {lt : OperatedWord X → OperatedWord X → Prop}
    [IsWellOrder (OperatedWord X) lt] {S : Set (FreeOperatedAlgebra R X)}
    {w₁ w₂ : OperatedWord X} (hw : lt w₁ w₂) {h₁ h₂ : FreeOperatedAlgebra R X}
    (hh : CongruentMod lt S w₁ h₁ h₂) : CongruentMod lt S w₂ h₁ h₂ := by
  rw [congruentMod_iff] at hh ⊢; refine Submodule.span_mono ?_ hh
  rintro _ ⟨q, s, hsS, hs0, hlt, rfl⟩; exact ⟨q, s, hsS, hs0, trans_of lt hlt hw, rfl⟩

/-- A subset `S ⊆ FreeOperatedAlgebra R X` is an *operated Gröbner–Shirshov basis* with respect to
`lt` if every element of `S` is monic and every intersection composition and inclusion composition
of elements of `S` is congruent to `0` modulo `S` strictly below the corresponding ambiguity
word `w`. -/
def IsOperatedGrobnerShirshovBasis (lt : OperatedWord X → OperatedWord X → Prop)
    [IsWellOrder (OperatedWord X) lt] (S : Set (FreeOperatedAlgebra R X)) : Prop :=
  (∀ s ∈ S, IsMonic lt s) ∧
    (∀ f ∈ S, ∀ g ∈ S, ∀ (hf : f ≠ 0) (hg : g ≠ 0) (μ ν w : OperatedWord X),
      leadingWord lt hf * μ = w → ν * leadingWord lt hg = w →
      w.wordLength < (leadingWord lt hf).wordLength + (leadingWord lt hg).wordLength →
      CongruentMod lt S w (intersectionComp f g μ ν) 0) ∧
    (∀ f ∈ S, ∀ g ∈ S, ∀ (hf : f ≠ 0) (hg : g ≠ 0) (q : OperatedContext X) (w : OperatedWord X),
      leadingWord lt hf = w → q.substWord (leadingWord lt hg) = w →
      CongruentMod lt S w (inclusionComp f g q) 0)

lemma IsOperatedGrobnerShirshovBasis.isMonic {lt : OperatedWord X → OperatedWord X → Prop}
    [IsWellOrder (OperatedWord X) lt] {S : Set (FreeOperatedAlgebra R X)}
    (hGS : IsOperatedGrobnerShirshovBasis lt S) {s : FreeOperatedAlgebra R X} (hs : s ∈ S) :
    IsMonic lt s := hGS.1 s hs

lemma IsOperatedGrobnerShirshovBasis.intersection_congruentMod
    {lt : OperatedWord X → OperatedWord X → Prop} [IsWellOrder (OperatedWord X) lt]
    {S : Set (FreeOperatedAlgebra R X)} (hGS : IsOperatedGrobnerShirshovBasis lt S)
    {f g : FreeOperatedAlgebra R X} (hfS : f ∈ S) (hgS : g ∈ S) (hf : f ≠ 0) (hg : g ≠ 0)
    (μ ν w : OperatedWord X) (hμ : leadingWord lt hf * μ = w) (hν : ν * leadingWord lt hg = w)
    (hlen : w.wordLength < (leadingWord lt hf).wordLength + (leadingWord lt hg).wordLength) :
    CongruentMod lt S w (intersectionComp f g μ ν) 0 := hGS.2.1 f hfS g hgS hf hg μ ν w hμ hν hlen

lemma IsOperatedGrobnerShirshovBasis.inclusion_congruentMod
    {lt : OperatedWord X → OperatedWord X → Prop} [IsWellOrder (OperatedWord X) lt]
    {S : Set (FreeOperatedAlgebra R X)} (hGS : IsOperatedGrobnerShirshovBasis lt S)
    {f g : FreeOperatedAlgebra R X} (hfS : f ∈ S) (hgS : g ∈ S) (hf : f ≠ 0) (hg : g ≠ 0)
    (q : OperatedContext X) (w : OperatedWord X) (hf_eq : leadingWord lt hf = w)
    (hq_eq : q.substWord (leadingWord lt hg) = w) :
    CongruentMod lt S w (inclusionComp f g q) 0 := hGS.2.2 f hfS g hgS hf hg q w hf_eq hq_eq

/-- The set of `S`-irreducible operated words with respect to `lt`: words not of the form
`q.substWord (leadingWord lt hs)` for any `q : OperatedContext X` and `s ∈ S`. -/
def irrWords (lt : OperatedWord X → OperatedWord X → Prop)
    [IsWellOrder (OperatedWord X) lt] (S : Set (FreeOperatedAlgebra R X)) : Set (OperatedWord X) :=
  { u | ∀ (q : OperatedContext X) (s : FreeOperatedAlgebra R X) (_ : s ∈ S) (hs : s ≠ 0),
    u ≠ q.substWord (leadingWord lt hs) }

@[grind =]
lemma mem_irrWords_iff (lt : OperatedWord X → OperatedWord X → Prop)
    [IsWellOrder (OperatedWord X) lt] (S : Set (FreeOperatedAlgebra R X)) (u : OperatedWord X) :
    u ∈ irrWords lt S ↔
      ∀ (q : OperatedContext X) (s : FreeOperatedAlgebra R X) (_ : s ∈ S) (hs : s ≠ 0),
        u ≠ q.substWord (leadingWord lt hs) := by rfl

/-- Any set of unit-coefficient monomials `{ monomial u 1 | u ∈ U }` over a nontrivial ring `R`
is an operated Gröbner–Shirshov basis with respect to every well-order `lt`, because all
intersection and inclusion compositions vanish identically. -/
theorem isOperatedGrobnerShirshovBasis_monomial_one [Nontrivial R]
    (lt : OperatedWord X → OperatedWord X → Prop) [IsWellOrder (OperatedWord X) lt]
    (U : Set (OperatedWord X)) :
    IsOperatedGrobnerShirshovBasis lt ((fun u ↦ monomial u (1 : R)) '' U) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨u, _, rfl⟩; exact IsMonic.monomial_one lt u
  · rintro _ ⟨u, _, rfl⟩ _ ⟨v, _, rfl⟩ hf hg μ ν w hμ hν _
    rw [leadingWord_monomial lt one_ne_zero] at hμ hν
    have hcomp : intersectionComp (monomial u (1 : R)) (monomial v (1 : R)) μ ν = 0 := by
      rw [intersectionComp_def, monomial_mul_monomial, monomial_mul_monomial, hμ, hν, sub_self]
    rw [hcomp]; exact congruentMod_refl lt _ w 0
  · rintro _ ⟨u, _, rfl⟩ _ ⟨v, _, rfl⟩ hf hg q w hu hv
    rw [leadingWord_monomial lt one_ne_zero] at hu hv
    have hcomp : inclusionComp (monomial u (1 : R)) (monomial v (1 : R)) q = 0 := by
      rw [inclusionComp_def, OperatedContext.subst_monomial, hu, hv, sub_self]
    rw [hcomp]; exact congruentMod_refl lt _ w 0

end Compositions

section CommCompositions

variable {R : Type u} {X : Type v} [CommRing R]

/-- Any element congruent to `0` modulo `(S, w)` belongs to the operated ideal generated by `S`. -/
lemma mem_ideal_span_of_congruentMod_zero
    {lt : OperatedWord X → OperatedWord X → Prop} [IsWellOrder (OperatedWord X) lt]
    {S : Set (FreeOperatedAlgebra R X)} {w : OperatedWord X} {h : FreeOperatedAlgebra R X}
    (hh : CongruentMod lt S w h 0) : h ∈ OperatedIdeal.span R op S := by
  rw [congruentMod_iff, sub_zero] at hh; rw [OperatedIdeal.mem_span_iff]
  refine Submodule.span_mono ?_ hh; rintro _ ⟨q, s, hsS, _, _, rfl⟩; exact ⟨q, s, hsS, rfl⟩

end CommCompositions

end FreeOperatedAlgebra

end PaperLib.OperatedAlgebra
