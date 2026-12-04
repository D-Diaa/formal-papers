module

public import PaperLib.Analysis.Normed.AbsoluteValue.Nonarchimedean
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.FieldTheory.RatFunc.Degree

import PaperLib.RingTheory.Valuation.AlgebraicExtension
import Mathlib.Data.Finsupp.Lex
import Mathlib.GroupTheory.Divisible
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Valuation.Algebraic
import TauCeti.Algebra.Order.AbsoluteValue.FractionRing

/-!
# Chevalley's Extension Theorem and Algebraicity via Nonarchimedean Absolute Values

This module establishes the real-valued nonarchimedean Chevalley extension theorem and the resulting
absolute-value criterion for algebraicity in field extensions:

1. **Positive-characteristic nonarchimedean rigidity**: Every real-valued absolute value on a
   commutative semiring of positive characteristic `p > 0` is nonarchimedean
   (`PaperLib.AbsoluteValue.isNonarchimedean_of_charP`).
2. **Real-additive valuation dictionary**: Explicit inverse correspondence between nonarchimedean
   real-valued absolute values `AbsoluteValue K ℝ` on a field `K` and additive valuations
   `AddValuation K (WithTop ℝ)` via `v x = exp (-(w x).untop)`, preserving `LiesOver`.
3. **Gauss absolute value on multivariate polynomials and rational functions**: For any
   nonarchimedean real-valued absolute value `v` on a commutative ring `R` and any variable type
   `ι`, `PaperLib.MvPolynomial.gaussAbs v hv ι` is a nonarchimedean absolute value extending `v`
   along `MvPolynomial.C`; over any field `K`, `PaperLib.RatFunc.expDegreeAbs K` is the
   exponential-degree nonarchimedean absolute value `exp (intDegree x)` restricting trivially to
   `K` with `expDegreeAbs K RatFunc.X = exp 1 > 1`.
4. **Chevalley extension & algebraicity criterion**: Every nonarchimedean real-valued absolute value
   `v` on a field `K` extends to a nonarchimedean real-valued absolute value `w` on any field
   extension `L / K` (`PaperLib.AbsoluteValue.exists_liesOver_of_isNonarchimedean`). Consequently,
   an element `α : L` is algebraic over `K` if and only if `w α ≤ 1` for every nonarchimedean
   absolute value `w : AbsoluteValue L ℝ` restricting trivially to `K`
   (`PaperLib.isAlgebraic_iff_forall_isNonarchimedean_apply_le_one`).

## Main declarations

* `PaperLib.AbsoluteValue.isNonarchimedean_of_charP`
* `PaperLib.AbsoluteValue.toAddValuation`, `PaperLib.AddValuation.toAbsoluteValue`,
  `PaperLib.AbsoluteValue.exists_liesOver_of_isAlgebraic_of_isNonarchimedean`
* `PaperLib.MvPolynomial.gaussAbs`, `PaperLib.RatFunc.expDegreeAbs`
* `PaperLib.AbsoluteValue.exists_liesOver_of_isNonarchimedean`,
  `PaperLib.isAlgebraic_iff_forall_isNonarchimedean_apply_le_one`,
  `PaperLib.isAlgebraic_iff_forall_isNonarchimedean_liesOver_trivial_apply_le_one`, and
PaperLib.AbsoluteValue.exists_isNonarchimedean_apply_algebraMap_eq_one_and_gt_one_of_transcendental
* `PaperLib.Rat.AbsoluteValue.exists_extension_rat_sqrt_two_padic_two`,
  `PaperLib.RatFunc.not_isAlgebraic_X_via_expDegreeAbs`,
  `PaperLib.Rat.AbsoluteValue.isAlgebraic_sqrt_two_via_absoluteValue`: concrete non-vacuity and
  sharpness witnesses.

## References

* N. Bourbaki, *Commutative Algebra. Chapters 1--7*, Elements of Mathematics, Springer-Verlag,
  Berlin, 1989.
* S. Lang, *Algebra*, Graduate Texts in Mathematics, Vol. 211, Springer-Verlag, New York, 2002.
-/

public section

open scoped NNReal Polynomial

namespace PaperLib

/-! ### 1. Positive-Characteristic Nonarchimedean Rigidity and Ultrametric Helpers -/

namespace AbsoluteValue

section CharP

variable {R : Type*} [CommSemiring R]

/-- Every real-valued absolute value on a commutative semiring of positive characteristic `p ≠ 0`
is nonarchimedean. -/
theorem isNonarchimedean_of_charP (v : AbsoluteValue R ℝ) (p : ℕ) [CharP R p] (hp : p ≠ 0) :
    IsNonarchimedean v := by
  rw [isNonarchimedean_iff_bddAbove_natCast]
  refine ⟨∑ i ∈ Finset.range p, v (i : R), ?_⟩
  rintro _ ⟨n, rfl⟩
  have hmod : (n : R) = ((n % p : ℕ) : R) := CharP.cast_eq_mod R p n
  change v (n : R) ≤ ∑ i ∈ Finset.range p, v (i : R)
  rw [hmod]
  exact Finset.single_le_sum (f := fun i : ℕ ↦ v (i : R))
    (fun i _ ↦ v.nonneg (i : R)) (Finset.mem_range.mpr (Nat.mod_lt n hp.bot_lt))

end CharP

section UltrametricSum

variable {R : Type*} [Ring R]

private lemma isNonarchimedean_apply_add_eq_of_lt {v : AbsoluteValue R ℝ} (hv : IsNonarchimedean v)
    {x y : R} (h : v x < v y) : v (y + x) = v y := by
  refine le_antisymm ((hv y x).trans (max_le le_rfl h.le)) ?_
  have hle : v y ≤ max (v (y + x)) (v (-x)) := by
    simpa [add_neg_cancel_right] using hv (y + x) (-x)
  rw [v.map_neg] at hle
  exact (le_max_iff.mp hle).resolve_right (not_le_of_gt h)

private lemma isNonarchimedean_apply_finset_sum_le {v : AbsoluteValue R ℝ} (hv : IsNonarchimedean v)
    {ι : Type*} (s : Finset ι) (f : ι → R) :
    v (∑ i ∈ s, f i) ≤ NNReal.toReal (s.sup fun i ↦ (⟨v (f i), v.nonneg _⟩ : ℝ≥0)) := by
  classical
  let g : ι → ℝ≥0 := fun i ↦ ⟨v (f i), v.nonneg _⟩
  change v (∑ i ∈ s, f i) ≤ NNReal.toReal (s.sup g)
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    change v (f a + ∑ i ∈ s, f i) ≤ max (v (f a)) (NNReal.toReal (s.sup g))
    exact (hv _ _).trans (max_le (le_max_left _ _) (ih.trans (le_max_right _ _)))

private lemma isNonarchimedean_apply_finset_sum_lt {v : AbsoluteValue R ℝ} (hv : IsNonarchimedean v)
    {ι : Type*} (s : Finset ι) (f : ι → R) {B : ℝ} (hB : 0 < B)
    (h : ∀ i ∈ s, v (f i) < B) : v (∑ i ∈ s, f i) < B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hv _ _).trans_lt (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

end UltrametricSum

/-! ### 2. Dictionary Between Nonarchimedean `AbsoluteValue` and Real `AddValuation` -/

section AddValuationBridge

variable {K : Type*} [Field K]

private noncomputable def toAddValFun (v : AbsoluteValue K ℝ) (x : K) : WithTop ℝ := by
  classical
  exact if x = 0 then (⊤ : WithTop ℝ) else ((-Real.log (v x) : ℝ) : WithTop ℝ)

/-- Convert a nonarchimedean real-valued absolute value `v : AbsoluteValue K ℝ` on a field `K`
into an additive valuation `K → WithTop ℝ` via `x ↦ -Real.log (v x)` for `x ≠ 0` and `⊤` at
`0`. -/
noncomputable def toAddValuation (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) :
    AddValuation K (WithTop ℝ) :=
  _root_.AddValuation.of
    (toAddValFun v)
    (by classical simp [toAddValFun])
    (by classical simp [toAddValFun])
    (fun x y ↦ by
      classical
      by_cases hx : x = 0
      · subst hx; simp [toAddValFun]
      by_cases hy : y = 0
      · subst hy; simp [toAddValFun]
      by_cases hxy : x + y = 0
      · simp [toAddValFun, hxy]
      simp only [toAddValFun, hx, hy, hxy, ↓reduceIte, min_le_iff, WithTop.coe_le_coe,
        neg_le_neg_iff]
      rcases le_max_iff.mp (hv x y) with hle | hle
      · left; exact Real.log_le_log (v.pos hxy) hle
      · right; exact Real.log_le_log (v.pos hxy) hle)
    (fun x y ↦ by
      classical
      by_cases hx : x = 0
      · subst hx; simp [toAddValFun]
      by_cases hy : y = 0
      · subst hy; simp [toAddValFun]
      simp only [toAddValFun, hx, hy, mul_ne_zero hx hy, ↓reduceIte, ← WithTop.coe_add,
        WithTop.coe_inj, v.map_mul, Real.log_mul (v.ne_zero hx) (v.ne_zero hy)]
      ring)

/-- Definitional formula for `AbsoluteValue.toAddValuation`. -/
theorem toAddValuation_apply (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) (x : K) :
    toAddValuation v hv x =
      by classical
        exact if x = 0 then (⊤ : WithTop ℝ) else ((-Real.log (v x) : ℝ) : WithTop ℝ) := by
  classical
  rw [toAddValuation, _root_.AddValuation.of_apply, toAddValFun]

@[simp]
theorem toAddValuation_apply_ne_zero (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    {x : K} (hx : x ≠ 0) :
    toAddValuation v hv x = ((-Real.log (v x) : ℝ) : WithTop ℝ) := by
  classical
  rw [toAddValuation_apply, ite_eq_right hx]

end AddValuationBridge

end AbsoluteValue

namespace AddValuation

variable {K : Type*} [Field K]

private noncomputable def toRealAbsFun (w : AddValuation K (WithTop ℝ)) (x : K) : ℝ := by
  classical
  exact if hx : x = 0 then 0 else Real.exp (-((w x).untop (w.ne_top_iff.mpr hx)))

private lemma toRealAbsFun_mul (w : AddValuation K (WithTop ℝ)) (x y : K) :
    toRealAbsFun w (x * y) = toRealAbsFun w x * toRealAbsFun w y := by
  classical
  by_cases hx : x = 0
  · subst hx; simp [toRealAbsFun]
  by_cases hy : y = 0
  · subst hy; simp [toRealAbsFun]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  simp only [toRealAbsFun, hxy, hx, hy, ↓reduceDIte, ← Real.exp_add]
  congr 1
  have hadd : (w (x * y)).untop (w.ne_top_iff.mpr hxy) =
      (w x).untop (w.ne_top_iff.mpr hx) + (w y).untop (w.ne_top_iff.mpr hy) := by
    rw [← WithTop.coe_inj, WithTop.coe_add, WithTop.coe_untop, WithTop.coe_untop,
      WithTop.coe_untop, w.map_mul]
  rw [hadd]; ring

private lemma toRealAbsFun_add_le_max (w : AddValuation K (WithTop ℝ)) (x y : K) :
    toRealAbsFun w (x + y) ≤ max (toRealAbsFun w x) (toRealAbsFun w y) := by
  classical
  by_cases hxy : x + y = 0
  · simp only [toRealAbsFun, hxy, ↓reduceDIte, le_max_iff]
    left; split_ifs <;> positivity
  by_cases hx : x = 0
  · subst hx; simp [toRealAbsFun]
  by_cases hy : y = 0
  · subst hy; simp [toRealAbsFun]
  simp only [toRealAbsFun, hxy, hx, hy, ↓reduceDIte, le_max_iff, Real.exp_le_exp, neg_le_neg_iff]
  rcases min_le_iff.mp (w.map_add x y) with h | h
  · left; exact WithTop.coe_le_coe.mp (by simpa using h)
  · right; exact WithTop.coe_le_coe.mp (by simpa using h)

/-- Convert any real-valued additive valuation `w : AddValuation K (WithTop ℝ)` on a field `K`
into a nonarchimedean real-valued absolute value via `x ↦ exp (-(w x).untop)`. -/
noncomputable def toAbsoluteValue (w : AddValuation K (WithTop ℝ)) : AbsoluteValue K ℝ where
  toFun := toRealAbsFun w
  map_mul' := toRealAbsFun_mul w
  nonneg' x := by
    classical
    by_cases hx : x = 0
    · simp [toRealAbsFun, hx]
    · simp [toRealAbsFun, hx, Real.exp_nonneg]
  eq_zero' x := by
    classical
    by_cases hx : x = 0
    · simp [toRealAbsFun, hx]
    · simp [toRealAbsFun, hx, (Real.exp_pos _).ne']
  add_le' x y := (toRealAbsFun_add_le_max w x y).trans (max_le_add_of_nonneg
    (by
      classical
      by_cases hx : x = 0
      · simp [toRealAbsFun, hx]
      · simp [toRealAbsFun, hx, Real.exp_nonneg])
    (by
      classical
      by_cases hy : y = 0
      · simp [toRealAbsFun, hy]
      · simp [toRealAbsFun, hy, Real.exp_nonneg]))

/-- Evaluation formula for `AddValuation.toAbsoluteValue` at nonzero elements. -/
@[simp]
theorem toAbsoluteValue_apply_ne_zero (w : AddValuation K (WithTop ℝ)) {x : K} (hx : x ≠ 0) :
    toAbsoluteValue w x = Real.exp (-((w x).untop (w.ne_top_iff.mpr hx))) := by
  classical
  change toRealAbsFun w x = _
  simp [toRealAbsFun, hx]

/-- Every absolute value induced from `AddValuation K (WithTop ℝ)` is nonarchimedean. -/
theorem isNonarchimedean_toAbsoluteValue (w : AddValuation K (WithTop ℝ)) :
    IsNonarchimedean (toAbsoluteValue w) := fun x y ↦
  toRealAbsFun_add_le_max w x y

/-- Round-trip identity `(v.toAddValuation hv).toAbsoluteValue = v`. -/
@[simp]
theorem toAbsoluteValue_toAddValuation (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) :
    toAbsoluteValue (AbsoluteValue.toAddValuation v hv) = v := by
  ext x
  by_cases hx : x = 0
  · simp [hx]
  · rw [toAbsoluteValue_apply_ne_zero _ hx]
    have huntop : ((AbsoluteValue.toAddValuation v hv x).untop
        ((AbsoluteValue.toAddValuation v hv).ne_top_iff.mpr hx)) = -Real.log (v x) := by
      rw [← WithTop.coe_inj, WithTop.coe_untop,
        AbsoluteValue.toAddValuation_apply_ne_zero v hv hx]
    rw [huntop, neg_neg, Real.exp_log (v.pos hx)]

/-- Round-trip identity `w.toAbsoluteValue.toAddValuation _ = w`. -/
@[simp]
theorem toAddValuation_toAbsoluteValue (w : AddValuation K (WithTop ℝ)) :
    AbsoluteValue.toAddValuation (toAbsoluteValue w) (isNonarchimedean_toAbsoluteValue w) =
      w := by
  ext x
  by_cases hx : x = 0
  · simp [hx]
  · rw [AbsoluteValue.toAddValuation_apply_ne_zero _ _ hx, toAbsoluteValue_apply_ne_zero _ hx,
      Real.log_exp, neg_neg, WithTop.coe_untop]

end AddValuation

namespace AbsoluteValue

section AlgebraicExtension

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

/-- **Algebraic Chevalley extension**: every nonarchimedean real-valued absolute value on `K`
extends to a nonarchimedean real-valued absolute value on any algebraic field extension `L / K`. -/
theorem exists_liesOver_of_isAlgebraic_of_isNonarchimedean (v : AbsoluteValue K ℝ)
    (hv : IsNonarchimedean v) :
    ∃ w : AbsoluteValue L ℝ, IsNonarchimedean w ∧ w.LiesOver v := by
  let _ : DivisibleBy ℝ ℕ := AddGroup.divisibleByNatOfDivisibleByInt ℝ
  obtain ⟨w, hw⟩ := _root_.AddValuation.exists_comap_eq_of_isAlgebraic (K := K) (L := L)
    (toAddValuation v hv)
  refine ⟨AddValuation.toAbsoluteValue w, AddValuation.isNonarchimedean_toAbsoluteValue w, ⟨?_⟩⟩
  ext x
  by_cases hx : x = 0
  · simp [hx]
  · have hx' : algebraMap K L x ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K L).injective).mpr hx
    have hwx : w (algebraMap K L x) = toAddValuation v hv x := DFunLike.congr_fun hw x
    have huntop : (w (algebraMap K L x)).untop (w.ne_top_iff.mpr hx') = -Real.log (v x) := by
      rw [← WithTop.coe_inj, WithTop.coe_untop, hwx, toAddValuation_apply_ne_zero v hv hx]
    rw [_root_.AbsoluteValue.under_apply, AddValuation.toAbsoluteValue_apply_ne_zero w hx',
      huntop, neg_neg, Real.exp_log (v.pos hx)]

end AlgebraicExtension

end AbsoluteValue

/-! ### 3. Gauss Absolute Value on `MvPolynomial` and Exponential-Degree Absolute Value on
`RatFunc` -/

namespace MvPolynomial

section GaussAbs

variable {R : Type*} [CommRing R]

private noncomputable def gaussTerm {ι : Type*} (v : AbsoluteValue R ℝ)
    (p : MvPolynomial ι R) (m : ι →₀ ℕ) : ℝ≥0 :=
  ⟨v (p.coeff m), v.nonneg _⟩

private noncomputable def gaussNNReal {ι : Type*} (v : AbsoluteValue R ℝ)
    (p : MvPolynomial ι R) : ℝ≥0 :=
  p.support.sup (gaussTerm v p)

private lemma le_gaussNNReal_coeff {ι : Type*} {v : AbsoluteValue R ℝ} (p : MvPolynomial ι R)
    (m : ι →₀ ℕ) :
    v (p.coeff m) ≤ (gaussNNReal v p : ℝ) := by
  by_cases hm : m ∈ p.support
  · exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := gaussTerm v p) hm)
  · rw [_root_.MvPolynomial.mem_support_iff, not_not] at hm
    simp [hm]

private lemma gaussAbs_mul_aux (v : AbsoluteValue R ℝ) (hv : IsNonarchimedean v) (ι : Type*)
    (p q : MvPolynomial ι R) :
    (gaussNNReal v (p * q) : ℝ) = (gaussNNReal v p : ℝ) * (gaussNNReal v q : ℝ) := by
  classical
  by_cases hp : p = 0
  · subst hp; simp [gaussNNReal]
  by_cases hq : q = 0
  · subst hq; simp [gaussNNReal]
  have hp_sup : p.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, _root_.MvPolynomial.support_eq_empty]
    exact hp
  have hq_sup : q.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, _root_.MvPolynomial.support_eq_empty]
    exact hq
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let Sp : Finset (Lex (ι →₀ ℕ)) :=
    (p.support.filter fun m ↦ gaussTerm v p m = gaussNNReal v p).image toLex
  let Sq : Finset (Lex (ι →₀ ℕ)) :=
    (q.support.filter fun n ↦ gaussTerm v q n = gaussNNReal v q).image toLex
  have hMp_att : ∃ m ∈ p.support, gaussTerm v p m = gaussNNReal v p := by
    obtain ⟨m, hm1, hm2⟩ := Finset.exists_mem_eq_sup p.support hp_sup (gaussTerm v p)
    exact ⟨m, hm1, hm2.symm⟩
  have hMq_att : ∃ n ∈ q.support, gaussTerm v q n = gaussNNReal v q := by
    obtain ⟨n, hn1, hn2⟩ := Finset.exists_mem_eq_sup q.support hq_sup (gaussTerm v q)
    exact ⟨n, hn1, hn2.symm⟩
  have hSp : Sp.Nonempty := by
    obtain ⟨m, hm1, hm2⟩ := hMp_att
    exact ⟨toLex m, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hm1, hm2⟩)⟩
  have hSq : Sq.Nonempty := by
    obtain ⟨n, hn1, hn2⟩ := hMq_att
    exact ⟨toLex n, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hn1, hn2⟩)⟩
  let m₀_lex := Sp.max' hSp
  let n₀_lex := Sq.max' hSq
  let m₀ : ι →₀ ℕ := ofLex m₀_lex
  let n₀ : ι →₀ ℕ := ofLex n₀_lex
  have hm₀_val : v (p.coeff m₀) = (gaussNNReal v p : ℝ) := by
    have h1 := (Finset.mem_image.mp (Sp.max'_mem hSp)).choose_spec
    have hch' := Finset.mem_filter.mp h1.1
    have hinj : (Finset.mem_image.mp (Sp.max'_mem hSp)).choose = m₀ := toLex.injective h1.2
    rw [← hinj]
    exact congrArg NNReal.toReal hch'.2
  have hn₀_val : v (q.coeff n₀) = (gaussNNReal v q : ℝ) := by
    have h1 := (Finset.mem_image.mp (Sq.max'_mem hSq)).choose_spec
    have hch' := Finset.mem_filter.mp h1.1
    have hinj : (Finset.mem_image.mp (Sq.max'_mem hSq)).choose = n₀ := toLex.injective h1.2
    rw [← hinj]
    exact congrArg NNReal.toReal hch'.2
  have hMp_pos : 0 < (gaussNNReal v p : ℝ) := by
    obtain ⟨m, hm1, hm2⟩ := hMp_att
    rw [← hm2]
    exact v.pos (_root_.MvPolynomial.mem_support_iff.mp hm1)
  have hMq_pos : 0 < (gaussNNReal v q : ℝ) := by
    obtain ⟨n, hn1, hn2⟩ := hMq_att
    rw [← hn2]
    exact v.pos (_root_.MvPolynomial.mem_support_iff.mp hn1)
  have hle : (gaussNNReal v (p * q) : ℝ) ≤ (gaussNNReal v p : ℝ) * (gaussNNReal v q : ℝ) := by
    rcases eq_or_ne (p * q) 0 with hpq0 | hpq_ne
    · rw [hpq0, gaussNNReal, _root_.MvPolynomial.support_zero, Finset.sup_empty,
        NNReal.bot_eq_zero, NNReal.coe_zero]
      exact mul_nonneg (gaussNNReal v p).coe_nonneg (gaussNNReal v q).coe_nonneg
    have hpq_sup : (p * q).support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, _root_.MvPolynomial.support_eq_empty]
      exact hpq_ne
    obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup (p * q).support hpq_sup (gaussTerm v (p * q))
    change (gaussNNReal v (p * q) : ℝ) ≤ _
    rw [gaussNNReal, hr]
    change v ((p * q).coeff r) ≤ _
    rw [_root_.MvPolynomial.coeff_mul]
    refine (AbsoluteValue.isNonarchimedean_apply_finset_sum_le hv _ _).trans ?_
    rw [← NNReal.coe_mul]
    refine NNReal.coe_le_coe.mpr (Finset.sup_le fun x _ ↦ ?_)
    change v (p.coeff x.1 * q.coeff x.2) ≤ (gaussNNReal v p : ℝ) * (gaussNNReal v q : ℝ)
    rw [v.map_mul]
    exact mul_le_mul (le_gaussNNReal_coeff p x.1) (le_gaussNNReal_coeff q x.2)
      (v.nonneg _) (gaussNNReal v p).coe_nonneg
  have hge : (gaussNNReal v p : ℝ) * (gaussNNReal v q : ℝ) ≤ (gaussNNReal v (p * q) : ℝ) := by
    refine le_trans ?_ (le_gaussNNReal_coeff (p * q) (m₀ + n₀))
    rw [_root_.MvPolynomial.coeff_mul]
    have hmem : (m₀, n₀) ∈ Finset.antidiagonal (m₀ + n₀) := Finset.mem_antidiagonal.mpr rfl
    rw [← Finset.add_sum_erase _ _ hmem]
    have hlt_other : ∀ x ∈ (Finset.antidiagonal (m₀ + n₀)).erase (m₀, n₀),
        v (p.coeff x.1 * q.coeff x.2) < (gaussNNReal v p : ℝ) * (gaussNNReal v q : ℝ) := by
      intro x hx
      obtain ⟨hx_ne, hx_sum⟩ := Finset.mem_erase.mp hx
      have hsum : x.1 + x.2 = m₀ + n₀ := Finset.mem_antidiagonal.mp hx_sum
      have hx1_ne : x.1 ≠ m₀ := by
        rintro h1
        exact hx_ne (Prod.ext h1 (add_left_cancel (h1 ▸ hsum)))
      rw [v.map_mul]
      rcases lt_trichotomy (toLex x.1) (toLex m₀) with hlt | heq | hgt
      · have hgt2 : toLex n₀ < toLex x.2 := by
          by_contra hnot
          push Not at hnot
          have hadd_lt : toLex (x.1 + x.2) < toLex (m₀ + n₀) := by
            change toLex x.1 + toLex x.2 < toLex m₀ + toLex n₀
            exact add_lt_add_of_lt_of_le hlt hnot
          rw [hsum] at hadd_lt
          exact lt_irrefl _ hadd_lt
        have hq_lt : v (q.coeff x.2) < (gaussNNReal v q : ℝ) := by
          by_cases hx2 : x.2 ∈ q.support
          · have hnot : toLex x.2 ∉ Sq := fun hin ↦ (Sq.le_max' _ hin).not_gt hgt2
            have hne_eq : gaussTerm v q x.2 ≠ gaussNNReal v q := fun heq_nn ↦
              hnot (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx2, heq_nn⟩))
            exact lt_of_le_of_ne (le_gaussNNReal_coeff q x.2)
              (fun h ↦ hne_eq (NNReal.coe_inj.mp h))
          · rw [_root_.MvPolynomial.mem_support_iff, not_not] at hx2
            simpa [hx2] using hMq_pos
        exact mul_lt_mul' (le_gaussNNReal_coeff p x.1) hq_lt (v.nonneg _) hMp_pos
      · exact absurd (toLex.injective heq) hx1_ne
      · have hp_lt : v (p.coeff x.1) < (gaussNNReal v p : ℝ) := by
          by_cases hx1 : x.1 ∈ p.support
          · have hnot : toLex x.1 ∉ Sp := fun hin ↦ (Sp.le_max' _ hin).not_gt hgt
            have hne_eq : gaussTerm v p x.1 ≠ gaussNNReal v p := fun heq_nn ↦
              hnot (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx1, heq_nn⟩))
            exact lt_of_le_of_ne (le_gaussNNReal_coeff p x.1)
              (fun h ↦ hne_eq (NNReal.coe_inj.mp h))
          · rw [_root_.MvPolynomial.mem_support_iff, not_not] at hx1
            simpa [hx1] using hMp_pos
        exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hp_lt (le_gaussNNReal_coeff q x.2)
          (v.nonneg _) hMq_pos
    have hsum_lt := AbsoluteValue.isNonarchimedean_apply_finset_sum_lt hv
      ((Finset.antidiagonal (m₀ + n₀)).erase (m₀, n₀))
      (fun x ↦ p.coeff x.1 * q.coeff x.2) (mul_pos hMp_pos hMq_pos) hlt_other
    rw [← hm₀_val, ← hn₀_val, ← v.map_mul] at hsum_lt ⊢
    rw [AbsoluteValue.isNonarchimedean_apply_add_eq_of_lt hv hsum_lt]
  exact le_antisymm hle hge

/-- The Gauss nonarchimedean real-valued absolute value on `MvPolynomial ι R` induced by a
nonarchimedean absolute value `v` on `R`, assigning to each polynomial the supremum of `v` over its
coefficients. -/
noncomputable def gaussAbs (v : AbsoluteValue R ℝ) (hv : IsNonarchimedean v) (ι : Type*) :
    AbsoluteValue (MvPolynomial ι R) ℝ where
  toFun p := (gaussNNReal v p : ℝ)
  map_mul' p q := gaussAbs_mul_aux v hv ι p q
  nonneg' p := NNReal.coe_nonneg _
  eq_zero' p := by
    rw [NNReal.coe_eq_zero, gaussNNReal, ← NNReal.bot_eq_zero, Finset.sup_eq_bot_iff]
    refine ⟨fun h ↦ ?_, fun h m hm ↦ by simp [h] at hm⟩
    ext m
    by_cases hm : m ∈ p.support
    · have h0 := h m hm
      rw [NNReal.bot_eq_zero, ← NNReal.coe_inj] at h0
      exact v.eq_zero.mp h0
    · exact _root_.MvPolynomial.notMem_support_iff.mp hm
  add_le' p q := by
    change (gaussNNReal v (p + q) : ℝ) ≤ (gaussNNReal v p : ℝ) + (gaussNNReal v q : ℝ)
    refine le_trans ?_ (max_le_add_of_nonneg (gaussNNReal v p).coe_nonneg
      (gaussNNReal v q).coe_nonneg)
    rw [← NNReal.coe_max, NNReal.coe_le_coe, gaussNNReal]
    refine Finset.sup_le fun m _ ↦ NNReal.coe_le_coe.mp ?_
    change v ((p + q).coeff m) ≤ max (gaussNNReal v p : ℝ) (gaussNNReal v q : ℝ)
    rw [show (p + q).coeff m = p.coeff m + q.coeff m from rfl]
    exact (hv _ _).trans (max_le ((le_gaussNNReal_coeff p m).trans (le_max_left _ _))
      ((le_gaussNNReal_coeff q m).trans (le_max_right _ _)))

/-- `MvPolynomial.gaussAbs` is nonarchimedean. -/
theorem isNonarchimedean_gaussAbs (v : AbsoluteValue R ℝ) (hv : IsNonarchimedean v) (ι : Type*) :
    IsNonarchimedean (gaussAbs v hv ι) := by
  intro p q
  change (gaussNNReal v (p + q) : ℝ) ≤ max (gaussNNReal v p : ℝ) (gaussNNReal v q : ℝ)
  rw [← NNReal.coe_max, NNReal.coe_le_coe, gaussNNReal]
  refine Finset.sup_le fun m _ ↦ NNReal.coe_le_coe.mp ?_
  change v ((p + q).coeff m) ≤ max (gaussNNReal v p : ℝ) (gaussNNReal v q : ℝ)
  rw [show (p + q).coeff m = p.coeff m + q.coeff m from rfl]
  exact (hv _ _).trans (max_le ((le_gaussNNReal_coeff p m).trans (le_max_left _ _))
    ((le_gaussNNReal_coeff q m).trans (le_max_right _ _)))

/-- `MvPolynomial.gaussAbs` agrees with `v` on constant polynomials `MvPolynomial.C r`. -/
@[simp]
theorem gaussAbs_C (v : AbsoluteValue R ℝ) (hv : IsNonarchimedean v) (ι : Type*) (r : R) :
    gaussAbs v hv ι (_root_.MvPolynomial.C r) = v r := by
  classical
  by_cases hr : r = 0
  · subst hr; simp
  change (gaussNNReal v (_root_.MvPolynomial.C r) : ℝ) = v r
  rw [gaussNNReal, _root_.MvPolynomial.support_C, ite_eq_right hr, Finset.sup_singleton]
  simp [gaussTerm]
  rfl

/-- `MvPolynomial.gaussAbs` lies over `v` along `MvPolynomial.C`. -/
instance instLiesOverGaussAbs (v : AbsoluteValue R ℝ) (hv : IsNonarchimedean v) (ι : Type*) :
    (gaussAbs v hv ι).LiesOver v :=
  ⟨by ext r; simp [_root_.AbsoluteValue.under_apply]⟩

end GaussAbs

end MvPolynomial

/-! ### 4. Exponential-Degree Absolute Value on `RatFunc` -/

namespace RatFunc

section ExpDegreeAbs

variable (K : Type*) [Field K]

private lemma expDegreeAbs_add_le_max_aux (x y : RatFunc K) :
    (by classical exact if x + y = 0 then (0 : ℝ) else Real.exp (x + y).intDegree) ≤
      max (by classical exact if x = 0 then (0 : ℝ) else Real.exp x.intDegree)
          (by classical exact if y = 0 then (0 : ℝ) else Real.exp y.intDegree) := by
  classical
  by_cases hxy : x + y = 0
  · simp only [hxy, ↓reduceIte]
    exact le_max_of_le_left (by split_ifs <;> positivity)
  · by_cases hx : x = 0
    · simp [hx]
    · by_cases hy : y = 0
      · simp [hy]
      · simp only [hxy, hx, hy, ↓reduceIte]
        rcases le_max_iff.mp (_root_.RatFunc.intDegree_add_le hxy) with hle | hle
        · exact le_max_of_le_left (Real.exp_le_exp.mpr (by exact_mod_cast hle))
        · exact le_max_of_le_right (Real.exp_le_exp.mpr (by exact_mod_cast hle))

/-- The nonarchimedean exponential-degree absolute value on `RatFunc K` sending `0 ↦ 0` and
nonzero `x ↦ Real.exp x.intDegree`, which restricts trivially to `K` and takes value
`Real.exp 1 > 1` on `RatFunc.X`. -/
noncomputable def expDegreeAbs : AbsoluteValue (RatFunc K) ℝ where
  toFun x := by
    classical
    exact if x = 0 then 0 else Real.exp x.intDegree
  map_mul' x y := by
    classical
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hy : y = 0
      · simp [hy]
      · simp [hx, hy, mul_ne_zero hx hy, _root_.RatFunc.intDegree_mul hx hy, ← Real.exp_add]
  nonneg' x := by
    classical
    split_ifs <;> positivity
  eq_zero' x := by
    classical
    split_ifs with hx
    · simp [hx]
    · exact ⟨fun h ↦ (Real.exp_pos _ |>.ne' h).elim, fun h ↦ (hx h).elim⟩
  add_le' x y :=
    (expDegreeAbs_add_le_max_aux K x y).trans
      (max_le_add_of_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity))

/-- Evaluation formula for `RatFunc.expDegreeAbs` at nonzero elements. -/
@[simp, grind =]
theorem expDegreeAbs_of_ne_zero {x : RatFunc K} (hx : x ≠ 0) :
    expDegreeAbs K x = Real.exp x.intDegree := by
  classical
  change (if x = 0 then (0 : ℝ) else Real.exp x.intDegree) = _
  simp [hx]

/-- `RatFunc.expDegreeAbs` is nonarchimedean. -/
theorem isNonarchimedean_expDegreeAbs : IsNonarchimedean (expDegreeAbs K) :=
  expDegreeAbs_add_le_max_aux K

/-- Value of `RatFunc.expDegreeAbs` at `RatFunc.X`: `Real.exp 1`. -/
@[simp, grind =]
theorem expDegreeAbs_X : expDegreeAbs K _root_.RatFunc.X = Real.exp 1 := by
  rw [expDegreeAbs_of_ne_zero K _root_.RatFunc.X_ne_zero, _root_.RatFunc.intDegree_X]
  norm_cast

/-- Value of `RatFunc.expDegreeAbs` on nonzero constants `RatFunc.C c`: `1`. -/
@[grind =]
theorem expDegreeAbs_C {c : K} (hc : c ≠ 0) : expDegreeAbs K (_root_.RatFunc.C c) = 1 := by
  have hc_ne : _root_.RatFunc.C c ≠ (0 : RatFunc K) := by
    rw [← _root_.RatFunc.algebraMap_C]
    exact _root_.RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hc)
  rw [expDegreeAbs_of_ne_zero K hc_ne, _root_.RatFunc.intDegree_C]
  simp

end ExpDegreeAbs

end RatFunc

/-! ### 5. Chevalley Extension Theorem and Algebraicity Criterion -/

namespace AbsoluteValue

section Chevalley

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Chevalley's extension theorem for real-valued nonarchimedean absolute values**: any
nonarchimedean absolute value `v : AbsoluteValue K ℝ` extends along an arbitrary field extension
`L / K` to a nonarchimedean absolute value `w : AbsoluteValue L ℝ` lying over `v`. -/
theorem exists_liesOver_of_isNonarchimedean (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) :
    ∃ w : AbsoluteValue L ℝ, IsNonarchimedean w ∧ w.LiesOver v := by
  classical
  obtain ⟨ι, b, hb⟩ := exists_isTranscendenceBasis' K L
  let R := MvPolynomial ι K
  let F := FractionRing R
  let v_poly : AbsoluteValue R ℝ := MvPolynomial.gaussAbs v hv ι
  have hv_poly : IsNonarchimedean v_poly := MvPolynomial.isNonarchimedean_gaussAbs v hv ι
  let v_frac : AbsoluteValue F ℝ := TauCeti.fractionRingAbsoluteValue F v_poly
  have hv_frac : IsNonarchimedean v_frac :=
    TauCeti.isNonarchimedean_fractionRingAbsoluteValue F v_poly hv_poly
  let fR : R →ₐ[K] L := _root_.MvPolynomial.aeval b
  have hfR_inj : Function.Injective fR := hb.1
  let fF_ring : F →+* L := IsFractionRing.lift hfR_inj
  let fF : F →ₐ[K] L :=
    { fF_ring with
      commutes' := fun c ↦ by
        rw [IsScalarTower.algebraMap_apply K R F]
        change fF_ring (algebraMap R F (algebraMap K R c)) = algebraMap K L c
        rw [IsFractionRing.lift_algebraMap]
        simp [fR] }
  let E : IntermediateField K L := fF.fieldRange
  let e : F ≃ₐ[K] E := AlgEquiv.ofInjectiveField fF
  let v_E : AbsoluteValue E ℝ := v_frac.comp (f := (e.symm : E →+* F)) e.symm.injective
  have hv_E : IsNonarchimedean v_E := fun x y ↦ by
    change v_frac (e.symm (x + y)) ≤ max (v_frac (e.symm x)) (v_frac (e.symm y))
    rw [map_add]
    exact hv_frac _ _
  have hv_E_over : v_E.LiesOver v := ⟨by
    ext c
    rw [_root_.AbsoluteValue.under_apply]
    change v_frac (e.symm (algebraMap K E c)) = v c
    have h_alg : algebraMap K E c = e (algebraMap K F c) := (e.commutes c).symm
    rw [h_alg, AlgEquiv.symm_apply_apply]
    change TauCeti.fractionRingAbsoluteValue F v_poly
        (algebraMap R F (_root_.MvPolynomial.C c)) = v c
    rw [TauCeti.fractionRingAbsoluteValue_algebraMap]
    exact MvPolynomial.gaussAbs_C v hv ι c⟩
  have hle : Algebra.adjoin K (Set.range b) ≤ E.toSubalgebra := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨algebraMap R F (_root_.MvPolynomial.X i), by
      change fF_ring (algebraMap R F (_root_.MvPolynomial.X i)) = b i
      rw [IsFractionRing.lift_algebraMap]
      exact _root_.MvPolynomial.aeval_X b i⟩
  have halg_adjoin : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range b)) L := hb.isAlgebraic
  have halg_E : Algebra.IsAlgebraic E L := by
    let : Algebra (Algebra.adjoin K (Set.range b)) E := (Subalgebra.inclusion hle).toAlgebra
    have : IsScalarTower (Algebra.adjoin K (Set.range b)) E L :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact Algebra.IsAlgebraic.extendScalars (Subalgebra.inclusion_injective hle)
  obtain ⟨w, hw, hw_over⟩ :=
    exists_liesOver_of_isAlgebraic_of_isNonarchimedean (K := E) (L := L) v_E hv_E
  exact ⟨w, hw, _root_.AbsoluteValue.LiesOver.trans v v_E w⟩

/-- If `α : L` is transcendental over `K`, there exists a nonarchimedean real-valued absolute value
on `L` restricting trivially to `K` (`∀ c ≠ 0, w (algebraMap K L c) = 1`) with `w α > 1`. -/
theorem exists_isNonarchimedean_apply_algebraMap_eq_one_and_gt_one_of_transcendental
    {α : L} (hα : Transcendental K α) :
    ∃ w : AbsoluteValue L ℝ, IsNonarchimedean w ∧
      (∀ c : K, c ≠ 0 → w (algebraMap K L c) = 1) ∧ 1 < w α := by
  classical
  let f : K[X] →ₐ[K] L := Polynomial.aeval α
  have hf_inj : Function.Injective f := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro p hp
    by_contra hp0
    exact hα ⟨p, hp0, hp⟩
  let g_ring : RatFunc K →+* L := IsFractionRing.lift hf_inj
  let g : RatFunc K →ₐ[K] L :=
    { g_ring with
      commutes' := fun c ↦ by
        rw [_root_.RatFunc.algebraMap_eq_C, ← _root_.RatFunc.algebraMap_C]
        change g_ring (algebraMap K[X] (RatFunc K) (Polynomial.C c)) = algebraMap K L c
        rw [IsFractionRing.lift_algebraMap]
        simp [f] }
  let E : IntermediateField K L := g.fieldRange
  let e : RatFunc K ≃ₐ[K] E := AlgEquiv.ofInjectiveField g
  let v_E : AbsoluteValue E ℝ :=
    (RatFunc.expDegreeAbs K).comp (f := (e.symm : E →+* RatFunc K)) e.symm.injective
  have hv_E : IsNonarchimedean v_E := fun x y ↦ by
    change RatFunc.expDegreeAbs K (e.symm (x + y)) ≤
      max (RatFunc.expDegreeAbs K (e.symm x)) (RatFunc.expDegreeAbs K (e.symm y))
    rw [map_add]
    exact RatFunc.isNonarchimedean_expDegreeAbs K _ _
  obtain ⟨w, hw, hw_over⟩ :=
    exists_liesOver_of_isNonarchimedean (K := E) (L := L) v_E hv_E
  refine ⟨w, hw, fun c hc ↦ ?_, ?_⟩
  · have h_eq : algebraMap K L c = algebraMap E L (algebraMap K E c) := rfl
    rw [h_eq, ← _root_.AbsoluteValue.under_apply (K := E) w (algebraMap K E c), hw_over.under_eq]
    change RatFunc.expDegreeAbs K (e.symm (algebraMap K E c)) = 1
    have h_alg : algebraMap K E c = e (_root_.RatFunc.C c) := by
      ext
      change algebraMap K L c = g (_root_.RatFunc.C c)
      rw [← _root_.RatFunc.algebraMap_eq_C, g.commutes]
    rw [h_alg, AlgEquiv.symm_apply_apply, RatFunc.expDegreeAbs_C K hc]
  · have hα_mem : α ∈ E := ⟨_root_.RatFunc.X, by
      change g_ring (algebraMap K[X] (RatFunc K) Polynomial.X) = α
      rw [IsFractionRing.lift_algebraMap]
      simp [f]⟩
    have hα_eq : α = algebraMap E L ⟨α, hα_mem⟩ := rfl
    rw [hα_eq, ← _root_.AbsoluteValue.under_apply (K := E) w ⟨α, hα_mem⟩, hw_over.under_eq]
    change 1 < RatFunc.expDegreeAbs K (e.symm ⟨α, hα_mem⟩)
    have hX_eq : (⟨α, hα_mem⟩ : E) = e _root_.RatFunc.X := by
      ext
      change α = g_ring (algebraMap K[X] (RatFunc K) Polynomial.X)
      rw [IsFractionRing.lift_algebraMap]
      simp [f]
    rw [hX_eq, AlgEquiv.symm_apply_apply, RatFunc.expDegreeAbs_X]
    simp

end Chevalley

end AbsoluteValue

section Criterion

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Algebraicity via nonarchimedean absolute values**: in an arbitrary field extension `L / K`, an
element `α : L` is algebraic over `K` if and only if `w α ≤ 1` for every nonarchimedean
real-valued absolute value `w : AbsoluteValue L ℝ` that restricts trivially to `K`. -/
theorem isAlgebraic_iff_forall_isNonarchimedean_apply_le_one (α : L) :
    IsAlgebraic K α ↔
      ∀ w : AbsoluteValue L ℝ, IsNonarchimedean w →
        (∀ c : K, c ≠ 0 → w (algebraMap K L c) = 1) → w α ≤ 1 := by
  constructor
  · intro hα w hw htriv
    by_contra hgt
    push Not at hgt
    obtain ⟨p, hp0, hpeval⟩ := hα
    let d := p.natDegree
    have h_lc : p.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    have h0 : p.aeval α = 0 := hpeval
    have hsplit : Polynomial.aeval α p =
        algebraMap K L (p.coeff d) * α ^ d +
          ∑ i ∈ Finset.range d, algebraMap K L (p.coeff i) * α ^ i := by
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, add_comm]
      simp [d, Algebra.smul_def]
    rw [hsplit] at h0
    have hdom : w (algebraMap K L (p.coeff d) * α ^ d) = w α ^ d := by
      rw [w.map_mul, htriv (p.coeff d) h_lc, one_mul, w.map_pow]
    have hrest :
        w (∑ i ∈ Finset.range d, algebraMap K L (p.coeff i) * α ^ i) < w α ^ d := by
      refine AbsoluteValue.isNonarchimedean_apply_finset_sum_lt hw _ _
        (pow_pos (zero_lt_one.trans hgt) d) fun i hi ↦ ?_
      have hid : i < d := Finset.mem_range.mp hi
      rw [w.map_mul, w.map_pow]
      by_cases hci : p.coeff i = 0
      · simp [hci, pow_pos (zero_lt_one.trans hgt) d]
      · rw [htriv (p.coeff i) hci, one_mul]
        exact pow_lt_pow_right₀ hgt hid
    have h_eq : w (algebraMap K L (p.coeff d) * α ^ d +
        ∑ i ∈ Finset.range d, algebraMap K L (p.coeff i) * α ^ i) = w α ^ d := by
      rw [← hdom]
      exact AbsoluteValue.isNonarchimedean_apply_add_eq_of_lt hw (hdom ▸ hrest)
    rw [h0, w.map_zero] at h_eq
    exact (pow_pos (zero_lt_one.trans hgt) d).ne h_eq
  · intro hbound
    by_contra hnot
    obtain ⟨w, hw, htriv, hgt⟩ :=
      AbsoluteValue.exists_isNonarchimedean_apply_algebraMap_eq_one_and_gt_one_of_transcendental
        hnot
    exact (hbound w hw htriv).not_gt hgt

/-- `LiesOver AbsoluteValue.trivial` form of
`isAlgebraic_iff_forall_isNonarchimedean_apply_le_one`. -/
theorem isAlgebraic_iff_forall_isNonarchimedean_liesOver_trivial_apply_le_one [DecidableEq K]
    (α : L) :
    IsAlgebraic K α ↔
      ∀ w : AbsoluteValue L ℝ, IsNonarchimedean w →
        w.LiesOver (_root_.AbsoluteValue.trivial : AbsoluteValue K ℝ) → w α ≤ 1 := by
  rw [isAlgebraic_iff_forall_isNonarchimedean_apply_le_one]
  constructor
  · intro h w hw hlo
    exact h w hw fun c hc ↦ by
      rw [← _root_.AbsoluteValue.under_apply (K := K) w c, hlo.under_eq,
        _root_.AbsoluteValue.trivial_apply hc]
  · intro h w hw htriv
    refine h w hw ⟨?_⟩
    ext c
    by_cases hc : c = 0
    · simp [hc]
    · simp [_root_.AbsoluteValue.under_apply, htriv c hc, _root_.AbsoluteValue.trivial_apply hc]

end Criterion

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete Chevalley extension witness: the `2`-adic absolute value on `ℚ` extends to a
nonarchimedean absolute value on `SplittingField (Polynomial.X ^ 2 - 2 : ℚ[X])`. -/
theorem Rat.AbsoluteValue.exists_extension_rat_sqrt_two_padic_two :
    ∃ w : AbsoluteValue (Polynomial.X ^ 2 - 2 : ℚ[X]).SplittingField ℝ,
      IsNonarchimedean w ∧ w.LiesOver (_root_.Rat.AbsoluteValue.padic 2) :=
  AbsoluteValue.exists_liesOver_of_isNonarchimedean (_root_.Rat.AbsoluteValue.padic 2)
    (Rat.AbsoluteValue.isNonarchimedean_padic 2)

/-- Concrete non-algebraicity witness via `RatFunc.expDegreeAbs`: `RatFunc.X` fails the
nonarchimedean unit-ball criterion over `ℚ` and hence is not algebraic over `ℚ`. -/
theorem RatFunc.not_isAlgebraic_X_via_expDegreeAbs :
    ¬ IsAlgebraic ℚ (_root_.RatFunc.X : RatFunc ℚ) := by
  rw [isAlgebraic_iff_forall_isNonarchimedean_apply_le_one]
  push Not
  refine ⟨RatFunc.expDegreeAbs ℚ, RatFunc.isNonarchimedean_expDegreeAbs ℚ, fun c hc ↦ ?_, ?_⟩
  · simpa [_root_.RatFunc.algebraMap_eq_C] using RatFunc.expDegreeAbs_C ℚ hc
  · rw [RatFunc.expDegreeAbs_X]
    exact Real.one_lt_exp_iff.mpr one_pos

/-- Concrete positive algebraicity witness via
`isAlgebraic_iff_forall_isNonarchimedean_apply_le_one`: any root of `X ^ 2 - 2` in an extension
of `ℚ` has `w α ≤ 1` for every nonarchimedean absolute value restricting trivially to `ℚ`. -/
theorem Rat.AbsoluteValue.isAlgebraic_sqrt_two_via_absoluteValue
    {L : Type*} [Field L] [Algebra ℚ L] {α : L} (hα : α ^ 2 = 2)
    (w : AbsoluteValue L ℝ) (hw : IsNonarchimedean w)
    (htriv : ∀ c : ℚ, c ≠ 0 → w (algebraMap ℚ L c) = 1) :
    w α ≤ 1 := by
  have halg : IsAlgebraic ℚ α :=
    ⟨Polynomial.X ^ 2 - Polynomial.C 2,
      (Polynomial.monic_X_pow_sub_C (2 : ℚ) (by norm_num)).ne_zero,
      by simp [hα]⟩
  exact (isAlgebraic_iff_forall_isNonarchimedean_apply_le_one α).mp halg w hw htriv

end Witnesses

end PaperLib
