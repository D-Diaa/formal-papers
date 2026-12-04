module

public import PaperLib.FieldTheory.Transcendence.Ruled
public import Mathlib.NumberTheory.Cyclotomic.Basic

import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.FLT.Polynomial
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.FieldTheory.Kummer.Cyclic

/-!
# Kummer Radical Curve Dichotomy and Non-Ruled Radical Curves

This module establishes the prime-degree Kummer radical curve dichotomy over `k⟮X⟯` and proves
unconditional polynomial Fermat--Catalan non-ruledness criteria and exactness of constants for
prime-degree binomial and consecutive-monomial radical curve function fields:

- General prime-degree Kummer radical curve dichotomy
  (`PaperLib.IntermediateField.trdeg_eq_one_of_pow_eq_mem_adjoin_X`,
  `PaperLib.IntermediateField.eq_adjoin_X_or_finrank_eq_prime_of_pow_eq`,
  `PaperLib.IntermediateField.finrank_eq_prime_and_isGalois_of_pow_eq_of_not_isRuled`): when `k`
  contains a primitive `p`-th root of unity (`p` prime), `X : K` is transcendental over `k`,
  `y ^ p = bX` for `bX ∈ k⟮X⟯`, and `K = k(X, y)`, either `bX` is a `p`-th power in `k⟮X⟯` (so
  `y ∈ k⟮X⟯`, `k⟮X⟯ = ⊤`, and `K / k` is purely transcendental and ruled) or `bX` is not a `p`-th
  power in `k⟮X⟯` (so `[K : k⟮X⟯] = p` and `K / k⟮X⟯` is Galois, with `IsIntegrallyClosedIn k K`
  and `algebraicClosure k K = ⊥` whenever `K / k` is not ruled).
- Polynomial Fermat--Catalan (`Polynomial.flt_catalan`) obstructions proving full degree,
  Galoisness over `k⟮X⟯`, exactness of constants, and non-ruledness for odd-prime binomial radical
  curves `y ^ p = a X ^ p + c` (`*_of_pow_eq_binomial`) and prime-degree consecutive-monomial
  radical curves `y ^ p = a_n X ^ n + a_succ X ^ (n + 1)` (`1 ≤ n ≤ p - 2`,
  `*_of_pow_eq_consecutive_monomials`).
- Concrete cyclotomic function-field examples over `CyclotomicField 3 ℚ` (`y ^ 3 = X ^ 3 + 1`) and
  `CyclotomicField 5 ℚ` (`y ^ 5 = X ^ 2 + X ^ 3`).

## Main declarations

- `PaperLib.IntermediateField.trdeg_eq_one_of_pow_eq_mem_adjoin_X`,
  `PaperLib.IntermediateField.eq_adjoin_X_or_finrank_eq_prime_of_pow_eq`,
  `PaperLib.IntermediateField.finrank_eq_prime_and_isGalois_of_pow_eq_of_not_isRuled`:
  transcendence degree one, prime-degree Kummer radical curve dichotomy, and non-ruled Kummer
  consequences.
- `PaperLib.IntermediateField.finrank_adjoin_X_of_pow_eq_binomial`,
  `PaperLib.IntermediateField.isGalois_adjoin_X_of_pow_eq_binomial`,
  `PaperLib.IntermediateField.not_isRuled_of_pow_eq_binomial`,
  `PaperLib.IntermediateField.isIntegrallyClosedIn_of_pow_eq_binomial`,
  `PaperLib.IntermediateField.algebraicClosure_eq_bot_of_pow_eq_binomial`,
  `PaperLib.IntermediateField.finrank_and_isGalois_and_not_isRuled_of_pow_eq_binomial`: odd-prime
  binomial radical curve theory.
- `PaperLib.IntermediateField.finrank_adjoin_X_of_pow_eq_consecutive_monomials`,
  `PaperLib.IntermediateField.isGalois_adjoin_X_of_pow_eq_consecutive_monomials`,
  `PaperLib.IntermediateField.not_isRuled_of_pow_eq_consecutive_monomials`,
  `PaperLib.IntermediateField.isIntegrallyClosedIn_of_pow_eq_consecutive_monomials`,
  `PaperLib.IntermediateField.algebraicClosure_eq_bot_of_pow_eq_consecutive_monomials`,
  `PaperLib.IntermediateField.finrank_and_isGalois_and_not_isRuled_of_pow_eq_consecutive_monomials`:
  prime-degree consecutive-monomial radical curve theory.
- `PaperLib.CyclotomicField.CubicFermatFunctionField`,
  `PaperLib.CyclotomicField.irreducible_cubicFermatPoly`,
  `PaperLib.CyclotomicField.not_isRuled_cubicFermatFunctionField`,
  `PaperLib.CyclotomicField.cubicFermatFunctionField_cyclotomicThree`,
  `PaperLib.CyclotomicField.QuinticConsecutiveFunctionField`,
  `PaperLib.CyclotomicField.irreducible_quinticConsecutivePoly`,
  `PaperLib.CyclotomicField.quinticConsecutiveFunctionField_cyclotomicFive`: concrete cyclotomic
  function-field examples.
-/

public section

open _root_.IntermediateField _root_.Polynomial
open scoped Cardinal _root_.IntermediateField

namespace PaperLib

section KummerRadicalDichotomy

private lemma adjoin_y_over_adjoin_X_eq_top
    {k K : Type*} [Field k] [Field K] [Algebra k K] {X y : K}
    (hK : _root_.IntermediateField.adjoin k {X, y} = ⊤) :
    (k⟮X⟯ : _root_.IntermediateField k K)⟮y⟯ = ⊤ := by
  apply _root_.IntermediateField.restrictScalars_injective k
  rw [_root_.IntermediateField.adjoin_simple_adjoin_simple,
    _root_.IntermediateField.restrictScalars_top]
  exact hK

private lemma algebraicClosure_eq_bot_of_isIntegrallyClosedIn
    {k K : Type*} [Field k] [Field K] [Algebra k K] (hex : IsIntegrallyClosedIn k K) :
    algebraicClosure k K = ⊥ := by
  let _ := hex
  exact eq_bot_iff.mpr fun x hx ↦
    _root_.IntermediateField.mem_bot.mpr
      (IsIntegrallyClosedIn.isIntegral_iff.mp (mem_algebraicClosure_iff'.mp hx))

/-- Any field extension `K = k(X, y)` generated over `k` by a transcendental element `X` and an
element `y` satisfying `y ^ p = (bX : K)` (`0 < p`, `bX : ↥k⟮X⟯`) has transcendence degree
`Algebra.trdeg k K = 1`. -/
theorem IntermediateField.trdeg_eq_one_of_pow_eq_mem_adjoin_X
    {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} (hp : 0 < p)
    {X y : K} (hX : Transcendental k X) {bX : ↥(k⟮X⟯ : _root_.IntermediateField k K)}
    (hy : y ^ p = (bX : K)) (hK : _root_.IntermediateField.adjoin k {X, y} = ⊤) :
    _root_.Algebra.trdeg k K = 1 := by
  have hadj : (k⟮X⟯ : _root_.IntermediateField k K)⟮y⟯ = ⊤ := adjoin_y_over_adjoin_X_eq_top hK
  have hint : IsIntegral ↥(k⟮X⟯ : _root_.IntermediateField k K) y :=
    ⟨Polynomial.X ^ p - C bX, monic_X_pow_sub_C bX hp.ne', by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, _root_.IntermediateField.algebraMap_apply, hy, sub_self]⟩
  have hfin_adj : FiniteDimensional ↥(k⟮X⟯ : _root_.IntermediateField k K)
      ↥((k⟮X⟯ : _root_.IntermediateField k K)⟮y⟯) :=
    _root_.IntermediateField.adjoin.finiteDimensional hint
  rw [hadj] at hfin_adj
  have hfin : FiniteDimensional ↥(k⟮X⟯ : _root_.IntermediateField k K) K :=
    (_root_.IntermediateField.topEquiv (F := ↥(k⟮X⟯ : _root_.IntermediateField k K))
      (E := K)).toLinearEquiv.finiteDimensional
  have halg : _root_.Algebra.IsAlgebraic ↥(k⟮X⟯ : _root_.IntermediateField k K) K := inferInstance
  have hi : AlgebraicIndependent k ((↑) : ({X} : Set K) → K) :=
    (algebraicIndependent_singleton_iff ⟨X, rfl⟩).mpr hX
  have hb : IsTranscendenceBasis k ((↑) : ({X} : Set K) → K) :=
    hi.isTranscendenceBasis_iff_isAlgebraic.mpr
      (by rw [Subtype.range_val, ← _root_.IntermediateField.isAlgebraic_adjoin_iff_top]; exact halg)
  simpa using hb.cardinalMk_eq_trdeg.symm

/-- Prime-degree Kummer radical curve dichotomy: when `p` is prime, `k` contains a primitive `p`-th
root of unity, `X : K` is transcendental over `k`, `y ^ p = (bX : K)` for `bX : ↥k⟮X⟯`, and
`K = k(X, y)`, either `bX` is a `p`-th power in `k⟮X⟯` (so `y ∈ k⟮X⟯`, `k⟮X⟯ = ⊤`, and `K / k` is
purely transcendental and ruled) or `bX` is not a `p`-th power in `k⟮X⟯` (so `[K : k⟮X⟯] = p` and
`K / k⟮X⟯` is Galois). -/
theorem IntermediateField.eq_adjoin_X_or_finrank_eq_prime_of_pow_eq
    {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} (hp : p.Prime)
    (hζ : ∃ ζ : k, IsPrimitiveRoot ζ p) {X y : K} (hX : Transcendental k X)
    {bX : ↥(k⟮X⟯ : _root_.IntermediateField k K)} (hy : y ^ p = (bX : K))
    (hK : _root_.IntermediateField.adjoin k {X, y} = ⊤) :
    ((∃ z : ↥(k⟮X⟯ : _root_.IntermediateField k K), z ^ p = bX) ∧
        y ∈ (k⟮X⟯ : _root_.IntermediateField k K) ∧
        (k⟮X⟯ : _root_.IntermediateField k K) = ⊤ ∧
        Algebra.IsPurelyTranscendental k K ∧
        Algebra.IsRuled k K) ∨
      ((∀ z : ↥(k⟮X⟯ : _root_.IntermediateField k K), z ^ p ≠ bX) ∧
        Module.finrank ↥(k⟮X⟯ : _root_.IntermediateField k K) K = p ∧
        IsGalois ↥(k⟮X⟯ : _root_.IntermediateField k K) K) := by
  obtain ⟨ζ, hζ⟩ := hζ
  have : NeZero p := ⟨hp.ne_zero⟩
  let E : _root_.IntermediateField k K := k⟮X⟯
  by_cases hpow : ∃ z : E, z ^ p = bX
  · left
    obtain ⟨z, hz⟩ := hpow
    have hy_mem : y ∈ E := by
      rcases eq_or_ne bX 0 with hb0 | hb0
      · have hy0 : y = 0 := (pow_eq_zero_iff hp.ne_zero).mp (by simpa [hb0] using hy)
        rw [hy0]; exact zero_mem E
      · have hbK0 : (bX : K) ≠ 0 := Subtype.coe_ne_coe.mpr hb0
        have hz_pow : (z : K) ^ p = (bX : K) := by
          simpa using congrArg (Subtype.val : E → K) hz
        have hzK0 : (z : K) ≠ 0 := fun h0 ↦ hbK0 (by rw [← hz_pow, h0, zero_pow hp.ne_zero])
        have hdiv_pow : (y / (z : K)) ^ p = 1 := by
          rw [div_pow, hy, hz_pow, div_self hbK0]
        have hζK : IsPrimitiveRoot (algebraMap k K ζ) p :=
          hζ.map_of_injective (algebraMap k K).injective
        obtain ⟨i, -, hi⟩ := hζK.eq_pow_of_pow_eq_one hdiv_pow
        have hy_eq : y = algebraMap k K (ζ ^ i) * (z : K) := by
          rw [map_pow, hi, div_mul_cancel₀ _ hzK0]
        rw [hy_eq]
        exact mul_mem (E.algebraMap_mem _) z.2
    have hE_top : E = ⊤ :=
      top_unique <| hK ▸ _root_.IntermediateField.adjoin_le_iff.mpr
        (Set.insert_subset_iff.mpr ⟨_root_.IntermediateField.mem_adjoin_simple_self k X,
          Set.singleton_subset_iff.mpr hy_mem⟩)
    have hpt : Algebra.IsPurelyTranscendental k K :=
      Algebra.IsPurelyTranscendental.of_algebraicIndependent (X := fun _ : Unit ↦ X)
        (algebraicIndependent_unique_type_iff.mpr hX) (by rwa [Set.range_const])
    exact ⟨⟨z, hz⟩, hy_mem, hE_top, hpt, hpt.isRuled⟩
  · right
    have hnopow : ∀ z : E, z ^ p ≠ bX := not_exists.mp hpow
    have hζE : IsPrimitiveRoot (algebraMap k E ζ) p :=
      hζ.map_of_injective (algebraMap k E).injective
    have hgen : E⟮y⟯ = ⊤ := adjoin_y_over_adjoin_X_eq_top hK
    have hyE : y ^ p = algebraMap E K bX := hy
    refine ⟨hnopow,
      TauCeti.finrank_eq_of_pow_eq_of_adjoin_eq_top hζE ?_ hyE hgen,
      TauCeti.isGalois_of_pow_eq_of_adjoin_eq_top hζE hyE hgen⟩
    rintro q hq hqp c
    obtain rfl := (hp.dvd_iff_eq hq.ne_one).mp hqp
    exact hnopow c

/-- Non-ruled prime-degree Kummer radical curves: if `p` is prime, `k` contains a primitive `p`-th
root of unity, `X : K` is transcendental over `k`, `y ^ p = (bX : K)` for `bX : ↥k⟮X⟯`,
`K = k(X, y)`, and `K / k` is not ruled, then `[K : k⟮X⟯] = p`, `K / k⟮X⟯` is Galois, `k` is
integrally closed in `K`, and `algebraicClosure k K = ⊥`. -/
theorem IntermediateField.finrank_eq_prime_and_isGalois_of_pow_eq_of_not_isRuled
    {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} (hp : p.Prime)
    (hζ : ∃ ζ : k, IsPrimitiveRoot ζ p) {X y : K} (hX : Transcendental k X)
    {bX : ↥(k⟮X⟯ : _root_.IntermediateField k K)} (hy : y ^ p = (bX : K))
    (hK : _root_.IntermediateField.adjoin k {X, y} = ⊤) (hnot : ¬ Algebra.IsRuled k K) :
    Module.finrank ↥(k⟮X⟯ : _root_.IntermediateField k K) K = p ∧
      IsGalois ↥(k⟮X⟯ : _root_.IntermediateField k K) K ∧
      IsIntegrallyClosedIn k K ∧
      algebraicClosure k K = ⊥ := by
  rcases IntermediateField.eq_adjoin_X_or_finrank_eq_prime_of_pow_eq hp hζ hX hy hK with
    ⟨-, -, -, -, hruled⟩ | ⟨-, hfin, hgal⟩
  · exact False.elim (hnot hruled)
  · have hex : IsIntegrallyClosedIn k K :=
      IntermediateField.isIntegrallyClosedIn_of_finrank_adjoin_X_prime_of_not_isRuled
        hp hX hfin hnot
    exact ⟨hfin, hgal, hex, algebraicClosure_eq_bot_of_isIntegrallyClosedIn hex⟩

end KummerRadicalDichotomy

section RadicalCurvesAndPolynomialFLT

private lemma finrank_adjoin_X_eq_of_not_pow_ratFunc
    {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} (hp : p.Prime)
    {X y : K} (hX : Transcendental k X) {f : k[X]}
    (hnopow : ∀ r : _root_.RatFunc k, r ^ p ≠ algebraMap k[X] (_root_.RatFunc k) f)
    (hy : y ^ p = aeval X f) (hK : _root_.IntermediateField.adjoin k {X, y} = ⊤) :
    Module.finrank ↥(k⟮X⟯ : _root_.IntermediateField k K) K = p := by
  let φ : _root_.RatFunc k ≃ₐ[k] ↥(k⟮X⟯ : _root_.IntermediateField k K) :=
    _root_.RatFunc.algEquivOfTranscendental X hX
  let b : ↥(k⟮X⟯ : _root_.IntermediateField k K) := φ (algebraMap k[X] (_root_.RatFunc k) f)
  have hb_val : (b : K) = aeval X f := by simp [b, φ]
  have hirr : Irreducible (Polynomial.X ^ p - C b) :=
    irreducible_X_pow_sub_C_of_prime hp fun c hc ↦
      hnopow (φ.symm c) (by rw [← map_pow, hc, φ.symm_apply_apply])
  have hmon : (Polynomial.X ^ p - C b).Monic := monic_X_pow_sub_C b hp.ne_zero
  have haev : aeval y (Polynomial.X ^ p - C b) = 0 := by
    rw [map_sub, aeval_X_pow, aeval_C, _root_.IntermediateField.algebraMap_apply, hb_val, hy,
      sub_self]
  have hmin : minpoly ↥(k⟮X⟯ : _root_.IntermediateField k K) y = Polynomial.X ^ p - C b :=
    (minpoly.eq_of_irreducible_of_monic hirr haev hmon).symm
  let eK : ↥((k⟮X⟯ : _root_.IntermediateField k K)⟮y⟯) ≃ₐ[↥(k⟮X⟯ : _root_.IntermediateField k K)]
      K :=
    (_root_.IntermediateField.equivOfEq (adjoin_y_over_adjoin_X_eq_top hK)).trans
      _root_.IntermediateField.topEquiv
  rw [← eK.toLinearEquiv.finrank_eq, _root_.IntermediateField.adjoin.finrank ⟨_, hmon, haev⟩, hmin,
    natDegree_X_pow_sub_C]

private lemma isGalois_adjoin_X_of_pow_eq_mem
    {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ}
    (hp : p.Prime) (hζ : ∃ ζ : k, IsPrimitiveRoot ζ p) {X y : K}
    {b : ↥(k⟮X⟯ : _root_.IntermediateField k K)} (hy : y ^ p = (b : K))
    (hK : _root_.IntermediateField.adjoin k {X, y} = ⊤) :
    IsGalois ↥(k⟮X⟯ : _root_.IntermediateField k K) K := by
  obtain ⟨ζ, hζ⟩ := hζ
  have : NeZero p := ⟨hp.ne_zero⟩
  exact TauCeti.isGalois_of_pow_eq_of_adjoin_eq_top (b := b)
    (hζ.map_of_injective (algebraMap k ↥(k⟮X⟯ : _root_.IntermediateField k K)).injective)
    hy (adjoin_y_over_adjoin_X_eq_top hK)

private lemma eq_of_monic_of_dvd_of_dvd {F : Type*} [Field F] {f g : F[X]}
    (hf : f.Monic) (hg : g.Monic) (hfg : f ∣ g) (hgf : g ∣ f) : f = g := by
  obtain ⟨u, rfl⟩ := hfg
  obtain ⟨v, hv⟩ := hgf
  have huv1 : u * v = 1 :=
    mul_left_cancel₀ hf.ne_zero (by rw [← mul_assoc, ← hv, mul_one])
  have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at huv1
  have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at huv1
  have hdeg_u : u.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree huv1
    rw [Polynomial.natDegree_mul hu0 hv0, Polynomial.natDegree_one] at hdeg; omega
  have hu_eq : u = C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg_u
  rw [hu_eq] at hg ⊢
  have hc1 : u.coeff 0 = 1 := by
    have hlead : (f * C (u.coeff 0)).leadingCoeff = 1 := hg.leadingCoeff
    rwa [Polynomial.leadingCoeff_mul, hf.leadingCoeff, one_mul, Polynomial.leadingCoeff_C] at hlead
  rw [hc1, map_one, mul_one]

private lemma num_pow_eq_of_ratFunc_pow_eq_algebraMap {F : Type*} [Field F] {r : _root_.RatFunc F}
    {f : F[X]} {p : ℕ} (hr : r ^ p = algebraMap F[X] (_root_.RatFunc F) f) :
    r.num ^ p = f := by
  have hr_div :
      (algebraMap F[X] (_root_.RatFunc F) r.num / algebraMap F[X] (_root_.RatFunc F) r.denom) ^ p =
        algebraMap F[X] (_root_.RatFunc F) f := by rwa [_root_.RatFunc.num_div_denom]
  have hden_ne : algebraMap F[X] (_root_.RatFunc F) r.denom ^ p ≠ 0 :=
    pow_ne_zero p (_root_.RatFunc.algebraMap_ne_zero r.denom_ne_zero)
  rw [div_pow, div_eq_iff hden_ne, ← map_pow, ← map_pow, ← map_mul] at hr_div
  have hpoly : r.num ^ p = f * r.denom ^ p := _root_.RatFunc.algebraMap_injective F hr_div
  have hdvd1 : r.denom ^ p ∣ 1 := by
    refine (r.isCoprime_num_denom.symm.pow (m := p) (n := p)).dvd_of_dvd_mul_left ?_
    rw [mul_one, hpoly, mul_comm]; exact dvd_mul_right _ _
  have hden1 : r.denom ^ p = 1 :=
    eq_of_monic_of_dvd_of_dvd (r.monic_denom.pow p) monic_one hdvd1 (one_dvd _)
  rwa [hden1, mul_one] at hpoly

private lemma not_transcendental_of_num_denom_natDegree_eq_zero
    {k K F : Type*} [Field k] [Field K] [Field F]
    [Algebra k K] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
    [FiniteDimensional k F] (e : K ≃ₐ[F] _root_.RatFunc F) {X : K}
    (hA : (e X).num.natDegree = 0) (hB : (e X).denom.natDegree = 0) :
    ¬ Transcendental k X := by
  intro hX
  let xF : _root_.RatFunc F := e X
  have hca : xF.num = C (xF.num.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hA
  have hcb : xF.denom = C (xF.denom.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hB
  have hxF : xF = algebraMap F (_root_.RatFunc F) (xF.num.coeff 0 / xF.denom.coeff 0) := by
    have hnd := (_root_.RatFunc.num_div_denom xF).symm
    change xF = algebraMap F[X] (_root_.RatFunc F) xF.num /
      algebraMap F[X] (_root_.RatFunc F) xF.denom at hnd
    rw [hca, hcb, _root_.RatFunc.algebraMap_C, _root_.RatFunc.algebraMap_C,
      ← _root_.RatFunc.algebraMap_eq_C, ← map_div₀] at hnd
    exact hnd
  have hX_eq : X = algebraMap F K (xF.num.coeff 0 / xF.denom.coeff 0) :=
    e.injective (hxF.trans (_root_.AlgEquiv.commutes e _).symm)
  exact hX.extendScalars F (hX_eq ▸ isAlgebraic_algebraMap _)

private lemma not_pow_ratFunc_binomial
    {k : Type*} [Field k] {p : ℕ} (hp : p.Prime) (hchar : (p : k) ≠ 0)
    {a c : k} (ha : a ≠ 0) (hc : c ≠ 0) :
    ∀ r : _root_.RatFunc k,
      r ^ p ≠ algebraMap k[X] (_root_.RatFunc k) (C a * Polynomial.X ^ p + C c) := by
  intro r hr
  let f : k[X] := C a * Polynomial.X ^ p + C c
  have hf_coeff_p : f.coeff p = a := by simp [f, Polynomial.coeff_C, hp.ne_zero]
  have hf_ne : f ≠ 0 := fun h0 ↦ ha (hf_coeff_p ▸ by simp [h0])
  let P : k[X] := r.num
  have hP_pow : P ^ p = f := num_pow_eq_of_ratFunc_pow_eq_algebraMap hr
  have hP_ne : P ≠ 0 := fun h0 ↦ hf_ne (by rw [← hP_pow, h0, zero_pow hp.ne_zero])
  have hf_deg : f.natDegree = p := by
    have hle : f.natDegree ≤ p :=
      (natDegree_add_le _ _).trans
        (max_le ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]))
          (by rw [natDegree_C]; exact Nat.zero_le _))
    exact le_antisymm hle (le_natDegree_of_ne_zero (hf_coeff_p.symm ▸ ha))
  have hP_deg : P.natDegree = 1 := by
    have hdeg := congrArg Polynomial.natDegree hP_pow
    rw [Polynomial.natDegree_pow, hf_deg] at hdeg
    exact Nat.eq_of_mul_eq_mul_left hp.pos (hdeg.trans (mul_one p).symm)
  let u : k := P.coeff 1
  let w : k := P.coeff 0
  have hP_decomp : P = C u * Polynomial.X + C w := by
    ext i; rcases i with _ | _ | i
    · simp [u, w]
    · simp [u, w]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have hu_ne : u ≠ 0 := by
    have hlead : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP_ne
    rwa [Polynomial.leadingCoeff, hP_deg] at hlead
  have hw_pow : w ^ p = c := by
    simpa [hP_decomp, f, zero_pow hp.ne_zero] using congrArg (Polynomial.eval 0) hP_pow
  have hw_ne : w ≠ 0 := fun h0 ↦ hc (by rw [← hw_pow, h0, zero_pow hp.ne_zero])
  have hderiv := congrArg (fun q : k[X] ↦ (Polynomial.derivative q).eval 0) hP_pow
  have hlhs : (Polynomial.derivative (P ^ p)).eval 0 = (p : k) * w ^ (p - 1) * u := by
    simp [hP_decomp, Polynomial.derivative_pow]
  have hrhs : (Polynomial.derivative f).eval 0 = 0 := by
    have h2 : 2 ≤ p := hp.two_le
    have hpm1 : p - 1 ≠ 0 := by omega
    simp [f, Polynomial.derivative_pow, zero_pow hpm1]
  rw [hlhs, hrhs] at hderiv
  exact mul_ne_zero (mul_ne_zero hchar (pow_ne_zero _ hw_ne)) hu_ne hderiv

/-- Prime-degree binomial radical curves `y ^ p = a X ^ p + c` (`a ≠ 0`, `c ≠ 0`, `(p : k) ≠ 0`)
have full extension degree `[K : k⟮X⟯] = p`. -/
theorem IntermediateField.finrank_adjoin_X_of_pow_eq_binomial
    {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ}
    (hp : p.Prime) (hchar : (p : k) ≠ 0) {X y : K} (hX : Transcendental k X)
    {a c : k} (ha : a ≠ 0) (hc : c ≠ 0)
    (hy : y ^ p = algebraMap k K a * X ^ p + algebraMap k K c)
    (hK : _root_.IntermediateField.adjoin k {X, y} = ⊤) :
    Module.finrank ↥(k⟮X⟯ : _root_.IntermediateField k K) K = p := by
  refine finrank_adjoin_X_eq_of_not_pow_ratFunc hp hX
    (not_pow_ratFunc_binomial hp hchar ha hc) ?_ hK
  simp [hy]

/-- When `k` contains a primitive `p`-th root of unity, the binomial radical curve extension
`K / k⟮X⟯` defined by `y ^ p = a X ^ p + c` is Galois. -/
theorem IntermediateField.isGalois_adjoin_X_of_pow_eq_binomial
    {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ}
    (hp : p.Prime) (hζ : ∃ ζ : k, IsPrimitiveRoot ζ p) {X y : K} {a c : k}
    (hy : y ^ p = algebraMap k K a * X ^ p + algebraMap k K c)
    (hK : _root_.IntermediateField.adjoin k {X, y} = ⊤) :
    IsGalois ↥(k⟮X⟯ : _root_.IntermediateField k K) K :=
  isGalois_adjoin_X_of_pow_eq_mem hp hζ (b := ⟨_,
    add_mem (mul_mem ((k⟮X⟯).algebraMap_mem a)
      (pow_mem (_root_.IntermediateField.mem_adjoin_simple_self k X) p))
      ((k⟮X⟯).algebraMap_mem c)⟩) hy hK

private lemma exists_ratFunc_algEquiv_of_pow_eq_aeval
    {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} (hp : p.Prime)
    (hchar : (p : k) ≠ 0) {X y : K} (hX : Transcendental k X) {f : k[X]} (hf : f ≠ 0)
    (hy : y ^ p = aeval X f) (hK : _root_.IntermediateField.adjoin k {X, y} = ⊤)
    (hruled : Algebra.IsRuled k K) :
    ∃ (F : _root_.IntermediateField k K) (_ : FiniteDimensional k F) (e : K ≃ₐ[F] _root_.RatFunc F),
      (p : F) ≠ 0 ∧ e X ≠ 0 ∧ e y ≠ 0 := by
  have hmem : aeval X f ∈ (k⟮X⟯ : _root_.IntermediateField k K) :=
    _root_.Algebra.adjoin_le
      (Set.singleton_subset_iff.mpr (_root_.IntermediateField.mem_adjoin_simple_self k X))
      (_root_.Algebra.adjoin_singleton_eq_range_aeval k X ▸ ⟨f, rfl⟩)
  have htr : _root_.Algebra.trdeg k K = 1 :=
    IntermediateField.trdeg_eq_one_of_pow_eq_mem_adjoin_X hp.pos hX (bX := ⟨aeval X f, hmem⟩) hy hK
  obtain ⟨F, hfin, ⟨e⟩⟩ := (Algebra.isRuled_iff_exists_algEquiv_ratFunc htr).mp hruled
  let _ := hfin
  refine ⟨F, hfin, e,
    fun hp0 ↦ hchar ((algebraMap k F).injective (by rw [map_natCast, hp0, map_zero])),
    fun h0 ↦ hX ((e.injective (h0.trans (map_zero e).symm)) ▸ isAlgebraic_zero),
    fun h0 ↦ hf <| (transcendental_iff_injective.mp hX) ?_⟩
  rw [map_zero, ← hy, e.injective (h0.trans (map_zero e).symm), zero_pow hp.ne_zero]

/-- Non-ruledness of odd-prime binomial radical curve function fields: if `p` is an odd prime with
`(p : k) ≠ 0`, `X : K` is transcendental over `k`, `a ≠ 0`, `c ≠ 0`,
`y ^ p = a X ^ p + c`, and `K = k(X, y)`, then `K / k` is not ruled. -/
theorem IntermediateField.not_isRuled_of_pow_eq_binomial
    {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hchar : (p : k) ≠ 0) {X y : K} (hX : Transcendental k X)
    {a c : k} (ha : a ≠ 0) (hc : c ≠ 0)
    (hy : y ^ p = algebraMap k K a * X ^ p + algebraMap k K c)
    (hK : _root_.IntermediateField.adjoin k {X, y} = ⊤) :
    ¬ Algebra.IsRuled k K := by
  intro hruled
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hf0 : (C a * Polynomial.X ^ p + C c : k[X]) ≠ 0 := fun h0 ↦ by
    have hca := congrArg (fun q : k[X] ↦ q.coeff p) h0
    simp [Polynomial.coeff_C, hp.ne_zero, ha] at hca
  obtain ⟨F, hfin, e, hpF, hxF0, hyF0⟩ :=
    exists_ratFunc_algEquiv_of_pow_eq_aeval hp hchar hX hf0 (by simpa using hy) hK hruled
  let _ := hfin
  let a' : F := algebraMap k F a; let c' : F := algebraMap k F c
  have ha' : a' ≠ 0 := (map_ne_zero (algebraMap k F)).mpr ha
  have hc' : c' ≠ 0 := (map_ne_zero (algebraMap k F)).mpr hc
  let xF : _root_.RatFunc F := e X; let yF : _root_.RatFunc F := e y
  set A : F[X] := xF.num; set B : F[X] := xF.denom
  set P : F[X] := yF.num; set Q : F[X] := yF.denom
  have hA0 : A ≠ 0 := _root_.RatFunc.num_ne_zero hxF0; have hB0 : B ≠ 0 := xF.denom_ne_zero
  have hP0 : P ≠ 0 := _root_.RatFunc.num_ne_zero hyF0; have hQ0 : Q ≠ 0 := yF.denom_ne_zero
  have hy_rat : yF ^ p =
      algebraMap F (_root_.RatFunc F) a' * xF ^ p + algebraMap F (_root_.RatFunc F) c' := by
    have he := congrArg e hy; simp only [map_pow, map_add, map_mul] at he
    rwa [IsScalarTower.algebraMap_apply k F K, _root_.AlgEquiv.commutes,
      IsScalarTower.algebraMap_apply k F K, _root_.AlgEquiv.commutes] at he
  have hpoly : P ^ p * B ^ p = Q ^ p * (C a' * A ^ p + C c' * B ^ p) := by
    have hAB : xF = algebraMap F[X] (_root_.RatFunc F) A / algebraMap F[X] (_root_.RatFunc F) B :=
      (_root_.RatFunc.num_div_denom xF).symm
    have hPQ : yF = algebraMap F[X] (_root_.RatFunc F) P / algebraMap F[X] (_root_.RatFunc F) Q :=
      (_root_.RatFunc.num_div_denom yF).symm
    have hBp : algebraMap F[X] (_root_.RatFunc F) B ^ p ≠ 0 :=
      pow_ne_zero p (_root_.RatFunc.algebraMap_ne_zero hB0)
    have hQp : algebraMap F[X] (_root_.RatFunc F) Q ^ p ≠ 0 :=
      pow_ne_zero p (_root_.RatFunc.algebraMap_ne_zero hQ0)
    rw [hAB, hPQ, IsScalarTower.algebraMap_apply F F[X] (_root_.RatFunc F) a',
      IsScalarTower.algebraMap_apply F F[X] (_root_.RatFunc F) c', Polynomial.algebraMap_eq,
      div_pow, div_pow] at hy_rat
    have hclear : algebraMap F[X] (_root_.RatFunc F) P ^ p *
          algebraMap F[X] (_root_.RatFunc F) B ^ p =
        algebraMap F[X] (_root_.RatFunc F) Q ^ p *
          (algebraMap F[X] (_root_.RatFunc F) (C a') *
              algebraMap F[X] (_root_.RatFunc F) A ^ p +
            algebraMap F[X] (_root_.RatFunc F) (C c') *
              algebraMap F[X] (_root_.RatFunc F) B ^ p) := by
      field_simp at hy_rat; linear_combination hy_rat
    exact _root_.RatFunc.algebraMap_injective F
      (by simpa only [map_mul, map_add, map_pow] using hclear)
  have hcopB_rhs : IsCoprime (B ^ p) (C a' * A ^ p + C c' * B ^ p) := by
    have hcopBA : IsCoprime (B ^ p) (C a' * A ^ p) :=
      (isCoprime_mul_unit_left_right (Polynomial.isUnit_C.mpr ha'.isUnit) (B ^ p) (A ^ p)).mpr
        xF.isCoprime_num_denom.symm.pow
    simpa [mul_comm (C c') (B ^ p), add_comm] using hcopBA.add_mul_right_right (C c')
  have hQB_eq : Q ^ p = B ^ p :=
    eq_of_monic_of_dvd_of_dvd (yF.monic_denom.pow p) (xF.monic_denom.pow p)
      (yF.isCoprime_num_denom.symm.pow.dvd_of_dvd_mul_left ⟨C a' * A ^ p + C c' * B ^ p, hpoly⟩)
      (hcopB_rhs.dvd_of_dvd_mul_right ⟨P ^ p, by rw [← hpoly, mul_comm]⟩)
  have hPB_eq : P ^ p = C a' * A ^ p + C c' * B ^ p :=
    mul_right_cancel₀ (pow_ne_zero p hB0) (by rw [hpoly, hQB_eq, mul_comm (B ^ p)])
  have hflt_eq : C a' * A ^ p + C c' * B ^ p + C (-1 : F) * P ^ p = 0 := by
    rw [map_neg, map_one]
    linear_combination -hPB_eq
  have hineq : p * p + p * p + p * p ≤ p * p * p := by nlinarith
  obtain ⟨hdegA, hdegB, -⟩ := Polynomial.flt_catalan hp.ne_zero hp.ne_zero hp.ne_zero hineq
    hpF hpF hpF hA0 hB0 hP0 xF.isCoprime_num_denom ha' hc' (neg_ne_zero.mpr one_ne_zero) hflt_eq
  exact not_transcendental_of_num_denom_natDegree_eq_zero e hdegA hdegB hX

/-- In any odd-prime binomial radical curve extension `K = k(X, y)` with `y ^ p = a X ^ p + c`
(`(p : k) ≠ 0`, `a ≠ 0`, `c ≠ 0`), the base field `k` is integrally closed in `K`. -/
theorem IntermediateField.isIntegrallyClosedIn_of_pow_eq_binomial
    {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hchar : (p : k) ≠ 0) {X y : K} (hX : Transcendental k X)
    {a c : k} (ha : a ≠ 0) (hc : c ≠ 0)
    (hy : y ^ p = algebraMap k K a * X ^ p + algebraMap k K c)
    (hK : _root_.IntermediateField.adjoin k {X, y} = ⊤) :
    IsIntegrallyClosedIn k K :=
  IntermediateField.isIntegrallyClosedIn_of_finrank_adjoin_X_prime_of_not_isRuled hp hX
    (IntermediateField.finrank_adjoin_X_of_pow_eq_binomial hp hchar hX ha hc hy hK)
    (IntermediateField.not_isRuled_of_pow_eq_binomial hp hp2 hchar hX ha hc hy hK)

/-- In any odd-prime binomial radical curve extension `K = k(X, y)` with `y ^ p = a X ^ p + c`
(`(p : k) ≠ 0`, `a ≠ 0`, `c ≠ 0`), the relative algebraic closure `algebraicClosure k K` is `⊥`. -/
theorem IntermediateField.algebraicClosure_eq_bot_of_pow_eq_binomial
    {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hchar : (p : k) ≠ 0) {X y : K} (hX : Transcendental k X)
    {a c : k} (ha : a ≠ 0) (hc : c ≠ 0)
    (hy : y ^ p = algebraMap k K a * X ^ p + algebraMap k K c)
    (hK : _root_.IntermediateField.adjoin k {X, y} = ⊤) :
    algebraicClosure k K = ⊥ :=
  algebraicClosure_eq_bot_of_isIntegrallyClosedIn
    (IntermediateField.isIntegrallyClosedIn_of_pow_eq_binomial hp hp2 hchar hX ha hc hy hK)

/-- Combined Kummer binomial radical curve package: when `p` is an odd prime, `k` contains a
primitive `p`-th root of unity, `X : K` is transcendental over `k`, `a ≠ 0`, `c ≠ 0`,
`y ^ p = a X ^ p + c`, and `K = k(X, y)`, the extension `K / k⟮X⟯` is Galois of degree `p`, `k` is
relatively algebraically closed in `K`, and `K / k` is not ruled. -/
theorem IntermediateField.finrank_and_isGalois_and_not_isRuled_of_pow_eq_binomial
    {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hζ : ∃ ζ : k, IsPrimitiveRoot ζ p)
    {X y : K} (hX : Transcendental k X) {a c : k} (ha : a ≠ 0) (hc : c ≠ 0)
    (hy : y ^ p = algebraMap k K a * X ^ p + algebraMap k K c)
    (hK : _root_.IntermediateField.adjoin k {X, y} = ⊤) :
    Module.finrank ↥(k⟮X⟯ : _root_.IntermediateField k K) K = p ∧
      IsGalois ↥(k⟮X⟯ : _root_.IntermediateField k K) K ∧
      IsIntegrallyClosedIn k K ∧
      algebraicClosure k K = ⊥ ∧
      ¬ Algebra.IsRuled k K := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hnot := IntermediateField.not_isRuled_of_pow_eq_binomial hp hp2 hζ.choose_spec.neZero'.out
    hX ha hc hy hK
  obtain ⟨hfin, hgal, hex, hbot⟩ :=
    IntermediateField.finrank_eq_prime_and_isGalois_of_pow_eq_of_not_isRuled hp hζ hX
      (bX := ⟨_, add_mem (mul_mem ((k⟮X⟯).algebraMap_mem a)
        (pow_mem (_root_.IntermediateField.mem_adjoin_simple_self k X) p))
        ((k⟮X⟯).algebraMap_mem c)⟩) hy hK hnot
  exact ⟨hfin, hgal, hex, hbot, hnot⟩

private lemma intDegree_pow_ratFunc {k : Type*} [Field k] {r : _root_.RatFunc k} (hr : r ≠ 0)
    (m : ℕ) : (r ^ m).intDegree = m * r.intDegree := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, _root_.RatFunc.intDegree_mul (pow_ne_zero m hr) hr, ih, Nat.cast_add,
      Nat.cast_one]
    ring

private lemma not_pow_ratFunc_consecutive_monomials
    {k : Type*} [Field k] {p n : ℕ} (hp : p.Prime) (hn2 : n ≤ p - 2)
    (a_n : k) {a_succ : k} (hasucc : a_succ ≠ 0) :
    ∀ r : _root_.RatFunc k, r ^ p ≠ algebraMap k[X] (_root_.RatFunc k)
      (C a_n * Polynomial.X ^ n + C a_succ * Polynomial.X ^ (n + 1)) := by
  intro r hr
  let f : k[X] := C a_n * Polynomial.X ^ n + C a_succ * Polynomial.X ^ (n + 1)
  have hf_coeff : f.coeff (n + 1) = a_succ := by simp [f]
  have hf_deg : f.natDegree = n + 1 := by
    have hle : f.natDegree ≤ n + 1 :=
      (natDegree_add_le _ _).trans
        (max_le ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega))
          ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])))
    exact le_antisymm hle (le_natDegree_of_ne_zero (hf_coeff.symm ▸ hasucc))
  have hf_ne : f ≠ 0 := fun h0 ↦ hasucc (hf_coeff ▸ by simp [h0])
  have hr0 : r ≠ 0 := fun h0 ↦
    _root_.RatFunc.algebraMap_ne_zero hf_ne (by rw [← hr, h0, zero_pow hp.ne_zero])
  have hdeg := congrArg _root_.RatFunc.intDegree hr
  rw [intDegree_pow_ratFunc hr0 p, _root_.RatFunc.intDegree_polynomial, hf_deg] at hdeg
  have hdvdN : p ∣ n + 1 := Int.ofNat_dvd.mp ⟨r.intDegree, hdeg.symm⟩
  have hle : p ≤ n + 1 := Nat.le_of_dvd (by omega) hdvdN
  have hp2 : 2 ≤ p := hp.two_le
  omega

private lemma exists_pow_eq_of_monic_pow_eq {F : Type*} [Field F] {M N : F[X]}
    (hM : M.Monic) {p m : ℕ} (hcop : Nat.Coprime p m) (heq : N ^ p = M ^ m) :
    ∃ M₁ : F[X], M₁ ^ p = M := by
  have hbez : (p : ℤ) * Nat.gcdA p m + (m : ℤ) * Nat.gcdB p m = 1 := by
    have hgcd := Nat.gcd_eq_gcd_ab p m
    rwa [hcop.gcd_eq_one, Nat.cast_one, eq_comm] at hgcd
  let mR : _root_.RatFunc F := algebraMap F[X] (_root_.RatFunc F) M
  let nR : _root_.RatFunc F := algebraMap F[X] (_root_.RatFunc F) N
  have hmR0 : mR ≠ 0 := _root_.RatFunc.algebraMap_ne_zero hM.ne_zero
  have heqR : nR ^ p = mR ^ m := by
    simpa [mR, nR, map_pow] using congrArg (algebraMap F[X] (_root_.RatFunc F)) heq
  let r : _root_.RatFunc F := mR ^ Nat.gcdA p m * nR ^ Nat.gcdB p m
  have hr_pow : r ^ p = mR := by
    calc
      r ^ p = (mR ^ Nat.gcdA p m * nR ^ Nat.gcdB p m) ^ (p : ℤ) := (zpow_natCast r p).symm
      _ = (mR ^ Nat.gcdA p m) ^ (p : ℤ) * (nR ^ Nat.gcdB p m) ^ (p : ℤ) := mul_zpow _ _ _
      _ = mR ^ ((p : ℤ) * Nat.gcdA p m) * (nR ^ p) ^ Nat.gcdB p m := by
        rw [← zpow_mul mR, mul_comm (Nat.gcdA p m) (p : ℤ), ← zpow_mul nR,
          mul_comm (Nat.gcdB p m) (p : ℤ), zpow_mul nR, zpow_natCast nR]
      _ = mR ^ ((p : ℤ) * Nat.gcdA p m) * mR ^ ((m : ℤ) * Nat.gcdB p m) := by
        rw [heqR, ← zpow_natCast mR m, ← zpow_mul mR]
      _ = mR ^ ((p : ℤ) * Nat.gcdA p m + (m : ℤ) * Nat.gcdB p m) := (zpow_add₀ hmR0 _ _).symm
      _ = mR := by rw [hbez, zpow_one]
  exact ⟨r.num, num_pow_eq_of_ratFunc_pow_eq_algebraMap hr_pow⟩

private lemma exists_C_mul_pow_of_associated_pow {F : Type*} [Field F] {D L : F[X]} {p : ℕ}
    (hp : p ≠ 0) (hL0 : L ≠ 0) (hass : Associated (D ^ p) L) :
    ∃ β : F, β ≠ 0 ∧ D ≠ 0 ∧ L = C β * D ^ p := by
  obtain ⟨u, hu⟩ := hass
  let β : F := (u : F[X]).coeff 0
  have hβ : (u : F[X]) = C β :=
    Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit u.isUnit)
  have hβ0 : β ≠ 0 := fun h0 ↦ u.ne_zero (by rw [hβ, h0, map_zero])
  have hD0 : D ≠ 0 := fun h0 ↦ hL0 (by rw [← hu, h0, zero_pow hp, zero_mul])
  exact ⟨β, hβ0, hD0, by rw [← hu, hβ, mul_comm]⟩

private lemma monic_normalize {F : Type*} [Field F] {P : F[X]} (hP : P ≠ 0) :
    ∃ (c : F) (P₀ : F[X]), c ≠ 0 ∧ P₀.Monic ∧ P = C c * P₀ := by
  let c : F := P.leadingCoeff
  have hc0 : c ≠ 0 := leadingCoeff_ne_zero.mpr hP
  refine ⟨c, C c⁻¹ * P, hc0, ?_, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hc0]
  · rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, map_one, one_mul]

/-- Prime-degree consecutive-monomial radical curves
`y ^ p = a_n X ^ n + a_succ X ^ (n + 1)` (`n ≤ p - 2`, `a_succ ≠ 0`) have full extension degree
`[K : k⟮X⟯] = p`. -/
theorem IntermediateField.finrank_adjoin_X_of_pow_eq_consecutive_monomials
    {k K : Type*} [Field k] [Field K] [Algebra k K] {p n : ℕ}
    (hp : p.Prime) (hn2 : n ≤ p - 2) {X y : K} (hX : Transcendental k X)
    (a_n : k) {a_succ : k} (hasucc : a_succ ≠ 0)
    (hy : y ^ p = algebraMap k K a_n * X ^ n + algebraMap k K a_succ * X ^ (n + 1))
    (hK : _root_.IntermediateField.adjoin k {X, y} = ⊤) :
    Module.finrank ↥(k⟮X⟯ : _root_.IntermediateField k K) K = p := by
  refine finrank_adjoin_X_eq_of_not_pow_ratFunc hp hX
    (not_pow_ratFunc_consecutive_monomials hp hn2 a_n hasucc) ?_ hK
  simp [hy]

/-- When `k` contains a primitive `p`-th root of unity, the consecutive-monomial radical curve
extension `K / k⟮X⟯` defined by `y ^ p = a_n X ^ n + a_succ X ^ (n + 1)` is Galois. -/
theorem IntermediateField.isGalois_adjoin_X_of_pow_eq_consecutive_monomials
    {k K : Type*} [Field k] [Field K] [Algebra k K] {p n : ℕ}
    (hp : p.Prime) (hζ : ∃ ζ : k, IsPrimitiveRoot ζ p) {X y : K} {a_n a_succ : k}
    (hy : y ^ p = algebraMap k K a_n * X ^ n + algebraMap k K a_succ * X ^ (n + 1))
    (hK : _root_.IntermediateField.adjoin k {X, y} = ⊤) :
    IsGalois ↥(k⟮X⟯ : _root_.IntermediateField k K) K :=
  isGalois_adjoin_X_of_pow_eq_mem hp hζ (b := ⟨_,
    add_mem (mul_mem ((k⟮X⟯).algebraMap_mem a_n)
      (pow_mem (_root_.IntermediateField.mem_adjoin_simple_self k X) n))
      (mul_mem ((k⟮X⟯).algebraMap_mem a_succ)
        (pow_mem (_root_.IntermediateField.mem_adjoin_simple_self k X) (n + 1)))⟩) hy hK

/-- Non-ruledness of prime-degree consecutive-monomial radical curve function fields: if `p` is a
prime with `(p : k) ≠ 0`, `1 ≤ n ≤ p - 2`, `a_n ≠ 0`, `a_succ ≠ 0`, `X : K` is transcendental over
`k`, `y ^ p = a_n X ^ n + a_succ X ^ (n + 1)`, and `K = k(X, y)`, then `K / k` is not ruled. -/
theorem IntermediateField.not_isRuled_of_pow_eq_consecutive_monomials
    {k K : Type*} [Field k] [Field K] [Algebra k K] {p n : ℕ}
    (hp : p.Prime) (hchar : (p : k) ≠ 0) (hn1 : 1 ≤ n) (hn2 : n ≤ p - 2)
    {a_n a_succ : k} (han : a_n ≠ 0) (hasucc : a_succ ≠ 0)
    {X y : K} (hX : Transcendental k X)
    (hy : y ^ p = algebraMap k K a_n * X ^ n + algebraMap k K a_succ * X ^ (n + 1))
    (hK : _root_.IntermediateField.adjoin k {X, y} = ⊤) :
    ¬ Algebra.IsRuled k K := by
  intro hruled
  have hp3 : 3 ≤ p := by omega
  have hf0 : (C a_n * Polynomial.X ^ n + C a_succ * Polynomial.X ^ (n + 1) : k[X]) ≠ 0 :=
    fun h0 ↦ by have hcs := congrArg (fun q : k[X] ↦ q.coeff (n + 1)) h0; simp [hasucc] at hcs
  obtain ⟨F, hfin, e, hpF, hxF0, hyF0⟩ :=
    exists_ratFunc_algEquiv_of_pow_eq_aeval hp hchar hX hf0 (by simpa using hy) hK hruled
  let _ := hfin
  let an' : F := algebraMap k F a_n; let asucc' : F := algebraMap k F a_succ
  have han' : an' ≠ 0 := (map_ne_zero (algebraMap k F)).mpr han
  have hasucc' : asucc' ≠ 0 := (map_ne_zero (algebraMap k F)).mpr hasucc
  let xF : _root_.RatFunc F := e X; let yF : _root_.RatFunc F := e y
  set A : F[X] := xF.num; set B : F[X] := xF.denom
  set P : F[X] := yF.num; set Q : F[X] := yF.denom
  have hA0 : A ≠ 0 := _root_.RatFunc.num_ne_zero hxF0; have hB0 : B ≠ 0 := xF.denom_ne_zero
  have hP0 : P ≠ 0 := _root_.RatFunc.num_ne_zero hyF0; have hQ0 : Q ≠ 0 := yF.denom_ne_zero
  let L_lin : F[X] := C an' * B + C asucc' * A
  have hy_rat : yF ^ p =
      algebraMap F (_root_.RatFunc F) an' * xF ^ n +
        algebraMap F (_root_.RatFunc F) asucc' * xF ^ (n + 1) := by
    have he := congrArg e hy
    simp only [map_pow, map_add, map_mul] at he
    rwa [IsScalarTower.algebraMap_apply k F K, _root_.AlgEquiv.commutes,
      IsScalarTower.algebraMap_apply k F K, _root_.AlgEquiv.commutes] at he
  have hpoly : P ^ p * B ^ (n + 1) = Q ^ p * (A ^ n * L_lin) := by
    have hAB : xF = algebraMap F[X] (_root_.RatFunc F) A / algebraMap F[X] (_root_.RatFunc F) B :=
      (_root_.RatFunc.num_div_denom xF).symm
    have hPQ : yF = algebraMap F[X] (_root_.RatFunc F) P / algebraMap F[X] (_root_.RatFunc F) Q :=
      (_root_.RatFunc.num_div_denom yF).symm
    have hB_ne : algebraMap F[X] (_root_.RatFunc F) B ≠ 0 := _root_.RatFunc.algebraMap_ne_zero hB0
    have hBn : algebraMap F[X] (_root_.RatFunc F) B ^ n ≠ 0 := pow_ne_zero n hB_ne
    have hQp : algebraMap F[X] (_root_.RatFunc F) Q ^ p ≠ 0 :=
      pow_ne_zero p (_root_.RatFunc.algebraMap_ne_zero hQ0)
    rw [hAB, hPQ, IsScalarTower.algebraMap_apply F F[X] (_root_.RatFunc F) an',
      IsScalarTower.algebraMap_apply F F[X] (_root_.RatFunc F) asucc', Polynomial.algebraMap_eq,
      div_pow, div_pow, div_pow] at hy_rat
    have hclear : algebraMap F[X] (_root_.RatFunc F) P ^ p *
          algebraMap F[X] (_root_.RatFunc F) B ^ (n + 1) =
        algebraMap F[X] (_root_.RatFunc F) Q ^ p *
          (algebraMap F[X] (_root_.RatFunc F) A ^ n *
            (algebraMap F[X] (_root_.RatFunc F) (C an') *
                algebraMap F[X] (_root_.RatFunc F) B +
              algebraMap F[X] (_root_.RatFunc F) (C asucc') *
                algebraMap F[X] (_root_.RatFunc F) A)) := by
      have hpow_succ : algebraMap F[X] (_root_.RatFunc F) B ^ (n + 1) =
          algebraMap F[X] (_root_.RatFunc F) B ^ n * algebraMap F[X] (_root_.RatFunc F) B :=
        pow_succ _ _
      have hpow_A : algebraMap F[X] (_root_.RatFunc F) A ^ (n + 1) =
          algebraMap F[X] (_root_.RatFunc F) A ^ n * algebraMap F[X] (_root_.RatFunc F) A :=
        pow_succ _ _
      rw [hpow_succ] at hy_rat ⊢; rw [hpow_A] at hy_rat
      field_simp at hy_rat; linear_combination hy_rat
    exact _root_.RatFunc.algebraMap_injective F
      (by simpa only [L_lin, map_mul, map_add, map_pow] using hclear)
  have hL0 : L_lin ≠ 0 := fun h0 ↦
    mul_ne_zero (pow_ne_zero p hP0) (pow_ne_zero (n + 1) hB0)
      (by rw [hpoly, h0, mul_zero, mul_zero])
  have hcop_BL : IsCoprime B L_lin := by
    have hcopBA : IsCoprime B (C asucc' * A) :=
      (isCoprime_mul_unit_left_right (Polynomial.isUnit_C.mpr hasucc'.isUnit) B A).mpr
        xF.isCoprime_num_denom.symm
    simpa [L_lin, mul_comm (C an') B, add_comm] using hcopBA.add_mul_right_right (C an')
  have hcop_Bn1_rhs : IsCoprime (B ^ (n + 1)) (A ^ n * L_lin) :=
    xF.isCoprime_num_denom.symm.pow.mul_right hcop_BL.pow_left
  have hQB_eq : Q ^ p = B ^ (n + 1) :=
    eq_of_monic_of_dvd_of_dvd (yF.monic_denom.pow p) (xF.monic_denom.pow (n + 1))
      (yF.isCoprime_num_denom.symm.pow.dvd_of_dvd_mul_left ⟨A ^ n * L_lin, hpoly⟩)
      (hcop_Bn1_rhs.dvd_of_dvd_mul_right ⟨P ^ p, by rw [← hpoly, mul_comm]⟩)
  have hAL_eq : A ^ n * L_lin = P ^ p :=
    mul_right_cancel₀ (pow_ne_zero (n + 1) hB0) (by rw [hpoly, hQB_eq, mul_comm (B ^ (n + 1))])
  have hcop_pn1 : Nat.Coprime p (n + 1) :=
    hp.coprime_iff_not_dvd.mpr fun hdvd ↦ by have := Nat.le_of_dvd (by omega) hdvd; omega
  obtain ⟨B₁, hB₁⟩ := exists_pow_eq_of_monic_pow_eq (M := B) (N := Q) xF.monic_denom hcop_pn1 hQB_eq
  have hB₁0 : B₁ ≠ 0 := fun h0 ↦ hB0 (by rw [← hB₁, h0, zero_pow hp.ne_zero])
  have hcop_AL : IsCoprime (A ^ n) L_lin := by
    have hcopAB : IsCoprime A (C an' * B) :=
      (isCoprime_mul_unit_left_right (Polynomial.isUnit_C.mpr han'.isUnit) A B).mpr
        xF.isCoprime_num_denom
    exact (by simpa [L_lin, mul_comm (C asucc') A] using
      hcopAB.add_mul_right_right (C asucc') : IsCoprime A L_lin).pow_left
  obtain ⟨C₁, hC₁_ass⟩ := exists_associated_pow_of_mul_eq_pow' hcop_AL hAL_eq
  obtain ⟨D₁, hD₁_ass⟩ :=
    exists_associated_pow_of_mul_eq_pow' hcop_AL.symm (mul_comm (A ^ n) L_lin ▸ hAL_eq)
  obtain ⟨β, hβ0, hD₁0, hL_eq⟩ := exists_C_mul_pow_of_associated_pow hp.ne_zero hL0 hD₁_ass
  obtain ⟨γ, -, hC₁0, hAn_eq⟩ :=
    exists_C_mul_pow_of_associated_pow hp.ne_zero (pow_ne_zero n hA0) hC₁_ass
  obtain ⟨α, A₀, hα0, hA₀_mon, hA_decomp⟩ := monic_normalize hA0
  obtain ⟨c₁, C₀, _, hC₀_mon, hC₁_decomp⟩ := monic_normalize hC₁0
  have hC₀_A₀_eq : C₀ ^ p = A₀ ^ n := by
    have hrel : C (α ^ n) * A₀ ^ n = C (γ * c₁ ^ p) * C₀ ^ p := by
      calc
        C (α ^ n) * A₀ ^ n = (C α * A₀) ^ n := by rw [mul_pow, ← C_pow]
        _ = A ^ n := by rw [← hA_decomp]
        _ = C γ * C₁ ^ p := hAn_eq
        _ = C γ * (C c₁ * C₀) ^ p := by rw [← hC₁_decomp]
        _ = C (γ * c₁ ^ p) * C₀ ^ p := by rw [mul_pow, ← C_pow, ← mul_assoc, C_mul]
    have hlead : α ^ n = γ * c₁ ^ p := by
      have hl := congrArg Polynomial.leadingCoeff hrel
      rwa [Polynomial.leadingCoeff_mul, (hA₀_mon.pow n).leadingCoeff, mul_one,
        Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_mul, (hC₀_mon.pow p).leadingCoeff,
        mul_one, Polynomial.leadingCoeff_C] at hl
    rw [← hlead] at hrel
    exact (mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero n hα0)) hrel).symm
  have hcop_pn : Nat.Coprime p n :=
    hp.coprime_iff_not_dvd.mpr fun hdvd ↦ by have := Nat.le_of_dvd hn1 hdvd; omega
  obtain ⟨A₁, hA₁⟩ := exists_pow_eq_of_monic_pow_eq hA₀_mon hcop_pn hC₀_A₀_eq
  have hA₁0 : A₁ ≠ 0 := fun h0 ↦ hA₀_mon.ne_zero (by rw [← hA₁, h0, zero_pow hp.ne_zero])
  have hcop_A₁B₁ : IsCoprime A₁ B₁ := by
    have hdvdA : A₁ ∣ A := ⟨C α * A₁ ^ (p - 1), by
      rw [hA_decomp, ← hA₁, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hp.pos]⟩
    have hdvdB : B₁ ∣ B := ⟨B₁ ^ (p - 1), by
      rw [← hB₁, ← pow_succ', Nat.sub_add_cancel hp.pos]⟩
    exact xF.isCoprime_num_denom.of_isCoprime_of_dvd_left hdvdA
      |>.symm.of_isCoprime_of_dvd_left hdvdB |>.symm
  have hflt_eq : C (asucc' * α) * A₁ ^ p + C an' * B₁ ^ p + C (-β) * D₁ ^ p = 0 := by
    have hsub : C an' * B₁ ^ p + C (asucc' * α) * A₁ ^ p = C β * D₁ ^ p := by
      calc
        C an' * B₁ ^ p + C (asucc' * α) * A₁ ^ p
            = C an' * B + C asucc' * (C α * A₀) := by rw [hB₁, hA₁, C_mul, mul_assoc]
        _ = L_lin := by rw [← hA_decomp]
        _ = C β * D₁ ^ p := hL_eq
    rw [C_neg]
    linear_combination hsub
  have hineq : p * p + p * p + p * p ≤ p * p * p := by nlinarith
  obtain ⟨hdegA₁, hdegB₁, -⟩ := Polynomial.flt_catalan hp.ne_zero hp.ne_zero hp.ne_zero hineq
    hpF hpF hpF hA₁0 hB₁0 hD₁0 hcop_A₁B₁ (mul_ne_zero hasucc' hα0) han'
    (neg_ne_zero.mpr hβ0) hflt_eq
  have hdegA : A.natDegree = 0 := by
    rw [hA_decomp, ← hA₁, Polynomial.natDegree_C_mul hα0, Polynomial.natDegree_pow, hdegA₁,
      mul_zero]
  have hdegB : B.natDegree = 0 := by rw [← hB₁, Polynomial.natDegree_pow, hdegB₁, mul_zero]
  exact not_transcendental_of_num_denom_natDegree_eq_zero e hdegA hdegB hX

/-- In any prime-degree consecutive-monomial radical curve extension `K = k(X, y)` with
`y ^ p = a_n X ^ n + a_succ X ^ (n + 1)` (`(p : k) ≠ 0`, `1 ≤ n ≤ p - 2`, `a_n ≠ 0`,
`a_succ ≠ 0`), the base field `k` is integrally closed in `K`. -/
theorem IntermediateField.isIntegrallyClosedIn_of_pow_eq_consecutive_monomials
    {k K : Type*} [Field k] [Field K] [Algebra k K] {p n : ℕ}
    (hp : p.Prime) (hchar : (p : k) ≠ 0) (hn1 : 1 ≤ n) (hn2 : n ≤ p - 2)
    {a_n a_succ : k} (han : a_n ≠ 0) (hasucc : a_succ ≠ 0)
    {X y : K} (hX : Transcendental k X)
    (hy : y ^ p = algebraMap k K a_n * X ^ n + algebraMap k K a_succ * X ^ (n + 1))
    (hK : _root_.IntermediateField.adjoin k {X, y} = ⊤) :
    IsIntegrallyClosedIn k K :=
  IntermediateField.isIntegrallyClosedIn_of_finrank_adjoin_X_prime_of_not_isRuled hp hX
    (IntermediateField.finrank_adjoin_X_of_pow_eq_consecutive_monomials hp hn2 hX a_n hasucc hy hK)
    (IntermediateField.not_isRuled_of_pow_eq_consecutive_monomials hp hchar hn1 hn2 han hasucc hX hy
      hK)

/-- In any prime-degree consecutive-monomial radical curve extension `K = k(X, y)` with
`y ^ p = a_n X ^ n + a_succ X ^ (n + 1)` (`(p : k) ≠ 0`, `1 ≤ n ≤ p - 2`, `a_n ≠ 0`,
`a_succ ≠ 0`), the relative algebraic closure `algebraicClosure k K` is `⊥`. -/
theorem IntermediateField.algebraicClosure_eq_bot_of_pow_eq_consecutive_monomials
    {k K : Type*} [Field k] [Field K] [Algebra k K] {p n : ℕ}
    (hp : p.Prime) (hchar : (p : k) ≠ 0) (hn1 : 1 ≤ n) (hn2 : n ≤ p - 2)
    {a_n a_succ : k} (han : a_n ≠ 0) (hasucc : a_succ ≠ 0)
    {X y : K} (hX : Transcendental k X)
    (hy : y ^ p = algebraMap k K a_n * X ^ n + algebraMap k K a_succ * X ^ (n + 1))
    (hK : _root_.IntermediateField.adjoin k {X, y} = ⊤) :
    algebraicClosure k K = ⊥ :=
  algebraicClosure_eq_bot_of_isIntegrallyClosedIn
    (IntermediateField.isIntegrallyClosedIn_of_pow_eq_consecutive_monomials
      hp hchar hn1 hn2 han hasucc hX hy hK)

/-- Combined Kummer consecutive-monomial radical curve package: when `p` is prime, `k` contains a
primitive `p`-th root of unity, `1 ≤ n ≤ p - 2`, `a_n ≠ 0`, `a_succ ≠ 0`, `X : K` is
transcendental over `k`, `y ^ p = a_n X ^ n + a_succ X ^ (n + 1)`, and `K = k(X, y)`, the
extension `K / k⟮X⟯` is Galois of degree `p`, `k` is relatively algebraically closed in `K`, and
`K / k` is not ruled. -/
theorem IntermediateField.finrank_and_isGalois_and_not_isRuled_of_pow_eq_consecutive_monomials
    {k K : Type*} [Field k] [Field K] [Algebra k K] {p n : ℕ}
    (hp : p.Prime) (hζ : ∃ ζ : k, IsPrimitiveRoot ζ p)
    (hn1 : 1 ≤ n) (hn2 : n ≤ p - 2)
    {a_n a_succ : k} (han : a_n ≠ 0) (hasucc : a_succ ≠ 0)
    {X y : K} (hX : Transcendental k X)
    (hy : y ^ p = algebraMap k K a_n * X ^ n + algebraMap k K a_succ * X ^ (n + 1))
    (hK : _root_.IntermediateField.adjoin k {X, y} = ⊤) :
    Module.finrank ↥(k⟮X⟯ : _root_.IntermediateField k K) K = p ∧
      IsGalois ↥(k⟮X⟯ : _root_.IntermediateField k K) K ∧
      IsIntegrallyClosedIn k K ∧
      algebraicClosure k K = ⊥ ∧
      ¬ Algebra.IsRuled k K := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hnot := IntermediateField.not_isRuled_of_pow_eq_consecutive_monomials hp
    hζ.choose_spec.neZero'.out hn1 hn2 han hasucc hX hy hK
  obtain ⟨hfin, hgal, hex, hbot⟩ :=
    IntermediateField.finrank_eq_prime_and_isGalois_of_pow_eq_of_not_isRuled hp hζ hX
      (bX := ⟨_, add_mem (mul_mem ((k⟮X⟯).algebraMap_mem a_n)
        (pow_mem (_root_.IntermediateField.mem_adjoin_simple_self k X) n))
        (mul_mem ((k⟮X⟯).algebraMap_mem a_succ)
          (pow_mem (_root_.IntermediateField.mem_adjoin_simple_self k X) (n + 1)))⟩) hy hK hnot
  exact ⟨hfin, hgal, hex, hbot, hnot⟩

end RadicalCurvesAndPolynomialFLT

section CyclotomicExamples

private lemma adjoin_X_root_eq_top {k : Type*} [Field k] (f : (_root_.RatFunc k)[X])
    [Fact (Irreducible f)] :
    _root_.IntermediateField.adjoin k
      {algebraMap (_root_.RatFunc k) (AdjoinRoot f) _root_.RatFunc.X, AdjoinRoot.root f} = ⊤ := by
  let x : AdjoinRoot f := algebraMap (_root_.RatFunc k) (AdjoinRoot f) _root_.RatFunc.X
  let y : AdjoinRoot f := AdjoinRoot.root f
  let ι : _root_.RatFunc k →ₐ[k] AdjoinRoot f :=
    IsScalarTower.toAlgHom k (_root_.RatFunc k) (AdjoinRoot f)
  have hrange : ι.fieldRange = k⟮x⟯ := by
    rw [AlgHom.fieldRange_eq_map, ← _root_.RatFunc.adjoin_X, _root_.IntermediateField.adjoin_map]
    simp [x, ι]
  have hsubR : Set.range (algebraMap (_root_.RatFunc k) (AdjoinRoot f)) ⊆
      ((_root_.IntermediateField.adjoin k {x, y}).toSubfield : Set (AdjoinRoot f)) := by
    rintro _ ⟨r, rfl⟩
    have hr : ι r ∈ ι.fieldRange := ⟨r, rfl⟩
    rw [hrange] at hr
    exact _root_.IntermediateField.adjoin_simple_le_iff.mpr
      (_root_.IntermediateField.subset_adjoin k {x, y} (Set.mem_insert x {y})) hr
  refine _root_.eq_top_iff.mpr fun z _ ↦ _root_.IntermediateField.adjoin_le_subfield _ _ hsubR
    (Set.singleton_subset_iff.mpr
      (_root_.IntermediateField.subset_adjoin k {x, y} (Set.mem_insert_of_mem x rfl))) ?_
  have htop : (_root_.RatFunc k)⟮y⟯ = ⊤ := _root_.IntermediateField.adjoin_root_eq_top f
  rw [htop]; trivial

namespace CyclotomicField

/-- Defining polynomial `Y ^ 3 - (X ^ 3 + 1)` over `RatFunc k` for the cubic Fermat curve
`y ^ 3 = X ^ 3 + 1`. -/
@[expose] noncomputable def cubicFermatPoly (k : Type*) [Field k] : (_root_.RatFunc k)[X] :=
  Polynomial.X ^ 3 - C (algebraMap k[X] (_root_.RatFunc k) (C 1 * Polynomial.X ^ 3 + C 1))

/-- Definitional unfolding of `PaperLib.CyclotomicField.cubicFermatPoly`. -/
lemma cubicFermatPoly_def (k : Type*) [Field k] :
    cubicFermatPoly k =
      Polynomial.X ^ 3 - C (algebraMap k[X] (_root_.RatFunc k) (C 1 * Polynomial.X ^ 3 + C 1)) :=
  rfl

/-- The defining polynomial `PaperLib.CyclotomicField.cubicFermatPoly k` has degree `3`. -/
@[simp, grind =]
lemma natDegree_cubicFermatPoly (k : Type*) [Field k] :
    (cubicFermatPoly k).natDegree = 3 := by
  rw [cubicFermatPoly_def]; exact natDegree_X_pow_sub_C _

/-- The defining polynomial `PaperLib.CyclotomicField.cubicFermatPoly k` is monic. -/
@[simp]
lemma monic_cubicFermatPoly (k : Type*) [Field k] :
    (cubicFermatPoly k).Monic := by
  rw [cubicFermatPoly_def]; exact monic_X_pow_sub_C _ (by decide)

/-- Over every characteristic-zero field `k`, `PaperLib.CyclotomicField.cubicFermatPoly k` is
irreducible. -/
theorem irreducible_cubicFermatPoly (k : Type*) [Field k] [CharZero k] :
    Irreducible (cubicFermatPoly k) :=
  irreducible_X_pow_sub_C_of_prime Nat.prime_three
    (not_pow_ratFunc_binomial Nat.prime_three (by norm_num) one_ne_zero one_ne_zero)

local instance instFactIrreducibleCubicFermatPoly (k : Type*) [Field k] [CharZero k] :
    Fact (Irreducible (cubicFermatPoly k)) :=
  ⟨irreducible_cubicFermatPoly k⟩

/-- Function field `AdjoinRoot (cubicFermatPoly k)` of the cubic Fermat curve
`y ^ 3 = X ^ 3 + 1` over `k`. -/
abbrev CubicFermatFunctionField (k : Type*) [Field k] : Type _ :=
  AdjoinRoot (cubicFermatPoly k)

/-- The cubic Fermat function field `y ^ 3 = X ^ 3 + 1` over `CyclotomicField 3 ℚ` is a degree-`3`
Galois Kummer extension of `(CyclotomicField 3 ℚ)(X)` with exact constant field
`CyclotomicField 3 ℚ` that is not ruled over `CyclotomicField 3 ℚ`. -/
theorem cubicFermatFunctionField_cyclotomicThree :
    let k₃ := _root_.CyclotomicField 3 ℚ
    let L := CubicFermatFunctionField k₃
    let x : L := algebraMap (_root_.RatFunc k₃) L _root_.RatFunc.X
    Module.finrank ↥(k₃⟮x⟯ : _root_.IntermediateField k₃ L) L = 3 ∧
      IsGalois ↥(k₃⟮x⟯ : _root_.IntermediateField k₃ L) L ∧
      IsIntegrallyClosedIn k₃ L ∧ algebraicClosure k₃ L = ⊥ ∧ ¬ Algebra.IsRuled k₃ L := by
  let k₃ := _root_.CyclotomicField 3 ℚ
  let L := CubicFermatFunctionField k₃
  let x : L := algebraMap (_root_.RatFunc k₃) L _root_.RatFunc.X
  let y : L := AdjoinRoot.root (cubicFermatPoly k₃)
  have hx : Transcendental k₃ x :=
    (transcendental_algebraMap_iff (algebraMap (_root_.RatFunc k₃) L).injective).mpr
      _root_.RatFunc.transcendental_X
  have : IsCyclotomicExtension {3} ℚ k₃ := _root_.CyclotomicField.isCyclotomicExtension 3 ℚ
  have hζ : ∃ ζ : k₃, IsPrimitiveRoot ζ 3 :=
    ⟨IsCyclotomicExtension.zeta 3 ℚ k₃, IsCyclotomicExtension.zeta_spec 3 ℚ k₃⟩
  have hy : y ^ 3 = algebraMap k₃ L 1 * x ^ 3 + algebraMap k₃ L 1 := by
    have hr := (congrArg (aeval y) (cubicFermatPoly_def k₃)).symm.trans
      (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
    rw [map_sub, aeval_X_pow, aeval_C, sub_eq_zero] at hr
    have hpoly : algebraMap k₃[X] (_root_.RatFunc k₃) (C 1 * Polynomial.X ^ 3 + C 1) =
        _root_.RatFunc.X ^ 3 + 1 := by
      rw [map_one, one_mul, map_add, map_pow, map_one, _root_.RatFunc.algebraMap_X]
    rw [hpoly, map_add, map_pow, map_one] at hr
    rw [hr, map_one, one_mul]
  exact IntermediateField.finrank_and_isGalois_and_not_isRuled_of_pow_eq_binomial
    Nat.prime_three (by decide) hζ hx one_ne_zero one_ne_zero hy
    (adjoin_X_root_eq_top (cubicFermatPoly k₃))

/-- The cubic Fermat function field `y ^ 3 = X ^ 3 + 1` over `CyclotomicField 3 ℚ` is not ruled
over `CyclotomicField 3 ℚ`. -/
theorem not_isRuled_cubicFermatFunctionField :
    ¬ Algebra.IsRuled (_root_.CyclotomicField 3 ℚ)
      (CubicFermatFunctionField (_root_.CyclotomicField 3 ℚ)) :=
  cubicFermatFunctionField_cyclotomicThree.2.2.2.2

/-- Defining polynomial `Y ^ 5 - (X ^ 2 + X ^ 3)` over `RatFunc k` for the quintic
consecutive-monomial radical curve `y ^ 5 = X ^ 2 + X ^ 3`. -/
@[expose] noncomputable def quinticConsecutivePoly (k : Type*) [Field k] :
    (_root_.RatFunc k)[X] :=
  Polynomial.X ^ 5 -
    C (algebraMap k[X] (_root_.RatFunc k) (C 1 * Polynomial.X ^ 2 + C 1 * Polynomial.X ^ 3))

/-- Definitional unfolding of `PaperLib.CyclotomicField.quinticConsecutivePoly`. -/
lemma quinticConsecutivePoly_def (k : Type*) [Field k] :
    quinticConsecutivePoly k =
      Polynomial.X ^ 5 -
        C (algebraMap k[X] (_root_.RatFunc k) (C 1 * Polynomial.X ^ 2 + C 1 * Polynomial.X ^ 3)) :=
  rfl

/-- The defining polynomial `PaperLib.CyclotomicField.quinticConsecutivePoly k` has degree `5`. -/
@[simp, grind =]
lemma natDegree_quinticConsecutivePoly (k : Type*) [Field k] :
    (quinticConsecutivePoly k).natDegree = 5 := by
  rw [quinticConsecutivePoly_def]; exact natDegree_X_pow_sub_C _

/-- The defining polynomial `PaperLib.CyclotomicField.quinticConsecutivePoly k` is monic. -/
@[simp]
lemma monic_quinticConsecutivePoly (k : Type*) [Field k] :
    (quinticConsecutivePoly k).Monic := by
  rw [quinticConsecutivePoly_def]; exact monic_X_pow_sub_C _ (by decide)

/-- Over every field `k`, `PaperLib.CyclotomicField.quinticConsecutivePoly k` is irreducible. -/
theorem irreducible_quinticConsecutivePoly (k : Type*) [Field k] :
    Irreducible (quinticConsecutivePoly k) :=
  irreducible_X_pow_sub_C_of_prime Nat.prime_five
    (not_pow_ratFunc_consecutive_monomials Nat.prime_five (n := 2) (by decide) 1 one_ne_zero)

local instance instFactIrreducibleQuinticConsecutivePoly (k : Type*) [Field k] :
    Fact (Irreducible (quinticConsecutivePoly k)) :=
  ⟨irreducible_quinticConsecutivePoly k⟩

/-- Function field `AdjoinRoot (quinticConsecutivePoly k)` of the quintic consecutive-monomial
radical curve `y ^ 5 = X ^ 2 + X ^ 3` over `k`. -/
abbrev QuinticConsecutiveFunctionField (k : Type*) [Field k] : Type _ :=
  AdjoinRoot (quinticConsecutivePoly k)

/-- The quintic consecutive-monomial radical curve function field `y ^ 5 = X ^ 2 + X ^ 3` over
`CyclotomicField 5 ℚ` is a degree-`5` Galois Kummer extension of `(CyclotomicField 5 ℚ)(X)` with
exact constant field `CyclotomicField 5 ℚ` that is not ruled over `CyclotomicField 5 ℚ`. -/
theorem quinticConsecutiveFunctionField_cyclotomicFive :
    let k₅ := _root_.CyclotomicField 5 ℚ
    let L := QuinticConsecutiveFunctionField k₅
    let x : L := algebraMap (_root_.RatFunc k₅) L _root_.RatFunc.X
    Module.finrank ↥(k₅⟮x⟯ : _root_.IntermediateField k₅ L) L = 5 ∧
      IsGalois ↥(k₅⟮x⟯ : _root_.IntermediateField k₅ L) L ∧
      IsIntegrallyClosedIn k₅ L ∧ algebraicClosure k₅ L = ⊥ ∧ ¬ Algebra.IsRuled k₅ L := by
  let k₅ := _root_.CyclotomicField 5 ℚ
  let L := QuinticConsecutiveFunctionField k₅
  let x : L := algebraMap (_root_.RatFunc k₅) L _root_.RatFunc.X
  let y : L := AdjoinRoot.root (quinticConsecutivePoly k₅)
  have hx : Transcendental k₅ x :=
    (transcendental_algebraMap_iff (algebraMap (_root_.RatFunc k₅) L).injective).mpr
      _root_.RatFunc.transcendental_X
  have : IsCyclotomicExtension {5} ℚ k₅ := _root_.CyclotomicField.isCyclotomicExtension 5 ℚ
  have hζ : ∃ ζ : k₅, IsPrimitiveRoot ζ 5 :=
    ⟨IsCyclotomicExtension.zeta 5 ℚ k₅, IsCyclotomicExtension.zeta_spec 5 ℚ k₅⟩
  have hy : y ^ 5 = algebraMap k₅ L 1 * x ^ 2 + algebraMap k₅ L 1 * x ^ (2 + 1) := by
    have hr := (congrArg (aeval y) (quinticConsecutivePoly_def k₅)).symm.trans
      (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
    rw [map_sub, aeval_X_pow, aeval_C, sub_eq_zero] at hr
    have hpoly : algebraMap k₅[X] (_root_.RatFunc k₅)
        (C 1 * Polynomial.X ^ 2 + C 1 * Polynomial.X ^ 3) =
        _root_.RatFunc.X ^ 2 + _root_.RatFunc.X ^ 3 := by
      rw [map_one, one_mul, one_mul, map_add, map_pow, map_pow, _root_.RatFunc.algebraMap_X]
    rw [hpoly, map_add, map_pow, map_pow] at hr
    rw [hr, map_one, one_mul, one_mul]
  exact IntermediateField.finrank_and_isGalois_and_not_isRuled_of_pow_eq_consecutive_monomials
    Nat.prime_five hζ (by decide) (by decide) one_ne_zero one_ne_zero hx hy
    (adjoin_X_root_eq_top (quinticConsecutivePoly k₅))

end CyclotomicField

end CyclotomicExamples

end PaperLib
