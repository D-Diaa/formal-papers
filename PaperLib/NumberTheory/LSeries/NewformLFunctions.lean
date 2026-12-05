/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.Divisors
public import TauCeti.Analysis.Complex.FiniteOrder
public import TauCeti.Analysis.Meromorphic.Continuation
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic
public import TauCeti.NumberTheory.ModularForms.LFunction.Basic
public import TauCeti.NumberTheory.ModularForms.Newforms.Newform
public import TauCeti.NumberTheory.ModularForms.Newforms.Satake
public import TauCeti.NumberTheory.ModularForms.Newforms.SelfDual

import TauCeti.NumberTheory.ModularForms.LevelOne.Eigenbasis
import PaperLib.NumberTheory.LSeries.NewformSecondMoment
import PaperLib.NumberTheory.ModularForms.DeligneRamanujan
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Growth
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.NumberTheory.LSeries.MellinGrowth
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.CoefficientFormula
import TauCeti.NumberTheory.ModularForms.LFunction.EulerProduct
import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform

/-!
# Analytic-Normalization Newform and Symmetric-Square $L$-Functions

Analytic-normalization theory of holomorphic $\mathrm{GL}_2$ cuspidal newforms
`f : HeckeRing.GL2.Newform N (k : ℤ)` (`1 ≤ k`) and their Shimura symmetric-square $L$-functions:

1. **Analytically normalized Hecke coefficients and $L$-functions**: `normHeckeCoeff`,
   multiplicativity, the unitarily normalized Hecke divisor-sum product formula, real-valuedness
   for self-dual newforms, and the entire order-one function `analyticL`.
2. **Shimura symmetric-square $L$-series**: `sym2Coeff`, multiplicativity,
   `λ_f(p)² = χ(p) + a_{\mathrm{sym}^2 f}(p)`, absolute convergence on `2 < s.re` (`1 < s.re` for
   `2 ≤ k` via Deligne's bound, with level-one Satake Euler factors), and `sym2LFunctionC`.
3. **Second-moment bounds and base/sharpness results**: full-strip and `1 / t`-weighted dyadic
   second-moment bounds for `analyticL` proved under standard Lean axioms via
   `PaperLib.LSeries.exists_integral_norm_newform_L_shift_sq_le`, together with uniform right
   half-plane bounds and non-cuspidal Eisenstein sharpness counterexamples.

## Main definitions

- `PaperLib.HeckeRing.GL2.Newform.normHeckeCoeff`, `PaperLib.HeckeRing.GL2.Newform.analyticL`,
  `PaperLib.HeckeRing.GL2.Newform.sym2Coeff`, `PaperLib.HeckeRing.GL2.Newform.sym2LFunctionC`

## Main results

- `PaperLib.HeckeRing.GL2.Newform.normHeckeCoeff_mul_normHeckeCoeff`,
  `PaperLib.HeckeRing.GL2.Newform.orderLE_analyticL`,
  `PaperLib.HeckeRing.GL2.Newform.isMultiplicative_sym2Coeff`,
  `PaperLib.HeckeRing.GL2.Newform.LSeries_sym2Coeff_eulerProduct_hasProd_levelOne`
- `PaperLib.HeckeRing.GL2.Newform.exists_norm_analyticL_le_of_one_lt`,
  `PaperLib.HeckeRing.GL2.Newform.analyticL_strip_second_moment`,
  `PaperLib.HeckeRing.GL2.Newform.integral_ten_to_T_analyticL_sq_le`,
  `PaperLib.HeckeRing.GL2.Newform.integral_ten_to_T_analyticL_sq_div_le`
- `PaperLib.HeckeRing.GL2.Newform.exists_norm_analyticL_le_of_two_le`,
  `PaperLib.HeckeRing.GL2.Newform.exists_integral_norm_analyticL_sq_le_of_two_le`,
  `PaperLib.HeckeRing.GL2.Newform.not_LSeriesSummable_normEisenstein_E_two`

## References

- H. S. A. Potter, *The mean values of certain Dirichlet series, I*,
  Proc. London Math. Soc. (2) **46** (1940), 467–482, DOI `10.1112/plms/s2-46.1.467`.
- A. Good, *The square mean of Dirichlet series associated with cusp forms*,
  Mathematika **29** (1982), 278–295, DOI `10.1112/s0025579300012377`.
- G. Shimura, *On the holomorphy of certain Dirichlet series*,
  Proc. London Math. Soc. (3) **31** (1975), 79–98, DOI `10.1112/plms/s3-31.1.79`.
- H. Iwaniec, *Topics in Classical Automorphic Forms*, GSM **17**, AMS (1997),
  DOI `10.1090/gsm/017`.
- F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM **228**, Springer (2005),
  DOI `10.1007/b138781`.
-/

public section

open Complex Filter Finset MeasureTheory Set
open UpperHalfPlane hiding I
open scoped MatrixGroups Topology

namespace PaperLib.HeckeRing.GL2.Newform

open _root_.HeckeRing.GL2

section NormHeckeCoeff

variable {N : ℕ} [NeZero N] {k : ℕ}

/-- The analytically normalized `n`-th Hecke coefficient `λ_f(n) = a_n(f) / n ^ ((k - 1) / 2)` of a
cuspidal newform `f` of level `N` and integer weight `k`, extended by `0` at `n = 0`. -/
@[expose] noncomputable def normHeckeCoeff (f : Newform N (k : ℤ)) (n : ℕ) : ℂ :=
  if n = 0 then 0 else (qExpansion 1 f.toCuspForm).coeff n /
    (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)

/-- Explicit defining formula for `PaperLib.HeckeRing.GL2.Newform.normHeckeCoeff`. -/
theorem normHeckeCoeff_def (f : Newform N (k : ℤ)) (n : ℕ) :
    normHeckeCoeff f n = if n = 0 then 0 else (qExpansion 1 f.toCuspForm).coeff n /
      (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) := rfl

@[simp, grind =] theorem normHeckeCoeff_zero (f : Newform N (k : ℤ)) : normHeckeCoeff f 0 = 0 := by
  simp [normHeckeCoeff]

@[simp, grind =] theorem normHeckeCoeff_one (f : Newform N (k : ℤ)) : normHeckeCoeff f 1 = 1 := by
  simp [normHeckeCoeff, f.qExpansion_coeff_one]

/-- At positive indices `0 < n`, `normHeckeCoeff` divides `a_n(f)` by `n ^ ((k - 1) / 2)`. -/
theorem normHeckeCoeff_of_pos (f : Newform N (k : ℤ)) {n : ℕ} (hn : 0 < n) :
    normHeckeCoeff f n = (qExpansion 1 f.toCuspForm).coeff n /
      (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) := by
  rw [normHeckeCoeff, ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne']

/-- Recovering the `q`-expansion coefficient from `normHeckeCoeff` at every `n : ℕ`. -/
theorem qExpansion_coeff_eq_normHeckeCoeff_mul (f : Newform N (k : ℤ)) (n : ℕ) :
    (qExpansion 1 f.toCuspForm).coeff n =
      normHeckeCoeff f n * (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [CuspFormClass.qExpansion_coeff_zero f.toCuspForm one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map N)]
  · have hpos : 0 < (n : ℝ) ^ (((k : ℝ) - 1) / 2) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) _
    rw [normHeckeCoeff_of_pos f (Nat.pos_of_ne_zero hn),
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]

/-- In weight `k = 1`, `normHeckeCoeff` equals the `q`-expansion coefficient sequence. -/
theorem normHeckeCoeff_of_weight_eq_one (hk : k = 1) (f : Newform N (k : ℤ)) (n : ℕ) :
    normHeckeCoeff f n = (qExpansion 1 f.toCuspForm).coeff n := by
  subst hk; rcases eq_or_ne n 0 with rfl | hn
  · simp [CuspFormClass.qExpansion_coeff_zero f.toCuspForm one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map N)]
  · simp [normHeckeCoeff, hn]

/-- Coprime multiplicativity of `normHeckeCoeff`: `λ_f(m * n) = λ_f(m) * λ_f(n)`. -/
theorem normHeckeCoeff_mul_of_coprime (f : Newform N (k : ℤ)) {m n : ℕ} (hmn : m.Coprime n) :
    normHeckeCoeff f (m * n) = normHeckeCoeff f m * normHeckeCoeff f n := by
  rcases eq_or_ne m 0 with rfl | hm; · simp
  rcases eq_or_ne n 0 with rfl | hn; · simp
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hcoeff : (qExpansion 1 f.toCuspForm).coeff (m * n) =
      (qExpansion 1 f.toCuspForm).coeff m * (qExpansion 1 f.toCuspForm).coeff n := by
    simpa only [f.toEigenform_toCuspForm] using
      f.toEigenform.qExpansion_coeff_mul f.toEigenform_qExpansion_coeff_one hmn
  rw [normHeckeCoeff_of_pos f (mul_pos hm_pos hn_pos), normHeckeCoeff_of_pos f hm_pos,
    normHeckeCoeff_of_pos f hn_pos, hcoeff, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n), Complex.ofReal_mul, mul_div_mul_comm]

/-- As an `ArithmeticFunction ℂ`, `normHeckeCoeff f` is multiplicative. -/
theorem isMultiplicative_normHeckeCoeff (f : Newform N (k : ℤ)) :
    ArithmeticFunction.IsMultiplicative
      (⟨normHeckeCoeff f, normHeckeCoeff_zero f⟩ : ArithmeticFunction ℂ) :=
  ⟨normHeckeCoeff_one f, fun hmn ↦ normHeckeCoeff_mul_of_coprime f hmn⟩

private theorem qExpansion_coeff_mul_eq_sum_divisors_gcd (f : Newform N (k : ℤ)) {m n : ℕ}
    (hn : n ≠ 0) :
    (qExpansion 1 f.toCuspForm).coeff m * (qExpansion 1 f.toCuspForm).coeff n =
      ∑ d ∈ (Nat.gcd m n).divisors, f.dirichletLift d * (d : ℂ) ^ ((k : ℤ) - 1) *
        (qExpansion 1 f.toCuspForm).coeff (m * n / d ^ 2) := by
  have heig := f.heckeRingHomCuspCharSpace_heckeTCompositeGamma0_eq_qExpansion_coeff_smul
    ⟨n, Nat.pos_of_ne_zero hn⟩
  simp only [PNat.mk_coe] at heig
  have hformula := qExpansion_coeff_heckeRingHomCuspCharSpace_heckeTCompositeGamma0 hn
    ⟨f.toCuspForm, f.mem_charSpace⟩ m
  rw [heig, Submodule.coe_smul, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N),
    PowerSeries.coeff_smul, smul_eq_mul, mul_comm] at hformula
  simpa only [_root_.HeckeRing.GL2.Newform.dirichletLift_def] using hformula

/-- **Hecke product formula for analytically normalized coefficients**: for every `1 ≤ m` and
`1 ≤ n`, `λ_f(m) * λ_f(n) = ∑_{d ∣ gcd(m, n)} χ(d) * λ_f(m * n / d ^ 2)`. -/
theorem normHeckeCoeff_mul_normHeckeCoeff (f : Newform N (k : ℤ)) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    normHeckeCoeff f m * normHeckeCoeff f n =
      ∑ d ∈ (Nat.gcd m n).divisors, f.dirichletLift d * normHeckeCoeff f (m * n / d ^ 2) := by
  let e : ℝ := ((k : ℝ) - 1) / 2
  rw [normHeckeCoeff_of_pos f hm, normHeckeCoeff_of_pos f hn, div_mul_div_comm,
    qExpansion_coeff_mul_eq_sum_divisors_gcd f (by omega), Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ Nat.gcd m n := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hd2_dvd : d ^ 2 ∣ m * n :=
    sq d ▸ Nat.mul_dvd_mul (Nat.dvd_gcd_iff.mp hd_dvd).1 (Nat.dvd_gcd_iff.mp hd_dvd).2
  have hq_pos : 0 < m * n / d ^ 2 :=
    Nat.div_pos (Nat.le_of_dvd (mul_pos hm hn) hd2_dvd) (pow_pos hd_pos 2)
  have hd_sq_pow : ((((d : ℝ) ^ 2) ^ e : ℝ) : ℂ) = (d : ℂ) ^ ((k : ℤ) - 1) := by
    have hexp : (2 : ℝ) * e = (((k : ℤ) - 1 : ℤ) : ℝ) := by dsimp [e]; push_cast; ring
    rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg d), Nat.cast_ofNat,
      hexp, Real.rpow_intCast, Complex.ofReal_zpow, Complex.ofReal_natCast]
  have hprod_pow : ((((m : ℝ) ^ e : ℝ) : ℂ) * (((n : ℝ) ^ e : ℝ) : ℂ)) =
      ((((m * n / d ^ 2 : ℕ) : ℝ) ^ e : ℝ) : ℂ) * ((d : ℂ) ^ ((k : ℤ) - 1)) := by
    have hreal : (m : ℝ) ^ e * (n : ℝ) ^ e =
        ((m * n / d ^ 2 : ℕ) : ℝ) ^ e * ((d : ℝ) ^ 2) ^ e := by
      rw [← Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n),
        ← Real.mul_rpow (Nat.cast_nonneg _) (sq_nonneg _)]
      congr 1; exact_mod_cast (Nat.div_mul_cancel hd2_dvd).symm
    rw [← Complex.ofReal_mul, hreal, Complex.ofReal_mul, hd_sq_pow]
  have hd_zpow_ne : (d : ℂ) ^ ((k : ℤ) - 1) ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.mpr hd_pos.ne')
  have hq_pow_ne : ((((m * n / d ^ 2 : ℕ) : ℝ) ^ e : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hq_pos) e).ne'
  rw [normHeckeCoeff_of_pos f hq_pos]
  change _ / ((((m : ℝ) ^ e : ℝ) : ℂ) * (((n : ℝ) ^ e : ℝ) : ℂ)) =
    f.dirichletLift d * (_ / ((((m * n / d ^ 2 : ℕ) : ℝ) ^ e : ℝ) : ℂ))
  rw [hprod_pow]; field_simp [hd_zpow_ne, hq_pow_ne]

/-- Trivial-nebentypus specialization of `normHeckeCoeff_mul_normHeckeCoeff` when
`gcd(m, n)` is coprime to `N`. -/
theorem normHeckeCoeff_mul_normHeckeCoeff_of_χ_eq_one (f : Newform N (k : ℤ)) (hχ : f.χ = 1)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : (Nat.gcd m n).Coprime N) :
    normHeckeCoeff f m * normHeckeCoeff f n =
      ∑ d ∈ (Nat.gcd m n).divisors, normHeckeCoeff f (m * n / d ^ 2) := by
  rw [normHeckeCoeff_mul_normHeckeCoeff f hm hn]; refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [f.dirichletLift_apply_of_coprime (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hd)),
    hχ, MonoidHom.one_apply, Units.val_one, one_mul]

/-- At level `N = 1`, `λ_f(m) * λ_f(n) = ∑_{d ∣ gcd(m, n)} λ_f(m * n / d ^ 2)`. -/
theorem normHeckeCoeff_mul_normHeckeCoeff_levelOne (f : Newform 1 (k : ℤ)) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    normHeckeCoeff f m * normHeckeCoeff f n =
      ∑ d ∈ (Nat.gcd m n).divisors, normHeckeCoeff f (m * n / d ^ 2) :=
  normHeckeCoeff_mul_normHeckeCoeff_of_χ_eq_one f (Subsingleton.elim _ _) hm hn
    (Nat.coprime_one_right _)

/-- Every self-dual newform has purely real analytically normalized Hecke coefficients. -/
theorem im_normHeckeCoeff_eq_zero_of_isSelfDual (f : Newform N (k : ℤ)) (hf : f.IsSelfDual)
    (n : ℕ) : (normHeckeCoeff f n).im = 0 := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [normHeckeCoeff_of_pos f (Nat.pos_of_ne_zero hn), Complex.div_ofReal_im,
    (f.isSelfDual_iff_forall_im_coeff_eq_zero.mp hf) n, zero_div]

/-- Every newform with trivial nebentypus has purely real normalized Hecke coefficients. -/
theorem im_normHeckeCoeff_eq_zero_of_χ_eq_one (f : Newform N (k : ℤ)) (hχ : f.χ = 1) (n : ℕ) :
    (normHeckeCoeff f n).im = 0 :=
  im_normHeckeCoeff_eq_zero_of_isSelfDual f (f.isSelfDual_of_χ_eq_one hχ) n

/-- Every level-one newform has purely real normalized Hecke coefficients. -/
theorem im_normHeckeCoeff_eq_zero_levelOne (f : Newform 1 (k : ℤ)) (n : ℕ) :
    (normHeckeCoeff f n).im = 0 := im_normHeckeCoeff_eq_zero_of_χ_eq_one f (Subsingleton.elim _ _) n

/-- **Deligne's divisor bound in analytic normalization**: for `2 ≤ k`, `‖λ_f(n)‖ ≤ d(n)`. -/
@[megatheorem_corollary]
theorem norm_normHeckeCoeff_le_card_divisors (hk : 2 ≤ k) (f : Newform N (k : ℤ)) (n : ℕ) :
    ‖normHeckeCoeff f n‖ ≤ (n.divisors.card : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
  have hpos : 0 < (n : ℝ) ^ (((k : ℝ) - 1) / 2) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _
  rw [normHeckeCoeff_of_pos f hn1, norm_div, Complex.norm_of_nonneg hpos.le, div_le_iff₀ hpos]
  exact f.norm_qExpansion_coeff_le hk hn1

end NormHeckeCoeff

section AnalyticL

variable {N : ℕ} [NeZero N] {k : ℕ}

/-- The analytically normalized $L$-function `L_{\mathrm{an}}(s, f) = L(s + (k - 1) / 2, f)` of a
positive-weight cuspidal newform `f`, centered so the functional equation links `s` and `1 - s`. -/
noncomputable def analyticL (hk : 1 ≤ k) (f : Newform N (k : ℤ)) (s : ℂ) : ℂ :=
  ModularForm.L (by exact_mod_cast hk : (0 : ℤ) < (k : ℤ)) f.toCuspForm (s + ((k : ℂ) - 1) / 2)

/-- Explicit defining formula for `PaperLib.HeckeRing.GL2.Newform.analyticL`. -/
theorem analyticL_def (hk : 1 ≤ k) (f : Newform N (k : ℤ)) (s : ℂ) :
    analyticL hk f s = ModularForm.L (by exact_mod_cast hk : (0 : ℤ) < (k : ℤ)) f.toCuspForm
      (s + ((k : ℂ) - 1) / 2) := by rw [analyticL]

/-- In weight `k = 1`, `analyticL` coincides with `ModularForm.L` without shift. -/
theorem analyticL_of_weight_eq_one (hk1 : k = 1) (f : Newform N (k : ℤ)) (s : ℂ) :
    analyticL (by omega) f s =
      ModularForm.L (by omega : (0 : ℤ) < (k : ℤ)) f.toCuspForm s := by subst hk1; simp [analyticL]

/-- `analyticL hk f` is entire on `ℂ`. -/
theorem differentiable_analyticL (hk : 1 ≤ k) (f : Newform N (k : ℤ)) :
    Differentiable ℂ (analyticL hk f) :=
  (CuspForm.differentiable_L (by exact_mod_cast hk) f.toCuspForm).comp
    (differentiable_id.add_const _)

/-- Each Dirichlet-series term of `normHeckeCoeff f` at `s` equals the corresponding term of the
unnormalized `q`-expansion coefficient sequence at `s + (k - 1) / 2`. -/
theorem LSeries_term_normHeckeCoeff (f : Newform N (k : ℤ)) (s : ℂ) (n : ℕ) :
    LSeries.term (normHeckeCoeff f) s n =
      LSeries.term (fun m ↦ (qExpansion 1 f.toCuspForm).coeff m) (s + ((k : ℂ) - 1) / 2) n := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  have hshift : (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) = (n : ℂ) ^ (((k : ℂ) - 1) / 2) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]; push_cast; rfl
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
    normHeckeCoeff_of_pos f (Nat.pos_of_ne_zero hn), div_div, hshift, add_comm s,
    Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]

/-- Shift identity identifying `LSeries (normHeckeCoeff f) s` with the `q`-expansion `LSeries`. -/
theorem LSeries_normHeckeCoeff_eq (f : Newform N (k : ℤ)) (s : ℂ) :
    LSeries (normHeckeCoeff f) s =
      LSeries (fun m ↦ (qExpansion 1 f.toCuspForm).coeff m) (s + ((k : ℂ) - 1) / 2) :=
  tsum_congr (LSeries_term_normHeckeCoeff f s)

/-- `LSeries (normHeckeCoeff f)` converges absolutely on `1 < s.re`. -/
theorem LSeriesSummable_normHeckeCoeff (f : Newform N (k : ℤ)) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (normHeckeCoeff f) s := by
  have hre : (((k : ℤ) : ℝ) + 1) / 2 < (s + ((k : ℂ) - 1) / 2).re := by
    simp only [add_re, sub_re, natCast_re, one_re, div_ofNat_re, Int.cast_natCast]; linarith
  have hsum := CuspForm.LSeriesSummable_qExpansion_coeff f.toCuspForm hre
  rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at hsum
  exact hsum.congr fun n ↦ (LSeries_term_normHeckeCoeff f s n).symm

/-- The abscissa of absolute convergence of `normHeckeCoeff f` is at most `1`. -/
theorem abscissaOfAbsConv_normHeckeCoeff_le (f : Newform N (k : ℤ)) :
    LSeries.abscissaOfAbsConv (normHeckeCoeff f) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
    LSeriesSummable_normHeckeCoeff f (by simpa using hy)

/-- On `1 < s.re`, `LSeries (normHeckeCoeff f) s` coincides with `analyticL hk f s`. -/
theorem LSeries_normHeckeCoeff_eq_analyticL (hk : 1 ≤ k) (f : Newform N (k : ℤ)) {s : ℂ}
    (hs : 1 < s.re) : LSeries (normHeckeCoeff f) s = analyticL hk f s := by
  let U : Set ℂ := {z : ℂ | 1 < z.re}
  have hU_an1 : AnalyticOnNhd ℂ (LSeries (normHeckeCoeff f)) U :=
    (LSeries_analyticOnNhd (normHeckeCoeff f)).mono fun z (hz : 1 < z.re) ↦
      (abscissaOfAbsConv_normHeckeCoeff_le f).trans_lt (by exact_mod_cast hz)
  have hU_an2 : AnalyticOnNhd ℂ (analyticL hk f) U :=
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_analyticL hk f)).mono
      (subset_univ U)
  have hev : LSeries (normHeckeCoeff f) =ᶠ[𝓝 (2 : ℂ)] analyticL hk f := by
    refine Filter.eventuallyEq_of_mem
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (3 / 2 : ℝ) < (2 : ℂ).re)) fun z (hz : 3 / 2 < z.re) ↦ ?_
    have hz_shift : ((k : ℤ) : ℝ) / 2 + 1 < (z + ((k : ℂ) - 1) / 2).re := by
      simp only [add_re, sub_re, natCast_re, one_re, div_ofNat_re, Int.cast_natCast]; linarith
    have hL := CuspForm.LSeries_qExpansion_coeff_eq (by exact_mod_cast hk : (0 : ℤ) < (k : ℤ))
      f.toCuspForm hz_shift
    rw [CongruenceSubgroup.strictWidthInfty_Gamma1, Complex.ofReal_one, Complex.one_cpow,
      one_mul] at hL
    exact (LSeries_normHeckeCoeff_eq f z).trans hL
  exact hU_an1.eqOn_of_preconnected_of_eventuallyEq hU_an2
    (convex_halfSpace_re_gt 1).isPreconnected (by simp [U] : (2 : ℂ) ∈ U) hev hs

/-- On `1 < s.re`, `analyticL hk f s` is nonvanishing by Euler-product convergence. -/
theorem analyticL_ne_zero_of_one_lt_re (hk : 1 ≤ k) (f : Newform N (k : ℤ)) {s : ℂ}
    (hs : 1 < s.re) : analyticL hk f s ≠ 0 := by
  rw [← LSeries_normHeckeCoeff_eq_analyticL hk f hs, LSeries_normHeckeCoeff_eq f]
  refine f.LSeries_ne_zero_of_lt_re ?_
  simp only [add_re, sub_re, natCast_re, one_re, div_ofNat_re, Int.cast_natCast]; linarith

private lemma exists_exp_bound_on_Ioi_one_of_modularForm {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Γ.IsArithmetic] {m : ℤ} {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F Γ m] (g : F) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ u ∈ Ioi (1 : ℝ),
      ‖g (ofComplex (I * u)) - valueAtInfty g‖ ≤ C * Real.exp (-c * u ^ (1 : ℝ)) := by
  obtain ⟨c, hc, hbigO⟩ := ModularFormClass.exp_decay_sub_atImInfty' g
  have htend : Tendsto (fun u : ℝ ↦ ofComplex (I * u)) atTop atImInfty := by
    rw [atImInfty, tendsto_comap_iff]; refine tendsto_id.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with u hu; simp [ofComplex_apply_of_im_pos, hu, ← coe_im]
  have hO : (fun u : ℝ ↦ g (ofComplex (I * u)) - valueAtInfty g) =O[atTop]
      fun u : ℝ ↦ Real.exp (-c * u) := by
    refine (hbigO.comp_tendsto htend).trans (EventuallyEq.isBigO ?_)
    filter_upwards [eventually_gt_atTop 0] with u hu; simp [ofComplex_apply_of_im_pos, hu, ← coe_im]
  obtain ⟨C₀, hR⟩ := Asymptotics.isBigO_iff.mp hO
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hR
  have hcont : ContinuousOn (fun u : ℝ ↦ g (ofComplex (I * u))) (Ioi 0) := by fun_prop
  have hsub : Icc (1 : ℝ) (max 1 R₀) ⊆ Ioi 0 := fun _ hu ↦ lt_of_lt_of_le zero_lt_one hu.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((hcont.mono hsub).sub continuousOn_const).norm.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
  refine ⟨max 0 (max C₀ M), c, le_max_left _ _, hc, fun u (hu : 1 < u) ↦ ?_⟩
  rw [Real.rpow_one]
  by_cases huR : u ≤ max 1 R₀
  · have hbd := hM u ⟨hu.le, huR⟩; rw [Real.norm_eq_abs] at hbd
    have hleM : ‖g (ofComplex (I * u)) - valueAtInfty g‖ * Real.exp (c * u) ≤ max 0 (max C₀ M) :=
      ((le_abs_self _).trans hbd).trans ((le_max_right C₀ M).trans (le_max_right 0 _))
    have hexp : Real.exp (c * u) * Real.exp (-c * u) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc ‖g (ofComplex (I * u)) - valueAtInfty g‖
        = (‖g (ofComplex (I * u)) - valueAtInfty g‖ * Real.exp (c * u)) * Real.exp (-c * u) := by
          rw [mul_assoc, hexp, mul_one]
      _ ≤ max 0 (max C₀ M) * Real.exp (-c * u) :=
          mul_le_mul_of_nonneg_right hleM (Real.exp_pos _).le
  · have h1 := hR₀ u ((le_max_right 1 R₀).trans (le_of_not_ge huR))
    rw [Real.norm_eq_abs, Real.abs_exp] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C₀ M).trans (le_max_right 0 _)) (Real.exp_pos _).le)

/-- **Whole-plane order-one growth of `analyticL`**: `analyticL hk f` has order at most `1`. -/
theorem orderLE_analyticL (hk : 1 ≤ k) (f : Newform N (k : ℤ)) :
    TauCeti.OrderLE (analyticL hk f) 1 := by
  open ConjAct Pointwise in
  have : Subgroup.IsArithmetic
      (toConjAct (ModularGroup.S : GL (Fin 2) ℝ)⁻¹ •
        ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))) := by
    convert Subgroup.IsArithmetic.conj
      ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) ↑(ModularGroup.S⁻¹)
    simp only [map_inv]
    exact congrArg Inv.inv <| Units.ext <| Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [ModularGroup.S]
  have hk' : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  obtain ⟨C₁, c₁, hC₁, hc₁, hb₁⟩ := exists_exp_bound_on_Ioi_one_of_modularForm f.toCuspForm
  obtain ⟨C₂, c₂, hC₂, hc₂, hb₂⟩ :=
    exists_exp_bound_on_Ioi_one_of_modularForm (ModularForm.translate f.toCuspForm ModularGroup.S)
  let P := ModularForm.weakFEPair hk' f.toCuspForm
  have hstrong : IsStrongFEPair P := CuspForm.isStrongFEPair hk' f.toCuspForm
  have hord_Λ₀ : TauCeti.OrderLE P.Λ₀ 1 :=
    P.orderLE_Λ₀_of_norm_sub_le_exp_neg_mul_rpow hC₁ hc₁ zero_lt_one hC₂ hc₂ zero_lt_one hb₁ hb₂
  have hΛ_eq : ModularForm.Λ hk' f.toCuspForm = P.Λ₀ := by
    ext s; change P.Λ s = P.Λ₀ s
    rw [WeakFEPair.Λ, hstrong.hf₀, hstrong.hg₀, smul_zero, smul_zero, sub_zero, sub_zero]
  have hL_eq : ModularForm.L hk' f.toCuspForm =
      fun s ↦ ModularForm.Λ hk' f.toCuspForm s * (2 * (Complex.Gammaℂ s)⁻¹) := by
    rw [ModularForm.L, Function.update_eq_self_iff.mpr (by
      simp [(CuspFormClass.zero_at_infty f.toCuspForm).valueAtInfty_eq_zero, Complex.Gammaℂ])]
    ext s; rw [div_eq_mul_inv]
  have hinvG : TauCeti.OrderLE (fun s : ℂ ↦ (Complex.Gammaℂ s)⁻¹) 1 :=
    TauCeti.orderLE_one_of_norm_le_exp_mul_log Complex.norm_inv_Gammaℂ_le_exp_mul_log
  have hord_L : TauCeti.OrderLE (ModularForm.L hk' f.toCuspForm) 1 := by
    rw [hL_eq, hΛ_eq]; exact hord_Λ₀.mul (hinvG.const_mul 2)
  rw [show analyticL hk f = fun s ↦ ModularForm.L hk' f.toCuspForm (1 * s + ((k : ℂ) - 1) / 2) by
    ext s; simp [analyticL]]
  exact hord_L.comp_mul_add 1 (((k : ℂ) - 1) / 2)

/-- `analyticL hk f` has finite growth order on `ℂ`. -/
theorem isFiniteOrder_analyticL (hk : 1 ≤ k) (f : Newform N (k : ℤ)) :
    TauCeti.IsFiniteOrder (analyticL hk f) := (orderLE_analyticL hk f).isFiniteOrder

end AnalyticL

section Sym2

variable {N : ℕ} [NeZero N] {k : ℕ}

/-- The `n`-th Shimura symmetric-square Dirichlet coefficient of a cuspidal newform `f`, defined
for `n ≥ 1` by `∑_{d ∣ n, IsSquare d} χ(√d)² λ_f((n / d)²)` and `0` at `n = 0`. -/
noncomputable def sym2Coeff (f : Newform N (k : ℤ)) (n : ℕ) : ℂ :=
  if n = 0 then 0 else ∑ d ∈ n.divisors.filter IsSquare,
    (f.dirichletLift (Nat.sqrt d)) ^ 2 * normHeckeCoeff f ((n / d) ^ 2)

/-- Explicit defining formula for `PaperLib.HeckeRing.GL2.Newform.sym2Coeff`. -/
theorem sym2Coeff_def (f : Newform N (k : ℤ)) (n : ℕ) :
    sym2Coeff f n = if n = 0 then 0 else ∑ d ∈ n.divisors.filter IsSquare,
      (f.dirichletLift (Nat.sqrt d)) ^ 2 * normHeckeCoeff f ((n / d) ^ 2) := by rw [sym2Coeff]

@[simp, grind =]
theorem sym2Coeff_zero (f : Newform N (k : ℤ)) : sym2Coeff f 0 = 0 := by simp [sym2Coeff]

@[simp, grind =]
theorem sym2Coeff_one (f : Newform N (k : ℤ)) : sym2Coeff f 1 = 1 := by
  have h1 : (1 : ℕ).divisors.filter IsSquare = {1} := by
    ext d; simp only [Finset.mem_filter, Nat.divisors_one, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun hd ↦ by subst hd; exact ⟨rfl, IsSquare.one⟩⟩
  rw [sym2Coeff, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, h1, sum_singleton]
  simp [Nat.sqrt_one]

private noncomputable def sqCharSeq (f : Newform N (k : ℤ)) (d : ℕ) : ℂ :=
  if d = 0 then 0 else if IsSquare d then (f.dirichletLift (Nat.sqrt d)) ^ 2 else 0

private noncomputable def sqHeckeSeq (f : Newform N (k : ℤ)) (m : ℕ) : ℂ :=
  normHeckeCoeff f (m ^ 2)

private lemma sym2Coeff_eq_convolution (f : Newform N (k : ℤ)) :
    sym2Coeff f = LSeries.convolution (sqCharSeq f) (sqHeckeSeq f) := by
  ext n; rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [sym2Coeff, ite_eq_right_iff.mpr fun h ↦ absurd h hn, LSeries.convolution_def]; dsimp only
  rw [Nat.sum_divisorsAntidiagonal (fun a b ↦ sqCharSeq f a * sqHeckeSeq f b), Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  rw [sqCharSeq, sqHeckeSeq, ite_eq_right_iff.mpr fun h ↦ absurd h hd0]; split_ifs <;> simp

private lemma isSquare_mul_iff_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m.Coprime n) : IsSquare (m * n) ↔ IsSquare m ∧ IsSquare n := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨a * b, by rw [ha, hb]; ring⟩⟩
  have hr0 : r ≠ 0 := by rintro rfl; exact mul_ne_zero hm hn hr
  have hsq_of_even : ∀ {x : ℕ}, x ≠ 0 → (∀ p : ℕ, Even (x.factorization p)) → IsSquare x := by
    intro x hx heven; refine ⟨∏ p ∈ x.primeFactors, p ^ (x.factorization p / 2), ?_⟩
    rw [← Finset.prod_mul_distrib]
    have hprod : ∏ p ∈ x.primeFactors, p ^ (x.factorization p / 2) * p ^ (x.factorization p / 2) =
        ∏ p ∈ x.primeFactors, p ^ (x.factorization p) := Finset.prod_congr rfl fun p _ ↦ by
      rw [← pow_add, ← two_mul, Nat.mul_div_cancel' (even_iff_two_dvd.mp (heven p))]
    rw [hprod]; exact Nat.prod_primeFactors_pow_factorization hx
  have hpart : ∀ {x y : ℕ}, x.Coprime y → ∀ p : ℕ,
      Even (x.factorization p + y.factorization p) → Even (x.factorization p) := by
    intro x y hxy p hev; by_cases hp : p.Prime
    · by_cases hpx : p ∣ x
      · have hpy : ¬ p ∣ y := fun hpy ↦ hp.not_dvd_one (hxy.gcd_eq_one ▸ Nat.dvd_gcd hpx hpy)
        simpa [Nat.factorization_eq_zero_of_not_dvd hpy] using hev
      · simp [Nat.factorization_eq_zero_of_not_dvd hpx]
    · simp [Nat.factorization_eq_zero_of_not_prime x hp]
  have hsum_even : ∀ p : ℕ, Even (m.factorization p + n.factorization p) := fun p ↦ by
    have h1 := Finsupp.ext_iff.mp (Nat.factorization_mul hm hn) p
    have h2 := Finsupp.ext_iff.mp (Nat.factorization_mul hr0 hr0) p
    simp only [Finsupp.add_apply, hr] at h1 h2; exact ⟨r.factorization p, by omega⟩
  exact ⟨hsq_of_even hm fun p ↦ hpart hmn p (hsum_even p),
    hsq_of_even hn fun p ↦ hpart hmn.symm p (by simpa [add_comm] using hsum_even p)⟩

private lemma isMultiplicative_sqCharSeq (f : Newform N (k : ℤ)) :
    ArithmeticFunction.IsMultiplicative (toArithmeticFunction (sqCharSeq f)) := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [toArithmeticFunction, sqCharSeq, IsSquare.one], fun {m n} hm hn hmn ↦ ?_⟩
  simp only [toArithmeticFunction, ArithmeticFunction.coe_mk, sqCharSeq, mul_ne_zero hm hn,
    hm, hn, ↓reduceIte]
  by_cases hsq : IsSquare (m * n)
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (isSquare_mul_iff_of_coprime hm hn hmn).mp hsq
    have hsq_m : IsSquare m := ⟨a, ha⟩
    have hsq_n : IsSquare n := ⟨b, hb⟩
    simp only [hsq, hsq_m, hsq_n, ↓reduceIte]
    rw [ha, hb, show a * a * (b * b) = (a * b) * (a * b) by ring, Nat.sqrt_eq, Nat.sqrt_eq,
      Nat.sqrt_eq, Nat.cast_mul, map_mul, mul_pow]
  · rcases not_and_or.mp (fun h ↦ hsq ((isSquare_mul_iff_of_coprime hm hn hmn).mpr h)) with h1 | h2
    · simp [hsq, h1]
    · simp [hsq, h2]

private lemma isMultiplicative_sqHeckeSeq (f : Newform N (k : ℤ)) :
    ArithmeticFunction.IsMultiplicative (toArithmeticFunction (sqHeckeSeq f)) := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [toArithmeticFunction, sqHeckeSeq], fun {m n} hm hn hmn ↦ ?_⟩
  simp only [toArithmeticFunction, ArithmeticFunction.coe_mk, mul_ne_zero hm hn, hm, hn,
    ↓reduceIte, sqHeckeSeq]; rw [mul_pow]; exact normHeckeCoeff_mul_of_coprime f (hmn.pow 2 2)

/-- As an `ArithmeticFunction ℂ`, `sym2Coeff f` is multiplicative. -/
theorem isMultiplicative_sym2Coeff (f : Newform N (k : ℤ)) :
    ArithmeticFunction.IsMultiplicative
      (⟨sym2Coeff f, sym2Coeff_zero f⟩ : ArithmeticFunction ℂ) := by
  have heq : (⟨sym2Coeff f, sym2Coeff_zero f⟩ : ArithmeticFunction ℂ) =
      toArithmeticFunction (sqCharSeq f) * toArithmeticFunction (sqHeckeSeq f) := by
    ext n; change sym2Coeff f n = LSeries.convolution (sqCharSeq f) (sqHeckeSeq f) n
    rw [sym2Coeff_eq_convolution]
  rw [heq]; exact (isMultiplicative_sqCharSeq f).mul (isMultiplicative_sqHeckeSeq f)

@[simp, grind =] theorem sym2Coeff_prime (f : Newform N (k : ℤ)) {p : ℕ} (hp : p.Prime) :
    sym2Coeff f p = normHeckeCoeff f (p ^ 2) := by
  have hfilter : p.divisors.filter IsSquare = {1} := by
    rw [hp.divisors]; ext d
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hmem, hsq⟩ ↦ ?_, fun hd ↦ by subst hd; exact ⟨Or.inl rfl, IsSquare.one⟩⟩
    rcases hmem with rfl | rfl; · rfl
    exact absurd hsq hp.not_isSquare
  simp [sym2Coeff, hp.ne_zero, hfilter]

/-- At every prime `p`, `λ_f(p)² = χ(p) + a_{\mathrm{sym}^2 f}(p)`. -/
theorem normHeckeCoeff_prime_sq_eq (f : Newform N (k : ℤ)) {p : ℕ} (hp : p.Prime) :
    normHeckeCoeff f p ^ 2 = f.dirichletLift p + sym2Coeff f p := by
  rw [sq, normHeckeCoeff_mul_normHeckeCoeff f hp.one_le hp.one_le, Nat.gcd_self, hp.divisors,
    Finset.sum_pair hp.one_lt.ne, one_pow, Nat.div_one, ← sq p, ← sym2Coeff_prime f hp,
    Nat.div_self (pow_pos hp.pos 2), Nat.cast_one, map_one, one_mul, normHeckeCoeff_one f,
    mul_one, add_comm]

/-- Every self-dual newform has purely real symmetric-square Dirichlet coefficients. -/
theorem im_sym2Coeff_eq_zero_of_isSelfDual (f : Newform N (k : ℤ)) (hf : f.IsSelfDual) (n : ℕ) :
    (sym2Coeff f n).im = 0 := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [sym2Coeff, ite_eq_right_iff.mpr fun h ↦ absurd h hn, Complex.im_sum]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  have hchar_im : ((f.dirichletLift (Nat.sqrt d)) ^ 2).im = 0 := by
    by_cases hcop : (Nat.sqrt d).Coprime N
    · rw [hf.dirichletLift_sq_eq_one hcop, one_im]
    · rw [f.dirichletLift_apply_eq_zero _ hcop, zero_pow two_ne_zero, zero_im]
  rw [mul_im, hchar_im, im_normHeckeCoeff_eq_zero_of_isSelfDual f hf _, mul_zero, zero_mul,
    add_zero]

/-- Every newform with trivial nebentypus has purely real symmetric-square coefficients. -/
theorem im_sym2Coeff_eq_zero_of_χ_eq_one (f : Newform N (k : ℤ)) (hχ : f.χ = 1) (n : ℕ) :
    (sym2Coeff f n).im = 0 := im_sym2Coeff_eq_zero_of_isSelfDual f (f.isSelfDual_of_χ_eq_one hχ) n

/-- Every level-one newform has purely real symmetric-square coefficients. -/
theorem im_sym2Coeff_eq_zero_levelOne (f : Newform 1 (k : ℤ)) (n : ℕ) :
    (sym2Coeff f n).im = 0 := im_sym2Coeff_eq_zero_of_χ_eq_one f (Subsingleton.elim _ _) n

private lemma LSeriesSummable_sqCharSeq (f : Newform N (k : ℤ)) {s : ℂ} (hs : 1 / 2 < s.re) :
    LSeriesSummable (sqCharSeq f) s := by
  have hp : Summable fun m : ℕ ↦ ((m : ℝ) ^ (2 * s.re))⁻¹ :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hsq_inj : Function.Injective (fun m : ℕ ↦ m * m) := fun _ _ hab ↦ Nat.mul_self_inj.mp hab
  have hsub : Summable fun n : ℕ ↦ ‖LSeries.term (sqCharSeq f) s n‖ := by
    have hdom : ∀ m : ℕ, ‖LSeries.term (sqCharSeq f) s (m * m)‖ ≤ ((m : ℝ) ^ (2 * s.re))⁻¹ := by
      intro m; rcases eq_or_ne m 0 with rfl | hm
      · simp [Real.zero_rpow (by linarith : 2 * s.re ≠ 0)]
      · have hm2 : m * m ≠ 0 := mul_ne_zero hm hm
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
        rw [LSeries.term_of_ne_zero hm2, norm_div,
          Complex.norm_natCast_cpow_of_pos (mul_pos hm_pos hm_pos)]
        have hnum : ‖sqCharSeq f (m * m)‖ ≤ 1 := by
          simp only [sqCharSeq, hm2, ↓reduceIte, IsSquare.mul_self m, norm_pow]
          exact pow_le_one₀ (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)
        have hden : (((m * m : ℕ) : ℝ) ^ s.re) = (m : ℝ) ^ (2 * s.re) := by
          rw [← sq, Nat.cast_pow, ← Real.rpow_natCast (m : ℝ) 2,
            ← Real.rpow_mul (Nat.cast_nonneg m), Nat.cast_ofNat]
        rw [hden, ← one_div]; exact div_le_div_of_nonneg_right hnum (by positivity)
    refine (Function.Injective.summable_iff hsq_inj ?_).mp
      (hp.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom)
    intro n hn; have hnsq : ¬ IsSquare n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩
    rcases eq_or_ne n 0 with rfl | hn0; · simp
    simp [sqCharSeq, hn0, hnsq]
  exact hsub.of_norm

/-- Unconditional absolute convergence of `LSeries (sym2Coeff f)` on `2 < s.re` in Lean with
standard axioms, deduced from Hecke's cusp-form bound `a_n(f) = O(n ^ (k / 2))`. -/
theorem LSeriesSummable_sym2Coeff (f : Newform N (k : ℤ)) {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable (sym2Coeff f) s := by
  rw [sym2Coeff_eq_convolution]
  refine (LSeriesSummable_sqCharSeq f (by linarith)).convolution
    (LSeriesSummable_of_isBigO_rpow (x := (2 : ℝ)) hs ?_)
  have hc := CuspFormClass.qExpansion_isBigO f.toCuspForm
  rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at hc
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp
    (hc.comp_tendsto ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_id))
  refine Asymptotics.isBigO_iff.mpr ⟨|C| + 1, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with m hm hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  rw [sqHeckeSeq, normHeckeCoeff_of_pos f (pow_pos hm1 2), norm_div,
    Complex.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hm_pos.le _), show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  simp only [Function.comp_apply, id_eq] at hm
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hm
  have hdiv : (((m ^ 2 : ℕ) : ℝ) ^ (((k : ℤ) : ℝ) / 2)) /
      (((m ^ 2 : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2)) = (m : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul hm_pos.le,
      ← Real.rpow_mul hm_pos.le, Nat.cast_ofNat, Int.cast_natCast, ← Real.rpow_sub hm_pos,
      show (2 : ℝ) * ((k : ℝ) / 2) - 2 * (((k : ℝ) - 1) / 2) = 1 by ring, Real.rpow_one]
  calc ‖(qExpansion 1 f.toCuspForm).coeff (m ^ 2)‖ / (((m ^ 2 : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2))
      ≤ (C * (((m ^ 2 : ℕ) : ℝ) ^ (((k : ℤ) : ℝ) / 2))) /
          (((m ^ 2 : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2)) :=
        div_le_div_of_nonneg_right hm (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = C * (m : ℝ) := by rw [mul_div_assoc, hdiv]
    _ ≤ (|C| + 1) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) hm_pos.le

/-- **Sharp symmetric-square abscissa via Deligne's bound**: for `2 ≤ k`, `LSeries (sym2Coeff f)`
converges absolutely on `1 < s.re`. -/
@[megatheorem_corollary]
theorem LSeriesSummable_sym2Coeff_of_two_le_weight (hk : 2 ≤ k) (f : Newform N (k : ℤ)) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable (sym2Coeff f) s := by
  rw [sym2Coeff_eq_convolution]
  refine (LSeriesSummable_sqCharSeq f (by linarith)).convolution ?_
  let δ : ℝ := (s.re - 1) / 4
  obtain ⟨C, _, hC⟩ := TauCeti.exists_pos_card_divisors_le_rpow (by dsimp [δ]; linarith : 0 < δ)
  refine LSeriesSummable_of_isBigO_rpow (x := 1 + 2 * δ) (by dsimp [δ]; linarith)
    (Asymptotics.IsBigO.of_bound C ?_)
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [sqHeckeSeq, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hm_pos.le _),
    show 1 + 2 * δ - 1 = 2 * δ by ring]
  calc ‖normHeckeCoeff f (m ^ 2)‖
      ≤ ((m ^ 2).divisors.card : ℝ) := norm_normHeckeCoeff_le_card_divisors hk f (m ^ 2)
    _ ≤ C * ((m ^ 2 : ℕ) : ℝ) ^ δ := hC (m ^ 2)
    _ = C * (m : ℝ) ^ (2 * δ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul hm_pos.le, Nat.cast_ofNat]

private noncomputable def satakePowerSum (u v : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ range (n + 1), u ^ j * v ^ (n - j)

private lemma satakePowerSum_zero (u v : ℂ) : satakePowerSum u v 0 = 1 := by simp [satakePowerSum]

private lemma satakePowerSum_one (u v : ℂ) : satakePowerSum u v 1 = u + v := by
  rw [satakePowerSum, sum_range_succ, sum_range_one]; simp [add_comm]

private lemma satakePowerSum_rec (u v : ℂ) (n : ℕ) :
    satakePowerSum u v (n + 2) =
      (u + v) * satakePowerSum u v (n + 1) - (u * v) * satakePowerSum u v n := by
  have hu : satakePowerSum u v (n + 2) = u * satakePowerSum u v (n + 1) + v ^ (n + 2) := by
    rw [satakePowerSum, sum_range_succ', pow_zero, one_mul, Nat.sub_zero, satakePowerSum, mul_sum]
    refine congrArg (· + v ^ (n + 2)) (sum_congr rfl fun j _ ↦ ?_)
    rw [← mul_assoc, ← pow_succ', Nat.succ_sub_succ_eq_sub]
  have hv : v * satakePowerSum u v (n + 1) = (u * v) * satakePowerSum u v n + v ^ (n + 2) := by
    rw [satakePowerSum, mul_sum, sum_range_succ', pow_zero, one_mul, Nat.sub_zero, ← pow_succ',
      satakePowerSum, mul_sum]
    refine congrArg (· + v ^ (n + 2)) (sum_congr rfl fun j _ ↦ ?_)
    rw [Nat.succ_sub_succ_eq_sub, pow_succ']; ring
  linear_combination hu - hv

private lemma satakePowerSum_add_two_of_mul_eq_one {u v : ℂ} (huv : u * v = 1) (n : ℕ) :
    satakePowerSum u v (n + 2) = u ^ (n + 2) + v ^ (n + 2) + satakePowerSum u v n := by
  rw [satakePowerSum, sum_range_succ, Nat.sub_self, pow_zero, mul_one, sum_range_succ', pow_zero,
    one_mul, Nat.sub_zero]
  have hmid : ∑ j ∈ range (n + 1), u ^ (j + 1) * v ^ (n + 2 - (j + 1)) = satakePowerSum u v n := by
    rw [satakePowerSum]; refine sum_congr rfl fun j hj ↦ ?_
    have hsub : n + 2 - (j + 1) = n - j + 1 := by have := mem_range.mp hj; omega
    rw [hsub, pow_succ', pow_succ']; linear_combination (u ^ j * v ^ (n - j)) * huv
  rw [hmid]; ring

private lemma satakePowerSum_two_mul_succ {u v : ℂ} (huv : u * v = 1) (m : ℕ) :
    satakePowerSum u v (2 * (m + 1)) =
      satakePowerSum (u ^ 2) (v ^ 2) (m + 1) + satakePowerSum (u ^ 2) (v ^ 2) m := by
  have huv2 : u ^ 2 * v ^ 2 = 1 := by rw [← mul_pow, huv, one_pow]
  induction m with
  | zero =>
    rw [satakePowerSum_one, satakePowerSum_zero, show 2 * (0 + 1) = 0 + 2 by rfl,
      satakePowerSum_add_two_of_mul_eq_one huv 0, satakePowerSum_zero]
  | succ m ih =>
    rw [show 2 * (m + 1 + 1) = 2 * (m + 1) + 2 by ring,
      satakePowerSum_add_two_of_mul_eq_one huv (2 * (m + 1)), ih,
      satakePowerSum_add_two_of_mul_eq_one huv2 m]; ring

private lemma normHeckeCoeff_prime_pow_eq_satakePowerSum_levelOne (f : Newform 1 (k : ℤ))
    {p : ℕ} (hp : p.Prime) {u v : ℂ} (hsum : u + v = normHeckeCoeff f p) (huv : u * v = 1) :
    ∀ m : ℕ, normHeckeCoeff f (p ^ m) = satakePowerSum u v m
  | 0 => by simp [satakePowerSum_zero]
  | 1 => by rw [pow_one, satakePowerSum_one, hsum]
  | m + 2 => by
    have hrec_raw := f.toEigenform.qExpansion_coeff_prime_pow_add_two
      f.toEigenform_qExpansion_coeff_one hp m
    rw [f.toEigenform_toCuspForm, f.toEigenform_χ,
      DirichletCharacter.level_one (MulChar.ofUnitHom f.χ),
      MulChar.one_apply (isUnit_of_subsingleton _), one_mul] at hrec_raw
    set rp : ℝ := (p : ℝ) ^ (((k : ℝ) - 1) / 2)
    have hrp_ne : (rp : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _).ne'
    have hpow_rp : ∀ j : ℕ, ((((p ^ j : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) =
        (rp : ℂ) ^ j := fun j ↦ by
      rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) j, ← Real.rpow_mul (Nat.cast_nonneg p),
        mul_comm (j : ℝ), Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast, Complex.ofReal_pow]
    have hrp_sq : (rp : ℂ) ^ 2 = (p : ℂ) ^ ((k : ℤ) - 1) := by
      have hexp : (((k : ℝ) - 1) / 2) * 2 = (((k : ℤ) - 1 : ℤ) : ℝ) := by push_cast; ring
      rw [← Complex.ofReal_pow, ← Real.rpow_natCast rp 2, ← Real.rpow_mul (Nat.cast_nonneg p),
        Nat.cast_ofNat, hexp, Real.rpow_intCast, Complex.ofReal_zpow, Complex.ofReal_natCast]
    have hrec_norm : normHeckeCoeff f (p ^ (m + 2)) =
        normHeckeCoeff f p * normHeckeCoeff f (p ^ (m + 1)) - normHeckeCoeff f (p ^ m) := by
      rw [normHeckeCoeff_of_pos f (pow_pos hp.pos (m + 2)), normHeckeCoeff_of_pos f hp.pos,
        normHeckeCoeff_of_pos f (pow_pos hp.pos (m + 1)),
        normHeckeCoeff_of_pos f (pow_pos hp.pos m), hpow_rp (m + 2), hpow_rp (m + 1), hpow_rp m,
        show (((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) = (rp : ℂ) from rfl, hrec_raw, ← hrp_sq]
      field_simp [hrp_ne]; ring
    rw [hrec_norm, ← hsum,
      normHeckeCoeff_prime_pow_eq_satakePowerSum_levelOne f hp hsum huv (m + 1),
      normHeckeCoeff_prime_pow_eq_satakePowerSum_levelOne f hp hsum huv m,
      satakePowerSum_rec u v m, huv, one_mul]

private lemma sym2Coeff_prime_pow_eq_sum_satakePowerSum_levelOne (f : Newform 1 (k : ℤ))
    {p : ℕ} (hp : p.Prime) {u v : ℂ} (hsum : u + v = normHeckeCoeff f p) (huv : u * v = 1) :
    ∀ e : ℕ, sym2Coeff f (p ^ e) = ∑ a ∈ range (e + 1), satakePowerSum (u ^ 2) (v ^ 2) a
  | 0 => by simp [satakePowerSum_zero]
  | 1 => by
    rw [pow_one, sym2Coeff_prime f hp,
      normHeckeCoeff_prime_pow_eq_satakePowerSum_levelOne f hp hsum huv 2,
      show (2 : ℕ) = 2 * (0 + 1) by rfl, satakePowerSum_two_mul_succ huv 0,
      sum_range_succ, sum_range_one, add_comm]
  | e + 2 => by
    have hconv : ∀ n : ℕ, sym2Coeff f (p ^ n) =
        ∑ j ∈ range (n + 1), sqCharSeq f (p ^ j) * normHeckeCoeff f ((p ^ (n - j)) ^ 2) := by
      intro n; rw [congrFun (sym2Coeff_eq_convolution f) (p ^ n), LSeries.convolution_def]
      dsimp only
      rw [Nat.sum_divisorsAntidiagonal (fun a b ↦ sqCharSeq f a * sqHeckeSeq f b),
        Nat.divisors_prime_pow hp n, sum_map]
      refine sum_congr rfl fun j hj ↦ ?_
      simp only [Function.Embedding.coeFn_mk, sqHeckeSeq,
        Nat.pow_div (Nat.lt_succ_iff.mp (mem_range.mp hj)) hp.pos]
    have hsq_step : ∀ j : ℕ, sqCharSeq f (p ^ (j + 2)) = sqCharSeq f (p ^ j) := fun j ↦ by
      have hp0 : p ^ j ≠ 0 := pow_ne_zero j hp.ne_zero
      have hp2 : p ^ (j + 2) ≠ 0 := pow_ne_zero (j + 2) hp.ne_zero
      have hiff : IsSquare (p ^ (j + 2)) ↔ IsSquare (p ^ j) := by
        refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ⟨a * p, by rw [pow_add, ha]; ring⟩⟩
        have hvd : p ∣ m := (hp.dvd_mul.mp ⟨p ^ (j + 1), by rw [← hm, pow_succ']⟩).elim id id
        obtain ⟨a, rfl⟩ := hvd
        exact ⟨a, mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
          (by rw [pow_add] at hm; linear_combination hm)⟩
      have hchar_one : ∀ d : ℕ, (f.dirichletLift (Nat.sqrt d)) ^ 2 = 1 := fun d ↦ by
        rw [f.dirichletLift_apply_of_coprime (Nat.coprime_one_right _),
          Subsingleton.elim f.χ 1, MonoidHom.one_apply, Units.val_one, one_pow]
      simp only [sqCharSeq, hp2, hp0, ↓reduceIte, hchar_one, hiff]
    have hsplit : sym2Coeff f (p ^ (e + 2)) =
        normHeckeCoeff f (p ^ (2 * (e + 2))) + sym2Coeff f (p ^ e) := by
      rw [hconv (e + 2), hconv e, sum_range_succ', sum_range_succ']
      have h0 : sqCharSeq f 1 = 1 := by simp [sqCharSeq, IsSquare.one]
      have h1 : sqCharSeq f p = 0 := by simp [sqCharSeq, hp.ne_zero, hp.not_isSquare]
      rw [Nat.zero_add, pow_zero, pow_one, h0, h1, zero_mul, add_zero, one_mul, Nat.sub_zero,
        ← pow_mul, mul_comm (e + 2) 2, add_comm]
      congr 1; refine sum_congr rfl fun j _ ↦ ?_
      rw [hsq_step j, show e + 2 - (j + 1 + 1) = e - j by omega]
    rw [hsplit,
      normHeckeCoeff_prime_pow_eq_satakePowerSum_levelOne f hp hsum huv (2 * (e + 2)),
      sym2Coeff_prime_pow_eq_sum_satakePowerSum_levelOne f hp hsum huv e,
      satakePowerSum_two_mul_succ huv (e + 1),
      sum_range_succ (n := e + 2), sum_range_succ (n := e + 1)]; ring

/-- **Local Satake Euler factor of the Shimura symmetric-square $L$-series at level `1`**: for
`2 ≤ k`, `f : Newform 1 (k : ℤ)`, `1 < s.re`, and every prime `p`, there exist Satake roots
`α, β` of modulus `p ^ ((k - 1) / 2)` with `f.satakeParameters p = {α, β}` such that the local
prime-power series of `sym2Coeff f` is the degree-three Euler factor. -/
@[megatheorem_corollary]
theorem tsum_term_sym2Coeff_prime_pow_levelOne {k : ℕ} (hk : 2 ≤ k) (f : Newform 1 (k : ℤ))
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 < s.re) :
    ∃ α β : ℂ,
      f.satakeParameters p = {α, β} ∧
      ‖α‖ = (p : ℝ) ^ (((k : ℝ) - 1) / 2) ∧
      ‖β‖ = (p : ℝ) ^ (((k : ℝ) - 1) / 2) ∧
      (∑' e : ℕ, LSeries.term (sym2Coeff f) s (p ^ e)) =
        (1 - (α / (((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) ^ 2 * (p : ℂ) ^ (-s))⁻¹ *
          (1 - (β / (((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) ^ 2 * (p : ℂ) ^ (-s))⁻¹ *
          (1 - (p : ℂ) ^ (-s))⁻¹ := by
  obtain ⟨α, β, hsum_raw, hprod_raw, hα, hβ⟩ := f.hasPureSatakeParameters hk hp hp.not_dvd_one
  have hcop : p.Coprime 1 := Nat.coprime_one_right p
  have hpair : f.satakeParameters p = {α, β} := by
    rw [f.satakeParameters_eq_pair_iff, f.dirichletLift_apply_of_coprime hcop]
    exact ⟨hsum_raw,
      by rw [hprod_raw, show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast]⟩
  set rp : ℝ := (p : ℝ) ^ (((k : ℝ) - 1) / 2)
  have hrp_pos : 0 < rp := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _
  let u : ℂ := α / (rp : ℂ)
  let v : ℂ := β / (rp : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, hα, Complex.norm_of_nonneg hrp_pos.le, div_self hrp_pos.ne']
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_div, hβ, Complex.norm_of_nonneg hrp_pos.le, div_self hrp_pos.ne']
  have hsum : u + v = normHeckeCoeff f p := by
    rw [normHeckeCoeff_of_pos f hp.pos, ← hsum_raw, add_div]
  have huv : u * v = 1 := by
    have hχ1 : (f.χ (ZMod.unitOfCoprime p hcop) : ℂ) = 1 := by
      rw [Subsingleton.elim f.χ 1, MonoidHom.one_apply, Units.val_one]
    have hrp_sq : (rp : ℂ) ^ 2 = (p : ℂ) ^ (k - 1) := by
      have hexp : (((k : ℝ) - 1) / 2) * 2 = ((k - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← Complex.ofReal_pow, ← Real.rpow_natCast rp 2, ← Real.rpow_mul (Nat.cast_nonneg p),
        Nat.cast_ofNat, hexp, Real.rpow_natCast, Complex.ofReal_pow, Complex.ofReal_natCast]
    dsimp [u, v]; rw [div_mul_div_comm, hprod_raw, hχ1, one_mul, ← sq, hrp_sq,
      div_self (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))]
  let X : ℂ := (p : ℂ) ^ (-s)
  have hX_norm : ‖X‖ < 1 := by
    dsimp [X]; rw [Complex.norm_natCast_cpow_of_pos hp.pos, neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have huX : ‖u ^ 2 * X‖ < 1 := by rw [norm_mul, norm_pow, hu_norm, one_pow, one_mul]; exact hX_norm
  have hvX : ‖v ^ 2 * X‖ < 1 := by rw [norm_mul, norm_pow, hv_norm, one_pow, one_mul]; exact hX_norm
  have hN1 : Summable fun n : ℕ ↦ ‖(u ^ 2 * X) ^ n‖ := by
    simp_rw [norm_pow]; exact summable_geometric_of_lt_one (norm_nonneg _) huX
  have hN2 : Summable fun n : ℕ ↦ ‖(v ^ 2 * X) ^ n‖ := by
    simp_rw [norm_pow]; exact summable_geometric_of_lt_one (norm_nonneg _) hvX
  have hN3 : Summable fun n : ℕ ↦ ‖X ^ n‖ := by
    simp_rw [norm_pow]; exact summable_geometric_of_lt_one (norm_nonneg _) hX_norm
  have hterm12 : ∀ a : ℕ, satakePowerSum (u ^ 2) (v ^ 2) a * X ^ a =
      ∑ b ∈ range (a + 1), (u ^ 2 * X) ^ b * (v ^ 2 * X) ^ (a - b) := fun a ↦ by
    rw [satakePowerSum, sum_mul]; refine sum_congr rfl fun b hb ↦ ?_
    rw [mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add,
      Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hb))]
  have hprod12 : ∑' a : ℕ, satakePowerSum (u ^ 2) (v ^ 2) a * X ^ a =
      (1 - u ^ 2 * X)⁻¹ * (1 - v ^ 2 * X)⁻¹ := by
    rw [← (hasSum_geometric_of_norm_lt_one huX).tsum_eq,
      ← (hasSum_geometric_of_norm_lt_one hvX).tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hN1 hN2]
    exact tsum_congr hterm12
  have hN12 : Summable fun a : ℕ ↦ ‖satakePowerSum (u ^ 2) (v ^ 2) a * X ^ a‖ := by
    simp_rw [hterm12]; exact summable_norm_sum_mul_range_of_summable_norm hN1 hN2
  refine ⟨α, β, hpair, hα, hβ, ?_⟩
  rw [show ∑' e : ℕ, LSeries.term (sym2Coeff f) s (p ^ e) =
      (∑' a : ℕ, satakePowerSum (u ^ 2) (v ^ 2) a * X ^ a) * (∑' c : ℕ, X ^ c) by
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hN12 hN3]; refine tsum_congr fun e ↦ ?_
    rw [TauCeti.LSeries.term_pow p hp.ne_zero e,
      sym2Coeff_prime_pow_eq_sum_satakePowerSum_levelOne f hp hsum huv e, sum_mul]
    exact sum_congr rfl fun a ha ↦ by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp ha))],
    hprod12, (hasSum_geometric_of_norm_lt_one hX_norm).tsum_eq]

/-- **Global degree-three Satake Euler product for `LSeries (sym2Coeff f)` at level `1`**. -/
@[megatheorem_corollary]
theorem LSeries_sym2Coeff_eulerProduct_hasProd_levelOne {k : ℕ} (hk : 2 ≤ k)
    (f : Newform 1 (k : ℤ)) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦
        ((f.satakeParameters p.val).map fun α ↦
          (1 - (α / (((p.val : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) ^ 2 *
            (p.val : ℂ) ^ (-s))⁻¹).prod * (1 - (p.val : ℂ) ^ (-s))⁻¹)
      (LSeries (sym2Coeff f) s) := by
  have hsum := LSeriesSummable_sym2Coeff_of_two_le_weight hk f hs
  have hmul : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n →
      sym2Coeff f (m * n) = sym2Coeff f m * sym2Coeff f n :=
    fun _ _ hmn ↦ (isMultiplicative_sym2Coeff f).map_mul_of_coprime hmn
  have H := EulerProduct.eulerProduct_hasProd (by simp [sym2Coeff_one f])
    (TauCeti.LSeries.term_mul_of_coprime hmul) hsum.norm (LSeries.term_zero _ s)
  have hlocal : (fun p : Nat.Primes ↦ ∑' e : ℕ, LSeries.term (sym2Coeff f) s (p.val ^ e)) =
      fun p : Nat.Primes ↦
        ((f.satakeParameters p.val).map fun α ↦
          (1 - (α / (((p.val : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) ^ 2 *
            (p.val : ℂ) ^ (-s))⁻¹).prod * (1 - (p.val : ℂ) ^ (-s))⁻¹ := by
    ext p; obtain ⟨α, β, hpair, -, -, hloc⟩ := tsum_term_sym2Coeff_prime_pow_levelOne hk f p.prop hs
    rw [hloc, hpair]; simp [mul_assoc]
  rwa [hlocal] at H

/-- The canonical whole-plane meromorphic normal-form continuation of `LSeries (sym2Coeff f)` from
`3 < s.re`. -/
@[expose] noncomputable def sym2LFunctionC (f : Newform N (k : ℤ)) : ℂ → ℂ :=
  TauCeti.meromorphicContinuation 3 (LSeries (sym2Coeff f))

/-- Explicit defining formula for `PaperLib.HeckeRing.GL2.Newform.sym2LFunctionC`. -/
theorem sym2LFunctionC_def (f : Newform N (k : ℤ)) :
    sym2LFunctionC f = TauCeti.meromorphicContinuation 3 (LSeries (sym2Coeff f)) := rfl

/-- `sym2LFunctionC f` is in meromorphic normal form on `ℂ`. -/
theorem meromorphicNFOn_sym2LFunctionC (f : Newform N (k : ℤ)) :
    MeromorphicNFOn (sym2LFunctionC f) univ :=
  TauCeti.meromorphicNFOn_meromorphicContinuation 3 (LSeries (sym2Coeff f))

/-- Unconditionally under standard Lean axioms, `sym2LFunctionC f` is analytic on
`{s : ℂ | 3 < s.re}`. -/
theorem analyticOnNhd_sym2LFunctionC_of_three_lt_re (f : Newform N (k : ℤ)) :
    AnalyticOnNhd ℂ (sym2LFunctionC f) {s : ℂ | 3 < s.re} := by
  have habs : LSeries.abscissaOfAbsConv (sym2Coeff f) ≤ (2 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      LSeriesSummable_sym2Coeff f (by simpa using hy)
  refine TauCeti.analyticOnNhd_meromorphicContinuation ?_
  exact (LSeries_analyticOnNhd (sym2Coeff f)).mono fun s (hs : 3 < s.re) ↦
    habs.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))

end Sym2

section RightHalfPlaneAndMoments

/-- Uniform constant upper bound for `analyticL hk f` on `σ₀ ≤ re s` (`1 < σ₀`), proved under
standard Lean axioms from absolute convergence of the normalized Dirichlet series. -/
theorem exists_norm_analyticL_le_of_one_lt {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : Newform N (k : ℤ)) {σ₀ : ℝ} (hσ₀ : 1 < σ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ, σ₀ ≤ σ → ‖analyticL hk f ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C := by
  have hsum₀ : LSeriesSummable (normHeckeCoeff f) (σ₀ : ℂ) :=
    LSeriesSummable_normHeckeCoeff f (by simpa using hσ₀)
  let C : ℝ := (∑' n : ℕ, ‖LSeries.term (normHeckeCoeff f) (σ₀ : ℂ) n‖) + 1
  have hC : 0 < C := by
    have : 0 ≤ ∑' n : ℕ, ‖LSeries.term (normHeckeCoeff f) (σ₀ : ℂ) n‖ :=
      tsum_nonneg fun _ ↦ norm_nonneg _
    dsimp [C]; linarith
  refine ⟨C, hC, fun σ t hσ ↦ ?_⟩
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs_re : s.re = σ := by simp [s]
  have hs1 : 1 < s.re := by linarith
  have hsum_s : LSeriesSummable (normHeckeCoeff f) s := LSeriesSummable_normHeckeCoeff f hs1
  rw [← LSeries_normHeckeCoeff_eq_analyticL hk f hs1, LSeries]
  have hle : ∑' n : ℕ, ‖LSeries.term (normHeckeCoeff f) s n‖ ≤
      ∑' n : ℕ, ‖LSeries.term (normHeckeCoeff f) (σ₀ : ℂ) n‖ := by
    refine hsum_s.norm.tsum_le_tsum (fun n ↦ ?_) hsum₀.norm
    rcases eq_or_ne n 0 with rfl | hn; · simp
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), hs_re, ofReal_re]
    exact div_le_div_of_nonneg_left (norm_nonneg _)
      (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_le_rpow_of_exponent_le hn1 hσ)
  exact (norm_tsum_le_tsum_norm hsum_s.norm).trans (hle.trans (by dsimp [C]; linarith))

/-- **Vertical-strip second-moment bound for holomorphic $\mathrm{GL}_2$ newform $L$-functions**
(H. S. A. Potter, 1940; A. Good, 1982; H. Iwaniec and E. Kowalski, 2004):
`∫_{-T}^T ‖L_{\mathrm{an}}(σ + i t, f)‖² dt ≤ C * T ^ (1 + ε)` for `σ ≥ 1 / 2` and `T ≥ 1`,
proved unconditionally under standard Lean axioms. -/
theorem analyticL_strip_second_moment {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : Newform N (k : ℤ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → 1 ≤ T →
      ∫ t in (-T)..T, ‖analyticL hk f ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤ C * T ^ (1 + ε) := by
  obtain ⟨C, hC, hbd⟩ := PaperLib.LSeries.exists_integral_norm_newform_L_shift_sq_le hk f hε
  refine ⟨C, hC, fun σ T hσ hT ↦ ?_⟩
  simpa only [analyticL_def] using hbd σ T hσ hT

private lemma exists_integral_div_self_le_of_dyadic {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ t : ℝ, 0 ≤ g t) {C₀ β : ℝ} (hC₀ : 0 < C₀) (hβ : 0 < β)
    (hU : ∀ U : ℝ, 10 ≤ U → ∫ t in (10 : ℝ)..U, g t ≤ C₀ * U ^ (1 + β)) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 100 ≤ T → ∫ t in (10 : ℝ)..T, g t / t ≤ C * T ^ β := by
  let q : ℝ := (2 : ℝ) ^ β
  have hq1 : 1 < q := Real.one_lt_rpow (by norm_num) hβ
  have hq_sub : 0 < q - 1 := sub_pos.mpr hq1
  let K : ℝ := C₀ * (2 : ℝ) ^ (1 + β) / (q - 1)
  have hK : 0 < K := by dsimp [K]; positivity
  have hg_div_cont : ContinuousOn (fun t : ℝ ↦ g t / t) (Ici (10 : ℝ)) :=
    hg_cont.continuousOn.div continuousOn_id fun t (ht : 10 ≤ t) ↦ by linarith
  have hint_on : ∀ {a b : ℝ}, 10 ≤ a → a ≤ b →
      IntervalIntegrable (fun t ↦ g t / t) volume a b := fun {a b} ha hab ↦
    (hg_div_cont.mono fun t ht ↦ by
      rw [uIcc_of_le hab] at ht; exact ha.trans ht.1).intervalIntegrable
  have hdyadic : ∀ m : ℕ, ∫ t in (10 : ℝ)..(10 * (2 : ℝ) ^ m), g t / t ≤
      C₀ * (2 : ℝ) ^ (1 + β) * (10 : ℝ) ^ β * ∑ j ∈ range m, q ^ j := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      let A : ℝ := 10 * (2 : ℝ) ^ m
      let B : ℝ := 10 * (2 : ℝ) ^ (m + 1)
      have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have hA10 : 10 ≤ A := by dsimp [A]; linarith
      have hAB : A ≤ B := by dsimp [A, B]; rw [pow_succ]; linarith
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hint_on le_rfl hA10) (hint_on hA10 hAB)).symm
      have hA_pos : 0 < A := by linarith
      have hmono : ∫ t in A..B, g t / t ≤ (∫ t in A..B, g t) / A := by
        refine (intervalIntegral.integral_mono_on hAB (hint_on hA10 hAB)
          ((hg_cont.div_const A).intervalIntegrable (μ := volume) A B) fun t ht ↦
          div_le_div_of_nonneg_left (hg_nn t) hA_pos ht.1).trans_eq ?_
        simp_rw [div_eq_mul_inv, mul_comm _ A⁻¹]
        rw [intervalIntegral.integral_const_mul, mul_comm]
      have hsub_10 : ∫ t in A..B, g t ≤ C₀ * B ^ (1 + β) := by
        have h10A : 0 ≤ ∫ t in (10 : ℝ)..A, g t :=
          intervalIntegral.integral_nonneg hA10 fun t _ ↦ hg_nn t
        have hsumAB := intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable (μ := volume) 10 A)
          (hg_cont.intervalIntegrable (μ := volume) A B)
        exact (by linarith : ∫ t in A..B, g t ≤ ∫ t in (10 : ℝ)..B, g t).trans
          (hU B (hA10.trans hAB))
      have hApow : A ^ β = (10 : ℝ) ^ β * q ^ m := by
        dsimp [A, q]; rw [Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul zero_le_two, mul_comm (m : ℝ),
          Real.rpow_mul zero_le_two, Real.rpow_natCast]
      have hstep : ∫ t in A..B, g t / t ≤ C₀ * (2 : ℝ) ^ (1 + β) * (10 : ℝ) ^ β * q ^ m := by
        refine (hmono.trans (div_le_div_of_nonneg_right hsub_10 hA_pos.le)).trans_eq ?_
        have hBA : B = 2 * A := by dsimp [A, B]; ring
        rw [hBA, Real.mul_rpow zero_le_two hA_pos.le, Real.rpow_add hA_pos, Real.rpow_one]
        field_simp [hA_pos.ne']; rw [hApow]
      dsimp [A, B] at hsplit hstep; rw [hsplit, sum_range_succ, mul_add]; linarith
  refine ⟨K * q, mul_pos hK (by positivity), fun T hT ↦ ?_⟩
  let m : ℕ := Nat.log 2 ⌊T / 10⌋₊ + 1
  have hfl_pos : 0 < ⌊T / 10⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hT_le : T ≤ 10 * (2 : ℝ) ^ m := by
    have hlt : T / 10 < ((⌊T / 10⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
    have hpow : ⌊T / 10⌋₊ + 1 ≤ 2 ^ m := Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self one_lt_two _)
    have hlt2 : T / 10 ≤ (2 : ℝ) ^ m := hlt.le.trans (by exact_mod_cast hpow)
    linarith
  have h2m_le : 10 * (2 : ℝ) ^ m ≤ 2 * T := by
    have hpow : 2 ^ Nat.log 2 ⌊T / 10⌋₊ ≤ ⌊T / 10⌋₊ := Nat.pow_log_le_self 2 hfl_pos.ne'
    have hle : (2 : ℝ) ^ Nat.log 2 ⌊T / 10⌋₊ ≤ T / 10 := by
      have hcast : ((2 ^ Nat.log 2 ⌊T / 10⌋₊ : ℕ) : ℝ) ≤ (⌊T / 10⌋₊ : ℝ) := by exact_mod_cast hpow
      rw [Nat.cast_pow, Nat.cast_ofNat] at hcast
      exact hcast.trans (Nat.floor_le (by positivity))
    dsimp [m]; rw [pow_succ]; linarith
  have h10T : 10 ≤ T := by linarith
  have hmono_T : ∫ t in (10 : ℝ)..T, g t / t ≤ ∫ t in (10 : ℝ)..(10 * (2 : ℝ) ^ m), g t / t := by
    have hrest : 0 ≤ ∫ t in T..(10 * (2 : ℝ) ^ m), g t / t :=
      intervalIntegral.integral_nonneg hT_le fun t ht ↦ div_nonneg (hg_nn t) (by linarith [ht.1])
    have hsum := intervalIntegral.integral_add_adjacent_intervals
      (hint_on le_rfl h10T) (hint_on h10T hT_le)
    linarith
  have hgeom : ∑ j ∈ range m, q ^ j ≤ q ^ m / (q - 1) := by
    rw [geom_sum_eq hq1.ne']; exact div_le_div_of_nonneg_right (by linarith) hq_sub.le
  have h10_2m_pow : (10 : ℝ) ^ β * q ^ m = (10 * (2 : ℝ) ^ m) ^ β := by
    dsimp [q]; rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ β) m,
      ← Real.rpow_mul zero_le_two, mul_comm β, Real.rpow_mul zero_le_two, Real.rpow_natCast]
  calc ∫ t in (10 : ℝ)..T, g t / t
      ≤ C₀ * (2 : ℝ) ^ (1 + β) * (10 : ℝ) ^ β * ∑ j ∈ range m, q ^ j := hmono_T.trans (hdyadic m)
    _ ≤ C₀ * (2 : ℝ) ^ (1 + β) * (10 : ℝ) ^ β * (q ^ m / (q - 1)) :=
      mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = K * (10 * (2 : ℝ) ^ m) ^ β := by rw [← h10_2m_pow]; dsimp [K]; ring
    _ ≤ K * (2 * T) ^ β :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2m_le hβ.le) hK.le
    _ = (K * q) * T ^ β := by dsimp [q]; rw [Real.mul_rpow zero_le_two (by positivity)]; ring

/-- One-sided `[10, T]` second-moment corollary at `σ = 1 / 2 + ε` for `analyticL hk f`. -/
theorem integral_ten_to_T_analyticL_sq_le {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : Newform N (k : ℤ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 100 ≤ T →
      ∫ t in (10 : ℝ)..T, ‖analyticL hk f (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        C * T ^ (1 + ε) := by
  obtain ⟨C, hC, hmom⟩ := analyticL_strip_second_moment hk f hε
  refine ⟨C, hC, fun T hT ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ ‖analyticL hk f (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2
  have hg_cont : Continuous g := by
    have hmap : Continuous (fun t : ℝ ↦ ((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I) := by fun_prop
    exact (((differentiable_analyticL hk f).continuous.comp hmap).norm).pow 2
  have hneg : 0 ≤ ∫ t in (-T)..(10 : ℝ), g t :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) (-T) 10)
    (hg_cont.intervalIntegrable (μ := volume) 10 T)
  have hfull := hmom (1 / 2 + ε) T (by linarith) (by linarith)
  dsimp [g] at hneg hsplit; linarith

/-- Dyadically `1 / t`-weighted second-moment corollary on `[10, T]` at `σ = 1 / 2 + ε` for
`analyticL hk f`. -/
theorem integral_ten_to_T_analyticL_sq_div_le {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : Newform N (k : ℤ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 100 ≤ T →
      ∫ t in (10 : ℝ)..T, ‖analyticL hk f (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2 / t ≤
        C * T ^ ε := by
  obtain ⟨C₀, hC₀, hmom⟩ := analyticL_strip_second_moment hk f hε
  let g : ℝ → ℝ := fun t ↦ ‖analyticL hk f (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2
  have hg_cont : Continuous g := by
    have hmap : Continuous (fun t : ℝ ↦ ((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I) := by fun_prop
    exact (((differentiable_analyticL hk f).continuous.comp hmap).norm).pow 2
  refine exists_integral_div_self_le_of_dyadic hg_cont (fun _ ↦ sq_nonneg _) hC₀ hε fun U hU ↦ ?_
  have hneg : 0 ≤ ∫ t in (-U)..(10 : ℝ), g t :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) (-U) 10)
    (hg_cont.intervalIntegrable (μ := volume) 10 U)
  have hfull := hmom (1 / 2 + ε) U (by linarith) (by linarith)
  dsimp [g] at hneg hsplit; linarith

end RightHalfPlaneAndMoments

/-! ### 5. Standard-Axiom Base Cases and Cuspidality Sharpness Counterexamples -/

section BaseAndSharpness

/-- **Unmarked base case (`Re s ≥ 2`) for subconvexity**: under standard Lean axioms, on the
closed half-plane `2 ≤ σ`, `analyticL hk f (σ + i t)` satisfies the uniform `O_f(1)` bound. -/
theorem exists_norm_analyticL_le_of_two_le {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : Newform N (k : ℤ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ, 2 ≤ σ → ‖analyticL hk f ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C :=
  exists_norm_analyticL_le_of_one_lt hk f (by norm_num : (1 : ℝ) < 2)

/-- **Unmarked base case (`Re s ≥ 2`) for the second moment**: under standard Lean axioms, on
`2 ≤ σ`, the second moment of `analyticL hk f` over `[-T, T]` is bounded by `C * T`. -/
theorem exists_integral_norm_analyticL_sq_le_of_two_le {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : Newform N (k : ℤ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 2 ≤ σ → 0 ≤ T →
      ∫ t in (-T)..T, ‖analyticL hk f ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤ C * T := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_norm_analyticL_le_of_two_le hk f
  refine ⟨2 * C₀ ^ 2, by positivity, fun σ T hσ hT ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ ‖analyticL hk f ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2
  have hg_cont : Continuous g := by
    have hmap : Continuous (fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * I) := by fun_prop
    exact (((differentiable_analyticL hk f).continuous.comp hmap).norm).pow 2
  have hle : ∫ t in (-T)..T, g t ≤ ∫ t in (-T)..T, C₀ ^ 2 :=
    intervalIntegral.integral_mono_on (by linarith)
      (hg_cont.intervalIntegrable (μ := volume) (-T) T)
      intervalIntegrable_const fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hbd σ t hσ) 2
  have hconst : ∫ t in (-T)..T, C₀ ^ 2 = (2 * C₀ ^ 2) * T := by simp; ring
  exact hle.trans_eq hconst

/-- **Sharpness of cuspidality (`LSeries` divergence at `s = 2`)**: for `4 ≤ k`, the normalized
Eisenstein divisor-sum sequence `n ↦ σ_{k-1}(n) / n ^ ((k - 1) / 2)` fails `LSeriesSummable` at
`s = 2`, contrasting with `LSeriesSummable_normHeckeCoeff`. -/
theorem not_LSeriesSummable_normEisensteinCoeff_two {k : ℕ} (hk : 4 ≤ k) :
    ¬ LSeriesSummable (fun n : ℕ ↦ if n = 0 then (0 : ℂ)
      else (((ArithmeticFunction.sigma (k - 1) n : ℝ) /
        (n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) 2 := by
  intro hsum; apply Real.not_summable_natCast_inv
  refine hsum.norm.of_nonneg_of_le (fun n ↦ inv_nonneg.mpr (Nat.cast_nonneg n)) fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn; · simp
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hsigma_ge : ((n ^ (k - 1) : ℕ) : ℝ) ≤ (ArithmeticFunction.sigma (k - 1) n : ℝ) := by
    exact_mod_cast Finset.single_le_sum (f := fun d ↦ d ^ (k - 1))
      (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors_self n hn)
  rw [LSeries.term_of_ne_zero hn, ite_eq_right_iff.mpr fun h ↦ absurd h hn, norm_div,
    Complex.norm_of_nonneg (by positivity), Complex.norm_natCast_cpow_of_pos hn1,
    show (2 : ℂ).re = 2 by norm_num, div_div]
  calc (n : ℝ)⁻¹ = (n : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one (n : ℝ)).symm
    _ ≤ (n : ℝ) ^ (((k : ℝ) - 1) / 2 - 2) := by
      refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
      have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    _ = ((n : ℝ) ^ ((k - 1 : ℕ) : ℝ)) / ((n : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (2 : ℝ)) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_sub hn_pos, Nat.cast_sub (by omega), Nat.cast_one]
      congr 1; ring
    _ = (((n ^ (k - 1) : ℕ) : ℝ)) / ((n : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (2 : ℝ)) := by
      rw [Nat.cast_pow, Real.rpow_natCast]
    _ ≤ (ArithmeticFunction.sigma (k - 1) n : ℝ) /
          ((n : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (2 : ℝ)) :=
      div_le_div_of_nonneg_right hsigma_ge (by positivity)

/-- **Genuine non-cuspidal modular-form counterexample via `ModularForm.E`**: for every even weight
`4 ≤ k` (`hk : 3 ≤ k`), the normalized `q`-expansion coefficient sequence of `ModularForm.E hk` is
not `LSeriesSummable` at `s = 2`. -/
theorem not_LSeriesSummable_normEisenstein_E_two {k : ℕ} (hk : 3 ≤ k) (hk4 : 4 ≤ k)
    (hk2 : Even k) :
    ¬ LSeriesSummable (fun n : ℕ ↦ if n = 0 then (0 : ℂ)
      else (qExpansion 1 (ModularForm.E hk)).coeff n /
        (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) 2 := by
  intro hsum
  set c₁ : ℂ := (qExpansion 1 (ModularForm.E hk)).coeff 1
  have hc₁ : c₁ ≠ 0 := TauCeti.qExpansion_coeff_one_E_ne_zero hk hk2
  have hc₁_eq : ∀ n : ℕ, n ≠ 0 → (qExpansion 1 (ModularForm.E hk)).coeff n =
      c₁ * (ArithmeticFunction.sigma (k - 1) n : ℂ) := fun n hn ↦ by
    have h1 := EisensteinSeries.E_qExpansion_coeff hk hk2 1
    simp only [one_ne_zero, ↓reduceIte, ArithmeticFunction.sigma_one, Nat.cast_one, mul_one] at h1
    rw [EisensteinSeries.E_qExpansion_coeff hk hk2 n,
      ite_eq_right_iff.mpr fun h ↦ absurd h hn, ← h1]
  apply not_LSeriesSummable_normEisensteinCoeff_two hk4
  refine (hsum.const_smul c₁⁻¹).congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
  simp only [smul_eq_mul, hn, ↓reduceIte, hc₁_eq n hn, Complex.ofReal_div, Complex.ofReal_natCast]
  field_simp [hc₁]

end BaseAndSharpness

end PaperLib.HeckeRing.GL2.Newform
