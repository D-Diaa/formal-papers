module

public import PaperLib.FieldTheory.Galois.CurveSpecialization
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Smooth.Basic

import PaperLib.RingTheory.DiscreteValuationRing.EquicharacteristicCompletion
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.RingTheory.Kaehler.Conormal
import TauCeti.RingTheory.Kaehler.Separable
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.Smooth.Jacobian
import TauCeti.RingTheory.Smooth.Regular

/-!
# Smooth Variety Specialization over $p$-Closed Fields

Over a $p$-closed field $E$ (`Field.IsPClosed p E` with $p$ prime), every affine integral
variety over $E$ that is regular and formally smooth at an $E$-rational point $x_0$ admits
$E$-rational points avoiding any prescribed nonzero regular function $h$ (Pop's smooth variety
specialization theorem in arbitrary dimension and characteristic).

## Main declarations

* `Polynomial.exists_smooth_branch_blowup`: Hasse-derivative desingularization of a formal branch
  of $P \in K[X][Y]$ with $(\partial_Y P)(X, \alpha(X)) \ne 0$.
* `Field.IsPClosed.infinite_evalEval_eq_zero_of_powerSeries_derivative_ne_zero`,
  `Field.IsPClosed.exists_evalEval_eq_zero_of_powerSeries_derivative_ne_zero`: plane curve
  specialization along a formal branch with nonvanishing $Y$-derivative.
* `Field.IsPClosed.exists_algHom_ne_zero_of_dvr`: smooth $1$-dimensional local specialization.
* `Field.IsPClosed.exists_algHom_ne_zero_of_formallySmooth_atPrime`,
  `Field.IsPClosed.exists_algHom_ne_zero_of_smooth`: general-dimension smooth variety
  specialization over $p$-closed fields.
-/

open scoped Polynomial.Bivariate

section BranchDesingularization

namespace Polynomial

private lemma aeval_X_coeff {R : Type*} [CommRing R] (p : R[X]) (n : ℕ) :
    PowerSeries.coeff n (aeval (PowerSeries.X : PowerSeries R) p) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k c =>
    rw [aeval_monomial, PowerSeries.algebraMap_eq, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow, coeff_monomial]; split_ifs <;> grind

private lemma sub_dvd_aevalAeval_sub {R : Type*} [CommRing R] (F : R[X][Y])
    (ζ : PowerSeries R) (A : R[X]) : (ζ - aeval (PowerSeries.X : PowerSeries R) A) ∣
      (aevalAeval (PowerSeries.X : PowerSeries R) ζ F -
        aeval (PowerSeries.X : PowerSeries R) (F.eval A)) := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add, eval_add, add_sub_add_comm] using dvd_add hp hq
  | monomial k g =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y,
      eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow, ← mul_sub]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ k) _

private lemma coeff_comp_C_mul_X {R : Type*} [CommRing R] (G : R[X]) (a : R) (r : ℕ) :
    (G.comp (C a * X)).coeff r = a ^ r * G.coeff r := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, mul_add]
  | monomial j c =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    split_ifs with h <;> simp_all [mul_comm]

private lemma aevalAeval_monomial {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (x y : A) (j : ℕ) (g : R[X]) : aevalAeval x y (monomial j g) = aeval x g * y ^ j := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]

private lemma aevalAeval_taylor_comp {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (x y : A) (S : R[X]) (m : ℕ) (P : R[X][Y]) :
    aevalAeval x y ((P.taylor S).comp (C (X ^ m) * Y)) =
      aevalAeval x (aeval x S + x ^ m * y) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add (taylor S), add_comp, map_add, map_add, hp, hq]
  | monomial j g =>
    simp only [taylor_monomial, C_mul_comp, pow_comp, add_comp, X_comp, C_comp, map_mul,
      map_pow, map_add, aevalAeval_C, aevalAeval_Y, aevalAeval_monomial, aeval_X, add_comm]

/-- Hasse-derivative desingularization of a formal branch: if $P \in K[X][Y]$ and
$\alpha \in K\llbracket X \rrbracket$ satisfy $P(X, \alpha(X)) = 0$ and
$(\partial_Y P)(X, \alpha(X)) \ne 0$, then truncating $\alpha$ at $m = k + 1$ (where
$k = \mathrm{ord}_X((\partial_Y P)(X, \alpha))$) and substituting $Y \mapsto S(X) + X^m Z$
yields $P(X, S(X) + X^m Z) = X^{m+k} F(X, Z)$ with $F(0, 0) = 0$,
$(\partial_Z F)(0, 0) \ne 0$, and $F(X, \zeta(X)) = 0$ for $\alpha = S(X) + X^m \zeta(X)$
with $\zeta(0) = 0$. -/
public theorem exists_smooth_branch_blowup {K : Type*} [CommRing K] [IsDomain K] {P : K[X][Y]}
    {α : PowerSeries K} (hPα : aevalAeval (PowerSeries.X : PowerSeries K) α P = 0)
    (hdα : aevalAeval (PowerSeries.X : PowerSeries K) α (derivative P) ≠ 0) :
    ∃ (S : K[X]) (m d : ℕ) (F : K[X][Y]) (ζ : PowerSeries K),
      S.eval 0 = PowerSeries.constantCoeff α ∧ PowerSeries.constantCoeff ζ = 0 ∧
      α = aeval (PowerSeries.X : PowerSeries K) S + PowerSeries.X ^ m * ζ ∧
      (P.taylor S).comp (C (X ^ m) * Y) = C (X ^ d) * F ∧
      F.evalEval 0 0 = 0 ∧ (derivative F).evalEval 0 0 ≠ 0 ∧
      aevalAeval (PowerSeries.X : PowerSeries K) ζ F = 0 := by
  let δ : PowerSeries K := aevalAeval (PowerSeries.X : PowerSeries K) α (derivative P)
  let k : ℕ := δ.order.toNat; let m : ℕ := k + 1
  let S : K[X] := PowerSeries.trunc (m + 1) α
  let θ : PowerSeries K := PowerSeries.mk fun i ↦ PowerSeries.coeff (i + (m + 1)) α
  let ζ : PowerSeries K := PowerSeries.X * θ
  have hα_split : α = aeval (PowerSeries.X : PowerSeries K) S + PowerSeries.X ^ m * ζ := by
    have hpow := PowerSeries.eq_X_pow_mul_shift_add_trunc (m + 1) α
    rw [show (S : PowerSeries K) = aeval PowerSeries.X S by ext n; rw [aeval_X_coeff, coeff_coe],
      add_comm] at hpow
    exact hpow.trans (by simp only [S, ζ, θ, pow_succ, mul_assoc])
  have hS_dvd : (PowerSeries.X : PowerSeries K) ^ (m + 1) ∣
      (α - aeval (PowerSeries.X : PowerSeries K) S) := by
    rw [hα_split, add_sub_cancel_left]; exact ⟨θ, by simp [ζ, pow_succ, mul_assoc]⟩
  have hderiv_coeff : ∀ i ≤ k, ((derivative P).eval S).coeff i = PowerSeries.coeff i δ :=
    fun i hi ↦ by
      obtain ⟨u, hu⟩ := hS_dvd.trans (sub_dvd_aevalAeval_sub (derivative P) α S)
      have h1 := congr_arg (PowerSeries.coeff i) hu
      rw [map_sub, aeval_X_coeff, PowerSeries.coeff_X_pow_mul',
        ite_eq_right_iff.mpr (by omega)] at h1
      exact (sub_eq_zero.mp h1).symm
  let Q : K[X][Y] := (P.taylor S).comp (C (X ^ m) * Y)
  have hQ_coeff : ∀ r : ℕ, Q.coeff r = X ^ (m * r) * (hasseDeriv r P).eval S := fun r ↦ by
    dsimp only [Q]; rw [coeff_comp_C_mul_X, taylor_coeff, ← pow_mul]
  have hQ1_eq : Q.coeff 1 = X ^ m * (derivative P).eval S := by
    simpa [hasseDeriv_one] using hQ_coeff 1
  have hQ1_dvd : X ^ (m + k) ∣ Q.coeff 1 := by
    rw [hQ1_eq, pow_add]
    exact mul_dvd_mul_left (X ^ m) (X_pow_dvd_iff.mpr fun i hi ↦ by
      rw [hderiv_coeff i hi.le]; exact PowerSeries.coeff_of_lt_order_toNat i hi)
  have hQge2_dvd : ∀ r : ℕ, 2 ≤ r → X ^ (m + k + 1) ∣ Q.coeff r := fun r hr ↦ by
    have h2 : m * 2 ≤ m * r := Nat.mul_le_mul_left m hr
    rw [hQ_coeff]; exact dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) _
  have haev_dvd : ∀ {q : K[X]} {n : ℕ}, X ^ n ∣ q →
      (PowerSeries.X : PowerSeries K) ^ n ∣ aeval (PowerSeries.X : PowerSeries K) q := by
    rintro q n ⟨r, rfl⟩; exact ⟨aeval PowerSeries.X r, by simp [aeval_X]⟩
  have hQ0_dvd : X ^ (m + k + 1) ∣ Q.coeff 0 := X_pow_dvd_iff.mpr fun i hi ↦ by
    obtain ⟨u, hu⟩ : (PowerSeries.X : PowerSeries K) ^ (m + k + 1) ∣
        aeval (PowerSeries.X : PowerSeries K) (Q.coeff 0) := by
      have h0 := congr_arg (aevalAeval (PowerSeries.X : PowerSeries K) ζ)
        (monomial_add_erase Q 0).symm
      rw [show aevalAeval (PowerSeries.X : PowerSeries K) ζ Q = 0 by
        simpa only [Q, aevalAeval_taylor_comp, ← hα_split] using hPα, map_add,
        monomial_zero_left, aevalAeval_C] at h0
      rw [eq_neg_iff_add_eq_zero.mpr h0.symm, dvd_neg, Polynomial.as_sum_support (Q.erase 0),
        map_sum]
      refine Finset.dvd_sum fun r hr ↦ ?_
      have hr0 : r ≠ 0 := by rw [support_erase] at hr; exact (Finset.mem_erase.mp hr).1
      rw [aevalAeval_monomial, coeff_erase, ite_eq_right hr0]
      rcases eq_or_ne r 1 with rfl | hr1
      · rw [pow_one, pow_succ]; exact mul_dvd_mul (haev_dvd hQ1_dvd) ⟨θ, rfl⟩
      · exact dvd_mul_of_dvd_left (haev_dvd (hQge2_dvd r (by omega))) _
    have h := congr_arg (PowerSeries.coeff i) hu
    rw [aeval_X_coeff, PowerSeries.coeff_X_pow_mul'] at h; simpa [Nat.not_le_of_lt hi] using h
  choose f hf using fun r : ℕ ↦ (by
    rcases r with _ | _ | r
    · exact (pow_dvd_pow X (Nat.le_succ _)).trans hQ0_dvd
    · exact hQ1_dvd
    · exact (pow_dvd_pow X (Nat.le_succ _)).trans (hQge2_dvd _ (by omega)) :
      X ^ (m + k) ∣ Q.coeff r)
  let F : K[X][Y] := ∑ r ∈ Q.support, monomial r (f r)
  have hQF : Q = C (X ^ (m + k)) * F := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun r ↦ ?_); rw [coeff_C_mul, finsetSum_coeff]
    simp only [coeff_monomial_apply, Finset.sum_ite_eq', mul_ite, mul_zero]
    split_ifs with hr
    · exact hf r
    · exact notMem_support_iff.mp hr
  have hF_coeff : ∀ r, F.coeff r = f r := fun r ↦ mul_left_cancel₀ (pow_ne_zero _ X_ne_zero)
    (by rw [← coeff_C_mul, ← hQF, hf r])
  refine ⟨S, m, m + k, F, ζ, by simp [S, ← coeff_zero_eq_eval_zero, PowerSeries.coeff_trunc],
    by simp [ζ, PowerSeries.constantCoeff_X], hα_split, hQF, ?_, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hQ0_dvd
    rw [evalEval, C_0, ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, hF_coeff 0,
      mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) (by rw [← hf 0, hu, pow_succ, mul_assoc] :
        X ^ (m + k) * f 0 = X ^ (m + k) * (X * u)), coeff_X_mul_zero]
  · simp only [evalEval, C_0, ← coeff_zero_eq_eval_zero, coeff_derivative, zero_add, Nat.cast_zero,
      mul_one, hF_coeff 1]
    refine fun hc0 ↦ (by
      rw [hQ1_eq, mul_comm, coeff_mul_X_pow']
      simp only [Nat.le_add_right, ↓reduceIte, add_tsub_cancel_left, hderiv_coeff k le_rfl]
      exact PowerSeries.coeff_order hdα : (Q.coeff 1).coeff (m + k) ≠ 0)
      (by simp [hf 1, mul_comm, coeff_mul_X_pow', hc0])
  · refine (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero (m + k) PowerSeries.X_ne_zero)
    have h1 : aevalAeval (PowerSeries.X : PowerSeries K) ζ (C (X ^ (m + k)) * F) = 0 := by
      rw [← hQF]; simpa only [Q, aevalAeval_taylor_comp, ← hα_split] using hPα
    simpa only [map_mul, aevalAeval_C, map_pow, aeval_X] using h1

end Polynomial

namespace Field

open Polynomial

/-- Over a $p$-closed field $K$ ($p$ prime), if $P, h \in K[X][Y]$ and $\alpha \in K\llbracket X
\rrbracket$ satisfy $P(X, \alpha(X)) = 0$, $(\partial_Y P)(X, \alpha(X)) \ne 0$, and
$h(X, \alpha(X)) \ne 0$, then infinitely many $t_0 \in K$ admit $y_0 \in K$ with
$P(t_0, y_0) = 0$ and $h(t_0, y_0) \ne 0$. -/
public theorem IsPClosed.infinite_evalEval_eq_zero_of_powerSeries_derivative_ne_zero {p : ℕ}
    [Fact p.Prime] {K : Type*} [Field K] (hK : IsPClosed p K) {P h : K[X][Y]}
    {α : PowerSeries K} (hPα : aevalAeval (PowerSeries.X : PowerSeries K) α P = 0)
    (hdα : aevalAeval (PowerSeries.X : PowerSeries K) α (derivative P) ≠ 0)
    (hhα : aevalAeval (PowerSeries.X : PowerSeries K) α h ≠ 0) :
    {t₀ : K | ∃ y₀ : K, P.evalEval t₀ y₀ = 0 ∧ h.evalEval t₀ y₀ ≠ 0}.Infinite := by
  obtain ⟨S, m, d, F, ζ, -, hζ0, hα_split, hQF, hF0, hF1, hFζ⟩ :=
    exists_smooth_branch_blowup hPα hdα
  refine (hK.infinite_evalEval_eq_zero_of_powerSeries_ne_zero hF0 hF1 hζ0 hFζ (by
    simpa only [aevalAeval_taylor_comp, ← hα_split] using hhα :
      aevalAeval (PowerSeries.X : PowerSeries K) ζ ((h.taylor S).comp (C (X ^ m) * Y)) ≠ 0)).mono ?_
  rintro t₀ ⟨z₀, hF_ev, hh_ev⟩
  have hev : ∀ G : K[X][Y], ((G.taylor S).comp (C (X ^ m) * Y)).evalEval t₀ z₀ =
      G.evalEval t₀ (S.eval t₀ + t₀ ^ m * z₀) := fun G ↦ by
    have haev : aeval t₀ S = S.eval t₀ := by rw [aeval_def, Algebra.algebraMap_self]; rfl
    simpa only [coe_aevalAeval_eq_evalEval, haev] using
      aevalAeval_taylor_comp (R := K) (A := K) t₀ z₀ S m G
  exact ⟨S.eval t₀ + t₀ ^ m * z₀, by rw [← hev P, hQF, evalEval_mul, hF_ev, mul_zero],
    by rwa [← hev h]⟩

/-- Over a $p$-closed field $K$ ($p$ prime), if $P, h \in K[X][Y]$ and $\alpha \in K\llbracket X
\rrbracket$ satisfy $P(X, \alpha(X)) = 0$, $(\partial_Y P)(X, \alpha(X)) \ne 0$, and
$h(X, \alpha(X)) \ne 0$, then there exist $t_0, y_0 \in K$ with $t_0 \ne 0$, $P(t_0, y_0) = 0$, and
$h(t_0, y_0) \ne 0$. -/
public theorem IsPClosed.exists_evalEval_eq_zero_of_powerSeries_derivative_ne_zero {p : ℕ}
    [Fact p.Prime] {K : Type*} [Field K] (hK : IsPClosed p K) {P h : K[X][Y]}
    {α : PowerSeries K} (hPα : aevalAeval (PowerSeries.X : PowerSeries K) α P = 0)
    (hdα : aevalAeval (PowerSeries.X : PowerSeries K) α (derivative P) ≠ 0)
    (hhα : aevalAeval (PowerSeries.X : PowerSeries K) α h ≠ 0) :
    ∃ t₀ y₀ : K, t₀ ≠ 0 ∧ P.evalEval t₀ y₀ = 0 ∧ h.evalEval t₀ y₀ ≠ 0 := by
  obtain ⟨t₀, ⟨y₀, hP_ev, hh_ev⟩, ht₀⟩ :=
    ((hK.infinite_evalEval_eq_zero_of_powerSeries_derivative_ne_zero hPα hdα hhα).sdiff
      (Set.finite_singleton 0)).nonempty
  exact ⟨t₀, y₀, Set.notMem_singleton_iff.mp ht₀, hP_ev, hh_ev⟩

end Field

end BranchDesingularization

section SmoothDVRSpecialization

open scoped IntermediateField Polynomial Polynomial.Bivariate TensorProduct

attribute [local instance] RingHom.ker_isPrime

private noncomputable def localizationPoint {E R : Type*} [Field E] [CommRing R] [Algebra E R]
    (x₀ : R →ₐ[E] E) : Localization.AtPrime (RingHom.ker x₀) →ₐ[E] E where
  __ := IsLocalization.lift (M := (RingHom.ker x₀).primeCompl) (g := x₀.toRingHom)
    fun y ↦ isUnit_iff_ne_zero.mpr y.2
  commutes' e := by
    change IsLocalization.lift _ (algebraMap R _ (algebraMap E R e)) = e
    rw [IsLocalization.lift_eq]; exact x₀.commutes e

private lemma ker_localizationPoint {E R : Type*} [Field E] [CommRing R] [Algebra E R]
    (x₀ : R →ₐ[E] E) :
    RingHom.ker (localizationPoint x₀) =
      IsLocalRing.maximalIdeal (Localization.AtPrime (RingHom.ker x₀)) := by
  let S := Localization.AtPrime (RingHom.ker x₀)
  ext z; obtain ⟨r, d, rfl⟩ := IsLocalization.exists_mk'_eq (RingHom.ker x₀).primeCompl z
  rw [IsLocalization.AtPrime.mk'_mem_maximal_iff S (RingHom.ker x₀) r d, RingHom.mem_ker,
    RingHom.mem_ker]
  have h1 : ∀ a : R, localizationPoint x₀ (algebraMap R S a) = x₀ a := IsLocalization.lift_eq _
  have hmul : localizationPoint x₀ (IsLocalization.mk' S r d) * x₀ ↑d = x₀ r := by
    rw [← h1 d, ← map_mul, IsLocalization.mk'_spec, h1]
  exact ⟨fun hz ↦ by rw [hz, zero_mul] at hmul; exact hmul.symm,
    fun hr ↦ (mul_eq_zero.mp (hr ▸ hmul)).resolve_right d.2⟩

private noncomputable def localizationResidueEquiv {E R : Type*} [Field E] [CommRing R]
    [Algebra E R] (x₀ : R →ₐ[E] E) :
    (Localization.AtPrime (RingHom.ker x₀) ⧸
      IsLocalRing.maximalIdeal (Localization.AtPrime (RingHom.ker x₀))) ≃ₐ[E] E :=
  (Ideal.quotientEquivAlgOfEq E (ker_localizationPoint x₀).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective fun e ↦
      ⟨algebraMap E _ e, (localizationPoint x₀).commutes e⟩)

private noncomputable def ratFuncMap {E L : Type*} [Field E] [Field L] [Algebra E L] {t : L}
    (ht : Transcendental E t) : E[X] →+* ↥E⟮t⟯ :=
  (RatFunc.algEquivOfTranscendental t ht).toRingHom.comp (algebraMap E[X] (RatFunc E))

private lemma ratFuncMap_injective {E L : Type*} [Field E] [Field L] [Algebra E L] {t : L}
    (ht : Transcendental E t) : Function.Injective (ratFuncMap ht) :=
  (RatFunc.algEquivOfTranscendental t ht).injective.comp (IsFractionRing.injective E[X] (RatFunc E))

private lemma comp_ratFuncMap {E L : Type*} [Field E] [Field L] [Algebra E L] {t : L}
    (ht : Transcendental E t) :
    (algebraMap ↥E⟮t⟯ L).comp (ratFuncMap ht) = (Polynomial.aeval t).toRingHom := by
  ext e
  · change ((RatFunc.algEquivOfTranscendental t ht) (algebraMap E (RatFunc E) e) : L) = _
    rw [(RatFunc.algEquivOfTranscendental t ht).commutes]; simp
  · simp [ratFuncMap, RatFunc.algEquivOfTranscendental_X]

private lemma aevalAeval_algHom_comp {E A B : Type*} [CommRing E] [CommRing A] [CommRing B]
    [Algebra E A] [Algebra E B] (f : A →ₐ[E] B) (t y : A) (P : E[X][Y]) :
    f (Polynomial.aevalAeval t y P) = Polynomial.aevalAeval (f t) (f y) P :=
  DFunLike.congr_fun (Polynomial.algHom_ext' (Polynomial.algHom_ext (by simp)) (by simp) :
    f.comp (Polynomial.aevalAeval t y) = Polynomial.aevalAeval (f t) (f y)) P

private lemma essFiniteType_atPrime {E R : Type*} [Field E] [CommRing R] [Algebra E R]
    [Algebra.FiniteType E R] (x₀ : R →ₐ[E] E) :
    Algebra.EssFiniteType E (Localization.AtPrime (RingHom.ker x₀)) :=
  have : Algebra.EssFiniteType R (Localization.AtPrime (RingHom.ker x₀)) :=
    Algebra.EssFiniteType.of_isLocalization (S := Localization.AtPrime (RingHom.ker x₀))
      (RingHom.ker x₀).primeCompl
  Algebra.EssFiniteType.comp E R _

private lemma isSeparable_and_finiteDimensional_of_dvr {E R : Type*} [Field E] [CommRing R]
    [IsDomain R] [Algebra E R] [Algebra.FiniteType E R] (x₀ : R →ₐ[E] E)
    [IsDiscreteValuationRing (Localization.AtPrime (RingHom.ker x₀))]
    [Algebra.FormallySmooth E (Localization.AtPrime (RingHom.ker x₀))]
    {t : R} (hϖ : IsLocalRing.maximalIdeal (Localization.AtPrime (RingHom.ker x₀)) =
      Ideal.span {algebraMap R (Localization.AtPrime (RingHom.ker x₀)) t}) :
    Transcendental E (algebraMap R (FractionRing R) t) ∧
      Algebra.IsSeparable E⟮algebraMap R (FractionRing R) t⟯ (FractionRing R) ∧
      FiniteDimensional E⟮algebraMap R (FractionRing R) t⟯ (FractionRing R) := by
  let S := Localization.AtPrime (RingHom.ker x₀); let K := FractionRing R
  let ϖ : S := algebraMap R S t; let tK : K := algebraMap R K t
  have : IsScalarTower E S K := .of_algebraMap_eq fun e ↦ by
    rw [IsScalarTower.algebraMap_apply E R S, ← IsScalarTower.algebraMap_apply R S K,
      ← IsScalarTower.algebraMap_apply E R K]
  let ιS := IsDiscreteValuationRing.rationalAdicJet ϖ hϖ (localizationResidueEquiv x₀)
  have htK_trans : Transcendental E tK := transcendental_iff.mpr fun q hq ↦ by
    have hqS : Polynomial.aeval ϖ q = 0 := IsFractionRing.injective S K <| by
      rw [map_zero]
      exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom E S K) ϖ q).symm.trans <| by
        simpa [ϖ, tK, ← IsScalarTower.algebraMap_apply R S K] using hq
    have hqPS : Polynomial.aeval (PowerSeries.X : PowerSeries E) q = 0 := by
      simpa [ιS, IsDiscreteValuationRing.rationalAdicJet_uniformizer] using
        (Polynomial.aeval_algHom_apply ιS ϖ q).trans ((congr_arg ιS hqS).trans (map_zero _))
    ext n; simpa [Polynomial.coeff_zero] using
      (Polynomial.aeval_X_coeff q n).symm.trans (congr_arg (PowerSeries.coeff n) hqPS)
  have : Algebra.EssFiniteType E S := essFiniteType_atPrime x₀
  have : Module.Finite S Ω[S⁄E] := KaehlerDifferential.finite E S
  have : Module.Free S Ω[S⁄E] := Module.free_of_flat_of_isLocalRing
  have hϖ_ne0 : ϖ ≠ 0 := fun h0 ↦ IsDiscreteValuationRing.not_a_field S
    (hϖ.trans (by rw [show algebraMap R S t = 0 from h0, Ideal.span_singleton_zero]))
  have hK_fin : Module.finrank K Ω[K⁄E] = 1 ∧ KaehlerDifferential.D E K tK ≠ 0 := by
    let _ : Algebra S E := (localizationPoint x₀).toRingHom.toAlgebra
    have : IsScalarTower E S E :=
      .of_algebraMap_eq fun e ↦ ((localizationPoint x₀).commutes e).symm
    have hsurj : Function.Surjective (algebraMap S E) :=
      fun e ↦ ⟨algebraMap E _ e, (localizationPoint x₀).commutes e⟩
    have : Subsingleton Ω[E⁄E] :=
      KaehlerDifferential.subsingleton_of_surjective E E Function.surjective_id
    have hkerE : RingHom.ker (algebraMap S E) = Ideal.span {ϖ} :=
      (ker_localizationPoint x₀).trans hϖ
    have hϖ_mem : ϖ ∈ RingHom.ker (algebraMap S E) := hkerE ▸ Ideal.mem_span_singleton_self ϖ
    have htmul_ne : (1 : E) ⊗ₜ[S] KaehlerDifferential.D E S ϖ ≠ 0 := fun h0 ↦ by
      rw [← KaehlerDifferential.kerCotangentToTensor_toCotangent (R := E) (A := S) (B := E)
        ⟨ϖ, hϖ_mem⟩] at h0
      have hsq : ϖ ∈ RingHom.ker (algebraMap S E) ^ 2 := (Ideal.toCotangent_eq_zero _ _).mp
        ((KaehlerDifferential.kerCotangentToTensor_injective_of_formallySmooth (R := E) (P := S)
          (S := E) hsurj) (h0.trans (map_zero _).symm))
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
        (by rwa [hkerE, Ideal.span_singleton_pow] at hsq)
      exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top
        (Ideal.eq_top_of_isUnit_mem _ (hϖ ▸ Ideal.mem_span_singleton_self ϖ)
          (isUnit_iff_exists_inv.mpr ⟨c, mul_left_cancel₀ hϖ_ne0 (by linear_combination -hc)⟩))
    have hspanE : Submodule.span E {(1 : E) ⊗ₜ[S] KaehlerDifferential.D E S ϖ} = ⊤ := by
      rw [eq_top_iff]; rintro z -
      obtain ⟨u, rfl⟩ := (KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange
        E S E hsurj z).mp (Subsingleton.elim _ _)
      obtain ⟨⟨r, hr⟩, rfl⟩ := Ideal.toCotangent_surjective _ u
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp (hkerE ▸ hr)
      rw [KaehlerDifferential.kerCotangentToTensor_toCotangent, Derivation.leibniz,
        TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul', Algebra.smul_def, Algebra.smul_def,
        RingHom.mem_ker.mp hϖ_mem, zero_mul, TensorProduct.zero_tmul, add_zero, mul_one,
        ← mul_one (algebraMap S E s), ← smul_eq_mul, ← TensorProduct.smul_tmul']
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hfinS : Module.finrank S Ω[S⁄E] = 1 := by
      simpa only [Module.finrank_baseChange] using
        (finrank_eq_one_iff_of_ne_zero _ htmul_ne).mpr hspanE
    obtain ⟨eΩ⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hfinS
    have : Algebra.FormallyEtale S K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors S)
    let eK := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale E S K
    refine ⟨eK.symm.finrank_eq.trans (by simpa [Module.finrank_baseChange] using hfinS),
      fun h0 ↦ htmul_ne ?_⟩
    have hKtmul : (1 : K) ⊗ₜ[S] KaehlerDifferential.D E S ϖ = 0 := by
      rw [← KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap E S K ϖ,
        show KaehlerDifferential.D E K (algebraMap S K ϖ) = 0 by
          simpa [ϖ, tK, ← IsScalarTower.algebraMap_apply R S K] using h0, map_zero]
    let rid : K ⊗[S] Ω[S⁄E] ≃ₗ[K] K :=
      (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K) eΩ.symm).trans
        (TensorProduct.AlgebraTensorModule.rid S K K)
    have h0S : eΩ.symm (KaehlerDifferential.D E S ϖ) = 0 := IsFractionRing.injective S K
      ((by simpa [rid, Algebra.smul_def] using congr_arg rid hKtmul :
        algebraMap S K (eΩ.symm (KaehlerDifferential.D E S ϖ)) = 0).trans (map_zero _).symm)
    rw [eΩ.symm.injective (h0S.trans (map_zero eΩ.symm).symm), TensorProduct.tmul_zero]
  have : Algebra.EssFiniteType E K :=
    have : Algebra.EssFiniteType R K :=
      Algebra.EssFiniteType.of_isLocalization (S := K) (nonZeroDivisors R)
    Algebra.EssFiniteType.comp E R K
  have : Algebra.EssFiniteType E⟮tK⟯ K := Algebra.EssFiniteType.of_comp E E⟮tK⟯ K
  have hsep : Algebra.IsSeparable E⟮tK⟯ K :=
    TauCeti.isSeparable_of_finrank_kaehlerDifferential_eq_one hK_fin.1
      (y := IntermediateField.AdjoinSimple.gen E tK) hK_fin.2
  have : Algebra.FormallyUnramified E⟮tK⟯ K := Algebra.FormallyUnramified.of_isSeparable E⟮tK⟯ K
  exact ⟨htK_trans, hsep, Algebra.FormallyUnramified.finite_of_free E⟮tK⟯ K⟩

private lemma exists_clear_denom_ratFunc {E L : Type*} [Field E] [Field L] [Algebra E L]
    {t : L} (ht : Transcendental E t) (Q : (↥E⟮t⟯)[X]) :
    ∃ (D : E[X]) (A : E[X][Y]), D ≠ 0 ∧
      A.map (ratFuncMap ht) = Polynomial.C (ratFuncMap ht D) * Q := by
  classical
  let φ := RatFunc.algEquivOfTranscendental t ht; let ψ := ratFuncMap ht
  let D : E[X] := ∏ j ∈ Q.support, (φ.symm (Q.coeff j)).denom
  refine ⟨D, ∑ j ∈ Q.support, Polynomial.monomial j ((φ.symm (Q.coeff j)).num *
      ∏ k ∈ Q.support.erase j, (φ.symm (Q.coeff k)).denom),
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ RatFunc.denom_ne_zero _, ?_⟩
  ext j; rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq']
  split_ifs with hj
  · have hmul' : ψ (φ.symm (Q.coeff j)).num = Q.coeff j * ψ (φ.symm (Q.coeff j)).denom := by
      have h1 := congr_arg φ <| (div_eq_iff (RatFunc.algebraMap_ne_zero
        (RatFunc.denom_ne_zero _))).mp (RatFunc.num_div_denom (φ.symm (Q.coeff j)))
      rwa [map_mul, AlgEquiv.apply_symm_apply] at h1
    exact congr_arg Subtype.val (by
      rw [map_mul, hmul']; dsimp only [D]
      rw [(Finset.mul_prod_erase Q.support _ hj).symm, map_mul]; ring :
      ψ ((φ.symm (Q.coeff j)).num * ∏ k ∈ Q.support.erase j, (φ.symm (Q.coeff k)).denom) =
        ψ D * Q.coeff j)
  · rw [map_zero, Polynomial.notMem_support_iff.mp hj, mul_zero]

private lemma aevalAeval_eq_of_ratFunc_eq {E L : Type*} [Field E] [Field L] [Algebra E L]
    {t : L} (ht : Transcendental E t) (Q : (↥E⟮t⟯)[X]) {D : E[X]} {A : E[X][Y]}
    (heq : A.map (ratFuncMap ht) = Polynomial.C (ratFuncMap ht D) * Q) (y : L) :
    Polynomial.aevalAeval t y A = Polynomial.aeval t D * Polynomial.aeval y Q := by
  have hev := congr_arg (Polynomial.eval₂ (algebraMap ↥E⟮t⟯ L) y) heq
  rw [Polynomial.eval₂_map, comp_ratFuncMap ht, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hev
  have h2 : ∀ B : E[X][Y],
      Polynomial.aevalAeval t y B = B.eval₂ (Polynomial.aeval t).toRingHom y := fun B ↦ by
    induction B using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq]
    | monomial k g => rw [Polynomial.aevalAeval_monomial, Polynomial.eval₂_monomial]; rfl
  rw [h2, Polynomial.aeval_def]
  rwa [show algebraMap ↥E⟮t⟯ L (ratFuncMap ht D) = Polynomial.aeval t D from
    DFunLike.congr_fun (comp_ratFuncMap ht) D] at hev

private noncomputable def mvHomogEval {E : Type*} [CommRing E] {s : ℕ}
    (D : E[X]) (A : Fin s → E[X][Y]) (p : MvPolynomial (Fin s) E) : E[X][Y] :=
  ∑ m ∈ p.support, Polynomial.CC (p.coeff m) * (∏ i : Fin s, A i ^ m i) *
    Polynomial.C (D ^ (p.totalDegree - ∑ i : Fin s, m i))

private lemma aevalAeval_mvHomogEval {E B : Type*} [CommRing E] [Field B] [Algebra E B]
    {s : ℕ} {D : E[X]} {A : Fin s → E[X][Y]} (p : MvPolynomial (Fin s) E)
    {t y : B} (hD : Polynomial.aeval t D ≠ 0) :
    Polynomial.aevalAeval t y (mvHomogEval D A p) =
      Polynomial.aeval t D ^ p.totalDegree *
        MvPolynomial.aeval (fun i ↦ Polynomial.aevalAeval t y (A i) / Polynomial.aeval t D) p := by
  classical
  let d := p.totalDegree
  change Polynomial.aevalAeval t y (mvHomogEval D A p) = Polynomial.aeval t D ^ d *
    MvPolynomial.aeval (fun i ↦ Polynomial.aevalAeval t y (A i) / Polynomial.aeval t D) p
  rw [mvHomogEval, map_sum]; conv_rhs => rw [MvPolynomial.as_sum p, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : Polynomial.aeval t D ^ d = (∏ i : Fin s, Polynomial.aeval t D ^ m i) *
      Polynomial.aeval t D ^ (d - ∑ i : Fin s, m i) := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add, Nat.add_sub_of_le
      (by simpa [d, Finsupp.sum_fintype] using MvPolynomial.le_totalDegree hm)]
  have hprod : (∏ i : Fin s, Polynomial.aeval t D ^ m i) *
      (∏ i : Fin s, (Polynomial.aevalAeval t y (A i) / Polynomial.aeval t D) ^ m i) =
      ∏ i : Fin s, Polynomial.aevalAeval t y (A i) ^ m i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hD)]
  rw [map_mul, map_mul, Polynomial.aevalAeval_C, Polynomial.aeval_C, map_prod,
    Polynomial.aevalAeval_C, map_pow, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp only [map_pow]
  change (algebraMap E B (p.coeff m) * ∏ i : Fin s, Polynomial.aevalAeval t y (A i) ^ m i) *
      Polynomial.aeval t D ^ (d - ∑ i : Fin s, m i) =
    Polynomial.aeval t D ^ d * (algebraMap E B (p.coeff m) *
      ∏ i : Fin s, (Polynomial.aevalAeval t y (A i) / Polynomial.aeval t D) ^ m i)
  rw [← hprod, hdeg]; ring

private lemma exists_primitive_element_in_ring {E R : Type*} [Field E] [CommRing R] [IsDomain R]
    [Algebra E R] {t : R} (htK : Transcendental E (algebraMap R (FractionRing R) t))
    [Algebra.IsSeparable E⟮algebraMap R (FractionRing R) t⟯ (FractionRing R)]
    [FiniteDimensional E⟮algebraMap R (FractionRing R) t⟯ (FractionRing R)] :
    ∃ y : R, E⟮algebraMap R (FractionRing R) t⟯⟮algebraMap R (FractionRing R) y⟯ = ⊤ := by
  classical
  let K := FractionRing R; let tK : K := algebraMap R K t
  obtain ⟨α, hα⟩ := Field.exists_primitive_element E⟮tK⟯ K
  obtain ⟨a, b, hb0, hab⟩ := IsFractionRing.div_surjective (A := R) α
  let bK : K := algebraMap R K b
  have hbK0 : bK ≠ 0 :=
    fun h0 ↦ nonZeroDivisors.ne_zero hb0 (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
  obtain ⟨Db, Ab, hDb0, hAb⟩ := exists_clear_denom_ratFunc htK (minpoly E⟮tK⟯ bK)
  let y : R := a * (-Polynomial.aevalAeval t b Ab.divX)
  have hyK_eq : algebraMap R K y = α * Polynomial.aeval tK (Ab.coeff 0) := by
    have hsplit_ev := congr_arg (Polynomial.aevalAeval tK bK) (Polynomial.X_mul_divX_add Ab)
    rw [aevalAeval_eq_of_ratFunc_eq htK _ hAb bK, minpoly.aeval, mul_zero, map_add, map_mul,
      Polynomial.aevalAeval_C, Polynomial.aevalAeval_Y] at hsplit_ev
    have hb_inv : bK * (-Polynomial.aevalAeval tK bK Ab.divX) = Polynomial.aeval tK (Ab.coeff 0) :=
      by linear_combination -hsplit_ev
    have hMbK : algebraMap R K (Polynomial.aevalAeval t b Ab.divX) =
        Polynomial.aevalAeval tK bK Ab.divX :=
      aevalAeval_algHom_comp (IsScalarTower.toAlgHom E R K) t b Ab.divX
    rw [show algebraMap R K y = algebraMap R K a * (-Polynomial.aevalAeval tK bK Ab.divX) by
      simp only [y, map_mul, map_neg, hMbK], ← hb_inv, ← mul_assoc, ← hab, div_mul_cancel₀ _ hbK0]
  have hAb0_ne0 : Ab.coeff 0 ≠ 0 := fun h0 ↦ by
    have hmul := congr_arg (fun G : (↥E⟮tK⟯)[X] ↦ G.coeff 0) hAb
    rw [Polynomial.coeff_map, h0, map_zero, Polynomial.coeff_C_mul, eq_comm, mul_eq_zero] at hmul
    exact minpoly.coeff_zero_ne_zero (IsIntegral.of_finite E⟮tK⟯ bK) hbK0
      (hmul.resolve_left fun h ↦ hDb0 (ratFuncMap_injective htK (h.trans (map_zero _).symm)))
  refine ⟨y, eq_top_iff.mpr ?_⟩
  rw [← hα, IntermediateField.adjoin_simple_le_iff]
  have hc0_map : algebraMap ↥E⟮tK⟯ K (ratFuncMap htK (Ab.coeff 0)) =
      Polynomial.aeval tK (Ab.coeff 0) := DFunLike.congr_fun (comp_ratFuncMap htK) (Ab.coeff 0)
  rw [show α = algebraMap ↥E⟮tK⟯ K (ratFuncMap htK (Ab.coeff 0))⁻¹ * algebraMap R K y by
    rw [map_inv₀, hc0_map, hyK_eq, mul_comm α _, ← mul_assoc,
      inv_mul_cancel₀ (fun h0 ↦ hAb0_ne0 ((transcendental_iff.mp htK) _ h0)), one_mul]]
  exact IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ _)
    (IntermediateField.mem_adjoin_simple_self _ _)

private lemma exists_evalEval_for_presentation {E R : Type*} [Field E] [CommRing R] [IsDomain R]
    [Algebra E R] [Algebra.FiniteType E R] {t y : R} {P : E[X][Y]} {D₀ : E[X]} (hD₀0 : D₀ ≠ 0)
    (htK : Transcendental E (algebraMap R (FractionRing R) t))
    [FiniteDimensional E⟮algebraMap R (FractionRing R) t⟯ (FractionRing R)]
    (hP : P.map (ratFuncMap htK) =
      Polynomial.C (ratFuncMap htK D₀) * minpoly E⟮algebraMap R (FractionRing R) t⟯
        (algebraMap R (FractionRing R) y))
    (hyK_top : E⟮algebraMap R (FractionRing R) t⟯⟮algebraMap R (FractionRing R) y⟯ = ⊤)
    (hbranch : ∀ Q : E[X][Y],
      Polynomial.aevalAeval (algebraMap R (FractionRing R) t) (algebraMap R (FractionRing R) y) Q ≠
        0 → ∃ t₀ y₀ : E, P.evalEval t₀ y₀ = 0 ∧ Q.evalEval t₀ y₀ ≠ 0)
    {h : R} (hh : h ≠ 0) : ∃ x : R →ₐ[E] E, x h ≠ 0 := by
  classical
  let K := FractionRing R; let tK : K := algebraMap R K t; let yK : K := algebraMap R K y
  have htr : ∀ {q : E[X]}, q ≠ 0 → Polynomial.aeval tK q ≠ 0 :=
    fun hq h0 ↦ hq ((transcendental_iff.mp htK) _ h0)
  obtain ⟨s, ψ, hψ_surj⟩ :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType E R)
  choose Di Ai hDi0 hAi using fun i : Fin s ↦ (by
    have hmem : algebraMap R K (ψ (MvPolynomial.X i)) ∈
        (Polynomial.aeval (R := E⟮tK⟯) yK).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval E⟮tK⟯ yK,
        ← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
          (IsIntegral.of_finite E⟮tK⟯ yK).isAlgebraic, hyK_top]; trivial
    obtain ⟨qi, hqi⟩ := hmem
    obtain ⟨Di, Ai, hDi0, hAi⟩ := exists_clear_denom_ratFunc htK qi
    exact ⟨Di, Ai, hDi0, by rw [aevalAeval_eq_of_ratFunc_eq htK qi hAi yK]; exact congr_arg _ hqi⟩ :
      ∃ (Di : E[X]) (Ai : E[X][Y]), Di ≠ 0 ∧ Polynomial.aevalAeval tK yK Ai =
        Polynomial.aeval tK Di * algebraMap R K (ψ (MvPolynomial.X i)))
  let D : E[X] := ∏ i : Fin s, Di i
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hDi0 i
  let A : Fin s → E[X][Y] := fun i ↦ Polynomial.C (∏ j ∈ Finset.univ.erase i, Di j) * Ai i
  have hmv_K : ∀ p : MvPolynomial (Fin s) E,
      Polynomial.aevalAeval tK yK (mvHomogEval D A p) =
        Polynomial.aeval tK D ^ p.totalDegree * algebraMap R K (ψ p) := fun p ↦ by
    rw [aevalAeval_mvHomogEval p (htr hD0)]; congr 1
    rw [show (fun i ↦ Polynomial.aevalAeval tK yK (A i) / Polynomial.aeval tK D) =
        fun i ↦ algebraMap R K (ψ (MvPolynomial.X i)) by
      ext i; rw [div_eq_iff (htr hD0)]; simp only [A, map_mul, Polynomial.aevalAeval_C, hAi i,
        show D = (∏ j ∈ Finset.univ.erase i, Di j) * Di i from
          (Finset.mul_prod_erase Finset.univ Di (Finset.mem_univ i)).symm.trans (mul_comm _ _)]
      ring]
    exact DFunLike.congr_fun (MvPolynomial.algHom_ext fun i ↦ by simp :
      MvPolynomial.aeval (fun i ↦ algebraMap R K (ψ (MvPolynomial.X i))) =
        (IsScalarTower.toAlgHom E R K).comp ψ) p
  obtain ⟨p_h, hp_h⟩ := hψ_surj h
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian (RingHom.ker ψ)
  choose Crel Urel hCrel0 hCrel_eq using fun rel : G ↦ (by
    have hψrel : ψ rel.1 = 0 := by
      change rel.1 ∈ RingHom.ker ψ; rw [← hG]; exact Submodule.subset_span rel.2
    have hrel_map : Polynomial.aeval yK ((mvHomogEval D A rel.1).map (ratFuncMap htK)) = 0 := by
      have h1 := aevalAeval_eq_of_ratFunc_eq htK ((mvHomogEval D A rel.1).map (ratFuncMap htK))
        (D := 1) (A := mvHomogEval D A rel.1) (by simp) yK
      rw [map_one, one_mul] at h1; rw [← h1, hmv_K, hψrel, map_zero, mul_zero]
    obtain ⟨W, hW⟩ := minpoly.dvd E⟮tK⟯ yK hrel_map
    obtain ⟨Erel, Urel, hErel0, hUrel⟩ := exists_clear_denom_ratFunc htK W
    refine ⟨D₀ * Erel, Urel, mul_ne_zero hD₀0 hErel0,
      Polynomial.map_injective (ratFuncMap htK) (ratFuncMap_injective htK) ?_⟩
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, map_mul, Polynomial.C_mul,
      hP, hUrel, hW]; ring : ∃ (Crel : E[X]) (Urel : E[X][Y]),
      Crel ≠ 0 ∧ Polynomial.C Crel * mvHomogEval D A rel.1 = P * Urel)
  let H : E[X][Y] := mvHomogEval D A p_h * Polynomial.C D * ∏ rel : G, Polynomial.C (Crel rel)
  have hH_K : Polynomial.aevalAeval tK yK H ≠ 0 := by
    simp only [H, map_mul, map_prod, Polynomial.aevalAeval_C, hmv_K, hp_h]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (htr hD0))
      fun h0 ↦ hh (IsFractionRing.injective R K (h0.trans (map_zero _).symm))) (htr hD0))
      (Finset.prod_ne_zero_iff.mpr fun rel _ ↦ htr (hCrel0 rel))
  obtain ⟨t₀, z₀, hPt₀, hHt₀⟩ := hbranch H hH_K
  rw [show H.evalEval t₀ z₀ = (mvHomogEval D A p_h).evalEval t₀ z₀ * D.eval t₀ *
      ∏ rel : G, (Crel rel).eval t₀ by
    simp [H, Polynomial.evalEval_mul, Polynomial.evalEval_prod, Polynomial.evalEval_C]] at hHt₀
  have hph_eval := left_ne_zero_of_mul (left_ne_zero_of_mul hHt₀)
  have hD_eval := right_ne_zero_of_mul (left_ne_zero_of_mul hHt₀)
  let v : Fin s → E := fun i ↦ (A i).evalEval t₀ z₀ / D.eval t₀
  have hmv_E : ∀ p : MvPolynomial (Fin s) E,
      (mvHomogEval D A p).evalEval t₀ z₀ = D.eval t₀ ^ p.totalDegree * MvPolynomial.eval v p :=
    fun p ↦ by
      have haevD : Polynomial.aeval t₀ D = D.eval t₀ := by
        rw [Polynomial.aeval_def, Algebra.algebraMap_self]; rfl
      have h1 := aevalAeval_mvHomogEval (B := E) (A := A) (y := z₀) p (haevD.symm ▸ hD_eval)
      rwa [Polynomial.coe_aevalAeval_eq_evalEval, haevD, MvPolynomial.aeval_eq_eval] at h1
  have hker_sub : ∀ a ∈ RingHom.ker ψ, MvPolynomial.aeval v a = 0 := fun a ha ↦
    (show RingHom.ker ψ ≤ RingHom.ker (MvPolynomial.aeval v) by
      rw [← hG, Ideal.submodule_span_eq, Ideal.span_le]; intro rel hrel
      have hev := congr_arg (Polynomial.evalEval t₀ z₀) (hCrel_eq ⟨rel, hrel⟩)
      rw [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.evalEval_mul, hPt₀, zero_mul,
        mul_eq_zero] at hev
      have hCne := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hHt₀) ⟨rel, hrel⟩
        (Finset.mem_univ _)
      simpa [RingHom.mem_ker] using (mul_eq_zero.mp
        ((hmv_E rel).symm.trans (hev.resolve_left hCne))).resolve_left (pow_ne_zero _ hD_eval)) ha
  let x : R →ₐ[E] E :=
    (Ideal.Quotient.liftₐ (RingHom.ker ψ) (MvPolynomial.aeval v) hker_sub).comp
      (Ideal.quotientKerAlgEquivOfSurjective hψ_surj).symm.toAlgHom
  refine ⟨x, fun hx0 ↦ hph_eval ?_⟩
  rw [hmv_E, show MvPolynomial.eval v p_h = x h by rw [← hp_h]; simp [x], hx0, mul_zero]

/-- Over a $p$-closed field $E$ ($p$ prime), if $R$ is a finitely generated integral $E$-algebra
with an $E$-rational point $x_0 : R \to_E E$ such that $R_{\ker x_0}$ is a discrete valuation
ring and formally smooth over $E$, then for any nonzero $h \in R$ there exists an $E$-rational
point $x : R \to_E E$ with $x(h) \ne 0$. -/
public theorem Field.IsPClosed.exists_algHom_ne_zero_of_dvr {p : ℕ} [Fact p.Prime] {E R : Type*}
    [Field E] (hE : Field.IsPClosed p E) [CommRing R] [IsDomain R] [Algebra E R]
    [Algebra.FiniteType E R] (x₀ : R →ₐ[E] E)
    [IsDiscreteValuationRing (Localization.AtPrime (RingHom.ker x₀))]
    [Algebra.FormallySmooth E (Localization.AtPrime (RingHom.ker x₀))]
    {h : R} (hh : h ≠ 0) : ∃ x : R →ₐ[E] E, x h ≠ 0 := by
  let S := Localization.AtPrime (RingHom.ker x₀); let K := FractionRing R
  obtain ⟨ϖ₀, hϖ₀⟩ := IsPrincipalIdealRing.principal (IsLocalRing.maximalIdeal S)
  obtain ⟨t, d, htd⟩ := IsLocalization.exists_mk'_eq (RingHom.ker x₀).primeCompl ϖ₀
  have hspan₀ : IsLocalRing.maximalIdeal S = Ideal.span {ϖ₀} :=
    Submodule.IsPrincipal.span_singleton_generator (IsLocalRing.maximalIdeal S) ▸ hϖ₀
  have hϖ : IsLocalRing.maximalIdeal S = Ideal.span {algebraMap R S t} := by
    rw [hspan₀, Ideal.span_singleton_eq_span_singleton]
    exact ⟨(IsLocalization.map_units S d).unit, by
      change ϖ₀ * algebraMap R S d = algebraMap R S t; rw [← htd, IsLocalization.mk'_spec]⟩
  obtain ⟨htK_trans, hsep, hfin⟩ := isSeparable_and_finiteDimensional_of_dvr x₀ hϖ
  obtain ⟨y, hyK_top⟩ := exists_primitive_element_in_ring htK_trans
  let tK : K := algebraMap R K t; let yK : K := algebraMap R K y
  obtain ⟨D₀, P, hD₀0, hP⟩ := exists_clear_denom_ratFunc htK_trans (minpoly E⟮tK⟯ yK)
  have hPyK : Polynomial.aevalAeval tK yK P = 0 := by
    rw [aevalAeval_eq_of_ratFunc_eq htK_trans _ hP yK, minpoly.aeval, mul_zero]
  have hdPyK : Polynomial.aevalAeval tK yK (Polynomial.derivative P) ≠ 0 := by
    rw [aevalAeval_eq_of_ratFunc_eq htK_trans (Polynomial.derivative (minpoly E⟮tK⟯ yK))
      (by rw [← Polynomial.derivative_map, hP, Polynomial.derivative_C_mul]) yK]
    exact mul_ne_zero (fun h0 ↦ hD₀0 ((transcendental_iff.mp htK_trans) _ h0))
      ((Algebra.IsSeparable.isSeparable E⟮tK⟯ yK).aeval_derivative_ne_zero (minpoly.aeval E⟮tK⟯ yK))
  let ι : R →ₐ[E] PowerSeries E := (IsDiscreteValuationRing.rationalAdicJet (algebraMap R S t) hϖ
    (localizationResidueEquiv x₀)).comp (IsScalarTower.toAlgHom E R S)
  have hι_inj : Function.Injective ι :=
    (IsDiscreteValuationRing.rationalAdicJet_injective (algebraMap R S t) hϖ
      (localizationResidueEquiv x₀)).comp (FaithfulSMul.algebraMap_injective R S)
  have hPS_iff : ∀ Q : E[X][Y],
      Polynomial.aevalAeval (PowerSeries.X : PowerSeries E) (ι y) Q = 0 ↔
        Polynomial.aevalAeval tK yK Q = 0 := fun Q ↦ by
    rw [show Polynomial.aevalAeval (PowerSeries.X : PowerSeries E) (ι y) Q =
        ι (Polynomial.aevalAeval t y Q) by
          rw [aevalAeval_algHom_comp ι t y Q, show ι t = PowerSeries.X from
            IsDiscreteValuationRing.rationalAdicJet_uniformizer _ hϖ (localizationResidueEquiv x₀)],
      show Polynomial.aevalAeval tK yK Q = algebraMap R K (Polynomial.aevalAeval t y Q) from
        (aevalAeval_algHom_comp (IsScalarTower.toAlgHom E R K) t y Q).symm]
    exact ⟨fun h0 ↦ by rw [hι_inj (h0.trans (map_zero _).symm), map_zero],
      fun h0 ↦ by rw [IsFractionRing.injective R K (h0.trans (map_zero _).symm), map_zero]⟩
  refine exists_evalEval_for_presentation hD₀0 htK_trans hP hyK_top (fun Q hQ ↦ ?_) hh
  obtain ⟨t₀, z₀, -, hPt₀, hQt₀⟩ := hE.exists_evalEval_eq_zero_of_powerSeries_derivative_ne_zero
    ((hPS_iff P).mpr hPyK) (mt (hPS_iff (Polynomial.derivative P)).mp hdPyK) (mt (hPS_iff Q).mp hQ)
  exact ⟨t₀, z₀, hPt₀, hQt₀⟩

end SmoothDVRSpecialization

section SmoothVarietySpecialization

attribute [local instance] RingHom.ker_isPrime

private lemma exists_hyperplane_parameter_not_dvd {E S : Type*} [Field E] [Infinite E]
    [CommRing S] [Algebra E S] [IsRegularLocalRing S] {n : ℕ}
    (hn : (IsLocalRing.maximalIdeal S).spanFinrank = n + 2) {s : S} (hs : s ≠ 0) :
    ∃ x : S, x ∈ IsLocalRing.maximalIdeal S ∧ x ∉ IsLocalRing.maximalIdeal S ^ 2 ∧
      s ∉ Ideal.span {x} := by
  classical
  obtain ⟨u, hucard, huspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsLocalRing.maximalIdeal S).fg_of_isNoetherianRing
  let e : Fin (n + 2) ≃ u := (Fintype.equivFinOfCardEq (by simp [hucard, hn])).symm
  let g : Fin (n + 2) → S := fun i ↦ (e i).1
  have hg_span : Ideal.span (Set.range g) = IsLocalRing.maximalIdeal S := by
    rwa [show Set.range g = (u : Set S) by
      ext z; exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hz ↦ ⟨e.symm ⟨z, hz⟩, by simp [g]⟩⟩]
  have hlin : ∀ c0 c1 : S, c0 * g 0 + c1 * g 1 ∈ IsLocalRing.maximalIdeal S ^ 2 →
      c0 ∈ IsLocalRing.maximalIdeal S ∧ c1 ∈ IsLocalRing.maximalIdeal S := fun c0 c1 hmem ↦ by
    let c : Fin (n + 2) → S := fun i ↦ if i = 0 then c0 else if i = 1 then c1 else 0
    have h01 : (0 : Fin (n + 2)) ≠ 1 := by simp
    have hsum : ∑ i : Fin (n + 2), c i * g i = c0 * g 0 + c1 * g 1 := by
      rw [Finset.sum_eq_add (0 : Fin (n + 2)) 1 h01 (fun i _ hi ↦ by simp [c, hi.1, hi.2])
        (by simp) (by simp)]
      simp [c, h01.symm]
    have hdep :=
      TauCeti.IsLocalRing.mem_maximalIdeal_of_sum_mul_mem_sq hg_span hn (hsum.symm ▸ hmem)
    exact ⟨by simpa [c] using hdep 0, by simpa [c, h01.symm] using hdep 1⟩
  let x : E → S := fun a ↦ g 0 + algebraMap E S a * g 1
  have hxm : ∀ a : E, x a ∈ IsLocalRing.maximalIdeal S := fun a ↦
    Ideal.add_mem _ (hg_span ▸ Ideal.subset_span ⟨0, rfl⟩)
      (Ideal.mul_mem_left _ _ (hg_span ▸ Ideal.subset_span ⟨1, rfl⟩))
  have hx2 : ∀ a : E, x a ∉ IsLocalRing.maximalIdeal S ^ 2 := fun a h2 ↦
    (IsLocalRing.maximalIdeal.isMaximal S).ne_top (Ideal.eq_top_of_isUnit_mem _
      (hlin 1 (algebraMap E S a) (by simpa [x] using h2)).1 isUnit_one)
  have hinj : Function.Injective (fun a : E ↦ Ideal.span ({x a} : Set S)) := fun a b hab ↦ by
    by_contra hne; dsimp only at hab
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
      (hab ▸ Ideal.mem_span_singleton_self (x b) : x b ∈ Ideal.span {x a})
    obtain ⟨h1r, hba⟩ := hlin (1 - r) (algebraMap E S b - r * algebraMap E S a) (by
      rw [show (1 - r) * g 0 + (algebraMap E S b - r * algebraMap E S a) * g 1 =
          x b - r * x a by simp [x]; ring, hr, sub_self]; exact zero_mem _)
    exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top (Ideal.eq_top_of_isUnit_mem _ (by
      rw [map_sub, show algebraMap E S b - algebraMap E S a =
          (algebraMap E S b - r * algebraMap E S a) - (1 - r) * algebraMap E S a by ring]
      exact Ideal.sub_mem _ hba (Ideal.mul_mem_right _ _ h1r) :
        algebraMap E S (b - a) ∈ IsLocalRing.maximalIdeal S)
      ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne))).map (algebraMap E S)))
  have hmin : ∀ a : E, s ∈ Ideal.span {x a} → Ideal.span {x a} ∈ (Ideal.span {s}).minimalPrimes :=
    fun a hsa ↦ ⟨⟨TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq (hxm a) (hx2 a),
      (Ideal.span_singleton_le_iff_mem _).mpr hsa⟩, fun q ⟨hq, hsq⟩ hqa ↦ by
        by_contra hne
        have hq_bot := Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {x a}) q
          q.fg_of_isNoetherianRing (fun y hy ↦ by
            obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp (hqa hy)
            rw [mul_comm, ← smul_eq_mul]
            exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (x a))
              ((hq.mem_or_mem hy).resolve_right fun hxq ↦
                hne ((Ideal.span_singleton_le_iff_mem _).mpr hxq)))
          (by rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top,
            Ideal.span_singleton_le_iff_mem]; exact hxm a)
        exact hs (by simpa [hq_bot] using (Ideal.span_singleton_le_iff_mem _).mp hsq)⟩
  obtain ⟨a, ha⟩ := (((Ideal.finite_minimalPrimes_of_isNoetherianRing S (Ideal.span {s})).preimage
    hinj.injOn).subset (fun a (ha : s ∈ Ideal.span {x a}) ↦ hmin a ha) :
      {a : E | s ∈ Ideal.span {x a}}.Finite).exists_notMem
  exact ⟨x a, hxm a, hx2 a, ha⟩

private lemma exists_algHom_ne_zero_of_formallySmooth_atPrime_aux {p : ℕ} [Fact p.Prime]
    {E : Type*} [Field E] (hE : Field.IsPClosed p E) :
    ∀ (d : ℕ) {R : Type*} [CommRing R] [IsDomain R] [Algebra E R] [Algebra.FiniteType E R]
      (x₀ : R →ₐ[E] E) [IsRegularLocalRing (Localization.AtPrime (RingHom.ker x₀))]
      [Algebra.FormallySmooth E (Localization.AtPrime (RingHom.ker x₀))],
      (IsLocalRing.maximalIdeal (Localization.AtPrime (RingHom.ker x₀))).spanFinrank = d →
      ∀ {h : R}, h ≠ 0 → ∃ x : R →ₐ[E] E, x h ≠ 0 := by
  intro d; induction d with
  | zero =>
    intro R _ _ _ _ x₀ _ _ hdim h hh
    let S := Localization.AtPrime (RingHom.ker x₀)
    refine ⟨x₀, fun hx0 ↦ hh <| FaithfulSMul.algebraMap_injective R S ?_⟩
    have hmem := (IsLocalization.AtPrime.to_map_mem_maximal_iff S (RingHom.ker x₀) h).mpr hx0
    rw [(Submodule.spanFinrank_eq_zero_iff_eq_bot
      (IsLocalRing.maximalIdeal S).fg_of_isNoetherianRing).mp hdim, Ideal.mem_bot] at hmem
    exact hmem.trans (map_zero _).symm
  | succ d ih =>
    intro R _ _ _ _ x₀ _ _ hdim h hh
    let S := Localization.AtPrime (RingHom.ker x₀)
    cases d with
    | zero =>
      have : IsDiscreteValuationRing S :=
        TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr <| by
          rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, hdim]; rfl
      exact hE.exists_algHom_ne_zero_of_dvr x₀ hh
    | succ n =>
      have : Infinite E := hE.infinite
      obtain ⟨x, hxm, hx2, hhx⟩ := exists_hyperplane_parameter_not_dvd (E := E) hdim
        (fun h0 ↦ hh (FaithfulSMul.algebraMap_injective R S (h0.trans (map_zero _).symm)))
      have hx0 : x ≠ 0 := fun h0 ↦ hx2 (h0 ▸ zero_mem _)
      have : (Ideal.span {x}).IsPrime :=
        TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq hxm hx2
      let q : Ideal R := (Ideal.span {x}).comap (algebraMap R S)
      let R' := R ⧸ q; let S' := S ⧸ Ideal.span {x}
      have : IsDomain R' := (Ideal.Quotient.isDomain_iff_prime q).mpr (Ideal.IsPrime.comap _)
      have : Algebra.FiniteType E R' :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ E q) Ideal.Quotient.mk_surjective
      have : IsRegularLocalRing S' := TauCeti.IsRegularLocalRing.quotient_span_singleton hxm hx2
      have hdim' : (IsLocalRing.maximalIdeal S').spanFinrank = n + 1 := by
        have := TauCeti.IsRegularLocalRing.spanFinrank_maximalIdeal_quotient_span_singleton_add_one
          hx0
        dsimp only [S', S]
        omega
      let x₀' : R' →ₐ[E] E := Ideal.Quotient.liftₐ q x₀ fun r hr ↦ by
        change r ∈ RingHom.ker x₀
        rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff S (RingHom.ker x₀) r]
        exact ((Ideal.span_singleton_le_iff_mem _).mpr hxm) hr
      let f : R' →ₐ[E] S' :=
        Ideal.Quotient.liftₐ q ((Ideal.Quotient.mkₐ E (Ideal.span {x})).comp
          (IsScalarTower.toAlgHom E R S)) fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr ha
      let _ : Algebra R' S' := f.toRingHom.toAlgebra
      have : IsScalarTower E R' S' := .of_algebraMap_eq fun e ↦ (f.commutes e).symm
      have hloc : IsLocalization (RingHom.ker x₀').primeCompl S' := by
        refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun z ↦ ?_, fun {r₁ r₂} hr ↦ ?_⟩
        · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
          have hr : r ∈ (RingHom.ker x₀).primeCompl := hy
          exact (IsLocalization.map_units S ⟨r, hr⟩).map (Ideal.Quotient.mk (Ideal.span {x}))
        · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
          obtain ⟨r, d, rfl⟩ := IsLocalization.exists_mk'_eq (RingHom.ker x₀).primeCompl s
          refine ⟨⟨Ideal.Quotient.mk q r, ⟨Ideal.Quotient.mk q d, d.2⟩⟩, ?_⟩
          exact (map_mul (Ideal.Quotient.mk (Ideal.span {x})) _ _).symm.trans
            (congr_arg _ (IsLocalization.mk'_spec S r d))
        · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r₁
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r₂
          refine ⟨⟨1, fun h1 ↦ (RingHom.ker_isPrime x₀').ne_top
            (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)⟩, ?_⟩
          rw [one_mul, one_mul, Ideal.Quotient.eq]
          change algebraMap R S (a - b) ∈ Ideal.span {x}
          rwa [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      let eLoc : Localization.AtPrime (RingHom.ker x₀') ≃ₐ[E] S' :=
        (IsLocalization.algEquiv (RingHom.ker x₀').primeCompl
          (Localization.AtPrime (RingHom.ker x₀')) S').restrictScalars E
      let ptS' : S' →ₐ[E] E := (localizationPoint x₀').comp eLoc.symm.toAlgHom
      have hsurj_ptS' : Function.Surjective ptS' := fun e ↦ ⟨algebraMap E S' e, ptS'.commutes e⟩
      have : Algebra.FormallySmooth E (IsLocalRing.ResidueField S') :=
        Algebra.FormallySmooth.of_equiv ((Ideal.quotientEquivAlgOfEq E
          (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hsurj_ptS')).symm
            ).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj_ptS')).symm
      have : Algebra.EssFiniteType E S := essFiniteType_atPrime x₀
      have : Module.Finite S Ω[S⁄E] := KaehlerDifferential.finite E S
      have : Algebra.FormallySmooth E S' :=
        TauCeti.formallySmooth_of_ker_eq_span_of_sum_mul_mem_sq (K := E) (P := S) (S := S')
          (τ := Unit) (g := fun _ ↦ x) Ideal.Quotient.mk_surjective
          (by rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker, Set.range_const])
          (fun c hc _ ↦ by
            simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hc
            by_contra hcm; obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hcm
            have hmul := Ideal.mul_mem_left _ (↑u⁻¹ : S) hc
            rw [← mul_assoc, ← hu, Units.inv_mul, one_mul] at hmul; exact hx2 hmul)
      have : IsRegularLocalRing (Localization.AtPrime (RingHom.ker x₀')) :=
        IsRegularLocalRing.of_ringEquiv eLoc.symm.toRingEquiv
      have : Algebra.FormallySmooth E (Localization.AtPrime (RingHom.ker x₀')) :=
        Algebra.FormallySmooth.of_equiv eLoc.symm
      obtain ⟨y, hy⟩ := ih x₀' (by rw [← hdim',
          ← IsLocalRing.map_ringEquiv_maximalIdeal eLoc.toRingEquiv,
          Ideal.spanFinrank_map_eq_of_ringEquiv])
        (fun h0 ↦ hhx (Ideal.Quotient.eq_zero_iff_mem.mp h0 : h ∈ q))
      exact ⟨y.comp (Ideal.Quotient.mkₐ E q), hy⟩

/-- **Pop's Smooth Variety Specialization Theorem (local form)**: over a $p$-closed field $E$
($p$ prime), if $R$ is a finitely generated integral $E$-algebra with an $E$-rational point
$x_0 : R \to_E E$ such that $R_{\ker x_0}$ is a regular local ring and formally smooth over $E$,
then for every nonzero $h \in R$ there exists an $E$-rational point $x : R \to_E E$ with
$x(h) \ne 0$. -/
public theorem Field.IsPClosed.exists_algHom_ne_zero_of_formallySmooth_atPrime {p : ℕ}
    [Fact p.Prime] {E R : Type*} [Field E] (hE : Field.IsPClosed p E) [CommRing R] [IsDomain R]
    [Algebra E R] [Algebra.FiniteType E R] (x₀ : R →ₐ[E] E)
    [IsRegularLocalRing (Localization.AtPrime (RingHom.ker x₀))]
    [Algebra.FormallySmooth E (Localization.AtPrime (RingHom.ker x₀))]
    {h : R} (hh : h ≠ 0) : ∃ x : R →ₐ[E] E, x h ≠ 0 :=
  exists_algHom_ne_zero_of_formallySmooth_atPrime_aux hE _ x₀ rfl hh

/-- **Pop's Smooth Variety Specialization Theorem (global smooth form)**: over a $p$-closed field
$E$ ($p$ prime), if $R$ is a smooth integral $E$-algebra admitting an $E$-rational point
$x_0 : R \to_E E$, then for every nonzero $h \in R$ there exists an $E$-rational point
$x : R \to_E E$ with $x(h) \ne 0$. -/
public theorem Field.IsPClosed.exists_algHom_ne_zero_of_smooth {p : ℕ} [Fact p.Prime]
    {E R : Type*} [Field E] (hE : Field.IsPClosed p E) [CommRing R] [IsDomain R] [Algebra E R]
    [Algebra.Smooth E R] (x₀ : R →ₐ[E] E) {h : R} (hh : h ≠ 0) :
    ∃ x : R →ₐ[E] E, x h ≠ 0 := by
  have : Algebra.EssFiniteType E (Localization.AtPrime (RingHom.ker x₀)) := essFiniteType_atPrime x₀
  have : IsRegularLocalRing (Localization.AtPrime (RingHom.ker x₀)) :=
    TauCeti.IsRegularLocalRing.of_formallySmooth (R := E)
  exact hE.exists_algHom_ne_zero_of_formallySmooth_atPrime x₀ hh

end SmoothVarietySpecialization

section Witnesses

open scoped Polynomial Polynomial.Bivariate

/-- Example over $\mathbb{R}$ ($2$-closed): the smooth parabola
$\mathbb{R}[X_0, X_1] / (X_1 - X_0^2)$ with rational point $(0, 0)$ satisfies the hypotheses of
`Field.IsPClosed.exists_algHom_ne_zero_of_smooth` and admits an $\mathbb{R}$-point where
$X_0 \ne 0$. -/
theorem smoothVarietySpecialization_real_parabola_witness :
    let I : Ideal (MvPolynomial (Fin 2) ℝ) :=
      Ideal.span {MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2}
    let R := MvPolynomial (Fin 2) ℝ ⧸ I
    ∃ x : R →ₐ[ℝ] ℝ, x (Ideal.Quotient.mk I (MvPolynomial.X 0)) ≠ 0 := by
  intro I R
  let eBiv := Polynomial.Bivariate.equivMvPolynomial ℝ
  let φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℝ[X] :=
    ((Polynomial.aeval (R := ℝ[X]) (Polynomial.X ^ 2 : ℝ[X])).restrictScalars ℝ).comp
      eBiv.symm.toAlgHom
  have hker : RingHom.ker φ = I := by
    ext p; rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    have hev : φ p = (eBiv.symm p).eval (Polynomial.X ^ 2) := by
      change Polynomial.aeval (R := ℝ[X]) (Polynomial.X ^ 2) (eBiv.symm p) = _
      rw [Polynomial.aeval_def, Algebra.algebraMap_self]; rfl
    rw [hev, ← Polynomial.IsRoot.def, ← Polynomial.dvd_iff_isRoot]
    refine ⟨fun ⟨q, hq⟩ ↦ ⟨eBiv q, ?_⟩, fun ⟨q, hq⟩ ↦ ⟨eBiv.symm q, ?_⟩⟩
    · simpa [eBiv, Polynomial.Bivariate.equivMvPolynomial_C_X,
        Polynomial.Bivariate.equivMvPolynomial_X] using congr_arg eBiv hq
    · simpa [eBiv, Polynomial.Bivariate.equivMvPolynomial_symm_X_0,
        Polynomial.Bivariate.equivMvPolynomial_symm_X_1] using congr_arg eBiv.symm hq
  let e : R ≃ₐ[ℝ] ℝ[X] := (Ideal.quotientEquivAlgOfEq ℝ hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective fun p ↦ ⟨eBiv (Polynomial.C p), by simp [φ]⟩)
  have : IsDomain R :=
    (Ideal.Quotient.isDomain_iff_prime I).mpr (hker ▸ RingHom.ker_isPrime φ.toRingHom)
  have : Algebra.Smooth ℝ (MvPolynomial Unit ℝ) :=
    ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  have : Algebra.Smooth ℝ ℝ[X] := Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv ℝ Unit)
  have : Algebra.Smooth ℝ R := Algebra.Smooth.of_equiv e.symm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine Real.isPClosed_two.exists_algHom_ne_zero_of_smooth
    ((Polynomial.aeval (0 : ℝ)).comp e.toAlgHom) fun h0 ↦ Polynomial.X_ne_zero (R := ℝ) <| ?_
  have hX : e (Ideal.Quotient.mk I (MvPolynomial.X 0)) = Polynomial.X := by
    change φ (MvPolynomial.X 0) = Polynomial.X
    simp [φ, eBiv, Polynomial.Bivariate.equivMvPolynomial_symm_X_0]
  exact hX.symm.trans ((congr_arg e h0).trans (map_zero _))

/-- Sharpness witness over $\mathbb{R}$ ($2$-closed): the smoothness hypothesis at $x_0$ in
`Field.IsPClosed.exists_algHom_ne_zero_of_formallySmooth_atPrime` cannot be dropped. The ring
$R = \mathbb{R}[X_0, X_1]/(X_0^2 + X_1^2)$ is a finitely generated integral $\mathbb{R}$-algebra
with an $\mathbb{R}$-rational point $x_0 = (0, 0)$ and $X_0 \ne 0$ in $R$, yet every
$\mathbb{R}$-algebra homomorphism $x : R \to_{\mathbb{R}} \mathbb{R}$ vanishes on $X_0$. -/
theorem exists_algHom_ne_zero_not_drop_smooth :
    let I : Ideal (MvPolynomial (Fin 2) ℝ) :=
      Ideal.span {MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2}
    let R := MvPolynomial (Fin 2) ℝ ⧸ I
    IsDomain R ∧ Algebra.FiniteType ℝ R ∧ Nonempty (R →ₐ[ℝ] ℝ) ∧
      Ideal.Quotient.mk I (MvPolynomial.X 0) ≠ 0 ∧
      ∀ x : R →ₐ[ℝ] ℝ, x (Ideal.Quotient.mk I (MvPolynomial.X 0)) = 0 := by
  intro I R
  let eBiv := Polynomial.Bivariate.equivMvPolynomial ℝ
  let f : ℝ[X][Y] := Y ^ 2 + Polynomial.C (Polynomial.X ^ 2)
  have hf_eq : eBiv f = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 := by
    simp [f, eBiv, Polynomial.Bivariate.equivMvPolynomial_C_X,
      Polynomial.Bivariate.equivMvPolynomial_X, add_comm]
  have hf_monic : f.Monic := (Polynomial.monic_X_pow 2).add_of_left <|
    Polynomial.degree_C_le.trans_lt (by rw [Polynomial.degree_X_pow]; norm_num)
  have hf_deg : f.natDegree = 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; norm_num),
      Polynomial.natDegree_X_pow]
  have hf_irr : Irreducible f := by
    rw [hf_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
      Polynomial.roots_eq_zero_iff_not_isRoot hf_monic.ne_zero]
    intro r hr
    have hev : (r.eval 1) ^ 2 + 1 = 0 := by
      simpa [f, Polynomial.IsRoot] using congr_arg (Polynomial.eval (1 : ℝ)) hr
    nlinarith [sq_nonneg (r.eval 1)]
  have hI_prime : I.IsPrime :=
    have hp : Prime (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) :=
      hf_eq ▸ (MulEquiv.prime_iff eBiv.toRingEquiv).mpr
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp hf_irr)
    (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  refine ⟨(Ideal.Quotient.isDomain_iff_prime I).mpr hI_prime,
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℝ I) Ideal.Quotient.mk_surjective,
    ⟨Ideal.Quotient.liftₐ I (MvPolynomial.aeval (0 : Fin 2 → ℝ)) fun a ha ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp ha; simp⟩,
    fun h0 ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hmul : eBiv.symm q * f = Polynomial.C Polynomial.X := by
      simpa [eBiv, ← hf_eq, Polynomial.Bivariate.equivMvPolynomial_symm_X_0] using
        congr_arg eBiv.symm hq
    have hq0 : eBiv.symm q ≠ 0 := fun h ↦ by
      rw [h, zero_mul] at hmul; exact Polynomial.C_ne_zero.mpr Polynomial.X_ne_zero hmul.symm
    have hdeg := congr_arg Polynomial.natDegree hmul
    rw [Polynomial.natDegree_mul hq0 hf_monic.ne_zero, hf_deg, Polynomial.natDegree_C] at hdeg
    omega
  · have hsq : x (Ideal.Quotient.mk I (MvPolynomial.X 0)) ^ 2 +
        x (Ideal.Quotient.mk I (MvPolynomial.X 1)) ^ 2 = 0 := by
      simpa [map_add, map_pow] using congr_arg x (Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton_self _) : Ideal.Quotient.mk I
          (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) = 0)
    nlinarith [sq_nonneg (x (Ideal.Quotient.mk I (MvPolynomial.X 0))),
      sq_nonneg (x (Ideal.Quotient.mk I (MvPolynomial.X 1)))]

end Witnesses
