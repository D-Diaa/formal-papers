module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import PaperLib.NumberTheory.Cyclotomic.LiftingExponent
import PaperLib.NumberTheory.ExponentialEquation.CatalanFoundation.CyclotomicUnits
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield

/-!
# Real Cyclotomic Primary Units and Runge's Method

Algebraic-integer small-norm rigidity, generalized binomial denominator bounds, polynomial
remainder estimates for $q$-th roots, and $q$-primary unit infrastructure in maximal real
cyclotomic fields $\mathbb{Q}(\zeta_p)^+$, proved under standard Lean axioms.

## Main declarations

- `CatalanFoundation.eq_zero_of_norm_lt_one_all_embeddings`,
  `CatalanFoundation.eq_of_sub_norm_lt_one_all_embeddings`,
  `CatalanFoundation.eq_zero_of_scaled_norm_lt_one`,
  `CatalanFoundation.eq_of_scaled_sub_norm_lt_one`.
- `CatalanFoundation.genBinomRat`, `CatalanFoundation.genBinomRat_int_scale`,
  `CatalanFoundation.abs_genBinomRat_le`, `CatalanFoundation.binomTrunc`,
  `CatalanFoundation.norm_binomTrunc_pow_sub_le`, `CatalanFoundation.norm_sub_binomTrunc_le`.
- `CatalanFoundation.IsQPrimary`, `CatalanFoundation.qPrimaryUnitSubgroup`,
  `CatalanFoundation.real_unit_q_quotient_card`,
  `CatalanFoundation.not_dvd_finrank_realCyclotomicField_of_not_modEq`,
  `CatalanFoundation.isUnit_card_gal_realCyclotomicField_zmod`, `CatalanFoundation.realCatalanElem`.
- `CatalanFoundation.runge_eq_trunc_of_pow_eq`,
  `CatalanFoundation.runge_eq_trunc_of_scaled_integral`.
-/

public section

namespace CatalanFoundation

open NumberField Polynomial IsCyclotomicExtension.Rat

/-! ### 1. Algebraic-Integer Small-Norm Principles -/

section SmallNorm
/-- If every complex embedding of $\alpha \in \mathcal{O}_K$ has modulus strictly less than $1$,
then $\alpha = 0$. -/
theorem eq_zero_of_norm_lt_one_all_embeddings {K : Type*} [Field K] [NumberField K]
    {α : 𝓞 K} (h : ∀ φ : K →+* ℂ, ‖φ (α : K)‖ < 1) : α = 0 := by
  by_contra hα
  have hαK : (α : K) ≠ 0 := fun h0 ↦ hα (NumberField.RingOfIntegers.coe_injective h0)
  have hnormQ : Algebra.norm ℚ (α : K) ≠ 0 := by rwa [ne_eq, Algebra.norm_eq_zero_iff]
  have hnormZ_eq : (Algebra.norm ℤ α : ℚ) = Algebra.norm ℚ (α : K) := by
    simpa using Algebra.coe_norm_int (K := K) α
  have hnormZ : Algebra.norm ℤ α ≠ 0 := fun h0 ↦ hnormQ (by rw [← hnormZ_eq, h0, Int.cast_zero])
  have hprod : ((Algebra.norm ℤ α : ℤ) : ℂ) = ∏ σ : K →ₐ[ℚ] ℂ, σ (α : K) := by
    have h1 := Algebra.norm_eq_prod_embeddings (K := ℚ) (L := K) (E := ℂ) (α : K)
    rw [← hnormZ_eq] at h1; simpa using h1
  have hne : (Finset.univ : Finset (K →ₐ[ℚ] ℂ)).Nonempty := by
    obtain ⟨φ⟩ := Fintype.card_pos_iff.mp (by
      rw [NumberField.Embeddings.card K ℂ]; exact Module.finrank_pos : 0 < Fintype.card (K →+* ℂ))
    exact ⟨φ.toRatAlgHom, Finset.mem_univ _⟩
  have hlt : ‖((Algebra.norm ℤ α : ℤ) : ℂ)‖ < 1 := by
    rw [hprod, norm_prod]; obtain ⟨σ₀, hσ₀⟩ := hne; classical
    rw [← Finset.mul_prod_erase _ _ hσ₀]
    have h1 : ‖σ₀ (α : K)‖ < 1 := h (AlgHom.toRingHom σ₀)
    have h2 : ∏ σ ∈ Finset.univ.erase σ₀, ‖σ (α : K)‖ ≤ 1 := by
      induction (Finset.univ.erase σ₀) using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih =>
        rw [Finset.prod_cons]; have ha1 : ‖a (α : K)‖ < 1 := h (AlgHom.toRingHom a)
        nlinarith [norm_nonneg (a (α : K)),
          Finset.prod_nonneg (s := s) fun σ _ ↦ norm_nonneg (σ (α : K))]
    nlinarith [norm_nonneg (σ₀ (α : K))]
  linarith [show (1 : ℝ) ≤ ‖((Algebra.norm ℤ α : ℤ) : ℂ)‖ by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hnormZ]

/-- If $\alpha, \beta \in \mathcal{O}_K$ satisfy $|\varphi(\alpha) - \varphi(\beta)| < 1$
for every embedding $\varphi : K \to \mathbb{C}$, then $\alpha = \beta$. -/
theorem eq_of_sub_norm_lt_one_all_embeddings {K : Type*} [Field K] [NumberField K]
    {α β : 𝓞 K} (h : ∀ φ : K →+* ℂ, ‖φ (α : K) - φ (β : K)‖ < 1) : α = β :=
  sub_eq_zero.mp <| eq_zero_of_norm_lt_one_all_embeddings fun φ ↦ by simpa [map_sub] using h φ

/-- If $D \in \mathbb{N}_{>0}$ clears the denominator of $x \in K$ (i.e., $D \cdot x$ is integral
over $\mathbb{Z}$) and $|\varphi(x)| < 1 / D$ for all $\varphi : K \to \mathbb{C}$, then $x = 0$. -/
theorem eq_zero_of_scaled_norm_lt_one {K : Type*} [Field K] [NumberField K]
    {D : ℕ} (hD : 0 < D) {x : K} (hx : IsIntegral ℤ (D • x))
    (h : ∀ φ : K →+* ℂ, ‖φ x‖ < (1 : ℝ) / D) : x = 0 := by
  let α : 𝓞 K := ⟨D • x, hx⟩
  have hα : α = 0 := eq_zero_of_norm_lt_one_all_embeddings fun φ ↦ by
    have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hcoe : φ (α : K) = (D : ℂ) * φ x := by
      change φ (D • x) = (D : ℂ) * φ x; rw [nsmul_eq_mul, map_mul, map_natCast]
    rw [hcoe, norm_mul, Complex.norm_natCast]
    exact lt_of_lt_of_eq (mul_lt_mul_of_pos_left (h φ) hDpos) (mul_one_div_cancel hDpos.ne')
  have h0 : D • x = 0 := congrArg Subtype.val hα
  rw [nsmul_eq_mul] at h0; exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hD.ne')

/-- Scaled Runge uniqueness: if $D \cdot (x - y)$ is integral over $\mathbb{Z}$ for $D > 0$ and
$|\varphi(x) - \varphi(y)| < 1 / D$ for every complex embedding $\varphi$, then $x = y$. -/
theorem eq_of_scaled_sub_norm_lt_one {K : Type*} [Field K] [NumberField K]
    {D : ℕ} (hD : 0 < D) {x y : K} (hxy : IsIntegral ℤ (D • (x - y)))
    (h : ∀ φ : K →+* ℂ, ‖φ x - φ y‖ < (1 : ℝ) / D) : x = y :=
  sub_eq_zero.mp <| eq_zero_of_scaled_norm_lt_one hD hxy fun φ ↦ by simpa [map_sub] using h φ
end SmallNorm

/-! ### 2. Generalized Binomial Coefficients and $q$-adic Denominator Bounds -/

section GenBinom
/-- Generalized rational binomial coefficient
$\binom{r}{k} = \frac{1}{k!}\prod_{i=0}^{k-1}(r - i)$. -/
def genBinomRat (r : ℚ) (k : ℕ) : ℚ :=
  (∏ i ∈ Finset.range k, (r - (i : ℚ))) / (k.factorial : ℚ)

/-- Defining formula for `genBinomRat`. -/
theorem genBinomRat_def (r : ℚ) (k : ℕ) :
    genBinomRat r k = (∏ i ∈ Finset.range k, (r - (i : ℚ))) / (k.factorial : ℚ) := by rfl

@[simp] theorem genBinomRat_zero (r : ℚ) : genBinomRat r 0 = 1 := by simp [genBinomRat]

@[simp] theorem genBinomRat_one (r : ℚ) : genBinomRat r 1 = r := by simp [genBinomRat]

/-- Recurrence relation for generalized binomial coefficients. -/
theorem genBinomRat_succ (r : ℚ) (k : ℕ) :
    genBinomRat r (k + 1) = genBinomRat r k * (r - (k : ℚ)) / ((k + 1 : ℕ) : ℚ) := by
  simp only [genBinomRat, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]; ring

private lemma prime_pow_padicValNat_factorial_dvd_ap_prod {r q : ℕ} (hr : r.Prime)
    (hrq : ¬ r ∣ q) (a : ℤ) (k : ℕ) :
    (r : ℤ) ^ padicValNat r k.factorial ∣ ∏ i ∈ Finset.range k, (a - (i : ℤ) * q) := by
  set m := padicValNat r k.factorial; have hrm_pos : 0 < r ^ m := pow_pos hr.pos m
  have : NeZero (r ^ m) := ⟨hrm_pos.ne'⟩
  have hcop : Nat.Coprime q (r ^ m) := ((hr.coprime_iff_not_dvd.mpr hrq).symm).pow_right m
  let u : ZMod (r ^ m) := ((ZMod.unitOfCoprime q hcop)⁻¹ : (ZMod (r ^ m))ˣ)
  have huq : u * (q : ZMod (r ^ m)) = 1 := by
    change (((ZMod.unitOfCoprime q hcop)⁻¹ * ZMod.unitOfCoprime q hcop : (ZMod (r ^ m))ˣ) :
      ZMod (r ^ m)) = 1; simp
  let b : ℕ := ((a : ZMod (r ^ m)) * u).val + k * r ^ m
  have hkb : k ≤ b := le_trans (Nat.le_mul_of_pos_right k hrm_pos) (Nat.le_add_left _ _)
  have hcast : ((∏ i ∈ Finset.range k, (a - (i : ℤ) * q) : ℤ) : ZMod (r ^ m)) =
      ((b.descFactorial k : ℕ) : ZMod (r ^ m)) * (q : ZMod (r ^ m)) ^ k := by
    rw [Nat.descFactorial_eq_prod_range, Int.cast_prod, Nat.cast_prod,
      show (q : ZMod (r ^ m)) ^ k = ∏ _i ∈ Finset.range k, (q : ZMod (r ^ m)) by simp,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    push_cast [Nat.cast_sub (le_trans (Finset.mem_range.mp hi).le hkb)]
    rw [show (b : ZMod (r ^ m)) = (a : ZMod (r ^ m)) * u by simp [b], sub_mul, mul_assoc, huq,
      mul_one]
  have hrm_dvd : r ^ m ∣ k.factorial := by
    rw [← Nat.ordProj_eq_pow_padicValNat hr]; exact Nat.ordProj_dvd k.factorial r
  have hzero : ((∏ i ∈ Finset.range k, (a - (i : ℤ) * q) : ℤ) : ZMod (r ^ m)) = 0 := by
    rw [hcast, (ZMod.natCast_eq_zero_iff _ _).mpr
      (dvd_trans hrm_dvd (Nat.factorial_dvd_descFactorial b k)), zero_mul]
  simpa [Int.cast_pow, Int.cast_natCast] using
    (ZMod.intCast_zmod_eq_zero_iff_dvd (∏ i ∈ Finset.range k, (a - (i : ℤ) * q)) (r ^ m)).mp hzero

/-- **$q$-adic denominator bound for generalized binomial coefficients**: for $a \in \mathbb{Z}$,
prime $q$, and $k \in \mathbb{N}$, $q^{k + v_q(k!)} \binom{a/q}{k}$ is an integer. -/
theorem genBinomRat_int_scale {q : ℕ} (hq : q.Prime) (a : ℤ) (k : ℕ) :
    ∃ m : ℤ,
      (q : ℚ) ^ (k + padicValNat q k.factorial) * genBinomRat ((a : ℚ) / q) k = (m : ℚ) := by
  set P : ℤ := ∏ i ∈ Finset.range k, (a - (i : ℤ) * q)
  have hP_cast : (q : ℚ) ^ k * ∏ i ∈ Finset.range k, ((a : ℚ) / q - (i : ℚ)) = (P : ℚ) := by
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    rw [show (q : ℚ) ^ k = ∏ _i ∈ Finset.range k, (q : ℚ) by simp, ← Finset.prod_mul_distrib]
    push_cast [P]; exact Finset.prod_congr rfl fun _ _ ↦ by field_simp [hq0]
  have hord_dvd : ordCompl[q] k.factorial ∣ P.natAbs := by
    refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun r e hr hre ↦ ?_
    by_cases he : e = 0
    · simp [he]
    · have hr_ne_q : r ≠ q := fun h ↦ by
        subst h; exact Nat.not_dvd_ordCompl hq (Nat.factorial_ne_zero k)
          (dvd_trans (dvd_pow_self r he) hre)
      have hle_pow := Nat.ordProj_le_ordProj_of_dvd (Nat.factorial_ne_zero k)
        (dvd_trans hre (Nat.ordCompl_dvd k.factorial q)) r
      rw [Nat.ordProj_pow, Nat.ordProj_self hr, Nat.ordProj_eq_pow_padicValNat hr] at hle_pow
      have hrq : ¬ r ∣ q := fun h ↦ hr_ne_q ((Nat.prime_dvd_prime_iff_eq hr hq).mp h)
      exact dvd_trans (Nat.pow_dvd_pow r ((Nat.pow_le_pow_iff_right hr.one_lt).mp hle_pow))
        (Int.natCast_dvd.mp (by simpa using prime_pow_padicValNat_factorial_dvd_ap_prod hr hrq a k))
  have hfac_dvd : (k.factorial : ℤ) ∣ (q : ℤ) ^ padicValNat q k.factorial * P := by
    have hsplit : k.factorial = q ^ padicValNat q k.factorial * ordCompl[q] k.factorial := by
      rw [← Nat.ordProj_eq_pow_padicValNat hq, Nat.ordProj_mul_ordCompl_eq_self]
    conv_lhs => rw [hsplit]
    rw [Nat.cast_mul, Nat.cast_pow]; exact mul_dvd_mul_left _ (Int.natCast_dvd.mpr hord_dvd)
  obtain ⟨m, hm⟩ := hfac_dvd; refine ⟨m, ?_⟩
  rw [genBinomRat_def, pow_add, mul_comm ((q : ℚ) ^ k), mul_assoc, mul_div_assoc', hP_cast,
    ← mul_div_assoc, show (q : ℚ) ^ padicValNat q k.factorial * (P : ℚ) = (k.factorial : ℚ) * m by
      exact_mod_cast hm, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

/-- Uniform denominator clearing for all $k \le N$. -/
theorem genBinomRat_int_scale_of_le {q : ℕ} (hq : q.Prime) (a : ℤ) {k N : ℕ} (hk : k ≤ N) :
    ∃ m : ℤ,
      (q : ℚ) ^ (N + padicValNat q N.factorial) * genBinomRat ((a : ℚ) / q) k = (m : ℚ) := by
  obtain ⟨m₀, hm₀⟩ := genBinomRat_int_scale hq a k
  have hle_pow := Nat.ordProj_le_ordProj_of_dvd (Nat.factorial_ne_zero N)
    (Nat.factorial_dvd_factorial hk) q
  rw [Nat.ordProj_eq_pow_padicValNat hq, Nat.ordProj_eq_pow_padicValNat hq] at hle_pow
  have hval_le : padicValNat q k.factorial ≤ padicValNat q N.factorial :=
    (Nat.pow_le_pow_iff_right hq.one_lt).mp hle_pow
  refine ⟨(q : ℤ) ^ (N + padicValNat q N.factorial - (k + padicValNat q k.factorial)) * m₀, ?_⟩
  conv_lhs => rw [show N + padicValNat q N.factorial = (N + padicValNat q N.factorial -
    (k + padicValNat q k.factorial)) + (k + padicValNat q k.factorial) by omega,
    pow_add, mul_assoc, hm₀]
  push_cast; ring

/-- Sharper bound for $k \ge 1$ and $0 \le r \le 1$: $\left|\binom{r}{k}\right| \le r$. -/
theorem abs_genBinomRat_le_self {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    |genBinomRat r k| ≤ r := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rw [genBinomRat_one, abs_of_nonneg hr0]
    | succ m =>
      have hkpos : (0 : ℚ) < ((m + 2 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      rw [genBinomRat_succ, abs_div, abs_mul, abs_of_pos hkpos]
      have hstep : |r - ((m + 1 : ℕ) : ℚ)| ≤ ((m + 2 : ℕ) : ℚ) :=
        abs_le.mpr (by push_cast; constructor <;> linarith)
      exact le_trans (div_le_div_of_nonneg_right
        (mul_le_mul (ih (Nat.succ_pos m)) hstep (abs_nonneg _) hr0) hkpos.le)
        (by field_simp [hkpos.ne']; exact le_rfl)

/-- For $0 \le r \le 1$, every generalized binomial coefficient satisfies
$\left|\binom{r}{k}\right| \le 1$. -/
theorem abs_genBinomRat_le {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (k : ℕ) :
    |genBinomRat r k| ≤ 1 := by
  cases k with
  | zero => simp
  | succ k => exact le_trans (abs_genBinomRat_le_self hr0 hr1 (Nat.succ_pos k)) hr1
end GenBinom

/-! ### 3. Truncated Binomial Series and Analytic Remainder Bounds -/

section AnalyticRemainder
/-- Truncated binomial series $\sum_{k=0}^{N} \binom{1/q}{k} (-z)^k$ over any
$\mathbb{Q}$-algebra. -/
def binomTrunc (q N : ℕ) {R : Type*} [Ring R] [Algebra ℚ R] (z : R) : R :=
  ∑ k ∈ Finset.range (N + 1), algebraMap ℚ R (genBinomRat (1 / (q : ℚ)) k) * (-z) ^ k

/-- Defining formula for `binomTrunc`. -/
theorem binomTrunc_def (q N : ℕ) {R : Type*} [Ring R] [Algebra ℚ R] (z : R) :
    binomTrunc q N z =
      ∑ k ∈ Finset.range (N + 1), algebraMap ℚ R (genBinomRat (1 / (q : ℚ)) k) * (-z) ^ k := by
  rfl

@[simp] theorem binomTrunc_zero_deg (q : ℕ) {R : Type*} [Ring R] [Algebra ℚ R] (z : R) :
    binomTrunc q 0 z = 1 := by simp [binomTrunc]

/-- Ring homomorphisms commute with `binomTrunc`. -/
theorem map_binomTrunc {R S : Type*} [Ring R] [Algebra ℚ R] [Ring S] [Algebra ℚ S]
    (φ : R →+* S) (q N : ℕ) (z : R) : φ (binomTrunc q N z) = binomTrunc q N (φ z) := by
  simp only [binomTrunc, map_sum, map_mul, map_pow, map_neg]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrat : φ (algebraMap ℚ R (genBinomRat (1 / (q : ℚ)) k)) =
      algebraMap ℚ S (genBinomRat (1 / (q : ℚ)) k) :=
    congrFun (congrArg DFunLike.coe (RingHom.ext_rat (φ.comp (algebraMap ℚ R)) (algebraMap ℚ S))) _
  rw [hrat]

private def binomCoeff (q k : ℕ) : ℚ := (-1 : ℚ) ^ k * genBinomRat (1 / (q : ℚ)) k

private lemma binomCoeff_zero (q : ℕ) : binomCoeff q 0 = 1 := by simp [binomCoeff]

private lemma binomCoeff_succ (q k : ℕ) :
    ((k + 1 : ℕ) : ℚ) * binomCoeff q (k + 1) = ((k : ℚ) - 1 / (q : ℚ)) * binomCoeff q k := by
  simp only [binomCoeff, genBinomRat_succ, pow_succ]
  have hk0 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  field_simp [hk0]; ring

private noncomputable def binomTruncPoly (q N : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (N + 1), C (binomCoeff q k) * X ^ k

private lemma binomTruncPoly_coeff (q N k : ℕ) :
    (binomTruncPoly q N).coeff k = if k ≤ N then binomCoeff q k else 0 := by
  rw [show (binomTruncPoly q N).coeff k =
      ∑ b ∈ Finset.range (N + 1), (C (binomCoeff q b) * X ^ b).coeff k by simp [binomTruncPoly]]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hk : k ≤ N
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [Ne.symm hbk]
    · intro hkmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hkmem
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
    exact Finset.sum_eq_zero fun b hb ↦ by
      simp [show k ≠ b by have := Finset.mem_range.mp hb; omega]

private lemma coeff_X_mul_derivative (f : Polynomial ℚ) (m : ℕ) :
    (X * derivative f).coeff m = f.coeff m * (m : ℚ) := by
  cases m with | zero => simp | succ n => simp [coeff_derivative]

private lemma binomTruncPoly_ode (q N : ℕ) :
    (1 - X) * derivative (binomTruncPoly q N) + C (1 / (q : ℚ)) * binomTruncPoly q N =
      C (-((N + 1 : ℕ) : ℚ) * binomCoeff q (N + 1)) * X ^ N := by
  ext m
  rw [coeff_add, sub_mul, one_mul, coeff_sub, coeff_derivative, coeff_X_mul_derivative,
    coeff_C_mul, coeff_C_mul, coeff_X_pow, binomTruncPoly_coeff, binomTruncPoly_coeff]
  split_ifs with h1 h2 h3
  all_goals try omega
  · have h := binomCoeff_succ q m; push_cast at h ⊢; linarith
  · have hmN : m = N := by omega
    subst hmN; have h := binomCoeff_succ q m; push_cast at h ⊢; linarith
  · ring

private lemma coeff_binomTruncPoly_pow_sub_eq_zero {q : ℕ} (hq : 1 ≤ q) (N : ℕ) {m : ℕ}
    (hm : m ≤ N) : ((binomTruncPoly q N) ^ q - (1 - X)).coeff m = 0 := by
  set P := binomTruncPoly q N; set R := P ^ q - (1 - X)
  have hR_ode : (1 - X) * derivative R + R =
      C ((q : ℚ) * (-((N + 1 : ℕ) : ℚ) * binomCoeff q (N + 1))) * P ^ (q - 1) * X ^ N := by
    have hdR : derivative R = C (q : ℚ) * P ^ (q - 1) * derivative P + 1 := by
      simp only [R, derivative_sub, derivative_pow, derivative_one, derivative_X]; ring
    have hPpow : P ^ (q - 1) * P = P ^ q := by rw [← pow_succ, Nat.sub_add_cancel hq]
    have hqC : C (q : ℚ) * C (1 / (q : ℚ)) = 1 := by
      rw [← map_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), map_one]
    have hstep1 : (1 - X) * derivative R + R =
        C (q : ℚ) * P ^ (q - 1) * ((1 - X) * derivative P + C (1 / (q : ℚ)) * P) := by
      calc (1 - X) * derivative R + R
          = C (q : ℚ) * P ^ (q - 1) * ((1 - X) * derivative P) + P ^ q := by
            rw [hdR]; simp only [R]; ring
        _ = C (q : ℚ) * P ^ (q - 1) * ((1 - X) * derivative P) +
              (C (q : ℚ) * C (1 / (q : ℚ))) * (P ^ (q - 1) * P) := by rw [hqC, one_mul, hPpow]
        _ = _ := by ring
    rw [hstep1, binomTruncPoly_ode q N]; simp only [map_mul, map_neg]; ring
  have hR0 : R.coeff 0 = 0 := by
    have hP0 : P.eval 0 = 1 := by
      rw [← coeff_zero_eq_eval_zero, binomTruncPoly_coeff,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_le N) h), binomCoeff_zero]
    rw [coeff_zero_eq_eval_zero]
    simp only [R, eval_sub, eval_pow, eval_one, eval_X, hP0, one_pow, sub_zero, sub_self]
  induction m with
  | zero => exact hR0
  | succ k ih =>
    have hcoeff := congrArg (fun f : Polynomial ℚ ↦ f.coeff k) hR_ode
    rw [coeff_mul_X_pow', ite_eq_right_iff.mpr (fun h ↦ by omega), coeff_add, sub_mul, one_mul,
      coeff_sub, coeff_derivative, coeff_X_mul_derivative, ih (by omega), zero_mul, sub_zero,
      add_zero] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_right (by exact_mod_cast Nat.succ_ne_zero k)

private def polyL1Norm (f : Polynomial ℚ) (r : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)| * r ^ i

private lemma polyL1Norm_eq_sum_of_le {f : Polynomial ℚ} {M : ℕ} (hM : f.natDegree ≤ M) (r : ℝ) :
    polyL1Norm f r = ∑ i ∈ Finset.range (M + 1), |(f.coeff i : ℝ)| * r ^ i :=
  Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hM)) fun i _ hi ↦ by
    have hgt : f.natDegree < i := by have := Finset.mem_range.not.mp hi; omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

private lemma polyL1Norm_add_le (f g : Polynomial ℚ) {r : ℝ} (hr : 0 ≤ r) :
    polyL1Norm (f + g) r ≤ polyL1Norm f r + polyL1Norm g r := by
  rw [polyL1Norm_eq_sum_of_le (natDegree_add_le f g), polyL1Norm_eq_sum_of_le (le_max_left _ _),
    polyL1Norm_eq_sum_of_le (le_max_right _ _), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [coeff_add, Rat.cast_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hr i)

private lemma polyL1Norm_C_mul_X_pow_mul (a : ℚ) (k : ℕ) (g : Polynomial ℚ) (r : ℝ) :
    polyL1Norm (C a * X ^ k * g) r ≤ |(a : ℝ)| * r ^ k * polyL1Norm g r := by
  have hdeg : (C a * X ^ k * g).natDegree ≤ k + g.natDegree :=
    le_trans natDegree_mul_le (Nat.add_le_add_right (natDegree_C_mul_X_pow_le a k) _)
  rw [polyL1Norm_eq_sum_of_le hdeg, polyL1Norm, Finset.mul_sum]; refine le_of_eq ?_
  have hrewrite : ∑ i ∈ Finset.range (k + g.natDegree + 1),
      |((C a * X ^ k * g).coeff i : ℝ)| * r ^ i =
      ∑ i ∈ Finset.range (k + g.natDegree + 1),
        if k ≤ i then |(a : ℝ)| * r ^ k * (|(g.coeff (i - k) : ℝ)| * r ^ (i - k)) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, coeff_C_mul, mul_comm (X ^ k), coeff_mul_X_pow']
    split_ifs with hki
    · rw [Rat.cast_mul, abs_mul, show r ^ i = r ^ k * r ^ (i - k) by
        rw [← pow_add, Nat.add_sub_of_le hki]]; ring
    · simp
  rw [hrewrite, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  exact Finset.sum_bij (fun i _ ↦ i - k)
    (fun i hi ↦ Finset.mem_range.mpr (by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have := (Finset.mem_filter.mp hi).2; omega))
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      have := (Finset.mem_filter.mp hi₁).2; have := (Finset.mem_filter.mp hi₂).2; omega)
    (fun j hj ↦ ⟨j + k, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), Nat.le_add_left k j⟩,
      Nat.add_sub_cancel j k⟩) (fun _ _ ↦ rfl)

private lemma geom_half_sum_le_two (N : ℕ) : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1), show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]

private lemma abs_genBinomRat_inv_real_le {q k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) :
    |(genBinomRat (1 / (q : ℚ)) k : ℝ)| ≤ 1 / (q : ℝ) := by
  have hq0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
  have hq1 : 1 / (q : ℚ) ≤ 1 := by rw [div_le_one (Nat.cast_pos.mpr hq)]; exact_mod_cast hq
  have hR : ((|genBinomRat (1 / (q : ℚ)) k| : ℚ) : ℝ) ≤ ((1 / (q : ℚ) : ℚ) : ℝ) := by
    exact_mod_cast abs_genBinomRat_le_self hq0 hq1 hk
  simpa using hR

private lemma polyL1Norm_binomTruncPoly_pow_le {q : ℕ} (hq : 1 ≤ q) (N n : ℕ) :
    polyL1Norm ((binomTruncPoly q N) ^ n) (1 / 2) ≤ (1 + 1 / (q : ℝ)) ^ n := by
  have hmul : ∀ g : Polynomial ℚ,
      polyL1Norm (binomTruncPoly q N * g) (1 / 2) ≤ (1 + 1 / (q : ℝ)) * polyL1Norm g (1 / 2) :=
        fun g ↦ by
    have hsum_le : ∀ (s : Finset ℕ) (F : ℕ → Polynomial ℚ),
        polyL1Norm (∑ k ∈ s, F k) (1 / 2) ≤ ∑ k ∈ s, polyL1Norm (F k) (1 / 2) := fun s F ↦ by
      induction s using Finset.cons_induction with
      | empty => simp [polyL1Norm]
      | cons a s _ ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact le_trans (polyL1Norm_add_le _ _ (by norm_num)) (by gcongr)
    have hcoeff_sum : ∑ k ∈ Finset.range (N + 1), |(binomCoeff q k : ℝ)| * (1 / 2 : ℝ) ^ k ≤
        1 + 1 / (q : ℝ) := by
      rw [Finset.sum_range_succ', binomCoeff_zero, Rat.cast_one, abs_one, pow_zero, mul_one,
        add_comm]; gcongr
      have h1 : ∑ k ∈ Finset.range N, |(binomCoeff q (k + 1) : ℝ)| * (1 / 2 : ℝ) ^ (k + 1) ≤
          (1 / (q : ℝ)) * ((1 / 2 : ℝ) * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k) := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [pow_succ']; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        simpa [binomCoeff] using abs_genBinomRat_inv_real_le hq (Nat.succ_pos k)
      exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (geom_half_sum_le_two N) (by norm_num)) (by positivity))
        (by ring_nf; exact le_rfl))
    have h1 := le_trans (show binomTruncPoly q N * g =
        ∑ k ∈ Finset.range (N + 1), C (binomCoeff q k) * X ^ k * g by
          rw [binomTruncPoly, Finset.sum_mul] ▸ hsum_le _ _)
      (Finset.sum_le_sum fun k _ ↦ polyL1Norm_C_mul_X_pow_mul _ _ _ (1 / 2))
    rw [← Finset.sum_mul] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right hcoeff_sum
      (Finset.sum_nonneg fun _ _ ↦ by positivity))
  induction n with
  | zero => simp [polyL1Norm]
  | succ n ih =>
    rw [pow_succ',
      pow_succ']; exact le_trans (hmul _) (mul_le_mul_of_nonneg_left ih (by positivity))

private lemma binomTruncPoly_aeval_eq_binomTrunc (q N : ℕ) (z : ℂ) :
    Polynomial.aeval z (binomTruncPoly q N) = binomTrunc q N z := by
  simp only [binomTruncPoly, binomTrunc, map_sum, map_mul, map_pow, aeval_C, aeval_X]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [binomCoeff, map_mul, map_pow, map_neg, map_one,
    show (-1 : ℂ) ^ k * algebraMap ℚ ℂ (genBinomRat (1 / (q : ℚ)) k) * z ^ k =
      algebraMap ℚ ℂ (genBinomRat (1 / (q : ℚ)) k) * ((-1 : ℂ) ^ k * z ^ k) by ring,
    ← mul_pow, neg_one_mul]

/-- Polynomial remainder bound: for $q \ge 1$ and $|z| \le 1/2$,
$|P_N(z)^q - (1 - z)| \le 3 (2 |z|)^{N + 1}$. -/
theorem norm_binomTrunc_pow_sub_le {q : ℕ} (hq : 1 ≤ q) (N : ℕ) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 2) : ‖binomTrunc q N z ^ q - (1 - z)‖ ≤ 3 * (2 * ‖z‖) ^ (N + 1) := by
  cases N with
  | zero =>
    simp only [binomTrunc_zero_deg, one_pow, sub_sub_cancel, zero_add, pow_one]
    linarith [norm_nonneg z]
  | succ n =>
    set N := n + 1; set P := binomTruncPoly q N; set R := P ^ q - (1 - X)
    rw [show binomTrunc q N z ^ q - (1 - z) = Polynomial.aeval z R by
      simp [R, P, binomTruncPoly_aeval_eq_binomTrunc], Polynomial.aeval_eq_sum_range]
    have htri : ‖∑ i ∈ Finset.range (R.natDegree + 1), R.coeff i • z ^ i‖ ≤
        ∑ i ∈ Finset.range (R.natDegree + 1), |(R.coeff i : ℝ)| * ‖z‖ ^ i :=
      le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ ↦ by
        rw [Algebra.smul_def, eq_ratCast, norm_mul, norm_pow, Complex.norm_ratCast])
    have hstep : ∑ i ∈ Finset.range (R.natDegree + 1), |(R.coeff i : ℝ)| * ‖z‖ ^ i ≤
        (2 * ‖z‖) ^ (N + 1) *
          ∑ i ∈ Finset.range (R.natDegree + 1), |((P ^ q).coeff i : ℝ)| * (1 / 2 : ℝ) ^ i := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i ≤ N
      · rw [coeff_binomTruncPoly_pow_sub_eq_zero hq N hi]
        simp only [Rat.cast_zero, abs_zero, zero_mul]; positivity
      · rw [show R.coeff i = (P ^ q).coeff i by
          simp only [R, coeff_sub, coeff_one, coeff_X,
            show i ≠ 0 by omega, show 1 ≠ i by omega, ↓reduceIte, sub_zero]]
        have hpow : ‖z‖ ^ i ≤ (2 * ‖z‖) ^ (N + 1) * (1 / 2 : ℝ) ^ i := by
          have hexp : i = (N + 1) + (i - (N + 1)) := by omega
          have h1 : ‖z‖ ^ i ≤ ‖z‖ ^ (N + 1) * (1 / 2 : ℝ) ^ (i - (N + 1)) := by
            conv_lhs => rw [hexp, pow_add]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz _) (by positivity)
          have h2 : (2 * ‖z‖) ^ (N + 1) * (1 / 2 : ℝ) ^ i =
              ‖z‖ ^ (N + 1) * (1 / 2 : ℝ) ^ (i - (N + 1)) := by
            rw [show (1 / 2 : ℝ) ^ i = (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ (i - (N + 1)) by
              rw [← pow_add, ← hexp], ← mul_assoc, ← mul_pow,
              show 2 * ‖z‖ * (1 / 2 : ℝ) = ‖z‖ by ring]
          linarith
        exact le_of_le_of_eq (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)) (by ring)
    have hsum_le : ∑ i ∈ Finset.range (R.natDegree + 1), |((P ^ q).coeff i : ℝ)| * (1 / 2 : ℝ) ^ i ≤
        polyL1Norm (P ^ q) (1 / 2) := by
      rw [polyL1Norm_eq_sum_of_le (le_max_right R.natDegree (P ^ q).natDegree)]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_succ (le_max_left _ _))) fun _ _ _ ↦ by positivity
    have hpow_bound : polyL1Norm (P ^ q) (1 / 2) ≤ 3 :=
      le_trans (polyL1Norm_binomTruncPoly_pow_le hq N q) <|
        le_trans (pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp (1 / (q : ℝ))] :
            1 + 1 / (q : ℝ) ≤ Real.exp (1 / (q : ℝ))) q) <| by
          rw [← Real.exp_nat_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega))]
          linarith [Real.exp_one_lt_d9]
    have hfin := mul_le_mul_of_nonneg_left (le_trans hsum_le hpow_bound)
      (by positivity : (0 : ℝ) ≤ (2 * ‖z‖) ^ (N + 1))
    linarith [le_trans htri hstep]

private lemma norm_binomTrunc_sub_one_le {q : ℕ} (hq : 1 ≤ q) (N : ℕ) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 2) : ‖binomTrunc q N z - 1‖ ≤ (2 / (q : ℝ)) * ‖z‖ := by
  rw [binomTrunc_def, Finset.sum_range_succ']
  simp only [genBinomRat_zero, map_one, pow_zero, mul_one, add_sub_cancel_right]
  have h1 : ‖∑ k ∈ Finset.range N, (genBinomRat (1 / (q : ℚ)) (k + 1) : ℂ) * (-z) ^ (k + 1)‖ ≤
      (1 / (q : ℝ)) * ‖z‖ * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k := by
    rw [Finset.mul_sum]; refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_ratCast, pow_succ']
    have hc := abs_genBinomRat_inv_real_le hq (Nat.succ_pos k)
    have hzpow := pow_le_pow_left₀ (norm_nonneg z) hz k
    calc |(genBinomRat (1 / (q : ℚ)) (k + 1) : ℝ)| * (‖z‖ * ‖z‖ ^ k)
        ≤ (1 / (q : ℝ)) * (‖z‖ * (1 / 2 : ℝ) ^ k) := by gcongr
      _ = (1 / (q : ℝ)) * ‖z‖ * (1 / 2 : ℝ) ^ k := by ring
  exact le_trans h1 (le_of_le_of_eq (mul_le_mul_of_nonneg_left (geom_half_sum_le_two N)
    (by positivity)) (by ring))

private lemma norm_pow_mul_pow_sub_one_le {u v : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : ‖u - 1‖ ≤ δ) (hv : ‖v - 1‖ ≤ δ) (a b : ℕ) :
    ‖u ^ a * v ^ b - 1‖ ≤ (1 + δ) ^ (a + b) - 1 := by
  have hle : ∀ x : ℂ, ‖x - 1‖ ≤ δ → ‖x‖ ≤ 1 + δ := fun x hx ↦ by
    have := norm_add_le (x - 1) 1; simp only [sub_add_cancel, norm_one] at this; linarith
  have hpow : ∀ (x : ℂ) (m : ℕ), ‖x - 1‖ ≤ δ → ‖x ^ m - 1‖ ≤ (1 + δ) ^ m - 1 := fun x m hx ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show x ^ (m + 1) - 1 = (x - 1) * x ^ m + (x ^ m - 1) by ring]
      have hx1 := hle x hx
      have h1 : ‖(x - 1) * x ^ m + (x ^ m - 1)‖ ≤ ‖x - 1‖ * ‖x‖ ^ m + ‖x ^ m - 1‖ := by
        simpa [norm_mul, norm_pow] using norm_add_le ((x - 1) * x ^ m) (x ^ m - 1)
      have h2 : ‖x - 1‖ * ‖x‖ ^ m + ‖x ^ m - 1‖ ≤ δ * (1 + δ) ^ m + ((1 + δ) ^ m - 1) := by gcongr
      rw [pow_succ']; linarith
  rw [show u ^ a * v ^ b - 1 = (u ^ a - 1) * v ^ b + (v ^ b - 1) by ring]
  have h1 : ‖u ^ a - 1‖ * ‖v‖ ^ b ≤ ((1 + δ) ^ a - 1) * (1 + δ) ^ b :=
    mul_le_mul (hpow u a hu) (pow_le_pow_left₀ (norm_nonneg v) (hle v hv) b) (by positivity)
      (sub_nonneg.mpr (one_le_pow₀ (by linarith)))
  have h2 : ‖(u ^ a - 1) * v ^ b + (v ^ b - 1)‖ ≤ ‖u ^ a - 1‖ * ‖v‖ ^ b + ‖v ^ b - 1‖ := by
    simpa [norm_mul, norm_pow] using norm_add_le ((u ^ a - 1) * v ^ b) (v ^ b - 1)
  have h3 := hpow v b hv; rw [pow_add]; linarith

private lemma geom_sum_factor_norm_ge {q : ℕ} (hq : 1 ≤ q) {u v : ℂ}
    (hu : ‖u - 1‖ ≤ 1 / (4 * (q : ℝ))) (hv : ‖v - 1‖ ≤ 1 / (4 * (q : ℝ))) :
    (q : ℝ) / 2 ≤ ‖∑ j ∈ Finset.range q, u ^ j * v ^ (q - 1 - j)‖ := by
  set S := ∑ j ∈ Finset.range q, u ^ j * v ^ (q - 1 - j); set δ : ℝ := 1 / (4 * (q : ℝ))
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq; have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := (div_le_one (by positivity)).mpr
    (by linarith [show (1 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq])
  have hbern : ∀ m : ℕ, 1 - (m : ℝ) * δ ≤ (1 - δ) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]; push_cast
      have h1 := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - δ)
      linarith [show (0 : ℝ) ≤ (m : ℝ) * δ ^ 2 by positivity]
  have hmq : ((q - 1 : ℕ) : ℝ) * δ ≤ 1 / 4 :=
    le_of_le_of_eq (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le q 1 :
      ((q - 1 : ℕ) : ℝ) ≤ q) hδ0) (by simp only [δ]; field_simp [hqpos.ne'])
  have hpow_le : (1 + δ) ^ (q - 1) ≤ 4 / 3 := by
    have hprod : (1 + δ) ^ (q - 1) * (1 - δ) ^ (q - 1) ≤ 1 := by
      rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
    nlinarith [hbern (q - 1), show (0 : ℝ) ≤ (1 + δ) ^ (q - 1) by positivity]
  have hdiff : ‖S - (q : ℂ)‖ ≤ (q : ℝ) / 3 := by
    rw [show S - (q : ℂ) = ∑ j ∈ Finset.range q, (u ^ j * v ^ (q - 1 - j) - 1) by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]]
    have hsum : ∑ j ∈ Finset.range q, ‖u ^ j * v ^ (q - 1 - j) - 1‖ ≤
        ∑ _j ∈ Finset.range q, (1 / 3 : ℝ) := Finset.sum_le_sum fun j hj ↦ by
      have h1 := norm_pow_mul_pow_sub_one_le hδ0 hu hv j (q - 1 - j)
      rw [show j + (q - 1 - j) = q - 1 by have := Finset.mem_range.mp hj; omega] at h1; linarith
    refine le_trans (norm_sum_le _ _) (le_trans hsum ?_); simp [div_eq_mul_inv]
  have hrev := norm_sub_norm_le (q : ℂ) (q - S)
  rw [show (q : ℂ) - ((q : ℂ) - S) = S by ring, Complex.norm_natCast, norm_sub_rev] at hrev
  linarith

/-- **Analytic binomial remainder bound for $(1 - z)^{1/q}$**: if $w^q = 1 - z$ with $|z| \le 1/8$
and $|w - 1| \le 1/(4q)$, then $|w - P_N(z)| \le (6/q)(2|z|)^{N+1}$. -/
theorem norm_sub_binomTrunc_le {q : ℕ} (hq : 1 ≤ q) (N : ℕ) {z w : ℂ}
    (hpow : w ^ q = 1 - z) (hz : ‖z‖ ≤ 1 / 8) (hw : ‖w - 1‖ ≤ 1 / (4 * (q : ℝ))) :
    ‖w - binomTrunc q N z‖ ≤ (6 / (q : ℝ)) * (2 * ‖z‖) ^ (N + 1) := by
  set Pz := binomTrunc q N z; have hz2 : ‖z‖ ≤ 1 / 2 := by linarith
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hPz : ‖Pz - 1‖ ≤ 1 / (4 * (q : ℝ)) := le_trans (norm_binomTrunc_sub_one_le hq N hz2) <|
    le_of_le_of_eq (mul_le_mul_of_nonneg_left hz (by positivity)) (by field_simp [hqpos.ne']; ring)
  have hfac : w ^ q - Pz ^ q = (w - Pz) * ∑ j ∈ Finset.range q, w ^ j * Pz ^ (q - 1 - j) := by
    have := geom_sum₂_mul w Pz q; rw [mul_comm] at this; exact this.symm
  have hprod : ‖w - Pz‖ * ((q : ℝ) / 2) ≤ 3 * (2 * ‖z‖) ^ (N + 1) := by
    have h1 := mul_le_mul_of_nonneg_left (geom_sum_factor_norm_ge hq hw hPz) (norm_nonneg (w - Pz))
    rw [← norm_mul, ← hfac, hpow, norm_sub_rev (1 - z)] at h1
    exact le_trans h1 (norm_binomTrunc_pow_sub_le hq N hz2)
  exact le_of_le_of_eq ((le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) / 2)).mpr hprod)
    (by field_simp [hqpos.ne']; ring)
end AnalyticRemainder

/-! ### 4. Real Cyclotomic $q$-Primary Units, Selmer Quotient, and Real Catalan Elements -/

section RealCyclotomicPrimary
private abbrev OKp (p : ℕ) := 𝓞 (maximalRealSubfield (CyclotomicField p ℚ))

private noncomputable abbrev conjGal (p : ℕ) [Fact p.Prime] : Gal(CyclotomicField p ℚ / ℚ) :=
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  (galEquivZMod p (CyclotomicField p ℚ)).symm (-1)

private lemma conjGal_sq (p : ℕ) [Fact p.Prime] : conjGal p ^ 2 = 1 := by
  have _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  apply (galEquivZMod p (CyclotomicField p ℚ)).injective
  rw [map_pow, conjGal, MulEquiv.apply_symm_apply, map_one]; simp

/-- A unit $u \in \mathcal{O}_{K^+}^\times$ is *$q$-primary* if $u \equiv \beta^q \pmod{q^2}$ for
some algebraic integer $\beta \in \mathcal{O}_{K^+}$. -/
def IsQPrimary (p q : ℕ) (u : (𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))ˣ) : Prop :=
  ∃ β : 𝓞 (maximalRealSubfield (CyclotomicField p ℚ)),
    (u : 𝓞 (maximalRealSubfield (CyclotomicField p ℚ))) - β ^ q ∈
      Ideal.span {((q : ℤ) ^ 2 : 𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))}

/-- Defining formula for `IsQPrimary`. -/
theorem isQPrimary_def (p q : ℕ) (u : (𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))ˣ) :
    IsQPrimary p q u ↔
      ∃ β : 𝓞 (maximalRealSubfield (CyclotomicField p ℚ)),
        (u : 𝓞 (maximalRealSubfield (CyclotomicField p ℚ))) - β ^ q ∈
          Ideal.span {((q : ℤ) ^ 2 : 𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))} := by rfl

/-- Characterization of `IsQPrimary` by congruence modulo $q^2$. -/
theorem isQPrimary_iff (p q : ℕ) (u : (𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))ˣ) :
    IsQPrimary p q u ↔
      ∃ β : 𝓞 (maximalRealSubfield (CyclotomicField p ℚ)),
        (u : 𝓞 (maximalRealSubfield (CyclotomicField p ℚ))) - β ^ q ∈
          Ideal.span {((q : ℤ) ^ 2 : 𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))} := by rfl

@[simp] theorem isQPrimary_one (p q : ℕ) :
    IsQPrimary p q (1 : (𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))ˣ) := ⟨1, by simp⟩

@[simp] theorem isQPrimary_pow_q (p q : ℕ)
    (u : (𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))ˣ) : IsQPrimary p q (u ^ q) :=
  ⟨(u : 𝓞 (maximalRealSubfield (CyclotomicField p ℚ))), by simp⟩

/-- The product of two $q$-primary real units is $q$-primary. -/
theorem IsQPrimary.mul {p q : ℕ}
    {u v : (𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))ˣ}
    (hu : IsQPrimary p q u) (hv : IsQPrimary p q v) : IsQPrimary p q (u * v) := by
  obtain ⟨β₁, hβ₁⟩ := hu; obtain ⟨β₂, hβ₂⟩ := hv; refine ⟨β₁ * β₂, ?_⟩
  set I := Ideal.span {((q : ℤ) ^ 2 : OKp p)}
  rw [show ((u * v : (OKp p)ˣ) : OKp p) - (β₁ * β₂) ^ q =
      ((u : OKp p) - β₁ ^ q) * (v : OKp p) + β₁ ^ q * ((v : OKp p) - β₂ ^ q) by
    simp only [Units.val_mul, mul_pow]; ring]
  exact I.add_mem (I.mul_mem_right _ hβ₁) (I.mul_mem_left _ hβ₂)

/-- The inverse of a $q$-primary real unit is $q$-primary. -/
theorem IsQPrimary.inv {p q : ℕ}
    {u : (𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))ˣ} (hu : IsQPrimary p q u) :
    IsQPrimary p q u⁻¹ := by
  obtain ⟨β, hβ⟩ := hu; set I := Ideal.span {((q : ℤ) ^ 2 : OKp p)}
  cases q with
  | zero =>
    refine ⟨1, ?_⟩
    rw [show ((u⁻¹ : (OKp p)ˣ) : OKp p) - 1 ^ 0 =
        -(((u : OKp p) - β ^ 0) * ((u⁻¹ : (OKp p)ˣ) : OKp p)) by simp [sub_mul, Units.mul_inv]]
    exact I.neg_mem (I.mul_mem_right _ hβ)
  | succ m =>
    refine ⟨β ^ m * ((u⁻¹ : (OKp p)ˣ) : OKp p), ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    have hq_eq : Ideal.Quotient.mk I (β ^ (m + 1)) = Ideal.Quotient.mk I (u : OKp p) := by
      symm; rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]; exact hβ
    rw [show (β ^ m * ((u⁻¹ : (OKp p)ˣ) : OKp p)) ^ (m + 1) =
        (β ^ (m + 1)) ^ m * ((u⁻¹ : (OKp p)ˣ) : OKp p) ^ (m + 1) by
          simp only [mul_pow, ← pow_mul, mul_comm m (m + 1)],
      map_mul, map_pow, hq_eq, ← map_pow, ← map_mul]; congr 1
    rw [pow_succ, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]

/-- The subgroup of $q$-primary units in $\mathcal{O}_{K^+}^\times$. -/
def qPrimaryUnitSubgroup (p q : ℕ) :
    Subgroup (𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))ˣ where
  carrier := {u | IsQPrimary p q u}
  mul_mem' := IsQPrimary.mul; one_mem' := isQPrimary_one p q; inv_mem' := IsQPrimary.inv

@[simp] theorem mem_qPrimaryUnitSubgroup_iff (p q : ℕ)
    (u : (𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))ˣ) :
    u ∈ qPrimaryUnitSubgroup p q ↔ IsQPrimary p q u := by rfl

/-- Every $q$-th power of a real unit is $q$-primary. -/
theorem powSubgroup_le_qPrimaryUnitSubgroup (p q : ℕ) :
    (powMonoidHom (α := (𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))ˣ) q).range ≤
      qPrimaryUnitSubgroup p q := by
  intro u hu; rcases MonoidHom.mem_range.mp hu with ⟨v, rfl⟩; exact isQPrimary_pow_q p q v

/-- If a unit of $\mathcal{O}_K$ is a $q$-th power in $\mathcal{O}_K$, then it lies in
$(\mathcal{O}_K^\times)^q$. -/
theorem mem_powSubgroup_of_exists_ringOfIntegers_pow_eq {K : Type*} [Field K]
    {q : ℕ} (hq : 1 ≤ q) {u : (𝓞 K)ˣ} (h : ∃ α : 𝓞 K, α ^ q = u) :
    u ∈ (powMonoidHom (α := (𝓞 K)ˣ) q).range := by
  rw [MonoidHom.mem_range]; obtain ⟨α, hα⟩ := h
  obtain ⟨v, hv⟩ :=
    (isUnit_pow_iff (by omega)).mp (hα ▸ u.isUnit); exact ⟨v, Units.ext (by simp [hv, hα])⟩

/-- Cardinality of the real unit quotient
$(\mathcal{O}_{K^+}^\times) / (\mathcal{O}_{K^+}^\times)^q$ for odd primes $p, q$. -/
theorem real_unit_q_quotient_card {p q : ℕ} [Fact p.Prime] [hq : Fact q.Prime]
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) :
    Nat.card ((𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))ˣ ⧸
      (powMonoidHom (α := (𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))ˣ) q).range) =
      q ^ ((p - 1) / 2 - 1) :=
  card_units_modPow_maximalReal hp3 (hq.out.odd_of_ne_two (by omega))

/-- When $p \not\equiv 1 \pmod q$, $q$ does not divide $[K^+ : \mathbb{Q}] = (p - 1)/2$. -/
theorem not_dvd_finrank_realCyclotomicField_of_not_modEq {p q : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) (hmod : ¬ p ≡ 1 [MOD q]) :
    ¬ q ∣ Module.finrank ℚ (maximalRealSubfield (CyclotomicField p ℚ)) := by
  rw [finrank_maximalRealSubfield_cyclotomic hp3]; intro hdvd; apply hmod
  rcases hp.out.odd_of_ne_two (by omega) with ⟨k, hk⟩
  exact ((Nat.modEq_iff_dvd' (by omega)).mpr (dvd_trans hdvd (Nat.div_dvd_of_dvd ⟨k,
    by omega⟩))).symm

/-- Semisimplicity of $\mathbb{F}_q[\mathrm{Gal}(K^+/\mathbb{Q})]$ when $p \not\equiv 1 \pmod q$:
$|\mathrm{Gal}(K^+/\mathbb{Q})|$ is invertible in $\mathbb{Z}/q\mathbb{Z}$. -/
theorem isUnit_card_gal_realCyclotomicField_zmod {p q : ℕ} [hp : Fact p.Prime]
    [hq : Fact q.Prime] (hp3 : 3 ≤ p) (hmod : ¬ p ≡ 1 [MOD q]) :
    IsUnit (Nat.card (Gal(maximalRealSubfield (CyclotomicField p ℚ)/ℚ)) : ZMod q) := by
  have : IsGalois ℚ (maximalRealSubfield (CyclotomicField p ℚ)) :=
    (isAbelianGalois_maximalRealSubfield_cyclotomic (p := p)).toIsGalois
  rw [IsGalois.card_aut_eq_finrank ℚ (maximalRealSubfield (CyclotomicField p ℚ)),
    isUnit_iff_ne_zero]
  exact fun h0 ↦ not_dvd_finrank_realCyclotomicField_of_not_modEq hp3 hmod
    ((ZMod.natCast_eq_zero_iff _ q).mp h0)

/-- The real Catalan element $(x - \zeta_p)(x - \iota(\zeta_p)) \in \mathcal{O}_{K^+}$. -/
noncomputable def realCatalanElem (p : ℕ) [Fact p.Prime] (x : ℤ) :
    𝓞 (maximalRealSubfield (CyclotomicField p ℚ)) := by
  let K := CyclotomicField p ℚ
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let ζ₀ : 𝓞 K := (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger
  let z₀ : 𝓞 K := ((x : 𝓞 K) - ζ₀) * ((x : 𝓞 K) - conjGal p • ζ₀)
  have hconj_fix : conjGal p (z₀ : K) = (z₀ : K) := by
    have hsmul : conjGal p • z₀ = z₀ := by
      change (MulSemiringAction.toRingHom _ _ (conjGal p)) z₀ = z₀
      simp only [z₀, map_mul, map_sub, map_intCast]
      change ((x : 𝓞 K) - conjGal p • ζ₀) *
          ((x : 𝓞 K) - conjGal p • (conjGal p • ζ₀)) = _
      rw [smul_smul, ← sq, conjGal_sq, one_smul, mul_comm]
    exact congrArg (algebraMap (𝓞 K) K) hsmul
  have hmem : (z₀ : K) ∈ maximalRealSubfield K :=
    (TauCeti.IsCyclotomicExtension.Rat.galEquivZMod_symm_neg_one_apply_eq_self_iff
      (n := p) (z₀ : K)).mp hconj_fix
  exact ⟨⟨(z₀ : K), hmem⟩, (isIntegral_algHom_iff
    ((maximalRealSubfield K).subtype.toIntAlgHom) Subtype.val_injective).mp z₀.2⟩

/-- Image of `realCatalanElem p x` under $\mathcal{O}_{K^+} \hookrightarrow \mathcal{O}_K$:
$(x - \zeta_p)(x - \iota(\zeta_p))$. -/
theorem realRingOfIntegersMap_realCatalanElem (p : ℕ) [Fact p.Prime] (x : ℤ) :
    have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
      CyclotomicField.isCyclotomicExtension p ℚ
    NumberField.RingOfIntegers.mapRingHom (maximalRealSubfield (CyclotomicField p ℚ)).subtype
        (realCatalanElem p x) =
      ((x : 𝓞 (CyclotomicField p ℚ)) -
        (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger) *
      ((x : 𝓞 (CyclotomicField p ℚ)) -
        (galEquivZMod p (CyclotomicField p ℚ)).symm (-1) •
          (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger) := by
  dsimp only; apply Subtype.ext
  rfl
end RealCyclotomicPrimary

/-! ### 5. Runge Approximation Theorems for Algebraic $q$-th Roots -/

section RungeTheorem
/-- **Runge approximation theorem for algebraic $q$-th roots**: if $\alpha, z \in K$ satisfy
$\alpha^q = 1 - z$, both $D \cdot \alpha$ and $D \cdot P_N(z)$ are integral over $\mathbb{Z}$
(for $D \ge 1$), and at every complex embedding $\varphi : K \to \mathbb{C}$ we have
$|\varphi(z)| \le 1/8$, $|\varphi(\alpha) - 1| \le 1/(4q)$, and
$(6/q)(2|\varphi(z)|)^{N+1} < 1/D$, then $\alpha = P_N(z)$ in $K$. -/
theorem runge_eq_trunc_of_pow_eq {K : Type*} [Field K] [NumberField K]
    {D q N : ℕ} (hD : 0 < D) (hq : 1 ≤ q) {α z : K}
    (hpow : α ^ q = 1 - z) (hα_int : IsIntegral ℤ (D • α))
    (hint : IsIntegral ℤ (D • binomTrunc q N z))
    (hz : ∀ φ : K →+* ℂ, ‖φ z‖ ≤ 1 / 8)
    (hα : ∀ φ : K →+* ℂ, ‖φ α - 1‖ ≤ 1 / (4 * (q : ℝ)))
    (hrem : ∀ φ : K →+* ℂ, (6 / (q : ℝ)) * (2 * ‖φ z‖) ^ (N + 1) < (1 : ℝ) / D) :
    α = binomTrunc q N z := by
  have hsub : IsIntegral ℤ (D • (α - binomTrunc q N z)) := by
    rw [smul_sub]; exact hα_int.sub hint
  refine eq_of_scaled_sub_norm_lt_one hD hsub fun φ ↦ ?_
  rw [map_binomTrunc]
  exact lt_of_le_of_lt (norm_sub_binomTrunc_le hq N
    (by rw [← map_pow, hpow, map_sub, map_one]) (hz φ) (hα φ)) (hrem φ)

/-- Automatic denominator clearing for `binomTrunc q N z` when $q$ is prime and $M \cdot z$ is
integral over $\mathbb{Z}$. -/
theorem isIntegral_scaled_binomTrunc {K : Type*} [Field K] [NumberField K]
    {q M : ℕ} (hq : q.Prime) (N : ℕ) {z : K} (hz : IsIntegral ℤ (M • z)) :
    IsIntegral ℤ ((q ^ (N + padicValNat q N.factorial) * M ^ N) • binomTrunc q N z) := by
  rw [binomTrunc_def, Finset.smul_sum]; refine IsIntegral.sum _ fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  obtain ⟨m, hm⟩ := genBinomRat_int_scale_of_le hq 1 hkN
  have hterm : (q ^ (N + padicValNat q N.factorial) * M ^ N) •
      (algebraMap ℚ K (genBinomRat (1 / (q : ℚ)) k) * (-z) ^ k) =
      (m : K) * (M ^ (N - k) : K) * (-(M • z)) ^ k := by
    rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      show (M : K) ^ N = (M : K) ^ (N - k) * (M : K) ^ k by rw [← pow_add, Nat.sub_add_cancel hkN]]
    have hqcast : ((q : K) ^ (N + padicValNat q N.factorial)) *
        algebraMap ℚ K (genBinomRat (1 / (q : ℚ)) k) = (m : K) := by
      simpa only [map_mul, map_pow, map_natCast, map_intCast, Int.cast_one] using
        congrArg (algebraMap ℚ K) hm
    have hMz : (-(M • z)) ^ k = (M : K) ^ k * (-z) ^ k := by rw [nsmul_eq_mul, ← mul_neg, mul_pow]
    rw [← hqcast, hMz]; ring
  rw [hterm]
  exact IsIntegral.mul (IsIntegral.mul (isIntegral_intCast m) ((isIntegral_natCast M).pow (N - k)))
    (hz.neg.pow k)

/-- **Self-contained Runge approximation theorem with prime $q$ and scaled-integral $\alpha, z$**:
if $C \cdot \alpha$ and $M \cdot z$ are integral over $\mathbb{Z}$ ($C, M \ge 1$) and
$\alpha^q = 1 - z$ satisfies the Runge threshold with
$D = C \cdot q^{N + v_q(N!)} M^N$, then $\alpha = P_N(z)$. -/
theorem runge_eq_trunc_of_scaled_integral {K : Type*} [Field K] [NumberField K]
    {q C M N : ℕ} (hq : q.Prime) (hC : 0 < C) (hM : 0 < M) {α z : K}
    (hpow : α ^ q = 1 - z) (hα_int : IsIntegral ℤ (C • α)) (hz_int : IsIntegral ℤ (M • z))
    (hz : ∀ φ : K →+* ℂ, ‖φ z‖ ≤ 1 / 8)
    (hα : ∀ φ : K →+* ℂ, ‖φ α - 1‖ ≤ 1 / (4 * (q : ℝ)))
    (hrem : ∀ φ : K →+* ℂ,
      (6 / (q : ℝ)) * (2 * ‖φ z‖) ^ (N + 1) <
        (1 : ℝ) / ((C * (q ^ (N + padicValNat q N.factorial) * M ^ N) : ℕ) : ℝ)) :
    α = binomTrunc q N z := by
  set D₀ : ℕ := q ^ (N + padicValNat q N.factorial) * M ^ N
  have hD₀ : 0 < D₀ := Nat.mul_pos (pow_pos hq.pos _) (pow_pos hM N)
  have hαD : IsIntegral ℤ ((C * D₀) • α) := by
    rw [mul_nsmul]; exact hα_int.smul D₀
  have hPD : IsIntegral ℤ ((C * D₀) • binomTrunc q N z) := by
    rw [mul_comm C D₀, mul_nsmul]; exact (isIntegral_scaled_binomTrunc hq N hz_int).smul C
  exact runge_eq_trunc_of_pow_eq (Nat.mul_pos hC hD₀) hq.one_lt.le hpow hαD hPD hz hα hrem
end RungeTheorem

/-! ### 6. Non-Degenerate and Sharpness Witnesses -/

section Witnesses
/-- Concrete evaluation $\binom{1/3}{0} = 1$. -/
theorem genBinomRat_one_third_zero : genBinomRat (1 / 3) 0 = 1 := by norm_num [genBinomRat]

/-- Concrete evaluation $\binom{1/3}{1} = 1/3$. -/
theorem genBinomRat_one_third_one : genBinomRat (1 / 3) 1 = 1 / 3 := by norm_num [genBinomRat]

/-- Concrete evaluation $\binom{1/3}{2} = -1/9$. -/
theorem genBinomRat_one_third_two : genBinomRat (1 / 3) 2 = -1 / 9 := by
  norm_num [genBinomRat, Finset.prod_range_succ]

/-- Both $1$ and $(-1)^q$ are $q$-primary real units for every $p$ and exponent $q$. -/
theorem isQPrimary_one_and_neg_one_pow (p q : ℕ) :
    IsQPrimary p q (1 : (𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))ˣ) ∧
    IsQPrimary p q ((-1 : (𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))ˣ) ^ q) :=
  ⟨isQPrimary_one p q, isQPrimary_pow_q p q (-1)⟩

/-- Concrete non-degenerate witness at $(p, q) = (5, 3)$: $5 \not\equiv 1 \pmod 3$,
$[\mathbb{Q}(\zeta_5)^+ : \mathbb{Q}] = 2$, $3 \nmid 2$, and
$|\mathrm{Gal}(\mathbb{Q}(\zeta_5)^+/\mathbb{Q})|$ is a unit in $\mathbb{Z}/3\mathbb{Z}$. -/
theorem not_dvd_finrank_realCyclotomicField_five_three :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩; have : Fact (Nat.Prime 3) := ⟨by decide⟩
    ¬ (5 ≡ 1 [MOD 3]) ∧ Module.finrank ℚ (maximalRealSubfield (CyclotomicField 5 ℚ)) = 2 ∧
    ¬ 3 ∣ Module.finrank ℚ (maximalRealSubfield (CyclotomicField 5 ℚ)) ∧
    IsUnit (Nat.card (Gal(maximalRealSubfield (CyclotomicField 5 ℚ)/ℚ)) : ZMod 3) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩; have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hmod : ¬ (5 ≡ 1 [MOD 3]) := by decide
  exact ⟨hmod, by rw [finrank_maximalRealSubfield_cyclotomic (p := 5) (by decide)],
    not_dvd_finrank_realCyclotomicField_of_not_modEq (p := 5) (q := 3) (by decide) hmod,
    isUnit_card_gal_realCyclotomicField_zmod (p := 5) (q := 3) (by decide) hmod⟩

private lemma not_isIntegral_ninetyNine_div_hundred : ¬ IsIntegral ℤ ((99 : ℚ) / 100) := by
  intro hint
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hq : (m : ℚ) * 100 = 99 := by
    have h1 : (m : ℚ) = 99 / 100 := by simpa using hm
    linarith
  have hz : m * 100 = 99 := by exact_mod_cast hq
  omega

/-- Non-degenerate witness inhabiting all hypotheses of `runge_eq_trunc_of_pow_eq` on a
non-integral element $\alpha = 99/100 \in \mathbb{Q} \setminus \mathbb{Z}$ with
$z = 1/100 \ne 0$, $D = 100$, $q = 1$, $N = 1$. -/
theorem runge_nondegenerate_witness_rat :
    let α : ℚ := 99 / 100
    let z : ℚ := 1 / 100
    ¬ IsIntegral ℤ α ∧ z ≠ 0 ∧ α ^ 1 = 1 - z ∧
    IsIntegral ℤ ((100 : ℕ) • α) ∧ IsIntegral ℤ ((100 : ℕ) • binomTrunc 1 1 z) ∧
    (∀ φ : ℚ →+* ℂ, ‖φ z‖ ≤ 1 / 8) ∧
    (∀ φ : ℚ →+* ℂ, ‖φ α - 1‖ ≤ 1 / (4 * (1 : ℝ))) ∧
    (∀ φ : ℚ →+* ℂ, (6 / (1 : ℝ)) * (2 * ‖φ z‖) ^ (1 + 1) < (1 : ℝ) / (100 : ℕ)) ∧
    α = binomTrunc 1 1 z := by
  have htrunc : binomTrunc 1 1 ((1 : ℚ) / 100) = 99 / 100 := by
    rw [binomTrunc_def, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [genBinomRat]
  have hα_int : IsIntegral ℤ ((100 : ℕ) • ((99 : ℚ) / 100)) := by
    rw [nsmul_eq_mul]; norm_num; exact isIntegral_natCast 99
  have hz_norm : ∀ φ : ℚ →+* ℂ, ‖φ ((1 : ℚ) / 100)‖ = (1 : ℝ) / 100 := fun φ ↦ by
    rw [map_div₀, map_one, map_ofNat, norm_div, norm_one]; norm_num
  have hα_norm : ∀ φ : ℚ →+* ℂ, ‖φ ((99 : ℚ) / 100) - 1‖ = (1 : ℝ) / 100 := fun φ ↦ by
    rw [map_div₀, map_ofNat, map_ofNat,
      show (99 : ℂ) / 100 - 1 = (-1 : ℂ) / 100 by ring, norm_div, norm_neg, norm_one]; norm_num
  have hpow : ((99 : ℚ) / 100) ^ 1 = 1 - 1 / 100 := by norm_num
  have hz_le : ∀ φ : ℚ →+* ℂ, ‖φ ((1 : ℚ) / 100)‖ ≤ 1 / 8 := fun φ ↦ by
    rw [hz_norm φ]; norm_num
  have hα_le : ∀ φ : ℚ →+* ℂ, ‖φ ((99 : ℚ) / 100) - 1‖ ≤ 1 / (4 * (1 : ℝ)) := fun φ ↦ by
    rw [hα_norm φ]; norm_num
  have hrem : ∀ φ : ℚ →+* ℂ,
      (6 / (1 : ℝ)) * (2 * ‖φ ((1 : ℚ) / 100)‖) ^ (1 + 1) < (1 : ℝ) / (100 : ℕ) := fun φ ↦ by
    rw [hz_norm φ]; norm_num
  refine ⟨not_isIntegral_ninetyNine_div_hundred, by norm_num, hpow, hα_int, htrunc ▸ hα_int,
    hz_le, hα_le, hrem, runge_eq_trunc_of_pow_eq (by decide) le_rfl hpow hα_int (htrunc ▸ hα_int)
      hz_le (by simpa using hα_le) (by simpa using hrem)⟩

/-- Non-degenerate prime-exponent witness showing that for $q = 2$, $C = 100$, $M = 10000$,
the non-integral root $\alpha = 99/100 \in \mathbb{Q} \setminus \mathbb{Z}$ and
$z = 199/10000 \ne 0$ satisfy all algebraic and archimedean hypotheses of
`runge_eq_trunc_of_scaled_integral` prior to the remainder threshold. -/
theorem runge_nonintegral_prime_hyp_witness :
    let α : ℚ := 99 / 100
    let z : ℚ := 199 / 10000
    ¬ IsIntegral ℤ α ∧ z ≠ 0 ∧ α ^ 2 = 1 - z ∧
    IsIntegral ℤ ((100 : ℕ) • α) ∧ IsIntegral ℤ ((10000 : ℕ) • z) ∧
    (∀ φ : ℚ →+* ℂ, ‖φ z‖ ≤ 1 / 8) ∧
    (∀ φ : ℚ →+* ℂ, ‖φ α - 1‖ ≤ 1 / (4 * (2 : ℝ))) := by
  refine ⟨not_isIntegral_ninetyNine_div_hundred, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [nsmul_eq_mul]; norm_num; exact isIntegral_natCast 99
  · rw [nsmul_eq_mul]; norm_num; exact isIntegral_natCast 199
  · intro φ
    rw [map_div₀, map_ofNat, map_ofNat, norm_div]
    norm_num
  · intro φ
    rw [map_div₀, map_ofNat, map_ofNat,
      show (99 : ℂ) / 100 - 1 = (-1 : ℂ) / 100 by ring, norm_div, norm_neg, norm_one]
    norm_num
end Witnesses

end CatalanFoundation
