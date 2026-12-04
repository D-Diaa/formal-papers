module

public import PaperLib.Algebra.HopfAlgebra.ConnesKreimer.Characters

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Convolution Exponential and Logarithm for Connected Graded Hopf Algebras

This module develops the convolution exponential and logarithm bijection between infinitesimal
characters and characters of a connected `ℕ`-graded commutative `R`-Hopf algebra `(H, ℬ)` with
coefficients in a commutative `R`-algebra `A` satisfying `[Algebra ℚ A]`.

## Main definitions

* `PaperLib.ConnesKreimer.logCoeff`: rational logarithmic Taylor coefficients `0` at `0` and
  `(-1)^(k - 1) / k` for `k ≥ 1`.
* `PaperLib.ConnesKreimer.convSeriesTrunc`: finite `M`-term convolution series.
* `PaperLib.ConnesKreimer.convSeries`: graded convolution series on `(H, ℬ)`.
* `PaperLib.ConnesKreimer.expConvLinear`: linear convolution exponential on `(H, ℬ)`.
* `PaperLib.ConnesKreimer.expConv`: convolution exponential sending an infinitesimal character to
  a character in `PaperLib.ConnesKreimer.CharacterGroup R H A`.
* `PaperLib.ConnesKreimer.logConv`: convolution logarithm sending a character to an infinitesimal
  character in `PaperLib.ConnesKreimer.InfinitesimalChar R H A`.
* `PaperLib.ConnesKreimer.expLogEquiv`: the bijection `expConv ℬ ≃ logConv ℬ`.

## Main results

* `PaperLib.ConnesKreimer.expConv_apply_eq_sum_range` and
  `PaperLib.ConnesKreimer.logConv_apply_eq_sum_range`: finite-sum evaluation above the grade bound.
* `PaperLib.ConnesKreimer.logConv_expConv` and `PaperLib.ConnesKreimer.expConv_logConv`: mutual
  inverse laws for `expConv` and `logConv`.
* `PaperLib.ConnesKreimer.expConv_add_of_commute`: Baker--Campbell--Hausdorff commutation special
  case `expConv ℬ (Z₁ + Z₂) = expConv ℬ Z₁ * expConv ℬ Z₂` when `⁅Z₁, Z₂⁆ = 0`.
* `PaperLib.ConnesKreimer.expConv_neg`, `PaperLib.ConnesKreimer.logConv_inv`, and
  `PaperLib.ConnesKreimer.adCharAction_expConv_of_lie_eq_zero`: group inversion and adjoint
  invariance under commuting infinitesimal characters.

## References

* A. Connes and D. Kreimer, *Renormalization in Quantum Field Theory and the Riemann-Hilbert
  Problem I: The Hopf Algebra Structure of Graphs and the Main Theorem*,
  Comm. Math. Phys. 210 (2000), 249--273, doi:10.1007/s002200050779.
* F. Panaite, *Relating the Connes--Kreimer and Grossman--Larson Hopf Algebras Built on Rooted
  Trees*, Lett. Math. Phys. 51 (2000), 211--219, doi:10.1023/a:1007600216187.
* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer-Verlag, New York, 1995,
  doi:10.1007/978-1-4612-0783-2.
-/

public section

open scoped TensorProduct Nat
open WithConv

namespace PaperLib.ConnesKreimer

section PolynomialODE

open Polynomial

/-- Logarithmic Taylor coefficients `0` at `0` and `(-1)^(k - 1) / k` for `k ≥ 1`. -/
@[expose] def logCoeff : ℕ → ℚ
  | 0 => 0
  | k + 1 => (-1 : ℚ) ^ k / (k + 1 : ℚ)

private noncomputable def expPoly (N : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range N, Polynomial.monomial k (k ! : ℚ)⁻¹

private noncomputable def logPoly (N : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range N, Polynomial.monomial k (logCoeff k)

private lemma coeff_expPoly (N k : ℕ) :
    (expPoly N).coeff k = if k < N then (k ! : ℚ)⁻¹ else 0 := by
  simp only [expPoly, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_range]

private lemma coeff_logPoly (N k : ℕ) :
    (logPoly N).coeff k = if k < N then logCoeff k else 0 := by
  simp only [logPoly, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_range]

private lemma eval_zero_logPoly (N : ℕ) : (logPoly N).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_logPoly]; split_ifs <;> rfl

private lemma eval_zero_expPoly {N : ℕ} (hN : 1 ≤ N) : (expPoly N).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_expPoly]; simp [show 0 < N by omega]

private lemma derivative_expPoly_sub_monomial {N : ℕ} (hN : 1 ≤ N) :
    derivative (expPoly N) = expPoly N - monomial (N - 1) ((N - 1)! : ℚ)⁻¹ := by
  ext k
  rw [coeff_derivative, coeff_sub, coeff_expPoly, coeff_expPoly, coeff_monomial,
    Finsupp.single_apply]
  by_cases hk : k < N - 1
  · simp only [show k + 1 < N by omega, show k < N by omega, ↓reduceIte,
      Nat.factorial_succ, Nat.cast_mul, mul_inv, show N - 1 ≠ k by omega, sub_zero]
    rw [mul_comm ((k + 1 : ℕ) : ℚ)⁻¹, mul_assoc, ← Nat.cast_add_one k,
      inv_mul_cancel₀ (by positivity), mul_one]
  · by_cases hkeq : k = N - 1
    · subst hkeq; simp [show ¬ N - 1 + 1 < N by omega, show N - 1 < N by omega]
    · simp [show ¬ k + 1 < N by omega, show ¬ k < N by omega, Ne.symm hkeq]

private lemma one_add_X_mul_derivative_logPoly (N : ℕ) :
    (1 + X) * derivative (logPoly N) = 1 - (-X) ^ (N - 1) := by
  have hd : derivative (logPoly N) = ∑ j ∈ Finset.range (N - 1), monomial j ((-1 : ℚ) ^ j) := by
    ext j; rw [coeff_derivative, coeff_logPoly, finsetSum_coeff]
    simp only [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range]
    by_cases hj : j < N - 1
    · simp only [hj, show j + 1 < N by omega, ↓reduceIte, logCoeff]
      rw [← Nat.cast_add_one j, div_mul_cancel₀ _ (by positivity)]
    · simp [hj, show ¬ j + 1 < N by omega]
  rw [hd]; induction N - 1 with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih, add_mul, one_mul]
    have hmon : monomial M ((-1 : ℚ) ^ M) = (-X) ^ M := by
      rw [← C_mul_X_pow_eq_monomial, map_pow, map_neg, map_one, ← mul_pow, neg_one_mul]
    rw [hmon, pow_succ (-X) M]; ring

private lemma coeff_mul_eq_zero_of_lt {K : Type*} [CommRing K] {M : ℕ} {p q : K[X]}
    (hp : ∀ j < M, p.coeff j = 0) : ∀ j < M, (p * q).coeff j = 0 := fun j hj ↦ by
  rw [coeff_mul]; exact Finset.sum_eq_zero fun ab hab ↦ by
    rw [Finset.mem_antidiagonal] at hab; rw [hp ab.1 (by omega), zero_mul]

private lemma coeff_pow_eq_zero_of_lt {K : Type*} [CommRing K] {p : K[X]} (hp0 : p.coeff 0 = 0) :
    ∀ M : ℕ, ∀ j < M, (p ^ M).coeff j = 0 := by
  intro M; induction M with
  | zero => intro _ hj; omega
  | succ M ih =>
    intro j hj; rw [pow_succ', coeff_mul]; refine Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab; rcases ab with ⟨a, b⟩
    cases a with | zero => rw [hp0, zero_mul] | succ a' => rw [ih b (by omega), mul_zero]

private lemma coeff_comp_eq_zero_of_lt {K : Type*} [CommRing K] {M : ℕ} {p q : K[X]}
    (hq0 : q.coeff 0 = 0) (hp : ∀ j < M, p.coeff j = 0) :
    ∀ j < M, (p.comp q).coeff j = 0 := fun j hj ↦ by
  rw [comp_eq_sum_left, sum_def, finsetSum_coeff]; refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkM : M ≤ k := by by_contra! hlt; exact mem_support_iff.mp hk (hp k hlt)
  rw [← Nat.add_sub_of_le hkM, pow_add, ← mul_assoc, mul_comm (C _), mul_assoc]
  exact coeff_mul_eq_zero_of_lt (coeff_pow_eq_zero_of_lt hq0 M) j hj

private lemma coeff_eq_zero_of_mul_eq_zero {K : Type*} [CommRing K] {M : ℕ} {q p : K[X]}
    (hq0 : q.coeff 0 = 1) (hqp : ∀ j < M, (q * p).coeff j = 0) :
    ∀ j < M, p.coeff j = 0 := by
  intro j; induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj; have h0 := hqp j hj
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ q.coeff a * p.coeff b),
      Finset.sum_range_succ'] at h0
    simp only [Nat.sub_zero, hq0, one_mul] at h0
    have hsum : ∑ x ∈ Finset.range j, q.coeff (x + 1) * p.coeff (j - (x + 1)) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rw [Finset.mem_range] at hx; rw [ih (j - (x + 1)) (by omega) (by omega), mul_zero]
    rwa [hsum, zero_add] at h0

private lemma coeff_eq_zero_of_derivative_eq_zero {K : Type*} [CommRing K] [Algebra ℚ K] {M : ℕ}
    {p : K[X]} (hp0 : p.coeff 0 = 0) (hdp : ∀ j < M, (derivative p).coeff j = 0) :
    ∀ k < M + 1, p.coeff k = 0 := by
  intro k hk; cases k with
  | zero => exact hp0
  | succ j =>
    have hj := hdp j (by omega); rw [coeff_derivative] at hj
    have hinv : ((j + 1 : ℕ) : K) * algebraMap ℚ K ((j + 1 : ℚ)⁻¹) = 1 := by
      rw [← map_natCast (algebraMap ℚ K), ← map_mul, Nat.cast_add, Nat.cast_one,
        mul_inv_cancel₀ (by positivity), map_one]
    have hmul := congrArg (· * algebraMap ℚ K ((j + 1 : ℚ)⁻¹)) hj
    rwa [zero_mul, mul_assoc, ← Nat.cast_add_one j, hinv, mul_one] at hmul

private lemma X_pow_dvd_of_forall_lt {K : Type*} [CommRing K] {M : ℕ} {p : K[X]}
    (hp : ∀ j < M, p.coeff j = 0) : X ^ M ∣ p := by
  rw [← p.sum_C_mul_X_pow_eq]; refine Finset.dvd_sum fun k hk ↦ ?_
  have hkM : M ≤ k := by by_contra! hlt; exact mem_support_iff.mp hk (hp k hlt)
  exact dvd_mul_of_dvd_right (pow_dvd_pow X hkM) _

private lemma coeff_eq_zero_of_X_pow_dvd {K : Type*} [CommRing K] {M : ℕ} {p : K[X]}
    (hp : X ^ M ∣ p) : ∀ j < M, p.coeff j = 0 := by
  rcases hp with ⟨q, rfl⟩
  exact coeff_mul_eq_zero_of_lt fun j hj ↦ by simp [coeff_X_pow, ne_of_lt hj]

private lemma coeff_expPoly_comp_logPoly {N : ℕ} (hN : 1 ≤ N) :
    ∀ k < N, ((expPoly N).comp (logPoly N) - (1 + X)).coeff k = 0 := by
  let E := expPoly N; let L := logPoly N; let Q := E.comp L - (1 + X)
  have hQ0 : Q.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, eval_sub, eval_comp, eval_zero_logPoly, eval_zero_expPoly hN]; simp
  have hode : ∀ j < N - 1, ((1 + X) * derivative Q - Q).coeff j = 0 := by
    have heq : (1 + X) * derivative Q - Q = -(E.comp L * (-X) ^ (N - 1)) -
        (monomial (N - 1) ((N - 1)! : ℚ)⁻¹).comp L * (1 - (-X) ^ (N - 1)) := by
      have hd : derivative Q = (derivative E).comp L * derivative L - 1 := by
        simp only [Q, derivative_sub, derivative_comp, derivative_add, derivative_one, derivative_X,
          zero_add, mul_comm (derivative L)]
      calc (1 + X) * derivative Q - Q
          = (derivative E).comp L * ((1 + X) * derivative L) - E.comp L := by
            rw [hd]; dsimp [Q]; ring
        _ = (E.comp L - (monomial (N - 1) ((N - 1)! : ℚ)⁻¹).comp L) *
              (1 - (-X) ^ (N - 1)) - E.comp L := by
            rw [derivative_expPoly_sub_monomial hN, sub_comp, one_add_X_mul_derivative_logPoly N]
        _ = _ := by ring
    intro j hj; rw [heq, coeff_sub, coeff_neg]
    have hL0 : L.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; exact eval_zero_logPoly N
    have h1 := coeff_mul_eq_zero_of_lt (q := E.comp L)
      (coeff_pow_eq_zero_of_lt (p := -X) (by simp) (N - 1)) j hj
    rw [mul_comm] at h1
    have h2 : ∀ i < N - 1, ((monomial (N - 1) ((N - 1)! : ℚ)⁻¹).comp L).coeff i = 0 :=
      coeff_comp_eq_zero_of_lt hL0 fun i hi ↦ by simp [coeff_monomial, show N - 1 ≠ i by omega]
    rw [h1, coeff_mul_eq_zero_of_lt h2 (q := 1 - (-X) ^ (N - 1)) j hj, neg_zero, sub_zero]
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk; cases k with
    | zero => exact hQ0
    | succ j =>
      have hodej := hode j (by omega)
      rw [coeff_sub, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (1 + X : ℚ[X]).coeff a * (derivative Q).coeff b), Finset.sum_range_succ']
        at hodej
      have h0c : (1 + X : ℚ[X]).coeff 0 = 1 := by simp
      have hrest : ∑ x ∈ Finset.range j,
          (1 + X : ℚ[X]).coeff (x + 1) * (derivative Q).coeff (j - (x + 1)) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          rw [Finset.mem_range] at hx
          rw [coeff_derivative, ih (j - (x + 1) + 1) (by omega) (by omega), zero_mul, mul_zero]
      rw [Nat.sub_zero, h0c, one_mul, hrest, zero_add, ih j (by omega) (by omega), sub_zero,
        coeff_derivative, ← Nat.cast_add_one j] at hodej
      exact eq_zero_of_ne_zero_of_mul_right_eq_zero (by positivity : ((j + 1 : ℕ) : ℚ) ≠ 0) hodej

private lemma coeff_logPoly_comp_expPoly_sub_one {N : ℕ} (hN : 1 ≤ N) :
    ∀ k < N, ((logPoly N).comp (expPoly N - 1) - X).coeff k = 0 := by
  let E := expPoly N; let L := logPoly N; let E₁ := E - 1; let R := L.comp E₁ - X
  have hE1_0 : E₁.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, eval_sub, eval_one, eval_zero_expPoly hN, sub_self]
  have hR0 : R.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, eval_sub, eval_comp, ← coeff_zero_eq_eval_zero, hE1_0,
      eval_zero_logPoly, eval_X, sub_zero]
  have hmul : ∀ j < N - 1, (E * derivative R).coeff j = 0 := by
    have heq : E * derivative R = -(E * (-E₁) ^ (N - 1)) -
        monomial (N - 1) ((N - 1)! : ℚ)⁻¹ * (1 - (-E₁) ^ (N - 1)) := by
      have hLcomp : (1 + E₁) * (derivative L).comp E₁ = 1 - (-E₁) ^ (N - 1) := by
        simpa [add_comp, one_comp, X_comp, mul_comp, sub_comp, neg_comp, pow_comp] using
          congrArg (·.comp E₁) (one_add_X_mul_derivative_logPoly N)
      have hE1d : derivative E₁ = E - monomial (N - 1) ((N - 1)! : ℚ)⁻¹ := by
        rw [show derivative E₁ = derivative E by simp [E₁]]
        exact derivative_expPoly_sub_monomial hN
      calc E * derivative R = ((1 + E₁) * (derivative L).comp E₁) * derivative E₁ - E := by
            simp only [R, derivative_sub, derivative_comp, derivative_X, E₁]; ring
        _ = (1 - (-E₁) ^ (N - 1)) * (E - monomial (N - 1) ((N - 1)! : ℚ)⁻¹) - E := by
            rw [hLcomp, hE1d]
        _ = _ := by ring
    intro j hj; rw [heq, coeff_sub, coeff_neg]
    have h1 := coeff_mul_eq_zero_of_lt (q := E)
      (coeff_pow_eq_zero_of_lt (p := -E₁) (by simp [hE1_0]) (N - 1)) j hj
    rw [mul_comm] at h1
    have h2 := coeff_mul_eq_zero_of_lt (p := monomial (N - 1) ((N - 1)! : ℚ)⁻¹)
      (q := 1 - (-E₁) ^ (N - 1)) (fun i hi ↦ by simp [coeff_monomial, show N - 1 ≠ i by omega])
      j hj
    rw [h1, h2, neg_zero, sub_zero]
  exact fun k hk ↦ coeff_eq_zero_of_derivative_eq_zero hR0
    (coeff_eq_zero_of_mul_eq_zero
      (by rw [coeff_zero_eq_eval_zero]; exact eval_zero_expPoly hN) hmul) k (by omega)

private lemma coeff_logPoly_mul_lt {N : ℕ} (hN : 1 ≤ N) :
    let G₀ : ℚ[X][X] :=
      ((logPoly (2 * N)).map C).comp (C (X : ℚ[X]) + (1 + C (X : ℚ[X])) * (X : ℚ[X][X])) -
        C (logPoly N) - (logPoly N).map C
    ∀ k < N, ∀ i < N, (G₀.coeff k).coeff i = 0 := by
  intro G₀ k hk i hi
  let I : Ideal ℚ[X] := Ideal.span {(X : ℚ[X]) ^ N}
  let S := ℚ[X] ⧸ I; let π : ℚ[X] →+* S := Ideal.Quotient.mk I; let u : S := π X
  have huN : u ^ N = 0 := by
    rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let P : S[X] := (logPoly (2 * N)).map (algebraMap ℚ S)
  let Z : S[X] := C u + (1 + C u) * X; let G : S[X] := P.comp Z - C (P.eval u) - P
  have hπC : π.comp C = algebraMap ℚ S := by ext; rfl
  have hG0 : G.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, eval_sub, eval_sub, eval_comp, show Z.eval 0 = u by simp [Z],
      eval_C, sub_self, zero_sub, neg_eq_zero]
    dsimp only [P]
    rw [eval_map, ← map_zero (algebraMap ℚ S), eval₂_hom, eval_zero_logPoly, map_zero]
  have h1X_dG : ∀ j < N, ((1 + X) * derivative G).coeff j = 0 := by
    have hdP : (1 + X) * derivative P = 1 - (-X) ^ (2 * N - 1) := by
      simpa [P, derivative_map] using
        congrArg (map (algebraMap ℚ S)) (one_add_X_mul_derivative_logPoly (2 * N))
    have heq : (1 + X) * derivative G = (-X) ^ (2 * N - 1) - (-Z) ^ (2 * N - 1) := by
      have hdG : derivative G = (1 + C u) * (derivative P).comp Z - derivative P := by
        simp only [G, derivative_sub, derivative_comp, derivative_C, sub_zero]
        rw [show derivative Z = 1 + C u by simp [Z]]
      have hcomp := congrArg (·.comp Z) hdP
      simp only [mul_comp, add_comp, one_comp, X_comp, sub_comp, neg_comp, pow_comp] at hcomp
      calc (1 + X) * derivative G = (1 + Z) * (derivative P).comp Z - (1 + X) * derivative P := by
            rw [hdG, show 1 + Z = (1 + C u) * (1 + X) by dsimp [Z]; ring]; ring
        _ = (1 - (-Z) ^ (2 * N - 1)) - (1 - (-X) ^ (2 * N - 1)) := by rw [hcomp, hdP]
        _ = _ := by ring
    intro j hj
    rw [heq, coeff_sub, coeff_pow_eq_zero_of_lt (p := -X) (by simp) (2 * N - 1) j (by omega),
      zero_sub, neg_eq_zero, neg_pow, coeff_mul]
    have hZpow : ∀ m < N, (Z ^ (2 * N - 1)).coeff m = 0 := fun m hm ↦ by
      dsimp only [Z]; rw [_root_.add_pow (C u) ((1 + C u) * X) (2 * N - 1), finsetSum_coeff]
      refine Finset.sum_eq_zero fun r hr ↦ ?_; rw [Finset.mem_range] at hr
      by_cases hrN : N ≤ r
      · rw [← map_pow, show u ^ r = 0 by rw [← Nat.add_sub_of_le hrN, pow_add, huN, zero_mul],
          map_zero, zero_mul, zero_mul, coeff_zero]
      · rw [mul_comm (C u ^ r), mul_assoc]
        exact coeff_mul_eq_zero_of_lt (coeff_pow_eq_zero_of_lt (p := (1 + C u) * X)
          (by simp) (2 * N - 1 - r)) m (by omega)
    exact Finset.sum_eq_zero fun ab hab ↦ by
      rw [Finset.mem_antidiagonal] at hab; rw [hZpow ab.2 (by omega), mul_zero]
  have hG := coeff_eq_zero_of_derivative_eq_zero hG0
    (coeff_eq_zero_of_mul_eq_zero (by simp : (1 + X : S[X]).coeff 0 = 1) h1X_dG)
  have hPu : P.eval u = π (logPoly N) := by
    have hev : P.eval u = π ((logPoly (2 * N)).eval₂ C X) := by
      dsimp only [P, u]; rw [eval_map, ← hπC, ← hom_eval₂]
    rw [hev, eval₂_C_X]
    have hdvd : (X : ℚ[X]) ^ N ∣ logPoly (2 * N) - logPoly N := X_pow_dvd_of_forall_lt fun m hm ↦ by
      rw [coeff_sub, coeff_logPoly, coeff_logPoly]; simp [hm, show m < 2 * N by omega]
    have hzero : π (logPoly (2 * N) - logPoly N) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
    rw [map_sub] at hzero; exact sub_eq_zero.mp hzero
  have hGmap : π (G₀.coeff k) = G.coeff k := by
    rw [← coeff_map]; dsimp only [G₀, G]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
      map_C, map_X, map_comp, map_map, hπC]
    rw [hPu]; dsimp only [P, Z, u]
    rw [coeff_sub, coeff_sub, coeff_sub, coeff_sub, coeff_map, coeff_map,
      coeff_logPoly, coeff_logPoly]
    simp [hk, show k < 2 * N by omega]
  rw [hG k (by omega)] at hGmap
  exact coeff_eq_zero_of_X_pow_dvd
    (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hGmap)) i hi

end PolynomialODE

section ConvPolyHelpers

open Polynomial

private lemma eval₂_map_C_of_commute {S : Type*} [Ring S] (φ₁ : ℚ[X] →+* S) (b : S)
    (hb : ∀ p : ℚ[X], Commute (φ₁ p) b) (f : ℚ →+* S) (hf : ∀ q : ℚ, φ₁ (C q) = f q)
    (hfComm : ∀ q : ℚ, Commute (f q) b) (p : ℚ[X]) :
    Polynomial.eval₂RingHom' φ₁ b hb (p.map C) = Polynomial.eval₂ f b p := by
  let g : ℚ[X] →+* S := Polynomial.eval₂RingHom' f b hfComm
  change Polynomial.eval₂RingHom' φ₁ b hb (p.map C) = g p
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp only [Polynomial.map_add, map_add, h₁, h₂]
  | monomial m q =>
    rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, map_mul, map_mul, map_pow, map_pow]
    simp only [eval₂RingHom'_apply, eval₂_C, eval₂_X, hf, g]

private lemma eval₂_bivar_comp_of_commute {S : Type*} [Ring S] (φ₁ : ℚ[X] →+* S) (b : S)
    (hb : ∀ p : ℚ[X], Commute (φ₁ p) b) (f : ℚ →+* S) (hfC : ∀ q, φ₁ (C q) = f q)
    (a y : S) (ha : φ₁ X = a) (hy : y = a + (1 + a) * b)
    (hfComm : ∀ q : ℚ, Commute (f q) y) (p : ℚ[X]) :
    Polynomial.eval₂RingHom' φ₁ b hb ((p.map C).comp (C X + (1 + C X) * X)) =
      Polynomial.eval₂ f y p := by
  let g : ℚ[X] →+* S := Polynomial.eval₂RingHom' f y hfComm
  change Polynomial.eval₂RingHom' φ₁ b hb ((p.map C).comp (C X + (1 + C X) * X)) = g p
  have hZ : Polynomial.eval₂RingHom' φ₁ b hb (C X + (1 + C X) * X) = y := by
    simp [ha, hy]
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp only [Polynomial.map_add, add_comp, map_add, h₁, h₂]
  | monomial m q =>
    rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, mul_comp, C_comp, pow_comp, X_comp, map_mul, map_mul, map_pow, map_pow]
    simp only [eval₂RingHom'_apply, eval₂_C, eval₂_X, hfC, hZ, g]

variable {R H A : Type*} [CommRing R] [CommRing H] [Bialgebra R H] [CommRing A] [Algebra R A]

private lemma ofConv_nsmul (m : ℕ) (g : WithConv (H →ₗ[R] A)) (x : H) :
    (m • g).ofConv x = m • g.ofConv x := by
  induction m with
  | zero => simp | succ m ih => rw [succ_nsmul, succ_nsmul, ofConv_add, LinearMap.add_apply, ih]

private lemma ofConv_nsmul_tensor (m : ℕ) (g : WithConv (H ⊗[R] H →ₗ[R] A)) (t : H ⊗[R] H) :
    (m • g).ofConv t = m • g.ofConv t := by
  induction m with
  | zero => simp | succ m ih => rw [succ_nsmul, succ_nsmul, ofConv_add, LinearMap.add_apply, ih]

private lemma mulTensor_pow_left {g : WithConv (H →ₗ[R] A)} :
    ∀ j : ℕ, (mulTensor g (1 : WithConv (H →ₗ[R] A))) ^ j = mulTensor (g ^ j) 1
  | 0 => ofConv_injective (_root_.TensorProduct.ext' fun _ _ ↦ by simp [mul_comm])
  | j + 1 => by rw [pow_succ, mulTensor_pow_left j, mulTensor_convMul, ← pow_succ, one_mul]

private lemma mulTensor_pow_right {g : WithConv (H →ₗ[R] A)} :
    ∀ j : ℕ, (mulTensor (1 : WithConv (H →ₗ[R] A)) g) ^ j = mulTensor 1 (g ^ j)
  | 0 => ofConv_injective (_root_.TensorProduct.ext' fun _ _ ↦ by simp [mul_comm])
  | j + 1 => by rw [pow_succ, mulTensor_pow_right j, mulTensor_convMul, ← pow_succ, one_mul]

private lemma mulTensor_sum_left (s : Finset ℕ) (f : ℕ → WithConv (H →ₗ[R] A)) :
    mulTensor (∑ k ∈ s, f k) (1 : WithConv (H →ₗ[R] A)) = ∑ k ∈ s, mulTensor (f k) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert k s hk ih => simp [Finset.sum_insert hk, ih]

private lemma mulTensor_sum_right (s : Finset ℕ) (f : ℕ → WithConv (H →ₗ[R] A)) :
    mulTensor (1 : WithConv (H →ₗ[R] A)) (∑ k ∈ s, f k) = ∑ k ∈ s, mulTensor 1 (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert k s hk ih => simp [Finset.sum_insert hk, ih]

private lemma mulTensor_smul_left (c : A) (g : WithConv (H →ₗ[R] A)) :
    mulTensor (c • g) (1 : WithConv (H →ₗ[R] A)) = c • mulTensor g 1 :=
  ofConv_injective (_root_.TensorProduct.ext' fun u v ↦ by
    rw [mulTensor_apply_tmul, ofConv_smul, LinearMap.smul_apply, ofConv_smul, LinearMap.smul_apply,
      mulTensor_apply_tmul, smul_mul_assoc])

private lemma mulTensor_smul_right (c : A) (g : WithConv (H →ₗ[R] A)) :
    mulTensor (1 : WithConv (H →ₗ[R] A)) (c • g) = c • mulTensor 1 g :=
  ofConv_injective (_root_.TensorProduct.ext' fun u v ↦ by
    rw [mulTensor_apply_tmul, ofConv_smul, LinearMap.smul_apply, ofConv_smul, LinearMap.smul_apply,
      mulTensor_apply_tmul, mul_smul_comm])

private lemma mulCoalgHom_convPrecomp_smul (a : A) (f : WithConv (H →ₗ[R] A)) :
    (Bialgebra.mulCoalgHom R H).convPrecomp (a • f) =
      a • (Bialgebra.mulCoalgHom R H).convPrecomp f :=
  WithConv.ext (LinearMap.smul_comp a f.ofConv _)

private lemma mulCoalgHom_convPrecomp_apply (g : WithConv (H →ₗ[R] A)) (x y : H) :
    ((Bialgebra.mulCoalgHom R H).convPrecomp g).ofConv (x ⊗ₜ[R] y) = g.ofConv (x * y) := rfl

private lemma logConvLinear_mul_Φ_eq (φ : CharacterGroup R H A) :
    let δ := toConv (augCharLinear φ)
    let a : WithConv (H ⊗[R] H →ₗ[R] A) := mulTensor δ 1
    let b : WithConv (H ⊗[R] H →ₗ[R] A) := mulTensor 1 δ
    (Bialgebra.mulCoalgHom R H).convPrecomp δ = a + (1 + a) * b := by
  intro δ a b
  have hmul : (Bialgebra.mulCoalgHom R H).convPrecomp (toConv φ.ofConv.toLinearMap) =
      mulTensor (1 + δ) (1 + δ) := by
    have h1 : (Bialgebra.mulCoalgHom R H).convPrecomp (toConv φ.ofConv.toLinearMap) =
        toConv (φ.ofConv.toLinearMap ∘ₗ LinearMap.mul' R H) := rfl
    rw [h1, AlgHom.toConv_toLinearMap_comp_mul']
    simp [δ, toConv_augCharLinear]
  have hmul1 : (1 : WithConv (H ⊗[R] H →ₗ[R] A)) = mulTensor 1 1 :=
    ofConv_injective (_root_.TensorProduct.ext' fun _ _ ↦ by simp [mul_comm])
  have hmul_ab : a * b = mulTensor δ δ := by
    dsimp [a, b]; rw [mulTensor_convMul, mul_one, one_mul]
  rw [show δ = toConv φ.ofConv.toLinearMap - 1 from toConv_augCharLinear φ,
    map_sub, map_one, hmul, hmul1]
  simp only [mulTensor_add_left, mulTensor_add_right]
  rw [← hmul1, ← hmul_ab]; change _ = a + (1 + a) * b; rw [add_mul, one_mul, add_assoc,
    add_sub_cancel_left]

variable [Algebra ℚ A]

private noncomputable def ratConvHom (C : Type*) [AddCommMonoid C] [Module R C] [Coalgebra R C] :
    ℚ →+* WithConv (C →ₗ[R] A) :=
  (algebraMap A (WithConv (C →ₗ[R] A))).comp (algebraMap ℚ A)

private lemma ratConvHom_mul (C : Type*) [AddCommMonoid C] [Module R C] [Coalgebra R C]
    (q : ℚ) (g : WithConv (C →ₗ[R] A)) :
    ratConvHom C q * g = (algebraMap ℚ A q) • g :=
  (Algebra.smul_def (algebraMap ℚ A q) g).symm

private lemma ratConvHom_commute (C : Type*) [AddCommMonoid C] [Module R C] [Coalgebra R C]
    (q : ℚ) (g : WithConv (C →ₗ[R] A)) :
    Commute (ratConvHom C q) g :=
  Algebra.commutes (algebraMap ℚ A q) g

private lemma eval₂_comp_conv (x : WithConv (H →ₗ[R] A)) (p q : ℚ[X]) :
    Polynomial.eval₂ (ratConvHom H) x (p.comp q) =
      Polynomial.eval₂ (ratConvHom H) (Polynomial.eval₂ (ratConvHom H) x q) p := by
  let ψ : ℚ[X] →+* WithConv (H →ₗ[R] A) :=
    Polynomial.eval₂RingHom' (ratConvHom H) x (fun r ↦ ratConvHom_commute H r x)
  have hmul : ∀ p₁ p₂ : ℚ[X], Polynomial.eval₂ (ratConvHom H) x (p₁ * p₂) =
      Polynomial.eval₂ (ratConvHom H) x p₁ * Polynomial.eval₂ (ratConvHom H) x p₂ :=
    fun p₁ p₂ ↦ ψ.map_mul p₁ p₂
  have hpow : ∀ n : ℕ, Polynomial.eval₂ (ratConvHom H) x (q ^ n) =
      Polynomial.eval₂ (ratConvHom H) x q ^ n := fun n ↦ ψ.map_pow q n
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp [Polynomial.add_comp, Polynomial.eval₂_add, h₁, h₂]
  | monomial n r =>
    nth_rw 1 [← Polynomial.C_mul_X_pow_eq_monomial]
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      hmul, Polynomial.eval₂_C, hpow, Polynomial.eval₂_monomial, ratConvHom_mul]

private lemma eval₂_convSeriesPoly {C : Type*} [AddCommMonoid C] [Module R C] [Coalgebra R C]
    (c : ℕ → ℚ) (g : WithConv (C →ₗ[R] A)) (M : ℕ) :
    Polynomial.eval₂ (ratConvHom C) g (∑ k ∈ Finset.range M, Polynomial.monomial k (c k)) =
      ∑ k ∈ Finset.range M, (algebraMap ℚ A (c k)) • (g ^ k) := by
  simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial, ratConvHom_mul]

private lemma eval₂_expPoly (f : H →ₗ[R] A) (N : ℕ) :
    Polynomial.eval₂ (ratConvHom H) (toConv f) (expPoly N) =
      ∑ k ∈ Finset.range N, (algebraMap ℚ A (k ! : ℚ)⁻¹) • (toConv f ^ k) :=
  eval₂_convSeriesPoly (fun k ↦ (k ! : ℚ)⁻¹) (toConv f) N

private lemma eval₂_logPoly (f : H →ₗ[R] A) (N : ℕ) :
    Polynomial.eval₂ (ratConvHom H) (toConv f) (logPoly N) =
      ∑ k ∈ Finset.range N, (algebraMap ℚ A (logCoeff k)) • (toConv f ^ k) :=
  eval₂_convSeriesPoly logCoeff (toConv f) N

end ConvPolyHelpers

section ExpLog

open Polynomial

variable {R H A : Type*} [CommRing R] [CommRing H] [Bialgebra R H]
  (ℬ : ℕ → Submodule R H) [GradedAlgebra ℬ] [CommRing A] [Algebra R A] [Algebra ℚ A]

/-- Finite `M`-term convolution series `∑_{k < M} c k • (toConv f) ^ k`. -/
noncomputable def convSeriesTrunc (c : ℕ → ℚ) (f : H →ₗ[R] A) (M : ℕ) :
    WithConv (H →ₗ[R] A) :=
  ∑ k ∈ Finset.range M, (algebraMap ℚ A (c k)) • (toConv f ^ k)

private lemma convSeriesTrunc_eq_sum (c : ℕ → ℚ) (f : H →ₗ[R] A) (M : ℕ) :
    convSeriesTrunc c f M = ∑ k ∈ Finset.range M, (algebraMap ℚ A (c k)) • (toConv f ^ k) := rfl

/-- Truncated convolution series `∑ c k • f^{* k}` on a graded bialgebra `(H, ℬ)`. -/
noncomputable def convSeries (c : ℕ → ℚ) (f : H →ₗ[R] A) : H →ₗ[R] A :=
  (DirectSum.toModule R ℕ A (fun n ↦ (convSeriesTrunc c f (n + 1)).ofConv ∘ₗ (ℬ n).subtype)) ∘ₗ
    (DirectSum.decomposeAlgEquiv ℬ).toAlgHom.toLinearMap

/-- The convolution exponential linear map `∑_{k ≥ 0} (1 / k!) • f^{* k}` on `(H, ℬ)`. -/
noncomputable def expConvLinear (f : H →ₗ[R] A) : H →ₗ[R] A :=
  convSeries ℬ (fun k ↦ (k ! : ℚ)⁻¹) f

private lemma convSeries_apply_of_mem_grade (c : ℕ → ℚ) (f : H →ₗ[R] A) {n : ℕ} {h : H}
    (hh : h ∈ ℬ n) : convSeries ℬ c f h = (convSeriesTrunc c f (n + 1)).ofConv h := by
  rw [convSeries, LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgEquiv.coe_toAlgHom,
    DirectSum.decomposeAlgEquiv_apply, DirectSum.decompose_of_mem ℬ hh, ← DirectSum.lof_eq_of R,
    DirectSum.toModule_lof, LinearMap.comp_apply, Submodule.coe_subtype]

/-- Evaluation of `PaperLib.ConnesKreimer.expConvLinear ℬ f` on a homogeneous element `h ∈ ℬ n`. -/
theorem expConvLinear_apply_of_mem_grade (f : H →ₗ[R] A) {n : ℕ} {h : H} (hh : h ∈ ℬ n) :
    expConvLinear ℬ f h = (convSeriesTrunc (fun k ↦ (k ! : ℚ)⁻¹) f (n + 1)).ofConv h :=
  convSeries_apply_of_mem_grade ℬ _ f hh

variable [Bialgebra.IsConnectedGraded R ℬ]

private lemma convSeries_eq_sum_range_of_mem {c : ℕ → ℚ} {f : H →ₗ[R] A} (hf1 : f 1 = 0)
    {n M : ℕ} {h : H} (hh : h ∈ ℬ n) (hnM : n + 1 ≤ M) :
    (convSeriesTrunc c f (n + 1)).ofConv h = (convSeriesTrunc c f M).ofConv h := by
  rw [convSeriesTrunc, convSeriesTrunc, ofConv_sum, ofConv_sum, LinearMap.sum_apply,
    LinearMap.sum_apply]
  refine Finset.sum_subset (Finset.range_mono hnM) fun k _ hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [ofConv_smul, LinearMap.smul_apply, Bialgebra.convPow_eq_zero_of_mem_grade (ℬ := ℬ) hf1 hk hh,
    smul_zero]

private lemma convSeries_apply_eq_sum_range {c : ℕ → ℚ} {f : H →ₗ[R] A} (hf1 : f 1 = 0) {h : H}
    {M : ℕ} (hM : Bialgebra.gradeBound ℬ h ≤ M) :
    convSeries ℬ c f h = (convSeriesTrunc c f M).ofConv h := by
  classical
  rw [← DirectSum.sum_support_decompose ℬ h, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [convSeries_apply_of_mem_grade ℬ c f (DirectSum.decompose ℬ h n).2,
    convSeries_eq_sum_range_of_mem ℬ hf1 (DirectSum.decompose ℬ h n).2
      ((Bialgebra.lt_gradeBound_of_mem_support ℬ hn).trans_le hM)]

/-- Truncated sum formula for `expConvLinear ℬ f h` whenever `f 1 = 0` and `M ≥ gradeBound ℬ h`. -/
theorem expConvLinear_apply_eq_sum_range {f : H →ₗ[R] A} (hf1 : f 1 = 0) {h : H} {M : ℕ}
    (hM : Bialgebra.gradeBound ℬ h ≤ M) :
    expConvLinear ℬ f h =
      ∑ k ∈ Finset.range M, (algebraMap ℚ A (k ! : ℚ)⁻¹) • (toConv f ^ k).ofConv h := by
  rw [expConvLinear, convSeries_apply_eq_sum_range ℬ hf1 hM, convSeriesTrunc, ofConv_sum,
    LinearMap.sum_apply]; simp only [ofConv_smul, LinearMap.smul_apply]

/-- On `h ∈ ℬ n`, `expConvLinear ℬ f h` equals the `M`-term sum for any `M > n` if `f 1 = 0`. -/
theorem expConvLinear_apply_eq_sum_range_of_mem_grade {f : H →ₗ[R] A} (hf1 : f 1 = 0)
    {n M : ℕ} {h : H} (hh : h ∈ ℬ n) (hnM : n < M) :
    expConvLinear ℬ f h =
      ∑ k ∈ Finset.range M, (algebraMap ℚ A (k ! : ℚ)⁻¹) • (toConv f ^ k).ofConv h := by
  rw [expConvLinear_apply_of_mem_grade ℬ f hh,
    convSeries_eq_sum_range_of_mem ℬ hf1 hh (Nat.succ_le_of_lt hnM), convSeriesTrunc, ofConv_sum,
    LinearMap.sum_apply]; simp only [ofConv_smul, LinearMap.smul_apply]

private lemma expConv_sum_mul_identity (N : ℕ) (a b : ℕ → A)
    (ha : ∀ i ≥ N, a i = 0) (hb : ∀ j ≥ N, b j = 0) :
    ∑ k ∈ Finset.range (2 * N + 1), (algebraMap ℚ A (k ! : ℚ)⁻¹) •
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℕ) • (a j * b (k - j)) =
      (∑ i ∈ Finset.range N, (algebraMap ℚ A (i ! : ℚ)⁻¹) • a i) *
        (∑ j ∈ Finset.range N, (algebraMap ℚ A (j ! : ℚ)⁻¹) • b j) := by
  let P : A[X] := ∑ i ∈ Finset.range N, Polynomial.monomial i ((algebraMap ℚ A (i ! : ℚ)⁻¹) • a i)
  let Q : A[X] := ∑ j ∈ Finset.range N, Polynomial.monomial j ((algebraMap ℚ A (j ! : ℚ)⁻¹) • b j)
  have hP : ∀ i, P.coeff i = (algebraMap ℚ A (i ! : ℚ)⁻¹) • a i := fun i ↦ by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hi <;> [rfl; rw [ha i (not_lt.mp hi), smul_zero]]
  have hQ : ∀ j, Q.coeff j = (algebraMap ℚ A (j ! : ℚ)⁻¹) • b j := fun j ↦ by
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hj <;> [rfl; rw [hb j (not_lt.mp hj), smul_zero]]
  have hPQ : ∀ k, (P * Q).coeff k = (algebraMap ℚ A (k ! : ℚ)⁻¹) •
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℕ) • (a j * b (k - j)) := fun k ↦ by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ P.coeff i * Q.coeff j), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range, Nat.lt_succ_iff] at hj
    rw [hP j, hQ (k - j), smul_eq_mul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
    have hfac : (k ! : ℚ)⁻¹ * (k.choose j : ℚ) = (j ! : ℚ)⁻¹ * ((k - j)! : ℚ)⁻¹ := by
      have hq : (k.choose j : ℚ) * (j ! : ℚ) * ((k - j)! : ℚ) = (k ! : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
      field_simp; linarith
    have hfacA := congrArg (algebraMap ℚ A) hfac; rw [map_mul, map_mul, map_natCast] at hfacA
    calc ((algebraMap ℚ A) (j ! : ℚ)⁻¹ * a j) * ((algebraMap ℚ A) ((k - j)! : ℚ)⁻¹ * b (k - j))
        = ((algebraMap ℚ A) (j ! : ℚ)⁻¹ * (algebraMap ℚ A) ((k - j)! : ℚ)⁻¹) *
            (a j * b (k - j)) := by ring
      _ = ((algebraMap ℚ A) (k ! : ℚ)⁻¹ * (k.choose j : A)) * (a j * b (k - j)) := by rw [← hfacA]
      _ = _ := by ring
  have hdeg : (P * Q).natDegree < 2 * N + 1 := by
    cases N with
    | zero => simp [P]
    | succ N' =>
      have hPd : P.natDegree ≤ N' := (Polynomial.natDegree_sum_le _ _).trans
        (Finset.sup_le fun i hi ↦ (Polynomial.natDegree_monomial_le _).trans
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      have hQd : Q.natDegree ≤ N' := (Polynomial.natDegree_sum_le _ _).trans
        (Finset.sup_le fun j hj ↦ (Polynomial.natDegree_monomial_le _).trans
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      exact (Polynomial.natDegree_mul_le.trans (add_le_add hPd hQd)).trans_lt (by omega)
  have heval : (P * Q).eval 1 = ∑ k ∈ Finset.range (2 * N + 1), (P * Q).coeff k := by
    rw [Polynomial.eval_eq_sum_range' hdeg]; simp
  calc _ = ∑ k ∈ Finset.range (2 * N + 1), (P * Q).coeff k :=
        Finset.sum_congr rfl fun k _ ↦ (hPQ k).symm
    _ = (P * Q).eval 1 := heval.symm
    _ = P.eval 1 * Q.eval 1 := Polynomial.eval_mul
    _ = _ := by simp [P, Q, Polynomial.eval_finsetSum]

/-- The convolution exponential `expConv ℬ Z` of an infinitesimal character `Z`, as a genuine
multiplicative unital character `CharacterGroup R H A`. -/
noncomputable def expConv (Z : InfinitesimalChar R H A) : CharacterGroup R H A :=
  toConv <| AlgHom.ofLinearMap (expConvLinear ℬ (infCharEval Z))
    (by
      rw [expConvLinear_apply_eq_sum_range_of_mem_grade ℬ (infCharEval_one Z)
        SetLike.GradedOne.one_mem (n := 0) (M := 1) Nat.zero_lt_one]; simp)
    fun x y ↦ by
      let f := infCharEval Z; let F := toConv f
      let L : WithConv (H ⊗[R] H →ₗ[R] A) := mulTensor F 1
      let R_ : WithConv (H ⊗[R] H →ₗ[R] A) := mulTensor 1 F
      have hcomm : Commute L R_ := by
        dsimp [L, R_]; rw [Commute, SemiconjBy, mulTensor_convMul, mulTensor_convMul, mul_one,
          one_mul]
      let N := max (Bialgebra.gradeBound ℬ x)
        (max (Bialgebra.gradeBound ℬ y) (Bialgebra.gradeBound ℬ (x * y)))
      have hxN : Bialgebra.gradeBound ℬ x ≤ N := le_max_left _ _
      have hyN : Bialgebra.gradeBound ℬ y ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
      have hxy : Bialgebra.gradeBound ℬ (x * y) ≤ N :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hxyN : Bialgebra.gradeBound ℬ (x * y) ≤ 2 * N + 1 := hxy.trans (by omega)
      have hpre : (Bialgebra.mulCoalgHom R H).convPrecomp F = L + R_ := by
        have h1 : (Bialgebra.mulCoalgHom R H).convPrecomp F =
            toConv (f ∘ₗ LinearMap.mul' R H) := rfl
        rw [h1, toConv_infCharEval_comp_mul', add_comm]
      have hLHS : expConvLinear ℬ f (x * y) =
          ∑ k ∈ Finset.range (2 * N + 1), (algebraMap ℚ A (k ! : ℚ)⁻¹) •
            ((L + R_) ^ k).ofConv (x ⊗ₜ[R] y) := by
        rw [expConvLinear_apply_eq_sum_range ℬ (infCharEval_one Z) hxyN]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
        have hpow : (Bialgebra.mulCoalgHom R H).convPrecomp (F ^ k) = (L + R_) ^ k := by
          rw [map_pow, hpre]
        exact congrArg (fun g : WithConv (H ⊗[R] H →ₗ[R] A) ↦ g.ofConv (x ⊗ₜ[R] y)) hpow
      rw [hLHS]
      have hbinom : ∀ k : ℕ, (algebraMap ℚ A (k ! : ℚ)⁻¹) • ((L + R_) ^ k).ofConv (x ⊗ₜ[R] y) =
          (algebraMap ℚ A (k ! : ℚ)⁻¹) • ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℕ) • ((F ^ j).ofConv x * (F ^ (k - j)).ofConv y) := fun k ↦ by
        rw [hcomm.add_pow, ofConv_sum, LinearMap.sum_apply]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← (Nat.cast_commute (k.choose j) _).eq, ← nsmul_eq_mul, ofConv_nsmul_tensor,
          mulTensor_pow_left, mulTensor_pow_right, mulTensor_convMul, mul_one, one_mul,
          mulTensor_apply_tmul]
      simp_rw [hbinom]
      rw [expConv_sum_mul_identity N (fun i ↦ (F ^ i).ofConv x) (fun j ↦ (F ^ j).ofConv y)
        (fun i hi ↦ Bialgebra.convPow_eq_zero_of_le (ℬ := ℬ) (infCharEval_one Z) (hxN.trans hi))
        (fun j hj ↦ Bialgebra.convPow_eq_zero_of_le (ℬ := ℬ) (infCharEval_one Z) (hyN.trans hj)),
        expConvLinear_apply_eq_sum_range ℬ (infCharEval_one Z) hxN,
        expConvLinear_apply_eq_sum_range ℬ (infCharEval_one Z) hyN]

/-- Definitional unfolding of `PaperLib.ConnesKreimer.expConv`. -/
theorem expConv_def (Z : InfinitesimalChar R H A) (h : H) :
    (expConv ℬ Z).ofConv h = expConvLinear ℬ (infCharEval Z) h := by rfl

/-- Finite sum formula for `expConv ℬ Z` above `PaperLib.Bialgebra.gradeBound ℬ h`. -/
theorem expConv_apply_eq_sum_range (Z : InfinitesimalChar R H A) {h : H} {M : ℕ}
    (hM : Bialgebra.gradeBound ℬ h ≤ M) :
    (expConv ℬ Z).ofConv h =
      ∑ k ∈ Finset.range M,
        (algebraMap ℚ A (k ! : ℚ)⁻¹) • (toConv (infCharEval Z) ^ k).ofConv h :=
  expConvLinear_apply_eq_sum_range ℬ (infCharEval_one Z) hM

/-- Finite sum formula for `expConv ℬ Z` on `h ∈ ℬ n` for any `M > n`. -/
theorem expConv_apply_eq_sum_range_of_mem_grade (Z : InfinitesimalChar R H A) {n M : ℕ}
    {h : H} (hh : h ∈ ℬ n) (hnM : n < M) :
    (expConv ℬ Z).ofConv h =
      ∑ k ∈ Finset.range M,
        (algebraMap ℚ A (k ! : ℚ)⁻¹) • (toConv (infCharEval Z) ^ k).ofConv h :=
  expConvLinear_apply_eq_sum_range_of_mem_grade ℬ (infCharEval_one Z) hh hnM

/-- `expConv ℬ 0 = 1`. -/
@[simp] theorem expConv_zero : expConv ℬ (0 : InfinitesimalChar R H A) = 1 := by
  refine WithConv.ofConv_injective (AlgHom.ext fun h ↦ ?_)
  rw [expConv_apply_eq_sum_range ℬ 0 (le_refl _)]
  have h1 : (1 : CharacterGroup R H A).ofConv h = (1 : WithConv (H →ₗ[R] A)).ofConv h := by simp
  rw [h1, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0; obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hinf0 : infCharEval (0 : InfinitesimalChar R H A) = 0 := map_zero _
    rw [hinf0, toConv_zero, zero_pow (Nat.succ_ne_zero k'), ofConv_zero, LinearMap.zero_apply,
      smul_zero]
  · exact fun h0 ↦ absurd (Finset.mem_range.mpr (Bialgebra.gradeBound_pos ℬ h)) h0

/-- **Baker--Campbell--Hausdorff commutation special case**: if `⁅Z₁, Z₂⁆ = 0`, then
`expConv ℬ (Z₁ + Z₂) = expConv ℬ Z₁ * expConv ℬ Z₂`. -/
theorem expConv_add_of_commute {Z₁ Z₂ : InfinitesimalChar R H A} (hcomm : ⁅Z₁, Z₂⁆ = 0) :
    expConv ℬ (Z₁ + Z₂) = expConv ℬ Z₁ * expConv ℬ Z₂ := by
  have hc : Commute (toConv (infCharEval Z₁)) (toConv (infCharEval Z₂)) := by
    have hbr := toConv_infCharEval_bracket Z₁ Z₂
    rw [hcomm, map_zero, toConv_zero] at hbr; exact sub_eq_zero.mp hbr.symm
  refine WithConv.ofConv_injective (AlgHom.ext fun h ↦ ?_)
  let 𝓡 := Coalgebra.Repr.arbitrary R h
  let N := max (Bialgebra.gradeBound ℬ h) (𝓡.index.sup fun idx ↦
    max (Bialgebra.gradeBound ℬ (𝓡.left idx)) (Bialgebra.gradeBound ℬ (𝓡.right idx)))
  have hN0 : Bialgebra.gradeBound ℬ h ≤ N := le_max_left _ _
  have hN2 : Bialgebra.gradeBound ℬ h ≤ 2 * N + 1 := hN0.trans (by omega)
  rw [expConv_apply_eq_sum_range ℬ (Z₁ + Z₂) hN2, map_add, toConv_add]
  have hterm : ∀ k : ℕ, (algebraMap ℚ A (k ! : ℚ)⁻¹) •
        ((toConv (infCharEval Z₁) + toConv (infCharEval Z₂)) ^ k).ofConv h =
      ∑ idx ∈ 𝓡.index, (algebraMap ℚ A (k ! : ℚ)⁻¹) •
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℕ) •
          ((toConv (infCharEval Z₁) ^ j).ofConv (𝓡.left idx) *
            (toConv (infCharEval Z₂) ^ (k - j)).ofConv (𝓡.right idx)) := fun k ↦ by
    rw [hc.add_pow k, ofConv_sum, LinearMap.sum_apply, Finset.smul_sum]
    have hconv : ∀ j : ℕ, (toConv (infCharEval Z₁) ^ j * toConv (infCharEval Z₂) ^ (k - j) *
          (k.choose j : WithConv (H →ₗ[R] A))).ofConv h =
        ∑ idx ∈ 𝓡.index, (k.choose j : ℕ) • ((toConv (infCharEval Z₁) ^ j).ofConv (𝓡.left idx) *
          (toConv (infCharEval Z₂) ^ (k - j)).ofConv (𝓡.right idx)) := fun j ↦ by
      rw [← (Nat.cast_commute (k.choose j) _).eq, ← nsmul_eq_mul, ofConv_nsmul,
        𝓡.convMul_apply, Finset.smul_sum]
    simp_rw [hconv]
    have hswap : ∑ x ∈ Finset.range (k + 1), (algebraMap ℚ A (k ! : ℚ)⁻¹) •
          ∑ idx ∈ 𝓡.index, (k.choose x : ℕ) •
            ((toConv (infCharEval Z₁) ^ x).ofConv (𝓡.left idx) *
              (toConv (infCharEval Z₂) ^ (k - x)).ofConv (𝓡.right idx)) =
        ∑ idx ∈ 𝓡.index, ∑ x ∈ Finset.range (k + 1), (algebraMap ℚ A (k ! : ℚ)⁻¹) •
          (k.choose x : ℕ) • ((toConv (infCharEval Z₁) ^ x).ofConv (𝓡.left idx) *
            (toConv (infCharEval Z₂) ^ (k - x)).ofConv (𝓡.right idx)) := by
      simp_rw [Finset.smul_sum]; exact Finset.sum_comm
    rw [hswap]; refine Finset.sum_congr rfl fun idx _ ↦ by rw [← Finset.smul_sum]
  simp_rw [hterm]; rw [Finset.sum_comm]
  have hleft : ∀ idx ∈ 𝓡.index, Bialgebra.gradeBound ℬ (𝓡.left idx) ≤ N := fun idx hi ↦
    (le_max_left _ _).trans ((Finset.le_sup (f := fun i ↦ max (Bialgebra.gradeBound ℬ (𝓡.left i))
      (Bialgebra.gradeBound ℬ (𝓡.right i))) hi).trans (le_max_right _ _))
  have hright : ∀ idx ∈ 𝓡.index, Bialgebra.gradeBound ℬ (𝓡.right idx) ≤ N := fun idx hi ↦
    (le_max_right _ _).trans ((Finset.le_sup (f := fun i ↦ max (Bialgebra.gradeBound ℬ (𝓡.left i))
      (Bialgebra.gradeBound ℬ (𝓡.right i))) hi).trans (le_max_right _ _))
  have hprod : ∀ idx ∈ 𝓡.index,
      ∑ k ∈ Finset.range (2 * N + 1), (algebraMap ℚ A (k ! : ℚ)⁻¹) •
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℕ) •
          ((toConv (infCharEval Z₁) ^ j).ofConv (𝓡.left idx) *
            (toConv (infCharEval Z₂) ^ (k - j)).ofConv (𝓡.right idx)) =
        (expConv ℬ Z₁).ofConv (𝓡.left idx) * (expConv ℬ Z₂).ofConv (𝓡.right idx) := fun idx hi ↦ by
    rw [expConv_sum_mul_identity N
      (fun j ↦ (toConv (infCharEval Z₁) ^ j).ofConv (𝓡.left idx))
      (fun j ↦ (toConv (infCharEval Z₂) ^ j).ofConv (𝓡.right idx))
      (fun i hi' ↦ Bialgebra.convPow_eq_zero_of_le (ℬ := ℬ) (infCharEval_one Z₁)
        ((hleft idx hi).trans hi'))
      (fun j hj' ↦ Bialgebra.convPow_eq_zero_of_le (ℬ := ℬ) (infCharEval_one Z₂)
        ((hright idx hi).trans hj')),
      ← expConv_apply_eq_sum_range ℬ Z₁ (hleft idx hi),
      ← expConv_apply_eq_sum_range ℬ Z₂ (hright idx hi)]
  rw [Finset.sum_congr rfl hprod]
  change _ = (toConv (expConv ℬ Z₁).ofConv.toLinearMap *
    toConv (expConv ℬ Z₂).ofConv.toLinearMap).ofConv h
  rw [𝓡.convMul_apply]; rfl

private lemma logConvLinear_mul_G0 {N : ℕ} (hN1 : 1 ≤ N) {x y : H}
    {δ : WithConv (H →ₗ[R] A)} (hδ1 : δ.ofConv 1 = 0)
    (hxN : Bialgebra.gradeBound ℬ x ≤ N) (hyN : Bialgebra.gradeBound ℬ y ≤ N)
    (φ₁ : ℚ[X] →+* WithConv (H ⊗[R] H →ₗ[R] A))
    (hφ₁ : ∀ i q, φ₁ (Polynomial.monomial i q) =
      (algebraMap ℚ A q) • mulTensor (δ ^ i) (1 : WithConv (H →ₗ[R] A)))
    (φ₂ : ℚ[X][X] →+* WithConv (H ⊗[R] H →ₗ[R] A))
    (hφ₂ : ∀ k p, φ₂ (Polynomial.monomial k p) =
      φ₁ p * mulTensor (1 : WithConv (H →ₗ[R] A)) (δ ^ k)) :
    (φ₂ (((logPoly (2 * N)).map C).comp (C X + (1 + C X) * X) -
      C (logPoly N) - (logPoly N).map C)).ofConv (x ⊗ₜ[R] y) = 0 := by
  let G₀ : ℚ[X][X] := ((logPoly (2 * N)).map C).comp (C X + (1 + C X) * X) -
    C (logPoly N) - (logPoly N).map C
  suffices h : (φ₂ G₀).ofConv (x ⊗ₜ[R] y) = 0 from h
  rw [G₀.as_sum_support, map_sum, ofConv_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hmon : monomial k (G₀.coeff k) = ∑ i ∈ (G₀.coeff k).support,
      monomial k (monomial i ((G₀.coeff k).coeff i)) := by
    conv_lhs => rw [(G₀.coeff k).as_sum_support]
    rw [map_sum]
  rw [hmon, map_sum, ofConv_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hterm : φ₂ (monomial k (monomial i ((G₀.coeff k).coeff i))) =
      (algebraMap ℚ A ((G₀.coeff k).coeff i)) • mulTensor (δ ^ i) (δ ^ k) := by
    rw [hφ₂, hφ₁, smul_mul_assoc, mulTensor_convMul, mul_one, one_mul]
  rw [hterm, ofConv_smul, LinearMap.smul_apply, mulTensor_apply_tmul]
  by_cases hkN : k < N
  · by_cases hiN : i < N
    · rw [coeff_logPoly_mul_lt hN1 k hkN i hiN, map_zero, zero_smul]
    · rw [Bialgebra.convPow_eq_zero_of_le (ℬ := ℬ) hδ1 (hxN.trans (not_lt.mp hiN)),
        zero_mul, smul_zero]
  · rw [Bialgebra.convPow_eq_zero_of_le (ℬ := ℬ) hδ1 (hyN.trans (not_lt.mp hkN)),
      mul_zero, smul_zero]

/-- The truncated logarithmic convolution series of `augCharLinear φ` satisfies the
infinitesimal character Leibniz rule on `(H, ℬ)`. -/
theorem logConvLinear_mul (φ : CharacterGroup R H A) (x y : H) :
    convSeries ℬ logCoeff (augCharLinear φ) (x * y) =
      algebraMap R A (Coalgebra.counit (R := R) x) * convSeries ℬ logCoeff (augCharLinear φ) y +
        algebraMap R A (Coalgebra.counit (R := R) y) *
          convSeries ℬ logCoeff (augCharLinear φ) x := by
  let δ := toConv (augCharLinear φ); have hδ1 : δ.ofConv 1 = 0 := augCharLinear_one φ
  let a : WithConv (H ⊗[R] H →ₗ[R] A) := mulTensor δ 1
  let b : WithConv (H ⊗[R] H →ₗ[R] A) := mulTensor 1 δ
  have hab : Commute a b := by
    dsimp [a, b]; rw [Commute, SemiconjBy, mulTensor_convMul, mulTensor_convMul, mul_one, one_mul]
  let N := max (Bialgebra.gradeBound ℬ x)
    (max (Bialgebra.gradeBound ℬ y) (Bialgebra.gradeBound ℬ (x * y)))
  have hN1 : 1 ≤ N := (Bialgebra.gradeBound_pos ℬ x).trans_le (le_max_left _ _)
  have hxN : Bialgebra.gradeBound ℬ x ≤ N := le_max_left _ _
  have hyN : Bialgebra.gradeBound ℬ y ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hxy : Bialgebra.gradeBound ℬ (x * y) ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have hxyN : Bialgebra.gradeBound ℬ (x * y) ≤ 2 * N := hxy.trans (by omega)
  let φ₁ : ℚ[X] →+* WithConv (H ⊗[R] H →ₗ[R] A) :=
    eval₂RingHom' (ratConvHom (H ⊗[R] H)) a (fun q ↦ ratConvHom_commute (H ⊗[R] H) q a)
  have hφ₁C : ∀ q, φ₁ (C q) = ratConvHom (H ⊗[R] H) q := fun q ↦ eval₂_C _ _
  have hφ₁X : φ₁ X = a := eval₂_X _ _
  have hcomm_φ₁ : ∀ p : ℚ[X], Commute (φ₁ p) b := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact hp.add_left hq
    | monomial k q =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, hφ₁C, hφ₁X]
      exact (ratConvHom_commute (H ⊗[R] H) q b).mul_left (hab.pow_left k)
  let φ₂ : ℚ[X][X] →+* WithConv (H ⊗[R] H →ₗ[R] A) := eval₂RingHom' φ₁ b hcomm_φ₁
  have hφ₁ : ∀ i q, φ₁ (monomial i q) =
      (algebraMap ℚ A q) • mulTensor (δ ^ i) (1 : WithConv (H →ₗ[R] A)) := fun i q ↦ by
    simp only [φ₁, eval₂RingHom'_apply, eval₂_monomial, ratConvHom_mul, a, mulTensor_pow_left]
  have hφ₂ : ∀ k p, φ₂ (monomial k p) = φ₁ p * mulTensor (1 : WithConv (H →ₗ[R] A)) (δ ^ k) :=
    fun k p ↦ by simp only [φ₂, eval₂RingHom'_apply, eval₂_monomial, b, mulTensor_pow_right]
  have hG₀ := logConvLinear_mul_G0 ℬ hN1 hδ1 hxN hyN φ₁ hφ₁ φ₂ hφ₂
  have h1 : φ₂ (((logPoly (2 * N)).map C).comp (C X + (1 + C X) * X)) =
      (Bialgebra.mulCoalgHom R H).convPrecomp
        (convSeriesTrunc logCoeff (augCharLinear φ) (2 * N)) := by
    rw [eval₂_bivar_comp_of_commute φ₁ b hcomm_φ₁ (ratConvHom (H ⊗[R] H)) hφ₁C a
      ((Bialgebra.mulCoalgHom R H).convPrecomp δ) hφ₁X (logConvLinear_mul_Φ_eq φ)
      (fun q ↦ ratConvHom_commute (H ⊗[R] H) q _),
      logPoly, eval₂_convSeriesPoly, convSeriesTrunc, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [mulCoalgHom_convPrecomp_smul, map_pow]
  have h2 : φ₂ (C (logPoly N)) = mulTensor (convSeriesTrunc logCoeff (augCharLinear φ) N) 1 := by
    have hC : φ₂ (C (logPoly N)) = eval₂ (ratConvHom (H ⊗[R] H)) a (logPoly N) := eval₂_C _ _
    rw [hC, logPoly, eval₂_convSeriesPoly, convSeriesTrunc, mulTensor_sum_left]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [a]; rw [mulTensor_pow_left, ← mulTensor_smul_left]
  have h3 : φ₂ ((logPoly N).map C) =
      mulTensor 1 (convSeriesTrunc logCoeff (augCharLinear φ) N) := by
    rw [eval₂_map_C_of_commute φ₁ b hcomm_φ₁ (ratConvHom (H ⊗[R] H)) hφ₁C
      (fun q ↦ ratConvHom_commute (H ⊗[R] H) q b),
      logPoly, eval₂_convSeriesPoly, convSeriesTrunc, mulTensor_sum_right]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [b]; rw [mulTensor_pow_right, ← mulTensor_smul_right]
  rw [map_sub, map_sub, h1, h2, h3, ofConv_sub, ofConv_sub, LinearMap.sub_apply,
    LinearMap.sub_apply] at hG₀
  have hΦ_eval : ((Bialgebra.mulCoalgHom R H).convPrecomp
      (convSeriesTrunc logCoeff (augCharLinear φ) (2 * N))).ofConv (x ⊗ₜ[R] y) =
      convSeries ℬ logCoeff (augCharLinear φ) (x * y) := by
    rw [mulCoalgHom_convPrecomp_apply, convSeries_apply_eq_sum_range ℬ (augCharLinear_one φ) hxyN]
  have h2_eval : (mulTensor (convSeriesTrunc logCoeff (augCharLinear φ) N) 1).ofConv (x ⊗ₜ[R] y) =
      convSeries ℬ logCoeff (augCharLinear φ) x * algebraMap R A (Coalgebra.counit (R := R) y) := by
    rw [mulTensor_apply_tmul, convSeries_apply_eq_sum_range ℬ (augCharLinear_one φ) hxN,
      LinearMap.convOne_apply]
  have h3_eval : (mulTensor 1 (convSeriesTrunc logCoeff (augCharLinear φ) N)).ofConv (x ⊗ₜ[R] y) =
      algebraMap R A (Coalgebra.counit (R := R) x) * convSeries ℬ logCoeff (augCharLinear φ) y := by
    rw [mulTensor_apply_tmul, convSeries_apply_eq_sum_range ℬ (augCharLinear_one φ) hyN,
      LinearMap.convOne_apply]
  rw [hΦ_eval, h2_eval, h3_eval] at hG₀
  have heq := sub_eq_zero.mp hG₀; rw [sub_eq_iff_eq_add] at heq
  rw [heq]; ring

/-- The convolution logarithm `logConv ℬ φ` of a character `φ : CharacterGroup R H A`, returning
an infinitesimal character `InfinitesimalChar R H A`. -/
noncomputable def logConv (φ : CharacterGroup R H A) : InfinitesimalChar R H A :=
  mkInfinitesimalChar (convSeries ℬ logCoeff (augCharLinear φ)) (logConvLinear_mul ℬ φ)

/-- Finite sum formula for `logConv ℬ φ` above `PaperLib.Bialgebra.gradeBound ℬ h`. -/
theorem logConv_apply_eq_sum_range (φ : CharacterGroup R H A) {h : H} {M : ℕ}
    (hM : Bialgebra.gradeBound ℬ h ≤ M) :
    infCharEval (logConv ℬ φ) h =
      ∑ k ∈ Finset.Ico 1 M, (algebraMap ℚ A ((-1 : ℚ) ^ (k - 1) / (k : ℚ))) •
        ((toConv φ.ofConv.toLinearMap - 1) ^ k).ofConv h := by
  rw [logConv, infCharEval_mkInfinitesimalChar,
    convSeries_apply_eq_sum_range ℬ (augCharLinear_one φ) hM, convSeriesTrunc, ofConv_sum,
    LinearMap.sum_apply]
  have h1M : 1 ≤ M := (Bialgebra.gradeBound_pos ℬ h).trans_le hM
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot h1M,
    show logCoeff 0 = 0 from rfl, map_zero, zero_smul, ofConv_zero, LinearMap.zero_apply,
    zero_add, Nat.zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Ico.mp hk).1)
  rw [ofConv_smul, LinearMap.smul_apply, toConv_augCharLinear, logCoeff, Nat.succ_sub_one,
    Nat.cast_succ]

private lemma eval₂_ofConv_eq_zero_of_mem {n : ℕ} {y : H} (hy : y ∈ ℬ n) {f : H →ₗ[R] A}
    (hf1 : f 1 = 0) (P : ℚ[X]) (hP : ∀ k < n + 1, P.coeff k = 0) :
    (eval₂ (ratConvHom H) (toConv f) P).ofConv y = 0 := by
  rw [P.as_sum_range_C_mul_X_pow, eval₂_finsetSum, ofConv_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [C_mul_X_pow_eq_monomial, eval₂_monomial, ratConvHom_mul, ofConv_smul, LinearMap.smul_apply]
  by_cases hk : k < n + 1
  · rw [hP k hk, map_zero, zero_smul]
  · rw [Bialgebra.convPow_eq_zero_of_mem_grade (ℬ := ℬ) hf1 (not_lt.mp hk) hy, smul_zero]

/-- Left inverse law `logConv ℬ (expConv ℬ Z) = Z`. -/
theorem logConv_expConv (Z : InfinitesimalChar R H A) : logConv ℬ (expConv ℬ Z) = Z := by
  apply infCharEval_injective
  refine Bialgebra.linearMap_eq_of_mem_grade (ℬ := ℬ) fun n y hy ↦ ?_
  let N := n + 1; let F := toConv (infCharEval Z)
  let E := convSeriesTrunc (fun k ↦ (k ! : ℚ)⁻¹) (infCharEval Z) N
  have hagree : ∀ d ≤ n, ∀ u ∈ ℬ d, (E - 1).ofConv u = augCharLinear (expConv ℬ Z) u :=
    fun d hd u hu ↦ by
      rw [augCharLinear_def, LinearMap.sub_apply, AlgHom.toLinearMap_apply,
        expConv_apply_eq_sum_range_of_mem_grade ℬ Z hu (by omega : d < N),
        ofConv_sub, LinearMap.sub_apply]
      dsimp only [E]
      rw [convSeriesTrunc_eq_sum, ofConv_sum, LinearMap.sum_apply]
      simp only [ofConv_smul, LinearMap.smul_apply]
  rw [logConv, infCharEval_mkInfinitesimalChar, convSeries_apply_of_mem_grade ℬ _ _ hy,
    convSeriesTrunc, ofConv_sum, LinearMap.sum_apply]
  have hev : eval₂ (ratConvHom H) F ((logPoly N).comp (expPoly N - 1)) =
      eval₂ (ratConvHom H) (E - 1) (logPoly N) := by
    rw [eval₂_comp_conv]
    congr 1; rw [eval₂_sub, eval₂_one, eval₂_expPoly, ← convSeriesTrunc_eq_sum]
  have hswap : (eval₂ (ratConvHom H) F ((logPoly N).comp (expPoly N - 1))).ofConv y =
      ∑ k ∈ Finset.range N, ((algebraMap ℚ A (logCoeff k)) •
        (toConv (augCharLinear (expConv ℬ Z)) ^ k)).ofConv y := by
    rw [hev, logPoly, eval₂_convSeriesPoly, ofConv_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ofConv_smul, LinearMap.smul_apply, ofConv_smul, LinearMap.smul_apply,
      ← toConv_ofConv (E - 1), Bialgebra.convPow_eq_of_eq_on_grade (ℬ := ℬ) hagree k n le_rfl y hy]
  rw [← hswap]
  have hdiff := eval₂_ofConv_eq_zero_of_mem ℬ hy (infCharEval_one Z)
    ((logPoly N).comp (expPoly N - 1) - X) (coeff_logPoly_comp_expPoly_sub_one (Nat.succ_pos n))
  rw [eval₂_sub, eval₂_X, ofConv_sub, LinearMap.sub_apply, sub_eq_zero] at hdiff; exact hdiff

/-- Right inverse law `expConv ℬ (logConv ℬ φ) = φ`. -/
theorem expConv_logConv (φ : CharacterGroup R H A) : expConv ℬ (logConv ℬ φ) = φ := by
  refine WithConv.ofConv_injective (AlgHom.toLinearMap_injective
    (Bialgebra.linearMap_eq_of_mem_grade (ℬ := ℬ) fun n y hy ↦ ?_))
  let N := n + 1; let δ := toConv (augCharLinear φ)
  let L := convSeriesTrunc logCoeff (augCharLinear φ) N
  have hagree : ∀ d ≤ n, ∀ u ∈ ℬ d, L.ofConv u = infCharEval (logConv ℬ φ) u :=
    fun d hd u hu ↦ by
      rw [logConv, infCharEval_mkInfinitesimalChar, convSeries_apply_of_mem_grade ℬ _ _ hu,
        convSeries_eq_sum_range_of_mem ℬ (augCharLinear_one φ) hu (by omega : d + 1 ≤ N)]
  change (expConv ℬ (logConv ℬ φ)).ofConv y = φ.ofConv y
  rw [expConv_apply_eq_sum_range_of_mem_grade ℬ _ hy (Nat.lt_succ_self n)]
  have hev : eval₂ (ratConvHom H) δ ((expPoly N).comp (logPoly N)) =
      eval₂ (ratConvHom H) L (expPoly N) := by
    rw [eval₂_comp_conv]
    congr 1; rw [eval₂_logPoly, ← convSeriesTrunc_eq_sum]
  have hswap : (eval₂ (ratConvHom H) δ ((expPoly N).comp (logPoly N))).ofConv y =
      ∑ k ∈ Finset.range N, (algebraMap ℚ A (k ! : ℚ)⁻¹) •
        (toConv (infCharEval (logConv ℬ φ)) ^ k).ofConv y := by
    rw [hev, expPoly, eval₂_convSeriesPoly, ofConv_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ofConv_smul, LinearMap.smul_apply, ← toConv_ofConv L,
      Bialgebra.convPow_eq_of_eq_on_grade (ℬ := ℬ) hagree k n le_rfl y hy]
  rw [← hswap]
  have hdiff := eval₂_ofConv_eq_zero_of_mem ℬ hy (augCharLinear_one φ)
    ((expPoly N).comp (logPoly N) - (1 + X)) (coeff_expPoly_comp_logPoly (Nat.succ_pos n))
  rw [eval₂_sub, eval₂_add, eval₂_one, eval₂_X, ofConv_sub, LinearMap.sub_apply, sub_eq_zero]
    at hdiff
  rw [hdiff, ofConv_add, LinearMap.add_apply]; simp [augCharLinear_apply]

/-- The bijection `expConv ℬ ≃ logConv ℬ` between infinitesimal characters and characters. -/
noncomputable def expLogEquiv : InfinitesimalChar R H A ≃ CharacterGroup R H A where
  toFun := expConv ℬ
  invFun := logConv ℬ
  left_inv := logConv_expConv ℬ
  right_inv := expConv_logConv ℬ

@[simp] theorem expLogEquiv_apply (Z : InfinitesimalChar R H A) :
    expLogEquiv ℬ Z = expConv ℬ Z := by rfl

@[simp] theorem expLogEquiv_symm_apply (φ : CharacterGroup R H A) :
    (expLogEquiv ℬ).symm φ = logConv ℬ φ := by rfl

/-- `logConv ℬ 1 = 0`. -/
@[simp] theorem logConv_one : logConv ℬ (1 : CharacterGroup R H A) = 0 := by
  rw [← expConv_zero ℬ, logConv_expConv]

end ExpLog

section ExpLogGroup

variable {R H A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  (ℬ : ℕ → Submodule R H) [GradedAlgebra ℬ] [Bialgebra.IsConnectedGraded R ℬ]
  [CommRing A] [Algebra R A] [Algebra ℚ A]

/-- `expConv ℬ (-Z) = (expConv ℬ Z)⁻¹`. -/
theorem expConv_neg (Z : InfinitesimalChar R H A) :
    expConv ℬ (-Z) = (expConv ℬ Z)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← expConv_add_of_commute ℬ (by simp), neg_add_cancel, expConv_zero]

/-- `logConv ℬ (φ⁻¹) = -logConv ℬ φ`. -/
theorem logConv_inv (φ : CharacterGroup R H A) :
    logConv ℬ (φ⁻¹) = -logConv ℬ φ := by
  conv_lhs => rw [← expConv_logConv ℬ φ, ← expConv_neg ℬ, logConv_expConv]

/-- If `⁅X, Y⁆ = 0`, then `expConv ℬ (t • X)` fixes `Y` under `adCharAction`. -/
theorem adCharAction_expConv_of_lie_eq_zero {X Y : InfinitesimalChar R H A}
    (hcomm : ⁅X, Y⁆ = 0) (t : A) :
    adCharAction (expConv ℬ (t • X)) Y = Y := by
  have htcomm : ⁅t • X, Y⁆ = 0 := by rw [smul_lie, hcomm, smul_zero]
  have hF : Commute (toConv (infCharEval (t • X))) (toConv (infCharEval Y)) := by
    have hbr := toConv_infCharEval_bracket (t • X) Y
    rw [htcomm, map_zero, toConv_zero] at hbr; exact sub_eq_zero.mp hbr.symm
  apply infCharEval_injective
  refine Bialgebra.linearMap_eq_of_mem_grade (ℬ := ℬ) fun n y hy ↦ ?_
  let N := n + 1
  let Et := convSeriesTrunc (fun k ↦ (k ! : ℚ)⁻¹) (infCharEval (t • X)) N
  let Ent := convSeriesTrunc (fun k ↦ (k ! : ℚ)⁻¹) (infCharEval (-(t • X))) N
  have h1 : ∀ d ≤ n, ∀ u ∈ ℬ d, (expConv ℬ (t • X)).ofConv.toLinearMap u = Et.ofConv u :=
    fun d hd u hu ↦ by
      rw [AlgHom.toLinearMap_apply, expConv_apply_eq_sum_range_of_mem_grade ℬ (t • X) hu
        (by omega : d < N)]
      dsimp only [Et, convSeriesTrunc]
      simp only [ofConv_sum, LinearMap.sum_apply, ofConv_smul, LinearMap.smul_apply]
  have h2 : ∀ d ≤ n, ∀ u ∈ ℬ d,
      ((expConv ℬ (t • X))⁻¹).ofConv.toLinearMap u = Ent.ofConv u := fun d hd u hu ↦ by
    rw [← expConv_neg ℬ, AlgHom.toLinearMap_apply,
      expConv_apply_eq_sum_range_of_mem_grade ℬ (-(t • X)) hu (by omega : d < N)]
    dsimp only [Ent, convSeriesTrunc]
    simp only [ofConv_sum, LinearMap.sum_apply, ofConv_smul, LinearMap.smul_apply]
  have hlhs : infCharEval (adCharAction (expConv ℬ (t • X)) Y) y =
      (Et * toConv (infCharEval Y) * Ent).ofConv y := by
    change (toConv (infCharEval (adCharAction (expConv ℬ (t • X)) Y))).ofConv y = _
    rw [toConv_infCharEval_adCharAction]
    exact Bialgebra.convMul_eq_of_eq_on_grade (ℬ := ℬ)
      (fun d hd u hu ↦ Bialgebra.convMul_eq_of_eq_on_grade (ℬ := ℬ) h1
        (fun _ _ _ _ ↦ rfl) hd hu) h2 le_rfl hy
  have hEt_comm : Commute Et (toConv (infCharEval Y)) := by
    dsimp [Et, convSeriesTrunc]
    exact Commute.sum_left _ _ _ fun k _ ↦ (hF.pow_left k).smul_left _
  have hprod : ∀ d ≤ n, ∀ u ∈ ℬ d, (Et * Ent).ofConv u =
      (1 : WithConv (H →ₗ[R] A)).ofConv u := fun d hd u hu ↦ by
    rw [← Bialgebra.convMul_eq_of_eq_on_grade (ℬ := ℬ) h1 h2 hd hu,
      ← AlgHom.toLinearMap_convMul, mul_inv_cancel, AlgHom.toLinearMap_convOne]
  have hfin := Bialgebra.convMul_eq_of_eq_on_grade (ℬ := ℬ)
    (f₁ := infCharEval Y) (f₂ := infCharEval Y) (fun _ _ _ _ ↦ rfl) hprod le_rfl hy
  rw [hlhs, hEt_comm.eq, mul_assoc, hfin, mul_one]

end ExpLogGroup

section Witnesses

/- Negative sharpness witness on `Polynomial ℚ`: `f := Polynomial.lcoeff ℚ 2` satisfies `f 1 = 0`
(so `expConvLinear ℬ f` has finite support), yet `f` fails the counit Leibniz rule and
`expConvLinear ℬ f` fails multiplicativity at `(X, X)`. -/
example :
    let ℬ : ℕ → Submodule ℚ (Polynomial ℚ) := Polynomial.monomialSubmodule ℚ
    let f : Polynomial ℚ →ₗ[ℚ] ℚ := Polynomial.lcoeff ℚ 2
    f 1 = 0 ∧
      f (Polynomial.X * Polynomial.X) ≠
        Coalgebra.counit (R := ℚ) (Polynomial.X : Polynomial ℚ) * f Polynomial.X +
        Coalgebra.counit (R := ℚ) (Polynomial.X : Polynomial ℚ) * f Polynomial.X ∧
      expConvLinear ℬ f (Polynomial.X * Polynomial.X) ≠
        expConvLinear ℬ f Polynomial.X * expConvLinear ℬ f Polynomial.X := by
  let ℬ : ℕ → Submodule ℚ (Polynomial ℚ) := Polynomial.monomialSubmodule ℚ
  let f : Polynomial ℚ →ₗ[ℚ] ℚ := Polynomial.lcoeff ℚ 2
  have hf1 : f 1 = 0 := by simp [f, Polynomial.coeff_one]
  have hfX : f Polynomial.X = 0 := by simp [f, Polynomial.coeff_X]
  have hfX2 : f (Polynomial.X * Polynomial.X) = 1 := by
    rw [← sq]; simp [f, Polynomial.coeff_X_pow]
  have hexpX : expConvLinear ℬ f Polynomial.X = 0 := by
    rw [expConvLinear_apply_eq_sum_range_of_mem_grade ℬ hf1
      (Polynomial.X_mem_monomialSubmodule ℚ : (Polynomial.X : Polynomial ℚ) ∈ ℬ 1)
      (n := 1) (M := 2) (by decide), Finset.sum_range_succ, Finset.sum_range_one]; simp [hfX]
  have hexpX2 : expConvLinear ℬ f (Polynomial.X * Polynomial.X) = 1 := by
    rw [← sq, expConvLinear_apply_eq_sum_range_of_mem_grade ℬ hf1
      (Polynomial.X_pow_mem_monomialSubmodule ℚ 2 : (Polynomial.X ^ 2 : Polynomial ℚ) ∈ ℬ 2)
      (n := 2) (M := 3) (by decide),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h2 : (toConv f ^ 2).ofConv (Polynomial.X ^ 2 : Polynomial ℚ) = 0 := by
      rw [sq, LinearMap.convMul_apply, Polynomial.comul_X_pow, map_sum, map_sum]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_; rw [Finset.mem_antidiagonal] at hab
      simp only [map_nsmul, _root_.TensorProduct.map_tmul, LinearMap.mul'_apply]
      have h0 : ab.1 = 0 ∨ ab.1 = 1 ∨ ab.1 = 2 := by omega
      rcases h0 with h0 | h0 | h0
      · simp [h0, hf1]
      · simp [h0, hfX]
      · simp [h0, show ab.2 = 0 by omega, hf1]
    simp [h2, show f (Polynomial.X ^ 2) = 1 by simpa [sq] using hfX2]
  refine ⟨hf1, ?_, ?_⟩
  · rw [hfX2]; simp
  · rw [hexpX, hexpX2]; norm_num

end Witnesses

end PaperLib.ConnesKreimer
