module

public import PaperLib.NumericalAnalysis.Quadrature.GaussianCubature
public import Mathlib.Algebra.MvPolynomial.PDeriv

import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Symmetric Multivariate Gaussian Cubature Rules and Polynomial Stein Identities

Polynomial Gaussian integration-by-parts identities for exact second-order Fourier--Hermite
coefficients, the $2m$-point third-order spherical cubature rule (together with explicit
degree-$4$ counterexamples for $C_G$), and the $(2m^2 + 1)$-point fifth-order symmetric
McNamee--Stenger cubature rule on $\mathbb{R}^m$.

## Main declarations

* Polynomial Gaussian integration by parts:
  `Quadrature.exactFHCoeffB_poly_eq`, `Quadrature.exactFHCoeffC_poly_eq`.
* Third-order $2m$-point spherical cubature:
  `Quadrature.sphericalCubature3Rule`, `Quadrature.sphericalCubature3Rule_def`,
  `Quadrature.sphericalCubature3Rule_nodes`, `Quadrature.sphericalCubature3Rule_weights`,
  `Quadrature.sphericalCubature3Rule_eval`, `Quadrature.sphericalCubature3Rule_isPositive`,
  `Quadrature.sphericalCubature3Rule_sum_weights`,
  `Quadrature.sphericalCubature3Rule_isExactOfDegree`,
  `Quadrature.fhCoeff_sphericalCubature3Rule_affine_eq_exact`,
  `Quadrature.fhCoeffAB_sphericalCubature3Rule_quad_eq_exact`,
  `Quadrature.fhCoeffC_sphericalCubature3Rule_coord_sq`,
  `Quadrature.fhCoeffC_sphericalCubature3Rule_coord_sq_ne_exact`,
  `Quadrature.fhCoeffC_sphericalCubature3Rule_norm_sq`,
  `Quadrature.sphericalCubature3Rule_three_ne_integral_mixed_quartic`.
* Fifth-order $(2m^2 + 1)$-point McNamee--Stenger cubature:
  `Quadrature.mcNameeStenger5Rule`, `Quadrature.mcNameeStenger5Rule_def`,
  `Quadrature.mcNameeStenger5Rule_nodes`, `Quadrature.mcNameeStenger5Rule_weights`,
  `Quadrature.mcNameeStenger5Rule_nodes_zero`, `Quadrature.mcNameeStenger5Rule_weights_zero`,
  `Quadrature.mcNameeStenger5Rule_eval`, `Quadrature.mcNameeStenger5Rule_sum_weights`,
  `Quadrature.mcNameeStenger5Rule_isPositive_iff`, `Quadrature.mcNameeStenger5Rule_isPositive`,
  `Quadrature.mcNameeStenger5Rule_four_axial_weight_zero`,
  `Quadrature.mcNameeStenger5Rule_exists_neg_axial_weight`,
  `Quadrature.mcNameeStenger5Rule_one_eval_eq_gaussHermiteRule`,
  `Quadrature.mcNameeStenger5Rule_isExactOfDegree`,
  `Quadrature.fhCoeff_mcNameeStenger5Rule_eq_exact`,
  `Quadrature.mcNameeStenger5Rule_eval_pow_six`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix Nat Polynomial

namespace Quadrature

local notation "γ[" m "]" => (Measure.pi fun _ : Fin m ↦ gaussianReal (0 : ℝ) 1)

/-! ### Private Gaussian Moments, Integrability, and Monomial Helpers -/

private lemma integrable_eval_mvPoly {m : ℕ} (H : MvPolynomial (Fin m) ℝ) :
    Integrable (fun x : Fin m → ℝ ↦ MvPolynomial.eval x H) γ[m] := by
  rw [show (fun x : Fin m → ℝ ↦ MvPolynomial.eval x H) =
      fun x ↦ ∑ α ∈ H.support, H.coeff α * ∏ j : Fin m, x j ^ α j by
    ext x; conv_lhs => rw [H.as_sum]
    simp only [map_sum, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]]
  exact integrable_finsetSum H.support fun α _ ↦
    (Integrable.fintype_prod (f := fun (j : Fin m) (t : ℝ) ↦ t ^ α j)
      (μ := fun _ : Fin m ↦ gaussianReal 0 1) fun j ↦
        TauCeti.integrable_pow_gaussianReal 0 1 (α j)).const_mul (H.coeff α)

private lemma integrable_eval_mvPoly_mul_coord {m : ℕ} (H : MvPolynomial (Fin m) ℝ) (j : Fin m) :
    Integrable (fun x : Fin m → ℝ ↦ MvPolynomial.eval x H * x j) γ[m] := by
  rw [show (fun x : Fin m → ℝ ↦ MvPolynomial.eval x H * x j) =
      fun x ↦ MvPolynomial.eval x (H * MvPolynomial.X j) by ext x; simp]
  exact integrable_eval_mvPoly (H * MvPolynomial.X j)

private lemma integral_pow_odd_stdGaussian {k : ℕ} (hk : Odd k) :
    ∫ t : ℝ, t ^ k ∂gaussianReal 0 1 = 0 := by
  obtain ⟨n, rfl⟩ := hk
  simpa [ProbabilityTheory.centralMoment, integral_id_gaussianReal] using
    TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 n

private lemma integral_sq_stdGaussian : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
  simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1

private lemma integral_pow_four_stdGaussian : ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 = 3 := by
  simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1

private lemma integral_pow_six_stdGaussian : ∫ t : ℝ, t ^ 6 ∂gaussianReal 0 1 = 15 := by
  have hdf : (2 * 3 - 1 : ℕ)‼ = 15 := by norm_num [Nat.doubleFactorial]
  simpa [hdf] using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 3

private lemma integral_prod_pow_eq_zero_of_odd {m : ℕ} {e : Fin m → ℕ} {r : Fin m}
    (hr : Odd (e r)) : ∫ x : Fin m → ℝ, ∏ j : Fin m, x j ^ e j ∂γ[m] = 0 := by
  rw [integral_fintype_prod_eq_prod (f := fun (j : Fin m) (t : ℝ) ↦ t ^ e j)]
  exact Finset.prod_eq_zero (Finset.mem_univ r) (integral_pow_odd_stdGaussian hr)

private lemma prod_apply_single {m : ℕ} (f : Fin m → ℕ → ℝ) (hf0 : ∀ s, f s 0 = 1)
    (j : Fin m) (k : ℕ) : (∏ s : Fin m, f s ((Pi.single j k : Fin m → ℕ) s)) = f j k := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Pi.single_eq_same,
    Finset.prod_eq_one fun s hs ↦ by
      rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hs), hf0], mul_one]

private lemma prod_apply_add_single {m : ℕ} (f : Fin m → ℕ → ℝ) (hf0 : ∀ s, f s 0 = 1)
    {j k : Fin m} (hjk : j ≠ k) (a b : ℕ) :
    (∏ s : Fin m, f s ((Pi.single j a + Pi.single k b : Fin m → ℕ) s)) = f j a * f k b := by
  have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase (Finset.univ.erase j) _ hk_mem,
    Finset.prod_eq_one fun s hs ↦ by
      simp [Pi.add_apply, Pi.single_eq_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1,
        Pi.single_eq_of_ne (Finset.mem_erase.mp hs).1, hf0], mul_one]
  simp [Pi.add_apply, Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne hjk.symm]

private lemma sum_pi_single_fin {m : ℕ} (j : Fin m) (k : ℕ) :
    (∑ s : Fin m, (Pi.single j k : Fin m → ℕ) s) = k := by
  rw [Finset.sum_eq_single j (fun _ _ hsj ↦ Pi.single_eq_of_ne (M := fun _ ↦ ℕ) hsj k)
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  exact Pi.single_eq_same (M := fun _ ↦ ℕ) j k

private lemma integral_coord_pow_pi {m : ℕ} (j : Fin m) (k : ℕ) :
    ∫ x : Fin m → ℝ, x j ^ k ∂γ[m] = ∫ t : ℝ, t ^ k ∂gaussianReal 0 1 := by
  rw [show (fun x : Fin m → ℝ ↦ x j ^ k) =
      fun x ↦ ∏ s : Fin m, x s ^ (Pi.single j k : Fin m → ℕ) s from
      funext fun x ↦ (prod_apply_single (fun s n ↦ x s ^ n) (fun _ ↦ pow_zero _) j k).symm,
    integral_fintype_prod_eq_prod (f := fun (s : Fin m) (t : ℝ) ↦
      t ^ (Pi.single j k : Fin m → ℕ) s)]
  exact prod_apply_single (fun _ n ↦ ∫ t : ℝ, t ^ n ∂gaussianReal 0 1) (by simp) j k

private lemma integral_coord_sq_mul_coord_sq_pi {m : ℕ} {j k : Fin m} (hjk : j ≠ k) :
    ∫ x : Fin m → ℝ, x j ^ 2 * x k ^ 2 ∂γ[m] = 1 := by
  let e : Fin m → ℕ := Pi.single j 2 + Pi.single k 2
  rw [show (fun x : Fin m → ℝ ↦ x j ^ 2 * x k ^ 2) = fun x ↦ ∏ s : Fin m, x s ^ e s from
      funext fun x ↦ (prod_apply_add_single (fun s n ↦ x s ^ n) (fun _ ↦ pow_zero _) hjk 2 2).symm,
    integral_fintype_prod_eq_prod (f := fun (s : Fin m) (t : ℝ) ↦ t ^ e s),
    prod_apply_add_single (fun _ n ↦ ∫ t : ℝ, t ^ n ∂gaussianReal 0 1) (by simp) hjk 2 2,
    integral_sq_stdGaussian, mul_one]

private def flipCoord {m : ℕ} (r : Fin m) (x : Fin m → ℝ) : Fin m → ℝ :=
  Function.update x r (-x r)

private lemma flipCoord_zero {m : ℕ} (r : Fin m) : flipCoord r 0 = 0 := by
  ext j; by_cases hj : j = r <;> simp [flipCoord, hj]

private lemma flipCoord_add {m : ℕ} (r : Fin m) (x y : Fin m → ℝ) :
    flipCoord r (x + y) = flipCoord r x + flipCoord r y := by
  ext j; by_cases hj : j = r <;> simp [flipCoord, hj]; ring

private lemma flipCoord_sub {m : ℕ} (r : Fin m) (x y : Fin m → ℝ) :
    flipCoord r (x - y) = flipCoord r x - flipCoord r y := by
  ext j; by_cases hj : j = r <;> simp [flipCoord, hj]; ring

private lemma flipCoord_smul_single {m : ℕ} (r s : Fin m) (a : ℝ) :
    flipCoord r (a • (Pi.single s 1 : Fin m → ℝ)) =
      (if s = r then -a else a) • (Pi.single s 1 : Fin m → ℝ) := by
  ext j; by_cases hsr : s = r
  · subst hsr; by_cases hj : j = s
    · subst hj; simp [flipCoord]
    · simp [flipCoord, Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  · by_cases hj : j = r
    · subst hj; simp [flipCoord, hsr]
    · simp [flipCoord, hsr, Function.update_of_ne hj]

private lemma eval_prod_pow_eq_zero_of_odd {m M : ℕ} {R : GaussianRule m M} {e : Fin m → ℕ}
    {r : Fin m} (hr : Odd (e r))
    (hflip : R.eval (fun x ↦ ∏ j : Fin m, flipCoord r x j ^ e j) =
      R.eval (fun x ↦ ∏ j : Fin m, x j ^ e j)) :
    R.eval (fun x ↦ ∏ j : Fin m, x j ^ e j) = 0 := by
  have hodd : ∀ x : Fin m → ℝ, (∏ j : Fin m, flipCoord r x j ^ e j) = -∏ j : Fin m, x j ^ e j :=
    fun x ↦ by
      have hrest : ∏ j ∈ Finset.univ.erase r, flipCoord r x j ^ e j =
          ∏ j ∈ Finset.univ.erase r, x j ^ e j :=
        Finset.prod_congr rfl fun j hj ↦ by
          simp [flipCoord, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), hrest]
      simp only [flipCoord, Function.update_self, hr.neg_pow, neg_mul]
  have hneg : R.eval (fun x ↦ ∏ j : Fin m, flipCoord r x j ^ e j) =
      -R.eval (fun x ↦ ∏ j : Fin m, x j ^ e j) := by simp_rw [hodd]; exact R.eval_neg _
  linarith

private lemma eq_single_of_sum_eq {m : ℕ} {e : Fin m → ℕ} {j : Fin m} {k : ℕ}
    (hej : e j = k) (hsum : ∑ r : Fin m, e r = k) : e = Pi.single j k := by
  have hrest : ∑ r ∈ Finset.univ.erase j, e r = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ e (Finset.mem_univ j); omega
  ext r; by_cases hrj : r = j
  · subst hrj; simp [hej]
  · rw [Pi.single_eq_of_ne hrj]
    exact Finset.sum_eq_zero_iff.mp hrest r (Finset.mem_erase.mpr ⟨hrj, Finset.mem_univ r⟩)

private lemma even_sum_eq_two_iff_single {m : ℕ} {e : Fin m → ℕ}
    (heven : ∀ r : Fin m, Even (e r)) (hsum : ∑ r : Fin m, e r = 2) :
    ∃ j : Fin m, e = Pi.single j 2 := by
  obtain ⟨j, -, hj0⟩ : ∃ j ∈ (Finset.univ : Finset (Fin m)), e j ≠ 0 := by
    by_contra hall; push Not at hall; have := Finset.sum_eq_zero hall; omega
  obtain ⟨c, hc⟩ := heven j
  have hle : e j ≤ ∑ r : Fin m, e r :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  exact ⟨j, eq_single_of_sum_eq (by omega) hsum⟩

private lemma even_monomial_cases_le_five {m : ℕ} {e : Fin m → ℕ}
    (he : ∑ r : Fin m, e r ≤ 5) (heven : ∀ r : Fin m, Even (e r)) :
    e = 0 ∨ (∃ j : Fin m, e = Pi.single j 2) ∨ (∃ j : Fin m, e = Pi.single j 4) ∨
      ∃ j k : Fin m, j < k ∧ e = Pi.single j 2 + Pi.single k 2 := by
  have hsum_even : Even (∑ r : Fin m, e r) := by
    rw [show ∑ r : Fin m, e r = ∑ r : Fin m, 2 * (e r / 2) from
      Finset.sum_congr rfl fun r _ ↦ by obtain ⟨c, hc⟩ := heven r; omega, ← Finset.mul_sum]
    exact even_two_mul _
  obtain ⟨t, ht⟩ := hsum_even
  rcases (by omega : ∑ r : Fin m, e r = 0 ∨ ∑ r : Fin m, e r = 2 ∨ ∑ r : Fin m, e r = 4) with
    h0 | h2 | h4
  · exact Or.inl (funext fun r ↦ Finset.sum_eq_zero_iff.mp h0 r (Finset.mem_univ r))
  · exact Or.inr (Or.inl (even_sum_eq_two_iff_single heven h2))
  · right; right
    obtain ⟨j, -, hj0⟩ : ∃ j ∈ (Finset.univ : Finset (Fin m)), e j ≠ 0 := by
      by_contra hall; push Not at hall; have := Finset.sum_eq_zero hall; omega
    obtain ⟨c, hc⟩ := heven j
    have hle : e j ≤ ∑ r : Fin m, e r :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    rcases (by omega : e j = 4 ∨ e j = 2) with hj4 | hj2
    · exact Or.inl ⟨j, eq_single_of_sum_eq hj4 h4⟩
    · right
      let e' : Fin m → ℕ := Function.update e j 0
      have he'_even : ∀ r : Fin m, Even (e' r) := fun r ↦ by
        by_cases hrj : r = j
        · subst hrj; simp [e']
        · simpa [e', hrj] using heven r
      have he'_sum : ∑ r : Fin m, e' r = 2 := by
        have h1 := Finset.add_sum_erase Finset.univ e (Finset.mem_univ j)
        have h2 := Finset.add_sum_erase Finset.univ e' (Finset.mem_univ j)
        have h3 : ∑ r ∈ Finset.univ.erase j, e' r = ∑ r ∈ Finset.univ.erase j, e r :=
          Finset.sum_congr rfl fun r hr ↦ by simp [e', Finset.ne_of_mem_erase hr]
        have h4' : e' j = 0 := by simp [e']
        omega
      obtain ⟨k, hk⟩ := even_sum_eq_two_iff_single he'_even he'_sum
      have hjk : j ≠ k := fun heq ↦ by
        subst heq; have : e' j = 2 := by rw [hk]; simp
        simp [e'] at this
      have he_decomp : e = Pi.single j 2 + Pi.single k 2 := by
        ext r; by_cases hrj : r = j
        · subst hrj; simp [hj2, Pi.add_apply, Pi.single_eq_of_ne hjk]
        · rw [show e r = e' r by simp [e', hrj], hk]; simp [Pi.add_apply, Pi.single_eq_of_ne hrj]
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · exact ⟨j, k, hlt, he_decomp⟩
      · exact ⟨k, j, hgt, by rw [he_decomp, add_comm]⟩

/-! ### 1. Polynomial Gaussian Integration by Parts for Fourier--Hermite Coefficients -/

section PolynomialStein

private lemma integral_mul_pow_stdGaussian (n : ℕ) :
    ∫ t : ℝ, t * t ^ n ∂gaussianReal 0 1 =
      ∫ t : ℝ, (n : ℝ) * t ^ (n - 1) ∂gaussianReal 0 1 := by
  have hderiv : deriv (fun t : ℝ ↦ t ^ n) = fun t ↦ (n : ℝ) * t ^ (n - 1) :=
    funext fun t ↦ (hasDerivAt_pow n t).deriv
  have hint_mul : Integrable (fun t : ℝ ↦ t * t ^ n) (gaussianReal 0 1) := by
    rw [show (fun t : ℝ ↦ t * t ^ n) = fun t ↦ t ^ (n + 1) from funext fun t ↦ (pow_succ' t n).symm]
    exact TauCeti.integrable_pow_gaussianReal 0 1 (n + 1)
  have hint_der : Integrable (deriv (fun t : ℝ ↦ t ^ n)) (gaussianReal 0 1) := by
    rw [hderiv]; exact (TauCeti.integrable_pow_gaussianReal 0 1 (n - 1)).const_mul (n : ℝ)
  simpa only [hderiv] using TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
    (fun t : ℝ ↦ t ^ n) (differentiable_pow n) hint_mul hint_der

private lemma integral_eval_mul_coord_eq_integral_pderiv {m : ℕ}
    (H : MvPolynomial (Fin m) ℝ) (j : Fin m) :
    ∫ ξ : Fin m → ℝ, MvPolynomial.eval ξ H * ξ j ∂γ[m] =
      ∫ ξ : Fin m → ℝ, MvPolynomial.eval ξ (MvPolynomial.pderiv j H) ∂γ[m] := by
  induction H using MvPolynomial.induction_on' with
  | monomial α c =>
    have hL : (fun ξ : Fin m → ℝ ↦ MvPolynomial.eval ξ (MvPolynomial.monomial α c) * ξ j) =
        fun ξ ↦ c * ∏ r : Fin m, (if r = j then ξ r * ξ r ^ α j else ξ r ^ α r) := by
      ext ξ
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        show (∏ r ∈ Finset.univ.erase j, if r = j then ξ r * ξ r ^ α j else ξ r ^ α r) =
          ∏ r ∈ Finset.univ.erase j, ξ r ^ α r from
          Finset.prod_congr rfl fun r hr ↦ by simp [Finset.ne_of_mem_erase hr]]
      simp only [↓reduceIte]; ring
    have hR : (fun ξ : Fin m → ℝ ↦
          MvPolynomial.eval ξ (MvPolynomial.pderiv j (MvPolynomial.monomial α c))) =
        fun ξ ↦ c * ∏ r : Fin m,
          (if r = j then (α j : ℝ) * ξ r ^ (α j - 1) else ξ r ^ α r) := by
      ext ξ; let β : Fin m →₀ ℕ := α - Finsupp.single j 1
      change MvPolynomial.eval ξ (MvPolynomial.pderiv j (MvPolynomial.monomial α c)) = _
      rw [MvPolynomial.pderiv_monomial, show α - Finsupp.single j 1 = β from rfl,
        MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        show (∏ r ∈ Finset.univ.erase j,
            if r = j then (α j : ℝ) * ξ r ^ (α j - 1) else ξ r ^ α r) =
          ∏ r ∈ Finset.univ.erase j, ξ r ^ β r from
          Finset.prod_congr rfl fun r hr ↦ by simp [β, Finset.ne_of_mem_erase hr]]
      have hβj : β j = α j - 1 := by simp [β]
      simp only [↓reduceIte, hβj]; ring
    rw [hL, hR, integral_const_mul, integral_const_mul,
      integral_fintype_prod_eq_prod (f := fun (r : Fin m) (t : ℝ) ↦
        if r = j then t * t ^ α j else t ^ α r),
      integral_fintype_prod_eq_prod (f := fun (r : Fin m) (t : ℝ) ↦
        if r = j then (α j : ℝ) * t ^ (α j - 1) else t ^ α r)]
    congr 1; refine Finset.prod_congr rfl fun r _ ↦ ?_
    by_cases hrj : r = j
    · subst hrj; simpa using integral_mul_pow_stdGaussian (α r)
    · simp [hrj]
  | add P Q hP hQ =>
    rw [show (fun ξ : Fin m → ℝ ↦ MvPolynomial.eval ξ (P + Q) * ξ j) =
        fun ξ ↦ MvPolynomial.eval ξ P * ξ j + MvPolynomial.eval ξ Q * ξ j by ext ξ; simp [add_mul],
      integral_add (integrable_eval_mvPoly_mul_coord P j) (integrable_eval_mvPoly_mul_coord Q j),
      hP, hQ, show (fun ξ : Fin m → ℝ ↦ MvPolynomial.eval ξ (MvPolynomial.pderiv j (P + Q))) =
        fun ξ ↦ MvPolynomial.eval ξ (MvPolynomial.pderiv j P) +
          MvPolynomial.eval ξ (MvPolynomial.pderiv j Q) by ext ξ; simp,
      integral_add (integrable_eval_mvPoly _) (integrable_eval_mvPoly _)]

private def affineSubst {m : ℕ} (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) :
    Fin m → MvPolynomial (Fin m) ℝ :=
  fun i ↦ MvPolynomial.C (μ i) + ∑ j : Fin m, MvPolynomial.C (Λ i j) * MvPolynomial.X j

private lemma eval_affineSubst {m : ℕ} (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (P : MvPolynomial (Fin m) ℝ) (ξ : Fin m → ℝ) :
    MvPolynomial.eval ξ (MvPolynomial.aeval (affineSubst μ Λ) P) =
      MvPolynomial.eval (μ + Λ *ᵥ ξ) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, affineSubst, Matrix.mulVec, dotProduct]

private lemma integrable_eval_affine {m : ℕ} (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (R : MvPolynomial (Fin m) ℝ) :
    Integrable (fun ξ : Fin m → ℝ ↦ MvPolynomial.eval (μ + Λ *ᵥ ξ) R) γ[m] := by
  rw [show (fun ξ : Fin m → ℝ ↦ MvPolynomial.eval (μ + Λ *ᵥ ξ) R) =
      fun ξ ↦ MvPolynomial.eval ξ (MvPolynomial.aeval (affineSubst μ Λ) R) from
      funext fun ξ ↦ (eval_affineSubst μ Λ R ξ).symm]
  exact integrable_eval_mvPoly _

private lemma pderiv_affineSubst {m : ℕ} (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) : MvPolynomial.pderiv j (affineSubst μ Λ i) = MvPolynomial.C (Λ i j) := by
  simp only [affineSubst, map_add, MvPolynomial.pderiv_C, zero_add, map_sum,
    MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j (fun x _ hxj ↦ by simp [hxj]) (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp

private lemma pderiv_aeval_affineSubst {m : ℕ} (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (P : MvPolynomial (Fin m) ℝ) (j : Fin m) :
    MvPolynomial.pderiv j (MvPolynomial.aeval (affineSubst μ Λ) P) =
      ∑ l : Fin m, MvPolynomial.C (Λ l j) *
        MvPolynomial.aeval (affineSubst μ Λ) (MvPolynomial.pderiv l P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, ← Finset.sum_add_distrib, mul_add]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, hp, pderiv_affineSubst,
      Finset.sum_mul]
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.aeval_X, mul_add,
      Finset.sum_add_distrib, mul_assoc]
    congr 1; symm
    rw [Finset.sum_eq_single i (fun l _ hli ↦ by simp [MvPolynomial.pderiv_X_of_ne hli.symm])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp [mul_comm]

/-- **Polynomial Gaussian integration by parts for `exactFHCoeffB`**: for every multivariate
polynomial `P`, the exact first-order Fourier--Hermite vector satisfies
`exactFHCoeffB μ Λ P = Λᵀ *ᵥ E[∇P(μ + Λ *ᵥ ξ)]`. -/
theorem exactFHCoeffB_poly_eq {m : ℕ} (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (P : MvPolynomial (Fin m) ℝ) :
    exactFHCoeffB μ Λ (fun y ↦ MvPolynomial.eval y P) =
      Λᵀ *ᵥ fun l ↦
        ∫ ξ : Fin m → ℝ, MvPolynomial.eval (μ + Λ *ᵥ ξ) (MvPolynomial.pderiv l P) ∂γ[m] := by
  ext j; rw [exactFHCoeffB_apply]
  let Q : MvPolynomial (Fin m) ℝ := MvPolynomial.aeval (affineSubst μ Λ) P
  rw [show (fun ξ : Fin m → ℝ ↦ MvPolynomial.eval (μ + Λ *ᵥ ξ) P * ξ j) =
      fun ξ ↦ MvPolynomial.eval ξ Q * ξ j from funext fun ξ ↦ by rw [eval_affineSubst],
    integral_eval_mul_coord_eq_integral_pderiv Q j,
    show (fun ξ : Fin m → ℝ ↦ MvPolynomial.eval ξ (MvPolynomial.pderiv j Q)) =
      fun ξ ↦ ∑ l : Fin m, Λ l j * MvPolynomial.eval (μ + Λ *ᵥ ξ) (MvPolynomial.pderiv l P) by
      ext ξ; rw [pderiv_aeval_affineSubst]
      simp only [map_sum, map_mul, MvPolynomial.eval_C, eval_affineSubst],
    integral_finsetSum Finset.univ fun l _ ↦
      (integrable_eval_affine μ Λ (MvPolynomial.pderiv l P)).const_mul (Λ l j)]
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, integral_const_mul]

/-- **Polynomial Gaussian integration by parts for `exactFHCoeffC`**: for every multivariate
polynomial `P`, the exact second-order Fourier--Hermite matrix satisfies
`exactFHCoeffC μ Λ P = Λᵀ * E[∇²P(μ + Λ *ᵥ ξ)] * Λ`. -/
theorem exactFHCoeffC_poly_eq {m : ℕ} (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (P : MvPolynomial (Fin m) ℝ) :
    exactFHCoeffC μ Λ (fun y ↦ MvPolynomial.eval y P) =
      Λᵀ * Matrix.of (fun a b ↦
        ∫ ξ : Fin m → ℝ, MvPolynomial.eval (μ + Λ *ᵥ ξ)
          (MvPolynomial.pderiv a (MvPolynomial.pderiv b P)) ∂γ[m]) * Λ := by
  ext j k; rw [exactFHCoeffC_apply]
  let Q : MvPolynomial (Fin m) ℝ := MvPolynomial.aeval (affineSubst μ Λ) P
  have hdelta : ∀ ξ : Fin m → ℝ,
      MvPolynomial.eval ξ (MvPolynomial.pderiv k (MvPolynomial.X j) * Q) =
        MvPolynomial.eval ξ Q * (1 : Matrix (Fin m) (Fin m) ℝ) j k := fun ξ ↦ by
    rw [map_mul, MvPolynomial.pderiv_X, Pi.single_apply, Matrix.one_apply]
    by_cases hkj : j = k <;> simp [hkj]
  have hint_delta : Integrable
      (fun ξ : Fin m → ℝ ↦ MvPolynomial.eval ξ Q * (1 : Matrix (Fin m) (Fin m) ℝ) j k) γ[m] := by
    rw [show (fun ξ : Fin m → ℝ ↦ MvPolynomial.eval ξ Q * (1 : Matrix (Fin m) (Fin m) ℝ) j k) =
      fun ξ ↦ MvPolynomial.eval ξ (MvPolynomial.pderiv k (MvPolynomial.X j) * Q) from
      funext fun ξ ↦ (hdelta ξ).symm]
    exact integrable_eval_mvPoly _
  have hsub : (∫ ξ : Fin m → ℝ,
        MvPolynomial.eval (μ + Λ *ᵥ ξ) P * (ξ j * ξ k - (1 : Matrix (Fin m) (Fin m) ℝ) j k) ∂γ[m]) =
      ∫ ξ : Fin m → ℝ, MvPolynomial.eval ξ (MvPolynomial.pderiv k Q) * ξ j ∂γ[m] := by
    rw [show (fun ξ : Fin m → ℝ ↦
          MvPolynomial.eval (μ + Λ *ᵥ ξ) P * (ξ j * ξ k - (1 : Matrix (Fin m) (Fin m) ℝ) j k)) =
        fun ξ ↦ MvPolynomial.eval ξ (MvPolynomial.X j * Q) * ξ k -
          MvPolynomial.eval ξ Q * (1 : Matrix (Fin m) (Fin m) ℝ) j k by
        ext ξ; rw [← eval_affineSubst, map_mul, MvPolynomial.eval_X]; ring,
      integral_sub (integrable_eval_mvPoly_mul_coord (MvPolynomial.X j * Q) k) hint_delta,
      integral_eval_mul_coord_eq_integral_pderiv (MvPolynomial.X j * Q) k, MvPolynomial.pderiv_mul,
      show (fun ξ : Fin m → ℝ ↦ MvPolynomial.eval ξ
          (MvPolynomial.pderiv k (MvPolynomial.X j) * Q +
            MvPolynomial.X j * MvPolynomial.pderiv k Q)) =
        fun ξ ↦ MvPolynomial.eval ξ Q * (1 : Matrix (Fin m) (Fin m) ℝ) j k +
          MvPolynomial.eval ξ (MvPolynomial.pderiv k Q) * ξ j by
        ext ξ; rw [map_add, hdelta ξ, map_mul, MvPolynomial.eval_X]; ring,
      integral_add hint_delta (integrable_eval_mvPoly_mul_coord (MvPolynomial.pderiv k Q) j)]
    ring
  rw [hsub, integral_eval_mul_coord_eq_integral_pderiv (MvPolynomial.pderiv k Q) j]
  have hd2Q : MvPolynomial.pderiv j (MvPolynomial.pderiv k Q) =
      ∑ b : Fin m, ∑ a : Fin m, MvPolynomial.C (Λ a j * Λ b k) *
        MvPolynomial.aeval (affineSubst μ Λ)
          (MvPolynomial.pderiv a (MvPolynomial.pderiv b P)) := by
    rw [pderiv_aeval_affineSubst μ Λ P k, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [MvPolynomial.pderiv_C_mul, pderiv_aeval_affineSubst μ Λ (MvPolynomial.pderiv b P) j,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [map_mul, ← mul_assoc, mul_comm (MvPolynomial.C (Λ b k))]
  have hint_ab : ∀ a b : Fin m, Integrable (fun ξ : Fin m → ℝ ↦
      (Λ a j * Λ b k) * MvPolynomial.eval (μ + Λ *ᵥ ξ)
        (MvPolynomial.pderiv a (MvPolynomial.pderiv b P))) γ[m] :=
    fun a b ↦ (integrable_eval_affine μ Λ _).const_mul _
  rw [show (fun ξ : Fin m → ℝ ↦
        MvPolynomial.eval ξ (MvPolynomial.pderiv j (MvPolynomial.pderiv k Q))) =
      fun ξ ↦ ∑ b : Fin m, ∑ a : Fin m, (Λ a j * Λ b k) *
        MvPolynomial.eval (μ + Λ *ᵥ ξ) (MvPolynomial.pderiv a (MvPolynomial.pderiv b P)) by
      ext ξ; rw [hd2Q]; simp only [map_sum, map_mul, MvPolynomial.eval_C, eval_affineSubst],
    integral_finsetSum Finset.univ fun b _ ↦ integrable_finsetSum Finset.univ fun a _ ↦ hint_ab a b]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun a _ ↦ hint_ab a b]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [integral_const_mul]; ring

end PolynomialStein

/-! ### 2. Third-Order `2m`-Point Spherical Cubature Rule and Degree-4 Counterexamples -/

section SphericalCubature3

/-- The `2m`-point third-order symmetric spherical cubature rule on `ℝ^m`, with axial nodes
`+√m • e_j` (`0 ≤ i < m`) and `-√m • e_j` (`m ≤ i < 2m`) and uniform weights `1 / (2m)`. -/
def sphericalCubature3Rule (m : ℕ) : GaussianRule m (2 * m) where
  nodes i :=
    if h : (i : ℕ) < m then Real.sqrt m • Pi.single ⟨i, h⟩ 1
    else -Real.sqrt m • Pi.single ⟨(i : ℕ) - m, by omega⟩ 1
  weights _ := 1 / (2 * (m : ℝ))

/-- Explicit constructor form of `sphericalCubature3Rule`. -/
theorem sphericalCubature3Rule_def (m : ℕ) :
    sphericalCubature3Rule m =
      ⟨fun i ↦ if h : (i : ℕ) < m then Real.sqrt m • Pi.single ⟨i, h⟩ 1
        else -Real.sqrt m • Pi.single ⟨(i : ℕ) - m, by omega⟩ 1,
       fun _ ↦ 1 / (2 * (m : ℝ))⟩ := by
  unfold sphericalCubature3Rule; rfl

@[simp, grind =] theorem sphericalCubature3Rule_nodes (m : ℕ) (i : Fin (2 * m)) :
    (sphericalCubature3Rule m).nodes i =
      if h : (i : ℕ) < m then Real.sqrt m • Pi.single ⟨i, h⟩ 1
      else -Real.sqrt m • Pi.single ⟨(i : ℕ) - m, by omega⟩ 1 := by
  rw [sphericalCubature3Rule_def]

@[simp, grind =] theorem sphericalCubature3Rule_weights (m : ℕ) (i : Fin (2 * m)) :
    (sphericalCubature3Rule m).weights i = 1 / (2 * (m : ℝ)) := by
  rw [sphericalCubature3Rule_def]

/-- Evaluation of `sphericalCubature3Rule m` decomposed into the `m` antipodal axial pairs
`±√m • Pi.single j 1`. -/
theorem sphericalCubature3Rule_eval (m : ℕ) (g : (Fin m → ℝ) → ℝ) :
    (sphericalCubature3Rule m).eval g =
      (1 / (2 * (m : ℝ))) * ∑ j : Fin m,
        (g (Real.sqrt m • Pi.single j 1) + g (-Real.sqrt m • Pi.single j 1)) := by
  rw [GaussianRule.eval_apply]
  simp only [sphericalCubature3Rule_weights, ← Finset.mul_sum]; congr 1
  let e : Fin m ⊕ Fin m ≃ Fin (2 * m) := finSumFinEquiv.trans (finCongr (Nat.two_mul m).symm)
  rw [(Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (sphericalCubature3Rule m).nodes (e (Sum.inl j)) = Real.sqrt m • Pi.single j 1 := by
    have hlt : ((e (Sum.inl j) : Fin (2 * m)) : ℕ) < m := by simp [e, finSumFinEquiv_apply_left]
    have hj : (⟨(e (Sum.inl j) : ℕ), hlt⟩ : Fin m) = j := by
      ext; simp [e, finSumFinEquiv_apply_left]
    dsimp only [sphericalCubature3Rule]; simp only [hlt, ↓reduceDIte, hj]
  have h2 : (sphericalCubature3Rule m).nodes (e (Sum.inr j)) = -Real.sqrt m • Pi.single j 1 := by
    have hval : ((e (Sum.inr j) : Fin (2 * m)) : ℕ) = j + m := by
      simp [e, finSumFinEquiv_apply_right]
    have hnlt : ¬ ((e (Sum.inr j) : Fin (2 * m)) : ℕ) < m := by omega
    have hj : (⟨(e (Sum.inr j) : ℕ) - m, by omega⟩ : Fin m) = j := by ext; simp [hval]
    dsimp only [sphericalCubature3Rule]; simp only [hnlt, ↓reduceDIte, hj]
  rw [h1, h2]

/-- For `1 ≤ m`, all weights `1 / (2m)` of `sphericalCubature3Rule m` are strictly positive. -/
theorem sphericalCubature3Rule_isPositive (m : ℕ) (hm : 1 ≤ m) :
    (sphericalCubature3Rule m).IsPositive := by
  rw [GaussianRule.isPositive_iff]; intro i
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [sphericalCubature3Rule_weights]; positivity

/-- For `1 ≤ m`, the weights of `sphericalCubature3Rule m` sum to `1`. -/
theorem sphericalCubature3Rule_sum_weights (m : ℕ) (hm : 1 ≤ m) :
    ∑ i : Fin (2 * m), (sphericalCubature3Rule m).weights i = 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  simp only [sphericalCubature3Rule_weights, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hm_ne]

private lemma sphericalCubature3Rule_eval_flipCoord (m : ℕ) (r : Fin m) (g : (Fin m → ℝ) → ℝ) :
    (sphericalCubature3Rule m).eval (fun x ↦ g (flipCoord r x)) =
      (sphericalCubature3Rule m).eval g := by
  rw [sphericalCubature3Rule_eval, sphericalCubature3Rule_eval]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change g (flipCoord r (Real.sqrt m • (Pi.single j 1 : Fin m → ℝ))) +
      g (flipCoord r (-Real.sqrt m • (Pi.single j 1 : Fin m → ℝ))) = _
  rw [flipCoord_smul_single, flipCoord_smul_single]
  by_cases hjr : j = r
  · subst hjr; simp [add_comm]
  · simp [hjr]

/-- **Total-degree-3 exactness of `sphericalCubature3Rule`**: for `1 ≤ m`, the `2m`-point spherical
cubature rule integrates every multivariate polynomial of total degree at most `3` exactly against
the standard Gaussian measure `γ[m]`. -/
theorem sphericalCubature3Rule_isExactOfDegree (m : ℕ) (hm : 1 ≤ m) :
    (sphericalCubature3Rule m).IsExactOfDegree 3 := by
  rw [GaussianRule.isExactOfDegree_iff_monomial]; intro e he
  by_cases hodd : ∃ r : Fin m, Odd (e r)
  · obtain ⟨r, hr⟩ := hodd
    rw [eval_prod_pow_eq_zero_of_odd hr
        (sphericalCubature3Rule_eval_flipCoord m r fun y ↦ ∏ j : Fin m, y j ^ e j),
      integral_prod_pow_eq_zero_of_odd hr]
  · have heven : ∀ r : Fin m, Even (e r) := fun r ↦ Nat.not_odd_iff_even.mp fun hr ↦ hodd ⟨r, hr⟩
    rcases even_monomial_cases_le_five (he.trans (by omega)) heven with
      rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, k, _, rfl⟩
    · simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one]
      rw [GaussianRule.eval_const, sphericalCubature3Rule_sum_weights m hm, one_mul]
      simp [integral_const]
    · simp_rw [fun (x : Fin m → ℝ) ↦
        prod_apply_single (fun s n ↦ x s ^ n) (fun _ ↦ pow_zero _) j 2]
      rw [integral_coord_pow_pi, integral_sq_stdGaussian, sphericalCubature3Rule_eval,
        Finset.sum_eq_single j (fun s _ hsj ↦ by simp [Pi.single_eq_of_ne hsj.symm])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, neg_sq,
        Real.sq_sqrt (Nat.cast_nonneg m)]
      field_simp [hm_ne]; ring
    · exfalso; rw [sum_pi_single_fin] at he; omega
    · exfalso; simp only [Pi.add_apply, Finset.sum_add_distrib, sum_pi_single_fin] at he; omega

/-- For `1 ≤ m`, `sphericalCubature3Rule m` computes exact second-order Fourier--Hermite
coefficients `(fhCoeffA, fhCoeffB, fhCoeffC)` for every affine polynomial (`P.totalDegree ≤ 1`). -/
theorem fhCoeff_sphericalCubature3Rule_affine_eq_exact {m : ℕ} (hm : 1 ≤ m)
    (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) {P : MvPolynomial (Fin m) ℝ}
    (hP : P.totalDegree ≤ 1) :
    fhCoeffA (sphericalCubature3Rule m) μ Λ (fun y ↦ MvPolynomial.eval y P) =
        exactFHCoeffA μ Λ (fun y ↦ MvPolynomial.eval y P) ∧
      fhCoeffB (sphericalCubature3Rule m) μ Λ (fun y ↦ MvPolynomial.eval y P) =
        exactFHCoeffB μ Λ (fun y ↦ MvPolynomial.eval y P) ∧
      fhCoeffC (sphericalCubature3Rule m) μ Λ (fun y ↦ MvPolynomial.eval y P) =
        exactFHCoeffC μ Λ (fun y ↦ MvPolynomial.eval y P) :=
  fhCoeff_eq_exact_of_poly (sphericalCubature3Rule_isExactOfDegree m hm) μ Λ hP

/-- For `1 ≤ m`, `sphericalCubature3Rule m` computes exact zeroth- and first-order Fourier--Hermite
coefficients `(fhCoeffA, fhCoeffB)` for every quadratic polynomial (`P.totalDegree ≤ 2`). -/
theorem fhCoeffAB_sphericalCubature3Rule_quad_eq_exact {m : ℕ} (hm : 1 ≤ m)
    (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) {P : MvPolynomial (Fin m) ℝ}
    (hP : P.totalDegree ≤ 2) :
    fhCoeffA (sphericalCubature3Rule m) μ Λ (fun y ↦ MvPolynomial.eval y P) =
        exactFHCoeffA μ Λ (fun y ↦ MvPolynomial.eval y P) ∧
      fhCoeffB (sphericalCubature3Rule m) μ Λ (fun y ↦ MvPolynomial.eval y P) =
        exactFHCoeffB μ Λ (fun y ↦ MvPolynomial.eval y P) :=
  ⟨fhCoeffA_eq_exact_of_poly ((sphericalCubature3Rule_isExactOfDegree m hm).mono (by omega)) μ Λ hP,
   fhCoeffB_eq_exact_of_poly (sphericalCubature3Rule_isExactOfDegree m hm) μ Λ hP⟩

/-- **Degree-4 failure of `sphericalCubature3Rule` on `x ↦ x j ^ 2`**: under `(μ, Λ) = (0, 1)`,
the exact `(j, j)`-entry of `C_G` is `2`, whereas `sphericalCubature3Rule m` produces `m - 1`. -/
theorem fhCoeffC_sphericalCubature3Rule_coord_sq {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    exactFHCoeffC 0 1 (fun x ↦ x j ^ 2) j j = 2 ∧
      fhCoeffC (sphericalCubature3Rule m) 0 1 (fun x ↦ x j ^ 2) j j = (m : ℝ) - 1 := by
  refine ⟨?_, ?_⟩
  · have hd2 : MvPolynomial.pderiv j
        (MvPolynomial.pderiv j (MvPolynomial.X j ^ 2 : MvPolynomial (Fin m) ℝ)) =
        MvPolynomial.C 2 := by
      rw [sq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul, mul_one,
        ← two_mul, ← map_ofNat MvPolynomial.C 2, MvPolynomial.pderiv_C_mul,
        MvPolynomial.pderiv_X_self, mul_one]
    have hexact := congr_fun (congr_fun
      (exactFHCoeffC_poly_eq 0 1 (MvPolynomial.X j ^ 2 : MvPolynomial (Fin m) ℝ)) j) j
    rw [show (fun x : Fin m → ℝ ↦ x j ^ 2) =
        fun x ↦ MvPolynomial.eval x (MvPolynomial.X j ^ 2 : MvPolynomial (Fin m) ℝ) by ext x; simp,
      hexact, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.of_apply, hd2]
    simp [integral_const]
  · rw [fhCoeffC_apply, show (∑ i : Fin (2 * m), (sphericalCubature3Rule m).weights i *
          (0 + (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ (sphericalCubature3Rule m).nodes i) j ^ 2 *
          ((sphericalCubature3Rule m).nodes i j * (sphericalCubature3Rule m).nodes i j -
            (1 : Matrix (Fin m) (Fin m) ℝ) j j)) =
        (sphericalCubature3Rule m).eval (fun x ↦ x j ^ 2 * (x j * x j - 1)) by
      rw [GaussianRule.eval_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_assoc],
      sphericalCubature3Rule_eval,
      Finset.sum_eq_single j (fun s _ hsj ↦ by simp [Pi.single_eq_of_ne hsj.symm])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    have hsq : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg m)
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, neg_sq,
      Real.sq_sqrt (Nat.cast_nonneg m), neg_mul, mul_neg, neg_neg, hsq]
    field_simp [hm_ne]; ring

/-- Whenever `1 ≤ m` and `m ≠ 3`, `sphericalCubature3Rule m` fails to recover `exactFHCoeffC` on
the single-coordinate quadratic `x ↦ x j ^ 2`. -/
theorem fhCoeffC_sphericalCubature3Rule_coord_sq_ne_exact {m : ℕ} (hm : 1 ≤ m) (hm3 : m ≠ 3)
    (j : Fin m) :
    fhCoeffC (sphericalCubature3Rule m) 0 1 (fun x ↦ x j ^ 2) ≠
      exactFHCoeffC 0 1 (fun x ↦ x j ^ 2) := by
  intro heq
  obtain ⟨hex, hcub⟩ := fhCoeffC_sphericalCubature3Rule_coord_sq hm j
  have hjj := congr_fun (congr_fun heq j) j
  rw [hcub, hex] at hjj
  exact hm3 (by exact_mod_cast (by linarith : (m : ℝ) = 3))

/-- **Uniform degree-4 failure of `sphericalCubature3Rule` on `x ↦ ∑ j, x j ^ 2`**: for every
`1 ≤ m` (including `m = 3`), `exactFHCoeffC` equals `2 • 1`, whereas `sphericalCubature3Rule m`
produces the zero matrix `0 ≠ 2 • 1`. -/
theorem fhCoeffC_sphericalCubature3Rule_norm_sq {m : ℕ} (hm : 1 ≤ m) :
    exactFHCoeffC 0 1 (fun x ↦ ∑ j : Fin m, x j ^ 2) =
        (2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) ∧
      fhCoeffC (sphericalCubature3Rule m) 0 1 (fun x ↦ ∑ j : Fin m, x j ^ 2) = 0 ∧
      fhCoeffC (sphericalCubature3Rule m) 0 1 (fun x ↦ ∑ j : Fin m, x j ^ 2) ≠
        exactFHCoeffC 0 1 (fun x ↦ ∑ j : Fin m, x j ^ 2) := by
  have hex : exactFHCoeffC 0 1 (fun x ↦ ∑ j : Fin m, x j ^ 2) =
      (2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    let P : MvPolynomial (Fin m) ℝ := ∑ r : Fin m, MvPolynomial.X r ^ 2
    rw [show (fun x : Fin m → ℝ ↦ ∑ j : Fin m, x j ^ 2) = fun x ↦ MvPolynomial.eval x P by
        ext x; simp [P],
      exactFHCoeffC_poly_eq, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    ext a b
    have hdb : MvPolynomial.pderiv b P = MvPolynomial.C 2 * MvPolynomial.X b := by
      rw [show P = ∑ r : Fin m, MvPolynomial.X r ^ 2 from rfl, map_sum, Finset.sum_eq_single b]
      · rw [sq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul, mul_one,
          ← two_mul, ← map_ofNat MvPolynomial.C 2]
      · intro r _ hrb; rw [sq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hrb]; simp
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [Matrix.of_apply, hdb, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases hba : b = a
    · subst hba; simp [integral_const]
    · simp [hba, Ne.symm hba]
  have hcub : fhCoeffC (sphericalCubature3Rule m) 0 1 (fun x ↦ ∑ j : Fin m, x j ^ 2) = 0 := by
    have hax_sq : ∀ (a : ℝ) (u : Fin m), a ^ 2 = (m : ℝ) →
        (∑ r : Fin m, (a • (Pi.single u 1 : Fin m → ℝ)) r ^ 2) = (m : ℝ) := fun a u ha ↦ by
      rw [Finset.sum_eq_single u (fun r _ hr ↦ by simp [Pi.single_eq_of_ne hr])
        (fun h ↦ absurd (Finset.mem_univ u) h)]
      simpa using ha
    have hnorm : ∀ i : Fin (2 * m),
        (∑ r : Fin m, (sphericalCubature3Rule m).nodes i r ^ 2) = (m : ℝ) := fun i ↦ by
      dsimp only [sphericalCubature3Rule]
      by_cases hlt : (i : ℕ) < m
      · simp only [hlt, ↓reduceDIte]; exact hax_sq _ _ (Real.sq_sqrt (Nat.cast_nonneg m))
      · simp only [hlt, ↓reduceDIte]
        exact hax_sq _ _ (by rw [neg_sq, Real.sq_sqrt (Nat.cast_nonneg m)])
    have hc1 : fhCoeffC (sphericalCubature3Rule m) 0 1 (fun _ ↦ 1) = 0 := by
      have h1 := fhCoeffC_eq_exact_of_poly (sphericalCubature3Rule_isExactOfDegree m hm) 0 1
        (P := (1 : MvPolynomial (Fin m) ℝ)) (by simp)
      have hex1 := exactFHCoeffC_poly_eq 0 1 (1 : MvPolynomial (Fin m) ℝ)
      simp only [map_one, MvPolynomial.pderiv_one, map_zero, integral_zero] at h1 hex1
      rw [h1, hex1]; ext a b; simp [Matrix.mul_apply]
    ext a b
    rw [show fhCoeffC (sphericalCubature3Rule m) 0 1 (fun x ↦ ∑ j : Fin m, x j ^ 2) a b =
        (m : ℝ) * fhCoeffC (sphericalCubature3Rule m) 0 1 (fun _ ↦ 1) a b by
      rw [fhCoeffC_apply, fhCoeffC_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [zero_add, Matrix.one_mulVec, hnorm i, mul_one]; ring,
      hc1]; simp
  refine ⟨hex, hcub, ?_⟩
  rw [hcub, hex]; intro h0
  have h00 := congr_fun (congr_fun h0 ⟨0, hm⟩) ⟨0, hm⟩; simp at h00

/-- **Degree-4 mixed-monomial failure of `sphericalCubature3Rule 3`**: on `ℝ^3`, the mixed quartic
`x 0 ^ 2 * x 1 ^ 2` vanishes at all `6` axial nodes, whereas its Gaussian expectation is `1`. -/
theorem sphericalCubature3Rule_three_ne_integral_mixed_quartic :
    (sphericalCubature3Rule 3).eval (fun x ↦ x 0 ^ 2 * x 1 ^ 2) = 0 ∧
      ∫ x : Fin 3 → ℝ, x 0 ^ 2 * x 1 ^ 2 ∂γ[3] = 1 := by
  refine ⟨?_, integral_coord_sq_mul_coord_sq_pi (by decide : (0 : Fin 3) ≠ 1)⟩
  rw [sphericalCubature3Rule_eval, Fin.sum_univ_three]; simp

end SphericalCubature3

/-! ### 3. Fifth-Order `(2m^2 + 1)`-Point Symmetric McNamee--Stenger Cubature Rule -/

section McNameeStenger5

/-- The `(2m^2 + 1)`-point fifth-order symmetric McNamee--Stenger cubature rule on `ℝ^m`,
consisting of:
* `1` origin node `0` with weight `2 / (m + 2)`,
* `2m` axial nodes `±√(m + 2) • e_j` (`j : Fin m`) with weight `(4 - m) / (2 * (m + 2)^2)`, and
* `2m(m - 1)` diagonal nodes `±√((m + 2) / 2) • e_j ± √((m + 2) / 2) • e_k` (`j < k`) with
  weight `1 / (m + 2)^2`. -/
def mcNameeStenger5Rule (m : ℕ) : GaussianRule m (2 * m ^ 2 + 1) where
  nodes i :=
    match ((Equiv.sumCongr (Equiv.refl (Fin 1))
        ((Equiv.prodCongr (Equiv.refl (Fin 2)) finProdFinEquiv).trans finProdFinEquiv)).trans
        (finSumFinEquiv.trans (finCongr (by ring : 1 + 2 * (m * m) = 2 * m ^ 2 + 1)))).symm i with
    | Sum.inl _ => 0
    | Sum.inr (s, j, k) =>
      let r₁ := Real.sqrt ((m : ℝ) + 2)
      let r₂ := Real.sqrt (((m : ℝ) + 2) / 2)
      if j = k then (if s = 0 then r₁ else -r₁) • Pi.single j 1
      else if j < k then
        if s = 0 then r₂ • Pi.single j 1 + r₂ • Pi.single k 1
        else -r₂ • Pi.single j 1 - r₂ • Pi.single k 1
      else
        if s = 0 then r₂ • Pi.single k 1 - r₂ • Pi.single j 1
        else -r₂ • Pi.single k 1 + r₂ • Pi.single j 1
  weights i :=
    match ((Equiv.sumCongr (Equiv.refl (Fin 1))
        ((Equiv.prodCongr (Equiv.refl (Fin 2)) finProdFinEquiv).trans finProdFinEquiv)).trans
        (finSumFinEquiv.trans (finCongr (by ring : 1 + 2 * (m * m) = 2 * m ^ 2 + 1)))).symm i with
    | Sum.inl _ => 2 / ((m : ℝ) + 2)
    | Sum.inr (_, j, k) =>
      if j = k then (4 - (m : ℝ)) / (2 * ((m : ℝ) + 2) ^ 2) else 1 / ((m : ℝ) + 2) ^ 2

/-- Explicit constructor form of `mcNameeStenger5Rule`. -/
theorem mcNameeStenger5Rule_def (m : ℕ) :
    mcNameeStenger5Rule m =
      ⟨fun i ↦ match ((Equiv.sumCongr (Equiv.refl (Fin 1))
          ((Equiv.prodCongr (Equiv.refl (Fin 2)) finProdFinEquiv).trans finProdFinEquiv)).trans
          (finSumFinEquiv.trans (finCongr (by ring : 1 + 2 * (m * m) = 2 * m ^ 2 + 1)))).symm i with
        | Sum.inl _ => 0
        | Sum.inr (s, j, k) =>
          let r₁ := Real.sqrt ((m : ℝ) + 2)
          let r₂ := Real.sqrt (((m : ℝ) + 2) / 2)
          if j = k then (if s = 0 then r₁ else -r₁) • Pi.single j 1
          else if j < k then
            if s = 0 then r₂ • Pi.single j 1 + r₂ • Pi.single k 1
            else -r₂ • Pi.single j 1 - r₂ • Pi.single k 1
          else
            if s = 0 then r₂ • Pi.single k 1 - r₂ • Pi.single j 1
            else -r₂ • Pi.single k 1 + r₂ • Pi.single j 1,
       fun i ↦ match ((Equiv.sumCongr (Equiv.refl (Fin 1))
          ((Equiv.prodCongr (Equiv.refl (Fin 2)) finProdFinEquiv).trans finProdFinEquiv)).trans
          (finSumFinEquiv.trans (finCongr (by ring : 1 + 2 * (m * m) = 2 * m ^ 2 + 1)))).symm i with
        | Sum.inl _ => 2 / ((m : ℝ) + 2)
        | Sum.inr (_, j, k) =>
          if j = k then (4 - (m : ℝ)) / (2 * ((m : ℝ) + 2) ^ 2) else 1 / ((m : ℝ) + 2) ^ 2⟩ := by
  unfold mcNameeStenger5Rule; rfl

theorem mcNameeStenger5Rule_nodes (m : ℕ) (i : Fin (2 * m ^ 2 + 1)) :
    (mcNameeStenger5Rule m).nodes i =
      match ((Equiv.sumCongr (Equiv.refl (Fin 1))
          ((Equiv.prodCongr (Equiv.refl (Fin 2)) finProdFinEquiv).trans finProdFinEquiv)).trans
          (finSumFinEquiv.trans (finCongr (by ring : 1 + 2 * (m * m) = 2 * m ^ 2 + 1)))).symm i with
      | Sum.inl _ => 0
      | Sum.inr (s, j, k) =>
        let r₁ := Real.sqrt ((m : ℝ) + 2)
        let r₂ := Real.sqrt (((m : ℝ) + 2) / 2)
        if j = k then (if s = 0 then r₁ else -r₁) • Pi.single j 1
        else if j < k then
          if s = 0 then r₂ • Pi.single j 1 + r₂ • Pi.single k 1
          else -r₂ • Pi.single j 1 - r₂ • Pi.single k 1
        else
          if s = 0 then r₂ • Pi.single k 1 - r₂ • Pi.single j 1
          else -r₂ • Pi.single k 1 + r₂ • Pi.single j 1 := by
  rw [mcNameeStenger5Rule_def]

theorem mcNameeStenger5Rule_weights (m : ℕ) (i : Fin (2 * m ^ 2 + 1)) :
    (mcNameeStenger5Rule m).weights i =
      match ((Equiv.sumCongr (Equiv.refl (Fin 1))
          ((Equiv.prodCongr (Equiv.refl (Fin 2)) finProdFinEquiv).trans finProdFinEquiv)).trans
          (finSumFinEquiv.trans (finCongr (by ring : 1 + 2 * (m * m) = 2 * m ^ 2 + 1)))).symm i with
      | Sum.inl _ => 2 / ((m : ℝ) + 2)
      | Sum.inr (_, j, k) =>
        if j = k then (4 - (m : ℝ)) / (2 * ((m : ℝ) + 2) ^ 2) else 1 / ((m : ℝ) + 2) ^ 2 := by
  rw [mcNameeStenger5Rule_def]

private abbrev eVec {m : ℕ} (j : Fin m) : Fin m → ℝ := Pi.single j 1

private def diagQuad {m : ℕ} (g : (Fin m → ℝ) → ℝ) (c : ℝ) (u v : Fin m) : ℝ :=
  g (c • eVec u + c • eVec v) + g (c • eVec u - c • eVec v) +
    g (-c • eVec u + c • eVec v) + g (-c • eVec u - c • eVec v)

private def mcNameeStengerParamEquiv (m : ℕ) :
    Fin 1 ⊕ (Fin 2 × (Fin m × Fin m)) ≃ Fin (2 * m ^ 2 + 1) :=
  (Equiv.sumCongr (Equiv.refl (Fin 1))
    ((Equiv.prodCongr (Equiv.refl (Fin 2)) finProdFinEquiv).trans finProdFinEquiv)).trans
    (finSumFinEquiv.trans (finCongr (by ring : 1 + 2 * (m * m) = 2 * m ^ 2 + 1)))

private lemma mcNameeStengerParamEquiv_inl_zero (m : ℕ) :
    mcNameeStengerParamEquiv m (Sum.inl 0) = 0 := by
  ext; simp [mcNameeStengerParamEquiv, finSumFinEquiv_apply_left]

private lemma mcNameeStenger5Rule_nodes_inl (m : ℕ) (a : Fin 1) :
    (mcNameeStenger5Rule m).nodes (mcNameeStengerParamEquiv m (Sum.inl a)) = 0 := by
  dsimp only [mcNameeStenger5Rule]; erw [(mcNameeStengerParamEquiv m).symm_apply_apply]

private lemma mcNameeStenger5Rule_nodes_lt {m : ℕ} (s : Fin 2) {j k : Fin m} (hjk : j < k) :
    (mcNameeStenger5Rule m).nodes (mcNameeStengerParamEquiv m (Sum.inr (s, j, k))) =
      if s = 0 then Real.sqrt (((m : ℝ) + 2) / 2) • Pi.single j 1 +
          Real.sqrt (((m : ℝ) + 2) / 2) • Pi.single k 1
      else -Real.sqrt (((m : ℝ) + 2) / 2) • Pi.single j 1 -
        Real.sqrt (((m : ℝ) + 2) / 2) • Pi.single k 1 := by
  dsimp only [mcNameeStenger5Rule]; erw [(mcNameeStengerParamEquiv m).symm_apply_apply]
  simp [hjk.ne, hjk]

private lemma mcNameeStenger5Rule_nodes_gt {m : ℕ} (s : Fin 2) {j k : Fin m} (hkj : k < j) :
    (mcNameeStenger5Rule m).nodes (mcNameeStengerParamEquiv m (Sum.inr (s, j, k))) =
      if s = 0 then Real.sqrt (((m : ℝ) + 2) / 2) • Pi.single k 1 -
          Real.sqrt (((m : ℝ) + 2) / 2) • Pi.single j 1
      else -Real.sqrt (((m : ℝ) + 2) / 2) • Pi.single k 1 +
        Real.sqrt (((m : ℝ) + 2) / 2) • Pi.single j 1 := by
  dsimp only [mcNameeStenger5Rule]; erw [(mcNameeStengerParamEquiv m).symm_apply_apply]
  simp [hkj.ne', not_lt.mpr hkj.le]

private lemma mcNameeStenger5Rule_weights_eq (m : ℕ) (i : Fin (2 * m ^ 2 + 1)) :
    (mcNameeStenger5Rule m).weights i =
      match (mcNameeStengerParamEquiv m).symm i with
      | Sum.inl _ => 2 / ((m : ℝ) + 2)
      | Sum.inr (_, j, k) =>
        if j = k then (4 - (m : ℝ)) / (2 * ((m : ℝ) + 2) ^ 2) else 1 / ((m : ℝ) + 2) ^ 2 := rfl

@[simp, grind =] theorem mcNameeStenger5Rule_nodes_zero (m : ℕ) :
    (mcNameeStenger5Rule m).nodes 0 = 0 := by
  rw [← mcNameeStengerParamEquiv_inl_zero m, mcNameeStenger5Rule_nodes_inl]

@[simp, grind =] theorem mcNameeStenger5Rule_weights_zero (m : ℕ) :
    (mcNameeStenger5Rule m).weights 0 = 2 / ((m : ℝ) + 2) := by
  rw [← mcNameeStengerParamEquiv_inl_zero m, mcNameeStenger5Rule_weights_eq, Equiv.symm_apply_apply]

private lemma mcNameeStenger5Rule_nodes_axial (m : ℕ) (s : Fin 2) (j : Fin m) :
    (mcNameeStenger5Rule m).nodes (mcNameeStengerParamEquiv m (Sum.inr (s, j, j))) =
      (if s = 0 then Real.sqrt ((m : ℝ) + 2) else -Real.sqrt ((m : ℝ) + 2)) • Pi.single j 1 := by
  dsimp only [mcNameeStenger5Rule]; erw [(mcNameeStengerParamEquiv m).symm_apply_apply]; simp

private lemma mcNameeStenger5Rule_weights_axial (m : ℕ) (s : Fin 2) (j : Fin m) :
    (mcNameeStenger5Rule m).weights (mcNameeStengerParamEquiv m (Sum.inr (s, j, j))) =
      (4 - (m : ℝ)) / (2 * ((m : ℝ) + 2) ^ 2) := by
  rw [mcNameeStenger5Rule_weights_eq, Equiv.symm_apply_apply]; simp

private lemma sum_fin_prod_fin_split {m : ℕ} {α : Type*} [AddCommMonoid α]
    (F : Fin m → Fin m → α) :
    (∑ p : Fin m × Fin m, F p.1 p.2) =
      (∑ j : Fin m, F j j) +
        ∑ p : {p : Fin m × Fin m // p.1 < p.2}, (F p.1.1 p.1.2 + F p.1.2 p.1.1) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin m × Fin m ↦ p.1 = p.2),
    ← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun p : Fin m × Fin m ↦ ¬ p.1 = p.2) (fun p ↦ p.1 < p.2)]
  have hdiag : (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 = p.2), F p.1 p.2) =
      ∑ j : Fin m, F j j := by
    refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_
      (fun j _ ↦ ⟨(j, j), by simp, rfl⟩) ?_
    · rintro ⟨j₁, k₁⟩ hp₁ ⟨j₂, k₂⟩ hp₂ (rfl : j₁ = j₂)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂; subst hp₁ hp₂; rfl
    · rintro ⟨j, k⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; rw [hp]
  have hlt1 : (∑ p ∈ (Finset.univ.filter fun p : Fin m × Fin m ↦ ¬ p.1 = p.2).filter
        (fun p ↦ p.1 < p.2), F p.1 p.2) =
      ∑ p : {p : Fin m × Fin m // p.1 < p.2}, F p.1.1 p.1.2 := by
    refine Finset.sum_bij (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h) ?_ (fun _ _ ↦ rfl)
    rintro ⟨⟨j, k⟩, hjk⟩ _; dsimp only at hjk
    exact ⟨(j, k), by simp [hjk, hjk.ne], rfl⟩
  have hlt2 : (∑ p ∈ (Finset.univ.filter fun p : Fin m × Fin m ↦ ¬ p.1 = p.2).filter
        (fun p ↦ ¬ p.1 < p.2), F p.1 p.2) =
      ∑ p : {p : Fin m × Fin m // p.1 < p.2}, F p.1.2 p.1.1 := by
    refine Finset.sum_bij (fun p hp ↦ ⟨(p.2, p.1), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact lt_of_le_of_ne (not_lt.mp hp.2) (Ne.symm hp.1)⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨j₁, k₁⟩ _ ⟨j₂, k₂⟩ _ h; cases Subtype.ext_iff.mp h; rfl
    · rintro ⟨⟨j, k⟩, hjk⟩ _; dsimp only at hjk
      exact ⟨(k, j), by simp [hjk.ne', hjk.le], rfl⟩
  rw [hdiag, hlt1, hlt2, ← Finset.sum_add_distrib]

/-- **Evaluation decomposition of `mcNameeStenger5Rule`**: `(mcNameeStenger5Rule m).eval g` splits
explicitly into the origin evaluation, the `m` axial pairs `±√(m + 2) • e_j`, and the `m(m - 1)/2`
four-sign diagonal blocks `±√((m + 2) / 2) • e_j ± √((m + 2) / 2) • e_k` (`j < k`). -/
theorem mcNameeStenger5Rule_eval (m : ℕ) (g : (Fin m → ℝ) → ℝ) :
    (mcNameeStenger5Rule m).eval g =
      (2 / ((m : ℝ) + 2)) * g 0 +
        ((4 - (m : ℝ)) / (2 * ((m : ℝ) + 2) ^ 2)) *
          ∑ j : Fin m,
            (g (Real.sqrt ((m : ℝ) + 2) • Pi.single j 1) +
              g (-Real.sqrt ((m : ℝ) + 2) • Pi.single j 1)) +
        (1 / ((m : ℝ) + 2) ^ 2) *
          ∑ p : {p : Fin m × Fin m // p.1 < p.2},
            (g (Real.sqrt (((m : ℝ) + 2) / 2) • Pi.single p.1.1 1 +
                Real.sqrt (((m : ℝ) + 2) / 2) • Pi.single p.1.2 1) +
              g (Real.sqrt (((m : ℝ) + 2) / 2) • Pi.single p.1.1 1 -
                Real.sqrt (((m : ℝ) + 2) / 2) • Pi.single p.1.2 1) +
              g (-Real.sqrt (((m : ℝ) + 2) / 2) • Pi.single p.1.1 1 +
                Real.sqrt (((m : ℝ) + 2) / 2) • Pi.single p.1.2 1) +
              g (-Real.sqrt (((m : ℝ) + 2) / 2) • Pi.single p.1.1 1 -
                Real.sqrt (((m : ℝ) + 2) / 2) • Pi.single p.1.2 1)) := by
  rw [GaussianRule.eval_apply,
    (Fintype.sum_equiv (mcNameeStengerParamEquiv m) _ _ fun _ ↦ rfl).symm,
    Fintype.sum_sum_type, Fin.sum_univ_one, mcNameeStengerParamEquiv_inl_zero,
    mcNameeStenger5Rule_weights_zero, mcNameeStenger5Rule_nodes_zero,
    Fintype.sum_prod_type, Finset.sum_comm]
  let F : Fin m → Fin m → ℝ := fun j k ↦
    ∑ s : Fin 2, (mcNameeStenger5Rule m).weights (mcNameeStengerParamEquiv m (Sum.inr (s, j, k))) *
      g ((mcNameeStenger5Rule m).nodes (mcNameeStengerParamEquiv m (Sum.inr (s, j, k))))
  have hsum_F : (∑ y : Fin m × Fin m, ∑ s : Fin 2,
      (mcNameeStenger5Rule m).weights (mcNameeStengerParamEquiv m (Sum.inr (s, y))) *
        g ((mcNameeStenger5Rule m).nodes (mcNameeStengerParamEquiv m (Sum.inr (s, y))))) =
      ∑ p : Fin m × Fin m, F p.1 p.2 := Finset.sum_congr rfl fun ⟨_, _⟩ _ ↦ rfl
  rw [hsum_F, sum_fin_prod_fin_split F, ← add_assoc, Finset.mul_sum, Finset.mul_sum]
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [F, Fin.sum_univ_two, mcNameeStenger5Rule_weights_axial,
      mcNameeStenger5Rule_nodes_axial, ↓reduceIte, h10]; ring
  · refine Finset.sum_congr rfl fun ⟨⟨j, k⟩, hjk⟩ _ ↦ ?_
    dsimp only [F] at hjk ⊢
    simp only [Fin.sum_univ_two, mcNameeStenger5Rule_weights_eq,
      mcNameeStenger5Rule_nodes_lt _ hjk, mcNameeStenger5Rule_nodes_gt _ hjk,
      Equiv.symm_apply_apply, hjk.ne, hjk.ne', ↓reduceIte, h10]
    ring

private lemma mcNameeStenger5Rule_eval_diagQuad (m : ℕ) (g : (Fin m → ℝ) → ℝ) :
    (mcNameeStenger5Rule m).eval g =
      (2 / ((m : ℝ) + 2)) * g 0 +
        ((4 - (m : ℝ)) / (2 * ((m : ℝ) + 2) ^ 2)) *
          ∑ j : Fin m, (g (Real.sqrt ((m : ℝ) + 2) • eVec j) +
            g (-Real.sqrt ((m : ℝ) + 2) • eVec j)) +
        (1 / ((m : ℝ) + 2) ^ 2) *
          ∑ p : {p : Fin m × Fin m // p.1 < p.2},
            diagQuad g (Real.sqrt (((m : ℝ) + 2) / 2)) p.1.1 p.1.2 := by
  rw [mcNameeStenger5Rule_eval]; simp only [diagQuad, eVec]

/-- The weights of `mcNameeStenger5Rule m` sum to `1`. -/
theorem mcNameeStenger5Rule_sum_weights (m : ℕ) :
    ∑ i : Fin (2 * m ^ 2 + 1), (mcNameeStenger5Rule m).weights i = 1 := by
  have h1 := mcNameeStenger5Rule_eval_diagQuad m (fun _ ↦ 1)
  rw [GaussianRule.eval_const, mul_one] at h1
  have hcard : 2 * (Fintype.card {p : Fin m × Fin m // p.1 < p.2} : ℝ) =
      (m : ℝ) ^ 2 - (m : ℝ) := by
    have hsplit := sum_fin_prod_fin_split (m := m) (fun _ _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hsplit
    push_cast at hsplit; nlinarith
  simp only [diagQuad, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  rw [h1]; field_simp [hm2]; nlinarith [hcard]

/-- **Positivity characterization of `mcNameeStenger5Rule`**: for `1 ≤ m`, all `2m^2 + 1` weights
of `mcNameeStenger5Rule m` are strictly positive if and only if `m ≤ 3`. -/
theorem mcNameeStenger5Rule_isPositive_iff (m : ℕ) (hm : 1 ≤ m) :
    (mcNameeStenger5Rule m).IsPositive ↔ m ≤ 3 := by
  rw [GaussianRule.isPositive_iff]
  constructor
  · intro hpos
    have hax := hpos (mcNameeStengerParamEquiv m (Sum.inr (0, ⟨0, hm⟩, ⟨0, hm⟩)))
    rw [mcNameeStenger5Rule_weights_axial] at hax
    have hnum : 0 < 4 - (m : ℝ) := (div_pos_iff_of_pos_right (by positivity)).mp hax
    have hm_nat : m < 4 := by exact_mod_cast (by linarith : (m : ℝ) < 4)
    omega
  · intro hm3 i
    obtain ⟨p, rfl⟩ := (mcNameeStengerParamEquiv m).surjective i
    rcases p with u | ⟨s, j, k⟩
    · rw [Subsingleton.elim u 0, mcNameeStengerParamEquiv_inl_zero,
        mcNameeStenger5Rule_weights_zero]; positivity
    · rw [mcNameeStenger5Rule_weights_eq, Equiv.symm_apply_apply]
      by_cases hjk : j = k
      · simp only [hjk, ↓reduceIte]
        have hm_le : (m : ℝ) ≤ 3 := by exact_mod_cast hm3
        have hnum : 0 < 4 - (m : ℝ) := by linarith
        positivity
      · simp only [hjk, ↓reduceIte]; positivity

/-- For `1 ≤ m ≤ 3`, `mcNameeStenger5Rule m` is strictly positive. -/
theorem mcNameeStenger5Rule_isPositive (m : ℕ) (hm₁ : 1 ≤ m) (hm₃ : m ≤ 3) :
    (mcNameeStenger5Rule m).IsPositive :=
  (mcNameeStenger5Rule_isPositive_iff m hm₁).mpr hm₃

/-- At `m = 4`, all weights of `mcNameeStenger5Rule 4` are nonnegative, the axial weight vanishes
(`w₁ = 0`), and `mcNameeStenger5Rule 4` reduces to a `25`-point positive rule supported on the
origin (`w₀ = 1/3`) and the `24` diagonal nodes (`w₂ = 1/36`). -/
theorem mcNameeStenger5Rule_four_axial_weight_zero :
    (∀ i : Fin (2 * 4 ^ 2 + 1), 0 ≤ (mcNameeStenger5Rule 4).weights i) ∧
      (∃ i : Fin (2 * 4 ^ 2 + 1),
        (mcNameeStenger5Rule 4).nodes i = Real.sqrt 6 • Pi.single 0 1 ∧
          (mcNameeStenger5Rule 4).weights i = 0) ∧
      ∀ g : (Fin 4 → ℝ) → ℝ,
        (mcNameeStenger5Rule 4).eval g =
          (1 / 3) * g 0 +
            (1 / 36) * ∑ p : {p : Fin 4 × Fin 4 // p.1 < p.2},
              (g (Real.sqrt 3 • Pi.single p.1.1 1 + Real.sqrt 3 • Pi.single p.1.2 1) +
                g (Real.sqrt 3 • Pi.single p.1.1 1 - Real.sqrt 3 • Pi.single p.1.2 1) +
                g (-Real.sqrt 3 • Pi.single p.1.1 1 + Real.sqrt 3 • Pi.single p.1.2 1) +
                g (-Real.sqrt 3 • Pi.single p.1.1 1 - Real.sqrt 3 • Pi.single p.1.2 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨p, rfl⟩ := (mcNameeStengerParamEquiv 4).surjective i
    rcases p with u | ⟨s, j, k⟩
    · rw [Subsingleton.elim u 0, mcNameeStengerParamEquiv_inl_zero,
        mcNameeStenger5Rule_weights_zero]; positivity
    · rw [mcNameeStenger5Rule_weights_eq, Equiv.symm_apply_apply]
      by_cases hjk : j = k
      · simp [hjk]
      · simp [hjk]; norm_num
  · refine ⟨mcNameeStengerParamEquiv 4 (Sum.inr (0, 0, 0)), ?_, ?_⟩
    · have hn := mcNameeStenger5Rule_nodes_axial 4 0 0
      simp only [↓reduceIte] at hn; rw [hn, show ((4 : ℕ) : ℝ) + 2 = 6 by norm_num]
    · rw [mcNameeStenger5Rule_weights_axial]; norm_num
  · intro g; rw [mcNameeStenger5Rule_eval]
    rw [show (((4 : ℕ) : ℝ) + 2) / 2 = 3 by norm_num,
      show (2 : ℝ) / (((4 : ℕ) : ℝ) + 2) = 1 / 3 by norm_num,
      show (4 - ((4 : ℕ) : ℝ)) / (2 * (((4 : ℕ) : ℝ) + 2) ^ 2) = 0 by norm_num,
      show (1 : ℝ) / (((4 : ℕ) : ℝ) + 2) ^ 2 = 1 / 36 by norm_num]
    ring

/-- For `5 ≤ m`, the axial nodes of `mcNameeStenger5Rule m` carry strictly negative weight
`(4 - m) / (2 * (m + 2)^2) < 0`. -/
theorem mcNameeStenger5Rule_exists_neg_axial_weight (m : ℕ) (hm : 5 ≤ m) :
    ∃ i : Fin (2 * m ^ 2 + 1),
      (mcNameeStenger5Rule m).weights i = (4 - (m : ℝ)) / (2 * ((m : ℝ) + 2) ^ 2) ∧
        (mcNameeStenger5Rule m).weights i < 0 := by
  refine ⟨mcNameeStengerParamEquiv m (Sum.inr (0, ⟨0, by omega⟩, ⟨0, by omega⟩)),
    mcNameeStenger5Rule_weights_axial m 0 ⟨0, by omega⟩, ?_⟩
  rw [mcNameeStenger5Rule_weights_axial]
  have hm5 : (5 : ℝ) ≤ m := by exact_mod_cast hm
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- At `m = 1`, the `3`-point McNamee--Stenger rule `mcNameeStenger5Rule 1` coincides on every
integrand with the `3`-point Gauss--Hermite rule `gaussHermiteRule 1 3`. -/
theorem mcNameeStenger5Rule_one_eval_eq_gaussHermiteRule (g : (Fin 1 → ℝ) → ℝ) :
    (mcNameeStenger5Rule 1).eval g = (gaussHermiteRule 1 3).eval g := by
  obtain ⟨hn0, hn1, hn2⟩ := gaussHermite1DRule_three_nodes
  obtain ⟨hw0, hw1, hw2⟩ := gaussHermite1DRule_three_weights
  rw [mcNameeStenger5Rule_eval, Fin.sum_univ_one]
  have hempty : IsEmpty {p : Fin 1 × Fin 1 // p.1 < p.2} :=
    ⟨fun ⟨⟨j, k⟩, hjk⟩ ↦ absurd (Subsingleton.elim j k) hjk.ne⟩
  rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, GaussianRule.eval_apply]
  let e : Fin 3 ≃ Fin (3 ^ 1) :=
    { toFun := fun k ↦ finFunctionFinEquiv (fun _ ↦ k)
      invFun := fun i ↦ finFunctionFinEquiv.symm i 0
      left_inv := fun k ↦ by simp
      right_inv := fun i ↦ by
        apply finFunctionFinEquiv.symm.injective; ext x; rw [Fin.eq_zero x]; simp }
  have hrhs : (∑ i : Fin (3 ^ 1),
        (gaussHermiteRule 1 3).weights i * g ((gaussHermiteRule 1 3).nodes i)) =
      ∑ k : Fin 3, (gaussHermiteRule 1 3).weights (e k) * g ((gaussHermiteRule 1 3).nodes (e k)) :=
    (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
  have hwk : ∀ k : Fin 3,
      (gaussHermiteRule 1 3).weights (e k) = (gaussHermite1DRule 3).weights k :=
    fun k ↦ by rw [gaussHermiteRule_weights]; simp [e]
  have hnk : ∀ k : Fin 3, (gaussHermiteRule 1 3).nodes (e k) = (gaussHermite1DRule 3).nodes k :=
    fun k ↦ by ext x; rw [gaussHermiteRule_nodes, gaussHermite1DRule_nodes]; simp [e]
  simp_rw [hrhs, hwk, hnk]; rw [Fin.sum_univ_three, hw0, hw1, hw2]
  have hv0 : (-Real.sqrt (((1 : ℕ) : ℝ) + 2) • Pi.single (0 : Fin 1) 1 : Fin 1 → ℝ) =
      (gaussHermite1DRule 3).nodes 0 := by ext x; rw [Fin.eq_zero x, hn0]; simp; norm_num
  have hv1 : (0 : Fin 1 → ℝ) = (gaussHermite1DRule 3).nodes 1 := by
    ext x; rw [Fin.eq_zero x, hn1]; rfl
  have hv2 : (Real.sqrt (((1 : ℕ) : ℝ) + 2) • Pi.single (0 : Fin 1) 1 : Fin 1 → ℝ) =
      (gaussHermite1DRule 3).nodes 2 := by ext x; rw [Fin.eq_zero x, hn2]; simp; norm_num
  rw [hv0, hv1, hv2]; norm_num; ring

private lemma diagQuad_flipCoord {m : ℕ} {u v : Fin m} (huv : u ≠ v) (r : Fin m)
    (g : (Fin m → ℝ) → ℝ) (c : ℝ) :
    diagQuad (fun x ↦ g (flipCoord r x)) c u v = diagQuad g c u v := by
  simp only [diagQuad, flipCoord_add, flipCoord_sub, eVec, flipCoord_smul_single]
  by_cases hru : u = r
  · subst hru; simp only [↓reduceIte, huv.symm, neg_neg]; ring
  · by_cases hrv : v = r
    · subst hrv
      simp only [hru, ↓reduceIte, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg]; ring
    · simp [hru, hrv]

private lemma mcNameeStenger5Rule_eval_flipCoord (m : ℕ) (r : Fin m) (g : (Fin m → ℝ) → ℝ) :
    (mcNameeStenger5Rule m).eval (fun x ↦ g (flipCoord r x)) =
      (mcNameeStenger5Rule m).eval g := by
  rw [mcNameeStenger5Rule_eval_diagQuad, mcNameeStenger5Rule_eval_diagQuad, flipCoord_zero]
  congr 1
  · congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [eVec]; rw [flipCoord_smul_single, flipCoord_smul_single]
    by_cases hjr : j = r
    · subst hjr; simp [add_comm]
    · simp [hjr]
  · congr 1; exact Finset.sum_congr rfl fun p _ ↦ diagQuad_flipCoord p.2.ne r g _

private lemma card_diag_pairs_incident {m : ℕ} (j : Fin m) :
    (Finset.univ.filter fun p : {p : Fin m × Fin m // p.1 < p.2} ↦
      p.1.1 = j ∨ p.1.2 = j).card = m - 1 := by
  let F : Fin m → Fin m → ℕ := fun u v ↦ if (u = j ∨ v = j) ∧ u ≠ v then 1 else 0
  have hsplit := sum_fin_prod_fin_split F
  have hdiag0 : ∑ u : Fin m, F u u = 0 := Finset.sum_eq_zero fun u _ ↦ by simp [F]
  have hlt_eq : (∑ p : {p : Fin m × Fin m // p.1 < p.2}, (F p.1.1 p.1.2 + F p.1.2 p.1.1)) =
      2 * (Finset.univ.filter fun p : {p : Fin m × Fin m // p.1 < p.2} ↦
        p.1.1 = j ∨ p.1.2 = j).card := by
    rw [Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨⟨u, v⟩, huv⟩ _ ↦ ?_
    dsimp only [F] at huv ⊢
    simp only [ne_eq, huv.ne, huv.ne', not_false_eq_true, and_true]
    by_cases h : u = j ∨ v = j
    · simp [h, h.symm]
    · simp [h, show ¬ (v = j ∨ u = j) from fun hv ↦ h hv.symm]
  have hlhs : (∑ p : Fin m × Fin m, F p.1 p.2) = 2 * (m - 1) := by
    rw [Fintype.sum_prod_type, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hj_row : ∑ v : Fin m, F j v = m - 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have hself : F j j = 0 := by simp [F]
      have herase : ∑ v ∈ Finset.univ.erase j, F j v = ∑ _ ∈ Finset.univ.erase j, 1 :=
        Finset.sum_congr rfl fun v hv ↦ by simp [F, (Finset.mem_erase.mp hv).1.symm]
      rw [hself, zero_add, herase, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have hother_row : ∑ u ∈ Finset.univ.erase j, ∑ v : Fin m, F u v =
        ∑ _ ∈ Finset.univ.erase j, 1 := Finset.sum_congr rfl fun u hu ↦ by
      have huj : u ≠ j := Finset.ne_of_mem_erase hu
      rw [Finset.sum_eq_single j (fun v _ hvj ↦ by simp [F, huj, hvj])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp [F, huj]
    rw [hj_row, hother_row, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; omega
  rw [hlhs, hdiag0, zero_add, hlt_eq] at hsplit; omega

private lemma sq_pow_even_sqrt {x : ℝ} (hx : 0 ≤ x) (q : ℕ) :
    (Real.sqrt x) ^ (2 * q) = x ^ q ∧ (-Real.sqrt x) ^ (2 * q) = x ^ q := by
  rw [pow_mul, pow_mul, neg_sq, Real.sq_sqrt hx]; exact ⟨rfl, rfl⟩

private lemma eVec_add_apply {m : ℕ} (a b : ℝ) (u v r : Fin m) :
    (a • eVec u + b • eVec v) r = (if r = u then a else 0) + (if r = v then b else 0) := by
  simp [eVec, Pi.single_apply]

private lemma eVec_sub_apply {m : ℕ} (a b : ℝ) (u v r : Fin m) :
    (a • eVec u - b • eVec v) r = (if r = u then a else 0) - (if r = v then b else 0) := by
  simp [eVec, Pi.single_apply]

private lemma diagQuad_coord_pow_even {m : ℕ} {u v : Fin m} (huv : u < v) (j : Fin m)
    {q : ℕ} (hq0 : 2 * q ≠ 0) {c x : ℝ} (hcp : c ^ (2 * q) = x) (hcn : (-c) ^ (2 * q) = x) :
    diagQuad (fun y ↦ y j ^ (2 * q)) c u v = if u = j ∨ v = j then 4 * x else 0 := by
  simp only [diagQuad, eVec_add_apply, eVec_sub_apply]
  by_cases hju : j = u
  · subst hju; simp only [true_or, ↓reduceIte, huv.ne, add_zero, sub_zero, hcp, hcn]; ring
  · by_cases hjv : j = v
    · subst hjv; simp only [huv.ne, or_true, ↓reduceIte, hju, zero_add, zero_sub, hcp, hcn]; ring
    · simp [hju, hjv, Ne.symm hju, Ne.symm hjv, zero_pow hq0]

private lemma mcNameeStenger5Rule_eval_coord_pow_even {m : ℕ} (hm : 1 ≤ m) (j : Fin m)
    {q : ℕ} (hq : 1 ≤ q) :
    (mcNameeStenger5Rule m).eval (fun x ↦ x j ^ (2 * q)) =
      ((4 - (m : ℝ)) / (2 * ((m : ℝ) + 2) ^ 2)) * (2 * ((m : ℝ) + 2) ^ q) +
        (1 / ((m : ℝ) + 2) ^ 2) * (((m : ℝ) - 1) * (4 * (((m : ℝ) + 2) / 2) ^ q)) := by
  rw [mcNameeStenger5Rule_eval_diagQuad]
  have hq0 : 2 * q ≠ 0 := by omega
  simp only [Pi.zero_apply, zero_pow hq0, mul_zero, zero_add]
  obtain ⟨hr1p, hr1n⟩ := sq_pow_even_sqrt (by positivity : 0 ≤ (m : ℝ) + 2) q
  obtain ⟨hr2p, hr2n⟩ := sq_pow_even_sqrt (by positivity : 0 ≤ ((m : ℝ) + 2) / 2) q
  have hax : (∑ s : Fin m, (((Real.sqrt ((m : ℝ) + 2) • eVec s) j) ^ (2 * q) +
        ((-Real.sqrt ((m : ℝ) + 2) • eVec s) j) ^ (2 * q))) = 2 * ((m : ℝ) + 2) ^ q := by
    rw [Finset.sum_eq_single j
      (fun s _ hsj ↦ by simp [eVec, Pi.single_eq_of_ne hsj.symm, zero_pow hq0])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp only [eVec, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, hr1p, hr1n]; ring
  simp_rw [hax, fun p : {p : Fin m × Fin m // p.1 < p.2} ↦
    diagQuad_coord_pow_even p.2 j hq0 hr2p hr2n]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    card_diag_pairs_incident j, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]

/-- **Total-degree-5 exactness of `mcNameeStenger5Rule`**: for every `1 ≤ m`, the `(2m^2 + 1)`-point
McNamee--Stenger cubature rule integrates every multivariate polynomial of total degree at most `5`
exactly against the standard Gaussian measure `γ[m]`. -/
theorem mcNameeStenger5Rule_isExactOfDegree (m : ℕ) (hm : 1 ≤ m) :
    (mcNameeStenger5Rule m).IsExactOfDegree 5 := by
  rw [GaussianRule.isExactOfDegree_iff_monomial]; intro e he
  by_cases hodd : ∃ r : Fin m, Odd (e r)
  · obtain ⟨r, hr⟩ := hodd
    rw [eval_prod_pow_eq_zero_of_odd hr
        (mcNameeStenger5Rule_eval_flipCoord m r fun y ↦ ∏ j : Fin m, y j ^ e j),
      integral_prod_pow_eq_zero_of_odd hr]
  · have heven : ∀ r : Fin m, Even (e r) := fun r ↦ Nat.not_odd_iff_even.mp fun hr ↦ hodd ⟨r, hr⟩
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    rcases even_monomial_cases_le_five he heven with
      rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, k, hjk, rfl⟩
    · simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one]
      rw [GaussianRule.eval_const, mcNameeStenger5Rule_sum_weights m, one_mul]
      simp [integral_const]
    · simp_rw [fun (x : Fin m → ℝ) ↦
        prod_apply_single (fun s n ↦ x s ^ n) (fun _ ↦ pow_zero _) j 2]
      have h2 := mcNameeStenger5Rule_eval_coord_pow_even hm j (q := 1) le_rfl
      rw [show 2 * 1 = 2 from rfl] at h2
      rw [integral_coord_pow_pi, integral_sq_stdGaussian, h2]; field_simp [hm2]; ring
    · simp_rw [fun (x : Fin m → ℝ) ↦
        prod_apply_single (fun s n ↦ x s ^ n) (fun _ ↦ pow_zero _) j 4]
      have h4 := mcNameeStenger5Rule_eval_coord_pow_even hm j (q := 2) (by omega)
      rw [show 2 * 2 = 4 from rfl] at h4
      rw [integral_coord_pow_pi, integral_pow_four_stdGaussian, h4]; field_simp [hm2]; ring
    · simp_rw [fun (x : Fin m → ℝ) ↦
        prod_apply_add_single (fun s n ↦ x s ^ n) (fun _ ↦ pow_zero _) hjk.ne 2 2]
      rw [integral_coord_sq_mul_coord_sq_pi hjk.ne, mcNameeStenger5Rule_eval_diagQuad]
      have hax0 : (∑ s : Fin m,
            ((Real.sqrt ((m : ℝ) + 2) • eVec s) j ^ 2 *
                (Real.sqrt ((m : ℝ) + 2) • eVec s) k ^ 2 +
              (-Real.sqrt ((m : ℝ) + 2) • eVec s) j ^ 2 *
                (-Real.sqrt ((m : ℝ) + 2) • eVec s) k ^ 2)) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by
          by_cases hsj : s = j
          · subst hsj; simp [eVec, Pi.single_eq_of_ne hjk.ne']
          · simp [eVec, Pi.single_eq_of_ne (Ne.symm hsj)]
      have hdiag : (∑ p : {p : Fin m × Fin m // p.1 < p.2},
            diagQuad (fun x ↦ x j ^ 2 * x k ^ 2) (Real.sqrt (((m : ℝ) + 2) / 2)) p.1.1 p.1.2) =
          ((m : ℝ) + 2) ^ 2 := by
        rw [Finset.sum_eq_single ⟨(j, k), hjk⟩]
        · have hr2 : Real.sqrt (((m : ℝ) + 2) / 2) ^ 2 = ((m : ℝ) + 2) / 2 :=
            Real.sq_sqrt (by positivity)
          simp only [diagQuad, eVec_add_apply, eVec_sub_apply, ↓reduceIte, hjk.ne, hjk.ne',
            add_zero, zero_add, sub_zero, zero_sub, neg_sq, hr2]; ring
        · rintro ⟨⟨u, v⟩, huv⟩ _ hpne; dsimp only at huv ⊢
          simp only [diagQuad, eVec_add_apply, eVec_sub_apply]
          by_cases hju : j = u
          · subst hju; simp [hjk.ne', show k ≠ v from fun h ↦ hpne (by subst h; rfl)]
          · by_cases hjv : j = v
            · subst hjv; simp [(huv.trans hjk).ne', hjk.ne']
            · simp [hju, hjv]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add]
      rw [hax0, hdiag]; field_simp [hm2]; ring

/-- **Exact second-order Fourier--Hermite coefficients up to cubic polynomials**: for `1 ≤ m` and
every polynomial `P : MvPolynomial (Fin m) ℝ` with `P.totalDegree ≤ 3`, `mcNameeStenger5Rule m`
reproduces `(exactFHCoeffA, exactFHCoeffB, exactFHCoeffC)` under arbitrary `μ` and `Λ`. -/
theorem fhCoeff_mcNameeStenger5Rule_eq_exact {m : ℕ} (hm : 1 ≤ m)
    (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) {P : MvPolynomial (Fin m) ℝ}
    (hP : P.totalDegree ≤ 3) :
    fhCoeffA (mcNameeStenger5Rule m) μ Λ (fun y ↦ MvPolynomial.eval y P) =
        exactFHCoeffA μ Λ (fun y ↦ MvPolynomial.eval y P) ∧
      fhCoeffB (mcNameeStenger5Rule m) μ Λ (fun y ↦ MvPolynomial.eval y P) =
        exactFHCoeffB μ Λ (fun y ↦ MvPolynomial.eval y P) ∧
      fhCoeffC (mcNameeStenger5Rule m) μ Λ (fun y ↦ MvPolynomial.eval y P) =
        exactFHCoeffC μ Λ (fun y ↦ MvPolynomial.eval y P) :=
  fhCoeff_eq_exact_of_poly (mcNameeStenger5Rule_isExactOfDegree m hm) μ Λ hP

/-- **Degree-6 sharpness of `mcNameeStenger5Rule`**: for every `1 ≤ m`, `mcNameeStenger5Rule m`
evaluates `x ↦ x₀ ^ 6` to `(m + 2)(7 - m) / 2 ≤ 81 / 8`, strictly underestimating the sixth
standard Gaussian moment `15`. -/
theorem mcNameeStenger5Rule_eval_pow_six (m : ℕ) (hm : 1 ≤ m) :
    (mcNameeStenger5Rule m).eval (fun x ↦ x ⟨0, hm⟩ ^ 6) =
        ((m : ℝ) + 2) * (7 - (m : ℝ)) / 2 ∧
      ∫ x : Fin m → ℝ, x ⟨0, hm⟩ ^ 6 ∂γ[m] = 15 ∧
      (mcNameeStenger5Rule m).eval (fun x ↦ x ⟨0, hm⟩ ^ 6) <
        ∫ x : Fin m → ℝ, x ⟨0, hm⟩ ^ 6 ∂γ[m] := by
  have heval : (mcNameeStenger5Rule m).eval (fun x ↦ x ⟨0, hm⟩ ^ 6) =
      ((m : ℝ) + 2) * (7 - (m : ℝ)) / 2 := by
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have h6 := mcNameeStenger5Rule_eval_coord_pow_even hm ⟨0, hm⟩ (q := 3) (by omega)
    rw [show 2 * 3 = 6 from rfl] at h6
    rw [h6]; field_simp [hm2]; ring
  have hint : ∫ x : Fin m → ℝ, x ⟨0, hm⟩ ^ 6 ∂γ[m] = 15 := by
    rw [integral_coord_pow_pi, integral_pow_six_stdGaussian]
  refine ⟨heval, hint, ?_⟩
  rw [heval, hint]; nlinarith [sq_nonneg ((m : ℝ) - 5 / 2)]

end McNameeStenger5

end Quadrature
