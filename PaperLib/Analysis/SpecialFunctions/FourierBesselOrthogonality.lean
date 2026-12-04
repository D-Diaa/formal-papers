module

public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import PaperLib.Analysis.SpecialFunctions.BesselIntegral

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Fourier–Bessel Orthogonality and Lommel Integrals on `[0, 1]`

Lommel's cross-product and diagonal weighted integrals for integer-order Bessel functions
`Real.besselJ (n : ℝ)` on `[0, 1]`, derivative nonvanishing at positive zeros
`Real.besselJNatZero n k`, continuous Fourier–Bessel orthogonality with weight `r`, finite-sum
coefficient extraction, and zero-order Sturm–Liouville energy monotonicity with the Poiseuille
parabolic profile integral.

## Main declarations

* `Real.mul_integral_besselJ_natCast_mul_besselJ_natCast`: Lommel cross-product integral
  `(β ^ 2 - α ^ 2) * ∫ r in (0 : ℝ)..1, r * besselJ n (α * r) * besselJ n (β * r)`.
* `Real.two_mul_sq_mul_integral_besselJ_natCast_sq`: Lommel diagonal integral
  `2 * α ^ 2 * ∫ r in (0 : ℝ)..1, r * (besselJ n (α * r)) ^ 2`.
* `Real.deriv_besselJ_besselJNatZero`: derivative identity
  `deriv (besselJ n) (besselJNatZero n k) = -besselJ (n + 1) (besselJNatZero n k)` for `1 ≤ k`.
* `Real.besselJ_succ_besselJNatZero_ne_zero`: nonvanishing
  `besselJ (n + 1) (besselJNatZero n k) ≠ 0` for `1 ≤ k`.
* `Real.integral_besselJ_besselJNatZero_mul_ne`: off-diagonal orthogonality on `[0, 1]` for `k ≠ m`.
* `Real.integral_besselJ_besselJNatZero_sq`: diagonal norm identity
  `∫ r in (0 : ℝ)..1, r * (besselJ n (besselJNatZero n k * r)) ^ 2 =`
  `(besselJ (n + 1) (besselJNatZero n k)) ^ 2 / 2`.
* `Real.integral_besselJ_besselJNatZero_mul`: unified Kronecker-delta Fourier–Bessel orthogonality.
* `Real.fourierBesselCoeff_finset_sum`: exact coefficient extraction for finite Fourier–Bessel sums.
* `Real.monotoneOn_sq_mul_besselJ_zero_sq_add_one_sq`: monotonicity of
  `x ↦ x ^ 2 * (besselJ 0 x ^ 2 + besselJ 1 x ^ 2)` on `[0, ∞)`.
* `Real.abs_besselJ_one_besselJZero_ge`: lower bound
  `besselJZero 1 * |besselJ 1 (besselJZero 1)| / besselJZero k ≤ |besselJ 1 (besselJZero k)|`.
* `Real.integral_poiseuille_profile_mul_besselJ_zero`: exact Bessel integral
  `∫ r in (0 : ℝ)..1, r * ((1 - r ^ 2) / 4) * besselJ 0 (besselJZero k * r) =`
  `besselJ 1 (besselJZero k) / besselJZero k ^ 3`.

* Following G. N. Watson, *A Treatise on the Theory of
  Bessel Functions*, 2nd ed., Cambridge University Press (1995), §18.21:
  - `\label{thm:sf-lommel-cross}`: `Real.mul_integral_besselJ_natCast_mul_besselJ_natCast`.
  - `\label{thm:sf-lommel-diag}`: `Real.two_mul_sq_mul_integral_besselJ_natCast_sq`.
  - `\label{lem:sf-bessel-zero-deriv}`: `Real.deriv_besselJ_besselJNatZero`,
    `Real.besselJ_succ_besselJNatZero_ne_zero`.
  - `\label{thm:sf-fourier-bessel-orthog}`: `Real.integral_besselJ_besselJNatZero_mul_ne`,
    `Real.integral_besselJ_besselJNatZero_sq`, `Real.integral_besselJ_besselJNatZero_mul`,
    `Real.fourierBesselCoeff_finset_sum`.
  - `\label{prop:sf-bessel-zero-energy-monotone}`:
    `Real.monotoneOn_sq_mul_besselJ_zero_sq_add_one_sq`, `Real.abs_besselJ_one_besselJZero_ge`.
  - `\label{prop:sf-poiseuille-bessel-integral}`:
    `Real.integral_poiseuille_profile_mul_besselJ_zero`.
-/

public section
noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology

namespace Real

private lemma besselJ_natCast_sturm_ode (n : ℕ) (α r : ℝ) :
    r ^ 2 * (α ^ 2 * deriv (deriv (besselJ (n : ℝ))) (α * r)) +
      r * (α * deriv (besselJ (n : ℝ)) (α * r)) +
      (α ^ 2 * r ^ 2 - (n : ℝ) ^ 2) * besselJ (n : ℝ) (α * r) = 0 := by
  have ho := sq_mul_deriv_deriv_besselJ_int_add (n : ℤ) (α * r)
  rw [Int.cast_natCast] at ho
  linear_combination ho

/-- **Lommel cross-product integral on `[0, 1]`**: for every `n : ℕ` and `α, β : ℝ`,
`(β ^ 2 - α ^ 2) * ∫ r in (0 : ℝ)..1, r * J_n(α r) * J_n(β r)` equals
`α J_n'(α) J_n(β) - β J_n(α) J_n'(β)`. -/
theorem mul_integral_besselJ_natCast_mul_besselJ_natCast (n : ℕ) (α β : ℝ) :
    (β ^ 2 - α ^ 2) * ∫ r in (0 : ℝ)..1, r * besselJ (n : ℝ) (α * r) * besselJ (n : ℝ) (β * r) =
      α * deriv (besselJ (n : ℝ)) α * besselJ (n : ℝ) β -
        β * besselJ (n : ℝ) α * deriv (besselJ (n : ℝ)) β := by
  let W : ℝ → ℝ := fun r ↦
    r * (α * deriv (besselJ (n : ℝ)) (α * r) * besselJ (n : ℝ) (β * r) -
      besselJ (n : ℝ) (α * r) * (β * deriv (besselJ (n : ℝ)) (β * r)))
  let W' : ℝ → ℝ := fun r ↦
    (β ^ 2 - α ^ 2) * (r * besselJ (n : ℝ) (α * r) * besselJ (n : ℝ) (β * r))
  have hW_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt W (W' r) r := by
    intro r hr
    have hu0 : HasDerivAt (fun y : ℝ ↦ besselJ (n : ℝ) (α * y))
        (α * deriv (besselJ (n : ℝ)) (α * r)) r :=
      hasDerivAt_besselJ_natCast_mul n α r
    have hv0 : HasDerivAt (fun y : ℝ ↦ besselJ (n : ℝ) (β * y))
        (β * deriv (besselJ (n : ℝ)) (β * r)) r :=
      hasDerivAt_besselJ_natCast_mul n β r
    have hu1 : HasDerivAt (fun y : ℝ ↦ α * deriv (besselJ (n : ℝ)) (α * y))
        (α ^ 2 * deriv (deriv (besselJ (n : ℝ))) (α * r)) r := by
      have h := hasDerivAt_deriv_besselJ_natCast_mul n α r
      have heq : (fun y : ℝ ↦ deriv (fun t : ℝ ↦ besselJ (n : ℝ) (α * t)) y) =
          fun y : ℝ ↦ α * deriv (besselJ (n : ℝ)) (α * y) :=
        funext fun y ↦ (hasDerivAt_besselJ_natCast_mul n α y).deriv
      rwa [heq] at h
    have hv1 : HasDerivAt (fun y : ℝ ↦ β * deriv (besselJ (n : ℝ)) (β * y))
        (β ^ 2 * deriv (deriv (besselJ (n : ℝ))) (β * r)) r := by
      have h := hasDerivAt_deriv_besselJ_natCast_mul n β r
      have heq : (fun y : ℝ ↦ deriv (fun t : ℝ ↦ besselJ (n : ℝ) (β * t)) y) =
          fun y : ℝ ↦ β * deriv (besselJ (n : ℝ)) (β * y) :=
        funext fun y ↦ (hasDerivAt_besselJ_natCast_mul n β y).deriv
      rwa [heq] at h
    refine ((hasDerivAt_id' r).mul ((hu1.mul hv0).sub (hu0.mul hv1))).congr_deriv ?_
    apply mul_left_cancel₀ hr.1.ne'
    dsimp only [W', Pi.mul_apply, Pi.sub_apply]
    have hoα := besselJ_natCast_sturm_ode n α r
    have hoβ := besselJ_natCast_sturm_ode n β r
    linear_combination besselJ (n : ℝ) (β * r) * hoα - besselJ (n : ℝ) (α * r) * hoβ
  have hW_cont : Continuous W := by
    dsimp only [W]
    have hdα : Continuous (fun r : ℝ ↦ deriv (besselJ (n : ℝ)) (α * r)) :=
      ((contDiff_besselJ_natCast n).continuous_deriv (by simp)).comp
        (continuous_const.mul continuous_id)
    have hdβ : Continuous (fun r : ℝ ↦ deriv (besselJ (n : ℝ)) (β * r)) :=
      ((contDiff_besselJ_natCast n).continuous_deriv (by simp)).comp
        (continuous_const.mul continuous_id)
    exact continuous_id.mul
      (((continuous_const.mul hdα).mul
        ((continuous_besselJ_natCast n).comp (continuous_const.mul continuous_id))).sub
      (((continuous_besselJ_natCast n).comp (continuous_const.mul continuous_id)).mul
        (continuous_const.mul hdβ)))
  have hW'_cont : Continuous W' := by
    dsimp only [W']
    exact continuous_const.mul ((continuous_id.mul
      ((continuous_besselJ_natCast n).comp (continuous_const.mul continuous_id))).mul
      ((continuous_besselJ_natCast n).comp (continuous_const.mul continuous_id)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hW_deriv
    (hW'_cont.intervalIntegrable 0 1)
    hW_cont.continuousAt.continuousWithinAt hW_cont.continuousAt.continuousWithinAt
  have hW0 : W 0 = 0 := by simp [W]
  have hW1 : W 1 = α * deriv (besselJ (n : ℝ)) α * besselJ (n : ℝ) β -
      β * besselJ (n : ℝ) α * deriv (besselJ (n : ℝ)) β := by
    simp [W]
    ring
  dsimp only [W'] at hftc
  rw [hW1, hW0, sub_zero, intervalIntegral.integral_const_mul] at hftc
  exact hftc

/-- **Lommel diagonal integral on `[0, 1]`**: for every `n : ℕ` and `α : ℝ`,
`2 * α ^ 2 * ∫ r in (0 : ℝ)..1, r * (J_n(α r)) ^ 2` equals
`α ^ 2 * (J_n'(α)) ^ 2 + (α ^ 2 - n ^ 2) * J_n(α) ^ 2`. -/
theorem two_mul_sq_mul_integral_besselJ_natCast_sq (n : ℕ) (α : ℝ) :
    2 * α ^ 2 * ∫ r in (0 : ℝ)..1, r * (besselJ (n : ℝ) (α * r)) ^ 2 =
      α ^ 2 * (deriv (besselJ (n : ℝ)) α) ^ 2 +
        ((α ^ 2 - (n : ℝ) ^ 2) * (besselJ (n : ℝ) α) ^ 2) := by
  let E : ℝ → ℝ := fun r ↦
    r ^ 2 * (α * deriv (besselJ (n : ℝ)) (α * r)) ^ 2 +
      (α ^ 2 * r ^ 2 - (n : ℝ) ^ 2) * (besselJ (n : ℝ) (α * r)) ^ 2
  let E' : ℝ → ℝ := fun r ↦ 2 * α ^ 2 * (r * (besselJ (n : ℝ) (α * r)) ^ 2)
  have hE_deriv : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt E (E' r) r := by
    intro r _
    have hu0 : HasDerivAt (fun y : ℝ ↦ besselJ (n : ℝ) (α * y))
        (α * deriv (besselJ (n : ℝ)) (α * r)) r :=
      hasDerivAt_besselJ_natCast_mul n α r
    have hu1 : HasDerivAt (fun y : ℝ ↦ α * deriv (besselJ (n : ℝ)) (α * y))
        (α ^ 2 * deriv (deriv (besselJ (n : ℝ))) (α * r)) r := by
      have h := hasDerivAt_deriv_besselJ_natCast_mul n α r
      have heq : (fun y : ℝ ↦ deriv (fun t : ℝ ↦ besselJ (n : ℝ) (α * t)) y) =
          fun y : ℝ ↦ α * deriv (besselJ (n : ℝ)) (α * y) :=
        funext fun y ↦ (hasDerivAt_besselJ_natCast_mul n α y).deriv
      rwa [heq] at h
    have hr2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hcoeff : HasDerivAt (fun y : ℝ ↦ α ^ 2 * y ^ 2 - (n : ℝ) ^ 2)
        (α ^ 2 * (2 * r)) r :=
      ((hr2.const_mul (α ^ 2)).sub_const ((n : ℝ) ^ 2))
    refine ((hr2.mul (hu1.pow 2)).add (hcoeff.mul (hu0.pow 2))).congr_deriv ?_
    dsimp only [E', Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
    have ho := besselJ_natCast_sturm_ode n α r
    linear_combination 2 * (α * deriv (besselJ (n : ℝ)) (α * r)) * ho
  have hE'_cont : Continuous E' := by
    dsimp only [E']
    exact continuous_const.mul (continuous_id.mul
      (((continuous_besselJ_natCast n).comp (continuous_const.mul continuous_id)).pow 2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hE_deriv
    (hE'_cont.intervalIntegrable 0 1)
  have hE0 : E 0 = 0 := by
    dsimp only [E]
    by_cases hn : n = 0
    · subst hn; simp
    · have hj0 : besselJ (n : ℝ) 0 = 0 := by
        rw [besselJ_zero, ite_eq_right_iff]
        intro h0
        exact False.elim (hn (Nat.cast_eq_zero.mp h0))
      simp [hj0]
  have hE1 : E 1 = α ^ 2 * (deriv (besselJ (n : ℝ)) α) ^ 2 +
      ((α ^ 2 - (n : ℝ) ^ 2) * (besselJ (n : ℝ) α) ^ 2) := by
    simp [E]
    ring
  dsimp only [E'] at hftc
  rw [hE1, hE0, sub_zero, intervalIntegral.integral_const_mul] at hftc
  exact hftc

/-- Derivative identity `J_n'(j_{n, k}) = -J_{n + 1}(j_{n, k})` at every positive zero `j_{n, k}`
(`1 ≤ k`). -/
theorem deriv_besselJ_besselJNatZero (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    deriv (besselJ (n : ℝ)) (besselJNatZero n k) =
      -besselJ ((n : ℝ) + 1) (besselJNatZero n k) := by
  rw [deriv_besselJ (n : ℝ) (besselJNatZero_pos n hk), besselJ_besselJNatZero n hk]
  ring

/-- Nonvanishing `J_{n + 1}(j_{n, k}) ≠ 0` at every positive zero `j_{n, k}` (`1 ≤ k`). -/
theorem besselJ_succ_besselJNatZero_ne_zero (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    besselJ ((n : ℝ) + 1) (besselJNatZero n k) ≠ 0 := by
  intro h0
  have hd := deriv_besselJ_besselJNatZero_ne_zero n hk
  rw [deriv_besselJ_besselJNatZero n hk, h0, neg_zero] at hd
  exact hd rfl

/-- Off-diagonal continuous Fourier–Bessel orthogonality on `[0, 1]`: for `1 ≤ k`, `1 ≤ m`, and
`k ≠ m`, `∫ r in (0 : ℝ)..1, r * J_n(j_{n, k} r) * J_n(j_{n, m} r) = 0`. -/
theorem integral_besselJ_besselJNatZero_mul_ne (n : ℕ) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hkm : k ≠ m) :
    ∫ r in (0 : ℝ)..1, r * besselJ (n : ℝ) (besselJNatZero n k * r) *
      besselJ (n : ℝ) (besselJNatZero n m * r) = 0 := by
  have h := mul_integral_besselJ_natCast_mul_besselJ_natCast n
    (besselJNatZero n k) (besselJNatZero n m)
  rw [besselJ_besselJNatZero n hk, besselJ_besselJNatZero n hm] at h
  simp only [mul_zero, zero_mul, sub_self] at h
  have hpos_k : 0 < besselJNatZero n k := besselJNatZero_pos n hk
  have hpos_m : 0 < besselJNatZero n m := besselJNatZero_pos n hm
  have hne : besselJNatZero n m ≠ besselJNatZero n k :=
    (strictMono_besselJNatZero n).injective.ne hkm.symm
  have hdiff : besselJNatZero n m ^ 2 - besselJNatZero n k ^ 2 ≠ 0 := by
    have hfac : besselJNatZero n m ^ 2 - besselJNatZero n k ^ 2 =
        (besselJNatZero n m - besselJNatZero n k) * (besselJNatZero n m + besselJNatZero n k) := by
      ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr hne) (by linarith)
  exact (mul_eq_zero.mp h).resolve_left hdiff

/-- Diagonal continuous Fourier–Bessel norm on `[0, 1]`: for `1 ≤ k`,
`∫ r in (0 : ℝ)..1, r * (J_n(j_{n, k} r)) ^ 2 = (J_{n + 1}(j_{n, k})) ^ 2 / 2`. -/
theorem integral_besselJ_besselJNatZero_sq (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ r in (0 : ℝ)..1, r * (besselJ (n : ℝ) (besselJNatZero n k * r)) ^ 2 =
      (besselJ ((n : ℝ) + 1) (besselJNatZero n k)) ^ 2 / 2 := by
  have h := two_mul_sq_mul_integral_besselJ_natCast_sq n (besselJNatZero n k)
  rw [besselJ_besselJNatZero n hk, deriv_besselJ_besselJNatZero n hk] at h
  simp only [zero_pow two_ne_zero, mul_zero, add_zero, neg_sq] at h
  have hpos : 0 < besselJNatZero n k := besselJNatZero_pos n hk
  have h2α : 2 * besselJNatZero n k ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ h2α
  calc
    2 * besselJNatZero n k ^ 2 *
        ∫ r in (0 : ℝ)..1, r * (besselJ (n : ℝ) (besselJNatZero n k * r)) ^ 2
      = besselJNatZero n k ^ 2 * (besselJ ((n : ℝ) + 1) (besselJNatZero n k)) ^ 2 := h
    _ = 2 * besselJNatZero n k ^ 2 * ((besselJ ((n : ℝ) + 1) (besselJNatZero n k)) ^ 2 / 2) := by
        ring

/-- Unified Kronecker-delta continuous Fourier–Bessel orthogonality on `[0, 1]`. -/
theorem integral_besselJ_besselJNatZero_mul (n : ℕ) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∫ r in (0 : ℝ)..1, r * besselJ (n : ℝ) (besselJNatZero n k * r) *
      besselJ (n : ℝ) (besselJNatZero n m * r) =
      if k = m then (besselJ ((n : ℝ) + 1) (besselJNatZero n k)) ^ 2 / 2 else 0 := by
  split_ifs with hkm
  · subst hkm
    simpa [sq, mul_assoc] using integral_besselJ_besselJNatZero_sq n hk
  · exact integral_besselJ_besselJNatZero_mul_ne n hk hm hkm

/-- Exact Fourier–Bessel coefficient extraction for finite sums `∑ m ∈ s, a m * J_n(j_{n, m} r)`. -/
theorem fourierBesselCoeff_finset_sum (n : ℕ) (s : Finset ℕ) (hs : ∀ m ∈ s, 1 ≤ m)
    (a : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (2 / (besselJ ((n : ℝ) + 1) (besselJNatZero n k)) ^ 2) *
        ∫ r in (0 : ℝ)..1, r * (∑ m ∈ s, a m * besselJ (n : ℝ) (besselJNatZero n m * r)) *
          besselJ (n : ℝ) (besselJNatZero n k * r) =
      if k ∈ s then a k else 0 := by
  have hint : ∀ m : ℕ, IntervalIntegrable
      (fun r : ℝ ↦ a m * (r * besselJ (n : ℝ) (besselJNatZero n m * r) *
        besselJ (n : ℝ) (besselJNatZero n k * r))) volume 0 1 := fun m ↦
    (continuous_const.mul ((continuous_id.mul
      ((continuous_besselJ_natCast n).comp (continuous_const.mul continuous_id))).mul
      ((continuous_besselJ_natCast n).comp
        (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
  have hrewrite : (fun r : ℝ ↦ r * (∑ m ∈ s, a m * besselJ (n : ℝ) (besselJNatZero n m * r)) *
      besselJ (n : ℝ) (besselJNatZero n k * r)) =
      fun r : ℝ ↦ ∑ m ∈ s, a m * (r * besselJ (n : ℝ) (besselJNatZero n m * r) *
        besselJ (n : ℝ) (besselJNatZero n k * r)) := by
    ext r
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hint_t : ∀ t : Finset ℕ, IntervalIntegrable
      (fun r : ℝ ↦ ∑ j ∈ t, a j * (r * besselJ (n : ℝ) (besselJNatZero n j * r) *
        besselJ (n : ℝ) (besselJNatZero n k * r))) volume 0 1 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [intervalIntegrable_const]
    | @insert j t hj ih_t =>
      simp_rw [Finset.sum_insert hj]
      exact (hint j).add ih_t
  have hint_sum : ∀ t : Finset ℕ,
      ∫ r in (0 : ℝ)..1, ∑ m ∈ t, a m * (r * besselJ (n : ℝ) (besselJNatZero n m * r) *
        besselJ (n : ℝ) (besselJNatZero n k * r)) =
      ∑ m ∈ t, a m * ∫ r in (0 : ℝ)..1, r * besselJ (n : ℝ) (besselJNatZero n m * r) *
        besselJ (n : ℝ) (besselJNatZero n k * r) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert m t hm ih =>
      simp_rw [Finset.sum_insert hm]
      rw [intervalIntegral.integral_add (hint m) (hint_t t), ih,
        intervalIntegral.integral_const_mul]
  rw [hrewrite, hint_sum]
  have hterm : ∑ m ∈ s, a m * ∫ r in (0 : ℝ)..1,
      r * besselJ (n : ℝ) (besselJNatZero n m * r) * besselJ (n : ℝ) (besselJNatZero n k * r) =
      ∑ m ∈ s, (if m = k then a m * ((besselJ ((n : ℝ) + 1) (besselJNatZero n m)) ^ 2 / 2)
        else 0) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [integral_besselJ_besselJNatZero_mul n (hs m hm) hk]
    split_ifs <;> ring
  rw [hterm, Finset.sum_ite_eq']
  have hne1 : besselJ ((n : ℝ) + 1) (besselJNatZero n k) ≠ 0 :=
    besselJ_succ_besselJNatZero_ne_zero n hk
  by_cases hks : k ∈ s
  · simp only [hks, ↓reduceIte]
    field_simp [hne1]
  · simp [hks]

/-- Monotonicity of `x ↦ x ^ 2 * (J_0(x) ^ 2 + J_1(x) ^ 2)` on `[0, ∞)` (since its derivative is
`2 * x * J_0(x) ^ 2 ≥ 0`). -/
theorem monotoneOn_sq_mul_besselJ_zero_sq_add_one_sq :
    MonotoneOn (fun x : ℝ ↦ x ^ 2 * (besselJ 0 x ^ 2 + besselJ 1 x ^ 2)) (Ici 0) := by
  let E : ℝ → ℝ := fun x ↦ x ^ 2 * (besselJ 0 x ^ 2 + besselJ 1 x ^ 2)
  let E' : ℝ → ℝ := fun x ↦ 2 * x * besselJ 0 x ^ 2
  have hE_deriv : ∀ x : ℝ, 0 < x → HasDerivAt E (E' x) x := by
    intro x hx
    have hj0 : HasDerivAt (besselJ 0) (-besselJ 1 x) x := by
      have h := (analyticAt_besselJ_natCast 0 x).differentiableAt.hasDerivAt
      rw [Nat.cast_zero, deriv_besselJ_zero_eq_neg_besselJ_one] at h
      exact h
    have hj1 : HasDerivAt (besselJ 1) (deriv (besselJ 1) x) x := by
      have h := (analyticAt_besselJ_natCast 1 x).differentiableAt.hasDerivAt
      simpa using h
    have hx2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hprod := hx2.mul ((hj0.pow 2).add (hj1.pow 2))
    refine hprod.congr_deriv ?_
    dsimp only [E', Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
    have hd1 : x * deriv (besselJ 1) x = x * besselJ 0 x - besselJ 1 x := by
      have hm := hasDerivAt_rpow_add_one_mul_besselJ_add_one 0 hx
      have hm' := (hasDerivAt_id' x).mul hj1
      have hrew : (fun y : ℝ ↦ y ^ ((0 : ℝ) + 1) * besselJ ((0 : ℝ) + 1) y) =
          (fun y : ℝ ↦ y) * besselJ 1 := by
        ext y
        simp
      rw [hrew] at hm
      have heq := hm.unique hm'
      simp only [zero_add, Real.rpow_one, one_mul] at heq
      linarith
    norm_num
    linear_combination 2 * x * besselJ 1 x * hd1
  have hE_cont : Continuous E := by
    dsimp only [E]
    have hc0 : Continuous (besselJ 0) := by
      simpa using continuous_besselJ_natCast 0
    have hc1 : Continuous (besselJ 1) := by
      simpa using continuous_besselJ_natCast 1
    exact (continuous_id.pow 2).mul ((hc0.pow 2).add (hc1.pow 2))
  exact monotoneOn_of_deriv_nonneg (convex_Ici 0) hE_cont.continuousOn
    (fun x hx ↦ by
      rw [interior_Ici] at hx
      exact (hE_deriv x hx).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by
      rw [interior_Ici] at hx
      rw [(hE_deriv x hx).deriv]
      have hx0 : 0 ≤ x := hx.le
      dsimp only [E']
      positivity

/-- Lower bound `j_{0, 1} * |J_1(j_{0, 1})| / j_{0, k} ≤ |J_1(j_{0, k})|` for all `1 ≤ k`. -/
theorem abs_besselJ_one_besselJZero_ge {k : ℕ} (hk : 1 ≤ k) :
    besselJZero 1 * |besselJ 1 (besselJZero 1)| / besselJZero k ≤
      |besselJ 1 (besselJZero k)| := by
  have h1 : 0 < besselJZero 1 := besselJZero_pos le_rfl
  have hk_pos : 0 < besselJZero k := besselJZero_pos hk
  have hle : besselJZero 1 ≤ besselJZero k := strictMono_besselJZero.monotone hk
  have hmono := monotoneOn_sq_mul_besselJ_zero_sq_add_one_sq h1.le hk_pos.le hle
  dsimp only at hmono
  rw [besselJ_besselJZero le_rfl, besselJ_besselJZero hk] at hmono
  simp only [zero_pow two_ne_zero, zero_add] at hmono
  have hsq : (besselJZero 1 * |besselJ 1 (besselJZero 1)|) ^ 2 ≤
      (besselJZero k * |besselJ 1 (besselJZero k)|) ^ 2 := by
    simpa [mul_pow, sq_abs] using hmono
  have habs_le : besselJZero 1 * |besselJ 1 (besselJZero 1)| ≤
      besselJZero k * |besselJ 1 (besselJZero k)| :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  exact (div_le_iff₀ hk_pos).mpr
    (by linarith [mul_comm (besselJZero k) |besselJ 1 (besselJZero k)|])

/-- Exact Bessel integral of the parabolic Poiseuille velocity profile `(1 - r ^ 2) / 4` on
`[0, 1]`: for `1 ≤ k`, `∫ r in (0 : ℝ)..1, r * ((1 - r ^ 2) / 4) * J_0(j_{0, k} r)` equals
`J_1(j_{0, k}) / j_{0, k} ^ 3`. -/
theorem integral_poiseuille_profile_mul_besselJ_zero {k : ℕ} (hk : 1 ≤ k) :
    ∫ r in (0 : ℝ)..1, r * ((1 - r ^ 2) / 4) * besselJ 0 (besselJZero k * r) =
      besselJ 1 (besselJZero k) / besselJZero k ^ 3 := by
  set α : ℝ := besselJZero k
  have hα : 0 < α := besselJZero_pos hk
  have hj0 : besselJ 0 α = 0 := besselJ_besselJZero hk
  let F : ℝ → ℝ := fun r ↦
    (r * (1 - r ^ 2) / (4 * α)) * besselJ 1 (α * r) -
      (r ^ 2 / (2 * α ^ 2)) * besselJ 0 (α * r) +
      (r / α ^ 3) * besselJ 1 (α * r)
  let F' : ℝ → ℝ := fun r ↦ r * ((1 - r ^ 2) / 4) * besselJ 0 (α * r)
  have hF_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' r) r := by
    intro r hr
    have hαr : 0 < α * r := mul_pos hα hr.1
    have h1 : HasDerivAt (fun y : ℝ ↦ y * besselJ 1 (α * y))
        (α * r * besselJ 0 (α * r)) r := by
      have hm := (hasDerivAt_rpow_add_one_mul_besselJ_add_one 0 hαr).comp r
        (by simpa using (hasDerivAt_id' r).const_mul α)
      have hrew : ((fun y : ℝ ↦ y ^ ((0 : ℝ) + 1) * besselJ ((0 : ℝ) + 1) y) ∘
          fun y : ℝ ↦ α * y) = fun y : ℝ ↦ α * (y * besselJ 1 (α * y)) := by
        ext y
        simp only [Function.comp_apply, zero_add, Real.rpow_one]
        ring
      rw [hrew] at hm
      have hdiv := hm.const_mul α⁻¹
      have hrew2 : (fun y : ℝ ↦ α⁻¹ * (α * (y * besselJ 1 (α * y)))) =
          fun y : ℝ ↦ y * besselJ 1 (α * y) := by
        ext y
        field_simp [hα.ne']
      rw [hrew2] at hdiv
      refine hdiv.congr_deriv ?_
      simp only [zero_add, Real.rpow_one]
      field_simp [hα.ne']
    have h0 : HasDerivAt (fun y : ℝ ↦ besselJ 0 (α * y)) (-α * besselJ 1 (α * r)) r := by
      have hj0_mul : HasDerivAt (fun y : ℝ ↦ besselJ 0 (α * y))
          (α * deriv (besselJ 0) (α * r)) r := by
        simpa using hasDerivAt_besselJ_natCast_mul 0 α r
      rw [deriv_besselJ_zero_eq_neg_besselJ_one] at hj0_mul
      exact hj0_mul.congr_deriv (by ring)
    have hpoly1 : HasDerivAt (fun y : ℝ ↦ (1 - y ^ 2) / (4 * α)) (-2 * r / (4 * α)) r := by
      have hp : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * r) r := by
        have hc : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 r := hasDerivAt_const r (1 : ℝ)
        exact (hc.sub (hasDerivAt_pow 2 r)).congr_deriv (by ring)
      exact hp.div_const (4 * α)
    have hpoly2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / (2 * α ^ 2)) (2 * r / (2 * α ^ 2)) r := by
      simpa using (hasDerivAt_pow 2 r).div_const (2 * α ^ 2)
    have hterm1 : HasDerivAt (fun y : ℝ ↦ (y * (1 - y ^ 2) / (4 * α)) * besselJ 1 (α * y))
        ((-2 * r / (4 * α)) * (r * besselJ 1 (α * r)) +
          ((1 - r ^ 2) / (4 * α)) * (α * r * besselJ 0 (α * r))) r := by
      have hrew : (fun y : ℝ ↦ (y * (1 - y ^ 2) / (4 * α)) * besselJ 1 (α * y)) =
          fun y : ℝ ↦ ((1 - y ^ 2) / (4 * α)) * (y * besselJ 1 (α * y)) :=
        funext fun y ↦ by ring
      rw [hrew]
      exact hpoly1.mul h1
    have hterm2 : HasDerivAt (fun y : ℝ ↦ (y ^ 2 / (2 * α ^ 2)) * besselJ 0 (α * y))
        ((2 * r / (2 * α ^ 2)) * besselJ 0 (α * r) +
          (r ^ 2 / (2 * α ^ 2)) * (-α * besselJ 1 (α * r))) r :=
      hpoly2.mul h0
    have hterm3 : HasDerivAt (fun y : ℝ ↦ (y / α ^ 3) * besselJ 1 (α * y))
        ((1 / α ^ 3) * (α * r * besselJ 0 (α * r))) r := by
      have hrew : (fun y : ℝ ↦ (y / α ^ 3) * besselJ 1 (α * y)) =
          fun y : ℝ ↦ (1 / α ^ 3) * (y * besselJ 1 (α * y)) :=
        funext fun y ↦ by ring
      rw [hrew]
      exact h1.const_mul (1 / α ^ 3)
    refine ((hterm1.sub hterm2).add hterm3).congr_deriv ?_
    dsimp only [F']
    field_simp [hα.ne']
    ring
  have hc0 : Continuous (besselJ 0) := by
    simpa using continuous_besselJ_natCast 0
  have hc1 : Continuous (besselJ 1) := by
    simpa using continuous_besselJ_natCast 1
  have hF_cont : Continuous F := by
    dsimp only [F]
    exact (((continuous_id.mul (continuous_const.sub (continuous_id.pow 2))).div_const
      (4 * α)).mul (hc1.comp (continuous_const.mul continuous_id))).sub
      (((continuous_id.pow 2).div_const (2 * α ^ 2)).mul
        (hc0.comp (continuous_const.mul continuous_id))) |>.add
      ((continuous_id.div_const (α ^ 3)).mul (hc1.comp (continuous_const.mul continuous_id)))
  have hF'_cont : Continuous F' := by
    dsimp only [F']
    exact (continuous_id.mul ((continuous_const.sub (continuous_id.pow 2)).div_const 4)).mul
      (hc0.comp (continuous_const.mul continuous_id))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hF_deriv
    (hF'_cont.intervalIntegrable 0 1)
    hF_cont.continuousAt.continuousWithinAt hF_cont.continuousAt.continuousWithinAt
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = besselJ 1 α / α ^ 3 := by
    dsimp only [F]
    rw [mul_one, hj0]
    ring
  rw [hF1, hF0, sub_zero] at hftc
  exact hftc

end Real

end
