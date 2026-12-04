/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.HypoellipticDiffusion.SchwartzVecField

/-!
# Kohn's Subelliptic Estimates for Sum-of-Squares Operators

This module formalizes J. J. Kohn's 1973 pseudodifferential commutator proof of subelliptic
a priori estimates for Hörmander sum-of-squares operators
$$P = \sum_{k \in \kappa} X_k^* X_k + X_0 + M_c$$
acting on complex Schwartz functions $\mathcal{S}(\mathbb{R}^n, \mathbb{C})$.

## Main results

- `ProbabilityTheory.sumOfSquaresOp`: the global sum-of-squares operator
  `∑ k, X_k^* X_k + X_0 + M_c` on `𝓢(EuclideanSpace ℝ (Fin n), ℂ)`.
- `ProbabilityTheory.KohnSubelliptic`: subelliptic domination of a vector field `Y` at gain
  `ε ∈ (0, 1]` by the energy `opEnergy P u = ‖P u‖_{H^0} + ‖u‖_{H^0}`.
- `ProbabilityTheory.kohnSubelliptic_diffusion`: coercivity of `P` yields `ε = 1` control for
  every diffusion field `X k`.
- `ProbabilityTheory.kohnSubelliptic_lieBracket_diffusion`: Kohn's Lemma 1, halving the gain
  `ε ↦ ε / 2` under `[X_k, Y]`.
- `ProbabilityTheory.exists_norm_actCLM_comp_kohnSubelliptic_le`: Kohn's Lemma 2, bounding
  `‖X_k (Y u)‖_{ε / 2 - 1} ≤ C (‖P u‖_0 + ‖u‖_0)`.
- `ProbabilityTheory.kohnSubelliptic_lieBracket_drift`: Kohn's Lemma 3, quartering the gain
  `ε ↦ ε / 4` under `[X_0, Y]`.
-/

open scoped SchwartzMap ComplexInnerProductSpace RealInnerProductSpace
open MeasureTheory Set Filter Topology Real

namespace ProbabilityTheory

public section

variable {n : ℕ}

/-! ### Bessel potential multipliers and quadratic / inner-product helpers -/

/-- The order-$r$ Bessel potential Fourier multiplier `Λ^r = (1 + |ξ|^2)^{r / 2}` on complex
Schwartz functions. -/
@[expose]
noncomputable def besselOp (r : ℝ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (besselWeight (E := EuclideanSpace ℝ (Fin n)) r)

/-- Definitional equation for `besselOp`. -/
lemma besselOp_eq (r : ℝ) :
    besselOp (n := n) r =
      SchwartzMap.fourierMultiplierCLM ℂ (besselWeight (E := EuclideanSpace ℝ (Fin n)) r) :=
  rfl

/-- Exact Sobolev mapping identity `‖Λ^r u‖_t = ‖u‖_{t + r}`. -/
@[simp]
lemma norm_besselOp (r t : ℝ) (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 (besselOp r u)‖ =
      ‖SchwartzMap.toBesselPotentialSpaceCLM (t + r) 2 u‖ :=
  norm_toBesselPotentialSpaceCLM_besselMultiplier r t u

/-- Symmetry of `besselOp r` with respect to the complex `L²` inner product. -/
lemma integral_inner_besselOp (r : ℝ) (u v : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∫ x, inner ℂ (besselOp r u x) (v x) = ∫ x, inner ℂ (u x) (besselOp r v x) := by
  have hm : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖ξ‖ ^ 2) ^ (r / 2)).HasTemperateGrowth := by
    fun_prop
  have hbw : besselWeight (E := EuclideanSpace ℝ (Fin n)) r =
      fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) := by
    ext ξ; exact besselWeight_apply r ξ
  rw [besselOp_eq, hbw]
  exact integral_inner_fourierMultiplierCLM_real_even hm u v

/-- Self-pairing `⟨Λ^{2s} u, u⟩ = ‖u‖_{H^s}^2`. -/
lemma integral_inner_besselOp_self (s : ℝ) (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∫ x, inner ℂ (besselOp (2 * s) u x) (u x) =
      ((‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ ^ 2 : ℝ) : ℂ) :=
  integral_inner_besselMultiplier_self s u

/-- Real-part form of `integral_inner_besselOp_self`. -/
lemma re_integral_inner_besselOp_self (s : ℝ) (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∫ x, inner ℂ (besselOp (2 * s) u x) (u x)).re =
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ ^ 2 := by
  rw [integral_inner_besselOp_self, Complex.ofReal_re]

/-- Pointwise inner product of two complex Schwartz functions is integrable. -/
lemma integrable_inner_schwartz (u v : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Integrable (fun x ↦ inner ℂ (u x) (v x)) := by
  refine ((u.integrable_pow_mul (μ := volume) 0).norm.mul_const (⨆ x, ‖v x‖)).mono'
    (u.continuous.inner v.continuous).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [pow_zero, one_mul, norm_norm]
  have hbdd : BddAbove (range fun y ↦ ‖v y‖) := by
    obtain ⟨C, hC⟩ := v.decay' 0 0
    refine ⟨C, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hy := hC y
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hy
    exact hy
  exact (norm_inner_le_norm (u x) (v x)).trans
    (mul_le_mul_of_nonneg_left (le_ciSup hbdd x) (norm_nonneg _))

private lemma mul_le_mul_sq {a b A B R : ℝ} (ha : a ≤ A * R) (hb : b ≤ B * R)
    (hb0 : 0 ≤ b) (hA0 : 0 ≤ A) (hR0 : 0 ≤ R) :
    a * b ≤ A * B * R ^ 2 := by
  calc a * b ≤ (A * R) * (B * R) := mul_le_mul ha hb hb0 (mul_nonneg hA0 hR0)
    _ = A * B * R ^ 2 := by ring

private lemma mul_le_mul_prod {a b A B Q R : ℝ} (ha : a ≤ A * Q) (hb : b ≤ B * R)
    (hb0 : 0 ≤ b) (hA0 : 0 ≤ A) (hQ0 : 0 ≤ Q) :
    a * b ≤ A * B * Q * R := by
  calc a * b ≤ (A * Q) * (B * R) := mul_le_mul ha hb hb0 (mul_nonneg hA0 hQ0)
    _ = A * B * Q * R := by ring

private lemma re_integral_inner_add_left (a b w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∫ x, inner ℂ ((a + b) x) (w x)).re =
      (∫ x, inner ℂ (a x) (w x)).re + (∫ x, inner ℂ (b x) (w x)).re := by
  have h : (fun x ↦ inner ℂ ((a + b) x) (w x)) =
      fun x ↦ inner ℂ (a x) (w x) + inner ℂ (b x) (w x) := by
    ext x; rw [add_apply, inner_add_left]
  rw [h, integral_add (integrable_inner_schwartz a w) (integrable_inner_schwartz b w),
    Complex.add_re]

private lemma re_integral_inner_sub_left (a b w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∫ x, inner ℂ ((a - b) x) (w x)).re =
      (∫ x, inner ℂ (a x) (w x)).re - (∫ x, inner ℂ (b x) (w x)).re := by
  have h : (fun x ↦ inner ℂ ((a - b) x) (w x)) =
      fun x ↦ inner ℂ (a x) (w x) - inner ℂ (b x) (w x) := by
    ext x; rw [sub_apply, inner_sub_left]
  rw [h, integral_sub (integrable_inner_schwartz a w) (integrable_inner_schwartz b w),
    Complex.sub_re]

private lemma re_integral_inner_neg_left (a w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∫ x, inner ℂ ((-a) x) (w x)).re = -(∫ x, inner ℂ (a x) (w x)).re := by
  have h : (fun x ↦ inner ℂ ((-a) x) (w x)) = fun x ↦ -inner ℂ (a x) (w x) := by
    ext x; rw [neg_apply, inner_neg_left]
  rw [h, integral_neg, Complex.neg_re]

private lemma re_integral_inner_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∫ x, inner ℂ ((∑ i ∈ s, f i) x) (w x)).re =
      ∑ i ∈ s, (∫ x, inner ℂ (f i x) (w x)).re := by
  have h : (fun x ↦ inner ℂ ((∑ i ∈ s, f i) x) (w x)) =
      fun x ↦ ∑ i ∈ s, inner ℂ (f i x) (w x) := by
    ext x; rw [sum_apply, sum_inner]
  rw [h, integral_finsetSum _ fun i _ ↦ integrable_inner_schwartz (f i) w, Complex.re_sum]

private lemma re_integral_inner_sub_right (w a b : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∫ x, inner ℂ (w x) ((a - b) x)).re =
      (∫ x, inner ℂ (w x) (a x)).re - (∫ x, inner ℂ (w x) (b x)).re := by
  have h : (fun x ↦ inner ℂ (w x) ((a - b) x)) =
      fun x ↦ inner ℂ (w x) (a x) - inner ℂ (w x) (b x) := by
    ext x; rw [sub_apply, inner_sub_right]
  rw [h, integral_sub (integrable_inner_schwartz w a) (integrable_inner_schwartz w b),
    Complex.sub_re]

private lemma re_integral_inner_sum_right {ι : Type*} (w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (s : Finset ι) (f : ι → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∫ x, inner ℂ (w x) ((∑ i ∈ s, f i) x)).re =
      ∑ i ∈ s, (∫ x, inner ℂ (w x) (f i x)).re := by
  have h : (fun x ↦ inner ℂ (w x) ((∑ i ∈ s, f i) x)) =
      fun x ↦ ∑ i ∈ s, inner ℂ (w x) (f i x) := by
    ext x; rw [sum_apply, inner_sum]
  rw [h, integral_finsetSum _ fun i _ ↦ integrable_inner_schwartz w (f i), Complex.re_sum]

/-- Absolute real-part Sobolev duality bound `|Re ∫ ⟨u, v⟩| ≤ ‖u‖_s ‖v‖_{-s}`. -/
lemma abs_re_integral_inner_le_sobolev (s : ℝ) (u v : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    |(∫ x, inner ℂ (u x) (v x)).re| ≤
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ *
        ‖SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 v‖ :=
  (Complex.abs_re_le_norm _).trans (norm_integral_inner_le_sobolev s u v)

/-- Upper real-part Sobolev duality bound `Re ∫ ⟨u, v⟩ ≤ ‖u‖_s ‖v‖_{-s}`. -/
lemma re_integral_inner_le_sobolev (s : ℝ) (u v : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∫ x, inner ℂ (u x) (v x)).re ≤
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ *
        ‖SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 v‖ :=
  (le_abs_self _).trans (abs_re_integral_inner_le_sobolev s u v)

/-- Lower real-part Sobolev duality bound `-Re ∫ ⟨u, v⟩ ≤ ‖u‖_s ‖v‖_{-s}`. -/
lemma neg_re_integral_inner_le_sobolev (s : ℝ) (u v : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    -(∫ x, inner ℂ (u x) (v x)).re ≤
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ *
        ‖SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 v‖ :=
  (neg_le_abs _).trans (abs_re_integral_inner_le_sobolev s u v)

/-- First-order commutator bound `[X, Λ^r] : H^t → H^{t - r}`. -/
lemma exists_norm_comm_actCLM_besselOp_le (X : SchwartzVecField n) (r t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (t - r) 2
          ((X.actCLM ∘L besselOp r - besselOp r ∘L X.actCLM) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := X.exists_norm_comm_actCLM_fourierMultiplierCLM_le r t
  obtain ⟨M₁, hM₁0, hM₁⟩ :=
    exists_norm_iteratedFDeriv_besselWeight_le (E := EuclideanSpace ℝ (Fin n)) r 1
  refine ⟨C₀ * M₁, mul_nonneg hC₀0 hM₁0, fun u ↦ ?_⟩
  rw [besselOp_eq]
  exact hC₀ (hasTemperateGrowth_besselWeight r) hM₁0 (by simpa using hM₁) u

/-- First-order commutator bound `[X^*, Λ^r] : H^t → H^{t - r}`. -/
lemma exists_norm_comm_adjCLM_besselOp_le (X : SchwartzVecField n) (r t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (t - r) 2
          ((X.adjCLM ∘L besselOp r - besselOp r ∘L X.adjCLM) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := X.exists_norm_comm_adjCLM_fourierMultiplierCLM_le r t
  obtain ⟨M₁, hM₁0, hM₁⟩ :=
    exists_norm_iteratedFDeriv_besselWeight_le (E := EuclideanSpace ℝ (Fin n)) r 1
  refine ⟨C₀ * M₁, mul_nonneg hC₀0 hM₁0, fun u ↦ ?_⟩
  rw [besselOp_eq]
  exact hC₀ (hasTemperateGrowth_besselWeight r) hM₁0 (by simpa using hM₁) u

/-- Double commutator bound `[[X^*, Λ^r], Y] : H^t → H^{t - r}`. -/
lemma exists_norm_doubleComm_adjCLM_actCLM_besselOp_le (X Y : SchwartzVecField n) (r t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (t - r) 2
          (((X.adjCLM ∘L besselOp r - besselOp r ∘L X.adjCLM) ∘L Y.actCLM -
            Y.actCLM ∘L (X.adjCLM ∘L besselOp r - besselOp r ∘L X.adjCLM)) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := X.exists_norm_doubleComm_adjCLM_actCLM_le Y r t
  obtain ⟨M₁, hM₁0, hM₁⟩ :=
    exists_norm_iteratedFDeriv_besselWeight_le (E := EuclideanSpace ℝ (Fin n)) r 1
  obtain ⟨M₂, hM₂0, hM₂⟩ :=
    exists_norm_iteratedFDeriv_besselWeight_le (E := EuclideanSpace ℝ (Fin n)) r 2
  refine ⟨C₀ * (M₁ + M₂), mul_nonneg hC₀0 (add_nonneg hM₁0 hM₂0), fun u ↦ ?_⟩
  rw [besselOp_eq]
  exact hC₀ (hasTemperateGrowth_besselWeight r) hM₁0 hM₂0
    (by simpa using hM₁) (by simpa using hM₂) u

/-- First-order mapping bound `[X^*, Y] : H^t → H^{t - 1}`. -/
lemma exists_norm_comm_adjCLM_actCLM_le (X Y : SchwartzVecField n) (t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (t - 1) 2
          ((X.adjCLM ∘L Y.actCLM - Y.actCLM ∘L X.adjCLM) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := (X.lieBracket Y).exists_norm_actCLM_le t
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (t - 1) (realToComplex (Y.actReal X.div))
  refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun u ↦ ?_⟩
  rw [X.comm_adjCLM_actCLM Y, add_apply, neg_apply, map_add, map_neg, add_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  refine add_le_add (hC₁ u) ((hC₂ u).trans ?_)
  gcongr
  exact norm_toBesselPotentialSpaceCLM_mono (by linarith) u

/-- Quadratic absorption: if `q^2 ≤ A r^2 + B q r` with nonnegative reals, then
`q ≤ √(2 A + B^2) * r`. -/
lemma real_quad_le {q r A B : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (hA : 0 ≤ A)
    (h : q ^ 2 ≤ A * r ^ 2 + B * q * r) :
    q ≤ √(2 * A + B ^ 2) * r := by
  have hsq : q ^ 2 ≤ (2 * A + B ^ 2) * r ^ 2 := by
    nlinarith [sq_nonneg (q - B * r)]
  have hroot := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hq, Real.sqrt_mul (by positivity), Real.sqrt_sq hr] at hroot
  exact hroot

/-- Skew-symmetry of `Λ^r X_0` on the diagonal:
`2 Re ∫ ⟨Λ^r (X_0 w), w⟩ = -Re ∫ ⟨[X_0, Λ^r] w, w⟩ - Re ∫ ⟨M_{div X_0} (Λ^r w), w⟩`
expressed as a real-part identity. -/
lemma two_mul_re_integral_inner_besselOp_actCLM_self (X : SchwartzVecField n) (r : ℝ)
    (w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    2 * (∫ x, inner ℂ (besselOp r (X.actCLM w) x) (w x)).re =
      -(∫ x, inner ℂ ((X.actCLM ∘L besselOp r - besselOp r ∘L X.actCLM) w x) (w x)).re -
      (∫ x, inner ℂ (SchwartzMap.smulLeftCLM ℂ (realToComplex X.div : _ → ℂ)
        (besselOp r w) x) (w x)).re := by
  have hconj : (∫ x, inner ℂ (besselOp r (X.actCLM w) x) (w x)).re =
      (∫ x, inner ℂ (X.adjCLM (besselOp r w) x) (w x)).re := by
    have hc := congrArg Complex.re
      (integral_conj (μ := volume) (f := fun x ↦ inner ℂ (besselOp r (X.actCLM w) x) (w x)))
    simp only [Complex.conj_re, inner_conj_symm] at hc
    rw [← hc, ← integral_inner_besselOp, ← X.integral_inner_adjCLM]
  have hsplit : X.adjCLM (besselOp r w) =
      -((X.actCLM ∘L besselOp r - besselOp r ∘L X.actCLM) w) - besselOp r (X.actCLM w) -
        SchwartzMap.smulLeftCLM ℂ (realToComplex X.div : _ → ℂ) (besselOp r w) := by
    ext x
    simp only [SchwartzVecField.adjCLM_apply, sub_apply, neg_apply,
      ContinuousLinearMap.comp_apply]
    ring
  rw [hsplit, re_integral_inner_sub_left, re_integral_inner_sub_left, re_integral_inner_neg_left]
    at hconj
  linarith

/-! ### Sum-of-squares operator, energy functional, and Kohn subelliptic class -/

/-- The global sum-of-squares differential operator
`P = ∑ k, X_k^* ∘ X_k + X_0 + M_c` on complex Schwartz functions. -/
@[expose]
noncomputable def sumOfSquaresOp {κ : Type*} [Fintype κ]
    (X : κ → SchwartzVecField n) (X₀ : SchwartzVecField n)
    (c : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (∑ k : κ, (X k).adjCLM ∘L (X k).actCLM) + X₀.actCLM +
    SchwartzMap.smulLeftCLM ℂ (realToComplex c : EuclideanSpace ℝ (Fin n) → ℂ)

/-- Pointwise operator application formula for `sumOfSquaresOp`. -/
lemma sumOfSquaresOp_apply {κ : Type*} [Fintype κ]
    (X : κ → SchwartzVecField n) (X₀ : SchwartzVecField n)
    (c : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    sumOfSquaresOp X X₀ c u =
      (∑ k : κ, (X k).adjCLM ((X k).actCLM u)) + X₀.actCLM u +
        SchwartzMap.smulLeftCLM ℂ (realToComplex c : EuclideanSpace ℝ (Fin n) → ℂ) u := by
  simp [sumOfSquaresOp]

/-- The `L²` graph energy `opEnergy P u = ‖P u‖_{H^0} + ‖u‖_{H^0}`. -/
@[expose]
noncomputable def opEnergy
    (P : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : ℝ :=
  ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (P u)‖ +
    ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖

/-- Definitional expansion of `opEnergy`. -/
lemma opEnergy_eq
    (P : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    opEnergy P u = ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (P u)‖ +
      ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖ :=
  rfl

lemma opEnergy_nonneg
    (P : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    0 ≤ opEnergy P u :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

lemma norm_zero_le_opEnergy
    (P : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖ ≤ opEnergy P u :=
  le_add_of_nonneg_left (norm_nonneg _)

lemma norm_op_le_opEnergy
    (P : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (P u)‖ ≤ opEnergy P u :=
  le_add_of_nonneg_right (norm_nonneg _)

/-- **Basic energy inequality**: `∑ k ‖X_k u‖_0^2 ≤ C * (opEnergy P u)^2`. -/
theorem exists_sum_norm_actCLM_sq_le {κ : Type*} [Fintype κ]
    (X : κ → SchwartzVecField n) (X₀ : SchwartzVecField n)
    (c : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ∑ k : κ, ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 ((X k).actCLM u)‖ ^ 2 ≤
        C * opEnergy (sumOfSquaresOp X X₀ c) u ^ 2 := by
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (0 : ℝ) (realToComplex X₀.div)
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (0 : ℝ) (realToComplex c)
  refine ⟨1 + (1 / 2) * C₁ + C₂, by positivity, fun u ↦ ?_⟩
  let P := sumOfSquaresOp X X₀ c
  have hR0 := opEnergy_nonneg P u
  have hsum_eq : ∑ k : κ, ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 ((X k).actCLM u)‖ ^ 2 =
      (∫ x, inner ℂ (P u x) (u x)).re +
      (1 / 2) * (∫ x, inner ℂ
        (SchwartzMap.smulLeftCLM ℂ (realToComplex X₀.div : _ → ℂ) u x) (u x)).re -
      (∫ x, inner ℂ
        (SchwartzMap.smulLeftCLM ℂ (realToComplex c : _ → ℂ) u x) (u x)).re := by
    have hre : (∫ x, inner ℂ (P u x) (u x)).re =
        (∑ k : κ, (∫ x, inner ℂ ((X k).adjCLM ((X k).actCLM u) x) (u x)).re) +
        (∫ x, inner ℂ (X₀.actCLM u x) (u x)).re +
        (∫ x, inner ℂ
          (SchwartzMap.smulLeftCLM ℂ (realToComplex c : _ → ℂ) u x) (u x)).re := by
      rw [sumOfSquaresOp_apply, re_integral_inner_add_left, re_integral_inner_add_left,
        re_integral_inner_sum_left]
    have hdiag : ∀ k : κ,
        (∫ x, inner ℂ ((X k).adjCLM ((X k).actCLM u) x) (u x)).re =
          ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 ((X k).actCLM u)‖ ^ 2 := fun k ↦ by
      rw [(X k).integral_inner_adjCLM, integral_inner_self_eq_norm_sobolev_zero, Complex.ofReal_re]
    simp_rw [hdiag] at hre
    have hskew := X₀.two_mul_re_integral_inner_actCLM_self u
    linarith
  have h1 : (∫ x, inner ℂ (P u x) (u x)).re ≤ opEnergy P u ^ 2 := by
    have hb := re_integral_inner_le_sobolev 0 (P u) u
    rw [neg_zero] at hb
    calc _ ≤ ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (P u)‖ *
          ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖ := hb
      _ ≤ opEnergy P u * opEnergy P u :=
          mul_le_mul (norm_op_le_opEnergy P u) (norm_zero_le_opEnergy P u) (norm_nonneg _) hR0
      _ = opEnergy P u ^ 2 := (sq _).symm
  have h2 : (∫ x, inner ℂ
      (SchwartzMap.smulLeftCLM ℂ (realToComplex X₀.div : _ → ℂ) u x) (u x)).re ≤
      C₁ * opEnergy P u ^ 2 := by
    have hb := re_integral_inner_le_sobolev 0
      (SchwartzMap.smulLeftCLM ℂ (realToComplex X₀.div : _ → ℂ) u) u
    rw [neg_zero] at hb
    have hdiv := (hC₁ u).trans (mul_le_mul_of_nonneg_left (norm_zero_le_opEnergy P u) hC₁0)
    exact (hb.trans (mul_le_mul hdiv (norm_zero_le_opEnergy P u) (norm_nonneg _)
      (mul_nonneg hC₁0 hR0))).trans_eq (by ring)
  have h3 : -(∫ x, inner ℂ
      (SchwartzMap.smulLeftCLM ℂ (realToComplex c : _ → ℂ) u x) (u x)).re ≤
      C₂ * opEnergy P u ^ 2 := by
    have hb := neg_re_integral_inner_le_sobolev 0
      (SchwartzMap.smulLeftCLM ℂ (realToComplex c : _ → ℂ) u) u
    rw [neg_zero] at hb
    have hc := (hC₂ u).trans (mul_le_mul_of_nonneg_left (norm_zero_le_opEnergy P u) hC₂0)
    exact (hb.trans (mul_le_mul hc (norm_zero_le_opEnergy P u) (norm_nonneg _)
      (mul_nonneg hC₂0 hR0))).trans_eq (by ring)
  rw [hsum_eq]
  change _ ≤ (1 + 1 / 2 * C₁ + C₂) * opEnergy P u ^ 2
  linarith only [h1, h2, h3]

/-- Uniform `H^0` bound for every diffusion field `X k` in terms of `opEnergy P u`. -/
theorem exists_norm_actCLM_le_opEnergy {κ : Type*} [Fintype κ]
    (X : κ → SchwartzVecField n) (X₀ : SchwartzVecField n)
    (c : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    ∃ C, 0 ≤ C ∧ ∀ k : κ, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 ((X k).actCLM u)‖ ≤
        C * opEnergy (sumOfSquaresOp X X₀ c) u := by
  obtain ⟨C, hC0, hC⟩ := exists_sum_norm_actCLM_sq_le X X₀ c
  refine ⟨√C, Real.sqrt_nonneg _, fun k u ↦ ?_⟩
  have hterm : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 ((X k).actCLM u)‖ ^ 2 ≤
      C * opEnergy (sumOfSquaresOp X X₀ c) u ^ 2 :=
    (Finset.single_le_sum
      (f := fun j : κ ↦ ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 ((X j).actCLM u)‖ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans (hC u)
  have hrt := Real.sqrt_le_sqrt hterm
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hC0, Real.sqrt_sq (opEnergy_nonneg _ _)] at hrt
  exact hrt

/-- **Kohn subelliptic domination**: a Schwartz vector field `Y` is dominated at gain
`ε ∈ (0, 1]` by `P` if `‖Y u‖_{H^{ε - 1}} ≤ C (‖P u‖_{H^0} + ‖u‖_{H^0})` uniformly on Schwartz
functions. -/
@[expose]
def KohnSubelliptic
    (P : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (Y : SchwartzVecField n) (ε : ℝ) : Prop :=
  0 < ε ∧ ε ≤ 1 ∧ ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
    ‖SchwartzMap.toBesselPotentialSpaceCLM (ε - 1) 2 (Y.actCLM u)‖ ≤ C * opEnergy P u

/-- Definitional characterization of `KohnSubelliptic`. -/
lemma kohnSubelliptic_iff
    (P : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (Y : SchwartzVecField n) (ε : ℝ) :
    KohnSubelliptic P Y ε ↔
      0 < ε ∧ ε ≤ 1 ∧ ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM (ε - 1) 2 (Y.actCLM u)‖ ≤ C * opEnergy P u :=
  Iff.rfl

/-- Every diffusion field `X k` satisfies `KohnSubelliptic (sumOfSquaresOp X X₀ c) (X k) 1`. -/
theorem kohnSubelliptic_diffusion {κ : Type*} [Fintype κ]
    (X : κ → SchwartzVecField n) (X₀ : SchwartzVecField n)
    (c : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (k : κ) :
    KohnSubelliptic (sumOfSquaresOp X X₀ c) (X k) 1 := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_actCLM_le_opEnergy X X₀ c
  refine ⟨zero_lt_one, le_rfl, C, hC0, fun u ↦ ?_⟩
  rw [sub_self]
  exact hC k u

/-- Monotonicity of `KohnSubelliptic` in the gain parameter `ε`. -/
theorem kohnSubelliptic_mono
    {P : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    {Y : SchwartzVecField n} {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂)
    (h : KohnSubelliptic P Y ε₂) :
    KohnSubelliptic P Y ε₁ := by
  obtain ⟨_, hε₂1, C, hC0, hC⟩ := h
  refine ⟨hε₁, hle.trans hε₂1, C, hC0, fun u ↦ ?_⟩
  exact (norm_toBesselPotentialSpaceCLM_mono (by linarith) _).trans (hC u)

/-- Closure of `KohnSubelliptic` under `0`. -/
theorem kohnSubelliptic_zero
    (P : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    KohnSubelliptic P SchwartzVecField.zero ε := by
  refine ⟨hε0, hε1, 0, le_rfl, fun u ↦ ?_⟩
  rw [SchwartzVecField.actCLM_zero, zero_apply, map_zero, norm_zero, zero_mul]

/-- Closure of `KohnSubelliptic` under negation. -/
theorem kohnSubelliptic_neg
    {P : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    {Y : SchwartzVecField n} {ε : ℝ} (hY : KohnSubelliptic P Y ε) :
    KohnSubelliptic P Y.neg ε := by
  obtain ⟨hε0, hε1, C, hC0, hC⟩ := hY
  refine ⟨hε0, hε1, C, hC0, fun u ↦ ?_⟩
  rw [SchwartzVecField.actCLM_neg, neg_apply, map_neg, norm_neg]
  exact hC u

/-- Closure of `KohnSubelliptic` under addition. -/
theorem kohnSubelliptic_add
    {P : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    {Y₁ Y₂ : SchwartzVecField n} {ε : ℝ}
    (h₁ : KohnSubelliptic P Y₁ ε) (h₂ : KohnSubelliptic P Y₂ ε) :
    KohnSubelliptic P (Y₁.add Y₂) ε := by
  obtain ⟨hε0, hε1, C₁, hC₁0, hC₁⟩ := h₁
  obtain ⟨_, _, C₂, hC₂0, hC₂⟩ := h₂
  refine ⟨hε0, hε1, C₁ + C₂, add_nonneg hC₁0 hC₂0, fun u ↦ ?_⟩
  rw [SchwartzVecField.actCLM_add, add_apply, map_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC₁ u) (hC₂ u))

/-- Closure of `KohnSubelliptic` under real scalar multiplication. -/
theorem kohnSubelliptic_scale
    {P : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (a : ℝ) {Y : SchwartzVecField n} {ε : ℝ} (hY : KohnSubelliptic P Y ε) :
    KohnSubelliptic P (Y.scale a) ε := by
  obtain ⟨hε0, hε1, C, hC0, hC⟩ := hY
  refine ⟨hε0, hε1, |a| * C, mul_nonneg (abs_nonneg _) hC0, fun u ↦ ?_⟩
  rw [SchwartzVecField.actCLM_scale, smul_apply, map_smul, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC u) (abs_nonneg _)

/-- Closure of `KohnSubelliptic` under multiplication by a real Schwartz function. -/
theorem kohnSubelliptic_smul
    {P : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (a : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) {Y : SchwartzVecField n} {ε : ℝ}
    (hY : KohnSubelliptic P Y ε) :
    KohnSubelliptic P (Y.smul a) ε := by
  obtain ⟨hε0, hε1, C, hC0, hC⟩ := hY
  obtain ⟨Ca, hCa0, hCa⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (ε - 1) (realToComplex a)
  refine ⟨hε0, hε1, Ca * C, mul_nonneg hCa0 hC0, fun u ↦ ?_⟩
  rw [SchwartzVecField.actCLM_smul, ContinuousLinearMap.comp_apply, mul_assoc]
  exact (hCa (Y.actCLM u)).trans (mul_le_mul_of_nonneg_left (hC u) hCa0)

/-- The formal adjoint `Y^*` inherits the same `H^{ε - 1}` energy bound as `Y`. -/
theorem exists_norm_adjCLM_le_of_kohnSubelliptic
    {P : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    {Y : SchwartzVecField n} {ε : ℝ} (hY : KohnSubelliptic P Y ε) :
    ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (ε - 1) 2 (Y.adjCLM u)‖ ≤ C * opEnergy P u := by
  obtain ⟨_, hε1, C₁, hC₁0, hC₁⟩ := hY
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (ε - 1) (realToComplex Y.div)
  refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun u ↦ ?_⟩
  rw [Y.adjCLM_apply, map_sub, map_neg, add_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  refine add_le_add (hC₁ u) ((hC₂ u).trans ?_)
  exact mul_le_mul_of_nonneg_left
    ((norm_toBesselPotentialSpaceCLM_mono (by linarith) u).trans (norm_zero_le_opEnergy P u)) hC₂0

/-! ### Commuting a vector field past `Λ^r ∘ Z` -/

private lemma exists_norm_adjCLM_besselOp_actCLM_le (A Z : SchwartzVecField n) (r s : ℝ)
    (hrs : s + r ≤ -1) :
    ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (A.adjCLM (besselOp r (Z.actCLM u)))‖ ≤
        C * (‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖ +
          ‖SchwartzMap.toBesselPotentialSpaceCLM (s + r + 1) 2 (A.adjCLM u)‖) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_comm_adjCLM_besselOp_le A r (s + r)
  obtain ⟨C_Z0, hC_Z0, hZ0⟩ := Z.exists_norm_actCLM_le 0
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_comm_adjCLM_actCLM_le A Z 0
  obtain ⟨C₃, hC₃0, hC₃⟩ := Z.exists_norm_actCLM_le (s + r + 1)
  refine ⟨C₁ * C_Z0 + C₂ + C₃, by positivity, fun u ↦ ?_⟩
  have hsplit : A.adjCLM (besselOp r (Z.actCLM u)) =
      (A.adjCLM ∘L besselOp r - besselOp r ∘L A.adjCLM) (Z.actCLM u) +
      besselOp r ((A.adjCLM ∘L Z.actCLM - Z.actCLM ∘L A.adjCLM) u) +
      besselOp r (Z.actCLM (A.adjCLM u)) := by
    simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  have hs : s + r - r = s := by ring
  have hsr : s + r + 1 - 1 = s + r := by ring
  have h1 : ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
      ((A.adjCLM ∘L besselOp r - besselOp r ∘L A.adjCLM) (Z.actCLM u))‖ ≤
      C₁ * C_Z0 * ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖ := by
    have hc := hC₁ (Z.actCLM u)
    rw [hs] at hc
    refine hc.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₁0
    refine (norm_toBesselPotentialSpaceCLM_mono hrs _).trans ?_
    have hz := hZ0 u
    rw [zero_sub] at hz
    exact hz
  have h2 : ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
      (besselOp r ((A.adjCLM ∘L Z.actCLM - Z.actCLM ∘L A.adjCLM) u))‖ ≤
      C₂ * ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖ := by
    rw [norm_besselOp]
    refine (norm_toBesselPotentialSpaceCLM_mono hrs _).trans ?_
    have hc := hC₂ u
    rw [zero_sub] at hc
    exact hc
  have h3 : ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (besselOp r (Z.actCLM (A.adjCLM u)))‖ ≤
      C₃ * ‖SchwartzMap.toBesselPotentialSpaceCLM (s + r + 1) 2 (A.adjCLM u)‖ := by
    rw [norm_besselOp]
    have h := hC₃ (A.adjCLM u)
    rw [hsr] at h
    exact h
  rw [hsplit, map_add, map_add]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  have hnu : 0 ≤ ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖ := norm_nonneg _
  have hna : 0 ≤ ‖SchwartzMap.toBesselPotentialSpaceCLM (s + r + 1) 2 (A.adjCLM u)‖ :=
    norm_nonneg _
  have hcomb : C₁ * C_Z0 * ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖ +
      C₂ * ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖ +
      C₃ * ‖SchwartzMap.toBesselPotentialSpaceCLM (s + r + 1) 2 (A.adjCLM u)‖ ≤
      (C₁ * C_Z0 + C₂ + C₃) * (‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖ +
        ‖SchwartzMap.toBesselPotentialSpaceCLM (s + r + 1) 2 (A.adjCLM u)‖) := by
    nlinarith only [mul_nonneg hC₁0 hC_Z0, hC₂0, hC₃0, hnu, hna]
  linarith only [h1, h2, h3, hcomb]

private lemma exists_norm_actCLM_besselOp_actCLM_le (A Z : SchwartzVecField n) (r s : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ v : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (A.actCLM (besselOp r (Z.actCLM v)))‖ ≤
        C * (‖SchwartzMap.toBesselPotentialSpaceCLM (s + r + 1) 2 v‖ +
          ‖SchwartzMap.toBesselPotentialSpaceCLM (s + r + 1) 2 (A.actCLM v)‖) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_comm_actCLM_besselOp_le A r (s + r)
  obtain ⟨C_Z, hC_Z0, hZ⟩ := Z.exists_norm_actCLM_le (s + r + 1)
  obtain ⟨C₂, hC₂0, hC₂⟩ := (A.lieBracket Z).exists_norm_actCLM_le (s + r + 1)
  refine ⟨C₁ * C_Z + C₂ + C_Z, by positivity, fun v ↦ ?_⟩
  have hsplit : A.actCLM (besselOp r (Z.actCLM v)) =
      (A.actCLM ∘L besselOp r - besselOp r ∘L A.actCLM) (Z.actCLM v) +
      besselOp r ((A.lieBracket Z).actCLM v) +
      besselOp r (Z.actCLM (A.actCLM v)) := by
    rw [← A.comm_actCLM_actCLM Z]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  have hs : s + r - r = s := by ring
  have hsr : s + r + 1 - 1 = s + r := by ring
  have h1 : ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
      ((A.actCLM ∘L besselOp r - besselOp r ∘L A.actCLM) (Z.actCLM v))‖ ≤
      C₁ * C_Z * ‖SchwartzMap.toBesselPotentialSpaceCLM (s + r + 1) 2 v‖ := by
    have hc := hC₁ (Z.actCLM v)
    rw [hs] at hc
    have hz := hZ v
    rw [hsr] at hz
    rw [mul_assoc]
    exact hc.trans (mul_le_mul_of_nonneg_left hz hC₁0)
  have h2 : ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
      (besselOp r ((A.lieBracket Z).actCLM v))‖ ≤
      C₂ * ‖SchwartzMap.toBesselPotentialSpaceCLM (s + r + 1) 2 v‖ := by
    rw [norm_besselOp]
    have hc := hC₂ v
    rw [hsr] at hc
    exact hc
  have h3 : ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (besselOp r (Z.actCLM (A.actCLM v)))‖ ≤
      C_Z * ‖SchwartzMap.toBesselPotentialSpaceCLM (s + r + 1) 2 (A.actCLM v)‖ := by
    rw [norm_besselOp]
    have hz := hZ (A.actCLM v)
    rw [hsr] at hz
    exact hz
  rw [hsplit, map_add, map_add]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  have hnv : 0 ≤ ‖SchwartzMap.toBesselPotentialSpaceCLM (s + r + 1) 2 v‖ := norm_nonneg _
  have hna : 0 ≤ ‖SchwartzMap.toBesselPotentialSpaceCLM (s + r + 1) 2 (A.actCLM v)‖ :=
    norm_nonneg _
  have hcomb : C₁ * C_Z * ‖SchwartzMap.toBesselPotentialSpaceCLM (s + r + 1) 2 v‖ +
      C₂ * ‖SchwartzMap.toBesselPotentialSpaceCLM (s + r + 1) 2 v‖ +
      C_Z * ‖SchwartzMap.toBesselPotentialSpaceCLM (s + r + 1) 2 (A.actCLM v)‖ ≤
      (C₁ * C_Z + C₂ + C_Z) * (‖SchwartzMap.toBesselPotentialSpaceCLM (s + r + 1) 2 v‖ +
        ‖SchwartzMap.toBesselPotentialSpaceCLM (s + r + 1) 2 (A.actCLM v)‖) := by
    nlinarith only [mul_nonneg hC₁0 hC_Z0, hC₂0, hC_Z0, hnv, hna]
  linarith only [h1, h2, h3, hcomb]

/-! ### Kohn's Lemma 1: brackets with diffusion fields halve the subelliptic gain -/

/-- **Kohn's Lemma 1**: if `Y` is subelliptic of order `ε`, then `[X_k, Y]` is subelliptic of
order `ε / 2`. -/
theorem kohnSubelliptic_lieBracket_diffusion {κ : Type*} [Fintype κ]
    {X : κ → SchwartzVecField n} {X₀ : SchwartzVecField n}
    {c : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)} {Y : SchwartzVecField n} {ε : ℝ}
    (hY : KohnSubelliptic (sumOfSquaresOp X X₀ c) Y ε) (k : κ) :
    KohnSubelliptic (sumOfSquaresOp X X₀ c) ((X k).lieBracket Y) (ε / 2) := by
  let P := sumOfSquaresOp X X₀ c
  let Z := (X k).lieBracket Y
  have ⟨hε0, hε1, CY, hCY0, hCY⟩ := hY
  obtain ⟨CYadj, hCYadj0, hCYadj⟩ := exists_norm_adjCLM_le_of_kohnSubelliptic hY
  obtain ⟨CX, hCX0, hCX⟩ := exists_norm_actCLM_le_opEnergy X X₀ c
  obtain ⟨CXadj, hCXadj0, hCXadj⟩ :=
    exists_norm_adjCLM_le_of_kohnSubelliptic (kohnSubelliptic_diffusion X X₀ c k)
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    exists_norm_adjCLM_besselOp_actCLM_le (X k) Z (ε - 2) (1 - ε) (by linarith)
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_norm_adjCLM_besselOp_actCLM_le Y Z (ε - 2) 0 (by linarith)
  let K := C₁ * (1 + CXadj) * CY + C₂ * (1 + CYadj) * CX
  refine ⟨by linarith, by linarith, √K, Real.sqrt_nonneg _, fun u ↦ ?_⟩
  have hsq : ‖SchwartzMap.toBesselPotentialSpaceCLM (ε / 2 - 1) 2 (Z.actCLM u)‖ ^ 2 ≤
      K * opEnergy P u ^ 2 := by
    have hR0 := opEnergy_nonneg P u
    have heq_norm : ‖SchwartzMap.toBesselPotentialSpaceCLM (ε / 2 - 1) 2 (Z.actCLM u)‖ ^ 2 =
        (∫ x, inner ℂ ((X k).adjCLM (besselOp (ε - 2) (Z.actCLM u)) x) (Y.actCLM u x)).re -
        (∫ x, inner ℂ (Y.adjCLM (besselOp (ε - 2) (Z.actCLM u)) x) ((X k).actCLM u x)).re := by
      have h2s : 2 * (ε / 2 - 1) = ε - 2 := by ring
      rw [← re_integral_inner_besselOp_self (ε / 2 - 1) (Z.actCLM u), h2s]
      have hZ : Z.actCLM u = (X k).actCLM (Y.actCLM u) - Y.actCLM ((X k).actCLM u) := by
        rw [← (X k).comm_actCLM_actCLM Y]; rfl
      have hpt : (fun x ↦ inner ℂ (besselOp (ε - 2) (Z.actCLM u) x) (Z.actCLM u x)) =
          fun x ↦ inner ℂ (besselOp (ε - 2) (Z.actCLM u) x) ((X k).actCLM (Y.actCLM u) x) -
            inner ℂ (besselOp (ε - 2) (Z.actCLM u) x) (Y.actCLM ((X k).actCLM u) x) := by
        ext x
        rw [hZ, sub_apply, inner_sub_right]
      rw [hpt, integral_sub (integrable_inner_schwartz _ _) (integrable_inner_schwartz _ _),
        Complex.sub_re]
      congr 1
      · exact congrArg Complex.re ((X k).integral_inner_adjCLM _ _).symm
      · exact congrArg Complex.re (Y.integral_inner_adjCLM _ _).symm
    rw [heq_norm]
    have ht1 : (∫ x, inner ℂ ((X k).adjCLM (besselOp (ε - 2) (Z.actCLM u)) x)
        (Y.actCLM u x)).re ≤ C₁ * (1 + CXadj) * CY * opEnergy P u ^ 2 := by
      have hb := re_integral_inner_le_sobolev (1 - ε)
        ((X k).adjCLM (besselOp (ε - 2) (Z.actCLM u))) (Y.actCLM u)
      have hneg : -(1 - ε) = ε - 1 := by ring
      rw [hneg] at hb
      have hsr : 1 - ε + (ε - 2) + 1 = 0 := by ring
      have hA := hC₁ u
      rw [hsr] at hA
      have hXa : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 ((X k).adjCLM u)‖ ≤
          CXadj * opEnergy P u := by
        have h := hCXadj u; rw [sub_self] at h; exact h
      have hsum_le : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖ +
          ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 ((X k).adjCLM u)‖ ≤
          (1 + CXadj) * opEnergy P u := by
        have hnu := norm_zero_le_opEnergy P u
        linarith only [hnu, hXa]
      have hA' : ‖SchwartzMap.toBesselPotentialSpaceCLM (1 - ε) 2
          ((X k).adjCLM (besselOp (ε - 2) (Z.actCLM u)))‖ ≤
          C₁ * (1 + CXadj) * opEnergy P u := by
        rw [mul_assoc]
        exact hA.trans (mul_le_mul_of_nonneg_left hsum_le hC₁0)
      have hYu : ‖SchwartzMap.toBesselPotentialSpaceCLM (ε - 1) 2 (Y.actCLM u)‖ ≤
          CY * opEnergy P u := hCY u
      exact hb.trans (mul_le_mul_sq hA' hYu (norm_nonneg _) (by positivity) hR0)
    have ht2 : -(∫ x, inner ℂ (Y.adjCLM (besselOp (ε - 2) (Z.actCLM u)) x)
        ((X k).actCLM u x)).re ≤ C₂ * (1 + CYadj) * CX * opEnergy P u ^ 2 := by
      have hb := neg_re_integral_inner_le_sobolev 0
        (Y.adjCLM (besselOp (ε - 2) (Z.actCLM u))) ((X k).actCLM u)
      rw [neg_zero] at hb
      have hsr : 0 + (ε - 2) + 1 = ε - 1 := by ring
      have hB := hC₂ u
      rw [hsr] at hB
      have hYa : ‖SchwartzMap.toBesselPotentialSpaceCLM (ε - 1) 2 (Y.adjCLM u)‖ ≤
          CYadj * opEnergy P u := hCYadj u
      have hsum_le : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖ +
          ‖SchwartzMap.toBesselPotentialSpaceCLM (ε - 1) 2 (Y.adjCLM u)‖ ≤
          (1 + CYadj) * opEnergy P u := by
        have hnu := norm_zero_le_opEnergy P u
        linarith only [hnu, hYa]
      have hB' : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2
          (Y.adjCLM (besselOp (ε - 2) (Z.actCLM u)))‖ ≤
          C₂ * (1 + CYadj) * opEnergy P u := by
        rw [mul_assoc]
        exact hB.trans (mul_le_mul_of_nonneg_left hsum_le hC₂0)
      have hXu : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 ((X k).actCLM u)‖ ≤
          CX * opEnergy P u := hCX k u
      exact hb.trans (mul_le_mul_sq hB' hXu (norm_nonneg _) (by positivity) hR0)
    dsimp only [K]
    linarith only [ht1, ht2]
  have hK0 : 0 ≤ K := by positivity
  have hrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hK0, Real.sqrt_sq (opEnergy_nonneg _ _)] at hrt
  exact hrt

/-! ### Kohn's Lemma 2: energy control of `X_k (Y u)` at order `ε / 2 - 1` -/

/-- **Kohn's Lemma 2**: if `Y` is subelliptic of order `ε`, then `X_k (Y u)` is uniformly bounded
in `H^{ε / 2 - 1}` by `opEnergy P u`. -/
theorem exists_norm_actCLM_comp_kohnSubelliptic_le {κ : Type*} [Fintype κ]
    {X : κ → SchwartzVecField n} {X₀ : SchwartzVecField n}
    {c : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)} {Y : SchwartzVecField n} {ε : ℝ}
    (hY : KohnSubelliptic (sumOfSquaresOp X X₀ c) Y ε) :
    ∃ C, 0 ≤ C ∧ ∀ k : κ, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (ε / 2 - 1) 2 ((X k).actCLM (Y.actCLM u))‖ ≤
        C * opEnergy (sumOfSquaresOp X X₀ c) u := by
  let P := sumOfSquaresOp X X₀ c
  have ⟨hε0, hε1, CY, hCY0, hCY⟩ := hY
  obtain ⟨CX, hCX0, hCX⟩ := exists_norm_actCLM_le_opEnergy X X₀ c
  choose CcommX hCcommX0 hCcommX using fun k : κ ↦
    exists_norm_comm_adjCLM_besselOp_le (X k) (ε - 2) (-1)
  choose Cbr hCbr0 hCbr using fun k : κ ↦
    (kohnSubelliptic_lieBracket_diffusion hY k).2.2
  choose Cbr0 hCbr0_0 hCbr0_bd using fun k : κ ↦
    ((X k).lieBracket Y).exists_norm_actCLM_le 0
  choose CadjY hCadjY0 hCadjY using fun k : κ ↦
    exists_norm_comm_adjCLM_actCLM_le (X k) Y 0
  obtain ⟨Cc, hCc0, hCc⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (-1 : ℝ) (realToComplex c)
  obtain ⟨Ccomm0, hCcomm0_0, hCcomm0⟩ := exists_norm_comm_actCLM_besselOp_le X₀ (ε - 2) (-1)
  obtain ⟨Cdiv0, hCdiv0_0, hCdiv0⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (1 - ε) (realToComplex X₀.div)
  obtain ⟨CY0, hCY0_0, hCY0_bd⟩ := Y.exists_norm_actCLM_le 0
  obtain ⟨C0Y, hC0Y0, hC0Y⟩ := (X₀.lieBracket Y).exists_norm_actCLM_le 0
  obtain ⟨CYc, hCYc0, hCYc⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (-1 : ℝ) (realToComplex (Y.actReal c))
  let A : ℝ :=
    Cc * CY ^ 2 + (1 / 2) * (Ccomm0 + Cdiv0) * CY ^ 2 + CY0 * CY + C0Y * CY + CYc * CY +
      ∑ k : κ, (CcommX k * Cbr0 k * CY + CadjY k * CX * CY)
  let B : ℝ := ∑ k : κ, (CcommX k * CY + Cbr k)
  have hA0 : 0 ≤ A := by
    refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_
    · positivity
    · positivity
    · positivity
    · positivity
    · positivity
    · exact Finset.sum_nonneg fun k _ ↦
        add_nonneg (mul_nonneg (mul_nonneg (hCcommX0 k) (hCbr0_0 k)) hCY0)
          (mul_nonneg (mul_nonneg (hCadjY0 k) hCX0) hCY0)
  have hB0 : 0 ≤ B :=
    Finset.sum_nonneg fun k _ ↦ add_nonneg (mul_nonneg (hCcommX0 k) hCY0) (hCbr0 k)
  refine ⟨√(2 * A + B ^ 2), Real.sqrt_nonneg _, fun k₀ u ↦ ?_⟩
  let w := Y.actCLM u
  let S := besselOp (n := n) (ε - 2)
  let Q := ∑ k : κ,
    ‖SchwartzMap.toBesselPotentialSpaceCLM (ε / 2 - 1) 2 ((X k).actCLM w)‖ ^ 2
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  let Dk : κ → _ := fun k ↦ (X k).adjCLM ∘L S - S ∘L (X k).adjCLM
  let Ck : κ → _ := fun k ↦ (X k).adjCLM ∘L Y.actCLM - Y.actCLM ∘L (X k).adjCLM
  have hq_le : ∀ k : κ,
      ‖SchwartzMap.toBesselPotentialSpaceCLM (ε / 2 - 1) 2 ((X k).actCLM w)‖ ≤ √Q := by
    intro k
    have hle := Finset.single_le_sum (f := fun j : κ ↦
      ‖SchwartzMap.toBesselPotentialSpaceCLM (ε / 2 - 1) 2 ((X j).actCLM w)‖ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)
    have hrt := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq (norm_nonneg _)] at hrt
  have hQ_decomp : Q =
      (∑ k : κ, (∫ x, inner ℂ (Dk k ((X k).actCLM w) x) (w x)).re) +
      (∫ x, inner ℂ (S (P w) x) (w x)).re -
      (∫ x, inner ℂ (S (X₀.actCLM w) x) (w x)).re -
      (∫ x, inner ℂ
        (S (SchwartzMap.smulLeftCLM ℂ (realToComplex c : _ → ℂ) w) x) (w x)).re := by
    have hterm : ∀ k : κ,
        ‖SchwartzMap.toBesselPotentialSpaceCLM (ε / 2 - 1) 2 ((X k).actCLM w)‖ ^ 2 =
          (∫ x, inner ℂ (Dk k ((X k).actCLM w) x) (w x)).re +
          (∫ x, inner ℂ (S ((X k).adjCLM ((X k).actCLM w)) x) (w x)).re := fun k ↦ by
      have h2s : 2 * (ε / 2 - 1) = ε - 2 := by ring
      rw [← re_integral_inner_besselOp_self (ε / 2 - 1) ((X k).actCLM w), h2s,
        ← (X k).integral_inner_adjCLM]
      have hsp : (X k).adjCLM (S ((X k).actCLM w)) =
          Dk k ((X k).actCLM w) + S ((X k).adjCLM ((X k).actCLM w)) := by
        simp only [Dk, sub_apply, ContinuousLinearMap.comp_apply]; abel
      rw [hsp, re_integral_inner_add_left]
    have hsum_P : ∑ k : κ, (∫ x, inner ℂ (S ((X k).adjCLM ((X k).actCLM w)) x) (w x)).re =
        (∫ x, inner ℂ (S (P w) x) (w x)).re -
        (∫ x, inner ℂ (S (X₀.actCLM w) x) (w x)).re -
        (∫ x, inner ℂ
          (S (SchwartzMap.smulLeftCLM ℂ (realToComplex c : _ → ℂ) w) x) (w x)).re := by
      have hPw : S (P w) =
          (∑ k : κ, S ((X k).adjCLM ((X k).actCLM w))) + S (X₀.actCLM w) +
            S (SchwartzMap.smulLeftCLM ℂ (realToComplex c : _ → ℂ) w) := by
        rw [sumOfSquaresOp_apply, map_add, map_add, map_sum]
      have hre : (∫ x, inner ℂ (S (P w) x) (w x)).re =
          (∑ k : κ, (∫ x, inner ℂ (S ((X k).adjCLM ((X k).actCLM w)) x) (w x)).re) +
          (∫ x, inner ℂ (S (X₀.actCLM w) x) (w x)).re +
          (∫ x, inner ℂ
            (S (SchwartzMap.smulLeftCLM ℂ (realToComplex c : _ → ℂ) w) x) (w x)).re := by
        rw [hPw, re_integral_inner_add_left, re_integral_inner_add_left,
          re_integral_inner_sum_left]
      linarith
    calc Q = ∑ k : κ, ((∫ x, inner ℂ (Dk k ((X k).actCLM w) x) (w x)).re +
            (∫ x, inner ℂ (S ((X k).adjCLM ((X k).actCLM w)) x) (w x)).re) :=
          Finset.sum_congr rfl fun k _ ↦ hterm k
      _ = _ := by rw [Finset.sum_add_distrib, hsum_P]; ring
  have h1e : -1 - (ε - 2) = 1 - ε := by ring
  have hne : -(1 - ε) = ε - 1 := by ring
  have h1er : 1 - ε + (ε - 2) = -1 := by ring
  have hw_bd : ‖SchwartzMap.toBesselPotentialSpaceCLM (ε - 1) 2 w‖ ≤ CY * opEnergy P u :=
    hCY u
  have hw_m1 : ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 w‖ ≤ CY * opEnergy P u :=
    (norm_toBesselPotentialSpaceCLM_mono (by linarith) w).trans hw_bd
  have hR0 := opEnergy_nonneg P u
  have hterm1 : ∑ k : κ, (∫ x, inner ℂ (Dk k ((X k).actCLM w) x) (w x)).re ≤
      (∑ k : κ, CcommX k * CY) * √Q * opEnergy P u := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hb := re_integral_inner_le_sobolev (1 - ε) (Dk k ((X k).actCLM w)) w
    rw [hne] at hb
    have hc := hCcommX k ((X k).actCLM w); rw [h1e] at hc
    have hm := norm_toBesselPotentialSpaceCLM_mono (s₁ := -1) (s₂ := ε / 2 - 1) (by linarith)
      ((X k).actCLM w)
    have hc' := hc.trans (mul_le_mul_of_nonneg_left (hm.trans (hq_le k)) (hCcommX0 k))
    exact hb.trans (mul_le_mul_prod hc' hw_bd (norm_nonneg _) (hCcommX0 k) (Real.sqrt_nonneg Q))
  have hterm_c : -(∫ x, inner ℂ
      (S (SchwartzMap.smulLeftCLM ℂ (realToComplex c : _ → ℂ) w) x) (w x)).re ≤
      Cc * CY ^ 2 * opEnergy P u ^ 2 := by
    have hb := neg_re_integral_inner_le_sobolev (1 - ε)
      (S (SchwartzMap.smulLeftCLM ℂ (realToComplex c : _ → ℂ) w)) w
    rw [hne, norm_besselOp, h1er] at hb
    have hc : ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2
        (SchwartzMap.smulLeftCLM ℂ (realToComplex c : _ → ℂ) w)‖ ≤ Cc * CY * opEnergy P u := by
      rw [mul_assoc]; exact (hCc w).trans (mul_le_mul_of_nonneg_left hw_m1 hCc0)
    have hres := hb.trans (mul_le_mul_sq hc hw_bd (norm_nonneg _) (mul_nonneg hCc0 hCY0) hR0)
    linarith only [hres]
  have hterm_0 : -(∫ x, inner ℂ (S (X₀.actCLM w) x) (w x)).re ≤
      (1 / 2) * (Ccomm0 + Cdiv0) * CY ^ 2 * opEnergy P u ^ 2 := by
    have hskew := two_mul_re_integral_inner_besselOp_actCLM_self X₀ (ε - 2) w
    have hb1 : (∫ x, inner ℂ ((X₀.actCLM ∘L S - S ∘L X₀.actCLM) w x) (w x)).re ≤
        Ccomm0 * CY ^ 2 * opEnergy P u ^ 2 := by
      have hb := re_integral_inner_le_sobolev (1 - ε) ((X₀.actCLM ∘L S - S ∘L X₀.actCLM) w) w
      rw [hne] at hb
      have hc := hCcomm0 w; rw [h1e] at hc
      have h1' : ‖SchwartzMap.toBesselPotentialSpaceCLM (1 - ε) 2
          ((X₀.actCLM ∘L S - S ∘L X₀.actCLM) w)‖ ≤ Ccomm0 * CY * opEnergy P u := by
        rw [mul_assoc]; exact hc.trans (mul_le_mul_of_nonneg_left hw_m1 hCcomm0_0)
      have hres := hb.trans
        (mul_le_mul_sq h1' hw_bd (norm_nonneg _) (mul_nonneg hCcomm0_0 hCY0) hR0)
      linarith only [hres]
    have hb2 : (∫ x, inner ℂ
        (SchwartzMap.smulLeftCLM ℂ (realToComplex X₀.div : _ → ℂ) (S w) x) (w x)).re ≤
        Cdiv0 * CY ^ 2 * opEnergy P u ^ 2 := by
      have hb := re_integral_inner_le_sobolev (1 - ε)
        (SchwartzMap.smulLeftCLM ℂ (realToComplex X₀.div : _ → ℂ) (S w)) w
      rw [hne] at hb
      have hc := hCdiv0 (S w); rw [norm_besselOp, h1er] at hc
      have h2' : ‖SchwartzMap.toBesselPotentialSpaceCLM (1 - ε) 2
          (SchwartzMap.smulLeftCLM ℂ (realToComplex X₀.div : _ → ℂ) (S w))‖ ≤
          Cdiv0 * CY * opEnergy P u := by
        rw [mul_assoc]; exact hc.trans (mul_le_mul_of_nonneg_left hw_m1 hCdiv0_0)
      have hres := hb.trans (mul_le_mul_sq h2' hw_bd (norm_nonneg _) (mul_nonneg hCdiv0_0 hCY0) hR0)
      linarith only [hres]
    change _ ≤ _
    linarith only [hskew, hb1, hb2]
  have hterm_P : (∫ x, inner ℂ (S (P w) x) (w x)).re ≤
      (CY0 * CY + C0Y * CY + CYc * CY +
        ∑ k : κ, (CcommX k * Cbr0 k * CY + CadjY k * CX * CY)) * opEnergy P u ^ 2 +
      (∑ k : κ, Cbr k) * √Q * opEnergy P u := by
    have hPw_split : P w =
        Y.actCLM (P u) +
        (∑ k : κ, (X k).adjCLM (((X k).lieBracket Y).actCLM u)) +
        (∑ k : κ, Ck k ((X k).actCLM u)) +
        (X₀.lieBracket Y).actCLM u -
        SchwartzMap.smulLeftCLM ℂ (realToComplex (Y.actReal c) : _ → ℂ) u := by
      have hcomm_c : Y.actCLM (SchwartzMap.smulLeftCLM ℂ (realToComplex c : _ → ℂ) u) -
          SchwartzMap.smulLeftCLM ℂ (realToComplex c : _ → ℂ) (Y.actCLM u) =
          SchwartzMap.smulLeftCLM ℂ (realToComplex (Y.actReal c) : _ → ℂ) u := by
        simpa [sub_apply, ContinuousLinearMap.comp_apply] using
          congrArg (fun L : 𝓢(_, ℂ) →L[ℂ] 𝓢(_, ℂ) ↦ L u) (Y.comm_actCLM_smulLeftCLM c)
      have hcomm_0 : X₀.actCLM (Y.actCLM u) - Y.actCLM (X₀.actCLM u) =
          (X₀.lieBracket Y).actCLM u := by
        simpa [sub_apply, ContinuousLinearMap.comp_apply] using
          congrArg (fun L : 𝓢(_, ℂ) →L[ℂ] 𝓢(_, ℂ) ↦ L u) (X₀.comm_actCLM_actCLM Y)
      have hcomm_k : ∀ k : κ,
          (X k).adjCLM ((X k).actCLM (Y.actCLM u)) - Y.actCLM ((X k).adjCLM ((X k).actCLM u)) =
            (X k).adjCLM (((X k).lieBracket Y).actCLM u) + Ck k ((X k).actCLM u) := fun k ↦ by
        have h1 : (X k).actCLM (Y.actCLM u) - Y.actCLM ((X k).actCLM u) =
            ((X k).lieBracket Y).actCLM u := by
          simpa [sub_apply, ContinuousLinearMap.comp_apply] using
            congrArg (fun L : 𝓢(_, ℂ) →L[ℂ] 𝓢(_, ℂ) ↦ L u) ((X k).comm_actCLM_actCLM Y)
        rw [← h1]; simp only [Ck, sub_apply, ContinuousLinearMap.comp_apply, map_sub]; abel
      have hsum_comm : (∑ k : κ, (X k).adjCLM ((X k).actCLM (Y.actCLM u))) -
          Y.actCLM (∑ k : κ, (X k).adjCLM ((X k).actCLM u)) =
          (∑ k : κ, (X k).adjCLM (((X k).lieBracket Y).actCLM u)) +
          ∑ k : κ, Ck k ((X k).actCLM u) := by
        rw [map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ hcomm_k k
      have hP1 : P w = (∑ k : κ, (X k).adjCLM ((X k).actCLM (Y.actCLM u))) +
          X₀.actCLM (Y.actCLM u) +
          SchwartzMap.smulLeftCLM ℂ (realToComplex c : _ → ℂ) (Y.actCLM u) :=
        sumOfSquaresOp_apply X X₀ c (Y.actCLM u)
      have hP2 : Y.actCLM (P u) = Y.actCLM (∑ k : κ, (X k).adjCLM ((X k).actCLM u)) +
          Y.actCLM (X₀.actCLM u) +
          Y.actCLM (SchwartzMap.smulLeftCLM ℂ (realToComplex c : _ → ℂ) u) := by
        rw [sumOfSquaresOp_apply, map_add, map_add]
      rw [hP1, hP2, ← hcomm_c, ← hcomm_0, add_assoc (Y.actCLM _ + _ + _), ← hsum_comm]
      abel
    have hS_int_split : (∫ x, inner ℂ (S (P w) x) (w x)).re =
        (∫ x, inner ℂ (S (Y.actCLM (P u)) x) (w x)).re +
        (∑ k : κ, (∫ x, inner ℂ
          (S ((X k).adjCLM (((X k).lieBracket Y).actCLM u)) x) (w x)).re) +
        (∑ k : κ, (∫ x, inner ℂ (S (Ck k ((X k).actCLM u)) x) (w x)).re) +
        (∫ x, inner ℂ (S ((X₀.lieBracket Y).actCLM u) x) (w x)).re -
        (∫ x, inner ℂ (S (SchwartzMap.smulLeftCLM ℂ
          (realToComplex (Y.actReal c) : _ → ℂ) u) x) (w x)).re := by
      rw [hPw_split, map_sub, map_add, map_add, map_add, map_sum, map_sum,
        re_integral_inner_sub_left, re_integral_inner_add_left, re_integral_inner_add_left,
        re_integral_inner_add_left, re_integral_inner_sum_left, re_integral_inner_sum_left]
    rw [hS_int_split]
    have hP_YPu : (∫ x, inner ℂ (S (Y.actCLM (P u)) x) (w x)).re ≤
        CY0 * CY * opEnergy P u ^ 2 := by
      have hb := re_integral_inner_le_sobolev (1 - ε) (S (Y.actCLM (P u))) w
      rw [hne, norm_besselOp, h1er] at hb
      have h1 := hCY0_bd (P u); rw [zero_sub] at h1
      have h2 := h1.trans (mul_le_mul_of_nonneg_left (norm_op_le_opEnergy P u) hCY0_0)
      exact hb.trans (mul_le_mul_sq h2 hw_bd (norm_nonneg _) hCY0_0 hR0)
    have hP_0Y : (∫ x, inner ℂ (S ((X₀.lieBracket Y).actCLM u) x) (w x)).re ≤
        C0Y * CY * opEnergy P u ^ 2 := by
      have hb := re_integral_inner_le_sobolev (1 - ε) (S ((X₀.lieBracket Y).actCLM u)) w
      rw [hne, norm_besselOp, h1er] at hb
      have h1 := hC0Y u; rw [zero_sub] at h1
      have h2 := h1.trans (mul_le_mul_of_nonneg_left (norm_zero_le_opEnergy P u) hC0Y0)
      exact hb.trans (mul_le_mul_sq h2 hw_bd (norm_nonneg _) hC0Y0 hR0)
    have hP_Yc : -(∫ x, inner ℂ (S (SchwartzMap.smulLeftCLM ℂ
        (realToComplex (Y.actReal c) : _ → ℂ) u) x) (w x)).re ≤
        CYc * CY * opEnergy P u ^ 2 := by
      have hb := neg_re_integral_inner_le_sobolev (1 - ε)
        (S (SchwartzMap.smulLeftCLM ℂ (realToComplex (Y.actReal c) : _ → ℂ) u)) w
      rw [hne, norm_besselOp, h1er] at hb
      have h1 := (hCYc u).trans (mul_le_mul_of_nonneg_left
        ((norm_toBesselPotentialSpaceCLM_mono (by linarith) u).trans (norm_zero_le_opEnergy P u))
        hCYc0)
      exact hb.trans (mul_le_mul_sq h1 hw_bd (norm_nonneg _) hCYc0 hR0)
    have hP_k1 : ∀ k : κ,
        (∫ x, inner ℂ (S ((X k).adjCLM (((X k).lieBracket Y).actCLM u)) x) (w x)).re ≤
          CcommX k * Cbr0 k * CY * opEnergy P u ^ 2 + Cbr k * √Q * opEnergy P u := fun k ↦ by
      let v := ((X k).lieBracket Y).actCLM u
      have hsp : S ((X k).adjCLM v) = -(Dk k v) + (X k).adjCLM (S v) := by
        simp only [Dk, sub_apply, ContinuousLinearMap.comp_apply]; abel
      have hint_eq : (∫ x, inner ℂ (S ((X k).adjCLM v) x) (w x)).re =
          -(∫ x, inner ℂ (Dk k v x) (w x)).re +
          (∫ x, inner ℂ (S v x) ((X k).actCLM w x)).re := by
        rw [hsp, re_integral_inner_add_left, re_integral_inner_neg_left,
          (X k).integral_inner_adjCLM]
      rw [hint_eq]
      have ha : -(∫ x, inner ℂ (Dk k v x) (w x)).re ≤
          CcommX k * Cbr0 k * CY * opEnergy P u ^ 2 := by
        have hb := neg_re_integral_inner_le_sobolev (1 - ε) (Dk k v) w
        rw [hne] at hb
        have hc := hCcommX k v; rw [h1e] at hc
        have hv := hCbr0_bd k u; rw [zero_sub] at hv
        have hv' := hv.trans (mul_le_mul_of_nonneg_left (norm_zero_le_opEnergy P u) (hCbr0_0 k))
        have hc' : ‖SchwartzMap.toBesselPotentialSpaceCLM (1 - ε) 2 (Dk k v)‖ ≤
            CcommX k * Cbr0 k * opEnergy P u := by
          rw [mul_assoc]; exact hc.trans (mul_le_mul_of_nonneg_left hv' (hCcommX0 k))
        exact hb.trans (mul_le_mul_sq hc' hw_bd (norm_nonneg _)
          (mul_nonneg (hCcommX0 k) (hCbr0_0 k)) hR0)
      have hb_term : (∫ x, inner ℂ (S v x) ((X k).actCLM w x)).re ≤
          Cbr k * √Q * opEnergy P u := by
        have hb := re_integral_inner_le_sobolev (1 - ε / 2) (S v) ((X k).actCLM w)
        have hne2 : -(1 - ε / 2) = ε / 2 - 1 := by ring
        have hsr2 : 1 - ε / 2 + (ε - 2) = ε / 2 - 1 := by ring
        rw [hne2, norm_besselOp, hsr2] at hb
        have hv : ‖SchwartzMap.toBesselPotentialSpaceCLM (ε / 2 - 1) 2 v‖ ≤
            Cbr k * opEnergy P u := hCbr k u
        exact (hb.trans (mul_le_mul hv (hq_le k) (norm_nonneg _)
          (mul_nonneg (hCbr0 k) hR0))).trans_eq (by ring)
      linarith only [ha, hb_term]
    have hP_k2 : ∀ k : κ,
        (∫ x, inner ℂ (S (Ck k ((X k).actCLM u)) x) (w x)).re ≤
          CadjY k * CX * CY * opEnergy P u ^ 2 := fun k ↦ by
      have hb := re_integral_inner_le_sobolev (1 - ε) (S (Ck k ((X k).actCLM u))) w
      rw [hne, norm_besselOp, h1er] at hb
      have h1 := hCadjY k ((X k).actCLM u); rw [zero_sub] at h1
      have h2 : ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 (Ck k ((X k).actCLM u))‖ ≤
          CadjY k * CX * opEnergy P u := by
        rw [mul_assoc]; exact h1.trans (mul_le_mul_of_nonneg_left (hCX k u) (hCadjY0 k))
      exact hb.trans (mul_le_mul_sq h2 hw_bd (norm_nonneg _) (mul_nonneg (hCadjY0 k) hCX0) hR0)
    have hsum1 : ∑ k : κ, (∫ x, inner ℂ (S ((X k).adjCLM (((X k).lieBracket Y).actCLM u)) x)
        (w x)).re ≤
        (∑ k : κ, CcommX k * Cbr0 k * CY) * opEnergy P u ^ 2 +
        (∑ k : κ, Cbr k) * √Q * opEnergy P u := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ hP_k1 k
    have hsum2 : ∑ k : κ, (∫ x, inner ℂ (S (Ck k ((X k).actCLM u)) x) (w x)).re ≤
        (∑ k : κ, CadjY k * CX * CY) * opEnergy P u ^ 2 := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k _ ↦ hP_k2 k
    have hsum_comb : (∑ k : κ, (CcommX k * Cbr0 k * CY + CadjY k * CX * CY)) =
        (∑ k : κ, CcommX k * Cbr0 k * CY) + ∑ k : κ, CadjY k * CX * CY :=
      Finset.sum_add_distrib
    rw [hsum_comb]
    linarith only [hP_YPu, hP_0Y, hP_Yc, hsum1, hsum2]
  have hquad : (√Q) ^ 2 ≤ A * opEnergy P u ^ 2 + B * √Q * opEnergy P u := by
    have hB_split : B = (∑ k : κ, CcommX k * CY) + ∑ k : κ, Cbr k := Finset.sum_add_distrib
    rw [Real.sq_sqrt hQ0, hB_split]; dsimp only [A]
    linarith only [hQ_decomp, hterm1, hterm_c, hterm_0, hterm_P]
  exact (hq_le k₀).trans (real_quad_le (Real.sqrt_nonneg Q) hR0 hA0 hquad)

/-! ### Kohn's Lemma 3: brackets with the drift field quarter the subelliptic gain -/

private lemma kohn_lemma3_J1 {κ : Type*} [Fintype κ]
    {X : κ → SchwartzVecField n} {X₀ : SchwartzVecField n}
    {c : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)} {Y : SchwartzVecField n} {ε : ℝ}
    (hY : KohnSubelliptic (sumOfSquaresOp X X₀ c) Y ε) :
    ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      (∫ x, inner ℂ (besselOp (ε / 2 - 2) ((X₀.lieBracket Y).actCLM u) x)
        (X₀.actCLM (Y.actCLM u) x)).re ≤ C * opEnergy (sumOfSquaresOp X X₀ c) u ^ 2 := by
  let P := sumOfSquaresOp X X₀ c
  let Z := X₀.lieBracket Y
  let S := besselOp (n := n) (ε / 2 - 2)
  have ⟨hε0, hε1, CY, hCY0, hCY⟩ := hY
  obtain ⟨CX, hCX0, hCX⟩ := exists_norm_actCLM_le_opEnergy X X₀ c
  obtain ⟨CL2, hCL20, hCL2⟩ := exists_norm_actCLM_comp_kohnSubelliptic_le hY
  obtain ⟨Ccomm0, hCcomm0_0, hCcomm0⟩ :=
    exists_norm_comm_adjCLM_besselOp_le X₀ (ε / 2 - 2) (-1 - ε / 2)
  obtain ⟨CZ0, hCZ0_0, hCZ0⟩ := Z.exists_norm_actCLM_le 0
  obtain ⟨C0Z, hC0Z0, hC0Z⟩ := exists_norm_comm_adjCLM_actCLM_le X₀ Z 0
  obtain ⟨Cc0, hCc0_0, hCc0⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (0 : ℝ) (realToComplex (c - X₀.div))
  choose CkZ hCkZ0 hCkZ using fun k : κ ↦ exists_norm_comm_adjCLM_actCLM_le (X k) Z 0
  choose Ccommk hCcommk0 hCcommk using fun k : κ ↦
    exists_norm_comm_adjCLM_besselOp_le (X k) (ε / 2 - 2) (-1 - ε / 2)
  let K : ℝ :=
    (Ccomm0 * CZ0 + C0Z + CZ0 + CZ0 * Cc0) * CY +
      ∑ k : κ, ((CkZ k * CX + Ccommk k * CZ0 * CX) * CY + CZ0 * CX * CL2)
  have hK0 : 0 ≤ K := by
    refine add_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ ?_)
    have := hCkZ0 k; have := hCcommk0 k; positivity
  refine ⟨K, hK0, fun u ↦ ?_⟩
  have hR0 := opEnergy_nonneg P u
  have hne : -(1 - ε) = ε - 1 := by ring
  have h1er : 1 - ε + (ε / 2 - 2) = -1 - ε / 2 := by ring
  have hsr_comm : -1 - ε / 2 - (ε / 2 - 2) = 1 - ε := by ring
  have hsr_le : -1 - ε / 2 ≤ -1 := by linarith
  let D0 := X₀.adjCLM ∘L S - S ∘L X₀.adjCLM
  let C0 := X₀.adjCLM ∘L Z.actCLM - Z.actCLM ∘L X₀.adjCLM
  let Dk : κ → _ := fun k ↦ (X k).adjCLM ∘L S - S ∘L (X k).adjCLM
  let Ck : κ → _ := fun k ↦ (X k).adjCLM ∘L Z.actCLM - Z.actCLM ∘L (X k).adjCLM
  have hX0adj : X₀.adjCLM u =
      -P u + (∑ k : κ, (X k).adjCLM ((X k).actCLM u)) +
        SchwartzMap.smulLeftCLM ℂ (realToComplex (c - X₀.div) : _ → ℂ) u := by
    ext x
    simp only [P, sumOfSquaresOp_apply, X₀.adjCLM_apply, realToComplex_sub,
      add_apply, sub_apply, neg_apply]
    rw [SchwartzMap.smulLeftCLM_apply_apply
        (realToComplex c - realToComplex X₀.div).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (realToComplex c).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (realToComplex X₀.div).hasTemperateGrowth]
    simp only [sub_apply, smul_eq_mul]; ring
  have hmain_split : X₀.adjCLM (S (Z.actCLM u)) =
      D0 (Z.actCLM u) + S (C0 u) - S (Z.actCLM (P u)) +
      S (Z.actCLM (SchwartzMap.smulLeftCLM ℂ (realToComplex (c - X₀.div) : _ → ℂ) u)) +
      ∑ k : κ, S (Z.actCLM ((X k).adjCLM ((X k).actCLM u))) := by
    have h1 : X₀.adjCLM (S (Z.actCLM u)) =
        D0 (Z.actCLM u) + S (C0 u) + S (Z.actCLM (X₀.adjCLM u)) := by
      simp only [D0, C0, sub_apply, ContinuousLinearMap.comp_apply, map_sub]; abel
    rw [h1, hX0adj]; simp only [map_add, map_neg, map_sum]; abel
  have hint_eq : (∫ x, inner ℂ (S (Z.actCLM u) x) (X₀.actCLM (Y.actCLM u) x)).re =
      (∫ x, inner ℂ (D0 (Z.actCLM u) x) (Y.actCLM u x)).re +
      (∫ x, inner ℂ (S (C0 u) x) (Y.actCLM u x)).re -
      (∫ x, inner ℂ (S (Z.actCLM (P u)) x) (Y.actCLM u x)).re +
      (∫ x, inner ℂ (S (Z.actCLM (SchwartzMap.smulLeftCLM ℂ
        (realToComplex (c - X₀.div) : _ → ℂ) u)) x) (Y.actCLM u x)).re +
      ∑ k : κ, (∫ x, inner ℂ (S (Z.actCLM ((X k).adjCLM ((X k).actCLM u))) x)
        (Y.actCLM u x)).re := by
    rw [← X₀.integral_inner_adjCLM, hmain_split, re_integral_inner_add_left,
      re_integral_inner_add_left, re_integral_inner_sub_left, re_integral_inner_add_left,
      re_integral_inner_sum_left]
  rw [hint_eq]
  have hYu : ‖SchwartzMap.toBesselPotentialSpaceCLM (ε - 1) 2 (Y.actCLM u)‖ ≤
      CY * opEnergy P u := hCY u
  have hb1 : (∫ x, inner ℂ (D0 (Z.actCLM u) x) (Y.actCLM u x)).re ≤
      Ccomm0 * CZ0 * CY * opEnergy P u ^ 2 := by
    have hb := re_integral_inner_le_sobolev (1 - ε) (D0 (Z.actCLM u)) (Y.actCLM u)
    rw [hne] at hb
    have h1 := hCcomm0 (Z.actCLM u); rw [hsr_comm] at h1
    have hz := hCZ0 u; rw [zero_sub] at hz
    have h2 := (norm_toBesselPotentialSpaceCLM_mono hsr_le (Z.actCLM u)).trans hz
    have h3 : ‖SchwartzMap.toBesselPotentialSpaceCLM (1 - ε) 2 (D0 (Z.actCLM u))‖ ≤
        Ccomm0 * CZ0 * opEnergy P u := by
      rw [mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_left
        (h2.trans (mul_le_mul_of_nonneg_left (norm_zero_le_opEnergy P u) hCZ0_0)) hCcomm0_0)
    exact hb.trans (mul_le_mul_sq h3 hYu (norm_nonneg _) (mul_nonneg hCcomm0_0 hCZ0_0) hR0)
  have hb2 : (∫ x, inner ℂ (S (C0 u) x) (Y.actCLM u x)).re ≤ C0Z * CY * opEnergy P u ^ 2 := by
    have hb := re_integral_inner_le_sobolev (1 - ε) (S (C0 u)) (Y.actCLM u)
    rw [hne, norm_besselOp, h1er] at hb
    have hc := hC0Z u; rw [zero_sub] at hc
    have h2 := ((norm_toBesselPotentialSpaceCLM_mono hsr_le _).trans hc).trans
      (mul_le_mul_of_nonneg_left (norm_zero_le_opEnergy P u) hC0Z0)
    exact hb.trans (mul_le_mul_sq h2 hYu (norm_nonneg _) hC0Z0 hR0)
  have hb3 : -(∫ x, inner ℂ (S (Z.actCLM (P u)) x) (Y.actCLM u x)).re ≤
      CZ0 * CY * opEnergy P u ^ 2 := by
    have hb := neg_re_integral_inner_le_sobolev (1 - ε) (S (Z.actCLM (P u))) (Y.actCLM u)
    rw [hne, norm_besselOp, h1er] at hb
    have hz := hCZ0 (P u); rw [zero_sub] at hz
    have h2 := ((norm_toBesselPotentialSpaceCLM_mono hsr_le _).trans hz).trans
      (mul_le_mul_of_nonneg_left (norm_op_le_opEnergy P u) hCZ0_0)
    exact hb.trans (mul_le_mul_sq h2 hYu (norm_nonneg _) hCZ0_0 hR0)
  have hb4 : (∫ x, inner ℂ (S (Z.actCLM (SchwartzMap.smulLeftCLM ℂ
      (realToComplex (c - X₀.div) : _ → ℂ) u)) x) (Y.actCLM u x)).re ≤
      CZ0 * Cc0 * CY * opEnergy P u ^ 2 := by
    have hb := re_integral_inner_le_sobolev (1 - ε)
      (S (Z.actCLM (SchwartzMap.smulLeftCLM ℂ (realToComplex (c - X₀.div) : _ → ℂ) u)))
      (Y.actCLM u)
    rw [hne, norm_besselOp, h1er] at hb
    have hz := hCZ0 (SchwartzMap.smulLeftCLM ℂ (realToComplex (c - X₀.div) : _ → ℂ) u)
    rw [zero_sub] at hz
    have h2 : ‖SchwartzMap.toBesselPotentialSpaceCLM (-1 - ε / 2) 2
        (Z.actCLM (SchwartzMap.smulLeftCLM ℂ (realToComplex (c - X₀.div) : _ → ℂ) u))‖ ≤
        CZ0 * Cc0 * opEnergy P u := by
      rw [mul_assoc]
      exact ((norm_toBesselPotentialSpaceCLM_mono hsr_le _).trans hz).trans
        (mul_le_mul_of_nonneg_left
          ((hCc0 u).trans (mul_le_mul_of_nonneg_left (norm_zero_le_opEnergy P u) hCc0_0)) hCZ0_0)
    exact hb.trans (mul_le_mul_sq h2 hYu (norm_nonneg _) (mul_nonneg hCZ0_0 hCc0_0) hR0)
  have hbk : ∀ k : κ,
      (∫ x, inner ℂ (S (Z.actCLM ((X k).adjCLM ((X k).actCLM u))) x) (Y.actCLM u x)).re ≤
        ((CkZ k * CX + Ccommk k * CZ0 * CX) * CY + CZ0 * CX * CL2) * opEnergy P u ^ 2 := fun k ↦ by
    let v := (X k).actCLM u
    have hv_bd : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 v‖ ≤ CX * opEnergy P u := hCX k u
    have hsp : S (Z.actCLM ((X k).adjCLM v)) =
        -S (Ck k v) - Dk k (Z.actCLM v) + (X k).adjCLM (S (Z.actCLM v)) := by
      simp only [Ck, Dk, sub_apply, ContinuousLinearMap.comp_apply, map_sub]; abel
    have hsplit_re : (∫ x, inner ℂ (S (Z.actCLM ((X k).adjCLM v)) x) (Y.actCLM u x)).re =
        -(∫ x, inner ℂ (S (Ck k v) x) (Y.actCLM u x)).re -
        (∫ x, inner ℂ (Dk k (Z.actCLM v) x) (Y.actCLM u x)).re +
        (∫ x, inner ℂ (S (Z.actCLM v) x) ((X k).actCLM (Y.actCLM u) x)).re := by
      rw [hsp, re_integral_inner_add_left, re_integral_inner_sub_left,
        re_integral_inner_neg_left, (X k).integral_inner_adjCLM]
    rw [hsplit_re]
    have hka : -(∫ x, inner ℂ (S (Ck k v) x) (Y.actCLM u x)).re ≤
        CkZ k * CX * CY * opEnergy P u ^ 2 := by
      have hb := neg_re_integral_inner_le_sobolev (1 - ε) (S (Ck k v)) (Y.actCLM u)
      rw [hne, norm_besselOp, h1er] at hb
      have hc := hCkZ k v; rw [zero_sub] at hc
      have h2 : ‖SchwartzMap.toBesselPotentialSpaceCLM (-1 - ε / 2) 2 (Ck k v)‖ ≤
          CkZ k * CX * opEnergy P u := by
        rw [mul_assoc]
        exact ((norm_toBesselPotentialSpaceCLM_mono hsr_le _).trans hc).trans
          (mul_le_mul_of_nonneg_left hv_bd (hCkZ0 k))
      exact hb.trans (mul_le_mul_sq h2 hYu (norm_nonneg _) (mul_nonneg (hCkZ0 k) hCX0) hR0)
    have hkb : -(∫ x, inner ℂ (Dk k (Z.actCLM v) x) (Y.actCLM u x)).re ≤
        Ccommk k * CZ0 * CX * CY * opEnergy P u ^ 2 := by
      have hb := neg_re_integral_inner_le_sobolev (1 - ε) (Dk k (Z.actCLM v)) (Y.actCLM u)
      rw [hne] at hb
      have h1 := hCcommk k (Z.actCLM v); rw [hsr_comm] at h1
      have hz := hCZ0 v; rw [zero_sub] at hz
      have h3 : ‖SchwartzMap.toBesselPotentialSpaceCLM (1 - ε) 2 (Dk k (Z.actCLM v))‖ ≤
          Ccommk k * CZ0 * CX * opEnergy P u := by
        rw [mul_assoc, mul_assoc]
        exact h1.trans (mul_le_mul_of_nonneg_left
          (((norm_toBesselPotentialSpaceCLM_mono hsr_le _).trans hz).trans
            (mul_le_mul_of_nonneg_left hv_bd hCZ0_0)) (hCcommk0 k))
      exact hb.trans (mul_le_mul_sq h3 hYu (norm_nonneg _)
        (mul_nonneg (mul_nonneg (hCcommk0 k) hCZ0_0) hCX0) hR0)
    have hkc : (∫ x, inner ℂ (S (Z.actCLM v) x) ((X k).actCLM (Y.actCLM u) x)).re ≤
        CZ0 * CX * CL2 * opEnergy P u ^ 2 := by
      have hb := re_integral_inner_le_sobolev (1 - ε / 2) (S (Z.actCLM v))
        ((X k).actCLM (Y.actCLM u))
      have hne2 : -(1 - ε / 2) = ε / 2 - 1 := by ring
      have hsr2 : 1 - ε / 2 + (ε / 2 - 2) = -1 := by ring
      rw [hne2, norm_besselOp, hsr2] at hb
      have hz := hCZ0 v; rw [zero_sub] at hz
      have h1 : ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 (Z.actCLM v)‖ ≤
          CZ0 * CX * opEnergy P u := by
        rw [mul_assoc]; exact hz.trans (mul_le_mul_of_nonneg_left hv_bd hCZ0_0)
      have h2 : ‖SchwartzMap.toBesselPotentialSpaceCLM (ε / 2 - 1) 2
          ((X k).actCLM (Y.actCLM u))‖ ≤ CL2 * opEnergy P u := hCL2 k u
      exact hb.trans (mul_le_mul_sq h1 h2 (norm_nonneg _) (mul_nonneg hCZ0_0 hCX0) hR0)
    linarith only [hka, hkb, hkc]
  have hsum_k : ∑ k : κ, (∫ x, inner ℂ (S (Z.actCLM ((X k).adjCLM ((X k).actCLM u))) x)
      (Y.actCLM u x)).re ≤
      (∑ k : κ, ((CkZ k * CX + Ccommk k * CZ0 * CX) * CY + CZ0 * CX * CL2)) *
        opEnergy P u ^ 2 := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k _ ↦ hbk k
  change _ ≤ K * opEnergy P u ^ 2
  dsimp only [K]
  linarith only [hb1, hb2, hb3, hb4, hsum_k]

private lemma kohn_lemma3_J2 {κ : Type*} [Fintype κ]
    {X : κ → SchwartzVecField n} {X₀ : SchwartzVecField n}
    {c : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)} {Y : SchwartzVecField n} {ε : ℝ}
    (hY : KohnSubelliptic (sumOfSquaresOp X X₀ c) Y ε) :
    ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      -(∫ x, inner ℂ (besselOp (ε / 2 - 2) ((X₀.lieBracket Y).actCLM u) x)
        (Y.actCLM (X₀.actCLM u) x)).re ≤ C * opEnergy (sumOfSquaresOp X X₀ c) u ^ 2 := by
  let P := sumOfSquaresOp X X₀ c
  let Z := X₀.lieBracket Y
  let S := besselOp (n := n) (ε / 2 - 2)
  have ⟨hε0, hε1, CY, hCY0, hCY⟩ := hY
  obtain ⟨CYadj, hCYadj0, hCYadj⟩ := exists_norm_adjCLM_le_of_kohnSubelliptic hY
  obtain ⟨CX, hCX0, hCX⟩ := exists_norm_actCLM_le_opEnergy X X₀ c
  obtain ⟨CL2, hCL20, hCL2⟩ := exists_norm_actCLM_comp_kohnSubelliptic_le hY
  obtain ⟨CYZ, hCYZ0, hCYZ⟩ :=
    exists_norm_adjCLM_besselOp_actCLM_le Y Z (ε / 2 - 2) 0 (by linarith)
  obtain ⟨Cc, hCc0, hCc⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (0 : ℝ) (realToComplex c)
  obtain ⟨CZ0, hCZ0_0, hCZ0⟩ := Z.exists_norm_actCLM_le 0
  obtain ⟨CcommY, hCcommY0, hCcommY⟩ :=
    exists_norm_comm_adjCLM_besselOp_le Y (ε / 2 - 2) (ε / 2 - 2)
  obtain ⟨Cg, hCg0, hCg⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (ε / 2 - 1)
      (realToComplex (Z.actReal Y.div))
  obtain ⟨CdivY, hCdivY0, hCdivY⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (ε / 2 - 1) (realToComplex Y.div)
  choose Cdbl hCdbl0 hCdbl using fun k : κ ↦
    exists_norm_doubleComm_adjCLM_actCLM_besselOp_le Y (X k) (ε / 2 - 2) (ε / 2 - 2)
  choose CkZ0 hCkZ0_0 hCkZ0 using fun k : κ ↦ ((X k).lieBracket Z).exists_norm_actCLM_le 0
  choose CkW hCkW0 hCkW using fun k : κ ↦
    exists_norm_actCLM_besselOp_actCLM_le (X k) (Y.lieBracket Z) (ε / 2 - 2) 0
  choose Ck1 hCk1_0 hCk1 using fun k : κ ↦ (X k).exists_norm_actCLM_le 1
  choose CkS_Z hCkS_Z0 hCkS_Z using fun k : κ ↦
    exists_norm_actCLM_besselOp_actCLM_le (X k) Z (ε / 2 - 2) 0
  choose CkdivY hCkdivY0 hCkdivY using fun k : κ ↦
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (ε / 2 - 1)
      (realToComplex ((X k).actReal Y.div))
  let M_base := CYZ * (1 + CYadj)
  have hMb0 : 0 ≤ M_base := by positivity
  let Mk : κ → ℝ := fun k ↦
    Cdbl k * CZ0 + CcommY * CkZ0 k + CcommY * CZ0 * CX +
      CkW k * (1 + CX) + Ck1 k * Cg +
      CkS_Z k * (CYadj + CL2 + CkdivY k + CdivY * CX)
  have hMk0 : ∀ k : κ, 0 ≤ Mk k := fun k ↦ by
    have := hCdbl0 k; have := hCkZ0_0 k; have := hCkW0 k
    have := hCk1_0 k; have := hCkS_Z0 k; have := hCkdivY0 k
    dsimp only [Mk]; positivity
  let K : ℝ := M_base * (1 + Cc) + ∑ k : κ, Mk k * CX
  have hK0 : 0 ≤ K := add_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hMk0 k) hCX0)
  refine ⟨K, hK0, fun u ↦ ?_⟩
  have hR0 := opEnergy_nonneg P u
  have hbase : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (Y.adjCLM (S (Z.actCLM u)))‖ ≤
      M_base * opEnergy P u := by
    have h1 := hCYZ u; rw [show 0 + (ε / 2 - 2) + 1 = ε / 2 - 1 by ring] at h1
    have h2 : ‖SchwartzMap.toBesselPotentialSpaceCLM (ε / 2 - 1) 2 (Y.adjCLM u)‖ ≤
        CYadj * opEnergy P u :=
      (norm_toBesselPotentialSpaceCLM_mono (by linarith) _).trans (hCYadj u)
    have hsum : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖ +
        ‖SchwartzMap.toBesselPotentialSpaceCLM (ε / 2 - 1) 2 (Y.adjCLM u)‖ ≤
        (1 + CYadj) * opEnergy P u := by
      have hnu := norm_zero_le_opEnergy P u; linarith only [hnu, h2]
    dsimp only [M_base]; rw [mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left hsum hCYZ0)
  have hX0u : X₀.actCLM u =
      P u - (∑ k : κ, (X k).adjCLM ((X k).actCLM u)) -
        SchwartzMap.smulLeftCLM ℂ (realToComplex c : _ → ℂ) u := by
    rw [sumOfSquaresOp_apply]; abel
  have hint_eq : -(∫ x, inner ℂ (S (Z.actCLM u) x) (Y.actCLM (X₀.actCLM u) x)).re =
      -(∫ x, inner ℂ (Y.adjCLM (S (Z.actCLM u)) x) (P u x)).re +
      (∑ k : κ, (∫ x, inner ℂ ((X k).actCLM (Y.adjCLM (S (Z.actCLM u))) x)
        ((X k).actCLM u x)).re) +
      (∫ x, inner ℂ (Y.adjCLM (S (Z.actCLM u)) x)
        (SchwartzMap.smulLeftCLM ℂ (realToComplex c : _ → ℂ) u x)).re := by
    rw [← Y.integral_inner_adjCLM, hX0u, re_integral_inner_sub_right,
      re_integral_inner_sub_right, re_integral_inner_sum_right]
    have hIBP : ∀ k : κ,
        (∫ x, inner ℂ (Y.adjCLM (S (Z.actCLM u)) x) ((X k).adjCLM ((X k).actCLM u) x)).re =
          (∫ x, inner ℂ ((X k).actCLM (Y.adjCLM (S (Z.actCLM u))) x) ((X k).actCLM u x)).re :=
      fun k ↦ congrArg Complex.re ((X k).integral_inner_actCLM _ _).symm
    simp_rw [hIBP]; ring
  rw [hint_eq]
  have hP_bd : -(∫ x, inner ℂ (Y.adjCLM (S (Z.actCLM u)) x) (P u x)).re ≤
      M_base * opEnergy P u ^ 2 := by
    have hb := neg_re_integral_inner_le_sobolev 0 (Y.adjCLM (S (Z.actCLM u))) (P u)
    rw [neg_zero] at hb
    exact (hb.trans (mul_le_mul hbase (norm_op_le_opEnergy P u) (norm_nonneg _)
      (mul_nonneg hMb0 hR0))).trans_eq (by ring)
  have hc_bd : (∫ x, inner ℂ (Y.adjCLM (S (Z.actCLM u)) x)
      (SchwartzMap.smulLeftCLM ℂ (realToComplex c : _ → ℂ) u x)).re ≤
      M_base * Cc * opEnergy P u ^ 2 := by
    have hb := re_integral_inner_le_sobolev 0 (Y.adjCLM (S (Z.actCLM u)))
      (SchwartzMap.smulLeftCLM ℂ (realToComplex c : _ → ℂ) u)
    rw [neg_zero] at hb
    have hcu := (hCc u).trans (mul_le_mul_of_nonneg_left (norm_zero_le_opEnergy P u) hCc0)
    exact hb.trans (mul_le_mul_sq hbase hcu (norm_nonneg _) hMb0 hR0)
  have hk_norm : ∀ k : κ,
      ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 ((X k).actCLM (Y.adjCLM (S (Z.actCLM u))))‖ ≤
        Mk k * opEnergy P u := fun k ↦ by
    let DY := Y.adjCLM ∘L S - S ∘L Y.adjCLM
    have h3way : Y.adjCLM (S (Z.actCLM u)) =
        DY (Z.actCLM u) +
        (-S ((Y.lieBracket Z).actCLM u) +
          S (SchwartzMap.smulLeftCLM ℂ (realToComplex (Z.actReal Y.div) : _ → ℂ) u)) +
        S (Z.actCLM (Y.adjCLM u)) := by
      have h1 : Y.adjCLM (S (Z.actCLM u)) =
          DY (Z.actCLM u) + S ((Y.adjCLM ∘L Z.actCLM - Z.actCLM ∘L Y.adjCLM) u) +
          S (Z.actCLM (Y.adjCLM u)) := by
        simp only [DY, sub_apply, ContinuousLinearMap.comp_apply, map_sub]; abel
      rw [h1, Y.comm_adjCLM_actCLM Z]
      simp only [add_apply, neg_apply, map_add, map_neg]
    have hsub : ε / 2 - 2 - (ε / 2 - 2) = 0 := sub_self _
    have hle1 : ε / 2 - 2 ≤ -1 := by linarith
    have hp1 : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2
        ((X k).actCLM (DY (Z.actCLM u)))‖ ≤
        (Cdbl k * CZ0 + CcommY * CkZ0 k + CcommY * CZ0 * CX) * opEnergy P u := by
      have hsp : (X k).actCLM (DY (Z.actCLM u)) =
          -((DY ∘L (X k).actCLM - (X k).actCLM ∘L DY) (Z.actCLM u)) +
          DY (((X k).lieBracket Z).actCLM u) + DY (Z.actCLM ((X k).actCLM u)) := by
        have hbr : (X k).actCLM (Z.actCLM u) =
            ((X k).lieBracket Z).actCLM u + Z.actCLM ((X k).actCLM u) := by
          have := congrArg (fun L : 𝓢(_, ℂ) →L[ℂ] 𝓢(_, ℂ) ↦ L u) ((X k).comm_actCLM_actCLM Z)
          simp only [sub_apply, ContinuousLinearMap.comp_apply] at this; rw [← this]; abel
        rw [add_assoc (-(_)), ← map_add DY, ← hbr]
        simp only [sub_apply, ContinuousLinearMap.comp_apply]; abel
      rw [hsp, map_add, map_add, map_neg]
      refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      rw [norm_neg]
      have ha : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2
          ((DY ∘L (X k).actCLM - (X k).actCLM ∘L DY) (Z.actCLM u))‖ ≤
          Cdbl k * CZ0 * opEnergy P u := by
        have h1 := hCdbl k (Z.actCLM u); rw [hsub] at h1
        have hz := hCZ0 u; rw [zero_sub] at hz
        have h2 := (norm_toBesselPotentialSpaceCLM_mono hle1 (Z.actCLM u)).trans hz
        rw [mul_assoc]
        exact h1.trans (mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_left (norm_zero_le_opEnergy P u) hCZ0_0)) (hCdbl0 k))
      have hb : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2
          (DY (((X k).lieBracket Z).actCLM u))‖ ≤ CcommY * CkZ0 k * opEnergy P u := by
        have h1 := hCcommY (((X k).lieBracket Z).actCLM u); rw [hsub] at h1
        have hz := hCkZ0 k u; rw [zero_sub] at hz
        have h2 := (norm_toBesselPotentialSpaceCLM_mono hle1 _).trans hz
        rw [mul_assoc]
        exact h1.trans (mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_left (norm_zero_le_opEnergy P u) (hCkZ0_0 k))) hCcommY0)
      have hc : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2
          (DY (Z.actCLM ((X k).actCLM u)))‖ ≤ CcommY * CZ0 * CX * opEnergy P u := by
        have h1 := hCcommY (Z.actCLM ((X k).actCLM u)); rw [hsub] at h1
        have hz := hCZ0 ((X k).actCLM u); rw [zero_sub] at hz
        have h2 := (norm_toBesselPotentialSpaceCLM_mono hle1 _).trans hz
        rw [mul_assoc, mul_assoc]
        exact h1.trans (mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_left (hCX k u) hCZ0_0)) hCcommY0)
      linarith only [ha, hb, hc]
    have hp2 : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2
        ((X k).actCLM (-S ((Y.lieBracket Z).actCLM u) +
          S (SchwartzMap.smulLeftCLM ℂ (realToComplex (Z.actReal Y.div) : _ → ℂ) u)))‖ ≤
        (CkW k * (1 + CX) + Ck1 k * Cg) * opEnergy P u := by
      rw [map_add, map_neg, map_add, map_neg]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, add_mul]
      refine add_le_add ?_ ?_
      · have h1 := hCkW k u; rw [show 0 + (ε / 2 - 2) + 1 = ε / 2 - 1 by ring] at h1
        have h2 : ‖SchwartzMap.toBesselPotentialSpaceCLM (ε / 2 - 1) 2 ((X k).actCLM u)‖ ≤
            CX * opEnergy P u :=
          (norm_toBesselPotentialSpaceCLM_mono (by linarith) _).trans (hCX k u)
        have hnu : ‖SchwartzMap.toBesselPotentialSpaceCLM (ε / 2 - 1) 2 u‖ ≤ opEnergy P u :=
          (norm_toBesselPotentialSpaceCLM_mono (by linarith) u).trans (norm_zero_le_opEnergy P u)
        rw [mul_assoc]
        exact h1.trans (mul_le_mul_of_nonneg_left (by linarith only [hnu, h2]) (hCkW0 k))
      · have h1 := hCk1 k (S (SchwartzMap.smulLeftCLM ℂ
          (realToComplex (Z.actReal Y.div) : _ → ℂ) u))
        rw [sub_self, norm_besselOp, show 1 + (ε / 2 - 2) = ε / 2 - 1 by ring] at h1
        have h2 := (hCg u).trans (mul_le_mul_of_nonneg_left
          ((norm_toBesselPotentialSpaceCLM_mono (by linarith) u).trans (norm_zero_le_opEnergy P u))
          hCg0)
        rw [mul_assoc]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (hCk1_0 k))
    have hp3 : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2
        ((X k).actCLM (S (Z.actCLM (Y.adjCLM u))))‖ ≤
        CkS_Z k * (CYadj + CL2 + CkdivY k + CdivY * CX) * opEnergy P u := by
      have h1 := hCkS_Z k (Y.adjCLM u); rw [show 0 + (ε / 2 - 2) + 1 = ε / 2 - 1 by ring] at h1
      have hYa : ‖SchwartzMap.toBesselPotentialSpaceCLM (ε / 2 - 1) 2 (Y.adjCLM u)‖ ≤
          CYadj * opEnergy P u :=
        (norm_toBesselPotentialSpaceCLM_mono (by linarith) _).trans (hCYadj u)
      have hXYa_eq : (X k).actCLM (Y.adjCLM u) =
          -(X k).actCLM (Y.actCLM u) -
          SchwartzMap.smulLeftCLM ℂ (realToComplex ((X k).actReal Y.div) : _ → ℂ) u -
          SchwartzMap.smulLeftCLM ℂ (realToComplex Y.div : _ → ℂ) ((X k).actCLM u) := by
        have hcm := congrArg (fun L : 𝓢(_, ℂ) →L[ℂ] 𝓢(_, ℂ) ↦ L u)
          ((X k).comm_actCLM_smulLeftCLM Y.div)
        simp only [sub_apply, ContinuousLinearMap.comp_apply] at hcm
        rw [Y.adjCLM_apply, map_sub, map_neg, ← hcm]; abel
      have hXYa : ‖SchwartzMap.toBesselPotentialSpaceCLM (ε / 2 - 1) 2
          ((X k).actCLM (Y.adjCLM u))‖ ≤
          (CL2 + CkdivY k + CdivY * CX) * opEnergy P u := by
        rw [hXYa_eq, map_sub, map_sub, map_neg]
        refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
        rw [norm_neg]
        have ha : ‖SchwartzMap.toBesselPotentialSpaceCLM (ε / 2 - 1) 2
            ((X k).actCLM (Y.actCLM u))‖ ≤ CL2 * opEnergy P u := hCL2 k u
        have hb := (hCkdivY k u).trans (mul_le_mul_of_nonneg_left
          ((norm_toBesselPotentialSpaceCLM_mono (by linarith) u).trans (norm_zero_le_opEnergy P u))
          (hCkdivY0 k))
        have hc : ‖SchwartzMap.toBesselPotentialSpaceCLM (ε / 2 - 1) 2
            (SchwartzMap.smulLeftCLM ℂ (realToComplex Y.div : _ → ℂ) ((X k).actCLM u))‖ ≤
            CdivY * CX * opEnergy P u := by
          rw [mul_assoc]
          exact (hCdivY ((X k).actCLM u)).trans (mul_le_mul_of_nonneg_left
            ((norm_toBesselPotentialSpaceCLM_mono (by linarith) _).trans (hCX k u)) hCdivY0)
        linarith only [ha, hb, hc]
      rw [mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith only [hYa, hXYa]) (hCkS_Z0 k))
    rw [h3way, map_add, map_add, map_add, map_add]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    dsimp only [Mk]; linarith only [hp1, hp2, hp3]
  have hk_pair : ∀ k : κ,
      (∫ x, inner ℂ ((X k).actCLM (Y.adjCLM (S (Z.actCLM u))) x) ((X k).actCLM u x)).re ≤
        Mk k * CX * opEnergy P u ^ 2 := fun k ↦ by
    have hb := re_integral_inner_le_sobolev 0 ((X k).actCLM (Y.adjCLM (S (Z.actCLM u))))
      ((X k).actCLM u)
    rw [neg_zero] at hb
    have hXu : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 ((X k).actCLM u)‖ ≤
        CX * opEnergy P u := hCX k u
    exact hb.trans (mul_le_mul_sq (hk_norm k) hXu (norm_nonneg _) (hMk0 k) hR0)
  have hsum_k : ∑ k : κ,
      (∫ x, inner ℂ ((X k).actCLM (Y.adjCLM (S (Z.actCLM u))) x) ((X k).actCLM u x)).re ≤
      (∑ k : κ, Mk k * CX) * opEnergy P u ^ 2 := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k _ ↦ hk_pair k
  change _ ≤ K * opEnergy P u ^ 2
  dsimp only [K]
  linarith only [hP_bd, hc_bd, hsum_k]

/-- **Kohn's Lemma 3**: if `Y` is subelliptic of order `ε`, then `[X_0, Y]` is subelliptic of
order `ε / 4`. -/
theorem kohnSubelliptic_lieBracket_drift {κ : Type*} [Fintype κ]
    {X : κ → SchwartzVecField n} {X₀ : SchwartzVecField n}
    {c : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)} {Y : SchwartzVecField n} {ε : ℝ}
    (hY : KohnSubelliptic (sumOfSquaresOp X X₀ c) Y ε) :
    KohnSubelliptic (sumOfSquaresOp X X₀ c) (X₀.lieBracket Y) (ε / 4) := by
  let P := sumOfSquaresOp X X₀ c
  let Z := X₀.lieBracket Y
  have ⟨hε0, hε1, _⟩ := hY
  obtain ⟨C₁, hC₁0, hC₁⟩ := kohn_lemma3_J1 hY
  obtain ⟨C₂, hC₂0, hC₂⟩ := kohn_lemma3_J2 hY
  refine ⟨by linarith, by linarith, √(C₁ + C₂), Real.sqrt_nonneg _, fun u ↦ ?_⟩
  have hsq : ‖SchwartzMap.toBesselPotentialSpaceCLM (ε / 4 - 1) 2 (Z.actCLM u)‖ ^ 2 ≤
      (C₁ + C₂) * opEnergy P u ^ 2 := by
    have h2s : 2 * (ε / 4 - 1) = ε / 2 - 2 := by ring
    rw [← re_integral_inner_besselOp_self (ε / 4 - 1) (Z.actCLM u), h2s]
    have hZ : Z.actCLM u = X₀.actCLM (Y.actCLM u) - Y.actCLM (X₀.actCLM u) := by
      rw [← X₀.comm_actCLM_actCLM Y]; rfl
    have hpt : (fun x ↦ inner ℂ (besselOp (ε / 2 - 2) (Z.actCLM u) x) (Z.actCLM u x)) =
        fun x ↦ inner ℂ (besselOp (ε / 2 - 2) (Z.actCLM u) x) (X₀.actCLM (Y.actCLM u) x) -
          inner ℂ (besselOp (ε / 2 - 2) (Z.actCLM u) x) (Y.actCLM (X₀.actCLM u) x) := by
      ext x; rw [hZ, sub_apply, inner_sub_right]
    rw [hpt, integral_sub (integrable_inner_schwartz _ _) (integrable_inner_schwartz _ _),
      Complex.sub_re]
    have h1 := hC₁ u
    have h2 := hC₂ u
    change _ - _ ≤ (C₁ + C₂) * opEnergy (sumOfSquaresOp X X₀ c) u ^ 2
    linarith only [h1, h2]
  have hrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (add_nonneg hC₁0 hC₂0),
    Real.sqrt_sq (opEnergy_nonneg _ _)] at hrt
  exact hrt

end

end ProbabilityTheory
