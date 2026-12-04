/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Centered Uniform Cube Moments and Rank-One Perturbation Expectations

Univariate and product-cube moment calculus for symmetric centered uniform laws on
`[-Δ / 2, Δ / 2]^n` and trace moment identities for symmetric rank-one outer-product
perturbations `v vᵀ - (v + ε)(v + ε)ᵀ`, together with finite-dimensional non-vacuity and
separation checks:

1. **Univariate centered uniform law**: `PaperLib.ProbabilityTheory.centeredUniformMeasure Δ` on
   `Set.Ioc (-Δ / 2) (Δ / 2)`, probability measure instance for `0 < Δ`, power integrability
   for all `k : ℕ`, and exact raw moments of orders `1`, `2`, `3`, and `4` (`0`, `Δ ^ 2 / 12`,
   `0`, `Δ ^ 4 / 80`).
2. **Centered uniform cube measure**: `PaperLib.ProbabilityTheory.centeredUniformCubeMeasure n Δ`
   on `Fin n → ℝ`, coordinate means and second-moment orthogonality, linear-form second moment
   `(Δ ^ 2 / 12) * (v ⬝ᵥ v)`, cubic radial-linear orthogonality `E[(ε ⬝ᵥ ε) (v ⬝ᵥ ε)] = 0`,
   and quartic Euclidean norm moment `E[(ε ⬝ᵥ ε)^2] = (n / 80 + n * (n - 1) / 144) * Δ ^ 4`.
3. **Rank-one outer-product perturbations**: `PaperLib.ProbabilityTheory.rankOnePerturb v ε`,
   symmetry, deterministic trace expansion of `(rankOnePerturb v ε)^2`, entrywise expectation
   `-(Δ ^ 2 / 12) I_n`, expected squared Frobenius trace `E[tr((rankOnePerturb v ε)^2)]`,
   unit-vector specialization, and independent two-cube cross-moment
   `E[tr(rankOnePerturb v₁ ε₁ * rankOnePerturb v₂ ε₂)]`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.centeredUniformMeasure`: univariate centered uniform law on
  `Set.Ioc (-Δ / 2) (Δ / 2)`.
- `PaperLib.ProbabilityTheory.centeredUniformCubeMeasure`: `n`-fold product centered uniform
  measure on `Fin n → ℝ`.
- `PaperLib.ProbabilityTheory.rankOnePerturb`: symmetric rank-one outer-product perturbation
  `v vᵀ - (v + ε)(v + ε)ᵀ`.

## Main results

- `PaperLib.ProbabilityTheory.centeredUniformMeasure_def`,
  `PaperLib.ProbabilityTheory.isFiniteMeasure_centeredUniformMeasure`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_centeredUniformMeasure`,
  `PaperLib.ProbabilityTheory.integrable_pow_centeredUniformMeasure`,
  `PaperLib.ProbabilityTheory.integral_id_centeredUniformMeasure`,
  `PaperLib.ProbabilityTheory.integral_sq_centeredUniformMeasure`,
  `PaperLib.ProbabilityTheory.integral_cube_centeredUniformMeasure`,
  `PaperLib.ProbabilityTheory.integral_pow_four_centeredUniformMeasure`: univariate centered
  uniform measure API, power integrability, and exact raw moments up to order four.
- `PaperLib.ProbabilityTheory.centeredUniformCubeMeasure_def`,
  `PaperLib.ProbabilityTheory.isFiniteMeasure_centeredUniformCubeMeasure`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_centeredUniformCubeMeasure`,
  `PaperLib.ProbabilityTheory.integral_eval_centeredUniformCubeMeasure`,
  `PaperLib.ProbabilityTheory.integral_eval_mul_eval_centeredUniformCubeMeasure`,
  `PaperLib.ProbabilityTheory.integral_dotProduct_sq_centeredUniformCubeMeasure`,
  `PaperLib.ProbabilityTheory.integral_normSq_mul_dotProduct_centeredUniformCubeMeasure`,
  `PaperLib.ProbabilityTheory.integral_normSq_sq_centeredUniformCubeMeasure`: product-cube
  measure API, coordinate moments, linear-form variance, cubic radial-linear orthogonality, and
  quartic norm moment.
- `PaperLib.ProbabilityTheory.rankOnePerturb_def`,
  `PaperLib.ProbabilityTheory.rankOnePerturb_apply`,
  `PaperLib.ProbabilityTheory.isSymm_rankOnePerturb`,
  `PaperLib.ProbabilityTheory.trace_rankOnePerturb_mul_self`,
  `PaperLib.ProbabilityTheory.integral_rankOnePerturb_apply`,
  `PaperLib.ProbabilityTheory.integral_trace_rankOnePerturb_sq`,
  `PaperLib.ProbabilityTheory.integral_trace_rankOnePerturb_sq_of_unit`,
  `PaperLib.ProbabilityTheory.integral_trace_rankOnePerturb_mul`: rank-one outer-product
  perturbation symmetry, squared trace identity, entrywise expectation, Frobenius trace moment,
  and independent cross-moment.

## References

* [R. Vershynin, *High-dimensional probability: An introduction with applications in data
  science*][vershynin2018high] (2018), Cambridge Series in Statistical and Probabilistic Mathematics
  47, Ch. 1 & Ch. 3, Sections 1.2, 3.1, 3.3, ISBN 9781108415194.
* [O. Kallenberg, *Foundations of modern probability*][kallenberg2021] (2021), Probability Theory
  and Stochastic Modelling 99, Ch. 1 & Ch. 4, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.

## Tags

uniform distribution, product cube, moments, rank-one perturbation, trace
-/

public section

noncomputable section

open MeasureTheory Matrix Finset

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Univariate centered uniform law -/

section UnivariateCenteredUniform

/-- The centered uniform probability measure on `Set.Ioc (-Δ / 2) (Δ / 2)` of width `Δ`.
When `Δ ≤ 0`, this coincides with the zero measure. -/
@[expose]
def centeredUniformMeasure (Δ : ℝ) : Measure ℝ :=
  TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.centeredUniformMeasure`. -/
theorem centeredUniformMeasure_def (Δ : ℝ) :
    centeredUniformMeasure Δ = TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2) := rfl

instance isFiniteMeasure_centeredUniformMeasure (Δ : ℝ) :
    IsFiniteMeasure (centeredUniformMeasure Δ) :=
  TauCeti.Probability.isFiniteMeasure_uniformMeasure

/-- For `0 < Δ`, `centeredUniformMeasure Δ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_centeredUniformMeasure {Δ : ℝ} (hΔ : 0 < Δ) :
    IsProbabilityMeasure (centeredUniformMeasure Δ) :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)

/-- Every monomial `x ↦ x ^ k` is integrable with respect to `centeredUniformMeasure Δ`
for any width `Δ : ℝ` and exponent `k : ℕ`. -/
@[fun_prop]
theorem integrable_pow_centeredUniformMeasure (Δ : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (centeredUniformMeasure Δ) :=
  TauCeti.Probability.integrable_uniformMeasure
    ((continuous_pow k).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)

private theorem integral_pow_centeredUniformMeasure {Δ : ℝ} (hΔ : 0 < Δ) (k : ℕ) :
    ∫ x, x ^ k ∂centeredUniformMeasure Δ =
      Δ⁻¹ * (((Δ / 2) ^ (k + 1) - (-Δ / 2) ^ (k + 1)) / ((k : ℝ) + 1)) := by
  rw [centeredUniformMeasure_def, TauCeti.Probability.integral_uniformMeasure (by linarith),
    integral_pow, smul_eq_mul]
  have hlen : Δ / 2 - (-Δ / 2) = Δ := by ring
  rw [hlen]

/-- The first moment (mean) of `centeredUniformMeasure Δ` vanishes for `0 < Δ`. -/
theorem integral_id_centeredUniformMeasure {Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ x, x ∂centeredUniformMeasure Δ = 0 := by
  rw [centeredUniformMeasure_def, TauCeti.Probability.integral_id_uniformMeasure (by linarith)]
  ring

/-- The second moment (variance) of `centeredUniformMeasure Δ` is `Δ ^ 2 / 12` for `0 < Δ`. -/
theorem integral_sq_centeredUniformMeasure {Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ x, x ^ 2 ∂centeredUniformMeasure Δ = Δ ^ 2 / 12 := by
  have hne : Δ ≠ 0 := hΔ.ne'
  have h := integral_pow_centeredUniformMeasure hΔ 2
  norm_num at h
  rw [h]
  field_simp
  ring

/-- The third moment of `centeredUniformMeasure Δ` vanishes for `0 < Δ`. -/
theorem integral_cube_centeredUniformMeasure {Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ x, x ^ 3 ∂centeredUniformMeasure Δ = 0 := by
  have h := integral_pow_centeredUniformMeasure hΔ 3
  norm_num at h
  rw [h]
  ring

/-- The fourth moment of `centeredUniformMeasure Δ` is `Δ ^ 4 / 80` for `0 < Δ`. -/
theorem integral_pow_four_centeredUniformMeasure {Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ x, x ^ 4 ∂centeredUniformMeasure Δ = Δ ^ 4 / 80 := by
  have hne : Δ ≠ 0 := hΔ.ne'
  have h := integral_pow_centeredUniformMeasure hΔ 4
  norm_num at h
  rw [h]
  field_simp
  ring

end UnivariateCenteredUniform

/-! ### Section 2: Product centered uniform cube measure -/

section CenteredUniformCube

/-- The `n`-dimensional centered uniform cube measure on `Fin n → ℝ`, defined as the product
of `n` independent copies of `centeredUniformMeasure Δ`. -/
@[expose]
def centeredUniformCubeMeasure (n : ℕ) (Δ : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ ↦ centeredUniformMeasure Δ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.centeredUniformCubeMeasure`. -/
theorem centeredUniformCubeMeasure_def (n : ℕ) (Δ : ℝ) :
    centeredUniformCubeMeasure n Δ = Measure.pi (fun _ ↦ centeredUniformMeasure Δ) := rfl

instance isFiniteMeasure_centeredUniformCubeMeasure (n : ℕ) (Δ : ℝ) :
    IsFiniteMeasure (centeredUniformCubeMeasure n Δ) := by
  rw [centeredUniformCubeMeasure_def]
  infer_instance

/-- For `0 < Δ`, `centeredUniformCubeMeasure n Δ` is a probability measure on `Fin n → ℝ`. -/
theorem isProbabilityMeasure_centeredUniformCubeMeasure (n : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    IsProbabilityMeasure (centeredUniformCubeMeasure n Δ) := by
  have : IsProbabilityMeasure (centeredUniformMeasure Δ) :=
    isProbabilityMeasure_centeredUniformMeasure hΔ
  rw [centeredUniformCubeMeasure_def]
  infer_instance

private theorem prod_ite_two_eq {n : ℕ} {i j : Fin n} (hij : i ≠ j) {g : Fin n → ℕ → ℝ}
    (hg0 : ∀ k, g k 0 = 1) (a b : ℕ) :
    (∏ k : Fin n, g k (if k = i then a else if k = j then b else 0)) = g i a * g j b := by
  have hterm : ∀ k : Fin n, g k (if k = i then a else if k = j then b else 0) =
      (if k = i then g i a else 1) * (if k = j then g j b else 1) := by
    intro k
    by_cases hki : k = i
    · subst hki
      simp [hij]
    · by_cases hkj : k = j
      · subst hkj
        simp [hki]
      · simp [hki, hkj, hg0 k]
  rw [Finset.prod_congr rfl fun k _ ↦ hterm k, Finset.prod_mul_distrib]
  simp [Finset.prod_ite_eq']

private theorem pow_mul_pow_eq_prod_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a b : ℕ)
    (ε : Fin n → ℝ) :
    (ε i) ^ a * (ε j) ^ b =
      ∏ k : Fin n, (ε k) ^ (if k = i then a else if k = j then b else 0) :=
  (prod_ite_two_eq hij (fun k ↦ pow_zero (ε k)) a b).symm

private theorem pow_mul_pow_self_eq_prod {n : ℕ} (i : Fin n) (a b : ℕ) (ε : Fin n → ℝ) :
    (ε i) ^ a * (ε i) ^ b = ∏ k : Fin n, (ε k) ^ (if k = i then a + b else 0) := by
  simp [pow_add]

private theorem integrable_pow_mul_pow_cube (n : ℕ) (Δ : ℝ) (i j : Fin n) (a b : ℕ) :
    Integrable (fun ε : Fin n → ℝ ↦ (ε i) ^ a * (ε j) ^ b)
      (centeredUniformCubeMeasure n Δ) := by
  rw [centeredUniformCubeMeasure_def]
  by_cases hij : i = j
  · subst hij
    simp_rw [pow_mul_pow_self_eq_prod i a b]
    exact Integrable.fin_nat_prod fun k ↦ integrable_pow_centeredUniformMeasure Δ _
  · let α : Fin n → ℕ := fun k ↦ if k = i then a else if k = j then b else 0
    have hfun : (fun ε : Fin n → ℝ ↦ (ε i) ^ a * (ε j) ^ b) =
        fun ε : Fin n → ℝ ↦ ∏ k : Fin n, (ε k) ^ (α k) :=
      funext (pow_mul_pow_eq_prod_of_ne hij a b)
    rw [hfun]
    exact Integrable.fin_nat_prod fun k ↦ integrable_pow_centeredUniformMeasure Δ (α k)

private theorem integral_pow_mul_pow_cube (n : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) (i j : Fin n)
    (a b : ℕ) :
    ∫ ε : Fin n → ℝ, (ε i) ^ a * (ε j) ^ b ∂centeredUniformCubeMeasure n Δ =
      if i = j then ∫ x, x ^ (a + b) ∂centeredUniformMeasure Δ
      else (∫ x, x ^ a ∂centeredUniformMeasure Δ) * (∫ x, x ^ b ∂centeredUniformMeasure Δ) := by
  have : IsProbabilityMeasure (centeredUniformMeasure Δ) :=
    isProbabilityMeasure_centeredUniformMeasure hΔ
  have hf0 : (∫ x : ℝ, x ^ 0 ∂centeredUniformMeasure Δ) = 1 := by simp
  rw [centeredUniformCubeMeasure_def]
  split_ifs with hij
  · subst hij
    simp_rw [pow_mul_pow_self_eq_prod i a b]
    rw [integral_fin_nat_prod_eq_prod (fun _ (x : ℝ) ↦ x ^ (if _ = i then a + b else 0))]
    have hterm : ∀ k : Fin n,
        (∫ x : ℝ, x ^ (if k = i then a + b else 0) ∂centeredUniformMeasure Δ) =
          if k = i then ∫ x : ℝ, x ^ (a + b) ∂centeredUniformMeasure Δ else 1 := by
      intro k
      split_ifs with hk
      · rfl
      · exact hf0
    rw [Finset.prod_congr rfl fun k _ ↦ hterm k]
    simp [Finset.prod_ite_eq']
  · let α : Fin n → ℕ := fun k ↦ if k = i then a else if k = j then b else 0
    have hfun : (fun ε : Fin n → ℝ ↦ (ε i) ^ a * (ε j) ^ b) =
        fun ε : Fin n → ℝ ↦ ∏ k : Fin n, (ε k) ^ (α k) :=
      funext (pow_mul_pow_eq_prod_of_ne hij a b)
    rw [hfun, integral_fin_nat_prod_eq_prod (fun k (x : ℝ) ↦ x ^ (α k))]
    exact prod_ite_two_eq hij (g := fun _ m ↦ ∫ x : ℝ, x ^ m ∂centeredUniformMeasure Δ)
      (fun _ ↦ hf0) a b

/-- Every coordinate projection `ε ↦ ε i` has mean `0` under `centeredUniformCubeMeasure n Δ`
for `0 < Δ`. -/
theorem integral_eval_centeredUniformCubeMeasure (n : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) (i : Fin n) :
    ∫ ε : Fin n → ℝ, ε i ∂centeredUniformCubeMeasure n Δ = 0 := by
  have h := integral_pow_mul_pow_cube n hΔ i i 1 0
  simp only [reduceIte, pow_one, pow_zero, mul_one, add_zero] at h
  rw [h, integral_id_centeredUniformMeasure hΔ]

/-- Coordinate products `ε ↦ ε i * ε j` have expectation `Δ ^ 2 / 12` when `i = j` and `0`
when `i ≠ j` under `centeredUniformCubeMeasure n Δ` for `0 < Δ`. -/
theorem integral_eval_mul_eval_centeredUniformCubeMeasure (n : ℕ) {Δ : ℝ} (hΔ : 0 < Δ)
    (i j : Fin n) :
    ∫ ε : Fin n → ℝ, ε i * ε j ∂centeredUniformCubeMeasure n Δ =
      if i = j then Δ ^ 2 / 12 else 0 := by
  have h := integral_pow_mul_pow_cube n hΔ i j 1 1
  simp only [pow_one] at h
  rw [h]
  split_ifs
  · exact integral_sq_centeredUniformMeasure hΔ
  · rw [integral_id_centeredUniformMeasure hΔ, zero_mul]

private theorem integrable_eval_cube (n : ℕ) (Δ : ℝ) (i : Fin n) :
    Integrable (fun ε : Fin n → ℝ ↦ ε i) (centeredUniformCubeMeasure n Δ) := by
  simpa using integrable_pow_mul_pow_cube n Δ i i 1 0

private theorem integrable_eval_mul_eval_cube (n : ℕ) (Δ : ℝ) (i j : Fin n) :
    Integrable (fun ε : Fin n → ℝ ↦ ε i * ε j) (centeredUniformCubeMeasure n Δ) := by
  simpa using integrable_pow_mul_pow_cube n Δ i j 1 1

private theorem dotProduct_sq_eq_sum (n : ℕ) (v ε : Fin n → ℝ) :
    (dotProduct v ε) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, v i * v j * (ε i * ε j) := by
  simp only [dotProduct]
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem integrable_dotProduct_sq_cube (n : ℕ) (v : Fin n → ℝ) (Δ : ℝ) :
    Integrable (fun ε : Fin n → ℝ ↦ (dotProduct v ε) ^ 2) (centeredUniformCubeMeasure n Δ) := by
  simp_rw [dotProduct_sq_eq_sum]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_eval_mul_eval_cube n Δ i j).const_mul (v i * v j)

/-- The second moment of the linear form `ε ↦ v ⬝ᵥ ε` under `centeredUniformCubeMeasure n Δ`
equals `(Δ ^ 2 / 12) * (v ⬝ᵥ v)` for `0 < Δ`. -/
theorem integral_dotProduct_sq_centeredUniformCubeMeasure (n : ℕ) (v : Fin n → ℝ) {Δ : ℝ}
    (hΔ : 0 < Δ) :
    ∫ ε : Fin n → ℝ, (dotProduct v ε) ^ 2 ∂centeredUniformCubeMeasure n Δ =
      (Δ ^ 2 / 12) * dotProduct v v := by
  simp_rw [dotProduct_sq_eq_sum]
  have hint1 : ∀ i : Fin n,
      Integrable (fun ε : Fin n → ℝ ↦ ∑ j : Fin n, v i * v j * (ε i * ε j))
        (centeredUniformCubeMeasure n Δ) := fun i ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_eval_mul_eval_cube n Δ i j).const_mul (v i * v j)
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint1 i]
  have hterm : ∀ i : Fin n,
      (∫ ε : Fin n → ℝ, (∑ j : Fin n, v i * v j * (ε i * ε j))
        ∂centeredUniformCubeMeasure n Δ) = (Δ ^ 2 / 12) * (v i * v i) := by
    intro i
    rw [integral_finsetSum Finset.univ fun j _ ↦
      (integrable_eval_mul_eval_cube n Δ i j).const_mul (v i * v j)]
    simp_rw [integral_const_mul, integral_eval_mul_eval_centeredUniformCubeMeasure n hΔ]
    simp [mul_comm]
  simp_rw [hterm, ← Finset.mul_sum, dotProduct]

private theorem normSq_mul_dotProduct_eq_sum (n : ℕ) (v ε : Fin n → ℝ) :
    dotProduct ε ε * dotProduct v ε = ∑ i : Fin n, ∑ j : Fin n, v j * ((ε i) ^ 2 * ε j) := by
  simp only [dotProduct]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem integrable_normSq_mul_dotProduct_cube (n : ℕ) (v : Fin n → ℝ) (Δ : ℝ) :
    Integrable (fun ε : Fin n → ℝ ↦ dotProduct ε ε * dotProduct v ε)
      (centeredUniformCubeMeasure n Δ) := by
  simp_rw [normSq_mul_dotProduct_eq_sum]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ by
      simpa using (integrable_pow_mul_pow_cube n Δ i j 2 1).const_mul (v j)

/-- The cubic cross-expectation `E[(ε ⬝ᵥ ε) * (v ⬝ᵥ ε)]` vanishes under
`centeredUniformCubeMeasure n Δ` for `0 < Δ`. -/
theorem integral_normSq_mul_dotProduct_centeredUniformCubeMeasure (n : ℕ) (v : Fin n → ℝ)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ ε : Fin n → ℝ, dotProduct ε ε * dotProduct v ε ∂centeredUniformCubeMeasure n Δ = 0 := by
  simp_rw [normSq_mul_dotProduct_eq_sum]
  have hint_ij : ∀ i j : Fin n,
      Integrable (fun ε : Fin n → ℝ ↦ v j * ((ε i) ^ 2 * ε j))
        (centeredUniformCubeMeasure n Δ) := fun i j ↦ by
    simpa using (integrable_pow_mul_pow_cube n Δ i j 2 1).const_mul (v j)
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hcube : ∫ ε : Fin n → ℝ, (ε i) ^ 2 * ε j ∂centeredUniformCubeMeasure n Δ = 0 := by
    have h := integral_pow_mul_pow_cube n hΔ i j 2 1
    simp only [pow_one] at h
    rw [h]
    split_ifs
    · exact integral_cube_centeredUniformMeasure hΔ
    · rw [integral_id_centeredUniformMeasure hΔ, mul_zero]
  simpa [integral_const_mul] using congrArg (v j * ·) hcube

private theorem normSq_sq_eq_sum (n : ℕ) (ε : Fin n → ℝ) :
    (dotProduct ε ε) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (ε i) ^ 2 * (ε j) ^ 2 := by
  simp only [dotProduct]
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem integrable_normSq_sq_cube (n : ℕ) (Δ : ℝ) :
    Integrable (fun ε : Fin n → ℝ ↦ (dotProduct ε ε) ^ 2)
      (centeredUniformCubeMeasure n Δ) := by
  simp_rw [normSq_sq_eq_sum]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ integrable_pow_mul_pow_cube n Δ i j 2 2

/-- The fourth moment of the Euclidean norm `E[(ε ⬝ᵥ ε)^2]` under
`centeredUniformCubeMeasure n Δ` equals `((n : ℝ) / 80 + (n : ℝ) * ((n : ℝ) - 1) / 144) * Δ ^ 4`
for `0 < Δ`. -/
theorem integral_normSq_sq_centeredUniformCubeMeasure (n : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ ε : Fin n → ℝ, (dotProduct ε ε) ^ 2 ∂centeredUniformCubeMeasure n Δ =
      ((n : ℝ) / 80 + (n : ℝ) * ((n : ℝ) - 1) / 144) * Δ ^ 4 := by
  simp_rw [normSq_sq_eq_sum]
  have hint_ij : ∀ i j : Fin n,
      Integrable (fun ε : Fin n → ℝ ↦ (ε i) ^ 2 * (ε j) ^ 2)
        (centeredUniformCubeMeasure n Δ) := fun i j ↦
    integrable_pow_mul_pow_cube n Δ i j 2 2
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  rw [Finset.sum_congr rfl fun i _ ↦
    integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  have hterm : ∀ i j : Fin n,
      (∫ ε : Fin n → ℝ, (ε i) ^ 2 * (ε j) ^ 2 ∂centeredUniformCubeMeasure n Δ) =
        if i = j then Δ ^ 4 / 80 else Δ ^ 4 / 144 := by
    intro i j
    have h := integral_pow_mul_pow_cube n hΔ i j 2 2
    rw [h]
    split_ifs
    · exact integral_pow_four_centeredUniformMeasure hΔ
    · rw [integral_sq_centeredUniformMeasure hΔ]
      ring
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j]
  have hsum : (∑ i : Fin n, ∑ j : Fin n, (if i = j then Δ ^ 4 / 80 else Δ ^ 4 / 144)) =
      (n : ℝ) * (Δ ^ 4 / 80) + ((n : ℝ) * (n : ℝ) - (n : ℝ)) * (Δ ^ 4 / 144) := by
    have hsplit : ∀ i j : Fin n,
        (if i = j then Δ ^ 4 / 80 else Δ ^ 4 / 144) =
          (Δ ^ 4 / 144) + (if i = j then Δ ^ 4 / 80 - Δ ^ 4 / 144 else 0) := by
      intro i j
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq, Finset.mem_univ, reduceIte]
    ring
  rw [hsum]
  ring

end CenteredUniformCube

/-! ### Section 3: Rank-one outer-product perturbations -/

section RankOnePerturb

/-- Symmetric rank-one outer-product perturbation `v vᵀ - (v + ε)(v + ε)ᵀ` on `Fin n → ℝ`. -/
@[expose]
def rankOnePerturb {n : ℕ} (v ε : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec v v - Matrix.vecMulVec (v + ε) (v + ε)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.rankOnePerturb`. -/
theorem rankOnePerturb_def {n : ℕ} (v ε : Fin n → ℝ) :
    rankOnePerturb v ε = Matrix.vecMulVec v v - Matrix.vecMulVec (v + ε) (v + ε) := rfl

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.rankOnePerturb v ε`. -/
@[simp, grind =]
theorem rankOnePerturb_apply {n : ℕ} (v ε : Fin n → ℝ) (i j : Fin n) :
    rankOnePerturb v ε i j = v i * v j - (v i + ε i) * (v j + ε j) := rfl

/-- The rank-one perturbation matrix `rankOnePerturb v ε` is symmetric. -/
theorem isSymm_rankOnePerturb {n : ℕ} (v ε : Fin n → ℝ) :
    (rankOnePerturb v ε).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, rankOnePerturb_apply]
  ring

/-- Deterministic trace expansion of the squared rank-one perturbation
`Matrix.trace (rankOnePerturb v ε * rankOnePerturb v ε)`. -/
theorem trace_rankOnePerturb_mul_self {n : ℕ} (v ε : Fin n → ℝ) :
    Matrix.trace (rankOnePerturb v ε * rankOnePerturb v ε) =
      2 * (dotProduct v ε) ^ 2 + 2 * dotProduct v v * dotProduct ε ε +
        4 * dotProduct ε ε * dotProduct v ε + (dotProduct ε ε) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rankOnePerturb_apply]
  have hpoint : ∀ i j : Fin n,
      (v i * v j - (v i + ε i) * (v j + ε j)) * (v j * v i - (v j + ε j) * (v i + ε i)) =
        2 * ((v i * ε i) * (v j * ε j)) + ((v i) ^ 2 * (ε j) ^ 2 + (v j) ^ 2 * (ε i) ^ 2) +
          (2 * ((v i * ε i) * (ε j) ^ 2) + 2 * ((ε i) ^ 2 * (v j * ε j))) +
          (ε i) ^ 2 * (ε j) ^ 2 := by
    intro i j
    ring
  simp_rw [hpoint, Finset.sum_add_distrib]
  have hswap1 : (∑ i : Fin n, ∑ j : Fin n, (v j) ^ 2 * (ε i) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, (v i) ^ 2 * (ε j) ^ 2 :=
    Finset.sum_comm
  have hswap2 : (∑ i : Fin n, ∑ j : Fin n, 2 * ((v i * ε i) * (ε j) ^ 2)) =
      ∑ i : Fin n, ∑ j : Fin n, 2 * ((ε i) ^ 2 * (v j * ε j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hswap1, hswap2]
  simp only [dotProduct]
  rw [sq (∑ i : Fin n, v i * ε i), sq (∑ i : Fin n, ε i * ε i),
    mul_assoc 2, mul_assoc 4,
    Finset.sum_mul_sum Finset.univ Finset.univ (fun i ↦ v i * ε i) (fun j ↦ v j * ε j),
    Finset.sum_mul_sum Finset.univ Finset.univ (fun i ↦ v i * v i) (fun j ↦ ε j * ε j),
    Finset.sum_mul_sum Finset.univ Finset.univ (fun i ↦ ε i * ε i) (fun j ↦ v j * ε j),
    Finset.sum_mul_sum Finset.univ Finset.univ (fun i ↦ ε i * ε i) (fun j ↦ ε j * ε j)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem rankOnePerturb_apply_eq_neg_add {n : ℕ} (v : Fin n → ℝ) (i j : Fin n) :
    (fun ε : Fin n → ℝ ↦ rankOnePerturb v ε i j) =
      fun ε : Fin n → ℝ ↦ (-(v i) * ε j + -(v j) * ε i) + -(ε i * ε j) := by
  ext ε
  simp only [rankOnePerturb_apply]
  ring

private theorem integrable_rankOnePerturb_apply_cube (n : ℕ) (v : Fin n → ℝ) (Δ : ℝ)
    (i j : Fin n) :
    Integrable (fun ε : Fin n → ℝ ↦ rankOnePerturb v ε i j)
      (centeredUniformCubeMeasure n Δ) := by
  rw [rankOnePerturb_apply_eq_neg_add]
  have h1 := (integrable_eval_cube n Δ j).const_mul (-(v i))
  have h2 := (integrable_eval_cube n Δ i).const_mul (-(v j))
  exact (h1.add h2).add (integrable_eval_mul_eval_cube n Δ i j).neg

/-- Entrywise expectation of `rankOnePerturb v ε` under `centeredUniformCubeMeasure n Δ` is
`-(Δ ^ 2 / 12) I_n` for `0 < Δ`. -/
theorem integral_rankOnePerturb_apply (n : ℕ) (v : Fin n → ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    (i j : Fin n) :
    ∫ ε : Fin n → ℝ, rankOnePerturb v ε i j ∂centeredUniformCubeMeasure n Δ =
      if i = j then -(Δ ^ 2 / 12) else 0 := by
  have h1 : Integrable (fun ε : Fin n → ℝ ↦ -(v i) * ε j) (centeredUniformCubeMeasure n Δ) :=
    (integrable_eval_cube n Δ j).const_mul (-(v i))
  have h2 : Integrable (fun ε : Fin n → ℝ ↦ -(v j) * ε i) (centeredUniformCubeMeasure n Δ) :=
    (integrable_eval_cube n Δ i).const_mul (-(v j))
  have h12 : Integrable (fun ε : Fin n → ℝ ↦ -(v i) * ε j + -(v j) * ε i)
      (centeredUniformCubeMeasure n Δ) :=
    h1.add h2
  have h3 : Integrable (fun ε : Fin n → ℝ ↦ -(ε i * ε j)) (centeredUniformCubeMeasure n Δ) :=
    (integrable_eval_mul_eval_cube n Δ i j).neg
  rw [rankOnePerturb_apply_eq_neg_add, integral_add h12 h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_neg,
    integral_eval_centeredUniformCubeMeasure n hΔ j,
    integral_eval_centeredUniformCubeMeasure n hΔ i,
    integral_eval_mul_eval_centeredUniformCubeMeasure n hΔ i j]
  split_ifs <;> ring

private theorem integrable_dotProduct_self_cube (n : ℕ) (Δ : ℝ) :
    Integrable (fun ε : Fin n → ℝ ↦ dotProduct ε ε) (centeredUniformCubeMeasure n Δ) := by
  simp_rw [dotProduct]
  exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_eval_mul_eval_cube n Δ i i

private theorem integral_dotProduct_self_cube (n : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ ε : Fin n → ℝ, dotProduct ε ε ∂centeredUniformCubeMeasure n Δ =
      (n : ℝ) * (Δ ^ 2 / 12) := by
  simp_rw [dotProduct]
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_eval_mul_eval_cube n Δ i i]
  simp [integral_eval_mul_eval_centeredUniformCubeMeasure n hΔ]

/-- Expected squared Frobenius trace `E[tr((rankOnePerturb v ε)^2)]` under
`centeredUniformCubeMeasure n Δ` for `0 < Δ`. -/
theorem integral_trace_rankOnePerturb_sq (n : ℕ) (v : Fin n → ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ ε : Fin n → ℝ, Matrix.trace (rankOnePerturb v ε * rankOnePerturb v ε)
        ∂centeredUniformCubeMeasure n Δ =
      Δ ^ 2 * ((1 / 6 + (n : ℝ) / 6) * dotProduct v v +
        ((n : ℝ) / 80 + (n : ℝ) * ((n : ℝ) - 1) / 144) * Δ ^ 2) := by
  simp_rw [trace_rankOnePerturb_mul_self]
  -- Step 1: establish integrability of the four polynomial chaos terms.
  have h1 : Integrable (fun ε : Fin n → ℝ ↦ 2 * (dotProduct v ε) ^ 2)
      (centeredUniformCubeMeasure n Δ) :=
    (integrable_dotProduct_sq_cube n v Δ).const_mul 2
  have h2 : Integrable (fun ε : Fin n → ℝ ↦ 2 * dotProduct v v * dotProduct ε ε)
      (centeredUniformCubeMeasure n Δ) :=
    (integrable_dotProduct_self_cube n Δ).const_mul (2 * dotProduct v v)
  have h12 : Integrable (fun ε : Fin n → ℝ ↦
      2 * (dotProduct v ε) ^ 2 + 2 * dotProduct v v * dotProduct ε ε)
      (centeredUniformCubeMeasure n Δ) :=
    h1.add h2
  have h3 : Integrable (fun ε : Fin n → ℝ ↦ 4 * dotProduct ε ε * dotProduct v ε)
      (centeredUniformCubeMeasure n Δ) := by
    simpa [mul_assoc] using (integrable_normSq_mul_dotProduct_cube n v Δ).const_mul 4
  have h123 : Integrable (fun ε : Fin n → ℝ ↦
      2 * (dotProduct v ε) ^ 2 + 2 * dotProduct v v * dotProduct ε ε +
        4 * dotProduct ε ε * dotProduct v ε)
      (centeredUniformCubeMeasure n Δ) :=
    h12.add h3
  have h4 : Integrable (fun ε : Fin n → ℝ ↦ (dotProduct ε ε) ^ 2)
      (centeredUniformCubeMeasure n Δ) :=
    integrable_normSq_sq_cube n Δ
  -- Step 2: integrate each term individually via linearity and cube moments.
  rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2]
  have hi1 : (∫ ε : Fin n → ℝ, 2 * (dotProduct v ε) ^ 2 ∂centeredUniformCubeMeasure n Δ) =
      2 * ((Δ ^ 2 / 12) * dotProduct v v) := by
    rw [integral_const_mul, integral_dotProduct_sq_centeredUniformCubeMeasure n v hΔ]
  have hi2 : (∫ ε : Fin n → ℝ, 2 * dotProduct v v * dotProduct ε ε
      ∂centeredUniformCubeMeasure n Δ) = 2 * dotProduct v v * ((n : ℝ) * (Δ ^ 2 / 12)) := by
    rw [integral_const_mul, integral_dotProduct_self_cube n hΔ]
  have hi3 : (∫ ε : Fin n → ℝ, 4 * dotProduct ε ε * dotProduct v ε
      ∂centeredUniformCubeMeasure n Δ) = 0 := by
    have hrew : (fun ε : Fin n → ℝ ↦ 4 * dotProduct ε ε * dotProduct v ε) =
        fun ε : Fin n → ℝ ↦ 4 * (dotProduct ε ε * dotProduct v ε) := by
      ext ε
      ring
    rw [hrew, integral_const_mul,
      integral_normSq_mul_dotProduct_centeredUniformCubeMeasure n v hΔ, mul_zero]
  -- Step 3: combine all four expectations.
  rw [hi1, hi2, hi3, integral_normSq_sq_centeredUniformCubeMeasure n hΔ]
  ring

/-- Unit-vector specialization (`v ⬝ᵥ v = 1`) of
`PaperLib.ProbabilityTheory.integral_trace_rankOnePerturb_sq`. -/
theorem integral_trace_rankOnePerturb_sq_of_unit (n : ℕ) {v : Fin n → ℝ}
    (hv : dotProduct v v = 1) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ ε : Fin n → ℝ, Matrix.trace (rankOnePerturb v ε * rankOnePerturb v ε)
        ∂centeredUniformCubeMeasure n Δ =
      Δ ^ 2 * ((1 / 6 + (n : ℝ) / 6) +
        ((n : ℝ) / 80 + (n : ℝ) * ((n : ℝ) - 1) / 144) * Δ ^ 2) := by
  rw [integral_trace_rankOnePerturb_sq n v hΔ, hv, mul_one]

/-- Cross-moment `E[tr(rankOnePerturb v₁ ε₁ * rankOnePerturb v₂ ε₂)]` for two independent
centered uniform cube perturbations `ε₁ ~ [-Δ₁ / 2, Δ₁ / 2]^n` and
`ε₂ ~ [-Δ₂ / 2, Δ₂ / 2]^n`, equal to `((n : ℝ) / 144) * Δ₁ ^ 2 * Δ₂ ^ 2` for `0 < Δ₁, Δ₂`. -/
theorem integral_trace_rankOnePerturb_mul (n : ℕ) (v₁ v₂ : Fin n → ℝ) {Δ₁ Δ₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) :
    ∫ p : (Fin n → ℝ) × (Fin n → ℝ),
        Matrix.trace (rankOnePerturb v₁ p.1 * rankOnePerturb v₂ p.2)
        ∂((centeredUniformCubeMeasure n Δ₁).prod (centeredUniformCubeMeasure n Δ₂)) =
      ((n : ℝ) / 144) * Δ₁ ^ 2 * Δ₂ ^ 2 := by
  have hfun : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        Matrix.trace (rankOnePerturb v₁ p.1 * rankOnePerturb v₂ p.2)) =
      fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ∑ i : Fin n, ∑ j : Fin n, rankOnePerturb v₁ p.1 i j * rankOnePerturb v₂ p.2 j i := by
    ext p
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hint_ij : ∀ i j : Fin n,
      Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
          rankOnePerturb v₁ p.1 i j * rankOnePerturb v₂ p.2 j i)
        ((centeredUniformCubeMeasure n Δ₁).prod (centeredUniformCubeMeasure n Δ₂)) := fun i j ↦
    (integrable_rankOnePerturb_apply_cube n v₁ Δ₁ i j).mul_prod
      (integrable_rankOnePerturb_apply_cube n v₂ Δ₂ j i)
  rw [hfun, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  rw [Finset.sum_congr rfl fun i _ ↦
    integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  have hterm : ∀ i j : Fin n,
      (∫ p : (Fin n → ℝ) × (Fin n → ℝ),
          rankOnePerturb v₁ p.1 i j * rankOnePerturb v₂ p.2 j i
          ∂((centeredUniformCubeMeasure n Δ₁).prod (centeredUniformCubeMeasure n Δ₂))) =
        if i = j then (Δ₁ ^ 2 / 12) * (Δ₂ ^ 2 / 12) else 0 := by
    intro i j
    rw [integral_prod_mul (fun ε₁ ↦ rankOnePerturb v₁ ε₁ i j) (fun ε₂ ↦ rankOnePerturb v₂ ε₂ j i),
      integral_rankOnePerturb_apply n v₁ hΔ₁ i j,
      integral_rankOnePerturb_apply n v₂ hΔ₂ j i]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, Ne.symm hij]
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

end RankOnePerturb

/-! ### Section 4: Non-vacuity and separation checks -/

section Examples

-- Non-vacuity and quartic-term separation check in dimension `n = 1`: for `v = fun _ ↦ 1`
-- and `Δ = 2`, the expected squared perturbation trace equals `23 / 15 ≠ 6 / 5`.
example :
    (∫ ε : Fin 1 → ℝ,
        Matrix.trace (rankOnePerturb (fun _ ↦ 1) ε * rankOnePerturb (fun _ ↦ 1) ε)
        ∂centeredUniformCubeMeasure 1 2 = 23 / 15) ∧
      (23 / 15 : ℝ) ≠ 6 / 5 := by
  refine ⟨?_, by norm_num⟩
  rw [integral_trace_rankOnePerturb_sq 1 (fun _ ↦ 1) (by norm_num)]
  simp only [dotProduct, Fin.sum_univ_one, mul_one, Nat.cast_one]
  norm_num

-- Non-vacuity cross-moment check in dimension `n = 2`: for `Δ₁ = 1`, `Δ₂ = 1 / 2` the
-- independent cross-moment equals `1 / 288`, for `Δ₁ = 1 / 2`, `Δ₂ = 1 / 2` it equals `1 / 1152`,
-- and `1 / 288 ≠ 1 / 1152`.
example :
    (∫ p : (Fin 2 → ℝ) × (Fin 2 → ℝ),
        Matrix.trace (rankOnePerturb (fun _ ↦ 1) p.1 * rankOnePerturb (fun _ ↦ 1) p.2)
        ∂((centeredUniformCubeMeasure 2 1).prod (centeredUniformCubeMeasure 2 (1 / 2))) =
      1 / 288) ∧
      (∫ p : (Fin 2 → ℝ) × (Fin 2 → ℝ),
          Matrix.trace (rankOnePerturb (fun _ ↦ 1) p.1 * rankOnePerturb (fun _ ↦ 1) p.2)
          ∂((centeredUniformCubeMeasure 2 (1 / 2)).prod
            (centeredUniformCubeMeasure 2 (1 / 2))) =
        1 / 1152) ∧
      (1 / 288 : ℝ) ≠ 1 / 1152 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [integral_trace_rankOnePerturb_mul 2 (fun _ ↦ 1) (fun _ ↦ 1) (by norm_num) (by norm_num)]
    norm_num
  · rw [integral_trace_rankOnePerturb_mul 2 (fun _ ↦ 1) (fun _ ↦ 1) (by norm_num) (by norm_num)]
    norm_num

end Examples

end PaperLib.ProbabilityTheory
