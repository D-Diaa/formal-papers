module

public import PaperLib.Analysis.MvPolynomial.FischerInner.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.RingTheory.MvPolynomial.Harmonic

import PaperLib.Analysis.MvPolynomial.FischerInner.Orthogonal
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Bargmann–Fock Complex Gaussian Realization and Separating Witnesses

This module develops the Bargmann–Fock complex Gaussian integral realization of the
Fischer–Bombieri inner product together with explicit separating witnesses on `Fin 2` over `ℝ`:
1. **Bargmann–Fock complex Gaussian realization**: the product standard proper complex Gaussian
   probability measure `MvPolynomial.bargmannFockMeasure σ`, identification with
   `properComplexGaussianMeasure 0 1`, `MemLp` integrability of polynomial evaluations, monomial
   factorial moments, and the Bargmann–Fock isometry
   `∫ z, star (eval z p) * eval z q ∂bargmannFockMeasure σ = fischerInner p q`.
2. **Separating witnesses on `Fin 2` over `ℝ`**: explicit degree-`2` witnesses
   `MvPolynomial.fischerWitnessNormSq` (`X_0^2 + X_1^2`) and
   `MvPolynomial.fischerWitnessHarmonic` (`X_0^2 - X_1^2`) demonstrating strict separation between
   the Fischer and `ℓ^2` norms and nontrivial harmonic–`normSq` orthogonality
   (`MvPolynomial.exists_fischerWitness_finTwo`).

## Main declarations

- `MvPolynomial.bargmannFockMeasure`,
  `MvPolynomial.bargmannFockMeasure_eq_properComplexGaussianMeasure`,
  `MvPolynomial.memLp_eval_bargmannFockMeasure`,
  `MvPolynomial.integrable_star_eval_mul_eval_bargmannFockMeasure`,
  `MvPolynomial.integral_star_eval_monomial_mul_bargmannFockMeasure`,
  `MvPolynomial.integral_star_eval_mul_eval_bargmannFockMeasure`,
  `MvPolynomial.integral_norm_eval_sq_bargmannFockMeasure`,
  `MvPolynomial.integral_star_eval_mul_eval_properComplexGaussianMeasure`,
  `MvPolynomial.integral_norm_eval_sq_properComplexGaussianMeasure`
- `MvPolynomial.fischerWitnessNormSq`, `MvPolynomial.fischerWitnessHarmonic`,
  `MvPolynomial.fischerNorm_fischerWitnessNormSq_sq`,
  `MvPolynomial.fischerWitnessHarmonic_mem_harmonicSubmodule`,
  `MvPolynomial.fischerInner_fischerWitnessHarmonic_fischerWitnessNormSq`,
  `MvPolynomial.exists_fischerWitness_finTwo`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal ComplexOrder

namespace MvPolynomial

/-! ### 6. Bargmann–Fock Complex Gaussian Integral Realization -/

section BargmannFock

/-- The Bargmann–Fock standard proper complex Gaussian probability measure `γ_σ` on `σ → ℂ`,
defined as the product of the one-variable standard proper complex Gaussian law (no `[DecidableEq]`
required). -/
noncomputable def bargmannFockMeasure (σ : Type*) [Fintype σ] : Measure (σ → ℂ) :=
  Measure.pi fun _ : σ ↦ (properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map (fun w ↦ w 0)

/-- Definitional expansion of `bargmannFockMeasure` as a product measure over `σ`. -/
theorem bargmannFockMeasure_def (σ : Type*) [Fintype σ] :
    bargmannFockMeasure σ =
      Measure.pi fun _ : σ ↦
        (properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map (fun w ↦ w 0) := rfl

private noncomputable def stdComplexGaussian1 : Measure ℂ :=
  (properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map (fun w ↦ w 0)

private instance : IsProbabilityMeasure stdComplexGaussian1 := by
  unfold stdComplexGaussian1; infer_instance

/-- `bargmannFockMeasure σ` is a Borel probability measure on `σ → ℂ`. -/
instance instIsProbabilityMeasureBargmannFockMeasure (σ : Type*) [Fintype σ] :
    IsProbabilityMeasure (bargmannFockMeasure σ) := by
  change IsProbabilityMeasure (Measure.pi fun _ : σ ↦ stdComplexGaussian1); infer_instance

/-- When `[DecidableEq σ]` holds, `bargmannFockMeasure σ = properComplexGaussianMeasure 0 1`. -/
theorem bargmannFockMeasure_eq_properComplexGaussianMeasure (σ : Type*) [Fintype σ]
    [DecidableEq σ] :
    bargmannFockMeasure σ = properComplexGaussianMeasure (0 : σ → ℂ) (1 : Matrix σ σ ℂ) := by
  let P := properComplexGaussianMeasure (0 : σ → ℂ) (1 : Matrix σ σ ℂ)
  have h1 : (1 : Matrix σ σ ℂ).PosSemidef := Matrix.PosSemidef.one
  have hS : (complexGaussianRealCovariance (1 : Matrix σ σ ℂ)).PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff _).2 h1
  have hlaw_each (i : σ) : HasLaw (fun z : σ → ℂ ↦ z i)
      ((properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map (fun w ↦ w 0)) P := by
    refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
    have hc := map_comp_properComplexGaussianMeasure (0 : σ → ℂ) h1 (fun _ : Fin 1 ↦ i)
    have hsub : (1 : Matrix σ σ ℂ).submatrix (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ i) = 1 := by
      ext a b; fin_cases a; fin_cases b; simp
    rw [show (0 : σ → ℂ) ∘ (fun _ : Fin 1 ↦ i) = 0 from rfl, hsub] at hc
    rw [← hc, Measure.map_map (measurable_pi_apply 0) (by fun_prop)]; rfl
  let μ := multivariateGaussian (complexToRealEuclidean σ 0)
    (complexGaussianRealCovariance (1 : Matrix σ σ ℂ))
  let X : σ → Bool → EuclideanSpace ℝ (σ ⊕ σ) → ℝ :=
    fun i b x ↦ bif b then x (Sum.inr i) else x (Sum.inl i)
  have hX_gauss : HasGaussianLaw (fun x i b ↦ X i b x) μ := by
    let L : EuclideanSpace ℝ (σ ⊕ σ) →L[ℝ] (σ → Bool → ℝ) :=
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun b ↦
        bif b then EuclideanSpace.proj (Sum.inr i) else EuclideanSpace.proj (Sum.inl i)
    convert (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun L using 1; ext x i b; cases b <;> rfl
  have hX_ind : iIndepFun (fun i x b ↦ X i b x) μ := by
    refine hX_gauss.iIndepFun_of_covariance_eval fun i j hij b c ↦ ?_
    cases b <;> cases c
    · simpa [X, μ, Matrix.one_apply, hij] using covariance_eval_multivariateGaussian
        (μ := complexToRealEuclidean σ 0) hS (Sum.inl i) (Sum.inl j)
    · simpa [X, μ, Matrix.one_apply, hij] using covariance_eval_multivariateGaussian
        (μ := complexToRealEuclidean σ 0) hS (Sum.inl i) (Sum.inr j)
    · simpa [X, μ, Matrix.one_apply, hij] using covariance_eval_multivariateGaussian
        (μ := complexToRealEuclidean σ 0) hS (Sum.inr i) (Sum.inl j)
    · simpa [X, μ, Matrix.one_apply, hij] using covariance_eval_multivariateGaussian
        (μ := complexToRealEuclidean σ 0) hS (Sum.inr i) (Sum.inr j)
  let combine : (Bool → ℝ) → ℂ := fun u ↦ (u false : ℂ) + (u true : ℂ) * Complex.I
  have hind_μ : iIndepFun (fun i x ↦ combine (fun b ↦ X i b x)) μ :=
    hX_ind.comp (fun _ ↦ combine) (fun _ ↦ by fun_prop)
  have hlaw_μ (i : σ) : HasLaw (fun x ↦ combine (fun b ↦ X i b x))
      ((properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map (fun w ↦ w 0)) μ := by
    rw [show (fun x ↦ combine (fun b ↦ X i b x)) =
      (fun z : σ → ℂ ↦ z i) ∘ (complexToRealEuclidean σ).symm by
        ext x; simp [combine, X, complexToRealEuclidean_symm_apply]]
    refine ⟨((measurable_pi_apply i).comp
      (complexToRealEuclidean σ).symm.continuous.measurable).aemeasurable, ?_⟩
    rw [← Measure.map_map (measurable_pi_apply i)
      (complexToRealEuclidean σ).symm.continuous.measurable,
      ← properComplexGaussianMeasure_def (0 : σ → ℂ) (1 : Matrix σ σ ℂ)]
    exact (hlaw_each i).map_eq
  have hpi := (hind_μ.hasLaw_pi hlaw_μ).map_eq
  rw [show (fun x i ↦ combine (fun b ↦ X i b x)) = (complexToRealEuclidean σ).symm by
    ext x i; simp [combine, X, complexToRealEuclidean_symm_apply]] at hpi
  exact hpi.symm.trans (properComplexGaussianMeasure_def (0 : σ → ℂ) (1 : Matrix σ σ ℂ)).symm

private lemma memLp_id_stdComplexGaussian1 (k : ℝ≥0∞) (hk : k ≠ ⊤) :
    MemLp (fun w : ℂ ↦ w) k stdComplexGaussian1 := by
  unfold stdComplexGaussian1
  exact (memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_pi_apply (0 : Fin 1)).aemeasurable).mpr
    (memLp_apply_properComplexGaussianMeasure 0 1 0 k hk)

private lemma memLp_coord_bargmannFockMeasure {σ : Type*} [Fintype σ] (i : σ)
    (k : ℝ≥0∞) (hk : k ≠ ⊤) : MemLp (fun z : σ → ℂ ↦ z i) k (bargmannFockMeasure σ) :=
  (memLp_id_stdComplexGaussian1 k hk).comp_measurePreserving
    (MeasureTheory.measurePreserving_eval (fun _ : σ ↦ stdComplexGaussian1) i)

/-- Every `p : MvPolynomial σ ℂ` evaluates to an `L^k` function under `bargmannFockMeasure σ`
for all `k ≠ ⊤`. -/
theorem memLp_eval_bargmannFockMeasure {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ ℂ) {k : ℝ≥0∞} (hk : k ≠ ⊤) :
    MemLp (fun z : σ → ℂ ↦ eval z p) k (bargmannFockMeasure σ) := by
  induction p using MvPolynomial.induction_on generalizing k with
  | C a => simpa only [eval_C] using memLp_const a
  | add p q hp hq => convert (hp hk).add (hq hk) using 1; ext z; exact map_add (eval z) p q
  | mul_X p i hp =>
    have h2k : 2 * k ≠ ⊤ := ENNReal.mul_ne_top (by simp) hk
    have hholder : ENNReal.HolderTriple (2 * k) (2 * k) k := ⟨by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← two_mul,
          ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩
    simpa only [map_mul, eval_X] using
      (hp h2k).fun_mul (memLp_coord_bargmannFockMeasure i (2 * k) h2k) (hpqr := hholder)

/-- Pointwise Hermitian products `z ↦ star (eval z p) * eval z q` are Bochner integrable against
`bargmannFockMeasure σ`. -/
theorem integrable_star_eval_mul_eval_bargmannFockMeasure {σ : Type*} [Fintype σ]
    (p q : MvPolynomial σ ℂ) :
    Integrable (fun z : σ → ℂ ↦ star (eval z p) * eval z q) (bargmannFockMeasure σ) :=
  (memLp_eval_bargmannFockMeasure p (k := 2) (by simp)).star.integrable_mul
    (memLp_eval_bargmannFockMeasure q (k := 2) (by simp))

private lemma integral_conj_pow_mul_pow_stdComplexGaussian1 (a b : ℕ) :
    (∫ w : ℂ, star w ^ a * w ^ b ∂stdComplexGaussian1) =
      if a = b then (a.factorial : ℂ) else 0 := by
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]
    rw [show (fun w : ℂ ↦ star w ^ a * w ^ a) = fun w ↦ (((‖w‖ ^ 2) ^ a : ℝ) : ℂ) by
      ext w; rw [← mul_pow, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.ofReal_pow], integral_complex_ofReal]; congr 1
    unfold stdComplexGaussian1
    rw [integral_map (measurable_pi_apply (0 : Fin 1)).aemeasurable (by fun_prop)]
    have hmod := map_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin 1 → ℂ) Matrix.PosSemidef.one 0
    simp only [Pi.zero_apply, sub_zero, Matrix.one_apply_eq, Complex.one_re, one_mul,
      Measure.map_id'] at hmod
    have hmeas_ns : Measurable (fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ 2) :=
      (continuous_norm.comp (continuous_apply (0 : Fin 1))).pow 2 |>.measurable
    rw [show (∫ z : Fin 1 → ℂ, (‖z 0‖ ^ 2) ^ a ∂properComplexGaussianMeasure 0 1) =
      ∫ x : ℝ, x ^ a ∂expMeasure 1 by
        rw [← hmod, integral_map hmeas_ns.aemeasurable (continuous_pow a).aestronglyMeasurable],
      integral_pow_expMeasure one_pos a, one_pow, div_one]
  · simp only [hab, ↓reduceIte]
    let θ : ℝ := Real.pi / ((b : ℝ) - (a : ℝ))
    let u : ℂ := Complex.exp (θ * Complex.I)
    have hrot_vec := properComplexGaussianMeasure_centered_rotation
      (1 : Matrix (Fin 1) (Fin 1) ℂ) (Complex.norm_exp_ofReal_mul_I θ)
    have hrot1 : stdComplexGaussian1.map (fun w : ℂ ↦ u * w) = stdComplexGaussian1 := by
      unfold stdComplexGaussian1
      rw [Measure.map_map (measurable_const_mul u) (measurable_pi_apply (0 : Fin 1)),
        show ((fun w : ℂ ↦ u * w) ∘ fun w : Fin 1 → ℂ ↦ w 0) =
          (fun w : Fin 1 → ℂ ↦ w 0) ∘ (fun z : Fin 1 → ℂ ↦ u • z) from rfl,
        ← Measure.map_map (measurable_pi_apply (0 : Fin 1)) (by fun_prop), hrot_vec]
    let g : ℂ → ℂ := fun w ↦ star w ^ a * w ^ b
    have hg : AEStronglyMeasurable g (stdComplexGaussian1.map (fun w ↦ u * w)) :=
      (by fun_prop : Continuous g).aestronglyMeasurable
    set I_val := ∫ w : ℂ, g w ∂stdComplexGaussian1
    have hI_eq : star u ^ a * u ^ b * I_val = I_val :=
      calc star u ^ a * u ^ b * I_val
          = ∫ w : ℂ, star u ^ a * u ^ b * g w ∂stdComplexGaussian1 := (integral_const_mul _ _).symm
        _ = ∫ w : ℂ, g (u * w) ∂stdComplexGaussian1 := by
              congr 1; ext w; simp only [g, star_mul', mul_pow]; ring
        _ = ∫ w : ℂ, g w ∂(stdComplexGaussian1.map (fun w ↦ u * w)) :=
              (integral_map (measurable_const_mul u).aemeasurable hg).symm
        _ = I_val := by rw [hrot1]
    have hba_ne : (b : ℝ) - (a : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_injective.ne (Ne.symm hab))
    have hfactor : star u ^ a * u ^ b = -1 := by
      have hcalc : (-(a : ℝ) + (b : ℝ)) * θ = Real.pi := by dsimp [θ]; field_simp [hba_ne]; ring
      rw [show star u = Complex.exp (-θ * Complex.I) by
        simp [u, ← Complex.exp_conj, Complex.conj_ofReal],
        ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
        show (a : ℂ) * (-↑θ * Complex.I) + (b : ℂ) * (↑θ * Complex.I) = Real.pi * Complex.I by
          rw [← hcalc]; push_cast; ring, Complex.exp_pi_mul_I]
    rw [hfactor] at hI_eq; linear_combination -hI_eq / 2

/-- **Bargmann–Fock monomial orthogonality and factorial moments**:
`∫ z, conj (z^α) * z^β dγ_σ(z) = α!` if `α = β`, and `0` otherwise. -/
theorem integral_star_eval_monomial_mul_bargmannFockMeasure {σ : Type*} [Fintype σ]
    [DecidableEq σ] (α β : σ →₀ ℕ) :
    (∫ z, star (eval z (monomial α 1)) * eval z (monomial β 1) ∂bargmannFockMeasure σ) =
      if α = β then (multiFactorial α : ℂ) else 0 := by
  simp_rw [show ∀ z : σ → ℂ, star (eval z (monomial α 1)) * eval z (monomial β 1) =
    ∏ i : σ, (star (z i) ^ (α i) * (z i) ^ (β i)) from fun z ↦ by
      simp only [eval_monomial, one_mul, α.prod_fintype _ (fun _ ↦ pow_zero _),
        β.prod_fintype _ (fun _ ↦ pow_zero _), star_prod, star_pow, Finset.prod_mul_distrib]]
  change (∫ z : σ → ℂ, ∏ i : σ, (star (z i) ^ (α i) * (z i) ^ (β i))
    ∂Measure.pi (fun _ : σ ↦ stdComplexGaussian1)) = _
  rw [integral_fintype_prod_eq_prod (f := fun i w ↦ star w ^ (α i) * w ^ (β i))]
  simp_rw [integral_conj_pow_mul_pow_stdComplexGaussian1]
  by_cases hαβ : α = β
  · subst hαβ
    rw [ite_eq_left rfl, multiFactorial_def, α.prod_fintype _ (fun _ ↦ Nat.factorial_zero),
      Nat.cast_prod]
    exact Finset.prod_congr rfl fun _ _ ↦ ite_eq_left rfl
  · rw [ite_eq_right hαβ]
    obtain ⟨i, hi⟩ : ∃ i : σ, α i ≠ β i := by by_contra! h; exact hαβ (Finsupp.ext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- **Bargmann–Fock inner-product identity**:
`∫ z, star (eval z p) * eval z q ∂bargmannFockMeasure σ = fischerInner p q`. -/
theorem integral_star_eval_mul_eval_bargmannFockMeasure {σ : Type*} [Fintype σ]
    (p q : MvPolynomial σ ℂ) :
    (∫ z, star (eval z p) * eval z q ∂bargmannFockMeasure σ) = fischerInner p q := by
  classical
  refine MvPolynomial.induction_on' p (fun α a ↦ ?_) (fun p₁ p₂ hp₁ hp₂ ↦ ?_)
  · refine MvPolynomial.induction_on' q (fun β b ↦ ?_) (fun q₁ q₂ hq₁ hq₂ ↦ ?_)
    · simp_rw [show ∀ z : σ → ℂ, star (eval z (monomial α a)) * eval z (monomial β b) =
        (star a * b) * (star (eval z (monomial α 1)) * eval z (monomial β 1)) from fun z ↦ by
          rw [show monomial α a = C a * monomial α 1 by rw [C_mul_monomial, mul_one],
            show monomial β b = C b * monomial β 1 by rw [C_mul_monomial, mul_one],
            map_mul, map_mul, eval_C, eval_C, star_mul']; ring]
      rw [integral_const_mul, integral_star_eval_monomial_mul_bargmannFockMeasure,
        fischerInner_monomial]
      split_ifs <;> ring
    · simp_rw [show ∀ z : σ → ℂ, star (eval z (monomial α a)) * eval z (q₁ + q₂) =
        star (eval z (monomial α a)) * eval z q₁ + star (eval z (monomial α a)) * eval z q₂
        from fun _ ↦ by rw [map_add, mul_add]]
      rw [integral_add (integrable_star_eval_mul_eval_bargmannFockMeasure _ q₁)
        (integrable_star_eval_mul_eval_bargmannFockMeasure _ q₂), hq₁, hq₂, fischerInner_add_right]
  · simp_rw [show ∀ z : σ → ℂ, star (eval z (p₁ + p₂)) * eval z q =
      star (eval z p₁) * eval z q + star (eval z p₂) * eval z q
      from fun _ ↦ by rw [map_add, star_add, add_mul]]
    rw [integral_add (integrable_star_eval_mul_eval_bargmannFockMeasure p₁ q)
      (integrable_star_eval_mul_eval_bargmannFockMeasure p₂ q), hp₁, hp₂, fischerInner_add_left]

/-- **Bargmann–Fock norm identity**:
`∫ z, ‖eval z p‖ ^ 2 ∂bargmannFockMeasure σ = fischerNorm p ^ 2`. -/
theorem integral_norm_eval_sq_bargmannFockMeasure {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ ℂ) :
    (∫ z, ‖eval z p‖ ^ 2 ∂bargmannFockMeasure σ) = fischerNorm p ^ 2 := by
  apply Complex.ofReal_injective; rw [← integral_complex_ofReal]
  rw [show (fun z : σ → ℂ ↦ ((‖eval z p‖ ^ 2 : ℝ) : ℂ)) = fun z ↦ star (eval z p) * eval z p by
    ext z; rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow],
    integral_star_eval_mul_eval_bargmannFockMeasure, fischerInner_self_eq_fischerNorm_sq,
    RCLike.ofReal_eq_complex_ofReal]

/-- Bargmann–Fock inner-product identity directly on `properComplexGaussianMeasure 0 1`. -/
theorem integral_star_eval_mul_eval_properComplexGaussianMeasure {σ : Type*} [Fintype σ]
    [DecidableEq σ] (p q : MvPolynomial σ ℂ) :
    (∫ z, star (eval z p) * eval z q
      ∂properComplexGaussianMeasure (0 : σ → ℂ) (1 : Matrix σ σ ℂ)) = fischerInner p q := by
  rw [← bargmannFockMeasure_eq_properComplexGaussianMeasure,
    integral_star_eval_mul_eval_bargmannFockMeasure]

/-- Bargmann–Fock norm identity directly on `properComplexGaussianMeasure 0 1`. -/
theorem integral_norm_eval_sq_properComplexGaussianMeasure {σ : Type*} [Fintype σ]
    [DecidableEq σ] (p : MvPolynomial σ ℂ) :
    (∫ z, ‖eval z p‖ ^ 2
      ∂properComplexGaussianMeasure (0 : σ → ℂ) (1 : Matrix σ σ ℂ)) = fischerNorm p ^ 2 := by
  rw [← bargmannFockMeasure_eq_properComplexGaussianMeasure,
    integral_norm_eval_sq_bargmannFockMeasure]

end BargmannFock

/-! ### 7. Separating Witnesses on `Fin 2` over `ℝ` -/

section Witnesses

/-- Squared-radius witness `p = X_0^2 + X_1^2` on `Fin 2` over `ℝ`. -/
noncomputable def fischerWitnessNormSq : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + X 1 ^ 2

/-- Harmonic degree-`2` witness `h = X_0^2 - X_1^2` on `Fin 2` over `ℝ`. -/
noncomputable def fischerWitnessHarmonic : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 - X 1 ^ 2

/-- `fischerWitnessNormSq` equals `normSq (Fin 2) ℝ`. -/
theorem fischerWitnessNormSq_eq_normSq : fischerWitnessNormSq = normSq (Fin 2) ℝ := by
  rw [fischerWitnessNormSq, normSq_def, Fin.sum_univ_two]

/-- On `ℝ[X_0, X_1]`, `‖X_0^2 + X_1^2‖_F ^ 2 = 4`, strictly exceeding `1^2 + 1^2 = 2`. -/
theorem fischerNorm_fischerWitnessNormSq_sq :
    fischerNorm fischerWitnessNormSq ^ 2 = 4 ∧
      (∑ α ∈ fischerWitnessNormSq.support, ‖fischerWitnessNormSq.coeff α‖ ^ 2) = 2 := by
  have hm0 : (X 0 ^ 2 : MvPolynomial (Fin 2) ℝ) = monomial (Finsupp.single 0 2) 1 :=
    X_pow_eq_monomial
  have hm1 : (X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) = monomial (Finsupp.single 1 2) 1 :=
    X_pow_eq_monomial
  have hne : (Finsupp.single (0 : Fin 2) 2) ≠ Finsupp.single 1 2 := fun h ↦ by
    simpa using DFunLike.congr_fun h 0
  refine ⟨?_, ?_⟩
  · rw [fischerNorm_sq_eq_re_fischerInner, fischerWitnessNormSq, hm0, hm1,
      fischerInner_add_left, fischerInner_add_right, fischerInner_add_right]
    simp [fischerInner_monomial, hne, hne.symm]; norm_num
  · have hsupp : fischerWitnessNormSq.support =
        {Finsupp.single (0 : Fin 2) 2, Finsupp.single (1 : Fin 2) 2} := by
      ext α
      simp only [fischerWitnessNormSq, hm0, hm1, mem_support_iff, AddMonoidAlgebra.coeff_add,
        Finset.mem_insert, Finset.mem_singleton]
      rcases eq_or_ne α (Finsupp.single 0 2) with rfl | h0
      · simp [coeff_monomial, hne.symm]
      · rcases eq_or_ne α (Finsupp.single 1 2) with rfl | h1
        · simp [coeff_monomial, hne]
        · simp [coeff_monomial, Ne.symm h0, Ne.symm h1, h0, h1]
    rw [hsupp, Finset.sum_pair hne]
    simp [fischerWitnessNormSq, hm0, hm1, coeff_monomial, hne, hne.symm]; norm_num

/-- `h = X_0^2 - X_1^2` is nonzero and belongs to `harmonicSubmodule (Fin 2) ℝ 2`. -/
theorem fischerWitnessHarmonic_mem_harmonicSubmodule :
    fischerWitnessHarmonic ≠ 0 ∧ fischerWitnessHarmonic ∈ harmonicSubmodule (Fin 2) ℝ 2 := by
  refine ⟨fun h ↦ by simpa [fischerWitnessHarmonic] using congrArg (eval ![1, 0]) h,
    mem_harmonicSubmodule_iff.mpr ⟨((isHomogeneous_X ℝ (0 : Fin 2)).pow 2).sub
      ((isHomogeneous_X ℝ (1 : Fin 2)).pow 2), ?_⟩⟩
  have h2 : ∀ i : Fin 2, pderiv i (2 : MvPolynomial (Fin 2) ℝ) = 0 :=
    fun i ↦ by simpa using (pderiv i).map_natCast 2
  rw [fischerWitnessHarmonic, map_sub, laplacian_apply, laplacian_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]; simp [h2]

/-- `h = X_0^2 - X_1^2` and `p = X_0^2 + X_1^2` are Fischer-orthogonal (`⟨h, p⟩_F = 0`). -/
@[simp, grind =] theorem fischerInner_fischerWitnessHarmonic_fischerWitnessNormSq :
    fischerInner fischerWitnessHarmonic fischerWitnessNormSq = 0 := by
  rw [show fischerWitnessNormSq = normSq (Fin 2) ℝ * 1 by
    rw [mul_one, fischerWitnessNormSq_eq_normSq]]
  exact fischerInner_eq_zero_of_mem_harmonicSubmodule_normSq_mul
    fischerWitnessHarmonic_mem_harmonicSubmodule.2 1

/-- Combined non-vacuity and separation witness on `Fin 2` over `ℝ`. -/
theorem exists_fischerWitness_finTwo :
    ∃ p h : MvPolynomial (Fin 2) ℝ,
      p ∈ (homogeneousSubmodule (Fin 2) ℝ 0).map (LinearMap.mulLeft ℝ (normSq (Fin 2) ℝ)) ∧
        p ≠ 0 ∧ h ∈ harmonicSubmodule (Fin 2) ℝ 2 ∧ h ≠ 0 ∧
        fischerInner h p = 0 ∧
        (∑ α ∈ p.support, ‖p.coeff α‖ ^ 2) < fischerNorm p ^ 2 := by
  refine ⟨fischerWitnessNormSq, fischerWitnessHarmonic,
    ⟨1, (mem_homogeneousSubmodule 0 1).mpr (isHomogeneous_one (Fin 2) ℝ),
      by rw [LinearMap.mulLeft_apply, mul_one, fischerWitnessNormSq_eq_normSq]⟩,
    fischerWitnessNormSq_eq_normSq ▸ normSq_ne_zero (Fin 2) ℝ,
    fischerWitnessHarmonic_mem_harmonicSubmodule.2,
    fischerWitnessHarmonic_mem_harmonicSubmodule.1,
    fischerInner_fischerWitnessHarmonic_fischerWitnessNormSq, ?_⟩
  rw [fischerNorm_fischerWitnessNormSq_sq.1, fischerNorm_fischerWitnessNormSq_sq.2]; norm_num

end Witnesses
end MvPolynomial
