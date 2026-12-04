module

public import PaperLib.Probability.Distributions.HermiteCovariance
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Basis

import PaperLib.Probability.Malliavin.IsonormalChaos.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Parseval
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Multivariate Gaussian Hermite Chaos Covariance Expansion

Normalized multi-index Gaussian Hermite coefficients on `(ι → ℝ, γ^ι)` (`γ = gaussianReal 0 1`),
Parseval identities, tensor products of correlated bivariate standard Gaussian measures on
`(ι → ℝ × ℝ)`, diagonal inner-product orthogonality for pulled-back `TauCeti.gaussianHermitePiBasis`
vectors, unconditional multivariate Hermite chaos expectation and covariance expansions, `HasLaw`
transfer (including independent standard Gaussian vectors in Euclidean spaces), multivariate
contraction bounds, and positive/sharpness witnesses.

## Main declarations

- **Normalized multi-index Hermite coefficients & Parseval**:
  `ProbabilityTheory.mvGaussianHermiteCoeff`, `mvGaussianHermiteCoeff_zero_index`,
  `mvGaussianHermiteCoeff_zero_fun`, `mvGaussianHermiteCoeff_neg`,
  `mvGaussianHermiteCoeff_smul`, `mvGaussianHermiteCoeff_const`,
  `mvGaussianHermiteCoeff_add`, `mvGaussianHermiteCoeff_add_of_memLp`,
  `mvGaussianHermiteCoeff_prod`, `mvGaussianHermiteCoeff_hermite_prod`,
  `mvGaussianHermiteCoeff_normalizedHermite_prod`,
  `mvGaussianHermiteCoeff_eq_zero_of_even_odd_sum`,
  `repr_toLp_eq_mvGaussianHermiteCoeff`, `hasSum_toLp_mvGaussianHermite`,
  `summable_mvGaussianHermiteCoeff_sq`, `tsum_mvGaussianHermiteCoeff_sq`,
  `hasSum_mvGaussianHermiteCoeff_mul`, `tsum_mvGaussianHermiteCoeff_mul`,
  `summable_ne_zero_mvGaussianHermiteCoeff_sq`, `tsum_ne_zero_mvGaussianHermiteCoeff_sq`.
- **Tensor bivariate Gaussian law & diagonal orthogonality**:
  `ProbabilityTheory.tensorBivariateStdGaussian`, `tensorBivariateStdGaussian_zero`,
  `map_fst_tensorBivariateStdGaussian`, `measurePreserving_fst_tensorBivariateStdGaussian`,
  `map_snd_tensorBivariateStdGaussian`, `measurePreserving_snd_tensorBivariateStdGaussian`,
  `measurePreserving_eval_tensorBivariateStdGaussian`,
  `iIndepFun_eval_tensorBivariateStdGaussian`,
  `HasLaw.hasLaw_tensorBivariateStdGaussian_of_iIndepFun`,
  `inner_compMeasurePreserving_gaussianHermitePiBasis`.
- **Unconditional multivariate Hermite chaos covariance expansion**:
  `ProbabilityTheory.hasSum_mvGaussianHermiteCoeff_mul_prod_pow`,
  `summable_mvGaussianHermiteCoeff_mul_prod_pow`,
  `integral_mul_tensorBivariateStdGaussian_eq_tsum`,
  `hasSum_covariance_tensorBivariateStdGaussian`,
  `covariance_tensorBivariateStdGaussian_eq_tsum`,
  `HasLaw.hasSum_mvGaussianHermiteCoeff_mul_prod_pow`,
  `HasLaw.integral_mul_eq_tsum_mvGaussianHermiteCoeff`,
  `HasLaw.hasSum_covariance_mvGaussianHermiteCoeff`,
  `HasLaw.covariance_eq_tsum_mvGaussianHermiteCoeff`.
- **Concrete Euclidean inner-product realization**:
  `ProbabilityTheory.hasLaw_pair_inner_tensorBivariateStdGaussian`,
  `hasSum_mvGaussianHermiteCoeff_inner_stdGaussian`,
  `integral_mul_inner_stdGaussian_eq_tsum`, `covariance_inner_stdGaussian_eq_tsum`,
  `hasLaw_pair_inner_pi_stdGaussian`, `hasSum_mvGaussianHermiteCoeff_pi_inner_stdGaussian`,
  `integral_mul_pi_inner_stdGaussian_eq_tsum`, `covariance_pi_inner_stdGaussian_eq_tsum`.
- **Multivariate contraction bounds & witnesses**:
  `abs_covariance_tensorBivariateStdGaussian_le_of_vanishing`,
  `abs_covariance_tensorBivariateStdGaussian_le`,
  `abs_covariance_tensorBivariateStdGaussian_le_sq_of_even`,
  `finTwo_witness_mvGaussianHermiteCoeff`, `integral_mul_finTwo_witness_eq`,
  `covariance_finTwo_witness_eq`, `integral_mul_finTwo_inner_pi_stdGaussian_witness`,
  `covariance_finTwo_even_prod_eq`,
  `not_map_snd_tensorBivariateStdGaussian_of_one_lt_abs`,
  `not_chaos_expansion_tensorBivariateStdGaussian_of_one_lt_abs`,
  `not_exists_measure_chaos_identity_of_one_lt_abs`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

local notation "γ^[" ι "]" => Measure.pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))

private lemma hasSum_ne_zero_of_hasSum {κ : Type*} {φ : κ → ℝ} [Zero κ] {s : ℝ}
    (h : HasSum φ s) : HasSum (fun a : {a : κ // a ≠ 0} ↦ φ a.1) (s - φ 0) := by
  classical
  have hite : HasSum (fun a : κ ↦ ite (a = 0) 0 (φ a)) (s - φ 0) := hasSum_ite_sub_hasSum h 0
  refine (hasSum_subtype_iff_indicator (s := ({0} : Set κ)ᶜ)).mpr ?_
  refine hite.congr_fun fun a ↦ ?_
  by_cases ha : a = 0 <;> simp [ha]

/-! ### 1. Normalized Multi-Index Gaussian Hermite Coefficients and Parseval -/

section MvHermiteCoeff

variable {ι : Type*} [Fintype ι]

/-- The normalized multi-index probabilists' Gaussian Hermite coefficient
`c_α(f) = ∫ x, f(x) * ∏ i, (H_{α i}(x i) / √((α i)!)) ∂γ^ι` of `f : (ι → ℝ) → ℝ`. -/
def mvGaussianHermiteCoeff (f : (ι → ℝ) → ℝ) (α : ι → ℕ) : ℝ :=
  ∫ x : ι → ℝ,
    f x * ∏ i : ι, (aeval (x i) (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ))
    ∂γ^[ι]

lemma mvGaussianHermiteCoeff_def (f : (ι → ℝ) → ℝ) :
    mvGaussianHermiteCoeff f = fun α ↦
      ∫ x : ι → ℝ,
        f x * ∏ i : ι, (aeval (x i) (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ))
        ∂γ^[ι] := rfl

@[grind =]
lemma mvGaussianHermiteCoeff_apply (f : (ι → ℝ) → ℝ) (α : ι → ℕ) :
    mvGaussianHermiteCoeff f α =
      ∫ x : ι → ℝ,
        f x * ∏ i : ι, (aeval (x i) (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ))
        ∂γ^[ι] := rfl

/-- Functions agreeing `γ^ι`-almost everywhere have identical multi-index Hermite coefficients. -/
theorem mvGaussianHermiteCoeff_congr_ae {f g : (ι → ℝ) → ℝ} (hfg : f =ᵐ[γ^[ι]] g) (α : ι → ℕ) :
    mvGaussianHermiteCoeff f α = mvGaussianHermiteCoeff g α :=
  integral_congr_ae <| hfg.mono fun _ hx ↦ by dsimp only; rw [hx]

@[simp]
lemma mvGaussianHermiteCoeff_zero_index (f : (ι → ℝ) → ℝ) :
    mvGaussianHermiteCoeff f 0 = ∫ x : ι → ℝ, f x ∂γ^[ι] := by simp [mvGaussianHermiteCoeff_apply]

@[simp]
lemma mvGaussianHermiteCoeff_zero_fun (α : ι → ℕ) :
    mvGaussianHermiteCoeff (0 : (ι → ℝ) → ℝ) α = 0 := by simp [mvGaussianHermiteCoeff_apply]

@[simp]
lemma mvGaussianHermiteCoeff_neg (f : (ι → ℝ) → ℝ) (α : ι → ℕ) :
    mvGaussianHermiteCoeff (-f) α = -mvGaussianHermiteCoeff f α := by
  simp [mvGaussianHermiteCoeff_apply, integral_neg]

@[simp]
lemma mvGaussianHermiteCoeff_smul (c : ℝ) (f : (ι → ℝ) → ℝ) (α : ι → ℕ) :
    mvGaussianHermiteCoeff (c • f) α = c * mvGaussianHermiteCoeff f α := by
  simp [mvGaussianHermiteCoeff_apply, mul_assoc, integral_const_mul]

/-- Factoring the multi-index Hermite coefficient of a product function `x ↦ ∏ i, f i (x i)` into
normalized univariate Gaussian Hermite coefficients. -/
theorem mvGaussianHermiteCoeff_prod (f : ι → ℝ → ℝ) (α : ι → ℕ) :
    mvGaussianHermiteCoeff (fun x ↦ ∏ i, f i (x i)) α =
      ∏ i, gaussianHermiteCoeff (f i) (α i) / Real.sqrt ((α i).factorial : ℝ) := by
  rw [mvGaussianHermiteCoeff_apply]
  have hprod :
      (fun x : ι → ℝ ↦
        (∏ i, f i (x i)) *
          ∏ i, (aeval (x i) (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ))) =
      fun x : ι → ℝ ↦
        ∏ i, ((fun j u ↦ f j u *
          (aeval u (Polynomial.hermite (α j)) / Real.sqrt ((α j).factorial : ℝ))) i (x i)) := by
    ext x; rw [← Finset.prod_mul_distrib]
  rw [hprod, integral_fintype_prod_eq_prod (fun i u ↦ f i u *
    (aeval u (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ)))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [gaussianHermiteCoeff_apply, div_eq_mul_inv, ← integral_mul_const]
  exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by dsimp only; ring

@[simp]
lemma mvGaussianHermiteCoeff_const (c : ℝ) (α : ι → ℕ) :
    mvGaussianHermiteCoeff (fun _ : ι → ℝ ↦ c) α = if α = 0 then c else 0 := by
  have hconst : (fun _ : ι → ℝ ↦ c) = c • (fun x : ι → ℝ ↦ ∏ i : ι, (fun _ _ ↦ (1 : ℝ)) i (x i)) :=
    by ext x; simp
  rw [hconst, mvGaussianHermiteCoeff_smul, mvGaussianHermiteCoeff_prod (fun _ _ ↦ (1 : ℝ)) α]
  have hfac : ∀ i : ι,
      gaussianHermiteCoeff (fun _ : ℝ ↦ (1 : ℝ)) (α i) / Real.sqrt ((α i).factorial : ℝ) =
        if α i = 0 then 1 else 0 := fun i ↦ by
    rw [gaussianHermiteCoeff_const]
    by_cases hi : α i = 0 <;> simp [hi]
  simp_rw [hfac]
  by_cases hα : α = 0
  · subst hα; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hα
    have hi0 : α i ≠ 0 := hi
    have hzero : (∏ j : ι, if α j = 0 then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi0])
    simp [hα, hzero]

/-- Additivity of `mvGaussianHermiteCoeff` under integrability of each weighted term. -/
theorem mvGaussianHermiteCoeff_add {f g : (ι → ℝ) → ℝ} {α : ι → ℕ}
    (hf : Integrable
      (fun x : ι → ℝ ↦ f x *
        ∏ i : ι, (aeval (x i) (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ)))
      γ^[ι])
    (hg : Integrable
      (fun x : ι → ℝ ↦ g x *
        ∏ i : ι, (aeval (x i) (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ)))
      γ^[ι]) :
    mvGaussianHermiteCoeff (f + g) α =
      mvGaussianHermiteCoeff f α + mvGaussianHermiteCoeff g α := by
  rw [mvGaussianHermiteCoeff_apply, mvGaussianHermiteCoeff_apply, mvGaussianHermiteCoeff_apply]
  simpa only [Pi.add_apply, add_mul] using integral_add hf hg

private lemma memLp_two_hermitePi (α : ι → ℕ) :
    MemLp
      (fun x : ι → ℝ ↦
        ∏ i : ι, (aeval (x i) (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ)))
      2 γ^[ι] := by
  refine (Lp.memLp (TauCeti.gaussianHermitePiBasis ℝ ι α)).ae_eq ?_
  filter_upwards [TauCeti.coeFn_gaussianHermitePiBasis ℝ ι α] with x hx
  simpa only [Algebra.algebraMap_self, RingHom.id_apply] using hx

/-- Additivity of `mvGaussianHermiteCoeff` for square-integrable functions on `(ι → ℝ, γ^ι)`. -/
theorem mvGaussianHermiteCoeff_add_of_memLp {f g : (ι → ℝ) → ℝ}
    (hf : MemLp f 2 γ^[ι]) (hg : MemLp g 2 γ^[ι]) (α : ι → ℕ) :
    mvGaussianHermiteCoeff (f + g) α =
      mvGaussianHermiteCoeff f α + mvGaussianHermiteCoeff g α :=
  mvGaussianHermiteCoeff_add (hf.integrable_mul (memLp_two_hermitePi α))
    (hg.integrable_mul (memLp_two_hermitePi α))

/-- Orthogonality of `mvGaussianHermiteCoeff` on unnormalized multi-index Hermite products. -/
@[simp]
theorem mvGaussianHermiteCoeff_hermite_prod (β α : ι → ℕ) :
    mvGaussianHermiteCoeff (fun x : ι → ℝ ↦ ∏ i, aeval (x i) (Polynomial.hermite (β i))) α =
      if β = α then ∏ i, Real.sqrt ((α i).factorial : ℝ) else 0 := by
  rw [mvGaussianHermiteCoeff_prod (fun i u ↦ aeval u (Polynomial.hermite (β i))) α]
  simp_rw [gaussianHermiteCoeff_hermite]
  by_cases hβα : β = α
  · subst hβα
    simp only [↓reduceIte]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hpos : (0 : ℝ) < Real.sqrt ((β i).factorial : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
    calc ((β i).factorial : ℝ) / Real.sqrt ((β i).factorial : ℝ)
        = (Real.sqrt ((β i).factorial : ℝ) * Real.sqrt ((β i).factorial : ℝ)) /
            Real.sqrt ((β i).factorial : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
      _ = Real.sqrt ((β i).factorial : ℝ) := mul_div_cancel_right₀ _ hpos.ne'
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hβα
    simp only [hβα, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Orthonormality of `mvGaussianHermiteCoeff` on normalized multi-index Hermite products. -/
theorem mvGaussianHermiteCoeff_normalizedHermite_prod (β α : ι → ℕ) :
    mvGaussianHermiteCoeff
      (fun x : ι → ℝ ↦
        ∏ i, (aeval (x i) (Polynomial.hermite (β i)) / Real.sqrt ((β i).factorial : ℝ)))
      α = if β = α then 1 else 0 := by
  have hprod :
      (fun x : ι → ℝ ↦
        ∏ i, (aeval (x i) (Polynomial.hermite (β i)) / Real.sqrt ((β i).factorial : ℝ))) =
      (∏ i, (Real.sqrt ((β i).factorial : ℝ))⁻¹) •
        (fun x : ι → ℝ ↦ ∏ i, aeval (x i) (Polynomial.hermite (β i))) := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, Finset.prod_mul_distrib, mul_comm]
  rw [hprod, mvGaussianHermiteCoeff_smul, mvGaussianHermiteCoeff_hermite_prod]
  by_cases hβα : β = α
  · subst hβα
    simp only [↓reduceIte, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
  · simp [hβα]

/-- Every multi-index Hermite coefficient of odd total degree vanishes for an even function on
`ι → ℝ`. -/
theorem mvGaussianHermiteCoeff_eq_zero_of_even_odd_sum {f : (ι → ℝ) → ℝ}
    (hf : ∀ x, f (-x) = f x) {α : ι → ℕ} (hα : Odd (∑ i, α i)) :
    mvGaussianHermiteCoeff f α = 0 := by
  have hmap : γ^[ι].map (fun x : ι → ℝ ↦ -x) = γ^[ι] := by
    have h1 : (gaussianReal 0 1 : Measure ℝ).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 :=
      IsGaussian.map_neg_eq_self (gaussianReal 0 1) (by simp [integral_id_gaussianReal])
    have hfin : ∀ _ : ι, SigmaFinite ((gaussianReal 0 1 : Measure ℝ).map (fun x : ℝ ↦ -x)) :=
      fun _ ↦ by rw [h1]; infer_instance
    rw [show (fun x : ι → ℝ ↦ -x) = fun x i ↦ -x i from rfl,
      Measure.pi_map_pi (fun _ ↦ by fun_prop)]
    simp_rw [h1]
  have hneg_coeff : mvGaussianHermiteCoeff f α = -mvGaussianHermiteCoeff f α := by
    rw [mvGaussianHermiteCoeff_apply]
    nth_rw 1 [← hmap]
    rw [show (fun x : ι → ℝ ↦ -x) = ⇑(MeasurableEquiv.neg (ι → ℝ)) from rfl, integral_map_equiv]
    have hpt :
        (fun x : ι → ℝ ↦
          f (-x) * ∏ i : ι, (aeval (-x i) (Polynomial.hermite (α i)) /
            Real.sqrt ((α i).factorial : ℝ))) =
        fun x : ι → ℝ ↦
          -(f x * ∏ i : ι, (aeval (x i) (Polynomial.hermite (α i)) /
            Real.sqrt ((α i).factorial : ℝ))) := by
      ext x
      simp_rw [hf x, Polynomial.hermite_aeval_neg, div_eq_mul_inv, mul_assoc,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hα.neg_one_pow]
      ring
    simp only [MeasurableEquiv.neg_apply, Pi.neg_apply, hpt, integral_neg]
  linarith

section Parseval

variable {f g : (ι → ℝ) → ℝ}

/-- Identification of `TauCeti.gaussianHermitePiBasis` coordinates with `mvGaussianHermiteCoeff`. -/
theorem repr_toLp_eq_mvGaussianHermiteCoeff (hf : MemLp f 2 γ^[ι]) (α : ι → ℕ) :
    (TauCeti.gaussianHermitePiBasis ℝ ι).repr (hf.toLp f) α = mvGaussianHermiteCoeff f α := by
  rw [TauCeti.gaussianHermitePiBasis_repr_apply, mvGaussianHermiteCoeff_apply]
  refine integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ ?_)
  dsimp only; rw [hx]; simp only [Algebra.algebraMap_self, RingHom.id_apply, mul_comm]

/-- Unconditional `L²(γ^ι)` Hermite chaos reconstruction for `f ∈ L²(γ^ι)`. -/
theorem hasSum_toLp_mvGaussianHermite (hf : MemLp f 2 γ^[ι]) :
    HasSum (fun α : ι → ℕ ↦ mvGaussianHermiteCoeff f α • TauCeti.gaussianHermitePiBasis ℝ ι α)
      (hf.toLp f) := by
  refine ((TauCeti.gaussianHermitePiBasis ℝ ι).hasSum_repr (hf.toLp f)).congr_fun fun α ↦ ?_
  rw [repr_toLp_eq_mvGaussianHermiteCoeff hf α]

/-- Square-summability of normalized multi-index Hermite coefficients for `f ∈ L²(γ^ι)`. -/
theorem summable_mvGaussianHermiteCoeff_sq (hf : MemLp f 2 γ^[ι]) :
    Summable (fun α : ι → ℕ ↦ mvGaussianHermiteCoeff f α ^ 2) := by
  refine (TauCeti.summable_norm_sq_integral_prod_hermite_mul_pi_gaussianReal
    (hf.toLp f)).congr fun α ↦ ?_
  have hr := repr_toLp_eq_mvGaussianHermiteCoeff hf α
  rw [TauCeti.gaussianHermitePiBasis_repr_apply] at hr
  rw [hr, Real.norm_eq_abs, sq_abs]

/-- **Multivariate Parseval second-moment identity**:
`∑' α, c_α(f)² = ∫ x, f(x)² ∂γ^ι`. -/
theorem tsum_mvGaussianHermiteCoeff_sq (hf : MemLp f 2 γ^[ι]) :
    ∑' α : ι → ℕ, mvGaussianHermiteCoeff f α ^ 2 = ∫ x : ι → ℝ, f x ^ 2 ∂γ^[ι] := by
  have hnorm : ‖hf.toLp f‖ ^ 2 = ∫ x : ι → ℝ, f x ^ 2 ∂γ^[ι] := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae
      (hf.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx, Real.norm_eq_abs, sq_abs])
  rw [← hnorm, ← TauCeti.tsum_norm_sq_integral_prod_hermite_mul_pi_gaussianReal (hf.toLp f)]
  refine tsum_congr fun α ↦ ?_
  have hr := repr_toLp_eq_mvGaussianHermiteCoeff hf α
  rw [TauCeti.gaussianHermitePiBasis_repr_apply] at hr
  rw [hr, Real.norm_eq_abs, sq_abs]

/-- **Polarized multivariate Parseval identity** for `f, g ∈ L²(γ^ι)`. -/
theorem hasSum_mvGaussianHermiteCoeff_mul (hf : MemLp f 2 γ^[ι]) (hg : MemLp g 2 γ^[ι]) :
    HasSum (fun α : ι → ℕ ↦ mvGaussianHermiteCoeff f α * mvGaussianHermiteCoeff g α)
      (∫ x : ι → ℝ, f x * g x ∂γ^[ι]) := by
  have hinner : inner ℝ (hg.toLp g) (hf.toLp f) = ∫ x : ι → ℝ, f x * g x ∂γ^[ι] := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    rw [hfx, hgx, RCLike.inner_apply, conj_trivial]
  rw [← hinner]
  refine ((hasSum_toLp_mvGaussianHermite hf).mapL (innerSL ℝ (hg.toLp g))).congr_fun fun α ↦ ?_
  simp only [innerSL_apply_apply, map_smul, smul_eq_mul]
  rw [real_inner_comm, ← HilbertBasis.repr_apply_apply,
    repr_toLp_eq_mvGaussianHermiteCoeff hg α]

/-- `tsum` form of polarized multivariate Parseval for `f, g ∈ L²(γ^ι)`. -/
theorem tsum_mvGaussianHermiteCoeff_mul (hf : MemLp f 2 γ^[ι]) (hg : MemLp g 2 γ^[ι]) :
    ∑' α : ι → ℕ, mvGaussianHermiteCoeff f α * mvGaussianHermiteCoeff g α =
      ∫ x : ι → ℝ, f x * g x ∂γ^[ι] :=
  (hasSum_mvGaussianHermiteCoeff_mul hf hg).tsum_eq

/-- Square-summability of nonzero-index Hermite coefficients of `f ∈ L²(γ^ι)`. -/
theorem summable_ne_zero_mvGaussianHermiteCoeff_sq (hf : MemLp f 2 γ^[ι]) :
    Summable (fun α : {α : ι → ℕ // α ≠ 0} ↦ mvGaussianHermiteCoeff f α.1 ^ 2) :=
  (summable_mvGaussianHermiteCoeff_sq hf).subtype _

/-- **Multivariate Parseval variance identity**:
`∑' α : {α // α ≠ 0}, c_α(f)² = Var[f; γ^ι]`. -/
theorem tsum_ne_zero_mvGaussianHermiteCoeff_sq (hf : MemLp f 2 γ^[ι]) :
    ∑' α : {α : ι → ℕ // α ≠ 0}, mvGaussianHermiteCoeff f α.1 ^ 2 = Var[f; γ^[ι]] := by
  have hsum :
      HasSum (fun α : ι → ℕ ↦ mvGaussianHermiteCoeff f α ^ 2) (∫ x : ι → ℝ, f x ^ 2 ∂γ^[ι]) :=
    (tsum_mvGaussianHermiteCoeff_sq hf) ▸ (summable_mvGaussianHermiteCoeff_sq hf).hasSum
  have hne := hasSum_ne_zero_of_hasSum hsum
  rw [mvGaussianHermiteCoeff_zero_index] at hne
  rw [variance_eq_sub hf]
  exact hne.tsum_eq

end Parseval
end MvHermiteCoeff

/-! ### 2. Tensor Bivariate Standard Gaussian Measure and Diagonal Orthogonality -/

section TensorBivariateGaussian

variable {ι : Type*} [Fintype ι]

/-- The tensor product of correlated standard bivariate Gaussian measures on `ι → ℝ × ℝ` with
coordinatewise correlation profile `ρ : ι → ℝ`. -/
def tensorBivariateStdGaussian (ρ : ι → ℝ) : Measure (ι → ℝ × ℝ) :=
  Measure.pi fun i ↦ bivariateStdGaussian (ρ i)

lemma tensorBivariateStdGaussian_def (ρ : ι → ℝ) :
    tensorBivariateStdGaussian ρ = Measure.pi fun i ↦ bivariateStdGaussian (ρ i) := rfl

instance isProbabilityMeasure_tensorBivariateStdGaussian (ρ : ι → ℝ) :
    IsProbabilityMeasure (tensorBivariateStdGaussian ρ) := by
  rw [tensorBivariateStdGaussian_def]; infer_instance

@[simp]
theorem tensorBivariateStdGaussian_zero :
    tensorBivariateStdGaussian (0 : ι → ℝ) =
      Measure.pi fun _ : ι ↦ (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  simp [tensorBivariateStdGaussian_def]

@[simp]
theorem map_fst_tensorBivariateStdGaussian (ρ : ι → ℝ) :
    (tensorBivariateStdGaussian ρ).map (fun p : ι → ℝ × ℝ ↦ fun i ↦ (p i).1) = γ^[ι] := by
  have hfin : ∀ i : ι, SigmaFinite ((bivariateStdGaussian (ρ i)).map Prod.fst) := fun i ↦ by
    rw [map_fst_bivariateStdGaussian]; infer_instance
  rw [tensorBivariateStdGaussian_def,
    Measure.pi_map_pi (f := fun (_ : ι) (q : ℝ × ℝ) ↦ q.1) (fun _ ↦ by fun_prop)]
  simp_rw [map_fst_bivariateStdGaussian]

/-- The first coordinate-tuple projection is measure-preserving from
`tensorBivariateStdGaussian ρ` to `γ^ι`. -/
theorem measurePreserving_fst_tensorBivariateStdGaussian (ρ : ι → ℝ) :
    MeasurePreserving (fun p : ι → ℝ × ℝ ↦ fun i ↦ (p i).1)
      (tensorBivariateStdGaussian ρ) γ^[ι] :=
  ⟨by fun_prop, map_fst_tensorBivariateStdGaussian ρ⟩

/-- For `ρ : ι → [-1, 1]`, the second coordinate-tuple marginal of
`tensorBivariateStdGaussian ρ` is `γ^ι`. -/
theorem map_snd_tensorBivariateStdGaussian {ρ : ι → ℝ} (hρ : ∀ i, ρ i ∈ Set.Icc (-1 : ℝ) 1) :
    (tensorBivariateStdGaussian ρ).map (fun p : ι → ℝ × ℝ ↦ fun i ↦ (p i).2) = γ^[ι] := by
  have hfin : ∀ i : ι, SigmaFinite ((bivariateStdGaussian (ρ i)).map Prod.snd) := fun i ↦ by
    rw [map_snd_bivariateStdGaussian (hρ i)]; infer_instance
  rw [tensorBivariateStdGaussian_def,
    Measure.pi_map_pi (f := fun (_ : ι) (q : ℝ × ℝ) ↦ q.2) (fun _ ↦ by fun_prop)]
  simp_rw [fun i ↦ map_snd_bivariateStdGaussian (hρ i)]

/-- For `ρ : ι → [-1, 1]`, the second coordinate-tuple projection is measure-preserving from
`tensorBivariateStdGaussian ρ` to `γ^ι`. -/
theorem measurePreserving_snd_tensorBivariateStdGaussian {ρ : ι → ℝ}
    (hρ : ∀ i, ρ i ∈ Set.Icc (-1 : ℝ) 1) :
    MeasurePreserving (fun p : ι → ℝ × ℝ ↦ fun i ↦ (p i).2)
      (tensorBivariateStdGaussian ρ) γ^[ι] :=
  ⟨by fun_prop, map_snd_tensorBivariateStdGaussian hρ⟩

/-- Evaluation at coordinate `i` is measure-preserving from `tensorBivariateStdGaussian ρ` to
`bivariateStdGaussian (ρ i)`. -/
theorem measurePreserving_eval_tensorBivariateStdGaussian (ρ : ι → ℝ) (i : ι) :
    MeasurePreserving (fun p : ι → ℝ × ℝ ↦ p i)
      (tensorBivariateStdGaussian ρ) (bivariateStdGaussian (ρ i)) := by
  rw [tensorBivariateStdGaussian_def]
  exact measurePreserving_eval (fun j ↦ bivariateStdGaussian (ρ j)) i

/-- Under `tensorBivariateStdGaussian ρ`, the coordinate pairs `p ↦ p i` are independent. -/
theorem iIndepFun_eval_tensorBivariateStdGaussian (ρ : ι → ℝ) :
    iIndepFun (fun i (p : ι → ℝ × ℝ) ↦ p i) (tensorBivariateStdGaussian ρ) := by
  refine (iIndepFun_iff_hasLaw_pi_pi (fun i ↦
    (measurePreserving_eval_tensorBivariateStdGaussian ρ i).hasLaw)).mpr ?_
  rw [← tensorBivariateStdGaussian_def]
  exact HasLaw.id

/-- Assembling `HasLaw` for `tensorBivariateStdGaussian ρ` from mutual independence of coordinate
pairs `(X ω i, Y ω i)` each having law `bivariateStdGaussian (ρ i)`. -/
theorem HasLaw.hasLaw_tensorBivariateStdGaussian_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ι → ℝ} {ρ : ι → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (X ω i, Y ω i)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X ω i, Y ω i)) (bivariateStdGaussian (ρ i)) P) :
    HasLaw (fun ω i ↦ (X ω i, Y ω i)) (tensorBivariateStdGaussian ρ) P := by
  rw [tensorBivariateStdGaussian_def]
  exact hindep.hasLaw_pi hlaw

/-- **Diagonal inner-product orthogonality** in `L²(tensorBivariateStdGaussian ρ)` for the
pulled-back multivariate Hermite basis `TauCeti.gaussianHermitePiBasis`:
`⟪I₁(Ψ_α), I₂(Ψ_β)⟫ = δ_{α, β} ∏ i, (ρ i) ^ (α i)`. -/
theorem inner_compMeasurePreserving_gaussianHermitePiBasis {ρ : ι → ℝ}
    (hρ : ∀ i, ρ i ∈ Set.Icc (-1 : ℝ) 1) (α β : ι → ℕ) :
    inner ℝ
      (Lp.compMeasurePreservingₗᵢ ℝ (fun p : ι → ℝ × ℝ ↦ fun i ↦ (p i).1)
        (measurePreserving_fst_tensorBivariateStdGaussian ρ) (E := ℝ) (p := 2)
        (TauCeti.gaussianHermitePiBasis ℝ ι α))
      (Lp.compMeasurePreservingₗᵢ ℝ (fun p : ι → ℝ × ℝ ↦ fun i ↦ (p i).2)
        (measurePreserving_snd_tensorBivariateStdGaussian hρ) (E := ℝ) (p := 2)
        (TauCeti.gaussianHermitePiBasis ℝ ι β)) =
      if α = β then ∏ i : ι, ρ i ^ α i else 0 := by
  let mp₁ := measurePreserving_fst_tensorBivariateStdGaussian ρ
  let mp₂ := measurePreserving_snd_tensorBivariateStdGaussian hρ
  let u := Lp.compMeasurePreservingₗᵢ ℝ (fun p : ι → ℝ × ℝ ↦ fun i ↦ (p i).1) mp₁ (E := ℝ)
    (p := 2) (TauCeti.gaussianHermitePiBasis ℝ ι α)
  let v := Lp.compMeasurePreservingₗᵢ ℝ (fun p : ι → ℝ × ℝ ↦ fun i ↦ (p i).2) mp₂ (E := ℝ)
    (p := 2) (TauCeti.gaussianHermitePiBasis ℝ ι β)
  have h1 : ⇑u =ᵐ[tensorBivariateStdGaussian ρ]
      fun p : ι → ℝ × ℝ ↦
        ∏ i, (aeval (p i).1 (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ)) :=
    (Lp.coeFn_compMeasurePreserving _ mp₁).trans <| by
      simpa only [Function.comp_def, Algebra.algebraMap_self, RingHom.id_apply] using
        mp₁.quasiMeasurePreserving.ae_eq_comp (TauCeti.coeFn_gaussianHermitePiBasis ℝ ι α)
  have h2 : ⇑v =ᵐ[tensorBivariateStdGaussian ρ]
      fun p : ι → ℝ × ℝ ↦
        ∏ i, (aeval (p i).2 (Polynomial.hermite (β i)) / Real.sqrt ((β i).factorial : ℝ)) :=
    (Lp.coeFn_compMeasurePreserving _ mp₂).trans <| by
      simpa only [Function.comp_def, Algebra.algebraMap_self, RingHom.id_apply] using
        mp₂.quasiMeasurePreserving.ae_eq_comp (TauCeti.coeFn_gaussianHermitePiBasis ℝ ι β)
  have hprod : inner ℝ u v =
      ∏ i : ι, ∫ q : ℝ × ℝ,
        (aeval q.1 (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ)) *
          (aeval q.2 (Polynomial.hermite (β i)) / Real.sqrt ((β i).factorial : ℝ))
        ∂(bivariateStdGaussian (ρ i)) := by
    rw [L2.inner_def]
    calc
      ∫ p, inner ℝ (u p) (v p) ∂(tensorBivariateStdGaussian ρ)
          = ∫ p : ι → ℝ × ℝ, ∏ i,
              ((aeval (p i).1 (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ)) *
                (aeval (p i).2 (Polynomial.hermite (β i)) / Real.sqrt ((β i).factorial : ℝ)))
              ∂(tensorBivariateStdGaussian ρ) := by
            refine integral_congr_ae ?_
            filter_upwards [h1, h2] with p hp₁ hp₂
            rw [hp₁, hp₂, RCLike.inner_apply, conj_trivial, mul_comm, Finset.prod_mul_distrib]
      _ = _ := by
            rw [tensorBivariateStdGaussian_def]
            exact integral_fintype_prod_eq_prod (fun i (q : ℝ × ℝ) ↦
              (aeval q.1 (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ)) *
                (aeval q.2 (Polynomial.hermite (β i)) / Real.sqrt ((β i).factorial : ℝ)))
  have hfac : ∀ i : ι,
      (∫ q : ℝ × ℝ,
        (aeval q.1 (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ)) *
          (aeval q.2 (Polynomial.hermite (β i)) / Real.sqrt ((β i).factorial : ℝ))
        ∂(bivariateStdGaussian (ρ i))) =
      if α i = β i then ρ i ^ α i else 0 := fun i ↦ by
    have hscale :
        (fun q : ℝ × ℝ ↦
          (aeval q.1 (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ)) *
            (aeval q.2 (Polynomial.hermite (β i)) / Real.sqrt ((β i).factorial : ℝ))) =
        fun q : ℝ × ℝ ↦
          (Real.sqrt ((α i).factorial : ℝ) * Real.sqrt ((β i).factorial : ℝ))⁻¹ *
            (aeval q.1 (Polynomial.hermite (α i)) * aeval q.2 (Polynomial.hermite (β i))) := by
      ext q; ring
    rw [hscale, integral_const_mul, bivariateStdGaussian_def,
      integral_map (by fun_prop) (by fun_prop),
      integral_hermite_mul_correlated_gaussianReal (hρ i) (α i) (β i)]
    split_ifs with hαβ
    · rw [hαβ]
      have hpos : (0 : ℝ) < ((β i).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [Real.mul_self_sqrt hpos.le, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    · rw [mul_zero]
  change inner ℝ u v = _
  rw [hprod]
  simp_rw [hfac]
  by_cases hαβ : α = β
  · subst hαβ; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hαβ
    simp only [hαβ, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end TensorBivariateGaussian

/-! ### 3. Unconditional Multivariate Hermite Chaos Covariance Expansion -/

section ChaosExpansion

variable {ι : Type*} [Fintype ι] {f g : (ι → ℝ) → ℝ} {ρ : ι → ℝ}

/-- **Unconditional multivariate Hermite chaos expectation expansion** for `f, g ∈ L²(γ^ι)` and
`ρ : ι → [-1, 1]`. -/
theorem hasSum_mvGaussianHermiteCoeff_mul_prod_pow
    (hf : MemLp f 2 γ^[ι]) (hg : MemLp g 2 γ^[ι]) (hρ : ∀ i, ρ i ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum
      (fun α : ι → ℕ ↦
        mvGaussianHermiteCoeff f α * mvGaussianHermiteCoeff g α * ∏ i : ι, ρ i ^ α i)
      (∫ p : ι → ℝ × ℝ, f (fun i ↦ (p i).1) * g (fun i ↦ (p i).2)
        ∂(tensorBivariateStdGaussian ρ)) := by
  let mp₁ := measurePreserving_fst_tensorBivariateStdGaussian ρ
  let mp₂ := measurePreserving_snd_tensorBivariateStdGaussian hρ
  let I₁ := Lp.compMeasurePreservingₗᵢ ℝ (fun p : ι → ℝ × ℝ ↦ fun i ↦ (p i).1) mp₁ (E := ℝ)
    (p := 2)
  let I₂ := Lp.compMeasurePreservingₗᵢ ℝ (fun p : ι → ℝ × ℝ ↦ fun i ↦ (p i).2) mp₂ (E := ℝ)
    (p := 2)
  let u := hf.toLp f; let v := hg.toLp g
  have hstep1 : ∀ α : ι → ℕ,
      inner ℝ (I₁ (TauCeti.gaussianHermitePiBasis ℝ ι α)) (I₂ v) =
        mvGaussianHermiteCoeff g α * ∏ i : ι, ρ i ^ α i := fun α ↦ by
    refine (((((hasSum_toLp_mvGaussianHermite hg).mapL I₂.toContinuousLinearMap).mapL
      (innerSL ℝ (I₁ (TauCeti.gaussianHermitePiBasis ℝ ι α)))).congr_fun fun β ↦ ?_)).unique
      (hasSum_ite_eq α _)
    simp only [innerSL_apply_apply, map_smul, LinearIsometry.coe_toContinuousLinearMap,
      smul_eq_mul]
    rw [inner_compMeasurePreserving_gaussianHermitePiBasis hρ α β]
    by_cases hβα : β = α
    · subst hβα; simp
    · simp [hβα, Ne.symm hβα]
  have hstep2 :
      HasSum
        (fun α : ι → ℕ ↦
          mvGaussianHermiteCoeff f α * mvGaussianHermiteCoeff g α * ∏ i : ι, ρ i ^ α i)
        (inner ℝ (I₂ v) (I₁ u)) := by
    refine (((hasSum_toLp_mvGaussianHermite hf).mapL I₁.toContinuousLinearMap).mapL
      (innerSL ℝ (I₂ v))).congr_fun fun α ↦ ?_
    simp only [innerSL_apply_apply, map_smul, LinearIsometry.coe_toContinuousLinearMap,
      smul_eq_mul]
    rw [real_inner_comm, hstep1 α, mul_assoc]
  have hinner_eq :
      inner ℝ (I₂ v) (I₁ u) =
        ∫ p : ι → ℝ × ℝ, f (fun i ↦ (p i).1) * g (fun i ↦ (p i).2)
          ∂(tensorBivariateStdGaussian ρ) := by
    rw [L2.inner_def]
    have hu_ae : ⇑(I₁ u) =ᵐ[tensorBivariateStdGaussian ρ] fun p : ι → ℝ × ℝ ↦ f (fun i ↦ (p i).1) :=
      (Lp.coeFn_compMeasurePreserving u mp₁).trans
        (mp₁.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
    have hv_ae : ⇑(I₂ v) =ᵐ[tensorBivariateStdGaussian ρ] fun p : ι → ℝ × ℝ ↦ g (fun i ↦ (p i).2) :=
      (Lp.coeFn_compMeasurePreserving v mp₂).trans
        (mp₂.quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp)
    refine integral_congr_ae ?_
    filter_upwards [hu_ae, hv_ae] with p hp₁ hp₂
    rw [hp₁, hp₂, RCLike.inner_apply, conj_trivial]
  rwa [hinner_eq] at hstep2

/-- Summability of the multivariate Gaussian Hermite product series. -/
theorem summable_mvGaussianHermiteCoeff_mul_prod_pow
    (hf : MemLp f 2 γ^[ι]) (hg : MemLp g 2 γ^[ι]) (hρ : ∀ i, ρ i ∈ Set.Icc (-1 : ℝ) 1) :
    Summable (fun α : ι → ℕ ↦
      mvGaussianHermiteCoeff f α * mvGaussianHermiteCoeff g α * ∏ i : ι, ρ i ^ α i) :=
  (hasSum_mvGaussianHermiteCoeff_mul_prod_pow hf hg hρ).summable

/-- `tsum` form of the unconditional multivariate Gaussian Hermite expectation expansion. -/
theorem integral_mul_tensorBivariateStdGaussian_eq_tsum
    (hf : MemLp f 2 γ^[ι]) (hg : MemLp g 2 γ^[ι]) (hρ : ∀ i, ρ i ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ p : ι → ℝ × ℝ, f (fun i ↦ (p i).1) * g (fun i ↦ (p i).2) ∂(tensorBivariateStdGaussian ρ) =
      ∑' α : ι → ℕ,
        mvGaussianHermiteCoeff f α * mvGaussianHermiteCoeff g α * ∏ i : ι, ρ i ^ α i :=
  (hasSum_mvGaussianHermiteCoeff_mul_prod_pow hf hg hρ).tsum_eq.symm

private lemma covariance_tensorBivariateStdGaussian_eq_sub
    (hf : MemLp f 2 γ^[ι]) (hg : MemLp g 2 γ^[ι]) (hρ : ∀ i, ρ i ∈ Set.Icc (-1 : ℝ) 1) :
    cov[fun p : ι → ℝ × ℝ ↦ f (fun i ↦ (p i).1),
        fun p : ι → ℝ × ℝ ↦ g (fun i ↦ (p i).2); tensorBivariateStdGaussian ρ] =
      (∫ p : ι → ℝ × ℝ, f (fun i ↦ (p i).1) * g (fun i ↦ (p i).2)
        ∂(tensorBivariateStdGaussian ρ)) -
        (∫ x : ι → ℝ, f x ∂γ^[ι]) * (∫ x : ι → ℝ, g x ∂γ^[ι]) := by
  have mp₁ := measurePreserving_fst_tensorBivariateStdGaussian ρ
  have mp₂ := measurePreserving_snd_tensorBivariateStdGaussian hρ
  have hm1 : ∫ p : ι → ℝ × ℝ, f (fun i ↦ (p i).1) ∂(tensorBivariateStdGaussian ρ) =
      ∫ x : ι → ℝ, f x ∂γ^[ι] := by
    simpa only [Function.comp_def] using mp₁.hasLaw.integral_comp hf.aestronglyMeasurable
  have hm2 : ∫ p : ι → ℝ × ℝ, g (fun i ↦ (p i).2) ∂(tensorBivariateStdGaussian ρ) =
      ∫ x : ι → ℝ, g x ∂γ^[ι] := by
    simpa only [Function.comp_def] using mp₂.hasLaw.integral_comp hg.aestronglyMeasurable
  change cov[f ∘ (fun p i ↦ (p i).1), g ∘ (fun p i ↦ (p i).2); tensorBivariateStdGaussian ρ] = _
  rw [covariance_eq_sub (hf.comp_measurePreserving mp₁) (hg.comp_measurePreserving mp₂)]
  exact congrArg₂ (· - ·) rfl (congrArg₂ (· * ·) hm1 hm2)

/-- **Unconditional multivariate Hermite chaos covariance expansion** (`HasSum` over `α ≠ 0`). -/
theorem hasSum_covariance_tensorBivariateStdGaussian
    (hf : MemLp f 2 γ^[ι]) (hg : MemLp g 2 γ^[ι]) (hρ : ∀ i, ρ i ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum
      (fun α : {α : ι → ℕ // α ≠ 0} ↦
        mvGaussianHermiteCoeff f α.1 * mvGaussianHermiteCoeff g α.1 * ∏ i : ι, ρ i ^ α.1 i)
      cov[fun p : ι → ℝ × ℝ ↦ f (fun i ↦ (p i).1),
          fun p : ι → ℝ × ℝ ↦ g (fun i ↦ (p i).2); tensorBivariateStdGaussian ρ] := by
  have hne := hasSum_ne_zero_of_hasSum (hasSum_mvGaussianHermiteCoeff_mul_prod_pow hf hg hρ)
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one,
    mvGaussianHermiteCoeff_zero_index] at hne
  rwa [← covariance_tensorBivariateStdGaussian_eq_sub hf hg hρ] at hne

/-- `tsum` form of the unconditional multivariate Hermite chaos covariance expansion. -/
theorem covariance_tensorBivariateStdGaussian_eq_tsum
    (hf : MemLp f 2 γ^[ι]) (hg : MemLp g 2 γ^[ι]) (hρ : ∀ i, ρ i ∈ Set.Icc (-1 : ℝ) 1) :
    cov[fun p : ι → ℝ × ℝ ↦ f (fun i ↦ (p i).1),
        fun p : ι → ℝ × ℝ ↦ g (fun i ↦ (p i).2); tensorBivariateStdGaussian ρ] =
      ∑' α : {α : ι → ℕ // α ≠ 0},
        mvGaussianHermiteCoeff f α.1 * mvGaussianHermiteCoeff g α.1 * ∏ i : ι, ρ i ^ α.1 i :=
  (hasSum_covariance_tensorBivariateStdGaussian hf hg hρ).tsum_eq.symm

section HasLawTransfer

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ι → ℝ}
  (hXY : HasLaw (fun ω i ↦ (X ω i, Y ω i)) (tensorBivariateStdGaussian ρ) P)
  (hρ : ∀ i, ρ i ∈ Set.Icc (-1 : ℝ) 1)
  (hf : MemLp f 2 γ^[ι]) (hg : MemLp g 2 γ^[ι])

include hXY hρ hf hg

/-- `HasLaw` transfer of the unconditional multivariate Hermite chaos expectation `HasSum`. -/
theorem HasLaw.hasSum_mvGaussianHermiteCoeff_mul_prod_pow :
    HasSum
      (fun α : ι → ℕ ↦
        mvGaussianHermiteCoeff f α * mvGaussianHermiteCoeff g α * ∏ i : ι, ρ i ^ α i)
      (∫ ω, f (X ω) * g (Y ω) ∂P) := by
  have hf1 :=
    (hf.comp_measurePreserving
      (measurePreserving_fst_tensorBivariateStdGaussian ρ)).aestronglyMeasurable
  have hg2 :=
    (hg.comp_measurePreserving
      (measurePreserving_snd_tensorBivariateStdGaussian hρ)).aestronglyMeasurable
  have hcomp :=
    hXY.integral_comp (f := fun p : ι → ℝ × ℝ ↦ f (fun i ↦ (p i).1) * g (fun i ↦ (p i).2))
      (hf1.mul hg2)
  have heq : ∫ ω, f (X ω) * g (Y ω) ∂P =
      ∫ p : ι → ℝ × ℝ, f (fun i ↦ (p i).1) * g (fun i ↦ (p i).2)
        ∂(tensorBivariateStdGaussian ρ) := by
    simpa only [Function.comp_def] using hcomp
  rw [heq]
  exact _root_.ProbabilityTheory.hasSum_mvGaussianHermiteCoeff_mul_prod_pow hf hg hρ

/-- `HasLaw` transfer of the multivariate Hermite chaos expectation `tsum` expansion. -/
theorem HasLaw.integral_mul_eq_tsum_mvGaussianHermiteCoeff :
    ∫ ω, f (X ω) * g (Y ω) ∂P =
      ∑' α : ι → ℕ,
        mvGaussianHermiteCoeff f α * mvGaussianHermiteCoeff g α * ∏ i : ι, ρ i ^ α i :=
  (hXY.hasSum_mvGaussianHermiteCoeff_mul_prod_pow hρ hf hg).tsum_eq.symm

/-- `HasLaw` transfer of the multivariate Hermite chaos covariance `HasSum` expansion. -/
theorem HasLaw.hasSum_covariance_mvGaussianHermiteCoeff :
    HasSum
      (fun α : {α : ι → ℕ // α ≠ 0} ↦
        mvGaussianHermiteCoeff f α.1 * mvGaussianHermiteCoeff g α.1 * ∏ i : ι, ρ i ^ α.1 i)
      cov[fun ω ↦ f (X ω), fun ω ↦ g (Y ω); P] := by
  have hf1 :=
    (hf.comp_measurePreserving
      (measurePreserving_fst_tensorBivariateStdGaussian ρ)).aestronglyMeasurable
  have hg2 :=
    (hg.comp_measurePreserving
      (measurePreserving_snd_tensorBivariateStdGaussian hρ)).aestronglyMeasurable
  have hcov :=
    hXY.covariance_fun_comp (f := fun p : ι → ℝ × ℝ ↦ f (fun i ↦ (p i).1))
      (g := fun p : ι → ℝ × ℝ ↦ g (fun i ↦ (p i).2)) hf1.aemeasurable hg2.aemeasurable
  dsimp only at hcov
  rw [hcov]
  exact hasSum_covariance_tensorBivariateStdGaussian hf hg hρ

/-- `HasLaw` transfer of the multivariate Hermite chaos covariance `tsum` expansion. -/
theorem HasLaw.covariance_eq_tsum_mvGaussianHermiteCoeff :
    cov[fun ω ↦ f (X ω), fun ω ↦ g (Y ω); P] =
      ∑' α : {α : ι → ℕ // α ≠ 0},
        mvGaussianHermiteCoeff f α.1 * mvGaussianHermiteCoeff g α.1 * ∏ i : ι, ρ i ^ α.1 i :=
  (hXY.hasSum_covariance_mvGaussianHermiteCoeff hρ hf hg).tsum_eq.symm

end HasLawTransfer

section InnerProductRealization

variable {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]

private lemma inner_mem_Icc_neg_one_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    inner ℝ u v ∈ Set.Icc (-1 : ℝ) 1 := by
  refine abs_le.mp ?_
  calc |inner ℝ u v| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
    _ = 1 := by rw [hu, hv, mul_one]

/-- Joint law of coordinatewise inner-product pairs `(⟪u i, g i ω⟫, ⟪v i, g i ω⟫)` for
independent standard Gaussian vectors `g i ~ stdGaussian (E i)` and unit vectors `u i, v i`. -/
theorem hasLaw_pair_inner_tensorBivariateStdGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ∀ i, Ω → E i} (hg_indep : iIndepFun g P)
    (hg_law : ∀ i, HasLaw (g i) (stdGaussian (E i)) P)
    {u v : ∀ i, E i} (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1) :
    HasLaw (fun ω i ↦ (inner ℝ (u i) (g i ω), inner ℝ (v i) (g i ω)))
      (tensorBivariateStdGaussian (fun i ↦ inner ℝ (u i) (v i))) P := by
  have hindep_pairs :
      iIndepFun (fun i ω ↦ (inner ℝ (u i) (g i ω), inner ℝ (v i) (g i ω))) P :=
    hg_indep.comp (fun i x ↦ (inner ℝ (u i) x, inner ℝ (v i) x)) fun _ ↦ by fun_prop
  refine HasLaw.hasLaw_tensorBivariateStdGaussian_of_iIndepFun hindep_pairs fun i ↦ ?_
  have hstd :
      HasLaw (fun x : E i ↦ (inner ℝ (u i) x, inner ℝ (v i) x))
        (bivariateStdGaussian (inner ℝ (u i) (v i))) (stdGaussian (E i)) := by
    rw [bivariateStdGaussian_def]
    exact hasLaw_pair_inner_stdGaussian (hu i) (hv i)
  exact hstd.fun_comp (hg_law i)

/-- **Concrete Euclidean inner-product realization** of the multivariate Hermite chaos expectation
`HasSum` for independent standard Gaussian vectors `g i ~ stdGaussian (E i)` acting on unit
vectors `u i, v i`. -/
theorem hasSum_mvGaussianHermiteCoeff_inner_stdGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ∀ i, Ω → E i} (hg_indep : iIndepFun g P)
    (hg_law : ∀ i, HasLaw (g i) (stdGaussian (E i)) P)
    {u v : ∀ i, E i} (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    {f₁ f₂ : (ι → ℝ) → ℝ} (hf₁ : MemLp f₁ 2 γ^[ι]) (hf₂ : MemLp f₂ 2 γ^[ι]) :
    HasSum
      (fun α : ι → ℕ ↦
        mvGaussianHermiteCoeff f₁ α * mvGaussianHermiteCoeff f₂ α *
          ∏ i : ι, inner ℝ (u i) (v i) ^ α i)
      (∫ ω, f₁ (fun i ↦ inner ℝ (u i) (g i ω)) * f₂ (fun i ↦ inner ℝ (v i) (g i ω)) ∂P) :=
  (hasLaw_pair_inner_tensorBivariateStdGaussian hg_indep hg_law
      hu hv).hasSum_mvGaussianHermiteCoeff_mul_prod_pow
    (fun i ↦ inner_mem_Icc_neg_one_one (hu i) (hv i)) hf₁ hf₂

/-- Concrete Euclidean inner-product expectation `tsum` expansion for independent standard Gaussian
vectors. -/
theorem integral_mul_inner_stdGaussian_eq_tsum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ∀ i, Ω → E i} (hg_indep : iIndepFun g P)
    (hg_law : ∀ i, HasLaw (g i) (stdGaussian (E i)) P)
    {u v : ∀ i, E i} (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    {f₁ f₂ : (ι → ℝ) → ℝ} (hf₁ : MemLp f₁ 2 γ^[ι]) (hf₂ : MemLp f₂ 2 γ^[ι]) :
    ∫ ω, f₁ (fun i ↦ inner ℝ (u i) (g i ω)) * f₂ (fun i ↦ inner ℝ (v i) (g i ω)) ∂P =
      ∑' α : ι → ℕ,
        mvGaussianHermiteCoeff f₁ α * mvGaussianHermiteCoeff f₂ α *
          ∏ i : ι, inner ℝ (u i) (v i) ^ α i :=
  (hasSum_mvGaussianHermiteCoeff_inner_stdGaussian hg_indep hg_law hu hv hf₁ hf₂).tsum_eq.symm

/-- Concrete Euclidean inner-product covariance `tsum` expansion for independent standard Gaussian
vectors. -/
theorem covariance_inner_stdGaussian_eq_tsum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ∀ i, Ω → E i} (hg_indep : iIndepFun g P)
    (hg_law : ∀ i, HasLaw (g i) (stdGaussian (E i)) P)
    {u v : ∀ i, E i} (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    {f₁ f₂ : (ι → ℝ) → ℝ} (hf₁ : MemLp f₁ 2 γ^[ι]) (hf₂ : MemLp f₂ 2 γ^[ι]) :
    cov[fun ω ↦ f₁ (fun i ↦ inner ℝ (u i) (g i ω)),
        fun ω ↦ f₂ (fun i ↦ inner ℝ (v i) (g i ω)); P] =
      ∑' α : {α : ι → ℕ // α ≠ 0},
        mvGaussianHermiteCoeff f₁ α.1 * mvGaussianHermiteCoeff f₂ α.1 *
          ∏ i : ι, inner ℝ (u i) (v i) ^ α.1 i :=
  (hasLaw_pair_inner_tensorBivariateStdGaussian hg_indep hg_law
      hu hv).covariance_eq_tsum_mvGaussianHermiteCoeff
    (fun i ↦ inner_mem_Icc_neg_one_one (hu i) (hv i)) hf₁ hf₂

/-- Canonical product-measure joint law on `Measure.pi (fun i ↦ stdGaussian (E i))` for unit
vectors `u i, v i : E i`. -/
theorem hasLaw_pair_inner_pi_stdGaussian {u v : ∀ i, E i} (hu : ∀ i, ‖u i‖ = 1)
    (hv : ∀ i, ‖v i‖ = 1) :
    HasLaw (fun x : ∀ i, E i ↦ fun i ↦ (inner ℝ (u i) (x i), inner ℝ (v i) (x i)))
      (tensorBivariateStdGaussian (fun i ↦ inner ℝ (u i) (v i)))
      (Measure.pi fun i ↦ stdGaussian (E i)) := by
  have hlaw : ∀ i : ι, HasLaw (fun x : ∀ j, E j ↦ x i) (stdGaussian (E i))
      (Measure.pi fun j ↦ stdGaussian (E j)) :=
    fun i ↦ (measurePreserving_eval (fun j ↦ stdGaussian (E j)) i).hasLaw
  have hindep : iIndepFun (fun i (x : ∀ j, E j) ↦ x i) (Measure.pi fun j ↦ stdGaussian (E j)) :=
    (iIndepFun_iff_hasLaw_pi_pi hlaw).mpr HasLaw.id
  exact hasLaw_pair_inner_tensorBivariateStdGaussian hindep hlaw hu hv

/-- Canonical product-measure inner-product `HasSum` expansion on
`Measure.pi (fun i ↦ stdGaussian (E i))`. -/
theorem hasSum_mvGaussianHermiteCoeff_pi_inner_stdGaussian {u v : ∀ i, E i}
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    {f₁ f₂ : (ι → ℝ) → ℝ} (hf₁ : MemLp f₁ 2 γ^[ι]) (hf₂ : MemLp f₂ 2 γ^[ι]) :
    HasSum
      (fun α : ι → ℕ ↦
        mvGaussianHermiteCoeff f₁ α * mvGaussianHermiteCoeff f₂ α *
          ∏ i : ι, inner ℝ (u i) (v i) ^ α i)
      (∫ x : ∀ i, E i, f₁ (fun i ↦ inner ℝ (u i) (x i)) * f₂ (fun i ↦ inner ℝ (v i) (x i))
        ∂(Measure.pi fun i ↦ stdGaussian (E i))) :=
  (hasLaw_pair_inner_pi_stdGaussian hu hv).hasSum_mvGaussianHermiteCoeff_mul_prod_pow
    (fun i ↦ inner_mem_Icc_neg_one_one (hu i) (hv i)) hf₁ hf₂

/-- Canonical product-measure inner-product expectation `tsum` expansion on
`Measure.pi (fun i ↦ stdGaussian (E i))`. -/
theorem integral_mul_pi_inner_stdGaussian_eq_tsum {u v : ∀ i, E i}
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    {f₁ f₂ : (ι → ℝ) → ℝ} (hf₁ : MemLp f₁ 2 γ^[ι]) (hf₂ : MemLp f₂ 2 γ^[ι]) :
    ∫ x : ∀ i, E i, f₁ (fun i ↦ inner ℝ (u i) (x i)) * f₂ (fun i ↦ inner ℝ (v i) (x i))
        ∂(Measure.pi fun i ↦ stdGaussian (E i)) =
      ∑' α : ι → ℕ,
        mvGaussianHermiteCoeff f₁ α * mvGaussianHermiteCoeff f₂ α *
          ∏ i : ι, inner ℝ (u i) (v i) ^ α i :=
  (hasSum_mvGaussianHermiteCoeff_pi_inner_stdGaussian hu hv hf₁ hf₂).tsum_eq.symm

/-- Canonical product-measure inner-product covariance `tsum` expansion on
`Measure.pi (fun i ↦ stdGaussian (E i))`. -/
theorem covariance_pi_inner_stdGaussian_eq_tsum {u v : ∀ i, E i}
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    {f₁ f₂ : (ι → ℝ) → ℝ} (hf₁ : MemLp f₁ 2 γ^[ι]) (hf₂ : MemLp f₂ 2 γ^[ι]) :
    cov[fun x : ∀ i, E i ↦ f₁ (fun i ↦ inner ℝ (u i) (x i)),
        fun x : ∀ i, E i ↦ f₂ (fun i ↦ inner ℝ (v i) (x i));
        Measure.pi fun i ↦ stdGaussian (E i)] =
      ∑' α : {α : ι → ℕ // α ≠ 0},
        mvGaussianHermiteCoeff f₁ α.1 * mvGaussianHermiteCoeff f₂ α.1 *
          ∏ i : ι, inner ℝ (u i) (v i) ^ α.1 i :=
  (hasLaw_pair_inner_pi_stdGaussian hu hv).covariance_eq_tsum_mvGaussianHermiteCoeff
    (fun i ↦ inner_mem_Icc_neg_one_one (hu i) (hv i)) hf₁ hf₂

end InnerProductRealization
end ChaosExpansion

/-! ### 4. Multivariate Covariance Contraction Bounds -/

section ContractionBounds

variable {ι : Type*} [Fintype ι] {f g : (ι → ℝ) → ℝ} {ρ : ι → ℝ} {r : ℝ}

private lemma abs_tsum_mul_le_mul_sqrt_gen {κ : Type*} {a b w : κ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (ha : Summable fun k ↦ a k ^ 2) (hb : Summable fun k ↦ b k ^ 2) (hw : ∀ k, |w k| ≤ C) :
    |∑' k : κ, a k * b k * w k| ≤ C * Real.sqrt ((∑' k : κ, a k ^ 2) * (∑' k : κ, b k ^ 2)) := by
  have hab_abs : Summable fun k ↦ |a k * b k| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ by
      have h := two_mul_le_add_sq |a k| |b k|; rw [sq_abs, sq_abs] at h; rw [abs_mul]; linarith)
      ((ha.add hb).div_const 2)
  have hterm : Summable fun k ↦ |a k * b k * w k| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ by
      rw [abs_mul, mul_comm C]; exact mul_le_mul_of_nonneg_left (hw k) (abs_nonneg _))
      (hab_abs.mul_left C)
  have hcs : ∑' k : κ, |a k * b k| ≤ Real.sqrt ((∑' k : κ, a k ^ 2) * (∑' k : κ, b k ^ 2)) := by
    refine hab_abs.tsum_le_of_sum_le fun s ↦ Real.le_sqrt_of_sq_le ?_
    have h1 : (∑ k ∈ s, |a k * b k|) ^ 2 ≤ (∑ k ∈ s, a k ^ 2) * (∑ k ∈ s, b k ^ 2) := by
      simpa only [abs_mul, sq_abs] using
        Finset.sum_mul_sq_le_sq_mul_sq s (fun k ↦ |a k|) (fun k ↦ |b k|)
    exact h1.trans <| mul_le_mul (ha.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
      (hb.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)
  calc |∑' k : κ, a k * b k * w k|
      ≤ ∑' k : κ, |a k * b k * w k| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun k ↦ a k * b k * w k)
          (by simpa only [Real.norm_eq_abs] using hterm)
    _ ≤ ∑' k : κ, C * |a k * b k| := hterm.tsum_le_tsum (fun k ↦ by
        rw [abs_mul, mul_comm C]; exact mul_le_mul_of_nonneg_left (hw k) (abs_nonneg _))
        (hab_abs.mul_left C)
    _ = C * ∑' k : κ, |a k * b k| := tsum_mul_left
    _ ≤ C * Real.sqrt ((∑' k : κ, a k ^ 2) * (∑' k : κ, b k ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs hC

private lemma abs_prod_pow_le_of_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hρ : ∀ i : ι, |ρ i| ≤ r) {α : ι → ℕ} {d : ℕ} (hd : d ≤ ∑ i, α i) :
    |∏ i : ι, ρ i ^ α i| ≤ r ^ d := by
  calc |∏ i : ι, ρ i ^ α i|
      = ∏ i : ι, |ρ i| ^ α i := by simp [Finset.abs_prod]
    _ ≤ ∏ i : ι, r ^ α i := by gcongr with i; exact hρ i
    _ = r ^ (∑ i : ι, α i) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ r ^ d := pow_le_pow_of_le_one hr0 hr1 hd

/-- **Degree-`d` multivariate chaos contraction bound**: if `|ρ i| ≤ r ≤ 1` for all `i` (`0 ≤ r`)
and all Hermite cross-coefficients of total degree `0 < ∑ i, α i < d` vanish, then
`|cov| ≤ r ^ d * √(Var[f] * Var[g])`. -/
theorem abs_covariance_tensorBivariateStdGaussian_le_of_vanishing
    (hf : MemLp f 2 γ^[ι]) (hg : MemLp g 2 γ^[ι])
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hρ : ∀ i, |ρ i| ≤ r) (d : ℕ)
    (hvan : ∀ α : ι → ℕ, 0 < ∑ i, α i → ∑ i, α i < d →
      mvGaussianHermiteCoeff f α * mvGaussianHermiteCoeff g α = 0) :
    |cov[fun p : ι → ℝ × ℝ ↦ f (fun i ↦ (p i).1),
        fun p : ι → ℝ × ℝ ↦ g (fun i ↦ (p i).2); tensorBivariateStdGaussian ρ]| ≤
      r ^ d * Real.sqrt (Var[f; γ^[ι]] * Var[g; γ^[ι]]) := by
  classical
  have hρIcc : ∀ i, ρ i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ abs_le.mp ((hρ i).trans hr1)
  let w : {α : ι → ℕ // α ≠ 0} → ℝ :=
    fun α ↦ if d ≤ ∑ i, α.1 i then ∏ i : ι, ρ i ^ α.1 i else 0
  have hcov :
      cov[fun p : ι → ℝ × ℝ ↦ f (fun i ↦ (p i).1),
          fun p : ι → ℝ × ℝ ↦ g (fun i ↦ (p i).2); tensorBivariateStdGaussian ρ] =
        ∑' α : {α : ι → ℕ // α ≠ 0},
          mvGaussianHermiteCoeff f α.1 * mvGaussianHermiteCoeff g α.1 * w α := by
    rw [covariance_tensorBivariateStdGaussian_eq_tsum hf hg hρIcc]
    refine tsum_congr fun α ↦ ?_
    dsimp only [w]
    by_cases hle : d ≤ ∑ i, α.1 i
    · simp [hle]
    · have hpos : 0 < ∑ i, α.1 i := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp α.2
        exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
          (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α.1 j)) (Finset.mem_univ i))
      have hz := hvan α.1 hpos (Nat.lt_of_not_le hle)
      simp [hle, hz]
  rw [hcov]
  have hw : ∀ α : {α : ι → ℕ // α ≠ 0}, |w α| ≤ r ^ d := fun α ↦ by
    dsimp only [w]
    split_ifs with hle
    · exact abs_prod_pow_le_of_le hr0 hr1 hρ hle
    · simpa using pow_nonneg hr0 d
  simpa only [tsum_ne_zero_mvGaussianHermiteCoeff_sq hf,
    tsum_ne_zero_mvGaussianHermiteCoeff_sq hg] using
    abs_tsum_mul_le_mul_sqrt_gen (pow_nonneg hr0 d)
      (summable_ne_zero_mvGaussianHermiteCoeff_sq hf)
      (summable_ne_zero_mvGaussianHermiteCoeff_sq hg) hw

/-- **Multivariate Gebelein covariance bound** on `tensorBivariateStdGaussian ρ`. -/
theorem abs_covariance_tensorBivariateStdGaussian_le
    (hf : MemLp f 2 γ^[ι]) (hg : MemLp g 2 γ^[ι])
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hρ : ∀ i, |ρ i| ≤ r) :
    |cov[fun p : ι → ℝ × ℝ ↦ f (fun i ↦ (p i).1),
        fun p : ι → ℝ × ℝ ↦ g (fun i ↦ (p i).2); tensorBivariateStdGaussian ρ]| ≤
      r * Real.sqrt (Var[f; γ^[ι]] * Var[g; γ^[ι]]) := by
  simpa only [pow_one] using
    abs_covariance_tensorBivariateStdGaussian_le_of_vanishing hf hg hr0 hr1 hρ 1
      fun _ h0 h1 ↦ by omega

/-- **Multivariate quadratic covariance bound when either function is even** on `ι → ℝ`. -/
theorem abs_covariance_tensorBivariateStdGaussian_le_sq_of_even
    (hf : MemLp f 2 γ^[ι]) (hg : MemLp g 2 γ^[ι])
    (heven : (∀ x, f (-x) = f x) ∨ (∀ x, g (-x) = g x))
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hρ : ∀ i, |ρ i| ≤ r) :
    |cov[fun p : ι → ℝ × ℝ ↦ f (fun i ↦ (p i).1),
        fun p : ι → ℝ × ℝ ↦ g (fun i ↦ (p i).2); tensorBivariateStdGaussian ρ]| ≤
      r ^ 2 * Real.sqrt (Var[f; γ^[ι]] * Var[g; γ^[ι]]) := by
  refine abs_covariance_tensorBivariateStdGaussian_le_of_vanishing hf hg hr0 hr1 hρ 2
    fun α h0 h2 ↦ ?_
  have hodd : Odd (∑ i, α i) := by rw [show ∑ i, α i = 1 by omega]; exact odd_one
  rcases heven with hfe | hge
  · rw [mvGaussianHermiteCoeff_eq_zero_of_even_odd_sum hfe hodd, zero_mul]
  · rw [mvGaussianHermiteCoeff_eq_zero_of_even_odd_sum hge hodd, mul_zero]

end ContractionBounds

/-! ### 5. Positive Multi-Mode Witnesses and Sharpness Counterexamples -/

section Witnesses

private lemma aeval_hermite_two (x : ℝ) : aeval x (Polynomial.hermite 2) = x ^ 2 - 1 := by
  rw [Polynomial.hermite_succ, Polynomial.hermite_one]; simp [sq]

private lemma integral_sq_gaussianReal_zero_one :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hvar := variance_eq_sub (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top)
  simp only [variance_id_gaussianReal, id_eq, integral_id_gaussianReal, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hvar
  exact hvar.symm

private lemma memLp_two_hermite_prod {ι : Type*} [Fintype ι] (β : ι → ℕ) :
    MemLp (fun x : ι → ℝ ↦ ∏ i, aeval (x i) (Polynomial.hermite (β i))) 2 γ^[ι] := by
  have heq :
      (fun x : ι → ℝ ↦ ∏ i, aeval (x i) (Polynomial.hermite (β i))) =
      (∏ i, Real.sqrt ((β i).factorial : ℝ)) •
        fun x : ι → ℝ ↦
          ∏ i, (aeval (x i) (Polynomial.hermite (β i)) / Real.sqrt ((β i).factorial : ℝ)) := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, Finset.prod_mul_distrib]
    have hcancel :
        (∏ i : ι, Real.sqrt ((β i).factorial : ℝ)) *
          ∏ i : ι, (Real.sqrt ((β i).factorial : ℝ))⁻¹ = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ ↦
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
    calc ∏ i, aeval (x i) (Polynomial.hermite (β i))
        = (∏ i, aeval (x i) (Polynomial.hermite (β i))) *
            ((∏ i : ι, Real.sqrt ((β i).factorial : ℝ)) *
              ∏ i : ι, (Real.sqrt ((β i).factorial : ℝ))⁻¹) := by rw [hcancel, mul_one]
      _ = _ := by ring
  rw [heq]
  exact (memLp_two_hermitePi β).const_smul _

private lemma finTwo_linear_hermite_eq (c : ℝ) :
    (fun x : Fin 2 → ℝ ↦ (x 0 ^ 2 - 1) * x 1 + c * x 0) =
      (fun x ↦ ∏ i : Fin 2, aeval (x i) (Polynomial.hermite ((![2, 1] : Fin 2 → ℕ) i))) +
        c • (fun x ↦ ∏ i : Fin 2, aeval (x i) (Polynomial.hermite ((![1, 0] : Fin 2 → ℕ) i))) := by
  ext x
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    aeval_hermite_two, hermite_one, aeval_X, hermite_zero, map_one, mul_one, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]

private lemma memLp_finTwo_linear_hermite (c : ℝ) :
    MemLp (fun x : Fin 2 → ℝ ↦ (x 0 ^ 2 - 1) * x 1 + c * x 0) 2 γ^[Fin 2] := by
  rw [finTwo_linear_hermite_eq c]
  exact (memLp_two_hermite_prod ![2, 1]).add ((memLp_two_hermite_prod ![1, 0]).const_smul c)

private lemma coeff_finTwo_linear_hermite (c : ℝ) (α : Fin 2 → ℕ) :
    mvGaussianHermiteCoeff (fun x : Fin 2 → ℝ ↦ (x 0 ^ 2 - 1) * x 1 + c * x 0) α =
      (if α = ![2, 1] then Real.sqrt 2 else 0) + (if α = ![1, 0] then c else 0) := by
  rw [finTwo_linear_hermite_eq c,
    mvGaussianHermiteCoeff_add_of_memLp (memLp_two_hermite_prod ![2, 1])
      ((memLp_two_hermite_prod ![1, 0]).const_smul c),
    mvGaussianHermiteCoeff_smul, mvGaussianHermiteCoeff_hermite_prod,
    mvGaussianHermiteCoeff_hermite_prod]
  have h1 : (∏ i : Fin 2, Real.sqrt (((![2, 1] : Fin 2 → ℕ) i).factorial : ℝ)) = Real.sqrt 2 := by
    simp [Fin.prod_univ_two]
  have h2 : (∏ i : Fin 2, Real.sqrt (((![1, 0] : Fin 2 → ℕ) i).factorial : ℝ)) = 1 := by
    simp [Fin.prod_univ_two]
  congr 1
  · by_cases h : α = ![2, 1]
    · subst h; simp [h1]
    · simp [h, Ne.symm h]
  · by_cases h : α = ![1, 0]
    · subst h; simp [h2]
    · simp [h, Ne.symm h]

/-- Exact normalized multi-index Hermite coefficients for the `Fin 2` witness
`f(x) = (x 0 ^ 2 - 1) * x 1 + 2 * x 0`. -/
theorem finTwo_witness_mvGaussianHermiteCoeff (α : Fin 2 → ℕ) :
    mvGaussianHermiteCoeff (fun x : Fin 2 → ℝ ↦ (x 0 ^ 2 - 1) * x 1 + 2 * x 0) α =
      (if α = ![2, 1] then Real.sqrt 2 else 0) + (if α = ![1, 0] then 2 else 0) :=
  coeff_finTwo_linear_hermite 2 α

private lemma tsum_finTwo_witness_series (ρ : Fin 2 → ℝ) :
    ∑' α : Fin 2 → ℕ,
      mvGaussianHermiteCoeff (fun x : Fin 2 → ℝ ↦ (x 0 ^ 2 - 1) * x 1 + 2 * x 0) α *
        mvGaussianHermiteCoeff (fun x : Fin 2 → ℝ ↦ (x 0 ^ 2 - 1) * x 1 + 3 * x 0) α *
        ∏ i : Fin 2, ρ i ^ α i =
      2 * ρ 0 ^ 2 * ρ 1 + 6 * ρ 0 := by
  have hne : (![2, 1] : Fin 2 → ℕ) ≠ ![1, 0] := by
    intro h; have h0 := congrFun h 0; norm_num at h0
  have hterm :
      (fun α : Fin 2 → ℕ ↦
        mvGaussianHermiteCoeff (fun x : Fin 2 → ℝ ↦ (x 0 ^ 2 - 1) * x 1 + 2 * x 0) α *
          mvGaussianHermiteCoeff (fun x : Fin 2 → ℝ ↦ (x 0 ^ 2 - 1) * x 1 + 3 * x 0) α *
          ∏ i : Fin 2, ρ i ^ α i) =
      fun α : Fin 2 → ℕ ↦
        (if α = ![2, 1] then 2 * ρ 0 ^ 2 * ρ 1 else 0) +
          (if α = ![1, 0] then 6 * ρ 0 else 0) := by
    ext α
    rw [coeff_finTwo_linear_hermite 2, coeff_finTwo_linear_hermite 3]
    by_cases h1 : α = ![2, 1]
    · subst h1
      simp only [↓reduceIte, hne, add_zero, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, pow_one]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linear_combination (ρ 0 ^ 2 * ρ 1) * hsq
    · by_cases h2 : α = ![1, 0]
      · subst h2
        simp only [h1, ↓reduceIte, zero_add, Fin.prod_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, pow_one, pow_zero, mul_one]
        ring
      · simp [h1, h2]
  rw [hterm, ((hasSum_ite_eq (![2, 1] : Fin 2 → ℕ) (2 * ρ 0 ^ 2 * ρ 1)).summable.tsum_add
    (hasSum_ite_eq (![1, 0] : Fin 2 → ℕ) (6 * ρ 0)).summable), tsum_ite_eq, tsum_ite_eq]

/-- **Positive `Fin 2` multi-mode expectation witness**: exact closed form
`2 ρ₀² ρ₁ + 6 ρ₀` across all `ρ : Fin 2 → [-1, 1]`. -/
theorem integral_mul_finTwo_witness_eq {ρ : Fin 2 → ℝ} (hρ : ∀ i, ρ i ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ p : Fin 2 → ℝ × ℝ,
        (((p 0).1 ^ 2 - 1) * (p 1).1 + 2 * (p 0).1) *
          (((p 0).2 ^ 2 - 1) * (p 1).2 + 3 * (p 0).2)
        ∂(tensorBivariateStdGaussian ρ) =
      2 * ρ 0 ^ 2 * ρ 1 + 6 * ρ 0 := by
  rw [integral_mul_tensorBivariateStdGaussian_eq_tsum (memLp_finTwo_linear_hermite 2)
    (memLp_finTwo_linear_hermite 3) hρ, tsum_finTwo_witness_series ρ]

/-- **Positive `Fin 2` multi-mode covariance witness**: exact closed form `2 ρ₀² ρ₁ + 6 ρ₀`. -/
theorem covariance_finTwo_witness_eq {ρ : Fin 2 → ℝ} (hρ : ∀ i, ρ i ∈ Set.Icc (-1 : ℝ) 1) :
    cov[fun p : Fin 2 → ℝ × ℝ ↦ ((p 0).1 ^ 2 - 1) * (p 1).1 + 2 * (p 0).1,
        fun p : Fin 2 → ℝ × ℝ ↦ ((p 0).2 ^ 2 - 1) * (p 1).2 + 3 * (p 0).2;
        tensorBivariateStdGaussian ρ] =
      2 * ρ 0 ^ 2 * ρ 1 + 6 * ρ 0 := by
  rw [covariance_tensorBivariateStdGaussian_eq_sub (memLp_finTwo_linear_hermite 2)
    (memLp_finTwo_linear_hermite 3) hρ]
  have hm : ∀ c : ℝ, ∫ x : Fin 2 → ℝ, ((x 0 ^ 2 - 1) * x 1 + c * x 0) ∂γ^[Fin 2] = 0 := fun c ↦ by
    rw [← mvGaussianHermiteCoeff_zero_index, coeff_finTwo_linear_hermite]
    have h01 : (0 : Fin 2 → ℕ) ≠ ![2, 1] := by intro h; have := congrFun h 0; norm_num at this
    have h02 : (0 : Fin 2 → ℕ) ≠ ![1, 0] := by intro h; have := congrFun h 0; norm_num at this
    simp [h01, h02]
  rw [hm 2, hm 3, mul_zero, sub_zero]
  exact integral_mul_finTwo_witness_eq hρ

/-- **Concrete Euclidean inner-product witness on `Fin 2`** with explicit unit vectors having
`⟪u 0, v 0⟫ = 1 / 2` and `⟪u 1, v 1⟫ = -(1 / 3)`, yielding exact expectation `17 / 6`. -/
theorem integral_mul_finTwo_inner_pi_stdGaussian_witness :
    let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![ !₂[1, 0], !₂[1, 0] ]
    let v : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![ !₂[1 / 2, Real.sqrt 3 / 2], !₂[-(1 / 3), 2 * Real.sqrt 2 / 3] ]
    ∫ x : Fin 2 → EuclideanSpace ℝ (Fin 2),
        ((inner ℝ (u 0) (x 0) ^ 2 - 1) * inner ℝ (u 1) (x 1) + 2 * inner ℝ (u 0) (x 0)) *
          ((inner ℝ (v 0) (x 0) ^ 2 - 1) * inner ℝ (v 1) (x 1) + 3 * inner ℝ (v 0) (x 0))
        ∂(Measure.pi fun _ : Fin 2 ↦ stdGaussian (EuclideanSpace ℝ (Fin 2))) =
      17 / 6 := by
  dsimp only
  set u : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![ !₂[1, 0], !₂[1, 0] ]
  set v : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![ !₂[1 / 2, Real.sqrt 3 / 2], !₂[-(1 / 3), 2 * Real.sqrt 2 / 3] ]
  have hu : ∀ i : Fin 2, ‖u i‖ = 1 := fun i ↦ by
    fin_cases i <;>
      · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq]
        simp [u, Fin.sum_univ_two]
  have hv : ∀ i : Fin 2, ‖v i‖ = 1 := fun i ↦ by
    fin_cases i
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq]
      simp only [v, Fin.sum_univ_two, Fin.isValue]
      change (1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1
      have hs3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      rw [hs3]; norm_num
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq]
      simp only [v, Fin.sum_univ_two, Fin.isValue]
      change (-(1 / 3 : ℝ)) ^ 2 + (2 * Real.sqrt 2 / 3) ^ 2 = 1
      have hs2 : (2 * Real.sqrt 2 / 3) ^ 2 = 8 / 9 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      rw [hs2]; norm_num
  have h0 : inner ℝ (u 0) (v 0) = 1 / 2 := by simp [u, v, PiLp.inner_apply, Fin.sum_univ_two]
  have h1 : inner ℝ (u 1) (v 1) = -(1 / 3) := by simp [u, v, PiLp.inner_apply, Fin.sum_univ_two]
  rw [integral_mul_pi_inner_stdGaussian_eq_tsum hu hv (memLp_finTwo_linear_hermite 2)
    (memLp_finTwo_linear_hermite 3),
    tsum_finTwo_witness_series (fun i ↦ inner ℝ (u i) (v i)), h0, h1]
  norm_num

/-- **Even quadratic attainment witness** on `Fin 2`: `h(x) = x 0 * x 1` is even, has
`Var[h; γ^{Fin 2}] = 1`, and satisfies `cov[h ∘ π₁, h ∘ π₂; μ_ρ] = ρ 0 * ρ 1`, attaining the
quadratic bound `r² * Var[h]` when `ρ 0 = ρ 1 = r`. -/
theorem covariance_finTwo_even_prod_eq {ρ : Fin 2 → ℝ} (hρ : ∀ i, ρ i ∈ Set.Icc (-1 : ℝ) 1) :
    (∀ x : Fin 2 → ℝ, (-x 0) * (-x 1) = x 0 * x 1) ∧
    Var[fun x : Fin 2 → ℝ ↦ x 0 * x 1; γ^[Fin 2]] = 1 ∧
    cov[fun p : Fin 2 → ℝ × ℝ ↦ (p 0).1 * (p 1).1,
        fun p : Fin 2 → ℝ × ℝ ↦ (p 0).2 * (p 1).2; tensorBivariateStdGaussian ρ] =
      ρ 0 * ρ 1 := by
  have heq :
      (fun x : Fin 2 → ℝ ↦ x 0 * x 1) =
        fun x ↦ ∏ i : Fin 2, aeval (x i) (Polynomial.hermite ((![1, 1] : Fin 2 → ℕ) i)) := by
    ext x; simp [Fin.prod_univ_two]
  have hmem : MemLp (fun x : Fin 2 → ℝ ↦ x 0 * x 1) 2 γ^[Fin 2] := by
    rw [heq]; exact memLp_two_hermite_prod ![1, 1]
  have hcoeff : ∀ α : Fin 2 → ℕ,
      mvGaussianHermiteCoeff (fun x : Fin 2 → ℝ ↦ x 0 * x 1) α = if α = ![1, 1] then 1 else 0 :=
    fun α ↦ by
      rw [heq, mvGaussianHermiteCoeff_hermite_prod]
      have hfac : (∏ i : Fin 2, Real.sqrt (((![1, 1] : Fin 2 → ℕ) i).factorial : ℝ)) = 1 := by
        simp [Fin.prod_univ_two]
      by_cases h : α = ![1, 1]
      · subst h; simp [hfac]
      · simp [h, Ne.symm h]
  refine ⟨fun x ↦ by ring, ?_, ?_⟩
  · rw [← tsum_ne_zero_mvGaussianHermiteCoeff_sq hmem]
    have hne : (![1, 1] : Fin 2 → ℕ) ≠ 0 := by intro h; have := congrFun h 0; norm_num at this
    let a₀ : {α : Fin 2 → ℕ // α ≠ 0} := ⟨![1, 1], hne⟩
    have hterm :
        (fun α : {α : Fin 2 → ℕ // α ≠ 0} ↦
          mvGaussianHermiteCoeff (fun x : Fin 2 → ℝ ↦ x 0 * x 1) α.1 ^ 2) =
        fun α ↦ if α = a₀ then (1 : ℝ) else 0 := by
      ext α; rw [hcoeff]
      by_cases h : α = a₀
      · subst h; simp [a₀]
      · simp [h, show α.1 ≠ ![1, 1] from fun hs ↦ h (Subtype.ext hs)]
    rw [hterm, tsum_ite_eq]
  · have hm₁ : ∫ x : Fin 2 → ℝ, x 0 * x 1 ∂γ^[Fin 2] = 0 := by
      rw [← mvGaussianHermiteCoeff_zero_index, hcoeff]
      have h0 : (0 : Fin 2 → ℕ) ≠ ![1, 1] := by intro h; have := congrFun h 0; norm_num at this
      simp [h0]
    rw [covariance_tensorBivariateStdGaussian_eq_sub hmem hmem hρ, hm₁, mul_zero, sub_zero,
      integral_mul_tensorBivariateStdGaussian_eq_tsum hmem hmem hρ]
    have hterm :
        (fun α : Fin 2 → ℕ ↦
          mvGaussianHermiteCoeff (fun x : Fin 2 → ℝ ↦ x 0 * x 1) α *
            mvGaussianHermiteCoeff (fun x : Fin 2 → ℝ ↦ x 0 * x 1) α *
            ∏ i : Fin 2, ρ i ^ α i) =
        fun α ↦ if α = ![1, 1] then ρ 0 * ρ 1 else 0 := by
      ext α; rw [hcoeff]
      by_cases h : α = ![1, 1]
      · subst h; simp [Fin.prod_univ_two]
      · simp [h]
    rw [hterm, tsum_ite_eq]

private lemma map_snd_bivariateStdGaussian_of_one_lt_abs {r : ℝ} (hr : 1 < |r|) :
    (bivariateStdGaussian r).map Prod.snd = (gaussianReal 0 1).map (fun u : ℝ ↦ r * u) := by
  have hle : 1 - r ^ 2 ≤ 0 := by
    have : 1 < r ^ 2 := by simpa [sq_abs] using sq_lt_sq' (by linarith) hr
    linarith
  rw [bivariateStdGaussian_def, Measure.map_map measurable_snd (by fun_prop)]
  have hcomp :
      (Prod.snd ∘ fun p : ℝ × ℝ ↦ (p.1, r * p.1 + Real.sqrt (1 - r ^ 2) * p.2)) =
        (fun u : ℝ ↦ r * u) ∘ Prod.fst := by
    ext p; simp [Real.sqrt_eq_zero_of_nonpos hle]
  rw [hcomp, ← Measure.map_map (by fun_prop) measurable_fst]
  simp

/-- **Sharpness witness (marginal failure)**: if `1 < |ρ i₀|` for some `i₀ : ι`, then the second
coordinate-tuple marginal of `tensorBivariateStdGaussian ρ` fails to equal `γ^ι`. -/
theorem not_map_snd_tensorBivariateStdGaussian_of_one_lt_abs {ι : Type*} [Fintype ι]
    {ρ : ι → ℝ} {i₀ : ι} (hρ : 1 < |ρ i₀|) :
    (tensorBivariateStdGaussian ρ).map (fun p : ι → ℝ × ℝ ↦ fun i ↦ (p i).2) ≠ γ^[ι] := by
  intro heq
  have heval := congrArg (Measure.map (Function.eval i₀)) heq
  rw [Measure.map_map (measurable_pi_apply i₀) (by fun_prop)] at heval
  have hlhs :
      (tensorBivariateStdGaussian ρ).map (fun p : ι → ℝ × ℝ ↦ (p i₀).2) =
        (bivariateStdGaussian (ρ i₀)).map Prod.snd := by
    rw [show (fun p : ι → ℝ × ℝ ↦ (p i₀).2) = Prod.snd ∘ (fun p : ι → ℝ × ℝ ↦ p i₀) from rfl,
      ← Measure.map_map measurable_snd (measurable_pi_apply i₀),
      (measurePreserving_eval_tensorBivariateStdGaussian ρ i₀).map_eq]
  have hrhs : γ^[ι].map (Function.eval i₀) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) i₀).map_eq
  rw [show (Function.eval i₀ ∘ fun p : ι → ℝ × ℝ ↦ fun i ↦ (p i).2) =
      fun p : ι → ℝ × ℝ ↦ (p i₀).2 from rfl, hlhs, hrhs,
    map_snd_bivariateStdGaussian_of_one_lt_abs hρ] at heval
  have hint := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ^ 2 ∂μ) heval
  rw [integral_map (by fun_prop) (by fun_prop)] at hint
  have h1 : ∫ x : ℝ, (ρ i₀ * x) ^ 2 ∂(gaussianReal 0 1) = ρ i₀ ^ 2 := by
    have hpt : (fun x : ℝ ↦ (ρ i₀ * x) ^ 2) = fun x ↦ ρ i₀ ^ 2 * x ^ 2 := funext fun x ↦ by ring
    rw [hpt, integral_const_mul, integral_sq_gaussianReal_zero_one, mul_one]
  rw [h1, integral_sq_gaussianReal_zero_one] at hint
  have hgt : 1 < ρ i₀ ^ 2 := by simpa [sq_abs] using sq_lt_sq' (by linarith) hρ
  linarith

/-- **Sharpness witness (chaos formula failure under `μ_ρ`)**: if `1 < |ρ i₀|`, taking `f = 1`
and `g(x) = x i₀ ^ 2 - 1` produces `f, g ∈ L²(γ^ι)` for which the multivariate Hermite chaos
series sums to `0` while the `μ_ρ`-expectation equals `ρ i₀ ^ 2 - 1 > 0`. -/
theorem not_chaos_expansion_tensorBivariateStdGaussian_of_one_lt_abs {ι : Type*} [Fintype ι]
    {ρ : ι → ℝ} {i₀ : ι} (hρ : 1 < |ρ i₀|) :
    let f : (ι → ℝ) → ℝ := fun _ ↦ 1
    let g : (ι → ℝ) → ℝ := fun x ↦ x i₀ ^ 2 - 1
    MemLp f 2 γ^[ι] ∧ MemLp g 2 γ^[ι] ∧
      ∫ p : ι → ℝ × ℝ, f (fun i ↦ (p i).1) * g (fun i ↦ (p i).2)
        ∂(tensorBivariateStdGaussian ρ) ≠
      ∑' α : ι → ℕ,
        mvGaussianHermiteCoeff f α * mvGaussianHermiteCoeff g α * ∏ i : ι, ρ i ^ α i := by
  classical
  dsimp only
  let f : (ι → ℝ) → ℝ := fun _ ↦ 1
  let g : (ι → ℝ) → ℝ := fun x ↦ x i₀ ^ 2 - 1
  have hf_lp : MemLp f 2 γ^[ι] := memLp_const 1
  have hg_eq :
      g = fun x : ι → ℝ ↦ ∏ i : ι, aeval (x i) (Polynomial.hermite (if i = i₀ then 2 else 0)) := by
    ext x
    rw [Finset.prod_eq_single i₀ (fun j _ hj ↦ by simp [hj])
      (fun hmem ↦ absurd (Finset.mem_univ i₀) hmem), ite_eq_left rfl, aeval_hermite_two]
  have hg_lp : MemLp g 2 γ^[ι] := by
    rw [hg_eq]; exact memLp_two_hermite_prod (fun i ↦ if i = i₀ then 2 else 0)
  have hg0 : mvGaussianHermiteCoeff g 0 = 0 := by
    rw [hg_eq, mvGaussianHermiteCoeff_hermite_prod]
    have hne : (fun i : ι ↦ if i = i₀ then 2 else 0) ≠ 0 := by
      intro h; have := congrFun h i₀; simp at this
    simp [hne]
  have hsum_zero :
      (∑' α : ι → ℕ,
        mvGaussianHermiteCoeff f α * mvGaussianHermiteCoeff g α * ∏ i : ι, ρ i ^ α i) = 0 := by
    have hzero : ∀ α : ι → ℕ,
        mvGaussianHermiteCoeff f α * mvGaussianHermiteCoeff g α * ∏ i : ι, ρ i ^ α i = 0 := by
      intro α
      by_cases hα : α = 0
      · subst hα; simp [hg0]
      · simp [show mvGaussianHermiteCoeff f α = 0 by simp [f, mvGaussianHermiteCoeff_const, hα]]
    simp [hzero]
  have hint :
      ∫ p : ι → ℝ × ℝ, f (fun i ↦ (p i).1) * g (fun i ↦ (p i).2)
        ∂(tensorBivariateStdGaussian ρ) = ρ i₀ ^ 2 - 1 := by
    have heval_eq :
        (fun p : ι → ℝ × ℝ ↦ f (fun i ↦ (p i).1) * g (fun i ↦ (p i).2)) =
          fun p : ι → ℝ × ℝ ↦ (p i₀).2 ^ 2 - 1 := by ext p; simp [f, g]
    have hstep1 :
        ∫ p : ι → ℝ × ℝ, (p i₀).2 ^ 2 - 1 ∂(tensorBivariateStdGaussian ρ) =
          ∫ q : ℝ × ℝ, q.2 ^ 2 - 1 ∂(bivariateStdGaussian (ρ i₀)) := by
      have hc := (measurePreserving_eval_tensorBivariateStdGaussian ρ i₀).hasLaw.integral_comp
        (f := fun q : ℝ × ℝ ↦ q.2 ^ 2 - 1) (by fun_prop)
      simpa only [Function.comp_def] using hc
    have hstep2 :
        ∫ q : ℝ × ℝ, q.2 ^ 2 - 1 ∂(bivariateStdGaussian (ρ i₀)) =
          ∫ y : ℝ, (y ^ 2 - 1) ∂((bivariateStdGaussian (ρ i₀)).map Prod.snd) :=
      (integral_map measurable_snd.aemeasurable (f := fun y : ℝ ↦ y ^ 2 - 1) (by fun_prop)).symm
    rw [heval_eq, hstep1, hstep2, map_snd_bivariateStdGaussian_of_one_lt_abs hρ,
      integral_map (by fun_prop) (by fun_prop)]
    have hpt : (fun u : ℝ ↦ (ρ i₀ * u) ^ 2 - 1) = fun u ↦ ρ i₀ ^ 2 * u ^ 2 - 1 :=
      funext fun u ↦ by ring
    have hsq_int : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 1) :=
      (TauCeti.memLp_two_eval_gaussianReal 0 1 Polynomial.X).integrable_sq.congr
        (Eventually.of_forall fun _ ↦ by simp)
    rw [hpt, integral_sub (hsq_int.const_mul _) (integrable_const 1),
      integral_const_mul, integral_sq_gaussianReal_zero_one, integral_const]
    simp
  refine ⟨hf_lp, hg_lp, ?_⟩
  rw [hint, hsum_zero]
  have hgt : 1 < ρ i₀ ^ 2 := by simpa [sq_abs] using sq_lt_sq' (by linarith) hρ
  linarith

/-- **Model-independent impossibility witness**: if `1 < |ρ i₀|`, then no probability measure `μ`
on `ι → ℝ × ℝ` having both coordinate-tuple marginals equal to `γ^ι` can satisfy the `α = e_{i₀}`
linear covariance relation `∫ p, (p i₀).1 * (p i₀).2 ∂μ = ρ i₀`. -/
theorem not_exists_measure_chaos_identity_of_one_lt_abs {ι : Type*} [Fintype ι]
    {ρ : ι → ℝ} {i₀ : ι} (hρ : 1 < |ρ i₀|) :
    ¬ ∃ μ : Measure (ι → ℝ × ℝ), IsProbabilityMeasure μ ∧
      μ.map (fun p : ι → ℝ × ℝ ↦ fun i ↦ (p i).1) = γ^[ι] ∧
      μ.map (fun p : ι → ℝ × ℝ ↦ fun i ↦ (p i).2) = γ^[ι] ∧
      ∫ p : ι → ℝ × ℝ, (p i₀).1 * (p i₀).2 ∂μ = ρ i₀ := by
  classical
  rintro ⟨μ, hprob, hm₁, hm₂, heq⟩
  have hid1 : MemLp (fun x : ι → ℝ ↦ x i₀) 2 γ^[ι] := by
    have he : (fun x : ι → ℝ ↦ x i₀) =
        fun x ↦ ∏ i : ι, aeval (x i) (Polynomial.hermite (if i = i₀ then 1 else 0)) := by
      ext x
      rw [Finset.prod_eq_single i₀ (fun j _ hj ↦ by simp [hj])
        (fun hmem ↦ absurd (Finset.mem_univ i₀) hmem)]
      simp
    rw [he]
    exact memLp_two_hermite_prod (fun i ↦ if i = i₀ then 1 else 0)
  have hmp₁ : MeasurePreserving (fun p : ι → ℝ × ℝ ↦ fun i ↦ (p i).1) μ γ^[ι] :=
    ⟨by fun_prop, hm₁⟩
  have hmp₂ : MeasurePreserving (fun p : ι → ℝ × ℝ ↦ fun i ↦ (p i).2) μ γ^[ι] :=
    ⟨by fun_prop, hm₂⟩
  have hp₁ : MemLp (fun p : ι → ℝ × ℝ ↦ (p i₀).1) 2 μ := hid1.comp_measurePreserving hmp₁
  have hp₂ : MemLp (fun p : ι → ℝ × ℝ ↦ (p i₀).2) 2 μ := hid1.comp_measurePreserving hmp₂
  let u := hp₁.toLp (fun p : ι → ℝ × ℝ ↦ (p i₀).1)
  let v := hp₂.toLp (fun p : ι → ℝ × ℝ ↦ (p i₀).2)
  have hinner : inner ℝ u v = ρ i₀ := by
    rw [L2.inner_def, ← heq]
    refine integral_congr_ae ?_
    filter_upwards [hp₁.coeFn_toLp, hp₂.coeFn_toLp] with p hp₁' hp₂'
    rw [hp₁', hp₂', RCLike.inner_apply, conj_trivial, mul_comm]
  have hnorm_sq : ∀ (w : Lp ℝ 2 μ) (f : (ι → ℝ × ℝ) → ℝ),
      (⇑w =ᵐ[μ] f) → (∫ p, f p ^ 2 ∂μ = 1) → ‖w‖ = 1 := fun w f hae hsq ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg w) zero_le_one, one_pow, ← Lp.integral_norm_sq_eq_norm_sq, ← hsq]
    refine integral_congr_ae (hae.mono fun p hp ↦ ?_)
    dsimp only; rw [hp, Real.norm_eq_abs, sq_abs]
  have hγ_sq : ∫ x : ι → ℝ, x i₀ ^ 2 ∂γ^[ι] = 1 := by
    have hmp : MeasurePreserving (Function.eval i₀) γ^[ι] (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) i₀
    have hcomp := hmp.hasLaw.integral_comp (f := fun y : ℝ ↦ y ^ 2) (by fun_prop)
    simpa only [Function.comp_def, integral_sq_gaussianReal_zero_one] using hcomp
  have hsq_meas : AEStronglyMeasurable (fun x : ι → ℝ ↦ x i₀ ^ 2) γ^[ι] :=
    ((measurable_pi_apply i₀).pow_const 2).aestronglyMeasurable
  have hu_norm : ‖u‖ = 1 := hnorm_sq u _ hp₁.coeFn_toLp (by
    simpa only [Function.comp_def, hγ_sq] using hmp₁.hasLaw.integral_comp hsq_meas)
  have hv_norm : ‖v‖ = 1 := hnorm_sq v _ hp₂.coeFn_toLp (by
    simpa only [Function.comp_def, hγ_sq] using hmp₂.hasLaw.integral_comp hsq_meas)
  have hcs : |ρ i₀| ≤ 1 := by
    calc |ρ i₀| = |inner ℝ u v| := by rw [hinner]
      _ ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
      _ = 1 := by rw [hu_norm, hv_norm, mul_one]
  linarith

end Witnesses

end ProbabilityTheory
