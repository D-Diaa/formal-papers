module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Basic.Real.Sign
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import TauCeti.NumberTheory.LFunctions.Theta.Decay
public import TauCeti.NumberTheory.LFunctions.Theta.GammaIntegral
public import TauCeti.NumberTheory.LFunctions.Theta.Inversion

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Odd-Twisted Archimedean Gaussians for Primitive Ray Class Characters

For a number field `K` and a finite subset `S` of its real infinite places, the twisted archimedean
Gaussian
`twistedArchGaussian S y x = (∏ w ∈ S, √(y w) * x_w) * exp (-π ∑ w, y w * |x_w|²)`
generalizes `archGaussian y x` to primitive ray class characters whose conductor has infinite part
`S`. It retains every structural property of `archGaussian`:

1. **Shifted Poisson summation** (`tsum_twistedArchGaussian_idealLattice_add`):
   `∑' x : idealLattice K I, twistedArchGaussian S y (v + x)` transforms to the dual lattice sum
   with factor `covol(σ(I))⁻¹ * (-I)^#S * archNorm(y)^(-1/2)` and additive twist
   `cexp (2πi ⟨v, ξ⟩)`.
2. **Self-duality up to `(-I)^#S`** (`mixedFourier_twistedArchGaussian`):
   `mixedFourier K (twistedArchGaussian S y) ξ` equals
   `(-I)^#S * archNorm(y)^(-1/2) * twistedArchGaussian S y⁻¹ ξ`.
3. **Unit equivariance** (`twistedArchGaussian_unit_smul`):
   moving a unit `u : (𝓞 K)ˣ` from the lattice point to the parameter extracts the sign product
   `∏ w ∈ S, Real.sign (u_w)` and acts on `y` by `unitScale u y`.
4. **Gamma integral** (`integral_twistedArchGaussian_mul_archNorm_cpow`):
   integrating against `archNorm(y)^(s/2) d×y` produces
   `(∏ w ∈ S, Real.sign x_w) * Γ_ℝ(s)^(r₁ - #S) * Γ_ℝ(s + 1)^#S * Γ_ℝ(2s)^r₂ * |N(x)|^(-s)`.
5. **Uniform domination** (`norm_twistedArchGaussian_le_archGaussian_half`):
   `‖twistedArchGaussian S y x‖ ≤ ‖archGaussian ((1/2 : ℝ) • y) x‖`, giving immediate absolute
   summability and stretched-exponential decay.

## Main declarations

- `TauCeti.LFunctions.twistedArchGaussian`: the twisted archimedean Gaussian.
- `TauCeti.LFunctions.mixedFourier_twistedArchGaussian`: Fourier inversion formula.
- `TauCeti.LFunctions.tsum_twistedArchGaussian_idealLattice_add`: shifted Poisson summation.
- `TauCeti.LFunctions.twistedArchGaussian_unit_smul`: unit action equivariance.
- `TauCeti.LFunctions.integrable_twistedArchGaussian_mul_archNorm_cpow`,
  `TauCeti.LFunctions.integral_twistedArchGaussian_mul_archNorm_cpow`: gamma integral evaluation.
- `TauCeti.LFunctions.norm_twistedArchGaussian_le_archGaussian_half`: Gaussian majorant.
-/

public section

noncomputable section

open Complex MeasureTheory Set NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  TauCeti.NumberField.mixedEmbedding TauCeti.NumberField.Units
open scoped Real SchwartzMap FourierTransform nonZeroDivisors

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-! ### Definition and elementary properties -/

/-- The twisted archimedean Gaussian associated to a finite set `S` of real infinite places:
`(∏ w ∈ S, √(y w) * x_w) * exp (-π ∑ w, y w * |x_w|²)`. When `S = ∅` this coincides with
`archGaussian y x`. -/
def twistedArchGaussian (S : Finset {w : InfinitePlace K // w.IsReal})
    (y : realSpace K) (x : mixedSpace K) : ℂ :=
  ((∏ w ∈ S, √(y w.1) * x.1 w : ℝ) : ℂ) * archGaussian y x

theorem twistedArchGaussian_def (S : Finset {w : InfinitePlace K // w.IsReal})
    (y : realSpace K) (x : mixedSpace K) :
    twistedArchGaussian S y x = ((∏ w ∈ S, √(y w.1) * x.1 w : ℝ) : ℂ) * archGaussian y x := by
  rfl

@[simp]
theorem twistedArchGaussian_empty (y : realSpace K) (x : mixedSpace K) :
    twistedArchGaussian (K := K) ∅ y x = archGaussian y x := by
  simp [twistedArchGaussian_def]

@[simp]
theorem twistedArchGaussian_zero_of_nonempty {S : Finset {w : InfinitePlace K // w.IsReal}}
    (hS : S.Nonempty) (y : realSpace K) : twistedArchGaussian S y 0 = 0 := by
  obtain ⟨w, hw⟩ := hS
  have hprod : ∏ v ∈ S, √(y v.1) * ((0 : mixedSpace K).1 v) = 0 :=
    Finset.prod_eq_zero hw (by simp)
  rw [twistedArchGaussian_def, hprod, Complex.ofReal_zero, zero_mul]

theorem continuous_twistedArchGaussian_left (S : Finset {w : InfinitePlace K // w.IsReal})
    (x : mixedSpace K) : Continuous fun y : realSpace K ↦ twistedArchGaussian S y x := by
  simp only [twistedArchGaussian_def]
  refine Continuous.mul ?_ (continuous_archGaussian x)
  exact Complex.continuous_ofReal.comp <| by fun_prop

/-- The twisted Gaussian at parameter `y` is the twisted Gaussian at `1` evaluated at the
square-root dilation of `x`. -/
theorem twistedArchGaussian_one_archGaussianDilation
    (S : Finset {w : InfinitePlace K // w.IsReal}) (y : realSpace K) (hy : ∀ w, 0 < y w)
    (x : mixedSpace K) :
    twistedArchGaussian S 1 (archGaussianDilation y hy x) = twistedArchGaussian S y x := by
  rw [twistedArchGaussian_def, twistedArchGaussian_def, archGaussian_one_archGaussianDilation y hy]
  congr 2
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  simp only [Pi.one_apply, Real.sqrt_one, one_mul, archGaussianDilation_apply, Prod.fst_mul,
    Pi.mul_apply, mixedSpaceOfRealSpace_apply]

private theorem real_sign_mul_abs (t : ℝ) : Real.sign t * |t| = t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

/-- Moving a unit `u : (𝓞 K)ˣ` from the lattice variable to the archimedean parameter extracts
the product of real signs of `u` at `S` and acts on `y` by `unitScale u y`. -/
theorem twistedArchGaussian_unit_smul (S : Finset {w : InfinitePlace K // w.IsReal})
    (u : (𝓞 K)ˣ) (y : realSpace K) (x : mixedSpace K) :
    twistedArchGaussian S y (u • x) =
      ((∏ w ∈ S, Real.sign (embedding_of_isReal w.2 (u : K)) : ℝ) : ℂ) *
        twistedArchGaussian S (unitScale u y) x := by
  rw [twistedArchGaussian_def, twistedArchGaussian_def, archGaussian_unit_smul, ← mul_assoc,
    ← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
  congr 2
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have hreal : (u • x).1 w = embedding_of_isReal w.2 (u : K) * x.1 w := by
    rw [unitSMul_smul, Prod.fst_mul, Pi.mul_apply]
    rfl
  have habs : |embedding_of_isReal w.2 (u : K)| = w.1 (u : K) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, embedding_of_isReal_apply w.2,
      InfinitePlace.norm_embedding_eq]
  have hsign : Real.sign (embedding_of_isReal w.2 (u : K)) * w.1 (u : K) =
      embedding_of_isReal w.2 (u : K) := by
    rw [← habs, real_sign_mul_abs]
  have hsqrt : √(unitScale u y w.1) = w.1 (u : K) * √(y w.1) := by
    rw [unitScale_apply, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by rw [← habs]; exact abs_nonneg _)]
  rw [hreal, hsqrt]
  calc √(y w.1) * (embedding_of_isReal w.2 (u : K) * x.1 w)
      = √(y w.1) * ((Real.sign (embedding_of_isReal w.2 (u : K)) * w.1 (u : K)) * x.1 w) := by
        rw [hsign]
    _ = Real.sign (embedding_of_isReal w.2 (u : K)) * (w.1 (u : K) * √(y w.1) * x.1 w) := by
        ring

/-- Pointwise domination by `archGaussian ((1/2 : ℝ) • y) x` for any positive parameter `y`. -/
theorem norm_twistedArchGaussian_le_archGaussian_half
    (S : Finset {w : InfinitePlace K // w.IsReal}) {y : realSpace K} (hy : ∀ w, 0 < y w)
    (x : mixedSpace K) :
    ‖twistedArchGaussian S y x‖ ≤ ‖archGaussian ((1 / 2 : ℝ) • y) x‖ := by
  classical
  have h1d (w : {w : InfinitePlace K // w.IsReal}) :
      |√(y w.1) * x.1 w| ≤ Real.exp (Real.pi / 2 * (y w.1 * normAtPlace w.1 x ^ 2)) := by
    set u := √(Real.pi * y w.1) * |x.1 w|
    have hu : 0 ≤ u := by positivity
    have hsq : u ^ 2 = Real.pi * (y w.1 * normAtPlace w.1 x ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg Real.pi_pos.le (hy w.1).le), sq_abs,
        normAtPlace_apply_of_isReal w.2, Real.norm_eq_abs, sq_abs]
      ring
    have hexp_sq : u ^ 2 ≤ Real.exp (u ^ 2) := by
      linarith [Real.add_one_le_exp (u ^ 2)]
    have hu_le : u ≤ Real.exp (u ^ 2 / 2) := by
      have h1 := Real.sqrt_le_sqrt hexp_sq
      rw [Real.sqrt_sq hu, ← Real.exp_half] at h1
      simpa only [div_eq_mul_inv, mul_comm] using h1
    have hpi : (1 : ℝ) ≤ √Real.pi := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    have habs : |√(y w.1) * x.1 w| ≤ u := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      dsimp only [u]
      rw [Real.sqrt_mul Real.pi_pos.le]
      calc √(y w.1) * |x.1 w| = 1 * (√(y w.1) * |x.1 w|) := (one_mul _).symm
        _ ≤ √Real.pi * (√(y w.1) * |x.1 w|) :=
          mul_le_mul_of_nonneg_right hpi (by positivity)
        _ = √Real.pi * √(y w.1) * |x.1 w| := by ring
    exact habs.trans (by rw [hsq] at hu_le; convert hu_le using 2; ring)
  have hprod_le : |∏ w ∈ S, √(y w.1) * x.1 w| ≤
      Real.exp (Real.pi / 2 * ∑ w : InfinitePlace K, y w * normAtPlace w x ^ 2) := by
    rw [Finset.abs_prod]
    calc ∏ w ∈ S, |√(y w.1) * x.1 w|
        ≤ ∏ w ∈ S, Real.exp (Real.pi / 2 * (y w.1 * normAtPlace w.1 x ^ 2)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun w _ ↦ h1d w
      _ = Real.exp (∑ w ∈ S, Real.pi / 2 * (y w.1 * normAtPlace w.1 x ^ 2)) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (Real.pi / 2 * ∑ w : InfinitePlace K, y w * normAtPlace w x ^ 2) := by
          apply Real.exp_le_exp.mpr
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsub : S.image Subtype.val ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_image (f := fun w : InfinitePlace K ↦ y w * normAtPlace w x ^ 2)
            (fun a _ b _ h ↦ Subtype.ext h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ ↦
            mul_nonneg (hy w).le (sq_nonneg _)
  rw [twistedArchGaussian_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    archGaussian_apply, archGaussian_apply, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, Real.abs_exp]
  calc |∏ w ∈ S, √(y w.1) * x.1 w| *
        Real.exp (-Real.pi * ∑ w, y w * normAtPlace w x ^ 2)
      ≤ Real.exp (Real.pi / 2 * ∑ w, y w * normAtPlace w x ^ 2) *
        Real.exp (-Real.pi * ∑ w, y w * normAtPlace w x ^ 2) :=
        mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos _).le
    _ = Real.exp (-Real.pi * ∑ w, ((1 / 2 : ℝ) • y) w * normAtPlace w x ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        ring

/-! ### Schwartz regularity and lattice summability -/

/-- Absolute convergence of `twistedArchGaussian` over any shifted discrete lattice. -/
theorem summable_twistedArchGaussian_add (S : Finset {w : InfinitePlace K // w.IsReal})
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    (y : realSpace K) (hy : ∀ w, 0 < y w) (v : mixedSpace K) :
    Summable fun x : L ↦ twistedArchGaussian S y (v + x) := by
  classical
  let step : {w : InfinitePlace K // w.IsReal} → 𝓢(mixedSpace K, ℂ) → 𝓢(mixedSpace K, ℂ) :=
    fun w f ↦ SchwartzMap.smulLeftCLM ℂ (fun x : mixedSpace K ↦ ((√(y w.1) * x.1 w : ℝ) : ℂ)) f
  have htemp (w : {w : InfinitePlace K // w.IsReal}) :
      Function.HasTemperateGrowth (fun x : mixedSpace K ↦ ((√(y w.1) * x.1 w : ℝ) : ℂ)) := by
    let T : mixedSpace K →L[ℝ] ℂ := Complex.ofRealCLM.comp
      (√(y w.1) • ((ContinuousLinearMap.proj w).comp (ContinuousLinearMap.fst ℝ _ _)))
    have hT : (fun x : mixedSpace K ↦ ((√(y w.1) * x.1 w : ℝ) : ℂ)) = T := by
      ext x; simp [T]
    rw [hT]
    exact T.hasTemperateGrowth
  have hstep (w : {w : InfinitePlace K // w.IsReal}) (f : 𝓢(mixedSpace K, ℂ)) (x : mixedSpace K) :
      step w f x = ((√(y w.1) * x.1 w : ℝ) : ℂ) * f x := by
    dsimp only [step]
    rw [SchwartzMap.smulLeftCLM_apply_apply (htemp w)]
    rfl
  let g : 𝓢(mixedSpace K, ℂ) := S.toList.foldr step (archGaussianSchwartz y hy)
  have hfold (l : List {w : InfinitePlace K // w.IsReal}) (x : mixedSpace K) :
      (l.foldr step (archGaussianSchwartz y hy)) x =
        (((l.map fun w ↦ √(y w.1) * x.1 w).prod : ℝ) : ℂ) * archGaussian y x := by
    induction l with
    | nil => simp [archGaussianSchwartz_apply]
    | cons w t ih =>
      rw [List.foldr_cons, hstep, ih, List.map_cons, List.prod_cons]
      push_cast
      ring
  have hg (x : mixedSpace K) : g x = twistedArchGaussian S y x := by
    rw [hfold, twistedArchGaussian_def]
    congr 2
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  simpa [hg] using ZLattice.summable_poisson_left L g v

/-- Absolute convergence of `twistedArchGaussian` over any discrete lattice. -/
theorem summable_twistedArchGaussian (S : Finset {w : InfinitePlace K // w.IsReal})
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    (y : realSpace K) (hy : ∀ w, 0 < y w) :
    Summable fun x : L ↦ twistedArchGaussian S y x := by
  simpa using summable_twistedArchGaussian_add S L y hy 0

/-! ### One-dimensional odd Gaussian Fourier transform -/

private theorem integrable_mul_cexp_neg_pi_sq (ξ : ℝ) :
    Integrable (fun x : ℝ ↦ (x : ℂ) * cexp (-Real.pi * (x : ℂ) ^ 2 +
      (-2 * Real.pi * I * (ξ : ℂ)) * x)) := by
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-Real.pi / 2 * x ^ 2)) := by
    have h : 0 < Real.pi / 2 := by positivity
    simpa [neg_div] using integrable_exp_neg_mul_sq h
  refine hint.mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
  have hnorm : ‖cexp (-Real.pi * (x : ℂ) ^ 2 + (-2 * Real.pi * I * (ξ : ℂ)) * x)‖ =
      Real.exp (-Real.pi * x ^ 2) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sq]
  rw [norm_mul, hnorm, Complex.norm_real, Real.norm_eq_abs]
  set u := √Real.pi * |x|
  have hu : 0 ≤ u := by positivity
  have hsq : u ^ 2 = Real.pi * x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le, sq_abs]
  have hu_le : u ≤ Real.exp (u ^ 2 / 2) := by
    have h1 := Real.sqrt_le_sqrt
      (by linarith [Real.add_one_le_exp (u ^ 2)] : u ^ 2 ≤ Real.exp (u ^ 2))
    rw [Real.sqrt_sq hu, ← Real.exp_half] at h1
    simpa only [div_eq_mul_inv, mul_comm] using h1
  have hpi : (1 : ℝ) ≤ √Real.pi := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have hx_le : |x| ≤ Real.exp (Real.pi * x ^ 2 / 2) := by
    calc |x| = 1 * |x| := (one_mul _).symm
      _ ≤ √Real.pi * |x| := mul_le_mul_of_nonneg_right hpi (abs_nonneg _)
      _ = u := rfl
      _ ≤ Real.exp (Real.pi * x ^ 2 / 2) := hsq ▸ hu_le
  calc |x| * Real.exp (-Real.pi * x ^ 2)
      ≤ Real.exp (Real.pi * x ^ 2 / 2) * Real.exp (-Real.pi * x ^ 2) :=
        mul_le_mul_of_nonneg_right hx_le (Real.exp_pos _).le
    _ = Real.exp (-Real.pi / 2 * x ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring

private theorem fourier_real_gaussian_one (ξ : ℝ) :
    ∫ x : ℝ, (𝐞 (-x * ξ) • ((Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ)) =
      ((Real.exp (-Real.pi * ξ ^ 2) : ℝ) : ℂ) := by
  have h := fourier_gaussian_innerProductSpace (V := ℝ) (b := (Real.pi : ℂ))
    (by simpa using Real.pi_pos) ξ
  rw [div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), one_cpow, one_mul] at h
  have hlhs : (𝓕 (fun x : ℝ ↦ cexp (-Real.pi * (‖x‖ : ℂ) ^ 2))) ξ =
      ∫ x : ℝ, (𝐞 (-x * ξ) • ((Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ)) := by
    rw [Real.fourier_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hinner : inner ℝ x ξ = x * ξ := by simp [mul_comm]
    have hnsq : (‖x‖ : ℂ) ^ 2 = (x : ℂ) ^ 2 := by
      rw [Real.norm_eq_abs]
      exact_mod_cast sq_abs x
    rw [hinner, hnsq, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_pow, neg_mul, neg_mul]
  have hrhs : cexp (-Real.pi ^ 2 * (‖ξ‖ : ℂ) ^ 2 / Real.pi) =
      ((Real.exp (-Real.pi * ξ ^ 2) : ℝ) : ℂ) := by
    have hnsq : (‖ξ‖ : ℂ) ^ 2 = (ξ : ℂ) ^ 2 := by
      rw [Real.norm_eq_abs]
      exact_mod_cast sq_abs ξ
    rw [hnsq, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
    congr 1
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [← hlhs, h, hrhs]

private theorem fourier_real_odd_gaussian_one (ξ : ℝ) :
    ∫ x : ℝ, (𝐞 (-x * ξ) • (((x * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ))) =
      (-I) * (((ξ * Real.exp (-Real.pi * ξ ^ 2) : ℝ) : ℂ)) := by
  let u : ℝ → ℂ := fun x ↦ cexp (-Real.pi * (x : ℂ) ^ 2)
  let u' : ℝ → ℂ := fun x ↦ (-2 * Real.pi * (x : ℂ)) * cexp (-Real.pi * (x : ℂ) ^ 2)
  let v : ℝ → ℂ := fun x ↦ cexp ((-2 * Real.pi * I * (ξ : ℂ)) * x)
  let v' : ℝ → ℂ := fun x ↦ (-2 * Real.pi * I * (ξ : ℂ)) * cexp ((-2 * Real.pi * I * (ξ : ℂ)) * x)
  have hu (x : ℝ) : HasDerivAt u (u' x) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -Real.pi * (t : ℂ) ^ 2) (-2 * Real.pi * (x : ℂ)) x := by
      have ht : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (x : ℂ) ^ 1) x := by
        simpa using ((hasDerivAt_id (x : ℂ)).pow 2).comp_ofReal
      convert ht.const_mul (-(Real.pi : ℂ)) using 1
      ring
    simpa [u, u', mul_comm] using h1.cexp
  have hv (x : ℝ) : HasDerivAt v (v' x) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (-2 * Real.pi * I * (ξ : ℂ)) * (t : ℂ))
        (-2 * Real.pi * I * (ξ : ℂ)) x := by
      simpa using ((hasDerivAt_id (x : ℂ)).const_mul (-2 * Real.pi * I * (ξ : ℂ))).comp_ofReal
    simpa [v, v', mul_comm] using h1.cexp
  have huv : Integrable (u * v) := by
    have h := integrable_cexp_quadratic (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)
      (-2 * Real.pi * I * (ξ : ℂ)) 0
    refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.mul_apply, u, v, ← Complex.exp_add, add_zero]
  have huv' : Integrable (u * v') := by
    refine (huv.const_mul (-2 * Real.pi * I * (ξ : ℂ))).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.mul_apply, u, v, v']
    ring
  have hu'v : Integrable (u' * v) := by
    refine ((integrable_mul_cexp_neg_pi_sq ξ).const_mul (-2 * Real.pi : ℂ)).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.mul_apply, u', v]
    rw [Complex.exp_add]
    ring
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ ↦ hu x) (fun x _ ↦ hv x) huv' hu'v huv
  have hexp (x : ℝ) : ((𝐞 (-x * ξ) : Circle) : ℂ) = cexp ((-2 * Real.pi * I * (ξ : ℂ)) * x) := by
    rw [Real.fourierChar_apply]
    congr 1
    push_cast
    ring
  have h1 : ∫ x : ℝ, u' x * v x =
      (-2 * Real.pi : ℂ) *
        ∫ x : ℝ, (𝐞 (-x * ξ) • (((x * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ))) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [u', v, Circle.smul_def, smul_eq_mul, hexp, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_pow]
    ring
  have h2 : ∫ x : ℝ, u x * v' x =
      (-2 * Real.pi * I * (ξ : ℂ)) * ((Real.exp (-Real.pi * ξ ^ 2) : ℝ) : ℂ) := by
    rw [← fourier_real_gaussian_one ξ, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [u, v', Circle.smul_def, smul_eq_mul, hexp, Complex.ofReal_exp, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_pow]
    ring
  rw [h2, h1] at hibp
  have hne : (-2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h3 : (-2 * Real.pi : ℂ) *
      ∫ x : ℝ, (𝐞 (-x * ξ) • (((x * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ))) =
      (-2 * Real.pi : ℂ) * ((-I) * (((ξ * Real.exp (-Real.pi * ξ ^ 2) : ℝ) : ℂ))) := by
    rw [Complex.ofReal_mul]
    linear_combination hibp
  exact mul_left_cancel₀ hne h3

private theorem fourier_complex_gaussian_one (ξ : ℂ) :
    ∫ z : ℂ, (𝐞 (-(z * (starRingEnd ℂ) ξ).re) • ((Real.exp (-Real.pi * ‖z‖ ^ 2) : ℝ) : ℂ)) =
      ((Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  have h := fourier_gaussian_innerProductSpace (V := ℂ) (b := (Real.pi : ℂ))
    (by simpa using Real.pi_pos) ξ
  rw [div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), one_cpow, one_mul] at h
  have hlhs : (𝓕 (fun z : ℂ ↦ cexp (-Real.pi * (‖z‖ : ℂ) ^ 2))) ξ =
      ∫ z : ℂ, (𝐞 (-(z * (starRingEnd ℂ) ξ).re) • ((Real.exp (-Real.pi * ‖z‖ ^ 2) : ℝ) : ℂ)) := by
    rw [Real.fourier_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have hinner : inner ℝ z ξ = (z * (starRingEnd ℂ) ξ).re := by
      simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [hinner, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
  have hrhs : cexp (-Real.pi ^ 2 * (‖ξ‖ : ℂ) ^ 2 / Real.pi) =
      ((Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
    congr 1
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [← hlhs, h, hrhs]

private theorem coe_fourierChar_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((𝐞 (∑ i ∈ s, f i) : Circle) : ℂ) = ∏ i ∈ s, ((𝐞 (f i) : Circle) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, Circle.coe_mul, ih]

/-! ### Mixed-space Fourier transform and Poisson summation of `twistedArchGaussian` -/

/-- **Self-duality of `twistedArchGaussian` at parameter `1`**, up to `(-I)^#S`. -/
theorem mixedFourier_twistedArchGaussian_one
    (S : Finset {w : InfinitePlace K // w.IsReal}) (ξ : mixedSpace K) :
    mixedFourier K (twistedArchGaussian S 1) ξ = (-I) ^ S.card * twistedArchGaussian S 1 ξ := by
  classical
  let fR : {w : InfinitePlace K // w.IsReal} → ℝ → ℂ := fun w x ↦
    𝐞 (-x * ξ.1 w) • (((if w ∈ S then x else 1) * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ)
  let fC : {w : InfinitePlace K // w.IsComplex} → ℂ → ℂ := fun w z ↦
    𝐞 (-(z * (starRingEnd ℂ) (ξ.2 w)).re) • ((Real.exp (-Real.pi * ‖z‖ ^ 2) : ℝ) : ℂ)
  have hfactor (x : mixedSpace K) :
      𝐞 (-mixedInner K x ξ) • twistedArchGaussian S 1 x =
        (∏ w : {w : InfinitePlace K // w.IsReal}, fR w (x.1 w)) *
          (∏ w : {w : InfinitePlace K // w.IsComplex}, fC w (x.2 w)) := by
    have hchar : ((𝐞 (-mixedInner K x ξ) : Circle) : ℂ) =
        (∏ w : {w : InfinitePlace K // w.IsReal}, ((𝐞 (-x.1 w * ξ.1 w) : Circle) : ℂ)) *
          (∏ w : {w : InfinitePlace K // w.IsComplex},
            ((𝐞 (-(x.2 w * (starRingEnd ℂ) (ξ.2 w)).re) : Circle) : ℂ)) := by
      rw [mixedInner_def, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul,
        ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, coe_fourierChar_sum,
        coe_fourierChar_sum]
      congr 1
      refine Finset.prod_congr rfl fun w _ ↦ by rw [neg_mul]
    have hprodR : ((∏ w ∈ S, √((1 : realSpace K) w.1) * x.1 w : ℝ) : ℂ) =
        ∏ w : {w : InfinitePlace K // w.IsReal}, ((if w ∈ S then x.1 w else 1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_prod]
      congr 1
      rw [← Finset.prod_filter]
      refine Finset.prod_congr (by ext w; simp) fun w _ ↦ by simp
    have hgauss : archGaussian (1 : realSpace K) x =
        (∏ w : {w : InfinitePlace K // w.IsReal}, (Real.exp (-Real.pi * x.1 w ^ 2) : ℂ)) *
          (∏ w : {w : InfinitePlace K // w.IsComplex},
            (Real.exp (-Real.pi * ‖x.2 w‖ ^ 2) : ℂ)) := by
      rw [archGaussian_one, mixedInner_self_eq_sum,
        ← Fintype.sum_subtype_add_sum_subtype (fun w : InfinitePlace K ↦ w.IsReal),
        mul_add, Real.exp_add, Finset.mul_sum, Finset.mul_sum, Real.exp_sum, Real.exp_sum,
        Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod]
      congr 1
      · refine Finset.prod_congr rfl fun w _ ↦ by
          rw [normAtPlace_apply_of_isReal w.2, Real.norm_eq_abs, sq_abs]
      · refine Finset.prod_equiv (Equiv.subtypeEquivRight fun _ ↦ not_isReal_iff_isComplex)
          (fun _ ↦ by simp) fun w _ ↦ by
            change (Real.exp (-Real.pi * normAtPlace w.1 x ^ 2) : ℂ) =
              (Real.exp (-Real.pi * ‖x.2 ⟨w.1, not_isReal_iff_isComplex.mp w.2⟩‖ ^ 2) : ℂ)
            rw [normAtPlace_apply_of_isComplex (not_isReal_iff_isComplex.mp w.2)]
    rw [Circle.smul_def, smul_eq_mul, hchar, twistedArchGaussian_def, hprodR, hgauss]
    simp only [fR, fC, Circle.smul_def, smul_eq_mul, Finset.prod_mul_distrib, Complex.ofReal_mul]
    ac_rfl
  rw [mixedFourier_apply]
  simp_rw [hfactor]
  rw [Measure.volume_eq_prod,
    integral_prod_mul (fun p : {w : InfinitePlace K // w.IsReal} → ℝ ↦ ∏ w, fR w (p w))
      (fun p : {w : InfinitePlace K // w.IsComplex} → ℂ ↦ ∏ w, fC w (p w)),
    integral_fintype_prod_volume_eq_prod fR, integral_fintype_prod_volume_eq_prod fC]
  have hvalR (w : {w : InfinitePlace K // w.IsReal}) :
      ∫ x : ℝ, fR w x = (if w ∈ S then (-I) else 1) *
        (((if w ∈ S then ξ.1 w else 1) * Real.exp (-Real.pi * ξ.1 w ^ 2) : ℝ) : ℂ) := by
    dsimp only [fR]
    split_ifs with hw
    · exact fourier_real_odd_gaussian_one (ξ.1 w)
    · simpa using fourier_real_gaussian_one (ξ.1 w)
  have hvalC (w : {w : InfinitePlace K // w.IsComplex}) :
      ∫ z : ℂ, fC w z = ((Real.exp (-Real.pi * ‖ξ.2 w‖ ^ 2) : ℝ) : ℂ) :=
    fourier_complex_gaussian_one (ξ.2 w)
  simp_rw [hvalR, hvalC, Finset.prod_mul_distrib]
  have hI : (∏ w : {w : InfinitePlace K // w.IsReal}, if w ∈ S then (-I) else (1 : ℂ)) =
      (-I) ^ S.card := by
    rw [← Finset.prod_filter]
    simp
  have hprodR : ((∏ w ∈ S, √((1 : realSpace K) w.1) * ξ.1 w : ℝ) : ℂ) =
      ∏ w : {w : InfinitePlace K // w.IsReal}, ((if w ∈ S then ξ.1 w else 1 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_prod]
    congr 1
    rw [← Finset.prod_filter]
    refine Finset.prod_congr (by ext w; simp) fun w _ ↦ by simp
  have hgauss : archGaussian (1 : realSpace K) ξ =
      (∏ w : {w : InfinitePlace K // w.IsReal}, (Real.exp (-Real.pi * ξ.1 w ^ 2) : ℂ)) *
        (∏ w : {w : InfinitePlace K // w.IsComplex},
          (Real.exp (-Real.pi * ‖ξ.2 w‖ ^ 2) : ℂ)) := by
    rw [archGaussian_one, mixedInner_self_eq_sum,
      ← Fintype.sum_subtype_add_sum_subtype (fun w : InfinitePlace K ↦ w.IsReal),
      mul_add, Real.exp_add, Finset.mul_sum, Finset.mul_sum, Real.exp_sum, Real.exp_sum,
      Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod]
    congr 1
    · refine Finset.prod_congr rfl fun w _ ↦ by
        rw [normAtPlace_apply_of_isReal w.2, Real.norm_eq_abs, sq_abs]
    · refine Finset.prod_equiv (Equiv.subtypeEquivRight fun _ ↦ not_isReal_iff_isComplex)
        (fun _ ↦ by simp) fun w _ ↦ by
          change (Real.exp (-Real.pi * normAtPlace w.1 ξ ^ 2) : ℂ) =
            (Real.exp (-Real.pi * ‖ξ.2 ⟨w.1, not_isReal_iff_isComplex.mp w.2⟩‖ ^ 2) : ℂ)
          rw [normAtPlace_apply_of_isComplex (not_isReal_iff_isComplex.mp w.2)]
  rw [hI, twistedArchGaussian_def, hprodR, hgauss]
  simp only [Complex.ofReal_mul, Finset.prod_mul_distrib]
  ac_rfl

/-- **Fourier transform of `twistedArchGaussian`**:
`mixedFourier K (twistedArchGaussian S y) ξ` equals
`(-I)^#S * archNorm(y)^(-1/2) * twistedArchGaussian S y⁻¹ ξ`. -/
theorem mixedFourier_twistedArchGaussian (S : Finset {w : InfinitePlace K // w.IsReal})
    (y : realSpace K) (hy : ∀ w, 0 < y w) (ξ : mixedSpace K) :
    mixedFourier K (twistedArchGaussian S y) ξ =
      (-I) ^ S.card * (((√(archNorm y))⁻¹ : ℝ) : ℂ) * twistedArchGaussian S y⁻¹ ξ := by
  classical
  have hy' : ∀ w, 0 < y⁻¹ w := fun w ↦ inv_pos.mpr (hy w)
  set c : mixedSpace K := mixedSpaceOfRealSpace fun w ↦ √(y w)
  set c' : mixedSpace K := mixedSpaceOfRealSpace fun w ↦ √(y⁻¹ w)
  have hcc' : c * c' = 1 := by
    ext w <;> simp [c, c', mixedSpaceOfRealSpace_apply, (Real.sqrt_pos.mpr (hy _)).ne']
  have hc : mixedEmbedding.norm c = √(archNorm y) :=
    norm_mixedSpaceOfRealSpace_sqrt fun w ↦ (hy w).le
  have hc0 : mixedEmbedding.norm c ≠ 0 := by
    rw [hc]
    exact (Real.sqrt_pos.mpr (archNorm_pos hy)).ne'
  have hint (x : mixedSpace K) : 𝐞 (-mixedInner K x ξ) • twistedArchGaussian S y x =
      𝐞 (-mixedInner K (c * x) (c' * ξ)) • twistedArchGaussian S 1 (c * x) := by
    rw [mixedInner_mixedSpaceOfRealSpace_mul, ← mul_assoc, hcc', one_mul,
      ← twistedArchGaussian_one_archGaussianDilation S y hy, archGaussianDilation_apply]
  rw [mixedFourier_apply]
  simp_rw [hint]
  rw [integral_comp_mul_left (fun z ↦ 𝐞 (-mixedInner K z (c' * ξ)) • twistedArchGaussian S 1 z) hc0,
    ← mixedFourier_apply, mixedFourier_twistedArchGaussian_one S (c' * ξ),
    ← archGaussianDilation_apply y⁻¹ hy', twistedArchGaussian_one_archGaussianDilation S y⁻¹ hy',
    hc, Complex.real_smul]
  ring

/-- The covolume `N(𝔍) * 2^(-r₂) * √|d_K|` of `idealLattice K 𝔍`, written explicitly without
requiring a classical `MeasureSpace` instance in signatures. -/
def idealLatticeCovolume (𝔍 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : ℝ :=
  (FractionalIdeal.absNorm (𝔍 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
    (2⁻¹ : ℝ) ^ nrComplexPlaces K * √|(NumberField.discr K : ℝ)|

theorem idealLatticeCovolume_def (𝔍 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    idealLatticeCovolume 𝔍 =
      (FractionalIdeal.absNorm (𝔍 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
        (2⁻¹ : ℝ) ^ nrComplexPlaces K * √|(NumberField.discr K : ℝ)| := (rfl)

theorem idealLatticeCovolume_pos (𝔍 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    0 < idealLatticeCovolume 𝔍 := by
  classical
  have hcov : idealLatticeCovolume 𝔍 = ZLattice.covolume (idealLattice K 𝔍) := by
    rw [covolume_idealLattice, idealLatticeCovolume]
  rw [hcov]
  exact ZLattice.covolume_pos _ _

/-- **Shifted Poisson summation for `twistedArchGaussian`** over an ideal lattice
`idealLattice K 𝔍`. -/
theorem tsum_twistedArchGaussian_idealLattice_add
    (S : Finset {w : InfinitePlace K // w.IsReal})
    (𝔍 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (y : realSpace K) (hy : ∀ w, 0 < y w) (v : mixedSpace K) :
    ∑' ℓ : idealLattice K 𝔍, twistedArchGaussian S y (v + ℓ) =
      (idealLatticeCovolume 𝔍 : ℂ)⁻¹ * (-I) ^ S.card * (((√(archNorm y))⁻¹ : ℝ) : ℂ) *
        ∑' m : mixedDual K (idealLattice K 𝔍),
          twistedArchGaussian S y⁻¹ m * cexp (2 * Real.pi * I * mixedInner K v m) := by
  classical
  let step : {w : InfinitePlace K // w.IsReal} → 𝓢(mixedSpace K, ℂ) → 𝓢(mixedSpace K, ℂ) :=
    fun w f ↦ SchwartzMap.smulLeftCLM ℂ (fun x : mixedSpace K ↦ ((√(y w.1) * x.1 w : ℝ) : ℂ)) f
  have htemp (w : {w : InfinitePlace K // w.IsReal}) :
      Function.HasTemperateGrowth (fun x : mixedSpace K ↦ ((√(y w.1) * x.1 w : ℝ) : ℂ)) := by
    let T : mixedSpace K →L[ℝ] ℂ := Complex.ofRealCLM.comp
      (√(y w.1) • ((ContinuousLinearMap.proj w).comp (ContinuousLinearMap.fst ℝ _ _)))
    have hT : (fun x : mixedSpace K ↦ ((√(y w.1) * x.1 w : ℝ) : ℂ)) = T := by
      ext x; simp [T]
    rw [hT]
    exact T.hasTemperateGrowth
  have hstep (w : {w : InfinitePlace K // w.IsReal}) (f : 𝓢(mixedSpace K, ℂ)) (x : mixedSpace K) :
      step w f x = ((√(y w.1) * x.1 w : ℝ) : ℂ) * f x := by
    dsimp only [step]
    rw [SchwartzMap.smulLeftCLM_apply_apply (htemp w)]
    rfl
  let g : 𝓢(mixedSpace K, ℂ) := S.toList.foldr step (archGaussianSchwartz y hy)
  have hfold (l : List {w : InfinitePlace K // w.IsReal}) (x : mixedSpace K) :
      (l.foldr step (archGaussianSchwartz y hy)) x =
        (((l.map fun w ↦ √(y w.1) * x.1 w).prod : ℝ) : ℂ) * archGaussian y x := by
    induction l with
    | nil => simp [archGaussianSchwartz_apply]
    | cons w t ih =>
      rw [List.foldr_cons, hstep, ih, List.map_cons, List.prod_cons]
      push_cast
      ring
  have hg (x : mixedSpace K) : g x = twistedArchGaussian S y x := by
    rw [hfold, twistedArchGaussian_def]
    congr 2
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  have hF : mixedFourier K g = mixedFourier K (twistedArchGaussian S y) :=
    congrArg _ (funext hg)
  have h := tsum_eq_tsum_mixedDual_mixedFourier K (idealLattice K 𝔍) g v
  simp only [hg, hF, mixedFourier_twistedArchGaussian S y hy] at h
  have hcov : ZLattice.covolume (idealLattice K 𝔍) = idealLatticeCovolume 𝔍 := by
    rw [covolume_idealLattice, idealLatticeCovolume]
  rw [h, hcov, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  ring

/-! ### Gamma integral of `twistedArchGaussian` -/

private theorem ofReal_prod_pow_mult_cpow {b : InfinitePlace K → ℝ} (hb : ∀ w, 0 ≤ b w)
    (z : ℂ) : ((∏ w, b w ^ mult w : ℝ) : ℂ) ^ z = ∏ w, (b w : ℂ) ^ (mult w * z) := by
  rw [ofReal_prod_cpow _ fun w _ ↦ pow_nonneg (hb w) _]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [ofReal_pow, ofReal_pow_cpow (hb w)]

private theorem integrable_cpow_mul_exp_neg_multHaar_shift {a : ℝ} (ha : 0 < a) {m : ℕ}
    (hm : m ≠ 0) (p : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun t : ℝ ↦ (t : ℂ) ^ ((m * s + p) / 2) *
      (Real.exp (-(Real.pi * a ^ 2 * t)) : ℂ)) multHaar := by
  have hre : 0 < (((m : ℂ) * s + p) / 2).re := by
    have : (((m : ℂ) * s + p) / 2).re = (m * s.re + p) / 2 := by simp
    rw [this]
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    positivity
  simpa only [smul_eq_mul] using integrable_multHaar_cpow_smul_iff.mpr
    (mellinConvergent_exp_neg_mul (by positivity) hre)

private theorem integral_cpow_mul_exp_neg_multHaar_shift {a : ℝ} (ha : 0 < a) {m : ℕ}
    (hm : m ≠ 0) (p : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ∫ t, (t : ℂ) ^ ((m * s + p) / 2) * (Real.exp (-(Real.pi * a ^ 2 * t)) : ℂ) ∂multHaar =
      Gammaℝ (m * s + p) * (a : ℂ) ^ (-(m * s + p)) := by
  have hre : 0 < (((m : ℂ) * s + p) / 2).re := by
    have : (((m : ℂ) * s + p) / 2).re = (m * s.re + p) / 2 := by simp
    rw [this]
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    positivity
  have hc : 0 < Real.pi * a ^ 2 := by positivity
  have hpow : ((Real.pi * a ^ 2 : ℝ) : ℂ) ^ (-((m * s + p) / 2)) =
      (Real.pi : ℂ) ^ (-(m * s + p) / 2) * (a : ℂ) ^ (-(m * s + p)) := by
    rw [ofReal_mul, ofReal_mul_cpow Real.pi_pos.le, ofReal_pow, ofReal_pow_cpow ha.le]
    congr 2 <;> ring
  have h := integral_multHaar_cpow_smul (fun t : ℝ ↦ (Real.exp (-(Real.pi * a ^ 2 * t)) : ℂ))
    ((m * s + p) / 2)
  simp only [smul_eq_mul, mellin, ofReal_exp, ofReal_neg, ofReal_mul (Real.pi * a ^ 2)] at h ⊢
  rw [h, integral_cpow_mul_exp_neg_mul_Ioi hre hc, one_div,
    inv_cpow_ofReal_nonneg hc.le, ← cpow_neg, hpow, Gammaℝ_def]
  ring

private def placeShift [DecidablePred (InfinitePlace.IsReal (K := K))]
    [DecidableEq {w : InfinitePlace K // w.IsReal}]
    (S : Finset {w : InfinitePlace K // w.IsReal}) (w : InfinitePlace K) : ℕ :=
  if hw : w.IsReal then if ⟨w, hw⟩ ∈ S then 1 else 0 else 0

private def placeFactor [DecidablePred (InfinitePlace.IsReal (K := K))]
    [DecidableEq {w : InfinitePlace K // w.IsReal}]
    (S : Finset {w : InfinitePlace K // w.IsReal}) (x : mixedSpace K)
    (w : InfinitePlace K) : ℂ :=
  if hw : w.IsReal then if ⟨w, hw⟩ ∈ S then (x.1 ⟨w, hw⟩ : ℂ) else 1 else 1

private theorem twistedArchGaussian_mul_archNorm_cpow_eq_prod
    [DecidablePred (InfinitePlace.IsReal (K := K))]
    [DecidableEq {w : InfinitePlace K // w.IsReal}]
    (S : Finset {w : InfinitePlace K // w.IsReal}) {y : realSpace K} (hy : ∀ w, 0 < y w)
    (x : mixedSpace K) (s : ℂ) :
    twistedArchGaussian S y x * (archNorm y : ℂ) ^ (s / 2) =
      ∏ w : InfinitePlace K,
        placeFactor S x w * ((y w : ℂ) ^ ((mult w * s + placeShift S w) / 2) *
          (Real.exp (-(Real.pi * normAtPlace w x ^ 2 * y w)) : ℂ)) := by
  classical
  rw [twistedArchGaussian_def, mul_assoc, archGaussian_apply, archNorm_apply,
    ofReal_prod_pow_mult_cpow fun w ↦ (hy w).le, Finset.mul_sum, Real.exp_sum, ofReal_prod,
    Complex.ofReal_prod]
  have hsqrt : (∏ w ∈ S, ((√(y w.1) * x.1 w : ℝ) : ℂ)) =
      ∏ w : InfinitePlace K, placeFactor S x w * (y w : ℂ) ^ ((placeShift S w : ℂ) / 2) := by
    have hsplit : (∏ w : InfinitePlace K,
        placeFactor S x w * (y w : ℂ) ^ ((placeShift S w : ℂ) / 2)) =
        ∏ w ∈ S.image Subtype.val,
          placeFactor S x w * (y w : ℂ) ^ ((placeShift S w : ℂ) / 2) := by
      refine (Finset.prod_subset (Finset.subset_univ _) fun w _ hw ↦ ?_).symm
      by_cases hr : w.IsReal
      · have hnot : (⟨w, hr⟩ : {v : InfinitePlace K // v.IsReal}) ∉ S := fun hm ↦
          hw (Finset.mem_image.mpr ⟨⟨w, hr⟩, hm, rfl⟩)
        simp [placeFactor, placeShift, hr, hnot]
      · simp [placeFactor, placeShift, hr]
    rw [hsplit, Finset.prod_image (fun a _ b _ h ↦ Subtype.ext h)]
    refine Finset.prod_congr rfl fun w hw ↦ ?_
    simp only [placeFactor, placeShift, w.2, ↓reduceDIte, hw, ↓reduceIte, Nat.cast_one,
      Complex.ofReal_mul]
    rw [mul_comm ((x.1 w : ℝ) : ℂ)]
    congr 1
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (hy w.1).le]
    push_cast
    rfl
  rw [hsqrt]
  simp only [Finset.prod_mul_distrib]
  have hpow : (∏ w : InfinitePlace K, (y w : ℂ) ^ ((placeShift S w : ℂ) / 2)) *
      (∏ w : InfinitePlace K, (y w : ℂ) ^ ((mult w : ℂ) * (s / 2))) =
      ∏ w : InfinitePlace K, (y w : ℂ) ^ ((mult w * s + placeShift S w) / 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hy w).ne')]
    congr 1
    ring
  have hexp : (∏ w : InfinitePlace K, (Real.exp (-Real.pi * (y w * normAtPlace w x ^ 2)) : ℂ)) =
      ∏ w : InfinitePlace K, (Real.exp (-(Real.pi * normAtPlace w x ^ 2 * y w)) : ℂ) :=
    Finset.prod_congr rfl fun w _ ↦ by congr 2; ring
  rw [hexp]
  calc (∏ w, placeFactor S x w) * (∏ w, (y w : ℂ) ^ ((placeShift S w : ℂ) / 2)) *
        ((∏ w, (Real.exp (-(Real.pi * normAtPlace w x ^ 2 * y w)) : ℂ)) *
          (∏ w, (y w : ℂ) ^ ((mult w : ℂ) * (s / 2))))
      = (∏ w, placeFactor S x w) *
          (((∏ w, (y w : ℂ) ^ ((placeShift S w : ℂ) / 2)) *
            (∏ w, (y w : ℂ) ^ ((mult w : ℂ) * (s / 2)))) *
          (∏ w, (Real.exp (-(Real.pi * normAtPlace w x ^ 2 * y w)) : ℂ))) := by ring
    _ = _ := by rw [hpow]

/-- Integrability of `twistedArchGaussian S y x * archNorm(y)^(s/2)` over `archHaar K` for
`0 < Re s` and `|N(x)| ≠ 0`. -/
theorem integrable_twistedArchGaussian_mul_archNorm_cpow
    (S : Finset {w : InfinitePlace K // w.IsReal}) {x : mixedSpace K}
    (hx : mixedEmbedding.norm x ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun y ↦ twistedArchGaussian S y x * (archNorm y : ℂ) ^ (s / 2)) (archHaar K) := by
  classical
  have ha (w : InfinitePlace K) : 0 < normAtPlace w x :=
    (normAtPlace_nonneg w x).lt_of_ne' (mixedEmbedding.norm_ne_zero_iff.mp hx w)
  have hint := Integrable.fintype_prod (μ := fun _ : InfinitePlace K ↦ multHaar) fun w ↦
    (integrable_cpow_mul_exp_neg_multHaar_shift (ha w) (mult_ne_zero (w := w)) (placeShift S w)
      hs).const_mul (placeFactor S x w)
  rw [← archHaar_def] at hint
  refine hint.congr ?_
  filter_upwards [ae_archHaar_pos] with y hy
  exact (twistedArchGaussian_mul_archNorm_cpow_eq_prod S hy x s).symm

/-- **Gamma integral of `twistedArchGaussian`**: for `|N(x)| ≠ 0` and `0 < Re s`,
`∫ twistedArchGaussian S y x * archNorm(y)^(s/2) dy/y` equals
`(∏ w ∈ S, sign x_w) * Γ_ℝ(s)^(r₁ - #S) * Γ_ℝ(s + 1)^#S * Γ_ℝ(2s)^r₂ * |N(x)|^(-s)`. -/
theorem integral_twistedArchGaussian_mul_archNorm_cpow
    (S : Finset {w : InfinitePlace K // w.IsReal}) {x : mixedSpace K}
    (hx : mixedEmbedding.norm x ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    ∫ y, twistedArchGaussian S y x * (archNorm y : ℂ) ^ (s / 2) ∂archHaar K =
      ((∏ w ∈ S, Real.sign (x.1 w) : ℝ) : ℂ) *
        Gammaℝ s ^ (nrRealPlaces K - S.card) * Gammaℝ (s + 1) ^ S.card *
        Gammaℝ (2 * s) ^ nrComplexPlaces K *
        (mixedEmbedding.norm x : ℂ) ^ (-s) := by
  classical
  have ha (w : InfinitePlace K) : 0 < normAtPlace w x :=
    (normAtPlace_nonneg w x).lt_of_ne' (mixedEmbedding.norm_ne_zero_iff.mp hx w)
  have h1 : ∫ y, twistedArchGaussian S y x * (archNorm y : ℂ) ^ (s / 2) ∂archHaar K =
      ∏ w : InfinitePlace K,
        placeFactor S x w * (Gammaℝ (mult w * s + placeShift S w) *
          (normAtPlace w x : ℂ) ^ (-(mult w * s + placeShift S w))) := by
    calc ∫ y, twistedArchGaussian S y x * (archNorm y : ℂ) ^ (s / 2) ∂archHaar K
        = ∫ y, ∏ w : InfinitePlace K,
            placeFactor S x w * ((y w : ℂ) ^ ((mult w * s + placeShift S w) / 2) *
              (Real.exp (-(Real.pi * normAtPlace w x ^ 2 * y w)) : ℂ)) ∂archHaar K := by
          refine integral_congr_ae ?_
          filter_upwards [ae_archHaar_pos] with y hy
          exact twistedArchGaussian_mul_archNorm_cpow_eq_prod S hy x s
      _ = ∏ w : InfinitePlace K, ∫ t,
            placeFactor S x w * ((t : ℂ) ^ ((mult w * s + placeShift S w) / 2) *
              (Real.exp (-(Real.pi * normAtPlace w x ^ 2 * t)) : ℂ)) ∂multHaar := by
          rw [archHaar_def]
          exact integral_fintype_prod_eq_prod (fun w (t : ℝ) ↦
            placeFactor S x w * ((t : ℂ) ^ ((mult w * s + placeShift S w) / 2) *
              (Real.exp (-(Real.pi * normAtPlace w x ^ 2 * t)) : ℂ)))
      _ = _ := by
          refine Finset.prod_congr rfl fun w _ ↦ ?_
          rw [integral_const_mul,
            integral_cpow_mul_exp_neg_multHaar_shift (ha w) (mult_ne_zero (w := w))
              (placeShift S w) hs]
  rw [h1]
  have hterm (w : InfinitePlace K) :
      placeFactor S x w * (Gammaℝ (mult w * s + placeShift S w) *
        (normAtPlace w x : ℂ) ^ (-(mult w * s + placeShift S w))) =
      (if hw : w.IsReal then if ⟨w, hw⟩ ∈ S then (Real.sign (x.1 ⟨w, hw⟩) : ℂ) else 1 else 1) *
        Gammaℝ (mult w * s + placeShift S w) * (normAtPlace w x : ℂ) ^ (mult w * -s) := by
    have hnw : (normAtPlace w x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha w).ne'
    by_cases hr : w.IsReal
    · by_cases hm : (⟨w, hr⟩ : {v : InfinitePlace K // v.IsReal}) ∈ S
      · simp only [placeFactor, placeShift, hr, ↓reduceDIte, hm, ↓reduceIte, Nat.cast_one]
        have hxa : normAtPlace w x = |x.1 ⟨w, hr⟩| := by
          rw [normAtPlace_apply_of_isReal hr, Real.norm_eq_abs]
        have hxne : x.1 ⟨w, hr⟩ ≠ 0 := by
          have := ha w; rw [hxa] at this; exact abs_pos.mp this
        have hsign : (x.1 ⟨w, hr⟩ : ℂ) * (normAtPlace w x : ℂ) ^ (-1 : ℂ) =
            (Real.sign (x.1 ⟨w, hr⟩) : ℂ) := by
          rw [Complex.cpow_neg_one, hxa, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
          congr 1
          calc x.1 ⟨w, hr⟩ * |x.1 ⟨w, hr⟩|⁻¹
              = (Real.sign (x.1 ⟨w, hr⟩) * |x.1 ⟨w, hr⟩|) * |x.1 ⟨w, hr⟩|⁻¹ := by
                rw [real_sign_mul_abs]
            _ = Real.sign (x.1 ⟨w, hr⟩) := by
                rw [mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hxne), mul_one]
        have hcpow : (normAtPlace w x : ℂ) ^ (-(mult w * s + 1)) =
            (normAtPlace w x : ℂ) ^ (-1 : ℂ) * (normAtPlace w x : ℂ) ^ (mult w * -s) := by
          rw [← Complex.cpow_add _ _ hnw]
          congr 1
          ring
        rw [hcpow]
        calc (x.1 ⟨w, hr⟩ : ℂ) * (Gammaℝ (mult w * s + 1) *
              ((normAtPlace w x : ℂ) ^ (-1 : ℂ) * (normAtPlace w x : ℂ) ^ (mult w * -s)))
            = ((x.1 ⟨w, hr⟩ : ℂ) * (normAtPlace w x : ℂ) ^ (-1 : ℂ)) *
                Gammaℝ (mult w * s + 1) * (normAtPlace w x : ℂ) ^ (mult w * -s) := by ring
          _ = _ := by rw [hsign]
      · simp only [placeFactor, placeShift, hr, ↓reduceDIte, hm, ↓reduceIte, Nat.cast_zero,
          add_zero, one_mul, mul_neg]
    · simp only [placeFactor, placeShift, hr, ↓reduceDIte, Nat.cast_zero, add_zero, one_mul,
        mul_neg]
  simp_rw [hterm, Finset.prod_mul_distrib]
  have hsignProd : (∏ w : InfinitePlace K,
      if hw : w.IsReal then if ⟨w, hw⟩ ∈ S then (Real.sign (x.1 ⟨w, hw⟩) : ℂ) else 1 else 1) =
      ((∏ w ∈ S, Real.sign (x.1 w) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    have hsplit : (∏ w : InfinitePlace K,
        if hw : w.IsReal then if ⟨w, hw⟩ ∈ S then (Real.sign (x.1 ⟨w, hw⟩) : ℂ) else 1 else 1) =
        ∏ w ∈ S.image Subtype.val,
          if hw : w.IsReal then
            if ⟨w, hw⟩ ∈ S then (Real.sign (x.1 ⟨w, hw⟩) : ℂ) else 1
          else 1 := by
      refine (Finset.prod_subset (Finset.subset_univ _) fun w _ hw ↦ ?_).symm
      by_cases hr : w.IsReal
      · have hnot : (⟨w, hr⟩ : {v : InfinitePlace K // v.IsReal}) ∉ S := fun hm ↦
          hw (Finset.mem_image.mpr ⟨⟨w, hr⟩, hm, rfl⟩)
        simp [hr, hnot]
      · simp [hr]
    rw [hsplit, Finset.prod_image (fun a _ b _ h ↦ Subtype.ext h)]
    refine Finset.prod_congr rfl fun w hw ↦ by simp [w.2, hw]
  have hgammaProd : (∏ w : InfinitePlace K, Gammaℝ (mult w * s + placeShift S w)) =
      Gammaℝ s ^ (nrRealPlaces K - S.card) * Gammaℝ (s + 1) ^ S.card *
        Gammaℝ (2 * s) ^ nrComplexPlaces K := by
    rw [prod_eq_prod_mul_prod]
    congr 1
    · have hreal : (∏ w : {w : InfinitePlace K // w.IsReal},
          Gammaℝ (mult w.1 * s + placeShift S w.1)) =
          (∏ w ∈ Sᶜ, Gammaℝ s) * (∏ w ∈ S, Gammaℝ (s + 1)) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S), mul_comm]
        have hf0 : Finset.univ.filter (· ∉ S) = Sᶜ := by ext w; simp
        have hf1 : Finset.univ.filter (· ∈ S) = S := by ext w; simp
        rw [hf0, hf1]
        congr 1
        · refine Finset.prod_congr rfl fun w hw ↦ ?_
          have hnot : w ∉ S := Finset.mem_compl.mp hw
          simp [mult_isReal w, placeShift, w.2, hnot]
        · refine Finset.prod_congr rfl fun w hw ↦ ?_
          simp [mult_isReal w, placeShift, w.2, hw]
      rw [hreal, Finset.prod_const, Finset.prod_const, Finset.card_compl, nrRealPlaces]
    · simp only [mult_isComplex, placeShift, Nat.cast_ofNat]
      have hnotreal (w : {w : InfinitePlace K // w.IsComplex}) : ¬w.1.IsReal :=
        not_isReal_iff_isComplex.mpr w.2
      simp only [hnotreal, ↓reduceDIte, Nat.cast_zero, add_zero, Finset.prod_const,
        Finset.card_univ, nrComplexPlaces]
  have hnormProd : (∏ w : InfinitePlace K, (normAtPlace w x : ℂ) ^ (mult w * -s)) =
      (mixedEmbedding.norm x : ℂ) ^ (-s) := by
    rw [mixedEmbedding.norm_apply, ofReal_prod_pow_mult_cpow fun w ↦ (ha w).le]
  rw [hsignProd, hgammaProd, hnormProd]
  ring

end TauCeti.LFunctions
