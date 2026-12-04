module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# Fourier–Stieltjes Integrals and Complex Riesz–Markov Representation on `ℝ`

This module develops the Fourier–Stieltjes transform, uniqueness, isometric $C_0(\mathbb{R},
\mathbb{C})$ duality, complex Riesz–Markov–Kakutani representation, and sequential weak-$\ast$
compactness for complex Borel measures `MeasureTheory.ComplexMeasure ℝ` under standard Lean axioms.

1. **Fourier–Stieltjes integral, trigonometric bounds, and uniqueness**:
   `MeasureTheory.ComplexMeasure.fourierStieltjesIntegral μ t` evaluates
   $\int_{\mathbb{R}} e^{i t x}\,\mathrm{d}\mu(x)$ via Mathlib's vector-measure pairing integral
   against `ContinuousLinearMap.mul ℝ ℂ`. It is $\mathbb{C}$-linear in $\mu$, continuous on
   $\mathbb{R}$, bounded on finite trigonometric polynomials by the total variation
   `μ.variation.real Set.univ`, and uniquely determines $\mu$ on $\mathbb{R}$
   (`MeasureTheory.ComplexMeasure.ext_of_fourierStieltjesIntegral_eq`).
2. **Isometric complex Riesz–Markov–Kakutani representation on $C_0(\mathbb{R}, \mathbb{C})$**:
   `MeasureTheory.ComplexMeasure.c0StrongDual μ` pairs $\mu$ with functions in $C_0(\mathbb{R},
   \mathbb{C})$, uniquely determines $\mu$, and satisfies the exact isometric identity
   `‖c0StrongDual μ‖ = μ.variation.real Set.univ`. Conversely,
   `MeasureTheory.ComplexMeasure.exists_of_c0_strongDual` represents every continuous
   $\mathbb{C}$-linear functional $\Lambda \in C_0(\mathbb{R}, \mathbb{C})^\ast$ satisfying
   $\|\Lambda\| \le C$ by a unique complex Borel measure $\mu$ of total variation at most $C$.
3. **Sequential weak-$\ast$ compactness and Dirac sharpness witnesses**:
   Combining separability of $C_0(\mathbb{R}, \mathbb{C})$ with Banach–Alaoglu and Riesz–Markov
   yields sequential weak-$\ast$ compactness for norm-bounded sequences in
   `StrongDual ℂ C₀(ℝ, ℂ)` and total-variation-bounded sequences in `ComplexMeasure ℝ`, while
   weighted Dirac measures achieve equality in the variation and dual-norm bounds.

## Main declarations

* `MeasureTheory.ComplexMeasure.fourierStieltjesIntegral`,
  `MeasureTheory.ComplexMeasure.continuous_fourierStieltjesIntegral`,
  `MeasureTheory.ComplexMeasure.norm_sum_mul_fourierStieltjesIntegral_le_of_norm_le`,
  `MeasureTheory.ComplexMeasure.norm_sum_mul_fourierStieltjesIntegral_le_iSup`,
  `MeasureTheory.ComplexMeasure.norm_sum_mul_fourierStieltjesIntegral_le_bcfNorm`,
  `MeasureTheory.ComplexMeasure.eq_zero_of_fourierStieltjesIntegral_eq_zero`,
  `MeasureTheory.ComplexMeasure.ext_of_fourierStieltjesIntegral_eq`
* `MeasureTheory.ComplexMeasure.c0StrongDual`,
  `MeasureTheory.ComplexMeasure.ext_of_integral_c0_eq`,
  `MeasureTheory.ComplexMeasure.exists_of_c0_strongDual`,
  `MeasureTheory.ComplexMeasure.existsUnique_of_c0_strongDual`,
  `MeasureTheory.ComplexMeasure.existsUnique_c0StrongDual_eq`,
  `MeasureTheory.ComplexMeasure.norm_c0StrongDual`
* `MeasureTheory.ComplexMeasure.exists_subseq_tendsto_of_c0_strongDual_norm_le`,
  `MeasureTheory.ComplexMeasure.exists_subseq_weakStar_tendsto`
* `MeasureTheory.ComplexMeasure.fourierStieltjesIntegral_dirac`,
  `MeasureTheory.ComplexMeasure.variation_dirac_real_univ`,
  `MeasureTheory.ComplexMeasure.c0StrongDual_dirac_apply`,
  `MeasureTheory.ComplexMeasure.norm_c0StrongDual_dirac`
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal Real ZeroAtInfty

namespace MeasureTheory.ComplexMeasure

/-! ### 1. Fourier–Stieltjes Integral and Global Uniqueness on `ℝ` -/

/-- The Fourier–Stieltjes integral
$\widehat{\mu}(t) = \int_{\mathbb{R}} e^{i t x}\,\mathrm{d}\mu(x)$ of a complex Borel measure
`μ : ComplexMeasure ℝ` at frequency `t : ℝ`. -/
def fourierStieltjesIntegral (μ : ComplexMeasure ℝ) (t : ℝ) : ℂ :=
  ∫ᵛ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]

/-- Definitional unfolding of `MeasureTheory.ComplexMeasure.fourierStieltjesIntegral`. -/
theorem fourierStieltjesIntegral_def (μ : ComplexMeasure ℝ) (t : ℝ) :
    fourierStieltjesIntegral μ t =
      ∫ᵛ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  rfl

private lemma norm_exp_I_mul_real_mul_real (t x : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ = 1 := by
  have h : Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma integrable_of_continuous_norm_le {ν : Measure ℝ} [IsFiniteMeasure ν]
    {f : ℝ → ℂ} {M : ℝ} (hf : Continuous f) (hM : ∀ x, ‖f x‖ ≤ M) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable M (Filter.Eventually.of_forall hM)

private lemma integrable_exp_I_mul (μ : ComplexMeasure ℝ) (t : ℝ) :
    μ.Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) :=
  integrable_of_continuous_norm_le (by fun_prop) fun x ↦ (norm_exp_I_mul_real_mul_real t x).le

/-- The Fourier–Stieltjes integral of the zero complex measure vanishes identically. -/
@[simp, grind =]
theorem fourierStieltjesIntegral_zero (t : ℝ) :
    fourierStieltjesIntegral (0 : ComplexMeasure ℝ) t = 0 := by simp [fourierStieltjesIntegral]

/-- At frequency `0`, the Fourier–Stieltjes integral evaluates the total mass `μ Set.univ`. -/
@[simp, grind =]
theorem fourierStieltjesIntegral_eval_zero (μ : ComplexMeasure ℝ) :
    fourierStieltjesIntegral μ 0 = μ Set.univ := by
  simp [fourierStieltjesIntegral, VectorMeasure.integral_const]

/-- Additivity of `fourierStieltjesIntegral` in the complex measure argument. -/
theorem fourierStieltjesIntegral_add (μ ν : ComplexMeasure ℝ) (t : ℝ) :
    fourierStieltjesIntegral (μ + ν) t =
      fourierStieltjesIntegral μ t + fourierStieltjesIntegral ν t :=
  VectorMeasure.integral_add_vectorMeasure (integrable_exp_I_mul μ t) (integrable_exp_I_mul ν t)

/-- Negation invariance of `fourierStieltjesIntegral` in the complex measure argument. -/
theorem fourierStieltjesIntegral_neg (μ : ComplexMeasure ℝ) (t : ℝ) :
    fourierStieltjesIntegral (-μ) t = -fourierStieltjesIntegral μ t :=
  VectorMeasure.integral_neg_vectorMeasure

/-- Subtraction compatibility of `fourierStieltjesIntegral` in the complex measure argument. -/
theorem fourierStieltjesIntegral_sub (μ ν : ComplexMeasure ℝ) (t : ℝ) :
    fourierStieltjesIntegral (μ - ν) t =
      fourierStieltjesIntegral μ t - fourierStieltjesIntegral ν t :=
  VectorMeasure.integral_sub_vectorMeasure (integrable_exp_I_mul μ t) (integrable_exp_I_mul ν t)

/-- Complex scalar homogeneity of `fourierStieltjesIntegral`. -/
theorem fourierStieltjesIntegral_smul (c : ℂ) (μ : ComplexMeasure ℝ) (t : ℝ) :
    fourierStieltjesIntegral (c • μ) t = c * fourierStieltjesIntegral μ t :=
  VectorMeasure.integral_smul_vectorMeasure_mul μ c _

/-- Real scalar homogeneity of `fourierStieltjesIntegral`. -/
theorem fourierStieltjesIntegral_real_smul (r : ℝ) (μ : ComplexMeasure ℝ) (t : ℝ) :
    fourierStieltjesIntegral (r • μ) t = (r : ℂ) * fourierStieltjesIntegral μ t := by
  rw [fourierStieltjesIntegral, VectorMeasure.integral_smul_vectorMeasure, Complex.real_smul]; rfl

private lemma opNorm_mul_real_complex_le_one : ‖ContinuousLinearMap.mul ℝ ℂ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun w ↦ by simp

private lemma norm_integral_mul_le_of_norm_le (μ : ComplexMeasure ℝ) {f : ℝ → ℂ} {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) :
    ‖∫ᵛ x : ℝ, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ ≤ μ.variation.real Set.univ * M := by
  have h := VectorMeasure.norm_integral_le_of_norm_le_const (μ := μ)
    (B := ContinuousLinearMap.mul ℝ ℂ) (f := f) (C := M) (Filter.Eventually.of_forall hM)
  calc ‖∫ᵛ x : ℝ, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖
      ≤ M * ‖ContinuousLinearMap.mul ℝ ℂ‖ * μ.variation.real Set.univ := h
    _ ≤ M * 1 * μ.variation.real Set.univ := by
        have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
        gcongr; exact opNorm_mul_real_complex_le_one
    _ = μ.variation.real Set.univ * M := by ring

/-- Pointwise bound on the Fourier–Stieltjes integral by the total variation of `μ`. -/
theorem norm_fourierStieltjesIntegral_le (μ : ComplexMeasure ℝ) (t : ℝ) :
    ‖fourierStieltjesIntegral μ t‖ ≤ μ.variation.real Set.univ := by
  rw [fourierStieltjesIntegral_def, ← mul_one (μ.variation.real Set.univ)]
  exact norm_integral_mul_le_of_norm_le μ fun x ↦ (norm_exp_I_mul_real_mul_real t x).le

/-- The Fourier–Stieltjes integral of any complex Borel measure on `ℝ` is continuous on `ℝ`. -/
theorem continuous_fourierStieltjesIntegral (μ : ComplexMeasure ℝ) :
    Continuous (fourierStieltjesIntegral μ) :=
  VectorMeasure.continuous_of_dominated (bound := fun _ : ℝ ↦ (1 : ℝ))
    (fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
    (fun t ↦ Filter.Eventually.of_forall fun x ↦ (norm_exp_I_mul_real_mul_real t x).le)
    (integrable_const 1) (Filter.Eventually.of_forall fun _ ↦ by fun_prop)

/-- Any finite trigonometric linear combination of `fourierStieltjesIntegral μ` is bounded by the
total variation `μ.variation.real Set.univ` times any uniform bound `M` on the trigonometric
polynomial. -/
theorem norm_sum_mul_fourierStieltjesIntegral_le_of_norm_le (μ : ComplexMeasure ℝ) {m : ℕ}
    (c : Fin m → ℂ) (t : Fin m → ℝ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖∑ j : Fin m, c j * Complex.exp (Complex.I * (t j : ℂ) * (x : ℂ))‖ ≤ M) :
    ‖∑ j : Fin m, c j * fourierStieltjesIntegral μ (t j)‖ ≤ μ.variation.real Set.univ * M := by
  have hint (j : Fin m) : μ.Integrable
      (fun x : ℝ ↦ c j * Complex.exp (Complex.I * (t j : ℂ) * (x : ℂ))) :=
    (integrable_exp_I_mul μ (t j)).smul (c j)
  have hsum : ∑ j : Fin m, c j * fourierStieltjesIntegral μ (t j) =
      ∫ᵛ x : ℝ, (∑ j : Fin m, c j * Complex.exp (Complex.I * (t j : ℂ) * (x : ℂ)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
    rw [VectorMeasure.integral_finsetSum Finset.univ (fun j _ ↦ hint j)]
    exact Finset.sum_congr rfl fun j _ ↦ (VectorMeasure.integral_const_mul _ _ _).symm
  exact hsum ▸ norm_integral_mul_le_of_norm_le μ hM

private lemma bddAbove_range_trigPoly {m : ℕ} (c : Fin m → ℂ) (t : Fin m → ℝ) :
    BddAbove (Set.range fun x : ℝ ↦
      ‖∑ j : Fin m, c j * Complex.exp (Complex.I * (t j : ℂ) * (x : ℂ))‖) := by
  refine ⟨∑ j : Fin m, ‖c j‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
    rw [norm_mul, norm_exp_I_mul_real_mul_real, mul_one])

private lemma trigPoly_bcf_apply {m : ℕ} (c : Fin m → ℂ) (t : Fin m → ℝ) (x : ℝ) :
    (∑ j : Fin m, c j • BoundedContinuousFunction.innerProbChar (t j)) x =
      ∑ j : Fin m, c j * Complex.exp (Complex.I * (t j : ℂ) * (x : ℂ)) := by
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    BoundedContinuousFunction.innerProbChar_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by congr 2; push_cast; ring

/-- Supremum-form trigonometric-polynomial bound for `fourierStieltjesIntegral μ`. -/
theorem norm_sum_mul_fourierStieltjesIntegral_le_iSup (μ : ComplexMeasure ℝ) {m : ℕ}
    (c : Fin m → ℂ) (t : Fin m → ℝ) :
    ‖∑ j : Fin m, c j * fourierStieltjesIntegral μ (t j)‖ ≤
      μ.variation.real Set.univ *
        ⨆ x : ℝ, ‖∑ j : Fin m, c j * Complex.exp (Complex.I * (t j : ℂ) * (x : ℂ))‖ :=
  norm_sum_mul_fourierStieltjesIntegral_le_of_norm_le μ c t fun x ↦
    le_ciSup (bddAbove_range_trigPoly c t) x

/-- `BoundedContinuousFunction`-norm trigonometric-polynomial bound for
`fourierStieltjesIntegral μ`. -/
theorem norm_sum_mul_fourierStieltjesIntegral_le_bcfNorm (μ : ComplexMeasure ℝ) {m : ℕ}
    (c : Fin m → ℂ) (t : Fin m → ℝ) :
    ‖∑ j : Fin m, c j * fourierStieltjesIntegral μ (t j)‖ ≤
      μ.variation.real Set.univ *
        ‖∑ j : Fin m, c j • BoundedContinuousFunction.innerProbChar (t j)‖ :=
  norm_sum_mul_fourierStieltjesIntegral_le_of_norm_le μ c t fun x ↦ by
    rw [← trigPoly_bcf_apply]; exact BoundedContinuousFunction.norm_coe_le_norm _ x

private lemma fourierStieltjesIntegral_scalarMeasureOfReal (σ : SignedMeasure ℝ) (t : ℝ) :
    fourierStieltjesIntegral (VectorMeasure.scalarMeasureOfReal σ : ComplexMeasure ℝ) t =
      charFun σ.toJordanDecomposition.posPart t - charFun σ.toJordanDecomposition.negPart t := by
  have hpos (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      fourierStieltjesIntegral
        (VectorMeasure.scalarMeasureOfReal ρ.toSignedMeasure : ComplexMeasure ℝ) t =
        charFun ρ t := by
    have hexp (x : ℝ) : Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) =
        (Real.cos (t * x) : ℂ) + Complex.I * (Real.sin (t * x) : ℂ) := by
      rw [show Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin, mul_comm _ Complex.I]
    have hc := integrable_of_continuous_norm_le (ν := (VectorMeasure.scalarMeasureOfReal
      ρ.toSignedMeasure : ComplexMeasure ℝ).variation) (f := fun x : ℝ ↦ (Real.cos (t * x) : ℂ))
      (by fun_prop) fun x ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    have hs := integrable_of_continuous_norm_le (ν := (VectorMeasure.scalarMeasureOfReal
      ρ.toSignedMeasure : ComplexMeasure ℝ).variation)
      (f := fun x : ℝ ↦ Complex.I * (Real.sin (t * x) : ℂ)) (by fun_prop) fun x ↦ by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_sin_le_one _
    rw [fourierStieltjesIntegral_def]; simp_rw [hexp]
    rw [VectorMeasure.integral_fun_add hc hs, VectorMeasure.integral_const_mul]
    change (∫ᵛ x : ℝ, RCLike.ofReal (Real.cos (t * x))
        ∂[ContinuousLinearMap.mul ℝ ℂ; VectorMeasure.scalarMeasureOfReal ρ.toSignedMeasure]) +
      Complex.I * (∫ᵛ x : ℝ, RCLike.ofReal (Real.sin (t * x))
        ∂[ContinuousLinearMap.mul ℝ ℂ; VectorMeasure.scalarMeasureOfReal ρ.toSignedMeasure]) =
      charFun ρ t
    rw [VectorMeasure.integral_ofReal_scalarMeasureOfReal,
      VectorMeasure.integral_ofReal_scalarMeasureOfReal,
      VectorMeasure.integral_mul_toSignedMeasure, VectorMeasure.integral_mul_toSignedMeasure,
      charFun_apply_real]
    have hcos := integrable_of_continuous_norm_le (ν := ρ) (f := fun x ↦ (Real.cos (t * x) : ℂ))
      (by fun_prop) fun x ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    have hsin := integrable_of_continuous_norm_le (ν := ρ) (f := fun x ↦ (Real.sin (t * x) : ℂ))
      (by fun_prop) fun x ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _
    have hcs (x : ℝ) : Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) =
        (Real.cos (t * x) : ℂ) + Complex.I * (Real.sin (t * x) : ℂ) := by
      rw [← Complex.ofReal_mul, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin,
        mul_comm _ Complex.I]
    simp_rw [hcs]
    rw [integral_add hcos (hsin.const_mul Complex.I), integral_const_mul, integral_complex_ofReal,
      integral_complex_ofReal]; rfl
  conv_lhs => rw [← σ.toSignedMeasure_toJordanDecomposition]
  simp only [JordanDecomposition.toSignedMeasure, map_sub, fourierStieltjesIntegral_sub, hpos]

/-- A complex Borel measure on `ℝ` whose Fourier–Stieltjes integral vanishes identically is zero. -/
theorem eq_zero_of_fourierStieltjesIntegral_eq_zero {μ : ComplexMeasure ℝ}
    (h : ∀ t : ℝ, fourierStieltjesIntegral μ t = 0) : μ = 0 := by
  set σ₁ : SignedMeasure ℝ := VectorMeasure.scalarMeasureRealPart μ
  set σ₂ : SignedMeasure ℝ := VectorMeasure.scalarMeasureImagPart μ
  have hdecomp : VectorMeasure.scalarMeasureOfReal σ₁ +
      Complex.I • (VectorMeasure.scalarMeasureOfReal σ₂ : ComplexMeasure ℝ) = μ :=
    VectorMeasure.scalarMeasureOfReal_realPart_add_I_smul_imagPart μ
  have hconj (σ : SignedMeasure ℝ) (t : ℝ) :
      starRingEnd ℂ (fourierStieltjesIntegral
        (VectorMeasure.scalarMeasureOfReal σ : ComplexMeasure ℝ) (-t)) =
        fourierStieltjesIntegral (VectorMeasure.scalarMeasureOfReal σ : ComplexMeasure ℝ) t := by
    rw [fourierStieltjesIntegral_scalarMeasureOfReal, fourierStieltjesIntegral_scalarMeasureOfReal,
      map_sub, charFun_neg, charFun_neg, RingHomCompTriple.comp_apply, RingHom.id_apply,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hsum (t : ℝ) :
      fourierStieltjesIntegral (VectorMeasure.scalarMeasureOfReal σ₁ : ComplexMeasure ℝ) t +
        Complex.I * fourierStieltjesIntegral
          (VectorMeasure.scalarMeasureOfReal σ₂ : ComplexMeasure ℝ) t = 0 := by
    have ht := h t
    rwa [← hdecomp, fourierStieltjesIntegral_add, fourierStieltjesIntegral_smul] at ht
  have hdiff (t : ℝ) :
      fourierStieltjesIntegral (VectorMeasure.scalarMeasureOfReal σ₁ : ComplexMeasure ℝ) t -
        Complex.I * fourierStieltjesIntegral
          (VectorMeasure.scalarMeasureOfReal σ₂ : ComplexMeasure ℝ) t = 0 := by
    simpa [map_add, map_mul, hconj, sub_eq_add_neg] using congrArg (starRingEnd ℂ) (hsum (-t))
  have hσ_zero (σ : SignedMeasure ℝ)
      (hσ : ∀ t : ℝ, fourierStieltjesIntegral
        (VectorMeasure.scalarMeasureOfReal σ : ComplexMeasure ℝ) t = 0) : σ = 0 := by
    have heq : σ.toJordanDecomposition.posPart = σ.toJordanDecomposition.negPart :=
      Measure.ext_of_charFun (funext fun t ↦ sub_eq_zero.mp
        (fourierStieltjesIntegral_scalarMeasureOfReal σ t ▸ hσ t))
    calc σ = σ.toJordanDecomposition.toSignedMeasure := σ.toSignedMeasure_toJordanDecomposition.symm
      _ = 0 := by simp [JordanDecomposition.toSignedMeasure, heq]
  have hσ₁ : σ₁ = 0 := hσ_zero σ₁ fun t ↦ by
    have h2 : (2 : ℂ) * fourierStieltjesIntegral
        (VectorMeasure.scalarMeasureOfReal σ₁ : ComplexMeasure ℝ) t = 0 := by
      linear_combination hsum t + hdiff t
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hσ₂ : σ₂ = 0 := hσ_zero σ₂ fun t ↦ by
    have h2 : (2 * Complex.I) * fourierStieltjesIntegral
        (VectorMeasure.scalarMeasureOfReal σ₂ : ComplexMeasure ℝ) t = 0 := by
      linear_combination hsum t - hdiff t
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  rw [← hdecomp, hσ₁, hσ₂]; simp

/-- Uniqueness theorem for Fourier–Stieltjes transforms of complex Borel measures on `ℝ`. -/
theorem ext_of_fourierStieltjesIntegral_eq {μ ν : ComplexMeasure ℝ}
    (h : ∀ t : ℝ, fourierStieltjesIntegral μ t = fourierStieltjesIntegral ν t) : μ = ν :=
  sub_eq_zero.mp (eq_zero_of_fourierStieltjesIntegral_eq_zero fun t ↦ by
    rw [fourierStieltjesIntegral_sub, h t, sub_self])

/-! ### 2. Complex Riesz–Markov–Kakutani Representation and Weak-`*` Compactness on `C₀(ℝ, ℂ)` -/

private def cutoffFun (R x : ℝ) : ℝ := max 0 (min 1 (R + 1 - |x|))

private lemma cutoffFun_nonneg (R x : ℝ) : 0 ≤ cutoffFun R x := le_max_left 0 _

private lemma cutoffFun_le_one (R x : ℝ) : cutoffFun R x ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

private lemma cutoffFun_eq_one_of_abs_le {R x : ℝ} (hx : |x| ≤ R) : cutoffFun R x = 1 := by
  simp only [cutoffFun]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma cutoffFun_eq_zero_of_le_abs {R x : ℝ} (hx : R + 1 ≤ |x|) : cutoffFun R x = 0 := by
  have h0 : R + 1 - |x| ≤ 0 := by linarith
  simp only [cutoffFun]; rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]

private lemma hasCompactSupport_of_vanish_gt {E : Type*} [Zero E] {f : ℝ → E} {B : ℝ}
    (hf : ∀ x, B < |x| → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_Icc (a := -B) (b := B)) fun x hx ↦
    hf x (lt_of_not_ge fun hle ↦ hx (abs_le.mp hle))

private def cutoffCc (R : ℝ) : C_c(ℝ, ℝ) :=
  ⟨⟨cutoffFun R, by unfold cutoffFun; fun_prop⟩,
    hasCompactSupport_of_vanish_gt (B := R + 1) fun _ hx ↦ cutoffFun_eq_zero_of_le_abs hx.le⟩

private def ccRealToC0Complex (h : C_c(ℝ, ℝ)) : C₀(ℝ, ℂ) where
  toFun x := (h x : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp h.continuous
  zero_at_infty' := (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp
    (ZeroAtInftyContinuousMapClass.zero_at_infty h)

private lemma norm_ccRealToC0Complex_le {h : C_c(ℝ, ℝ)} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x : ℝ, |h x| ≤ M) : ‖ccRealToC0Complex h‖ ≤ M :=
  (BoundedContinuousFunction.norm_le hM0).mpr fun x ↦ by
    change ‖(h x : ℂ)‖ ≤ M; rw [Complex.norm_real, Real.norm_eq_abs]; exact hM x

private def cutoffProdPartCc (R : ℝ) (p : ℂ →L[ℝ] ℝ) (f : C₀(ℝ, ℂ)) : C_c(ℝ, ℝ) where
  toFun x := cutoffFun R x * p (f x)
  continuous_toFun := by unfold cutoffFun; fun_prop
  hasCompactSupport' := hasCompactSupport_of_vanish_gt (B := R + 1) fun x hx ↦ by
    simp [cutoffFun_eq_zero_of_le_abs hx.le]

private def cutoffProdC0 (R : ℝ) (f : C₀(ℝ, ℂ)) : C₀(ℝ, ℂ) :=
  ccRealToC0Complex (cutoffProdPartCc R Complex.reCLM f) +
    Complex.I • ccRealToC0Complex (cutoffProdPartCc R Complex.imCLM f)

private lemma cutoffProdC0_apply (R : ℝ) (f : C₀(ℝ, ℂ)) (x : ℝ) :
    cutoffProdC0 R f x = (cutoffFun R x : ℂ) * f x := by
  change ((cutoffFun R x * (f x).re : ℝ) : ℂ) +
      Complex.I * ((cutoffFun R x * (f x).im : ℝ) : ℂ) = (cutoffFun R x : ℂ) * f x
  conv_rhs => rw [← Complex.re_add_im (f x)]
  push_cast; ring

private lemma tendsto_cutoffProdC0_nat (f : C₀(ℝ, ℂ)) :
    Tendsto (fun N : ℕ ↦ cutoffProdC0 (N : ℝ) f) atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Filter.mem_cocompact.mp (Metric.tendsto_nhds.mp
      (ZeroAtInftyContinuousMapClass.zero_at_infty f) (ε / 2) (half_pos hε)) with ⟨K, hK, hKsub⟩
  rcases hK.isBounded.subset_closedBall 0 with ⟨B, hKB⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge B
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun x ↦ ?_)
    (half_lt_self hε)
  change ‖cutoffProdC0 (N : ℝ) f x - f x‖ ≤ ε / 2
  rw [cutoffProdC0_apply]
  by_cases hx : |x| ≤ (N : ℝ)
  · simp [cutoffFun_eq_one_of_abs_le hx, (half_pos hε).le]
  · push Not at hx
    have hxK : x ∉ K := fun hm ↦ by
      have hb := Metric.mem_closedBall.mp (hKB hm)
      rw [Real.dist_0_eq_abs] at hb
      linarith [hN₀.trans (Nat.cast_le.mpr hN)]
    have hfx : ‖f x‖ ≤ ε / 2 := by
      have hd := hKsub hxK; rw [Set.mem_ofPred_eq, dist_zero_right] at hd; exact hd.le
    have hcut : |cutoffFun (N : ℝ) x - 1| ≤ 1 := abs_le.mpr
      ⟨by linarith [cutoffFun_nonneg (N : ℝ) x], by linarith [cutoffFun_le_one (N : ℝ) x]⟩
    calc ‖(cutoffFun (N : ℝ) x : ℂ) * f x - f x‖
        = |cutoffFun (N : ℝ) x - 1| * ‖f x‖ := by
          rw [show (cutoffFun (N : ℝ) x : ℂ) * f x - f x =
            ((cutoffFun (N : ℝ) x - 1 : ℝ) : ℂ) * f x by push_cast; ring,
            norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 * (ε / 2) := mul_le_mul hcut hfx (norm_nonneg _) zero_le_one
      _ = ε / 2 := one_mul _

private lemma zero_at_infty_of_vanish_outside_compact {f : ℝ → ℂ} {K : Set ℝ}
    (hK : IsCompact K) (hf : ∀ x ∉ K, f x = 0) : Tendsto f (cocompact ℝ) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  rw [Filter.Eventually, Filter.mem_cocompact]
  exact ⟨K, hK, fun x (hx : x ∉ K) ↦ by simp [Set.mem_ofPred_eq, hf x hx, hε]⟩

private def extIccC0 (N : ℕ) (h : C(Set.Icc (-(N + 1 : ℝ)) (N + 1), ℂ)) : C₀(ℝ, ℂ) where
  toFun x := (cutoffFun (N : ℝ) x : ℂ) * h (Set.projIcc (-(N + 1 : ℝ)) (N + 1) (by linarith) x)
  continuous_toFun := by unfold cutoffFun; fun_prop
  zero_at_infty' := zero_at_infty_of_vanish_outside_compact isCompact_Icc fun x hx ↦ by
    have habs : (N : ℝ) + 1 < |x| := lt_of_not_ge fun hle ↦ hx (abs_le.mp hle)
    simp [cutoffFun_eq_zero_of_le_abs habs.le]

private theorem separableSpace_c0_real_complex : TopologicalSpace.SeparableSpace C₀(ℝ, ℂ) := by
  let S : Set C₀(ℝ, ℂ) := ⋃ N : ℕ, Set.range fun k : ℕ ↦
    extIccC0 N (TopologicalSpace.denseSeq C(Set.Icc (-(N + 1 : ℝ)) (N + 1), ℂ) k)
  refine ⟨⟨S, Set.countable_iUnion fun _ ↦ Set.countable_range _, ?_⟩⟩
  rw [Metric.dense_iff]; intro f ε hε
  rcases Metric.tendsto_atTop.mp (tendsto_cutoffProdC0_nat f) (ε / 2) (half_pos hε) with ⟨N, hN⟩
  have hfN : dist (cutoffProdC0 (N : ℝ) f) f < ε / 2 := hN N le_rfl
  let f_res : C(Set.Icc (-(N + 1 : ℝ)) (N + 1), ℂ) :=
    f.toContinuousMap.restrict (Set.Icc (-(N + 1 : ℝ)) (N + 1))
  have hext_eq : extIccC0 N f_res = cutoffProdC0 (N : ℝ) f := by
    ext x; rw [cutoffProdC0_apply]
    change (cutoffFun (N : ℝ) x : ℂ) *
        f (Set.projIcc (-(N + 1 : ℝ)) (N + 1) (by linarith) x : ℝ) = (cutoffFun (N : ℝ) x : ℂ) * f x
    by_cases hx : x ∈ Set.Icc (-(N + 1 : ℝ)) (N + 1)
    · rw [Set.projIcc_of_mem _ hx]
    · have habs : (N : ℝ) + 1 < |x| := lt_of_not_ge fun hle ↦ hx (abs_le.mp hle)
      simp [cutoffFun_eq_zero_of_le_abs habs.le]
  rcases Metric.denseRange_iff.mp
      (TopologicalSpace.denseRange_denseSeq C(Set.Icc (-(N + 1 : ℝ)) (N + 1), ℂ)) f_res (ε / 2)
      (half_pos hε) with ⟨k, hk⟩
  have hlip : ‖extIccC0 N f_res - extIccC0 N (TopologicalSpace.denseSeq _ k)‖ ≤
      ‖f_res - TopologicalSpace.denseSeq _ k‖ :=
    (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x ↦ by
      change ‖(cutoffFun (N : ℝ) x : ℂ) * f_res _ - (cutoffFun (N : ℝ) x : ℂ) * _‖ ≤ _
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (cutoffFun_nonneg _ _)]
      exact (mul_le_mul (cutoffFun_le_one _ _) (ContinuousMap.norm_coe_le_norm (f_res - _) _)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine ⟨extIccC0 N (TopologicalSpace.denseSeq _ k), ?_,
    Set.mem_iUnion.mpr ⟨N, Set.mem_range.mpr ⟨k, rfl⟩⟩⟩
  rw [Metric.mem_ball, dist_comm]
  rw [← hext_eq, dist_comm] at hfN
  calc dist f (extIccC0 N (TopologicalSpace.denseSeq _ k))
      ≤ dist f (extIccC0 N f_res) +
          dist (extIccC0 N f_res) (extIccC0 N (TopologicalSpace.denseSeq _ k)) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hfN (by
        rw [dist_eq_norm]; exact lt_of_le_of_lt hlip (by rwa [← dist_eq_norm]))
    _ = ε := add_halves ε

private lemma exists_weakStar_tendsto_subseq {C : ℝ}
    (Λ_seq : ℕ → StrongDual ℂ C₀(ℝ, ℂ)) (hΛ : ∀ n, ‖Λ_seq n‖ ≤ C) :
    ∃ (Λ : StrongDual ℂ C₀(ℝ, ℂ)) (φ : ℕ → ℕ),
      StrictMono φ ∧ ‖Λ‖ ≤ C ∧
      ∀ f : C₀(ℝ, ℂ), Tendsto (fun m ↦ Λ_seq (φ m) f) atTop (𝓝 (Λ f)) := by
  have : TopologicalSpace.SeparableSpace C₀(ℝ, ℂ) := separableSpace_c0_real_complex
  have hcpt := WeakDual.isSeqCompact_closedBall ℂ C₀(ℝ, ℂ) 0 C
  rcases hcpt (x := fun n ↦ (Λ_seq n).toWeakDual)
      (fun n ↦ by simp [Metric.mem_closedBall, dist_zero_right, hΛ n]) with ⟨w, hw, φ, hφ, ht⟩
  exact ⟨w.toStrongDual, φ, hφ, by simpa [Metric.mem_closedBall, dist_zero_right] using hw,
    fun f ↦ (WeakDual.eval_continuous f).continuousAt.tendsto.comp ht⟩

private lemma integrable_c0 (μ : ComplexMeasure ℝ) (f : C₀(ℝ, ℂ)) : μ.Integrable f :=
  integrable_of_continuous_norm_le f.continuous fun x ↦
    BoundedContinuousFunction.norm_coe_le_norm f.toBCF x

private def c0PairingLinear (μ : ComplexMeasure ℝ) : C₀(ℝ, ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∫ᵛ x : ℝ, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
  map_add' f g := VectorMeasure.integral_fun_add (integrable_c0 μ f) (integrable_c0 μ g)
  map_smul' c f := by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact VectorMeasure.integral_const_mul _ _ _

/-- The continuous `ℂ`-linear functional on `C₀(ℝ, ℂ)` induced by integration against a complex
Borel measure `μ : ComplexMeasure ℝ`. -/
def c0StrongDual (μ : ComplexMeasure ℝ) : StrongDual ℂ C₀(ℝ, ℂ) :=
  (c0PairingLinear μ).mkContinuous (μ.variation.real Set.univ) fun f ↦
    norm_integral_mul_le_of_norm_le μ fun x ↦ BoundedContinuousFunction.norm_coe_le_norm f.toBCF x

/-- Definitional characterization of `MeasureTheory.ComplexMeasure.c0StrongDual` on `C₀(ℝ, ℂ)`. -/
theorem c0StrongDual_def (μ : ComplexMeasure ℝ) :
    ⇑(c0StrongDual μ) =
      fun f : C₀(ℝ, ℂ) ↦ ∫ᵛ x : ℝ, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by rfl

/-- Applying `c0StrongDual μ` to `f : C₀(ℝ, ℂ)` computes the vector-measure integral of `f`
against `μ`. -/
@[simp, grind =]
theorem c0StrongDual_apply (μ : ComplexMeasure ℝ) (f : C₀(ℝ, ℂ)) :
    c0StrongDual μ f = ∫ᵛ x : ℝ, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by rfl

/-- The operator norm of `c0StrongDual μ` on `C₀(ℝ, ℂ)` is bounded above by the total variation
`μ.variation.real Set.univ`. -/
theorem norm_c0StrongDual_le (μ : ComplexMeasure ℝ) :
    ‖c0StrongDual μ‖ ≤ μ.variation.real Set.univ :=
  LinearMap.mkContinuous_norm_le _ measureReal_nonneg _

private def cutoffExpC0 (N : ℕ) (t : ℝ) : C₀(ℝ, ℂ) where
  toFun x := (cutoffFun (N : ℝ) x : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))
  continuous_toFun := by unfold cutoffFun; fun_prop
  zero_at_infty' := zero_at_infty_of_vanish_outside_compact
    (isCompact_Icc (a := -((N : ℝ) + 1)) (b := (N : ℝ) + 1)) fun x hx ↦ by
      have habs : (N : ℝ) + 1 < |x| := lt_of_not_ge fun hle ↦ hx (abs_le.mp hle)
      simp [cutoffFun_eq_zero_of_le_abs habs.le]

/-- A complex Borel measure on `ℝ` whose integral against every function in `C₀(ℝ, ℂ)` vanishes is
identically zero. -/
theorem eq_zero_of_integral_c0_eq_zero {μ : ComplexMeasure ℝ}
    (h : ∀ f : C₀(ℝ, ℂ), ∫ᵛ x : ℝ, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] = 0) : μ = 0 := by
  refine eq_zero_of_fourierStieltjesIntegral_eq_zero fun t ↦ ?_
  have htend : Tendsto
      (fun N : ℕ ↦ ∫ᵛ x : ℝ, cutoffExpC0 N t x ∂[ContinuousLinearMap.mul ℝ ℂ; μ])
      atTop (𝓝 (fourierStieltjesIntegral μ t)) := by
    rw [fourierStieltjesIntegral_def]
    refine VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ (cutoffExpC0 N t).continuous.aestronglyMeasurable) (integrable_const 1)
      (fun N ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · change ‖(cutoffFun (N : ℝ) x : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ ≤ 1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoffFun_nonneg _ _),
        norm_exp_I_mul_real_mul_real, mul_one]
      exact cutoffFun_le_one _ _
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge |x|
      filter_upwards [Filter.Ici_mem_atTop N₀] with N hN
      change _ = (cutoffFun (N : ℝ) x : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))
      rw [cutoffFun_eq_one_of_abs_le (hN₀.trans (Nat.cast_le.mpr hN)), Complex.ofReal_one, one_mul]
  exact tendsto_nhds_unique htend (by simp [h])

/-- Two complex Borel measures on `ℝ` that assign the same integral to every function in
`C₀(ℝ, ℂ)` are equal. -/
theorem ext_of_integral_c0_eq {μ ν : ComplexMeasure ℝ}
    (h : ∀ f : C₀(ℝ, ℂ),
      ∫ᵛ x : ℝ, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
        ∫ᵛ x : ℝ, f x ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) :
    μ = ν :=
  sub_eq_zero.mp (eq_zero_of_integral_c0_eq_zero fun f ↦ by
    rw [VectorMeasure.integral_sub_vectorMeasure (integrable_c0 μ f) (integrable_c0 ν f),
      h f, sub_self])

/-- Integration against `C₀(ℝ, ℂ)` injects `ComplexMeasure ℝ` into `StrongDual ℂ C₀(ℝ, ℂ)`. -/
theorem c0StrongDual_injective : Function.Injective c0StrongDual := fun _ _ h ↦
  ext_of_integral_c0_eq fun f ↦ DFunLike.congr_fun h f

private def ccPullbackLinear (Λ : StrongDual ℂ C₀(ℝ, ℂ)) (p : ℂ →L[ℝ] ℝ) : C_c(ℝ, ℝ) →ₗ[ℝ] ℝ where
  toFun h := p (Λ (ccRealToC0Complex h))
  map_add' h₁ h₂ := by
    have heq : ccRealToC0Complex (h₁ + h₂) = ccRealToC0Complex h₁ + ccRealToC0Complex h₂ := by
      ext x; simp [ccRealToC0Complex]
    rw [heq, map_add, map_add]
  map_smul' r h := by
    have heq : ccRealToC0Complex (r • h) = (r : ℂ) • ccRealToC0Complex h := by
      ext x; simp [ccRealToC0Complex]
    rw [heq, map_smul, smul_eq_mul, ← Complex.real_smul, p.map_smul, RingHom.id_apply]

private lemma exists_complexMeasure_c0_rep (Λ : StrongDual ℂ C₀(ℝ, ℂ)) {C : ℝ} (hΛ : ‖Λ‖ ≤ C) :
    ∃ μ : ComplexMeasure ℝ,
      ∀ f : C₀(ℝ, ℂ), ∫ᵛ x : ℝ, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] = Λ f := by
  have hC : 0 ≤ C := (norm_nonneg Λ).trans hΛ
  let L_re := ccPullbackLinear Λ Complex.reCLM
  let L_im := ccPullbackLinear Λ Complex.imCLM
  have hnorm_apply (h : C_c(ℝ, ℝ)) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, |h x| ≤ M) :
      ‖Λ (ccRealToC0Complex h)‖ ≤ C * M :=
    (Λ.le_opNorm _).trans (mul_le_mul hΛ (norm_ccRealToC0Complex_le hM0 hM) (norm_nonneg _) hC)
  have hbdd (p : ℂ →L[ℝ] ℝ) (hp : ∀ z : ℂ, |p z| ≤ ‖z‖) (f : C_c(ℝ, ℝ)) :
      BddAbove ((ccPullbackLinear Λ p) '' Set.Icc 0 f) := by
    refine ⟨C * ‖f.toBoundedContinuousFunction‖, ?_⟩
    rintro _ ⟨h, ⟨hh0, hhf⟩, rfl⟩
    refine (le_abs_self _).trans ((hp _).trans (hnorm_apply h (norm_nonneg _) fun x ↦ ?_))
    rw [abs_of_nonneg (hh0 x)]
    exact (hhf x).trans ((le_abs_self _).trans
      (BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction x))
  have hbdd_re := hbdd Complex.reCLM Complex.abs_re_le_norm
  have hbdd_im := hbdd Complex.imCLM Complex.abs_im_le_norm
  have h_fin_riesz (P : C_c(ℝ, ℝ) →ₚ[ℝ] ℝ)
      (hP : ∀ f : C_c(ℝ, ℝ), 0 ≤ f → (∀ x, f x ≤ 1) → P f ≤ C) :
      IsFiniteMeasure (RealRMK.rieszMeasure P) := by
    constructor
    have huniv : (Set.univ : Set ℝ) = ⋃ N : ℕ, Set.Icc (-(N : ℝ)) (N : ℝ) := by
      ext x; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Icc, ← abs_le, true_iff]
      exact exists_nat_ge |x|
    have hmono : Monotone (fun N : ℕ ↦ Set.Icc (-(N : ℝ)) (N : ℝ)) := fun m n hmn x hx ↦
      ⟨by linarith [hx.1, (Nat.cast_le (α := ℝ)).mpr hmn],
       by linarith [hx.2, (Nat.cast_le (α := ℝ)).mpr hmn]⟩
    rw [huniv, hmono.measure_iUnion]
    refine lt_of_le_of_lt (b := ENNReal.ofReal C) (iSup_le fun N ↦ ?_) ENNReal.ofReal_lt_top
    refine (RealRMK.rieszMeasure_le_of_eq_one P (f := cutoffCc (N : ℝ))
      (fun x ↦ cutoffFun_nonneg (N : ℝ) x) isCompact_Icc
      (fun x hx ↦ cutoffFun_eq_one_of_abs_le (abs_le.mpr hx))).trans (ENNReal.ofReal_le_ofReal ?_)
    exact hP (cutoffCc (N : ℝ)) (fun x ↦ cutoffFun_nonneg _ x) (fun x ↦ cutoffFun_le_one _ x)
  have hfin_pos (p : ℂ →L[ℝ] ℝ) (hp : ∀ z : ℂ, |p z| ≤ ‖z‖) :
      IsFiniteMeasure (RealRMK.rieszMeasure
        (TauCeti.RealRMK.posPart (ccPullbackLinear Λ p) (hbdd p hp))) :=
    h_fin_riesz _ fun f hf0 hf1 ↦ TauCeti.RealRMK.posPart_apply_le (hbdd p hp) hf0 fun g hg0 hgf ↦
      ((le_abs_self _).trans (hp _)).trans (by simpa using hnorm_apply g zero_le_one (fun x ↦ by
        rw [abs_of_nonneg (hg0 x)]; exact (hgf x).trans (hf1 x)))
  have hfin_neg (p : ℂ →L[ℝ] ℝ) (hp : ∀ z : ℂ, |p z| ≤ ‖z‖) :
      IsFiniteMeasure (RealRMK.rieszMeasure
        (TauCeti.RealRMK.negPart (ccPullbackLinear Λ p) (hbdd p hp))) :=
    h_fin_riesz _ fun f hf0 hf1 ↦ TauCeti.RealRMK.negPart_apply_le (hbdd p hp) hf0 fun g hg0 hgf ↦
      ((neg_le_abs _).trans (hp _)).trans (by simpa using hnorm_apply g zero_le_one (fun x ↦ by
        rw [abs_of_nonneg (hg0 x)]; exact (hgf x).trans (hf1 x)))
  have := hfin_pos Complex.reCLM Complex.abs_re_le_norm
  have := hfin_neg Complex.reCLM Complex.abs_re_le_norm
  have := hfin_pos Complex.imCLM Complex.abs_im_le_norm
  have := hfin_neg Complex.imCLM Complex.abs_im_le_norm
  let σ_re : SignedMeasure ℝ :=
    (RealRMK.rieszMeasure (TauCeti.RealRMK.posPart L_re hbdd_re)).toSignedMeasure -
      (RealRMK.rieszMeasure (TauCeti.RealRMK.negPart L_re hbdd_re)).toSignedMeasure
  let σ_im : SignedMeasure ℝ :=
    (RealRMK.rieszMeasure (TauCeti.RealRMK.posPart L_im hbdd_im)).toSignedMeasure -
      (RealRMK.rieszMeasure (TauCeti.RealRMK.negPart L_im hbdd_im)).toSignedMeasure
  let μ : ComplexMeasure ℝ :=
    VectorMeasure.scalarMeasureOfReal σ_re +
      Complex.I • (VectorMeasure.scalarMeasureOfReal σ_im : ComplexMeasure ℝ)
  have h_cc_real (h : C_c(ℝ, ℝ)) :
      ∫ᵛ x : ℝ, ccRealToC0Complex h x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
        Λ (ccRealToC0Complex h) := by
    rw [VectorMeasure.integral_add_vectorMeasure (integrable_c0 _ _) (integrable_c0 _ _),
      VectorMeasure.integral_smul_vectorMeasure_mul]
    change (∫ᵛ x : ℝ, RCLike.ofReal (h x)
        ∂[ContinuousLinearMap.mul ℝ ℂ; VectorMeasure.scalarMeasureOfReal σ_re]) +
      Complex.I * (∫ᵛ x : ℝ, RCLike.ofReal (h x)
        ∂[ContinuousLinearMap.mul ℝ ℂ; VectorMeasure.scalarMeasureOfReal σ_im]) =
      Λ (ccRealToC0Complex h)
    rw [VectorMeasure.integral_ofReal_scalarMeasureOfReal,
      VectorMeasure.integral_ofReal_scalarMeasureOfReal,
      VectorMeasure.integral_mul_toSignedMeasure_sub h.integrable h.integrable,
      VectorMeasure.integral_mul_toSignedMeasure_sub h.integrable h.integrable,
      TauCeti.RealRMK.integral_rieszMeasure_posPart_sub_integral_rieszMeasure_negPart,
      TauCeti.RealRMK.integral_rieszMeasure_posPart_sub_integral_rieszMeasure_negPart]
    change (Λ (ccRealToC0Complex h)).re + Complex.I * (Λ (ccRealToC0Complex h)).im = _
    rw [mul_comm Complex.I, Complex.re_add_im]
  refine ⟨μ, fun f ↦ ?_⟩
  have h_cutoff_eq (N : ℕ) :
      ∫ᵛ x : ℝ, cutoffProdC0 (N : ℝ) f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
        Λ (cutoffProdC0 (N : ℝ) f) := by
    have hre := integrable_c0 μ (ccRealToC0Complex (cutoffProdPartCc (N : ℝ) Complex.reCLM f))
    have him : μ.Integrable (fun x : ℝ ↦
        Complex.I * ccRealToC0Complex (cutoffProdPartCc (N : ℝ) Complex.imCLM f) x) :=
      (integrable_c0 μ (ccRealToC0Complex (cutoffProdPartCc (N : ℝ) Complex.imCLM f))).smul
        Complex.I
    have hfun (x : ℝ) : cutoffProdC0 (N : ℝ) f x =
        ccRealToC0Complex (cutoffProdPartCc (N : ℝ) Complex.reCLM f) x +
          Complex.I * ccRealToC0Complex (cutoffProdPartCc (N : ℝ) Complex.imCLM f) x := rfl
    simp_rw [hfun]
    rw [VectorMeasure.integral_fun_add hre him, VectorMeasure.integral_const_mul,
      h_cc_real, h_cc_real]
    simp [cutoffProdC0, map_add, map_smul]
  have htend_rhs : Tendsto (fun N : ℕ ↦ Λ (cutoffProdC0 (N : ℝ) f)) atTop (𝓝 (Λ f)) :=
    (Λ.continuous.tendsto f).comp (tendsto_cutoffProdC0_nat f)
  have htend_lhs : Tendsto
      (fun N : ℕ ↦ ∫ᵛ x : ℝ, cutoffProdC0 (N : ℝ) f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ])
      atTop (𝓝 (∫ᵛ x : ℝ, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ])) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    let Mv : ℝ := μ.variation.real Set.univ + 1
    have hMv_pos : 0 < Mv := by linarith [measureReal_nonneg (μ := μ.variation) (s := Set.univ)]
    rcases Metric.tendsto_atTop.mp (tendsto_cutoffProdC0_nat f) (ε / Mv)
        (div_pos hε hMv_pos) with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hdist := hN₀ N hN; rw [dist_eq_norm] at hdist ⊢
    rw [← VectorMeasure.integral_fun_sub (integrable_c0 μ _) (integrable_c0 μ f)]
    have hb := norm_integral_mul_le_of_norm_le μ
      (f := fun x : ℝ ↦ cutoffProdC0 (N : ℝ) f x - f x)
      (M := ‖cutoffProdC0 (N : ℝ) f - f‖) fun x ↦
        BoundedContinuousFunction.norm_coe_le_norm (cutoffProdC0 (N : ℝ) f - f).toBCF x
    calc ‖∫ᵛ x : ℝ, cutoffProdC0 (N : ℝ) f x - f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖
        ≤ μ.variation.real Set.univ * ‖cutoffProdC0 (N : ℝ) f - f‖ := hb
      _ ≤ Mv * ‖cutoffProdC0 (N : ℝ) f - f‖ := by
          have : 0 ≤ ‖cutoffProdC0 (N : ℝ) f - f‖ := norm_nonneg _; nlinarith
      _ < Mv * (ε / Mv) := mul_lt_mul_of_pos_left hdist hMv_pos
      _ = ε := mul_div_cancel₀ ε hMv_pos.ne'
  exact tendsto_nhds_unique htend_lhs (by simpa [h_cutoff_eq] using htend_rhs)

private lemma variation_real_univ_le_of_c0_rep (μ : ComplexMeasure ℝ) (Λ : StrongDual ℂ C₀(ℝ, ℂ))
    {C : ℝ} (hΛ : ‖Λ‖ ≤ C)
    (h_c0_rep : ∀ f : C₀(ℝ, ℂ), ∫ᵛ x : ℝ, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] = Λ f) :
    μ.variation.real Set.univ ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg Λ).trans hΛ
  suffices hvar : μ.variation Set.univ ≤ ENNReal.ofReal C by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvar).trans_eq (ENNReal.toReal_ofReal hC)
  by_contra! hgt
  rcases VectorMeasure.exists_lt_sum_of_lt_variation μ MeasurableSet.univ hgt with
    ⟨P, _, hP_disj, hP_meas, hP_lt⟩
  suffices hsum_le : ∑ p ∈ P, ‖μ p‖ ≤ C by
    have hsum_enn : ∑ p ∈ P, ‖μ p‖ₑ ≤ ENNReal.ofReal C := by
      have heq : (∑ p ∈ P, ‖μ p‖ₑ) = ENNReal.ofReal (∑ p ∈ P, ‖μ p‖) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun p _ ↦ norm_nonneg _]
        exact Finset.sum_congr rfl fun p _ ↦ (ofReal_norm (μ p)).symm
      exact heq ▸ ENNReal.ofReal_le_ofReal hsum_le
    exact (hP_lt.trans_le hsum_enn).false
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases P.eq_empty_or_nonempty with rfl | hP_ne
  · simp; linarith
  let ν : Measure ℝ := μ.variation
  let δ : ℝ := ε / (8 * (P.card : ℝ))
  have hcard_pos : (0 : ℝ) < P.card := Nat.cast_pos.mpr hP_ne.card_pos
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have hδ_ne : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  have hK_ex (p : Set ℝ) :
      ∃ K : Set ℝ, K ⊆ p ∧ IsCompact K ∧ (p ∈ P → ν (p \ K) < ENNReal.ofReal δ) := by
    by_cases hp : p ∈ P
    · rcases (hP_meas p hp).exists_isCompact_sdiff_lt (measure_ne_top ν p) hδ_ne with
        ⟨K, hKp, hKc, hKd⟩
      exact ⟨K, hKp, hKc, fun _ ↦ hKd⟩
    · exact ⟨∅, Set.empty_subset _, isCompact_empty, fun h ↦ (hp h).elim⟩
  choose K hKp hK_cpt hK_diff using hK_ex
  have hK_disj : (P : Set (Set ℝ)).PairwiseDisjoint K := fun p hp q hq hpq ↦
    (hP_disj hp hq hpq).mono (hKp p) (hKp q)
  have hsep_ex (p q : Set ℝ) :
      ∃ V W : Set ℝ, IsOpen V ∧ IsOpen W ∧
        (p ∈ P → q ∈ P → p ≠ q → K p ⊆ V ∧ K q ⊆ W ∧ Disjoint V W) := by
    by_cases hpq : p ∈ P ∧ q ∈ P ∧ p ≠ q
    · rcases SeparatedNhds.of_isCompact_isCompact (hK_cpt p) (hK_cpt q)
          (hK_disj hpq.1 hpq.2.1 hpq.2.2) with ⟨V, W, hVo, hWo, hKV, hKW, hVW⟩
      exact ⟨V, W, hVo, hWo, fun _ _ _ ↦ ⟨hKV, hKW, hVW⟩⟩
    · exact ⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ,
        fun hp hq hne ↦ (hpq ⟨hp, hq, hne⟩).elim⟩
  choose Vsep Wsep hVsep_open hWsep_open hVW_sep using hsep_ex
  have hG_ex (p : Set ℝ) :
      ∃ G : Set ℝ, K p ⊆ G ∧ IsOpen G ∧ Bornology.IsBounded G ∧
        ν (G \ K p) < ENNReal.ofReal δ := by
    rcases (hK_cpt p).isClosed.measurableSet.exists_isOpen_sdiff_lt
        (measure_ne_top ν (K p)) hδ_ne with ⟨G₀, hKG₀, hG₀_open, _, hG₀_diff⟩
    rcases (hK_cpt p).isBounded.subset_ball 0 with ⟨R, hKR⟩
    refine ⟨G₀ ∩ Metric.ball 0 R, Set.subset_inter hKG₀ hKR,
      hG₀_open.inter Metric.isOpen_ball, Metric.isBounded_ball.subset Set.inter_subset_right, ?_⟩
    exact (measure_mono (Set.sdiff_subset_sdiff_left Set.inter_subset_left)).trans_lt hG₀_diff
  choose G hKG hG_open hG_bdd hG_diff using hG_ex
  classical
  let U (p : Set ℝ) : Set ℝ :=
    G p ∩ (⋂ q ∈ P.erase p, Vsep p q) ∩ (⋂ q ∈ P.erase p, Wsep q p)
  have hU_open (p : Set ℝ) : IsOpen (U p) :=
    ((hG_open p).inter (isOpen_biInter_finset fun q _ ↦ hVsep_open p q)).inter
      (isOpen_biInter_finset fun q _ ↦ hWsep_open q p)
  have hKU {p : Set ℝ} (hp : p ∈ P) : K p ⊆ U p := by
    refine Set.subset_inter (Set.subset_inter (hKG p) ?_) ?_
    · refine Set.subset_iInter₂ fun q hq ↦ ?_
      rcases Finset.mem_erase.mp hq with ⟨hqp, hqP⟩
      exact (hVW_sep p q hp hqP hqp.symm).1
    · refine Set.subset_iInter₂ fun q hq ↦ ?_
      rcases Finset.mem_erase.mp hq with ⟨hqp, hqP⟩
      exact (hVW_sep q p hqP hp hqp).2.1
  have hU_disj : (P : Set (Set ℝ)).PairwiseDisjoint U := fun p hp q hq hpq ↦ by
    have hq_er : q ∈ P.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
    have hp_er : p ∈ P.erase q := Finset.mem_erase.mpr ⟨hpq, hp⟩
    exact (hVW_sep p q hp hq hpq).2.2.mono
      (Set.inter_subset_left.trans (Set.inter_subset_right.trans
        (Set.biInter_subset_of_mem hq_er)))
      (Set.inter_subset_right.trans (Set.biInter_subset_of_mem hp_er))
  have hχ_ex (p : Set ℝ) :
      ∃ χ : C₀(ℝ, ℂ), (∀ x, ‖χ x‖ ≤ 1) ∧
        (p ∈ P → (∀ x ∈ K p, χ x = 1) ∧ (∀ x ∉ U p, χ x = 0)) := by
    by_cases hp : p ∈ P
    · rcases exists_continuous_zero_one_of_isClosed (hU_open p).isClosed_compl (hK_cpt p).isClosed
          (Set.disjoint_compl_left_iff_subset.mpr (hKU hp)) with ⟨ψ, hψ0, hψ1, hψIcc⟩
      rcases (hG_bdd p).subset_closedBall 0 with ⟨R, hGR⟩
      refine ⟨⟨⟨fun x ↦ (ψ x : ℂ), Complex.continuous_ofReal.comp ψ.continuous⟩,
        zero_at_infty_of_vanish_outside_compact (isCompact_closedBall 0 R) fun x hx ↦ by
          have hxU : x ∈ (U p)ᶜ := fun hxU' ↦ hx (hGR hxU'.1.1)
          simp [hψ0 hxU]⟩,
        fun x ↦ ?_, fun _ ↦ ⟨fun x hx ↦ by change (ψ x : ℂ) = 1; simp [hψ1 hx],
          fun x hx ↦ by change (ψ x : ℂ) = 0; simp [hψ0 hx]⟩⟩
      change ‖(ψ x : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψIcc x).1]
      exact (hψIcc x).2
    · exact ⟨0, fun _ ↦ by simp, fun h ↦ (hp h).elim⟩
  choose χ hχ_norm hχ_prop using hχ_ex
  let w (p : Set ℝ) : ℂ := if μ p = 0 then 0 else star (μ p) / (‖μ p‖ : ℂ)
  have hw_norm (p : Set ℝ) : ‖w p‖ ≤ 1 := by
    dsimp only [w]; split_ifs with hp0; · simp
    rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hp0)]
  have hw_mul (p : Set ℝ) : w p * μ p = (‖μ p‖ : ℂ) := by
    dsimp only [w]; split_ifs with hp0; · simp [hp0]
    have hn : (‖μ p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hp0)
    rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', pow_two, mul_div_assoc,
      div_self hn, mul_one]
  let f_test : C₀(ℝ, ℂ) := ∑ p ∈ P, w p • χ p
  have hf_norm : ‖f_test‖ ≤ 1 := by
    refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x ↦ ?_
    change ‖(∑ p ∈ P, w p • χ p) x‖ ≤ 1
    have h_eval : (∑ p ∈ P, w p • χ p) x = ∑ p ∈ P, w p * χ p x := by simp
    rw [h_eval]
    by_cases hx_ex : ∃ p ∈ P, x ∈ U p
    · rcases hx_ex with ⟨p₀, hp₀, hxp₀⟩
      rw [Finset.sum_eq_single p₀]
      · rw [norm_mul]
        exact (mul_le_mul (hw_norm p₀) (hχ_norm p₀ x) (norm_nonneg _) zero_le_one).trans_eq
          (one_mul 1)
      · intro q hq hqp₀
        have hxq : x ∉ U q := fun hxq' ↦
          Set.disjoint_left.mp (hU_disj hp₀ hq hqp₀.symm) hxp₀ hxq'
        rw [(hχ_prop q hq).2 x hxq, mul_zero]
      · intro hp₀'; exact (hp₀' hp₀).elim
    · push Not at hx_ex
      rw [Finset.sum_eq_zero fun p hp ↦ by rw [(hχ_prop p hp).2 x (hx_ex p hp), mul_zero],
        norm_zero]
      exact zero_le_one
  have hΛ_bound : ‖∫ᵛ x : ℝ, f_test x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ ≤ C := by
    rw [h_c0_rep f_test]
    exact (Λ.le_opNorm f_test).trans
      ((mul_le_mul hΛ hf_norm (norm_nonneg _) hC).trans_eq (mul_one C))
  have hp_err {p : Set ℝ} (hp : p ∈ P) :
      ‖∫ᵛ x : ℝ, χ p x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] - μ p‖ ≤ 4 * δ := by
    have hp_ind : ∫ᵛ x : ℝ, p.indicator (fun _ : ℝ ↦ (1 : ℂ)) x
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] = μ p := by
      simpa using VectorMeasure.integral_indicator_const (μ := μ)
        (B := ContinuousLinearMap.mul ℝ ℂ) (1 : ℂ) (hP_meas p hp)
    have hχ_int : μ.Integrable (χ p) := integrable_c0 μ (χ p)
    have hp_int : μ.Integrable (p.indicator fun _ : ℝ ↦ (1 : ℂ)) :=
      (integrable_const (1 : ℂ)).indicator (hP_meas p hp)
    rw [← hp_ind, ← VectorMeasure.integral_fun_sub hχ_int hp_int]
    let E_bad : Set ℝ := (p \ K p) ∪ (U p \ K p)
    have hE_meas : MeasurableSet E_bad :=
      ((hP_meas p hp).diff (hK_cpt p).isClosed.measurableSet).union
        ((hU_open p).measurableSet.diff (hK_cpt p).isClosed.measurableSet)
    have h_dom (x : ℝ) :
        ‖χ p x - p.indicator (fun _ : ℝ ↦ (1 : ℂ)) x‖ ≤
          E_bad.indicator (fun _ : ℝ ↦ (2 : ℝ)) x := by
      by_cases hxK : x ∈ K p
      · rw [(hχ_prop p hp).1 x hxK, Set.indicator_of_mem (hKp p hxK), sub_self, norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ by norm_num) x
      · by_cases hx_pu : x ∈ p ∪ U p
        · have hxE : x ∈ E_bad := hx_pu.elim (fun h ↦ Or.inl ⟨h, hxK⟩) (fun h ↦ Or.inr ⟨h, hxK⟩)
          rw [Set.indicator_of_mem hxE]
          have hind_le : ‖p.indicator (fun _ : ℝ ↦ (1 : ℂ)) x‖ ≤ 1 := by
            by_cases hxp : x ∈ p <;> simp [hxp]
          exact (norm_sub_le _ _).trans (by linarith [hχ_norm p x])
        · rw [(hχ_prop p hp).2 x (fun h ↦ hx_pu (Or.inr h)),
            Set.indicator_of_notMem (fun h ↦ hx_pu (Or.inl h)), sub_self, norm_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ by norm_num) x
    have h1 := VectorMeasure.norm_integral_le_integral_norm (μ := μ)
      (B := ContinuousLinearMap.mul ℝ ℂ)
      (f := fun x : ℝ ↦ χ p x - p.indicator (fun _ : ℝ ↦ (1 : ℂ)) x)
    have h2 : ∫ x : ℝ, ‖χ p x - p.indicator (fun _ : ℝ ↦ (1 : ℂ)) x‖ ∂ν ≤ 2 * ν.real E_bad := by
      refine (integral_mono (hχ_int.sub hp_int).norm
        ((integrable_const (2 : ℝ)).indicator hE_meas) h_dom).trans_eq ?_
      rw [integral_indicator_const _ hE_meas, smul_eq_mul, mul_comm]
    have h_nu_bad : ν.real E_bad ≤ 2 * δ := by
      have hU_sub : U p \ K p ⊆ G p \ K p :=
        Set.sdiff_subset_sdiff_left (Set.inter_subset_left.trans Set.inter_subset_left)
      have henn : ν E_bad ≤ ENNReal.ofReal (2 * δ) := by
        calc ν E_bad ≤ ν (p \ K p) + ν (U p \ K p) := measure_union_le _ _
          _ ≤ ν (p \ K p) + ν (G p \ K p) := by gcongr
          _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ := add_le_add (hK_diff p hp).le (hG_diff p).le
          _ = ENNReal.ofReal (2 * δ) := by rw [← ENNReal.ofReal_add hδ_pos.le hδ_pos.le, two_mul]
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henn).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    calc ‖∫ᵛ x : ℝ, χ p x - p.indicator (fun _ : ℝ ↦ (1 : ℂ)) x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖
        ≤ ‖ContinuousLinearMap.mul ℝ ℂ‖ *
            ∫ x : ℝ, ‖χ p x - p.indicator (fun _ : ℝ ↦ (1 : ℂ)) x‖ ∂ν := h1
      _ ≤ 1 * (2 * ν.real E_bad) :=
          mul_le_mul opNorm_mul_real_complex_le_one h2
            (integral_nonneg fun _ ↦ norm_nonneg _) zero_le_one
      _ ≤ 1 * (2 * (2 * δ)) := by gcongr
      _ = 4 * δ := by ring
  have hf_int_eq : ∫ᵛ x : ℝ, f_test x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
      ∑ p ∈ P, w p * ∫ᵛ x : ℝ, χ p x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
    have hint (p : Set ℝ) : μ.Integrable (fun x : ℝ ↦ w p * χ p x) :=
      (integrable_c0 μ (χ p)).smul (w p)
    have hfun (x : ℝ) : f_test x = ∑ p ∈ P, w p * χ p x := by simp [f_test]
    simp_rw [hfun]
    rw [VectorMeasure.integral_finsetSum P (fun p _ ↦ hint p)]
    exact Finset.sum_congr rfl fun p _ ↦ VectorMeasure.integral_const_mul _ _ _
  have hsum_norm : ∑ p ∈ P, ‖μ p‖ = ‖∑ p ∈ P, w p * μ p‖ := by
    simp_rw [hw_mul, ← Complex.ofReal_sum]
    rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  have h_split : ∑ p ∈ P, w p * μ p =
      (∫ᵛ x : ℝ, f_test x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) -
        ∑ p ∈ P, w p * (∫ᵛ x : ℝ, χ p x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] - μ p) := by
    rw [hf_int_eq, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_norm, h_split]
  calc ‖(∫ᵛ x : ℝ, f_test x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) -
          ∑ p ∈ P, w p * (∫ᵛ x : ℝ, χ p x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] - μ p)‖
      ≤ C + ∑ p ∈ P, ‖w p * (∫ᵛ x : ℝ, χ p x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] - μ p)‖ :=
        (norm_sub_le _ _).trans (add_le_add hΛ_bound (norm_sum_le _ _))
    _ ≤ C + ∑ p ∈ P, (4 * δ) := by
        gcongr with p hp
        rw [norm_mul]
        exact (mul_le_mul (hw_norm p) (hp_err hp) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = C + (P.card : ℝ) * (4 * δ) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = C + ε / 2 := by
        dsimp only [δ]; have := hcard_pos.ne'; field_simp; ring
    _ ≤ C + ε := by linarith

/-- **Complex Riesz–Markov–Kakutani representation theorem on `C₀(ℝ, ℂ)`**:
Every continuous `ℂ`-linear functional `Λ : StrongDual ℂ C₀(ℝ, ℂ)` with `‖Λ‖ ≤ C` is represented
by integration against a complex Borel measure `μ : ComplexMeasure ℝ` satisfying
`μ.variation.real Set.univ ≤ C`. -/
theorem exists_of_c0_strongDual (Λ : StrongDual ℂ C₀(ℝ, ℂ)) {C : ℝ} (hΛ : ‖Λ‖ ≤ C) :
    ∃ μ : ComplexMeasure ℝ,
      μ.variation.real Set.univ ≤ C ∧
      ∀ f : C₀(ℝ, ℂ), ∫ᵛ x : ℝ, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] = Λ f := by
  rcases exists_complexMeasure_c0_rep Λ hΛ with ⟨μ, hrep⟩
  exact ⟨μ, variation_real_univ_le_of_c0_rep μ Λ hΛ hrep, hrep⟩

/-- Existence and uniqueness in the complex Riesz–Markov–Kakutani representation theorem on
`C₀(ℝ, ℂ)`. -/
theorem existsUnique_of_c0_strongDual (Λ : StrongDual ℂ C₀(ℝ, ℂ)) {C : ℝ} (hΛ : ‖Λ‖ ≤ C) :
    ∃! μ : ComplexMeasure ℝ,
      μ.variation.real Set.univ ≤ C ∧
      ∀ f : C₀(ℝ, ℂ), ∫ᵛ x : ℝ, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] = Λ f := by
  rcases exists_of_c0_strongDual Λ hΛ with ⟨μ, hvar, hrep⟩
  exact ⟨μ, ⟨hvar, hrep⟩, fun ν ⟨_, hν⟩ ↦ ext_of_integral_c0_eq fun f ↦ (hν f).trans (hrep f).symm⟩

/-- Isometric identity: the operator norm of `c0StrongDual μ` on `C₀(ℝ, ℂ)` equals the total
variation `μ.variation.real Set.univ`. -/
@[simp]
theorem norm_c0StrongDual (μ : ComplexMeasure ℝ) :
    ‖c0StrongDual μ‖ = μ.variation.real Set.univ := by
  refine le_antisymm (norm_c0StrongDual_le μ) ?_
  rcases exists_of_c0_strongDual (c0StrongDual μ) le_rfl with ⟨ν, hν_var, hν_rep⟩
  have hν_eq : ν = μ := ext_of_integral_c0_eq hν_rep
  exact hν_eq ▸ hν_var

/-- Isometric bijective form of the complex Riesz–Markov–Kakutani theorem on `C₀(ℝ, ℂ)`: every
`Λ : StrongDual ℂ C₀(ℝ, ℂ)` is represented by a unique `μ : ComplexMeasure ℝ`, and its total
variation equals `‖Λ‖`. -/
theorem existsUnique_c0StrongDual_eq (Λ : StrongDual ℂ C₀(ℝ, ℂ)) :
    ∃! μ : ComplexMeasure ℝ, c0StrongDual μ = Λ ∧ μ.variation.real Set.univ = ‖Λ‖ := by
  rcases exists_of_c0_strongDual Λ le_rfl with ⟨μ, _, hrep⟩
  have hdual : c0StrongDual μ = Λ := ContinuousLinearMap.ext hrep
  refine ⟨μ, ⟨hdual, by rw [← norm_c0StrongDual, hdual]⟩, fun ν ⟨hν, _⟩ ↦ ?_⟩
  exact c0StrongDual_injective (hν.trans hdual.symm)

/-- Sequential weak-`*` compactness and measure representation on `C₀(ℝ, ℂ)`: every sequence
`Λ_seq : ℕ → StrongDual ℂ C₀(ℝ, ℂ)` uniformly bounded in norm by `C` admits a strictly monotone
subsequence converging pointwise on `C₀(ℝ, ℂ)` to integration against a complex Borel measure
`μ : ComplexMeasure ℝ` with `μ.variation.real Set.univ ≤ C`. -/
theorem exists_subseq_tendsto_of_c0_strongDual_norm_le {C : ℝ}
    (Λ_seq : ℕ → StrongDual ℂ C₀(ℝ, ℂ)) (hΛ : ∀ n, ‖Λ_seq n‖ ≤ C) :
    ∃ (μ : ComplexMeasure ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ μ.variation.real Set.univ ≤ C ∧
      ∀ f : C₀(ℝ, ℂ),
        Tendsto (fun m ↦ Λ_seq (φ m) f) atTop
          (𝓝 (∫ᵛ x : ℝ, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ])) := by
  rcases exists_weakStar_tendsto_subseq Λ_seq hΛ with ⟨Λ, φ, hφ, hΛ_norm, htend⟩
  rcases exists_of_c0_strongDual Λ hΛ_norm with ⟨μ, hvar, hrep⟩
  exact ⟨μ, φ, hφ, hvar, fun f ↦ by rw [hrep f]; exact htend f⟩

/-- Helly–Banach–Alaoglu sequential weak-`*` compactness for `ComplexMeasure ℝ`: every sequence of
complex Borel measures on `ℝ` with total variations uniformly bounded by `C` admits a subsequence
converging weak-`*` against every `f : C₀(ℝ, ℂ)` to a complex Borel measure of total variation at
most `C`. -/
theorem exists_subseq_weakStar_tendsto {C : ℝ} (μ_seq : ℕ → ComplexMeasure ℝ)
    (hvar : ∀ n, (μ_seq n).variation.real Set.univ ≤ C) :
    ∃ (μ : ComplexMeasure ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ μ.variation.real Set.univ ≤ C ∧
      ∀ f : C₀(ℝ, ℂ),
        Tendsto
          (fun m ↦ ∫ᵛ x : ℝ, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ_seq (φ m)])
          atTop (𝓝 (∫ᵛ x : ℝ, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ])) :=
  exists_subseq_tendsto_of_c0_strongDual_norm_le (fun n ↦ c0StrongDual (μ_seq n)) fun n ↦
    (norm_c0StrongDual_le (μ_seq n)).trans (hvar n)

/-! ### 3. Dirac Evaluation, Total Variation, and Sharpness Witnesses -/

/-- The Fourier–Stieltjes integral of the weighted Dirac point mass `VectorMeasure.dirac a w` is
the pure phase character `t ↦ w * exp (I * t * a)`. -/
theorem fourierStieltjesIntegral_dirac (a : ℝ) (w : ℂ) (t : ℝ) :
    fourierStieltjesIntegral (VectorMeasure.dirac a w) t =
      w * Complex.exp (Complex.I * (t : ℂ) * (a : ℂ)) := by
  rw [fourierStieltjesIntegral_def, VectorMeasure.integral_dirac]; simp [mul_comm]

/-- The total variation of the weighted Dirac complex measure `VectorMeasure.dirac a w` on `ℝ`
equals `‖w‖`. -/
theorem variation_dirac_real_univ (a : ℝ) (w : ℂ) :
    (VectorMeasure.dirac a w : ComplexMeasure ℝ).variation.real Set.univ = ‖w‖ := by
  rw [VectorMeasure.variation_dirac]; simp [measureReal_def]

/-- Pairing a weighted Dirac complex measure `VectorMeasure.dirac a w` with `f : C₀(ℝ, ℂ)`
evaluates `w * f a`. -/
@[grind =]
theorem c0StrongDual_dirac_apply (a : ℝ) (w : ℂ) (f : C₀(ℝ, ℂ)) :
    c0StrongDual (VectorMeasure.dirac a w) f = w * f a := by
  rw [c0StrongDual_apply, VectorMeasure.integral_dirac]; simp [mul_comm]

/-- Sharpness witness: the `C₀(ℝ, ℂ)`-dual norm of `VectorMeasure.dirac a w` equals `‖w‖`. -/
theorem norm_c0StrongDual_dirac (a : ℝ) (w : ℂ) :
    ‖c0StrongDual (VectorMeasure.dirac a w)‖ = ‖w‖ := by
  rw [norm_c0StrongDual, variation_dirac_real_univ]

end MeasureTheory.ComplexMeasure
