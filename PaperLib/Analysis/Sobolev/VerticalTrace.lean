module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.SmoothCutoff
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Codimension-2 Vertical Trace Inequality on `H²(ℝ³)`

This module establishes the codimension-2 vertical trace inequality for functions in `H²(ℝ³)`:
for every horizontal point `x_h ∈ ℝ²` and every `u ∈ H²(ℝ³)`, the vertical derivative `∂_z u`
restricts to an `L²(ℝ)` function along the vertical line `{x_h} × ℝ` with the sharp bound
$$
  \int_{\mathbb{R}} |\partial_z u(x_h, z)|^2 \, dz
  \le \frac{1}{4 \pi} \int_{\mathbb{R}^3} |\Delta u(x)|^2 \, dx
  = \frac{1}{4 \pi} \int_{\mathbb{R}^3} |\nabla^2 u(x)|_F^2 \, dx.
$$

The proof uses the exact 2D radial integral
`∫ ξ : EuclideanSpace ℝ (Fin 2), k ^ 2 / (‖ξ‖ ^ 2 + k ^ 2) ^ 2 = π` for `k ≠ 0`,
horizontal-vertical Fourier splitting with 1D and 3D Plancherel theorems and Cauchy–Schwarz for
Schwartz functions, smooth cutoff and mollification with Fatou's lemma for classical
`C² ∩ H²(ℝ³)` functions, and continuous linear extension from dense test functions to the
bundled Sobolev space `TauCeti.Wkp volume ⊤ 2 2`.

## Main declarations

* `TauCeti.vertPoint`: the embedding `(x_h, z) ↦ (x_h 0, x_h 1, z)` of `ℝ² × ℝ` into `ℝ³`.
* `TauCeti.vertDeriv`: the vertical partial derivative `∂_z u(x) = D u(x)(e₂)`.
* `TauCeti.hessianFrobSq`: the pointwise squared Frobenius norm `∑ i, ∑ j, (∂_i ∂_j u(x))²`
  of the Cartesian Hessian on `ℝ³`.
* `TauCeti.integral_sq_div_norm_sq_add_sq_sq_finTwo`: the exact 2D radial integral
  `∫ ξ : EuclideanSpace ℝ (Fin 2), k ^ 2 / (‖ξ‖ ^ 2 + k ^ 2) ^ 2 = π` for `k ≠ 0`.
* `TauCeti.integral_norm_vertDeriv_sq_le_schwartz_complex`,
  `TauCeti.integral_vertDeriv_sq_le_laplacian_schwartz`,
  `TauCeti.integral_vertDeriv_sq_le_hessianFrobSq_schwartz`: the sharp vertical trace inequality
  with constant `1 / (4 * π)` for complex and real Schwartz functions on `ℝ³`.
* `TauCeti.integrable_vertDeriv_sq_of_contDiff_two`,
  `TauCeti.integral_vertDeriv_sq_le_laplacian_of_contDiff_two`,
  `TauCeti.integral_vertDeriv_sq_le_hessianFrobSq_of_contDiff_two`,
  `TauCeti.iSup_integral_vertDeriv_sq_le_hessianFrobSq_of_contDiff_two`: the sharp vertical
  trace inequality and uniform supremum bound for classical `C² ∩ H²(ℝ³)` functions.
* `TauCeti.Wkp.weakLaplacianL`, `TauCeti.Wkp.verticalDerivTraceL`: the weak Laplacian and
  bounded linear vertical-derivative trace operator
  `Wkp volume ⊤ 2 2 →L[ℝ] Lp ℝ 2 volume`, together with its test-function characterization and
  sharp `L²` norm bounds.
* `TauCeti.lintegral_vertDeriv_sq_affine_eq_top` and
  `TauCeti.exists_schwartz_vertDeriv_trace_pos`: sharpness for the affine function `u(x) = x₂`
  and strict positivity for a 3D Gaussian.
-/

@[expose] public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal FourierTransform InnerProductSpace
  Laplacian LineDeriv Real RealInnerProductSpace SchwartzMap Topology

/-! ### Basic geometric and differential definitions on `ℝ³` -/

section Definitions

/-- Embed a horizontal point `x_h ∈ ℝ²` and a vertical coordinate `z ∈ ℝ` into `ℝ³` as
`(x_h 0, x_h 1, z)`. -/
def vertPoint (x_h : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x_h 0, x_h 1, z]

/-- Definitional unfolding of `TauCeti.vertPoint`. -/
theorem vertPoint_def (x_h : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    vertPoint x_h z = WithLp.toLp 2 ![x_h 0, x_h 1, z] := rfl

@[simp, grind =]
theorem vertPoint_apply_zero (x_h : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    vertPoint x_h z 0 = x_h 0 := rfl

@[simp, grind =]
theorem vertPoint_apply_one (x_h : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    vertPoint x_h z 1 = x_h 1 := rfl

@[simp, grind =]
theorem vertPoint_apply_two (x_h : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    vertPoint x_h z 2 = z := rfl

/-- The vertical partial derivative `∂_z u(x) = D u(x)(e₂)` of a function on `ℝ³`. -/
def vertDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : EuclideanSpace ℝ (Fin 3) → F) (x : EuclideanSpace ℝ (Fin 3)) : F :=
  fderiv ℝ u x (EuclideanSpace.single 2 1)

/-- Definitional unfolding of `TauCeti.vertDeriv`. -/
theorem vertDeriv_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : EuclideanSpace ℝ (Fin 3) → F) :
    vertDeriv u = fun x ↦ fderiv ℝ u x (EuclideanSpace.single 2 1) := rfl

@[simp, grind =]
theorem vertDeriv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : EuclideanSpace ℝ (Fin 3) → F) (x : EuclideanSpace ℝ (Fin 3)) :
    vertDeriv u x = fderiv ℝ u x (EuclideanSpace.single 2 1) := rfl

/-- The pointwise squared Frobenius norm `∑ i, ∑ j, (D² u(x)(e_i, e_j))²` of the Cartesian
Hessian of a real-valued function on `ℝ³`. -/
def hessianFrobSq (u : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) ^ 2

/-- Definitional unfolding of `TauCeti.hessianFrobSq`. -/
theorem hessianFrobSq_def (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    hessianFrobSq u = fun x ↦
      ∑ i : Fin 3, ∑ j : Fin 3,
        (iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) ^ 2 :=
  rfl

@[simp, grind =]
theorem hessianFrobSq_apply (u : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hessianFrobSq u x =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) ^ 2 :=
  rfl

theorem hessianFrobSq_nonneg (u : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ hessianFrobSq u x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end Definitions

/-! ### Exact 2D radial integral and horizontal-vertical splitting -/

section RadialAndSplitting

/-- The linear isometry equivalence identifying `ℝ² × ℝ` (with the `ℓ²` product norm) and `ℝ³`. -/
private def vertSplitLIE :
    WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := vertPoint (WithLp.ofLp p).1 (WithLp.ofLp p).2
  invFun x := WithLp.toLp 2 (WithLp.toLp 2 ![x 0, x 1], x 2)
  map_add' p q := by ext i; fin_cases i <;> simp [vertPoint]
  map_smul' c p := by ext i; fin_cases i <;> simp [vertPoint]
  left_inv p := by
    rcases p with ⟨⟨x_h, z⟩⟩
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · ext i; fin_cases i <;> rfl
    · rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  norm_map' p := by
    rcases p with ⟨⟨x_h, z⟩⟩
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_three, Fin.sum_univ_two, vertPoint, add_assoc]

private theorem continuous_vertPoint_uncurry :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ vertPoint p.1 p.2) :=
  vertSplitLIE.continuous.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).symm.continuous

private theorem norm_sq_vertPoint (x_h : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    ‖vertPoint x_h z‖ ^ 2 = ‖x_h‖ ^ 2 + z ^ 2 := by
  have h := congrArg (· ^ 2) (vertSplitLIE.norm_map (WithLp.toLp 2 (x_h, z)))
  simpa [vertSplitLIE, WithLp.prod_norm_sq_eq_of_L2] using h

private theorem inner_vertPoint (x_h ξ : EuclideanSpace ℝ (Fin 2)) (z k : ℝ) :
    ⟪vertPoint x_h z, vertPoint ξ k⟫ = ⟪x_h, ξ⟫ + z * k := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_three, Fin.sum_univ_two, vertPoint_apply_zero, vertPoint_apply_one,
    vertPoint_apply_two, mul_comm, add_assoc]

private theorem inner_vertPoint_single_two (ξ : EuclideanSpace ℝ (Fin 2)) (k : ℝ) :
    ⟪vertPoint ξ k, EuclideanSpace.single 2 1⟫ = k := by
  simp [EuclideanSpace.inner_single_right]

private def vertSplitMeasurableEquiv :
    (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)).trans
    vertSplitLIE.toHomeomorph.toMeasurableEquiv

private theorem vertSplitMeasurableEquiv_apply (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    vertSplitMeasurableEquiv p = vertPoint p.1 p.2 := rfl

private theorem measurePreserving_vertSplitMeasurableEquiv :
    MeasurePreserving vertSplitMeasurableEquiv volume volume :=
  vertSplitLIE.measurePreserving.comp (WithLp.volume_preserving_toLp _ _)

private def finTwoProdLIE :
    WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![(WithLp.ofLp p).1, (WithLp.ofLp p).2]
  invFun x := WithLp.toLp 2 (x 0, x 1)
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  left_inv p := by rcases p with ⟨⟨a, b⟩⟩; rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  norm_map' p := by
    rcases p with ⟨⟨a, b⟩⟩
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_two]

/-- The exact 2D radial integral `∫ ξ : ℝ², k² / (‖ξ‖² + k²)² dξ = π` for every `k ≠ 0`. -/
theorem integral_sq_div_norm_sq_add_sq_sq_finTwo {k : ℝ} (hk : k ≠ 0) :
    (∫ ξ : EuclideanSpace ℝ (Fin 2), k ^ 2 / (‖ξ‖ ^ 2 + k ^ 2) ^ 2) = π := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  let e : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (MeasurableEquiv.toLp 2 (ℝ × ℝ)).trans finTwoProdLIE.toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e volume volume :=
    finTwoProdLIE.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ ℝ)
  have hnorm (p : ℝ × ℝ) : ‖e p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    change ‖finTwoProdLIE (WithLp.toLp 2 p)‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2
    rw [finTwoProdLIE.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  rw [← he.integral_comp e.measurableEmbedding]
  simp_rw [hnorm]
  rw [← integral_comp_polarCoord_symm]
  have hpolar :
      (∫ p in polarCoord.target,
        p.1 • (k ^ 2 / ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 + k ^ 2) ^ 2)) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, p.1 * (k ^ 2 / (p.1 ^ 2 + k ^ 2) ^ 2) := by
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p _ ↦ ?_
    have htrig : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      have hsc := Real.cos_sq_add_sin_sq p.2
      calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
          = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 := by rw [hsc, mul_one]
    simp only [polarCoord_symm_apply, smul_eq_mul, htrig]
  have hang : (∫ _ in Ioo (-π) π, (1 : ℝ)) = 2 * π := by
    simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
      sub_neg_eq_add, ← two_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * π)]
  have hrad : (∫ r in Ioi (0 : ℝ), r * (k ^ 2 / (r ^ 2 + k ^ 2) ^ 2)) = 1 / 2 := by
    let F : ℝ → ℝ := fun r ↦ -k ^ 2 / (2 * (r ^ 2 + k ^ 2))
    have hderiv : ∀ r ∈ Ici (0 : ℝ),
        HasDerivAt F (r * (k ^ 2 / (r ^ 2 + k ^ 2) ^ 2)) r := by
      intro r _
      have hden : 2 * (r ^ 2 + k ^ 2) ≠ 0 := by positivity
      have h1 : HasDerivAt (fun x : ℝ ↦ 2 * (x ^ 2 + k ^ 2)) (2 * (2 * r)) r := by
        simpa using ((hasDerivAt_pow 2 r).add_const (k ^ 2)).const_mul 2
      have h2 := (hasDerivAt_const r (-k ^ 2)).div h1 hden
      convert h2 using 1
      field_simp
      ring
    have htend : Tendsto F atTop (𝓝 0) := by
      have hden : Tendsto (fun r : ℝ ↦ 2 * (r ^ 2 + k ^ 2)) atTop atTop :=
        (Tendsto.atTop_add (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
          tendsto_const_nhds).const_mul_atTop two_pos
      simpa [F] using tendsto_const_nhds.div_atTop hden
    have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
      (fun r hr ↦ mul_nonneg (le_of_lt hr) (div_nonneg hk2.le (sq_nonneg _))) htend
    rw [hint]
    simp only [F, zero_pow two_ne_zero, zero_add, zero_sub, neg_div, neg_neg]
    field_simp
  have hsplit :
      (∫ r in Ioi (0 : ℝ), r * (k ^ 2 / (r ^ 2 + k ^ 2) ^ 2)) * (∫ _ in Ioo (-π) π, (1 : ℝ)) =
        ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, p.1 * (k ^ 2 / (p.1 ^ 2 + k ^ 2) ^ 2) := by
    have h1 := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (f := fun r : ℝ ↦ r * (k ^ 2 / (r ^ 2 + k ^ 2) ^ 2))
      (g := fun _ : ℝ ↦ (1 : ℝ)) (Ioi (0 : ℝ)) (Ioo (-π) π)
    simpa [Measure.volume_eq_prod, mul_one] using h1.symm
  rw [hpolar, ← hsplit, hrad, hang]
  ring

/-- The 2D radial weight `ξ ↦ k² / (‖ξ‖² + k²)²` is integrable on `ℝ²` for every `k : ℝ`. -/
theorem integrable_sq_div_norm_sq_add_sq_sq_finTwo (k : ℝ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ k ^ 2 / (‖ξ‖ ^ 2 + k ^ 2) ^ 2) := by
  by_cases hk : k = 0
  · subst hk; simp
  · refine Integrable.of_integral_ne_zero ?_
    rw [integral_sq_div_norm_sq_add_sq_sq_finTwo hk]
    exact Real.pi_ne_zero

end RadialAndSplitting

/-! ### Sharp vertical trace inequality for Schwartz functions -/

section SchwartzTrace

private theorem schwartz_norm_toLp_two_sq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).HasTemperateGrowth] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : 𝓢(E, F)) :
    ‖g.toLp 2 (volume : Measure E)‖ ^ 2 = ∫ x : E, ‖g x‖ ^ 2 := by
  rw [SchwartzMap.norm_toLp' two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat,
    ← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
  norm_num

private theorem sq_integral_mul_le_mul_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    (∫ x, a x * b x ∂μ) ^ 2 ≤ (∫ x, a x ^ 2 ∂μ) * (∫ x, b x ^ 2 ∂μ) := by
  have ha2 : Integrable (fun x ↦ a x ^ 2) μ :=
    (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).1 ha
  have hb2 : Integrable (fun x ↦ b x ^ 2) μ :=
    (memLp_two_iff_integrable_sq hb.aestronglyMeasurable).1 hb
  have hab : Integrable (fun x ↦ a x * b x) μ := ha.integrable_mul hb
  set A : ℝ := ∫ x, a x ^ 2 ∂μ
  set B : ℝ := ∫ x, b x ^ 2 ∂μ
  set C : ℝ := ∫ x, a x * b x ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    have hnn : 0 ≤ ∫ x, (t * a x - b x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (t * a x - b x) ^ 2) =
        fun x ↦ (t ^ 2 * a x ^ 2 - 2 * t * (a x * b x)) + b x ^ 2 := by ext x; ring
    rw [hexp,
      integral_add (f := fun x ↦ t ^ 2 * a x ^ 2 - 2 * t * (a x * b x)) (g := fun x ↦ b x ^ 2)
        ((ha2.const_mul (t ^ 2)).sub (hab.const_mul (2 * t))) hb2,
      integral_sub (f := fun x ↦ t ^ 2 * a x ^ 2) (g := fun x ↦ 2 * t * (a x * b x))
        (ha2.const_mul (t ^ 2)) (hab.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  rcases hA.eq_or_lt with hA0 | hApos
  · have hC0 : C = 0 := by
      by_contra hC
      have h1 := hquad ((B + 1) / (2 * C))
      rw [← hA0, mul_zero, zero_sub] at h1
      have h2 : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp
      linarith
    rw [hC0, zero_pow two_ne_zero]; positivity
  · have h1 := hquad (C / A)
    have h2 : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by
      field_simp [hApos.ne']; ring
    rw [h2] at h1
    exact (div_le_iff₀ hApos).1 (by linarith) |>.trans_eq (mul_comm B A)

private lemma norm_vertFourierSlice_sq_le
    (u : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) (x_h : EuclideanSpace ℝ (Fin 2)) (k : ℝ)
    (hk_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖𝓕 (Δ u) (vertPoint ξ k)‖ ^ 2)
      volume) :
    ‖∫ ξ : EuclideanSpace ℝ (Fin 2),
        𝐞 ⟪x_h, ξ⟫ • 𝓕 (∂_{EuclideanSpace.single (2 : Fin 3) (1 : ℝ)} u) (vertPoint ξ k)‖ ^ 2 ≤
      (1 / (4 * π)) * ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖𝓕 (Δ u) (vertPoint ξ k)‖ ^ 2 := by
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let v : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := ∂_{e₂} u
  by_cases hk0 : k = 0
  · subst hk0
    have hFv0 (ξ : EuclideanSpace ℝ (Fin 2)) : 𝓕 v (vertPoint ξ 0) = 0 := by
      simp [v, e₂, SchwartzMap.fourier_lineDerivOp_apply, inner_vertPoint_single_two]
    simp only [show ∂_{EuclideanSpace.single (2 : Fin 3) (1 : ℝ)} u = v from rfl, hFv0,
      smul_zero, integral_zero, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  · have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk0
    let a : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦ |k| / ((2 * π) * (‖ξ‖ ^ 2 + k ^ 2))
    let b : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦ ‖𝓕 (Δ u) (vertPoint ξ k)‖
    have ha_sq (ξ : EuclideanSpace ℝ (Fin 2)) :
        a ξ ^ 2 = (1 / (4 * π ^ 2)) * (k ^ 2 / (‖ξ‖ ^ 2 + k ^ 2) ^ 2) := by
      have hpi : π ≠ 0 := Real.pi_ne_zero
      have hden : ‖ξ‖ ^ 2 + k ^ 2 ≠ 0 := by positivity
      simp only [a, div_pow, sq_abs, mul_pow]; field_simp; ring
    have ha_mem : MemLp a 2 volume := by
      refine (memLp_two_iff_integrable_sq ?_).2 ?_
      · exact (continuous_const.div
          (continuous_const.mul ((continuous_norm.pow 2).add continuous_const))
          fun ξ ↦ (mul_pos (by positivity : 0 < 2 * π)
            (add_pos_of_nonneg_of_pos (sq_nonneg _) hk2)).ne').aestronglyMeasurable
      · simp_rw [ha_sq]
        exact (integrable_sq_div_norm_sq_add_sq_sq_finTwo k).const_mul _
    have hb_mem : MemLp b 2 volume :=
      (memLp_two_iff_integrable_sq
        (((𝓕 (Δ u)).continuous.comp (continuous_vertPoint_uncurry.comp
          (continuous_id.prodMk continuous_const))).norm).aestronglyMeasurable).2 hk_int
    have hH_le :
        ‖∫ ξ : EuclideanSpace ℝ (Fin 2), 𝐞 ⟪x_h, ξ⟫ • 𝓕 v (vertPoint ξ k)‖ ≤
          ∫ ξ : EuclideanSpace ℝ (Fin 2), a ξ * b ξ := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [Circle.norm_smul]
      have h1 : ‖𝓕 v (vertPoint ξ k)‖ = (2 * π * |k|) * ‖𝓕 u (vertPoint ξ k)‖ := by
        rw [SchwartzMap.fourier_lineDerivOp_apply, inner_vertPoint_single_two, norm_smul,
          norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
      have h2 : ‖𝓕 (Δ u) (vertPoint ξ k)‖ =
          ((2 * π) ^ 2 * (‖ξ‖ ^ 2 + k ^ 2)) * ‖𝓕 u (vertPoint ξ k)‖ := by
        rw [SchwartzMap.fourier_laplacian_apply, norm_sq_vertPoint, norm_smul, Real.norm_eq_abs,
          abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)]
      rw [h1]; simp only [a, b, h2]
      have hpi : (2 * π) ≠ 0 := by positivity
      have hden : ‖ξ‖ ^ 2 + k ^ 2 ≠ 0 := by positivity
      field_simp
    have ha_int : (∫ ξ : EuclideanSpace ℝ (Fin 2), a ξ ^ 2) = 1 / (4 * π) := by
      simp_rw [ha_sq]
      rw [integral_const_mul, integral_sq_div_norm_sq_add_sq_sq_finTwo hk0]
      field_simp [Real.pi_ne_zero]
    calc ‖∫ ξ : EuclideanSpace ℝ (Fin 2), 𝐞 ⟪x_h, ξ⟫ • 𝓕 v (vertPoint ξ k)‖ ^ 2
        ≤ (∫ ξ : EuclideanSpace ℝ (Fin 2), a ξ * b ξ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hH_le 2
      _ ≤ (∫ ξ : EuclideanSpace ℝ (Fin 2), a ξ ^ 2) *
            (∫ ξ : EuclideanSpace ℝ (Fin 2), b ξ ^ 2) :=
          sq_integral_mul_le_mul_integral_sq ha_mem hb_mem
      _ = (1 / (4 * π)) * ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖𝓕 (Δ u) (vertPoint ξ k)‖ ^ 2 := by
          rw [ha_int]

/-- **Sharp vertical trace inequality for complex Schwartz functions on `ℝ³`**: for every
`u : 𝓢(ℝ³, ℂ)` and every horizontal point `x_h ∈ ℝ²`,
`∫ z : ℝ, ‖∂_z u(x_h, z)‖² dz ≤ (1 / (4 π)) * ∫ x : ℝ³, ‖Δ u(x)‖² dx`. -/
theorem integral_norm_vertDeriv_sq_le_schwartz_complex
    (u : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) (x_h : EuclideanSpace ℝ (Fin 2)) :
    (∫ z : ℝ, ‖vertDeriv u (vertPoint x_h z)‖ ^ 2) ≤
      (1 / (4 * π)) * ∫ x : EuclideanSpace ℝ (Fin 3), ‖Δ u x‖ ^ 2 := by
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let v : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := ∂_{e₂} u
  have hv_apply (x : EuclideanSpace ℝ (Fin 3)) : v x = vertDeriv u x := by
    simp [v, e₂, SchwartzMap.lineDerivOp_apply_eq_fderiv, vertDeriv_apply]
  let H : ℝ → ℂ := fun k ↦
    ∫ ξ : EuclideanSpace ℝ (Fin 2), 𝐞 ⟪x_h, ξ⟫ • 𝓕 v (vertPoint ξ k)
  have hFv_split :
      Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ 𝓕 v (vertPoint p.1 p.2)) volume :=
    (measurePreserving_vertSplitMeasurableEquiv.integrable_comp_emb
      vertSplitMeasurableEquiv.measurableEmbedding).2 (𝓕 v).integrable
  have hv_fourier (z : ℝ) : v (vertPoint x_h z) = 𝓕 H (-z) := by
    have hinv : v (vertPoint x_h z) =
        𝓕⁻ ((𝓕 v : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) : EuclideanSpace ℝ (Fin 3) → ℂ)
          (vertPoint x_h z) := by
      rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
    rw [hinv, Real.fourierInv_eq,
      ← measurePreserving_vertSplitMeasurableEquiv.integral_comp
        vertSplitMeasurableEquiv.measurableEmbedding]
    have hint_z :
        Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          𝐞 ⟪vertPoint p.1 p.2, vertPoint x_h z⟫ • 𝓕 v (vertPoint p.1 p.2)) volume := by
      refine hFv_split.norm.mono' ?_ (.of_forall fun p ↦ ?_)
      · exact ((Real.continuous_fourierChar.comp
          (continuous_vertPoint_uncurry.inner continuous_const)).smul
          ((𝓕 v).continuous.comp continuous_vertPoint_uncurry)).aestronglyMeasurable
      · simp [Circle.norm_smul]
    simp only [vertSplitMeasurableEquiv_apply]
    rw [Measure.volume_eq_prod, integral_prod_symm _ hint_z, Real.fourier_eq]
    refine integral_congr_ae (.of_forall fun k ↦ ?_)
    have hchar (ξ : EuclideanSpace ℝ (Fin 2)) :
        𝐞 ⟪vertPoint ξ k, vertPoint x_h z⟫ • 𝓕 v (vertPoint ξ k) =
          (𝐞 (-⟪k, -z⟫) : ℂ) * (𝐞 ⟪x_h, ξ⟫ • 𝓕 v (vertPoint ξ k)) := by
      have hinn : ⟪vertPoint ξ k, vertPoint x_h z⟫ = ⟪x_h, ξ⟫ + z * k := by
        rw [real_inner_comm]
        exact inner_vertPoint x_h ξ z k
      rw [hinn, AddChar.map_add_eq_mul, mul_smul, smul_comm, Circle.smul_def]
      congr 3
      simp [RCLike.inner_apply]
    simp_rw [hchar, integral_const_mul]
    rw [Circle.smul_def, smul_eq_mul]
  have hH_meas : AEStronglyMeasurable H volume := by
    have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        𝐞 ⟪x_h, p.2⟫ • 𝓕 v (vertPoint p.2 p.1)) :=
      (Real.continuous_fourierChar.comp (continuous_const.inner continuous_snd)).smul
        ((𝓕 v).continuous.comp (continuous_vertPoint_uncurry.comp
          (continuous_snd.prodMk continuous_fst)))
    exact hcont.aestronglyMeasurable.integral_prod_right'
  have hH_int : Integrable H volume := by
    refine hFv_split.norm.integral_prod_right.mono' hH_meas (.of_forall fun k ↦ ?_)
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    exact integral_congr_ae (.of_forall fun ξ ↦ by simp [Circle.norm_smul])
  have hFLap_sq_split :
      Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖𝓕 (Δ u) (vertPoint p.1 p.2)‖ ^ 2)
        volume := by
    have h3 : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖𝓕 (Δ u) y‖ ^ 2) volume :=
      ((𝓕 (Δ u)).memLp 2).integrable_norm_pow two_ne_zero
    exact (measurePreserving_vertSplitMeasurableEquiv.integrable_comp_emb
      vertSplitMeasurableEquiv.measurableEmbedding).2 h3
  have hFLap_k_int :
      Integrable (fun k : ℝ ↦ ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖𝓕 (Δ u) (vertPoint ξ k)‖ ^ 2)
        volume := hFLap_sq_split.integral_prod_right
  have hH_sq_ae : ∀ᵐ k : ℝ ∂volume,
      ‖H k‖ ^ 2 ≤
        (1 / (4 * π)) * ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖𝓕 (Δ u) (vertPoint ξ k)‖ ^ 2 := by
    filter_upwards [hFLap_sq_split.prod_left_ae] with k hk_int
    exact norm_vertFourierSlice_sq_le u x_h k hk_int
  have hH_memLp : MemLp H 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hH_meas).2 ?_
    refine (hFLap_k_int.const_mul (1 / (4 * π))).mono' (hH_meas.norm.pow 2) ?_
    filter_upwards [hH_sq_ae] with k hk
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hk
  have hH_sq_int : Integrable (fun k : ℝ ↦ ‖H k‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hH_meas).1 hH_memLp
  have hPlanch1D : (∫ z : ℝ, ‖𝓕 H z‖ ^ 2) = ∫ k : ℝ, ‖H k‖ ^ 2 := by
    have hFH_memLp : MemLp (𝓕 H) 2 volume := hH_int.memLp_fourier_two hH_memLp
    rw [← hFH_memLp.norm_toLp_sq, ← hH_memLp.norm_toLp_sq, Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae hFH_memLp.coeFn_toLp, eLpNorm_congr_ae hH_memLp.coeFn_toLp,
      hH_int.eLpNorm_fourier_two_eq hH_memLp]
  have hPlanch3D :
      (∫ y : EuclideanSpace ℝ (Fin 3), ‖𝓕 (Δ u) y‖ ^ 2) =
        ∫ x : EuclideanSpace ℝ (Fin 3), ‖Δ u x‖ ^ 2 := by
    rw [← schwartz_norm_toLp_two_sq (𝓕 (Δ u)), ← schwartz_norm_toLp_two_sq (Δ u),
      SchwartzMap.norm_fourier_toL2_eq]
  calc (∫ z : ℝ, ‖vertDeriv u (vertPoint x_h z)‖ ^ 2)
      = ∫ z : ℝ, ‖𝓕 H (-z)‖ ^ 2 := integral_congr_ae (.of_forall fun z ↦ by
          dsimp only; rw [← hv_apply, hv_fourier])
    _ = ∫ z : ℝ, ‖𝓕 H z‖ ^ 2 := integral_neg_eq_self (fun z : ℝ ↦ ‖𝓕 H z‖ ^ 2) volume
    _ = ∫ k : ℝ, ‖H k‖ ^ 2 := hPlanch1D
    _ ≤ ∫ k : ℝ, (1 / (4 * π)) *
          ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖𝓕 (Δ u) (vertPoint ξ k)‖ ^ 2 :=
        integral_mono_ae hH_sq_int (hFLap_k_int.const_mul (1 / (4 * π))) hH_sq_ae
    _ = (1 / (4 * π)) *
          ∫ k : ℝ, ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖𝓕 (Δ u) (vertPoint ξ k)‖ ^ 2 :=
        integral_const_mul _ _
    _ = (1 / (4 * π)) *
          ∫ p : EuclideanSpace ℝ (Fin 2) × ℝ, ‖𝓕 (Δ u) (vertPoint p.1 p.2)‖ ^ 2 := by
        rw [Measure.volume_eq_prod, integral_prod_symm _ hFLap_sq_split]
    _ = (1 / (4 * π)) * ∫ y : EuclideanSpace ℝ (Fin 3), ‖𝓕 (Δ u) y‖ ^ 2 := by
        rw [← measurePreserving_vertSplitMeasurableEquiv.integral_comp
          vertSplitMeasurableEquiv.measurableEmbedding]; rfl
    _ = (1 / (4 * π)) * ∫ x : EuclideanSpace ℝ (Fin 3), ‖Δ u x‖ ^ 2 := by rw [hPlanch3D]

/-- Pointwise Laplacian norm of a complexified real Schwartz function equals its real Laplacian. -/
private theorem norm_laplacian_postcomp_ofReal_sq (u : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ))
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖Δ (SchwartzMap.postcompCLM Complex.ofRealCLM u) x‖ ^ 2 =
      (Δ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x) ^ 2 := by
  let uℂ := SchwartzMap.postcompCLM Complex.ofRealCLM u
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [SchwartzMap.laplacian_apply,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (uℂ : EuclideanSpace ℝ (Fin 3) → ℂ) b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (u : EuclideanSpace ℝ (Fin 3) → ℝ) b]
  have hcomp (i : Fin 3) :
      iteratedFDeriv ℝ 2 (uℂ : EuclideanSpace ℝ (Fin 3) → ℂ) x ![b i, b i] =
        ((iteratedFDeriv ℝ 2 (u : EuclideanSpace ℝ (Fin 3) → ℝ) x ![b i, b i] : ℝ) : ℂ) := by
    have hf : (uℂ : EuclideanSpace ℝ (Fin 3) → ℂ) =
        Complex.ofRealCLM ∘ (u : EuclideanSpace ℝ (Fin 3) → ℝ) := rfl
    rw [hf, ContinuousLinearMap.iteratedFDeriv_comp_left Complex.ofRealCLM
      (u.smooth 2).contDiffAt le_rfl]
    rfl
  simp_rw [hcomp]
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Sharp vertical trace inequality for real Schwartz functions on `ℝ³` (Laplacian form)**. -/
theorem integral_vertDeriv_sq_le_laplacian_schwartz
    (u : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (x_h : EuclideanSpace ℝ (Fin 2)) :
    (∫ z : ℝ, (vertDeriv u (vertPoint x_h z)) ^ 2) ≤
      (1 / (4 * π)) *
        ∫ x : EuclideanSpace ℝ (Fin 3), (Δ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x) ^ 2 := by
  let uℂ := SchwartzMap.postcompCLM Complex.ofRealCLM u
  have h1 (x : EuclideanSpace ℝ (Fin 3)) : ‖vertDeriv uℂ x‖ ^ 2 = (vertDeriv u x) ^ 2 := by
    have hf : (uℂ : EuclideanSpace ℝ (Fin 3) → ℂ) =
        Complex.ofRealCLM ∘ (u : EuclideanSpace ℝ (Fin 3) → ℝ) := rfl
    have hd : fderiv ℝ (uℂ : EuclideanSpace ℝ (Fin 3) → ℂ) x =
        Complex.ofRealCLM.comp (fderiv ℝ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x) := by
      rw [hf]
      exact (Complex.ofRealCLM.hasFDerivAt.comp x u.differentiableAt.hasFDerivAt).fderiv
    simp [vertDeriv_apply, hd]
  have hmain := integral_norm_vertDeriv_sq_le_schwartz_complex uℂ x_h
  have h1z : (fun z : ℝ ↦ ‖vertDeriv (uℂ : EuclideanSpace ℝ (Fin 3) → ℂ) (vertPoint x_h z)‖ ^ 2) =
      fun z : ℝ ↦ (vertDeriv u (vertPoint x_h z)) ^ 2 := funext fun z ↦ h1 (vertPoint x_h z)
  have h2x : (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖Δ uℂ x‖ ^ 2) =
      fun x : EuclideanSpace ℝ (Fin 3) ↦ (Δ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x) ^ 2 :=
    funext (norm_laplacian_postcomp_ofReal_sq u)
  rw [h1z, h2x] at hmain
  exact hmain

/-- For a real Schwartz function on `ℝ³`, the `L²` norm of its Laplacian equals the `L²` Frobenius
norm of its Cartesian Hessian. -/
theorem integral_laplacian_sq_eq_hessianFrobSq_schwartz (u : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) :
    (∫ x : EuclideanSpace ℝ (Fin 3), (Δ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x) ^ 2) =
      ∫ x : EuclideanSpace ℝ (Fin 3), hessianFrobSq u x := by
  let uℂ := SchwartzMap.postcompCLM Complex.ofRealCLM u
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hsum := SchwartzMap.sum_sum_norm_toLp_lineDerivOp_lineDerivOp_sq b uℂ
  have hLap : ‖(Δ uℂ).toLp 2‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin 3), (Δ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x) ^ 2 := by
    rw [schwartz_norm_toLp_two_sq]
    exact integral_congr_ae (.of_forall (norm_laplacian_postcomp_ofReal_sq u))
  have hderiv2 (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
      (∂_{b i} (∂_{b j} uℂ)) x =
        Complex.ofRealCLM (iteratedFDeriv ℝ 2 (u : EuclideanSpace ℝ (Fin 3) → ℝ) x
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) := by
    let w : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := ∂_{b j} uℂ
    have hd1 : (w : EuclideanSpace ℝ (Fin 3) → ℂ) =
        Complex.ofRealCLM ∘ fun y ↦ fderiv ℝ (u : EuclideanSpace ℝ (Fin 3) → ℝ) y (b j) := by
      ext y
      change (∂_{b j} uℂ) y = _
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      have hf : (uℂ : EuclideanSpace ℝ (Fin 3) → ℂ) =
          Complex.ofRealCLM ∘ (u : EuclideanSpace ℝ (Fin 3) → ℝ) := rfl
      rw [hf, (Complex.ofRealCLM.hasFDerivAt.comp y u.differentiableAt.hasFDerivAt).fderiv]
      simp
    change (∂_{b i} w) x = _
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hd1]
    have hfu : HasFDerivAt (fun y ↦ fderiv ℝ (u : EuclideanSpace ℝ (Fin 3) → ℝ) y (b j))
        ((fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin 3) → ℝ)) x).flip (b j)) x := by
      have hdiff : DifferentiableAt ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin 3) → ℝ)) x :=
        ((u.smooth 2).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
      simpa [ContinuousLinearMap.flip_apply] using
        hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const (b j) x)
    rw [(Complex.ofRealCLM.hasFDerivAt.comp x hfu).fderiv]
    simp [iteratedFDeriv_two_apply, b, EuclideanSpace.basisFun_apply]
  have hHess (i j : Fin 3) :
      ‖(∂_{b i} (∂_{b j} uℂ)).toLp 2‖ ^ 2 =
        ∫ x : EuclideanSpace ℝ (Fin 3),
          (iteratedFDeriv ℝ 2 (u : EuclideanSpace ℝ (Fin 3) → ℝ) x
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) ^ 2 := by
    rw [schwartz_norm_toLp_two_sq]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hderiv2 i j x]; simp)
  have hint_ij (i j : Fin 3) :
      Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (iteratedFDeriv ℝ 2 (u : EuclideanSpace ℝ (Fin 3) → ℝ) x
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) ^ 2) volume := by
    refine (((∂_{b i} (∂_{b j} uℂ)).memLp 2).integrable_norm_pow two_ne_zero).congr
      (.of_forall fun x ↦ ?_)
    dsimp only
    rw [hderiv2 i j x]
    simp
  rw [← hLap, ← hsum]
  simp_rw [hHess, ← integral_finsetSum _ fun j _ ↦ hint_ij _ j]
  rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
  rfl

/-- **Sharp vertical trace inequality for real Schwartz functions on `ℝ³` (Hessian form)**. -/
theorem integral_vertDeriv_sq_le_hessianFrobSq_schwartz
    (u : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (x_h : EuclideanSpace ℝ (Fin 2)) :
    (∫ z : ℝ, (vertDeriv u (vertPoint x_h z)) ^ 2) ≤
      (1 / (4 * π)) * ∫ x : EuclideanSpace ℝ (Fin 3), hessianFrobSq u x := by
  rw [← integral_laplacian_sq_eq_hessianFrobSq_schwartz]
  exact integral_vertDeriv_sq_le_laplacian_schwartz u x_h

end SchwartzTrace

/-! ### Density extension to classical `C² ∩ H²(ℝ³)` functions -/

section ClassicalH2

private theorem continuous_iteratedFDeriv_two_eval {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ 2 u) (v : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ iteratedFDeriv ℝ 2 u x v) :=
  (continuous_eval_const v).comp (hu.continuous_iteratedFDeriv le_rfl)

private theorem abs_laplacian_le_three_mul_norm_iteratedFDeriv_two
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    |Δ u x| ≤ 3 * ‖iteratedFDeriv ℝ 2 u x‖ := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  calc |∑ i : Fin 3, iteratedFDeriv ℝ 2 u x ![b i, b i]|
      ≤ ∑ i : Fin 3, |iteratedFDeriv ℝ 2 u x ![b i, b i]| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, ‖iteratedFDeriv ℝ 2 u x‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 := (iteratedFDeriv ℝ 2 u x).le_opNorm ![b i, b i]
        have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
        simpa [Real.norm_eq_abs, Fin.prod_univ_two, hbi] using h1
    _ = 3 * ‖iteratedFDeriv ℝ 2 u x‖ := by simp

private theorem memLp_laplacian_of_contDiff_two {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ 2 u) (h2 : MemLp (iteratedFDeriv ℝ 2 u) 2 volume) :
    MemLp (Δ u) 2 volume := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hcont : Continuous (Δ u) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
    exact continuous_finsetSum _ fun i _ ↦ continuous_iteratedFDeriv_two_eval hu ![b i, b i]
  refine (h2.norm.const_smul (3 : ℝ)).mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_laplacian_le_three_mul_norm_iteratedFDeriv_two u x

/-- If `C²` functions `g n` converge to `u` in `D²`-`L²`, then `∫ (Δ (g n))² → ∫ (Δ u)²`. -/
private theorem tendsto_integral_laplacian_sq_of_tendsto_eLpNorm_two
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ 2 u) (hg : ∀ n, ContDiff ℝ 2 (g n))
    (h2u : MemLp (iteratedFDeriv ℝ 2 u) 2 volume)
    (h2g : ∀ n, MemLp (iteratedFDeriv ℝ 2 (g n)) 2 volume)
    (hlim : Tendsto (fun n ↦ eLpNorm (iteratedFDeriv ℝ 2 (g n) - iteratedFDeriv ℝ 2 u) 2 volume)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ (Fin 3), (Δ (g n) x) ^ 2)
      atTop (𝓝 (∫ x : EuclideanSpace ℝ (Fin 3), (Δ u x) ^ 2)) := by
  have hsub : Tendsto (fun n ↦ eLpNorm (Δ (g n) - Δ u) 2 volume) atTop (𝓝 0) := by
    have hle (n : ℕ) : eLpNorm (Δ (g n) - Δ u) 2 volume ≤
        3 * eLpNorm (iteratedFDeriv ℝ 2 (g n) - iteratedFDeriv ℝ 2 u) 2 volume := by
      have hpt (x : EuclideanSpace ℝ (Fin 3)) :
          ‖(Δ (g n) - Δ u) x‖ ≤
            3 * ‖(iteratedFDeriv ℝ 2 (g n) - iteratedFDeriv ℝ 2 u) x‖ := by
        have hsub_d2 : iteratedFDeriv ℝ 2 (g n - u) x =
            iteratedFDeriv ℝ 2 (g n) x - iteratedFDeriv ℝ 2 u x :=
          fun_iteratedFDeriv_sub_apply (hg n).contDiffAt hu.contDiffAt
        have hsub_lap : Δ (g n) x - Δ u x = Δ (g n - u) x := by
          let b := EuclideanSpace.basisFun (Fin 3) ℝ
          simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
            ← Finset.sum_sub_distrib, hsub_d2, sub_apply]
        rw [Pi.sub_apply, hsub_lap, Real.norm_eq_abs]
        exact (abs_laplacian_le_three_mul_norm_iteratedFDeriv_two (g n - u) x).trans_eq
          (by rw [hsub_d2]; rfl)
      have h1 : eLpNorm (Δ (g n) - Δ u) 2 volume ≤
          eLpNorm (fun x ↦ (3 : ℝ) *
            ‖(iteratedFDeriv ℝ 2 (g n) - iteratedFDeriv ℝ 2 u) x‖) 2 volume :=
        eLpNorm_mono_ae ((memLp_laplacian_of_contDiff_two (hg n) (h2g n)).sub
            (memLp_laplacian_of_contDiff_two hu h2u)).aestronglyMeasurable
          (.of_forall fun x ↦ by
            have h3nn : 0 ≤ (3 : ℝ) * ‖(iteratedFDeriv ℝ 2 (g n) - iteratedFDeriv ℝ 2 u) x‖ :=
              mul_nonneg (by norm_num) (norm_nonneg _)
            simpa only [Real.norm_of_nonneg h3nn] using hpt x)
      have h2 : eLpNorm (fun x ↦ (3 : ℝ) *
            ‖(iteratedFDeriv ℝ 2 (g n) - iteratedFDeriv ℝ 2 u) x‖) 2 volume =
          3 * eLpNorm (iteratedFDeriv ℝ 2 (g n) - iteratedFDeriv ℝ 2 u) 2 volume := by
        have hsmul := eLpNorm_const_smul (3 : ℝ)
          (fun x ↦ ‖(iteratedFDeriv ℝ 2 (g n) - iteratedFDeriv ℝ 2 u) x‖) 2 volume
        change eLpNorm ((3 : ℝ) •
            fun x ↦ ‖(iteratedFDeriv ℝ 2 (g n) - iteratedFDeriv ℝ 2 u) x‖) 2 volume = _
        rw [hsmul, eLpNorm_norm _ ((h2g n).sub h2u).aestronglyMeasurable]
        simp [eNorm_eq_nnNorm]
      exact h1.trans_eq h2
    have h3lim : Tendsto (fun n ↦ (3 : ℝ≥0∞) *
        eLpNorm (iteratedFDeriv ℝ 2 (g n) - iteratedFDeriv ℝ 2 u) 2 volume) atTop (𝓝 0) := by
      simpa only [mul_zero] using (ENNReal.Tendsto.const_mul hlim (Or.inr (by norm_num)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3lim
      (fun _ ↦ bot_le) hle
  have ht := tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub
    (memLp_laplacian_of_contDiff_two hu h2u)
    (fun n ↦ memLp_laplacian_of_contDiff_two (hg n) (h2g n)) hsub
  simpa only [Real.norm_eq_abs, sq_abs] using ht

/-- If `C²` functions `g n` converge to `u` in `D²`-`L²`, then
`∫ hessianFrobSq (g n) → ∫ hessianFrobSq u`. -/
private theorem tendsto_integral_hessianFrobSq_of_tendsto_eLpNorm_two
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ 2 u) (hg : ∀ n, ContDiff ℝ 2 (g n))
    (h2u : MemLp (iteratedFDeriv ℝ 2 u) 2 volume)
    (h2g : ∀ n, MemLp (iteratedFDeriv ℝ 2 (g n)) 2 volume)
    (hlim : Tendsto (fun n ↦ eLpNorm (iteratedFDeriv ℝ 2 (g n) - iteratedFDeriv ℝ 2 u) 2 volume)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ (Fin 3), hessianFrobSq (g n) x)
      atTop (𝓝 (∫ x : EuclideanSpace ℝ (Fin 3), hessianFrobSq u x)) := by
  have hmem_eval {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ 2 f)
      (h2f : MemLp (iteratedFDeriv ℝ 2 f) 2 volume) (i j : Fin 3) :
      MemLp (fun x ↦ iteratedFDeriv ℝ 2 f x
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) 2 volume := by
    refine h2f.norm.mono' (continuous_iteratedFDeriv_two_eval hf _).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    simpa [Fin.prod_univ_two] using
      (iteratedFDeriv ℝ 2 f x).le_opNorm ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
  have hentry (i j : Fin 3) :
      Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ (Fin 3),
          (iteratedFDeriv ℝ 2 (g n) x
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) ^ 2)
        atTop (𝓝 (∫ x : EuclideanSpace ℝ (Fin 3),
          (iteratedFDeriv ℝ 2 u x
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) ^ 2)) := by
    let v : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
    have hsub : Tendsto (fun n ↦ eLpNorm
        ((fun x ↦ iteratedFDeriv ℝ 2 (g n) x v) - (fun x ↦ iteratedFDeriv ℝ 2 u x v)) 2 volume)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ ↦ bot_le) fun n ↦ ?_
      refine eLpNorm_mono_ae
        (((hmem_eval (hg n) (h2g n) i j).sub (hmem_eval hu h2u i j)).aestronglyMeasurable)
        (.of_forall fun x ↦ ?_)
      simpa [Pi.sub_apply, v, Fin.prod_univ_two] using
        ((iteratedFDeriv ℝ 2 (g n) x - iteratedFDeriv ℝ 2 u x).le_opNorm v)
    have ht := tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (hmem_eval hu h2u i j)
      (fun n ↦ hmem_eval (hg n) (h2g n) i j) hsub
    simpa only [Real.norm_eq_abs, sq_abs] using ht
  have hint_f {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ 2 f)
      (h2f : MemLp (iteratedFDeriv ℝ 2 f) 2 volume) (i j : Fin 3) :
      Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) ^ 2)
        volume :=
    (memLp_two_iff_integrable_sq (hmem_eval hf h2f i j).aestronglyMeasurable).1
      (hmem_eval hf h2f i j)
  have hsum_lim :
      Tendsto (fun n ↦ ∑ i : Fin 3, ∑ j : Fin 3, ∫ x : EuclideanSpace ℝ (Fin 3),
          (iteratedFDeriv ℝ 2 (g n) x
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) ^ 2)
        atTop (𝓝 (∑ i : Fin 3, ∑ j : Fin 3, ∫ x : EuclideanSpace ℝ (Fin 3),
          (iteratedFDeriv ℝ 2 u x
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) ^ 2)) :=
    tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ hentry i j
  refine (hsum_lim.congr fun n ↦ ?_).trans_eq ?_
  · simp only [hessianFrobSq_apply]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      hint_f (hg n) (h2g n) i j]
    exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦
      hint_f (hg n) (h2g n) i j).symm
  · congr 1
    simp only [hessianFrobSq_apply]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_f hu h2u i j]
    exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint_f hu h2u i j).symm

private lemma iteratedFDeriv_two_normed_convolution_apply
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ 2 u) (hsupp : HasCompactSupport u)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)))
    (v w x : EuclideanSpace ℝ (Fin 3)) :
    iteratedFDeriv ℝ 2
        (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x ![v, w] =
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun y ↦ iteratedFDeriv ℝ 2 u y ![v, w]) x := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ :=
    ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  have hg_smooth : ContDiff ℝ ∞ g :=
    ρ.hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ρ.contDiff_normed hu.continuous.locallyIntegrable
  have h1 := hsupp.fderiv_fderiv_convolution_right_apply (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (f := ρ.normed volume) (μ := volume)
    (ρ.continuous_normed (μ := volume)).locallyIntegrable hu x v w
  have hL : iteratedFDeriv ℝ 2 g x ![v, w] = fderiv ℝ (fun y ↦ fderiv ℝ g y w) x v := by
    have hdiff : DifferentiableAt ℝ (fderiv ℝ g) x :=
      (hg_smooth.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    rw [iteratedFDeriv_two_apply, (hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const w x)).fderiv]
    simp
  have hR : (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z w) y v) =
      fun y ↦ iteratedFDeriv ℝ 2 u y ![v, w] := by
    ext y
    have hdiff : DifferentiableAt ℝ (fderiv ℝ u) y :=
      (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y
    rw [iteratedFDeriv_two_apply, (hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const w y)).fderiv]
    simp
  change iteratedFDeriv ℝ 2 g x ![v, w] = _
  rw [hL, h1, hR]

private lemma tendsto_integral_hessianFrobSq_convolution
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ 2 u) (hsupp : HasCompactSupport u)
    {ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin 3))}
    (hρ : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0)) :
    let g : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun n ↦
      (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
    Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ (Fin 3), hessianFrobSq (g n) x)
      atTop (𝓝 (∫ x : EuclideanSpace ℝ (Fin 3), hessianFrobSq u x)) := by
  intro g
  have hg_smooth (n : ℕ) : ContDiff ℝ ∞ (g n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (ρ n).contDiff_normed hu.continuous.locallyIntegrable
  have hg_supp (n : ℕ) : HasCompactSupport (g n) :=
    (ρ n).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hsupp
  have hgn_d2 (n : ℕ) (v w : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
      iteratedFDeriv ℝ 2 (g n) x ![v, w] =
        ((ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          fun y ↦ iteratedFDeriv ℝ 2 u y ![v, w]) x :=
    iteratedFDeriv_two_normed_convolution_apply hu hsupp (ρ n) v w x
  have hmem_eval {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ 2 f)
      (hsf : HasCompactSupport f) (i j : Fin 3) :
      MemLp (fun y ↦ iteratedFDeriv ℝ 2 f y
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) 2 volume := by
    have h2f : MemLp (iteratedFDeriv ℝ 2 f) 2 volume :=
      (hf.continuous_iteratedFDeriv le_rfl).memLp_of_hasCompactSupport (hsf.iteratedFDeriv 2)
    refine h2f.norm.mono' (continuous_iteratedFDeriv_two_eval hf _).aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
    simpa [Fin.prod_univ_two] using
      (iteratedFDeriv ℝ 2 f y).le_opNorm ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
  have hentry (i j : Fin 3) :
      Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ (Fin 3),
          (iteratedFDeriv ℝ 2 (g n) x
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) ^ 2)
        atTop (𝓝 (∫ x : EuclideanSpace ℝ (Fin 3),
          (iteratedFDeriv ℝ 2 u x
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) ^ 2)) := by
    let f_ij : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun y ↦ iteratedFDeriv ℝ 2 u y ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
    have hf_mem : MemLp f_ij 2 volume := hmem_eval hu hsupp i j
    have hgn_mem (n : ℕ) : MemLp (fun y ↦ iteratedFDeriv ℝ 2 (g n) y
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) 2 volume :=
      hmem_eval ((hg_smooth n).of_le (by norm_num)) (hg_supp n) i j
    have ht := tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub hf_mem hgn_mem
      (by
        simpa only [show ∀ n, (fun y ↦ iteratedFDeriv ℝ 2 (g n) y
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) =
            (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f_ij
            from fun n ↦ funext (hgn_d2 n _ _)] using
          tendsto_eLpNorm_normed_convolution_sub (p := 2) ENNReal.ofNat_ne_top hρ hf_mem)
    simpa only [Real.norm_eq_abs, sq_abs] using ht
  have hint_g (n : ℕ) (i j : Fin 3) :
      Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (iteratedFDeriv ℝ 2 (g n) x
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) ^ 2) volume :=
    (memLp_two_iff_integrable_sq
      (hmem_eval ((hg_smooth n).of_le (by norm_num)) (hg_supp n) i j).aestronglyMeasurable).1
      (hmem_eval ((hg_smooth n).of_le (by norm_num)) (hg_supp n) i j)
  have hint_u (i j : Fin 3) :
      Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (iteratedFDeriv ℝ 2 u x
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) ^ 2) volume :=
    (memLp_two_iff_integrable_sq (hmem_eval hu hsupp i j).aestronglyMeasurable).1
      (hmem_eval hu hsupp i j)
  have hsum_lim :
      Tendsto (fun n ↦ ∑ i : Fin 3, ∑ j : Fin 3, ∫ x : EuclideanSpace ℝ (Fin 3),
          (iteratedFDeriv ℝ 2 (g n) x
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) ^ 2)
        atTop (𝓝 (∑ i : Fin 3, ∑ j : Fin 3, ∫ x : EuclideanSpace ℝ (Fin 3),
          (iteratedFDeriv ℝ 2 u x
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) ^ 2)) :=
    tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ hentry i j
  refine (hsum_lim.congr fun n ↦ ?_).trans_eq ?_
  · simp only [hessianFrobSq_apply]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_g n i j]
    exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint_g n i j).symm
  · congr 1
    simp only [hessianFrobSq_apply]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_u i j]
    exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint_u i j).symm

/-- Compactly supported `C²` version of the vertical trace inequality and Laplacian–Hessian
identity, obtained by mollifying into `C_c^∞ ⊆ 𝓢(ℝ³, ℝ)` and applying Fatou's lemma. -/
private theorem vertical_trace_and_laplacian_eq_of_contDiff_two_hasCompactSupport
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ 2 u) (hsupp : HasCompactSupport u)
    (x_h : EuclideanSpace ℝ (Fin 2)) :
    (∫⁻ z : ℝ, ENNReal.ofReal ((vertDeriv u (vertPoint x_h z)) ^ 2)) ≤
      ENNReal.ofReal ((1 / (4 * π)) * ∫ x : EuclideanSpace ℝ (Fin 3), (Δ u x) ^ 2) ∧
    (∫ x : EuclideanSpace ℝ (Fin 3), (Δ u x) ^ 2) =
      ∫ x : EuclideanSpace ℝ (Fin 3), hessianFrobSq u x := by
  let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := fun n ↦
    ⟨1 / ((n : ℝ) + 1) / 2, 1 / ((n : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  have hρ : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let g : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun n ↦
    (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  have hg_smooth (n : ℕ) : ContDiff ℝ ∞ (g n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (ρ n).contDiff_normed hu.continuous.locallyIntegrable
  have hg_supp (n : ℕ) : HasCompactSupport (g n) :=
    (ρ n).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hsupp
  let s : ℕ → 𝓢(EuclideanSpace ℝ (Fin 3), ℝ) := fun n ↦ (hg_supp n).toSchwartzMap (hg_smooth n)
  have hs_coe (n : ℕ) : (s n : EuclideanSpace ℝ (Fin 3) → ℝ) = g n :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  have hgn_vert (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
      vertDeriv (g n) x =
        ((ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] vertDeriv u) x := by
    rw [vertDeriv_apply, hsupp.fderiv_convolution_right_apply _
      (ρ n).continuous_normed.locallyIntegrable (hu.of_le (by norm_num)) x
      (EuclideanSpace.single 2 1)]
    rfl
  have hgn_d2 (n : ℕ) (v w : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
      iteratedFDeriv ℝ 2 (g n) x ![v, w] =
        ((ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          fun y ↦ iteratedFDeriv ℝ 2 u y ![v, w]) x :=
    iteratedFDeriv_two_normed_convolution_apply hu hsupp (ρ n) v w x
  have hgn_lap (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
      Δ (g n) x = ((ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Δ u) x := by
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (g n) b]
    have hsum_conv :
        ((ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Δ u) x =
          ∑ i : Fin 3, ((ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            fun y ↦ iteratedFDeriv ℝ 2 u y ![b i, b i]) x := by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b, convolution_def]
      simp_rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul, Finset.mul_sum]
      rw [integral_finsetSum]
      · rfl
      · intro i _
        have hce := ((ρ n).hasCompactSupport_normed (μ := volume)).convolutionExists_left
          (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ) ((ρ n).continuous_normed (μ := volume))
          ((continuous_iteratedFDeriv_two_eval hu ![b i, b i]).locallyIntegrable (μ := volume)) x
        simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hce.integrable
    rw [hsum_conv]
    exact Finset.sum_congr rfl fun i _ ↦ hgn_d2 n (b i) (b i) x
  have hlap_mem : MemLp (Δ u) 2 volume :=
    memLp_laplacian_of_contDiff_two hu
      ((hu.continuous_iteratedFDeriv le_rfl).memLp_of_hasCompactSupport (hsupp.iteratedFDeriv 2))
  have hgn_lap_mem (n : ℕ) : MemLp (Δ (g n)) 2 volume :=
    memLp_laplacian_of_contDiff_two ((hg_smooth n).of_le (by norm_num))
      ((((hg_smooth n).of_le (by norm_num)).continuous_iteratedFDeriv
        le_rfl).memLp_of_hasCompactSupport ((hg_supp n).iteratedFDeriv 2))
  have hlap_lim : Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ (Fin 3), (Δ (g n) x) ^ 2)
      atTop (𝓝 (∫ x : EuclideanSpace ℝ (Fin 3), (Δ u x) ^ 2)) := by
    have ht := tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub hlap_mem hgn_lap_mem
      (by
        simpa only [show ∀ n,
            Δ (g n) = (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Δ u
            from fun n ↦ funext (hgn_lap n)] using
          tendsto_eLpNorm_normed_convolution_sub (p := 2) ENNReal.ofNat_ne_top hρ hlap_mem)
    simpa only [Real.norm_eq_abs, sq_abs] using ht
  constructor
  · have hpt (z : ℝ) :
        Tendsto (fun n ↦ ENNReal.ofReal ((vertDeriv (g n) (vertPoint x_h z)) ^ 2))
          atTop (𝓝 (ENNReal.ofReal ((vertDeriv u (vertPoint x_h z)) ^ 2))) := by
      have hcont_v : Continuous (vertDeriv u) :=
        (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
      have hconv_z : Tendsto (fun n ↦ vertDeriv (g n) (vertPoint x_h z))
          atTop (𝓝 (vertDeriv u (vertPoint x_h z))) := by
        simpa only [hgn_vert] using
          ContDiffBump.convolution_tendsto_right_of_continuous hρ hcont_v (vertPoint x_h z)
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hconv_z.pow 2)
    have hfatou :
        (∫⁻ z : ℝ, ENNReal.ofReal ((vertDeriv u (vertPoint x_h z)) ^ 2)) ≤
          atTop.liminf (fun n ↦ ∫⁻ z : ℝ,
            ENNReal.ofReal ((vertDeriv (g n) (vertPoint x_h z)) ^ 2)) := by
      have hmeas (n : ℕ) :
          AEMeasurable (fun z : ℝ ↦ ENNReal.ofReal ((vertDeriv (g n) (vertPoint x_h z)) ^ 2))
            volume :=
        (ENNReal.continuous_ofReal.comp
          ((((hg_smooth n).continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
            (continuous_vertPoint_uncurry.comp (continuous_const.prodMk continuous_id))
            |>.pow 2)).aemeasurable
      calc (∫⁻ z : ℝ, ENNReal.ofReal ((vertDeriv u (vertPoint x_h z)) ^ 2))
          = ∫⁻ z : ℝ, atTop.liminf
              (fun n ↦ ENNReal.ofReal ((vertDeriv (g n) (vertPoint x_h z)) ^ 2)) :=
            lintegral_congr fun z ↦ (hpt z).liminf_eq.symm
        _ ≤ atTop.liminf (fun n ↦ ∫⁻ z : ℝ,
              ENNReal.ofReal ((vertDeriv (g n) (vertPoint x_h z)) ^ 2)) :=
            lintegral_liminf_le' hmeas
    have hbound (n : ℕ) :
        (∫⁻ z : ℝ, ENNReal.ofReal ((vertDeriv (g n) (vertPoint x_h z)) ^ 2)) ≤
          ENNReal.ofReal ((1 / (4 * π)) * ∫ x : EuclideanSpace ℝ (Fin 3), (Δ (g n) x) ^ 2) := by
      have hcont_z : Continuous (fun z : ℝ ↦ (vertDeriv (g n) (vertPoint x_h z)) ^ 2) :=
        ((((hg_smooth n).continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
          (continuous_vertPoint_uncurry.comp (continuous_const.prodMk continuous_id))).pow 2
      have hsupp_z : HasCompactSupport (fun z : ℝ ↦ (vertDeriv (g n) (vertPoint x_h z)) ^ 2) := by
        obtain ⟨R, hR⟩ := (hg_supp n).fderiv (𝕜 := ℝ) |>.isCompact.isBounded.subset_closedBall 0
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R)
          fun z hz ↦ ?_
        have hne : fderiv ℝ (g n) (vertPoint x_h z) ≠ 0 := by
          intro h0; apply hz; simp [vertDeriv_apply, h0]
        have hmem : vertPoint x_h z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R :=
          hR (subset_tsupport _ hne)
        rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
        have hle : |z| ≤ ‖vertPoint x_h z‖ := by
          have := norm_sq_vertPoint x_h z
          nlinarith [sq_abs z, sq_nonneg ‖x_h‖, norm_nonneg (vertPoint x_h z), abs_nonneg z]
        simpa [Real.norm_eq_abs] using hle.trans hmem
      have hint_z : Integrable (fun z : ℝ ↦ (vertDeriv (g n) (vertPoint x_h z)) ^ 2) volume :=
        hcont_z.integrable_of_hasCompactSupport hsupp_z
      rw [← ofReal_integral_eq_lintegral_ofReal hint_z (.of_forall fun _ ↦ sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      simpa only [hs_coe n] using integral_vertDeriv_sq_le_laplacian_schwartz (s n) x_h
    have hrhs_lim :
        Tendsto (fun n ↦ ENNReal.ofReal ((1 / (4 * π)) *
            ∫ x : EuclideanSpace ℝ (Fin 3), (Δ (g n) x) ^ 2))
          atTop (𝓝 (ENNReal.ofReal ((1 / (4 * π)) *
            ∫ x : EuclideanSpace ℝ (Fin 3), (Δ u x) ^ 2))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlap_lim.const_mul _)
    exact hfatou.trans ((liminf_le_liminf (.of_forall hbound)).trans_eq hrhs_lim.liminf_eq)
  · have hhess_lim := tendsto_integral_hessianFrobSq_convolution hu hsupp hρ
    have heq_n (n : ℕ) :
        (∫ x : EuclideanSpace ℝ (Fin 3), (Δ (g n) x) ^ 2) =
          ∫ x : EuclideanSpace ℝ (Fin 3), hessianFrobSq (g n) x := by
      simpa only [hs_coe n] using integral_laplacian_sq_eq_hessianFrobSq_schwartz (s n)
    exact tendsto_nhds_unique hlap_lim (hhess_lim.congr fun n ↦ (heq_n n).symm)

/-- For a `C²` function `u` on `ℝ³` with all derivatives through order `2` in `L²(ℝ³)`, the
`L²` norm of its Laplacian equals the `L²` Frobenius norm of its Cartesian Hessian. -/
theorem integral_laplacian_sq_eq_hessianFrobSq_of_contDiff_two
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ 2 u)
    (hmem : ∀ i ≤ 2, MemLp (iteratedFDeriv ℝ i u) 2 volume) :
    (∫ x : EuclideanSpace ℝ (Fin 3), (Δ u x) ^ 2) =
      ∫ x : EuclideanSpace ℝ (Fin 3), hessianFrobSq u x := by
  obtain ⟨g, hg, hgmem, hlim⟩ := exists_contDiff_hasCompactSupport_approximation
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) ENNReal.ofNat_ne_top hu 2 le_rfl hmem
  have hlap_lim := tendsto_integral_laplacian_sq_of_tendsto_eLpNorm_two hu
    (fun n ↦ (hg n).1) (hmem 2 le_rfl) (fun n ↦ hgmem n 2 le_rfl) (hlim 2 le_rfl)
  have hhess_lim := tendsto_integral_hessianFrobSq_of_tendsto_eLpNorm_two hu
    (fun n ↦ (hg n).1) (hmem 2 le_rfl) (fun n ↦ hgmem n 2 le_rfl) (hlim 2 le_rfl)
  have heq_n (n : ℕ) :
      (∫ x : EuclideanSpace ℝ (Fin 3), (Δ (g n) x) ^ 2) =
        ∫ x : EuclideanSpace ℝ (Fin 3), hessianFrobSq (g n) x :=
    (vertical_trace_and_laplacian_eq_of_contDiff_two_hasCompactSupport (hg n).1 (hg n).2 0).2
  exact tendsto_nhds_unique hlap_lim (hhess_lim.congr fun n ↦ (heq_n n).symm)

private theorem lintegral_vertDeriv_sq_le_laplacian_of_contDiff_two
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ 2 u)
    (hmem : ∀ i ≤ 2, MemLp (iteratedFDeriv ℝ i u) 2 volume)
    (x_h : EuclideanSpace ℝ (Fin 2)) :
    (∫⁻ z : ℝ, ENNReal.ofReal ((vertDeriv u (vertPoint x_h z)) ^ 2)) ≤
      ENNReal.ofReal ((1 / (4 * π)) * ∫ x : EuclideanSpace ℝ (Fin 3), (Δ u x) ^ 2) := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1, 2, one_pos, one_lt_two⟩
  have hbdd (i : ℕ) : ∃ B, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ B :=
    (χ.contDiff.continuous_iteratedFDeriv (mod_cast le_top)).bounded_above_of_compact_support
      (χ.hasCompactSupport.iteratedFDeriv i)
  choose B hB using hbdd
  let g : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun n x ↦ χ (((n : ℝ) + 1)⁻¹ • x) • u x
  have hχ2 : ContDiff ℝ 2 (χ : EuclideanSpace ℝ (Fin 3) → ℝ) := χ.contDiff
  have hg_c2 (n : ℕ) : ContDiff ℝ 2 (g n) :=
    (hχ2.comp (contDiff_const_smul _)).smul hu
  have hg_supp (n : ℕ) : HasCompactSupport (g n) :=
    (χ.hasCompactSupport.comp_smul (by positivity : ((n : ℝ) + 1)⁻¹ ≠ 0)).smul_right
  have hg_2lim : Tendsto (fun n ↦ eLpNorm (iteratedFDeriv ℝ 2 (g n) - iteratedFDeriv ℝ 2 u)
      2 volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_iteratedFDeriv_cutoff_sub ENNReal.ofNat_ne_top
      (tendsto_atTop_mono (fun n : ℕ ↦ by linarith) tendsto_natCast_atTop_atTop)
      hχ2 χ.eventuallyEq_one (fun i _ x ↦ hB i x) hu hmem
  have h2g (n : ℕ) : MemLp (iteratedFDeriv ℝ 2 (g n)) 2 volume :=
    ((hg_c2 n).continuous_iteratedFDeriv le_rfl).memLp_of_hasCompactSupport
      ((hg_supp n).iteratedFDeriv 2)
  have hlap_lim := tendsto_integral_laplacian_sq_of_tendsto_eLpNorm_two hu hg_c2
    (hmem 2 le_rfl) h2g hg_2lim
  have hpt (z : ℝ) :
      ∀ᶠ n in atTop,
        ENNReal.ofReal ((vertDeriv (g n) (vertPoint x_h z)) ^ 2) =
          ENNReal.ofReal ((vertDeriv u (vertPoint x_h z)) ^ 2) := by
    have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • vertPoint x_h z) atTop (𝓝 0) := by
      simpa only [one_div, zero_smul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (vertPoint x_h z)
    filter_upwards [ht.eventually (eventually_eventually_nhds.2 χ.eventuallyEq_one)] with n hn
    have heq : g n =ᶠ[𝓝 (vertPoint x_h z)] u := by
      have hnear := (continuous_const_smul ((n : ℝ) + 1)⁻¹).continuousAt.eventually hn
      filter_upwards [hnear] with y hy
      simp only [g, hy, Pi.one_apply, one_smul]
    simp only [vertDeriv_apply, heq.fderiv_eq]
  have hfatou :
      (∫⁻ z : ℝ, ENNReal.ofReal ((vertDeriv u (vertPoint x_h z)) ^ 2)) ≤
        atTop.liminf (fun n ↦ ∫⁻ z : ℝ,
          ENNReal.ofReal ((vertDeriv (g n) (vertPoint x_h z)) ^ 2)) := by
    have hmeas (n : ℕ) :
        AEMeasurable (fun z : ℝ ↦ ENNReal.ofReal ((vertDeriv (g n) (vertPoint x_h z)) ^ 2))
          volume :=
      (ENNReal.continuous_ofReal.comp
        ((((hg_c2 n).continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
          (continuous_vertPoint_uncurry.comp (continuous_const.prodMk continuous_id))
          |>.pow 2)).aemeasurable
    calc (∫⁻ z : ℝ, ENNReal.ofReal ((vertDeriv u (vertPoint x_h z)) ^ 2))
        = ∫⁻ z : ℝ, atTop.liminf
            (fun n ↦ ENNReal.ofReal ((vertDeriv (g n) (vertPoint x_h z)) ^ 2)) :=
          lintegral_congr fun z ↦
            ((tendsto_congr' (hpt z)).2 tendsto_const_nhds).liminf_eq.symm
      _ ≤ atTop.liminf (fun n ↦ ∫⁻ z : ℝ,
            ENNReal.ofReal ((vertDeriv (g n) (vertPoint x_h z)) ^ 2)) :=
          lintegral_liminf_le' hmeas
  have hbound (n : ℕ) :
      (∫⁻ z : ℝ, ENNReal.ofReal ((vertDeriv (g n) (vertPoint x_h z)) ^ 2)) ≤
        ENNReal.ofReal ((1 / (4 * π)) * ∫ x : EuclideanSpace ℝ (Fin 3), (Δ (g n) x) ^ 2) :=
    (vertical_trace_and_laplacian_eq_of_contDiff_two_hasCompactSupport
      (hg_c2 n) (hg_supp n) x_h).1
  have hrhs_lim :
      Tendsto (fun n ↦ ENNReal.ofReal ((1 / (4 * π)) *
          ∫ x : EuclideanSpace ℝ (Fin 3), (Δ (g n) x) ^ 2))
        atTop (𝓝 (ENNReal.ofReal ((1 / (4 * π)) *
          ∫ x : EuclideanSpace ℝ (Fin 3), (Δ u x) ^ 2))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlap_lim.const_mul _)
  exact hfatou.trans ((liminf_le_liminf (.of_forall hbound)).trans_eq hrhs_lim.liminf_eq)

/-- For every `u ∈ C² ∩ H²(ℝ³)` and every horizontal point `x_h ∈ ℝ²`, the squared vertical
derivative `z ↦ (∂_z u(x_h, z))²` is integrable on `ℝ`. -/
theorem integrable_vertDeriv_sq_of_contDiff_two {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ 2 u) (hmem : ∀ i ≤ 2, MemLp (iteratedFDeriv ℝ i u) 2 volume)
    (x_h : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun z : ℝ ↦ (vertDeriv u (vertPoint x_h z)) ^ 2) volume := by
  have hcont : Continuous (fun z : ℝ ↦ (vertDeriv u (vertPoint x_h z)) ^ 2) :=
    (((hu.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
      (continuous_vertPoint_uncurry.comp (continuous_const.prodMk continuous_id))).pow 2
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hfin : (∫⁻ z : ℝ, ‖(vertDeriv u (vertPoint x_h z)) ^ 2‖ₑ) =
      ∫⁻ z : ℝ, ENNReal.ofReal ((vertDeriv u (vertPoint x_h z)) ^ 2) :=
    lintegral_congr fun z ↦ Real.eNorm_eq_ofReal (sq_nonneg _)
  rw [hfin]
  exact lt_of_le_of_lt (lintegral_vertDeriv_sq_le_laplacian_of_contDiff_two hu hmem x_h)
    ENNReal.ofReal_lt_top

/-- **Sharp vertical trace inequality for `C² ∩ H²(ℝ³)` (Laplacian form)**: for every `u ∈ C²(ℝ³)`
with derivatives through order `2` in `L²(ℝ³)` and every `x_h ∈ ℝ²`,
`∫ z : ℝ, (∂_z u(x_h, z))² dz ≤ (1 / (4 π)) ∫ x : ℝ³, (Δ u(x))² dx`. -/
theorem integral_vertDeriv_sq_le_laplacian_of_contDiff_two {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ 2 u) (hmem : ∀ i ≤ 2, MemLp (iteratedFDeriv ℝ i u) 2 volume)
    (x_h : EuclideanSpace ℝ (Fin 2)) :
    (∫ z : ℝ, (vertDeriv u (vertPoint x_h z)) ^ 2) ≤
      (1 / (4 * π)) * ∫ x : EuclideanSpace ℝ (Fin 3), (Δ u x) ^ 2 := by
  have hint := integrable_vertDeriv_sq_of_contDiff_two hu hmem x_h
  have hle := lintegral_vertDeriv_sq_le_laplacian_of_contDiff_two hu hmem x_h
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (integral_nonneg fun _ ↦ sq_nonneg _))).1 hle

/-- **Sharp vertical trace inequality for `C² ∩ H²(ℝ³)` (Hessian form)**: for every `u ∈ C²(ℝ³)`
with derivatives through order `2` in `L²(ℝ³)` and every `x_h ∈ ℝ²`,
`∫ z : ℝ, (∂_z u(x_h, z))² dz ≤ (1 / (4 π)) ∫ x : ℝ³, hessianFrobSq u x dx`. -/
theorem integral_vertDeriv_sq_le_hessianFrobSq_of_contDiff_two {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ 2 u) (hmem : ∀ i ≤ 2, MemLp (iteratedFDeriv ℝ i u) 2 volume)
    (x_h : EuclideanSpace ℝ (Fin 2)) :
    (∫ z : ℝ, (vertDeriv u (vertPoint x_h z)) ^ 2) ≤
      (1 / (4 * π)) * ∫ x : EuclideanSpace ℝ (Fin 3), hessianFrobSq u x := by
  rw [← integral_laplacian_sq_eq_hessianFrobSq_of_contDiff_two hu hmem]
  exact integral_vertDeriv_sq_le_laplacian_of_contDiff_two hu hmem x_h

/-- **Uniform supremum vertical trace inequality for `C² ∩ H²(ℝ³)`**:
`⨆ x_h : ℝ², ∫ z : ℝ, (∂_z u(x_h, z))² dz ≤ (1 / (4 π)) ∫ x : ℝ³, hessianFrobSq u x dx`. -/
theorem iSup_integral_vertDeriv_sq_le_hessianFrobSq_of_contDiff_two
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ 2 u)
    (hmem : ∀ i ≤ 2, MemLp (iteratedFDeriv ℝ i u) 2 volume) :
    (⨆ x_h : EuclideanSpace ℝ (Fin 2), ∫ z : ℝ, (vertDeriv u (vertPoint x_h z)) ^ 2) ≤
      (1 / (4 * π)) * ∫ x : EuclideanSpace ℝ (Fin 3), hessianFrobSq u x :=
  ciSup_le fun x_h ↦ integral_vertDeriv_sq_le_hessianFrobSq_of_contDiff_two hu hmem x_h

end ClassicalH2

/-! ### Bounded vertical-derivative trace operator on bundled `H²(ℝ³)` (`Wkp volume ⊤ 2 2`) -/

section BundledWkp

/-- The weak Laplacian `u ↦ tr (D² u)` on `Wkp volume ⊤ 2 2` as a bounded linear operator into
`Lp ℝ 2 (volume.restrict ⊤)`. -/
def Wkp.weakLaplacianL :
    Wkp (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2 2 →L[ℝ]
      Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))) :=
  ((traceCLM ℝ (EuclideanSpace ℝ (Fin 3))).compLpL 2 _).comp (Wkp.iteratedGradientL 1)

/-- Definitional unfolding of `TauCeti.Wkp.weakLaplacianL`. -/
theorem Wkp.weakLaplacianL_def :
    Wkp.weakLaplacianL =
      ((traceCLM ℝ (EuclideanSpace ℝ (Fin 3))).compLpL 2 _).comp (Wkp.iteratedGradientL 1) := rfl

/-- On a test function `φ`, `Wkp.weakLaplacianL` agrees almost everywhere with `Δ φ`. -/
theorem Wkp.weakLaplacianL_ofTestFunctionₗ_ae_eq
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    (Wkp.weakLaplacianL (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ) :
      EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume] Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) := by
  have h1 := (traceCLM ℝ (EuclideanSpace ℝ (Fin 3))).coeFn_compLpL
    (Wkp.iteratedGradient 1 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ))
  have h2 := Wkp.trace_iteratedGradient_ofTestFunctionₗ_ae_eq
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (Omega := ⊤) (p := 2) φ
  have h1' : ((Wkp.weakLaplacianL (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ) :
      EuclideanSpace ℝ (Fin 3) → ℝ)) =ᵐ[volume]
      fun x ↦ traceCLM ℝ (EuclideanSpace ℝ (Fin 3))
        (Wkp.iteratedGradient 1 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ) x) := by
    rw [Wkp.weakLaplacianL_def, ContinuousLinearMap.comp_apply, Wkp.iteratedGradientL_apply]
    simpa only [Opens.coe_top, Measure.restrict_univ] using h1
  simp only [Opens.coe_top, Measure.restrict_univ] at h2
  filter_upwards [h1', h2] with x hx1 hx2
  rw [hx1, traceCLM_apply]
  exact hx2

/-- For every `u ∈ H²(ℝ³)`, `‖weakLaplacianL u‖ ≤ 3 * ‖Wkp.iteratedGradient 1 u‖`. -/
theorem Wkp.norm_weakLaplacianL_le (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2 2) :
    ‖Wkp.weakLaplacianL u‖ ≤ 3 * ‖Wkp.iteratedGradient 1 u‖ := by
  have htrace_norm : ‖traceCLM ℝ (EuclideanSpace ℝ (Fin 3))‖ ≤ 3 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun T ↦ ?_
    rw [traceCLM_apply]
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    rw [LinearMap.trace_eq_sum_inner (T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3)) b]
    calc ‖∑ i : Fin 3, ⟪b i, T (b i)⟫‖
        ≤ ∑ i : Fin 3, ‖⟪b i, T (b i)⟫‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 3, ‖T‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
          calc ‖⟪b i, T (b i)⟫‖ ≤ ‖b i‖ * ‖T (b i)‖ := norm_inner_le_norm _ _
            _ ≤ ‖b i‖ * (‖T‖ * ‖b i‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
            _ = ‖T‖ := by rw [hbi]; ring
      _ = 3 * ‖T‖ := by simp
  rw [Wkp.weakLaplacianL_def, ContinuousLinearMap.comp_apply, Wkp.iteratedGradientL_apply]
  have h1 := ((traceCLM ℝ (EuclideanSpace ℝ (Fin 3))).compLpL 2 _).le_opNorm
    (Wkp.iteratedGradient 1 u)
  have h2 := ContinuousLinearMap.norm_compLpL_le (p := 2)
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))))
    (traceCLM ℝ (EuclideanSpace ℝ (Fin 3)))
  exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans htrace_norm) (norm_nonneg _))

/-- Vertical derivative of a test function restricted to `{x_h} × ℝ` belongs to `L²(ℝ)`. -/
theorem Wkp.vertDeriv_testFunction_memLp (x_h : EuclideanSpace ℝ (Fin 2))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    MemLp (fun z : ℝ ↦ vertDeriv (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (vertPoint x_h z))
      2 volume := by
  have hcont :
      Continuous (fun z : ℝ ↦ vertDeriv (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (vertPoint x_h z)) :=
    ((φ.contDiff.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
      (continuous_vertPoint_uncurry.comp (continuous_const.prodMk continuous_id))
  have hsupp : HasCompactSupport
      (fun z : ℝ ↦ vertDeriv (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (vertPoint x_h z)) := by
    obtain ⟨R, hR⟩ := (φ.hasCompactSupport.fderiv (𝕜 := ℝ)).isCompact.isBounded.subset_closedBall 0
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R)
      fun z hz ↦ ?_
    have hne : fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (vertPoint x_h z) ≠ 0 := by
      intro h0; apply hz; simp [vertDeriv_apply, h0]
    have hmem : vertPoint x_h z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R :=
      hR (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
    have hle : |z| ≤ ‖vertPoint x_h z‖ := by
      have := norm_sq_vertPoint x_h z
      nlinarith [sq_abs z, sq_nonneg ‖x_h‖, norm_nonneg (vertPoint x_h z), abs_nonneg z]
    simpa [Real.norm_eq_abs] using hle.trans hmem
  exact hcont.memLp_of_hasCompactSupport hsupp

/-- Linear map sending a test function `φ` on `ℝ³` to the `L²(ℝ)` class of `z ↦ ∂_z φ(x_h, z)`. -/
def Wkp.vertDerivTestFunctionₗ (x_h : EuclideanSpace ℝ (Fin 2)) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ) →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℝ) where
  toFun φ := (Wkp.vertDeriv_testFunction_memLp x_h φ).toLp _
  map_add' φ ψ := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (.of_forall fun z ↦ ?_)
    simp only [vertDeriv_apply, Pi.add_apply, FunLike.coe_add]
    rw [fderiv_add (φ.contDiff.differentiable (by norm_num)).differentiableAt
      (ψ.contDiff.differentiable (by norm_num)).differentiableAt]
    rfl
  map_smul' c φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (.of_forall fun z ↦ ?_)
    simp only [vertDeriv_apply, Pi.smul_apply, FunLike.coe_smul]
    rw [fderiv_const_smul (φ.contDiff.differentiable (by norm_num)).differentiableAt]
    rfl

/-- Definitional evaluation of `TauCeti.Wkp.vertDerivTestFunctionₗ`. -/
@[simp]
theorem Wkp.vertDerivTestFunctionₗ_apply (x_h : EuclideanSpace ℝ (Fin 2))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    Wkp.vertDerivTestFunctionₗ x_h φ = (Wkp.vertDeriv_testFunction_memLp x_h φ).toLp _ := rfl

private theorem norm_vertDerivTestFunctionₗ_sq_le (x_h : EuclideanSpace ℝ (Fin 2))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    ‖Wkp.vertDerivTestFunctionₗ x_h φ‖ ^ 2 ≤
      (1 / (4 * π)) *
        ‖Wkp.weakLaplacianL (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)‖ ^ 2 := by
  let s : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  have hs : (s : EuclideanSpace ℝ (Fin 3) → ℝ) = φ :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  have hL : ‖Wkp.vertDerivTestFunctionₗ x_h φ‖ ^ 2 =
      ∫ z : ℝ, (vertDeriv (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (vertPoint x_h z)) ^ 2 := by
    rw [Wkp.vertDerivTestFunctionₗ_apply, (Wkp.vertDeriv_testFunction_memLp x_h φ).norm_toLp_sq]
    simp [Real.norm_eq_abs]
  have hR : ‖Wkp.weakLaplacianL (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin 3), (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    simp only [Opens.coe_top, Measure.restrict_univ]
    refine integral_congr_ae ?_
    filter_upwards [Wkp.weakLaplacianL_ofTestFunctionₗ_ae_eq φ] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  rw [hL, hR]
  simpa only [hs] using integral_vertDeriv_sq_le_laplacian_schwartz s x_h

private theorem norm_vertDerivTestFunctionₗ_le_wkp (x_h : EuclideanSpace ℝ (Fin 2))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    ‖Wkp.vertDerivTestFunctionₗ x_h φ‖ ≤
      (3 / √(4 * π)) * ‖Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ‖ := by
  have hsq := norm_vertDerivTestFunctionₗ_sq_le x_h φ
  have hlap := Wkp.norm_weakLaplacianL_le (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)
  have hgrad := Wkp.norm_iteratedGradient_le 1 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)
  have h1 : ‖Wkp.vertDerivTestFunctionₗ x_h φ‖ ≤
      (1 / √(4 * π)) *
        ‖Wkp.weakLaplacianL (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity)]
    exact hsq
  calc ‖Wkp.vertDerivTestFunctionₗ x_h φ‖
      ≤ (1 / √(4 * π)) *
          ‖Wkp.weakLaplacianL (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)‖ := h1
    _ ≤ (1 / √(4 * π)) * (3 * ‖Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ‖) := by
        gcongr
        exact hlap.trans (mul_le_mul_of_nonneg_left hgrad (by norm_num))
    _ = (3 / √(4 * π)) * ‖Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ‖ := by ring

/-- **The codimension-2 vertical-derivative trace operator on `H²(ℝ³)`**: the unique continuous
linear operator `Wkp volume ⊤ 2 2 →L[ℝ] Lp ℝ 2 volume` extending
`φ ↦ (z ↦ ∂_z φ(x_h, z))` from smooth compactly supported test functions. -/
def Wkp.verticalDerivTraceL (x_h : EuclideanSpace ℝ (Fin 2)) :
    Wkp (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2 2 →L[ℝ]
      Lp ℝ 2 (volume : Measure ℝ) :=
  (Wkp.vertDerivTestFunctionₗ x_h).extendOfNorm (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2)

/-- Definitional unfolding of `TauCeti.Wkp.verticalDerivTraceL`. -/
theorem Wkp.verticalDerivTraceL_def (x_h : EuclideanSpace ℝ (Fin 2)) :
    Wkp.verticalDerivTraceL x_h =
      (Wkp.vertDerivTestFunctionₗ x_h).extendOfNorm
        (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2) := rfl

/-- On test functions `φ`, `Wkp.verticalDerivTraceL x_h` agrees almost everywhere with the
classical vertical derivative `z ↦ ∂_z φ(x_h, z)`. -/
theorem Wkp.verticalDerivTraceL_ofTestFunctionₗ_ae_eq (x_h : EuclideanSpace ℝ (Fin 2))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    ∀ᵐ z : ℝ ∂volume,
      Wkp.verticalDerivTraceL x_h (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ) z =
        vertDeriv (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (vertPoint x_h z) := by
  rw [Wkp.verticalDerivTraceL_def,
    LinearMap.extendOfNorm_eq
      (Wkp.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2) ENNReal.ofNat_ne_top 2)
      ⟨3 / √(4 * π), norm_vertDerivTestFunctionₗ_le_wkp x_h⟩,
    Wkp.vertDerivTestFunctionₗ_apply]
  exact (Wkp.vertDeriv_testFunction_memLp x_h φ).coeFn_toLp

/-- **Sharp `L²` vertical trace bound on bundled `H²(ℝ³)`**: for every `u : Wkp volume ⊤ 2 2` and
every `x_h ∈ ℝ²`, `‖verticalDerivTraceL x_h u‖² ≤ (1 / (4 π)) ‖weakLaplacianL u‖²`. -/
theorem Wkp.norm_verticalDerivTraceL_sq_le_weakLaplacianL
    (x_h : EuclideanSpace ℝ (Fin 2))
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2 2) :
    ‖Wkp.verticalDerivTraceL x_h u‖ ^ 2 ≤ (1 / (4 * π)) * ‖Wkp.weakLaplacianL u‖ ^ 2 := by
  refine (Wkp.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2) ENNReal.ofNat_ne_top 2)
    |>.induction_on u ?_ fun φ ↦ ?_
  · exact isClosed_le ((Wkp.verticalDerivTraceL x_h).continuous.norm.pow 2)
      (continuous_const.mul (Wkp.weakLaplacianL.continuous.norm.pow 2))
  · rw [Wkp.verticalDerivTraceL_def,
      LinearMap.extendOfNorm_eq
        (Wkp.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2) ENNReal.ofNat_ne_top 2)
        ⟨3 / √(4 * π), norm_vertDerivTestFunctionₗ_le_wkp x_h⟩]
    exact norm_vertDerivTestFunctionₗ_sq_le x_h φ

/-- **Hessian norm bound on bundled `H²(ℝ³)`**: for every `u : Wkp volume ⊤ 2 2` and every
`x_h ∈ ℝ²`, `‖verticalDerivTraceL x_h u‖² ≤ (9 / (4 π)) ‖Wkp.iteratedGradient 1 u‖²`. -/
theorem Wkp.norm_verticalDerivTraceL_sq_le_iteratedGradient
    (x_h : EuclideanSpace ℝ (Fin 2))
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2 2) :
    ‖Wkp.verticalDerivTraceL x_h u‖ ^ 2 ≤
      (9 / (4 * π)) * ‖Wkp.iteratedGradient 1 u‖ ^ 2 := by
  have h1 := Wkp.norm_verticalDerivTraceL_sq_le_weakLaplacianL x_h u
  have h2 := Wkp.norm_weakLaplacianL_le u
  have hsq : ‖Wkp.weakLaplacianL u‖ ^ 2 ≤ 9 * ‖Wkp.iteratedGradient 1 u‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h2 2
    linarith [mul_pow (3 : ℝ) ‖Wkp.iteratedGradient 1 u‖ 2]
  calc ‖Wkp.verticalDerivTraceL x_h u‖ ^ 2
      ≤ (1 / (4 * π)) * ‖Wkp.weakLaplacianL u‖ ^ 2 := h1
    _ ≤ (1 / (4 * π)) * (9 * ‖Wkp.iteratedGradient 1 u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (9 / (4 * π)) * ‖Wkp.iteratedGradient 1 u‖ ^ 2 := by ring

end BundledWkp

/-! ### Sharpness (negative) and nontriviality (positive) witnesses -/

section Witnesses

/-- **Negative sharpness witness (affine ambiguity)**: for the linear function `u(x) = x₂`, the
Cartesian Hessian vanishes identically everywhere on `ℝ³`, yet the vertical trace integral
`∫⁻ z : ℝ, ‖∂_z u(x_h, z)‖ₑ² dz` equals `⊤` for every `x_h ∈ ℝ²`. This shows that the global
`H²` integrability assumption cannot be dropped in favor of a Hessian seminorm assumption alone. -/
theorem lintegral_vertDeriv_sq_affine_eq_top (x_h : EuclideanSpace ℝ (Fin 2)) :
    let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ x 2
    (∀ x, hessianFrobSq u x = 0) ∧
      (∫⁻ z : ℝ, ‖vertDeriv u (vertPoint x_h z)‖ₑ ^ 2) = ⊤ := by
  intro u
  have hu_lin : u = (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := rfl
  have hfderiv (x : EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ u x = EuclideanSpace.proj (2 : Fin 3) :=
    hu_lin ▸ (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).fderiv
  constructor
  · intro x
    have hfderiv_fun : fderiv ℝ u = Function.const _ (EuclideanSpace.proj (2 : Fin 3)) :=
      funext hfderiv
    have hd2 : fderiv ℝ (fderiv ℝ u) x = 0 := by rw [hfderiv_fun, fderiv_const]; rfl
    simp [hessianFrobSq_apply, iteratedFDeriv_two_apply, hd2]
  · have hv (z : ℝ) : ‖vertDeriv u (vertPoint x_h z)‖ₑ ^ 2 = 1 := by simp [vertDeriv_apply, hfderiv]
    simp_rw [hv, lintegral_const, one_mul, Real.volume_univ]

/-- **Positive nontriviality witness (3D Gaussian)**: there exists a real Schwartz function
`u : 𝓢(ℝ³, ℝ)` (namely `x ↦ exp(-‖x‖²)`) for which both the vertical trace integral along
`{0} × ℝ` and the 3D Hessian energy are strictly positive and satisfy the sharp trace bound. -/
theorem exists_schwartz_vertDeriv_trace_pos :
    ∃ u : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ),
      0 < (∫ z : ℝ, (vertDeriv u (vertPoint 0 z)) ^ 2) ∧
      0 < (∫ x : EuclideanSpace ℝ (Fin 3), hessianFrobSq u x) ∧
      (∫ z : ℝ, (vertDeriv u (vertPoint 0 z)) ^ 2) ≤
        (1 / (4 * π)) * ∫ x : EuclideanSpace ℝ (Fin 3), hessianFrobSq u x := by
  let gℂ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 3)) (b := 1) (by simp)
  let u : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ) := SchwartzMap.postcompCLM Complex.reCLM gℂ
  have hu_apply (x : EuclideanSpace ℝ (Fin 3)) : u x = Real.exp (-‖x‖ ^ 2) := by
    rw [show u x = (Complex.exp (-(1 : ℂ) * (‖x‖ : ℂ) ^ 2)).re by
      simp [u, gℂ, SchwartzMap.gaussian_apply]]
    have harg : -(1 : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hu_fun : (u : EuclideanSpace ℝ (Fin 3) → ℝ) = fun x ↦ Real.exp (-‖x‖ ^ 2) := funext hu_apply
  have hv_apply (x : EuclideanSpace ℝ (Fin 3)) :
      vertDeriv u x = (-2 * x 2) * Real.exp (-‖x‖ ^ 2) := by
    rw [vertDeriv_apply, hu_fun]
    have hexp := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg).exp
    change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp ((-fun y ↦ ‖y‖ ^ 2) y)) x
      (EuclideanSpace.single 2 1) = _
    rw [hexp.fderiv]
    simp only [Pi.neg_apply, smul_apply, neg_apply, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring
  have htrace_pos : 0 < ∫ z : ℝ, (vertDeriv u (vertPoint 0 z)) ^ 2 := by
    have hcont : Continuous (fun z : ℝ ↦ (vertDeriv u (vertPoint 0 z)) ^ 2) :=
      (((u.smooth 2).continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
        (continuous_vertPoint_uncurry.comp (continuous_const.prodMk continuous_id)) |>.pow 2
    have hint : Integrable (fun z : ℝ ↦ (vertDeriv u (vertPoint 0 z)) ^ 2) volume := by
      have hdom : Integrable (fun z : ℝ ↦ 4 * z ^ 2 * Real.exp (-2 * z ^ 2)) volume := by
        have h1 : Integrable (fun z : ℝ ↦ Real.exp (-z ^ 2)) volume := by
          simpa only [neg_one_mul] using integrable_exp_neg_mul_sq one_pos
        refine (h1.const_mul 4).mono' (by fun_prop) (.of_forall fun z ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have hle : z ^ 2 ≤ Real.exp (z ^ 2) := (Real.add_one_le_exp (z ^ 2)).trans' (by linarith)
        have hmul : z ^ 2 * Real.exp (-2 * z ^ 2) ≤ Real.exp (-z ^ 2) :=
          (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le).trans_eq
            (by rw [← Real.exp_add]; ring_nf)
        linarith
      refine hdom.congr (.of_forall fun z ↦ ?_); dsimp only
      rw [hv_apply, vertPoint_apply_two, norm_sq_vertPoint, norm_zero, zero_pow two_ne_zero,
        zero_add, mul_pow, ← Real.exp_nat_mul]; ring_nf
    refine integral_pos_of_integrable_nonneg_ne_zero (x := (1 : ℝ)) hcont hint
      (fun _ ↦ sq_nonneg _) ?_
    simp only [hv_apply, vertPoint_apply_two, norm_sq_vertPoint, norm_zero, zero_pow two_ne_zero,
      zero_add, one_pow, mul_one, ne_eq, sq_eq_zero_iff, mul_eq_zero, not_or]
    exact ⟨by norm_num, (Real.exp_pos _).ne'⟩
  have hle := integral_vertDeriv_sq_le_hessianFrobSq_schwartz u 0
  have hhess_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 3), hessianFrobSq u x := by
    by_contra hle0; push Not at hle0
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 1 / (4 * π)) hle0]
  exact ⟨u, htrace_pos, hhess_pos, hle⟩

end Witnesses

end TauCeti
