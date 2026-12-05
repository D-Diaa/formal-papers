module

public import PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.Ledoux
public import Mathlib.Analysis.MeanInequalitiesPow
public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.FourierMultiplier
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Multiplication

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Full-Range Inhomogeneous Besov and Triebel–Lizorkin Spaces

On a finite-dimensional real inner product space `E` with Lebesgue measure and a complex Banach
space `F`, relative to a smooth radial bump `φ : ContDiffBump (0 : E)` with inhomogeneous
Littlewood–Paley partition `(ψⱼ)_{j ∈ ℕ}`, this module establishes:

1. **Smooth pointwise dyadic blocks**: `ContDiffBump.lpSymbol`, `ContDiffBump.lpKernel`,
   `SchwartzMap.reflectTranslate`, `TemperedDistribution.schwartzConvVal`, and
   `TemperedDistribution.lpBlockVal`, with continuity, translation equivariance, Fourier multiplier
   composition, and compatibility with Schwartz and `Lᵖ` convolutions.
2. **Full-range Besov and Triebel–Lizorkin extended quasinorms** (`s ∈ ℝ`, `0 < p, q ≤ ∞`):
   `TemperedDistribution.eBesovNorm`, `TemperedDistribution.MemBesovFull`,
   `TemperedDistribution.eTriebelLizorkinFiniteNorm`,
   `TemperedDistribution.eTriebelLizorkinInftyNorm`, `TemperedDistribution.eTriebelLizorkinNorm`,
   and `TemperedDistribution.MemTriebelLizorkin`.
3. **Structural properties, Banach bridge, and nontriviality**: zero, homogeneity, quasi-triangle
   inequalities, subspace closure, translation invariance, diagonal identity `F^s_{p,p} = B^s_{p,p}`
   (including `p = ∞`), agreement with `TauCeti.BesovSpace` and `TemperedDistribution.MemBesov`,
   and low-frequency Schwartz witnesses across `0 < p, q ≤ ∞`.
4. **Rychkov's discrete convolution inequality**: boundedness of
   `(a_j) ↦ (∑_j 2^{-δ|j - k|} a_j)_k` on `ℓ^q(ℕ)`, `L^p(α, μ; ℓ^q(ℕ))`, and `μ.restrict s`.

## Main declarations

- `ContDiffBump.lpSymbol`, `ContDiffBump.lpKernel`, `SchwartzMap.reflectTranslate`
- `TemperedDistribution.schwartzConvVal`, `TemperedDistribution.lpBlockVal`,
  `TemperedDistribution.schwartzConvVal_fourierMultiplierCLM`,
  `TemperedDistribution.lpBlockVal_ae_eq_of_littlewoodPaleyBlock_eq`
- `TemperedDistribution.eBesovNorm`, `TemperedDistribution.MemBesovFull`,
  `TemperedDistribution.eTriebelLizorkinFiniteNorm`,
  `TemperedDistribution.eTriebelLizorkinInftyNorm`,
  `TemperedDistribution.eTriebelLizorkinNorm`, `TemperedDistribution.MemTriebelLizorkin`
- `TemperedDistribution.eBesovNorm_add_le`, `TemperedDistribution.eTriebelLizorkinNorm_add_le`,
  `TemperedDistribution.eBesovNorm_translateCLM`,
  `TemperedDistribution.eTriebelLizorkinNorm_translateCLM`,
  `TemperedDistribution.eTriebelLizorkinNorm_diag_eq_eBesovNorm`,
  `TemperedDistribution.eBesovNorm_eq_enorm_besovSpace`,
  `TemperedDistribution.memBesovFull_of_memBesov`,
  `TemperedDistribution.exists_schwartz_eBesovNorm_pos_and_lt_top`,
  `TemperedDistribution.exists_schwartz_eTriebelLizorkinNorm_pos_and_lt_top`
- `MeasureTheory.eLpNorm_count_tsum_two_rpow_neg_abs_sub_le`,
  `MeasureTheory.eLpNorm_eLpNorm_count_tsum_two_rpow_neg_abs_sub_le`,
  `MeasureTheory.eLpNorm_restrict_eLpNorm_count_tsum_two_rpow_neg_abs_sub_le`
-/

public section

noncomputable section

open Filter Metric MeasureTheory Topology FourierTransform
open scoped ENNReal NNReal SchwartzMap ContDiff Convolution

/-! ### Dyadic symbols and kernels -/

namespace ContDiffBump

section Symbol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The `j`-th inhomogeneous Littlewood–Paley symbol `ψⱼ` viewed as a complex Schwartz function. -/
def lpSymbol (φ : ContDiffBump (0 : E)) (j : ℕ) : 𝓢(E, ℂ) :=
  ((φ.hasCompactSupport_inhomogeneousLittlewoodPaley j).comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (φ.contDiff_inhomogeneousLittlewoodPaley j))

/-- Unfolding `ContDiffBump.lpSymbol`. -/
theorem lpSymbol_def (φ : ContDiffBump (0 : E)) (j : ℕ) :
    φ.lpSymbol j = ((φ.hasCompactSupport_inhomogeneousLittlewoodPaley j).comp_left
      Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (φ.contDiff_inhomogeneousLittlewoodPaley j)) := by rfl

@[simp, grind =]
theorem lpSymbol_apply (φ : ContDiffBump (0 : E)) (j : ℕ) (ξ : E) :
    φ.lpSymbol j ξ = (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) := by rfl

/-- Coercion of `ContDiffBump.lpSymbol` to a function `E → ℂ`. -/
theorem coe_lpSymbol (φ : ContDiffBump (0 : E)) (j : ℕ) :
    (φ.lpSymbol j : E → ℂ) = fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) := by rfl

end Symbol

section Kernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The `j`-th inhomogeneous Littlewood–Paley convolution kernel `Kⱼ = 𝓕⁻ ψⱼ ∈ 𝓢(E, ℂ)`. -/
def lpKernel (φ : ContDiffBump (0 : E)) (j : ℕ) : 𝓢(E, ℂ) := 𝓕⁻ (φ.lpSymbol j)

/-- Unfolding `ContDiffBump.lpKernel`. -/
theorem lpKernel_def (φ : ContDiffBump (0 : E)) (j : ℕ) :
    φ.lpKernel j = 𝓕⁻ (φ.lpSymbol j) := by rfl

end Kernel

end ContDiffBump

/-! ### Reflected translates on Schwartz space and continuity -/

namespace SchwartzMap

section ReflectTranslate

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The reflected translate `y ↦ K (x - y)` of a Schwartz function `K`. -/
def reflectTranslate (K : 𝓢(E, F)) (x : E) : 𝓢(E, F) :=
  (compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := E)) K).compSubConstCLM ℂ x

/-- Unfolding `SchwartzMap.reflectTranslate`. -/
theorem reflectTranslate_def (K : 𝓢(E, F)) (x : E) :
    K.reflectTranslate x = (compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := E)) K).compSubConstCLM ℂ x := by rfl

@[simp, grind =]
theorem reflectTranslate_apply (K : 𝓢(E, F)) (x y : E) :
    K.reflectTranslate x y = K (x - y) := by simp [reflectTranslate, neg_sub]

@[simp]
theorem reflectTranslate_zero (x : E) : (0 : 𝓢(E, F)).reflectTranslate x = 0 := by ext y; simp

/-- Composing a reflected translate with `compSubConstCLM ℂ x₀` shifts the center by `x₀`. -/
theorem reflectTranslate_compSubConstCLM (K : 𝓢(E, F)) (x x₀ : E) :
    (K.reflectTranslate x).compSubConstCLM ℂ x₀ = K.reflectTranslate (x + x₀) := by
  ext y; simp only [compSubConstCLM_apply, reflectTranslate_apply]; congr 1; abel

/-- Translation `x ↦ f.compSubConstCLM ℂ x` is continuous from `E` into Schwartz space `𝓢(E, F)`. -/
theorem continuous_compSubConstCLM (f : 𝓢(E, F)) :
    Continuous (fun x : E ↦ f.compSubConstCLM ℂ x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, (schwartz_withSeminorms ℂ E F).tendsto_nhds]
  intro ⟨k, m⟩ ε hε
  let S : ℝ := SchwartzMap.seminorm ℂ 0 (m + 1) f + SchwartzMap.seminorm ℂ k (m + 1) f
  let C : ℝ := (2 + ‖x₀‖) ^ k * S
  have hS : 0 ≤ S := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  have hC : 0 ≤ C := by positivity
  have hlim : Tendsto (fun x : E ↦ C * ‖x - x₀‖) (𝓝 x₀) (𝓝 0) := by
    simpa using (show Continuous fun x : E ↦ C * ‖x - x₀‖ by fun_prop).tendsto x₀
  refine (tendsto_order.1 (squeeze_zero' (Eventually.of_forall fun _ ↦ apply_nonneg _ _) ?_ hlim)).2
    ε hε
  filter_upwards [closedBall_mem_nhds x₀ one_pos] with x hx
  have hxx₀ : ‖x - x₀‖ ≤ 1 := mem_closedBall_iff_norm.1 hx
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (mul_nonneg hC (norm_nonneg _)) fun y ↦ ?_
  have hcd (a : E) : ContDiff ℝ m (f.compSubConstCLM ℂ a) :=
    ((f.compSubConstCLM ℂ a).smooth ⊤).of_le (mod_cast le_top)
  rw [show (⇑(f.compSubConstCLM ℂ x - f.compSubConstCLM ℂ x₀) : E → F) =
      ⇑(f.compSubConstCLM ℂ x) - ⇑(f.compSubConstCLM ℂ x₀) from rfl,
    iteratedFDeriv_sub (hcd x) (hcd x₀), Pi.sub_apply,
    show (⇑(f.compSubConstCLM ℂ x) : E → F) = fun z ↦ f (z - x) from rfl,
    show (⇑(f.compSubConstCLM ℂ x₀) : E → F) = fun z ↦ f (z - x₀) from rfl,
    iteratedFDeriv_comp_sub, iteratedFDeriv_comp_sub]
  let G : E → E [×m]→L[ℝ] F := (‖y‖ ^ k) • iteratedFDeriv ℝ m f
  have hdiff : Differentiable ℝ (iteratedFDeriv ℝ m f) :=
    (f.smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top m)
  have hbound : ∀ z ∈ closedBall (y - x₀) ‖x - x₀‖, ‖fderiv ℝ G z‖ ≤ C := fun z hz ↦ by
    have hz1 : ‖z - (y - x₀)‖ ≤ 1 := (mem_closedBall_iff_norm.1 hz).trans hxx₀
    have hy_le : ‖y‖ ≤ (2 + ‖x₀‖) * max 1 ‖z‖ := by
      have htri : ‖y‖ ≤ ‖z‖ + 1 + ‖x₀‖ := by
        have h1 := norm_add_le (z - (z - (y - x₀))) x₀
        have h2 := norm_sub_le z (z - (y - x₀))
        rw [show z - (z - (y - x₀)) + x₀ = y by abel] at h1; linarith
      have := le_max_left (1 : ℝ) ‖z‖; have := le_max_right (1 : ℝ) ‖z‖
      have := norm_nonneg x₀; nlinarith
    have hpow : ‖y‖ ^ k ≤ (2 + ‖x₀‖) ^ k * max 1 (‖z‖ ^ k) :=
      (pow_le_pow_left₀ (norm_nonneg _) hy_le k).trans_eq <| by
        rw [mul_pow]; congr 1
        rcases le_total 1 ‖z‖ with h | h
        · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]
        · rw [max_eq_left h, one_pow, max_eq_left (pow_le_one₀ (norm_nonneg _) h)]
    rw [show fderiv ℝ G z = ‖y‖ ^ k • fderiv ℝ (iteratedFDeriv ℝ m f) z from
        fderiv_const_smul (hdiff z) (‖y‖ ^ k), norm_smul, Real.norm_of_nonneg (by positivity),
      norm_fderiv_iteratedFDeriv]
    have hmaxS : max 1 (‖z‖ ^ k) * ‖iteratedFDeriv ℝ (m + 1) f z‖ ≤ S := by
      rcases le_total 1 (‖z‖ ^ k) with h | h
      · rw [max_eq_right h]
        exact (le_seminorm ℂ k (m + 1) f z).trans (le_add_of_nonneg_left (apply_nonneg _ _))
      · rw [max_eq_left h, one_mul]
        exact (by simpa using le_seminorm ℂ 0 (m + 1) f z :
          ‖iteratedFDeriv ℝ (m + 1) f z‖ ≤ SchwartzMap.seminorm ℂ 0 (m + 1) f).trans
          (le_add_of_nonneg_right (apply_nonneg _ _))
    exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans <| by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmaxS (by positivity)
  have hmvt := (convex_closedBall (y - x₀) ‖x - x₀‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hdiff.const_smul (‖y‖ ^ k)).differentiableAt) hbound
    (mem_closedBall_self (norm_nonneg _))
    (mem_closedBall_iff_norm.2 (by rw [show y - x - (y - x₀) = -(x - x₀) by abel, norm_neg]))
  have hsub : ‖G (y - x) - G (y - x₀)‖ =
      ‖y‖ ^ k * ‖iteratedFDeriv ℝ m f (y - x) - iteratedFDeriv ℝ m f (y - x₀)‖ := by
    simp only [G, Pi.smul_apply, ← smul_sub, norm_smul]
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg y) k)]
  rw [← hsub]
  exact hmvt.trans_eq (by rw [show y - x - (y - x₀) = -(x - x₀) by abel, norm_neg])

/-- The reflected-translate map `x ↦ K.reflectTranslate x` is continuous from `E` into `𝓢(E, F)`. -/
theorem continuous_reflectTranslate (K : 𝓢(E, F)) :
    Continuous (fun x : E ↦ K.reflectTranslate x) := continuous_compSubConstCLM _

end ReflectTranslate

section FourierReflectTranslate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The inverse Fourier transform of `(𝓕⁻ σ).reflectTranslate x` is `ξ ↦ 𝐞 ⟪x, ξ⟫ • σ ξ`. -/
theorem fourierInv_reflectTranslate_fourierInv_apply (σ : 𝓢(E, ℂ)) (x ξ : E) :
    (𝓕⁻ ((𝓕⁻ σ : 𝓢(E, ℂ)).reflectTranslate x) : 𝓢(E, ℂ)) ξ =
      Real.fourierChar (inner ℝ x ξ) • σ ξ := by
  have hchar (a b : ℝ) : (Real.fourierChar (a + b) : ℂ) =
      (Real.fourierChar a : ℂ) * (Real.fourierChar b : ℂ) := by rw [AddChar.map_add_eq_mul]; rfl
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq,
    show ∫ y : E, Real.fourierChar (inner ℝ y ξ) • ((𝓕⁻ σ : 𝓢(E, ℂ)).reflectTranslate x) y =
      ∫ z : E, Real.fourierChar (inner ℝ (x - z) ξ) • (𝓕⁻ σ : 𝓢(E, ℂ)) z by
      rw [← integral_sub_left_eq_self
        (fun z : E ↦ Real.fourierChar (inner ℝ (x - z) ξ) • (𝓕⁻ σ : 𝓢(E, ℂ)) z) volume x]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [sub_sub_cancel]),
    show ∫ z : E, Real.fourierChar (inner ℝ (x - z) ξ) • (𝓕⁻ σ : 𝓢(E, ℂ)) z =
      Real.fourierChar (inner ℝ x ξ) •
        ∫ z : E, Real.fourierChar (-inner ℝ z ξ) • (𝓕⁻ σ : 𝓢(E, ℂ)) z by
      rw [Circle.smul_def, smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only; rw [inner_sub_left, sub_eq_add_neg, Circle.smul_def, Circle.smul_def,
        smul_eq_mul, smul_eq_mul, hchar, mul_assoc],
    ← Real.fourier_eq, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]

/-- Applying a temperate-growth multiplier `g` between `𝓕⁻` and `𝓕` to `(𝓕⁻ σ).reflectTranslate x`
yields `(𝓕⁻ (g • σ)).reflectTranslate x`. -/
theorem fourier_smulLeftCLM_fourierInv_reflectTranslate_fourierInv (σ : 𝓢(E, ℂ))
    {g : E → ℂ} (hg : g.HasTemperateGrowth) (x : E) :
    𝓕 (smulLeftCLM ℂ g (𝓕⁻ ((𝓕⁻ σ : 𝓢(E, ℂ)).reflectTranslate x))) =
      (𝓕⁻ (smulLeftCLM ℂ g σ) : 𝓢(E, ℂ)).reflectTranslate x := by
  have hchar (a b : ℝ) : (Real.fourierChar (a + b) : ℂ) =
      (Real.fourierChar a : ℂ) * (Real.fourierChar b : ℂ) := by rw [AddChar.map_add_eq_mul]; rfl
  ext y
  rw [reflectTranslate_apply, SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe,
    Real.fourier_eq, Real.fourierInv_eq]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [smulLeftCLM_apply_apply hg, smulLeftCLM_apply_apply hg,
    fourierInv_reflectTranslate_fourierInv_apply]
  have hexp : (Real.fourierChar (-inner ℝ ξ y) : ℂ) * (Real.fourierChar (inner ℝ x ξ) : ℂ) =
      (Real.fourierChar (inner ℝ ξ (x - y)) : ℂ) := by
    rw [← hchar, inner_sub_right, real_inner_comm x ξ, neg_add_eq_sub]
  simp only [Circle.smul_def, smul_eq_mul]; rw [← hexp]; ring

end FourierReflectTranslate

end SchwartzMap

/-! ### Pointwise Schwartz convolution and Littlewood–Paley block evaluation -/

namespace TemperedDistribution

section SchwartzConvBasic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Pointwise Schwartz convolution `(K * u)(x) := ⟨u, K (x - ·)⟩`. -/
def schwartzConvVal (K : 𝓢(E, ℂ)) (u : 𝓢'(E, F)) (x : E) : F := u (K.reflectTranslate x)

/-- Unfolding `TemperedDistribution.schwartzConvVal`. -/
theorem schwartzConvVal_def (K : 𝓢(E, ℂ)) (u : 𝓢'(E, F)) (x : E) :
    schwartzConvVal K u x = u (K.reflectTranslate x) := by rfl

@[simp] theorem schwartzConvVal_zero_kernel (u : 𝓢'(E, F)) (x : E) :
    schwartzConvVal (0 : 𝓢(E, ℂ)) u x = 0 := by simp [schwartzConvVal]

@[simp] theorem schwartzConvVal_zero (K : 𝓢(E, ℂ)) (x : E) :
    schwartzConvVal K (0 : 𝓢'(E, F)) x = 0 := by simp [schwartzConvVal]

@[simp] theorem schwartzConvVal_add (K : 𝓢(E, ℂ)) (u v : 𝓢'(E, F)) (x : E) :
    schwartzConvVal K (u + v) x = schwartzConvVal K u x + schwartzConvVal K v x := by
  simp [schwartzConvVal]

@[simp] theorem schwartzConvVal_neg (K : 𝓢(E, ℂ)) (u : 𝓢'(E, F)) (x : E) :
    schwartzConvVal K (-u) x = -schwartzConvVal K u x := by simp [schwartzConvVal]

@[simp] theorem schwartzConvVal_sub (K : 𝓢(E, ℂ)) (u v : 𝓢'(E, F)) (x : E) :
    schwartzConvVal K (u - v) x = schwartzConvVal K u x - schwartzConvVal K v x := by
  simp [schwartzConvVal]

@[simp] theorem schwartzConvVal_smul (K : 𝓢(E, ℂ)) (c : ℂ) (u : 𝓢'(E, F)) (x : E) :
    schwartzConvVal K (c • u) x = c • schwartzConvVal K u x := by simp [schwartzConvVal]

@[simp] theorem schwartzConvVal_sum {ι : Type*} (K : 𝓢(E, ℂ)) (s : Finset ι)
    (u : ι → 𝓢'(E, F)) (x : E) :
    schwartzConvVal K (∑ i ∈ s, u i) x = ∑ i ∈ s, schwartzConvVal K (u i) x := by
  simp [schwartzConvVal]

/-- Spatial translation acts on `schwartzConvVal` by translating the evaluation point. -/
theorem schwartzConvVal_translateCLM (K : 𝓢(E, ℂ)) (x₀ : E) (u : 𝓢'(E, F)) (x : E) :
    schwartzConvVal K (translateCLM F x₀ u) x = schwartzConvVal K u (x + x₀) := by
  rw [schwartzConvVal_def, translateCLM_apply, SchwartzMap.reflectTranslate_compSubConstCLM,
    schwartzConvVal_def]

/-- Pointwise Schwartz convolution `x ↦ (K * u)(x)` is continuous on `E`. -/
theorem continuous_schwartzConvVal (K : 𝓢(E, ℂ)) (u : 𝓢'(E, F)) :
    Continuous (schwartzConvVal K u) :=
  u.continuous.comp (SchwartzMap.continuous_reflectTranslate K)

/-- Pointwise Schwartz convolution `x ↦ (K * u)(x)` is Borel measurable on `E`. -/
theorem measurable_schwartzConvVal [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F] (K : 𝓢(E, ℂ)) (u : 𝓢'(E, F)) :
    Measurable (schwartzConvVal K u) := (continuous_schwartzConvVal K u).measurable

end SchwartzConvBasic

section LPBlockVal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Pointwise `j`-th inhomogeneous Littlewood–Paley block `Δⱼ u(x) = ⟨u, (𝓕⁻ ψⱼ)(x - ·)⟩`. -/
def lpBlockVal (φ : ContDiffBump (0 : E)) (j : ℕ) (u : 𝓢'(E, F)) (x : E) : F :=
  schwartzConvVal (φ.lpKernel j) u x

/-- Unfolding `TemperedDistribution.lpBlockVal`. -/
theorem lpBlockVal_def (φ : ContDiffBump (0 : E)) (j : ℕ) (u : 𝓢'(E, F)) (x : E) :
    lpBlockVal φ j u x = schwartzConvVal (φ.lpKernel j) u x := by rfl

@[simp] theorem lpBlockVal_zero (φ : ContDiffBump (0 : E)) (j : ℕ) (x : E) :
    lpBlockVal φ j (0 : 𝓢'(E, F)) x = 0 := schwartzConvVal_zero _ x

@[simp] theorem lpBlockVal_add (φ : ContDiffBump (0 : E)) (j : ℕ) (u v : 𝓢'(E, F)) (x : E) :
    lpBlockVal φ j (u + v) x = lpBlockVal φ j u x + lpBlockVal φ j v x :=
  schwartzConvVal_add _ u v x

@[simp] theorem lpBlockVal_neg (φ : ContDiffBump (0 : E)) (j : ℕ) (u : 𝓢'(E, F)) (x : E) :
    lpBlockVal φ j (-u) x = -lpBlockVal φ j u x := schwartzConvVal_neg _ u x

@[simp] theorem lpBlockVal_sub (φ : ContDiffBump (0 : E)) (j : ℕ) (u v : 𝓢'(E, F)) (x : E) :
    lpBlockVal φ j (u - v) x = lpBlockVal φ j u x - lpBlockVal φ j v x :=
  schwartzConvVal_sub _ u v x

@[simp] theorem lpBlockVal_smul (φ : ContDiffBump (0 : E)) (j : ℕ) (c : ℂ) (u : 𝓢'(E, F))
    (x : E) : lpBlockVal φ j (c • u) x = c • lpBlockVal φ j u x := schwartzConvVal_smul _ c u x

@[simp] theorem lpBlockVal_sum {ι : Type*} (φ : ContDiffBump (0 : E)) (j : ℕ) (s : Finset ι)
    (u : ι → 𝓢'(E, F)) (x : E) :
    lpBlockVal φ j (∑ i ∈ s, u i) x = ∑ i ∈ s, lpBlockVal φ j (u i) x :=
  schwartzConvVal_sum _ s u x

/-- Spatial translation acts on `lpBlockVal` by translating the evaluation point. -/
theorem lpBlockVal_translateCLM (φ : ContDiffBump (0 : E)) (j : ℕ) (x₀ : E) (u : 𝓢'(E, F))
    (x : E) : lpBlockVal φ j (translateCLM F x₀ u) x = lpBlockVal φ j u (x + x₀) :=
  schwartzConvVal_translateCLM (φ.lpKernel j) x₀ u x

/-- Each pointwise Littlewood–Paley block `x ↦ Δⱼ u(x)` is continuous on `E`. -/
theorem continuous_lpBlockVal (φ : ContDiffBump (0 : E)) (j : ℕ) (u : 𝓢'(E, F)) :
    Continuous (lpBlockVal φ j u) := continuous_schwartzConvVal (φ.lpKernel j) u

/-- Each pointwise Littlewood–Paley block `x ↦ Δⱼ u(x)` is Borel measurable on `E`. -/
theorem measurable_lpBlockVal [MeasurableSpace F] [BorelSpace F] (φ : ContDiffBump (0 : E))
    (j : ℕ) (u : 𝓢'(E, F)) : Measurable (lpBlockVal φ j u) :=
  (continuous_lpBlockVal φ j u).measurable

/-- Composition of pointwise convolution against `𝓕⁻ σ` with a temperate-growth Fourier multiplier:
`((𝓕⁻ σ) * (T_g u))(x) = ((𝓕⁻ (g • σ)) * u)(x)`. -/
theorem schwartzConvVal_fourierMultiplierCLM (σ : 𝓢(E, ℂ)) {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (u : 𝓢'(E, F)) (x : E) :
    schwartzConvVal (𝓕⁻ σ) (fourierMultiplierCLM F g u) x =
      schwartzConvVal (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ g σ)) u x := by
  rw [schwartzConvVal_def, fourierMultiplierCLM_apply_apply,
    SchwartzMap.fourier_smulLeftCLM_fourierInv_reflectTranslate_fourierInv σ hg x,
    schwartzConvVal_def]

/-- Pointwise evaluation of `Δⱼ` on `Δ'ₖ u` equals convolution against `𝓕⁻ (ψ'ₖ • ψⱼ)`. -/
theorem lpBlockVal_littlewoodPaleyBlock (φ φ' : ContDiffBump (0 : E)) (j k : ℕ) (u : 𝓢'(E, F))
    (x : E) :
    lpBlockVal φ j (littlewoodPaleyBlock F φ' k u) x = schwartzConvVal
      (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (φ'.lpSymbol k : E → ℂ) (φ.lpSymbol j))) u x := by
  rw [lpBlockVal_def, ContDiffBump.lpKernel_def, littlewoodPaleyBlock_apply,
    ← ContDiffBump.coe_lpSymbol]
  exact schwartzConvVal_fourierMultiplierCLM (φ.lpSymbol j) (φ'.lpSymbol k).hasTemperateGrowth u x

/-- When the symbols `ψ'ₖ` and `ψⱼ` have disjoint supports (`ψ'ₖ · ψⱼ = 0`), the iterated
pointwise block `lpBlockVal φ j (littlewoodPaleyBlock F φ' k u)` vanishes identically. -/
theorem lpBlockVal_littlewoodPaleyBlock_eq_zero (φ φ' : ContDiffBump (0 : E)) {j k : ℕ}
    (hdisj : ∀ ξ, φ'.inhomogeneousLittlewoodPaley k ξ * φ.inhomogeneousLittlewoodPaley j ξ = 0)
    (u : 𝓢'(E, F)) (x : E) :
    lpBlockVal φ j (littlewoodPaleyBlock F φ' k u) x = 0 := by
  rw [lpBlockVal_littlewoodPaleyBlock]
  have hzero : SchwartzMap.smulLeftCLM ℂ (φ'.lpSymbol k : E → ℂ) (φ.lpSymbol j) = 0 := by
    ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply (φ'.lpSymbol k).hasTemperateGrowth,
      ContDiffBump.lpSymbol_apply, ContDiffBump.lpSymbol_apply, smul_eq_mul,
      ← Complex.ofReal_mul, hdisj ξ, Complex.ofReal_zero, zero_apply]
  rw [hzero, FourierTransform.fourierInv_zero, schwartzConvVal_zero_kernel]

/-- **Pointwise almost-orthogonal change-of-bump expansion**: for any two bumps `φ, φ'`, there is
`L : ℕ` such that `lpBlockVal φ' j u x = ∑ k ∈ Ico (j - L) (j + L), lpBlockVal φ' j (Δ_k u) x`. -/
theorem exists_lpBlockVal_eq_sum_Ico (φ φ' : ContDiffBump (0 : E)) :
    ∃ L : ℕ, ∀ (j : ℕ) (u : 𝓢'(E, F)) (x : E),
      lpBlockVal φ' j u x = ∑ k ∈ Finset.Ico (j - L) (j + L),
        lpBlockVal φ' j (littlewoodPaleyBlock F φ k u) x := by
  obtain ⟨L₁, hL₁⟩ := φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ'
  obtain ⟨L₂, hL₂⟩ := φ'.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ
  refine ⟨max L₁ L₂, fun j u x ↦ ?_⟩
  have hrec : Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
      lpBlockVal φ' j (littlewoodPaleyBlock F φ k u) x) atTop (𝓝 (lpBlockVal φ' j u x)) := by
    have h := (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1
      (tendsto_sum_littlewoodPaleyBlock φ u)) ((φ'.lpKernel j).reflectTranslate x)
    exact h.congr fun N ↦ by rw [← schwartzConvVal_def, ← lpBlockVal_def, lpBlockVal_sum]
  refine tendsto_nhds_unique hrec (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (j + max L₁ L₂)] with N hN
  refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.2 ((Finset.mem_Ico.1 hk).2.trans_le hN))
    fun k _ hk ↦ ?_
  rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
  rcases hk with hlt | hge
  · exact lpBlockVal_littlewoodPaleyBlock_eq_zero φ' φ (hL₁ k j (by omega)) u x
  · exact lpBlockVal_littlewoodPaleyBlock_eq_zero φ' φ
      (fun ξ ↦ by rw [mul_comm]; exact hL₂ j k (by omega) ξ) u x

/-- On `f : 𝓢(E, F)`, `schwartzConvVal K f x = ∫ y, K (x - y) • f y`. -/
theorem schwartzConvVal_toTemperedDistribution_schwartz (K : 𝓢(E, ℂ)) (f : 𝓢(E, F)) (x : E) :
    schwartzConvVal K (f : 𝓢'(E, F)) x = ∫ y, K (x - y) • f y := by
  rw [schwartzConvVal_def, SchwartzMap.coe_apply]; simp only [SchwartzMap.reflectTranslate_apply]

/-- On `f : 𝓢(E, F)`, `lpBlockVal φ j f x = ∫ y, φ.lpKernel j (x - y) • f y`. -/
theorem lpBlockVal_toTemperedDistribution_schwartz (φ : ContDiffBump (0 : E)) (j : ℕ)
    (f : 𝓢(E, F)) (x : E) :
    lpBlockVal φ j (f : 𝓢'(E, F)) x = ∫ y, φ.lpKernel j (x - y) • f y :=
  schwartzConvVal_toTemperedDistribution_schwartz (φ.lpKernel j) f x

/-- On `f : 𝓢(E, F)`, `lpBlockVal φ j f x` equals the Schwartz Fourier multiplier at `x`. -/
theorem lpBlockVal_toTemperedDistribution_schwartz_eq_multiplier (φ : ContDiffBump (0 : E))
    (j : ℕ) (f : 𝓢(E, F)) (x : E) :
    lpBlockVal φ j (f : 𝓢'(E, F)) x = SchwartzMap.fourierMultiplierCLM F (φ.lpSymbol j) f x := by
  rw [lpBlockVal_toTemperedDistribution_schwartz, ContDiffBump.lpKernel_def,
    SchwartzMap.fourierMultiplierCLM_apply_eq_integral]

variable [CompleteSpace F]

/-- On `f : Lp F p volume` (`1 ≤ p ≤ ∞`), `schwartzConvVal K f x = ∫ y, K (x - y) • f y`. -/
theorem schwartzConvVal_toTemperedDistribution_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (K : 𝓢(E, ℂ))
    (f : Lp F p (volume : Measure E)) (x : E) :
    schwartzConvVal K (f : 𝓢'(E, F)) x = ∫ y, K (x - y) • f y := by
  rw [schwartzConvVal_def, Lp.toTemperedDistribution_apply]
  simp only [SchwartzMap.reflectTranslate_apply]

/-- On `f : Lp F p volume` (`1 ≤ p ≤ ∞`), `lpBlockVal φ j f x = ∫ y, φ.lpKernel j (x - y) • f y`. -/
theorem lpBlockVal_toTemperedDistribution_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : ContDiffBump (0 : E))
    (j : ℕ) (f : Lp F p (volume : Measure E)) (x : E) :
    lpBlockVal φ j (f : 𝓢'(E, F)) x = ∫ y, φ.lpKernel j (x - y) • f y :=
  schwartzConvVal_toTemperedDistribution_lp (φ.lpKernel j) f x

/-- If `littlewoodPaleyBlock F φ j u = g` for `g : Lp F p volume` (`1 ≤ p ≤ ∞`), then
`lpBlockVal φ j u =ᵐ[volume] g`. -/
theorem lpBlockVal_ae_eq_of_littlewoodPaleyBlock_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (φ : ContDiffBump (0 : E)) (j : ℕ) {u : 𝓢'(E, F)} {g : Lp F p (volume : Measure E)}
    (h : littlewoodPaleyBlock F φ j u = g) :
    lpBlockVal φ j u =ᵐ[volume] g := by
  let R : ℝ := 2 ^ j * φ.rOut
  have hR : 0 < R := mul_pos (pow_pos two_pos j) φ.rOut_pos
  let χ : ContDiffBump (0 : E) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let σχ : 𝓢(E, ℂ) := (χ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp χ.contDiff)
  have hmul : SchwartzMap.smulLeftCLM ℂ (φ.lpSymbol j : E → ℂ) σχ = φ.lpSymbol j := by
    ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply (φ.lpSymbol j).hasTemperateGrowth,
      ContDiffBump.lpSymbol_apply, smul_eq_mul]
    change (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) * (χ ξ : ℂ) = _
    by_cases hξ : ‖ξ‖ ≤ R
    · rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (hξ.trans (by linarith))),
        Complex.ofReal_one, mul_one]
    · rw [φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm (not_le.1 hξ).le,
        Complex.ofReal_zero, zero_mul]
  have htsupp : tsupport ((σχ : E → ℂ) - 1) ⊆ (closedBall (0 : E) R)ᶜ := by
    refine (closure_minimal (t := (ball (0 : E) (R + 1))ᶜ) (fun ξ hξ hball ↦
      (Function.mem_support.1 hξ) ?_) isOpen_ball.isClosed_compl).trans
      (Set.compl_subset_compl.2 (closedBall_subset_ball (lt_add_one R)))
    change (χ ξ : ℂ) - 1 = 0
    rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hball).le),
      Complex.ofReal_one, sub_self]
  obtain ⟨g', hg', hg'_ae, -⟩ := exists_fourierMultiplierCLM_toTemperedDistribution_eq σχ g
    (q := p) (r := 1) le_rfl (by rw [inv_one, add_comm])
  have hgg' : g' = g := LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, ← hg',
      fourierMultiplierCLM_eq_self_of_isVanishingOn
        (h ▸ isVanishingOn_fourier_littlewoodPaleyBlock φ j u) σχ.hasTemperateGrowth htsupp]
  filter_upwards [hg'_ae] with x hx
  rw [← hgg', hx, convolution_eq_swap]
  simp only [ContinuousLinearMap.lsmul_apply, ← SchwartzMap.fourierInv_coe]
  rw [← schwartzConvVal_toTemperedDistribution_lp (𝓕⁻ σχ) g x, ← h, littlewoodPaleyBlock_apply,
    ← ContDiffBump.coe_lpSymbol,
    schwartzConvVal_fourierMultiplierCLM σχ (φ.lpSymbol j).hasTemperateGrowth u x, hmul,
    lpBlockVal_def, ContDiffBump.lpKernel_def]

end LPBlockVal

end TemperedDistribution

/-! ### Auxiliary `eLpNorm` helpers on `Measure.count` and `ℝ≥0∞` -/

namespace MeasureTheory

private lemma eLpNorm_count_eq_tsum {a : ℕ → ℝ≥0∞} {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ⊤) :
    eLpNorm a q Measure.count = (∑' j : ℕ, a j ^ q.toReal) ^ (1 / q.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop Measurable.of_discrete.aestronglyMeasurable,
    lintegral_count]
  simp only [eNorm_eq_self]

private lemma eLpNorm_count_top (a : ℕ → ℝ≥0∞) : eLpNorm a ⊤ Measure.count = ⨆ j : ℕ, a j := by
  rw [eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable, eLpNormEssSup_count]
  simp only [eNorm_eq_self]

private lemma aemeasurable_eLpNorm_count {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : ℕ → α → ℝ≥0∞} (hg : ∀ j, AEMeasurable (g j) μ) (q : ℝ≥0∞) :
    AEMeasurable (fun x ↦ eLpNorm (fun j : ℕ ↦ g j x) q Measure.count) μ := by
  rcases eq_or_ne q 0 with rfl | hq0
  · exact (show (fun x ↦ eLpNorm (fun j : ℕ ↦ g j x) 0 Measure.count) = fun _ ↦ 0 from
      funext fun _ ↦ eLpNorm_exponent_zero Measurable.of_discrete.aestronglyMeasurable).symm ▸
      aemeasurable_const
  rcases eq_or_ne q ⊤ with rfl | hqtop
  · simp_rw [eLpNorm_count_top]; exact AEMeasurable.iSup hg
  · simp_rw [eLpNorm_count_eq_tsum hq0 hqtop]
    exact (AEMeasurable.tsum fun j ↦ (hg j).pow_const q.toReal).pow_const (1 / q.toReal)

private lemma eLpNorm_const_mul_count (c : ℝ≥0∞) (a : ℕ → ℝ≥0∞) (q : ℝ≥0∞) :
    eLpNorm (fun j ↦ c * a j) q Measure.count = c * eLpNorm a q Measure.count :=
  eLpNorm_const_mul_ennreal Measurable.of_discrete.aestronglyMeasurable

private lemma eLpNorm_eLpNorm_count_add_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ≥0∞} {f g h : ℕ → α → ℝ≥0∞} (hf : ∀ j, AEMeasurable (f j) μ)
    (hg : ∀ j, AEMeasurable (g j) μ) (hh : ∀ j, AEMeasurable (h j) μ)
    (hle : ∀ j x, h j x ≤ f j x + g j x) :
    eLpNorm (fun x ↦ eLpNorm (fun j ↦ h j x) q Measure.count) p μ ≤
      ENNReal.LpAddConst p * ENNReal.LpAddConst q *
        (eLpNorm (fun x ↦ eLpNorm (fun j ↦ f j x) q Measure.count) p μ +
         eLpNorm (fun x ↦ eLpNorm (fun j ↦ g j x) q Measure.count) p μ) := by
  let Ff : α → ℝ≥0∞ := fun x ↦ eLpNorm (fun j ↦ f j x) q Measure.count
  let Fg : α → ℝ≥0∞ := fun x ↦ eLpNorm (fun j ↦ g j x) q Measure.count
  calc eLpNorm (fun x ↦ eLpNorm (fun j ↦ h j x) q Measure.count) p μ
      ≤ eLpNorm (fun x ↦ ENNReal.LpAddConst q * (Ff x + Fg x)) p μ :=
        eLpNorm_mono_eNorm (aemeasurable_eLpNorm_count hh q).aestronglyMeasurable fun x ↦ by
          simp only [eNorm_eq_self]
          exact (eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun j ↦ by
            simpa only [eNorm_eq_self, Pi.add_apply] using hle j x).trans (eLpNorm_add_le' q)
    _ = ENNReal.LpAddConst q * eLpNorm (Ff + Fg) p μ :=
        eLpNorm_const_mul_ennreal ((aemeasurable_eLpNorm_count hf q).aestronglyMeasurable.add
          (aemeasurable_eLpNorm_count hg q).aestronglyMeasurable)
    _ ≤ ENNReal.LpAddConst q * (ENNReal.LpAddConst p * (eLpNorm Ff p μ + eLpNorm Fg p μ)) :=
        mul_le_mul_right (eLpNorm_add_le' p) _
    _ = ENNReal.LpAddConst p * ENNReal.LpAddConst q * (eLpNorm Ff p μ + eLpNorm Fg p μ) := by ring

private lemma eLpNorm_eLpNorm_count_diag_add_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ≥0∞} {f g h : ℕ → α → ℝ≥0∞} (hf : ∀ j, AEMeasurable (f j) μ)
    (hg : ∀ j, AEMeasurable (g j) μ) (hh : ∀ j, AEMeasurable (h j) μ)
    (hle : ∀ j x, h j x ≤ f j x + g j x) :
    eLpNorm (fun x ↦ eLpNorm (fun j ↦ h j x) q Measure.count) q μ ≤
      ENNReal.LpAddConst q * (eLpNorm (fun x ↦ eLpNorm (fun j ↦ f j x) q Measure.count) q μ +
        eLpNorm (fun x ↦ eLpNorm (fun j ↦ g j x) q Measure.count) q μ) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [eLpNorm_exponent_zero (aemeasurable_eLpNorm_count hh 0).aestronglyMeasurable]; exact zero_le
  rcases le_or_gt 1 q with hq1 | hq1
  · simpa [ENNReal.LpAddConst_of_one_le hq1] using
      eLpNorm_eLpNorm_count_add_le (p := q) (q := q) hf hg hh hle
  have hqtop : q ≠ ⊤ := (hq1.trans ENNReal.one_lt_top).ne
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hqr1 : q.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hq1.le
  have hsimp : ∀ (u : ℕ → α → ℝ≥0∞), (∀ j, AEMeasurable (u j) μ) →
      eLpNorm (fun x ↦ eLpNorm (fun j ↦ u j x) q Measure.count) q μ =
        (∫⁻ x, ∑' j : ℕ, u j x ^ q.toReal ∂μ) ^ q.toReal⁻¹ := fun u hu ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop
      (aemeasurable_eLpNorm_count hu q).aestronglyMeasurable, one_div]
    congr 1; exact lintegral_congr fun x ↦ by
      rw [eNorm_eq_self, eLpNorm_count_eq_tsum hq0 hqtop, one_div, ENNReal.rpow_inv_rpow hqr.ne']
  rw [hsimp h hh, hsimp f hf, hsimp g hg]
  refine (ENNReal.rpow_le_rpow ?_ (inv_nonneg.2 hqr.le)).trans
    (ENNReal.rpow_add_le_mul_rpow_add_rpow'' _ _)
  rw [← lintegral_add_left' (AEMeasurable.tsum fun j ↦ (hf j).pow_const _)]
  refine lintegral_mono fun x ↦ by
    rw [← tsum_add]
    exact tsum_le_tsum fun j ↦ (ENNReal.rpow_le_rpow (hle j x) hqr.le).trans
      (ENNReal.rpow_add_le_add_rpow _ _ hqr.le hqr1)

private lemma continuous_enorm_le_eLpNormEssSup_restrict_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ≥0∞} (hg : Continuous g) (x : E) {r : ℝ} (hr : 0 < r) :
    g x ≤ eLpNormEssSup g (volume.restrict (ball x r)) := by
  rw [eLpNormEssSup_eq_essSup_eNorm]; simp only [eNorm_eq_self]
  refine le_of_forall_lt fun c hc ↦ ?_
  by_contra hlt; push Not at hlt
  have hzero : (volume.restrict (ball x r)) {y | c < g y} = 0 :=
    measure_mono_null (fun y hy ↦ show ¬ g y ≤ essSup g (volume.restrict (ball x r)) from
      not_le.2 (hlt.trans_lt hy)) (ae_le_essSup (μ := volume.restrict (ball x r)) (f := g))
  have hpos : 0 < volume ({y | c < g y} ∩ ball x r) :=
    ((isOpen_lt continuous_const hg).inter isOpen_ball).measure_pos volume
      ⟨x, hc, mem_ball_self hr⟩
  rw [Measure.restrict_apply (isOpen_lt continuous_const hg).measurableSet] at hzero
  exact hpos.ne' hzero

end MeasureTheory

/-! ### Full-range Besov and Triebel–Lizorkin extended quasinorms -/

namespace TemperedDistribution

section Definitions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The full-range (`0 < p, q ≤ ∞`, `s ∈ ℝ`) extended inhomogeneous Besov quasinorm. -/
def eBesovNorm (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) (u : 𝓢'(E, F)) : ℝ≥0∞ :=
  eLpNorm (fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
    eLpNorm (lpBlockVal φ j u) p (volume : Measure E)) q Measure.count

/-- Unfolding `TemperedDistribution.eBesovNorm`. -/
theorem eBesovNorm_def (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) (u : 𝓢'(E, F)) :
    eBesovNorm φ s p q u = eLpNorm (fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
      eLpNorm (lpBlockVal φ j u) p (volume : Measure E)) q Measure.count := by rfl

/-- Full-range inhomogeneous Besov membership predicate `u ∈ B^s_{p,q}(E; F)`. -/
def MemBesovFull (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) (u : 𝓢'(E, F)) : Prop :=
  eBesovNorm φ s p q u < ⊤

@[simp, grind =]
theorem memBesovFull_iff (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) (u : 𝓢'(E, F)) :
    u.MemBesovFull φ s p q ↔ eBesovNorm φ s p q u < ⊤ := Iff.rfl

/-- The finite-`p` extended Triebel–Lizorkin quasinorm. -/
def eTriebelLizorkinFiniteNorm (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) (u : 𝓢'(E, F)) :
    ℝ≥0∞ :=
  eLpNorm (fun x : E ↦
    eLpNorm (fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) * ‖lpBlockVal φ j u x‖ₑ)
      q Measure.count) p (volume : Measure E)

/-- Unfolding `TemperedDistribution.eTriebelLizorkinFiniteNorm`. -/
theorem eTriebelLizorkinFiniteNorm_def (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞)
    (u : 𝓢'(E, F)) :
    eTriebelLizorkinFiniteNorm φ s p q u = eLpNorm (fun x : E ↦
      eLpNorm (fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) * ‖lpBlockVal φ j u x‖ₑ)
        q Measure.count) p (volume : Measure E) := by rfl

/-- The endpoint `p = ∞` extended Triebel–Lizorkin quasinorm (Carleson-ball supremum). -/
def eTriebelLizorkinInftyNorm (φ : ContDiffBump (0 : E)) (s : ℝ) (q : ℝ≥0∞) (u : 𝓢'(E, F)) :
    ℝ≥0∞ :=
  ⨆ (x : E) (J : ℤ),
    ENNReal.ofReal ((2 : ℝ) ^ ((J : ℝ) * (Module.finrank ℝ E : ℝ) / q.toReal)) *
      eLpNorm (fun y : E ↦ eLpNorm (fun j : ℕ ↦ if J.toNat ≤ j then
        ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) * ‖lpBlockVal φ j u y‖ₑ else 0) q Measure.count)
        q (volume.restrict (ball x ((2 : ℝ) ^ (-J))))

/-- Unfolding `TemperedDistribution.eTriebelLizorkinInftyNorm`. -/
theorem eTriebelLizorkinInftyNorm_def (φ : ContDiffBump (0 : E)) (s : ℝ) (q : ℝ≥0∞)
    (u : 𝓢'(E, F)) :
    eTriebelLizorkinInftyNorm φ s q u = ⨆ (x : E) (J : ℤ),
      ENNReal.ofReal ((2 : ℝ) ^ ((J : ℝ) * (Module.finrank ℝ E : ℝ) / q.toReal)) *
        eLpNorm (fun y : E ↦ eLpNorm (fun j : ℕ ↦ if J.toNat ≤ j then
          ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) * ‖lpBlockVal φ j u y‖ₑ else 0) q Measure.count)
          q (volume.restrict (ball x ((2 : ℝ) ^ (-J)))) := by rfl

/-- The full-range (`0 < p, q ≤ ∞`, `s ∈ ℝ`) extended inhomogeneous Triebel–Lizorkin quasinorm. -/
def eTriebelLizorkinNorm (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) (u : 𝓢'(E, F)) : ℝ≥0∞ :=
  if p = ⊤ then eTriebelLizorkinInftyNorm φ s q u else eTriebelLizorkinFiniteNorm φ s p q u

/-- Unfolding `TemperedDistribution.eTriebelLizorkinNorm`. -/
theorem eTriebelLizorkinNorm_def (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) (u : 𝓢'(E, F)) :
    eTriebelLizorkinNorm φ s p q u = if p = ⊤ then eTriebelLizorkinInftyNorm φ s q u
      else eTriebelLizorkinFiniteNorm φ s p q u := by rfl

@[simp] theorem eTriebelLizorkinNorm_top (φ : ContDiffBump (0 : E)) (s : ℝ) (q : ℝ≥0∞)
    (u : 𝓢'(E, F)) : eTriebelLizorkinNorm φ s ⊤ q u = eTriebelLizorkinInftyNorm φ s q u := by
  simp [eTriebelLizorkinNorm]

/-- At `p < ∞`, `eTriebelLizorkinNorm` reduces to `eTriebelLizorkinFiniteNorm`. -/
theorem eTriebelLizorkinNorm_of_ne_top (φ : ContDiffBump (0 : E)) (s : ℝ) {p : ℝ≥0∞} (hp : p ≠ ⊤)
    (q : ℝ≥0∞) (u : 𝓢'(E, F)) :
    eTriebelLizorkinNorm φ s p q u = eTriebelLizorkinFiniteNorm φ s p q u := by
  simp [eTriebelLizorkinNorm, hp]

/-- Full-range inhomogeneous Triebel–Lizorkin membership predicate `u ∈ F^s_{p,q}(E; F)`. -/
def MemTriebelLizorkin (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) (u : 𝓢'(E, F)) : Prop :=
  eTriebelLizorkinNorm φ s p q u < ⊤

@[simp, grind =]
theorem memTriebelLizorkin_iff (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) (u : 𝓢'(E, F)) :
    u.MemTriebelLizorkin φ s p q ↔ eTriebelLizorkinNorm φ s p q u < ⊤ := Iff.rfl

end Definitions

/-! ### Basic properties of full-range Besov and Triebel–Lizorkin quasinorms -/

section BasicProperties

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

private lemma aemeasurable_weighted_block (φ : ContDiffBump (0 : E)) (s : ℝ) (u : 𝓢'(E, F))
    (μ : Measure E) (j : ℕ) :
    AEMeasurable (fun x : E ↦ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) * ‖lpBlockVal φ j u x‖ₑ)
      μ := (continuous_lpBlockVal φ j u).eNorm.aemeasurable.const_mul _

private lemma aemeasurable_trunc_weighted_block (φ : ContDiffBump (0 : E)) (s : ℝ) (J : ℤ)
    (u : 𝓢'(E, F)) (μ : Measure E) (j : ℕ) :
    AEMeasurable (fun y : E ↦ if J.toNat ≤ j then
      ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) * ‖lpBlockVal φ j u y‖ₑ else 0) μ := by
  split_ifs
  · exact aemeasurable_weighted_block φ s u μ j
  · exact aemeasurable_const

@[simp]
theorem eBesovNorm_zero (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) :
    eBesovNorm φ s p q (0 : 𝓢'(E, F)) = 0 := by
  rw [eBesovNorm_def, show (fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
      eLpNorm (lpBlockVal φ j (0 : 𝓢'(E, F))) p (volume : Measure E)) = 0 from funext fun j ↦ by
    simp [show lpBlockVal φ j (0 : 𝓢'(E, F)) = 0 from funext (lpBlockVal_zero φ j)]]
  exact eLpNorm_zero

/-- Positive homogeneity of the full-range Besov extended quasinorm. -/
theorem eBesovNorm_smul (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) (c : ℂ) (u : 𝓢'(E, F)) :
    eBesovNorm φ s p q (c • u) = ‖c‖ₑ * eBesovNorm φ s p q u := by
  rw [eBesovNorm_def, eBesovNorm_def, show (fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
      eLpNorm (lpBlockVal φ j (c • u)) p (volume : Measure E)) =
      fun j : ℕ ↦ ‖c‖ₑ * (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
        eLpNorm (lpBlockVal φ j u) p (volume : Measure E)) from funext fun j ↦ by
    rw [show lpBlockVal φ j (c • u) = c • lpBlockVal φ j u from funext (lpBlockVal_smul φ j c u),
      eLpNorm_const_smul]; ring, eLpNorm_const_mul_count]

@[simp] theorem eBesovNorm_neg (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) (u : 𝓢'(E, F)) :
    eBesovNorm φ s p q (-u) = eBesovNorm φ s p q u := by
  simpa using eBesovNorm_smul φ s p q (-1) u

/-- Quasi-triangle inequality for the full-range Besov extended quasinorm (`0 ≤ p, q ≤ ∞`). -/
theorem eBesovNorm_add_le (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) (u v : 𝓢'(E, F)) :
    eBesovNorm φ s p q (u + v) ≤ ENNReal.LpAddConst q * ENNReal.LpAddConst p *
      (eBesovNorm φ s p q u + eBesovNorm φ s p q v) := by
  rw [eBesovNorm_def, eBesovNorm_def, eBesovNorm_def]
  let a : ℕ → ℝ≥0∞ := fun j ↦
    ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) * eLpNorm (lpBlockVal φ j u) p (volume : Measure E)
  let b : ℕ → ℝ≥0∞ := fun j ↦
    ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) * eLpNorm (lpBlockVal φ j v) p (volume : Measure E)
  calc eLpNorm (fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
          eLpNorm (lpBlockVal φ j (u + v)) p (volume : Measure E)) q Measure.count
      ≤ eLpNorm (fun j : ℕ ↦ ENNReal.LpAddConst p * (a j + b j)) q Measure.count :=
        eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun j ↦ by
          simp only [eNorm_eq_self]
          rw [show lpBlockVal φ j (u + v) = lpBlockVal φ j u + lpBlockVal φ j v from
            funext (lpBlockVal_add φ j u v)]
          exact (mul_le_mul_right (eLpNorm_add_le' p) _).trans_eq (by dsimp only [a, b]; ring)
    _ = ENNReal.LpAddConst p * eLpNorm (a + b) q Measure.count := eLpNorm_const_mul_count _ _ _
    _ ≤ ENNReal.LpAddConst p * (ENNReal.LpAddConst q * (eLpNorm a q Measure.count +
          eLpNorm b q Measure.count)) := mul_le_mul_right (eLpNorm_add_le' q) _
    _ = ENNReal.LpAddConst q * ENNReal.LpAddConst p *
          (eLpNorm a q Measure.count + eLpNorm b q Measure.count) := by ring

/-- Exact spatial translation invariance of the full-range Besov extended quasinorm. -/
theorem eBesovNorm_translateCLM (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) (x₀ : E)
    (u : 𝓢'(E, F)) : eBesovNorm φ s p q (translateCLM F x₀ u) = eBesovNorm φ s p q u := by
  rw [eBesovNorm_def, eBesovNorm_def]; congr 1; funext j; congr 1
  rw [show lpBlockVal φ j (translateCLM F x₀ u) = (lpBlockVal φ j u) ∘ (· + x₀) from
    funext (lpBlockVal_translateCLM φ j x₀ u)]
  exact eLpNorm_comp_measurePreserving (continuous_lpBlockVal φ j u).aestronglyMeasurable
    (measurePreserving_add_right volume x₀)

theorem MemBesovFull.zero {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} :
    (0 : 𝓢'(E, F)).MemBesovFull φ s p q := by simp [MemBesovFull]

theorem MemBesovFull.add {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} {u v : 𝓢'(E, F)}
    (hu : u.MemBesovFull φ s p q) (hv : v.MemBesovFull φ s p q) :
    (u + v).MemBesovFull φ s p q := (eBesovNorm_add_le φ s p q u v).trans_lt <|
  ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top q)
    (ENNReal.LpAddConst_lt_top p)) (ENNReal.add_lt_top.2 ⟨hu, hv⟩)

theorem MemBesovFull.smul {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} {u : 𝓢'(E, F)}
    (hu : u.MemBesovFull φ s p q) (c : ℂ) : (c • u).MemBesovFull φ s p q := by
  rw [memBesovFull_iff, eBesovNorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hu

theorem MemBesovFull.neg {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} {u : 𝓢'(E, F)}
    (hu : u.MemBesovFull φ s p q) : (-u).MemBesovFull φ s p q := by simpa using hu.smul (-1)

theorem MemBesovFull.sub {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} {u v : 𝓢'(E, F)}
    (hu : u.MemBesovFull φ s p q) (hv : v.MemBesovFull φ s p q) :
    (u - v).MemBesovFull φ s p q := by simpa [sub_eq_add_neg] using hu.add hv.neg

@[simp]
theorem eTriebelLizorkinNorm_zero (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) :
    eTriebelLizorkinNorm φ s p q (0 : 𝓢'(E, F)) = 0 := by
  by_cases hp : p = ⊤ <;>
    simp [eTriebelLizorkinNorm, eTriebelLizorkinInftyNorm, eTriebelLizorkinFiniteNorm, hp]

/-- Positive homogeneity of the full-range Triebel–Lizorkin extended quasinorm. -/
theorem eTriebelLizorkinNorm_smul (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) (c : ℂ)
    (u : 𝓢'(E, F)) :
    eTriebelLizorkinNorm φ s p q (c • u) = ‖c‖ₑ * eTriebelLizorkinNorm φ s p q u := by
  by_cases hp : p = ⊤
  · subst hp
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    rw [eTriebelLizorkinNorm_top, eTriebelLizorkinNorm_top, eTriebelLizorkinInftyNorm_def,
      eTriebelLizorkinInftyNorm_def]
    simp_rw [ENNReal.mul_iSup]
    refine iSup_congr fun x ↦ iSup_congr fun J ↦ ?_
    rw [show (fun y : E ↦ eLpNorm (fun j : ℕ ↦ if J.toNat ≤ j then
        ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) * ‖lpBlockVal φ j (c • u) y‖ₑ else 0)
        q Measure.count) = fun y : E ↦ ‖c‖ₑ * eLpNorm (fun j : ℕ ↦ if J.toNat ≤ j then
          ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) * ‖lpBlockVal φ j u y‖ₑ else 0)
          q Measure.count from funext fun y ↦ by
        rw [← eLpNorm_const_mul_count]; congr 1; funext j
        split_ifs
        · rw [lpBlockVal_smul, eNorm_smul]; ring
        · simp,
      eLpNorm_const_mul_ennreal (aemeasurable_eLpNorm_count
        (aemeasurable_trunc_weighted_block φ s J u _) q).aestronglyMeasurable]; ring
  · rw [eTriebelLizorkinNorm_of_ne_top _ _ hp, eTriebelLizorkinNorm_of_ne_top _ _ hp,
      eTriebelLizorkinFiniteNorm_def, eTriebelLizorkinFiniteNorm_def,
      show (fun x : E ↦ eLpNorm (fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
        ‖lpBlockVal φ j (c • u) x‖ₑ) q Measure.count) =
        fun x : E ↦ ‖c‖ₑ * eLpNorm (fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
          ‖lpBlockVal φ j u x‖ₑ) q Measure.count from funext fun x ↦ by
        rw [← eLpNorm_const_mul_count]; congr 1; funext j; rw [lpBlockVal_smul, eNorm_smul]; ring]
    exact eLpNorm_const_mul_ennreal
      (aemeasurable_eLpNorm_count (aemeasurable_weighted_block φ s u volume) q).aestronglyMeasurable

@[simp] theorem eTriebelLizorkinNorm_neg (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞)
    (u : 𝓢'(E, F)) : eTriebelLizorkinNorm φ s p q (-u) = eTriebelLizorkinNorm φ s p q u := by
  simpa using eTriebelLizorkinNorm_smul φ s p q (-1) u

/-- Quasi-triangle inequality for the full-range Triebel–Lizorkin extended quasinorm. -/
theorem eTriebelLizorkinNorm_add_le (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞)
    (u v : 𝓢'(E, F)) :
    eTriebelLizorkinNorm φ s p q (u + v) ≤ ENNReal.LpAddConst p * ENNReal.LpAddConst q *
      (eTriebelLizorkinNorm φ s p q u + eTriebelLizorkinNorm φ s p q v) := by
  by_cases hp : p = ⊤
  · subst hp
    rw [eTriebelLizorkinNorm_top, eTriebelLizorkinNorm_top, eTriebelLizorkinNorm_top,
      ENNReal.LpAddConst_of_one_le le_top, one_mul, eTriebelLizorkinInftyNorm_def]
    refine iSup_le fun x ↦ iSup_le fun J ↦ ?_
    let μ : Measure E := volume.restrict (ball x ((2 : ℝ) ^ (-J)))
    let cJ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ ((J : ℝ) * (Module.finrank ℝ E : ℝ) / q.toReal))
    let N : 𝓢'(E, F) → ℝ≥0∞ := fun w ↦ eLpNorm (fun y : E ↦ eLpNorm (fun j : ℕ ↦ if J.toNat ≤ j
      then ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) * ‖lpBlockVal φ j w y‖ₑ else 0)
      q Measure.count) q μ
    have hdiag : N (u + v) ≤ ENNReal.LpAddConst q * (N u + N v) :=
      eLpNorm_eLpNorm_count_diag_add_le (aemeasurable_trunc_weighted_block φ s J u μ)
        (aemeasurable_trunc_weighted_block φ s J v μ)
        (aemeasurable_trunc_weighted_block φ s J (u + v) μ) fun j y ↦ by
          split_ifs
          · rw [lpBlockVal_add, ← mul_add]; exact mul_le_mul_right (eNorm_add_le _ _) _
          · simp
    have hle : ∀ w : 𝓢'(E, F), cJ * N w ≤ eTriebelLizorkinInftyNorm φ s q w :=
      fun _ ↦ le_iSup_of_le x (le_iSup_of_le J le_rfl)
    calc cJ * N (u + v) ≤ cJ * (ENNReal.LpAddConst q * (N u + N v)) := mul_le_mul_right hdiag _
      _ = ENNReal.LpAddConst q * (cJ * N u + cJ * N v) := by ring
      _ ≤ ENNReal.LpAddConst q * (eTriebelLizorkinInftyNorm φ s q u +
            eTriebelLizorkinInftyNorm φ s q v) := mul_le_mul_right (add_le_add (hle u) (hle v)) _
  · rw [eTriebelLizorkinNorm_of_ne_top _ _ hp, eTriebelLizorkinNorm_of_ne_top _ _ hp,
      eTriebelLizorkinNorm_of_ne_top _ _ hp, eTriebelLizorkinFiniteNorm_def,
      eTriebelLizorkinFiniteNorm_def, eTriebelLizorkinFiniteNorm_def]
    exact eLpNorm_eLpNorm_count_add_le (aemeasurable_weighted_block φ s u volume)
      (aemeasurable_weighted_block φ s v volume) (aemeasurable_weighted_block φ s (u + v) volume)
      fun j x ↦ by rw [lpBlockVal_add, ← mul_add]; exact mul_le_mul_right (eNorm_add_le _ _) _

/-- Exact spatial translation invariance of the full-range Triebel–Lizorkin extended quasinorm. -/
theorem eTriebelLizorkinNorm_translateCLM (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞)
    (x₀ : E) (u : 𝓢'(E, F)) :
    eTriebelLizorkinNorm φ s p q (translateCLM F x₀ u) = eTriebelLizorkinNorm φ s p q u := by
  by_cases hp : p = ⊤
  · subst hp
    rw [eTriebelLizorkinNorm_top, eTriebelLizorkinNorm_top, eTriebelLizorkinInftyNorm_def,
      eTriebelLizorkinInftyNorm_def]
    refine (Equiv.addRight x₀).iSup_congr fun x ↦ iSup_congr fun J ↦ congrArg _ ?_
    have hpre : (· + x₀) ⁻¹' ball (x + x₀) ((2 : ℝ) ^ (-J)) = ball x ((2 : ℝ) ^ (-J)) := by
      ext y; simp [Metric.mem_ball, dist_eq_norm]
    have hmp : MeasurePreserving (· + x₀) (volume.restrict (ball x ((2 : ℝ) ^ (-J))))
        (volume.restrict (ball (x + x₀) ((2 : ℝ) ^ (-J)))) :=
      hpre ▸ (measurePreserving_add_right volume x₀).restrict_preimage measurableSet_ball
    rw [show (fun y : E ↦ eLpNorm (fun j : ℕ ↦ if J.toNat ≤ j then
          ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) * ‖lpBlockVal φ j (translateCLM F x₀ u) y‖ₑ
        else 0) q Measure.count) = (fun y : E ↦ eLpNorm (fun j : ℕ ↦ if J.toNat ≤ j then
          ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) * ‖lpBlockVal φ j u y‖ₑ else 0)
          q Measure.count) ∘ (· + x₀) from
      funext fun y ↦ by simp only [Function.comp_apply, lpBlockVal_translateCLM]]
    exact (eLpNorm_comp_measurePreserving (aemeasurable_eLpNorm_count
      (aemeasurable_trunc_weighted_block φ s J u _) q).aestronglyMeasurable hmp).symm
  · rw [eTriebelLizorkinNorm_of_ne_top _ _ hp, eTriebelLizorkinNorm_of_ne_top _ _ hp,
      eTriebelLizorkinFiniteNorm_def, eTriebelLizorkinFiniteNorm_def,
      show (fun x : E ↦ eLpNorm (fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
        ‖lpBlockVal φ j (translateCLM F x₀ u) x‖ₑ) q Measure.count) =
        (fun x : E ↦ eLpNorm (fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
          ‖lpBlockVal φ j u x‖ₑ) q Measure.count) ∘ (· + x₀) from
      funext fun x ↦ by simp only [Function.comp_apply, lpBlockVal_translateCLM]]
    exact eLpNorm_comp_measurePreserving (aemeasurable_eLpNorm_count
      (aemeasurable_weighted_block φ s u volume) q).aestronglyMeasurable
      (measurePreserving_add_right volume x₀)

theorem MemTriebelLizorkin.zero {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} :
    (0 : 𝓢'(E, F)).MemTriebelLizorkin φ s p q := by simp [MemTriebelLizorkin]

theorem MemTriebelLizorkin.add {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞}
    {u v : 𝓢'(E, F)} (hu : u.MemTriebelLizorkin φ s p q) (hv : v.MemTriebelLizorkin φ s p q) :
    (u + v).MemTriebelLizorkin φ s p q := (eTriebelLizorkinNorm_add_le φ s p q u v).trans_lt <|
  ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top p)
    (ENNReal.LpAddConst_lt_top q)) (ENNReal.add_lt_top.2 ⟨hu, hv⟩)

theorem MemTriebelLizorkin.smul {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞}
    {u : 𝓢'(E, F)} (hu : u.MemTriebelLizorkin φ s p q) (c : ℂ) :
    (c • u).MemTriebelLizorkin φ s p q := by
  rw [memTriebelLizorkin_iff, eTriebelLizorkinNorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hu

theorem MemTriebelLizorkin.neg {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞}
    {u : 𝓢'(E, F)} (hu : u.MemTriebelLizorkin φ s p q) : (-u).MemTriebelLizorkin φ s p q := by
  simpa using hu.smul (-1)

theorem MemTriebelLizorkin.sub {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞}
    {u v : 𝓢'(E, F)} (hu : u.MemTriebelLizorkin φ s p q) (hv : v.MemTriebelLizorkin φ s p q) :
    (u - v).MemTriebelLizorkin φ s p q := by simpa [sub_eq_add_neg] using hu.add hv.neg

/-- At `q = ∞`, `eTriebelLizorkinInftyNorm φ s ⊤ u` coincides with `eBesovNorm φ s ⊤ ⊤ u`. -/
theorem eTriebelLizorkinInftyNorm_top_eq_eBesovNorm (φ : ContDiffBump (0 : E)) (s : ℝ)
    (u : 𝓢'(E, F)) : eTriebelLizorkinInftyNorm φ s ⊤ u = eBesovNorm φ s ⊤ ⊤ u := by
  rw [eTriebelLizorkinInftyNorm_def, eBesovNorm_def, eLpNorm_count_top]
  apply le_antisymm
  · refine iSup_le fun x ↦ iSup_le fun J ↦ ?_
    simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    rw [eLpNorm_exponent_top (aemeasurable_eLpNorm_count
      (aemeasurable_trunc_weighted_block φ s J u _) ⊤).aestronglyMeasurable,
      eLpNormEssSup_eq_essSup_eNorm]
    refine essSup_le_of_ae_le _ ?_
    have hae : ∀ᵐ y ∂(volume : Measure E), ∀ j : ℕ,
        ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) * ‖lpBlockVal φ j u y‖ₑ ≤
          ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) * eLpNorm (lpBlockVal φ j u) ⊤ volume :=
      ae_all_iff.2 fun j ↦ by
        rw [eLpNorm_exponent_top (continuous_lpBlockVal φ j u).aestronglyMeasurable]
        exact (ae_le_eLpNormEssSup (f := lpBlockVal φ j u) (μ := volume)).mono fun y hy ↦
          mul_le_mul_right hy _
    filter_upwards [ae_restrict_of_ae hae] with y hy
    rw [eNorm_eq_self, eLpNorm_count_top]
    refine iSup_le fun j ↦ ?_
    split_ifs
    · exact (hy j).trans (le_iSup (fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * s)) *
        eLpNorm (lpBlockVal φ k u) ⊤ volume) j)
    · exact zero_le
  · refine iSup_le fun j ↦ ?_
    rw [eLpNorm_exponent_top (continuous_lpBlockVal φ j u).aestronglyMeasurable,
      eLpNormEssSup_eq_essSup_eNorm, ← ENNReal.essSup_const_mul]
    refine essSup_le_of_ae_le _ (Eventually.of_forall fun x ↦ ?_)
    have hcont : Continuous (fun y ↦ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
        ‖lpBlockVal φ j u y‖ₑ) :=
      (ENNReal.continuous_ofReal.comp ((continuous_const (y := (2 : ℝ) ^ ((j : ℝ) * s))).mul
        (continuous_lpBlockVal φ j u).norm)).congr fun y ↦ by
        simp only [Function.comp_apply, Pi.mul_apply]
        rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
    refine (continuous_enorm_le_eLpNormEssSup_restrict_ball hcont x (r := (2 : ℝ) ^ (-(0 : ℤ)))
      (by norm_num)).trans (le_trans ?_ (le_iSup_of_le x (le_iSup_of_le (0 : ℤ) le_rfl)))
    simp only [Int.cast_zero, zero_mul, ENNReal.toReal_top, div_zero, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul, Int.toNat_zero, zero_le, ↓reduceIte]
    rw [eLpNorm_exponent_top (aemeasurable_eLpNorm_count
      (aemeasurable_weighted_block φ s u _) ⊤).aestronglyMeasurable]
    refine essSup_mono_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [eNorm_eq_self, eNorm_eq_self, eLpNorm_count_top]
    exact le_iSup (fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * s)) * ‖lpBlockVal φ k u y‖ₑ) j

/-- **Diagonal identity**: `F^s_{p,p} = B^s_{p,p}` identically for every `p ∈ [0, ∞]`. -/
theorem eTriebelLizorkinNorm_diag_eq_eBesovNorm (φ : ContDiffBump (0 : E)) (s : ℝ) (p : ℝ≥0∞)
    (u : 𝓢'(E, F)) : eTriebelLizorkinNorm φ s p p u = eBesovNorm φ s p p u := by
  rcases eq_or_ne p ⊤ with rfl | hptop
  · rw [eTriebelLizorkinNorm_top]; exact eTriebelLizorkinInftyNorm_top_eq_eBesovNorm φ s u
  rw [eTriebelLizorkinNorm_of_ne_top _ _ hptop, eTriebelLizorkinFiniteNorm_def, eBesovNorm_def]
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [eLpNorm_exponent_zero (aemeasurable_eLpNorm_count
        (aemeasurable_weighted_block φ s u volume) 0).aestronglyMeasurable,
      eLpNorm_exponent_zero Measurable.of_discrete.aestronglyMeasurable]
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
      (aemeasurable_eLpNorm_count (aemeasurable_weighted_block φ s u volume)
        p).aestronglyMeasurable, eLpNorm_count_eq_tsum hp0 hptop]
  congr 1
  calc ∫⁻ x, ‖eLpNorm (fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
          ‖lpBlockVal φ j u x‖ₑ) p Measure.count‖ₑ ^ p.toReal
      = ∫⁻ x, ∑' j : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
          ‖lpBlockVal φ j u x‖ₑ) ^ p.toReal := lintegral_congr fun x ↦ by
        rw [eNorm_eq_self, eLpNorm_count_eq_tsum hp0 hptop, one_div, ENNReal.rpow_inv_rpow hpr.ne']
    _ = ∑' j : ℕ, ∫⁻ x, (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
          ‖lpBlockVal φ j u x‖ₑ) ^ p.toReal :=
        lintegral_tsum fun j ↦ (aemeasurable_weighted_block φ s u volume j).pow_const p.toReal
    _ = ∑' j : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
          eLpNorm (lpBlockVal φ j u) p (volume : Measure E)) ^ p.toReal := tsum_congr fun j ↦ by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
            (continuous_lpBlockVal φ j u).aestronglyMeasurable,
          ENNReal.mul_rpow_of_nonneg _ _ hpr.le, one_div, ENNReal.rpow_inv_rpow hpr.ne',
          ← lintegral_const_mul'' _ ((continuous_lpBlockVal φ j u).eNorm.aemeasurable.pow_const _)]
        exact lintegral_congr fun x ↦ ENNReal.mul_rpow_of_nonneg _ _ hpr.le

end BasicProperties

/-! ### Bridge to `TauCeti`'s Banach-space Besov spaces and nontriviality -/

section TauCetiBridgeAndNontriviality

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private lemma eBesovNorm_eq_of_blocks {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] {u : 𝓢'(E, F)} {f : ℕ → Lp F p (volume : Measure E)}
    (hf : ∀ j, littlewoodPaleyBlock F φ j u = f j) :
    eBesovNorm φ s p q u =
      eLpNorm (fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (s * j) * ‖f j‖)) q Measure.count := by
  rw [eBesovNorm_def]; congr 1; funext j
  rw [eLpNorm_congr_ae (lpBlockVal_ae_eq_of_littlewoodPaleyBlock_eq φ j (hf j)), ← Lp.eNorm_def,
    ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), mul_comm (j : ℝ) s]

/-- For `u : TauCeti.BesovSpace F φ s p q` (`1 ≤ p, q ≤ ∞`), `eBesovNorm` equals `‖u‖ₑ`. -/
theorem eBesovNorm_eq_enorm_besovSpace {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : TauCeti.BesovSpace F φ s p q) :
    eBesovNorm φ s p q u.toDistr = ENNReal.ofReal ‖u‖ := by
  rw [eBesovNorm_eq_of_blocks fun j ↦ (u.coe_block j).symm]
  rcases eq_or_ne q ⊤ with rfl | hqtop
  · rw [eLpNorm_count_top, TauCeti.BesovSpace.norm_eq_ciSup]
    have hbdd : BddAbove (Set.range fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * ‖u.block j‖) :=
      ⟨‖u‖, by rintro _ ⟨j, rfl⟩; exact u.rpow_mul_norm_block_le j⟩
    have hfin : (⨆ j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (s * j) * ‖u.block j‖)) ≠ ⊤ :=
      ((iSup_le fun j ↦ ENNReal.ofReal_le_ofReal (u.rpow_mul_norm_block_le j)).trans_lt
        ENNReal.ofReal_lt_top).ne
    refine le_antisymm (iSup_le fun j ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd j)) ?_
    rw [ENNReal.ofReal_le_iff_le_toReal hfin]
    exact ciSup_le fun j ↦ (ENNReal.ofReal_le_iff_le_toReal hfin).1
      (le_iSup (fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (s * k) * ‖u.block k‖)) j)
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    rw [eLpNorm_count_eq_tsum hq0 hqtop, TauCeti.BesovSpace.norm_eq_tsum_rpow hqtop]
    have hsum : Summable (fun j : ℕ ↦ ((2 : ℝ) ^ (s * j) * ‖u.block j‖) ^ q.toReal) := by
      simpa [TauCeti.BesovSpace.norm_weightedBlocks_apply] using
        (lp.memℓp u.weightedBlocks).summable hqr
    rw [← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity) (by positivity),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
    congr 1; exact tsum_congr fun j ↦ ENNReal.ofReal_rpow_of_nonneg (by positivity) hqr.le

/-- Any distribution satisfying `TauCeti`'s `TemperedDistribution.MemBesov` belongs to
`MemBesovFull`. -/
theorem memBesovFull_of_memBesov {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] {u : 𝓢'(E, F)} (hu : u.MemBesov φ s p q) : u.MemBesovFull φ s p q := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [memBesovFull_iff, eBesovNorm_def,
      eLpNorm_exponent_zero Measurable.of_discrete.aestronglyMeasurable]
    exact ENNReal.zero_lt_top
  obtain ⟨f, hf, hmem⟩ := memBesov_iff.1 hu
  rw [memBesovFull_iff, eBesovNorm_eq_of_blocks hf]
  rcases eq_or_ne q ⊤ with rfl | hqtop
  · rw [eLpNorm_count_top]; obtain ⟨C, hC⟩ := memℓp_infty_iff.1 hmem
    refine (iSup_le fun j ↦ ENNReal.ofReal_le_ofReal (q := C) ?_).trans_lt ENNReal.ofReal_lt_top
    have hj := hC ⟨j, rfl⟩; dsimp only at hj; rwa [Real.norm_of_nonneg (by positivity)] at hj
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    rw [eLpNorm_count_eq_tsum hq0 hqtop, ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hqr)]
    have hsum : Summable (fun j : ℕ ↦ ((2 : ℝ) ^ (s * j) * ‖f j‖) ^ q.toReal) :=
      ((memℓp_gen_iff hqr).1 hmem).congr fun j ↦ by rw [Real.norm_of_nonneg (by positivity)]
    rw [show (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (s * j) * ‖f j‖) ^ q.toReal) =
        ENNReal.ofReal (∑' j : ℕ, ((2 : ℝ) ^ (s * j) * ‖f j‖) ^ q.toReal) by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
      exact tsum_congr fun _ ↦ ENNReal.ofReal_rpow_of_nonneg (by positivity) hqr.le]
    exact ENNReal.ofReal_lt_top

private lemma exists_lowFreq_schwartz [Nontrivial F] (φ : ContDiffBump (0 : E)) :
    ∃ f : 𝓢(E, F), (∃ x₀ : E, f x₀ ≠ 0) ∧
      ∀ k x, lpBlockVal φ k (f : 𝓢'(E, F)) x = if k = 0 then f x else 0 := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  let χ : ContDiffBump (0 : E) := ⟨φ.rIn / 2, φ.rIn, half_pos φ.rIn_pos, half_lt_self φ.rIn_pos⟩
  have hχc : HasCompactSupport (fun ξ : E ↦ χ ξ • v₀) := χ.hasCompactSupport.smul_right
  let g : 𝓢(E, F) := hχc.toSchwartzMap (χ.contDiff.smul contDiff_const)
  let f : 𝓢(E, F) := 𝓕⁻ g
  have hf_ne : ∃ x₀ : E, f x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hf0 : f = 0 := SchwartzMap.ext hall
    have hg0 : g = 0 := (FourierTransform.fourier_fourierInv_eq g).symm.trans <| by
      change 𝓕 f = 0; rw [hf0, FourierTransform.fourier_zero]
    have h0 : g 0 = v₀ := by
      change χ 0 • v₀ = v₀
      rw [χ.one_of_mem_closedBall (mem_closedBall_self (half_pos φ.rIn_pos).le), one_smul]
    rw [hg0, zero_apply] at h0; exact hv₀ h0.symm
  refine ⟨f, hf_ne, fun k x ↦ ?_⟩
  rw [lpBlockVal_toTemperedDistribution_schwartz_eq_multiplier,
    SchwartzMap.fourierMultiplierCLM_apply]
  have hsm : SchwartzMap.smulLeftCLM F (φ.lpSymbol k : E → ℂ) (𝓕 f) = if k = 0 then g else 0 := by
    ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply (φ.lpSymbol k).hasTemperateGrowth,
      show 𝓕 f = g from FourierTransform.fourier_fourierInv_eq g, ContDiffBump.lpSymbol_apply]
    change (φ.inhomogeneousLittlewoodPaley k ξ : ℂ) • (χ ξ • v₀) = _
    by_cases hξ : ‖ξ‖ ≤ φ.rIn
    · rcases k with _ | k
      · have h1 : φ.inhomogeneousLittlewoodPaley 0 ξ = 1 := by
          simpa using φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hξ)
        simp [h1]; rfl
      · simp [φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le
          (hξ.trans (le_mul_of_one_le_left φ.rIn_pos.le (one_le_pow₀ one_le_two)))]
    · have h0 : χ ξ = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact (not_le.1 hξ).le)
      split_ifs <;> simp [h0, g]
  rw [hsm]; split_ifs
  · rfl
  · rw [FourierTransform.fourierInv_zero, zero_apply]

omit [NormedSpace ℂ F] [CompleteSpace F] in
private lemma eLpNorm_pos_of_continuous_ne_zero {g : E → F} (hg : Continuous g) {x₀ : E}
    (hx₀ : g x₀ ≠ 0) {p : ℝ≥0∞} (hp : p ≠ 0) {r : ℝ} (hr : 0 < r) :
    0 < eLpNorm g p (volume.restrict (ball x₀ r)) := by
  by_contra h0; push Not at h0
  have hae : g =ᵐ[volume.restrict (ball x₀ r)] 0 :=
    (eLpNorm_eq_zero_iff hp).1 (le_antisymm h0 zero_le)
  have hpos : 0 < volume ({x | g x ≠ 0} ∩ ball x₀ r) :=
    ((isOpen_ne_fun hg continuous_const).inter isOpen_ball).measure_pos volume
      ⟨x₀, hx₀, mem_ball_self hr⟩
  have hnull : (volume.restrict (ball x₀ r)) {x | g x ≠ 0} = 0 := by
    simpa [Filter.EventuallyEq, ae_iff] using hae
  rw [Measure.restrict_apply (isOpen_ne_fun hg continuous_const).measurableSet] at hnull
  exact hpos.ne' hnull

private lemma eLpNorm_count_single_zero (c : ℝ≥0∞) {q : ℝ≥0∞} (hq : q ≠ 0) :
    eLpNorm (fun j : ℕ ↦ if j = 0 then c else 0) q Measure.count = c := by
  rcases eq_or_ne q ⊤ with rfl | hqtop
  · rw [eLpNorm_count_top]
    exact le_antisymm (iSup_le fun j ↦ by split_ifs <;> simp) (le_iSup_of_le 0 (by simp))
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq hqtop
    rw [eLpNorm_count_eq_tsum hq hqtop, tsum_eq_single 0 (fun j hj ↦ by
      simp [hj, ENNReal.zero_rpow_of_pos hqr])]
    simp [one_div, ENNReal.rpow_rpow_inv hqr.ne']

/-- Concrete nontriviality of full-range Besov spaces (`0 < p, q ≤ ∞`). -/
theorem exists_schwartz_eBesovNorm_pos_and_lt_top [Nontrivial F] (φ : ContDiffBump (0 : E))
    (s : ℝ) {p q : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ f : 𝓢(E, F), 0 < eBesovNorm φ s p q (f : 𝓢'(E, F)) ∧
      (f : 𝓢'(E, F)).MemBesovFull φ s p q := by
  obtain ⟨f, ⟨x₀, hx₀⟩, hblk⟩ := exists_lowFreq_schwartz (F := F) φ
  have heq : eBesovNorm φ s p q (f : 𝓢'(E, F)) = eLpNorm f p (volume : Measure E) := by
    rw [eBesovNorm_def, show (fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
        eLpNorm (lpBlockVal φ j (f : 𝓢'(E, F))) p (volume : Measure E)) =
        fun j : ℕ ↦ if j = 0 then eLpNorm f p (volume : Measure E) else 0 from funext fun j ↦ by
      rcases j with _ | j
      · simp [show lpBlockVal φ 0 (f : 𝓢'(E, F)) = f from funext fun x ↦ by simpa using hblk 0 x]
      · simp [show lpBlockVal φ (j + 1) (f : 𝓢'(E, F)) = 0 from
          funext fun x ↦ by simpa using hblk (j + 1) x]]
    exact eLpNorm_count_single_zero _ hq
  refine ⟨f, heq ▸ (eLpNorm_pos_of_continuous_ne_zero f.continuous hx₀ hp one_pos).trans_le
    (eLpNorm_mono_measure _ Measure.restrict_le_self), ?_⟩
  rw [memBesovFull_iff, heq]; exact f.eLpNorm_lt_top p volume

/-- Concrete nontriviality of full-range Triebel–Lizorkin spaces (`0 < p, q ≤ ∞`). -/
theorem exists_schwartz_eTriebelLizorkinNorm_pos_and_lt_top [Nontrivial F]
    (φ : ContDiffBump (0 : E)) (s : ℝ) {p q : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ f : 𝓢(E, F), 0 < eTriebelLizorkinNorm φ s p q (f : 𝓢'(E, F)) ∧
      (f : 𝓢'(E, F)).MemTriebelLizorkin φ s p q := by
  obtain ⟨f, ⟨x₀, hx₀⟩, hblk⟩ := exists_lowFreq_schwartz (F := F) φ
  have hinner : ∀ x : E, eLpNorm (fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
      ‖lpBlockVal φ j (f : 𝓢'(E, F)) x‖ₑ) q Measure.count = ‖f x‖ₑ := fun x ↦ by
    rw [show (fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
        ‖lpBlockVal φ j (f : 𝓢'(E, F)) x‖ₑ) = fun j : ℕ ↦ if j = 0 then ‖f x‖ₑ else 0 from
      funext fun j ↦ by rcases j with _ | j <;> simp [hblk]]
    exact eLpNorm_count_single_zero _ hq
  refine ⟨f, ?_, ?_⟩
  · by_cases hptop : p = ⊤
    · subst hptop
      rw [eTriebelLizorkinNorm_top, eTriebelLizorkinInftyNorm_def]
      refine (eLpNorm_pos_of_continuous_ne_zero f.continuous hx₀ hq one_pos).trans_le
        (le_trans ?_ (le_iSup_of_le x₀ (le_iSup_of_le (0 : ℤ) le_rfl)))
      simp only [Int.cast_zero, zero_mul, zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
        Int.toNat_zero, zero_le, ↓reduceIte, neg_zero, zpow_zero]
      simp_rw [hinner]; exact (eLpNorm_eNorm _ f.continuous.aestronglyMeasurable).ge
    · rw [eTriebelLizorkinNorm_of_ne_top _ _ hptop, eTriebelLizorkinFiniteNorm_def]
      simp_rw [hinner]; rw [eLpNorm_eNorm _ f.continuous.aestronglyMeasurable]
      exact (eLpNorm_pos_of_continuous_ne_zero f.continuous hx₀ hp one_pos).trans_le
        (eLpNorm_mono_measure _ Measure.restrict_le_self)
  · by_cases hptop : p = ⊤
    · subst hptop
      rw [memTriebelLizorkin_iff, eTriebelLizorkinNorm_top, eTriebelLizorkinInftyNorm_def]
      refine (iSup_le fun x ↦ iSup_le fun J ↦ ?_).trans_lt (f.eLpNorm_lt_top q volume)
      by_cases hJ : J ≤ 0
      · have hpow_le : ENNReal.ofReal ((2 : ℝ) ^ ((J : ℝ) * (Module.finrank ℝ E : ℝ) / q.toReal)) ≤
            1 := ENNReal.ofReal_le_one.2 (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
          (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
            (Int.cast_nonpos.2 hJ) (Nat.cast_nonneg _)) ENNReal.toReal_nonneg))
        simp only [Int.toNat_of_nonpos hJ, zero_le, ↓reduceIte]
        simp_rw [hinner]; rw [eLpNorm_eNorm _ f.continuous.aestronglyMeasurable]
        exact (mul_le_mul_left hpow_le _).trans <| by
          rw [one_mul]; exact eLpNorm_mono_measure _ Measure.restrict_le_self
      · push Not at hJ
        rw [show (fun y : E ↦ eLpNorm (fun j : ℕ ↦ if J.toNat ≤ j then
            ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) * ‖lpBlockVal φ j (f : 𝓢'(E, F)) y‖ₑ
            else 0) q Measure.count) = 0 from funext fun y ↦ by
          rw [show (fun j : ℕ ↦ if J.toNat ≤ j then
              ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) * ‖lpBlockVal φ j (f : 𝓢'(E, F)) y‖ₑ
              else 0) = 0 from funext fun j ↦ by
            rcases j with _ | j
            · have : ¬ J.toNat ≤ 0 := by omega
              simp [this]
            · simp [hblk], eLpNorm_zero]; rfl, eLpNorm_zero, mul_zero]
        exact zero_le
    · rw [memTriebelLizorkin_iff, eTriebelLizorkinNorm_of_ne_top _ _ hptop,
        eTriebelLizorkinFiniteNorm_def]
      simp_rw [hinner]; rw [eLpNorm_eNorm _ f.continuous.aestronglyMeasurable]
      exact f.eLpNorm_lt_top p volume

end TauCetiBridgeAndNontriviality

end TemperedDistribution

/-! ### Rychkov's discrete convolution inequality -/

namespace MeasureTheory

section Rychkov

private lemma tsum_two_rpow_neg_abs_sub_le {α : ℝ} (hα : 0 < α) (k : ℕ) :
    ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-α * |(j : ℝ) - k|)) ≤
      ENNReal.ofReal (2 / (1 - (2 : ℝ) ^ (-α))) := by
  let r : ℝ := (2 : ℝ) ^ (-α)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hα)
  have htsum_geom : ∑' m : ℕ, ENNReal.ofReal (r ^ m) = ENNReal.ofReal ((1 - r)⁻¹) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg hr_pos.le _)
      (summable_geometric_of_lt_one hr_pos.le hr_lt1),
      tsum_geometric_of_lt_one hr_pos.le hr_lt1]
  have hle1 : (∑' j : ℕ, if j ≤ k then ENNReal.ofReal (r ^ (k - j)) else 0) ≤
      ∑' m : ℕ, ENNReal.ofReal (r ^ m) := by
    rw [tsum_eq_sum (s := Finset.range (k + 1)) (fun j hj ↦
      ite_eq_right (by simp only [Finset.mem_range, not_lt] at hj; omega))]
    calc ∑ j ∈ Finset.range (k + 1), (if j ≤ k then ENNReal.ofReal (r ^ (k - j)) else 0)
        = ∑ j ∈ Finset.range (k + 1), ENNReal.ofReal (r ^ (k - j)) :=
          Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
      _ = ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (r ^ m) :=
          Finset.sum_range_reflect (fun m ↦ ENNReal.ofReal (r ^ m)) (k + 1)
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (r ^ m) := sum_le_tsum _
  have hle2 : (∑' j : ℕ, if k ≤ j then ENNReal.ofReal (r ^ (j - k)) else 0) ≤
      ∑' m : ℕ, ENNReal.ofReal (r ^ m) := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    rw [← Finset.sum_filter, ← Finset.sum_image (f := fun m ↦ ENNReal.ofReal (r ^ m))
      (g := (· - k)) fun a ha b hb hab ↦ by
        dsimp only at hab; have := (Finset.mem_filter.1 ha).2; have := (Finset.mem_filter.1 hb).2
        omega]
    exact sum_le_tsum _
  calc ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-α * |(j : ℝ) - k|))
      ≤ ∑' j : ℕ, ((if j ≤ k then ENNReal.ofReal (r ^ (k - j)) else 0) +
          (if k ≤ j then ENNReal.ofReal (r ^ (j - k)) else 0)) := tsum_le_tsum fun j ↦ by
        rcases le_total j k with hjk | hkj
        · rw [abs_of_nonpos (sub_nonpos.2 (Nat.cast_le.2 hjk)), neg_sub, ← Nat.cast_sub hjk,
            Real.rpow_mul_natCast zero_le_two, ite_eq_left hjk]; exact le_self_add
        · rw [abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hkj)), ← Nat.cast_sub hkj,
            Real.rpow_mul_natCast zero_le_two, ite_eq_left hkj]; exact le_add_self
    _ = (∑' j : ℕ, if j ≤ k then ENNReal.ofReal (r ^ (k - j)) else 0) +
          (∑' j : ℕ, if k ≤ j then ENNReal.ofReal (r ^ (j - k)) else 0) := tsum_add
    _ ≤ ENNReal.ofReal ((1 - r)⁻¹) + ENNReal.ofReal ((1 - r)⁻¹) :=
        htsum_geom ▸ add_le_add hle1 hle2
    _ = ENNReal.ofReal (2 / (1 - r)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private lemma tsum_rpow_le_tsum_of_le_one {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (f : ℕ → ℝ≥0∞) :
    (∑' j : ℕ, f j) ^ r ≤ ∑' j : ℕ, f j ^ r := by
  rw [tsum_eq_iSup_sum, ← ENNReal.le_rpow_inv_iff hr0]
  refine iSup_le fun s ↦ (ENNReal.le_rpow_inv_iff hr0).2 <|
    (?_ : (∑ j ∈ s, f j) ^ r ≤ ∑ j ∈ s, f j ^ r).trans (sum_le_tsum s)
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hr0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hr0.le hr1).trans (add_le_add_right ih _)

/-- **Rychkov's discrete convolution inequality on `ℓ^q(ℕ)`**: for `0 < q ≤ ∞` and `δ > 0`,
convolution with `2^{-δ |j - k|}` is bounded on `ℓ^q(ℕ)` by a finite constant. -/
theorem eLpNorm_count_tsum_two_rpow_neg_abs_sub_le {q : ℝ≥0∞} (hq : q ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ a : ℕ → ℝ≥0∞,
      eLpNorm (fun k : ℕ ↦ ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-δ * |(j : ℝ) - k|)) * a j)
        q Measure.count ≤ C * eLpNorm a q Measure.count := by
  let K : ℕ → ℕ → ℝ≥0∞ := fun j k ↦ ENNReal.ofReal ((2 : ℝ) ^ (-δ * |(j : ℝ) - k|))
  have hK_symm : ∀ j k, K j k = K k j := fun j k ↦ by simp only [K, abs_sub_comm]
  rcases eq_or_ne q ⊤ with rfl | hqtop
  · refine ⟨ENNReal.ofReal (2 / (1 - (2 : ℝ) ^ (-δ))), ENNReal.ofReal_ne_top, fun a ↦ ?_⟩
    rw [eLpNorm_count_top, eLpNorm_count_top]
    refine iSup_le fun k ↦ (?_ : ∑' j, K j k * a j ≤ (∑' j, K j k) * ⨆ m, a m).trans
      (mul_le_mul_left (tsum_two_rpow_neg_abs_sub_le hδ k) _)
    rw [← ENNReal.tsum_mul_right]; exact tsum_le_tsum fun j ↦ mul_le_mul_right (le_iSup a j) _
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq hqtop
  rcases le_or_gt q.toReal 1 with hqr1 | hqr1
  · let S : ℝ≥0∞ := ENNReal.ofReal (2 / (1 - (2 : ℝ) ^ (-(δ * q.toReal))))
    refine ⟨S ^ (1 / q.toReal), ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top,
      fun a ↦ ?_⟩
    rw [eLpNorm_count_eq_tsum hq hqtop, eLpNorm_count_eq_tsum hq hqtop,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    calc ∑' k : ℕ, (∑' j : ℕ, K j k * a j) ^ q.toReal
        ≤ ∑' k : ℕ, ∑' j : ℕ, (K j k * a j) ^ q.toReal :=
          tsum_le_tsum fun k ↦ tsum_rpow_le_tsum_of_le_one hqr hqr1 _
      _ = ∑' j : ℕ, (∑' k : ℕ, K j k ^ q.toReal) * a j ^ q.toReal := by
          rw [tsum_comm]; exact tsum_congr fun j ↦ by
            rw [← ENNReal.tsum_mul_right]
            exact tsum_congr fun k ↦ ENNReal.mul_rpow_of_nonneg _ _ hqr.le
      _ ≤ ∑' j : ℕ, S * a j ^ q.toReal := tsum_le_tsum fun j ↦ mul_le_mul_left (by
          have hKr : ∀ k, K j k ^ q.toReal =
              ENNReal.ofReal ((2 : ℝ) ^ (-(δ * q.toReal) * |(k : ℝ) - j|)) := fun k ↦ by
            rw [hK_symm j k, show K k j ^ q.toReal =
                ENNReal.ofReal (((2 : ℝ) ^ (-δ * |(k : ℝ) - j|)) ^ q.toReal) from
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hqr.le, ← Real.rpow_mul zero_le_two]
            congr 2; ring
          simp_rw [hKr]; exact tsum_two_rpow_neg_abs_sub_le (mul_pos hδ hqr) j) _
      _ = S * ∑' j : ℕ, a j ^ q.toReal := ENNReal.tsum_mul_left
  · let S : ℝ≥0∞ := ENNReal.ofReal (2 / (1 - (2 : ℝ) ^ (-δ)))
    refine ⟨S, ENNReal.ofReal_ne_top, fun a ↦ ?_⟩
    rw [eLpNorm_count_eq_tsum hq hqtop, eLpNorm_count_eq_tsum hq hqtop]
    have hconj : q.toReal.HolderConjugate (Real.conjExponent q.toReal) :=
      Real.HolderConjugate.conjExponent hqr1
    let r' : ℝ := Real.conjExponent q.toReal
    have hr'_pos : 0 < r' := hconj.symm.pos
    have hstep : ∀ k : ℕ, (∑' j : ℕ, K j k * a j) ^ q.toReal ≤
        S ^ (q.toReal / r') * ∑' j : ℕ, K j k * a j ^ q.toReal := fun k ↦ by
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq Measure.count hconj
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
        (f := fun j : ℕ ↦ K j k ^ (1 / q.toReal) * a j) (g := fun j : ℕ ↦ K j k ^ (1 / r'))
      rw [show (fun j : ℕ ↦ K j k ^ (1 / q.toReal) * a j) * (fun j : ℕ ↦ K j k ^ (1 / r')) =
          fun j : ℕ ↦ K j k * a j from funext fun j ↦ by
            simp only [Pi.mul_apply]
            have hpow : K j k ^ (1 / q.toReal) * K j k ^ (1 / r') = K j k := by
              rw [← ENNReal.rpow_add_of_nonneg (1 / q.toReal) (1 / r') (one_div_nonneg.2 hqr.le)
                (one_div_nonneg.2 hr'_pos.le), one_div, one_div, hconj.inv_add_inv_eq_one,
                ENNReal.rpow_one]
            conv_rhs => rw [← hpow]
            ring,
        lintegral_count, lintegral_count, lintegral_count,
        show (fun j : ℕ ↦ (K j k ^ (1 / q.toReal) * a j) ^ q.toReal) =
            fun j : ℕ ↦ K j k * a j ^ q.toReal from funext fun j ↦ by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hqr.le, one_div, ENNReal.rpow_inv_rpow hqr.ne'],
        show (fun j : ℕ ↦ (K j k ^ (1 / r')) ^ r') = fun j : ℕ ↦ K j k from funext fun j ↦ by
          rw [one_div, ENNReal.rpow_inv_rpow hr'_pos.ne']] at hhold
      calc (∑' j : ℕ, K j k * a j) ^ q.toReal
          ≤ ((∑' j : ℕ, K j k * a j ^ q.toReal) ^ (1 / q.toReal) *
              (∑' j : ℕ, K j k) ^ (1 / r')) ^ q.toReal := ENNReal.rpow_le_rpow hhold hqr.le
        _ = (∑' j : ℕ, K j k * a j ^ q.toReal) * (∑' j : ℕ, K j k) ^ (q.toReal / r') := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hqr.le, one_div, ENNReal.rpow_inv_rpow hqr.ne',
              ← ENNReal.rpow_mul, one_div_mul_eq_div]
        _ ≤ S ^ (q.toReal / r') * ∑' j : ℕ, K j k * a j ^ q.toReal := by
            rw [mul_comm]; gcongr; exact tsum_two_rpow_neg_abs_sub_le hδ k
    have htotal : ∑' k : ℕ, (∑' j : ℕ, K j k * a j) ^ q.toReal ≤
        S ^ q.toReal * ∑' j : ℕ, a j ^ q.toReal := by
      calc ∑' k : ℕ, (∑' j : ℕ, K j k * a j) ^ q.toReal
          ≤ S ^ (q.toReal / r') * ∑' j : ℕ, (∑' k : ℕ, K j k) * a j ^ q.toReal :=
            (tsum_le_tsum hstep).trans_eq <| by
              rw [ENNReal.tsum_mul_left, tsum_comm]
              exact congrArg (S ^ (q.toReal / r') * ·) (tsum_congr fun j ↦ ENNReal.tsum_mul_right)
        _ ≤ (S ^ (q.toReal / r') * S) * ∑' j : ℕ, a j ^ q.toReal := by
            rw [mul_assoc]
            refine mul_le_mul_right ?_ _
            rw [← ENNReal.tsum_mul_left]
            exact tsum_le_tsum fun j ↦ mul_le_mul_left
              ((tsum_congr fun k ↦ hK_symm j k).trans_le (tsum_two_rpow_neg_abs_sub_le hδ j)) _
        _ = S ^ q.toReal * ∑' j : ℕ, a j ^ q.toReal := by
            congr 1; nth_rw 2 [← ENNReal.rpow_one S]
            rw [← ENNReal.rpow_add_of_nonneg (q.toReal / r') 1 (div_nonneg hqr.le hr'_pos.le)
              zero_le_one]
            congr 1; have := hconj.inv_add_inv_eq_one
            dsimp only [r']; field_simp [hqr.ne', hr'_pos.ne'] at this ⊢; linarith
    exact (ENNReal.rpow_le_rpow htotal (by positivity)).trans_eq <| by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div, ENNReal.rpow_rpow_inv hqr.ne']

/-- **Rychkov's discrete convolution inequality on `L^p(α, μ; ℓ^q(ℕ))`**. -/
theorem eLpNorm_eLpNorm_count_tsum_two_rpow_neg_abs_sub_le {α : Type*} [MeasurableSpace α]
    {p q : ℝ≥0∞} (hq : q ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (μ : Measure α) (g : ℕ → α → ℝ≥0∞), (∀ j, AEMeasurable (g j) μ) →
      eLpNorm (fun x ↦ eLpNorm (fun k : ℕ ↦
        ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-δ * |(j : ℝ) - k|)) * g j x) q Measure.count) p μ ≤
        C * eLpNorm (fun x ↦ eLpNorm (fun j : ℕ ↦ g j x) q Measure.count) p μ := by
  obtain ⟨C, hCtop, hC⟩ := eLpNorm_count_tsum_two_rpow_neg_abs_sub_le hq hδ
  refine ⟨C, hCtop, fun μ g hg ↦ ?_⟩
  exact (eLpNorm_mono_eNorm (aemeasurable_eLpNorm_count (fun k ↦ AEMeasurable.tsum fun j ↦
    (hg j).const_mul _) q).aestronglyMeasurable fun x ↦ by
      simpa only [eNorm_eq_self] using hC (fun j ↦ g j x)).trans_eq
    (eLpNorm_const_mul_ennreal (aemeasurable_eLpNorm_count hg q).aestronglyMeasurable)

/-- **Truncated restricted Rychkov convolution inequality**: truncating to `J.toNat ≤ k` on
`μ.restrict s` preserves the Rychkov bound. -/
theorem eLpNorm_restrict_eLpNorm_count_tsum_two_rpow_neg_abs_sub_le {α : Type*} [MeasurableSpace α]
    {p q : ℝ≥0∞} (hq : q ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (μ : Measure α) (s : Set α) (J : ℤ) (g : ℕ → α → ℝ≥0∞),
      (∀ j, AEMeasurable (g j) (μ.restrict s)) →
      eLpNorm (fun x ↦ eLpNorm (fun k : ℕ ↦
        if J.toNat ≤ k then
          ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-δ * |(j : ℝ) - k|)) * g j x
        else 0) q Measure.count) p (μ.restrict s) ≤
        C * eLpNorm (fun x ↦ eLpNorm (fun j : ℕ ↦ g j x) q Measure.count) p (μ.restrict s) := by
  obtain ⟨C, hCtop, hC⟩ :=
    eLpNorm_eLpNorm_count_tsum_two_rpow_neg_abs_sub_le (α := α) (p := p) hq hδ
  refine ⟨C, hCtop, fun μ s J g hg ↦ ?_⟩
  have hmeas : AEStronglyMeasurable (fun x ↦ eLpNorm (fun k : ℕ ↦ if J.toNat ≤ k then
      ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-δ * |(j : ℝ) - k|)) * g j x else 0)
      q Measure.count) (μ.restrict s) :=
    (aemeasurable_eLpNorm_count (fun k ↦ by
      split_ifs
      · exact AEMeasurable.tsum fun j ↦ (hg j).const_mul _
      · exact aemeasurable_const) q).aestronglyMeasurable
  exact (eLpNorm_mono_eNorm hmeas fun x ↦ by
    rw [eNorm_eq_self, eNorm_eq_self]
    exact eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun k ↦ by
      rw [eNorm_eq_self, eNorm_eq_self]; split_ifs <;> simp).trans (hC (μ.restrict s) g hg)

end Rychkov

end MeasureTheory
