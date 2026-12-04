module

public import PaperLib.Analysis.Distribution.Lizorkin
public import PaperLib.Analysis.TriebelLizorkin.Basic

import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Affine Invariance of Lizorkin Test Functions and Banach-Valued Lizorkin Convolution

Building on `PaperLib.Analysis.Distribution.Lizorkin` (`SchwartzMap.fourierPhysCLM`,
`SchwartzMap.psiSubmodule`, `SchwartzMap.lizorkinSubmodule`, and
`TemperedDistribution.LizorkinDistribution`) and `PaperLib.Analysis.TriebelLizorkin.Basic`
(`SchwartzMap.reflectTranslate`), this module establishes the affine symmetry closure of `𝒵(E)` and
the pointwise Littlewood–Paley convolution calculus on Banach-valued Lizorkin distributions
`𝒵'(E, X)`:

1. **Frequency-gap criterion and affine invariance of `lizorkinSubmodule`**:
   - Every `φ ∈ 𝓢(E, ℂ)` whose physics-normalized (angular) Fourier transform
     `fourierPhysCLM E ℂ φ` vanishes on an open ball `ball 0 r` (`r > 0`) belongs to
     `lizorkinSubmodule E`.
   - `lizorkinSubmodule E` is invariant under spatial reflection (`reflect_mem_lizorkinSubmodule`),
     reflected translation `y ↦ φ(x - y)` (`reflectTranslate_mem_lizorkinSubmodule`), translation
     `y ↦ φ(y - x)` (`compSubConstCLM_mem_lizorkinSubmodule`), and nonzero spatial scaling
     `y ↦ φ(c • y)` (`scale_mem_lizorkinSubmodule`). Consequently, both Littlewood–Paley dilates
     `2^{jn} φ(2^j ·)` and Frazier–Jawerth wavelets `|Q|^{-1/2} φ((· - x_Q)/ℓ(Q))` remain in
     `lizorkinSubmodule E`.
2. **Banach-valued Lizorkin scalarization, rank-one tensors, and convolution**:
   - Continuous-dual scalarization `lizorkinScalarize x' f = x' ∘ f ∈ LizorkinDistribution E ℂ` and
     rank-one tensor embedding `lizorkinRankOne l x : φ ↦ l(φ) • x`.
   - Pointwise Lizorkin convolution `lizorkinConv φ hφ f x = f ⟨φ.reflectTranslate x, ...⟩`, with
     `ℂ`-linearity in `f`, spatial continuity `Continuous (lizorkinConv φ hφ f)`, and exact
     intertwining with dual scalarization `x' ((φ * f)(x)) = (φ * (x' ∘ f))(x)`.

## Main declarations

* `SchwartzMap.scaleSpaceCLE`,
  `SchwartzMap.mem_lizorkinSubmodule_of_fourierPhysCLM_eq_zero_near_zero`,
  `SchwartzMap.reflect_mem_lizorkinSubmodule`, `SchwartzMap.reflectTranslate_mem_lizorkinSubmodule`,
  `SchwartzMap.compSubConstCLM_mem_lizorkinSubmodule`, `SchwartzMap.scale_mem_psiSubmodule`,
  `SchwartzMap.scale_mem_lizorkinSubmodule`.
* `TemperedDistribution.lizorkinScalarize`, `TemperedDistribution.lizorkinRankOne`,
  `TemperedDistribution.lizorkinConv`, `TemperedDistribution.lizorkinConv_add`,
  `TemperedDistribution.lizorkinConv_smul`, `TemperedDistribution.lizorkinScalarize_lizorkinConv`,
  `TemperedDistribution.continuous_lizorkinConv`.
-/

public section

noncomputable section

open Complex Filter FourierTransform MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal SchwartzMap

namespace SchwartzMap

section Scale

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Continuous `ℝ`-linear automorphism of `V` given by nonzero scalar multiplication `v ↦ c • v`. -/
def scaleSpaceCLE {c : ℝ} (hc : c ≠ 0) : V ≃L[ℝ] V where
  toFun v := c • v
  invFun v := c⁻¹ • v
  map_add' u v := smul_add c u v
  map_smul' r v := by simp [smul_smul, mul_comm]
  left_inv v := by simp [smul_smul, inv_mul_cancel₀ hc]
  right_inv v := by simp [smul_smul, mul_inv_cancel₀ hc]
  continuous_toFun := continuous_id.const_smul c
  continuous_invFun := continuous_id.const_smul c⁻¹

@[simp]
theorem scaleSpaceCLE_apply {c : ℝ} (hc : c ≠ 0) (v : V) :
    scaleSpaceCLE V hc v = c • v := by
  rfl

@[simp]
theorem scaleSpaceCLE_symm_apply {c : ℝ} (hc : c ≠ 0) (v : V) :
    (scaleSpaceCLE V hc).symm v = c⁻¹ • v := by
  rfl

end Scale

section AffineInvariance

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Any Schwartz function `φ ∈ 𝓢(V, ℂ)` whose physics-normalized (angular) Fourier transform
`fourierPhysCLM V ℂ φ` vanishes on an open ball `ball 0 r` (`r > 0`) belongs to
`lizorkinSubmodule V`. -/
theorem mem_lizorkinSubmodule_of_fourierPhysCLM_eq_zero_near_zero {φ : 𝓢(V, ℂ)} {r : ℝ}
    (hr : 0 < r) (hzero : ∀ ξ ∈ ball (0 : V) r, fourierPhysCLM V ℂ φ ξ = 0) :
    φ ∈ lizorkinSubmodule V := by
  rw [mem_lizorkinSubmodule_iff_fourierPhysCLM_mem_psiSubmodule, psiSubmodule_def]
  exact mem_flatSubmodule_of_eq_zero_on_open_superset isOpen_ball
    (singleton_subset_iff.mpr (mem_ball_self hr)) hzero

/-- Spatial reflection `x ↦ φ (-x)` preserves `lizorkinSubmodule V`. -/
theorem reflect_mem_lizorkinSubmodule {φ : 𝓢(V, ℂ)} (hφ : φ ∈ lizorkinSubmodule V) :
    compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := V)) φ ∈
      lizorkinSubmodule V := by
  rw [mem_lizorkinSubmodule_iff_fourier_mem_psiSubmodule, mem_psiSubmodule_iff] at hφ ⊢
  let negLIE : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.neg ℝ (E := V)
  have h_four : (𝓕 (compCLMOfContinuousLinearEquiv ℂ negLIE.toContinuousLinearEquiv φ) : 𝓢(V, ℂ)) =
      compCLMOfContinuousLinearEquiv ℂ negLIE.toContinuousLinearEquiv (𝓕 φ : 𝓢(V, ℂ)) := by
    ext ξ
    simp only [compCLMOfContinuousLinearEquiv_apply, fourier_coe, Real.fourier_eq,
      Function.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    change ∫ v : V, Real.fourierChar (-inner ℝ v ξ) • φ (-v) =
      ∫ v : V, Real.fourierChar (-inner ℝ v (-ξ)) • φ v
    rw [← integral_neg_eq_self (fun v : V ↦ Real.fourierChar (-inner ℝ v ξ) • φ (-v))]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [neg_neg, inner_neg_left, inner_neg_right]
  intro k
  rw [h_four]
  apply norm_eq_zero.mp
  change ‖iteratedFDeriv ℝ k (((𝓕 φ : 𝓢(V, ℂ)) : V → ℂ) ∘ negLIE) 0‖ = 0
  rw [negLIE.norm_iteratedFDeriv_comp_right, negLIE.map_zero, hφ k, norm_zero]

/-- Reflection-translation `y ↦ φ (x - y)` (`SchwartzMap.reflectTranslate φ x`) preserves
`lizorkinSubmodule V` for every `x : V`. -/
theorem reflectTranslate_mem_lizorkinSubmodule {φ : 𝓢(V, ℂ)} (hφ : φ ∈ lizorkinSubmodule V)
    (x : V) : φ.reflectTranslate x ∈ lizorkinSubmodule V := by
  rw [mem_lizorkinSubmodule_iff_fourier_mem_psiSubmodule, mem_psiSubmodule_iff] at hφ ⊢
  have h_eq : ((𝓕 (φ.reflectTranslate x) : 𝓢(V, ℂ)) : V → ℂ) =
      fun ξ : V ↦ (Real.fourierChar (-inner ℝ x ξ) : ℂ) • (𝓕⁻ φ : 𝓢(V, ℂ)) ξ := by
    ext ξ
    have hinv := fourierInv_reflectTranslate_fourierInv_apply (E := V) (𝓕 φ : 𝓢(V, ℂ)) x (-ξ)
    have h1 : 𝓕⁻ (𝓕 φ : 𝓢(V, ℂ)) = φ := FourierTransform.fourierInv_fourier_eq φ
    rw [h1] at hinv
    have h2 : (𝓕⁻ (φ.reflectTranslate x) : 𝓢(V, ℂ)) (-ξ) =
        (𝓕 (φ.reflectTranslate x) : 𝓢(V, ℂ)) ξ := by
      rw [fourierInv_apply_eq, compCLMOfContinuousLinearEquiv_apply]
      simp
    have h3 : (𝓕 φ : 𝓢(V, ℂ)) (-ξ) = (𝓕⁻ φ : 𝓢(V, ℂ)) ξ := by
      rw [fourierInv_apply_eq, compCLMOfContinuousLinearEquiv_apply]
      simp
    rw [h2, h3, inner_neg_right] at hinv
    exact hinv
  have h_inv_mem : (𝓕⁻ φ : 𝓢(V, ℂ)) ∈ psiSubmodule V := by
    let negLIE : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.neg ℝ (E := V)
    rw [mem_psiSubmodule_iff]
    intro k
    rw [fourierInv_apply_eq]
    apply norm_eq_zero.mp
    change ‖iteratedFDeriv ℝ k (((𝓕 φ : 𝓢(V, ℂ)) : V → ℂ) ∘ negLIE) 0‖ = 0
    rw [negLIE.norm_iteratedFDeriv_comp_right, negLIE.map_zero, hφ k, norm_zero]
  have h_phase_smooth : ContDiff ℝ ∞ (fun ξ : V ↦ (Real.fourierChar (-inner ℝ x ξ) : ℂ)) := by
    have h_char : (fun ξ : V ↦ (Real.fourierChar (-inner ℝ x ξ) : ℂ)) =
        fun ξ : V ↦ Complex.exp ((2 * Real.pi * Complex.I) * (-(inner ℝ x ξ : ℂ))) := by
      ext ξ
      rw [Real.fourierChar_apply]
      push_cast
      ring_nf
    rw [h_char]
    have h_lin : ContDiff ℝ ∞ (fun ξ : V ↦ (2 * Real.pi * Complex.I) * (-(inner ℝ x ξ : ℂ))) :=
      contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp (innerSL ℝ x).contDiff).neg)
    exact Complex.contDiff_exp.comp h_lin
  intro k
  rw [h_eq]
  have hle := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (𝕜' := ℂ) (n := k) h_phase_smooth
    ((𝓕⁻ φ : 𝓢(V, ℂ)).smooth ⊤) 0 (mod_cast le_top)
  have hflat0 : ∀ j : ℕ, iteratedFDeriv ℝ j (𝓕⁻ φ : 𝓢(V, ℂ)) 0 = 0 :=
    mem_psiSubmodule_iff.mp h_inv_mem
  rw [Finset.sum_eq_zero fun i _ ↦ by simp [hflat0 (k - i)]] at hle
  exact norm_le_zero_iff.mp hle

/-- Spatial translation `y ↦ φ (y - x)` (`φ.compSubConstCLM ℂ x`) preserves
`lizorkinSubmodule V`. -/
theorem compSubConstCLM_mem_lizorkinSubmodule {φ : 𝓢(V, ℂ)} (hφ : φ ∈ lizorkinSubmodule V)
    (x : V) : φ.compSubConstCLM ℂ x ∈ lizorkinSubmodule V := by
  let ψ : 𝓢(V, ℂ) := compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := V)) φ
  have hψ : ψ ∈ lizorkinSubmodule V := reflect_mem_lizorkinSubmodule hφ
  have h_eq : φ.compSubConstCLM ℂ x = ψ.reflectTranslate x := by
    ext y
    simp [ψ, reflectTranslate_apply, compCLMOfContinuousLinearEquiv_apply, sub_eq_add_neg]
  rw [h_eq]
  exact reflectTranslate_mem_lizorkinSubmodule hψ x

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Nonzero spatial scaling `y ↦ ψ (c • y)` preserves `psiSubmodule V` (`flatSubmodule ℂ {0}`). -/
theorem scale_mem_psiSubmodule {ψ : 𝓢(V, ℂ)} (hψ : ψ ∈ psiSubmodule V) {c : ℝ} (hc : c ≠ 0) :
    compCLMOfContinuousLinearEquiv ℂ (scaleSpaceCLE V hc) ψ ∈ psiSubmodule V := by
  rw [mem_psiSubmodule_iff] at hψ ⊢
  intro k
  let L : V →L[ℝ] V := (scaleSpaceCLE V hc).toContinuousLinearMap
  change iteratedFDeriv ℝ k ((ψ : V → ℂ) ∘ L) 0 = 0
  rw [L.iteratedFDeriv_comp_right (ψ.smooth ⊤) 0 (mod_cast le_top)]
  have hL0 : L 0 = 0 := map_zero L
  rw [hL0, hψ k]
  ext
  rfl

/-- Nonzero spatial scaling `y ↦ φ (c • y)` preserves `lizorkinSubmodule V`. -/
theorem scale_mem_lizorkinSubmodule {φ : 𝓢(V, ℂ)} (hφ : φ ∈ lizorkinSubmodule V)
    {c : ℝ} (hc : c ≠ 0) :
    compCLMOfContinuousLinearEquiv ℂ (scaleSpaceCLE V hc) φ ∈ lizorkinSubmodule V := by
  rw [mem_lizorkinSubmodule_iff_fourier_mem_psiSubmodule] at hφ ⊢
  have h_four : (𝓕 (compCLMOfContinuousLinearEquiv ℂ (scaleSpaceCLE V hc) φ) : 𝓢(V, ℂ)) =
      ((|c|⁻¹ ^ Module.finrank ℝ V : ℝ) : ℂ) •
        compCLMOfContinuousLinearEquiv ℂ (scaleSpaceCLE V (inv_ne_zero hc)) (𝓕 φ : 𝓢(V, ℂ)) := by
    ext ξ
    have hcoe : ((compCLMOfContinuousLinearEquiv ℂ (scaleSpaceCLE V hc) φ : 𝓢(V, ℂ)) : V → ℂ) =
        fun x : V ↦ (φ : V → ℂ) (c • x) := rfl
    rw [fourier_coe, hcoe, TauCeti.fourier_comp_smul]
    simp [compCLMOfContinuousLinearEquiv_apply, fourier_coe, Complex.real_smul]
  rw [h_four]
  exact (psiSubmodule V).smul_mem _ (scale_mem_psiSubmodule hφ (inv_ne_zero hc))

end AffineInvariance

end SchwartzMap

namespace TemperedDistribution

section LizorkinConvolution

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Scalarization `⟨x', f⟩ = x' ∘ f ∈ LizorkinDistribution V ℂ` of a Banach-valued Lizorkin
distribution `f` by a continuous linear functional `x' : StrongDual ℂ X`. -/
def lizorkinScalarize {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x' : StrongDual ℂ X) (f : LizorkinDistribution V X) : LizorkinDistribution V ℂ :=
  x'.comp f

theorem lizorkinScalarize_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x' : StrongDual ℂ X) (f : LizorkinDistribution V X) :
    lizorkinScalarize x' f = x'.comp f := by
  rfl

@[simp]
theorem lizorkinScalarize_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x' : StrongDual ℂ X) (f : LizorkinDistribution V X) (φ : SchwartzMap.lizorkinSubmodule V) :
    lizorkinScalarize x' f φ = x' (f φ) := by
  rfl

/-- Rank-one tensor `l ⊗ x ∈ LizorkinDistribution V X` associated to a scalar Lizorkin distribution
`l : LizorkinDistribution V ℂ` and a vector `x : X`, evaluating as `φ ↦ l(φ) • x`. -/
def lizorkinRankOne {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (l : LizorkinDistribution V ℂ) (x : X) : LizorkinDistribution V X :=
  (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) x).comp l

theorem lizorkinRankOne_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (l : LizorkinDistribution V ℂ) (x : X) :
    lizorkinRankOne l x = (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) x).comp l := by
  rfl

@[simp]
theorem lizorkinRankOne_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (l : LizorkinDistribution V ℂ) (x : X) (φ : SchwartzMap.lizorkinSubmodule V) :
    lizorkinRankOne l x φ = l φ • x := by
  rfl

/-- **Pointwise Littlewood–Paley / Lizorkin Convolution** `(φ * f)(x) = f(y ↦ φ(x - y))` for any
test function `φ ∈ lizorkinSubmodule V` and Banach-valued Lizorkin distribution
`f : LizorkinDistribution V X`. -/
def lizorkinConv {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℂ X]
    (φ : 𝓢(V, ℂ)) (hφ : φ ∈ SchwartzMap.lizorkinSubmodule V)
    (f : LizorkinDistribution V X) (x : V) : X :=
  f ⟨φ.reflectTranslate x, SchwartzMap.reflectTranslate_mem_lizorkinSubmodule hφ x⟩

theorem lizorkinConv_def {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℂ X]
    (φ : 𝓢(V, ℂ)) (hφ : φ ∈ SchwartzMap.lizorkinSubmodule V)
    (f : LizorkinDistribution V X) (x : V) :
    lizorkinConv φ hφ f x =
      f ⟨φ.reflectTranslate x, SchwartzMap.reflectTranslate_mem_lizorkinSubmodule hφ x⟩ := by
  rfl

@[simp]
theorem lizorkinConv_zero {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℂ X]
    (φ : 𝓢(V, ℂ)) (hφ : φ ∈ SchwartzMap.lizorkinSubmodule V) (x : V) :
    lizorkinConv φ hφ (0 : LizorkinDistribution V X) x = 0 := by
  rfl

@[simp]
theorem lizorkinConv_add {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℂ X]
    [ContinuousAdd X]
    (φ : 𝓢(V, ℂ)) (hφ : φ ∈ SchwartzMap.lizorkinSubmodule V)
    (f g : LizorkinDistribution V X) (x : V) :
    lizorkinConv φ hφ (f + g) x = lizorkinConv φ hφ f x + lizorkinConv φ hφ g x := by
  rfl

@[simp]
theorem lizorkinConv_smul {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℂ X]
    [ContinuousConstSMul ℂ X]
    (φ : 𝓢(V, ℂ)) (hφ : φ ∈ SchwartzMap.lizorkinSubmodule V)
    (c : ℂ) (f : LizorkinDistribution V X) (x : V) :
    lizorkinConv φ hφ (c • f) x = c • lizorkinConv φ hφ f x := by
  rfl

/-- Scalarization commutes with Lizorkin convolution:
`x' ((φ * f)(x)) = (φ * (x' ∘ f))(x)`. -/
@[simp]
theorem lizorkinScalarize_lizorkinConv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x' : StrongDual ℂ X) (φ : 𝓢(V, ℂ)) (hφ : φ ∈ SchwartzMap.lizorkinSubmodule V)
    (f : LizorkinDistribution V X) (x : V) :
    x' (lizorkinConv φ hφ f x) = lizorkinConv φ hφ (lizorkinScalarize x' f) x := by
  rfl

/-- Continuity of `x ↦ (φ * f)(x)` for any `φ ∈ 𝒵(V)` and `f ∈ 𝒵'(V, X)`. -/
theorem continuous_lizorkinConv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (φ : 𝓢(V, ℂ)) (hφ : φ ∈ SchwartzMap.lizorkinSubmodule V) (f : LizorkinDistribution V X) :
    Continuous (lizorkinConv φ hφ f) := by
  have hsub : Continuous (fun x : V ↦
      (⟨φ.reflectTranslate x, SchwartzMap.reflectTranslate_mem_lizorkinSubmodule hφ x⟩ :
        SchwartzMap.lizorkinSubmodule V)) :=
    (SchwartzMap.continuous_reflectTranslate φ).subtype_mk _
  exact f.continuous.comp hsub

end LizorkinConvolution

end TemperedDistribution
