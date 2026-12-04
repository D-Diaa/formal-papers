/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.VectorMeasure.PolarDecomposition

/-!
# Finite-Width and Integral Ridge Neural Networks on Inner-Product Spaces

This module develops the functional-analytic foundations of finite-width and measure-theoretic
integral ridge neural networks mapping a real inner-product space $H$ into a normed or complete
inner-product space $Y$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$:

1. **Finite-width ridge networks (`finiteWidthRidgeNet`)**: sums of $N$ scalar-activated linear
   neurons $x \mapsto \sum_{j=1}^N \sigma(\langle a_j, x \rangle_{\mathbb{R}} - b_j) v_j$, with
   continuity and linearity in output weights.
2. **Compact-open supremum seminorms (`compactSupSeminorm`)**: guarded supremum seminorms
   $\sup_{x \in K} \|f(x)\|_Y$ on compact subsets $K \subseteq H$, satisfying nonnegativity, empty
   and zero vanishing, subadditivity, homogeneous scaling, and compact bound equivalence.
3. **Integral ridge networks (`integralRidgeNet`)**: vector-measure syntheses
   $S_\sigma[\Gamma](x) = \int_{H \times \mathbb{R}} \sigma(\langle a, x \rangle - b) \,
   \mathrm{d}\Gamma(a, b)$, proving exact recovery of finite-width networks from finite Dirac sums,
   Bochner density and polar representations, and global Lipschitz continuity under the first-moment
   condition $\int (1 + \|a\| + |b|) \, \mathrm{d}|\Gamma|(a, b) < \infty$.

## Main declarations

- `NeuralNetwork.finiteWidthRidgeNet`
- `NeuralNetwork.continuous_finiteWidthRidgeNet`
- `NeuralNetwork.compactSupSeminorm`
- `NeuralNetwork.norm_apply_le_compactSupSeminorm`
- `NeuralNetwork.compactSupSeminorm_le_iff`
- `NeuralNetwork.compactSupSeminorm_add_le`
- `NeuralNetwork.compactSupSeminorm_smul`
- `NeuralNetwork.integralRidgeNet`
- `NeuralNetwork.integralRidgeNet_dirac`
- `NeuralNetwork.integralRidgeNet_sum_dirac_eq_finiteWidthRidgeNet`
- `NeuralNetwork.integralRidgeNet_withDensityᵥ`
- `NeuralNetwork.integralRidgeNet_eq_bochner_polarDensity`
- `NeuralNetwork.integrable_ridgeNeuron_of_lipschitz`
- `NeuralNetwork.norm_integralRidgeNet_sub_le`
- `NeuralNetwork.continuous_integralRidgeNet_of_lipschitz`
- `NeuralNetwork.exists_hilbertIntegralRidgeNet_l2_witness`

## Source correspondence

- Section (`\label{sec:hilbert-integral-ridge-networks}`):
  - Definition & Proposition (`\label{def:hin-finite-width-and-compact-seminorm}`):
    `finiteWidthRidgeNet`, `finiteWidthRidgeNet_def`, `finiteWidthRidgeNet_apply`,
    `finiteWidthRidgeNet_zero_width`, `continuous_finiteWidthRidgeNet`,
    `compactSupSeminorm`, `compactSupSeminorm_def`, `compactSupSeminorm_apply`,
    `compactSupSeminorm_empty`, `compactSupSeminorm_zero`, `compactSupSeminorm_nonneg`,
    `norm_apply_le_compactSupSeminorm`, `compactSupSeminorm_le_iff`,
    `compactSupSeminorm_add_le`, `compactSupSeminorm_smul`
  - Definition & Theorem (`\label{thm:hin-integral-network-atomic-and-polar}`):
    `integralRidgeNet`, `integralRidgeNet_def`, `integralRidgeNet_apply`,
    `integralRidgeNet_zero_measure`, `integralRidgeNet_dirac`,
    `integralRidgeNet_sum_dirac_eq_finiteWidthRidgeNet`,
    `integralRidgeNet_withDensityᵥ`, `integralRidgeNet_eq_bochner_polarDensity`
  - Theorem (`\label{thm:hin-lipschitz-moment-continuity}`):
    `integrable_ridgeNeuron_of_lipschitz`, `norm_integralRidgeNet_sub_le`,
    `continuous_integralRidgeNet_of_lipschitz`
  - Example (`\label{ex:hin-l2-witness}`): `exists_hilbertIntegralRidgeNet_l2_witness`
-/

@[expose] public section

open MeasureTheory ContinuousLinearMap Set Filter
open scoped ENNReal NNReal InnerProductSpace lp

namespace NeuralNetwork

/-! ### Finite-width ridge networks on real inner-product spaces -/

section FiniteWidth

variable {H 𝕜 Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [RCLike 𝕜] [NormedAddCommGroup Y] [Module 𝕜 Y]

/-- **Finite-width ridge network** of width `N` on a real inner-product space `H` with values in
`Y`: maps `x : H` to `∑ j : Fin N, σ (⟪a j, x⟫_ℝ - b j) • v j`. -/
def finiteWidthRidgeNet (σ : ℝ → 𝕜) {N : ℕ} (a : Fin N → H) (b : Fin N → ℝ) (v : Fin N → Y)
    (x : H) : Y :=
  ∑ j : Fin N, σ (⟪a j, x⟫_ℝ - b j) • v j

/-- Function-level unfolding of `finiteWidthRidgeNet`. -/
theorem finiteWidthRidgeNet_def (σ : ℝ → 𝕜) {N : ℕ} (a : Fin N → H) (b : Fin N → ℝ)
    (v : Fin N → Y) :
    finiteWidthRidgeNet σ a b v = fun x : H ↦ ∑ j : Fin N, σ (⟪a j, x⟫_ℝ - b j) • v j := (rfl)

/-- Pointwise evaluation of `finiteWidthRidgeNet`. -/
@[simp, grind =]
theorem finiteWidthRidgeNet_apply (σ : ℝ → 𝕜) {N : ℕ} (a : Fin N → H) (b : Fin N → ℝ)
    (v : Fin N → Y) (x : H) :
    finiteWidthRidgeNet σ a b v x = ∑ j : Fin N, σ (⟪a j, x⟫_ℝ - b j) • v j := (rfl)

/-- A width-`0` ridge network vanishes identically. -/
@[simp]
theorem finiteWidthRidgeNet_zero_width (σ : ℝ → 𝕜) (a : Fin 0 → H) (b : Fin 0 → ℝ)
    (v : Fin 0 → Y) :
    finiteWidthRidgeNet σ a b v = 0 := by
  ext x; simp [finiteWidthRidgeNet_apply]

end FiniteWidth

/-- Continuity of `finiteWidthRidgeNet σ a b v` whenever `σ : ℝ → 𝕜` is continuous. -/
@[fun_prop]
theorem continuous_finiteWidthRidgeNet {H 𝕜 Y : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {σ : ℝ → 𝕜} (hσ : Continuous σ) {N : ℕ} (a : Fin N → H) (b : Fin N → ℝ) (v : Fin N → Y) :
    Continuous (finiteWidthRidgeNet σ a b v) := by
  rw [finiteWidthRidgeNet_def]
  fun_prop

/-! ### Compact-open supremum seminorms -/

section CompactSupSeminorm

/-- **Compact-open supremum seminorm** `sup_{x ∈ K} ‖f x‖` on a subset `K : Set H`. Evaluates to
`0` on `∅`. -/
noncomputable def compactSupSeminorm {H Y : Type*} [NormedAddCommGroup Y]
    (K : Set H) (f : H → Y) : ℝ :=
  sSup ((fun x : H ↦ ‖f x‖) '' K)

/-- Unfolding identity for `compactSupSeminorm`. -/
theorem compactSupSeminorm_def {H Y : Type*} [NormedAddCommGroup Y] (K : Set H) (f : H → Y) :
    compactSupSeminorm K f = sSup ((fun x : H ↦ ‖f x‖) '' K) := (rfl)

/-- Pointwise formula for `compactSupSeminorm`. -/
@[simp, grind =]
theorem compactSupSeminorm_apply {H Y : Type*} [NormedAddCommGroup Y] (K : Set H) (f : H → Y) :
    compactSupSeminorm K f = sSup ((fun x : H ↦ ‖f x‖) '' K) := (rfl)

/-- `compactSupSeminorm` vanishes on the empty set `∅`. -/
theorem compactSupSeminorm_empty {H Y : Type*} [NormedAddCommGroup Y] (f : H → Y) :
    compactSupSeminorm (∅ : Set H) f = 0 := by
  simp

/-- `compactSupSeminorm` vanishes on the zero function. -/
theorem compactSupSeminorm_zero {H Y : Type*} [NormedAddCommGroup Y] (K : Set H) :
    compactSupSeminorm K (0 : H → Y) = 0 := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  · have himg : (fun x : H ↦ ‖(0 : H → Y) x‖) '' K = {0} := by
      ext r; simp [hne]
    rw [compactSupSeminorm_def, himg, csSup_singleton]

/-- `compactSupSeminorm K f` is unconditionally nonnegative. -/
theorem compactSupSeminorm_nonneg {H Y : Type*} [NormedAddCommGroup Y] (K : Set H) (f : H → Y) :
    0 ≤ compactSupSeminorm K f :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- Pointwise domination `‖f x‖ ≤ compactSupSeminorm K f` for every `x ∈ K` when `K` is compact
and `f` is continuous on `K`. -/
theorem norm_apply_le_compactSupSeminorm {H Y : Type*} [TopologicalSpace H] [NormedAddCommGroup Y]
    {K : Set H} (hK : IsCompact K) {f : H → Y} (hf : ContinuousOn f K) {x : H} (hx : x ∈ K) :
    ‖f x‖ ≤ compactSupSeminorm K f :=
  le_csSup (hK.image_of_continuousOn hf.norm).bddAbove ⟨x, hx, rfl⟩

/-- Upper-bound characterization of `compactSupSeminorm K f ≤ C` for `0 ≤ C`, compact `K`, and
`ContinuousOn f K`. -/
theorem compactSupSeminorm_le_iff {H Y : Type*} [TopologicalSpace H] [NormedAddCommGroup Y]
    {K : Set H} (hK : IsCompact K) {f : H → Y} (hf : ContinuousOn f K) {C : ℝ} (hC : 0 ≤ C) :
    compactSupSeminorm K f ≤ C ↔ ∀ x ∈ K, ‖f x‖ ≤ C := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp [hC]
  · refine ⟨fun h x hx ↦ (norm_apply_le_compactSupSeminorm hK hf hx).trans h, fun h ↦ ?_⟩
    exact csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

/-- Triangle inequality for `compactSupSeminorm` on compact sets. -/
theorem compactSupSeminorm_add_le {H Y : Type*} [TopologicalSpace H] [NormedAddCommGroup Y]
    {K : Set H} (hK : IsCompact K) {f g : H → Y} (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    compactSupSeminorm K (f + g) ≤ compactSupSeminorm K f + compactSupSeminorm K g := by
  rw [compactSupSeminorm_le_iff hK (hf.add hg)
    (add_nonneg (compactSupSeminorm_nonneg K f) (compactSupSeminorm_nonneg K g))]
  intro x hx
  exact (norm_add_le (f x) (g x)).trans
    (add_le_add (norm_apply_le_compactSupSeminorm hK hf hx)
      (norm_apply_le_compactSupSeminorm hK hg hx))

/-- Homogeneous scaling of `compactSupSeminorm` under scalar multiplication. -/
theorem compactSupSeminorm_smul {H 𝕜 Y : Type*} [TopologicalSpace H] [NormedField 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {K : Set H} (hK : IsCompact K) (c : 𝕜)
    {f : H → Y} (hf : ContinuousOn f K) :
    compactSupSeminorm K (c • f) = ‖c‖ * compactSupSeminorm K f := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  · refine le_antisymm ?_ ?_
    · rw [compactSupSeminorm_le_iff hK (hf.const_smul c)
        (mul_nonneg (norm_nonneg c) (compactSupSeminorm_nonneg K f))]
      intro x hx
      rw [Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_apply_le_compactSupSeminorm hK hf hx) (norm_nonneg c)
    · by_cases hc : c = 0
      · rw [hc, zero_smul, compactSupSeminorm_zero, norm_zero, zero_mul]
      · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
        rw [← le_div_iff₀' hpos, compactSupSeminorm_le_iff hK hf
          (div_nonneg (compactSupSeminorm_nonneg K (c • f)) hpos.le)]
        intro x hx
        rw [le_div_iff₀' hpos, ← norm_smul]
        exact norm_apply_le_compactSupSeminorm hK (hf.const_smul c) hx

end CompactSupSeminorm

/-! ### Integral ridge networks over vector measures -/

section IntegralNetwork

/-- **Integral ridge network** $S_\sigma[\Gamma](x) = \int_{H \times \mathbb{R}} \sigma(\langle a,
x\rangle_{\mathbb{R}} - b) \, \mathrm{d}\Gamma(a, b)$ associated with activation $\sigma :
\mathbb{R} \to \mathbb{K}$ and coefficient vector measure $\Gamma : \mathrm{VectorMeasure}(H \times
\mathbb{R}, Y)$. -/
noncomputable def integralRidgeNet {H 𝕜 Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y]
    [IsScalarTower ℝ 𝕜 Y] (σ : ℝ → 𝕜) (Γ : VectorMeasure (H × ℝ) Y) (x : H) : Y :=
  ∫ᵛ θ, σ (⟪θ.1, x⟫_ℝ - θ.2) ∂[ContinuousLinearMap.lsmul ℝ 𝕜; Γ]

/-- Function-level unfolding of `integralRidgeNet`. -/
theorem integralRidgeNet_def {H 𝕜 Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y]
    [IsScalarTower ℝ 𝕜 Y] (σ : ℝ → 𝕜) (Γ : VectorMeasure (H × ℝ) Y) :
    integralRidgeNet σ Γ =
      fun x : H ↦ ∫ᵛ θ, σ (⟪θ.1, x⟫_ℝ - θ.2) ∂[ContinuousLinearMap.lsmul ℝ 𝕜; Γ] := (rfl)

/-- Pointwise evaluation of `integralRidgeNet`. -/
@[simp, grind =]
theorem integralRidgeNet_apply {H 𝕜 Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y]
    [IsScalarTower ℝ 𝕜 Y] (σ : ℝ → 𝕜) (Γ : VectorMeasure (H × ℝ) Y) (x : H) :
    integralRidgeNet σ Γ x =
      ∫ᵛ θ, σ (⟪θ.1, x⟫_ℝ - θ.2) ∂[ContinuousLinearMap.lsmul ℝ 𝕜; Γ] := (rfl)

/-- The integral network of the zero vector measure vanishes identically. -/
@[simp]
theorem integralRidgeNet_zero_measure {H 𝕜 Y : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [RCLike 𝕜] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] (σ : ℝ → 𝕜) :
    integralRidgeNet σ (0 : VectorMeasure (H × ℝ) Y) = 0 := by
  ext x; simp [integralRidgeNet_apply]

/-- Single-atom Dirac synthesis: for `[BorelSpace H]` and any `σ : ℝ → 𝕜`, the integral ridge
network of `VectorMeasure.dirac (a, b) v` evaluates to `σ (⟪a, x⟫_ℝ - b) • v`. -/
theorem integralRidgeNet_dirac {H 𝕜 Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] [CompleteSpace Y]
    (σ : ℝ → 𝕜) (a : H) (b : ℝ) (v : Y) (x : H) :
    integralRidgeNet σ (VectorMeasure.dirac (a, b) v) x = σ (⟪a, x⟫_ℝ - b) • v := by
  rw [integralRidgeNet_apply, VectorMeasure.integral_dirac]
  rfl

/-- **Synthesis of finite atomic measures equals `finiteWidthRidgeNet`.** For any activation
`σ : ℝ → 𝕜`, the integral ridge network of `∑ j : Fin N, VectorMeasure.dirac (a j, b j) (v j)` is
identically `finiteWidthRidgeNet σ a b v`. -/
theorem integralRidgeNet_sum_dirac_eq_finiteWidthRidgeNet {H 𝕜 Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] [CompleteSpace Y]
    (σ : ℝ → 𝕜) {N : ℕ} (a : Fin N → H) (b : Fin N → ℝ) (v : Fin N → Y) :
    integralRidgeNet σ (∑ j : Fin N, VectorMeasure.dirac (a j, b j) (v j)) =
      finiteWidthRidgeNet σ a b v := by
  ext x
  rw [integralRidgeNet_apply]
  have hint (j : Fin N) :
      (VectorMeasure.dirac (a j, b j) (v j)).Integrable
        (fun θ : H × ℝ ↦ σ (⟪θ.1, x⟫_ℝ - θ.2)) := by
    rw [VectorMeasure.Integrable, VectorMeasure.variation_dirac]
    exact Integrable.smul_measure (integrable_dirac eNorm_lt_top) ENNReal.coe_ne_top
  rw [VectorMeasure.integral_finsetSum_vectorMeasure fun j _ ↦ hint j]
  simp [finiteWidthRidgeNet_apply, VectorMeasure.integral_dirac]

/-- **Bochner density synthesis (`Γ = γ λ`).** Whenever `γ ∈ L¹(lam; Y)` for a reference measure
`lam` on `H × ℝ` and `Y` is a complete `𝕜`-inner-product space,
`integralRidgeNet σ (lam.withDensityᵥ γ) x = ∫ θ, σ (⟪θ.1, x⟫_ℝ - θ.2) • γ θ ∂lam`. -/
theorem integralRidgeNet_withDensityᵥ {H 𝕜 Y : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [RCLike 𝕜] [NormedAddCommGroup Y]
    [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] [CompleteSpace Y]
    (σ : ℝ → 𝕜) {lam : Measure (H × ℝ)} {γ : H × ℝ → Y} (hγ : Integrable γ lam) (x : H) :
    integralRidgeNet σ (lam.withDensityᵥ γ) x =
      ∫ θ : H × ℝ, σ (⟪θ.1, x⟫_ℝ - θ.2) • γ θ ∂lam :=
  VectorMeasure.integral_lsmul_withDensityᵥ hγ _

/-- **Polar decomposition synthesis (`Γ = h |Γ|`).** On a complete `𝕜`-inner-product space `Y`,
every bounded-variation coefficient measure `Γ` satisfies
`integralRidgeNet σ Γ x = ∫ θ, σ (⟪θ.1, x⟫_ℝ - θ.2) • polarDensity 𝕜 Γ θ ∂Γ.variation`. -/
theorem integralRidgeNet_eq_bochner_polarDensity {H 𝕜 Y : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [RCLike 𝕜] [NormedAddCommGroup Y]
    [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] [CompleteSpace Y]
    (σ : ℝ → 𝕜) (Γ : VectorMeasure (H × ℝ) Y) [Γ.HasBoundedVariation] (x : H) :
    integralRidgeNet σ Γ x =
      ∫ θ : H × ℝ, σ (⟪θ.1, x⟫_ℝ - θ.2) • VectorMeasure.polarDensity 𝕜 Γ θ ∂Γ.variation :=
  VectorMeasure.integral_lsmul_eq_bochner_polarDensity 𝕜 Γ _

end IntegralNetwork

/-! ### First-moment integrability and global Lipschitz continuity -/

section LipschitzMoment

variable {H 𝕜 Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [RCLike 𝕜] [NormedAddCommGroup Y]

/-- **First-moment neuron integrability.** If `σ : ℝ → 𝕜` is globally Lipschitz
(`LipschitzWith L σ`) and `∫ (1 + ‖θ.1‖ + |θ.2|) ∂Γ.variation < ∞`, then for every input `x : H`
the neuron function `θ ↦ σ (⟪θ.1, x⟫_ℝ - θ.2)` is `Γ.Integrable`. -/
theorem integrable_ridgeNeuron_of_lipschitz {σ : ℝ → 𝕜} {L : ℝ≥0} (hσ : LipschitzWith L σ)
    {Γ : VectorMeasure (H × ℝ) Y}
    (hmom : Integrable (fun θ : H × ℝ ↦ 1 + ‖θ.1‖ + |θ.2|) Γ.variation) (x : H) :
    Γ.Integrable (fun θ : H × ℝ ↦ σ (⟪θ.1, x⟫_ℝ - θ.2)) := by
  have hcont : Continuous (fun θ : H × ℝ ↦ σ (⟪θ.1, x⟫_ℝ - θ.2)) :=
    hσ.continuous.comp ((continuous_fst.inner continuous_const).sub continuous_snd)
  let C : ℝ := ‖σ 0‖ + (L : ℝ) * (‖x‖ + 1)
  refine (hmom.const_mul C).mono' hcont.aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
  have hlip : ‖σ (⟪θ.1, x⟫_ℝ - θ.2) - σ 0‖ ≤ (L : ℝ) * |⟪θ.1, x⟫_ℝ - θ.2| := by
    simpa [dist_eq_norm, Real.dist_eq] using hσ.dist_le_mul (⟪θ.1, x⟫_ℝ - θ.2) 0
  have h1 : ‖σ (⟪θ.1, x⟫_ℝ - θ.2)‖ ≤ ‖σ 0‖ + (L : ℝ) * |⟪θ.1, x⟫_ℝ - θ.2| := by
    calc ‖σ (⟪θ.1, x⟫_ℝ - θ.2)‖
      _ = ‖(σ (⟪θ.1, x⟫_ℝ - θ.2) - σ 0) + σ 0‖ := by abel_nf
      _ ≤ ‖σ (⟪θ.1, x⟫_ℝ - θ.2) - σ 0‖ + ‖σ 0‖ := norm_add_le _ _
      _ ≤ ‖σ 0‖ + (L : ℝ) * |⟪θ.1, x⟫_ℝ - θ.2| := by linarith
  have h2 : |⟪θ.1, x⟫_ℝ - θ.2| ≤ ‖θ.1‖ * ‖x‖ + |θ.2| := by
    calc |⟪θ.1, x⟫_ℝ - θ.2|
      _ ≤ |⟪θ.1, x⟫_ℝ| + |θ.2| := abs_sub _ _
      _ ≤ ‖θ.1‖ * ‖x‖ + |θ.2| := add_le_add (abs_real_inner_le_norm θ.1 x) le_rfl
  refine h1.trans ?_
  have hLx_nn : 0 ≤ (L : ℝ) * ‖x‖ := mul_nonneg (NNReal.coe_nonneg L) (norm_nonneg x)
  have h3 : (L : ℝ) * |⟪θ.1, x⟫_ℝ - θ.2| ≤ (L : ℝ) * (‖θ.1‖ * ‖x‖ + |θ.2|) :=
    mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg L)
  have h4 : ‖σ 0‖ + (L : ℝ) * (‖θ.1‖ * ‖x‖ + |θ.2|) ≤
      (‖σ 0‖ + (L : ℝ) * (‖x‖ + 1)) * (1 + ‖θ.1‖ + |θ.2|) := by
    have hθ1 : 0 ≤ ‖θ.1‖ := norm_nonneg θ.1
    have hθ2 : 0 ≤ |θ.2| := abs_nonneg θ.2
    have hσ0 : 0 ≤ ‖σ 0‖ := norm_nonneg (σ 0)
    have hL : 0 ≤ (L : ℝ) := NNReal.coe_nonneg L
    nlinarith [mul_nonneg hLx_nn hθ1, mul_nonneg hLx_nn hθ2]
  dsimp only [C]
  linarith

variable [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]

/-- **Global Lipschitz difference bound for `integralRidgeNet`.** Under `LipschitzWith L σ` and
the first-moment condition `Integrable (fun θ ↦ 1 + ‖θ.1‖ + |θ.2|) Γ.variation`,
`‖integralRidgeNet σ Γ x - integralRidgeNet σ Γ y‖ ≤ L * (∫ θ, ‖θ.1‖ ∂Γ.variation) * ‖x - y‖`. -/
theorem norm_integralRidgeNet_sub_le {σ : ℝ → 𝕜} {L : ℝ≥0}
    (hσ : LipschitzWith L σ) {Γ : VectorMeasure (H × ℝ) Y}
    (hmom : Integrable (fun θ : H × ℝ ↦ 1 + ‖θ.1‖ + |θ.2|) Γ.variation) (x y : H) :
    ‖integralRidgeNet σ Γ x - integralRidgeNet σ Γ y‖ ≤
      (L : ℝ) * (∫ θ : H × ℝ, ‖θ.1‖ ∂Γ.variation) * ‖x - y‖ := by
  have hx := integrable_ridgeNeuron_of_lipschitz hσ hmom x
  have hy := integrable_ridgeNeuron_of_lipschitz hσ hmom y
  have ha_int : Integrable (fun θ : H × ℝ ↦ ‖θ.1‖) Γ.variation := by
    refine hmom.mono' continuous_fst.norm.aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg θ.1)]
    linarith [abs_nonneg θ.2]
  rw [integralRidgeNet_apply, integralRidgeNet_apply, ← VectorMeasure.integral_sub hx hy]
  have hB : ‖(ContinuousLinearMap.lsmul ℝ 𝕜 : 𝕜 →L[ℝ] Y →L[ℝ] Y)‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun c ↦ opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp [norm_smul]
  have hnorm : ‖∫ᵛ θ, (σ (⟪θ.1, x⟫_ℝ - θ.2) - σ (⟪θ.1, y⟫_ℝ - θ.2))
      ∂[ContinuousLinearMap.lsmul ℝ 𝕜; Γ]‖ ≤
        ∫ θ : H × ℝ, ‖σ (⟪θ.1, x⟫_ℝ - θ.2) - σ (⟪θ.1, y⟫_ℝ - θ.2)‖ ∂Γ.variation := by
    refine VectorMeasure.norm_integral_le_integral_norm.trans ?_
    exact mul_le_of_le_one_left (integral_nonneg fun _ ↦ norm_nonneg _) hB
  refine hnorm.trans ?_
  have hmono : ∫ θ : H × ℝ, ‖σ (⟪θ.1, x⟫_ℝ - θ.2) - σ (⟪θ.1, y⟫_ℝ - θ.2)‖ ∂Γ.variation ≤
      ∫ θ : H × ℝ, (L : ℝ) * ‖x - y‖ * ‖θ.1‖ ∂Γ.variation := by
    refine integral_mono (hx.sub hy).norm (ha_int.const_mul ((L : ℝ) * ‖x - y‖)) fun θ ↦ ?_
    have hlip : ‖σ (⟪θ.1, x⟫_ℝ - θ.2) - σ (⟪θ.1, y⟫_ℝ - θ.2)‖ ≤
        (L : ℝ) * |(⟪θ.1, x⟫_ℝ - θ.2) - (⟪θ.1, y⟫_ℝ - θ.2)| := by
      simpa [dist_eq_norm, Real.dist_eq] using
        hσ.dist_le_mul (⟪θ.1, x⟫_ℝ - θ.2) (⟪θ.1, y⟫_ℝ - θ.2)
    have hin : |(⟪θ.1, x⟫_ℝ - θ.2) - (⟪θ.1, y⟫_ℝ - θ.2)| ≤ ‖θ.1‖ * ‖x - y‖ := by
      rw [show (⟪θ.1, x⟫_ℝ - θ.2) - (⟪θ.1, y⟫_ℝ - θ.2) = ⟪θ.1, x - y⟫_ℝ by
        rw [inner_sub_right]; ring]
      exact abs_real_inner_le_norm θ.1 (x - y)
    exact hlip.trans (by nlinarith [NNReal.coe_nonneg L])
  refine hmono.trans_eq ?_
  rw [integral_const_mul]
  ring

/-- **Continuity of `integralRidgeNet` under the Lipschitz moment condition.** -/
theorem continuous_integralRidgeNet_of_lipschitz {σ : ℝ → 𝕜} {L : ℝ≥0}
    (hσ : LipschitzWith L σ) {Γ : VectorMeasure (H × ℝ) Y}
    (hmom : Integrable (fun θ : H × ℝ ↦ 1 + ‖θ.1‖ + |θ.2|) Γ.variation) :
    Continuous (integralRidgeNet σ Γ) := by
  let M : ℝ := max (∫ θ : H × ℝ, ‖θ.1‖ ∂Γ.variation) 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  let K : ℝ≥0 := ⟨(L : ℝ) * M, mul_nonneg (NNReal.coe_nonneg L) hM_nn⟩
  refine (LipschitzWith.of_dist_le_mul (K := K) fun x y ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  refine (norm_integralRidgeNet_sub_le hσ hmom x y).trans ?_
  change (L : ℝ) * (∫ θ : H × ℝ, ‖θ.1‖ ∂Γ.variation) * ‖x - y‖ ≤ ((L : ℝ) * M) * ‖x - y‖
  gcongr
  exact le_max_left _ _

end LipschitzMoment

/-! ### Infinite-dimensional witness on `ℓ²(ℕ, ℝ)` into `ℓ²(ℕ, ℂ)` -/

section Witness

/-- Non-vacuous infinite-dimensional witness: on `H = ℓ²(ℕ, ℝ)` with output Hilbert space
`Y = ℓ²(ℕ, ℂ)` and complexified ReLU activation `t ↦ (max t 0 : ℂ)`, a nonzero Dirac coefficient
measure satisfies `HasBoundedVariation`, the first-moment integrability condition, and produces a
continuous nonzero `integralRidgeNet` agreeing with `finiteWidthRidgeNet`. -/
theorem exists_hilbertIntegralRidgeNet_l2_witness :
    let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
    have : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
    ∃ (a₀ : ℓ^2(ℕ, ℝ)) (v₀ : ℓ^2(ℕ, ℂ)) (Γ : VectorMeasure (ℓ^2(ℕ, ℝ) × ℝ) ℓ^2(ℕ, ℂ)),
      Γ.HasBoundedVariation ∧
      Integrable (fun θ : ℓ^2(ℕ, ℝ) × ℝ ↦ 1 + ‖θ.1‖ + |θ.2|) Γ.variation ∧
      Continuous (integralRidgeNet (fun t : ℝ ↦ ((max t 0 : ℝ) : ℂ)) Γ) ∧
      integralRidgeNet (fun t : ℝ ↦ ((max t 0 : ℝ) : ℂ)) Γ a₀ = v₀ ∧
      v₀ ≠ 0 := by
  let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
  have : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
  let a₀ : ℓ^2(ℕ, ℝ) := lp.single 2 0 (1 : ℝ)
  let v₀ : ℓ^2(ℕ, ℂ) := lp.single 2 0 (1 : ℂ)
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have h1 : (v₀ : ℕ → ℂ) 0 = 0 := by simp [h0]
    simp [v₀] at h1
  let Γ : VectorMeasure (ℓ^2(ℕ, ℝ) × ℝ) ℓ^2(ℕ, ℂ) := VectorMeasure.dirac (a₀, (0 : ℝ)) v₀
  have hmom : Integrable (fun θ : ℓ^2(ℕ, ℝ) × ℝ ↦ 1 + ‖θ.1‖ + |θ.2|) Γ.variation := by
    rw [show Γ.variation = ‖v₀‖₊ • Measure.dirac (a₀, (0 : ℝ)) from
      VectorMeasure.variation_dirac]
    exact Integrable.smul_measure (integrable_dirac eNorm_lt_top) ENNReal.coe_ne_top
  have hlip : LipschitzWith 1 (fun t : ℝ ↦ ((max t 0 : ℝ) : ℂ)) := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    simp only [NNReal.coe_one, one_mul, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, Real.dist_eq]
    rcases le_total s 0 with hs | hs <;> rcases le_total t 0 with ht | ht
    · rw [max_eq_right hs, max_eq_right ht, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [max_eq_right hs, max_eq_left ht, zero_sub, abs_neg, abs_of_nonneg ht]
      linarith [neg_le_abs (s - t)]
    · rw [max_eq_left hs, max_eq_right ht, sub_zero, abs_of_nonneg hs]
      linarith [le_abs_self (s - t)]
    · rw [max_eq_left hs, max_eq_left ht]
  have ha₀_norm : ⟪a₀, a₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    have hn : ‖a₀‖ = 1 := by simp [a₀]
    rw [hn, one_pow]
  refine ⟨a₀, v₀, Γ, inferInstance, hmom,
    continuous_integralRidgeNet_of_lipschitz hlip hmom, ?_, hv₀_ne⟩
  rw [integralRidgeNet_dirac, ha₀_norm]
  simp

end Witness

end NeuralNetwork
