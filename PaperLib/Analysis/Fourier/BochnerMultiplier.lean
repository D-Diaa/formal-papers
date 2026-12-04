module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.Fourier.BandLimited
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import PaperLib.Analysis.InnerProductSpace.MinimalFrame
public import TauCeti.Analysis.Fourier.L2Multiplier
public import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
public import TauCeti.MeasureTheory.Function.Lp.One

import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Angular-Frequency Fourier Multipliers, Sobolev Norms, and Annular Partition Frames

This module develops bounded $L^2$ multipliers adapted to the unitary angular-frequency
Bochner–Plancherel transform `MeasureTheory.Lp.bochnerPlancherelEquiv` on finite-dimensional real
inner product spaces $E$ valued in complex Hilbert spaces $H$, together with the angular-frequency
weight characterization of Bessel-potential Sobolev spaces $H^{p, 2}(\mathbb{R}; \mathbb{C})$ and
orthogonal Fourier-band partition frames.

## Main declarations

* `MeasureTheory.Lp.bochnerFourierMultiplierCLM`: the angular-frequency $L^2$ Fourier multiplier
  `f ↦ (bochnerPlancherelEquiv E H).symm (m • bochnerPlancherelEquiv E H f)` for
  `m ∈ L^∞(E; ℂ)`.
* `MeasureTheory.Lp.bochnerFourierMultiplierCLM_def`,
  `MeasureTheory.Lp.bochnerFourierMultiplierCLM_apply`,
  `MeasureTheory.Lp.bochnerPlancherelEquiv_bochnerFourierMultiplierCLM`,
  `MeasureTheory.Lp.eq_bochnerFourierMultiplierCLM_iff`,
  `MeasureTheory.Lp.bochnerFourierMultiplierCLM_eq_fourierMultiplierCLM`: characterization and link
  to `MeasureTheory.Lp.fourierMultiplierCLM` via $2\pi$ frequency rescaling.
* `MeasureTheory.Lp.norm_bochnerFourierMultiplierCLM_apply_le`,
  `MeasureTheory.Lp.norm_bochnerFourierMultiplierCLM_le`,
  `MeasureTheory.Lp.bochnerFourierMultiplierCLM_zero`,
  `MeasureTheory.Lp.bochnerFourierMultiplierCLM_add`,
  `MeasureTheory.Lp.bochnerFourierMultiplierCLM_sum`,
  `MeasureTheory.Lp.bochnerFourierMultiplierCLM_smul`,
  `MeasureTheory.Lp.bochnerFourierMultiplierCLM_of_ae_eq_const`,
  `MeasureTheory.Lp.bochnerFourierMultiplierCLM_one`,
  `MeasureTheory.Lp.bochnerFourierMultiplierCLM_compL`,
  `MeasureTheory.Lp.bochnerFourierMultiplierCLM_apply_apply`,
  `MeasureTheory.Lp.adjoint_bochnerFourierMultiplierCLM`,
  `MeasureTheory.Lp.isSelfAdjoint_bochnerFourierMultiplierCLM_of_ae_real`,
  `MeasureTheory.Lp.inner_bochnerFourierMultiplierCLM_apply`,
  `MeasureTheory.Lp.inner_bochnerFourierMultiplierCLM_nonneg_of_ae_nonneg`,
  `MeasureTheory.Lp.hasSum_norm_sq_bochnerFourierMultiplierCLM_indicator`,
  `MeasureTheory.Lp.tsum_norm_sq_bochnerFourierMultiplierCLM_indicator`,
  `MeasureTheory.Lp.tendsto_bochnerFourierMultiplierCLM_apply`: multiplier calculus, partition
  energy identity, and dominated strong convergence.
* `TemperedDistribution.memSobolev_two_iff_memLp_bochnerPlancherel`,
  `MeasureTheory.integral_one_add_sq_rpow_mul_norm_bochnerPlancherel_le`: angular-frequency weight
  characterization and $(2\pi)^{2p}$ integral bound for $H^{p, 2}(\mathbb{R}; \mathbb{C})$.
* `MeasureTheory.Lp.isHilbertFrame_bochnerFourierMultiplierCLM_indicator`,
  `MeasureTheory.Lp.isTightFrame_bochnerFourierMultiplierCLM_indicator`,
  `MeasureTheory.Lp.isParsevalFrame_bochnerFourierMultiplierCLM_indicator`,
  `MeasureTheory.Lp.not_isMinimalFamily_bochnerFourierMultiplierCLM_indicator_finTwo`,
  `MeasureTheory.Lp.exists_partition_tightFrame_nonMinimal_real`: Fourier-annulus partition frames
  and non-minimality witness.
-/

public section
noncomputable section

open MeasureTheory Filter Set ContinuousLinearMap Function
open scoped ENNReal NNReal FourierTransform ComplexInnerProductSpace InnerProductSpace
open scoped SchwartzMap BesselPotentialSpace Topology

namespace MeasureTheory.Lp

section MultiplierDefinition

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (H) in
/-- The **angular-frequency `L²` Fourier multiplier** on `L²(E; H)` with essentially bounded
symbol `m : Lp (α := E) ℂ ∞ volume`, defined as
`f ↦ (bochnerPlancherelEquiv E H).symm (m • bochnerPlancherelEquiv E H f)`. -/
def bochnerFourierMultiplierCLM (m : Lp (α := E) ℂ ∞ volume) :
    Lp (α := E) H 2 volume →L[ℂ] Lp (α := E) H 2 volume :=
  (bochnerPlancherelEquiv E H).symm.toLinearIsometry.toContinuousLinearMap ∘L
    (lsmul ℂ ℂ : ℂ →L[ℂ] H →L[ℂ] H).holderL volume ∞ 2 2 m ∘L
      (bochnerPlancherelEquiv E H).toLinearIsometry.toContinuousLinearMap

/-- Definitional unfolding of `bochnerFourierMultiplierCLM`. -/
theorem bochnerFourierMultiplierCLM_def (m : Lp (α := E) ℂ ∞ volume) :
    bochnerFourierMultiplierCLM (E := E) H m =
      (bochnerPlancherelEquiv E H).symm.toLinearIsometry.toContinuousLinearMap ∘L
        (lsmul ℂ ℂ : ℂ →L[ℂ] H →L[ℂ] H).holderL volume ∞ 2 2 m ∘L
          (bochnerPlancherelEquiv E H).toLinearIsometry.toContinuousLinearMap := by
  rfl

/-- Pointwise evaluation formula for `bochnerFourierMultiplierCLM`. -/
theorem bochnerFourierMultiplierCLM_apply (m : Lp (α := E) ℂ ∞ volume)
    (f : Lp (α := E) H 2 volume) :
    bochnerFourierMultiplierCLM H m f =
      (bochnerPlancherelEquiv E H).symm
        (m • bochnerPlancherelEquiv E H f : Lp (α := E) H 2 volume) := by
  rw [bochnerFourierMultiplierCLM_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  refine congrArg (bochnerPlancherelEquiv E H).symm (Lp.ext ?_)
  filter_upwards [(lsmul ℂ ℂ : ℂ →L[ℂ] H →L[ℂ] H).coeFn_holder (r := 2) m
      (bochnerPlancherelEquiv E H f),
    coeFn_lpSMul (r := 2) m (bochnerPlancherelEquiv E H f)] with ξ h₁ h₂
  simp [h₁, h₂]

/-- On the angular Fourier side, `bochnerFourierMultiplierCLM H m` acts by pointwise scalar
multiplication by `m`. -/
@[simp]
theorem bochnerPlancherelEquiv_bochnerFourierMultiplierCLM (m : Lp (α := E) ℂ ∞ volume)
    (f : Lp (α := E) H 2 volume) :
    bochnerPlancherelEquiv E H (bochnerFourierMultiplierCLM H m f) =
      (m • bochnerPlancherelEquiv E H f : Lp (α := E) H 2 volume) := by
  rw [bochnerFourierMultiplierCLM_apply, (bochnerPlancherelEquiv E H).apply_symm_apply]

/-- A bounded operator on `L²(E; H)` equals `bochnerFourierMultiplierCLM H m` iff it acts by
multiplication by `m` after `bochnerPlancherelEquiv E H`. -/
theorem eq_bochnerFourierMultiplierCLM_iff
    {T : Lp (α := E) H 2 volume →L[ℂ] Lp (α := E) H 2 volume}
    {m : Lp (α := E) ℂ ∞ volume} :
    T = bochnerFourierMultiplierCLM H m ↔
      ∀ f, bochnerPlancherelEquiv E H (T f) =
        (m • bochnerPlancherelEquiv E H f : Lp (α := E) H 2 volume) := by
  refine ⟨fun h f ↦ h ▸ bochnerPlancherelEquiv_bochnerFourierMultiplierCLM m f, fun h ↦ ?_⟩
  ext1 f
  exact (bochnerPlancherelEquiv E H).injective
    ((h f).trans (bochnerPlancherelEquiv_bochnerFourierMultiplierCLM m f).symm)

/-- Pointwise `L²` norm bound `‖bochnerFourierMultiplierCLM H m f‖ ≤ ‖m‖ * ‖f‖`. -/
theorem norm_bochnerFourierMultiplierCLM_apply_le (m : Lp (α := E) ℂ ∞ volume)
    (f : Lp (α := E) H 2 volume) :
    ‖bochnerFourierMultiplierCLM H m f‖ ≤ ‖m‖ * ‖f‖ := by
  rw [← norm_bochnerPlancherelEquiv (bochnerFourierMultiplierCLM H m f),
    bochnerPlancherelEquiv_bochnerFourierMultiplierCLM, ← norm_bochnerPlancherelEquiv f]
  exact Lp.norm_smul_le m (bochnerPlancherelEquiv E H f)

/-- Operator norm bound `‖bochnerFourierMultiplierCLM H m‖ ≤ ‖m‖`. -/
theorem norm_bochnerFourierMultiplierCLM_le (m : Lp (α := E) ℂ ∞ volume) :
    ‖bochnerFourierMultiplierCLM (E := E) H m‖ ≤ ‖m‖ :=
  opNorm_le_bound _ (norm_nonneg m) (norm_bochnerFourierMultiplierCLM_apply_le m)

end MultiplierDefinition

section MultiplierAlgebra

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The multiplier with zero symbol is the zero operator. -/
@[simp]
theorem bochnerFourierMultiplierCLM_zero :
    bochnerFourierMultiplierCLM (E := E) H (0 : Lp (α := E) ℂ ∞ volume) = 0 := by
  ext1 f
  simp [bochnerFourierMultiplierCLM_apply]

/-- Additivity of `bochnerFourierMultiplierCLM` in the symbol. -/
theorem bochnerFourierMultiplierCLM_add (m₁ m₂ : Lp (α := E) ℂ ∞ volume) :
    bochnerFourierMultiplierCLM (E := E) H (m₁ + m₂) =
      bochnerFourierMultiplierCLM H m₁ + bochnerFourierMultiplierCLM H m₂ := by
  ext1 f
  simp [bochnerFourierMultiplierCLM_apply, Lp.smul_add]

/-- Negation of the symbol negates `bochnerFourierMultiplierCLM`. -/
theorem bochnerFourierMultiplierCLM_neg (m : Lp (α := E) ℂ ∞ volume) :
    bochnerFourierMultiplierCLM (E := E) H (-m) = -bochnerFourierMultiplierCLM H m := by
  ext1 f
  simp [bochnerFourierMultiplierCLM_apply]

/-- Subtraction of symbols in `bochnerFourierMultiplierCLM`. -/
theorem bochnerFourierMultiplierCLM_sub (m₁ m₂ : Lp (α := E) ℂ ∞ volume) :
    bochnerFourierMultiplierCLM (E := E) H (m₁ - m₂) =
      bochnerFourierMultiplierCLM H m₁ - bochnerFourierMultiplierCLM H m₂ := by
  rw [sub_eq_add_neg, bochnerFourierMultiplierCLM_add, bochnerFourierMultiplierCLM_neg,
    ← sub_eq_add_neg]

/-- Finite sums of symbols pass out of `bochnerFourierMultiplierCLM`. -/
theorem bochnerFourierMultiplierCLM_sum {ι : Type*} (s : Finset ι)
    (m : ι → Lp (α := E) ℂ ∞ volume) :
    bochnerFourierMultiplierCLM (E := E) H (∑ i ∈ s, m i) =
      ∑ i ∈ s, bochnerFourierMultiplierCLM H (m i) :=
  map_sum (AddMonoidHom.mk' (bochnerFourierMultiplierCLM H) bochnerFourierMultiplierCLM_add) m s

/-- Complex homogeneity of `bochnerFourierMultiplierCLM` in the symbol. -/
theorem bochnerFourierMultiplierCLM_smul (c : ℂ) (m : Lp (α := E) ℂ ∞ volume) :
    bochnerFourierMultiplierCLM (E := E) H (c • m) = c • bochnerFourierMultiplierCLM H m := by
  ext1 f
  simp [bochnerFourierMultiplierCLM_apply, Lp.smul_assoc]

/-- A multiplier whose symbol is almost everywhere equal to a constant `c` equals `c • id`. -/
theorem bochnerFourierMultiplierCLM_of_ae_eq_const {m : Lp (α := E) ℂ ∞ volume} {c : ℂ}
    (hm : m =ᵐ[volume] fun _ ↦ c) :
    bochnerFourierMultiplierCLM (E := E) H m = c • ContinuousLinearMap.id ℂ _ := by
  ext1 f
  have hsmul : (m • bochnerPlancherelEquiv E H f : Lp (α := E) H 2 volume) =
      c • bochnerPlancherelEquiv E H f := by
    apply Lp.ext
    filter_upwards [coeFn_lpSMul (r := 2) m (bochnerPlancherelEquiv E H f),
      Lp.coeFn_smul c (bochnerPlancherelEquiv E H f), hm] with ξ h₁ h₂ h₃
    simp [h₁, h₂, h₃]
  simp [bochnerFourierMultiplierCLM_apply, hsmul]

/-- The multiplier with constant symbol `1` is the identity operator. -/
@[simp]
theorem bochnerFourierMultiplierCLM_one :
    bochnerFourierMultiplierCLM (E := E) H (1 : Lp (α := E) ℂ ∞ volume) =
      ContinuousLinearMap.id ℂ _ := by
  rw [bochnerFourierMultiplierCLM_of_ae_eq_const (c := 1) Lp.coeFn_one, one_smul]

/-- Composition of two angular-frequency Fourier multipliers multiplies their symbols. -/
theorem bochnerFourierMultiplierCLM_compL (m₁ m₂ : Lp (α := E) ℂ ∞ volume) :
    bochnerFourierMultiplierCLM (E := E) H m₁ ∘L bochnerFourierMultiplierCLM H m₂ =
      bochnerFourierMultiplierCLM H (m₁ • m₂ : Lp (α := E) ℂ ∞ volume) := by
  refine eq_bochnerFourierMultiplierCLM_iff.2 fun f ↦ Lp.ext ?_
  simp only [ContinuousLinearMap.comp_apply, bochnerPlancherelEquiv_bochnerFourierMultiplierCLM]
  filter_upwards
    [coeFn_lpSMul (r := 2) m₁ (m₂ • bochnerPlancherelEquiv E H f : Lp (α := E) H 2 volume),
      coeFn_lpSMul (r := 2) m₂ (bochnerPlancherelEquiv E H f),
      coeFn_lpSMul (r := 2) (m₁ • m₂ : Lp (α := E) ℂ ∞ volume) (bochnerPlancherelEquiv E H f),
      coeFn_lpSMul (r := ∞) m₁ m₂] with ξ h₁ h₂ h₃ h₄
  simp [h₁, h₂, h₃, h₄, smul_smul]

/-- Iterated application of two angular-frequency Fourier multipliers. -/
theorem bochnerFourierMultiplierCLM_apply_apply (m₁ m₂ : Lp (α := E) ℂ ∞ volume)
    (f : Lp (α := E) H 2 volume) :
    bochnerFourierMultiplierCLM H m₁ (bochnerFourierMultiplierCLM H m₂ f) =
      bochnerFourierMultiplierCLM H (m₁ • m₂ : Lp (α := E) ℂ ∞ volume) f := by
  rw [← bochnerFourierMultiplierCLM_compL, ContinuousLinearMap.comp_apply]

/-- The Hilbert-space adjoint of `bochnerFourierMultiplierCLM H m` is
`bochnerFourierMultiplierCLM H (star m)`. -/
theorem adjoint_bochnerFourierMultiplierCLM (m : Lp (α := E) ℂ ∞ volume) :
    (bochnerFourierMultiplierCLM (E := E) H m).adjoint =
      bochnerFourierMultiplierCLM H (star m) := by
  refine ((eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  rw [← inner_bochnerPlancherelEquiv, bochnerPlancherelEquiv_bochnerFourierMultiplierCLM,
    ← inner_bochnerPlancherelEquiv f, bochnerPlancherelEquiv_bochnerFourierMultiplierCLM,
    L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lpSMul (r := 2) (star m) (bochnerPlancherelEquiv E H f),
    coeFn_lpSMul (r := 2) m (bochnerPlancherelEquiv E H g), Lp.coeFn_star m] with ξ h₁ h₂ h₃
  simp [h₁, h₂, h₃, inner_smul_left, inner_smul_right]

/-- If `m` is real-valued almost everywhere, then `bochnerFourierMultiplierCLM H m` is
self-adjoint. -/
theorem isSelfAdjoint_bochnerFourierMultiplierCLM_of_ae_real {m : Lp (α := E) ℂ ∞ volume}
    (hm : ∀ᵐ ξ ∂volume, (m ξ).im = 0) :
    IsSelfAdjoint (bochnerFourierMultiplierCLM (E := E) H m) := by
  have hstar : star m = m := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_star m, hm] with ξ hξ him
    rw [hξ, Pi.star_apply, RCLike.star_def, Complex.conj_eq_iff_im.mpr him]
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_bochnerFourierMultiplierCLM, hstar]

/-- Pairing `g` with `bochnerFourierMultiplierCLM H m f` on the angular Fourier side. -/
theorem inner_bochnerFourierMultiplierCLM_apply (m : Lp (α := E) ℂ ∞ volume)
    (f g : Lp (α := E) H 2 volume) :
    ⟪g, bochnerFourierMultiplierCLM H m f⟫_ℂ =
      ∫ ξ : E, m ξ * ⟪(bochnerPlancherelEquiv E H g) ξ, (bochnerPlancherelEquiv E H f) ξ⟫_ℂ := by
  rw [← inner_bochnerPlancherelEquiv, bochnerPlancherelEquiv_bochnerFourierMultiplierCLM,
    L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lpSMul (r := 2) m (bochnerPlancherelEquiv E H f)] with ξ hξ
  rw [hξ, Pi.smul_apply', inner_smul_right]

/-- Quadratic form formula for an almost-everywhere real angular-frequency multiplier. -/
theorem inner_bochnerFourierMultiplierCLM_self_of_ae_real {m : Lp (α := E) ℂ ∞ volume}
    (hm : ∀ᵐ ξ ∂volume, (m ξ).im = 0) (f : Lp (α := E) H 2 volume) :
    ⟪f, bochnerFourierMultiplierCLM H m f⟫_ℂ =
      ((∫ ξ : E, (m ξ).re * ‖(bochnerPlancherelEquiv E H f) ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_bochnerFourierMultiplierCLM_apply, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [hm] with ξ hξ
  have hm_eq : m ξ = ((m ξ).re : ℂ) := Complex.ext rfl hξ
  have hnorm : ⟪(bochnerPlancherelEquiv E H f) ξ, (bochnerPlancherelEquiv E H f) ξ⟫_ℂ =
      ((‖(bochnerPlancherelEquiv E H f) ξ‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K]
  rw [hm_eq, hnorm]
  push_cast
  rfl

/-- An almost-everywhere nonnegative real symbol gives a nonnegative quadratic form
`⟪f, bochnerFourierMultiplierCLM H m f⟫_ℂ`. -/
theorem inner_bochnerFourierMultiplierCLM_nonneg_of_ae_nonneg {m : Lp (α := E) ℂ ∞ volume}
    (hm : ∀ᵐ ξ ∂volume, 0 ≤ (m ξ).re ∧ (m ξ).im = 0) (f : Lp (α := E) H 2 volume) :
    0 ≤ (⟪f, bochnerFourierMultiplierCLM H m f⟫_ℂ).re ∧
      (⟪f, bochnerFourierMultiplierCLM H m f⟫_ℂ).im = 0 := by
  have hm_im : ∀ᵐ ξ ∂volume, (m ξ).im = 0 := hm.mono fun _ h ↦ h.2
  rw [inner_bochnerFourierMultiplierCLM_self_of_ae_real hm_im f, Complex.ofReal_re,
    Complex.ofReal_im]
  refine ⟨integral_nonneg_of_ae ?_, rfl⟩
  exact hm.mono fun ξ h ↦ mul_nonneg h.1 (sq_nonneg _)

/-- An almost-everywhere nonnegative real symbol induces a positive operator on `L²(E; H)`. -/
theorem isPositive_bochnerFourierMultiplierCLM_of_ae_nonneg {m : Lp (α := E) ℂ ∞ volume}
    (hm : ∀ᵐ ξ ∂volume, 0 ≤ (m ξ).re ∧ (m ξ).im = 0) :
    (bochnerFourierMultiplierCLM (E := E) H m).IsPositive := by
  have hm_im : ∀ᵐ ξ ∂volume, (m ξ).im = 0 := hm.mono fun _ h ↦ h.2
  refine ContinuousLinearMap.isPositive_def'.mpr
    ⟨isSelfAdjoint_bochnerFourierMultiplierCLM_of_ae_real hm_im, fun f ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_eq_complex_re]
  have hre : (⟪bochnerFourierMultiplierCLM H m f, f⟫_ℂ).re =
      (⟪f, bochnerFourierMultiplierCLM H m f⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  rw [hre]
  exact (inner_bochnerFourierMultiplierCLM_nonneg_of_ae_nonneg hm f).1

/-- Link between `bochnerFourierMultiplierCLM` and `TauCeti`'s `fourierMultiplierCLM`:
`bochnerFourierMultiplierCLM H m = fourierMultiplierCLM H m'` whenever `m'` agrees a.e. with
`η ↦ m ((2π) • η)`. -/
theorem bochnerFourierMultiplierCLM_eq_fourierMultiplierCLM {m m' : Lp (α := E) ℂ ∞ volume}
    (hm' : (m' : E → ℂ) =ᵐ[volume] fun η : E ↦ m ((2 * Real.pi) • η)) :
    bochnerFourierMultiplierCLM (E := E) H m = fourierMultiplierCLM H m' := by
  refine (eq_fourierMultiplierCLM_iff (E := E) (F := H)).2 fun f ↦ ?_
  have hc_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hc_inv : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have hqmp : QuasiMeasurePreserving (fun η : E ↦ (2 * Real.pi) • η) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hc_pos.ne'
  set D := dilateLinearIsometryEquiv E H (2 * Real.pi)⁻¹ hc_inv
  have hBoch : ∀ g : Lp (α := E) H 2 volume,
      bochnerPlancherelEquiv E H g = D (𝓕 g) := fun g ↦ by
    rw [bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
    rfl
  have hD_apply := hBoch (bochnerFourierMultiplierCLM H m f)
  rw [bochnerPlancherelEquiv_bochnerFourierMultiplierCLM, hBoch f] at hD_apply
  have hsym : 𝓕 (bochnerFourierMultiplierCLM H m f) =
      D.symm (m • D (𝓕 f) : Lp (α := E) H 2 volume) := by
    rw [hD_apply, D.symm_apply_apply]
  rw [hsym]
  refine Lp.ext ?_
  have h1 := coeFn_dilateLinearIsometryEquiv (2 * Real.pi) hc_pos.ne'
    (m • D (𝓕 f) : Lp (α := E) H 2 volume)
  have h2 := hqmp.ae_eq_comp (coeFn_lpSMul (r := 2) m (D (𝓕 f)))
  have h3 := hqmp.ae_eq_comp (coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ hc_inv (𝓕 f))
  have h4 := coeFn_lpSMul (r := 2) m' (𝓕 f)
  filter_upwards [h1, h2, h3, h4, hm'] with η hη1 hη2 hη3 hη4 hη5
  have hDsym : D.symm = dilateLinearIsometryEquiv E H (2 * Real.pi) hc_pos.ne' := by
    simp only [D, dilateLinearIsometryEquiv_symm, inv_inv]
  rw [hDsym]
  dsimp only [Function.comp_apply] at hη2 hη3
  rw [hη1, hη2, Pi.smul_apply', hη3, hη4, Pi.smul_apply', hη5,
    smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
  rw [smul_comm (|2 * Real.pi| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) (m ((2 * Real.pi) • η)),
    smul_smul, ← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul,
    mul_inv_cancel₀ hc_pos.ne', abs_one, Real.one_rpow, one_smul]

/-- Dominated strong convergence of angular-frequency Fourier multipliers: if `‖m i‖ ≤ C`
eventually along a countably generated filter `l` and `m i ξ → m₀ ξ` almost everywhere, then
`bochnerFourierMultiplierCLM H (m i) f → bochnerFourierMultiplierCLM H m₀ f` in `L²(E; H)`. -/
theorem tendsto_bochnerFourierMultiplierCLM_apply {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {m : ι → Lp (α := E) ℂ ∞ volume}
    {m₀ : Lp (α := E) ℂ ∞ volume} {C : ℝ}
    (hC : ∀ᶠ i in l, ‖m i‖ ≤ C)
    (hm : ∀ᵐ ξ ∂volume, Tendsto (fun i ↦ m i ξ) l (𝓝 (m₀ ξ)))
    (f : Lp (α := E) H 2 volume) :
    Tendsto (fun i ↦ bochnerFourierMultiplierCLM H (m i) f) l
      (𝓝 (bochnerFourierMultiplierCLM H m₀ f)) := by
  refine tendsto_iff_seq_tendsto.2 fun s hs ↦ ?_
  replace hC := hs.eventually hC
  replace hm := hm.mono fun ξ hξ ↦ hξ.comp hs
  simp only [Function.comp_def, bochnerFourierMultiplierCLM_apply] at hm ⊢
  refine ((bochnerPlancherelEquiv E H).symm.continuous.tendsto _).comp ?_
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hmb : ∀ g : Lp (α := E) ℂ ∞ volume, ∀ᵐ ξ ∂volume, ‖g ξ‖ₑ ≤ ‖g‖ₑ := fun g ↦ by
    rw [Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable g)]
    exact ae_le_eLpNormEssSup
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (by simp)
    (Eventually.of_forall fun n ↦ Lp.aestronglyMeasurable _)
    (Lp.memLp (bochnerPlancherelEquiv E H f)) (C := C.toNNReal + ‖m₀‖₊)
    (hC.mono fun n hn ↦ ?_) ?_
  · filter_upwards [coeFn_lpSMul (r := 2) (m (s n)) (bochnerPlancherelEquiv E H f),
      coeFn_lpSMul (r := 2) m₀ (bochnerPlancherelEquiv E H f),
      hmb (m (s n)), hmb m₀] with ξ h₁ h₂ h₃ h₄
    rw [h₁, h₂, Pi.smul_apply', Pi.smul_apply', ← sub_smul, eNorm_smul, ENNReal.coe_add,
      ← eNorm_eq_nnNorm]
    gcongr
    exact eNorm_sub_le.trans (add_le_add (h₃.trans ((ofReal_norm (m (s n))).symm.trans_le
      (ENNReal.ofReal_le_ofReal hn))) h₄)
  · filter_upwards [ae_all_iff.2 fun n ↦ coeFn_lpSMul (r := 2) (m (s n))
        (bochnerPlancherelEquiv E H f),
      coeFn_lpSMul (r := 2) m₀ (bochnerPlancherelEquiv E H f), hm] with ξ h₁ h₂ h₃
    simp only [h₁, h₂, Pi.smul_apply']
    exact h₃.smul_const _

end MultiplierAlgebra

section IndicatorPartition

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem lp_norm_sq_eq_integral_norm_sq (g : Lp (α := E) H 2 volume) :
    ‖g‖ ^ 2 = ∫ x : E, ‖g x‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g x))

/-- Norm-squared formula for an indicator Fourier multiplier:
`‖bochnerFourierMultiplierCLM H m f‖ ^ 2 = ∫ ξ in s, ‖(bochnerPlancherelEquiv E H f) ξ‖ ^ 2`. -/
theorem norm_sq_bochnerFourierMultiplierCLM_indicator {s : Set E} (hs : MeasurableSet s)
    {m : Lp (α := E) ℂ ∞ volume} (hm : (m : E → ℂ) =ᵐ[volume] s.indicator (fun _ ↦ (1 : ℂ)))
    (f : Lp (α := E) H 2 volume) :
    ‖bochnerFourierMultiplierCLM H m f‖ ^ 2 =
      ∫ ξ in s, ‖(bochnerPlancherelEquiv E H f) ξ‖ ^ 2 := by
  rw [← norm_bochnerPlancherelEquiv (bochnerFourierMultiplierCLM H m f),
    bochnerPlancherelEquiv_bochnerFourierMultiplierCLM, lp_norm_sq_eq_integral_norm_sq,
    ← integral_indicator hs]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lpSMul (r := 2) m (bochnerPlancherelEquiv E H f), hm] with ξ h₁ h₂
  rw [h₁, Pi.smul_apply', h₂]
  by_cases hξ : ξ ∈ s <;> simp [hξ]

/-- An `L²` function whose Bochner–Plancherel transform vanishes a.e. outside `s` is fixed by the
indicator Fourier multiplier `bochnerFourierMultiplierCLM H m` for `s`. -/
theorem bochnerFourierMultiplierCLM_indicator_eq_self {s : Set E}
    {m : Lp (α := E) ℂ ∞ volume} (hm : (m : E → ℂ) =ᵐ[volume] s.indicator (fun _ ↦ (1 : ℂ)))
    {g : Lp (α := E) H 2 volume}
    (hg : ∀ᵐ ξ ∂volume, ξ ∉ s → (bochnerPlancherelEquiv E H g) ξ = 0) :
    bochnerFourierMultiplierCLM H m g = g := by
  apply (bochnerPlancherelEquiv E H).injective
  rw [bochnerPlancherelEquiv_bochnerFourierMultiplierCLM]
  refine Lp.ext ?_
  filter_upwards [coeFn_lpSMul (r := 2) m (bochnerPlancherelEquiv E H g), hm, hg] with ξ h₁ h₂ h₃
  rw [h₁, Pi.smul_apply', h₂]
  by_cases hξ : ξ ∈ s
  · simp [hξ]
  · simp [hξ, h₃ hξ]

/-- `HasSum` partition energy identity for a countable a.e.-disjoint covering measurable
partition `(B N)` of `E`. -/
theorem hasSum_norm_sq_bochnerFourierMultiplierCLM_indicator {κ : Type*} [Countable κ]
    {B : κ → Set E} (hB : ∀ N, MeasurableSet (B N))
    (hdisj : Pairwise (AEDisjoint volume on B)) (hcov : volume (⋃ N, B N)ᶜ = 0)
    {m : κ → Lp (α := E) ℂ ∞ volume}
    (hm : ∀ N, (m N : E → ℂ) =ᵐ[volume] (B N).indicator (fun _ ↦ (1 : ℂ)))
    (f : Lp (α := E) H 2 volume) :
    HasSum (fun N : κ ↦ ‖bochnerFourierMultiplierCLM H (m N) f‖ ^ 2) (‖f‖ ^ 2) := by
  have hint : Integrable (fun ξ : E ↦ ‖(bochnerPlancherelEquiv E H f) ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hsum := hasSum_integral_iUnion_ae (fun N ↦ (hB N).nullMeasurableSet) hdisj hint.integrableOn
  have huniv : ∫ ξ in ⋃ N, B N, ‖(bochnerPlancherelEquiv E H f) ξ‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [Measure.restrict_congr_set (ae_eq_univ.mpr hcov), Measure.restrict_univ,
      ← lp_norm_sq_eq_integral_norm_sq, norm_bochnerPlancherelEquiv]
  rw [huniv] at hsum
  refine hsum.congr_fun fun N ↦ ?_
  exact norm_sq_bochnerFourierMultiplierCLM_indicator (hB N) (hm N) f

/-- Countable measurable partition energy identity:
`∑' N : κ, ‖bochnerFourierMultiplierCLM H (m N) f‖ ^ 2 = ‖f‖ ^ 2`. -/
theorem tsum_norm_sq_bochnerFourierMultiplierCLM_indicator {κ : Type*} [Countable κ]
    {B : κ → Set E} (hB : ∀ N, MeasurableSet (B N))
    (hdisj : Pairwise (AEDisjoint volume on B)) (hcov : volume (⋃ N, B N)ᶜ = 0)
    {m : κ → Lp (α := E) ℂ ∞ volume}
    (hm : ∀ N, (m N : E → ℂ) =ᵐ[volume] (B N).indicator (fun _ ↦ (1 : ℂ)))
    (f : Lp (α := E) H 2 volume) :
    ∑' N : κ, ‖bochnerFourierMultiplierCLM H (m N) f‖ ^ 2 = ‖f‖ ^ 2 :=
  (hasSum_norm_sq_bochnerFourierMultiplierCLM_indicator hB hdisj hcov hm f).tsum_eq

/-- Specialization of `tsum_norm_sq_bochnerFourierMultiplierCLM_indicator` to `indicatorConstLp`
on finite-measure partition pieces. -/
theorem tsum_norm_sq_bochnerFourierMultiplierCLM_indicatorConstLp {κ : Type*} [Countable κ]
    {B : κ → Set E} (hB : ∀ N, MeasurableSet (B N)) (htop : ∀ N, volume (B N) ≠ ∞)
    (hdisj : Pairwise (AEDisjoint volume on B)) (hcov : volume (⋃ N, B N)ᶜ = 0)
    (f : Lp (α := E) H 2 volume) :
    ∑' N : κ, ‖bochnerFourierMultiplierCLM H (indicatorConstLp ∞ (hB N) (htop N) (1 : ℂ)) f‖ ^ 2 =
      ‖f‖ ^ 2 :=
  tsum_norm_sq_bochnerFourierMultiplierCLM_indicator hB hdisj hcov
    (fun _ ↦ indicatorConstLp_coeFn) f

end IndicatorPartition

end MeasureTheory.Lp

section SobolevAngularWeight

open MeasureTheory

namespace TemperedDistribution

section GeneralLpSobolev

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem ae_fourier_toBesselPotentialSpace_toLp (s : ℝ)
    {f : Lp (α := E) H 2 volume} (hf : MemSobolev s 2 (f : 𝓢'(E, H))) :
    ((𝓕 hf.toBesselPotentialSpace.toLp : Lp (α := E) H 2 volume) : E → H) =ᵐ[volume]
      fun η : E ↦ ((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) •
        (𝓕 f : Lp (α := E) H 2 volume) η := by
  let w : E → ℂ := fun η ↦ (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
  have hw : w.HasTemperateGrowth := by fun_prop
  have hloc : LocallyIntegrable
      (fun η : E ↦ w η • (𝓕 f : Lp (α := E) H 2 volume) η) volume :=
    ((Lp.memLp (𝓕 f)).locallyIntegrable one_le_two).continuous_smul hw.1.continuous
  have hae := Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕 hf.toBesselPotentialSpace.toLp)
    hloc fun φ ↦ ?_
  · filter_upwards [hae] with η hη
    simpa [w, Complex.coe_smul] using hη
  · have hdist : ((𝓕 hf.toBesselPotentialSpace.toLp : Lp (α := E) H 2 volume) : 𝓢'(E, H)) =
        smulLeftCLM H w ((𝓕 f : Lp (α := E) H 2 volume) : 𝓢'(E, H)) := by
      rw [← Lp.fourier_toTemperedDistribution_eq hf.toBesselPotentialSpace.toLp,
        ← hf.toBesselPotentialSpace.bessel_toDistr_eq_toLp,
        MemSobolev.toBesselPotentialSpace_toDistr,
        fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
        Lp.fourier_toTemperedDistribution_eq f]
    rw [hdist, Lp.smulLeftCLM_toTemperedDistribution_apply hw (𝓕 f) φ]

/-- Fourier characterization of `MemSobolev s 2` for arbitrary `s : ℝ` and `f : Lp H 2 volume`. -/
theorem memSobolev_two_iff_memLp_smul_fourier {s : ℝ} {f : Lp (α := E) H 2 volume} :
    MemSobolev s 2 (f : 𝓢'(E, H)) ↔
      MemLp (fun η : E ↦ ((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) •
        (𝓕 f : Lp (α := E) H 2 volume) η) 2 volume := by
  let w : E → ℂ := fun η ↦ (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
  have hw : w.HasTemperateGrowth := by fun_prop
  refine ⟨fun hf ↦ (Lp.memLp _).ae_eq (ae_fourier_toBesselPotentialSpace_toLp s hf), fun hmem ↦ ?_⟩
  refine memSobolev_iff_exists_smulLeftCLM_fourier.mpr ⟨hmem.toLp _, ?_⟩
  ext φ
  rw [Lp.fourier_toTemperedDistribution_eq f,
    Lp.smulLeftCLM_toTemperedDistribution_apply hw (𝓕 f) φ, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae (hmem.coeFn_toLp.mono fun η hη ↦ ?_)
  dsimp only [w] at hη ⊢
  rw [hη, Complex.coe_smul]

/-- Exact `eLpNorm` identity on the Fourier side for `MemSobolev s 2 (f : 𝓢'(E, H))`. -/
theorem eLpNorm_one_add_norm_sq_rpow_smul_fourier_eq_enorm_toBesselPotentialSpace {s : ℝ}
    {f : Lp (α := E) H 2 volume} (hf : MemSobolev s 2 (f : 𝓢'(E, H))) :
    eLpNorm (fun η : E ↦ ((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) •
        (𝓕 f : Lp (α := E) H 2 volume) η) 2 volume =
      ‖hf.toBesselPotentialSpace‖ₑ := by
  rw [← eLpNorm_congr_ae (ae_fourier_toBesselPotentialSpace_toLp s hf), ← Lp.eNorm_def,
    ← ofReal_norm, ← ofReal_norm, BesselPotentialSpace.norm_fourier_toLp_eq]

/-- Exact `eLpNorm` identity on the angular Bochner–Plancherel side for `MemSobolev p 2`. -/
theorem eLpNorm_one_add_div_two_pi_sq_rpow_mul_bochnerPlancherelEquiv_eq {p : ℝ}
    {f : Lp (α := ℝ) ℂ 2 volume} (hf : MemSobolev p 2 (f : 𝓢'(ℝ, ℂ))) :
    eLpNorm (fun ω : ℝ ↦ ((1 + (ω / (2 * Real.pi)) ^ 2) ^ (p / 2) : ℝ) *
        (Lp.bochnerPlancherelEquiv ℝ ℂ f) ω) 2 volume =
      ‖hf.toBesselPotentialSpace‖ₑ := by
  have hc_inv : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  let ψ : ℝ → ℂ := fun η ↦ ((1 + ‖η‖ ^ 2) ^ (p / 2) : ℝ) •
    (𝓕 f : Lp (α := ℝ) ℂ 2 volume) η
  have hψ_meas : AEStronglyMeasurable ψ volume := by
    have hcont : Continuous (fun η : ℝ ↦ (1 + ‖η‖ ^ 2) ^ (p / 2)) :=
      (by fun_prop : Continuous fun η : ℝ ↦ 1 + ‖η‖ ^ 2).rpow_const
        fun η ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖η‖ ^ 2).ne'
    exact hcont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  have hdil := eLpNorm_unitaryDilate_two hψ_meas hc_inv
  have hBoch : (⇑(Lp.bochnerPlancherelEquiv ℝ ℂ f) : ℝ → ℂ) =ᵐ[volume]
      fun ω : ℝ ↦ (|(2 * Real.pi)⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
        (𝓕 f : Lp (α := ℝ) ℂ 2 volume) ((2 * Real.pi)⁻¹ • ω) := by
    have h1 := Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ hc_inv (𝓕 f)
    rw [Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
    exact h1
  have hae : (fun ω : ℝ ↦ (|(2 * Real.pi)⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
        ψ ((2 * Real.pi)⁻¹ • ω)) =ᵐ[volume]
      fun ω : ℝ ↦ ((1 + (ω / (2 * Real.pi)) ^ 2) ^ (p / 2) : ℝ) *
        (Lp.bochnerPlancherelEquiv ℝ ℂ f) ω := by
    filter_upwards [hBoch] with ω hω
    dsimp only [ψ]
    rw [smul_comm, ← hω, Complex.real_smul]
    congr 2
    rw [smul_eq_mul, Real.norm_eq_abs, sq_abs, inv_mul_eq_div]
  rw [← eLpNorm_congr_ae hae, hdil]
  exact eLpNorm_one_add_norm_sq_rpow_smul_fourier_eq_enorm_toBesselPotentialSpace hf

private theorem eLpNorm_one_add_div_two_pi_sq_rpow_mul_bochnerPlancherelEquiv_eq_fourier
    (p : ℝ) (f : Lp (α := ℝ) ℂ 2 volume) :
    eLpNorm (fun ω : ℝ ↦ ((1 + (ω / (2 * Real.pi)) ^ 2) ^ (p / 2) : ℝ) *
        (Lp.bochnerPlancherelEquiv ℝ ℂ f) ω) 2 volume =
      eLpNorm (fun η : ℝ ↦ ((1 + ‖η‖ ^ 2) ^ (p / 2) : ℝ) •
        (𝓕 f : Lp (α := ℝ) ℂ 2 volume) η) 2 volume := by
  have hc_inv : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  let ψ : ℝ → ℂ := fun η ↦ ((1 + ‖η‖ ^ 2) ^ (p / 2) : ℝ) •
    (𝓕 f : Lp (α := ℝ) ℂ 2 volume) η
  have hψ_meas : AEStronglyMeasurable ψ volume := by
    have hcont : Continuous (fun η : ℝ ↦ (1 + ‖η‖ ^ 2) ^ (p / 2)) :=
      (by fun_prop : Continuous fun η : ℝ ↦ 1 + ‖η‖ ^ 2).rpow_const
        fun η ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖η‖ ^ 2).ne'
    exact hcont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  have hdil := eLpNorm_unitaryDilate_two hψ_meas hc_inv
  have hBoch : (⇑(Lp.bochnerPlancherelEquiv ℝ ℂ f) : ℝ → ℂ) =ᵐ[volume]
      fun ω : ℝ ↦ (|(2 * Real.pi)⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
        (𝓕 f : Lp (α := ℝ) ℂ 2 volume) ((2 * Real.pi)⁻¹ • ω) := by
    have h1 := Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ hc_inv (𝓕 f)
    rw [Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
    exact h1
  have hae : (fun ω : ℝ ↦ (|(2 * Real.pi)⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
        ψ ((2 * Real.pi)⁻¹ • ω)) =ᵐ[volume]
      fun ω : ℝ ↦ ((1 + (ω / (2 * Real.pi)) ^ 2) ^ (p / 2) : ℝ) *
        (Lp.bochnerPlancherelEquiv ℝ ℂ f) ω := by
    filter_upwards [hBoch] with ω hω
    dsimp only [ψ]
    rw [smul_comm, ← hω, Complex.real_smul]
    congr 2
    rw [smul_eq_mul, Real.norm_eq_abs, sq_abs, inv_mul_eq_div]
  rw [← eLpNorm_congr_ae hae, hdil]

/-- Rescaled angular Bochner–Plancherel characterization of `MemSobolev p 2` for all `p : ℝ`. -/
theorem memSobolev_two_iff_memLp_bochnerPlancherel_rescaled {p : ℝ}
    {f : Lp (α := ℝ) ℂ 2 volume} :
    MemSobolev p 2 (f : 𝓢'(ℝ, ℂ)) ↔
      MemLp (fun ω : ℝ ↦ ((1 + (ω / (2 * Real.pi)) ^ 2) ^ (p / 2) : ℝ) *
        (Lp.bochnerPlancherelEquiv ℝ ℂ f) ω) 2 volume := by
  rw [memSobolev_two_iff_memLp_smul_fourier, memLp_iff, memLp_iff,
    eLpNorm_one_add_div_two_pi_sq_rpow_mul_bochnerPlancherelEquiv_eq_fourier]

private theorem rpow_half_sq_weight_le {p : ℝ} (hp : 0 ≤ p) (ω : ℝ) :
    (1 + (ω / (2 * Real.pi)) ^ 2) ^ (p / 2) ≤ (1 + ω ^ 2) ^ (p / 2) ∧
      (1 + ω ^ 2) ^ (p / 2) ≤
        (2 * Real.pi) ^ p * (1 + (ω / (2 * Real.pi)) ^ 2) ^ (p / 2) := by
  have h2pi_gt : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_sq_ge : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith
  have hp2 : 0 ≤ p / 2 := by positivity
  refine ⟨Real.rpow_le_rpow (by positivity) ?_ hp2, ?_⟩
  · have hdiv : (ω / (2 * Real.pi)) ^ 2 ≤ ω ^ 2 := by
      rw [div_pow]
      exact div_le_self (sq_nonneg ω) h2pi_sq_ge
    linarith
  · have hmul : 1 + ω ^ 2 ≤ (2 * Real.pi) ^ 2 * (1 + (ω / (2 * Real.pi)) ^ 2) := by
      have hsq : (2 * Real.pi) ^ 2 * (ω / (2 * Real.pi)) ^ 2 = ω ^ 2 := by
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 h2pi_pos.ne')]
      linarith
    have hr := Real.rpow_le_rpow (by positivity) hmul hp2
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 * Real.pi) 2,
      ← Real.rpow_mul h2pi_pos.le] at hr
    have h2p : ((2 : ℕ) : ℝ) * (p / 2) = p := by push_cast; ring
    rw [h2p] at hr
    exact hr

/-- **Angular Fourier weight characterization of `H^{p, 2}(ℝ; ℂ)`**: for `0 ≤ p`, a square-
integrable function `f : Lp (α := ℝ) ℂ 2 volume` lies in `MemSobolev p 2` if and only if
`ω ↦ (1 + ω ^ 2) ^ (p / 2) * (Lp.bochnerPlancherelEquiv ℝ ℂ f) ω` belongs to `L²(ℝ; ℂ)`. -/
theorem memSobolev_two_iff_memLp_bochnerPlancherel {p : ℝ} (hp : 0 ≤ p)
    {f : Lp (α := ℝ) ℂ 2 volume} :
    MemSobolev p 2 (f : 𝓢'(ℝ, ℂ)) ↔
      MemLp (fun ω : ℝ ↦ ((1 + ω ^ 2) ^ (p / 2) : ℝ) *
        (Lp.bochnerPlancherelEquiv ℝ ℂ f) ω) 2 volume := by
  rw [memSobolev_two_iff_memLp_bochnerPlancherel_rescaled]
  have hmeas₁ : AEStronglyMeasurable (fun ω : ℝ ↦
      ((1 + (ω / (2 * Real.pi)) ^ 2) ^ (p / 2) : ℝ) *
        (Lp.bochnerPlancherelEquiv ℝ ℂ f) ω) volume := by
    have hcont : Continuous (fun ω : ℝ ↦
        (((1 + (ω / (2 * Real.pi)) ^ 2) ^ (p / 2) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((by fun_prop : Continuous fun ω : ℝ ↦ 1 + (ω / (2 * Real.pi)) ^ 2).rpow_const
          fun ω ↦ Or.inl (by positivity : (0 : ℝ) < 1 + (ω / (2 * Real.pi)) ^ 2).ne')
    exact hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  have hmeas₂ : AEStronglyMeasurable (fun ω : ℝ ↦
      ((1 + ω ^ 2) ^ (p / 2) : ℝ) * (Lp.bochnerPlancherelEquiv ℝ ℂ f) ω) volume := by
    have hcont : Continuous (fun ω : ℝ ↦ (((1 + ω ^ 2) ^ (p / 2) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((by fun_prop : Continuous fun ω : ℝ ↦ 1 + ω ^ 2).rpow_const
          fun ω ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ω ^ 2).ne')
    exact hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  constructor
  · intro hres
    refine (hres.const_smul (((2 * Real.pi) ^ p : ℝ) : ℂ)).mono hmeas₂ (.of_forall fun ω ↦ ?_)
    have hbd := (rpow_half_sq_weight_le hp ω).2
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ (1 + ω ^ 2) ^ (p / 2)),
      Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ p),
      Real.norm_of_nonneg (by positivity : 0 ≤ (1 + (ω / (2 * Real.pi)) ^ 2) ^ (p / 2))]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
  · intro hstd
    refine hstd.mono hmeas₁ (.of_forall fun ω ↦ ?_)
    have hbd := (rpow_half_sq_weight_le hp ω).1
    simp only [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ (1 + ω ^ 2) ^ (p / 2)),
      Real.norm_of_nonneg (by positivity : 0 ≤ (1 + (ω / (2 * Real.pi)) ^ 2) ^ (p / 2))]
    exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)

end GeneralLpSobolev

end TemperedDistribution

end SobolevAngularWeight

namespace MeasureTheory

private theorem lp_norm_sq_eq_integral_norm_sq_real_complex (g : Lp (α := ℝ) ℂ 2 volume) :
    ‖g‖ ^ 2 = ∫ ω : ℝ, ‖g ω‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun ω ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g ω))

/-- Exact rescaled angular-frequency `L²` Sobolev identity: the integral of
`(1 + (ω / (2π)) ^ 2) ^ p * ‖(bochnerPlancherelEquiv ℝ ℂ f) ω‖ ^ 2` equals
`‖hf.toBesselPotentialSpace‖ ^ 2`. -/
theorem integral_one_add_div_two_pi_sq_rpow_mul_norm_bochnerPlancherel_eq {p : ℝ}
    {f : Lp (α := ℝ) ℂ 2 volume} (hf : TemperedDistribution.MemSobolev p 2 (f : 𝓢'(ℝ, ℂ))) :
    ∫ ω : ℝ, (1 + (ω / (2 * Real.pi)) ^ 2) ^ p *
        ‖(Lp.bochnerPlancherelEquiv ℝ ℂ f) ω‖ ^ 2 =
      ‖hf.toBesselPotentialSpace‖ ^ 2 := by
  have hmem := TemperedDistribution.memSobolev_two_iff_memLp_bochnerPlancherel_rescaled.mp hf
  let g : Lp (α := ℝ) ℂ 2 volume := hmem.toLp _
  have hnorm : ‖g‖ = ‖hf.toBesselPotentialSpace‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hmem.coeFn_toLp,
      TemperedDistribution.eLpNorm_one_add_div_two_pi_sq_rpow_mul_bochnerPlancherelEquiv_eq hf,
      ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
  rw [← hnorm, lp_norm_sq_eq_integral_norm_sq_real_complex]
  refine integral_congr_ae (hmem.coeFn_toLp.mono fun ω hω ↦ ?_)
  dsimp only
  rw [hω, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ (1 + (ω / (2 * Real.pi)) ^ 2) ^ (p / 2)),
    mul_pow, ← Real.rpow_natCast ((1 + (ω / (2 * Real.pi)) ^ 2) ^ (p / 2)) 2,
    ← Real.rpow_mul (by positivity)]
  congr 2
  norm_num

/-- **Angular Fourier Sobolev integral estimate**: for `0 ≤ p` and `f ∈ H^{p, 2}(ℝ; ℂ)`,
`ω ↦ (1 + ω ^ 2) ^ p * ‖(bochnerPlancherelEquiv ℝ ℂ f) ω‖ ^ 2` is integrable with integral
at most `(2π) ^ (2p) * ‖f‖_{H^{p,2}} ^ 2`. -/
theorem integral_one_add_sq_rpow_mul_norm_bochnerPlancherel_le {p : ℝ} (hp : 0 ≤ p)
    {f : Lp (α := ℝ) ℂ 2 volume} (hf : TemperedDistribution.MemSobolev p 2 (f : 𝓢'(ℝ, ℂ))) :
    Integrable (fun ω : ℝ ↦ (1 + ω ^ 2) ^ p *
        ‖(Lp.bochnerPlancherelEquiv ℝ ℂ f) ω‖ ^ 2) volume ∧
      (∫ ω : ℝ, (1 + ω ^ 2) ^ p * ‖(Lp.bochnerPlancherelEquiv ℝ ℂ f) ω‖ ^ 2) ≤
        (2 * Real.pi) ^ (2 * p) * ‖hf.toBesselPotentialSpace‖ ^ 2 := by
  have hmem := (TemperedDistribution.memSobolev_two_iff_memLp_bochnerPlancherel hp).mp hf
  have hint_norm := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have hint : Integrable (fun ω : ℝ ↦ (1 + ω ^ 2) ^ p *
      ‖(Lp.bochnerPlancherelEquiv ℝ ℂ f) ω‖ ^ 2) volume := by
    refine hint_norm.congr (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ (1 + ω ^ 2) ^ (p / 2)),
      mul_pow, ← Real.rpow_natCast ((1 + ω ^ 2) ^ (p / 2)) 2,
      ← Real.rpow_mul (by positivity)]
    congr 2
    norm_num
  have hmem_res := TemperedDistribution.memSobolev_two_iff_memLp_bochnerPlancherel_rescaled.mp hf
  have hint_res_norm :=
    (memLp_two_iff_integrable_sq_norm hmem_res.aestronglyMeasurable).mp hmem_res
  have hint_res : Integrable (fun ω : ℝ ↦ (1 + (ω / (2 * Real.pi)) ^ 2) ^ p *
      ‖(Lp.bochnerPlancherelEquiv ℝ ℂ f) ω‖ ^ 2) volume := by
    refine hint_res_norm.congr (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ (1 + (ω / (2 * Real.pi)) ^ 2) ^ (p / 2)),
      mul_pow, ← Real.rpow_natCast ((1 + (ω / (2 * Real.pi)) ^ 2) ^ (p / 2)) 2,
      ← Real.rpow_mul (by positivity)]
    congr 2
    norm_num
  refine ⟨hint, ?_⟩
  have hmono : ∀ ω : ℝ, (1 + ω ^ 2) ^ p * ‖(Lp.bochnerPlancherelEquiv ℝ ℂ f) ω‖ ^ 2 ≤
      (2 * Real.pi) ^ (2 * p) * ((1 + (ω / (2 * Real.pi)) ^ 2) ^ p *
        ‖(Lp.bochnerPlancherelEquiv ℝ ℂ f) ω‖ ^ 2) := fun ω ↦ by
    have hbd := (TemperedDistribution.rpow_half_sq_weight_le hp ω).2
    have hsq := pow_le_pow_left₀ (by positivity) hbd 2
    rw [mul_pow, ← Real.rpow_natCast ((1 + ω ^ 2) ^ (p / 2)) 2,
      ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast ((2 * Real.pi) ^ p) 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast ((1 + (ω / (2 * Real.pi)) ^ 2) ^ (p / 2)) 2,
      ← Real.rpow_mul (by positivity)] at hsq
    have h2p : p * (2 : ℕ) = 2 * p := by norm_num; ring
    have hp2 : p / 2 * (2 : ℕ) = p := by norm_num
    rw [hp2, h2p] at hsq
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  calc ∫ ω : ℝ, (1 + ω ^ 2) ^ p * ‖(Lp.bochnerPlancherelEquiv ℝ ℂ f) ω‖ ^ 2
      ≤ ∫ ω : ℝ, (2 * Real.pi) ^ (2 * p) * ((1 + (ω / (2 * Real.pi)) ^ 2) ^ p *
          ‖(Lp.bochnerPlancherelEquiv ℝ ℂ f) ω‖ ^ 2) :=
        integral_mono hint (hint_res.const_mul _) hmono
    _ = (2 * Real.pi) ^ (2 * p) * ∫ ω : ℝ, (1 + (ω / (2 * Real.pi)) ^ 2) ^ p *
          ‖(Lp.bochnerPlancherelEquiv ℝ ℂ f) ω‖ ^ 2 :=
        integral_const_mul _ _
    _ = (2 * Real.pi) ^ (2 * p) * ‖hf.toBesselPotentialSpace‖ ^ 2 := by
        rw [integral_one_add_div_two_pi_sq_rpow_mul_norm_bochnerPlancherel_eq hf]

end MeasureTheory

namespace MeasureTheory.Lp

section AnnularPartitionFrames

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Fourier-annulus partition frames**: projecting an `(Au, Bu)`-Hilbert frame `u` in
`L²(E; H)` across a countable a.e.-disjoint covering measurable partition `(B N)` of `E` yields an
`(Au, Bu)`-Hilbert frame `fun p : ι × κ ↦ bochnerFourierMultiplierCLM H (m p.2) (u p.1)`. -/
theorem isHilbertFrame_bochnerFourierMultiplierCLM_indicator {ι κ : Type*} [Countable κ]
    {u : ι → Lp (α := E) H 2 volume} {Au Bu : ℝ}
    (hu : InnerProductSpace.IsHilbertFrame ℂ u Au Bu)
    {B : κ → Set E} (hB : ∀ N, MeasurableSet (B N))
    (hdisj : Pairwise (AEDisjoint volume on B)) (hcov : volume (⋃ N, B N)ᶜ = 0)
    {m : κ → Lp (α := E) ℂ ∞ volume}
    (hm : ∀ N, (m N : E → ℂ) =ᵐ[volume] (B N).indicator (fun _ ↦ (1 : ℂ))) :
    InnerProductSpace.IsHilbertFrame ℂ
      (fun p : ι × κ ↦ bochnerFourierMultiplierCLM H (m p.2) (u p.1)) Au Bu := by
  let P : κ → (Lp (α := E) H 2 volume →L[ℂ] Lp (α := E) H 2 volume) :=
    fun N ↦ bochnerFourierMultiplierCLM H (m N)
  have hself : ∀ N, (P N).adjoint = P N := fun N ↦ by
    have hm_im : ∀ᵐ ξ ∂volume, ((m N) ξ).im = 0 := (hm N).mono fun ξ hξ ↦ by
      rw [hξ]; by_cases hmem : ξ ∈ B N <;> simp [hmem]
    exact (isSelfAdjoint_bochnerFourierMultiplierCLM_of_ae_real hm_im).adjoint_eq
  obtain ⟨hAu, hAuBu, hu_f⟩ := InnerProductSpace.isHilbertFrame_iff.mp hu
  refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨hAu, hAuBu, fun f ↦ ?_⟩
  have hinner_eq : ∀ (N : κ) (i : ι), ‖⟪P N (u i), f⟫_ℂ‖ ^ 2 = ‖⟪u i, P N f⟫_ℂ‖ ^ 2 := by
    intro N i
    rw [← ContinuousLinearMap.adjoint_inner_right, hself N]
  have hframe_N : ∀ N : κ,
      Summable (fun i : ι ↦ ‖⟪P N (u i), f⟫_ℂ‖ ^ 2) ∧
        Au * ‖P N f‖ ^ 2 ≤ (∑' i : ι, ‖⟪P N (u i), f⟫_ℂ‖ ^ 2) ∧
        (∑' i : ι, ‖⟪P N (u i), f⟫_ℂ‖ ^ 2) ≤ Bu * ‖P N f‖ ^ 2 := fun N ↦ by
    simpa only [hinner_eq N] using hu_f (P N f)
  have hpart := hasSum_norm_sq_bochnerFourierMultiplierCLM_indicator hB hdisj hcov hm f
  have hsum_P : Summable (fun N : κ ↦ ‖P N f‖ ^ 2) := hpart.summable
  have htsum_P : (∑' N : κ, ‖P N f‖ ^ 2) = ‖f‖ ^ 2 := hpart.tsum_eq
  have hsum_outer : Summable (fun N : κ ↦ ∑' i : ι, ‖⟪P N (u i), f⟫_ℂ‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
      (fun N ↦ (hframe_N N).2.2) (hsum_P.mul_left Bu)
  have hsum_prod_swap : Summable (fun q : κ × ι ↦ ‖⟪P q.1 (u q.2), f⟫_ℂ‖ ^ 2) :=
    (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).2 ⟨fun N ↦ (hframe_N N).1, hsum_outer⟩
  have hsum_prod : Summable (fun p : ι × κ ↦ ‖⟪P p.2 (u p.1), f⟫_ℂ‖ ^ 2) := by
    simpa [Function.comp_def] using (Equiv.prodComm ι κ).summable_iff.2 hsum_prod_swap
  have htsum_eq : (∑' p : ι × κ, ‖⟪P p.2 (u p.1), f⟫_ℂ‖ ^ 2) =
      ∑' N : κ, ∑' i : ι, ‖⟪P N (u i), f⟫_ℂ‖ ^ 2 := by
    rw [← (Equiv.prodComm κ ι).tsum_eq (fun p : ι × κ ↦ ‖⟪P p.2 (u p.1), f⟫_ℂ‖ ^ 2)]
    exact hsum_prod_swap.tsum_prod' fun N ↦ (hframe_N N).1
  refine ⟨hsum_prod, ?_, ?_⟩
  · rw [htsum_eq, ← htsum_P, ← tsum_mul_left]
    exact (hsum_P.mul_left Au).tsum_le_tsum (fun N ↦ (hframe_N N).2.1) hsum_outer
  · rw [htsum_eq, ← htsum_P, ← tsum_mul_left]
    exact hsum_outer.tsum_le_tsum (fun N ↦ (hframe_N N).2.2) (hsum_P.mul_left Bu)

/-- Specialization of `isHilbertFrame_bochnerFourierMultiplierCLM_indicator` to `A`-tight
frames. -/
theorem isTightFrame_bochnerFourierMultiplierCLM_indicator {ι κ : Type*} [Countable κ]
    {u : ι → Lp (α := E) H 2 volume} {A : ℝ}
    (hu : InnerProductSpace.IsTightFrame ℂ u A)
    {B : κ → Set E} (hB : ∀ N, MeasurableSet (B N))
    (hdisj : Pairwise (AEDisjoint volume on B)) (hcov : volume (⋃ N, B N)ᶜ = 0)
    {m : κ → Lp (α := E) ℂ ∞ volume}
    (hm : ∀ N, (m N : E → ℂ) =ᵐ[volume] (B N).indicator (fun _ ↦ (1 : ℂ))) :
    InnerProductSpace.IsTightFrame ℂ
      (fun p : ι × κ ↦ bochnerFourierMultiplierCLM H (m p.2) (u p.1)) A :=
  InnerProductSpace.isTightFrame_iff.mpr <|
    isHilbertFrame_bochnerFourierMultiplierCLM_indicator
      (InnerProductSpace.isTightFrame_iff.mp hu) hB hdisj hcov hm

/-- Specialization of `isHilbertFrame_bochnerFourierMultiplierCLM_indicator` to Parseval frames. -/
theorem isParsevalFrame_bochnerFourierMultiplierCLM_indicator {ι κ : Type*} [Countable κ]
    {u : ι → Lp (α := E) H 2 volume}
    (hu : InnerProductSpace.IsParsevalFrame ℂ u)
    {B : κ → Set E} (hB : ∀ N, MeasurableSet (B N))
    (hdisj : Pairwise (AEDisjoint volume on B)) (hcov : volume (⋃ N, B N)ᶜ = 0)
    {m : κ → Lp (α := E) ℂ ∞ volume}
    (hm : ∀ N, (m N : E → ℂ) =ᵐ[volume] (B N).indicator (fun _ ↦ (1 : ℂ))) :
    InnerProductSpace.IsParsevalFrame ℂ
      (fun p : ι × κ ↦ bochnerFourierMultiplierCLM H (m p.2) (u p.1)) :=
  InnerProductSpace.isParsevalFrame_iff.mpr <|
    isHilbertFrame_bochnerFourierMultiplierCLM_indicator
      (InnerProductSpace.isParsevalFrame_iff.mp hu) hB hdisj hcov hm

/-- Splitting any unit-norm Parseval frame with nonempty index set across a two-piece measurable
partition produces a Parseval frame that is never minimal. -/
theorem not_isMinimalFamily_bochnerFourierMultiplierCLM_indicator_finTwo
    {ι : Type*} [Nonempty ι] {u : ι → Lp (α := E) H 2 volume}
    (hu : InnerProductSpace.IsParsevalFrame ℂ u) (hnorm : ∀ i : ι, ‖u i‖ = 1)
    {B : Fin 2 → Set E} (hB : ∀ k, MeasurableSet (B k))
    (hdisj : Pairwise (AEDisjoint volume on B)) (hcov : volume (⋃ k, B k)ᶜ = 0)
    {m : Fin 2 → Lp (α := E) ℂ ∞ volume}
    (hm : ∀ k, (m k : E → ℂ) =ᵐ[volume] (B k).indicator (fun _ ↦ (1 : ℂ))) :
    ¬ InnerProductSpace.IsMinimalFamily ℂ
      (fun p : ι × Fin 2 ↦ bochnerFourierMultiplierCLM H (m p.2) (u p.1)) := by
  intro hmin
  have hv_frame : InnerProductSpace.IsHilbertFrame ℂ
      (fun p : ι × Fin 2 ↦ bochnerFourierMultiplierCLM H (m p.2) (u p.1)) 1 1 :=
    InnerProductSpace.isParsevalFrame_iff.mp
      (isParsevalFrame_bochnerFourierMultiplierCLM_indicator hu hB hdisj hcov hm)
  have hv_riesz : InnerProductSpace.IsRieszBasis ℂ
      (fun p : ι × Fin 2 ↦ bochnerFourierMultiplierCLM H (m p.2) (u p.1)) 1 1 :=
    hv_frame.isRieszBasis_of_isMinimalFamily hmin
  have hv_seq : InnerProductSpace.IsRieszSequence ℂ
      (fun p : ι × Fin 2 ↦ bochnerFourierMultiplierCLM H (m p.2) (u p.1)) 1 1 :=
    (InnerProductSpace.isRieszBasis_iff.mp hv_riesz).1
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hk_norm : ∀ k : Fin 2, ‖bochnerFourierMultiplierCLM H (m k) (u i₀)‖ ^ 2 = 1 := by
    intro k
    have hlo := hv_seq.le_norm_sum_sq {(i₀, k)} (fun _ ↦ (1 : ℂ))
    have hhi := hv_seq.norm_sum_sq_le {(i₀, k)} (fun _ ↦ (1 : ℂ))
    simp only [Finset.sum_singleton, norm_one, one_pow, one_mul, one_smul] at hlo hhi
    linarith
  have hpart := tsum_norm_sq_bochnerFourierMultiplierCLM_indicator hB hdisj hcov hm (u i₀)
  rw [tsum_fintype, Fin.sum_univ_two, hk_norm 0, hk_norm 1, hnorm i₀, one_pow] at hpart
  norm_num at hpart

/-- Concrete witness on `L²(ℝ; ℂ)`: partitioning an orthonormal basis across the two-piece
measurable partition `(-∞, 0]` and `(0, ∞)` produces a `1`-tight (Parseval) frame that is not
minimal. -/
theorem exists_partition_tightFrame_nonMinimal_real :
    ∃ (ι : Type) (u : ι → Lp (α := ℝ) ℂ 2 volume) (B : Fin 2 → Set ℝ)
      (m : Fin 2 → Lp (α := ℝ) ℂ ∞ volume),
      (∀ k : Fin 2, MeasurableSet (B k)) ∧
      Pairwise (AEDisjoint volume on B) ∧
      volume (⋃ k : Fin 2, B k)ᶜ = 0 ∧
      (∀ k : Fin 2, volume (B k) ≠ 0) ∧
      (∀ k : Fin 2, (m k : ℝ → ℂ) =ᵐ[volume] (B k).indicator (fun _ ↦ (1 : ℂ))) ∧
      InnerProductSpace.IsParsevalFrame ℂ u ∧
      InnerProductSpace.IsTightFrame ℂ
        (fun p : ι × Fin 2 ↦ bochnerFourierMultiplierCLM ℂ (m p.2) (u p.1)) 1 ∧
      ¬ InnerProductSpace.IsMinimalFamily ℂ
        (fun p : ι × Fin 2 ↦ bochnerFourierMultiplierCLM ℂ (m p.2) (u p.1)) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (Lp (α := ℝ) ℂ 2 volume)
  have hw : Nonempty w := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    obtain ⟨g, hg0, -⟩ := Lp.exists_nonzero_fixed_point_bochnerPlancherelEquiv_real (H := ℂ)
    apply hg0
    exact b.repr.injective (by ext i; exact (hne.false i).elim)
  let B : Fin 2 → Set ℝ := fun k ↦ if k = 0 then Set.Iic 0 else Set.Ioi 0
  have hB : ∀ k : Fin 2, MeasurableSet (B k) := fun k ↦ by
    fin_cases k <;> simp [B, measurableSet_Iic, measurableSet_Ioi]
  have hdisj : Pairwise (AEDisjoint volume on B) := by
    intro i j hij
    refine Disjoint.aedisjoint ?_
    fin_cases i <;> fin_cases j <;> simp_all [B, Set.Iic_disjoint_Ioi]
  have hcov : volume (⋃ k : Fin 2, B k)ᶜ = 0 := by
    have huniv : (⋃ k : Fin 2, B k) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hx : x ≤ 0
      · exact ⟨0, by simp [B, hx]⟩
      · exact ⟨1, by simp [B, lt_of_not_ge hx]⟩
    rw [huniv, Set.compl_univ, measure_empty]
  have hpos : ∀ k : Fin 2, volume (B k) ≠ 0 := fun k ↦ by
    fin_cases k
    · have hsub : Set.Ioo (-1 : ℝ) 0 ⊆ B 0 := fun x hx ↦ by simpa [B] using hx.2.le
      intro h0
      have hm := measure_mono_null hsub h0
      have hpos_oo : (0 : ℝ≥0∞) < volume (Set.Ioo (-1 : ℝ) 0) := by
        rw [Real.volume_Ioo]
        norm_num
      exact hpos_oo.ne' hm
    · have hsub : Set.Ioo (0 : ℝ) 1 ⊆ B 1 := fun x hx ↦ by simpa [B] using hx.1
      intro h0
      have hm := measure_mono_null hsub h0
      have hpos_oo : (0 : ℝ≥0∞) < volume (Set.Ioo (0 : ℝ) 1) := by
        rw [Real.volume_Ioo]
        norm_num
      exact hpos_oo.ne' hm
  let m : Fin 2 → Lp (α := ℝ) ℂ ∞ volume :=
    fun k ↦ ((memLp_top_const (1 : ℂ)).indicator (hB k).nullMeasurableSet).toLp _
  have hm : ∀ k : Fin 2, (m k : ℝ → ℂ) =ᵐ[volume] (B k).indicator (fun _ ↦ (1 : ℂ)) :=
    fun k ↦ MemLp.coeFn_toLp _
  have htight : InnerProductSpace.IsTightFrame ℂ (b : w → Lp (α := ℝ) ℂ 2 volume) 1 :=
    InnerProductSpace.isTightFrame_iff.mpr
      (InnerProductSpace.isParsevalFrame_iff.mp b.isParsevalFrame)
  refine ⟨w, b, B, m, hB, hdisj, hcov, hpos, hm, b.isParsevalFrame, ?_, ?_⟩
  · exact isTightFrame_bochnerFourierMultiplierCLM_indicator htight hB hdisj hcov hm
  · exact @not_isMinimalFamily_bochnerFourierMultiplierCLM_indicator_finTwo
      ℝ ℂ _ _ _ _ _ _ _ _ w hw (b : w → _) b.isParsevalFrame
      (fun i ↦ b.orthonormal.1 i) B hB hdisj hcov m hm

end AnnularPartitionFrames

end MeasureTheory.Lp
