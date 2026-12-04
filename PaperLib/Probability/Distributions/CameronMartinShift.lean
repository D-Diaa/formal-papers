/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Decision.TradeOff.GaussianDP
public import PaperLib.Probability.Distributions.HilbertGaussian
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import PaperLib.Probability.Distributions.Scheffe
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.InnerProductSpace.Spectral.CompactNormal
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Cameron–Martin Theorem and Exact Hilbert-Space Gaussian Differential Privacy

This module establishes the Cameron–Martin space, shift theorem, and exact Neyman–Pearson
trade-off on real Hilbert spaces:

1. **Cameron–Martin space and spectral Parseval theory**:
   For a bounded operator `K : H →L[ℝ] H` on a complete real Hilbert space `H`,
   `cameronMartinSubmodule K := LinearMap.range (CFC.sqrt K).toLinearMap` carries the canonical
   orthogonal preimage `cameronMartinSqrtInv K`, inner product `cameronMartinInner K`, and norm
   `cameronMartinNorm K`, together with spectral Parseval identities along any diagonalizing
   `HilbertBasis`.
2. **Cameron–Martin shift, Radon–Nikodym law, and exact `hilbertGaussian` trade-off**:
   On a second-countable complete real Hilbert space `H`, for any positive trace-class covariance
   operator `K` and shift difference `h₂ - h₁ ∈ cameronMartinSubmodule K`,
   `hilbertGaussian h₂ K ≪ hilbertGaussian h₁ K`, the log Radon–Nikodym derivative is Gaussian
   with mean `± ‖h₂ - h₁‖_K ^ 2 / 2` and variance `‖h₂ - h₁‖_K ^ 2`, and
   `tradeOff (hilbertGaussian h₁ K) (hilbertGaussian h₂ K) α =
     gaussianTradeOff (cameronMartinNorm K (h₂ - h₁)) α`.

## Main declarations

- `ProbabilityTheory.cameronMartinSubmodule`
- `ProbabilityTheory.cameronMartinSqrtInv`
- `ProbabilityTheory.cameronMartinInner`
- `ProbabilityTheory.cameronMartinNorm`
- `ProbabilityTheory.mem_cameronMartinSubmodule_iff_summable_of_eigenbasis`
- `ProbabilityTheory.cameronMartinNorm_sq_eq_tsum_of_eigenbasis`
- `ProbabilityTheory.cameronMartinInner_eq_tsum_of_eigenbasis`
- `ProbabilityTheory.hilbertGaussian_map_add`
- `ProbabilityTheory.exists_cameronMartinLogDensity`
- `ProbabilityTheory.absolutelyContinuous_hilbertGaussian`
- `ProbabilityTheory.hasLaw_log_rnDeriv_hilbertGaussian_left`
- `ProbabilityTheory.hasLaw_log_rnDeriv_hilbertGaussian_right`
- `ProbabilityTheory.tradeOff_hilbertGaussian_eq_gaussianTradeOff`
- `ProbabilityTheory.isGaussianDP_hilbertGaussianLocation`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology Complex

namespace ProbabilityTheory

/-! ### 1. Cameron–Martin submodule, canonical orthogonal preimage, and spectral Parseval -/

section CameronMartinSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The **Cameron–Martin submodule** `range (CFC.sqrt K)` associated to `K : H →L[ℝ] H`. -/
def cameronMartinSubmodule (K : H →L[ℝ] H) : Submodule ℝ H :=
  LinearMap.range (CFC.sqrt K).toLinearMap

theorem cameronMartinSubmodule_def (K : H →L[ℝ] H) :
    cameronMartinSubmodule K = LinearMap.range (CFC.sqrt K).toLinearMap := rfl

@[simp, grind =]
theorem mem_cameronMartinSubmodule_iff (K : H →L[ℝ] H) (h : H) :
    h ∈ cameronMartinSubmodule K ↔ ∃ u : H, CFC.sqrt K u = h := Iff.rfl

@[simp]
theorem cameronMartinSubmodule_zero : cameronMartinSubmodule (0 : H →L[ℝ] H) = ⊥ := by
  ext h; simp [cameronMartinSubmodule]

/-- Every vector `K x` lies in `cameronMartinSubmodule K` whenever `K.IsPositive`. -/
theorem apply_mem_cameronMartinSubmodule {K : H →L[ℝ] H} (hpos : K.IsPositive) (x : H) :
    K x ∈ cameronMartinSubmodule K :=
  ⟨CFC.sqrt K x, by
    change (CFC.sqrt K * CFC.sqrt K) x = K x
    rw [CFC.sqrt_mul_sqrt_self K (ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos)]⟩

/-- Canonical orthogonal preimage `cameronMartinSqrtInv K h` in `(ker (CFC.sqrt K))ᗮ`, totalized
to `0` outside `cameronMartinSubmodule K`. -/
def cameronMartinSqrtInv (K : H →L[ℝ] H) (h : H) : H :=
  @dite _ (h ∈ cameronMartinSubmodule K) (Classical.propDecidable _)
    (fun hmem ↦
      have : CompleteSpace (LinearMap.ker (CFC.sqrt K).toLinearMap) :=
        (isClosed_singleton.preimage (CFC.sqrt K).continuous).isComplete.completeSpace_coe
      hmem.choose - ((LinearMap.ker (CFC.sqrt K).toLinearMap).starProjection hmem.choose : H))
    (fun _ ↦ 0)

theorem cameronMartinSqrtInv_def (K : H →L[ℝ] H) (h : H) :
    cameronMartinSqrtInv K h =
      @dite _ (h ∈ cameronMartinSubmodule K) (Classical.propDecidable _)
        (fun hmem ↦
          have : CompleteSpace (LinearMap.ker (CFC.sqrt K).toLinearMap) :=
            (isClosed_singleton.preimage (CFC.sqrt K).continuous).isComplete.completeSpace_coe
          hmem.choose -
            ((LinearMap.ker (CFC.sqrt K).toLinearMap).starProjection hmem.choose : H))
        (fun _ ↦ 0) := rfl

@[simp]
theorem cameronMartinSqrtInv_of_notMem {K : H →L[ℝ] H} {h : H}
    (hnot : h ∉ cameronMartinSubmodule K) : cameronMartinSqrtInv K h = 0 := by
  rw [cameronMartinSqrtInv_def, dite_eq_right hnot]

theorem cameronMartinSqrtInv_mem_orthogonal (K : H →L[ℝ] H) (h : H) :
    cameronMartinSqrtInv K h ∈ (LinearMap.ker (CFC.sqrt K).toLinearMap)ᗮ := by
  by_cases hmem : h ∈ cameronMartinSubmodule K
  · rw [cameronMartinSqrtInv_def, dite_eq_left hmem]
    have : CompleteSpace (LinearMap.ker (CFC.sqrt K).toLinearMap) :=
      (isClosed_singleton.preimage (CFC.sqrt K).continuous).isComplete.completeSpace_coe
    exact Submodule.sub_starProjection_mem_orthogonal hmem.choose
  · rw [cameronMartinSqrtInv_of_notMem hmem]; exact Submodule.zero_mem _

@[simp]
theorem apply_sqrt_cameronMartinSqrtInv {K : H →L[ℝ] H} {h : H}
    (hmem : h ∈ cameronMartinSubmodule K) :
    CFC.sqrt K (cameronMartinSqrtInv K h) = h := by
  rw [cameronMartinSqrtInv_def, dite_eq_left hmem]
  have : CompleteSpace (LinearMap.ker (CFC.sqrt K).toLinearMap) :=
    (isClosed_singleton.preimage (CFC.sqrt K).continuous).isComplete.completeSpace_coe
  have hproj : CFC.sqrt K
      ((LinearMap.ker (CFC.sqrt K).toLinearMap).starProjection hmem.choose : H) = 0 :=
    LinearMap.mem_ker.1 (Submodule.starProjection_apply_mem _ _)
  rw [map_sub, hproj, sub_zero]
  exact hmem.choose_spec

/-- Uniqueness of the `(ker (CFC.sqrt K))ᗮ`-preimage of `h` under `CFC.sqrt K`. -/
theorem cameronMartinSqrtInv_eq_of_mem_orthogonal {K : H →L[ℝ] H} {u h : H}
    (hu_orth : u ∈ (LinearMap.ker (CFC.sqrt K).toLinearMap)ᗮ) (hu : CFC.sqrt K u = h) :
    cameronMartinSqrtInv K h = u := by
  have hsub_orth : cameronMartinSqrtInv K h - u ∈ (LinearMap.ker (CFC.sqrt K).toLinearMap)ᗮ :=
    Submodule.sub_mem _ (cameronMartinSqrtInv_mem_orthogonal K h) hu_orth
  have hsub_ker : cameronMartinSqrtInv K h - u ∈ LinearMap.ker (CFC.sqrt K).toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
      apply_sqrt_cameronMartinSqrtInv ⟨u, hu⟩, hu, sub_self]
  exact sub_eq_zero.1 ((Submodule.eq_bot_iff _).1 (Submodule.inf_orthogonal_eq_bot _) _
    ⟨hsub_ker, hsub_orth⟩)

@[simp]
theorem cameronMartinSqrtInv_apply_sqrt_of_mem_orthogonal (K : H →L[ℝ] H) {u : H}
    (hu : u ∈ (LinearMap.ker (CFC.sqrt K).toLinearMap)ᗮ) :
    cameronMartinSqrtInv K (CFC.sqrt K u) = u :=
  cameronMartinSqrtInv_eq_of_mem_orthogonal hu rfl

@[simp]
theorem cameronMartinSqrtInv_zero (K : H →L[ℝ] H) : cameronMartinSqrtInv K 0 = 0 :=
  cameronMartinSqrtInv_eq_of_mem_orthogonal (Submodule.zero_mem _) (map_zero _)

theorem cameronMartinSqrtInv_add {K : H →L[ℝ] H} {h₁ h₂ : H}
    (h1 : h₁ ∈ cameronMartinSubmodule K) (h2 : h₂ ∈ cameronMartinSubmodule K) :
    cameronMartinSqrtInv K (h₁ + h₂) = cameronMartinSqrtInv K h₁ + cameronMartinSqrtInv K h₂ :=
  cameronMartinSqrtInv_eq_of_mem_orthogonal
    (Submodule.add_mem _ (cameronMartinSqrtInv_mem_orthogonal K h₁)
      (cameronMartinSqrtInv_mem_orthogonal K h₂))
    (by rw [map_add, apply_sqrt_cameronMartinSqrtInv h1, apply_sqrt_cameronMartinSqrtInv h2])

theorem cameronMartinSqrtInv_smul {K : H →L[ℝ] H} (c : ℝ) {h : H}
    (hmem : h ∈ cameronMartinSubmodule K) :
    cameronMartinSqrtInv K (c • h) = c • cameronMartinSqrtInv K h :=
  cameronMartinSqrtInv_eq_of_mem_orthogonal
    (Submodule.smul_mem _ c (cameronMartinSqrtInv_mem_orthogonal K h))
    (by rw [map_smul, apply_sqrt_cameronMartinSqrtInv hmem])

theorem cameronMartinSqrtInv_neg {K : H →L[ℝ] H} {h : H} (hmem : h ∈ cameronMartinSubmodule K) :
    cameronMartinSqrtInv K (-h) = -cameronMartinSqrtInv K h := by
  simpa using cameronMartinSqrtInv_smul (-1 : ℝ) hmem

theorem cameronMartinSqrtInv_sub {K : H →L[ℝ] H} {h₁ h₂ : H}
    (h1 : h₁ ∈ cameronMartinSubmodule K) (h2 : h₂ ∈ cameronMartinSubmodule K) :
    cameronMartinSqrtInv K (h₁ - h₂) = cameronMartinSqrtInv K h₁ - cameronMartinSqrtInv K h₂ := by
  rw [sub_eq_add_neg, cameronMartinSqrtInv_add h1 (Submodule.neg_mem _ h2),
    cameronMartinSqrtInv_neg h2, ← sub_eq_add_neg]

theorem sqrt_mem_orthogonal_ker_sqrt (K : H →L[ℝ] H) (x : H) :
    CFC.sqrt K x ∈ (LinearMap.ker (CFC.sqrt K).toLinearMap)ᗮ := by
  have hadj : ContinuousLinearMap.adjoint (CFC.sqrt K) = CFC.sqrt K :=
    (CFC.sqrt_nonneg K).isSelfAdjoint.adjoint_eq
  rw [Submodule.mem_orthogonal]
  intro z hz
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hz
  rw [← ContinuousLinearMap.adjoint_inner_left (CFC.sqrt K), hadj, hz, inner_zero_left]

theorem cameronMartinSqrtInv_apply_eq_sqrt {K : H →L[ℝ] H} (hpos : K.IsPositive) (x : H) :
    cameronMartinSqrtInv K (K x) = CFC.sqrt K x :=
  cameronMartinSqrtInv_eq_of_mem_orthogonal (sqrt_mem_orthogonal_ker_sqrt K x) (by
    change (CFC.sqrt K * CFC.sqrt K) x = K x
    rw [CFC.sqrt_mul_sqrt_self K (ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos)])

/-- The **Cameron–Martin inner product** `⟪cameronMartinSqrtInv K h₁, cameronMartinSqrtInv K h₂⟫_ℝ`.
-/
def cameronMartinInner (K : H →L[ℝ] H) (h₁ h₂ : H) : ℝ :=
  ⟪cameronMartinSqrtInv K h₁, cameronMartinSqrtInv K h₂⟫_ℝ

theorem cameronMartinInner_def (K : H →L[ℝ] H) (h₁ h₂ : H) :
    cameronMartinInner K h₁ h₂ = ⟪cameronMartinSqrtInv K h₁, cameronMartinSqrtInv K h₂⟫_ℝ := rfl

/-- The **Cameron–Martin norm** `‖cameronMartinSqrtInv K h‖` (with value `0` outside
`cameronMartinSubmodule K`). -/
def cameronMartinNorm (K : H →L[ℝ] H) (h : H) : ℝ :=
  ‖cameronMartinSqrtInv K h‖

theorem cameronMartinNorm_def (K : H →L[ℝ] H) (h : H) :
    cameronMartinNorm K h = ‖cameronMartinSqrtInv K h‖ := rfl

@[simp]
theorem cameronMartinNorm_nonneg (K : H →L[ℝ] H) (h : H) : 0 ≤ cameronMartinNorm K h :=
  norm_nonneg _

@[simp]
theorem cameronMartinNorm_zero (K : H →L[ℝ] H) : cameronMartinNorm K 0 = 0 := by
  simp [cameronMartinNorm]

theorem cameronMartinNorm_sq_eq_inner (K : H →L[ℝ] H) (h : H) :
    cameronMartinNorm K h ^ 2 = cameronMartinInner K h h := by
  rw [cameronMartinNorm_def, cameronMartinInner_def, real_inner_self_eq_norm_sq]

theorem cameronMartinNorm_eq_zero_iff {K : H →L[ℝ] H} {h : H}
    (hmem : h ∈ cameronMartinSubmodule K) : cameronMartinNorm K h = 0 ↔ h = 0 := by
  rw [cameronMartinNorm_def, norm_eq_zero]
  exact ⟨fun h0 ↦ by rw [← apply_sqrt_cameronMartinSqrtInv hmem, h0, map_zero],
    fun h0 ↦ by simp [h0]⟩

theorem cameronMartinNorm_apply_sqrt_of_mem_orthogonal (K : H →L[ℝ] H) {u : H}
    (hu : u ∈ (LinearMap.ker (CFC.sqrt K).toLinearMap)ᗮ) :
    cameronMartinNorm K (CFC.sqrt K u) = ‖u‖ := by
  rw [cameronMartinNorm_def, cameronMartinSqrtInv_apply_sqrt_of_mem_orthogonal K hu]

theorem cameronMartinInner_apply {K : H →L[ℝ] H} (hpos : K.IsPositive) (x y : H) :
    cameronMartinInner K (K x) (K y) = ⟪K x, y⟫_ℝ := by
  rw [cameronMartinInner_def, cameronMartinSqrtInv_apply_eq_sqrt hpos x,
    cameronMartinSqrtInv_apply_eq_sqrt hpos y]
  have hadj : ContinuousLinearMap.adjoint (CFC.sqrt K) = CFC.sqrt K :=
    (CFC.sqrt_nonneg K).isSelfAdjoint.adjoint_eq
  rw [← ContinuousLinearMap.adjoint_inner_right (CFC.sqrt K), hadj]
  change ⟪x, (CFC.sqrt K * CFC.sqrt K) y⟫_ℝ = ⟪K x, y⟫_ℝ
  rw [CFC.sqrt_mul_sqrt_self K (ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos)]
  exact (hpos.isSymmetric x y).symm

theorem cameronMartinNorm_apply_sq {K : H →L[ℝ] H} (hpos : K.IsPositive) (x : H) :
    cameronMartinNorm K (K x) ^ 2 = ⟪K x, x⟫_ℝ := by
  rw [cameronMartinNorm_sq_eq_inner, cameronMartinInner_apply hpos]

theorem cameronMartinNorm_neg {K : H →L[ℝ] H} {h : H} (hmem : h ∈ cameronMartinSubmodule K) :
    cameronMartinNorm K (-h) = cameronMartinNorm K h := by
  rw [cameronMartinNorm_def, cameronMartinSqrtInv_neg hmem, norm_neg, cameronMartinNorm_def]

theorem cameronMartinNorm_add_le {K : H →L[ℝ] H} {h₁ h₂ : H}
    (h1 : h₁ ∈ cameronMartinSubmodule K) (h2 : h₂ ∈ cameronMartinSubmodule K) :
    cameronMartinNorm K (h₁ + h₂) ≤ cameronMartinNorm K h₁ + cameronMartinNorm K h₂ := by
  rw [cameronMartinNorm_def, cameronMartinSqrtInv_add h1 h2]; exact norm_add_le _ _

theorem cameronMartinNorm_smul {K : H →L[ℝ] H} (c : ℝ) {h : H}
    (hmem : h ∈ cameronMartinSubmodule K) :
    cameronMartinNorm K (c • h) = |c| * cameronMartinNorm K h := by
  rw [cameronMartinNorm_def, cameronMartinSqrtInv_smul c hmem, norm_smul, Real.norm_eq_abs,
    cameronMartinNorm_def]

theorem norm_le_opNorm_sqrt_mul_cameronMartinNorm {K : H →L[ℝ] H} {h : H}
    (hmem : h ∈ cameronMartinSubmodule K) :
    ‖h‖ ≤ ‖CFC.sqrt K‖ * cameronMartinNorm K h :=
  calc ‖h‖ = ‖CFC.sqrt K (cameronMartinSqrtInv K h)‖ := by
        rw [apply_sqrt_cameronMartinSqrtInv hmem]
    _ ≤ ‖CFC.sqrt K‖ * ‖cameronMartinSqrtInv K h‖ := (CFC.sqrt K).le_opNorm _

/-! #### Spectral Parseval characterization along a diagonalizing `HilbertBasis` -/

omit [CompleteSpace H] in
private theorem apply_eq_zero_iff_inner_eq_zero_of_isPositive {K : H →L[ℝ] H}
    (hpos : K.IsPositive) (x : H) : K x = 0 ↔ ⟪K x, x⟫_ℝ = 0 := by
  refine ⟨fun hx ↦ by simp [hx], fun hx ↦ ?_⟩
  let y := K x; let D : ℝ := ⟪K y, y⟫_ℝ + 1
  have hKy_nn : 0 ≤ ⟪K y, y⟫_ℝ := by simpa using hpos.re_inner_nonneg_left y
  have hD_pos : 0 < D := by positivity
  let t : ℝ := -‖y‖ ^ 2 / D
  have hquad : 0 ≤ ⟪K (x + t • y), x + t • y⟫_ℝ := by
    simpa using hpos.re_inner_nonneg_left (x + t • y)
  have hsym : ⟪K y, x⟫_ℝ = ‖y‖ ^ 2 := (hpos.isSymmetric y x).trans (real_inner_self_eq_norm_sq y)
  have hKx : ⟪K x, y⟫_ℝ = ‖y‖ ^ 2 := real_inner_self_eq_norm_sq y
  rw [show ⟪K (x + t • y), x + t • y⟫_ℝ = 2 * t * ‖y‖ ^ 2 + t ^ 2 * ⟪K y, y⟫_ℝ by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hx, hsym, hKx]; ring] at hquad
  have h1 : 0 ≤ D ^ 2 * (2 * t * ‖y‖ ^ 2 + t ^ 2 * ⟪K y, y⟫_ℝ) := mul_nonneg (sq_nonneg D) hquad
  have h2 : D ^ 2 * (2 * t * ‖y‖ ^ 2 + t ^ 2 * ⟪K y, y⟫_ℝ) = -(‖y‖ ^ 2) ^ 2 * (D + 1) := by
    rw [show ⟪K y, y⟫_ℝ = D - 1 by simp [D]]; dsimp only [t]; field_simp [hD_pos.ne']; ring
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (‖y‖ ^ 2)]))

theorem ker_sqrt_eq_ker_of_isPositive {K : H →L[ℝ] H} (hpos : K.IsPositive) :
    LinearMap.ker (CFC.sqrt K).toLinearMap = LinearMap.ker K.toLinearMap := by
  ext x
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  have hadj : ContinuousLinearMap.adjoint (CFC.sqrt K) = CFC.sqrt K :=
    (CFC.sqrt_nonneg K).isSelfAdjoint.adjoint_eq
  have hsq : ‖CFC.sqrt K x‖ ^ 2 = ⟪K x, x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right (CFC.sqrt K), hadj]
    change ⟪x, (CFC.sqrt K * CFC.sqrt K) x⟫_ℝ = ⟪K x, x⟫_ℝ
    rw [CFC.sqrt_mul_sqrt_self K (ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos)]
    exact (hpos.isSymmetric x x).symm
  exact ⟨fun hx ↦ (apply_eq_zero_iff_inner_eq_zero_of_isPositive hpos x).2 (by
      rw [hx, norm_zero, zero_pow two_ne_zero] at hsq; exact hsq.symm),
    fun hx ↦ by rw [hx, inner_zero_left, sq_eq_zero_iff, norm_eq_zero] at hsq; exact hsq⟩

omit [CompleteSpace H] in
private lemma eigenvalue_nonneg_of_isPositive {ι : Type*} {K : H →L[ℝ] H} (hpos : K.IsPositive)
    (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hK : ∀ i, K (b i) = lam i • b i) (i : ι) :
    0 ≤ lam i := by
  have hi := hpos.re_inner_nonneg_right (b i)
  rwa [RCLike.re_to_real, hK i, inner_smul_right, real_inner_self_eq_norm_sq,
    b.orthonormal.1 i, one_pow, mul_one] at hi

omit [CompleteSpace H] in
private lemma memℓp_infty_sqrt_eigenvalues {ι : Type*} {K : H →L[ℝ] H}
    (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hK : ∀ i, K (b i) = lam i • b i) :
    Memℓp (fun i ↦ √(lam i)) ∞ := by
  rw [memℓp_infty_iff]
  refine ⟨√‖K‖, ?_⟩
  rintro _ ⟨i, rfl⟩
  have h1 : ‖K (b i)‖ ≤ ‖K‖ * ‖b i‖ := K.le_opNorm (b i)
  simp only [hK i, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs] at h1
  change ‖√(lam i)‖ ≤ √‖K‖
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt ((le_abs_self _).trans h1)

theorem sqrt_eq_hilbertBasisDiagCLM {ι : Type*} {K : H →L[ℝ] H} (hpos : K.IsPositive)
    (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hK : ∀ i, K (b i) = lam i • b i) :
    CFC.sqrt K = hilbertBasisDiagCLM b (fun i ↦ √(lam i)) := by
  have hbdd := memℓp_infty_sqrt_eigenvalues b hK
  set T := hilbertBasisDiagCLM b (fun i ↦ √(lam i))
  have hT_nn : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.2
    (isPositive_hilbertBasisDiagCLM b fun _ ↦ Real.sqrt_nonneg _)
  have hTT : T * T = K := b.ext_inner_apply b fun i j ↦ by
    rw [mul_apply_eq_comp,
      hilbertBasisDiagCLM_apply_basis b hbdd j, map_smul,
      hilbertBasisDiagCLM_apply_basis b hbdd j, smul_smul,
      Real.mul_self_sqrt (eigenvalue_nonneg_of_isPositive hpos b hK j), hK j]
  exact CFC.sqrt_unique hTT hT_nn

/-- Spectral characterization of `cameronMartinSubmodule K` along a diagonalizing `HilbertBasis`.
-/
theorem mem_cameronMartinSubmodule_iff_summable_of_eigenbasis {ι : Type*} {K : H →L[ℝ] H}
    (hpos : K.IsPositive) (b : HilbertBasis ι ℝ H) {lam : ι → ℝ}
    (hK : ∀ i, K (b i) = lam i • b i) (h : H) :
    h ∈ cameronMartinSubmodule K ↔
      (∀ i, lam i = 0 → ⟪h, b i⟫_ℝ = 0) ∧ Summable (fun i ↦ ⟪h, b i⟫_ℝ ^ 2 / lam i) := by
  have hsqrt := sqrt_eq_hilbertBasisDiagCLM hpos b hK
  have hbdd := memℓp_infty_sqrt_eigenvalues b hK
  have hlam_nn := eigenvalue_nonneg_of_isPositive hpos b hK
  constructor
  · rintro ⟨u, hu⟩
    have hcoord (i : ι) : ⟪h, b i⟫_ℝ = √(lam i) * ⟪u, b i⟫_ℝ := by
      rw [← hu, hsqrt, real_inner_comm]
      change ⟪b i, hilbertBasisDiagCLM b (fun i ↦ √(lam i)) u⟫_ℝ = _
      rw [← b.repr_apply_apply, repr_hilbertBasisDiagCLM_apply b hbdd, b.repr_apply_apply,
        real_inner_comm (b i) u]
    have hu_sum : Summable (fun i ↦ ⟪u, b i⟫_ℝ ^ 2) := by
      have hmem2 := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).1 (b.repr u).2
      simpa [b.repr_apply_apply, real_inner_comm, Real.norm_eq_abs, sq_abs] using hmem2
    refine ⟨fun i hi ↦ by rw [hcoord i, hi, Real.sqrt_zero, zero_mul],
      Summable.of_nonneg_of_le (fun i ↦ div_nonneg (sq_nonneg _) (hlam_nn i))
        (fun i ↦ ?_) hu_sum⟩
    by_cases hi : lam i = 0
    · simp [hi, sq_nonneg]
    · rw [hcoord i, mul_pow, Real.sq_sqrt (hlam_nn i), mul_div_cancel_left₀ _ hi]
  · rintro ⟨hzero, hsum⟩
    let c : ι → ℝ := fun i ↦ if lam i = 0 then 0 else ⟪h, b i⟫_ℝ / √(lam i)
    have hsum_norm : Summable (fun i ↦ ‖c i‖ ^ (2 : ℝ≥0∞).toReal) := by
      refine hsum.congr fun i ↦ ?_
      by_cases hi : lam i = 0
      · simp [c, hi]
      · simp [c, hi, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (hlam_nn i)]
    have hc_mem : Memℓp c 2 := memℓp_gen hsum_norm
    let u : H := b.repr.symm ⟨c, hc_mem⟩
    have hu_eq : (b.repr u : ι → ℝ) = c := by
      rw [b.repr.apply_symm_apply]
    have hcoord_eq (i : ι) : (b.repr (CFC.sqrt K u)) i = (b.repr h) i := by
      rw [b.repr_apply_apply (CFC.sqrt K u) i, b.repr_apply_apply h i, hsqrt,
        ← b.repr_apply_apply (hilbertBasisDiagCLM b (fun j ↦ √(lam j)) u) i,
        repr_hilbertBasisDiagCLM_apply b hbdd, congr_fun hu_eq i, real_inner_comm h (b i)]
      by_cases hi : lam i = 0
      · rw [hi, Real.sqrt_zero, zero_mul, hzero i hi]
      · have hpos_i : 0 < √(lam i) := Real.sqrt_pos.2 (lt_of_le_of_ne (hlam_nn i) (Ne.symm hi))
        simp only [c, hi, ↓reduceIte]
        exact mul_div_cancel₀ _ hpos_i.ne'
    exact ⟨u, b.repr.injective (lp.ext (funext hcoord_eq))⟩

/-- Spectral Parseval formula for `cameronMartinNorm K h ^ 2`. -/
theorem cameronMartinNorm_sq_eq_tsum_of_eigenbasis {ι : Type*} {K : H →L[ℝ] H}
    (hpos : K.IsPositive) (b : HilbertBasis ι ℝ H) {lam : ι → ℝ}
    (hK : ∀ i, K (b i) = lam i • b i) {h : H} (hmem : h ∈ cameronMartinSubmodule K) :
    cameronMartinNorm K h ^ 2 = ∑' i, ⟪h, b i⟫_ℝ ^ 2 / lam i := by
  have hlam_nn := eigenvalue_nonneg_of_isPositive hpos b hK
  have hsqrt := sqrt_eq_hilbertBasisDiagCLM hpos b hK
  have hbdd := memℓp_infty_sqrt_eigenvalues b hK
  set u := cameronMartinSqrtInv K h
  have hu_orth := cameronMartinSqrtInv_mem_orthogonal K h
  have hu_lam0 (i : ι) (hi : lam i = 0) : ⟪b i, u⟫_ℝ = 0 := by
    have hker : b i ∈ LinearMap.ker (CFC.sqrt K).toLinearMap := by
      rw [ker_sqrt_eq_ker_of_isPositive hpos, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        hK i, hi, zero_smul]
    exact real_inner_comm (b i) u ▸ (Submodule.mem_orthogonal _ _).1 hu_orth (b i) hker
  have hcoord (i : ι) : ⟪h, b i⟫_ℝ = √(lam i) * ⟪b i, u⟫_ℝ := by
    rw [← apply_sqrt_cameronMartinSqrtInv hmem, hsqrt, real_inner_comm, ← b.repr_apply_apply,
      repr_hilbertBasisDiagCLM_apply b hbdd, b.repr_apply_apply]
  have h_lp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (b.repr u)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h_lp
  rw [cameronMartinNorm_def, ← b.repr.norm_map u, h_lp]
  refine tsum_congr fun i ↦ ?_
  rw [b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  by_cases hi : lam i = 0
  · rw [hi, div_zero, hu_lam0 i hi, zero_pow two_ne_zero]
  · rw [hcoord i, mul_pow, Real.sq_sqrt (hlam_nn i), mul_div_cancel_left₀ _ hi]

/-- Spectral Parseval polarization formula for `cameronMartinInner K h₁ h₂`. -/
theorem cameronMartinInner_eq_tsum_of_eigenbasis {ι : Type*} {K : H →L[ℝ] H}
    (hpos : K.IsPositive) (b : HilbertBasis ι ℝ H) {lam : ι → ℝ}
    (hK : ∀ i, K (b i) = lam i • b i) {h₁ h₂ : H}
    (h1 : h₁ ∈ cameronMartinSubmodule K) (h2 : h₂ ∈ cameronMartinSubmodule K) :
    cameronMartinInner K h₁ h₂ = ∑' i, ⟪h₁, b i⟫_ℝ * ⟪h₂, b i⟫_ℝ / lam i := by
  have hs_add := (mem_cameronMartinSubmodule_iff_summable_of_eigenbasis hpos b hK (h₁ + h₂)).1
    (Submodule.add_mem _ h1 h2) |>.2
  have hs_sub := (mem_cameronMartinSubmodule_iff_summable_of_eigenbasis hpos b hK (h₁ - h₂)).1
    (Submodule.sub_mem _ h1 h2) |>.2
  have hpol : cameronMartinInner K h₁ h₂ =
      (cameronMartinNorm K (h₁ + h₂) ^ 2 - cameronMartinNorm K (h₁ - h₂) ^ 2) / 4 := by
    rw [cameronMartinNorm_def, cameronMartinNorm_def, cameronMartinInner_def,
      cameronMartinSqrtInv_add h1 h2, cameronMartinSqrtInv_sub h1 h2,
      norm_add_sq_real, norm_sub_sq_real]
    ring
  rw [hpol, cameronMartinNorm_sq_eq_tsum_of_eigenbasis hpos b hK (Submodule.add_mem _ h1 h2),
    cameronMartinNorm_sq_eq_tsum_of_eigenbasis hpos b hK (Submodule.sub_mem _ h1 h2),
    ← hs_add.tsum_sub hs_sub, ← tsum_div_const]
  refine tsum_congr fun i ↦ ?_
  rw [inner_add_left, inner_sub_left]
  by_cases hi : lam i = 0
  · simp [hi]
  · field_simp [hi]; ring

end CameronMartinSpace

/-! ### 2. Cameron–Martin shift theorem, log Radon–Nikodym law, and exact `hilbertGaussian` DP -/

section CameronMartinShift

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- Translation invariance of `hilbertGaussian`: pushing `hilbertGaussian m K` forward by `· + h`
yields `hilbertGaussian (m + h) K`. -/
theorem hilbertGaussian_map_add (m h : H) (K : H →L[ℝ] H) :
    (hilbertGaussian m K).map (· + h) = hilbertGaussian (m + h) K := by
  by_cases hcond : K.IsPositive ∧ K.nuclearENorm < ∞
  · have htc : K ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
      simpa [TauCeti.OperatorGauge.mem_finiteSubmodule,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass] using hcond.2
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [charFun_apply, charFun_hilbertGaussian (m + h) hcond.1 htc t,
      integral_map (measurable_add_const h).aemeasurable (by fun_prop)]
    have hpt (x : H) : Complex.exp (Complex.ofReal ⟪x + h, t⟫_ℝ * Complex.I) =
        Complex.exp (Complex.ofReal ⟪h, t⟫_ℝ * Complex.I) *
          Complex.exp (Complex.ofReal ⟪x, t⟫_ℝ * Complex.I) := by
      rw [← Complex.exp_add, inner_add_left]; congr 1; push_cast; ring
    simp_rw [hpt]
    rw [integral_const_mul, ← charFun_apply, charFun_hilbertGaussian m hcond.1 htc t,
      ← Complex.exp_add, inner_add_right, real_inner_comm h t]
    congr 1; push_cast; ring
  · rw [hilbertGaussian_of_not m hcond, hilbertGaussian_of_not (m + h) hcond,
      Measure.map_dirac' (by fun_prop)]

private lemma ae_tendsto_of_summable_integral_abs_sub {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} (hf : ∀ k, Measurable (f k))
    (hf_int : ∀ k, Integrable (fun x ↦ |f (k + 1) x - f k x|) μ)
    (hbound : ∀ k, ∫ x, |f (k + 1) x - f k x| ∂μ ≤ (1 / 2 : ℝ) ^ k) :
    ∃ L : α → ℝ, Measurable L ∧ ∀ᵐ x ∂μ, Tendsto (fun k ↦ f k x) atTop (𝓝 (L x)) := by
  let gpos (k : ℕ) (x : α) : ℝ≥0∞ := ENNReal.ofReal (max (f k x) 0)
  let gneg (k : ℕ) (x : α) : ℝ≥0∞ := ENNReal.ofReal (max (-f k x) 0)
  let L : α → ℝ := fun x ↦
    (Filter.limsup (fun k ↦ gpos k x) atTop).toReal -
      (Filter.limsup (fun k ↦ gneg k x) atTop).toReal
  have hL_meas : Measurable L :=
    (ENNReal.measurable_toReal.comp (Measurable.limsup fun k ↦
      ENNReal.measurable_ofReal.comp ((hf k).max measurable_const))).sub
      (ENNReal.measurable_toReal.comp (Measurable.limsup fun k ↦
        ENNReal.measurable_ofReal.comp ((hf k).neg.max measurable_const)))
  refine ⟨L, hL_meas, ?_⟩
  let d (k : ℕ) (x : α) : ℝ≥0∞ := ENNReal.ofReal |f (k + 1) x - f k x|
  have hd_m (k : ℕ) : Measurable (d k) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ((hf (k + 1)).sub (hf k)))
  have htsum_lt : ∫⁻ x, ∑' k, d k x ∂μ < ∞ := by
    rw [lintegral_tsum (fun k ↦ (hd_m k).aemeasurable)]
    have hterm (k : ℕ) : ∫⁻ x, d k x ∂μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hf_int k) (ae_of_all _ fun _ ↦ abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hbound k)
    have hs : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine (tsum_le_tsum hterm).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hd_m) htsum_lt.ne] with x hx_lt
  have hsum_abs : Summable (fun k ↦ |f (k + 1) x - f k x|) := by
    refine summable_of_sum_le (c := (∑' k, d k x).toReal) (fun _ ↦ abs_nonneg _) fun s ↦ ?_
    have hle : ∑ k ∈ s, ENNReal.ofReal |f (k + 1) x - f k x| ≤ ∑' k, d k x :=
      CompleteLattice.summable.sum_le_tsum s fun k _ ↦ zero_le (a := d k x)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)] at hle
    exact (ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).symm.trans_le
      (ENNReal.toReal_mono hx_lt.ne hle)
  have hsum_diff : Summable (fun k ↦ f (k + 1) x - f k x) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hsum_abs)
  let lim_x : ℝ := f 0 x + ∑' k, (f (k + 1) x - f k x)
  have htend : Tendsto (fun k ↦ f k x) atTop (𝓝 lim_x) := by
    refine ((tendsto_const_nhds (x := f 0 x)).add hsum_diff.hasSum.tendsto_sum_nat).congr fun n ↦ ?_
    simp [Finset.sum_range_sub (fun k ↦ f k x) n]
  have hpos_lim : Filter.limsup (fun k ↦ gpos k x) atTop = ENNReal.ofReal (max lim_x 0) :=
    ((ENNReal.continuous_ofReal.comp (continuous_id.max continuous_const)).tendsto _).comp
      htend |>.limsup_eq
  have hneg_lim : Filter.limsup (fun k ↦ gneg k x) atTop = ENNReal.ofReal (max (-lim_x) 0) :=
    ((ENNReal.continuous_ofReal.comp (continuous_neg.max continuous_const)).tendsto _).comp
      htend |>.limsup_eq
  have hL_eq : L x = lim_x := by
    dsimp only [L]
    rw [hpos_lim, hneg_lim, ENNReal.toReal_ofReal (le_max_right _ _),
      ENNReal.toReal_ofReal (le_max_right _ _)]
    rcases le_total lim_x 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
    · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring
  rwa [hL_eq]

private lemma integrable_cexp_mul_gaussianReal {μ : ℝ} {v : ℝ≥0} (z : ℂ) :
    Integrable (fun y : ℝ ↦ Complex.exp (z * y)) (gaussianReal μ v) := by
  refine integrable_cexp_mul_of_re_mem_integrableExpSet aemeasurable_id ?_
  change z.re ∈ integrableExpSet id (gaussianReal μ v)
  rw [integrableExpSet_id_gaussianReal]; trivial

private lemma integrable_and_integral_exp_sub_half_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {L : α → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hL : HasLaw L (gaussianReal 0 (NNReal.mk v hv)) μ) :
    Integrable (fun x ↦ Real.exp (L x - v / 2)) μ ∧
      ∫ x, Real.exp (L x - v / 2) ∂μ = 1 := by
  have heq : (fun x ↦ Real.exp (L x - v / 2)) =
      (fun y : ℝ ↦ Real.exp (-(v / 2)) * Real.exp (1 * y)) ∘ L := by
    ext x; dsimp only [Function.comp_apply]; rw [← Real.exp_add]; congr 1; ring
  have hcont : Continuous fun y : ℝ ↦ Real.exp (-(v / 2)) * Real.exp (1 * y) := by fun_prop
  rw [heq]
  refine ⟨hL.integrable_comp
      ((integrable_exp_mul_gaussianReal (μ := 0) (v := NNReal.mk v hv) 1).const_mul _), ?_⟩
  rw [hL.integral_comp hcont.aestronglyMeasurable, integral_const_mul,
    show (∫ a : ℝ, Real.exp (1 * a) ∂gaussianReal 0 (NNReal.mk v hv)) =
      mgf id (gaussianReal 0 (NNReal.mk v hv)) 1 from rfl,
    mgf_gaussianReal HasLaw.id]
  simp [← Real.exp_add]

omit [CompleteSpace H] [SecondCountableTopology H] in
private lemma tendsto_integral_cexp_inner_mul_density {μ₀ : Measure H}
    {ρ_k : ℕ → H → ℝ} {ρ : H → ℝ} (hρk_int : ∀ k, Integrable (ρ_k k) μ₀)
    (hρ_int : Integrable ρ μ₀) (hρk_nn : ∀ k, ∀ᵐ x ∂μ₀, 0 ≤ ρ_k k x)
    (htend_ae : ∀ᵐ x ∂μ₀, Tendsto (fun k ↦ ρ_k k x) atTop (𝓝 (ρ x)))
    (htend_int : Tendsto (fun k ↦ ∫ x, ρ_k k x ∂μ₀) atTop (𝓝 (∫ x, ρ x ∂μ₀))) (t : H) :
    Tendsto (fun k ↦ ∫ x, Complex.exp (Complex.ofReal ⟪x, t⟫_ℝ * Complex.I) * (ρ_k k x : ℂ) ∂μ₀)
      atTop (𝓝 (∫ x, Complex.exp (Complex.ofReal ⟪x, t⟫_ℝ * Complex.I) * (ρ x : ℂ) ∂μ₀)) := by
  have hre := tendsto_integral_mul_of_tendsto_density_ae hρk_int hρ_int hρk_nn htend_ae htend_int
    (by fun_prop : Continuous fun x : H ↦ Real.cos ⟪x, t⟫_ℝ).aestronglyMeasurable
    ⟨1, fun x ↦ Real.abs_cos_le_one _⟩
  have him := tendsto_integral_mul_of_tendsto_density_ae hρk_int hρ_int hρk_nn htend_ae htend_int
    (by fun_prop : Continuous fun x : H ↦ Real.sin ⟪x, t⟫_ℝ).aestronglyMeasurable
    ⟨1, fun x ↦ Real.abs_sin_le_one _⟩
  have hsplit {f : H → ℝ} (hf : Integrable f μ₀) :
      ∫ x, Complex.exp (Complex.ofReal ⟪x, t⟫_ℝ * Complex.I) * (f x : ℂ) ∂μ₀ =
        ((∫ x, Real.cos ⟪x, t⟫_ℝ * f x ∂μ₀ : ℝ) : ℂ) +
          Complex.I * ((∫ x, Real.sin ⟪x, t⟫_ℝ * f x ∂μ₀ : ℝ) : ℂ) := by
    have hpt (x : H) : Complex.exp (Complex.ofReal ⟪x, t⟫_ℝ * Complex.I) * (f x : ℂ) =
        ((Real.cos ⟪x, t⟫_ℝ * f x : ℝ) : ℂ) + Complex.I * ((Real.sin ⟪x, t⟫_ℝ * f x : ℝ) : ℂ) := by
      rw [Complex.exp_mul_I]; push_cast; ring
    simp_rw [hpt]
    have hcos : Integrable (fun x ↦ ((Real.cos ⟪x, t⟫_ℝ * f x : ℝ) : ℂ)) μ₀ :=
      (hf.bdd_mul (by fun_prop : Continuous fun x : H ↦ Real.cos ⟪x, t⟫_ℝ).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)).ofReal
    have hsin : Integrable (fun x ↦ ((Real.sin ⟪x, t⟫_ℝ * f x : ℝ) : ℂ)) μ₀ :=
      (hf.bdd_mul (by fun_prop : Continuous fun x : H ↦ Real.sin ⟪x, t⟫_ℝ).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)).ofReal
    have hcos_eq : ∫ x, ((Real.cos ⟪x, t⟫_ℝ * f x : ℝ) : ℂ) ∂μ₀ =
        ((∫ x, Real.cos ⟪x, t⟫_ℝ * f x ∂μ₀ : ℝ) : ℂ) := by
      simpa using (_root_.integral_ofReal (𝕜 := ℂ) (μ := μ₀)
        (f := fun x ↦ Real.cos ⟪x, t⟫_ℝ * f x))
    have hsin_eq : ∫ x, ((Real.sin ⟪x, t⟫_ℝ * f x : ℝ) : ℂ) ∂μ₀ =
        ((∫ x, Real.sin ⟪x, t⟫_ℝ * f x ∂μ₀ : ℝ) : ℂ) := by
      simpa using (_root_.integral_ofReal (𝕜 := ℂ) (μ := μ₀)
        (f := fun x ↦ Real.sin ⟪x, t⟫_ℝ * f x))
    rw [integral_add hcos (hsin.const_mul Complex.I), integral_const_mul, hcos_eq, hsin_eq]
  simp_rw [fun k ↦ hsplit (hρk_int k), hsplit hρ_int]
  exact (Complex.continuous_ofReal.tendsto _ |>.comp hre).add
    (tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto _ |>.comp him))

private lemma integral_cexp_inner_mul_exp_gaussian {K : H →L[ℝ] H} {μ₀ : Measure H}
    [IsGaussian μ₀] (hmean : μ₀[id] = 0) (hcov : centeredCovarianceOperator μ₀ = K)
    (hpos : K.IsPositive) (t w : H) {v : ℝ} (hv_nn : 0 ≤ v)
    (hvar : Var[fun x : H ↦ ⟪w, x⟫_ℝ; μ₀] = v) :
    ∫ x, Complex.exp (Complex.ofReal ⟪x, t⟫_ℝ * Complex.I) *
        (Real.exp (⟪w, x⟫_ℝ - v / 2) : ℂ) ∂μ₀ =
      Complex.exp (Complex.ofReal ⟪t, K w⟫_ℝ * Complex.I - (⟪K t, t⟫_ℝ : ℂ) / 2) := by
  have hcov_fn (v₁ v₂ : H) : cov[fun x : H ↦ ⟪v₁, x⟫_ℝ, fun x : H ↦ ⟪v₂, x⟫_ℝ; μ₀] =
      ⟪K v₁, v₂⟫_ℝ := by
    rw [← hcov, inner_centeredCovarianceOperator,
      covarianceBilin_apply_eq_cov (IsGaussian.memLp_two_id (μ := μ₀))]
  have hmem2 (u : H) : MemLp (fun x : H ↦ ⟪u, x⟫_ℝ) 2 μ₀ :=
    (IsGaussian.memLp_two_id (μ := μ₀)).const_inner (𝕜 := ℝ) u
  have hcov_ww : cov[fun x : H ↦ ⟪w, x⟫_ℝ, fun x : H ↦ ⟪w, x⟫_ℝ; μ₀] =
      Var[fun x : H ↦ ⟪w, x⟫_ℝ; μ₀] :=
    covariance_self (hmem2 w).aemeasurable
  have hKw_eq : ⟪K w, w⟫_ℝ = v := by
    rw [← hcov_fn w w, hcov_ww, hvar]
  let c : ℝ := ⟪K t, w⟫_ℝ
  let a : ℝ := if v = 0 then 0 else c / v
  have hc_eq_av : a * v = c := by
    by_cases hv : v = 0
    · have hKw0 : K w = 0 := (apply_eq_zero_iff_inner_eq_zero_of_isPositive hpos w).2
        (hKw_eq.trans hv)
      have hc0 : c = 0 := by
        calc c = ⟪K t, w⟫_ℝ := rfl
          _ = ⟪t, K w⟫_ℝ := hpos.isSymmetric t w
          _ = 0 := by rw [hKw0, inner_zero_right]
      simp [hv, hc0]
    · simp [a, hv]
  let R : H →L[ℝ] ℝ := innerSL ℝ t - a • innerSL ℝ w
  have hcov_R : cov[fun x ↦ R x, fun x ↦ ⟪w, x⟫_ℝ; μ₀] = 0 := by
    change cov[fun x : H ↦ ⟪t, x⟫_ℝ - a * ⟪w, x⟫_ℝ, fun x ↦ ⟪w, x⟫_ℝ; μ₀] = 0
    rw [covariance_fun_sub_left (hmem2 t) ((hmem2 w).const_mul a) (hmem2 w),
      covariance_const_mul_left, hcov_fn t w, hcov_fn w w, hKw_eq]
    linarith [hc_eq_av]
  have hindep : IndepFun (fun x : H ↦ R x) (fun x : H ↦ ⟪w, x⟫_ℝ) μ₀ := by
    refine ((IsGaussian.hasGaussianLaw_id (μ := μ₀)).map_fun
      (R.prod (innerSL ℝ w))).indepFun_of_covariance_inner fun x y ↦ ?_
    have heq1 : (fun ω : H ↦ ⟪x, R (id ω)⟫_ℝ) = fun ω : H ↦ x * R ω := by
      ext ω; simp [RCLike.inner_apply, mul_comm]
    have heq2 : (fun ω : H ↦ ⟪y, (innerSL ℝ w) (id ω)⟫_ℝ) = fun ω : H ↦ y * ⟪w, ω⟫_ℝ := by
      ext ω; simp [RCLike.inner_apply, mul_comm]
    change cov[fun ω : H ↦ ⟪x, R (id ω)⟫_ℝ, fun ω : H ↦ ⟪y, (innerSL ℝ w) (id ω)⟫_ℝ; μ₀] = 0
    rw [heq1, heq2, covariance_const_mul_left, covariance_const_mul_right, hcov_R, mul_zero,
      mul_zero]
  let v_nn : ℝ≥0 := ⟨v, hv_nn⟩
  have hlaw_w : HasLaw (fun x : H ↦ ⟪w, x⟫_ℝ) (gaussianReal 0 v_nn) μ₀ := by
    refine ⟨(innerSL ℝ w).continuous.measurable.aemeasurable, ?_⟩
    have hg := IsGaussian.map_eq_gaussianReal (μ := μ₀) (innerSL ℝ w)
    have hm : μ₀[(innerSL ℝ w)] = 0 := by
      rw [(innerSL ℝ w).integral_comp_id_comm (IsGaussian.integrable_id (μ := μ₀)),
        show (∫ x, x ∂μ₀) = μ₀[id] from rfl, hmean, map_zero]
    have hvar' : Var[⇑(innerSL ℝ w); μ₀] = v := hvar
    rw [hm, hvar'] at hg
    refine hg.trans ?_
    congr 1; ext; exact max_eq_left hv_nn
  let F₁ : ℝ → ℂ := fun r ↦ Complex.exp (Complex.ofReal r * Complex.I)
  let F₂ : ℝ → ℂ := fun y ↦ Complex.exp ((1 + Complex.I * a) * (y : ℂ) - ((v / 2 : ℝ) : ℂ))
  have hsplit (x : H) :
      Complex.exp (Complex.ofReal ⟪x, t⟫_ℝ * Complex.I) * (Real.exp (⟪w, x⟫_ℝ - v / 2) : ℂ) =
        F₁ (R x) * F₂ ⟪w, x⟫_ℝ := by
    dsimp only [F₁, F₂, R]
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm t x]
    push_cast; ring
  simp_rw [hsplit]
  have hindep_comp : IndepFun (fun x : H ↦ F₁ (R x)) (fun x : H ↦ F₂ ⟪w, x⟫_ℝ) μ₀ :=
    hindep.comp (by fun_prop : Continuous F₁).measurable (by fun_prop : Continuous F₂).measurable
  rw [hindep_comp.integral_fun_mul_eq_mul_integral
    (by fun_prop : Continuous fun x : H ↦ F₁ (R x)).aestronglyMeasurable
    (by fun_prop : Continuous fun x : H ↦ F₂ ⟪w, x⟫_ℝ).aestronglyMeasurable]
  have h1_val : ∫ x, F₁ (R x) ∂μ₀ = Complex.exp (-((Var[R; μ₀] : ℝ) : ℂ) / 2) := by
    have hm_R : μ₀[R] = 0 := by
      rw [R.integral_comp_id_comm (IsGaussian.integrable_id (μ := μ₀)),
        show (∫ x, x ∂μ₀) = μ₀[id] from rfl, hmean, map_zero]
    have hcf := ((IsGaussian.hasGaussianLaw_id (μ := μ₀)).map_fun R).charFun_map_eq 1
    have hcf_eq : charFun (μ₀.map R) 1 = ∫ x, F₁ (R x) ∂μ₀ := by
      rw [charFun_apply_real, integral_map R.continuous.measurable.aemeasurable (by fun_prop)]
      simp [F₁]
    rw [← hcf_eq]
    simpa [hm_R, neg_div] using hcf
  have h2_val : ∫ x, F₂ ⟪w, x⟫_ℝ ∂μ₀ =
      Complex.exp (-((v / 2 : ℝ) : ℂ) + ((v : ℂ) * (1 + Complex.I * (a : ℂ)) ^ 2 / 2)) := by
    have heq : (fun x : H ↦ F₂ ⟪w, x⟫_ℝ) = fun x : H ↦
        Complex.exp (-((v / 2 : ℝ) : ℂ)) * Complex.exp ((1 + Complex.I * a) * (⟪w, x⟫_ℝ : ℂ)) := by
      ext x; dsimp only [F₂]; rw [← Complex.exp_add]; congr 1; ring
    rw [heq, integral_const_mul]
    change _ * complexMGF (fun x : H ↦ ⟪w, x⟫_ℝ) μ₀ (1 + Complex.I * a) = _
    rw [complexMGF_gaussianReal hlaw_w (1 + Complex.I * a), ← Complex.exp_add]
    congr 1; rw [show ((v_nn : ℝ≥0) : ℝ) = v from rfl]; push_cast; ring
  have hvar_R : Var[R; μ₀] = ⟪K t, t⟫_ℝ - a ^ 2 * v := by
    change Var[fun x : H ↦ ⟪t, x⟫_ℝ - a * ⟪w, x⟫_ℝ; μ₀] = _
    have hcov_tt : cov[fun x : H ↦ ⟪t, x⟫_ℝ, fun x : H ↦ ⟪t, x⟫_ℝ; μ₀] =
        Var[fun x : H ↦ ⟪t, x⟫_ℝ; μ₀] :=
      covariance_self (hmem2 t).aemeasurable
    rw [variance_fun_sub (hmem2 t) ((hmem2 w).const_mul a),
      variance_const_mul, covariance_const_mul_right,
      ← hcov_tt, ← hcov_ww, hcov_fn t t, hcov_fn t w, hcov_fn w w, hKw_eq]
    rw [show ⟪K t, w⟫_ℝ = a * v from hc_eq_av.symm]; ring
  have hsym_tw : ⟪t, K w⟫_ℝ = c := (hpos.isSymmetric t w).symm
  rw [h1_val, h2_val, ← Complex.exp_add, hvar_R, hsym_tw]
  congr 1
  have hc_av_c : (a : ℂ) * (v : ℂ) = (c : ℂ) := by exact_mod_cast hc_eq_av
  push_cast
  calc -((⟪K t, t⟫_ℝ : ℂ) - (a : ℂ) ^ 2 * (v : ℂ)) / 2 +
        (-((v : ℂ) / 2) + (v : ℂ) * (1 + Complex.I * (a : ℂ)) ^ 2 / 2)
      = Complex.I * ((a : ℂ) * (v : ℂ)) - (⟪K t, t⟫_ℝ : ℂ) / 2 := by
          ring_nf; rw [Complex.I_sq]; ring
    _ = Complex.ofReal c * Complex.I - (⟪K t, t⟫_ℝ : ℂ) / 2 := by
        rw [hc_av_c, mul_comm Complex.I]

private lemma exists_cameronMartinLogDensity_seq {K : H →L[ℝ] H} (hpos : K.IsPositive)
    (htc : K ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    {h : H} (hmem : h ∈ cameronMartinSubmodule K) :
    ∃ (L : H → ℝ) (w : ℕ → H),
      Measurable L ∧
      HasLaw L (gaussianReal 0 ⟨cameronMartinNorm K h ^ 2, sq_nonneg _⟩) (hilbertGaussian 0 K) ∧
      (∀ᵐ x ∂(hilbertGaussian 0 K), Tendsto (fun k ↦ ⟪w k, x⟫_ℝ) atTop (𝓝 (L x))) ∧
      Tendsto (fun k ↦ CFC.sqrt K (w k)) atTop (𝓝 (cameronMartinSqrtInv K h)) ∧
      hilbertGaussian h K =
        (hilbertGaussian 0 K).withDensity
          (fun x ↦ ENNReal.ofReal (Real.exp (L x - cameronMartinNorm K h ^ 2 / 2))) := by
  classical
  have hfin : K.nuclearENorm < ∞ := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] at htc
  obtain ⟨s, b, lam, hb_coe, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
      (K.isCompactOperator_of_nuclearENorm_ne_top hfin.ne) hpos.isSymmetric
  have hK_apply (i : s) : K (b i) = lam i • b i := by
    rw [congrFun hb_coe i]; exact (hev i).apply_eq_smul
  have hlam_nn := eigenvalue_nonneg_of_isPositive hpos b hK_apply
  have hsqrt := sqrt_eq_hilbertBasisDiagCLM hpos b hK_apply
  have hbdd := memℓp_infty_sqrt_eigenvalues b hK_apply
  set u := cameronMartinSqrtInv K h
  have hu_orth := cameronMartinSqrtInv_mem_orthogonal K h
  have hu_sqrt : CFC.sqrt K u = h := apply_sqrt_cameronMartinSqrtInv hmem
  have hu_lam0 (i : s) (hi : lam i = 0) : ⟪b i, u⟫_ℝ = 0 := by
    have hker : b i ∈ LinearMap.ker (CFC.sqrt K).toLinearMap := by
      rw [ker_sqrt_eq_ker_of_isPositive hpos, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        hK_apply i, hi, zero_smul]
    exact real_inner_comm (b i) u ▸ (Submodule.mem_orthogonal _ _).1 hu_orth (b i) hker
  have hu_sum : HasSum (fun i : s ↦ ⟪b i, u⟫_ℝ ^ 2) (‖u‖ ^ 2) := by
    have h1 := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).1 (b.repr u).2
    have h2 : ∑' i : s, ⟪b i, u⟫_ℝ ^ 2 = ‖u‖ ^ 2 := by
      have h_lp := lp.norm_rpow_eq_tsum
        (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (b.repr u)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h_lp
      rw [← b.repr.norm_map u, h_lp]
      exact tsum_congr fun i ↦ by rw [b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    rw [← h2]
    exact (h1.congr fun i ↦ by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      rw [b.repr_apply_apply, Real.norm_eq_abs, sq_abs]).hasSum
  have happrox (k : ℕ) : ∃ G : Finset s,
      ∀ F : Finset s, G ⊆ F → ‖u‖ ^ 2 - ∑ i ∈ F, ⟪b i, u⟫_ℝ ^ 2 ≤ (1 / 4 : ℝ) ^ k := by
    rw [HasSum, SummationFilter.unconditional_filter] at hu_sum
    obtain ⟨G, hG⟩ := Filter.eventually_atTop.1
      (hu_sum (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < (1 / 4) ^ k)))
    refine ⟨G, fun F hGF ↦ ?_⟩
    have hb := hG F hGF
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hb
    exact (le_abs_self _).trans hb.le
  choose G hG using happrox
  let F : ℕ → Finset s :=
    Nat.rec (motive := fun _ ↦ Finset s) (G 0) fun k prev ↦ prev ∪ G (k + 1)
  have hF_mono : Monotone F := monotone_nat_of_le_succ fun k ↦ Finset.subset_union_left
  have hF_bound (k : ℕ) : ‖u‖ ^ 2 - ∑ i ∈ F k, ⟪b i, u⟫_ℝ ^ 2 ≤ (1 / 4 : ℝ) ^ k := by
    cases k with
    | zero => exact hG 0 (G 0) subset_rfl
    | succ k => exact hG (k + 1) (F k ∪ G (k + 1)) Finset.subset_union_right
  let w : ℕ → H := fun k ↦
    ∑ i ∈ F k, (if lam i = 0 then 0 else ⟪b i, u⟫_ℝ / √(lam i)) • b i
  let μ₀ : Measure H := hilbertGaussian 0 K
  have hμ₀_mean : μ₀[id] = 0 := integral_id_hilbertGaussian 0 K
  have hμ₀_cov : centeredCovarianceOperator μ₀ = K :=
    centeredCovarianceOperator_hilbertGaussian 0 hpos htc
  have hcov_w (v₁ v₂ : H) : cov[fun x : H ↦ ⟪v₁, x⟫_ℝ, fun x : H ↦ ⟪v₂, x⟫_ℝ; μ₀] =
      ⟪K v₁, v₂⟫_ℝ := by
    rw [← hμ₀_cov, inner_centeredCovarianceOperator,
      covarianceBilin_apply_eq_cov (IsGaussian.memLp_two_id (μ := μ₀))]
  have hKw (k : ℕ) : K (w k) =
      ∑ i ∈ F k, (if lam i = 0 then 0 else √(lam i) * ⟪b i, u⟫_ℝ) • b i := by
    simp only [w, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hK_apply i, smul_smul]
    by_cases hi : lam i = 0
    · simp [hi]
    · have hpos_sq : √(lam i) ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne (hlam_nn i) (Ne.symm hi))).ne'
      simp only [hi, ↓reduceIte]; congr 1
      calc (⟪b i, u⟫_ℝ / √(lam i)) * lam i
          = (⟪b i, u⟫_ℝ / √(lam i)) * (√(lam i) * √(lam i)) := by
              rw [Real.mul_self_sqrt (hlam_nn i)]
        _ = √(lam i) * ⟪b i, u⟫_ℝ := by field_simp [hpos_sq]
  have hsqrt_w (k : ℕ) : CFC.sqrt K (w k) = ∑ i ∈ F k, ⟪b i, u⟫_ℝ • b i := by
    simp only [w, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsqrt, hilbertBasisDiagCLM_apply_basis b hbdd i, smul_smul]
    by_cases hi : lam i = 0
    · simp [hi, hu_lam0 i hi]
    · have hpos_sq : √(lam i) ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne (hlam_nn i) (Ne.symm hi))).ne'
      simp only [hi, ↓reduceIte]; rw [div_mul_cancel₀ _ hpos_sq]
  have hsqrt_w_tend : Tendsto (fun k ↦ CFC.sqrt K (w k)) atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    have hsq : ‖CFC.sqrt K (w k) - u‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := by
      rw [hsqrt_w k, norm_sub_sq_real]
      have hinner : ⟪∑ i ∈ F k, ⟪b i, u⟫_ℝ • b i, u⟫_ℝ = ∑ i ∈ F k, ⟪b i, u⟫_ℝ ^ 2 := by
        rw [sum_inner]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [inner_smul_left, RCLike.conj_to_real, sq]
      have hnorm_sum : ‖∑ i ∈ F k, ⟪b i, u⟫_ℝ • b i‖ ^ 2 = ∑ i ∈ F k, ⟪b i, u⟫_ℝ ^ 2 := by
        rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℝ)
          fun i _ j _ hij ↦ by simp [inner_smul_left, inner_smul_right, b.orthonormal.2 hij]]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs, sq_abs]
      rw [hnorm_sum, hinner]
      calc ∑ i ∈ F k, ⟪b i, u⟫_ℝ ^ 2 - 2 * ∑ i ∈ F k, ⟪b i, u⟫_ℝ ^ 2 + ‖u‖ ^ 2
          = ‖u‖ ^ 2 - ∑ i ∈ F k, ⟪b i, u⟫_ℝ ^ 2 := by ring
        _ ≤ (1 / 4 : ℝ) ^ k := hF_bound k
        _ = ((1 / 2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  have hvar_w (k : ℕ) : Var[fun x : H ↦ ⟪w k, x⟫_ℝ; μ₀] = ∑ i ∈ F k, ⟪b i, u⟫_ℝ ^ 2 := by
    have hcov_wk : cov[fun x : H ↦ ⟪w k, x⟫_ℝ, fun x : H ↦ ⟪w k, x⟫_ℝ; μ₀] =
        Var[fun x : H ↦ ⟪w k, x⟫_ℝ; μ₀] :=
      covariance_self ((IsGaussian.memLp_two_id (μ := μ₀)).const_inner (𝕜 := ℝ) (w k)).aemeasurable
    rw [← hcov_wk, hcov_w (w k) (w k), hKw k, sum_inner]
    simp only [inner_smul_left, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hw_inner : ⟪b i, w k⟫_ℝ = if lam i = 0 then 0 else ⟪b i, u⟫_ℝ / √(lam i) := by
      dsimp only [w]
      rw [inner_sum]; simp_rw [inner_smul_right]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [b.orthonormal.2 hji.symm, mul_zero])
        (fun h ↦ (h hi).elim), real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
    rw [hw_inner]
    by_cases h0 : lam i = 0
    · simp [h0, hu_lam0 i h0]
    · have hpos_sq : √(lam i) ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne (hlam_nn i) (Ne.symm h0))).ne'
      simp only [h0, ↓reduceIte]; field_simp [hpos_sq]
  have hbound_diff (k : ℕ) : ∫ x, |⟪w (k + 1), x⟫_ℝ - ⟪w k, x⟫_ℝ| ∂μ₀ ≤ (1 / 2 : ℝ) ^ k := by
    simp_rw [← inner_sub_left]
    have hmem_lp2 : MemLp (fun x : H ↦ ⟪w (k + 1) - w k, x⟫_ℝ) 2 μ₀ :=
      (IsGaussian.memLp_two_id (μ := μ₀)).const_inner (𝕜 := ℝ) (w (k + 1) - w k)
    have hL1_le : ∫ x, |⟪w (k + 1) - w k, x⟫_ℝ| ∂μ₀ ≤
        √(∫ x, ⟪w (k + 1) - w k, x⟫_ℝ ^ 2 ∂μ₀) := by
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
        (memLp_const (1 : ℝ)) hmem_lp2.abs
      simp only [Pi.abs_apply, one_mul, one_pow, integral_const, probReal_univ, smul_eq_mul,
        mul_one, sq_abs] at hcs
      exact Real.le_sqrt_of_sq_le hcs
    have hmean_0 : μ₀[fun x : H ↦ ⟪w (k + 1) - w k, x⟫_ℝ] = 0 := by
      rw [show (fun x : H ↦ ⟪w (k + 1) - w k, x⟫_ℝ) = innerSL ℝ (w (k + 1) - w k) from rfl,
        (innerSL ℝ (w (k + 1) - w k)).integral_comp_id_comm (IsGaussian.integrable_id (μ := μ₀)),
        show (∫ x, x ∂μ₀) = μ₀[id] from rfl, hμ₀_mean, map_zero]
    have hvar_diff : Var[fun x : H ↦ ⟪w (k + 1) - w k, x⟫_ℝ; μ₀] ≤ (1 / 4 : ℝ) ^ k := by
      have hcov_diff : cov[fun x : H ↦ ⟪w (k + 1) - w k, x⟫_ℝ,
          fun x : H ↦ ⟪w (k + 1) - w k, x⟫_ℝ; μ₀] =
          Var[fun x : H ↦ ⟪w (k + 1) - w k, x⟫_ℝ; μ₀] :=
        covariance_self hmem_lp2.aemeasurable
      rw [← hcov_diff, hcov_w (w (k + 1) - w k) (w (k + 1) - w k)]
      have h1 : ⟪K (w (k + 1) - w k), w (k + 1) - w k⟫_ℝ =
          ‖CFC.sqrt K (w (k + 1)) - CFC.sqrt K (w k)‖ ^ 2 := by
        have hadj : ContinuousLinearMap.adjoint (CFC.sqrt K) = CFC.sqrt K :=
          (CFC.sqrt_nonneg K).isSelfAdjoint.adjoint_eq
        have hmul_eq : K (w (k + 1) - w k) = CFC.sqrt K (CFC.sqrt K (w (k + 1) - w k)) := by
          change K (w (k + 1) - w k) = (CFC.sqrt K * CFC.sqrt K) (w (k + 1) - w k)
          rw [CFC.sqrt_mul_sqrt_self K (ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos)]
        rw [hmul_eq, ← ContinuousLinearMap.adjoint_inner_right (CFC.sqrt K), hadj, map_sub,
          real_inner_self_eq_norm_sq]
      have h2 : ‖CFC.sqrt K (w (k + 1)) - CFC.sqrt K (w k)‖ ^ 2 =
          ∑ i ∈ F (k + 1) \ F k, ⟪b i, u⟫_ℝ ^ 2 := by
        rw [hsqrt_w (k + 1), hsqrt_w k, ← Finset.sum_sdiff (hF_mono (Nat.le_succ k)),
          add_sub_cancel_right,
          TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℝ)
            fun i _ j _ hij ↦ by simp [inner_smul_left, inner_smul_right, b.orthonormal.2 hij]]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs, sq_abs]
      rw [h1, h2, Finset.sum_sdiff_eq_sub (hF_mono (Nat.le_succ k))]
      have hle_u : ∑ i ∈ F (k + 1), ⟪b i, u⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [← hu_sum.tsum_eq]
        exact hu_sum.summable.sum_le_tsum (F (k + 1)) fun _ _ ↦ sq_nonneg _
      linarith [hF_bound k]
    have hint_var : ∫ x, ⟪w (k + 1) - w k, x⟫_ℝ ^ 2 ∂μ₀ =
        Var[fun x : H ↦ ⟪w (k + 1) - w k, x⟫_ℝ; μ₀] := by
      rw [variance_eq_integral hmem_lp2.aemeasurable]; simp [hmean_0]
    refine hL1_le.trans ?_
    rw [hint_var]
    calc √(Var[fun x : H ↦ ⟪w (k + 1) - w k, x⟫_ℝ; μ₀])
        ≤ √((1 / 4 : ℝ) ^ k) := Real.sqrt_le_sqrt hvar_diff
      _ = (1 / 2 : ℝ) ^ k := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / 2 : ℝ) ^ k), ← pow_mul, mul_comm k 2,
            pow_mul]; norm_num
  have hf_meas (k : ℕ) : Measurable (fun x : H ↦ ⟪w k, x⟫_ℝ) :=
    (innerSL ℝ (w k)).continuous.measurable
  have hf_int (k : ℕ) : Integrable (fun x : H ↦ |⟪w (k + 1), x⟫_ℝ - ⟪w k, x⟫_ℝ|) μ₀ := by
    rw [show (fun x : H ↦ |⟪w (k + 1), x⟫_ℝ - ⟪w k, x⟫_ℝ|) = fun x ↦ |⟪w (k + 1) - w k, x⟫_ℝ| by
      ext x; rw [inner_sub_left]]
    exact (((IsGaussian.memLp_two_id (μ := μ₀)).const_inner (𝕜 := ℝ)
      (w (k + 1) - w k)).integrable one_le_two).abs
  obtain ⟨L, hL_meas, hL_ae⟩ :=
    ae_tendsto_of_summable_integral_abs_sub hf_meas hf_int hbound_diff
  have hlim_sum : Tendsto (fun k ↦ ∑ i ∈ F k, ⟪b i, u⟫_ℝ ^ 2) atTop (𝓝 (‖u‖ ^ 2)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num))
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by
      have hle : ∑ i ∈ F k, ⟪b i, u⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [← hu_sum.tsum_eq]; exact hu_sum.summable.sum_le_tsum (F k) fun _ _ ↦ sq_nonneg _
      linarith)]
    exact hF_bound k
  let v_k : ℕ → ℝ≥0 := fun k ↦ ⟨∑ i ∈ F k, ⟪b i, u⟫_ℝ ^ 2, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
  have hlaw_k (k : ℕ) : HasLaw (fun x : H ↦ ⟪w k, x⟫_ℝ) (gaussianReal 0 (v_k k)) μ₀ := by
    refine ⟨(hf_meas k).aemeasurable, ?_⟩
    have hg := IsGaussian.map_eq_gaussianReal (μ := μ₀) (innerSL ℝ (w k))
    have hm : μ₀[(innerSL ℝ (w k))] = 0 := by
      rw [(innerSL ℝ (w k)).integral_comp_id_comm (IsGaussian.integrable_id (μ := μ₀)),
        show (∫ x, x ∂μ₀) = μ₀[id] from rfl, hμ₀_mean, map_zero]
    have hvar' : Var[⇑(innerSL ℝ (w k)); μ₀] = ∑ i ∈ F k, ⟪b i, u⟫_ℝ ^ 2 := hvar_w k
    rw [hm, hvar'] at hg
    refine hg.trans ?_
    congr 1; ext; exact max_eq_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hlaw_L : HasLaw L (gaussianReal 0 ⟨cameronMartinNorm K h ^ 2, sq_nonneg _⟩) μ₀ := by
    let v_L : ℝ≥0 := ⟨cameronMartinNorm K h ^ 2, sq_nonneg (cameronMartinNorm K h)⟩
    have : IsFiniteMeasure (μ₀.map L) := Measure.isFiniteMeasure_map μ₀ L
    change HasLaw L (gaussianReal 0 v_L) μ₀
    refine ⟨hL_meas.aemeasurable, Measure.ext_of_charFun (μ := μ₀.map L)
      (ν := gaussianReal 0 v_L) (funext fun r ↦ ?_)⟩
    rw [charFun_gaussianReal]
    have hcf_k (k : ℕ) :
        ∫ x, Complex.exp (Complex.ofReal (r * ⟪w k, x⟫_ℝ) * Complex.I) ∂μ₀ =
          Complex.exp (-((∑ i ∈ F k, ⟪b i, u⟫_ℝ ^ 2 : ℝ) * (r : ℂ) ^ 2 / 2)) := by
      have h1 : ∫ x, Complex.exp (Complex.ofReal (r * ⟪w k, x⟫_ℝ) * Complex.I) ∂μ₀ =
          charFun (μ₀.map fun x ↦ ⟪w k, x⟫_ℝ) r := by
        rw [charFun_apply_real, integral_map (hf_meas k).aemeasurable (by fun_prop)]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [mul_comm])
      rw [h1, (hlaw_k k).map_eq, charFun_gaussianReal]
      congr 1
      rw [show ((v_k k : ℝ≥0) : ℝ) = ∑ i ∈ F k, ⟪b i, u⟫_ℝ ^ 2 from rfl]
      push_cast; ring
    have hlim_int :
        Tendsto (fun k ↦ ∫ x, Complex.exp (Complex.ofReal (r * ⟪w k, x⟫_ℝ) * Complex.I) ∂μ₀)
          atTop (𝓝 (∫ x, Complex.exp (Complex.ofReal (r * L x) * Complex.I) ∂μ₀)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun k ↦ (by fun_prop : Continuous fun x : H ↦
          Complex.exp (Complex.ofReal (r * ⟪w k, x⟫_ℝ) * Complex.I)).aestronglyMeasurable)
        (integrable_const 1) (fun _ ↦ ae_of_all _ fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
        (hL_ae.mono fun x hx ↦
          ((by fun_prop : Continuous fun y : ℝ ↦
            Complex.exp (Complex.ofReal (r * y) * Complex.I)).tendsto _).comp hx)
    have hlim_rhs :
        Tendsto (fun k ↦ Complex.exp (-((∑ i ∈ F k, ⟪b i, u⟫_ℝ ^ 2 : ℝ) * (r : ℂ) ^ 2 / 2)))
          atTop (𝓝 (Complex.exp (-((‖u‖ ^ 2 : ℝ) * (r : ℂ) ^ 2 / 2)))) :=
      ((Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.mul continuous_const).div_const 2).neg)).tendsto _).comp
        hlim_sum
    simp_rw [hcf_k] at hlim_int
    have hlhs : charFun (μ₀.map L) r =
        ∫ x, Complex.exp (Complex.ofReal (r * L x) * Complex.I) ∂μ₀ := by
      rw [charFun_apply_real, integral_map hL_meas.aemeasurable (by fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [mul_comm])
    rw [hlhs, tendsto_nhds_unique hlim_int hlim_rhs]
    congr 1
    rw [show ((v_L : ℝ≥0) : ℝ) = ‖u‖ ^ 2 by
      simp only [v_L, cameronMartinNorm_def, u]; rfl]
    push_cast; ring
  refine ⟨L, w, hL_meas, hlaw_L, hL_ae, hsqrt_w_tend, ?_⟩
  let ρ : H → ℝ := fun x ↦ Real.exp (L x - cameronMartinNorm K h ^ 2 / 2)
  let ν : Measure H := μ₀.withDensity (fun x ↦ ENNReal.ofReal (ρ x))
  have ⟨hρ_int, hρ_integral⟩ := integrable_and_integral_exp_sub_half_sq (sq_nonneg _) hlaw_L
  have _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_withDensity_ofReal hρ_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      hρ_integral
  refine Measure.ext_of_charFun (μ := hilbertGaussian h K) (ν := ν) (funext fun t ↦ ?_)
  rw [charFun_hilbertGaussian h hpos htc t, charFun_apply]
  let ρ_k : ℕ → H → ℝ := fun k x ↦ Real.exp (⟪w k, x⟫_ℝ - (∑ i ∈ F k, ⟪b i, u⟫_ℝ ^ 2) / 2)
  have hρk_props (k : ℕ) :=
    integrable_and_integral_exp_sub_half_sq (v_k k).2 (hlaw_k k)
  have hρk_tend_ae : ∀ᵐ x ∂μ₀, Tendsto (fun k ↦ ρ_k k x) atTop (𝓝 (ρ x)) :=
    hL_ae.mono fun x hx ↦ (Real.continuous_exp.tendsto _).comp (hx.sub (hlim_sum.div_const 2))
  have hρk_tend_int : Tendsto (fun k ↦ ∫ x, ρ_k k x ∂μ₀) atTop (𝓝 (∫ x, ρ x ∂μ₀)) := by
    rw [hρ_integral]
    exact tendsto_const_nhds.congr fun k ↦ ((hρk_props k).2).symm
  have hcomplex_tend :
      Tendsto (fun k ↦ ∫ x, Complex.exp (Complex.ofReal ⟪x, t⟫_ℝ * Complex.I) * (ρ_k k x : ℂ) ∂μ₀)
        atTop (𝓝 (∫ x, Complex.exp (Complex.ofReal ⟪x, t⟫_ℝ * Complex.I) * (ρ x : ℂ) ∂μ₀)) :=
    tendsto_integral_cexp_inner_mul_density (fun k ↦ (hρk_props k).1) hρ_int
      (fun _ ↦ ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hρk_tend_ae hρk_tend_int t
  have hcf_k_val (k : ℕ) :
      ∫ x, Complex.exp (Complex.ofReal ⟪x, t⟫_ℝ * Complex.I) * (ρ_k k x : ℂ) ∂μ₀ =
        Complex.exp (Complex.ofReal ⟪t, CFC.sqrt K (CFC.sqrt K (w k))⟫_ℝ * Complex.I -
          (⟪K t, t⟫_ℝ : ℂ) / 2) := by
    rw [integral_cexp_inner_mul_exp_gaussian hμ₀_mean hμ₀_cov hpos t (w k)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hvar_w k)]
    have hmul_eq : K (w k) = CFC.sqrt K (CFC.sqrt K (w k)) := by
      change K (w k) = (CFC.sqrt K * CFC.sqrt K) (w k)
      rw [CFC.sqrt_mul_sqrt_self K (ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos)]
    rw [hmul_eq]
  have hrhs_tend :
      Tendsto (fun k ↦ Complex.exp (Complex.ofReal ⟪t, CFC.sqrt K (CFC.sqrt K (w k))⟫_ℝ *
          Complex.I - (⟪K t, t⟫_ℝ : ℂ) / 2)) atTop
        (𝓝 (Complex.exp (Complex.ofReal ⟪t, h⟫_ℝ * Complex.I - (⟪K t, t⟫_ℝ : ℂ) / 2))) := by
    have hcont : Continuous fun x : H ↦
        Complex.exp (Complex.ofReal ⟪t, CFC.sqrt K x⟫_ℝ * Complex.I - (⟪K t, t⟫_ℝ : ℂ) / 2) :=
      Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp
          (continuous_const.inner (CFC.sqrt K).continuous)).mul continuous_const).sub
          continuous_const)
    have hcomp := (hcont.tendsto u).comp hsqrt_w_tend
    rw [hu_sqrt] at hcomp
    exact hcomp
  have hcomplex_tend' := hcomplex_tend.congr fun k ↦ hcf_k_val k
  have hint_ν :
      ∫ x, Complex.exp (Complex.ofReal ⟪x, t⟫_ℝ * Complex.I) ∂ν =
        ∫ x, Complex.exp (Complex.ofReal ⟪x, t⟫_ℝ * Complex.I) * (ρ x : ℂ) ∂μ₀ := by
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [ρ]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, mul_comm]
  rw [hint_ν]
  exact tendsto_nhds_unique hrhs_tend hcomplex_tend'

/-- **Cameron–Martin log-density observable on `hilbertGaussian 0 K`**: when `K` is positive and
trace-class and `h ∈ cameronMartinSubmodule K`, there exists a measurable observable `L : H → ℝ`
with law `N(0, ‖h‖_K ^ 2)` under `hilbertGaussian 0 K` such that `hilbertGaussian h K` has density
`exp (L x - ‖h‖_K ^ 2 / 2)` with respect to `hilbertGaussian 0 K`. -/
theorem exists_cameronMartinLogDensity {K : H →L[ℝ] H} (hpos : K.IsPositive)
    (htc : K ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    {h : H} (hmem : h ∈ cameronMartinSubmodule K) :
    ∃ L : H → ℝ, Measurable L ∧
      HasLaw L (gaussianReal 0 ⟨cameronMartinNorm K h ^ 2, sq_nonneg _⟩) (hilbertGaussian 0 K) ∧
      hilbertGaussian h K =
        (hilbertGaussian 0 K).withDensity
          (fun x ↦ ENNReal.ofReal (Real.exp (L x - cameronMartinNorm K h ^ 2 / 2))) := by
  obtain ⟨L, -, hL_meas, hL_law, _, _, hdens⟩ :=
    exists_cameronMartinLogDensity_seq hpos htc hmem
  exact ⟨L, hL_meas, hL_law, hdens⟩

private lemma withDensity_map_add {α : Type*} [MeasurableSpace α] [AddGroup α]
    [MeasurableAdd₂ α] [MeasurableNeg α] (μ : Measure α) (f : α → ℝ≥0∞)
    (hf : Measurable f) (h : α) :
    (μ.withDensity f).map (· + h) = (μ.map (· + h)).withDensity (fun y ↦ f (y - h)) := by
  have hm_add : Measurable (fun x : α ↦ x + h) := measurable_add_const h
  have hm_sub : Measurable (fun x : α ↦ f (x - h)) := hf.comp (measurable_sub_const h)
  ext s hs
  rw [Measure.map_apply hm_add hs, withDensity_apply _ (hs.preimage hm_add), withDensity_apply _ hs,
    setLIntegral_map hs hm_sub hm_add]
  refine setLIntegral_congr_fun (hs.preimage hm_add) fun x _ ↦ ?_
  simp [add_sub_cancel_right]

private lemma hilbertGaussian_eq_withDensity_shift {K : H →L[ℝ] H} (hpos : K.IsPositive)
    (htc : K ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    {h₁ h₂ : H} (hmem : h₂ - h₁ ∈ cameronMartinSubmodule K) :
    ∃ L : H → ℝ, Measurable L ∧
      HasLaw L (gaussianReal (-(cameronMartinNorm K (h₂ - h₁) ^ 2 / 2))
        ⟨cameronMartinNorm K (h₂ - h₁) ^ 2, sq_nonneg _⟩) (hilbertGaussian h₁ K) ∧
      hilbertGaussian h₂ K =
        (hilbertGaussian h₁ K).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (L x))) := by
  obtain ⟨L₀, hL₀_meas, hL₀_law, hdens⟩ := exists_cameronMartinLogDensity hpos htc hmem
  let Δ := cameronMartinNorm K (h₂ - h₁)
  let L : H → ℝ := fun x ↦ L₀ (x - h₁) - Δ ^ 2 / 2
  have hL_meas : Measurable L := (hL₀_meas.comp (measurable_sub_const h₁)).sub_const _
  have hmap_h1 : (hilbertGaussian 0 K).map (· + h₁) = hilbertGaussian h₁ K := by
    rw [hilbertGaussian_map_add, zero_add]
  have hshift : hilbertGaussian h₂ K =
      (hilbertGaussian h₁ K).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (L x))) := by
    calc hilbertGaussian h₂ K = (hilbertGaussian (h₂ - h₁) K).map (· + h₁) := by
          rw [hilbertGaussian_map_add, sub_add_cancel]
      _ = ((hilbertGaussian 0 K).withDensity
            (fun x ↦ ENNReal.ofReal (Real.exp (L₀ x - Δ ^ 2 / 2)))).map (· + h₁) := by
          rw [hdens]
      _ = ((hilbertGaussian 0 K).map (· + h₁)).withDensity
            (fun x ↦ ENNReal.ofReal (Real.exp (L x))) :=
          withDensity_map_add (hilbertGaussian 0 K) _
            (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
              (hL₀_meas.sub_const _))) h₁
      _ = (hilbertGaussian h₁ K).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (L x))) := by
          rw [hmap_h1]
  have hL_left : HasLaw L (gaussianReal (-(Δ ^ 2 / 2)) ⟨Δ ^ 2, sq_nonneg Δ⟩)
      (hilbertGaussian h₁ K) := by
    have hsub : HasLaw (fun x : H ↦ L₀ (x - h₁)) (gaussianReal 0 ⟨Δ ^ 2, sq_nonneg Δ⟩)
        (hilbertGaussian h₁ K) := by
      have hm_add : Measurable (fun x : H ↦ x + h₁) := measurable_add_const h₁
      have hm_sub : Measurable (fun x : H ↦ L₀ (x - h₁)) :=
        hL₀_meas.comp (measurable_sub_const h₁)
      refine ⟨hm_sub.aemeasurable, ?_⟩
      have hm_eq : Measure.map (fun x : H ↦ L₀ (x - h₁)) (hilbertGaussian h₁ K) =
          Measure.map L₀ (hilbertGaussian 0 K) := by
        rw [← hmap_h1, Measure.map_map hm_sub hm_add]
        congr 1; ext x; simp [add_sub_cancel_right]
      exact hm_eq.trans hL₀_law.map_eq
    simpa [L, sub_eq_add_neg] using gaussianReal_sub_const hsub (Δ ^ 2 / 2)
  exact ⟨L, hL_meas, hL_left, hshift⟩

/-- **Cameron–Martin absolute continuity**: `hilbertGaussian h₂ K ≪ hilbertGaussian h₁ K` whenever
`h₂ - h₁ ∈ cameronMartinSubmodule K`. -/
theorem absolutelyContinuous_hilbertGaussian {K : H →L[ℝ] H} (hpos : K.IsPositive)
    (htc : K ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    {h₁ h₂ : H} (hmem : h₂ - h₁ ∈ cameronMartinSubmodule K) :
    hilbertGaussian h₂ K ≪ hilbertGaussian h₁ K := by
  obtain ⟨L, -, -, hshift⟩ := hilbertGaussian_eq_withDensity_shift hpos htc hmem
  rw [hshift]; exact withDensity_absolutelyContinuous _ _

/-- **Left Cameron–Martin log Radon–Nikodym law**: under `P₁ = hilbertGaussian h₁ K`, the log
Radon–Nikodym derivative `x ↦ Real.log (((hilbertGaussian h₂ K).rnDeriv P₁ x).toReal)` has law
`gaussianReal (-(‖h₂ - h₁‖_K ^ 2 / 2)) ⟨‖h₂ - h₁‖_K ^ 2, _⟩`. -/
theorem hasLaw_log_rnDeriv_hilbertGaussian_left {K : H →L[ℝ] H} (hpos : K.IsPositive)
    (htc : K ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    {h₁ h₂ : H} (hmem : h₂ - h₁ ∈ cameronMartinSubmodule K) :
    HasLaw (fun x : H ↦ Real.log (((hilbertGaussian h₂ K).rnDeriv (hilbertGaussian h₁ K) x).toReal))
      (gaussianReal (-(cameronMartinNorm K (h₂ - h₁) ^ 2 / 2))
        ⟨cameronMartinNorm K (h₂ - h₁) ^ 2, sq_nonneg _⟩)
      (hilbertGaussian h₁ K) := by
  obtain ⟨L, hL_meas, hL_left, hshift⟩ := hilbertGaussian_eq_withDensity_shift hpos htc hmem
  have hrn : (hilbertGaussian h₂ K).rnDeriv (hilbertGaussian h₁ K) =ᵐ[hilbertGaussian h₁ K]
      fun x ↦ ENNReal.ofReal (Real.exp (L x)) := by
    rw [hshift]
    exact Measure.rnDeriv_withDensity (hilbertGaussian h₁ K)
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hL_meas))
  refine hL_left.congr (hrn.mono fun x hx ↦ ?_)
  dsimp only
  rw [hx, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

/-- **Right Cameron–Martin log Radon–Nikodym law**: under `P₂ = hilbertGaussian h₂ K`, the log
Radon–Nikodym derivative
`x ↦ Real.log (((hilbertGaussian h₂ K).rnDeriv (hilbertGaussian h₁ K) x).toReal)`
has law `gaussianReal (‖h₂ - h₁‖_K ^ 2 / 2) ⟨‖h₂ - h₁‖_K ^ 2, _⟩`. -/
theorem hasLaw_log_rnDeriv_hilbertGaussian_right {K : H →L[ℝ] H} (hpos : K.IsPositive)
    (htc : K ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    {h₁ h₂ : H} (hmem : h₂ - h₁ ∈ cameronMartinSubmodule K) :
    HasLaw (fun x : H ↦ Real.log (((hilbertGaussian h₂ K).rnDeriv (hilbertGaussian h₁ K) x).toReal))
      (gaussianReal (cameronMartinNorm K (h₂ - h₁) ^ 2 / 2)
        ⟨cameronMartinNorm K (h₂ - h₁) ^ 2, sq_nonneg _⟩)
      (hilbertGaussian h₂ K) := by
  have hmem_sym : h₁ - h₂ ∈ cameronMartinSubmodule K := by
    rw [← neg_sub h₂ h₁]; exact Submodule.neg_mem _ hmem
  have hnorm_sym : cameronMartinNorm K (h₁ - h₂) = cameronMartinNorm K (h₂ - h₁) := by
    rw [← neg_sub h₂ h₁, cameronMartinNorm_neg hmem]
  have hleft := hasLaw_log_rnDeriv_hilbertGaussian_left hpos htc hmem_sym
  rw [hnorm_sym] at hleft
  have hneg := gaussianReal_neg hleft
  have hinv := Measure.inv_rnDeriv (absolutelyContinuous_hilbertGaussian hpos htc hmem)
  have hpos_rn : ∀ᵐ x ∂(hilbertGaussian h₂ K),
      0 < (hilbertGaussian h₁ K).rnDeriv (hilbertGaussian h₂ K) x :=
    (absolutelyContinuous_hilbertGaussian hpos htc hmem).ae_le
      (Measure.rnDeriv_pos (absolutelyContinuous_hilbertGaussian hpos htc hmem_sym))
  have htop_rn := Measure.rnDeriv_ne_top (hilbertGaussian h₁ K) (hilbertGaussian h₂ K)
  have hcongr :
      (fun x : H ↦ Real.log
          (((hilbertGaussian h₂ K).rnDeriv (hilbertGaussian h₁ K) x).toReal))
        =ᵐ[hilbertGaussian h₂ K]
        fun x : H ↦
          -(Real.log (((hilbertGaussian h₁ K).rnDeriv (hilbertGaussian h₂ K) x).toReal)) := by
    filter_upwards [hinv, hpos_rn, htop_rn] with x hx hpos_x htop_x
    have hx_eq : (hilbertGaussian h₁ K).rnDeriv (hilbertGaussian h₂ K) x =
        ((hilbertGaussian h₂ K).rnDeriv (hilbertGaussian h₁ K) x)⁻¹ := hx.symm
    rw [hx_eq, ENNReal.toReal_inv, Real.log_inv, neg_neg]
  simpa [neg_neg] using hneg.congr hcongr

private lemma gaussianReal_real_Ioi (m : ℝ) {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    (gaussianReal m (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)).real (Set.Ioi c) =
      1 - cdf (gaussianReal 0 1) ((c - m) / σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hmap : gaussianReal m v = (gaussianReal 0 1).map (fun x ↦ σ * x + m) := by
    have hmul : (gaussianReal 0 (1 : ℝ≥0)).map (σ * ·) = gaussianReal 0 v := by
      rw [gaussianReal_map_const_mul σ, mul_zero, mul_one]; rfl
    have hadd : (gaussianReal 0 v).map (· + m) = gaussianReal m v := by
      rw [gaussianReal_map_add_const m, zero_add]
    rw [← hadd, ← hmul, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  have hpre : (fun x : ℝ ↦ σ * x + m) ⁻¹' Set.Ioi c = Set.Ioi ((c - m) / σ) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioi, div_lt_iff₀' hσ]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hmap, map_measureReal_apply (by fun_prop) measurableSet_Ioi, hpre,
    Measure.measureReal_Ioi_eq_one_sub_cdf]

private theorem tradeOff_eq_gaussianTradeOff_of_log_rnDeriv {α : Type*} [MeasurableSpace α]
    {P₀ P₁ : Measure α} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {L : α → ℝ} (hL_meas : Measurable L) {Δ t : ℝ} (hΔ : 0 ≤ Δ)
    (hL0 : HasLaw L (gaussianReal (-(Δ ^ 2 / 2)) (⟨Δ ^ 2, sq_nonneg Δ⟩ : ℝ≥0)) P₀)
    (hL1 : HasLaw L (gaussianReal (Δ ^ 2 / 2) (⟨Δ ^ 2, sq_nonneg Δ⟩ : ℝ≥0)) P₁)
    (hwith : P₁ = P₀.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (L x))))
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    tradeOff P₀ P₁ t = gaussianTradeOff Δ t := by
  have hupper : tradeOff P₀ P₁ t ≤ gaussianTradeOff Δ t := by
    have hmap := tradeOff_le_tradeOff_map P₀ P₁ hL_meas t
    rcases eq_or_lt_of_le hΔ with rfl | hΔ_pos
    · have h0_eq : (⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩ : ℝ≥0) = (0 : ℝ≥0) := by ext; simp
      have h0_g : gaussianReal (-(0 ^ 2 / 2)) (⟨0 ^ 2, sq_nonneg 0⟩ : ℝ≥0) = Measure.dirac 0 := by
        rw [show -(0 ^ 2 / 2 : ℝ) = 0 by norm_num, h0_eq, gaussianReal_zero_var]
      have h0_g' : gaussianReal (0 ^ 2 / 2) (⟨0 ^ 2, sq_nonneg 0⟩ : ℝ≥0) = Measure.dirac 0 := by
        rw [show (0 ^ 2 / 2 : ℝ) = 0 by norm_num, h0_eq, gaussianReal_zero_var]
      have hm0 : P₀.map L = Measure.dirac 0 := hL0.map_eq.trans h0_g
      have hm1 : P₁.map L = Measure.dirac 0 := hL1.map_eq.trans h0_g'
      rw [hm0, hm1, tradeOff_self (Measure.dirac 0) ht] at hmap
      rwa [gaussianTradeOff_zero ht]
    · rw [hL0.map_eq, hL1.map_eq] at hmap
      have hgauss := tradeOff_gaussianReal_eq_gaussianTradeOff (μ₁ := -(Δ ^ 2 / 2))
        (μ₂ := Δ ^ 2 / 2) hΔ_pos ht
      have hdiv : |-(Δ ^ 2 / 2) - Δ ^ 2 / 2| / Δ = Δ := by
        rw [show -(Δ ^ 2 / 2) - Δ ^ 2 / 2 = -(Δ ^ 2) by ring, abs_neg,
          abs_of_nonneg (sq_nonneg Δ), sq, mul_div_cancel_right₀ _ hΔ_pos.ne']
      rw [hdiv] at hgauss
      exact hmap.trans_eq hgauss
  refine le_antisymm hupper ?_
  rcases eq_or_lt_of_le hΔ with rfl | hΔ_pos
  · have hL_ae0 : L =ᵐ[P₀] 0 := by
      have h0_eq : (⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩ : ℝ≥0) = (0 : ℝ≥0) := by ext; simp
      have h0_g : gaussianReal (-(0 ^ 2 / 2)) (⟨0 ^ 2, sq_nonneg 0⟩ : ℝ≥0) = Measure.dirac 0 := by
        rw [show -(0 ^ 2 / 2 : ℝ) = 0 by norm_num, h0_eq, gaussianReal_zero_var]
      have hL0' : HasLaw L (Measure.dirac 0) P₀ := ⟨hL0.aemeasurable, hL0.map_eq.trans h0_g⟩
      exact hL0'.ae_eq_of_dirac
    have hP1_eq : P₁ = P₀ := by
      rw [hwith, withDensity_congr_ae (hL_ae0.mono fun x hx ↦
        show ENNReal.ofReal (Real.exp (L x)) = (1 : α → ℝ≥0∞) x by
          change L x = 0 at hx; simp [hx]),
        withDensity_one]
    rw [hP1_eq, tradeOff_self P₀ ht, gaussianTradeOff_zero ht]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [gaussianTradeOff_zero_level]
    have hP1_ac : P₁ ≪ P₀ := by rw [hwith]; exact withDensity_absolutelyContinuous _ _
    have hne : ((fun φ ↦ 1 - testPower φ P₁) ''
        {φ | IsRandomizedTest φ ∧ testPower φ P₀ ≤ 0}).Nonempty :=
      ⟨1 - testPower (0 : α → ℝ) P₁, 0,
        ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, by simp [testPower_zero_left]⟩, rfl⟩
    refine le_csInf hne ?_
    rintro _ ⟨φ, ⟨hφ, hle⟩, rfl⟩
    have h0 : testPower φ P₀ = 0 := le_antisymm hle (hφ.testPower_nonneg P₀)
    have hφ_ae0 : φ =ᵐ[P₀] 0 := by
      rw [testPower_def] at h0
      exact (integral_eq_zero_iff_of_nonneg hφ.nonneg (hφ.integrable P₀)).1 h0
    have h1 : testPower φ P₁ = 0 := by
      rw [testPower_def]
      exact (integral_congr_ae (hP1_ac.ae_eq hφ_ae0)).trans (integral_zero (G := ℝ) (μ := P₁))
    linarith
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [gaussianTradeOff_one]; exact tradeOff_nonneg P₀ P₁ 1
  let c : ℝ := stdNormalQuantile (1 - t) * Δ - Δ ^ 2 / 2
  let k : ℝ := Real.exp c
  let ψ : α → ℝ := (L ⁻¹' Set.Ioi c).indicator (1 : α → ℝ)
  have hψ_meas_set : MeasurableSet (L ⁻¹' Set.Ioi c) := measurableSet_Ioi.preimage hL_meas
  have hψ_rand : IsRandomizedTest ψ := isRandomizedTest_indicator_one hψ_meas_set
  have hstd_q : cdf (gaussianReal 0 1) (stdNormalQuantile (1 - t)) = 1 - t := by
    have h0 := gaussianTradeOff_zero ht
    rw [gaussianTradeOff_def, ite_eq_right (not_le.mpr ht0),
      ite_eq_right (not_le.mpr ht1), sub_zero] at h0
    rw [stdNormalCDF_def] at h0
    exact h0
  have hψ_P0 : testPower ψ P₀ = t := by
    rw [testPower_indicator_one hψ_meas_set, ← map_measureReal_apply hL_meas measurableSet_Ioi,
      hL0.map_eq, gaussianReal_real_Ioi (-(Δ ^ 2 / 2)) hΔ_pos c,
      show (c - -(Δ ^ 2 / 2)) / Δ = stdNormalQuantile (1 - t) by field_simp [hΔ_pos.ne']; ring,
      hstd_q]
    ring
  have hψ_P1 : 1 - testPower ψ P₁ = gaussianTradeOff Δ t := by
    rw [testPower_indicator_one hψ_meas_set, ← map_measureReal_apply hL_meas measurableSet_Ioi,
      hL1.map_eq, gaussianReal_real_Ioi (Δ ^ 2 / 2) hΔ_pos c,
      show (c - Δ ^ 2 / 2) / Δ = stdNormalQuantile (1 - t) - Δ by field_simp [hΔ_pos.ne']; ring,
      gaussianTradeOff_def, ite_eq_right (not_le.mpr ht0), ite_eq_right (not_le.mpr ht1),
      stdNormalCDF_def]
    ring
  have hexp_int : Integrable (fun x ↦ Real.exp (L x)) P₀ :=
    hL0.integrable_comp (f := Real.exp) (by
      simpa using integrable_exp_mul_gaussianReal (μ := -(Δ ^ 2 / 2))
        (v := (⟨Δ ^ 2, sq_nonneg Δ⟩ : ℝ≥0)) 1)
  have hne : ((fun φ ↦ 1 - testPower φ P₁) ''
      {φ | IsRandomizedTest φ ∧ testPower φ P₀ ≤ t}).Nonempty :=
    ⟨1 - testPower ψ P₁, ψ, ⟨hψ_rand, hψ_P0.le⟩, rfl⟩
  refine le_csInf hne ?_
  rintro _ ⟨φ, ⟨hφ, hφ_le⟩, rfl⟩
  have hpt : ∀ x, 0 ≤ (ψ x - φ x) * (Real.exp (L x) - k) := fun x ↦ by
    dsimp only [ψ, k]
    by_cases hx : c < L x
    · have hmem : x ∈ L ⁻¹' Set.Ioi c := hx
      rw [Set.indicator_of_mem hmem, Pi.one_apply]
      exact mul_nonneg (sub_nonneg.mpr (hφ.le_one x)) (sub_nonneg.mpr (Real.exp_le_exp.mpr hx.le))
    · have hnot : x ∉ L ⁻¹' Set.Ioi c := hx
      rw [Set.indicator_of_notMem hnot]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hφ.nonneg x))
        (sub_nonpos.mpr (Real.exp_le_exp.mpr (not_lt.mp hx)))
  have hbdd_int {θ : α → ℝ} (hθ : IsRandomizedTest θ) :
      Integrable (fun x ↦ θ x * Real.exp (L x)) P₀ :=
    hexp_int.bdd_mul hθ.measurable.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hθ.nonneg x], hθ.le_one x⟩)
  have hint_with {θ : α → ℝ} : ∫ x, θ x * Real.exp (L x) ∂P₀ = testPower θ P₁ := by
    have hint := integral_withDensity_eq_integral_toReal_smul
      (μ := P₀) (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hL_meas))
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) θ
    rw [testPower_def, hwith]
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans hint.symm
    change θ x * Real.exp (L x) = (ENNReal.ofReal (Real.exp (L x))).toReal • θ x
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
  have hint_nn : 0 ≤ (testPower ψ P₁ - testPower φ P₁) - k * (testPower ψ P₀ - testPower φ P₀) := by
    have h0 : 0 ≤ ∫ x, ((ψ x * Real.exp (L x) - φ x * Real.exp (L x)) -
        (k * ψ x - k * φ x)) ∂P₀ := by
      refine integral_nonneg fun x ↦ ?_
      calc (ψ x * Real.exp (L x) - φ x * Real.exp (L x)) - (k * ψ x - k * φ x)
          = (ψ x - φ x) * (Real.exp (L x) - k) := by ring
        _ ≥ 0 := hpt x
    have hi1 : Integrable (fun x ↦ ψ x * Real.exp (L x) - φ x * Real.exp (L x)) P₀ :=
      (hbdd_int hψ_rand).sub (hbdd_int hφ)
    have hi2 : Integrable (fun x ↦ k * ψ x - k * φ x) P₀ :=
      ((hψ_rand.integrable P₀).const_mul k).sub ((hφ.integrable P₀).const_mul k)
    have h0' : 0 ≤ (∫ x, (ψ x * Real.exp (L x) - φ x * Real.exp (L x)) ∂P₀) -
        (∫ x, (k * ψ x - k * φ x) ∂P₀) := by
      rw [← integral_sub hi1 hi2]; exact h0
    rw [integral_sub (hbdd_int hψ_rand) (hbdd_int hφ),
      integral_sub ((hψ_rand.integrable P₀).const_mul k) ((hφ.integrable P₀).const_mul k),
      integral_const_mul, integral_const_mul, ← mul_sub, hint_with, hint_with,
      ← testPower_def, ← testPower_def] at h0'
    exact h0'
  have hk_pos : 0 < k := Real.exp_pos c
  have hle_power : testPower φ P₁ ≤ testPower ψ P₁ := by nlinarith [hψ_P0, hφ_le]
  linarith [hψ_P1]

/-- **Exact Cameron–Martin trade-off theorem for Hilbert-space Gaussian measures**: whenever
`K` is positive and trace-class and `h₂ - h₁ ∈ cameronMartinSubmodule K`, for every `α ∈ [0, 1]`,
`tradeOff (hilbertGaussian h₁ K) (hilbertGaussian h₂ K) α =
  gaussianTradeOff (cameronMartinNorm K (h₂ - h₁)) α`. -/
theorem tradeOff_hilbertGaussian_eq_gaussianTradeOff {K : H →L[ℝ] H} (hpos : K.IsPositive)
    (htc : K ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    {h₁ h₂ : H} (hmem : h₂ - h₁ ∈ cameronMartinSubmodule K) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    tradeOff (hilbertGaussian h₁ K) (hilbertGaussian h₂ K) α =
      gaussianTradeOff (cameronMartinNorm K (h₂ - h₁)) α := by
  obtain ⟨L, hL_meas, hL_left, hwith⟩ := hilbertGaussian_eq_withDensity_shift hpos htc hmem
  have hrn : (hilbertGaussian h₂ K).rnDeriv (hilbertGaussian h₁ K) =ᵐ[hilbertGaussian h₁ K]
      fun x ↦ ENNReal.ofReal (Real.exp (L x)) := by
    conv_lhs => rw [hwith]
    exact Measure.rnDeriv_withDensity (hilbertGaussian h₁ K)
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hL_meas))
  have hae_P2 :
      L =ᵐ[hilbertGaussian h₂ K] fun x : H ↦
        Real.log (((hilbertGaussian h₂ K).rnDeriv (hilbertGaussian h₁ K) x).toReal) := by
    filter_upwards [(absolutelyContinuous_hilbertGaussian hpos htc hmem).ae_le hrn] with x hx
    rw [hx, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  exact tradeOff_eq_gaussianTradeOff_of_log_rnDeriv hL_meas
    (cameronMartinNorm_nonneg K (h₂ - h₁)) hL_left
    ((hasLaw_log_rnDeriv_hilbertGaussian_right hpos htc hmem).congr hae_P2) hwith hα

/-- **Exact Gaussian Differential Privacy (`IsGaussianDP`) for Hilbert-space Gaussian location
mechanisms**: if `K` is positive and trace-class and `f : D → H` has Cameron–Martin sensitivity
`cameronMartinNorm K (f d' - f d) ≤ μ` (with `f d' - f d ∈ cameronMartinSubmodule K`) on all
adjacent pairs `Adj d d'`, then `d ↦ hilbertGaussian (f d) K` is `μ`-GDP. -/
theorem isGaussianDP_hilbertGaussianLocation {D : Type*} (Adj : D → D → Prop)
    {μ : ℝ} {K : H →L[ℝ] H} (hpos : K.IsPositive)
    (htc : K ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    {f : D → H}
    (hsens : ∀ ⦃d d'⦄, Adj d d' →
      f d' - f d ∈ cameronMartinSubmodule K ∧ cameronMartinNorm K (f d' - f d) ≤ μ) :
    IsGaussianDP Adj μ (fun d ↦ hilbertGaussian (f d) K) := by
  intro d d' hadj α hα
  obtain ⟨hmem, hnorm⟩ := hsens hadj
  rw [tradeOff_hilbertGaussian_eq_gaussianTradeOff hpos htc hmem hα]
  exact gaussianTradeOff_le_iff_le.mpr hnorm α hα

end CameronMartinShift

end ProbabilityTheory

end
