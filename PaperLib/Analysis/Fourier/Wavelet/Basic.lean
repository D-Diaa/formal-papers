/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum

/-!
# Orthonormal Wavelet Bases on `ℝ`

Foundational theory of orthonormal wavelet bases on $L^2(\mathbb{R})$, rapid decay, $r$-smooth
orthonormal wavelet bases, wavelet coefficients and series, uniform lattice sum decay, vanishing
moments, sparse wavelet series regularity, and pointwise reconstruction of bounded Hölder functions.

## Main definitions and results

* `PaperLib.MeasureTheory.waveletPhi`, `PaperLib.MeasureTheory.waveletAtom`,
  `PaperLib.MeasureTheory.waveletPsi`, `PaperLib.MeasureTheory.waveletFamilyLp`,
  `PaperLib.MeasureTheory.IsOrthonormalWaveletBasis`,
  `PaperLib.MeasureTheory.IsOrthonormalWaveletBasis.hilbertBasis`,
  `PaperLib.MeasureTheory.not_isOrthonormalWaveletBasis_zero`.
* `PaperLib.MeasureTheory.IsRapidDecay`, `PaperLib.MeasureTheory.IsSmoothWaveletBasis`,
  `PaperLib.MeasureTheory.isRapidDecay_exp_neg_sq`,
  `PaperLib.MeasureTheory.not_isRapidDecay_const_one`.
* `PaperLib.MeasureTheory.waveletPhiCoeff`, `PaperLib.MeasureTheory.waveletCoeff`,
  `PaperLib.MeasureTheory.waveletSeries`.
* `PaperLib.MeasureTheory.exists_uniform_tsum_lattice_decay`,
  `PaperLib.MeasureTheory.integral_pow_mul_psi_eq_zero`,
  `PaperLib.MeasureTheory.holderWith_waveletSeries_of_sparse`,
  `PaperLib.MeasureTheory.waveletSeries_eq_of_holderWith`.

* `\label{def:wavelet-orthonormal-basis}`: `waveletPhi`, `waveletAtom`, `waveletPsi`,
  `waveletFamilyLp`, `IsOrthonormalWaveletBasis`, `not_isOrthonormalWaveletBasis_zero`.
* `\label{def:wavelet-smooth-rapid-decay}`, `\label{ex:wavelet-rapid-decay-witness}`:
  `IsRapidDecay`, `IsSmoothWaveletBasis`, `isRapidDecay_exp_neg_sq`, `not_isRapidDecay_const_one`.
* `\label{def:wavelet-coeff-series}`: `waveletPhiCoeff`, `waveletCoeff`, `waveletSeries`.
* `\label{lem:wavelet-uniform-lattice-decay}`: `exists_uniform_tsum_lattice_decay`.
* `\label{thm:wavelet-vanishing-moments}`: `integral_pow_mul_psi_eq_zero`.
* `\label{thm:wavelet-sparse-regularity}`: `holderWith_waveletSeries_of_sparse`.
* `\label{thm:wavelet-holder-reconstruction}`: `waveletSeries_eq_of_holderWith`.
-/

public section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace BigOperators ContDiff

namespace PaperLib.MeasureTheory

noncomputable section

/-! ### 1. Wavelet Atoms and Orthonormal Wavelet Bases -/

/-- The integer translate $\varphi(x - k)$ of $\varphi : \mathbb{R} \to \mathbb{R}$. -/
@[expose] def waveletPhi (φ : ℝ → ℝ) (k : ℤ) (x : ℝ) : ℝ := φ (x - k)
theorem waveletPhi_def (φ : ℝ → ℝ) (k : ℤ) : waveletPhi φ k = fun x ↦ φ (x - k) := rfl
@[simp, grind =] theorem waveletPhi_apply (φ : ℝ → ℝ) (k : ℤ) (x : ℝ) :
    waveletPhi φ k x = φ (x - k) := rfl
@[fun_prop] theorem continuous_waveletPhi {φ : ℝ → ℝ} (hφ : Continuous φ) (k : ℤ) :
    Continuous (waveletPhi φ k) := hφ.comp (continuous_id.sub continuous_const)
@[fun_prop] theorem measurable_waveletPhi {φ : ℝ → ℝ} (hφ : Measurable φ) (k : ℤ) :
    Measurable (waveletPhi φ k) := hφ.comp (measurable_id.sub measurable_const)

private lemma measurableEmbedding_sub_const (c : ℝ) : MeasurableEmbedding (fun x : ℝ ↦ x - c) :=
  (Homeomorph.subRight c).measurableEmbedding

/-- Exact `Lᵖ` seminorm invariance under integer translation. -/
theorem eLpNorm_waveletPhi (φ : ℝ → ℝ) (p : ℝ≥0∞) (k : ℤ) :
    eLpNorm (waveletPhi φ k) p volume = eLpNorm φ p volume := by
  change eLpNorm (φ ∘ fun x : ℝ ↦ x - (k : ℝ)) p volume = _
  rw [← (measurableEmbedding_sub_const (k : ℝ)).eLpNorm_map_measure,
    (measurePreserving_sub_right (volume : Measure ℝ) (k : ℝ)).map_eq]

/-- Integer translation preserves `Lᵖ` membership on `ℝ`. -/
theorem memLp_waveletPhi_iff {φ : ℝ → ℝ} {p : ℝ≥0∞} {k : ℤ} :
    MemLp (waveletPhi φ k) p volume ↔ MemLp φ p volume := by
  rw [memLp_iff, memLp_iff, eLpNorm_waveletPhi]

/-- The unnormalized dyadic wavelet atom $\psi_{j, k}(x) = \psi(2^j x - k)$. -/
@[expose] def waveletAtom (ψ : ℝ → ℝ) (j : ℕ) (k : ℤ) (x : ℝ) : ℝ := ψ ((2 : ℝ) ^ j * x - k)
theorem waveletAtom_def (ψ : ℝ → ℝ) (j : ℕ) (k : ℤ) :
    waveletAtom ψ j k = fun x ↦ ψ ((2 : ℝ) ^ j * x - k) := rfl
@[simp, grind =] theorem waveletAtom_apply (ψ : ℝ → ℝ) (j : ℕ) (k : ℤ) (x : ℝ) :
    waveletAtom ψ j k x = ψ ((2 : ℝ) ^ j * x - k) := rfl
@[fun_prop] theorem continuous_waveletAtom {ψ : ℝ → ℝ} (hψ : Continuous ψ) (j : ℕ) (k : ℤ) :
    Continuous (waveletAtom ψ j k) :=
  hψ.comp ((continuous_const.mul continuous_id).sub continuous_const)
@[fun_prop] theorem measurable_waveletAtom {ψ : ℝ → ℝ} (hψ : Measurable ψ) (j : ℕ) (k : ℤ) :
    Measurable (waveletAtom ψ j k) :=
  hψ.comp ((measurable_const.mul measurable_id).sub measurable_const)

/-- The $L^2$-normalized dyadic wavelet $2^{j/2} \psi(2^j x - k)$. -/
@[expose] def waveletPsi (ψ : ℝ → ℝ) (j : ℕ) (k : ℤ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ ((j : ℝ) / 2) * ψ ((2 : ℝ) ^ j * x - k)
theorem waveletPsi_def (ψ : ℝ → ℝ) (j : ℕ) (k : ℤ) :
    waveletPsi ψ j k = fun x ↦ (2 : ℝ) ^ ((j : ℝ) / 2) * ψ ((2 : ℝ) ^ j * x - k) := rfl
@[simp, grind =] theorem waveletPsi_apply (ψ : ℝ → ℝ) (j : ℕ) (k : ℤ) (x : ℝ) :
    waveletPsi ψ j k x = (2 : ℝ) ^ ((j : ℝ) / 2) * ψ ((2 : ℝ) ^ j * x - k) := rfl
theorem waveletPsi_eq_mul_waveletAtom (ψ : ℝ → ℝ) (j : ℕ) (k : ℤ) (x : ℝ) :
    waveletPsi ψ j k x = (2 : ℝ) ^ ((j : ℝ) / 2) * waveletAtom ψ j k x := rfl
@[fun_prop] theorem continuous_waveletPsi {ψ : ℝ → ℝ} (hψ : Continuous ψ) (j : ℕ) (k : ℤ) :
    Continuous (waveletPsi ψ j k) := continuous_const.mul (continuous_waveletAtom hψ j k)
@[fun_prop] theorem measurable_waveletPsi {ψ : ℝ → ℝ} (hψ : Measurable ψ) (j : ℕ) (k : ℤ) :
    Measurable (waveletPsi ψ j k) := measurable_const.mul (measurable_waveletAtom hψ j k)

private lemma map_volume_affine (a b : ℝ) (ha : a ≠ 0) :
    Measure.map (fun x : ℝ ↦ a * x - b) volume = ENNReal.ofReal |a⁻¹| • volume := by
  have hm1 : Measurable (fun y : ℝ ↦ y - b) := measurable_id.sub measurable_const
  calc Measure.map (fun x : ℝ ↦ a * x - b) volume
      = Measure.map (fun y : ℝ ↦ y - b) (Measure.map (fun x : ℝ ↦ a * x) volume) :=
        (Measure.map_map hm1 (measurable_const_mul a)).symm
    _ = ENNReal.ofReal |a⁻¹| • Measure.map (fun y : ℝ ↦ y - b) volume := by
        rw [Real.map_volume_mul_left ha, Measure.map_smul]; exact hm1.aemeasurable
    _ = ENNReal.ofReal |a⁻¹| • volume := by rw [(measurePreserving_sub_right volume b).map_eq]

/-- Exact `L²` seminorm invariance for `waveletPsi ψ j k`. -/
theorem eLpNorm_waveletPsi (ψ : ℝ → ℝ) (j : ℕ) (k : ℤ) :
    eLpNorm (waveletPsi ψ j k) 2 volume = eLpNorm ψ 2 volume := by
  let a : ℝ := (2 : ℝ) ^ j; have ha_pos : 0 < a := pow_pos zero_lt_two j
  have hemb : MeasurableEmbedding (fun x : ℝ ↦ a * x - k) :=
    (measurableEmbedding_sub_const (k : ℝ)).comp
      (Homeomorph.mulLeft₀ a ha_pos.ne').measurableEmbedding
  have h_eLp_mul : eLpNorm (fun x : ℝ ↦ ψ (a * x - k)) 2 volume =
      ENNReal.ofReal (Real.sqrt |a⁻¹|) * eLpNorm ψ 2 volume := by
    change eLpNorm (ψ ∘ fun x : ℝ ↦ a * x - (k : ℝ)) 2 volume = _
    rw [← hemb.eLpNorm_map_measure, map_volume_affine a (k : ℝ) ha_pos.ne',
      eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr
        (abs_pos.mpr (inv_ne_zero ha_pos.ne'))).ne', smul_eq_mul, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)]
  change eLpNorm ((2 : ℝ) ^ ((j : ℝ) / 2) • fun x ↦ ψ (a * x - k)) 2 volume = _
  rw [eLpNorm_const_smul, h_eLp_mul, ← mul_assoc, Real.eNorm_eq_ofReal_abs,
    abs_of_pos (Real.rpow_pos_of_pos zero_lt_two _), ← ENNReal.ofReal_mul (by positivity),
    show (2 : ℝ) ^ ((j : ℝ) / 2) * Real.sqrt |a⁻¹| = 1 by
      rw [abs_of_pos (inv_pos.mpr ha_pos), Real.sqrt_inv, Real.sqrt_eq_rpow]
      change (2 : ℝ) ^ ((j : ℝ) / 2) * (((2 : ℝ) ^ j) ^ ((1 : ℝ) / 2))⁻¹ = 1
      rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two,
        show (j : ℝ) * (1 / 2) = (j : ℝ) / 2 by ring,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos zero_lt_two _).ne'], ENNReal.ofReal_one, one_mul]

/-- The $L^2$-normalized wavelet `waveletPsi ψ j k` is in `L²(ℝ)` iff `ψ` is in `L²(ℝ)`. -/
theorem memLp_waveletPsi_iff {ψ : ℝ → ℝ} {j : ℕ} {k : ℤ} :
    MemLp (waveletPsi ψ j k) 2 volume ↔ MemLp ψ 2 volume := by
  rw [memLp_iff, memLp_iff, eLpNorm_waveletPsi]

/-- Combined wavelet family in `L²(ℝ)` indexed by `ℤ ⊕ (ℕ × ℤ)`. -/
@[expose] def waveletFamilyLp (φ ψ : ℝ → ℝ) (hφ : ∀ k : ℤ, MemLp (waveletPhi φ k) 2 volume)
    (hψ : ∀ j : ℕ, ∀ k : ℤ, MemLp (waveletPsi ψ j k) 2 volume) :
    ℤ ⊕ (ℕ × ℤ) → Lp ℝ 2 (volume : Measure ℝ) :=
  Sum.elim (fun k ↦ (hφ k).toLp (waveletPhi φ k))
    (fun jk ↦ (hψ jk.1 jk.2).toLp (waveletPsi ψ jk.1 jk.2))

@[simp, grind =] theorem waveletFamilyLp_inl (φ ψ : ℝ → ℝ)
    (hφ : ∀ k : ℤ, MemLp (waveletPhi φ k) 2 volume)
    (hψ : ∀ j : ℕ, ∀ k : ℤ, MemLp (waveletPsi ψ j k) 2 volume) (k : ℤ) :
    waveletFamilyLp φ ψ hφ hψ (Sum.inl k) = (hφ k).toLp (waveletPhi φ k) := rfl
@[simp, grind =] theorem waveletFamilyLp_inr (φ ψ : ℝ → ℝ)
    (hφ : ∀ k : ℤ, MemLp (waveletPhi φ k) 2 volume)
    (hψ : ∀ j : ℕ, ∀ k : ℤ, MemLp (waveletPsi ψ j k) 2 volume) (j : ℕ) (k : ℤ) :
    waveletFamilyLp φ ψ hφ hψ (Sum.inr (j, k)) = (hψ j k).toLp (waveletPsi ψ j k) := rfl

/-- Two real functions $\varphi, \psi : \mathbb{R} \to \mathbb{R}$ form an **orthonormal wavelet
basis** on $\mathbb{R}$ if every $\varphi(\cdot - k)$ and $2^{j/2}\psi(2^j \cdot - k)$ lies in
$L^2(\mathbb{R})$, and the combined family forms an orthonormal basis of $L^2(\mathbb{R})$. -/
structure IsOrthonormalWaveletBasis (φ ψ : ℝ → ℝ) : Prop where
  memLp_phi : ∀ k : ℤ, MemLp (waveletPhi φ k) 2 volume
  memLp_psi : ∀ j : ℕ, ∀ k : ℤ, MemLp (waveletPsi ψ j k) 2 volume
  orthonormal : Orthonormal ℝ (waveletFamilyLp φ ψ memLp_phi memLp_psi)
  dense_span :
    (Submodule.span ℝ (Set.range (waveletFamilyLp φ ψ memLp_phi memLp_psi))).topologicalClosure = ⊤
theorem isOrthonormalWaveletBasis_iff (φ ψ : ℝ → ℝ) :
    IsOrthonormalWaveletBasis φ ψ ↔ ∃ (hφ : ∀ k : ℤ, MemLp (waveletPhi φ k) 2 volume)
        (hψ : ∀ j : ℕ, ∀ k : ℤ, MemLp (waveletPsi ψ j k) 2 volume),
        Orthonormal ℝ (waveletFamilyLp φ ψ hφ hψ) ∧
        (Submodule.span ℝ (Set.range (waveletFamilyLp φ ψ hφ hψ))).topologicalClosure = ⊤ :=
  ⟨fun h ↦ ⟨h.memLp_phi, h.memLp_psi, h.orthonormal, h.dense_span⟩,
   fun ⟨hφ, hψ, ho, hd⟩ ↦ ⟨hφ, hψ, ho, hd⟩⟩
namespace IsOrthonormalWaveletBasis
/-- The `HilbertBasis` of `L²(ℝ)` associated to an orthonormal wavelet basis. -/
def hilbertBasis {φ ψ : ℝ → ℝ} (h : IsOrthonormalWaveletBasis φ ψ) :
    HilbertBasis (ℤ ⊕ (ℕ × ℤ)) ℝ (Lp ℝ 2 (volume : Measure ℝ)) :=
  HilbertBasis.mk h.orthonormal h.dense_span.ge
@[simp] theorem hilbertBasis_inl {φ ψ : ℝ → ℝ} (h : IsOrthonormalWaveletBasis φ ψ) (k : ℤ) :
    h.hilbertBasis (Sum.inl k) = (h.memLp_phi k).toLp (waveletPhi φ k) := by simp [hilbertBasis]
@[simp] theorem hilbertBasis_inr {φ ψ : ℝ → ℝ} (h : IsOrthonormalWaveletBasis φ ψ) (j : ℕ) (k : ℤ) :
    h.hilbertBasis (Sum.inr (j, k)) = (h.memLp_psi j k).toLp (waveletPsi ψ j k) := by
  simp [hilbertBasis]
theorem memLp_phi_zero {φ ψ : ℝ → ℝ} (h : IsOrthonormalWaveletBasis φ ψ) : MemLp φ 2 volume :=
  memLp_waveletPhi_iff.mp (h.memLp_phi 0)
theorem memLp_psi_zero {φ ψ : ℝ → ℝ} (h : IsOrthonormalWaveletBasis φ ψ) : MemLp ψ 2 volume :=
  memLp_waveletPsi_iff.mp (h.memLp_psi 0 0)
theorem norm_phi_eq_one {φ ψ : ℝ → ℝ} (h : IsOrthonormalWaveletBasis φ ψ) (k : ℤ) :
    ‖(h.memLp_phi k).toLp (waveletPhi φ k)‖ = 1 := h.orthonormal.1 (Sum.inl k)
theorem norm_psi_eq_one {φ ψ : ℝ → ℝ} (h : IsOrthonormalWaveletBasis φ ψ) (j : ℕ) (k : ℤ) :
    ‖(h.memLp_psi j k).toLp (waveletPsi ψ j k)‖ = 1 := h.orthonormal.1 (Sum.inr (j, k))
theorem inner_phi_phi {φ ψ : ℝ → ℝ} (h : IsOrthonormalWaveletBasis φ ψ) (k₁ k₂ : ℤ) :
    ⟪(h.memLp_phi k₁).toLp (waveletPhi φ k₁), (h.memLp_phi k₂).toLp (waveletPhi φ k₂)⟫_ℝ =
      if k₁ = k₂ then 1 else 0 := by
  classical simpa using orthonormal_iff_ite.mp h.orthonormal (Sum.inl k₁) (Sum.inl k₂)
theorem inner_psi_psi {φ ψ : ℝ → ℝ} (h : IsOrthonormalWaveletBasis φ ψ) (j₁ j₂ : ℕ) (k₁ k₂ : ℤ) :
    ⟪(h.memLp_psi j₁ k₁).toLp (waveletPsi ψ j₁ k₁),
      (h.memLp_psi j₂ k₂).toLp (waveletPsi ψ j₂ k₂)⟫_ℝ = if (j₁, k₁) = (j₂, k₂) then 1 else 0 := by
  classical simpa using orthonormal_iff_ite.mp h.orthonormal (Sum.inr (j₁, k₁)) (Sum.inr (j₂, k₂))
theorem inner_phi_psi {φ ψ : ℝ → ℝ} (h : IsOrthonormalWaveletBasis φ ψ)
    (k₁ : ℤ) (j₂ : ℕ) (k₂ : ℤ) :
    ⟪(h.memLp_phi k₁).toLp (waveletPhi φ k₁),
      (h.memLp_psi j₂ k₂).toLp (waveletPsi ψ j₂ k₂)⟫_ℝ = 0 := by
  classical simpa using orthonormal_iff_ite.mp h.orthonormal (Sum.inl k₁) (Sum.inr (j₂, k₂))
/-- Orthogonality of distinct unnormalized wavelet atoms $\psi(2^{j_1} x - k_1)$ and
$\psi(2^{j_2} x - k_2)$. -/
theorem integral_psi_mul_psi_eq_zero {φ ψ : ℝ → ℝ} (h : IsOrthonormalWaveletBasis φ ψ)
    {j₁ j₂ : ℕ} {k₁ k₂ : ℤ} (hjk : (j₁, k₁) ≠ (j₂, k₂)) :
    ∫ x : ℝ, ψ ((2 : ℝ) ^ j₁ * x - k₁) * ψ ((2 : ℝ) ^ j₂ * x - k₂) = 0 := by
  have hinner := h.inner_psi_psi j₁ j₂ k₁ k₂; rw [ite_eq_right hjk, L2.inner_def] at hinner
  have hscale : (2 : ℝ) ^ ((j₁ : ℝ) / 2) * (2 : ℝ) ^ ((j₂ : ℝ) / 2) *
      ∫ x : ℝ, ψ ((2 : ℝ) ^ j₁ * x - k₁) * ψ ((2 : ℝ) ^ j₂ * x - k₂) = 0 := by
    rw [← integral_const_mul]; refine (integral_congr_ae ?_).trans hinner
    filter_upwards [(h.memLp_psi j₁ k₁).coeFn_toLp, (h.memLp_psi j₂ k₂).coeFn_toLp]
      with x hx1 hx2
    rw [RCLike.inner_apply, conj_trivial, hx1, hx2, waveletPsi_apply, waveletPsi_apply]; ring
  exact (mul_eq_zero.mp hscale).resolve_left (by positivity)
/-- The mother wavelet `ψ` of any orthonormal wavelet basis is not identically zero. -/
theorem exists_psi_ne_zero {φ ψ : ℝ → ℝ} (h : IsOrthonormalWaveletBasis φ ψ) :
    ∃ x₀ : ℝ, ψ x₀ ≠ 0 := by
  by_contra hzero; push Not at hzero
  have hLp : (h.memLp_psi 0 0).toLp (waveletPsi ψ 0 0) = 0 := by
    rw [Lp.ext_iff]
    filter_upwards [(h.memLp_psi 0 0).coeFn_toLp, Lp.coeFn_zero ℝ 2 volume] with x hx1 hx2
    simp only [waveletPsi_apply, Nat.cast_zero, zero_div, Real.rpow_zero, pow_zero, one_mul,
      Int.cast_zero, sub_zero, hzero x] at hx1; rw [hx1, hx2, Pi.zero_apply]
  have hnorm := h.norm_psi_eq_one 0 0; rw [hLp, norm_zero] at hnorm; norm_num at hnorm
end IsOrthonormalWaveletBasis

/-- Negative witness: `(0, 0)` does not form an orthonormal wavelet basis. -/
theorem not_isOrthonormalWaveletBasis_zero : ¬ IsOrthonormalWaveletBasis 0 0 :=
  fun h ↦ let ⟨_x₀, hx₀⟩ := h.exists_psi_ne_zero; hx₀ rfl

/-! ### 2. Rapid Decay and Smooth Orthonormal Wavelet Bases -/

/-- A function $f : \mathbb{R} \to \mathbb{R}$ has **$C^r$ rapid decay** if $f \in C^r(\mathbb{R})$
and $(1 + |x|)^N \|D^m f(x)\|$ is uniformly bounded for all $m \le r$ and $N \in \mathbb{N}$. -/
@[expose] def IsRapidDecay (f : ℝ → ℝ) (r : ℕ) : Prop :=
  ContDiff ℝ r f ∧ ∀ m ≤ r, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : ℝ, (1 + |x|) ^ N * ‖iteratedFDeriv ℝ m f x‖ ≤ C
theorem isRapidDecay_def (f : ℝ → ℝ) (r : ℕ) :
    IsRapidDecay f r = (ContDiff ℝ r f ∧ ∀ m ≤ r, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, (1 + |x|) ^ N * ‖iteratedFDeriv ℝ m f x‖ ≤ C) := rfl
@[grind =] theorem isRapidDecay_iff (f : ℝ → ℝ) (r : ℕ) :
    IsRapidDecay f r ↔ ContDiff ℝ r f ∧ ∀ m ≤ r, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, (1 + |x|) ^ N * ‖iteratedFDeriv ℝ m f x‖ ≤ C := Iff.rfl

namespace IsRapidDecay
variable {f : ℝ → ℝ} {r s : ℕ}
theorem contDiff (hf : IsRapidDecay f r) : ContDiff ℝ r f := hf.1
theorem continuous (hf : IsRapidDecay f r) : Continuous f :=
  (hf.1.of_le (by exact_mod_cast Nat.zero_le r : (0 : ℕ∞ω) ≤ r)).continuous
theorem of_le (hf : IsRapidDecay f r) (hs : s ≤ r) : IsRapidDecay f s :=
  ⟨hf.1.of_le (by exact_mod_cast hs), fun m hm ↦ hf.2 m (hm.trans hs)⟩
theorem decay (hf : IsRapidDecay f r) {m : ℕ} (hm : m ≤ r) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, (1 + |x|) ^ N * |iteratedDeriv m f x| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := hf.2 m hm N; exact ⟨C, hC0, fun x ↦ by
    simpa only [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hC x⟩
theorem decay_zero (hf : IsRapidDecay f r) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, (1 + |x|) ^ N * |f x| ≤ C := by
  simpa only [iteratedDeriv_zero] using hf.decay (Nat.zero_le r) N
theorem bdd (hf : IsRapidDecay f r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |f x| ≤ C := by
  simpa only [pow_zero, one_mul] using hf.decay_zero 0
theorem deriv (hf : IsRapidDecay f r) (hr : 1 ≤ r) : IsRapidDecay (_root_.deriv f) (r - 1) := by
  have hcd : ContDiff ℝ (((r - 1 : ℕ) + 1 : ℕ)) f := by rw [Nat.sub_add_cancel hr]; exact hf.1
  refine ⟨hcd.deriv', fun m hm N ↦ ?_⟩; obtain ⟨C, hC0, hC⟩ := hf.2 (m + 1) (by omega) N
  exact ⟨C, hC0, fun x ↦ by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← iteratedDeriv_succ',
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hC x⟩
theorem integrable_one_add_abs_rpow_mul (hf : IsRapidDecay f r) (s : ℝ) :
    Integrable (fun x : ℝ ↦ (1 + |x|) ^ s * |f x|) volume := by
  let N : ℕ := ⌈s⌉₊ + 2; obtain ⟨C, _, hC⟩ := hf.decay_zero N
  refine (integrable_inv_one_add_sq.const_mul C).mono' ((((continuous_const.add
    continuous_abs).rpow_const (fun x ↦ Or.inl (by positivity :
      1 + |x| ≠ 0))).aestronglyMeasurable).mul hf.continuous.aestronglyMeasurable.norm)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h1 : 1 + x ^ 2 ≤ (1 + |x|) ^ 2 := by
    have : x ^ 2 = |x| ^ 2 := (sq_abs x).symm; nlinarith [abs_nonneg x]
  have hle_s : (1 + |x|) ^ s ≤ (1 + |x|) ^ (⌈s⌉₊ : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg x]) (Nat.le_ceil s)
  have hle_N : (1 + |x|) ^ s * (1 + |x|) ^ 2 ≤ (1 + |x|) ^ N := by
    rw [show (N : ℕ) = ⌈s⌉₊ + 2 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.rpow_natCast] using hle_s) (by positivity)
  calc ((1 + |x|) ^ s * |f x|) * (1 + x ^ 2) ≤ ((1 + |x|) ^ s * |f x|) * (1 + |x|) ^ 2 := by
        gcongr
    _ = ((1 + |x|) ^ s * (1 + |x|) ^ 2) * |f x| := by ring
    _ ≤ (1 + |x|) ^ N * |f x| := by gcongr
    _ ≤ C := hC x
theorem integrable (hf : IsRapidDecay f r) : Integrable f volume :=
  (hf.integrable_one_add_abs_rpow_mul 0).mono' hf.continuous.aestronglyMeasurable
    (.of_forall fun x ↦ by simp [Real.norm_eq_abs])
theorem integrable_pow_mul (hf : IsRapidDecay f r) (m : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ m * f x) volume :=
  (hf.integrable_one_add_abs_rpow_mul m).mono'
    ((continuous_pow m).mul hf.continuous).aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, Real.rpow_natCast]; gcongr; linarith [abs_nonneg x])
theorem integrable_abs_rpow_mul (hf : IsRapidDecay f r) (s : ℝ) (hs : 0 ≤ s) :
    Integrable (fun x : ℝ ↦ |x| ^ s * |f x|) volume :=
  (hf.integrable_one_add_abs_rpow_mul s).mono'
    ((continuous_abs.rpow_const fun x ↦ Or.inr hs).mul hf.continuous.abs).aestronglyMeasurable
    (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; gcongr; linarith [abs_nonneg x])
theorem memLp_two (hf : IsRapidDecay f r) : MemLp f 2 volume := by
  obtain ⟨B, -, hB⟩ := hf.bdd; rw [memLp_two_iff_integrable_sq hf.continuous.aestronglyMeasurable]
  exact (hf.integrable.abs.const_mul B).mono' (hf.continuous.pow 2).aestronglyMeasurable
    (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_pow, sq]; exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _))
end IsRapidDecay

/-- Positive witness: the Gaussian $x \mapsto e^{-x^2}$ satisfies `IsRapidDecay` for every `r`. -/
theorem isRapidDecay_exp_neg_sq (r : ℕ) : IsRapidDecay (fun x : ℝ ↦ Real.exp (-x ^ 2)) r := by
  refine ⟨(Real.contDiff_exp.comp (contDiff_id.pow 2).neg).of_le le_top, fun m _ N ↦ ?_⟩
  let G : SchwartzMap ℝ ℂ := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) one_pos
  have hG_eq : (fun x : ℝ ↦ Real.exp (-x ^ 2)) = (Complex.reCLM : ℂ → ℝ) ∘ G := funext fun x ↦ by
    simp only [Function.comp_apply, Complex.reCLM_apply, G, SchwartzMap.gaussian_apply,
      neg_one_mul, Real.norm_eq_abs, sq_abs, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  let S : ℝ := (Finset.Iic (N, m)).sup (fun n ↦ SchwartzMap.seminorm ℝ n.1 n.2) G
  refine ⟨2 ^ N * S, by positivity, fun x ↦ ?_⟩; rw [hG_eq]
  have h1 : ‖iteratedFDeriv ℝ m ((Complex.reCLM : ℂ → ℝ) ∘ G) x‖ ≤ ‖iteratedFDeriv ℝ m G x‖ :=
    (Complex.reCLM.norm_iteratedFDeriv_comp_left ((G.smooth ⊤).contDiffAt) (n := m) (x := x)
      (mod_cast le_top)).trans (mul_le_of_le_one_left (norm_nonneg _)
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
          simpa using Complex.abs_re_le_norm z))
  calc (1 + |x|) ^ N * ‖iteratedFDeriv ℝ m ((Complex.reCLM : ℂ → ℝ) ∘ G) x‖
      ≤ (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m G x‖ := by rw [Real.norm_eq_abs]; gcongr
    _ ≤ 2 ^ N * S := by
        simpa [S] using G.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, m)) le_rfl le_rfl x

/-- Negative witness: the constant function `1` does not satisfy `IsRapidDecay` of any order. -/
theorem not_isRapidDecay_const_one (r : ℕ) : ¬ IsRapidDecay (fun _ : ℝ ↦ (1 : ℝ)) r := by
  intro h; obtain ⟨C, _, hC⟩ := h.decay_zero 1
  have h0 := hC 0; simp only [abs_one, mul_one, abs_zero, add_zero, one_pow] at h0
  have h1 := hC (C + 1); rw [pow_one, abs_one, mul_one, abs_of_nonneg (by linarith)] at h1
  linarith

/-- A pair `(φ, ψ)` forms an **$r$-smooth orthonormal wavelet basis** on `ℝ` if it is an
orthonormal wavelet basis and both `φ` and `ψ` satisfy $C^r$ rapid decay (`IsRapidDecay · r`). -/
@[expose] def IsSmoothWaveletBasis (φ ψ : ℝ → ℝ) (r : ℕ) : Prop :=
  IsOrthonormalWaveletBasis φ ψ ∧ IsRapidDecay φ r ∧ IsRapidDecay ψ r
theorem isSmoothWaveletBasis_def (φ ψ : ℝ → ℝ) (r : ℕ) :
    IsSmoothWaveletBasis φ ψ r =
      (IsOrthonormalWaveletBasis φ ψ ∧ IsRapidDecay φ r ∧ IsRapidDecay ψ r) := rfl
@[grind =] theorem isSmoothWaveletBasis_iff (φ ψ : ℝ → ℝ) (r : ℕ) :
    IsSmoothWaveletBasis φ ψ r ↔
      IsOrthonormalWaveletBasis φ ψ ∧ IsRapidDecay φ r ∧ IsRapidDecay ψ r := Iff.rfl

namespace IsSmoothWaveletBasis
variable {φ ψ : ℝ → ℝ} {r s : ℕ}
theorem of_le (h : IsSmoothWaveletBasis φ ψ r) (hs : s ≤ r) : IsSmoothWaveletBasis φ ψ s :=
  ⟨h.1, h.2.1.of_le hs, h.2.2.of_le hs⟩
theorem isOrthonormalWaveletBasis (h : IsSmoothWaveletBasis φ ψ r) :
    IsOrthonormalWaveletBasis φ ψ := h.1
theorem isRapidDecay_phi (h : IsSmoothWaveletBasis φ ψ r) : IsRapidDecay φ r := h.2.1
theorem isRapidDecay_psi (h : IsSmoothWaveletBasis φ ψ r) : IsRapidDecay ψ r := h.2.2
end IsSmoothWaveletBasis

theorem not_isSmoothWaveletBasis_zero (r : ℕ) : ¬ IsSmoothWaveletBasis 0 0 r :=
  fun h ↦ not_isOrthonormalWaveletBasis_zero h.1

/-! ### 3. Wavelet Coefficients and Series -/

/-- Integer-shift scaling coefficient
$C_k(\varphi, f) = \int_{\mathbb{R}} f(x)\varphi(x - k)\,dx$. -/
@[expose] def waveletPhiCoeff (φ f : ℝ → ℝ) (k : ℤ) : ℝ := ∫ x : ℝ, f x * φ (x - k)
theorem waveletPhiCoeff_def (φ f : ℝ → ℝ) (k : ℤ) :
    waveletPhiCoeff φ f k = ∫ x : ℝ, f x * φ (x - k) := rfl
@[simp] theorem waveletPhiCoeff_zero_right (φ : ℝ → ℝ) (k : ℤ) : waveletPhiCoeff φ 0 k = 0 := by
  simp [waveletPhiCoeff]
@[simp] theorem waveletPhiCoeff_zero_left (f : ℝ → ℝ) (k : ℤ) : waveletPhiCoeff 0 f k = 0 := by
  simp [waveletPhiCoeff]

/-- Scaling coefficient expressed as an $L^2(\mathbb{R})$ inner product. -/
theorem waveletPhiCoeff_eq_inner {φ f : ℝ → ℝ} {k : ℤ} (hf : MemLp f 2 volume)
    (hφ : MemLp (waveletPhi φ k) 2 volume) :
    waveletPhiCoeff φ f k = ⟪hf.toLp f, hφ.toLp (waveletPhi φ k)⟫_ℝ := by
  rw [waveletPhiCoeff_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hφ.coeFn_toLp] with x hfx hφx
  rw [RCLike.inner_apply, conj_trivial, hfx, hφx, waveletPhi_apply, mul_comm]

/-- Unnormalized dyadic wavelet coefficient
$c_{j,k}(\psi, f) = 2^j \int_{\mathbb{R}} f(x)\psi(2^j x - k)\,dx$. -/
@[expose] def waveletCoeff (ψ f : ℝ → ℝ) (j : ℕ) (k : ℤ) : ℝ :=
  (2 : ℝ) ^ j * ∫ x : ℝ, f x * ψ ((2 : ℝ) ^ j * x - k)
theorem waveletCoeff_def (ψ f : ℝ → ℝ) (j : ℕ) (k : ℤ) :
    waveletCoeff ψ f j k = (2 : ℝ) ^ j * ∫ x : ℝ, f x * ψ ((2 : ℝ) ^ j * x - k) := rfl
@[simp] theorem waveletCoeff_zero_right (ψ : ℝ → ℝ) (j : ℕ) (k : ℤ) : waveletCoeff ψ 0 j k = 0 := by
  simp [waveletCoeff]
@[simp] theorem waveletCoeff_zero_left (f : ℝ → ℝ) (j : ℕ) (k : ℤ) : waveletCoeff 0 f j k = 0 := by
  simp [waveletCoeff]

/-- Wavelet coefficient expressed via the $L^2(\mathbb{R})$ inner product with `waveletPsi`. -/
theorem waveletCoeff_eq_inner {ψ f : ℝ → ℝ} {j : ℕ} {k : ℤ}
    (hf : MemLp f 2 volume) (hψ : MemLp (waveletPsi ψ j k) 2 volume) :
    waveletCoeff ψ f j k =
      (2 : ℝ) ^ ((j : ℝ) / 2) * ⟪hf.toLp f, hψ.toLp (waveletPsi ψ j k)⟫_ℝ := by
  rw [waveletCoeff_def, L2.inner_def, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hψ.coeFn_toLp] with x hfx hψx
  rw [RCLike.inner_apply, conj_trivial, hfx, hψx, waveletPsi_apply]
  have h2j : (2 : ℝ) ^ ((j : ℝ) / 2) * (2 : ℝ) ^ ((j : ℝ) / 2) = (2 : ℝ) ^ j := by
    rw [← Real.rpow_add zero_lt_two, add_halves, Real.rpow_natCast]
  calc
    (2 : ℝ) ^ j * (f x * ψ ((2 : ℝ) ^ j * x - k))
        = ((2 : ℝ) ^ ((j : ℝ) / 2) * (2 : ℝ) ^ ((j : ℝ) / 2)) *
            (f x * ψ ((2 : ℝ) ^ j * x - k)) := by rw [h2j]
    _ = (2 : ℝ) ^ ((j : ℝ) / 2) * ((2 : ℝ) ^ ((j : ℝ) / 2) * ψ ((2 : ℝ) ^ j * x - k) * f x) := by
          ring

/-- Change-of-variables formula `waveletCoeff ψ f j k = ∫ u, f (2^{-j}(u + k)) * ψ u`. -/
theorem waveletCoeff_eq_integral_shift (ψ f : ℝ → ℝ) (j : ℕ) (k : ℤ) :
    waveletCoeff ψ f j k = ∫ u : ℝ, f ((2 : ℝ) ^ (-(j : ℤ)) * (u + k)) * ψ u := by
  let a : ℝ := (2 : ℝ) ^ j; have ha_pos : 0 < a := pow_pos zero_lt_two j; rw [waveletCoeff_def]
  have hsub : ∫ x : ℝ, f x * ψ (a * x - k) = |a⁻¹| • ∫ y : ℝ, f (a⁻¹ * y) * ψ (y - k) := by
    rw [show (fun x : ℝ ↦ f x * ψ (a * x - k)) =
      fun x : ℝ ↦ f (a⁻¹ * (a * x)) * ψ ((a * x) - k) from funext fun x ↦ by
        rw [inv_mul_cancel_left₀ ha_pos.ne']]
    exact Measure.integral_comp_mul_left (fun y : ℝ ↦ f (a⁻¹ * y) * ψ (y - k)) a
  rw [hsub, (by simpa only [add_sub_cancel_right] using (integral_add_right_eq_self (μ := volume)
      (fun y : ℝ ↦ f (a⁻¹ * y) * ψ (y - k)) (k : ℝ)).symm :
      ∫ y : ℝ, f (a⁻¹ * y) * ψ (y - k) = ∫ u : ℝ, f (a⁻¹ * (u + k)) * ψ u),
    smul_eq_mul, abs_of_pos (inv_pos.mpr ha_pos), ← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul]
  exact integral_congr_ae (.of_forall fun u ↦ by rw [zpow_neg, zpow_natCast])

/-- Wavelet series $W(\varphi, \psi; C, c)(x) = \sum_{k \in \mathbb{Z}} C_k \varphi(x - k) +
\sum_{j \in \mathbb{N}} \sum_{k \in \mathbb{Z}} c_{j,k} \psi(2^j x - k)$. -/
@[expose] def waveletSeries (φ ψ : ℝ → ℝ) (C : ℤ → ℝ) (c : ℕ → ℤ → ℝ) (x : ℝ) : ℝ :=
  (∑' k : ℤ, C k * φ (x - k)) + ∑' j : ℕ, ∑' k : ℤ, c j k * ψ ((2 : ℝ) ^ j * x - k)
theorem waveletSeries_def (φ ψ : ℝ → ℝ) (C : ℤ → ℝ) (c : ℕ → ℤ → ℝ) (x : ℝ) :
    waveletSeries φ ψ C c x =
      (∑' k : ℤ, C k * φ (x - k)) + ∑' j : ℕ, ∑' k : ℤ, c j k * ψ ((2 : ℝ) ^ j * x - k) := rfl
@[simp] theorem waveletSeries_zero_coeff (φ ψ : ℝ → ℝ) (x : ℝ) :
    waveletSeries φ ψ 0 0 x = 0 := by simp [waveletSeries]

/-! ### 4. Uniform Lattice Sum Decay -/

private lemma summable_max_one_abs_int_inv_sq :
    Summable (fun m : ℤ ↦ ((max (1 : ℝ) |(m : ℝ)|) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ ↦ ((max (1 : ℝ) (n : ℝ)) ^ 2)⁻¹) := by
    rw [← summable_nat_add_iff 1]; exact ((summable_nat_add_iff 1).mpr (by
      simpa only [one_div] using Real.summable_one_div_nat_pow.mpr one_lt_two)).congr fun n ↦ by
        rw [max_eq_right (by exact_mod_cast Nat.succ_pos n)]
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat.congr fun n ↦ by rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (n : ℕ))],
    hnat.congr fun n ↦ by
      rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (n : ℕ))]⟩

/-- **Uniform lattice sum decay**: if `g : ℝ → ℝ` has rapid decay of order `0`, then for every
`p : ℕ`, the lattice sums $\sum_{k \in \mathbb{Z}} (1 + |2^j x - k|)^p |g(2^j x - k)|$
converge and are uniformly bounded over all scales `j : ℕ` and positions `x : ℝ`. -/
theorem exists_uniform_tsum_lattice_decay {g : ℝ → ℝ}
    (hg : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, (1 + |x|) ^ N * |g x| ≤ C) (p : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (j : ℕ) (x : ℝ),
      Summable (fun k : ℤ ↦ (1 + |(2 : ℝ) ^ j * x - k|) ^ p * |g ((2 : ℝ) ^ j * x - k)|) ∧
      (∑' k : ℤ, (1 + |(2 : ℝ) ^ j * x - k|) ^ p * |g ((2 : ℝ) ^ j * x - k)|) ≤ M := by
  obtain ⟨C, hC0, hC⟩ := hg (p + 2); let S : ℝ := ∑' m : ℤ, ((max (1 : ℝ) |(m : ℝ)|) ^ 2)⁻¹
  have hS_sum := summable_max_one_abs_int_inv_sq
  refine ⟨C * S, mul_nonneg hC0 (tsum_nonneg fun _ ↦ by positivity), fun j x ↦ ?_⟩
  let t : ℝ := (2 : ℝ) ^ j * x; let n : ℤ := ⌊t⌋
  have hmaj : ∀ m : ℤ, (1 + |t - ((n + m : ℤ) : ℝ)|) ^ p * |g (t - ((n + m : ℤ) : ℝ))| ≤
      C * ((max (1 : ℝ) |(m : ℝ)|) ^ 2)⁻¹ := fun m ↦ by
    let y : ℝ := t - ((n + m : ℤ) : ℝ)
    have hmax_le : max (1 : ℝ) |(m : ℝ)| ≤ 1 + |y| := max_le (by linarith [abs_nonneg y]) (by
      have hm_eq : (m : ℝ) = (t - n) - y := by simp only [y]; push_cast; ring
      have htn_abs : |t - n| ≤ 1 :=
        abs_le.mpr ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
      exact (by rw [hm_eq]; exact abs_sub _ _ : |(m : ℝ)| ≤ |t - n| + |y|).trans (by linarith))
    have hbound_y : (1 + |y|) ^ p * |g y| ≤ C * ((1 + |y|) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact (by rw [pow_add]; ring : ((1 + |y|) ^ p * |g y|) * (1 + |y|) ^ 2 =
        (1 + |y|) ^ (p + 2) * |g y|).trans_le (hC y)
    exact hbound_y.trans (mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity)
      (by positivity)).mpr (pow_le_pow_left₀ (by positivity) hmax_le 2)) hC0)
  have hshift_sum := (hS_sum.mul_left C).of_nonneg_of_le (fun _ ↦ by positivity) hmaj
  refine ⟨(Equiv.addLeft n).summable_iff.mp hshift_sum, ?_⟩
  rw [← (Equiv.addLeft n).tsum_eq (fun k : ℤ ↦ (1 + |t - k|) ^ p * |g (t - k)|)]
  exact (hshift_sum.tsum_le_tsum hmaj (hS_sum.mul_left C)).trans_eq tsum_mul_left

/-! ### 5. Vanishing Moments of Smooth Orthonormal Wavelets -/

private lemma exists_iteratedDeriv_ne_zero_of_isRapidDecay {φ ψ : ℝ → ℝ} {r m : ℕ}
    (h : IsSmoothWaveletBasis φ ψ r) (hm : m ≤ r) : ∃ x₀ : ℝ, iteratedDeriv m ψ x₀ ≠ 0 := by
  by_contra hall; push Not at hall
  have hdown : ∀ d ≤ m, ∀ x : ℝ, iteratedDeriv (m - d) ψ x = 0 := fun d ↦ by
    induction d with
    | zero => intro _ x; simpa using hall x
    | succ d ih =>
      intro hd x; have hsucc : m - d = (m - (d + 1)) + 1 := by omega
      have hdiff := h.isRapidDecay_psi.contDiff.differentiable_iteratedDeriv (m - (d + 1))
        (by exact_mod_cast (by omega : m - (d + 1) < r))
      have hconst : ∀ y : ℝ, iteratedDeriv (m - (d + 1)) ψ y =
          iteratedDeriv (m - (d + 1)) ψ 0 := fun y ↦
        is_const_of_deriv_eq_zero hdiff (fun z ↦ by
          rw [← iteratedDeriv_succ, ← hsucc]; exact ih (Nat.le_of_succ_le hd) z) y 0
      obtain ⟨C, _, hC⟩ := h.isRapidDecay_psi.decay (by omega : m - (d + 1) ≤ r) 1
      have hc0 : iteratedDeriv (m - (d + 1)) ψ 0 = 0 := by
        by_contra hne; have hpos : 0 < |iteratedDeriv (m - (d + 1)) ψ 0| := abs_pos.mpr hne
        let R : ℝ := C / |iteratedDeriv (m - (d + 1)) ψ 0| + 1
        have hbd := hC R; rw [hconst R, pow_one, abs_of_nonneg (by positivity)] at hbd
        have hmul : C + |iteratedDeriv (m - (d + 1)) ψ 0| =
            R * |iteratedDeriv (m - (d + 1)) ψ 0| := by
          dsimp only [R]; rw [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul]
        linarith
      rw [hconst x, hc0]
  obtain ⟨x₀, hx₀⟩ := h.isOrthonormalWaveletBasis.exists_psi_ne_zero
  have h0 := hdown m le_rfl x₀; rw [Nat.sub_self, iteratedDeriv_zero] at h0; exact hx₀ h0

private lemma taylor_integral_remainder_shift {g : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hg : ContDiff ℝ m g) (x₀ h : ℝ) :
    g (x₀ + h) - ∑ i ∈ Finset.range m, (h ^ i / (i.factorial : ℝ)) * iteratedDeriv i g x₀ =
      (h ^ m / ((m - 1).factorial : ℝ)) *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) * iteratedDeriv m g (x₀ + t * h) := by
  rcases eq_or_ne h 0 with rfl | hh
  · have hsum : ∑ i ∈ Finset.range m,
        ((0 : ℝ) ^ i / (i.factorial : ℝ)) * iteratedDeriv i g x₀ = g x₀ := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi; simp [zero_pow hi]
      · intro h0mem; exact absurd (Finset.mem_range.mpr hm) h0mem
    rw [add_zero, hsum, sub_self, zero_pow (Nat.ne_of_gt hm), zero_div, zero_mul]
  let n : ℕ := m - 1; have hm_eq : m = n + 1 := (Nat.sub_add_cancel hm).symm
  have hu : UniqueDiffOn ℝ (uIcc x₀ (x₀ + h)) := uniqueDiffOn_uIcc (fun heq ↦ hh (by linarith))
  have hrem := taylor_integral_remainder ((hm_eq ▸ hg).contDiffOn :
    ContDiffOn ℝ (n + 1 : ℕ) g (uIcc x₀ (x₀ + h)))
  have hpoly : taylorWithinEval g n (uIcc x₀ (x₀ + h)) x₀ (x₀ + h) =
      ∑ i ∈ Finset.range m, (h ^ i / (i.factorial : ℝ)) * iteratedDeriv i g x₀ := by
    rw [taylor_within_apply, hm_eq]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedDerivWithin_eq_iteratedDeriv hu
      ((hg.of_le (by exact_mod_cast (by omega : i ≤ m))).contDiffAt) left_mem_uIcc,
      smul_eq_mul, add_sub_cancel_left, mul_comm (i.factorial : ℝ)⁻¹, ← div_eq_mul_inv]
  have hint_eq : ∫ t in x₀..(x₀ + h), (((x₀ + h - t) ^ n / (n.factorial : ℝ)) •
        iteratedDerivWithin (n + 1) g (uIcc x₀ (x₀ + h)) t) =
      (h ^ m / (n.factorial : ℝ)) *
        ∫ s in (0 : ℝ)..1, (1 - s) ^ n * iteratedDeriv m g (x₀ + s * h) := by
    have hcongr : ∫ t in x₀..(x₀ + h), (((x₀ + h - t) ^ n / (n.factorial : ℝ)) •
          iteratedDerivWithin (n + 1) g (uIcc x₀ (x₀ + h)) t) =
        ∫ t in x₀..(x₀ + h), ((x₀ + h - t) ^ n / (n.factorial : ℝ)) * iteratedDeriv m g t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv hu (hm_eq ▸ hg).contDiffAt ht]
        congr 2; exact hm_eq.symm
    have hsub := intervalIntegral.smul_integral_comp_mul_add
      (fun t ↦ ((x₀ + h - t) ^ n / (n.factorial : ℝ)) * iteratedDeriv m g t) h x₀ (a := 0) (b := 1)
    simp only [mul_zero, zero_add, mul_one, add_comm h x₀, smul_eq_mul] at hsub
    rw [hcongr, ← hsub, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hpow_m : h * h ^ n = h ^ m := by rw [hm_eq, pow_succ']
    rw [show x₀ + h - (h * s + x₀) = (1 - s) * h by ring, mul_pow,
      show h * s + x₀ = x₀ + s * h by ring]
    exact (by ring : h * (((1 - s) ^ n * h ^ n) / (n.factorial : ℝ) *
      iteratedDeriv m g (x₀ + s * h)) = (h * h ^ n / (n.factorial : ℝ)) *
      ((1 - s) ^ n * iteratedDeriv m g (x₀ + s * h))).trans (by rw [hpow_m])
  rw [hpoly] at hrem; exact hrem.trans hint_eq

private lemma tendsto_dyadic_inv_pow :
    Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ (-(j : ℤ))) atTop (𝓝 0) := by
  rw [show (fun j : ℕ ↦ (2 : ℝ) ^ (-(j : ℤ))) = fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ j from
    funext fun j ↦ by rw [zpow_neg, zpow_natCast, inv_pow]]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private lemma tendsto_dyadic_floor (x₀ : ℝ) :
    Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ (-(j : ℤ)) * (⌊(2 : ℝ) ^ j * x₀⌋ : ℤ)) atTop (𝓝 x₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) tendsto_dyadic_inv_pow
  have hdiff : (2 : ℝ) ^ (-(j : ℤ)) * ((⌊(2 : ℝ) ^ j * x₀⌋ : ℤ) : ℝ) - x₀ =
      (2 : ℝ) ^ (-(j : ℤ)) * (((⌊(2 : ℝ) ^ j * x₀⌋ : ℤ) : ℝ) - (2 : ℝ) ^ j * x₀) := by
    rw [mul_sub, ← mul_assoc, zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (pow_pos zero_lt_two j).ne', one_mul]
  have habs : |((⌊(2 : ℝ) ^ j * x₀⌋ : ℤ) : ℝ) - (2 : ℝ) ^ j * x₀| ≤ 1 := abs_le.mpr
    ⟨by linarith [Int.lt_floor_add_one ((2 : ℝ) ^ j * x₀)],
      by linarith [Int.floor_le ((2 : ℝ) ^ j * x₀)]⟩
  rw [Real.norm_eq_abs, hdiff, abs_mul, abs_of_nonneg (zpow_nonneg zero_le_two _)]
  exact mul_le_of_le_one_right (zpow_nonneg zero_le_two _) habs

private lemma integral_psi_dyadic_shift_eq_zero {φ ψ : ℝ → ℝ}
    (h : IsOrthonormalWaveletBasis φ ψ) (x₀ : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    ∫ y : ℝ, ψ ((2 : ℝ) ^ (-(j : ℤ)) * (⌊(2 : ℝ) ^ j * x₀⌋ : ℤ) +
      (2 : ℝ) ^ (-(j : ℤ)) * y) * ψ y = 0 := by
  let k : ℤ := ⌊(2 : ℝ) ^ j * x₀⌋; let a : ℝ := (2 : ℝ) ^ j
  have ha_pos : 0 < a := pow_pos zero_lt_two j
  have horth := h.integral_psi_mul_psi_eq_zero (j₁ := j) (k₁ := k) (j₂ := 0) (k₂ := 0)
    (by simp [Nat.ne_of_gt hj])
  simp_rw [show ∀ x : ℝ, ψ ((2 : ℝ) ^ j * x - k) * ψ ((2 : ℝ) ^ 0 * x - (0 : ℤ)) =
      ψ (a * x - k) * ψ (a⁻¹ * (a * x)) from fun x ↦ by
    change ψ (a * x - k) * ψ ((2 : ℝ) ^ 0 * x - (0 : ℤ)) = _
    simp only [pow_zero, one_mul, Int.cast_zero, sub_zero, inv_mul_cancel_left₀ ha_pos.ne']]
    at horth
  rw [Measure.integral_comp_mul_left (fun u ↦ ψ (u - k) * ψ (a⁻¹ * u)) a,
    (integral_add_right_eq_self (μ := volume) (fun u : ℝ ↦ ψ (u - k) * ψ (a⁻¹ * u)) (k : ℝ)).symm,
    smul_eq_mul, abs_of_pos (inv_pos.mpr ha_pos), show a⁻¹ = (2 : ℝ) ^ (-(j : ℤ)) by
      dsimp only [a]; rw [zpow_neg, zpow_natCast]] at horth
  refine (integral_congr_ae (.of_forall fun y ↦ ?_)).symm.trans
    ((mul_eq_zero.mp horth).resolve_left (zpow_ne_zero _ (by norm_num)))
  rw [add_sub_cancel_right, show (2 : ℝ) ^ (-(j : ℤ)) * (y + k) =
    (2 : ℝ) ^ (-(j : ℤ)) * (k : ℝ) + (2 : ℝ) ^ (-(j : ℤ)) * y by ring, mul_comm]

private lemma abs_taylor_kernel_le {ψ : ℝ → ℝ} {m : ℕ} (hcdm : ContDiff ℝ m ψ)
    {Bm : ℝ} (hBm : ∀ x : ℝ, |iteratedDeriv m ψ x| ≤ Bm) (c s : ℝ) :
    |∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) * iteratedDeriv m ψ (c + t * s)| ≤ Bm := by
  have hcont : Continuous (fun t : ℝ ↦ (1 - t) ^ (m - 1) * iteratedDeriv m ψ (c + t * s)) :=
    ((continuous_const.sub continuous_id).pow (m - 1)).mul
      ((hcdm.continuous_iteratedDeriv m le_rfl).comp
        (continuous_const.add (continuous_id.mul continuous_const)))
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  calc ∫ t in (0 : ℝ)..1, |(1 - t) ^ (m - 1) * iteratedDeriv m ψ (c + t * s)|
      ≤ ∫ _ in (0 : ℝ)..1, Bm := intervalIntegral.integral_mono_on zero_le_one
          (hcont.abs.intervalIntegrable 0 1) intervalIntegrable_const fun t ht ↦ by
          rw [abs_mul, abs_pow, abs_of_nonneg (sub_nonneg.mpr ht.2)]
          exact (mul_le_mul (pow_le_one₀ (sub_nonneg.mpr ht.2) (by linarith [ht.1])) (hBm _)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul Bm)
    _ = Bm := by simp

/-- **Vanishing moments from smoothness and orthonormality**: for any $r$-smooth orthonormal
wavelet basis $(\varphi, \psi)$ and any $m \le r$, $\int_{\mathbb{R}} x^m \psi(x)\,dx = 0$. -/
theorem integral_pow_mul_psi_eq_zero {φ ψ : ℝ → ℝ} {r : ℕ}
    (h : IsSmoothWaveletBasis φ ψ r) {m : ℕ} (hm : m ≤ r) :
    ∫ x : ℝ, x ^ m * ψ x = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · obtain ⟨x₀, hx₀⟩ := h.isOrthonormalWaveletBasis.exists_psi_ne_zero
      obtain ⟨C₀, _, hC₀⟩ := h.isRapidDecay_psi.bdd
      let xj : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (-(j : ℤ)) * (⌊(2 : ℝ) ^ j * x₀⌋ : ℤ)
      have hdom : Tendsto (fun j : ℕ ↦ ∫ y : ℝ, ψ (xj j + (2 : ℝ) ^ (-(j : ℤ)) * y) * ψ y)
          atTop (𝓝 (∫ y : ℝ, ψ x₀ * ψ y)) := tendsto_integral_of_dominated_convergence
        (fun y ↦ C₀ * |ψ y|) (fun j ↦ ((h.isRapidDecay_psi.continuous.comp
          (continuous_const.add (continuous_const.mul continuous_id))).mul
          h.isRapidDecay_psi.continuous).aestronglyMeasurable)
        (h.isRapidDecay_psi.integrable.abs.const_mul C₀) (fun j ↦ .of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hC₀ _) (abs_nonneg _))
        (.of_forall fun y ↦ ((h.isRapidDecay_psi.continuous.tendsto x₀).comp
          (by simpa only [zero_mul, add_zero] using
            (tendsto_dyadic_floor x₀).add (tendsto_dyadic_inv_pow.mul_const y))).mul_const _)
      have heq0 := tendsto_nhds_unique hdom (tendsto_const_nhds.congr' (eventually_atTop.mpr
        ⟨1, fun j hj ↦ (integral_psi_dyadic_shift_eq_zero h.1 x₀ hj).symm⟩))
      rw [integral_const_mul] at heq0; simpa using (mul_eq_zero.mp heq0).resolve_left hx₀
    · obtain ⟨x₀, hx₀⟩ := exists_iteratedDeriv_ne_zero_of_isRapidDecay h hm
      obtain ⟨Bm, _, hBm⟩ := h.isRapidDecay_psi.decay hm 0; simp only [pow_zero, one_mul] at hBm
      let xj : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (-(j : ℤ)) * (⌊(2 : ℝ) ^ j * x₀⌋ : ℤ)
      let K : ℕ → ℝ → ℝ := fun j y ↦
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) *
          iteratedDeriv m ψ (xj j + t * ((2 : ℝ) ^ (-(j : ℤ)) * y))
      have hcdm : ContDiff ℝ m ψ := h.isRapidDecay_psi.contDiff.of_le (by exact_mod_cast hm)
      have hK_cont : ∀ j : ℕ, Continuous (K j) := fun j ↦
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (((continuous_const.sub continuous_snd).pow (m - 1)).mul
            ((hcdm.continuous_iteratedDeriv m le_rfl).comp (continuous_const.add
              (continuous_snd.mul (continuous_const.mul continuous_fst))))) 0 1
      have hK_zero : ∀ j : ℕ, 1 ≤ j → ∫ y : ℝ, y ^ m * ψ y * K j y = 0 := fun j hj ↦ by
        have h_taylor_eq : ∀ y : ℝ, ψ (xj j + (2 : ℝ) ^ (-(j : ℤ)) * y) * ψ y =
            (∑ i ∈ Finset.range m, (((2 : ℝ) ^ (-(j : ℤ))) ^ i / (i.factorial : ℝ) *
              iteratedDeriv i ψ (xj j)) * (y ^ i * ψ y)) +
            (((2 : ℝ) ^ (-(j : ℤ))) ^ m / ((m - 1).factorial : ℝ)) * (y ^ m * ψ y * K j y) :=
          fun y ↦ by
            rw [eq_add_of_sub_eq (taylor_integral_remainder_shift hm_pos hcdm (xj j)
              ((2 : ℝ) ^ (-(j : ℤ)) * y)), add_comm, add_mul, Finset.sum_mul]; congr 1
            · exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow]; ring
            · rw [mul_pow]; dsimp only [K]; ring
        have h_sum_zero : ∫ y : ℝ, ∑ i ∈ Finset.range m, (((2 : ℝ) ^ (-(j : ℤ))) ^ i /
            (i.factorial : ℝ) * iteratedDeriv i ψ (xj j)) * (y ^ i * ψ y) = 0 := by
          rw [integral_finsetSum _ fun i _ ↦ (h.isRapidDecay_psi.integrable_pow_mul i).const_mul _]
          exact Finset.sum_eq_zero fun i hi ↦ by rw [integral_const_mul,
            ih i (Finset.mem_range.mp hi) ((Finset.mem_range.mp hi).le.trans hm), mul_zero]
        have h_int_main : Integrable (fun y : ℝ ↦ y ^ m * ψ y * K j y) volume :=
          ((h.isRapidDecay_psi.integrable_pow_mul m).abs.const_mul Bm).mono'
            (((continuous_pow m).mul h.isRapidDecay_psi.continuous).mul
              (hK_cont j)).aestronglyMeasurable (.of_forall fun y ↦ by
              rw [Real.norm_eq_abs, abs_mul, mul_comm Bm]; exact mul_le_mul_of_nonneg_left
                (abs_taylor_kernel_le hcdm hBm (xj j) ((2 : ℝ) ^ (-(j : ℤ)) * y)) (abs_nonneg _))
        have h_split : (0 : ℝ) = (((2 : ℝ) ^ (-(j : ℤ))) ^ m / ((m - 1).factorial : ℝ)) *
            ∫ y : ℝ, y ^ m * ψ y * K j y := by
          calc (0 : ℝ) = ∫ y : ℝ, ψ (xj j + (2 : ℝ) ^ (-(j : ℤ)) * y) * ψ y :=
                (integral_psi_dyadic_shift_eq_zero h.1 x₀ hj).symm
            _ = (∫ y : ℝ, ∑ i ∈ Finset.range m, (((2 : ℝ) ^ (-(j : ℤ))) ^ i /
                  (i.factorial : ℝ) * iteratedDeriv i ψ (xj j)) * (y ^ i * ψ y)) +
                (((2 : ℝ) ^ (-(j : ℤ))) ^ m / ((m - 1).factorial : ℝ)) *
                  ∫ y : ℝ, y ^ m * ψ y * K j y := by
                rw [← integral_const_mul, ← integral_add (integrable_finsetSum _ fun i _ ↦
                  (h.isRapidDecay_psi.integrable_pow_mul i).const_mul _) (h_int_main.const_mul _)]
                exact integral_congr_ae (.of_forall h_taylor_eq)
            _ = (((2 : ℝ) ^ (-(j : ℤ))) ^ m / ((m - 1).factorial : ℝ)) *
                  ∫ y : ℝ, y ^ m * ψ y * K j y := by rw [h_sum_zero, zero_add]
        exact (mul_eq_zero.mp h_split.symm).resolve_left (by positivity)
      have hK_tend : ∀ y : ℝ,
          Tendsto (fun j : ℕ ↦ K j y) atTop (𝓝 (iteratedDeriv m ψ x₀ / m)) := fun y ↦ by
        have h_val : ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) * iteratedDeriv m ψ x₀ =
            iteratedDeriv m ψ x₀ / m := by
          rw [intervalIntegral.integral_mul_const,
            intervalIntegral.integral_comp_sub_left (fun t ↦ t ^ (m - 1)) 1, sub_zero, sub_self,
            integral_pow, Nat.sub_add_cancel hm_pos, zero_pow hm_pos.ne', sub_zero, one_pow,
            ← Nat.cast_add_one, Nat.sub_add_cancel hm_pos, mul_comm, mul_one_div]
        rw [← h_val]
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Bm)
          (.of_forall fun j ↦ (((continuous_const.sub continuous_id).pow (m - 1)).mul
            ((hcdm.continuous_iteratedDeriv m le_rfl).comp (continuous_const.add
              (continuous_id.mul continuous_const)))).aestronglyMeasurable)
          (.of_forall fun j ↦ .of_forall fun t ht ↦ by
            rw [Set.uIoc_of_le zero_le_one] at ht
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (sub_nonneg.mpr ht.2)]
            exact (mul_le_mul (pow_le_one₀ (sub_nonneg.mpr ht.2) (by linarith [ht.1]))
              (hBm _) (abs_nonneg _) zero_le_one).trans_eq (one_mul Bm))
          intervalIntegrable_const (.of_forall fun t _ ↦ tendsto_const_nhds.mul
            (((hcdm.continuous_iteratedDeriv m le_rfl).tendsto x₀).comp (by
              simpa only [zero_mul, mul_zero, add_zero] using
                (tendsto_dyadic_floor x₀).add ((tendsto_dyadic_inv_pow.mul_const y).const_mul t))))
      have hdom : Tendsto (fun j : ℕ ↦ ∫ y : ℝ, y ^ m * ψ y * K j y) atTop
          (𝓝 (∫ y : ℝ, y ^ m * ψ y * (iteratedDeriv m ψ x₀ / m))) :=
        tendsto_integral_of_dominated_convergence (fun y ↦ Bm * |y ^ m * ψ y|)
          (fun j ↦ (((continuous_pow m).mul h.isRapidDecay_psi.continuous).mul
            (hK_cont j)).aestronglyMeasurable)
          ((h.isRapidDecay_psi.integrable_pow_mul m).abs.const_mul Bm)
          (fun j ↦ .of_forall fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul, mul_comm Bm]
            exact mul_le_mul_of_nonneg_left
              (abs_taylor_kernel_le hcdm hBm (xj j) ((2 : ℝ) ^ (-(j : ℤ)) * y)) (abs_nonneg _))
          (.of_forall fun y ↦ tendsto_const_nhds.mul (hK_tend y))
      have heq0 := tendsto_nhds_unique hdom
        (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun j hj ↦ (hK_zero j hj).symm⟩))
      rw [integral_mul_const] at heq0
      exact (mul_eq_zero.mp heq0).resolve_right (div_ne_zero hx₀ (Nat.cast_ne_zero.mpr hm_pos.ne'))

/-! ### 6. Sparse Wavelet Series Regularity and Coefficient Extraction -/

private lemma abs_tsum_le {ι : Type*} {f : ι → ℝ} (hf : Summable fun i ↦ |f i|) :
    |∑' i, f i| ≤ ∑' i, |f i| := by
  have hf' : Summable fun i ↦ ‖f i‖ := by simpa only [Real.norm_eq_abs] using hf
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hf'
private lemma hasSum_two_rpow_neg {α : ℝ} (hα : 0 < α) :
    HasSum (fun j : ℕ ↦ (2 : ℝ) ^ (-α * (j : ℝ))) (1 - (2 : ℝ) ^ (-α))⁻¹ := by
  rw [show (fun j : ℕ ↦ (2 : ℝ) ^ (-α * (j : ℝ))) = fun j : ℕ ↦ ((2 : ℝ) ^ (-α)) ^ j from
    funext fun j ↦ by rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) j, ← Real.rpow_mul zero_le_two]]
  exact hasSum_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hα))
private lemma summable_two_rpow_neg {α : ℝ} (hα : 0 < α) :
    Summable (fun j : ℕ ↦ (2 : ℝ) ^ (-α * (j : ℝ))) := (hasSum_two_rpow_neg hα).summable
private lemma tsum_two_rpow_neg {α : ℝ} (hα : 0 < α) :
    ∑' j : ℕ, (2 : ℝ) ^ (-α * (j : ℝ)) = (1 - (2 : ℝ) ^ (-α))⁻¹ := (hasSum_two_rpow_neg hα).tsum_eq
private def sparseLevel (ψ : ℝ → ℝ) (c : ℕ → ℤ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ico (0 : ℤ) ((2 : ℤ) ^ j), c j k * ψ ((2 : ℝ) ^ j * x - k)
private lemma tsum_sparseLevel_eq {ψ : ℝ → ℝ} {c : ℕ → ℤ → ℝ}
    (hsupp : ∀ (j : ℕ) (k : ℤ), ¬ (0 ≤ k ∧ k < (2 : ℤ) ^ j) → c j k = 0) (j : ℕ) (x : ℝ) :
    ∑' k : ℤ, c j k * ψ ((2 : ℝ) ^ j * x - k) = sparseLevel ψ c j x :=
  tsum_eq_sum fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [hsupp j k hk, zero_mul]

private lemma abs_sparseLevel_le {ψ : ℝ → ℝ} {c : ℕ → ℤ → ℝ} {α M₀ : ℝ}
    (hc : ∀ j k, |c j k| ≤ (2 : ℝ) ^ (-α * (j : ℝ)))
    (hM₀ : ∀ (j : ℕ) (x : ℝ), Summable (fun k : ℤ ↦ |ψ ((2 : ℝ) ^ j * x - k)|) ∧
      (∑' k : ℤ, |ψ ((2 : ℝ) ^ j * x - k)|) ≤ M₀) (j : ℕ) (x : ℝ) :
    |sparseLevel ψ c j x| ≤ M₀ * (2 : ℝ) ^ (-α * (j : ℝ)) := by
  have hle : ∑ k ∈ Finset.Ico (0 : ℤ) ((2 : ℤ) ^ j), |ψ ((2 : ℝ) ^ j * x - k)| ≤ M₀ :=
    ((hM₀ j x).1.sum_le_tsum _ fun _ _ ↦ abs_nonneg _).trans (hM₀ j x).2
  calc |sparseLevel ψ c j x|
      ≤ ∑ k ∈ Finset.Ico (0 : ℤ) ((2 : ℤ) ^ j), |c j k * ψ ((2 : ℝ) ^ j * x - k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Ico (0 : ℤ) ((2 : ℤ) ^ j),
          (2 : ℝ) ^ (-α * (j : ℝ)) * |ψ ((2 : ℝ) ^ j * x - k)| := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hc j k) (abs_nonneg _)
    _ = (2 : ℝ) ^ (-α * (j : ℝ)) *
          ∑ k ∈ Finset.Ico (0 : ℤ) ((2 : ℤ) ^ j), |ψ ((2 : ℝ) ^ j * x - k)| := by
        rw [← Finset.mul_sum]
    _ ≤ M₀ * (2 : ℝ) ^ (-α * (j : ℝ)) := by
        rw [mul_comm M₀]; exact mul_le_mul_of_nonneg_left hle (by positivity)

private lemma abs_sparseLevel_sub_le {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {c : ℕ → ℤ → ℝ} {α M₁ : ℝ} (hc : ∀ j k, |c j k| ≤ (2 : ℝ) ^ (-α * (j : ℝ)))
    (hM₁ : ∀ (j : ℕ) (x : ℝ), Summable (fun k : ℤ ↦ |_root_.deriv ψ ((2 : ℝ) ^ j * x - k)|) ∧
      (∑' k : ℤ, |_root_.deriv ψ ((2 : ℝ) ^ j * x - k)|) ≤ M₁) (j : ℕ) (x y : ℝ) :
    |sparseLevel ψ c j x - sparseLevel ψ c j y| ≤ M₁ * (2 : ℝ) ^ ((1 - α) * (j : ℝ)) * |x - y| := by
  have hdiff : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
  let D : ℝ → ℝ := fun z ↦ ∑ k ∈ Finset.Ico (0 : ℤ) ((2 : ℤ) ^ j),
    c j k * ((2 : ℝ) ^ j * _root_.deriv ψ ((2 : ℝ) ^ j * z - k))
  have hderiv : ∀ z : ℝ, HasDerivAt (sparseLevel ψ c j) (D z) z := fun z ↦
    HasDerivAt.fun_sum fun k _ ↦
      ((hdiff.differentiableAt.hasDerivAt (x := (2 : ℝ) ^ j * z - k)).comp z (by
        simpa using ((hasDerivAt_id z).const_mul ((2 : ℝ) ^ j)).sub_const (k : ℝ))).const_mul
        (c j k) |>.congr_deriv (by ring)
  have hD_bd : ∀ z : ℝ, ‖D z‖ ≤ M₁ * (2 : ℝ) ^ ((1 - α) * (j : ℝ)) := fun z ↦ by
    have hle : ∑ k ∈ Finset.Ico (0 : ℤ) ((2 : ℤ) ^ j),
        |_root_.deriv ψ ((2 : ℝ) ^ j * z - k)| ≤ M₁ :=
      ((hM₁ j z).1.sum_le_tsum _ fun _ _ ↦ abs_nonneg _).trans (hM₁ j z).2
    have hpow_eq : (2 : ℝ) ^ (-α * (j : ℝ)) * (2 : ℝ) ^ j = (2 : ℝ) ^ ((1 - α) * (j : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_add zero_lt_two]; congr 1; ring
    rw [Real.norm_eq_abs]
    calc |D z| ≤ ∑ k ∈ Finset.Ico (0 : ℤ) ((2 : ℤ) ^ j),
            |c j k| * (2 : ℝ) ^ j * |_root_.deriv ψ ((2 : ℝ) ^ j * z - k)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg zero_le_two j : 0 ≤ (2 : ℝ) ^ j),
              mul_assoc])
      _ ≤ ∑ k ∈ Finset.Ico (0 : ℤ) ((2 : ℤ) ^ j), ((2 : ℝ) ^ (-α * (j : ℝ)) * (2 : ℝ) ^ j) *
            |_root_.deriv ψ ((2 : ℝ) ^ j * z - k)| :=
          Finset.sum_le_sum fun k _ ↦ by gcongr; exact hc j k
      _ = ((2 : ℝ) ^ (-α * (j : ℝ)) * (2 : ℝ) ^ j) *
            ∑ k ∈ Finset.Ico (0 : ℤ) ((2 : ℤ) ^ j), |_root_.deriv ψ ((2 : ℝ) ^ j * z - k)| := by
          rw [← Finset.mul_sum]
      _ ≤ M₁ * (2 : ℝ) ^ ((1 - α) * (j : ℝ)) := by
          rw [hpow_eq, mul_comm M₁]; exact mul_le_mul_of_nonneg_left hle (by positivity)
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (hderiv z).differentiableAt)
    (fun z _ ↦ by rw [(hderiv z).deriv]; exact hD_bd z) (mem_univ y) (mem_univ x)

private lemma sparse_waveletSeries_lp_hasSum {φ ψ : ℝ → ℝ} {r : ℕ}
    (h : IsSmoothWaveletBasis φ ψ r) {α : ℝ} (hα : 0 < α) {c : ℕ → ℤ → ℝ}
    (hsupp : ∀ (j : ℕ) (k : ℤ), ¬ (0 ≤ k ∧ k < (2 : ℤ) ^ j) → c j k = 0)
    (hc : ∀ (j : ℕ) (k : ℤ), |c j k| ≤ (2 : ℝ) ^ (-α * (j : ℝ))) :
    ∃ (v : ℕ → Lp ℝ 2 (volume : Measure ℝ)) (F : Lp ℝ 2 (volume : Measure ℝ)),
      HasSum v F ∧ (F : ℝ → ℝ) =ᵐ[volume] waveletSeries φ ψ 0 c ∧
      (∀ (j : ℕ) (k : ℤ), ⟪(h.1.memLp_phi k).toLp (waveletPhi φ k), v j⟫_ℝ = 0) ∧
      (∀ (j₀ j : ℕ) (k₀ : ℤ), ⟪(h.1.memLp_psi j₀ k₀).toLp (waveletPsi ψ j₀ k₀), v j⟫_ℝ =
          if j = j₀ then c j₀ k₀ * (2 : ℝ) ^ (-(j₀ : ℝ) / 2) else 0) := by
  let bψ : ℕ → ℤ → Lp ℝ 2 (volume : Measure ℝ) :=
    fun j k ↦ (h.1.memLp_psi j k).toLp (waveletPsi ψ j k)
  let u : ℕ → ℤ → Lp ℝ 2 (volume : Measure ℝ) :=
    fun j k ↦ (c j k * (2 : ℝ) ^ (-(j : ℝ) / 2)) • bψ j k
  let v : ℕ → Lp ℝ 2 (volume : Measure ℝ) :=
    fun j ↦ ∑ k ∈ Finset.Ico (0 : ℤ) ((2 : ℤ) ^ j), u j k
  have hv_norm : ∀ j : ℕ, ‖v j‖ ≤ (2 : ℝ) ^ (-α * (j : ℝ)) := fun j ↦ by
    have hsq : ‖v j‖ ^ 2 = ∑ k ∈ Finset.Ico (0 : ℤ) ((2 : ℤ) ^ j),
        (c j k * (2 : ℝ) ^ (-(j : ℝ) / 2)) ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real]
      simp_rw [v, inner_sum, sum_inner, u, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_eq_single k]
      · have h1 := h.1.inner_psi_psi j j k k
        simp only [ite_true] at h1; dsimp only [bψ]; rw [h1, mul_one, sq]
      · intro k' _ hk'; dsimp only [bψ]
        rw [h.1.inner_psi_psi j j k' k, ite_eq_right (by simp [hk']), mul_zero, mul_zero]
      · intro hk; exact absurd hk (by contradiction)
    have hcard : ((Finset.Ico (0 : ℤ) ((2 : ℤ) ^ j)).card : ℝ) = (2 : ℝ) ^ j := by
      rw [Int.card_Ico, sub_zero, show ((2 : ℤ) ^ j) = ((2 ^ j : ℕ) : ℤ) by norm_cast,
        Int.toNat_natCast, Nat.cast_pow, Nat.cast_ofNat]
    have h2sq : ((2 : ℝ) ^ (-(j : ℝ) / 2)) ^ 2 = ((2 : ℝ) ^ j)⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]; push_cast
      rw [show -(j : ℝ) / 2 * 2 = -(j : ℝ) by ring, Real.rpow_neg zero_le_two, Real.rpow_natCast]
    have hle_sq : ‖v j‖ ^ 2 ≤ ((2 : ℝ) ^ (-α * (j : ℝ))) ^ 2 := by
      rw [hsq]
      calc ∑ k ∈ Finset.Ico (0 : ℤ) ((2 : ℤ) ^ j), (c j k * (2 : ℝ) ^ (-(j : ℝ) / 2)) ^ 2
          ≤ ∑ _k ∈ Finset.Ico (0 : ℤ) ((2 : ℤ) ^ j),
              ((2 : ℝ) ^ (-α * (j : ℝ))) ^ 2 * ((2 : ℝ) ^ j)⁻¹ :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [mul_pow, h2sq]; exact mul_le_mul_of_nonneg_right
                ((sq_abs (c j k)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (hc j k) 2) (by positivity)
        _ = (2 : ℝ) ^ j * (((2 : ℝ) ^ (-α * (j : ℝ))) ^ 2 * ((2 : ℝ) ^ j)⁻¹) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ = ((2 : ℝ) ^ (-α * (j : ℝ))) ^ 2 := by
            have h2ne : (2 : ℝ) ^ j ≠ 0 := (pow_pos zero_lt_two j).ne'; field_simp [h2ne]
    exact le_of_sq_le_sq hle_sq (by positivity)
  have hv_sum : Summable v := (summable_two_rpow_neg hα).of_norm_bounded hv_norm
  refine ⟨v, ∑' j, v j, hv_sum.hasSum, ?_, ?_, ?_⟩
  · obtain ⟨M₀, _, hM₀⟩ :=
      exists_uniform_tsum_lattice_decay (g := ψ) (fun N ↦ h.isRapidDecay_psi.decay_zero N) 0
    simp only [pow_zero, one_mul] at hM₀
    have hv_ae : ∀ᵐ x ∂volume, ∀ j : ℕ, (v j : ℝ → ℝ) x = sparseLevel ψ c j x := by
      rw [ae_all_iff]; intro j
      have hu_ae : ∀ k : ℤ, ((u j k : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) =ᵐ[volume]
            fun x ↦ c j k * ψ ((2 : ℝ) ^ j * x - k) := fun k ↦ by
        filter_upwards [Lp.coeFn_smul (c j k * (2 : ℝ) ^ (-(j : ℝ) / 2)) (bψ j k),
          (h.1.memLp_psi j k).coeFn_toLp] with x hx1 hx2
        have hpow1 : (2 : ℝ) ^ (-(j : ℝ) / 2) * (2 : ℝ) ^ ((j : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add zero_lt_two, neg_div, neg_add_cancel, Real.rpow_zero]
        rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, waveletPsi_apply, mul_assoc,
          ← mul_assoc ((2 : ℝ) ^ (-(j : ℝ) / 2)), hpow1, one_mul]
      filter_upwards [Lp.coeFn_fun_finsetSum (Finset.Ico (0 : ℤ) ((2 : ℤ) ^ j)) (u j),
        ae_all_iff.mpr hu_ae] with x hxsum hxk
      rw [hxsum]; exact Finset.sum_congr rfl fun k _ ↦ hxk k
    refine Lp.ae_eq_of_hasSum_of_ae_hasSum hv_sum.hasSum ?_
    filter_upwards [hv_ae] with x hxv
    have hsum_j : Summable (fun j : ℕ ↦ sparseLevel ψ c j x) :=
      ((summable_two_rpow_neg hα).mul_left M₀).of_norm_bounded fun j ↦ by
        simpa [Real.norm_eq_abs] using abs_sparseLevel_le hc hM₀ j x
    rw [show waveletSeries φ ψ 0 c x = ∑' j : ℕ, sparseLevel ψ c j x by
      rw [waveletSeries_def]; simp_rw [Pi.zero_apply, zero_mul, tsum_zero, zero_add,
        tsum_sparseLevel_eq hsupp]]
    exact hsum_j.hasSum.congr_fun fun j ↦ hxv j
  · intro j k; dsimp only [v, u, bψ]; rw [inner_sum]
    exact Finset.sum_eq_zero fun k' _ ↦ by rw [inner_smul_right, h.1.inner_phi_psi, mul_zero]
  · intro j₀ j k₀; dsimp only [v, u, bψ]
    by_cases hj : j = j₀
    · subst hj; rw [ite_eq_left rfl, inner_sum]
      by_cases hk₀ : k₀ ∈ Finset.Ico (0 : ℤ) ((2 : ℤ) ^ j)
      · rw [Finset.sum_eq_single k₀]
        · have h1 := h.1.inner_psi_psi j j k₀ k₀
          simp only [ite_true] at h1; rw [inner_smul_right, h1, mul_one]
        · intro k _ hk_ne; rw [inner_smul_right, h.1.inner_psi_psi j j k₀ k,
            ite_eq_right (by simp [hk_ne.symm]), mul_zero]
        · intro hnot; exact absurd hk₀ hnot
      · rw [hsupp j k₀ (by simpa [Finset.mem_Ico] using hk₀), zero_mul]
        exact Finset.sum_eq_zero fun k hk ↦ by
          rw [inner_smul_right, h.1.inner_psi_psi j j k₀ k,
            ite_eq_right (by simp [show k₀ ≠ k from fun heq ↦ hk₀ (heq ▸ hk)]), mul_zero]
    · rw [ite_eq_right hj, inner_sum]; exact Finset.sum_eq_zero fun k _ ↦ by
        rw [inner_smul_right, h.1.inner_psi_psi j₀ j k₀ k, ite_eq_right (by simp [Ne.symm hj]),
          mul_zero]

private lemma sparse_holder_bound_of_lt {ψ : ℝ → ℝ} (hψ1 : ContDiff ℝ 1 ψ)
    {α εr M₀ M₁ B : ℝ} (hα : 0 < α) (hεr_pos : 0 < εr) (hεr_lt_α : εr < α) (hεr_lt_one : εr < 1)
    (hB0 : 0 ≤ B)
    {c : ℕ → ℤ → ℝ} (hc : ∀ (j : ℕ) (k : ℤ), |c j k| ≤ (2 : ℝ) ^ (-α * (j : ℝ)))
    (hM₀ : ∀ (j : ℕ) (x : ℝ), Summable (fun k : ℤ ↦ |ψ ((2 : ℝ) ^ j * x - k)|) ∧
      (∑' k : ℤ, |ψ ((2 : ℝ) ^ j * x - k)|) ≤ M₀)
    (hM₁ : ∀ (j : ℕ) (x : ℝ), Summable (fun k : ℤ ↦ |_root_.deriv ψ ((2 : ℝ) ^ j * x - k)|) ∧
      (∑' k : ℤ, |_root_.deriv ψ ((2 : ℝ) ^ j * x - k)|) ≤ M₁)
    (hbdd : ∀ x : ℝ, |∑' j : ℕ, sparseLevel ψ c j x| ≤ B)
    (hS_sum : ∀ x : ℝ, Summable (fun j : ℕ ↦ sparseLevel ψ c j x)) :
    let C_val := max (M₁ * (1 - (2 : ℝ) ^ (εr - α))⁻¹ +
      2 * M₀ * (2 : ℝ) ^ α * (1 - (2 : ℝ) ^ (-α))⁻¹) (2 * B)
    0 ≤ C_val ∧ ∀ x y : ℝ,
      |(∑' j : ℕ, sparseLevel ψ c j x) - (∑' j : ℕ, sparseLevel ψ c j y)| ≤
        C_val * |x - y| ^ εr := by
  intro C_val
  have hM₀0 : 0 ≤ M₀ := (tsum_nonneg fun _ ↦ abs_nonneg _).trans (hM₀ 0 0).2
  have hM₁0 : 0 ≤ M₁ := (tsum_nonneg fun _ ↦ abs_nonneg _).trans (hM₁ 0 0).2
  let C_low : ℝ := M₁ * (1 - (2 : ℝ) ^ (εr - α))⁻¹
  let C_high : ℝ := 2 * M₀ * (2 : ℝ) ^ α * (1 - (2 : ℝ) ^ (-α))⁻¹
  have h2α_lt : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hα)
  have h_eps : ∀ x y : ℝ, |(∑' j : ℕ, sparseLevel ψ c j x) - (∑' j : ℕ, sparseLevel ψ c j y)| ≤
      C_val * |x - y| ^ εr := by
    intro x y
    rcases eq_or_ne x y with rfl | hxy
    · simp [Real.zero_rpow hεr_pos.ne']
    have hd_pos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    rcases le_or_gt 1 |x - y| with hd1 | hd1
    · exact (abs_sub _ _).trans (by
        linarith [hbdd x, hbdd y, show 2 * B ≤ 2 * B * |x - y| ^ εr from
          le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hd1 hεr_pos.le),
          mul_le_mul_of_nonneg_right (le_max_right (M₁ * (1 - (2 : ℝ) ^ (εr - α))⁻¹ +
            2 * M₀ * (2 : ℝ) ^ α * (1 - (2 : ℝ) ^ (-α))⁻¹) (2 * B))
            (by positivity : 0 ≤ |x - y| ^ εr)])
    · have hex : ∃ n : ℕ, |x - y|⁻¹ < (2 : ℝ) ^ n :=
        pow_unbounded_of_one_lt |x - y|⁻¹ (by norm_num : (1 : ℝ) < 2)
      classical
      let m : ℕ := Nat.find hex; have hm_spec : |x - y|⁻¹ < (2 : ℝ) ^ m := Nat.find_spec hex
      have hm_ne : m ≠ 0 := fun hm0 ↦ by
        rw [hm0, pow_zero] at hm_spec; linarith [one_lt_inv_iff₀.mpr ⟨hd_pos, hd1⟩]
      let J : ℕ := m - 1
      have hm_eq : m = J + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hm_ne)).symm
      have hJ_lt : |x - y|⁻¹ < (2 : ℝ) ^ (J + 1) := hm_eq ▸ hm_spec
      have hJ_le : (2 : ℝ) ^ J ≤ |x - y|⁻¹ := not_lt.mp (Nat.find_min hex (show J < m by omega))
      have hd_le_pow : |x - y| ≤ (2 : ℝ) ^ (-(J : ℝ)) := by
        rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, le_inv_comm₀ hd_pos (by positivity)]
        exact hJ_le
      have hpow_le_2d : (2 : ℝ) ^ (-(J : ℝ)) ≤ 2 * |x - y| := by
        have hinv_lt := (inv_lt_comm₀ hd_pos (by positivity)).mp hJ_lt
        rw [Real.rpow_neg zero_le_two, Real.rpow_natCast,
          show ((2 : ℝ) ^ J)⁻¹ = 2 * ((2 : ℝ) ^ (J + 1))⁻¹ by rw [pow_succ']; field_simp]
        linarith
      have hsub_eq : (∑' j : ℕ, sparseLevel ψ c j x) - (∑' j : ℕ, sparseLevel ψ c j y) =
          (∑ j ∈ Finset.range J, (sparseLevel ψ c j x - sparseLevel ψ c j y)) +
          ∑' j : ℕ, (sparseLevel ψ c (j + J) x - sparseLevel ψ c (j + J) y) := by
        rw [← (hS_sum x).tsum_sub (hS_sum y),
          ← ((hS_sum x).sub (hS_sum y)).sum_add_tsum_nat_add J]
      have hlow : |∑ j ∈ Finset.range J, (sparseLevel ψ c j x - sparseLevel ψ c j y)| ≤
          C_low * |x - y| ^ εr := by
        have hterm : ∀ j ∈ Finset.range J, |sparseLevel ψ c j x - sparseLevel ψ c j y| ≤
            M₁ * |x - y| ^ εr * (2 : ℝ) ^ ((εr - α) * (j : ℝ)) := fun j hj ↦ by
          have hd_split : |x - y| = |x - y| ^ (1 - εr) * |x - y| ^ εr := by
            rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
          have hd_1e : |x - y| ^ (1 - εr) ≤ (2 : ℝ) ^ (-(J : ℝ) * (1 - εr)) := by
            rw [Real.rpow_mul zero_le_two]
            exact Real.rpow_le_rpow hd_pos.le hd_le_pow (sub_nonneg.mpr hεr_lt_one.le)
          have h2_neg : (2 : ℝ) ^ ((1 - εr) * ((j : ℝ) - J)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos one_le_two
              (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hεr_lt_one.le)
                (sub_nonpos.mpr (by exact_mod_cast (Finset.mem_range.mp hj).le)))
          have hpow_split : (2 : ℝ) ^ ((1 - α) * (j : ℝ)) * (2 : ℝ) ^ (-(J : ℝ) * (1 - εr)) =
              (2 : ℝ) ^ ((1 - εr) * ((j : ℝ) - J)) * (2 : ℝ) ^ ((εr - α) * (j : ℝ)) := by
            rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]; congr 1; ring
          calc |sparseLevel ψ c j x - sparseLevel ψ c j y|
              ≤ M₁ * (2 : ℝ) ^ ((1 - α) * (j : ℝ)) * (|x - y| ^ (1 - εr) * |x - y| ^ εr) := by
                have h1 := abs_sparseLevel_sub_le hψ1 hc hM₁ j x y; rwa [← hd_split]
            _ ≤ M₁ * (2 : ℝ) ^ ((1 - α) * (j : ℝ)) *
                  ((2 : ℝ) ^ (-(J : ℝ) * (1 - εr)) * |x - y| ^ εr) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd_1e (by positivity))
                  (by positivity)
            _ = M₁ * |x - y| ^ εr * ((2 : ℝ) ^ ((1 - εr) * ((j : ℝ) - J)) *
                  (2 : ℝ) ^ ((εr - α) * (j : ℝ))) := by rw [← hpow_split]; ring
            _ ≤ M₁ * |x - y| ^ εr * (1 * (2 : ℝ) ^ ((εr - α) * (j : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2_neg (by positivity))
                  (by positivity)
            _ = M₁ * |x - y| ^ εr * (2 : ℝ) ^ ((εr - α) * (j : ℝ)) := by rw [one_mul]
        have hsum_fin : ∑ j ∈ Finset.range J, (2 : ℝ) ^ ((εr - α) * (j : ℝ)) ≤
            (1 - (2 : ℝ) ^ (εr - α))⁻¹ := by
          have hsub_pos : 0 < α - εr := sub_pos.mpr hεr_lt_α
          have heq : (fun j : ℕ ↦ (2 : ℝ) ^ (-(α - εr) * (j : ℝ))) =
              fun j : ℕ ↦ (2 : ℝ) ^ ((εr - α) * (j : ℝ)) := funext fun j ↦ by ring_nf
          have hpos_sum := (summable_two_rpow_neg hsub_pos).sum_le_tsum (Finset.range J)
            (fun _ _ ↦ by positivity)
          have htsum := tsum_two_rpow_neg hsub_pos
          rw [heq] at hpos_sum htsum; rw [show -(α - εr) = εr - α by ring] at htsum
          exact hpos_sum.trans_eq htsum
        exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans (by
          rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left hsum_fin (by positivity)).trans_eq
            (by dsimp only [C_low]; ring)))
      have hhigh : |∑' j : ℕ, (sparseLevel ψ c (j + J) x - sparseLevel ψ c (j + J) y)| ≤
          C_high * |x - y| ^ εr := by
        have hsum_tail :=
          ((summable_nat_add_iff J).mpr (hS_sum x)).sub ((summable_nat_add_iff J).mpr (hS_sum y))
        have hterm : ∀ j : ℕ, |sparseLevel ψ c (j + J) x - sparseLevel ψ c (j + J) y| ≤
            (2 * M₀ * (2 : ℝ) ^ (-α * (J : ℝ))) * (2 : ℝ) ^ (-α * (j : ℝ)) := fun j ↦ by
          have hpow : (2 : ℝ) ^ (-α * ((j + J : ℕ) : ℝ)) =
              (2 : ℝ) ^ (-α * (J : ℝ)) * (2 : ℝ) ^ (-α * (j : ℝ)) := by
            rw [Nat.cast_add, mul_add, Real.rpow_add zero_lt_two, mul_comm]
          exact (abs_sub _ _).trans ((add_le_add (abs_sparseLevel_le hc hM₀ (j + J) x)
            (abs_sparseLevel_le hc hM₀ (j + J) y)).trans_eq (by rw [hpow]; ring))
        have h2J_le : (2 : ℝ) ^ (-α * (J : ℝ)) ≤ (2 : ℝ) ^ α * |x - y| ^ εr := by
          rw [show -α * (J : ℝ) = (-(J : ℝ)) * α by ring, Real.rpow_mul zero_le_two]
          exact (Real.rpow_le_rpow (by positivity) hpow_le_2d hα.le).trans
            ((Real.mul_rpow zero_le_two hd_pos.le).trans_le (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge hd_pos hd1.le hεr_lt_α.le) (by positivity)))
        have hinv0 : 0 ≤ (1 - (2 : ℝ) ^ (-α))⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr h2α_lt.le)
        refine (abs_tsum_le hsum_tail.abs).trans ((hsum_tail.abs.tsum_le_tsum hterm
          ((summable_two_rpow_neg hα).mul_left _)).trans ?_)
        rw [tsum_mul_left, tsum_two_rpow_neg hα]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2J_le (by positivity))
          hinv0).trans_eq (by dsimp only [C_high]; ring)
      rw [hsub_eq]; exact (abs_add_le _ _).trans (by
        linarith [mul_le_mul_of_nonneg_right (le_max_left (C_low + C_high) (2 * B))
          (by positivity : 0 ≤ |x - y| ^ εr)])
  exact ⟨le_trans (mul_nonneg zero_le_two hB0) (le_max_right _ _), h_eps⟩

/-- **Sparse wavelet series regularity**: for any $r$-smooth orthonormal wavelet basis with
$r \ge 1$, any $\alpha > 0$, and any dyadically supported coefficient family $c_{j,k}$ ($0 \le k <
2^j$) satisfying $|c_{j,k}| \le 2^{-\alpha j}$, the wavelet series
$f(x) = \sum_{j \in \mathbb{N}} \sum_{k \in \mathbb{Z}} c_{j,k} \psi(2^j x - k)$ is uniformly
bounded, belongs to $L^2(\mathbb{R})$, satisfies $C_k(\varphi, f) = 0$ and $c_{j,k}(\psi, f) =
c_{j,k}$ for all $j, k$, and belongs to $C^\varepsilon(\mathbb{R})$ for some $\varepsilon > 0$. -/
theorem holderWith_waveletSeries_of_sparse {φ ψ : ℝ → ℝ} {r : ℕ} (hr : 1 ≤ r)
    (h : IsSmoothWaveletBasis φ ψ r) {α : ℝ} (hα : 0 < α) {c : ℕ → ℤ → ℝ}
    (hsupp : ∀ (j : ℕ) (k : ℤ), ¬ (0 ≤ k ∧ k < (2 : ℤ) ^ j) → c j k = 0)
    (hc : ∀ (j : ℕ) (k : ℤ), |c j k| ≤ (2 : ℝ) ^ (-α * (j : ℝ))) :
    (∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |waveletSeries φ ψ 0 c x| ≤ B) ∧
    MemLp (waveletSeries φ ψ 0 c) 2 volume ∧
    (∀ k : ℤ, waveletPhiCoeff φ (waveletSeries φ ψ 0 c) k = 0) ∧
    (∀ (j : ℕ) (k : ℤ), waveletCoeff ψ (waveletSeries φ ψ 0 c) j k = c j k) ∧
    (∃ ε : ℝ≥0, 0 < ε ∧ ∃ Cε : ℝ≥0, HolderWith Cε ε (waveletSeries φ ψ 0 c)) := by
  obtain ⟨M₀, hM₀0, hM₀⟩ :=
    exists_uniform_tsum_lattice_decay (g := ψ) (fun N ↦ h.isRapidDecay_psi.decay_zero N) 0
  obtain ⟨M₁, _, hM₁⟩ := exists_uniform_tsum_lattice_decay (g := _root_.deriv ψ)
    (fun N ↦ (h.isRapidDecay_psi.deriv hr).decay_zero N) 0
  simp only [pow_zero, one_mul] at hM₀ hM₁
  let B : ℝ := M₀ * (1 - (2 : ℝ) ^ (-α))⁻¹
  have hB0 : 0 ≤ B := mul_nonneg hM₀0 (inv_nonneg.mpr (sub_nonneg.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hα)).le))
  have hf_eq_sum : ∀ x : ℝ, waveletSeries φ ψ 0 c x = ∑' j : ℕ, sparseLevel ψ c j x := fun x ↦ by
    rw [waveletSeries_def]; simp_rw [Pi.zero_apply, zero_mul, tsum_zero, zero_add,
      tsum_sparseLevel_eq hsupp]
  have hS_sum : ∀ x : ℝ, Summable (fun j : ℕ ↦ sparseLevel ψ c j x) := fun x ↦
    ((summable_two_rpow_neg hα).mul_left M₀).of_norm_bounded fun j ↦ by
      simpa [Real.norm_eq_abs] using abs_sparseLevel_le hc hM₀ j x
  have hbdd : ∀ x : ℝ, |∑' j : ℕ, sparseLevel ψ c j x| ≤ B := fun x ↦
    (abs_tsum_le (hS_sum x).abs).trans (((hS_sum x).abs.tsum_le_tsum
      (fun j ↦ abs_sparseLevel_le hc hM₀ j x) ((summable_two_rpow_neg hα).mul_left M₀)).trans_eq
      (by rw [tsum_mul_left, tsum_two_rpow_neg hα]))
  obtain ⟨v, F, hv_sum, hFf, hv_phi, hv_psi⟩ := sparse_waveletSeries_lp_hasSum h hα hsupp hc
  have hf_memLp : MemLp (waveletSeries φ ψ 0 c) 2 volume := (Lp.memLp F).ae_eq hFf
  have hF_eq : hf_memLp.toLp (waveletSeries φ ψ 0 c) = F :=
    Lp.ext (hf_memLp.coeFn_toLp.trans hFf.symm)
  have hphi_zero : ∀ k : ℤ, waveletPhiCoeff φ (waveletSeries φ ψ 0 c) k = 0 := fun k ↦ by
    rw [waveletPhiCoeff_eq_inner hf_memLp (h.1.memLp_phi k), hF_eq, real_inner_comm]
    have hzero : HasSum (fun _ : ℕ ↦ (0 : ℝ)) ⟪(h.1.memLp_phi k).toLp (waveletPhi φ k), F⟫_ℝ := by
      simpa only [innerSL_apply_apply, hv_phi] using
        hv_sum.mapL (innerSL ℝ ((h.1.memLp_phi k).toLp (waveletPhi φ k)))
    exact hzero.unique hasSum_zero
  have hpsi_eq : ∀ (j₀ : ℕ) (k₀ : ℤ), waveletCoeff ψ (waveletSeries φ ψ 0 c) j₀ k₀ = c j₀ k₀ :=
    fun j₀ k₀ ↦ by
      rw [waveletCoeff_eq_inner hf_memLp (h.1.memLp_psi j₀ k₀), hF_eq, real_inner_comm]
      have heq_inner : ⟪(h.1.memLp_psi j₀ k₀).toLp (waveletPsi ψ j₀ k₀), F⟫_ℝ =
          c j₀ k₀ * (2 : ℝ) ^ (-(j₀ : ℝ) / 2) :=
        ((hv_sum.mapL (innerSL ℝ ((h.1.memLp_psi j₀ k₀).toLp (waveletPsi ψ j₀ k₀)))).congr_fun
          fun j ↦ (hv_psi j₀ j k₀).symm).unique (hasSum_ite_eq j₀ _)
      rw [heq_inner, ← mul_assoc, mul_comm ((2 : ℝ) ^ ((j₀ : ℝ) / 2)), mul_assoc,
        ← Real.rpow_add zero_lt_two, neg_div, add_neg_cancel, Real.rpow_zero, mul_one]
  let εr : ℝ := min (α / 2) (1 / 2); have hεr_pos : 0 < εr := lt_min (half_pos hα) (by norm_num)
  obtain ⟨hC0, hholder⟩ := sparse_holder_bound_of_lt
    (h.isRapidDecay_psi.contDiff.of_le (by exact_mod_cast hr)) hα hεr_pos
    ((min_le_left _ _).trans_lt (half_lt_self hα)) ((min_le_right _ _).trans_lt (by norm_num))
    hB0 hc hM₀ hM₁ hbdd hS_sum
  let C_val : ℝ := max (M₁ * (1 - (2 : ℝ) ^ (εr - α))⁻¹ +
    2 * M₀ * (2 : ℝ) ^ α * (1 - (2 : ℝ) ^ (-α))⁻¹) (2 * B)
  let ε : ℝ≥0 := Real.toNNReal εr; let Cε : ℝ≥0 := Real.toNNReal C_val
  have hε_coe : (ε : ℝ) = εr := Real.coe_toNNReal εr hεr_pos.le
  have hC_coe : (Cε : ℝ) = C_val := Real.coe_toNNReal C_val hC0
  refine ⟨⟨B, hB0, fun x ↦ by rw [hf_eq_sum x]; exact hbdd x⟩, hf_memLp, hphi_zero, hpsi_eq,
    ⟨ε, Real.toNNReal_pos.mpr hεr_pos, Cε, fun x y ↦ ?_⟩⟩
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
  refine (ENNReal.ofReal_le_ofReal (by simpa only [hf_eq_sum] using hholder x y)).trans_eq ?_
  calc ENNReal.ofReal (C_val * |x - y| ^ εr)
      = ENNReal.ofReal ((Cε : ℝ) * |x - y| ^ (ε : ℝ)) := by rw [hC_coe, hε_coe]
    _ = (Cε : ℝ≥0∞) * ENNReal.ofReal |x - y| ^ (ε : ℝ) := by
        rw [ENNReal.ofReal_mul Cε.coe_nonneg,
          ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-! ### 7. Pointwise Reconstruction of Bounded Globally Hölder Functions -/

private lemma continuous_tsum_affine_shift {g : ℝ → ℝ} (hg_cont : Continuous g)
    {Cg : ℝ} (hg_dec : ∀ y : ℝ, (1 + |y|) ^ 2 * |g y| ≤ Cg)
    {d : ℤ → ℝ} {Bd : ℝ} (hd : ∀ k : ℤ, |d k| ≤ Bd) (a : ℝ) :
    Continuous fun x : ℝ ↦ ∑' k : ℤ, d k * g (a * x - k) := by
  have hCg0 : 0 ≤ Cg := (mul_nonneg (by positivity) (abs_nonneg (g 0))).trans (hg_dec 0)
  have hBd0 : 0 ≤ Bd := (abs_nonneg (d 0)).trans (hd 0)
  rw [continuous_iff_continuousAt]; intro x₀
  let R : ℝ := |a| * (|x₀| + 1); have hR0 : 0 ≤ R := by positivity
  let M : ℝ := Bd * Cg * (1 + R) ^ 2
  have hcont : ContinuousOn (fun x : ℝ ↦ ∑' k : ℤ, d k * g (a * x - k)) (Metric.ball x₀ 1) := by
    refine continuousOn_tsum (fun k ↦ (continuous_const.mul
      (hg_cont.comp ((continuous_const.mul continuous_id).sub continuous_const))).continuousOn)
      (summable_max_one_abs_int_inv_sq.mul_left M) fun k x hx ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hax : |a * x| ≤ R := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        (by linarith [abs_sub_abs_le_abs_sub x x₀]) (abs_nonneg a)
    have hpeetre : max (1 : ℝ) |(k : ℝ)| ≤ (1 + R) * (1 + |a * x - k|) := max_le
      (by nlinarith [abs_nonneg (a * x - k), hR0]) (by
        have h1 : |(k : ℝ)| ≤ |a * x| + |a * x - k| := by
          rw [show |(k : ℝ)| = |a * x - (a * x - k)| by ring_nf]; exact abs_sub _ _
        nlinarith [abs_nonneg (a * x - k), hR0])
    have hinv_le : ((1 + |a * x - k|) ^ 2)⁻¹ ≤ (1 + R) ^ 2 * ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm (((1 + |a * x - k|) ^ 2)⁻¹),
        ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hpeetre 2
    have hdec : |g (a * x - k)| ≤ Cg * ((1 + |a * x - k|) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]; exact hg_dec (a * x - k)
    rw [Real.norm_eq_abs, abs_mul]
    calc |d k| * |g (a * x - k)| ≤ Bd * (Cg * ((1 + |a * x - k|) ^ 2)⁻¹) :=
          mul_le_mul (hd k) hdec (abs_nonneg _) hBd0
      _ ≤ Bd * (Cg * ((1 + R) ^ 2 * ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹)) := by gcongr
      _ = M * ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹ := by dsimp only [M]; ring
  exact hcont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))

private lemma summable_wavelet_prod_decay {ψ : ℝ → ℝ} (hψ : IsRapidDecay ψ 0)
    {B₂ ε' : ℝ} (hB₂ : 0 ≤ B₂) (hε' : 0 < ε') (x : ℝ) :
    Summable (fun jk : ℕ × ℤ ↦
      B₂ * (2 : ℝ) ^ (-ε' * (jk.1 : ℝ)) * |ψ ((2 : ℝ) ^ jk.1 * x - jk.2)|) := by
  obtain ⟨Mψ, _, hMψ⟩ := exists_uniform_tsum_lattice_decay (g := ψ) (fun N ↦ hψ.decay_zero N) 0
  simp only [pow_zero, one_mul] at hMψ
  refine (summable_prod_of_nonneg fun _ ↦ by positivity).mpr
    ⟨fun j ↦ by dsimp only; exact (hMψ j x).1.mul_left _,
      ((summable_two_rpow_neg hε').mul_left (B₂ * Mψ)).of_nonneg_of_le
        (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) fun j ↦ ?_⟩
  dsimp only; rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left (hMψ j x).2 (by positivity)).trans_eq (by ring)

private lemma tsum_wavelet_prod_eq {ψ : ℝ → ℝ} (hψ : IsRapidDecay ψ 0)
    {B₂ ε' : ℝ} (hB₂ : 0 ≤ B₂) (hε' : 0 < ε') {c' : ℕ → ℤ → ℝ}
    (hc' : ∀ (j : ℕ) (k : ℤ), |c' j k| ≤ B₂ * (2 : ℝ) ^ (-ε' * (j : ℝ))) (x : ℝ) :
    (∑' j : ℕ, ∑' k : ℤ, c' j k * ψ ((2 : ℝ) ^ j * x - k)) =
      ∑' jk : ℕ × ℤ, c' jk.1 jk.2 * ψ ((2 : ℝ) ^ jk.1 * x - jk.2) := by
  have hprod : Summable fun jk : ℕ × ℤ ↦ c' jk.1 jk.2 * ψ ((2 : ℝ) ^ jk.1 * x - jk.2) :=
    (summable_wavelet_prod_decay hψ hB₂ hε' x).of_norm_bounded fun jk ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hc' jk.1 jk.2) (abs_nonneg _)
  exact (hprod.tsum_prod' fun j ↦ hprod.comp_injective (Prod.mk_right_injective j)).symm

private lemma continuous_waveletSeries_of_decay {φ ψ : ℝ → ℝ}
    (hφ : IsRapidDecay φ 0) (hψ : IsRapidDecay ψ 0)
    {Ck : ℤ → ℝ} {B₁ : ℝ} (hCk : ∀ k : ℤ, |Ck k| ≤ B₁)
    {c : ℕ → ℤ → ℝ} {B₂ ε' : ℝ} (hε' : 0 < ε')
    (hc : ∀ (j : ℕ) (k : ℤ), |c j k| ≤ B₂ * (2 : ℝ) ^ (-ε' * (j : ℝ))) :
    Continuous (waveletSeries φ ψ Ck c) := by
  obtain ⟨Cφ, _, hCφ⟩ := hφ.decay_zero 2; obtain ⟨Cψ, _, hCψ⟩ := hψ.decay_zero 2
  obtain ⟨Mψ, _, hMψ⟩ := exists_uniform_tsum_lattice_decay (g := ψ) (fun N ↦ hψ.decay_zero N) 0
  simp only [pow_zero, one_mul] at hMψ
  have hB₂0 : 0 ≤ B₂ := by simpa using (abs_nonneg (c 0 0)).trans (hc 0 0)
  rw [show waveletSeries φ ψ Ck c = (fun x ↦ ∑' k : ℤ, Ck k * φ (x - k)) +
    fun x ↦ ∑' j : ℕ, ∑' k : ℤ, c j k * ψ ((2 : ℝ) ^ j * x - k) from
      funext (waveletSeries_def φ ψ Ck c)]
  refine Continuous.add (by simpa only [one_mul] using
    continuous_tsum_affine_shift hφ.continuous hCφ hCk 1) (continuous_tsum
      (fun j ↦ continuous_tsum_affine_shift hψ.continuous hCψ (fun k ↦ hc j k) ((2 : ℝ) ^ j))
      ((summable_two_rpow_neg hε').mul_left (B₂ * Mψ)) fun j x ↦ ?_)
  have hsum_k : Summable fun k : ℤ ↦ c j k * ψ ((2 : ℝ) ^ j * x - k) :=
    ((hMψ j x).1.mul_left (B₂ * (2 : ℝ) ^ (-ε' * (j : ℝ)))).of_norm_bounded fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hc j k) (abs_nonneg _)
  rw [Real.norm_eq_abs]
  calc |∑' k : ℤ, c j k * ψ ((2 : ℝ) ^ j * x - k)|
      ≤ ∑' k : ℤ, |c j k * ψ ((2 : ℝ) ^ j * x - k)| := abs_tsum_le hsum_k.abs
    _ ≤ ∑' k : ℤ, (B₂ * (2 : ℝ) ^ (-ε' * (j : ℝ))) * |ψ ((2 : ℝ) ^ j * x - k)| :=
        hsum_k.abs.tsum_le_tsum (fun k ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hc j k) (abs_nonneg _))
          ((hMψ j x).1.mul_left _)
    _ = (B₂ * (2 : ℝ) ^ (-ε' * (j : ℝ))) * ∑' k : ℤ, |ψ ((2 : ℝ) ^ j * x - k)| := tsum_mul_left
    _ ≤ (B₂ * (2 : ℝ) ^ (-ε' * (j : ℝ))) * Mψ :=
        mul_le_mul_of_nonneg_left (hMψ j x).2 (by positivity)
    _ = B₂ * Mψ * (2 : ℝ) ^ (-ε' * (j : ℝ)) := by ring

private lemma waveletSeries_eq_of_memLp_of_decay {φ ψ : ℝ → ℝ}
    (h : IsOrthonormalWaveletBasis φ ψ) (hφ : IsRapidDecay φ 0) (hψ : IsRapidDecay ψ 0)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_mem : MemLp g 2 volume)
    {B₁ B₂ ε' : ℝ} (hε' : 0 < ε') (hCk : ∀ k : ℤ, |waveletPhiCoeff φ g k| ≤ B₁)
    (hc : ∀ (j : ℕ) (k : ℤ), |waveletCoeff ψ g j k| ≤ B₂ * (2 : ℝ) ^ (-ε' * (j : ℝ))) (x : ℝ) :
    waveletSeries φ ψ (waveletPhiCoeff φ g) (waveletCoeff ψ g) x = g x := by
  have _hB₁0 : 0 ≤ B₁ := (abs_nonneg _).trans (hCk 0)
  have hB₂0 : 0 ≤ B₂ := by simpa using (abs_nonneg (waveletCoeff ψ g 0 0)).trans (hc 0 0)
  obtain ⟨_, _, hMφ⟩ := exists_uniform_tsum_lattice_decay (g := φ) (fun N ↦ hφ.decay_zero N) 0
  simp only [pow_zero, one_mul] at hMφ; let G : Lp ℝ 2 (volume : Measure ℝ) := hg_mem.toLp g
  have hw_ae : ∀ᵐ y ∂volume, ∀ idx : ℤ ⊕ (ℕ × ℤ),
      ((h.hilbertBasis.repr G idx • h.hilbertBasis idx : Lp ℝ 2 (volume : Measure ℝ)) :
        ℝ → ℝ) y = Sum.elim (fun k ↦ waveletPhiCoeff φ g k * φ (y - k))
          (fun jk ↦ waveletCoeff ψ g jk.1 jk.2 * ψ ((2 : ℝ) ^ jk.1 * y - jk.2)) idx := by
    rw [ae_all_iff]; rintro (k | ⟨j, k⟩)
    · filter_upwards [Lp.coeFn_smul (h.hilbertBasis.repr G (Sum.inl k))
          (h.hilbertBasis (Sum.inl k)), (h.memLp_phi k).coeFn_toLp] with y hy1 hy2
      rw [hy1, Pi.smul_apply, smul_eq_mul, h.hilbertBasis.repr_apply_apply, h.hilbertBasis_inl, hy2,
        waveletPhi_apply, real_inner_comm, ← waveletPhiCoeff_eq_inner hg_mem (h.memLp_phi k),
        Sum.elim_inl]
    · filter_upwards [Lp.coeFn_smul (h.hilbertBasis.repr G (Sum.inr (j, k)))
          (h.hilbertBasis (Sum.inr (j, k))), (h.memLp_psi j k).coeFn_toLp] with y hy1 hy2
      have hpow1 : (2 : ℝ) ^ (-(j : ℝ) / 2) * (2 : ℝ) ^ ((j : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add zero_lt_two, neg_div, neg_add_cancel, Real.rpow_zero]
      have hcoeff : ⟪(h.memLp_psi j k).toLp (waveletPsi ψ j k), G⟫_ℝ =
          (2 : ℝ) ^ (-(j : ℝ) / 2) * waveletCoeff ψ g j k := by
        rw [real_inner_comm, waveletCoeff_eq_inner hg_mem (h.memLp_psi j k), ← mul_assoc, hpow1,
          one_mul]
      rw [hy1, Pi.smul_apply, smul_eq_mul, h.hilbertBasis.repr_apply_apply, h.hilbertBasis_inr, hy2,
        waveletPsi_apply, hcoeff, Sum.elim_inr]
      calc (2 : ℝ) ^ (-(j : ℝ) / 2) * waveletCoeff ψ g j k *
            ((2 : ℝ) ^ ((j : ℝ) / 2) * ψ ((2 : ℝ) ^ j * y - k))
          = waveletCoeff ψ g j k * ((2 : ℝ) ^ (-(j : ℝ) / 2) * (2 : ℝ) ^ ((j : ℝ) / 2)) *
              ψ ((2 : ℝ) ^ j * y - k) := by ring
        _ = waveletCoeff ψ g j k * ψ ((2 : ℝ) ^ j * y - k) := by rw [hpow1, mul_one]
  have hae_sum : ∀ᵐ y ∂volume, HasSum
      (fun idx : ℤ ⊕ (ℕ × ℤ) ↦ ((h.hilbertBasis.repr G idx • h.hilbertBasis idx :
        Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) y)
      (waveletSeries φ ψ (waveletPhiCoeff φ g) (waveletCoeff ψ g) y) := by
    filter_upwards [hw_ae] with y hy
    have hphi_hs : HasSum (fun k : ℤ ↦ waveletPhiCoeff φ g k * φ (y - k))
        (∑' k : ℤ, waveletPhiCoeff φ g k * φ (y - k)) := by
      have h0 := (hMφ 0 y).1; simp only [pow_zero, one_mul] at h0
      exact ((h0.mul_left B₁).of_norm_bounded fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hCk k) (abs_nonneg _)).hasSum
    have hpsi_hs : HasSum (fun jk : ℕ × ℤ ↦
          waveletCoeff ψ g jk.1 jk.2 * ψ ((2 : ℝ) ^ jk.1 * y - jk.2))
        (∑' j : ℕ, ∑' k : ℤ, waveletCoeff ψ g j k * ψ ((2 : ℝ) ^ j * y - k)) := by
      rw [tsum_wavelet_prod_eq hψ hB₂0 hε' hc y]
      exact ((summable_wavelet_prod_decay hψ hB₂0 hε' y).of_norm_bounded fun jk ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hc jk.1 jk.2) (abs_nonneg _)).hasSum
    exact (hphi_hs.sum hpsi_hs).congr_fun fun idx ↦ hy idx
  exact congrFun (((continuous_waveletSeries_of_decay hφ hψ hCk hε' hc).ae_eq_iff_eq
    volume hg_cont).mp ((Lp.ae_eq_of_hasSum_of_ae_hasSum (h.hilbertBasis.hasSum_repr G)
      hae_sum).symm.trans hg_mem.coeFn_toLp)) x

private lemma waveletPhiCoeff_bdd_and_waveletCoeff_decay_of_holderWith {φ ψ : ℝ → ℝ} {r : ℕ}
    (h : IsSmoothWaveletBasis φ ψ r) {hfun : ℝ → ℝ} {B : ℝ}
    (hh_bdd : ∀ y : ℝ, |hfun y| ≤ B) {C ε' : ℝ≥0} (hε' : 0 < ε')
    (hh_holder : HolderWith C ε' hfun) :
    (∀ k : ℤ, |waveletPhiCoeff φ hfun k| ≤ B * ∫ u : ℝ, |φ u|) ∧
    (∀ (j : ℕ) (k : ℤ), |waveletCoeff ψ hfun j k| ≤
      (C : ℝ) * (∫ u : ℝ, |u| ^ (ε' : ℝ) * |ψ u|) * (2 : ℝ) ^ (-(ε' : ℝ) * (j : ℝ))) := by
  refine ⟨fun k ↦ ?_, fun j k ↦ ?_⟩
  · have hshift : waveletPhiCoeff φ hfun k = ∫ u : ℝ, hfun (u + k) * φ u := by
      rw [waveletPhiCoeff_def]; simpa only [add_sub_cancel_right] using
        (integral_add_right_eq_self (μ := volume) (fun y : ℝ ↦ hfun y * φ (y - k)) (k : ℝ)).symm
    rw [hshift]; refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
      (.of_forall fun _ ↦ abs_nonneg _) (h.isRapidDecay_phi.integrable.abs.const_mul B)
      (.of_forall fun u ↦ by
        dsimp only; rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hh_bdd _) (abs_nonneg _))).trans_eq
      (integral_const_mul _ _))
  · have hm0 : ∫ u : ℝ, ψ u = 0 := by simpa using integral_pow_mul_psi_eq_zero h (Nat.zero_le r)
    have hint1 : Integrable (fun u : ℝ ↦ hfun ((2 : ℝ) ^ (-(j : ℤ)) * (u + k)) * ψ u) volume :=
      (h.isRapidDecay_psi.integrable.abs.const_mul B).mono'
        (((hh_holder.continuous hε').comp (continuous_const.mul
          (continuous_id.add continuous_const))).aestronglyMeasurable.mul
            h.isRapidDecay_psi.continuous.aestronglyMeasurable) (.of_forall fun u ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hh_bdd _) (abs_nonneg _))
    have hsub : waveletCoeff ψ hfun j k = ∫ u : ℝ,
        (hfun ((2 : ℝ) ^ (-(j : ℤ)) * (u + k)) - hfun ((2 : ℝ) ^ (-(j : ℤ)) * k)) * ψ u := by
      rw [waveletCoeff_eq_integral_shift]; simp_rw [sub_mul]
      rw [integral_sub hint1 (h.isRapidDecay_psi.integrable.const_mul _), integral_const_mul, hm0,
        mul_zero, sub_zero]
    rw [hsub]; refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
      (.of_forall fun _ ↦ abs_nonneg _) ((h.isRapidDecay_psi.integrable_abs_rpow_mul (ε' : ℝ)
        (NNReal.coe_nonneg ε')).const_mul ((C : ℝ) * (2 : ℝ) ^ (-(ε' : ℝ) * (j : ℝ))))
      (.of_forall fun u ↦ ?_)).trans_eq (by rw [integral_const_mul]; ring))
    dsimp only; rw [abs_mul]
    have hhol := hh_holder.dist_le ((2 : ℝ) ^ (-(j : ℤ)) * (u + k)) ((2 : ℝ) ^ (-(j : ℤ)) * k)
    rw [Real.dist_eq, Real.dist_eq] at hhol
    have hpow : |(2 : ℝ) ^ (-(j : ℤ)) * u| ^ (ε' : ℝ) =
        (2 : ℝ) ^ (-(ε' : ℝ) * (j : ℝ)) * |u| ^ (ε' : ℝ) := by
      rw [abs_mul, abs_of_nonneg (zpow_nonneg zero_le_two _),
        Real.mul_rpow (zpow_nonneg zero_le_two _) (abs_nonneg u),
        ← Real.rpow_intCast (2 : ℝ) (-(j : ℤ)), ← Real.rpow_mul zero_le_two]
      congr 2; simp only [Int.cast_neg, Int.cast_natCast]; ring
    rw [show (2 : ℝ) ^ (-(j : ℤ)) * (u + k) - (2 : ℝ) ^ (-(j : ℤ)) * k =
      (2 : ℝ) ^ (-(j : ℤ)) * u by ring, hpow] at hhol
    exact (mul_le_mul_of_nonneg_right hhol (abs_nonneg _)).trans_eq (by ring)

private lemma holderWith_of_bdd_mul_lipschitz {f χ : ℝ → ℝ} {B₀ : ℝ} (hB₀0 : 0 ≤ B₀)
    (hf_bdd : ∀ y : ℝ, |f y| ≤ B₀) (hχ_01 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1)
    (hχ_lip : ∀ y₁ y₂, |χ y₁ - χ y₂| ≤ |y₁ - y₂|) {C ε : ℝ≥0} (hε : 0 < ε)
    (hf_holder : HolderWith C ε f) :
    HolderWith (C + 2 * Real.toNNReal B₀) (min ε 1) (fun y ↦ χ y * f y) := fun y₁ y₂ ↦ by
  let ε' : ℝ≥0 := min ε 1; have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  let C' : ℝ≥0 := C + 2 * Real.toNNReal B₀
  have hC'_coe : (C' : ℝ) = (C : ℝ) + 2 * B₀ := by simp [C', Real.coe_toNNReal B₀ hB₀0]
  have hbdd : ∀ y, |χ y * f y| ≤ B₀ := fun y ↦ by
    rw [abs_mul, abs_of_nonneg (hχ_01 y).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ_01 y).2).trans (hf_bdd y)
  have hdist : |χ y₁ * f y₁ - χ y₂ * f y₂| ≤ (C' : ℝ) * |y₁ - y₂| ^ (ε' : ℝ) := by
    rcases le_or_gt 1 |y₁ - y₂| with hd1 | hd1
    · exact (abs_sub _ _).trans (by
        linarith [hbdd y₁, hbdd y₂, show 2 * B₀ ≤ (C' : ℝ) * 1 by
          rw [mul_one, hC'_coe]; linarith [C.coe_nonneg],
          mul_le_mul_of_nonneg_left (Real.one_le_rpow hd1 ε'.coe_nonneg) C'.coe_nonneg])
    · have hd0 : 0 ≤ |y₁ - y₂| := abs_nonneg _
      have hpow_le : ∀ {p q : ℝ≥0}, 0 < p → p ≤ q → |y₁ - y₂| ^ (q : ℝ) ≤ |y₁ - y₂| ^ (p : ℝ) :=
        fun {p q} hp hpq ↦ by
          rcases eq_or_lt_of_le hd0 with h0 | hpos
          · rw [← h0, Real.zero_rpow (NNReal.coe_pos.mpr (lt_of_lt_of_le hp hpq)).ne',
              Real.zero_rpow (NNReal.coe_pos.mpr hp).ne']
          · exact Real.rpow_le_rpow_of_exponent_ge hpos hd1.le hpq
      have hf12 := hf_holder.dist_le y₁ y₂; rw [Real.dist_eq, Real.dist_eq] at hf12
      have h1 : |χ y₁| * |f y₁ - f y₂| ≤ (C : ℝ) * |y₁ - y₂| ^ (ε' : ℝ) :=
        mul_le_mul (by rw [abs_of_nonneg (hχ_01 y₁).1]; exact (hχ_01 y₁).2)
          (hf12.trans (mul_le_mul_of_nonneg_left (hpow_le hε'_pos (min_le_left _ _)) C.coe_nonneg))
          (abs_nonneg _) zero_le_one |>.trans_eq (one_mul _)
      have h2 : |χ y₁ - χ y₂| * |f y₂| ≤ B₀ * |y₁ - y₂| ^ (ε' : ℝ) :=
        (mul_le_mul (hχ_lip y₁ y₂) (hf_bdd y₂) (abs_nonneg _) hd0).trans
          ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left
            ((Real.rpow_one _).symm.trans_le (hpow_le hε'_pos (min_le_right _ _))) hB₀0))
      rw [show χ y₁ * f y₁ - χ y₂ * f y₂ = χ y₁ * (f y₁ - f y₂) + (χ y₁ - χ y₂) * f y₂ by ring]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, hC'_coe]; nlinarith
        [show (0 : ℝ) ≤ |y₁ - y₂| ^ (ε' : ℝ) by positivity])
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
  refine (ENNReal.ofReal_le_ofReal hdist).trans_eq ?_
  rw [ENNReal.ofReal_mul C'.coe_nonneg,
    ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ε'.coe_nonneg, ENNReal.ofReal_coe_nnreal]

private lemma cutoff_lip (x : ℝ) (n : ℕ) :
    let χ : ℝ → ℝ := fun y ↦ max (0 : ℝ) (min (1 : ℝ) (2 - |y - x| / ((n : ℝ) + 1)))
    (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧ (∀ y₁ y₂, |χ y₁ - χ y₂| ≤ |y₁ - y₂|) ∧
    (∀ y, χ y ≠ 0 → y ∈ Icc (x - 2 * ((n : ℝ) + 1)) (x + 2 * ((n : ℝ) + 1))) := by
  intro χ; refine ⟨fun y ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, fun y₁ y₂ ↦ ?_,
    fun y hne ↦ ?_⟩
  · have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hmax : ∀ a b c : ℝ, |max c a - max c b| ≤ |a - b| := fun a b c ↦ by
      rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb <;>
        simp only [max_eq_left, max_eq_right, ha, hb] <;>
        exact abs_le.mpr ⟨by linarith [abs_nonneg (a - b), neg_le_abs (a - b)],
          by linarith [abs_nonneg (a - b), le_abs_self (a - b)]⟩
    have hmin : ∀ a b c : ℝ, |min c a - min c b| ≤ |a - b| := fun a b c ↦ by
      rcases le_total a c with ha | ha <;> rcases le_total b c with hb | hb <;>
        simp only [min_eq_left, min_eq_right, ha, hb] <;>
        exact abs_le.mpr ⟨by linarith [abs_nonneg (a - b), neg_le_abs (a - b)],
          by linarith [abs_nonneg (a - b), le_abs_self (a - b)]⟩
    refine (hmax _ _ _).trans ((hmin _ _ _).trans ?_)
    rw [show (2 - |y₁ - x| / ((n : ℝ) + 1)) - (2 - |y₂ - x| / ((n : ℝ) + 1)) =
      (|y₂ - x| - |y₁ - x|) / ((n : ℝ) + 1) by ring, abs_div, abs_of_pos hpos]
    exact (div_le_div_of_nonneg_right (by
      rw [abs_sub_comm]; simpa [sub_sub_sub_cancel_right] using
        abs_abs_sub_abs_le_abs_sub (y₁ - x) (y₂ - x)) hpos.le).trans
      (div_le_self (abs_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  · have hle : |y - x| ≤ 2 * ((n : ℝ) + 1) := by
      by_contra hgt; push Not at hgt
      exact hne (max_eq_left ((min_le_right _ _).trans (by
        linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr hgt])))
    exact abs_le.mp hle |> fun ⟨_h1, _h2⟩ ↦ ⟨by linarith, by linarith⟩

private lemma tendsto_waveletSeries_cutoff {φ ψ : ℝ → ℝ} {r : ℕ}
    (h : IsSmoothWaveletBasis φ ψ r) {f : ℝ → ℝ} {B₀ : ℝ}
    (hf_bdd : ∀ y : ℝ, |f y| ≤ B₀) {C' ε' : ℝ≥0} (hε' : 0 < ε') (hf_holder : HolderWith C' ε' f)
    {fn : ℕ → ℝ → ℝ} (hfn_cont : ∀ n, Continuous (fn n)) (hfn_bdd : ∀ n y, |fn n y| ≤ B₀)
    (hfn_holder : ∀ n, HolderWith C' ε' (fn n))
    (hfn_tend : ∀ y, Tendsto (fun n ↦ fn n y) atTop (𝓝 (f y))) (x : ℝ) :
    Tendsto (fun n ↦ waveletSeries φ ψ (waveletPhiCoeff φ (fn n)) (waveletCoeff ψ (fn n)) x)
      atTop (𝓝 (waveletSeries φ ψ (waveletPhiCoeff φ f) (waveletCoeff ψ f) x)) := by
  have hphi_tend : ∀ k : ℤ,
      Tendsto (fun n ↦ waveletPhiCoeff φ (fn n) k) atTop (𝓝 (waveletPhiCoeff φ f k)) := fun k ↦
    tendsto_integral_of_dominated_convergence (fun y ↦ B₀ * |φ (y - k)|) (fun n ↦ ((hfn_cont n).mul
      (continuous_waveletPhi h.isRapidDecay_phi.continuous k)).aestronglyMeasurable)
      ((h.isRapidDecay_phi.integrable.abs.comp_sub_right (k : ℝ)).const_mul B₀) (fun n ↦
        .of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hfn_bdd n y) (abs_nonneg _))
      (.of_forall fun y ↦ (hfn_tend y).mul_const _)
  have hpsi_tend : ∀ (j : ℕ) (k : ℤ),
      Tendsto (fun n ↦ waveletCoeff ψ (fn n) j k) atTop (𝓝 (waveletCoeff ψ f j k)) := fun j k ↦ by
    simp_rw [waveletCoeff_def]; refine tendsto_const_nhds.mul
      (tendsto_integral_of_dominated_convergence (fun y ↦ B₀ * |ψ ((2 : ℝ) ^ j * y - k)|)
        (fun n ↦ ((hfn_cont n).mul
          (continuous_waveletAtom h.isRapidDecay_psi.continuous j k)).aestronglyMeasurable)
        (((h.isRapidDecay_psi.integrable.abs.comp_sub_right (k : ℝ)).comp_mul_left'
          (R := (2 : ℝ) ^ j) (pow_ne_zero j two_ne_zero)).const_mul B₀)
        (fun n ↦ .of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hfn_bdd n y) (abs_nonneg _))
        (.of_forall fun y ↦ (hfn_tend y).mul_const _))
  obtain ⟨_, _, hMφ⟩ :=
    exists_uniform_tsum_lattice_decay (g := φ) (fun N ↦ h.isRapidDecay_phi.decay_zero N) 0
  let Kφ : ℝ := B₀ * ∫ u : ℝ, |φ u|; let Kψ : ℝ := (C' : ℝ) * ∫ u : ℝ, |u| ^ (ε' : ℝ) * |ψ u|
  have hKψ0 : 0 ≤ Kψ := mul_nonneg C'.coe_nonneg (integral_nonneg fun _ ↦ by positivity)
  have hphi_tsum_tend : Tendsto (fun n ↦ ∑' k : ℤ, waveletPhiCoeff φ (fn n) k * φ (x - k))
      atTop (𝓝 (∑' k : ℤ, waveletPhiCoeff φ f k * φ (x - k))) := by
    have h0 := (hMφ 0 x).1; simp only [pow_zero, one_mul] at h0
    exact tendsto_tsum_of_dominated_convergence (h0.mul_left Kφ)
      (fun k ↦ (hphi_tend k).mul_const _) (.of_forall fun n k ↦ by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right
          ((waveletPhiCoeff_bdd_and_waveletCoeff_decay_of_holderWith h (hfn_bdd n) hε'
            (hfn_holder n)).1 k) (abs_nonneg _))
  have hfn_c : ∀ n j k, |waveletCoeff ψ (fn n) j k| ≤ Kψ * (2 : ℝ) ^ (-(ε' : ℝ) * (j : ℝ)) :=
    fun n j k ↦ (waveletPhiCoeff_bdd_and_waveletCoeff_decay_of_holderWith h (hfn_bdd n) hε'
      (hfn_holder n)).2 j k
  have hf_c : ∀ j k, |waveletCoeff ψ f j k| ≤ Kψ * (2 : ℝ) ^ (-(ε' : ℝ) * (j : ℝ)) := fun j k ↦
    (waveletPhiCoeff_bdd_and_waveletCoeff_decay_of_holderWith h hf_bdd hε' hf_holder).2 j k
  have hψ0 := h.isRapidDecay_psi.of_le (Nat.zero_le r)
  have hprod_tend := tendsto_tsum_of_dominated_convergence
    (summable_wavelet_prod_decay hψ0 hKψ0 hε' x) (fun jk ↦ (hpsi_tend jk.1 jk.2).mul_const _)
    (.of_forall fun n jk ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hfn_c n jk.1 jk.2) (abs_nonneg _))
  exact hphi_tsum_tend.add (by
    rw [tsum_wavelet_prod_eq hψ0 hKψ0 hε' hf_c x]
    exact hprod_tend.congr fun n ↦ (tsum_wavelet_prod_eq hψ0 hKψ0 hε' (hfn_c n) x).symm)

/-- **Pointwise wavelet reconstruction of bounded globally Hölder functions**: if $(\varphi, \psi)$
is an $r$-smooth orthonormal wavelet basis ($r \in \mathbb{N}$), and $f : \mathbb{R} \to
\mathbb{R}$ is bounded and globally $\varepsilon$-Hölder continuous with $\varepsilon > 0$, then
$W(\varphi, \psi; C(\varphi, f), c(\psi, f))(x) = f(x)$ for every $x \in \mathbb{R}$. -/
theorem waveletSeries_eq_of_holderWith {φ ψ : ℝ → ℝ} {r : ℕ}
    (h : IsSmoothWaveletBasis φ ψ r) {f : ℝ → ℝ} {B : ℝ}
    (hf_bdd : ∀ x : ℝ, |f x| ≤ B) {C ε : ℝ≥0} (hε : 0 < ε)
    (hf_holder : HolderWith C ε f) (x : ℝ) :
    waveletSeries φ ψ (waveletPhiCoeff φ f) (waveletCoeff ψ f) x = f x := by
  let B₀ : ℝ := max B 0; have hB₀0 : 0 ≤ B₀ := le_max_right B 0
  have hf_bdd' : ∀ y : ℝ, |f y| ≤ B₀ := fun y ↦ (hf_bdd y).trans (le_max_left B 0)
  let ε' : ℝ≥0 := min ε 1; have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  let C' : ℝ≥0 := C + 2 * Real.toNNReal B₀
  have hf_holder' : HolderWith C' ε' f := by
    simpa only [one_mul] using holderWith_of_bdd_mul_lipschitz hB₀0 hf_bdd'
      (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ _ ↦ by simp) hε hf_holder
  let fn : ℕ → ℝ → ℝ := fun n y ↦ max (0 : ℝ) (min (1 : ℝ) (2 - |y - x| / ((n : ℝ) + 1))) * f y
  have hfn_bdd : ∀ n y, |fn n y| ≤ B₀ := fun n y ↦ by
    have h01 := (cutoff_lip x n).1 y; rw [abs_mul, abs_of_nonneg h01.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h01.2).trans (hf_bdd' y)
  have hfn_holder : ∀ n, HolderWith C' ε' (fn n) := fun n ↦ holderWith_of_bdd_mul_lipschitz
    hB₀0 hf_bdd' (cutoff_lip x n).1 (cutoff_lip x n).2.1 hε hf_holder
  have hfn_cont : ∀ n, Continuous (fn n) := fun n ↦ (hfn_holder n).continuous hε'_pos
  have hfn_supp : ∀ n, HasCompactSupport (fn n) := fun n ↦
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := x - 2 * ((n : ℝ) + 1)) (b := x + 2 * ((n : ℝ) + 1))) fun y hy ↦
        (cutoff_lip x n).2.2 y fun h0 ↦ (Function.mem_support.mp hy) (by simp [fn, h0])
  have hfn_recon : ∀ n : ℕ,
      waveletSeries φ ψ (waveletPhiCoeff φ (fn n)) (waveletCoeff ψ (fn n)) x = f x := fun n ↦ by
    have hdec := waveletPhiCoeff_bdd_and_waveletCoeff_decay_of_holderWith h (hfn_bdd n) hε'_pos
      (hfn_holder n)
    exact (waveletSeries_eq_of_memLp_of_decay h.1 (h.isRapidDecay_phi.of_le (Nat.zero_le r))
      (h.isRapidDecay_psi.of_le (Nat.zero_le r)) (hfn_cont n)
      ((hfn_cont n).memLp_of_hasCompactSupport (hfn_supp n)) hε'_pos hdec.1 hdec.2 x).trans
      (by simp [fn])
  have hχ_tend : ∀ y : ℝ, Tendsto (fun n : ℕ ↦ fn n y) atTop (𝓝 (f y)) := fun y ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt |y - x|
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    simp [fn, min_eq_left (by linarith [(div_le_one (by positivity :
      (0 : ℝ) < (n : ℝ) + 1)).mpr (by linarith : |y - x| ≤ (n : ℝ) + 1)] :
      (1 : ℝ) ≤ 2 - |y - x| / ((n : ℝ) + 1))]
  exact tendsto_nhds_unique (tendsto_waveletSeries_cutoff h hf_bdd' hε'_pos hf_holder' hfn_cont
    hfn_bdd hfn_holder hχ_tend x) (tendsto_const_nhds.congr fun n ↦ (hfn_recon n).symm)
end
end PaperLib.MeasureTheory
