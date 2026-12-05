/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ToeplitzDistribution.BlockMatrix
public import PaperLib.Analysis.Matrix.WeylDistribution.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Fourier Uniqueness for Matrix-Valued Symbols and Block Toeplitz Distribution Hypotheses

This module establishes Fourier coefficient uniqueness for matrix-valued interval-integrable
symbols on `[-π, π]`, deduces almost-everywhere identification of adjoint and Hermitian symbols from
asymptotic block-Toeplitz relations, and records the open asymptotic singular-value distribution
hypothesis for multi-block Toeplitz matrices with irrational asymptotic block proportions.

## Main declarations

- `Matrix.ae_eq_zero_of_forall_fourierCoeffMat_eq_zero`
- `Matrix.ae_eq_of_forall_fourierCoeffMat_eq`
- `Matrix.ae_conjTranspose_eq_of_forall_blockToeplitzSymbol_conjTranspose_eq`
- `Matrix.ae_isHermitian_of_forall_blockToeplitzSymbol_isHermitian`
- `Matrix.BlockToeplitzIrrationalProportionHypothesis`,
  `Matrix.blockToeplitzIrrationalProportionHypothesis_def`
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set Topology
open scoped BigOperators Matrix Real Matrix.Norms.L2Operator

namespace Matrix

open PaperLib.Matrix

private lemma neg_pi_lt_pi : -Real.pi < Real.pi := neg_lt_self Real.pi_pos

private lemma neg_pi_le_pi : -Real.pi ≤ Real.pi := neg_pi_lt_pi.le

private lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos

/-- **Fourier uniqueness for matrix-valued symbols on `(-π, π]`**: if `f` is interval-integrable
on `[-π, π]` and all its matrix Fourier coefficients `fourierCoeffMat f k` vanish, then `f = 0`
almost everywhere on `(-π, π]`. -/
theorem ae_eq_zero_of_forall_fourierCoeffMat_eq_zero {s t : ℕ}
    {f : ℝ → Matrix (Fin s) (Fin t) ℂ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi)
    (h : ∀ k : ℤ, fourierCoeffMat f k = 0) :
    f =ᵐ[volume.restrict (Set.Ioc (-Real.pi) Real.pi)] 0 := by
  let T : ℝ := 2 * Real.pi
  have hT : Fact (0 < T) := ⟨two_pi_pos⟩
  have hpiT : -Real.pi + T = Real.pi := by dsimp only [T]; ring
  have hEntry : ∀ (a : Fin s) (b : Fin t),
      (fun θ ↦ f θ a b) =ᵐ[volume.restrict (Set.Ioc (-Real.pi) Real.pi)] 0 := by
    intro a b
    have hf_ab : IntervalIntegrable (fun θ ↦ f θ a b) volume (-Real.pi) Real.pi :=
      (intervalIntegrable_matrix_iff_entry.mp hf) a b
    have hgIoc : MemLp (fun θ ↦ f θ a b) 1
        (volume.restrict (Set.Ioc (-Real.pi) (-Real.pi + T))) := by
      rw [hpiT]
      exact memLp_one_iff_integrable.mpr
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_le_pi).mp hf_ab)
    have hG_int : Integrable (AddCircle.liftIoc T (-Real.pi) (fun θ ↦ f θ a b))
        AddCircle.haarAddCircle :=
      memLp_one_iff_integrable.mp hgIoc.memLp_liftIoc.haarAddCircle
    have hG_coeff :
        ∀ k : ℤ, fourierCoeff (AddCircle.liftIoc T (-Real.pi) (fun θ ↦ f θ a b)) k = 0 := by
      intro k
      rw [fourierCoeff_liftIoc_eq]
      have hk : fourierCoeffMat f k a b = 0 := by rw [h k, Matrix.zero_apply]
      rw [fourierCoeffMat_apply] at hk
      convert hk using 1
      simp only [fourierCoeffOn_eq_integral, hpiT]
    have hG_ae_haar : AddCircle.liftIoc T (-Real.pi) (fun θ ↦ f θ a b) =ᵐ[AddCircle.haarAddCircle]
        0 :=
      hG_int.ae_eq_zero_of_forall_fourierCoeff_eq_zero hG_coeff
    have hG_ae_vol : AddCircle.liftIoc T (-Real.pi) (fun θ ↦ f θ a b) =ᵐ[volume] 0 := by
      rw [Filter.EventuallyEq, ae_iff] at hG_ae_haar ⊢
      rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul,
        hG_ae_haar, mul_zero]
    have h_pull :=
      (AddCircle.measurePreserving_mk T (-Real.pi)).quasiMeasurePreserving.ae hG_ae_vol
    rw [hpiT] at h_pull
    filter_upwards [h_pull, ae_restrict_mem measurableSet_Ioc] with θ hθ_pull hθ_mem
    have hlift : AddCircle.liftIoc T (-Real.pi) (fun θ ↦ f θ a b) ↑θ = f θ a b :=
      AddCircle.liftIoc_coe_apply (by rwa [hpiT])
    simpa [hlift] using hθ_pull
  have h_all : ∀ᵐ θ ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      ∀ (a : Fin s) (b : Fin t), f θ a b = 0 :=
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ hEntry a b
  filter_upwards [h_all] with θ hθ
  ext a b
  exact hθ a b

/-- **Fourier uniqueness for pairs of matrix-valued symbols on `(-π, π]`**: if `f` and `g` are
interval-integrable on `[-π, π]` with identical matrix Fourier coefficients `fourierCoeffMat`,
then `f = g` almost everywhere on `(-π, π]`. -/
theorem ae_eq_of_forall_fourierCoeffMat_eq {s t : ℕ}
    {f g : ℝ → Matrix (Fin s) (Fin t) ℂ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi)
    (hg : IntervalIntegrable g volume (-Real.pi) Real.pi)
    (h : ∀ k : ℤ, fourierCoeffMat f k = fourierCoeffMat g k) :
    f =ᵐ[volume.restrict (Set.Ioc (-Real.pi) Real.pi)] g := by
  have hzero : (f - g) =ᵐ[volume.restrict (Set.Ioc (-Real.pi) Real.pi)] 0 :=
    ae_eq_zero_of_forall_fourierCoeffMat_eq_zero (hf.sub hg) fun k ↦ by
      rw [fourierCoeffMat_sub hf hg k, h k, sub_self]
  filter_upwards [hzero] with θ hθ
  exact sub_eq_zero.mp hθ

/-- **Almost-everywhere symbol identification from block-Toeplitz conjugate transposes**: if
`f, g : ℝ → Matrix (Fin s) (Fin s) ℂ` are interval-integrable on `[-π, π]`, `n₁, n₂ → ∞`, and
eventually `(blockToeplitzSymbol (n₁ k) (n₂ k) f)ᴴ = blockToeplitzSymbol (n₂ k) (n₁ k) g`, then
`(f θ)ᴴ = g θ` for almost every `θ ∈ (-π, π]`. -/
theorem ae_conjTranspose_eq_of_forall_blockToeplitzSymbol_conjTranspose_eq {s : ℕ}
    {f g : ℝ → Matrix (Fin s) (Fin s) ℂ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi)
    (hg : IntervalIntegrable g volume (-Real.pi) Real.pi)
    {n₁ n₂ : ℕ → ℕ} (hn₁ : Tendsto n₁ atTop atTop) (hn₂ : Tendsto n₂ atTop atTop)
    (h : ∀ᶠ k in atTop,
      (blockToeplitzSymbol (n₁ k) (n₂ k) f)ᴴ = blockToeplitzSymbol (n₂ k) (n₁ k) g) :
    ∀ᵐ θ ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (f θ)ᴴ = g θ := by
  have hfH : IntervalIntegrable (fun θ ↦ (f θ)ᴴ) volume (-Real.pi) Real.pi := by
    rw [intervalIntegrable_matrix_iff_entry]
    intro a b
    have hba := (intervalIntegrable_matrix_iff_entry.mp hf) b a
    have hc : IntervalIntegrable (fun θ ↦ Complex.conjCLE.toContinuousLinearMap (f θ b a))
        volume (-Real.pi) Real.pi :=
      ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp hba.1,
        Complex.conjCLE.toContinuousLinearMap.integrable_comp hba.2⟩
    simpa [Matrix.conjTranspose_apply] using hc
  refine ae_eq_of_forall_fourierCoeffMat_eq hfH hg fun m ↦ ?_
  have h_large : ∀ᶠ k in atTop,
      (blockToeplitzSymbol (n₁ k) (n₂ k) f)ᴴ = blockToeplitzSymbol (n₂ k) (n₁ k) g ∧
        m.natAbs < n₁ k ∧ m.natAbs < n₂ k :=
    h.and ((hn₁.eventually_gt_atTop m.natAbs).and (hn₂.eventually_gt_atTop m.natAbs))
  obtain ⟨k, hk_eq, hk₁, hk₂⟩ := h_large.exists
  rw [conjTranspose_blockToeplitzSymbol] at hk_eq
  ext a b
  rcases le_total 0 m with hm | hm
  · lift m to ℕ using hm with r
    have hr₂ : r < n₂ k := by simpa using hk₂
    have h0₁ : 0 < n₁ k := Nat.zero_lt_of_lt hk₁
    have hent := congr_fun (congr_fun hk_eq (⟨r, hr₂⟩, a)) (⟨0, h0₁⟩, b)
    simpa [blockToeplitzSymbol_apply] using hent
  · have hneg : 0 ≤ -m := neg_nonneg.mpr hm
    lift -m to ℕ using hneg with r hr
    have hr₁ : r < n₁ k := by
      have : r = m.natAbs := by omega
      rwa [this]
    have h0₂ : 0 < n₂ k := Nat.zero_lt_of_lt hk₂
    have hent := congr_fun (congr_fun hk_eq (⟨0, h0₂⟩, a)) (⟨r, hr₁⟩, b)
    have hidx : ((0 : ℤ) - (r : ℤ)) = m := by omega
    simpa [blockToeplitzSymbol_apply, hidx] using hent

/-- **Almost-everywhere Hermitianness from block-Toeplitz Hermitianness**: if `f` is
interval-integrable on `[-π, π]`, `n → ∞`, and `blockToeplitzSymbol (n k) (n k) f` is eventually
Hermitian, then `f θ` is Hermitian for almost every `θ ∈ (-π, π]`. -/
theorem ae_isHermitian_of_forall_blockToeplitzSymbol_isHermitian {s : ℕ}
    {f : ℝ → Matrix (Fin s) (Fin s) ℂ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (h : ∀ᶠ k in atTop, (blockToeplitzSymbol (n k) (n k) f).IsHermitian) :
    ∀ᵐ θ ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (f θ).IsHermitian :=
  ae_conjTranspose_eq_of_forall_blockToeplitzSymbol_conjTranspose_eq hf hf hn hn h

/-- **Open conjecture predicate on multi-block Toeplitz matrices with irrational proportions**:
for any `ν ≥ 2`, block dimension sequences `n k i` with `∑ i, n k i → ∞`, `n k i > 0` eventually,
and `n k i / (∑ j, n k j) → c i > 0` (`∑ i, c i = 1`), and any scalar symbols
`f i j : ℝ → Matrix (Fin 1) (Fin 1) ℂ` interval-integrable on `[-π, π]`, the assembled
multi-block Toeplitz matrix sequence admits an `a.e.` strongly measurable univariate singular-value
distribution symbol `φ` on `[0, 1]`. -/
@[expose] def BlockToeplitzIrrationalProportionHypothesis : Prop :=
  ∀ (ν : ℕ), 2 ≤ ν →
  ∀ (n : ℕ → Fin ν → ℕ),
    Tendsto (fun k ↦ ∑ i : Fin ν, n k i) atTop atTop →
    (∀ᶠ k in atTop, ∀ i : Fin ν, 0 < n k i) →
  ∀ (c : Fin ν → ℝ), (∀ i : Fin ν, 0 < c i) → (∑ i : Fin ν, c i = 1) →
    (∀ i : Fin ν, Tendsto (fun k ↦ (n k i : ℝ) / ((∑ j : Fin ν, n k j : ℕ) : ℝ))
      atTop (𝓝 (c i))) →
  ∀ (f : Fin ν → Fin ν → ℝ → Matrix (Fin 1) (Fin 1) ℂ),
    (∀ i j : Fin ν, IntervalIntegrable (f i j) volume (-Real.pi) Real.pi) →
    ∃ (φ : ℝ → Matrix (Fin 1) (Fin 1) ℂ),
      AEStronglyMeasurable φ (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      IsWeylSingularValueDist
        (fun k ↦ Matrix.of fun (p : (i : Fin ν) × Fin (n k i))
            (q : (j : Fin ν) × Fin (n k j)) ↦
          blockToeplitzSymbol (n k p.1) (n k q.1) (f p.1 q.1) (p.2, 0) (q.2, 0))
        volume (Set.Icc (0 : ℝ) 1) φ

/-- Definitional expansion of `Matrix.BlockToeplitzIrrationalProportionHypothesis`. -/
theorem blockToeplitzIrrationalProportionHypothesis_def :
    BlockToeplitzIrrationalProportionHypothesis ↔
      (∀ (ν : ℕ), 2 ≤ ν →
      ∀ (n : ℕ → Fin ν → ℕ),
        Tendsto (fun k ↦ ∑ i : Fin ν, n k i) atTop atTop →
        (∀ᶠ k in atTop, ∀ i : Fin ν, 0 < n k i) →
      ∀ (c : Fin ν → ℝ), (∀ i : Fin ν, 0 < c i) → (∑ i : Fin ν, c i = 1) →
        (∀ i : Fin ν, Tendsto (fun k ↦ (n k i : ℝ) / ((∑ j : Fin ν, n k j : ℕ) : ℝ))
          atTop (𝓝 (c i))) →
      ∀ (f : Fin ν → Fin ν → ℝ → Matrix (Fin 1) (Fin 1) ℂ),
        (∀ i j : Fin ν, IntervalIntegrable (f i j) volume (-Real.pi) Real.pi) →
        ∃ (φ : ℝ → Matrix (Fin 1) (Fin 1) ℂ),
          AEStronglyMeasurable φ (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
          IsWeylSingularValueDist
            (fun k ↦ Matrix.of fun (p : (i : Fin ν) × Fin (n k i))
                (q : (j : Fin ν) × Fin (n k j)) ↦
              blockToeplitzSymbol (n k p.1) (n k q.1) (f p.1 q.1) (p.2, 0) (q.2, 0))
            volume (Set.Icc (0 : ℝ) 1) φ) := Iff.rfl

end Matrix
