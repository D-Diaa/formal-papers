/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.FractionalShift
public import PaperLib.Analysis.PolyhedralSteklovRegularity.ChartShift

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.Localization
import TauCeti.Analysis.Sobolev.LipschitzDomain.PartitionOfUnity
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Savaré's `H^{1+s}` Shift Estimate for Steklov Eigenfunctions on Bounded Lipschitz Domains

This module proves Pillar 1 (`TauCeti.exists_savare_steklov_shift`): on any bounded Lipschitz
domain `\Omega \subset \mathbb{R} \times E` (`\dim E \ge 1`), every Steklov eigenfunction
`u \in H^1(\Omega)` with eigenvalue `\sigma` satisfies the Savaré fractional shift regularity
`u \in H^{1+s}(\Omega)` and `\|u\|_{H^{1+s}(\Omega)} \le C_s (1 + \sigma) \|u\|_{H^1(\Omega)}`
for every `0 < s < 1/4`.

## Proof architecture

1. `exists_interior_cutoff_shift_bound`: interior difference-quotient estimate for `\psi_0 u`
   (`\mathrm{tsupport} \psi_0 \subset \Omega`), using weak harmonicity against
   `\psi_0 D \in H^1_0(\Omega)` and `abs_setIntegral_inner_sub_translate_le`.
2. `exists_boundary_chart_shift_bound`: boundary chart Savaré shift estimate via
   `exists_boundary_chart_cone_shift_bound` (from `ChartShift`) and the cone-to-all-directions
   triangle inequality.
3. `exists_savare_steklov_shift`: partition of unity via
   `Set.IsLipschitzDomainWith.exists_contDiff_partitionOfUnity` plus
   `slobodeckij_lintegral_le_of_shift_bound` with `\alpha = 1/2`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

open PaperLib

namespace TauCeti

section SavareSteklovShift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Shift integration by parts on `ℝ^d`: `∫ ⟪F, ∇(τ_h w₀ - w₀)⟫ = ∫ ⟪F(· - h) - F, ∇ w₀⟫`. -/
private lemma shift_ibp_top
    {F : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hF : MemLp F 2 volume)
    (w₀ : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2) (h : WithLp 2 (ℝ × E)) :
    let τw₀ := W1p.translate (mapsTo_univ (· + h) (⊤ : Opens (WithLp 2 (ℝ × E)))) w₀
    ∫ x : WithLp 2 (ℝ × E), ⟪F x, W1p.gradient (τw₀ - w₀) x⟫_ℝ ∂volume =
      ∫ x in (Set.univ : Set (WithLp 2 (ℝ × E))),
        ⟪F (x - h) - F x, W1p.gradient w₀ x⟫_ℝ ∂volume := by
  intro τw₀
  rw [Measure.restrict_univ]
  have hgw : MemLp (W1p.gradient w₀) 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.gradient w₀)
  have hgtw : MemLp (fun x ↦ W1p.gradient w₀ (x + h)) 2 volume :=
    hgw.comp_measurePreserving (measurePreserving_add_right volume h)
  have hD_ae : W1p.gradient (τw₀ - w₀) =ᵐ[volume]
      fun x ↦ W1p.gradient w₀ (x + h) - W1p.gradient w₀ x := by
    rw [W1p.gradient_sub]
    have h1 := Lp.coeFn_sub (W1p.gradient τw₀) (W1p.gradient w₀)
    simp only [Opens.coe_top, Measure.restrict_univ] at h1
    have h2 := W1p.gradient_translate_ae (mapsTo_univ (· + h) (⊤ : Opens (WithLp 2 (ℝ × E)))) w₀
    simp only [Opens.coe_top, Measure.restrict_univ] at h2
    filter_upwards [h1, h2] with x hsub ht
    rw [hsub, Pi.sub_apply, ht]
  have hcongr : ∫ x : WithLp 2 (ℝ × E), ⟪F x, W1p.gradient (τw₀ - w₀) x⟫_ℝ ∂volume =
      ∫ x : WithLp 2 (ℝ × E), ⟪F x, W1p.gradient w₀ (x + h) - W1p.gradient w₀ x⟫_ℝ ∂volume :=
    integral_congr_ae (hD_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  rw [hcongr]
  have hi1 : Integrable (fun x ↦ ⟪F x, W1p.gradient w₀ (x + h)⟫_ℝ) volume :=
    hF.integrable_inner hgtw
  have hi2 : Integrable (fun x ↦ ⟪F x, W1p.gradient w₀ x⟫_ℝ) volume :=
    hF.integrable_inner hgw
  have hsub_int : ∫ x : WithLp 2 (ℝ × E), ⟪F x, W1p.gradient w₀ (x + h) - W1p.gradient w₀ x⟫_ℝ
      ∂volume =
      (∫ x : WithLp 2 (ℝ × E), ⟪F x, W1p.gradient w₀ (x + h)⟫_ℝ ∂volume) -
      (∫ x : WithLp 2 (ℝ × E), ⟪F x, W1p.gradient w₀ x⟫_ℝ ∂volume) := by
    simp_rw [inner_sub_right]; exact integral_sub hi1 hi2
  rw [hsub_int]
  have hchg : ∫ x : WithLp 2 (ℝ × E), ⟪F x, W1p.gradient w₀ (x + h)⟫_ℝ ∂volume =
      ∫ x : WithLp 2 (ℝ × E), ⟪F (x - h), W1p.gradient w₀ x⟫_ℝ ∂volume := by
    have := (measurePreserving_sub_right (volume : Measure (WithLp 2 (ℝ × E))) h).integral_comp
      (MeasurableEquiv.subRight h).measurableEmbedding
      (fun y ↦ ⟪F y, W1p.gradient w₀ (y + h)⟫_ℝ)
    simpa [sub_add_cancel] using this.symm
  rw [hchg]
  have hi1' : Integrable (fun x ↦ ⟪F (x - h), W1p.gradient w₀ x⟫_ℝ) volume :=
    (hF.comp_measurePreserving (measurePreserving_sub_right volume h)).integrable_inner hgw
  rw [← integral_sub hi1' hi2]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ (inner_sub_left _ _ _).symm)

/-- Rewriting the interior cutoff Term 3 pairing on `Ω` as a whole-space pairing against the
extended vector field `F_ext x = (T u)(x) • ∇ψ₀(x)` and verifying `F_ext ∈ L²(ℝ^d)`. -/
private lemma interior_cutoff_ext_eq
    {Ω : Opens (WithLp 2 (ℝ × E))}
    {ψ₀ : WithLp 2 (ℝ × E) → ℝ} (hψ₀ : ContDiff ℝ ∞ ψ₀)
    (hψ₀_sub : tsupport ψ₀ ⊆ (Ω : Set (WithLp 2 (ℝ × E))))
    {M : ℝ} (hg₀M : ∀ x, ‖∇ ψ₀ x‖ ≤ M)
    (T : W1p volume Ω 2 →L[ℝ] W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2)
    (hT : (W1p.restrictL le_top).comp T = ContinuousLinearMap.id ℝ _)
    (u : W1p volume Ω 2) (D : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2) :
    (∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        ⟪W1p.value u x • ∇ ψ₀ x,
          W1p.gradient (W1p.restrictL (le_top : Ω ≤ ⊤) D) x⟫_ℝ ∂volume =
      ∫ x : WithLp 2 (ℝ × E),
        ⟪W1p.value (T u) x • ∇ ψ₀ x, W1p.gradient D x⟫_ℝ ∂volume) ∧
      MemLp (fun x ↦ W1p.value (T u) x • ∇ ψ₀ x) 2 volume := by
  have hres_Tu : W1p.value (T u) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] W1p.value u := by
    have hres_u : W1p.restrictL le_top (T u) = u := by
      simpa using congrArg (fun f : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 ↦ f u) hT
    exact (W1p.value_restrictL_ae le_top (T u)).symm.trans (by rw [hres_u])
  refine ⟨?_, ?_⟩
  · rw [← integral_indicator Ω.isOpen.measurableSet]
    have hae_Ω := (ae_restrict_iff' Ω.isOpen.measurableSet).1 hres_Tu
    have hae_V := (ae_restrict_iff' Ω.isOpen.measurableSet).1 (W1p.gradient_restrictL_ae le_top D)
    refine integral_congr_ae ?_
    filter_upwards [hae_Ω, hae_V] with x hxTu hxV
    by_cases hxΩ : x ∈ (Ω : Set (WithLp 2 (ℝ × E)))
    · simp only [indicator_of_mem hxΩ, hxTu hxΩ, hxV hxΩ]
    · have hnot : x ∉ tsupport ψ₀ := fun hmem ↦ hxΩ (hψ₀_sub hmem)
      simp only [indicator_of_notMem hxΩ, gradient, fderiv_of_notMem_tsupport ℝ hnot,
        map_zero, smul_zero, inner_zero_left]
  · have hTu_mem : MemLp (W1p.value (T u)) 2 volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.value (T u))
    exact hTu_mem.of_le_mul (c := M)
      (hTu_mem.aestronglyMeasurable.smul
        (hψ₀.continuous_gradient (by simp)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hg₀M x) (norm_nonneg _))

/-- Bound on Term 3 of the interior cutoff commutator via translation on `\mathbb{R}^d` and
`abs_setIntegral_inner_sub_translate_le`. -/
private lemma interior_cutoff_term3_bound
    {Ω : Opens (WithLp 2 (ℝ × E))}
    {ψ₀ : WithLp 2 (ℝ × E) → ℝ} (hψ₀ : ContDiff ℝ ∞ ψ₀)
    (hψ₀_sub : tsupport ψ₀ ⊆ (Ω : Set (WithLp 2 (ℝ × E))))
    {M : ℝ} (hg₀M : ∀ x, ‖∇ ψ₀ x‖ ≤ M)
    (T : W1p volume Ω 2 →L[ℝ] W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2)
    (hT : (W1p.restrictL le_top).comp T = ContinuousLinearMap.id ℝ _)
    (b : OrthonormalBasis (Fin (finrank ℝ (WithLp 2 (ℝ × E)))) ℝ (WithLp 2 (ℝ × E)))
    {Mgi : Fin (finrank ℝ (WithLp 2 (ℝ × E))) → ℝ} (hMgi : ∀ i, 0 ≤ Mgi i)
    (hMgi_v : ∀ i y, |⟪b i, ∇ ψ₀ y⟫_ℝ| ≤ Mgi i)
    (hMgi_g : ∀ i y, ‖∇ (fun y ↦ ⟪b i, ∇ ψ₀ y⟫_ℝ) y‖ ≤ Mgi i)
    (u : W1p volume Ω 2) (h : WithLp 2 (ℝ × E))
    (w₀ : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2) (hw₀_norm : ‖w₀‖ ≤ 2 * M * ‖u‖) :
    let D := W1p.translate (mapsTo_univ (· + h) (⊤ : Opens (WithLp 2 (ℝ × E)))) w₀ - w₀
    |∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        ⟪W1p.value u x • ∇ ψ₀ x,
          W1p.gradient (W1p.restrictL (le_top : Ω ≤ ⊤) D) x⟫_ℝ ∂volume| ≤
      (2 * (∑ i, Mgi i) * ‖T‖) * (2 * M) * ‖h‖ * ‖u‖ ^ 2 := by
  intro D
  have hMg : 0 ≤ ∑ i : Fin (finrank ℝ (WithLp 2 (ℝ × E))), Mgi i :=
    Finset.sum_nonneg fun i _ ↦ hMgi i
  have hgrad_coord_smooth (i : Fin (finrank ℝ (WithLp 2 (ℝ × E)))) :
      ContDiff ℝ ∞ (fun y : WithLp 2 (ℝ × E) ↦ ⟪b i, ∇ ψ₀ y⟫_ℝ) :=
    ContDiff.inner ℝ contDiff_const (hψ₀.gradient_right (by simp))
  let F_ext : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun x ↦ W1p.value (T u) x • ∇ ψ₀ x
  let fi : Fin (finrank ℝ (WithLp 2 (ℝ × E))) →
      W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 := fun i ↦
    W1p.contDiffSMul (fun y ↦ ⟪b i, ∇ ψ₀ y⟫_ℝ) (hgrad_coord_smooth i) (hMgi i)
      (fun y _ ↦ hMgi_v i y) (fun y _ ↦ hMgi_g i y) (T u)
  have hfi_ae (i : Fin (finrank ℝ (WithLp 2 (ℝ × E)))) :
      W1p.value (fi i) =ᵐ[volume] fun x ↦ ⟪b i, F_ext x⟫_ℝ := by
    have hv := W1p.value_contDiffSMul_ae (hgrad_coord_smooth i) (hMgi i)
      (fun y _ ↦ hMgi_v i y) (fun y _ ↦ hMgi_g i y) (T u)
    simp only [Opens.coe_top, Measure.restrict_univ] at hv
    exact hv.mono fun x hx ↦ by
      dsimp only [F_ext]; rw [hx, smul_eq_mul, inner_smul_right, mul_comm]
  have hfi_grad (i : Fin (finrank ℝ (WithLp 2 (ℝ × E)))) :
      ‖W1p.gradient (fi i)‖ ≤ 2 * Mgi i * ‖T‖ * ‖u‖ := by
    calc ‖W1p.gradient (fi i)‖ ≤ ‖fi i‖ := W1p.norm_gradient_le _
      _ ≤ 2 * Mgi i * ‖T u‖ := W1p.norm_contDiffSMul_le _ _ _ _ _
      _ ≤ 2 * Mgi i * (‖T‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (T.le_opNorm u) (mul_nonneg zero_le_two (hMgi i))
      _ = 2 * Mgi i * ‖T‖ * ‖u‖ := by ring
  obtain ⟨heq_top, hF_mem⟩ := interior_cutoff_ext_eq hψ₀ hψ₀_sub hg₀M T hT u D
  have hgw_mem : MemLp (W1p.gradient w₀) 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.gradient w₀)
  have hchain :
      |∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        ⟪W1p.value u x • ∇ ψ₀ x,
          W1p.gradient (W1p.restrictL (le_top : Ω ≤ ⊤) D) x⟫_ℝ ∂volume| =
      |∫ x in (Set.univ : Set (WithLp 2 (ℝ × E))),
        ⟪F_ext (x - h) - F_ext x, W1p.gradient w₀ x⟫_ℝ ∂volume| :=
    congrArg abs (heq_top.trans (shift_ibp_top hF_mem w₀ h))
  have hbd := abs_setIntegral_inner_sub_translate_le
    (A := (Set.univ : Set (WithLp 2 (ℝ × E)))) b hF_mem
    (by simpa only [Measure.restrict_univ] using hgw_mem) fi hfi_ae h
  have hgw_sqrt :
      Real.sqrt (∫ x in (Set.univ : Set (WithLp 2 (ℝ × E))), ‖W1p.gradient w₀ x‖ ^ 2 ∂volume) =
      ‖W1p.gradient w₀‖ := by
    have hsq : ∫ x : WithLp 2 (ℝ × E), ‖W1p.gradient w₀ x‖ ^ 2 ∂volume = ‖W1p.gradient w₀‖ ^ 2 := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        W1p.integral_norm_gradient_sq_eq_norm_gradient_sq w₀
    rw [Measure.restrict_univ, hsq, Real.sqrt_sq (norm_nonneg _)]
  have hsum_le : ∑ i : Fin (finrank ℝ (WithLp 2 (ℝ × E))), ‖W1p.gradient (fi i)‖ ≤
      2 * (∑ i, Mgi i) * ‖T‖ * ‖u‖ := by
    calc ∑ i : Fin (finrank ℝ (WithLp 2 (ℝ × E))), ‖W1p.gradient (fi i)‖
        ≤ ∑ i : Fin (finrank ℝ (WithLp 2 (ℝ × E))), 2 * Mgi i * ‖T‖ * ‖u‖ :=
          Finset.sum_le_sum fun i _ ↦ hfi_grad i
      _ = 2 * (∑ i, Mgi i) * ‖T‖ * ‖u‖ := by simp only [Finset.mul_sum, Finset.sum_mul]
  have hbd' :
      |∫ x in (Set.univ : Set (WithLp 2 (ℝ × E))),
        ⟪F_ext (x - h) - F_ext x, W1p.gradient w₀ x⟫_ℝ ∂volume| ≤
      ‖h‖ * (∑ i : Fin (finrank ℝ (WithLp 2 (ℝ × E))), ‖W1p.gradient (fi i)‖) *
        ‖W1p.gradient w₀‖ := hgw_sqrt ▸ hbd
  have hnum : ‖h‖ * (∑ i : Fin (finrank ℝ (WithLp 2 (ℝ × E))), ‖W1p.gradient (fi i)‖) *
      ‖W1p.gradient w₀‖ ≤ (2 * (∑ i, Mgi i) * ‖T‖) * (2 * M) * ‖h‖ * ‖u‖ ^ 2 := by
    have h1 : ‖h‖ * (∑ i : Fin (finrank ℝ (WithLp 2 (ℝ × E))), ‖W1p.gradient (fi i)‖) ≤
        ‖h‖ * (2 * (∑ i, Mgi i) * ‖T‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_left hsum_le (norm_nonneg h)
    have h2 : 0 ≤ ‖h‖ * (2 * (∑ i, Mgi i) * ‖T‖ * ‖u‖) := by positivity
    calc ‖h‖ * (∑ i : Fin (finrank ℝ (WithLp 2 (ℝ × E))), ‖W1p.gradient (fi i)‖) *
            ‖W1p.gradient w₀‖
        ≤ ‖h‖ * (2 * (∑ i, Mgi i) * ‖T‖ * ‖u‖) * (2 * M * ‖u‖) :=
          mul_le_mul h1 ((W1p.norm_gradient_le w₀).trans hw₀_norm) (norm_nonneg _) h2
      _ = (2 * (∑ i, Mgi i) * ‖T‖) * (2 * M) * ‖h‖ * ‖u‖ ^ 2 := by ring
  exact hchain.le.trans (hbd'.trans hnum)

/-- Translation identity for a globally supported `W1p volume ⊤ 2` function `w₀`:
`‖∇(τ_h w₀ - w₀)‖² = -2 ⟪∇w₀, ∇(τ_h w₀ - w₀)⟫` and `‖τ_h w₀ - w₀‖_{L²} ≤ ‖h‖ · ‖w₀‖`. -/
private lemma interior_cutoff_translate_grad_sq
    (w₀ : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2) (h : WithLp 2 (ℝ × E)) :
    let X := WithLp 2 (ℝ × E)
    let τw₀ : W1p volume (⊤ : Opens X) 2 := W1p.translate (mapsTo_univ (· + h) (⊤ : Opens X)) w₀
    let D : W1p volume (⊤ : Opens X) 2 := τw₀ - w₀
    ‖W1p.value D‖ ≤ ‖h‖ * ‖w₀‖ ∧
      ‖W1p.gradient D‖ ^ 2 = -2 * ⟪W1p.gradient w₀, W1p.gradient D⟫_ℝ := by
  intro X τw₀ D
  have hD_val_le : ‖W1p.value D‖ ≤ ‖h‖ * ‖w₀‖ := by
    have hres_self : W1p.restrictL (le_rfl : (⊤ : Opens X) ≤ ⊤) w₀ = w₀ :=
      W1p.ext_value (Lp.ext (W1p.value_restrictL_ae le_rfl w₀))
    have hq_eq : D =
        W1p.differenceQuotient le_rfl h 1 (mapsTo_univ (· + (1 : ℝ) • h) (⊤ : Opens X)) w₀ := by
      simp [D, τw₀, W1p.differenceQuotient_def, hres_self]
    have hq := hq_eq ▸ W1p.norm_value_differenceQuotient_le ENNReal.ofNat_ne_top h 1 w₀
    exact hq.trans (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le w₀) (norm_nonneg h))
  have hnorm_τ : ‖W1p.gradient τw₀‖ ^ 2 = ‖W1p.gradient w₀‖ ^ 2 := by
    have h1 : ∫ x : X, ‖W1p.gradient τw₀ x‖ ^ 2 ∂volume = ‖W1p.gradient τw₀‖ ^ 2 := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        W1p.integral_norm_gradient_sq_eq_norm_gradient_sq τw₀
    have h2 : ∫ x : X, ‖W1p.gradient w₀ x‖ ^ 2 ∂volume = ‖W1p.gradient w₀‖ ^ 2 := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        W1p.integral_norm_gradient_sq_eq_norm_gradient_sq w₀
    rw [← h1, ← h2]
    have hcong : ∫ x : X, ‖W1p.gradient τw₀ x‖ ^ 2 ∂volume =
        ∫ x : X, ‖W1p.gradient w₀ (x + h)‖ ^ 2 ∂volume := by
      have ht : W1p.gradient τw₀ =ᵐ[volume] fun x ↦ W1p.gradient w₀ (x + h) := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          W1p.gradient_translate_ae (mapsTo_univ (· + h) (⊤ : Opens X)) w₀
      refine integral_congr_ae ?_
      filter_upwards [ht] with x hx
      rw [hx]
    rw [hcong]
    exact (measurePreserving_add_right (volume : Measure X) h).integral_comp
      (MeasurableEquiv.addRight h).measurableEmbedding (fun x ↦ ‖W1p.gradient w₀ x‖ ^ 2)
  have hD_grad_sq : ‖W1p.gradient D‖ ^ 2 = -2 * ⟪W1p.gradient w₀, W1p.gradient D⟫_ℝ := by
    have hgrad_D : W1p.gradient D = W1p.gradient τw₀ - W1p.gradient w₀ := W1p.gradient_sub τw₀ w₀
    rw [hgrad_D, norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hnorm_τ,
      real_inner_comm (W1p.gradient τw₀) (W1p.gradient w₀)]
    ring
  exact ⟨hD_val_le, hD_grad_sq⟩

/-- Product-rule inner-product decomposition and `term2` estimate for an interior cutoff `ψ₀`. -/
private lemma interior_cutoff_inner_decomp
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {ψ₀ : WithLp 2 (ℝ × E) → ℝ} (hψ₀ : ContDiff ℝ ∞ ψ₀)
    (hψ₀_cpt : HasCompactSupport ψ₀) (hψ₀_sub : tsupport ψ₀ ⊆ (Ω : Set (WithLp 2 (ℝ × E))))
    {M : ℝ} (hM : 0 ≤ M) (hψ₀M : ∀ x, |ψ₀ x| ≤ M) (hg₀M : ∀ x, ‖∇ ψ₀ x‖ ≤ M)
    {σ : ℝ} {u : W1p volume Ω 2} (hu : IsSteklovEigenfunction hΩ hb σ u)
    (D : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2)
    {rD : ℝ} (hD_val : ‖W1p.value D‖ ≤ rD) :
    let X := WithLp 2 (ℝ × E)
    let w₀ : W1p volume (⊤ : Opens X) 2 :=
      W1p.localizeL le_top ψ₀ hψ₀ hM (fun x _ ↦ hψ₀M x) (fun x _ ↦ hg₀M x)
        (fun _ hx ↦ hψ₀_sub hx.2) u
    let V : W1p volume Ω 2 := W1p.restrictL (le_top : Ω ≤ ⊤) D;
    -2 * ⟪W1p.gradient w₀, W1p.gradient D⟫_ℝ ≤
      2 * (M * ‖u‖ * rD) +
      2 * |∫ x in (Ω : Set X), ⟪W1p.value u x • ∇ ψ₀ x, W1p.gradient V x⟫_ℝ ∂volume| := by
  intro X w₀ V
  let v₀ : W1p volume Ω 2 :=
    W1p.contDiffSMul ψ₀ hψ₀ hM (fun x _ ↦ hψ₀M x) (fun x _ ↦ hg₀M x) u
  have hw₀_res : W1p.restrictL (le_top : Ω ≤ ⊤) w₀ = v₀ :=
    W1p.restrictL_localizeL le_top hψ₀ hM _ _ _ u
  let ψ₀V : W1p volume Ω 2 :=
    W1p.contDiffSMul ψ₀ hψ₀ hM (fun x _ ↦ hψ₀M x) (fun x _ ↦ hg₀M x) V
  have hharm : ⟪W1p.gradient u, W1p.gradient ψ₀V⟫_ℝ = 0 := by
    have hψ₀V_zero : ψ₀V ∈ w1p0Submodule volume Ω 2 :=
      W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport ENNReal.ofNat_ne_top hψ₀ hM
        (fun x _ ↦ hψ₀M x) (fun x _ ↦ hg₀M x) hψ₀_cpt hψ₀_sub V
    have htr0 : W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb ψ₀V = 0 :=
      (W1p.mem_w1p0Submodule_iff_frontierTrace_eq_zero ENNReal.ofNat_ne_top hΩ hb ψ₀V).1 hψ₀V_zero
    rw [((isSteklovEigenfunction_iff hΩ hb σ u).1 hu).2 ψ₀V, htr0, inner_zero_right, mul_zero]
  have hinner_top_eq_Ω :
      ⟪W1p.gradient w₀, W1p.gradient D⟫_ℝ = ⟪W1p.gradient v₀, W1p.gradient V⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    simp only [Opens.coe_top, Measure.restrict_univ]
    have hgw₀ : W1p.gradient w₀ =ᵐ[volume]
        (Ω : Set X).indicator (fun x ↦ ψ₀ x • W1p.gradient u x + W1p.value u x • ∇ ψ₀ x) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        W1p.gradient_localizeL_ae le_top hψ₀ hM (fun x _ ↦ hψ₀M x) (fun x _ ↦ hg₀M x)
          (fun _ hx ↦ hψ₀_sub hx.2) u
    have h1 : ∫ x : X, ⟪W1p.gradient w₀ x, W1p.gradient D x⟫_ℝ ∂volume =
        ∫ x in (Ω : Set X), ⟪W1p.gradient w₀ x, W1p.gradient D x⟫_ℝ ∂volume := by
      rw [← integral_indicator Ω.isOpen.measurableSet]
      refine integral_congr_ae (hgw₀.mono fun x hx ↦ ?_)
      by_cases hxΩ : x ∈ (Ω : Set X)
      · simp [indicator_of_mem hxΩ]
      · simp [indicator_of_notMem hxΩ, hx]
    rw [h1]
    refine setIntegral_congr_ae Ω.isOpen.measurableSet ?_
    have hres_w₀ := (ae_restrict_iff' Ω.isOpen.measurableSet).1
      (hw₀_res ▸ W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) w₀)
    have hres_D := (ae_restrict_iff' Ω.isOpen.measurableSet).1
      (W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) D)
    filter_upwards [hres_w₀, hres_D] with x hx1 hx2 hxΩ
    rw [hx1 hxΩ, hx2 hxΩ]
  have hprod_id :
      ⟪W1p.gradient v₀, W1p.gradient V⟫_ℝ =
        ⟪W1p.gradient u, W1p.gradient ψ₀V⟫_ℝ -
          ∫ x in (Ω : Set X), ⟪W1p.gradient u x, W1p.value V x • ∇ ψ₀ x⟫_ℝ ∂volume +
          ∫ x in (Ω : Set X), ⟪W1p.value u x • ∇ ψ₀ x, W1p.gradient V x⟫_ℝ ∂volume := by
    rw [L2.inner_def, L2.inner_def]
    have h1 : IntegrableOn (fun x ↦ ⟪W1p.gradient u x, W1p.gradient ψ₀V x⟫_ℝ) (Ω : Set X) volume :=
      L2.integrable_inner _ _
    have h2 : IntegrableOn (fun x ↦ ⟪W1p.gradient u x, W1p.value V x • ∇ ψ₀ x⟫_ℝ)
        (Ω : Set X) volume := by
      have hmem : MemLp (fun x ↦ W1p.value V x • ∇ ψ₀ x) 2 (volume.restrict (Ω : Set X)) :=
        (Lp.memLp (W1p.value V)).of_le_mul (c := M)
          ((Lp.aestronglyMeasurable (W1p.value V)).smul
            (hψ₀.continuous_gradient (by simp)).aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [norm_smul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hg₀M x) (norm_nonneg _))
      exact (Lp.memLp (W1p.gradient u)).integrable_inner hmem
    have h3 : IntegrableOn (fun x ↦ ⟪W1p.value u x • ∇ ψ₀ x, W1p.gradient V x⟫_ℝ)
        (Ω : Set X) volume := by
      have hmem : MemLp (fun x ↦ W1p.value u x • ∇ ψ₀ x) 2 (volume.restrict (Ω : Set X)) :=
        (Lp.memLp (W1p.value u)).of_le_mul (c := M)
          ((Lp.aestronglyMeasurable (W1p.value u)).smul
            (hψ₀.continuous_gradient (by simp)).aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [norm_smul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hg₀M x) (norm_nonneg _))
      exact hmem.integrable_inner (Lp.memLp (W1p.gradient V))
    have h12 : IntegrableOn
        (fun x ↦ ⟪W1p.gradient u x, W1p.gradient ψ₀V x⟫_ℝ -
          ⟪W1p.gradient u x, W1p.value V x • ∇ ψ₀ x⟫_ℝ) (Ω : Set X) volume := h1.sub h2
    rw [← integral_sub h1 h2, ← integral_add h12 h3]
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_contDiffSMul_ae hψ₀ hM (fun x _ ↦ hψ₀M x) (fun x _ ↦ hg₀M x) u,
      W1p.gradient_contDiffSMul_ae hψ₀ hM (fun x _ ↦ hψ₀M x) (fun x _ ↦ hg₀M x) V] with x hxv hxV
    rw [hxv, hxV, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]; ring
  have hterm2 :
      |∫ x in (Ω : Set X), ⟪W1p.gradient u x, W1p.value V x • ∇ ψ₀ x⟫_ℝ ∂volume| ≤
        M * ‖u‖ * rD := by
    have hV_le : ‖W1p.value V‖ ≤ ‖W1p.value D‖ := norm_value_restrictL_le (le_top : Ω ≤ ⊤) D
    have hpt : ∀ x : X, ‖⟪W1p.gradient u x, W1p.value V x • ∇ ψ₀ x⟫_ℝ‖ ≤
        M * (‖W1p.gradient u x‖ * ‖W1p.value V x‖) := fun x ↦ by
      rw [Real.norm_eq_abs, inner_smul_right, abs_mul]
      calc |W1p.value V x| * |⟪W1p.gradient u x, ∇ ψ₀ x⟫_ℝ|
          ≤ |W1p.value V x| * (‖W1p.gradient u x‖ * ‖∇ ψ₀ x‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
        _ ≤ |W1p.value V x| * (‖W1p.gradient u x‖ * M) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hg₀M x) (norm_nonneg _)) (abs_nonneg _)
        _ = M * (‖W1p.gradient u x‖ * ‖W1p.value V x‖) := by rw [Real.norm_eq_abs]; ring
    have hint_rhs : IntegrableOn (fun x ↦ ‖W1p.gradient u x‖ * ‖W1p.value V x‖)
        (Ω : Set X) volume :=
      (Lp.memLp (W1p.gradient u)).norm.integrable_mul (Lp.memLp (W1p.value V)).norm
    have hcs : ∫ x in (Ω : Set X), ‖W1p.gradient u x‖ * ‖W1p.value V x‖ ∂volume ≤
        ‖W1p.gradient u‖ * ‖W1p.value V‖ := by
      have h := setIntegral_norm_mul_norm_le (Lp.memLp (W1p.gradient u)) (Lp.memLp (W1p.value V))
      have hval_sq : ∫ x in (Ω : Set X), ‖W1p.value V x‖ ^ 2 ∂volume = ‖W1p.value V‖ ^ 2 := by
        simpa only [Real.norm_eq_abs, sq_abs] using W1p.integral_value_sq_eq_norm_value_sq V
      rw [W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u, hval_sq,
        Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
      exact h
    calc |∫ x in (Ω : Set X), ⟪W1p.gradient u x, W1p.value V x • ∇ ψ₀ x⟫_ℝ ∂volume|
        ≤ ∫ x in (Ω : Set X), ‖⟪W1p.gradient u x, W1p.value V x • ∇ ψ₀ x⟫_ℝ‖ ∂volume :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x in (Ω : Set X), M * (‖W1p.gradient u x‖ * ‖W1p.value V x‖) ∂volume :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hint_rhs.const_mul M) (Eventually.of_forall hpt)
      _ = M * ∫ x in (Ω : Set X), ‖W1p.gradient u x‖ * ‖W1p.value V x‖ ∂volume :=
          integral_const_mul _ _
      _ ≤ M * (‖W1p.gradient u‖ * ‖W1p.value V‖) := mul_le_mul_of_nonneg_left hcs hM
      _ ≤ M * (‖u‖ * rD) := by
          gcongr
          · exact W1p.norm_gradient_le u
          · exact hV_le.trans hD_val
      _ = M * ‖u‖ * rD := by ring
  rw [hinner_top_eq_Ω, hprod_id, hharm, zero_sub]
  linarith [hterm2,
    le_abs_self (∫ x in (Ω : Set X), ⟪W1p.gradient u x, W1p.value V x • ∇ ψ₀ x⟫_ℝ ∂volume),
    neg_le_abs (∫ x in (Ω : Set X), ⟪W1p.value u x • ∇ ψ₀ x, W1p.gradient V x⟫_ℝ ∂volume)]

/-- Compare the shift `lintegral` of `v₀ = W1p.restrictL le_top w₀` over `Ω ∩ (Ω - h)` with the
global gradient energy `‖∇(τ_h w₀ - w₀)‖²`. -/
private lemma interior_cutoff_lintegral_le
    {Ω : Opens (WithLp 2 (ℝ × E))}
    (w₀ : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2)
    (v₀ : W1p volume Ω 2) (hw₀_res : W1p.restrictL (le_top : Ω ≤ ⊤) w₀ = v₀)
    (h : WithLp 2 (ℝ × E)) :
    let X := WithLp 2 (ℝ × E)
    let D : W1p volume (⊤ : Opens X) 2 := W1p.translate (mapsTo_univ (· + h) (⊤ : Opens X)) w₀ - w₀
    ∫⁻ x in ((Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))),
        ENNReal.ofReal (‖W1p.gradient v₀ (x + h) - W1p.gradient v₀ x‖ ^ 2) ∂volume ≤
      ENNReal.ofReal (‖W1p.gradient D‖ ^ 2) := by
  intro X D
  let τw₀ : W1p volume (⊤ : Opens X) 2 := W1p.translate (mapsTo_univ (· + h) (⊤ : Opens X)) w₀
  set S : Set X := (Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))
  have hS_ae : ∀ᵐ x ∂volume.restrict S,
      W1p.gradient D x = W1p.gradient v₀ (x + h) - W1p.gradient v₀ x := by
    have hD_ae :
        W1p.gradient D =ᵐ[volume] fun x ↦ W1p.gradient w₀ (x + h) - W1p.gradient w₀ x := by
      change W1p.gradient (τw₀ - w₀) =ᵐ[volume] _
      rw [W1p.gradient_sub τw₀ w₀]
      have h1 := Lp.coeFn_sub (W1p.gradient τw₀) (W1p.gradient w₀)
      simp only [Opens.coe_top, Measure.restrict_univ] at h1
      have h2 := W1p.gradient_translate_ae (mapsTo_univ (· + h) (⊤ : Opens X)) w₀
      simp only [Opens.coe_top, Measure.restrict_univ] at h2
      filter_upwards [h1, h2] with x hsub ht
      rw [hsub, Pi.sub_apply, ht]
    have hres_w₀ : W1p.gradient w₀ =ᵐ[volume.restrict (Ω : Set X)] W1p.gradient v₀ := by
      simpa only [hw₀_res] using (W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) w₀).symm
    have h1 : ∀ᵐ x ∂volume.restrict S, W1p.gradient w₀ x = W1p.gradient v₀ x :=
      (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)) hres_w₀
    have h2 : ∀ᵐ x ∂volume.restrict S, W1p.gradient w₀ (x + h) = W1p.gradient v₀ (x + h) := by
      have hqmp := ((measurePreserving_add_right (volume : Measure X) h).restrict_preimage
        Ω.isOpen.measurableSet).quasiMeasurePreserving
      exact (ae_mono (Measure.restrict_mono inter_subset_right le_rfl)) (hqmp.ae_eq_comp hres_w₀)
    filter_upwards [ae_restrict_of_ae hD_ae, h1, h2] with x hxD hx1 hx2
    rw [hxD, hx1, hx2]
  have hlint_D : ∫⁻ x : X, ENNReal.ofReal (‖W1p.gradient D x‖ ^ 2) ∂volume =
      ENNReal.ofReal (‖W1p.gradient D‖ ^ 2) := by
    have hsq : ∫ x : X, ‖W1p.gradient D x‖ ^ 2 ∂volume = ‖W1p.gradient D‖ ^ 2 := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        W1p.integral_norm_gradient_sq_eq_norm_gradient_sq D
    have hint : Integrable (fun x : X ↦ ‖W1p.gradient D x‖ ^ 2) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        (Lp.memLp (W1p.gradient D)).norm.integrable_sq
    rw [← hsq, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  calc ∫⁻ x in S, ENNReal.ofReal (‖W1p.gradient v₀ (x + h) - W1p.gradient v₀ x‖ ^ 2) ∂volume
      = ∫⁻ x in S, ENNReal.ofReal (‖W1p.gradient D x‖ ^ 2) ∂volume :=
        lintegral_congr_ae (hS_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    _ ≤ ∫⁻ x : X, ENNReal.ofReal (‖W1p.gradient D x‖ ^ 2) ∂volume := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (‖W1p.gradient D‖ ^ 2) := hlint_D

/-- **Interior cutoff shift estimate**: for a smooth compactly supported cutoff `\psi_0` with
`\mathrm{tsupport} \psi_0 \subset \Omega`, every Steklov eigenfunction `u` satisfies
`\int_{\Omega \cap (\Omega - h)} \|\nabla(\psi_0 u)(x + h) - \nabla(\psi_0 u)(x)\|^2 \le
C_0 (1 + \sigma) \|h\|^{1/2} \|u\|^2` for all sufficiently small `h`. -/
private lemma exists_interior_cutoff_shift_bound
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {ψ₀ : WithLp 2 (ℝ × E) → ℝ} (hψ₀ : ContDiff ℝ ∞ ψ₀)
    (hψ₀_cpt : HasCompactSupport ψ₀) (hψ₀_sub : tsupport ψ₀ ⊆ (Ω : Set (WithLp 2 (ℝ × E))))
    {M : ℝ} (hM : 0 ≤ M) (hψ₀M : ∀ x, |ψ₀ x| ≤ M) (hg₀M : ∀ x, ‖∇ ψ₀ x‖ ≤ M) :
    ∃ r₀ C₀ : ℝ, 0 < r₀ ∧ 0 < C₀ ∧
      ∀ (σ : ℝ) (u : W1p volume Ω 2), IsSteklovEigenfunction hΩ hb σ u →
        ∀ h ∈ ball (0 : WithLp 2 (ℝ × E)) r₀,
          ∫⁻ x in ((Ω : Set (WithLp 2 (ℝ × E))) ∩
              ((· + h) ⁻¹' (Ω : Set (WithLp 2 (ℝ × E))))),
            ENNReal.ofReal
              (‖W1p.gradient
                  (W1p.contDiffSMul ψ₀ hψ₀ hM (fun x _ ↦ hψ₀M x) (fun x _ ↦ hg₀M x) u)
                  (x + h) -
                W1p.gradient
                  (W1p.contDiffSMul ψ₀ hψ₀ hM (fun x _ ↦ hψ₀M x) (fun x _ ↦ hg₀M x) u)
                  x‖ ^ 2) ∂volume ≤
              ENNReal.ofReal (C₀ * (1 + σ) * ‖h‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ 2) := by
  let X := WithLp 2 (ℝ × E)
  obtain ⟨T, hT⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (Ω := Ω) (p := 2) hΩ hb
  obtain ⟨ε, hε, _⟩ := hψ₀_cpt.exists_cthickening_subset_open Ω.isOpen hψ₀_sub
  let r₀ : ℝ := min (ε / 2) 1
  have hr₀ : 0 < r₀ := lt_min (half_pos hε) zero_lt_one
  let b := stdOrthonormalBasis ℝ X
  have hgrad_coord_smooth (i : Fin (finrank ℝ X)) : ContDiff ℝ ∞ (fun y : X ↦ ⟪b i, ∇ ψ₀ y⟫_ℝ) :=
    ContDiff.inner ℝ contDiff_const (hψ₀.gradient_right (by simp))
  have hgrad_coord_cpt (i : Fin (finrank ℝ X)) :
      HasCompactSupport (fun y : X ↦ ⟪b i, ∇ ψ₀ y⟫_ℝ) :=
    hψ₀_cpt.gradient.comp_left (inner_zero_right (b i))
  choose Mgi hMgi hMgi_v hMgi_g using fun i : Fin (finrank ℝ X) ↦
    ((hgrad_coord_smooth i).of_le (by simp)).exists_abs_le_and_norm_gradient_le (hgrad_coord_cpt i)
  let Mg : ℝ := ∑ i : Fin (finrank ℝ X), Mgi i
  have hMg : 0 ≤ Mg := Finset.sum_nonneg fun i _ ↦ hMgi i
  let C₀ : ℝ := 1 + 4 * M ^ 2 + 4 * (2 * Mg * ‖T‖) * (2 * M)
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨r₀, C₀, hr₀, hC₀_pos, fun σ u hu h hh ↦ ?_⟩
  have hσ : 0 ≤ σ := nonneg_of_isSteklovEigenvalue ((isSteklovEigenvalue_def hΩ hb σ).mpr ⟨u, hu⟩)
  have hh_le1 : ‖h‖ ≤ 1 := (by simpa [mem_ball, dist_zero_right] using hh : ‖h‖ < r₀).le.trans
    (min_le_right _ _)
  let v₀ : W1p volume Ω 2 :=
    W1p.contDiffSMul ψ₀ hψ₀ hM (fun x _ ↦ hψ₀M x) (fun x _ ↦ hg₀M x) u
  let w₀ : W1p volume (⊤ : Opens X) 2 :=
    W1p.localizeL le_top ψ₀ hψ₀ hM (fun x _ ↦ hψ₀M x) (fun x _ ↦ hg₀M x)
      (fun _ hx ↦ hψ₀_sub hx.2) u
  have hw₀_res : W1p.restrictL (le_top : Ω ≤ ⊤) w₀ = v₀ :=
    W1p.restrictL_localizeL le_top hψ₀ hM _ _ _ u
  have hw₀_norm : ‖w₀‖ ≤ 2 * M * ‖u‖ := W1p.norm_localizeL_le le_top hψ₀ hM _ _ _ u
  let D : W1p volume (⊤ : Opens X) 2 := W1p.translate (mapsTo_univ (· + h) (⊤ : Opens X)) w₀ - w₀
  obtain ⟨hD_val0, hD_grad_sq⟩ := interior_cutoff_translate_grad_sq w₀ h
  have hD_val : ‖W1p.value D‖ ≤ ‖h‖ * (2 * M * ‖u‖) :=
    hD_val0.trans (mul_le_mul_of_nonneg_left hw₀_norm (norm_nonneg h))
  have hinner := interior_cutoff_inner_decomp hΩ hb hψ₀ hψ₀_cpt hψ₀_sub hM hψ₀M hg₀M hu D hD_val
  have hterm3 :=
    interior_cutoff_term3_bound hψ₀ hψ₀_sub hg₀M T hT.1 b hMgi hMgi_v hMgi_g u h w₀ hw₀_norm
  have hh_rpow : ‖h‖ ≤ ‖h‖ ^ (1 / 2 : ℝ) := by
    rcases eq_or_lt_of_le (norm_nonneg h) with h0 | hpos
    · rw [← h0]; simp
    · calc ‖h‖ = ‖h‖ ^ (1 : ℝ) := (Real.rpow_one ‖h‖).symm
        _ ≤ ‖h‖ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos hh_le1 (by norm_num)
  have hD_grad_bound : ‖W1p.gradient D‖ ^ 2 ≤ C₀ * (1 + σ) * ‖h‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
    have hprod_nn : 0 ≤ (2 * Mg * ‖T‖) * (2 * M) := by positivity
    have hcoeff : 2 * (2 * M ^ 2) + 2 * ((2 * Mg * ‖T‖) * (2 * M)) ≤ C₀ := by
      dsimp only [C₀]; linarith
    have hstep1 : ‖W1p.gradient D‖ ^ 2 ≤
        (2 * (2 * M ^ 2) + 2 * ((2 * Mg * ‖T‖) * (2 * M))) * ‖h‖ * ‖u‖ ^ 2 := by
      have h1 : 2 * (M * ‖u‖ * (‖h‖ * (2 * M * ‖u‖))) = 2 * (2 * M ^ 2) * ‖h‖ * ‖u‖ ^ 2 := by ring
      have h2 : 2 * ((2 * Mg * ‖T‖) * (2 * M) * ‖h‖ * ‖u‖ ^ 2) =
          2 * ((2 * Mg * ‖T‖) * (2 * M)) * ‖h‖ * ‖u‖ ^ 2 := by ring
      dsimp only [Mg] at h2
      linarith [hD_grad_sq, hinner, hterm3, h1, h2]
    calc ‖W1p.gradient D‖ ^ 2
        ≤ C₀ * ‖h‖ * ‖u‖ ^ 2 := hstep1.trans (by gcongr)
      _ ≤ C₀ * (1 + σ) * ‖h‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
          have h1 : C₀ * ‖h‖ ≤ C₀ * (1 + σ) * ‖h‖ ^ (1 / 2 : ℝ) := by
            calc C₀ * ‖h‖ ≤ C₀ * ‖h‖ ^ (1 / 2 : ℝ) :=
                  mul_le_mul_of_nonneg_left hh_rpow hC₀_pos.le
              _ ≤ C₀ * ((1 + σ) * ‖h‖ ^ (1 / 2 : ℝ)) :=
                  mul_le_mul_of_nonneg_left
                    (le_mul_of_one_le_left (by positivity) (by linarith)) hC₀_pos.le
              _ = C₀ * (1 + σ) * ‖h‖ ^ (1 / 2 : ℝ) := by ring
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖u‖)
  exact (interior_cutoff_lintegral_le w₀ v₀ hw₀_res h).trans
    (ENNReal.ofReal_le_ofReal hD_grad_bound)

/-- Cone-direction triangle inequality on the normal epigraph: decomposes an arbitrary shift `zh`
into the difference of two inward cone shifts `h₂ = h₁ + zh` and `h₁`. -/
private lemma boundary_chart_cone_decomp_le
    {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    (w : W1p volume (normalEpigraph ⟨φ, hφ.continuous⟩) 2)
    (zh h₁ : WithLp 2 (ℝ × E))
    (hh₁ : (L : ℝ) * ‖h₁.snd‖ < h₁.fst)
    (hh₂ : (L : ℝ) * ‖(h₁ + zh).snd‖ < (h₁ + zh).fst) :
    let O : Opens (WithLp 2 (ℝ × E)) := normalEpigraph ⟨φ, hφ.continuous⟩
    let S_O : Set (WithLp 2 (ℝ × E)) := (O : Set _) ∩ ((· + zh) ⁻¹' (O : Set _))
    ∫⁻ z in S_O, ENNReal.ofReal (‖W1p.gradient w (z + zh) - W1p.gradient w z‖ ^ 2) ∂volume ≤
      ENNReal.ofReal
        (2 * ‖W1p.gradient (W1p.translate (cone_mapsTo_normalEpigraph hφ hh₂) w - w)‖ ^ 2) +
      ENNReal.ofReal
        (2 * ‖W1p.gradient (W1p.translate (cone_mapsTo_normalEpigraph hφ hh₁) w - w)‖ ^ 2) := by
  intro O S_O
  let h₂ : WithLp 2 (ℝ × E) := h₁ + zh
  have hmaps₁ := cone_mapsTo_normalEpigraph hφ hh₁
  have hmaps₂ := cone_mapsTo_normalEpigraph hφ hh₂
  have hpt : ∀ z : WithLp 2 (ℝ × E),
      ENNReal.ofReal (‖W1p.gradient w (z + zh) - W1p.gradient w z‖ ^ 2) ≤
      ENNReal.ofReal (2 * ‖W1p.gradient w (z + h₂) - W1p.gradient w z‖ ^ 2) +
      ENNReal.ofReal (2 * ‖W1p.gradient w ((z + zh) + h₁) - W1p.gradient w (z + zh)‖ ^ 2) := by
    intro z
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq : W1p.gradient w (z + zh) - W1p.gradient w z =
        (W1p.gradient w (z + h₂) - W1p.gradient w z) -
        (W1p.gradient w ((z + zh) + h₁) - W1p.gradient w (z + zh)) := by
      have hz2 : (z + zh) + h₁ = z + h₂ := by dsimp only [h₂]; abel
      rw [hz2]; abel
    rw [heq]
    let a₁ := ‖W1p.gradient w (z + h₂) - W1p.gradient w z‖
    let a₂ := ‖W1p.gradient w ((z + zh) + h₁) - W1p.gradient w (z + zh)‖
    have htri := norm_sub_le (W1p.gradient w (z + h₂) - W1p.gradient w z)
      (W1p.gradient w ((z + zh) + h₁) - W1p.gradient w (z + zh))
    have hsq1 : ‖(W1p.gradient w (z + h₂) - W1p.gradient w z) -
        (W1p.gradient w ((z + zh) + h₁) - W1p.gradient w (z + zh))‖ ^ 2 ≤ (a₁ + a₂) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 htri
    have hsq2 : (a₁ + a₂) ^ 2 ≤ 2 * a₁ ^ 2 + 2 * a₂ ^ 2 := by
      nlinarith [sq_nonneg (a₁ - a₂)]
    exact hsq1.trans hsq2
  have hD2_ae : W1p.gradient (W1p.translate hmaps₂ w - w) =ᵐ[volume.restrict (O : Set _)]
      fun z ↦ W1p.gradient w (z + h₂) - W1p.gradient w z := by
    rw [W1p.gradient_sub]
    filter_upwards [Lp.coeFn_sub (W1p.gradient (W1p.translate hmaps₂ w)) (W1p.gradient w),
      W1p.gradient_translate_ae hmaps₂ w] with z hsub ht
    rw [hsub, Pi.sub_apply, ht]
  have hD1_ae : W1p.gradient (W1p.translate hmaps₁ w - w) =ᵐ[volume.restrict (O : Set _)]
      fun z ↦ W1p.gradient w (z + h₁) - W1p.gradient w z := by
    rw [W1p.gradient_sub]
    filter_upwards [Lp.coeFn_sub (W1p.gradient (W1p.translate hmaps₁ w)) (W1p.gradient w),
      W1p.gradient_translate_ae hmaps₁ w] with z hsub ht
    rw [hsub, Pi.sub_apply, ht]
  have hI2 :
      ∫⁻ z in S_O, ENNReal.ofReal (2 * ‖W1p.gradient w (z + h₂) - W1p.gradient w z‖ ^ 2) ∂volume ≤
      ENNReal.ofReal (2 * ‖W1p.gradient (W1p.translate hmaps₂ w - w)‖ ^ 2) := by
    refine (lintegral_mono_set inter_subset_left).trans ?_
    have hcongr :
        ∫⁻ z in (O : Set _),
          ENNReal.ofReal (2 * ‖W1p.gradient w (z + h₂) - W1p.gradient w z‖ ^ 2) ∂volume =
        ∫⁻ z in (O : Set _),
          ENNReal.ofReal (2 * ‖W1p.gradient (W1p.translate hmaps₂ w - w) z‖ ^ 2) ∂volume :=
      lintegral_congr_ae (hD2_ae.symm.mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz])
    rw [hcongr]
    have hint : IntegrableOn (fun z ↦ 2 * ‖W1p.gradient (W1p.translate hmaps₂ w - w) z‖ ^ 2)
        (O : Set _) volume := (Lp.memLp _).norm.integrable_sq.const_mul 2
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity),
      integral_const_mul, W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  have hI1 : ∫⁻ z in S_O, ENNReal.ofReal
      (2 * ‖W1p.gradient w ((z + zh) + h₁) - W1p.gradient w (z + zh)‖ ^ 2) ∂volume ≤
      ENNReal.ofReal (2 * ‖W1p.gradient (W1p.translate hmaps₁ w - w)‖ ^ 2) := by
    refine (lintegral_mono_set inter_subset_right).trans ?_
    rw [(measurePreserving_add_right (volume : Measure (WithLp 2 (ℝ × E)))
      zh).setLIntegral_comp_preimage_emb (MeasurableEquiv.addRight zh).measurableEmbedding
      (fun y ↦ ENNReal.ofReal (2 * ‖W1p.gradient w (y + h₁) - W1p.gradient w y‖ ^ 2)) (O : Set _)]
    have hcongr :
        ∫⁻ z in (O : Set _),
          ENNReal.ofReal (2 * ‖W1p.gradient w (z + h₁) - W1p.gradient w z‖ ^ 2) ∂volume =
        ∫⁻ z in (O : Set _),
          ENNReal.ofReal (2 * ‖W1p.gradient (W1p.translate hmaps₁ w - w) z‖ ^ 2) ∂volume :=
      lintegral_congr_ae (hD1_ae.symm.mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz])
    rw [hcongr]
    have hint : IntegrableOn (fun z ↦ 2 * ‖W1p.gradient (W1p.translate hmaps₁ w - w) z‖ ^ 2)
        (O : Set _) volume := (Lp.memLp _).norm.integrable_sq.const_mul 2
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity),
      integral_const_mul, W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  have hm2 : AEMeasurable
      (fun z ↦ ENNReal.ofReal (2 * ‖W1p.gradient w (z + h₂) - W1p.gradient w z‖ ^ 2))
      (volume.restrict S_O) := by
    have hae : W1p.gradient (W1p.translate hmaps₂ w - w) =ᵐ[volume.restrict S_O]
        fun z ↦ W1p.gradient w (z + h₂) - W1p.gradient w z :=
      hD2_ae.filter_mono (ae_mono (Measure.restrict_mono (inter_subset_left : S_O ⊆ (O : Set _))
        le_rfl))
    have hm0 : AEMeasurable
        (fun z ↦ ENNReal.ofReal (2 * ‖W1p.gradient (W1p.translate hmaps₂ w - w) z‖ ^ 2))
        (volume.restrict S_O) :=
      (ENNReal.measurable_ofReal.comp_aemeasurable
        (aemeasurable_const.mul
          ((Lp.aestronglyMeasurable
            (W1p.gradient (W1p.translate hmaps₂ w - w))).norm.pow 2).aemeasurable)).mono_measure
        (Measure.restrict_mono (inter_subset_left : S_O ⊆ (O : Set _)) le_rfl)
    exact hm0.congr (hae.mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz])
  calc ∫⁻ z in S_O, ENNReal.ofReal (‖W1p.gradient w (z + zh) - W1p.gradient w z‖ ^ 2) ∂volume
      ≤ ∫⁻ z in S_O, (ENNReal.ofReal (2 * ‖W1p.gradient w (z + h₂) - W1p.gradient w z‖ ^ 2) +
          ENNReal.ofReal (2 * ‖W1p.gradient w ((z + zh) + h₁) - W1p.gradient w (z + zh)‖ ^ 2))
          ∂volume := lintegral_mono hpt
    _ = (∫⁻ z in S_O,
          ENNReal.ofReal (2 * ‖W1p.gradient w (z + h₂) - W1p.gradient w z‖ ^ 2) ∂volume) +
        (∫⁻ z in S_O, ENNReal.ofReal
          (2 * ‖W1p.gradient w ((z + zh) + h₁) - W1p.gradient w (z + zh)‖ ^ 2) ∂volume) :=
        lintegral_add_left' hm2 _
    _ ≤ _ := add_le_add hI2 hI1

/-- Push the localized gradient-difference `lintegral` from `Ω ∩ (Ω - h)` to the chart epigraph
overlap `O ∩ (O - e.linearIsometryEquiv h)`. -/
private lemma boundary_chart_shift_push_lintegral
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hchart : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_sub : tsupport ψ ⊆ e ⁻¹' normalCylinder a b)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M)
    {ε : ℝ} (hK'_sub : cthickening (ε / 2) (e '' tsupport ψ) ⊆ normalCylinder a b)
    (u : W1p volume Ω 2) {h : WithLp 2 (ℝ × E)}
    (hzh_lt_eps : ‖e.linearIsometryEquiv h‖ < ε / 2) :
    let O : Opens (WithLp 2 (ℝ × E)) := normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩
    let zh : WithLp 2 (ℝ × E) := e.linearIsometryEquiv h
    let ψu : W1p volume Ω 2 := W1p.contDiffSMul ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) u
    let w : W1p volume O 2 :=
      W1p.lipschitzChartLocalizeL hchart ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) hψ_sub u
    ∫⁻ x in ((Ω : Set _) ∩ ((· + h) ⁻¹' (Ω : Set _))),
        ENNReal.ofReal (‖W1p.gradient ψu (x + h) - W1p.gradient ψu x‖ ^ 2) ∂volume ≤
      ∫⁻ z in ((O : Set _) ∩ ((· + zh) ⁻¹' (O : Set _))),
        ENNReal.ofReal (‖W1p.gradient w (z + zh) - W1p.gradient w z‖ ^ 2) ∂volume := by
  intro O zh ψu w
  have hchar_set := inter_preimage_normalCylinder_eq hchart
  let K : Set (WithLp 2 (ℝ × E)) := e '' tsupport ψ
  let K' : Set (WithLp 2 (ℝ × E)) := cthickening (ε / 2) K
  let S : Set (WithLp 2 (ℝ × E)) := (Ω : Set _) ∩ ((· + h) ⁻¹' (Ω : Set _))
  let S_O : Set (WithLp 2 (ℝ × E)) := (O : Set _) ∩ ((· + zh) ⁻¹' (O : Set _))
  have hgrad_w_ae := gradient_lipschitzChartLocalizeL_ae hchart hψ hψ_sub hM hψM hgM u
  have hψu_zero_off_supp : ∀ᵐ y ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))),
      y ∉ tsupport ψ → W1p.gradient ψu y = 0 := by
    filter_upwards [W1p.gradient_contDiffSMul_ae hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) u]
      with y hy hnot
    have hψ0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hnot
    rw [hy, hψ0]
    simp only [gradient, fderiv_of_notMem_tsupport ℝ hnot, map_zero, zero_smul, smul_zero, add_zero]
  have he_add (x : WithLp 2 (ℝ × E)) : e (x + h) = e x + zh := by
    rw [add_comm x h, ← vadd_eq_add, e.map_vadd, vadd_eq_add, add_comm]
  have hSO_meas : MeasurableSet S_O :=
    O.isOpen.measurableSet.inter (O.isOpen.measurableSet.preimage (measurable_add_const zh))
  have hchg :
      ∫⁻ x in S, ENNReal.ofReal (‖W1p.gradient ψu (x + h) - W1p.gradient ψu x‖ ^ 2) ∂volume =
      ∫⁻ z in (e '' S), ENNReal.ofReal
        (‖W1p.gradient ψu (e.symm (z + zh)) - W1p.gradient ψu (e.symm z)‖ ^ 2) ∂volume := by
    have hpre : S = e ⁻¹' (e '' S) := (e.injective.preimage_image S).symm
    have h1 := e.measurePreserving.setLIntegral_comp_preimage_emb
      e.toHomeomorph.measurableEmbedding
      (fun z ↦ ENNReal.ofReal
        (‖W1p.gradient ψu (e.symm (z + zh)) - W1p.gradient ψu (e.symm z)‖ ^ 2)) (e '' S)
    rw [← hpre] at h1
    rw [← h1]
    refine lintegral_congr fun x ↦ ?_
    rw [← he_add x, AffineIsometryEquiv.symm_apply_apply, AffineIsometryEquiv.symm_apply_apply]
  rw [hchg]
  have hmeas_eS : MeasurableSet (e '' S) :=
    (e.toHomeomorph.isOpenMap _
      (Ω.isOpen.inter (Ω.isOpen.preimage (continuous_add_const h)))).measurableSet
  rw [← lintegral_indicator hmeas_eS, ← lintegral_indicator hSO_meas]
  refine lintegral_mono_ae ?_
  have hae_w0 := (ae_restrict_iff' O.isOpen.measurableSet).1 hgrad_w_ae
  have hae_w1 :=
    (measurePreserving_add_right (volume : Measure (WithLp 2 (ℝ × E)))
      zh).quasiMeasurePreserving.ae hae_w0
  have hae_ψ0 := e.symm.measurePreserving.quasiMeasurePreserving.ae
    ((ae_restrict_iff' Ω.isOpen.measurableSet).1 hψu_zero_off_supp)
  have hae_ψ1 :=
    (measurePreserving_add_right (volume : Measure (WithLp 2 (ℝ × E)))
      zh).quasiMeasurePreserving.ae hae_ψ0
  filter_upwards [hae_w0, hae_w1, hae_ψ0, hae_ψ1] with z hw0 hw1 hψ0 hψ1
  by_cases hzS : z ∈ e '' S
  · rcases hzS with ⟨x, ⟨hxΩ, hxhΩ⟩, rfl⟩
    have hz_mem : e x ∈ e '' S := ⟨x, ⟨hxΩ, hxhΩ⟩, rfl⟩
    have hxhΩ' : x + h ∈ (Ω : Set (WithLp 2 (ℝ × E))) := hxhΩ
    have hsymm0 : e.symm (e x) = x := e.symm_apply_apply x
    have hsymm1 : e.symm (e x + zh) = x + h := by rw [← he_add x, e.symm_apply_apply]
    by_cases hnear : e x ∈ K ∨ e x + zh ∈ K
    · have hK'0 : e x ∈ K' := by
        rcases hnear with h0 | h1
        · exact self_subset_cthickening K h0
        · exact mem_cthickening_of_dist_le (e x) (e x + zh) (ε / 2) K h1 (by
            rw [dist_eq_norm, show e x - (e x + zh) = -zh by abel, norm_neg]
            exact hzh_lt_eps.le)
      have hK'1 : e x + zh ∈ K' := by
        rcases hnear with h0 | h1
        · exact mem_cthickening_of_dist_le (e x + zh) (e x) (ε / 2) K h0 (by
            rw [dist_eq_norm, add_sub_cancel_left]; exact hzh_lt_eps.le)
        · exact self_subset_cthickening K h1
      have hzO0 : e x ∈ (O : Set (WithLp 2 (ℝ × E))) := by
        have : x ∈ (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b := ⟨hxΩ, hK'_sub hK'0⟩
        exact (hchar_set.subset this).1
      have hzO1 : e x + zh ∈ (O : Set (WithLp 2 (ℝ × E))) := by
        have : x + h ∈ (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b := by
          refine ⟨hxhΩ', ?_⟩
          change e (x + h) ∈ normalCylinder a b; rw [he_add]; exact hK'_sub hK'1
        have := (hchar_set.subset this).1
        rwa [he_add] at this
      have hmemSO : e x ∈ S_O := ⟨hzO0, hzO1⟩
      rw [indicator_of_mem hz_mem, indicator_of_mem hmemSO,
        hw0 hzO0, hw1 hzO1, hsymm0, hsymm1, indicator_of_mem hxΩ, indicator_of_mem hxhΩ',
        ← map_sub, e.linearIsometryEquiv.norm_map]
    · push Not at hnear
      have hnot0 : x ∉ tsupport ψ := fun hm ↦ hnear.1 ⟨x, hm, rfl⟩
      have hnot1 : x + h ∉ tsupport ψ := fun hm ↦ hnear.2 ⟨x + h, hm, he_add x⟩
      rw [hsymm0] at hψ0
      rw [hsymm1] at hψ1
      rw [indicator_of_mem hz_mem, hsymm0, hsymm1,
        hψ0 hxΩ hnot0, hψ1 hxhΩ' hnot1,
        sub_self, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
      exact bot_le
  · rw [indicator_of_notMem hzS]; exact bot_le

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Given a nonzero shift `zh` with `‖zh‖ < δ_cone / (2L + 4)`, produce an inward cone shift `h₁`
such that both `h₁` and `h₁ + zh` lie inside the Lipschitz cone `L ‖·.snd‖ < ·.fst` with norm at
most `min δ_cone ((2L + 3) ‖zh‖)`. -/
private lemma boundary_chart_cone_vecs
    (L : ℝ≥0) {δ_cone : ℝ} (zh : WithLp 2 (ℝ × E))
    (hzh_pos : 0 < ‖zh‖) (hzh_lt : ‖zh‖ < δ_cone / (2 * (L : ℝ) + 4)) :
    ∃ h₁ : WithLp 2 (ℝ × E),
      (L : ℝ) * ‖h₁.snd‖ < h₁.fst ∧
      ‖h₁‖ ≤ δ_cone ∧
      ‖h₁‖ ≤ (2 * (L : ℝ) + 3) * ‖zh‖ ∧
      (L : ℝ) * ‖(h₁ + zh).snd‖ < (h₁ + zh).fst ∧
      ‖h₁ + zh‖ ≤ δ_cone ∧
      ‖h₁ + zh‖ ≤ (2 * (L : ℝ) + 3) * ‖zh‖ := by
  let h₁ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((2 * (L : ℝ) + 2) * ‖zh‖, (0 : E))
  have hh₁_fst : h₁.fst = (2 * (L : ℝ) + 2) * ‖zh‖ := rfl
  have hh₁_snd : h₁.snd = (0 : E) := rfl
  have hh₁_norm : ‖h₁‖ = (2 * (L : ℝ) + 2) * ‖zh‖ := by
    rw [WithLp.prod_norm_eq_of_L2, hh₁_fst, hh₁_snd, norm_zero, zero_pow two_ne_zero, add_zero,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq (by positivity)]
  have hle : ‖zh‖ * (2 * (L : ℝ) + 4) < δ_cone :=
    (lt_div_iff₀ (by positivity : 0 < 2 * (L : ℝ) + 4)).1 hzh_lt
  have hh₁_cone : (L : ℝ) * ‖h₁.snd‖ < h₁.fst := by
    rw [hh₁_fst, hh₁_snd, norm_zero, mul_zero]; positivity
  have hh₁_le : ‖h₁‖ ≤ δ_cone := by rw [hh₁_norm]; nlinarith [L.coe_nonneg, hzh_pos]
  have hh₁_le3 : ‖h₁‖ ≤ (2 * (L : ℝ) + 3) * ‖zh‖ := by rw [hh₁_norm]; nlinarith [hzh_pos]
  have hh₂_cone : (L : ℝ) * ‖(h₁ + zh).snd‖ < (h₁ + zh).fst := by
    have hsnd : ‖(h₁ + zh).snd‖ ≤ ‖zh‖ := by
      have h2s : (h₁ + zh).snd = zh.snd := by
        change h₁.snd + zh.snd = zh.snd; rw [hh₁_snd, zero_add]
      rw [h2s]; exact WithLp.norm_snd_le (x := zh)
    have hfst : (2 * (L : ℝ) + 1) * ‖zh‖ ≤ (h₁ + zh).fst := by
      have hf1 : (h₁ + zh).fst = (2 * (L : ℝ) + 2) * ‖zh‖ + zh.fst := rfl
      have hzf : -‖zh‖ ≤ zh.fst := by
        have h1 := WithLp.norm_fst_le (x := zh)
        rw [Real.norm_eq_abs] at h1
        linarith [neg_abs_le zh.fst]
      linarith
    have hL : (L : ℝ) * ‖(h₁ + zh).snd‖ ≤ (L : ℝ) * ‖zh‖ :=
      mul_le_mul_of_nonneg_left hsnd L.coe_nonneg
    nlinarith [L.coe_nonneg, hzh_pos]
  have hh₂_le3 : ‖h₁ + zh‖ ≤ (2 * (L : ℝ) + 3) * ‖zh‖ := by
    calc ‖h₁ + zh‖ ≤ ‖h₁‖ + ‖zh‖ := norm_add_le h₁ zh
      _ = (2 * (L : ℝ) + 3) * ‖zh‖ := by rw [hh₁_norm]; ring
  have hh₂_le : ‖h₁ + zh‖ ≤ δ_cone := by nlinarith [L.coe_nonneg, hzh_pos, hh₂_le3]
  exact ⟨h₁, hh₁_cone, hh₁_le, hh₁_le3, hh₂_cone, hh₂_le, hh₂_le3⟩

/-- Combine two cone-shift `‖·‖^{1/2}` bounds into a single `4 C_cone √(2L + 3) ‖h‖^{1/2}` bound. -/
private lemma boundary_chart_combine_rpow_le
    {L : ℝ≥0} {C_cone σ u_norm n1 n2 nh a1 a2 : ℝ}
    (hC_cone : 0 < C_cone) (hσ : 0 ≤ σ)
    (hle1 : n1 ≤ (2 * (L : ℝ) + 3) * nh) (hle2 : n2 ≤ (2 * (L : ℝ) + 3) * nh)
    (ha1 : a1 ≤ C_cone * (1 + σ) * n1 ^ (1 / 2 : ℝ) * u_norm ^ 2)
    (ha2 : a2 ≤ C_cone * (1 + σ) * n2 ^ (1 / 2 : ℝ) * u_norm ^ 2) :
    2 * a2 + 2 * a1 ≤
      (4 * C_cone * Real.sqrt (2 * (L : ℝ) + 3)) * (1 + σ) * nh ^ (1 / 2 : ℝ) * u_norm ^ 2 := by
  have hr1 : n1 ^ (1 / 2 : ℝ) ≤ Real.sqrt (2 * (L : ℝ) + 3) * nh ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    calc Real.sqrt n1 ≤ Real.sqrt ((2 * (L : ℝ) + 3) * nh) := Real.sqrt_le_sqrt hle1
      _ = Real.sqrt (2 * (L : ℝ) + 3) * Real.sqrt nh := Real.sqrt_mul (by positivity) nh
  have hr2 : n2 ^ (1 / 2 : ℝ) ≤ Real.sqrt (2 * (L : ℝ) + 3) * nh ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    calc Real.sqrt n2 ≤ Real.sqrt ((2 * (L : ℝ) + 3) * nh) := Real.sqrt_le_sqrt hle2
      _ = Real.sqrt (2 * (L : ℝ) + 3) * Real.sqrt nh := Real.sqrt_mul (by positivity) nh
  calc 2 * a2 + 2 * a1
      ≤ 2 * (C_cone * (1 + σ) * n2 ^ (1 / 2 : ℝ) * u_norm ^ 2) +
        2 * (C_cone * (1 + σ) * n1 ^ (1 / 2 : ℝ) * u_norm ^ 2) := by linarith
    _ ≤ 2 * (C_cone * (1 + σ) * (Real.sqrt (2 * (L : ℝ) + 3) * nh ^ (1 / 2 : ℝ)) * u_norm ^ 2) +
        2 * (C_cone * (1 + σ) * (Real.sqrt (2 * (L : ℝ) + 3) * nh ^ (1 / 2 : ℝ)) * u_norm ^ 2) := by
        gcongr
    _ = (4 * C_cone * Real.sqrt (2 * (L : ℝ) + 3)) * (1 + σ) * nh ^ (1 / 2 : ℝ) * u_norm ^ 2 := by
        ring

/-- **Boundary chart Savaré shift estimate**: for a single Lipschitz boundary chart `(e, φ, a, b)`
and smooth cutoff `\psi` supported inside `e⁻¹(normalCylinder a b)`, every Steklov eigenfunction `u`
satisfies `\int_{\Omega \cap (\Omega - h)} \|\nabla(\psi u)(y + h) - \nabla(\psi u)(y)\|^2 \le
C (1 + \sigma) \|h\|^{1/2} \|u\|^2` for all sufficiently small `h`. -/
theorem exists_boundary_chart_shift_bound
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hchart : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_cpt : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ e ⁻¹' normalCylinder a b)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ (σ : ℝ) (u : W1p volume Ω 2), IsSteklovEigenfunction hΩ hb σ u →
        ∀ h ∈ ball (0 : WithLp 2 (ℝ × E)) r,
          ∫⁻ x in ((Ω : Set (WithLp 2 (ℝ × E))) ∩
              ((· + h) ⁻¹' (Ω : Set (WithLp 2 (ℝ × E))))),
            ENNReal.ofReal
              (‖W1p.gradient (W1p.contDiffSMul ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) u)
                (x + h) -
                W1p.gradient (W1p.contDiffSMul ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) u)
                x‖ ^ 2) ∂volume ≤
              ENNReal.ofReal (C * (1 + σ) * ‖h‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ 2) := by
  let O : Opens (WithLp 2 (ℝ × E)) := normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩
  let K : Set (WithLp 2 (ℝ × E)) := e '' tsupport ψ
  have hK_cpt : IsCompact K := hψ_cpt.image e.continuous
  have hK_sub : K ⊆ normalCylinder a b := by rintro z ⟨y, hy, rfl⟩; exact hψ_sub hy
  obtain ⟨ε, hε, hε_cyl⟩ :=
    hK_cpt.exists_cthickening_subset_open (isOpen_normalCylinder a b) hK_sub
  let δ_cone : ℝ := min (ε / 2) 1
  have hδ_cone : 0 < δ_cone := lt_min (half_pos hε) zero_lt_one
  have hK'_sub : cthickening (ε / 2) K ⊆ normalCylinder a b :=
    (cthickening_mono (by linarith) K).trans hε_cyl
  obtain ⟨C_cone, hC_cone_pos, hcone_bound⟩ :=
    exists_boundary_chart_cone_shift_bound hΩ hb hchart hψ hψ_cpt hψ_sub hM hψM hgM hε hε_cyl
  let r : ℝ := δ_cone / (2 * (L : ℝ) + 4)
  have hr : 0 < r := div_pos hδ_cone (by positivity)
  let C : ℝ := 4 * C_cone * Real.sqrt (2 * (L : ℝ) + 3)
  have hC : 0 < C := by positivity
  refine ⟨r, C, hr, hC, fun σ u hu h hh ↦ ?_⟩
  have hσ : 0 ≤ σ := nonneg_of_isSteklovEigenvalue ((isSteklovEigenvalue_def hΩ hb σ).mpr ⟨u, hu⟩)
  by_cases hh0 : h = 0
  · subst hh0; simp [sub_self]
  have hh_lt : ‖h‖ < r := by simpa [mem_ball, dist_zero_right] using hh
  let zh : WithLp 2 (ℝ × E) := e.linearIsometryEquiv h
  have hzh_norm : ‖zh‖ = ‖h‖ := e.linearIsometryEquiv.norm_map h
  have hzh_pos : 0 < ‖zh‖ := by rw [hzh_norm]; exact norm_pos_iff.2 hh0
  have hzh_lt_eps : ‖zh‖ < ε / 2 :=
    ((hzh_norm.symm ▸ hh_lt).trans_le
      (div_le_self hδ_cone.le (by linarith [L.coe_nonneg]))).trans_le (min_le_left _ _)
  obtain ⟨h₁, hh₁_cone, hh₁_le, hh₁_le3, hh₂_cone, hh₂_le, hh₂_le3⟩ :=
    boundary_chart_cone_vecs L zh hzh_pos (hzh_norm.symm ▸ hh_lt)
  let w : W1p volume O 2 :=
    W1p.lipschitzChartLocalizeL hchart ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) hψ_sub u
  have hbd₁ := hcone_bound σ u hu h₁ hh₁_cone hh₁_le
  have hbd₂ := hcone_bound σ u hu (h₁ + zh) hh₂_cone hh₂_le
  have hpush := boundary_chart_shift_push_lintegral hchart hψ hψ_sub hM hψM hgM hK'_sub u hzh_lt_eps
  have hdec := boundary_chart_cone_decomp_le hchart.lipschitzWith w zh h₁ hh₁_cone hh₂_cone
  have hcomb := boundary_chart_combine_rpow_le hC_cone_pos hσ
    (hzh_norm ▸ hh₁_le3) (hzh_norm ▸ hh₂_le3) hbd₁ hbd₂
  exact hpush.trans <| hdec.trans <|
    (ENNReal.ofReal_add (by positivity) (by positivity)).symm.trans_le
      (ENNReal.ofReal_le_ofReal hcomb)

/-- Combine shift bounds on the pieces of a finite decomposition `u = u₀ + ∑ p ∈ t.attach, u_ch p`
into a single shift bound on `u`. -/
private lemma savare_partition_shift_bound
    {Ω : Opens (WithLp 2 (ℝ × E))}
    {t : Finset (WithLp 2 (ℝ × E))}
    {u u₀ : W1p volume Ω 2} {u_ch : {x // x ∈ t} → W1p volume Ω 2}
    (hu_decomp : u = u₀ + ∑ p ∈ t.attach, u_ch p)
    {C₀ : ℝ} (hC₀ : 0 < C₀) {C_ch : (x : WithLp 2 (ℝ × E)) → x ∈ t → ℝ}
    (hC_ch : ∀ x (hx : x ∈ t), 0 < C_ch x hx)
    {σ : ℝ} (hσ : 0 ≤ σ) {h : WithLp 2 (ℝ × E)}
    (hbd₀ : ∫⁻ y in ((Ω : Set _) ∩ ((· + h) ⁻¹' (Ω : Set _))),
        ENNReal.ofReal (‖W1p.gradient u₀ (y + h) - W1p.gradient u₀ y‖ ^ 2) ∂volume ≤
          ENNReal.ofReal (C₀ * (1 + σ) * ‖h‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ 2))
    (hbd_ch : ∀ p : {x // x ∈ t},
      ∫⁻ y in ((Ω : Set _) ∩ ((· + h) ⁻¹' (Ω : Set _))),
        ENNReal.ofReal (‖W1p.gradient (u_ch p) (y + h) - W1p.gradient (u_ch p) y‖ ^ 2) ∂volume ≤
          ENNReal.ofReal (C_ch p.1 p.2 * (1 + σ) * ‖h‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ 2)) :
    ∫⁻ y in ((Ω : Set _) ∩ ((· + h) ⁻¹' (Ω : Set _))),
        ENNReal.ofReal (‖W1p.gradient u (y + h) - W1p.gradient u y‖ ^ 2) ∂volume ≤
      ENNReal.ofReal
        (((((t.card + 1 : ℕ) : ℝ) * (C₀ + ∑ p ∈ t.attach, C_ch p.1 p.2)) * (1 + σ) * ‖u‖ ^ 2) *
          ‖h‖ ^ (1 / 2 : ℝ)) := by
  classical
  let X := WithLp 2 (ℝ × E)
  set S : Set X := (Ω : Set X) ∩ ((· + h) ⁻¹' (Ω : Set X))
  have hgrad_decomp : W1p.gradient u =ᵐ[volume.restrict (Ω : Set X)]
      fun y ↦ W1p.gradient u₀ y + ∑ p ∈ t.attach, W1p.gradient (u_ch p) y := by
    have hg : W1p.gradient u = W1p.gradient u₀ + ∑ p ∈ t.attach, W1p.gradient (u_ch p) := by
      conv_lhs => rw [hu_decomp]
      simp only [← W1p.gradientL_apply, map_add, map_sum]
    have hcoe_sum : ∀ (s : Finset {x // x ∈ t})
        (f : {x // x ∈ t} → Lp X 2 (volume.restrict (Ω : Set X))),
        (∑ p ∈ s, f p : Lp X 2 (volume.restrict (Ω : Set X))) =ᵐ[volume.restrict (Ω : Set X)]
          fun y ↦ ∑ p ∈ s, f p y := by
      intro s f
      induction s using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero X 2 (volume.restrict (Ω : Set X))] with y hy
        simpa using hy
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (f a) (∑ p ∈ s, f p), ih] with y hy1 hy2
        rw [hy1, Pi.add_apply, hy2, Finset.sum_insert ha]
    rw [hg]
    filter_upwards [Lp.coeFn_add (W1p.gradient u₀) (∑ p ∈ t.attach, W1p.gradient (u_ch p)),
      hcoe_sum t.attach (fun p ↦ W1p.gradient (u_ch p))] with y hadd hsum
    rw [hadd, Pi.add_apply, hsum]
  have hg1 : ∀ᵐ y ∂volume.restrict S,
      W1p.gradient u y = W1p.gradient u₀ y + ∑ p ∈ t.attach, W1p.gradient (u_ch p) y :=
    (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)) hgrad_decomp
  have hg2 : ∀ᵐ y ∂volume.restrict S,
      W1p.gradient u (y + h) =
        W1p.gradient u₀ (y + h) + ∑ p ∈ t.attach, W1p.gradient (u_ch p) (y + h) := by
    have hqmp := ((measurePreserving_add_right (volume : Measure X) h).restrict_preimage
      Ω.isOpen.measurableSet).quasiMeasurePreserving
    exact (ae_mono (Measure.restrict_mono inter_subset_right le_rfl)) (hqmp.ae_eq_comp hgrad_decomp)
  have hpt : ∀ᵐ y ∂volume.restrict S,
      ENNReal.ofReal (‖W1p.gradient u (y + h) - W1p.gradient u y‖ ^ 2) ≤
      ENNReal.ofReal ((t.card + 1 : ℕ) : ℝ) *
        (ENNReal.ofReal (‖W1p.gradient u₀ (y + h) - W1p.gradient u₀ y‖ ^ 2) +
          ∑ p ∈ t.attach,
            ENNReal.ofReal (‖W1p.gradient (u_ch p) (y + h) - W1p.gradient (u_ch p) y‖ ^ 2)) := by
    filter_upwards [hg1, hg2] with y hy1 hy2
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_add (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsub_eq : W1p.gradient u (y + h) - W1p.gradient u y =
        (W1p.gradient u₀ (y + h) - W1p.gradient u₀ y) +
        ∑ p ∈ t.attach, (W1p.gradient (u_ch p) (y + h) - W1p.gradient (u_ch p) y) := by
      rw [hy1, hy2, add_sub_add_comm, ← Finset.sum_sub_distrib]
    rw [hsub_eq]
    let g : Option {x // x ∈ t} → ℝ := fun o ↦
      o.elim ‖W1p.gradient u₀ (y + h) - W1p.gradient u₀ y‖
        fun p ↦ ‖W1p.gradient (u_ch p) (y + h) - W1p.gradient (u_ch p) y‖
    have htri : ‖(W1p.gradient u₀ (y + h) - W1p.gradient u₀ y) +
          ∑ p ∈ t.attach, (W1p.gradient (u_ch p) (y + h) - W1p.gradient (u_ch p) y)‖ ≤
        ∑ o ∈ (Finset.univ : Finset (Option {x // x ∈ t})), g o := by
      rw [Fintype.sum_option]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    have hcs : (∑ o ∈ (Finset.univ : Finset (Option {x // x ∈ t})), g o) ^ 2 ≤
        ((Finset.univ : Finset (Option {x // x ∈ t})).card : ℝ) *
          ∑ o ∈ (Finset.univ : Finset (Option {x // x ∈ t})), (g o) ^ 2 := by
      simpa using _root_.sq_sum_le_card_mul_sum_sq
        (s := (Finset.univ : Finset (Option {x // x ∈ t}))) (f := g)
    have hcard : (Finset.univ : Finset (Option {x // x ∈ t})).card = t.card + 1 := by
      simp [Fintype.card_option, Fintype.card_coe]
    have hsum_sq : ∑ o ∈ (Finset.univ : Finset (Option {x // x ∈ t})), (g o) ^ 2 =
        ‖W1p.gradient u₀ (y + h) - W1p.gradient u₀ y‖ ^ 2 +
          ∑ p ∈ t.attach, ‖W1p.gradient (u_ch p) (y + h) - W1p.gradient (u_ch p) y‖ ^ 2 := by
      rw [Fintype.sum_option]; rfl
    have hg_nn : 0 ≤ ∑ o ∈ (Finset.univ : Finset (Option {x // x ∈ t})), g o :=
      Finset.sum_nonneg fun o _ ↦ by cases o <;> exact norm_nonneg _
    calc ‖(W1p.gradient u₀ (y + h) - W1p.gradient u₀ y) +
            ∑ p ∈ t.attach, (W1p.gradient (u_ch p) (y + h) - W1p.gradient (u_ch p) y)‖ ^ 2
        ≤ (∑ o ∈ (Finset.univ : Finset (Option {x // x ∈ t})), g o) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) hg_nn).2 htri
      _ ≤ _ := by rwa [hcard, hsum_sq] at hcs
  have haemeas_u (v : W1p volume Ω 2) :
      AEMeasurable (fun y : X ↦ ENNReal.ofReal (‖W1p.gradient v (y + h) - W1p.gradient v y‖ ^ 2))
        (volume.restrict S) := by
    have h1 : AEStronglyMeasurable (fun y : X ↦ W1p.gradient v y) (volume.restrict S) :=
      (Lp.aestronglyMeasurable (W1p.gradient v)).mono_measure
        (Measure.restrict_mono inter_subset_left le_rfl)
    have h2 : AEStronglyMeasurable (fun y : X ↦ W1p.gradient v (y + h)) (volume.restrict S) := by
      have hqmp := ((measurePreserving_add_right (volume : Measure X) h).restrict_preimage
        Ω.isOpen.measurableSet).quasiMeasurePreserving
      exact ((Lp.aestronglyMeasurable (W1p.gradient v)).comp_quasiMeasurePreserving
        hqmp).mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
    exact ENNReal.measurable_ofReal.comp_aemeasurable (((h2.sub h1).norm.pow 2).aemeasurable)
  calc ∫⁻ y in S, ENNReal.ofReal (‖W1p.gradient u (y + h) - W1p.gradient u y‖ ^ 2) ∂volume
      ≤ ∫⁻ y in S, ENNReal.ofReal ((t.card + 1 : ℕ) : ℝ) *
          (ENNReal.ofReal (‖W1p.gradient u₀ (y + h) - W1p.gradient u₀ y‖ ^ 2) +
            ∑ p ∈ t.attach, ENNReal.ofReal
              (‖W1p.gradient (u_ch p) (y + h) - W1p.gradient (u_ch p) y‖ ^ 2)) ∂volume :=
        lintegral_mono_ae hpt
    _ = ENNReal.ofReal ((t.card + 1 : ℕ) : ℝ) *
          ((∫⁻ y in S,
              ENNReal.ofReal (‖W1p.gradient u₀ (y + h) - W1p.gradient u₀ y‖ ^ 2) ∂volume) +
            ∑ p ∈ t.attach, ∫⁻ y in S, ENNReal.ofReal
              (‖W1p.gradient (u_ch p) (y + h) - W1p.gradient (u_ch p) y‖ ^ 2) ∂volume) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left' (haemeas_u u₀),
          lintegral_finsetSum' _ fun p _ ↦ haemeas_u (u_ch p)]
    _ ≤ ENNReal.ofReal ((t.card + 1 : ℕ) : ℝ) *
          (ENNReal.ofReal (C₀ * (1 + σ) * ‖h‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ 2) +
            ∑ p ∈ t.attach,
              ENNReal.ofReal (C_ch p.1 p.2 * (1 + σ) * ‖h‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ 2)) := by
        refine mul_le_mul_right (add_le_add hbd₀ ?_) _
        exact Finset.sum_le_sum fun p _ ↦ hbd_ch p
    _ = ENNReal.ofReal
          (((((t.card + 1 : ℕ) : ℝ) * (C₀ + ∑ p ∈ t.attach, C_ch p.1 p.2)) * (1 + σ) * ‖u‖ ^ 2) *
            ‖h‖ ^ (1 / 2 : ℝ)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ by
              have := (hC_ch p.1 p.2).le; positivity),
          ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun p _ ↦ by
            have := (hC_ch p.1 p.2).le; positivity),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        simp only [← Finset.sum_mul]
        ring

/-- Convert a small-shift `H^{1+1/4}` gradient bound on `u` into
`MemDomainHsScale Ω s hs0.le (by linarith) u` and the explicit `domainHsScaleNorm` estimate for
`0 < s < 1 / 4`. -/
private lemma savare_domainHsScale_of_shift
    {Ω : Opens (WithLp 2 (ℝ × E))}
    {s r_min K_tot : ℝ} (hs0 : 0 < s) (hs4 : s < 1 / 4) (hr_min : 0 < r_min) (hK_tot : 0 < K_tot)
    {C₁ C₂ : ℝ≥0∞}
    (hC₁_def : C₁ = ∫⁻ h in ball (0 : WithLp 2 (ℝ × E)) r_min,
      ENNReal.ofReal (‖h‖ ^ (1 / 2 - (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) - 2 * s)) ∂volume)
    (hC₂_def : C₂ = ∫⁻ h in (ball (0 : WithLp 2 (ℝ × E)) r_min)ᶜ,
      ENNReal.ofReal (‖h‖ ^ (-(finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) - 2 * s)) ∂volume)
    (hC₁_lt : C₁ < ⊤) (hC₂_lt : C₂ < ⊤)
    {σ : ℝ} (hσ : 0 ≤ σ) {u : W1p volume Ω 2}
    (hshift : ∀ h ∈ ball (0 : WithLp 2 (ℝ × E)) r_min,
      ∫⁻ y in ((Ω : Set _) ∩ ((· + h) ⁻¹' (Ω : Set _))),
        ENNReal.ofReal (‖W1p.gradient u (y + h) - W1p.gradient u y‖ ^ 2) ∂volume ≤
          ENNReal.ofReal ((K_tot * (1 + σ) * ‖u‖ ^ 2) * ‖h‖ ^ (1 / 2 : ℝ))) :
    MemDomainHsScale Ω s hs0.le (by linarith) u ∧
      domainHsScaleNorm Ω s hs0.le (by linarith) u ≤
        Real.sqrt (1 + C₁.toReal * K_tot + C₂.toReal * 4) * (1 + σ) * ‖u‖ := by
  let X := WithLp 2 (ℝ × E)
  have hG_L2 : ∫⁻ y in (Ω : Set X), ENNReal.ofReal (‖W1p.gradient u y‖ ^ 2) ∂volume ≤
      ENNReal.ofReal (‖u‖ ^ 2) := by
    have hsq : ∫ y in (Ω : Set X), ‖W1p.gradient u y‖ ^ 2 ∂volume = ‖W1p.gradient u‖ ^ 2 :=
      W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u
    have hint : IntegrableOn (fun y ↦ ‖W1p.gradient u y‖ ^ 2) (Ω : Set X) volume :=
      (Lp.memLp (W1p.gradient u)).norm.integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _), hsq]
    exact ENNReal.ofReal_le_ofReal
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (W1p.norm_gradient_le u))
  have hK_nn : 0 ≤ K_tot * (1 + σ) * ‖u‖ ^ 2 :=
    mul_nonneg (mul_nonneg hK_tot.le (by linarith)) (sq_nonneg ‖u‖)
  obtain ⟨_, _, hslob⟩ := slobodeckij_lintegral_le_of_shift_bound
    (Ω := Ω) (G := W1p.gradient u) (Lp.aestronglyMeasurable _)
    hr_min hs0 (by linarith) hK_nn (sq_nonneg ‖u‖) hG_L2 hshift
  rw [← hC₁_def, ← hC₂_def] at hslob
  have hs1 : s < 1 := by linarith
  have h1s : 1 ≤ 1 + σ := by linarith
  have h1s_sq : 1 ≤ (1 + σ) ^ 2 := by nlinarith
  have h1s_le_sq : 1 + σ ≤ (1 + σ) ^ 2 := by nlinarith
  have hCs_inner_pos : 0 < 1 + C₁.toReal * K_tot + C₂.toReal * 4 := by
    have h1 : 0 ≤ C₁.toReal * K_tot := mul_nonneg ENNReal.toReal_nonneg hK_tot.le
    have h2 : 0 ≤ C₂.toReal * 4 := mul_nonneg ENNReal.toReal_nonneg (by positivity)
    linarith
  have hCs_sq : Real.sqrt (1 + C₁.toReal * K_tot + C₂.toReal * 4) ^ 2 =
      1 + C₁.toReal * K_tot + C₂.toReal * 4 := Real.sq_sqrt hCs_inner_pos.le
  have henergy_le :
      domainH1PlusSEnergy Ω s hs0 (by linarith) u ≤
        ENNReal.ofReal
          (Real.sqrt (1 + C₁.toReal * K_tot + C₂.toReal * 4) ^ 2 * (1 + σ) ^ 2 * ‖u‖ ^ 2) := by
    rw [domainH1PlusSEnergy_def]
    have hC₁_eq : C₁ = ENNReal.ofReal C₁.toReal := (ENNReal.ofReal_toReal hC₁_lt.ne).symm
    have hC₂_eq : C₂ = ENNReal.ofReal C₂.toReal := (ENNReal.ofReal_toReal hC₂_lt.ne).symm
    calc ENNReal.ofReal (‖u‖ ^ 2) +
          ∫⁻ x, (∫⁻ y, ENNReal.ofReal (‖W1p.gradient u x - W1p.gradient u y‖ ^ 2 /
            ‖x - y‖ ^ ((finrank ℝ X : ℝ) + 2 * s)) ∂volume.restrict (Ω : Set X))
            ∂volume.restrict (Ω : Set X)
        ≤ ENNReal.ofReal (‖u‖ ^ 2) +
            (C₁ * ENNReal.ofReal (K_tot * (1 + σ) * ‖u‖ ^ 2) +
              C₂ * ENNReal.ofReal (4 * ‖u‖ ^ 2)) := add_le_add le_rfl hslob
      _ = ENNReal.ofReal (‖u‖ ^ 2 + C₁.toReal * (K_tot * (1 + σ) * ‖u‖ ^ 2) +
            C₂.toReal * (4 * ‖u‖ ^ 2)) := by
          conv_lhs => rw [hC₁_eq, hC₂_eq]
          rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (sq_nonneg ‖u‖) (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal
            (Real.sqrt (1 + C₁.toReal * K_tot + C₂.toReal * 4) ^ 2 * (1 + σ) ^ 2 * ‖u‖ ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hCs_sq]
          have h1 : ‖u‖ ^ 2 ≤ (1 + σ) ^ 2 * ‖u‖ ^ 2 :=
            le_mul_of_one_le_left (sq_nonneg _) h1s_sq
          have h2 : C₁.toReal * (K_tot * (1 + σ) * ‖u‖ ^ 2) ≤
              C₁.toReal * K_tot * (1 + σ) ^ 2 * ‖u‖ ^ 2 := by
            have := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h1s_le_sq (sq_nonneg ‖u‖))
              (mul_nonneg (ENNReal.toReal_nonneg (a := C₁)) hK_tot.le)
            linarith
          have h3 : C₂.toReal * (4 * ‖u‖ ^ 2) ≤ C₂.toReal * 4 * (1 + σ) ^ 2 * ‖u‖ ^ 2 := by
            have := mul_le_mul_of_nonneg_left
              (le_mul_of_one_le_left (sq_nonneg ‖u‖) h1s_sq)
              (mul_nonneg (ENNReal.toReal_nonneg (a := C₂)) (by positivity : (0 : ℝ) ≤ 4))
            linarith
          linarith
  have hfin : domainH1PlusSEnergy Ω s hs0 (by linarith) u ≠ ⊤ :=
    (henergy_le.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨(memDomainHsScale_iff_of_pos_of_lt_one hs0 hs1 u).2 hfin, ?_⟩
  rw [domainHsScaleNorm_of_pos_of_lt_one hs0 hs1 u]
  have htoReal : (domainH1PlusSEnergy Ω s hs0 (by linarith) u).toReal ≤
      Real.sqrt (1 + C₁.toReal * K_tot + C₂.toReal * 4) ^ 2 * (1 + σ) ^ 2 * ‖u‖ ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (1 + C₁.toReal * K_tot + C₂.toReal * 4) ^ 2 *
        (1 + σ) ^ 2 * ‖u‖ ^ 2 := by positivity
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henergy_le).trans_eq
      (ENNReal.toReal_ofReal hnn)
  calc Real.sqrt (domainH1PlusSEnergy Ω s hs0 (by linarith) u).toReal
      ≤ Real.sqrt (Real.sqrt (1 + C₁.toReal * K_tot + C₂.toReal * 4) ^ 2 *
          (1 + σ) ^ 2 * ‖u‖ ^ 2) := Real.sqrt_le_sqrt htoReal
    _ = Real.sqrt (1 + C₁.toReal * K_tot + C₂.toReal * 4) * (1 + σ) * ‖u‖ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq (by linarith),
          Real.sqrt_sq (norm_nonneg u)]

/-- **Savaré's `H^{1+s}` shift for Steklov eigenfunctions on bounded Lipschitz domains**: for every
`0 < s < 1 / 4`, every Steklov eigenfunction `u \in H^1(\Omega)` with eigenvalue `\sigma` belongs
to `H^{1+s}(\Omega)` with
`domainHsScaleNorm Ω s hs0.le (by linarith) u ≤ Cs * (1 + σ) * ‖u‖`. -/
theorem exists_savare_steklov_shift
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {s : ℝ} (hs0 : 0 < s) (hs4 : s < 1 / 4) :
    ∃ Cs : ℝ, 0 < Cs ∧
      ∀ (σ : ℝ) (u : W1p volume Ω 2),
        IsSteklovEigenfunction hΩ hb σ u →
          MemDomainHsScale Ω s hs0.le (by linarith) u ∧
          domainHsScaleNorm Ω s hs0.le (by linarith) u ≤ Cs * (1 + σ) * ‖u‖ := by
  let X := WithLp 2 (ℝ × E)
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, hcharts, ⟨hψ₀, _, hψ₀_cpt, hψ₀_sub⟩, hψs, hsum1⟩ :=
    hΩ.exists_contDiff_partitionOfUnity hb
  obtain ⟨M₀, hM₀, hψ₀M, hg₀M⟩ :=
    (hψ₀.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψ₀_cpt
  obtain ⟨r₀, C₀, hr₀, hC₀, hbd₀⟩ :=
    exists_interior_cutoff_shift_bound hΩ hb hψ₀ hψ₀_cpt hψ₀_sub hM₀ hψ₀M hg₀M
  classical
  choose M_ch hM_ch hψM_ch hgM_ch using fun x (hx : x ∈ t) ↦
    ((hψs x hx).1.of_le (by simp)).exists_abs_le_and_norm_gradient_le (hψs x hx).2.2.1
  have hbd_chart (x : X) (hx : x ∈ t) :=
    exists_boundary_chart_shift_bound hΩ hb (hcharts x hx).2.2.1 (hψs x hx).1 (hψs x hx).2.2.1
      ((hψs x hx).2.2.2.trans (preimage_mono (normalCylinder_mono
        (by nlinarith [((Set.isLipschitzChartWith_iff ..).1 (hcharts x hx).2.2.1).2.1,
          L.coe_nonneg]) le_rfl)))
      (hM_ch x hx) (hψM_ch x hx) (hgM_ch x hx)
  choose r_ch C_ch hr_ch hC_ch hbd_ch using hbd_chart
  have hr_min_ex : ∃ r_min : ℝ, 0 < r_min ∧ r_min ≤ r₀ ∧ ∀ x (hx : x ∈ t), r_min ≤ r_ch x hx := by
    refine ⟨Finset.inf' (t.attach.image (fun p ↦ r_ch p.1 p.2) ∪ {r₀}) (by simp) id, ?_, ?_, ?_⟩
    · rw [Finset.lt_inf'_iff]
      intro y hy
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_singleton] at hy
      rcases hy with ⟨x, hx, rfl⟩ | rfl
      · exact hr_ch x hx
      · exact hr₀
    · exact Finset.inf'_le id (by simp)
    · intro x hx
      exact Finset.inf'_le id
        (Finset.mem_union_left ({r₀} : Finset ℝ)
          (Finset.mem_image.2 ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩))
  obtain ⟨r_min, hr_min, hr_min_0, hr_min_ch⟩ := hr_min_ex
  let K_tot : ℝ := ((t.card + 1 : ℕ) : ℝ) * (C₀ + ∑ p ∈ t.attach, C_ch p.1 p.2)
  have hK_tot : 0 < K_tot := by
    have hsum_nn : 0 ≤ ∑ p ∈ t.attach, C_ch p.1 p.2 :=
      Finset.sum_nonneg fun p _ ↦ (hC_ch p.1 p.2).le
    have hcard : (0 : ℝ) < ((t.card + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos _)
    exact mul_pos hcard (by linarith)
  set d : ℝ := (finrank ℝ X : ℝ)
  obtain ⟨C₁, hC₁_def⟩ : ∃ C₁ : ℝ≥0∞,
      C₁ = ∫⁻ h in ball (0 : X) r_min, ENNReal.ofReal (‖h‖ ^ (1 / 2 - d - 2 * s)) ∂volume :=
    ⟨_, rfl⟩
  obtain ⟨C₂, hC₂_def⟩ : ∃ C₂ : ℝ≥0∞,
      C₂ = ∫⁻ h in (ball (0 : X) r_min)ᶜ, ENNReal.ofReal (‖h‖ ^ (-d - 2 * s)) ∂volume :=
    ⟨_, rfl⟩
  have hC₁_lt : C₁ < ⊤ := by
    rw [hC₁_def]
    have heq : 1 / 2 - d - 2 * s = -(d + 2 * s - 1 / 2) := by ring
    simp only [heq]
    exact setLIntegral_ofReal_norm_rpow_ball_lt_top (by dsimp only [d]; linarith) hr_min
  have hC₂_lt : C₂ < ⊤ := by
    rw [hC₂_def]
    have heq : -d - 2 * s = -(d + 2 * s) := by ring
    simp only [heq]
    exact setLIntegral_ofReal_norm_rpow_compl_ball_lt_top (by dsimp only [d]; linarith) hr_min
  have hCs_pos : 0 < Real.sqrt (1 + C₁.toReal * K_tot + C₂.toReal * 4) := by
    have h1 : 0 ≤ C₁.toReal * K_tot := mul_nonneg ENNReal.toReal_nonneg hK_tot.le
    have h2 : 0 ≤ C₂.toReal * 4 := mul_nonneg ENNReal.toReal_nonneg (by positivity)
    exact Real.sqrt_pos.2 (by linarith)
  refine ⟨Real.sqrt (1 + C₁.toReal * K_tot + C₂.toReal * 4), hCs_pos, fun σ u hu ↦ ?_⟩
  have hσ : 0 ≤ σ := nonneg_of_isSteklovEigenvalue ((isSteklovEigenvalue_def hΩ hb σ).mpr ⟨u, hu⟩)
  let u₀ : W1p volume Ω 2 := W1p.contDiffSMul ψ₀ hψ₀ hM₀ (fun x _ ↦ hψ₀M x) (fun x _ ↦ hg₀M x) u
  let u_ch : {x // x ∈ t} → W1p volume Ω 2 := fun p ↦
    W1p.contDiffSMul (ψ p.1) (hψs p.1 p.2).1 (hM_ch p.1 p.2)
      (fun y _ ↦ hψM_ch p.1 p.2 y) (fun y _ ↦ hgM_ch p.1 p.2 y) u
  have hu_decomp : u = u₀ + ∑ p ∈ t.attach, u_ch p := by
    refine W1p.ext_value (Lp.ext ?_)
    have hsum_val : W1p.value (u₀ + ∑ p ∈ t.attach, u_ch p) =
        W1p.value u₀ + ∑ p ∈ t.attach, W1p.value (u_ch p) := by
      simp only [← W1p.valueL_apply, map_add, map_sum]
    have hcoe_sum : ∀ (s : Finset {x // x ∈ t})
        (f : {x // x ∈ t} → Lp ℝ 2 (volume.restrict (Ω : Set X))),
        (∑ p ∈ s, f p : Lp ℝ 2 (volume.restrict (Ω : Set X))) =ᵐ[volume.restrict (Ω : Set X)]
          fun y ↦ ∑ p ∈ s, f p y := by
      intro s f
      induction s using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set X))] with y hy
        simpa using hy
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (f a) (∑ p ∈ s, f p), ih] with y hy1 hy2
        rw [hy1, Pi.add_apply, hy2, Finset.sum_insert ha]
    have hval_all : ∀ᵐ y ∂volume.restrict (Ω : Set X),
        ∀ p : {x // x ∈ t}, W1p.value (u_ch p) y = ψ p.1 y * W1p.value u y := by
      rw [ae_all_iff]
      intro p
      filter_upwards [W1p.value_contDiffSMul_ae (hψs p.1 p.2).1 (hM_ch p.1 p.2)
        (fun y _ ↦ hψM_ch p.1 p.2 y) (fun y _ ↦ hgM_ch p.1 p.2 y) u] with y hy
      simpa [u_ch, smul_eq_mul] using hy
    rw [hsum_val]
    filter_upwards [Lp.coeFn_add (W1p.value u₀) (∑ p ∈ t.attach, W1p.value (u_ch p)),
      hcoe_sum t.attach (fun p ↦ W1p.value (u_ch p)),
      W1p.value_contDiffSMul_ae hψ₀ hM₀ (fun x _ ↦ hψ₀M x) (fun x _ ↦ hg₀M x) u,
      hval_all, ae_restrict_mem Ω.isOpen.measurableSet] with y hadd hsum hu0 hall hyΩ
    rw [hadd, Pi.add_apply, hsum, hu0, smul_eq_mul]
    have hsum_eq : ∑ p ∈ t.attach, W1p.value (u_ch p) y =
        (∑ x ∈ t, ψ x y) * W1p.value u y := by
      calc ∑ p ∈ t.attach, W1p.value (u_ch p) y
          = ∑ p ∈ t.attach, ψ p.1 y * W1p.value u y := Finset.sum_congr rfl fun p _ ↦ hall p
        _ = (∑ p ∈ t.attach, ψ p.1 y) * W1p.value u y := (Finset.sum_mul ..).symm
        _ = (∑ x ∈ t, ψ x y) * W1p.value u y := by rw [Finset.sum_attach t (fun x ↦ ψ x y)]
    rw [hsum_eq, ← add_mul, hsum1 y (subset_closure hyΩ), one_mul]
  refine savare_domainHsScale_of_shift hs0 hs4 hr_min hK_tot hC₁_def hC₂_def hC₁_lt hC₂_lt hσ
    fun h hh ↦ savare_partition_shift_bound hu_decomp hC₀ hC_ch hσ
      (hbd₀ σ u hu h (ball_subset_ball hr_min_0 hh))
      (fun p ↦ hbd_ch p.1 p.2 σ u hu h (ball_subset_ball (hr_min_ch p.1 p.2) hh))

end SavareSteklovShift

end TauCeti
