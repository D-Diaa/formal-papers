/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.EllipticPDE.SchrodingerGroundState
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.PDE.EnergyForm.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.EllipticPDE.BoundaryCalderonZygmund
import PaperLib.Analysis.EllipticPDE.C11Sobolev
import PaperLib.Analysis.EllipticPDE.DirichletBootstrap
import PaperLib.Analysis.EllipticPDE.DirichletFlattening
import PaperLib.Analysis.EllipticPDE.DirichletHaar
import PaperLib.Analysis.EllipticPDE.DirichletLocal
import PaperLib.Analysis.EllipticPDE.NonDivergence
import PaperLib.Analysis.EllipticPDE.SchrodingerSpectral
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Topology.Piecewise
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.LipschitzDomain.Morrey
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.HolderEmbedding
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Global `W^{2,Q}` and `C¹` Extension for Schrödinger Eigenfunctions on `C^{1,1}` Domains

This module upgrades weak Dirichlet eigenfunctions `u ∈ H¹₀(Ω)` of `-Δ + V` on a bounded
`C^{1,1}` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) with bounded potential `V ∈ L^∞(Ω)` to global `W^{2,Q}(Ω)`
regularity for every `1 < Q < ∞`, and thence to a compactly supported global `C¹(ℝⁿ)` extension
vanishing on `∂Ω`:

* `EllipticPDE.exists_wkp2_boot_schrodinger_eigenfunction`: global `W^{2,Q}(Ω) ∩ W^{1,Q}_0(Ω)`
  bootstrap for all `1 < Q < ∞`.
* `EllipticPDE.exists_contDiff_one_extension_of_schrodinger_eigenfunction`: existence of a
  compactly supported `C¹(ℝⁿ)` extension agreeing a.e. with `u` on `Ω` and vanishing on `∂Ω`.
* `EllipticPDE.IsSchrodingerGroundState.exists_contDiff_one_extension`: combines boundary `C¹`
  extension with the `C²(Ω)` strictly positive ground state from `SchrodingerGroundState`.
* `EllipticPDE.c11_schrodinger_eigenfunction_ball_witness`: harmonic-oscillator witness on the
  Euclidean unit ball `B₁(0) ⊆ ℝⁿ`.
-/

public section

noncomputable section

open Bornology ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff Convolution ENNReal Gradient NNReal Real RealInnerProductSpace Topology

namespace EllipticPDE

/-! ### 1. Lifting weak eigenfunctions to `W^{2,2}` and global `W^{2,Q}` bootstrap -/

section Bootstrap

private lemma ae_abs_le_top_bound_eig {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |V x| ≤ (eLpNorm V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set _))).toReal + 1 := by
  filter_upwards [ae_le_eLpNormEssSup (f := V)
    (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx
  have h1 : ‖V x‖ ≤ (eLpNorm V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set _))).toReal :=
    (ENNReal.toReal_le_toReal eNorm_ne_top hV.eLpNorm_lt_top.ne).2
      (hx.trans eLpNormEssSup_le_eLpNorm_top)
  rw [Real.norm_eq_abs] at h1
  linarith

private lemma energyFormH1_schrodinger_eq_eig {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (u v : W1p volume Ω 2) :
    energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 V u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ + V x * W1p.value u x * W1p.value v x := by
  rw [energyFormH1_def]
  refine integral_congr_ae ?_
  filter_upwards with x
  simp only [energyIntegrand_apply, jetField_apply, matrixBilinearForm_one_apply, driftForm_apply,
    Pi.zero_apply, inner_zero_left, zero_mul, add_zero, massForm_apply]
  rw [show (W1p.gradient v x).ofLp ⬝ᵥ (W1p.gradient u x).ofLp =
    ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]]

private lemma w1p_eq_of_shifted_bilin_eq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u₁ u₂ w : W1p volume Ω 2) (hw : w = u₁ - u₂)
    (h1 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), W1p.value u₁ x * W1p.value w x) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪W1p.gradient u₁ x, W1p.gradient w x⟫_ℝ) =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), W1p.value u₂ x * W1p.value w x) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪W1p.gradient u₂ x, W1p.gradient w x⟫_ℝ)) :
    u₁ = u₂ := by
  have hw_val : W1p.value w =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ W1p.value u₁ x - W1p.value u₂ x := by
    have hvw : W1p.value w = W1p.value u₁ - W1p.value u₂ := by
      rw [hw]; simp only [← W1p.valueL_apply, map_sub]
    rw [hvw]
    exact Lp.coeFn_sub (W1p.value u₁) (W1p.value u₂)
  have hw_grad : W1p.gradient w =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ W1p.gradient u₁ x - W1p.gradient u₂ x := by
    rw [hw, W1p.gradient_sub]
    exact Lp.coeFn_sub (W1p.gradient u₁) (W1p.gradient u₂)
  have hv_norm : ‖W1p.value w‖ ^ 2 =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), W1p.value u₁ x * W1p.value w x) -
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), W1p.value u₂ x * W1p.value w x := by
    rw [← real_inner_self_eq_norm_sq, W1p.inner_value_eq_setIntegral]
    have hi₁ : Integrable (fun x ↦ W1p.value u₁ x * W1p.value w x)
        (volume.restrict (Ω : Set _)) :=
      (Lp.memLp (W1p.value u₁)).integrable_mul (Lp.memLp (W1p.value w))
    have hi₂ : Integrable (fun x ↦ W1p.value u₂ x * W1p.value w x)
        (volume.restrict (Ω : Set _)) :=
      (Lp.memLp (W1p.value u₂)).integrable_mul (Lp.memLp (W1p.value w))
    rw [← integral_sub hi₁ hi₂]
    refine integral_congr_ae ?_
    filter_upwards [hw_val] with x hx
    rw [hx]; ring
  have hg_norm : ‖W1p.gradient w‖ ^ 2 =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪W1p.gradient u₁ x, W1p.gradient w x⟫_ℝ) -
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪W1p.gradient u₂ x, W1p.gradient w x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hi₁ : Integrable (fun x ↦ ⟪W1p.gradient u₁ x, W1p.gradient w x⟫_ℝ)
        (volume.restrict (Ω : Set _)) :=
      (Lp.memLp (W1p.gradient u₁)).integrable_inner (Lp.memLp (W1p.gradient w))
    have hi₂ : Integrable (fun x ↦ ⟪W1p.gradient u₂ x, W1p.gradient w x⟫_ℝ)
        (volume.restrict (Ω : Set _)) :=
      (Lp.memLp (W1p.gradient u₂)).integrable_inner (Lp.memLp (W1p.gradient w))
    rw [← integral_sub hi₁ hi₂]
    refine integral_congr_ae ?_
    filter_upwards [hw_grad] with x hx
    rw [hx, inner_sub_left]
  have hsum : ‖W1p.value w‖ ^ 2 + ‖W1p.gradient w‖ ^ 2 = 0 := by
    rw [hv_norm, hg_norm, sub_add_sub_comm, h1, sub_self]
  have hv0 : ‖W1p.value w‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖W1p.value w‖, sq_nonneg ‖W1p.gradient w‖]
  have hw_val0 : W1p.value w = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hv0)
  rw [← sub_eq_zero]
  apply W1p.ext_value
  rw [← hw, hw_val0, ← W1p.valueL_apply, map_zero]

private lemma wkp_firstOrder_eq_of_shifted_weak {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (U₀ : Wkp volume Ω 2 2) (u : W1p volume Ω 2)
    (fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hU₀ : ∀ φ ∈ w1p0Submodule volume Ω 2,
      1 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), Wkp.value 2 U₀ x * W1p.value φ x) +
      1 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (Wkp.firstOrder 1 U₀) x, W1p.gradient φ x⟫_ℝ) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), fLp x * W1p.value φ x)
    (hu : ∀ φ ∈ w1p0Submodule volume Ω 2,
      1 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), W1p.value u x * W1p.value φ x) +
      1 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient u x, W1p.gradient φ x⟫_ℝ) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), fLp x * W1p.value φ x)
    (hw_mem : Wkp.firstOrder 1 U₀ - u ∈ w1p0Submodule volume Ω 2) :
    Wkp.firstOrder 1 U₀ = u := by
  let w : W1p volume Ω 2 := Wkp.firstOrder 1 U₀ - u
  refine w1p_eq_of_shifted_bilin_eq (Wkp.firstOrder 1 U₀) u w rfl ?_
  have h1 := hU₀ w hw_mem
  have h2 := hu w hw_mem
  rw [one_mul, one_mul, ← Wkp.value_firstOrder 1 U₀] at h1
  rw [one_mul, one_mul] at h2
  exact h1.trans h2.symm

private lemma schrodinger_weak_to_shifted_weak {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {lam : ℝ} {u : W1p0 volume Ω 2}
    (hu : ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 V (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
        lam * ⟪W1p.value (u : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_def : ∀ x, f x = (1 + lam - V x) * W1p.value (u : W1p volume Ω 2) x)
    (fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f) :
    ∀ φ ∈ w1p0Submodule volume Ω 2,
      1 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        W1p.value (u : W1p volume Ω 2) x * W1p.value φ x) +
      1 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (u : W1p volume Ω 2) x, W1p.gradient φ x⟫_ℝ) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), fLp x * W1p.value φ x := by
  intro φ hφ
  have huv := hu ⟨φ, hφ⟩
  rw [energyFormH1_schrodinger_eq_eig, W1p.inner_value_eq_setIntegral] at huv
  have hi_grad : Integrable (fun x ↦
      ⟪W1p.gradient (u : W1p volume Ω 2) x, W1p.gradient φ x⟫_ℝ)
      (volume.restrict (Ω : Set _)) :=
    (Lp.memLp (W1p.gradient (u : W1p volume Ω 2))).integrable_inner (Lp.memLp (W1p.gradient φ))
  have hi_pot : Integrable (fun x ↦
      V x * W1p.value (u : W1p volume Ω 2) x * W1p.value φ x)
      (volume.restrict (Ω : Set _)) := by
    have huv2 : MemLp (fun x ↦ W1p.value (u : W1p volume Ω 2) x * W1p.value φ x) 1
        (volume.restrict (Ω : Set _)) :=
      (Lp.memLp (W1p.value (u : W1p volume Ω 2))).fun_mul (Lp.memLp (W1p.value φ))
    simpa [mul_assoc] using memLp_one_iff_integrable.1 (hV.fun_mul huv2)
  have hi_uv : Integrable (fun x ↦ W1p.value (u : W1p volume Ω 2) x * W1p.value φ x)
      (volume.restrict (Ω : Set _)) :=
    (Lp.memLp (W1p.value (u : W1p volume Ω 2))).integrable_mul (Lp.memLp (W1p.value φ))
  rw [integral_add hi_grad hi_pot] at huv
  have hrhs : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), fLp x * W1p.value φ x =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (1 + lam) * (W1p.value (u : W1p volume Ω 2) x * W1p.value φ x) -
        V x * W1p.value (u : W1p volume Ω 2) x * W1p.value φ x := by
    refine integral_congr_ae ?_
    filter_upwards [hf_ae] with x hx
    rw [hx, hf_def]
    ring
  rw [hrhs, integral_sub (hi_uv.const_mul (1 + lam)) hi_pot, integral_const_mul, one_mul, one_mul]
  linarith

private lemma strongNonDivergenceOp_eq_zero_of_shifted_eq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam : ℝ} (U₀ : Wkp volume Ω 2 2) (u : W1p volume Ω 2)
    (hfirst : Wkp.firstOrder 1 U₀ = u)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_def : ∀ x, f x = (1 + lam - V x) * W1p.value u x)
    (fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f)
    (hstr : (1 : ℝ) • Wkp.value 2 U₀ - (1 : ℝ) • wkpWeakLaplacian U₀ = fLp) :
    strongNonDivergenceOp (fun _ ↦ 1) 0 (fun x ↦ lam - V x) U₀
      =ᵐ[volume.restrict (Ω : Set _)] (0 : EuclideanSpace ℝ (Fin n) → ℝ) := by
  have hcoe_U₀ : (Wkp.value 2 U₀ : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] W1p.value u := by
    have heq : Wkp.value 2 U₀ = W1p.value u :=
      (Wkp.value_firstOrder 1 U₀).symm.trans (congrArg W1p.value hfirst)
    rw [heq]
  have hval_pt : (((1 : ℝ) • Wkp.value 2 U₀ - (1 : ℝ) • wkpWeakLaplacian U₀ :
      Lp ℝ 2 (volume.restrict (Ω : Set _))) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] (fLp : EuclideanSpace ℝ (Fin n) → ℝ) := by
    rw [hstr]
  have hlap : (wkpWeakLaplacian U₀ : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ (V x - lam) * Wkp.value 2 U₀ x := by
    filter_upwards [hval_pt,
      Lp.coeFn_sub ((1 : ℝ) • Wkp.value 2 U₀) ((1 : ℝ) • wkpWeakLaplacian U₀),
      Lp.coeFn_smul (1 : ℝ) (Wkp.value 2 U₀),
      Lp.coeFn_smul (1 : ℝ) (wkpWeakLaplacian U₀),
      hf_ae, hcoe_U₀] with x hval hsub hsm1 hsm2 hf hxU
    rw [hsub, Pi.sub_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      at hval
    rw [hf, hf_def, ← hxU] at hval
    linarith
  filter_upwards [PaperLib.Analysis.EllipticPDE.wkpWeakLaplacian_ae_eq_strongNonDivergenceOp U₀,
    hlap] with x h1 h2
  rw [strongNonDivergenceOp_apply]
  have h1' : (wkpWeakLaplacian U₀ : _ → ℝ) x =
      strongNonDivergenceOp (fun _ ↦ 1) 0 0 U₀ x := h1
  rw [strongNonDivergenceOp_apply] at h1'
  simp only [Pi.zero_apply, inner_zero_left, zero_mul, add_zero] at h1' ⊢
  rw [← h1', h2]
  ring

private lemma exists_wkp2_two_schrodinger_eigenfunction {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {lam : ℝ} {u : W1p0 volume Ω 2}
    (hu : ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 V (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
        lam * ⟪W1p.value (u : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ) :
    ∃ U₀ : Wkp volume Ω 2 2,
      HasZeroDirichletTrace U₀ ∧
      Wkp.firstOrder 1 U₀ = (u : W1p volume Ω 2) ∧
      strongNonDivergenceOp (fun _ ↦ 1) 0 (fun x ↦ lam - V x) U₀
        =ᵐ[volume.restrict (Ω : Set _)] (0 : EuclideanSpace ℝ (Fin n) → ℝ) := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ (1 + lam - V x) * W1p.value (u : W1p volume Ω 2) x
  have hf_mem : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    ((memLp_top_const (1 + lam)).sub hV).fun_mul (Lp.memLp _)
  let fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := hf_mem.toLp f
  obtain ⟨U₀, ⟨hU₀_tr, hU₀_eq⟩, -⟩ :=
    PaperLib.Analysis.EllipticPDE.IsC11Domain.existsUnique_dirichlet_shiftedLaplacian_weak hΩ
      zero_lt_one zero_lt_one fLp
  have hu_shifted :=
    schrodinger_weak_to_shifted_weak hV hu (fun _ ↦ rfl) fLp hf_mem.coeFn_toLp
  have hw_mem : Wkp.firstOrder 1 U₀ - (u : W1p volume Ω 2) ∈ w1p0Submodule volume Ω 2 :=
    (w1p0Submodule volume Ω 2).sub_mem (hasZeroDirichletTrace_iff.1 hU₀_tr) u.2
  have hfirst : Wkp.firstOrder 1 U₀ = (u : W1p volume Ω 2) :=
    wkp_firstOrder_eq_of_shifted_weak U₀ (u : W1p volume Ω 2) fLp hU₀_eq hu_shifted hw_mem
  have hstr : (1 : ℝ) • Wkp.value 2 U₀ - (1 : ℝ) • wkpWeakLaplacian U₀ = fLp :=
    (PaperLib.Analysis.EllipticPDE.shiftedLaplacian_eq_iff_forall_mem_w1p0 1 1 U₀ fLp).2 hU₀_eq
  exact ⟨U₀, hU₀_tr, hfirst,
    strongNonDivergenceOp_eq_zero_of_shifted_eq U₀ (u : W1p volume Ω 2) hfirst
      (fun _ ↦ rfl) fLp hf_mem.coeFn_toLp hstr⟩

/-- **Global `W^{2,Q}` regularity bootstrap for weak Schrödinger eigenfunctions.**
If `u ∈ H¹₀(Ω)` solves the weak eigenvalue equation `∫_Ω (⟪∇u, ∇v⟫ + V u v) = λ ∫_Ω u v` on a
bounded `C^{1,1}` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) with `V ∈ L^∞(Ω)`, then for every `1 < Q < ∞`, `u`
admits a representative in `W^{2,Q}(Ω) ∩ W^{1,Q}_0(Ω)`. -/
theorem exists_wkp2_boot_schrodinger_eigenfunction {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {lam : ℝ} {u : W1p0 volume Ω 2}
    (hu : ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 V (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
        lam * ⟪W1p.value (u : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    {Q : ℝ≥0∞} [Fact (1 ≤ Q)] (hQ : 1 < Q) (hQ_top : Q ≠ ⊤) :
    ∃ v : Wkp volume Ω Q 2,
      Wkp.firstOrder 1 v ∈ w1p0Submodule volume Ω Q ∧
      (Wkp.value 2 v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        W1p.value (u : W1p volume Ω 2) := by
  obtain ⟨U₀, hU₀_tr, hU₀_first, hPDE⟩ := exists_wkp2_two_schrodinger_eigenfunction hn hΩ hV hu
  let M₀ : ℝ := (eLpNorm V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set _))).toReal + 1
  have hc_meas : AEStronglyMeasurable (fun x ↦ lam - V x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    ((memLp_top_const lam).sub hV).aestronglyMeasurable
  have hc_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |lam - V x| ≤ |lam| + M₀ := by
    filter_upwards [ae_abs_le_top_bound_eig hV] with x hx
    calc |lam - V x| ≤ |lam| + |V x| := abs_sub lam (V x)
      _ ≤ |lam| + M₀ := by linarith
  obtain ⟨v, hv_tr, hv_val⟩ := DirichletW2p.exists_wkp2_bootstrap hn
    (p := 2) (Q := Q) (by norm_num) (by norm_num) hQ hQ_top hΩ
    (a := fun _ ↦ 1) (b := 0) (c := fun x ↦ lam - V x) (lam := 1) (Lam := 1)
    (β := 0) (γ := |lam| + M₀) continuousOn_const
    (uniformlyEllipticOn_const_one_one (Ω : Set (EuclideanSpace ℝ (Fin n))))
    aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by simp)
    hc_meas hc_bd (f := 0) MemLp.zero U₀ (hasZeroDirichletTrace_iff.1 hU₀_tr) hPDE
  refine ⟨v, hv_tr, hv_val.trans ?_⟩
  rw [← Wkp.value_firstOrder 1 U₀, hU₀_first]

end Bootstrap

/-! ### 2. Classical differentiability from weak derivatives and `C¹` boundary reflection -/

section BoundaryC1Extension

private lemma hasFDerivAt_of_hasWeakFDerivOn_of_continuousOn
    {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {Ω : Opens E} {u : E → F} {U : E → E →L[ℝ] F}
    (hweak : HasWeakFDerivOn volume Ω u U) (hu_cont : ContinuousOn u (Ω : Set E))
    (hU_cont : ContinuousOn U (Ω : Set E)) :
    ∀ x ∈ (Ω : Set E), HasFDerivAt u (U x) x := by
  intro x₀ hx₀
  obtain ⟨R, hR, hR_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx₀)
  let B : Opens E := ⟨ball x₀ R, isOpen_ball⟩
  have hBΩ : B ≤ Ω := ball_subset_closedBall.trans hR_sub
  have hu_B : ContinuousOn u (B : Set E) := hu_cont.mono hBΩ
  have hU_B : ContinuousOn U (B : Set E) := hU_cont.mono hBΩ
  have hu_mem : MemLp u ⊤ (volume.restrict (B : Set E)) := by
    obtain ⟨Mu, hMu⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
      (hu_cont.mono hR_sub)
    refine memLp_top_of_bound (hu_B.aestronglyMeasurable measurableSet_ball) Mu ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact hMu y (ball_subset_closedBall hy)
  have hU_mem : MemLp U ⊤ (volume.restrict (B : Set E)) := by
    obtain ⟨MU, hMU⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
      (hU_cont.mono hR_sub)
    refine memLp_top_of_bound (hU_B.aestronglyMeasurable measurableSet_ball) MU ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact hMU y (ball_subset_closedBall hy)
  let ρ : ℕ → ContDiffBump (0 : E) := fun k ↦ ContDiffBump.shrinking (half_pos hR) k
  let fn : ℕ → E → F := fun k ↦
    ((B : Set E).indicator u) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ k).normed volume
  let fn' : ℕ → E → (E →L[ℝ] F) := fun k ↦
    ((B : Set E).indicator U) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ k).normed volume
  have hρ_tend : Tendsto (fun k : ℕ ↦ (ρ k).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking (half_pos hR)
  have hfn_tend : TendstoUniformlyOn fn ((B : Set E).indicator u) atTop (ball x₀ (R / 2)) :=
    ContDiffBump.tendstoUniformlyOn_convolution_indicator_ball hR hu_B hρ_tend
  have hfn'_tend : TendstoUniformlyOn fn' ((B : Set E).indicator U) atTop (ball x₀ (R / 2)) :=
    ContDiffBump.tendstoUniformlyOn_convolution_indicator_ball hR hU_B hρ_tend
  have hfn'_U : TendstoUniformlyOn fn' U atTop (ball x₀ (R / 2)) :=
    hfn'_tend.congr_right fun y hy ↦
      indicator_of_mem (ball_subset_ball (half_le_self hR.le) hy) U
  have hdiff : ∀ k : ℕ, ∀ y ∈ ball x₀ (R / 2), HasFDerivAt (fn k) (fn' k y) y := by
    intro k y hy
    refine (hweak.mono hBΩ).hasFDerivAt_indicator_convolution_normed hu_mem hU_mem le_top le_top
      (ρ k) y fun z hz ↦ ?_
    have hrOut : (ρ k).rOut ≤ R / 2 := by
      rw [ContDiffBump.rOut_shrinking]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact div_le_self (half_pos hR).le hk1
    rw [mem_closedBall] at hz
    change z ∈ ball x₀ R at ⊢
    rw [mem_ball]
    calc dist z x₀ ≤ dist z y + dist y x₀ := dist_triangle z y x₀
      _ < (ρ k).rOut + R / 2 := add_lt_add_of_le_of_lt hz hy
      _ ≤ R / 2 + R / 2 := by gcongr
      _ = R := by ring
  have hpt : ∀ y ∈ ball x₀ (R / 2), Tendsto (fun k ↦ fn k y) atTop (𝓝 (u y)) := by
    intro y hy
    have h1 := hfn_tend.tendsto_at hy
    change Tendsto (fun k ↦ fn k y) atTop (𝓝 ((ball x₀ R).indicator u y)) at h1
    rwa [indicator_of_mem (ball_subset_ball (half_le_self hR.le) hy) u] at h1
  exact hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hfn'_U hdiff hpt
    (mem_ball_self (half_pos hR))

private def flipZeroCLM {n : ℕ} (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  { toFun := fun y ↦ WithLp.toLp 2 fun j ↦ if j = ⟨0, hn⟩ then -y j else y j
    map_add' := fun x y ↦ by
      ext j
      change (if j = ⟨0, hn⟩ then -(x j + y j) else x j + y j) =
        (if j = ⟨0, hn⟩ then -x j else x j) + (if j = ⟨0, hn⟩ then -y j else y j)
      split_ifs <;> ring
    map_smul' := fun r x ↦ by
      ext j
      change (if j = ⟨0, hn⟩ then -(r * x j) else r * x j) =
        r * (if j = ⟨0, hn⟩ then -x j else x j)
      split_ifs <;> ring
    cont := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
      split_ifs
      · exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).neg
      · exact PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j }

private lemma flipZeroCLM_apply {n : ℕ} (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    flipZeroCLM hn y j = if j = ⟨0, hn⟩ then -y j else y j := rfl

private lemma flipZeroCLM_comp_self {n : ℕ} (hn : 0 < n) :
    (flipZeroCLM hn).comp (flipZeroCLM hn) = ContinuousLinearMap.id ℝ _ := by
  ext y j
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, flipZeroCLM_apply]
  split_ifs <;> simp

private lemma flipZeroCLM_norm {n : ℕ} (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) :
    ‖flipZeroCLM hn y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [flipZeroCLM_apply]
  split_ifs <;> simp [Real.norm_eq_abs]

private lemma odd_reflect_clm_agree_on_hyperplane {n : ℕ} (hn : 0 < n)
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (htang : ∀ w : EuclideanSpace ℝ (Fin n), w ⟨0, hn⟩ = 0 → L w = 0) :
    -(L.comp (flipZeroCLM hn)) = L := by
  ext w
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  let wt : EuclideanSpace ℝ (Fin n) := w - (w ⟨0, hn⟩) • e₀
  have hwt0 : wt ⟨0, hn⟩ = 0 := by
    simp [wt, e₀]
  have hw_dec : w = (w ⟨0, hn⟩) • e₀ + wt := by
    dsimp only [wt]; abel
  have hflip_e₀ : flipZeroCLM hn e₀ = -e₀ := by
    ext j
    rw [flipZeroCLM_apply]
    by_cases hj : j = ⟨0, hn⟩
    · subst hj; simp [e₀]
    · simp [hj, e₀]
  have hflip_wt : flipZeroCLM hn wt = wt := by
    ext j
    rw [flipZeroCLM_apply]
    by_cases hj : j = ⟨0, hn⟩
    · subst hj; simp [hwt0]
    · simp [hj]
  have hw_eq : flipZeroCLM hn w = -(w ⟨0, hn⟩) • e₀ + wt := by
    conv_lhs => rw [hw_dec]
    rw [map_add, map_smul, hflip_e₀, hflip_wt, smul_neg, neg_smul]
  simp only [neg_apply, ContinuousLinearMap.comp_apply]
  rw [hw_eq, map_add, map_smul, htang wt hwt0, add_zero]
  conv_rhs => rw [hw_dec, map_add, map_smul, htang wt hwt0, add_zero]
  simp

private lemma mem_closure_half_ball_of_nonneg {n : ℕ} (hn : 0 < n)
    {y₀ y : EuclideanSpace ℝ (Fin n)} {ρ : ℝ} (hyB : y ∈ ball y₀ ρ)
    (hy0 : 0 ≤ y ⟨0, hn⟩) :
    y ∈ closure (ball y₀ ρ ∩ {z : EuclideanSpace ℝ (Fin n) | 0 < z ⟨0, hn⟩}) := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.1 isOpen_ball y hyB
  let δ : ℝ := min (ε / 2) (r / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hr)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨y + δ • e₀, ⟨hr_sub ?_, ?_⟩, ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le, he₀,
      mul_one]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)
  · change 0 < (y + δ • e₀) ⟨0, hn⟩
    have : (y + δ • e₀) ⟨0, hn⟩ = y ⟨0, hn⟩ + δ := by simp [e₀]
    linarith
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hδ.le, he₀,
      mul_one]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)

private lemma exists_boundary_c1_chart_ext {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {g₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hg₀_cont : Continuous g₀)
    (hg₀_bdry : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), g₀ x = 0)
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hG_cont : ContinuousOn G (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hg₀_fderiv : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      HasFDerivAt g₀ (innerSL ℝ (G x)) x)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (W : Opens (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ),
      x₀ ∈ (W : Set _) ∧ ContDiffOn ℝ 1 w (W : Set _) ∧
      EqOn w g₀ ((W : Set _) ∩ closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨ch⟩ := DirichletW2p.exists_c11Chart hn hΩ hx₀
  let y₀ : EuclideanSpace ℝ (Fin n) := ch.Φ x₀
  have hy₀V : y₀ ∈ (ch.V : Set (EuclideanSpace ℝ (Fin n))) := ch.mapsTo_Φ ch.mem_U
  have hy₀_coord : y₀ ⟨0, hn⟩ = 0 := by
    have hle : y₀ ⟨0, hn⟩ ≤ 0 := by
      by_contra hgt
      push Not at hgt
      exact hx₀.2 (by rw [Ω.isOpen.interior_eq]; exact (ch.mem_iff x₀ ch.mem_U).2 hgt)
    have hge : 0 ≤ y₀ ⟨0, hn⟩ := by
      have hx₀_cl : x₀ ∈ closure ((Ω : Set _) ∩ ch.U) := by
        refine mem_closure_iff_nhds.2 fun s hs ↦ ?_
        obtain ⟨z, ⟨hzs, hzU⟩, hzΩ⟩ :=
          mem_closure_iff_nhds.1 hx₀.1 (s ∩ ch.U) (inter_mem hs (ch.U.isOpen.mem_nhds ch.mem_U))
        exact ⟨z, hzs, hzΩ, hzU⟩
      let _ : (𝓝[(Ω : Set _) ∩ ↑ch.U] x₀).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 hx₀_cl
      have hΦ_tend : Tendsto (fun x ↦ ch.Φ x ⟨0, hn⟩)
          (𝓝[(Ω : Set _) ∩ ch.U] x₀) (𝓝 (y₀ ⟨0, hn⟩)) :=
        ((EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).continuous.continuousAt.comp_continuousWithinAt
          ((ch.contDiffOn_Φ.continuousOn x₀ ch.mem_U).mono inter_subset_right))
      have hpos : ∀ᶠ x in 𝓝[(Ω : Set _) ∩ ch.U] x₀, (0 : ℝ) ≤ ch.Φ x ⟨0, hn⟩ :=
        eventually_nhdsWithin_of_forall fun x hx ↦ ((ch.mem_iff x hx.2).1 hx.1).le
      exact ge_of_tendsto hΦ_tend hpos
    linarith
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (ch.V.isOpen.mem_nhds hy₀V)
  let B : Set (EuclideanSpace ℝ (Fin n)) := ball y₀ ρ
  let Bplus : Set (EuclideanSpace ℝ (Fin n)) := B ∩ {y : EuclideanSpace ℝ (Fin n) | 0 < y ⟨0, hn⟩}
  have hB_sub_V : B ⊆ (ch.V : Set (EuclideanSpace ℝ (Fin n))) := ball_subset_closedBall.trans hρ_sub
  have hclB_sub_V : closure B ⊆ (ch.V : Set (EuclideanSpace ℝ (Fin n))) :=
    closure_ball_subset_closedBall.trans hρ_sub
  have hclBp_sub_V : closure Bplus ⊆ (ch.V : Set (EuclideanSpace ℝ (Fin n))) :=
    (closure_mono inter_subset_left).trans hclB_sub_V
  have hBp_open : IsOpen Bplus :=
    isOpen_ball.inter (isOpen_lt continuous_const
      (EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).continuous)
  have hBp_conv : Convex ℝ Bplus := by
    refine (convex_ball y₀ ρ).inter (fun x hx y hy a b ha hb hab ↦ ?_)
    change 0 < (a • x + b • y) ⟨0, hn⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy
    · have ha1 : 0 < a * x ⟨0, hn⟩ := mul_pos ha_pos hx
      have hb1 : 0 ≤ b * y ⟨0, hn⟩ := mul_nonneg hb (le_of_lt hy)
      linarith
  have hBp_maps : MapsTo ch.Ψ Bplus (Ω : Set (EuclideanSpace ℝ (Fin n))) := fun y hy ↦ by
    have hyV : y ∈ (ch.V : Set _) := hB_sub_V hy.1
    refine (ch.mem_iff (ch.Ψ y) (ch.mapsTo_Ψ hyV)).2 ?_
    rw [ch.phi_psi hyV]
    exact hy.2
  have hclBp_maps : MapsTo ch.Ψ (closure Bplus) (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    intro y hy
    have hcont : ContinuousWithinAt ch.Ψ Bplus y :=
      (ch.contDiffOn_Ψ.continuousOn y (hclBp_sub_V hy)).mono
        (inter_subset_left.trans hB_sub_V)
    exact hcont.mem_closure hy hBp_maps
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ g₀ (ch.Ψ y)
  let L : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun y ↦ (innerSL ℝ (G (ch.Ψ y))).comp (fderiv ℝ ch.Ψ y)
  have hv_cont : ContinuousOn v (ch.V : Set (EuclideanSpace ℝ (Fin n))) :=
    hg₀_cont.comp_continuousOn ch.contDiffOn_Ψ.continuousOn
  have hL_cont : ContinuousOn L (closure Bplus) := by
    have hG_comp : ContinuousOn (fun y ↦ innerSL ℝ (G (ch.Ψ y))) (closure Bplus) := by
      have hG1 : ContinuousOn (fun y ↦ G (ch.Ψ y)) (closure Bplus) :=
        hG_cont.comp (ch.contDiffOn_Ψ.continuousOn.mono hclBp_sub_V) hclBp_maps
      exact (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp_continuousOn hG1
    have hfderiv_cont : ContinuousOn (fderiv ℝ ch.Ψ) (closure Bplus) :=
      (ch.contDiffOn_Ψ.continuousOn_fderiv_of_isOpen ch.V.isOpen le_rfl).mono hclBp_sub_V
    let compBilin : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
      ContinuousLinearMap.compL ℝ _ _ _
    exact compBilin.continuous₂.comp_continuousOn (hG_comp.prodMk hfderiv_cont)
  have hv_fderiv_Bp : ∀ y ∈ Bplus, HasFDerivAt v (L y) y := fun y hy ↦ by
    have hyV : y ∈ (ch.V : Set _) := hB_sub_V hy.1
    have hΨ_fd : HasFDerivAt ch.Ψ (fderiv ℝ ch.Ψ y) y :=
      ((ch.contDiffOn_Ψ.differentiableOn one_ne_zero y hyV).differentiableAt
        (ch.V.isOpen.mem_nhds hyV)).hasFDerivAt
    exact (hg₀_fderiv (ch.Ψ y) (hBp_maps hy)).comp y hΨ_fd
  have hv_diff_Bp : DifferentiableOn ℝ v Bplus := fun y hy ↦
    (hv_fderiv_Bp y hy).differentiableAt.differentiableWithinAt
  have hv_fderiv_cl : ∀ y ∈ closure Bplus, HasFDerivWithinAt v (L y) (closure Bplus) y := by
    intro y hy
    refine hasFDerivWithinAt_closure_of_tendsto_fderiv hv_diff_Bp hBp_conv hBp_open ?_ ?_
    · intro z hz
      exact (hv_cont z (hclBp_sub_V hz)).mono (inter_subset_left.trans hB_sub_V)
    · have hfd_eq : EqOn (fderiv ℝ v) L Bplus := fun z hz ↦ (hv_fderiv_Bp z hz).fderiv
      have h1 : Tendsto L (𝓝[Bplus] y) (𝓝 (L y)) :=
        (hL_cont y hy).mono_left (nhdsWithin_mono _ subset_closure)
      exact h1.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ (hfd_eq hz).symm)
  have hv_zero_hyp : ∀ y ∈ B, y ⟨0, hn⟩ = 0 → v y = 0 := fun y hyB hy0 ↦ by
    have hy_clBp : y ∈ closure Bplus := mem_closure_half_ball_of_nonneg hn hyB hy0.ge
    have hyV : y ∈ (ch.V : Set _) := hB_sub_V hyB
    have hx_cl : ch.Ψ y ∈ closure (Ω : Set _) := hclBp_maps hy_clBp
    have hx_not_Ω : ch.Ψ y ∉ (Ω : Set _) := fun hxΩ ↦ by
      have := (ch.mem_iff (ch.Ψ y) (ch.mapsTo_Ψ hyV)).1 hxΩ
      rw [ch.phi_psi hyV, hy0] at this
      exact lt_irrefl 0 this
    exact hg₀_bdry (ch.Ψ y) ⟨hx_cl, by rwa [Ω.isOpen.interior_eq]⟩
  have hL_tang : ∀ y ∈ B, y ⟨0, hn⟩ = 0 →
      ∀ w : EuclideanSpace ℝ (Fin n), w ⟨0, hn⟩ = 0 → L y w = 0 := by
    intro y hyB hy0 w hw0
    have hy_clBp : y ∈ closure Bplus := mem_closure_half_ball_of_nonneg hn hyB hy0.ge
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.1 isOpen_ball y hyB
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ y + t • w
    have hγ_deriv : HasDerivAt γ w 0 := by
      simpa [γ, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
    let δ : ℝ := r / (‖w‖ + 1)
    have hδ : 0 < δ := by positivity
    have hγ_maps : ∀ t ∈ Ioo (-δ) δ, γ t ∈ closure Bplus := fun t ht ↦ by
      have ht_abs : |t| < δ := abs_lt.2 ht
      have hγB : γ t ∈ B := by
        apply hr_sub
        rw [mem_ball, dist_eq_norm]
        simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        calc |t| * ‖w‖ ≤ |t| * (‖w‖ + 1) := by gcongr; linarith
          _ < δ * (‖w‖ + 1) := by gcongr
          _ = r := by dsimp only [δ]; field_simp
      have hγ0 : (γ t) ⟨0, hn⟩ = 0 := by
        change y ⟨0, hn⟩ + t * w ⟨0, hn⟩ = 0
        rw [hy0, hw0, zero_add, mul_zero]
      exact mem_closure_half_ball_of_nonneg hn hγB hγ0.ge
    have hv_comp : HasDerivAt (v ∘ γ) (L y w) 0 := by
      have h1 : HasFDerivWithinAt v (L y) (closure Bplus) (γ 0) := by
        simpa [γ] using hv_fderiv_cl y hy_clBp
      have h2 := h1.comp_hasDerivAt 0 hγ_deriv
        (eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ) hγ_maps)
      simpa using h2
    have hv_zero_ev : (v ∘ γ) =ᶠ[𝓝 (0 : ℝ)] 0 := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ] with t ht
      have ht_abs : |t| < δ := abs_lt.2 ht
      have hγB : γ t ∈ B := by
        apply hr_sub
        rw [mem_ball, dist_eq_norm]
        simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        calc |t| * ‖w‖ ≤ |t| * (‖w‖ + 1) := by gcongr; linarith
          _ < δ * (‖w‖ + 1) := by gcongr
          _ = r := by dsimp only [δ]; field_simp
      have hγ0 : (γ t) ⟨0, hn⟩ = 0 := by
        change y ⟨0, hn⟩ + t * w ⟨0, hn⟩ = 0
        rw [hy0, hw0, zero_add, mul_zero]
      exact hv_zero_hyp (γ t) hγB hγ0
    have hv_deriv0 : HasDerivAt (v ∘ γ) 0 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hv_zero_ev
    exact hv_comp.unique hv_deriv0
  let σ := flipZeroCLM hn
  have hσ_ball : ∀ y : EuclideanSpace ℝ (Fin n), σ y ∈ B ↔ y ∈ B := fun y ↦ by
    simp only [B, mem_ball, dist_eq_norm]
    have hσy₀ : σ y₀ = y₀ := by
      ext j; rw [flipZeroCLM_apply]
      split_ifs with hj
      · rw [hj, hy₀_coord, neg_zero]
      · rfl
    have hsub : σ y - y₀ = σ (y - y₀) := by rw [map_sub, hσy₀]
    rw [hsub, flipZeroCLM_norm]
  let vExt : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ if 0 ≤ y ⟨0, hn⟩ then v y else -v (σ y)
  let LExt : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun y ↦ if 0 ≤ y ⟨0, hn⟩ then L y else -((L (σ y)).comp σ)
  have hvExt_fderiv : ∀ y ∈ B, HasFDerivAt vExt (LExt y) y := by
    intro y hyB
    rcases lt_trichotomy (y ⟨0, hn⟩) 0 with hneg | hzero | hpos
    · have hnot : ¬ 0 ≤ y ⟨0, hn⟩ := not_le.2 hneg
      have hopen : IsOpen (B ∩ {z : EuclideanSpace ℝ (Fin n) | z ⟨0, hn⟩ < 0}) :=
        isOpen_ball.inter
          (isOpen_lt (EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).continuous continuous_const)
      have hy_mem : y ∈ B ∩ {z : EuclideanSpace ℝ (Fin n) | z ⟨0, hn⟩ < 0} := ⟨hyB, hneg⟩
      have hσy_Bp : σ y ∈ Bplus := by
        refine ⟨(hσ_ball y).2 hyB, ?_⟩
        change 0 < (if (⟨0, hn⟩ : Fin n) = ⟨0, hn⟩ then -y ⟨0, hn⟩ else y ⟨0, hn⟩)
        simp only [↓reduceIte]
        linarith
      have hneg_v : HasFDerivAt (fun z ↦ -v (σ z)) (-((L (σ y)).comp σ)) y :=
        ((hv_fderiv_Bp (σ y) hσy_Bp).comp y σ.hasFDerivAt).neg
      have hev : vExt =ᶠ[𝓝 y] fun z ↦ -v (σ z) := by
        filter_upwards [hopen.mem_nhds hy_mem] with z hz
        have hz_neg : z ⟨0, hn⟩ < 0 := hz.2
        have hz_not : ¬ 0 ≤ z ⟨0, hn⟩ := not_le.2 hz_neg
        simp only [vExt, hz_not, ↓reduceIte]
      have hLExt_eq : LExt y = -((L (σ y)).comp σ) := by simp only [LExt, hnot, ↓reduceIte]
      rw [hLExt_eq]
      exact hneg_v.congr_of_eventuallyEq hev
    · have hge0 : 0 ≤ y ⟨0, hn⟩ := hzero.ge
      let s₁ : Set (EuclideanSpace ℝ (Fin n)) := B ∩ {z : EuclideanSpace ℝ (Fin n) | 0 ≤ z ⟨0, hn⟩}
      let s₂ : Set (EuclideanSpace ℝ (Fin n)) := B ∩ {z : EuclideanSpace ℝ (Fin n) | z ⟨0, hn⟩ ≤ 0}
      have hs₁_sub : s₁ ⊆ closure Bplus := fun z hz ↦ mem_closure_half_ball_of_nonneg hn hz.1 hz.2
      have h1 : HasFDerivWithinAt vExt (L y) s₁ y := by
        have hv1 : HasFDerivWithinAt v (L y) s₁ y :=
          (hv_fderiv_cl y (hs₁_sub ⟨hyB, hge0⟩)).mono hs₁_sub
        refine hv1.congr (fun z hz ↦ ?_) ?_
        · have hz2 : 0 ≤ z ⟨0, hn⟩ := hz.2
          simp only [vExt, hz2, ↓reduceIte]
        · simp only [vExt, hge0, ↓reduceIte]
      have h2 : HasFDerivWithinAt vExt (-((L (σ y)).comp σ)) s₂ y := by
        have hσy_eq : σ y = y := by
          ext j; rw [flipZeroCLM_apply]
          split_ifs with hj
          · rw [hj, hzero, neg_zero]
          · rfl
        have hσ_maps : MapsTo σ s₂ s₁ := fun z hz ↦ by
          refine ⟨(hσ_ball z).2 hz.1, ?_⟩
          change 0 ≤ (if (⟨0, hn⟩ : Fin n) = ⟨0, hn⟩ then -z ⟨0, hn⟩ else z ⟨0, hn⟩)
          simp only [↓reduceIte]
          exact neg_nonneg.2 (show z ⟨0, hn⟩ ≤ 0 from hz.2)
        have hvσ : HasFDerivWithinAt v (L (σ y)) s₁ (σ y) :=
          (hv_fderiv_cl (σ y) (hs₁_sub (hσ_maps ⟨hyB, hzero.le⟩))).mono hs₁_sub
        have hcomp : HasFDerivWithinAt (fun z ↦ -v (σ z)) (-((L (σ y)).comp σ)) s₂ y :=
          (hvσ.comp y σ.hasFDerivWithinAt hσ_maps).neg
        refine hcomp.congr (fun z hz ↦ ?_) ?_
        · dsimp only [vExt]
          have hz_le : z ⟨0, hn⟩ ≤ 0 := hz.2
          rcases eq_or_lt_of_le hz_le with hz0 | hzneg
          · have hσz : σ z = z := by
              ext j; rw [flipZeroCLM_apply]
              split_ifs with hj
              · rw [hj, hz0, neg_zero]
              · rfl
            have hz_ge : 0 ≤ z ⟨0, hn⟩ := hz0.ge
            simp only [hz_ge, ↓reduceIte]
            rw [hσz, hv_zero_hyp z hz.1 hz0, neg_zero]
          · have hz_not : ¬ 0 ≤ z ⟨0, hn⟩ := not_le.2 hzneg
            simp only [hz_not, ↓reduceIte]
        · simp only [vExt, hge0, ↓reduceIte]
          rw [hσy_eq, hv_zero_hyp y hyB hzero, neg_zero]
      have hL_eq : -((L (σ y)).comp σ) = L y := by
        have hσy_eq : σ y = y := by
          ext j; rw [flipZeroCLM_apply]
          split_ifs with hj
          · rw [hj, hzero, neg_zero]
          · rfl
        rw [hσy_eq]
        exact odd_reflect_clm_agree_on_hyperplane hn (hL_tang y hyB hzero)
      rw [hL_eq] at h2
      have hunion : s₁ ∪ s₂ = B := by
        ext z
        simp only [s₁, s₂, mem_union, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun h ↦ h.elim And.left And.left, fun hzB ↦
          (le_total 0 (z ⟨0, hn⟩)).elim (fun h ↦ Or.inl ⟨hzB, h⟩) (fun h ↦ Or.inr ⟨hzB, h⟩)⟩
      have hboth : HasFDerivWithinAt vExt (L y) B y := by
        rw [← hunion]
        exact h1.union h2
      have hLExt_eq : LExt y = L y := by simp only [LExt, hge0, ↓reduceIte]
      rw [hLExt_eq]
      exact hboth.hasFDerivAt (isOpen_ball.mem_nhds hyB)
    · have hopen : IsOpen Bplus := hBp_open
      have hy_mem : y ∈ Bplus := ⟨hyB, hpos⟩
      have hev : vExt =ᶠ[𝓝 y] v := by
        filter_upwards [hopen.mem_nhds hy_mem] with z hz
        have hz_nn : 0 ≤ z ⟨0, hn⟩ := le_of_lt hz.2
        simp only [vExt, hz_nn, ↓reduceIte]
      have hLExt_eq : LExt y = L y := by simp only [LExt, hpos.le, ↓reduceIte]
      rw [hLExt_eq]
      exact (hv_fderiv_Bp y hy_mem).congr_of_eventuallyEq hev
  have hLExt_cont : ContinuousOn LExt B := by
    let t : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 ≤ y ⟨0, hn⟩}
    have hL_half : ContinuousOn L (B ∩ closure t) :=
      hL_cont.mono fun y hy ↦ mem_closure_half_ball_of_nonneg hn hy.1 (by
        have ht_cl : closure t = t :=
          (isClosed_le continuous_const
            (EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).continuous).closure_eq
        rw [ht_cl] at hy
        exact hy.2)
    have hL_neg_half : ContinuousOn (fun y ↦ -((L (σ y)).comp σ)) (B ∩ closure tᶜ) := by
      have hmaps : MapsTo σ (B ∩ closure tᶜ) (closure Bplus) := fun y hy ↦ by
        have ht_comp : closure tᶜ = {z : EuclideanSpace ℝ (Fin n) | z ⟨0, hn⟩ ≤ 0} := by
          have hc : tᶜ = {z : EuclideanSpace ℝ (Fin n) | z ⟨0, hn⟩ < 0} := by
            ext z; simp [t]
          rw [hc]
          refine Subset.antisymm (closure_minimal (fun z (hz : z ⟨0, hn⟩ < 0) ↦ le_of_lt hz)
            (isClosed_le (EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).continuous continuous_const)) ?_
          intro z hz
          have hz_le : z ⟨0, hn⟩ ≤ 0 := hz
          rw [Metric.mem_closure_iff]
          intro ε hε
          let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
          refine ⟨z - (ε / 2) • e₀, ?_, ?_⟩
          · change (z - (ε / 2) • e₀) ⟨0, hn⟩ < 0
            have h1 : (z - (ε / 2) • e₀) ⟨0, hn⟩ = z ⟨0, hn⟩ - ε / 2 := by simp [e₀]
            linarith
          · rw [dist_eq_norm, sub_sub_cancel, norm_smul,
              Real.norm_of_nonneg (half_pos hε).le, show ‖e₀‖ = 1 by simp [e₀], mul_one]
            exact half_lt_self hε
        rw [ht_comp] at hy
        refine mem_closure_half_ball_of_nonneg hn ((hσ_ball y).2 hy.1) ?_
        change 0 ≤ (if (⟨0, hn⟩ : Fin n) = ⟨0, hn⟩ then -y ⟨0, hn⟩ else y ⟨0, hn⟩)
        simp only [↓reduceIte]
        exact neg_nonneg.2 (show y ⟨0, hn⟩ ≤ 0 from hy.2)
      have h1 : ContinuousOn (fun y ↦ L (σ y)) (B ∩ closure tᶜ) :=
        hL_cont.comp σ.continuous.continuousOn hmaps
      let postComp : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
        (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ).flip σ
      exact (-postComp).continuous.comp_continuousOn h1
    have hfront : ∀ y ∈ B ∩ frontier t, L y = -((L (σ y)).comp σ) := by
      intro y hy
      have hy0 : y ⟨0, hn⟩ = 0 := by
        have hft : frontier t = {z : EuclideanSpace ℝ (Fin n) | z ⟨0, hn⟩ = 0} := by
          have ht_cl : closure t = t :=
            (isClosed_le continuous_const
              (EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).continuous).closure_eq
          have ht_int : interior t = {z : EuclideanSpace ℝ (Fin n) | 0 < z ⟨0, hn⟩} := by
            refine Subset.antisymm ?_ (interior_maximal (fun z (hz : 0 < z ⟨0, hn⟩) ↦ le_of_lt hz)
              (isOpen_lt continuous_const (EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).continuous))
            intro z hz
            rw [mem_interior_iff_mem_nhds] at hz
            obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hz
            let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
            have hmem : z - (r / 2) • e₀ ∈ t := hsub (by
              rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
                Real.norm_of_nonneg (half_pos hr).le, show ‖e₀‖ = 1 by simp [e₀], mul_one]
              exact half_lt_self hr)
            have hge : 0 ≤ (z - (r / 2) • e₀) ⟨0, hn⟩ := hmem
            have hsub0 : (z - (r / 2) • e₀) ⟨0, hn⟩ = z ⟨0, hn⟩ - r / 2 := by simp [e₀]
            change 0 < z ⟨0, hn⟩
            linarith
          rw [frontier, ht_cl, ht_int]
          ext z
          exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (not_lt.1 h2) h1,
            fun h ↦ ⟨show 0 ≤ z ⟨0, hn⟩ from h.ge, not_lt.2 (show z ⟨0, hn⟩ ≤ 0 from h.le)⟩⟩
        rw [hft] at hy
        exact hy.2
      have hσy : σ y = y := by
        ext j; rw [flipZeroCLM_apply]
        split_ifs with hj
        · rw [hj, hy0, neg_zero]
        · rfl
      rw [hσy]
      exact (odd_reflect_clm_agree_on_hyperplane hn (hL_tang y hy.1 hy0)).symm
    let _ : DecidablePred (· ∈ t) := Classical.decPred _
    have hpw := ContinuousOn.piecewise hfront hL_half hL_neg_half
    refine hpw.congr fun y _ ↦ ?_
    dsimp only [LExt]
    simp only [Set.piecewise, t, mem_ofPred_eq]
  have hvExt_cd : ContDiffOn ℝ 1 vExt B := fun y hyB ↦ by
    refine (contDiffAt_one_iff.2 ⟨LExt, B, isOpen_ball.mem_nhds hyB, hLExt_cont,
      hvExt_fderiv⟩).contDiffWithinAt
  let W : Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(ch.U : Set _) ∩ ch.Φ ⁻¹' B,
      (ch.contDiffOn_Φ.continuousOn.isOpen_inter_preimage ch.U.isOpen isOpen_ball)⟩
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ vExt (ch.Φ x)
  have hx₀W : x₀ ∈ (W : Set (EuclideanSpace ℝ (Fin n))) := by
    refine ⟨ch.mem_U, ?_⟩
    change ch.Φ x₀ ∈ ball y₀ ρ
    rw [← show y₀ = ch.Φ x₀ from rfl]
    exact mem_ball_self hρ
  have hw_cd : ContDiffOn ℝ 1 w (W : Set (EuclideanSpace ℝ (Fin n))) :=
    hvExt_cd.comp (ch.contDiffOn_Φ.mono inter_subset_left) fun _ hx ↦ hx.2
  have hw_eq : EqOn w g₀ ((W : Set _) ∩ closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    intro x hx
    have hxU : x ∈ (ch.U : Set _) := hx.1.1
    have hx_clΩ : x ∈ closure (Ω : Set _) := hx.2
    have hΦ_nn : 0 ≤ ch.Φ x ⟨0, hn⟩ := by
      have hx_cl : x ∈ closure ((Ω : Set _) ∩ ch.U) := by
        refine mem_closure_iff_nhds.2 fun s hs ↦ ?_
        obtain ⟨z, ⟨hzs, hzU⟩, hzΩ⟩ :=
          mem_closure_iff_nhds.1 hx_clΩ (s ∩ ch.U) (inter_mem hs (ch.U.isOpen.mem_nhds hxU))
        exact ⟨z, hzs, hzΩ, hzU⟩
      let _ : (𝓝[(Ω : Set _) ∩ ↑ch.U] x).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 hx_cl
      have hΦ_tend : Tendsto (fun z ↦ ch.Φ z ⟨0, hn⟩)
          (𝓝[(Ω : Set _) ∩ ch.U] x) (𝓝 (ch.Φ x ⟨0, hn⟩)) :=
        ((EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).continuous.continuousAt.comp_continuousWithinAt
          ((ch.contDiffOn_Φ.continuousOn x hxU).mono inter_subset_right))
      exact ge_of_tendsto hΦ_tend (eventually_nhdsWithin_of_forall fun z hz ↦
        ((ch.mem_iff z hz.2).1 hz.1).le)
    simp only [w, vExt, hΦ_nn, ↓reduceIte]
    dsimp only [v]
    rw [ch.leftInvOn hxU]
  exact ⟨W, w, hx₀W, hw_cd, hw_eq⟩

private lemma exists_boundary_c1_cont_grad_data {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {Q : ℝ≥0} [Fact (1 ≤ (Q : ℝ≥0∞))] (hQ_dim : (n : ℝ≥0) < Q)
    (uQ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω (Q : ℝ≥0∞) 2)
    (huQ_tr : Wkp.firstOrder 1 uQ ∈ w1p0Submodule volume Ω (Q : ℝ≥0∞)) :
    ∃ (g₀ : EuclideanSpace ℝ (Fin n) → ℝ)
      (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      Continuous g₀ ∧
      ContinuousOn G (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
      Wkp.value 2 uQ =ᵐ[volume.restrict (Ω : Set _)] g₀ ∧
      (∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), g₀ x = 0) ∧
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), HasFDerivAt g₀ (innerSL ℝ (G x)) x := by
  have hdim_lt : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0) < Q := by
    simpa [finrank_euclideanSpace_fin] using hQ_dim
  let uTop : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (Q : ℝ≥0∞) :=
    (W1p0.extendByZeroL le_top ⟨Wkp.firstOrder 1 uQ, huQ_tr⟩ : W1p volume ⊤ (Q : ℝ≥0∞))
  let g₀ : EuclideanSpace ℝ (Fin n) → ℝ := W1p.morreyEmbedding hdim_lt uTop
  have hg₀_cont : Continuous g₀ := (W1p.morreyEmbedding hdim_lt uTop).continuous
  have hg₀_ae_top : W1p.value uTop =ᵐ[volume] g₀ := W1p.value_ae_eq_morreyEmbedding hdim_lt uTop
  have hg₀_ae_Ω : (Wkp.value 2 uQ : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] g₀ := by
    have hu1 : W1p.value (Wkp.firstOrder 1 uQ) = Wkp.value 2 uQ := Wkp.value_firstOrder 1 uQ
    have hrest : W1p.restrictL (le_top : Ω ≤ ⊤) uTop = Wkp.firstOrder 1 uQ :=
      W1p0.restrictL_extendByZeroL le_top ⟨Wkp.firstOrder 1 uQ, huQ_tr⟩
    have hrest_ae := W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) uTop
    rw [hrest, hu1] at hrest_ae
    exact hrest_ae.trans (ae_restrict_of_ae hg₀_ae_top)
  have hg₀_compl_ae : ∀ᵐ x ∂volume, x ∉ (Ω : Set (EuclideanSpace ℝ (Fin n))) → g₀ x = 0 := by
    filter_upwards [W1p0.value_extendByZeroL_ae_eq_zero_compl ⟨Wkp.firstOrder 1 uQ, huQ_tr⟩,
      hg₀_ae_top] with x hx1 hx2 hxnot
    change W1p.value uTop x = g₀ x at hx2
    rw [← hx2, hx1 hxnot]
  have hg₀_cl_compl : ∀ x ∈ (closure (Ω : Set (EuclideanSpace ℝ (Fin n))))ᶜ, g₀ x = 0 := by
    have hs_open : IsOpen ((closure (Ω : Set (EuclideanSpace ℝ (Fin n))))ᶜ) :=
      isClosed_closure.isOpen_compl
    have heq : EqOn g₀ (0 : EuclideanSpace ℝ (Fin n) → ℝ)
        ((closure (Ω : Set (EuclideanSpace ℝ (Fin n))))ᶜ) := by
      refine Measure.eqOn_of_ae_eq (μ := volume) ?_ hg₀_cont.continuousOn continuousOn_const
        (hs_open.interior_eq.symm ▸ subset_closure)
      filter_upwards [ae_restrict_of_ae hg₀_compl_ae,
        ae_restrict_mem hs_open.measurableSet] with x hx hxU
      exact hx fun hxΩ ↦ hxU (subset_closure hxΩ)
    exact fun x hx ↦ heq hx
  have hg₀_bdry : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), g₀ x = 0 := by
    intro x hx
    have hx_not_int : x ∉ interior (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
      rw [hΩ.interior_closure_eq]
      exact fun hxΩ ↦ hx.2 (by rwa [Ω.isOpen.interior_eq])
    have hx_cl_compl : x ∈ closure ((closure (Ω : Set (EuclideanSpace ℝ (Fin n))))ᶜ) := by
      rwa [closure_compl]
    exact (isClosed_eq hg₀_cont continuous_const).closure_subset_iff.2 hg₀_cl_compl hx_cl_compl
  let e := (DirichletW2p.splitFirstEquiv hn).toAffineIsometryEquiv
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) :=
    ⟨e '' (Ω : Set (EuclideanSpace ℝ (Fin n))), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hΩΩ' : (Ω' : Set _) = e.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [mem_preimage, ← hxy, e.symm_apply_apply]; exact hx,
      fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  have hΩ'Ω : (Ω : Set (EuclideanSpace ℝ (Fin n))) = e ⁻¹' (Ω' : Set _) := by
    ext x
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨z, hz, hzx⟩ ↦ by simpa [e.injective hzx] using hz⟩
  obtain ⟨L, hLip'⟩ := PaperLib.Analysis.EllipticPDE.IsC11Domain.exists_isLipschitzDomainWith hΩ e
  have hbdd' : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))) := by
    change Bornology.IsBounded (e '' (Ω : Set _))
    exact e.lipschitzWith.isBounded_image hΩ.isBounded
  have hdim' : (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ≥0) < Q := by
    have hfe : Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
      (DirichletW2p.splitFirstEquiv hn).toLinearEquiv.finrank_eq.symm
    rw [hfe]
    exact hdim_lt
  have hmp_e : MeasurePreserving e
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) (volume.restrict (Ω' : Set _)) := by
    rw [hΩ'Ω]
    exact (DirichletW2p.splitFirstEquiv hn).measurePreserving.restrict_preimage_emb
      e.toHomeomorph.measurableEmbedding _
  have h_comp_ae : ∀ (i : Fin n),
      ∃ f_i : EuclideanSpace ℝ (Fin n) → ℝ,
        ContinuousOn f_i (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
        (fun x ↦ ⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 uQ) x,
          EuclideanSpace.single i (1 : ℝ)⟫_ℝ) =ᵐ[volume.restrict (Ω : Set _)] f_i := by
    intro i
    let e_i : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
    obtain ⟨d_i, hd_i⟩ := Wkp.exists_hasWeakLineDerivOn_value 1 uQ e_i
    have hweak_ei : HasWeakLineDerivOn volume Ω (Wkp.value 2 uQ)
        (fun x ↦ ⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 uQ) x, e_i⟫_ℝ) e_i := by
      have h := (W1p.hasWeakFDerivOn (Wkp.firstOrder 1 uQ)).hasWeakLineDerivOn e_i
      rw [Wkp.value_firstOrder, Wkp.gradient_firstOrder_one] at h
      simpa only [innerSL_apply_apply] using h
    have hd_ae : (W1p.value d_i : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ ⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 uQ) x, e_i⟫_ℝ := by
      rw [← Wkp.value_one]
      exact hd_i.ae_eq hweak_ei
    let d'_i : W1p volume Ω' (Q : ℝ≥0∞) := W1p.compAffineIsometryEquivL e.symm hΩΩ' d_i
    obtain ⟨f'_i, hf'_cont, hf'_ae⟩ :=
      W1p.exists_continuousOn_closure_ae_eq_of_isLipschitzDomainWith hdim' hLip' hbdd' d'_i
    let f_i : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ f'_i (e x)
    have hf_cont : ContinuousOn f_i (closure (Ω : Set _)) := by
      have hcl_maps : MapsTo e (closure (Ω : Set _)) (closure (Ω' : Set _)) :=
        fun x hx ↦ e.continuous.continuousWithinAt.mem_closure hx fun z hz ↦ ⟨z, hz, rfl⟩
      exact hf'_cont.comp e.continuous.continuousOn hcl_maps
    have hcomp_val : ∀ᵐ x ∂volume.restrict (Ω : Set _), W1p.value d_i x = f_i x := by
      have h1 := hmp_e.quasiMeasurePreserving.ae_eq_comp
        (W1p.value_compAffineIsometryEquivL_ae e.symm hΩΩ' d_i)
      have h2 := hmp_e.quasiMeasurePreserving.ae_eq_comp hf'_ae
      filter_upwards [h1, h2] with x hx1 hx2
      have hx1' : W1p.value d'_i (e x) = W1p.value d_i (e.symm (e x)) := hx1
      rw [e.symm_apply_apply] at hx1'
      exact hx1'.symm.trans hx2
    exact ⟨f_i, hf_cont, hd_ae.symm.trans hcomp_val⟩
  choose f_coord hf_cont hf_ae using h_comp_ae
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ WithLp.toLp 2 (fun i ↦ f_coord i x)
  have hG_cont : ContinuousOn G (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).continuousOn.comp
      (continuousOn_pi.2 fun i ↦ hf_cont i) (mapsTo_univ _ _)
  have hG_ae : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 uQ) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[volume.restrict (Ω : Set _)] G := by
    filter_upwards [ae_all_iff.2 hf_ae] with x hx
    ext i
    have h1 := hx i
    change ⟪(Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 uQ) x : EuclideanSpace ℝ (Fin n)),
      EuclideanSpace.single i (1 : ℝ)⟫_ℝ = f_coord i x at h1
    rw [EuclideanSpace.inner_single_right] at h1
    dsimp only at h1
    rw [conj_trivial, one_mul] at h1
    exact h1
  have hweak_g₀ : HasWeakFDerivOn volume Ω g₀ (fun x ↦ innerSL ℝ (G x)) := by
    have hw0 := (Wkp.hasWeakFDerivOn_value (Wkp.lowerOrder 1 uQ)).congr_ae
      ((Wkp.value_succ 1 uQ).symm ▸ hg₀_ae_Ω)
    exact hw0.congr_ae_deriv (hG_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hg₀_fderiv : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      HasFDerivAt g₀ (innerSL ℝ (G x)) x :=
    hasFDerivAt_of_hasWeakFDerivOn_of_continuousOn hweak_g₀ hg₀_cont.continuousOn
      ((innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp_continuousOn
        (hG_cont.mono subset_closure))
  exact ⟨g₀, G, hg₀_cont, hG_cont, hg₀_ae_Ω, hg₀_bdry, hg₀_fderiv⟩

/-- **Global compactly supported `C¹(ℝⁿ)` extension of weak Schrödinger eigenfunctions.**
On a bounded `C^{1,1}` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) with `V ∈ L^∞(Ω)`, every weak Dirichlet
eigenfunction `u ∈ H¹₀(Ω)` admits a globally `C¹(ℝⁿ)` compactly supported representative `g`
agreeing a.e. with `u` on `Ω` and vanishing everywhere on `∂Ω`. -/
theorem exists_contDiff_one_extension_of_schrodinger_eigenfunction {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {lam : ℝ} {u : W1p0 volume Ω 2}
    (hu : ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 V (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
        lam * ⟪W1p.value (u : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 g ∧
      HasCompactSupport g ∧
      W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set _)] g ∧
      ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), g x = 0 := by
  let Q : ℝ≥0 := (n + 1 : ℝ≥0)
  have hQ_dim : (n : ℝ≥0) < Q := lt_add_one (n : ℝ≥0)
  have hQ_gt1 : (1 : ℝ≥0∞) < (Q : ℝ≥0∞) := by
    rw [← ENNReal.coe_one, ENNReal.coe_lt_coe]
    have h1 : (1 : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast hn
    exact lt_of_le_of_lt h1 hQ_dim
  let _ : Fact (1 ≤ (Q : ℝ≥0∞)) := Fact.mk hQ_gt1.le
  obtain ⟨uQ, huQ_tr, huQ_ae⟩ := exists_wkp2_boot_schrodinger_eigenfunction hn hΩ hV hu
    hQ_gt1 ENNReal.coe_ne_top
  obtain ⟨g₀, G, hg₀_cont, hG_cont, hg₀_ae, hg₀_bdry, hg₀_fderiv⟩ :=
    exists_boundary_c1_cont_grad_data hn hΩ hQ_dim uQ huQ_tr
  have hloc : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∃ (W : Opens (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ),
        x ∈ (W : Set _) ∧ ContDiffOn ℝ 1 w (W : Set _) ∧
        EqOn w g₀ ((W : Set _) ∩ closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    intro x hx
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · have hg₀_cd : ContDiffOn ℝ 1 g₀ (Ω : Set (EuclideanSpace ℝ (Fin n))) := fun y hy ↦ by
        have hcont : ContinuousOn (fun z ↦ innerSL ℝ (G z)) (Ω : Set _) :=
          (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ]
            EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp_continuousOn
            (hG_cont.mono subset_closure)
        exact (contDiffAt_one_iff.2 ⟨fun z ↦ innerSL ℝ (G z), (Ω : Set _),
          Ω.isOpen.mem_nhds hy, hcont, hg₀_fderiv⟩).contDiffWithinAt
      exact ⟨Ω, g₀, hxΩ, hg₀_cd, fun _ _ ↦ rfl⟩
    · have hxfr : x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
        ⟨hx, by rwa [Ω.isOpen.interior_eq]⟩
      exact exists_boundary_c1_chart_ext hn hΩ hg₀_cont hg₀_bdry hG_cont hg₀_fderiv hxfr
  choose W w hxW hw_cd hw_eq using
    fun x : closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ↦ hloc x.1 x.2
  have hcl_cpt : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) := hΩ.isCompact_closure
  obtain ⟨t, ht⟩ := hcl_cpt.elim_finite_subcover
    (fun x : closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ↦
      (W x : Set (EuclideanSpace ℝ (Fin n))))
    (fun x ↦ (W x).isOpen) (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩)
  let eFin := t.equivFin
  let m := t.card
  let U : Fin m → Opens (EuclideanSpace ℝ (Fin n)) := fun i ↦ W (eFin.symm i)
  let wi : Fin m → EuclideanSpace ℝ (Fin n) → ℝ := fun i ↦ w (eFin.symm i)
  have hcov_cl : closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ ⋃ i, (U i : Set _) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion.2 ⟨eFin ⟨y, hy⟩, by simpa [U] using hxy⟩
  obtain ⟨ψ, hψ_cd, hψ_cpt, hψ_supp, hψ_sum⟩ :=
    DirichletW2p.exists_smooth_partition_of_compact hcl_cpt hcov_cl
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∑ i : Fin m, ψ i x * wi i x
  have hg_cd : ContDiff ℝ 1 g := by
    refine ContDiff.sum fun i _ ↦ contDiff_iff_contDiffAt.2 fun x ↦ ?_
    by_cases hxU : x ∈ (U i : Set (EuclideanSpace ℝ (Fin n)))
    · have hψ_at : ContDiffAt ℝ 1 (ψ i) x := ((hψ_cd i).of_le (by simp)).contDiffAt
      have hw_at : ContDiffAt ℝ 1 (wi i) x :=
        (hw_cd (eFin.symm i)).contDiffAt ((U i).isOpen.mem_nhds hxU)
      exact hψ_at.mul hw_at
    · have hx_not : x ∉ tsupport (ψ i) := fun hm ↦ hxU (hψ_supp i hm)
      have hev : (fun y ↦ ψ i y * wi i y) =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx_not] with y hy
        simp [hy]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  have hg_cpt : HasCompactSupport g := by
    have hg_fn : g = ∑ i : Fin m, ψ i * wi i := by
      ext x; simp only [g, Finset.sum_apply, Pi.mul_apply]
    rw [hg_fn]
    exact HasCompactSupport.finset_sum (s := (Finset.univ : Finset (Fin m)))
      fun i _ ↦ (hψ_cpt i).mul_right
  have hg_eq_cl : EqOn g g₀ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    intro x hx
    dsimp only [g]
    have hterm : ∀ i : Fin m, ψ i x * wi i x = ψ i x * g₀ x := fun i ↦ by
      by_cases hxU : x ∈ (U i : Set (EuclideanSpace ℝ (Fin n)))
      · dsimp only [wi]; rw [hw_eq (eFin.symm i) ⟨hxU, hx⟩]
      · have hx_not : x ∉ tsupport (ψ i) := fun hm ↦ hxU (hψ_supp i hm)
        rw [image_eq_zero_of_notMem_tsupport hx_not, zero_mul, zero_mul]
    simp_rw [hterm, ← Finset.sum_mul, hψ_sum x hx, one_mul]
  refine ⟨g, hg_cd, hg_cpt, ?_, fun x hx ↦ ?_⟩
  · filter_upwards [huQ_ae, hg₀_ae, ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 hxΩ
    rw [← h1, h2, hg_eq_cl (subset_closure hxΩ)]
  · rw [hg_eq_cl hx.1, hg₀_bdry x hx]

/-- **Boundary `C¹` extension of a strictly positive `C²(Ω)` Schrödinger ground state.**
If `gs : IsSchrodingerGroundState Ω V lam u₁ g₁` on a bounded `C^{1,1}` domain `Ω ⊆ ℝⁿ` with
`V ∈ L^∞(Ω)`, then `g₁` admits a compactly supported `C¹(ℝⁿ)` extension `g` that agrees with `g₁`
on `Ω`, vanishes on `∂Ω`, is `C²(Ω)`, strictly positive on `Ω`, and solves `-Δ g + V g = λ g`
pointwise on `Ω`. -/
theorem IsSchrodingerGroundState.exists_contDiff_one_extension {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {lam : ℝ} {u₁ : W1p0 volume Ω 2} {g₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (gs : IsSchrodingerGroundState Ω V lam u₁ g₁) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 g ∧
      HasCompactSupport g ∧
      EqOn g g₁ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      W1p.value (u₁ : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set _)] g ∧
      ContDiffOn ℝ 2 g (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 < g x) ∧
      (∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), g x = 0) ∧
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), -Δ g x + V x * g x = lam * g x := by
  obtain ⟨g, hg_cd1, hg_cpt, hg_ae, hg_bdry⟩ :=
    exists_contDiff_one_extension_of_schrodinger_eigenfunction hn hΩ hV gs.weak_eq
  have hae : EqOn g g₁ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    have h_ae : g =ᵐ[volume.restrict (Ω : Set _)] g₁ := hg_ae.symm.trans gs.ae_eq
    exact Measure.eqOn_of_ae_eq h_ae hg_cd1.continuous.continuousOn gs.contDiffOn.continuousOn
      (Ω.isOpen.interior_eq.symm ▸ subset_closure)
  have hnh : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), g =ᶠ[𝓝 x] g₁ := fun x hx ↦
    eventually_nhds_iff.2 ⟨Ω, fun _ hy ↦ hae hy, Ω.isOpen, hx⟩
  refine ⟨g, hg_cd1, hg_cpt, hae, ?_, gs.contDiffOn.congr hae, fun x hx ↦ ?_, hg_bdry,
    fun x hx ↦ ?_⟩
  · filter_upwards [gs.ae_eq, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hmem
    rw [hx, hae hmem]
  · rw [hae hx]; exact gs.strictPos x hx
  · rw [(InnerProductSpace.laplacian_congr_nhds (hnh x hx)).eq_of_nhds, hae hx]
    exact gs.pde x hx

end BoundaryC1Extension

/-! ### 3. Harmonic-oscillator witness on the Euclidean unit ball -/

section Witness

/-- **Concrete witness on the unit ball `B₁(0) ⊆ ℝⁿ` (`n ≥ 1`) with harmonic potential `‖x‖²`.**
Verifies `IsC11Domain` and all ground-state extension hypotheses from
`IsSchrodingerGroundState.exists_contDiff_one_extension`. -/
theorem c11_schrodinger_eigenfunction_ball_witness {n : ℕ} (hn : 0 < n) :
    let Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 1, isOpen_ball⟩
    let V : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ 2
    IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
    MemLp V (⊤ : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
    (∃ (lam : ℝ) (u₁ : W1p0 volume Ω 2) (g : EuclideanSpace ℝ (Fin n) → ℝ),
      u₁ ≠ 0 ∧ ‖W1p.value (u₁ : W1p volume Ω 2)‖ = 1 ∧
      ContDiff ℝ 1 g ∧ HasCompactSupport g ∧
      W1p.value (u₁ : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set _)] g ∧
      ContDiffOn ℝ 2 g (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 < g x) ∧
      (∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), g x = 0) ∧
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), -Δ g x + V x * g x = lam * g x) := by
  intro Ω V
  have hC11 : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    isC11Domain_ball hn 0 zero_lt_one
  obtain ⟨hne, hbdd, hconn, hV_mem, hV_loc, -⟩ := schrodinger_groundState_ball_witness hn
  obtain ⟨lam, u₁, g₁, gs⟩ :=
    exists_isSchrodingerGroundState hn hne hbdd hconn hV_mem (by norm_num) (by norm_num) hV_loc
  obtain ⟨g, hg_cd1, hg_cpt, _, hg_ae, hg_cd2, hg_pos, hg_bdry, hg_pde⟩ :=
    gs.exists_contDiff_one_extension hn hC11 hV_mem
  exact ⟨hC11, hV_mem, lam, u₁, g, gs.ne_zero, gs.norm_value, hg_cd1, hg_cpt, hg_ae, hg_cd2,
    hg_pos, hg_bdry, hg_pde⟩

end Witness

end EllipticPDE

end
