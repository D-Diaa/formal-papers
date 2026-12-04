/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.HypoellipticDiffusion.NessSubelliptic
public import PaperLib.Probability.HypoellipticDiffusion.StationaryExistence

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# Formal Fokker–Planck Adjoint and Fourier-Space Stationary PDE

This module defines the pointwise formal $L^2(\mathrm{volume})$-adjoint $L_0^*$ of the time-$0$
unscaled Langevin generator `BoundaryLangevinDiffusion.unscaledGeneratorAt 0`, bridges it to the
Schwartz-space operator `fpOp` from `KohnFourier`, and proves that the Fourier transform of any
generator-stationary probability measure satisfies the exact Fourier-space PDE
$\widehat{P}\psi = 0$.

## Main declarations

* `ProbabilityTheory.BoundaryLangevinDiffusion.unscaledAdjointAt0`:
  pointwise formal $L^2(\mathrm{volume})$-adjoint $L_0^*$ of `B.unscaledGeneratorAt 0`.
* `ProbabilityTheory.measFourier`:
  Fourier transform of a finite measure on `EuclideanSpace ℝ ι`.
* `ProbabilityTheory.fourier_pde_measFourier`:
  every generator-stationary probability measure satisfies the exact Fourier-space stationary PDE.
-/

@[expose] public section

open Set Filter Topology MeasureTheory SchwartzMap FourierTransform LineDeriv
open scoped ContDiff NNReal ENNReal RealInnerProductSpace ComplexConjugate

namespace ProbabilityTheory

section FormalAdjoint

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Pointwise formal $L^2(\mathrm{volume})$-adjoint $L_0^*$ of the time-$0$ unscaled Langevin
generator `B.unscaledGeneratorAt 0`, for linear energy-conserving bulk vector fields $A_0, X_k$. -/
noncomputable def BoundaryLangevinDiffusion.unscaledAdjointAt0
    (B : BoundaryLangevinDiffusion ι κ) (ρ : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  -vecFieldAct (B.driftAt 0) ρ x +
    (B.γ / 2) * ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ) x +
    (B.γTilde / 2) * ((B.TMinus : ℝ) * coordPartial B.iMinus (coordPartial B.iMinus ρ) x +
      x B.iMinus * coordPartial B.iMinus ρ x +
      (B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus ρ) x +
      x B.iPlus * coordPartial B.iPlus ρ x + 2 * ρ x)

/-- Pointwise evaluation of `BoundaryLangevinDiffusion.unscaledAdjointAt0`. -/
@[simp] lemma BoundaryLangevinDiffusion.unscaledAdjointAt0_apply
    (B : BoundaryLangevinDiffusion ι κ) (ρ : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    B.unscaledAdjointAt0 ρ x =
      -vecFieldAct (B.driftAt 0) ρ x +
        (B.γ / 2) * ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ) x +
        (B.γTilde / 2) * ((B.TMinus : ℝ) * coordPartial B.iMinus (coordPartial B.iMinus ρ) x +
          x B.iMinus * coordPartial B.iMinus ρ x +
          (B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus ρ) x +
          x B.iPlus * coordPartial B.iPlus ρ x + 2 * ρ x) := rfl

/-- Function-level definitional equation for `BoundaryLangevinDiffusion.unscaledAdjointAt0`. -/
lemma BoundaryLangevinDiffusion.unscaledAdjointAt0_def (B : BoundaryLangevinDiffusion ι κ) :
    B.unscaledAdjointAt0 = fun ρ x ↦
      -vecFieldAct (B.driftAt 0) ρ x +
        (B.γ / 2) * ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ) x +
        (B.γTilde / 2) * ((B.TMinus : ℝ) * coordPartial B.iMinus (coordPartial B.iMinus ρ) x +
          x B.iMinus * coordPartial B.iMinus ρ x +
          (B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus ρ) x +
          x B.iPlus * coordPartial B.iPlus ρ x + 2 * ρ x) := rfl

/-- Smoothness ($C^\infty$) of `B.unscaledAdjointAt0 ρ` for smooth `ρ`. -/
theorem BoundaryLangevinDiffusion.contDiff_unscaledAdjointAt0
    (B : BoundaryLangevinDiffusion ι κ) {ρ : (ι → ℝ) → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (B.unscaledAdjointAt0 ρ) := by
  have hdr : ContDiff ℝ ∞ (fun x ↦ -vecFieldAct (B.driftAt 0) ρ x) :=
    (contDiff_vecFieldAct (B.contDiff_driftAt 0) hρ).neg
  have hbulk : ContDiff ℝ ∞ (fun x ↦ (B.γ / 2) *
      ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ) x) :=
    contDiff_const.mul (ContDiff.sum fun k _ ↦
      contDiff_vecFieldAct (B.contDiff_X k) (contDiff_vecFieldAct (B.contDiff_X k) hρ))
  have hm1 := contDiff_coordPartial B.iMinus hρ
  have hm2 := contDiff_coordPartial B.iMinus hm1
  have hp1 := contDiff_coordPartial B.iPlus hρ
  have hp2 := contDiff_coordPartial B.iPlus hp1
  have hxm : ContDiff ℝ ∞ (fun x : ι → ℝ ↦ x B.iMinus) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) B.iMinus).contDiff
  have hxp : ContDiff ℝ ∞ (fun x : ι → ℝ ↦ x B.iPlus) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) B.iPlus).contDiff
  have hbdry : ContDiff ℝ ∞ (fun x ↦ (B.γTilde / 2) *
      ((B.TMinus : ℝ) * coordPartial B.iMinus (coordPartial B.iMinus ρ) x +
        x B.iMinus * coordPartial B.iMinus ρ x +
        (B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus ρ) x +
        x B.iPlus * coordPartial B.iPlus ρ x + 2 * ρ x)) :=
    contDiff_const.mul
      ((((contDiff_const.mul hm2).add (hxm.mul hm1)).add
        (contDiff_const.mul hp2)).add (hxp.mul hp1) |>.add (contDiff_const.mul hρ))
  exact (hdr.add hbulk).add hbdry

end FormalAdjoint

section SchwartzBridge

private lemma fderiv_comp_ofLp_ofReal {ι : Type*} [Finite ι] {f : (ι → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (x v : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ (f (WithLp.ofLp y) : ℂ)) x v =
      (fderiv ℝ f (WithLp.ofLp x) (WithLp.ofLp v) : ℂ) := by
  obtain ⟨_⟩ := nonempty_fintype ι
  let e : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).toContinuousLinearMap
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ f (WithLp.ofLp y))
      ((fderiv ℝ f (WithLp.ofLp x)).comp e) x :=
    (hf (WithLp.ofLp x)).hasFDerivAt.comp x e.hasFDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ (f (WithLp.ofLp y) : ℂ))
      (Complex.ofRealCLM.comp ((fderiv ℝ f (WithLp.ofLp x)).comp e)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x h1
  exact congrArg (fun L ↦ L v) h2.fderiv

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

private lemma lineDerivOp_real_lift {u : 𝓢(EuclideanSpace ℝ ι, ℂ)} {f : (ι → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (hu : ∀ x, u x = (f (WithLp.ofLp x) : ℂ))
    (i : ι) (x : EuclideanSpace ℝ ι) :
    (∂_{EuclideanSpace.single i (1 : ℝ)} u) x =
      (coordPartial i f (WithLp.ofLp x) : ℂ) := by
  rw [lineDerivOp_apply_eq_fderiv, show (u : EuclideanSpace ℝ ι → ℂ) =
    fun y ↦ (f (WithLp.ofLp y) : ℂ) from funext hu, fderiv_comp_ofLp_ofReal hf]
  have hs : WithLp.ofLp (EuclideanSpace.single i (1 : ℝ)) = Pi.single i (1 : ℝ) := by
    ext j
    simp [EuclideanSpace.single, Pi.single_apply]
  rw [hs, coordPartial_apply, (hf _).lineDeriv_eq_fderiv]

private lemma linVecFieldOp_real_lift {A : (ι → ℝ) → (ι → ℝ)} (hA : IsLinearMap ℝ A)
    {u : 𝓢(EuclideanSpace ℝ ι, ℂ)} {f : (ι → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (hu : ∀ x, u x = (f (WithLp.ofLp x) : ℂ))
    (x : EuclideanSpace ℝ ι) :
    linVecFieldOp (eucLinOf hA) u x = (vecFieldAct A f (WithLp.ofLp x) : ℂ) := by
  rw [linVecFieldOp_apply, show (u : EuclideanSpace ℝ ι → ℂ) =
    fun y ↦ (f (WithLp.ofLp y) : ℂ) from funext hu, fderiv_comp_ofLp_ofReal hf]
  have hAv : WithLp.ofLp (eucLinOf hA x) = A (WithLp.ofLp x) := rfl
  rw [hAv, vecFieldAct_eq_fderiv _ (hf _)]

private lemma linVecFieldOp_bdryProjOp_real_lift (B : BoundaryLangevinDiffusion ι κ)
    {u : 𝓢(EuclideanSpace ℝ ι, ℂ)} {f : (ι → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (hu : ∀ x, u x = (f (WithLp.ofLp x) : ℂ))
    (x : EuclideanSpace ℝ ι) :
    linVecFieldOp (bdryProjOp B) u x =
      ((WithLp.ofLp x B.iMinus * coordPartial B.iMinus f (WithLp.ofLp x) +
        WithLp.ofLp x B.iPlus * coordPartial B.iPlus f (WithLp.ofLp x) : ℝ) : ℂ) := by
  rw [linVecFieldOp_apply, show (u : EuclideanSpace ℝ ι → ℂ) =
    fun y ↦ (f (WithLp.ofLp y) : ℂ) from funext hu, fderiv_comp_ofLp_ofReal hf,
    bdryProjOp_apply]
  have hv : WithLp.ofLp ((x B.iMinus) • EuclideanSpace.single B.iMinus (1 : ℝ) +
      (x B.iPlus) • EuclideanSpace.single B.iPlus (1 : ℝ)) =
      (WithLp.ofLp x B.iMinus) • Pi.single B.iMinus (1 : ℝ) +
      (WithLp.ofLp x B.iPlus) • Pi.single B.iPlus (1 : ℝ) := by
    ext j
    simp [EuclideanSpace.single, Pi.single_apply]
  rw [hv, map_add, map_smul, map_smul]
  simp only [coordPartial_apply, (hf _).lineDeriv_eq_fderiv, smul_eq_mul]

/-- Pointwise evaluation of the Schwartz-space Fokker–Planck operator `fpOp` on the lift of a real
smooth function `f` equals `-2 * B.unscaledAdjointAt0 f`. -/
theorem fpOp_real_lift [Fintype κ] (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {u : 𝓢(EuclideanSpace ℝ ι, ℂ)} {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hu : ∀ x, u x = (f (WithLp.ofLp x) : ℂ))
    (x : EuclideanSpace ℝ ι) :
    fpOp B hA₀ hX u x = ((-2 * B.unscaledAdjointAt0 f (WithLp.ofLp x) : ℝ) : ℂ) := by
  have hdf : Differentiable ℝ f := hf.differentiable (by simp)
  have hX1 : ∀ k : κ, Differentiable ℝ (vecFieldAct (B.X k) f) := fun k ↦
    (contDiff_vecFieldAct (B.contDiff_X k) hf).differentiable (by simp)
  have hm1 : Differentiable ℝ (coordPartial B.iMinus f) :=
    (contDiff_coordPartial B.iMinus hf).differentiable (by simp)
  have hp1 : Differentiable ℝ (coordPartial B.iPlus f) :=
    (contDiff_coordPartial B.iPlus hf).differentiable (by simp)
  rw [fpOp_def]
  simp only [sub_apply, add_apply, smul_apply, sum_apply, smul_eq_mul]
  have hX2 : ∀ k : κ, linVecFieldOp (eucLinOf (hX k)) (linVecFieldOp (eucLinOf (hX k)) u) x =
      (vecFieldAct (B.X k) (vecFieldAct (B.X k) f) (WithLp.ofLp x) : ℂ) := fun k ↦
    linVecFieldOp_real_lift (hX k) (hX1 k) (fun y ↦ linVecFieldOp_real_lift (hX k) hdf hu y) x
  have hm2 : (∂_{EuclideanSpace.single B.iMinus (1 : ℝ)}
      (∂_{EuclideanSpace.single B.iMinus (1 : ℝ)} u)) x =
      (coordPartial B.iMinus (coordPartial B.iMinus f) (WithLp.ofLp x) : ℂ) :=
    lineDerivOp_real_lift hm1 (fun y ↦ lineDerivOp_real_lift hdf hu B.iMinus y) B.iMinus x
  have hp2 : (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)}
      (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)} u)) x =
      (coordPartial B.iPlus (coordPartial B.iPlus f) (WithLp.ofLp x) : ℂ) :=
    lineDerivOp_real_lift hp1 (fun y ↦ lineDerivOp_real_lift hdf hu B.iPlus y) B.iPlus x
  have hA0 : linVecFieldOp (eucLinOf hA₀) u x = (vecFieldAct B.A₀ f (WithLp.ofLp x) : ℂ) :=
    linVecFieldOp_real_lift hA₀ hdf hu x
  have hbd : linVecFieldOp (bdryProjOp B) u x =
      ((WithLp.ofLp x B.iMinus * coordPartial B.iMinus f (WithLp.ofLp x) +
        WithLp.ofLp x B.iPlus * coordPartial B.iPlus f (WithLp.ofLp x) : ℝ) : ℂ) :=
    linVecFieldOp_bdryProjOp_real_lift B hdf hu x
  have hdp : (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)} u) x =
      (coordPartial B.iPlus f (WithLp.ofLp x) : ℂ) :=
    lineDerivOp_real_lift hdf hu B.iPlus x
  have hdrift : vecFieldAct (B.driftAt 0) f (WithLp.ofLp x) =
      vecFieldAct B.A₀ f (WithLp.ofLp x) +
        B.τExt 0 * coordPartial B.iPlus f (WithLp.ofLp x) := by
    rw [vecFieldAct_eq_fderiv _ (hdf _), B.driftAt_apply, map_add, map_smul, smul_eq_mul,
      vecFieldAct_eq_fderiv _ (hdf _), coordPartial_apply, (hdf _).lineDeriv_eq_fderiv]
  simp_rw [hX2]
  rw [hm2, hp2, hA0, hbd, hdp, hu x, B.unscaledAdjointAt0_apply, hdrift]
  push_cast
  ring

/-- Formal $L^2(\mathrm{volume})$ integration-by-parts duality between `fpOp` and
`-2 * B.unscaledGeneratorAt 0` on Schwartz functions. -/
theorem inner_fpOp_eq_inner_neg_two_gen [Fintype κ] (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {φ v : 𝓢(EuclideanSpace ℝ ι, ℂ)} {φ_r : (ι → ℝ) → ℝ}
    (hφ_smooth : ContDiff ℝ ∞ φ_r) (hφ : ∀ x, φ x = (φ_r (WithLp.ofLp x) : ℂ)) :
    inner ℂ (φ.toLp 2 volume) ((fpOp B hA₀ hX v).toLp 2 volume) =
      ∫ x : EuclideanSpace ℝ ι,
        ((-2 * B.unscaledGeneratorAt 0 φ_r (WithLp.ofLp x) : ℝ) : ℂ) * v x := by
  let Lφ : 𝓢(EuclideanSpace ℝ ι, ℂ) :=
    -(∑ j : κ ⊕ Bool, diffOp B hX j (diffOp B hX j φ)) + (2 : ℂ) • driftOp B hA₀ φ
  have hadj : inner ℂ (φ.toLp 2 volume) ((fpOp B hA₀ hX v).toLp 2 volume) =
      inner ℂ (Lφ.toLp 2 volume) (v.toLp 2 volume) := by
    rw [fpOp_eq_neg_sum_sub, schwartz_toLp_sub, schwartz_toLp_sub, inner_sub_right,
      inner_sub_right, schwartz_toLp_neg, inner_neg_right, schwartz_toLp_sum, inner_sum]
    have hsum : ∑ j : κ ⊕ Bool, inner ℂ (φ.toLp 2 volume)
        ((diffOp B hX j (diffOp B hX j v)).toLp 2 volume) =
        ∑ j : κ ⊕ Bool, inner ℂ ((diffOp B hX j (diffOp B hX j φ)).toLp 2 volume)
          (v.toLp 2 volume) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_diffOp_right, inner_diffOp_right, neg_neg]
    have hdrift : inner ℂ (φ.toLp 2 volume) (((2 : ℂ) • driftOp B hA₀ v).toLp 2 volume) =
        -inner ℂ (((2 : ℂ) • driftOp B hA₀ φ).toLp 2 volume) (v.toLp 2 volume) -
          (2 * (B.γTilde : ℂ)) * inner ℂ (φ.toLp 2 volume) (v.toLp 2 volume) := by
      rw [schwartz_toLp_smul, schwartz_toLp_smul, inner_smul_right, inner_smul_left,
        inner_driftOp_right]
      simp only [map_ofNat]
      ring
    have hconst : inner ℂ (φ.toLp 2 volume) (((2 * (B.γTilde : ℂ)) • v).toLp 2 volume) =
        (2 * (B.γTilde : ℂ)) * inner ℂ (φ.toLp 2 volume) (v.toLp 2 volume) := by
      rw [schwartz_toLp_smul, inner_smul_right]
    rw [hsum, hdrift, hconst]
    simp only [Lφ, schwartz_toLp_add, schwartz_toLp_neg, schwartz_toLp_sum, inner_add_left,
      inner_neg_left, sum_inner]
    ring
  rw [hadj, SchwartzMap.inner_toL2_toL2_eq Lφ v volume]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hLφ_val : Lφ x = ((-2 * B.unscaledGeneratorAt 0 φ_r (WithLp.ofLp x) : ℝ) : ℂ) := by
    have hdφ : Differentiable ℝ φ_r := hφ_smooth.differentiable (by simp)
    have hX1 : ∀ k : κ, Differentiable ℝ (vecFieldAct (B.X k) φ_r) := fun k ↦
      (contDiff_vecFieldAct (B.contDiff_X k) hφ_smooth).differentiable (by simp)
    have hm1 : Differentiable ℝ (coordPartial B.iMinus φ_r) :=
      (contDiff_coordPartial B.iMinus hφ_smooth).differentiable (by simp)
    have hp1 : Differentiable ℝ (coordPartial B.iPlus φ_r) :=
      (contDiff_coordPartial B.iPlus hφ_smooth).differentiable (by simp)
    have hLφ_exp : Lφ =
        -(B.γ : ℂ) • (∑ k : κ,
            linVecFieldOp (eucLinOf (hX k)) (linVecFieldOp (eucLinOf (hX k)) φ)) -
        (B.γTilde * (B.TMinus : ℝ) : ℂ) •
          (∂_{EuclideanSpace.single B.iMinus (1 : ℝ)}
            (∂_{EuclideanSpace.single B.iMinus (1 : ℝ)} φ)) -
        (B.γTilde * (B.TPlus : ℝ) : ℂ) •
          (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)}
            (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)} φ)) -
        (2 : ℂ) • linVecFieldOp (eucLinOf hA₀) φ +
        (B.γTilde : ℂ) • linVecFieldOp (bdryProjOp B) φ -
        (2 * B.τExt 0 : ℂ) • (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)} φ) := by
      have hsum : ∑ j : κ ⊕ Bool, diffOp B hX j (diffOp B hX j φ) =
          (B.γ : ℂ) • (∑ k : κ,
              linVecFieldOp (eucLinOf (hX k)) (linVecFieldOp (eucLinOf (hX k)) φ)) +
          (B.γTilde * (B.TMinus : ℝ) : ℂ) •
            (∂_{EuclideanSpace.single B.iMinus (1 : ℝ)}
              (∂_{EuclideanSpace.single B.iMinus (1 : ℝ)} φ)) +
          (B.γTilde * (B.TPlus : ℝ) : ℂ) •
            (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)}
              (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)} φ)) := by
        rw [Fintype.sum_sum_type, Fintype.sum_bool, add_comm (diffOp B hX (Sum.inr true) _)]
        have hbulk : ∑ k : κ, diffOp B hX (Sum.inl k) (diffOp B hX (Sum.inl k) φ) =
            (B.γ : ℂ) • (∑ k : κ,
              linVecFieldOp (eucLinOf (hX k)) (linVecFieldOp (eucLinOf (hX k)) φ)) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [diffOp_inl, linVecFieldOp_smul, smul_smul, ← Complex.ofReal_mul,
            Real.mul_self_sqrt B.γ_nonneg]
        have hm : diffOp B hX (Sum.inr false) (diffOp B hX (Sum.inr false) φ) =
            (B.γTilde * (B.TMinus : ℝ) : ℂ) •
              (∂_{EuclideanSpace.single B.iMinus (1 : ℝ)}
                (∂_{EuclideanSpace.single B.iMinus (1 : ℝ)} φ)) := by
          simp only [diffOp_inr_false, lineDerivOp_smul, smul_smul, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (mul_nonneg B.γTilde_pos.le B.TMinus.coe_nonneg)]
        have hp : diffOp B hX (Sum.inr true) (diffOp B hX (Sum.inr true) φ) =
            (B.γTilde * (B.TPlus : ℝ) : ℂ) •
              (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)}
                (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)} φ)) := by
          simp only [diffOp_inr_true, lineDerivOp_smul, smul_smul, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (mul_nonneg B.γTilde_pos.le B.TPlus.coe_nonneg)]
        rw [hbulk, hm, hp]
        abel
      have hdrift : (2 : ℂ) • driftOp B hA₀ φ =
          -(2 : ℂ) • linVecFieldOp (eucLinOf hA₀) φ +
          (B.γTilde : ℂ) • linVecFieldOp (bdryProjOp B) φ -
          (2 * B.τExt 0 : ℂ) • (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)} φ) := by
        rw [driftOp_def, driftLin_def, linVecFieldOp_add_left, linVecFieldOp_neg_left,
          linVecFieldOp_smul_left, smul_sub, smul_add, smul_neg, smul_smul, smul_smul]
        have hc : (2 : ℂ) * ((B.γTilde / 2 : ℝ) : ℂ) = (B.γTilde : ℂ) := by
          push_cast; ring
        rw [hc, neg_smul]
      dsimp only [Lφ]
      rw [hsum, hdrift]
      module
    rw [hLφ_exp]
    simp only [sub_apply, add_apply, smul_apply, sum_apply, smul_eq_mul]
    have hX2 : ∀ k : κ, linVecFieldOp (eucLinOf (hX k)) (linVecFieldOp (eucLinOf (hX k)) φ) x =
        (vecFieldAct (B.X k) (vecFieldAct (B.X k) φ_r) (WithLp.ofLp x) : ℂ) := fun k ↦
      linVecFieldOp_real_lift (hX k) (hX1 k) (fun y ↦ linVecFieldOp_real_lift (hX k) hdφ hφ y) x
    have hm2 : (∂_{EuclideanSpace.single B.iMinus (1 : ℝ)}
        (∂_{EuclideanSpace.single B.iMinus (1 : ℝ)} φ)) x =
        (coordPartial B.iMinus (coordPartial B.iMinus φ_r) (WithLp.ofLp x) : ℂ) :=
      lineDerivOp_real_lift hm1 (fun y ↦ lineDerivOp_real_lift hdφ hφ B.iMinus y) B.iMinus x
    have hp2 : (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)}
        (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)} φ)) x =
        (coordPartial B.iPlus (coordPartial B.iPlus φ_r) (WithLp.ofLp x) : ℂ) :=
      lineDerivOp_real_lift hp1 (fun y ↦ lineDerivOp_real_lift hdφ hφ B.iPlus y) B.iPlus x
    have hA0 : linVecFieldOp (eucLinOf hA₀) φ x = (vecFieldAct B.A₀ φ_r (WithLp.ofLp x) : ℂ) :=
      linVecFieldOp_real_lift hA₀ hdφ hφ x
    have hbd : linVecFieldOp (bdryProjOp B) φ x =
        ((WithLp.ofLp x B.iMinus * coordPartial B.iMinus φ_r (WithLp.ofLp x) +
          WithLp.ofLp x B.iPlus * coordPartial B.iPlus φ_r (WithLp.ofLp x) : ℝ) : ℂ) :=
      linVecFieldOp_bdryProjOp_real_lift B hdφ hφ x
    have hdp : (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)} φ) x =
        (coordPartial B.iPlus φ_r (WithLp.ofLp x) : ℂ) :=
      lineDerivOp_real_lift hdφ hφ B.iPlus x
    have hdrift_r : vecFieldAct (B.driftAt 0) φ_r (WithLp.ofLp x) =
        vecFieldAct B.A₀ φ_r (WithLp.ofLp x) +
          B.τExt 0 * coordPartial B.iPlus φ_r (WithLp.ofLp x) := by
      rw [vecFieldAct_eq_fderiv _ (hdφ _), B.driftAt_apply, map_add, map_smul, smul_eq_mul,
        vecFieldAct_eq_fderiv _ (hdφ _), coordPartial_apply, (hdφ _).lineDeriv_eq_fderiv]
    simp_rw [hX2]
    rw [hm2, hp2, hA0, hbd, hdp, B.unscaledGeneratorAt_apply, hdrift_r,
      coordOrnsteinUhlenbeck_apply, coordOrnsteinUhlenbeck_apply]
    push_cast
    ring
  dsimp only
  rw [hLφ_val, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]

end SchwartzBridge

section FourierPDE

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Fourier transform of a measure `ν_E` on `EuclideanSpace ℝ ι`, defined as
`ζ ↦ ∫ x, 𝐞 (-⟪x, ζ⟫) ∂ν_E`. -/
noncomputable def measFourier (ν_E : Measure (EuclideanSpace ℝ ι))
    (ζ : EuclideanSpace ℝ ι) : ℂ :=
  VectorFourier.fourierIntegral Real.fourierChar ν_E (innerSL ℝ).toLinearMap₁₂
    (fun _ ↦ (1 : ℂ)) ζ

/-- Pointwise integral formula for `measFourier`. -/
@[simp] lemma measFourier_apply (ν_E : Measure (EuclideanSpace ℝ ι)) (ζ : EuclideanSpace ℝ ι) :
    measFourier ν_E ζ = ∫ x : EuclideanSpace ℝ ι, (Real.fourierChar (-inner ℝ x ζ) : ℂ) ∂ν_E := by
  simp [measFourier, VectorFourier.fourierIntegral, Circle.smul_def]

/-- Definitional formula for `measFourier`. -/
lemma measFourier_def (ν_E : Measure (EuclideanSpace ℝ ι)) :
    measFourier ν_E = VectorFourier.fourierIntegral Real.fourierChar ν_E
      (innerSL ℝ).toLinearMap₁₂ (fun _ ↦ (1 : ℂ)) := rfl

/-- The Fourier transform of any probability measure is uniformly bounded by `1`. -/
theorem norm_measFourier_le_one (ν_E : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ν_E] (ζ : EuclideanSpace ℝ ι) :
    ‖measFourier ν_E ζ‖ ≤ 1 := by
  have h := VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar ν_E
    (innerSL ℝ).toLinearMap₁₂ (fun _ ↦ (1 : ℂ)) ζ
  simpa [measFourier] using h

/-- For a generator-stationary measure, the unscaled generator integrates to zero against every
admissible observable. -/
theorem integral_unscaledGeneratorAt_eq_zero_of_stationary [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) {ν : Measure (ι → ℝ)}
    (hν : IsGeneratorStationaryMeasure B ν) {F : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) :
    ∫ x, B.unscaledGeneratorAt 0 F x ∂ν = 0 := by
  have h0 : ∫ x, B.generatorAt 0 F x ∂ν = 0 := (hν.2 hF).2
  simp_rw [B.generatorAt_apply] at h0
  rw [integral_const_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left B.scale_pos.ne'

/-- Every polynomial moment of the `EuclideanSpace` pushforward of a generator-stationary
probability measure is finite. -/
theorem integrable_norm_pow_pushforward [DecidableEq ι] (B : BoundaryLangevinDiffusion ι κ)
    [B.IsHypoelliptic] (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν]
    (hν : IsGeneratorStationaryMeasure B ν) (n : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ n) (ν.map (@WithLp.toLp 2 (ι → ℝ))) := by
  have hcc : ∀ φ : (ι → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, B.unscaledGeneratorAt 0 φ x ∂ν = 0 := fun φ hφ hs ↦
    integral_unscaledGeneratorAt_eq_zero_of_stationary B hν
      (IsAdmissibleObservable.of_hasCompactSupport hφ hs)
  have hcomp : Integrable (fun x : ι → ℝ ↦ ‖WithLp.toLp 2 x‖ ^ n) ν := by
    let e : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
      (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap
    have hcont : Continuous (fun x : ι → ℝ ↦ ‖e x‖ ^ n) := by fun_prop
    have hpoly : HasPolynomialGrowth (fun x : ι → ℝ ↦ ‖e x‖ ^ n) := by
      refine ⟨‖e‖ ^ n, n, by positivity, fun x ↦ ?_⟩
      rw [Real.norm_of_nonneg (by positivity)]
      have hle : ‖e x‖ ≤ ‖e‖ * ‖x‖ := e.le_opNorm x
      calc ‖e x‖ ^ n ≤ (‖e‖ * ‖x‖) ^ n := pow_le_pow_left₀ (norm_nonneg _) hle n
        _ = ‖e‖ ^ n * ‖x‖ ^ n := mul_pow _ _ _
        _ ≤ ‖e‖ ^ n * (1 + ‖x‖ ^ n) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact B.integrable_of_hasPolynomialGrowth_of_compactly_supported hA₀ hX hcc hcont hpoly
  have hm : Measurable (@WithLp.toLp 2 (ι → ℝ)) :=
    (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable
  exact (integrable_map_measure (by fun_prop) hm.aemeasurable).mpr hcomp

/-- The Fourier transform of a measure with all finite polynomial moments is $C^\infty$. -/
theorem contDiff_measFourier (ν_E : Measure (EuclideanSpace ℝ ι))
    (hmom : ∀ n : ℕ, Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ n) ν_E) :
    ContDiff ℝ ∞ (measFourier ν_E) := by
  apply VectorFourier.contDiff_fourierIntegral (innerSL ℝ)
  intro n _
  simpa using hmom n

private lemma deriv_parametric_fourier (ν_E : Measure (EuclideanSpace ℝ ι))
    (c₀ c₁ : EuclideanSpace ℝ ι → ℂ) (ζ v : EuclideanSpace ℝ ι)
    (hc₀_cont : Continuous c₀) (hc₁_cont : Continuous c₁)
    (hc₀_int : Integrable c₀ ν_E) (hc₁_int : Integrable c₁ ν_E)
    (hc₀x_int : Integrable (fun x ↦ ‖c₀ x‖ * ‖x‖) ν_E)
    (hc₁x_int : Integrable (fun x ↦ ‖c₁ x‖ * ‖x‖) ν_E) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ x : EuclideanSpace ℝ ι,
        (c₀ x + (t : ℂ) * c₁ x) * (Real.fourierChar (-inner ℝ x (ζ + t • v)) : ℂ) ∂ν_E)
      (∫ x : EuclideanSpace ℝ ι,
        (c₁ x + c₀ x * (-(2 * Real.pi * Complex.I) * (inner ℝ x v : ℂ))) *
          (Real.fourierChar (-inner ℝ x ζ) : ℂ) ∂ν_E) 0 := by
  let F : ℝ → EuclideanSpace ℝ ι → ℂ := fun t x ↦
    (c₀ x + (t : ℂ) * c₁ x) * (Real.fourierChar (-inner ℝ x (ζ + t • v)) : ℂ)
  let F' : ℝ → EuclideanSpace ℝ ι → ℂ := fun t x ↦
    (c₁ x + (c₀ x + (t : ℂ) * c₁ x) * (-(2 * Real.pi * Complex.I) * (inner ℝ x v : ℂ))) *
      (Real.fourierChar (-inner ℝ x (ζ + t • v)) : ℂ)
  let bound : EuclideanSpace ℝ ι → ℝ := fun x ↦
    ‖c₁ x‖ + (2 * Real.pi * ‖v‖) * (‖c₀ x‖ * ‖x‖ + ‖c₁ x‖ * ‖x‖)
  have hchar_cont : ∀ t : ℝ, Continuous (fun x : EuclideanSpace ℝ ι ↦
      (Real.fourierChar (-inner ℝ x (ζ + t • v)) : ℂ)) := fun t ↦
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg)
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) ν_E :=
    Filter.Eventually.of_forall fun t ↦
      ((hc₀_cont.add (continuous_const.mul hc₁_cont)).mul (hchar_cont t)).aestronglyMeasurable
  have hF_int0 : Integrable (F 0) ν_E := by
    refine Integrable.mono' hc₀_int.norm ?_ (ae_of_all _ fun x ↦ ?_)
    · have h0 : F 0 = fun x ↦ c₀ x * (Real.fourierChar (-inner ℝ x ζ) : ℂ) := by
        ext x; simp [F]
      rw [h0]
      exact (hc₀_cont.mul (by simpa using hchar_cont 0)).aestronglyMeasurable
    · simp only [F, Complex.ofReal_zero, zero_mul, add_zero, norm_mul, Circle.norm_coe, mul_one,
        le_rfl]
  have hF'_meas : AEStronglyMeasurable (F' 0) ν_E := by
    refine ((hc₁_cont.add ((hc₀_cont.add (continuous_const.mul hc₁_cont)).mul
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_inner.comp (continuous_id.prodMk continuous_const)))))).mul
      (hchar_cont 0)).aestronglyMeasurable
  have hbound_int : Integrable bound ν_E :=
    hc₁_int.norm.add ((hc₀x_int.add hc₁x_int).const_mul (2 * Real.pi * ‖v‖))
  have hbound_le : ∀ᵐ x ∂ν_E, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖F' t x‖ ≤ bound x := by
    refine ae_of_all _ fun x t ht ↦ ?_
    have ht1 : |t| ≤ 1 := le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
    have hnorm_e : ‖(Real.fourierChar (-inner ℝ x (ζ + t • v)) : ℂ)‖ = 1 := Circle.norm_coe _
    have h1 : ‖c₀ x + (t : ℂ) * c₁ x‖ ≤ ‖c₀ x‖ + ‖c₁ x‖ := by
      calc ‖c₀ x + (t : ℂ) * c₁ x‖ ≤ ‖c₀ x‖ + ‖(t : ℂ) * c₁ x‖ := norm_add_le _ _
        _ = ‖c₀ x‖ + |t| * ‖c₁ x‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖c₀ x‖ + 1 * ‖c₁ x‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right ht1 (norm_nonneg _))
        _ = ‖c₀ x‖ + ‖c₁ x‖ := by rw [one_mul]
    have h2 : ‖(-(2 * Real.pi * Complex.I) * (inner ℝ x v : ℂ))‖ ≤ 2 * Real.pi * ‖v‖ * ‖x‖ := by
      rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      calc 2 * Real.pi * |inner ℝ x v| ≤ 2 * Real.pi * (‖x‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x v) (by positivity)
        _ = 2 * Real.pi * ‖v‖ * ‖x‖ := by ring
    calc ‖F' t x‖
        = ‖c₁ x + (c₀ x + (t : ℂ) * c₁ x) * (-(2 * Real.pi * Complex.I) * (inner ℝ x v : ℂ))‖ := by
          simp only [F', norm_mul, hnorm_e, mul_one]
      _ ≤ ‖c₁ x‖ + ‖(c₀ x + (t : ℂ) * c₁ x) *
            (-(2 * Real.pi * Complex.I) * (inner ℝ x v : ℂ))‖ := norm_add_le _ _
      _ = ‖c₁ x‖ + ‖c₀ x + (t : ℂ) * c₁ x‖ *
            ‖-(2 * Real.pi * Complex.I) * (inner ℝ x v : ℂ)‖ := by rw [norm_mul]
      _ ≤ ‖c₁ x‖ + (‖c₀ x‖ + ‖c₁ x‖) * (2 * Real.pi * ‖v‖ * ‖x‖) :=
            add_le_add le_rfl (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
      _ = bound x := by simp only [bound]; ring
  have hderiv : ∀ᵐ x ∂ν_E, ∀ t ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun s ↦ F s x) (F' t x) t := by
    refine ae_of_all _ fun x t _ ↦ ?_
    have hd1 : HasDerivAt (fun s : ℝ ↦ c₀ x + (s : ℂ) * c₁ x) (c₁ x) t := by
      have h := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (c₁ x)
      simpa using h.const_add (c₀ x)
    have hlin : HasDerivAt (fun s : ℝ ↦ -inner ℝ x (ζ + s • v)) (-inner ℝ x v) t := by
      have heq : (fun s : ℝ ↦ -inner ℝ x (ζ + s • v)) =
          fun s : ℝ ↦ -inner ℝ x ζ + (-inner ℝ x v) * s := by
        ext s; rw [inner_add_right, inner_smul_right]; ring
      rw [heq]
      simpa using ((hasDerivAt_id t).const_mul (-inner ℝ x v)).const_add (-inner ℝ x ζ)
    have hd2 : HasDerivAt (fun s : ℝ ↦ (Real.fourierChar (-inner ℝ x (ζ + s • v)) : ℂ))
        ((-(2 * Real.pi * Complex.I) * (inner ℝ x v : ℂ)) *
          (Real.fourierChar (-inner ℝ x (ζ + t • v)) : ℂ)) t := by
      have hcomp := (Real.hasDerivAt_fourierChar (-inner ℝ x (ζ + t • v))).scomp t hlin
      have hcomp' : HasDerivAt (fun s : ℝ ↦ (Real.fourierChar (-inner ℝ x (ζ + s • v)) : ℂ))
          ((-inner ℝ x v) • (2 * Real.pi * Complex.I *
            (Real.fourierChar (-inner ℝ x (ζ + t • v)) : ℂ))) t := hcomp
      convert hcomp' using 1
      rw [Complex.real_smul]
      push_cast
      ring
    have hmul := hd1.mul hd2
    convert hmul using 1
    simp only [F']
    ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds (0 : ℝ)
    zero_lt_one) hF_meas hF_int0 hF'_meas hbound_le hbound_int hderiv).2
  simpa only [F', Complex.ofReal_zero, zero_mul, add_zero, zero_smul] using hres

private lemma fderiv_measFourier_apply (ν_E : Measure (EuclideanSpace ℝ ι))
    (hmom : ∀ n : ℕ, Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ n) ν_E)
    (ζ v : EuclideanSpace ℝ ι) :
    fderiv ℝ (measFourier ν_E) ζ v =
      ∫ x : EuclideanSpace ℝ ι,
        (-(2 * Real.pi * Complex.I) * (inner ℝ x v : ℂ)) *
          (Real.fourierChar (-inner ℝ x ζ) : ℂ) ∂ν_E := by
  have hdiff : DifferentiableAt ℝ (measFourier ν_E) ζ :=
    ((contDiff_measFourier ν_E hmom).differentiable (by simp)) ζ
  have hd_left : HasDerivAt (fun t : ℝ ↦ measFourier ν_E (ζ + t • v))
      (fderiv ℝ (measFourier ν_E) ζ v) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ ζ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ζ
    have hdiff' : HasFDerivAt (measFourier ν_E) (fderiv ℝ (measFourier ν_E) ζ)
        (ζ + (0 : ℝ) • v) := by
      simpa using hdiff.hasFDerivAt
    exact hdiff'.comp_hasDerivAt 0 hline
  have hone_int : Integrable (fun _ : EuclideanSpace ℝ ι ↦ (1 : ℂ)) ν_E := by
    simpa using Complex.ofRealCLM.integrable_comp (hmom 0)
  have hd_right := deriv_parametric_fourier ν_E (fun _ ↦ (1 : ℂ)) (fun _ ↦ (0 : ℂ)) ζ v
    continuous_const continuous_const hone_int (integrable_zero _ _ _)
    (by simpa using hmom 1) (by simp)
  have heq : (fun t : ℝ ↦ measFourier ν_E (ζ + t • v)) =
      fun t : ℝ ↦ ∫ x : EuclideanSpace ℝ ι,
        ((1 : ℂ) + (t : ℂ) * 0) * (Real.fourierChar (-inner ℝ x (ζ + t • v)) : ℂ) ∂ν_E := by
    ext t
    simp [measFourier_apply]
  rw [heq] at hd_left
  have huniq := hd_left.unique hd_right
  simpa using huniq

private lemma fderiv_linVecField_measFourier_apply (ν_E : Measure (EuclideanSpace ℝ ι))
    (hmom : ∀ n : ℕ, Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ n) ν_E)
    (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) (ζ : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun ξ ↦ fderiv ℝ (measFourier ν_E) ξ (A ξ)) ζ (A ζ) =
      ∫ x : EuclideanSpace ℝ ι,
        ((-(2 * Real.pi * Complex.I) * (inner ℝ x (A (A ζ)) : ℂ)) +
          (-(2 * Real.pi * Complex.I) * (inner ℝ x (A ζ) : ℂ)) ^ 2) *
          (Real.fourierChar (-inner ℝ x ζ) : ℂ) ∂ν_E := by
  let Ac : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := A.toContinuousLinearMap
  have hsmooth_φ : ContDiff ℝ ∞ (fun ξ ↦ fderiv ℝ (measFourier ν_E) ξ (Ac ξ)) :=
    ((contDiff_measFourier ν_E hmom).fderiv_right (by simp)).clm_apply Ac.contDiff
  have hdiff : DifferentiableAt ℝ (fun ξ ↦ fderiv ℝ (measFourier ν_E) ξ (A ξ)) ζ :=
    (hsmooth_φ.differentiable (by simp)) ζ
  have hd_left : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (measFourier ν_E) (ζ + t • A ζ) (A (ζ + t • A ζ)))
      (fderiv ℝ (fun ξ ↦ fderiv ℝ (measFourier ν_E) ξ (A ξ)) ζ (A ζ)) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ ζ + t • A ζ) (A ζ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (A ζ)).const_add ζ
    have hdiff' : HasFDerivAt (fun ξ ↦ fderiv ℝ (measFourier ν_E) ξ (A ξ))
        (fderiv ℝ (fun ξ ↦ fderiv ℝ (measFourier ν_E) ξ (A ξ)) ζ) (ζ + (0 : ℝ) • A ζ) := by
      simpa using hdiff.hasFDerivAt
    exact hdiff'.comp_hasDerivAt 0 hline
  let c₀ : EuclideanSpace ℝ ι → ℂ := fun x ↦ -(2 * Real.pi * Complex.I) * (inner ℝ x (A ζ) : ℂ)
  let c₁ : EuclideanSpace ℝ ι → ℂ := fun x ↦ -(2 * Real.pi * Complex.I) * (inner ℝ x (A (A ζ)) : ℂ)
  have hint_c : ∀ w : EuclideanSpace ℝ ι,
      Integrable (fun x : EuclideanSpace ℝ ι ↦ -(2 * Real.pi * Complex.I) * (inner ℝ x w : ℂ))
        ν_E ∧
      Integrable (fun x : EuclideanSpace ℝ ι ↦
        ‖-(2 * Real.pi * Complex.I) * (inner ℝ x w : ℂ)‖ * ‖x‖) ν_E := fun w ↦ by
    have hle : ∀ x : EuclideanSpace ℝ ι,
        ‖-(2 * Real.pi * Complex.I) * (inner ℝ x w : ℂ)‖ ≤ (2 * Real.pi * ‖w‖) * ‖x‖ := fun x ↦ by
      rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      calc 2 * Real.pi * |inner ℝ x w| ≤ 2 * Real.pi * (‖x‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x w) (by positivity)
        _ = 2 * Real.pi * ‖w‖ * ‖x‖ := by ring
    refine ⟨Integrable.mono' ((hmom 1).const_mul (2 * Real.pi * ‖w‖)) (by fun_prop)
        (ae_of_all _ fun x ↦ by simpa only [pow_one] using hle x),
      Integrable.mono' ((hmom 2).const_mul (2 * Real.pi * ‖w‖)) (by fun_prop)
        (ae_of_all _ fun x ↦ ?_)⟩
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖-(2 * Real.pi * Complex.I) * (inner ℝ x w : ℂ)‖ * ‖x‖
        ≤ (2 * Real.pi * ‖w‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (hle x) (norm_nonneg _)
      _ = 2 * Real.pi * ‖w‖ * ‖x‖ ^ 2 := by ring
  have hd_right := deriv_parametric_fourier ν_E c₀ c₁ ζ (A ζ) (by fun_prop) (by fun_prop)
    (hint_c (A ζ)).1 (hint_c (A (A ζ))).1 (hint_c (A ζ)).2 (hint_c (A (A ζ))).2
  have heq : (fun t : ℝ ↦ fderiv ℝ (measFourier ν_E) (ζ + t • A ζ) (A (ζ + t • A ζ))) =
      fun t : ℝ ↦ ∫ x : EuclideanSpace ℝ ι,
        (c₀ x + (t : ℂ) * c₁ x) * (Real.fourierChar (-inner ℝ x (ζ + t • A ζ)) : ℂ) ∂ν_E := by
    ext t
    rw [fderiv_measFourier_apply ν_E hmom]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [map_add, map_smul, inner_add_right, inner_smul_right]
    simp only [c₀, c₁]
    push_cast
    ring
  rw [heq] at hd_left
  have huniq := hd_left.unique hd_right
  rw [huniq]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [c₀, c₁]
  ring

private lemma hasFDerivAt_cos_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (x : E) :
    HasFDerivAt (fun y ↦ Real.cos (L y)) ((-Real.sin (L x)) • L) x := by
  have h : HasFDerivAt (fun y ↦ Real.cos (L y))
      ((ContinuousLinearMap.toSpanSingleton ℝ (-Real.sin (L x))).comp L) x :=
    (Real.hasDerivAt_cos (L x)).hasFDerivAt.comp x L.hasFDerivAt
  convert h using 1
  ext v
  simp [mul_comm]

private lemma hasFDerivAt_sin_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (x : E) :
    HasFDerivAt (fun y ↦ Real.sin (L y)) ((Real.cos (L x)) • L) x := by
  have h : HasFDerivAt (fun y ↦ Real.sin (L y))
      ((ContinuousLinearMap.toSpanSingleton ℝ (Real.cos (L x))).comp L) x :=
    (Real.hasDerivAt_sin (L x)).hasFDerivAt.comp x L.hasFDerivAt
  convert h using 1
  ext v
  simp [mul_comm]

private lemma hasFDerivAt_neg_sin_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (x : E) :
    HasFDerivAt (fun y ↦ -Real.sin (L y)) ((-Real.cos (L x)) • L) x := by
  have h : HasFDerivAt (fun y ↦ -Real.sin (L y)) (-(Real.cos (L x) • L)) x :=
    (hasFDerivAt_sin_comp L x).neg
  convert h using 1
  ext v
  simp

private lemma hasFDerivAt_neg_cos_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (x : E) :
    HasFDerivAt (fun y ↦ -Real.cos (L y)) ((Real.sin (L x)) • L) x := by
  have h : HasFDerivAt (fun y ↦ -Real.cos (L y)) (-((-Real.sin (L x)) • L)) x :=
    (hasFDerivAt_cos_comp L x).neg
  convert h using 1
  ext v
  simp

private lemma isAdmissibleObservable_cos_linear (L : (ι → ℝ) →L[ℝ] ℝ) :
    IsAdmissibleObservable (fun x ↦ Real.cos (L x)) := by
  rw [isAdmissibleObservable_iff_fderiv]
  have hsmooth : ContDiff ℝ ∞ (fun x ↦ Real.cos (L x)) := Real.contDiff_cos.comp L.contDiff
  have hd1 : fderiv ℝ (fun x ↦ Real.cos (L x)) = fun x ↦ (-Real.sin (L x)) • L :=
    funext fun x ↦ (hasFDerivAt_cos_comp L x).fderiv
  have hd2 : fderiv ℝ (fderiv ℝ (fun x ↦ Real.cos (L x))) =
      fun x ↦ ContinuousLinearMap.smulRight ((-Real.cos (L x)) • L) L := by
    ext x v w
    rw [hd1]
    have hsm := (hasFDerivAt_neg_sin_comp L x).smul_const L
    rw [hsm.fderiv]
  refine ⟨hsmooth, ⟨1, 0, zero_le_one, fun x ↦ by
      simpa [Real.norm_eq_abs] using (Real.abs_cos_le_one (L x)).trans (by norm_num)⟩,
    ⟨‖L‖, 0, norm_nonneg _, fun x ↦ ?_⟩,
    ⟨‖L‖ ^ 2, 0, by positivity, fun x ↦ ?_⟩⟩
  · rw [hd1, norm_smul, Real.norm_eq_abs, abs_neg]
    calc |Real.sin (L x)| * ‖L‖ ≤ 1 * ‖L‖ :=
          mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (norm_nonneg _)
      _ ≤ ‖L‖ * (1 + ‖x‖ ^ 0) := by simp; linarith [norm_nonneg L]
  · rw [hd2, ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs, abs_neg]
    calc |Real.cos (L x)| * ‖L‖ * ‖L‖
        ≤ 1 * ‖L‖ * ‖L‖ := by
          have h1 : |Real.cos (L x)| * ‖L‖ ≤ 1 * ‖L‖ :=
            mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ ‖L‖ ^ 2 * (1 + ‖x‖ ^ 0) := by simp; nlinarith [sq_nonneg ‖L‖]

private lemma isAdmissibleObservable_neg_sin_linear (L : (ι → ℝ) →L[ℝ] ℝ) :
    IsAdmissibleObservable (fun x ↦ -Real.sin (L x)) := by
  rw [isAdmissibleObservable_iff_fderiv]
  have hsmooth : ContDiff ℝ ∞ (fun x ↦ -Real.sin (L x)) := (Real.contDiff_sin.comp L.contDiff).neg
  have hd1 : fderiv ℝ (fun x ↦ -Real.sin (L x)) = fun x ↦ (-Real.cos (L x)) • L :=
    funext fun x ↦ (hasFDerivAt_neg_sin_comp L x).fderiv
  have hd2 : fderiv ℝ (fderiv ℝ (fun x ↦ -Real.sin (L x))) =
      fun x ↦ ContinuousLinearMap.smulRight ((Real.sin (L x)) • L) L := by
    ext x v w
    rw [hd1]
    have hsm := (hasFDerivAt_neg_cos_comp L x).smul_const L
    rw [hsm.fderiv]
  refine ⟨hsmooth, ⟨1, 0, zero_le_one, fun x ↦ by
      simpa [Real.norm_eq_abs, abs_neg] using (Real.abs_sin_le_one (L x)).trans (by norm_num)⟩,
    ⟨‖L‖, 0, norm_nonneg _, fun x ↦ ?_⟩,
    ⟨‖L‖ ^ 2, 0, by positivity, fun x ↦ ?_⟩⟩
  · rw [hd1, norm_smul, Real.norm_eq_abs, abs_neg]
    calc |Real.cos (L x)| * ‖L‖ ≤ 1 * ‖L‖ :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (norm_nonneg _)
      _ ≤ ‖L‖ * (1 + ‖x‖ ^ 0) := by simp; linarith [norm_nonneg L]
  · rw [hd2, ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs]
    calc |Real.sin (L x)| * ‖L‖ * ‖L‖
        ≤ 1 * ‖L‖ * ‖L‖ := by
          have h1 : |Real.sin (L x)| * ‖L‖ ≤ 1 * ‖L‖ :=
            mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ ‖L‖ ^ 2 * (1 + ‖x‖ ^ 0) := by simp; nlinarith [sq_nonneg ‖L‖]

private lemma fourierChar_neg_inner_eq (x : ι → ℝ) (ζ : EuclideanSpace ℝ ι) :
    (Real.fourierChar (-inner ℝ (WithLp.toLp 2 x) ζ) : ℂ) =
      (Real.cos (2 * Real.pi * ∑ i : ι, x i * ζ i) : ℂ) +
      (-Real.sin (2 * Real.pi * ∑ i : ι, x i * ζ i) : ℂ) * Complex.I := by
  rw [Real.fourierChar_apply]
  have hinner : inner ℝ (WithLp.toLp 2 x) ζ = ∑ i : ι, x i * ζ i := by
    simp [PiLp.inner_apply, mul_comm]
  rw [hinner, Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_neg, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- The Fourier transform of any generator-stationary probability measure satisfies the exact
Fourier-space stationary Fokker–Planck PDE pointwise everywhere. -/
theorem fourier_pde_measFourier [DecidableEq ι] (B : BoundaryLangevinDiffusion ι κ)
    [B.IsHypoelliptic] (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν]
    (hν : IsGeneratorStationaryMeasure B ν) (ζ : EuclideanSpace ℝ ι) :
    -(B.γ : ℂ) * (∑ k : κ,
        fderiv ℝ (fun ξ ↦ fderiv ℝ (measFourier (ν.map (@WithLp.toLp 2 (ι → ℝ)))) ξ
          (eucLinOf (hX k) ξ)) ζ (eucLinOf (hX k) ζ)) +
      ((4 * Real.pi ^ 2 * B.γTilde *
          ((B.TMinus : ℝ) * (ζ B.iMinus) ^ 2 + (B.TPlus : ℝ) * (ζ B.iPlus) ^ 2) : ℝ) : ℂ) *
        measFourier (ν.map (@WithLp.toLp 2 (ι → ℝ))) ζ +
      (2 : ℂ) * fderiv ℝ (measFourier (ν.map (@WithLp.toLp 2 (ι → ℝ)))) ζ (eucLinOf hA₀ ζ) +
      (B.γTilde : ℂ) *
        fderiv ℝ (measFourier (ν.map (@WithLp.toLp 2 (ι → ℝ)))) ζ (bdryProjOp B ζ) +
      (4 * Real.pi * Complex.I * (B.τExt 0 : ℂ) * (ζ B.iPlus : ℂ)) *
        measFourier (ν.map (@WithLp.toLp 2 (ι → ℝ))) ζ = 0 := by
  set ν_E := ν.map (@WithLp.toLp 2 (ι → ℝ))
  have hmom : ∀ n : ℕ, Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ n) ν_E :=
    fun n ↦ integrable_norm_pow_pushforward B hA₀ hX hν n
  let Lζ : (ι → ℝ) →L[ℝ] ℝ :=
    (2 * Real.pi) • ∑ i : ι, (ζ i) • ContinuousLinearMap.proj (R := ℝ) i
  have hLζ : ∀ x : ι → ℝ, Lζ x = 2 * Real.pi * ∑ i : ι, x i * ζ i := fun x ↦ by
    simp only [Lζ, smul_apply, FunLike.coe_sum,
      Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  let eC : (ι → ℝ) → ℝ := fun x ↦ Real.cos (Lζ x)
  let eS : (ι → ℝ) → ℝ := fun x ↦ -Real.sin (Lζ x)
  have hgenC : ∫ x, B.unscaledGeneratorAt 0 eC x ∂ν = 0 :=
    integral_unscaledGeneratorAt_eq_zero_of_stationary B hν (isAdmissibleObservable_cos_linear Lζ)
  have hgenS : ∫ x, B.unscaledGeneratorAt 0 eS x ∂ν = 0 :=
    integral_unscaledGeneratorAt_eq_zero_of_stationary B hν
      (isAdmissibleObservable_neg_sin_linear Lζ)
  have hintC : Integrable (B.unscaledGeneratorAt 0 eC) ν := by
    have h := (hν.2 (isAdmissibleObservable_cos_linear Lζ)).1
    have h' : Integrable (fun x ↦ B.scale⁻¹ * B.generatorAt 0 eC x) ν := h.const_mul B.scale⁻¹
    refine h'.congr (ae_of_all _ fun x ↦ ?_)
    simp [inv_mul_cancel_left₀ B.scale_pos.ne']
  have hintS : Integrable (B.unscaledGeneratorAt 0 eS) ν := by
    have h := (hν.2 (isAdmissibleObservable_neg_sin_linear Lζ)).1
    have h' : Integrable (fun x ↦ B.scale⁻¹ * B.generatorAt 0 eS x) ν := h.const_mul B.scale⁻¹
    refine h'.congr (ae_of_all _ fun x ↦ ?_)
    simp [inv_mul_cancel_left₀ B.scale_pos.ne']
  have hzero_C : ∫ x : ι → ℝ,
      ((-2 : ℂ) * ((B.unscaledGeneratorAt 0 eC x : ℂ) +
        (B.unscaledGeneratorAt 0 eS x : ℂ) * Complex.I)) ∂ν = 0 := by
    have hC : Integrable (fun x ↦ (B.unscaledGeneratorAt 0 eC x : ℂ)) ν :=
      Complex.ofRealCLM.integrable_comp hintC
    have hS : Integrable (fun x ↦ (B.unscaledGeneratorAt 0 eS x : ℂ)) ν :=
      Complex.ofRealCLM.integrable_comp hintS
    rw [integral_const_mul, integral_add hC (hS.mul_const Complex.I),
      integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, hgenC, hgenS]
    simp
  have hder_e : ∀ (M : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ),
      (vecFieldAct M eC x : ℂ) + (vecFieldAct M eS x : ℂ) * Complex.I =
        (-(2 * Real.pi * Complex.I) * (inner ℝ (WithLp.toLp 2 (M x)) ζ : ℂ)) *
          (Real.fourierChar (-inner ℝ (WithLp.toLp 2 x) ζ) : ℂ) := fun M x ↦ by
    have hM_C : vecFieldAct M eC x = -Real.sin (Lζ x) * Lζ (M x) := by
      have hd := hasFDerivAt_cos_comp Lζ x
      rw [vecFieldAct_eq_fderiv M hd.differentiableAt, hd.fderiv]
      simp [smul_eq_mul]
    have hM_S : vecFieldAct M eS x = -Real.cos (Lζ x) * Lζ (M x) := by
      have hd := hasFDerivAt_neg_sin_comp Lζ x
      rw [vecFieldAct_eq_fderiv M hd.differentiableAt, hd.fderiv]
      simp [smul_eq_mul]
    have hLM : Lζ (M x) = 2 * Real.pi * inner ℝ (WithLp.toLp 2 (M x)) ζ := by
      rw [hLζ]; congr 1; simp [PiLp.inner_apply, mul_comm]
    rw [hM_C, hM_S, hLM, fourierChar_neg_inner_eq, ← hLζ x]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    linear_combination -(2 * (Real.pi : ℂ) * (inner ℝ (WithLp.toLp 2 (M x)) ζ : ℂ) *
      (Real.sin (Lζ x) : ℂ)) * Complex.I_sq
  have hder2_lin : ∀ {A : (ι → ℝ) → (ι → ℝ)} (hA : IsLinearMap ℝ A) (x : ι → ℝ),
      (vecFieldAct A (vecFieldAct A eC) x : ℂ) +
        (vecFieldAct A (vecFieldAct A eS) x : ℂ) * Complex.I =
        ((-(2 * Real.pi * Complex.I) * (inner ℝ (WithLp.toLp 2 (A (A x))) ζ : ℂ)) +
          (-(2 * Real.pi * Complex.I) * (inner ℝ (WithLp.toLp 2 (A x)) ζ : ℂ)) ^ 2) *
          (Real.fourierChar (-inner ℝ (WithLp.toLp 2 x) ζ) : ℂ) := fun {A} hA x ↦ by
    let Ac : (ι → ℝ) →L[ℝ] (ι → ℝ) := hA.mk' A |>.toContinuousLinearMap
    have hA_eq : ∀ y, Ac y = A y := fun _ ↦ rfl
    have hA_C : vecFieldAct A eC = fun y ↦ -Real.sin (Lζ y) * Lζ (Ac y) := by
      ext y
      have hd := hasFDerivAt_cos_comp Lζ y
      rw [vecFieldAct_eq_fderiv A hd.differentiableAt, hd.fderiv]
      simp [hA_eq, smul_eq_mul]
    have hA_S : vecFieldAct A eS = fun y ↦ -Real.cos (Lζ y) * Lζ (Ac y) := by
      ext y
      have hd := hasFDerivAt_neg_sin_comp Lζ y
      rw [vecFieldAct_eq_fderiv A hd.differentiableAt, hd.fderiv]
      simp [hA_eq, smul_eq_mul]
    have hAA_C : vecFieldAct A (vecFieldAct A eC) x =
        -Real.cos (Lζ x) * Lζ (A x) * Lζ (A x) - Real.sin (Lζ x) * Lζ (A (A x)) := by
      rw [hA_C]
      have hd1 := hasFDerivAt_neg_sin_comp Lζ x
      have hd2 : HasFDerivAt (fun y ↦ Lζ (Ac y)) (Lζ.comp Ac) x :=
        Lζ.hasFDerivAt.comp x Ac.hasFDerivAt
      have hmul : HasFDerivAt (fun y ↦ -Real.sin (Lζ y) * Lζ (Ac y)) _ x := hd1.mul hd2
      rw [vecFieldAct_eq_fderiv A hmul.differentiableAt, hmul.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, hA_eq]
      ring
    have hAA_S : vecFieldAct A (vecFieldAct A eS) x =
        Real.sin (Lζ x) * Lζ (A x) * Lζ (A x) - Real.cos (Lζ x) * Lζ (A (A x)) := by
      rw [hA_S]
      have hd1 := hasFDerivAt_neg_cos_comp Lζ x
      have hd2 : HasFDerivAt (fun y ↦ Lζ (Ac y)) (Lζ.comp Ac) x :=
        Lζ.hasFDerivAt.comp x Ac.hasFDerivAt
      have hmul : HasFDerivAt (fun y ↦ -Real.cos (Lζ y) * Lζ (Ac y)) _ x := hd1.mul hd2
      rw [vecFieldAct_eq_fderiv A hmul.differentiableAt, hmul.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, hA_eq]
      ring
    have hLA1 : Lζ (A x) = 2 * Real.pi * inner ℝ (WithLp.toLp 2 (A x)) ζ := by
      rw [hLζ]; congr 1; simp [PiLp.inner_apply, mul_comm]
    have hLA2 : Lζ (A (A x)) = 2 * Real.pi * inner ℝ (WithLp.toLp 2 (A (A x))) ζ := by
      rw [hLζ]; congr 1; simp [PiLp.inner_apply, mul_comm]
    rw [hAA_C, hAA_S, hLA1, hLA2, fourierChar_neg_inner_eq, ← hLζ x]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    linear_combination
      -(2 * (Real.pi : ℂ) * (inner ℝ (WithLp.toLp 2 (A (A x))) ζ : ℂ) * (Real.sin (Lζ x) : ℂ) +
        4 * (Real.pi : ℂ) ^ 2 * (inner ℝ (WithLp.toLp 2 (A x)) ζ : ℂ) ^ 2 *
          ((Real.cos (Lζ x) : ℂ) - (Real.sin (Lζ x) : ℂ) * Complex.I)) * Complex.I_sq
  have hder2_coord : ∀ (i : ι) (x : ι → ℝ),
      (coordPartial i (coordPartial i eC) x : ℂ) +
        (coordPartial i (coordPartial i eS) x : ℂ) * Complex.I =
        -(((4 * Real.pi ^ 2 * (ζ i) ^ 2 : ℝ) : ℂ)) *
          (Real.fourierChar (-inner ℝ (WithLp.toLp 2 x) ζ) : ℂ) := fun i x ↦ by
    have hLsingle : Lζ (Pi.single i (1 : ℝ)) = 2 * Real.pi * ζ i := by
      rw [hLζ]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h1C : coordPartial i eC = fun y ↦ -Real.sin (Lζ y) * (2 * Real.pi * ζ i) := by
      ext y
      have hd := hasFDerivAt_cos_comp Lζ y
      rw [coordPartial_apply, hd.differentiableAt.lineDeriv_eq_fderiv, hd.fderiv]
      simp [hLsingle, smul_eq_mul]
    have h1S : coordPartial i eS = fun y ↦ -Real.cos (Lζ y) * (2 * Real.pi * ζ i) := by
      ext y
      have hd := hasFDerivAt_neg_sin_comp Lζ y
      rw [coordPartial_apply, hd.differentiableAt.lineDeriv_eq_fderiv, hd.fderiv]
      simp [hLsingle, smul_eq_mul]
    have h2C : coordPartial i (coordPartial i eC) x =
        -Real.cos (Lζ x) * (2 * Real.pi * ζ i) ^ 2 := by
      rw [h1C]
      have hd := (hasFDerivAt_neg_sin_comp Lζ x).mul_const (2 * Real.pi * ζ i)
      rw [coordPartial_apply, hd.differentiableAt.lineDeriv_eq_fderiv, hd.fderiv]
      simp [hLsingle]; ring
    have h2S : coordPartial i (coordPartial i eS) x =
        Real.sin (Lζ x) * (2 * Real.pi * ζ i) ^ 2 := by
      rw [h1S]
      have hd := (hasFDerivAt_neg_cos_comp Lζ x).mul_const (2 * Real.pi * ζ i)
      rw [coordPartial_apply, hd.differentiableAt.lineDeriv_eq_fderiv, hd.fderiv]
      simp [hLsingle]; ring
    rw [h2C, h2S, fourierChar_neg_inner_eq, ← hLζ x]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  have hpt : ∀ x : ι → ℝ,
      ((-2 : ℂ) * ((B.unscaledGeneratorAt 0 eC x : ℂ) +
        (B.unscaledGeneratorAt 0 eS x : ℂ) * Complex.I)) =
      let xe : EuclideanSpace ℝ ι := WithLp.toLp 2 x
      (-(B.γ : ℂ) * (∑ k : κ,
          ((-(2 * Real.pi * Complex.I) * (inner ℝ xe (eucLinOf (hX k) (eucLinOf (hX k) ζ)) : ℂ)) +
            (-(2 * Real.pi * Complex.I) * (inner ℝ xe (eucLinOf (hX k) ζ) : ℂ)) ^ 2)) +
        ((4 * Real.pi ^ 2 * B.γTilde *
            ((B.TMinus : ℝ) * (ζ B.iMinus) ^ 2 + (B.TPlus : ℝ) * (ζ B.iPlus) ^ 2) : ℝ) : ℂ) +
        (2 : ℂ) * (-(2 * Real.pi * Complex.I) * (inner ℝ xe (eucLinOf hA₀ ζ) : ℂ)) +
        (B.γTilde : ℂ) * (-(2 * Real.pi * Complex.I) * (inner ℝ xe (bdryProjOp B ζ) : ℂ)) +
        (4 * Real.pi * Complex.I * (B.τExt 0 : ℂ) * (ζ B.iPlus : ℂ))) *
        (Real.fourierChar (-inner ℝ xe ζ) : ℂ) := fun x ↦ by
    dsimp only
    set xe : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hA0_sk : inner ℝ (WithLp.toLp 2 (B.A₀ x)) ζ = -inner ℝ xe (eucLinOf hA₀ ζ) := by
      have hsk := eucLinOf_skew hA₀ B.sum_mul_A₀_eq_zero
      have h1 : inner ℝ (eucLinOf hA₀ xe) ζ = inner ℝ xe (LinearMap.adjoint (eucLinOf hA₀) ζ) :=
        (LinearMap.adjoint_inner_right (eucLinOf hA₀) xe ζ).symm
      rw [hsk, LinearMap.neg_apply, inner_neg_right] at h1
      exact h1
    have hX_sk1 : ∀ k : κ, inner ℝ (WithLp.toLp 2 (B.X k x)) ζ =
        -inner ℝ xe (eucLinOf (hX k) ζ) := fun k ↦ by
      have hsk := eucLinOf_skew (hX k) (B.sum_mul_X_eq_zero k)
      have h1 : inner ℝ (eucLinOf (hX k) xe) ζ =
          inner ℝ xe (LinearMap.adjoint (eucLinOf (hX k)) ζ) :=
        (LinearMap.adjoint_inner_right (eucLinOf (hX k)) xe ζ).symm
      rw [hsk, LinearMap.neg_apply, inner_neg_right] at h1
      exact h1
    have hX_sk2 : ∀ k : κ, inner ℝ (WithLp.toLp 2 (B.X k (B.X k x))) ζ =
        inner ℝ xe (eucLinOf (hX k) (eucLinOf (hX k) ζ)) := fun k ↦ by
      have hsk := eucLinOf_skew (hX k) (B.sum_mul_X_eq_zero k)
      have h1 : inner ℝ (eucLinOf (hX k) (eucLinOf (hX k) xe)) ζ =
          -inner ℝ (eucLinOf (hX k) xe) (eucLinOf (hX k) ζ) := by
        rw [← LinearMap.adjoint_inner_right (eucLinOf (hX k)), hsk, LinearMap.neg_apply,
          inner_neg_right]
      have h2 : inner ℝ (eucLinOf (hX k) xe) (eucLinOf (hX k) ζ) =
          -inner ℝ xe (eucLinOf (hX k) (eucLinOf (hX k) ζ)) := by
        rw [← LinearMap.adjoint_inner_right (eucLinOf (hX k)), hsk, LinearMap.neg_apply,
          inner_neg_right]
      rw [show WithLp.toLp 2 (B.X k (B.X k x)) = eucLinOf (hX k) (eucLinOf (hX k) xe) from rfl,
        h1, h2, neg_neg]
    have hdrift_inner : inner ℝ (WithLp.toLp 2 (B.driftAt 0 x)) ζ =
        -inner ℝ xe (eucLinOf hA₀ ζ) + B.τExt 0 * ζ B.iPlus := by
      have h1 : WithLp.toLp 2 (B.driftAt 0 x) =
          WithLp.toLp 2 (B.A₀ x) + (B.τExt 0) • EuclideanSpace.single B.iPlus (1 : ℝ) := by
        ext j; simp [EuclideanSpace.single, Pi.single_apply]
      rw [h1, inner_add_left, inner_smul_left, hA0_sk]
      simp [PiLp.inner_apply]
    have hbdry_inner : inner ℝ xe (bdryProjOp B ζ) =
        x B.iMinus * ζ B.iMinus + x B.iPlus * ζ B.iPlus := by
      simp [bdryProjOp_apply, inner_add_right, inner_smul_right, PiLp.inner_apply, xe, mul_comm]
    have hcoord_der : ∀ i : ι, (coordPartial i eC x : ℂ) + (coordPartial i eS x : ℂ) * Complex.I =
        (-(2 * Real.pi * Complex.I) * (ζ i : ℂ)) * (Real.fourierChar (-inner ℝ xe ζ) : ℂ) :=
      fun i ↦ by
        have h := hder_e (fun _ ↦ Pi.single i (1 : ℝ)) x
        have hC : coordPartial i eC x = vecFieldAct (fun _ ↦ Pi.single i (1 : ℝ)) eC x := by
          rw [coordPartial_apply, vecFieldAct_apply]
        have hS : coordPartial i eS x = vecFieldAct (fun _ ↦ Pi.single i (1 : ℝ)) eS x := by
          rw [coordPartial_apply, vecFieldAct_apply]
        have hs : inner ℝ (WithLp.toLp 2 (Pi.single i (1 : ℝ) : ι → ℝ)) ζ = ζ i := by
          simp [PiLp.inner_apply]
        rw [hC, hS, h, hs]
    have hcomb_X : (∑ k : κ, (vecFieldAct (B.X k) (vecFieldAct (B.X k) eC) x : ℂ)) +
        (∑ k : κ, (vecFieldAct (B.X k) (vecFieldAct (B.X k) eS) x : ℂ)) * Complex.I =
        (∑ k : κ,
          ((-(2 * Real.pi * Complex.I) * (inner ℝ xe (eucLinOf (hX k) (eucLinOf (hX k) ζ)) : ℂ)) +
            (-(2 * Real.pi * Complex.I) * (inner ℝ xe (eucLinOf (hX k) ζ) : ℂ)) ^ 2)) *
          (Real.fourierChar (-inner ℝ xe ζ) : ℂ) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hder2_lin (hX k) x, hX_sk1 k, hX_sk2 k]
      push_cast
      ring
    have hgen_comb : (B.unscaledGeneratorAt 0 eC x : ℂ) +
        (B.unscaledGeneratorAt 0 eS x : ℂ) * Complex.I =
        ((vecFieldAct (B.driftAt 0) eC x : ℂ) + (vecFieldAct (B.driftAt 0) eS x : ℂ) * Complex.I) +
        ((B.γ / 2 : ℝ) : ℂ) *
          ((∑ k : κ, (vecFieldAct (B.X k) (vecFieldAct (B.X k) eC) x : ℂ)) +
            (∑ k : κ, (vecFieldAct (B.X k) (vecFieldAct (B.X k) eS) x : ℂ)) * Complex.I) +
        ((B.γTilde / 2 : ℝ) : ℂ) *
          (((B.TMinus : ℝ) : ℂ) *
              ((coordPartial B.iMinus (coordPartial B.iMinus eC) x : ℂ) +
                (coordPartial B.iMinus (coordPartial B.iMinus eS) x : ℂ) * Complex.I) -
            (x B.iMinus : ℂ) *
              ((coordPartial B.iMinus eC x : ℂ) + (coordPartial B.iMinus eS x : ℂ) * Complex.I) +
            ((B.TPlus : ℝ) : ℂ) *
              ((coordPartial B.iPlus (coordPartial B.iPlus eC) x : ℂ) +
                (coordPartial B.iPlus (coordPartial B.iPlus eS) x : ℂ) * Complex.I) -
            (x B.iPlus : ℂ) *
              ((coordPartial B.iPlus eC x : ℂ) + (coordPartial B.iPlus eS x : ℂ) * Complex.I)) := by
      simp only [B.unscaledGeneratorAt_apply, coordOrnsteinUhlenbeck_apply]
      push_cast
      ring
    rw [hgen_comb, hder_e (B.driftAt 0) x, hdrift_inner, hcomb_X, hder2_coord B.iMinus x,
      hder2_coord B.iPlus x, hcoord_der B.iMinus, hcoord_der B.iPlus, hbdry_inner]
    push_cast
    ring
  have hcont_char : Continuous (fun xe : EuclideanSpace ℝ ι ↦
      (Real.fourierChar (-inner ℝ xe ζ) : ℂ)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg)
  have hzero_E : ∫ xe : EuclideanSpace ℝ ι,
      (-(B.γ : ℂ) * (∑ k : κ,
          ((-(2 * Real.pi * Complex.I) * (inner ℝ xe (eucLinOf (hX k) (eucLinOf (hX k) ζ)) : ℂ)) +
            (-(2 * Real.pi * Complex.I) * (inner ℝ xe (eucLinOf (hX k) ζ) : ℂ)) ^ 2)) +
        ((4 * Real.pi ^ 2 * B.γTilde *
            ((B.TMinus : ℝ) * (ζ B.iMinus) ^ 2 + (B.TPlus : ℝ) * (ζ B.iPlus) ^ 2) : ℝ) : ℂ) +
        (2 : ℂ) * (-(2 * Real.pi * Complex.I) * (inner ℝ xe (eucLinOf hA₀ ζ) : ℂ)) +
        (B.γTilde : ℂ) * (-(2 * Real.pi * Complex.I) * (inner ℝ xe (bdryProjOp B ζ) : ℂ)) +
        (4 * Real.pi * Complex.I * (B.τExt 0 : ℂ) * (ζ B.iPlus : ℂ))) *
        (Real.fourierChar (-inner ℝ xe ζ) : ℂ) ∂ν_E = 0 := by
    have hm : Measurable (@WithLp.toLp 2 (ι → ℝ)) :=
      (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable
    have hcont_int : Continuous (fun xe : EuclideanSpace ℝ ι ↦
        (-(B.γ : ℂ) * (∑ k : κ,
            ((-(2 * Real.pi * Complex.I) *
                (inner ℝ xe (eucLinOf (hX k) (eucLinOf (hX k) ζ)) : ℂ)) +
              (-(2 * Real.pi * Complex.I) * (inner ℝ xe (eucLinOf (hX k) ζ) : ℂ)) ^ 2)) +
          ((4 * Real.pi ^ 2 * B.γTilde *
              ((B.TMinus : ℝ) * (ζ B.iMinus) ^ 2 + (B.TPlus : ℝ) * (ζ B.iPlus) ^ 2) : ℝ) : ℂ) +
          (2 : ℂ) * (-(2 * Real.pi * Complex.I) * (inner ℝ xe (eucLinOf hA₀ ζ) : ℂ)) +
          (B.γTilde : ℂ) * (-(2 * Real.pi * Complex.I) * (inner ℝ xe (bdryProjOp B ζ) : ℂ)) +
          (4 * Real.pi * Complex.I * (B.τExt 0 : ℂ) * (ζ B.iPlus : ℂ))) *
          (Real.fourierChar (-inner ℝ xe ζ) : ℂ)) :=
      (by fun_prop : Continuous _).mul hcont_char
    rw [integral_map hm.aemeasurable hcont_int.aestronglyMeasurable]
    simpa only [← hpt] using hzero_C
  have hint_const : Integrable (fun xe : EuclideanSpace ℝ ι ↦
      (Real.fourierChar (-inner ℝ xe ζ) : ℂ)) ν_E :=
    Integrable.mono' (hmom 0) hcont_char.aestronglyMeasurable (ae_of_all _ fun xe ↦ by simp)
  have hint_lin : ∀ w : EuclideanSpace ℝ ι, Integrable (fun xe : EuclideanSpace ℝ ι ↦
      (-(2 * Real.pi * Complex.I) * (inner ℝ xe w : ℂ)) *
        (Real.fourierChar (-inner ℝ xe ζ) : ℂ)) ν_E := fun w ↦ by
    refine Integrable.mono' ((hmom 1).const_mul (2 * Real.pi * ‖w‖))
      ((by fun_prop : Continuous _).mul hcont_char).aestronglyMeasurable
      (ae_of_all _ fun xe ↦ ?_)
    rw [norm_mul, Circle.norm_coe, mul_one, norm_mul, norm_neg, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, pow_one]
    calc 2 * Real.pi * |inner ℝ xe w| ≤ 2 * Real.pi * (‖xe‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm xe w) (by positivity)
      _ = 2 * Real.pi * ‖w‖ * ‖xe‖ := by ring
  have hint_sq : ∀ w : EuclideanSpace ℝ ι, Integrable (fun xe : EuclideanSpace ℝ ι ↦
      (-(2 * Real.pi * Complex.I) * (inner ℝ xe w : ℂ)) ^ 2 *
        (Real.fourierChar (-inner ℝ xe ζ) : ℂ)) ν_E := fun w ↦ by
    refine Integrable.mono' ((hmom 2).const_mul ((2 * Real.pi * ‖w‖) ^ 2))
      ((by fun_prop : Continuous _).mul hcont_char).aestronglyMeasurable
      (ae_of_all _ fun xe ↦ ?_)
    rw [norm_mul, Circle.norm_coe, mul_one, norm_pow, norm_mul, norm_neg, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs]
    have h1 : 2 * Real.pi * |inner ℝ xe w| ≤ 2 * Real.pi * ‖w‖ * ‖xe‖ := by
      calc 2 * Real.pi * |inner ℝ xe w| ≤ 2 * Real.pi * (‖xe‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm xe w) (by positivity)
        _ = 2 * Real.pi * ‖w‖ * ‖xe‖ := by ring
    calc (2 * Real.pi * |inner ℝ xe w|) ^ 2 ≤ (2 * Real.pi * ‖w‖ * ‖xe‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = (2 * Real.pi * ‖w‖) ^ 2 * ‖xe‖ ^ 2 := mul_pow _ _ _
  have hint_k : ∀ k : κ, Integrable (fun xe : EuclideanSpace ℝ ι ↦
      ((-(2 * Real.pi * Complex.I) * (inner ℝ xe (eucLinOf (hX k) (eucLinOf (hX k) ζ)) : ℂ)) +
        (-(2 * Real.pi * Complex.I) * (inner ℝ xe (eucLinOf (hX k) ζ) : ℂ)) ^ 2) *
        (Real.fourierChar (-inner ℝ xe ζ) : ℂ)) ν_E := fun k ↦ by
    have h := (hint_lin (eucLinOf (hX k) (eucLinOf (hX k) ζ))).add (hint_sq (eucLinOf (hX k) ζ))
    refine h.congr (ae_of_all _ fun xe ↦ ?_)
    dsimp only [Pi.add_apply]
    ring
  simp_rw [fderiv_linVecField_measFourier_apply ν_E hmom, fderiv_measFourier_apply ν_E hmom,
    measFourier_apply]
  rw [← hzero_E]
  rw [← integral_finsetSum Finset.univ (fun k _ ↦ hint_k k), ← integral_const_mul,
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  let f1 : EuclideanSpace ℝ ι → ℂ := fun xe ↦ -(B.γ : ℂ) * ∑ k : κ,
    ((-(2 * Real.pi * Complex.I) * (inner ℝ xe (eucLinOf (hX k) (eucLinOf (hX k) ζ)) : ℂ)) +
      (-(2 * Real.pi * Complex.I) * (inner ℝ xe (eucLinOf (hX k) ζ) : ℂ)) ^ 2) *
      (Real.fourierChar (-inner ℝ xe ζ) : ℂ)
  let f2 : EuclideanSpace ℝ ι → ℂ := fun xe ↦
    ((4 * Real.pi ^ 2 * B.γTilde *
      ((B.TMinus : ℝ) * (ζ B.iMinus) ^ 2 + (B.TPlus : ℝ) * (ζ B.iPlus) ^ 2) : ℝ) : ℂ) *
      (Real.fourierChar (-inner ℝ xe ζ) : ℂ)
  let f3 : EuclideanSpace ℝ ι → ℂ := fun xe ↦
    (2 : ℂ) * ((-(2 * Real.pi * Complex.I) * (inner ℝ xe (eucLinOf hA₀ ζ) : ℂ)) *
      (Real.fourierChar (-inner ℝ xe ζ) : ℂ))
  let f4 : EuclideanSpace ℝ ι → ℂ := fun xe ↦
    (B.γTilde : ℂ) * ((-(2 * Real.pi * Complex.I) * (inner ℝ xe (bdryProjOp B ζ) : ℂ)) *
      (Real.fourierChar (-inner ℝ xe ζ) : ℂ))
  let f5 : EuclideanSpace ℝ ι → ℂ := fun xe ↦
    (4 * Real.pi * Complex.I * (B.τExt 0 : ℂ) * (ζ B.iPlus : ℂ)) *
      (Real.fourierChar (-inner ℝ xe ζ) : ℂ)
  have h1 : Integrable f1 ν_E :=
    (integrable_finsetSum Finset.univ (fun k _ ↦ hint_k k)).const_mul (-(B.γ : ℂ))
  have h2 : Integrable f2 ν_E := hint_const.const_mul _
  have h3 : Integrable f3 ν_E := (hint_lin (eucLinOf hA₀ ζ)).const_mul (2 : ℂ)
  have h4 : Integrable f4 ν_E := (hint_lin (bdryProjOp B ζ)).const_mul (B.γTilde : ℂ)
  have h5 : Integrable f5 ν_E := hint_const.const_mul _
  have h12 : Integrable (fun xe ↦ f1 xe + f2 xe) ν_E := h1.add h2
  have h123 : Integrable (fun xe ↦ f1 xe + f2 xe + f3 xe) ν_E := h12.add h3
  have h1234 : Integrable (fun xe ↦ f1 xe + f2 xe + f3 xe + f4 xe) ν_E := h123.add h4
  change (∫ xe, f1 xe ∂ν_E) + (∫ xe, f2 xe ∂ν_E) + (∫ xe, f3 xe ∂ν_E) +
      (∫ xe, f4 xe ∂ν_E) + (∫ xe, f5 xe ∂ν_E) = _
  rw [← integral_add h1 h2, ← integral_add h12 h3,
    ← integral_add h123 h4, ← integral_add h1234 h5]
  refine integral_congr_ae (ae_of_all _ fun xe ↦ ?_)
  dsimp only [f1, f2, f3, f4, f5]
  rw [← Finset.sum_mul]
  ring

end FourierPDE

end ProbabilityTheory
