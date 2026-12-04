/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.Homogenization.DivergenceFormHelmholtz
public import PaperLib.Analysis.Sobolev.ComplexW12.Basic
public import TauCeti.Analysis.Sobolev.W1p.Restriction

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Variational Forms for Complex Divergence-Form Helmholtz Problems

Paper-independent, universe-polymorphic, standard-axiom continuous variational forms for
divergence-form complex Helmholtz equations with Dirichlet-to-Neumann (DtN) boundary operators
on `TauCeti.W12Complex volume Ω`:

1. **Complex $H^1(\Omega)$ and broken-domain restriction**: `restrictW12ComplexL` and
   `brokenRestrictL`.
2. **Trace space $H^{1/2}(\partial\Omega)$ and dual $H^{-1/2}(\partial\Omega)$**:
   `ComplexTraceSpace`, `ComplexDualTraceSpace`, `complexTraceL`, `complexTraceLift`.
3. **Dirichlet-to-Neumann (DtN) boundary operators**: `IsNonpositiveSelfAdjointDtN` and
   `dtnBoundaryForm`.
4. **Helmholtz volume and DtN sesquilinear forms**: integrability, continuity bounds,
   sesquilinearity, `helmholtzVolumeFormCLM`, and `helmholtzDtNFormCLM`.
-/

public section

namespace EllipticHomogenization

noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix NNReal Topology

/-! ### 1. Complex $H^1(\Omega)$ and Broken-Domain Restriction -/

section Restriction

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

/-- Contractive `ℂ`-linear restriction `W^{1,2}(V; ℂ) →L[ℂ] W^{1,2}(U; ℂ)` for `U ≤ V`. -/
def restrictW12ComplexL {U V : Opens ℝᵈ} (hUV : U ≤ V) :
    TauCeti.W12Complex volume V →L[ℂ] TauCeti.W12Complex volume U :=
  (TauCeti.W1p.restrictL (mu := volume) (p := 2) hUV).complexifyL2

/-- Definitional unfolding of `restrictW12ComplexL`. -/
theorem restrictW12ComplexL_def {U V : Opens ℝᵈ} (hUV : U ≤ V) :
    restrictW12ComplexL hUV =
      (TauCeti.W1p.restrictL (mu := volume) (p := 2) hUV).complexifyL2 := by
  unfold restrictW12ComplexL; rfl

/-- Pointwise component formula for `restrictW12ComplexL`. -/
theorem restrictW12ComplexL_apply {U V : Opens ℝᵈ} (hUV : U ≤ V)
    (u : TauCeti.W12Complex volume V) :
    restrictW12ComplexL hUV u =
      TauCeti.W12Complex.mk (TauCeti.W1p.restrictL hUV u.re) (TauCeti.W1p.restrictL hUV u.im) := by
  rw [restrictW12ComplexL_def]
  apply TauCeti.W12Complex.ext
  · rw [TauCeti.W12Complex.re_mk, TauCeti.W12Complex.re_def,
      ContinuousLinearMap.ofLp_complexifyL2_apply]
    simp [TauCeti.W12Complex.re_def]
  · rw [TauCeti.W12Complex.im_mk, TauCeti.W12Complex.im_def,
      ContinuousLinearMap.ofLp_complexifyL2_apply]
    simp [TauCeti.W12Complex.im_def]

@[simp]
theorem re_restrictW12ComplexL {U V : Opens ℝᵈ} (hUV : U ≤ V)
    (u : TauCeti.W12Complex volume V) :
    (restrictW12ComplexL hUV u).re = TauCeti.W1p.restrictL hUV u.re := by
  rw [restrictW12ComplexL_apply, TauCeti.W12Complex.re_mk]

@[simp]
theorem im_restrictW12ComplexL {U V : Opens ℝᵈ} (hUV : U ≤ V)
    (u : TauCeti.W12Complex volume V) :
    (restrictW12ComplexL hUV u).im = TauCeti.W1p.restrictL hUV u.im := by
  rw [restrictW12ComplexL_apply, TauCeti.W12Complex.im_mk]

@[simp]
theorem restrictW12ComplexL_self {U : Opens ℝᵈ} (u : TauCeti.W12Complex volume U) :
    restrictW12ComplexL (le_rfl : U ≤ U) u = u := by
  apply TauCeti.W12Complex.ext <;> simp

@[simp]
theorem restrictW12ComplexL_comp {U V W : Opens ℝᵈ} (hUV : U ≤ V) (hVW : V ≤ W)
    (u : TauCeti.W12Complex volume W) :
    restrictW12ComplexL hUV (restrictW12ComplexL hVW u) =
      restrictW12ComplexL (hUV.trans hVW) u := by
  apply TauCeti.W12Complex.ext <;> simp

/-- Operator norm bound `‖restrictW12ComplexL hUV‖ ≤ 1`. -/
theorem opNorm_restrictW12ComplexL_le {U V : Opens ℝᵈ} (hUV : U ≤ V) :
    ‖restrictW12ComplexL hUV‖ ≤ 1 := by
  rw [restrictW12ComplexL_def, ContinuousLinearMap.norm_complexifyL2]
  exact TauCeti.W1p.norm_restrictL_le_one hUV

/-- Contraction bound `‖restrictW12ComplexL hUV u‖ ≤ ‖u‖`. -/
theorem norm_restrictW12ComplexL_apply_le {U V : Opens ℝᵈ} (hUV : U ≤ V)
    (u : TauCeti.W12Complex volume V) : ‖restrictW12ComplexL hUV u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using
    (restrictW12ComplexL hUV).le_of_opNorm_le (opNorm_restrictW12ComplexL_le hUV) u

/-- Restriction preserves the `L²` value representative almost everywhere on `U`. -/
theorem value_restrictW12ComplexL_ae {U V : Opens ℝᵈ} (hUV : U ≤ V)
    (u : TauCeti.W12Complex volume V) :
    TauCeti.W12Complex.value (restrictW12ComplexL hUV u) =ᵐ[volume.restrict (U : Set ℝᵈ)]
      TauCeti.W12Complex.value u := by
  have hmono : ae (volume.restrict (U : Set ℝᵈ)) ≤ ae (volume.restrict (V : Set ℝᵈ)) :=
    ae_mono (Measure.restrict_mono_set volume hUV)
  filter_upwards [TauCeti.W12Complex.value_apply_ae (restrictW12ComplexL hUV u),
    (TauCeti.W12Complex.value_apply_ae u).filter_mono hmono,
    TauCeti.W1p.value_restrictL_ae hUV u.re, TauCeti.W1p.value_restrictL_ae hUV u.im]
    with x h1 h2 hre him
  rw [h1, re_restrictW12ComplexL, im_restrictW12ComplexL, hre, him, ← h2]

/-- Restriction preserves the real weak-gradient representative almost everywhere on `U`. -/
theorem gradRe_restrictW12ComplexL_ae {U V : Opens ℝᵈ} (hUV : U ≤ V)
    (u : TauCeti.W12Complex volume V) :
    TauCeti.W12Complex.gradRe (restrictW12ComplexL hUV u) =ᵐ[volume.restrict (U : Set ℝᵈ)]
      TauCeti.W12Complex.gradRe u := by
  rw [TauCeti.W12Complex.gradRe_def, TauCeti.W12Complex.gradRe_def, re_restrictW12ComplexL]
  exact TauCeti.W1p.gradient_restrictL_ae hUV u.re

/-- Restriction preserves the imaginary weak-gradient representative almost everywhere on `U`. -/
theorem gradIm_restrictW12ComplexL_ae {U V : Opens ℝᵈ} (hUV : U ≤ V)
    (u : TauCeti.W12Complex volume V) :
    TauCeti.W12Complex.gradIm (restrictW12ComplexL hUV u) =ᵐ[volume.restrict (U : Set ℝᵈ)]
      TauCeti.W12Complex.gradIm u := by
  rw [TauCeti.W12Complex.gradIm_def, TauCeti.W12Complex.gradIm_def, im_restrictW12ComplexL]
  exact TauCeti.W1p.gradient_restrictL_ae hUV u.im

/-- Broken-domain restriction `W^{1,2}(Ω; ℂ) →L[ℂ] BrokenW12Complex Ω_out Ω_in`. -/
def brokenRestrictL {Ω Ω_out Ω_in : Opens ℝᵈ} (hOut : Ω_out ≤ Ω) (hIn : Ω_in ≤ Ω) :
    TauCeti.W12Complex volume Ω →L[ℂ] BrokenW12Complex Ω_out Ω_in :=
  (ContinuousLinearEquiv.toContinuousLinearMap
    (WithLp.prodContinuousLinearEquiv 2 ℂ (TauCeti.W12Complex volume Ω_out)
      (TauCeti.W12Complex volume Ω_in)).symm).comp
    ((restrictW12ComplexL hOut).prod (restrictW12ComplexL hIn))

/-- Definitional unfolding of `brokenRestrictL`. -/
theorem brokenRestrictL_def {Ω Ω_out Ω_in : Opens ℝᵈ} (hOut : Ω_out ≤ Ω) (hIn : Ω_in ≤ Ω) :
    brokenRestrictL hOut hIn =
      (ContinuousLinearEquiv.toContinuousLinearMap
        (WithLp.prodContinuousLinearEquiv 2 ℂ (TauCeti.W12Complex volume Ω_out)
          (TauCeti.W12Complex volume Ω_in)).symm).comp
        ((restrictW12ComplexL hOut).prod (restrictW12ComplexL hIn)) := by
  unfold brokenRestrictL; rfl

@[simp]
theorem brokenRestrictL_apply {Ω Ω_out Ω_in : Opens ℝᵈ} (hOut : Ω_out ≤ Ω) (hIn : Ω_in ≤ Ω)
    (u : TauCeti.W12Complex volume Ω) :
    brokenRestrictL hOut hIn u =
      WithLp.toLp 2 (restrictW12ComplexL hOut u, restrictW12ComplexL hIn u) := by
  rw [brokenRestrictL_def]; rfl

theorem brokenRestrictL_fst {Ω Ω_out Ω_in : Opens ℝᵈ} (hOut : Ω_out ≤ Ω) (hIn : Ω_in ≤ Ω)
    (u : TauCeti.W12Complex volume Ω) :
    (brokenRestrictL hOut hIn u).ofLp.1 = restrictW12ComplexL hOut u := by
  rw [brokenRestrictL_apply]

theorem brokenRestrictL_snd {Ω Ω_out Ω_in : Opens ℝᵈ} (hOut : Ω_out ≤ Ω) (hIn : Ω_in ≤ Ω)
    (u : TauCeti.W12Complex volume Ω) :
    (brokenRestrictL hOut hIn u).ofLp.2 = restrictW12ComplexL hIn u := by
  rw [brokenRestrictL_apply]

/-- Squared norm bound `‖brokenRestrictL hOut hIn u‖ ^ 2 ≤ 2 * ‖u‖ ^ 2`. -/
theorem norm_sq_brokenRestrictL_apply_le {Ω Ω_out Ω_in : Opens ℝᵈ}
    (hOut : Ω_out ≤ Ω) (hIn : Ω_in ≤ Ω) (u : TauCeti.W12Complex volume Ω) :
    ‖brokenRestrictL hOut hIn u‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 := by
  rw [brokenW12Complex_norm_sq_eq, brokenRestrictL_fst, brokenRestrictL_snd]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_restrictW12ComplexL_apply_le hOut u) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_restrictW12ComplexL_apply_le hIn u) 2
  linarith

/-- Norm bound `‖brokenRestrictL hOut hIn u‖ ≤ Real.sqrt 2 * ‖u‖`. -/
theorem norm_brokenRestrictL_apply_le {Ω Ω_out Ω_in : Opens ℝᵈ}
    (hOut : Ω_out ≤ Ω) (hIn : Ω_in ≤ Ω) (u : TauCeti.W12Complex volume Ω) :
    ‖brokenRestrictL hOut hIn u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt zero_le_two]
  exact norm_sq_brokenRestrictL_apply_le hOut hIn u

/-- Operator norm bound `‖brokenRestrictL hOut hIn‖ ≤ Real.sqrt 2`. -/
theorem opNorm_brokenRestrictL_le {Ω Ω_out Ω_in : Opens ℝᵈ}
    (hOut : Ω_out ≤ Ω) (hIn : Ω_in ≤ Ω) : ‖brokenRestrictL hOut hIn‖ ≤ Real.sqrt 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2)
    (norm_brokenRestrictL_apply_le hOut hIn)

end Restriction

/-! ### 2. Canonical Trace Space $H^{1/2}(\partial\Omega)$ and Dual $H^{-1/2}(\partial\Omega)$ -/

section TraceSpace

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

/-- Canonical abstract complex Sobolev trace space $H^{1/2}(\partial\Omega) :=
W^{1,2}(\Omega; \mathbb{C}) \mathbin{/} W^{1,2}_0(\Omega; \mathbb{C})$. -/
abbrev ComplexTraceSpace (Ω : Opens ℝᵈ) : Type _ :=
  TauCeti.W12Complex volume Ω ⧸ TauCeti.w12ZeroSubmodule volume Ω

/-- Canonical antilinear dual trace space $H^{-1/2}(\partial\Omega) :=
(H^{1/2}(\partial\Omega))^*$. -/
abbrev ComplexDualTraceSpace (Ω : Opens ℝᵈ) : Type _ := ComplexTraceSpace Ω →L⋆[ℂ] ℂ

/-- Canonical quotient trace operator `W^{1,2}(Ω; ℂ) →L[ℂ] ComplexTraceSpace Ω`. -/
def complexTraceL (Ω : Opens ℝᵈ) :
    TauCeti.W12Complex volume Ω →L[ℂ] ComplexTraceSpace Ω :=
  (TauCeti.w12ZeroSubmodule volume Ω).mkQL

/-- Definitional unfolding of `complexTraceL`. -/
theorem complexTraceL_def (Ω : Opens ℝᵈ) :
    complexTraceL Ω = (TauCeti.w12ZeroSubmodule volume Ω).mkQL := by
  unfold complexTraceL; rfl

@[simp]
theorem complexTraceL_apply (Ω : Opens ℝᵈ) (u : TauCeti.W12Complex volume Ω) :
    complexTraceL Ω u = (TauCeti.w12ZeroSubmodule volume Ω).mkQ u := by
  rw [complexTraceL_def]; rfl

/-- The quotient trace operator `complexTraceL Ω` is surjective. -/
theorem complexTraceL_surjective (Ω : Opens ℝᵈ) : Function.Surjective (complexTraceL Ω) := by
  rw [complexTraceL_def]; exact (TauCeti.w12ZeroSubmodule volume Ω).mkQ_surjective

/-- The kernel of `complexTraceL Ω` is `TauCeti.w12ZeroSubmodule volume Ω`. -/
theorem ker_complexTraceL (Ω : Opens ℝᵈ) :
    LinearMap.ker (complexTraceL Ω : TauCeti.W12Complex volume Ω →ₗ[ℂ] ComplexTraceSpace Ω) =
      TauCeti.w12ZeroSubmodule volume Ω := by
  rw [complexTraceL_def]; exact (TauCeti.w12ZeroSubmodule volume Ω).ker_mkQ

/-- Vanishing of `complexTraceL Ω u` characterizes membership in `W^{1,2}_0(Ω; ℂ)`. -/
theorem complexTraceL_eq_zero_iff (Ω : Opens ℝᵈ) (u : TauCeti.W12Complex volume Ω) :
    complexTraceL Ω u = 0 ↔ u ∈ TauCeti.w12ZeroSubmodule volume Ω := by
  change (complexTraceL Ω : TauCeti.W12Complex volume Ω →ₗ[ℂ] ComplexTraceSpace Ω) u = 0 ↔ _
  rw [← LinearMap.mem_ker, ker_complexTraceL Ω]

/-- Contraction bound `‖complexTraceL Ω u‖ ≤ ‖u‖`. -/
theorem norm_complexTraceL_apply_le (Ω : Opens ℝᵈ) (u : TauCeti.W12Complex volume Ω) :
    ‖complexTraceL Ω u‖ ≤ ‖u‖ := by
  rw [complexTraceL_apply]
  exact Submodule.Quotient.norm_mk_le (TauCeti.w12ZeroSubmodule volume Ω) u

/-- Operator norm bound `‖complexTraceL Ω‖ ≤ 1`. -/
theorem opNorm_complexTraceL_le (Ω : Opens ℝᵈ) : ‖complexTraceL Ω‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun u ↦ (norm_complexTraceL_apply_le Ω u).trans_eq (one_mul _).symm

/-- Canonical orthogonal right inverse `ComplexTraceSpace Ω →L[ℂ] W^{1,2}(Ω; ℂ)` via
`(TauCeti.w12ZeroSubmodule volume Ω)ᗮ`. -/
def complexTraceLift (Ω : Opens ℝᵈ) :
    ComplexTraceSpace Ω →L[ℂ] TauCeti.W12Complex volume Ω :=
  have : CompleteSpace (TauCeti.w12ZeroSubmodule volume Ω) :=
    (TauCeti.w12ZeroSubmodule_isClosed (mu := volume) (Omega := Ω)).completeSpace_coe
  (TauCeti.w12ZeroSubmodule volume Ω)ᗮ.subtypeL.comp
    (ContinuousLinearEquiv.toContinuousLinearMap
      (TauCeti.w12ZeroSubmodule volume Ω).quotientEquivOrthogonal.toContinuousLinearEquiv)

/-- Definitional unfolding of `complexTraceLift`. -/
theorem complexTraceLift_def (Ω : Opens ℝᵈ) :
    complexTraceLift Ω =
      have : CompleteSpace (TauCeti.w12ZeroSubmodule volume Ω) :=
        (TauCeti.w12ZeroSubmodule_isClosed (mu := volume) (Omega := Ω)).completeSpace_coe
      (TauCeti.w12ZeroSubmodule volume Ω)ᗮ.subtypeL.comp
        (ContinuousLinearEquiv.toContinuousLinearMap
          (TauCeti.w12ZeroSubmodule volume Ω).quotientEquivOrthogonal.toContinuousLinearEquiv) := by
  unfold complexTraceLift; rfl

@[simp]
theorem complexTraceLift_apply (Ω : Opens ℝᵈ) (g : ComplexTraceSpace Ω) :
    complexTraceLift Ω g =
      have : CompleteSpace (TauCeti.w12ZeroSubmodule volume Ω) :=
        (TauCeti.w12ZeroSubmodule_isClosed (mu := volume) (Omega := Ω)).completeSpace_coe
      ((TauCeti.w12ZeroSubmodule volume Ω).quotientEquivOrthogonal g :
        TauCeti.W12Complex volume Ω) := by
  rw [complexTraceLift_def]; rfl

/-- Every lifted trace `complexTraceLift Ω g` lies in `(TauCeti.w12ZeroSubmodule volume Ω)ᗮ`. -/
theorem complexTraceLift_mem_orthogonal (Ω : Opens ℝᵈ) (g : ComplexTraceSpace Ω) :
    complexTraceLift Ω g ∈ (TauCeti.w12ZeroSubmodule volume Ω)ᗮ := by
  rw [complexTraceLift_apply]; exact SetLike.coe_mem _

/-- Right-inverse property: `complexTraceL Ω (complexTraceLift Ω g) = g`. -/
theorem complexTraceL_complexTraceLift (Ω : Opens ℝᵈ) (g : ComplexTraceSpace Ω) :
    complexTraceL Ω (complexTraceLift Ω g) = g := by
  have : CompleteSpace (TauCeti.w12ZeroSubmodule volume Ω) :=
    (TauCeti.w12ZeroSubmodule_isClosed (mu := volume) (Omega := Ω)).completeSpace_coe
  rw [complexTraceLift_apply, complexTraceL_apply]; dsimp only
  have hmk := Submodule.quotientEquivOrthogonal_symm_eq_mk
    (K := TauCeti.w12ZeroSubmodule volume Ω)
    ((TauCeti.w12ZeroSubmodule volume Ω).quotientEquivOrthogonal g :
      TauCeti.W12Complex volume Ω)
    (SetLike.coe_mem _)
  change Submodule.Quotient.mk _ = g
  rw [← hmk]
  exact (TauCeti.w12ZeroSubmodule volume Ω).quotientEquivOrthogonal.symm_apply_apply g

/-- Left-inverse property on `(TauCeti.w12ZeroSubmodule volume Ω)ᗮ`. -/
theorem complexTraceLift_complexTraceL_of_mem_orthogonal {Ω : Opens ℝᵈ}
    {u : TauCeti.W12Complex volume Ω} (hu : u ∈ (TauCeti.w12ZeroSubmodule volume Ω)ᗮ) :
    complexTraceLift Ω (complexTraceL Ω u) = u := by
  have : CompleteSpace (TauCeti.w12ZeroSubmodule volume Ω) :=
    (TauCeti.w12ZeroSubmodule_isClosed (mu := volume) (Omega := Ω)).completeSpace_coe
  rw [complexTraceLift_apply, complexTraceL_apply]
  exact congrArg Subtype.val
    (Submodule.quotientEquivOrthogonal_mk (K := TauCeti.w12ZeroSubmodule volume Ω) u hu)

/-- `complexTraceLift Ω` is an isometry: `‖complexTraceLift Ω g‖ = ‖g‖`. -/
theorem norm_complexTraceLift (Ω : Opens ℝᵈ) (g : ComplexTraceSpace Ω) :
    ‖complexTraceLift Ω g‖ = ‖g‖ := by
  have : CompleteSpace (TauCeti.w12ZeroSubmodule volume Ω) :=
    (TauCeti.w12ZeroSubmodule_isClosed (mu := volume) (Omega := Ω)).completeSpace_coe
  rw [complexTraceLift_apply, Submodule.norm_coe, LinearIsometryEquiv.norm_map]

/-- Norm bound `‖complexTraceLift Ω g‖ ≤ ‖g‖`. -/
theorem norm_complexTraceLift_le (Ω : Opens ℝᵈ) (g : ComplexTraceSpace Ω) :
    ‖complexTraceLift Ω g‖ ≤ ‖g‖ :=
  (norm_complexTraceLift Ω g).le

/-- Operator norm bound `‖complexTraceLift Ω‖ ≤ 1`. -/
theorem opNorm_complexTraceLift_le (Ω : Opens ℝᵈ) : ‖complexTraceLift Ω‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun g ↦ (norm_complexTraceLift_le Ω g).trans_eq (one_mul _).symm

end TraceSpace

/-! ### 3. Dirichlet-to-Neumann (DtN) Boundary Operators -/

section DtNOperator

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

/-- Predicate asserting that `Λ : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω` is
Hermitian self-adjoint and nonpositive: `Λ g h = star (Λ h g)` and `(Λ g g).re ≤ 0`. -/
def IsNonpositiveSelfAdjointDtN (Ω : Opens ℝᵈ)
    (Λ : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω) : Prop :=
  (∀ g h, Λ g h = starRingEnd ℂ (Λ h g)) ∧ (∀ g, (Λ g g).re ≤ 0)

/-- Definitional unfolding of `IsNonpositiveSelfAdjointDtN`. -/
theorem isNonpositiveSelfAdjointDtN_def (Ω : Opens ℝᵈ)
    (Λ : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω) :
    IsNonpositiveSelfAdjointDtN Ω Λ =
      ((∀ g h, Λ g h = starRingEnd ℂ (Λ h g)) ∧ (∀ g, (Λ g g).re ≤ 0)) := by
  unfold IsNonpositiveSelfAdjointDtN; rfl

@[simp]
theorem isNonpositiveSelfAdjointDtN_iff {Ω : Opens ℝᵈ}
    {Λ : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω} :
    IsNonpositiveSelfAdjointDtN Ω Λ ↔
      (∀ g h, Λ g h = starRingEnd ℂ (Λ h g)) ∧ (∀ g, (Λ g g).re ≤ 0) :=
  Iff.rfl

/-- The zero boundary operator satisfies `IsNonpositiveSelfAdjointDtN`. -/
theorem isNonpositiveSelfAdjointDtN_zero (Ω : Opens ℝᵈ) : IsNonpositiveSelfAdjointDtN Ω 0 := by
  rw [isNonpositiveSelfAdjointDtN_iff]; exact ⟨fun _ _ ↦ by simp, fun _ ↦ by simp⟩

/-- Continuous sesquilinear boundary pairing `(u, v) ↦ Λ (γ u) (γ v)` induced by `Λ`. -/
def dtnBoundaryForm (Ω : Opens ℝᵈ) (Λ : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω) :
    TauCeti.W12Complex volume Ω →L[ℂ] TauCeti.W12Complex volume Ω →L⋆[ℂ] ℂ :=
  Λ.bilinearComp (complexTraceL Ω) (complexTraceL Ω)

/-- Definitional unfolding of `dtnBoundaryForm`. -/
theorem dtnBoundaryForm_def (Ω : Opens ℝᵈ)
    (Λ : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω) :
    dtnBoundaryForm Ω Λ = Λ.bilinearComp (complexTraceL Ω) (complexTraceL Ω) := by
  unfold dtnBoundaryForm; rfl

@[simp]
theorem dtnBoundaryForm_apply (Ω : Opens ℝᵈ)
    (Λ : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω)
    (u v : TauCeti.W12Complex volume Ω) :
    dtnBoundaryForm Ω Λ u v = Λ (complexTraceL Ω u) (complexTraceL Ω v) := by
  rw [dtnBoundaryForm_def]; rfl

@[simp]
theorem dtnBoundaryForm_zero (Ω : Opens ℝᵈ) : dtnBoundaryForm Ω 0 = 0 := by ext u v; simp

/-- Nonpositivity of `(dtnBoundaryForm Ω Λ u u).re` when `IsNonpositiveSelfAdjointDtN Ω Λ`. -/
theorem re_dtnBoundaryForm_nonpos_of_nonpositive {Ω : Opens ℝᵈ}
    {Λ : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω}
    (hΛ : IsNonpositiveSelfAdjointDtN Ω Λ) (u : TauCeti.W12Complex volume Ω) :
    (dtnBoundaryForm Ω Λ u u).re ≤ 0 := by
  rw [dtnBoundaryForm_apply]; exact (isNonpositiveSelfAdjointDtN_iff.mp hΛ).2 (complexTraceL Ω u)

end DtNOperator

/-! ### 4. Continuous Helmholtz Volume and DtN Sesquilinear Forms -/

section HelmholtzVariational

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

private lemma integrable_finset_sum {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_norm_mul_le {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f : α → E} {g : α → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∫ x, ‖f x‖ ^ 2 ∂μ ≤ A ^ 2) (hB : ∫ x, ‖g x‖ ^ 2 ∂μ ≤ B ^ 2) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ A * B := by
  have hsq := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf.norm hg.norm
  exact le_of_sq_le_sq (hsq.trans (by
    calc (∫ x, ‖f x‖ ^ 2 ∂μ) * (∫ x, ‖g x‖ ^ 2 ∂μ)
        ≤ A ^ 2 * B ^ 2 := mul_le_mul hA hB (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg A)
      _ = (A * B) ^ 2 := by ring)) (mul_nonneg hA0 hB0)

private def complexGradCoord {Ω : Opens ℝᵈ} (u : TauCeti.W12Complex volume Ω)
    (j : Fin d) (x : ℝᵈ) : ℂ :=
  (TauCeti.W12Complex.gradRe u x j : ℂ) +
    Complex.I * (TauCeti.W12Complex.gradIm u x j : ℂ)

private lemma complexGradCoord_add {Ω : Opens ℝᵈ} (u₁ u₂ : TauCeti.W12Complex volume Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ∀ j : Fin d,
      complexGradCoord (u₁ + u₂) j x = complexGradCoord u₁ j x + complexGradCoord u₂ j x := by
  have hre : TauCeti.W12Complex.gradRe (u₁ + u₂) =
      TauCeti.W12Complex.gradRe u₁ + TauCeti.W12Complex.gradRe u₂ := by
    simp only [← TauCeti.W12Complex.gradReL_apply, map_add]
  have him : TauCeti.W12Complex.gradIm (u₁ + u₂) =
      TauCeti.W12Complex.gradIm u₁ + TauCeti.W12Complex.gradIm u₂ := by
    simp only [← TauCeti.W12Complex.gradImL_apply, map_add]
  filter_upwards [Lp.coeFn_add (TauCeti.W12Complex.gradRe u₁) (TauCeti.W12Complex.gradRe u₂),
    Lp.coeFn_add (TauCeti.W12Complex.gradIm u₁) (TauCeti.W12Complex.gradIm u₂)]
    with x hxre hxim j
  dsimp only [complexGradCoord]; rw [hre, him, hxre, hxim]
  simp only [Pi.add_apply, PiLp.add_apply, Complex.ofReal_add]; ring

private lemma complexGradCoord_smul {Ω : Opens ℝᵈ} (c : ℂ) (u : TauCeti.W12Complex volume Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ∀ j : Fin d,
      complexGradCoord (c • u) j x = c * complexGradCoord u j x := by
  have hre : TauCeti.W12Complex.gradRe (c • u) =
      c.re • TauCeti.W12Complex.gradRe u - c.im • TauCeti.W12Complex.gradIm u := by
    rw [TauCeti.W12Complex.gradRe_def, TauCeti.W12Complex.re_smul,
      ← TauCeti.W1p.gradientL_apply, map_sub, map_smul, map_smul,
      TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply,
      TauCeti.W12Complex.gradRe_def, TauCeti.W12Complex.gradIm_def]
  have him : TauCeti.W12Complex.gradIm (c • u) =
      c.im • TauCeti.W12Complex.gradRe u + c.re • TauCeti.W12Complex.gradIm u := by
    rw [TauCeti.W12Complex.gradIm_def, TauCeti.W12Complex.im_smul,
      ← TauCeti.W1p.gradientL_apply, map_add, map_smul, map_smul,
      TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply,
      TauCeti.W12Complex.gradRe_def, TauCeti.W12Complex.gradIm_def]
  filter_upwards [
    Lp.coeFn_sub (c.re • TauCeti.W12Complex.gradRe u) (c.im • TauCeti.W12Complex.gradIm u),
    Lp.coeFn_smul c.re (TauCeti.W12Complex.gradRe u),
    Lp.coeFn_smul c.im (TauCeti.W12Complex.gradIm u),
    Lp.coeFn_add (c.im • TauCeti.W12Complex.gradRe u) (c.re • TauCeti.W12Complex.gradIm u),
    Lp.coeFn_smul c.im (TauCeti.W12Complex.gradRe u),
    Lp.coeFn_smul c.re (TauCeti.W12Complex.gradIm u)] with x hsub hs1 hs2 hadd hs3 hs4 j
  dsimp only [complexGradCoord]; rw [hre, him, hsub, hadd]
  simp only [Pi.sub_apply, Pi.add_apply]; rw [hs1, hs2, hs3, hs4]
  simp only [Pi.smul_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  apply Complex.ext
  · simp
  · simp; ring

private lemma memLp_complexGradCoord {Ω : Opens ℝᵈ}
    (u : TauCeti.W12Complex volume Ω) (j : Fin d) :
    MemLp (complexGradCoord u j) 2 (volume.restrict (Ω : Set ℝᵈ)) := by
  let projJ : ℝᵈ →L[ℝ] ℝ := EuclideanSpace.proj j
  have hre := (Complex.ofRealCLM.comp projJ).comp_memLp (TauCeti.W12Complex.gradRe u)
  have him := (((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).comp projJ).comp_memLp
    (TauCeti.W12Complex.gradIm u)
  refine (hre.add him).ae_eq (Eventually.of_forall fun x ↦ ?_)
  simp [complexGradCoord, projJ, mul_comm]

private lemma norm_sq_complexGradCoord_le {Ω : Opens ℝᵈ}
    (u : TauCeti.W12Complex volume Ω) (j : Fin d) (x : ℝᵈ) :
    ‖complexGradCoord u j x‖ ^ 2 ≤
      ‖TauCeti.W12Complex.gradRe u x‖ ^ 2 + ‖TauCeti.W12Complex.gradIm u x‖ ^ 2 := by
  have hsq : ‖complexGradCoord u j x‖ ^ 2 =
      (TauCeti.W12Complex.gradRe u x j) ^ 2 + (TauCeti.W12Complex.gradIm u x j) ^ 2 := by
    rw [complexGradCoord, Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have h1 : (TauCeti.W12Complex.gradRe u x j) ^ 2 ≤ ‖TauCeti.W12Complex.gradRe u x‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (TauCeti.W12Complex.gradRe u x) j) 2
  have h2 : (TauCeti.W12Complex.gradIm u x j) ^ 2 ≤ ‖TauCeti.W12Complex.gradIm u x‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (TauCeti.W12Complex.gradIm u x) j) 2
  linarith

private lemma integral_norm_sq_complexGradCoord_le {Ω : Opens ℝᵈ}
    (u : TauCeti.W12Complex volume Ω) (j : Fin d) :
    ∫ x in (Ω : Set ℝᵈ), ‖complexGradCoord u j x‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have hint1 := (memLp_complexGradCoord u j).norm.integrable_sq
  have hre := (Lp.memLp (TauCeti.W12Complex.gradRe u)).norm.integrable_sq
  have him := (Lp.memLp (TauCeti.W12Complex.gradIm u)).norm.integrable_sq
  calc ∫ x in (Ω : Set ℝᵈ), ‖complexGradCoord u j x‖ ^ 2
      ≤ ∫ x in (Ω : Set ℝᵈ),
          (‖TauCeti.W12Complex.gradRe u x‖ ^ 2 + ‖TauCeti.W12Complex.gradIm u x‖ ^ 2) :=
        integral_mono hint1 (hre.add him) (norm_sq_complexGradCoord_le u j)
    _ = ‖TauCeti.W12Complex.gradRe u‖ ^ 2 + ‖TauCeti.W12Complex.gradIm u‖ ^ 2 := by
        rw [integral_add hre him, Lp.integral_norm_sq_eq_norm_sq, Lp.integral_norm_sq_eq_norm_sq]
    _ ≤ ‖u‖ ^ 2 := by
        rw [TauCeti.W12Complex.norm_sq_eq_value_grad]
        linarith [sq_nonneg ‖TauCeti.W12Complex.value u‖]

private lemma integral_norm_sq_value_le {Ω : Opens ℝᵈ} (u : TauCeti.W12Complex volume Ω) :
    ∫ x in (Ω : Set ℝᵈ), ‖TauCeti.W12Complex.value u x‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [Lp.integral_norm_sq_eq_norm_sq, TauCeti.W12Complex.norm_sq_eq_value_grad]
  linarith [sq_nonneg ‖TauCeti.W12Complex.gradRe u‖, sq_nonneg ‖TauCeti.W12Complex.gradIm u‖]

private lemma memLp_entry_mul_complexGradCoord {Ω : Opens ℝᵈ}
    {A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ}
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set ℝᵈ)))
    {MA : ℝ} (hMA0 : 0 ≤ MA) (hMA : ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ∀ i j, ‖A x i j‖ ≤ MA)
    (u : TauCeti.W12Complex volume Ω) (i j : Fin d) :
    MemLp (fun x ↦ A x i j * complexGradCoord u j x) 2 (volume.restrict (Ω : Set ℝᵈ)) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ A x i j * complexGradCoord u j x)
      (volume.restrict (Ω : Set ℝᵈ)) :=
    ((continuous_apply_apply i j).comp_aestronglyMeasurable hA_meas).mul
      (memLp_complexGradCoord u j).aestronglyMeasurable
  refine ((memLp_complexGradCoord u j).const_mul MA).mono hmeas ?_
  filter_upwards [hMA] with x hx
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hMA0]
  exact mul_le_mul_of_nonneg_right (hx i j) (norm_nonneg _)

private lemma memLp_scalar_mul_value {Ω : Opens ℝᵈ} {n : ℝᵈ → ℂ}
    (hn_meas : AEStronglyMeasurable n (volume.restrict (Ω : Set ℝᵈ)))
    {Mn : ℝ} (hMn0 : 0 ≤ Mn) (hMn : ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ‖n x‖ ≤ Mn)
    (k : ℂ) (u : TauCeti.W12Complex volume Ω) :
    MemLp (fun x ↦ k ^ 2 * n x * TauCeti.W12Complex.value u x) 2
      (volume.restrict (Ω : Set ℝᵈ)) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ k ^ 2 * n x * TauCeti.W12Complex.value u x)
      (volume.restrict (Ω : Set ℝᵈ)) :=
    (aestronglyMeasurable_const.mul hn_meas).mul
      (Lp.memLp (TauCeti.W12Complex.value u)).aestronglyMeasurable
  refine ((Lp.memLp (TauCeti.W12Complex.value u)).const_mul (‖k‖ ^ 2 * Mn)).mono hmeas ?_
  filter_upwards [hMn] with x hx
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg k),
    Real.norm_of_nonneg hMn0]
  gcongr

/-- Integrability of the Helmholtz volume pairing integrand for bounded measurable coefficients. -/
theorem integrable_helmholtzVolumePairing (Ω : Opens ℝᵈ)
    (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (n : ℝᵈ → ℂ) (k : ℂ)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set ℝᵈ)))
    (hA_bdd : ∃ MA ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ∀ i j, ‖A x i j‖ ≤ MA)
    (hn_meas : AEStronglyMeasurable n (volume.restrict (Ω : Set ℝᵈ)))
    (hn_bdd : ∃ Mn ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ‖n x‖ ≤ Mn)
    (u v : TauCeti.W12Complex volume Ω) :
    Integrable (fun x ↦ matrixComplexGradInner A u v x -
      k ^ 2 * n x * TauCeti.W12Complex.value u x *
        starRingEnd ℂ (TauCeti.W12Complex.value v x)) (volume.restrict (Ω : Set ℝᵈ)) := by
  obtain ⟨MA, hMA0, hMA⟩ := hA_bdd
  obtain ⟨Mn, hMn0, hMn⟩ := hn_bdd
  have hgrad_int : Integrable (matrixComplexGradInner A u v) (volume.restrict (Ω : Set ℝᵈ)) := by
    simp_rw [matrixComplexGradInner_def]
    refine integrable_finset_sum Finset.univ fun i _ ↦
      integrable_finset_sum Finset.univ fun j _ ↦ ?_
    have hv := memLp_complexGradCoord v i
    have h2 : MemLp (fun x ↦ starRingEnd ℂ (complexGradCoord v i x)) 2
        (volume.restrict (Ω : Set ℝᵈ)) :=
      hv.mono (Complex.continuous_conj.comp_aestronglyMeasurable hv.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by simp)
    exact ((memLp_entry_mul_complexGradCoord hA_meas hMA0 hMA u i j).integrable_mul h2).congr
      (Eventually.of_forall fun x ↦ by simp [complexGradCoord])
  exact hgrad_int.sub ((memLp_scalar_mul_value hn_meas hMn0 hMn k u).integrable_mul
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp (TauCeti.W12Complex.value v)))

/-- Sesquilinear continuity bound for `helmholtzVolumePairing`. -/
theorem norm_helmholtzVolumePairing_le (Ω : Opens ℝᵈ)
    (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (n : ℝᵈ → ℂ) (k : ℂ)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set ℝᵈ)))
    {MA : ℝ} (hMA0 : 0 ≤ MA) (hMA : ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ∀ i j, ‖A x i j‖ ≤ MA)
    (hn_meas : AEStronglyMeasurable n (volume.restrict (Ω : Set ℝᵈ)))
    {Mn : ℝ} (hMn0 : 0 ≤ Mn) (hMn : ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ‖n x‖ ≤ Mn)
    (u v : TauCeti.W12Complex volume Ω) :
    ‖helmholtzVolumePairing A n k u v‖ ≤ ((d : ℝ) ^ 2 * MA + ‖k‖ ^ 2 * Mn) * ‖u‖ * ‖v‖ := by
  have hcoord_cs : ∀ i j : Fin d,
      ∫ x in (Ω : Set ℝᵈ), ‖complexGradCoord u j x‖ * ‖complexGradCoord v i x‖ ≤ ‖u‖ * ‖v‖ :=
    fun i j ↦ integral_norm_mul_le (memLp_complexGradCoord u j) (memLp_complexGradCoord v i)
      (norm_nonneg u) (norm_nonneg v)
      (integral_norm_sq_complexGradCoord_le u j) (integral_norm_sq_complexGradCoord_le v i)
  have hval_cs : ∫ x in (Ω : Set ℝᵈ),
      ‖TauCeti.W12Complex.value u x‖ * ‖TauCeti.W12Complex.value v x‖ ≤ ‖u‖ * ‖v‖ :=
    integral_norm_mul_le (Lp.memLp (TauCeti.W12Complex.value u))
      (Lp.memLp (TauCeti.W12Complex.value v)) (norm_nonneg u) (norm_nonneg v)
      (integral_norm_sq_value_le u) (integral_norm_sq_value_le v)
  have hterm_int : ∀ i j : Fin d,
      Integrable (fun x ↦ MA * (‖complexGradCoord u j x‖ * ‖complexGradCoord v i x‖))
        (volume.restrict (Ω : Set ℝᵈ)) := fun i j ↦
    ((memLp_complexGradCoord u j).norm.integrable_mul
      (memLp_complexGradCoord v i).norm).const_mul MA
  have hsum_int_all : Integrable (fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
      MA * (‖complexGradCoord u j x‖ * ‖complexGradCoord v i x‖))
      (volume.restrict (Ω : Set ℝᵈ)) :=
    integrable_finset_sum Finset.univ fun i _ ↦
      integrable_finset_sum Finset.univ fun j _ ↦ hterm_int i j
  have hval_int : Integrable (fun x ↦ (‖k‖ ^ 2 * Mn) *
      (‖TauCeti.W12Complex.value u x‖ * ‖TauCeti.W12Complex.value v x‖))
      (volume.restrict (Ω : Set ℝᵈ)) :=
    ((Lp.memLp (TauCeti.W12Complex.value u)).norm.integrable_mul
      (Lp.memLp (TauCeti.W12Complex.value v)).norm).const_mul (‖k‖ ^ 2 * Mn)
  have hae_le : ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ),
      ‖matrixComplexGradInner A u v x - k ^ 2 * n x * TauCeti.W12Complex.value u x *
        starRingEnd ℂ (TauCeti.W12Complex.value v x)‖ ≤
      (∑ i : Fin d, ∑ j : Fin d, MA * (‖complexGradCoord u j x‖ * ‖complexGradCoord v i x‖)) +
        (‖k‖ ^ 2 * Mn) * (‖TauCeti.W12Complex.value u x‖ * ‖TauCeti.W12Complex.value v x‖) := by
    filter_upwards [hMA, hMn] with x hxA hxn
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [matrixComplexGradInner_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      calc ‖A x i j‖ * ‖complexGradCoord u j x‖ * ‖complexGradCoord v i x‖
          ≤ MA * ‖complexGradCoord u j x‖ * ‖complexGradCoord v i x‖ := by gcongr; exact hxA i j
        _ = MA * (‖complexGradCoord u j x‖ * ‖complexGradCoord v i x‖) := by ring
    · rw [norm_mul, norm_mul, norm_mul, norm_pow, RCLike.norm_conj]
      calc ‖k‖ ^ 2 * ‖n x‖ * ‖TauCeti.W12Complex.value u x‖ * ‖TauCeti.W12Complex.value v x‖
          ≤ ‖k‖ ^ 2 * Mn * ‖TauCeti.W12Complex.value u x‖ * ‖TauCeti.W12Complex.value v x‖ := by
            gcongr
        _ = (‖k‖ ^ 2 * Mn) * (‖TauCeti.W12Complex.value u x‖ * ‖TauCeti.W12Complex.value v x‖) :=
            by ring
  have hint_lhs := integrable_helmholtzVolumePairing Ω A n k
    hA_meas ⟨MA, hMA0, hMA⟩ hn_meas ⟨Mn, hMn0, hMn⟩ u v
  have hint_le : ∫ x in (Ω : Set ℝᵈ), ‖matrixComplexGradInner A u v x -
      k ^ 2 * n x * TauCeti.W12Complex.value u x *
        starRingEnd ℂ (TauCeti.W12Complex.value v x)‖ ≤
      ∫ x in (Ω : Set ℝᵈ), ((∑ i : Fin d, ∑ j : Fin d,
        MA * (‖complexGradCoord u j x‖ * ‖complexGradCoord v i x‖)) +
        (‖k‖ ^ 2 * Mn) * (‖TauCeti.W12Complex.value u x‖ * ‖TauCeti.W12Complex.value v x‖)) :=
    integral_mono_ae hint_lhs.norm (hsum_int_all.add hval_int) hae_le
  have hsum_int :
      ∫ x in (Ω : Set ℝᵈ),
        (∑ i : Fin d, ∑ j : Fin d, MA * (‖complexGradCoord u j x‖ * ‖complexGradCoord v i x‖)) =
      ∑ i : Fin d, ∑ j : Fin d,
        MA * ∫ x in (Ω : Set ℝᵈ), ‖complexGradCoord u j x‖ * ‖complexGradCoord v i x‖ := by
    rw [integral_finset_sum Finset.univ fun i _ ↦
      integrable_finset_sum Finset.univ fun j _ ↦ hterm_int i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finset_sum Finset.univ fun j _ ↦ hterm_int i j]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hsum_bound : (∑ i : Fin d, ∑ j : Fin d,
      MA * ∫ x in (Ω : Set ℝᵈ), ‖complexGradCoord u j x‖ * ‖complexGradCoord v i x‖) ≤
      (d : ℝ) ^ 2 * MA * (‖u‖ * ‖v‖) := by
    calc (∑ i : Fin d, ∑ j : Fin d,
        MA * ∫ x in (Ω : Set ℝᵈ), ‖complexGradCoord u j x‖ * ‖complexGradCoord v i x‖)
      ≤ ∑ _i : Fin d, ∑ _j : Fin d, MA * (‖u‖ * ‖v‖) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hcoord_cs i j) hMA0
    _ = (d : ℝ) ^ 2 * MA * (‖u‖ * ‖v‖) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have hval_bound := mul_le_mul_of_nonneg_left hval_cs (by positivity : 0 ≤ ‖k‖ ^ 2 * Mn)
  rw [integral_add hsum_int_all hval_int, hsum_int, integral_const_mul] at hint_le
  rw [helmholtzVolumePairing_def]
  exact (norm_integral_le_integral_norm _).trans (hint_le.trans (by linarith))

private lemma matrixComplexGradInner_add_left {Ω : Opens ℝᵈ}
    (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (u₁ u₂ v : TauCeti.W12Complex volume Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ),
      matrixComplexGradInner A (u₁ + u₂) v x =
        matrixComplexGradInner A u₁ v x + matrixComplexGradInner A u₂ v x := by
  filter_upwards [complexGradCoord_add u₁ u₂] with x hx
  simp only [matrixComplexGradInner_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hxj := hx j; simp only [complexGradCoord] at hxj ⊢; rw [hxj]; ring

private lemma matrixComplexGradInner_smul_left {Ω : Opens ℝᵈ}
    (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (c : ℂ) (u v : TauCeti.W12Complex volume Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ),
      matrixComplexGradInner A (c • u) v x = c * matrixComplexGradInner A u v x := by
  filter_upwards [complexGradCoord_smul c u] with x hx
  simp only [matrixComplexGradInner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hxj := hx j; simp only [complexGradCoord] at hxj ⊢; rw [hxj]; ring

private lemma matrixComplexGradInner_add_right {Ω : Opens ℝᵈ}
    (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (u v₁ v₂ : TauCeti.W12Complex volume Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ),
      matrixComplexGradInner A u (v₁ + v₂) x =
        matrixComplexGradInner A u v₁ x + matrixComplexGradInner A u v₂ x := by
  filter_upwards [complexGradCoord_add v₁ v₂] with x hx
  simp only [matrixComplexGradInner_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hxi := hx i; simp only [complexGradCoord] at hxi ⊢; rw [hxi, map_add]; ring

private lemma matrixComplexGradInner_smul_right {Ω : Opens ℝᵈ}
    (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (u : TauCeti.W12Complex volume Ω)
    (c : ℂ) (v : TauCeti.W12Complex volume Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ),
      matrixComplexGradInner A u (c • v) x =
        starRingEnd ℂ c * matrixComplexGradInner A u v x := by
  filter_upwards [complexGradCoord_smul c v] with x hx
  simp only [matrixComplexGradInner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hxi := hx i; simp only [complexGradCoord] at hxi ⊢; rw [hxi, map_mul]; ring

/-- Additivity in the first argument of `helmholtzVolumePairing`. -/
theorem helmholtzVolumePairing_add_left (Ω : Opens ℝᵈ)
    (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (n : ℝᵈ → ℂ) (k : ℂ)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set ℝᵈ)))
    (hA_bdd : ∃ MA ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ∀ i j, ‖A x i j‖ ≤ MA)
    (hn_meas : AEStronglyMeasurable n (volume.restrict (Ω : Set ℝᵈ)))
    (hn_bdd : ∃ Mn ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ‖n x‖ ≤ Mn)
    (u₁ u₂ v : TauCeti.W12Complex volume Ω) :
    helmholtzVolumePairing A n k (u₁ + u₂) v =
      helmholtzVolumePairing A n k u₁ v + helmholtzVolumePairing A n k u₂ v := by
  rw [helmholtzVolumePairing_def, helmholtzVolumePairing_def, helmholtzVolumePairing_def,
    ← integral_add (integrable_helmholtzVolumePairing Ω A n k hA_meas hA_bdd hn_meas hn_bdd u₁ v)
      (integrable_helmholtzVolumePairing Ω A n k hA_meas hA_bdd hn_meas hn_bdd u₂ v)]
  refine integral_congr_ae ?_
  have hval : TauCeti.W12Complex.value (u₁ + u₂) =
      TauCeti.W12Complex.value u₁ + TauCeti.W12Complex.value u₂ := by
    simp only [← TauCeti.W12Complex.valueL_apply, map_add]
  filter_upwards [matrixComplexGradInner_add_left A u₁ u₂ v,
    Lp.coeFn_add (TauCeti.W12Complex.value u₁) (TauCeti.W12Complex.value u₂)]
    with x hxgrad hxval
  rw [hval, hxgrad, hxval, Pi.add_apply]; ring

/-- Complex homogeneity in the first argument of `helmholtzVolumePairing`. -/
theorem helmholtzVolumePairing_smul_left (Ω : Opens ℝᵈ)
    (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (n : ℝᵈ → ℂ) (k c : ℂ)
    (u v : TauCeti.W12Complex volume Ω) :
    helmholtzVolumePairing A n k (c • u) v = c * helmholtzVolumePairing A n k u v := by
  rw [helmholtzVolumePairing_def, helmholtzVolumePairing_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hval : TauCeti.W12Complex.value (c • u) = c • TauCeti.W12Complex.value u := by
    simp only [← TauCeti.W12Complex.valueL_apply, map_smul]
  filter_upwards [matrixComplexGradInner_smul_left A c u v,
    Lp.coeFn_smul c (TauCeti.W12Complex.value u)] with x hxgrad hxval
  rw [hval, hxgrad, hxval, Pi.smul_apply, smul_eq_mul]; ring

/-- Additivity in the second argument of `helmholtzVolumePairing`. -/
theorem helmholtzVolumePairing_add_right (Ω : Opens ℝᵈ)
    (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (n : ℝᵈ → ℂ) (k : ℂ)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set ℝᵈ)))
    (hA_bdd : ∃ MA ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ∀ i j, ‖A x i j‖ ≤ MA)
    (hn_meas : AEStronglyMeasurable n (volume.restrict (Ω : Set ℝᵈ)))
    (hn_bdd : ∃ Mn ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ‖n x‖ ≤ Mn)
    (u v₁ v₂ : TauCeti.W12Complex volume Ω) :
    helmholtzVolumePairing A n k u (v₁ + v₂) =
      helmholtzVolumePairing A n k u v₁ + helmholtzVolumePairing A n k u v₂ := by
  rw [helmholtzVolumePairing_def, helmholtzVolumePairing_def, helmholtzVolumePairing_def,
    ← integral_add (integrable_helmholtzVolumePairing Ω A n k hA_meas hA_bdd hn_meas hn_bdd u v₁)
      (integrable_helmholtzVolumePairing Ω A n k hA_meas hA_bdd hn_meas hn_bdd u v₂)]
  refine integral_congr_ae ?_
  have hval : TauCeti.W12Complex.value (v₁ + v₂) =
      TauCeti.W12Complex.value v₁ + TauCeti.W12Complex.value v₂ := by
    simp only [← TauCeti.W12Complex.valueL_apply, map_add]
  filter_upwards [matrixComplexGradInner_add_right A u v₁ v₂,
    Lp.coeFn_add (TauCeti.W12Complex.value v₁) (TauCeti.W12Complex.value v₂)]
    with x hxgrad hxval
  rw [hval, hxgrad, hxval, Pi.add_apply, map_add]; ring

/-- Conjugate homogeneity in the second argument of `helmholtzVolumePairing`. -/
theorem helmholtzVolumePairing_smul_right (Ω : Opens ℝᵈ)
    (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (n : ℝᵈ → ℂ) (k : ℂ)
    (u : TauCeti.W12Complex volume Ω) (c : ℂ) (v : TauCeti.W12Complex volume Ω) :
    helmholtzVolumePairing A n k u (c • v) =
      starRingEnd ℂ c * helmholtzVolumePairing A n k u v := by
  rw [helmholtzVolumePairing_def, helmholtzVolumePairing_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hval : TauCeti.W12Complex.value (c • v) = c • TauCeti.W12Complex.value v := by
    simp only [← TauCeti.W12Complex.valueL_apply, map_smul]
  filter_upwards [matrixComplexGradInner_smul_right A u c v,
    Lp.coeFn_smul c (TauCeti.W12Complex.value v)] with x hxgrad hxval
  rw [hval, hxgrad, hxval, Pi.smul_apply, smul_eq_mul, map_mul]; ring

/-- Continuous sesquilinear Helmholtz volume form `W^{1,2}(Ω; ℂ) →L[ℂ] W^{1,2}(Ω; ℂ) →L⋆[ℂ] ℂ`.
-/
def helmholtzVolumeFormCLM (Ω : Opens ℝᵈ)
    (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (n : ℝᵈ → ℂ) (k : ℂ)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set ℝᵈ)))
    (hA_bdd : ∃ MA ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ∀ i j, ‖A x i j‖ ≤ MA)
    (hn_meas : AEStronglyMeasurable n (volume.restrict (Ω : Set ℝᵈ)))
    (hn_bdd : ∃ Mn ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ‖n x‖ ≤ Mn) :
    TauCeti.W12Complex volume Ω →L[ℂ] TauCeti.W12Complex volume Ω →L⋆[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ LinearMap.mkContinuous
        { toFun := fun v ↦ helmholtzVolumePairing A n k u v
          map_add' := helmholtzVolumePairing_add_right Ω A n k hA_meas hA_bdd hn_meas hn_bdd u
          map_smul' := helmholtzVolumePairing_smul_right Ω A n k u }
        (((d : ℝ) ^ 2 * Classical.choose hA_bdd + ‖k‖ ^ 2 * Classical.choose hn_bdd) * ‖u‖)
        (norm_helmholtzVolumePairing_le Ω A n k hA_meas
          (Classical.choose_spec hA_bdd).1 (Classical.choose_spec hA_bdd).2
          hn_meas (Classical.choose_spec hn_bdd).1 (Classical.choose_spec hn_bdd).2 u)
      map_add' := fun u₁ u₂ ↦ by
        ext v
        exact helmholtzVolumePairing_add_left Ω A n k hA_meas hA_bdd hn_meas hn_bdd u₁ u₂ v
      map_smul' := fun c u ↦ by
        ext v; exact helmholtzVolumePairing_smul_left Ω A n k c u v }
    ((d : ℝ) ^ 2 * Classical.choose hA_bdd + ‖k‖ ^ 2 * Classical.choose hn_bdd)
    (fun u ↦ LinearMap.mkContinuous_norm_le _
      (mul_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (Classical.choose_spec hA_bdd).1)
        (mul_nonneg (sq_nonneg _) (Classical.choose_spec hn_bdd).1)) (norm_nonneg u))
      (norm_helmholtzVolumePairing_le Ω A n k hA_meas
        (Classical.choose_spec hA_bdd).1 (Classical.choose_spec hA_bdd).2
        hn_meas (Classical.choose_spec hn_bdd).1 (Classical.choose_spec hn_bdd).2 u))

/-- Definitional unfolding of `helmholtzVolumeFormCLM`. -/
theorem helmholtzVolumeFormCLM_def (Ω : Opens ℝᵈ)
    (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (n : ℝᵈ → ℂ) (k : ℂ)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set ℝᵈ)))
    (hA_bdd : ∃ MA ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ∀ i j, ‖A x i j‖ ≤ MA)
    (hn_meas : AEStronglyMeasurable n (volume.restrict (Ω : Set ℝᵈ)))
    (hn_bdd : ∃ Mn ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ‖n x‖ ≤ Mn) :
    helmholtzVolumeFormCLM Ω A n k hA_meas hA_bdd hn_meas hn_bdd =
      LinearMap.mkContinuous
        { toFun := fun u ↦ LinearMap.mkContinuous
            { toFun := fun v ↦ helmholtzVolumePairing A n k u v
              map_add' :=
                helmholtzVolumePairing_add_right Ω A n k hA_meas hA_bdd hn_meas hn_bdd u
              map_smul' := helmholtzVolumePairing_smul_right Ω A n k u }
            (((d : ℝ) ^ 2 * Classical.choose hA_bdd + ‖k‖ ^ 2 * Classical.choose hn_bdd) * ‖u‖)
            (norm_helmholtzVolumePairing_le Ω A n k hA_meas
              (Classical.choose_spec hA_bdd).1 (Classical.choose_spec hA_bdd).2
              hn_meas (Classical.choose_spec hn_bdd).1 (Classical.choose_spec hn_bdd).2 u)
          map_add' := fun u₁ u₂ ↦ by
            ext v
            exact helmholtzVolumePairing_add_left Ω A n k hA_meas hA_bdd hn_meas hn_bdd u₁ u₂ v
          map_smul' := fun c u ↦ by
            ext v; exact helmholtzVolumePairing_smul_left Ω A n k c u v }
        ((d : ℝ) ^ 2 * Classical.choose hA_bdd + ‖k‖ ^ 2 * Classical.choose hn_bdd)
        (fun u ↦ LinearMap.mkContinuous_norm_le _
          (mul_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (Classical.choose_spec hA_bdd).1)
            (mul_nonneg (sq_nonneg _) (Classical.choose_spec hn_bdd).1)) (norm_nonneg u))
          (norm_helmholtzVolumePairing_le Ω A n k hA_meas
            (Classical.choose_spec hA_bdd).1 (Classical.choose_spec hA_bdd).2
            hn_meas (Classical.choose_spec hn_bdd).1 (Classical.choose_spec hn_bdd).2 u)) := by
  unfold helmholtzVolumeFormCLM; rfl

@[simp]
theorem helmholtzVolumeFormCLM_apply (Ω : Opens ℝᵈ)
    (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (n : ℝᵈ → ℂ) (k : ℂ)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set ℝᵈ)))
    (hA_bdd : ∃ MA ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ∀ i j, ‖A x i j‖ ≤ MA)
    (hn_meas : AEStronglyMeasurable n (volume.restrict (Ω : Set ℝᵈ)))
    (hn_bdd : ∃ Mn ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ‖n x‖ ≤ Mn)
    (u v : TauCeti.W12Complex volume Ω) :
    helmholtzVolumeFormCLM Ω A n k hA_meas hA_bdd hn_meas hn_bdd u v =
      helmholtzVolumePairing A n k u v := by
  rw [helmholtzVolumeFormCLM_def]; rfl

/-- Operator norm bound for `helmholtzVolumeFormCLM`. -/
theorem opNorm_helmholtzVolumeFormCLM_le (Ω : Opens ℝᵈ)
    (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (n : ℝᵈ → ℂ) (k : ℂ)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set ℝᵈ)))
    {MA : ℝ} (hMA0 : 0 ≤ MA) (hMA : ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ∀ i j, ‖A x i j‖ ≤ MA)
    (hn_meas : AEStronglyMeasurable n (volume.restrict (Ω : Set ℝᵈ)))
    {Mn : ℝ} (hMn0 : 0 ≤ Mn) (hMn : ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ‖n x‖ ≤ Mn) :
    ‖helmholtzVolumeFormCLM Ω A n k hA_meas ⟨MA, hMA0, hMA⟩ hn_meas ⟨Mn, hMn0, hMn⟩‖ ≤
      (d : ℝ) ^ 2 * MA + ‖k‖ ^ 2 * Mn := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [helmholtzVolumeFormCLM_apply]
  exact norm_helmholtzVolumePairing_le Ω A n k hA_meas hMA0 hMA hn_meas hMn0 hMn u v

/-- Continuous sesquilinear Helmholtz--DtN form
`B(u, v) = ∫_Ω ((A ∇u) · conj(∇v) - k² n u conj(v)) dx - Λ(γ u)(γ v)`. -/
def helmholtzDtNFormCLM (Ω : Opens ℝᵈ)
    (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (n : ℝᵈ → ℂ) (k : ℂ)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set ℝᵈ)))
    (hA_bdd : ∃ MA ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ∀ i j, ‖A x i j‖ ≤ MA)
    (hn_meas : AEStronglyMeasurable n (volume.restrict (Ω : Set ℝᵈ)))
    (hn_bdd : ∃ Mn ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ‖n x‖ ≤ Mn)
    (Λ : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω) :
    TauCeti.W12Complex volume Ω →L[ℂ] TauCeti.W12Complex volume Ω →L⋆[ℂ] ℂ :=
  helmholtzVolumeFormCLM Ω A n k hA_meas hA_bdd hn_meas hn_bdd - dtnBoundaryForm Ω Λ

/-- Definitional unfolding of `helmholtzDtNFormCLM`. -/
theorem helmholtzDtNFormCLM_def (Ω : Opens ℝᵈ)
    (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (n : ℝᵈ → ℂ) (k : ℂ)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set ℝᵈ)))
    (hA_bdd : ∃ MA ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ∀ i j, ‖A x i j‖ ≤ MA)
    (hn_meas : AEStronglyMeasurable n (volume.restrict (Ω : Set ℝᵈ)))
    (hn_bdd : ∃ Mn ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ‖n x‖ ≤ Mn)
    (Λ : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω) :
    helmholtzDtNFormCLM Ω A n k hA_meas hA_bdd hn_meas hn_bdd Λ =
      helmholtzVolumeFormCLM Ω A n k hA_meas hA_bdd hn_meas hn_bdd - dtnBoundaryForm Ω Λ := by
  unfold helmholtzDtNFormCLM; rfl

@[simp]
theorem helmholtzDtNFormCLM_apply (Ω : Opens ℝᵈ)
    (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (n : ℝᵈ → ℂ) (k : ℂ)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set ℝᵈ)))
    (hA_bdd : ∃ MA ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ∀ i j, ‖A x i j‖ ≤ MA)
    (hn_meas : AEStronglyMeasurable n (volume.restrict (Ω : Set ℝᵈ)))
    (hn_bdd : ∃ Mn ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ‖n x‖ ≤ Mn)
    (Λ : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω)
    (u v : TauCeti.W12Complex volume Ω) :
    helmholtzDtNFormCLM Ω A n k hA_meas hA_bdd hn_meas hn_bdd Λ u v =
      helmholtzVolumePairing A n k u v - Λ (complexTraceL Ω u) (complexTraceL Ω v) := by
  rw [helmholtzDtNFormCLM_def]
  change helmholtzVolumeFormCLM Ω A n k hA_meas hA_bdd hn_meas hn_bdd u v -
    dtnBoundaryForm Ω Λ u v = _
  exact congrArg₂ (· - ·)
    (helmholtzVolumeFormCLM_apply Ω A n k hA_meas hA_bdd hn_meas hn_bdd u v)
    (dtnBoundaryForm_apply Ω Λ u v)

end HelmholtzVariational

end

end EllipticHomogenization

end
