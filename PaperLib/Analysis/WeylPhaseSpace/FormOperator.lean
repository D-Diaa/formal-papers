/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.NelsonCommutator
public import PaperLib.Analysis.WeylPhaseSpace.CoherentTransform
public import PaperLib.Analysis.WeylPhaseSpace.WeylQuantization

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Schwartz-Domain Form Operators, Weyl Kernel Isomorphism, and Husimi Symbols

This module connects continuous sesquilinear forms on Schwartz space with unbounded operators on
`L²(ℝ^d; F)`, establishes the Schwartz–Weyl kernel isomorphism with tempered distributions on
`ℝ^{2d}`, and develops the regularity and growth theory of coherent-state (Husimi) symbols:

1. **Canonical Schwartz-domain unbounded operators (`schwartzPMap`)**:
   `PhaseSpace.ContSesqForm.HasSchwartzOperator` characterizes when a continuous sesquilinear form
   `B : ContSesqForm ℝ^d F ℂ` defines an unbounded operator `B.schwartzPMap hB` on `L²(ℝ^d; F)`
   with domain `SchwartzMap.schwartzSubmodule d F`, satisfying `⟪Φ, B.schwartzPMap hB Ψ⟫_ℂ = B Ψ Φ`,
   formal self-adjointness when `B` is Hermitian, and uniqueness on the Schwartz domain.
2. **Schwartz–Weyl kernel isomorphism (`weylSymbol`)**:
   Every jointly continuous sesquilinear form `A : ContSesqForm ℝ^d ℂ G` into a complex Banach space
   `G` arises uniquely as `TemperedDistribution.weylForm A.weylSymbol` for a tempered distribution
   `A.weylSymbol : 𝓢'(ℝ^{2d}, G)`, giving mutual inverses `weylForm_weylSymbol` and
   `weylSymbol_weylForm`.
3. **Coherent-state (Husimi) symbols (`husimiSymbol`)**:
   For `A : ContSesqForm ℝ^d ℂ (K →L[ℂ] K)`, `A.husimiSymbol z = A (Ω_z) (Ω_z)` is smooth (`C^∞`),
   pointwise self-adjoint when `A` is Hermitian, and satisfies quadratic growth and linear gradient
   bounds whenever the first coordinate phase-space derivatives of `A` have linearly bounded
   oscillation.

## Main declarations

- `PhaseSpace.ContSesqForm.HasSchwartzOperator`, `PhaseSpace.ContSesqForm.hasSchwartzOperator_def`,
  `PhaseSpace.ContSesqForm.schwartzOpLp`, `PhaseSpace.ContSesqForm.inner_schwartzOpLp`,
  `PhaseSpace.ContSesqForm.schwartzPMap`, `PhaseSpace.ContSesqForm.schwartzPMap_domain`,
  `PhaseSpace.ContSesqForm.toLp_mem_schwartzPMap_domain`,
  `PhaseSpace.ContSesqForm.schwartzPMap_apply`, `PhaseSpace.ContSesqForm.inner_schwartzPMap`,
  `PhaseSpace.ContSesqForm.inner_schwartzPMap_extendVec_smulVec`,
  `PhaseSpace.ContSesqForm.isFormalAdjoint_schwartzPMap`,
  `PhaseSpace.ContSesqForm.schwartzPMap_eq_of_inner`
- `PhaseSpace.ContSesqForm.weylSymbol`, `PhaseSpace.ContSesqForm.weylForm_weylSymbol`,
  `PhaseSpace.ContSesqForm.weylSymbol_weylForm`
- `PhaseSpace.ContSesqForm.husimiSymbol`, `PhaseSpace.ContSesqForm.husimiSymbol_apply`,
  `PhaseSpace.ContSesqForm.husimiSymbol_eq_translatePhaseForm`,
  `PhaseSpace.ContSesqForm.contDiff_husimiSymbol`,
  `PhaseSpace.ContSesqForm.isSelfAdjoint_husimiSymbol`,
  `PhaseSpace.ContSesqForm.husimiSymbol_bounds`,
  `PhaseSpace.ContSesqForm.exists_schwartzPMap_weylSymbol_witness`
-/

public section

noncomputable section

open Complex Filter FourierTransform MeasureTheory Module Real Set Topology
open scoped BigOperators ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace
  LinearPMap NNReal RealInnerProductSpace SchwartzMap

namespace PhaseSpace.ContSesqForm

/-! ### 1. Canonical Schwartz-domain unbounded operator associated to a sesquilinear form -/

section SchwartzPMap

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
local notation "Eucl" => EuclideanSpace ℝ (Fin d)

/-- Predicate stating that for every `Ψ ∈ 𝓢(ℝ^d, F)`, the conjugate-linear functional
`Φ ↦ B Ψ Φ` is bounded with respect to the `L²(ℝ^d; F)` norm of `Φ`. -/
def HasSchwartzOperator (B : ContSesqForm Eucl F ℂ) : Prop :=
  ∀ Ψ : 𝓢(Eucl, F), ∃ C : ℝ, ∀ Φ : 𝓢(Eucl, F),
    ‖B Ψ Φ‖ ≤ C * ‖Φ.toLp 2 (volume : Measure Eucl)‖

/-- Definitional characterization of `PhaseSpace.ContSesqForm.HasSchwartzOperator`. -/
theorem hasSchwartzOperator_def (B : ContSesqForm Eucl F ℂ) :
    B.HasSchwartzOperator ↔
      ∀ Ψ : 𝓢(Eucl, F), ∃ C : ℝ, ∀ Φ : 𝓢(Eucl, F),
        ‖B Ψ Φ‖ ≤ C * ‖Φ.toLp 2 (volume : Measure Eucl)‖ := Iff.rfl

private lemma denseRange_toLp_schwartz :
    DenseRange (SchwartzMap.toLpCLM ℂ F 2 (volume : Measure Eucl)) := by
  have hr : Set.range (SchwartzMap.toLpCLM ℂ F 2 (volume : Measure Eucl)) =
      (SchwartzMap.schwartzSubmodule d F : Set _) := by
    ext u; simp [SchwartzMap.mem_schwartzSubmodule_iff]
  simpa [DenseRange, hr] using SchwartzMap.dense_schwartzSubmodule d F

private lemma toLp_injective_schwartz :
    Function.Injective (fun Ψ : 𝓢(Eucl, F) ↦ Ψ.toLp 2 (volume : Measure Eucl)) := fun Φ Ψ h ↦ by
  have h' : Φ.toLp 2 (volume : Measure Eucl) = Ψ.toLp 2 (volume : Measure Eucl) := h
  exact DFunLike.coe_injective ((Φ.continuous.ae_eq_iff_eq volume Ψ.continuous).mp
    ((Φ.coeFn_toLp 2 volume).symm.trans (h' ▸ Ψ.coeFn_toLp 2 volume)))

private def schwartzEquivSubmoduleF : 𝓢(Eucl, F) ≃ₗ[ℂ] SchwartzMap.schwartzSubmodule d F :=
  LinearEquiv.ofInjective
    (SchwartzMap.toLpCLM ℂ F 2 (volume : Measure Eucl)).toLinearMap toLp_injective_schwartz

private def schwartzDual (B : ContSesqForm Eucl F ℂ) (Ψ : 𝓢(Eucl, F)) :
    StrongDual ℂ (Lp F 2 (volume : Measure Eucl)) :=
  LinearMap.extendOfNorm
    { toFun := fun Φ ↦ star (B Ψ Φ)
      map_add' := fun Φ₁ Φ₂ ↦ by rw [B.map_add_right, star_add]
      map_smul' := fun c Φ ↦ by
        rw [B.map_smul_right, smul_eq_mul, star_mul', star_star, RingHom.id_apply, smul_eq_mul] }
    (SchwartzMap.toLpCLM ℂ F 2 (volume : Measure Eucl)).toLinearMap

private lemma schwartzDual_apply_toLp (B : ContSesqForm Eucl F ℂ) (hB : B.HasSchwartzOperator)
    (Ψ Φ : 𝓢(Eucl, F)) :
    schwartzDual B Ψ (Φ.toLp 2 (volume : Measure Eucl)) = star (B Ψ Φ) := by
  obtain ⟨C, hC⟩ := hB Ψ
  refine LinearMap.extendOfNorm_eq (denseRange_toLp_schwartz (d := d) (F := F))
    ⟨C, fun χ ↦ ?_⟩ Φ
  change ‖star (B Ψ χ)‖ ≤ C * ‖χ.toLp 2 (volume : Measure Eucl)‖
  rw [norm_star]
  exact hC χ

private lemma eq_lp_of_inner_schwartz {u₁ u₂ : Lp F 2 (volume : Measure Eucl)}
    (h : ∀ Φ : 𝓢(Eucl, F),
      ⟪Φ.toLp 2 (volume : Measure Eucl), u₁⟫_ℂ = ⟪Φ.toLp 2 (volume : Measure Eucl), u₂⟫_ℂ) :
    u₁ = u₂ := by
  refine ext_inner_left ℂ fun v ↦ ?_
  refine (denseRange_toLp_schwartz (d := d) (F := F)).induction ?_
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) v
  rintro _ ⟨Φ, rfl⟩
  exact h Φ

variable [CompleteSpace F]

/-- The `L²(ℝ^d; F)` vector representing `Φ ↦ B Ψ Φ` when `B.HasSchwartzOperator` holds. -/
def schwartzOpLp (B : ContSesqForm Eucl F ℂ) (_hB : B.HasSchwartzOperator) (Ψ : 𝓢(Eucl, F)) :
    Lp F 2 (volume : Measure Eucl) :=
  (InnerProductSpace.toDual ℂ (Lp F 2 (volume : Measure Eucl))).symm (schwartzDual B Ψ)

/-- Fundamental inner-product identity for `PhaseSpace.ContSesqForm.schwartzOpLp`. -/
@[simp, grind =]
theorem inner_schwartzOpLp (B : ContSesqForm Eucl F ℂ) (hB : B.HasSchwartzOperator)
    (Ψ Φ : 𝓢(Eucl, F)) :
    ⟪Φ.toLp 2 (volume : Measure Eucl), B.schwartzOpLp hB Ψ⟫_ℂ = B Ψ Φ := by
  rw [schwartzOpLp, ← inner_conj_symm]
  change starRingEnd ℂ ⟪(InnerProductSpace.toDual ℂ _).symm (schwartzDual B Ψ),
    Φ.toLp 2 volume⟫_ℂ = B Ψ Φ
  rw [InnerProductSpace.toDual_symm_apply, schwartzDual_apply_toLp B hB, ← Complex.star_def,
    star_star]

private lemma schwartzOpLp_add (B : ContSesqForm Eucl F ℂ) (hB : B.HasSchwartzOperator)
    (Ψ₁ Ψ₂ : 𝓢(Eucl, F)) :
    B.schwartzOpLp hB (Ψ₁ + Ψ₂) = B.schwartzOpLp hB Ψ₁ + B.schwartzOpLp hB Ψ₂ :=
  eq_lp_of_inner_schwartz fun Φ ↦ by
    rw [inner_add_right, inner_schwartzOpLp, inner_schwartzOpLp, inner_schwartzOpLp, B.map_add_left]

private lemma schwartzOpLp_smul (B : ContSesqForm Eucl F ℂ) (hB : B.HasSchwartzOperator)
    (c : ℂ) (Ψ : 𝓢(Eucl, F)) :
    B.schwartzOpLp hB (c • Ψ) = c • B.schwartzOpLp hB Ψ :=
  eq_lp_of_inner_schwartz fun Φ ↦ by
    rw [inner_smul_right, inner_schwartzOpLp, inner_schwartzOpLp, B.map_smul_left, smul_eq_mul]

/-- The canonical unbounded operator on `L²(ℝ^d; F)` with domain `schwartzSubmodule d F`
associated to a continuous sesquilinear form `B` satisfying `B.HasSchwartzOperator`. -/
def schwartzPMap (B : ContSesqForm Eucl F ℂ) (hB : B.HasSchwartzOperator) :
    Lp F 2 (volume : Measure Eucl) →ₗ.[ℂ] Lp F 2 (volume : Measure Eucl) where
  domain := SchwartzMap.schwartzSubmodule d F
  toFun :=
    { toFun := fun x ↦ B.schwartzOpLp hB (schwartzEquivSubmoduleF.symm x)
      map_add' := fun x y ↦ by rw [map_add, schwartzOpLp_add]
      map_smul' := fun c x ↦ by rw [map_smul, RingHom.id_apply, schwartzOpLp_smul] }

/-- Domain of `PhaseSpace.ContSesqForm.schwartzPMap`. -/
@[simp, grind =]
theorem schwartzPMap_domain (B : ContSesqForm Eucl F ℂ) (hB : B.HasSchwartzOperator) :
    (B.schwartzPMap hB).domain = SchwartzMap.schwartzSubmodule d F := by rfl

/-- Every embedded Schwartz function belongs to `(B.schwartzPMap hB).domain`. -/
theorem toLp_mem_schwartzPMap_domain (B : ContSesqForm Eucl F ℂ) (hB : B.HasSchwartzOperator)
    (Ψ : 𝓢(Eucl, F)) :
    Ψ.toLp 2 (volume : Measure Eucl) ∈ (B.schwartzPMap hB).domain :=
  ⟨Ψ, rfl⟩

/-- Evaluation of `PhaseSpace.ContSesqForm.schwartzPMap` on embedded Schwartz functions. -/
@[simp, grind =]
theorem schwartzPMap_apply (B : ContSesqForm Eucl F ℂ) (hB : B.HasSchwartzOperator)
    (Ψ : 𝓢(Eucl, F))
    {hΨ : Ψ.toLp 2 (volume : Measure Eucl) ∈ (B.schwartzPMap hB).domain} :
    B.schwartzPMap hB ⟨Ψ.toLp 2 volume, hΨ⟩ = B.schwartzOpLp hB Ψ := by
  change B.schwartzOpLp hB (schwartzEquivSubmoduleF.symm (schwartzEquivSubmoduleF Ψ)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- Inner-product representation of `PhaseSpace.ContSesqForm.schwartzPMap` on Schwartz functions. -/
theorem inner_schwartzPMap (B : ContSesqForm Eucl F ℂ) (hB : B.HasSchwartzOperator)
    (Ψ Φ : 𝓢(Eucl, F))
    {hΨ : Ψ.toLp 2 (volume : Measure Eucl) ∈ (B.schwartzPMap hB).domain} :
    ⟪Φ.toLp 2 (volume : Measure Eucl), B.schwartzPMap hB ⟨Ψ.toLp 2 volume, hΨ⟩⟫_ℂ = B Ψ Φ := by
  rw [schwartzPMap_apply, inner_schwartzOpLp]

/-- Elementary-tensor pairing identity for `A.extendVec.schwartzPMap`:
`⟪A.extendVec.schwartzPMap hB (ψ ⊗ ξ), φ ⊗ η⟫_ℂ = ⟪A ψ φ ξ, η⟫_ℂ`. -/
theorem inner_schwartzPMap_extendVec_smulVec
    (A : ContSesqForm Eucl ℂ (F →L[ℂ] F)) (hB : A.extendVec.HasSchwartzOperator)
    (ψ φ : 𝓢(Eucl, ℂ)) (ξ η : F)
    {hψ : (SchwartzMap.smulVec ψ ξ).toLp 2 (volume : Measure Eucl) ∈
      (A.extendVec.schwartzPMap hB).domain} :
    ⟪A.extendVec.schwartzPMap hB ⟨(SchwartzMap.smulVec ψ ξ).toLp 2 volume, hψ⟩,
      (SchwartzMap.smulVec φ η).toLp 2 volume⟫_ℂ = ⟪A ψ φ ξ, η⟫_ℂ := by
  rw [← inner_conj_symm, inner_schwartzPMap, extendVec_smulVec, inner_conj_symm]

/-- Formal self-adjointness of `B.schwartzPMap hB` when `B` is Hermitian. -/
theorem isFormalAdjoint_schwartzPMap {B : ContSesqForm Eucl F ℂ} (hB : B.HasSchwartzOperator)
    (hHerm : B.IsHermitian) :
    (B.schwartzPMap hB).IsFormalAdjoint (B.schwartzPMap hB) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  rw [schwartzPMap_domain] at hx hy
  obtain ⟨Ψ, rfl⟩ := (SchwartzMap.mem_schwartzSubmodule_iff _).mp hx
  obtain ⟨Φ, rfl⟩ := (SchwartzMap.mem_schwartzSubmodule_iff _).mp hy
  rw [schwartzPMap_apply, schwartzPMap_apply, ← inner_conj_symm, inner_schwartzOpLp,
    inner_schwartzOpLp, ← Complex.star_def, (isHermitian_iff B).mp hHerm]

/-- Uniqueness of `B.schwartzPMap hB` among partial linear maps with domain
`schwartzSubmodule d F` representing `B` in `L²` inner product. -/
theorem schwartzPMap_eq_of_inner (B : ContSesqForm Eucl F ℂ) (hB : B.HasSchwartzOperator)
    {T : Lp F 2 (volume : Measure Eucl) →ₗ.[ℂ] Lp F 2 (volume : Measure Eucl)}
    (hdom : T.domain = SchwartzMap.schwartzSubmodule d F)
    (hinner : ∀ (Ψ Φ : 𝓢(Eucl, F)) (hΨ : Ψ.toLp 2 (volume : Measure Eucl) ∈ T.domain),
      ⟪Φ.toLp 2 (volume : Measure Eucl), T ⟨Ψ.toLp 2 volume, hΨ⟩⟫_ℂ = B Ψ Φ) :
    T = B.schwartzPMap hB := by
  refine LinearPMap.ext (hdom.trans (B.schwartzPMap_domain hB).symm) fun u hu₁ hu₂ ↦ ?_
  have hu_sch : u ∈ SchwartzMap.schwartzSubmodule d F := hdom ▸ hu₁
  obtain ⟨Ψ, rfl⟩ := (SchwartzMap.mem_schwartzSubmodule_iff _).mp hu_sch
  exact eq_lp_of_inner_schwartz fun Φ ↦ by
    rw [hinner Ψ Φ hu₁, inner_schwartzPMap]

end SchwartzPMap

/-! ### 2. Schwartz–Weyl kernel isomorphism -/

section WeylSymbol

variable {d : ℕ}
local notation "Eucl" => EuclideanSpace ℝ (Fin d)
local notation "Eucl2d" => EuclideanSpace ℝ (Fin (2 * d))

private def invFreqScaleCLE : (Eucl × Eucl) ≃L[ℝ] (Eucl × Eucl) where
  toFun p := (p.1, (2 * π) • p.2)
  invFun q := (q.1, (2 * π)⁻¹ • q.2)
  map_add' _ _ := Prod.ext rfl (smul_add _ _ _)
  map_smul' _ _ := Prod.ext rfl (smul_comm _ _ _)
  left_inv p := Prod.ext rfl (inv_smul_smul₀ two_pi_pos.ne' p.2)
  right_inv q := Prod.ext rfl (smul_inv_smul₀ two_pi_pos.ne' q.2)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def wignerInverseCLM : 𝓢(Eucl2d, ℂ) →L[ℂ] 𝓢(Eucl2d, ℂ) :=
  ((2 * π) ^ d : ℂ) •
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (SchwartzMap.phaseCoordCLE d)).comp
      ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (SchwartzMap.wignerShear Eucl).symm).comp
        ((SchwartzMap.partialFourierInvSndCLM Eucl Eucl ℂ).comp
          ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ invFreqScaleCLE).comp
            (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (SchwartzMap.phaseCoordCLE d).symm))))

private lemma wignerInverseCLM_wignerSchwartz (φ ψ : 𝓢(Eucl, ℂ)) :
    wignerInverseCLM (SchwartzMap.wignerSchwartz φ ψ) =
      SchwartzMap.phaseTensorMul φ (SchwartzMap.conjCLE Eucl ψ) := by
  let H : 𝓢(Eucl × Eucl, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (SchwartzMap.wignerShear Eucl)
      (SchwartzMap.prodMul φ (SchwartzMap.conjCLE Eucl ψ))
  have hstep1 : ((2 * π) ^ d : ℂ) •
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ invFreqScaleCLE
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (SchwartzMap.phaseCoordCLE d).symm
          (SchwartzMap.wignerSchwartz φ ψ)) =
      SchwartzMap.partialFourierSndCLM Eucl Eucl ℂ H := by
    ext ⟨u, ζ⟩
    rw [_root_.smul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      Function.comp_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
    change ((2 * π) ^ d : ℂ) •
      SchwartzMap.wignerSchwartz φ ψ ((SchwartzMap.phaseCoordCLE d).symm (u, (2 * π) • ζ)) = _
    rw [SchwartzMap.wignerSchwartz_phaseCoordCLE_symm, inv_smul_smul₀ two_pi_pos.ne' ζ,
      smul_eq_mul, ← mul_assoc]
    have h2pi_ne : ((2 * π) ^ d : ℂ) ≠ 0 :=
      pow_ne_zero d (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero))
    rw [mul_inv_cancel₀ h2pi_ne, one_mul, SchwartzMap.partialFourierSndCLM_apply]
    refine congrFun (congrArg FourierTransform.fourier (funext fun v ↦ ?_)) ζ
    simp [H, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, SchwartzMap.prodMul_apply]
  change ((2 * π) ^ d : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (SchwartzMap.phaseCoordCLE d)
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (SchwartzMap.wignerShear Eucl).symm
        (SchwartzMap.partialFourierInvSndCLM Eucl Eucl ℂ
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ invFreqScaleCLE
            (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (SchwartzMap.phaseCoordCLE d).symm
              (SchwartzMap.wignerSchwartz φ ψ))))) = _
  rw [← map_smul, ← map_smul, ← map_smul, hstep1]
  have hinv := DFunLike.congr_fun
    (SchwartzMap.partialFourierInvSndCLM_comp_partialFourierSndCLM (E₁ := Eucl) (E₂ := Eucl)
      (F := ℂ)) H
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hinv
  rw [hinv]
  ext z
  dsimp only [H]
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.apply_symm_apply, SchwartzMap.prodMul_apply,
    SchwartzMap.phaseTensorMul_apply]

/-- The unique Weyl symbol `f ∈ 𝓢'(ℝ^{2d}; G)` of a jointly continuous sesquilinear form
`A : ContSesqForm (EuclideanSpace ℝ (Fin d)) ℂ G` into a complex Banach space `G`, satisfying
`TemperedDistribution.weylForm A.weylSymbol = A`. -/
def weylSymbol {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (A : ContSesqForm Eucl ℂ G) : 𝓢'(Eucl2d, G) :=
  (A.liftTensor.comp wignerInverseCLM : 𝓢(Eucl2d, ℂ) →L[ℂ] G)

/-- `TemperedDistribution.weylForm` is a left inverse to `PhaseSpace.ContSesqForm.weylSymbol`. -/
@[simp, grind =]
theorem weylForm_weylSymbol {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (A : ContSesqForm Eucl ℂ G) :
    TemperedDistribution.weylForm A.weylSymbol = A := by
  ext φ ψ
  rw [TemperedDistribution.weylForm_apply]
  change A.liftTensor (wignerInverseCLM (SchwartzMap.wignerSchwartz φ ψ)) = A φ ψ
  rw [wignerInverseCLM_wignerSchwartz, A.liftTensor_phaseTensorMul, SchwartzMap.conjCLE_conjCLE]

/-- `PhaseSpace.ContSesqForm.weylSymbol` is a right inverse to `TemperedDistribution.weylForm`. -/
@[simp, grind =]
theorem weylSymbol_weylForm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (f : 𝓢'(Eucl2d, G)) :
    (TemperedDistribution.weylForm f).weylSymbol = f := by
  let L₁ : 𝓢(Eucl2d, ℂ) →L[ℂ] G :=
    { toFun := (TemperedDistribution.weylForm f).weylSymbol
      map_add' := map_add _
      map_smul' := map_smul _
      cont := ((TemperedDistribution.weylForm f).weylSymbol).continuous }
  let L₂ : 𝓢(Eucl2d, ℂ) →L[ℂ] G :=
    { toFun := f, map_add' := map_add f, map_smul' := map_smul f, cont := f.continuous }
  have hL : L₁ = L₂ := SchwartzMap.continuousLinearMap_ext_wignerSchwartz fun φ ψ ↦ by
    change ((TemperedDistribution.weylForm f).weylSymbol) (SchwartzMap.wignerSchwartz φ ψ) =
      f (SchwartzMap.wignerSchwartz φ ψ)
    rw [← TemperedDistribution.weylForm_apply, ← TemperedDistribution.weylForm_apply,
      weylForm_weylSymbol]
  ext Φ
  exact DFunLike.congr_fun hL Φ

end WeylSymbol

/-! ### 3. Coherent-state (Husimi) symbols and growth bounds -/

section HusimiSymbol

variable {d : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
local notation "Eucl" => EuclideanSpace ℝ (Fin d)
local notation "Eucl2d" => EuclideanSpace ℝ (Fin (2 * d))

/-- The coherent-state (Husimi / Berezin) symbol `a(z) = A(Ω_z, Ω_z) ∈ K →L[ℂ] K` of an
operator-valued continuous sesquilinear form `A` on `𝓢(ℝ^d, ℂ)`. -/
def husimiSymbol (A : ContSesqForm Eucl ℂ (K →L[ℂ] K)) (z : Eucl2d) : K →L[ℂ] K :=
  A (SchwartzMap.coherentState d (SchwartzMap.phaseCoordCLE d z))
    (SchwartzMap.coherentState d (SchwartzMap.phaseCoordCLE d z))

/-- Pointwise evaluation of `PhaseSpace.ContSesqForm.husimiSymbol`. -/
@[simp, grind =]
theorem husimiSymbol_apply (A : ContSesqForm Eucl ℂ (K →L[ℂ] K)) (z : Eucl2d) :
    A.husimiSymbol z =
      A (SchwartzMap.coherentState d (SchwartzMap.phaseCoordCLE d z))
        (SchwartzMap.coherentState d (SchwartzMap.phaseCoordCLE d z)) := by rfl

/-- Expression of `husimiSymbol` via phase-space translation applied to the Gaussian ground state.
-/
theorem husimiSymbol_eq_translatePhaseForm (A : ContSesqForm Eucl ℂ (K →L[ℂ] K)) (z : Eucl2d) :
    A.husimiSymbol z =
      (A.translatePhaseForm (-z)) (SchwartzMap.gaussianGroundState d)
        (SchwartzMap.gaussianGroundState d) := by
  rw [husimiSymbol_apply, translatePhaseForm_apply, map_neg, neg_neg]; rfl

/-- Smoothness (`C^∞`) of the Husimi symbol `A.husimiSymbol` on phase space `ℝ^{2d}`. -/
theorem contDiff_husimiSymbol (A : ContSesqForm Eucl ℂ (K →L[ℂ] K)) :
    ContDiff ℝ ∞ A.husimiSymbol := by
  have heq : A.husimiSymbol =
      (fun u : Eucl2d ↦ (A.translatePhaseForm u) (SchwartzMap.gaussianGroundState d)
        (SchwartzMap.gaussianGroundState d)) ∘ (- ·) :=
    funext (husimiSymbol_eq_translatePhaseForm A)
  rw [heq]
  exact (contDiff_translatePhaseForm_apply A _ _).comp contDiff_neg

/-- If `A` is Hermitian, then `A.husimiSymbol z` is self-adjoint for every `z ∈ ℝ^{2d}`. -/
theorem isSelfAdjoint_husimiSymbol [CompleteSpace K] {A : ContSesqForm Eucl ℂ (K →L[ℂ] K)}
    (hA : A.IsHermitian) (z : Eucl2d) :
    IsSelfAdjoint (A.husimiSymbol z) :=
  hA _

private lemma norm_apply_gaussianGroundState_le_lpNorm (B : ContSesqForm Eucl ℂ (K →L[ℂ] K))
    {M : ℝ} (hM : 0 ≤ M) (hle : B.lpNorm ≤ ENNReal.ofReal M) :
    ‖B (SchwartzMap.gaussianGroundState d) (SchwartzMap.gaussianGroundState d)‖ ≤ M := by
  let Ω := SchwartzMap.gaussianGroundState d
  have henorm := (B.enorm_apply_le_lpNorm Ω Ω).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity))
  have hnorm1 : ‖Ω.toLp 2 (volume : Measure Eucl)‖ₑ = 1 := by
    rw [← ofReal_norm, SchwartzMap.norm_toLp_gaussianGroundState, ENNReal.ofReal_one]
  rw [hnorm1, mul_one, mul_one, ← ofReal_norm] at henorm
  exact (ENNReal.ofReal_le_ofReal_iff hM).mp henorm

/-- Quadratic growth and linear gradient bounds for `A.husimiSymbol` under linear oscillation of
first-order phase-space coordinate derivatives. -/
theorem husimiSymbol_bounds [CompleteSpace K] (A : ContSesqForm Eucl ℂ (K →L[ℂ] K)) {c : ℝ}
    (hc : 0 < c)
    (hosc : ∀ (j : Fin (2 * d)) (z : Eucl2d),
      (A.phaseCoordDeriv j - (A.phaseCoordDeriv j).translatePhaseForm z).extendVec.lpNorm ≤
        ENNReal.ofReal (c * (1 + ‖z‖))) :
    (∃ C₀ ≥ 0, ∀ z : Eucl2d, ‖A.husimiSymbol z‖ ≤ C₀ * (1 + ‖z‖ ^ 2)) ∧
      (∃ C₁ ≥ 0, ∀ z : Eucl2d, ‖fderiv ℝ A.husimiSymbol z‖ ≤ C₁ * (1 + ‖z‖)) := by
  let Ω := SchwartzMap.gaussianGroundState d
  let D₀ : ℝ := ∑ j : Fin (2 * d), ‖(A.phaseCoordDeriv j) Ω Ω‖
  have hD₀_nn : 0 ≤ D₀ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let C₁ : ℝ := D₀ + (2 * d : ℝ) * c
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hfderiv_bd (z : Eucl2d) : ‖fderiv ℝ A.husimiSymbol z‖ ≤ C₁ * (1 + ‖z‖) := by
    have hfd_neg : HasFDerivAt (fun u : Eucl2d ↦ -u) (-ContinuousLinearMap.id ℝ Eucl2d) z :=
      (hasFDerivAt_id z).neg
    have hfd_tr := (hasFDerivAt_translatePhaseForm_apply A Ω Ω (-z)).comp z hfd_neg
    have heq_fn : ((fun u : Eucl2d ↦ (A.translatePhaseForm u) Ω Ω) ∘ Neg.neg) = A.husimiSymbol :=
      funext fun u ↦ (husimiSymbol_eq_translatePhaseForm A u).symm
    rw [heq_fn] at hfd_tr
    rw [hfd_tr.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC₁_nn (by positivity)) fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, _root_.neg_apply,
      ContinuousLinearMap.id_apply, map_neg, norm_neg, FunLike.coe_sum, Finset.sum_apply]
    have hterm (j : Fin (2 * d)) :
        ‖ContinuousLinearMap.smulRight (EuclideanSpace.proj j)
            (((A.phaseCoordDeriv j).translatePhaseForm (-z)) Ω Ω) v‖ ≤
          (‖(A.phaseCoordDeriv j) Ω Ω‖ + c * (1 + ‖z‖)) * ‖v‖ := by
      rw [ContinuousLinearMap.smulRight_apply, norm_smul]
      have hvj : ‖EuclideanSpace.proj j v‖ ≤ ‖v‖ := PiLp.norm_apply_le v j
      have hdecomp : ((A.phaseCoordDeriv j).translatePhaseForm (-z)) Ω Ω =
          (A.phaseCoordDeriv j) Ω Ω -
            (A.phaseCoordDeriv j - (A.phaseCoordDeriv j).translatePhaseForm (-z)) Ω Ω := by
        rw [sub_apply, sub_sub_cancel]
      have hdiff_le :
          ‖(A.phaseCoordDeriv j - (A.phaseCoordDeriv j).translatePhaseForm (-z)) Ω Ω‖ ≤
            c * (1 + ‖z‖) := by
        refine norm_apply_gaussianGroundState_le_lpNorm _ (mul_nonneg hc.le (by positivity)) ?_
        calc (A.phaseCoordDeriv j - (A.phaseCoordDeriv j).translatePhaseForm (-z)).lpNorm
            ≤ (A.phaseCoordDeriv j -
                (A.phaseCoordDeriv j).translatePhaseForm (-z)).extendVec.lpNorm :=
              lpNorm_le_lpNorm_extendVec _
          _ ≤ ENNReal.ofReal (c * (1 + ‖-z‖)) := hosc j (-z)
          _ = ENNReal.ofReal (c * (1 + ‖z‖)) := by rw [norm_neg]
      have hval_le : ‖((A.phaseCoordDeriv j).translatePhaseForm (-z)) Ω Ω‖ ≤
          ‖(A.phaseCoordDeriv j) Ω Ω‖ + c * (1 + ‖z‖) := by
        rw [hdecomp]
        exact (norm_sub_le _ _).trans (add_le_add_right hdiff_le _)
      exact (mul_le_mul hvj hval_le (norm_nonneg _) (norm_nonneg v)).trans_eq (mul_comm _ _)
    calc ‖∑ j : Fin (2 * d), ContinuousLinearMap.smulRight (EuclideanSpace.proj j)
            (((A.phaseCoordDeriv j).translatePhaseForm (-z)) Ω Ω) v‖
        ≤ ∑ j : Fin (2 * d), ‖ContinuousLinearMap.smulRight (EuclideanSpace.proj j)
            (((A.phaseCoordDeriv j).translatePhaseForm (-z)) Ω Ω) v‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin (2 * d), (‖(A.phaseCoordDeriv j) Ω Ω‖ + c * (1 + ‖z‖)) * ‖v‖ :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (D₀ + (2 * d : ℝ) * c * (1 + ‖z‖)) * ‖v‖ := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
          dsimp only [D₀]; ring
      _ ≤ (C₁ * (1 + ‖z‖)) * ‖v‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
          dsimp only [C₁]
          nlinarith [hD₀_nn, norm_nonneg z]
  let C₀ : ℝ := ‖A.husimiSymbol 0‖ + 2 * C₁
  have hC₀_nn : 0 ≤ C₀ := by positivity
  refine ⟨⟨C₀, hC₀_nn, fun z ↦ ?_⟩, ⟨C₁, hC₁_nn, hfderiv_bd⟩⟩
  have hdiff_s : Differentiable ℝ A.husimiSymbol :=
    (contDiff_husimiSymbol A).differentiable (by decide)
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (s := Metric.closedBall (0 : Eucl2d) ‖z‖) (fun u _ ↦ hdiff_s u)
    (C := C₁ * (1 + ‖z‖))
    (fun u hu ↦ (hfderiv_bd u).trans
      (mul_le_mul_of_nonneg_left
        (add_le_add_right (by simpa using Metric.mem_closedBall.mp hu) 1) hC₁_nn))
    (convex_closedBall 0 ‖z‖) (x := (0 : Eucl2d)) (y := z)
    (Metric.mem_closedBall_self (norm_nonneg z)) (by simp [Metric.mem_closedBall])
  rw [sub_zero] at hmvt
  have hnorm_le : ‖A.husimiSymbol z‖ ≤ ‖A.husimiSymbol 0‖ + C₁ * (1 + ‖z‖) * ‖z‖ := by
    calc ‖A.husimiSymbol z‖ = ‖A.husimiSymbol 0 + (A.husimiSymbol z - A.husimiSymbol 0)‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖A.husimiSymbol 0‖ + ‖A.husimiSymbol z - A.husimiSymbol 0‖ := norm_add_le _ _
      _ ≤ ‖A.husimiSymbol 0‖ + C₁ * (1 + ‖z‖) * ‖z‖ := add_le_add_right hmvt _
  have hz_quad : (1 + ‖z‖) * ‖z‖ ≤ 1 + 2 * ‖z‖ ^ 2 := by nlinarith [sq_nonneg (1 - ‖z‖)]
  dsimp only [C₀]
  nlinarith [norm_nonneg (A.husimiSymbol 0), sq_nonneg ‖z‖, hC₁_nn, hz_quad, hnorm_le]

/-- Non-vacuity witness on `ℓ²(ℕ)`: the identity sesquilinear form on `𝓢(ℝ^d, ℂ)` with values in
`B(ℓ²(ℕ))` satisfies `HasSchwartzOperator`, formal self-adjointness, and `weylForm_weylSymbol`. -/
theorem exists_schwartzPMap_weylSymbol_witness :
    let K := lp (fun _ : ℕ ↦ ℂ) 2
    ∃ (A : ContSesqForm Eucl ℂ (K →L[ℂ] K)) (hOp : A.extendVec.HasSchwartzOperator),
      A ≠ 0 ∧
      TemperedDistribution.weylForm A.weylSymbol = A ∧
      (A.extendVec.schwartzPMap hOp).IsFormalAdjoint (A.extendVec.schwartzPMap hOp) := by
  intro K
  obtain ⟨A, _, hHerm, hExt, hA_norm, _⟩ := innerForm_lp_witness d
  have hOp : A.extendVec.HasSchwartzOperator := fun Ψ ↦
    ⟨‖Ψ.toLp 2 (volume : Measure Eucl)‖, fun Φ ↦
      (hExt Ψ Φ ▸ norm_inner_le_norm _ _).trans_eq (mul_comm _ _)⟩
  have hne : A ≠ 0 := by
    intro h0
    rw [h0, lpNorm_zero] at hA_norm
    exact zero_ne_one hA_norm
  exact ⟨A, hOp, hne, weylForm_weylSymbol A,
    isFormalAdjoint_schwartzPMap hOp (isHermitian_extendVec hHerm)⟩

end HusimiSymbol

end PhaseSpace.ContSesqForm
