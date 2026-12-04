/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicHaarUnimodular
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicSiegelDecay
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.GardingCasimirScalar
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.SmoothRightDeriv

import PaperLib.NumberTheory.Automorphic.RankinSelberg.ArchimedeanSmoothJet
import PaperLib.NumberTheory.Automorphic.RankinSelberg.EnvelopingSmoothJet
import PaperLib.NumberTheory.Automorphic.RankinSelberg.SmoothAutomorphicConv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Archimedean Admissible Bump Submodule, Placewise Lie Actions, and Exponential Derivatives

Establishes the smooth analytic calculus on `admBumpSubmodule F n` underlying archimedean enveloping
algebra actions on `smoothCuspForm`:

1. Uniform global $L^\infty$ operator-norm bound `exists_uniform_norm_smoothCuspForm_le`, the
   $\mathbb{C}$-submodule `admBumpSubmodule F n`, and the Jacobian-cancelling linear automorphism
   `haarWeightEquiv`.
2. Placewise continuous $\mathbb{R}$-linear matrix slicing `placeMixedMatEquiv`, smooth Lie
   endomorphisms `admPlaceLeftLie`, and right-exponential differentiation
   `hasDerivAt_smoothCuspForm_archPlace_exp` along arbitrary matrices $X \in M_n(\mathbb{K})$.

## Main declarations

- `exists_uniform_norm_smoothCuspForm_le`, `admBumpSubmodule`, `mem_admBumpSubmodule_iff`,
  `haarWeightEquiv`, `haarWeightEquiv_apply`, `haarWeightEquiv_symm_apply`.
- `AwayMixedSpace`, `AwayMixedMat`, `placeMixedScalarEquiv`, `placeMixedMatEquiv`,
  `admPlaceLeftLie`, `admPlaceLeftLie_apply`, `hasDerivAt_smoothCuspForm_archPlace_exp`.

## Source clarifications

None.
-/

public noncomputable section

open AutomorphicForm
namespace PaperLib
open AutomorphicForm.RankinSelberg
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.ArchSmoothJet
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.CongruenceCompact
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.SmoothConv
open Complex Filter Function IsDedekindDomain Matrix _root_.NumberField Set TopologicalSpace
open MeasureTheory hiding RightCosetQuotient
open Topology TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Matrix.Norms.Operator
open scoped MatrixGroups NNReal _root_.NumberField Pointwise

namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Uniform $L^\infty$ Bound, Admissible Bump Submodule, and Jacobian Equivalence -/

section BumpSubmoduleAndJacobian

/-- Uniform global $L^\infty$ operator-norm bound $\|F_{\psi, K_f}(x)(g)\| \le B_0 \|x\|$ across
all $x \in H$ and $g \in \mathrm{GL}_n(\mathbb{A}_F)$ via `exists_bound_smoothCuspForm` and the
Banach–Steinhaus uniform boundedness principle. -/
theorem exists_uniform_norm_smoothCuspForm_le {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ‖smoothCuspForm ω π ψ Kf x g‖ ≤ B₀ * ‖x‖ := by
  let G := GL (Fin n) (AdeleRing (𝓞 F) F)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hmodel, _⟩ := exists_dense_model_smoothCuspForm hπ
  have hcont_x : ∀ g : G, Continuous (fun x : H ↦ smoothCuspForm ω π ψ Kf x g) :=
    (hmodel hψ hKf).1
  let L : G → (H →L[ℂ] ℂ) := fun g ↦
    { toLinearMap := (LinearMap.proj g).comp (smoothCuspForm ω π ψ Kf)
      cont := hcont_x g }
  have hpt : ∀ x : H, ∃ C : ℝ, ∀ g : G, ‖L g x‖ ≤ C := fun x ↦ by
    obtain ⟨B, _, hB⟩ := exists_bound_smoothCuspForm hπ hψ hKf x
    exact ⟨B, hB⟩
  obtain ⟨C', hC'⟩ := banach_steinhaus hpt
  let B₀ : ℝ := max C' 1
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one (le_max_right C' 1)
  refine ⟨B₀, hB₀_pos, fun x g ↦ ?_⟩
  calc ‖smoothCuspForm ω π ψ Kf x g‖ = ‖L g x‖ := rfl
    _ ≤ ‖L g‖ * ‖x‖ := (L g).le_opNorm x
    _ ≤ B₀ * ‖x‖ :=
        mul_le_mul_of_nonneg_right ((hC' g).trans (le_max_left C' 1)) (norm_nonneg x)

/-- The $\mathbb{C}$-submodule of smooth compactly supported bumps on `ArchMixedMat F n` whose
topological support lies in `archGLLocus F n`. -/
@[expose] def admBumpSubmodule (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    Submodule ℂ (ArchMixedMat F n → ℂ) where
  carrier := {ψ | IsAdmissibleArchBump ψ}
  zero_mem' := isAdmissibleArchBump_iff.mpr ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' {ψ₁ ψ₂} h₁ h₂ := by
    obtain ⟨hc₁, hs₁, hl₁⟩ := isAdmissibleArchBump_iff.mp h₁
    obtain ⟨hc₂, hs₂, hl₂⟩ := isAdmissibleArchBump_iff.mp h₂
    refine isAdmissibleArchBump_iff.mpr ⟨hc₁.add hc₂, hs₁.add hs₂, fun A hA ↦ ?_⟩
    rcases tsupport_add ψ₁ ψ₂ hA with hA₁ | hA₂
    · exact hl₁ A hA₁
    · exact hl₂ A hA₂
  smul_mem' c {ψ} hψ := by
    obtain ⟨hc, hs, hl⟩ := isAdmissibleArchBump_iff.mp hψ
    have hsub : tsupport (c • ψ) ⊆ tsupport ψ := tsupport_smul_subset_right (fun _ ↦ c) ψ
    exact isAdmissibleArchBump_iff.mpr
      ⟨contDiff_const.smul hc,
        IsCompact.of_isClosed_subset hs (isClosed_tsupport _) hsub,
        fun A hA ↦ hl A (hsub hA)⟩

/-- Membership in `admBumpSubmodule F n` is `IsAdmissibleArchBump`. -/
@[simp, grind =]
theorem mem_admBumpSubmodule_iff {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {ψ : ArchMixedMat F n → ℂ} :
    ψ ∈ admBumpSubmodule F n ↔ IsAdmissibleArchBump ψ := Iff.rfl

lemma smoothCuspForm_adm_zero {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    smoothCuspForm ω π (0 : admBumpSubmodule F n).1 Kf x g = 0 := by
  simpa using (smoothCuspForm_bump_smul hπ (0 : ℂ) (admBumpSubmodule F n).zero_mem hKf).2 x g

lemma smoothCuspForm_adm_add {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    (φ₁ φ₂ : admBumpSubmodule F n)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    smoothCuspForm ω π (φ₁ + φ₂).1 Kf x g =
      smoothCuspForm ω π φ₁.1 Kf x g + smoothCuspForm ω π φ₂.1 Kf x g :=
  (smoothCuspForm_bump_add hπ φ₁.2 φ₂.2 hKf).2 x g

lemma smoothCuspForm_adm_smul {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    (c : ℂ) (φ : admBumpSubmodule F n)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    smoothCuspForm ω π (c • φ).1 Kf x g = c * smoothCuspForm ω π φ.1 Kf x g :=
  (smoothCuspForm_bump_smul hπ c φ.2 hKf).2 x g

lemma smoothCuspForm_adm_sum {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    {ι : Type*} (s : Finset ι) (f : ι → admBumpSubmodule F n)
    (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    smoothCuspForm ω π (∑ i ∈ s, f i).1 Kf x g =
      ∑ i ∈ s, smoothCuspForm ω π (f i).1 Kf x g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact smoothCuspForm_adm_zero hπ hKf x g
  | insert a t hat ih =>
      rw [Finset.sum_insert hat, smoothCuspForm_adm_add hπ _ _ hKf, ih, Finset.sum_insert hat]

private lemma leftMulMixedLin_det_mul_inv_of_locus {F : Type*} [Field F] {n : ℕ}
    {A : ArchMixedMat F n} (hA : A ∈ archGLLocus F n) :
    LinearMap.det (leftMulMixedLin A) *
      LinearMap.det (leftMulMixedLin (archInfToMixedMat (archMixedToInfGL A)⁻¹)) = 1 := by
  have hL : leftMulMixedLin A = leftMulMixedLin (archInfToMixedMat (archMixedToInfGL A)) := by
    rw [archInfToMixedMat_archMixedToInfGL hA]
  rw [hL, ← LinearMap.det_comp, leftMulMixedLin_comp, ← archInfToMixedMat_mul, mul_inv_cancel,
    leftMulMixedLin_one, LinearMap.det_id]

lemma leftMulMixedLin_det_ne_zero_of_locus {F : Type*} [Field F] {n : ℕ}
    {A : ArchMixedMat F n} (hA : A ∈ archGLLocus F n) :
    LinearMap.det (leftMulMixedLin A) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (leftMulMixedLin_det_mul_inv_of_locus hA)

lemma abs_det_inv_eq_det_inv_of_locus {F : Type*} [Field F] {n : ℕ}
    {A : ArchMixedMat F n} (hA : A ∈ archGLLocus F n) :
    |LinearMap.det (leftMulMixedLin A)|⁻¹ =
      |LinearMap.det (leftMulMixedLin (archInfToMixedMat (archMixedToInfGL A)⁻¹))| := by
  have hm := congrArg abs (leftMulMixedLin_det_mul_inv_of_locus hA)
  rw [abs_mul, abs_one] at hm
  exact inv_eq_of_mul_eq_one_right hm

lemma contDiffOn_abs_det_leftMulMixedLin {F : Type*} [Field F] [NumberField F] {n : ℕ} :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun A : ArchMixedMat F n ↦ |LinearMap.det (leftMulMixedLin A)|) (archGLLocus F n) := by
  have hsq : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun A : ArchMixedMat F n ↦ (LinearMap.det (leftMulMixedLin A)) ^ 2) (archGLLocus F n) :=
    (contDiff_det_leftMulMixedLin.pow 2).contDiffOn
  have hcd_sqrt : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun A : ArchMixedMat F n ↦ Real.sqrt ((LinearMap.det (leftMulMixedLin A)) ^ 2))
      (archGLLocus F n) :=
    hsq.sqrt fun A hA ↦ pow_ne_zero 2 (leftMulMixedLin_det_ne_zero_of_locus hA)
  exact hcd_sqrt.congr fun A _ ↦ (Real.sqrt_sq_eq_abs _).symm

private lemma contDiff_mul_of_contDiffOn_open {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} (hU : IsOpen U) {s : X → ℂ} (hs : ContDiffOn ℝ (⊤ : ℕ∞) s U)
    {φ : X → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : tsupport φ ⊆ U) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ s x * φ x) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  by_cases hx₀ : x₀ ∈ U
  · exact (hs.contDiffAt (hU.mem_nhds hx₀)).mul hφ.contDiffAt
  · have hnot : x₀ ∉ tsupport φ := fun h ↦ hx₀ (hsupp h)
    have hev : (fun x ↦ s x * φ x) =ᶠ[𝓝 x₀] 0 :=
      Filter.mem_of_superset ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot) fun x hx ↦ by
        change s x * φ x = 0
        rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev

/-- Linear automorphism of `admBumpSubmodule F n` multiplying by $|\det(L_A)|^{-1}$ on
`archGLLocus F n` (and dividing in `.symm`), intertwining additive Haar integration on
`ArchMixedMat F n` with left-invariant Haar integration on $\mathrm{GL}_n(F_\infty)$. -/
@[expose] def haarWeightEquiv {F : Type*} [Field F] [NumberField F] {n : ℕ} :
    admBumpSubmodule F n ≃ₗ[ℂ] admBumpSubmodule F n where
  toFun φ :=
    ⟨fun A ↦ ((|LinearMap.det (leftMulMixedLin A)|⁻¹ : ℝ) : ℂ) * φ.1 A, by
      obtain ⟨hcd, hsupp, hloc⟩ := isAdmissibleArchBump_iff.mp φ.2
      have hloc' : tsupport φ.1 ⊆ archGLLocus F n := fun A hA ↦ mem_archGLLocus_iff.mpr (hloc A hA)
      have hs_real : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun A : ArchMixedMat F n ↦ |LinearMap.det (leftMulMixedLin A)|⁻¹) (archGLLocus F n) :=
        contDiffOn_abs_det_leftMulMixedLin.inv fun A hA ↦
          abs_ne_zero.mpr (leftMulMixedLin_det_ne_zero_of_locus hA)
      have hs_c : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun A : ArchMixedMat F n ↦ ((|LinearMap.det (leftMulMixedLin A)|⁻¹ : ℝ) : ℂ))
          (archGLLocus F n) := Complex.ofRealCLM.contDiff.comp_contDiffOn hs_real
      have hsub : tsupport (fun A ↦ ((|LinearMap.det (leftMulMixedLin A)|⁻¹ : ℝ) : ℂ) * φ.1 A) ⊆
          tsupport φ.1 := closure_mono (support_mul_subset_right _ _)
      exact isAdmissibleArchBump_iff.mpr
        ⟨contDiff_mul_of_contDiffOn_open (isOpen_archGLLocus F n) hs_c hcd hloc',
          IsCompact.of_isClosed_subset hsupp (isClosed_tsupport _) hsub,
          fun A hA ↦ hloc A (hsub hA)⟩⟩
  map_add' φ₁ φ₂ := Subtype.ext <| funext fun A ↦ by
    change _ * (φ₁.1 A + φ₂.1 A) = _ * φ₁.1 A + _ * φ₂.1 A
    ring
  map_smul' c φ := Subtype.ext <| funext fun A ↦ by
    change _ * (c * φ.1 A) = c * (_ * φ.1 A)
    ring
  invFun φ :=
    ⟨fun A ↦ ((|LinearMap.det (leftMulMixedLin A)| : ℝ) : ℂ) * φ.1 A, by
      obtain ⟨hcd, hsupp, hloc⟩ := isAdmissibleArchBump_iff.mp φ.2
      have hloc' : tsupport φ.1 ⊆ archGLLocus F n := fun A hA ↦ mem_archGLLocus_iff.mpr (hloc A hA)
      have hs_c : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun A : ArchMixedMat F n ↦ ((|LinearMap.det (leftMulMixedLin A)| : ℝ) : ℂ))
          (archGLLocus F n) :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_abs_det_leftMulMixedLin
      have hsub : tsupport (fun A ↦ ((|LinearMap.det (leftMulMixedLin A)| : ℝ) : ℂ) * φ.1 A) ⊆
          tsupport φ.1 := closure_mono (support_mul_subset_right _ _)
      exact isAdmissibleArchBump_iff.mpr
        ⟨contDiff_mul_of_contDiffOn_open (isOpen_archGLLocus F n) hs_c hcd hloc',
          IsCompact.of_isClosed_subset hsupp (isClosed_tsupport _) hsub,
          fun A hA ↦ hloc A (hsub hA)⟩⟩
  left_inv φ := Subtype.ext <| funext fun A ↦ by
    by_cases hA : A ∈ tsupport φ.1
    · have hloc : A ∈ archGLLocus F n :=
        mem_archGLLocus_iff.mpr ((isAdmissibleArchBump_iff.mp φ.2).2.2 A hA)
      have hne : |LinearMap.det (leftMulMixedLin A)| ≠ 0 :=
        abs_ne_zero.mpr (leftMulMixedLin_det_ne_zero_of_locus hloc)
      change ((|LinearMap.det (leftMulMixedLin A)| : ℝ) : ℂ) *
        (((|LinearMap.det (leftMulMixedLin A)|⁻¹ : ℝ) : ℂ) * φ.1 A) = φ.1 A
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hne, Complex.ofReal_one, one_mul]
    · have h0 : φ.1 A = 0 := image_eq_zero_of_notMem_tsupport hA
      change _ * (_ * φ.1 A) = φ.1 A
      rw [h0, mul_zero, mul_zero]
  right_inv φ := Subtype.ext <| funext fun A ↦ by
    by_cases hA : A ∈ tsupport φ.1
    · have hloc : A ∈ archGLLocus F n :=
        mem_archGLLocus_iff.mpr ((isAdmissibleArchBump_iff.mp φ.2).2.2 A hA)
      have hne : |LinearMap.det (leftMulMixedLin A)| ≠ 0 :=
        abs_ne_zero.mpr (leftMulMixedLin_det_ne_zero_of_locus hloc)
      change ((|LinearMap.det (leftMulMixedLin A)|⁻¹ : ℝ) : ℂ) *
        (((|LinearMap.det (leftMulMixedLin A)| : ℝ) : ℂ) * φ.1 A) = φ.1 A
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one, one_mul]
    · have h0 : φ.1 A = 0 := image_eq_zero_of_notMem_tsupport hA
      change _ * (_ * φ.1 A) = φ.1 A
      rw [h0, mul_zero, mul_zero]

/-- Pointwise evaluation of `haarWeightEquiv`. -/
@[simp, grind =]
theorem haarWeightEquiv_apply {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (φ : admBumpSubmodule F n) (A : ArchMixedMat F n) :
    (haarWeightEquiv φ).1 A =
      ((|LinearMap.det (leftMulMixedLin A)|⁻¹ : ℝ) : ℂ) * φ.1 A := rfl

/-- Pointwise evaluation of `haarWeightEquiv.symm`. -/
@[simp, grind =]
theorem haarWeightEquiv_symm_apply {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (φ : admBumpSubmodule F n) (A : ArchMixedMat F n) :
    (haarWeightEquiv.symm φ).1 A =
      ((|LinearMap.det (leftMulMixedLin A)| : ℝ) : ℂ) * φ.1 A := rfl

/-- Pure left-translation shift of an admissible archimedean bump by `h_inf`. -/
@[expose] def admPureShift {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (h_inf : GL (Fin n) (InfiniteAdeleRing F)) (φ : admBumpSubmodule F n) :
    admBumpSubmodule F n :=
  ⟨fun A' ↦ φ.1 ((leftMulMixedCLE h_inf).symm A'), by
    obtain ⟨hcd, hsupp, hloc⟩ := isAdmissibleArchBump_iff.mp φ.2
    let e := leftMulMixedCLE h_inf
    have hcl_img : IsClosed (e '' tsupport φ.1) :=
      e.toHomeomorph.isClosedMap (tsupport φ.1) (isClosed_tsupport φ.1)
    have htsupp : tsupport (fun A' ↦ φ.1 (e.symm A')) ⊆ e '' tsupport φ.1 :=
      closure_minimal (fun A' hA' ↦ ⟨e.symm A', subset_tsupport φ.1 hA', e.apply_symm_apply A'⟩)
        hcl_img
    refine isAdmissibleArchBump_iff.mpr ⟨hcd.comp e.symm.contDiff,
      IsCompact.of_isClosed_subset (hsupp.image e.continuous) (isClosed_tsupport _) htsupp,
      fun A' hA' ↦ ?_⟩
    obtain ⟨A, hA, rfl⟩ := htsupp hA'
    have hA_loc : A ∈ archGLLocus F n := mem_archGLLocus_iff.mpr (hloc A hA)
    have heA : e A = archInfToMixedMat (h_inf * archMixedToInfGL A) := by
      rw [leftMulMixedCLE_apply, archInfToMixedMat_mul, archInfToMixedMat_archMixedToInfGL hA_loc]
    rw [heA]
    exact mem_archGLLocus_iff.mp (archInfToMixedMat_mem_locus _)⟩

lemma archShiftBump_haarWeightEquiv {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (h_inf : GL (Fin n) (InfiniteAdeleRing F)) (φ : admBumpSubmodule F n) :
    archShiftBump h_inf (haarWeightEquiv φ).1 = (haarWeightEquiv (admPureShift h_inf φ)).1 := by
  funext A'
  change ((|LinearMap.det (leftMulMixedLin (archInfToMixedMat h_inf⁻¹))| : ℝ) : ℂ) *
      (((|LinearMap.det (leftMulMixedLin ((leftMulMixedCLE h_inf).symm A'))|⁻¹ : ℝ) : ℂ) *
        φ.1 ((leftMulMixedCLE h_inf).symm A')) =
    ((|LinearMap.det (leftMulMixedLin A')|⁻¹ : ℝ) : ℂ) * φ.1 ((leftMulMixedCLE h_inf).symm A')
  by_cases hA' : φ.1 ((leftMulMixedCLE h_inf).symm A') = 0
  · rw [hA', mul_zero, mul_zero, mul_zero]
  · have hdet_mul : LinearMap.det (leftMulMixedLin ((leftMulMixedCLE h_inf).symm A')) =
        LinearMap.det (leftMulMixedLin (archInfToMixedMat h_inf⁻¹)) *
          LinearMap.det (leftMulMixedLin A') := by
      rw [leftMulMixedCLE_symm_apply, ← leftMulMixedLin_comp, LinearMap.det_comp]
    have hdet_h_ne : LinearMap.det (leftMulMixedLin (archInfToMixedMat h_inf⁻¹)) ≠ 0 :=
      leftMulMixedLin_det_ne_zero_of_locus (archInfToMixedMat_mem_locus h_inf⁻¹)
    rw [hdet_mul, abs_mul, mul_inv, Complex.ofReal_mul, ← mul_assoc, ← mul_assoc,
      ← Complex.ofReal_mul, mul_inv_cancel₀ (abs_ne_zero.mpr hdet_h_ne), Complex.ofReal_one,
      one_mul]

end BumpSubmoduleAndJacobian

/-! ### 2. Placewise Slicing, Lie Derivatives, and Right-Exponential Differentiation -/

section PlacewiseLieAndUEA

/-- Scoped `Fintype` instance on real infinite places distinct from $w$. -/
scoped instance instFintypeAwayReal {F : Type*} [Field F] [NumberField F]
    (w : InfinitePlace F) : Fintype {v : InfinitePlace F // v.IsReal ∧ v ≠ w} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Scoped `Fintype` instance on complex infinite places distinct from $w$. -/
scoped instance instFintypeAwayComplex {F : Type*} [Field F] [NumberField F]
    (w : InfinitePlace F) : Fintype {v : InfinitePlace F // v.IsComplex ∧ v ≠ w} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Scoped classical `DecidableEq` instance on `InfinitePlace F`. -/
scoped instance instDecidableEqInfinitePlace {F : Type*} [Field F] :
    DecidableEq (InfinitePlace F) :=
  Classical.typeDecidableEq _

lemma glInfProj_val_apply {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (i j : Fin n) :
    (glInfProj F n g).val i j = (g.val i j).1 := by
  rw [glInfProj_def]
  rfl

lemma glFinProj_val_apply {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (i j : Fin n) :
    (glFinProj F n g).val i j = (g.val i j).2 := by
  rw [glFinProj_def]
  rfl

/-- Away-from-$w$ Euclidean mixed space $\mathbb{R}^{r_1(w)} \times \mathbb{C}^{r_2(w)}$. -/
abbrev AwayMixedSpace (F : Type*) [Field F] (w : InfinitePlace F) : Type _ :=
  ({v : InfinitePlace F // v.IsReal ∧ v ≠ w} → ℝ) ×
    ({v : InfinitePlace F // v.IsComplex ∧ v ≠ w} → ℂ)

/-- Away-from-$w$ archimedean mixed matrix space $M_n(\prod_{v \ne w} F_v)$. -/
abbrev AwayMixedMat (F : Type*) [Field F] (n : ℕ) (w : InfinitePlace F) : Type _ :=
  Fin n → Fin n → AwayMixedSpace F w

private lemma continuous_ringHom_real_eq_algebraMap {𝕂 : Type*} [RCLike 𝕂]
    (f : ℝ →+* 𝕂) (hf : Continuous f) (c : ℝ) :
    f c = algebraMap ℝ 𝕂 c := by
  have hcont_alg : Continuous (algebraMap ℝ 𝕂) :=
    (Algebra.linearMap ℝ 𝕂).continuous_of_finiteDimensional
  have heq : (f : ℝ → 𝕂) = algebraMap ℝ 𝕂 :=
    DenseRange.equalizer Rat.denseRange_cast hf hcont_alg (funext fun q ↦ by simp)
  exact congrFun heq c

/-- Continuous $\mathbb{R}$-linear splitting of `mixedEmbedding.mixedSpace F` into the $w$-factor
$\mathbb{K}$ and `AwayMixedSpace F w`. -/
@[expose] def placeMixedScalarEquiv {F : Type*} [Field F]
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂]
    (e : w.Completion ≃+* 𝕂) (he : Continuous e) (he_symm : Continuous e.symm) :
    mixedEmbedding.mixedSpace F ≃L[ℝ] 𝕂 × AwayMixedSpace F w where
  toFun x :=
    (e ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x w),
      (fun v ↦ x.1 ⟨v.1, v.2.1⟩, fun v ↦ x.2 ⟨v.1, v.2.1⟩))
  map_add' x y := Prod.ext
    (by
      dsimp only [Prod.fst_add]
      rw [map_add, Pi.add_apply, map_add])
    rfl
  map_smul' c x := Prod.ext
    (by
      let toInf := (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
      have hsmul_symm : toInf (c • x) = realToInfAdele F c * toInf x :=
        (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective <| by
          rw [RingEquiv.apply_symm_apply, map_mul, ringEquiv_mixedSpace_realToInfAdele,
            RingEquiv.apply_symm_apply, smul_mul_assoc, one_mul]
      let f_w : ℝ →+* 𝕂 :=
        e.toRingHom.comp ((Pi.evalRingHom _ w).comp (realToInfAdele F))
      have hreal_cont : Continuous (realToInfAdele F) :=
        ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm F).comp
          (continuous_id.smul continuous_const :
            Continuous fun r : ℝ ↦ r • (1 : mixedEmbedding.mixedSpace F))).congr
          fun r ↦ by
            change (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (r • 1) = realToInfAdele F r
            rw [← ringEquiv_mixedSpace_realToInfAdele, RingEquiv.symm_apply_apply]
      have hf_w_cont : Continuous f_w := he.comp ((continuous_apply w).comp hreal_cont)
      have hreal_w : e (realToInfAdele F c w) = algebraMap ℝ 𝕂 c :=
        continuous_ringHom_real_eq_algebraMap f_w hf_w_cont c
      dsimp only [Prod.smul_fst, RingHom.id_apply]
      change e (toInf (c • x) w) = c • e (toInf x w)
      rw [hsmul_symm, Pi.mul_apply, map_mul, hreal_w, ← Algebra.smul_def])
    rfl
  invFun p :=
    InfiniteAdeleRing.ringEquiv_mixedSpace F (Function.update 0 w (e.symm p.1)) +
      (fun v ↦ if hne : v.1 ≠ w then p.2.1 ⟨v.1, v.2, hne⟩ else 0,
       fun v ↦ if hne : v.1 ≠ w then p.2.2 ⟨v.1, v.2, hne⟩ else 0)
  left_inv x := by
    let toInf := (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
    let fromInf := InfiniteAdeleRing.ringEquiv_mixedSpace F
    apply toInf.injective
    funext v
    rw [map_add, Pi.add_apply, RingEquiv.symm_apply_apply]
    let rem : mixedEmbedding.mixedSpace F :=
      (fun u ↦ if u.1 ≠ w then x.1 ⟨u.1, u.2⟩ else 0,
       fun u ↦ if u.1 ≠ w then x.2 ⟨u.1, u.2⟩ else 0)
    change Function.update (0 : InfiniteAdeleRing F) w (e.symm (e (toInf x w))) v +
      toInf rem v = toInf x v
    by_cases hv : v = w
    · subst hv
      rw [Function.update_self, e.symm_apply_apply]
      have hz : toInf rem v = 0 := by
        rcases InfinitePlace.isReal_or_isComplex v with hvr | hvc
        · apply (InfinitePlace.Completion.ringEquivRealOfIsReal hvr).injective
          have hq := congrArg (fun q : mixedEmbedding.mixedSpace F ↦ q.1 ⟨v, hvr⟩)
            (fromInf.apply_symm_apply rem)
          exact (hq.trans (by simp [rem])).trans (map_zero _).symm
        · apply (InfinitePlace.Completion.ringEquivComplexOfIsComplex hvc).injective
          have hq := congrArg (fun q : mixedEmbedding.mixedSpace F ↦ q.2 ⟨v, hvc⟩)
            (fromInf.apply_symm_apply rem)
          exact (hq.trans (by simp [rem])).trans (map_zero _).symm
      rw [hz, add_zero]
    · rw [Function.update_of_ne hv, Pi.zero_apply, zero_add]
      rcases InfinitePlace.isReal_or_isComplex v with hvr | hvc
      · apply (InfinitePlace.Completion.ringEquivRealOfIsReal hvr).injective
        have hq1 := congrArg (fun q : mixedEmbedding.mixedSpace F ↦ q.1 ⟨v, hvr⟩)
          (fromInf.apply_symm_apply rem)
        have hq2 := congrArg (fun q : mixedEmbedding.mixedSpace F ↦ q.1 ⟨v, hvr⟩)
          (fromInf.apply_symm_apply x)
        have hrem_x : rem.1 ⟨v, hvr⟩ = x.1 ⟨v, hvr⟩ := by simp [rem, hv]
        exact hq1.trans (hrem_x.trans hq2.symm)
      · apply (InfinitePlace.Completion.ringEquivComplexOfIsComplex hvc).injective
        have hq1 := congrArg (fun q : mixedEmbedding.mixedSpace F ↦ q.2 ⟨v, hvc⟩)
          (fromInf.apply_symm_apply rem)
        have hq2 := congrArg (fun q : mixedEmbedding.mixedSpace F ↦ q.2 ⟨v, hvc⟩)
          (fromInf.apply_symm_apply x)
        have hrem_x : rem.2 ⟨v, hvc⟩ = x.2 ⟨v, hvc⟩ := by simp [rem, hv]
        exact hq1.trans (hrem_x.trans hq2.symm)
  right_inv p := by
    let toInf := (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
    let fromInf := InfiniteAdeleRing.ringEquiv_mixedSpace F
    let rem : mixedEmbedding.mixedSpace F :=
      (fun v ↦ if hne : v.1 ≠ w then p.2.1 ⟨v.1, v.2, hne⟩ else 0,
       fun v ↦ if hne : v.1 ≠ w then p.2.2 ⟨v.1, v.2, hne⟩ else 0)
    have hrem_w : toInf rem w = 0 := by
      rcases InfinitePlace.isReal_or_isComplex w with hwr | hwc
      · apply (InfinitePlace.Completion.ringEquivRealOfIsReal hwr).injective
        have hq := congrArg (fun q : mixedEmbedding.mixedSpace F ↦ q.1 ⟨w, hwr⟩)
          (fromInf.apply_symm_apply rem)
        exact (hq.trans (by simp [rem])).trans (map_zero _).symm
      · apply (InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc).injective
        have hq := congrArg (fun q : mixedEmbedding.mixedSpace F ↦ q.2 ⟨w, hwc⟩)
          (fromInf.apply_symm_apply rem)
        exact (hq.trans (by simp [rem])).trans (map_zero _).symm
    refine Prod.ext ?_ (Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_))
    · change e (toInf (fromInf (Function.update 0 w (e.symm p.1)) + rem) w) = p.1
      rw [map_add, Pi.add_apply, RingEquiv.symm_apply_apply, Function.update_self,
        hrem_w, add_zero, e.apply_symm_apply]
    · change (fromInf (Function.update 0 w (e.symm p.1)) + rem).1 ⟨v.1, v.2.1⟩ = p.2.1 v
      have h0 : (fromInf (Function.update 0 w (e.symm p.1))).1 ⟨v.1, v.2.1⟩ = 0 := by
        change InfinitePlace.Completion.ringEquivRealOfIsReal v.2.1
          (Function.update (0 : InfiniteAdeleRing F) w (e.symm p.1) v.1) = 0
        rw [Function.update_of_ne v.2.2, Pi.zero_apply, map_zero]
      change (fromInf (Function.update 0 w (e.symm p.1))).1 ⟨v.1, v.2.1⟩ +
        rem.1 ⟨v.1, v.2.1⟩ = p.2.1 v
      rw [h0, zero_add]
      simp [rem, v.2.2]
    · change (fromInf (Function.update 0 w (e.symm p.1)) + rem).2 ⟨v.1, v.2.1⟩ = p.2.2 v
      have h0 : (fromInf (Function.update 0 w (e.symm p.1))).2 ⟨v.1, v.2.1⟩ = 0 := by
        change InfinitePlace.Completion.ringEquivComplexOfIsComplex v.2.1
          (Function.update (0 : InfiniteAdeleRing F) w (e.symm p.1) v.1) = 0
        rw [Function.update_of_ne v.2.2, Pi.zero_apply, map_zero]
      change (fromInf (Function.update 0 w (e.symm p.1))).2 ⟨v.1, v.2.1⟩ +
        rem.2 ⟨v.1, v.2.1⟩ = p.2.2 v
      rw [h0, zero_add]
      simp [rem, v.2.2]
  continuous_toFun :=
    (he.comp ((continuous_apply w).comp
      (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm F))).prodMk
      ((continuous_pi fun v ↦
          (continuous_apply (⟨v.1, v.2.1⟩ : {u : InfinitePlace F // u.IsReal})).comp
            continuous_fst).prodMk
        (continuous_pi fun v ↦
          (continuous_apply (⟨v.1, v.2.1⟩ : {u : InfinitePlace F // u.IsComplex})).comp
            continuous_snd))
  continuous_invFun := by
    refine Continuous.add
      ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace F).comp (continuous_pi fun v ↦ ?_))
      (Continuous.prodMk (continuous_pi fun v ↦ ?_) (continuous_pi fun v ↦ ?_))
    · by_cases hv : v = w
      · subst hv
        exact (he_symm.comp continuous_fst).congr
          fun p ↦ (Function.update_self v (e.symm p.1) 0).symm
      · exact continuous_const.congr fun p ↦ (Function.update_of_ne hv (e.symm p.1) 0).symm
    · by_cases hne : v.1 ≠ w
      · exact ((continuous_apply (⟨v.1, v.2, hne⟩ :
          {u : InfinitePlace F // u.IsReal ∧ u ≠ w})).comp
          (continuous_fst.comp continuous_snd)).congr fun p ↦ by simp [hne]
      · exact (continuous_const (y := (0 : ℝ))).congr fun p ↦ by simp [hne]
    · by_cases hne : v.1 ≠ w
      · exact ((continuous_apply (⟨v.1, v.2, hne⟩ :
          {u : InfinitePlace F // u.IsComplex ∧ u ≠ w})).comp
          (continuous_snd.comp continuous_snd)).congr fun p ↦ by simp [hne]
      · exact (continuous_const (y := (0 : ℂ))).congr fun p ↦ by simp [hne]

/-- Continuous $\mathbb{R}$-linear splitting of `ArchMixedMat F n` into $M_n(\mathbb{K})$ at place
$w$ and `AwayMixedMat F n w`. -/
@[expose] def placeMixedMatEquiv {F : Type*} [Field F] (n : ℕ)
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂]
    (e : w.Completion ≃+* 𝕂) (he : Continuous e) (he_symm : Continuous e.symm) :
    ArchMixedMat F n ≃L[ℝ] Matrix (Fin n) (Fin n) 𝕂 × AwayMixedMat F n w where
  toFun A :=
    (Matrix.of fun i j ↦ (placeMixedScalarEquiv e he he_symm (A i j)).1,
      fun i j ↦ (placeMixedScalarEquiv e he he_symm (A i j)).2)
  map_add' A₁ A₂ := Prod.ext
    (Matrix.ext fun i j ↦
      congrArg Prod.fst ((placeMixedScalarEquiv e he he_symm).map_add (A₁ i j) (A₂ i j)))
    (funext fun i ↦ funext fun j ↦
      congrArg Prod.snd ((placeMixedScalarEquiv e he he_symm).map_add (A₁ i j) (A₂ i j)))
  map_smul' c A := Prod.ext
    (Matrix.ext fun i j ↦
      congrArg Prod.fst ((placeMixedScalarEquiv e he he_symm).map_smul c (A i j)))
    (funext fun i ↦ funext fun j ↦
      congrArg Prod.snd ((placeMixedScalarEquiv e he he_symm).map_smul c (A i j)))
  invFun p i j := (placeMixedScalarEquiv e he he_symm).symm (p.1 i j, p.2 i j)
  left_inv A := funext fun i ↦ funext fun j ↦
    (placeMixedScalarEquiv e he he_symm).symm_apply_apply (A i j)
  right_inv p := Prod.ext
    (Matrix.ext fun i j ↦
      congrArg Prod.fst ((placeMixedScalarEquiv e he he_symm).apply_symm_apply (p.1 i j, p.2 i j)))
    (funext fun i ↦ funext fun j ↦
      congrArg Prod.snd ((placeMixedScalarEquiv e he he_symm).apply_symm_apply (p.1 i j, p.2 i j)))
  continuous_toFun :=
    (continuous_matrix fun i j ↦
      continuous_fst.comp ((placeMixedScalarEquiv e he he_symm).continuous.comp
        ((continuous_apply j).comp (continuous_apply i)))).prodMk
      (continuous_pi fun i ↦ continuous_pi fun j ↦
        continuous_snd.comp ((placeMixedScalarEquiv e he he_symm).continuous.comp
          ((continuous_apply j).comp (continuous_apply i))))
  continuous_invFun :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (placeMixedScalarEquiv e he he_symm).symm.continuous.comp
        ((continuous_fst.matrix_elem i j).prodMk
          ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd)))

lemma placeMixedMatEquiv_fst_apply {F : Type*} [Field F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂]
    {e : w.Completion ≃+* 𝕂} (he : Continuous e) (he_symm : Continuous e.symm)
    (A : ArchMixedMat F n) (i j : Fin n) :
    (placeMixedMatEquiv n e he he_symm A).1 i j =
      e ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (A i j) w) := rfl

lemma placeMixedMatEquiv_snd_apply {F : Type*} [Field F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂]
    {e : w.Completion ≃+* 𝕂} (he : Continuous e) (he_symm : Continuous e.symm)
    (A : ArchMixedMat F n) (i j : Fin n) :
    (placeMixedMatEquiv n e he he_symm A).2 i j =
      (fun v ↦ (A i j).1 ⟨v.1, v.2.1⟩, fun v ↦ (A i j).2 ⟨v.1, v.2.1⟩) := rfl

private lemma placeMixedMatEquiv_leftMul_archPlaceIsoGLEmb {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂]
    {e : w.Completion ≃+* 𝕂} (he : Continuous e) (he_symm : Continuous e.symm)
    (u : GL (Fin n) 𝕂) (A : ArchMixedMat F n) :
    placeMixedMatEquiv n e he he_symm
      (leftMulMixedCLE (glInfProj F n (archPlaceIsoGLEmb e u)) A) =
      (u.val * (placeMixedMatEquiv n e he he_symm A).1,
        (placeMixedMatEquiv n e he he_symm A).2) := by
  have hproj_w : ∀ v : InfinitePlace F, ∀ i j : Fin n,
      (glInfProj F n (archPlaceIsoGLEmb e u)).val i j v =
        if hv : v = w then hv ▸ e.symm (u.val i j)
        else (1 : Matrix (Fin n) (Fin n) v.Completion) i j := fun v i j ↦ by
    have h1 : (glInfProj F n (archPlaceIsoGLEmb e u)).val i j v =
        ((archPlaceIsoGLEmb e u).val i j).1 v :=
      congrFun (glInfProj_val_apply (archPlaceIsoGLEmb e u) i j) v
    rw [h1]
    by_cases hv : v = w
    · subst hv
      simp only [↓reduceDIte]
      rw [archPlaceIsoGLEmb_apply, ← glProjCompletion_val_apply,
        glProjCompletion_archPlaceGLEmb]
      rfl
    · simp only [hv, ↓reduceDIte]
      rw [archPlaceIsoGLEmb_apply,
        ← awayPlaceGLProj_fst_val_apply F n w _ ⟨v, hv⟩,
        awayPlaceGLProj_archPlaceGLEmb]
      rfl
  have hmul_inf : ∀ i j : Fin n,
      (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
        (leftMulMixedCLE (glInfProj F n (archPlaceIsoGLEmb e u)) A i j) =
        ((glInfProj F n (archPlaceIsoGLEmb e u)).val *
          Matrix.of (fun a b ↦ (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (A a b))) i j :=
    fun i j ↦ by
      rw [leftMulMixedCLE_apply, mixedMatMul_apply, map_sum, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul, archInfToMixedMat_apply, RingEquiv.symm_apply_apply]
      rfl
  refine Prod.ext (Matrix.ext fun i j ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
  · rw [placeMixedMatEquiv_fst_apply, hmul_inf i j]
    change e ((∑ l : Fin n, (glInfProj F n (archPlaceIsoGLEmb e u)).val i l *
        (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (A l j)) w) =
      ∑ l : Fin n, u.val i l * (placeMixedMatEquiv n e he he_symm A).1 l j
    rw [Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Pi.mul_apply, map_mul, hproj_w w i l]
    simp only [↓reduceDIte, e.apply_symm_apply, placeMixedMatEquiv_fst_apply]
  · rw [placeMixedMatEquiv_snd_apply, placeMixedMatEquiv_snd_apply]
    have hoff_eq : ∀ v : InfinitePlace F, v ≠ w →
        (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
          (leftMulMixedCLE (glInfProj F n (archPlaceIsoGLEmb e u)) A i j) v =
          (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (A i j) v := fun v hv ↦ by
      rw [hmul_inf i j]
      change (∑ l : Fin n, (glInfProj F n (archPlaceIsoGLEmb e u)).val i l *
          (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (A l j)) v = _
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · rw [Pi.mul_apply, hproj_w v i i]
        simp [hv]
      · intro l _ hli
        rw [Pi.mul_apply, hproj_w v i l]
        simp [hv, Matrix.one_apply_ne hli.symm]
      · exact fun h ↦ False.elim (h (Finset.mem_univ i))
    refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_)
    · have hL := congrArg (fun q : mixedEmbedding.mixedSpace F ↦ q.1 ⟨v.1, v.2.1⟩)
        ((InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply
          (leftMulMixedCLE (glInfProj F n (archPlaceIsoGLEmb e u)) A i j))
      have hR := congrArg (fun q : mixedEmbedding.mixedSpace F ↦ q.1 ⟨v.1, v.2.1⟩)
        ((InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply (A i j))
      have hM : InfinitePlace.Completion.ringEquivRealOfIsReal v.2.1
          ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
            (leftMulMixedCLE (glInfProj F n (archPlaceIsoGLEmb e u)) A i j) v.1) =
          InfinitePlace.Completion.ringEquivRealOfIsReal v.2.1
            ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (A i j) v.1) :=
        congrArg _ (hoff_eq v.1 v.2.2)
      exact hL.symm.trans (hM.trans hR)
    · have hL := congrArg (fun q : mixedEmbedding.mixedSpace F ↦ q.2 ⟨v.1, v.2.1⟩)
        ((InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply
          (leftMulMixedCLE (glInfProj F n (archPlaceIsoGLEmb e u)) A i j))
      have hR := congrArg (fun q : mixedEmbedding.mixedSpace F ↦ q.2 ⟨v.1, v.2.1⟩)
        ((InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply (A i j))
      have hM : InfinitePlace.Completion.ringEquivComplexOfIsComplex v.2.1
          ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
            (leftMulMixedCLE (glInfProj F n (archPlaceIsoGLEmb e u)) A i j) v.1) =
          InfinitePlace.Completion.ringEquivComplexOfIsComplex v.2.1
            ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (A i j) v.1) :=
        congrArg _ (hoff_eq v.1 v.2.2)
      exact hL.symm.trans (hM.trans hR)

/-- Matrix component at an infinite place `v ≠ w` extracted from an away-from-`w` mixed matrix. -/
@[expose] def awayMatAt {F : Type*} [Field F] {n : ℕ} {w : InfinitePlace F}
    (v : {v : InfinitePlace F // v ≠ w}) (B : AwayMixedMat F n w) :
    Matrix (Fin n) (Fin n) v.1.Completion :=
  Matrix.of fun i j ↦
    have := Classical.propDecidable v.1.IsReal
    if hvr : v.1.IsReal then
      (InfinitePlace.Completion.ringEquivRealOfIsReal hvr).symm ((B i j).1 ⟨v.1, hvr, v.2⟩)
    else
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hvr)).symm
        ((B i j).2 ⟨v.1, NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hvr, v.2⟩)

/-- Entrywise evaluation of `awayMatAt`. -/
theorem awayMatAt_apply {F : Type*} [Field F] {n : ℕ} {w : InfinitePlace F}
    (v : {v : InfinitePlace F // v ≠ w}) (B : AwayMixedMat F n w) (i j : Fin n) :
    awayMatAt v B i j =
      (have := Classical.propDecidable v.1.IsReal
       if hvr : v.1.IsReal then
         (InfinitePlace.Completion.ringEquivRealOfIsReal hvr).symm ((B i j).1 ⟨v.1, hvr, v.2⟩)
       else
         (InfinitePlace.Completion.ringEquivComplexOfIsComplex
           (NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hvr)).symm
           ((B i j).2 ⟨v.1, NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hvr, v.2⟩)) :=
  rfl

/-- Invertible locus of away-from-`w` mixed matrices at all infinite places `v ≠ w`. -/
@[expose] def awayGLLocus (F : Type*) [Field F] (n : ℕ) (w : InfinitePlace F) :
    Set (AwayMixedMat F n w) :=
  {B | ∀ v : {v : InfinitePlace F // v ≠ w}, IsUnit (awayMatAt v B)}

private lemma awayMatAt_snd_placeMixedMatEquiv {F : Type*} [Field F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂]
    {e : w.Completion ≃+* 𝕂} (he : Continuous e) (he_symm : Continuous e.symm)
    (A : ArchMixedMat F n) (v : {v : InfinitePlace F // v ≠ w}) :
    awayMatAt v (placeMixedMatEquiv n e he he_symm A).2 =
      Matrix.of fun i j ↦ (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (A i j) v.1 := by
  classical
  refine Matrix.ext fun i j ↦ ?_
  dsimp only [awayMatAt, Matrix.of_apply]
  rw [placeMixedMatEquiv_snd_apply]
  by_cases hvr : v.1.IsReal
  · simp only [hvr, ↓reduceDIte]
    apply (InfinitePlace.Completion.ringEquivRealOfIsReal hvr).injective
    rw [RingEquiv.apply_symm_apply]
    exact congrArg (fun q : mixedEmbedding.mixedSpace F ↦ q.1 ⟨v.1, hvr⟩)
      ((InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply (A i j)).symm
  · simp only [hvr, ↓reduceDIte]
    have hvc := NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hvr
    apply (InfinitePlace.Completion.ringEquivComplexOfIsComplex hvc).injective
    rw [RingEquiv.apply_symm_apply]
    exact congrArg (fun q : mixedEmbedding.mixedSpace F ↦ q.2 ⟨v.1, hvc⟩)
      ((InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply (A i j)).symm

lemma archGLLocus_iff_placeMixedMatEquiv {F : Type*} [Field F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂]
    {e : w.Completion ≃+* 𝕂} (he : Continuous e) (he_symm : Continuous e.symm)
    (A : ArchMixedMat F n) :
    A ∈ archGLLocus F n ↔
      IsUnit (placeMixedMatEquiv n e he he_symm A).1 ∧
        (placeMixedMatEquiv n e he he_symm A).2 ∈ awayGLLocus F n w := by
  let M_inf : Matrix (Fin n) (Fin n) (InfiniteAdeleRing F) :=
    Matrix.of fun i j ↦ (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (A i j)
  rw [mem_archGLLocus_iff, ← Matrix.isUnit_iff_isUnit_det]
  have hpi : IsUnit M_inf ↔ ∀ v : InfinitePlace F,
      IsUnit (M_inf.map (Pi.evalRingHom (fun u : InfinitePlace F ↦ u.Completion) v)) := by
    simp only [Matrix.isUnit_iff_isUnit_det]
    have hdet_v : ∀ v : InfinitePlace F,
        (M_inf.map (Pi.evalRingHom (fun u : InfinitePlace F ↦ u.Completion) v)).det =
          M_inf.det v := fun v ↦
      (RingHom.map_det (Pi.evalRingHom (fun u : InfinitePlace F ↦ u.Completion) v) M_inf).symm
    simp_rw [hdet_v]
    exact Pi.isUnit_iff
  rw [hpi]
  refine ⟨fun hall ↦ ⟨?_, fun v ↦ ?_⟩, fun ⟨hw, haway⟩ v ↦ ?_⟩
  · have hw := hall w
    have hmap : (placeMixedMatEquiv n e he he_symm A).1 =
        (M_inf.map (Pi.evalRingHom _ w)).map e.toRingHom :=
      Matrix.ext fun i j ↦ placeMixedMatEquiv_fst_apply he he_symm A i j
    have hd : ((M_inf.map (Pi.evalRingHom (fun u : InfinitePlace F ↦ u.Completion) w)).map
        e.toRingHom).det =
        e.toRingHom (M_inf.map (Pi.evalRingHom (fun u : InfinitePlace F ↦ u.Completion) w)).det :=
      (RingHom.map_det e.toRingHom _).symm
    rw [hmap, Matrix.isUnit_iff_isUnit_det, hd]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hw).map e.toRingHom
  · rw [awayMatAt_snd_placeMixedMatEquiv he he_symm A v]
    exact hall v.1
  · by_cases hv : v = w
    · subst hv
      rw [Matrix.isUnit_iff_isUnit_det]
      have hmap : M_inf.map (Pi.evalRingHom _ v) =
          (placeMixedMatEquiv n e he he_symm A).1.map e.symm.toRingHom :=
        Matrix.ext fun i j ↦ by
          rw [Matrix.map_apply, Matrix.map_apply, placeMixedMatEquiv_fst_apply]
          exact (e.symm_apply_apply _).symm
      have hd : ((placeMixedMatEquiv n e he he_symm A).1.map e.symm.toRingHom).det =
          e.symm.toRingHom (placeMixedMatEquiv n e he he_symm A).1.det :=
        (RingHom.map_det e.symm.toRingHom _).symm
      rw [hmap, hd]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hw).map e.symm.toRingHom
    · have ha := haway ⟨v, hv⟩
      rwa [awayMatAt_snd_placeMixedMatEquiv he he_symm A ⟨v, hv⟩] at ha

lemma isOpen_awayGLLocus {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (w : InfinitePlace F) : IsOpen (awayGLLocus F n w) := by
  rcases InfinitePlace.isReal_or_isComplex w with hwr | hwc
  · let eqv := placeMixedMatEquiv n (InfinitePlace.Completion.ringEquivRealOfIsReal hwr)
      (InfinitePlace.Completion.isometryEquivRealOfIsReal hwr).continuous
      (InfinitePlace.Completion.isometryEquivRealOfIsReal hwr).symm.continuous
    let ins : AwayMixedMat F n w → ArchMixedMat F n := fun B ↦ eqv.symm (1, B)
    have hpre : awayGLLocus F n w = ins ⁻¹' archGLLocus F n := Set.ext fun B ↦ by
      rw [Set.mem_preimage, archGLLocus_iff_placeMixedMatEquiv
        (InfinitePlace.Completion.isometryEquivRealOfIsReal hwr).continuous
        (InfinitePlace.Completion.isometryEquivRealOfIsReal hwr).symm.continuous]
      simp [ins, eqv, isUnit_one]
    rw [hpre]
    exact (isOpen_archGLLocus F n).preimage
      (eqv.symm.continuous.comp (continuous_const.prodMk continuous_id))
  · let eqv := placeMixedMatEquiv n (InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc)
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc).continuous
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc).symm.continuous
    let ins : AwayMixedMat F n w → ArchMixedMat F n := fun B ↦ eqv.symm (1, B)
    have hpre : awayGLLocus F n w = ins ⁻¹' archGLLocus F n := Set.ext fun B ↦ by
      rw [Set.mem_preimage, archGLLocus_iff_placeMixedMatEquiv
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc).continuous
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc).symm.continuous]
      simp [ins, eqv, isUnit_one]
    rw [hpre]
    exact (isOpen_archGLLocus F n).preimage
      (eqv.symm.continuous.comp (continuous_const.prodMk continuous_id))

/-- Place-`w` slice of an admissible archimedean bump `φ` at fixed away-from-`w` matrix `B`. -/
@[expose] def sliceSmoothUGL {F : Type*} [Field F] [NumberField F] {n : ℕ} {w : InfinitePlace F}
    {𝕂 : Type*} [RCLike 𝕂] {e : w.Completion ≃+* 𝕂}
    (he : Continuous e) (he_symm : Continuous e.symm)
    (B : AwayMixedMat F n w) (φ : admBumpSubmodule F n) : smoothUGLSubmodule 𝕂 n :=
  ⟨fun M ↦ φ.1 ((placeMixedMatEquiv n e he he_symm).symm (M, B)), by
    obtain ⟨hcd, hsupp, hloc⟩ := isAdmissibleArchBump_iff.mp φ.2
    let eqv := placeMixedMatEquiv n e he he_symm
    let ins : Matrix (Fin n) (Fin n) 𝕂 → ArchMixedMat F n := fun M ↦ eqv.symm (M, B)
    have hins_cd : ContDiff ℝ (⊤ : ℕ∞) ins :=
      eqv.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)
    have hsub_pre : tsupport (φ.1 ∘ ins) ⊆ ins ⁻¹' tsupport φ.1 :=
      tsupport_comp_subset_preimage φ.1 hins_cd.continuous
    have hsub_fst : ins ⁻¹' tsupport φ.1 ⊆ Prod.fst '' (eqv '' tsupport φ.1) :=
      fun M hM ↦ ⟨(M, B), ⟨ins M, hM, eqv.apply_symm_apply (M, B)⟩, rfl⟩
    have hcomp_fst : IsCompact (Prod.fst '' (eqv '' tsupport φ.1)) :=
      (hsupp.image eqv.continuous).image continuous_fst
    refine ⟨hcd.comp hins_cd,
      IsCompact.of_isClosed_subset hcomp_fst (isClosed_tsupport _) (hsub_pre.trans hsub_fst),
      fun M hM ↦ ?_⟩
    have hloc_ins : ins M ∈ archGLLocus F n := mem_archGLLocus_iff.mpr (hloc _ (hsub_pre hM))
    have hu := (archGLLocus_iff_placeMixedMatEquiv he he_symm (ins M)).mp hloc_ins
    have hfst : (eqv (ins M)).1 = M := congrArg Prod.fst (eqv.apply_symm_apply (M, B))
    exact hfst ▸ hu.1⟩

/-- Pointwise evaluation of `sliceSmoothUGL`. -/
theorem sliceSmoothUGL_apply {F : Type*} [Field F] [NumberField F] {n : ℕ} {w : InfinitePlace F}
    {𝕂 : Type*} [RCLike 𝕂] {e : w.Completion ≃+* 𝕂}
    (he : Continuous e) (he_symm : Continuous e.symm)
    (B : AwayMixedMat F n w) (φ : admBumpSubmodule F n) (M : Matrix (Fin n) (Fin n) 𝕂) :
    (sliceSmoothUGL he he_symm B φ).1 M =
      φ.1 ((placeMixedMatEquiv n e he he_symm).symm (M, B)) := rfl

/-- Placewise left-invariant Lie derivative $(L_{e, X} \varphi)(M_w, B) = -D_{M_w}\varphi(X M_w, B)$
acting as a $\mathbb{C}$-linear endomorphism of `admBumpSubmodule F n`. -/
@[expose] def admPlaceLeftLie {F : Type*} [Field F] [NumberField F] {n : ℕ} {w : InfinitePlace F}
    {𝕂 : Type*} [RCLike 𝕂] (e : w.Completion ≃+* 𝕂)
    (he : Continuous e) (he_symm : Continuous e.symm)
    (X : Matrix (Fin n) (Fin n) 𝕂) : Module.End ℂ (admBumpSubmodule F n) where
  toFun φ :=
    ⟨fun A ↦ -fderiv ℝ φ.1 A ((placeMixedMatEquiv n e he he_symm).symm
        (X * (placeMixedMatEquiv n e he he_symm A).1, 0)), by
      obtain ⟨hcd, hsupp, hloc⟩ := isAdmissibleArchBump_iff.mp φ.2
      let eqv := placeMixedMatEquiv n e he he_symm
      let dirCLM : ArchMixedMat F n →L[ℝ] ArchMixedMat F n :=
        eqv.symm.toContinuousLinearMap.comp
          (((matLeftMulCLM X).comp (ContinuousLinearMap.fst ℝ _ _)).prod
            (0 : _ →L[ℝ] AwayMixedMat F n w) |>.comp eqv.toContinuousLinearMap)
      have hcd' : ContDiff ℝ (⊤ : ℕ∞) (fun A ↦ -fderiv ℝ φ.1 A (dirCLM A)) :=
        (contDiff_apply_clm_dir hcd dirCLM).neg
      have hsub : tsupport (fun A ↦ -fderiv ℝ φ.1 A (dirCLM A)) ⊆ tsupport φ.1 := by
        refine closure_minimal (fun A hA ↦ ?_) (isClosed_tsupport φ.1)
        by_contra hnot
        have hev0 : φ.1 =ᶠ[𝓝 A] 0 :=
          Filter.mem_of_superset ((isClosed_tsupport φ.1).isOpen_compl.mem_nhds hnot) fun B hB ↦
            image_eq_zero_of_notMem_tsupport hB
        have hfd0 : fderiv ℝ φ.1 A = 0 :=
          ((hasFDerivAt_const (0 : ℂ) A).congr_of_eventuallyEq hev0).fderiv
        exact hA (by simp [hfd0])
      exact isAdmissibleArchBump_iff.mpr
        ⟨hcd', IsCompact.of_isClosed_subset hsupp (isClosed_tsupport _) hsub,
          fun A hA ↦ hloc A (hsub hA)⟩⟩
  map_add' φ₁ φ₂ := Subtype.ext <| funext fun A ↦ by
    have hd₁ : DifferentiableAt ℝ φ₁.1 A :=
      (isAdmissibleArchBump_iff.mp φ₁.2).1.contDiffAt.differentiableAt (by simp)
    have hd₂ : DifferentiableAt ℝ φ₂.1 A :=
      (isAdmissibleArchBump_iff.mp φ₂.2).1.contDiffAt.differentiableAt (by simp)
    change -fderiv ℝ (φ₁.1 + φ₂.1) A _ = -fderiv ℝ φ₁.1 A _ + -fderiv ℝ φ₂.1 A _
    rw [fderiv_add hd₁ hd₂, add_apply, neg_add]
  map_smul' c φ := Subtype.ext <| funext fun A ↦ by
    have hd : DifferentiableAt ℝ φ.1 A :=
      (isAdmissibleArchBump_iff.mp φ.2).1.contDiffAt.differentiableAt (by simp)
    change -fderiv ℝ (c • φ.1) A _ = c • (-fderiv ℝ φ.1 A _)
    rw [fderiv_const_smul hd, smul_apply, smul_neg]

/-- Pointwise evaluation of `admPlaceLeftLie`. -/
@[simp, grind =]
theorem admPlaceLeftLie_apply {F : Type*} [Field F] [NumberField F] {n : ℕ} {w : InfinitePlace F}
    {𝕂 : Type*} [RCLike 𝕂] (e : w.Completion ≃+* 𝕂)
    (he : Continuous e) (he_symm : Continuous e.symm)
    (X : Matrix (Fin n) (Fin n) 𝕂) (φ : admBumpSubmodule F n) (A : ArchMixedMat F n) :
    (admPlaceLeftLie e he he_symm X φ).1 A =
      -fderiv ℝ φ.1 A ((placeMixedMatEquiv n e he he_symm).symm
        (X * (placeMixedMatEquiv n e he he_symm A).1, 0)) := rfl

lemma sliceSmoothUGL_admPlaceLeftLie {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂]
    {e : w.Completion ≃+* 𝕂} (he : Continuous e) (he_symm : Continuous e.symm)
    (B : AwayMixedMat F n w) (X : Matrix (Fin n) (Fin n) 𝕂) (φ : admBumpSubmodule F n) :
    sliceSmoothUGL he he_symm B (admPlaceLeftLie e he he_symm X φ) =
      matLeftLieEnd X (sliceSmoothUGL he he_symm B φ) := by
  ext M
  let eqv := placeMixedMatEquiv n e he he_symm
  let A := eqv.symm (M, B)
  have hφ_diff : DifferentiableAt ℝ φ.1 A :=
    (isAdmissibleArchBump_iff.mp φ.2).1.contDiffAt.differentiableAt (by simp)
  let insCLM : Matrix (Fin n) (Fin n) 𝕂 →L[ℝ] ArchMixedMat F n :=
    eqv.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)
  have hins_fderiv : ∀ M₀ : Matrix (Fin n) (Fin n) 𝕂,
      HasFDerivAt (fun M' ↦ eqv.symm (M', B)) insCLM M₀ := fun M₀ ↦
    eqv.symm.hasFDerivAt.comp M₀ ((hasFDerivAt_id M₀).prodMk (hasFDerivAt_const B M₀))
  have hcomp_fd : HasFDerivAt (fun M' ↦ φ.1 (eqv.symm (M', B)))
      ((fderiv ℝ φ.1 A).comp insCLM) M := hφ_diff.hasFDerivAt.comp M (hins_fderiv M)
  rw [matLeftLieEnd_apply, sliceSmoothUGL_apply]
  change (admPlaceLeftLie e he he_symm X φ).1 A =
    matLeftLieDeriv X (fun M' ↦ φ.1 (eqv.symm (M', B))) M
  rw [admPlaceLeftLie_apply, matLeftLieDeriv_apply]
  have hfd_eq : fderiv ℝ (fun M' ↦ φ.1 (eqv.symm (M', B))) M =
      (fderiv ℝ φ.1 A).comp insCLM := hcomp_fd.fderiv
  rw [hfd_eq, ContinuousLinearMap.comp_apply]
  have heqvA : (placeMixedMatEquiv n e he he_symm A).1 = M := by simp [A, eqv]
  rw [heqvA]
  rfl

lemma admPlaceLeftLie_commutator {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂]
    {e : w.Completion ≃+* 𝕂} (he : Continuous e) (he_symm : Continuous e.symm)
    (X Y : Matrix (Fin n) (Fin n) 𝕂) :
    admPlaceLeftLie e he he_symm X * admPlaceLeftLie e he he_symm Y -
      admPlaceLeftLie e he he_symm Y * admPlaceLeftLie e he he_symm X =
      admPlaceLeftLie e he he_symm (X * Y - Y * X) := by
  apply LinearMap.ext fun φ ↦ Subtype.ext <| funext fun A ↦ ?_
  let eqv := placeMixedMatEquiv n e he he_symm
  have hA : A = eqv.symm (eqv A) := (eqv.symm_apply_apply A).symm
  have hcomm := congrArg (fun L : Module.End ℂ (smoothUGLSubmodule 𝕂 n) ↦
    (L (sliceSmoothUGL he he_symm (eqv A).2 φ)).1 (eqv A).1) (matLeftLieEnd_commutator X Y)
  simp only [LinearMap.sub_apply, Module.End.mul_eq_comp, LinearMap.comp_apply,
    Submodule.coe_sub, Pi.sub_apply, ← sliceSmoothUGL_admPlaceLeftLie] at hcomm
  change (admPlaceLeftLie e he he_symm X (admPlaceLeftLie e he he_symm Y φ)).1 A -
      (admPlaceLeftLie e he he_symm Y (admPlaceLeftLie e he he_symm X φ)).1 A =
    (admPlaceLeftLie e he he_symm (X * Y - Y * X) φ).1 A
  conv_lhs => rw [hA]
  conv_rhs => rw [hA]
  exact hcomm

lemma admPlaceLeftLie_add {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂]
    {e : w.Completion ≃+* 𝕂} (he : Continuous e) (he_symm : Continuous e.symm)
    (X Y : Matrix (Fin n) (Fin n) 𝕂) :
    admPlaceLeftLie e he he_symm (X + Y) =
      admPlaceLeftLie e he he_symm X + admPlaceLeftLie e he he_symm Y := by
  apply LinearMap.ext fun φ ↦ Subtype.ext <| funext fun A ↦ ?_
  let eqv := placeMixedMatEquiv n e he he_symm
  rw [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply,
    admPlaceLeftLie_apply, admPlaceLeftLie_apply, admPlaceLeftLie_apply]
  have hdir : eqv.symm ((X + Y) * (eqv A).1, 0) =
      eqv.symm (X * (eqv A).1, 0) + eqv.symm (Y * (eqv A).1, 0) := by
    rw [← map_add]
    congr 1
    exact Prod.ext (Matrix.add_mul X Y _) (add_zero 0).symm
  rw [hdir, map_add, neg_add]

lemma admPlaceLeftLie_real_smul {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂]
    {e : w.Completion ≃+* 𝕂} (he : Continuous e) (he_symm : Continuous e.symm)
    (r : ℝ) (X : Matrix (Fin n) (Fin n) 𝕂) :
    admPlaceLeftLie e he he_symm (r • X) = (r : ℂ) • admPlaceLeftLie e he he_symm X := by
  apply LinearMap.ext fun φ ↦ Subtype.ext <| funext fun A ↦ ?_
  let eqv := placeMixedMatEquiv n e he he_symm
  rw [LinearMap.smul_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
    admPlaceLeftLie_apply, admPlaceLeftLie_apply]
  have hdir : eqv.symm ((r • X) * (eqv A).1, 0) = r • eqv.symm (X * (eqv A).1, 0) := by
    rw [← eqv.symm.map_smul]
    congr 1
    exact Prod.ext (Matrix.smul_mul r X _) (smul_zero r).symm
  rw [hdir, ContinuousLinearMap.map_smul, Complex.real_smul, mul_neg]

/-- **Right-Exponential Archimedean Differentiation of `smoothCuspForm`**: differentiating
$t \mapsto F_{\mathrm{haar}(\varphi), K_f}(x)(g \cdot \iota_{w, e}(\exp(t X)))$ at $t = 0$ yields
$F_{\mathrm{haar}(L_{e, X}\varphi), K_f}(x)(g)$ for every $X \in M_n(\mathbb{K})$ ($\mathbb{K} \in
\{\mathbb{R}, \mathbb{C}\}$). -/
theorem hasDerivAt_smoothCuspForm_archPlace_exp {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    (φ : admBumpSubmodule F n)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂]
    {e : w.Completion ≃+* 𝕂} (he : Continuous e) (he_symm : Continuous e.symm)
    (X : Matrix (Fin n) (Fin n) 𝕂) (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    HasDerivAt
      (fun t : ℝ ↦
        smoothCuspForm ω π (haarWeightEquiv φ).1 Kf x (g * archPlaceIsoGLEmb e (matExpGL X t)))
      (smoothCuspForm ω π (haarWeightEquiv (admPlaceLeftLie e he he_symm X φ)).1 Kf x g) 0 := by
  let eqv := placeMixedMatEquiv n e he he_symm
  let fwdAct : ℝ × ArchMixedMat F n → ArchMixedMat F n := fun p ↦
    eqv.symm (NormedSpace.exp (p.1 • X) * (eqv p.2).1, (eqv p.2).2)
  let invAct : ℝ × ArchMixedMat F n → ArchMixedMat F n := fun p ↦
    eqv.symm (NormedSpace.exp ((-p.1) • X) * (eqv p.2).1, (eqv p.2).2)
  have hmul_cd : ∀ sgn : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) sgn →
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ArchMixedMat F n ↦
        eqv.symm (NormedSpace.exp (sgn p.1 • X) * (eqv p.2).1, (eqv p.2).2)) := fun sgn hsgn ↦ by
    have h_exp : ContDiff ℝ (⊤ : ℕ∞)
        (NormedSpace.exp : Matrix (Fin n) (Fin n) 𝕂 → Matrix (Fin n) (Fin n) 𝕂) :=
      contDiff_iff_contDiffAt.mpr fun M ↦
        (NormedSpace.analyticAt_exp_of_mem_ball M
          ((NormedSpace.expSeries_radius_eq_top ℝ (Matrix (Fin n) (Fin n) 𝕂)).symm ▸
            edist_lt_top _ _)).contDiffAt
    have hexp_cd : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ArchMixedMat F n ↦ NormedSpace.exp (sgn p.1 • X)) :=
      h_exp.comp ((hsgn.comp contDiff_fst).smul contDiff_const)
    have hm1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ArchMixedMat F n ↦ (eqv p.2).1) :=
      (ContinuousLinearMap.fst ℝ _ _).contDiff.comp (eqv.contDiff.comp contDiff_snd)
    have hm2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ArchMixedMat F n ↦ (eqv p.2).2) :=
      (ContinuousLinearMap.snd ℝ _ _).contDiff.comp (eqv.contDiff.comp contDiff_snd)
    have hprod_mat : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ArchMixedMat F n ↦ NormedSpace.exp (sgn p.1 • X) * (eqv p.2).1) :=
      (isBoundedBilinearMap_mul (𝕜 := ℝ) (A := Matrix (Fin n) (Fin n) 𝕂)).contDiff.comp
        (hexp_cd.prodMk hm1)
    exact eqv.symm.contDiff.comp (hprod_mat.prodMk hm2)
  have hfwd_cd : ContDiff ℝ (⊤ : ℕ∞) fwdAct := hmul_cd id contDiff_id
  have hinv_cd : ContDiff ℝ (⊤ : ℕ∞) invAct := hmul_cd Neg.neg contDiff_neg
  have hfwd_eq : ∀ (t : ℝ) (A : ArchMixedMat F n),
      leftMulMixedCLE (glInfProj F n (archPlaceIsoGLEmb e (matExpGL X t))) A = fwdAct (t, A) :=
    fun t A ↦ eqv.injective <| by
      rw [placeMixedMatEquiv_leftMul_archPlaceIsoGLEmb he he_symm (matExpGL X t) A, coe_matExpGL]
      dsimp only [fwdAct, eqv]
      rw [eqv.apply_symm_apply]
  have hinv_eq : ∀ (t : ℝ) (A : ArchMixedMat F n),
      (leftMulMixedCLE (glInfProj F n (archPlaceIsoGLEmb e (matExpGL X t)))).symm A =
        invAct (t, A) := fun t A ↦ eqv.injective <| by
      have hsymm : (leftMulMixedCLE (glInfProj F n (archPlaceIsoGLEmb e (matExpGL X t)))).symm A =
          leftMulMixedCLE (glInfProj F n (archPlaceIsoGLEmb e (matExpGL X t)⁻¹)) A := by
        rw [leftMulMixedCLE_symm_apply, leftMulMixedCLE_apply, map_inv, map_inv]
      rw [hsymm, placeMixedMatEquiv_leftMul_archPlaceIsoGLEmb he he_symm (matExpGL X t)⁻¹ A,
        coe_matExpGL_inv]
      dsimp only [invAct, eqv]
      rw [eqv.apply_symm_apply]
  obtain ⟨hφ_cd, hφ_supp, hφ_loc⟩ := isAdmissibleArchBump_iff.mp φ.2
  let ϕ : ℝ × ArchMixedMat F n → ℂ := fun p ↦ φ.1 (invAct p)
  have hϕ_cd : ContDiff ℝ (⊤ : ℕ∞) ϕ := hφ_cd.comp hinv_cd
  obtain ⟨hϕ_diff, hfderiv_cd⟩ := contDiff_infty_iff_fderiv.mp hϕ_cd
  let φ' := admPlaceLeftLie e he he_symm X φ
  have hϕ_deriv_at_zero : ∀ A' : ArchMixedMat F n,
      (fderiv ℝ ϕ (0, A')) ((1 : ℝ), (0 : ArchMixedMat F n)) = φ'.1 A' := fun A' ↦ by
    have hd_curve : HasDerivAt (fun t : ℝ ↦ invAct (t, A'))
        (eqv.symm (-(X * (eqv A').1), 0)) 0 := by
      let rmul : Matrix (Fin n) (Fin n) 𝕂 →L[ℝ] Matrix (Fin n) (Fin n) 𝕂 :=
        LinearMap.mkContinuous
          { toFun M := M * (eqv A').1
            map_add' B₁ B₂ := Matrix.add_mul B₁ B₂ _
            map_smul' r B := Matrix.smul_mul r B _ }
          ‖(eqv A').1‖ fun M ↦ (norm_mul_le M _).trans_eq (mul_comm ‖M‖ _)
      have hd_exp : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((-t) • X) * (eqv A').1)
          (-(X * (eqv A').1)) 0 := by
        have hfn : (fun t : ℝ ↦ NormedSpace.exp ((-t) • X) * (eqv A').1) =
            fun t : ℝ ↦ NormedSpace.exp (t • (-X)) * (eqv A').1 :=
          funext fun t ↦ by rw [neg_smul, smul_neg]
        rw [hfn]
        exact (rmul.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const' (-X) 0)).congr_deriv
          (by simp [rmul])
      have hd_prod : HasDerivAt
          (fun t : ℝ ↦ (NormedSpace.exp ((-t) • X) * (eqv A').1, (eqv A').2))
          (-(X * (eqv A').1), 0) 0 :=
        ((hd_exp.hasFDerivAt.prodMk (hasFDerivAt_const (eqv A').2 (0 : ℝ))).hasDerivAt).congr_deriv
          (Prod.ext (one_smul ℝ (-(X * (eqv A').1))) rfl)
      exact eqv.symm.hasFDerivAt.comp_hasDerivAt 0 hd_prod
    have hd_lhs : HasDerivAt (fun t : ℝ ↦ ϕ (t, A'))
        ((fderiv ℝ ϕ (0, A')) (1, 0)) 0 := by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply] using
        ((hϕ_diff (0, A')).hasFDerivAt.comp (0 : ℝ)
          ((hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const A' (0 : ℝ)))).hasDerivAt
    have hinv0 : invAct (0, A') = A' := by simp [invAct]
    have hφ_d : DifferentiableAt ℝ φ.1 (invAct (0, A')) :=
      hinv0 ▸ hφ_cd.contDiffAt.differentiableAt (by simp)
    have hd_rhs : HasDerivAt (fun t : ℝ ↦ ϕ (t, A')) (φ'.1 A') 0 := by
      refine (hφ_d.hasFDerivAt.comp_hasDerivAt 0 hd_curve).congr_deriv ?_
      rw [hinv0]
      have hneg : eqv.symm (-(X * (eqv A').1), 0) = -eqv.symm (X * (eqv A').1, 0) := by
        rw [← map_neg]
        exact congrArg eqv.symm (Prod.ext rfl neg_zero.symm)
      rw [hneg, map_neg]
      exact (admPlaceLeftLie_apply e he he_symm X φ A').symm
    exact hd_lhs.unique hd_rhs
  let K_supp : Set (ArchMixedMat F n) := fwdAct '' (Metric.closedBall (0 : ℝ) 1 ×ˢ tsupport φ.1)
  have hK_comp : IsCompact K_supp :=
    ((isCompact_closedBall (0 : ℝ) 1).prod hφ_supp).image hfwd_cd.continuous
  have hK_loc : K_supp ⊆ archGLLocus F n := by
    rintro _ ⟨⟨t, A⟩, ⟨_, hA⟩, rfl⟩
    rw [← hfwd_eq t A]
    have hAl : A ∈ archGLLocus F n := mem_archGLLocus_iff.mpr (hφ_loc A hA)
    rw [leftMulMixedCLE_apply, ← archInfToMixedMat_archMixedToInfGL hAl, ← archInfToMixedMat_mul]
    exact archInfToMixedMat_mem_locus _
  have htsupp_φ_K : tsupport φ.1 ⊆ K_supp := fun A' hA' ↦
    ⟨(0, A'), ⟨Metric.mem_closedBall_self zero_le_one, hA'⟩, by simp [fwdAct]⟩
  have htsupp_φ'_K : tsupport φ'.1 ⊆ K_supp := by
    refine (closure_minimal (fun A' hA' ↦ ?_) (isClosed_tsupport φ.1)).trans htsupp_φ_K
    by_contra hnot
    have hev0 : φ.1 =ᶠ[𝓝 A'] 0 :=
      Filter.mem_of_superset ((isClosed_tsupport φ.1).isOpen_compl.mem_nhds hnot) fun B hB ↦
        image_eq_zero_of_notMem_tsupport hB
    have hfd0 : fderiv ℝ φ.1 A' = 0 :=
      ((hasFDerivAt_const (0 : ℂ) A').congr_of_eventuallyEq hev0).fderiv
    exact hA' (by change -fderiv ℝ φ.1 A' _ = 0; rw [hfd0]; simp)
  have hjac_contOn : ContinuousOn
      (fun A : ArchMixedMat F n ↦ |LinearMap.det (leftMulMixedLin A)|⁻¹) K_supp :=
    (contDiffOn_abs_det_leftMulMixedLin.inv fun A hA ↦
      abs_ne_zero.mpr (leftMulMixedLin_det_ne_zero_of_locus hA)).continuousOn.mono hK_loc
  obtain ⟨M_jac, hM_jac⟩ := hK_comp.bddAbove_image hjac_contOn
  let J_top : ℝ := max M_jac 1
  have hJ_pos : 0 < J_top := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hpoly⟩ := exists_dense_model_smoothCuspForm hπ
  obtain ⟨C_dom, d, hC_dom_pos, hdom_big⟩ :=
    hpoly hK_comp hK_loc hKf (isCompact_singleton (x := glFinProj F n g))
  let P_g : ℝ := 1 + ‖archInfToMixedMat (glInfProj F n g)‖ +
    ‖archInfToMixedMat (glInfProj F n g)⁻¹‖
  have hPg_pos : 0 < P_g := by
    dsimp only [P_g]
    linarith [norm_nonneg (archInfToMixedMat (glInfProj F n g)),
      norm_nonneg (archInfToMixedMat (glInfProj F n g)⁻¹)]
  let B_x : ℝ := J_top * C_dom * P_g ^ d * (‖x‖ + 1)
  have hBx_pos : 0 < B_x :=
    mul_pos (mul_pos (mul_pos hJ_pos hC_dom_pos) (pow_pos hPg_pos d))
      (add_pos_of_nonneg_of_pos (norm_nonneg x) zero_lt_one)
  let D_err : ℝ × ArchMixedMat F n → ℝ := fun p ↦
    ‖(fderiv ℝ ϕ p) ((1 : ℝ), (0 : ArchMixedMat F n)) - φ'.1 p.2‖
  have hD_err_cont : Continuous D_err :=
    continuous_norm.comp
      (((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ArchMixedMat F n))).continuous.comp
        hfderiv_cd.continuous).sub ((isAdmissibleArchBump_iff.mp φ'.2).1.continuous.comp
          continuous_snd))
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let r_err : ℝ := ε / (2 * B_x)
  have hr_err_pos : 0 < r_err := div_pos hε (mul_pos (by norm_num) hBx_pos)
  have hcov_err : ∀ A' ∈ K_supp, ∃ δ_A > 0, ∃ W : Set (ArchMixedMat F n),
      IsOpen W ∧ A' ∈ W ∧ ∀ s : ℝ, |s| < δ_A → ∀ B ∈ W, D_err (s, B) < r_err := fun A' _ ↦ by
    have h0 : D_err (0, A') = 0 := by simp [D_err, hϕ_deriv_at_zero A']
    have hm : D_err ⁻¹' Metric.ball 0 r_err ∈ 𝓝 ((0 : ℝ), A') :=
      hD_err_cont.continuousAt (h0.symm ▸ Metric.ball_mem_nhds 0 hr_err_pos)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hm
    obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := hm
    obtain ⟨δ_A, hδ_A_pos, hball_δ⟩ := Metric.mem_nhds_iff.mp hU₁
    obtain ⟨W, hW_sub, hW_open, hA'W⟩ := mem_nhds_iff.mp hU₂
    refine ⟨δ_A, hδ_A_pos, W, hW_open, hA'W, fun s hs B hBW ↦ ?_⟩
    have hmem_b : D_err (s, B) ∈ Metric.ball (0 : ℝ) r_err :=
      hU₁₂ (Set.mk_mem_prod (hball_δ (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero]))
        (hW_sub hBW))
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hmem_b
  choose δ_A hδ_A_pos W_A hW_A_open hA'W hW_err using hcov_err
  obtain ⟨t_cov, ht_cov⟩ := hK_comp.elim_finite_subcover
    (fun a : K_supp ↦ W_A a.1 a.2) (fun a ↦ hW_A_open a.1 a.2)
    (fun A' hA' ↦ Set.mem_iUnion.mpr ⟨⟨A', hA'⟩, hA'W A' hA'⟩)
  let δ_cov : ℝ := t_cov.fold min 1 (fun a : K_supp ↦ δ_A a.1 a.2)
  have hδ_cov_pos : 0 < δ_cov :=
    (Finset.lt_fold_min (b := (1 : ℝ)) (f := fun a : K_supp ↦ δ_A a.1 a.2) (c := 0)).mpr
      ⟨zero_lt_one, fun a _ ↦ hδ_A_pos a.1 a.2⟩
  refine ⟨min 1 δ_cov, lt_min zero_lt_one hδ_cov_pos, fun t ht_ne ht_dist ↦ ?_⟩
  have ht_ne0 : t ≠ 0 := ht_ne
  rw [Real.dist_eq, sub_zero] at ht_dist
  have ht_le1 : |t| ≤ 1 := (ht_dist.trans_le (min_le_left _ _)).le
  let h_inf_t := glInfProj F n (archPlaceIsoGLEmb e (matExpGL X t))
  have hemb_eq : ∀ s : ℝ, archPlaceIsoGLEmb e (matExpGL X s) =
      glOfInfiniteAdele F n (glInfProj F n (archPlaceIsoGLEmb e (matExpGL X s))) := fun s ↦ by
    conv_lhs => rw [← glOfInfiniteAdele_mul_glOfFiniteAdele_proj F
      (archPlaceIsoGLEmb e (matExpGL X s))]
    have hf1 : glFinProj F n (archPlaceIsoGLEmb e (matExpGL X s)) = 1 :=
      Units.ext <| Matrix.ext fun i j ↦ by
        rw [glFinProj_val_apply, archPlaceIsoGLEmb_apply,
          ← awayPlaceGLProj_snd_val_apply F n w, awayPlaceGLProj_archPlaceGLEmb]
        rfl
    rw [hf1, map_one, mul_one]
  let φ_t : admBumpSubmodule F n := admPureShift h_inf_t φ
  have hφ_t_K : tsupport φ_t.1 ⊆ K_supp := by
    refine (closure_minimal ?_
      ((leftMulMixedCLE h_inf_t).toHomeomorph.isClosedMap _ (isClosed_tsupport φ.1))).trans ?_
    · intro A' hA'
      exact ⟨(leftMulMixedCLE h_inf_t).symm A', subset_tsupport φ.1 hA',
        (leftMulMixedCLE h_inf_t).apply_symm_apply A'⟩
    · rintro _ ⟨A, hA, rfl⟩
      exact ⟨(t, A), ⟨by rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero], hA⟩,
        (hfwd_eq t A).symm⟩
  let δ_adm : admBumpSubmodule F n := ((t⁻¹ : ℝ) : ℂ) • (φ_t - φ) - φ'
  let η_diff : admBumpSubmodule F n := haarWeightEquiv δ_adm
  have hη_K : tsupport η_diff.1 ⊆ K_supp := by
    refine (closure_mono (support_mul_subset_right _ _)).trans ?_
    intro A' hA'
    rcases tsupport_add (((t⁻¹ : ℝ) : ℂ) • (φ_t - φ)).1 (-φ').1 hA' with h1 | h2
    · have h1' := tsupport_smul_subset_right (fun _ : ArchMixedMat F n ↦ ((t⁻¹ : ℝ) : ℂ)) _ h1
      rcases tsupport_add φ_t.1 (-φ).1 h1' with ha | hb
      · exact hφ_t_K ha
      · exact htsupp_φ_K (tsupport_neg φ.1 ▸ hb)
    · exact htsupp_φ'_K (tsupport_neg φ'.1 ▸ h2)
  have hη_sup : ∀ A' ∈ K_supp, ‖η_diff.1 A'‖ ≤ r_err * J_top := fun A' hA' ↦ by
    obtain ⟨i_cov, hi_cov, hA'W_i⟩ := Set.mem_iUnion₂.mp (ht_cov hA')
    have hδ_i_le : δ_cov ≤ δ_A i_cov.1 i_cov.2 :=
      ((Finset.le_fold_min (b := (1 : ℝ)) (f := fun a : K_supp ↦ δ_A a.1 a.2)
        (c := δ_cov)).mp le_rfl).2 i_cov hi_cov
    let f_line : ℝ → ℂ := fun τ ↦ ϕ (τ, A') - (τ : ℂ) * φ'.1 A'
    have hf_deriv : ∀ τ ∈ Set.uIcc 0 t,
        HasDerivWithinAt f_line ((fderiv ℝ ϕ (τ, A')) (1, 0) - φ'.1 A') (Set.uIcc 0 t) τ :=
      fun τ _ ↦ by
        have hd1 : HasDerivAt (fun s : ℝ ↦ ϕ (s, A')) ((fderiv ℝ ϕ (τ, A')) (1, 0)) τ := by
          simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply] using
            ((hϕ_diff (τ, A')).hasFDerivAt.comp τ
              ((hasFDerivAt_id τ).prodMk (hasFDerivAt_const A' τ))).hasDerivAt
        have hd2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * φ'.1 A') (φ'.1 A') τ := by
          simpa only [Function.comp_def, id_eq, Complex.ofRealCLM_apply, Complex.ofReal_one,
            one_mul] using
            (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_id τ)).mul_const (φ'.1 A')
        exact (hd1.sub hd2).hasDerivWithinAt
    have hf_bnd : ∀ τ ∈ Set.uIcc 0 t, ‖(fderiv ℝ ϕ (τ, A')) (1, 0) - φ'.1 A'‖ ≤ r_err :=
      fun τ hτ ↦ by
        have hτ_abs : |τ| ≤ |t| := by
          rcases Set.mem_uIcc.mp hτ with ⟨h0τ, hτt⟩ | ⟨htτ, hτ0⟩
          · rw [abs_of_nonneg h0τ, abs_of_nonneg (h0τ.trans hτt)]
            exact hτt
          · rw [abs_of_nonpos hτ0, abs_of_nonpos (htτ.trans hτ0)]
            linarith
        exact (hW_err i_cov.1 i_cov.2 τ
          ((hτ_abs.trans_lt (ht_dist.trans_le (min_le_right _ _))).trans_le hδ_i_le) A' hA'W_i).le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hf_deriv hf_bnd (convex_uIcc 0 t) Set.left_mem_uIcc Set.right_mem_uIcc
    have hf0 : f_line 0 = φ.1 A' := by simp [f_line, ϕ, invAct]
    rw [hf0, Real.norm_eq_abs, sub_zero] at hmvt
    have hδ_val : δ_adm.1 A' = ((t⁻¹ : ℝ) : ℂ) * (f_line t - φ.1 A') := by
      have ht_c : (t : ℂ) * ((t⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ ht_ne0, Complex.ofReal_one]
      have hφ_t_eq : φ_t.1 A' = ϕ (t, A') := congrArg φ.1 (hinv_eq t A')
      change ((t⁻¹ : ℝ) : ℂ) * (φ_t.1 A' - φ.1 A') - φ'.1 A' =
        ((t⁻¹ : ℝ) : ℂ) * (ϕ (t, A') - (t : ℂ) * φ'.1 A' - φ.1 A')
      rw [hφ_t_eq]
      calc ((t⁻¹ : ℝ) : ℂ) * (ϕ (t, A') - φ.1 A') - φ'.1 A'
          = ((t⁻¹ : ℝ) : ℂ) * (ϕ (t, A') - φ.1 A') - ((t : ℂ) * ((t⁻¹ : ℝ) : ℂ)) * φ'.1 A' := by
            rw [ht_c, one_mul]
        _ = ((t⁻¹ : ℝ) : ℂ) * (ϕ (t, A') - (t : ℂ) * φ'.1 A' - φ.1 A') := by ring
    have hδ_le : ‖δ_adm.1 A'‖ ≤ r_err := by
      rw [hδ_val, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
      have ht_pos : 0 < |t| := abs_pos.mpr ht_ne0
      calc |t|⁻¹ * ‖f_line t - φ.1 A'‖ ≤ |t|⁻¹ * (r_err * |t|) :=
            mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr ht_pos.le)
        _ = r_err := by field_simp [ht_pos.ne']
    have hj_le : |LinearMap.det (leftMulMixedLin A')|⁻¹ ≤ J_top :=
      (hM_jac ⟨A', hA', rfl⟩).trans (le_max_left _ _)
    change ‖((|LinearMap.det (leftMulMixedLin A')|⁻¹ : ℝ) : ℂ) * δ_adm.1 A'‖ ≤ r_err * J_top
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (abs_nonneg _)), mul_comm]
    exact mul_le_mul hδ_le hj_le (inv_nonneg.mpr (abs_nonneg _)) hr_err_pos.le
  have hexp0 : matExpGL X 0 = 1 := Units.ext (by simp [coe_matExpGL])
  have hslope_eq : t⁻¹ • (smoothCuspForm ω π (haarWeightEquiv φ).1 Kf x
        (g * archPlaceIsoGLEmb e (matExpGL X (0 + t))) -
      smoothCuspForm ω π (haarWeightEquiv φ).1 Kf x
        (g * archPlaceIsoGLEmb e (matExpGL X 0))) -
      smoothCuspForm ω π (haarWeightEquiv φ').1 Kf x g =
      smoothCuspForm ω π η_diff.1 Kf x g := by
    rw [zero_add, hexp0, map_one, mul_one, hemb_eq t,
      smoothCuspForm_eq_archShiftBump hπ (haarWeightEquiv φ).2 hKf h_inf_t x g,
      archShiftBump_haarWeightEquiv h_inf_t φ]
    have hlin : smoothCuspForm ω π η_diff.1 Kf x g =
        ((t⁻¹ : ℝ) : ℂ) * (smoothCuspForm ω π (haarWeightEquiv φ_t).1 Kf x g -
          smoothCuspForm ω π (haarWeightEquiv φ).1 Kf x g) -
        smoothCuspForm ω π (haarWeightEquiv φ').1 Kf x g := by
      have h1 : η_diff = ((t⁻¹ : ℝ) : ℂ) • (haarWeightEquiv φ_t + (-1 : ℂ) • haarWeightEquiv φ) +
          (-1 : ℂ) • haarWeightEquiv φ' := by
        dsimp only [η_diff, δ_adm]
        rw [map_sub, LinearEquiv.map_smul, map_sub]
        ext A
        simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [h1, smoothCuspForm_adm_add hπ _ _ hKf, smoothCuspForm_adm_smul hπ _ _ hKf,
        smoothCuspForm_adm_add hπ _ _ hKf, smoothCuspForm_adm_smul hπ _ _ hKf,
        smoothCuspForm_adm_smul hπ _ _ hKf]
      ring
    rw [hlin, Complex.real_smul]
  change dist (t⁻¹ • (smoothCuspForm ω π (haarWeightEquiv φ).1 Kf x
        (g * archPlaceIsoGLEmb e (matExpGL X (0 + t))) -
      smoothCuspForm ω π (haarWeightEquiv φ).1 Kf x
        (g * archPlaceIsoGLEmb e (matExpGL X 0))))
      (smoothCuspForm ω π (haarWeightEquiv φ').1 Kf x g) < ε
  rw [dist_eq_norm, hslope_eq]
  have hdom_η : ‖smoothCuspForm ω π η_diff.1 Kf x g‖ ≤
      (r_err * J_top) * C_dom * P_g ^ d * ‖x‖ := by
    conv_lhs => rw [← glOfInfiniteAdele_mul_glOfFiniteAdele_proj F g]
    exact hdom_big η_diff.1 η_diff.2 hη_K (r_err * J_top)
      (mul_nonneg hr_err_pos.le hJ_pos.le) hη_sup x (glInfProj F n g) (glFinProj F n g) rfl
  calc ‖smoothCuspForm ω π η_diff.1 Kf x g‖
      ≤ (r_err * J_top) * C_dom * P_g ^ d * ‖x‖ := hdom_η
    _ ≤ r_err * B_x := by
        dsimp only [B_x]
        have hnn : 0 ≤ r_err * J_top * C_dom * P_g ^ d :=
          mul_nonneg (mul_nonneg (mul_nonneg hr_err_pos.le hJ_pos.le) hC_dom_pos.le)
            (pow_nonneg hPg_pos.le d)
        nlinarith [norm_nonneg x]
    _ = ε / 2 := by
        dsimp only [r_err]
        field_simp [hBx_pos.ne']
    _ < ε := half_lt_self hε

end PlacewiseLieAndUEA

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg
end PaperLib
