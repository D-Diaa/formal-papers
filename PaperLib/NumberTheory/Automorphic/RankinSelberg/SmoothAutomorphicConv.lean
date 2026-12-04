/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicQuotientHaar
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicCongruenceCompact
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Analysis.Normed.Algebra.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Continuous Linear $L^\infty$ Extensions and Smooth Archimedean Factorized Convolutions

Continuous linear $L^\infty$ extension `adelicExtendedConv` of smoothed automorphic convolutions
from dense submodules $W \le H$ to bounded continuous functions on $\mathrm{GL}_n(\mathbb{A}_F)$
for all vectors in $H$, together with smooth matrix Lie calculus on $\mathrm{GL}_n(\mathbb{K})$
($\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$), universal enveloping representations `ueaMatEndReal`
and `ueaMatEndHol`, single-place archimedean splitting and factorized smooth kernels
`placeFactorKernel`, and right-shift Lie differentiation $L_X F_{\Phi, x} = F_{L_X \Phi, x}$ across
all $x \in H$.

## Main declarations

- `adelicExtendedConv`, `adelicExtendedConv_coe_mem`, `adelicExtendedConv_congr_kernel`,
  `norm_adelicExtendedConv_le`, `adelicExtendedConv_mul_right`,
  `adelicExtendedConv_automorphic_equivariant`,
  `adelicExtendedConv_right_hyperspecial_invariant`.
- `matUGL`, `isOpen_matUGL`, `matLeftLieDeriv`, `matLeftLieDeriv_apply`, `smoothUGLSubmodule`,
  `contDiff_smoothUGL`, `matLeftLieEnd`, `matLeftLieEnd_apply`, `matLeftLieEnd_commutator`,
  `ueaMatEndReal`, `ueaMatEndReal_ι`, `ueaMatEndHol`, `ueaMatEndHol_ι`, `matExpGL`,
  `coe_matExpGL`, `coe_matExpGL_inv`.
- `archPlaceGLEmb`, `continuous_archPlaceGLEmb`, `glProjCompletion`, `AwayArchFinGL`,
  `awayPlaceGLProj`, `glProjCompletion_archPlaceGLEmb`, `archPlaceGLEmb_conj_mul`,
  `adelicGLPlaceSplitHomeomorph`, `adelicGLPlaceSplitHomeomorph_apply`, `t2Space_awayArchFinGL`,
  `locallyCompactSpace_awayArchFinGL`, `placeFactorKernel`, `placeFactorKernel_apply`,
  `continuous_placeFactorKernel`, `hasCompactSupport_placeFactorKernel`,
  `hasDerivAt_adelicExtendedConv_exp`.

## Source clarifications

None.
-/

public noncomputable section

open AutomorphicForm

namespace PaperLib

open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.CongruenceCompact
open BoundedContinuousFunction Complex Filter Function IsDedekindDomain Matrix
open MeasureTheory hiding RightCosetQuotient
open _root_.NumberField Set TopologicalSpace Topology ValuativeRel TauCeti
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace
open scoped MatrixGroups NNReal _root_.NumberField Pointwise RestrictedProduct WithZero

namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg.SmoothConv

/-! ### 1. Continuous Linear $L^\infty$ Gårding Extension on Dense Submodules -/

section Extension

private def submoduleAutomorphicConvCLM {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μG : Measure G) [IsFiniteMeasureOnCompacts μG] {W : Submodule ℂ H}
    (ι : W →ₗ[ℂ] (G → ℂ)) (hι_cont : ∀ w : W, Continuous (ι w))
    (Φ : G → ℂ) (hΦ_cont : Continuous Φ) (hΦ_supp : HasCompactSupport Φ)
    {B : ℝ} (hbound : ∀ (w : W) (g : G), ‖smoothAutomorphicConv μG ι Φ w g‖ ≤ B * ‖w.1‖) :
    W →L[ℂ] (G →ᵇ ℂ) :=
  let h_int (u : W) (g : G) : Integrable (fun h : G ↦ Φ h * ι u (g * h)) μG :=
    (hΦ_cont.mul ((hι_cont u).comp (continuous_const_mul g))).integrable_of_hasCompactSupport
      (IsCompact.of_isClosed_subset hΦ_supp isClosed_closure
        (closure_mono fun _ hh ↦ Function.mem_support.mpr fun h0 ↦ hh (by simp [h0])))
  let hle (w : W) (g : G) : ‖smoothAutomorphicConv μG ι Φ w g‖ ≤ max B 0 * ‖w.1‖ :=
    (hbound w g).trans (mul_le_mul_of_nonneg_right (le_max_left B 0) (norm_nonneg w.1))
  LinearMap.mkContinuous
    { toFun w := BoundedContinuousFunction.ofNormedAddCommGroup
        (smoothAutomorphicConv μG ι Φ w)
        (continuous_smoothAutomorphicConv μG ι hι_cont Φ hΦ_cont hΦ_supp w)
        (max B 0 * ‖w.1‖) (hle w)
      map_add' u v := by
        ext g
        simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup,
          FunLike.coe_add, Pi.add_apply, smoothAutomorphicConv_apply, map_add, mul_add]
        exact integral_add (h_int u g) (h_int v g)
      map_smul' c u := by
        ext g
        simp only [RingHom.id_apply, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          smoothAutomorphicConv_apply, LinearMap.map_smul]
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring) }
    (max B 0) fun w ↦ BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
      (mul_nonneg (le_max_right B 0) (norm_nonneg w.1)) (hle w)

variable {F : Type*} [Field F] [NumberField F] {n : ℕ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
  [BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
  (μG : Measure (GL (Fin n) (AdeleRing (𝓞 F) F))) [IsFiniteMeasureOnCompacts μG]
  {W : Submodule ℂ H}

/-- **Continuous Linear $L^\infty$ Gårding Extension**: given a uniform sup-norm bound
$\|\mathrm{smoothAutomorphicConv}\ \mu_G\ \iota\ \Phi\ w\ g\| \le B \|w.1\|$ on dense $W \le H$,
`smoothAutomorphicConv` extends uniquely to $H \to_L[\mathbb{C}]
(\mathrm{GL}_n(\mathbb{A}_F) \to_b \mathbb{C})$. -/
def adelicExtendedConv (_hW_dense : Dense (W : Set H))
    (ι : W →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ)) (hι_cont : ∀ w : W, Continuous (ι w))
    (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) (hΦ_cont : Continuous Φ)
    (hΦ_supp : HasCompactSupport Φ)
    {B : ℝ} (hbound : ∀ (w : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ‖smoothAutomorphicConv μG ι Φ w g‖ ≤ B * ‖w.1‖) :
    H →L[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) →ᵇ ℂ) := by
  have : T2Space (GL (Fin n) (AdeleRing (𝓞 F) F)) := QuotientHaar.t2Space_adelicGL F n
  have : LocallyCompactSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    QuotientHaar.locallyCompactSpace_adelicGL F n
  exact (submoduleAutomorphicConvCLM μG ι hι_cont Φ hΦ_cont hΦ_supp hbound).extend W.subtypeL

/-- Evaluation of `adelicExtendedConv` on $w \in W$. -/
@[simp, grind =]
theorem adelicExtendedConv_coe_mem (hW_dense : Dense (W : Set H))
    (ι : W →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ)) (hι_cont : ∀ w : W, Continuous (ι w))
    (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) (hΦ_cont : Continuous Φ)
    (hΦ_supp : HasCompactSupport Φ)
    {B : ℝ} (hbound : ∀ (w : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ‖smoothAutomorphicConv μG ι Φ w g‖ ≤ B * ‖w.1‖)
    (w : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound w.1 g =
      smoothAutomorphicConv μG ι Φ w g := by
  have : T2Space (GL (Fin n) (AdeleRing (𝓞 F) F)) := QuotientHaar.t2Space_adelicGL F n
  have : LocallyCompactSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    QuotientHaar.locallyCompactSpace_adelicGL F n
  have hd : DenseRange W.subtypeL := by simpa [Subtype.range_coe] using hW_dense
  exact congrArg (fun f : GL (Fin n) (AdeleRing (𝓞 F) F) →ᵇ ℂ ↦ f g)
    (ContinuousLinearMap.extend_eq
      (submoduleAutomorphicConvCLM μG ι hι_cont Φ hΦ_cont hΦ_supp hbound)
      hd W.subtypeₗᵢ.isometry.isUniformInducing w)

/-- Pointwise kernel congruence for `adelicExtendedConv`. -/
theorem adelicExtendedConv_congr_kernel (hW_dense : Dense (W : Set H))
    (ι : W →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ)) (hι_cont : ∀ w : W, Continuous (ι w))
    {Φ₁ Φ₂ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ} (hΦ_eq : ∀ h, Φ₁ h = Φ₂ h)
    (hΦ₁_cont : Continuous Φ₁) (hΦ₁_supp : HasCompactSupport Φ₁)
    {B₁ : ℝ} (hbound₁ : ∀ (w : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ‖smoothAutomorphicConv μG ι Φ₁ w g‖ ≤ B₁ * ‖w.1‖)
    (hΦ₂_cont : Continuous Φ₂) (hΦ₂_supp : HasCompactSupport Φ₂)
    {B₂ : ℝ} (hbound₂ : ∀ (w : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ‖smoothAutomorphicConv μG ι Φ₂ w g‖ ≤ B₂ * ‖w.1‖)
    (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    adelicExtendedConv μG hW_dense ι hι_cont Φ₁ hΦ₁_cont hΦ₁_supp hbound₁ x g =
      adelicExtendedConv μG hW_dense ι hι_cont Φ₂ hΦ₂_cont hΦ₂_supp hbound₂ x g := by
  have hd : DenseRange W.subtypeL := by simpa [Subtype.range_coe] using hW_dense
  let F₁ := adelicExtendedConv μG hW_dense ι hι_cont Φ₁ hΦ₁_cont hΦ₁_supp hbound₁
  let F₂ := adelicExtendedConv μG hW_dense ι hι_cont Φ₂ hΦ₂_cont hΦ₂_supp hbound₂
  refine hd.induction_on x
    (isClosed_eq ((BoundedContinuousFunction.evalCLM ℂ g).continuous.comp F₁.continuous)
      ((BoundedContinuousFunction.evalCLM ℂ g).continuous.comp F₂.continuous)) fun w ↦ ?_
  change F₁ w.1 g = F₂ w.1 g
  dsimp only [F₁, F₂]
  rw [adelicExtendedConv_coe_mem, adelicExtendedConv_coe_mem, funext hΦ_eq]

/-- Pointwise sup-norm bound $\|F_{\Phi, x}(g)\| \le B \|x\|$ for all $x \in H$. -/
theorem norm_adelicExtendedConv_le (hW_dense : Dense (W : Set H))
    (ι : W →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ)) (hι_cont : ∀ w : W, Continuous (ι w))
    (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) (hΦ_cont : Continuous Φ)
    (hΦ_supp : HasCompactSupport Φ)
    {B : ℝ} (hbound : ∀ (w : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ‖smoothAutomorphicConv μG ι Φ w g‖ ≤ B * ‖w.1‖)
    (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    ‖adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound x g‖ ≤ B * ‖x‖ := by
  let F_ext := adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound
  have hd : DenseRange W.subtypeL := by simpa [Subtype.range_coe] using hW_dense
  exact hd.induction_on x
    (isClosed_le (continuous_norm.comp ((BoundedContinuousFunction.evalCLM ℂ g).continuous.comp
      F_ext.continuous)) (continuous_const.mul continuous_norm)) fun w ↦ by
      change ‖F_ext w.1 g‖ ≤ B * ‖w.1‖
      dsimp only [F_ext]
      rw [adelicExtendedConv_coe_mem]
      exact hbound w g

/-- Right-translation equivariance of `adelicExtendedConv` for all $x \in H$. -/
theorem adelicExtendedConv_mul_right [μG.IsMulLeftInvariant] (hW_dense : Dense (W : Set H))
    (ι : W →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ)) (hι_cont : ∀ w : W, Continuous (ι w))
    (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) (hΦ_cont : Continuous Φ)
    (hΦ_supp : HasCompactSupport Φ)
    {B : ℝ} (hbound : ∀ (w : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ‖smoothAutomorphicConv μG ι Φ w g‖ ≤ B * ‖w.1‖)
    (x : H) (g g₀ : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound x (g * g₀) =
      adelicExtendedConv μG hW_dense ι hι_cont (fun h ↦ Φ (g₀⁻¹ * h))
        (hΦ_cont.comp (continuous_const_mul g₀⁻¹))
        (by simpa only [Function.comp_def, Homeomorph.coe_mulLeft] using
          hΦ_supp.comp_homeomorph (Homeomorph.mulLeft g₀⁻¹))
        (fun w g' ↦ (smoothAutomorphicConv_mul_right μG ι Φ w g' g₀).symm ▸ hbound w (g' * g₀))
        x g := by
  have hd : DenseRange W.subtypeL := by simpa [Subtype.range_coe] using hW_dense
  let F₁ := adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound
  let F₂ := adelicExtendedConv μG hW_dense ι hι_cont (fun h ↦ Φ (g₀⁻¹ * h))
    (hΦ_cont.comp (continuous_const_mul g₀⁻¹))
    (by simpa only [Function.comp_def, Homeomorph.coe_mulLeft] using
      hΦ_supp.comp_homeomorph (Homeomorph.mulLeft g₀⁻¹))
    (fun w g' ↦ (smoothAutomorphicConv_mul_right μG ι Φ w g' g₀).symm ▸ hbound w (g' * g₀))
  exact hd.induction_on x
    (isClosed_eq ((BoundedContinuousFunction.evalCLM ℂ (g * g₀)).continuous.comp F₁.continuous)
      ((BoundedContinuousFunction.evalCLM ℂ g).continuous.comp F₂.continuous)) fun w ↦
    (adelicExtendedConv_coe_mem μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound w (g * g₀)).trans
      ((smoothAutomorphicConv_mul_right μG ι Φ w g g₀).trans
        (adelicExtendedConv_coe_mem μG hW_dense ι hι_cont (fun h ↦ Φ (g₀⁻¹ * h)) _ _ _ w g).symm)

/-- Left $(\mathrm{GL}_n(F), \omega)$-equivariance of `adelicExtendedConv` for all $x \in H$. -/
theorem adelicExtendedConv_automorphic_equivariant (hW_dense : Dense (W : Set H))
    (ι : W →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ)) (hι_cont : ∀ w : W, Continuous (ι w))
    {ω : TauCeti.GlobalNumberFields.HeckeCharacter F}
    (hγ : ∀ (w : W) (γ : GL (Fin n) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ι w (rationalGLHom (𝓞 F) F n γ * g) = ι w g)
    (hz : ∀ (w : W) (z : IdeleGroup (𝓞 F) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ι w (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = (ω (QuotientGroup.mk z) : ℂ) * ι w g)
    (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) (hΦ_cont : Continuous Φ)
    (hΦ_supp : HasCompactSupport Φ)
    {B : ℝ} (hbound : ∀ (w : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ‖smoothAutomorphicConv μG ι Φ w g‖ ≤ B * ‖w.1‖)
    (x : H) :
    (∀ γ : GL (Fin n) F, ∀ g,
      adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound x
        (rationalGLHom (𝓞 F) F n γ * g) =
      adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound x g) ∧
    (∀ z : IdeleGroup (𝓞 F) F, ∀ g,
      adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound x
        (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) =
      (ω (QuotientGroup.mk z) : ℂ) *
        adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound x g) := by
  have hd : DenseRange W.subtypeL := by simpa [Subtype.range_coe] using hW_dense
  let F_ext := adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound
  refine ⟨fun γ g ↦ hd.induction_on x
    (isClosed_eq ((BoundedContinuousFunction.evalCLM ℂ _).continuous.comp F_ext.continuous)
      ((BoundedContinuousFunction.evalCLM ℂ g).continuous.comp F_ext.continuous)) fun w ↦ ?_,
    fun z g ↦ hd.induction_on x
    (isClosed_eq ((BoundedContinuousFunction.evalCLM ℂ _).continuous.comp F_ext.continuous)
      (continuous_const.mul ((BoundedContinuousFunction.evalCLM ℂ g).continuous.comp
        F_ext.continuous))) fun w ↦ ?_⟩
  · change F_ext w.1 (rationalGLHom (𝓞 F) F n γ * g) = F_ext w.1 g
    dsimp only [F_ext]
    rw [adelicExtendedConv_coe_mem, adelicExtendedConv_coe_mem]
    exact (smoothAutomorphicConv_automorphic_equivariant μG ι hγ hz Φ w).1 γ g
  · change F_ext w.1 (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) =
      (ω (QuotientGroup.mk z) : ℂ) * F_ext w.1 g
    dsimp only [F_ext]
    rw [adelicExtendedConv_coe_mem, adelicExtendedConv_coe_mem]
    exact (smoothAutomorphicConv_automorphic_equivariant μG ι hγ hz Φ w).2 z g

/-- Left-$K_v$-invariance of $\Phi$ makes `adelicExtendedConv ... Φ x` right-$K_v$-invariant for
all $x \in H$. -/
theorem adelicExtendedConv_right_hyperspecial_invariant [μG.IsMulLeftInvariant]
    (hW_dense : Dense (W : Set H))
    (ι : W →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ)) (hι_cont : ∀ w : W, Continuous (ι w))
    {v : HeightOneSpectrum (𝓞 F)} (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ)
    (hΦ_cont : Continuous Φ) (hΦ_supp : HasCompactSupport Φ)
    (hΦ_left : ∀ k ∈ localHyperspecialSubgroup F n v, ∀ h,
      Φ ((glOfAdicCompletion F n v k)⁻¹ * h) = Φ h)
    {B : ℝ} (hbound : ∀ (w : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ‖smoothAutomorphicConv μG ι Φ w g‖ ≤ B * ‖w.1‖)
    (x : H) :
    ∀ k ∈ localHyperspecialSubgroup F n v, ∀ g,
      adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound x
        (g * glOfAdicCompletion F n v k) =
      adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound x g := fun k hk g ↦ by
  rw [adelicExtendedConv_mul_right]
  exact adelicExtendedConv_congr_kernel μG hW_dense ι hι_cont (hΦ_left k hk) _ _ _ _ _ _ x g

end Extension

/-! ### 2. Smooth Matrix Lie Calculus, Enveloping Lifts, and Archimedean Splitting -/

section SmoothMatrixCalculus

open scoped Matrix.Norms.Operator
attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- Open subset $\mathrm{matUGL}(\mathbb{K}, n) =
\{ M \in M_n(\mathbb{K}) \mid \mathrm{IsUnit}(M) \}$ of invertible matrices. -/
@[expose] def matUGL (𝕂 : Type*) [Semiring 𝕂] (n : ℕ) : Set (Matrix (Fin n) (Fin n) 𝕂) :=
  { M | IsUnit M }

/-- Openness of `matUGL 𝕂 n` in $M_n(\mathbb{K})$ for $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$. -/
theorem isOpen_matUGL (𝕂 : Type*) [RCLike 𝕂] (n : ℕ) :
    IsOpen (matUGL 𝕂 n) :=
  Units.isOpen

/-- Infinitesimal left-shift derivative $(L_X \varphi)(M) = - D\varphi(M)(X M)$ generating
$u \mapsto \varphi(u^{-1} M)$ at $u = 1$. -/
def matLeftLieDeriv {𝕂 : Type*} [RCLike 𝕂] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) 𝕂) (φ : Matrix (Fin n) (Fin n) 𝕂 → ℂ)
    (M : Matrix (Fin n) (Fin n) 𝕂) : ℂ :=
  -fderiv ℝ φ M (X * M)

/-- Pointwise evaluation formula for `matLeftLieDeriv`. -/
@[simp, grind =]
theorem matLeftLieDeriv_apply {𝕂 : Type*} [RCLike 𝕂] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) 𝕂) (φ : Matrix (Fin n) (Fin n) 𝕂 → ℂ)
    (M : Matrix (Fin n) (Fin n) 𝕂) :
    matLeftLieDeriv X φ M = -fderiv ℝ φ M (X * M) := by
  rfl

/-- Continuous real-linear left matrix multiplication `M ↦ X * M`. -/
@[expose] def matLeftMulCLM {𝕂 : Type*} [RCLike 𝕂] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) 𝕂) :
    Matrix (Fin n) (Fin n) 𝕂 →L[ℝ] Matrix (Fin n) (Fin n) 𝕂 :=
  LinearMap.mkContinuous
    { toFun M := X * M
      map_add' := Matrix.mul_add X
      map_smul' r M := by
        rw [RingHom.id_apply, Matrix.mul_smul] }
    ‖X‖ fun M ↦ norm_mul_le X M

private def matRightMulCLM {𝕂 : Type*} [RCLike 𝕂] {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) 𝕂) :
    Matrix (Fin n) (Fin n) 𝕂 →L[ℝ] Matrix (Fin n) (Fin n) 𝕂 :=
  LinearMap.mkContinuous
    { toFun M := M * Y
      map_add' M₁ M₂ := Matrix.add_mul M₁ M₂ Y
      map_smul' r M := by rw [RingHom.id_apply, Matrix.smul_mul] }
    ‖Y‖ fun M ↦ (norm_mul_le M Y).trans_eq (mul_comm ‖M‖ ‖Y‖)

private lemma matRightMulCLM_apply {𝕂 : Type*} [RCLike 𝕂] {n : ℕ}
    (Y M : Matrix (Fin n) (Fin n) 𝕂) : matRightMulCLM Y M = M * Y :=
  rfl

lemma contDiff_apply_clm_dir {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : V → E} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (L : V →L[ℝ] V) :
    ContDiff ℝ (⊤ : ℕ∞) (fun M : V ↦ fderiv ℝ φ M (L M)) := by
  have hdf : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) :=
    contDiffOn_univ.mp ((contDiffOn_univ.mpr hφ).fderiv_of_isOpen isOpen_univ (by simp))
  exact isBoundedBilinearMap_apply.contDiff.comp (hdf.prodMk L.contDiff)

/-- Submodule of smooth compactly supported test functions $\varphi \in C_c^\infty(M_n(\mathbb{K}))$
supported inside the open general linear group `matUGL 𝕂 n`. -/
@[expose] def smoothUGLSubmodule (𝕂 : Type*) [RCLike 𝕂] (n : ℕ) :
    Submodule ℂ (Matrix (Fin n) (Fin n) 𝕂 → ℂ) where
  carrier := { φ | ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ matUGL 𝕂 n }
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' {φ₁ φ₂} h₁ h₂ :=
    ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, (tsupport_add φ₁ φ₂).trans (union_subset h₁.2.2 h₂.2.2)⟩
  smul_mem' c {φ} h :=
    ⟨h.1.const_smul c, h.2.1.smul_left,
      (tsupport_smul_subset_right (fun _ : Matrix (Fin n) (Fin n) 𝕂 ↦ c) φ).trans h.2.2⟩

/-- Smoothness of test functions in `smoothUGLSubmodule 𝕂 n`. -/
theorem contDiff_smoothUGL {𝕂 : Type*} [RCLike 𝕂] {n : ℕ}
    (φ : smoothUGLSubmodule 𝕂 n) : ContDiff ℝ (⊤ : ℕ∞) φ.1 :=
  φ.2.1

/-- Endomorphism of `smoothUGLSubmodule 𝕂 n` induced by `matLeftLieDeriv X`. -/
def matLeftLieEnd {𝕂 : Type*} [RCLike 𝕂] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) 𝕂) : Module.End ℂ (smoothUGLSubmodule 𝕂 n) where
  toFun φ :=
    ⟨matLeftLieDeriv X φ.1, by
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (matLeftLieDeriv X φ.1) :=
        (contDiff_apply_clm_dir φ.2.1 (matLeftMulCLM X)).neg
      have hts : tsupport (matLeftLieDeriv X φ.1) ⊆ tsupport φ.1 := by
        refine closure_minimal (fun M hM ↦ ?_) (isClosed_tsupport φ.1)
        by_contra hnot
        have hev : φ.1 =ᶠ[𝓝 M] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        refine (Function.mem_support.mp hM) ?_
        simp [matLeftLieDeriv_apply, hev.fderiv_eq]
      exact ⟨hcd,
        IsCompact.of_isClosed_subset φ.2.2.1 (isClosed_tsupport (matLeftLieDeriv X φ.1)) hts,
        hts.trans φ.2.2.2⟩⟩
  map_add' φ₁ φ₂ := Subtype.ext <| funext fun M ↦ by
    have hd₁ : DifferentiableAt ℝ φ₁.1 M := φ₁.2.1.contDiffAt.differentiableAt (by simp)
    have hd₂ : DifferentiableAt ℝ φ₂.1 M := φ₂.2.1.contDiffAt.differentiableAt (by simp)
    have heq : fderiv ℝ (φ₁.1 + φ₂.1) M = fderiv ℝ φ₁.1 M + fderiv ℝ φ₂.1 M :=
      (hd₁.hasFDerivAt.add hd₂.hasFDerivAt).fderiv
    change -fderiv ℝ (φ₁.1 + φ₂.1) M (X * M) = -fderiv ℝ φ₁.1 M (X * M) + -fderiv ℝ φ₂.1 M (X * M)
    rw [heq, add_apply, neg_add]
  map_smul' c φ := Subtype.ext <| funext fun M ↦ by
    have hd : DifferentiableAt ℝ φ.1 M := φ.2.1.contDiffAt.differentiableAt (by simp)
    have heq : fderiv ℝ (c • φ.1) M = c • fderiv ℝ φ.1 M :=
      (hd.hasFDerivAt.const_smul c).fderiv
    change -fderiv ℝ (c • φ.1) M (X * M) = c • (-fderiv ℝ φ.1 M (X * M))
    rw [heq, smul_apply, smul_neg]

/-- Evaluation formula for `matLeftLieEnd`. -/
@[simp, grind =]
theorem matLeftLieEnd_apply {𝕂 : Type*} [RCLike 𝕂] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) 𝕂) (φ : smoothUGLSubmodule 𝕂 n) (M : Matrix (Fin n) (Fin n) 𝕂) :
    (matLeftLieEnd X φ).1 M = matLeftLieDeriv X φ.1 M := by
  rfl

private lemma fderiv_apply_clm_at {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V → E} {M : V}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f M) (L : V →L[ℝ] V) (W : V) :
    fderiv ℝ (fun N ↦ fderiv ℝ f N (L N)) M W =
      fderiv ℝ (fderiv ℝ f) M W (L M) + fderiv ℝ f M (L W) := by
  obtain ⟨U, hU_nhds, hfU⟩ := hf.contDiffOn (m := (2 : ℕ)) (by simp) (by simp)
  obtain ⟨U₀, hU₀U, hU₀_open, hMU₀⟩ := _root_.mem_nhds_iff.mp hU_nhds
  have hdf_diff : DifferentiableAt ℝ (fderiv ℝ f) M :=
    ((hfU.mono hU₀U).fderiv_of_isOpen hU₀_open
      (m := (1 : ℕ)) le_rfl).differentiableOn_one.differentiableAt (hU₀_open.mem_nhds hMU₀)
  have hprod := (isBoundedBilinearMap_apply.hasFDerivAt (fderiv ℝ f M, L M)).comp M
    (hdf_diff.hasFDerivAt.prodMk L.hasFDerivAt)
  have heq : fderiv ℝ (fun N ↦ fderiv ℝ f N (L N)) M W =
      fderiv ℝ f M (L W) + fderiv ℝ (fderiv ℝ f) M W (L M) := by
    simpa [Function.comp_def] using congrArg (fun D : V →L[ℝ] E ↦ D W) hprod.fderiv
  exact heq.trans (add_comm _ _)

/-- **Lie Bracket Compatibility of `matLeftLieEnd`**: $[L_X, L_Y] = L_{X Y - Y X}$ on
`smoothUGLSubmodule 𝕂 n` by symmetry of second Fréchet derivatives. -/
theorem matLeftLieEnd_commutator {𝕂 : Type*} [RCLike 𝕂] {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) 𝕂) :
    matLeftLieEnd X * matLeftLieEnd Y - matLeftLieEnd Y * matLeftLieEnd X =
      matLeftLieEnd (X * Y - Y * X) := by
  ext φ M
  let LX := matLeftMulCLM X
  let LY := matLeftMulCLM Y
  have hXY : (matLeftLieEnd X (matLeftLieEnd Y φ)).1 M =
      fderiv ℝ (fderiv ℝ φ.1) M (X * M) (Y * M) + fderiv ℝ φ.1 M (Y * (X * M)) := by
    rw [matLeftLieEnd_apply, show (matLeftLieEnd Y φ).1 = fun N ↦ -fderiv ℝ φ.1 N (LY N) from rfl]
    change -fderiv ℝ (fun N ↦ -fderiv ℝ φ.1 N (LY N)) M (LX M) = _
    have hd : DifferentiableAt ℝ (fun N ↦ fderiv ℝ φ.1 N (LY N)) M :=
      (contDiff_apply_clm_dir φ.2.1 LY).contDiffAt.differentiableAt (by simp)
    have hneg_f : fderiv ℝ (fun N ↦ -fderiv ℝ φ.1 N (LY N)) M =
        -fderiv ℝ (fun N ↦ fderiv ℝ φ.1 N (LY N)) M :=
      hd.hasFDerivAt.fun_neg.fderiv
    rw [hneg_f, neg_apply, neg_neg]
    exact fderiv_apply_clm_at φ.2.1.contDiffAt LY (X * M)
  have hYX : (matLeftLieEnd Y (matLeftLieEnd X φ)).1 M =
      fderiv ℝ (fderiv ℝ φ.1) M (Y * M) (X * M) + fderiv ℝ φ.1 M (X * (Y * M)) := by
    rw [matLeftLieEnd_apply, show (matLeftLieEnd X φ).1 = fun N ↦ -fderiv ℝ φ.1 N (LX N) from rfl]
    change -fderiv ℝ (fun N ↦ -fderiv ℝ φ.1 N (LX N)) M (LY M) = _
    have hd : DifferentiableAt ℝ (fun N ↦ fderiv ℝ φ.1 N (LX N)) M :=
      (contDiff_apply_clm_dir φ.2.1 LX).contDiffAt.differentiableAt (by simp)
    have hneg_f : fderiv ℝ (fun N ↦ -fderiv ℝ φ.1 N (LX N)) M =
        -fderiv ℝ (fun N ↦ fderiv ℝ φ.1 N (LX N)) M :=
      hd.hasFDerivAt.fun_neg.fderiv
    rw [hneg_f, neg_apply, neg_neg]
    exact fderiv_apply_clm_at φ.2.1.contDiffAt LX (Y * M)
  have hsymm : fderiv ℝ (fderiv ℝ φ.1) M (X * M) (Y * M) =
      fderiv ℝ (fderiv ℝ φ.1) M (Y * M) (X * M) :=
    (φ.2.1.contDiffAt.isSymmSndFDerivAt (by simp)).eq (X * M) (Y * M)
  change (matLeftLieEnd X (matLeftLieEnd Y φ)).1 M - (matLeftLieEnd Y (matLeftLieEnd X φ)).1 M =
    -fderiv ℝ φ.1 M ((X * Y - Y * X) * M)
  rw [hXY, hYX, hsymm, Matrix.sub_mul, Matrix.mul_assoc X Y M, Matrix.mul_assoc Y X M, map_sub]
  ring

private lemma matLeftLieEnd_map_add {𝕂 : Type*} [RCLike 𝕂] {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) 𝕂) :
    matLeftLieEnd (X + Y) = matLeftLieEnd X + matLeftLieEnd Y := by
  ext φ M
  change -fderiv ℝ φ.1 M ((X + Y) * M) = -fderiv ℝ φ.1 M (X * M) + -fderiv ℝ φ.1 M (Y * M)
  rw [Matrix.add_mul, map_add, neg_add]

private lemma matLeftLieEnd_map_real_smul {𝕂 : Type*} [RCLike 𝕂] {n : ℕ}
    (r : ℝ) (X : Matrix (Fin n) (Fin n) 𝕂) :
    matLeftLieEnd (r • X) = (r : ℂ) • matLeftLieEnd X := by
  ext φ M
  change -fderiv ℝ φ.1 M ((r • X) * M) = (r : ℂ) * (-fderiv ℝ φ.1 M (X * M))
  rw [Matrix.smul_mul, (fderiv ℝ φ.1 M).map_smul r (X * M), Complex.real_smul, mul_neg]

/-- One-parameter matrix exponential subgroup $\exp(t X) \in \mathrm{GL}_n(\mathbb{K})$ for
$X \in M_n(\mathbb{K})$ and $t \in \mathbb{R}$. -/
def matExpGL {𝕂 : Type*} [RCLike 𝕂] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) 𝕂) (t : ℝ) : GL (Fin n) 𝕂 where
  val := NormedSpace.exp (t • X)
  inv := NormedSpace.exp ((-t) • X)
  val_inv :=
    (NormedSpace.exp_add_of_commute ((Commute.refl X).smul_left t |>.smul_right (-t))).symm.trans
      (by rw [← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero])
  inv_val :=
    (NormedSpace.exp_add_of_commute ((Commute.refl X).smul_left (-t) |>.smul_right t)).symm.trans
      (by rw [← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero])

/-- Underlying matrix of `matExpGL X t`. -/
@[simp, grind =]
theorem coe_matExpGL {𝕂 : Type*} [RCLike 𝕂] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) 𝕂) (t : ℝ) :
    (matExpGL X t : Matrix (Fin n) (Fin n) 𝕂) = NormedSpace.exp (t • X) := by
  rfl

/-- Underlying matrix of `(matExpGL X t)⁻¹`. -/
theorem coe_matExpGL_inv {𝕂 : Type*} [RCLike 𝕂] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) 𝕂) (t : ℝ) :
    ((matExpGL X t)⁻¹ : GL (Fin n) 𝕂).val = NormedSpace.exp ((-t) • X) := by
  rfl

end SmoothMatrixCalculus

section MatrixUEALifts

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Complexified universal enveloping algebra action of $U(\mathfrak{gl}_n(\mathbb{C}))$ on
`smoothUGLSubmodule ℝ n`. -/
def ueaMatEndReal (n : ℕ) :
    UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) →ₐ[ℂ]
      Module.End ℂ (smoothUGLSubmodule ℝ n) :=
  UniversalEnvelopingAlgebra.lift ℂ
    { toFun X := matLeftLieEnd (X.map Complex.re) + Complex.I • matLeftLieEnd (X.map Complex.im)
      map_add' X Y := by
        have hre : (X + Y).map Complex.re = X.map Complex.re + Y.map Complex.re := by
          ext i j
          exact Complex.add_re _ _
        have him : (X + Y).map Complex.im = X.map Complex.im + Y.map Complex.im := by
          ext i j
          exact Complex.add_im _ _
        rw [hre, him, matLeftLieEnd_map_add, matLeftLieEnd_map_add, smul_add]
        abel
      map_smul' c X := by
        have hre : (c • X).map Complex.re = c.re • X.map Complex.re - c.im • X.map Complex.im := by
          ext i j
          simp [Complex.mul_re, sub_eq_add_neg]
        have him : (c • X).map Complex.im = c.re • X.map Complex.im + c.im • X.map Complex.re := by
          ext i j
          simp [Complex.mul_im]
        have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
        rw [RingHom.id_apply, hre, him, sub_eq_add_neg, matLeftLieEnd_map_add,
          matLeftLieEnd_map_add, ← neg_smul, matLeftLieEnd_map_real_smul,
          matLeftLieEnd_map_real_smul, matLeftLieEnd_map_real_smul, matLeftLieEnd_map_real_smul]
        ext φ M
        simp only [LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add,
          Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg]
        conv_rhs => rw [hc]
        linear_combination -(c.im * (matLeftLieEnd (X.map Complex.im) φ).1 M) * Complex.I_sq
      map_lie' {X Y} := by
        let XR := X.map Complex.re
        let XI := X.map Complex.im
        let YR := Y.map Complex.re
        let YI := Y.map Complex.im
        have hbr_re : (X * Y - Y * X).map Complex.re =
            (XR * YR - YR * XR) - (XI * YI - YI * XI) :=
          Matrix.ext fun i j ↦ by
            simp only [XR, XI, YR, YI, Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply,
              Complex.sub_re, Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib]
            abel
        have hbr_im : (X * Y - Y * X).map Complex.im =
            (XR * YI - YI * XR) + (XI * YR - YR * XI) :=
          Matrix.ext fun i j ↦ by
            simp only [XR, XI, YR, YI, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
              Matrix.mul_apply, Complex.sub_im, Complex.im_sum, Complex.mul_im,
              Finset.sum_add_distrib]
            abel
        change matLeftLieEnd ((X * Y - Y * X).map Complex.re) +
            Complex.I • matLeftLieEnd ((X * Y - Y * X).map Complex.im) =
          (matLeftLieEnd XR + Complex.I • matLeftLieEnd XI) *
              (matLeftLieEnd YR + Complex.I • matLeftLieEnd YI) -
            (matLeftLieEnd YR + Complex.I • matLeftLieEnd YI) *
              (matLeftLieEnd XR + Complex.I • matLeftLieEnd XI)
        have hneg (A : Matrix (Fin n) (Fin n) ℝ) : matLeftLieEnd (-A) = -matLeftLieEnd A := by
          ext φ M
          change -fderiv ℝ φ.1 M ((-A) * M) = -(-fderiv ℝ φ.1 M (A * M))
          rw [neg_mul, map_neg]
        rw [hbr_re, sub_eq_add_neg, matLeftLieEnd_map_add, hneg, hbr_im, matLeftLieEnd_map_add,
          ← matLeftLieEnd_commutator XR YR, ← matLeftLieEnd_commutator XI YI,
          ← matLeftLieEnd_commutator XR YI, ← matLeftLieEnd_commutator XI YR]
        ext φ M
        simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.neg_apply, LinearMap.smul_apply, map_add, LinearMap.map_smul,
          Submodule.coe_add, Submodule.coe_sub, Submodule.coe_neg, Submodule.coe_smul_of_tower,
          Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination
          -(((matLeftLieEnd XI (matLeftLieEnd YI φ)).1 M -
            (matLeftLieEnd YI (matLeftLieEnd XI φ)).1 M)) * Complex.I_sq }

/-- Evaluation of `ueaMatEndReal` on Lie algebra generators. -/
theorem ueaMatEndReal_ι (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    ueaMatEndReal n (UniversalEnvelopingAlgebra.ι ℂ X) =
      matLeftLieEnd (X.map Complex.re) + Complex.I • matLeftLieEnd (X.map Complex.im) :=
  UniversalEnvelopingAlgebra.lift_ι_apply _ _ X

/-- Holomorphic Wirtinger universal enveloping algebra action of $U(\mathfrak{gl}_n(\mathbb{C}))$
on `smoothUGLSubmodule ℂ n`, sending $X \mapsto \frac{1}{2}(L_X - i L_{i X})$. -/
def ueaMatEndHol (n : ℕ) :
    UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) →ₐ[ℂ]
      Module.End ℂ (smoothUGLSubmodule ℂ n) :=
  UniversalEnvelopingAlgebra.lift ℂ
    { toFun X := (2⁻¹ : ℂ) • (matLeftLieEnd X - Complex.I • matLeftLieEnd (Complex.I • X))
      map_add' X Y := by
        rw [smul_add, matLeftLieEnd_map_add, matLeftLieEnd_map_add, smul_add]
        ext φ M
        simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      map_smul' c X := by
        have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
        have hcX : c • X = c.re • X + c.im • (Complex.I • X) :=
          Matrix.ext fun i j ↦ by
            simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.real_smul]
            conv_lhs => rw [hc]
            ring
        have hIcX : Complex.I • (c • X) = c.re • (Complex.I • X) + (-c.im) • X :=
          Matrix.ext fun i j ↦ by
            simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.real_smul,
              Complex.ofReal_neg]
            conv_lhs => rw [hc]
            linear_combination (c.im : ℂ) * X i j * Complex.I_sq
        rw [RingHom.id_apply, hIcX, hcX, matLeftLieEnd_map_add, matLeftLieEnd_map_add,
          matLeftLieEnd_map_real_smul, matLeftLieEnd_map_real_smul,
          matLeftLieEnd_map_real_smul, matLeftLieEnd_map_real_smul]
        ext φ M
        simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg]
        conv_rhs => rw [hc]
        linear_combination
          (2⁻¹ : ℂ) * c.im * (matLeftLieEnd (Complex.I • X) φ).1 M * Complex.I_sq
      map_lie' {X Y} := by
        have hb1 : (Complex.I • X) * Y - Y * (Complex.I • X) = Complex.I • (X * Y - Y * X) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
        have hb2 : X * (Complex.I • Y) - (Complex.I • Y) * X = Complex.I • (X * Y - Y * X) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
        have hb3 : (Complex.I • X) * (Complex.I • Y) - (Complex.I • Y) * (Complex.I • X) =
            (-1 : ℝ) • (X * Y - Y * X) :=
          Matrix.ext fun i j ↦ by
            simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
              Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one]
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            linear_combination (X i k * Y k j - Y i k * X k j) * Complex.I_sq
        change (2⁻¹ : ℂ) • (matLeftLieEnd (X * Y - Y * X) -
            Complex.I • matLeftLieEnd (Complex.I • (X * Y - Y * X))) =
          ((2⁻¹ : ℂ) • (matLeftLieEnd X - Complex.I • matLeftLieEnd (Complex.I • X))) *
              ((2⁻¹ : ℂ) • (matLeftLieEnd Y - Complex.I • matLeftLieEnd (Complex.I • Y))) -
            ((2⁻¹ : ℂ) • (matLeftLieEnd Y - Complex.I • matLeftLieEnd (Complex.I • Y))) *
              ((2⁻¹ : ℂ) • (matLeftLieEnd X - Complex.I • matLeftLieEnd (Complex.I • X)))
        have hc0 := matLeftLieEnd_commutator X Y
        have hc1 : matLeftLieEnd (Complex.I • X) * matLeftLieEnd Y -
            matLeftLieEnd Y * matLeftLieEnd (Complex.I • X) =
            matLeftLieEnd (Complex.I • (X * Y - Y * X)) :=
          hb1 ▸ matLeftLieEnd_commutator (Complex.I • X) Y
        have hc2 : matLeftLieEnd X * matLeftLieEnd (Complex.I • Y) -
            matLeftLieEnd (Complex.I • Y) * matLeftLieEnd X =
            matLeftLieEnd (Complex.I • (X * Y - Y * X)) :=
          hb2 ▸ matLeftLieEnd_commutator X (Complex.I • Y)
        have hc3 : matLeftLieEnd (Complex.I • X) * matLeftLieEnd (Complex.I • Y) -
            matLeftLieEnd (Complex.I • Y) * matLeftLieEnd (Complex.I • X) =
            ((-1 : ℝ) : ℂ) • matLeftLieEnd (X * Y - Y * X) :=
          (hb3 ▸ matLeftLieEnd_commutator (Complex.I • X) (Complex.I • Y)).trans
            (matLeftLieEnd_map_real_smul (-1) (X * Y - Y * X))
        have expand :
            ((2⁻¹ : ℂ) • (matLeftLieEnd X - Complex.I • matLeftLieEnd (Complex.I • X))) *
                ((2⁻¹ : ℂ) • (matLeftLieEnd Y - Complex.I • matLeftLieEnd (Complex.I • Y))) -
              ((2⁻¹ : ℂ) • (matLeftLieEnd Y - Complex.I • matLeftLieEnd (Complex.I • Y))) *
                ((2⁻¹ : ℂ) • (matLeftLieEnd X - Complex.I • matLeftLieEnd (Complex.I • X))) =
            (4⁻¹ : ℂ) • ((matLeftLieEnd X * matLeftLieEnd Y -
                matLeftLieEnd Y * matLeftLieEnd X) -
              Complex.I • (matLeftLieEnd (Complex.I • X) * matLeftLieEnd Y -
                matLeftLieEnd Y * matLeftLieEnd (Complex.I • X)) -
              Complex.I • (matLeftLieEnd X * matLeftLieEnd (Complex.I • Y) -
                matLeftLieEnd (Complex.I • Y) * matLeftLieEnd X) +
              (Complex.I * Complex.I) • (matLeftLieEnd (Complex.I • X) *
                matLeftLieEnd (Complex.I • Y) -
                matLeftLieEnd (Complex.I • Y) * matLeftLieEnd (Complex.I • X))) := by
          ext φ M
          simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply,
            LinearMap.smul_apply, map_sub, LinearMap.map_smul,
            Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower,
            Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [expand, hc0, hc1, hc2, hc3, Complex.I_mul_I]
        ext φ M
        simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Complex.ofReal_neg, Complex.ofReal_one]
        ring }

/-- Evaluation of `ueaMatEndHol` on Lie algebra generators. -/
theorem ueaMatEndHol_ι (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    ueaMatEndHol n (UniversalEnvelopingAlgebra.ι ℂ X) =
      (2⁻¹ : ℂ) • (matLeftLieEnd X - Complex.I • matLeftLieEnd (Complex.I • X)) :=
  UniversalEnvelopingAlgebra.lift_ι_apply _ _ X

end MatrixUEALifts

section ArchimedeanPlaceSplitting

private def placeSplitMatMk {F : Type*} [Field F] [NumberField F] {n : ℕ} (w : InfinitePlace F)
    (Mw : Matrix (Fin n) (Fin n) w.Completion)
    (Maway : (v : { v : InfinitePlace F // v ≠ w }) → Matrix (Fin n) (Fin n) v.1.Completion)
    (Mfin : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F)) :
    Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) :=
  fun i j ↦
    have := Classical.decEq (InfinitePlace F)
    (fun v : InfinitePlace F ↦ if hv : v = w then hv ▸ Mw i j else Maway ⟨v, hv⟩ i j, Mfin i j)

private def evalInfPlaceRingHom (F : Type*) [Field F] [NumberField F] (v : InfinitePlace F) :
    AdeleRing (𝓞 F) F →+* v.Completion :=
  (Pi.evalRingHom (fun u : InfinitePlace F ↦ u.Completion) v).comp
    (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))

private lemma evalInfPlaceRingHom_apply {F : Type*} [Field F] [NumberField F]
    (v : InfinitePlace F) (a : AdeleRing (𝓞 F) F) :
    evalInfPlaceRingHom F v a = a.1 v :=
  rfl

private lemma snd_adele_apply {F : Type*} [Field F] [NumberField F] (a : AdeleRing (𝓞 F) F) :
    RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F) a = a.2 :=
  rfl

private lemma placeSplitMatMk_one {F : Type*} [Field F] [NumberField F] (n : ℕ)
    (w : InfinitePlace F) :
    placeSplitMatMk (n := n) w 1 (fun _ ↦ 1) 1 = 1 :=
  Matrix.ext fun i j ↦ Prod.ext
    (funext fun v ↦ by
      dsimp only [placeSplitMatMk]
      by_cases hij : i = j
      · subst hij
        split_ifs with hv
        · subst hv
          simp only [Matrix.one_apply_eq]
          rfl
        · simp only [Matrix.one_apply_eq]
          rfl
      · split_ifs with hv
        · subst hv
          simp only [Matrix.one_apply_ne hij]
          rfl
        · simp only [Matrix.one_apply_ne hij]
          rfl)
    (by
      dsimp only [placeSplitMatMk]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.one_apply_eq]
        rfl
      · simp only [Matrix.one_apply_ne hij]
        rfl)

private lemma placeSplitMatMk_mul {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (w : InfinitePlace F)
    (Aw Bw : Matrix (Fin n) (Fin n) w.Completion)
    (Aaway Baway : (v : { v : InfinitePlace F // v ≠ w }) → Matrix (Fin n) (Fin n) v.1.Completion)
    (Afin Bfin : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F)) :
    placeSplitMatMk w Aw Aaway Afin * placeSplitMatMk w Bw Baway Bfin =
      placeSplitMatMk w (Aw * Bw) (fun v ↦ Aaway v * Baway v) (Afin * Bfin) :=
  Matrix.ext fun i j ↦ Prod.ext
    (funext fun v ↦ by
      change evalInfPlaceRingHom F v
          ((placeSplitMatMk w Aw Aaway Afin * placeSplitMatMk w Bw Baway Bfin) i j) =
        (placeSplitMatMk w (Aw * Bw) (fun v' ↦ Aaway v' * Baway v') (Afin * Bfin) i j).1 v
      rw [Matrix.mul_apply, map_sum]
      simp only [map_mul, evalInfPlaceRingHom_apply, placeSplitMatMk]
      split_ifs with hv
      · subst hv
        simp [Matrix.mul_apply]
      · simp [Matrix.mul_apply])
    (by
      change RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)
          ((placeSplitMatMk w Aw Aaway Afin * placeSplitMatMk w Bw Baway Bfin) i j) =
        (Afin * Bfin) i j
      rw [Matrix.mul_apply, map_sum, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ ↦ map_mul _ _ _)

private lemma continuous_placeSplitMatMk {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (w : InfinitePlace F) :
    Continuous (fun q : Matrix (Fin n) (Fin n) w.Completion ×
      ((v : { v : InfinitePlace F // v ≠ w }) → Matrix (Fin n) (Fin n) v.1.Completion) ×
      Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F) ↦
        placeSplitMatMk w q.1 q.2.1 q.2.2) := by
  refine continuous_matrix fun i j ↦ Continuous.prodMk (continuous_pi fun v ↦ ?_) ?_
  · by_cases hv : v = w
    · subst hv
      change Continuous fun q : Matrix (Fin n) (Fin n) v.Completion ×
          ((v' : { v' : InfinitePlace F // v' ≠ v }) → Matrix (Fin n) (Fin n) v'.1.Completion) ×
          Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F) ↦
        (placeSplitMatMk v q.1 q.2.1 q.2.2 i j).1 v
      simp only [placeSplitMatMk, ↓reduceDIte]
      exact continuous_fst.matrix_elem i j
    · change Continuous fun q : Matrix (Fin n) (Fin n) w.Completion ×
          ((v' : { v' : InfinitePlace F // v' ≠ w }) → Matrix (Fin n) (Fin n) v'.1.Completion) ×
          Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F) ↦
        (placeSplitMatMk w q.1 q.2.1 q.2.2 i j).1 v
      simp only [placeSplitMatMk, hv, ↓reduceDIte]
      exact ((continuous_apply (⟨v, hv⟩ : { v' : InfinitePlace F // v' ≠ w })).comp
        (continuous_fst.comp continuous_snd)).matrix_elem i j
  · exact (continuous_snd.comp continuous_snd).matrix_elem i j

private def archPlaceMatMonoidHom (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (w : InfinitePlace F) :
    Matrix (Fin n) (Fin n) w.Completion →* Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) where
  toFun M := placeSplitMatMk w M (fun _ ↦ 1) 1
  map_one' := placeSplitMatMk_one n w
  map_mul' A B := by
    rw [placeSplitMatMk_mul]
    simp

/-- Single-place archimedean group embedding $\mathrm{GL}_n(F_w) \to \mathrm{GL}_n(\mathbb{A}_F)$
placing $1$ at all other places. -/
def archPlaceGLEmb (F : Type*) [Field F] [NumberField F] (n : ℕ) (w : InfinitePlace F) :
    GL (Fin n) w.Completion →* GL (Fin n) (AdeleRing (𝓞 F) F) :=
  Units.map (archPlaceMatMonoidHom F n w)

/-- Infinite-adele coordinate formula for `archPlaceGLEmb F n w u`. -/
theorem archPlaceGLEmb_fst_apply {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} (u : GL (Fin n) w.Completion) (i k : Fin n) (v : InfinitePlace F) :
    (((archPlaceGLEmb F n w u).val i k).1 v) =
      @dite _ (v = w) (Classical.propDecidable _) (fun hv ↦ hv ▸ u.val i k)
        (fun _ ↦ (1 : Matrix (Fin n) (Fin n) v.Completion) i k) := by
  by_cases hv : v = w
  · subst hv
    simp [archPlaceGLEmb, archPlaceMatMonoidHom, placeSplitMatMk]
  · simp [archPlaceGLEmb, archPlaceMatMonoidHom, placeSplitMatMk, hv]

/-- Continuity of `archPlaceGLEmb`. -/
theorem continuous_archPlaceGLEmb (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (w : InfinitePlace F) :
    Continuous (archPlaceGLEmb F n w) := by
  let c_away : Matrix (Fin n) (Fin n) w.Completion →
      ((v : { v : InfinitePlace F // v ≠ w }) → Matrix (Fin n) (Fin n) v.1.Completion) :=
    fun _ _ ↦ 1
  let c_fin : Matrix (Fin n) (Fin n) w.Completion →
      Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F) :=
    fun _ ↦ 1
  have hmat : Continuous (archPlaceMatMonoidHom F n w) :=
    (continuous_placeSplitMatMk w).comp
      (continuous_id.prodMk ((continuous_const : Continuous c_away).prodMk
        (continuous_const : Continuous c_fin)))
  exact Units.continuous_iff.mpr
    ⟨hmat.comp Units.continuous_val, hmat.comp (Units.continuous_val.comp continuous_inv)⟩

/-- Group projection $\mathrm{GL}_n(\mathbb{A}_F) \to \mathrm{GL}_n(F_w)$ onto an archimedean
place $w$. -/
def glProjCompletion (F : Type*) [Field F] [NumberField F] (n : ℕ) (w : InfinitePlace F) :
    GL (Fin n) (AdeleRing (𝓞 F) F) →* GL (Fin n) w.Completion :=
  Matrix.GeneralLinearGroup.map
    ((Pi.evalRingHom (fun v : InfinitePlace F ↦ v.Completion) w).comp
      (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)))

/-- Entrywise evaluation of `glProjCompletion`. -/
theorem glProjCompletion_val_apply (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (w : InfinitePlace F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (i j : Fin n) :
    (glProjCompletion F n w g).val i j = (g.val i j).1 w := by rfl

lemma continuous_glProjCompletion (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (w : InfinitePlace F) :
    Continuous (glProjCompletion F n w) := by
  have heval : Continuous (fun a : AdeleRing (𝓞 F) F ↦ a.1 w) :=
    (continuous_apply w).comp continuous_fst
  exact Units.continuous_iff.mpr
    ⟨Units.continuous_val.matrix_map heval,
      (Units.continuous_val.comp continuous_inv).matrix_map heval⟩

/-- Complementary away-from-$w$ factor $\prod_{v \neq w} \mathrm{GL}_n(F_v) \times
\mathrm{GL}_n(\mathbb{A}_{F, \mathrm{fin}})$. -/
abbrev AwayArchFinGL (F : Type*) [Field F] [NumberField F] (n : ℕ) (w : InfinitePlace F) :
    Type _ :=
  ((v : { v : InfinitePlace F // v ≠ w }) → GL (Fin n) v.1.Completion) ×
    GL (Fin n) (FiniteAdeleRing (𝓞 F) F)

/-- Group projection $\mathrm{GL}_n(\mathbb{A}_F) \to \mathrm{AwayArchFinGL}(F, n, w)$ onto all
places other than $w$. -/
def awayPlaceGLProj (F : Type*) [Field F] [NumberField F] (n : ℕ) (w : InfinitePlace F) :
    GL (Fin n) (AdeleRing (𝓞 F) F) →* AwayArchFinGL F n w :=
  (MonoidHom.pi fun v : { v : InfinitePlace F // v ≠ w } ↦ glProjCompletion F n v.1).prod
    (Matrix.GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)))

/-- Entrywise archimedean evaluation of `awayPlaceGLProj`. -/
theorem awayPlaceGLProj_fst_val_apply (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (w : InfinitePlace F) (g : GL (Fin n) (AdeleRing (𝓞 F) F))
    (v : { v : InfinitePlace F // v ≠ w }) (i j : Fin n) :
    ((awayPlaceGLProj F n w g).1 v).val i j = (g.val i j).1 v.1 := by rfl

/-- Entrywise finite-adele evaluation of `awayPlaceGLProj`. -/
theorem awayPlaceGLProj_snd_val_apply (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (w : InfinitePlace F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (i j : Fin n) :
    (awayPlaceGLProj F n w g).2.val i j = (g.val i j).2 := by rfl

lemma continuous_awayPlaceGLProj (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (w : InfinitePlace F) :
    Continuous (awayPlaceGLProj F n w) :=
  (continuous_pi fun v ↦ continuous_glProjCompletion F n v.1).prodMk
    (Units.continuous_iff.mpr
      ⟨Units.continuous_val.matrix_map continuous_snd,
        (Units.continuous_val.comp continuous_inv).matrix_map continuous_snd⟩)

/-- Splitting identity `glProjCompletion ∘ archPlaceGLEmb = id`. -/
@[simp, grind =]
theorem glProjCompletion_archPlaceGLEmb (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (w : InfinitePlace F) (u : GL (Fin n) w.Completion) :
    glProjCompletion F n w (archPlaceGLEmb F n w u) = u :=
  Units.ext <| Matrix.ext fun i j ↦ by
    change ((placeSplitMatMk w u.val (fun _ ↦ 1) 1 i j).1 w) = u.val i j
    simp [placeSplitMatMk]

lemma awayPlaceGLProj_archPlaceGLEmb (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (w : InfinitePlace F) (u : GL (Fin n) w.Completion) :
    awayPlaceGLProj F n w (archPlaceGLEmb F n w u) = 1 := by
  refine Prod.ext (funext fun v ↦ Units.ext <| Matrix.ext fun i j ↦ ?_)
    (Units.ext <| Matrix.ext fun i j ↦ rfl)
  change ((placeSplitMatMk w u.val (fun _ ↦ 1) 1 i j).1 v.1) =
    (1 : Matrix (Fin n) (Fin n) v.1.Completion) i j
  simp [placeSplitMatMk, v.2]

/-- **Conjugation Intertwining Law of `archPlaceGLEmb`**: for all
$g \in \mathrm{GL}_n(\mathbb{A}_F)$ and $u \in \mathrm{GL}_n(F_w)$,
$\iota_w(u) g = g \iota_w(g_w^{-1} u g_w)$. -/
theorem archPlaceGLEmb_conj_mul (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (w : InfinitePlace F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (u : GL (Fin n) w.Completion) :
    archPlaceGLEmb F n w u * g =
      g * archPlaceGLEmb F n w ((glProjCompletion F n w g)⁻¹ * u * glProjCompletion F n w g) := by
  have hw_eq : u * glProjCompletion F n w g =
      glProjCompletion F n w g *
        ((glProjCompletion F n w g)⁻¹ * u * glProjCompletion F n w g) := by
    group
  have hw_mat := congrArg Units.val hw_eq
  refine Units.ext <| Matrix.ext fun i j ↦ Prod.ext (funext fun v ↦ ?_) ?_
  · change evalInfPlaceRingHom F v ((archPlaceGLEmb F n w u * g).val i j) =
      evalInfPlaceRingHom F v
        ((g * archPlaceGLEmb F n w
          ((glProjCompletion F n w g)⁻¹ * u * glProjCompletion F n w g)).val i j)
    rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, map_sum, map_sum]
    simp only [(evalInfPlaceRingHom F v).map_mul, evalInfPlaceRingHom_apply]
    change (∑ k : Fin n,
        (placeSplitMatMk w u.val (fun _ ↦ 1) 1 i k).1 v * (g.val k j).1 v) =
      ∑ k : Fin n, (g.val i k).1 v *
        (placeSplitMatMk w
          ((glProjCompletion F n w g)⁻¹ * u * glProjCompletion F n w g).val
          (fun _ ↦ 1) 1 k j).1 v
    by_cases hv : v = w
    · subst hv
      simp only [placeSplitMatMk, ↓reduceDIte]
      exact congrFun (congrFun hw_mat i) j
    · simp only [placeSplitMatMk, hv, ↓reduceDIte]
      change ((1 : Matrix (Fin n) (Fin n) v.Completion) * (g.val.map fun a ↦ a.1 v)) i j =
        ((g.val.map fun a ↦ a.1 v) * (1 : Matrix (Fin n) (Fin n) v.Completion)) i j
      rw [Matrix.one_mul, Matrix.mul_one]
  · change RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)
        ((archPlaceGLEmb F n w u * g).val i j) =
      RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)
        ((g * archPlaceGLEmb F n w
          ((glProjCompletion F n w g)⁻¹ * u * glProjCompletion F n w g)).val i j)
    rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, map_sum, map_sum]
    simp only [(RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)).map_mul,
      snd_adele_apply]
    change ((1 : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F)) * (g.val.map Prod.snd)) i j =
      ((g.val.map Prod.snd) * (1 : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F))) i j
    rw [Matrix.one_mul, Matrix.mul_one]

private def placeSplitInvFun {F : Type*} [Field F] [NumberField F] {n : ℕ} (w : InfinitePlace F)
    (p : GL (Fin n) w.Completion × AwayArchFinGL F n w) :
    GL (Fin n) (AdeleRing (𝓞 F) F) where
  val := placeSplitMatMk w p.1.val (fun v ↦ (p.2.1 v).val) p.2.2.val
  inv := placeSplitMatMk w (p.1⁻¹).val (fun v ↦ ((p.2.1 v)⁻¹).val) (p.2.2⁻¹).val
  val_inv := by
    rw [placeSplitMatMk_mul]
    have h1 : p.1.val * (p.1⁻¹).val = 1 := Units.mul_inv p.1
    have h2 : (fun v ↦ (p.2.1 v).val * ((p.2.1 v)⁻¹).val) = fun _ ↦ 1 :=
      funext fun v ↦ Units.mul_inv (p.2.1 v)
    have h3 : p.2.2.val * (p.2.2⁻¹).val = 1 := Units.mul_inv p.2.2
    rw [h1, h2, h3, placeSplitMatMk_one]
  inv_val := by
    rw [placeSplitMatMk_mul]
    have h1 : (p.1⁻¹).val * p.1.val = 1 := Units.inv_mul p.1
    have h2 : (fun v ↦ ((p.2.1 v)⁻¹).val * (p.2.1 v).val) = fun _ ↦ 1 :=
      funext fun v ↦ Units.inv_mul (p.2.1 v)
    have h3 : (p.2.2⁻¹).val * p.2.2.val = 1 := Units.inv_mul p.2.2
    rw [h1, h2, h3, placeSplitMatMk_one]

private lemma continuous_placeSplitInvFun {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (w : InfinitePlace F) :
    Continuous (placeSplitInvFun (F := F) (n := n) w) := by
  let P := GL (Fin n) w.Completion × AwayArchFinGL F n w
  have hc1 : Continuous (fun p : P ↦ p.1.val) := Units.continuous_val.comp continuous_fst
  have hc2 : Continuous (fun p : P ↦ fun v : { v : InfinitePlace F // v ≠ w } ↦ (p.2.1 v).val) :=
    continuous_pi fun v ↦
      Units.continuous_val.comp ((continuous_apply v).comp (continuous_fst.comp continuous_snd))
  have hc3 : Continuous (fun p : P ↦ p.2.2.val) :=
    Units.continuous_val.comp (continuous_snd.comp continuous_snd)
  have hi1 : Continuous (fun p : P ↦ (p.1⁻¹).val) :=
    (Units.continuous_val.comp continuous_inv).comp continuous_fst
  have hi2 : Continuous
      (fun p : P ↦ fun v : { v : InfinitePlace F // v ≠ w } ↦ ((p.2.1 v)⁻¹).val) :=
    continuous_pi fun v ↦ (Units.continuous_val.comp continuous_inv).comp
      ((continuous_apply v).comp (continuous_fst.comp continuous_snd))
  have hi3 : Continuous (fun p : P ↦ (p.2.2⁻¹).val) :=
    (Units.continuous_val.comp continuous_inv).comp (continuous_snd.comp continuous_snd)
  exact Units.continuous_iff.mpr
    ⟨(continuous_placeSplitMatMk w).comp (hc1.prodMk (hc2.prodMk hc3)),
      (continuous_placeSplitMatMk w).comp (hi1.prodMk (hi2.prodMk hi3))⟩

/-- Topological splitting homeomorphism $\mathrm{GL}_n(\mathbb{A}_F) \simeq_t
\mathrm{GL}_n(F_w) \times \mathrm{AwayArchFinGL}(F, n, w)$. -/
def adelicGLPlaceSplitHomeomorph (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (w : InfinitePlace F) :
    GL (Fin n) (AdeleRing (𝓞 F) F) ≃ₜ GL (Fin n) w.Completion × AwayArchFinGL F n w where
  toFun g := (glProjCompletion F n w g, awayPlaceGLProj F n w g)
  invFun := placeSplitInvFun w
  left_inv g := Units.ext <| Matrix.ext fun i j ↦ Prod.ext
    (funext fun v ↦ by
      change (placeSplitMatMk w (glProjCompletion F n w g).val
        (fun v' ↦ (awayPlaceGLProj F n w g |>.1 v').val)
        (awayPlaceGLProj F n w g).2.val i j).1 v = (g.val i j).1 v
      dsimp only [placeSplitMatMk]
      split_ifs with hv
      · subst hv
        rfl
      · rfl)
    rfl
  right_inv p := by
    refine Prod.ext (Units.ext <| Matrix.ext fun i j ↦ ?_)
      (Prod.ext (funext fun v ↦ Units.ext <| Matrix.ext fun i j ↦ ?_)
        (Units.ext <| Matrix.ext fun i j ↦ rfl))
    · change (placeSplitMatMk w p.1.val (fun v' ↦ (p.2.1 v').val) p.2.2.val i j).1 w = p.1.val i j
      simp [placeSplitMatMk]
    · change (placeSplitMatMk w p.1.val (fun v' ↦ (p.2.1 v').val) p.2.2.val i j).1 v.1 =
        (p.2.1 v).val i j
      simp [placeSplitMatMk, v.2]
  continuous_toFun := (continuous_glProjCompletion F n w).prodMk (continuous_awayPlaceGLProj F n w)
  continuous_invFun := continuous_placeSplitInvFun w

/-- Forward evaluation of `adelicGLPlaceSplitHomeomorph`. -/
@[simp, grind =]
theorem adelicGLPlaceSplitHomeomorph_apply (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (w : InfinitePlace F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    adelicGLPlaceSplitHomeomorph F n w g = (glProjCompletion F n w g, awayPlaceGLProj F n w g) := by
  rfl

private lemma isClosedEmbedding_awayArchFinGL (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (w : InfinitePlace F) :
    Topology.IsClosedEmbedding
      (fun z : AwayArchFinGL F n w ↦ (adelicGLPlaceSplitHomeomorph F n w).symm (1, z)) := by
  have : T2Space (Matrix (Fin n) (Fin n) w.Completion) :=
    inferInstanceAs (T2Space (Fin n → Fin n → w.Completion))
  have : T2Space (Matrix (Fin n) (Fin n) w.Completion)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.t2Space
  have : T2Space (GL (Fin n) w.Completion) := Units.isEmbedding_embedProduct.t2Space
  have hslice : Topology.IsClosedEmbedding
      (fun z : AwayArchFinGL F n w ↦ ((1 : GL (Fin n) w.Completion), z)) :=
    { toIsInducing := Topology.IsInducing.of_comp
        (continuous_const.prodMk continuous_id) continuous_snd Topology.IsInducing.id
      injective := fun _ _ h ↦ (Prod.mk.inj h).2
      isClosed_range := by
        have hr : Set.range (fun z : AwayArchFinGL F n w ↦ ((1 : GL (Fin n) w.Completion), z)) =
            ({1} : Set (GL (Fin n) w.Completion)) ×ˢ Set.univ := by
          ext ⟨a, z⟩
          simp [eq_comm]
        rw [hr]
        exact isClosed_singleton.prod isClosed_univ }
  exact (adelicGLPlaceSplitHomeomorph F n w).symm.isClosedEmbedding.comp hslice

/-- Hausdorff separation on `AwayArchFinGL F n w`. -/
theorem t2Space_awayArchFinGL (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (w : InfinitePlace F) :
    T2Space (AwayArchFinGL F n w) := by
  have : T2Space (GL (Fin n) (AdeleRing (𝓞 F) F)) := QuotientHaar.t2Space_adelicGL F n
  exact (isClosedEmbedding_awayArchFinGL F n w).t2Space

/-- Local compactness of `AwayArchFinGL F n w`. -/
theorem locallyCompactSpace_awayArchFinGL (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (w : InfinitePlace F) :
    LocallyCompactSpace (AwayArchFinGL F n w) := by
  have : LocallyCompactSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    QuotientHaar.locallyCompactSpace_adelicGL F n
  exact (isClosedEmbedding_awayArchFinGL F n w).locallyCompactSpace

/-- Factorized kernel $\Phi(g) = \varphi(e(g_w)) \cdot \psi(g^w)$ on $\mathrm{GL}_n(\mathbb{A}_F)$
along a ring isomorphism $e : F_w \simeq_{+*} \mathbb{K}$. -/
def placeFactorKernel {F : Type*} [Field F] [NumberField F] {n : ℕ} {w : InfinitePlace F}
    {𝕂 : Type*} [CommRing 𝕂] (e : w.Completion ≃+* 𝕂)
    (φ : Matrix (Fin n) (Fin n) 𝕂 → ℂ) (ψ : AwayArchFinGL F n w → ℂ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) : ℂ :=
  φ ((glProjCompletion F n w g).val.map e) * ψ (awayPlaceGLProj F n w g)

/-- Pointwise evaluation formula for `placeFactorKernel`. -/
@[simp, grind =]
theorem placeFactorKernel_apply {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [CommRing 𝕂] (e : w.Completion ≃+* 𝕂)
    (φ : Matrix (Fin n) (Fin n) 𝕂 → ℂ) (ψ : AwayArchFinGL F n w → ℂ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    placeFactorKernel e φ ψ g =
      φ ((glProjCompletion F n w g).val.map e) * ψ (awayPlaceGLProj F n w g) := by
  rfl

/-- Continuity of `placeFactorKernel e φ ψ`. -/
theorem continuous_placeFactorKernel {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [CommRing 𝕂] [TopologicalSpace 𝕂]
    {e : w.Completion ≃+* 𝕂} (he : Continuous e)
    {φ : Matrix (Fin n) (Fin n) 𝕂 → ℂ} (hφ : Continuous φ)
    {ψ : AwayArchFinGL F n w → ℂ} (hψ : Continuous ψ) :
    Continuous (placeFactorKernel e φ ψ) :=
  (hφ.comp ((Units.continuous_val.comp (continuous_glProjCompletion F n w)).matrix_map he)).mul
    (hψ.comp (continuous_awayPlaceGLProj F n w))

end ArchimedeanPlaceSplitting

section FactorizedSmoothDifferentiation

open scoped Matrix.Norms.Operator
attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- Compact support of `placeFactorKernel e φ.1 ψ` for $\varphi \in \mathrm{smoothUGLSubmodule}\
\mathbb{K}\ n$ and compactly supported $\psi$. -/
theorem hasCompactSupport_placeFactorKernel {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂]
    {e : w.Completion ≃+* 𝕂} (he_symm : Continuous e.symm)
    (φ : smoothUGLSubmodule 𝕂 n) {ψ : AwayArchFinGL F n w → ℂ} (hψ_supp : HasCompactSupport ψ) :
    HasCompactSupport (placeFactorKernel e φ.1 ψ) := by
  let K_GL : Set (GL (Fin n) 𝕂) := (Units.val : GL (Fin n) 𝕂 → Matrix (Fin n) (Fin n) 𝕂) ⁻¹'
    tsupport φ.1
  have hpair_cont : ContinuousOn
      (fun M : Matrix (Fin n) (Fin n) 𝕂 ↦ (M, MulOpposite.op (Ring.inverse M))) (tsupport φ.1) := by
    refine continuousOn_id.prodMk (MulOpposite.continuous_op.comp_continuousOn fun M hM ↦ ?_)
    obtain ⟨u, rfl⟩ := φ.2.2.2 hM
    exact (contDiffAt_ringInverse ℝ (n := (⊤ : ℕ∞)) u).continuousAt.continuousWithinAt
  have himg_eq : (Units.embedProduct (Matrix (Fin n) (Fin n) 𝕂)) '' K_GL =
      (fun M : Matrix (Fin n) (Fin n) 𝕂 ↦ (M, MulOpposite.op (Ring.inverse M))) ''
        tsupport φ.1 := by
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.val, hu, by simp [Units.embedProduct]⟩
    · rintro ⟨M, hM, rfl⟩
      obtain ⟨u, rfl⟩ := φ.2.2.2 hM
      exact ⟨u, hM, by simp [Units.embedProduct]⟩
  have hK_GL_comp : IsCompact K_GL :=
    Units.isInducing_embedProduct.isCompact_iff.mpr
      (himg_eq ▸ φ.2.2.1.image_of_continuousOn hpair_cont)
  have hmap_symm : Continuous (Matrix.GeneralLinearGroup.map (n := Fin n) e.symm.toRingHom) :=
    Units.continuous_iff.mpr
      ⟨Units.continuous_val.matrix_map he_symm,
        (Units.continuous_val.comp continuous_inv).matrix_map he_symm⟩
  let K_w : Set (GL (Fin n) w.Completion) :=
    Matrix.GeneralLinearGroup.map e.symm.toRingHom '' K_GL
  let K_tot : Set (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    (adelicGLPlaceSplitHomeomorph F n w).symm '' (K_w ×ˢ tsupport ψ)
  have hK_tot_comp : IsCompact K_tot :=
    ((hK_GL_comp.image hmap_symm).prod hψ_supp).image
      (adelicGLPlaceSplitHomeomorph F n w).symm.continuous
  refine HasCompactSupport.of_support_subset_isCompact hK_tot_comp fun g hg ↦ ?_
  have hφ_ne : φ.1 ((glProjCompletion F n w g).val.map e) ≠ 0 :=
    left_ne_zero_of_mul (Function.mem_support.mp hg)
  have hψ_ne : ψ (awayPlaceGLProj F n w g) ≠ 0 :=
    right_ne_zero_of_mul (Function.mem_support.mp hg)
  let u_K : GL (Fin n) 𝕂 := Matrix.GeneralLinearGroup.map e.toRingHom (glProjCompletion F n w g)
  have hu_K : u_K ∈ K_GL := subset_tsupport φ.1 (Function.mem_support.mpr hφ_ne)
  have hu_w : glProjCompletion F n w g ∈ K_w := by
    refine ⟨u_K, hu_K, Units.ext <| Matrix.ext fun i j ↦ ?_⟩
    exact e.symm_apply_apply _
  refine ⟨(glProjCompletion F n w g, awayPlaceGLProj F n w g),
    ⟨hu_w, subset_tsupport ψ (Function.mem_support.mpr hψ_ne)⟩, ?_⟩
  exact (adelicGLPlaceSplitHomeomorph F n w).symm_apply_apply g

/-- **Archimedean Right-Shift Lie Differentiation of `adelicExtendedConv`**: for every $x \in H$
and $g \in \mathrm{GL}_n(\mathbb{A}_F)$, differentiating $t \mapsto F_{\Phi, x}(g \cdot
\iota_w(e^{-1}(\exp(t X))))$ at $t = 0$ yields $F_{L_X \Phi, x}(g)$. -/
theorem hasDerivAt_adelicExtendedConv_exp {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂]
    {e : w.Completion ≃+* 𝕂} (he : Continuous e) (he_symm : Continuous e.symm)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    [BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    (μG : Measure (GL (Fin n) (AdeleRing (𝓞 F) F)))
    [IsFiniteMeasureOnCompacts μG] [μG.IsMulLeftInvariant]
    {W : Submodule ℂ H} (hW_dense : Dense (W : Set H))
    (ι : W →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ)) (hι_cont : ∀ u : W, Continuous (ι u))
    (φ : smoothUGLSubmodule 𝕂 n) (X : Matrix (Fin n) (Fin n) 𝕂)
    {ψ : AwayArchFinGL F n w → ℂ} (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ)
    {B B' : ℝ}
    (hbound : ∀ (u : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ‖smoothAutomorphicConv μG ι (placeFactorKernel e φ.1 ψ) u g‖ ≤ B * ‖u.1‖)
    (hbound' : ∀ (u : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ‖smoothAutomorphicConv μG ι (placeFactorKernel e (matLeftLieEnd X φ).1 ψ) u g‖ ≤ B' * ‖u.1‖)
    (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    HasDerivAt
      (fun t : ℝ ↦
        adelicExtendedConv μG hW_dense ι hι_cont (placeFactorKernel e φ.1 ψ)
          (continuous_placeFactorKernel he (contDiff_smoothUGL φ).continuous hψ_cont)
          (hasCompactSupport_placeFactorKernel he_symm φ hψ_supp) hbound x
          (g * archPlaceGLEmb F n w
            (Matrix.GeneralLinearGroup.map e.symm.toRingHom (matExpGL X t))))
      (adelicExtendedConv μG hW_dense ι hι_cont (placeFactorKernel e (matLeftLieEnd X φ).1 ψ)
        (continuous_placeFactorKernel he
          (contDiff_smoothUGL (matLeftLieEnd X φ)).continuous hψ_cont)
        (hasCompactSupport_placeFactorKernel he_symm (matLeftLieEnd X φ) hψ_supp) hbound' x g)
      0 := by
  let G := GL (Fin n) (AdeleRing (𝓞 F) F)
  have : T2Space (GL (Fin n) (AdeleRing (𝓞 F) F)) := QuotientHaar.t2Space_adelicGL F n
  have : LocallyCompactSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    QuotientHaar.locallyCompactSpace_adelicGL F n
  let η : GL (Fin n) 𝕂 →* G :=
    (archPlaceGLEmb F n w).comp (Matrix.GeneralLinearGroup.map e.symm.toRingHom)
  have hη_cont : Continuous η :=
    (continuous_archPlaceGLEmb F n w).comp
      (Units.continuous_iff.mpr
        ⟨Units.continuous_val.matrix_map he_symm,
          (Units.continuous_val.comp continuous_inv).matrix_map he_symm⟩)
  have hexp_cont : Continuous (matExpGL X) :=
    Units.continuous_iff.mpr
      ⟨NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const),
        NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)⟩
  let γ : ℝ → G := fun s ↦ η (matExpGL X s)
  have hγ_cont : Continuous γ := hη_cont.comp hexp_cont
  have hγ0 : γ 0 = 1 := by
    change η (matExpGL X 0) = 1
    have h0 : matExpGL X 0 = 1 := Units.ext (by simp [matExpGL])
    rw [h0, map_one]
  let Φ := placeFactorKernel e φ.1 ψ
  let Φ' := placeFactorKernel e (matLeftLieEnd X φ).1 ψ
  have hΦ_cont := continuous_placeFactorKernel he (contDiff_smoothUGL φ).continuous hψ_cont
  have hΦ_supp := hasCompactSupport_placeFactorKernel he_symm φ hψ_supp
  have hΦ'_cont :=
    continuous_placeFactorKernel he (contDiff_smoothUGL (matLeftLieEnd X φ)).continuous hψ_cont
  have hΦ'_supp := hasCompactSupport_placeFactorKernel he_symm (matLeftLieEnd X φ) hψ_supp
  let F_ext := adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound
  let F'_ext := adelicExtendedConv μG hW_dense ι hι_cont Φ' hΦ'_cont hΦ'_supp hbound'
  have hproj_w_eq (s : ℝ) (h : G) :
      ((glProjCompletion F n w ((γ s)⁻¹ * h)).val).map e =
        NormedSpace.exp (s • (-X)) * (glProjCompletion F n w h).val.map e := by
    have hm : glProjCompletion F n w ((γ s)⁻¹ * h) =
        Matrix.GeneralLinearGroup.map e.symm.toRingHom (matExpGL X s)⁻¹ *
          glProjCompletion F n w h := by
      simp [γ, η, map_mul, map_inv]
    have hmap_val : ((Matrix.GeneralLinearGroup.map e.symm.toRingHom (matExpGL X s)⁻¹).val).map e =
        NormedSpace.exp (s • (-X)) :=
      Matrix.ext fun i j ↦ by
        change e (e.symm (((matExpGL X s)⁻¹).val i j)) = NormedSpace.exp (s • (-X)) i j
        rw [e.apply_symm_apply, coe_matExpGL_inv, smul_neg, neg_smul]
    rw [hm, Units.val_mul]
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hik := congrFun (congrFun hmap_val i) k
    rw [Matrix.map_apply] at hik
    rw [hik]
  have hshift_ker (φ₀ : Matrix (Fin n) (Fin n) 𝕂 → ℂ) (s : ℝ) (h : G) :
      placeFactorKernel e φ₀ ψ ((γ s)⁻¹ * h) =
        φ₀ (NormedSpace.exp (s • (-X)) * (glProjCompletion F n w h).val.map e) *
          ψ (awayPlaceGLProj F n w h) := by
    have hproj_aw : awayPlaceGLProj F n w ((γ s)⁻¹ * h) = awayPlaceGLProj F n w h := by
      simp [γ, η, map_mul, map_inv, awayPlaceGLProj_archPlaceGLEmb]
    dsimp only [placeFactorKernel]
    rw [hproj_w_eq, hproj_aw]
  have hmul_complex {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (hf : HasDerivAt f f' s) (c : ℂ) :
      HasDerivAt (fun r ↦ f r * c) (f' * c) s := by
    simpa only [Function.comp_def, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply'] using
      (((ContinuousLinearMap.mul ℝ ℂ).flip c).hasFDerivAt.comp_hasDerivAt s hf)
  have hpt_deriv (h : G) (s : ℝ) :
      HasDerivAt (fun r : ℝ ↦ Φ ((γ r)⁻¹ * h)) (Φ' ((γ s)⁻¹ * h)) s := by
    let Mh := (glProjCompletion F n w h).val.map e
    have hd_exp : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • (-X)) * Mh)
        (-X * (NormedSpace.exp (s • (-X)) * Mh)) s := by
      have hd0 : HasDerivAt (fun r : ℝ ↦ matRightMulCLM Mh (NormedSpace.exp (r • (-X))))
          (matRightMulCLM Mh (-X * NormedSpace.exp (s • (-X)))) s :=
        (matRightMulCLM Mh).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' (-X) s)
      exact hd0.congr_deriv (by rw [matRightMulCLM_apply, Matrix.mul_assoc])
    have hd_φ : HasDerivAt (fun r : ℝ ↦ φ.1 (NormedSpace.exp (r • (-X)) * Mh))
        ((matLeftLieEnd X φ).1 (NormedSpace.exp (s • (-X)) * Mh)) s := by
      have hf : HasDerivAt (fun r : ℝ ↦ φ.1 (NormedSpace.exp (r • (-X)) * Mh))
          (fderiv ℝ φ.1 (NormedSpace.exp (s • (-X)) * Mh)
            (-X * (NormedSpace.exp (s • (-X)) * Mh))) s :=
        ((contDiff_smoothUGL φ).contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
          s hd_exp
      exact hf.congr_deriv (by simp [matLeftLieEnd_apply, matLeftLieDeriv_apply])
    simpa only [Φ, Φ', hshift_ker] using hmul_complex hd_φ (ψ (awayPlaceGLProj F n w h))
  have hw_deriv (u : W) (s₀ : ℝ) :
      HasDerivAt (fun s : ℝ ↦ smoothAutomorphicConv μG ι Φ u (g * γ s))
        (smoothAutomorphicConv μG ι Φ' u (g * γ s₀)) s₀ := by
    let I_ball : Set ℝ := Metric.closedBall s₀ 1
    let K_u : Set G := tsupport Φ ∪ tsupport Φ'
    let K_big : Set G := (fun p : ℝ × G ↦ γ p.1 * p.2) '' (I_ball ×ˢ K_u)
    have hK_big : IsCompact K_big :=
      ((isCompact_closedBall s₀ 1).prod (hΦ_supp.union hΦ'_supp)).image
        ((hγ_cont.comp continuous_fst).mul continuous_snd)
    have hsub_supp (s : ℝ) (hs : s ∈ I_ball) (h : G) (hh : h ∉ K_big) :
        Φ ((γ s)⁻¹ * h) = 0 ∧ Φ' ((γ s)⁻¹ * h) = 0 := by
      have hnot_Ku : (γ s)⁻¹ * h ∉ K_u := fun hm ↦
        hh ⟨(s, (γ s)⁻¹ * h), ⟨hs, hm⟩, mul_inv_cancel_left (γ s) h⟩
      exact ⟨image_eq_zero_of_notMem_tsupport (fun hm ↦ hnot_Ku (Or.inl hm)),
        image_eq_zero_of_notMem_tsupport (fun hm ↦ hnot_Ku (Or.inr hm))⟩
    have hcont_prod : Continuous
        (fun p : ℝ × G ↦ Φ' ((γ p.1)⁻¹ * p.2) * ι u (g * p.2)) :=
      (hΦ'_cont.comp (((hγ_cont.comp continuous_fst).inv).mul continuous_snd)).mul
        ((hι_cont u).comp (continuous_const.mul continuous_snd))
    obtain ⟨Mb, hMb⟩ := (isCompact_closedBall s₀ 1 |>.prod hK_big).exists_bound_of_continuousOn
      hcont_prod.continuousOn
    let bfn : G → ℝ := K_big.indicator fun _ ↦ max Mb 0
    have hbfn_int : Integrable bfn μG :=
      (integrableOn_const hK_big.measure_lt_top.ne).integrable_indicator hK_big.measurableSet
    have hconv_eq (s : ℝ) :
        smoothAutomorphicConv μG ι Φ u (g * γ s) =
          ∫ h : G, Φ ((γ s)⁻¹ * h) * ι u (g * h) ∂μG :=
      (smoothAutomorphicConv_mul_right μG ι Φ u g (γ s)).trans
        (smoothAutomorphicConv_apply _ _ _ _ _)
    have hconv'_eq :
        smoothAutomorphicConv μG ι Φ' u (g * γ s₀) =
          ∫ h : G, Φ' ((γ s₀)⁻¹ * h) * ι u (g * h) ∂μG :=
      (smoothAutomorphicConv_mul_right μG ι Φ' u g (γ s₀)).trans
        (smoothAutomorphicConv_apply _ _ _ _ _)
    have hshift_supp : HasCompactSupport (fun x : G ↦ Φ ((γ s₀)⁻¹ * x)) := by
      simpa only [Function.comp_def, Homeomorph.coe_mulLeft] using
        hΦ_supp.comp_homeomorph (Homeomorph.mulLeft (γ s₀)⁻¹)
    simp_rw [hconv_eq, hconv'_eq]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.closedBall_mem_nhds s₀ zero_lt_one)
      (Eventually.of_forall fun s ↦
        ((hΦ_cont.comp (continuous_const_mul (γ s)⁻¹)).mul
          ((hι_cont u).comp (continuous_const_mul g))).aestronglyMeasurable)
      (((hΦ_cont.comp (continuous_const_mul (γ s₀)⁻¹)).mul
        ((hι_cont u).comp (continuous_const_mul g))).integrable_of_hasCompactSupport
        (IsCompact.of_isClosed_subset hshift_supp isClosed_closure
          (closure_mono fun h hh ↦
            Function.mem_support.mpr (left_ne_zero_of_mul (Function.mem_support.mp hh)))))
      (((hΦ'_cont.comp (continuous_const_mul (γ s₀)⁻¹)).mul
        ((hι_cont u).comp (continuous_const_mul g))).aestronglyMeasurable)
      (Eventually.of_forall fun h s hs ↦ ?_) hbfn_int
      (Eventually.of_forall fun h s _ ↦ hmul_complex (hpt_deriv h s) (ι u (g * h)))).2
    by_cases hh : h ∈ K_big
    · simp only [bfn, Set.indicator_of_mem hh]
      exact (hMb (s, h) ⟨hs, hh⟩).trans (le_max_left _ _)
    · simp [bfn, Set.indicator_of_notMem hh, (hsub_supp s hs h hh).2]
  have hd : DenseRange W.subtypeL := by simpa [Subtype.range_coe] using hW_dense
  have hftc_all (t : ℝ) :
      F_ext x (g * γ t) - F_ext x g = ∫ s in (0 : ℝ)..t, F'_ext x (g * γ s) := by
    have hcont_int : Continuous (fun y : H ↦ ∫ s in (0 : ℝ)..t, F'_ext y (g * γ s)) := by
      have hlip : ∀ y₁ y₂ : H,
          ‖(∫ s in (0 : ℝ)..t, F'_ext y₁ (g * γ s)) -
            (∫ s in (0 : ℝ)..t, F'_ext y₂ (g * γ s))‖ ≤
            ‖F'_ext‖ * |t - 0| * ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
        have hi1 : IntervalIntegrable (fun s ↦ F'_ext y₁ (g * γ s)) volume 0 t :=
          ((F'_ext y₁).continuous.comp (continuous_const.mul hγ_cont)).intervalIntegrable 0 t
        have hi2 : IntervalIntegrable (fun s ↦ F'_ext y₂ (g * γ s)) volume 0 t :=
          ((F'_ext y₂).continuous.comp (continuous_const.mul hγ_cont)).intervalIntegrable 0 t
        rw [← intervalIntegral.integral_sub hi1 hi2]
        have hbd : ∀ s ∈ Set.uIoc 0 t,
            ‖F'_ext y₁ (g * γ s) - F'_ext y₂ (g * γ s)‖ ≤ ‖F'_ext‖ * ‖y₁ - y₂‖ := fun s _ ↦ by
          rw [← sub_apply, ← map_sub]
          exact ((F'_ext (y₁ - y₂)).norm_coe_le_norm (g * γ s)).trans (F'_ext.le_opNorm (y₁ - y₂))
        calc ‖∫ s in (0 : ℝ)..t, (F'_ext y₁ (g * γ s) - F'_ext y₂ (g * γ s))‖
            ≤ (‖F'_ext‖ * ‖y₁ - y₂‖) * |t - 0| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hbd
          _ = ‖F'_ext‖ * |t - 0| * ‖y₁ - y₂‖ := by ring
      refine Metric.continuous_iff.mpr fun y₀ ε hε ↦ ?_
      refine ⟨ε / (max (‖F'_ext‖ * |t - 0|) 0 + 1),
        div_pos hε (by positivity), fun y hy ↦ ?_⟩
      rw [dist_eq_norm] at hy ⊢
      have hpos : 0 < max (‖F'_ext‖ * |t - 0|) 0 + 1 := by positivity
      calc ‖(∫ s in (0 : ℝ)..t, F'_ext y (g * γ s)) -
              (∫ s in (0 : ℝ)..t, F'_ext y₀ (g * γ s))‖
          ≤ (max (‖F'_ext‖ * |t - 0|) 0 + 1) * ‖y - y₀‖ :=
            (hlip y y₀).trans (mul_le_mul_of_nonneg_right
              ((le_max_left _ _).trans (lt_add_one _).le) (norm_nonneg _))
        _ < (max (‖F'_ext‖ * |t - 0|) 0 + 1) * (ε / (max (‖F'_ext‖ * |t - 0|) 0 + 1)) :=
            mul_lt_mul_of_pos_left hy hpos
        _ = ε := mul_div_cancel₀ ε hpos.ne'
    refine hd.induction_on x
      (isClosed_eq
        ((((BoundedContinuousFunction.evalCLM ℂ (g * γ t)).continuous.comp F_ext.continuous).sub
          ((BoundedContinuousFunction.evalCLM ℂ g).continuous.comp F_ext.continuous)))
        hcont_int) fun u ↦ ?_
    change F_ext u.1 (g * γ t) - F_ext u.1 g = ∫ s in (0 : ℝ)..t, F'_ext u.1 (g * γ s)
    dsimp only [F_ext, F'_ext]
    simp_rw [adelicExtendedConv_coe_mem]
    have hsm_cont : Continuous (fun s : ℝ ↦ smoothAutomorphicConv μG ι Φ' u (g * γ s)) :=
      (continuous_smoothAutomorphicConv μG ι hι_cont Φ' hΦ'_cont hΦ'_supp u).comp
        (continuous_const.mul hγ_cont)
    have hftc_u := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hw_deriv u s) (hsm_cont.intervalIntegrable 0 t)
    simpa [hγ0] using hftc_u.symm
  have hcont_s : Continuous (fun s : ℝ ↦ F'_ext x (g * γ s)) :=
    (F'_ext x).continuous.comp (continuous_const.mul hγ_cont)
  have hd0 := intervalIntegral.integral_hasDerivAt_right
    (hcont_s.intervalIntegrable 0 0)
    (hcont_s.stronglyMeasurableAtFilter volume (𝓝 0))
    hcont_s.continuousAt
  have hd_add : HasDerivAt (fun t : ℝ ↦ F_ext x g + ∫ s in (0 : ℝ)..t, F'_ext x (g * γ s))
      (F'_ext x (g * γ 0)) 0 := by
    simpa only [zero_add] using (hasDerivAt_const (0 : ℝ) (F_ext x g)).fun_add hd0
  rw [hγ0, mul_one] at hd_add
  exact hd_add.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    change F_ext x (g * γ t) = _
    linear_combination hftc_all t)

end FactorizedSmoothDifferentiation

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg.SmoothConv

end PaperLib
