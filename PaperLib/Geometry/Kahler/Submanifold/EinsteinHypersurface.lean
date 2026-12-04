/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Kahler.Submanifold.EinsteinHypersurfaceAlgebra
public import PaperLib.Geometry.Kahler.Submanifold.RealHypersurface
public import PaperLib.Geometry.Riemannian.CurvatureDecomposition

import PaperLib.Geometry.Riemannian.CodimOneGauss
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Einstein
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.SpectralSubbundle
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Nonexistence of Einstein Real Hypersurfaces in Nonflat Complex Space Forms

Proof of the classical theorem of Cecil–Ryan (and Kon / Ryan): any open nonempty region of a `C^∞`
codimension-one isometric immersion `φ : Mⁿ → Nⁿ⁺¹` of dimension `n ≥ 3` into a nonflat complex
space form `(N, J_N, c)` (`c ≠ 0`) cannot be Einstein.

The argument follows Cecil–Ryan, *Geometry of Hypersurfaces* (2015), Theorem 8.69, building on
the pointwise spectral splitting in `EinsteinHypersurfaceAlgebra`:
1. On any open Einstein neighborhood `W`, Schur's lemma (`n ≠ 2`) makes the Einstein factor `ρ`
   locally constant, giving `A² X - m A X + β X + (3c / 4) ⟪X, ξ⟫ ξ = 0` for `β = ρ - c(n+2)/4`.
2. Combining the hypersurface Codazzi identity with the pointwise spectral algebra forces
   `n = 2p + 1` with `p ≥ 2`, two distinct principal curvatures `λ₁ < λ₂` on `ξ^⊥` of equal
   multiplicity `p`, constant `m` and `α` on a neighborhood of `x₀`, and `P(E_{λ₁}) = E_{λ₂}`.
3. Applying the smooth negative spectral subbundle frame theorem of `SpectralSubbundle` to
   `PaperLib.KahlerSubmanifold.shiftedReflection` isolates smooth local frames of `E_{λ₁}` and
   `E_{λ₂}`. Codazzi closure yields `⟪R(X, P Y) P Y, X⟫ = 0` for orthonormal `X, Y ∈ E_{λ₁}`,
   whereas Gauss gives `c / 4 + β = 0`, contradicting `c ≠ 0` and `p ≥ 2`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.KahlerSubmanifold.not_forall_mem_isEinsteinAt_of_isComplexSpaceForm_hypersurface`:
  local non-Einstein theorem on any nonempty open subset of a codimension-one isometric immersion
  of dimension `≥ 3` into a complex space form with `c ≠ 0`.
- `PaperLib.KahlerSubmanifold.not_isEinstein_of_isComplexSpaceForm_hypersurface`:
  global non-Einstein theorem (`¬ IsEinstein`) for nonempty hypersurfaces of dimension `≥ 3` in a
  nonflat complex space form.
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Module Set TauCeti.Manifold
open PaperLib.Geometry.Riemannian
open TauCeti hiding meanCurvatureVector meanCurvatureVector_def
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

noncomputable section

namespace PaperLib.KahlerSubmanifold

/-! ### 1. Smooth hypersurface Codazzi, trace, and shifted reflection lemmas -/

section SmoothHypersurfaceCodazzi

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [I_M.Boundaryless] [T2Space M]
  [IsManifold I_M ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [I_N.Boundaryless] [T2Space N]
  [IsManifold I_N ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

omit [FiniteDimensional ℝ E_M] [I_M.Boundaryless] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  [FiniteDimensional ℝ E_N] [I_N.Boundaryless] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)] in
private lemma contMDiffAt_of_mem {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {s : Π y : M, TangentSpace I_M y} (hs : CMDiff[U] ∞ (T% s)) :
    MDiffAt (T% s) x :=
  ((hs x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)

private lemma contMDiffOn_sum {ι : Type*} {s : Finset ι}
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    {f : ι → B → ℝ} {U : Set B}
    (hf : ∀ i ∈ s, ContMDiffOn IB 𝓘(ℝ) ∞ (f i) U) :
    ContMDiffOn IB 𝓘(ℝ) ∞ (fun x ↦ ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contMDiffOn_const (c := (0 : ℝ))
  | @insert a s ha ih =>
    have hadd : ContMDiffOn IB 𝓘(ℝ) ∞ (fun x ↦ f a x + ∑ i ∈ s, f i x) U :=
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact hadd.congr fun x _ ↦ by simp only [Finset.sum_insert ha]

omit [I_N.Boundaryless] [T2Space N] in
private lemma hom_immersionShapeOperator_isSymmetric
    {φ : C^∞⟮I_M, M; I_N, N⟯} (hφ : IsIsometricImmersion I_M I_N ∞ φ)
    {W : Set M} (hW : IsOpen W) {ν : Π y : M, TangentSpace I_N (φ y)}
    (hν : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N
        (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (ν y)) W)
    {x : M} (hx : x ∈ W) (u v w : TangentSpace I_M x) :
    let A_op : Π y : M, TangentSpace I_M y →L[ℝ] TangentSpace I_M y :=
      fun y ↦ (immersionShapeOperator I_M I_N φ y (ν y)).toContinuousLinearMap
    inner ℝ (((leviCivitaConnection I_M M).hom (leviCivitaConnection I_M M) A_op x u) v) w =
      inner ℝ v (((leviCivitaConnection I_M M).hom (leviCivitaConnection I_M M) A_op x u) w) := by
  intro A_op
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have : ContMDiffVectorBundle ∞ E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨V, hV_sm, hVx⟩ := FiberBundle.exists_contMDiff_section_eq I_M E_M ∞ v
  obtain ⟨Z, hZ_sm, hZx⟩ := FiberBundle.exists_contMDiff_section_eq I_M E_M ∞ w
  have hA_sm : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_M →L[ℝ] E_M)) ∞
      (fun y ↦ TotalSpace.mk' (E_M →L[ℝ] E_M)
        (E := fun z : M ↦ TangentSpace I_M z →L[ℝ] TangentSpace I_M z) y (A_op y)) W :=
    contMDiffOn_immersionShapeOperator hφ hW hν
  have hA_md : MDiffAt (fun y ↦ TotalSpace.mk' (E_M →L[ℝ] E_M)
      (E := fun z : M ↦ TangentSpace I_M z →L[ℝ] TangentSpace I_M z) y (A_op y)) x :=
    ((hA_sm x hx).contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp)
  have hAV_md := ((hA_sm.clm_bundle_apply hV_sm.contMDiffOn x hx).contMDiffAt
    (hW.mem_nhds hx)).mdifferentiableAt (by simp)
  have hAZ_md := ((hA_sm.clm_bundle_apply hZ_sm.contMDiffOn x hx).contMDiffAt
    (hW.mem_nhds hx)).mdifferentiableAt (by simp)
  have hV_md : MDiffAt (T% V) x := hV_sm.mdifferentiable (by simp) x
  have hZ_md : MDiffAt (T% Z) x := hZ_sm.mdifferentiable (by simp) x
  have heq : (fun y ↦ inner ℝ (A_op y (V y)) (Z y)) =ᶠ[𝓝 x]
      fun y ↦ inner ℝ (V y) (A_op y (Z y)) := by
    filter_upwards [hW.mem_nhds hx] with y _
    exact inner_immersionShapeOperator_comm (φ.contMDiff.contMDiffAt.of_le (by simp))
      (ν y) (V y) (Z y)
  have hm1 := (isMetricCompatible_leviCivitaConnection I_M).mvfderiv_inner_eq
    (fun _ ↦ u) hAV_md hZ_md
  have hm2 := (isMetricCompatible_leviCivitaConnection I_M).mvfderiv_inner_eq
    (fun _ ↦ u) hV_md hAZ_md
  rw [heq.mvfderiv_eq] at hm1
  have hhomV := (leviCivitaConnection I_M M).hom_apply (leviCivitaConnection I_M M) hA_md hV_md u
  have hhomZ := (leviCivitaConnection I_M M).hom_apply (leviCivitaConnection I_M M) hA_md hZ_md u
  have h1 : inner ℝ (leviCivitaConnection I_M M (fun y ↦ A_op y (V y)) x u) (Z x) +
      inner ℝ (A_op x (V x)) (leviCivitaConnection I_M M Z x u) =
      inner ℝ (leviCivitaConnection I_M M V x u) (A_op x (Z x)) +
        inner ℝ (V x) (leviCivitaConnection I_M M (fun y ↦ A_op y (Z y)) x u) := by
    simpa only using hm1.symm.trans hm2
  have hsym1 : inner ℝ (A_op x (leviCivitaConnection I_M M V x u)) (Z x) =
      inner ℝ (leviCivitaConnection I_M M V x u) (A_op x (Z x)) :=
    inner_immersionShapeOperator_comm (φ.contMDiff.contMDiffAt.of_le (by simp)) (ν x) _ _
  have hsym2 : inner ℝ (A_op x (V x)) (leviCivitaConnection I_M M Z x u) =
      inner ℝ (V x) (A_op x (leviCivitaConnection I_M M Z x u)) :=
    inner_immersionShapeOperator_comm (φ.contMDiff.contMDiffAt.of_le (by simp)) (ν x) _ _
  rw [← hVx, ← hZx, hhomV, hhomZ, inner_sub_left, inner_sub_right]
  linarith [h1, hsym1, hsym2]

omit [I_N.Boundaryless] in
private lemma hypersurface_codazzi_reeb_identity
    {J_N : SmoothAlmostComplexStructure I_N N} {c : ℝ}
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {φ : C^∞⟮I_M, M; I_N, N⟯} (hφ : IsIsometricImmersion I_M I_N ∞ φ)
    (hN : IsComplexSpaceForm J_N c)
    {W : Set M} (hW : IsOpen W) {x : M} (hx : x ∈ W)
    {ν : Π y : M, TangentSpace I_N (φ y)}
    (hν : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N
        (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (ν y)) W)
    (hν_mem : ∀ y ∈ W, ν y ∈ (LinearMap.range (mfderiv I_M I_N φ y).toLinearMap)ᗮ)
    (hν_norm : ∀ y ∈ W, ‖ν y‖ = 1)
    (hAξ : ∀ y ∈ W, (immersionShapeOperator I_M I_N φ y (ν y))
        (reebVector I_M J_N φ y (ν y)) =
      inner ℝ (immersionShapeOperator I_M I_N φ y (ν y) (reebVector I_M J_N φ y (ν y)))
        (reebVector I_M J_N φ y (ν y)) • reebVector I_M J_N φ y (ν y)) :
    let ξ := reebVector I_M J_N φ x (ν x)
    let A := (immersionShapeOperator I_M I_N φ x (ν x)).toContinuousLinearMap
    let P := tangentialKahlerOp I_M J_N φ x
    ∀ u : TangentSpace I_M x, inner ℝ u ξ = 0 →
      (2 : ℕ) • A (P (A u)) - inner ℝ (A ξ) ξ • (A (P u) + P (A u)) = (c / 2) • P u := by
  intro ξ A P u huξ
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have : ContMDiffVectorBundle ∞ E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  let ξ_f : Π y : M, TangentSpace I_M y := fun y ↦ reebVector I_M J_N φ y (ν y)
  let A_f : Π y : M, TangentSpace I_M y →L[ℝ] TangentSpace I_M y :=
    fun y ↦ (immersionShapeOperator I_M I_N φ y (ν y)).toContinuousLinearMap
  let α_f : M → ℝ := fun y ↦ inner ℝ (A_f y (ξ_f y)) (ξ_f y)
  have hξ_sm : CMDiff[W] ∞ (T% ξ_f) := contMDiffOn_reebVector (J_N := J_N) φ hW hν hν_mem
  have hA_sm : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_M →L[ℝ] E_M)) ∞
      (fun y ↦ TotalSpace.mk' (E_M →L[ℝ] E_M)
        (E := fun z : M ↦ TangentSpace I_M z →L[ℝ] TangentSpace I_M z) y (A_f y)) W :=
    contMDiffOn_immersionShapeOperator hφ hW hν
  have hAξ_sm : CMDiff[W] ∞ (T% (fun y ↦ A_f y (ξ_f y))) := hA_sm.clm_bundle_apply hξ_sm
  have hα_sm : ContMDiffOn I_M 𝓘(ℝ) ∞ α_f W :=
    ContMDiffOn.inner_bundle (IB := I_M) (n := ∞) (F := E_M) (E := fun y ↦ TangentSpace I_M y)
      hAξ_sm hξ_sm
  have hA_md : MDiffAt (fun y ↦ TotalSpace.mk' (E_M →L[ℝ] E_M)
      (E := fun z : M ↦ TangentSpace I_M z →L[ℝ] TangentSpace I_M z) y (A_f y)) x :=
    ((hA_sm x hx).contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp)
  have hξ_md : MDiffAt (T% ξ_f) x := contMDiffAt_of_mem hW hx hξ_sm
  have hAξ_md : MDiffAt (T% (fun y ↦ A_f y (ξ_f y))) x := contMDiffAt_of_mem hW hx hAξ_sm
  have hα_md : MDiffAt α_f x :=
    ((hα_sm x hx).contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp)
  have hαξ_md : MDiffAt (T% (α_f • ξ_f)) x := hα_md.smul_section hξ_md
  have hcov_Aξ (z : TangentSpace I_M x) :
      leviCivitaConnection I_M M (fun y ↦ A_f y (ξ_f y)) x z =
        α_f x • leviCivitaConnection I_M M ξ_f x z + d% α_f x z • ξ_f x := by
    have hev : (fun y ↦ A_f y (ξ_f y)) =ᶠ[𝓝 x] α_f • ξ_f :=
      Filter.eventually_of_mem (hW.mem_nhds hx) hAξ
    rw [(leviCivitaConnection I_M M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hAξ_md hαξ_md Filter.univ_mem hev]
    exact (leviCivitaConnection I_M M).covariantDerivative_smul_section_apply hα_md hξ_md z
  have hhom_ξ (z : TangentSpace I_M x) :
      ((leviCivitaConnection I_M M).hom (leviCivitaConnection I_M M) A_f x z) (ξ_f x) =
        α_f x • P (A z) - A (P (A z)) + d% α_f x z • ξ := by
    rw [(leviCivitaConnection I_M M).hom_apply (leviCivitaConnection I_M M) hA_md hξ_md z,
      hcov_Aξ z, leviCivitaConnection_reebVector_eq_tangentialKahlerOp_shapeOperator hN.1 hcodim hφ
        hW hx hν hν_mem hν_norm z]
    change α_f x • P (A z) + d% α_f x z • ξ - A (P (A z)) = _
    abel
  have horth : ∀ v : TangentSpace I_M x, inner ℝ v ξ = 0 →
      inner ℝ ((2 : ℕ) • A (P (A u)) - inner ℝ (A ξ) ξ • (A (P u) + P (A u))) v =
        inner ℝ ((c / 2) • P u) v := by
    intro v hvξ
    obtain ⟨U, hU_sm, hUx⟩ := FiberBundle.exists_contMDiff_section_eq I_M E_M ∞ u
    obtain ⟨V, hV_sm, hVx⟩ := FiberBundle.exists_contMDiff_section_eq I_M E_M ∞ v
    have hcod := inner_hom_shapeOperator_sub_eq_kahlerModelCurvature hcodim hφ hN hW hx hν hν_mem
      hν_norm hU_sm.contMDiffOn hV_sm.contMDiffOn hξ_sm
    rw [hUx, hVx] at hcod
    have hPξ : P ξ = 0 :=
      tangentialKahlerOp_reebVector hN.1.1 hcodim hφ x (hν_mem x hx) (hν_norm x hx)
    have hPV_ξ : inner ℝ (P u) ξ = 0 := by
      rw [inner_tangentialKahlerOp_skew hN.1.1 φ x u ξ, hPξ, inner_zero_right, neg_zero]
    have hξ1 : inner ℝ ξ ξ = 1 := by
      rw [real_inner_self_eq_norm_sq,
        norm_reebVector hN.1.1 hcodim hφ x (hν_mem x hx) (hν_norm x hx), one_pow]
    have hsym_U := hom_immersionShapeOperator_isSymmetric hφ hW hν hx u v ξ
    have hsym_V := hom_immersionShapeOperator_isSymmetric hφ hW hν hx v u ξ
    change inner ℝ (((leviCivitaConnection I_M M).hom (leviCivitaConnection I_M M) A_f x u) v -
          ((leviCivitaConnection I_M M).hom (leviCivitaConnection I_M M) A_f x v) u) ξ =
        (c / 4) * (inner ℝ u ξ * inner ℝ (P v) ξ - inner ℝ v ξ * inner ℝ (P u) ξ -
          2 * inner ℝ (P u) v * inner ℝ ξ ξ) at hcod
    rw [inner_sub_left, hsym_U, hsym_V, hhom_ξ u, hhom_ξ v, huξ, hvξ, hPV_ξ, hξ1] at hcod
    simp only [zero_mul, sub_zero, mul_one, inner_add_right, inner_sub_right,
      real_inner_smul_right, huξ, hvξ, mul_zero, add_zero] at hcod
    have hA_symm (a b : TangentSpace I_M x) : inner ℝ (A a) b = inner ℝ a (A b) :=
      inner_immersionShapeOperator_comm (φ.contMDiff.contMDiffAt.of_le (by simp)) (ν x) a b
    have hP_skew (a b : TangentSpace I_M x) : inner ℝ (P a) b = -inner ℝ a (P b) :=
      inner_tangentialKahlerOp_skew hN.1.1 φ x a b
    have ht1 : inner ℝ v (P (A u)) = inner ℝ (P (A u)) v := real_inner_comm _ _
    have ht2 : inner ℝ v (A (P (A u))) = inner ℝ (A (P (A u))) v := real_inner_comm _ _
    have ht3 : inner ℝ u (P (A v)) = -inner ℝ (A (P u)) v := by
      calc inner ℝ u (P (A v)) = -inner ℝ (P u) (A v) :=
            neg_eq_iff_eq_neg.mp (hP_skew u (A v)).symm
        _ = -inner ℝ (A (P u)) v := by rw [← hA_symm (P u) v]
    have ht4 : inner ℝ u (A (P (A v))) = -inner ℝ (A (P (A u))) v := by
      calc inner ℝ u (A (P (A v))) = inner ℝ (A u) (P (A v)) := (hA_symm u (P (A v))).symm
        _ = -inner ℝ (P (A u)) (A v) := neg_eq_iff_eq_neg.mp (hP_skew (A u) (A v)).symm
        _ = -inner ℝ (A (P (A u))) v := by rw [← hA_symm (P (A u)) v]
    rw [ht1, ht2, ht3, ht4] at hcod
    have hgoal :
        inner ℝ ((2 : ℕ) • A (P (A u)) - inner ℝ (A ξ) ξ • (A (P u) + P (A u))) v =
          (c / 2) * inner ℝ (P u) v := by
      rw [inner_sub_left, ← Nat.cast_smul_eq_nsmul ℝ 2, Nat.cast_ofNat, real_inner_smul_left,
        real_inner_smul_left, inner_add_left]
      change 2 * inner ℝ (A (P (A u))) v -
        α_f x * (inner ℝ (A (P u)) v + inner ℝ (P (A u)) v) = (c / 2) * inner ℝ (P u) v
      linarith [hcod]
    simpa only [real_inner_smul_left] using hgoal
  refine ext_inner_right ℝ fun w ↦ ?_
  have hw_orth : inner ℝ (w - inner ℝ w ξ • ξ) ξ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_reebVector hN.1.1 hcodim hφ x (hν_mem x hx) (hν_norm x hx), one_pow, mul_one,
      sub_self]
  have h1 := horth _ hw_orth
  have hA_symm (a b : TangentSpace I_M x) : inner ℝ (A a) b = inner ℝ a (A b) :=
    inner_immersionShapeOperator_comm (φ.contMDiff.contMDiffAt.of_le (by simp)) (ν x) a b
  have hP_skew (a b : TangentSpace I_M x) : inner ℝ (P a) b = -inner ℝ a (P b) :=
    inner_tangentialKahlerOp_skew hN.1.1 φ x a b
  have hPξ : P ξ = 0 :=
    tangentialKahlerOp_reebVector hN.1.1 hcodim hφ x (hν_mem x hx) (hν_norm x hx)
  have hAξx : A ξ = inner ℝ (A ξ) ξ • ξ := hAξ x hx
  have hξ_lhs :
      inner ℝ ((2 : ℕ) • A (P (A u)) - inner ℝ (A ξ) ξ • (A (P u) + P (A u))) ξ = 0 := by
    rw [inner_sub_left, ← Nat.cast_smul_eq_nsmul ℝ 2, Nat.cast_ofNat, real_inner_smul_left,
      real_inner_smul_left, inner_add_left, hA_symm (P (A u)) ξ, hA_symm (P u) ξ, hAξx,
      real_inner_smul_right, real_inner_smul_right, hP_skew (A u) ξ, hP_skew u ξ, hPξ]
    simp only [inner_zero_right, neg_zero]
    ring
  have hξ_rhs : inner ℝ ((c / 2) • P u) ξ = 0 := by
    rw [real_inner_smul_left, hP_skew u ξ, hPξ, inner_zero_right, neg_zero, mul_zero]
  have hw_decomp : w = (w - inner ℝ w ξ • ξ) + inner ℝ w ξ • ξ := by abel
  conv_lhs => rw [hw_decomp, inner_add_right, real_inner_smul_right, hξ_lhs, mul_zero, add_zero]
  conv_rhs => rw [hw_decomp, inner_add_right, real_inner_smul_right, hξ_rhs, mul_zero, add_zero]
  exact h1

omit [I_N.Boundaryless] [T2Space N] in
private lemma contMDiffAt_trace_shapeOperator
    {φ : C^∞⟮I_M, M; I_N, N⟯} (hφ : IsIsometricImmersion I_M I_N ∞ φ)
    {W : Set M} (hW : IsOpen W) {x₀ : M} (hx₀ : x₀ ∈ W)
    {ν : Π y : M, TangentSpace I_N (φ y)}
    (hν : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N
        (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (ν y)) W) :
    ContMDiffAt I_M 𝓘(ℝ) ∞
      (fun y ↦ LinearMap.trace ℝ (TangentSpace I_M y)
        (immersionShapeOperator I_M I_N φ y (ν y))) x₀ := by
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have : ContMDiffVectorBundle ∞ E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨U, hU, hx₀U, u, hu_frame, hu_orth⟩ :=
    exists_isLocalFrameOn_orthonormal (I := I_M) (n := ∞) (F := E_M)
      (V := fun y : M ↦ TangentSpace I_M y) x₀
  have hA_sm := contMDiffOn_immersionShapeOperator hφ hW hν
  have hWU : IsOpen (W ∩ U) := hW.inter hU
  have hx₀WU : x₀ ∈ W ∩ U := ⟨hx₀, hx₀U⟩
  have hsum_sm : ContMDiffOn I_M 𝓘(ℝ) ∞
      (fun y ↦ ∑ i, inner ℝ (u i y)
        ((immersionShapeOperator I_M I_N φ y (ν y)).toContinuousLinearMap (u i y))) (W ∩ U) := by
    refine contMDiffOn_sum fun i _ ↦ ?_
    have hui : CMDiff[W ∩ U] ∞ (T% (u i)) := (hu_frame.contMDiffOn i).mono Set.inter_subset_right
    have hAui : CMDiff[W ∩ U] ∞ (T% (fun y ↦
        (immersionShapeOperator I_M I_N φ y (ν y)).toContinuousLinearMap (u i y))) :=
      (hA_sm.mono Set.inter_subset_left).clm_bundle_apply hui
    exact ContMDiffOn.inner_bundle (IB := I_M) (n := ∞) (F := E_M)
      (E := fun y ↦ TangentSpace I_M y) hui hAui
  refine (hsum_sm.contMDiffAt (hWU.mem_nhds hx₀WU)).congr_of_eventuallyEq ?_
  filter_upwards [hWU.mem_nhds hx₀WU] with y hy
  let _ : FiniteDimensional ℝ (TangentSpace I_M y) :=
    VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) y
  let by_orth := OrthonormalBasis.mk (hu_orth y hy.2) (hu_frame.generating hy.2)
  rw [LinearMap.trace_eq_sum_inner _ by_orth]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hby (i) : by_orth i = u i y :=
    congrFun (OrthonormalBasis.coe_mk (hu_orth y hy.2) (hu_frame.generating hy.2)) i
  simp only [hby, LinearMap.coe_toContinuousLinearMap']

omit [I_M.Boundaryless] [FiniteDimensional ℝ E_N] [I_N.Boundaryless] [T2Space N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)] in
private lemma exists_bump_tangent_extension
    {W : Set M} (hW : IsOpen W) {x₀ : M} (hx₀ : x₀ ∈ W)
    {s : Π y : M, TangentSpace I_M y} (hs : CMDiff[W] ∞ (T% s)) :
    ∃ s_glob : Π y : M, TangentSpace I_M y, CMDiff ∞ (T% s_glob) ∧
      ∀ᶠ y in 𝓝 x₀, y ∈ W ∧ s_glob y = s y := by
  classical
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have : ContMDiffVectorBundle ∞ E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨ρ, hρ_supp, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I_M) (hW.mem_nhds hx₀)).mem_iff.mp
      (hW.mem_nhds hx₀)
  let s_glob : Π y : M, TangentSpace I_M y := fun y ↦ if y ∈ W then ρ y • s y else 0
  refine ⟨s_glob, ?_, ?_⟩
  · have hsm : CMDiff ∞ (T% (fun y ↦ ρ y • s y)) :=
      ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hW hρ_supp hs
    refine hsm.congr fun y ↦ ?_
    apply congrArg (TotalSpace.mk' E_M (E := TangentSpace I_M) y)
    by_cases hy : y ∈ W
    · simp only [s_glob, hy, ↓reduceIte]
    · have h0 : ρ y = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hy (hρ_supp h))).self_of_nhds
      simp only [s_glob, hy, ↓reduceIte, h0, zero_smul]
  · filter_upwards [ρ.eventuallyEq_one, hW.mem_nhds hx₀] with y h1 hy
    have h1' : ρ y = 1 := h1
    exact ⟨hy, by simp only [s_glob, hy, ↓reduceIte, h1', one_smul]⟩

omit [I_N.Boundaryless] [T2Space N] in
private lemma contMDiffOn_shiftedReflection
    {J_N : SmoothAlmostComplexStructure I_N N}
    {φ : C^∞⟮I_M, M; I_N, N⟯} (hφ : IsIsometricImmersion I_M I_N ∞ φ)
    {W : Set M} (hW : IsOpen W) {ν : Π y : M, TangentSpace I_N (φ y)}
    (hν : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N
        (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (ν y)) W)
    (hν_mem : ∀ y ∈ W, ν y ∈ (LinearMap.range (mfderiv I_M I_N φ y).toLinearMap)ᗮ)
    (lam1 lam2 α₀ : ℝ) :
    ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_M →L[ℝ] E_M)) ∞
      (fun y ↦ TotalSpace.mk' (E_M →L[ℝ] E_M)
        (E := fun z : M ↦ TangentSpace I_M z →L[ℝ] TangentSpace I_M z) y
        (shiftedReflection ((immersionShapeOperator I_M I_N φ y (ν y)).toContinuousLinearMap)
          (reebVector I_M J_N φ y (ν y)) lam1 lam2 α₀)) W := by
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have : ContMDiffVectorBundle ∞ E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  have hA_sm := contMDiffOn_immersionShapeOperator hφ hW hν
  have hξ_sm := contMDiffOn_reebVector (J_N := J_N) φ hW hν hν_mem
  have hid_sm : ContMDiff I_M (I_M.prod 𝓘(ℝ, E_M →L[ℝ] E_M)) ∞
      (fun y ↦ TotalSpace.mk' (E_M →L[ℝ] E_M)
        (E := fun z : M ↦ TangentSpace I_M z →L[ℝ] TangentSpace I_M z) y
        (((lam1 + lam2) / 2) • ContinuousLinearMap.id ℝ (TangentSpace I_M y))) := by
    rw [TauCeti.Manifold.contMDiff_hom_iff]
    intro s hs
    exact hs.const_smul_section
  intro x₀ hx₀
  obtain ⟨ξ_glob, hξ_glob, hnhds⟩ := exists_bump_tangent_extension hW hx₀ hξ_sm
  have hrank1_glob : ContMDiff I_M (I_M.prod 𝓘(ℝ, E_M →L[ℝ] E_M)) ∞
      (fun y ↦ TotalSpace.mk' (E_M →L[ℝ] E_M)
        (E := fun z : M ↦ TangentSpace I_M z →L[ℝ] TangentSpace I_M z) y
        ((lam2 - α₀) • ContinuousLinearMap.smulRight (innerSL ℝ (ξ_glob y)) (ξ_glob y))) := by
    rw [TauCeti.Manifold.contMDiff_hom_iff]
    intro s hs
    have hsc : ContMDiff I_M 𝓘(ℝ) ∞ (fun y ↦ (lam2 - α₀) * inner ℝ (ξ_glob y) (s y)) :=
      contMDiff_const.mul
        (ContMDiff.inner_bundle (IB := I_M) (n := ∞) (F := E_M) hξ_glob hs)
    refine (hsc.smul_section hξ_glob).congr fun y ↦ ?_
    apply congrArg (TotalSpace.mk' E_M (E := TangentSpace I_M) y)
    rw [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]; rfl
  have hrank1_x₀ : ContMDiffAt I_M (I_M.prod 𝓘(ℝ, E_M →L[ℝ] E_M)) ∞
      (fun y ↦ TotalSpace.mk' (E_M →L[ℝ] E_M)
        (E := fun z : M ↦ TangentSpace I_M z →L[ℝ] TangentSpace I_M z) y
        ((lam2 - α₀) • ContinuousLinearMap.smulRight
          (innerSL ℝ (reebVector I_M J_N φ y (ν y)))
          (reebVector I_M J_N φ y (ν y)))) x₀ := by
    refine (hrank1_glob x₀).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with y ⟨_, hξeq⟩
    simp [hξeq]
  have hsub := ((hA_sm.sub_section hid_sm.contMDiffOn) x₀ hx₀).contMDiffAt (hW.mem_nhds hx₀)
  refine (hsub.add_section hrank1_x₀).contMDiffWithinAt.congr (fun y _ ↦ ?_) ?_
  · apply congrArg (TotalSpace.mk' (E_M →L[ℝ] E_M)
      (E := fun z : M ↦ TangentSpace I_M z →L[ℝ] TangentSpace I_M z) y)
    exact (shiftedReflection_def _ _ _ _ _).symm
  · apply congrArg (TotalSpace.mk' (E_M →L[ℝ] E_M)
      (E := fun z : M ↦ TangentSpace I_M z →L[ℝ] TangentSpace I_M z) x₀)
    exact (shiftedReflection_def _ _ _ _ _).symm

end SmoothHypersurfaceCodazzi

/-! ### 2. Nonexistence of Einstein real hypersurfaces in nonflat complex space forms -/

section MainTheorems

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [I_M.Boundaryless] [T2Space M]
  [IsManifold I_M ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [I_N.Boundaryless] [T2Space N]
  [IsManifold I_N ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

omit [I_N.Boundaryless] in
private lemma codazzi_cross_eigenspace
    {J_N : SmoothAlmostComplexStructure I_N N} {c : ℝ}
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {φ : C^∞⟮I_M, M; I_N, N⟯} (hφ : IsIsometricImmersion I_M I_N ∞ φ)
    (hN : IsComplexSpaceForm J_N c)
    {U : Set M} (hU : IsOpen U)
    {ν : Π y : M, TangentSpace I_N (φ y)}
    (hν : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N
        (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (ν y)) U)
    (hν_mem : ∀ y ∈ U, ν y ∈ (LinearMap.range (mfderiv I_M I_N φ y).toLinearMap)ᗮ)
    (hν_norm : ∀ y ∈ U, ‖ν y‖ = 1)
    {μ₁ μ₂ : ℝ} (hne : μ₁ ≠ μ₂)
    {S₁ S₂ S₃ : Π y : M, TangentSpace I_M y}
    (hS₁ : CMDiff[U] ∞ (T% S₁)) (hS₂ : CMDiff[U] ∞ (T% S₂)) (hS₃ : CMDiff[U] ∞ (T% S₃))
    (hE₁ : ∀ y ∈ U, immersionShapeOperator I_M I_N φ y (ν y) (S₁ y) = μ₁ • S₁ y)
    (hE₂ : ∀ y ∈ U, immersionShapeOperator I_M I_N φ y (ν y) (S₂ y) = μ₂ • S₂ y)
    (hE₃ : ∀ y ∈ U, immersionShapeOperator I_M I_N φ y (ν y) (S₃ y) = μ₁ • S₃ y)
    (hξ₁ : ∀ y ∈ U, inner ℝ (S₁ y) (reebVector I_M J_N φ y (ν y)) = 0)
    (hξ₂ : ∀ y ∈ U, inner ℝ (S₂ y) (reebVector I_M J_N φ y (ν y)) = 0)
    (hξ₃ : ∀ y ∈ U, inner ℝ (S₃ y) (reebVector I_M J_N φ y (ν y)) = 0)
    {y : M} (hy : y ∈ U) :
    inner ℝ (leviCivitaConnection I_M M S₂ y (S₁ y)) (S₃ y) = 0 := by
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have : ContMDiffVectorBundle ∞ E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  let cov := leviCivitaConnection I_M M
  let A_f : Π z : M, TangentSpace I_M z →L[ℝ] TangentSpace I_M z :=
    fun z ↦ (immersionShapeOperator I_M I_N φ z (ν z)).toContinuousLinearMap
  have hA_sm := contMDiffOn_immersionShapeOperator hφ hU hν
  have hA_md : MDiffAt (fun z ↦ TotalSpace.mk' (E_M →L[ℝ] E_M)
      (E := fun w : M ↦ TangentSpace I_M w →L[ℝ] TangentSpace I_M w) z (A_f z)) y :=
    ((hA_sm y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hS₁_md := contMDiffAt_of_mem hU hy hS₁
  have hS₂_md := contMDiffAt_of_mem hU hy hS₂
  have hS₁_A_md := contMDiffAt_of_mem hU hy (hA_sm.clm_bundle_apply hS₁)
  have hS₂_A_md := contMDiffAt_of_mem hU hy (hA_sm.clm_bundle_apply hS₂)
  have hcov_ev (S : Π z : M, TangentSpace I_M z) (μ : ℝ)
      (hSA : MDiffAt (T% (fun z ↦ A_f z (S z))) y) (hS : MDiffAt (T% S) y)
      (hE : ∀ z ∈ U, immersionShapeOperator I_M I_N φ z (ν z) (S z) = μ • S z) :
      cov (fun z ↦ A_f z (S z)) y = μ • cov S y := by
    have hev : (fun z ↦ A_f z (S z)) =ᶠ[𝓝 y] (μ • S) :=
      Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ hE z hz
    rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hSA (mdifferentiableAt_const.smul_section hS) Filter.univ_mem hev]
    exact cov.isCovariantDerivativeOnUniv.smul_const μ hS
  have hcov₁ := hcov_ev S₁ μ₁ hS₁_A_md hS₁_md hE₁
  have hcov₂ := hcov_ev S₂ μ₂ hS₂_A_md hS₂_md hE₂
  have hcod := inner_hom_shapeOperator_sub_eq_kahlerModelCurvature hcodim hφ hN hU hy hν hν_mem
    hν_norm hS₁ hS₂ hS₃
  rw [hξ₁ y hy, hξ₂ y hy, hξ₃ y hy] at hcod
  simp only [zero_mul, mul_zero, sub_self] at hcod
  have hhom₁ := cov.hom_apply cov hA_md hS₂_md (S₁ y)
  have hhom₂ := cov.hom_apply cov hA_md hS₁_md (S₂ y)
  have hAS₃ (v : TangentSpace I_M y) :
      inner ℝ (A_f y v) (S₃ y) = μ₁ * inner ℝ v (S₃ y) := by
    change inner ℝ (immersionShapeOperator I_M I_N φ y (ν y) v) (S₃ y) = μ₁ * inner ℝ v (S₃ y)
    rw [inner_immersionShapeOperator_comm (φ.contMDiff.contMDiffAt.of_le (by simp)) (ν y),
      show (immersionShapeOperator I_M I_N φ y (ν y)) (S₃ y) = μ₁ • S₃ y from hE₃ y hy,
      real_inner_smul_right]
  change inner ℝ (((cov.hom cov A_f y (S₁ y)) (S₂ y)) - ((cov.hom cov A_f y (S₂ y)) (S₁ y)))
      (S₃ y) = 0 at hcod
  rw [inner_sub_left, hhom₁, hhom₂, inner_sub_left, inner_sub_left, hcov₁, hcov₂,
    smul_apply, smul_apply, real_inner_smul_left, real_inner_smul_left, hAS₃, hAS₃] at hcod
  have hmul : (μ₂ - μ₁) * inner ℝ (cov S₂ y (S₁ y)) (S₃ y) = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne.symm)

omit [I_N.Boundaryless] in
private lemma codazzi_same_eigenspace
    {J_N : SmoothAlmostComplexStructure I_N N} {c : ℝ}
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {φ : C^∞⟮I_M, M; I_N, N⟯} (hφ : IsIsometricImmersion I_M I_N ∞ φ)
    (hN : IsComplexSpaceForm J_N c)
    {U : Set M} (hU : IsOpen U)
    {ν : Π y : M, TangentSpace I_N (φ y)}
    (hν : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N
        (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (ν y)) U)
    (hν_mem : ∀ y ∈ U, ν y ∈ (LinearMap.range (mfderiv I_M I_N φ y).toLinearMap)ᗮ)
    (hν_norm : ∀ y ∈ U, ‖ν y‖ = 1)
    {m β μ₁ μ₂ : ℝ} {p : ℕ} (hne : μ₁ ≠ μ₂) (hsum : μ₁ + μ₂ = m) (hprod : μ₁ * μ₂ = β)
    (hquad : ∀ y ∈ U, ∀ X : TangentSpace I_M y,
      (immersionShapeOperator I_M I_N φ y (ν y)).toContinuousLinearMap
          ((immersionShapeOperator I_M I_N φ y (ν y)).toContinuousLinearMap X) -
        m • (immersionShapeOperator I_M I_N φ y (ν y)).toContinuousLinearMap X + β • X +
        (3 * c / 4 * inner ℝ X (reebVector I_M J_N φ y (ν y))) •
          reebVector I_M J_N φ y (ν y) = 0)
    {Z : Fin p → Π y : M, TangentSpace I_M y}
    (hZ_sm : ∀ i, CMDiff[U] ∞ (T% (Z i)))
    (hEZ : ∀ i, ∀ y ∈ U, immersionShapeOperator I_M I_N φ y (ν y) (Z i y) = μ₂ • Z i y)
    (hξZ : ∀ i, ∀ y ∈ U, inner ℝ (Z i y) (reebVector I_M J_N φ y (ν y)) = 0)
    (hZ_span : ∀ y ∈ U, Module.End.eigenspace (immersionShapeOperator I_M I_N φ y (ν y)) μ₂ ≤
      Submodule.span ℝ (Set.range (fun i : Fin p ↦ Z i y)))
    {S₁ S₂ : Π y : M, TangentSpace I_M y}
    (hS₁ : CMDiff[U] ∞ (T% S₁)) (hS₂ : CMDiff[U] ∞ (T% S₂))
    (hE₁ : ∀ y ∈ U, immersionShapeOperator I_M I_N φ y (ν y) (S₁ y) = μ₁ • S₁ y)
    (hE₂ : ∀ y ∈ U, immersionShapeOperator I_M I_N φ y (ν y) (S₂ y) = μ₁ • S₂ y)
    (hξ₁ : ∀ y ∈ U, inner ℝ (S₁ y) (reebVector I_M J_N φ y (ν y)) = 0)
    (hξ₂ : ∀ y ∈ U, inner ℝ (S₂ y) (reebVector I_M J_N φ y (ν y)) = 0)
    (hPS₁ : ∀ y ∈ U, tangentialKahlerOp I_M J_N φ y (S₁ y) ∈
      Module.End.eigenspace (immersionShapeOperator I_M I_N φ y (ν y)) μ₂)
    {y : M} (hy : y ∈ U) :
    leviCivitaConnection I_M M S₂ y (S₁ y) ∈
      Module.End.eigenspace (immersionShapeOperator I_M I_N φ y (ν y)) μ₁ := by
  let ξ_f : Π z : M, TangentSpace I_M z := fun z ↦ reebVector I_M J_N φ z (ν z)
  have hξ_sm := contMDiffOn_reebVector (J_N := J_N) φ hU hν hν_mem
  have hS₂_md := contMDiffAt_of_mem hU hy hS₂
  have hξ_md := contMDiffAt_of_mem hU hy hξ_sm
  have hξ_orth : inner ℝ (leviCivitaConnection I_M M S₂ y (S₁ y)) (ξ_f y) = 0 := by
    have hconst : (fun z ↦ inner ℝ (S₂ z) (ξ_f z)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ hξ₂ z hz
    have hm := (isMetricCompatible_leviCivitaConnection I_M).mvfderiv_inner_eq S₁ hS₂_md hξ_md
    rw [hconst.mvfderiv_eq, mvfderiv_const, zero_apply] at hm
    have hcovξ := leviCivitaConnection_reebVector_eq_tangentialKahlerOp_shapeOperator hN.1 hcodim
      hφ hU hy hν hν_mem hν_norm (S₁ y)
    have hPS₁_y : immersionShapeOperator I_M I_N φ y (ν y)
        (tangentialKahlerOp I_M J_N φ y (S₁ y)) = μ₂ • tangentialKahlerOp I_M J_N φ y (S₁ y) :=
      Module.End.mem_eigenspace_iff.mp (hPS₁ y hy)
    have hS₂_PS₁ : inner ℝ (S₂ y) (tangentialKahlerOp I_M J_N φ y (S₁ y)) = 0 := by
      have hsymm := inner_immersionShapeOperator_comm
        (φ.contMDiff.contMDiffAt.of_le (by simp)) (ν y) (S₂ y)
        (tangentialKahlerOp I_M J_N φ y (S₁ y))
      rw [hE₂ y hy, hPS₁_y, real_inner_smul_left, real_inner_smul_right] at hsymm
      exact (mul_eq_zero.mp (by linarith)).resolve_left (sub_ne_zero.mpr hne)
    change 0 = inner ℝ (leviCivitaConnection I_M M S₂ y (S₁ y)) (ξ_f y) +
        inner ℝ (S₂ y) (leviCivitaConnection I_M M ξ_f y (S₁ y)) at hm
    rw [hcovξ, hE₁ y hy, map_smul, real_inner_smul_right, hS₂_PS₁, mul_zero, add_zero] at hm
    exact hm.symm
  have hZi_orth (i : Fin p) :
      inner ℝ (leviCivitaConnection I_M M S₂ y (S₁ y)) (Z i y) = 0 := by
    have hconst : (fun z ↦ inner ℝ (S₂ z) (Z i z)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hU.mem_nhds hy] with z hz
      have hsymm := inner_immersionShapeOperator_comm
        (φ.contMDiff.contMDiffAt.of_le (by simp)) (ν z) (S₂ z) (Z i z)
      rw [hE₂ z hz, hEZ i z hz, real_inner_smul_left, real_inner_smul_right] at hsymm
      exact (mul_eq_zero.mp (by linarith)).resolve_left (sub_ne_zero.mpr hne)
    have hm := (isMetricCompatible_leviCivitaConnection I_M).mvfderiv_inner_eq S₁ hS₂_md
      (contMDiffAt_of_mem hU hy (hZ_sm i))
    rw [hconst.mvfderiv_eq, mvfderiv_const, zero_apply] at hm
    have hcross := codazzi_cross_eigenspace hcodim hφ hN hU hν hν_mem hν_norm hne hS₁ (hZ_sm i) hS₂
      hE₁ (hEZ i) hE₂ hξ₁ (hξZ i) hξ₂ hy
    change 0 = inner ℝ (leviCivitaConnection I_M M S₂ y (S₁ y)) (Z i y) +
        inner ℝ (S₂ y) (leviCivitaConnection I_M M (Z i) y (S₁ y)) at hm
    rw [real_inner_comm _ (S₂ y), hcross, add_zero] at hm
    exact hm.symm
  have hE₂_orth : ∀ w ∈ Module.End.eigenspace (immersionShapeOperator I_M I_N φ y (ν y)) μ₂,
      inner ℝ (leviCivitaConnection I_M M S₂ y (S₁ y)) w = 0 := by
    intro w hw
    have hw_span := hZ_span y hy hw
    rw [Submodule.mem_span_range_iff_exists_fun] at hw_span
    obtain ⟨c_w, hcw⟩ := hw_span
    rw [← hcw, inner_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [real_inner_smul_right, hZi_orth i, mul_zero]
  have hA_symm : (immersionShapeOperator I_M I_N φ y
      (ν y)).toContinuousLinearMap.toLinearMap.IsSymmetric :=
    fun a b ↦ inner_immersionShapeOperator_comm (φ.contMDiff.contMDiffAt.of_le (by simp)) (ν y) a b
  exact einsteinHypersurface_mem_eigenspace_of_orth hA_symm (hquad y hy) hsum hprod hne hξ_orth
    hE₂_orth

omit [I_N.Boundaryless] in
private lemma codazzi_gauss_contradiction
    {J_N : SmoothAlmostComplexStructure I_N N} {c : ℝ}
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    (hc : c ≠ 0) (hN : IsComplexSpaceForm J_N c)
    {fc : C^∞⟮I_M, M; I_N, N⟯} (hφ_fc : IsIsometricImmersion I_M I_N ∞ fc)
    {W₂ W₃ W₄ : Set M} (hW₄ : IsOpen W₄) {x₀ : M} (hx₀W₄ : x₀ ∈ W₄)
    (hW₄₃ : W₄ ⊆ W₃) (hW₄₂ : ∀ y ∈ W₄, y ∈ W₂)
    {ν : Π y : M, TangentSpace I_N (fc y)}
    (hν_W₄ : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N
        (E := (fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (ν y)) W₄)
    (hν_mem₂ : ∀ y ∈ W₂, ν y ∈ (LinearMap.range (mfderiv I_M I_N fc y).toLinearMap)ᗮ)
    (hν_norm₂ : ∀ y ∈ W₂, ‖ν y‖ = 1)
    {m₀ β₀ α₀ lam1 lam2 : ℝ} {p : ℕ}
    (hp_ge2 : 2 ≤ p) (hm0_sq : ((p : ℝ) - 1) * (2 * (p : ℝ) - 1) * m₀ ^ 2 + 2 * c = 0)
    (hα0_eq : α₀ = (1 - (p : ℝ)) * m₀) (hrel_β0 : 2 * β₀ - α₀ * m₀ = c / 2)
    (hlt : lam1 < lam2) (hsum : lam1 + lam2 = m₀) (hprod : lam1 * lam2 = β₀)
    (h2r1 : 2 * lam1 - α₀ ≠ 0) (h2r2 : 2 * lam2 - α₀ ≠ 0)
    (h1_α : α₀ ^ 2 - m₀ * α₀ + β₀ + 3 * c / 4 = 0)
    (hP2 : ∀ y ∈ W₂, ∀ u : TangentSpace I_M y,
      tangentialKahlerOp I_M J_N fc y (tangentialKahlerOp I_M J_N fc y u) =
        -u + inner ℝ u (reebVector I_M J_N fc y (ν y)) • reebVector I_M J_N fc y (ν y))
    (hquad_0 : ∀ y ∈ W₃, ∀ X : TangentSpace I_M y,
      (immersionShapeOperator I_M I_N fc y (ν y)).toContinuousLinearMap
          ((immersionShapeOperator I_M I_N fc y (ν y)).toContinuousLinearMap X) -
        m₀ • (immersionShapeOperator I_M I_N fc y (ν y)).toContinuousLinearMap X + β₀ • X +
        (3 * c / 4 * inner ℝ X (reebVector I_M J_N fc y (ν y))) •
          reebVector I_M J_N fc y (ν y) = 0)
    (hAξ_0 : ∀ y ∈ W₃,
      (immersionShapeOperator I_M I_N fc y (ν y)).toContinuousLinearMap
          (reebVector I_M J_N fc y (ν y)) =
        α₀ • reebVector I_M J_N fc y (ν y))
    (hCod_0 : ∀ y ∈ W₃, ∀ u : TangentSpace I_M y,
      inner ℝ u (reebVector I_M J_N fc y (ν y)) = 0 →
      (2 : ℕ) • (immersionShapeOperator I_M I_N fc y (ν y)).toContinuousLinearMap
          (tangentialKahlerOp I_M J_N fc y
            ((immersionShapeOperator I_M I_N fc y (ν y)).toContinuousLinearMap u)) -
        α₀ • ((immersionShapeOperator I_M I_N fc y (ν y)).toContinuousLinearMap
            (tangentialKahlerOp I_M J_N fc y u) +
          tangentialKahlerOp I_M J_N fc y
            ((immersionShapeOperator I_M I_N fc y (ν y)).toContinuousLinearMap u)) =
        (c / 2) • tangentialKahlerOp I_M J_N fc y u)
    {X Y : Fin p → Π y : M, TangentSpace I_M y}
    (hX_sm : ∀ i, CMDiff[W₄] ∞ (T% (X i))) (hY_sm : ∀ i, CMDiff[W₄] ∞ (T% (Y i)))
    (hEX : ∀ i, ∀ y ∈ W₄, immersionShapeOperator I_M I_N fc y (ν y) (X i y) = lam1 • X i y)
    (hEY : ∀ i, ∀ y ∈ W₄, immersionShapeOperator I_M I_N fc y (ν y) (Y i y) = lam2 • Y i y)
    (hX_span : ∀ y ∈ W₄, Module.End.eigenspace (immersionShapeOperator I_M I_N fc y (ν y)) lam1 ≤
      Submodule.span ℝ (Set.range (fun i : Fin p ↦ X i y)))
    (hY_span : ∀ y ∈ W₄, Module.End.eigenspace (immersionShapeOperator I_M I_N fc y (ν y)) lam2 ≤
      Submodule.span ℝ (Set.range (fun i : Fin p ↦ Y i y)))
    (hdim_E1 : Module.finrank ℝ (Module.End.eigenspace
      (immersionShapeOperator I_M I_N fc x₀ (ν x₀)) lam1) = p) : False := by
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have : ContMDiffVectorBundle ∞ E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  let cov := leviCivitaConnection I_M M
  let ξ : Π y : M, TangentSpace I_M y := fun y ↦ reebVector I_M J_N fc y (ν y)
  let P : Π y : M, TangentSpace I_M y →L[ℝ] TangentSpace I_M y :=
    fun y ↦ tangentialKahlerOp I_M J_N fc y
  have hP_sm := contMDiff_tangentialKahlerOp J_N fc.contMDiff
  have hP_skew (y : M) (u v : TangentSpace I_M y) : inner ℝ (P y u) v = -inner ℝ u (P y v) :=
    inner_tangentialKahlerOp_skew hN.1.1 fc y u v
  have hA_symm (y : M) :
      (immersionShapeOperator I_M I_N fc y (ν y)).toContinuousLinearMap.toLinearMap.IsSymmetric :=
    fun u v ↦ inner_immersionShapeOperator_comm (fc.contMDiff.contMDiffAt.of_le (by simp))
      (ν y) u v
  have hA_eq (y : M) :
      (immersionShapeOperator I_M I_N fc y (ν y)).toContinuousLinearMap.toLinearMap =
        immersionShapeOperator I_M I_N fc y (ν y) :=
    LinearMap.coe_toContinuousLinearMap _
  have hP_maps12 (y : M) (hy : y ∈ W₄) {u : TangentSpace I_M y}
      (hu : u ∈ Module.End.eigenspace (immersionShapeOperator I_M I_N fc y (ν y)) lam1) :
      P y u ∈ Module.End.eigenspace (immersionShapeOperator I_M I_N fc y (ν y)) lam2 := by
    rw [← hA_eq y] at hu ⊢
    exact einsteinHypersurface_P_maps_eigenspace hc (hA_symm y) (hAξ_0 y (hW₄₃ hy)) h1_α hsum
      hprod hrel_β0 h2r1 (hCod_0 y (hW₄₃ hy)) hu
  have hP_maps21 (y : M) (hy : y ∈ W₄) {u : TangentSpace I_M y}
      (hu : u ∈ Module.End.eigenspace (immersionShapeOperator I_M I_N fc y (ν y)) lam2) :
      P y u ∈ Module.End.eigenspace (immersionShapeOperator I_M I_N fc y (ν y)) lam1 := by
    rw [← hA_eq y] at hu ⊢
    exact einsteinHypersurface_P_maps_eigenspace hc (hA_symm y) (hAξ_0 y (hW₄₃ hy)) h1_α
      (by linarith) (by linarith) hrel_β0 h2r2 (hCod_0 y (hW₄₃ hy)) hu
  have hr1 : lam1 ^ 2 - m₀ * lam1 + β₀ = 0 := by rw [← hsum, ← hprod]; ring
  have hr2 : lam2 ^ 2 - m₀ * lam2 + β₀ = 0 := by rw [← hsum, ← hprod]; ring
  have hξ_eig (r : ℝ) (hr : r ^ 2 - m₀ * r + β₀ = 0) (y : M) (hy : y ∈ W₄)
      {v : TangentSpace I_M y}
      (hv : immersionShapeOperator I_M I_N fc y (ν y) v = r • v) : inner ℝ v (ξ y) = 0 := by
    have hv' : v ∈ Module.End.eigenspace
        (immersionShapeOperator I_M I_N fc y (ν y)).toContinuousLinearMap.toLinearMap r := by
      rw [hA_eq y]; exact Module.End.mem_eigenspace_iff.mpr hv
    exact einsteinHypersurface_eigenspace_orth_reeb hc (hA_symm y) (hAξ_0 y (hW₄₃ hy)) h1_α hr hv'
  let _ : FiniteDimensional ℝ (TangentSpace I_M x₀) :=
    VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x₀
  let b₁ := stdOrthonormalBasis ℝ
    (Module.End.eigenspace (immersionShapeOperator I_M I_N fc x₀ (ν x₀)) lam1)
  let e₁ : TangentSpace I_M x₀ := (b₁ ⟨0, by omega⟩).1
  let e₂ : TangentSpace I_M x₀ := (b₁ ⟨1, by omega⟩).1
  have he₁_norm : ‖e₁‖ = 1 := b₁.orthonormal.1 ⟨0, by omega⟩
  have he₂_norm : ‖e₂‖ = 1 := b₁.orthonormal.1 ⟨1, by omega⟩
  have he₁₂_orth : inner ℝ e₁ e₂ = 0 := by
    have hne01 : (⟨0, by omega⟩ : Fin (Module.finrank ℝ (Module.End.eigenspace
        (immersionShapeOperator I_M I_N fc x₀ (ν x₀)) lam1))) ≠ ⟨1, by omega⟩ := by
      simp [Fin.ext_iff]
    exact b₁.orthonormal.2 hne01
  have he₁_eig : immersionShapeOperator I_M I_N fc x₀ (ν x₀) e₁ = lam1 • e₁ :=
    Module.End.mem_eigenspace_iff.mp (b₁ ⟨0, by omega⟩).2
  have he₂_eig : immersionShapeOperator I_M I_N fc x₀ (ν x₀) e₂ = lam1 • e₂ :=
    Module.End.mem_eigenspace_iff.mp (b₁ ⟨1, by omega⟩).2
  have he₁ξ : inner ℝ e₁ (ξ x₀) = 0 := hξ_eig lam1 hr1 x₀ hx₀W₄ he₁_eig
  have he₂ξ : inner ℝ e₂ (ξ x₀) = 0 := hξ_eig lam1 hr1 x₀ hx₀W₄ he₂_eig
  have h1_span := hX_span x₀ hx₀W₄ (b₁ ⟨0, by omega⟩).2
  rw [Submodule.mem_span_range_iff_exists_fun] at h1_span
  obtain ⟨c₁, hc₁⟩ := h1_span
  have h2_span := hX_span x₀ hx₀W₄ (b₁ ⟨1, by omega⟩).2
  rw [Submodule.mem_span_range_iff_exists_fun] at h2_span
  obtain ⟨c₂, hc₂⟩ := h2_span
  let U_f : Π y : M, TangentSpace I_M y := fun y ↦ ∑ i, c₁ i • X i y
  let V_f : Π y : M, TangentSpace I_M y := fun y ↦ ∑ i, c₂ i • X i y
  let W_f : Π y : M, TangentSpace I_M y := fun y ↦ P y (V_f y)
  have hU_x₀ : U_f x₀ = e₁ := hc₁
  have hV_x₀ : V_f x₀ = e₂ := hc₂
  have hW_x₀ : W_f x₀ = P x₀ e₂ := by dsimp only [W_f]; rw [hV_x₀]
  have hU_sm : CMDiff[W₄] ∞ (T% U_f) :=
    ContMDiffOn.sum_section fun i _ ↦ (hX_sm i).const_smul_section
  have hV_sm : CMDiff[W₄] ∞ (T% V_f) :=
    ContMDiffOn.sum_section fun i _ ↦ (hX_sm i).const_smul_section
  have hW_sm : CMDiff[W₄] ∞ (T% W_f) :=
    (hP_sm.contMDiffOn.mono (Set.subset_univ _)).clm_bundle_apply hV_sm
  have hU_eig (y : M) (hy : y ∈ W₄) :
      immersionShapeOperator I_M I_N fc y (ν y) (U_f y) = lam1 • U_f y := by
    dsimp only [U_f]; rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.map_smul, hEX i y hy, smul_comm]
  have hV_eig (y : M) (hy : y ∈ W₄) :
      immersionShapeOperator I_M I_N fc y (ν y) (V_f y) = lam1 • V_f y := by
    dsimp only [V_f]; rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.map_smul, hEX i y hy, smul_comm]
  have hW_eig (y : M) (hy : y ∈ W₄) :
      immersionShapeOperator I_M I_N fc y (ν y) (W_f y) = lam2 • W_f y :=
    Module.End.mem_eigenspace_iff.mp
      (hP_maps12 y hy (Module.End.mem_eigenspace_iff.mpr (hV_eig y hy)))
  have hξX (i : Fin p) (y : M) (hy : y ∈ W₄) := hξ_eig lam1 hr1 y hy (hEX i y hy)
  have hξY (i : Fin p) (y : M) (hy : y ∈ W₄) := hξ_eig lam2 hr2 y hy (hEY i y hy)
  have hξU (y : M) (hy : y ∈ W₄) := hξ_eig lam1 hr1 y hy (hU_eig y hy)
  have hξW (y : M) (hy : y ∈ W₄) := hξ_eig lam2 hr2 y hy (hW_eig y hy)
  have hPU_eig (y : M) (hy : y ∈ W₄) :
      P y (U_f y) ∈ Module.End.eigenspace (immersionShapeOperator I_M I_N fc y (ν y)) lam2 :=
    hP_maps12 y hy (Module.End.mem_eigenspace_iff.mpr (hU_eig y hy))
  have hPY_eig (i : Fin p) (y : M) (hy : y ∈ W₄) :
      P y (Y i y) ∈ Module.End.eigenspace (immersionShapeOperator I_M I_N fc y (ν y)) lam1 :=
    hP_maps21 y hy (Module.End.mem_eigenspace_iff.mpr (hEY i y hy))
  have hPW_eig (y : M) (hy : y ∈ W₄) :
      P y (W_f y) ∈ Module.End.eigenspace (immersionShapeOperator I_M I_N fc y (ν y)) lam1 :=
    hP_maps21 y hy (Module.End.mem_eigenspace_iff.mpr (hW_eig y hy))
  have hE12_orth (y : M) (a b : TangentSpace I_M y)
      (ha : a ∈ Module.End.eigenspace (immersionShapeOperator I_M I_N fc y (ν y)) lam1)
      (hb : b ∈ Module.End.eigenspace (immersionShapeOperator I_M I_N fc y (ν y)) lam2) :
      inner ℝ a b = 0 := by
    have hs := inner_immersionShapeOperator_comm (fc.contMDiff.contMDiffAt.of_le (by simp))
      (ν y) a b
    rw [Module.End.mem_eigenspace_iff.mp ha, Module.End.mem_eigenspace_iff.mp hb,
      real_inner_smul_left, real_inner_smul_right] at hs
    have hmul : (lam1 - lam2) * inner ℝ a b = 0 := by rw [sub_mul, sub_eq_zero]; exact hs
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hlt.ne)
  have hR_zero : inner ℝ (cov.curvatureTensor x₀ (U_f x₀) (W_f x₀) (W_f x₀)) (U_f x₀) = 0 := by
    rw [cov.curvatureTensor_apply_of_contMDiffOn x₀ hW₄ hx₀W₄ hU_sm hW_sm hW_sm,
      cov.curvatureOperator_apply, inner_sub_left, inner_sub_left]
    have hcov_W_sm : CMDiff[W₄] ∞ (T% (fun y ↦ cov W_f y (W_f y))) :=
      ((cov.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) hW₄).contMDiff
        (hW_sm.of_le (by simp))).clm_bundle_apply hW_sm
    have hcov_WU_sm : CMDiff[W₄] ∞ (T% (fun y ↦ cov W_f y (U_f y))) :=
      ((cov.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) hW₄).contMDiff
        (hW_sm.of_le (by simp))).clm_bundle_apply hU_sm
    have hWW_mem (y : M) (hy : y ∈ W₄) :
        cov W_f y (W_f y) ∈
          Module.End.eigenspace (immersionShapeOperator I_M I_N fc y (ν y)) lam2 :=
      codazzi_same_eigenspace hcodim hφ_fc hN hW₄ hν_W₄ (fun z hz ↦ hν_mem₂ z (hW₄₂ z hz))
        (fun z hz ↦ hν_norm₂ z (hW₄₂ z hz)) hlt.ne' (by linarith) (by linarith)
        (fun z hz ↦ hquad_0 z (hW₄₃ hz)) hX_sm hEX hξX hX_span hW_sm hW_sm hW_eig hW_eig
        hξW hξW hPW_eig hy
    have hUU_mem :
        cov U_f x₀ (U_f x₀) ∈
          Module.End.eigenspace (immersionShapeOperator I_M I_N fc x₀ (ν x₀)) lam1 :=
      codazzi_same_eigenspace hcodim hφ_fc hN hW₄ hν_W₄ (fun z hz ↦ hν_mem₂ z (hW₄₂ z hz))
        (fun z hz ↦ hν_norm₂ z (hW₄₂ z hz)) hlt.ne hsum hprod (fun z hz ↦ hquad_0 z (hW₄₃ hz))
        hY_sm hEY hξY hY_span hU_sm hU_sm hU_eig hU_eig hξU hξU hPU_eig hx₀W₄
    have ht1 : inner ℝ (cov (fun y ↦ cov W_f y (W_f y)) x₀ (U_f x₀)) (U_f x₀) = 0 := by
      have hconst : (fun y ↦ inner ℝ (cov W_f y (W_f y)) (U_f y)) =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hW₄.mem_nhds hx₀W₄] with y hy
        rw [real_inner_comm]
        exact hE12_orth y _ _ (Module.End.mem_eigenspace_iff.mpr (hU_eig y hy)) (hWW_mem y hy)
      have hm := (isMetricCompatible_leviCivitaConnection I_M).mvfderiv_inner_eq U_f
        (contMDiffAt_of_mem hW₄ hx₀W₄ hcov_W_sm) (contMDiffAt_of_mem hW₄ hx₀W₄ hU_sm)
      rw [hconst.mvfderiv_eq, mvfderiv_const, zero_apply] at hm
      have h0 := hE12_orth x₀ _ _ hUU_mem (hWW_mem x₀ hx₀W₄)
      rw [real_inner_comm] at h0
      linarith
    have hWU_ξ : inner ℝ (cov W_f x₀ (U_f x₀)) (ξ x₀) = 0 := by
      have hconst : (fun y ↦ inner ℝ (W_f y) (ξ y)) =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hW₄.mem_nhds hx₀W₄) fun y hy ↦ hξW y hy
      have hξ_md := contMDiffAt_of_mem hW₄ hx₀W₄ (contMDiffOn_reebVector (J_N := J_N) fc hW₄
        hν_W₄ (fun z hz ↦ hν_mem₂ z (hW₄₂ z hz)))
      have hm := (isMetricCompatible_leviCivitaConnection I_M).mvfderiv_inner_eq U_f
        (contMDiffAt_of_mem hW₄ hx₀W₄ hW_sm) hξ_md
      rw [hconst.mvfderiv_eq, mvfderiv_const, zero_apply] at hm
      dsimp only [ξ] at hm
      rw [leviCivitaConnection_reebVector_eq_tangentialKahlerOp_shapeOperator hN.1 hcodim hφ_fc
        hW₄ hx₀W₄ hν_W₄ (fun z hz ↦ hν_mem₂ z (hW₄₂ z hz)) (fun z hz ↦ hν_norm₂ z (hW₄₂ z hz))
        (U_f x₀), hU_eig x₀ hx₀W₄, map_smul, real_inner_smul_right] at hm
      have hPUW : inner ℝ (W_f x₀) (P x₀ (U_f x₀)) = 0 := by
        rw [hW_x₀, hU_x₀, hP_skew x₀ e₂ (P x₀ e₁), hP2 x₀ (hW₄₂ x₀ hx₀W₄) e₁, inner_add_right,
          inner_neg_right, he₁ξ, zero_smul, inner_zero_right, add_zero,
          real_inner_comm, he₁₂_orth, neg_zero, neg_zero]
      change 0 = inner ℝ (cov W_f x₀ (U_f x₀)) (ξ x₀) + lam1 * inner ℝ (W_f x₀) (P x₀ (U_f x₀))
        at hm
      rw [hPUW, mul_zero, add_zero] at hm; exact hm.symm
    have hWU_mem :
        cov W_f x₀ (U_f x₀) ∈
          Module.End.eigenspace (immersionShapeOperator I_M I_N fc x₀ (ν x₀)) lam2 := by
      rw [← hA_eq x₀]
      refine einsteinHypersurface_mem_eigenspace_of_orth (hA_symm x₀) (hquad_0 x₀ (hW₄₃ hx₀W₄))
        (by linarith) (by linarith) hlt.ne' hWU_ξ fun w hw ↦ ?_
      rw [hA_eq x₀] at hw
      have hws := hX_span x₀ hx₀W₄ hw
      rw [Submodule.mem_span_range_iff_exists_fun] at hws
      obtain ⟨cw, hcw⟩ := hws
      rw [← hcw, inner_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [real_inner_smul_right, codazzi_cross_eigenspace hcodim hφ_fc hN hW₄ hν_W₄
          (fun z hz ↦ hν_mem₂ z (hW₄₂ z hz)) (fun z hz ↦ hν_norm₂ z (hW₄₂ z hz)) hlt.ne
          hU_sm hW_sm (hX_sm i) hU_eig hW_eig (hEX i) hξU hξW (hξX i) hx₀W₄, mul_zero]
    have hUW_ξ : inner ℝ (cov U_f x₀ (W_f x₀)) (ξ x₀) = 0 := by
      have hconst : (fun y ↦ inner ℝ (U_f y) (ξ y)) =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hW₄.mem_nhds hx₀W₄) fun y hy ↦ hξU y hy
      have hξ_md := contMDiffAt_of_mem hW₄ hx₀W₄ (contMDiffOn_reebVector (J_N := J_N) fc hW₄
        hν_W₄ (fun z hz ↦ hν_mem₂ z (hW₄₂ z hz)))
      have hm := (isMetricCompatible_leviCivitaConnection I_M).mvfderiv_inner_eq W_f
        (contMDiffAt_of_mem hW₄ hx₀W₄ hU_sm) hξ_md
      rw [hconst.mvfderiv_eq, mvfderiv_const, zero_apply] at hm
      dsimp only [ξ] at hm
      rw [leviCivitaConnection_reebVector_eq_tangentialKahlerOp_shapeOperator hN.1 hcodim hφ_fc
        hW₄ hx₀W₄ hν_W₄ (fun z hz ↦ hν_mem₂ z (hW₄₂ z hz)) (fun z hz ↦ hν_norm₂ z (hW₄₂ z hz))
        (W_f x₀), hW_eig x₀ hx₀W₄, map_smul, real_inner_smul_right] at hm
      have hUP2 : inner ℝ (U_f x₀) (P x₀ (W_f x₀)) = 0 := by
        rw [hU_x₀, hW_x₀, hP2 x₀ (hW₄₂ x₀ hx₀W₄) e₂, inner_add_right, inner_neg_right,
          he₂ξ, zero_smul, inner_zero_right, add_zero, he₁₂_orth, neg_zero]
      change 0 = inner ℝ (cov U_f x₀ (W_f x₀)) (ξ x₀) + lam2 * inner ℝ (U_f x₀) (P x₀ (W_f x₀))
        at hm
      rw [hUP2, mul_zero, add_zero] at hm; exact hm.symm
    have hUW_mem :
        cov U_f x₀ (W_f x₀) ∈
          Module.End.eigenspace (immersionShapeOperator I_M I_N fc x₀ (ν x₀)) lam1 := by
      rw [← hA_eq x₀]
      refine einsteinHypersurface_mem_eigenspace_of_orth (hA_symm x₀) (hquad_0 x₀ (hW₄₃ hx₀W₄))
        hsum hprod hlt.ne hUW_ξ fun w hw ↦ ?_
      rw [hA_eq x₀] at hw
      have hws := hY_span x₀ hx₀W₄ hw
      rw [Submodule.mem_span_range_iff_exists_fun] at hws
      obtain ⟨cw, hcw⟩ := hws
      rw [← hcw, inner_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [real_inner_smul_right, codazzi_cross_eigenspace hcodim hφ_fc hN hW₄ hν_W₄
          (fun z hz ↦ hν_mem₂ z (hW₄₂ z hz)) (fun z hz ↦ hν_norm₂ z (hW₄₂ z hz)) hlt.ne'
          hW_sm hU_sm (hY_sm i) hW_eig hU_eig (hEY i) hξW hξU (hξY i) hx₀W₄, mul_zero]
    have ht2 : inner ℝ (cov (fun y ↦ cov W_f y (U_f y)) x₀ (W_f x₀)) (U_f x₀) = 0 := by
      have hconst : (fun y ↦ inner ℝ (cov W_f y (U_f y)) (U_f y)) =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hW₄.mem_nhds hx₀W₄) fun y hy ↦
          codazzi_cross_eigenspace hcodim hφ_fc hN hW₄ hν_W₄
            (fun z hz ↦ hν_mem₂ z (hW₄₂ z hz)) (fun z hz ↦ hν_norm₂ z (hW₄₂ z hz)) hlt.ne
            hU_sm hW_sm hU_sm hU_eig hW_eig hU_eig hξU hξW hξU hy
      have hm := (isMetricCompatible_leviCivitaConnection I_M).mvfderiv_inner_eq W_f
        (contMDiffAt_of_mem hW₄ hx₀W₄ hcov_WU_sm) (contMDiffAt_of_mem hW₄ hx₀W₄ hU_sm)
      rw [hconst.mvfderiv_eq, mvfderiv_const, zero_apply] at hm
      have h0 := hE12_orth x₀ _ _ hUW_mem hWU_mem
      rw [real_inner_comm] at h0
      linarith
    have ht3 :
        inner ℝ (cov W_f x₀ (VectorField.mlieBracket I_M U_f W_f x₀)) (U_f x₀) = 0 := by
      have htor := ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).mpr
        (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I_M))
      rw [CovariantDerivative.isTorsionFree_iff] at htor
      rw [← htor (contMDiffAt_of_mem hW₄ hx₀W₄ hU_sm) (contMDiffAt_of_mem hW₄ hx₀W₄ hW_sm),
        map_sub, inner_sub_left]
      have h1s := hY_span x₀ hx₀W₄ hWU_mem
      rw [Submodule.mem_span_range_iff_exists_fun] at h1s
      obtain ⟨d₁, hd₁⟩ := h1s
      have h2s := hX_span x₀ hx₀W₄ hUW_mem
      rw [Submodule.mem_span_range_iff_exists_fun] at h2s
      obtain ⟨d₂, hd₂⟩ := h2s
      have ha₁ : inner ℝ (cov W_f x₀ (cov W_f x₀ (U_f x₀))) (U_f x₀) = 0 := by
        rw [← hd₁, map_sum, sum_inner]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [map_smul, real_inner_smul_left]
        have hi := codazzi_same_eigenspace hcodim hφ_fc hN hW₄ hν_W₄
          (fun z hz ↦ hν_mem₂ z (hW₄₂ z hz)) (fun z hz ↦ hν_norm₂ z (hW₄₂ z hz)) hlt.ne'
          (by linarith) (by linarith) (fun z hz ↦ hquad_0 z (hW₄₃ hz))
          hX_sm hEX hξX hX_span (hY_sm i) hW_sm (hEY i) hW_eig (hξY i) hξW (hPY_eig i) hx₀W₄
        have h_orth := hE12_orth x₀ _ _ (Module.End.mem_eigenspace_iff.mpr (hU_eig x₀ hx₀W₄)) hi
        rw [real_inner_comm] at h_orth
        rw [h_orth, mul_zero]
      have ha₂ : inner ℝ (cov W_f x₀ (cov U_f x₀ (W_f x₀))) (U_f x₀) = 0 := by
        rw [← hd₂, map_sum, sum_inner]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [map_smul, real_inner_smul_left, codazzi_cross_eigenspace hcodim hφ_fc hN hW₄ hν_W₄
          (fun z hz ↦ hν_mem₂ z (hW₄₂ z hz)) (fun z hz ↦ hν_norm₂ z (hW₄₂ z hz)) hlt.ne
          (hX_sm i) hW_sm hU_sm (hEX i) hW_eig hU_eig (hξX i) hξW hξU hx₀W₄, mul_zero]
      rw [ha₁, ha₂, sub_zero]
    rw [ht1, ht2, ht3, sub_zero, sub_zero]
  have hR_gauss : inner ℝ (cov.curvatureTensor x₀ (U_f x₀) (W_f x₀) (W_f x₀)) (U_f x₀) =
      c / 4 + β₀ := by
    rw [inner_curvatureTensor_eq_ambient_add_secondFundamentalForm (hφ_fc.of_le (by simp)) x₀,
      hN.curvatureTensor_eq (fc x₀)]
    have hW_norm1 : inner ℝ (W_f x₀) (W_f x₀) = 1 := by
      rw [hW_x₀, hP_skew x₀ e₂ (P x₀ e₂), hP2 x₀ (hW₄₂ x₀ hx₀W₄) e₂, inner_add_right,
        inner_neg_right, he₂ξ, zero_smul, inner_zero_right, add_zero,
        real_inner_self_eq_norm_sq, he₂_norm, one_pow, neg_neg]
    have hU_norm1 : inner ℝ (U_f x₀) (U_f x₀) = 1 := by
      rw [hU_x₀, real_inner_self_eq_norm_sq, he₁_norm, one_pow]
    have hUW_orth : inner ℝ (U_f x₀) (W_f x₀) = 0 :=
      hE12_orth x₀ _ _ (Module.End.mem_eigenspace_iff.mpr (hU_eig x₀ hx₀W₄))
        (Module.End.mem_eigenspace_iff.mpr (hW_eig x₀ hx₀W₄))
    have hPUW_orth : inner ℝ (P x₀ (U_f x₀)) (W_f x₀) = 0 := by
      rw [hU_x₀, hW_x₀, hP_skew x₀ e₁ (P x₀ e₂), hP2 x₀ (hW₄₂ x₀ hx₀W₄) e₂, inner_add_right,
        inner_neg_right, he₂ξ, zero_smul, inner_zero_right, add_zero, he₁₂_orth, neg_zero,
        neg_zero]
    have hJ_WW : inner ℝ (J_N.almostComplexStructureAt (fc x₀) (mfderiv I_M I_N fc x₀ (W_f x₀)))
        (mfderiv I_M I_N fc x₀ (W_f x₀)) = 0 := by
      rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
      exact hN.1.1.inner_apply_self (fc x₀) _
    have hJ_UW : inner ℝ (J_N.almostComplexStructureAt (fc x₀) (mfderiv I_M I_N fc x₀ (U_f x₀)))
        (mfderiv I_M I_N fc x₀ (W_f x₀)) = 0 := by
      rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
      exact (inner_tangentialKahlerOp_left J_N fc x₀ (U_f x₀) (W_f x₀)).symm.trans hPUW_orth
    have hJ_WU : inner ℝ (J_N.almostComplexStructureAt (fc x₀) (mfderiv I_M I_N fc x₀ (W_f x₀)))
        (mfderiv I_M I_N fc x₀ (U_f x₀)) = 0 := by
      rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply, hN.1.1.inner_apply_left,
        real_inner_comm]
      rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at hJ_UW
      rw [hJ_UW, neg_zero]
    have hamb :
        inner ℝ (kahlerModelCurvatureTensor c (J_N.almostComplexStructureAt (fc x₀))
            (mfderiv I_M I_N fc x₀ (U_f x₀)) (mfderiv I_M I_N fc x₀ (W_f x₀))
            (mfderiv I_M I_N fc x₀ (W_f x₀))) (mfderiv I_M I_N fc x₀ (U_f x₀)) = c / 4 := by
      simp only [kahlerModelCurvatureTensor_def, real_inner_smul_left, inner_sub_left,
        inner_add_left]
      rw [hφ_fc.inner_mfderiv x₀ (W_f x₀) (W_f x₀), hφ_fc.inner_mfderiv x₀ (U_f x₀) (U_f x₀),
        hφ_fc.inner_mfderiv x₀ (U_f x₀) (W_f x₀), hJ_WW, hJ_UW, hJ_WU,
        hW_norm1, hU_norm1, hUW_orth]
      ring
    have hII_W : manifoldSecondFundamentalForm I_M I_N fc x₀ (W_f x₀) (W_f x₀) = lam2 • ν x₀ := by
      rw [manifoldSecondFundamentalForm_eq_inner_shapeOperator_smul hcodim (by norm_num) hφ_fc x₀
        (hν_mem₂ x₀ (hW₄₂ x₀ hx₀W₄)) (hν_norm₂ x₀ (hW₄₂ x₀ hx₀W₄)), hW_eig x₀ hx₀W₄,
        real_inner_smul_left, hW_norm1, mul_one]
    have hII_U : manifoldSecondFundamentalForm I_M I_N fc x₀ (U_f x₀) (U_f x₀) = lam1 • ν x₀ := by
      rw [manifoldSecondFundamentalForm_eq_inner_shapeOperator_smul hcodim (by norm_num) hφ_fc x₀
        (hν_mem₂ x₀ (hW₄₂ x₀ hx₀W₄)) (hν_norm₂ x₀ (hW₄₂ x₀ hx₀W₄)), hU_eig x₀ hx₀W₄,
        real_inner_smul_left, hU_norm1, mul_one]
    have hII_UW : manifoldSecondFundamentalForm I_M I_N fc x₀ (U_f x₀) (W_f x₀) = 0 := by
      rw [manifoldSecondFundamentalForm_eq_inner_shapeOperator_smul hcodim (by norm_num) hφ_fc x₀
        (hν_mem₂ x₀ (hW₄₂ x₀ hx₀W₄)) (hν_norm₂ x₀ (hW₄₂ x₀ hx₀W₄)), hU_eig x₀ hx₀W₄,
        real_inner_smul_left, hUW_orth, mul_zero, zero_smul]
    have hII_WU : manifoldSecondFundamentalForm I_M I_N fc x₀ (W_f x₀) (U_f x₀) = 0 := by
      rw [manifoldSecondFundamentalForm_symm (fc.contMDiff.contMDiffAt.of_le (by simp)), hII_UW]
    rw [hamb, hII_W, hII_U, hII_UW, hII_WU, inner_zero_left, sub_zero, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hν_norm₂ x₀ (hW₄₂ x₀ hx₀W₄), one_pow,
      mul_one, mul_comm lam2 lam1, hprod]
  have hβ0_eq : β₀ = -c / 4 := by linarith [hR_zero, hR_gauss]
  have hαm : (p - 1 : ℝ) * m₀ ^ 2 = c := by
    have h1' : -α₀ * m₀ = c := by linarith [hrel_β0, hβ0_eq]
    rw [hα0_eq] at h1'; linarith
  have hfinal : (2 * (p : ℝ) + 1) * c = 0 := by
    have h2' : (2 * (p : ℝ) - 1) * ((p - 1 : ℝ) * m₀ ^ 2) + 2 * c = 0 := by
      linarith [hm0_sq]
    rw [hαm] at h2'; linarith
  exact hc ((mul_eq_zero.mp hfinal).resolve_left (by positivity))

/-- **Local nonexistence of Einstein real hypersurfaces in nonflat complex space forms**
(Cecil–Ryan, Theorem 8.69): no nonempty open region `W` of a `C^∞` codimension-one isometric
immersion `φ : Mⁿ → Nⁿ⁺¹` (`n ≥ 3`) into a complex space form `(N, J_N, c)` with `c ≠ 0`
can be Einstein at every point of `W`. -/
theorem not_forall_mem_isEinsteinAt_of_isComplexSpaceForm_hypersurface
    {J_N : SmoothAlmostComplexStructure I_N N} {c : ℝ}
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    (hdim : 3 ≤ Module.finrank ℝ E_M) (hc : c ≠ 0) (hN : IsComplexSpaceForm J_N c)
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N ∞ φ)
    {W : Set M} (hW : IsOpen W) (hW_ne : W.Nonempty)
    (hEin : ∀ x ∈ W, (leviCivitaConnection I_M M).IsEinsteinAt x) : False := by
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have : ContMDiffVectorBundle ∞ E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  let cov := leviCivitaConnection I_M M
  let fc : C^∞⟮I_M, M; I_N, N⟯ := ⟨φ, hφ.contMDiff⟩
  have hφ_fc : IsIsometricImmersion I_M I_N ∞ fc := hφ
  obtain ⟨x₀, hx₀W⟩ := hW_ne
  have hdim_n1 : Module.finrank ℝ (LinearMap.range (mfderiv I_M I_N fc x₀).toLinearMap)ᗮ = 1 :=
    (finrank_orthogonal_range_mfderiv_eq_one_iff hφ_fc x₀).mpr hcodim
  obtain ⟨⟨w₀, hw₀_mem⟩, hw₀_ne'⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (by omega : 0 < Module.finrank ℝ
      (LinearMap.range (mfderiv I_M I_N fc x₀).toLinearMap)ᗮ)
  have hw₀_ne : w₀ ≠ 0 := fun h ↦ hw₀_ne' (Subtype.ext h)
  let ν₀ : TangentSpace I_N (fc x₀) := ‖w₀‖⁻¹ • w₀
  have hν₀_mem : ν₀ ∈ (LinearMap.range (mfderiv I_M I_N fc x₀).toLinearMap)ᗮ :=
    Submodule.smul_mem _ _ hw₀_mem
  have hν₀_norm : ‖ν₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hw₀_ne),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)]
  obtain ⟨W₀, hW₀, hx₀W₀, ν, hν_sm, _, hν_prop⟩ :=
    exists_contMDiff_unitNormal_around hφ_fc x₀ hν₀_mem hν₀_norm
  let W₁ := W ∩ W₀
  have hW₁ : IsOpen W₁ := hW.inter hW₀
  have hx₀W₁ : x₀ ∈ W₁ := ⟨hx₀W, hx₀W₀⟩
  let ρ : M → ℝ := fun y ↦ cov.scalarCurvature y / (Module.finrank ℝ E_M : ℝ)
  have hRic_ein : ∀ y ∈ W₁, cov.ricciTensor y = ρ y • innerₗ (TangentSpace I_M y) := by
    intro y hy
    have h := (cov.isEinsteinAt_iff_ricciTensor_eq_scalarCurvature_div_smul y).mp (hEin y hy.1)
    rwa [TauCeti.finrank_tangentSpace (I := I_M) y] at h
  have hmf_zero : ∀ y ∈ W₁, mfderiv I_M 𝓘(ℝ) ρ y = 0 := fun y hy ↦
    (CovariantDerivative.hasMFDerivAt_zero_of_ricciTensor_eq_smul_inner
      (isMetricCompatible_leviCivitaConnection I_M)
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I_M) (by omega)
      (Filter.eventually_of_mem (hW₁.mem_nhds hy) hRic_ein)).mfderiv
  have hρ_const : ρ =ᶠ[𝓝 x₀] fun _ ↦ ρ x₀ :=
    ((cov.contMDiff_scalarCurvature.div_const _).mdifferentiable (by simp)).mdifferentiableOn
      |>.eventuallyEq_const_of_mfderiv_eq_zero hW₁ hmf_zero hx₀W₁
  obtain ⟨W₂, hW₂_sub, hW₂, hx₀W₂⟩ := mem_nhds_iff.mp (hρ_const.and (hW₁.mem_nhds hx₀W₁))
  have hW₂₁ (y : M) (hy : y ∈ W₂) : y ∈ W₁ := (hW₂_sub hy).2
  have hν_W₂ : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N
        (E := (fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (ν y)) W₂ :=
    hν_sm.mono (fun y hy ↦ (hW₂₁ y hy).2)
  have hν_norm₂ (y : M) (hy : y ∈ W₂) : ‖ν y‖ = 1 := (hν_prop y (hW₂₁ y hy).2).1
  have hν_mem₂ (y : M) (hy : y ∈ W₂) :
      ν y ∈ (LinearMap.range (mfderiv I_M I_N fc y).toLinearMap)ᗮ :=
    (hν_prop y (hW₂₁ y hy).2).2
  let ρ₀ := ρ x₀
  let β₀ := ρ₀ - (c / 4) * ((Module.finrank ℝ E_M : ℝ) + 2)
  let ξ : Π y : M, TangentSpace I_M y := fun y ↦ reebVector I_M J_N fc y (ν y)
  let A : Π y : M, TangentSpace I_M y →L[ℝ] TangentSpace I_M y :=
    fun y ↦ (immersionShapeOperator I_M I_N fc y (ν y)).toContinuousLinearMap
  let P : Π y : M, TangentSpace I_M y →L[ℝ] TangentSpace I_M y :=
    fun y ↦ tangentialKahlerOp I_M J_N fc y
  have hξ_norm (y : M) (hy : y ∈ W₂) : ‖ξ y‖ = 1 :=
    norm_reebVector hN.1.1 hcodim hφ_fc y (hν_mem₂ y hy) (hν_norm₂ y hy)
  have hP_skew (y : M) (u v : TangentSpace I_M y) : inner ℝ (P y u) v = -inner ℝ u (P y v) :=
    inner_tangentialKahlerOp_skew hN.1.1 fc y u v
  have hPξ (y : M) (hy : y ∈ W₂) : P y (ξ y) = 0 :=
    tangentialKahlerOp_reebVector hN.1.1 hcodim hφ_fc y (hν_mem₂ y hy) (hν_norm₂ y hy)
  have hP2 (y : M) (hy : y ∈ W₂) (u : TangentSpace I_M y) :
      P y (P y u) = -u + inner ℝ u (ξ y) • ξ y :=
    tangentialKahlerOp_sq_unitNormal hN.1.1 hcodim hφ_fc y (hν_mem₂ y hy) (hν_norm₂ y hy) u
  have hA_symm (y : M) : (A y).toLinearMap.IsSymmetric := fun u v ↦
    inner_immersionShapeOperator_comm (fc.contMDiff.contMDiffAt.of_le (by simp)) (ν y) u v
  have hRic_y (y : M) (hy : y ∈ W₂) (u v : TangentSpace I_M y) :
      (c / 4) * (((Module.finrank ℝ (TangentSpace I_M y) : ℝ) + 2) * inner ℝ u v -
          3 * inner ℝ u (ξ y) * inner ℝ v (ξ y)) +
        LinearMap.trace ℝ (TangentSpace I_M y) (A y).toLinearMap * inner ℝ (A y u) v -
          inner ℝ (A y (A y u)) v = ρ₀ * inner ℝ u v := by
    have hrg := ricciTensor_eq_of_isComplexSpaceForm_unitNormal hcodim (hφ_fc.of_le (by simp)) hN y
      (hν_mem₂ y hy) (hν_norm₂ y hy) u v
    have hre := congrArg (fun B : LinearMap.BilinForm ℝ (TangentSpace I_M y) ↦ B u v)
      (hRic_ein y (hW₂₁ y hy))
    simp only [(hW₂_sub hy).1, LinearMap.smul_apply, smul_eq_mul, innerₗ_apply_apply] at hre
    change (((leviCivitaConnection I_M M).ricciTensor y) u) v = ρ₀ * inner ℝ u v at hre
    rw [hrg] at hre
    simpa only [ξ, A, LinearMap.coe_toContinuousLinearMap, LinearMap.coe_toContinuousLinearMap',
      TauCeti.finrank_tangentSpace (I := I_M) y] using hre
  have hquad_y (y : M) (hy : y ∈ W₂) :
      ∀ X : TangentSpace I_M y, A y (A y X) -
        LinearMap.trace ℝ (TangentSpace I_M y) (A y).toLinearMap • A y X + β₀ • X +
        (3 * c / 4 * inner ℝ X (ξ y)) • ξ y = 0 := by
    have h := einsteinHypersurface_quad_of_ricci (hRic_y y hy)
    simpa only [β₀, TauCeti.finrank_tangentSpace (I := I_M) y] using h
  have hAξ_y (y : M) (hy : y ∈ W₂) : A y (ξ y) = inner ℝ (A y (ξ y)) (ξ y) • ξ y :=
    einsteinHypersurface_reeb_eigenvector hc (hξ_norm y hy) (hquad_y y hy)
  have hCod_y (y : M) (hy : y ∈ W₂) : ∀ u : TangentSpace I_M y, inner ℝ u (ξ y) = 0 →
      (2 : ℕ) • A y (P y (A y u)) - inner ℝ (A y (ξ y)) (ξ y) • (A y (P y u) + P y (A y u)) =
        (c / 2) • P y u :=
    hypersurface_codazzi_reeb_identity hcodim hφ_fc hN hW₂ hy hν_W₂ hν_mem₂ hν_norm₂ hAξ_y
  have hsplit_y (y : M) (hy : y ∈ W₂) :=
    let _ : FiniteDimensional ℝ (TangentSpace I_M y) :=
      VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) y
    einsteinHypersurface_eigenvalue_split
      (by rwa [TauCeti.finrank_tangentSpace (I := I_M) y])
      (hA_symm y) (hP_skew y) (hξ_norm y hy) (hPξ y hy) (hP2 y hy) hc (hRic_y y hy)
      (hCod_y y hy)
  obtain ⟨hp_ge2, hdim_x₀, hm0_sq, hα0_eq, hrel_β0, lam1, lam2, hlt, hsum, hprod, h2r1, h2r2⟩ :=
    hsplit_y x₀ hx₀W₂
  let p := (Module.finrank ℝ E_M - 1) / 2
  have hp_eq : (Module.finrank ℝ (TangentSpace I_M x₀) - 1) / 2 = p := by
    rw [TauCeti.finrank_tangentSpace (I := I_M) x₀]
  rw [hp_eq] at hp_ge2 hdim_x₀ hm0_sq hα0_eq
  rw [TauCeti.finrank_tangentSpace (I := I_M) x₀] at hrel_β0 hprod
  let m_fn : M → ℝ := fun y ↦ LinearMap.trace ℝ (TangentSpace I_M y) (A y).toLinearMap
  let m₀ := m_fn x₀
  let α₀ := inner ℝ (A x₀ (ξ x₀)) (ξ x₀)
  have hsum' : lam1 + lam2 = m₀ := hsum
  have hprod' : lam1 * lam2 = β₀ := hprod
  have hα0_eq' : α₀ = (1 - (p : ℝ)) * m₀ := hα0_eq
  have hrel_β0' : 2 * β₀ - α₀ * m₀ = c / 2 := hrel_β0
  have h2r1' : 2 * lam1 - α₀ ≠ 0 := h2r1
  have h2r2' : 2 * lam2 - α₀ ≠ 0 := h2r2
  have hm₀_ne : m₀ ≠ 0 := fun hm0 ↦ by
    have h0 : ((p : ℝ) - 1) * (2 * (p : ℝ) - 1) * m₀ ^ 2 + 2 * c = 0 := hm0_sq
    rw [hm0] at h0; exact hc (by linarith)
  have hm_cont : ContinuousAt m_fn x₀ :=
    (contMDiffAt_trace_shapeOperator hφ_fc hW₂ hx₀W₂ hν_W₂).continuousAt
  have hball_nhds : m_fn ⁻¹' Metric.ball m₀ |m₀| ∈ 𝓝 x₀ :=
    hm_cont (Metric.ball_mem_nhds m₀ (abs_pos.mpr hm₀_ne))
  obtain ⟨W₃, hW₃_sub, hW₃, hx₀W₃⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem hball_nhds (hW₂.mem_nhds hx₀W₂))
  have hW₃₂ (y : M) (hy : y ∈ W₃) : y ∈ W₂ := (hW₃_sub hy).2
  have hm_const (y : M) (hy : y ∈ W₃) : m_fn y = m₀ := by
    obtain ⟨_, _, hmy_sq, _, _⟩ := hsplit_y y (hW₃₂ y hy)
    rw [TauCeti.finrank_tangentSpace (I := I_M) y] at hmy_sq
    have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge2
    have hcoeff_ne : ((p : ℝ) - 1) * (2 * (p : ℝ) - 1) ≠ 0 := by nlinarith
    have hsq : (m_fn y) ^ 2 = m₀ ^ 2 := by
      have hsub := congrArg₂ (· - ·) hmy_sq hm0_sq
      rw [sub_zero] at hsub
      have hfac : (((p : ℝ) - 1) * (2 * (p : ℝ) - 1)) * ((m_fn y) ^ 2 - m₀ ^ 2) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hcoeff_ne)
    have hball : |m_fn y - m₀| < |m₀| := by
      simpa [Metric.mem_ball, Real.dist_eq] using (hW₃_sub hy).1
    rcases mul_eq_zero.mp (by linarith : (m_fn y - m₀) * (m_fn y + m₀) = 0) with h | h
    · exact sub_eq_zero.mp h
    · exfalso
      have hneg : m_fn y = -m₀ := by linarith
      rw [hneg, show -m₀ - m₀ = (-2 : ℝ) * m₀ by ring, abs_mul, abs_neg] at hball
      norm_num at hball; linarith [abs_nonneg m₀]
  have hα_const (y : M) (hy : y ∈ W₃) : inner ℝ (A y (ξ y)) (ξ y) = α₀ := by
    obtain ⟨_, _, _, hαy, _⟩ := hsplit_y y (hW₃₂ y hy)
    rw [TauCeti.finrank_tangentSpace (I := I_M) y] at hαy
    change inner ℝ (A y (ξ y)) (ξ y) = (1 - (p : ℝ)) * m_fn y at hαy
    rw [hαy, hm_const y hy, ← hα0_eq']
  have h1_α : α₀ ^ 2 - m₀ * α₀ + β₀ + 3 * c / 4 = 0 :=
    einsteinHypersurface_reeb_quadratic (hξ_norm x₀ hx₀W₂) (hAξ_y x₀ hx₀W₂)
      (by simpa [m₀] using hquad_y x₀ hx₀W₂)
  have hquad_0 (y : M) (hy : y ∈ W₃) :
      ∀ X : TangentSpace I_M y, A y (A y X) - m₀ • A y X + β₀ • X +
        (3 * c / 4 * inner ℝ X (ξ y)) • ξ y = 0 := by
    rw [← hm_const y hy]; exact hquad_y y (hW₃₂ y hy)
  have hAξ_0 (y : M) (hy : y ∈ W₃) : A y (ξ y) = α₀ • ξ y := by
    rw [← hα_const y hy]; exact hAξ_y y (hW₃₂ y hy)
  have hCod_0 (y : M) (hy : y ∈ W₃) : ∀ u : TangentSpace I_M y, inner ℝ u (ξ y) = 0 →
      (2 : ℕ) • A y (P y (A y u)) - α₀ • (A y (P y u) + P y (A y u)) = (c / 2) • P y u := by
    rw [← hα_const y hy]; exact hCod_y y (hW₃₂ y hy)
  let T : Π y : M, TangentSpace I_M y →L[ℝ] TangentSpace I_M y :=
    fun y ↦ shiftedReflection (A y) (ξ y) lam1 lam2 α₀
  have hT_sm : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_M →L[ℝ] E_M)) ∞
      (fun y ↦ TotalSpace.mk' (E_M →L[ℝ] E_M)
        (E := fun z : M ↦ TangentSpace I_M z →L[ℝ] TangentSpace I_M z) y (T y)) W₃ :=
    contMDiffOn_shiftedReflection hφ_fc hW₃ (hν_W₂.mono hW₃₂) (fun y hy ↦ hν_mem₂ y (hW₃₂ y hy))
      lam1 lam2 α₀
  have hT_spec (y : M) (hy : y ∈ W₃) :=
    einsteinHypersurface_shiftedReflection_spectral hc (hA_symm y) (hξ_norm y (hW₃₂ y hy))
      (hAξ_0 y hy) h1_α (hquad_0 y hy) hsum' hprod' hlt
  have hA_eq (y : M) : (A y).toLinearMap = immersionShapeOperator I_M I_N fc y (ν y) :=
    LinearMap.coe_toContinuousLinearMap _
  have hfin_x₀ : Module.finrank ℝ (Module.End.pointSpectralSubspace (T x₀).toLinearMap
      (Set.Iio 0)) = p := by
    let _ : FiniteDimensional ℝ (TangentSpace I_M x₀) :=
      VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x₀
    rw [(hT_spec x₀ hx₀W₃).2]
    exact einsteinHypersurface_eigenspace_finrank_eq (A := A x₀) (P := P x₀) (ξ := ξ x₀)
      (m := m₀) (β := β₀) (α := α₀) hc (hA_symm x₀) (hξ_norm x₀ hx₀W₂)
      (hAξ_0 x₀ hx₀W₃) (hP2 x₀ hx₀W₂) h1_α (hquad_0 x₀ hx₀W₃) hdim_x₀ hsum' hprod' hlt
      hrel_β0' h2r1' h2r2' (hCod_0 x₀ hx₀W₃)
  obtain ⟨W₄, hW₄₃, hW₄, hx₀W₄, X, hX_frame, hX_sm⟩ :=
    TauCeti.exists_isSubbundleFrameOn_pointSpectralSubspace_Iio_zero hW₃ hT_sm
      (fun y _ ↦ isSymmetric_shiftedReflection (hA_symm y) (ξ y) lam1 lam2 α₀)
      (fun y hy ↦ (hT_spec y hy).1) hx₀W₃ hfin_x₀
  have hW₄₂ (y : M) (hy : y ∈ W₄) : y ∈ W₂ := hW₃₂ y (hW₄₃ hy)
  have hν_W₄ := hν_W₂.mono hW₄₂
  let Y : Fin p → Π y : M, TangentSpace I_M y := fun i y ↦ P y (X i y)
  have hP_sm := contMDiff_tangentialKahlerOp J_N fc.contMDiff
  have hY_sm (i : Fin p) : CMDiff[W₄] ∞ (T% (Y i)) :=
    (hP_sm.contMDiffOn.mono (Set.subset_univ _)).clm_bundle_apply (hX_sm i)
  have hE1_mem (i : Fin p) (y : M) (hy : y ∈ W₄) :
      X i y ∈ Module.End.eigenspace (immersionShapeOperator I_M I_N fc y (ν y)) lam1 := by
    rw [← hA_eq y, ← (hT_spec y (hW₄₃ hy)).2]; exact hX_frame.apply_mem i hy
  have hEX (i : Fin p) (y : M) (hy : y ∈ W₄) :
      immersionShapeOperator I_M I_N fc y (ν y) (X i y) = lam1 • X i y :=
    Module.End.mem_eigenspace_iff.mp (hE1_mem i y hy)
  have hEY (i : Fin p) (y : M) (hy : y ∈ W₄) :
      immersionShapeOperator I_M I_N fc y (ν y) (Y i y) = lam2 • Y i y := by
    have h := hE1_mem i y hy
    rw [← hA_eq y] at h
    have hres := einsteinHypersurface_P_maps_eigenspace hc (hA_symm y)
      (hAξ_0 y (hW₄₃ hy)) h1_α hsum' hprod' hrel_β0' h2r1' (hCod_0 y (hW₄₃ hy)) h
    rw [hA_eq y] at hres
    exact Module.End.mem_eigenspace_iff.mp hres
  have hX_span (y : M) (hy : y ∈ W₄) :
      Module.End.eigenspace (immersionShapeOperator I_M I_N fc y (ν y)) lam1 ≤
        Submodule.span ℝ (Set.range (fun i : Fin p ↦ X i y)) := by
    rw [← hA_eq y, ← (hT_spec y (hW₄₃ hy)).2, hX_frame.span_eq hy]
  have hY_span (y : M) (hy : y ∈ W₄) :
      Module.End.eigenspace (immersionShapeOperator I_M I_N fc y (ν y)) lam2 ≤
        Submodule.span ℝ (Set.range (fun i : Fin p ↦ Y i y)) := by
    intro w hw
    rw [← hA_eq y] at hw
    have hPw : P y w ∈ Module.End.eigenspace (immersionShapeOperator I_M I_N fc y (ν y)) lam1 := by
      have h := einsteinHypersurface_P_maps_eigenspace (m := m₀) (β := β₀) (α := α₀) hc
        (hA_symm y) (hAξ_0 y (hW₄₃ hy)) h1_α (by rw [add_comm, hsum'])
        (by rw [mul_comm, hprod']) hrel_β0' h2r2' (hCod_0 y (hW₄₃ hy)) hw
      rwa [hA_eq y] at h
    have hPw_span := hX_span y hy hPw
    rw [Submodule.mem_span_range_iff_exists_fun] at hPw_span
    obtain ⟨c_w, hcw⟩ := hPw_span
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun i ↦ -c_w i, ?_⟩
    have hP_app := congrArg (P y) hcw
    have hr2 : lam2 ^ 2 - m₀ * lam2 + β₀ = 0 := by rw [← hsum', ← hprod']; ring
    have hwξ := einsteinHypersurface_eigenspace_orth_reeb hc (hA_symm y) (hAξ_0 y (hW₄₃ hy)) h1_α
      hr2 hw
    rw [map_sum, hP2 y (hW₄₂ y hy) w, hwξ, zero_smul, add_zero] at hP_app
    simp_rw [map_smul] at hP_app
    calc ∑ i : Fin p, (-c_w i) • Y i y
        = -(∑ i : Fin p, c_w i • P y (X i y)) := by
          simp only [Y, neg_smul, Finset.sum_neg_distrib]
      _ = w := (neg_eq_iff_eq_neg.mp hP_app.symm).symm
  have hdim_E1 : Module.finrank ℝ
      (Module.End.eigenspace (immersionShapeOperator I_M I_N fc x₀ (ν x₀)) lam1) = p := by
    rw [← hA_eq x₀, ← (hT_spec x₀ hx₀W₃).2]; exact hfin_x₀
  exact codazzi_gauss_contradiction hcodim hc hN hφ_fc hW₄ hx₀W₄ hW₄₃ hW₄₂ hν_W₄ hν_mem₂ hν_norm₂
    hp_ge2 hm0_sq hα0_eq' hrel_β0' hlt hsum' hprod' h2r1' h2r2' h1_α hP2 hquad_0 hAξ_0 hCod_0
    hX_sm hY_sm hEX hEY hX_span hY_span hdim_E1

/-- **Global nonexistence of Einstein real hypersurfaces in nonflat complex space forms**
(Cecil–Ryan, Theorem 8.69): no nonempty `C^∞` codimension-one isometric immersion
`φ : Mⁿ → Nⁿ⁺¹` (`n ≥ 3`) into a complex space form `(N, J_N, c)` with `c ≠ 0` can be Einstein. -/
theorem not_isEinstein_of_isComplexSpaceForm_hypersurface [Nonempty M]
    {J_N : SmoothAlmostComplexStructure I_N N} {c : ℝ}
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    (hdim : 3 ≤ Module.finrank ℝ E_M) (hc : c ≠ 0) (hN : IsComplexSpaceForm J_N c)
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N ∞ φ)
    (hEin : (leviCivitaConnection I_M M).IsEinstein) : False :=
  not_forall_mem_isEinsteinAt_of_isComplexSpaceForm_hypersurface hcodim hdim hc hN hφ
    isOpen_univ Set.univ_nonempty fun x _ ↦ hEin.isEinsteinAt x

end MainTheorems

end PaperLib.KahlerSubmanifold
