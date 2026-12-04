/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.DiracBochner
public import PaperLib.Geometry.IndexTheory.McKeanSinger
public import TauCeti.Geometry.Manifold.VectorBundle.Section.VanishingIdeal
public import TauCeti.RingTheory.Derivation.PrincipalSymbol

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Bundle Principal Symbols, Elliptic Differential Operators, and Chiral Spin Dirac Pairs

Constructs the bundle principal symbol of a Grothendieck differential operator on smooth vector
bundles, defines elliptic differential operators and untwisted chiral Spin Dirac pairs on closed
oriented `4(k + 1)`-dimensional Riemannian manifolds, and proves (under standard Lean axioms)
ellipticity,
Lichnerowicz vanishing, Kramers parity, base-case index formulas, and sharpness counterexamples.

## Main declarations

- `bundleCommutatorSymbol`, `bundlePrincipalSymbol`, `bundlePrincipalSymbol_zero`,
  `bundlePrincipalSymbol_one_mfderiv`, `bundlePrincipalSymbol_smul`, `bundlePrincipalSymbol_comp`,
  `tangentPrincipalSymbol`, `IsEllipticDifferentialOperator`, `.comp`, `.finrank_fiber_eq`,
  `not_isEllipticDifferentialOperator_zero`.
- `HasLichnerowiczEnergyBound`, `chiralVolumeSymbol`, `HasUntwistedSpinCurvature`,
  `IsChiralSpinDiracPair`, `.isElliptic_pos`, `.isElliptic_neg`,
  `.ker_pos_eq_bot_of_pos_scalarCurvature`, `.ker_neg_eq_bot_of_pos_scalarCurvature`,
  `.two_dvd_complexIndex_of_quaternionic`.
- `circleDerivOp`, `isEllipticDifferentialOperator_circleDerivOp`, `finrank_ker_circleDerivOp`,
  `finrank_coker_circleDerivOp`, `index_circleDerivOp_eq_zero`, `finChiralShift`,
  `index_finChiralShift`, `coe_index_finChiralShift_eq_chiralZeroModeSupertrace`, `realDerivOp`,
  `isEllipticDifferentialOperator_realDerivOp`, `finrank_ker_realDerivOp`,
  `range_realDerivOp_eq_top`, `index_realDerivOp_eq_one`, `IccSmooth`, `iccDeriv`,
  `IccSmoothInit`, `iccDerivInit`, `IccSmoothDirichlet`, `iccDerivDirichlet`,
  `index_iccDeriv_eq_one`, `index_iccDerivInit_eq_zero`, `index_iccDerivDirichlet_eq_neg_one`,
  `not_isEllipticDifferentialOperator_circle_zero`, `not_finiteDimensional_ker_circle_zero`.
-/

public section
noncomputable section

open Bundle MeasureTheory Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

/-! ### 1. Bundle principal symbol and elliptic differential operators -/

section BundlePrincipalSymbol

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (V : M → Type*) [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  (W : M → Type*) [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]

section GeneralOrder

variable {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
  (x : M) (hx : I.IsInteriorPoint x)

/-- Unnormalized fibrewise **bundle commutator symbol** of `D` at an interior point `x ∈ M`. -/
def bundleCommutatorSymbol (ξ : Fin d → (TangentSpace I x →L[ℝ] ℝ)) : V x →ₗ[ℝ] W x :=
  (smoothSectionFiberEquiv I G W x).toLinearMap ∘ₗ
    ((cotangentSymbol ℝ (smoothVanishingIdeal I x) D
      (fun i ↦ (smoothCotangentEquiv hx).symm (ξ i))).restrictScalars ℝ) ∘ₗ
    (smoothSectionFiberEquiv I F V x).symm.toLinearMap
theorem bundleCommutatorSymbol_def (ξ : Fin d → (TangentSpace I x →L[ℝ] ℝ)) :
    bundleCommutatorSymbol I F V G W D x hx ξ =
      (smoothSectionFiberEquiv I G W x).toLinearMap ∘ₗ
        ((cotangentSymbol ℝ (smoothVanishingIdeal I x) D
          (fun i ↦ (smoothCotangentEquiv hx).symm (ξ i))).restrictScalars ℝ) ∘ₗ
        (smoothSectionFiberEquiv I F V x).symm.toLinearMap := by rfl

/-- Symmetry of `bundleCommutatorSymbol` under permutations of the covector arguments. -/
theorem bundleCommutatorSymbol_comp_perm (ξ : Fin d → (TangentSpace I x →L[ℝ] ℝ))
    (σ : Equiv.Perm (Fin d)) :
    bundleCommutatorSymbol I F V G W D x hx (ξ ∘ σ) =
      bundleCommutatorSymbol I F V G W D x hx ξ := by
  simp only [bundleCommutatorSymbol_def]
  rw [show (fun i ↦ (smoothCotangentEquiv hx).symm ((ξ ∘ σ) i)) =
      (fun i ↦ (smoothCotangentEquiv hx).symm (ξ i)) ∘ σ from rfl, cotangentSymbol_comp_perm]
/-- Evaluation of `bundleCommutatorSymbol` on differentials of smooth functions vanishing at `x`. -/
theorem bundleCommutatorSymbol_mvfderiv (f : Fin d → smoothVanishingIdeal I x)
    (s : Cₛ^∞⟮I; F, V⟯) :
    bundleCommutatorSymbol I F V G W D x hx (fun i ↦ mvfderiv I (f i : C^∞⟮I, M; ℝ⟯) x) (s x) =
      commutatorSymbol ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d D
        (fun i ↦ (f i : C^∞⟮I, M; ℝ⟯)) s x := by
  have hsymm : (fun i ↦ (smoothCotangentEquiv hx).symm (mvfderiv I (f i : C^∞⟮I, M; ℝ⟯) x)) =
      fun i ↦ (smoothVanishingIdeal I x).toCotangent (f i) :=
    funext fun i ↦ by rw [← smoothCotangentEquiv_toCotangent hx (f i), LinearEquiv.symm_apply_apply]
  rw [bundleCommutatorSymbol_def, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, smoothSectionFiberEquiv_symm_apply,
    hsymm, LinearMap.restrictScalars_apply, cotangentSymbol_toCotangent, smoothSectionFiberEquiv_mk]
/-- The **bundle principal symbol** `σ_D(x, ξ) : V_x →ₗ[ℝ] W_x` of `D`, normalized by `(d!)⁻¹`. -/
def bundlePrincipalSymbol (ξ : TangentSpace I x →L[ℝ] ℝ) : V x →ₗ[ℝ] W x :=
  ((d.factorial : ℝ)⁻¹) • bundleCommutatorSymbol I F V G W D x hx (fun _ ↦ ξ)
theorem bundlePrincipalSymbol_def (ξ : TangentSpace I x →L[ℝ] ℝ) :
    bundlePrincipalSymbol I F V G W D x hx ξ =
      ((d.factorial : ℝ)⁻¹) • bundleCommutatorSymbol I F V G W D x hx (fun _ ↦ ξ) := by rfl
/-- Homogeneity of degree `d` of `bundlePrincipalSymbol` in the covector variable `ξ`. -/
theorem bundlePrincipalSymbol_smul (c : ℝ) (ξ : TangentSpace I x →L[ℝ] ℝ) :
    bundlePrincipalSymbol I F V G W D x hx (c • ξ) =
      c ^ d • bundlePrincipalSymbol I F V G W D x hx ξ := by
  rw [bundlePrincipalSymbol_def, bundlePrincipalSymbol_def, smul_comm]; congr 1
  rw [bundleCommutatorSymbol_def, bundleCommutatorSymbol_def]
  let q : C^∞⟮I, M; ℝ⟯ ⧸ smoothVanishingIdeal I x :=
    algebraMap C^∞⟮I, M; ℝ⟯ _ (algebraMap ℝ C^∞⟮I, M; ℝ⟯ c)
  obtain ⟨f₀, hf₀⟩ := (smoothVanishingIdeal I x).toCotangent_surjective
    ((smoothCotangentEquiv hx).symm ξ)
  rw [show (fun _ : Fin d ↦ (smoothCotangentEquiv hx).symm (c • ξ)) =
      fun _ ↦ q • (smoothCotangentEquiv hx).symm ξ from funext fun _ ↦ by
        rw [map_smul, ← hf₀]; dsimp only [q]; rw [algebraMap_smul, algebraMap_smul],
    MultilinearMap.map_smul_univ, show (∏ _i : Fin d, RingHom.id _ q) =
      algebraMap C^∞⟮I, M; ℝ⟯ _ (algebraMap ℝ C^∞⟮I, M; ℝ⟯ (c ^ d)) by simp [q, map_pow]]
  ext v; simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.restrictScalars_apply]; rw [algebraMap_smul, algebraMap_smul, map_smul]
end GeneralOrder

/-- The bundle principal symbol of the zero operator vanishes identically. -/
@[simp] theorem bundlePrincipalSymbol_zero_op {d : ℕ} (x : M) (hx : I.IsInteriorPoint x)
    (ξ : TangentSpace I x →L[ℝ] ℝ) :
    bundlePrincipalSymbol I F V G W
        (0 : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d) x hx ξ = 0 := by
  ext v
  obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ ((smoothSectionFiberEquiv I F V x).symm v)
  obtain ⟨f₀, hf₀⟩ := (smoothVanishingIdeal I x).toCotangent_surjective
    ((smoothCotangentEquiv hx).symm ξ)
  simp [bundlePrincipalSymbol_def, bundleCommutatorSymbol_def, ← hs, cotangentSymbol_toCotangent,
    show (fun _ : Fin d ↦ (smoothCotangentEquiv hx).symm ξ) =
      fun _ ↦ (smoothVanishingIdeal I x).toCotangent f₀ from funext fun _ ↦ hf₀.symm]
/-- For an operator of order `0`, the bundle principal symbol evaluates the operator fibrewise. -/
theorem bundlePrincipalSymbol_zero
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ 0)
    (x : M) (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ) (s : Cₛ^∞⟮I; F, V⟯) :
    bundlePrincipalSymbol I F V G W D x hx ξ (s x) = D.1 s x := by
  rw [bundlePrincipalSymbol_def, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    show (fun _ : Fin 0 ↦ ξ) = fun i : Fin 0 ↦
      mvfderiv I ((i.elim0 : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯) x from funext (·.elim0),
    bundleCommutatorSymbol_mvfderiv I F V G W D x hx (fun i ↦ i.elim0) s,
    commutatorSymbol_zero_apply]
/-- For first-order `D` and `f x = 0`, `σ_D(x, df_x)(s x) = (D (f • s) - f • D s) x`. -/
theorem bundlePrincipalSymbol_one_mfderiv
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ 1)
    (x : M) (hx : I.IsInteriorPoint x) (f : C^∞⟮I, M; ℝ⟯) (hf : f x = 0) (s : Cₛ^∞⟮I; F, V⟯) :
    bundlePrincipalSymbol I F V G W D x hx (mfderiv I 𝓘(ℝ, ℝ) f x) (s x) =
      (D.1 (f • s) - f • D.1 s) x := by
  let f₀ : smoothVanishingIdeal I x := ⟨f, mem_smoothVanishingIdeal_iff.mpr hf⟩
  dsimp only [bundlePrincipalSymbol]
  rw [Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    show (fun _ : Fin 1 ↦ (mfderiv I 𝓘(ℝ, ℝ) f x : TangentSpace I x →L[ℝ] ℝ)) =
      fun _ ↦ mvfderiv I (f₀ : C^∞⟮I, M; ℝ⟯) x from funext fun _ ↦
        ContinuousLinearMap.ext fun v ↦ (mvfderiv_apply_eq_mfderiv_apply (I := I) f x v).symm,
    bundleCommutatorSymbol_mvfderiv I F V G W D x hx (fun _ ↦ f₀) s, commutatorSymbol_apply_apply]
  simp [List.ofFn_succ, smulCommutator_apply_apply, f₀]
/-- Multiplicativity of the bundle principal symbol under composition of differential operators. -/
theorem bundlePrincipalSymbol_comp {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [FiniteDimensional ℝ K] {U : M → Type*} [TopologicalSpace (TotalSpace K U)]
    [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
    [FiberBundle K U] [VectorBundle ℝ K U] [ContMDiffVectorBundle ∞ K U I] {d₁ d₂ : ℕ}
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; G, W⟯ Cₛ^∞⟮I; K, U⟯ d₁)
    (Q : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d₂)
    (x : M) (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ) :
    bundlePrincipalSymbol I F V K U
        ⟨P.1 ∘ₗ Q.1, comp_mem_differentialOperators P.2 Q.2⟩ x hx ξ =
      (bundlePrincipalSymbol I G W K U P x hx ξ).comp
        (bundlePrincipalSymbol I F V G W Q x hx ξ) := by
  have hcoeff : ((d₁ + d₂).factorial : ℝ)⁻¹ * ((d₁ + d₂).choose d₁ : ℝ) =
      (d₂.factorial : ℝ)⁻¹ * (d₁.factorial : ℝ)⁻¹ := by
    have hnat : ((d₁ + d₂).choose d₁ : ℝ) * d₁.factorial * d₂.factorial = (d₁ + d₂).factorial := by
      exact_mod_cast (by simpa [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right d₁ d₂))
    field_simp [Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)]; linarith
  ext v; simp only [bundlePrincipalSymbol_def, bundleCommutatorSymbol_def, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, map_smul, LinearMap.restrictScalars_apply]
  rw [cotangentSymbol_comp_const P Q ((smoothCotangentEquiv hx).symm ξ)]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.symm_apply_apply, map_nsmul]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, hcoeff]
private theorem bundlePrincipalSymbol_one_add
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ 1)
    (x : M) (hx : I.IsInteriorPoint x) (ξ₁ ξ₂ : TangentSpace I x →L[ℝ] ℝ) :
    bundlePrincipalSymbol I F V G W D x hx (ξ₁ + ξ₂) =
      bundlePrincipalSymbol I F V G W D x hx ξ₁ + bundlePrincipalSymbol I F V G W D x hx ξ₂ := by
  let u₁ := (smoothCotangentEquiv hx).symm ξ₁; let u₂ := (smoothCotangentEquiv hx).symm ξ₂
  have hupd (w : (smoothVanishingIdeal I x).Cotangent) :
      Function.update (fun _ : Fin 1 ↦ u₁) 0 w = fun _ ↦ w :=
    funext fun i ↦ by rw [Subsingleton.elim i 0, Function.update_self]
  ext v; simp only [bundlePrincipalSymbol_def, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    bundleCommutatorSymbol_def, LinearMap.comp_apply, LinearMap.add_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.restrictScalars_apply]
  rw [show (fun _ : Fin 1 ↦ (smoothCotangentEquiv hx).symm (ξ₁ + ξ₂)) =
      Function.update (fun _ : Fin 1 ↦ u₁) 0 (u₁ + u₂) by rw [hupd, map_add],
    MultilinearMap.map_update_add, hupd u₁, hupd u₂, LinearMap.add_apply, map_add]
/-- First-order bundle principal symbol on tangent vectors via `toDual`: `v ↦ σ_D(x, g(v, ·))`. -/
def tangentPrincipalSymbol [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ 1)
    (x : M) (hx : I.IsInteriorPoint x) : TangentSpace I x →ₗ[ℝ] (V x →ₗ[ℝ] W x) where
  toFun v := bundlePrincipalSymbol I F V G W D x hx
    (InnerProductSpace.toDual ℝ (TangentSpace I x) v)
  map_add' _ _ := by rw [map_add, bundlePrincipalSymbol_one_add]
  map_smul' c _ := by simpa [pow_one] using bundlePrincipalSymbol_smul I F V G W D x hx c _
@[simp, grind =] theorem tangentPrincipalSymbol_def
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ 1)
    (x : M) (hx : I.IsInteriorPoint x) (v : TangentSpace I x) :
    tangentPrincipalSymbol I F V G W D x hx v =
      bundlePrincipalSymbol I F V G W D x hx
        (InnerProductSpace.toDual ℝ (TangentSpace I x) v) := by rfl

variable {I F V G W}
/-- `D` is **elliptic** if `σ_D(x, ξ)` is bijective at every interior point `x` and `ξ ≠ 0`. -/
def IsEllipticDifferentialOperator {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d) : Prop :=
  ∀ (x : M) (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ),
    ξ ≠ 0 → Function.Bijective (bundlePrincipalSymbol I F V G W D x hx ξ)
theorem isEllipticDifferentialOperator_def {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d) :
    IsEllipticDifferentialOperator D =
      (∀ (x : M) (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ),
        ξ ≠ 0 → Function.Bijective (bundlePrincipalSymbol I F V G W D x hx ξ)) := by rfl
@[grind =] theorem isEllipticDifferentialOperator_iff {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d) :
    IsEllipticDifferentialOperator D ↔
      ∀ (x : M) (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ),
        ξ ≠ 0 → Function.Bijective (bundlePrincipalSymbol I F V G W D x hx ξ) := by rfl
/-- Composition of elliptic differential operators is elliptic. -/
theorem IsEllipticDifferentialOperator.comp {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [FiniteDimensional ℝ K] {U : M → Type*} [TopologicalSpace (TotalSpace K U)]
    [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
    [FiberBundle K U] [VectorBundle ℝ K U] [ContMDiffVectorBundle ∞ K U I] {d₁ d₂ : ℕ}
    {P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; G, W⟯ Cₛ^∞⟮I; K, U⟯ d₁}
    {Q : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d₂}
    (hP : IsEllipticDifferentialOperator P) (hQ : IsEllipticDifferentialOperator Q) :
    IsEllipticDifferentialOperator
      (⟨P.1 ∘ₗ Q.1, comp_mem_differentialOperators P.2 Q.2⟩ :
        differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; K, U⟯ (d₁ + d₂)) :=
  fun x hx ξ hξ ↦ by rw [bundlePrincipalSymbol_comp]; exact (hP x hx ξ hξ).comp (hQ x hx ξ hξ)
omit [T2Space M] [IsManifold I ∞ M] in
private theorem exists_nonzero_covector (hdim : 0 < Module.finrank ℝ E) (x : M) :
    ∃ ξ : TangentSpace I x →L[ℝ] ℝ, ξ ≠ 0 := by
  let b := Module.finBasis ℝ E; let i₀ : Fin (Module.finrank ℝ E) := ⟨0, hdim⟩
  exact ⟨(b.coord i₀).toContinuousLinearMap, fun h0 ↦ by
    have h1 : (b.coord i₀) (b i₀) = 0 := DFunLike.congr_fun h0 (b i₀); simp at h1⟩
/-- An elliptic operator on a positive-dimensional manifold forces equal real fibre ranks. -/
theorem IsEllipticDifferentialOperator.finrank_fiber_eq {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (hdim : 0 < Module.finrank ℝ E)
    {x : M} (hx : I.IsInteriorPoint x) : Module.finrank ℝ (V x) = Module.finrank ℝ (W x) :=
  let ⟨ξ, hξ⟩ := exists_nonzero_covector (I := I) hdim x
  (LinearEquiv.ofBijective _ (hD x hx ξ hξ)).finrank_eq
/-- On a positive-dimensional manifold, the zero operator is not elliptic if `Nontrivial (V x)`. -/
theorem not_isEllipticDifferentialOperator_zero {d : ℕ}
    (hdim : 0 < Module.finrank ℝ E) {x : M} (hx : I.IsInteriorPoint x) [Nontrivial (V x)] :
    ¬ IsEllipticDifferentialOperator
        (0 : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d) := fun h0 ↦ by
  obtain ⟨ξ, hξ⟩ := exists_nonzero_covector (I := I) hdim x
  obtain ⟨v, hv⟩ := exists_ne (0 : V x)
  exact hv ((bundlePrincipalSymbol_zero_op I F V G W x hx ξ ▸ h0 x hx ξ hξ).1 (by simp))
end BundlePrincipalSymbol

/-! ### 2. Untwisted chiral Spin Dirac operator pairs -/

section ChiralSpinDirac

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section LichnerowiczBound
variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : M → Type*} [TopologicalSpace (TotalSpace F S)]
  [∀ x, NormedAddCommGroup (S x)] [FiberBundle F S]

/-- Untwisted Lichnerowicz–Weitzenböck energy inequality `∫ (e + (1/4) R ‖s‖²) dvol ≤ 0`. -/
def HasLichnerowiczEnergyBound (s : Cₛ^∞⟮I; F, S⟯) : Prop :=
  Continuous (fun x ↦ ‖s x‖) ∧ ∃ e : M → ℝ, Continuous e ∧ (∀ x, 0 ≤ e x) ∧
    ∫ x, (e x + (1 / 4 : ℝ) * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x *
      ‖s x‖ ^ 2) ∂riemannianVolume I M ≤ 0
theorem hasLichnerowiczEnergyBound_def (s : Cₛ^∞⟮I; F, S⟯) :
    HasLichnerowiczEnergyBound s =
      (Continuous (fun x ↦ ‖s x‖) ∧ ∃ e : M → ℝ, Continuous e ∧ (∀ x, 0 ≤ e x) ∧
        ∫ x, (e x + (1 / 4 : ℝ) * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x *
          ‖s x‖ ^ 2) ∂riemannianVolume I M ≤ 0) := by rfl
/-- Under positive scalar curvature, any section with `HasLichnerowiczEnergyBound` vanishes. -/
theorem HasLichnerowiczEnergyBound.eq_zero_of_pos_scalarCurvature [∀ x, Module ℝ (S x)]
    [VectorBundle ℝ F S] {s : Cₛ^∞⟮I; F, S⟯} (hs : HasLichnerowiczEnergyBound s)
    (hpsc : ∀ x : M, 0 < (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) :
    s = 0 := by
  obtain ⟨hs_cont, e, he_cont, he_nonneg, hint⟩ := hs
  ext x; exact norm_eq_zero.1 ((weitzenbock_eq_zero_of_integral_nonpos_of_pos he_cont
    (continuous_const.mul (CovariantDerivative.leviCivitaConnection I M).continuous_scalarCurvature)
    hs_cont he_nonneg (fun y ↦ mul_pos (by norm_num) (hpsc y)) hint).2 x)
end LichnerowiczBound

variable [BoundarylessManifold I M] {k : ℕ}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [ContMDiffVectorBundle ∞ Fpos Spos I]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [ContMDiffVectorBundle ∞ Fneg Sneg I]
/-- The paired **chiral volume symbol** `∏_{a=0}^{2k+1} (σ⁻(e_{2a}) ∘ σ⁺(e_{2a+1}))` on `Spos x`. -/
def chiralVolumeSymbol
    (Dpos : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1)
    (Dneg : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1)
    (x : M) (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x)) :
    Module.End ℝ (Spos x) :=
  (List.ofFn fun a : Fin (2 * (k + 1)) ↦
    (tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg x BoundarylessManifold.isInteriorPoint
        (e ⟨2 * a.1, by omega⟩)).comp
      (tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos x BoundarylessManifold.isInteriorPoint
        (e ⟨2 * a.1 + 1, by omega⟩))).prod
theorem chiralVolumeSymbol_def
    (Dpos : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1)
    (Dneg : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1)
    (x : M) (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x)) :
    chiralVolumeSymbol Dpos Dneg x e =
      (List.ofFn fun a : Fin (2 * (k + 1)) ↦
        (tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg x BoundarylessManifold.isInteriorPoint
            (e ⟨2 * a.1, by omega⟩)).comp
          (tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos x BoundarylessManifold.isInteriorPoint
            (e ⟨2 * a.1 + 1, by omega⟩))).prod := by rfl

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [VectorBundle ℂ Fpos Spos] [VectorBundle ℂ Fneg Sneg]
/-- **Untwisted Levi-Civita spinor curvature** compatibility for `(Dpos, Dneg)`: there exist smooth
`ℂ`-linear covariant derivatives on `Spos` and `Sneg` whose curvature tensors equal the untwisted
Levi-Civita spin curvature `(1/4) ∑_{a,b} ⟪R^{LC}(u,v) e_a, e_b⟫ σ(e_a) ∘ σ(e_b)` (ruling out
non-flat twisting bundles such as line bundles with `c₁(L) ≠ 0` on flat tori). -/
def HasUntwistedSpinCurvature
    (Dpos : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1)
    (Dneg : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1) :
    Prop :=
  ∃ (covPos : CovariantDerivative I Fpos Spos) (covNeg : CovariantDerivative I Fneg Sneg),
    covPos.ContMDiffCovariantDerivative ∞ ∧ covNeg.ContMDiffCovariantDerivative ∞ ∧
    (∀ (c : ℂ) (ψ : Cₛ^∞⟮I; Fpos, Spos⟯) (x : M) (v : TangentSpace I x),
      covPos (fun y ↦ (c • ψ) y) x v = c • covPos (fun y ↦ ψ y) x v) ∧
    (∀ (c : ℂ) (φ : Cₛ^∞⟮I; Fneg, Sneg⟯) (x : M) (v : TangentSpace I x),
      covNeg (fun y ↦ (c • φ) y) x v = c • covNeg (fun y ↦ φ y) x v) ∧
    (∀ [covPos.ContMDiffCovariantDerivative ∞] (x : M)
      (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x)) (u v : TangentSpace I x),
      covPos.curvatureTensor x u v =
        (1 / 4 : ℝ) • ∑ a : Fin (4 * (k + 1)), ∑ b : Fin (4 * (k + 1)),
          ⟪(CovariantDerivative.leviCivitaConnection I M).curvatureTensor x u v (e a), e b⟫_ℝ •
            (tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg x
                BoundarylessManifold.isInteriorPoint (e a)).comp
              (tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos x
                BoundarylessManifold.isInteriorPoint (e b))) ∧
    (∀ [covNeg.ContMDiffCovariantDerivative ∞] (x : M)
      (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x)) (u v : TangentSpace I x),
      covNeg.curvatureTensor x u v =
        (1 / 4 : ℝ) • ∑ a : Fin (4 * (k + 1)), ∑ b : Fin (4 * (k + 1)),
          ⟪(CovariantDerivative.leviCivitaConnection I M).curvatureTensor x u v (e a), e b⟫_ℝ •
            (tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos x
                BoundarylessManifold.isInteriorPoint (e a)).comp
              (tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg x
                BoundarylessManifold.isInteriorPoint (e b)))
/-- Definitional unfolding of `TauCeti.HasUntwistedSpinCurvature`. -/
theorem hasUntwistedSpinCurvature_def
    (Dpos : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1)
    (Dneg : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1) :
    HasUntwistedSpinCurvature (k := k) Dpos Dneg =
      (∃ (covPos : CovariantDerivative I Fpos Spos) (covNeg : CovariantDerivative I Fneg Sneg),
        covPos.ContMDiffCovariantDerivative ∞ ∧ covNeg.ContMDiffCovariantDerivative ∞ ∧
        (∀ (c : ℂ) (ψ : Cₛ^∞⟮I; Fpos, Spos⟯) (x : M) (v : TangentSpace I x),
          covPos (fun y ↦ (c • ψ) y) x v = c • covPos (fun y ↦ ψ y) x v) ∧
        (∀ (c : ℂ) (φ : Cₛ^∞⟮I; Fneg, Sneg⟯) (x : M) (v : TangentSpace I x),
          covNeg (fun y ↦ (c • φ) y) x v = c • covNeg (fun y ↦ φ y) x v) ∧
        (∀ [covPos.ContMDiffCovariantDerivative ∞] (x : M)
          (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
          (u v : TangentSpace I x),
          covPos.curvatureTensor x u v =
            (1 / 4 : ℝ) • ∑ a : Fin (4 * (k + 1)), ∑ b : Fin (4 * (k + 1)),
              ⟪(CovariantDerivative.leviCivitaConnection I M).curvatureTensor x u v (e a),
                e b⟫_ℝ •
                (tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg x
                    BoundarylessManifold.isInteriorPoint (e a)).comp
                  (tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos x
                    BoundarylessManifold.isInteriorPoint (e b))) ∧
        (∀ [covNeg.ContMDiffCovariantDerivative ∞] (x : M)
          (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
          (u v : TangentSpace I x),
          covNeg.curvatureTensor x u v =
            (1 / 4 : ℝ) • ∑ a : Fin (4 * (k + 1)), ∑ b : Fin (4 * (k + 1)),
              ⟪(CovariantDerivative.leviCivitaConnection I M).curvatureTensor x u v (e a),
                e b⟫_ℝ •
                (tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos x
                    BoundarylessManifold.isInteriorPoint (e a)).comp
                  (tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg x
                    BoundarylessManifold.isInteriorPoint (e b)))) := by rfl
variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
/-- Untwisted **chiral Spin Dirac operator pair** `(Dpos, Dneg)` on a closed oriented
`4(k + 1)`-dimensional Riemannian manifold `(M, g, o)`. -/
def IsChiralSpinDiracPair (o : Manifold.Orientation I M (Fin (4 * (k + 1))))
    (Dpos : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1)
    (Dneg : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1) :
    Prop :=
  (∀ (c : ℂ) (ψ : Cₛ^∞⟮I; Fpos, Spos⟯), Dpos.1 (c • ψ) = c • Dpos.1 ψ) ∧
  (∀ (c : ℂ) (φ : Cₛ^∞⟮I; Fneg, Sneg⟯), Dneg.1 (c • φ) = c • Dneg.1 φ) ∧
  (∀ x : M, IsChiralDiracSymbolPair
    (tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos x BoundarylessManifold.isInteriorPoint)
    (-(tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg x BoundarylessManifold.isInteriorPoint))) ∧
  Module.finrank ℂ Fpos = 2 ^ (2 * k + 1) ∧ Module.finrank ℂ Fneg = 2 ^ (2 * k + 1) ∧
  (∀ (x : M) (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x)),
    riemannianVolumeForm o x e = 1 →
      (-1 : ℝ) ^ (k + 1) • chiralVolumeSymbol Dpos Dneg x e = LinearMap.id) ∧
  (∀ (ψ : Cₛ^∞⟮I; Fpos, Spos⟯) (φ : Cₛ^∞⟮I; Fneg, Sneg⟯),
    ∫ x, ⟪Dpos.1 ψ x, φ x⟫_ℂ ∂riemannianVolume I M =
      ∫ x, ⟪ψ x, Dneg.1 φ x⟫_ℂ ∂riemannianVolume I M) ∧
  (∀ ψ ∈ LinearMap.ker Dpos.1, HasLichnerowiczEnergyBound ψ) ∧
  (∀ φ ∈ LinearMap.ker Dneg.1, HasLichnerowiczEnergyBound φ) ∧
  HasUntwistedSpinCurvature (k := k) Dpos Dneg
theorem isChiralSpinDiracPair_def (o : Manifold.Orientation I M (Fin (4 * (k + 1))))
    (Dpos : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1)
    (Dneg : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1) :
    IsChiralSpinDiracPair o Dpos Dneg =
      ((∀ (c : ℂ) (ψ : Cₛ^∞⟮I; Fpos, Spos⟯), Dpos.1 (c • ψ) = c • Dpos.1 ψ) ∧
      (∀ (c : ℂ) (φ : Cₛ^∞⟮I; Fneg, Sneg⟯), Dneg.1 (c • φ) = c • Dneg.1 φ) ∧
      (∀ x : M, IsChiralDiracSymbolPair
        (tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos x BoundarylessManifold.isInteriorPoint)
        (-(tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg x
          BoundarylessManifold.isInteriorPoint))) ∧
      Module.finrank ℂ Fpos = 2 ^ (2 * k + 1) ∧ Module.finrank ℂ Fneg = 2 ^ (2 * k + 1) ∧
      (∀ (x : M) (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x)),
        riemannianVolumeForm o x e = 1 →
          (-1 : ℝ) ^ (k + 1) • chiralVolumeSymbol Dpos Dneg x e = LinearMap.id) ∧
      (∀ (ψ : Cₛ^∞⟮I; Fpos, Spos⟯) (φ : Cₛ^∞⟮I; Fneg, Sneg⟯),
        ∫ x, ⟪Dpos.1 ψ x, φ x⟫_ℂ ∂riemannianVolume I M =
          ∫ x, ⟪ψ x, Dneg.1 φ x⟫_ℂ ∂riemannianVolume I M) ∧
      (∀ ψ ∈ LinearMap.ker Dpos.1, HasLichnerowiczEnergyBound ψ) ∧
      (∀ φ ∈ LinearMap.ker Dneg.1, HasLichnerowiczEnergyBound φ) ∧
      HasUntwistedSpinCurvature (k := k) Dpos Dneg) := by rfl

namespace IsChiralSpinDiracPair
variable {o : Manifold.Orientation I M (Fin (4 * (k + 1)))}
  {Dpos : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
  {Dneg : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1}
/-- The positive chiral Dirac operator packaged as a `ℂ`-linear map on smooth sections. -/
def toComplexLinearMapPos (h : IsChiralSpinDiracPair o Dpos Dneg) :
    Cₛ^∞⟮I; Fpos, Spos⟯ →ₗ[ℂ] Cₛ^∞⟮I; Fneg, Sneg⟯ :=
  { toFun := Dpos.1, map_add' := map_add Dpos.1, map_smul' := h.1 }
@[simp, grind =] theorem toComplexLinearMapPos_def (h : IsChiralSpinDiracPair o Dpos Dneg)
    (ψ : Cₛ^∞⟮I; Fpos, Spos⟯) : h.toComplexLinearMapPos ψ = Dpos.1 ψ := by rfl
/-- The negative chiral Dirac operator packaged as a `ℂ`-linear map on smooth sections. -/
def toComplexLinearMapNeg (h : IsChiralSpinDiracPair o Dpos Dneg) :
    Cₛ^∞⟮I; Fneg, Sneg⟯ →ₗ[ℂ] Cₛ^∞⟮I; Fpos, Spos⟯ :=
  { toFun := Dneg.1, map_add' := map_add Dneg.1, map_smul' := h.2.1 }
@[simp, grind =] theorem toComplexLinearMapNeg_def (h : IsChiralSpinDiracPair o Dpos Dneg)
    (φ : Cₛ^∞⟮I; Fneg, Sneg⟯) : h.toComplexLinearMapNeg φ = Dneg.1 φ := by rfl
/-- The positive chiral Spin Dirac operator `Dpos` is elliptic. -/
theorem isElliptic_pos (h : IsChiralSpinDiracPair o Dpos Dneg) :
    IsEllipticDifferentialOperator Dpos := fun x _ ξ hξ ↦ by
  let v := (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm ξ
  have hv_eq : InnerProductSpace.toDual ℝ (TangentSpace I x) v = ξ :=
    (InnerProductSpace.toDual ℝ (TangentSpace I x)).apply_symm_apply ξ
  convert ((h.2.2.1 x).symbolEquiv (v := v) fun hv0 ↦ hξ (by rw [← hv_eq, hv0, map_zero])).bijective
  ext _; rw [IsChiralDiracSymbolPair.symbolEquiv_apply, tangentPrincipalSymbol_def, hv_eq]
/-- The negative chiral Spin Dirac operator `Dneg` is elliptic. -/
theorem isElliptic_neg (h : IsChiralSpinDiracPair o Dpos Dneg) :
    IsEllipticDifferentialOperator Dneg := fun x _ ξ hξ ↦ by
  let v := (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm ξ
  have hv_eq : InnerProductSpace.toDual ℝ (TangentSpace I x) v = ξ :=
    (InnerProductSpace.toDual ℝ (TangentSpace I x)).apply_symm_apply ξ
  convert neg_involutive.bijective.comp ((h.2.2.1 x).symm.symbolEquiv (v := v) fun hv0 ↦
    hξ (by rw [← hv_eq, hv0, map_zero])).bijective
  ext _; simp [IsChiralDiracSymbolPair.symbolEquiv_apply, tangentPrincipalSymbol_def, hv_eq]
/-- **Lichnerowicz vanishing for `Dpos`**: positive scalar curvature forces `ker Dpos = ⊥`. -/
theorem ker_pos_eq_bot_of_pos_scalarCurvature (h : IsChiralSpinDiracPair o Dpos Dneg)
    (hpsc : ∀ x : M, 0 < (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) :
    LinearMap.ker Dpos.1 = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun ψ hψ ↦
    (h.2.2.2.2.2.2.2.1 ψ hψ).eq_zero_of_pos_scalarCurvature hpsc
/-- **Lichnerowicz vanishing for `Dneg`**: positive scalar curvature forces `ker Dneg = ⊥`. -/
theorem ker_neg_eq_bot_of_pos_scalarCurvature (h : IsChiralSpinDiracPair o Dpos Dneg)
    (hpsc : ∀ x : M, 0 < (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) :
    LinearMap.ker Dneg.1 = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun φ hφ ↦
    (h.2.2.2.2.2.2.2.2.1 φ hφ).eq_zero_of_pos_scalarCurvature hpsc
/-- **Quaternionic Kramers parity**: intertwining quaternionic maps force an even complex index. -/
theorem two_dvd_complexIndex_of_quaternionic (h : IsChiralSpinDiracPair o Dpos Dneg)
    [FiniteDimensional ℂ (LinearMap.ker h.toComplexLinearMapPos)]
    [FiniteDimensional ℂ (LinearMap.ker h.toComplexLinearMapNeg)]
    {Jpos : Cₛ^∞⟮I; Fpos, Spos⟯ →ₛₗ[starRingEnd ℂ] Cₛ^∞⟮I; Fpos, Spos⟯}
    {Jneg : Cₛ^∞⟮I; Fneg, Sneg⟯ →ₛₗ[starRingEnd ℂ] Cₛ^∞⟮I; Fneg, Sneg⟯}
    (hJpos : PaperLib.LinearMap.IsQuaternionicMap Jpos)
    (hJneg : PaperLib.LinearMap.IsQuaternionicMap Jneg)
    (hpos : ∀ ψ, Dpos.1 (Jpos ψ) = Jneg (Dpos.1 ψ))
    (hneg : ∀ φ, Dneg.1 (Jneg φ) = Jpos (Dneg.1 φ)) :
    2 ∣ ((Module.finrank ℂ (LinearMap.ker h.toComplexLinearMapPos) : ℤ) -
      (Module.finrank ℂ (LinearMap.ker h.toComplexLinearMapNeg) : ℤ)) :=
  two_dvd_chiralIndex_of_isQuaternionicMap hJpos hJneg hpos hneg
end IsChiralSpinDiracPair
end ChiralSpinDirac

/-! ### 3. Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples
-/

private theorem hasDerivAt_integral_of_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, g u) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable 0 t)
    (hg.continuous.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 t)) hg.continuous.continuousAt
private theorem contDiff_infty_integral {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, g t) :=
  contDiff_infty.2 fun n ↦ by
    cases n with
    | zero =>
      simpa only [Nat.cast_zero] using contDiff_zero.2
        (continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_integral_of_contDiff hg t).continuousAt)
    | succ n =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun t ↦ (hasDerivAt_integral_of_contDiff hg t).differentiableAt,
        fun h ↦ absurd h (by simp), ?_⟩
      rw [show deriv (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, g t) = g from
        funext fun t ↦ (hasDerivAt_integral_of_contDiff hg t).deriv]; exact hg.of_le (by simp)

section TrivialLineHelpers
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
private theorem contMDiff_trivialSection_iff {s : M → ℝ} :
    ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞ (fun x ↦ TotalSpace.mk' ℝ x (s x : Bundle.Trivial M ℝ x)) ↔
      ContMDiff I 𝓘(ℝ, ℝ) ∞ s :=
  forall_congr' fun x ↦ contMDiffAt_section_iff (F := ℝ) (E := Bundle.Trivial M ℝ) x
private def constTriv (c : ℝ) : Cₛ^∞⟮I; ℝ, Bundle.Trivial M ℝ⟯ :=
  ⟨fun _ ↦ c, contMDiff_trivialSection_iff.2 (contMDiff_const (c := c))⟩
private theorem mem_differentialOperators_one_of_leibniz
    (L : Cₛ^∞⟮I; ℝ, Bundle.Trivial M ℝ⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, Bundle.Trivial M ℝ⟯)
    (c : C^∞⟮I, M; ℝ⟯ → M → ℝ)
    (hL : ∀ f u x, (L (f • u) x : ℝ) - f x * (L u x : ℝ) = c f x * (u x : ℝ)) :
    L ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; ℝ, Bundle.Trivial M ℝ⟯
      Cₛ^∞⟮I; ℝ, Bundle.Trivial M ℝ⟯ 1 :=
  (mem_differentialOperators_succ_iff ..).2 fun f ↦ (mem_differentialOperators_zero_iff ..).2
    fun g s ↦ by
      ext x; have hc (u : Cₛ^∞⟮I; ℝ, Bundle.Trivial M ℝ⟯) :
          (smulCommutator ℝ f L u x : ℝ) = c f x * (u x : ℝ) := by
        rw [smulCommutator_apply_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
          ContMDiffSection.smul_apply]; exact hL f u x
      rw [hc (g • s), ContMDiffSection.smul_apply, ContMDiffSection.smul_apply, hc s]
      change c f x * (g x * (s x : ℝ)) = g x * (c f x * (s x : ℝ)); ring
private theorem isElliptic_one_of_leibniz [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; ℝ, Bundle.Trivial M ℝ⟯
      Cₛ^∞⟮I; ℝ, Bundle.Trivial M ℝ⟯ 1) (c : C^∞⟮I, M; ℝ⟯ → M → ℝ)
    (hD : ∀ f u x, (D.1 (f • u) x : ℝ) - f x * (D.1 u x : ℝ) = c f x * (u x : ℝ))
    (hc : ∀ x (f : C^∞⟮I, M; ℝ⟯), c f x = 0 → mvfderiv I (f : M → ℝ) x = 0) :
    IsEllipticDifferentialOperator D := fun x hx ξ hξ ↦ by
  obtain ⟨f₀, hf₀⟩ := (smoothVanishingIdeal I x).toCotangent_surjective
    ((smoothCotangentEquiv hx).symm ξ)
  have h1 := smoothCotangentEquiv_toCotangent hx f₀; rw [hf₀, LinearEquiv.apply_symm_apply] at h1
  have hmf : (mfderiv I 𝓘(ℝ, ℝ) f₀.1 x : TangentSpace I x →L[ℝ] ℝ) = ξ := ContinuousLinearMap.ext
    fun v ↦ (mvfderiv_apply_eq_mfderiv_apply (I := I) f₀.1 x v).symm.trans
      (DFunLike.congr_fun h1.symm v)
  have hc_ne : c f₀.1 x ≠ 0 := fun hc0 ↦ hξ (h1.trans (hc x f₀.1 hc0))
  have hsym (v : ℝ) : bundlePrincipalSymbol I ℝ (Bundle.Trivial M ℝ) ℝ (Bundle.Trivial M ℝ)
      D x hx ξ v = c f₀.1 x * v := by
    have hs := hmf ▸ bundlePrincipalSymbol_one_mfderiv I ℝ (Bundle.Trivial M ℝ) ℝ
      (Bundle.Trivial M ℝ) D x hx f₀.1 (mem_smoothVanishingIdeal_iff.1 f₀.2) (constTriv v)
    rw [show v = (constTriv (I := I) v) x from rfl, hs, ContMDiffSection.coe_sub, Pi.sub_apply,
      ContMDiffSection.smul_apply]; exact hD f₀.1 (constTriv v) x
  exact ⟨fun _ _ h ↦ mul_left_cancel₀ hc_ne (by rwa [← hsym _, ← hsym _]),
    fun w ↦ ⟨(c f₀.1 x)⁻¹ * w, by rw [hsym, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]⟩⟩
end TrivialLineHelpers

section LinearIndexHelpers
variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
private theorem finrank_ker_eq_one_of_const (L : M →ₗ[ℝ] N) (ev : M →ₗ[ℝ] ℝ) (const : ℝ → M)
    (hker : ∀ c, L (const c) = 0) (hev : ∀ c, ev (const c) = c)
    (hconst : ∀ x, L x = 0 → const (ev x) = x) : Module.finrank ℝ (LinearMap.ker L) = 1 :=
  (LinearEquiv.finrank_eq
    { toFun := fun x : LinearMap.ker L ↦ ev x.1, invFun := fun c ↦ ⟨const c, hker c⟩
      map_add' := fun x y ↦ map_add ev x.1 y.1, map_smul' := fun c x ↦ map_smul ev c x.1
      left_inv := fun x ↦ Subtype.ext (hconst x.1 (LinearMap.mem_ker.1 x.2))
      right_inv := hev }).trans (Module.finrank_self ℝ)
private theorem index_eq_finrank_ker_of_range_top (f : M →ₗ[ℝ] N) (hr : LinearMap.range f = ⊤) :
    LinearMap.index f = (Module.finrank ℝ (LinearMap.ker f) : ℤ) := by
  have _ : Subsingleton (N ⧸ (⊤ : Submodule ℝ N)) := Submodule.Quotient.subsingleton_iff.2 rfl
  rw [LinearMap.index_eq_finrank_sub, hr,
    Module.finrank_zero_of_subsingleton (R := ℝ) (M := N ⧸ (⊤ : Submodule ℝ N)),
    Nat.cast_zero, sub_zero]
end LinearIndexHelpers

section CircleDerivWitness
attribute [local instance] finrank_real_complex_fact'
private theorem contMDiff_of_comp_circleExp {g : Circle → ℝ}
    (hg : ContDiff ℝ ∞ (g ∘ Circle.exp)) : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ g := fun z₀ ↦ by
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective z₀
  let rot : Circle → Circle := fun z ↦ (Circle.exp θ₀)⁻¹ * z
  have harg : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun z : Circle ↦ Complex.arg (z : ℂ))
      (rot (Circle.exp θ₀)) := (show rot (Circle.exp θ₀) = 1 from inv_mul_cancel _).symm ▸
    contMDiffAt_circle_arg (by simp [Real.pi_pos])
  have hφ := (contMDiffAt_const (c := θ₀)).add
    (harg.comp (Circle.exp θ₀) (contMDiff_mul_left (a := (Circle.exp θ₀)⁻¹)).contMDiffAt)
  exact ((hg.contMDiff.contMDiffAt).comp (Circle.exp θ₀) hφ).congr_of_eventuallyEq <|
    Filter.Eventually.of_forall fun z ↦ by
      simp only [Function.comp_apply, Pi.add_apply, Circle.exp_add, Circle.exp_arg, rot,
        mul_inv_cancel_left]
private def circleDerivFun (s : Circle → ℝ) (z : Circle) : ℝ :=
  deriv (fun t : ℝ ↦ s (Circle.exp t * z)) 0
private theorem circleDerivFun_def (s : Circle → ℝ) (z : Circle) :
    circleDerivFun s z = deriv (fun t : ℝ ↦ s (Circle.exp t * z)) 0 := rfl
private theorem circleDerivFun_exp (s : Circle → ℝ) (θ : ℝ) :
    circleDerivFun s (Circle.exp θ) = deriv (s ∘ Circle.exp) θ := by
  rw [circleDerivFun_def,
    show (fun t : ℝ ↦ s (Circle.exp t * Circle.exp θ)) = fun t ↦ (s ∘ Circle.exp) (t + θ) from
      funext fun t ↦ by rw [← Circle.exp_add, Function.comp_apply],
    deriv_comp_add_const, zero_add]
private theorem contDiff_comp_circleExp (s : Cₛ^∞⟮𝓡 1; ℝ, Bundle.Trivial Circle ℝ⟯) :
    ContDiff ℝ ∞ ((fun z : Circle ↦ (s z : ℝ)) ∘ Circle.exp) :=
  contMDiff_iff_contDiff.1
    ((contMDiff_trivialSection_iff.1 s.contMDiff).comp (contMDiff_circleExp (m := ∞)))
private def circleDerivLinear :
    Cₛ^∞⟮𝓡 1; ℝ, Bundle.Trivial Circle ℝ⟯ →ₗ[ℝ] Cₛ^∞⟮𝓡 1; ℝ, Bundle.Trivial Circle ℝ⟯ where
  toFun s := ⟨circleDerivFun (fun z ↦ (s z : ℝ)), contMDiff_trivialSection_iff.2 <|
    contMDiff_of_comp_circleExp <| by
      rw [show circleDerivFun (fun z ↦ (s z : ℝ)) ∘ Circle.exp =
        deriv ((fun z : Circle ↦ (s z : ℝ)) ∘ Circle.exp) from funext (circleDerivFun_exp _)]
      exact (contDiff_comp_circleExp s).deriv' (n := ∞)⟩
  map_add' s₁ s₂ := by
    ext z; obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    change circleDerivFun (fun w ↦ (s₁ w : ℝ) + (s₂ w : ℝ)) (Circle.exp θ) =
      circleDerivFun (fun w ↦ (s₁ w : ℝ)) _ + circleDerivFun (fun w ↦ (s₂ w : ℝ)) _
    simp only [circleDerivFun_exp]; exact deriv_add
      ((contDiff_comp_circleExp s₁).differentiable (by simp) θ)
      ((contDiff_comp_circleExp s₂).differentiable (by simp) θ)
  map_smul' c s := by
    ext z; obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    change circleDerivFun (fun w ↦ c * (s w : ℝ)) (Circle.exp θ) =
      c * circleDerivFun (fun w ↦ (s w : ℝ)) _
    simp only [circleDerivFun_exp]
    exact deriv_const_mul c ((contDiff_comp_circleExp s).differentiable (by simp) θ)
private theorem circleDerivLinear_leibniz (f : C^∞⟮𝓡 1, Circle; ℝ⟯)
    (u : Cₛ^∞⟮𝓡 1; ℝ, Bundle.Trivial Circle ℝ⟯) (z : Circle) :
    (circleDerivLinear (f • u) z : ℝ) - f z * (circleDerivLinear u z : ℝ) =
      circleDerivFun f z * (u z : ℝ) := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  have hf := (contMDiff_iff_contDiff.1
    (f.contMDiff.comp (contMDiff_circleExp (m := ∞)))).differentiable (by simp) θ
  change circleDerivFun (fun w ↦ ((f • u) w : ℝ)) (Circle.exp θ) -
    f (Circle.exp θ) * circleDerivFun (fun w ↦ (u w : ℝ)) (Circle.exp θ) = _
  rw [circleDerivFun_exp, circleDerivFun_exp, circleDerivFun_exp,
    show (fun w ↦ ((f • u) w : ℝ)) ∘ Circle.exp = fun t ↦ ((f : Circle → ℝ) ∘ Circle.exp) t *
      ((fun w : Circle ↦ (u w : ℝ)) ∘ Circle.exp) t from
      funext fun t ↦ by simp [ContMDiffSection.smul_apply],
    deriv_fun_mul hf ((contDiff_comp_circleExp u).differentiable (by simp) θ)]
  simp only [Function.comp_apply]; ring
/-- Angular derivative `d/dθ` on smooth sections of the trivial real line bundle over `Circle`. -/
def circleDerivOp :
    differentialOperators ℝ C^∞⟮𝓡 1, Circle; ℝ⟯
      Cₛ^∞⟮𝓡 1; ℝ, Bundle.Trivial Circle ℝ⟯ Cₛ^∞⟮𝓡 1; ℝ, Bundle.Trivial Circle ℝ⟯ 1 :=
  ⟨circleDerivLinear, mem_differentialOperators_one_of_leibniz circleDerivLinear
    (fun f ↦ circleDerivFun f) circleDerivLinear_leibniz⟩
theorem circleDerivOp_def (s : Cₛ^∞⟮𝓡 1; ℝ, Bundle.Trivial Circle ℝ⟯) (z : Circle) :
    circleDerivOp.1 s z = deriv (fun t : ℝ ↦ (s (Circle.exp t * z) : ℝ)) 0 := by rfl
@[simp] theorem circleDerivOp_apply_exp (s : Cₛ^∞⟮𝓡 1; ℝ, Bundle.Trivial Circle ℝ⟯) (θ : ℝ) :
    circleDerivOp.1 s (Circle.exp θ) = deriv ((fun z : Circle ↦ (s z : ℝ)) ∘ Circle.exp) θ :=
  circleDerivFun_exp (fun z ↦ (s z : ℝ)) θ
/-- The angular derivative `d/dθ` on `Circle` is elliptic. -/
theorem isEllipticDifferentialOperator_circleDerivOp :
    IsEllipticDifferentialOperator circleDerivOp :=
  isElliptic_one_of_leibniz circleDerivOp (fun f ↦ circleDerivFun f) circleDerivLinear_leibniz
    fun z f hc0 ↦ by
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z; rw [circleDerivFun_exp] at hc0
      have h0 : deriv ((f : Circle → ℝ) ∘ Circle.exp) θ =
          deriv ((fun _ : Circle ↦ (0 : ℝ)) ∘ Circle.exp) θ := by
        simpa [Function.comp_def, deriv_const] using hc0
      ext v; rw [mvfderiv_apply_eq_mfderiv_apply (I := 𝓡 1), mfderiv_eq_of_deriv_comp_circleExp_eq
        (f.contMDiff.mdifferentiable (by simp) _) (mdifferentiableAt_const (c := (0 : ℝ))) h0,
        mfderiv_const]; rfl
/-- The kernel of `circleDerivOp` is 1-dimensional (the constant functions on `Circle`). -/
theorem finrank_ker_circleDerivOp : Module.finrank ℝ (LinearMap.ker circleDerivOp.1) = 1 :=
  finrank_ker_eq_one_of_const circleDerivOp.1
    { toFun := fun s ↦ s 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } constTriv
    (fun c ↦ by ext z; obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
                rw [circleDerivOp_apply_exp]; exact deriv_const θ c) (fun _ ↦ rfl) fun s hs ↦ by
      ext z; obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      have h := is_const_of_deriv_eq_zero ((contDiff_comp_circleExp s).differentiable (by simp))
        (fun t ↦ by rw [← circleDerivOp_apply_exp s t, hs]; rfl) θ 0
      rw [Function.comp_apply, Function.comp_apply, Circle.exp_zero] at h; exact h.symm
/-- The cokernel of `circleDerivOp` is 1-dimensional (classified by the period integral). -/
theorem finrank_coker_circleDerivOp :
    Module.finrank ℝ (Cₛ^∞⟮𝓡 1; ℝ, Bundle.Trivial Circle ℝ⟯ ⧸ LinearMap.range circleDerivOp.1) =
      1 := by
  let period : Cₛ^∞⟮𝓡 1; ℝ, Bundle.Trivial Circle ℝ⟯ →ₗ[ℝ] ℝ :=
    { toFun := fun s ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), (s (Circle.exp θ) : ℝ)
      map_add' := fun s₁ s₂ ↦ intervalIntegral.integral_add
        ((contDiff_comp_circleExp s₁).continuous.intervalIntegrable 0 _)
        ((contDiff_comp_circleExp s₂).continuous.intervalIntegrable 0 _)
      map_smul' := fun _ _ ↦ by simp [intervalIntegral.integral_const_mul] }
  have hsurj : Function.Surjective period := fun r ↦ ⟨constTriv (r / (2 * Real.pi)), by
    change ∫ _ in (0 : ℝ)..(2 * Real.pi), r / (2 * Real.pi) = r
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_div_cancel₀ r Real.two_pi_pos.ne']⟩
  have hrange : LinearMap.range circleDerivOp.1 = LinearMap.ker period := by
    ext g; simp only [LinearMap.mem_range, LinearMap.mem_ker]; constructor
    · rintro ⟨s, rfl⟩
      change ∫ θ in (0 : ℝ)..(2 * Real.pi), (circleDerivOp.1 s (Circle.exp θ) : ℝ) = 0
      rw [show (fun θ ↦ (circleDerivOp.1 s (Circle.exp θ) : ℝ)) =
          deriv ((fun z : Circle ↦ (s z : ℝ)) ∘ Circle.exp) from funext (circleDerivOp_apply_exp s),
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := (fun z : Circle ↦ (s z : ℝ)) ∘ Circle.exp)
          (fun θ _ ↦ ((contDiff_comp_circleExp s).differentiable (by simp) θ).hasDerivAt)
          (((contDiff_comp_circleExp s).deriv' (n := ∞)).continuous.intervalIntegrable 0 _)]
      change (s (Circle.exp (2 * Real.pi)) : ℝ) - s (Circle.exp 0) = 0
      rw [show Circle.exp (2 * Real.pi) = Circle.exp 0 by simp, sub_self]
    · intro hper; let G : ℝ → ℝ := (fun z : Circle ↦ (g z : ℝ)) ∘ Circle.exp
      change ∫ t in (0 : ℝ)..(2 * Real.pi), G t = 0 at hper; have hG := contDiff_comp_circleExp g
      let F : ℝ → ℝ := fun θ ↦ ∫ t in (0 : ℝ)..θ, G t
      have hF_per : Function.Periodic F (2 * Real.pi) := fun θ ↦ by
        change ∫ t in (0 : ℝ)..(θ + 2 * Real.pi), G t = ∫ t in (0 : ℝ)..θ, G t
        rw [← intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
            (hG.continuous.intervalIntegrable 0 θ) (hG.continuous.intervalIntegrable θ _),
          show ∫ t in θ..(θ + 2 * Real.pi), G t = ∫ t in (0 : ℝ)..(2 * Real.pi), G t by
            simpa [zero_add] using (show Function.Periodic G (2 * Real.pi) from fun t ↦
              congrArg (fun z : Circle ↦ (g z : ℝ)) (Circle.periodic_exp t)).intervalIntegral_add_eq
                θ 0, hper, add_zero]
      let sFun : Circle → ℝ := fun z ↦ F (Circle.exp_surjective z).choose
      have hsFun_exp (θ : ℝ) : sFun (Circle.exp θ) = F θ := by
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_surjective (Circle.exp θ)).choose_spec
        simpa [sFun, hk, add_comm] using hF_per.int_mul k θ
      let s : Cₛ^∞⟮𝓡 1; ℝ, Bundle.Trivial Circle ℝ⟯ := ⟨sFun, contMDiff_trivialSection_iff.2 <|
        contMDiff_of_comp_circleExp <| (show sFun ∘ Circle.exp = F from funext hsFun_exp).symm ▸
          contDiff_infty_integral hG⟩
      refine ⟨s, ?_⟩; ext z; obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      rw [circleDerivOp_apply_exp, show ((fun w : Circle ↦ (s w : ℝ)) ∘ Circle.exp) = F from
        funext hsFun_exp, (hasDerivAt_integral_of_contDiff hG θ).deriv]; rfl
  rw [hrange, (period.quotKerEquivOfSurjective hsurj).finrank_eq, Module.finrank_self]
/-- **Closed 1-manifold index witness**: `d/dθ` on `Circle` has index `0`. -/
theorem index_circleDerivOp_eq_zero : LinearMap.index circleDerivOp.1 = 0 := by
  rw [LinearMap.index_eq_finrank_sub, finrank_ker_circleDerivOp, finrank_coker_circleDerivOp,
    sub_self]
end CircleDerivWitness

section FiniteDimensionalChiralWitness
/-- Explicit truncation/zero-extension map `(Fin p → ℝ) →ₗ[ℝ] (Fin q → ℝ)` of index `p - q`. -/
def finChiralShift (p q : ℕ) : (Fin p → ℝ) →ₗ[ℝ] (Fin q → ℝ) where
  toFun v j := if h : j.1 < p then v ⟨j.1, h⟩ else 0
  map_add' _ _ := funext fun j ↦ by by_cases h : j.1 < p <;> simp [h]
  map_smul' _ _ := funext fun j ↦ by by_cases h : j.1 < p <;> simp [h]
@[simp, grind =] theorem finChiralShift_def (p q : ℕ) (v : Fin p → ℝ) (j : Fin q) :
    finChiralShift p q v j = if h : j.1 < p then v ⟨j.1, h⟩ else 0 := by rfl
private theorem finChiralShift_comp_transpose_comp (p q : ℕ) (v : Fin p → ℝ) :
    finChiralShift p q (finChiralShift q p (finChiralShift p q v)) = finChiralShift p q v := by
  ext j; by_cases hp : j.1 < p <;> simp [hp, j.2]
/-- For every `p q : ℕ`, `finChiralShift p q` has `LinearMap.index = (p : ℤ) - q`. -/
theorem index_finChiralShift (p q : ℕ) : LinearMap.index (finChiralShift p q) = (p : ℤ) - q := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (finChiralShift p q)
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range (finChiralShift p q))
  simp only [Module.finrank_fin_fun] at h1 h2; rw [LinearMap.index_eq_finrank_sub]; omega
/-- **Finite-dimensional McKean–Singer witness**: `index = chiralZeroModeSupertrace`. -/
theorem coe_index_finChiralShift_eq_chiralZeroModeSupertrace (p q : ℕ) :
    (LinearMap.index (finChiralShift p q) : ℝ) =
      chiralZeroModeSupertrace
        (IsChiralIntertwiner.id (finChiralShift p q) (finChiralShift q p)) := by
  rw [index_finChiralShift, chiralZeroModeSupertrace_id]
  have hrange : Module.finrank ℝ (LinearMap.range (finChiralShift p q)) =
      Module.finrank ℝ (LinearMap.range (finChiralShift q p)) := LinearEquiv.finrank_eq
    { toFun := fun y ↦ ⟨finChiralShift q p y.1, LinearMap.mem_range_self _ _⟩
      invFun := fun x ↦ ⟨finChiralShift p q x.1, LinearMap.mem_range_self _ _⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      left_inv := fun ⟨_, v, hv⟩ ↦ Subtype.ext (hv ▸ finChiralShift_comp_transpose_comp p q v)
      right_inv := fun ⟨_, w, hw⟩ ↦ Subtype.ext (hw ▸ finChiralShift_comp_transpose_comp q p w) }
  have h1 := LinearMap.finrank_range_add_finrank_ker (finChiralShift p q)
  have h2 := LinearMap.finrank_range_add_finrank_ker (finChiralShift q p)
  simp only [Module.finrank_fin_fun] at h1 h2; exact_mod_cast (by omega : (p : ℤ) - q =
    (Module.finrank ℝ (LinearMap.ker (finChiralShift p q)) : ℤ) -
      (Module.finrank ℝ (LinearMap.ker (finChiralShift q p)) : ℤ))
end FiniteDimensionalChiralWitness

section RealDerivCounterexample
private theorem contDiff_realSection (s : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, Bundle.Trivial ℝ ℝ⟯) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ (s x : ℝ)) :=
  contMDiff_iff_contDiff.1 (contMDiff_trivialSection_iff.1 s.contMDiff)
private def realDerivLinear :
    Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, Bundle.Trivial ℝ ℝ⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, Bundle.Trivial ℝ ℝ⟯ where
  toFun s := ⟨deriv (fun x : ℝ ↦ (s x : ℝ)), contMDiff_trivialSection_iff.2 <|
    contMDiff_iff_contDiff.2 <| (contDiff_realSection s).deriv' (n := ∞)⟩
  map_add' s₁ s₂ := by
    ext x; exact deriv_add ((contDiff_realSection s₁).differentiable (by simp) x)
      ((contDiff_realSection s₂).differentiable (by simp) x)
  map_smul' c s := by
    ext x; exact deriv_const_mul c ((contDiff_realSection s).differentiable (by simp) x)
private theorem realDerivLinear_leibniz (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯)
    (u : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, Bundle.Trivial ℝ ℝ⟯) (x : ℝ) :
    (realDerivLinear (f • u) x : ℝ) - f x * (realDerivLinear u x : ℝ) =
      deriv (f : ℝ → ℝ) x * (u x : ℝ) := by
  have hf := (contMDiff_iff_contDiff.1 f.contMDiff).differentiable (by simp) x
  change deriv (fun y ↦ ((f • u) y : ℝ)) x - f x * deriv (fun y ↦ (u y : ℝ)) x = _
  rw [show (fun y ↦ ((f • u) y : ℝ)) = fun y ↦ f y * (u y : ℝ) from
      funext fun y ↦ by simp [ContMDiffSection.smul_apply],
    deriv_fun_mul hf ((contDiff_realSection u).differentiable (by simp) x)]; ring
/-- `d/dx` on smooth sections of the trivial real line bundle over `ℝ` (non-compact witness). -/
def realDerivOp :
    differentialOperators ℝ C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, Bundle.Trivial ℝ ℝ⟯ Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, Bundle.Trivial ℝ ℝ⟯ 1 :=
  ⟨realDerivLinear, mem_differentialOperators_one_of_leibniz realDerivLinear
    (fun f ↦ deriv (f : ℝ → ℝ)) realDerivLinear_leibniz⟩
@[simp] theorem realDerivOp_def (s : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, Bundle.Trivial ℝ ℝ⟯) (x : ℝ) :
    realDerivOp.1 s x = deriv (fun y : ℝ ↦ (s y : ℝ)) x := by rfl
/-- `d/dx` on `ℝ` is elliptic. -/
theorem isEllipticDifferentialOperator_realDerivOp : IsEllipticDifferentialOperator realDerivOp :=
  isElliptic_one_of_leibniz realDerivOp (fun f ↦ deriv (f : ℝ → ℝ)) realDerivLinear_leibniz
    fun x f hc0 ↦ by
      have hf := (contMDiff_iff_contDiff.1 f.contMDiff).differentiable (by simp) x
      rw [mvfderiv_eq_fderiv, show fderiv ℝ (f : ℝ → ℝ) x = 0 by
        simpa using (hc0 ▸ hf.hasDerivAt : HasDerivAt (f : ℝ → ℝ) 0 x).hasFDerivAt.fderiv,
        ContinuousLinearMap.zero_comp]
/-- The kernel of `realDerivOp` is 1-dimensional (the constant functions on `ℝ`). -/
theorem finrank_ker_realDerivOp : Module.finrank ℝ (LinearMap.ker realDerivOp.1) = 1 :=
  finrank_ker_eq_one_of_const realDerivOp.1
    { toFun := fun s ↦ s 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } constTriv
    (fun c ↦ by ext x; exact deriv_const x c) (fun _ ↦ rfl) fun s hs ↦ by
      ext x; exact (is_const_of_deriv_eq_zero ((contDiff_realSection s).differentiable (by simp))
        (fun t ↦ by rw [← realDerivOp_def s t, hs]; rfl) x 0).symm
/-- `realDerivOp` is surjective: every smooth function on `ℝ` has a smooth antiderivative. -/
theorem range_realDerivOp_eq_top : LinearMap.range realDerivOp.1 = ⊤ :=
  eq_top_iff.2 fun g _ ↦ let hg := contDiff_realSection g
    ⟨⟨fun x ↦ ∫ t in (0 : ℝ)..x, (g t : ℝ),
      contMDiff_trivialSection_iff.2 (contMDiff_iff_contDiff.2 (contDiff_infty_integral hg))⟩,
      by ext x; rw [realDerivOp_def]; exact (hasDerivAt_integral_of_contDiff hg x).deriv⟩
/-- **Non-compact sharpness counterexample**: `d/dx` on `ℝ` is elliptic with `index = 1`. -/
theorem index_realDerivOp_eq_one : LinearMap.index realDerivOp.1 = 1 := by
  rw [index_eq_finrank_ker_of_range_top _ range_realDerivOp_eq_top, finrank_ker_realDerivOp]; rfl
end RealDerivCounterexample

section IccBoundaryCounterexample
/-- Smooth real-valued functions on `[0, 1]`, defined as restrictions of `C^∞` functions on `ℝ`. -/
def IccSmooth : Submodule ℝ (Set.Icc (0 : ℝ) 1 → ℝ) where
  carrier := {f | ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ ∀ x : Set.Icc (0 : ℝ) 1, F x.1 = f x}
  zero_mem' := ⟨0, contDiff_const, fun _ ↦ rfl⟩
  add_mem' := fun ⟨F, hF, hFeq⟩ ⟨G, hG, hGeq⟩ ↦
    ⟨F + G, hF.add hG, fun x ↦ by simp [hFeq x, hGeq x]⟩
  smul_mem' c := fun ⟨F, hF, hFeq⟩ ↦
    ⟨c • F, (contDiff_const (c := c)).smul hF, fun x ↦ by simp [hFeq x]⟩
@[grind =] theorem mem_iccSmooth_iff {f : Set.Icc (0 : ℝ) 1 → ℝ} :
    f ∈ IccSmooth ↔ ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ ∀ x : Set.Icc (0 : ℝ) 1, F x.1 = f x := by rfl
private def iccExtend (f : Set.Icc (0 : ℝ) 1 → ℝ) (t : ℝ) : ℝ :=
  if ht : t ∈ Set.Icc (0 : ℝ) 1 then f ⟨t, ht⟩ else 0
private theorem derivWithin_iccExtend_eq {f : Set.Icc (0 : ℝ) 1 → ℝ} {F : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hFeq : ∀ x : Set.Icc (0 : ℝ) 1, F x.1 = f x)
    (x : Set.Icc (0 : ℝ) 1) : derivWithin (iccExtend f) (Set.Icc (0 : ℝ) 1) x.1 = deriv F x.1 := by
  have hc : Set.EqOn (iccExtend f) F (Set.Icc (0 : ℝ) 1) := fun t ht ↦ by
    simp only [iccExtend, dite_eq_left_of_eq_true (eq_true ht)]; exact (hFeq ⟨t, ht⟩).symm
  rw [derivWithin_congr hc (hc x.2)]
  exact (hF.differentiable (by simp) x.1).hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one x.1 x.2)
private theorem integral_iccExtend_eq {g : Set.Icc (0 : ℝ) 1 → ℝ} {G : ℝ → ℝ}
    (hGeq : ∀ x : Set.Icc (0 : ℝ) 1, G x.1 = g x) :
    ∫ t in (0 : ℝ)..1, iccExtend g t = ∫ t in (0 : ℝ)..1, G t :=
  intervalIntegral.integral_congr fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    simp only [iccExtend, dite_eq_left_of_eq_true (eq_true ht)]; exact (hGeq ⟨t, ht⟩).symm
/-- The first-order derivative `d/dx` on `IccSmooth` (free boundary conditions on `[0, 1]`). -/
def iccDeriv : IccSmooth →ₗ[ℝ] IccSmooth where
  toFun f := ⟨fun x ↦ derivWithin (iccExtend f.1) (Set.Icc (0 : ℝ) 1) x.1,
    let ⟨F, hF, hFeq⟩ := f.2
    ⟨deriv F, hF.deriv' (n := ∞), fun x ↦ (derivWithin_iccExtend_eq hF hFeq x).symm⟩⟩
  map_add' f g := by
    obtain ⟨F, hF, hFeq⟩ := f.2; obtain ⟨G, hG, hGeq⟩ := g.2; ext x
    change derivWithin (iccExtend (f.1 + g.1)) _ x.1 =
      derivWithin (iccExtend f.1) _ x.1 + derivWithin (iccExtend g.1) _ x.1
    rw [derivWithin_iccExtend_eq (hF.add hG) (fun y ↦ by simp [hFeq y, hGeq y]) x,
      derivWithin_iccExtend_eq hF hFeq x, derivWithin_iccExtend_eq hG hGeq x]
    exact deriv_add (hF.differentiable (by simp) x.1) (hG.differentiable (by simp) x.1)
  map_smul' c f := by
    obtain ⟨F, hF, hFeq⟩ := f.2; ext x
    change derivWithin (iccExtend (c • f.1)) _ x.1 = c * derivWithin (iccExtend f.1) _ x.1
    rw [derivWithin_iccExtend_eq ((contDiff_const (c := c)).smul hF) (fun y ↦ by simp [hFeq y]) x,
      derivWithin_iccExtend_eq hF hFeq x]
    exact deriv_const_mul c (hF.differentiable (by simp) x.1)
theorem iccDeriv_def (f : IccSmooth) (x : Set.Icc (0 : ℝ) 1) : (iccDeriv f).1 x =
    derivWithin (fun t ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then f.1 ⟨t, ht⟩ else 0)
      (Set.Icc (0 : ℝ) 1) x.1 := by rfl
/-- For any smooth extension `F` of `f ∈ IccSmooth`, `(iccDeriv f) x = deriv F x`. -/
theorem iccDeriv_apply_of_extension {f : IccSmooth} {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hFeq : ∀ x : Set.Icc (0 : ℝ) 1, F x.1 = f.1 x) (x : Set.Icc (0 : ℝ) 1) :
    (iccDeriv f).1 x = deriv F x.1 := derivWithin_iccExtend_eq hF hFeq x
private theorem eq_const_of_iccDeriv_eq_zero {f : IccSmooth} (hf : iccDeriv f = 0)
    (x : Set.Icc (0 : ℝ) 1) : f.1 x = f.1 ⟨0, left_mem_Icc.2 zero_le_one⟩ := by
  obtain ⟨F, hF, hFeq⟩ := f.2
  have hzero : ∫ t in (0 : ℝ)..x.1, deriv F t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
      intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le x.2.1] at ht; have hm : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans x.2.2⟩
    have h0 : (iccDeriv f).1 ⟨t, hm⟩ = 0 := congrFun (congrArg Subtype.val hf) ⟨t, hm⟩
    rwa [iccDeriv_apply_of_extension hF hFeq ⟨t, hm⟩] at h0
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := x.1) (f := F)
    (fun t _ ↦ (hF.differentiable (by simp) t).hasDerivAt)
    ((hF.deriv' (n := ∞)).continuous.intervalIntegrable 0 x.1)
  rw [← hFeq x, ← hFeq ⟨0, left_mem_Icc.2 zero_le_one⟩]; linarith
private def iccPrim {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) : IccSmooth :=
  ⟨fun x ↦ ∫ t in (0 : ℝ)..x.1, G t,
    ⟨fun x ↦ ∫ t in (0 : ℝ)..x, G t, contDiff_infty_integral hG, fun _ ↦ rfl⟩⟩
private theorem iccDeriv_iccPrim {g : IccSmooth} {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (hGeq : ∀ x : Set.Icc (0 : ℝ) 1, G x.1 = g.1 x) : iccDeriv (iccPrim hG) = g := by
  ext x; rw [iccDeriv_apply_of_extension (contDiff_infty_integral hG) (fun _ ↦ rfl) x, ← hGeq x]
  exact (hasDerivAt_integral_of_contDiff hG x.1).deriv
private def iccEval (p : Set.Icc (0 : ℝ) 1) : IccSmooth →ₗ[ℝ] ℝ :=
  { toFun := fun f ↦ f.1 p, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private def iccConst (c : ℝ) : IccSmooth := ⟨fun _ ↦ c, ⟨fun _ ↦ c, contDiff_const, fun _ ↦ rfl⟩⟩
/-- Subspace of `IccSmooth` satisfying the initial-value boundary condition `f(0) = 0`. -/
def IccSmoothInit : Submodule ℝ IccSmooth :=
  LinearMap.ker (iccEval ⟨0, left_mem_Icc.2 zero_le_one⟩)
@[simp, grind =] theorem mem_iccSmoothInit_iff {f : IccSmooth} :
    f ∈ IccSmoothInit ↔ f.1 ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := by rfl
/-- `d/dx` on `[0, 1]` restricted to `f(0) = 0`. -/
def iccDerivInit : IccSmoothInit →ₗ[ℝ] IccSmooth := iccDeriv.comp IccSmoothInit.subtype
theorem iccDerivInit_def : iccDerivInit = iccDeriv.comp IccSmoothInit.subtype := by rfl
/-- Subspace of `IccSmooth` satisfying Dirichlet boundary conditions `f(0) = f(1) = 0`. -/
def IccSmoothDirichlet : Submodule ℝ IccSmooth :=
  LinearMap.ker (iccEval ⟨0, left_mem_Icc.2 zero_le_one⟩) ⊓
    LinearMap.ker (iccEval ⟨1, right_mem_Icc.2 zero_le_one⟩)
@[grind =] theorem mem_iccSmoothDirichlet_iff {f : IccSmooth} :
    f ∈ IccSmoothDirichlet ↔
      f.1 ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 ∧ f.1 ⟨1, right_mem_Icc.2 zero_le_one⟩ = 0 := by rfl
/-- `d/dx` on `[0, 1]` restricted to Dirichlet boundary conditions `f(0) = f(1) = 0`. -/
def iccDerivDirichlet : IccSmoothDirichlet →ₗ[ℝ] IccSmooth :=
  iccDeriv.comp IccSmoothDirichlet.subtype
theorem iccDerivDirichlet_def :
    iccDerivDirichlet = iccDeriv.comp IccSmoothDirichlet.subtype := by rfl
/-- **Boundary sharpness counterexample (free boundary)**: `d/dx` on `[0, 1]` has `index = 1`. -/
theorem index_iccDeriv_eq_one : LinearMap.index iccDeriv = 1 := by
  have hker := finrank_ker_eq_one_of_const iccDeriv (iccEval ⟨0, left_mem_Icc.2 zero_le_one⟩)
    iccConst (fun c ↦ by ext x; rw [iccDeriv_apply_of_extension contDiff_const (fun _ ↦ rfl) x]
                         exact deriv_const x.1 c) (fun _ ↦ rfl) fun f hf ↦
    Subtype.ext <| funext fun x ↦ (eq_const_of_iccDeriv_eq_zero hf x).symm
  rw [index_eq_finrank_ker_of_range_top _ (eq_top_iff.2 fun g _ ↦
    let ⟨_, hG, hGeq⟩ := g.2; ⟨_, iccDeriv_iccPrim hG hGeq⟩), hker]; rfl
/-- **Boundary sharpness counterexample (initial-value)**: `d/dx` with `f(0) = 0` has index `0`. -/
theorem index_iccDerivInit_eq_zero : LinearMap.index iccDerivInit = 0 := by
  have hker : LinearMap.ker iccDerivInit = ⊥ := (Submodule.eq_bot_iff _).2 fun f hf ↦ by
    have h0 : iccDeriv f.1 = 0 := LinearMap.mem_ker.1 hf
    ext x; rw [eq_const_of_iccDeriv_eq_zero h0 x, mem_iccSmoothInit_iff.1 f.2]; rfl
  rw [index_eq_finrank_ker_of_range_top _ (eq_top_iff.2 fun g _ ↦ let ⟨_, hG, hGeq⟩ := g.2
    ⟨⟨iccPrim hG, mem_iccSmoothInit_iff.2 (by simp [iccPrim])⟩, iccDeriv_iccPrim hG hGeq⟩),
    hker, finrank_bot, Nat.cast_zero]
/-- **Boundary sharpness counterexample (Dirichlet)**: `d/dx` with `f(0)=f(1)=0` has index `-1`. -/
theorem index_iccDerivDirichlet_eq_neg_one : LinearMap.index iccDerivDirichlet = -1 := by
  have hker : LinearMap.ker iccDerivDirichlet = ⊥ := (Submodule.eq_bot_iff _).2 fun f hf ↦ by
    have h0 : iccDeriv f.1 = 0 := LinearMap.mem_ker.1 hf
    ext x; rw [eq_const_of_iccDeriv_eq_zero h0 x, (mem_iccSmoothDirichlet_iff.1 f.2).1]; rfl
  let intMap : IccSmooth →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ ∫ t in (0 : ℝ)..1, iccExtend g.1 t
      map_add' := fun g₁ g₂ ↦ let ⟨G₁, hG₁, h₁⟩ := g₁.2; let ⟨G₂, hG₂, h₂⟩ := g₂.2; by
        rw [integral_iccExtend_eq (G := G₁ + G₂) (fun x ↦ by simp [h₁ x, h₂ x]),
          integral_iccExtend_eq h₁, integral_iccExtend_eq h₂]
        exact intervalIntegral.integral_add
          (hG₁.continuous.intervalIntegrable 0 1) (hG₂.continuous.intervalIntegrable 0 1)
      map_smul' := fun c g ↦ let ⟨G, _, hGeq⟩ := g.2; by
        rw [integral_iccExtend_eq (G := c • G) (fun x ↦ by simp [hGeq x]),
          integral_iccExtend_eq hGeq]; simp [intervalIntegral.integral_const_mul] }
  have hsurj : Function.Surjective intMap := fun r ↦ ⟨iccConst r, by
    change ∫ t in (0 : ℝ)..1, iccExtend (fun _ ↦ r) t = r
    rw [integral_iccExtend_eq (G := fun _ ↦ r) (fun _ ↦ rfl)]; simp⟩
  have hrange : LinearMap.range iccDerivDirichlet = LinearMap.ker intMap := by
    ext g; simp only [LinearMap.mem_range, LinearMap.mem_ker]; constructor
    · rintro ⟨f, rfl⟩; obtain ⟨F, hF, hFeq⟩ := f.1.2; have hbc := mem_iccSmoothDirichlet_iff.1 f.2
      change ∫ t in (0 : ℝ)..1, iccExtend (iccDeriv f.1).1 t = 0
      rw [integral_iccExtend_eq (G := deriv F)
          (fun x ↦ (iccDeriv_apply_of_extension hF hFeq x).symm),
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ (hF.differentiable (by simp) t).hasDerivAt)
          ((hF.deriv' (n := ∞)).continuous.intervalIntegrable 0 1),
        hFeq ⟨1, right_mem_Icc.2 zero_le_one⟩, hFeq ⟨0, left_mem_Icc.2 zero_le_one⟩,
        hbc.2, hbc.1, sub_self]
    · intro hg0; obtain ⟨G, hG, hGeq⟩ := g.2
      exact ⟨⟨iccPrim hG, mem_iccSmoothDirichlet_iff.2 ⟨by simp [iccPrim], by
        change ∫ t in (0 : ℝ)..1, G t = 0; rw [← integral_iccExtend_eq hGeq]; exact hg0⟩⟩,
        iccDeriv_iccPrim hG hGeq⟩
  rw [LinearMap.index_eq_finrank_sub, hker, hrange, finrank_bot,
    (intMap.quotKerEquivOfSurjective hsurj).finrank_eq, Module.finrank_self]; norm_num
end IccBoundaryCounterexample

section CircleZeroCounterexample
attribute [local instance] finrank_real_complex_fact'
/-- **Non-elliptic sharpness counterexample (1)**: the zero operator on `Circle` is non-elliptic. -/
theorem not_isEllipticDifferentialOperator_circle_zero :
    ¬ IsEllipticDifferentialOperator
        (0 : differentialOperators ℝ C^∞⟮𝓡 1, Circle; ℝ⟯
          Cₛ^∞⟮𝓡 1; ℝ, Bundle.Trivial Circle ℝ⟯ Cₛ^∞⟮𝓡 1; ℝ, Bundle.Trivial Circle ℝ⟯ 1) :=
  not_isEllipticDifferentialOperator_zero (x := (1 : Circle)) (by simp)
    BoundarylessManifold.isInteriorPoint
/-- **Non-elliptic sharpness counterexample (2)**: `ker 0` on `Circle` is infinite-dimensional. -/
theorem not_finiteDimensional_ker_circle_zero :
    ¬ FiniteDimensional ℝ (LinearMap.ker (0 : differentialOperators ℝ C^∞⟮𝓡 1, Circle; ℝ⟯
        Cₛ^∞⟮𝓡 1; ℝ, Bundle.Trivial Circle ℝ⟯ Cₛ^∞⟮𝓡 1; ℝ, Bundle.Trivial Circle ℝ⟯ 1).1) := by
  intro hfin; let V := Cₛ^∞⟮𝓡 1; ℝ, Bundle.Trivial Circle ℝ⟯
  have _ : FiniteDimensional ℝ (⊤ : Submodule ℝ V) :=
    (show LinearMap.ker (0 : differentialOperators ℝ C^∞⟮𝓡 1, Circle; ℝ⟯ V V 1).1 = ⊤ by
      ext s; simp) ▸ hfin
  have hfinV : FiniteDimensional ℝ V := (Submodule.topEquiv (R := ℝ) (M := V)).finiteDimensional
  let N : ℕ := Module.finrank ℝ V + 1
  let v : Fin N → V := fun k ↦
    ⟨fun z : Circle ↦ ((z : ℂ).re) ^ k.1, contMDiff_trivialSection_iff.2 <|
      (Complex.reCLM.contDiff.contMDiff.comp (contMDiff_coe_sphere (m := ∞))).pow k.1⟩
  have hlin : LinearIndependent ℝ v := Fintype.linearIndependent_iff.2 fun c hc i ↦ by
    let p : Polynomial ℝ := ∑ k : Fin N, Polynomial.C (c k) * Polynomial.X ^ k.1
    have hp_zero : ∀ u ∈ Set.Icc (-1 : ℝ) 1, Polynomial.eval u p = 0 := fun u hu ↦ by
      have hcos : ((Circle.exp (Real.arccos u) : ℂ).re) = u := by
        simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using Real.cos_arccos hu.1 hu.2
      let ev : V →ₗ[ℝ] ℝ :=
        ⟨⟨fun s ↦ s (Circle.exp (Real.arccos u)), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      have h0 : ev (∑ k : Fin N, c k • v k) = 0 := by rw [hc, map_zero]
      rw [map_sum] at h0; simp only [map_smul, ev, smul_eq_mul, LinearMap.coe_mk,
        AddHom.coe_mk] at h0
      have hval : ∑ k : Fin N, c k * ((Circle.exp (Real.arccos u) : ℂ).re) ^ k.1 = 0 := h0
      rw [hcos] at hval; change Polynomial.evalRingHom u p = 0; rw [map_sum]; simpa using hval
    have hp : p = 0 := by
      by_contra hpne
      exact (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)) ((p.roots.toFinset.finite_toSet).subset
        fun u hu ↦ by rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpne,
          Polynomial.IsRoot.def]; exact hp_zero u hu)
    have hcoeff : p.coeff i.1 = c i := by
      change Polynomial.lcoeff ℝ i.1 p = c i; rw [map_sum, Finset.sum_eq_single i]
      · simp [Polynomial.lcoeff_apply]
      · intro k _ hki
        simp [Polynomial.lcoeff_apply, show i.1 ≠ k.1 from fun h ↦ hki (Fin.ext h.symm)]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    rw [← hcoeff, hp, Polynomial.coeff_zero]
  have hle := hlin.fintype_card_le_finrank; simp only [Fintype.card_fin, N] at hle; omega
end CircleZeroCounterexample

end TauCeti
