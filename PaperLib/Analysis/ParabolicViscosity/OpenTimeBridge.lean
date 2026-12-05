/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ParabolicViscosity.ParabolicMaxPrinciple
public import PaperLib.Analysis.ParabolicViscosity.SemijetCalculus
public import PaperLib.Topology.Semicontinuity.Envelope

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Parabolic `C^{1,2}` Test Functions, Two-Sided Viscosity Solutions, and Open-Time Semijet Bridge

Parabolic `C^{1,2}` test functions (`IsParabolicC12On`, `IsParabolicC12At`), two-sided viscosity
sub/supersolutions for `∂_t u + L(t, x, u, ∇u, D²u) = 0`, classical consistency, the `Ioo` vs
`Ioc` semijet bridge and Ishii barrier reduction, Perron closure stability on `uscEnvelope`, and
`Fin 2` non-vacuity and separation witnesses.
-/

@[expose] public section
noncomputable section
namespace Viscosity

open Filter Matrix Metric Set Topology
open scoped Gradient RealInnerProductSpace MatrixOrder
open TauCeti.PDE

/-! ### Part 1: Parabolic `C^{1,2}` Test Functions -/

section ParabolicC12
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Space-time `C^{1,2}` regularity of `φ : ℝ → EuclideanSpace ℝ ι → ℝ` on `D`. -/
def IsParabolicC12On (D : Set (ℝ × EuclideanSpace ℝ ι)) (φ : ℝ → EuclideanSpace ℝ ι → ℝ) : Prop :=
  ContinuousOn (Function.uncurry φ) D ∧
  (∀ ⦃t x⦄, (t, x) ∈ D → DifferentiableAt ℝ (fun s ↦ φ s x) t) ∧
  ContinuousOn (fun q : ℝ × EuclideanSpace ℝ ι ↦ deriv (fun s ↦ φ s q.2) q.1) D ∧
  (∀ ⦃t x⦄, (t, x) ∈ D → ContDiffAt ℝ 2 (φ t) x) ∧
  ContinuousOn (fun q : ℝ × EuclideanSpace ℝ ι ↦ ∇ (φ q.1) q.2) D ∧
  ContinuousOn (fun q : ℝ × EuclideanSpace ℝ ι ↦ spatialHessianMatrix φ q.1 q.2) D

/-- Definitional unfolding of `Viscosity.IsParabolicC12On`. -/
theorem isParabolicC12On_def (D : Set (ℝ × EuclideanSpace ℝ ι)) (φ : ℝ → EuclideanSpace ℝ ι → ℝ) :
    IsParabolicC12On D φ = (ContinuousOn (Function.uncurry φ) D ∧
      (∀ ⦃t x⦄, (t, x) ∈ D → DifferentiableAt ℝ (fun s ↦ φ s x) t) ∧
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ ι ↦ deriv (fun s ↦ φ s q.2) q.1) D ∧
      (∀ ⦃t x⦄, (t, x) ∈ D → ContDiffAt ℝ 2 (φ t) x) ∧
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ ι ↦ ∇ (φ q.1) q.2) D ∧
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ ι ↦ spatialHessianMatrix φ q.1 q.2) D) := rfl

/-- Characterization of `Viscosity.IsParabolicC12On`. -/
@[simp, grind =]
theorem isParabolicC12On_iff {D : Set (ℝ × EuclideanSpace ℝ ι)} {φ : ℝ → EuclideanSpace ℝ ι → ℝ} :
    IsParabolicC12On D φ ↔ ContinuousOn (Function.uncurry φ) D ∧
      (∀ ⦃t x⦄, (t, x) ∈ D → DifferentiableAt ℝ (fun s ↦ φ s x) t) ∧
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ ι ↦ deriv (fun s ↦ φ s q.2) q.1) D ∧
      (∀ ⦃t x⦄, (t, x) ∈ D → ContDiffAt ℝ 2 (φ t) x) ∧
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ ι ↦ ∇ (φ q.1) q.2) D ∧
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ ι ↦ spatialHessianMatrix φ q.1 q.2) D := Iff.rfl

/-- Domain monotonicity for `IsParabolicC12On`. -/
theorem IsParabolicC12On.mono {D D' : Set (ℝ × EuclideanSpace ℝ ι)}
    {φ : ℝ → EuclideanSpace ℝ ι → ℝ} (hφ : IsParabolicC12On D φ) (hsub : D' ⊆ D) :
    IsParabolicC12On D' φ :=
  ⟨hφ.1.mono hsub, fun _ _ h ↦ hφ.2.1 (hsub h), hφ.2.2.1.mono hsub,
    fun _ _ h ↦ hφ.2.2.2.1 (hsub h), hφ.2.2.2.2.1.mono hsub, hφ.2.2.2.2.2.mono hsub⟩

/-- Local parabolic `C^{1,2}` regularity of `φ` at `(t₀, x₀)`. -/
def IsParabolicC12At (φ : ℝ → EuclideanSpace ℝ ι → ℝ) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) : Prop :=
  ∃ U : Set (ℝ × EuclideanSpace ℝ ι), IsOpen U ∧ (t₀, x₀) ∈ U ∧ IsParabolicC12On U φ

/-- Definitional unfolding of `Viscosity.IsParabolicC12At`. -/
theorem isParabolicC12At_def (φ : ℝ → EuclideanSpace ℝ ι → ℝ) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    IsParabolicC12At φ t₀ x₀ =
      (∃ U : Set (ℝ × EuclideanSpace ℝ ι), IsOpen U ∧ (t₀, x₀) ∈ U ∧ IsParabolicC12On U φ) := rfl

/-- Characterization of `Viscosity.IsParabolicC12At`. -/
@[simp, grind =]
theorem isParabolicC12At_iff {φ : ℝ → EuclideanSpace ℝ ι → ℝ} {t₀ : ℝ} {x₀ : EuclideanSpace ℝ ι} :
    IsParabolicC12At φ t₀ x₀ ↔
      ∃ U : Set (ℝ × EuclideanSpace ℝ ι), IsOpen U ∧ (t₀, x₀) ∈ U ∧ IsParabolicC12On U φ := Iff.rfl

/-- Restriction of `IsParabolicC12On` on an open set `D` to `(t₀, x₀) ∈ D`. -/
theorem IsParabolicC12On.isParabolicC12At {D : Set (ℝ × EuclideanSpace ℝ ι)}
    {φ : ℝ → EuclideanSpace ℝ ι → ℝ} (hφ : IsParabolicC12On D φ) (hD : IsOpen D)
    {t₀ : ℝ} {x₀ : EuclideanSpace ℝ ι} (htx₀ : (t₀, x₀) ∈ D) : IsParabolicC12At φ t₀ x₀ :=
  ⟨D, hD, htx₀, hφ⟩

section Projections
variable {φ : ℝ → EuclideanSpace ℝ ι → ℝ} {t₀ : ℝ} {x₀ : EuclideanSpace ℝ ι}
/-- Joint continuity at `(t₀, x₀)` from `IsParabolicC12At`. -/
theorem IsParabolicC12At.continuousAt (h : IsParabolicC12At φ t₀ x₀) :
    ContinuousAt (Function.uncurry φ) (t₀, x₀) :=
  let ⟨_, hU, m, h⟩ := h; h.1.continuousAt (hU.mem_nhds m)

/-- Time differentiability at `(t₀, x₀)` from `IsParabolicC12At`. -/
theorem IsParabolicC12At.differentiableAt_time (h : IsParabolicC12At φ t₀ x₀) :
    DifferentiableAt ℝ (fun s ↦ φ s x₀) t₀ := let ⟨_, _, m, h⟩ := h; h.2.1 m

/-- Twice continuous spatial differentiability at `(t₀, x₀)` from `IsParabolicC12At`. -/
theorem IsParabolicC12At.contDiffAt_space (h : IsParabolicC12At φ t₀ x₀) :
    ContDiffAt ℝ 2 (φ t₀) x₀ := let ⟨_, _, m, h⟩ := h; h.2.2.2.1 m

/-- Joint continuity of `∂_t φ` at `(t₀, x₀)` from `IsParabolicC12At`. -/
theorem IsParabolicC12At.continuousAt_deriv_time (h : IsParabolicC12At φ t₀ x₀) :
    ContinuousAt (fun q : ℝ × EuclideanSpace ℝ ι ↦ deriv (fun s ↦ φ s q.2) q.1) (t₀, x₀) :=
  let ⟨_, hU, m, h⟩ := h; h.2.2.1.continuousAt (hU.mem_nhds m)

/-- Joint continuity of `∇φ` at `(t₀, x₀)` from `IsParabolicC12At`. -/
theorem IsParabolicC12At.continuousAt_grad (h : IsParabolicC12At φ t₀ x₀) :
    ContinuousAt (fun q : ℝ × EuclideanSpace ℝ ι ↦ ∇ (φ q.1) q.2) (t₀, x₀) :=
  let ⟨_, hU, m, h⟩ := h; h.2.2.2.2.1.continuousAt (hU.mem_nhds m)

/-- Joint continuity of `spatialHessianMatrix φ` at `(t₀, x₀)` from `IsParabolicC12At`. -/
theorem IsParabolicC12At.continuousAt_hessian (h : IsParabolicC12At φ t₀ x₀) :
    ContinuousAt (fun q : ℝ × EuclideanSpace ℝ ι ↦ spatialHessianMatrix φ q.1 q.2) (t₀, x₀) :=
  let ⟨_, hU, m, h⟩ := h; h.2.2.2.2.2.continuousAt (hU.mem_nhds m)
end Projections

private lemma spatialHessianMatrix_add_eq {φ ψ : ℝ → EuclideanSpace ℝ ι → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ ι} (hφ : ContDiffAt ℝ 2 (φ t) x) (hψ : ContDiffAt ℝ 2 (ψ t) x) :
    spatialHessianMatrix (fun s y ↦ φ s y + ψ s y) t x =
      spatialHessianMatrix φ t x + spatialHessianMatrix ψ t x := by
  have h2 := (((hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt.add
    ((hψ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt)
    |>.congr_of_eventuallyEq (((hφ.eventually (by simp)).and (hψ.eventually (by simp))).mono
      fun _ ⟨h1, h2⟩ ↦ fderiv_fun_add (h1.differentiableAt two_ne_zero)
        (h2.differentiableAt two_ne_zero))
  ext i j; simp [spatialHessianMatrix_apply, h2.fderiv]

omit [Fintype ι] in
private lemma spatialHessianMatrix_neg_eq' [Finite ι] (φ : ℝ → EuclideanSpace ℝ ι → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    spatialHessianMatrix (fun s y ↦ -φ s y) t x = -spatialHessianMatrix φ t x := by
  have : Fintype ι := Fintype.ofFinite ι
  have hf1 : fderiv ℝ (fun y ↦ -φ t y) = -fderiv ℝ (φ t) :=
    funext fun z ↦ by ext v; exact congrArg (· v) (fderiv_neg (𝕜 := ℝ) (f := φ t) (x := z))
  ext i j; simp only [spatialHessianMatrix_apply, Matrix.neg_apply, hf1, fderiv_neg]; simp

private lemma spatialHessianMatrix_const_smul_eq {φ : ℝ → EuclideanSpace ℝ ι → ℝ} (c : ℝ)
    {t : ℝ} {x : EuclideanSpace ℝ ι} (hφ : ContDiffAt ℝ 2 (φ t) x) :
    spatialHessianMatrix (fun s y ↦ c • φ s y) t x = c • spatialHessianMatrix φ t x := by
  have h2 := (((hφ.fderiv_right (m := 1) le_rfl).differentiableAt
    one_ne_zero).hasFDerivAt.const_smul c).congr_of_eventuallyEq ((hφ.eventually (by simp)).mono
      fun _ h ↦ fderiv_fun_const_smul (h.differentiableAt two_ne_zero) c)
  ext i j; simp only [spatialHessianMatrix_apply, Matrix.smul_apply]; rw [h2.fderiv]; simp

/-- Any jointly `C²` function on an open set `D` belongs to `IsParabolicC12On D`. -/
theorem isParabolicC12On_of_contDiffOn {D : Set (ℝ × EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {φ : ℝ → EuclideanSpace ℝ ι → ℝ} (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) D) :
    IsParabolicC12On D φ := by
  let E := EuclideanSpace ℝ ι; let F := Function.uncurry φ
  have hcd : ∀ ⦃q⦄, q ∈ D → ContDiffAt ℝ 2 F q := fun _ hq ↦ hφ.contDiffAt (hD.mem_nhds hq)
  let inr := ContinuousLinearMap.inr ℝ ℝ E
  let flipInr := (ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip inr
  have hinr (t : ℝ) (x : E) : HasFDerivAt (fun y ↦ (t, y)) inr x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hdt_eq : ∀ ⦃q⦄, q ∈ D → deriv (fun s ↦ φ s q.2) q.1 = fderiv ℝ F q (1, 0) := fun q hq ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s, q.2)) (1, (0 : E)) q.1 :=
      ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)).hasDerivAt
    have h2 : HasFDerivAt F (fderiv ℝ F q) (q.1, q.2) :=
      ((hcd hq).differentiableAt two_ne_zero).hasFDerivAt
    exact (h2.comp_hasDerivAt q.1 h1).deriv
  have hgx_eq : ∀ ⦃q⦄, q ∈ D → ∇ (φ q.1) q.2 =
      (InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ F q).comp inr) := fun q hq ↦ by
    have h := ((hcd hq).differentiableAt two_ne_zero).hasFDerivAt
    exact (h.comp q.2 (hinr q.1 q.2)).hasGradientAt.gradient
  have hhx_eq : ∀ ⦃q⦄, q ∈ D → spatialHessianMatrix φ q.1 q.2 = Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ F) q (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single j 1) :=
    fun q hq ↦ by
      have hqn : ∀ᶠ r in 𝓝 q, ContDiffAt ℝ 2 F r := (hcd hq).eventually (by simp)
      have hsl : (fun y ↦ fderiv ℝ (φ q.1) y) =ᶠ[𝓝 q.2] fun y ↦ (fderiv ℝ F (q.1, y)).comp inr :=
        ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually hqn).mono fun y hy ↦
          ((hy.differentiableAt two_ne_zero).hasFDerivAt.comp y (hinr q.1 y)).fderiv
      have h2 := ((hqn.self_of_nhds.fderiv_right (m := 1) le_rfl).differentiableAt
        one_ne_zero).hasFDerivAt.comp q.2 (hinr q.1 q.2)
      have h3 : HasFDerivAt (fun y ↦ (fderiv ℝ F (q.1, y)).comp inr)
          (flipInr.comp (fderiv ℝ (fderiv ℝ F) q ∘SL inr)) q.2 := flipInr.hasFDerivAt.comp q.2 h2
      ext i j; simp only [spatialHessianMatrix_apply, Matrix.of_apply]
      rw [hsl.fderiv_eq, h3.fderiv]; rfl
  have hfd1 : ContinuousOn (fderiv ℝ F) D :=
    fun _ hq ↦ ((hcd hq).continuousAt_fderiv two_ne_zero).continuousWithinAt
  have hfd2 : ContinuousOn (fderiv ℝ (fderiv ℝ F)) D := fun _ hq ↦
    (((hcd hq).fderiv_right (m := 1) le_rfl).continuousAt_fderiv one_ne_zero).continuousWithinAt
  refine ⟨hφ.continuousOn, fun t x htx ↦ ((hcd htx).comp t (contDiffAt_id.prodMk contDiffAt_const) :
      ContDiffAt ℝ 2 (fun s ↦ F (s, x)) t).differentiableAt two_ne_zero,
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))).continuous.comp_continuousOn
      hfd1).congr hdt_eq,
    fun t x htx ↦ (hcd htx).comp x (contDiffAt_const.prodMk contDiffAt_id),
    (((InnerProductSpace.toDual ℝ E).symm.continuous.comp flipInr.continuous).comp_continuousOn
      hfd1).congr hgx_eq,
    (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), EuclideanSpace.single j 1)).continuous.comp
        (ContinuousLinearMap.apply ℝ (ℝ × E →L[ℝ] ℝ)
          ((0 : ℝ), EuclideanSpace.single i 1)).continuous).comp_continuousOn hfd2).congr hhx_eq⟩

/-- Any function jointly `C²` at `(t₀, x₀)` satisfies `IsParabolicC12At φ t₀ x₀`. -/
theorem isParabolicC12At_of_contDiffAt {φ : ℝ → EuclideanSpace ℝ ι → ℝ} {t₀ : ℝ}
    {x₀ : EuclideanSpace ℝ ι} (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (t₀, x₀)) :
    IsParabolicC12At φ t₀ x₀ := by
  obtain ⟨U, hU_mem, hU_cd⟩ := hφ.contDiffOn (m := (2 : ℕ∞)) le_rfl (by simp)
  obtain ⟨V, hVU, hV_open, hmemV⟩ := _root_.mem_nhds_iff.mp hU_mem
  exact ⟨V, hV_open, hmemV, isParabolicC12On_of_contDiffOn hV_open (hU_cd.mono hVU)⟩

section OnAlgebra
variable {D : Set (ℝ × EuclideanSpace ℝ ι)} {φ ψ : ℝ → EuclideanSpace ℝ ι → ℝ}
/-- Constant scalar multiplication preserves `IsParabolicC12On`. -/
theorem isParabolicC12On_const_smul (c : ℝ) (hφ : IsParabolicC12On D φ) :
    IsParabolicC12On D (fun t x ↦ c • φ t x) :=
  ⟨hφ.1.const_smul c, fun _ _ h ↦ (hφ.2.1 h).const_smul c,
    (hφ.2.2.1.const_smul c).congr fun _ hq ↦ ((hφ.2.1 hq).hasDerivAt.const_smul c).deriv,
    fun _ _ h ↦ (hφ.2.2.2.1 h).const_smul c, (hφ.2.2.2.2.1.const_smul c).congr fun q hq ↦ by
      change _ = c • ∇ (φ q.1) q.2
      simp only [gradient, fderiv_fun_const_smul ((hφ.2.2.2.1 hq).differentiableAt two_ne_zero) c,
        map_smul],
    (hφ.2.2.2.2.2.const_smul c).congr fun _ hq ↦
      spatialHessianMatrix_const_smul_eq c (hφ.2.2.2.1 hq)⟩

/-- Negation preserves `IsParabolicC12On`. -/
theorem isParabolicC12On_neg (hφ : IsParabolicC12On D φ) : IsParabolicC12On D (fun t x ↦ -φ t x) :=
  by simpa only [neg_one_smul] using isParabolicC12On_const_smul (-1) hφ

/-- Addition preserves `IsParabolicC12On`. -/
theorem isParabolicC12On_add (hφ : IsParabolicC12On D φ) (hψ : IsParabolicC12On D ψ) :
    IsParabolicC12On D (fun t x ↦ φ t x + ψ t x) :=
  ⟨hφ.1.add hψ.1, fun _ _ h ↦ (hφ.2.1 h).add (hψ.2.1 h),
    (hφ.2.2.1.add hψ.2.2.1).congr fun _ hq ↦
      ((hφ.2.1 hq).hasDerivAt.add (hψ.2.1 hq).hasDerivAt).deriv,
    fun _ _ h ↦ (hφ.2.2.2.1 h).add (hψ.2.2.2.1 h),
    (hφ.2.2.2.2.1.add hψ.2.2.2.2.1).congr fun q hq ↦ by
      change _ = ∇ (φ q.1) q.2 + ∇ (ψ q.1) q.2
      simp only [gradient, fderiv_fun_add ((hφ.2.2.2.1 hq).differentiableAt two_ne_zero)
        ((hψ.2.2.2.1 hq).differentiableAt two_ne_zero), map_add],
    (hφ.2.2.2.2.2.add hψ.2.2.2.2.2).congr fun _ hq ↦
      spatialHessianMatrix_add_eq (hφ.2.2.2.1 hq) (hψ.2.2.2.1 hq)⟩

/-- Subtraction preserves `IsParabolicC12On`. -/
theorem isParabolicC12On_sub (hφ : IsParabolicC12On D φ) (hψ : IsParabolicC12On D ψ) :
    IsParabolicC12On D (fun t x ↦ φ t x - ψ t x) := by
  simpa only [sub_eq_add_neg] using isParabolicC12On_add hφ (isParabolicC12On_neg hψ)
end OnAlgebra

section AtAlgebra
variable {φ ψ : ℝ → EuclideanSpace ℝ ι → ℝ} {t₀ : ℝ} {x₀ : EuclideanSpace ℝ ι}
/-- Negation preserves `IsParabolicC12At`. -/
theorem isParabolicC12At_neg (hφ : IsParabolicC12At φ t₀ x₀) :
    IsParabolicC12At (fun t x ↦ -φ t x) t₀ x₀ :=
  let ⟨U, hU, m, h⟩ := hφ; ⟨U, hU, m, isParabolicC12On_neg h⟩

/-- Addition preserves `IsParabolicC12At`. -/
theorem isParabolicC12At_add (hφ : IsParabolicC12At φ t₀ x₀) (hψ : IsParabolicC12At ψ t₀ x₀) :
    IsParabolicC12At (fun t x ↦ φ t x + ψ t x) t₀ x₀ :=
  let ⟨U, hU, mU, hUφ⟩ := hφ; let ⟨V, hV, mV, hVψ⟩ := hψ
  ⟨U ∩ V, hU.inter hV, ⟨mU, mV⟩, isParabolicC12On_add (hUφ.mono inter_subset_left)
    (hVψ.mono inter_subset_right)⟩

/-- Subtraction preserves `IsParabolicC12At`. -/
theorem isParabolicC12At_sub (hφ : IsParabolicC12At φ t₀ x₀) (hψ : IsParabolicC12At ψ t₀ x₀) :
    IsParabolicC12At (fun t x ↦ φ t x - ψ t x) t₀ x₀ := by
  simpa only [sub_eq_add_neg] using isParabolicC12At_add hφ (isParabolicC12At_neg hψ)

/-- Constant scalar multiplication preserves `IsParabolicC12At`. -/
theorem isParabolicC12At_const_smul (c : ℝ) (hφ : IsParabolicC12At φ t₀ x₀) :
    IsParabolicC12At (fun t x ↦ c • φ t x) t₀ x₀ :=
  let ⟨U, hU, m, h⟩ := hφ; ⟨U, hU, m, isParabolicC12On_const_smul c h⟩
end AtAlgebra

private lemma isParabolicC12On_time {I : Set ℝ} {O : Set (EuclideanSpace ℝ ι)} (hI : IsOpen I)
    {a : ℝ → ℝ} (ha : ContDiffOn ℝ 1 a I) : IsParabolicC12On (I ×ˢ O) (fun t _ ↦ a t) :=
  ⟨ha.continuousOn.comp continuous_fst.continuousOn (fun _ h ↦ h.1),
    fun _ _ htx ↦ (ha.contDiffAt (hI.mem_nhds htx.1)).differentiableAt one_ne_zero,
    (ha.continuousOn_deriv_of_isOpen hI le_rfl).comp continuous_fst.continuousOn (fun _ h ↦ h.1),
    fun _ _ _ ↦ contDiffAt_const,
    by simpa only [show ∀ t (x : EuclideanSpace ℝ ι), ∇ (fun _ ↦ a t) x = 0 from
      fun _ _ ↦ by simp [gradient]] using continuousOn_const,
    by simpa only [show ∀ t (x : EuclideanSpace ℝ ι), spatialHessianMatrix (fun s _ ↦ a s) t x = 0
      from fun _ _ ↦ by ext i j; simp [spatialHessianMatrix_apply]] using continuousOn_const⟩

/-- Separable sums `a(t) + ψ(x)` on open `I ×ˢ O` belong to `IsParabolicC12On (I ×ˢ O)`. -/
theorem isParabolicC12On_of_time_add_spatial {I : Set ℝ} {O : Set (EuclideanSpace ℝ ι)}
    (hI : IsOpen I) (hO : IsOpen O) {a : ℝ → ℝ} {ψ : EuclideanSpace ℝ ι → ℝ}
    (ha : ContDiffOn ℝ 1 a I) (hψ : ContDiffOn ℝ 2 ψ O) :
    IsParabolicC12On (I ×ˢ O) (fun t x ↦ a t + ψ x) :=
  isParabolicC12On_add (isParabolicC12On_time hI ha)
    ((isParabolicC12On_of_contDiffOn (φ := fun _ x ↦ ψ x) (isOpen_univ.prod hO)
      (hψ.comp (s := Set.univ ×ˢ O) contDiff_snd.contDiffOn fun _ h ↦ h.2)).mono
        (prod_mono (subset_univ I) Subset.rfl))

/-- Separable sums `a(t) + ψ(x)` on open `I ×ˢ O` belong to `IsParabolicC12At` at `(t₀, x₀)`. -/
theorem isParabolicC12At_of_time_add_spatial {I : Set ℝ} {O : Set (EuclideanSpace ℝ ι)}
    (hI : IsOpen I) (hO : IsOpen O) {a : ℝ → ℝ} {ψ : EuclideanSpace ℝ ι → ℝ}
    (ha : ContDiffOn ℝ 1 a I) (hψ : ContDiffOn ℝ 2 ψ O) {t₀ : ℝ} {x₀ : EuclideanSpace ℝ ι}
    (ht₀ : t₀ ∈ I) (hx₀ : x₀ ∈ O) : IsParabolicC12At (fun t x ↦ a t + ψ x) t₀ x₀ :=
  (isParabolicC12On_of_time_add_spatial hI hO ha hψ).isParabolicC12At (hI.prod hO) ⟨ht₀, hx₀⟩

/-- Adding a `C¹` time function `a(t)` preserves `IsParabolicC12At`. -/
theorem isParabolicC12At_add_time {φ : ℝ → EuclideanSpace ℝ ι → ℝ} {a : ℝ → ℝ} {t₀ : ℝ}
    {x₀ : EuclideanSpace ℝ ι} (hφ : IsParabolicC12At φ t₀ x₀) (ha : ContDiffAt ℝ 1 a t₀) :
    IsParabolicC12At (fun t x ↦ φ t x + a t) t₀ x₀ := by
  obtain ⟨U, hU_mem, hU_cd⟩ := ha.contDiffOn (m := (1 : ℕ∞)) le_rfl (by simp)
  obtain ⟨I, hIU, hI_open, ht₀I⟩ := _root_.mem_nhds_iff.mp hU_mem
  exact isParabolicC12At_add hφ ⟨I ×ˢ Set.univ, hI_open.prod isOpen_univ, ⟨ht₀I, trivial⟩,
    isParabolicC12On_time hI_open (hU_cd.mono hIU)⟩

end ParabolicC12

/-! ### Part 2: Two-Sided Parabolic Viscosity Subsolutions and Supersolutions -/

section TwoSidedViscosity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two-sided parabolic viscosity subsolution of `∂_t u + L(t, x, u, ∇u, D²u) ≤ 0` on `D`. -/
def IsTwoSidedParabolicSubsolutionOn (D : Set (ℝ × EuclideanSpace ℝ ι))
    (L : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ)
    (u : ℝ → EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∀ ⦃t₀ x₀⦄, (t₀, x₀) ∈ D → ∀ ⦃φ⦄, IsParabolicC12At φ t₀ x₀ →
    IsLocalMaxOn (fun q ↦ u q.1 q.2 - φ q.1 q.2) D (t₀, x₀) →
    deriv (fun s ↦ φ s x₀) t₀ + L t₀ x₀ (u t₀ x₀) (∇ (φ t₀) x₀) (spatialHessianMatrix φ t₀ x₀) ≤ 0

/-- Definitional unfolding of `Viscosity.IsTwoSidedParabolicSubsolutionOn`. -/
theorem isTwoSidedParabolicSubsolutionOn_def (D : Set (ℝ × EuclideanSpace ℝ ι))
    (L : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ)
    (u : ℝ → EuclideanSpace ℝ ι → ℝ) :
    IsTwoSidedParabolicSubsolutionOn D L u = (∀ ⦃t₀ x₀⦄, (t₀, x₀) ∈ D →
      ∀ ⦃φ⦄, IsParabolicC12At φ t₀ x₀ → IsLocalMaxOn (fun q ↦ u q.1 q.2 - φ q.1 q.2) D (t₀, x₀) →
      deriv (fun s ↦ φ s x₀) t₀ +
        L t₀ x₀ (u t₀ x₀) (∇ (φ t₀) x₀) (spatialHessianMatrix φ t₀ x₀) ≤ 0) := rfl

/-- Characterization of `Viscosity.IsTwoSidedParabolicSubsolutionOn`. -/
@[simp, grind =]
theorem isTwoSidedParabolicSubsolutionOn_iff {D : Set (ℝ × EuclideanSpace ℝ ι)}
    {L : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℝ ι → ℝ} :
    IsTwoSidedParabolicSubsolutionOn D L u ↔ ∀ ⦃t₀ x₀⦄, (t₀, x₀) ∈ D →
      ∀ ⦃φ⦄, IsParabolicC12At φ t₀ x₀ → IsLocalMaxOn (fun q ↦ u q.1 q.2 - φ q.1 q.2) D (t₀, x₀) →
      deriv (fun s ↦ φ s x₀) t₀ +
        L t₀ x₀ (u t₀ x₀) (∇ (φ t₀) x₀) (spatialHessianMatrix φ t₀ x₀) ≤ 0 := Iff.rfl

/-- Two-sided parabolic viscosity supersolution of `∂_t u + L(t, x, u, ∇u, D²u) ≥ 0` on `D`. -/
def IsTwoSidedParabolicSupersolutionOn (D : Set (ℝ × EuclideanSpace ℝ ι))
    (L : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ)
    (u : ℝ → EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∀ ⦃t₀ x₀⦄, (t₀, x₀) ∈ D → ∀ ⦃φ⦄, IsParabolicC12At φ t₀ x₀ →
    IsLocalMinOn (fun q ↦ u q.1 q.2 - φ q.1 q.2) D (t₀, x₀) →
    0 ≤ deriv (fun s ↦ φ s x₀) t₀ + L t₀ x₀ (u t₀ x₀) (∇ (φ t₀) x₀) (spatialHessianMatrix φ t₀ x₀)

/-- Definitional unfolding of `Viscosity.IsTwoSidedParabolicSupersolutionOn`. -/
theorem isTwoSidedParabolicSupersolutionOn_def (D : Set (ℝ × EuclideanSpace ℝ ι))
    (L : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ)
    (u : ℝ → EuclideanSpace ℝ ι → ℝ) :
    IsTwoSidedParabolicSupersolutionOn D L u = (∀ ⦃t₀ x₀⦄, (t₀, x₀) ∈ D →
      ∀ ⦃φ⦄, IsParabolicC12At φ t₀ x₀ → IsLocalMinOn (fun q ↦ u q.1 q.2 - φ q.1 q.2) D (t₀, x₀) →
      0 ≤ deriv (fun s ↦ φ s x₀) t₀ +
        L t₀ x₀ (u t₀ x₀) (∇ (φ t₀) x₀) (spatialHessianMatrix φ t₀ x₀)) := rfl

/-- Characterization of `Viscosity.IsTwoSidedParabolicSupersolutionOn`. -/
@[simp, grind =]
theorem isTwoSidedParabolicSupersolutionOn_iff {D : Set (ℝ × EuclideanSpace ℝ ι)}
    {L : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℝ ι → ℝ} :
    IsTwoSidedParabolicSupersolutionOn D L u ↔ ∀ ⦃t₀ x₀⦄, (t₀, x₀) ∈ D →
      ∀ ⦃φ⦄, IsParabolicC12At φ t₀ x₀ → IsLocalMinOn (fun q ↦ u q.1 q.2 - φ q.1 q.2) D (t₀, x₀) →
      0 ≤ deriv (fun s ↦ φ s x₀) t₀ +
        L t₀ x₀ (u t₀ x₀) (∇ (φ t₀) x₀) (spatialHessianMatrix φ t₀ x₀) := Iff.rfl

private lemma neg_test_derivs (φ : ℝ → EuclideanSpace ℝ ι → ℝ) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) :
    deriv (fun s ↦ -φ s x₀) t₀ = -deriv (fun s ↦ φ s x₀) t₀ ∧
    ∇ (fun y ↦ -φ t₀ y) x₀ = -∇ (φ t₀) x₀ ∧
    spatialHessianMatrix (fun s y ↦ -φ s y) t₀ x₀ = -spatialHessianMatrix φ t₀ x₀ :=
  ⟨deriv.neg, by simp only [gradient, fderiv_fun_neg, map_neg],
    spatialHessianMatrix_neg_eq' φ t₀ x₀⟩

/-- Sign duality between two-sided parabolic viscosity supersolutions and subsolutions. -/
theorem isTwoSidedParabolicSupersolutionOn_iff_neg {D : Set (ℝ × EuclideanSpace ℝ ι)}
    {L : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℝ ι → ℝ} :
    IsTwoSidedParabolicSupersolutionOn D L u ↔
      IsTwoSidedParabolicSubsolutionOn D (fun t x r p X ↦ -L t x (-r) (-p) (-X))
        (fun t x ↦ -u t x) := by
  refine ⟨fun h t₀ x₀ htx₀ φ hφ hmax ↦ ?_, fun h t₀ x₀ htx₀ φ hφ hmin ↦ ?_⟩
  · have hs := h htx₀ (isParabolicC12At_neg hφ) <| (show (fun q : ℝ × EuclideanSpace ℝ ι ↦
        u q.1 q.2 - (-φ q.1 q.2)) = fun q ↦ -(-u q.1 q.2 - φ q.1 q.2) by ext q; ring) ▸ hmax.neg
    obtain ⟨h1, h2, h3⟩ := neg_test_derivs φ t₀ x₀
    rw [h1, h2, h3] at hs; simp only [neg_neg]; linarith
  · have hs := h htx₀ (isParabolicC12At_neg hφ) <| (show (fun q : ℝ × EuclideanSpace ℝ ι ↦
        -u q.1 q.2 - (-φ q.1 q.2)) = fun q ↦ -(u q.1 q.2 - φ q.1 q.2) by ext q; ring) ▸ hmin.neg
    obtain ⟨h1, h2, h3⟩ := neg_test_derivs φ t₀ x₀
    rw [h1, h2, h3] at hs; simp only [neg_neg] at hs; linarith

/-- Open-subset domain monotonicity for `IsTwoSidedParabolicSubsolutionOn`. -/
theorem isTwoSidedParabolicSubsolutionOn_mono {D D' : Set (ℝ × EuclideanSpace ℝ ι)}
    {L : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℝ ι → ℝ} (hu : IsTwoSidedParabolicSubsolutionOn D L u)
    (hsub : D' ⊆ D) (hD' : IsOpen D') : IsTwoSidedParabolicSubsolutionOn D' L u :=
  fun _ _ h _ hφ hm ↦ hu (hsub h) hφ (eventually_nhdsWithin_iff.mpr (Filter.mem_of_superset
    (Filter.inter_mem (hD'.mem_nhds h) (eventually_nhdsWithin_iff.mp hm)) fun _ ⟨h1, h2⟩ _ ↦ h2 h1))

/-- Open-subset domain monotonicity for `IsTwoSidedParabolicSupersolutionOn`. -/
theorem isTwoSidedParabolicSupersolutionOn_mono {D D' : Set (ℝ × EuclideanSpace ℝ ι)}
    {L : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℝ ι → ℝ} (hu : IsTwoSidedParabolicSupersolutionOn D L u)
    (hsub : D' ⊆ D) (hD' : IsOpen D') : IsTwoSidedParabolicSupersolutionOn D' L u :=
  isTwoSidedParabolicSupersolutionOn_iff_neg.mpr (isTwoSidedParabolicSubsolutionOn_mono
    (isTwoSidedParabolicSupersolutionOn_iff_neg.mp hu) hsub hD')

/-- Classical-to-viscosity consistency for two-sided subsolutions on open sets `D`. -/
theorem isTwoSidedParabolicSubsolutionOn_of_classical {D : Set (ℝ × EuclideanSpace ℝ ι)}
    (hD : IsOpen D) {L : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    (hL : ∀ ⦃t x⦄, (t, x) ∈ D → ∀ (r : ℝ) (p : EuclideanSpace ℝ ι) ⦃M N : Matrix ι ι ℝ⦄,
      M.IsSymm → N.IsSymm → M ≤ N → L t x r p N ≤ L t x r p M)
    {u : ℝ → EuclideanSpace ℝ ι → ℝ} (hu : IsParabolicC12On D u)
    (hpde : ∀ ⦃t x⦄, (t, x) ∈ D →
      deriv (fun s ↦ u s x) t + L t x (u t x) (∇ (u t) x) (spatialHessianMatrix u t x) ≤ 0) :
    IsTwoSidedParabolicSubsolutionOn D L u := by
  intro t₀ x₀ htx₀ φ hφ hmax
  have hmax_nhds : IsLocalMax (fun q : ℝ × EuclideanSpace ℝ ι ↦ u q.1 q.2 - φ q.1 q.2) (t₀, x₀) :=
    Filter.mem_of_superset (Filter.inter_mem (hD.mem_nhds htx₀) (eventually_nhdsWithin_iff.mp hmax))
      fun _ ⟨h1, h2⟩ ↦ h2 h1
  have h0 := IsLocalMax.deriv_eq_zero
    ((continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually hmax_nhds)
  dsimp only [id_eq] at h0; rw [deriv_fun_sub (hu.2.1 htx₀) hφ.differentiableAt_time] at h0
  have hux := hu.2.2.2.1 htx₀
  obtain ⟨hgrad, hhess⟩ := grad_eq_and_spatialHessianMatrix_le_of_isLocalMax_sub hux
    hφ.contDiffAt_space
    ((continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hmax_nhds)
  have hL_le := hL htx₀ (u t₀ x₀) (∇ (φ t₀) x₀) (spatialHessianMatrix_isSymm hux)
    (spatialHessianMatrix_isSymm hφ.contDiffAt_space) hhess
  have hp := hpde htx₀; rw [hgrad] at hp; linarith

/-- Classical-to-viscosity consistency for two-sided supersolutions on open sets `D`. -/
theorem isTwoSidedParabolicSupersolutionOn_of_classical {D : Set (ℝ × EuclideanSpace ℝ ι)}
    (hD : IsOpen D) {L : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    (hL : ∀ ⦃t x⦄, (t, x) ∈ D → ∀ (r : ℝ) (p : EuclideanSpace ℝ ι) ⦃M N : Matrix ι ι ℝ⦄,
      M.IsSymm → N.IsSymm → M ≤ N → L t x r p N ≤ L t x r p M)
    {u : ℝ → EuclideanSpace ℝ ι → ℝ} (hu : IsParabolicC12On D u)
    (hpde : ∀ ⦃t x⦄, (t, x) ∈ D →
      0 ≤ deriv (fun s ↦ u s x) t + L t x (u t x) (∇ (u t) x) (spatialHessianMatrix u t x)) :
    IsTwoSidedParabolicSupersolutionOn D L u := by
  rw [isTwoSidedParabolicSupersolutionOn_iff_neg]
  refine isTwoSidedParabolicSubsolutionOn_of_classical hD (fun t x htx r p M N hM hN hMN ↦
    neg_le_neg (hL htx (-r) (-p) hN.neg hM.neg (neg_le_neg hMN))) (isParabolicC12On_neg hu)
    fun t x htx ↦ ?_
  obtain ⟨h1, h2, h3⟩ := neg_test_derivs u t x
  rw [h1, h2, h3, neg_neg, neg_neg, neg_neg]; linarith [hpde htx]

end TwoSidedViscosity

/-! ### Part 3: Open-vs-Half-Open Semijet Bridge and Ishii Barrier Reduction -/

section OpenTimeBridge
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma tendsto_inv_add_one : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private lemma tendsto_of_dist_lt_inv' {α : Type*} [PseudoMetricSpace α] {y x : ℕ → α} {x₀ : α}
    (hx : Tendsto x atTop (𝓝 x₀)) (hd : ∀ k, dist (y k) (x k) < ((k : ℝ) + 1)⁻¹) :
    Tendsto y atTop (𝓝 x₀) := Metric.tendsto_nhds.mpr fun _ hε ↦
  ((Metric.tendsto_nhds.mp hx _ (half_pos hε)).and (Metric.tendsto_nhds.mp tendsto_inv_add_one _
    (half_pos hε))).mono fun k ⟨h1, h2⟩ ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h2
      linarith [dist_triangle (y k) (x k) x₀, hd k]

private lemma uscOn_sub_cont {α : Type*} [TopologicalSpace α] {s : Set α} {u φ : α → ℝ}
    (hu : UpperSemicontinuousOn u s) (hφ : ContinuousOn φ s) :
    UpperSemicontinuousOn (fun q ↦ u q - φ q) s := fun q hq c hc ↦ by
  let ε : ℝ := (c + φ q - u q) / 2; have hε : 0 < ε := half_pos (by linarith)
  exact ((hu q hq (u q + ε) (by linarith)).and ((hφ q hq).eventually
    (Ioi_mem_nhds (by linarith : φ q - ε < φ q)))).mono fun _ ⟨h1, h2⟩ ↦ by dsimp [ε] at *; linarith

private lemma Ioc_inter_Iic_eq_Ioo {S T t₀ : ℝ} (ht₀ : t₀ ∈ Ioo S T) (r : ℝ) :
    Ioc S T ∩ {t | t ≤ t₀ ∧ t₀ - t < r} = Ioo S T ∩ {t | t ≤ t₀ ∧ t₀ - t < r} :=
  Set.ext fun _ ↦ ⟨fun ⟨⟨h1, _⟩, h3, h4⟩ ↦ ⟨⟨h1, h3.trans_lt ht₀.2⟩, h3, h4⟩,
    fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨⟨h1, h2.le⟩, h3, h4⟩⟩

section IocIooBridge
omit [DecidableEq ι]
variable {Ω : Set (EuclideanSpace ℝ ι)} {S T : ℝ} {u : EuclideanSpace ℝ ι → ℝ → ℝ}
variable {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ} {X : Matrix ι ι ℝ}
/-- At `t₀ ∈ Ioo S T`, single-time parabolic superjets on `Ioc S T` and `Ioo S T` coincide. -/
theorem mem_parabolicSuperjet1_Ioc_iff_Ioo (ht₀ : t₀ ∈ Ioo S T) :
    (a, p, X) ∈ parabolicSuperjet1 Ω (Ioc S T) u x₀ t₀ ↔
      (a, p, X) ∈ parabolicSuperjet1 Ω (Ioo S T) u x₀ t₀ := by
  rw [parabolicSuperjet1_congr_nhds zero_lt_one rfl (Ioc_inter_Iic_eq_Ioo ht₀ 1)]

/-- At `t₀ ∈ Ioo S T`, single-time parabolic subjets on `Ioc S T` and `Ioo S T` coincide. -/
theorem mem_parabolicSubjet1_Ioc_iff_Ioo (ht₀ : t₀ ∈ Ioo S T) :
    (a, p, X) ∈ parabolicSubjet1 Ω (Ioc S T) u x₀ t₀ ↔
      (a, p, X) ∈ parabolicSubjet1 Ω (Ioo S T) u x₀ t₀ := by
  rw [mem_parabolicSubjet1_iff_neg, mem_parabolicSubjet1_iff_neg,
    mem_parabolicSuperjet1_Ioc_iff_Ioo ht₀]

/-- At `t₀ ∈ Ioo S T`, `parabolicSuperjet1Closure` over `Ioc S T` embeds into `Ioo S T`. -/
theorem mem_parabolicSuperjet1Closure_Ioo_of_Ioc (ht₀ : t₀ ∈ Ioo S T)
    (h : (a, p, X) ∈ parabolicSuperjet1Closure Ω (Ioc S T) u x₀ t₀) :
    (a, p, X) ∈ parabolicSuperjet1Closure Ω (Ioo S T) u x₀ t₀ := by
  obtain ⟨hX, xS, tS, aS, pS, XS, hxΩ, htI, htle, hjet, hx, ht, hu, ha, hp, hXl⟩ :=
    mem_parabolicSuperjet1Closure_iff.mp h
  have htIoo : ∀ n, tS n ∈ Ioo S T := fun n ↦ ⟨(htI n).1, (htle n).trans_lt ht₀.2⟩
  exact mem_parabolicSuperjet1Closure_iff.mpr ⟨hX, xS, tS, aS, pS, XS, hxΩ, htIoo, htle,
    fun n ↦ (mem_parabolicSuperjet1_Ioc_iff_Ioo (htIoo n)).mp (hjet n), hx, ht, hu, ha, hp, hXl⟩

/-- At `t₀ ∈ Ioo S T`, `parabolicSubjet1Closure` over `Ioc S T` embeds into `Ioo S T`. -/
theorem mem_parabolicSubjet1Closure_Ioo_of_Ioc (ht₀ : t₀ ∈ Ioo S T)
    (h : (a, p, X) ∈ parabolicSubjet1Closure Ω (Ioc S T) u x₀ t₀) :
    (a, p, X) ∈ parabolicSubjet1Closure Ω (Ioo S T) u x₀ t₀ :=
  mem_parabolicSubjet1Closure_iff_neg.mpr
    (mem_parabolicSuperjet1Closure_Ioo_of_Ioc ht₀ (mem_parabolicSubjet1Closure_iff_neg.mp h))
end IocIooBridge

private lemma inner_toEuclideanCLM_eq_dot (X : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) X v⟫ = u.ofLp ⬝ᵥ (X *ᵥ v.ofLp) := by
  rw [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, PiLp.inner_apply]
  simp [dotProduct, mul_comm]

private lemma inner_toEuclideanCLM_symm {X : Matrix ι ι ℝ} (hX : X.IsSymm)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) X v⟫ = ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) X u, v⟫ := by
  rw [inner_toEuclideanCLM_eq_dot, real_inner_comm, inner_toEuclideanCLM_eq_dot,
    dotProduct_mulVec, ← mulVec_transpose, hX.eq, dotProduct_comm]

private def affQuad (c₀ : ℝ) (p : EuclideanSpace ℝ ι) (X : Matrix ι ι ℝ)
    (x₀ x : EuclideanSpace ℝ ι) : ℝ :=
  c₀ + ⟪p, x - x₀⟫ + (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ (X *ᵥ (x - x₀).ofLp))

private lemma affQuad_props (c₀ : ℝ) (p : EuclideanSpace ℝ ι) {X : Matrix ι ι ℝ} (hX : X.IsSymm)
    (x₀ : EuclideanSpace ℝ ι) : ContDiff ℝ 2 (affQuad c₀ p X x₀) ∧
    (∀ x, ∇ (affQuad c₀ p X x₀) x = p + Matrix.toEuclideanCLM (𝕜 := ℝ) X (x - x₀)) ∧
    (∀ t x, spatialHessianMatrix (fun _ y ↦ affQuad c₀ p X x₀ y) t x = X) := by
  let TX := Matrix.toEuclideanCLM (𝕜 := ℝ) X
  let T : EuclideanSpace ℝ ι →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).toContinuousLinearEquiv.toContinuousLinearMap
      |>.comp TX
  have htd (w v : EuclideanSpace ℝ ι) : (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ ι)).toContinuousLinearEquiv.toContinuousLinearMap w v = ⟪w, v⟫ := rfl
  have haff : affQuad c₀ p X x₀ = fun y ↦ c₀ + ⟪p, y - x₀⟫ + (1 / 2 : ℝ) * ⟪y - x₀, TX (y - x₀)⟫ :=
    funext fun y ↦ by dsimp only [affQuad, TX]; rw [inner_toEuclideanCLM_eq_dot]
  have hfd : ∀ x, HasFDerivAt (affQuad c₀ p X x₀)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (p + TX (x - x₀))) x := fun x ↦ by
    have h1 : HasFDerivAt (fun y ↦ y - x₀) (ContinuousLinearMap.id ℝ _) x :=
      (hasFDerivAt_id x).sub_const x₀
    have hlin : HasFDerivAt (fun y ↦ c₀ + ⟪p, y - x₀⟫)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) p) x :=
      (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) p).hasFDerivAt.comp x
        h1).const_add c₀).congr_fderiv (by ext v; simp)
    have hq : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ⟪y - x₀, TX (y - x₀)⟫)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (TX (x - x₀))) x :=
      ((h1.inner ℝ ((TX.hasFDerivAt.comp x h1).congr_fderiv
        (ContinuousLinearMap.comp_id TX))).const_mul (1 / 2 : ℝ)).congr_fderiv (by
          ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
            ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq, Function.comp_apply,
            smul_eq_mul, InnerProductSpace.toDual_apply_apply]
          rw [inner_toEuclideanCLM_symm hX (x - x₀) v, real_inner_comm (TX (x - x₀)) v]; ring)
    simpa only [← haff, map_add] using hlin.fun_add hq
  refine ⟨haff ▸ (contDiff_const.add (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const))).add
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).inner ℝ
        (TX.contDiff.comp (contDiff_id.sub contDiff_const)))),
    fun x ↦ by simp only [gradient, (hfd x).fderiv, LinearIsometryEquiv.symm_apply_apply]; rfl,
    fun t x ↦ ?_⟩
  have hfeq : fderiv ℝ (affQuad c₀ p X x₀) =
      fun y ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) p + T y - T x₀ := by
    ext y v; rw [(hfd y).fderiv]
    simp only [T, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
      htd, InnerProductSpace.toDual_apply_apply, map_sub, inner_add_left, inner_sub_left]; ring
  ext i j; rw [spatialHessianMatrix_apply, show fderiv ℝ (fderiv ℝ (affQuad c₀ p X x₀)) x = T by
    rw [hfeq]; exact ((T.hasFDerivAt.const_add _).sub_const (T x₀)).fderiv]
  simp only [T, ContinuousLinearMap.comp_apply, htd]
  rw [real_inner_comm, inner_toEuclideanCLM_eq_dot]
  simp [EuclideanSpace.single, PiLp.single_apply, dotProduct, Matrix.mulVec, hX.apply j i]

private lemma norm_sq_eq_dot_one (y : EuclideanSpace ℝ ι) :
    y.ofLp ⬝ᵥ ((1 : Matrix ι ι ℝ) *ᵥ y.ofLp) = ‖y‖ ^ 2 := by
  rw [Matrix.one_mulVec, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [dotProduct, pow_two]

omit [DecidableEq ι] in
private lemma annulus_tube_bound {U : Set (ℝ × EuclideanSpace ℝ ι)} (hU : IsOpen U)
    {W : ℝ → EuclideanSpace ℝ ι → ℝ} (hW : UpperSemicontinuousOn (Function.uncurry W) U)
    {t₀ : ℝ} {x₀ : EuclideanSpace ℝ ι} {δ c m : ℝ}
    (hsub : ∀ y ∈ closedBall x₀ δ \ ball x₀ c, (t₀, y) ∈ U ∧ W t₀ y < -m) :
    ∃ ρ > 0, ∀ t x, |t - t₀| < ρ → x ∈ closedBall x₀ δ \ ball x₀ c → W t x < -m := by
  let K_c := closedBall x₀ δ \ ball x₀ c
  by_cases hne : K_c.Nonempty
  · have hy_open : ∀ y, ∃ ρy > 0, y ∈ K_c → ∀ t x, |t - t₀| < ρy → ‖x - y‖ < ρy → W t x < -m :=
      fun y ↦ by
        by_cases hy : y ∈ K_c
        · have h1 := hW (t₀, y) (hsub y hy).1 (-m) (hsub y hy).2
          rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds (hsub y hy).1)] at h1
          obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff.mp h1
          exact ⟨r, hr, fun _ t x ht hx ↦ hs (y := (t, x))
            (by rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]; exact max_lt ht hx)⟩
        · exact ⟨1, zero_lt_one, fun h ↦ absurd h hy⟩
    choose ρy hρy_pos hρy_prop using hy_open
    obtain ⟨s, hs_sub, hs_cov⟩ := ((isCompact_closedBall x₀ δ).diff isOpen_ball).elim_nhds_subcover
      (fun y ↦ ball y (ρy y)) (fun y _ ↦ ball_mem_nhds y (hρy_pos y))
    obtain ⟨_, hy'₀, _⟩ := mem_iUnion₂.mp (hs_cov hne.some_mem)
    refine ⟨s.inf' ⟨_, hy'₀⟩ ρy, (Finset.lt_inf'_iff _).mpr fun y _ ↦ hρy_pos y, fun t x ht hxK ↦
      let ⟨y, hys, hyb⟩ := mem_iUnion₂.mp (hs_cov hxK)
      hρy_prop y (hs_sub y hys) t x (ht.trans_le (Finset.inf'_le ρy hys))
        (by simpa [mem_ball, dist_eq_norm] using hyb)⟩
  · exact ⟨1, zero_lt_one, fun _ _ _ hx ↦ absurd ⟨_, hx⟩ hne⟩

private lemma exists_near_of_mem_parabolicSuperjet1_twoSided
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) {S T : ℝ}
    {L : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hu_usc : UpperSemicontinuousOn (Function.uncurry u) (Ioo S T ×ˢ Ω))
    (hu_sub : IsTwoSidedParabolicSubsolutionOn (Ioo S T ×ˢ Ω) L u) {t₀ : ℝ}
    {x₀ p : EuclideanSpace ℝ ι} {a : ℝ} {X : Matrix ι ι ℝ} (ht₀ : t₀ ∈ Ioo S T) (hx₀ : x₀ ∈ Ω)
    (hjet : (a, p, X) ∈ parabolicSuperjet1 Ω (Ioo S T) (fun x t ↦ u t x) x₀ t₀)
    {η : ℝ} (hη : 0 < η) :
    ∃ (t' : ℝ) (x' : EuclideanSpace ℝ ι) (a' : ℝ) (p' : EuclideanSpace ℝ ι) (X' : Matrix ι ι ℝ),
      (t', x') ∈ Ioo S T ×ˢ Ω ∧ |t' - t₀| < η ∧ ‖x' - x₀‖ < η ∧ |u t' x' - u t₀ x₀| < η ∧
      |a' - a| < η ∧ ‖p' - p‖ < η ∧ (∀ i j, |X' i j - X i j| < η) ∧
      a' + L t' x' (u t' x') p' X' ≤ 0 := by
  have hX := (mem_parabolicSuperjet1_iff.mp hjet).1
  set ε : ℝ := min (η / 4) 1; have hε : 0 < ε := lt_min (by positivity) zero_lt_one
  obtain ⟨δ₀, hδ₀, hquad⟩ := (mem_parabolicSuperjet1_iff.mp hjet).2 (ε / 2) (half_pos hε)
  set X' : Matrix ι ι ℝ := X + (2 * ε) • 1
  have hX'_symm : X'.IsSymm := hX.add (Matrix.isSymm_one.smul _)
  let Q : ℝ → EuclideanSpace ℝ ι → ℝ := fun t x ↦ a * (t - t₀) + affQuad (u t₀ x₀) p X x₀ x
  have hQ_cont : Continuous (Function.uncurry Q) := (continuous_const.mul
    (continuous_fst.sub continuous_const)).add ((affQuad_props (u t₀ x₀) p hX x₀).1.continuous.comp
      continuous_snd)
  obtain ⟨ρ, hρ, hρ_prop⟩ : ∃ ρ > 0, ∀ q ∈ ball (t₀, x₀) ρ,
      q ∈ Ioo S T ×ˢ Ω ∧ u q.1 q.2 < u t₀ x₀ + η ∧ |Q q.1 q.2 - u t₀ x₀| < η / 3 := by
    have hmem : Ioo S T ×ˢ Ω ∈ 𝓝 (t₀, x₀) := (isOpen_Ioo.prod hΩ).mem_nhds ⟨ht₀, hx₀⟩
    have h2 := hu_usc (t₀, x₀) ⟨ht₀, hx₀⟩ (u t₀ x₀ + η) (lt_add_of_pos_right _ hη)
    rw [nhdsWithin_eq_nhds.mpr hmem] at h2
    have h3 : ∀ᶠ q in 𝓝 (t₀, x₀), |Q q.1 q.2 - u t₀ x₀| < η / 3 := by
      simpa [Function.uncurry, Real.dist_eq, show Q t₀ x₀ = u t₀ x₀ by simp [Q, affQuad]] using
        Metric.tendsto_nhds.mp (hQ_cont.continuousAt (x := (t₀, x₀))).tendsto
          (η / 3) (by positivity)
    exact Metric.mem_nhds_iff.mp (Filter.inter_mem hmem (h2.and h3))
  let TX' := Matrix.toEuclideanCLM (𝕜 := ℝ) X'
  obtain ⟨δ_p, hδ_p, hXp_lt⟩ : ∃ δ_p > 0, ∀ y, ‖y - x₀‖ < δ_p → ‖TX' (y - x₀)‖ < η :=
    ⟨η / (‖TX'‖ + 1), div_pos hη (by positivity), fun y hy ↦ (TX'.le_opNorm _).trans_lt
      ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt
        ((lt_div_iff₀' (by positivity : 0 < ‖TX'‖ + 1)).mp hy))⟩
  set δ : ℝ := min (min (δ₀ / 2) (ρ / 2)) (min (η / (3 * ε + 1)) δ_p)
  have hδ : 0 < δ :=
    lt_min (lt_min (half_pos hδ₀) (half_pos hρ)) (lt_min (div_pos hη (by positivity)) hδ_p)
  have hδ_lt_δ₀ : δ < δ₀ := (min_le_of_left_le (min_le_left _ _)).trans_lt (half_lt_self hδ₀)
  have hδ_lt_ρ : δ < ρ := (min_le_of_left_le (min_le_right _ _)).trans_lt (half_lt_self hρ)
  have hδ_le_ηε : δ ≤ η / (3 * ε + 1) := min_le_of_right_le (min_le_left _ _)
  set c : ℝ := δ / 2; have hc : 0 < c := half_pos hδ; have hc_lt_δ : c < δ := half_lt_self hδ
  let G : ℝ × EuclideanSpace ℝ ι → ℝ := fun q ↦ Q q.1 q.2 + ε * ((t₀ - q.1) + ‖q.2 - x₀‖ ^ 2)
  let W : ℝ → EuclideanSpace ℝ ι → ℝ := fun t x ↦ u t x - G (t, x)
  have hG_cont : Continuous G := hQ_cont.add (continuous_const.mul
    ((continuous_const.sub continuous_fst).add ((continuous_snd.sub continuous_const).norm.pow 2)))
  have hW_eq : Function.uncurry W = fun q ↦ u q.1 q.2 - G q := rfl
  obtain ⟨ρ_tube, hρ_tube, htube_prop⟩ := annulus_tube_bound (isOpen_Ioo.prod hΩ)
    (hW_eq ▸ uscOn_sub_cont hu_usc hG_cont.continuousOn) (t₀ := t₀) (x₀ := x₀) (δ := δ) (c := c)
    (m := (ε / 4) * c ^ 2) fun y hy ↦ by
      have hdy : (t₀, y) ∈ ball (t₀, x₀) ρ := Metric.mem_ball.mpr
        (by simpa [Prod.dist_eq, dist_eq_norm] using (mem_closedBall.mp hy.1).trans_lt hδ_lt_ρ)
      have hy_c : c ≤ ‖y - x₀‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hy.2
      have hq := hquad y (hρ_prop _ hdy).1.2 t₀ ht₀ le_rfl
        ((mem_closedBall.mp hy.1).trans_lt hδ_lt_δ₀) (by simpa using hδ₀)
      have h1 : W t₀ y ≤ -(ε / 2) * ‖y - x₀‖ ^ 2 := by
        simp only [W, G, Q, affQuad, sub_self, mul_zero, add_zero, zero_add] at hq ⊢; linarith
      exact ⟨(hρ_prop _ hdy).1,
        by nlinarith only [h1, sq_le_sq' (by linarith) hy_c, sq_pos_of_pos hc, hε]⟩
  set r : ℝ := min (ρ_tube / 2) (min (min c ((ε / 2) * c)) (min ((ε / 4) * c ^ 2) (η / 3)))
  have hr : 0 < r := lt_min (half_pos hρ_tube) (lt_min (lt_min hc (mul_pos (half_pos hε) hc))
    (lt_min (mul_pos (by positivity) (sq_pos_of_pos hc)) (by positivity)))
  have hr_le_c : r ≤ c := (min_le_right _ _).trans (min_le_of_left_le (min_le_left _ _))
  have hr_le_εc : r ≤ (ε / 2) * c := (min_le_right _ _).trans (min_le_of_left_le (min_le_right _ _))
  have hr_le_εc2 : r ≤ (ε / 4) * c ^ 2 :=
    (min_le_right _ _).trans (min_le_of_right_le (min_le_left _ _))
  have hr_le_η3 : r ≤ η / 3 := (min_le_right _ _).trans (min_le_of_right_le (min_le_right _ _))
  set σ : ℝ := min (r / 2) (r ^ 2 / (2 * η + r + 1))
  have hσ : 0 < σ := lt_min (half_pos hr) (div_pos (sq_pos_of_pos hr) (by positivity))
  have hσ_le : σ ≤ r / 2 := min_le_left _ _
  let a_fn : ℝ → ℝ := fun t ↦ a * (t - t₀) + ε * (t₀ - t) + r ^ 2 / (t₀ + r - t)
  let ψ : EuclideanSpace ℝ ι → ℝ := affQuad (u t₀ x₀) p X' x₀
  let Ψ : ℝ → EuclideanSpace ℝ ι → ℝ := fun t x ↦ a_fn t + ψ x
  have hΨ_eq : ∀ t x, Ψ t x = G (t, x) + r ^ 2 / (t₀ + r - t) := fun t x ↦ by
    simp only [Ψ, a_fn, ψ, G, Q, affQuad, X', Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, norm_sq_eq_dot_one]; ring
  let K : Set (ℝ × EuclideanSpace ℝ ι) := Icc (t₀ - δ) (t₀ + r - σ) ×ˢ closedBall x₀ δ
  have hK_ball : ∀ q ∈ K, q ∈ ball (t₀, x₀) ρ := fun q hq ↦ Metric.mem_ball.mpr <| by
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
    exact max_lt (abs_lt.mpr ⟨by linarith [hq.1.1], by linarith [hq.1.2, hr_le_c, hc_lt_δ]⟩)
      ((mem_closedBall.mp hq.2).trans_lt hδ_lt_ρ)
  have hK_sub : K ⊆ Ioo S T ×ˢ Ω := fun q hq ↦ (hρ_prop q (hK_ball q hq)).1
  have hΨ_cont : ContinuousOn (Function.uncurry Ψ) K :=
    (show Function.uncurry Ψ = fun q ↦ G q + r ^ 2 / (t₀ + r - q.1) from
      funext fun q ↦ hΨ_eq q.1 q.2) ▸ ((hG_cont.continuousOn.mono (subset_univ _)).add
        (continuousOn_const.div (continuous_const.sub continuous_fst).continuousOn
          fun _ hq ↦ sub_ne_zero.mpr (by linarith [hq.1.2])))
  have hK_ne : K.Nonempty :=
    ⟨(t₀, x₀), ⟨⟨by linarith, by linarith [hσ_le]⟩, mem_closedBall_self hδ.le⟩⟩
  obtain ⟨qM, hqMK, hqMmax⟩ := (uscOn_sub_cont (hu_usc.mono hK_sub) hΨ_cont).exists_isMaxOn
    hK_ne (isCompact_Icc.prod (isCompact_closedBall x₀ δ))
  have h_ge_neg_r : -r ≤ u qM.1 qM.2 - Ψ qM.1 qM.2 := (show u t₀ x₀ - Ψ t₀ x₀ = -r by
    rw [hΨ_eq]; simp only [G, Q, affQuad, sub_self, mul_zero, add_zero, norm_zero,
      add_sub_cancel_left, inner_zero_right, WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero,
      sq, mul_div_cancel_right₀ _ hr.ne']; ring) ▸
    @hqMmax (t₀, x₀) ⟨⟨by linarith, by linarith [hσ_le]⟩, mem_closedBall_self hδ.le⟩
  have htM_lt_top : qM.1 < t₀ + r - σ := lt_of_le_of_ne hqMK.1.2 fun htop ↦ by
    have hprop := hρ_prop qM (hK_ball qM hqMK)
    have hdiv : 2 * η + r + 1 ≤ r ^ 2 / σ := (le_div_iff₀ hσ).mpr
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity : 0 ≤ 2 * η + r + 1)).trans_eq
        (mul_div_cancel₀ _ (by positivity)))
    have hsing : r ^ 2 / (t₀ + r - qM.1) = r ^ 2 / σ := by rw [htop]; ring_nf
    have hε_lb : -r ≤ ε * ((t₀ - qM.1) + ‖qM.2 - x₀‖ ^ 2) := by
      have h1 : -r ≤ t₀ - qM.1 := by linarith [hqMK.1.2]
      nlinarith only [h1, hr, hε, min_le_right (η / 4) 1, sq_nonneg ‖qM.2 - x₀‖]
    rw [hΨ_eq] at h_ge_neg_r; dsimp only [G] at h_ge_neg_r
    linarith [hprop.2.1, (abs_lt.mp hprop.2.2).1, hr_le_η3]
  have hsing_nonneg : 0 ≤ r ^ 2 / (t₀ + r - qM.1) := div_nonneg (sq_nonneg r) (by linarith [hσ])
  have h_loc : |qM.1 - t₀| ≤ c ∧ ‖qM.2 - x₀‖ < c := by
    rcases le_or_gt qM.1 t₀ with hle | hlt
    · have hq := hquad qM.2 (hK_sub hqMK).2 qM.1 (hK_sub hqMK).1 hle
        ((mem_closedBall.mp hqMK.2).trans_lt hδ_lt_δ₀) (by linarith [hqMK.1.1])
      have hsum : (ε / 2) * ((t₀ - qM.1) + ‖qM.2 - x₀‖ ^ 2) ≤ r := by
        rw [hΨ_eq] at h_ge_neg_r; simp only [G, Q, affQuad] at h_ge_neg_r hq; linarith
      have ht_le : t₀ - qM.1 ≤ c := le_of_mul_le_mul_left
        (by nlinarith only [hsum, hr_le_εc, hε, sq_nonneg ‖qM.2 - x₀‖]) (half_pos hε)
      have h2 : ‖qM.2 - x₀‖ ^ 2 < c ^ 2 :=
        by nlinarith only [hsum, hr_le_εc2, hε, sub_nonneg.mpr hle, sq_pos_of_pos hc]
      exact ⟨by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; exact ht_le,
        by nlinarith only [h2, norm_nonneg (qM.2 - x₀), hc]⟩
    · have ht_lt : |qM.1 - t₀| < r := by rw [abs_of_pos (sub_pos.mpr hlt)]; linarith
      refine ⟨ht_lt.le.trans hr_le_c, by_contra fun hge ↦ ?_⟩
      have htb := htube_prop qM.1 qM.2
        (ht_lt.trans ((min_le_left _ _).trans_lt (half_lt_self hρ_tube)))
        ⟨hqMK.2, fun hb ↦ hge (by simpa [mem_ball, dist_eq_norm] using hb)⟩
      have hWeq : W qM.1 qM.2 - r ^ 2 / (t₀ + r - qM.1) = u qM.1 qM.2 - Ψ qM.1 qM.2 := by
        rw [hΨ_eq]; dsimp only [W]; ring
      linarith
  have hu_near : |u qM.1 qM.2 - u t₀ x₀| < η := by
    have hprop := hρ_prop qM (hK_ball qM hqMK)
    have h1 : ε * (η / (3 * ε + 1)) < η / 3 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hε, hη]
    have hεt_bd : |ε * (t₀ - qM.1)| < η / 3 := by
      rw [abs_mul, abs_of_pos hε, abs_sub_comm]
      exact ((mul_lt_mul_of_pos_left (h_loc.1.trans_lt hc_lt_δ) hε).trans_le
        (mul_le_mul_of_nonneg_left hδ_le_ηε hε.le)).trans h1
    rw [hΨ_eq] at h_ge_neg_r; dsimp only [G] at h_ge_neg_r
    exact abs_lt.mpr ⟨by nlinarith only [h_ge_neg_r, hε, sq_nonneg ‖qM.2 - x₀‖, hsing_nonneg,
      (abs_lt.mp hprop.2.2).1, (abs_lt.mp hεt_bd).1, hr_le_η3], by linarith [hprop.2.1]⟩
  obtain ⟨hψ_cd, hψ_grad, hψ_hess⟩ := affQuad_props (u t₀ x₀) p hX'_symm x₀
  have ha_cd : ContDiffOn ℝ 1 a_fn (Iio (t₀ + r)) :=
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add
      (contDiff_const.mul (contDiff_const.sub contDiff_id))).contDiffOn.add
        (contDiffOn_const.div (contDiff_const.sub contDiff_id).contDiffOn fun _ ht ↦
          (sub_pos.mpr (mem_Iio.mp ht)).ne')
  have hΨ_c12 : IsParabolicC12At Ψ qM.1 qM.2 := isParabolicC12At_of_time_add_spatial isOpen_Iio
    isOpen_univ ha_cd hψ_cd.contDiffOn (mem_Iio.mpr (by linarith [htM_lt_top, hσ])) trivial
  have hΨ_max : IsLocalMaxOn (fun q ↦ u q.1 q.2 - Ψ q.1 q.2) (Ioo S T ×ˢ Ω) qM := by
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
    filter_upwards [((isOpen_Ioo (a := t₀ - δ) (b := t₀ + r - σ)).prod
      (isOpen_ball (x := x₀) (ε := δ))).mem_nhds ⟨⟨by linarith [(abs_le.mp h_loc.1).1],
      htM_lt_top⟩, mem_ball.mpr (by rw [dist_eq_norm]; exact h_loc.2.trans hc_lt_δ)⟩] with q hq _
    exact hqMmax ⟨⟨hq.1.1.le, hq.1.2.le⟩, ball_subset_closedBall hq.2⟩
  have hf_deriv : deriv (fun s ↦ Ψ s qM.2) qM.1 = (a - ε) + r ^ 2 / (t₀ + r - qM.1) ^ 2 :=
    (((((hasDerivAt_id' qM.1).sub_const t₀).const_mul a).fun_add
      (((hasDerivAt_const qM.1 t₀).fun_sub (hasDerivAt_id' qM.1)).const_mul ε)).congr_deriv
        (by ring)).fun_add ((((hasDerivAt_const qM.1 (r ^ 2)).fun_div
          ((hasDerivAt_const qM.1 (t₀ + r)).fun_sub (hasDerivAt_id' qM.1))
          (by linarith [htM_lt_top, hσ])).congr_deriv (by ring))) |>.add_const (ψ qM.2) |>.deriv
  have hfd_Ψ : fderiv ℝ (Ψ qM.1) = fderiv ℝ ψ := funext fun y ↦
    (((hψ_cd.contDiffAt.differentiableAt two_ne_zero).hasFDerivAt).const_add (a_fn qM.1)).fderiv
  have hsub_at := hu_sub (hK_sub hqMK) hΨ_c12 hΨ_max
  rw [hf_deriv, show ∇ (Ψ qM.1) qM.2 = p + TX' (qM.2 - x₀) by
      simpa only [gradient, hfd_Ψ] using hψ_grad qM.2,
    show spatialHessianMatrix Ψ qM.1 qM.2 = X' by
      rw [← hψ_hess qM.1 qM.2]; ext i j; simp only [spatialHessianMatrix_apply, hfd_Ψ]; rfl]
    at hsub_at
  refine ⟨qM.1, qM.2, a - ε, p + TX' (qM.2 - x₀), X', hK_sub hqMK,
    (h_loc.1.trans_lt hc_lt_δ).trans_le (hδ_le_ηε.trans (div_le_self hη.le (by linarith))),
    (h_loc.2.trans hc_lt_δ).trans_le (hδ_le_ηε.trans (div_le_self hη.le (by linarith))),
    hu_near, by simpa [sub_sub_cancel_left, abs_neg, abs_of_pos hε] using
      (show ε < η by linarith [min_le_left (η / 4) 1]),
    by simpa using hXp_lt qM.2 ((h_loc.2.trans hc_lt_δ).trans_le
      (min_le_of_right_le (min_le_right _ _))),
    fun i j ↦ ?_, by linarith [div_nonneg (sq_nonneg r) (sq_nonneg (t₀ + r - qM.1))]⟩
  by_cases hij : i = j
  · subst hij; simpa [X', abs_of_pos (by positivity : 0 < 2 * ε)] using
      (show 2 * ε < η by linarith [min_le_left (η / 4) 1])
  · simpa [X', hij] using hη

/-- Ishii barrier bridge from two-sided parabolic viscosity subsolutions on `Ioo S T ×ˢ Ω` to the
one-sided parabolic superjet closure `parabolicSuperjet1Closure Ω (Ioo S T)`. -/
theorem le_zero_of_mem_parabolicSuperjet1Closure_twoSided
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) {S T : ℝ}
    {L : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hu_usc : UpperSemicontinuousOn (Function.uncurry u) (Ioo S T ×ˢ Ω))
    (hu_sub : IsTwoSidedParabolicSubsolutionOn (Ioo S T ×ˢ Ω) L u)
    {t₀ : ℝ} {x₀ p : EuclideanSpace ℝ ι} {a : ℝ} {X : Matrix ι ι ℝ}
    (hL : LowerSemicontinuousAt (fun z : ℝ × EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι ×
      Matrix ι ι ℝ ↦ L z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) (t₀, x₀, u t₀ x₀, p, X))
    (hjet : (a, p, X) ∈ parabolicSuperjet1Closure Ω (Ioo S T) (fun x t ↦ u t x) x₀ t₀) :
    a + L t₀ x₀ (u t₀ x₀) p X ≤ 0 := by
  obtain ⟨_, xSeq, tSeq, aSeq, pSeq, XSeq, hxΩ, htI, _, hjetS, hx, ht, hu, ha, hp, hXl⟩ :=
    mem_parabolicSuperjet1Closure_iff.mp hjet
  choose t' x' a' p' X' _ ht_d hx_d hu_d ha_d hp_d hX_d hle using fun n : ℕ ↦
    exists_near_of_mem_parabolicSuperjet1_twoSided hΩ hu_usc hu_sub (htI n) (hxΩ n) (hjetS n)
      (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)
  have hX_lim : Tendsto X' atTop (𝓝 X) := tendsto_pi_nhds.mpr fun i ↦
    tendsto_pi_nhds.mpr fun j ↦ tendsto_of_dist_lt_inv'
      ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hXl) i)) j) (fun n ↦ hX_d n i j)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hz := (tendsto_of_dist_lt_inv' ht ht_d).prodMk_nhds
    ((tendsto_of_dist_lt_inv' hx fun n ↦ by simpa [dist_eq_norm] using hx_d n).prodMk_nhds
      ((tendsto_of_dist_lt_inv' hu hu_d).prodMk_nhds
        ((tendsto_of_dist_lt_inv' hp fun n ↦ by simpa [dist_eq_norm] using hp_d n).prodMk_nhds
          hX_lim)))
  obtain ⟨n, hLn, han⟩ := ((hz.eventually (hL (L t₀ x₀ (u t₀ x₀) p X - ε / 2)
    (by linarith))).and ((tendsto_of_dist_lt_inv' ha ha_d).eventually
      (Ioo_mem_nhds (by linarith : a - ε / 2 < a) (by linarith : a < a + ε / 2)))).exists
  linarith [hle n, hLn, han.1]

/-- Corollary of `le_zero_of_mem_parabolicSuperjet1Closure_twoSided` for `Ioc S T`. -/
theorem le_zero_of_mem_parabolicSuperjet1Closure_twoSided_of_Ioc
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) {S T : ℝ}
    {L : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hu_usc : UpperSemicontinuousOn (Function.uncurry u) (Ioo S T ×ˢ Ω))
    (hu_sub : IsTwoSidedParabolicSubsolutionOn (Ioo S T ×ˢ Ω) L u)
    {t₀ : ℝ} {x₀ p : EuclideanSpace ℝ ι} {a : ℝ} {X : Matrix ι ι ℝ} (ht₀ : t₀ ∈ Ioo S T)
    (hL : LowerSemicontinuousAt (fun z : ℝ × EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι ×
      Matrix ι ι ℝ ↦ L z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) (t₀, x₀, u t₀ x₀, p, X))
    (hjet : (a, p, X) ∈ parabolicSuperjet1Closure Ω (Ioc S T) (fun x t ↦ u t x) x₀ t₀) :
    a + L t₀ x₀ (u t₀ x₀) p X ≤ 0 :=
  le_zero_of_mem_parabolicSuperjet1Closure_twoSided hΩ hu_usc hu_sub hL
    (mem_parabolicSuperjet1Closure_Ioo_of_Ioc ht₀ hjet)

/-- Dual Ishii barrier bridge from two-sided parabolic viscosity supersolutions on `Ioo S T ×ˢ Ω`
to `parabolicSubjet1Closure Ω (Ioo S T)`. -/
theorem zero_le_of_mem_parabolicSubjet1Closure_twoSided
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) {S T : ℝ}
    {L : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hu_lsc : LowerSemicontinuousOn (Function.uncurry u) (Ioo S T ×ˢ Ω))
    (hu_sup : IsTwoSidedParabolicSupersolutionOn (Ioo S T ×ˢ Ω) L u)
    {t₀ : ℝ} {x₀ p : EuclideanSpace ℝ ι} {a : ℝ} {X : Matrix ι ι ℝ}
    (hL : UpperSemicontinuousAt (fun z : ℝ × EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι ×
      Matrix ι ι ℝ ↦ L z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) (t₀, x₀, u t₀ x₀, p, X))
    (hjet : (a, p, X) ∈ parabolicSubjet1Closure Ω (Ioo S T) (fun x t ↦ u t x) x₀ t₀) :
    0 ≤ a + L t₀ x₀ (u t₀ x₀) p X := by
  let g : (ℝ × EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι × Matrix ι ι ℝ) →
      (ℝ × EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
    fun z ↦ (z.1, z.2.1, -z.2.2.1, -z.2.2.2.1, -z.2.2.2.2)
  have hLg := ((show g (t₀, x₀, -u t₀ x₀, -p, -X) = (t₀, x₀, u t₀ x₀, p, X) by
    simp [g]) ▸ hL).comp (by fun_prop : Continuous g).continuousAt
  have hle := le_zero_of_mem_parabolicSuperjet1Closure_twoSided (u := fun t x ↦ -u t x)
    hΩ hu_lsc.neg (isTwoSidedParabolicSupersolutionOn_iff_neg.mp hu_sup) hLg.neg
    (mem_parabolicSubjet1Closure_iff_neg.mp hjet)
  simp only [neg_neg] at hle; linarith

/-- Dual corollary of `zero_le_of_mem_parabolicSubjet1Closure_twoSided` for `Ioc S T`. -/
theorem zero_le_of_mem_parabolicSubjet1Closure_twoSided_of_Ioc
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) {S T : ℝ}
    {L : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hu_lsc : LowerSemicontinuousOn (Function.uncurry u) (Ioo S T ×ˢ Ω))
    (hu_sup : IsTwoSidedParabolicSupersolutionOn (Ioo S T ×ˢ Ω) L u)
    {t₀ : ℝ} {x₀ p : EuclideanSpace ℝ ι} {a : ℝ} {X : Matrix ι ι ℝ} (ht₀ : t₀ ∈ Ioo S T)
    (hL : UpperSemicontinuousAt (fun z : ℝ × EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι ×
      Matrix ι ι ℝ ↦ L z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) (t₀, x₀, u t₀ x₀, p, X))
    (hjet : (a, p, X) ∈ parabolicSubjet1Closure Ω (Ioc S T) (fun x t ↦ u t x) x₀ t₀) :
    0 ≤ a + L t₀ x₀ (u t₀ x₀) p X :=
  zero_le_of_mem_parabolicSubjet1Closure_twoSided hΩ hu_lsc hu_sup hL
    (mem_parabolicSubjet1Closure_Ioo_of_Ioc ht₀ hjet)

end OpenTimeBridge

/-! ### Part 4: Perron Closure Stability on `uscEnvelope` -/

section PerronClosure
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private lemma isLocallyBoundedOn_sSup_of_bounds {D : Set (ℝ × EuclideanSpace ℝ ι)}
    {ℱ : Set (ℝ → EuclideanSpace ℝ ι → ℝ)} (hℱ : ℱ.Nonempty) {m M : ℝ}
    (hm : ∀ z ∈ ℱ, ∀ q ∈ D, m ≤ z q.1 q.2) (hM : ∀ z ∈ ℱ, ∀ q ∈ D, z q.1 q.2 ≤ M) :
    IsLocallyBoundedOn
      (fun q ↦ sSup ((fun z : ℝ → EuclideanSpace ℝ ι → ℝ ↦ z q.1 q.2) '' ℱ)) D :=
  have ⟨z₀, hz₀⟩ := hℱ
  isLocallyBoundedOn_of_bddBelow_of_bddAbove
    ⟨m, fun _ ⟨q, hq, hE⟩ ↦ hE ▸ (hm z₀ hz₀ q hq).trans
      (le_csSup ⟨M, fun _ ⟨z, hz, hzE⟩ ↦ hzE ▸ hM z hz q hq⟩ ⟨z₀, hz₀, rfl⟩)⟩
    ⟨M, fun _ ⟨q, hq, hE⟩ ↦ hE ▸ csSup_le ⟨z₀ q.1 q.2, ⟨z₀, hz₀, rfl⟩⟩
      fun _ ⟨z, hz, hzE⟩ ↦ hzE ▸ hM z hz q hq⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The upper semicontinuous envelope of the pointwise supremum of a uniformly bounded nonempty
family on `D` is upper semicontinuous on `D`. -/
theorem upperSemicontinuousOn_uscEnvelope_sup {D : Set (ℝ × EuclideanSpace ℝ ι)}
    {ℱ : Set (ℝ → EuclideanSpace ℝ ι → ℝ)} (hℱ : ℱ.Nonempty) {m M : ℝ}
    (hm : ∀ z ∈ ℱ, ∀ q ∈ D, m ≤ z q.1 q.2) (hM : ∀ z ∈ ℱ, ∀ q ∈ D, z q.1 q.2 ≤ M) :
    UpperSemicontinuousOn (uscEnvelope D
      (fun q ↦ sSup ((fun z : ℝ → EuclideanSpace ℝ ι → ℝ ↦ z q.1 q.2) '' ℱ))) D :=
  upperSemicontinuousOn_uscEnvelope (isLocallyBoundedOn_sSup_of_bounds hℱ hm hM)

/-- Perron closure stability: the upper semicontinuous envelope of the pointwise supremum of a
nonempty uniformly bounded family of USC two-sided subsolutions on an open set `D` is a two-sided
subsolution on `D` whenever `L` is jointly LSC on `D ×ˢ Set.univ`. -/
theorem isTwoSidedParabolicSubsolutionOn_uscEnvelope_sup {D : Set (ℝ × EuclideanSpace ℝ ι)}
    (hD : IsOpen D) {ℱ : Set (ℝ → EuclideanSpace ℝ ι → ℝ)} (hℱ : ℱ.Nonempty) {m M : ℝ}
    (hm : ∀ z ∈ ℱ, ∀ q ∈ D, m ≤ z q.1 q.2) (hM : ∀ z ∈ ℱ, ∀ q ∈ D, z q.1 q.2 ≤ M)
    (hz_usc : ∀ z ∈ ℱ, UpperSemicontinuousOn (Function.uncurry z) D)
    {L : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    (hz_sub : ∀ z ∈ ℱ, IsTwoSidedParabolicSubsolutionOn D L z)
    (hL : LowerSemicontinuousOn (fun q : (ℝ × EuclideanSpace ℝ ι) × ℝ × EuclideanSpace ℝ ι ×
      Matrix ι ι ℝ ↦ L q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2) (D ×ˢ Set.univ)) :
    IsTwoSidedParabolicSubsolutionOn D L (fun t x ↦ uscEnvelope D
      (fun q ↦ sSup ((fun z : ℝ → EuclideanSpace ℝ ι → ℝ ↦ z q.1 q.2) '' ℱ)) (t, x)) := by
  let Z : ℝ × EuclideanSpace ℝ ι → ℝ := fun q ↦
    sSup ((fun z : ℝ → EuclideanSpace ℝ ι → ℝ ↦ z q.1 q.2) '' ℱ)
  let Z_env : ℝ → EuclideanSpace ℝ ι → ℝ := fun t x ↦ uscEnvelope D Z (t, x)
  change IsTwoSidedParabolicSubsolutionOn D L Z_env
  have ⟨z₀, hz₀⟩ := hℱ; have hZ_lb := isLocallyBoundedOn_sSup_of_bounds hℱ hm hM
  have hZ_bdd_pt : ∀ q ∈ D, BddAbove ((fun z : ℝ → EuclideanSpace ℝ ι → ℝ ↦ z q.1 q.2) '' ℱ) :=
    fun q hq ↦ ⟨M, fun _ ⟨z, hz, hzE⟩ ↦ hzE ▸ hM z hz q hq⟩
  have hZ_bdd : BddAbove (Z '' D) := ⟨M, fun _ ⟨q, hq, hE⟩ ↦
    hE ▸ csSup_le ⟨z₀ q.1 q.2, ⟨z₀, hz₀, rfl⟩⟩ fun _ ⟨z, hz, hzE⟩ ↦ hzE ▸ hM z hz q hq⟩
  intro t₀ x₀ htx₀ φ hφ hmax
  let bump : ℝ → EuclideanSpace ℝ ι → ℝ := fun t x ↦ (t - t₀) ^ 2 + (‖x - x₀‖ ^ 2) ^ 2
  let φt : ℝ → EuclideanSpace ℝ ι → ℝ := fun t x ↦ φ t x + bump t x
  obtain ⟨U_φt, hU_open, hU_mem, hU_c12⟩ := isParabolicC12At_add hφ
    (isParabolicC12At_of_contDiffAt (φ := bump) (((contDiff_fst.sub contDiff_const).pow 2).add
      (((contDiff_snd.sub contDiff_const).norm_sq ℝ).pow 2)).contDiffAt)
  rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem (hD.mem_nhds htx₀) (hU_open.mem_nhds hU_mem)) hmax)
  set ρ : ℝ := δ / 2; have hρ : 0 < ρ := half_pos hδ
  let K : Set (ℝ × EuclideanSpace ℝ ι) := closedBall (t₀, x₀) ρ
  have hK_sub : K ⊆ D ∩ U_φt := fun _ hq ↦
    (hδ_sub ((mem_closedBall.mp hq).trans_lt (half_lt_self hδ))).1
  have hK_max : ∀ q ∈ K, Z_env q.1 q.2 - φ q.1 q.2 ≤ Z_env t₀ x₀ - φ t₀ x₀ := fun q hq ↦
    (hδ_sub ((mem_closedBall.mp hq).trans_lt (half_lt_self hδ))).2 (hK_sub hq).1
  have hqk_ex : ∀ k : ℕ, ∃ q ∈ ball (t₀, x₀) (min (ρ / 2) ((k : ℝ) + 1)⁻¹) ∩ D,
      ∃ z ∈ ℱ, Z_env t₀ x₀ - ((k : ℝ) + 1)⁻¹ < z q.1 q.2 := fun k ↦ by
    have hrk : 0 < min (ρ / 2) ((k : ℝ) + 1)⁻¹ := lt_min (half_pos hρ) (by positivity)
    obtain ⟨_, ⟨q, hq_m, rfl⟩, hq_lt⟩ := (lt_csSup_iff (hZ_bdd.mono (image_mono inter_subset_right))
      ⟨Z (t₀, x₀), ⟨(t₀, x₀), ⟨mem_ball_self hrk, htx₀⟩, rfl⟩⟩).mp ((sub_lt_self (Z_env t₀ x₀)
        (inv_pos.mpr (by positivity : (0 : ℝ) < k + 1))).trans_le (uscEnvelope_le_sSup htx₀
          ⟨isOpen_ball, mem_ball_self hrk, hZ_bdd.mono (image_mono inter_subset_right)⟩))
    obtain ⟨_, ⟨z, hz, rfl⟩, hzr⟩ := (lt_csSup_iff (hZ_bdd_pt q hq_m.2)
      ⟨z₀ q.1 q.2, ⟨z₀, hz₀, rfl⟩⟩).mp hq_lt
    exact ⟨q, hq_m, z, hz, hzr⟩
  choose qk hqk_mem zk hzk_F hzk_lb using hqk_ex
  choose pk hpk_K hpk_max using fun k : ℕ ↦ (uscOn_sub_cont ((hz_usc (zk k) (hzk_F k)).mono
    fun _ hq ↦ (hK_sub hq).1) (hU_c12.1.mono fun _ hq ↦ (hK_sub hq).2)).exists_isMaxOn
    ⟨(t₀, x₀), mem_closedBall_self hρ.le⟩ (isCompact_closedBall (t₀, x₀) ρ)
  have hZ_le : ∀ k, zk k (pk k).1 (pk k).2 ≤ Z_env (pk k).1 (pk k).2 := fun k ↦
    (le_csSup (hZ_bdd_pt (pk k) (hK_sub (hpk_K k)).1) ⟨zk k, hzk_F k, rfl⟩).trans
      (le_uscEnvelope hZ_lb (hK_sub (hpk_K k)).1)
  have hqk_K : ∀ k, qk k ∈ K := fun k ↦ ball_subset_closedBall
    ((mem_ball.mp (hqk_mem k).1).trans_le ((min_le_left _ _).trans (half_le_self hρ.le)))
  have hqk_lim : Tendsto qk atTop (𝓝 (t₀, x₀)) := Metric.tendsto_nhds.mpr fun ε hε ↦
    (Metric.tendsto_nhds.mp tendsto_inv_add_one ε hε).mono fun k hk ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)] at hk
      exact (mem_ball.mp (hqk_mem k).1).trans_le ((min_le_right _ _).trans hk.le)
  have hφt_lim : Tendsto (fun q : ℝ × EuclideanSpace ℝ ι ↦ φt q.1 q.2) (𝓝 (t₀, x₀)) (𝓝 (φ t₀ x₀)) :=
    by simpa [Function.uncurry_def, φt, bump] using
      (hU_c12.1.continuousAt (hU_open.mem_nhds hU_mem)).tendsto
  have hpk_ge : ∀ k, zk k (qk k).1 (qk k).2 - φt (qk k).1 (qk k).2 ≤
      zk k (pk k).1 (pk k).2 - φt (pk k).1 (pk k).2 := fun k ↦ hpk_max k (hqk_K k)
  have hbump_lim : Tendsto (fun k ↦ bump (pk k).1 (pk k).2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_inv_add_one.add ((hφt_lim.comp hqk_lim).sub_const (φ t₀ x₀)))
      (fun _ ↦ by positivity) fun k ↦ by
        have h1 := hpk_ge k; have := hZ_le k; have h3 := hK_max (pk k) (hpk_K k)
        have := hzk_lb k; simp only [φt, bump] at h1 h3 ⊢; linarith
  have hpk_lim : Tendsto pk atTop (𝓝 (t₀, x₀)) :=
    (Metric.tendsto_nhds.mpr fun ε hε ↦ (Metric.tendsto_nhds.mp hbump_lim (ε ^ 2)
      (sq_pos_of_pos hε)).mono fun k hk ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk; rw [Real.dist_eq, abs_lt]
        exact abs_lt_of_sq_lt_sq' (by linarith [sq_nonneg (‖(pk k).2 - x₀‖ ^ 2)]) hε.le).prodMk_nhds
      (Metric.tendsto_nhds.mpr fun ε hε ↦ (Metric.tendsto_nhds.mp hbump_lim (ε ^ 4)
        (pow_pos hε 4)).mono fun k hk ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk; rw [dist_eq_norm]
        exact lt_of_pow_lt_pow_left₀ 2 hε.le
          (lt_of_pow_lt_pow_left₀ 2 (sq_nonneg ε) (by linarith [sq_nonneg ((pk k).1 - t₀)])))
  have hz_lim : Tendsto (fun k ↦ zk k (pk k).1 (pk k).2) atTop (𝓝 (Z_env t₀ x₀)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (((tendsto_const_nhds.sub tendsto_inv_add_one).sub
        (hφt_lim.comp hqk_lim)).add (hφt_lim.comp hpk_lim)))
      (by simpa using (tendsto_const_nhds (x := Z_env t₀ x₀ - φ t₀ x₀)).add (hφt_lim.comp hpk_lim))
      (fun k ↦ by linarith [hpk_ge k, hzk_lb k]) fun k ↦ by
        have := hZ_le k; have h2 := hK_max (pk k) (hpk_K k)
        have : 0 ≤ bump (pk k).1 (pk k).2 := by positivity
        simp only [φt] at h2 ⊢; linarith
  have hsub_ev : ∀ᶠ k in atTop, deriv (fun s ↦ φt s (pk k).2) (pk k).1 +
      L (pk k).1 (pk k).2 (zk k (pk k).1 (pk k).2) (∇ (φt (pk k).1) (pk k).2)
        (spatialHessianMatrix φt (pk k).1 (pk k).2) ≤ 0 :=
    (hpk_lim.eventually (isOpen_ball.mem_nhds (mem_ball_self hρ))).mono fun k hk_ball ↦
      hz_sub (zk k) (hzk_F k) (hK_sub (hpk_K k)).1
        (hU_c12.isParabolicC12At hU_open (hK_sub (hpk_K k)).2)
        (eventually_nhdsWithin_iff.mpr (Filter.mem_of_superset (isOpen_ball.mem_nhds hk_ball)
          fun q hq _ ↦ hpk_max k (ball_subset_closedBall hq)))
  have hdt0 : deriv (fun s ↦ φt s x₀) t₀ = deriv (fun s ↦ φ s x₀) t₀ := by
    have hb : HasDerivAt (fun s : ℝ ↦ bump s x₀) 0 t₀ := by
      simpa [bump] using
        (((hasDerivAt_id t₀).sub_const t₀).pow 2).add_const ((‖x₀ - x₀‖ ^ 2) ^ 2)
    simpa [φt] using (hφ.differentiableAt_time.hasDerivAt.fun_add hb).deriv
  have hnsq : ∀ y : EuclideanSpace ℝ ι, HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ ‖z - x₀‖ ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (y - x₀)) y := fun y ↦ by
    simp only [show ∀ z : EuclideanSpace ℝ ι, ‖z - x₀‖ ^ 2 = ⟪z - x₀, z - x₀⟫ from
      fun z ↦ (real_inner_self_eq_norm_sq _).symm]
    exact (((hasFDerivAt_id y).sub_const x₀).inner ℝ ((hasFDerivAt_id y).sub_const x₀)).congr_fderiv
      (by ext v; simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq, smul_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply]; rw [real_inner_comm (y - x₀) v]; ring)
  have hb_fd : ∀ y : EuclideanSpace ℝ ι, HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ bump t₀ z)
      ((4 * ‖y - x₀‖ ^ 2) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (y - x₀)) y := fun y ↦
    (((hnsq y).pow 2).const_add ((t₀ - t₀) ^ 2)).congr_fderiv (by ext v; simp only [smul_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, InnerProductSpace.toDual_apply_apply]; ring)
  have hgr0 : ∇ (φt t₀) x₀ = ∇ (φ t₀) x₀ := by
    have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ bump t₀ x)
        (0 : EuclideanSpace ℝ ι →L[ℝ] ℝ) x₀ := (hb_fd x₀).congr_fderiv (by simp)
    simp [φt, gradient, ((hφ.contDiffAt_space.differentiableAt two_ne_zero).hasFDerivAt.fun_add
      h0).fderiv]
  have hhs0 : spatialHessianMatrix φt t₀ x₀ = spatialHessianMatrix φ t₀ x₀ := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ 4 * ‖y - x₀‖ ^ 2)
        (0 : EuclideanSpace ℝ ι →L[ℝ] ℝ) x₀ := by simpa using (hnsq x₀).const_mul 4
    have h2 := (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ ι)).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp
      x₀ ((hasFDerivAt_id x₀).sub_const x₀)
    have hbd : HasFDerivAt (fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ bump t₀ y))
        (0 : EuclideanSpace ℝ ι →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] ℝ)) x₀ := by
      simpa using (h1.smul h2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (hb_fd y).fderiv)
    have hzb : spatialHessianMatrix (fun s y ↦ bump s y) t₀ x₀ = 0 := by
      ext i j; simp [spatialHessianMatrix_apply, hbd.fderiv]
    simpa [φt, hzb] using spatialHessianMatrix_add_eq (ψ := bump) hφ.contDiffAt_space
      ((contDiff_const (c := (t₀ - t₀) ^ 2)).add
        (((contDiff_id.sub contDiff_const).norm_sq ℝ).pow 2)).contDiffAt
  have hφt_at := hU_c12.isParabolicC12At hU_open hU_mem
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hL_ev := hL ((t₀, x₀), Z_env t₀ x₀, ∇ (φ t₀) x₀, spatialHessianMatrix φ t₀ x₀)
    ⟨htx₀, trivial⟩ (L t₀ x₀ (Z_env t₀ x₀) (∇ (φ t₀) x₀) (spatialHessianMatrix φ t₀ x₀) - ε / 2)
    (by linarith)
  have hzt : Tendsto (fun k ↦ (pk k, zk k (pk k).1 (pk k).2, ∇ (φt (pk k).1) (pk k).2,
      spatialHessianMatrix φt (pk k).1 (pk k).2)) atTop
      (𝓝[D ×ˢ Set.univ] ((t₀, x₀), Z_env t₀ x₀, ∇ (φ t₀) x₀, spatialHessianMatrix φ t₀ x₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hpk_lim.prodMk_nhds (hz_lim.prodMk_nhds ((hgr0 ▸ hφt_at.continuousAt_grad.tendsto.comp
        hpk_lim).prodMk_nhds (hhs0 ▸ hφt_at.continuousAt_hessian.tendsto.comp hpk_lim))))
      (Eventually.of_forall fun k ↦ ⟨(hK_sub (hpk_K k)).1, trivial⟩)
  obtain ⟨k, hsub_k, hLk, hdt_k⟩ := (hsub_ev.and ((hzt.eventually hL_ev).and
    ((hdt0 ▸ hφt_at.continuousAt_deriv_time.tendsto.comp hpk_lim).eventually (Ioi_mem_nhds
      (by linarith : deriv (fun s ↦ φ s x₀) t₀ - ε / 2 < deriv (fun s ↦ φ s x₀) t₀))))).exists
  dsimp only [Function.comp_apply] at hdt_k hLk; linarith

/-- Pointwise maximum of two two-sided parabolic viscosity subsolutions on `D` is a two-sided
parabolic viscosity subsolution on `D`. -/
theorem isTwoSidedParabolicSubsolutionOn_max {D : Set (ℝ × EuclideanSpace ℝ ι)}
    {L : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    {u v : ℝ → EuclideanSpace ℝ ι → ℝ} (hu : IsTwoSidedParabolicSubsolutionOn D L u)
    (hv : IsTwoSidedParabolicSubsolutionOn D L v) :
    IsTwoSidedParabolicSubsolutionOn D L (fun t x ↦ max (u t x) (v t x)) := by
  intro t₀ x₀ htx₀ φ hφ hmax
  dsimp only; rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax
  rcases le_total (u t₀ x₀) (v t₀ x₀) with h | h
  · rw [max_eq_right h]; exact hv htx₀ hφ (eventually_nhdsWithin_iff.mpr (hmax.mono fun q hq hd ↦
      by have hq' := hq hd; dsimp only at hq' ⊢; rw [max_eq_right h] at hq'
         linarith [le_max_right (u q.1 q.2) (v q.1 q.2)]))
  · rw [max_eq_left h]; exact hu htx₀ hφ (eventually_nhdsWithin_iff.mpr (hmax.mono fun q hq hd ↦
      by have hq' := hq hd; dsimp only at hq' ⊢; rw [max_eq_left h] at hq'
         linarith [le_max_left (u q.1 q.2) (v q.1 q.2)]))

/-- Perron open-bump gluing on `D` from an open subset `C ⊆ D` with boundary inequality `w ≤ u`. -/
theorem isTwoSidedParabolicSubsolutionOn_bump_open {D C : Set (ℝ × EuclideanSpace ℝ ι)}
    [DecidablePred (· ∈ C)] (hC : IsOpen C) (hCD : C ⊆ D)
    {L : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    {u w : ℝ → EuclideanSpace ℝ ι → ℝ} (hu_usc : UpperSemicontinuousOn (Function.uncurry u) D)
    (hu_sub : IsTwoSidedParabolicSubsolutionOn D L u)
    (hw_usc : UpperSemicontinuousOn (Function.uncurry w) (closure C ∩ D))
    (hw_sub : IsTwoSidedParabolicSubsolutionOn C L w)
    (hbdry : ∀ ζ ∈ frontier C ∩ D, w ζ.1 ζ.2 ≤ u ζ.1 ζ.2) :
    UpperSemicontinuousOn (Function.uncurry (fun t x ↦
        if (t, x) ∈ C then max (u t x) (w t x) else u t x)) D ∧
      IsTwoSidedParabolicSubsolutionOn D L (fun t x ↦
        if (t, x) ∈ C then max (u t x) (w t x) else u t x) := by
  let ut : ℝ → EuclideanSpace ℝ ι → ℝ := fun t x ↦
    if (t, x) ∈ C then max (u t x) (w t x) else u t x
  change UpperSemicontinuousOn (Function.uncurry ut) D ∧ IsTwoSidedParabolicSubsolutionOn D L ut
  refine ⟨fun q hqD c hc ↦ ?_, fun t₀ x₀ htx₀ φ hφ hmax ↦ ?_⟩
  · have hu_c : u q.1 q.2 < c := by
      dsimp only [Function.uncurry, ut] at hc
      split_ifs at hc <;> [exact (le_max_left _ _).trans_lt hc; exact hc]
    have hu_ev := hu_usc q hqD c hu_c
    by_cases hqC : q ∈ C
    · have hw_c : w q.1 q.2 < c := by
        dsimp only [Function.uncurry, ut] at hc
        split_ifs at hc with h <;> [exact (le_max_right _ _).trans_lt hc; exact absurd hqC h]
      have hsub : closure C ∩ D ∈ 𝓝 q :=
        Filter.mem_of_superset (hC.mem_nhds hqC) fun _ hp ↦ ⟨subset_closure hp, hCD hp⟩
      have hw_ev : ∀ᶠ p in 𝓝 q, w p.1 p.2 < c := by
        have h1 := hw_usc q ⟨subset_closure hqC, hqD⟩ c hw_c
        rwa [nhdsWithin_eq_nhds.mpr hsub] at h1
      filter_upwards [hu_ev, mem_nhdsWithin_of_mem_nhds (hw_ev.and (hC.mem_nhds hqC))] with
        p hp1 ⟨hp2, hpC⟩
      dsimp only [Function.uncurry, ut]
      split_ifs with h <;> [exact max_lt hp1 hp2; exact absurd hpC h]
    · by_cases hqcl : q ∈ closure C
      · obtain ⟨V, hVs, hVo, hqV⟩ := _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp
          (hw_usc q ⟨hqcl, hqD⟩ c ((hbdry q ⟨⟨hqcl, by rwa [hC.interior_eq]⟩, hqD⟩).trans_lt hu_c)))
        filter_upwards [hu_ev, mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hqV)] with p hp1 hpV
        dsimp only [Function.uncurry, ut]
        split_ifs with h <;> [exact max_lt hp1 (hVs hpV ⟨subset_closure h, hCD h⟩); exact hp1]
      · filter_upwards [hu_ev, mem_nhdsWithin_of_mem_nhds
          (isClosed_closure.isOpen_compl.mem_nhds hqcl)] with p hp1 hp2
        dsimp only [Function.uncurry, ut]
        split_ifs with h <;> [exact absurd (subset_closure h) hp2; exact hp1]
  · have hu_le : ∀ p : ℝ × EuclideanSpace ℝ ι, u p.1 p.2 ≤ ut p.1 p.2 := fun p ↦ by
      dsimp only [ut]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
    by_cases heq : ut t₀ x₀ = u t₀ x₀
    · rw [heq]; refine hu_sub htx₀ hφ ?_
      rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax ⊢
      exact hmax.mono fun p hp hpD ↦ by dsimp only at hp ⊢; linarith [hp hpD, hu_le p]
    · have hC_mem : (t₀, x₀) ∈ C := by by_contra hn; exact heq (by simp [ut, hn])
      have hlt : u t₀ x₀ < w t₀ x₀ :=
        by_contra fun hle ↦ heq (by simp [ut, hC_mem, max_eq_left (not_lt.mp hle)])
      have hut0 : ut t₀ x₀ = w t₀ x₀ := by simp [ut, hC_mem, max_eq_right hlt.le]
      rw [hut0]; refine hw_sub hC_mem hφ ?_
      rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax ⊢
      filter_upwards [hmax, hC.mem_nhds hC_mem] with p hp1 hpC _
      have hw_le : w p.1 p.2 ≤ ut p.1 p.2 := by simp [ut, hpC]
      linarith [hp1 (hCD hpC), hw_le, hut0]

end PerronClosure

/-! ### Part 5: Two-Dimensional Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Concrete `Fin 2` heat non-vacuity witness: `u(t, x) = 4t + ‖x‖²` is `C^{1,2}` on
`(0, 2) × ℝ²`, solves `∂_t u - Δu = 0` classically and in the two-sided viscosity sense, has
`(4, 0, 2I₂) ∈ parabolicSuperjet1Closure`, and satisfies the Ishii bridge inequality. -/
theorem heat_fin2_twoSided_subsolution_and_jet_witness :
    let D : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := Ioo (0 : ℝ) 2 ×ˢ Set.univ
    let u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦ 4 * t + ‖x‖ ^ 2
    let L : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) →
        Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun _ _ _ _ X ↦ -Matrix.trace X
    IsParabolicC12On D u ∧ IsTwoSidedParabolicSubsolutionOn D L u ∧
      IsTwoSidedParabolicSupersolutionOn D L u ∧
      ((4 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)), (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∈
        parabolicSuperjet1Closure (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) (Ioc 0 2)
          (fun x t ↦ u t x) 0 1 ∧
      (4 : ℝ) + L 1 0 (u 1 0) 0 ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ 0 := by
  intro D u L
  have hu_cd : ContDiff ℝ 2 (Function.uncurry u) :=
    (contDiff_const.mul contDiff_fst).add ((contDiff_norm_sq ℝ).comp contDiff_snd)
  have hu_c12 : IsParabolicC12On D u :=
    isParabolicC12On_of_contDiffOn (isOpen_Ioo.prod isOpen_univ) hu_cd.contDiffOn
  have hL_ell : ∀ ⦃t x⦄, (t, x) ∈ D → ∀ (r : ℝ) (p : EuclideanSpace ℝ (Fin 2))
      ⦃M N : Matrix (Fin 2) (Fin 2) ℝ⦄, M.IsSymm → N.IsSymm → M ≤ N → L t x r p N ≤ L t x r p M :=
    fun _ _ _ _ _ M N _ _ hMN ↦ neg_le_neg
      (sub_nonneg.mp (by simpa [Matrix.trace_sub] using (Matrix.le_iff.mp hMN).trace_nonneg))
  have hpde : ∀ t x, deriv (fun s ↦ u s x) t + L t x (u t x) (∇ (u t) x)
      (spatialHessianMatrix u t x) = 0 := fun t x ↦ by
    have hdt : deriv (fun s ↦ u s x) t = 4 := by simp [u]
    let X2 : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    have hhs : spatialHessianMatrix u t x = X2 := by
      have hheq : ∀ y, u t y = affQuad (4 * t) 0 X2 0 y := fun y ↦ by
        simp only [u, affQuad, X2, inner_zero_left, sub_zero, Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul, norm_sq_eq_dot_one]; ring
      rw [show spatialHessianMatrix u t x =
          spatialHessianMatrix (fun _ y ↦ affQuad (4 * t) 0 X2 0 y) t x from by
        ext i j; simp [spatialHessianMatrix_apply, funext hheq]]
      exact (affQuad_props (4 * t) 0 (Matrix.isSymm_one.smul 2) 0).2.2 t x
    rw [hdt, hhs]; simp [L, X2, Matrix.trace, Fin.sum_univ_two]; ring
  have hu_sub := isTwoSidedParabolicSubsolutionOn_of_classical (isOpen_Ioo.prod isOpen_univ) hL_ell
    hu_c12 fun t x _ ↦ (hpde t x).le
  have hjet1 : ((4 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)), (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∈
      parabolicSuperjet1 Set.univ (Ioc 0 2) (fun x t ↦ u t x) 0 1 := by
    refine mem_parabolicSuperjet1_iff.mpr ⟨Matrix.isSymm_one.smul 2, fun ε hε ↦ ⟨1, zero_lt_one,
      fun x _ t _ htle _ _ ↦ ?_⟩⟩
    have hn : 0 ≤ ε * ((1 - t) + ‖x‖ ^ 2) :=
      mul_nonneg hε.le (add_nonneg (sub_nonneg.mpr htle) (sq_nonneg _))
    simp only [u, norm_zero, zero_pow two_ne_zero, mul_one, add_zero, inner_zero_left, sub_zero,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, norm_sq_eq_dot_one]; linarith
  have hjet_cl := mem_parabolicSuperjet1Closure_of_mem trivial
    (⟨by norm_num, by norm_num⟩ : (1 : ℝ) ∈ Ioc 0 2) hjet1
  have hL_cont : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) ×
      Matrix (Fin 2) (Fin 2) ℝ ↦ L z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
    simp only [L, Matrix.trace, Fin.sum_univ_two]; fun_prop
  exact ⟨hu_c12, hu_sub,
    isTwoSidedParabolicSupersolutionOn_of_classical (isOpen_Ioo.prod isOpen_univ) hL_ell hu_c12
      fun t x _ ↦ (hpde t x).ge,
    hjet_cl, le_zero_of_mem_parabolicSuperjet1Closure_twoSided_of_Ioc isOpen_univ
      hu_cd.continuous.continuousOn.upperSemicontinuousOn hu_sub ⟨zero_lt_one, by norm_num⟩
      hL_cont.continuousAt.lowerSemicontinuousAt hjet_cl⟩

/-- Separation counterexample: `u ≡ 0` fails to be a subsolution of `∂_t u + 1 ≤ 0` on
`(0, 2) × ℝ²`. -/
theorem not_isTwoSidedParabolicSubsolutionOn_const_pos :
    ¬ IsTwoSidedParabolicSubsolutionOn
        (Ioo (0 : ℝ) 2 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
        (fun _ _ _ _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (0 : ℝ)) := fun hsub ↦ by
  have h0 := hsub (t₀ := 1) (x₀ := 0) ⟨⟨zero_lt_one, by norm_num⟩, trivial⟩
    (φ := fun _ _ ↦ (0 : ℝ)) (isParabolicC12At_of_contDiffAt contDiffAt_const) isLocalMaxOn_const
  simp at h0; norm_num at h0

end Witnesses
end Viscosity
