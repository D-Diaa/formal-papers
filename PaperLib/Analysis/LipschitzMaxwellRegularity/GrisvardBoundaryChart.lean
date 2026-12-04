module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.GrisvardConvexExhaustion
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.FDeriv.EuclideanMatrix
import TauCeti.Analysis.PDE.Regularity.FlatBoundary
import TauCeti.Analysis.PDE.Regularity.Interior
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.Wkp.Gluing
import TauCeti.Topology.Sets.Opens

/-!
# Smooth Convex Boundary Charts and Global $W^{2,2}$ Regularity

This module constructs local smooth boundary-flattening charts for any `SmoothConvexDomain`
$\Omega_0 = \{\psi < 0\} \subset \mathbb{R}^3$ and establishes global $W^{2,2}(\Omega_0)$
regularity for weak homogeneous Dirichlet solutions of $-\Delta u = f \in L^2(\Omega_0)$.

## Main declarations

* `MeasureTheory.euclidHalfSpace`: the open half-space $\{y \in \mathbb{R}^3 \mid y_0 > 0\}$.
* `MeasureTheory.SmoothBoundaryChart`: local $C^3$ boundary-flattening diffeomorphism package at
  $x_0 \in \partial\Omega_0$ with globally smooth forward map $\Psi$ satisfying
  $(\Psi x)_0 = -\psi x$.
* `MeasureTheory.exists_smoothBoundaryChart`: existence of a `SmoothBoundaryChart` at every
  boundary point $x_0 \in \partial\Omega_0$.
* `MeasureTheory.exists_w22_of_isWeakSolutionDirichlet_smoothConvexDomain`: global
  $W^{2,2}(\Omega_0)$ regularity for weak Dirichlet solutions of $-\Delta u = f$ on a
  `SmoothConvexDomain`.
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Bornology Filter InnerProductSpace Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Gradient Matrix NNReal RealInnerProductSpace Topology

/-- The standard open upper half-space `{y : Euclid3 | 0 < y 0}` in `ℝ³`. -/
def euclidHalfSpace : Opens Euclid3 :=
  ⟨{y : Euclid3 | 0 < y 0},
    isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 3)).continuous⟩

/-- A local smooth boundary-flattening chart around `x₀ ∈ frontier Ω₀` for a
`SmoothConvexDomain Ω₀ ψ`. The forward map `Ψ` is globally `C^∞` on `ℝ³` with first coordinate
`(Ψ x) 0 = -ψ x`, and its local inverse `Φ` flattens `Ω₀ ∩ U` onto `V ∩ euclidHalfSpace` while
preserving uniform ellipticity and Lipschitz continuity of the pulled-back Laplacian. -/
structure SmoothBoundaryChart (Ω₀ : Opens Euclid3) (ψ : Euclid3 → ℝ) (x₀ : Euclid3) where
  /-- Open chart neighborhood `U ∋ x₀` in physical coordinates. -/
  U : Opens Euclid3
  /-- Open ball `V = B(0, ρ)` in flattened coordinates. -/
  V : Opens Euclid3
  /-- Globally smooth forward boundary-flattening map `Ψ : ℝ³ → ℝ³`. -/
  Ψ : Euclid3 → Euclid3
  /-- Local inverse chart map `Φ : V → U`. -/
  Φ : Euclid3 → Euclid3
  /-- Radius `ρ > 0` of the flattened ball `V = B(0, ρ)`. -/
  ρ : ℝ
  /-- Uniform derivative upper bound for `Ψ` on `U`. -/
  derivBoundPsi : ℝ
  /-- Uniform lower bound for `|det DΨ|` on `U`. -/
  detLowerPsi : ℝ
  /-- Uniform derivative upper bound for `Φ` on `V`. -/
  derivBoundPhi : ℝ
  /-- Uniform lower bound for `|det DΦ|` on `V`. -/
  detLowerPhi : ℝ
  /-- Lower ellipticity constant of the pulled-back Laplacian on `V ∩ {y₀ > 0}`. -/
  lam' : ℝ
  /-- Upper ellipticity constant of the pulled-back Laplacian on `V ∩ {y₀ > 0}`. -/
  Lam' : ℝ
  /-- Lipschitz constant of the pulled-back principal matrix on `V`. -/
  K : ℝ≥0
  hρ : 0 < ρ
  V_eq : V = ⟨ball (0 : Euclid3) ρ, isOpen_ball⟩
  x₀_mem_U : x₀ ∈ U
  Ψ_contDiff : ContDiff ℝ ∞ Ψ
  Ψ_zero_eq : ∀ x, Ψ x 0 = -ψ x
  Ψ_x₀ : Ψ x₀ = 0
  isCh_Ψ : Wkp.IsChangeOfVariables 2 U V Ψ derivBoundPsi detLowerPsi
  isCh_Φ : Wkp.IsChangeOfVariables 2 V U Φ derivBoundPhi detLowerPhi
  leftInvOn : LeftInvOn Ψ Φ V
  rightInvOn : RightInvOn Ψ Φ U
  inter_U_eq : ((Ω₀ ⊓ U : Opens Euclid3) : Set Euclid3) =
    Ψ ⁻¹' ((V ⊓ euclidHalfSpace : Opens Euclid3) : Set Euclid3) ∩ U
  inter_V_eq : ((V ⊓ euclidHalfSpace : Opens Euclid3) : Set Euclid3) =
    Φ ⁻¹' ((Ω₀ ⊓ U : Opens Euclid3) : Set Euclid3) ∩ V
  elliptic : PDE.UniformlyEllipticOn ((V ⊓ euclidHalfSpace : Opens Euclid3) : Set Euclid3)
    (PDE.pullbackPrincipal Φ (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ))) lam' Lam'
  lipschitz : LipschitzOnWith K
    (fun y ↦ PDE.matrixBilinearForm
      (PDE.pullbackPrincipal Φ (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) y))
    (V : Set Euclid3)

namespace SmoothBoundaryChart

variable {Ω₀ : Opens Euclid3} {ψ : Euclid3 → ℝ} {x₀ : Euclid3}

lemma mapsTo_Ψ_inter (C : SmoothBoundaryChart Ω₀ ψ x₀) :
    MapsTo C.Ψ ((Ω₀ ⊓ C.U : Opens Euclid3) : Set Euclid3)
      ((C.V ⊓ euclidHalfSpace : Opens Euclid3) : Set Euclid3) := by
  intro x hx
  rw [C.inter_U_eq] at hx
  exact hx.1

lemma mapsTo_Φ_inter (C : SmoothBoundaryChart Ω₀ ψ x₀) :
    MapsTo C.Φ ((C.V ⊓ euclidHalfSpace : Opens Euclid3) : Set Euclid3)
      ((Ω₀ ⊓ C.U : Opens Euclid3) : Set Euclid3) := by
  intro y hy
  rw [C.inter_V_eq] at hy
  exact hy.1

lemma isCh_Ψ_inter (C : SmoothBoundaryChart Ω₀ ψ x₀) :
    Wkp.IsChangeOfVariables 2 (Ω₀ ⊓ C.U) (C.V ⊓ euclidHalfSpace)
      C.Ψ C.derivBoundPsi C.detLowerPsi where
  contDiffOn := C.isCh_Ψ.contDiffOn.mono inter_subset_right
  differentiableOn := C.isCh_Ψ.differentiableOn.mono inter_subset_right
  injOn := C.isCh_Ψ.injOn.mono inter_subset_right
  mapsTo := C.mapsTo_Ψ_inter
  norm_iteratedFDeriv_le i hi hik x hx := C.isCh_Ψ.norm_iteratedFDeriv_le i hi hik x hx.2
  pos := C.isCh_Ψ.pos
  le_abs_det x hx := C.isCh_Ψ.le_abs_det x hx.2

lemma isCh_Φ_inter (C : SmoothBoundaryChart Ω₀ ψ x₀) :
    Wkp.IsChangeOfVariables 2 (C.V ⊓ euclidHalfSpace) (Ω₀ ⊓ C.U)
      C.Φ C.derivBoundPhi C.detLowerPhi where
  contDiffOn := C.isCh_Φ.contDiffOn.mono inter_subset_left
  differentiableOn := C.isCh_Φ.differentiableOn.mono inter_subset_left
  injOn := C.isCh_Φ.injOn.mono inter_subset_left
  mapsTo := C.mapsTo_Φ_inter
  norm_iteratedFDeriv_le i hi hik y hy := C.isCh_Φ.norm_iteratedFDeriv_le i hi hik y hy.1
  pos := C.isCh_Φ.pos
  le_abs_det y hy := C.isCh_Φ.le_abs_det y hy.1

end SmoothBoundaryChart

/-! ### Part 1: Construction of local boundary-flattening charts -/

section BoundaryChartConstruction

private lemma dotProduct_ofLp_eq_inner (η ξ : Euclid3) :
    dotProduct (η : Fin 3 → ℝ) (ξ : Fin 3 → ℝ) = ⟪η, ξ⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

private lemma exists_orthonormal_pair_perp (e₀ : Euclid3) (he₀ : ‖e₀‖ = 1) :
    ∃ v₁ v₂ : Euclid3,
      ‖v₁‖ = 1 ∧ ‖v₂‖ = 1 ∧ ⟪e₀, v₁⟫ = 0 ∧ ⟪e₀, v₂⟫ = 0 ∧ ⟪v₁, v₂⟫ = 0 ∧
      ∀ w : Euclid3, w = ⟪e₀, w⟫ • e₀ + ⟪v₁, w⟫ • v₁ + ⟪v₂, w⟫ • v₂ := by
  let S : Submodule ℝ Euclid3 := Submodule.span ℝ ({e₀} : Set Euclid3)
  let K : Submodule ℝ Euclid3 := Sᗮ
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at he₀
    exact zero_ne_one he₀
  have hdimS : Module.finrank ℝ S = 1 := finrank_span_singleton he₀_ne
  have hdim_sum := Submodule.finrank_add_finrank_orthogonal S
  have hdim3 : Module.finrank ℝ Euclid3 = 3 := by simp
  have hdimK : Module.finrank ℝ K = 2 := by
    change Module.finrank ℝ Sᗮ = 2
    omega
  let bK : OrthonormalBasis (Fin 2) ℝ K := (stdOrthonormalBasis ℝ K).reindex (finCongr hdimK)
  let v₁ : Euclid3 := (bK 0 : Euclid3)
  let v₂ : Euclid3 := (bK 1 : Euclid3)
  have hv₁_mem : v₁ ∈ K := (bK 0).2
  have hv₂_mem : v₂ ∈ K := (bK 1).2
  have he₀_v₁ : ⟪e₀, v₁⟫ = 0 := hv₁_mem e₀ (Submodule.subset_span (mem_singleton e₀))
  have he₀_v₂ : ⟪e₀, v₂⟫ = 0 := hv₂_mem e₀ (Submodule.subset_span (mem_singleton e₀))
  have hv₁_norm : ‖v₁‖ = 1 := by
    change ‖(bK 0 : K)‖ = 1
    exact bK.orthonormal.1 0
  have hv₂_norm : ‖v₂‖ = 1 := by
    change ‖(bK 1 : K)‖ = 1
    exact bK.orthonormal.1 1
  have hv₁_v₂ : ⟪v₁, v₂⟫ = 0 := by
    change ⟪bK 0, bK 1⟫ = 0
    exact bK.orthonormal.2 (show (0 : Fin 2) ≠ 1 by decide)
  refine ⟨v₁, v₂, hv₁_norm, hv₂_norm, he₀_v₁, he₀_v₂, hv₁_v₂, fun w ↦ ?_⟩
  let p : Euclid3 := w - ⟪e₀, w⟫ • e₀
  have hp_mem : p ∈ K := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₀]
    simp
  have hp_repr := bK.sum_repr' ⟨p, hp_mem⟩
  have hp_eq : p = ⟪v₁, p⟫ • v₁ + ⟪v₂, p⟫ • v₂ := by
    have hcoe := congrArg (Subtype.val : K → Euclid3) hp_repr.symm
    simpa [Fin.sum_univ_two, v₁, v₂] using hcoe
  have hv₁p : ⟪v₁, p⟫ = ⟪v₁, w⟫ := by
    rw [show p = w - ⟪e₀, w⟫ • e₀ from rfl, inner_sub_right, inner_smul_right,
      real_inner_comm e₀ v₁, he₀_v₁, mul_zero, sub_zero]
  have hv₂p : ⟪v₂, p⟫ = ⟪v₂, w⟫ := by
    rw [show p = w - ⟪e₀, w⟫ • e₀ from rfl, inner_sub_right, inner_smul_right,
      real_inner_comm e₀ v₂, he₀_v₂, mul_zero, sub_zero]
  rw [hv₁p, hv₂p] at hp_eq
  calc w = ⟪e₀, w⟫ • e₀ + p := by simp [p]
    _ = ⟪e₀, w⟫ • e₀ + ⟪v₁, w⟫ • v₁ + ⟪v₂, w⟫ • v₂ := by rw [hp_eq, add_assoc]

private lemma contDiffAt_abs_of_ne_zero {f : Euclid3 → ℝ} {y : Euclid3} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f y) (hfy : f y ≠ 0) :
    ContDiffAt ℝ n (fun z ↦ |f z|) y := by
  rcases lt_or_gt_of_ne hfy with hneg | hpos
  · have hev : (fun z ↦ |f z|) =ᶠ[𝓝 y] (fun z ↦ -f z) := by
      filter_upwards [hf.continuousAt.preimage_mem_nhds (Iio_mem_nhds hneg)] with z hz
      exact abs_of_neg hz
    exact hf.neg.congr_of_eventuallyEq hev
  · have hev : (fun z ↦ |f z|) =ᶠ[𝓝 y] f := by
      filter_upwards [hf.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos)] with z hz
      exact abs_of_pos hz
    exact hf.congr_of_eventuallyEq hev

/-- Every boundary point `x₀ ∈ frontier Ω₀` of a `SmoothConvexDomain Ω₀ ψ` admits a
`SmoothBoundaryChart`. -/
theorem exists_smoothBoundaryChart {Ω₀ : Opens Euclid3} {ψ : Euclid3 → ℝ}
    (hΩ : SmoothConvexDomain Ω₀ ψ) {x₀ : Euclid3} (hx₀ : x₀ ∈ frontier (Ω₀ : Set Euclid3)) :
    Nonempty (SmoothBoundaryChart Ω₀ ψ x₀) := by
  let g₀ : Euclid3 := ∇ ψ x₀
  have hg₀ : g₀ ≠ 0 := hΩ.grad_ne_zero x₀ hx₀
  let r₀ : ℝ := ‖g₀‖
  have hr₀ : 0 < r₀ := norm_pos_iff.mpr hg₀
  let e₀ : Euclid3 := (-r₀⁻¹) • g₀
  have he₀ : ‖e₀‖ = 1 := by
    simp [e₀, norm_smul, r₀, inv_mul_cancel₀ hr₀.ne']
  obtain ⟨v₁, v₂, hv₁, hv₂, he₀v₁, he₀v₂, hv₁v₂, hdecomp⟩ := exists_orthonormal_pair_perp e₀ he₀
  let std : Fin 3 → Euclid3 := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let Ψ : Euclid3 → Euclid3 := fun x ↦
    (-ψ x) • std 0 + ⟪x - x₀, v₁⟫ • std 1 + ⟪x - x₀, v₂⟫ • std 2
  have hψx₀ : ψ x₀ = 0 := by
    have hx₀' := hx₀
    rw [hΩ.frontier_eq] at hx₀'
    exact hx₀'
  have hΨ_zero : ∀ x, Ψ x 0 = -ψ x := fun x ↦ by
    simp [Ψ, std]
  have hΨ_x₀ : Ψ x₀ = 0 := by
    simp [Ψ, hψx₀]
  have hΨ_smooth : ContDiff ℝ ∞ Ψ :=
    (((hΩ.contDiff.neg.smul contDiff_const).add
      (((contDiff_id.sub contDiff_const).inner ℝ contDiff_const).smul contDiff_const)).add
      (((contDiff_id.sub contDiff_const).inner ℝ contDiff_const).smul contDiff_const))
  let L_fwd : Euclid3 →L[ℝ] Euclid3 :=
    (-(innerSL ℝ g₀)).smulRight (std 0) +
      (innerSL ℝ v₁).smulRight (std 1) +
      (innerSL ℝ v₂).smulRight (std 2)
  let L_inv : Euclid3 →L[ℝ] Euclid3 :=
    (r₀⁻¹ • EuclideanSpace.proj (0 : Fin 3)).smulRight e₀ +
      (EuclideanSpace.proj (1 : Fin 3)).smulRight v₁ +
      (EuclideanSpace.proj (2 : Fin 3)).smulRight v₂
  have hLfwd_apply : ∀ w : Euclid3,
      L_fwd w = (-⟪g₀, w⟫) • std 0 + ⟪v₁, w⟫ • std 1 + ⟪v₂, w⟫ • std 2 := fun w ↦ by
    simp [L_fwd, innerSL_apply_apply]
  have hLinv_apply : ∀ y : Euclid3,
      L_inv y = (r₀⁻¹ * y 0) • e₀ + (y 1) • v₁ + (y 2) • v₂ := fun y ↦ by
    simp [L_inv]
  have hge₀ : ∀ w : Euclid3, -⟪g₀, w⟫ = r₀ * ⟪e₀, w⟫ := fun w ↦ by
    simp only [e₀, real_inner_smul_left, neg_mul]
    field_simp [hr₀.ne']
  have hLinv_Lfwd : ∀ w : Euclid3, L_inv (L_fwd w) = w := fun w ↦ by
    rw [hLinv_apply, hLfwd_apply]
    have h0 : ((-⟪g₀, w⟫) • std 0 + ⟪v₁, w⟫ • std 1 + ⟪v₂, w⟫ • std 2) 0 = -⟪g₀, w⟫ := by
      simp [std]
    have h1 : ((-⟪g₀, w⟫) • std 0 + ⟪v₁, w⟫ • std 1 + ⟪v₂, w⟫ • std 2) 1 = ⟪v₁, w⟫ := by
      simp [std]
    have h2 : ((-⟪g₀, w⟫) • std 0 + ⟪v₁, w⟫ • std 1 + ⟪v₂, w⟫ • std 2) 2 = ⟪v₂, w⟫ := by
      simp [std]
    rw [h0, h1, h2, hge₀ w]
    have hcancel : r₀⁻¹ * (r₀ * ⟪e₀, w⟫) = ⟪e₀, w⟫ := by field_simp [hr₀.ne']
    rw [hcancel]
    exact (hdecomp w).symm
  have hLfwd_Linv : ∀ y : Euclid3, L_fwd (L_inv y) = y := fun y ↦ by
    rw [hLfwd_apply, hLinv_apply, hge₀]
    have h0 : r₀ * ⟪e₀, (r₀⁻¹ * y 0) • e₀ + y 1 • v₁ + y 2 • v₂⟫ = y 0 := by
      rw [inner_add_right, inner_add_right, real_inner_smul_right e₀ e₀ (r₀⁻¹ * y 0),
        real_inner_smul_right e₀ v₁ (y 1), real_inner_smul_right e₀ v₂ (y 2),
        real_inner_self_eq_norm_sq, he₀, he₀v₁, he₀v₂]
      field_simp [hr₀.ne']
      ring
    have h1 : ⟪v₁, (r₀⁻¹ * y 0) • e₀ + y 1 • v₁ + y 2 • v₂⟫ = y 1 := by
      rw [inner_add_right, inner_add_right, real_inner_smul_right v₁ e₀ (r₀⁻¹ * y 0),
        real_inner_smul_right v₁ v₁ (y 1), real_inner_smul_right v₁ v₂ (y 2),
        real_inner_comm e₀ v₁, he₀v₁, real_inner_self_eq_norm_sq, hv₁, hv₁v₂]
      ring
    have h2 : ⟪v₂, (r₀⁻¹ * y 0) • e₀ + y 1 • v₁ + y 2 • v₂⟫ = y 2 := by
      rw [inner_add_right, inner_add_right, real_inner_smul_right v₂ e₀ (r₀⁻¹ * y 0),
        real_inner_smul_right v₂ v₁ (y 1), real_inner_smul_right v₂ v₂ (y 2),
        real_inner_comm e₀ v₂, he₀v₂, real_inner_comm v₁ v₂, hv₁v₂,
        real_inner_self_eq_norm_sq, hv₂]
      ring
    rw [h0, h1, h2]
    ext i
    fin_cases i <;> simp [std]
  let L : Euclid3 ≃L[ℝ] Euclid3 :=
    ContinuousLinearEquiv.equivOfInverse L_fwd L_inv hLinv_Lfwd hLfwd_Linv
  have hΨ_fderiv : HasFDerivAt Ψ (L : Euclid3 →L[ℝ] Euclid3) x₀ := by
    have h1 : HasFDerivAt (fun x ↦ (-ψ x) • std 0)
        ((-(innerSL ℝ g₀)).smulRight (std 0)) x₀ := by
      have hψd : HasFDerivAt (fun x ↦ -ψ x) (-(innerSL ℝ g₀)) x₀ := by
        have hgrad := (hΩ.contDiff.differentiable (by simp) x₀).hasGradientAt.hasFDerivAt.neg
        refine hgrad.congr_fderiv ?_
        ext w
        simp [g₀, innerSL_apply_apply]
      exact hψd.smul_const (std 0)
    have h2 : HasFDerivAt (fun x ↦ ⟪x - x₀, v₁⟫ • std 1)
        ((innerSL ℝ v₁).smulRight (std 1)) x₀ := by
      have hid : HasFDerivAt (fun x : Euclid3 ↦ ⟪x - x₀, v₁⟫) (innerSL ℝ v₁) x₀ := by
        have hlin : (fun x : Euclid3 ↦ ⟪x - x₀, v₁⟫) = fun x ↦ (innerSL ℝ v₁) x - ⟪x₀, v₁⟫ := by
          ext x
          rw [inner_sub_left, innerSL_apply_apply, real_inner_comm]
        rw [hlin]
        exact (innerSL ℝ v₁).hasFDerivAt.sub_const _
      exact hid.smul_const (std 1)
    have h3 : HasFDerivAt (fun x ↦ ⟪x - x₀, v₂⟫ • std 2)
        ((innerSL ℝ v₂).smulRight (std 2)) x₀ := by
      have hid : HasFDerivAt (fun x : Euclid3 ↦ ⟪x - x₀, v₂⟫) (innerSL ℝ v₂) x₀ := by
        have hlin : (fun x : Euclid3 ↦ ⟪x - x₀, v₂⟫) = fun x ↦ (innerSL ℝ v₂) x - ⟪x₀, v₂⟫ := by
          ext x
          rw [inner_sub_left, innerSL_apply_apply, real_inner_comm]
        rw [hlin]
        exact (innerSL ℝ v₂).hasFDerivAt.sub_const _
      exact hid.smul_const (std 2)
    exact (h1.add h2).add h3
  have hΨ3 : ContDiffAt ℝ (3 : WithTop ℕ∞) Ψ x₀ := (hΨ_smooth.of_le (by simp)).contDiffAt
  let P : OpenPartialHomeomorph Euclid3 Euclid3 :=
    hΨ3.toOpenPartialHomeomorph Ψ hΨ_fderiv (by simp)
  have hP_coe : (P : Euclid3 → Euclid3) = Ψ := rfl
  have hx₀_src : x₀ ∈ P.source := hΨ3.mem_toOpenPartialHomeomorph_source hΨ_fderiv (by simp)
  have h0_tgt : (0 : Euclid3) ∈ P.target := by
    rw [← hΨ_x₀]
    exact hΨ3.image_mem_toOpenPartialHomeomorph_target hΨ_fderiv (by simp)
  have hPsymm0 : P.symm 0 = x₀ := by
    rw [← hΨ_x₀]
    exact P.left_inv hx₀_src
  have hΦ_at0 : ContDiffAt ℝ (3 : WithTop ℕ∞) P.symm 0 := by
    refine P.contDiffAt_symm (f₀' := L) h0_tgt ?_ ?_
    · rwa [hPsymm0, hP_coe]
    · rwa [hPsymm0, hP_coe]
  have hΦ_ev : ∀ᶠ y in 𝓝 (0 : Euclid3), ContDiffAt ℝ (3 : WithTop ℕ∞) P.symm y :=
    hΦ_at0.eventually (by simp)
  have hnhds : {y : Euclid3 | y ∈ P.target ∧ ContDiffAt ℝ (3 : WithTop ℕ∞) P.symm y} ∈
      𝓝 (0 : Euclid3) :=
    Filter.inter_mem (P.open_target.mem_nhds h0_tgt) hΦ_ev
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let ρ : ℝ := r / 4
  have hρ : 0 < ρ := by positivity
  have h2ρ_lt : 2 * ρ < r := by
    dsimp only [ρ]
    linarith
  have hcl2ρ_sub : closedBall (0 : Euclid3) (2 * ρ) ⊆
      {y : Euclid3 | y ∈ P.target ∧ ContDiffAt ℝ (3 : WithTop ℕ∞) P.symm y} :=
    (closedBall_subset_ball h2ρ_lt).trans hr_sub
  let Φ : Euclid3 → Euclid3 := P.symm
  let V : Opens Euclid3 := ⟨ball (0 : Euclid3) ρ, isOpen_ball⟩
  let V₂ : Opens Euclid3 := ⟨ball (0 : Euclid3) (2 * ρ), isOpen_ball⟩
  let U : Opens Euclid3 :=
    ⟨P.source ∩ Ψ ⁻¹' (V : Set Euclid3),
      P.open_source.inter (V.isOpen.preimage hΨ_smooth.continuous)⟩
  let U₂ : Opens Euclid3 :=
    ⟨P.source ∩ Ψ ⁻¹' (V₂ : Set Euclid3),
      P.open_source.inter (V₂.isOpen.preimage hΨ_smooth.continuous)⟩
  have hV₂_tgt : (V₂ : Set Euclid3) ⊆ P.target :=
    fun y hy ↦ (hcl2ρ_sub (ball_subset_closedBall hy)).1
  have hV_sub_V₂ : (V : Set Euclid3) ⊆ V₂ := ball_subset_ball (by linarith)
  have hΦ_cd3_V₂ : ContDiffOn ℝ 3 Φ V₂ := fun y hy ↦
    (hcl2ρ_sub (ball_subset_closedBall hy)).2.contDiffWithinAt
  have hΦ_diff_V₂ : DifferentiableOn ℝ Φ V₂ := hΦ_cd3_V₂.differentiableOn (by simp)
  have hΨ_maps_U : MapsTo Ψ U V := fun _ hx ↦ hx.2
  have hΦ_maps_V : MapsTo Φ V U := fun y hy ↦
    ⟨P.map_target (hV₂_tgt (hV_sub_V₂ hy)), by
      change Ψ (P.symm y) ∈ (V : Set Euclid3)
      rwa [← hP_coe, P.right_inv (hV₂_tgt (hV_sub_V₂ hy))]⟩
  have hΦ_maps_V₂ : MapsTo Φ V₂ U₂ := fun y hy ↦
    ⟨P.map_target (hV₂_tgt hy), by
      change Ψ (P.symm y) ∈ (V₂ : Set Euclid3)
      rwa [← hP_coe, P.right_inv (hV₂_tgt hy)]⟩
  have hLeft_V₂ : LeftInvOn Ψ Φ V₂ := fun y hy ↦ P.right_inv (hV₂_tgt hy)
  have hRight_U₂ : RightInvOn Ψ Φ U₂ := fun x hx ↦ P.left_inv hx.1
  have hLeft_V : LeftInvOn Ψ Φ V := hLeft_V₂.mono hV_sub_V₂
  have hRight_U : RightInvOn Ψ Φ U := hRight_U₂.mono fun x hx ↦ ⟨hx.1, hV_sub_V₂ hx.2⟩
  -- Chain rule identity on `V₂`: `DΨ(Φ y) ∘ DΦ(y) = id`, hence nonzero determinants everywhere.
  have hcomp_id : ∀ y ∈ (V₂ : Set Euclid3),
      (fderiv ℝ Ψ (Φ y)).comp (fderiv ℝ Φ y) = ContinuousLinearMap.id ℝ Euclid3 := fun y hy ↦ by
    have hΦd : DifferentiableAt ℝ Φ y := hΦ_diff_V₂.differentiableAt (V₂.isOpen.mem_nhds hy)
    have hΨd : DifferentiableAt ℝ Ψ (Φ y) := hΨ_smooth.differentiable (by simp) (Φ y)
    have hev : (Ψ ∘ Φ) =ᶠ[𝓝 y] id := by
      filter_upwards [V₂.isOpen.mem_nhds hy] with z hz
      exact hLeft_V₂ hz
    rw [← fderiv_comp y hΨd hΦd, hev.fderiv_eq, fderiv_id]
  have hdet_mul : ∀ y ∈ (V₂ : Set Euclid3),
      (fderiv ℝ Ψ (Φ y)).det * (fderiv ℝ Φ y).det = 1 := fun y hy ↦ by
    have h := congrArg ContinuousLinearMap.det (hcomp_id y hy)
    simpa [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp] using h
  have hdetΦ_ne : ∀ y ∈ (V₂ : Set Euclid3), (fderiv ℝ Φ y).det ≠ 0 := fun y hy h0 ↦ by
    have := hdet_mul y hy
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  have hdetΨ_ne : ∀ y ∈ (V₂ : Set Euclid3), (fderiv ℝ Ψ (Φ y)).det ≠ 0 := fun y hy h0 ↦ by
    have := hdet_mul y hy
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  -- Compactness bounds on `K_V := closedBall 0 ρ ⊆ V₂` and `K_U := Φ '' K_V`.
  let K_V : Set Euclid3 := closedBall (0 : Euclid3) ρ
  have hKV_cpt : IsCompact K_V := isCompact_closedBall 0 ρ
  have hKV_ne : K_V.Nonempty := ⟨0, mem_closedBall_self hρ.le⟩
  have hKV_sub : K_V ⊆ (V₂ : Set Euclid3) := closedBall_subset_ball (by linarith)
  have hV_sub_KV : (V : Set Euclid3) ⊆ K_V := ball_subset_closedBall
  let K_U : Set Euclid3 := Φ '' K_V
  have hKU_cpt : IsCompact K_U :=
    hKV_cpt.image_of_continuousOn (hΦ_diff_V₂.continuousOn.mono hKV_sub)
  have hKU_ne : K_U.Nonempty := hKV_ne.image Φ
  have hU_sub_KU : (U : Set Euclid3) ⊆ K_U := fun x hx ↦
    ⟨Ψ x, hV_sub_KV hx.2, hRight_U hx⟩
  -- Continuity of derivatives of `Φ` on `V₂` and `Ψ` everywhere.
  have hΦ_d1_cont : ContinuousOn (iteratedFDeriv ℝ 1 Φ) V₂ :=
    (hΦ_cd3_V₂.continuousOn_iteratedFDerivWithin (m := 1) (by norm_num)
      V₂.isOpen.uniqueDiffOn).congr fun _ hy ↦ (iteratedFDerivWithin_of_isOpen 1 V₂.isOpen hy).symm
  have hΦ_d2_cont : ContinuousOn (iteratedFDeriv ℝ 2 Φ) V₂ :=
    (hΦ_cd3_V₂.continuousOn_iteratedFDerivWithin (m := 2) (by norm_num)
      V₂.isOpen.uniqueDiffOn).congr fun _ hy ↦ (iteratedFDerivWithin_of_isOpen 2 V₂.isOpen hy).symm
  have hΦ_fderiv_cont : ContinuousOn (fderiv ℝ Φ) V₂ :=
    hΦ_cd3_V₂.continuousOn_fderiv_of_isOpen V₂.isOpen (by simp)
  have hΨ_d1_cont : Continuous (iteratedFDeriv ℝ 1 Ψ) :=
    hΨ_smooth.continuous_iteratedFDeriv (m := 1) (by simp)
  have hΨ_d2_cont : Continuous (iteratedFDeriv ℝ 2 Ψ) :=
    hΨ_smooth.continuous_iteratedFDeriv (m := 2) (by simp)
  have hΨ_fderiv_cont : Continuous (fderiv ℝ Ψ) := hΨ_smooth.continuous_fderiv (by simp)
  -- Upper bounds on derivatives of orders 1 and 2 on `K_V` and `K_U`.
  obtain ⟨L_Φ1, hL_Φ1⟩ := hKV_cpt.exists_bound_of_continuousOn (hΦ_d1_cont.mono hKV_sub)
  obtain ⟨L_Φ2, hL_Φ2⟩ := hKV_cpt.exists_bound_of_continuousOn (hΦ_d2_cont.mono hKV_sub)
  let L_Φ : ℝ := max 1 (max L_Φ1 L_Φ2)
  have hL_Φ_bound : ∀ i, 1 ≤ i → i ≤ 2 → ∀ y ∈ (V : Set Euclid3),
      ‖iteratedFDeriv ℝ i Φ y‖ ≤ L_Φ := by
    intro i hi1 hi2 y hy
    have hi : i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl
    · exact (hL_Φ1 y (hV_sub_KV hy)).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hL_Φ2 y (hV_sub_KV hy)).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨L_Ψ1, hL_Ψ1⟩ := hKU_cpt.exists_bound_of_continuousOn hΨ_d1_cont.continuousOn
  obtain ⟨L_Ψ2, hL_Ψ2⟩ := hKU_cpt.exists_bound_of_continuousOn hΨ_d2_cont.continuousOn
  let L_Ψ : ℝ := max 1 (max L_Ψ1 L_Ψ2)
  have hL_Ψ_bound : ∀ i, 1 ≤ i → i ≤ 2 → ∀ x ∈ (U : Set Euclid3),
      ‖iteratedFDeriv ℝ i Ψ x‖ ≤ L_Ψ := by
    intro i hi1 hi2 x hx
    have hi : i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl
    · exact (hL_Ψ1 x (hU_sub_KU hx)).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hL_Ψ2 x (hU_sub_KU hx)).trans ((le_max_right _ _).trans (le_max_right _ _))
  -- Strictly positive lower bounds on `|det DΦ|` on `K_V` and `|det DΨ|` on `K_U`.
  have hdetΦ_cont : ContinuousOn (fun y ↦ |(fderiv ℝ Φ y).det|) K_V :=
    continuous_abs.comp_continuousOn
      (ContinuousLinearMap.continuous_det.comp_continuousOn (hΦ_fderiv_cont.mono hKV_sub))
  obtain ⟨y_min, hy_min_mem, hy_min⟩ := hKV_cpt.exists_isMinOn hKV_ne hdetΦ_cont
  let c_Φ : ℝ := |(fderiv ℝ Φ y_min).det|
  have hc_Φ_pos : 0 < c_Φ := abs_pos.mpr (hdetΦ_ne y_min (hKV_sub hy_min_mem))
  have hc_Φ_le : ∀ y ∈ (V : Set Euclid3), c_Φ ≤ |(fderiv ℝ Φ y).det| := fun y hy ↦
    hy_min (hV_sub_KV hy)
  have hdetΨ_cont : ContinuousOn (fun x ↦ |(fderiv ℝ Ψ x).det|) K_U :=
    (continuous_abs.comp (ContinuousLinearMap.continuous_det.comp hΨ_fderiv_cont)).continuousOn
  obtain ⟨x_min, hx_min_mem, hx_min⟩ := hKU_cpt.exists_isMinOn hKU_ne hdetΨ_cont
  let c_Ψ : ℝ := |(fderiv ℝ Ψ x_min).det|
  have hc_Ψ_pos : 0 < c_Ψ := by
    obtain ⟨y₀, hy₀, rfl⟩ := hx_min_mem
    exact abs_pos.mpr (hdetΨ_ne y₀ (hKV_sub hy₀))
  have hc_Ψ_le : ∀ x ∈ (U : Set Euclid3), c_Ψ ≤ |(fderiv ℝ Ψ x).det| := fun x hx ↦
    hx_min (hU_sub_KU hx)
  -- `IsChangeOfVariables 2` in both directions.
  have hisCh_Ψ : Wkp.IsChangeOfVariables 2 U V Ψ L_Ψ c_Ψ :=
    { contDiffOn := (hΨ_smooth.of_le (by simp)).contDiffOn
      differentiableOn := (hΨ_smooth.differentiable (by simp)).differentiableOn
      injOn := hRight_U.injOn
      mapsTo := hΨ_maps_U
      norm_iteratedFDeriv_le := hL_Ψ_bound
      pos := hc_Ψ_pos
      le_abs_det := hc_Ψ_le }
  have hisCh_Φ : Wkp.IsChangeOfVariables 2 V U Φ L_Φ c_Φ :=
    { contDiffOn := (hΦ_cd3_V₂.mono hV_sub_V₂).of_le (by norm_num)
      differentiableOn := hΦ_diff_V₂.mono hV_sub_V₂
      injOn := hLeft_V.injOn
      mapsTo := hΦ_maps_V
      norm_iteratedFDeriv_le := hL_Φ_bound
      pos := hc_Φ_pos
      le_abs_det := hc_Φ_le }
  -- Domain-flattening set identities.
  have hinter_U : ((Ω₀ ⊓ U : Opens Euclid3) : Set Euclid3) =
      Ψ ⁻¹' ((V ⊓ euclidHalfSpace : Opens Euclid3) : Set Euclid3) ∩ U := by
    ext x
    simp only [Opens.coe_inf, mem_inter_iff, mem_preimage, hΩ.coe_eq, mem_ofPred_eq,
      euclidHalfSpace, Opens.coe_mk, hΨ_zero, neg_pos]
    exact ⟨fun ⟨hxψ, hxU⟩ ↦ ⟨⟨hΨ_maps_U hxU, hxψ⟩, hxU⟩, fun ⟨⟨_, hxψ⟩, hxU⟩ ↦ ⟨hxψ, hxU⟩⟩
  have hinter_V : ((V ⊓ euclidHalfSpace : Opens Euclid3) : Set Euclid3) =
      Φ ⁻¹' ((Ω₀ ⊓ U : Opens Euclid3) : Set Euclid3) ∩ V := by
    ext y
    simp only [Opens.coe_inf, mem_inter_iff, mem_preimage, hΩ.coe_eq, mem_ofPred_eq,
      euclidHalfSpace, Opens.coe_mk]
    constructor
    · rintro ⟨hyV, hy0⟩
      refine ⟨⟨?_, hΦ_maps_V hyV⟩, hyV⟩
      have h0 : Ψ (Φ y) 0 = y 0 := congrArg (fun v : Euclid3 ↦ v 0) (hLeft_V hyV)
      rw [hΨ_zero] at h0
      linarith
    · rintro ⟨⟨hψΦ, _⟩, hyV⟩
      refine ⟨hyV, ?_⟩
      have h0 : Ψ (Φ y) 0 = y 0 := congrArg (fun v : Euclid3 ↦ v 0) (hLeft_V hyV)
      rw [hΨ_zero] at h0
      linarith
  -- Uniform ellipticity of `pullbackPrincipal Φ (fun _ ↦ 1)` on `V ⊓ euclidHalfSpace`.
  have hVH_ne : ((V ⊓ euclidHalfSpace : Opens Euclid3) : Set Euclid3).Nonempty := by
    refine ⟨(ρ / 2) • std 0, ?_, ?_⟩
    · change dist ((ρ / 2) • std 0) 0 < ρ
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        show ‖std 0‖ = 1 by simp [std, PiLp.norm_single], mul_one]
      linarith
    · change 0 < ((ρ / 2) • std 0) 0
      simp only [PiLp.smul_apply, smul_eq_mul, std, PiLp.single_apply, ↓reduceIte, mul_one]
      positivity
  have ha1 : PDE.UniformlyEllipticOn ((Ω₀ ⊓ U : Opens Euclid3) : Set Euclid3)
      (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 1 1 := by
    rw [PDE.uniformlyEllipticOn_iff]
    refine ⟨one_pos, le_rfl, fun _ _ ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
    · simp only [one_mul, Matrix.toQuadraticForm'_apply, Matrix.one_mulVec]
      rw [dotProduct_ofLp_eq_inner, real_inner_self_eq_norm_sq]
    · simp only [one_mul, Matrix.one_mulVec]
      rw [dotProduct_ofLp_eq_inner]
      exact abs_real_inner_le_norm η ξ
  have hL'_bound : ∀ y ∈ ((V ⊓ euclidHalfSpace : Opens Euclid3) : Set Euclid3),
      ∀ v : Euclid3, ‖v‖ ≤ L_Ψ * ‖fderiv ℝ Φ y v‖ := fun y hy v ↦ by
    have hcomp := congrArg (fun T : Euclid3 →L[ℝ] Euclid3 ↦ T v) (hcomp_id y (hV_sub_V₂ hy.1))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
    calc ‖v‖ = ‖fderiv ℝ Ψ (Φ y) (fderiv ℝ Φ y v)‖ := by rw [hcomp]
      _ ≤ ‖fderiv ℝ Ψ (Φ y)‖ * ‖fderiv ℝ Φ y v‖ := (fderiv ℝ Ψ (Φ y)).le_opNorm _
      _ ≤ L_Ψ * ‖fderiv ℝ Φ y v‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        simpa only [norm_iteratedFDeriv_one] using hL_Ψ_bound 1 le_rfl (by omega) (Φ y)
          (hΦ_maps_V hy.1)
  have helliptic := ha1.pullbackPrincipal
    (s := ((V ⊓ euclidHalfSpace : Opens Euclid3) : Set Euclid3))
    (Φ := Φ) (L := L_Φ) (L' := L_Ψ) (c := c_Φ)
    (fun y hy ↦ by rw [hinter_V] at hy; exact hy.1) hVH_ne
    (fun y hy ↦ by
      simpa only [norm_iteratedFDeriv_one] using hL_Φ_bound 1 le_rfl (by omega) y hy.1)
    hL'_bound hc_Φ_pos (fun y hy ↦ hc_Φ_le y hy.1)
  -- Lipschitz continuity of `y ↦ matrixBilinearForm (pullbackPrincipal Φ 1 y)` on `V`.
  let M : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ := fun y ↦
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ Ψ (Φ y))
  let A_smooth : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ := fun y ↦
    |(fderiv ℝ Φ y).det| • (M y * (M y)ᵀ)
  have hA_eq : ∀ y ∈ (V₂ : Set Euclid3),
      PDE.pullbackPrincipal Φ (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) y = A_smooth y := by
    intro y hy
    rw [PDE.pullbackPrincipal_apply]
    have hinv : ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ Φ y))⁻¹ = M y := by
      have h := TauCeti.toEuclideanCLM_inv_fderiv_of_invOn hΦ_diff_V₂ hΦ_maps_V₂
        (hΨ_smooth.differentiable (by simp)).differentiableOn hRight_U₂ hLeft_V₂ hy
      exact (Matrix.toEuclideanCLM (𝕜 := ℝ)).injective
        (h.trans ((Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply _).symm)
    simp [A_smooth, hinv]
  have hM_entry : ∀ y (i k : Fin 3), M y i k = (fderiv ℝ Ψ (Φ y) (std k)) i := by
    intro y i k
    have h := congrArg (fun T : Euclid3 →L[ℝ] Euclid3 ↦ (T (std k)).ofLp i)
      ((Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply (fderiv ℝ Ψ (Φ y)))
    rw [Matrix.ofLp_toEuclideanCLM] at h
    simpa [M, std, Matrix.mulVec, dotProduct] using h
  have hbil_expand : ∀ A : Matrix (Fin 3) (Fin 3) ℝ,
      PDE.matrixBilinearForm A =
        ∑ i : Fin 3, ∑ j : Fin 3,
          A i j • (EuclideanSpace.proj i).smulRight (EuclideanSpace.proj j) := by
    intro A
    ext η ξ
    simp [PDE.matrixBilinearForm_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  have hA_cd1 : ContDiffOn ℝ 1
      (fun y ↦ PDE.matrixBilinearForm
        (PDE.pullbackPrincipal Φ (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) y)) V₂ := by
    intro y hy
    have hΦ_at : ContDiffAt ℝ 3 Φ y := (hcl2ρ_sub (ball_subset_closedBall hy)).2
    have hfderivΦ_at : ContDiffAt ℝ 1 (fderiv ℝ Φ) y :=
      (hΦ_at.fderiv_right (m := (2 : WithTop ℕ∞)) (by norm_num)).of_le (by norm_num)
    have hdet_at : ContDiffAt ℝ 1 (fun z ↦ |(fderiv ℝ Φ z).det|) y :=
      contDiffAt_abs_of_ne_zero
        ((ContinuousLinearMap.contDiff_det (r := (1 : WithTop ℕ∞))).contDiffAt.comp y hfderivΦ_at)
        (hdetΦ_ne y hy)
    have hDF_at : ContDiffAt ℝ 1 (fun z ↦ fderiv ℝ Ψ (Φ z)) y :=
      ((hΨ_smooth.fderiv_right (m := ∞) (by simp)).of_le (by simp)).contDiffAt.comp y
        (hΦ_at.of_le (by norm_num))
    have hMik_at : ∀ i k : Fin 3, ContDiffAt ℝ 1 (fun z ↦ M z i k) y := fun i k ↦ by
      have hfun : (fun z ↦ M z i k) = fun z ↦ (fderiv ℝ Ψ (Φ z) (std k)) i :=
        funext fun z ↦ hM_entry z i k
      rw [hfun]
      exact (EuclideanSpace.proj i).contDiff.contDiffAt.comp y
        ((ContinuousLinearMap.apply ℝ Euclid3 (std k)).contDiff.contDiffAt.comp y hDF_at)
    have hbil_at : ContDiffAt ℝ 1 (fun z ↦ PDE.matrixBilinearForm (A_smooth z)) y := by
      have hfun : (fun z ↦ PDE.matrixBilinearForm (A_smooth z)) =
          fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3,
            (|(fderiv ℝ Φ z).det| * ∑ k : Fin 3, M z i k * M z j k) •
              (EuclideanSpace.proj i).smulRight (EuclideanSpace.proj j) := by
        ext z η ξ
        rw [hbil_expand (A_smooth z)]
        simp [A_smooth, Matrix.mul_apply, Matrix.transpose_apply]
      rw [hfun]
      refine ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ?_
      exact (hdet_at.mul (ContDiffAt.sum fun k _ ↦ (hMik_at i k).mul (hMik_at j k))).smul
        contDiffAt_const
    have hev : (fun z ↦ PDE.matrixBilinearForm
          (PDE.pullbackPrincipal Φ (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) z)) =ᶠ[𝓝 y]
        (fun z ↦ PDE.matrixBilinearForm (A_smooth z)) := by
      filter_upwards [V₂.isOpen.mem_nhds hy] with z hz
      rw [hA_eq z hz]
    exact (hbil_at.congr_of_eventuallyEq hev).contDiffWithinAt
  have hbil_fderiv_cont : ContinuousOn
      (fderiv ℝ (fun y ↦ PDE.matrixBilinearForm
        (PDE.pullbackPrincipal Φ (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) y))) K_V :=
    (hA_cd1.continuousOn_fderiv_of_isOpen V₂.isOpen le_rfl).mono hKV_sub
  obtain ⟨K_real, hK_real⟩ := hKV_cpt.exists_bound_of_continuousOn hbil_fderiv_cont
  let K : ℝ≥0 := K_real.toNNReal
  have hlipschitz : LipschitzOnWith K
      (fun y ↦ PDE.matrixBilinearForm
        (PDE.pullbackPrincipal Φ (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) y))
      (V : Set Euclid3) := by
    refine (convex_ball (0 : Euclid3) ρ).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · exact (hA_cd1.differentiableOn one_ne_zero).differentiableAt
        (V₂.isOpen.mem_nhds (hV_sub_V₂ hy))
    · change ‖fderiv ℝ _ y‖ ≤ (K : ℝ)
      exact (hK_real y (hV_sub_KV hy)).trans (Real.le_coe_toNNReal K_real)
  exact ⟨{
    U := U
    V := V
    Ψ := Ψ
    Φ := Φ
    ρ := ρ
    derivBoundPsi := L_Ψ
    detLowerPsi := c_Ψ
    derivBoundPhi := L_Φ
    detLowerPhi := c_Φ
    lam' := c_Φ * 1 / L_Φ ^ 2
    Lam' := L_Φ ^ Fintype.card (Fin 3) * L_Ψ ^ 2 * 1
    K := K
    hρ := hρ
    V_eq := rfl
    x₀_mem_U := ⟨hx₀_src, by change dist (Ψ x₀) 0 < ρ; simp [hΨ_x₀, hρ]⟩
    Ψ_contDiff := hΨ_smooth
    Ψ_zero_eq := hΨ_zero
    Ψ_x₀ := hΨ_x₀
    isCh_Ψ := hisCh_Ψ
    isCh_Φ := hisCh_Φ
    leftInvOn := hLeft_V
    rightInvOn := hRight_U
    inter_U_eq := hinter_U
    inter_V_eq := hinter_V
    elliptic := helliptic
    lipschitz := hlipschitz }⟩

end BoundaryChartConstruction

/-! ### Part 2: Global $W^{2,2}$ regularity on a smooth convex domain -/

section GlobalW22Regularity

private lemma exists_w22_empty_ball {Ω₀ B : Opens Euclid3}
    (hempty : ((Ω₀ ⊓ B : Opens Euclid3) : Set Euclid3) = ∅) (u : W1p volume Ω₀ 2) :
    ∃ Wx : Wkp volume (Ω₀ ⊓ B) 2 2,
      Wkp.lowerOrder 1 Wx = W1p.restrictL (inf_le_left : Ω₀ ⊓ B ≤ Ω₀) u := by
  refine ⟨0, ?_⟩
  apply W1p.ext_value
  apply Lp.ext
  have hbot : ae ((volume : Measure Euclid3).restrict
      ((Ω₀ ⊓ B : Opens Euclid3) : Set Euclid3)) = ⊥ :=
    ae_eq_bot.2 (by rw [hempty, Measure.restrict_empty])
  rw [hbot]
  exact eventually_bot

private lemma exists_w22_glue_of_pointwise {Ω₀ V : Opens Euclid3} {u : W1p volume Ω₀ 2}
    (hV : IsCompact (closure (V : Set Euclid3)))
    (hpt : ∀ x ∈ closure (V : Set Euclid3),
      ∃ r > 0, ∃ Wx : Wkp volume (Ω₀ ⊓ ⟨ball x r, isOpen_ball⟩) 2 2,
        Wkp.lowerOrder 1 Wx =
          W1p.restrictL (inf_le_left : Ω₀ ⊓ ⟨ball x r, isOpen_ball⟩ ≤ Ω₀) u) :
    ∃ W : Wkp volume (Ω₀ ⊓ V) 2 2,
      Wkp.lowerOrder 1 W = W1p.restrictL (inf_le_left : Ω₀ ⊓ V ≤ Ω₀) u := by
  choose r hr Wx hWx using hpt
  obtain ⟨s, hs_cov⟩ := hV.elim_nhds_subcover' (fun x hx ↦ ball x (r x hx))
    fun x hx ↦ Metric.ball_mem_nhds x (hr x hx)
  let U_i : s → Opens Euclid3 :=
    fun i ↦ Ω₀ ⊓ V ⊓ ⟨ball i.1.1 (r i.1.1 i.1.2), isOpen_ball⟩
  have hle : ∀ i : s, U_i i ≤ Ω₀ ⊓ V := fun _ ↦ inf_le_left
  have hle_ball : ∀ i : s, U_i i ≤ Ω₀ ⊓ ⟨ball i.1.1 (r i.1.1 i.1.2), isOpen_ball⟩ :=
    fun _ _ ⟨⟨hzΩ, _⟩, hzb⟩ ↦ ⟨hzΩ, hzb⟩
  have hcov : Ω₀ ⊓ V ≤ ⨆ i : s, U_i i := by
    rw [Opens.le_iSup_iff_subset_iUnion]
    intro x ⟨hxΩ, hxV⟩
    obtain ⟨p, hp_s, hxp⟩ := mem_iUnion₂.1 (hs_cov (subset_closure hxV))
    exact mem_iUnion.2 ⟨⟨p, hp_s⟩, ⟨hxΩ, hxV⟩, hxp⟩
  let w : ∀ i : s, Wkp volume (U_i i) 2 2 :=
    fun i ↦ Wkp.restrictL (hle_ball i) 2 (Wx i.1.1 i.1.2)
  have hw_low : ∀ i : s, Wkp.lowerOrder 1 (w i) =
      W1p.restrictL ((hle i).trans inf_le_left) u := fun i ↦ by
    dsimp only [w]
    rw [Wkp.lowerOrder_restrictL, hWx i.1.1 i.1.2, Wkp.restrictL_one]
    exact W1p.restrictL_restrictL inf_le_left (hle_ball i) u
  have hcompat : ∀ i j : s,
      Wkp.restrictL (inf_le_left : U_i i ⊓ U_i j ≤ U_i i) 2 (w i) =
        Wkp.restrictL (inf_le_right : U_i i ⊓ U_i j ≤ U_i j) 2 (w j) := fun i j ↦ by
    apply Wkp.ext_lowerOrder 1
    rw [Wkp.lowerOrder_restrictL (inf_le_left : U_i i ⊓ U_i j ≤ U_i i) 1 (w i),
      Wkp.lowerOrder_restrictL (inf_le_right : U_i i ⊓ U_i j ≤ U_i j) 1 (w j),
      hw_low i, hw_low j, Wkp.restrictL_one, Wkp.restrictL_one]
    exact (W1p.restrictL_restrictL ((hle i).trans inf_le_left) inf_le_left u).trans
      (W1p.restrictL_restrictL ((hle j).trans inf_le_left) inf_le_right u).symm
  obtain ⟨W, hW_res, -⟩ := Wkp.exists_glue_of_restrictL_eq hle hcov 2 w hcompat
  refine ⟨W, Wkp.ext_of_restrictL_eq hle hcov 1 fun i ↦ ?_⟩
  rw [← Wkp.lowerOrder_restrictL, hW_res i, hw_low i, Wkp.restrictL_one]
  exact (W1p.restrictL_restrictL inf_le_left (hle i) u).symm

private lemma contDiff_extendByZero_comp_chart {Ω₀ : Opens Euclid3} {ψ : Euclid3 → ℝ}
    {x₀ : Euclid3} (C : SmoothBoundaryChart Ω₀ ψ x₀) {χ : Euclid3 → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ (C.V : Set Euclid3)) :
    ∃ θ : Euclid3 → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ C.Φ '' tsupport χ ∧
      C.Φ '' tsupport χ ⊆ (C.U : Set Euclid3) ∧
      (∀ z ∈ (C.U : Set Euclid3), θ z = χ (C.Ψ z)) ∧
      (∀ z ∉ C.Φ '' tsupport χ, θ z = 0) := by
  classical
  let K_χ : Set Euclid3 := C.Φ '' tsupport χ
  have hK_cpt : IsCompact K_χ :=
    hχc.isCompact.image_of_continuousOn (C.isCh_Φ.differentiableOn.continuousOn.mono hχs)
  have hK_sub : K_χ ⊆ (C.U : Set Euclid3) :=
    (C.isCh_Φ.mapsTo.mono_left hχs).image_subset
  let θ : Euclid3 → ℝ := fun z ↦ if z ∈ (C.U : Set Euclid3) then χ (C.Ψ z) else 0
  have hθ_U : ∀ z ∈ (C.U : Set Euclid3), θ z = χ (C.Ψ z) := fun z hz ↦ by
    simp only [θ, hz, ↓reduceIte]
  have hθ_zero : ∀ z ∉ K_χ, θ z = 0 := fun z hz ↦ by
    by_cases hzU : z ∈ (C.U : Set Euclid3)
    · simp only [θ, hzU, ↓reduceIte]
      have hΨz : C.Ψ z ∉ tsupport χ := fun hmem ↦ hz ⟨C.Ψ z, hmem, C.rightInvOn hzU⟩
      exact image_eq_zero_of_notMem_tsupport hΨz
    · simp only [θ, hzU, ↓reduceIte]
  have hθ_cd : ContDiff ℝ ∞ θ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hzU : z ∈ (C.U : Set Euclid3)
    · refine ((hχ.comp C.Ψ_contDiff).contDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [C.U.isOpen.mem_nhds hzU] with w hw
      exact hθ_U w hw
    · have hzK : z ∉ K_χ := fun hmem ↦ hzU (hK_sub hmem)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK_cpt.isClosed.isOpen_compl.mem_nhds hzK] with w hw
      exact hθ_zero w hw
  have hθ_tsupp : tsupport θ ⊆ K_χ :=
    closure_minimal (fun z hz ↦ by_contra fun hzK ↦ hz (hθ_zero z hzK)) hK_cpt.isClosed
  have hθ_cpt : HasCompactSupport θ := hK_cpt.of_isClosed_subset isClosed_closure hθ_tsupp
  exact ⟨θ, hθ_cd, hθ_cpt, hθ_tsupp, hK_sub, hθ_U, hθ_zero⟩

private def chartPullbackW1p {Ω₀ : Opens Euclid3} {ψ : Euclid3 → ℝ} {x₀ : Euclid3}
    (C : SmoothBoundaryChart Ω₀ ψ x₀) (w : W1p volume Ω₀ 2) :
    W1p volume (C.V ⊓ euclidHalfSpace) 2 :=
  W1p.compL C.Φ ENNReal.ofNat_ne_top C.isCh_Φ_inter.differentiableOn C.isCh_Φ_inter.injOn
    C.isCh_Φ_inter.mapsTo C.isCh_Φ_inter.norm_fderiv_le C.isCh_Φ_inter.pos
    C.isCh_Φ_inter.le_abs_det (W1p.restrictL (inf_le_left : Ω₀ ⊓ C.U ≤ Ω₀) w)

private lemma value_chartPullbackW1p_ae {Ω₀ : Opens Euclid3} {ψ : Euclid3 → ℝ} {x₀ : Euclid3}
    (C : SmoothBoundaryChart Ω₀ ψ x₀) (w : W1p volume Ω₀ 2) :
    W1p.value (chartPullbackW1p C w) =ᵐ[volume.restrict
        ((C.V ⊓ euclidHalfSpace : Opens Euclid3) : Set Euclid3)]
      fun y ↦ W1p.value w (C.Φ y) := by
  have hChΦ := C.isCh_Φ_inter
  filter_upwards [W1p.value_compL_ae C.Φ ENNReal.ofNat_ne_top hChΦ.differentiableOn hChΦ.injOn
      hChΦ.mapsTo hChΦ.norm_fderiv_le hChΦ.pos hChΦ.le_abs_det
      (W1p.restrictL (inf_le_left : Ω₀ ⊓ C.U ≤ Ω₀) w),
    hChΦ.ae_comp (W1p.value_restrictL_ae (inf_le_left : Ω₀ ⊓ C.U ≤ Ω₀) w)] with y h1 h2
  dsimp only [chartPullbackW1p]
  rw [h1, h2]

private lemma pullback_weakSolution_halfSpace {Ω₀ : Opens Euclid3} {ψ : Euclid3 → ℝ}
    {x₀ : Euclid3} (C : SmoothBoundaryChart Ω₀ ψ x₀)
    {f : Lp ℝ 2 (volume.restrict (Ω₀ : Set Euclid3))} {u : W1p0 volume Ω₀ 2}
    (hu : PDE.IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 f u) :
    ∃ f' : Lp ℝ 2 (volume.restrict ((C.V ⊓ euclidHalfSpace : Opens Euclid3) : Set Euclid3)),
      ∀ φ : W1p0 volume (C.V ⊓ euclidHalfSpace) 2,
        PDE.energyFormH1
            (PDE.pullbackPrincipal C.Φ (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)))
            0 0 (chartPullbackW1p C (u : W1p volume Ω₀ 2))
            (φ : W1p volume (C.V ⊓ euclidHalfSpace) 2) =
          ∫ y in ((C.V ⊓ euclidHalfSpace : Opens Euclid3) : Set Euclid3),
            f' y * W1p.value (φ : W1p volume (C.V ⊓ euclidHalfSpace) 2) y := by
  have hChΨ := C.isCh_Ψ_inter
  have hChΦ := C.isCh_Φ_inter
  have hu_all : ∀ v : W1p0 volume Ω₀ 2,
      PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 (u : W1p volume Ω₀ 2)
          (v : W1p volume Ω₀ 2) =
        ∫ x in (Ω₀ : Set Euclid3), f x * W1p.value (v : W1p volume Ω₀ 2) x :=
    (PDE.isWeakSolutionDirichlet_iff f u).mp hu
  have hu_U : ∀ v : W1p0 volume (Ω₀ ⊓ C.U) 2,
      PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
          (W1p.restrictL (inf_le_left : Ω₀ ⊓ C.U ≤ Ω₀) (u : W1p volume Ω₀ 2))
          (v : W1p volume (Ω₀ ⊓ C.U) 2) =
        ∫ x in ((Ω₀ ⊓ C.U : Opens Euclid3) : Set Euclid3),
          f x * W1p.value (v : W1p volume (Ω₀ ⊓ C.U) 2) x :=
    fun v ↦ PDE.energyFormH1_restrictL_eq_setIntegral (inf_le_left : Ω₀ ⊓ C.U ≤ Ω₀) hu_all v
  have hf_U : MemLp (f : Euclid3 → ℝ) 2
      (volume.restrict ((Ω₀ ⊓ C.U : Opens Euclid3) : Set Euclid3)) :=
    (Lp.memLp f).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hf'_mem : MemLp (PDE.pullbackDensity C.Φ (f : Euclid3 → ℝ)) 2
      (volume.restrict ((C.V ⊓ euclidHalfSpace : Opens Euclid3) : Set Euclid3)) :=
    PDE.memLp_pullbackDensity hChΦ.differentiableOn hChΦ.injOn hChΦ.mapsTo
      hChΦ.norm_fderiv_le hChΦ.pos hChΦ.le_abs_det hf_U
  refine ⟨hf'_mem.toLp _, fun φ ↦ ?_⟩
  have hpb := PDE.energyFormH1_compL_eq_setIntegral hChΦ.differentiableOn hChΦ.injOn hChΦ.mapsTo
    hChΦ.norm_fderiv_le hChΦ.pos hChΦ.le_abs_det hChΨ.differentiableOn hChΨ.mapsTo
    hChΨ.norm_fderiv_le hChΨ.pos hChΨ.le_abs_det (C.leftInvOn.mono inter_subset_left)
    (C.rightInvOn.mono inter_subset_right) hu_U φ
  have hdrift0 : PDE.pullbackDrift C.Φ (0 : Euclid3 → Euclid3) = 0 := by
    ext y i
    simp [PDE.pullbackDrift_apply]
  have hdens0 : PDE.pullbackDensity C.Φ (0 : Euclid3 → ℝ) = 0 := by
    ext y
    simp [PDE.pullbackDensity_apply]
  rw [hdrift0, hdens0] at hpb
  refine hpb.trans (setIntegral_congr_ae (C.V ⊓ euclidHalfSpace).isOpen.measurableSet ?_)
  filter_upwards [(ae_restrict_iff' (C.V ⊓ euclidHalfSpace).isOpen.measurableSet).mp
      hf'_mem.coeFn_toLp] with y hy hyV
  rw [hy hyV]

private lemma pullback_zeroBoundary_halfSpace {Ω₀ : Opens Euclid3} {ψ : Euclid3 → ℝ}
    {x₀ : Euclid3} (C : SmoothBoundaryChart Ω₀ ψ x₀) (u : W1p0 volume Ω₀ 2)
    {χ : Euclid3 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ (C.V : Set Euclid3)) :
    ∃ v : W1p0 volume (C.V ⊓ euclidHalfSpace) 2,
      W1p.value (v : W1p volume (C.V ⊓ euclidHalfSpace) 2) =ᵐ[volume.restrict
          ((C.V ⊓ euclidHalfSpace : Opens Euclid3) : Set Euclid3)]
        fun y ↦ χ y * W1p.value (chartPullbackW1p C (u : W1p volume Ω₀ 2)) y := by
  have hChΨ := C.isCh_Ψ_inter
  have hChΦ := C.isCh_Φ_inter
  obtain ⟨θ, hθ_cd, hθ_cpt, _, hK_sub, hθ_U, hθ_zero⟩ :=
    contDiff_extendByZero_comp_chart C hχ hχc hχs
  obtain ⟨M, hM, hθM, hgθM⟩ :=
    (hθ_cd.of_le (by simp)).exists_abs_le_and_norm_gradient_le hθ_cpt
  let v_Ω : W1p volume Ω₀ 2 :=
    W1p.contDiffSMul θ hθ_cd hM (fun z _ ↦ hθM z) (fun z _ ↦ hgθM z) (u : W1p volume Ω₀ 2)
  have hvΩ_mem : v_Ω ∈ w1p0Submodule volume Ω₀ 2 :=
    W1p.contDiffSMul_mem_w1p0Submodule hθ_cd hM (fun z _ ↦ hθM z) (fun z _ ↦ hgθM z) u.2
  have hvΩ_zero : ∀ᵐ z ∂volume.restrict (Ω₀ : Set Euclid3),
      z ∉ C.Φ '' tsupport χ → W1p.value v_Ω z = 0 := by
    filter_upwards [W1p.value_contDiffSMul_ae hθ_cd hM (fun z _ ↦ hθM z) (fun z _ ↦ hgθM z)
      (u : W1p volume Ω₀ 2)] with z hz hzK
    rw [hz, hθ_zero z hzK, zero_smul]
  have hK_cpt : IsCompact (C.Φ '' tsupport χ) :=
    hχc.isCompact.image_of_continuousOn (C.isCh_Φ.differentiableOn.continuousOn.mono hχs)
  have hvU_mem : W1p.restrictL (inf_le_left : Ω₀ ⊓ C.U ≤ Ω₀) v_Ω ∈
      w1p0Submodule volume (Ω₀ ⊓ C.U) 2 :=
    W1p.restrictL_mem_w1p0Submodule_of_isCompact hK_cpt hK_sub hvΩ_mem hvΩ_zero
  have hvV_mem : chartPullbackW1p C v_Ω ∈ w1p0Submodule volume (C.V ⊓ euclidHalfSpace) 2 :=
    W1p.compL_mem_w1p0Submodule_of_leftInvOn C.Φ ENNReal.ofNat_ne_top hChΦ.differentiableOn
      hChΦ.injOn hChΦ.mapsTo hChΦ.norm_fderiv_le hChΦ.pos hChΦ.le_abs_det
      hChΨ.differentiableOn.continuousOn hChΨ.mapsTo (C.leftInvOn.mono inter_subset_left) hvU_mem
  refine ⟨⟨chartPullbackW1p C v_Ω, hvV_mem⟩, ?_⟩
  have hv_smul := hChΦ.ae_comp (ae_restrict_of_ae_restrict_of_subset
    (inter_subset_left : ((Ω₀ ⊓ C.U : Opens Euclid3) : Set Euclid3) ⊆ Ω₀)
    (W1p.value_contDiffSMul_ae hθ_cd hM (fun z _ ↦ hθM z) (fun z _ ↦ hgθM z)
      (u : W1p volume Ω₀ 2)))
  filter_upwards [value_chartPullbackW1p_ae C v_Ω,
    value_chartPullbackW1p_ae C (u : W1p volume Ω₀ 2), hv_smul,
    ae_restrict_mem (C.V ⊓ euclidHalfSpace).isOpen.measurableSet] with y h1 h2 h3 hyV
  rw [h1, h2, h3, smul_eq_mul, hθ_U (C.Φ y) (C.isCh_Φ.mapsTo hyV.1), C.leftInvOn hyV.1]

private lemma pullback_w22_ball_of_halfSpace {Ω₀ : Opens Euclid3} {ψ : Euclid3 → ℝ}
    {x₀ : Euclid3} (C : SmoothBoundaryChart Ω₀ ψ x₀) (u : W1p volume Ω₀ 2)
    {V' : Opens Euclid3} (hV'_x₀ : C.Ψ x₀ ∈ (V' : Set Euclid3))
    (W' : Wkp volume (C.V ⊓ euclidHalfSpace ⊓ V') 2 2)
    (hW' : Wkp.lowerOrder 1 W' =
      W1p.restrictL (inf_le_left : C.V ⊓ euclidHalfSpace ⊓ V' ≤ C.V ⊓ euclidHalfSpace)
        (chartPullbackW1p C u)) :
    ∃ r > 0, ∃ Wx : Wkp volume (Ω₀ ⊓ ⟨ball x₀ r, isOpen_ball⟩) 2 2,
      Wkp.lowerOrder 1 Wx =
        W1p.restrictL (inf_le_left : Ω₀ ⊓ ⟨ball x₀ r, isOpen_ball⟩ ≤ Ω₀) u := by
  have hx₀_U' : x₀ ∈ (C.U : Set Euclid3) ∩ C.Ψ ⁻¹' (V' : Set Euclid3) := ⟨C.x₀_mem_U, hV'_x₀⟩
  have hU'_open : IsOpen ((C.U : Set Euclid3) ∩ C.Ψ ⁻¹' (V' : Set Euclid3)) :=
    C.U.isOpen.inter (V'.isOpen.preimage C.Ψ_contDiff.continuous)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU'_open x₀ hx₀_U'
  let B_r : Opens Euclid3 := ⟨ball x₀ r, isOpen_ball⟩
  have hB_maps : MapsTo C.Ψ ((Ω₀ ⊓ B_r : Opens Euclid3) : Set Euclid3)
      ((C.V ⊓ euclidHalfSpace ⊓ V' : Opens Euclid3) : Set Euclid3) := fun z hz ↦ by
    have hz' := hr_sub hz.2
    exact ⟨C.mapsTo_Ψ_inter ⟨hz.1, hz'.1⟩, hz'.2⟩
  have hChΨ_B : Wkp.IsChangeOfVariables 2 (Ω₀ ⊓ B_r) (C.V ⊓ euclidHalfSpace ⊓ V')
      C.Ψ C.derivBoundPsi C.detLowerPsi :=
    { contDiffOn := C.isCh_Ψ.contDiffOn.mono (fun z hz ↦ (hr_sub hz.2).1)
      differentiableOn := C.isCh_Ψ.differentiableOn.mono (fun z hz ↦ (hr_sub hz.2).1)
      injOn := C.isCh_Ψ.injOn.mono (fun z hz ↦ (hr_sub hz.2).1)
      mapsTo := hB_maps
      norm_iteratedFDeriv_le := fun i hi hik z hz ↦
        C.isCh_Ψ.norm_iteratedFDeriv_le i hi hik z (hr_sub hz.2).1
      pos := C.isCh_Ψ.pos
      le_abs_det := fun z hz ↦ C.isCh_Ψ.le_abs_det z (hr_sub hz.2).1 }
  let Wx : Wkp volume (Ω₀ ⊓ B_r) 2 2 := Wkp.compL hChΨ_B ENNReal.ofNat_ne_top W'
  refine ⟨r, hr_pos, Wx, ?_⟩
  apply W1p.ext_value
  apply Lp.ext
  have hlow_val : W1p.value (Wkp.lowerOrder 1 Wx) = Wkp.value 2 Wx :=
    (Wkp.value_one (Wkp.lowerOrder 1 Wx)).symm.trans (Wkp.value_succ 1 Wx).symm
  rw [hlow_val]
  have hW'_val : Wkp.value 2 W' =
      W1p.value (W1p.restrictL (inf_le_left : C.V ⊓ euclidHalfSpace ⊓ V' ≤ C.V ⊓ euclidHalfSpace)
        (chartPullbackW1p C u)) :=
    (Wkp.value_succ 1 W').trans (by rw [hW']; exact Wkp.value_one _)
  have hW'_ae : Wkp.value 2 W' =ᵐ[volume.restrict
      ((C.V ⊓ euclidHalfSpace ⊓ V' : Opens Euclid3) : Set Euclid3)]
      fun y ↦ W1p.value u (C.Φ y) := by
    rw [hW'_val]
    filter_upwards [W1p.value_restrictL_ae
        (inf_le_left : C.V ⊓ euclidHalfSpace ⊓ V' ≤ C.V ⊓ euclidHalfSpace) (chartPullbackW1p C u),
      ae_restrict_of_ae_restrict_of_subset
        (inter_subset_left : ((C.V ⊓ euclidHalfSpace ⊓ V' : Opens Euclid3) : Set Euclid3) ⊆
          (C.V ⊓ euclidHalfSpace : Opens Euclid3))
        (value_chartPullbackW1p_ae C u)] with y h1 h2
    rw [h1, h2]
  filter_upwards [Wkp.value_compL_ae hChΨ_B ENNReal.ofNat_ne_top W',
    hChΨ_B.ae_comp hW'_ae,
    W1p.value_restrictL_ae (inf_le_left : Ω₀ ⊓ B_r ≤ Ω₀) u,
    ae_restrict_mem (Ω₀ ⊓ B_r).isOpen.measurableSet] with z h1 h2 h3 hz
  rw [h1, h2, C.rightInvOn (hr_sub hz.2).1, h3]

private lemma exists_w22_boundary_ball {Ω₀ : Opens Euclid3} {ψ : Euclid3 → ℝ}
    (hΩ : SmoothConvexDomain Ω₀ ψ) {x₀ : Euclid3} (hx₀ : x₀ ∈ frontier (Ω₀ : Set Euclid3))
    {f : Lp ℝ 2 (volume.restrict (Ω₀ : Set Euclid3))} {u : W1p0 volume Ω₀ 2}
    (hu : PDE.IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 f u) :
    ∃ r > 0, ∃ Wx : Wkp volume (Ω₀ ⊓ ⟨ball x₀ r, isOpen_ball⟩) 2 2,
      Wkp.lowerOrder 1 Wx =
        W1p.restrictL (inf_le_left : Ω₀ ⊓ ⟨ball x₀ r, isOpen_ball⟩ ≤ Ω₀)
          (u : W1p volume Ω₀ 2) := by
  obtain ⟨C⟩ := exists_smoothBoundaryChart hΩ hx₀
  obtain ⟨f', hu_V⟩ := pullback_weakSolution_halfSpace C hu
  have hu0_V : ∀ χ : Euclid3 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ (C.V : Set Euclid3) →
      ∃ v : W1p0 volume (C.V ⊓ euclidHalfSpace) 2,
        W1p.value (v : W1p volume (C.V ⊓ euclidHalfSpace) 2) =ᵐ[volume.restrict
            ((C.V ⊓ euclidHalfSpace : Opens Euclid3) : Set Euclid3)]
          fun y ↦ χ y * W1p.value (chartPullbackW1p C (u : W1p volume Ω₀ 2)) y :=
    fun _ hχ hχc hχs ↦ pullback_zeroBoundary_halfSpace C u hχ hχc hχs
  let V' : Opens Euclid3 := ⟨ball (0 : Euclid3) (C.ρ / 2), isOpen_ball⟩
  have hV'_cpt : IsCompact (closure (V' : Set Euclid3)) :=
    (isCompact_closedBall (0 : Euclid3) (C.ρ / 2)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hV'_sub : closure (V' : Set Euclid3) ⊆ (C.V : Set Euclid3) := by
    rw [C.V_eq]
    exact closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self C.hρ))
  have hν_ne : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : Euclid3 ↦ v 0) h
    simp at h0
  have hH_mem : ∀ y : Euclid3, y ∈ euclidHalfSpace ↔
      (0 : ℝ) < ⟪y, EuclideanSpace.single (0 : Fin 3) (1 : ℝ)⟫ := fun y ↦ by
    change 0 < y 0 ↔ 0 < ⟪y, EuclideanSpace.single (0 : Fin 3) (1 : ℝ)⟫
    simp [EuclideanSpace.inner_single_right]
  have hVH_inter : ((C.V ⊓ euclidHalfSpace : Opens Euclid3) : Set Euclid3) ∩ (C.V : Set Euclid3) =
      (euclidHalfSpace : Set Euclid3) ∩ (C.V : Set Euclid3) := by
    ext y
    simp only [Opens.coe_inf, mem_inter_iff]
    tauto
  have ha_VH : PDE.UniformlyEllipticOn
      (((C.V ⊓ euclidHalfSpace : Opens Euclid3) : Set Euclid3) ∩ (C.V : Set Euclid3))
      (PDE.pullbackPrincipal C.Φ (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ))) C.lam' C.Lam' := by
    rw [PDE.uniformlyEllipticOn_iff]
    have h := PDE.uniformlyEllipticOn_iff.mp C.elliptic
    exact ⟨h.1, h.2.1, fun _ hy ↦ h.2.2 hy.1⟩
  have hK_VH : LipschitzOnWith C.K
      (fun y ↦ PDE.matrixBilinearForm
        (PDE.pullbackPrincipal C.Φ (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) y))
      (((C.V ⊓ euclidHalfSpace : Opens Euclid3) : Set Euclid3) ∩ (C.V : Set Euclid3)) :=
    C.lipschitz.mono inter_subset_right
  obtain ⟨W', hW'⟩ := ha_VH.exists_lowerOrder_eq_restrictL_of_halfSpace
    (c₀ := (0 : ℝ)) (H := euclidHalfSpace) (V := V') hν_ne hH_mem hVH_inter hK_VH
    MemLp.zero MemLp.zero hu_V hu0_V hV'_cpt hV'_sub
  have hV'_x₀ : C.Ψ x₀ ∈ (V' : Set Euclid3) := by
    change dist (C.Ψ x₀) 0 < C.ρ / 2
    simp [C.Ψ_x₀, half_pos C.hρ]
  exact pullback_w22_ball_of_halfSpace C (u : W1p volume Ω₀ 2) hV'_x₀ W' hW'

private lemma exists_w22_interior_ball {Ω₀ : Opens Euclid3} {x : Euclid3}
    (hxΩ : x ∈ (Ω₀ : Set Euclid3))
    {f : Lp ℝ 2 (volume.restrict (Ω₀ : Set Euclid3))} {u : W1p0 volume Ω₀ 2}
    (hu : PDE.IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 f u) :
    ∃ r > 0, ∃ Wx : Wkp volume (Ω₀ ⊓ ⟨ball x r, isOpen_ball⟩) 2 2,
      Wkp.lowerOrder 1 Wx =
        W1p.restrictL (inf_le_left : Ω₀ ⊓ ⟨ball x r, isOpen_ball⟩ ≤ Ω₀)
          (u : W1p volume Ω₀ 2) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp Ω₀.isOpen x hxΩ
  let B : Opens Euclid3 := ⟨ball x (δ / 2), isOpen_ball⟩
  have hBcl : closure (B : Set Euclid3) ⊆ (Ω₀ : Set Euclid3) :=
    closure_ball_subset_closedBall.trans
      ((closedBall_subset_ball (half_lt_self hδ)).trans hball)
  have hA1 : ∀ ξ : Euclid3, (1 : ℝ) * ‖ξ‖ ^ 2 ≤
      dotProduct (ξ : Fin 3 → ℝ) (Matrix.mulVec (1 : Matrix (Fin 3) (Fin 3) ℝ) ξ) := by
    intro ξ
    simp only [one_mul, Matrix.one_mulVec]
    rw [dotProduct_ofLp_eq_inner, real_inner_self_eq_norm_sq]
  obtain ⟨U_loc, hU_loc⟩ := PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL
    (A := (1 : Matrix (Fin 3) (Fin 3) ℝ)) (lam := 1) one_pos hA1 MemLp.zero MemLp.zero
    ((PDE.isWeakSolutionDirichlet_iff f u).mp hu)
    ((isCompact_closedBall x (δ / 2)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall) hBcl
  refine ⟨δ / 2, half_pos hδ, Wkp.restrictL (inf_le_right : Ω₀ ⊓ B ≤ B) 2 U_loc, ?_⟩
  rw [Wkp.lowerOrder_restrictL, hU_loc, Wkp.restrictL_one]
  exact W1p.restrictL_restrictL
    (SetLike.coe_subset_coe.mp (subset_closure.trans hBcl))
    (inf_le_right : Ω₀ ⊓ B ≤ B) (u : W1p volume Ω₀ 2)

/-- **Global $W^{2,2}(\Omega_0)$ regularity on a smooth convex domain.**
Every weak homogeneous Dirichlet solution `u ∈ H¹₀(Ω₀)` of `-Δu = f ∈ L²(Ω₀)` on a
`SmoothConvexDomain Ω₀ ψ` is the first-order part of an element `W ∈ W^{2,2}(Ω₀)`. -/
theorem exists_w22_of_isWeakSolutionDirichlet_smoothConvexDomain
    {Ω₀ : Opens Euclid3} {ψ : Euclid3 → ℝ} (hΩ : SmoothConvexDomain Ω₀ ψ)
    {f : Lp ℝ 2 (volume.restrict (Ω₀ : Set Euclid3))} {u : W1p0 volume Ω₀ 2}
    (hu : PDE.IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 f u) :
    ∃ W : Wkp volume Ω₀ 2 2, Wkp.lowerOrder 1 W = (u : W1p volume Ω₀ 2) := by
  obtain ⟨R, hR⟩ := hΩ.isBounded.isCompact_closure.isBounded.subset_ball (0 : Euclid3)
  let B_big : Opens Euclid3 := ⟨ball (0 : Euclid3) R, isOpen_ball⟩
  have hΩ_sub_B : Ω₀ ≤ B_big := fun x hx ↦ hR (subset_closure hx)
  have hB_cpt : IsCompact (closure (B_big : Set Euclid3)) :=
    (isCompact_closedBall (0 : Euclid3) R).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hpt : ∀ x ∈ closure (B_big : Set Euclid3),
      ∃ r > 0, ∃ Wx : Wkp volume (Ω₀ ⊓ ⟨ball x r, isOpen_ball⟩) 2 2,
        Wkp.lowerOrder 1 Wx =
          W1p.restrictL (inf_le_left : Ω₀ ⊓ ⟨ball x r, isOpen_ball⟩ ≤ Ω₀)
            (u : W1p volume Ω₀ 2) := by
    intro x _
    by_cases hxΩ : x ∈ (Ω₀ : Set Euclid3)
    · exact exists_w22_interior_ball hxΩ hu
    · by_cases hxcl : x ∈ closure (Ω₀ : Set Euclid3)
      · have hxfr : x ∈ frontier (Ω₀ : Set Euclid3) := by
          rw [Ω₀.isOpen.frontier_eq]
          exact ⟨hxcl, hxΩ⟩
        exact exists_w22_boundary_ball hΩ hxfr hu
      · obtain ⟨δ, hδ, hball⟩ :=
          Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hxcl
        refine ⟨δ, hδ, exists_w22_empty_ball ?_ (u : W1p volume Ω₀ 2)⟩
        ext z
        simp only [Opens.coe_inf, Opens.coe_mk, mem_inter_iff, mem_empty_iff_false, iff_false,
          not_and]
        intro hzΩ hzB
        exact hball hzB (subset_closure hzΩ)
  obtain ⟨W_big, hW_big⟩ := exists_w22_glue_of_pointwise hB_cpt hpt
  have hle : Ω₀ ≤ Ω₀ ⊓ B_big := le_inf le_rfl hΩ_sub_B
  refine ⟨Wkp.restrictL hle 2 W_big, ?_⟩
  rw [Wkp.lowerOrder_restrictL, hW_big, Wkp.restrictL_one]
  exact (W1p.restrictL_restrictL (inf_le_left : Ω₀ ⊓ B_big ≤ Ω₀) hle
    (u : W1p volume Ω₀ 2)).trans (W1p.restrictL_self (u : W1p volume Ω₀ 2))

end GlobalW22Regularity

end MeasureTheory
