module

public import PaperLib.Geometry.AffineDifferentialGeometry.AffineSphere
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Symmetric
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Affine Invariance of Graph Hessians and Rank-2 Quadratic Normal Forms

Develops the affine transformation theory of the second fundamental derivative (graph Hessian) of
smooth hypersurface graphs $u = f(x)$ in $E \times \mathbb{R}$ (`TauCeti.mongeGraph`), proves
invariance of Hessian rank under local affine graph equivalences and constancy on affinely
homogeneous neighborhoods, and classifies rank-2 quadratic forms in $\mathbb{R}^3$ into the
hyperbolic ($x_0 x_1$) and elliptic ($x_0^2 + x_1^2$) normal forms.

## Main declarations

- `Affine.graphHessian`, `Affine.hessianRank`, `Affine.hessianMatrix`: second-derivative bilinear
  map on a finite-dimensional real normed space, its rank, and its coordinate matrix on
  $\mathbb{R}^n$.
- `Affine.IsLocalAffineGraphEquiv`, `Affine.IsLocallyAffinelyHomogeneousAt`: local affine graph
  equivalence preserving `TauCeti.mongeGraph` and local affine homogeneity.
- `Affine.IsLocalAffineGraphEquiv.hessian_congr`,
  `Affine.IsLocalAffineGraphEquiv.hessianRank_eq`,
  `Affine.IsLocalAffineGraphEquiv.hessianMatrix_congr`,
  `Affine.IsLocallyAffinelyHomogeneousAt.hessianRank_eq_on`: affine congruence law
  $D^2 g(y_0)(L u, L v) = \lambda\, D^2 f(x_0)(u, v)$ with $\lambda \neq 0$, invariance of Hessian
  rank, and constancy of Hessian rank on locally homogeneous neighborhoods.
- `Affine.quadForm2a`, `Affine.quadForm2b`, `Affine.rank_two_symmetric_congr_dichotomy`,
  `Affine.not_isLocalAffineGraphEquiv_quadForm2a_quadForm2b`: normal forms $x_0 x_1$ and
  $x_0^2 + x_1^2$, complete classification of rank-2 real $3 \times 3$ symmetric matrices up to
  signed congruence, and mutual affine inequivalence of the hyperbolic and elliptic branches.
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff Matrix

namespace Affine

section GeneralSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Hessian of a scalar function `f : E → ℝ` at `x : E`, packaged as an `ℝ`-linear map
`E →ₗ[ℝ] E →ₗ[ℝ] ℝ`. -/
noncomputable def graphHessian (f : E → ℝ) (x : E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ where
  toFun u := (fderiv ℝ (fderiv ℝ f) x u).toLinearMap
  map_add' u₁ u₂ := by ext v; simp
  map_smul' c u := by ext v; simp

/-- Definitional unfolding of `Affine.graphHessian`. -/
theorem graphHessian_def (f : E → ℝ) (x : E) :
    graphHessian f x =
      { toFun := fun u ↦ (fderiv ℝ (fderiv ℝ f) x u).toLinearMap
        map_add' := fun u₁ u₂ ↦ by ext v; simp
        map_smul' := fun c u ↦ by ext v; simp } := rfl

@[simp, grind =]
theorem graphHessian_apply (f : E → ℝ) (x u v : E) :
    graphHessian f x u v = fderiv ℝ (fderiv ℝ f) x u v := rfl

/-- Symmetry of `Affine.graphHessian` at a `C²` point. -/
theorem graphHessian_comm {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    graphHessian f x u v = graphHessian f x v u :=
  (hf.isSymmSndFDerivAt (by simp)).eq u v

/-- The Hessian rank of `f : E → ℝ` at `x : E`, defined as the dimension of the image of
`Affine.graphHessian f x`. -/
noncomputable def hessianRank (f : E → ℝ) (x : E) : ℕ :=
  Module.finrank ℝ (LinearMap.range (graphHessian f x))

/-- Definitional unfolding of `Affine.hessianRank`. -/
theorem hessianRank_def (f : E → ℝ) (x : E) :
    hessianRank f x = Module.finrank ℝ (LinearMap.range (graphHessian f x)) := rfl

/-- Local affine graph equivalence: an affine automorphism `A` of `E × ℝ` carries the graph
`TauCeti.mongeGraph f x = (x, f x)` near `x₀` onto `(φ x, g (φ x))` near `y₀` for a `C²`
diffeomorphism `φ` with `φ x₀ = y₀`. -/
def IsLocalAffineGraphEquiv (A : (E × ℝ) ≃ᵃ[ℝ] (E × ℝ)) (f g : E → ℝ) (x₀ y₀ : E) : Prop :=
  ∃ (φ : E → E) (L : E ≃L[ℝ] E),
    ContDiffAt ℝ 2 φ x₀ ∧ HasFDerivAt φ (L : E →L[ℝ] E) x₀ ∧ φ x₀ = y₀ ∧
      ∀ᶠ x in 𝓝 x₀, A (TauCeti.mongeGraph f x) = TauCeti.mongeGraph g (φ x)

/-- Definitional unfolding of `Affine.IsLocalAffineGraphEquiv`. -/
theorem isLocalAffineGraphEquiv_def (A : (E × ℝ) ≃ᵃ[ℝ] (E × ℝ)) (f g : E → ℝ) (x₀ y₀ : E) :
    IsLocalAffineGraphEquiv A f g x₀ y₀ =
      (∃ (φ : E → E) (L : E ≃L[ℝ] E),
        ContDiffAt ℝ 2 φ x₀ ∧ HasFDerivAt φ (L : E →L[ℝ] E) x₀ ∧ φ x₀ = y₀ ∧
          ∀ᶠ x in 𝓝 x₀, A (TauCeti.mongeGraph f x) = TauCeti.mongeGraph g (φ x)) := rfl

/-- Local affine homogeneity of a graph `u = f(x)` near `x₀`: every nearby base point `x ∈ U` is
carried to `(x, f x)` from `(x₀, f x₀)` by some local affine graph equivalence. -/
def IsLocallyAffinelyHomogeneousAt (f : E → ℝ) (x₀ : E) : Prop :=
  ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧
    ∀ x ∈ U, ∃ A : (E × ℝ) ≃ᵃ[ℝ] (E × ℝ), IsLocalAffineGraphEquiv A f f x₀ x

/-- Definitional unfolding of `Affine.IsLocallyAffinelyHomogeneousAt`. -/
theorem isLocallyAffinelyHomogeneousAt_def (f : E → ℝ) (x₀ : E) :
    IsLocallyAffinelyHomogeneousAt f x₀ =
      (∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧
        ∀ x ∈ U, ∃ A : (E × ℝ) ≃ᵃ[ℝ] (E × ℝ), IsLocalAffineGraphEquiv A f f x₀ x) := rfl

private lemma affineEquiv_apply_eq_linear_add (A : (E × ℝ) ≃ᵃ[ℝ] (E × ℝ)) (p : E × ℝ) :
    A p = A.linear p + A 0 := by
  have hp : A p = A (p +ᵥ (0 : E × ℝ)) := by simp
  rw [hp, AffineEquiv.map_vadd]
  rfl

private lemma linear_fderiv_eq_of_isLocalAffineGraphEquiv [FiniteDimensional ℝ E]
    {A : (E × ℝ) ≃ᵃ[ℝ] (E × ℝ)} {f g : E → ℝ} {x₀ y₀ : E}
    {φ : E → E} {L : E ≃L[ℝ] E}
    (hφ_deriv : HasFDerivAt φ (L : E →L[ℝ] E) x₀) (hφ0 : φ x₀ = y₀)
    (heq : ∀ᶠ x in 𝓝 x₀, A (TauCeti.mongeGraph f x) = TauCeti.mongeGraph g (φ x))
    (hf : DifferentiableAt ℝ f x₀) (hg : DifferentiableAt ℝ g y₀) :
    ∀ v : E, A.linear (v, fderiv ℝ f x₀ v) = (L v, fderiv ℝ g y₀ (L v)) := by
  have hA_diff : HasFDerivAt (fun x ↦ A (TauCeti.mongeGraph f x))
      (A.linear.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ f x₀))) x₀ := by
    have hpair : HasFDerivAt (fun x : E ↦ (x, f x))
        ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ f x₀)) x₀ :=
      (hasFDerivAt_id x₀).prodMk hf.hasFDerivAt
    have hpair' : HasFDerivAt (TauCeti.mongeGraph f)
        ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ f x₀)) x₀ := by
      simpa only [TauCeti.mongeGraph_def, id_def] using hpair
    have hA_clm : HasFDerivAt (fun p : E × ℝ ↦ A p)
        A.linear.toContinuousLinearMap (TauCeti.mongeGraph f x₀) := by
      have haff : (fun p : E × ℝ ↦ A p) =
          fun p ↦ A.linear.toContinuousLinearMap p + A 0 := by
        ext p
        · exact congrArg Prod.fst (affineEquiv_apply_eq_linear_add A p)
        · exact congrArg Prod.snd (affineEquiv_apply_eq_linear_add A p)
      rw [haff]
      exact A.linear.toContinuousLinearMap.hasFDerivAt.add_const (A 0)
    exact hA_clm.comp x₀ hpair'
  have hrhs_diff : HasFDerivAt (fun x ↦ TauCeti.mongeGraph g (φ x))
      ((L : E →L[ℝ] E).prod ((fderiv ℝ g y₀).comp (L : E →L[ℝ] E))) x₀ := by
    have hgφ : HasFDerivAt (fun x ↦ g (φ x)) ((fderiv ℝ g y₀).comp (L : E →L[ℝ] E)) x₀ := by
      have hg' : HasFDerivAt g (fderiv ℝ g y₀) (φ x₀) := hφ0 ▸ hg.hasFDerivAt
      exact hg'.comp x₀ hφ_deriv
    have hprod := hφ_deriv.prodMk hgφ
    simpa only [TauCeti.mongeGraph_def] using hprod
  have hderiv_eq := hA_diff.unique (hrhs_diff.congr_of_eventuallyEq heq)
  intro v
  exact DFunLike.congr_fun hderiv_eq v

private lemma vertical_factor_ne_zero_of_isLocalAffineGraphEquiv [FiniteDimensional ℝ E]
    {A : (E × ℝ) ≃ᵃ[ℝ] (E × ℝ)} {f g : E → ℝ} {x₀ y₀ : E}
    {φ : E → E} {L : E ≃L[ℝ] E}
    (hφ_deriv : HasFDerivAt φ (L : E →L[ℝ] E) x₀) (hφ0 : φ x₀ = y₀)
    (heq : ∀ᶠ x in 𝓝 x₀, A (TauCeti.mongeGraph f x) = TauCeti.mongeGraph g (φ x))
    (hf : DifferentiableAt ℝ f x₀) (hg : DifferentiableAt ℝ g y₀) :
    (A.linear (0, 1)).2 - fderiv ℝ g y₀ (A.linear (0, 1)).1 ≠ 0 := by
  let ξ : (E × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ p.2 - fderiv ℝ g y₀ p.1
      map_add' := fun p q ↦ by simp; ring
      map_smul' := fun c p ↦ by simp; ring }
  let η : (E × ℝ) →ₗ[ℝ] ℝ := ξ.comp A.linear.toLinearMap
  intro hzero
  have hη_vert : η (0, 1) = 0 := hzero
  have hη_tan : ∀ v : E, η (v, fderiv ℝ f x₀ v) = 0 := fun v ↦ by
    change ξ (A.linear (v, fderiv ℝ f x₀ v)) = 0
    rw [linear_fderiv_eq_of_isLocalAffineGraphEquiv hφ_deriv hφ0 heq hf hg v]
    change fderiv ℝ g y₀ (L v) - fderiv ℝ g y₀ (L v) = 0
    ring
  have hη_all : η = 0 := by
    ext v
    · have hp : (v, (0 : ℝ)) = (v, fderiv ℝ f x₀ v) +
          (0 - fderiv ℝ f x₀ v) • ((0 : E), (1 : ℝ)) := by
        ext <;> simp
      change η (v, 0) = 0
      rw [hp, map_add, map_smul, hη_tan v, hη_vert, smul_zero, add_zero]
    · change η (0, 1) = 0
      exact hη_vert
  have hη_val := LinearMap.congr_fun hη_all (A.linear.symm (0, 1))
  change ξ (A.linear (A.linear.symm (0, 1))) = 0 at hη_val
  rw [LinearEquiv.apply_symm_apply] at hη_val
  change (1 : ℝ) - fderiv ℝ g y₀ 0 = 0 at hη_val
  simp at hη_val

private lemma fderiv_fderiv_affine_add_smul
    {f : E → ℝ} {x₀ : E} (hf : ContDiffAt ℝ 2 f x₀)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E →L[ℝ] F) (b c : F) (u v : E) :
    fderiv ℝ (fderiv ℝ (fun x ↦ M x + f x • b + c)) x₀ u v =
      (fderiv ℝ (fderiv ℝ f) x₀ u v) • b := by
  let S : ℝ →L[ℝ] F := (ContinuousLinearMap.id ℝ ℝ).smulRight b
  have hev_f : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt (by norm_num)
  have hev_fd : fderiv ℝ (fun x ↦ M x + f x • b + c) =ᶠ[𝓝 x₀]
      fun x ↦ M + S.comp (fderiv ℝ f x) := by
    filter_upwards [hev_f] with x hx
    have hS : HasFDerivAt (fun y ↦ f y • b) (S.comp (fderiv ℝ f x)) x :=
      S.hasFDerivAt.comp x hx.hasFDerivAt
    exact ((M.hasFDerivAt.add hS).add_const c).fderiv
  rw [hev_fd.fderiv_eq]
  have hcomp : HasFDerivAt (fun x ↦ M + S.comp (fderiv ℝ f x))
      ((ContinuousLinearMap.compL ℝ E ℝ F S).comp (fderiv ℝ (fderiv ℝ f) x₀)) x₀ :=
    ((ContinuousLinearMap.compL ℝ E ℝ F S).hasFDerivAt.comp x₀
      (hf.hasFDerivAt_fderiv le_rfl)).const_add M
  rw [hcomp.fderiv]
  rfl

private lemma fderiv_fderiv_congr_of_eventuallyEq
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h₁ h₂ : E → F} {x₀ : E} (heq : h₁ =ᶠ[𝓝 x₀] h₂) :
    fderiv ℝ (fderiv ℝ h₁) x₀ = fderiv ℝ (fderiv ℝ h₂) x₀ :=
  Filter.EventuallyEq.fderiv_eq (heq.eventuallyEq_nhds.mono fun _ hy ↦ hy.fderiv_eq)

/-- **Affine Hessian Congruence Law**: if an affine automorphism `A` of `E × ℝ` maps the graph of
`f` near `x₀` to the graph of `g` near `y₀` via a `C²` diffeomorphism `φ` with derivative
`L : E ≃L[ℝ] E`, then the scalar factor `λ = (A.linear (0, 1)).2 - Dg(y₀)(A.linear (0, 1)).1` is
nonzero and `graphHessian g y₀ (L u) (L v) = λ * graphHessian f x₀ u v` for all `u, v : E`. -/
theorem IsLocalAffineGraphEquiv.hessian_congr [FiniteDimensional ℝ E]
    {A : (E × ℝ) ≃ᵃ[ℝ] (E × ℝ)} {f g : E → ℝ} {x₀ y₀ : E}
    (heq : IsLocalAffineGraphEquiv A f g x₀ y₀)
    (hf : ContDiffAt ℝ 2 f x₀) (hg : ContDiffAt ℝ 2 g y₀) :
    ∃ (L : E ≃L[ℝ] E) (lam : ℝ),
      lam ≠ 0 ∧
        ∀ u v : E, graphHessian g y₀ (L u) (L v) = lam * graphHessian f x₀ u v := by
  rcases heq with ⟨φ, L, hφ_cd, hφ_fd, hφ0, hgr⟩
  have hf1 : DifferentiableAt ℝ f x₀ := hf.differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ g y₀ := hg.differentiableAt (by norm_num)
  let b : E := (A.linear (0, 1)).1
  let d : ℝ := (A.linear (0, 1)).2
  let lam : ℝ := d - fderiv ℝ g y₀ b
  have hlam : lam ≠ 0 :=
    vertical_factor_ne_zero_of_isLocalAffineGraphEquiv hφ_fd hφ0 hgr hf1 hg1
  refine ⟨L, lam, hlam, fun u v ↦ ?_⟩
  let M₁ : E →L[ℝ] E := (ContinuousLinearMap.fst ℝ E ℝ).comp
    (A.linear.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E ℝ))
  let M₂ : E →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ E ℝ).comp
    (A.linear.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E ℝ))
  have hsplit_eq : ∀ x : E, A (TauCeti.mongeGraph f x) =
      (M₁ x + f x • b + (A 0).1, M₂ x + f x • d + (A 0).2) := by
    intro x
    have hp : A (TauCeti.mongeGraph f x) = A.linear (x, f x) + A 0 := by
      simpa only [TauCeti.mongeGraph_apply] using affineEquiv_apply_eq_linear_add A (x, f x)
    have hlin : A.linear (x, f x) = A.linear (x, 0) + f x • A.linear (0, 1) := by
      have hsp : (x, f x) = ((x, (0 : ℝ)) : E × ℝ) + f x • ((0 : E), (1 : ℝ)) := by
        ext <;> simp
      conv_lhs => rw [hsp]
      rw [map_add, map_smul]
    rw [hp, hlin]
    ext <;> simp [M₁, M₂, b, d]
  have hφ_ev : φ =ᶠ[𝓝 x₀] fun x ↦ M₁ x + f x • b + (A 0).1 :=
    hgr.mono fun x hx ↦ by
      have h1 := congrArg Prod.fst hx
      rw [hsplit_eq x, TauCeti.mongeGraph_apply] at h1
      exact h1.symm
  have hgφ_ev : (fun x ↦ g (φ x)) =ᶠ[𝓝 x₀] fun x ↦ M₂ x + f x • d + (A 0).2 :=
    hgr.mono fun x hx ↦ by
      have h2 := congrArg Prod.snd hx
      rw [hsplit_eq x, TauCeti.mongeGraph_apply] at h2
      exact h2.symm
  have hD2_φ : fderiv ℝ (fderiv ℝ φ) x₀ u v = (fderiv ℝ (fderiv ℝ f) x₀ u v) • b := by
    rw [fderiv_fderiv_congr_of_eventuallyEq hφ_ev,
      fderiv_fderiv_affine_add_smul hf M₁ b (A 0).1 u v]
  have hD2_gφ : fderiv ℝ (fderiv ℝ (g ∘ φ)) x₀ u v = d * fderiv ℝ (fderiv ℝ f) x₀ u v := by
    change fderiv ℝ (fderiv ℝ (fun x ↦ g (φ x))) x₀ u v = _
    rw [fderiv_fderiv_congr_of_eventuallyEq hgφ_ev,
      fderiv_fderiv_affine_add_smul hf M₂ d (A 0).2 u v]
    simp [smul_eq_mul, mul_comm]
  have hchain := TauCeti.fderiv_fderiv_comp_apply (hφ0 ▸ hg) hφ_cd u v
  rw [hφ0, hφ_fd.fderiv, hD2_φ, hD2_gφ, map_smul, smul_eq_mul] at hchain
  have hchain' : d * graphHessian f x₀ u v =
      graphHessian g y₀ (L u) (L v) + graphHessian f x₀ u v * fderiv ℝ g y₀ b := hchain
  have hlam' : lam * graphHessian f x₀ u v =
      d * graphHessian f x₀ u v - graphHessian f x₀ u v * fderiv ℝ g y₀ b := by
    dsimp only [lam]; ring
  linarith

/-- **Affine Invariance of Graph Hessian Rank**: a local affine graph equivalence preserves
`Affine.hessianRank`. -/
theorem IsLocalAffineGraphEquiv.hessianRank_eq [FiniteDimensional ℝ E]
    {A : (E × ℝ) ≃ᵃ[ℝ] (E × ℝ)} {f g : E → ℝ} {x₀ y₀ : E}
    (heq : IsLocalAffineGraphEquiv A f g x₀ y₀)
    (hf : ContDiffAt ℝ 2 f x₀) (hg : ContDiffAt ℝ 2 g y₀) :
    hessianRank g y₀ = hessianRank f x₀ := by
  rcases heq.hessian_congr hf hg with ⟨L, lam, hlam, hcongr⟩
  let eDual : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →ₗ[ℝ] ℝ) :=
    { toFun := fun ℓ ↦ lam • (ℓ.comp L.symm.toLinearMap)
      invFun := fun ℓ ↦ lam⁻¹ • (ℓ.comp L.toLinearMap)
      map_add' := fun ℓ₁ ℓ₂ ↦ by ext v; simp [mul_add]
      map_smul' := fun c ℓ ↦ by ext v; simp; ring
      left_inv := fun ℓ ↦ by ext v; simp [hlam]
      right_inv := fun ℓ ↦ by ext v; simp [hlam] }
  have himg : LinearMap.range (graphHessian g y₀) =
      Submodule.map eDual.toLinearMap (LinearMap.range (graphHessian f x₀)) := by
    ext ℓ
    simp only [LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨graphHessian f x₀ (L.symm w), ⟨L.symm w, rfl⟩, ?_⟩
      ext v
      simp only [eDual, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
        LinearMap.comp_apply, smul_eq_mul]
      simpa using (hcongr (L.symm w) (L.symm v)).symm
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨L u, ?_⟩
      ext v
      simp only [eDual, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
        LinearMap.comp_apply, smul_eq_mul]
      have hc := hcongr u (L.symm v)
      simpa using hc
  rw [hessianRank_def, hessianRank_def, himg, LinearEquiv.finrank_map_eq]

/-- Local affine homogeneity implies constant Hessian rank on a homogeneous neighborhood. -/
theorem IsLocallyAffinelyHomogeneousAt.hessianRank_eq_on [FiniteDimensional ℝ E]
    {f : E → ℝ} {x₀ : E} (hhom : IsLocallyAffinelyHomogeneousAt f x₀)
    (hf : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 2 f x) :
    ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧ ∀ x ∈ U, hessianRank f x = hessianRank f x₀ := by
  rcases hhom with ⟨U₁, hU₁_open, hx₀₁, hU₁⟩
  rcases eventually_nhds_iff.mp hf with ⟨U₂, hU₂_cd, hU₂_open, hx₀₂⟩
  refine ⟨U₁ ∩ U₂, hU₁_open.inter hU₂_open, ⟨hx₀₁, hx₀₂⟩, fun x ⟨hx₁, hx₂⟩ ↦ ?_⟩
  rcases hU₁ x hx₁ with ⟨A, hA⟩
  exact hA.hessianRank_eq (hU₂_cd x₀ hx₀₂) (hU₂_cd x hx₂)

end GeneralSpace

section CoordinateSpace

/-- The coordinate Hessian matrix of `f : (Fin n → ℝ) → ℝ` at `x : Fin n → ℝ`. -/
noncomputable def hessianMatrix {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ graphHessian f x (Pi.single i 1) (Pi.single j 1)

/-- Definitional unfolding of `Affine.hessianMatrix`. -/
theorem hessianMatrix_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    hessianMatrix f x =
      Matrix.of fun i j ↦ graphHessian f x (Pi.single i 1) (Pi.single j 1) := rfl

@[simp, grind =]
theorem hessianMatrix_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    hessianMatrix f x i j = graphHessian f x (Pi.single i 1) (Pi.single j 1) := rfl

/-- Symmetry of `Affine.hessianMatrix` at a `C²` point. -/
theorem isSymm_hessianMatrix {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) : (hessianMatrix f x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, hessianMatrix_apply]
  exact graphHessian_comm hf (Pi.single j 1) (Pi.single i 1)

/-- Equivalence between the rank of `Affine.hessianMatrix f x` and `Affine.hessianRank f x` at
any `C²` point. -/
theorem rank_hessianMatrix_eq_hessianRank {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    (hessianMatrix f x).rank = hessianRank f x := by
  let b := Pi.basisFun ℝ (Fin n)
  let eDual : (Fin n → ℝ) ≃ₗ[ℝ] ((Fin n → ℝ) →ₗ[ℝ] ℝ) :=
    { toFun := fun v ↦
        { toFun := fun w ↦ ∑ i : Fin n, v i * w i
          map_add' := fun w₁ w₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c w ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_; ring }
      invFun := fun ℓ i ↦ ℓ (Pi.single i 1)
      map_add' := fun v₁ v₂ ↦ by
        ext w; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ LinearMap.ext fun w ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      left_inv := fun v ↦ by
        ext i
        change (∑ j : Fin n, v j * ((Pi.single i (1 : ℝ) : Fin n → ℝ) j)) = v i
        simp [Pi.single_apply]
      right_inv := fun ℓ ↦ by
        apply b.ext
        intro j
        change (∑ i : Fin n, ℓ (Pi.single i 1) * (b j i : ℝ)) = ℓ (b j)
        simp [b, Pi.basisFun_apply, Pi.single_apply] }
  have hlin : eDual.toLinearMap.comp (Matrix.toLin b b (hessianMatrix f x)) = graphHessian f x := by
    apply b.ext
    intro j
    apply b.ext
    intro k
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hj : (b j : Fin n → ℝ) = Pi.single j (1 : ℝ) := by simp [b, Pi.basisFun_apply]
    have hk : (b k : Fin n → ℝ) = Pi.single k (1 : ℝ) := by simp [b, Pi.basisFun_apply]
    rw [hj, hk]
    have hmul : Matrix.toLin b b (hessianMatrix f x) (Pi.single j (1 : ℝ)) =
        fun i ↦ hessianMatrix f x i j := by
      ext i
      simp [b, Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hmul]
    change (∑ i : Fin n, hessianMatrix f x i j * (Pi.single k (1 : ℝ) : Fin n → ℝ) i) =
      graphHessian f x (Pi.single j 1) (Pi.single k 1)
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, hessianMatrix_apply]
    exact graphHessian_comm hf (Pi.single k 1) (Pi.single j 1)
  have hrange : LinearMap.range (graphHessian f x) =
      Submodule.map eDual.toLinearMap (LinearMap.range (Matrix.toLin b b (hessianMatrix f x))) := by
    rw [← hlin, LinearMap.range_comp]
  rw [Matrix.rank_eq_finrank_range_toLin (hessianMatrix f x) b b, hessianRank_def, hrange,
    LinearEquiv.finrank_map_eq]

/-- Matrix congruence form of `Affine.IsLocalAffineGraphEquiv.hessian_congr`:
`Jᵀ * hessianMatrix g y₀ * J = λ • hessianMatrix f x₀` with `IsUnit J.det` and `λ ≠ 0`. -/
theorem IsLocalAffineGraphEquiv.hessianMatrix_congr {n : ℕ}
    {A : ((Fin n → ℝ) × ℝ) ≃ᵃ[ℝ] ((Fin n → ℝ) × ℝ)}
    {f g : (Fin n → ℝ) → ℝ} {x₀ y₀ : Fin n → ℝ}
    (heq : IsLocalAffineGraphEquiv A f g x₀ y₀)
    (hf : ContDiffAt ℝ 2 f x₀) (hg : ContDiffAt ℝ 2 g y₀) :
    ∃ (J : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ),
      IsUnit J.det ∧ lam ≠ 0 ∧
        Jᵀ * hessianMatrix g y₀ * J = lam • hessianMatrix f x₀ := by
  rcases heq.hessian_congr hf hg with ⟨L, lam, hlam, hcongr⟩
  let b := Pi.basisFun ℝ (Fin n)
  let J : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix b b L.toLinearMap
  let Jinv : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix b b L.symm.toLinearMap
  have hJJinv : J * Jinv = 1 := by
    rw [← LinearMap.toMatrix_mul]
    have hcomp : (L.toLinearMap : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).comp
        (L.symm.toLinearMap : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = LinearMap.id := by
      ext v; simp
    change LinearMap.toMatrix b b (L.toLinearMap.comp L.symm.toLinearMap) = 1
    rw [hcomp, LinearMap.toMatrix_id]
  have hJdet : IsUnit J.det := by
    have hmul : J.det * Jinv.det = 1 := by
      rw [← Matrix.det_mul, hJJinv, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨Jinv.det, hmul⟩
  refine ⟨J, lam, hJdet, hlam, ?_⟩
  ext i j
  have hcol : ∀ k : Fin n, (fun r ↦ J r k) = (L (Pi.single k 1) : Fin n → ℝ) := by
    intro k
    ext r
    simp only [J, LinearMap.toMatrix_apply, b, Pi.basisFun_repr, Pi.basisFun_apply]
    rfl
  have hL_single : ∀ k : Fin n, L (Pi.single k 1) = ∑ r : Fin n, J r k • Pi.single r 1 := by
    intro k
    ext r
    have hcr := congrFun (hcol k) r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [← hcr]
    simp
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    hessianMatrix_apply]
  have hLij := hcongr (Pi.single i 1) (Pi.single j 1)
  rw [hL_single i, hL_single j] at hLij
  simp only [map_sum, LinearMap.map_smul, LinearMap.coe_sum, LinearMap.smul_apply,
    Finset.sum_apply, smul_eq_mul] at hLij
  rw [← hLij]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

end CoordinateSpace

section RankTwoQuadraticForms

/-- The hyperbolic rank-2 quadratic normal form `x₀ * x₁` on `ℝ³` (Branch 2a). -/
def quadForm2a (x : Fin 3 → ℝ) : ℝ := x 0 * x 1

/-- Definitional unfolding of `Affine.quadForm2a`. -/
theorem quadForm2a_def : quadForm2a = fun x : Fin 3 → ℝ ↦ x 0 * x 1 := rfl

@[simp, grind =]
theorem quadForm2a_apply (x : Fin 3 → ℝ) : quadForm2a x = x 0 * x 1 := rfl

/-- The elliptic rank-2 quadratic normal form `x₀² + x₁²` on `ℝ³` (Branch 2b). -/
def quadForm2b (x : Fin 3 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2

/-- Definitional unfolding of `Affine.quadForm2b`. -/
theorem quadForm2b_def : quadForm2b = fun x : Fin 3 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2 := rfl

@[simp, grind =]
theorem quadForm2b_apply (x : Fin 3 → ℝ) : quadForm2b x = x 0 ^ 2 + x 1 ^ 2 := rfl

/-- `Affine.quadForm2a` is everywhere smooth. -/
theorem contDiff_quadForm2a : ContDiff ℝ ⊤ quadForm2a :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff.mul
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff

/-- `Affine.quadForm2b` is everywhere smooth. -/
theorem contDiff_quadForm2b : ContDiff ℝ ⊤ quadForm2b :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff.pow 2).add
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff.pow 2)

/-- `Affine.quadForm2a` vanishes at the origin. -/
theorem quadForm2a_zero : quadForm2a 0 = 0 := by simp

/-- `Affine.quadForm2b` vanishes at the origin. -/
theorem quadForm2b_zero : quadForm2b 0 = 0 := by simp

private lemma fderiv_quadForm2a (x : Fin 3 → ℝ) :
    fderiv ℝ quadForm2a x =
      x 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
        x 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 := by
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  have h : HasFDerivAt quadForm2a (p0 x • p1 + p1 x • p0) x := by
    change HasFDerivAt (fun y : Fin 3 → ℝ ↦ p0 y * p1 y) (p0 x • p1 + p1 x • p0) x
    exact p0.hasFDerivAt.mul p1.hasFDerivAt
  simpa only [p0, p1, ContinuousLinearMap.proj_apply, add_comm] using h.fderiv

private lemma fderiv_quadForm2b (x : Fin 3 → ℝ) :
    fderiv ℝ quadForm2b x =
      (2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
        (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 := by
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  have h0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0 ^ 2) ((2 * x 0) • p0) x := by
    have h : HasFDerivAt (fun y : Fin 3 → ℝ ↦ p0 y * p0 y) (p0 x • p0 + p0 x • p0) x :=
      p0.hasFDerivAt.mul p0.hasFDerivAt
    convert h using 1
    · ext y; simp [p0, pow_two]
    · ext v; simp [p0]; ring
  have h1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1 ^ 2) ((2 * x 1) • p1) x := by
    have h : HasFDerivAt (fun y : Fin 3 → ℝ ↦ p1 y * p1 y) (p1 x • p1 + p1 x • p1) x :=
      p1.hasFDerivAt.mul p1.hasFDerivAt
    convert h using 1
    · ext y; simp [p1, pow_two]
    · ext v; simp [p1]; ring
  exact (h0.add h1).fderiv

@[simp]
theorem fderiv_quadForm2a_zero : fderiv ℝ quadForm2a 0 = 0 := by
  simp [fderiv_quadForm2a]

@[simp]
theorem fderiv_quadForm2b_zero : fderiv ℝ quadForm2b 0 = 0 := by
  simp [fderiv_quadForm2b]

@[simp]
theorem fderiv_fderiv_quadForm2a (x u v : Fin 3 → ℝ) :
    fderiv ℝ (fderiv ℝ quadForm2a) x u v = u 0 * v 1 + u 1 * v 0 := by
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  let L : (Fin 3 → ℝ) →L[ℝ] ((Fin 3 → ℝ) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) ℝ p0).comp p1 +
      (ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) ℝ p1).comp p0
  have hfd : fderiv ℝ quadForm2a = fun y ↦ L y := by
    ext y w
    simp [fderiv_quadForm2a, L, p0, p1]
    ring
  rw [hfd, L.fderiv]
  simp [L, p0, p1]
  ring

/-- Second derivative of `Affine.quadForm2a` at any `x : Fin 3 → ℝ`. -/
theorem graphHessian_quadForm2a (x u v : Fin 3 → ℝ) :
    graphHessian quadForm2a x u v = u 0 * v 1 + u 1 * v 0 := by
  simp

@[simp]
theorem fderiv_fderiv_quadForm2b (x u v : Fin 3 → ℝ) :
    fderiv ℝ (fderiv ℝ quadForm2b) x u v = 2 * (u 0 * v 0 + u 1 * v 1) := by
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  let L : (Fin 3 → ℝ) →L[ℝ] ((Fin 3 → ℝ) →L[ℝ] ℝ) :=
    ((2 : ℝ) • ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) ℝ p0).comp p0 +
      ((2 : ℝ) • ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) ℝ p1).comp p1
  have hfd : fderiv ℝ quadForm2b = fun y ↦ L y := by
    ext y w
    simp [fderiv_quadForm2b, L, p0, p1]
    ring
  rw [hfd, L.fderiv]
  simp [L, p0, p1]
  ring

/-- Second derivative of `Affine.quadForm2b` at any `x : Fin 3 → ℝ`. -/
theorem graphHessian_quadForm2b (x u v : Fin 3 → ℝ) :
    graphHessian quadForm2b x u v = 2 * (u 0 * v 0 + u 1 * v 1) := by
  simp

private lemma finrank_range_eq_two_of_two_basis
    {M : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ}
    (h2 : M (Pi.single 2 1) = 0)
    (h01 : LinearIndependent ℝ ![M (Pi.single 0 1), M (Pi.single 1 1)]) :
    Module.finrank ℝ (LinearMap.range M) = 2 := by
  have hspan : LinearMap.range M =
      Submodule.span ℝ (Set.range ![M (Pi.single 0 1), M (Pi.single 1 1)]) := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      have hu : u = u 0 • Pi.single 0 (1 : ℝ) + u 1 • Pi.single 1 (1 : ℝ) +
          u 2 • Pi.single 2 (1 : ℝ) := by
        ext i; fin_cases i <;> simp
      rw [hu, map_add, map_add, map_smul, map_smul, map_smul, h2, smul_zero, add_zero]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> exact ⟨_, rfl⟩
  rw [hspan, finrank_span_eq_card h01, Fintype.card_fin]

/-- `Affine.quadForm2a` has constant Hessian rank `2` everywhere on `ℝ³`. -/
theorem hessianRank_quadForm2a (x : Fin 3 → ℝ) : hessianRank quadForm2a x = 2 := by
  rw [hessianRank_def]
  refine finrank_range_eq_two_of_two_basis ?_ ?_
  · apply (Pi.basisFun ℝ (Fin 3)).ext
    intro j
    rw [Pi.basisFun_apply]
    change graphHessian quadForm2a x (Pi.single 2 1) (Pi.single j 1) = 0
    rw [graphHessian_quadForm2a]
    simp
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := LinearMap.congr_fun hc (Pi.single 1 1)
    have h1 := LinearMap.congr_fun hc (Pi.single 0 1)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      LinearMap.zero_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      graphHessian_quadForm2a, Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add] at h0 h1
    intro i; fin_cases i <;> assumption

/-- `Affine.quadForm2b` has constant Hessian rank `2` everywhere on `ℝ³`. -/
theorem hessianRank_quadForm2b (x : Fin 3 → ℝ) : hessianRank quadForm2b x = 2 := by
  rw [hessianRank_def]
  refine finrank_range_eq_two_of_two_basis ?_ ?_
  · apply (Pi.basisFun ℝ (Fin 3)).ext
    intro j
    rw [Pi.basisFun_apply]
    change graphHessian quadForm2b x (Pi.single 2 1) (Pi.single j 1) = 0
    rw [graphHessian_quadForm2b]
    simp
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := LinearMap.congr_fun hc (Pi.single 0 1)
    have h1 := LinearMap.congr_fun hc (Pi.single 1 1)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      LinearMap.zero_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      graphHessian_quadForm2b, Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add] at h0 h1
    intro i; fin_cases i
    · exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (by simpa [mul_comm] using h0)
    · exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (by simpa [mul_comm] using h1)

/-- **Mutual Affine Inequivalence of Branches 2a and 2b**: there is no local affine graph
equivalence mapping `quadForm2a` at `0` to `quadForm2b` at `0`. -/
theorem not_isLocalAffineGraphEquiv_quadForm2a_quadForm2b
    (A : ((Fin 3 → ℝ) × ℝ) ≃ᵃ[ℝ] ((Fin 3 → ℝ) × ℝ)) :
    ¬ IsLocalAffineGraphEquiv A quadForm2a quadForm2b 0 0 := by
  intro heq
  have ha : ContDiffAt ℝ 2 quadForm2a 0 :=
    contDiff_quadForm2a.contDiffAt.of_le (by simp)
  have hb : ContDiffAt ℝ 2 quadForm2b 0 :=
    contDiff_quadForm2b.contDiffAt.of_le (by simp)
  rcases heq.hessian_congr ha hb with ⟨L, lam, hlam, hcongr⟩
  let u₁ : Fin 3 → ℝ := ![1, 1, 0]
  let u₂ : Fin 3 → ℝ := ![1, -1, 0]
  have h1 := hcongr u₁ u₁
  have h2 := hcongr u₂ u₂
  simp only [graphHessian_quadForm2b, graphHessian_quadForm2a, u₁, u₂, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h1 h2
  have hpos1 : 0 ≤ 2 * (L u₁ 0 ^ 2 + L u₁ 1 ^ 2) := by positivity
  have hpos2 : 0 ≤ 2 * (L u₂ 0 ^ 2 + L u₂ 1 ^ 2) := by positivity
  have hlam1 : 0 ≤ lam * 2 := by linarith [h1, hpos1]
  have hlam2 : 0 ≤ lam * (-2) := by linarith [h2, hpos2]
  exact hlam (by linarith)

/-- **Rank-2 Real Symmetric Matrix Dichotomy**: every `3 × 3` real symmetric matrix `H` of rank `2`
is congruent (up to a sign `s ∈ {1, -1}`) to either `hessianMatrix quadForm2a 0` or
`hessianMatrix quadForm2b 0`. -/
theorem rank_two_symmetric_congr_dichotomy
    {H : Matrix (Fin 3) (Fin 3) ℝ} (hsym : H.IsSymm) (hrank : H.rank = 2) :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ),
      IsUnit P.det ∧ (s = 1 ∨ s = -1) ∧
        (Pᵀ * H * P = s • hessianMatrix quadForm2a 0 ∨
         Pᵀ * H * P = s • hessianMatrix quadForm2b 0) := by
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hsym
  let U : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  have hU_mul : Uᵀ * U = 1 := by
    have hs := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hU_det : IsUnit U.det := by
    have hd : U.det * Uᵀ.det = 1 := by
      rw [mul_comm U.det Uᵀ.det, ← Matrix.det_mul, hU_mul, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨Uᵀ.det, hd⟩
  have hspec := hH.spectral_theorem
  have hU_diag : Uᵀ * H * U = Matrix.diagonal hH.eigenvalues := by
    have hH_eq : H = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hspec
    calc Uᵀ * H * U
        = Uᵀ * (U * Matrix.diagonal hH.eigenvalues * Uᵀ) * U := by
          conv_lhs => rw [hH_eq]
      _ = (Uᵀ * U) * Matrix.diagonal hH.eigenvalues * (Uᵀ * U) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hH.eigenvalues := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
  have hcard : Fintype.card {i : Fin 3 // hH.eigenvalues i ≠ 0} = 2 := by
    rw [← hH.rank_eq_card_non_zero_eigs, hrank]
  have hex_zero :
      ∃ k : Fin 3, hH.eigenvalues k = 0 ∧ ∀ j : Fin 3, j ≠ k → hH.eigenvalues j ≠ 0 := by
    have hcomp : Fintype.card {i : Fin 3 // hH.eigenvalues i = 0} = 1 := by
      have hsum := Fintype.card_subtype_compl (fun i : Fin 3 ↦ hH.eigenvalues i ≠ 0)
      simp only [ne_eq, not_not, hcard, Fintype.card_fin] at hsum
      omega
    obtain ⟨⟨k, hk⟩⟩ := Fintype.card_pos_iff.mp
      (by omega : 0 < Fintype.card {i : Fin 3 // hH.eigenvalues i = 0})
    refine ⟨k, hk, fun j hj hjk ↦ ?_⟩
    have huniq := Fintype.card_le_one_iff.mp
      (by omega : Fintype.card {i : Fin 3 // hH.eigenvalues i = 0} ≤ 1)
    exact hj (congrArg Subtype.val (huniq ⟨j, hjk⟩ ⟨k, hk⟩))
  rcases hex_zero with ⟨k, hk0, hk_ne⟩
  let σ : Equiv.Perm (Fin 3) :=
    if k = 0 then Equiv.swap (0 : Fin 3) 2
    else if k = 1 then Equiv.swap (1 : Fin 3) 2
    else Equiv.refl (Fin 3)
  have hσ2 : σ 2 = k := by
    fin_cases k <;> simp [σ]
  have hσ0 : hH.eigenvalues (σ 0) ≠ 0 := hk_ne (σ 0) (fun h ↦ by
    have : σ 0 = σ 2 := h.trans hσ2.symm
    exact absurd (σ.injective this) (by decide))
  have hσ1 : hH.eigenvalues (σ 1) ≠ 0 := hk_ne (σ 1) (fun h ↦ by
    have : σ 1 = σ 2 := h.trans hσ2.symm
    exact absurd (σ.injective this) (by decide))
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = σ j then 1 else 0
  have hQ_det : IsUnit Q.det := by
    have hQTQ : Qᵀ * Q = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Q, Matrix.of_apply]
      rw [Finset.sum_eq_single (σ i)]
      · simp [σ.injective.eq_iff]
      · intro r _ hr; simp [hr]
      · intro hr; exact (hr (Finset.mem_univ _)).elim
    have hd : Q.det * Qᵀ.det = 1 := by
      rw [mul_comm Q.det Qᵀ.det, ← Matrix.det_mul, hQTQ, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨Qᵀ.det, hd⟩
  have hPQ_diag : (U * Q)ᵀ * H * (U * Q) = Matrix.diagonal (fun j ↦ hH.eigenvalues (σ j)) := by
    have hQ_diag : Qᵀ * Matrix.diagonal hH.eigenvalues * Q =
        Matrix.diagonal (fun j ↦ hH.eigenvalues (σ j)) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Q,
        Matrix.of_apply]
      rw [Finset.sum_eq_single (σ j)]
      · by_cases hij : i = j
        · subst hij; simp
        · simp [σ.injective.eq_iff, hij, Ne.symm hij]
      · intro r _ hr
        simp [hr]
      · intro hr; exact (hr (Finset.mem_univ _)).elim
    calc (U * Q)ᵀ * H * (U * Q)
        = Qᵀ * (Uᵀ * H * U) * Q := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j ↦ hH.eigenvalues (σ j)) := by
          rw [hU_diag, hQ_diag]
  let a := hH.eigenvalues (σ 0)
  let b := hH.eigenvalues (σ 1)
  let D : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.diagonal ![1 / Real.sqrt |a|, 1 / Real.sqrt |b|, 1]
  have hD_det : IsUnit D.det := by
    rw [Matrix.det_diagonal]
    have ha_pos : 0 < Real.sqrt |a| := Real.sqrt_pos.mpr (abs_pos.mpr hσ0)
    have hb_pos : 0 < Real.sqrt |b| := Real.sqrt_pos.mpr (abs_pos.mpr hσ1)
    exact Ne.isUnit (by simp [Fin.prod_univ_three, ha_pos.ne', hb_pos.ne'])
  have h2a_mat :
      hessianMatrix quadForm2a 0 =
        Matrix.of (fun i j : Fin 3 ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (1 : ℝ) else 0) := by
    ext i j
    rw [hessianMatrix_apply, graphHessian_quadForm2a]
    fin_cases i <;> fin_cases j <;> simp
  have h2b_mat : hessianMatrix quadForm2b 0 = Matrix.diagonal ![2, 2, 0] := by
    ext i j
    rw [hessianMatrix_apply, graphHessian_quadForm2b]
    fin_cases i <;> fin_cases j <;> simp
  let sa : ℝ := if 0 < a then 1 else -1
  let sb : ℝ := if 0 < b then 1 else -1
  have hsa_sq : sa * |a| = a := by
    dsimp only [sa]
    split_ifs with ha
    · rw [abs_of_pos ha, one_mul]
    · have han : a < 0 := lt_of_le_of_ne (not_lt.mp ha) hσ0
      rw [abs_of_neg han]; ring
  have hsb_sq : sb * |b| = b := by
    dsimp only [sb]
    split_ifs with hb
    · rw [abs_of_pos hb, one_mul]
    · have hbn : b < 0 := lt_of_le_of_ne (not_lt.mp hb) hσ1
      rw [abs_of_neg hbn]; ring
  have hD_norm : (U * Q * D)ᵀ * H * (U * Q * D) = Matrix.diagonal ![sa, sb, 0] := by
    have hD_t : Dᵀ = D := Matrix.diagonal_transpose _
    calc (U * Q * D)ᵀ * H * (U * Q * D)
        = Dᵀ * ((U * Q)ᵀ * H * (U * Q)) * D := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = D * Matrix.diagonal (fun j ↦ hH.eigenvalues (σ j)) * D := by
          rw [hD_t, hPQ_diag]
      _ = Matrix.diagonal ![sa, sb, 0] := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          ext i j
          simp only [Matrix.diagonal_apply]
          by_cases hij : i = j
          · subst hij
            fin_cases i
            · have hsq : Real.sqrt |a| * Real.sqrt |a| = |a| := Real.mul_self_sqrt (abs_nonneg a)
              change (1 / Real.sqrt |a|) * a * (1 / Real.sqrt |a|) = sa
              calc (1 / Real.sqrt |a|) * a * (1 / Real.sqrt |a|)
                  = (1 / Real.sqrt |a|) * (sa * |a|) * (1 / Real.sqrt |a|) := by rw [hsa_sq]
                _ = sa * (|a| / (Real.sqrt |a| * Real.sqrt |a|)) := by ring
                _ = sa * (|a| / |a|) := by rw [hsq]
                _ = sa := by rw [div_self (abs_ne_zero.mpr hσ0), mul_one]
            · have hsq : Real.sqrt |b| * Real.sqrt |b| = |b| := Real.mul_self_sqrt (abs_nonneg b)
              change (1 / Real.sqrt |b|) * b * (1 / Real.sqrt |b|) = sb
              calc (1 / Real.sqrt |b|) * b * (1 / Real.sqrt |b|)
                  = (1 / Real.sqrt |b|) * (sb * |b|) * (1 / Real.sqrt |b|) := by rw [hsb_sq]
                _ = sb * (|b| / (Real.sqrt |b| * Real.sqrt |b|)) := by ring
                _ = sb * (|b| / |b|) := by rw [hsq]
                _ = sb := by rw [div_self (abs_ne_zero.mpr hσ1), mul_one]
            · change 1 * hH.eigenvalues (σ 2) * 1 = 0
              rw [hσ2, hk0]; ring
          · simp [hij]
  by_cases hsign : sa = sb
  · let D₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![Real.sqrt 2, Real.sqrt 2, 1]
    have hD₂_det : IsUnit D₂.det := by
      rw [Matrix.det_diagonal]
      exact Ne.isUnit (by simp [Fin.prod_univ_three])
    have hsa_or : sa = 1 ∨ sa = -1 := by
      dsimp only [sa]; split_ifs <;> simp
    refine ⟨U * Q * D * D₂, sa,
      by simp only [Matrix.det_mul]; exact ((hU_det.mul hQ_det).mul hD_det).mul hD₂_det,
      hsa_or, Or.inr ?_⟩
    have hD₂_t : D₂ᵀ = D₂ := Matrix.diagonal_transpose _
    calc (U * Q * D * D₂)ᵀ * H * (U * Q * D * D₂)
        = D₂ᵀ * ((U * Q * D)ᵀ * H * (U * Q * D)) * D₂ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = D₂ * Matrix.diagonal ![sa, sb, 0] * D₂ := by rw [hD₂_t, hD_norm]
      _ = sa • hessianMatrix quadForm2b 0 := by
          rw [h2b_mat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          ext i j
          simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
          by_cases hij : i = j
          · subst hij
            have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
            fin_cases i
            · change Real.sqrt 2 * sa * Real.sqrt 2 = sa * 2
              calc Real.sqrt 2 * sa * Real.sqrt 2 = sa * (Real.sqrt 2 * Real.sqrt 2) := by ring
                _ = sa * 2 := by rw [hsq2]
            · change Real.sqrt 2 * sb * Real.sqrt 2 = sa * 2
              calc Real.sqrt 2 * sb * Real.sqrt 2 = sa * (Real.sqrt 2 * Real.sqrt 2) := by
                    rw [hsign]; ring
                _ = sa * 2 := by rw [hsq2]
            · change 1 * 0 * 1 = sa * 0; ring
          · simp [hij]
  · have hsa_sb : (sa = 1 ∧ sb = -1) ∨ (sa = -1 ∧ sb = 1) := by
      dsimp only [sa, sb] at hsign ⊢
      split_ifs at hsign ⊢
      · exact absurd rfl hsign
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
      · exact absurd rfl hsign
    let s2 : ℝ := 1 / Real.sqrt 2
    let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦
      if i = 2 then (if j = 2 then 1 else 0)
      else if j = 2 then 0
      else if i = 1 ∧ j = 1 then -s2 else s2
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hc00 : C 0 0 = s2 := by simp [C]
    have hc01 : C 0 1 = s2 := by simp [C]
    have hc02 : C 0 2 = 0 := by simp [C]
    have hc10 : C 1 0 = s2 := by simp [C]
    have hc11 : C 1 1 = -s2 := by simp [C]
    have hc12 : C 1 2 = 0 := by simp [C]
    have hc20 : C 2 0 = 0 := by simp [C]
    have hc21 : C 2 1 = 0 := by simp [C]
    have hc22 : C 2 2 = 1 := by simp [C]
    have hC_det : IsUnit C.det := by
      have hdet : C.det = -1 := by
        rw [Matrix.det_fin_three, hc00, hc01, hc02, hc10, hc11, hc12, hc20, hc21, hc22]
        calc s2 * (-s2) * 1 - s2 * 0 * 0 - s2 * s2 * 1 + s2 * 0 * 0 + 0 * s2 * 0 - 0 * (-s2) * 0
            = -(2 * (s2 * s2)) := by ring
          _ = -(2 * (1 / (Real.sqrt 2 * Real.sqrt 2))) := by dsimp only [s2]; ring
          _ = -1 := by rw [hsq2]; norm_num
      exact Ne.isUnit (by rw [hdet]; norm_num)
    refine ⟨U * Q * D * C, sa,
      by simp only [Matrix.det_mul]; exact ((hU_det.mul hQ_det).mul hD_det).mul hC_det,
      by dsimp only [sa]; split_ifs <;> simp, Or.inl ?_⟩
    calc (U * Q * D * C)ᵀ * H * (U * Q * D * C)
        = Cᵀ * ((U * Q * D)ᵀ * H * (U * Q * D)) * C := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Cᵀ * Matrix.diagonal ![sa, sb, 0] * C := by rw [hD_norm]
      _ = sa • hessianMatrix quadForm2a 0 := by
          rw [h2a_mat]
          have hsb_eq : sb = -sa := by rcases hsa_sb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
          ext i j
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
            Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_three]
          have hs2_sq : s2 * s2 = (1 / 2 : ℝ) := by
            calc s2 * s2 = 1 / (Real.sqrt 2 * Real.sqrt 2) := by dsimp only [s2]; ring
              _ = 1 / 2 := by rw [hsq2]
          have hs2_sa : s2 * sa * s2 + s2 * sa * s2 = sa := by
            calc s2 * sa * s2 + s2 * sa * s2 = sa * (2 * (s2 * s2)) := by ring
              _ = sa * (2 * (1 / 2 : ℝ)) := by rw [hs2_sq]
              _ = sa := by ring
          fin_cases i <;> fin_cases j <;>
            simp [hc00, hc01, hc02, hc10, hc11, hc12, hc20, hc21, hc22, hsb_eq, hs2_sa]

end RankTwoQuadraticForms

end Affine
