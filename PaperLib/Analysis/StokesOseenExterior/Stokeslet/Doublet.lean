module

public import PaperLib.Analysis.StokesOseenExterior.Stokeslet.Fundamental

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Fundamental Stokes Doublet Fields in Dimensions $d \ge 1$

This module constructs the free-space potential Stokes doublet velocity field
$\mathcal{U}^{\mathrm{Db}}_{d, \nu}(F)(x) = \frac{1}{2 \sigma_d \nu}
\left(\|x\|^{-d} F - d \|x\|^{-(d+2)} \langle x, F \rangle x\right)$
on $\mathbb{R}^d$, proves its algebraic calculus, $d = 3$ specialization, dilation homogeneity,
gradient representation as the potential flow of the harmonic dipole
$y \mapsto \frac{1}{2 \sigma_d \nu} \|y\|^{-d} \langle y, F \rangle$, $C^\infty$ regularity and
zero-pressure homogeneous Stokes PDE satisfaction away from the origin, exact identification
$\Delta \mathcal{U}^{\mathrm{St}}_{d, \nu}(F)(x) = 2\,\mathcal{U}^{\mathrm{Db}}_{d, \nu}(F)(x)$
with the Laplacian of the fundamental Stokeslet for $d \ge 3$, sharp two-sided norm bounds for
$d \ge 2$, and far-field decay as $\|x\| \to \infty$ for $d \ge 1$.

## Main declarations

* `StokesFlow.doubletVel`, `StokesFlow.doubletVel_def`, `StokesFlow.doubletVel_zero_right`,
  `StokesFlow.doubletVel_zero_force`, `StokesFlow.doubletVel_add_force`,
  `StokesFlow.doubletVel_smul_force`, `StokesFlow.doubletVel_smul_right`,
  `StokesFlow.doubletVel_three`: definition, algebraic laws, dilation scaling, and $d = 3$ form.
* `StokesFlow.doubletVel_eq_smul_gradient`, `StokesFlow.contDiffOn_doubletVel`,
  `StokesFlow.pointwiseDiv_doubletVel`, `StokesFlow.isHomogeneousStokesOn_doubletVel`: harmonic
  potential representation, $C^\infty$ smoothness, divergence-free property, and homogeneous
  Stokes satisfaction with zero pressure on $\mathbb{R}^d \setminus \{0\}$.
* `StokesFlow.laplacian_stokesletVel_eq_two_smul_doubletVel`: fundamental Stokeslet–doublet
  Laplacian identity $\Delta \mathcal{U}^{\mathrm{St}}_{d, \nu}(F)(x) =
  2\,\mathcal{U}^{\mathrm{Db}}_{d, \nu}(F)(x)$ for $d \ge 3$.
* `StokesFlow.norm_doubletVel_bounds`, `StokesFlow.le_norm_doubletVel`,
  `StokesFlow.norm_doubletVel_le`, `StokesFlow.tendsto_doubletVel_cocompact`: sharp two-sided
  norm bounds for $d \ge 2$ and far-field decay for $d \ge 1$.
-/

public section

noncomputable section

namespace StokesFlow

open Filter InnerProductSpace Laplacian Set TauCeti.PDE Topology
open scoped ContDiff Gradient RealInnerProductSpace

section Doublet

/-- Fundamental $d$-dimensional potential Stokes doublet velocity field
$\mathcal{U}^{\mathrm{Db}}_{d, \nu}(F)(x) = \frac{1}{2 \sigma_d \nu}
\left(\|x\|^{-d} F - d \|x\|^{-(d+2)} \langle x, F \rangle x\right)$ on $\mathbb{R}^d$
(taking value $0$ at the origin). -/
def doubletVel (d : ℕ) (ν : ℝ) (F x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (2 * unitSphereArea d * ν)⁻¹ •
    (‖x‖ ^ (-(d : ℝ)) • F - ((d : ℝ) * ‖x‖ ^ (-((d : ℝ) + 2)) * ⟪x, F⟫_ℝ) • x)

/-- Definitional unfolding of the $d$-dimensional Stokes doublet velocity field `doubletVel`. -/
theorem doubletVel_def (d : ℕ) (ν : ℝ) (F x : EuclideanSpace ℝ (Fin d)) :
    doubletVel d ν F x = (2 * unitSphereArea d * ν)⁻¹ •
      (‖x‖ ^ (-(d : ℝ)) • F - ((d : ℝ) * ‖x‖ ^ (-((d : ℝ) + 2)) * ⟪x, F⟫_ℝ) • x) := by
  rw [doubletVel]

/-- The $d$-dimensional Stokes doublet velocity field evaluates to `0` at the origin. -/
@[simp, grind =]
theorem doubletVel_zero_right (d : ℕ) (ν : ℝ) (F : EuclideanSpace ℝ (Fin d)) :
    doubletVel d ν F 0 = 0 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [doubletVel_def]
  · have hexp : -(d : ℝ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hd)
    simp [doubletVel_def, Real.zero_rpow hexp]

/-- The $d$-dimensional Stokes doublet velocity field vanishes for zero dipole strength
`F = 0`. -/
@[simp, grind =]
theorem doubletVel_zero_force (d : ℕ) (ν : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    doubletVel d ν 0 x = 0 := by
  simp [doubletVel_def]

/-- Additivity of `doubletVel` in the dipole vector `F`. -/
theorem doubletVel_add_force (d : ℕ) (ν : ℝ) (F₁ F₂ x : EuclideanSpace ℝ (Fin d)) :
    doubletVel d ν (F₁ + F₂) x = doubletVel d ν F₁ x + doubletVel d ν F₂ x := by
  simp only [doubletVel_def, inner_add_right, mul_add]
  module

/-- Homogeneity of `doubletVel` under scalar multiplication of the dipole vector `F`. -/
theorem doubletVel_smul_force (d : ℕ) (ν c : ℝ) (F x : EuclideanSpace ℝ (Fin d)) :
    doubletVel d ν (c • F) x = c • doubletVel d ν F x := by
  rw [doubletVel_def, doubletVel_def, real_inner_smul_right,
    smul_comm c (2 * unitSphereArea d * ν)⁻¹]
  congr 1
  rw [smul_sub, smul_comm (‖x‖ ^ (-(d : ℝ))) c]
  congr 1
  rw [smul_smul]
  exact congrArg (· • x) (by ring)

/-- Explicit three-dimensional Stokes doublet velocity formula
$\mathcal{U}^{\mathrm{Db}}_{3, \nu}(F)(x) = \frac{1}{8 \pi \nu}\left(\|x\|^{-3} F -
3 \|x\|^{-5} \langle x, F \rangle x\right)$. -/
theorem doubletVel_three (ν : ℝ) (F x : EuclideanSpace ℝ (Fin 3)) :
    doubletVel 3 ν F x =
      (8 * Real.pi * ν)⁻¹ • (‖x‖ ^ (-3 : ℝ) • F - (3 * ‖x‖ ^ (-5 : ℝ) * ⟪x, F⟫_ℝ) • x) := by
  rw [doubletVel_def, unitSphereArea_three,
    show (2 * (4 * Real.pi) * ν)⁻¹ = (8 * Real.pi * ν)⁻¹ from congrArg Inv.inv (by ring)]
  norm_num

/-- Positive dilation homogeneity of degree `-d` for the $d$-dimensional Stokes doublet
velocity. -/
theorem doubletVel_smul_right (d : ℕ) (ν : ℝ) (F : EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin d)) :
    doubletVel d ν F (lam • x) = lam ^ (-(d : ℝ)) • doubletVel d ν F x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hpow : lam ^ (-((d : ℝ) + 2)) * lam * lam = lam ^ (-(d : ℝ)) := by
      rw [← Real.rpow_add_one hlam.ne', ← Real.rpow_add_one hlam.ne']
      congr 1
      ring
    rw [doubletVel_def, doubletVel_def,
      smul_comm (lam ^ (-(d : ℝ))) (2 * unitSphereArea d * ν)⁻¹]
    congr 1
    rw [norm_smul, Real.norm_of_nonneg hlam.le, Real.mul_rpow hlam.le hx_pos.le,
      Real.mul_rpow hlam.le hx_pos.le, real_inner_smul_left, smul_sub, smul_smul, smul_smul,
      smul_smul]
    exact congrArg (_ - ·) (congrArg (· • x) (by
      calc (d : ℝ) * (lam ^ (-((d : ℝ) + 2)) * ‖x‖ ^ (-((d : ℝ) + 2))) *
            (lam * ⟪x, F⟫_ℝ) * lam
          = (lam ^ (-((d : ℝ) + 2)) * lam * lam) *
              ((d : ℝ) * ‖x‖ ^ (-((d : ℝ) + 2)) * ⟪x, F⟫_ℝ) := by ring
        _ = lam ^ (-(d : ℝ)) * ((d : ℝ) * ‖x‖ ^ (-((d : ℝ) + 2)) * ⟪x, F⟫_ℝ) := by rw [hpow]))

/-- Gradient potential representation away from the origin:
$\mathcal{U}^{\mathrm{Db}}_{d, \nu}(F)(x) =
\frac{1}{2 \sigma_d \nu} \nabla \bigl(y \mapsto \|y\|^{-d} \langle y, F \rangle\bigr)(x)$. -/
theorem doubletVel_eq_smul_gradient (d : ℕ) (ν : ℝ) (F : EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    doubletVel d ν F x =
      (2 * unitSphereArea d * ν)⁻¹ • ∇ (fun y ↦ ‖y‖ ^ (-(d : ℝ)) * ⟪y, F⟫_ℝ) x := by
  have hg := hasGradientAt_dipole (-(d : ℝ)) 1 F hx
  have hfn : (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) * (‖y‖ ^ (-(d : ℝ)) * ⟪y, F⟫_ℝ)) =
      fun y ↦ ‖y‖ ^ (-(d : ℝ)) * ⟪y, F⟫_ℝ := funext fun _ ↦ one_mul _
  rw [hfn] at hg
  rw [hg.gradient, one_smul, doubletVel_def]
  congr 1
  rw [show -(d : ℝ) - 2 = -((d : ℝ) + 2) by ring, sub_eq_add_neg, neg_mul, neg_mul, neg_smul]

/-- The $d$-dimensional Stokes doublet velocity field $\mathcal{U}^{\mathrm{Db}}_{d, \nu}(F)$ is
$C^\infty$ on $\mathbb{R}^d \setminus \{0\}$. -/
theorem contDiffOn_doubletVel (d : ℕ) (ν : ℝ) (F : EuclideanSpace ℝ (Fin d)) :
    ContDiffOn ℝ ∞ (doubletVel d ν F) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x hx
  have hx0 : x ≠ 0 := mem_compl_singleton_iff.mp hx
  have hnorm : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) x := contDiffAt_norm ℝ hx0
  have h1 := (hnorm.rpow_const_of_ne (norm_ne_zero_iff.mpr hx0) (p := -(d : ℝ))).smul
    (contDiffAt_const (c := F))
  have h2 := ((contDiffAt_const (c := (d : ℝ)).mul
    (hnorm.rpow_const_of_ne (norm_ne_zero_iff.mpr hx0) (p := -((d : ℝ) + 2)))).mul
      (contDiffAt_id.inner ℝ (contDiffAt_const (c := F)))).smul contDiffAt_id
  rw [funext (doubletVel_def d ν F)]
  exact ((h1.sub h2).const_smul _).contDiffWithinAt

private lemma doubletVel_eq_on_compl_zero (d : ℕ) (ν : ℝ) (F : EuclideanSpace ℝ (Fin d)) :
    Set.EqOn (doubletVel d ν F)
      ((2 * unitSphereArea d * ν)⁻¹ • ∇ (fun y ↦ ‖y‖ ^ (-(d : ℝ)) * ⟪y, F⟫_ℝ))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) :=
  fun _ hx ↦ doubletVel_eq_smul_gradient d ν F (mem_compl_singleton_iff.mp hx)

private lemma harmonicOnNhd_dipole_potential (d : ℕ) (F : EuclideanSpace ℝ (Fin d)) :
    HarmonicOnNhd (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ (-(d : ℝ)) * ⟪y, F⟫_ℝ)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x hx
  have hhar := TauCeti.harmonicAt_inner_mul_norm_rpow_neg_finrank F
    (mem_compl_singleton_iff.mp hx)
  simp only [finrank_euclideanSpace, Fintype.card_fin] at hhar
  rwa [show (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ (-(d : ℝ)) * ⟪y, F⟫_ℝ) =
      fun y ↦ ⟪F, y⟫_ℝ * ‖y‖ ^ (-(d : ℝ)) from
    funext fun y ↦ by rw [mul_comm, real_inner_comm]]

private lemma isClassicalStokesSolutionOn_smul_gradient_dipole (d : ℕ) (ν : ℝ)
    (F : EuclideanSpace ℝ (Fin d)) :
    IsClassicalStokesSolutionOn ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) ν 0
      ((2 * unitSphereArea d * ν)⁻¹ • ∇ (fun y ↦ ‖y‖ ^ (-(d : ℝ)) * ⟪y, F⟫_ℝ)) 0 := by
  simpa using ((isHomogeneousStokesOn_iff.mp
    (isHomogeneousStokesOn_gradient_of_harmonicOnNhd ν
      (harmonicOnNhd_dipole_potential d F))).smul isOpen_compl_singleton
    (2 * unitSphereArea d * ν)⁻¹)

/-- Away from the origin, the $d$-dimensional Stokes doublet velocity field is divergence-free. -/
theorem pointwiseDiv_doubletVel (d : ℕ) (ν : ℝ) (F : EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    pointwiseDiv (doubletVel d ν F) x = 0 := by
  have hmem : x ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := mem_compl_singleton_iff.mpr hx
  have hev := (doubletVel_eq_on_compl_zero d ν F).eventuallyEq_of_mem
    (isOpen_compl_singleton.mem_nhds hmem)
  rw [pointwiseDiv_apply, hev.fderiv_eq, ← pointwiseDiv_apply]
  exact (isClassicalStokesSolutionOn_smul_gradient_dipole d ν F).pointwiseDiv_eq_zero hmem

/-- **Homogeneous classical Stokes PDE satisfaction for the doublet.** For every dimension
$d \in \mathbb{N}$, every viscosity $\nu \in \mathbb{R}$, and every dipole vector $F \in
\mathbb{R}^d$, the pair $(\mathcal{U}^{\mathrm{Db}}_{d, \nu}(F), 0)$ solves the homogeneous
classical Stokes system on $\mathbb{R}^d \setminus \{0\}$. -/
theorem isHomogeneousStokesOn_doubletVel (d : ℕ) (ν : ℝ) (F : EuclideanSpace ℝ (Fin d)) :
    IsHomogeneousStokesOn ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) ν (doubletVel d ν F) 0 := by
  rw [isHomogeneousStokesOn_iff, isClassicalStokesSolutionOn_iff]
  refine ⟨(contDiffOn_doubletVel d ν F).of_le (by simp), differentiableOn_const 0,
    fun _ hx ↦ pointwiseDiv_doubletVel d ν F (mem_compl_singleton_iff.mp hx), fun x hx ↦ ?_⟩
  have hev := (doubletVel_eq_on_compl_zero d ν F).eventuallyEq_of_mem
    (isOpen_compl_singleton.mem_nhds hx)
  have hlap : Δ (doubletVel d ν F) x =
      Δ ((2 * unitSphereArea d * ν)⁻¹ • ∇ (fun y ↦ ‖y‖ ^ (-(d : ℝ)) * ⟪y, F⟫_ℝ)) x := by
    rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, hev.fderiv.fderiv_eq]
  rw [stokesResidual_def, hlap, ← stokesResidual_def]
  exact (isClassicalStokesSolutionOn_smul_gradient_dipole d ν F).stokesResidual_eq hx

private lemma laplacian_dipole_smul_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E) {x : E} (hx : x ≠ 0) :
    Δ (fun y : E ↦ (‖y‖ ^ (-(Module.finrank ℝ E : ℝ)) * ⟪y, F⟫_ℝ) • y) x =
      (2 : ℝ) • ∇ (fun y : E ↦ ‖y‖ ^ (-(Module.finrank ℝ E : ℝ)) * ⟪y, F⟫_ℝ) x := by
  set p := -(Module.finrank ℝ E : ℝ)
  let g : E → ℝ := fun y ↦ ‖y‖ ^ p * ⟪y, F⟫_ℝ
  have hg_cd : ContDiffAt ℝ 2 g x :=
    ((contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)).mul
      (contDiffAt_id.inner ℝ contDiffAt_const)
  have hΔg : Δ g x = 0 := by
    rw [show g = fun y ↦ ⟪F, y⟫_ℝ * ‖y‖ ^ p from
        funext fun y ↦ by simp [g, mul_comm, real_inner_comm],
      TauCeti.laplacian_inner_mul_norm_rpow_of_ne F p hx]
    simp [p]
  have hΔid : Δ (fun y : E ↦ y) x = 0 := by
    rw [TauCeti.laplacian_eq_traceL, show fderiv ℝ (fun y : E ↦ y) = fun _ ↦ .id ℝ E from
      funext fun _ ↦ fderiv_fun_id, fderiv_fun_const, Pi.zero_apply, map_zero]
  simpa [g, hΔg, hΔid, fderiv_fun_id] using
    hg_cd.laplacian_fun_smul (g := fun y : E ↦ y) contDiffAt_id

/-- **Stokeslet–doublet Laplacian identity.** For $d \ge 3$, $\nu \ne 0$, $F \in \mathbb{R}^d$,
and $x \ne 0$,
$\Delta \mathcal{U}^{\mathrm{St}}_{d, \nu}(F)(x) =
2\,\mathcal{U}^{\mathrm{Db}}_{d, \nu}(F)(x)$. -/
theorem laplacian_stokesletVel_eq_two_smul_doubletVel {d : ℕ} (hd : 3 ≤ d) {ν : ℝ} (hν : ν ≠ 0)
    (F : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    Δ (stokesletVel d ν F) x = (2 : ℝ) • doubletVel d ν F x := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ‖y‖ ^ (-(d : ℝ)) * ⟪y, F⟫_ℝ
  let f₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ ‖y‖ ^ (2 - (d : ℝ)) • F
  let f₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (((d : ℝ) - 2) * ‖y‖ ^ (-(d : ℝ)) * ⟪y, F⟫_ℝ) • y
  have hf₁_cd : ContDiffAt ℝ 2 f₁ x :=
    ((contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)).smul contDiffAt_const
  have hdip_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ g y • y) x :=
    (((contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)).mul
      (contDiffAt_id.inner ℝ contDiffAt_const)).smul contDiffAt_id
  have hf₂_fun : f₂ = ((d : ℝ) - 2) • (fun y ↦ g y • y) := by
    funext y; simp only [f₂, g, Pi.smul_apply, smul_smul]; ring_nf
  have hf₂_cd : ContDiffAt ℝ 2 f₂ x := hf₂_fun ▸ hdip_cd.const_smul ((d : ℝ) - 2)
  have hΔ1 : Δ f₁ x = 0 := by
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) F
    have hcd0 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ (2 - (d : ℝ))) x :=
      (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)
    rw [show f₁ = L ∘ (fun y ↦ ‖y‖ ^ (2 - (d : ℝ))) from funext fun y ↦ by simp [f₁, L],
      hcd0.laplacian_CLM_comp_left, Function.comp_apply, TauCeti.laplacian_norm_rpow_of_ne _ hx]
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    rw [show (2 - (d : ℝ)) * (2 - (d : ℝ) + (d : ℝ) - 2) * ‖x‖ ^ (2 - (d : ℝ) - 2) = 0 by ring,
      map_zero]
  have hΔ2 : Δ f₂ x = (2 * ((d : ℝ) - 2)) • ∇ g x := by
    rw [hf₂_fun, laplacian_smul _ hdip_cd]
    have hlap_dip := laplacian_dipole_smul_id F hx
    simp only [finrank_euclideanSpace, Fintype.card_fin] at hlap_dip
    change ((d : ℝ) - 2) • Δ (fun y ↦ (‖y‖ ^ (-(d : ℝ)) * ⟪y, F⟫_ℝ) • y) x =
      (2 * ((d : ℝ) - 2)) • ∇ (fun y ↦ ‖y‖ ^ (-(d : ℝ)) * ⟪y, F⟫_ℝ) x
    rw [hlap_dip, smul_smul, mul_comm]
  have hΔvel : Δ (stokesletVel d ν F) x =
      (2 * ((d : ℝ) - 2) * unitSphereArea d * ν)⁻¹ • ((2 * ((d : ℝ) - 2)) • ∇ g x) := by
    rw [show stokesletVel d ν F = (2 * ((d : ℝ) - 2) * unitSphereArea d * ν)⁻¹ • (f₁ + f₂) from
        funext (stokesletVel_def d ν F),
      laplacian_smul (f := f₁ + f₂) _ (hf₁_cd.add hf₂_cd),
      hf₁_cd.laplacian_add hf₂_cd, hΔ1, hΔ2, zero_add]
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
  have harea : unitSphereArea d ≠ 0 := (unitSphereArea_pos (by omega)).ne'
  rw [hΔvel, doubletVel_eq_smul_gradient d ν F hx, smul_smul, smul_smul]
  refine congrArg (· • ∇ g x) ?_
  field_simp

private lemma doublet_inner_core_norm_sq {d : ℕ} (F : EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ‖‖x‖ ^ (-(d : ℝ)) • F - ((d : ℝ) * ‖x‖ ^ (-((d : ℝ) + 2)) * ⟪x, F⟫_ℝ) • x‖ ^ 2 =
      (‖x‖ ^ (-(d : ℝ))) ^ 2 *
        (‖F‖ ^ 2 + (((d : ℝ) - 1) ^ 2 - 1) * (⟪x, F⟫_ℝ / ‖x‖) ^ 2) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hx_ne : ‖x‖ ≠ 0 := hx_pos.ne'
  have hrpow : ‖x‖ ^ (-((d : ℝ) + 2)) = ‖x‖ ^ (-(d : ℝ)) * (‖x‖ ^ 2)⁻¹ := by
    rw [show -((d : ℝ) + 2) = -(d : ℝ) + (-2 : ℝ) by ring, Real.rpow_add hx_pos,
      show ‖x‖ ^ (-2 : ℝ) = (‖x‖ ^ 2)⁻¹ by rw [Real.rpow_neg hx_pos.le, Real.rpow_two]]
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm F x,
    abs_of_pos (Real.rpow_pos_of_pos hx_pos _), mul_pow, mul_pow, sq_abs, hrpow]
  field_simp
  ring

/-- Two-sided sharp norm bounds for the $d$-dimensional Stokes doublet velocity ($d \ge 2$,
$\nu > 0$, $x \ne 0$). -/
theorem norm_doubletVel_bounds {d : ℕ} (hd : 2 ≤ d) {ν : ℝ} (hν : 0 < ν)
    (F : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    (‖F‖ / (2 * unitSphereArea d * ν)) * ‖x‖ ^ (-(d : ℝ)) ≤ ‖doubletVel d ν F x‖ ∧
      ‖doubletVel d ν F x‖ ≤
        (((d : ℝ) - 1) * ‖F‖ / (2 * unitSphereArea d * ν)) * ‖x‖ ^ (-(d : ℝ)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 0 ≤ (d : ℝ) - 1 := by linarith
  have harea : 0 < unitSphereArea d := unitSphereArea_pos (by omega)
  have hden : 0 < 2 * unitSphereArea d * ν := by positivity
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hrp_pos : 0 < ‖x‖ ^ (-(d : ℝ)) := Real.rpow_pos_of_pos hx_pos _
  have hcoef_nn : 0 ≤ ((d : ℝ) - 1) ^ 2 - 1 := by nlinarith
  have hcs : (⟪x, F⟫_ℝ / ‖x‖) ^ 2 ≤ ‖F‖ ^ 2 := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hx_pos), ← sq_abs]
    calc |⟪x, F⟫_ℝ| ^ 2 ≤ (‖x‖ * ‖F‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x F) 2
      _ = ‖F‖ ^ 2 * ‖x‖ ^ 2 := by ring
  have hlow_sq :
      (‖x‖ ^ (-(d : ℝ)) * ‖F‖) ^ 2 ≤
        ‖‖x‖ ^ (-(d : ℝ)) • F - ((d : ℝ) * ‖x‖ ^ (-((d : ℝ) + 2)) * ⟪x, F⟫_ℝ) • x‖ ^ 2 := by
    rw [doublet_inner_core_norm_sq F hx]
    calc (‖x‖ ^ (-(d : ℝ)) * ‖F‖) ^ 2 = (‖x‖ ^ (-(d : ℝ))) ^ 2 * ‖F‖ ^ 2 := by ring
      _ ≤ (‖x‖ ^ (-(d : ℝ))) ^ 2 *
            (‖F‖ ^ 2 + (((d : ℝ) - 1) ^ 2 - 1) * (⟪x, F⟫_ℝ / ‖x‖) ^ 2) := by
          gcongr; exact le_add_of_nonneg_right (mul_nonneg hcoef_nn (sq_nonneg _))
  have hupp_sq :
      ‖‖x‖ ^ (-(d : ℝ)) • F - ((d : ℝ) * ‖x‖ ^ (-((d : ℝ) + 2)) * ⟪x, F⟫_ℝ) • x‖ ^ 2 ≤
        (‖x‖ ^ (-(d : ℝ)) * (((d : ℝ) - 1) * ‖F‖)) ^ 2 := by
    rw [doublet_inner_core_norm_sq F hx]
    calc (‖x‖ ^ (-(d : ℝ))) ^ 2 *
          (‖F‖ ^ 2 + (((d : ℝ) - 1) ^ 2 - 1) * (⟪x, F⟫_ℝ / ‖x‖) ^ 2)
        ≤ (‖x‖ ^ (-(d : ℝ))) ^ 2 * (‖F‖ ^ 2 + (((d : ℝ) - 1) ^ 2 - 1) * ‖F‖ ^ 2) := by gcongr
      _ = (‖x‖ ^ (-(d : ℝ)) * (((d : ℝ) - 1) * ‖F‖)) ^ 2 := by ring
  rw [doubletVel_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hden]
  refine ⟨?_, ?_⟩
  · calc (‖F‖ / (2 * unitSphereArea d * ν)) * ‖x‖ ^ (-(d : ℝ))
        = (2 * unitSphereArea d * ν)⁻¹ * (‖x‖ ^ (-(d : ℝ)) * ‖F‖) := by ring
      _ ≤ (2 * unitSphereArea d * ν)⁻¹ *
            ‖‖x‖ ^ (-(d : ℝ)) • F - ((d : ℝ) * ‖x‖ ^ (-((d : ℝ) + 2)) * ⟪x, F⟫_ℝ) • x‖ :=
          mul_le_mul_of_nonneg_left (le_of_sq_le_sq hlow_sq (norm_nonneg _))
            (inv_nonneg.mpr hden.le)
  · calc (2 * unitSphereArea d * ν)⁻¹ *
          ‖‖x‖ ^ (-(d : ℝ)) • F - ((d : ℝ) * ‖x‖ ^ (-((d : ℝ) + 2)) * ⟪x, F⟫_ℝ) • x‖
        ≤ (2 * unitSphereArea d * ν)⁻¹ *
            (‖x‖ ^ (-(d : ℝ)) * (((d : ℝ) - 1) * ‖F‖)) :=
          mul_le_mul_of_nonneg_left (le_of_sq_le_sq hupp_sq (by positivity))
            (inv_nonneg.mpr hden.le)
      _ = (((d : ℝ) - 1) * ‖F‖ / (2 * unitSphereArea d * ν)) * ‖x‖ ^ (-(d : ℝ)) := by ring

/-- Sharp lower bound on the $d$-dimensional Stokes doublet velocity norm ($d \ge 2$,
$\nu > 0$). -/
theorem le_norm_doubletVel {d : ℕ} (hd : 2 ≤ d) {ν : ℝ} (hν : 0 < ν)
    (F : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    (‖F‖ / (2 * unitSphereArea d * ν)) * ‖x‖ ^ (-(d : ℝ)) ≤ ‖doubletVel d ν F x‖ :=
  (norm_doubletVel_bounds hd hν F hx).1

/-- Sharp upper bound on the $d$-dimensional Stokes doublet velocity norm ($d \ge 2$,
$\nu > 0$). -/
theorem norm_doubletVel_le {d : ℕ} (hd : 2 ≤ d) {ν : ℝ} (hν : 0 < ν)
    (F : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ‖doubletVel d ν F x‖ ≤
      (((d : ℝ) - 1) * ‖F‖ / (2 * unitSphereArea d * ν)) * ‖x‖ ^ (-(d : ℝ)) :=
  (norm_doubletVel_bounds hd hν F hx).2

/-- Far-field decay $\mathcal{U}^{\mathrm{Db}}_{d, \nu}(F)(x) \to 0$ as $\|x\| \to \infty$
($d \ge 1$). -/
theorem tendsto_doubletVel_cocompact {d : ℕ} (hd : 1 ≤ d) (ν : ℝ)
    (F : EuclideanSpace ℝ (Fin d)) :
    Tendsto (doubletVel d ν F) (Filter.cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hpow : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (-(d : ℝ)))
      (Filter.cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) :=
    (tendsto_rpow_neg_atTop hd_pos).comp tendsto_norm_cocompact_atTop
  have hlim := hpow.const_mul (|(2 * unitSphereArea d * ν)⁻¹| * ((1 + (d : ℝ)) * ‖F‖))
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hx
  have hrpow : ‖x‖ ^ (-((d : ℝ) + 2)) * ‖x‖ * ‖x‖ = ‖x‖ ^ (-(d : ℝ)) := by
    rw [← Real.rpow_add_one hx.ne', ← Real.rpow_add_one hx.ne']
    congr 1
    ring
  have hcore :
      ‖‖x‖ ^ (-(d : ℝ)) • F - ((d : ℝ) * ‖x‖ ^ (-((d : ℝ) + 2)) * ⟪x, F⟫_ℝ) • x‖ ≤
        (1 + (d : ℝ)) * ‖F‖ * ‖x‖ ^ (-(d : ℝ)) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d),
      abs_of_nonneg (Real.rpow_nonneg hx.le _)]
    calc ‖x‖ ^ (-(d : ℝ)) * ‖F‖ + (d : ℝ) * ‖x‖ ^ (-((d : ℝ) + 2)) * |⟪x, F⟫_ℝ| * ‖x‖
        ≤ ‖x‖ ^ (-(d : ℝ)) * ‖F‖ +
            (d : ℝ) * ‖x‖ ^ (-((d : ℝ) + 2)) * (‖x‖ * ‖F‖) * ‖x‖ := by
          gcongr; exact abs_real_inner_le_norm x F
      _ = ‖x‖ ^ (-(d : ℝ)) * ‖F‖ +
            (d : ℝ) * ‖F‖ * (‖x‖ ^ (-((d : ℝ) + 2)) * ‖x‖ * ‖x‖) := by ring
      _ = (1 + (d : ℝ)) * ‖F‖ * ‖x‖ ^ (-(d : ℝ)) := by rw [hrpow]; ring
  rw [doubletVel_def, norm_smul, Real.norm_eq_abs]
  calc |(2 * unitSphereArea d * ν)⁻¹| *
        ‖‖x‖ ^ (-(d : ℝ)) • F - ((d : ℝ) * ‖x‖ ^ (-((d : ℝ) + 2)) * ⟪x, F⟫_ℝ) • x‖
      ≤ |(2 * unitSphereArea d * ν)⁻¹| * ((1 + (d : ℝ)) * ‖F‖ * ‖x‖ ^ (-(d : ℝ))) :=
        mul_le_mul_of_nonneg_left hcore (abs_nonneg _)
    _ = |(2 * unitSphereArea d * ν)⁻¹| * ((1 + (d : ℝ)) * ‖F‖) * ‖x‖ ^ (-(d : ℝ)) := by ring

end Doublet

end StokesFlow

end
