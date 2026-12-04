/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.DirichletSpectrum
public import PaperLib.Analysis.PDE.EllipticAnalytic.MorreyNirenberg
public import PaperLib.Analysis.PDE.RectangleSpectrum

import PaperLib.Analysis.Analytic.ZeroSet
import PaperLib.Analysis.PDE.BoxSineBasis
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Interior Real Analyticity and Nodal Sets of Dirichlet Eigenfunctions

Weak Dirichlet eigenfunctions $u \in H^1_0(\Omega)$ of the negative Laplacian $-\Delta$ on an open
set $\Omega \subseteq \mathbb{R}^n$ satisfy the shifted homogeneous Helmholtz equation
$-\Delta u - \kappa u = 0$ weakly on $\Omega$. By the Morrey--Nirenberg interior analyticity
theorem (`TauCeti.PDE.exists_analyticOnNhd_ae_eq_of_forall_energyFormH1`), every such $u$
admits a real-analytic representative $g : \Omega \to \mathbb{R}$ solving $-\Delta g = \kappa g$
pointwise on $\Omega$.

On connected open sets $\Omega$, any nonzero weak Dirichlet eigenfunction has nonzero $L^2(\Omega)$
value, so its analytic representative $g$ cannot vanish identically; Mityagin's zero-set theorem
(`AnalyticOnNhd.measure_setOf_eq_zero`, `AnalyticOnNhd.interior_setOf_eq_zero_eq_empty`) then shows
that both the nodal set $\{x \in \Omega \mid g x = 0\}$ and every pairwise product nodal set
$\{x \in \Omega \mid g_1 x \cdot g_2 x = 0\}$ have $n$-dimensional Lebesgue measure zero and empty
interior.

## Main declarations

* `TauCeti.PDE.exists_analyticOnNhd_ae_eq_of_isDirichletEigenfunction`: interior real analyticity
  of any weak Dirichlet eigenfunction of $-\Delta$.
* `TauCeti.PDE.value_ne_zero_of_isDirichletEigenfunction`,
  `TauCeti.PDE.exists_mem_ne_zero_of_isDirichletEigenfunction`: non-vanishing of the $L^2(\Omega)$
  value and pointwise non-vanishing of any a.e.-equal representative.
* `TauCeti.PDE.volume_setOf_eq_zero_of_isDirichletEigenfunction`,
  `TauCeti.PDE.interior_setOf_eq_zero_eq_empty_of_isDirichletEigenfunction`,
  `TauCeti.PDE.ae_ne_zero_of_isDirichletEigenfunction`: measure-zero and empty-interior nodal sets
  on connected open sets.
* `TauCeti.PDE.volume_setOf_mul_eq_zero_of_isDirichletEigenfunction`,
  `TauCeti.PDE.interior_setOf_mul_eq_zero_eq_empty_of_isDirichletEigenfunction`,
  `TauCeti.PDE.ae_mul_ne_zero_of_isDirichletEigenfunction`: measure-zero and empty-interior
  pairwise product nodal sets on connected open sets.
* `TauCeti.PDE.volume_nodalSet_openBox_zero_pi_finTwo`,
  `TauCeti.PDE.exists_disconnected_dirichletEigenfunction_vanishing_on_ball`: positive witness on
  $(0, \pi)^2$ and disconnected sharpness counterexample.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Laplacian Real Topology

/-! ### Interior Real Analyticity of Weak Dirichlet Eigenfunctions -/

section AnalyticRepresentative

private theorem memLp_energyIntegrand_laplacian_zero {n : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin n))) :
    MemLp (fun x ↦ energyIntegrand
        ((fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x)
        ((0 : EuclideanSpace ℝ (Fin n) → ℝ) x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) := by
  have h1 := uniformlyEllipticOn_const_one_one (n := Fin n)
    (Omega : Set (EuclideanSpace ℝ (Fin n)))
  exact memLp_energyIntegrand_of_bounds (mu := volume) (b := 0) (c := 0) (beta := 0) (gamma := 0)
    h1.upper_nonneg aestronglyMeasurable_const aestronglyMeasurable_const
    aestronglyMeasurable_const (fun _x hx eta xi ↦ h1.upper_bound hx eta xi)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- **Interior real analyticity of weak Dirichlet eigenfunctions.** Every `u ∈ H¹₀(Ω)` solving
`energyFormH1 (fun _ ↦ 1) 0 0 u v = κ * ⟪value u, value v⟫` for all `v ∈ H¹₀(Ω)` agrees almost
everywhere on `Ω` with a real-analytic function `g : EuclideanSpace ℝ (Fin n) → ℝ` satisfying
`-Δ g x = κ * g x` pointwise for all `x ∈ Ω`. -/
theorem exists_analyticOnNhd_ae_eq_of_isDirichletEigenfunction {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {kappa : ℝ} {u : W1p0 volume Omega 2}
    (hu : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
          (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa * ⟪W1p.value (u : W1p volume Omega 2),
          W1p.value (v : W1p volume Omega 2)⟫_ℝ) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      AnalyticOnNhd ℝ g Omega ∧
      (W1p.value (u : W1p volume Omega 2) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))] g ∧
      ∀ x ∈ Omega, -Δ g x = kappa * g x := by
  have hcoeff := memLp_energyIntegrand_laplacian_zero Omega
  have hu_shift : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 (fun _ ↦ -kappa)
          (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        ∫ x in Omega, (0 : EuclideanSpace ℝ (Fin n) → ℝ) x *
          W1p.value (v : W1p volume Omega 2) x := fun v ↦ by
    have h0 : (∫ x in Omega, (0 : EuclideanSpace ℝ (Fin n) → ℝ) x *
        W1p.value (v : W1p volume Omega 2) x) = 0 := by
      simp
    rw [h0]
    have h1 := energyFormH1_mass_sub_const (a := fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ))
      (b := (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
      (c := (0 : EuclideanSpace ℝ (Fin n) → ℝ)) hcoeff kappa
      (u : W1p volume Omega 2) (v : W1p volume Omega 2)
    have h2 : energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 (fun _ ↦ -kappa)
          (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ))
          (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          (fun x ↦ (0 : EuclideanSpace ℝ (Fin n) → ℝ) x - kappa)
          (u : W1p volume Omega 2) (v : W1p volume Omega 2) := by
      rw [energyFormH1_def, energyFormH1_def]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp
    rw [h2, h1, hu v]
    ring
  obtain ⟨g, hg_an, hug, hEq⟩ :=
    exists_analyticOnNhd_ae_eq_of_forall_energyFormH1
      (W := fun _ ↦ -kappa) (F := 0) analyticOnNhd_const analyticOnNhd_const hu_shift
  refine ⟨g, hg_an, hug, fun x hx ↦ ?_⟩
  have h1 := hEq x hx
  simp only [Pi.zero_apply] at h1
  linarith

end AnalyticRepresentative

/-! ### Non-Vanishing and Nodal Sets on Connected Domains -/

section NodalSets

private theorem energyFormH1_one_zero_zero_self {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p volume Omega 2) :
    energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 u u =
      ‖W1p.gradient u‖ ^ 2 := by
  rw [energyFormH1_def, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.zero_apply, jetField_apply, energyIntegrand_apply, matrixBilinearForm_self,
    toQuadraticForm'_one, driftForm_apply, inner_zero_left, zero_mul, add_zero, massForm_apply,
    zero_mul]
  rw [real_inner_self_eq_norm_sq]

/-- A nonzero weak Dirichlet eigenfunction `u ∈ H¹₀(Ω)` of `-Δ` has nonzero `L²(Ω)` value. -/
theorem value_ne_zero_of_isDirichletEigenfunction {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {kappa : ℝ} {u : W1p0 volume Omega 2}
    (hu_ne : u ≠ 0)
    (hu : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
          (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa * ⟪W1p.value (u : W1p volume Omega 2),
          W1p.value (v : W1p volume Omega 2)⟫_ℝ) :
    W1p.value (u : W1p volume Omega 2) ≠ 0 := by
  intro hval
  have hgrad_sq : ‖W1p.gradient (u : W1p volume Omega 2)‖ ^ 2 = 0 := by
    have hself := hu u
    rw [energyFormH1_one_zero_zero_self, hval, inner_zero_left, mul_zero] at hself
    exact hself
  have hnorm_sq : ‖(u : W1p volume Omega 2)‖ ^ 2 = 0 := by
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hval, norm_zero, zero_pow two_ne_zero,
      zero_add, hgrad_sq]
  have hzero : (u : W1p volume Omega 2) = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm_sq)
  exact hu_ne (Subtype.ext hzero)

/-- Any function `g` agreeing almost everywhere on `Ω` with the value of a nonzero weak Dirichlet
eigenfunction `u ∈ H¹₀(Ω)` is nonzero at some point of `Ω`. -/
theorem exists_mem_ne_zero_of_isDirichletEigenfunction {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {kappa : ℝ} {u : W1p0 volume Omega 2}
    (hu_ne : u ≠ 0)
    (hu : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
          (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa * ⟪W1p.value (u : W1p volume Omega 2),
          W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hug : (W1p.value (u : W1p volume Omega 2) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))] g) :
    ∃ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))), g x ≠ 0 := by
  have hval_ne := value_ne_zero_of_isDirichletEigenfunction hu_ne hu
  by_contra hzero
  push Not at hzero
  apply hval_ne
  apply Lp.ext
  filter_upwards [hug, ae_restrict_mem Omega.isOpen.measurableSet,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))] with x hx hxΩ hz
  rw [hx, hz, Pi.zero_apply]
  exact hzero x hxΩ

/-- On a connected open set `Ω`, the nodal set `{x ∈ Ω | g x = 0}` of the real-analytic
representative `g` of any nonzero weak Dirichlet eigenfunction has Lebesgue measure zero. -/
theorem volume_setOf_eq_zero_of_isDirichletEigenfunction {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {kappa : ℝ} {u : W1p0 volume Omega 2} (hu_ne : u ≠ 0)
    (hu : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
          (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa * ⟪W1p.value (u : W1p volume Omega 2),
          W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_an : AnalyticOnNhd ℝ g Omega)
    (hug : (W1p.value (u : W1p volume Omega 2) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))] g) :
    volume {x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) | g x = 0} = 0 :=
  hg_an.measure_setOf_eq_zero hconn
    (exists_mem_ne_zero_of_isDirichletEigenfunction hu_ne hu hug)

/-- On a connected open set `Ω`, the nodal set `{x ∈ Ω | g x = 0}` of the real-analytic
representative `g` of any nonzero weak Dirichlet eigenfunction has empty interior. -/
theorem interior_setOf_eq_zero_eq_empty_of_isDirichletEigenfunction {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {kappa : ℝ} {u : W1p0 volume Omega 2} (hu_ne : u ≠ 0)
    (hu : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
          (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa * ⟪W1p.value (u : W1p volume Omega 2),
          W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_an : AnalyticOnNhd ℝ g Omega)
    (hug : (W1p.value (u : W1p volume Omega 2) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))] g) :
    interior {x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) | g x = 0} = ∅ :=
  hg_an.interior_setOf_eq_zero_eq_empty hconn
    (exists_mem_ne_zero_of_isDirichletEigenfunction hu_ne hu hug)

/-- On a connected open set `Ω`, the real-analytic representative `g` of any nonzero weak Dirichlet
eigenfunction is nonzero almost everywhere on `Ω`. -/
theorem ae_ne_zero_of_isDirichletEigenfunction {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {kappa : ℝ} {u : W1p0 volume Omega 2} (hu_ne : u ≠ 0)
    (hu : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
          (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa * ⟪W1p.value (u : W1p volume Omega 2),
          W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_an : AnalyticOnNhd ℝ g Omega)
    (hug : (W1p.value (u : W1p volume Omega 2) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))] g) :
    ∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), g x ≠ 0 := by
  have hnull := volume_setOf_eq_zero_of_isDirichletEigenfunction hconn hu_ne hu hg_an hug
  have hnull_res : (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))
      {x | g x = 0} = 0 := by
    rw [Measure.restrict_apply' Omega.isOpen.measurableSet]
    convert hnull using 2
    ext x
    simp [and_comm]
  exact compl_mem_ae_iff.2 hnull_res

/-- On a connected open set `Ω`, the product `g₁ * g₂` of real-analytic representatives of two
nonzero weak Dirichlet eigenfunctions has a Lebesgue-null zero locus `{x ∈ Ω | g₁ x * g₂ x = 0}`.
-/
theorem volume_setOf_mul_eq_zero_of_isDirichletEigenfunction {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {kappa₁ kappa₂ : ℝ} {u₁ u₂ : W1p0 volume Omega 2} (hu₁_ne : u₁ ≠ 0) (hu₂_ne : u₂ ≠ 0)
    (hu₁ : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
          (u₁ : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa₁ * ⟪W1p.value (u₁ : W1p volume Omega 2),
          W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    (hu₂ : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
          (u₂ : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa₂ * ⟪W1p.value (u₂ : W1p volume Omega 2),
          W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₁_an : AnalyticOnNhd ℝ g₁ Omega) (hg₂_an : AnalyticOnNhd ℝ g₂ Omega)
    (hug₁ : (W1p.value (u₁ : W1p volume Omega 2) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))] g₁)
    (hug₂ : (W1p.value (u₂ : W1p volume Omega 2) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))] g₂) :
    volume {x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) | g₁ x * g₂ x = 0} = 0 := by
  have hnull₁ := volume_setOf_eq_zero_of_isDirichletEigenfunction hconn hu₁_ne hu₁ hg₁_an hug₁
  have hnull₂ := volume_setOf_eq_zero_of_isDirichletEigenfunction hconn hu₂_ne hu₂ hg₂_an hug₂
  have hsub : {x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) | g₁ x * g₂ x = 0} ⊆
      {x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) | g₁ x = 0} ∪
        {x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) | g₂ x = 0} := by
    intro x ⟨hxΩ, hmul⟩
    rcases mul_eq_zero.1 hmul with h1 | h2
    · exact Or.inl ⟨hxΩ, h1⟩
    · exact Or.inr ⟨hxΩ, h2⟩
  exact measure_mono_null hsub (measure_union_null hnull₁ hnull₂)

/-- On a connected open set `Ω`, the zero locus `{x ∈ Ω | g₁ x * g₂ x = 0}` of the product of
real-analytic representatives of two nonzero weak Dirichlet eigenfunctions has empty interior. -/
theorem interior_setOf_mul_eq_zero_eq_empty_of_isDirichletEigenfunction {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {kappa₁ kappa₂ : ℝ} {u₁ u₂ : W1p0 volume Omega 2} (hu₁_ne : u₁ ≠ 0) (hu₂_ne : u₂ ≠ 0)
    (hu₁ : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
          (u₁ : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa₁ * ⟪W1p.value (u₁ : W1p volume Omega 2),
          W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    (hu₂ : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
          (u₂ : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa₂ * ⟪W1p.value (u₂ : W1p volume Omega 2),
          W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₁_an : AnalyticOnNhd ℝ g₁ Omega) (hg₂_an : AnalyticOnNhd ℝ g₂ Omega)
    (hug₁ : (W1p.value (u₁ : W1p volume Omega 2) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))] g₁)
    (hug₂ : (W1p.value (u₂ : W1p volume Omega 2) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))] g₂) :
    interior {x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) | g₁ x * g₂ x = 0} = ∅ := by
  have hnull :=
    volume_setOf_mul_eq_zero_of_isDirichletEigenfunction hconn hu₁_ne hu₂_ne hu₁ hu₂ hg₁_an hg₂_an
      hug₁ hug₂
  by_contra hemp
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hemp
  have hpos :
      0 < volume (interior {x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) | g₁ x * g₂ x = 0}) :=
    isOpen_interior.measure_pos volume ⟨x, hx⟩
  have hle : volume (interior {x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) | g₁ x * g₂ x = 0}) ≤
      0 := hnull ▸ measure_mono interior_subset
  exact hpos.not_ge hle

/-- On a connected open set `Ω`, the product `g₁ x * g₂ x` of real-analytic representatives of two
nonzero weak Dirichlet eigenfunctions is nonzero almost everywhere on `Ω`. -/
theorem ae_mul_ne_zero_of_isDirichletEigenfunction {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {kappa₁ kappa₂ : ℝ} {u₁ u₂ : W1p0 volume Omega 2} (hu₁_ne : u₁ ≠ 0) (hu₂_ne : u₂ ≠ 0)
    (hu₁ : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
          (u₁ : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa₁ * ⟪W1p.value (u₁ : W1p volume Omega 2),
          W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    (hu₂ : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
          (u₂ : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa₂ * ⟪W1p.value (u₂ : W1p volume Omega 2),
          W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₁_an : AnalyticOnNhd ℝ g₁ Omega) (hg₂_an : AnalyticOnNhd ℝ g₂ Omega)
    (hug₁ : (W1p.value (u₁ : W1p volume Omega 2) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))] g₁)
    (hug₂ : (W1p.value (u₂ : W1p volume Omega 2) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))] g₂) :
    ∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), g₁ x * g₂ x ≠ 0 := by
  have hae₁ := ae_ne_zero_of_isDirichletEigenfunction hconn hu₁_ne hu₁ hg₁_an hug₁
  have hae₂ := ae_ne_zero_of_isDirichletEigenfunction hconn hu₂_ne hu₂ hg₂_an hug₂
  filter_upwards [hae₁, hae₂] with x hx₁ hx₂
  exact mul_ne_zero hx₁ hx₂

end NodalSets

/-! ### Positive Witness and Disconnected Sharpness Counterexample -/

section Witnesses

private theorem hab_zero_pi : ∀ _ : Fin 2, (0 : ℝ) < π := fun _ ↦ Real.pi_pos

private theorem disjoint_openBox_zero_pi_shifted :
    Disjoint
      (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π) : Set (EuclideanSpace ℝ (Fin 2)))
      (openBox (ι := Fin 2) ![4, 0] ![4 + π, π] : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have h1 : x 0 < π := ((mem_openBox_iff _ _ _).1 hx₁ 0).2
  have h2 : (4 : ℝ) < x 0 := ((mem_openBox_iff _ _ _).1 hx₂ 0).1
  linarith [Real.pi_lt_four]

private noncomputable def restrictTestFunctionDisjoint
    {B₁ B₂ Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Disjoint (B₁ : Set (EuclideanSpace ℝ (Fin 2))) (B₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hcov : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (B₁ : Set _) ∪ (B₂ : Set _))
    (phi : 𝓓(Ω, ℝ)) : 𝓓(B₁, ℝ) := by
  classical
  refine
    { toFun := fun x ↦ if x ∈ (B₁ : Set (EuclideanSpace ℝ (Fin 2))) then phi x else 0
      contDiff' := contDiff_iff_contDiffAt.2 fun x ↦ ?_
      hasCompactSupport' := ?_
      tsupport_subset' := ?_ }
  · by_cases hx₁ : x ∈ (B₁ : Set (EuclideanSpace ℝ (Fin 2)))
    · have heq : (fun y ↦ if y ∈ (B₁ : Set (EuclideanSpace ℝ (Fin 2))) then phi y else 0) =ᶠ[𝓝 x]
          phi := Filter.eventuallyEq_of_mem (B₁.isOpen.mem_nhds hx₁) fun y hy ↦ by
        simp only [hy, ↓reduceIte]
      exact (phi.contDiff.contDiffAt).congr_of_eventuallyEq heq
    · by_cases hxK : x ∈ tsupport phi
      · have hxU : x ∈ (B₁ : Set _) ∪ (B₂ : Set _) := hcov (phi.tsupport_subset hxK)
        have hx₂ : x ∈ (B₂ : Set (EuclideanSpace ℝ (Fin 2))) := hxU.resolve_left hx₁
        have heq : (fun y ↦ if y ∈ (B₁ : Set (EuclideanSpace ℝ (Fin 2))) then phi y else 0) =ᶠ[𝓝 x]
            fun _ ↦ 0 :=
          Filter.eventuallyEq_of_mem (B₂.isOpen.mem_nhds hx₂) fun y hy ↦ by
            have hy₁ : y ∉ (B₁ : Set (EuclideanSpace ℝ (Fin 2))) := Set.disjoint_right.1 hdisj hy
            simp only [hy₁, ↓reduceIte]
        exact contDiffAt_const.congr_of_eventuallyEq heq
      · have heq : (fun y ↦ if y ∈ (B₁ : Set (EuclideanSpace ℝ (Fin 2))) then phi y else 0) =ᶠ[𝓝 x]
            fun _ ↦ 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hxK] with y hy
          by_cases hy₁ : y ∈ (B₁ : Set (EuclideanSpace ℝ (Fin 2)))
          · simp only [hy₁, ↓reduceIte, image_eq_zero_of_notMem_tsupport hy]
          · simp only [hy₁, ↓reduceIte]
        exact contDiffAt_const.congr_of_eventuallyEq heq
  · have hclosed : IsClosed (tsupport phi ∩ (B₂ : Set (EuclideanSpace ℝ (Fin 2)))ᶜ) :=
      (isClosed_tsupport _).inter B₂.isOpen.isClosed_compl
    have hcompact : IsCompact (tsupport phi ∩ (B₂ : Set (EuclideanSpace ℝ (Fin 2)))ᶜ) :=
      phi.hasCompactSupport.isCompact.of_isClosed_subset hclosed Set.inter_subset_left
    refine HasCompactSupport.of_support_subset_isCompact hcompact fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    by_cases hx₁ : x ∈ (B₁ : Set (EuclideanSpace ℝ (Fin 2)))
    · simp only [hx₁, ↓reduceIte] at hx
      exact ⟨subset_tsupport _ hx, Set.disjoint_left.1 hdisj hx₁⟩
    · simp only [hx₁, ↓reduceIte] at hx
      exact False.elim (hx rfl)
  · have hclosed : IsClosed (tsupport phi ∩ (B₂ : Set (EuclideanSpace ℝ (Fin 2)))ᶜ) :=
      (isClosed_tsupport _).inter B₂.isOpen.isClosed_compl
    refine (closure_minimal ?_ hclosed).trans fun x hx ↦ ?_
    · intro x hx
      rw [Function.mem_support] at hx
      by_cases hx₁ : x ∈ (B₁ : Set (EuclideanSpace ℝ (Fin 2)))
      · simp only [hx₁, ↓reduceIte] at hx
        exact ⟨subset_tsupport _ hx, Set.disjoint_left.1 hdisj hx₁⟩
      · simp only [hx₁, ↓reduceIte] at hx
        exact False.elim (hx rfl)
    · exact (hcov (phi.tsupport_subset hx.1)).resolve_right hx.2

private lemma restrictTestFunctionDisjoint_apply_of_mem
    {B₁ B₂ Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Disjoint (B₁ : Set (EuclideanSpace ℝ (Fin 2))) (B₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hcov : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (B₁ : Set _) ∪ (B₂ : Set _))
    (phi : 𝓓(Ω, ℝ)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (B₁ : Set (EuclideanSpace ℝ (Fin 2)))) :
    restrictTestFunctionDisjoint hdisj hcov phi x = phi x :=
  ite_eq_left hx

private lemma extendByZeroL_ofTestFunction {B₁ Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hB₁Ω : B₁ ≤ Ω) (psi : 𝓓(B₁, ℝ)) :
    W1p0.extendByZeroL hB₁Ω
      ⟨W1p.ofTestFunctionₗ volume B₁ 2 psi, W1p.ofTestFunctionₗ_mem_w1p0Submodule psi⟩ =
      ⟨W1p.ofTestFunctionₗ volume Ω 2 (TestFunction.monoCLM ℝ psi),
        W1p.ofTestFunctionₗ_mem_w1p0Submodule _⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  simp [W1p0.coe_extendByZeroL]

private lemma inner_extendByZero_testFunction_eq_monoCLM
    {B₁ B₂ Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hB₁Ω : B₁ ≤ Ω)
    (hdisj : Disjoint (B₁ : Set (EuclideanSpace ℝ (Fin 2))) (B₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hcov : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (B₁ : Set _) ∪ (B₂ : Set _))
    (u₁ : W1p0 volume B₁ 2) (phi : 𝓓(Ω, ℝ)) :
    ⟪W1p.value ((W1p0.extendByZeroL hB₁Ω u₁ : W1p0 volume Ω 2) : W1p volume Ω 2),
      W1p.value (W1p.ofTestFunctionₗ volume Ω 2 phi)⟫_ℝ =
    ⟪W1p.value ((W1p0.extendByZeroL hB₁Ω u₁ : W1p0 volume Ω 2) : W1p volume Ω 2),
      W1p.value (W1p.ofTestFunctionₗ volume Ω 2
        (TestFunction.monoCLM ℝ (restrictTestFunctionDisjoint hdisj hcov phi)))⟫_ℝ := by
  let psi : 𝓓(B₁, ℝ) := restrictTestFunctionDisjoint hdisj hcov phi
  have hpsi_eq : ∀ x ∈ (B₁ : Set (EuclideanSpace ℝ (Fin 2))), psi x = phi x :=
    fun _ hx ↦ restrictTestFunctionDisjoint_apply_of_mem hdisj hcov phi hx
  have hmono_apply : ∀ x, ((TestFunction.monoCLM ℝ psi : 𝓓(Ω, ℝ)) x) = psi x := fun x ↦ by
    simp [TestFunction.monoCLM, hB₁Ω]
  have hval_ext :
      (W1p.value (W1p0.extendByZeroL hB₁Ω u₁ : W1p volume Ω 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
        (B₁ : Set (EuclideanSpace ℝ (Fin 2))).indicator
          (W1p.value (u₁ : W1p volume B₁ 2) : EuclideanSpace ℝ (Fin 2) → ℝ) := by
    rw [W1p0.value_extendByZeroL]
    exact coeFn_extendByZeroLpₗᵢ ℝ B₁.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.2 hB₁Ω) (W1p.value (u₁ : W1p volume B₁ 2))
  have hu_zero : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))),
      x ∉ (B₁ : Set (EuclideanSpace ℝ (Fin 2))) →
        W1p.value (W1p0.extendByZeroL hB₁Ω u₁ : W1p volume Ω 2) x = 0 := by
    filter_upwards [hval_ext] with x hx hnot
    rw [hx, Set.indicator_of_notMem hnot]
  let v_ext : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    W1p.value (W1p0.extendByZeroL hB₁Ω u₁ : W1p volume Ω 2)
  let v_phi : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    W1p.value (W1p.ofTestFunctionₗ volume Ω 2 phi)
  let v_psi : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    W1p.value (W1p.ofTestFunctionₗ volume Ω 2 (TestFunction.monoCLM ℝ psi))
  change ⟪v_ext, v_phi⟫_ℝ = ⟪v_ext, v_psi⟫_ℝ
  rw [L2.inner_def v_ext v_phi, L2.inner_def v_ext v_psi]
  refine integral_congr_ae ?_
  filter_upwards [hu_zero, W1p.value_ofTestFunctionₗ_ae (p := 2) phi,
    W1p.value_ofTestFunctionₗ_ae (p := 2) (TestFunction.monoCLM ℝ psi)] with x hxz hφ hψ
  by_cases hx₁ : x ∈ (B₁ : Set (EuclideanSpace ℝ (Fin 2)))
  · have hpt : ((TestFunction.monoCLM ℝ psi : 𝓓(Ω, ℝ)) x) = phi x := by
      rw [hmono_apply x, hpsi_eq x hx₁]
    dsimp only [v_ext, v_phi, v_psi]
    simp only [RCLike.inner_apply, conj_trivial, hφ, hψ, hpt]
  · dsimp only [v_ext, v_phi, v_psi]
    simp only [RCLike.inner_apply, conj_trivial, hxz hx₁, mul_zero]

private lemma inner_extendByZero_testFunction {B₁ B₂ Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hB₁Ω : B₁ ≤ Ω)
    (hdisj : Disjoint (B₁ : Set (EuclideanSpace ℝ (Fin 2))) (B₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hcov : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (B₁ : Set _) ∪ (B₂ : Set _))
    (u₁ : W1p0 volume B₁ 2) (phi : 𝓓(Ω, ℝ)) :
    ⟪W1p.value ((W1p0.extendByZeroL hB₁Ω u₁ : W1p0 volume Ω 2) : W1p volume Ω 2),
      W1p.value (W1p.ofTestFunctionₗ volume Ω 2 phi)⟫_ℝ =
    ⟪W1p.value (u₁ : W1p volume B₁ 2),
      W1p.value (W1p.ofTestFunctionₗ volume B₁ 2
        (restrictTestFunctionDisjoint hdisj hcov phi))⟫_ℝ := by
  let psi : 𝓓(B₁, ℝ) := restrictTestFunctionDisjoint hdisj hcov phi
  let v_psi : W1p0 volume B₁ 2 :=
    ⟨W1p.ofTestFunctionₗ volume B₁ 2 psi, W1p.ofTestFunctionₗ_mem_w1p0Submodule psi⟩
  have hψ_w1p : W1p.ofTestFunctionₗ volume Ω 2 (TestFunction.monoCLM ℝ psi) =
      ((W1p0.extendByZeroL hB₁Ω v_psi : W1p0 volume Ω 2) : W1p volume Ω 2) :=
    congrArg Subtype.val (extendByZeroL_ofTestFunction hB₁Ω psi).symm
  calc ⟪W1p.value ((W1p0.extendByZeroL hB₁Ω u₁ : W1p0 volume Ω 2) : W1p volume Ω 2),
        W1p.value (W1p.ofTestFunctionₗ volume Ω 2 phi)⟫_ℝ
      = ⟪W1p.value ((W1p0.extendByZeroL hB₁Ω u₁ : W1p0 volume Ω 2) : W1p volume Ω 2),
          W1p.value (W1p.ofTestFunctionₗ volume Ω 2 (TestFunction.monoCLM ℝ psi))⟫_ℝ :=
        inner_extendByZero_testFunction_eq_monoCLM hB₁Ω hdisj hcov u₁ phi
    _ = ⟪W1p.value ((W1p0.extendByZeroL hB₁Ω u₁ : W1p0 volume Ω 2) : W1p volume Ω 2),
          W1p.value ((W1p0.extendByZeroL hB₁Ω v_psi : W1p0 volume Ω 2) : W1p volume Ω 2)⟫_ℝ :=
        congrArg (fun w ↦ ⟪W1p.value ((W1p0.extendByZeroL hB₁Ω u₁ : W1p0 volume Ω 2) :
          W1p volume Ω 2), W1p.value w⟫_ℝ) hψ_w1p
    _ = ⟪extendByZeroLpₗᵢ (F := ℝ) (p := 2) ℝ volume B₁.isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.2 hB₁Ω) (W1p.value (u₁ : W1p volume B₁ 2)),
          extendByZeroLpₗᵢ (F := ℝ) (p := 2) ℝ volume B₁.isOpen.measurableSet.nullMeasurableSet
            (SetLike.coe_subset_coe.2 hB₁Ω) (W1p.value (v_psi : W1p volume B₁ 2))⟫_ℝ := by
        rw [W1p0.value_extendByZeroL hB₁Ω u₁, W1p0.value_extendByZeroL hB₁Ω v_psi]
    _ = ⟪W1p.value (u₁ : W1p volume B₁ 2),
          W1p.value (W1p.ofTestFunctionₗ volume B₁ 2 psi)⟫_ℝ :=
        (extendByZeroLpₗᵢ (F := ℝ) (p := 2) ℝ volume B₁.isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.2 hB₁Ω)).inner_map_map
          (W1p.value (u₁ : W1p volume B₁ 2))
          (W1p.value (W1p.ofTestFunctionₗ volume B₁ 2 psi))

private lemma energyFormH1_extendByZero_testFunction_eq_monoCLM
    {B₁ B₂ Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hB₁Ω : B₁ ≤ Ω)
    (hdisj : Disjoint (B₁ : Set (EuclideanSpace ℝ (Fin 2))) (B₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hcov : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (B₁ : Set _) ∪ (B₂ : Set _))
    (u₁ : W1p0 volume B₁ 2) (phi : 𝓓(Ω, ℝ)) :
    energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
        ((W1p0.extendByZeroL hB₁Ω u₁ : W1p0 volume Ω 2) : W1p volume Ω 2)
        (W1p.ofTestFunctionₗ volume Ω 2 phi) =
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
        ((W1p0.extendByZeroL hB₁Ω u₁ : W1p0 volume Ω 2) : W1p volume Ω 2)
        ((W1p0.extendByZeroL hB₁Ω ⟨W1p.ofTestFunctionₗ volume B₁ 2
          (restrictTestFunctionDisjoint hdisj hcov phi),
          W1p.ofTestFunctionₗ_mem_w1p0Submodule _⟩ : W1p0 volume Ω 2) :
          W1p volume Ω 2) := by
  let psi : 𝓓(B₁, ℝ) := restrictTestFunctionDisjoint hdisj hcov phi
  let phi_ext : 𝓓(Ω, ℝ) := TestFunction.monoCLM ℝ psi
  let u_ext : W1p volume Ω 2 :=
    ((W1p0.extendByZeroL hB₁Ω u₁ : W1p0 volume Ω 2) : W1p volume Ω 2)
  let w_ext : W1p volume Ω 2 :=
    ((W1p0.extendByZeroL hB₁Ω ⟨W1p.ofTestFunctionₗ volume B₁ 2 psi,
      W1p.ofTestFunctionₗ_mem_w1p0Submodule psi⟩ : W1p0 volume Ω 2) : W1p volume Ω 2)
  have hdefL := energyFormH1_def (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
    u_ext (W1p.ofTestFunctionₗ volume Ω 2 phi)
  have hdefR := energyFormH1_def (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 u_ext w_ext
  change energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
    u_ext (W1p.ofTestFunctionₗ volume Ω 2 phi) =
    energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 u_ext w_ext
  rw [hdefL, hdefR]
  have hgrad_ext_eq :
      W1p.gradient u_ext =
        extendByZeroLpₗᵢ (F := EuclideanSpace ℝ (Fin 2)) (p := 2) ℝ volume
          B₁.isOpen.measurableSet.nullMeasurableSet (SetLike.coe_subset_coe.2 hB₁Ω)
          (W1p.gradient (u₁ : W1p volume B₁ 2)) :=
    W1p0.gradient_extendByZeroL hB₁Ω u₁
  have hg_ext : (W1p.gradient u_ext :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      (B₁ : Set (EuclideanSpace ℝ (Fin 2))).indicator
        (W1p.gradient (u₁ : W1p volume B₁ 2) :
          EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
    refine (EventuallyEq.of_eq (congrArg
      (fun f : Lp (EuclideanSpace ℝ (Fin 2)) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ↦
        (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
      hgrad_ext_eq)).trans ?_
    exact coeFn_extendByZeroLpₗᵢ ℝ B₁.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.2 hB₁Ω) (W1p.gradient (u₁ : W1p volume B₁ 2))
  have hg_zero : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))),
      x ∉ (B₁ : Set (EuclideanSpace ℝ (Fin 2))) →
        W1p.gradient u_ext x = 0 := by
    filter_upwards [hg_ext] with x hx hnot
    rw [hx, Set.indicator_of_notMem hnot]
  have h_eqon : EqOn (phi_ext : EuclideanSpace ℝ (Fin 2) → ℝ) phi
      (B₁ : Set (EuclideanSpace ℝ (Fin 2))) := fun x hx ↦ by
    have hmono : phi_ext x = psi x := by simp [phi_ext, TestFunction.monoCLM, hB₁Ω]
    rw [hmono]
    exact restrictTestFunctionDisjoint_apply_of_mem hdisj hcov phi hx
  have hgrad_eq : ∀ x ∈ (B₁ : Set (EuclideanSpace ℝ (Fin 2))),
      gradient (phi_ext : EuclideanSpace ℝ (Fin 2) → ℝ) x = gradient phi x := fun x hx ↦ by
    have hfd : fderiv ℝ (phi_ext : EuclideanSpace ℝ (Fin 2) → ℝ) x = fderiv ℝ phi x :=
      Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (B₁.isOpen.mem_nhds hx)
        fun y hy ↦ h_eqon hy)
    simp only [gradient, hfd]
  have hφg_ae : ⇑(W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 phi)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      gradient (phi : EuclideanSpace ℝ (Fin 2) → ℝ) := by
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae 2 phi
  have hψg_ae : ⇑(W1p.gradient w_ext) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      gradient (phi_ext : EuclideanSpace ℝ (Fin 2) → ℝ) := by
    have hsub_val : w_ext = W1p.ofTestFunctionₗ volume Ω 2 phi_ext :=
      congrArg Subtype.val (extendByZeroL_ofTestFunction hB₁Ω psi)
    have hgrad_congr :
        (W1p.gradient w_ext : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
        (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 phi_ext) :
          EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
      congrArg (fun w : W1p volume Ω 2 ↦
        (W1p.gradient w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) hsub_val
    refine (EventuallyEq.of_eq hgrad_congr).trans ?_
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae 2 phi_ext
  refine integral_congr_ae ?_
  filter_upwards [hg_zero, hφg_ae, hψg_ae] with x hgz hφg hψg
  by_cases hx₁ : x ∈ (B₁ : Set (EuclideanSpace ℝ (Fin 2)))
  · simp only [energyIntegrand_apply, jetField_apply, matrixBilinearForm_apply,
      Matrix.one_mulVec, driftForm_apply, inner_zero_left, zero_mul, add_zero,
      massForm_apply, Pi.zero_apply, hφg, hψg, hgrad_eq x hx₁]
  · simp only [energyIntegrand_apply, jetField_apply, matrixBilinearForm_apply,
      Matrix.one_mulVec, driftForm_apply, inner_zero_left, zero_mul, add_zero,
      massForm_apply, Pi.zero_apply, hgz hx₁, WithLp.ofLp_zero, dotProduct_zero]

private lemma energyFormH1_extendByZero_testFunction {B₁ B₂ Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hB₁Ω : B₁ ≤ Ω)
    (hdisj : Disjoint (B₁ : Set (EuclideanSpace ℝ (Fin 2))) (B₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hcov : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (B₁ : Set _) ∪ (B₂ : Set _))
    (u₁ : W1p0 volume B₁ 2) (phi : 𝓓(Ω, ℝ)) :
    energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
        ((W1p0.extendByZeroL hB₁Ω u₁ : W1p0 volume Ω 2) : W1p volume Ω 2)
        (W1p.ofTestFunctionₗ volume Ω 2 phi) =
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
        (u₁ : W1p volume B₁ 2)
        (W1p.ofTestFunctionₗ volume B₁ 2 (restrictTestFunctionDisjoint hdisj hcov phi)) := by
  let psi : 𝓓(B₁, ℝ) := restrictTestFunctionDisjoint hdisj hcov phi
  exact (energyFormH1_extendByZero_testFunction_eq_monoCLM hB₁Ω hdisj hcov u₁ phi).trans
    (energyFormH1_extendByZeroL (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      0 0 hB₁Ω u₁ ⟨W1p.ofTestFunctionₗ volume B₁ 2 psi,
        W1p.ofTestFunctionₗ_mem_w1p0Submodule psi⟩)

/-- **Positive nodal-set witness.** On `(0, π)²`, the normalized ground-state eigenfunction
`2 / π * sin(x₀) * sin(x₁)` has a real-analytic representative whose nodal set has Lebesgue measure
zero and empty interior. -/
theorem volume_nodalSet_openBox_zero_pi_finTwo :
    ∃ (u : W1p0 volume (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π)) 2)
      (g : EuclideanSpace ℝ (Fin 2) → ℝ),
      u ≠ 0 ∧ AnalyticOnNhd ℝ g (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π)) ∧
      (W1p.value (u : W1p volume (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π)) 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
          volume.restrict (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π) :
            Set (EuclideanSpace ℝ (Fin 2)))] g ∧
      volume {x ∈ (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π) :
        Set (EuclideanSpace ℝ (Fin 2))) | g x = 0} = 0 ∧
      interior {x ∈ (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π) :
        Set (EuclideanSpace ℝ (Fin 2))) | g x = 0} = ∅ := by
  obtain ⟨u, hu_val, hu_eig⟩ := exists_w1p0_openBoxSineHilbertBasis hab_zero_pi ![0, 0]
  have hu_ne : u ≠ 0 := by
    intro h0
    have hval0 : W1p.value (u : W1p volume (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π)) 2) =
        0 := by
      have hL := congrArg (W1p0.valueL (mu := volume)
        (Omega := openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π)) (p := 2)) h0
      simpa only [W1p0.valueL_apply, map_zero] using hL
    have hnorm := congrArg norm hval0
    rw [hu_val, (openBoxSineHilbertBasis hab_zero_pi).orthonormal.1 ![0, 0], norm_zero] at hnorm
    norm_num at hnorm
  have hu_eq : ∀ v : W1p0 volume (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π)) 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
          (u : W1p volume (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π)) 2)
          (v : W1p volume (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π)) 2) =
        openBoxDirichletEigenvalue (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π) ![0, 0] *
          ⟪W1p.value (u : W1p volume (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π)) 2),
            W1p.value (v : W1p volume (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π)) 2)⟫_ℝ :=
    hu_eig
  obtain ⟨g, hg_an, hug, -⟩ := exists_analyticOnNhd_ae_eq_of_isDirichletEigenfunction hu_eq
  have hconv : Convex ℝ
      (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π) : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx y hy a b ha hb hab
    have hx' := (mem_openBox_iff (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π) x).1 hx
    have hy' := (mem_openBox_iff (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π) y).1 hy
    refine (mem_openBox_iff (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π) (a • x + b • y)).2 fun i ↦ ?_
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simp [hy' i]
    · have hax : a * x.ofLp i < a * π := mul_lt_mul_of_pos_left (hx' i).2 ha'
      have hby : b * y.ofLp i ≤ b * π := mul_le_mul_of_nonneg_left (hy' i).2.le hb
      have hpi : a * π + b * π = π := by linear_combination π * hab
      exact ⟨by nlinarith [(hx' i).1, (hy' i).1], by linarith⟩
  have hconn : IsPreconnected
      (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π) : Set (EuclideanSpace ℝ (Fin 2))) :=
    hconv.isPreconnected
  exact ⟨u, g, hu_ne, hg_an, hug,
    volume_setOf_eq_zero_of_isDirichletEigenfunction hconn hu_ne hu_eq hg_an hug,
    interior_setOf_eq_zero_eq_empty_of_isDirichletEigenfunction hconn hu_ne hu_eq hg_an hug⟩

private lemma extendByZeroL_isDirichletEigenfunction_of_disjoint_union
    {B₁ B₂ Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hB₁Ω : B₁ ≤ Ω)
    (hdisj : Disjoint (B₁ : Set (EuclideanSpace ℝ (Fin 2))) (B₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hcov : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (B₁ : Set _) ∪ (B₂ : Set _))
    {u₁ : W1p0 volume B₁ 2} {kappa : ℝ}
    (hu₁_eig : ∀ v₁ : W1p0 volume B₁ 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
          (u₁ : W1p volume B₁ 2) (v₁ : W1p volume B₁ 2) =
        kappa * ⟪W1p.value (u₁ : W1p volume B₁ 2),
          W1p.value (v₁ : W1p volume B₁ 2)⟫_ℝ)
    (v : W1p0 volume Ω 2) :
    energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
        ((W1p0.extendByZeroL hB₁Ω u₁ : W1p0 volume Ω 2) : W1p volume Ω 2)
        (v : W1p volume Ω 2) =
      kappa * ⟪W1p.value ((W1p0.extendByZeroL hB₁Ω u₁ : W1p0 volume Ω 2) : W1p volume Ω 2),
        W1p.value (v : W1p volume Ω 2)⟫_ℝ := by
  let u : W1p0 volume Ω 2 := W1p0.extendByZeroL hB₁Ω u₁
  have hcoeff := memLp_energyIntegrand_laplacian_zero Ω
  let L₁ : W1p volume Ω 2 →L[ℝ] ℝ := energyFormH1L hcoeff (u : W1p volume Ω 2)
  let L₂ : W1p volume Ω 2 →L[ℝ] ℝ :=
    kappa • ((innerSL ℝ (W1p.value (u : W1p volume Ω 2))).comp
      (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))
  have hclosed : IsClosed {w : W1p volume Ω 2 | L₁ w = L₂ w} :=
    isClosed_eq L₁.continuous L₂.continuous
  have hsub := w1p0Submodule_subset_of_isClosed hclosed (fun phi ↦ ?_)
  · have hv0 := hsub v.2
    simp only [Set.mem_ofPred_eq] at hv0
    change energyFormH1L hcoeff (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
      (kappa • ((innerSL ℝ (W1p.value (u : W1p volume Ω 2))).comp
        (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))) (v : W1p volume Ω 2) at hv0
    rw [energyFormH1L_apply] at hv0
    simpa only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      W1p.valueL_apply, smul_eq_mul] using hv0
  · change energyFormH1L hcoeff (u : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 phi) =
      (kappa • ((innerSL ℝ (W1p.value (u : W1p volume Ω 2))).comp
        (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))))
          (W1p.ofTestFunctionₗ volume Ω 2 phi)
    rw [energyFormH1L_apply]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      W1p.valueL_apply, smul_eq_mul]
    let v₁ : W1p0 volume B₁ 2 :=
      ⟨W1p.ofTestFunctionₗ volume B₁ 2 (restrictTestFunctionDisjoint hdisj hcov phi),
        W1p.ofTestFunctionₗ_mem_w1p0Submodule _⟩
    exact (energyFormH1_extendByZero_testFunction hB₁Ω hdisj hcov u₁ phi).trans
      ((hu₁_eig v₁).trans (congrArg (kappa * ·)
        (inner_extendByZero_testFunction hB₁Ω hdisj hcov u₁ phi).symm))

private lemma analytic_eq_zero_on_disjoint_component
    {B₁ B₂ Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hB₂Ω : B₂ ≤ Ω)
    (hdisj : Disjoint (B₁ : Set (EuclideanSpace ℝ (Fin 2))) (B₂ : Set (EuclideanSpace ℝ (Fin 2))))
    {u : W1p0 volume Ω 2} {f₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hval_ext :
      (W1p.value (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict
        (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      (B₁ : Set (EuclideanSpace ℝ (Fin 2))).indicator f₁)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_an : AnalyticOnNhd ℝ g Ω)
    (hug : (W1p.value (u : W1p volume Ω 2) :
      EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] g) :
    ∀ x ∈ (B₂ : Set (EuclideanSpace ℝ (Fin 2))), g x = 0 := by
  have hval_B₂ : ∀ᵐ x ∂(volume.restrict (B₂ : Set (EuclideanSpace ℝ (Fin 2)))), g x = 0 := by
    have hres := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hB₂Ω) hug
    have hval_ext_B₂ :=
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hB₂Ω) hval_ext
    filter_upwards [hres, hval_ext_B₂,
      ae_restrict_mem B₂.isOpen.measurableSet] with x hx1 hx2 hxB₂
    have hx_not_B₁ : x ∉ (B₁ : Set (EuclideanSpace ℝ (Fin 2))) := Set.disjoint_right.1 hdisj hxB₂
    rw [← hx1, hx2, Set.indicator_of_notMem hx_not_B₁]
  intro x hxB₂
  by_contra hne
  have hopen : IsOpen ((B₂ : Set (EuclideanSpace ℝ (Fin 2))) ∩ {y | g y ≠ 0}) := by
    have hne_open : IsOpen ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ {y | g y ≠ 0}) :=
      hg_an.continuousOn.isOpen_inter_preimage Ω.isOpen isOpen_compl_singleton
    have heq_set : (B₂ : Set (EuclideanSpace ℝ (Fin 2))) ∩ {y | g y ≠ 0} =
        (B₂ : Set _) ∩ ((Ω : Set _) ∩ {y | g y ≠ 0}) := by
      ext y; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hB₂Ω h1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [heq_set]
    exact B₂.isOpen.inter hne_open
  have hpos : 0 < (volume.restrict (B₂ : Set (EuclideanSpace ℝ (Fin 2))))
      ((B₂ : Set (EuclideanSpace ℝ (Fin 2))) ∩ {y | g y ≠ 0}) := by
    rw [Measure.restrict_apply hopen.measurableSet]
    have hset : ((B₂ : Set (EuclideanSpace ℝ (Fin 2))) ∩ {y | g y ≠ 0}) ∩
        (B₂ : Set (EuclideanSpace ℝ (Fin 2))) =
        (B₂ : Set (EuclideanSpace ℝ (Fin 2))) ∩ {y | g y ≠ 0} := by
      ext y; simp only [Set.mem_inter_iff]; tauto
    rw [hset]
    exact hopen.measure_pos volume ⟨x, hxB₂, hne⟩
  have hzero : (volume.restrict (B₂ : Set (EuclideanSpace ℝ (Fin 2))))
      ((B₂ : Set (EuclideanSpace ℝ (Fin 2))) ∩ {y | g y ≠ 0}) = 0 :=
    measure_mono_null Set.inter_subset_right (ae_iff.1 hval_B₂)
  exact hpos.ne' hzero

private lemma zeroSet_measure_pos_and_interior_nonempty_of_eqOn
    {B₂ Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hB₂Ω : B₂ ≤ Ω)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_zero_B₂ : ∀ x ∈ (B₂ : Set (EuclideanSpace ℝ (Fin 2))), g x = 0)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ (B₂ : Set (EuclideanSpace ℝ (Fin 2)))) :
    0 < volume {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) | g x = 0} ∧
      (interior {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) | g x = 0}).Nonempty := by
  have hB₂_sub : (B₂ : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) | g x = 0} :=
    fun x hx ↦ ⟨hB₂Ω hx, hg_zero_B₂ x hx⟩
  exact ⟨(B₂.isOpen.measure_pos volume ⟨x₀, hx₀⟩).trans_le (measure_mono hB₂_sub),
    ⟨x₀, interior_mono hB₂_sub (B₂.isOpen.interior_eq.symm ▸ hx₀)⟩⟩

private lemma extendByZeroL_ne_zero {B₁ Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hB₁Ω : B₁ ≤ Ω) {u₁ : W1p0 volume B₁ 2} (hu₁ : u₁ ≠ 0) :
    W1p0.extendByZeroL hB₁Ω u₁ ≠ 0 := by
  intro h0
  apply hu₁
  have hval0 : W1p.value (W1p0.extendByZeroL hB₁Ω u₁ : W1p volume Ω 2) = 0 := by
    have hL := congrArg (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) h0
    simpa only [W1p0.valueL_apply, map_zero] using hL
  have hnorm := congrArg norm hval0
  rw [W1p0.norm_value_extendByZeroL, norm_zero, norm_eq_zero] at hnorm
  apply Subtype.ext
  ext1
  rw [Submodule.coe_zero, ← W1p.valueL_apply (mu := volume) (Omega := B₁) (p := 2) 0, map_zero]
  exact hnorm

private def IsWeakDirichletEigenfunction {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (kappa : ℝ) (u : W1p0 volume Ω 2) : Prop :=
  ∀ v : W1p0 volume Ω 2,
    energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
        (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
      kappa * ⟪W1p.value (u : W1p volume Ω 2),
        W1p.value (v : W1p volume Ω 2)⟫_ℝ

private def IsAeEqValue {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (u : W1p0 volume Ω 2)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (W1p.value (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] g

private lemma extendByZeroL_ae_eq_indicator
    {B₁ Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hB₁Ω : B₁ ≤ Ω)
    (u₁ : W1p0 volume B₁ 2) :
    (W1p.value ((W1p0.extendByZeroL hB₁Ω u₁ : W1p0 volume Ω 2) : W1p volume Ω 2) :
      EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      (B₁ : Set (EuclideanSpace ℝ (Fin 2))).indicator
        (W1p.value (u₁ : W1p volume B₁ 2) : EuclideanSpace ℝ (Fin 2) → ℝ) := by
  rw [W1p0.value_extendByZeroL]
  exact coeFn_extendByZeroLpₗᵢ ℝ B₁.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.2 hB₁Ω) _

private lemma exists_disconnected_witness_of_sup
    {B₁ B₂ Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hB₁Ω : B₁ ≤ Ω) (hB₂Ω : B₂ ≤ Ω)
    (hdisj : Disjoint (B₁ : Set (EuclideanSpace ℝ (Fin 2))) (B₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hcov : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (B₁ : Set _) ∪ (B₂ : Set _))
    {u₁ : W1p0 volume B₁ 2} {kappa : ℝ}
    (hu₁_eig : IsWeakDirichletEigenfunction B₁ kappa u₁)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ (B₂ : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ g : EuclideanSpace ℝ (Fin 2) → ℝ,
      AnalyticOnNhd ℝ g Ω ∧
      IsAeEqValue Ω (W1p0.extendByZeroL hB₁Ω u₁) g ∧
      0 < volume {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) | g x = 0} ∧
      (interior {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) | g x = 0}).Nonempty := by
  have hu_eig_all : IsWeakDirichletEigenfunction Ω kappa (W1p0.extendByZeroL hB₁Ω u₁) :=
    fun v ↦ extendByZeroL_isDirichletEigenfunction_of_disjoint_union hB₁Ω hdisj hcov hu₁_eig v
  obtain ⟨g, hg_an, hug, -⟩ :=
    exists_analyticOnNhd_ae_eq_of_isDirichletEigenfunction
      (u := W1p0.extendByZeroL hB₁Ω u₁) hu_eig_all
  have hg_zero_B₂ := analytic_eq_zero_on_disjoint_component hB₂Ω hdisj
    (extendByZeroL_ae_eq_indicator hB₁Ω u₁) hg_an hug
  obtain ⟨hpos_vol, hint_ne⟩ :=
    zeroSet_measure_pos_and_interior_nonempty_of_eqOn hB₂Ω hg_zero_B₂ hx₀
  exact ⟨g, hg_an, hug, hpos_vol, hint_ne⟩

private lemma exists_witness_from_g
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (u : W1p0 volume Ω 2) (kappa : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (h1 : u ≠ 0) (h2 : IsWeakDirichletEigenfunction Ω kappa u)
    (h3 : AnalyticOnNhd ℝ g Ω) (h4 : IsAeEqValue Ω u g)
    (h5 : 0 < volume {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) | g x = 0})
    (h6 : (interior {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) | g x = 0}).Nonempty) :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (u : W1p0 volume Ω 2) (kappa : ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → ℝ),
      u ≠ 0 ∧
      (∀ v : W1p0 volume Ω 2,
        energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
            (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
          kappa * ⟪W1p.value (u : W1p volume Ω 2),
            W1p.value (v : W1p volume Ω 2)⟫_ℝ) ∧
      AnalyticOnNhd ℝ g Ω ∧
      (W1p.value (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] g ∧
      0 < volume {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) | g x = 0} ∧
      (interior {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) | g x = 0}).Nonempty :=
  ⟨Ω, u, kappa, g, h1, h2, h3, h4, h5, h6⟩

private lemma exists_groundState_openBox_zero_pi :
    ∃ (u₁ : W1p0 volume (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π)) 2),
      u₁ ≠ 0 ∧
      IsWeakDirichletEigenfunction (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π))
        (openBoxDirichletEigenvalue (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π) ![0, 0]) u₁ := by
  obtain ⟨u₁, hu₁_val, hu₁_eig⟩ := exists_w1p0_openBoxSineHilbertBasis hab_zero_pi ![0, 0]
  have hu₁_ne : u₁ ≠ 0 := by
    intro h0
    have hval0 : W1p.value (u₁ : W1p volume
        (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π)) 2) = 0 := by
      have hL := congrArg (W1p0.valueL (mu := volume)
        (Omega := openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π)) (p := 2)) h0
      simpa only [W1p0.valueL_apply, map_zero] using hL
    have hnorm := congrArg norm hval0
    rw [hu₁_val, (openBoxSineHilbertBasis hab_zero_pi).orthonormal.1 ![0, 0], norm_zero] at hnorm
    norm_num at hnorm
  exact ⟨u₁, hu₁_ne, hu₁_eig⟩

private lemma exists_disconnected_witness_from_u₁
    (u₁ : W1p0 volume (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π)) 2)
    (hu₁_ne : u₁ ≠ 0)
    (hu₁_eig : IsWeakDirichletEigenfunction (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π))
      (openBoxDirichletEigenvalue (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π) ![0, 0]) u₁) :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (u : W1p0 volume Ω 2) (kappa : ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → ℝ),
      u ≠ 0 ∧
      (∀ v : W1p0 volume Ω 2,
        energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
            (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
          kappa * ⟪W1p.value (u : W1p volume Ω 2),
            W1p.value (v : W1p volume Ω 2)⟫_ℝ) ∧
      AnalyticOnNhd ℝ g Ω ∧
      (W1p.value (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] g ∧
      0 < volume {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) | g x = 0} ∧
      (interior {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) | g x = 0}).Nonempty := by
  have hx₀ : WithLp.toLp 2 ![5, 1] ∈
      (openBox (ι := Fin 2) ![4, 0] ![4 + π, π] : Set (EuclideanSpace ℝ (Fin 2))) :=
    (mem_openBox_iff (ι := Fin 2) ![4, 0] ![4 + π, π] (WithLp.toLp 2 ![5, 1])).2 fun i ↦ by
      fin_cases i <;> simp <;> try constructor
      all_goals linarith [Real.pi_gt_three]
  obtain ⟨g, hg_an, hug, hpos_vol, hint_ne⟩ := exists_disconnected_witness_of_sup
    le_sup_left le_sup_right disjoint_openBox_zero_pi_shifted (fun _ hx ↦ hx) hu₁_eig hx₀
  exact exists_witness_from_g _ _ _ g (extendByZeroL_ne_zero le_sup_left hu₁_ne)
    (extendByZeroL_isDirichletEigenfunction_of_disjoint_union le_sup_left
      disjoint_openBox_zero_pi_shifted (fun _ hx ↦ hx) hu₁_eig)
    hg_an hug hpos_vol hint_ne

/-- **Disconnected sharpness counterexample.** Connectedness of `Ω` is essential: on the disjoint
union `Ω = (0, π)² ⊔ ((4, 4 + π) × (0, π))`, extending the ground-state eigenfunction of `(0, π)²`
by zero yields a nonzero weak Dirichlet eigenfunction of `-Δ` whose real-analytic representative
vanishes identically on the open subset `(4, 4 + π) × (0, π)`, giving a nodal set with nonempty
interior and strictly positive Lebesgue measure. -/
theorem exists_disconnected_dirichletEigenfunction_vanishing_on_ball :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (u : W1p0 volume Ω 2) (kappa : ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → ℝ),
      u ≠ 0 ∧
      (∀ v : W1p0 volume Ω 2,
        energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
            (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
          kappa * ⟪W1p.value (u : W1p volume Ω 2),
            W1p.value (v : W1p volume Ω 2)⟫_ℝ) ∧
      AnalyticOnNhd ℝ g Ω ∧
      (W1p.value (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] g ∧
      0 < volume {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) | g x = 0} ∧
      (interior {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) | g x = 0}).Nonempty := by
  obtain ⟨u₁, hu₁_ne, hu₁_eig⟩ := exists_groundState_openBox_zero_pi
  exact exists_disconnected_witness_from_u₁ u₁ hu₁_ne hu₁_eig

end Witnesses

end TauCeti.PDE

end
