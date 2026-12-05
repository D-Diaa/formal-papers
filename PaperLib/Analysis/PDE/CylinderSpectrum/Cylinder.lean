/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CylinderSpectrum.UnitDisk
public import PaperLib.Analysis.PDE.CylinderSpectrum.DiskCompleteness

import PaperLib.Analysis.PDE.DirichletSpectrum
import PaperLib.Analysis.PDE.PolarHarmonic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Cylindrical Bessel–Sine Modes and Complete Dirichlet Laplacian Spectrum on Cylinders

Constructs the open right circular cylinder $\Omega(R_1, L) \subset \mathbb{R}^3$ and its
cylindrical Bessel–sine modes $\Psi_{R_1, L; n, k, s}^{\cos}$ and
$\Psi_{R_1, L; n, k, s}^{\sin}$, establishes their smoothness, exact Laplacian eigenvalues,
Dirichlet boundary vanishing, interior non-vanishing, and $L^2$-orthogonality, and derives the
complete characterization of the Dirichlet Laplacian spectrum
$\{(\pi n / L)^2 + (j_{k, m} / R_1)^2 \mid n \ge 1,\, m \ge 1,\, k \in \mathbb{N}\}$,
principal eigenvalue $(\pi / L)^2 + (j_{0, 1} / R_1)^2$, and multiplicity bound on
$\Omega(R_1, L)$.

## Main declarations

* `CylinderSpectrum.openCylinder`, `CylinderSpectrum.openCylinder_def`,
  `CylinderSpectrum.mem_openCylinder`, `CylinderSpectrum.coe_openCylinder`,
  `CylinderSpectrum.isBounded_openCylinder`, `CylinderSpectrum.openCylinder_nonempty`,
  `CylinderSpectrum.mem_frontier_openCylinder`.
* `CylinderSpectrum.cylinderBesselCosMode`, `CylinderSpectrum.cylinderBesselCosMode_def`,
  `CylinderSpectrum.cylinderBesselSinMode`, `CylinderSpectrum.cylinderBesselSinMode_def`,
  `CylinderSpectrum.contDiff_cylinderBesselCosMode`,
  `CylinderSpectrum.contDiff_cylinderBesselSinMode`,
  `CylinderSpectrum.laplacian_cylinderBesselCosMode`,
  `CylinderSpectrum.laplacian_cylinderBesselSinMode`,
  `CylinderSpectrum.cylinderBesselCosMode_frontier_eq_zero`,
  `CylinderSpectrum.cylinderBesselSinMode_frontier_eq_zero`,
  `CylinderSpectrum.exists_mem_openCylinder_cylinderBesselCosMode_ne_zero`,
  `CylinderSpectrum.exists_mem_openCylinder_cylinderBesselSinMode_ne_zero`,
  `CylinderSpectrum.setIntegral_cylinderBesselCosMode_mul_sinMode`.
* `CylinderSpectrum.IsWeakDirichletEigenfunction`,
  `CylinderSpectrum.isWeakDirichletEigenfunction_iff`,
  `CylinderSpectrum.isDirichletEigenvalue_laplacian_openCylinder`,
  `CylinderSpectrum.isDirichletEigenvalue_laplacian_openCylinder_iff`,
  `CylinderSpectrum.isLeast_isDirichletEigenvalue_laplacian_openCylinder`,
  `CylinderSpectrum.firstDirichletEigenvalue_laplacian_openCylinder`,
  `CylinderSpectrum.exists_two_orthogonal_dirichletEigenfunctions_openCylinder`.
-/

@[expose] public section

noncomputable section

namespace CylinderSpectrum

open Bornology Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric Set
  TauCeti.PDE TopologicalSpace
open TauCeti (W1p W1p0 ae_eq_zero_of_forall_integral_mul_sin_eq_zero)
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Real Topology

/-! ### 1. Open Right Circular Cylinders and Cylindrical Bessel–Sine Modes -/

section CylinderDefinitions

private def planarProj (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x 0, x 1]

private def planarProjCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.comp
    (LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ ![x 0, x 1]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp })

private lemma planarProjCLM_apply (x : EuclideanSpace ℝ (Fin 3)) :
    planarProjCLM x = planarProj x := by
  ext i; fin_cases i <;> rfl

/-- The open right circular cylinder
$\Omega(R_1, L) = \{x \in \mathbb{R}^3 \mid \sqrt{x_0^2 + x_1^2} < R_1,\; -L/2 < x_2 < L/2\}$. -/
def openCylinder (R₁ L : ℝ) : Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨{x | Real.sqrt (x 0 ^ 2 + x 1 ^ 2) < R₁ ∧ x 2 ∈ Ioo (-L / 2) (L / 2)}, by
    have hrad : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
      have _hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 := PiLp.continuous_apply 2 _ 0
      have _hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 := PiLp.continuous_apply 2 _ 1
      fun_prop
    exact (isOpen_lt hrad continuous_const).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)⟩

/-- Definitional unfolding of `CylinderSpectrum.openCylinder`. -/
lemma openCylinder_def (R₁ L : ℝ) :
    openCylinder R₁ L =
      ⟨{x | Real.sqrt (x 0 ^ 2 + x 1 ^ 2) < R₁ ∧ x 2 ∈ Ioo (-L / 2) (L / 2)}, by
        have hrad : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦
            Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
          have _hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 :=
            PiLp.continuous_apply 2 _ 0
          have _hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 :=
            PiLp.continuous_apply 2 _ 1
          fun_prop
        exact (isOpen_lt hrad continuous_const).inter
          (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)⟩ := rfl

/-- Membership characterization for `CylinderSpectrum.openCylinder`. -/
@[grind =]
theorem mem_openCylinder {R₁ L : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))) ↔
      Real.sqrt (x 0 ^ 2 + x 1 ^ 2) < R₁ ∧ x 2 ∈ Ioo (-L / 2) (L / 2) := Iff.rfl

/-- Set coercion of `CylinderSpectrum.openCylinder`. -/
@[simp]
theorem coe_openCylinder (R₁ L : ℝ) :
    (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))) =
      {x | Real.sqrt (x 0 ^ 2 + x 1 ^ 2) < R₁ ∧ x 2 ∈ Ioo (-L / 2) (L / 2)} := rfl

/-- Every open right circular cylinder is bounded in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isBounded_openCylinder (R₁ L : ℝ) :
    IsBounded (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine isBounded_iff_forall_norm_le.mpr
    ⟨Real.sqrt (max R₁ 0 ^ 2 + max (L / 2) 0 ^ 2), fun x hx ↦ ?_⟩
  rw [mem_openCylinder] at hx
  have hr : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≤ max R₁ 0 := hx.1.le.trans (le_max_left _ _)
  have hz : |x 2| ≤ max (L / 2) 0 := by
    rw [abs_le]
    exact ⟨by linarith [hx.2.1, le_max_left (L / 2) 0], hx.2.2.le.trans (le_max_left _ _)⟩
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine Real.sqrt_le_sqrt ?_
  have h01 : x 0 ^ 2 + x 1 ^ 2 ≤ max R₁ 0 ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have h2 : x 2 ^ 2 ≤ max (L / 2) 0 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  simp only [Real.norm_eq_abs, sq_abs]
  linarith

/-- Whenever `0 < R₁` and `0 < L`, `openCylinder R₁ L` is nonempty (containing `0`). -/
theorem openCylinder_nonempty {R₁ L : ℝ} (hR₁ : 0 < R₁) (hL : 0 < L) :
    (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))).Nonempty := by
  refine ⟨0, ?_⟩
  rw [mem_openCylinder]
  simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_zero, mem_Ioo]
  exact ⟨hR₁, by linarith, by linarith⟩

/-- Every boundary point of `openCylinder R₁ L` (`0 < R₁`, `0 < L`) lies on the lateral cylinder
$\sqrt{x_0^2 + x_1^2} = R_1$ or on the endcaps $|x_2| = L / 2$. -/
theorem mem_frontier_openCylinder {R₁ L : ℝ} (_hR₁ : 0 < R₁) (_hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ frontier (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3)))) :
    Real.sqrt (x 0 ^ 2 + x 1 ^ 2) = R₁ ∨ |x 2| = L / 2 := by
  have hrad : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (y 0 ^ 2 + y 1 ^ 2) := by
    have _hc0 : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 := PiLp.continuous_apply 2 _ 0
    have _hc1 : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1 := PiLp.continuous_apply 2 _ 1
    fun_prop
  have hsub_closed : closure (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      {y | Real.sqrt (y 0 ^ 2 + y 1 ^ 2) ≤ R₁ ∧ y 2 ∈ Icc (-L / 2) (L / 2)} :=
    closure_minimal (fun y hy ↦ by
      rw [mem_openCylinder] at hy
      exact ⟨hy.1.le, Ioo_subset_Icc_self hy.2⟩)
      ((isClosed_le hrad continuous_const).inter
        (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
  have hcl := hsub_closed hx.1
  have hnot_open : ¬(Real.sqrt (x 0 ^ 2 + x 1 ^ 2) < R₁ ∧ x 2 ∈ Ioo (-L / 2) (L / 2)) := by
    have hmem : x ∉ (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [← (openCylinder R₁ L).isOpen.interior_eq]
      exact hx.2
    rwa [mem_openCylinder] at hmem
  rcases eq_or_lt_of_le hcl.1 with hr_eq | hr_lt
  · exact Or.inl hr_eq
  · right
    rw [abs_eq (by positivity)]
    have hz_not : x 2 ∉ Ioo (-L / 2) (L / 2) := fun hz ↦ hnot_open ⟨hr_lt, hz⟩
    rcases eq_or_lt_of_le hcl.2.1 with hlo | hlo
    · exact Or.inr (by linarith)
    · rcases eq_or_lt_of_le hcl.2.2 with hhi | hhi
      · exact Or.inl hhi
      · exact absurd ⟨hlo, hhi⟩ hz_not

/-- Cosine cylindrical Bessel–sine mode
$\Psi_{R_1, L; n, k, s}^{\cos}(x_0, x_1, x_2) =
u_{k, s}^{\cos}(x_0/R_1, x_1/R_1)\sin(n\pi(x_2 + L/2)/L)$. -/
def cylinderBesselCosMode (R₁ L s : ℝ) (n k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.unitDiskBesselCosMode k s !₂[x 0 / R₁, x 1 / R₁] *
    Real.sin ((n : ℝ) * π * (x 2 + L / 2) / L)

/-- Definitional unfolding of `CylinderSpectrum.cylinderBesselCosMode`. -/
lemma cylinderBesselCosMode_def (R₁ L s : ℝ) (n k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    cylinderBesselCosMode R₁ L s n k x =
      Real.unitDiskBesselCosMode k s !₂[x 0 / R₁, x 1 / R₁] *
        Real.sin ((n : ℝ) * π * (x 2 + L / 2) / L) := rfl

/-- Sine cylindrical Bessel–sine mode
$\Psi_{R_1, L; n, k, s}^{\sin}(x_0, x_1, x_2) =
u_{k, s}^{\sin}(x_0/R_1, x_1/R_1)\sin(n\pi(x_2 + L/2)/L)$. -/
def cylinderBesselSinMode (R₁ L s : ℝ) (n k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.unitDiskBesselSinMode k s !₂[x 0 / R₁, x 1 / R₁] *
    Real.sin ((n : ℝ) * π * (x 2 + L / 2) / L)

/-- Definitional unfolding of `CylinderSpectrum.cylinderBesselSinMode`. -/
lemma cylinderBesselSinMode_def (R₁ L s : ℝ) (n k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    cylinderBesselSinMode R₁ L s n k x =
      Real.unitDiskBesselSinMode k s !₂[x 0 / R₁, x 1 / R₁] *
        Real.sin ((n : ℝ) * π * (x 2 + L / 2) / L) := rfl

end CylinderDefinitions

/-! ### 2. Differential Calculus, Boundary Conditions, and Orthogonality of Cylinder Modes -/

section CylinderModesCalculus

private lemma scaledPlanarMap_eq (R₁ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    !₂[x 0 / R₁, x 1 / R₁] = R₁⁻¹ • planarProjCLM x := by
  ext i; fin_cases i <;> simp [planarProjCLM_apply, planarProj, div_eq_inv_mul]

private lemma contDiff_scaledPlanarMap (R₁ : ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ !₂[x 0 / R₁, x 1 / R₁]) := by
  rw [show (fun x : EuclideanSpace ℝ (Fin 3) ↦ !₂[x 0 / R₁, x 1 / R₁]) =
      fun x ↦ R₁⁻¹ • planarProjCLM x from funext (scaledPlanarMap_eq R₁)]
  exact (contDiff_const (c := R₁⁻¹)).smul planarProjCLM.contDiff

private lemma contDiff_axialSine (L : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦
      Real.sin ((n : ℝ) * π * (x 2 + L / 2) / L)) :=
  Real.contDiff_sin.comp
    (((contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.add
      contDiff_const)).div_const L))

/-- Global `C^∞` smoothness of `CylinderSpectrum.cylinderBesselCosMode`. -/
theorem contDiff_cylinderBesselCosMode (R₁ L s : ℝ) (n k : ℕ) :
    ContDiff ℝ ∞ (cylinderBesselCosMode R₁ L s n k) :=
  ((Real.contDiff_unitDiskBesselCosMode k s).comp (contDiff_scaledPlanarMap R₁)).mul
    (contDiff_axialSine L n)

/-- Global `C^∞` smoothness of `CylinderSpectrum.cylinderBesselSinMode`. -/
theorem contDiff_cylinderBesselSinMode (R₁ L s : ℝ) (n k : ℕ) :
    ContDiff ℝ ∞ (cylinderBesselSinMode R₁ L s n k) :=
  ((Real.contDiff_unitDiskBesselSinMode k s).comp (contDiff_scaledPlanarMap R₁)).mul
    (contDiff_axialSine L n)

private lemma laplacian_product_planar_axial
    {U : EuclideanSpace ℝ (Fin 2) → ℝ} (hU : ContDiff ℝ ∞ U)
    {Z : ℝ → ℝ} (hZ : ContDiff ℝ ∞ Z) {R₁ : ℝ}
    (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ U !₂[y 0 / R₁, y 1 / R₁] * Z (y 2)) x =
      R₁⁻¹ ^ 2 * Δ U !₂[x 0 / R₁, x 1 / R₁] * Z (x 2) +
        U !₂[x 0 / R₁, x 1 / R₁] * deriv (deriv Z) (x 2) := by
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ U !₂[y 0 / R₁, y 1 / R₁]
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ Z (y 2)
  have hf_cd : ContDiff ℝ ∞ f := hU.comp (contDiff_scaledPlanarMap R₁)
  have hg_cd : ContDiff ℝ ∞ g := hZ.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hmul := ((hf_cd.of_le (by norm_num)).contDiffAt (x := x)).laplacian_fun_mul
    ((hg_cd.of_le (by norm_num)).contDiffAt (x := x))
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) := R₁⁻¹ • planarProjCLM
  let P2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hf_L : f = U ∘ L := by ext y; simp [f, L, scaledPlanarMap_eq]
  have hg_P2 : g = Z ∘ P2 := rfl
  have hcomp_d2 {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : E' → ℝ} (hH : ContDiff ℝ ∞ H)
      (A : E →L[ℝ] E') (y v w : E) :
      fderiv ℝ (fderiv ℝ (H ∘ A)) y v w = fderiv ℝ (fderiv ℝ H) (A y) (A v) (A w) := by
    have h1 : fderiv ℝ (H ∘ A) =
        ((ContinuousLinearMap.compL ℝ E E' ℝ).flip A) ∘ (fderiv ℝ H) ∘ A := funext fun z ↦ by
      ext u
      simp [((hH.differentiable (by simp) (A z)).hasFDerivAt.comp z A.hasFDerivAt).fderiv]
    have hdH1 : DifferentiableAt ℝ (fderiv ℝ H) (A y) :=
      (hH.fderiv_right (by norm_num : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).differentiable
        one_ne_zero (A y)
    have h2 := ((((ContinuousLinearMap.compL ℝ E E' ℝ).flip A).hasFDerivAt).comp y
      (hdH1.hasFDerivAt.comp y A.hasFDerivAt)).fderiv
    rw [h1, h2]
    simp
  have horth : ⟪gradient f x, gradient g x⟫_ℝ = 0 := by
    rw [inner_gradient_left, hf_L]
    have hfd_f := ((hU.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
    rw [hfd_f, ContinuousLinearMap.comp_apply]
    have hcoord (i : Fin 3) (hi : i ≠ 2) : (gradient g x) i = 0 := by
      have hin : ⟪gradient g x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = (gradient g x) i := by
        rw [EuclideanSpace.inner_single_right]; simp
      rw [← hin, inner_gradient_left, hg_P2]
      have hfd_g := ((hZ.differentiable (by simp) (P2 x)).hasFDerivAt.comp x
        P2.hasFDerivAt).fderiv
      rw [hfd_g]
      have hP0 : P2 (EuclideanSpace.single i (1 : ℝ)) = 0 := by
        fin_cases i <;> simp_all [P2]
      simp [hP0]
    have hLgrad : L (gradient g x) = 0 := by
      ext j
      fin_cases j
      · simp [L, planarProjCLM_apply, planarProj, hcoord 0 (by decide)]
      · simp [L, planarProjCLM_apply, planarProj, hcoord 1 (by decide)]
    rw [hLgrad, map_zero]
  let b3 : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    EuclideanSpace.basisFun (Fin 3) ℝ
  let b2 : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  have hb3 (i : Fin 3) : b3 i = EuclideanSpace.single i 1 := by simp [b3]
  have hb2 (j : Fin 2) : b2 j = EuclideanSpace.single j 1 := by simp [b2]
  have hΔf : Δ f x = R₁⁻¹ ^ 2 * Δ U !₂[x 0 / R₁, x 1 / R₁] := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b3,
      laplacian_eq_iteratedFDeriv_orthonormalBasis U b2]
    simp only [iteratedFDeriv_two_apply, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, hb3, hb2, hf_L]
    rw [hcomp_d2 hU L, hcomp_d2 hU L, hcomp_d2 hU L]
    have hL0 : L (EuclideanSpace.single (0 : Fin 3) 1) =
        R₁⁻¹ • EuclideanSpace.single (0 : Fin 2) 1 := by
      ext j; fin_cases j <;> simp [L, planarProjCLM_apply, planarProj]
    have hL1 : L (EuclideanSpace.single (1 : Fin 3) 1) =
        R₁⁻¹ • EuclideanSpace.single (1 : Fin 2) 1 := by
      ext j; fin_cases j <;> simp [L, planarProjCLM_apply, planarProj]
    have hL2 : L (EuclideanSpace.single (2 : Fin 3) 1) = 0 := by
      ext j; fin_cases j <;> simp [L, planarProjCLM_apply, planarProj]
    have hLx : L x = !₂[x 0 / R₁, x 1 / R₁] := (scaledPlanarMap_eq R₁ x).symm
    rw [hL0, hL1, hL2, hLx]
    simp only [map_smul, smul_apply, map_zero, smul_eq_mul, add_zero]
    ring
  have hΔg : Δ g x = deriv (deriv Z) (x 2) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g b3]
    simp only [iteratedFDeriv_two_apply, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, hb3, hg_P2]
    rw [hcomp_d2 hZ P2, hcomp_d2 hZ P2, hcomp_d2 hZ P2]
    have hP0 : P2 (EuclideanSpace.single (0 : Fin 3) 1) = 0 := by simp [P2]
    have hP1 : P2 (EuclideanSpace.single (1 : Fin 3) 1) = 0 := by simp [P2]
    have hP2 : P2 (EuclideanSpace.single (2 : Fin 3) 1) = 1 := by simp [P2]
    rw [hP0, hP1, hP2]
    simp only [map_zero, zero_add]
    have hd2 : deriv (deriv Z) (x 2) = fderiv ℝ (fun t ↦ fderiv ℝ Z t 1) (x 2) 1 := rfl
    have hfd_eval : fderiv ℝ (fun t ↦ fderiv ℝ Z t 1) (x 2) 1 = fderiv ℝ (fderiv ℝ Z) (x 2) 1 1 :=
      by
      have hd_Z1 : DifferentiableAt ℝ (fderiv ℝ Z) (x 2) :=
        ((hZ.fderiv_right (by norm_num : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).differentiable
          one_ne_zero (x 2))
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp (x 2)
        hd_Z1.hasFDerivAt).fderiv ▸ rfl
    rw [hd2, hfd_eval]
    rfl
  rw [hmul, horth, hΔf, hΔg]
  dsimp only [f, g]
  ring

private lemma second_deriv_axialSine {L : ℝ} (n : ℕ) (t : ℝ) :
    deriv (deriv (fun z : ℝ ↦ Real.sin ((n : ℝ) * π * (z + L / 2) / L))) t =
      -(((n : ℝ) * π / L) ^ 2) * Real.sin ((n : ℝ) * π * (t + L / 2) / L) := by
  let c : ℝ := (n : ℝ) * π / L
  have hfn : (fun z : ℝ ↦ Real.sin ((n : ℝ) * π * (z + L / 2) / L)) =
      fun z ↦ Real.sin (c * (z + L / 2)) := by
    ext z; congr 1; dsimp only [c]; simp only [div_eq_mul_inv]; ring
  rw [hfn]
  have hd1 : deriv (fun z ↦ Real.sin (c * (z + L / 2))) =
      fun z ↦ c * Real.cos (c * (z + L / 2)) := funext fun z ↦ by
    have h := (Real.hasDerivAt_sin (c * (z + L / 2))).comp z
      (((hasDerivAt_id' z).add_const (L / 2)).const_mul c)
    exact (h.congr_deriv (by ring)).deriv
  rw [hd1]
  have harg : c * (t + L / 2) = (n : ℝ) * π * (t + L / 2) / L := by
    dsimp only [c]; simp only [div_eq_mul_inv]; ring
  have h2 := ((Real.hasDerivAt_cos (c * (t + L / 2))).comp t
    (((hasDerivAt_id' t).add_const (L / 2)).const_mul c)).const_mul c
  refine (h2.congr_deriv ?_).deriv
  rw [harg]
  dsimp only [c]
  simp only [div_eq_mul_inv]
  ring

/-- Exact Laplacian eigenvalue equation for `CylinderSpectrum.cylinderBesselCosMode`
everywhere on `ℝ³`. -/
theorem laplacian_cylinderBesselCosMode {R₁ L : ℝ} (hR₁ : R₁ ≠ 0) (hL : L ≠ 0)
    (s : ℝ) (n k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (cylinderBesselCosMode R₁ L s n k) x =
      -(((n : ℝ) * π / L) ^ 2 + (s / R₁) ^ 2) * cylinderBesselCosMode R₁ L s n k x := by
  have hZ : ContDiff ℝ ∞ (fun z : ℝ ↦ Real.sin ((n : ℝ) * π * (z + L / 2) / L)) :=
    Real.contDiff_sin.comp ((contDiff_const.mul (contDiff_id.add contDiff_const)).div_const L)
  rw [show cylinderBesselCosMode R₁ L s n k = fun y ↦
      Real.unitDiskBesselCosMode k s !₂[y 0 / R₁, y 1 / R₁] *
        Real.sin ((n : ℝ) * π * (y 2 + L / 2) / L) from
      funext (cylinderBesselCosMode_def R₁ L s n k),
    laplacian_product_planar_axial (R₁ := R₁) (Real.contDiff_unitDiskBesselCosMode k s) hZ x,
    Real.laplacian_unitDiskBesselCosMode, second_deriv_axialSine n (x 2)]
  field_simp [hR₁, hL]
  ring

/-- Exact Laplacian eigenvalue equation for `CylinderSpectrum.cylinderBesselSinMode`
everywhere on `ℝ³`. -/
theorem laplacian_cylinderBesselSinMode {R₁ L : ℝ} (hR₁ : R₁ ≠ 0) (hL : L ≠ 0)
    (s : ℝ) (n k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (cylinderBesselSinMode R₁ L s n k) x =
      -(((n : ℝ) * π / L) ^ 2 + (s / R₁) ^ 2) * cylinderBesselSinMode R₁ L s n k x := by
  have hZ : ContDiff ℝ ∞ (fun z : ℝ ↦ Real.sin ((n : ℝ) * π * (z + L / 2) / L)) :=
    Real.contDiff_sin.comp ((contDiff_const.mul (contDiff_id.add contDiff_const)).div_const L)
  rw [show cylinderBesselSinMode R₁ L s n k = fun y ↦
      Real.unitDiskBesselSinMode k s !₂[y 0 / R₁, y 1 / R₁] *
        Real.sin ((n : ℝ) * π * (y 2 + L / 2) / L) from
      funext (cylinderBesselSinMode_def R₁ L s n k),
    laplacian_product_planar_axial (R₁ := R₁) (Real.contDiff_unitDiskBesselSinMode k s) hZ x,
    Real.laplacian_unitDiskBesselSinMode, second_deriv_axialSine n (x 2)]
  field_simp [hR₁, hL]
  ring

private lemma axialSine_eq_zero_of_abs_eq {L : ℝ} (hL : 0 < L) (n : ℕ) {z : ℝ}
    (hz : |z| = L / 2) : Real.sin ((n : ℝ) * π * (z + L / 2) / L) = 0 := by
  rcases abs_eq (by positivity : 0 ≤ L / 2) |>.mp hz with hpos | hneg
  · rw [hpos, show L / 2 + L / 2 = L by ring, mul_div_cancel_right₀ _ hL.ne',
      Real.sin_nat_mul_pi]
  · rw [hneg, show -(L / 2) + L / 2 = 0 by ring, mul_zero, zero_div, Real.sin_zero]

/-- Dirichlet boundary vanishing of `cylinderBesselCosMode` on `frontier (openCylinder R₁ L)`. -/
theorem cylinderBesselCosMode_frontier_eq_zero {R₁ L s : ℝ} (hR₁ : 0 < R₁) (hL : 0 < L)
    {n k : ℕ} (hs : Real.besselJ (k : ℝ) s = 0) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ frontier (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3)))) :
    cylinderBesselCosMode R₁ L s n k x = 0 := by
  rcases mem_frontier_openCylinder hR₁ hL hx with hr | hz
  · have hnorm : ‖!₂[x 0 / R₁, x 1 / R₁]‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have hsq : x 0 ^ 2 + x 1 ^ 2 = R₁ ^ 2 := by
        have h := congrArg (· ^ 2) hr
        rwa [Real.sq_sqrt (by positivity)] at h
      rw [show (x 0 / R₁) ^ 2 + (x 1 / R₁) ^ 2 = (x 0 ^ 2 + x 1 ^ 2) / R₁ ^ 2 by ring,
        hsq, div_self (pow_ne_zero 2 hR₁.ne'), Real.sqrt_one]
    have hfront : !₂[x 0 / R₁, x 1 / R₁] ∈
        frontier (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [coe_openUnitDisk, frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero,
        Metric.mem_sphere, dist_zero_right]
      exact hnorm
    rw [cylinderBesselCosMode_def, Real.unitDiskBesselCosMode_frontier_eq_zero hs hfront, zero_mul]
  · rw [cylinderBesselCosMode_def, axialSine_eq_zero_of_abs_eq hL n hz, mul_zero]

/-- Dirichlet boundary vanishing of `cylinderBesselSinMode` on `frontier (openCylinder R₁ L)`. -/
theorem cylinderBesselSinMode_frontier_eq_zero {R₁ L s : ℝ} (hR₁ : 0 < R₁) (hL : 0 < L)
    {n k : ℕ} (hs : Real.besselJ (k : ℝ) s = 0) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ frontier (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3)))) :
    cylinderBesselSinMode R₁ L s n k x = 0 := by
  rcases mem_frontier_openCylinder hR₁ hL hx with hr | hz
  · have hnorm : ‖!₂[x 0 / R₁, x 1 / R₁]‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have hsq : x 0 ^ 2 + x 1 ^ 2 = R₁ ^ 2 := by
        have h := congrArg (· ^ 2) hr
        rwa [Real.sq_sqrt (by positivity)] at h
      rw [show (x 0 / R₁) ^ 2 + (x 1 / R₁) ^ 2 = (x 0 ^ 2 + x 1 ^ 2) / R₁ ^ 2 by ring,
        hsq, div_self (pow_ne_zero 2 hR₁.ne'), Real.sqrt_one]
    have hfront : !₂[x 0 / R₁, x 1 / R₁] ∈
        frontier (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [coe_openUnitDisk, frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero,
        Metric.mem_sphere, dist_zero_right]
      exact hnorm
    rw [cylinderBesselSinMode_def, Real.unitDiskBesselSinMode_frontier_eq_zero hs hfront, zero_mul]
  · rw [cylinderBesselSinMode_def, axialSine_eq_zero_of_abs_eq hL n hz, mul_zero]

private lemma exists_mem_openCylinder_product_ne_zero {R₁ L : ℝ} (hR₁ : 0 < R₁) (hL : 0 < L)
    {n : ℕ} (hn : 1 ≤ n) {U : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hU : ∃ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, U p ≠ 0) :
    ∃ x ∈ (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))),
      U !₂[x 0 / R₁, x 1 / R₁] * Real.sin ((n : ℝ) * π * (x 2 + L / 2) / L) ≠ 0 := by
  obtain ⟨p, hp, hUp⟩ := hU
  let z₀ : ℝ := -L / 2 + L / (2 * (n : ℝ))
  let x₀ : EuclideanSpace ℝ (Fin 3) := !₂[R₁ * p 0, R₁ * p 1, z₀]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1le : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  refine ⟨x₀, ?_, ?_⟩
  · rw [mem_openCylinder]
    refine ⟨?_, ?_, ?_⟩
    · simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      rw [show (R₁ * p 0) ^ 2 + (R₁ * p 1) ^ 2 = R₁ ^ 2 * (p 0 ^ 2 + p 1 ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg R₁), Real.sqrt_sq hR₁.le]
      have hp_norm : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) < 1 := by
        rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two] at hp
        simpa [sq] using hp
      nlinarith
    · have hz0 : x₀ 2 = -L / 2 + L / (2 * (n : ℝ)) := rfl
      rw [hz0]
      have : 0 < L / (2 * (n : ℝ)) := by positivity
      linarith
    · have hz0 : x₀ 2 = -L / 2 + L / (2 * (n : ℝ)) := rfl
      rw [hz0]
      have hle : L / (2 * (n : ℝ)) ≤ L / 2 :=
        div_le_div_of_nonneg_left hL.le zero_lt_two (by linarith)
      linarith
  · have hp_eq : !₂[x₀ 0 / R₁, x₀ 1 / R₁] = p := by
      ext i; fin_cases i <;>
        simp [x₀, mul_div_cancel_left₀ _ hR₁.ne']
    have hz_eq : (n : ℝ) * π * (x₀ 2 + L / 2) / L = π / 2 := by
      have hz2 : x₀ 2 = -L / 2 + L / (2 * (n : ℝ)) := rfl
      rw [hz2]
      field_simp [hL.ne', hn_pos.ne']
      ring
    rw [hp_eq, hz_eq, Real.sin_pi_div_two, mul_one]
    exact hUp

/-- Interior non-vanishing of `cylinderBesselCosMode` on `openCylinder R₁ L`
for `n ≥ 1`, `s ≠ 0`. -/
theorem exists_mem_openCylinder_cylinderBesselCosMode_ne_zero {R₁ L s : ℝ}
    (hR₁ : 0 < R₁) (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) (hs : s ≠ 0) (k : ℕ) :
    ∃ x ∈ (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))),
      cylinderBesselCosMode R₁ L s n k x ≠ 0 :=
  exists_mem_openCylinder_product_ne_zero hR₁ hL hn
    (Real.exists_mem_ball_unitDiskBesselCosMode_ne_zero k (Or.inl hs))

/-- Interior non-vanishing of `cylinderBesselSinMode` on `openCylinder R₁ L`
for `n ≥ 1`, `k ≥ 1`, `s ≠ 0`. -/
theorem exists_mem_openCylinder_cylinderBesselSinMode_ne_zero {R₁ L s : ℝ}
    (hR₁ : 0 < R₁) (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : 1 ≤ k) (hs : s ≠ 0) :
    ∃ x ∈ (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))),
      cylinderBesselSinMode R₁ L s n k x ≠ 0 :=
  exists_mem_openCylinder_product_ne_zero hR₁ hL hn
    (Real.exists_mem_ball_unitDiskBesselSinMode_ne_zero hk hs)

/-- $L^2$-orthogonality of cosine and sine cylindrical Bessel–sine modes on `openCylinder R₁ L`. -/
theorem setIntegral_cylinderBesselCosMode_mul_sinMode (R₁ L s : ℝ) (n k : ℕ) :
    ∫ x in (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))),
      cylinderBesselCosMode R₁ L s n k x * cylinderBesselSinMode R₁ L s n k x = 0 := by
  let reflY : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun v ↦ !₂[v 0, -v 1, v 2]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
  let σ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { reflY with
      invFun := reflY
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp [reflY]
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp [reflY]
      norm_map' := fun v ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
        change Real.sqrt (|v 0| ^ 2 + |-v 1| ^ 2 + |v 2| ^ 2) =
          Real.sqrt (|v 0| ^ 2 + |v 1| ^ 2 + |v 2| ^ 2)
        simp only [abs_neg] }
  have hσ_pre : σ ⁻¹' (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))) =
      (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))) := by
    ext x
    have h0 : σ x 0 = x 0 := rfl
    have h1 : σ x 1 = -x 1 := rfl
    have h2 : σ x 2 = x 2 := rfl
    simp only [mem_preimage, mem_openCylinder, h0, h1, h2, neg_sq]
  have hσ_neg (x : EuclideanSpace ℝ (Fin 3)) :
      cylinderBesselCosMode R₁ L s n k (σ x) * cylinderBesselSinMode R₁ L s n k (σ x) =
        -(cylinderBesselCosMode R₁ L s n k x * cylinderBesselSinMode R₁ L s n k x) := by
    have h0 : σ x 0 = x 0 := rfl
    have h1 : σ x 1 = -x 1 := rfl
    have h2 : σ x 2 = x 2 := rfl
    have hm : (⟨x 0 / R₁, -x 1 / R₁⟩ : ℂ) = starRingEnd ℂ (⟨x 0 / R₁, x 1 / R₁⟩ : ℂ) :=
      Complex.ext (by simp) (by simp [neg_div])
    simp only [cylinderBesselCosMode_def, cylinderBesselSinMode_def,
      Real.unitDiskBesselCosMode_def, Real.unitDiskBesselSinMode_def, h0, h1, h2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    rw [hm, ← map_pow, Complex.conj_re, Complex.conj_im, neg_div, neg_sq]
    ring
  have hint := σ.measurePreserving.setIntegral_preimage_emb σ.toHomeomorph.measurableEmbedding
    (fun x ↦ cylinderBesselCosMode R₁ L s n k x * cylinderBesselSinMode R₁ L s n k x)
    (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3)))
  rw [hσ_pre] at hint
  simp_rw [hσ_neg, integral_neg] at hint
  linarith

end CylinderModesCalculus

/-! ### 3. Complete Dirichlet Spectrum on Right Circular Cylinders -/

section CylinderDirichletSpectrum

private lemma isDirichletEigenvalue_of_contDiff_ne_zero {R₁ L kappa : ℝ}
    {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hb : IsBounded (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))))
    (hw : ContDiff ℝ ∞ w)
    (hw0 : ∀ x ∈ frontier (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))), w x = 0)
    (hΔ : ∀ x ∈ (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))), Δ w x = -kappa * w x)
    {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3)))) (hwx₀ : w x₀ ≠ 0) :
    IsDirichletEigenvalue volume (openCylinder R₁ L) (fun _ ↦ 1) 0 0 kappa := by
  obtain ⟨u, hu, heq⟩ := exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq (mu := volume)
    hb (hw.of_le (by simp)).contDiffOn hw.continuous.continuousOn hw0 hΔ
  refine (isDirichletEigenvalue_iff _).2 ⟨u, fun h0 ↦ hwx₀ ?_, heq⟩
  have hval : W1p.value (u : W1p volume (openCylinder R₁ L) 2) = 0 := by
    rw [← W1p0.valueL_apply, h0, map_zero]
  have hae : w =ᵐ[volume.restrict (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3)))]
      (0 : EuclideanSpace ℝ (Fin 3) → ℝ) := by
    filter_upwards [hu, Lp.coeFn_zero ℝ 2
      (volume.restrict (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))))] with x h1 h2
    rw [← h1, hval, h2]
  exact Measure.eqOn_open_of_ae_eq (μ := volume) hae (openCylinder R₁ L).isOpen
    hw.continuous.continuousOn continuousOn_const hx₀

/-- Every `(π * n / L)^2 + (j_{k, m} / R₁)^2` (`n ≥ 1`, `m ≥ 1`, `k ∈ ℕ`) is a Dirichlet
eigenvalue of `-Δ` on `openCylinder R₁ L` (`0 < R₁`, `0 < L`). -/
theorem isDirichletEigenvalue_laplacian_openCylinder {R₁ L : ℝ} (hR₁ : 0 < R₁) (hL : 0 < L)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (k : ℕ) :
    IsDirichletEigenvalue volume (openCylinder R₁ L) (fun _ ↦ 1) 0 0
      (((n : ℝ) * π / L) ^ 2 + (Real.besselJNatZero k m / R₁) ^ 2) := by
  obtain ⟨x₀, hx₀, hwx₀⟩ := exists_mem_openCylinder_cylinderBesselCosMode_ne_zero hR₁ hL hn
    (Real.besselJNatZero_pos k hm).ne' k
  exact isDirichletEigenvalue_of_contDiff_ne_zero (isBounded_openCylinder R₁ L)
    (contDiff_cylinderBesselCosMode R₁ L _ n k)
    (fun _ ↦ cylinderBesselCosMode_frontier_eq_zero hR₁ hL (Real.besselJ_besselJNatZero k hm))
    (fun x _ ↦ laplacian_cylinderBesselCosMode hR₁.ne' hL.ne' _ n k x) hx₀ hwx₀

/-- `u ∈ H¹₀(Ω)` is a weak Dirichlet eigenfunction of `-Δ` at eigenvalue `kappa` when
`∫_Ω ∇u · ∇v = kappa * ∫_Ω u v` for all `v ∈ H¹₀(Ω)`. -/
def IsWeakDirichletEigenfunction {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : W1p0 volume Ω 2) (kappa : ℝ) : Prop :=
  ∀ v : W1p0 volume Ω 2,
    energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
        (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
      kappa * ⟪W1p.value (u : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ

/-- Characterization of `CylinderSpectrum.IsWeakDirichletEigenfunction`. -/
theorem isWeakDirichletEigenfunction_iff {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : W1p0 volume Ω 2) (kappa : ℝ) :
    IsWeakDirichletEigenfunction Ω u kappa ↔
      ∀ v : W1p0 volume Ω 2,
        energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
            (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
          kappa * ⟪W1p.value (u : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ :=
  Iff.rfl

private lemma exists_cylinderBesselCosMode_weak {R₁ L s : ℝ} (hR₁ : 0 < R₁) (hL : 0 < L)
    (n k : ℕ) (hs0 : Real.besselJ (k : ℝ) s = 0) :
    ∃ u₁ : W1p0 volume (openCylinder R₁ L) 2,
      W1p.value (u₁ : W1p volume (openCylinder R₁ L) 2)
        =ᵐ[volume.restrict (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3)))]
        cylinderBesselCosMode R₁ L s n k ∧
      IsWeakDirichletEigenfunction (openCylinder R₁ L) u₁
        (((n : ℝ) * π / L) ^ 2 + (s / R₁) ^ 2) :=
  exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq (mu := volume)
    (isBounded_openCylinder R₁ L)
    ((contDiff_cylinderBesselCosMode R₁ L s n k).of_le (by norm_num)).contDiffOn
    (contDiff_cylinderBesselCosMode R₁ L s n k).continuous.continuousOn
    (fun _ ↦ cylinderBesselCosMode_frontier_eq_zero hR₁ hL hs0)
    (fun x _ ↦ laplacian_cylinderBesselCosMode hR₁.ne' hL.ne' s n k x)

private lemma exists_cylinderBesselSinMode_weak {R₁ L s : ℝ} (hR₁ : 0 < R₁) (hL : 0 < L)
    (n k : ℕ) (hs0 : Real.besselJ (k : ℝ) s = 0) :
    ∃ u₂ : W1p0 volume (openCylinder R₁ L) 2,
      W1p.value (u₂ : W1p volume (openCylinder R₁ L) 2)
        =ᵐ[volume.restrict (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3)))]
        cylinderBesselSinMode R₁ L s n k ∧
      IsWeakDirichletEigenfunction (openCylinder R₁ L) u₂
        (((n : ℝ) * π / L) ^ 2 + (s / R₁) ^ 2) :=
  exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq (mu := volume)
    (isBounded_openCylinder R₁ L)
    ((contDiff_cylinderBesselSinMode R₁ L s n k).of_le (by norm_num)).contDiffOn
    (contDiff_cylinderBesselSinMode R₁ L s n k).continuous.continuousOn
    (fun _ ↦ cylinderBesselSinMode_frontier_eq_zero hR₁ hL hs0)
    (fun x _ ↦ laplacian_cylinderBesselSinMode hR₁.ne' hL.ne' s n k x)

private lemma w1p0_ne_zero_of_ae_eq {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {w : EuclideanSpace ℝ (Fin 3) → ℝ} (hw : Continuous w)
    (hex : ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 3))), w x ≠ 0)
    {u : W1p0 volume Ω 2}
    (hu : W1p.value (u : W1p volume Ω 2)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))] w) : u ≠ 0 := by
  intro h0
  obtain ⟨x₀, hx₀, hwx₀⟩ := hex
  have hval : W1p.value (u : W1p volume Ω 2) = 0 := by
    rw [← W1p0.valueL_apply, h0, map_zero]
  have hae : w =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))]
      (0 : EuclideanSpace ℝ (Fin 3) → ℝ) := by
    filter_upwards [hu, Lp.coeFn_zero ℝ 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))] with x h1 h2
    rw [← h1, hval, h2]
  exact hwx₀ (Measure.eqOn_open_of_ae_eq (μ := volume) hae Ω.isOpen
    hw.continuousOn continuousOn_const hx₀)

private lemma w1p_inner_value_eq_zero_of_ae_eq {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (u₁ u₂ : W1p0 volume Ω 2) {w₁ w₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₁ : W1p.value (u₁ : W1p volume Ω 2)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))] w₁)
    (hu₂ : W1p.value (u₂ : W1p volume Ω 2)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))] w₂)
    (hint : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))), w₁ x * w₂ x = 0) :
    ⟪W1p.value (u₁ : W1p volume Ω 2), W1p.value (u₂ : W1p volume Ω 2)⟫_ℝ = 0 := by
  rw [W1p.inner_value_eq_setIntegral]
  have hae : (fun x ↦ W1p.value (u₁ : W1p volume Ω 2) x * W1p.value (u₂ : W1p volume Ω 2) x)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))] fun x ↦ w₁ x * w₂ x := by
    filter_upwards [hu₁, hu₂] with x h1 h2
    rw [h1, h2]
  rw [integral_congr_ae hae, hint]

private lemma exists_two_orthogonal_weak_eigenfunctions_of_pair
    {Ω : Opens (EuclideanSpace ℝ (Fin 3))} {w₁ w₂ : EuclideanSpace ℝ (Fin 3) → ℝ} {kappa : ℝ}
    (hex₁ : ∃ u₁ : W1p0 volume Ω 2,
      W1p.value (u₁ : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))] w₁ ∧
      IsWeakDirichletEigenfunction Ω u₁ kappa)
    (hex₂ : ∃ u₂ : W1p0 volume Ω 2,
      W1p.value (u₂ : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))] w₂ ∧
      IsWeakDirichletEigenfunction Ω u₂ kappa)
    (hw₁_cont : Continuous w₁)
    (hw₁_ne : ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 3))), w₁ x ≠ 0)
    (hw₂_cont : Continuous w₂)
    (hw₂_ne : ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 3))), w₂ x ≠ 0)
    (hint_orth : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))), w₁ x * w₂ x = 0) :
    ∃ u₁ u₂ : W1p0 volume Ω 2,
      u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
      ⟪W1p.value (u₁ : W1p volume Ω 2), W1p.value (u₂ : W1p volume Ω 2)⟫_ℝ = 0 ∧
      IsWeakDirichletEigenfunction Ω u₁ kappa ∧
      IsWeakDirichletEigenfunction Ω u₂ kappa := by
  obtain ⟨u₁, hu₁, heq₁⟩ := hex₁
  obtain ⟨u₂, hu₂, heq₂⟩ := hex₂
  exact ⟨u₁, u₂,
    w1p0_ne_zero_of_ae_eq hw₁_cont hw₁_ne hu₁,
    w1p0_ne_zero_of_ae_eq hw₂_cont hw₂_ne hu₂,
    w1p_inner_value_eq_zero_of_ae_eq u₁ u₂ hu₁ hu₂ hint_orth,
    heq₁, heq₂⟩

/-- Whenever `k ≥ 1`, `n ≥ 1`, `m ≥ 1`, the eigenvalue `(π * n / L)^2 + (j_{k, m} / R₁)^2`
admits two nonzero, `L²`-orthogonal weak Dirichlet eigenfunctions in `H¹₀(Ω(R₁, L))`. -/
theorem exists_two_orthogonal_dirichletEigenfunctions_openCylinder
    {R₁ L : ℝ} (hR₁ : 0 < R₁) (hL : 0 < L) {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∃ u₁ u₂ : W1p0 volume (openCylinder R₁ L) 2,
      u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
      ⟪W1p.value (u₁ : W1p volume (openCylinder R₁ L) 2),
        W1p.value (u₂ : W1p volume (openCylinder R₁ L) 2)⟫_ℝ = 0 ∧
      IsWeakDirichletEigenfunction (openCylinder R₁ L) u₁
        (((n : ℝ) * π / L) ^ 2 + (Real.besselJNatZero k m / R₁) ^ 2) ∧
      IsWeakDirichletEigenfunction (openCylinder R₁ L) u₂
        (((n : ℝ) * π / L) ^ 2 + (Real.besselJNatZero k m / R₁) ^ 2) :=
  exists_two_orthogonal_weak_eigenfunctions_of_pair
    (exists_cylinderBesselCosMode_weak hR₁ hL n k (Real.besselJ_besselJNatZero k hm))
    (exists_cylinderBesselSinMode_weak hR₁ hL n k (Real.besselJ_besselJNatZero k hm))
    (contDiff_cylinderBesselCosMode R₁ L (Real.besselJNatZero k m) n k).continuous
    (exists_mem_openCylinder_cylinderBesselCosMode_ne_zero hR₁ hL hn
      (Real.besselJNatZero_pos k hm).ne' k)
    (contDiff_cylinderBesselSinMode R₁ L (Real.besselJNatZero k m) n k).continuous
    (exists_mem_openCylinder_cylinderBesselSinMode_ne_zero hR₁ hL hn hk
      (Real.besselJNatZero_pos k hm).ne')
    (setIntegral_cylinderBesselCosMode_mul_sinMode R₁ L (Real.besselJNatZero k m) n k)

private def toEucl2CLM : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap

private def toEucl3CLM : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap

private def cylIso :
    WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  { toFun := fun q ↦ !₂[q.ofLp.1 0, q.ofLp.1 1, q.ofLp.2]
    invFun := fun v ↦ WithLp.toLp 2 (!₂[v 0, v 1], v 2)
    map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
    map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp
    left_inv := fun q ↦ by
      rcases q with ⟨⟨p, z⟩⟩
      change WithLp.toLp 2 (!₂[p 0, p 1], z) = WithLp.toLp 2 (p, z)
      congr 1
      ext i
      · fin_cases i <;> rfl
      · rfl
    right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
    norm_map' := fun q ↦ by
      rw [WithLp.prod_norm_eq_of_L2, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
        Fin.sum_univ_two, Fin.sum_univ_three]
      change Real.sqrt (|q.ofLp.1 0| ^ 2 + |q.ofLp.1 1| ^ 2 + |q.ofLp.2| ^ 2) =
        Real.sqrt (Real.sqrt (|q.ofLp.1 0| ^ 2 + |q.ofLp.1 1| ^ 2) ^ 2 + |q.ofLp.2| ^ 2)
      simp only [sq_abs]
      rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] }

private def cylProdHomeo :
    EuclideanSpace ℝ (Fin 2) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  { toFun := fun q ↦ !₂[q.1 0, q.1 1, q.2]
    invFun := fun v ↦ (!₂[v 0, v 1], v 2)
    left_inv := fun q ↦ by
      ext i
      · fin_cases i <;> simp
      · simp
    right_inv := fun v ↦ by ext i; fin_cases i <;> simp
    continuous_toFun := by
      have hfn : (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ !₂[q.1 0, q.1 1, q.2]) =
          fun q ↦ toEucl3CLM ![q.1 0, q.1 1, q.2] := rfl
      rw [hfn]
      refine toEucl3CLM.continuous.comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact (PiLp.continuous_apply 2 _ 0).comp continuous_fst
      · exact (PiLp.continuous_apply 2 _ 1).comp continuous_fst
      · exact continuous_snd
    continuous_invFun := by
      refine Continuous.prodMk ?_ (PiLp.continuous_apply 2 _ 2)
      have hfn : (fun v : EuclideanSpace ℝ (Fin 3) ↦ !₂[v 0, v 1]) =
          fun v ↦ toEucl2CLM ![v 0, v 1] := rfl
      rw [hfn]
      refine toEucl2CLM.continuous.comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact PiLp.continuous_apply 2 _ 0
      · exact PiLp.continuous_apply 2 _ 1 }

private def cylProdEquiv :
    EuclideanSpace ℝ (Fin 2) × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  cylProdHomeo.toMeasurableEquiv

private lemma cylProdEquiv_apply (p : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    cylProdEquiv (p, z) = !₂[p 0, p 1, z] := rfl

private lemma measurePreserving_cylProdEquiv :
    MeasurePreserving cylProdEquiv (volume.prod volume) volume := by
  have hcomp : (cylProdEquiv : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)) =
      cylIso ∘ WithLp.toLp 2 := funext fun ⟨p, z⟩ ↦ rfl
  rw [hcomp]
  exact cylIso.measurePreserving.comp
    (WithLp.volume_preserving_toLp (U := EuclideanSpace ℝ (Fin 2)) (V := ℝ))

private def cylMap (R₁ : ℝ) (q : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[R₁ * q.1 0, R₁ * q.1 1, q.2]

private lemma cylMap_eq_comp (R₁ : ℝ) (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    cylMap R₁ q = cylProdEquiv (R₁ • q.1, q.2) := by
  rw [cylProdEquiv_apply]
  ext i; fin_cases i <;> simp [cylMap]

private lemma measurePreserving_cylMap {R₁ : ℝ} (hR₁ : 0 < R₁) :
    MeasurePreserving (cylMap R₁) ((ENNReal.ofReal (R₁ ^ 2) • volume).prod volume) volume := by
  have heq : cylMap R₁ = cylProdEquiv ∘ fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (R₁ • q.1, q.2) :=
    funext (cylMap_eq_comp R₁)
  rw [heq]
  refine measurePreserving_cylProdEquiv.comp ?_
  have hsmul : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin 2) ↦ R₁ • p)
      (ENNReal.ofReal (R₁ ^ 2) • volume) volume := by
    refine ⟨measurable_const_smul R₁, ?_⟩
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply (measurable_const_smul R₁) hs, smul_apply, smul_eq_mul,
      Set.preimage_smul₀ hR₁.ne', Measure.addHaar_smul volume R₁⁻¹ s,
      finrank_euclideanSpace, Fintype.card_fin, abs_pow, abs_inv, abs_of_pos hR₁,
      ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg R₁)]
    have h1 : R₁ ^ 2 * R₁⁻¹ ^ 2 = 1 := by field_simp [hR₁.ne']
    rw [h1, ENNReal.ofReal_one, one_mul]
  exact hsmul.prod (MeasurePreserving.id volume)

private lemma measurableEmbedding_cylMap {R₁ : ℝ} (hR₁ : 0 < R₁) :
    MeasurableEmbedding (cylMap R₁) := by
  have heq : cylMap R₁ = cylProdEquiv ∘ fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (R₁ • q.1, q.2) :=
    funext (cylMap_eq_comp R₁)
  rw [heq]
  exact cylProdEquiv.measurableEmbedding.comp
    ((Homeomorph.smulOfNeZero R₁ hR₁.ne').measurableEmbedding.prodMap
      MeasurableEmbedding.id)

private lemma preimage_cylMap_openCylinder {R₁ L : ℝ} (hR₁ : 0 < R₁) :
    cylMap R₁ ⁻¹' (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))) =
      (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ Ioo (-L / 2) (L / 2) := by
  ext ⟨p, z⟩
  simp only [mem_preimage, openCylinder_def, cylMap, Fin.isValue, mem_prod, coe_openUnitDisk,
    mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  change √((R₁ * p.ofLp 0) ^ 2 + (R₁ * p.ofLp 1) ^ 2) < R₁ ∧ z ∈ Ioo (-L / 2) (L / 2) ↔
    √(p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2) < 1 ∧ z ∈ Ioo (-L / 2) (L / 2)
  rw [show (R₁ * p.ofLp 0) ^ 2 + (R₁ * p.ofLp 1) ^ 2 =
        R₁ ^ 2 * (p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg R₁), Real.sqrt_sq hR₁.le, mul_lt_iff_lt_one_right hR₁]

private lemma integrableOn_cylMap_of_integrableOn {R₁ L : ℝ} (hR₁ : 0 < R₁)
    {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF : IntegrableOn F (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))) volume) :
    IntegrableOn (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ F (cylMap R₁ q))
      ((openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ Ioo (-L / 2) (L / 2))
      (volume.prod volume) := by
  have h1 := ((measurePreserving_cylMap hR₁).integrableOn_comp_preimage
    (measurableEmbedding_cylMap hR₁)).mpr hF
  rw [preimage_cylMap_openCylinder hR₁, Measure.prod_smul_left, IntegrableOn,
    Measure.restrict_smul] at h1
  have hc0 : ENNReal.ofReal (R₁ ^ 2) ≠ 0 := by positivity
  have hcTop : ENNReal.ofReal (R₁ ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have h2 := h1.smul_measure (ENNReal.inv_ne_top.mpr hc0)
  rwa [smul_smul, ENNReal.inv_mul_cancel hc0 hcTop, one_smul] at h2

private lemma setIntegral_openCylinder_eq_prod {R₁ L : ℝ} (hR₁ : 0 < R₁)
    {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF : IntegrableOn F (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))) volume) :
    (∫ x in (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))), F x) =
      R₁ ^ 2 * ∫ p in (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
        ∫ z in Ioo (-L / 2) (L / 2), F (cylMap R₁ (p, z)) := by
  have hint := integrableOn_cylMap_of_integrableOn hR₁ hF
  rw [← (measurePreserving_cylMap hR₁).setIntegral_preimage_emb (measurableEmbedding_cylMap hR₁)
      F (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))),
    preimage_cylMap_openCylinder hR₁, Measure.prod_smul_left, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg R₁), smul_eq_mul,
    setIntegral_prod _ hint]

/-- **Complete Dirichlet spectrum of `-Δ` on the right circular cylinder $\Omega(R_1, L)$.**
For $R_1 > 0$ and $L > 0$, a real number $\kappa$ is a Dirichlet eigenvalue of $-\Delta$ on
`CylinderSpectrum.openCylinder R₁ L` if and only if $\kappa = (n \pi / L)^2 + (j_{k, m} / R_1)^2$
for some $n \ge 1$, $m \ge 1$, and $k \in \mathbb{N}$. -/
theorem isDirichletEigenvalue_laplacian_openCylinder_iff {R₁ L : ℝ} (hR₁ : 0 < R₁) (hL : 0 < L)
    {kappa : ℝ} :
    IsDirichletEigenvalue volume (openCylinder R₁ L) (fun _ ↦ 1) 0 0 kappa ↔
      ∃ n m k : ℕ, 1 ≤ n ∧ 1 ≤ m ∧
        kappa = ((n : ℝ) * π / L) ^ 2 + (Real.besselJNatZero k m / R₁) ^ 2 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨u, hu0, heig⟩ := (isDirichletEigenvalue_iff _).mp h
    by_contra! hne_all
    let g : EuclideanSpace ℝ (Fin 3) → ℝ := W1p.value (u : W1p volume (openCylinder R₁ L) 2)
    have hg_mem : MemLp g 2 (volume.restrict (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))))
      :=
      Lp.memLp (W1p.value (u : W1p volume (openCylinder R₁ L) 2))
    have hg_sq_int : IntegrableOn (fun x ↦ g x ^ 2)
        (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))) volume :=
      hg_mem.integrable_sq
    have horth_mode : ∀ (n m k : ℕ), 1 ≤ n → 1 ≤ m →
        (∫ x in (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))),
          g x * cylinderBesselCosMode R₁ L (Real.besselJNatZero k m) n k x = 0) ∧
        (∫ x in (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))),
          g x * cylinderBesselSinMode R₁ L (Real.besselJNatZero k m) n k x = 0) := by
      intro n m k hn hm
      have hne := hne_all n m k hn hm
      have hsymm := energyFormH1_comm_of_isSymm_ae (mu := volume) (Omega := openCylinder R₁ L)
        (c := 0) (ae_of_all _ fun _ ↦ Matrix.isSymm_one)
      refine ⟨?_, ?_⟩
      · obtain ⟨w, hw_ae, hw_eig⟩ := exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq
          (mu := volume) (isBounded_openCylinder R₁ L)
          ((contDiff_cylinderBesselCosMode R₁ L (Real.besselJNatZero k m) n k).of_le
            (by simp)).contDiffOn
          (contDiff_cylinderBesselCosMode R₁ L (Real.besselJNatZero k m) n
            k).continuous.continuousOn
          (fun _ ↦ cylinderBesselCosMode_frontier_eq_zero hR₁ hL (Real.besselJ_besselJNatZero k hm))
          (fun x _ ↦ laplacian_cylinderBesselCosMode hR₁.ne' hL.ne'
            (Real.besselJNatZero k m) n k x)
        have key := (heig w).symm.trans
          ((hsymm (u : W1p volume (openCylinder R₁ L) 2) (w : W1p volume (openCylinder R₁ L)
            2)).trans
            (hw_eig u))
        rw [real_inner_comm, W1p.inner_value_eq_setIntegral] at key
        have hsub := sub_eq_zero.2 key
        rw [← sub_mul, mul_eq_zero] at hsub
        have hae : (fun x ↦ (W1p.value (w : W1p volume (openCylinder R₁ L) 2) :
            EuclideanSpace ℝ (Fin 3) → ℝ) x * g x) =ᵐ[volume.restrict
              (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3)))]
            fun x ↦ g x * cylinderBesselCosMode R₁ L (Real.besselJNatZero k m) n k x :=
          hw_ae.mono fun x hx ↦ by
            have hx' : (W1p.value (w : W1p volume (openCylinder R₁ L) 2) :
                EuclideanSpace ℝ (Fin 3) → ℝ) x =
              cylinderBesselCosMode R₁ L (Real.besselJNatZero k m) n k x := hx
            dsimp only
            rw [hx', mul_comm]
        exact (integral_congr_ae hae).symm.trans (hsub.resolve_left (sub_ne_zero.2 hne))
      · obtain ⟨w, hw_ae, hw_eig⟩ := exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq
          (mu := volume) (isBounded_openCylinder R₁ L)
          ((contDiff_cylinderBesselSinMode R₁ L (Real.besselJNatZero k m) n k).of_le
            (by simp)).contDiffOn
          (contDiff_cylinderBesselSinMode R₁ L (Real.besselJNatZero k m) n
            k).continuous.continuousOn
          (fun _ ↦ cylinderBesselSinMode_frontier_eq_zero hR₁ hL (Real.besselJ_besselJNatZero k hm))
          (fun x _ ↦ laplacian_cylinderBesselSinMode hR₁.ne' hL.ne'
            (Real.besselJNatZero k m) n k x)
        have key := (heig w).symm.trans
          ((hsymm (u : W1p volume (openCylinder R₁ L) 2) (w : W1p volume (openCylinder R₁ L)
            2)).trans
            (hw_eig u))
        rw [real_inner_comm, W1p.inner_value_eq_setIntegral] at key
        have hsub := sub_eq_zero.2 key
        rw [← sub_mul, mul_eq_zero] at hsub
        have hae : (fun x ↦ (W1p.value (w : W1p volume (openCylinder R₁ L) 2) :
            EuclideanSpace ℝ (Fin 3) → ℝ) x * g x) =ᵐ[volume.restrict
              (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3)))]
            fun x ↦ g x * cylinderBesselSinMode R₁ L (Real.besselJNatZero k m) n k x :=
          hw_ae.mono fun x hx ↦ by
            have hx' : (W1p.value (w : W1p volume (openCylinder R₁ L) 2) :
                EuclideanSpace ℝ (Fin 3) → ℝ) x =
              cylinderBesselSinMode R₁ L (Real.besselJNatZero k m) n k x := hx
            dsimp only
            rw [hx', mul_comm]
        exact (integral_congr_ae hae).symm.trans (hsub.resolve_left (sub_ne_zero.2 hne))
    have hg_prod_sq : IntegrableOn (fun q ↦ g (cylMap R₁ q) ^ 2)
        ((openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ Ioo (-L / 2) (L / 2))
        (volume.prod volume) :=
      integrableOn_cylMap_of_integrableOn hR₁ hg_sq_int
    have hg_prod_sq' : Integrable (fun q ↦ g (cylMap R₁ q) ^ 2)
        ((volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))).prod
          (volume.restrict (Ioo (-L / 2) (L / 2)))) := by
      rwa [Measure.prod_restrict]
    have hg_prod_one : IntegrableOn (fun q ↦ g (cylMap R₁ q))
        ((openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ Ioo (-L / 2) (L / 2))
        (volume.prod volume) := by
      have hfin : (volume.prod volume)
          ((openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ Ioo (-L / 2) (L / 2)) < ⊤ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top (measure_ball_lt_top.trans_eq rfl)
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      have : IsFiniteMeasure ((volume.prod volume).restrict
          ((openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ Ioo (-L / 2) (L / 2))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
      have hg_aes : AEStronglyMeasurable (fun q ↦ g (cylMap R₁ q))
          ((volume.prod volume).restrict
            ((openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ Ioo (-L / 2) (L / 2))) := by
        have h1 : IntegrableOn g (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))) volume := by
          have : IsFiniteMeasure (volume.restrict
              (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3)))) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_openCylinder R₁
              L).measure_lt_top⟩
          exact hg_mem.integrable one_le_two
        exact (integrableOn_cylMap_of_integrableOn hR₁ h1).aestronglyMeasurable
      exact ((memLp_two_iff_integrable_sq hg_aes).mpr hg_prod_sq).integrable one_le_two
    have hg_prod_one' : Integrable (fun q ↦ g (cylMap R₁ q))
        ((volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))).prod
          (volume.restrict (Ioo (-L / 2) (L / 2)))) := by
      rwa [Measure.prod_restrict]
    have hslice_sq_int := hg_prod_sq'.prod_right_ae
    have hslice_one_int := hg_prod_one'.prod_right_ae
    have hslice_mem : ∀ᵐ p ∂volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
        MemLp (fun z : ℝ ↦ g (cylMap R₁ (p, z))) 2 (volume.restrict (Ioc (-L / 2) (L / 2))) := by
      filter_upwards [hslice_sq_int, hslice_one_int] with p hp_sq hp_one
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact (memLp_two_iff_integrable_sq hp_one.aestronglyMeasurable).mpr hp_sq
    let axialCoeff (n : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
      ∫ z in Ioo (-L / 2) (L / 2), g (cylMap R₁ (p, z)) * Real.sin ((n : ℝ) * π * (z + L / 2) / L)
    have hprod_int (n : ℕ) (U : EuclideanSpace ℝ (Fin 2) → ℝ) (hU : Continuous U) :
        IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
          g x * (U !₂[x 0 / R₁, x 1 / R₁] * Real.sin ((n : ℝ) * π * (x 2 + L / 2) / L)))
          (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))) volume := by
      have hmode_cd : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦
          U !₂[x 0 / R₁, x 1 / R₁] * Real.sin ((n : ℝ) * π * (x 2 + L / 2) / L) := by
        have hp : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ !₂[x 0 / R₁, x 1 / R₁] := by
          rw [show (fun x : EuclideanSpace ℝ (Fin 3) ↦ !₂[x 0 / R₁, x 1 / R₁]) =
              fun x ↦ R₁⁻¹ • planarProjCLM x from funext (scaledPlanarMap_eq R₁)]
          exact Continuous.const_smul planarProjCLM.continuous R₁⁻¹
        exact (hU.comp hp).mul (contDiff_axialSine L n).continuous
      obtain ⟨C, hC⟩ := (isBounded_openCylinder R₁ L).isCompact_closure.exists_bound_of_continuousOn
        hmode_cd.continuousOn
      have : IsFiniteMeasure (volume.restrict (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))))
        :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_openCylinder R₁ L).measure_lt_top⟩
      have hmode_mem : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦
          U !₂[x 0 / R₁, x 1 / R₁] * Real.sin ((n : ℝ) * π * (x 2 + L / 2) / L)) 2
          (volume.restrict (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3)))) :=
        MemLp.of_bound hmode_cd.aestronglyMeasurable C
          (ae_restrict_of_forall_mem (openCylinder R₁ L).isOpen.measurableSet fun x hx ↦
            hC x (subset_closure hx))
      exact hg_mem.integrable_mul hmode_mem
    have haxial_orth : ∀ n : ℕ, 1 ≤ n →
        axialCoeff n =ᵐ[volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
      intro n hn
      have haes : AEStronglyMeasurable (axialCoeff n)
          (volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))) := by
        have hprod_m : Integrable (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
            g (cylMap R₁ q) * Real.sin ((n : ℝ) * π * (q.2 + L / 2) / L))
            ((volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))).prod
              (volume.restrict (Ioo (-L / 2) (L / 2)))) := by
          rw [Measure.prod_restrict]
          have h := integrableOn_cylMap_of_integrableOn hR₁ (hprod_int n (fun _ ↦ 1)
            continuous_const)
          dsimp only [IntegrableOn] at h
          convert h using 2
          simp only [one_mul, cylMap]
          rfl
        exact hprod_m.aestronglyMeasurable.integral_prod_right'
      have haxial_mem : MemLp (axialCoeff n) 2
          (volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))) := by
        rw [memLp_two_iff_integrable_sq haes]
        have hsq_le : ∀ᵐ p ∂volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
            axialCoeff n p ^ 2 ≤ L * ∫ z in Ioo (-L / 2) (L / 2), g (cylMap R₁ (p, z)) ^ 2 := by
          filter_upwards [hslice_sq_int, hslice_one_int] with p hp_sq hp_one
          let μz := volume.restrict (Ioo (-L / 2) (L / 2))
          have hmem1 : MemLp (fun z : ℝ ↦ g (cylMap R₁ (p, z))) 2 μz :=
            (memLp_two_iff_integrable_sq hp_one.aestronglyMeasurable).mpr hp_sq
          have : IsFiniteMeasure μz :=
            ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
          have hsin_cont : Continuous fun z : ℝ ↦ Real.sin ((n : ℝ) * π * (z + L / 2) / L) :=
            Real.continuous_sin.comp
              ((continuous_const.mul (continuous_id.add continuous_const)).div_const L)
          have hmem2 : MemLp (fun z : ℝ ↦ Real.sin ((n : ℝ) * π * (z + L / 2) / L)) 2 μz :=
            MemLp.of_bound hsin_cont.aestronglyMeasurable 1
              (Eventually.of_forall fun z ↦ Real.abs_sin_le_one _)
          have hcs := pow_le_pow_left₀ (abs_nonneg _)
            (abs_real_inner_le_norm (hmem1.toLp _) (hmem2.toLp _)) 2
          rw [sq_abs, mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at hcs
          have heq1 : ⟪hmem1.toLp _, hmem2.toLp _⟫_ℝ = axialCoeff n p := by
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hmem1.coeFn_toLp, hmem2.coeFn_toLp] with z hz1 hz2
            rw [hz1, hz2, RCLike.inner_apply, conj_trivial, mul_comm]
          have heq2 : ⟪hmem1.toLp _, hmem1.toLp _⟫_ℝ =
              ∫ z in Ioo (-L / 2) (L / 2), g (cylMap R₁ (p, z)) ^ 2 := by
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hmem1.coeFn_toLp] with z hz1
            rw [hz1, RCLike.inner_apply, conj_trivial, sq]
          have hle3 : ⟪hmem2.toLp _, hmem2.toLp _⟫_ℝ ≤ L := by
            rw [L2.inner_def]
            have hae3 : (fun z ↦ inner ℝ (hmem2.toLp _ z) (hmem2.toLp _ z)) =ᵐ[μz]
                fun z ↦ Real.sin ((n : ℝ) * π * (z + L / 2) / L) ^ 2 := by
              filter_upwards [hmem2.coeFn_toLp] with z hz2
              rw [hz2, RCLike.inner_apply, conj_trivial, sq]
            rw [integral_congr_ae hae3]
            refine (setIntegral_mono_on hmem2.integrable_sq
              (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
              measurableSet_Ioo fun z _ ↦ Real.sin_sq_le_one _).trans_eq ?_
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
              ENNReal.toReal_ofReal (by linarith)]
            ring
          rw [heq1, heq2] at hcs
          have hint_nn : 0 ≤ ∫ z in Ioo (-L / 2) (L / 2), g (cylMap R₁ (p, z)) ^ 2 :=
            setIntegral_nonneg measurableSet_Ioo fun z _ ↦ sq_nonneg (g (cylMap R₁ (p, z)))
          nlinarith
        refine (hg_prod_sq'.integral_prod_left.const_mul L).mono' (haes.pow 2) ?_
        filter_upwards [hsq_le] with p hp
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hp
      have hlp_zero : haxial_mem.toLp (axialCoeff n) = 0 := by
        refine eq_zero_of_forall_setIntegral_unitDiskBesselMode_eq_zero _
          (fun k m hm ↦ ?_) (fun k m hm ↦ ?_)
        · have h0 := (horth_mode n m k hn hm).1
          simp only [cylinderBesselCosMode_def] at h0
          rw [setIntegral_openCylinder_eq_prod hR₁
            (hprod_int n _ (Real.contDiff_unitDiskBesselCosMode k _).continuous)] at h0
          have h0' := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hR₁.ne')
          have hcongr : ∫ p in (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
              (haxial_mem.toLp (axialCoeff n)) p *
                Real.unitDiskBesselCosMode k (Real.besselJNatZero k m) p =
              ∫ p in (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
                ∫ z in Ioo (-L / 2) (L / 2),
                  g (cylMap R₁ (p, z)) *
                    (Real.unitDiskBesselCosMode k (Real.besselJNatZero k m)
                      !₂[(cylMap R₁ (p, z)) 0 / R₁, (cylMap R₁ (p, z)) 1 / R₁] *
                      Real.sin ((n : ℝ) * π * ((cylMap R₁ (p, z)) 2 + L / 2) / L)) := by
            refine setIntegral_congr_ae openUnitDisk.isOpen.measurableSet ?_
            refine (ae_restrict_iff' openUnitDisk.isOpen.measurableSet).mp ?_
            filter_upwards [haxial_mem.coeFn_toLp] with p hp
            rw [hp]
            dsimp only [axialCoeff]
            rw [← integral_mul_const]
            refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
            have hcyl_p : !₂[(cylMap R₁ (p, z)) 0 / R₁, (cylMap R₁ (p, z)) 1 / R₁] = p := by
              ext i; fin_cases i <;> simp [cylMap, mul_div_cancel_left₀ _ hR₁.ne']
            dsimp only
            have hcyl_z : (cylMap R₁ (p, z)) 2 = z := rfl
            rw [hcyl_p, hcyl_z]
            ring
          rwa [hcongr]
        · have h0 := (horth_mode n m k hn hm).2
          simp only [cylinderBesselSinMode_def] at h0
          rw [setIntegral_openCylinder_eq_prod hR₁
            (hprod_int n _ (Real.contDiff_unitDiskBesselSinMode k _).continuous)] at h0
          have h0' := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hR₁.ne')
          have hcongr : ∫ p in (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
              (haxial_mem.toLp (axialCoeff n)) p *
                Real.unitDiskBesselSinMode k (Real.besselJNatZero k m) p =
              ∫ p in (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
                ∫ z in Ioo (-L / 2) (L / 2),
                  g (cylMap R₁ (p, z)) *
                    (Real.unitDiskBesselSinMode k (Real.besselJNatZero k m)
                      !₂[(cylMap R₁ (p, z)) 0 / R₁, (cylMap R₁ (p, z)) 1 / R₁] *
                      Real.sin ((n : ℝ) * π * ((cylMap R₁ (p, z)) 2 + L / 2) / L)) := by
            refine setIntegral_congr_ae openUnitDisk.isOpen.measurableSet ?_
            refine (ae_restrict_iff' openUnitDisk.isOpen.measurableSet).mp ?_
            filter_upwards [haxial_mem.coeFn_toLp] with p hp
            rw [hp]
            dsimp only [axialCoeff]
            rw [← integral_mul_const]
            refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
            have hcyl_p : !₂[(cylMap R₁ (p, z)) 0 / R₁, (cylMap R₁ (p, z)) 1 / R₁] = p := by
              ext i; fin_cases i <;> simp [cylMap, mul_div_cancel_left₀ _ hR₁.ne']
            dsimp only
            have hcyl_z : (cylMap R₁ (p, z)) 2 = z := rfl
            rw [hcyl_p, hcyl_z]
            ring
          rwa [hcongr]
      filter_upwards [haxial_mem.coeFn_toLp,
        Lp.coeFn_zero ℝ 2 (volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))))] with
        p hp1 hp2
      rw [← hp1, hlp_zero, hp2]
    have haxial_all : ∀ᵐ p ∂volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
        ∀ n : ℕ, 1 ≤ n → axialCoeff n p = 0 := by
      rw [ae_all_iff]
      intro n
      by_cases hn : 1 ≤ n
      · filter_upwards [haxial_orth n hn] with p hp _
        exact hp
      · exact Eventually.of_forall fun _ h ↦ absurd h hn
    have hslice_zero : ∀ᵐ p ∂volume.restrict (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
        (fun z : ℝ ↦ g (cylMap R₁ (p, z))) =ᵐ[volume.restrict (Ioo (-L / 2) (L / 2))] 0 := by
      filter_upwards [hslice_mem, haxial_all] with p hp_mem hp_ax
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine ae_eq_zero_of_forall_integral_mul_sin_eq_zero (hp_mem.integrable one_le_two)
        fun n hn ↦ ?_
      have hax := hp_ax n hn
      rw [intervalIntegral.integral_of_le (by linarith : -L / 2 ≤ L / 2),
        integral_Ioc_eq_integral_Ioo]
      have harg_eq : ∀ z : ℝ,
          g (cylMap R₁ (p, z)) * Real.sin ((n : ℝ) * π * (z - -L / 2) / (L / 2 - -L / 2)) =
          g (cylMap R₁ (p, z)) * Real.sin ((n : ℝ) * π * (z + L / 2) / L) := fun z ↦ by
        congr 2; field_simp [hL.ne']; ring
      simp_rw [harg_eq]
      exact hax
    have hsq_zero : ∫ x in (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3))), g x ^ 2 = 0 := by
      rw [setIntegral_openCylinder_eq_prod hR₁ hg_sq_int]
      have hint_p0 : ∫ p in (openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
          ∫ z in Ioo (-L / 2) (L / 2), g (cylMap R₁ (p, z)) ^ 2 = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hslice_zero] with p hp_z
        rw [Pi.zero_apply]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hp_z] with z hz
        simp [hz]
      rw [hint_p0, mul_zero]
    have hval_zero : W1p.value (u : W1p volume (openCylinder R₁ L) 2) = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : (fun x ↦ inner ℝ (g x) (g x))
          =ᵐ[volume.restrict (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3)))]
          fun x ↦ g x ^ 2 := by
        filter_upwards with x
        rw [RCLike.inner_apply, conj_trivial, sq]
      rw [integral_congr_ae hae, hsq_zero]
    have hval0 : W1p.value ((0 : W1p0 volume (openCylinder R₁ L) 2) :
        W1p volume (openCylinder R₁ L) 2) = 0 := by
      rw [← W1p0.valueL_apply, map_zero]
    exact hu0 (Subtype.ext (W1p.ext_value (hval_zero.trans hval0.symm)))
  · rintro ⟨n, m, k, hn, hm, rfl⟩
    exact isDirichletEigenvalue_laplacian_openCylinder hR₁ hL hn hm k

/-- **Least Dirichlet eigenvalue on the right circular cylinder.** For $R_1 > 0$ and $L > 0$,
$(\pi / L)^2 + (j_{0, 1} / R_1)^2$ is the least Dirichlet eigenvalue of $-\Delta$ on
`CylinderSpectrum.openCylinder R₁ L`. -/
theorem isLeast_isDirichletEigenvalue_laplacian_openCylinder {R₁ L : ℝ} (hR₁ : 0 < R₁)
    (hL : 0 < L) :
    IsLeast {kappa | IsDirichletEigenvalue volume (openCylinder R₁ L) (fun _ ↦ 1) 0 0 kappa}
      ((π / L) ^ 2 + (Real.besselJNatZero 0 1 / R₁) ^ 2) := by
  refine ⟨?_, fun kappa hkappa ↦ ?_⟩
  · simpa using isDirichletEigenvalue_laplacian_openCylinder hR₁ hL (n := 1) (m := 1)
      le_rfl le_rfl 0
  · obtain ⟨n, m, k, hn, hm, rfl⟩ :=
      (isDirichletEigenvalue_laplacian_openCylinder_iff hR₁ hL).mp hkappa
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have h1 : π / L ≤ (n : ℝ) * π / L :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_left Real.pi_pos.le hn1) hL.le
    have h2 : Real.besselJNatZero 0 1 / R₁ ≤ Real.besselJNatZero k m / R₁ :=
      div_le_div_of_nonneg_right (besselJNatZero_zero_one_le k hm) hR₁.le
    exact add_le_add (pow_le_pow_left₀ (by positivity) h1 2)
      (pow_le_pow_left₀ (div_nonneg (Real.besselJNatZero_pos 0 le_rfl).le hR₁.le) h2 2)

/-- **First Dirichlet eigenvalue on the right circular cylinder.** For $R_1 > 0$ and $L > 0$,
`firstDirichletEigenvalue hcoeff hcoercive = (π / L)^2 + (j_{0, 1} / R_1)^2`. -/
theorem firstDirichletEigenvalue_laplacian_openCylinder {R₁ L : ℝ} (hR₁ : 0 < R₁) (hL : 0 < L)
    (hcoeff : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x)
        ((0 : EuclideanSpace ℝ (Fin 3) → ℝ) x)) ⊤
        (volume.restrict (openCylinder R₁ L : Set (EuclideanSpace ℝ (Fin 3)))))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) :
    firstDirichletEigenvalue hcoeff hcoercive =
      (π / L) ^ 2 + (Real.besselJNatZero 0 1 / R₁) ^ 2 :=
  le_antisymm
    (firstDirichletEigenvalue_le hcoeff hcoercive
      (isLeast_isDirichletEigenvalue_laplacian_openCylinder hR₁ hL).1)
    ((isLeast_isDirichletEigenvalue_laplacian_openCylinder hR₁ hL).2
      (isDirichletEigenvalue_first hcoeff hcoercive (isBounded_openCylinder R₁ L)
        (fun _ _ ↦ energyFormH1_comm_of_isSymm_ae (ae_of_all _ fun _ ↦ Matrix.isSymm_one) _ _)
        (openCylinder_nonempty hR₁ hL)))

end CylinderDirichletSpectrum

end CylinderSpectrum

end
