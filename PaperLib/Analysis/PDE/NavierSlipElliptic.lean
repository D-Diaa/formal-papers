/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.DivCurlGaffney
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# 3D Navier-Slip Boundary Vector Calculus and Corrected Material-Derivative Bounds

Reusable three-dimensional Navier-slip boundary geometry, pointwise vector-calculus identities, and
corrected material-derivative Sobolev and div–curl estimates on bounded domains
$\Omega \subset \mathbb{R}^3$.

## Main declarations

- Domain & boundary conditions: `exists_bogovskii_sobolevH10Vec`, `exists_grad_hess_normal_bound`,
  `SatisfiesNavierSlipBoundary`, `satisfiesNavierSlipBoundary_iff`.
- Pointwise 3D calculus: `tangentialPerp`, `tangentialPerp_apply`, `norm_tangentialPerp_le`,
  `tangentialPerp_cross_normal_eq`, `inner_crossVec3_cyclic`,
  `inner_cross_normal_eq_zero_of_cross_normal_eq_zero`,
  `convective_normal_eq_neg_inner_convective_normal`, `corrected_material_normal_eq_zero`,
  `hasDerivAt_inner_mulVec_symm`, `spatialDiv_directionalConvection_self`,
  `inner_spatialCurl_spatialCurl_eq_div_cross_add`,
  `abs_spatialDiv_le_sqrt_three_norm_gradMatrix`, `abs_spatialDiv_le_three_norm_fderiv`,
  `norm_spatialCurl_le_sqrt_two_norm_gradMatrix`, `norm_spatialCurl_le_sqrt_six_norm_fderiv`.
- Corrected material-derivative bounds: `materialBoundaryCorrection`,
  `materialBoundaryCorrection_apply`, `correctedMaterialField`, `correctedMaterialField_apply`,
  `correctedMaterialField_normal_eq_zero`, `norm_materialBoundaryCorrection_le`,
  `differentiableAt_and_norm_fderiv_materialBoundaryCorrection_le`,
  `material_l6_bound_of_normal_trace`, `material_grad_l2_bound_of_corrected_divcurl`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

namespace PaperLib.Analysis.PDE

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section NavierSlipDomain

/-- Every nonempty bounded simply connected Lipschitz domain $\Omega \subset \mathbb{R}^d$
($d > 0$) admits a bounded Bogovskiĭ divergence right-inverse from $L^2_0(\Omega)$ into
$H^1_0(\Omega; \mathbb{R}^d)$ with constant $C > 0$. -/
theorem exists_bogovskii_sobolevH10Vec {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [SimplyConnectedSpace (Ω : Set (EuclideanSpace ℝ (Fin d)))] :
    ∃ C : ℝ, 0 < C ∧ HasBogovskiiDivRightInverse (l2ZeroMeanSubmodule Ω)
      (sobolevDivH10L (Ω := Ω)) (sobolevGradL.comp sobolevH10VecInclL) C := by
  obtain ⟨C, hB⟩ := hasBogovskiiDivRightInverse_sobolevH10Vec hd hΩ
    (isConnected_iff_connectedSpace.mpr inferInstance)
  exact ⟨C, hB.pos, hB⟩

/-- Uniform $C^2$ bound on a vector field $n$, $Dn$, and $D^2 n$ over $\overline{\Omega}$
whenever $\Omega \subset E$ is bounded and $n$ is $C^2$ on an open neighborhood of
$\overline{\Omega}$. -/
theorem exists_grad_hess_normal_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {Ω U : Set E} {n : E → E}
    (hΩ : Bornology.IsBounded Ω) (hU_open : IsOpen U) (hΩU : closure Ω ⊆ U)
    (hn : ContDiffOn ℝ 2 n U) :
    ∃ M_n : ℝ, 0 ≤ M_n ∧ ∀ x ∈ closure Ω,
      ‖n x‖ ≤ M_n ∧ ‖fderiv ℝ n x‖ ≤ M_n ∧ ‖fderiv ℝ (fderiv ℝ n) x‖ ≤ M_n := by
  have hK : IsCompact (closure Ω) := hΩ.isCompact_closure
  have hcd_at : ∀ x ∈ U, ContDiffAt ℝ 2 n x := fun x hx ↦ hn.contDiffAt (hU_open.mem_nhds hx)
  have hc0 : ContinuousOn n (closure Ω) := hn.continuousOn.mono hΩU
  have hc1 : ContinuousOn (fderiv ℝ n) (closure Ω) := fun x hx ↦
    ((hcd_at x (hΩU hx)).fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn (fderiv ℝ (fderiv ℝ n)) (closure Ω) := fun x hx ↦
    (((hcd_at x (hΩU hx)).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hc0
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn hc1
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn hc2
  exact ⟨max 0 (max B₀ (max B₁ B₂)), le_max_left _ _, fun x hx ↦
    ⟨(hB₀ x hx).trans ((le_max_left _ _).trans (le_max_right _ _)),
     (hB₁ x hx).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
     (hB₂ x hx).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩⟩

/-- Complete Navier-slip (vorticity-slip) boundary condition on $\partial\Omega$:
$\langle u(x), n(x) \rangle = 0$ and $\mathrm{curl}\,u(x) \times n(x) = 0$ on $\partial\Omega$. -/
@[expose]
def SatisfiesNavierSlipBoundary (Ω : Opens ℝ³) (n u : ℝ³ → ℝ³) : Prop :=
  (∀ x ∈ frontier (Ω : Set ℝ³), ⟪u x, n x⟫_ℝ = 0) ∧
    (∀ x ∈ frontier (Ω : Set ℝ³), crossVec3 (spatialCurl u x) (n x) = 0)

theorem satisfiesNavierSlipBoundary_iff (Ω : Opens ℝ³) (n u : ℝ³ → ℝ³) :
    SatisfiesNavierSlipBoundary Ω n u ↔ (∀ x ∈ frontier (Ω : Set ℝ³), ⟪u x, n x⟫_ℝ = 0) ∧
      ∀ x ∈ frontier (Ω : Set ℝ³), crossVec3 (spatialCurl u x) (n x) = 0 := Iff.rfl

end NavierSlipDomain

section PointwiseNavierSlipCalculus

private lemma euclidean3_ext {u v : ℝ³} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by ext i; fin_cases i <;> assumption

/-- Auxiliary rotated tangential vector $u^\perp := -u \times n$ in $\mathbb{R}^3$. -/
@[expose]
def tangentialPerp (u n : ℝ³) : ℝ³ := -crossVec3 u n

@[simp]
theorem tangentialPerp_apply (u n : ℝ³) : tangentialPerp u n = -crossVec3 u n := rfl

/-- Norm bound $\|u^\perp\| \le \|u\|\,\|n\|$ for $u^\perp = -u \times n$ in $\mathbb{R}^3$. -/
theorem norm_tangentialPerp_le (u n : ℝ³) : ‖tangentialPerp u n‖ ≤ ‖u‖ * ‖n‖ :=
  (norm_neg _).trans_le (norm_crossVec3_le u n)

/-- Tangential double cross-product recovery $u^\perp \times n = u$ whenever $\|n\| = 1$ and
$\langle u, n \rangle = 0$ in $\mathbb{R}^3$. -/
theorem tangentialPerp_cross_normal_eq {u n : ℝ³} (hn : ‖n‖ = 1) (hun : ⟪u, n⟫_ℝ = 0) :
    crossVec3 (tangentialPerp u n) n = u := by
  have hn2 : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hn; rw [PiLp.norm_sq_eq_of_L2] at h
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h
  have hdot : u 0 * n 0 + u 1 * n 1 + u 2 * n 2 = 0 := by
    rw [PiLp.inner_apply] at hun; simpa [Fin.sum_univ_three, RCLike.inner_apply, mul_comm] using hun
  apply euclidean3_ext <;> simp only [tangentialPerp_apply, crossVec3_apply_zero,
    crossVec3_apply_one, crossVec3_apply_two, PiLp.neg_apply]
  · linear_combination u 0 * hn2 - n 0 * hdot
  · linear_combination u 1 * hn2 - n 1 * hdot
  · linear_combination u 2 * hn2 - n 2 * hdot

/-- Cyclic invariance $\langle u \times v, n \rangle = \langle n \times u, v \rangle$ in
$\mathbb{R}^3$. -/
theorem inner_crossVec3_cyclic (u v n : ℝ³) :
    ⟪crossVec3 u v, n⟫_ℝ = ⟪crossVec3 n u, v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two]; ring

/-- If $w \times n = 0$ in $\mathbb{R}^3$, then $\langle w \times v, n \rangle = 0$ for all
$v \in \mathbb{R}^3$. -/
theorem inner_cross_normal_eq_zero_of_cross_normal_eq_zero {w v n : ℝ³}
    (hwn : crossVec3 w n = 0) :
    ⟪crossVec3 w v, n⟫_ℝ = 0 := by
  rw [inner_crossVec3_cyclic, crossVec3_comm n w, hwn, neg_zero, inner_zero_left]

/-- Impermeability convection identity: if $u, n : \mathbb{R}^3 \to \mathbb{R}^3$ are
differentiable at $x$ and $D_x\langle u, n \rangle(u(x)) = 0$, then
$\langle (u \cdot \nabla) u(x), n(x) \rangle = -\langle u(x), (u \cdot \nabla) n(x) \rangle$. -/
theorem convective_normal_eq_neg_inner_convective_normal {u n : ℝ³ → ℝ³} {x : ℝ³}
    (hu : DifferentiableAt ℝ u x) (hn : DifferentiableAt ℝ n x)
    (htang : fderiv ℝ (fun y ↦ ⟪u y, n y⟫_ℝ) x (u x) = 0) :
    ⟪directionalConvection u u x, n x⟫_ℝ =
      -⟪u x, directionalConvection u n x⟫_ℝ := by
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin 3, u y i * n y i)
      (∑ i : Fin 3, (u x i • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ n x)) +
        n x i • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ u x)))) x :=
    HasFDerivAt.fun_sum fun i _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hu.hasFDerivAt).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hn.hasFDerivAt)
  have heq : (fun y ↦ ⟪u y, n y⟫_ℝ) = fun y ↦ ∑ i : Fin 3, u y i * n y i := by
    ext y; simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  rw [heq, hsum.fderiv] at htang
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
    smul_eq_mul, Fin.sum_univ_three] at htang
  rw [directionalConvection_apply, directionalConvection_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]; linarith

/-- Pointwise cancellation of the normal component: if $\|n\| = 1$, $\langle u, n \rangle = 0$,
and $\langle \dot{u}, n \rangle = -\langle u, q \rangle$, then
$\langle \dot{u} + q \times u^\perp, n \rangle = 0$. -/
theorem corrected_material_normal_eq_zero {udot u q n : ℝ³}
    (hn : ‖n‖ = 1) (hun : ⟪u, n⟫_ℝ = 0) (hudot : ⟪udot, n⟫_ℝ = -⟪u, q⟫_ℝ) :
    ⟪udot + crossVec3 q (tangentialPerp u n), n⟫_ℝ = 0 := by
  rw [inner_add_left, hudot, crossVec3_comm q (tangentialPerp u n), inner_neg_left,
    inner_crossVec3_cyclic, crossVec3_comm n (tangentialPerp u n), inner_neg_left,
    neg_neg, tangentialPerp_cross_normal_eq hn hun]; linarith

/-- Time derivative of $\langle u(s), A u(s) \rangle$ on $\mathbb{R}^3$ for any $3 \times 3$ real
matrix $A$: $\frac{d}{ds}\big|_{s=t}\langle u(s), A u(s) \rangle =
\langle u'(t), (A + A^{\mathsf{T}}) u(t) \rangle$. -/
theorem hasDerivAt_inner_mulVec_symm {u u' : ℝ → ℝ³} {t : ℝ}
    (hu : HasDerivAt u (u' t) t) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun s ↦ ⟪u s, WithLp.toLp 2 (A.mulVec (WithLp.ofLp (u s)))⟫_ℝ)
      ⟪u' t, WithLp.toLp 2 ((A + Aᵀ).mulVec (WithLp.ofLp (u t)))⟫_ℝ t := by
  have hc : ∀ i : Fin 3, HasDerivAt (fun s ↦ u s i) (u' t i) t := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hu
  have hsum : HasDerivAt (fun s ↦ ∑ i : Fin 3, ∑ j : Fin 3, A i j * (u s i * u s j))
      (∑ i : Fin 3, ∑ j : Fin 3, A i j * (u' t i * u t j + u t i * u' t j)) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ((hc i).mul (hc j)).const_mul (A i j)
  have heq : (fun s ↦ ⟪u s, WithLp.toLp 2 (A.mulVec (WithLp.ofLp (u s)))⟫_ℝ) =
      fun s ↦ ∑ i : Fin 3, ∑ j : Fin 3, A i j * (u s i * u s j) := by
    ext s; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three]; ring
  rw [heq]; refine hsum.congr_deriv ?_
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.add_mulVec,
    Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]; ring

/-- Self-convection divergence for $u : \mathbb{R}^3 \to \mathbb{R}^3$ of class $C^2$ at $x$:
$\mathrm{div}((u \cdot \nabla) u)(x) = \langle u(x), \nabla(\mathrm{div}\,u)(x) \rangle
+ \sum_{i,j} (\partial_i u_j)(x)\,(\partial_j u_i)(x)$. -/
theorem spatialDiv_directionalConvection_self {u : ℝ³ → ℝ³} {x : ℝ³} (hu : ContDiffAt ℝ 2 u x) :
    spatialDiv (directionalConvection u u) x =
      ⟪u x, spatialGrad (spatialDiv u) x⟫_ℝ +
        ∑ i : Fin 3, ∑ j : Fin 3, gradMatrix u x j i * gradMatrix u x i j := by
  have hu1 : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hcoord : ∀ k : Fin 3, ContDiffAt ℝ 2 (fun y ↦ u y k) x := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp x hu
  have hdiff_coord : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ u y k) x := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp x hu1
  have hdu : ∀ a b : Fin 3, DifferentiableAt ℝ (partialDeriv a (fun y ↦ u y b)) x :=
    fun a b ↦ (ContDiffAt.partialDeriv (hcoord b) (m := 1) (by norm_num) a).differentiableAt
      (by norm_num)
  have hne : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
    (hu.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hterm : ∀ i : Fin 3,
      partialDeriv i (fun y ↦ directionalConvection u u y i) x =
        ∑ j : Fin 3, (partialDeriv i (fun y ↦ u y j) x * partialDeriv j (fun y ↦ u y i) x +
          u x j * partialDeriv j (partialDeriv i (fun y ↦ u y i)) x) := by
    intro i
    have heq : (fun y ↦ directionalConvection u u y i) =ᶠ[𝓝 x]
        fun y ↦ ∑ j : Fin 3, u y j * partialDeriv j (fun z ↦ u z i) y :=
      hne.mono fun y hy ↦ directionalConvection_apply_coord hy i
    rw [partialDeriv_congr_nhds i heq,
      partialDeriv_sum (f := fun j y ↦ u y j * partialDeriv j (fun z ↦ u z i) y)
        Finset.univ i fun j _ ↦ (hdiff_coord j).mul (hdu j i)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [partialDeriv_fun_mul i (hdiff_coord j) (hdu j i), partialDeriv_comm (hcoord i) i j]
  have hgrad_div : ∀ j : Fin 3,
      partialDeriv j (spatialDiv u) x =
        ∑ i : Fin 3, partialDeriv j (partialDeriv i (fun y ↦ u y i)) x :=
    fun j ↦ partialDeriv_sum Finset.univ j fun i _ ↦ hdu i i
  rw [spatialDiv_apply]
  simp_rw [hterm, Finset.sum_add_distrib, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    spatialGrad_apply, hgrad_div, gradMatrix_apply]
  simp only [Fin.sum_univ_three]; ring

/-- Pointwise curl–curl divergence identity: for $u : \mathbb{R}^3 \to \mathbb{R}^3$ of class
$C^2$ at $x$ and $v : \mathbb{R}^3 \to \mathbb{R}^3$ differentiable at $x$,
$\langle v(x), \mathrm{curl}(\mathrm{curl}\,u)(x) \rangle =
\mathrm{div}(\mathrm{curl}\,u \times v)(x) + \langle \mathrm{curl}\,u(x), \mathrm{curl}\,v(x)
\rangle$. -/
theorem inner_spatialCurl_spatialCurl_eq_div_cross_add {u v : ℝ³ → ℝ³} {x : ℝ³}
    (hu : ContDiffAt ℝ 2 u x) (hv : DifferentiableAt ℝ v x) :
    ⟪v x, spatialCurl (spatialCurl u) x⟫_ℝ =
      spatialDiv (fun y ↦ crossVec3 (spatialCurl u y) (v y)) x +
        ⟪spatialCurl u x, spatialCurl v x⟫_ℝ := by
  have hcu : ∀ a b : Fin 3, DifferentiableAt ℝ (partialDeriv a (fun y ↦ u y b)) x :=
    fun a b ↦ (ContDiffAt.partialDeriv
      ((EuclideanSpace.proj (𝕜 := ℝ) b).contDiff.contDiffAt.comp x hu)
      (m := 1) (by norm_num) a).differentiableAt (by norm_num)
  have hdv : ∀ a : Fin 3, DifferentiableAt ℝ (fun y ↦ v y a) x := fun a ↦
    (EuclideanSpace.proj (𝕜 := ℝ) a).differentiableAt.comp x hv
  let w : ℝ³ → ℝ³ := spatialCurl u
  have hcw : ∀ a : Fin 3, DifferentiableAt ℝ (fun y ↦ w y a) x := fun a ↦ by
    fin_cases a
    exacts [(hcu 1 2).sub (hcu 2 1), (hcu 2 0).sub (hcu 0 2), (hcu 0 1).sub (hcu 1 0)]
  have hsub : ∀ k a b c d : Fin 3,
      partialDeriv k (fun y ↦ w y a * v y b - w y c * v y d) x =
        (partialDeriv k (fun y ↦ w y a) x * v x b +
          w x a * partialDeriv k (fun y ↦ v y b) x) -
        (partialDeriv k (fun y ↦ w y c) x * v x d +
          w x c * partialDeriv k (fun y ↦ v y d) x) := fun k a b c d ↦ by
    have h1 : DifferentiableAt ℝ (fun y ↦ w y a * v y b) x := (hcw a).mul (hdv b)
    have h2 : DifferentiableAt ℝ (fun y ↦ w y c * v y d) x := (hcw c).mul (hdv d)
    rw [partialDeriv_sub k h1 h2, partialDeriv_fun_mul k (hcw a) (hdv b),
      partialDeriv_fun_mul k (hcw c) (hdv d)]
  change ⟪v x, spatialCurl w x⟫_ℝ =
    spatialDiv (fun y ↦ crossVec3 (w y) (v y)) x + ⟪w x, spatialCurl v x⟫_ℝ
  rw [spatialDiv_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    spatialCurl_apply_zero, spatialCurl_apply_one, spatialCurl_apply_two, crossVec3_apply_zero,
    crossVec3_apply_one, crossVec3_apply_two, hsub 0 1 2 2 1, hsub 1 2 0 0 2, hsub 2 0 1 1 0]
  ring

private lemma norm_gradMatrix_sq_le_three_norm_fderiv_sq {v : ℝ³ → ℝ³} {x : ℝ³}
    (hv : DifferentiableAt ℝ v x) :
    ‖gradMatrix v x‖ ^ 2 ≤ 3 * ‖fderiv ℝ v x‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_col_norm_sq]
  have hcol : ∀ j : Fin 3,
      (WithLp.toLp 2 fun i : Fin 3 ↦ gradMatrix v x i j) =
        fderiv ℝ v x (EuclideanSpace.single j 1) := fun j ↦ by
    ext i; simp [gradMatrix_apply, partialDeriv_proj j i hv, partialDeriv_apply]
  calc ∑ j : Fin 3, ‖WithLp.toLp 2 fun i : Fin 3 ↦ gradMatrix v x i j‖ ^ 2
      = ∑ j : Fin 3, ‖fderiv ℝ v x (EuclideanSpace.single j 1)‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hcol j]
    _ ≤ ∑ _j : Fin 3, ‖fderiv ℝ v x‖ ^ 2 := Finset.sum_le_sum fun j _ ↦
        pow_le_pow_left₀ (norm_nonneg _)
          (((fderiv ℝ v x).le_opNorm (EuclideanSpace.single j 1)).trans_eq (by simp)) 2
    _ = 3 * ‖fderiv ℝ v x‖ ^ 2 := by simp

/-- Sharp Frobenius-norm divergence bound $|\mathrm{div}\,v(x)| \le
\sqrt{3}\,\|\nabla v(x)\|_{\mathrm{F}}$ for any $v : \mathbb{R}^3 \to \mathbb{R}^3$. -/
theorem abs_spatialDiv_le_sqrt_three_norm_gradMatrix (v : ℝ³ → ℝ³) (x : ℝ³) :
    |spatialDiv v x| ≤ Real.sqrt 3 * ‖gradMatrix v x‖ := by
  let d : Fin 3 → Fin 3 → ℝ := fun j i ↦ partialDeriv j (fun y ↦ v y i) x
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num), frobenius_norm_sq_eq_sum_sq, spatialDiv_apply]
  simp only [Fin.sum_univ_three, gradMatrix_apply]
  nlinarith [sq_nonneg (d 0 0 - d 1 1), sq_nonneg (d 1 1 - d 2 2), sq_nonneg (d 2 2 - d 0 0),
    sq_nonneg (d 1 0), sq_nonneg (d 2 0), sq_nonneg (d 0 1), sq_nonneg (d 2 1),
    sq_nonneg (d 0 2), sq_nonneg (d 1 2)]

/-- Sharp operator-norm divergence bound $|\mathrm{div}\,v(x)| \le 3\,\|Dv(x)\|$ for any
$v : \mathbb{R}^3 \to \mathbb{R}^3$ differentiable at $x$. -/
theorem abs_spatialDiv_le_three_norm_fderiv {v : ℝ³ → ℝ³} {x : ℝ³} (hv : DifferentiableAt ℝ v x) :
    |spatialDiv v x| ≤ 3 * ‖fderiv ℝ v x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs, mul_pow]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_spatialDiv_le_sqrt_three_norm_gradMatrix v x) 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num)] at h1
  nlinarith [norm_gradMatrix_sq_le_three_norm_fderiv_sq hv]

/-- Sharp Frobenius-norm curl bound $\|\mathrm{curl}\,v(x)\| \le
\sqrt{2}\,\|\nabla v(x)\|_{\mathrm{F}}$ for any $v : \mathbb{R}^3 \to \mathbb{R}^3$. -/
theorem norm_spatialCurl_le_sqrt_two_norm_gradMatrix (v : ℝ³ → ℝ³) (x : ℝ³) :
    ‖spatialCurl v x‖ ≤ Real.sqrt 2 * ‖gradMatrix v x‖ := by
  let d : Fin 3 → Fin 3 → ℝ := fun j i ↦ partialDeriv j (fun y ↦ v y i) x
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num), PiLp.norm_sq_eq_of_L2, frobenius_norm_sq_eq_sum_sq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, spatialCurl_apply_zero,
    spatialCurl_apply_one, spatialCurl_apply_two, gradMatrix_apply]
  nlinarith [sq_nonneg (d 1 2 + d 2 1), sq_nonneg (d 2 0 + d 0 2), sq_nonneg (d 0 1 + d 1 0),
    sq_nonneg (d 0 0), sq_nonneg (d 1 1), sq_nonneg (d 2 2)]

/-- Pointwise operator-norm curl bound $\|\mathrm{curl}\,v(x)\| \le \sqrt{6}\,\|Dv(x)\|$ for any
$v : \mathbb{R}^3 \to \mathbb{R}^3$ differentiable at $x$. -/
theorem norm_spatialCurl_le_sqrt_six_norm_fderiv {v : ℝ³ → ℝ³} {x : ℝ³}
    (hv : DifferentiableAt ℝ v x) :
    ‖spatialCurl v x‖ ≤ Real.sqrt 6 * ‖fderiv ℝ v x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_spatialCurl_le_sqrt_two_norm_gradMatrix v x) 2
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at h1
  nlinarith [norm_gradMatrix_sq_le_three_norm_fderiv_sq hv]

end PointwiseNavierSlipCalculus

section CorrectedMaterialEstimates

/-- Boundary normal-trace correction
$\Phi_{n,u}(x) := ((u \cdot \nabla) n)(x) \times u(x)^\perp$. -/
@[expose]
def materialBoundaryCorrection (n u : ℝ³ → ℝ³) (x : ℝ³) : ℝ³ :=
  crossVec3 (directionalConvection u n x) (tangentialPerp (u x) (n x))

theorem materialBoundaryCorrection_apply (n u : ℝ³ → ℝ³) (x : ℝ³) :
    materialBoundaryCorrection n u x =
      crossVec3 (directionalConvection u n x) (tangentialPerp (u x) (n x)) := rfl

/-- Corrected material-derivative field $w(x) := \dot{u}(x) + \Phi_{n,u}(x)$. -/
@[expose]
def correctedMaterialField (n u udot : ℝ³ → ℝ³) (x : ℝ³) : ℝ³ :=
  udot x + materialBoundaryCorrection n u x

theorem correctedMaterialField_apply (n u udot : ℝ³ → ℝ³) (x : ℝ³) :
    correctedMaterialField n u udot x = udot x + materialBoundaryCorrection n u x := rfl

/-- On $\partial\Omega$ with outward unit normal $n$, if $\langle u(x), n(x) \rangle = 0$ and
$\langle \dot{u}(x), n(x) \rangle = -\langle u(x), (u \cdot \nabla) n(x) \rangle$, then
$\langle w(x), n(x) \rangle = 0$. -/
theorem correctedMaterialField_normal_eq_zero {Ω : Opens ℝ³} {n u udot : ℝ³ → ℝ³} {x : ℝ³}
    (hn : IsBoundaryOutwardNormal (Ω : Set ℝ³) n) (hx : x ∈ frontier (Ω : Set ℝ³))
    (hun : ⟪u x, n x⟫_ℝ = 0)
    (hudot : ⟪udot x, n x⟫_ℝ = -⟪u x, directionalConvection u n x⟫_ℝ) :
    ⟪correctedMaterialField n u udot x, n x⟫_ℝ = 0 := by
  rw [correctedMaterialField_apply, materialBoundaryCorrection_apply]
  exact corrected_material_normal_eq_zero ((isBoundaryOutwardNormal_iff.mp hn).1 x hx) hun hudot

/-- Pointwise quadratic bound $\|\Phi_{n,u}(x)\| \le M_n^2 \|u(x)\|^2$ whenever $\|n(x)\| \le M_n$
and $\|Dn(x)\| \le M_n$ ($M_n \ge 0$). -/
theorem norm_materialBoundaryCorrection_le {n u : ℝ³ → ℝ³} {x : ℝ³} {M_n : ℝ}
    (hMn : 0 ≤ M_n) (hn0 : ‖n x‖ ≤ M_n) (hn1 : ‖fderiv ℝ n x‖ ≤ M_n) :
    ‖materialBoundaryCorrection n u x‖ ≤ M_n ^ 2 * ‖u x‖ ^ 2 := by
  rw [materialBoundaryCorrection_apply]
  have hconv : ‖directionalConvection u n x‖ ≤ M_n * ‖u x‖ :=
    ((fderiv ℝ n x).le_opNorm (u x)).trans (mul_le_mul_of_nonneg_right hn1 (norm_nonneg (u x)))
  have hperp : ‖tangentialPerp (u x) (n x)‖ ≤ M_n * ‖u x‖ :=
    (norm_tangentialPerp_le (u x) (n x)).trans
      ((mul_le_mul_of_nonneg_left hn0 (norm_nonneg (u x))).trans_eq (mul_comm _ _))
  exact (norm_crossVec3_le _ _).trans
    ((mul_le_mul hconv hperp (norm_nonneg _) (mul_nonneg hMn (norm_nonneg _))).trans_eq (by ring))

private def crossBilinL : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.mkContinuous₂
    { toFun := fun a ↦
        { toFun := fun b ↦ crossVec3 a b
          map_add' := fun b₁ b₂ ↦ crossVec3_add_right a b₁ b₂
          map_smul' := fun c b ↦ by simpa using crossVec3_smul_right c a b }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ crossVec3_add_left a₁ a₂ b
      map_smul' := fun c a ↦ LinearMap.ext fun b ↦ by
        simpa using crossVec3_smul_left c a b }
    1 (fun a b ↦ by simpa [one_mul] using norm_crossVec3_le a b)

private lemma crossBilinL_apply (a b : ℝ³) : crossBilinL a b = crossVec3 a b := rfl

private lemma differentiableAt_and_norm_fderiv_crossVec3_le {f g : ℝ³ → ℝ³} {x : ℝ³}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y ↦ crossVec3 (f y) (g y)) x ∧
      ‖fderiv ℝ (fun y ↦ crossVec3 (f y) (g y)) x‖ ≤
        ‖f x‖ * ‖fderiv ℝ g x‖ + ‖fderiv ℝ f x‖ * ‖g x‖ := by
  have hd : HasFDerivAt (fun y ↦ crossBilinL (f y) (g y))
      (crossBilinL.precompR ℝ³ (f x) (fderiv ℝ g x) +
        crossBilinL.precompL ℝ³ (fderiv ℝ f x) (g x)) x :=
    crossBilinL.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt
  refine ⟨hd.differentiableAt, ?_⟩
  rw [show (fun y ↦ crossVec3 (f y) (g y)) = fun y ↦ crossBilinL (f y) (g y) from rfl, hd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  simp only [add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    crossBilinL_apply]
  have h1 := (norm_add_le _ _).trans (add_le_add
    (norm_crossVec3_le (f x) (fderiv ℝ g x h))
    (norm_crossVec3_le (fderiv ℝ f x h) (g x)))
  have h2 := add_le_add (mul_le_mul_of_nonneg_left ((fderiv ℝ g x).le_opNorm h) (norm_nonneg (f x)))
    (mul_le_mul_of_nonneg_right ((fderiv ℝ f x).le_opNorm h) (norm_nonneg (g x)))
  exact (h1.trans h2).trans_eq (by ring)

/-- Differentiability and quadratic Fréchet-derivative bound for $\Phi_{n,u}$: when $u$ is
differentiable at $x$, $n$ is $C^2$ at $x$, and $\|n(x)\|, \|Dn(x)\|, \|D^2 n(x)\| \le M_n$
($M_n \ge 0$), $\Phi_{n,u}$ is differentiable at $x$ with
$\|D\Phi_{n,u}(x)\| \le 2 M_n^2 (\|u(x)\|\,\|Du(x)\| + \|u(x)\|^2)$. -/
theorem differentiableAt_and_norm_fderiv_materialBoundaryCorrection_le
    {n u : ℝ³ → ℝ³} {x : ℝ³} {M_n : ℝ} (hu : DifferentiableAt ℝ u x) (hn : ContDiffAt ℝ 2 n x)
    (hMn : 0 ≤ M_n) (hn0 : ‖n x‖ ≤ M_n) (hn1 : ‖fderiv ℝ n x‖ ≤ M_n)
    (hn2 : ‖fderiv ℝ (fderiv ℝ n) x‖ ≤ M_n) :
    DifferentiableAt ℝ (materialBoundaryCorrection n u) x ∧
      ‖fderiv ℝ (materialBoundaryCorrection n u) x‖ ≤
        2 * M_n ^ 2 * (‖u x‖ * ‖fderiv ℝ u x‖ + ‖u x‖ ^ 2) := by
  have hn_diff : DifferentiableAt ℝ n x := hn.differentiableAt (by norm_num)
  have hdn_diff : DifferentiableAt ℝ (fderiv ℝ n) x :=
    (hn.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hconv_fderiv_le : ‖fderiv ℝ (directionalConvection u n) x‖ ≤
      M_n * ‖fderiv ℝ u x‖ + M_n * ‖u x‖ := by
    change ‖fderiv ℝ (fun y ↦ fderiv ℝ n y (u y)) x‖ ≤ _
    rw [fderiv_clm_apply hdn_diff hu]
    refine (norm_add_le _ _).trans (add_le_add
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right hn1 (norm_nonneg _))) ?_)
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hMn (norm_nonneg _)) fun h ↦ ?_
    simp only [ContinuousLinearMap.flip_apply]
    exact (((fderiv ℝ (fderiv ℝ n) x h).le_opNorm (u x)).trans (mul_le_mul_of_nonneg_right
      (((fderiv ℝ (fderiv ℝ n) x).le_opNorm h).trans
        (mul_le_mul_of_nonneg_right hn2 (norm_nonneg h))) (norm_nonneg _))).trans_eq (by ring)
  obtain ⟨hcross_un_diff, hcross_un_le⟩ :=
    differentiableAt_and_norm_fderiv_crossVec3_le hu hn_diff
  have hperp_fderiv_le : ‖fderiv ℝ (fun y ↦ tangentialPerp (u y) (n y)) x‖ ≤
      M_n * ‖u x‖ + M_n * ‖fderiv ℝ u x‖ := by
    change ‖fderiv ℝ (fun y ↦ -(crossVec3 (u y) (n y))) x‖ ≤ _
    rw [fderiv_fun_neg, norm_neg]
    exact hcross_un_le.trans ((add_le_add (mul_le_mul_of_nonneg_left hn1 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hn0 (norm_nonneg _))).trans_eq (by ring))
  obtain ⟨hmbc_diff, hmbc_le⟩ :=
    differentiableAt_and_norm_fderiv_crossVec3_le (hdn_diff.clm_apply hu) hcross_un_diff.neg
  have hconv_norm : ‖directionalConvection u n x‖ ≤ M_n * ‖u x‖ :=
    ((fderiv ℝ n x).le_opNorm (u x)).trans (mul_le_mul_of_nonneg_right hn1 (norm_nonneg _))
  have hperp_norm : ‖tangentialPerp (u x) (n x)‖ ≤ M_n * ‖u x‖ :=
    (norm_tangentialPerp_le (u x) (n x)).trans
      ((mul_le_mul_of_nonneg_left hn0 (norm_nonneg _)).trans_eq (mul_comm _ _))
  exact ⟨hmbc_diff, hmbc_le.trans ((add_le_add
    (mul_le_mul hconv_norm hperp_fderiv_le (norm_nonneg _) (mul_nonneg hMn (norm_nonneg _)))
    (mul_le_mul hconv_fderiv_le hperp_norm (norm_nonneg _)
      (add_nonneg (mul_nonneg hMn (norm_nonneg _))
        (mul_nonneg hMn (norm_nonneg _))))).trans_eq (by ring))⟩

private lemma eLpNorm_toReal_le_of_ae_norm_le {X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : Measure X} {p : ℝ≥0∞}
    {f : X → E} {g : X → F} {c : ℝ} (hc : 0 ≤ c)
    (hf : AEStronglyMeasurable f μ) (hg : MemLp g p μ) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ c * ‖g x‖) :
    MemLp f p μ ∧ (eLpNorm f p μ).toReal ≤ c * (eLpNorm g p μ).toReal := by
  have hle : eLpNorm f p μ ≤ ENNReal.ofReal c * eLpNorm g p μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf h p
  have hfin : ENNReal.ofReal c * eLpNorm g p μ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top
  have hf_mem : MemLp f p μ := hle.trans_lt hfin
  have htr := (ENNReal.toReal_le_toReal hf_mem.eLpNorm_ne_top hfin.ne).mpr hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at htr
  exact ⟨hf_mem, htr⟩

private lemma eLpNorm_toReal_add_le {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : X → E}
    (hf : MemLp f p μ) (hg : MemLp g p μ) :
    (eLpNorm (fun x ↦ f x + g x) p μ).toReal ≤
      (eLpNorm f p μ).toReal + (eLpNorm g p μ).toReal := by
  have hfin := ENNReal.add_lt_top.mpr ⟨hf.eLpNorm_lt_top, hg.eLpNorm_lt_top⟩
  have htr := (ENNReal.toReal_le_toReal (hf.add hg).eLpNorm_ne_top hfin.ne).mpr (eLpNorm_add_le hp)
  rwa [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] at htr

private lemma eLpNorm_two_mul_le_four_four {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    MemLp (fun x ↦ f x * g x) 2 μ ∧
      (eLpNorm (fun x ↦ f x * g x) 2 μ).toReal ≤
        (eLpNorm f 4 μ).toReal * (eLpNorm g 4 μ).toReal := by
  let _ : ENNReal.HolderTriple 4 4 2 :=
    ⟨by rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
      ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
  have hmem : MemLp (fun x ↦ f x * g x) 2 μ :=
    hf.of_bilin (· * ·) 1 hg continuous_mul (.of_forall fun x ↦ by simp)
  have hle : eLpNorm (fun x ↦ f x * g x) 2 μ ≤ 1 * eLpNorm f 4 μ * eLpNorm g 4 μ :=
    eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 4) (q := 4) (r := 2) (· * ·) 1
      continuous_mul hf.aestronglyMeasurable hg.aestronglyMeasurable (.of_forall fun x ↦ by simp)
  rw [one_mul] at hle
  exact ⟨hmem, by simpa [ENNReal.toReal_mul] using (ENNReal.toReal_le_toReal hmem.eLpNorm_ne_top
    (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top)).mpr hle⟩

/-- Material-derivative $L^6(\Omega)$ Sobolev-trace bound: combining Sobolev embedding
$H^1(\Omega) \hookrightarrow L^6(\Omega)$, normal-trace Poincaré's inequality on $\Omega$,
$\langle \dot{u}, n \rangle = -\langle u, (u \cdot \nabla) n \rangle$ on $\partial\Omega$, and
$H^1(\Omega) \hookrightarrow L^4(\partial\Omega)$ yields
$\|\dot{u}\|_{L^6(\Omega)} \le C_S(1 + C_{Pn})\max(1, M_n C_{\mathrm{tr}}^2)
(\|\nabla \dot{u}\|_{L^2(\Omega)} + \|\nabla u\|_{L^2(\Omega)}^2)$. -/
theorem material_l6_bound_of_normal_trace
    {Ω : Opens ℝ³} {n u udot : ℝ³ → ℝ³} {C_S C_Pn M_n C_tr : ℝ}
    (hCS : 0 ≤ C_S) (hCPn : 0 ≤ C_Pn) (hMn : 0 ≤ M_n)
    (hudot_tr_meas : AEStronglyMeasurable (fun x ↦ ⟪udot x, n x⟫_ℝ)
      (euclideanSurfaceMeasure (Ω : Set ℝ³)))
    (hu_bdry4 : MemLp u 4 (euclideanSurfaceMeasure (Ω : Set ℝ³)))
    (hsobolev6 : (eLpNorm udot 6 (volume.restrict (Ω : Set ℝ³))).toReal ≤
      C_S * ((eLpNorm (fderiv ℝ udot) 2 (volume.restrict (Ω : Set ℝ³))).toReal +
        (eLpNorm udot 2 (volume.restrict (Ω : Set ℝ³))).toReal))
    (hpoinc_n : (eLpNorm udot 2 (volume.restrict (Ω : Set ℝ³))).toReal ≤
      C_Pn * ((eLpNorm (fderiv ℝ udot) 2 (volume.restrict (Ω : Set ℝ³))).toReal +
        (eLpNorm (fun x ↦ ⟪udot x, n x⟫_ℝ) 2 (euclideanSurfaceMeasure (Ω : Set ℝ³))).toReal))
    (hbdry_eq : ∀ x ∈ frontier (Ω : Set ℝ³),
      ⟪udot x, n x⟫_ℝ = -⟪u x, directionalConvection u n x⟫_ℝ)
    (hn_grad_bdry : ∀ x ∈ frontier (Ω : Set ℝ³), ‖fderiv ℝ n x‖ ≤ M_n)
    (htrace4 : (eLpNorm u 4 (euclideanSurfaceMeasure (Ω : Set ℝ³))).toReal ≤
      C_tr * (eLpNorm (fderiv ℝ u) 2 (volume.restrict (Ω : Set ℝ³))).toReal) :
    (eLpNorm udot 6 (volume.restrict (Ω : Set ℝ³))).toReal ≤
      (C_S * (1 + C_Pn) * max 1 (M_n * C_tr ^ 2)) *
        ((eLpNorm (fderiv ℝ udot) 2 (volume.restrict (Ω : Set ℝ³))).toReal +
          (eLpNorm (fderiv ℝ u) 2 (volume.restrict (Ω : Set ℝ³))).toReal ^ 2) := by
  set σ := euclideanSurfaceMeasure (Ω : Set ℝ³); set μΩ := volume.restrict (Ω : Set ℝ³)
  have hae_frontier : ∀ᵐ x ∂σ, x ∈ frontier (Ω : Set ℝ³) := by
    change ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set ℝ³), _
    rw [euclideanSurfaceMeasure_def]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  obtain ⟨hu_sq_mem, hu_sq_le⟩ := eLpNorm_two_mul_le_four_four hu_bdry4.norm hu_bdry4.norm
  have hae_bd : ∀ᵐ x ∂σ, ‖⟪udot x, n x⟫_ℝ‖ ≤ M_n * ‖‖u x‖ * ‖u x‖‖ := by
    filter_upwards [hae_frontier] with x hx
    rw [hbdry_eq x hx, Real.norm_eq_abs, abs_neg, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (((fderiv ℝ n x).le_opNorm (u x)).trans
        (mul_le_mul_of_nonneg_right (hn_grad_bdry x hx) (norm_nonneg _)))
        (norm_nonneg _)).trans_eq (by ring))
  obtain ⟨_, hbdry_l2⟩ := eLpNorm_toReal_le_of_ae_norm_le hMn hudot_tr_meas hu_sq_mem hae_bd
  have hbdry_quad : (eLpNorm (fun x ↦ ⟪udot x, n x⟫_ℝ) 2 σ).toReal ≤
      M_n * C_tr ^ 2 * (eLpNorm (fderiv ℝ u) 2 μΩ).toReal ^ 2 := by
    have h4 : (eLpNorm (fun x ↦ ‖u x‖ * ‖u x‖) 2 σ).toReal ≤ (eLpNorm u 4 σ).toReal ^ 2 := by
      simpa [eLpNorm_norm _ hu_bdry4.aestronglyMeasurable, sq] using hu_sq_le
    exact (hbdry_l2.trans (mul_le_mul_of_nonneg_left
      (h4.trans (pow_le_pow_left₀ ENNReal.toReal_nonneg htrace4 2)) hMn)).trans_eq (by ring)
  set G_udot := (eLpNorm (fderiv ℝ udot) 2 μΩ).toReal
  set G_u := (eLpNorm (fderiv ℝ u) 2 μΩ).toReal
  have hstep1 : (eLpNorm udot 2 μΩ).toReal ≤ C_Pn * (G_udot + M_n * C_tr ^ 2 * G_u ^ 2) :=
    hpoinc_n.trans (mul_le_mul_of_nonneg_left (by linarith) hCPn)
  have hsum_le : G_udot + (eLpNorm udot 2 μΩ).toReal ≤
      (1 + C_Pn) * G_udot + C_Pn * (M_n * C_tr ^ 2 * G_u ^ 2) := by linarith
  have hstep2 : (eLpNorm udot 6 μΩ).toReal ≤
      C_S * ((1 + C_Pn) * G_udot + C_Pn * (M_n * C_tr ^ 2 * G_u ^ 2)) :=
    hsobolev6.trans (mul_le_mul_of_nonneg_left hsum_le hCS)
  have h1a : 1 + C_Pn ≤ (1 + C_Pn) * max 1 (M_n * C_tr ^ 2) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (le_max_left 1 (M_n * C_tr ^ 2)) (by positivity)
  have h1 : (1 + C_Pn) * G_udot ≤ (1 + C_Pn) * max 1 (M_n * C_tr ^ 2) * G_udot :=
    mul_le_mul_of_nonneg_right h1a ENNReal.toReal_nonneg
  have h2a : C_Pn ≤ 1 + C_Pn := by linarith
  have h2 : C_Pn * (M_n * C_tr ^ 2 * G_u ^ 2) ≤
      (1 + C_Pn) * max 1 (M_n * C_tr ^ 2) * G_u ^ 2 := by
    have h2b : C_Pn * (M_n * C_tr ^ 2 * G_u ^ 2) ≤ (1 + C_Pn) * (M_n * C_tr ^ 2) * G_u ^ 2 :=
      (mul_le_mul_of_nonneg_right h2a (by positivity)).trans_eq (by ring)
    exact h2b.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right 1 _) (by positivity)) (sq_nonneg G_u))
  have hinner : (1 + C_Pn) * G_udot + C_Pn * (M_n * C_tr ^ 2 * G_u ^ 2) ≤
      (1 + C_Pn) * max 1 (M_n * C_tr ^ 2) * (G_udot + G_u ^ 2) := by linarith
  exact hstep2.trans ((mul_le_mul_of_nonneg_left hinner hCS).trans_eq (by ring))

/-- Material-derivative $L^2(\Omega)$ gradient bound via the corrected field
$w = \dot{u} + ((u \cdot \nabla) n) \times u^\perp$: combining the div–curl estimate for $w$,
the Fréchet-derivative bound on the boundary correction, pointwise divergence/curl operator-norm
bounds, $L^4 \times L^4 \to L^2$ Hölder's inequality, and $L^4(\Omega)$ Poincaré's inequality
yields $\|\nabla \dot{u}\|_{L^2(\Omega)} \le C(\|\mathrm{div}\,\dot{u}\|_{L^2(\Omega)} +
\|\mathrm{curl}\,\dot{u}\|_{L^2(\Omega)} + \|\nabla u\|_{L^4(\Omega)}^2)$. -/
theorem material_grad_l2_bound_of_corrected_divcurl
    {Ω : Opens ℝ³} {n u udot : ℝ³ → ℝ³} {C_dc M_n C_P4 : ℝ}
    (hCdc : 0 ≤ C_dc) (hMn : 0 ≤ M_n) (hCP4 : 0 ≤ C_P4)
    (hn_smooth : ContDiffOn ℝ 2 n (Ω : Set ℝ³))
    (hn_bounds : ∀ x ∈ (Ω : Set ℝ³),
      ‖n x‖ ≤ M_n ∧ ‖fderiv ℝ n x‖ ≤ M_n ∧ ‖fderiv ℝ (fderiv ℝ n) x‖ ≤ M_n)
    (hae_diff : ∀ᵐ x ∂(volume.restrict (Ω : Set ℝ³)),
      DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ udot x)
    (hu4 : MemLp u 4 (volume.restrict (Ω : Set ℝ³)))
    (hdu4 : MemLp (fderiv ℝ u) 4 (volume.restrict (Ω : Set ℝ³)))
    (hdudot2 : MemLp (fderiv ℝ udot) 2 (volume.restrict (Ω : Set ℝ³)))
    (hdiv_udot2 : MemLp (spatialDiv udot) 2 (volume.restrict (Ω : Set ℝ³)))
    (hcurl_udot2 : MemLp (spatialCurl udot) 2 (volume.restrict (Ω : Set ℝ³)))
    (hdphi_meas : AEStronglyMeasurable (fderiv ℝ (materialBoundaryCorrection n u))
      (volume.restrict (Ω : Set ℝ³)))
    (hdiv_phi_meas :
      AEStronglyMeasurable (spatialDiv (materialBoundaryCorrection n u))
        (volume.restrict (Ω : Set ℝ³)))
    (hcurl_phi_meas : AEStronglyMeasurable
      (spatialCurl (materialBoundaryCorrection n u)) (volume.restrict (Ω : Set ℝ³)))
    (hdivcurl_w : (eLpNorm (fderiv ℝ (correctedMaterialField n u udot)) 2
        (volume.restrict (Ω : Set ℝ³))).toReal ≤
      C_dc * ((eLpNorm (spatialDiv (correctedMaterialField n u udot)) 2
          (volume.restrict (Ω : Set ℝ³))).toReal +
        (eLpNorm (spatialCurl (correctedMaterialField n u udot)) 2
          (volume.restrict (Ω : Set ℝ³))).toReal))
    (hpoinc4 : (eLpNorm u 4 (volume.restrict (Ω : Set ℝ³))).toReal ≤
      C_P4 * (eLpNorm (fderiv ℝ u) 4 (volume.restrict (Ω : Set ℝ³))).toReal) :
    (eLpNorm (fderiv ℝ udot) 2 (volume.restrict (Ω : Set ℝ³))).toReal ≤
      max C_dc ((1 + 6 * C_dc) * (2 * M_n ^ 2 * (C_P4 + C_P4 ^ 2))) *
        ((eLpNorm (spatialDiv udot) 2 (volume.restrict (Ω : Set ℝ³))).toReal +
          (eLpNorm (spatialCurl udot) 2 (volume.restrict (Ω : Set ℝ³))).toReal +
          (eLpNorm (fderiv ℝ u) 4 (volume.restrict (Ω : Set ℝ³))).toReal ^ 2) := by
  set μΩ := volume.restrict (Ω : Set ℝ³)
  set Φ := materialBoundaryCorrection n u
  set w := correctedMaterialField n u udot
  obtain ⟨hu_du_mem, hu_du_le⟩ := eLpNorm_two_mul_le_four_four hu4.norm hdu4.norm
  obtain ⟨hu_u_mem, hu_u_le⟩ := eLpNorm_two_mul_le_four_four hu4.norm hu4.norm
  have hae_dphi : ∀ᵐ x ∂μΩ, DifferentiableAt ℝ Φ x ∧
      ‖fderiv ℝ Φ x‖ ≤ 2 * M_n ^ 2 * ‖‖u x‖ * ‖fderiv ℝ u x‖ + ‖u x‖ * ‖u x‖‖ := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hae_diff] with x hx ⟨hu_x, _⟩
    rcases hn_bounds x hx with ⟨hn0, hn1, hn2⟩
    have hn_at : ContDiffAt ℝ 2 n x := hn_smooth.contDiffAt (Ω.isOpen.mem_nhds hx)
    obtain ⟨hd, hbd⟩ :=
      differentiableAt_and_norm_fderiv_materialBoundaryCorrection_le hu_x hn_at hMn hn0 hn1 hn2
    exact ⟨hd, by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← sq]; exact hbd⟩
  obtain ⟨hdphi_mem, hdphi_le⟩ :=
    eLpNorm_toReal_le_of_ae_norm_le (by positivity : 0 ≤ 2 * M_n ^ 2) hdphi_meas
      (hu_du_mem.add hu_u_mem) (hae_dphi.mono fun _ hx ↦ hx.2)
  have hsum_l2_le : (eLpNorm (fun x ↦ ‖u x‖ * ‖fderiv ℝ u x‖ + ‖u x‖ * ‖u x‖) 2 μΩ).toReal ≤
      (C_P4 + C_P4 ^ 2) * (eLpNorm (fderiv ℝ u) 4 μΩ).toReal ^ 2 := by
    have htri := eLpNorm_toReal_add_le one_le_two hu_du_mem hu_u_mem
    have h1a : (eLpNorm (fun x ↦ ‖u x‖ * ‖fderiv ℝ u x‖) 2 μΩ).toReal ≤
        (eLpNorm u 4 μΩ).toReal * (eLpNorm (fderiv ℝ u) 4 μΩ).toReal := by
      simpa [eLpNorm_norm _ hu4.aestronglyMeasurable,
        eLpNorm_norm _ hdu4.aestronglyMeasurable] using hu_du_le
    have h1 : (eLpNorm (fun x ↦ ‖u x‖ * ‖fderiv ℝ u x‖) 2 μΩ).toReal ≤
        C_P4 * (eLpNorm (fderiv ℝ u) 4 μΩ).toReal ^ 2 :=
      (h1a.trans (mul_le_mul_of_nonneg_right hpoinc4 ENNReal.toReal_nonneg)).trans_eq (by ring)
    have h2a : (eLpNorm (fun x ↦ ‖u x‖ * ‖u x‖) 2 μΩ).toReal ≤ (eLpNorm u 4 μΩ).toReal ^ 2 := by
      simpa [eLpNorm_norm _ hu4.aestronglyMeasurable, sq] using hu_u_le
    have h2 : (eLpNorm (fun x ↦ ‖u x‖ * ‖u x‖) 2 μΩ).toReal ≤
        C_P4 ^ 2 * (eLpNorm (fderiv ℝ u) 4 μΩ).toReal ^ 2 :=
      (h2a.trans (pow_le_pow_left₀ ENNReal.toReal_nonneg hpoinc4 2)).trans_eq (by ring)
    linarith
  have hdphi_quad : (eLpNorm (fderiv ℝ Φ) 2 μΩ).toReal ≤
      (2 * M_n ^ 2 * (C_P4 + C_P4 ^ 2)) * (eLpNorm (fderiv ℝ u) 4 μΩ).toReal ^ 2 :=
    hdphi_le.trans ((mul_le_mul_of_nonneg_left hsum_l2_le (by positivity)).trans_eq (by ring))
  obtain ⟨hdiv_phi_mem, hdiv_phi_le⟩ :=
    eLpNorm_toReal_le_of_ae_norm_le (by norm_num : (0 : ℝ) ≤ 3) hdiv_phi_meas hdphi_mem
      (hae_dphi.mono fun _ hx ↦ by
        rw [Real.norm_eq_abs]; exact abs_spatialDiv_le_three_norm_fderiv hx.1)
  obtain ⟨hcurl_phi_mem, hcurl_phi_le⟩ :=
    eLpNorm_toReal_le_of_ae_norm_le (by norm_num : (0 : ℝ) ≤ 3) hcurl_phi_meas hdphi_mem
      (hae_dphi.mono fun _ hx ↦ (norm_spatialCurl_le_sqrt_six_norm_fderiv hx.1).trans
        (mul_le_mul_of_nonneg_right
          (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (norm_nonneg _)))
  have hae_fw : fderiv ℝ w =ᵐ[μΩ] fun x ↦ fderiv ℝ udot x + fderiv ℝ Φ x := by
    filter_upwards [hae_diff, hae_dphi] with _ ⟨_, hudot_x⟩ ⟨hphi_x, _⟩
    exact fderiv_fun_add hudot_x hphi_x
  have hdw_mem : MemLp (fderiv ℝ w) 2 μΩ :=
    (eLpNorm_congr_ae hae_fw).trans_lt (hdudot2.add hdphi_mem).eLpNorm_lt_top
  have hae_fudot : fderiv ℝ udot =ᵐ[μΩ] fun x ↦ fderiv ℝ w x + (-fderiv ℝ Φ) x :=
    hae_fw.mono fun x hx ↦ by dsimp only [Pi.neg_apply] at hx ⊢; rw [hx, add_neg_cancel_right]
  have hdudot_le_w : (eLpNorm (fderiv ℝ udot) 2 μΩ).toReal ≤
      (eLpNorm (fderiv ℝ w) 2 μΩ).toReal + (eLpNorm (fderiv ℝ Φ) 2 μΩ).toReal := by
    rw [eLpNorm_congr_ae hae_fudot]
    exact (eLpNorm_toReal_add_le one_le_two hdw_mem hdphi_mem.neg).trans_eq (by rw [eLpNorm_neg])
  have hae_div_w : spatialDiv w =ᵐ[μΩ] fun x ↦ spatialDiv udot x + spatialDiv Φ x := by
    filter_upwards [hae_diff, hae_dphi] with x ⟨_, hudot_x⟩ ⟨hphi_x, _⟩
    rw [spatialDiv_apply, spatialDiv_apply, spatialDiv_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ partialDeriv_add i
      ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hudot_x)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hphi_x)
  have hae_curl_w : spatialCurl w =ᵐ[μΩ] fun x ↦ spatialCurl udot x + spatialCurl Φ x := by
    filter_upwards [hae_diff, hae_dphi] with _ ⟨_, hudot_x⟩ ⟨hphi_x, _⟩
    exact spatialCurl_add hudot_x hphi_x
  have hdiv_w_le : (eLpNorm (spatialDiv w) 2 μΩ).toReal ≤
      (eLpNorm (spatialDiv udot) 2 μΩ).toReal + 3 * (eLpNorm (fderiv ℝ Φ) 2 μΩ).toReal := by
    rw [eLpNorm_congr_ae hae_div_w]
    linarith [eLpNorm_toReal_add_le one_le_two hdiv_udot2 hdiv_phi_mem]
  have hcurl_w_le : (eLpNorm (spatialCurl w) 2 μΩ).toReal ≤
      (eLpNorm (spatialCurl udot) 2 μΩ).toReal + 3 * (eLpNorm (fderiv ℝ Φ) 2 μΩ).toReal := by
    rw [eLpNorm_congr_ae hae_curl_w]
    linarith [eLpNorm_toReal_add_le one_le_two hcurl_udot2 hcurl_phi_mem]
  set D_udot := (eLpNorm (spatialDiv udot) 2 μΩ).toReal
  set R_udot := (eLpNorm (spatialCurl udot) 2 μΩ).toReal
  set G4_u := (eLpNorm (fderiv ℝ u) 4 μΩ).toReal
  set K_n := 2 * M_n ^ 2 * (C_P4 + C_P4 ^ 2)
  have hK_nn : 0 ≤ K_n := by positivity
  have hw_rhs_le : (eLpNorm (spatialDiv w) 2 μΩ).toReal +
      (eLpNorm (spatialCurl w) 2 μΩ).toReal ≤
      D_udot + R_udot + 6 * (eLpNorm (fderiv ℝ Φ) 2 μΩ).toReal := by linarith
  have hw_bound : (eLpNorm (fderiv ℝ w) 2 μΩ).toReal ≤
      C_dc * (D_udot + R_udot + 6 * (eLpNorm (fderiv ℝ Φ) 2 μΩ).toReal) :=
    hdivcurl_w.trans (mul_le_mul_of_nonneg_left hw_rhs_le hCdc)
  have hphi_mul : (1 + 6 * C_dc) * (eLpNorm (fderiv ℝ Φ) 2 μΩ).toReal ≤
      (1 + 6 * C_dc) * K_n * G4_u ^ 2 :=
    (mul_le_mul_of_nonneg_left hdphi_quad (by positivity)).trans_eq (by ring)
  have h1 : C_dc * (D_udot + R_udot) ≤ max C_dc ((1 + 6 * C_dc) * K_n) * (D_udot + R_udot) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have h2 : (1 + 6 * C_dc) * K_n * G4_u ^ 2 ≤ max C_dc ((1 + 6 * C_dc) * K_n) * G4_u ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg G4_u)
  linarith [mul_nonneg hK_nn (sq_nonneg G4_u)]

end CorrectedMaterialEstimates

section NonVacuityExamples

example :
    let Ω : Opens ℝ³ := ⟨ball (0 : ℝ³) 1, isOpen_ball⟩
    IsBoundedLipschitzDomain (Ω : Set ℝ³) ∧ SimplyConnectedSpace (Ω : Set ℝ³) ∧
      IsBoundaryOutwardNormal (Ω : Set ℝ³) id ∧ ContDiffOn ℝ 2 (id : ℝ³ → ℝ³) Set.univ := by
  have hck : IsBoundedCkHolderDomain 2 1 (ball (0 : ℝ³) 1) :=
    isBoundedCkHolderDomain_ball (by decide) (by decide) zero_le_one le_rfl zero_lt_one 0
  let _ : ContractibleSpace (ball (0 : ℝ³) 1) :=
    (convex_ball (0 : ℝ³) 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
  have hout : IsBoundaryOutwardNormal (ball (0 : ℝ³) 1) id := by
    simpa [id_eq] using isBoundaryOutwardNormal_ball zero_lt_one (0 : ℝ³)
  exact ⟨hck.isBoundedLipschitzDomain, inferInstance, hout, contDiff_id.contDiffOn⟩

end NonVacuityExamples

end PaperLib.Analysis.PDE
