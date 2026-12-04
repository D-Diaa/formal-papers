/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ConvexDomain
public import PaperLib.Analysis.PDE.SpectralHessian.Witnesses
public import PaperLib.Meta.Megatheorem

import PaperLib.Analysis.NonlinearPotentialPDE.HessianConeAlgebra
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Caffarelli–Nirenberg–Spruck, Trudinger, and Guan Classical Spectral Dirichlet Solvability

Canonical external PDE pillar for classical $C^{3,\alpha}(\overline{\Omega})$ solvability of
fully nonlinear concave spectral Hessian Dirichlet problems $F_{\Gamma,f}(D^2 v) = \psi > 0$ on
smooth ($C^\infty$) uniformly convex bounded domains $\Omega \subset \mathbb{R}^n$ ($n \ge 2$)
admitting a strict $C^{3,1}(\overline{\Omega})$ admissible subsolution:

* `PaperLib.PDE.cns_guan_concave_spectral_dirichlet` (`megatheorem`): Caffarelli–Nirenberg–Spruck
  (1985, Theorem 1), Trudinger (1995, Theorems 1.1–1.2), and Guan (2014, Theorems 1.2 & 1.4)
  classical $C^{3,\alpha}(\overline{\Omega})$ solvability for `IsConcaveSpectralOp Γ f` on
  `PaperLib.PDE.IsUniformlyConvexDomainOfClass ∞ Ω` given positive
  $\psi \in C^{1,1}(\overline{\Omega})$ and a strict admissible subsolution
  $\underline{u} \in C^{3,1}(\overline{\Omega})$.
* `PaperLib.PDE.trudinger_cns_ball_dirichlet` (`@[megatheorem_corollary]`): Caffarelli–Nirenberg–
  Spruck (1985) and Trudinger (1995) classical $C^{3,\alpha}(\overline{B_R(x_0)})$ solvability on
  Euclidean balls in dimensions $n \ge 2$ for `IsConcaveHomogeneousSpectralOp Γ f`, proved directly
  from `cns_guan_concave_spectral_dirichlet` via an explicit quadratic-shifted subsolution.
* `PaperLib.PDE.exists_ball_spectralMatrixOp_c3alpha` (`@[megatheorem_corollary]`): unconditional
  extension to all dimensions $n \ge 1$ (via `PaperLib.PDE.exists_ball_spectralMatrixOp_fin_one`
  for $n = 1$) with ball uniqueness.
* `PaperLib.PDE.exists_ball_spectralMatrixOp_smooth` (`@[megatheorem_corollary]`): ergonomic
  interface for $\varphi \in C^4(U)$ and $\psi \in C^2(U)$ on an open neighborhood $U$ of
  $\overline{B_R(x_0)}$.
* `PaperLib.PDE.exists_ball_spectralMatrixOp_contDiff_three` (`@[megatheorem_corollary]`):
  $C^0(\overline{B_R(x_0)}) \cap C^3(B_R(x_0))$ smooth-data specialization.

## Main results

* `PaperLib.PDE.cns_guan_concave_spectral_dirichlet`
* `PaperLib.PDE.trudinger_cns_ball_dirichlet`
* `PaperLib.PDE.exists_ball_spectralMatrixOp_c3alpha`
* `PaperLib.PDE.exists_ball_spectralMatrixOp_smooth`
* `PaperLib.PDE.exists_ball_spectralMatrixOp_contDiff_three`

## References

* L. Caffarelli, L. Nirenberg, and J. Spruck, *The Dirichlet problem for nonlinear second-order
  elliptic equations. III. Functions of the eigenvalues of the Hessian*, Acta Math. **155** (1985),
  261–301, Theorem 1, `doi:10.1007/bf02392544`.
* N. S. Trudinger, *On the Dirichlet problem for Hessian equations*, Acta Math. **175** (1995),
  151–164, Theorems 1.1 and 1.2, `doi:10.1007/bf02393303`.
* B. Guan, *Second-order estimates and regularity for fully nonlinear elliptic equations on
  Riemannian manifolds*, Duke Math. J. **163** (2014), no. 8, 1491–1524, Theorems 1.2 and 1.4,
  `doi:10.1215/00127094-2713591`.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Theorems 17.17 and 6.14, `doi:10.1007/978-3-642-61798-0`.
-/

public section

noncomputable section

open Metric Set
open scoped ContDiff NNReal

namespace PaperLib.PDE

section BallDirichlet

variable {n : ℕ}

/-- Caffarelli–Nirenberg–Spruck (1985, *Acta Math.* **155**, 261–301, Theorem 1,
`doi:10.1007/bf02392544`), Trudinger (1995, *Acta Math.* **175**, 151–164, Theorems 1.1–1.2,
`doi:10.1007/bf02393303`), and Guan (2014, *Duke Math. J.* **163**, no. 8, 1491–1524,
Theorems 1.2 and 1.4, `doi:10.1215/00127094-2713591`) classical $C^{3,\alpha}(\overline{\Omega})$
Dirichlet solvability on smooth ($C^\infty$) uniformly convex bounded domains $\Omega \subset
\mathbb{R}^n$ ($n \ge 2$) for concave spectral Hessian operators $(\Gamma, f)$ with positive
$C^{1,1}(\overline{\Omega})$ right-hand side $\psi$ and a strict $C^{3,1}(\overline{\Omega})$
admissible subsolution $\underline{u}$ (`\label{thm:shp-bd-cns-guan}`). -/
megatheorem cns_guan_concave_spectral_dirichlet {n : ℕ} (hn : 2 ≤ n)
    {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (hΓf : IsConcaveSpectralOp Γ f)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass ∞ Ω)
    {α : ℝ≥0} (hα₀ : (0 : ℝ) < α) (hα₁ : (α : ℝ) < 1)
    {ψ uSub : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_reg : ContDiffOn ℝ 1 ψ (closure Ω) ∧ ∃ K : ℝ≥0,
      LipschitzOnWith K (fderivWithin ℝ ψ (closure Ω)) (closure Ω))
    (hψ_pos : ∀ x ∈ closure Ω, 0 < ψ x)
    (huSub_reg : ContDiffOn ℝ 3 uSub (closure Ω) ∧ ∃ K : ℝ≥0,
      LipschitzOnWith K (iteratedFDerivWithin ℝ 3 uSub (closure Ω)) (closure Ω))
    (huSub_adm : ∃ δ > 0, ∀ x ∈ Ω,
      TauCeti.PDE.euclidHessian uSub x ∈ spectralMatrixCone Γ ∧
        ψ x + δ ≤ spectralMatrixOp Γ f (TauCeti.PDE.euclidHessian uSub x)) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      (ContDiffOn ℝ 3 v (closure Ω) ∧ ∃ K : ℝ≥0,
        HolderOnWith K α (iteratedFDerivWithin ℝ 3 v (closure Ω)) (closure Ω)) ∧
      (∀ x ∈ Ω,
        TauCeti.PDE.euclidHessian v x ∈ spectralMatrixCone Γ ∧
          spectralMatrixOp Γ f (TauCeti.PDE.euclidHessian v x) = ψ x) ∧
      ∀ z ∈ frontier Ω, v z = uSub z

/-- Standard-Lean-axioms base-case check for `cns_guan_concave_spectral_dirichlet`: on the unit
ball in $\mathbb{R}^2$ for the trace operator $f(\lambda) = \lambda_0 + \lambda_1$ with $\psi
\equiv 2$ and strict subsolution $\underline{u}(x) = \|x\|^2 - \frac{1}{2}$, the explicit
quadratic $v(x) = \frac{1}{2}\|x\|^2$ satisfies all conclusions without external pillars. -/
private example :
    let Γ : Set (Fin 2 → ℝ) := {lam : Fin 2 → ℝ | 0 < ∑ i : Fin 2, lam i}
    let f : (Fin 2 → ℝ) → ℝ := fun lam ↦ ∑ i : Fin 2, lam i
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 2
    let uSub : EuclideanSpace ℝ (Fin 2) → ℝ := matQuadPoly (-(1 / 2 : ℝ)) 0 ((2 : ℝ) • 1) 0
    IsConcaveSpectralOp Γ f ∧ IsUniformlyConvexDomainOfClass ∞ Ω ∧
      ∃ v : EuclideanSpace ℝ (Fin 2) → ℝ,
        (ContDiffOn ℝ 3 v (closure Ω) ∧ ∃ K : ℝ≥0,
          HolderOnWith K (1 / 2 : ℝ≥0) (iteratedFDerivWithin ℝ 3 v (closure Ω)) (closure Ω)) ∧
        (∀ x ∈ Ω,
          TauCeti.PDE.euclidHessian v x ∈ spectralMatrixCone Γ ∧
            spectralMatrixOp Γ f (TauCeti.PDE.euclidHessian v x) = ψ x) ∧
        ∀ z ∈ frontier Ω, v z = uSub z := by
  intro Γ f Ω ψ uSub
  have hΓf_hom : IsConcaveHomogeneousSpectralOp Γ f :=
    isConcaveHomogeneousSpectralOp_traceCone (n := 2) (by omega)
  have hΩ : IsUniformlyConvexDomainOfClass ∞ Ω :=
    isUniformlyConvexDomainOfClass_ball (by omega) ∞ 0 one_pos
  have hcl : closure Ω = Metric.closedBall 0 1 := closure_ball 0 one_ne_zero
  have hfr : frontier Ω = Metric.sphere 0 1 := frontier_ball 0 one_ne_zero
  refine ⟨hΓf_hom.isConcaveSpectralOp, hΩ, matQuadPoly 0 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0, ?_,
    ?_, ?_⟩
  · have hreg : IsC3AlphaOnClosedBall (1 / 2 : ℝ≥0) (0 : EuclideanSpace ℝ (Fin 2)) 1
        (matQuadPoly 0 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0) :=
      (isC31OnClosedBall_of_contDiffOn_four one_pos isOpen_univ (subset_univ _)
        (contDiff_matQuadPoly 4 0 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0).contDiffOn
        ).isC3AlphaOnClosedBall (by norm_num) one_pos
    rwa [hcl]
  · intro x _
    have hH : TauCeti.PDE.euclidHessian (matQuadPoly 0 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0) x = 1 :=
      hessianMatrix_matQuadPoly 0 0 Matrix.isHermitian_one 0 x
    rw [hH]
    refine ⟨one_mem_spectralMatrixCone hΓf_hom.1, ?_⟩
    rw [spectralMatrixOp_one_eq hΓf_hom.1]
    simp [f, ψ]; norm_num
  · intro z hz
    rw [hfr, Metric.mem_sphere, dist_zero_right] at hz
    have hq1 : matQuadPoly 0 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 z = (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
      have h := matQuadPoly_add_smul_one 0 0 (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 z
      simpa [matQuadPoly_def] using h.symm
    have hq2 : uSub z = -(1 / 2 : ℝ) + ‖z‖ ^ 2 := by
      have h := matQuadPoly_add_smul_one (-(1 / 2 : ℝ)) 0 (0 : Matrix (Fin 2) (Fin 2) ℝ) 2 0 z
      have h' : -(1 / 2 : ℝ) + (2 / 2 : ℝ) * ‖z - 0‖ ^ 2 = uSub z := by
        simpa [uSub, matQuadPoly_def] using h
      rw [← h', sub_zero]; ring
    rw [hq1, hq2, hz]; norm_num

/-- Standard-Lean-axioms sharpness check: positivity `∀ x ∈ closure Ω, 0 < ψ x` in
`cns_guan_concave_spectral_dirichlet` cannot be dropped (for `ψ ≡ 0` on the unit ball in
$\mathbb{R}^2$, no admissible solution exists). -/
private example :
    let Γ : Set (Fin 2 → ℝ) := {lam : Fin 2 → ℝ | 0 < ∑ i : Fin 2, lam i}
    let f : (Fin 2 → ℝ) → ℝ := fun lam ↦ ∑ i : Fin 2, lam i
    ¬ ∃ v : EuclideanSpace ℝ (Fin 2) → ℝ,
        ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          TauCeti.PDE.euclidHessian v x ∈ spectralMatrixCone Γ ∧
            spectralMatrixOp Γ f (TauCeti.PDE.euclidHessian v x) = 0 := by
  intro Γ f
  exact not_exists_ball_spectralMatrixOp_of_nonpos
    (isConcaveHomogeneousSpectralOp_traceCone (n := 2) (by omega))
    (Metric.mem_ball_self one_pos) (ψ := fun _ ↦ 0) le_rfl

private lemma posSemidef_add_smul_one_of_entry_le {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) {B : ℝ} (hB : 0 ≤ B) (hbd : ∀ i j : Fin n, |M i j| ≤ B) :
    (M + ((n : ℝ) * B) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  have h1H : (((n : ℝ) * B) • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, conj_trivial,
      Matrix.isHermitian_one.eq]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hM.add h1H, fun v ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
  have hdiag : ∑ i : Fin n, v i * ∑ j : Fin n, (if i = j then (n : ℝ) * B else 0) * v j =
      ((n : ℝ) * B) * ∑ i : Fin n, (v i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]; ring
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hquad : -(((n : ℝ) * B) * ∑ i : Fin n, (v i) ^ 2) ≤
      ∑ i : Fin n, v i * ∑ j : Fin n, M i j * v j := by
    have hterm : ∀ i j : Fin n, -(B * ((v i) ^ 2 + (v j) ^ 2) / 2) ≤ v i * (M i j * v j) := by
      intro i j
      have h1 : |v i * (M i j * v j)| ≤ B * (|v i| * |v j|) := by
        rw [abs_mul, abs_mul]
        calc |v i| * (|M i j| * |v j|) ≤ |v i| * (B * |v j|) := by
              gcongr; exact hbd i j
          _ = B * (|v i| * |v j|) := by ring
      have h2 : |v i| * |v j| ≤ ((v i) ^ 2 + (v j) ^ 2) / 2 := by
        nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
      have h3 : |v i * (M i j * v j)| ≤ B * ((v i) ^ 2 + (v j) ^ 2) / 2 :=
        h1.trans (by nlinarith [mul_le_mul_of_nonneg_left h2 hB])
      linarith [(abs_le.mp h3).1]
    have hsum_ineq :
        ∑ i : Fin n, ∑ j : Fin n, -(B * ((v i) ^ 2 + (v j) ^ 2) / 2) ≤
          ∑ i : Fin n, v i * ∑ j : Fin n, M i j * v j := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ hterm i j
    have hsum_eq :
        ∑ i : Fin n, ∑ j : Fin n, -(B * ((v i) ^ 2 + (v j) ^ 2) / 2) =
          -(((n : ℝ) * B) * ∑ i : Fin n, (v i) ^ 2) := by
      have hsplit : ∀ i j : Fin n, -(B * ((v i) ^ 2 + (v j) ^ 2) / 2) =
          -(B / 2) * (v i) ^ 2 + -(B / 2) * (v j) ^ 2 := fun _ _ ↦ by ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    linarith
  have hrew : ∑ i : Fin n, v i * (∑ j : Fin n, M i j * v j +
      ∑ j : Fin n, (if i = j then (n : ℝ) * B else 0) * v j) =
      (∑ i : Fin n, v i * ∑ j : Fin n, M i j * v j) +
      (∑ i : Fin n, v i * ∑ j : Fin n, (if i = j then (n : ℝ) * B else 0) * v j) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hrew, hdiag]
  linarith

private lemma euclidHessian_entry_le_iteratedFDeriv {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (i j : Fin n) :
    |TauCeti.PDE.euclidHessian g x i j| ≤ ‖iteratedFDeriv ℝ 2 g x‖ := by
  have hcg : ContDiffAt ℝ 2 g x := hg.contDiffAt (hU.mem_nhds hx)
  have hclm : TauCeti.PDE.euclidHessian g x i j =
      fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    have hdf : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x :=
      ((hcg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    rw [TauCeti.PDE.euclidHessian_apply, (hdf.clm_apply (hasFDerivAt_const _ x)).fderiv]
    simp
  have hnorm_single : ∀ k : Fin n, ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := fun k ↦ by
    simp [EuclideanSpace.single, PiLp.norm_single]
  have hnorm_eq : ‖fderiv ℝ (fderiv ℝ g) x‖ = ‖iteratedFDeriv ℝ 2 g x‖ := by
    rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
      LinearIsometryEquiv.norm_map]
  rw [hclm, ← Real.norm_eq_abs, ← hnorm_eq]
  calc ‖fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖
      ≤ ‖fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖fderiv ℝ (fderiv ℝ g) x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖) *
          ‖EuclideanSpace.single j (1 : ℝ)‖ := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ (fderiv ℝ g) x‖ := by simp [hnorm_single]

private lemma euclidHessian_add_of_contDiffOn {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ U) (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) :
    TauCeti.PDE.euclidHessian (fun y ↦ u y + v y) x =
      TauCeti.PDE.euclidHessian u x + TauCeti.PDE.euclidHessian v x := by
  have h1 : (fun y ↦ u y - -v y) = fun y ↦ u y + v y := by ext y; simp
  have hneg : TauCeti.PDE.euclidHessian (fun y ↦ -v y) x = -TauCeti.PDE.euclidHessian v x := by
    have h0 := TauCeti.PDE.euclidHessian_sub hU hx (contDiffOn_const (c := (0 : ℝ))) hv
    have hsub0 : (fun y ↦ (0 : ℝ) - v y) = fun y ↦ -v y := by ext y; simp
    rw [hsub0, TauCeti.PDE.euclidHessian_const, zero_sub] at h0
    exact h0
  have hsub := TauCeti.PDE.euclidHessian_sub hU hx hu hv.neg
  simpa [h1, hneg, sub_neg_eq_add] using hsub

/-- Caffarelli–Nirenberg–Spruck (1985) and Trudinger (1995) classical
$C^{3,\alpha}(\overline{B_R(x_0)})$ solvability on Euclidean balls in dimensions $n \ge 2$ for
concave positively $1$-homogeneous spectral Hessian operators with positive $C^{1,1}$ right-hand
side and $C^{3,1}$ boundary datum (`\label{thm:shp-bd-trudinger-cns}`). -/
@[megatheorem_corollary]
theorem trudinger_cns_ball_dirichlet (hn : 2 ≤ n)
    {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (hΓf : IsConcaveHomogeneousSpectralOp Γ f)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {α : ℝ≥0} (hα₀ : (0 : ℝ) < α) (hα₁ : (α : ℝ) < 1)
    {ψ φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_reg : IsC11OnClosedBall x₀ R ψ) (hψ_pos : ∀ x ∈ Metric.closedBall x₀ R, 0 < ψ x)
    (hφ_reg : IsC31OnSphere x₀ R φ) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      IsC3AlphaOnClosedBall α x₀ R v ∧
        (∀ x ∈ Metric.ball x₀ R,
          TauCeti.PDE.euclidHessian v x ∈ spectralMatrixCone Γ ∧
            spectralMatrixOp Γ f (TauCeti.PDE.euclidHessian v x) = ψ x) ∧
        ∀ z ∈ Metric.sphere x₀ R, v z = φ z := by
  obtain ⟨g, hg_eq, hg_c31⟩ := hφ_reg
  have hΩ : IsUniformlyConvexDomainOfClass ∞ (Metric.ball x₀ R) :=
    isUniformlyConvexDomainOfClass_ball (by omega) ∞ x₀ hR
  have hcl : closure (Metric.ball x₀ R) = Metric.closedBall x₀ R := closure_ball x₀ hR.ne'
  have hfr : frontier (Metric.ball x₀ R) = Metric.sphere x₀ R := frontier_ball x₀ hR.ne'
  have hUD : UniqueDiffOn ℝ (Metric.closedBall x₀ R) := uniqueDiffOn_closedBall_of_pos (by omega) hR
  obtain ⟨Mψ0, hMψ0⟩ :=
    (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hψ_reg.1.continuousOn
  set Mψ : ℝ := max Mψ0 0
  have hψ_le : ∀ x ∈ Metric.closedBall x₀ R, ψ x ≤ Mψ := fun x hx ↦
    (le_abs_self (ψ x)).trans ((hMψ0 x hx).trans (le_max_left Mψ0 0))
  obtain ⟨Mg0, hMg0⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
    (hg_c31.1.continuousOn_iteratedFDerivWithin (m := 2) (by norm_num) hUD)
  set Mg : ℝ := max Mg0 0
  have hMg_nn : 0 ≤ Mg := le_max_right Mg0 0
  have hg_hess_bd : ∀ x ∈ Metric.ball x₀ R, ∀ i j : Fin n,
      |TauCeti.PDE.euclidHessian g x i j| ≤ Mg := fun x hx i j ↦ by
    have hg2 : ContDiffOn ℝ 2 g (Metric.ball x₀ R) :=
      (hg_c31.1.mono Metric.ball_subset_closedBall).of_le (by norm_num)
    have heq_it : iteratedFDeriv ℝ 2 g x =
        iteratedFDerivWithin ℝ 2 g (Metric.closedBall x₀ R) x :=
      (iteratedFDerivWithin_eq_iteratedFDeriv hUD
        (hg2.contDiffAt (Metric.isOpen_ball.mem_nhds hx))
        (Metric.ball_subset_closedBall hx)).symm
    calc |TauCeti.PDE.euclidHessian g x i j| ≤ ‖iteratedFDeriv ℝ 2 g x‖ :=
          euclidHessian_entry_le_iteratedFDeriv Metric.isOpen_ball hg2 hx i j
      _ = ‖iteratedFDerivWithin ℝ 2 g (Metric.closedBall x₀ R) x‖ := by rw [heq_it]
      _ ≤ Mg := (hMg0 x (Metric.ball_subset_closedBall hx)).trans (le_max_left Mg0 0)
  have hc1_pos : 0 < f (fun _ ↦ 1) :=
    (ones_le_sum_vecPartial hΓf (ones_mem_isSymmetricOpenConvexCone hΓf.1)).1
  set t₀ : ℝ := (Mψ + 1) / f (fun _ ↦ 1) + 1
  have ht₀_pos : 0 < t₀ := by positivity
  set A : ℝ := (n : ℝ) * Mg + t₀
  let q : EuclideanSpace ℝ (Fin n) → ℝ :=
    matQuadPoly (-(A / 2) * R ^ 2) 0 (A • (1 : Matrix (Fin n) (Fin n) ℝ)) x₀
  let uSub : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ g x + q x
  have hA1_herm : (A • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, conj_trivial,
      Matrix.isHermitian_one.eq]
  have hq_c31 : IsC31OnClosedBall x₀ R q :=
    isC31OnClosedBall_of_contDiffOn_four hR isOpen_univ (subset_univ _)
      (contDiff_matQuadPoly 4 _ _ _ _).contDiffOn
  have huSub_c31 : IsC31OnClosedBall x₀ R uSub := by
    refine ⟨hg_c31.1.add hq_c31.1, ?_⟩
    obtain ⟨Kg, hKg⟩ := hg_c31.2
    obtain ⟨Kq, hKq⟩ := hq_c31.2
    refine ⟨Kg + Kq, fun x hx y hy ↦ ?_⟩
    have hadd_eq : ∀ z ∈ Metric.closedBall x₀ R,
        iteratedFDerivWithin ℝ 3 uSub (Metric.closedBall x₀ R) z =
          iteratedFDerivWithin ℝ 3 g (Metric.closedBall x₀ R) z +
            iteratedFDerivWithin ℝ 3 q (Metric.closedBall x₀ R) z :=
      fun z hz ↦ iteratedFDerivWithin_add_apply (hg_c31.1.contDiffWithinAt hz)
        (hq_c31.1.contDiffWithinAt hz) hUD hz
    rw [hadd_eq x hx, hadd_eq y hy]
    exact (hKg.add hKq) hx hy
  have hq_sphere : ∀ z ∈ Metric.sphere x₀ R, q z = 0 := fun z hz ↦ by
    have hz_norm : ‖z - x₀‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have h := matQuadPoly_add_smul_one (-(A / 2) * R ^ 2) 0 (0 : Matrix (Fin n) (Fin n) ℝ) A x₀ z
    have h' : -(A / 2) * R ^ 2 + (A / 2) * ‖z - x₀‖ ^ 2 = q z := by
      simpa [q, matQuadPoly_def] using h
    rw [← h', hz_norm]; ring
  have huSub_adm : ∃ δ > 0, ∀ x ∈ Metric.ball x₀ R,
      TauCeti.PDE.euclidHessian uSub x ∈ spectralMatrixCone Γ ∧
        ψ x + δ ≤ spectralMatrixOp Γ f (TauCeti.PDE.euclidHessian uSub x) := by
    refine ⟨1, one_pos, fun x hx ↦ ?_⟩
    have hg2 : ContDiffOn ℝ 2 g (Metric.ball x₀ R) :=
      (hg_c31.1.mono Metric.ball_subset_closedBall).of_le (by norm_num)
    have hq2 : ContDiffOn ℝ 2 q (Metric.ball x₀ R) := (contDiff_matQuadPoly 2 _ _ _ _).contDiffOn
    have hH_uSub : TauCeti.PDE.euclidHessian uSub x =
        t₀ • (1 : Matrix (Fin n) (Fin n) ℝ) +
          (TauCeti.PDE.euclidHessian g x + ((n : ℝ) * Mg) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      rw [euclidHessian_add_of_contDiffOn Metric.isOpen_ball hx hg2 hq2,
        hessianMatrix_matQuadPoly _ _ hA1_herm x₀ x]
      simp only [A, add_smul]
      abel
    have hpsd : (TauCeti.PDE.euclidHessian g x +
        ((n : ℝ) * Mg) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
      posSemidef_add_smul_one_of_entry_le
        (TauCeti.PDE.pv_hessian_isHerm Metric.isOpen_ball hg2 hx) hMg_nn (hg_hess_bd x hx)
    have ht₀_mem : t₀ • (1 : Matrix (Fin n) (Fin n) ℝ) ∈ spectralMatrixCone Γ :=
      mem_spectralMatrixCone_smul hΓf.1 ht₀_pos (one_mem_spectralMatrixCone hΓf.1)
    rw [hH_uSub]
    refine ⟨mem_spectralMatrixCone_add_posSemidef hΓf.1 ht₀_mem hpsd, ?_⟩
    have hell := isSymmDegenerateEllipticOn_spectralMatrixOp hΓf _ ht₀_mem _ hpsd
    have hval :
        spectralMatrixOp Γ f (t₀ • (1 : Matrix (Fin n) (Fin n) ℝ)) = t₀ * f (fun _ ↦ 1) := by
      rw [spectralMatrixOp_smul hΓf ht₀_pos (one_mem_spectralMatrixCone hΓf.1),
        spectralMatrixOp_one_eq hΓf.1]
    have hψx : ψ x ≤ Mψ := hψ_le x (Metric.ball_subset_closedBall hx)
    have hgt : Mψ + 1 ≤ t₀ * f (fun _ ↦ 1) := by
      dsimp only [t₀]
      rw [add_mul, div_mul_cancel₀ _ hc1_pos.ne', one_mul]
      linarith
    linarith
  obtain ⟨v, hv_reg, hv_pde, hv_bdy⟩ := cns_guan_concave_spectral_dirichlet hn
    hΓf.isConcaveSpectralOp hΩ hα₀ hα₁ (hcl.symm ▸ hψ_reg) (hcl.symm ▸ hψ_pos)
    (hcl.symm ▸ huSub_c31) huSub_adm
  refine ⟨v, (isC3AlphaOnClosedBall_iff α x₀ R v).mpr (hcl ▸ hv_reg), hv_pde, fun z hz ↦ ?_⟩
  rw [hv_bdy z (hfr.symm ▸ hz)]
  simp only [uSub, hq_sphere z hz, add_zero]
  exact hg_eq hz

/-- Existence and uniqueness of $C^{3,\alpha}(\overline{B_R(x_0)})$ admissible solutions to the
Dirichlet problem $F_{\Gamma,f}(D^2 v) = \psi$ on Euclidean balls in all positive dimensions
$n \ge 1$ (`\label{cor:shp-bd-all-dim}`). -/
@[megatheorem_corollary]
theorem exists_ball_spectralMatrixOp_c3alpha (hn : 1 ≤ n)
    {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (hΓf : IsConcaveHomogeneousSpectralOp Γ f)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {α : ℝ≥0} (hα₀ : (0 : ℝ) < α) (hα₁ : (α : ℝ) < 1)
    {ψ φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_reg : IsC11OnClosedBall x₀ R ψ) (hψ_pos : ∀ x ∈ Metric.closedBall x₀ R, 0 < ψ x)
    (hφ_reg : IsC31OnSphere x₀ R φ) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      IsC3AlphaOnClosedBall α x₀ R v ∧
        (∀ x ∈ Metric.ball x₀ R,
          TauCeti.PDE.euclidHessian v x ∈ spectralMatrixCone Γ ∧
            spectralMatrixOp Γ f (TauCeti.PDE.euclidHessian v x) = ψ x) ∧
        (∀ z ∈ Metric.sphere x₀ R, v z = φ z) ∧
        ∀ w : EuclideanSpace ℝ (Fin n) → ℝ,
          ContinuousOn w (Metric.closedBall x₀ R) → ContDiffOn ℝ 2 w (Metric.ball x₀ R) →
          (∀ x ∈ Metric.ball x₀ R,
            TauCeti.PDE.euclidHessian w x ∈ spectralMatrixCone Γ ∧
              spectralMatrixOp Γ f (TauCeti.PDE.euclidHessian w x) = ψ x) →
          (∀ z ∈ Metric.sphere x₀ R, w z = φ z) →
          ∀ x ∈ Metric.closedBall x₀ R, w x = v x := by
  have hex : ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, IsC3AlphaOnClosedBall α x₀ R v ∧
      (∀ x ∈ Metric.ball x₀ R,
        TauCeti.PDE.euclidHessian v x ∈ spectralMatrixCone Γ ∧
          spectralMatrixOp Γ f (TauCeti.PDE.euclidHessian v x) = ψ x) ∧
      ∀ z ∈ Metric.sphere x₀ R, v z = φ z := by
    rcases Nat.eq_or_lt_of_le hn with rfl | hn2
    · obtain ⟨v, hv_c31, hv_pde, hv_bdy⟩ :=
        exists_ball_spectralMatrixOp_fin_one hΓf hR (φ := φ) hψ_reg hψ_pos
      exact ⟨v, hv_c31.isC3AlphaOnClosedBall hα₁.le hR, hv_pde, hv_bdy⟩
    · exact trudinger_cns_ball_dirichlet hn2 hΓf hR hα₀ hα₁ hψ_reg hψ_pos hφ_reg
  obtain ⟨v, hv_c3a, hv_pde, hv_bdy⟩ := hex
  refine ⟨v, hv_c3a, hv_pde, hv_bdy, fun w hw_cont hw_c2 hw_pde hw_bdy x hx ↦ ?_⟩
  exact spectralMatrixOp_dirichlet_uniqueness_ball hΓf hR hw_cont hv_c3a.continuousOn hw_c2
    (hv_c3a.contDiffOn_ball.of_le (by norm_num)) (fun y hy ↦ (hw_pde y hy).1)
    (fun y hy ↦ (hv_pde y hy).1) (fun y hy ↦ by rw [(hw_pde y hy).2, (hv_pde y hy).2])
    (fun z hz ↦ by rw [hw_bdy z hz, hv_bdy z hz]) x hx

/-- Ball Dirichlet solvability in $C^{3,\alpha}(\overline{B_R(x_0)})$ under $C^4(U)$ boundary
and $C^2(U)$ right-hand side data on an open neighborhood $U \supseteq \overline{B_R(x_0)}$
(`\label{cor:shp-bd-smooth}`). -/
@[megatheorem_corollary]
theorem exists_ball_spectralMatrixOp_smooth (hn : 1 ≤ n)
    {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (hΓf : IsConcaveHomogeneousSpectralOp Γ f)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hsub : Metric.closedBall x₀ R ⊆ U)
    {α : ℝ≥0} (hα₀ : (0 : ℝ) < α) (hα₁ : (α : ℝ) < 1)
    {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiffOn ℝ 4 φ U) (hψ : ContDiffOn ℝ 2 ψ U)
    (hψ_pos : ∀ x ∈ Metric.closedBall x₀ R, 0 < ψ x) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      IsC3AlphaOnClosedBall α x₀ R v ∧
        (∀ x ∈ Metric.ball x₀ R,
          TauCeti.PDE.euclidHessian v x ∈ spectralMatrixCone Γ ∧
            spectralMatrixOp Γ f (TauCeti.PDE.euclidHessian v x) = ψ x) ∧
        ∀ z ∈ Metric.sphere x₀ R, v z = φ z := by
  obtain ⟨v, hv_reg, hv_pde, hv_bdy, _⟩ := exists_ball_spectralMatrixOp_c3alpha hn hΓf hR hα₀ hα₁
    (isC11OnClosedBall_of_contDiffOn_two hR hU hsub hψ) hψ_pos
    (isC31OnClosedBall_of_contDiffOn_four hR hU hsub hφ).isC31OnSphere
  exact ⟨v, hv_reg, hv_pde, hv_bdy⟩

/-- Classical $C^0(\overline{B_R(x_0)}) \cap C^3(B_R(x_0))$ ball Dirichlet solvability under
smooth open-neighborhood data (`\label{cor:shp-bd-smooth}`). -/
@[megatheorem_corollary]
theorem exists_ball_spectralMatrixOp_contDiff_three (hn : 1 ≤ n)
    {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (hΓf : IsConcaveHomogeneousSpectralOp Γ f)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hsub : Metric.closedBall x₀ R ⊆ U)
    {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiffOn ℝ 4 φ U) (hψ : ContDiffOn ℝ 2 ψ U)
    (hψ_pos : ∀ x ∈ Metric.closedBall x₀ R, 0 < ψ x) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn v (Metric.closedBall x₀ R) ∧ ContDiffOn ℝ 3 v (Metric.ball x₀ R) ∧
        (∀ x ∈ Metric.ball x₀ R,
          TauCeti.PDE.euclidHessian v x ∈ spectralMatrixCone Γ ∧
            spectralMatrixOp Γ f (TauCeti.PDE.euclidHessian v x) = ψ x) ∧
        ∀ z ∈ Metric.sphere x₀ R, v z = φ z := by
  have hα₀ : (0 : ℝ) < ((1 / 2 : ℝ≥0) : ℝ) := by norm_num
  have hα₁ : ((1 / 2 : ℝ≥0) : ℝ) < 1 := by norm_num
  obtain ⟨v, hv_reg, hv_pde, hv_bdy⟩ := exists_ball_spectralMatrixOp_smooth hn hΓf hR hU hsub
    (α := 1 / 2) hα₀ hα₁ hφ hψ hψ_pos
  exact ⟨v, hv_reg.continuousOn, hv_reg.contDiffOn_ball, hv_pde, hv_bdy⟩

end BallDirichlet

end PaperLib.PDE
