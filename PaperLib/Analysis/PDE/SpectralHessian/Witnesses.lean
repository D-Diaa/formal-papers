/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SpectralHessian.Comparison

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Low-Dimensional Spectral Solvability, Viscosity Rigidity, and Sharpness Counterexamples

Unmarked witness constructions (under standard Lean axioms), low-dimensional classifications, and
hypothesis-sharpness counterexamples complementing `PaperLib.Analysis.PDE.SpectralHessian.*`:

* `PaperLib.PDE.isConcaveHomogeneousSpectralOp_traceCone`: the trace spectral cone
  $\Gamma_1 = \{\lambda : \sum_i \lambda_i > 0\}$ with $f(\lambda) = \sum_i \lambda_i$ is a
  concave positively $1$-homogeneous spectral operator in every positive dimension $n \ge 1$.
* `PaperLib.PDE.isConcaveHomogeneousSpectralOp_fin_one_classification`,
  `PaperLib.PDE.exists_ball_spectralMatrixOp_fin_one`: complete classification of $1$-dimensional
  spectral operators and unconditional $C^{3,1}(\overline{B_R(x_0)})$ ball Dirichlet solvability
  for positive $\psi \in C^{1,1}(\overline{B_R(x_0)})$.
* `PaperLib.PDE.not_exists_ball_spectralMatrixOp_of_nonpos`: sharpness of RHS positivity $\psi > 0$.
* `PaperLib.PDE.hasC2AlphaBound_zero_dim`,
  `PaperLib.PDE.affine_of_isMatrixViscositySolution_fin_one`,
  `PaperLib.PDE.hasC2AlphaBound_fin_one`: unconditional $0$- and $1$-dimensional viscosity
  rigidity and small-perturbation $C^{2,\alpha}$ bounds.
* `PaperLib.PDE.linear00_not_contDiff_two_sol`: $2$-dimensional degenerate-elliptic counterexample
  $F(M) = M_{00}$ with Lipschitz viscosity solution $u(x_0, x_1) = \frac{c_1}{2}|x_1| \notin C^2$
  showing Savin's uniform-ellipticity-near-zero hypothesis is sharp.
* `PaperLib.PDE.not_exists_continuousOn_viscositySupersolution_of_neg`: nonexistence of continuous
  viscosity supersolutions on balls for $F_{\Gamma,f}(D^2 u) - c = 0$ when $c < 0$.

## Main results

* `PaperLib.PDE.isConcaveHomogeneousSpectralOp_traceCone`
* `PaperLib.PDE.isConcaveHomogeneousSpectralOp_fin_one_classification`
* `PaperLib.PDE.exists_ball_spectralMatrixOp_fin_one`
* `PaperLib.PDE.not_exists_ball_spectralMatrixOp_of_nonpos`
* `PaperLib.PDE.hasC2AlphaBound_zero_dim`
* `PaperLib.PDE.affine_of_isMatrixViscositySolution_fin_one`
* `PaperLib.PDE.hasC2AlphaBound_fin_one`
* `PaperLib.PDE.linear00_not_contDiff_two_sol`
* `PaperLib.PDE.not_exists_continuousOn_viscositySupersolution_of_neg`

## References

* L. Caffarelli, L. Nirenberg, and J. Spruck, *The Dirichlet problem for nonlinear second-order
  elliptic equations. III. Functions of the eigenvalues of the Hessian*, Acta Math. **155** (1985),
  261–301.
* O. Savin, *Small perturbation solutions for elliptic equations*, Comm. Partial Differential
  Equations **32** (2007), 557–578.
* N. S. Trudinger, *On the Dirichlet problem for Hessian equations*, Acta Math. **175** (1995),
  151–164.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius NNReal

namespace PaperLib.PDE

/-! ### 1. Trace Spectral Cone Witness & Positivity Sharpness -/

section TraceAndPositivity

variable {n : ℕ}

/-- The trace cone $\Gamma_1 = \{\lambda \in \mathbb{R}^n : \sum_i \lambda_i > 0\}$ with
$f(\lambda) = \sum_i \lambda_i$ is a concave positively $1$-homogeneous spectral operator
($n \ge 1$). -/
theorem isConcaveHomogeneousSpectralOp_traceCone (hn : 1 ≤ n) :
    IsConcaveHomogeneousSpectralOp {lam : Fin n → ℝ | 0 < ∑ i : Fin n, lam i}
      (fun lam : Fin n → ℝ ↦ ∑ i : Fin n, lam i) := by
  let S : (Fin n → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun lam ↦ ∑ i : Fin n, lam i
        map_add' := fun _ _ ↦ Finset.sum_add_distrib
        map_smul' := fun c _ ↦ by simp [Finset.mul_sum] }
  let Γ : Set (Fin n → ℝ) := {lam : Fin n → ℝ | 0 < S lam}
  have hopen : IsOpen Γ := isOpen_lt continuous_const S.continuous
  have hcl_sub : closure Γ ⊆ {lam : Fin n → ℝ | 0 ≤ S lam} :=
    closure_minimal (fun lam (hx : lam ∈ Γ) ↦ show (0 : ℝ) ≤ S lam from le_of_lt hx)
      (isClosed_le continuous_const S.continuous)
  have hconv : Convex ℝ Γ := fun x hx y hy a b ha hb hab ↦ by
    change 0 < S (a • x + b • y)
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using (show 0 < S y from hy)
    · nlinarith [show 0 < S x from hx, show 0 < S y from hy]
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have horth : {lam : Fin n → ℝ | ∀ i : Fin n, 0 < lam i} ⊆ Γ :=
    fun _ hlam ↦ Finset.sum_pos (fun i _ ↦ hlam i) Finset.univ_nonempty
  refine ⟨⟨hopen, hconv, fun h0 ↦ by dsimp [Γ, S] at h0; simp at h0,
      fun {t} ht lam hlam ↦ by
        change 0 < ∑ i : Fin n, t * lam i
        rw [← Finset.mul_sum]
        exact mul_pos ht hlam,
      fun σ lam hlam ↦ by
        change 0 < ∑ i : Fin n, lam (σ i)
        simpa [Equiv.sum_comp] using hlam,
      horth⟩, S.continuous.continuousOn, S.contDiff.contDiffOn,
      fun σ lam _ ↦ Equiv.sum_comp σ lam, ⟨fun _ h ↦ h, fun lam hlam ↦
        le_antisymm (by
          by_contra hlt
          exact hlam.2 (hopen.interior_eq.symm ▸ (show lam ∈ Γ from not_le.mp hlt)))
          (hcl_sub hlam.1)⟩,
      fun lam _ i ↦ by
        rw [vecPartial_def, show (fun x : Fin n → ℝ ↦ ∑ j : Fin n, x j) = S from rfl, S.fderiv]
        change 0 < ∑ j : Fin n, (Pi.single i (1 : ℝ)) j
        simp,
      ⟨hconv, fun x _ y _ a b _ _ _ ↦ by
        change a * (∑ i, x i) + b * (∑ i, y i) ≤ ∑ i, (a * x i + b * y i)
        simp only [Finset.sum_add_distrib, Finset.mul_sum, le_refl]⟩,
      fun {t} _ lam _ ↦ by
        change ∑ i : Fin n, t * lam i = t * ∑ i : Fin n, lam i
        rw [← Finset.mul_sum]⟩

/-- Sharpness of $\psi > 0$ for ball Dirichlet solvability
(`\label{prop:shp-wit-trace-pos}`): if $\psi(x_*) \le 0$ at an interior point
$x_* \in B_R(x_0)$, no $\mathcal{K}_\Gamma$-admissible solution of
$F_{\Gamma,f}(D^2 v) = \psi$ exists on $B_R(x_0)$. -/
theorem not_exists_ball_spectralMatrixOp_of_nonpos {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hΓf : IsConcaveHomogeneousSpectralOp Γ f) {x₀ x : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hx : x ∈ Metric.ball x₀ R) {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ψ x ≤ 0) :
    ¬ ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, ∀ y ∈ Metric.ball x₀ R,
      TauCeti.PDE.euclidHessian v y ∈ spectralMatrixCone Γ ∧
        spectralMatrixOp Γ f (TauCeti.PDE.euclidHessian v y) = ψ y := by
  rintro ⟨v, hv⟩
  obtain ⟨hadm, heq⟩ := hv x hx
  have hpos : 0 < spectralMatrixOp Γ f (TauCeti.PDE.euclidHessian v x) := by
    rw [spectralMatrixOp_eq_apply_eigenvalues hadm.1 hadm]
    exact hΓf.2.2.2.2.1.1 _ ((mem_spectralMatrixCone_iff_eigenvalues hadm.1).mp hadm)
  linarith

end TraceAndPositivity

/-! ### 2. $1$-Dimensional Classification & Unconditional Classical Ball Dirichlet Solvability -/

section OneDimDirichlet

local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "Mat1" => Matrix (Fin 1) (Fin 1) ℝ

private lemma finOne_norm_eq_abs (x : E1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma finOne_pt_eq (x : E1) : (x 0) • (EuclideanSpace.single 0 (1 : ℝ)) = x := by
  ext i; rw [Fin.eq_zero i]; simp [EuclideanSpace.single]

/-- Classification of $1$-dimensional concave positively $1$-homogeneous spectral operators
(`\label{thm:shp-wit-1d-dirichlet}`(a)):
$\Gamma = (0, \infty)$ and $f(\lambda) = f(1) \lambda_0$. -/
theorem isConcaveHomogeneousSpectralOp_fin_one_classification {Γ : Set (Fin 1 → ℝ)}
    {f : (Fin 1 → ℝ) → ℝ} (hΓf : IsConcaveHomogeneousSpectralOp Γ f) :
    Γ = {lam : Fin 1 → ℝ | 0 < lam 0} ∧ 0 < f (fun _ ↦ 1) ∧
      ∀ lam ∈ Γ, f lam = f (fun _ ↦ 1) * lam 0 := by
  have hΓ : Γ = {lam : Fin 1 → ℝ | 0 < lam 0} := Set.ext fun lam ↦
    ⟨fun hlam ↦ by simpa using sum_pos_of_isSymmetricOpenConvexCone le_rfl hΓf.1 hlam,
     fun h0 ↦ hΓf.1.2.2.2.2.2 fun i ↦ by rwa [Fin.eq_zero i]⟩
  refine ⟨hΓ, (ones_le_sum_vecPartial hΓf (ones_mem_isSymmetricOpenConvexCone hΓf.1)).1,
    fun lam hlam ↦ ?_⟩
  have hlam0 : 0 < lam 0 := by simpa [hΓ] using hlam
  have hrep : lam = lam 0 • (fun _ : Fin 1 ↦ (1 : ℝ)) := by ext i; rw [Fin.eq_zero i]; simp
  conv_lhs => rw [hrep]
  rw [hΓf.2.2.2.2.2.2.2 hlam0 _ (ones_mem_isSymmetricOpenConvexCone hΓf.1), mul_comm]

private lemma clamp_mem_Icc {a₀ b₀ t : ℝ} (hab : a₀ ≤ b₀) : max a₀ (min t b₀) ∈ Set.Icc a₀ b₀ :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

private lemma clamp_lipschitz (a₀ b₀ : ℝ) :
    LipschitzWith 1 (fun t : ℝ ↦ max a₀ (min t b₀)) := by
  simpa only [max_comm, id_eq] using
    ((LipschitzWith.id.min_const b₀).max_const a₀).weaken le_rfl

private lemma finOne_extension_deriv {g g' : ℝ → ℝ} {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    (hg_deriv : ∀ t ∈ Set.Icc a₀ b₀, HasDerivWithinAt g (g' t) (Set.Icc a₀ b₀) t) :
    let gext : ℝ → ℝ := fun t ↦
      if t < a₀ then g a₀ + g' a₀ * (t - a₀)
      else if t ≤ b₀ then g t else g b₀ + g' b₀ * (t - b₀)
    ∀ t : ℝ, HasDerivAt gext (g' (max a₀ (min t b₀))) t := by
  intro gext t
  have ha_mem : a₀ ∈ Set.Icc a₀ b₀ := ⟨le_rfl, hab.le⟩
  have hb_mem : b₀ ∈ Set.Icc a₀ b₀ := ⟨hab.le, le_rfl⟩
  have hleft_a : ∀ s ∈ Set.Iic a₀, gext s = g a₀ + g' a₀ * (s - a₀) := fun s hs ↦ by
    rcases lt_or_eq_of_le hs with hlt | rfl
    · simp [gext, hlt]
    · simp [gext, hab.le]
  have hmid : ∀ s ∈ Set.Icc a₀ b₀, gext s = g s := fun s hs ↦ by
    simp [gext, not_lt.mpr hs.1, hs.2]
  have hright_b : ∀ s ∈ Set.Ici b₀, gext s = g b₀ + g' b₀ * (s - b₀) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hgt
    · simp [gext, not_lt.mpr hab.le]
    · simp [gext, not_lt.mpr (hab.le.trans hgt.le), not_le.mpr hgt]
  rcases lt_trichotomy t a₀ with hta | hta_eq | hta
  · have h1 : HasDerivAt (fun s ↦ g a₀ + g' a₀ * (s - a₀)) (g' a₀) t := by
      simpa using (((hasDerivAt_id t).sub_const a₀).const_mul (g' a₀)).const_add (g a₀)
    rw [show max a₀ (min t b₀) = a₀ by simp [min_eq_left (hta.le.trans hab.le), hta.le]]
    exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hta)
      fun s hs ↦ hleft_a s (le_of_lt hs))
  · rw [hta_eq]
    have h1 : HasDerivWithinAt (fun s ↦ g a₀ + g' a₀ * (s - a₀)) (g' a₀) (Set.Iic a₀) a₀ := by
      simpa using ((((hasDerivAt_id a₀).sub_const a₀).const_mul (g' a₀)).const_add (g a₀)
        ).hasDerivWithinAt
    have hL : HasDerivWithinAt gext (g' a₀) (Set.Iic a₀) a₀ :=
      h1.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall hleft_a) (hleft_a a₀ le_rfl)
    have hR : HasDerivWithinAt gext (g' a₀) (Set.Ici a₀) a₀ :=
      ((hg_deriv a₀ ha_mem).congr_of_eventuallyEq (eventually_nhdsWithin_of_forall hmid)
        (hmid a₀ ha_mem)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hab)
    rw [show max a₀ (min a₀ b₀) = a₀ by simp [hab.le]]
    simpa [Set.Iic_union_Ici] using hL.union hR
  · rcases lt_trichotomy t b₀ with htb | htb_eq | htb
    · have hIoo : Set.Ioo a₀ b₀ ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨hta, htb⟩
      rw [show max a₀ (min t b₀) = t by simp [hta.le, htb.le]]
      exact ((hg_deriv t ⟨hta.le, htb.le⟩).mono Ioo_subset_Icc_self |>.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun s hs ↦ hmid s (Ioo_subset_Icc_self hs))
        (hmid t ⟨hta.le, htb.le⟩)).hasDerivAt hIoo
    · rw [htb_eq]
      have hL : HasDerivWithinAt gext (g' b₀) (Set.Iic b₀) b₀ :=
        ((hg_deriv b₀ hb_mem).congr_of_eventuallyEq (eventually_nhdsWithin_of_forall hmid)
          (hmid b₀ hb_mem)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hab)
      have h1 : HasDerivWithinAt (fun s ↦ g b₀ + g' b₀ * (s - b₀)) (g' b₀) (Set.Ici b₀) b₀ := by
        simpa using ((((hasDerivAt_id b₀).sub_const b₀).const_mul (g' b₀)).const_add (g b₀)
          ).hasDerivWithinAt
      have hR : HasDerivWithinAt gext (g' b₀) (Set.Ici b₀) b₀ :=
        h1.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall hright_b) (hright_b b₀ le_rfl)
      rw [show max a₀ (min b₀ b₀) = b₀ by simp [hab.le]]
      simpa [Set.Iic_union_Ici] using hL.union hR
    · have h1 : HasDerivAt (fun s ↦ g b₀ + g' b₀ * (s - b₀)) (g' b₀) t := by
        simpa using (((hasDerivAt_id t).sub_const b₀).const_mul (g' b₀)).const_add (g b₀)
      rw [show max a₀ (min t b₀) = b₀ by simp [min_eq_right htb.le, hab.le]]
      exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds htb)
        fun s hs ↦ hright_b s (le_of_lt hs))

private lemma finOne_c3_hessian_eq {w : ℝ → ℝ} (hw : ContDiff ℝ 3 w) (x : E1) :
    TauCeti.PDE.euclidHessian (fun y : E1 ↦ w (y 0)) x =
      Matrix.of fun _ _ ↦ deriv (deriv w) (x 0) := by
  let L : E1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e₀ : E1 := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : L e₀ = 1 := by simp [L, e₀]
  have hdw : ∀ y : E1, fderiv ℝ (fun z : E1 ↦ w (z 0)) y e₀ = deriv w (y 0) := fun y ↦ by
    have h1 := ((hw.differentiable (by norm_num) (y 0)).hasDerivAt.hasFDerivAt.comp y
      L.hasFDerivAt).fderiv
    change fderiv ℝ (w ∘ L) y e₀ = _
    rw [h1]; simp [L, he₀]
  ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j, TauCeti.PDE.euclidHessian_apply, Matrix.of_apply]
  change fderiv ℝ (fun y : E1 ↦ fderiv ℝ (fun z : E1 ↦ w (z 0)) y e₀) x e₀ = _
  simp_rw [hdw]
  have hd_diff : Differentiable ℝ (deriv w) := hw.of_le (by norm_num) |>.differentiable_deriv_two
  have h2 := ((hd_diff (x 0)).hasDerivAt.hasFDerivAt.comp x L.hasFDerivAt).fderiv
  change fderiv ℝ ((deriv w) ∘ L) x e₀ = _
  rw [h2]; simp [L, he₀]

private lemma finOne_mat_eigenvalue (t : ℝ) (M : Mat1) (hM : M = Matrix.of fun _ _ ↦ t)
    (hM_herm : M.IsHermitian) (i : Fin 1) : hM_herm.eigenvalues i = t := by
  have heq := hM_herm.eigenvalues_eq i
  have h00 : M 0 0 = t := by rw [hM]; rfl
  have hvec : (M *ᵥ (hM_herm.eigenvectorBasis i).ofLp) 0 =
      t * (hM_herm.eigenvectorBasis i 0) := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, h00]
  have hnorm : ‖hM_herm.eigenvectorBasis i‖ = 1 :=
    hM_herm.eigenvectorBasis.orthonormal.1 i
  have heig_sq : (hM_herm.eigenvectorBasis i 0) ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq (hM_herm.eigenvectorBasis i)
    simpa [hnorm] using this.symm
  rw [RCLike.re_to_real, dotProduct, Fin.sum_univ_one, star_trivial] at heq
  rw [heq, hvec]
  calc
    hM_herm.eigenvectorBasis i 0 * (t * hM_herm.eigenvectorBasis i 0)
        = t * (hM_herm.eigenvectorBasis i 0) ^ 2 := by ring
    _ = t := by rw [heig_sq, mul_one]

private lemma finOne_c3_radial_ball_lipschitz {x₀ : E1} {R : ℝ} (hR : 0 < R) {w : ℝ → ℝ}
    (hw_c3 : ContDiff ℝ 3 w) {K : ℝ≥0} (hw_lip : LipschitzWith K (iteratedDeriv 3 w)) :
    IsC31OnClosedBall x₀ R (fun x : E1 ↦ w (x 0)) := by
  let L0 : E1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let v : E1 → ℝ := fun x ↦ w (x 0)
  have hv_c3 : ContDiff ℝ 3 v := hw_c3.comp L0.contDiff
  refine ⟨hv_c3.contDiffOn, K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hUD := uniqueDiffOn_closedBall_of_pos (n := 1) (x₀ := x₀) le_rfl hR
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hUD (hv_c3.contDiffAt.of_le le_rfl) hx,
    iteratedFDerivWithin_eq_iteratedFDeriv hUD (hv_c3.contDiffAt.of_le le_rfl) hy]
  have hcomp : ∀ z, iteratedFDeriv ℝ 3 v z =
      (iteratedFDeriv ℝ 3 w (L0 z)).compContinuousLinearMap fun _ ↦ L0 := fun z ↦
    L0.iteratedFDeriv_comp_right hw_c3 z le_rfl
  rw [dist_eq_norm, hcomp x, hcomp y,
    show (iteratedFDeriv ℝ 3 w (L0 x)).compContinuousLinearMap (fun _ ↦ L0) -
      (iteratedFDeriv ℝ 3 w (L0 y)).compContinuousLinearMap (fun _ ↦ L0) =
      (iteratedFDeriv ℝ 3 w (L0 x) - iteratedFDeriv ℝ 3 w (L0 y)).compContinuousLinearMap
        fun _ ↦ L0 by ext u; simp]
  have hL0_le : ‖L0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    rw [one_mul, finOne_norm_eq_abs]; exact le_rfl
  have hnorm1 : ‖(iteratedFDeriv ℝ 3 w (L0 x) -
      iteratedFDeriv ℝ 3 w (L0 y)).compContinuousLinearMap (fun _ ↦ L0)‖ ≤
      ‖iteratedFDeriv ℝ 3 w (L0 x) - iteratedFDeriv ℝ 3 w (L0 y)‖ := by
    have hprod : (∏ _i : Fin 3, ‖L0‖) ≤ 1 := by
      simp [Finset.prod_const, pow_le_one₀ (norm_nonneg L0) hL0_le]
    exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hprod)
  have hL0x : L0 x = x 0 := rfl
  have hL0y : L0 y = y 0 := rfl
  have hnorm2 : ‖iteratedFDeriv ℝ 3 w (L0 x) - iteratedFDeriv ℝ 3 w (L0 y)‖ =
      |iteratedDeriv 3 w (x 0) - iteratedDeriv 3 w (y 0)| := by
    rw [hL0x, hL0y, iteratedFDeriv_eq_equiv_comp]
    simp only [Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
  have hdist_g := hw_lip.dist_le_mul (x 0) (y 0)
  rw [Real.dist_eq] at hdist_g
  have hx_le : |x 0 - y 0| ≤ ‖x - y‖ := by rw [finOne_norm_eq_abs]; exact le_rfl
  rw [dist_eq_norm]
  exact hnorm1.trans (hnorm2.le.trans (hdist_g.trans
    (mul_le_mul_of_nonneg_left hx_le K.coe_nonneg)))

private lemma finOne_c11_ext_c3 {a₀ b₀ : ℝ} (hab : a₀ < b₀) {g g' : ℝ → ℝ}
    (hg_deriv : ∀ t ∈ Set.Icc a₀ b₀, HasDerivWithinAt g (g' t) (Set.Icc a₀ b₀) t)
    {Kg : ℝ≥0} (hg'_lip : LipschitzOnWith Kg g' (Set.Icc a₀ b₀)) (va vb : ℝ) :
    ∃ w : ℝ → ℝ, ContDiff ℝ 3 w ∧
      (∀ t ∈ Set.Ioo a₀ b₀, deriv (deriv w) t = g t) ∧
      LipschitzWith Kg (iteratedDeriv 3 w) ∧ w a₀ = va ∧ w b₀ = vb := by
  let gext : ℝ → ℝ := fun t ↦
    if t < a₀ then g a₀ + g' a₀ * (t - a₀)
    else if t ≤ b₀ then g t else g b₀ + g' b₀ * (t - b₀)
  let gext' : ℝ → ℝ := fun t ↦ g' (max a₀ (min t b₀))
  have hgext'_lip : LipschitzWith Kg gext' := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    have h1 := hg'_lip.dist_le_mul (max a₀ (min s b₀)) (clamp_mem_Icc hab.le)
      (max a₀ (min t b₀)) (clamp_mem_Icc hab.le)
    have h2 : dist (max a₀ (min s b₀)) (max a₀ (min t b₀)) ≤ dist s t := by
      simpa only [NNReal.coe_one, one_mul] using (clamp_lipschitz a₀ b₀).dist_le_mul s t
    exact h1.trans (mul_le_mul_of_nonneg_left h2 Kg.coe_nonneg)
  have hgext_deriv : ∀ t : ℝ, HasDerivAt gext (gext' t) t :=
    finOne_extension_deriv hab hg_deriv
  have hgext_c1 : ContDiff ℝ 1 gext := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hgext_deriv t).differentiableAt,
     by simp_rw [show deriv gext = gext' from funext fun t ↦ (hgext_deriv t).deriv]
        exact hgext'_lip.continuous⟩
  let G₁ : ℝ → ℝ := fun t ↦ ∫ s in a₀..t, gext s
  let G₂ : ℝ → ℝ := fun t ↦ ∫ s in a₀..t, G₁ s
  have hG₁_deriv : ∀ t : ℝ, HasDerivAt G₁ (gext t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hgext_c1.continuous.intervalIntegrable _ _)
      (hgext_c1.continuous.stronglyMeasurableAtFilter _ _) hgext_c1.continuous.continuousAt
  have hdG₁ : deriv G₁ = gext := funext fun t ↦ (hG₁_deriv t).deriv
  have hG₁_c1 : ContDiff ℝ 1 G₁ := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hG₁_deriv t).differentiableAt, hdG₁ ▸ hgext_c1.continuous⟩
  have hG₁_c2 : ContDiff ℝ 2 G₁ := by
    rw [show (2 : ℕ∞ω) = ((1 + 1 : ℕ) : ℕ∞ω) from rfl,
      contDiff_nat_succ_iff_contDiff_one_iteratedDeriv, iteratedDeriv_one, hdG₁]
    exact ⟨hG₁_c1, hgext_c1⟩
  have hG₂_deriv : ∀ t : ℝ, HasDerivAt G₂ (G₁ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hG₁_c2.continuous.intervalIntegrable _ _)
      (hG₁_c2.continuous.stronglyMeasurableAtFilter _ _) hG₁_c2.continuous.continuousAt
  have hdG₂ : deriv G₂ = G₁ := funext fun t ↦ (hG₂_deriv t).deriv
  have hG₂_c1 : ContDiff ℝ 1 G₂ := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hG₂_deriv t).differentiableAt, hdG₂ ▸ hG₁_c2.continuous⟩
  have hG₂_c2 : ContDiff ℝ 2 G₂ := by
    rw [show (2 : ℕ∞ω) = ((1 + 1 : ℕ) : ℕ∞ω) from rfl,
      contDiff_nat_succ_iff_contDiff_one_iteratedDeriv, iteratedDeriv_one, hdG₂]
    exact ⟨hG₂_c1, hG₁_c2.of_le (by norm_num)⟩
  have hG₂_c3 : ContDiff ℝ 3 G₂ := by
    rw [show (3 : ℕ∞ω) = ((2 + 1 : ℕ) : ℕ∞ω) from rfl,
      contDiff_nat_succ_iff_contDiff_one_iteratedDeriv,
      show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hdG₂, hdG₁]
    exact ⟨hG₂_c2, hgext_c1⟩
  set m : ℝ := (vb - G₂ b₀ - va) / (b₀ - a₀)
  set cb : ℝ := va - m * a₀
  let w : ℝ → ℝ := fun t ↦ G₂ t + m * t + cb
  have hw_c3 : ContDiff ℝ 3 w := (hG₂_c3.add (contDiff_const.mul contDiff_id)).add contDiff_const
  have hdw1 : ∀ s, HasDerivAt w (G₁ s + m) s := fun s ↦ by
    simpa [w] using ((hG₂_deriv s).add ((hasDerivAt_id s).const_mul m)).add_const cb
  have hdw1' : deriv w = fun s ↦ G₁ s + m := funext fun s ↦ (hdw1 s).deriv
  have hw_d2 : ∀ t, deriv (deriv w) t = gext t := fun t ↦ by
    rw [hdw1']
    simpa using ((hG₁_deriv t).add_const m).deriv
  have hw_d3 : iteratedDeriv 3 w = gext' := funext fun t ↦ by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
      show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (deriv w) = gext from funext hw_d2]
    exact (hgext_deriv t).deriv
  have hG₂a : G₂ a₀ = 0 := intervalIntegral.integral_same
  refine ⟨w, hw_c3, fun t ht ↦ ?_, hw_d3 ▸ hgext'_lip, ?_, ?_⟩
  · rw [hw_d2]; simp [gext, not_lt.mpr ht.1.le, ht.2.le]
  · dsimp [w, cb]; rw [hG₂a, zero_add]; ring
  · dsimp [w, cb, m]; field_simp [show b₀ - a₀ ≠ 0 from (sub_pos.mpr hab).ne']; ring

/-- Unconditional $1$-dimensional $C^{3,1}(\overline{B_R(x_0)})$ ball Dirichlet solvability
(`\label{thm:shp-wit-1d-dirichlet}`(b)). -/
theorem exists_ball_spectralMatrixOp_fin_one {Γ : Set (Fin 1 → ℝ)} {f : (Fin 1 → ℝ) → ℝ}
    (hΓf : IsConcaveHomogeneousSpectralOp Γ f) {x₀ : E1} {R : ℝ} (hR : 0 < R)
    {ψ φ : E1 → ℝ} (hψ_reg : IsC11OnClosedBall x₀ R ψ)
    (hψ_pos : ∀ x ∈ Metric.closedBall x₀ R, 0 < ψ x) :
    ∃ v : E1 → ℝ, IsC31OnClosedBall x₀ R v ∧
      (∀ x ∈ Metric.ball x₀ R, TauCeti.PDE.euclidHessian v x ∈ spectralMatrixCone Γ ∧
        spectralMatrixOp Γ f (TauCeti.PDE.euclidHessian v x) = ψ x) ∧
      ∀ z ∈ Metric.sphere x₀ R, v z = φ z := by
  classical
  obtain ⟨hΓ, hc₀_pos, hf_eq⟩ := isConcaveHomogeneousSpectralOp_fin_one_classification hΓf
  set c₀ : ℝ := f (fun _ ↦ 1)
  set a₀ : ℝ := x₀ 0 - R
  set b₀ : ℝ := x₀ 0 + R
  have hab : a₀ < b₀ := by dsimp [a₀, b₀]; linarith
  let e₀ : E1 := EuclideanSpace.single 0 (1 : ℝ)
  let pt : ℝ → E1 := fun t ↦ t • e₀
  have hpt_ball : ∀ t, pt t ∈ Metric.closedBall x₀ R ↔ t ∈ Set.Icc a₀ b₀ := fun t ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, finOne_norm_eq_abs]
    have h0 : (pt t - x₀) 0 = t - x₀ 0 := by simp [pt, e₀, EuclideanSpace.single]
    rw [h0, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> dsimp [a₀, b₀] at * <;> constructor <;> linarith
  have hpt_open : ∀ t, pt t ∈ Metric.ball x₀ R ↔ t ∈ Set.Ioo a₀ b₀ := fun t ↦ by
    rw [Metric.mem_ball, dist_eq_norm, finOne_norm_eq_abs]
    have h0 : (pt t - x₀) 0 = t - x₀ 0 := by simp [pt, e₀, EuclideanSpace.single]
    rw [h0, abs_lt]
    constructor <;> rintro ⟨h1, h2⟩ <;> dsimp [a₀, b₀] at * <;> constructor <;> linarith
  obtain ⟨hψ_cd, Kψ, hψ_lip⟩ := hψ_reg
  let g : ℝ → ℝ := fun t ↦ ψ (pt t) / c₀
  let g' : ℝ → ℝ := fun t ↦ fderivWithin ℝ ψ (Metric.closedBall x₀ R) (pt t) e₀ / c₀
  have hg_deriv : ∀ t ∈ Set.Icc a₀ b₀, HasDerivWithinAt g (g' t) (Set.Icc a₀ b₀) t := fun t ht ↦ by
    have hpt_at : HasDerivWithinAt pt e₀ (Set.Icc a₀ b₀) t := by
      simpa using ((hasDerivAt_id t).smul_const e₀).hasDerivWithinAt
    have hψ_at : HasFDerivWithinAt ψ (fderivWithin ℝ ψ (Metric.closedBall x₀ R) (pt t))
        (Metric.closedBall x₀ R) (pt t) :=
      (hψ_cd.differentiableOn one_ne_zero (pt t) ((hpt_ball t).mpr ht)).hasFDerivWithinAt
    simpa [g, g'] using (hψ_at.comp_hasDerivWithinAt t hpt_at
      (fun s hs ↦ (hpt_ball s).mpr hs)).div_const c₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hg'_lip : LipschitzOnWith (Kψ / c₀.toNNReal) g' (Set.Icc a₀ b₀) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    have hc₀_eq : (c₀.toNNReal : ℝ) = c₀ := Real.coe_toNNReal _ hc₀_pos.le
    rw [Real.dist_eq, NNReal.coe_div, hc₀_eq, show g' s - g' t =
      (fderivWithin ℝ ψ (Metric.closedBall x₀ R) (pt s) -
        fderivWithin ℝ ψ (Metric.closedBall x₀ R) (pt t)) e₀ / c₀ by simp [g', sub_div]]
    rw [abs_div, abs_of_pos hc₀_pos, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc₀_pos]
    have h1 : |(fderivWithin ℝ ψ (Metric.closedBall x₀ R) (pt s) -
        fderivWithin ℝ ψ (Metric.closedBall x₀ R) (pt t)) e₀| ≤
        ‖fderivWithin ℝ ψ (Metric.closedBall x₀ R) (pt s) -
          fderivWithin ℝ ψ (Metric.closedBall x₀ R) (pt t)‖ * ‖e₀‖ := by
      simpa only [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm
        (fderivWithin ℝ ψ (Metric.closedBall x₀ R) (pt s) -
          fderivWithin ℝ ψ (Metric.closedBall x₀ R) (pt t)) e₀
    rw [he₀_norm, mul_one] at h1
    have h2 : dist (pt s) (pt t) = dist s t := by
      rw [dist_eq_norm, finOne_norm_eq_abs, show (pt s - pt t) 0 = s - t by
        simp [pt, e₀, EuclideanSpace.single], Real.dist_eq]
    have h3 := hψ_lip.dist_le_mul (pt s) ((hpt_ball s).mpr hs) (pt t) ((hpt_ball t).mpr ht)
    rw [dist_eq_norm, h2] at h3
    exact (h1.trans h3).trans_eq (by ring)
  obtain ⟨w, hw_c3, hw_d2, hw_lip, hwa, hwb⟩ :=
    finOne_c11_ext_c3 hab hg_deriv hg'_lip (φ (pt a₀)) (φ (pt b₀))
  let v : E1 → ℝ := fun x ↦ w (x 0)
  refine ⟨v, finOne_c3_radial_ball_lipschitz hR hw_c3 hw_lip, fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · have hpt_x : pt (x 0) = x := finOne_pt_eq x
    have hx' : pt (x 0) ∈ Metric.ball x₀ R := hpt_x.symm ▸ hx
    have hx0 : x 0 ∈ Set.Ioo a₀ b₀ := (hpt_open (x 0)).mp hx'
    have hH : TauCeti.PDE.euclidHessian v x = Matrix.of fun _ _ ↦ ψ x / c₀ := by
      rw [finOne_c3_hessian_eq hw_c3 x, hw_d2 (x 0) hx0]
      dsimp [g]; rw [hpt_x]
    have hH_herm : (TauCeti.PDE.euclidHessian v x).IsHermitian := by
      rw [hH, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; rfl
    have hH_eig : ∀ i : Fin 1, hH_herm.eigenvalues i = ψ x / c₀ := fun i ↦
      finOne_mat_eigenvalue (ψ x / c₀) _ hH hH_herm i
    have hadm : TauCeti.PDE.euclidHessian v x ∈ spectralMatrixCone Γ := by
      rw [mem_spectralMatrixCone_iff_eigenvalues hH_herm, hΓ, mem_ofPred_eq, hH_eig 0]
      exact div_pos (hψ_pos x (Metric.ball_subset_closedBall hx)) hc₀_pos
    refine ⟨hadm, ?_⟩
    rw [spectralMatrixOp_eq_apply_eigenvalues hH_herm hadm,
      hf_eq _ ((mem_spectralMatrixCone_iff_eigenvalues hH_herm).mp hadm), hH_eig 0]
    exact mul_div_cancel₀ _ hc₀_pos.ne'
  · have hzs : z 0 = a₀ ∨ z 0 = b₀ := by
      rw [Metric.mem_sphere, dist_eq_norm, finOne_norm_eq_abs, abs_eq hR.le] at hz
      have hz' : z 0 - x₀ 0 = R ∨ z 0 - x₀ 0 = -R := hz
      dsimp [a₀, b₀]; rcases hz' with h | h <;> [right; left] <;> linarith
    rcases hzs with hza | hzb
    · have hzp : pt a₀ = z := by rw [← hza]; exact finOne_pt_eq z
      dsimp [v]; rw [hza, hwa, hzp]
    · have hzp : pt b₀ = z := by rw [← hzb]; exact finOne_pt_eq z
      dsimp [v]; rw [hzb, hwb, hzp]

end OneDimDirichlet

/-! ### 3. Low-Dimensional Small-Perturbation Bounds & Sharpness Counterexamples -/

section SmallPerturbationAndSharpness

/-- Unconditional $0$-dimensional small-perturbation $C^{2,\alpha}$ bound
(`\label{prop:shp-wit-1d-small-perturbation}`(a)). -/
theorem hasC2AlphaBound_zero_dim (α : ℝ) {u : EuclideanSpace ℝ (Fin 0) → ℝ}
    (hu : |u 0| ≤ 1) :
    HasC2AlphaBound α (Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) (1 / 2)) u 1 := by
  have hconst : u = fun _ ↦ u 0 := funext fun x ↦ by rw [Subsingleton.elim x 0]
  rw [hconst]
  refine ⟨contDiffOn_const, fun x _ ↦ ⟨hu, by simp, ?_⟩, fun x _ y _ ↦ ?_⟩
  · have hm : (TauCeti.PDE.euclidHessian (fun _ : EuclideanSpace ℝ (Fin 0) ↦ u 0) x) = 0 :=
      TauCeti.PDE.euclidHessian_const _ _
    simp [hm]
  · simp only [TauCeti.PDE.euclidHessian_const, sub_self, matFrobNorm_zero]
    exact mul_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg _) _)

private lemma finOne_mat_of_apply (t : ℝ) :
    Matrix.of (fun _ _ : Fin 1 ↦ t) = t • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp

private lemma isHermitian_finOne (M : Matrix (Fin 1) (Fin 1) ℝ) : M.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j; simp [Fin.eq_zero i, Fin.eq_zero j]

private lemma finOne_neg_elliptic_sign {F : Matrix (Fin 1) (Fin 1) ℝ → ℝ}
    (hF_ell : IsSymmDegenerateElliptic F) (hF_unif : IsUniformlyEllipticNearZero F)
    (hF0 : F 0 = 0) {t : ℝ} (ht : t < 0) :
    F (t • (1 : Matrix (Fin 1) (Fin 1) ℝ)) < 0 := by
  obtain ⟨ρ, hρ, lam, hlam, _, _, hbd⟩ := hF_unif
  set s : ℝ := min (-t) (ρ / 2)
  have hs_pos : 0 < s := lt_min (neg_pos.mpr ht) (half_pos hρ)
  have hs_le_neg : s ≤ -t := min_le_left _ _
  have hs_le_rho : s ≤ ρ / 2 := min_le_right _ _
  have hM_norm : matFrobNorm (-(s • (1 : Matrix (Fin 1) (Fin 1) ℝ))) ≤ ρ := by
    rw [matFrobNorm_neg, matFrobNorm_smul, abs_of_pos hs_pos]
    have h1 : matFrobNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
      rw [matFrobNorm_def]; simp
    rw [h1, mul_one]; linarith
  have hS_norm : matFrobNorm (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ≤ ρ := by
    rw [matFrobNorm_smul, abs_of_pos hs_pos, show matFrobNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1
      by rw [matFrobNorm_def]; simp, mul_one]; linarith
  have hS_psd : (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_finOne _) fun x ↦ by
      simp only [Matrix.smul_mulVec, dotProduct, Fin.sum_univ_one, Matrix.one_mulVec,
        smul_eq_mul, star_trivial, Pi.smul_apply]
      calc (0 : ℝ) ≤ s * (x 0) ^ 2 := mul_nonneg hs_pos.le (sq_nonneg _)
        _ = x 0 * (s * x 0) := by ring
  have h1 := (hbd (-(s • 1)) (s • 1) (isHermitian_finOne _) hM_norm hS_psd hS_norm).1
  rw [neg_add_cancel, hF0, zero_sub, show (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)).trace = s by simp]
    at h1
  have hneg_s : F (-(s • 1)) < 0 := by linarith [mul_pos hlam hs_pos]
  have hdiff_psd : (((-s - t) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_finOne _) fun x ↦ by
      have hnn : 0 ≤ -s - t := by linarith
      simp only [Matrix.smul_mulVec, dotProduct, Fin.sum_univ_one, Matrix.one_mulVec,
        smul_eq_mul, star_trivial, Pi.smul_apply]
      calc (0 : ℝ) ≤ (-s - t) * (x 0) ^ 2 := mul_nonneg hnn (sq_nonneg _)
        _ = x 0 * ((-s - t) * x 0) := by ring
  have h2 := hF_ell (t • 1) (isHermitian_finOne _) _ hdiff_psd
  rw [← add_smul, show t + (-s - t) = -s by ring, neg_smul] at h2
  exact h2.trans_lt hneg_s

private lemma finOne_convexOn_ordered_seg {F : Matrix (Fin 1) (Fin 1) ℝ → ℝ}
    (hF_ell : IsSymmDegenerateElliptic F) (hF_unif : IsUniformlyEllipticNearZero F)
    (hF0 : F 0 = 0) {u : EuclideanSpace ℝ (Fin 1) → ℝ} (hu_cont : ContinuousOn u (Metric.ball 0 1))
    (hsub : IsMatrixViscositySubsolution F (Metric.ball 0 1) u) {x₁ x₂ a b : ℝ}
    (hx₁ : x₁ ∈ Set.Ioo (-1 : ℝ) 1) (hx₂ : x₂ ∈ Set.Ioo (-1 : ℝ) 1) (hx_lt : x₁ < x₂)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    u ((a * x₁ + b * x₂) • EuclideanSpace.single 0 (1 : ℝ)) ≤
      a * u (x₁ • EuclideanSpace.single 0 (1 : ℝ)) +
        b * u (x₂ • EuclideanSpace.single 0 (1 : ℝ)) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let pt : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ t • e₀
  let φ : ℝ → ℝ := fun t ↦ u (pt t)
  have hpt_ball : ∀ t, pt t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ↔
      t ∈ Set.Ioo (-1 : ℝ) 1 := fun t ↦ by
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
    simp [pt, e₀, Real.sqrt_sq_eq_abs, abs_lt]
  change φ (a * x₁ + b * x₂) ≤ a * φ x₁ + b * φ x₂
  by_contra hcontra; push Not at hcontra
  set t₀ : ℝ := a * x₁ + b * x₂
  have hdx : 0 < x₂ - x₁ := sub_pos.mpr hx_lt
  have ht₀_oo : t₀ ∈ Set.Ioo x₁ x₂ := by
    have hsub1 : t₀ - x₁ = b * (x₂ - x₁) := by
      dsimp [t₀]; rw [show a = 1 - b by linarith]; ring
    have hsub2 : x₂ - t₀ = a * (x₂ - x₁) := by
      dsimp [t₀]; rw [show b = 1 - a by linarith]; ring
    exact ⟨sub_pos.mp (hsub1 ▸ mul_pos hb hdx), sub_pos.mp (hsub2 ▸ mul_pos ha hdx)⟩
  let L : ℝ → ℝ := fun t ↦ ((x₂ - t) * φ x₁ + (t - x₁) * φ x₂) / (x₂ - x₁)
  have hL_t₀ : L t₀ = a * φ x₁ + b * φ x₂ := by
    have ha' : a = (x₂ - t₀) / (x₂ - x₁) := by
      rw [eq_div_iff hdx.ne']; dsimp [t₀]; rw [show b = 1 - a by linarith]; ring
    have hb' : b = (t₀ - x₁) / (x₂ - x₁) := by
      rw [eq_div_iff hdx.ne']; dsimp [t₀]; rw [show a = 1 - b by linarith]; ring
    dsimp [L]; rw [ha', hb']; ring
  set m : ℝ := φ t₀ - L t₀
  have hm_pos : 0 < m := sub_pos.mpr (hL_t₀ ▸ hcontra)
  set δ : ℝ := m / ((x₂ - x₁) ^ 2 + 1)
  have hδ_pos : 0 < δ := div_pos hm_pos (by positivity)
  let Φ : ℝ → ℝ := fun t ↦ φ t - L t - δ * ((x₂ - t) * (t - x₁))
  have hIcc_sub : Set.Icc x₁ x₂ ⊆ Set.Ioo (-1 : ℝ) 1 :=
    fun t ht ↦ ⟨hx₁.1.trans_le ht.1, ht.2.trans_lt hx₂.2⟩
  have hΦ_cont : ContinuousOn Φ (Set.Icc x₁ x₂) := by
    refine ((hu_cont.comp (continuous_id.smul continuous_const).continuousOn
      fun t ht ↦ (hpt_ball t).mpr (hIcc_sub ht)).sub ?_).sub ?_
    · exact Continuous.continuousOn (by fun_prop)
    · exact Continuous.continuousOn (by fun_prop)
  obtain ⟨y, hy_mem, hy_max⟩ := isCompact_Icc.exists_isMaxOn ⟨x₁, le_rfl, hx_lt.le⟩ hΦ_cont
  have hΦ_x₁ : Φ x₁ = 0 := by dsimp [Φ, L]; field_simp [hdx.ne']; ring
  have hΦ_x₂ : Φ x₂ = 0 := by dsimp [Φ, L]; field_simp [hdx.ne']; ring
  have hΦ_t₀ : 0 < Φ t₀ := by
    have hquad_le : (x₂ - t₀) * (t₀ - x₁) ≤ (x₂ - x₁) ^ 2 := by
      have h1 : 0 ≤ x₂ - t₀ := (sub_pos.mpr ht₀_oo.2).le
      have h2 : 0 ≤ t₀ - x₁ := (sub_pos.mpr ht₀_oo.1).le
      nlinarith
    have hdm : δ * ((x₂ - t₀) * (t₀ - x₁)) < m := by
      have hlt1 : (x₂ - t₀) * (t₀ - x₁) < (x₂ - x₁) ^ 2 + 1 := by linarith
      have := mul_lt_mul_of_pos_left hlt1 hδ_pos
      dsimp [δ] at this
      rwa [div_mul_cancel₀ _ (by positivity : ((x₂ - x₁) ^ 2 + 1 : ℝ) ≠ 0)] at this
    dsimp [Φ, m]; linarith
  have hy_oo : y ∈ Set.Ioo x₁ x₂ := by
    refine ⟨lt_of_le_of_ne hy_mem.1 (fun heq ↦ ?_), lt_of_le_of_ne hy_mem.2 (fun heq ↦ ?_)⟩
    · have hle := hy_max ⟨ht₀_oo.1.le, ht₀_oo.2.le⟩
      rw [← heq, hΦ_x₁] at hle; exact hΦ_t₀.not_ge hle
    · have hle := hy_max ⟨ht₀_oo.1.le, ht₀_oo.2.le⟩
      rw [heq, hΦ_x₂] at hle; exact hΦ_t₀.not_ge hle
  set c_p : ℝ := (φ x₂ - φ x₁) / (x₂ - x₁) + δ * (x₁ + x₂ - 2 * y)
  let p : EuclideanSpace ℝ (Fin 1) := c_p • e₀
  let M : Matrix (Fin 1) (Fin 1) ℝ := (-2 * δ) • 1
  have htouch : ∀ᶠ x in 𝓝 (pt y), u x ≤ matQuadPoly (u (pt y)) p M (pt y) x := by
    have hpre : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹' Set.Ioo x₁ x₂ ∈ 𝓝 (pt y) :=
      ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous.isOpen_preimage _
        isOpen_Ioo).mem_nhds (by simpa [pt, e₀, EuclideanSpace.single] using hy_oo)
    refine Filter.eventually_of_mem hpre fun x hx_oo ↦ ?_
    have hx_eq : x = pt (x 0) := (finOne_pt_eq x).symm
    have hmx := hy_max ⟨hx_oo.1.le, hx_oo.2.le⟩
    dsimp [Φ, φ] at hmx
    have hxpt0 : (pt (x 0)) 0 = x 0 := by simp [pt, e₀, EuclideanSpace.single]
    have hmx' : u x - L (x 0) - δ * ((x₂ - x 0) * (x 0 - x₁)) ≤
        u (pt y) - L y - δ * ((x₂ - y) * (y - x₁)) := by
      rw [hx_eq]; simpa [hxpt0] using hmx
    have hquad : matQuadPoly (u (pt y)) p M (pt y) x - u (pt y) =
        (L (x 0) - L y) + δ * ((x₂ - x 0) * (x 0 - x₁) - (x₂ - y) * (y - x₁)) := by
      have hinner : inner ℝ p (x - pt y) = c_p * (x 0 - y) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [p, pt, e₀, EuclideanSpace.single, dotProduct, mul_comm]
      have hsum : ∑ i : Fin 1, ∑ j : Fin 1, M i j * (x - pt y) i * (x - pt y) j =
          (-2 * δ) * (x 0 - y) ^ 2 := by
        simp [M, pt, e₀, EuclideanSpace.single, sq]; ring
      rw [matQuadPoly_def, hinner, hsum]
      dsimp [L, c_p]
      field_simp [hdx.ne']; ring
    linarith [hmx', hquad]
  have hpos := hsub (pt y) ((hpt_ball y).mpr (hIcc_sub hy_mem)) p M (isHermitian_finOne M) htouch
  have hneg := finOne_neg_elliptic_sign hF_ell hF_unif hF0 (t := -2 * δ) (by linarith)
  exact (hpos.trans_lt hneg).false

private lemma finOne_convexOn_of_isMatrixViscositySolution
    {F : Matrix (Fin 1) (Fin 1) ℝ → ℝ} (hF_ell : IsSymmDegenerateElliptic F)
    (hF_unif : IsUniformlyEllipticNearZero F) (hF0 : F 0 = 0)
    {u : EuclideanSpace ℝ (Fin 1) → ℝ} (hu_cont : ContinuousOn u (Metric.ball 0 1))
    (hsub : IsMatrixViscositySubsolution F (Metric.ball 0 1) u) :
    ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1) (fun t : ℝ ↦ u (t • EuclideanSpace.single 0 (1 : ℝ))) := by
  refine ⟨convex_Ioo (-1) 1, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · obtain rfl : a = 1 := by linarith
    simp
  rcases lt_trichotomy x₁ x₂ with hx_lt | rfl | hx_gt
  · simpa only [smul_eq_mul] using
      finOne_convexOn_ordered_seg hF_ell hF_unif hF0 hu_cont hsub hx₁ hx₂ hx_lt ha_pos hb_pos hab
  · simp only [smul_eq_mul]
    rw [← add_mul, hab, one_mul, ← add_mul, hab, one_mul]
  · simpa only [smul_eq_mul, add_comm (a * x₁), add_comm (a * u _)] using
      finOne_convexOn_ordered_seg hF_ell hF_unif hF0 hu_cont hsub hx₂ hx₁ hx_gt hb_pos ha_pos
        (by linarith)

private lemma affine_of_convex_concave_Ioo {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1) φ)
    (hconc : ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1) (fun t ↦ -φ t)) :
    ∃ m : ℝ, ∀ t ∈ Set.Ioo (-1 : ℝ) 1, φ t = φ 0 + m * t := by
  have heq : ∀ x y a b : ℝ, x ∈ Set.Ioo (-1 : ℝ) 1 → y ∈ Set.Ioo (-1 : ℝ) 1 →
      0 ≤ a → 0 ≤ b → a + b = 1 → φ (a * x + b * y) = a * φ x + b * φ y :=
    fun x y a b hx hy ha hb hab ↦
      le_antisymm (by simpa [smul_eq_mul] using hconv.2 hx hy ha hb hab)
        (by have hc := hconc.2 hx hy ha hb hab; simp only [smul_eq_mul] at hc; linarith)
  set m : ℝ := 2 * (φ (1 / 2) - φ 0)
  refine ⟨m, fun t ht ↦ ?_⟩
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · set a : ℝ := (-t) / (1 / 2 - t)
    set b : ℝ := (1 / 2) / (1 / 2 - t)
    have hden : 0 < 1 / 2 - t := by linarith
    have hab1 : a + b = 1 := by
      dsimp [a, b]; rw [← add_div, show -t + 1 / 2 = 1 / 2 - t by ring, div_self hden.ne']
    have h0eq := heq (1 / 2) t a b hhalf ht (div_nonneg (by linarith) hden.le)
      (div_nonneg (by norm_num) hden.le) hab1
    rw [show a * (1 / 2) + b * t = 0 by dsimp [a, b]; ring] at h0eq
    have hfin : (1 / 2 - t) * φ 0 = (-t) * φ (1 / 2) + (1 / 2) * φ t := by
      have ha_mul : (1 / 2 - t) * a = -t := by dsimp [a]; exact mul_div_cancel₀ _ hden.ne'
      have hb_mul : (1 / 2 - t) * b = 1 / 2 := by dsimp [b]; exact mul_div_cancel₀ _ hden.ne'
      calc (1 / 2 - t) * φ 0
          = (1 / 2 - t) * (a * φ (1 / 2) + b * φ t) := congrArg ((1 / 2 - t) * ·) h0eq
        _ = ((1 / 2 - t) * a) * φ (1 / 2) + ((1 / 2 - t) * b) * φ t := by ring
        _ = (-t) * φ (1 / 2) + (1 / 2) * φ t := by rw [ha_mul, hb_mul]
    dsimp [m]; linarith
  · simp
  · rcases le_or_gt t (1 / 2) with ht12 | ht12
    · have hteq := heq 0 (1 / 2) (1 - 2 * t) (2 * t) h0 hhalf (by linarith) (by linarith) (by ring)
      rw [show (1 - 2 * t) * 0 + (2 * t) * (1 / 2) = t by ring] at hteq
      rw [hteq]; dsimp [m]; ring
    · have hheq := heq 0 t (1 - 1 / (2 * t)) (1 / (2 * t)) h0 ht
        (by rw [sub_nonneg, div_le_one (by linarith)]; linarith) (by positivity) (by ring)
      rw [show (1 - 1 / (2 * t)) * 0 + (1 / (2 * t)) * t = 1 / 2 by
        field_simp [ht0.ne']; ring] at hheq
      have hfin := congrArg ((2 * t) * ·) hheq
      field_simp [ht0.ne'] at hfin
      dsimp [m]; linarith

/-- Unconditional $1$-dimensional viscosity rigidity: any continuous viscosity solution on $B_1(0)$
is affine on $B_1(0)$ (`\label{prop:shp-wit-1d-small-perturbation}`(b)). -/
theorem affine_of_isMatrixViscositySolution_fin_one {F : Matrix (Fin 1) (Fin 1) ℝ → ℝ}
    (hF_ell : IsSymmDegenerateElliptic F) (hF_unif : IsUniformlyEllipticNearZero F)
    (hF0 : F 0 = 0) {u : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hu_cont : ContinuousOn u (Metric.ball 0 1))
    (hvisc : IsMatrixViscositySolution F (Metric.ball 0 1) u) :
    ∃ m : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, u x = u 0 + m * x 0 := by
  have hconv := finOne_convexOn_of_isMatrixViscositySolution hF_ell hF_unif hF0 hu_cont hvisc.1
  let Fneg : Matrix (Fin 1) (Fin 1) ℝ → ℝ := fun M ↦ -F (-M)
  have hFneg_ell : IsSymmDegenerateElliptic Fneg := fun M hM N hN ↦ by
    dsimp [Fneg]; rw [neg_le_neg_iff]
    have h1 := hF_ell (-(M + N)) (hM.add hN.1).neg N hN
    rwa [show -(M + N) + N = -M by abel] at h1
  have hFneg_unif : IsUniformlyEllipticNearZero Fneg := by
    obtain ⟨ρ, hρ, lam, hlam, Lam, hLam, hbd⟩ := hF_unif
    refine ⟨ρ / 2, half_pos hρ, lam, hlam, Lam, hLam, fun M N hM hMn hN hNn ↦ ?_⟩
    have hM' : (-(M + N)).IsHermitian := (hM.add hN.1).neg
    have hM'n : matFrobNorm (-(M + N)) ≤ ρ := by
      rw [matFrobNorm_neg]
      exact (matFrobNorm_add_le M N).trans (by linarith)
    have hbd' := hbd (-(M + N)) N hM' hM'n hN (hNn.trans (by linarith))
    rw [show -(M + N) + N = -M by abel] at hbd'
    dsimp [Fneg]; constructor <;> linarith [hbd'.1, hbd'.2]
  have hFneg_0 : Fneg 0 = 0 := by simp [Fneg, hF0]
  have hconc := finOne_convexOn_of_isMatrixViscositySolution hFneg_ell hFneg_unif hFneg_0
    hu_cont.neg (isMatrixViscositySubsolution_neg hvisc.2)
  obtain ⟨m, hm⟩ := affine_of_convex_concave_Ioo hconv hconc
  refine ⟨m, fun x hx ↦ ?_⟩
  have hx0 : x 0 ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, finOne_norm_eq_abs, abs_lt] at hx; exact hx
  have hres := hm (x 0) hx0
  simpa [finOne_pt_eq x] using hres

/-- Unconditional $1$-dimensional small-perturbation $C^{2,\alpha}$ bound
(`\label{prop:shp-wit-1d-small-perturbation}`(b)). -/
theorem hasC2AlphaBound_fin_one {F : Matrix (Fin 1) (Fin 1) ℝ → ℝ}
    (hF_ell : IsSymmDegenerateElliptic F) (hF_unif : IsUniformlyEllipticNearZero F)
    (hF0 : F 0 = 0) (α : ℝ) {u : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hu_cont : ContinuousOn u (Metric.ball 0 1))
    (hvisc : IsMatrixViscositySolution F (Metric.ball 0 1) u)
    (hu_small : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, |u x| ≤ 1 / 3) :
    HasC2AlphaBound α (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)) u 1 := by
  obtain ⟨m, hm⟩ := affine_of_isMatrixViscositySolution_fin_one hF_ell hF_unif hF0 hu_cont hvisc
  let p34 : EuclideanSpace ℝ (Fin 1) := (3 / 4 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  let m34 : EuclideanSpace ℝ (Fin 1) := (-3 / 4 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  have hp34_mem : p34 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [Metric.mem_ball, dist_zero_right, finOne_norm_eq_abs]
    simp [p34, EuclideanSpace.single, abs_of_pos]; norm_num
  have hm34_mem : m34 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [Metric.mem_ball, dist_zero_right, finOne_norm_eq_abs]
    simp [m34, EuclideanSpace.single]; norm_num
  have hp34_eq := hm p34 hp34_mem
  have hm34_eq := hm m34 hm34_mem
  have hm_abs : |m| ≤ 1 := by
    have hdiff : m * (3 / 2 : ℝ) = u p34 - u m34 := by
      rw [hp34_eq, hm34_eq]
      simp [p34, m34, EuclideanSpace.single]; ring
    have hle : |m * (3 / 2 : ℝ)| ≤ 2 / 3 := by
      rw [hdiff]
      exact (abs_sub _ _).trans (by linarith [hu_small p34 hp34_mem, hu_small m34 hm34_mem])
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at hle
    linarith
  let L0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ u 0 + m * x 0
  have hv_cd : ContDiff ℝ 2 v := contDiff_const.add (contDiff_const.mul L0.contDiff)
  have hsub1 : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) ⊆ Metric.ball 0 1 :=
    Metric.ball_subset_ball (by norm_num)
  have heq_on : Set.EqOn u v (Metric.ball 0 1) := fun x hx ↦ hm x hx
  have huv1 : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, u =ᶠ[𝓝 z] v := fun z hz ↦
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) heq_on
  have hv_fd : ∀ z, HasFDerivAt v (m • L0) z := fun z ↦
    (L0.hasFDerivAt.const_mul m).const_add (u 0)
  have hhess : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
      TauCeti.PDE.euclidHessian u x = 0 := fun x hx ↦ by
    have hf_eq : (fun z ↦ fderiv ℝ u z (EuclideanSpace.single 0 1)) =ᶠ[𝓝 x] fun _ ↦ m := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
      rw [(huv1 z hz).fderiv_eq, (hv_fd z).fderiv]
      simp [L0]
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, TauCeti.PDE.euclidHessian_apply, hf_eq.fderiv_eq]
    simp
  refine ⟨(hv_cd.contDiffOn).congr (fun x hx ↦ hm x (hsub1 hx)), fun x hx ↦ ?_,
    fun x hx y hy ↦ ?_⟩
  · have hfd : fderiv ℝ u x = m • L0 := by
      rw [(huv1 x (hsub1 hx)).fderiv_eq, (hv_fd x).fderiv]
    have hfd_norm : ‖fderiv ℝ u x‖ ≤ 1 := by
      rw [hfd]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
      rw [smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, one_mul, finOne_norm_eq_abs]
      change |m| * |z 0| ≤ |z 0|
      exact mul_le_of_le_one_left (abs_nonneg _) hm_abs
    refine ⟨(hu_small x (hsub1 hx)).trans (by norm_num), hfd_norm, ?_⟩
    simp [hhess x (hsub1 hx)]
  · rw [hhess x (hsub1 hx), hhess y (hsub1 hy), sub_self, matFrobNorm_zero, one_mul]
    exact Real.rpow_nonneg (norm_nonneg _) _

/-- Sharpness of uniform ellipticity near $0$ in Savin's small-perturbation theorem
(`\label{prop:shp-wit-sharpness-counterexamples}`): $F(M) = M_{00}$ is $C^\infty$, continuous,
degenerate elliptic, and vanishes at $0$, yet $u(x_0, x_1) = \frac{c_1}{2}|x_1|$ solves
$F(D^2 u) = 0$ on $B_1(0)$ with $|u| \le c_1$ while failing differentiability at $0 \in B_{1/2}(0)$.
-/
theorem linear00_not_contDiff_two_sol {c₁ : ℝ} (hc₁ : 0 < c₁) :
    let F : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun M ↦ M 0 0
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (c₁ / 2) * |x 1|
    ContDiff ℝ (⊤ : ℕ∞) F ∧ IsSymmDegenerateElliptic F ∧ F 0 = 0 ∧ Continuous u ∧
      IsMatrixViscositySolution F (Metric.ball 0 1) u ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |u x| ≤ c₁) ∧
      ¬ DifferentiableAt ℝ u 0 ∧
      ∀ α C, ¬ HasC2AlphaBound α (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) u C := by
  intro F u
  let F_lin : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := F, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F := F_lin.contDiff
  have hF_ell : IsSymmDegenerateElliptic F := fun M _ N hN ↦ by
    have h00 : 0 ≤ N 0 0 := by
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hN).2 (Pi.single 0 (1 : ℝ))
      simpa [dotProduct, Matrix.mulVec, star_trivial] using h
    change M 0 0 ≤ M 0 0 + N 0 0; linarith
  have hu_cont : Continuous u := by fun_prop
  have hline_min : ∀ x₀ : EuclideanSpace ℝ (Fin 2), ∀ (p : EuclideanSpace ℝ (Fin 2))
      (M : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ),
      (∀ᶠ x in 𝓝 x₀, s * u x ≤ s * matQuadPoly (u x₀) p M x₀ x) → 0 ≤ s * M 0 0 := by
    intro x₀ p M s htouch
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x₀ + t • EuclideanSpace.single 0 (1 : ℝ)
    have hγ_cont : ContinuousAt γ 0 := ((continuous_const.add
      (continuous_id.smul continuous_const))).continuousAt
    have hγ0 : γ 0 = x₀ := by simp [γ]
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), s * u x₀ ≤ s * (u x₀ + p 0 * t + (1 / 2) * M 0 0 * t ^ 2) := by
      refine (hγ_cont.eventually (hγ0.symm ▸ htouch)).mono fun t ht ↦ ?_
      have hu_eq : u (γ t) = u x₀ := by simp [u, γ, EuclideanSpace.single]
      have hp_eq : inner ℝ p (γ t - x₀) = p 0 * t := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [γ, dotProduct, EuclideanSpace.single, mul_comm]
      have hM_eq : ∑ i : Fin 2, ∑ j : Fin 2, M i j * (γ t - x₀) i * (γ t - x₀) j =
          M 0 0 * t ^ 2 := by
        rw [Fin.sum_univ_two]
        simp [γ, EuclideanSpace.single, sq]; ring
      rw [hγ0, hu_eq, matQuadPoly_def, hp_eq, hM_eq] at ht
      exact le_trans ht (le_of_eq (by ring))
    let q : ℝ → ℝ := fun t ↦ s * p 0 * t + (1 / 2) * (s * M 0 0) * t ^ 2
    have hq_min : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ q t := h1.mono fun t ht ↦ by dsimp [q]; linarith
    by_contra hlt; push Not at hlt
    have hq_zero : s * p 0 = 0 := by
      have hplus : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ s * p 0 + (1 / 2) * (s * M 0 0) * t := by
        filter_upwards [hq_min.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
        have : t * (s * p 0 + (1 / 2) * (s * M 0 0) * t) = q t := by dsimp [q]; ring
        rw [← this] at ht; exact nonneg_of_mul_nonneg_right ht ht0
      have hminus : ∀ᶠ t in 𝓝[<] (0 : ℝ), s * p 0 + (1 / 2) * (s * M 0 0) * t ≤ 0 := by
        filter_upwards [hq_min.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
        have : (s * p 0 + (1 / 2) * (s * M 0 0) * t) * t = q t := by dsimp [q]; ring
        rw [← this] at ht; exact nonpos_of_mul_nonneg_left ht ht0
      have hlim1 : Tendsto (fun t ↦ s * p 0 + (1 / 2) * (s * M 0 0) * t) (𝓝[>] 0) (𝓝 (s * p 0)) :=
        by
          have hct : ContinuousAt (fun t : ℝ ↦ s * p 0 + (1 / 2) * (s * M 0 0) * t) 0 :=
            by fun_prop
          simpa using hct.tendsto.mono_left nhdsWithin_le_nhds
      have hlim2 : Tendsto (fun t ↦ s * p 0 + (1 / 2) * (s * M 0 0) * t) (𝓝[<] 0) (𝓝 (s * p 0)) :=
        by
          have hct : ContinuousAt (fun t : ℝ ↦ s * p 0 + (1 / 2) * (s * M 0 0) * t) 0 :=
            by fun_prop
          simpa using hct.tendsto.mono_left nhdsWithin_le_nhds
      linarith [ge_of_tendsto hlim1 hplus, le_of_tendsto hlim2 hminus]
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hq_min
    have hhalf := hball (y := δ / 2) (by simp [abs_of_pos hδ, half_lt_self hδ])
    dsimp [q] at hhalf; rw [hq_zero, zero_mul, zero_add] at hhalf
    nlinarith [sq_pos_of_pos (half_pos hδ)]
  have hvisc : IsMatrixViscositySolution F (Metric.ball 0 1) u :=
    ⟨fun x₀ _ p M _ ht ↦ by simpa using hline_min x₀ p M 1 (by simpa using ht),
     fun x₀ _ p M _ ht ↦ by
       have h0 := hline_min x₀ p M (-1) (ht.mono fun _ h ↦ by linarith)
       linarith⟩
  have hsmall : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |u x| ≤ c₁ := fun x hx ↦ by
    have hx1 : |x 1| ≤ 1 := by
      have hlt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
      exact (PiLp.norm_apply_le x 1).trans hlt.le
    rw [show u x = (c₁ / 2) * |x 1| from rfl, abs_mul, abs_abs, abs_of_pos (half_pos hc₁)]
    nlinarith
  have hnot_diff : ¬ DifferentiableAt ℝ u 0 := fun hdiff ↦ by
    have hcd : HasDerivAt (fun t : ℝ ↦ (c₁ / 2) * |t|)
        (fderiv ℝ u 0 (EuclideanSpace.single 1 (1 : ℝ))) 0 := by
      let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
      have he₁ : HasDerivAt (fun t : ℝ ↦ t • e₁) e₁ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const e₁
      have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) he₁ (zero_smul ℝ e₁).symm
      exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
        change (c₁ / 2) * |t| = (c₁ / 2) * |(t • e₁) 1|
        rw [PiLp.smul_apply, smul_eq_mul]
        simp [e₁])
    set d : ℝ := fderiv ℝ u 0 (EuclideanSpace.single 1 (1 : ℝ))
    have hsl := hasDerivAt_iff_tendsto_slope.mp hcd
    have hR : Tendsto (fun t : ℝ ↦ (c₁ / 2 : ℝ)) (𝓝[>] 0) (𝓝 d) :=
      (hsl.mono_left (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt ht)).congr'
        (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
          rw [slope_def_field, abs_zero, mul_zero, sub_zero, sub_zero, abs_of_pos ht,
            mul_div_cancel_right₀ _ ht.ne'])
    have hL : Tendsto (fun t : ℝ ↦ -(c₁ / 2 : ℝ)) (𝓝[<] 0) (𝓝 d) :=
      (hsl.mono_left (nhdsWithin_mono _ fun _ ht ↦ ne_of_lt ht)).congr'
        (eventually_nhdsWithin_of_forall fun t (ht : t < 0) ↦ by
          rw [slope_def_field, abs_zero, mul_zero, sub_zero, sub_zero, abs_of_neg ht]
          dsimp only; rw [mul_neg, neg_div, mul_div_cancel_right₀ _ ht.ne])
    have hdR : c₁ / 2 = d := tendsto_nhds_unique tendsto_const_nhds hR
    have hdL : -(c₁ / 2) = d := tendsto_nhds_unique tendsto_const_nhds hL
    linarith
  exact ⟨hF_cd, hF_ell, rfl, hu_cont, hvisc, hsmall, hnot_diff, fun α C ⟨hcd, _⟩ ↦
    hnot_diff ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))).differentiableAt (by norm_num))⟩

/-- Sharpness of right-hand side nonnegativity ($c < 0$) for viscosity Alexandrov regularity
(`\label{prop:shp-wit-sharpness-counterexamples}`): no continuous viscosity supersolution of
$F_{\Gamma,f}(D^2 u) - c = 0$ exists on $B_R(x_0)$ when $c < 0$ and $f \ge 0$ on $\Gamma$. -/
theorem not_exists_continuousOn_viscositySupersolution_of_neg {n : ℕ} {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf_nn : ∀ lam ∈ Γ, 0 ≤ f lam) {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hR : 0 < R) {c : ℝ} (hc : c < 0) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (Metric.ball x₀ R)) :
    ¬ IsMatrixViscositySupersolution (fun M ↦ spectralMatrixOp Γ f M - c)
      (Metric.ball x₀ R) u := by
  intro hsup
  set r : ℝ := R / 2
  have hr_pos : 0 < r := half_pos hR
  have hcb_sub : Metric.closedBall x₀ r ⊆ Metric.ball x₀ R :=
    Metric.closedBall_subset_ball (by dsimp [r]; linarith)
  obtain ⟨zmin, _, hmin⟩ := (isCompact_closedBall x₀ r).exists_isMinOn
    ⟨x₀, Metric.mem_closedBall_self hr_pos.le⟩ (hu_cont.mono hcb_sub)
  set m₀ : ℝ := u zmin
  set A : ℝ := (max (u x₀ - m₀) 0 + 1) / r ^ 2
  have hA_pos : 0 < A := div_pos (by linarith [le_max_right (u x₀ - m₀) 0]) (sq_pos_of_pos hr_pos)
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x + A * ‖x - x₀‖ ^ 2
  have hφ_cont : ContinuousOn φ (Metric.closedBall x₀ r) :=
    (hu_cont.mono hcb_sub).add (continuous_const.mul
      ((continuous_id.sub continuous_const).norm.pow 2)).continuousOn
  obtain ⟨y, hy_mem, hy_min⟩ := (isCompact_closedBall x₀ r).exists_isMinOn
    ⟨x₀, Metric.mem_closedBall_self hr_pos.le⟩ hφ_cont
  have hy_ball : y ∈ Metric.ball x₀ r := by
    rcases eq_or_lt_of_le (Metric.mem_closedBall.mp hy_mem) with hdist | hdist
    · have h1 : u x₀ = φ x₀ := by simp [φ]
      have h2 : φ y ≥ m₀ + A * r ^ 2 := by
        have hm : m₀ ≤ u y := hmin hy_mem
        have hdn : ‖y - x₀‖ = r := by simpa [dist_eq_norm] using hdist
        dsimp [φ]; rw [hdn]; linarith
      have h3 : φ y ≤ φ x₀ := hy_min (Metric.mem_closedBall_self hr_pos.le)
      have h4 : A * r ^ 2 = max (u x₀ - m₀) 0 + 1 := by
        dsimp [A]; exact div_mul_cancel₀ _ (sq_pos_of_pos hr_pos).ne'
      linarith [le_max_left (u x₀ - m₀) 0]
    · exact Metric.mem_ball.mpr hdist
  set p : EuclideanSpace ℝ (Fin n) := (-2 * A) • (y - x₀)
  set M : Matrix (Fin n) (Fin n) ℝ := (-2 * A) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [M]
  have htouch : ∀ᶠ x in 𝓝 y, matQuadPoly (u y) p M y x ≤ u x := by
    refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy_ball) fun x hx ↦ ?_
    have hle := hy_min (Metric.ball_subset_closedBall hx)
    have hnorm : ‖x - x₀‖ ^ 2 - ‖y - x₀‖ ^ 2 =
        2 * inner ℝ (y - x₀) (x - y) + ‖x - y‖ ^ 2 := by
      have hsplit : x - x₀ = (y - x₀) + (x - y) := by abel
      rw [hsplit, norm_add_sq_real]; ring
    have hMsum : ∑ i : Fin n, ∑ j : Fin n, M i j * (x - y) i * (x - y) j =
        (-2 * A) * ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [M, Real.norm_eq_abs, sq, mul_assoc]
      · intro j _ hji; simp [M, hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hp_in : inner ℝ p (x - y) = (-2 * A) * inner ℝ (y - x₀) (x - y) := by
      simp [p, inner_smul_left]
    dsimp [φ] at hle
    rw [matQuadPoly_def, hp_in, hMsum]
    nlinarith [hnorm]
  have hF_le := hsup y (hcb_sub (Metric.ball_subset_closedBall hy_ball)) p M hM_herm htouch
  have hF_nn : 0 ≤ spectralMatrixOp Γ f M := by
    by_cases hM : (isHermitian_spectralSymmPart M).eigenvalues ∈ Γ
    · rw [spectralMatrixOp_of_mem hM]; exact hf_nn _ hM
    · rw [spectralMatrixOp_of_notMem hM]
  linarith

end SmallPerturbationAndSharpness

end PaperLib.PDE
