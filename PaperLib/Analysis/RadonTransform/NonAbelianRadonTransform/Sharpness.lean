/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonAbelianRadonTransform.GaugeEquivalence

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Sharpness Counterexamples for Planar Non-Abelian Radon Uniqueness

Establishes all four sharpness counterexamples demonstrating optimality of the hypotheses and
gauge-quotiented conclusion of Eskin's planar non-Abelian Radon uniqueness theorem, proved
unconditionally under standard Lean axioms:

1. **Non-zero pure-gauge connection**: for rank $n \ge 1$, a nonzero smooth compactly supported
   pure-gauge connection $(B_1, B_2, 0)$ gauge equivalent to $(0, 0, 0)$ with $S = I_n$ on
   $\mathbb{R}^2 \times \mathbb{S}^1$.
2. **Single-direction insufficiency**: for rank $n \ge 1$, a nonzero smooth compactly supported
   pure-Higgs field $(0, 0, A_0)$ not planar gauge equivalent to $(0, 0, 0)$ whose Radon transform
   along $e_1 = (1, 0)$ is identically $I_n$.
3. **Single-ray $2\pi$ phase wrapping in $\mathrm{SO}(2)$ and $\mathrm{SO}(3)$**: along any
   $(x_0, \xi_0) \in \mathbb{R}^2 \times \mathbb{S}^1$, a nonnegative smooth compactly supported
   bump $\varphi$ with $\varphi(x_0) > 0$ and $\int_{\mathbb{R}} \varphi(x_0 + t\xi_0)\,dt = 2\pi$
   such that $S(0, 0, \varphi J_k)(x_0, \xi_0) = I_k$ for $k \in \{2, 3\}$.
4. **Non-compact-support failure on $\mathbb{R}^2 \times \mathbb{S}^1$**: the smooth bounded
   nonzero connection $(A_1, 0, 0)$ with $A_1(x_1, x_2) = \frac{2}{1 + x_1^2} J_2$ whose incoming
   $\mathrm{SO}(2)$ fundamental matrix exists globally with incoming limit $I_2$ and
   $S(A_1, 0, 0) \equiv I_2$ everywhere, yet admits no planar or cocompact-decay gauge to $0$.

## Main definitions

- `PaperLib.MeasureTheory.so2Generator`, `PaperLib.MeasureTheory.so3GeneratorZ`: canonical
  $2 \times 2$ and $3 \times 3$ skew-symmetric rotation generators $J_2$ and $J_3$.
- `PaperLib.MeasureTheory.arctanConnectionA₁`: smooth bounded non-compactly-supported connection
  component $A_1(x_1, x_2) = \frac{2}{1 + x_1^2} J_2$.

## Main results

- `PaperLib.MeasureTheory.so2Generator_transpose`, `PaperLib.MeasureTheory.so2Generator_ne_zero`,
  `PaperLib.MeasureTheory.norm_so2Generator`, `PaperLib.MeasureTheory.exp_smul_so2Generator`,
  `PaperLib.MeasureTheory.so3GeneratorZ_transpose`, `PaperLib.MeasureTheory.so3GeneratorZ_ne_zero`,
  `PaperLib.MeasureTheory.exp_smul_so3GeneratorZ`: skew-symmetry, norms, and matrix exponentials
  of $J_2$ and $J_3$.
- `PaperLib.MeasureTheory.planarNonAbelianRadonTransform_zero`: triviality of $S(0, 0, 0)$.
- `PaperLib.MeasureTheory.exists_nonzero_pureGauge_planarNonAbelianRadonTransform_eq_one`,
  `PaperLib.MeasureTheory.exists_nonzero_pureHiggs_horizontal_nonAbelianRadonTransform_eq_one`,
  `PaperLib.MeasureTheory.exists_nonneg_bump_phaseWrapping_so2_so3`: compactly supported
  pure-gauge, single-direction, and $2\pi$ phase-wrapping sharpness counterexamples.
- `PaperLib.MeasureTheory.contDiff_arctanConnectionA₁`,
  `PaperLib.MeasureTheory.arctanConnectionA₁_ne_zero`,
  `PaperLib.MeasureTheory.norm_arctanConnectionA₁_le`: smoothness, nonvanishing, and boundedness
  of $A_1$.
- `PaperLib.MeasureTheory.nonCompactSupport_counterexample_hasRayFundamentalMatrix`,
  `PaperLib.MeasureTheory.nonCompactSupport_counterexample_rayFundamentalMatrix_mem_so2`,
  `PaperLib.MeasureTheory.nonCompactSupport_counterexample_tendsto_atBot`,
  `PaperLib.MeasureTheory.nonCompactSupport_counterexample_hasNonAbelianRadonTransform`,
  `PaperLib.MeasureTheory.nonCompactSupport_counterexample_planarNonAbelianRadonTransform_eq_one`,
  `PaperLib.MeasureTheory.nonCompactSupport_counterexample_not_cocompactGauge`,
  `PaperLib.MeasureTheory.nonCompactSupport_counterexample_not_isPlanarGaugeEquivalent_zero_left`,
  `PaperLib.MeasureTheory.nonCompactSupport_counterexample_not_isPlanarGaugeEquivalent`:
  non-compact-support counterexample with $S(A_1, 0, 0) \equiv I_2$ and no trivializing gauge.

## References

- R. G. Novikov, *On determination of a gauge field on $\mathbb{R}^d$ from its non-Abelian Radon
  transform along oriented straight lines*, J. Inst. Math. Jussieu **1** (2002), no. 4, 559–629,
  doi:10.1017/s1474748002000166.
- L. Zalcman, *Uniqueness and nonuniqueness for the Radon transform*, Bull. London Math. Soc.
  **14** (1982), no. 3, 241–245, doi:10.1112/blms/14.3.241.
- P. Kuchment, *The Radon Transform and Medical Imaging*, SIAM, Philadelphia, 2013,
  doi:10.1137/1.9781611973297.
- S. Helgason, *Integral Geometry and Radon Transforms*, Springer, New York, 2010,
  doi:10.1007/978-1-4419-6055-9.

## Tags

non-abelian radon transform, sharpness, counterexample, pure gauge, phase wrapping, compact support
-/

public section

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory Set Filter intervalIntegral
open scoped Matrix Matrix.Norms.L2Operator Topology

/-! ### 1. Private Analytical and Matrix Helpers -/

section PrivateHelpers

private noncomputable def matrixEntryCLE (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] (Fin n → Fin n → ℝ) :=
  ({ toFun := fun M i j ↦ M i j, invFun := Matrix.of, left_inv := fun _ ↦ rfl,
     right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] (Fin n → Fin n → ℝ)).toContinuousLinearEquiv

private lemma hasDerivAt_matrix_of {n : ℕ} {f : ℝ → Fin n → Fin n → ℝ}
    {f' : Fin n → Fin n → ℝ} {t : ℝ}
    (hf : ∀ i j : Fin n, HasDerivAt (fun s : ℝ ↦ f s i j) (f' i j) t) :
    HasDerivAt (fun s : ℝ ↦ Matrix.of (f s)) (Matrix.of f') t := by
  have hp : HasFDerivAt (fun s : ℝ ↦ f s) _ t :=
    hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ (hf i j).hasFDerivAt
  have hd := ((matrixEntryCLE n).symm.hasFDerivAt.comp t hp).hasDerivAt
  refine hd.congr_deriv ?_
  have hsym : ∀ v : Fin n → Fin n → ℝ, (matrixEntryCLE n).symm v = Matrix.of v := fun _ ↦ rfl
  ext i j
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hsym]
  simp

private lemma contDiff_fderiv_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) :=
  contDiff_iff_forall_nat_le.mpr fun m _ ↦
    (hf.of_le (by exact_mod_cast le_top : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).fderiv_right
      le_rfl

private lemma fderiv_eq_zero_of_eq_zero_outside
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {R : ℝ} (hR : ∀ y, R ≤ ‖y‖ → f y = 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : R + 1 ≤ ‖x‖) : fderiv ℝ f x = 0 := by
  have hev : f =ᶠ[nhds x] 0 := by
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy
    have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by simpa [sub_add_cancel] using norm_add_le y (x - y)
    exact hR y (by linarith)
  rw [hev.fderiv_eq]
  simp

private lemma hasCompactSupport_of_norm_ge_zero {F : Type*} [Zero F]
    {f : EuclideanSpace ℝ (Fin 2) → F} (R : ℝ) (hf : ∀ x, R ≤ ‖x‖ → f x = 0) :
    HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) R) ?_
  intro x hx
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  exact hx (hf x (le_of_lt (not_le.mp hlt)))

private lemma hasCompactSupport_of_abs_ge_zero {F : Type*} [Zero F] {g : ℝ → F} (L : ℝ)
    (hg : ∀ τ : ℝ, L ≤ |τ| → g τ = 0) : HasCompactSupport g := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -L) (b := L)) ?_
  intro τ hτ
  rw [Function.mem_support] at hτ
  by_contra hm
  apply hτ
  apply hg
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hm
  rcases hm with h | h <;>
    [exact (by linarith : L ≤ -τ).trans (neg_le_abs τ); exact h.le.trans (le_abs_self τ)]

private lemma intervalIntegral_neg_to_pos_eq_integral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F} {L : ℝ} (hL : 0 ≤ L) (hg : ∀ τ : ℝ, L ≤ |τ| → g τ = 0) :
    ∫ τ in (-L)..L, g τ = ∫ τ : ℝ, g τ := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ ↦ hg τ ?_
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hτ
  rcases hτ with h | h <;>
    [exact (by linarith : L ≤ -τ).trans (neg_le_abs τ); exact h.le.trans (le_abs_self τ)]

private noncomputable def stdUnitBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private lemma stdUnitBump_zero_of_one_le_norm {x : EuclideanSpace ℝ (Fin 2)} (hx : 1 ≤ ‖x‖) :
    (stdUnitBump : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 :=
  stdUnitBump.zero_of_le_dist (by simpa [stdUnitBump, dist_zero_right] using hx)

private lemma exists_fderiv_stdUnitBump_e₀_ne_zero :
    ∃ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (stdUnitBump : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single 0 1) ≠ 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  by_contra hzero
  push Not at hzero
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (stdUnitBump : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    stdUnitBump.contDiff
  let γ : ℝ → ℝ := fun t ↦ stdUnitBump (t • e₀)
  have hγ : ∀ t : ℝ, HasDerivAt γ 0 t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ s • e₀) e₀ t := by
      simpa using (hasDerivAt_id t).smul_const e₀
    have hd := (hcd.differentiable (by decide) (t • e₀)).hasFDerivAt.comp_hasDerivAt t hlin
    rwa [hzero (t • e₀)] at hd
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hγ t).differentiableAt)
    (fun t ↦ (hγ t).deriv) 0 1
  have h0 : γ 0 = 1 := by
    simpa [γ] using stdUnitBump.one_of_mem_closedBall
      (Metric.mem_closedBall_self stdUnitBump.rIn_pos.le)
  have h1 : γ 1 = 0 := stdUnitBump_zero_of_one_le_norm (by simp [e₀])
  linarith

private lemma stdUnitBump_deriv_smul_one_props {n : ℕ} (v : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦
      fderiv ℝ (stdUnitBump : EuclideanSpace ℝ (Fin 2) → ℝ) x v •
        (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
    HasCompactSupport (fun x ↦
      fderiv ℝ (stdUnitBump : EuclideanSpace ℝ (Fin 2) → ℝ) x v •
        (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hfd_cd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (stdUnitBump : EuclideanSpace ℝ (Fin 2) → ℝ)) :=
    contDiff_fderiv_real stdUnitBump.contDiff
  refine ⟨((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp hfd_cd).smul contDiff_const,
    hasCompactSupport_of_norm_ge_zero 2 fun x hx ↦ ?_⟩
  rw [fderiv_eq_zero_of_eq_zero_outside (R := 1) (fun _ hy ↦ stdUnitBump_zero_of_one_le_norm hy)
      (by linarith),
    zero_apply, zero_smul]

private lemma stdUnitBump_deriv_e₀_smul_one_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    (fun x ↦ fderiv ℝ (stdUnitBump : EuclideanSpace ℝ (Fin 2) → ℝ) x
      (EuclideanSpace.single 0 1) • (1 : Matrix (Fin n) (Fin n) ℝ)) ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := exists_fderiv_stdUnitBump_e₀_ne_zero
  intro h0
  have hel := congrFun (congrFun (congrFun h0 x₀) ⟨0, hn⟩) ⟨0, hn⟩
  simp only [Pi.zero_apply, Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at hel
  exact hx₀ hel

private lemma planarNonAbelianRadonTransform_pureHiggs_smul_eq_exp {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ_c : Continuous φ)
    {L : ℝ} (hL : 0 ≤ L) (x₀ ξ₀ : EuclideanSpace ℝ (Fin 2))
    (hsupp : ∀ τ : ℝ, L ≤ |τ| → φ (x₀ + τ • ξ₀) = 0) (M : Matrix (Fin n) (Fin n) ℝ) :
    planarNonAbelianRadonTransform 0 0 (fun x ↦ φ x • M) x₀ ξ₀ =
      NormedSpace.exp ((∫ t : ℝ, φ (x₀ + t • ξ₀)) • M) := by
  rw [planarNonAbelianRadonTransform_apply]
  refine nonAbelianRadonTransform_eq_exp_of_smul (hφ_c.comp (by fun_prop)) hL hsupp ?_
  intro τ
  simp [planarConnectionHiggsPotential_apply]

end PrivateHelpers

/-! ### 2. Canonical Skew-Symmetric Generators and Matrix Exponentials -/

section SkewGenerators

/-- Canonical $2 \times 2$ skew-symmetric generator $J_2 = \begin{pmatrix} 0 & -1 \\ 1 & 0
\end{pmatrix} \in \mathfrak{so}(2)$. -/
@[expose] def so2Generator : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, -1], ![1, 0]]

/-- Definitional unfolding of `PaperLib.MeasureTheory.so2Generator`. -/
lemma so2Generator_def : so2Generator = Matrix.of ![![0, -1], ![1, 0]] := rfl

/-- Skew-symmetry $J_2^T = -J_2$. -/
@[simp, grind =]
theorem so2Generator_transpose : so2Generatorᵀ = -so2Generator := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [so2Generator_def]

/-- Nonvanishing of `so2Generator`. -/
theorem so2Generator_ne_zero : so2Generator ≠ 0 := by
  intro h0
  have h10 := congrFun (congrFun h0 1) 0
  simp [so2Generator_def] at h10

/-- Operator norm $\|J_2\| = 1$. -/
theorem norm_so2Generator : ‖so2Generator‖ = 1 := by
  have htr : so2Generatorᴴ * so2Generator = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [so2Generator_def, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply,
        Fin.sum_univ_two]
  have hsq : ‖so2Generator‖ * ‖so2Generator‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self so2Generator, htr,
      ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    simp [pi_norm_const]
  nlinarith [norm_nonneg so2Generator]

/-- Matrix exponential $\exp(\theta J_2) = \begin{pmatrix} \cos\theta & -\sin\theta \\
\sin\theta & \cos\theta \end{pmatrix}$. -/
@[simp, grind =]
theorem exp_smul_so2Generator (θ : ℝ) :
    NormedSpace.exp (θ • so2Generator) =
      Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := by
  let W₁ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ NormedSpace.exp (t • so2Generator)
  let W₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ Matrix.of ![![Real.cos t, -Real.sin t], ![Real.sin t, Real.cos t]]
  have hW₁ : ∀ t : ℝ, HasDerivAt W₁ (so2Generator * W₁ t) t := fun t ↦ by
    simpa [W₁] using hasDerivAt_exp_smul_const' so2Generator t
  have hW₂ : ∀ t : ℝ, HasDerivAt W₂ (so2Generator * W₂ t) t := fun t ↦ by
    have hel : ∀ i j : Fin 2, HasDerivAt (fun s ↦ W₂ s i j) ((so2Generator * W₂ t) i j) t := by
      intro i j
      fin_cases i <;> fin_cases j
      · simpa [W₂, so2Generator_def, Matrix.mul_apply, Fin.sum_univ_two] using
          Real.hasDerivAt_cos t
      · have hneg : HasDerivAt (fun s ↦ -Real.sin s) (-Real.cos t) t :=
          (Real.hasDerivAt_sin t).neg
        simpa [W₂, so2Generator_def, Matrix.mul_apply, Fin.sum_univ_two] using hneg
      · simpa [W₂, so2Generator_def, Matrix.mul_apply, Fin.sum_univ_two] using
          Real.hasDerivAt_sin t
      · simpa [W₂, so2Generator_def, Matrix.mul_apply, Fin.sum_univ_two] using
          Real.hasDerivAt_cos t
    exact (hasDerivAt_matrix_of hel).congr_deriv (by ext i j; rfl)
  have hr : W₁ 0 = W₂ 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W₁, W₂]
  exact congrFun (eq_of_matrix_ode_ivp continuous_const hW₁ hW₂ hr) θ

/-- Canonical $3 \times 3$ skew-symmetric generator $J_3 = \begin{pmatrix} 0 & -1 & 0 \\
1 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix} \in \mathfrak{so}(3)$. -/
@[expose] def so3GeneratorZ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]]

/-- Definitional unfolding of `PaperLib.MeasureTheory.so3GeneratorZ`. -/
lemma so3GeneratorZ_def :
    so3GeneratorZ = Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]] := rfl

/-- Skew-symmetry $J_3^T = -J_3$. -/
@[simp, grind =]
theorem so3GeneratorZ_transpose : so3GeneratorZᵀ = -so3GeneratorZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [so3GeneratorZ_def]

/-- Nonvanishing of `so3GeneratorZ`. -/
theorem so3GeneratorZ_ne_zero : so3GeneratorZ ≠ 0 := by
  intro h0
  have h10 := congrFun (congrFun h0 1) 0
  simp [so3GeneratorZ_def] at h10

/-- Matrix exponential $\exp(\theta J_3) = \begin{pmatrix} \cos\theta & -\sin\theta & 0 \\
\sin\theta & \cos\theta & 0 \\ 0 & 0 & 1 \end{pmatrix}$. -/
@[simp, grind =]
theorem exp_smul_so3GeneratorZ (θ : ℝ) :
    NormedSpace.exp (θ • so3GeneratorZ) =
      Matrix.of ![![Real.cos θ, -Real.sin θ, 0], ![Real.sin θ, Real.cos θ, 0], ![0, 0, 1]] := by
  let W₁ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ NormedSpace.exp (t • so3GeneratorZ)
  let W₂ : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun t ↦ Matrix.of ![![Real.cos t, -Real.sin t, 0], ![Real.sin t, Real.cos t, 0], ![0, 0, 1]]
  have hW₁ : ∀ t : ℝ, HasDerivAt W₁ (so3GeneratorZ * W₁ t) t := fun t ↦ by
    simpa [W₁] using hasDerivAt_exp_smul_const' so3GeneratorZ t
  have hW₂ : ∀ t : ℝ, HasDerivAt W₂ (so3GeneratorZ * W₂ t) t := fun t ↦ by
    have hel : ∀ i j : Fin 3, HasDerivAt (fun s ↦ W₂ s i j) ((so3GeneratorZ * W₂ t) i j) t := by
      intro i j
      fin_cases i <;> fin_cases j
      · simpa [W₂, so3GeneratorZ_def, Matrix.mul_apply, Fin.sum_univ_three] using
          Real.hasDerivAt_cos t
      · have hneg : HasDerivAt (fun s ↦ -Real.sin s) (-Real.cos t) t :=
          (Real.hasDerivAt_sin t).neg
        simpa [W₂, so3GeneratorZ_def, Matrix.mul_apply, Fin.sum_univ_three] using hneg
      · simpa [W₂, so3GeneratorZ_def, Matrix.mul_apply, Fin.sum_univ_three] using
          hasDerivAt_const t (0 : ℝ)
      · simpa [W₂, so3GeneratorZ_def, Matrix.mul_apply, Fin.sum_univ_three] using
          Real.hasDerivAt_sin t
      · simpa [W₂, so3GeneratorZ_def, Matrix.mul_apply, Fin.sum_univ_three] using
          Real.hasDerivAt_cos t
      · simpa [W₂, so3GeneratorZ_def, Matrix.mul_apply, Fin.sum_univ_three] using
          hasDerivAt_const t (0 : ℝ)
      · simpa [W₂, so3GeneratorZ_def, Matrix.mul_apply, Fin.sum_univ_three] using
          hasDerivAt_const t (0 : ℝ)
      · simpa [W₂, so3GeneratorZ_def, Matrix.mul_apply, Fin.sum_univ_three] using
          hasDerivAt_const t (0 : ℝ)
      · simpa [W₂, so3GeneratorZ_def, Matrix.mul_apply, Fin.sum_univ_three] using
          hasDerivAt_const t (1 : ℝ)
    exact (hasDerivAt_matrix_of hel).congr_deriv (by ext i j; rfl)
  have hr : W₁ 0 = W₂ 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W₁, W₂]
  exact congrFun (eq_of_matrix_ode_ivp continuous_const hW₁ hW₂ hr) θ

private lemma exp_two_pi_smul_so2Generator :
    NormedSpace.exp ((2 * Real.pi) • so2Generator) = 1 := by
  rw [exp_smul_so2Generator, Real.cos_two_pi, Real.sin_two_pi, neg_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma exp_neg_two_pi_smul_so2Generator :
    NormedSpace.exp ((-2 * Real.pi) • so2Generator) = 1 := by
  rw [exp_smul_so2Generator, show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring,
    Real.cos_neg, Real.sin_neg, Real.cos_two_pi, Real.sin_two_pi, neg_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma exp_pi_smul_so2Generator :
    NormedSpace.exp (Real.pi • so2Generator) = -1 := by
  rw [exp_smul_so2Generator, Real.cos_pi, Real.sin_pi, neg_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma exp_two_pi_smul_so3GeneratorZ :
    NormedSpace.exp ((2 * Real.pi) • so3GeneratorZ) = 1 := by
  rw [exp_smul_so3GeneratorZ, Real.cos_two_pi, Real.sin_two_pi, neg_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end SkewGenerators

/-! ### 3. Parts (1)–(3): Pure Gauge, Single Direction, and Phase Wrapping -/

section PartsOneToThree

/-- The trivial planar connection-plus-Higgs triple $(0, 0, 0)$ has non-Abelian Radon transform
identically equal to $I_n$ for every $(x, \xi) \in \mathbb{R}^2 \times \mathbb{R}^2$. -/
theorem planarNonAbelianRadonTransform_zero {n : ℕ} (x ξ : EuclideanSpace ℝ (Fin 2)) :
    planarNonAbelianRadonTransform
      (0 : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ) 0 0 x ξ = 1 := by
  rw [planarNonAbelianRadonTransform_apply, planarConnectionHiggsPotential_zero_zero,
    pureHiggsPotential_zero]
  refine nonAbelianRadonTransform_eq_of_tendsto ?_
  have hrf : ∀ s : ℝ,
      rayFundamentalMatrix
        (0 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ)
        (x + s • ξ) ξ = 1 :=
    fun s ↦ rayFundamentalMatrix_eq_of_tendsto (by simp)
  simp only [hrf]
  exact tendsto_const_nhds

/-- **Part (1) — Non-zero pure-gauge connection**: for every rank $n \ge 1$, there exist smooth
compactly supported connection fields $(B_1, B_2)$ with $B_1 \ne 0$ and $(B_1, B_2) \ne (0, 0)$
such that $(B_1, B_2, 0)$ is planar gauge equivalent to $(0, 0, 0)$ and satisfies
$S(B_1, B_2, 0)(x, \xi) = I_n = S(0, 0, 0)(x, \xi)$ for all $(x, \xi) \in \mathbb{R}^2 \times
\mathbb{S}^1$. -/
theorem exists_nonzero_pureGauge_planarNonAbelianRadonTransform_eq_one
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ B₁ B₂ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ,
      ContDiff ℝ (⊤ : ℕ∞) B₁ ∧ ContDiff ℝ (⊤ : ℕ∞) B₂ ∧
      HasCompactSupport B₁ ∧ HasCompactSupport B₂ ∧
      B₁ ≠ 0 ∧ (B₁, B₂) ≠ (0, 0) ∧
      IsPlanarGaugeEquivalent 0 0 0 B₁ B₂ 0 ∧
      ∀ x ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ = 1 →
        planarNonAbelianRadonTransform B₁ B₂ 0 x ξ = 1 ∧
          planarNonAbelianRadonTransform
            (0 : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ) 0 0 x ξ = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let η : EuclideanSpace ℝ (Fin 2) → ℝ := stdUnitBump
  let B₁ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ :=
    fun x ↦ fderiv ℝ η x e₀ • (1 : Matrix (Fin n) (Fin n) ℝ)
  let B₂ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ :=
    fun x ↦ fderiv ℝ η x e₁ • (1 : Matrix (Fin n) (Fin n) ℝ)
  let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ :=
    fun x ↦ Real.exp (η x) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := stdUnitBump.contDiff
  obtain ⟨hB₁_cd, hB₁_cs⟩ := stdUnitBump_deriv_smul_one_props (n := n) e₀
  obtain ⟨hB₂_cd, hB₂_cs⟩ := stdUnitBump_deriv_smul_one_props (n := n) e₁
  have hB₁_ne : B₁ ≠ 0 := stdUnitBump_deriv_e₀_smul_one_ne_zero hn
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := (Real.contDiff_exp.comp hη_cd).smul contDiff_const
  have hg_unit : ∀ x, IsUnit (g x) := fun x ↦
    ⟨⟨g x, Real.exp (-η x) • (1 : Matrix (Fin n) (Fin n) ℝ),
      by simp [g, smul_smul, ← Real.exp_add], by simp [g, smul_smul, ← Real.exp_add]⟩, rfl⟩
  have hg_inv : ∀ x, (g x)⁻¹ = Real.exp (-η x) • (1 : Matrix (Fin n) (Fin n) ℝ) := fun x ↦
    (Matrix.coe_units_inv ⟨g x, Real.exp (-η x) • (1 : Matrix (Fin n) (Fin n) ℝ),
      by simp [g, smul_smul, ← Real.exp_add], by simp [g, smul_smul, ← Real.exp_add]⟩).symm
  have hg_fd : ∀ x v, fderiv ℝ g x v = (Real.exp (η x) * fderiv ℝ η x v) •
      (1 : Matrix (Fin n) (Fin n) ℝ) := fun x v ↦ by
    let smulOne : ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) 1
    have hd : HasFDerivAt g _ x :=
      smulOne.hasFDerivAt.comp x ((Real.hasDerivAt_exp (η x)).hasFDerivAt.comp x
        (hη_cd.differentiable (by decide) x).hasFDerivAt)
    rw [hd.fderiv]
    simp [smulOne, mul_comm]
  have heq : IsPlanarGaugeEquivalent 0 0 0 B₁ B₂ 0 := by
    refine ⟨g, hg_cd, hg_unit, ⟨1, one_pos, fun x hx ↦ by
        simp [g, η, stdUnitBump_zero_of_one_le_norm hx]⟩, ?_, ?_, fun _ ↦ by simp⟩
    · intro x
      rw [hg_fd x e₀, hg_inv x]
      simp [B₁, e₀, smul_smul, ← mul_assoc, ← Real.exp_add]
    · intro x
      rw [hg_fd x e₁, hg_inv x]
      simp [B₂, e₁, smul_smul, ← mul_assoc, ← Real.exp_add]
  refine ⟨B₁, B₂, hB₁_cd, hB₂_cd, hB₁_cs, hB₂_cs, hB₁_ne, fun h0 ↦ hB₁_ne (congrArg Prod.fst h0),
    heq, fun x ξ hξ ↦ ?_⟩
  have hS := heq.planarNonAbelianRadonTransform_eq continuous_const continuous_const
    continuous_const HasCompactSupport.zero HasCompactSupport.zero HasCompactSupport.zero x hξ
  exact ⟨hS.trans (planarNonAbelianRadonTransform_zero x ξ),
    planarNonAbelianRadonTransform_zero x ξ⟩

/-- **Part (2) — Single-direction insufficiency**: for every rank $n \ge 1$, there exists a nonzero
smooth compactly supported pure-Higgs field $A_0$ such that $(0, 0, A_0)$ is not planar gauge
equivalent to $(0, 0, 0)$, yet $S(0, 0, A_0)(x, e_1) = I_n = S(0, 0, 0)(x, e_1)$ for every
$x \in \mathbb{R}^2$ along the horizontal unit direction $e_1 = (1, 0)$. -/
theorem exists_nonzero_pureHiggs_horizontal_nonAbelianRadonTransform_eq_one
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ,
      ContDiff ℝ (⊤ : ℕ∞) A₀ ∧ HasCompactSupport A₀ ∧
      A₀ ≠ 0 ∧ ¬ IsPlanarGaugeEquivalent 0 0 A₀ 0 0 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        planarNonAbelianRadonTransform 0 0 A₀ x (EuclideanSpace.single 0 1) = 1 ∧
          planarNonAbelianRadonTransform
            (0 : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ)
            0 0 x (EuclideanSpace.single 0 1) = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let η : EuclideanSpace ℝ (Fin 2) → ℝ := stdUnitBump
  let A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ :=
    fun x ↦ fderiv ℝ η x e₀ • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := stdUnitBump.contDiff
  have hfd_cd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ η) := contDiff_fderiv_real hη_cd
  obtain ⟨hA₀_cd, hA₀_cs⟩ := stdUnitBump_deriv_smul_one_props (n := n) e₀
  have hA₀_ne : A₀ ≠ 0 := stdUnitBump_deriv_e₀_smul_one_ne_zero hn
  have hnot_eq : ¬ IsPlanarGaugeEquivalent 0 0 A₀ 0 0 0 := by
    rw [isPlanarGaugeEquivalent_zero_zero_iff]
    exact hA₀_ne
  refine ⟨A₀, hA₀_cd, hA₀_cs, hA₀_ne, hnot_eq, fun x ↦ ?_⟩
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ fderiv ℝ η y e₀
  let L : ℝ := ‖x‖ + 2
  have hL : 0 ≤ L := by positivity
  have hφ_c : Continuous φ :=
    (ContinuousLinearMap.apply ℝ ℝ e₀).continuous.comp hfd_cd.continuous
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hnorm_ge : ∀ τ : ℝ, L ≤ |τ| → 2 ≤ ‖x + τ • e₀‖ := fun τ hτ ↦ by
    have htri : ‖τ • e₀‖ ≤ ‖x + τ • e₀‖ + ‖x‖ := by
      simpa [norm_neg] using norm_add_le (x + τ • e₀) (-x)
    rw [norm_smul, Real.norm_eq_abs, he₀, mul_one] at htri
    linarith
  have hφ_supp : ∀ τ : ℝ, L ≤ |τ| → φ (x + τ • e₀) = 0 := fun τ hτ ↦ by
    dsimp only [φ, η]
    rw [fderiv_eq_zero_of_eq_zero_outside (R := 1) (fun _ hy ↦ stdUnitBump_zero_of_one_le_norm hy)
        (by linarith [hnorm_ge τ hτ]),
      zero_apply]
  have hint_zero : (∫ s : ℝ, φ (x + s • e₀)) = 0 := by
    rw [← intervalIntegral_neg_to_pos_eq_integral hL hφ_supp]
    have hγ : ∀ s ∈ Set.uIcc (-L) L, HasDerivAt (fun t : ℝ ↦ η (x + t • e₀)) (φ (x + s • e₀)) s :=
      fun s _ ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ x + t • e₀) e₀ s := by
          simpa using ((hasDerivAt_id s).smul_const e₀).const_add x
        change HasDerivAt (η ∘ fun t : ℝ ↦ x + t • e₀) (fderiv ℝ η (x + s • e₀) e₀) s
        exact (hη_cd.differentiable (by decide) (x + s • e₀)).hasFDerivAt.comp_hasDerivAt s hlin
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hγ
      ((hφ_c.comp (by fun_prop)).intervalIntegrable (-L) L)]
    have hL1 : 1 ≤ ‖x + L • e₀‖ := by linarith [hnorm_ge L (le_abs_self L)]
    have hnL1 : 1 ≤ ‖x + (-L) • e₀‖ := by
      linarith [hnorm_ge (-L) (by rw [abs_neg, abs_of_nonneg hL])]
    dsimp only [η]
    rw [stdUnitBump_zero_of_one_le_norm hL1, stdUnitBump_zero_of_one_le_norm hnL1, sub_self]
  have hS : planarNonAbelianRadonTransform 0 0 A₀ x e₀ = 1 := by
    change planarNonAbelianRadonTransform 0 0
      (fun y ↦ φ y • (1 : Matrix (Fin n) (Fin n) ℝ)) x e₀ = 1
    rw [planarNonAbelianRadonTransform_pureHiggs_smul_eq_exp hφ_c hL x e₀ hφ_supp, hint_zero]
    simp
  exact ⟨hS, planarNonAbelianRadonTransform_zero x e₀⟩

/-- **Part (3) — Single-ray $2\pi$ phase wrapping in $\mathrm{SO}(2)$ and $\mathrm{SO}(3)$**:
for any $(x_0, \xi_0) \in \mathbb{R}^2 \times \mathbb{S}^1$, there exists a nonnegative smooth
compactly supported scalar bump $\varphi$ with $\varphi(x_0) > 0$ and
$\int_{\mathbb{R}} \varphi(x_0 + t\xi_0)\,dt = 2\pi$ such that the nonzero pure-Higgs matrix
potentials $\varphi J_2$ and $\varphi J_3$ satisfy
$S(0, 0, \varphi J_2)(x_0, \xi_0) = I_2$ and $S(0, 0, \varphi J_3)(x_0, \xi_0) = I_3$. -/
theorem exists_nonneg_bump_phaseWrapping_so2_so3
    (x₀ : EuclideanSpace ℝ (Fin 2)) {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hξ₀ : ‖ξ₀‖ = 1) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      (∀ x, 0 ≤ φ x) ∧ 0 < φ x₀ ∧
      (∫ t : ℝ, φ (x₀ + t • ξ₀)) = 2 * Real.pi ∧
      (fun x ↦ φ x • so2Generator) ≠ 0 ∧
      planarNonAbelianRadonTransform 0 0 (fun x ↦ φ x • so2Generator) x₀ ξ₀ = 1 ∧
      (fun x ↦ φ x • so3GeneratorZ) ≠ 0 ∧
      planarNonAbelianRadonTransform 0 0 (fun x ↦ φ x • so3GeneratorZ) x₀ ξ₀ = 1 := by
  let b₀ : ContDiffBump x₀ := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let g₀ : ℝ → ℝ := fun t ↦ b₀ (x₀ + t • ξ₀)
  have hg₀_c : Continuous g₀ := b₀.continuous.comp (by fun_prop)
  have hg₀_supp : ∀ τ : ℝ, 1 ≤ |τ| → g₀ τ = 0 := fun τ hτ ↦ by
    apply b₀.zero_of_le_dist
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hξ₀, mul_one]
    exact hτ
  have hg₀_cs : HasCompactSupport g₀ := hasCompactSupport_of_abs_ge_zero 1 hg₀_supp
  have hg₀_0 : g₀ 0 ≠ 0 := by
    have hb1 : b₀ x₀ = 1 := b₀.one_of_mem_closedBall (Metric.mem_closedBall_self b₀.rIn_pos.le)
    simp [g₀, hb1]
  have hI₀_pos : 0 < ∫ t : ℝ, g₀ t :=
    hg₀_c.integral_pos_of_hasCompactSupport_nonneg_ne_zero hg₀_cs (fun _ ↦ b₀.nonneg) hg₀_0
  let I₀ : ℝ := ∫ t : ℝ, g₀ t
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (2 * Real.pi / I₀) * b₀ x
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_const.mul b₀.contDiff
  have hφ_cs : HasCompactSupport φ := b₀.hasCompactSupport.comp_left (mul_zero _)
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x ↦
    mul_nonneg (div_nonneg Real.two_pi_pos.le hI₀_pos.le) b₀.nonneg
  have hφ_pos : 0 < φ x₀ := by
    have hb1 : b₀ x₀ = 1 := b₀.one_of_mem_closedBall (Metric.mem_closedBall_self b₀.rIn_pos.le)
    simpa [φ, hb1] using div_pos Real.two_pi_pos hI₀_pos
  have hφ_int : (∫ t : ℝ, φ (x₀ + t • ξ₀)) = 2 * Real.pi := by
    simp only [φ, _root_.MeasureTheory.integral_const_mul]
    exact div_mul_cancel₀ _ hI₀_pos.ne'
  have hφ_ray_supp : ∀ τ : ℝ, 1 ≤ |τ| → φ (x₀ + τ • ξ₀) = 0 := fun τ hτ ↦ by
    simp [φ, show b₀ (x₀ + τ • ξ₀) = 0 from hg₀_supp τ hτ]
  have hS2 : planarNonAbelianRadonTransform 0 0 (fun x ↦ φ x • so2Generator) x₀ ξ₀ = 1 := by
    rw [planarNonAbelianRadonTransform_pureHiggs_smul_eq_exp hφ_cd.continuous zero_le_one
        x₀ ξ₀ hφ_ray_supp,
      hφ_int, exp_two_pi_smul_so2Generator]
  have hS3 : planarNonAbelianRadonTransform 0 0 (fun x ↦ φ x • so3GeneratorZ) x₀ ξ₀ = 1 := by
    rw [planarNonAbelianRadonTransform_pureHiggs_smul_eq_exp hφ_cd.continuous zero_le_one
        x₀ ξ₀ hφ_ray_supp,
      hφ_int, exp_two_pi_smul_so3GeneratorZ]
  exact ⟨φ, hφ_cd, hφ_cs, hφ_nn, hφ_pos, hφ_int,
    fun h0 ↦ smul_ne_zero hφ_pos.ne' so2Generator_ne_zero (congrFun h0 x₀), hS2,
    fun h0 ↦ smul_ne_zero hφ_pos.ne' so3GeneratorZ_ne_zero (congrFun h0 x₀), hS3⟩

end PartsOneToThree

/-! ### 4. Part (4): Non-Compact-Support Failure on $\mathbb{R}^2 \times \mathbb{S}^1$ -/

section PartFour

/-- The smooth globally bounded non-compactly-supported connection component
$A_1(x_1, x_2) := \frac{2}{1 + x_1^2} J_2$. -/
@[expose] noncomputable def arctanConnectionA₁ (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (2 / (1 + (x 0) ^ 2)) • so2Generator

/-- Definitional unfolding of `PaperLib.MeasureTheory.arctanConnectionA₁`. -/
lemma arctanConnectionA₁_def : arctanConnectionA₁ =
    fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 / (1 + (x 0) ^ 2)) • so2Generator := rfl

/-- Pointwise evaluation of `arctanConnectionA₁`. -/
theorem arctanConnectionA₁_apply (x : EuclideanSpace ℝ (Fin 2)) :
    arctanConnectionA₁ x = (2 / (1 + (x 0) ^ 2)) • so2Generator := rfl

/-- Smoothness $A_1 \in C^\infty(\mathbb{R}^2; M_2(\mathbb{R}))$. -/
@[fun_prop]
theorem contDiff_arctanConnectionA₁ : ContDiff ℝ (⊤ : ℕ∞) arctanConnectionA₁ := by
  have hx0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hden : ∀ x : EuclideanSpace ℝ (Fin 2), 1 + (x 0) ^ 2 ≠ 0 := fun x ↦ by positivity
  exact ((contDiff_const.div (contDiff_const.add (hx0.pow 2)) hden)).smul contDiff_const

/-- Nonvanishing of `arctanConnectionA₁`. -/
theorem arctanConnectionA₁_ne_zero : arctanConnectionA₁ ≠ 0 := by
  intro h0
  have hz := congrFun h0 0
  simp only [arctanConnectionA₁_apply, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, div_one, Pi.zero_apply] at hz
  exact smul_ne_zero (by norm_num) so2Generator_ne_zero hz

/-- Global operator-norm bound $\|A_1(x)\| \le 2$ for all $x \in \mathbb{R}^2$. -/
theorem norm_arctanConnectionA₁_le (x : EuclideanSpace ℝ (Fin 2)) :
    ‖arctanConnectionA₁ x‖ ≤ 2 := by
  rw [arctanConnectionA₁_apply, norm_smul, Real.norm_eq_abs, norm_so2Generator, mul_one,
    abs_of_nonneg (by positivity)]
  exact div_le_self (by norm_num) (by linarith [sq_nonneg (x 0)])

private lemma continuous_arctanConnectionA₁_ray (x ξ : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun τ : ℝ ↦
      planarConnectionHiggsPotential arctanConnectionA₁ 0 0 (x + τ • ξ, ξ)) := by
  simp only [planarConnectionHiggsPotential_apply, Pi.zero_apply, smul_zero, add_zero,
    arctanConnectionA₁_apply]
  fun_prop (disch := intro τ; positivity)

private lemma arctanConnectionA₁_rayPropagator_eq (x ξ : EuclideanSpace ℝ (Fin 2)) (t s : ℝ) :
    rayPropagator (planarConnectionHiggsPotential arctanConnectionA₁ 0 0) x ξ t s =
      NormedSpace.exp
        ((2 * Real.arctan (x 0 + t * ξ 0) - 2 * Real.arctan (x 0 + s * ξ 0)) • so2Generator) := by
  let ψ : ℝ → ℝ := fun τ ↦ 2 * ξ 0 / (1 + (x 0 + τ * ξ 0) ^ 2)
  have hψ_c : Continuous ψ := by fun_prop (disch := intro τ; positivity)
  have hmod : ∀ τ ∈ Set.uIcc s t,
      planarConnectionHiggsPotential arctanConnectionA₁ 0 0 (x + τ • ξ, ξ) =
        ψ τ • so2Generator := fun τ _ ↦ by
    simp only [planarConnectionHiggsPotential_apply, Pi.zero_apply, smul_zero, add_zero,
      arctanConnectionA₁_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, smul_smul, ψ]
    congr 1
    ring
  rw [rayPropagator_eq_exp_of_smul_on_uIcc (continuous_arctanConnectionA₁_ray x ξ) hψ_c hmod]
  have hd : ∀ τ : ℝ, HasDerivAt (fun u : ℝ ↦ 2 * Real.arctan (x 0 + u * ξ 0)) (ψ τ) τ :=
    fun τ ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ x 0 + u * ξ 0) (ξ 0) τ := by
        simpa using ((hasDerivAt_id τ).mul_const (ξ 0)).const_add (x 0)
      refine ((hlin.arctan).const_mul 2).congr_deriv ?_
      dsimp only [ψ]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ) (hψ_c.intervalIntegrable s t)]

private lemma continuous_exp_smul_so2Generator :
    Continuous (fun θ : ℝ ↦ NormedSpace.exp (θ • so2Generator)) := by
  simp_rw [exp_smul_so2Generator]
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [Real.continuous_cos, Real.continuous_sin]

private lemma tendsto_two_mul_arctan_atBot_of_pos (a : ℝ) {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun u : ℝ ↦ 2 * Real.arctan (a + u * r))
      Filter.atBot (nhds (-Real.pi)) := by
  have hlin : Filter.Tendsto (fun u : ℝ ↦ a + u * r) Filter.atBot Filter.atBot :=
    Filter.tendsto_atBot_add_const_left Filter.atBot a (Filter.tendsto_id.atBot_mul_const hr)
  rw [show (-Real.pi : ℝ) = 2 * (-(Real.pi / 2)) by ring]
  exact ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hlin).const_mul 2

private lemma tendsto_two_mul_arctan_atBot_of_neg (a : ℝ) {r : ℝ} (hr : r < 0) :
    Filter.Tendsto (fun u : ℝ ↦ 2 * Real.arctan (a + u * r)) Filter.atBot (nhds Real.pi) := by
  have hlin : Filter.Tendsto (fun u : ℝ ↦ a + u * r) Filter.atBot Filter.atTop :=
    Filter.tendsto_atTop_add_const_left Filter.atBot a
      (Filter.tendsto_id.atBot_mul_const_of_neg hr)
  rw [show (Real.pi : ℝ) = 2 * (Real.pi / 2) by ring]
  exact ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hlin).const_mul 2

private lemma tendsto_two_mul_arctan_atTop_of_pos (a : ℝ) {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun u : ℝ ↦ 2 * Real.arctan (a + u * r)) Filter.atTop (nhds Real.pi) := by
  have hlin : Filter.Tendsto (fun u : ℝ ↦ a + u * r) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left Filter.atTop a (Filter.tendsto_id.atTop_mul_const hr)
  rw [show (Real.pi : ℝ) = 2 * (Real.pi / 2) by ring]
  exact ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hlin).const_mul 2

private lemma tendsto_two_mul_arctan_atTop_of_neg (a : ℝ) {r : ℝ} (hr : r < 0) :
    Filter.Tendsto (fun u : ℝ ↦ 2 * Real.arctan (a + u * r))
      Filter.atTop (nhds (-Real.pi)) := by
  have hlin : Filter.Tendsto (fun u : ℝ ↦ a + u * r) Filter.atTop Filter.atBot :=
    Filter.tendsto_atBot_add_const_left Filter.atTop a
      (Filter.tendsto_id.atTop_mul_const_of_neg hr)
  rw [show (-Real.pi : ℝ) = 2 * (-(Real.pi / 2)) by ring]
  exact ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hlin).const_mul 2

private lemma arctanConnectionA₁_rayFundamentalMatrix_cases (x ξ : EuclideanSpace ℝ (Fin 2))
    (s : ℝ) :
    HasRayFundamentalMatrix (planarConnectionHiggsPotential arctanConnectionA₁ 0 0) (x + s • ξ) ξ ∧
      (0 < ξ 0 → planarRayFundamentalMatrix arctanConnectionA₁ 0 0 (x + s • ξ) ξ =
        NormedSpace.exp ((2 * Real.arctan (x 0 + s * ξ 0) + Real.pi) • so2Generator)) ∧
      (ξ 0 < 0 → planarRayFundamentalMatrix arctanConnectionA₁ 0 0 (x + s • ξ) ξ =
        NormedSpace.exp ((2 * Real.arctan (x 0 + s * ξ 0) - Real.pi) • so2Generator)) ∧
      (ξ 0 = 0 → planarRayFundamentalMatrix arctanConnectionA₁ 0 0 (x + s • ξ) ξ = 1) := by
  let A := planarConnectionHiggsPotential arctanConnectionA₁ 0 0
  have hprop : ∀ s₀ : ℝ, rayPropagator A (x + s • ξ) ξ 0 s₀ = NormedSpace.exp
      ((2 * Real.arctan (x 0 + s * ξ 0) -
        2 * Real.arctan ((x 0 + s * ξ 0) + s₀ * ξ 0)) • so2Generator) := fun s₀ ↦ by
    rw [arctanConnectionA₁_rayPropagator_eq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zero_mul, add_zero]
  have heq_pos : 0 < ξ 0 → Filter.Tendsto (fun s₀ : ℝ ↦ rayPropagator A (x + s • ξ) ξ 0 s₀)
      Filter.atBot
      (nhds (NormedSpace.exp ((2 * Real.arctan (x 0 + s * ξ 0) + Real.pi) • so2Generator))) := by
    intro hξ0
    have hθ := (tendsto_const_nhds (x := 2 * Real.arctan (x 0 + s * ξ 0))).sub
      (tendsto_two_mul_arctan_atBot_of_pos (x 0 + s * ξ 0) hξ0)
    rw [sub_neg_eq_add] at hθ
    exact ((continuous_exp_smul_so2Generator.tendsto _).comp hθ).congr fun s₀ ↦ (hprop s₀).symm
  have heq_neg : ξ 0 < 0 → Filter.Tendsto (fun s₀ : ℝ ↦ rayPropagator A (x + s • ξ) ξ 0 s₀)
      Filter.atBot
      (nhds (NormedSpace.exp ((2 * Real.arctan (x 0 + s * ξ 0) - Real.pi) • so2Generator))) := by
    intro hξ0
    have hθ := (tendsto_const_nhds (x := 2 * Real.arctan (x 0 + s * ξ 0))).sub
      (tendsto_two_mul_arctan_atBot_of_neg (x 0 + s * ξ 0) hξ0)
    exact ((continuous_exp_smul_so2Generator.tendsto _).comp hθ).congr fun s₀ ↦ (hprop s₀).symm
  have heq_zero : ξ 0 = 0 →
      Filter.Tendsto (fun s₀ : ℝ ↦ rayPropagator A (x + s • ξ) ξ 0 s₀) Filter.atBot (nhds 1) := by
    intro hξ0
    have h1 : ∀ s₀ : ℝ, rayPropagator A (x + s • ξ) ξ 0 s₀ = 1 := fun s₀ ↦ by
      simp [hprop s₀, hξ0]
    simp only [h1]
    exact tendsto_const_nhds
  rcases lt_trichotomy (ξ 0) 0 with hlt | heq | hgt
  · refine ⟨⟨_, heq_neg hlt⟩, fun h ↦ absurd h (not_lt_of_gt hlt), fun _ ↦ ?_,
        fun h ↦ absurd h (ne_of_lt hlt)⟩
    rw [planarRayFundamentalMatrix_apply]
    exact rayFundamentalMatrix_eq_of_tendsto (heq_neg hlt)
  · refine ⟨⟨1, heq_zero heq⟩, fun h ↦ absurd h (by linarith),
        fun h ↦ absurd h (by linarith), fun _ ↦ ?_⟩
    rw [planarRayFundamentalMatrix_apply]
    exact rayFundamentalMatrix_eq_of_tendsto (heq_zero heq)
  · refine ⟨⟨_, heq_pos hgt⟩, fun _ ↦ ?_,
        fun h ↦ absurd h (not_lt_of_gt hgt), fun h ↦ absurd h (ne_of_gt hgt)⟩
    rw [planarRayFundamentalMatrix_apply]
    exact rayFundamentalMatrix_eq_of_tendsto (heq_pos hgt)

/-- For every $(x, \xi) \in \mathbb{R}^2 \times \mathbb{R}^2$ and $s \in \mathbb{R}$, the incoming
fundamental matrix $\Sigma_{(A_1, 0, 0)}(x + s\xi, \xi)$ of the non-compactly-supported
`arctanConnectionA₁` triple exists. -/
theorem nonCompactSupport_counterexample_hasRayFundamentalMatrix
    (x ξ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    HasRayFundamentalMatrix (planarConnectionHiggsPotential arctanConnectionA₁ 0 0)
      (x + s • ξ) ξ :=
  (arctanConnectionA₁_rayFundamentalMatrix_cases x ξ s).1

/-- For every $(x, \xi) \in \mathbb{R}^2 \times \mathbb{R}^2$ and $s \in \mathbb{R}$, the incoming
fundamental matrix $\Sigma_{(A_1, 0, 0)}(x + s\xi, \xi)$ lies in $\mathrm{SO}(2)$. -/
theorem nonCompactSupport_counterexample_rayFundamentalMatrix_mem_so2
    (x ξ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    planarRayFundamentalMatrix arctanConnectionA₁ 0 0 (x + s • ξ) ξ ∈
      Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  have hAc : Continuous (fun τ : ℝ ↦
      planarConnectionHiggsPotential arctanConnectionA₁ 0 0 ((x + s • ξ) + τ • ξ, ξ)) :=
    continuous_arctanConnectionA₁_ray (x + s • ξ) ξ
  have hskew : ∀ τ : ℝ,
      (planarConnectionHiggsPotential arctanConnectionA₁ 0 0 ((x + s • ξ) + τ • ξ, ξ))ᵀ =
        -planarConnectionHiggsPotential arctanConnectionA₁ 0 0 ((x + s • ξ) + τ • ξ, ξ) :=
    fun τ ↦ by
      simp [planarConnectionHiggsPotential_apply, arctanConnectionA₁_apply, Matrix.transpose_smul,
        smul_neg]
  rw [planarRayFundamentalMatrix_apply]
  exact (rayFundamentalMatrix_mem_specialOrthogonalGroup hAc hskew
    (nonCompactSupport_counterexample_hasRayFundamentalMatrix x ξ s)).1

/-- Along every ray $(x, \xi)$, the incoming fundamental matrix satisfies
$\lim_{s \to -\infty} \Sigma_{(A_1, 0, 0)}(x + s\xi, \xi) = I_2$. -/
theorem nonCompactSupport_counterexample_tendsto_atBot
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    Filter.Tendsto (fun s : ℝ ↦ planarRayFundamentalMatrix arctanConnectionA₁ 0 0 (x + s • ξ) ξ)
      Filter.atBot (nhds 1) := by
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun s ↦ planarRayFundamentalMatrix arctanConnectionA₁ 0 0 (x + s • ξ) ξ
  change Filter.Tendsto F Filter.atBot (nhds 1)
  rcases lt_trichotomy (ξ 0) 0 with hlt | heq | hgt
  · have hθ := (tendsto_two_mul_arctan_atBot_of_neg (x 0) hlt).sub_const Real.pi
    rw [sub_self] at hθ
    have hF : F = fun s : ℝ ↦
        NormedSpace.exp ((2 * Real.arctan (x 0 + s * ξ 0) - Real.pi) • so2Generator) :=
      funext fun s ↦ (arctanConnectionA₁_rayFundamentalMatrix_cases x ξ s).2.2.1 hlt
    rw [hF, ← NormedSpace.exp_zero (𝔸 := Matrix (Fin 2) (Fin 2) ℝ), ← zero_smul ℝ so2Generator]
    exact (continuous_exp_smul_so2Generator.tendsto _).comp hθ
  · have hF : F = fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      funext fun s ↦ (arctanConnectionA₁_rayFundamentalMatrix_cases x ξ s).2.2.2 heq
    rw [hF]
    exact tendsto_const_nhds
  · have hθ := (tendsto_two_mul_arctan_atBot_of_pos (x 0) hgt).add_const Real.pi
    rw [neg_add_cancel] at hθ
    have hF : F = fun s : ℝ ↦
        NormedSpace.exp ((2 * Real.arctan (x 0 + s * ξ 0) + Real.pi) • so2Generator) :=
      funext fun s ↦ (arctanConnectionA₁_rayFundamentalMatrix_cases x ξ s).2.1 hgt
    rw [hF, ← NormedSpace.exp_zero (𝔸 := Matrix (Fin 2) (Fin 2) ℝ), ← zero_smul ℝ so2Generator]
    exact (continuous_exp_smul_so2Generator.tendsto _).comp hθ

private lemma nonCompactSupport_counterexample_tendsto_atTop
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    Filter.Tendsto (fun s : ℝ ↦ planarRayFundamentalMatrix arctanConnectionA₁ 0 0 (x + s • ξ) ξ)
      Filter.atTop (nhds 1) := by
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun s ↦ planarRayFundamentalMatrix arctanConnectionA₁ 0 0 (x + s • ξ) ξ
  change Filter.Tendsto F Filter.atTop (nhds 1)
  rcases lt_trichotomy (ξ 0) 0 with hlt | heq | hgt
  · have hθ := (tendsto_two_mul_arctan_atTop_of_neg (x 0) hlt).sub_const Real.pi
    rw [show -Real.pi - Real.pi = -2 * Real.pi by ring] at hθ
    have hF : F = fun s : ℝ ↦
        NormedSpace.exp ((2 * Real.arctan (x 0 + s * ξ 0) - Real.pi) • so2Generator) :=
      funext fun s ↦ (arctanConnectionA₁_rayFundamentalMatrix_cases x ξ s).2.2.1 hlt
    rw [hF, ← exp_neg_two_pi_smul_so2Generator]
    exact (continuous_exp_smul_so2Generator.tendsto _).comp hθ
  · have hF : F = fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      funext fun s ↦ (arctanConnectionA₁_rayFundamentalMatrix_cases x ξ s).2.2.2 heq
    rw [hF]
    exact tendsto_const_nhds
  · have hθ := (tendsto_two_mul_arctan_atTop_of_pos (x 0) hgt).add_const Real.pi
    rw [show Real.pi + Real.pi = 2 * Real.pi by ring] at hθ
    have hF : F = fun s : ℝ ↦
        NormedSpace.exp ((2 * Real.arctan (x 0 + s * ξ 0) + Real.pi) • so2Generator) :=
      funext fun s ↦ (arctanConnectionA₁_rayFundamentalMatrix_cases x ξ s).2.1 hgt
    rw [hF, ← exp_two_pi_smul_so2Generator]
    exact (continuous_exp_smul_so2Generator.tendsto _).comp hθ

/-- For every $(x, \xi) \in \mathbb{R}^2 \times \mathbb{R}^2$, the non-Abelian Radon transform of
`arctanConnectionA₁` exists. -/
theorem nonCompactSupport_counterexample_hasNonAbelianRadonTransform
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    HasNonAbelianRadonTransform (planarConnectionHiggsPotential arctanConnectionA₁ 0 0) x ξ := by
  rw [hasNonAbelianRadonTransform_iff]
  refine ⟨Filter.Eventually.of_forall
      (nonCompactSupport_counterexample_hasRayFundamentalMatrix x ξ), 1, ?_⟩
  simpa only [planarRayFundamentalMatrix_apply] using
    nonCompactSupport_counterexample_tendsto_atTop x ξ

/-- For every $(x, \xi) \in \mathbb{R}^2 \times \mathbb{R}^2$, the non-compactly-supported triple
`(arctanConnectionA₁, 0, 0)` has trivial non-Abelian Radon transform
$S(A_1, 0, 0)(x, \xi) = I_2 = S(0, 0, 0)(x, \xi)$. -/
theorem nonCompactSupport_counterexample_planarNonAbelianRadonTransform_eq_one
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    planarNonAbelianRadonTransform arctanConnectionA₁ 0 0 x ξ = 1 ∧
      planarNonAbelianRadonTransform
        (0 : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) 0 0 x ξ = 1 := by
  rw [planarNonAbelianRadonTransform_apply]
  have hS := nonAbelianRadonTransform_eq_of_tendsto (by
    simpa only [planarRayFundamentalMatrix_apply] using
      nonCompactSupport_counterexample_tendsto_atTop x ξ)
  exact ⟨hS, planarNonAbelianRadonTransform_zero x ξ⟩

/-- Refutation of any smooth cocompact-decay gauge transformation trivializing
`(arctanConnectionA₁, 0, 0)`: there is no $g \in C^\infty(\mathbb{R}^2; \mathrm{GL}_2(\mathbb{R}))$
tending to $I_2$ along `Filter.cocompact` with $\partial_1 g = A_1 g$ and $\partial_2 g = 0$. -/
theorem nonCompactSupport_counterexample_not_cocompactGauge :
    ¬ ∃ g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ,
      ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ x, IsUnit (g x)) ∧
      Filter.Tendsto g (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (nhds 1) ∧
      (∀ x, fderiv ℝ g x (EuclideanSpace.single 0 1) = arctanConnectionA₁ x * g x) ∧
      (∀ x, fderiv ℝ g x (EuclideanSpace.single 1 1) = 0) := by
  rintro ⟨g, hg_cd, _, hg_lim, hg_dx, hg_dy⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  -- Step 1: constancy along the x₂-axis and cocompact limit force g(0) = 1
  have hg_y_const : ∀ s : ℝ, g (s • e₁) = g 0 := fun s ↦ by
    have hd : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ g (t • e₁)) 0 u := fun u ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ t • e₁) e₁ u := by
        simpa using (hasDerivAt_id u).smul_const e₁
      have hfd := (hg_cd.differentiable (by decide) (u • e₁)).hasFDerivAt.comp_hasDerivAt u hlin
      rwa [hg_dy (u • e₁)] at hfd
    exact is_const_of_deriv_eq_zero (fun u ↦ (hd u).differentiableAt)
      (fun u ↦ (hd u).deriv) s 0 |>.trans (by simp)
  have he₁_cocompact : Filter.Tendsto (fun s : ℝ ↦ s • e₁) Filter.atTop
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : EuclideanSpace ℝ (Fin 2)) ?_
    simpa [dist_zero_right, norm_smul, Real.norm_eq_abs, he₁] using tendsto_abs_atTop_atTop
  have hg0 : g 0 = 1 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun s ↦ (hg_y_const s).symm) (hg_lim.comp he₁_cocompact)
  -- Step 2: identify t ↦ g(t e₀) with V(t) = -exp((2 arctan t + π) J₂) via ODE uniqueness
  let M₀ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ (2 / (1 + t ^ 2)) • so2Generator
  have hM₀_c : Continuous M₀ := by
    dsimp only [M₀]
    fun_prop (disch := intro t; positivity)
  let γ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ g (t • e₀)
  have hγ_d : ∀ t : ℝ, HasDerivAt γ (M₀ t * γ t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ s • e₀) e₀ t := by
      simpa using (hasDerivAt_id t).smul_const e₀
    have hfd := (hg_cd.differentiable (by decide) (t • e₀)).hasFDerivAt.comp_hasDerivAt t hlin
    rw [hg_dx (t • e₀), arctanConnectionA₁_apply] at hfd
    exact hfd.congr_deriv (by simp [M₀, γ, e₀])
  let V : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ -NormedSpace.exp ((2 * Real.arctan t + Real.pi) • so2Generator)
  have hV_d : ∀ t : ℝ, HasDerivAt V (M₀ t * V t) t := fun t ↦ by
    have harctan : HasDerivAt (fun s : ℝ ↦ 2 * Real.arctan s + Real.pi) (2 / (1 + t ^ 2)) t := by
      refine (((Real.hasDerivAt_arctan t).const_mul 2).add_const Real.pi).congr_deriv ?_
      ring
    have hexp := ((hasDerivAt_exp_smul_const' so2Generator (2 * Real.arctan t + Real.pi)).scomp
      t harctan).neg
    refine hexp.congr_deriv ?_
    dsimp only [V, M₀]
    rw [smul_mul_assoc, mul_neg, smul_neg]
  have hV0 : V 0 = 1 := by
    simp only [V, Real.arctan_zero, mul_zero, zero_add, exp_pi_smul_so2Generator, neg_neg]
  have hγV : γ = V := eq_of_matrix_ode_ivp hM₀_c hγ_d hV_d (r := 0) (by simp [γ, hg0, hV0])
  -- Step 3: compare t → -∞ limits along the x₁-axis to derive 1 = -1
  have he₀_cocompact : Filter.Tendsto (fun t : ℝ ↦ t • e₀) Filter.atBot
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : EuclideanSpace ℝ (Fin 2)) ?_
    simpa [dist_zero_right, norm_smul, Real.norm_eq_abs, he₀] using tendsto_abs_atBot_atTop
  have hlim_pos : Filter.Tendsto γ Filter.atBot (nhds 1) := hg_lim.comp he₀_cocompact
  have hlim_neg : Filter.Tendsto V Filter.atBot (nhds (-1)) := by
    have hθ : Filter.Tendsto (fun t : ℝ ↦ 2 * Real.arctan t + Real.pi) Filter.atBot (nhds 0) := by
      rw [show (0 : ℝ) = 2 * (-(Real.pi / 2)) + Real.pi by ring]
      exact (((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).const_mul
        2).add_const Real.pi)
    have hlim_exp : Filter.Tendsto
        (fun t : ℝ ↦ NormedSpace.exp ((2 * Real.arctan t + Real.pi) • so2Generator))
        Filter.atBot (nhds (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [← NormedSpace.exp_zero (𝔸 := Matrix (Fin 2) (Fin 2) ℝ), ← zero_smul ℝ so2Generator]
      exact (continuous_exp_smul_so2Generator.tendsto _).comp hθ
    exact hlim_exp.neg
  rw [hγV] at hlim_pos
  have h1m1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = -1 := tendsto_nhds_unique hlim_pos hlim_neg
  have h00 := congrFun (congrFun h1m1 0) 0
  norm_num at h00

/-- `(0, 0, 0)` is not planar gauge equivalent to `(arctanConnectionA₁, 0, 0)`. -/
theorem nonCompactSupport_counterexample_not_isPlanarGaugeEquivalent_zero_left :
    ¬ IsPlanarGaugeEquivalent 0 0 0 arctanConnectionA₁ 0 0 := by
  rintro ⟨g, hg⟩
  refine nonCompactSupport_counterexample_not_cocompactGauge ⟨g, hg.contDiff, hg.isUnit, ?_, ?_, ?_⟩
  · obtain ⟨R, _, hR⟩ := hg.exists_radius
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Metric.mem_cocompact_of_closedBall_compl_subset (0 : EuclideanSpace ℝ (Fin 2))
      ⟨R, Subset.rfl⟩] with x hx
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact (hR x hx.le).symm
  · intro x
    simpa using (hg.mul_eq_one x).symm
  · intro x
    simpa using (hg.mul_eq_two x).symm

/-- `(arctanConnectionA₁, 0, 0)` is not planar gauge equivalent to `(0, 0, 0)`. -/
theorem nonCompactSupport_counterexample_not_isPlanarGaugeEquivalent :
    ¬ IsPlanarGaugeEquivalent arctanConnectionA₁ 0 0 0 0 0 :=
  fun h ↦ nonCompactSupport_counterexample_not_isPlanarGaugeEquivalent_zero_left h.symm

end PartFour

end PaperLib.MeasureTheory
