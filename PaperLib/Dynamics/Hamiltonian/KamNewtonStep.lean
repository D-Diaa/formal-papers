module

public import PaperLib.Dynamics.Hamiltonian.KamFrame

/-!
# Smoothed KAM Newton Step and Quadratic-Plus-Tail Residual Bounds

Defines the Nash–Moser smoothed KAM Newton step `newtonStep` in the symplectic moving frame
$(L(\varphi), W(\varphi))$, proves exact cancellation of the linearized operator up to
quadratic and high-frequency Fourier tail errors, and packages the uniform step bounds in
`Dynamics.exists_kam_newton_step_bounds`.

## Main declarations

- `Dynamics.newtonXi2Tilde`, `Dynamics.newtonXi2Mean`, `Dynamics.newtonXi2`,
  `Dynamics.newtonRhsA1`, `Dynamics.newtonXi1`, `Dynamics.newtonDelta`, `Dynamics.newtonStep`:
  components of the smoothed KAM Newton step.
- `Dynamics.exists_cNorm_resError_zero_le`: initial $O(|\varepsilon|)$ bound for the residual at
  $w = 0$.
- `Dynamics.exists_kam_newton_step_bounds`: uniform $C^k$ step bounds and quadratic-plus-tail
  residual contraction for the smooth ($C^\infty$) KAM iteration.
-/

@[expose] public section

namespace Dynamics

open Set Metric
open scoped InnerProductSpace Topology

section KamNewtonStep

variable {ι : Type*} [Fintype ι]

/-! ### Polymorphic CLM-vector tame product, derivative, and exponent helpers -/

private lemma cNorm_clm_apply_vec_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : ℕ)
    {A : EuclideanSpace ℝ ι → (E →L[ℝ] F)} {v : EuclideanSpace ℝ ι → E}
    (hA : IsSmoothBounded A) (hv : IsSmoothBounded v) :
    IsSmoothBounded (fun φ ↦ A φ (v φ)) ∧
    cNorm s (fun φ ↦ A φ (v φ)) ≤
      ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ s * (9 : ℝ) ^ (s ^ 2) *
        (cNorm 0 A * cNorm s v + cNorm s A * cNorm 0 v) := by
  let evalB := ContinuousLinearMap.id ℝ (E →L[ℝ] F)
  have hnorm : ‖evalB‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  refine ⟨hA.bilinear evalB hv, (tame_bilinear_cNorm evalB s hA hv).trans <|
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hnorm)
      (add_nonneg (mul_nonneg (cNorm_nonneg _ _) (cNorm_nonneg _ _))
        (mul_nonneg (cNorm_nonneg _ _) (cNorm_nonneg _ _)))⟩

private lemma lineDerivR_clm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : EuclideanSpace ℝ ι → (E →L[ℝ] F)} {v : EuclideanSpace ℝ ι → E}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hv : ContDiff ℝ (⊤ : ℕ∞) v) (ω φ : EuclideanSpace ℝ ι) :
    lineDerivR (fun x ↦ A x (v x)) ω φ = lineDerivR A ω φ (v φ) + A φ (lineDerivR v ω φ) := by
  have hfd := (hA.differentiable (by simp) φ).hasFDerivAt.clm_apply
    (hv.differentiable (by simp) φ).hasFDerivAt
  rw [lineDerivR_def, hfd.fderiv, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, add_comm]
  rfl

private lemma pow_mul_inv_pow_le {N a d K s : ℕ} (hN : 1 ≤ N) (had : a + d ≤ K) (hKs : K ≤ s) :
    (N : ℝ) ^ a * ((N : ℝ) ^ (s - d))⁻¹ ≤ ((N : ℝ) ^ (s - K))⁻¹ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hNge : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (N : ℝ) ^ a * (N : ℝ) ^ (s - K) ≤ (N : ℝ) ^ (s - d) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hNge (by omega)
  have h2 : (N : ℝ) ^ a * ((N : ℝ) ^ (s - d))⁻¹ * (N : ℝ) ^ (s - K) ≤ 1 := by
    calc (N : ℝ) ^ a * ((N : ℝ) ^ (s - d))⁻¹ * (N : ℝ) ^ (s - K)
        = ((N : ℝ) ^ a * (N : ℝ) ^ (s - K)) * ((N : ℝ) ^ (s - d))⁻¹ := by ring
      _ ≤ (N : ℝ) ^ (s - d) * ((N : ℝ) ^ (s - d))⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hNpos.ne')
  rw [inv_eq_one_div ((N : ℝ) ^ (s - K)), le_div_iff₀ (pow_pos hNpos _)]
  exact h2

private lemma frame_maps_periodic
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    {w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hw_per : IsTwoPiPeriodic w) (hwD : ∀ φ, I₀ + (w φ).2 ∈ D) :
    IsTwoPiPeriodic (frameW w) ∧ IsTwoPiPeriodic (frameOm w) ∧
    IsTwoPiPeriodic (resError h f I₀ ω ε w) ∧ IsTwoPiPeriodic (rhsB1 h f I₀ ω ε w) ∧
    IsTwoPiPeriodic (rhsB2 h f I₀ ω ε w) ∧ IsTwoPiPeriodic (torsionS h f I₀ ω ε w) := by
  have hL_per := isTwoPiPeriodic_frameL hw_per
  have hW_per : IsTwoPiPeriodic (frameW w) := fun φ k ↦ by simp only [frameW_def, hL_per φ k]
  have hOm_per : IsTwoPiPeriodic (frameOm w) := fun φ k ↦ by simp only [frameOm_def, hL_per φ k]
  have hX_per := isAnglePeriodicOn_perturbedField (h := h) hD hf_per ε
  have hK_sh : ∀ φ k, torusMap I₀ w (φ + twoPiLatticeVec k) =
      ((φ + (w φ).1) + twoPiLatticeVec k, I₀ + (w φ).2) := fun φ k ↦ by
    ext <;> simp [torusMap_apply, hw_per φ k]; abel
  have hE_per : IsTwoPiPeriodic (resError h f I₀ ω ε w) := fun φ k ↦ by
    simp only [resError_def, hL_per φ k, hK_sh φ k]
    rw [hX_per (φ + (w φ).1) (I₀ + (w φ).2) (hwD φ) k]; rfl
  have hb1_per : IsTwoPiPeriodic (rhsB1 h f I₀ ω ε w) := fun φ k ↦ by
    simp only [rhsB1_def, hW_per φ k, hE_per φ k]
  have hb2_per : IsTwoPiPeriodic (rhsB2 h f I₀ ω ε w) := fun φ k ↦ by
    simp only [rhsB2_def, hL_per φ k, hE_per φ k]
  have hDXK_per : IsTwoPiPeriodic (fun φ ↦ fderiv ℝ (perturbedField h f ε) (torusMap I₀ w φ)) :=
    fun φ k ↦ by
      dsimp only; rw [hK_sh φ k]
      have h1 := hX_per.iteratedFDeriv_self hD 1 (φ + (w φ).1) (I₀ + (w φ).2) (hwD φ) k
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simpa only [iteratedFDeriv_one_apply, Matrix.cons_val_zero, torusMap_apply] using
        congrArg (fun M ↦ M ![v]) h1
  have hRW_per : IsTwoPiPeriodic (defectRW h f I₀ ω ε w) := fun φ k ↦ by
    simp only [defectRW_def, lineDerivR_def, hW_per.fderiv_self φ k, hDXK_per φ k, hW_per φ k]
  have hS_per : IsTwoPiPeriodic (torsionS h f I₀ ω ε w) := fun φ k ↦ by
    simp only [torsionS_def, hW_per φ k, hRW_per φ k]
  exact ⟨hW_per, hOm_per, hE_per, hb1_per, hb2_per, hS_per⟩

/-! ### Definitions of the smoothed KAM Newton step -/

/-- Zero-mean normal shift $\tilde\xi_2 = R_N b_2$. -/
noncomputable def newtonXi2Tilde (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (N : ℕ) (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
  homologicalTruncVec ω N (rhsB2 h f I₀ ω ε w)

lemma newtonXi2Tilde_def (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (N : ℕ) (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    newtonXi2Tilde h f I₀ ω ε N w = homologicalTruncVec ω N (rhsB2 h f I₀ ω ε w) := rfl

/-- Constant normal shift $c = -\bar S^{-1} \int (b_1 + S \tilde\xi_2)$. -/
noncomputable def newtonXi2Mean (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (N : ℕ) (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  -((meanTorsion h f I₀ ω ε w).inverse (torusMeanV fun φ ↦
    rhsB1 h f I₀ ω ε w φ + torsionS h f I₀ ω ε w φ (newtonXi2Tilde h f I₀ ω ε N w φ)))

lemma newtonXi2Mean_def (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (N : ℕ) (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    newtonXi2Mean h f I₀ ω ε N w =
      -((meanTorsion h f I₀ ω ε w).inverse (torusMeanV fun φ ↦
        rhsB1 h f I₀ ω ε w φ + torsionS h f I₀ ω ε w φ (newtonXi2Tilde h f I₀ ω ε N w φ))) := rfl

/-- Full normal shift $\xi_2(\varphi) = \tilde\xi_2(\varphi) + c$. -/
noncomputable def newtonXi2 (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (N : ℕ) (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (φ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  newtonXi2Tilde h f I₀ ω ε N w φ + newtonXi2Mean h f I₀ ω ε N w

lemma newtonXi2_def (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (N : ℕ) (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (φ : EuclideanSpace ℝ ι) :
    newtonXi2 h f I₀ ω ε N w φ =
      newtonXi2Tilde h f I₀ ω ε N w φ + newtonXi2Mean h f I₀ ω ε N w := rfl

/-- Zero-mean tangent right-hand side
$a_1(\varphi) = -(b_1(\varphi) + S(\varphi)\xi_2(\varphi))$. -/
noncomputable def newtonRhsA1 (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (N : ℕ) (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (φ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  -(rhsB1 h f I₀ ω ε w φ + torsionS h f I₀ ω ε w φ (newtonXi2 h f I₀ ω ε N w φ))

lemma newtonRhsA1_def (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (N : ℕ) (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (φ : EuclideanSpace ℝ ι) :
    newtonRhsA1 h f I₀ ω ε N w φ =
      -(rhsB1 h f I₀ ω ε w φ + torsionS h f I₀ ω ε w φ (newtonXi2 h f I₀ ω ε N w φ)) := rfl

/-- Tangent shift $\xi_1 = R_N a_1$. -/
noncomputable def newtonXi1 (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (N : ℕ) (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
  homologicalTruncVec ω N (newtonRhsA1 h f I₀ ω ε N w)

lemma newtonXi1_def (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (N : ℕ) (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    newtonXi1 h f I₀ ω ε N w = homologicalTruncVec ω N (newtonRhsA1 h f I₀ ω ε N w) := rfl

/-- Unsmoothed moving-frame increment $\delta(\varphi) = L(\varphi)\xi_1(\varphi) +
W(\varphi)\xi_2(\varphi)$. -/
noncomputable def newtonDelta (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (N : ℕ) (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (φ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  frameL w φ (newtonXi1 h f I₀ ω ε N w φ) + frameW w φ (newtonXi2 h f I₀ ω ε N w φ)

lemma newtonDelta_def (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (N : ℕ) (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (φ : EuclideanSpace ℝ ι) :
    newtonDelta h f I₀ ω ε N w φ =
      frameL w φ (newtonXi1 h f I₀ ω ε N w φ) + frameW w φ (newtonXi2 h f I₀ ω ε N w φ) := rfl

/-- Smoothed Nash–Moser KAM Newton increment $\Delta w = S_N \delta$. -/
noncomputable def newtonStep (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (N : ℕ) (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  fourierTruncProd N (newtonDelta h f I₀ ω ε N w)

lemma newtonStep_def (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (N : ℕ) (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    newtonStep h f I₀ ω ε N w = fourierTruncProd N (newtonDelta h f I₀ ω ε N w) := rfl

lemma isTwoPiPeriodic_newtonXi2 (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (N : ℕ) (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    IsTwoPiPeriodic (newtonXi2 h f I₀ ω ε N w) := fun φ k ↦ by
  simp only [newtonXi2_def, newtonXi2Tilde_def, isTwoPiPeriodic_homologicalTruncVec ω N _ φ k]
lemma contDiff_newtonXi2 (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (N : ℕ) (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ContDiff ℝ (⊤ : ℕ∞) (newtonXi2 h f I₀ ω ε N w) :=
  (contDiff_homologicalTruncVec ω N _).add contDiff_const
lemma isSmoothBounded_newtonXi2 (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (N : ℕ) (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    IsSmoothBounded (newtonXi2 h f I₀ ω ε N w) :=
  (isTwoPiPeriodic_newtonXi2 h f I₀ ω ε N w).isSmoothBounded (contDiff_newtonXi2 h f I₀ ω ε N w)
lemma isTwoPiPeriodic_newtonXi1 (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (N : ℕ) (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    IsTwoPiPeriodic (newtonXi1 h f I₀ ω ε N w) :=
  isTwoPiPeriodic_homologicalTruncVec ω N _
lemma contDiff_newtonXi1 (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (N : ℕ) (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ContDiff ℝ (⊤ : ℕ∞) (newtonXi1 h f I₀ ω ε N w) :=
  contDiff_homologicalTruncVec ω N _
lemma isSmoothBounded_newtonXi1 (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (N : ℕ) (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    IsSmoothBounded (newtonXi1 h f I₀ ω ε N w) :=
  isSmoothBounded_homologicalTruncVec ω N _
lemma isTwoPiPeriodic_newtonStep (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (N : ℕ) (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    IsTwoPiPeriodic (newtonStep h f I₀ ω ε N w) :=
  isTwoPiPeriodic_fourierTruncProd N _
@[simp]
lemma newtonStep_add_twoPiLatticeVec (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (N : ℕ) (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (φ : EuclideanSpace ℝ ι) (k : ι → ℤ) :
    newtonStep h f I₀ ω ε N w (φ + twoPiLatticeVec k) = newtonStep h f I₀ ω ε N w φ :=
  isTwoPiPeriodic_newtonStep h f I₀ ω ε N w φ k
lemma contDiff_newtonStep (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (N : ℕ) (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ContDiff ℝ (⊤ : ℕ∞) (newtonStep h f I₀ ω ε N w) :=
  contDiff_fourierTruncProd N _
lemma isSmoothBounded_newtonStep (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (N : ℕ) (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    IsSmoothBounded (newtonStep h f I₀ ω ε N w) :=
  isSmoothBounded_fourierTruncProd N _

/-! ### Initial residual bound at `w = 0` -/

lemma exists_cNorm_resError_zero_le
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h D)
    {I₀ : EuclideanSpace ℝ ι} {r₀ : ℝ} (hr₀_pos : 0 < r₀)
    (hr₀_sub : Metric.closedBall I₀ r₀ ⊆ D)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D) (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.univ ×ˢ D)) :
    ∃ C_init : ℝ, 0 ≤ C_init ∧ ∀ ε : ℝ,
      cNorm 0 (resError h f I₀ (gradient h I₀) ε 0) ≤ C_init * |ε| := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_uniform_bounds_perturbedField hD hh hr₀_sub hf_per hf_sm 0
  refine ⟨2 * C₀, by positivity, fun ε ↦ cNorm_zero_le fun φ ↦ ?_⟩
  have hI₀_ball : I₀ ∈ Metric.closedBall I₀ r₀ := Metric.mem_closedBall_self hr₀_pos.le
  have hmem : (φ, I₀) ∈ Set.univ ×ˢ D := ⟨mem_univ _, hr₀_sub hI₀_ball⟩
  have hK0 : torusMap I₀ 0 φ = (φ, I₀) := by simp [torusMap_apply]
  have hL0 : frameL (0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) φ
      (gradient h I₀) = (gradient h I₀, 0) := by
    have hfd0 : fderiv ℝ (0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) φ = 0 :=
      (hasFDerivAt_const (0 : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) φ).fderiv
    rw [frameL_def, hfd0]; simp
  have hXε := perturbedField_eq_add hD hh hf_sm ε hmem
  have hX1 := perturbedField_eq_add hD hh hf_sm 1 hmem
  have hX0 := perturbedField_zero h f (φ, I₀)
  have hres : resError h f I₀ (gradient h I₀) ε 0 φ =
      -(ε • (perturbedField h f 1 (φ, I₀) - perturbedField h f 0 (φ, I₀))) := by
    rw [resError_def, hL0, hK0, hXε, hX1, one_smul, add_sub_cancel_left, hX0]
    abel
  rw [hres, norm_neg, norm_smul, Real.norm_eq_abs]
  have h1 : ‖perturbedField h f 1 (φ, I₀)‖ ≤ C₀ := by
    simpa only [norm_iteratedFDeriv_zero] using
      hC₀ 1 (by norm_num) (φ, I₀) ⟨mem_univ _, hI₀_ball⟩
  have h0 : ‖perturbedField h f 0 (φ, I₀)‖ ≤ C₀ := by
    simpa only [norm_iteratedFDeriv_zero] using
      hC₀ 0 (by norm_num) (φ, I₀) ⟨mem_univ _, hI₀_ball⟩
  calc |ε| * ‖perturbedField h f 1 (φ, I₀) - perturbedField h f 0 (φ, I₀)‖
      ≤ |ε| * (‖perturbedField h f 1 (φ, I₀)‖ + ‖perturbedField h f 0 (φ, I₀)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)
    _ ≤ |ε| * (C₀ + C₀) := mul_le_mul_of_nonneg_left (add_le_add h1 h0) (abs_nonneg _)
    _ = 2 * C₀ * |ε| := by ring

/-! ### Exact cancellation and linearized residual estimate -/

lemma torusMeanV_newtonRhsA1_eq_zero
    {h : EuclideanSpace ℝ ι → ℝ} {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    {I₀ ω : EuclideanSpace ℝ ι} {ε : ℝ} {N : ℕ}
    {w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hb1_sm : ContDiff ℝ (⊤ : ℕ∞) (rhsB1 h f I₀ ω ε w))
    (hb1_per : IsTwoPiPeriodic (rhsB1 h f I₀ ω ε w))
    (hS_sm : ContDiff ℝ (⊤ : ℕ∞) (torsionS h f I₀ ω ε w))
    (hS_per : IsTwoPiPeriodic (torsionS h f I₀ ω ε w))
    (hinv : (meanTorsion h f I₀ ω ε w).IsInvertible) :
    torusMeanV (newtonRhsA1 h f I₀ ω ε N w) = 0 := by
  let g₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun φ ↦
    rhsB1 h f I₀ ω ε w φ + torsionS h f I₀ ω ε w φ (newtonXi2Tilde h f I₀ ω ε N w φ)
  let c : EuclideanSpace ℝ ι := newtonXi2Mean h f I₀ ω ε N w
  let g₂ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun φ ↦ torsionS h f I₀ ω ε w φ c
  have hξ2t_sm : ContDiff ℝ (⊤ : ℕ∞) (newtonXi2Tilde h f I₀ ω ε N w) :=
    contDiff_homologicalTruncVec ω N _
  have hξ2t_per : IsTwoPiPeriodic (newtonXi2Tilde h f I₀ ω ε N w) :=
    isTwoPiPeriodic_homologicalTruncVec ω N _
  have hg₁_c : Continuous g₁ := hb1_sm.continuous.add (hS_sm.clm_apply hξ2t_sm).continuous
  have hg₁_p : IsTwoPiPeriodic g₁ := fun φ k ↦ by
    simp only [g₁, hb1_per φ k, hS_per φ k, hξ2t_per φ k]
  have hg₂_c : Continuous g₂ := (hS_sm.clm_apply contDiff_const).continuous
  have hg₂_p : IsTwoPiPeriodic g₂ := fun φ k ↦ by simp only [g₂, hS_per φ k]
  have ha1_eq : newtonRhsA1 h f I₀ ω ε N w = -(g₁ + g₂) := funext fun φ ↦ by
    simp only [newtonRhsA1_def, newtonXi2_def, Pi.neg_apply, Pi.add_apply, map_add, g₁, g₂, c]
    abel
  have hmean_g₂ : torusMeanV g₂ = meanTorsion h f I₀ ω ε w c := by
    have heq : g₂ = ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) c ∘ torsionS h f I₀ ω ε w :=
      rfl
    rw [heq, torusMeanV_comp_clm _ hS_sm.continuous hS_per, meanTorsion_def]
    rfl
  rw [ha1_eq, torusMeanV_neg, torusMeanV_add hg₁_c hg₁_p hg₂_c hg₂_p, hmean_g₂]
  have hmc : meanTorsion h f I₀ ω ε w c = -torusMeanV g₁ := by
    simp only [c, newtonXi2Mean_def, map_neg, g₁]
    rw [hinv.self_apply_inverse]
  rw [hmc, add_neg_cancel, neg_zero]

lemma lineDerivR_newtonXi2
    {h : EuclideanSpace ℝ ι → ℝ} {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    {I₀ ω : EuclideanSpace ℝ ι} {γ τ : ℝ} (hdioph : IsDiophantineVector ω.ofLp γ τ)
    {ε : ℝ} {N : ℕ} {w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hb2_sm : ContDiff ℝ (⊤ : ℕ∞) (rhsB2 h f I₀ ω ε w))
    (hb2_per : IsTwoPiPeriodic (rhsB2 h f I₀ ω ε w))
    (hb2_mean : torusMeanV (rhsB2 h f I₀ ω ε w) = 0) :
    lineDerivR (newtonXi2 h f I₀ ω ε N w) ω = fourierTruncVec N (rhsB2 h f I₀ ω ε w) := by
  have heq : newtonXi2 h f I₀ ω ε N w =
      fun φ ↦ newtonXi2Tilde h f I₀ ω ε N w φ + newtonXi2Mean h f I₀ ω ε N w := rfl
  funext φ
  rw [heq, lineDerivR_def, fderiv_add_const]
  exact congrFun (lineDerivR_homologicalTruncVec hdioph N hb2_sm hb2_per hb2_mean) φ

lemma lineDerivR_newtonXi1
    {h : EuclideanSpace ℝ ι → ℝ} {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    {I₀ ω : EuclideanSpace ℝ ι} {γ τ : ℝ} (hdioph : IsDiophantineVector ω.ofLp γ τ)
    {ε : ℝ} {N : ℕ} {w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hb1_sm : ContDiff ℝ (⊤ : ℕ∞) (rhsB1 h f I₀ ω ε w))
    (hb1_per : IsTwoPiPeriodic (rhsB1 h f I₀ ω ε w))
    (hS_sm : ContDiff ℝ (⊤ : ℕ∞) (torsionS h f I₀ ω ε w))
    (hS_per : IsTwoPiPeriodic (torsionS h f I₀ ω ε w))
    (hinv : (meanTorsion h f I₀ ω ε w).IsInvertible) :
    lineDerivR (newtonXi1 h f I₀ ω ε N w) ω =
      fourierTruncVec N (newtonRhsA1 h f I₀ ω ε N w) := by
  have ha1_sm : ContDiff ℝ (⊤ : ℕ∞) (newtonRhsA1 h f I₀ ω ε N w) :=
    (hb1_sm.add (hS_sm.clm_apply (contDiff_newtonXi2 h f I₀ ω ε N w))).neg
  have ha1_per : IsTwoPiPeriodic (newtonRhsA1 h f I₀ ω ε N w) := fun φ k ↦ by
    simp only [newtonRhsA1_def, hb1_per φ k, hS_per φ k,
      isTwoPiPeriodic_newtonXi2 h f I₀ ω ε N w φ k]
  exact lineDerivR_homologicalTruncVec hdioph N ha1_sm ha1_per
    (torusMeanV_newtonRhsA1_eq_zero hb1_sm hb1_per hS_sm hS_per hinv)

lemma resError_add_eq
    (h : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ)
    (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    {w Δw δ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hw_sm : ContDiff ℝ (⊤ : ℕ∞) w) (hΔw_sm : ContDiff ℝ (⊤ : ℕ∞) Δw)
    (hδ_sm : ContDiff ℝ (⊤ : ℕ∞) δ) (φ : EuclideanSpace ℝ ι) :
    resError h f I₀ ω ε (w + Δw) φ =
      (resError h f I₀ ω ε w φ + lineDerivR δ ω φ -
        fderiv ℝ (perturbedField h f ε) (torusMap I₀ w φ) (δ φ)) +
      (lineDerivR (Δw - δ) ω φ -
        fderiv ℝ (perturbedField h f ε) (torusMap I₀ w φ) ((Δw - δ) φ)) -
      (perturbedField h f ε (torusMap I₀ w φ + Δw φ) -
        perturbedField h f ε (torusMap I₀ w φ) -
        fderiv ℝ (perturbedField h f ε) (torusMap I₀ w φ) (Δw φ)) := by
  have hK_add : torusMap I₀ (w + Δw) φ = torusMap I₀ w φ + Δw φ := by
    ext <;> simp [torusMap_apply, add_assoc]
  have hL_add : frameL (w + Δw) φ ω = frameL w φ ω + lineDerivR Δw ω φ := by
    rw [frameL_def, frameL_def, lineDerivR_def,
      fderiv_add (hw_sm.differentiable (by simp) φ) (hΔw_sm.differentiable (by simp) φ)]
    simp only [add_apply]
    abel
  have hld_sub : lineDerivR (Δw - δ) ω φ = lineDerivR Δw ω φ - lineDerivR δ ω φ := by
    rw [lineDerivR_def, lineDerivR_def, lineDerivR_def,
      fderiv_sub (hΔw_sm.differentiable (by simp) φ) (hδ_sm.differentiable (by simp) φ),
      sub_apply]
  rw [resError_def, resError_def, hL_add, hK_add, hld_sub, Pi.sub_apply, map_sub]
  abel

private lemma norm_linearized_newtonDelta_le
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h D)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D) (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.univ ×ˢ D))
    {I₀ ω : EuclideanSpace ℝ ι} {γ τ : ℝ} (hdioph : IsDiophantineVector ω.ofLp γ τ)
    {ε : ℝ} {N : ℕ} {w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hw_sm : ContDiff ℝ (⊤ : ℕ∞) w) (hw_per : IsTwoPiPeriodic w) (hw1 : cNorm 1 w ≤ 1 / 64)
    (hwD : ∀ φ, I₀ + (w φ).2 ∈ D)
    (hW_sm : ContDiff ℝ (⊤ : ℕ∞) (frameW w))
    (hb1_sm : ContDiff ℝ (⊤ : ℕ∞) (rhsB1 h f I₀ ω ε w))
    (hb1_per : IsTwoPiPeriodic (rhsB1 h f I₀ ω ε w))
    (hb2_sm : ContDiff ℝ (⊤ : ℕ∞) (rhsB2 h f I₀ ω ε w))
    (hb2_per : IsTwoPiPeriodic (rhsB2 h f I₀ ω ε w))
    (hS_sm : ContDiff ℝ (⊤ : ℕ∞) (torsionS h f I₀ ω ε w))
    (hS_per : IsTwoPiPeriodic (torsionS h f I₀ ω ε w))
    (hinv : (meanTorsion h f I₀ ω ε w).IsInvertible) (φ : EuclideanSpace ℝ ι) :
    ‖resError h f I₀ ω ε w φ + lineDerivR (newtonDelta h f I₀ ω ε N w) ω φ -
        fderiv ℝ (perturbedField h f ε) (torusMap I₀ w φ) (newtonDelta h f I₀ ω ε N w φ)‖ ≤
      2 * (‖(newtonRhsA1 h f I₀ ω ε N w - fourierTruncVec N (newtonRhsA1 h f I₀ ω ε N w)) φ‖ +
        4 * ‖frameOm w φ‖ * ‖fourierTruncVec N (rhsB2 h f I₀ ω ε w) φ‖ +
        8 * ‖fderiv ℝ (resError h f I₀ ω ε w) φ‖ * ‖newtonXi1 h f I₀ ω ε N w φ‖ +
        ‖(rhsB2 h f I₀ ω ε w - fourierTruncVec N (rhsB2 h f I₀ ω ε w)) φ‖ +
        ‖frameOm w φ‖ * ‖fourierTruncVec N (newtonRhsA1 h f I₀ ω ε N w) φ‖ +
        8 * ‖fderiv ℝ (resError h f I₀ ω ε w) φ‖ * ‖newtonXi2 h f I₀ ω ε N w φ‖ +
        4 * ‖fderiv ℝ (resError h f I₀ ω ε w) φ‖ * ‖newtonXi1 h f I₀ ω ε N w φ‖) := by
  let ξ₁ := newtonXi1 h f I₀ ω ε N w
  let ξ₂ := newtonXi2 h f I₀ ω ε N w
  let a₁ := newtonRhsA1 h f I₀ ω ε N w
  let b₂ := rhsB2 h f I₀ ω ε w
  let E := resError h f I₀ ω ε w
  let δ := newtonDelta h f I₀ ω ε N w
  have hsb := hw_per.isSmoothBounded hw_sm
  have hL_small : ‖frameL w φ - flatFrameL‖ ≤ 1 / 64 := by
    rw [frameL_sub_flatFrameL]; exact (norm_fderiv_le_cNorm_one hsb φ).trans hw1
  obtain ⟨hL_le2, _, hG_inv, hGi_le2, _, hW_le4, _, hrecon⟩ := frame_small_estimates hL_small
  have hξ1_sm : ContDiff ℝ (⊤ : ℕ∞) ξ₁ := contDiff_newtonXi1 h f I₀ ω ε N w
  have hξ2_sm : ContDiff ℝ (⊤ : ℕ∞) ξ₂ := contDiff_newtonXi2 h f I₀ ω ε N w
  have hL_sm : ContDiff ℝ (⊤ : ℕ∞) (frameL w) := contDiff_frameL hw_sm
  have hdξ2 : lineDerivR ξ₂ ω φ = fourierTruncVec N b₂ φ := congrFun
    (lineDerivR_newtonXi2 hdioph hb2_sm hb2_per
      (torusMeanV_rhsB2_eq_zero hD hh hf_per hf_sm I₀ ω ε hw_sm hw_per hwD)) φ
  have hdξ1 : lineDerivR ξ₁ ω φ = fourierTruncVec N a₁ φ := congrFun
    (lineDerivR_newtonXi1 hdioph hb1_sm hb1_per hS_sm hS_per hinv) φ
  have hld_δ : lineDerivR δ ω φ = lineDerivR (frameL w) ω φ (ξ₁ φ) +
      frameL w φ (lineDerivR ξ₁ ω φ) + lineDerivR (frameW w) ω φ (ξ₂ φ) +
      frameW w φ (lineDerivR ξ₂ ω φ) := by
    have h1 := lineDerivR_clm_apply hL_sm hξ1_sm ω φ
    have h2 := lineDerivR_clm_apply hW_sm hξ2_sm ω φ
    have hδ_eq : δ = (fun x ↦ frameL w x (ξ₁ x)) + fun x ↦ frameW w x (ξ₂ x) := rfl
    rw [hδ_eq, lineDerivR_def, fderiv_add ((hL_sm.clm_apply hξ1_sm).differentiable (by simp) φ)
      ((hW_sm.clm_apply hξ2_sm).differentiable (by simp) φ), add_apply]
    change lineDerivR (fun x ↦ frameL w x (ξ₁ x)) ω φ +
      lineDerivR (fun x ↦ frameW w x (ξ₂ x)) ω φ = _
    rw [h1, h2]; abel
  set r := E φ + lineDerivR δ ω φ - fderiv ℝ (perturbedField h f ε) (torusMap I₀ w φ) (δ φ)
  have hr_eq : r = E φ + frameL w φ (lineDerivR ξ₁ ω φ) + frameW w φ (lineDerivR ξ₂ ω φ) +
      defectRW h f I₀ ω ε w φ (ξ₂ φ) + fderiv ℝ E φ (ξ₁ φ) := by
    simp only [r, hld_δ, δ, E, newtonDelta_def, map_add, defectRW_def,
      fderiv_resError hD hh hf_sm I₀ ω ε hw_sm hwD φ, sub_apply, ContinuousLinearMap.comp_apply]
    abel
  have hW_proj : adjL (frameW w φ) (sympJ r) =
      -((a₁ - fourierTruncVec N a₁) φ) +
        (frameG w φ).inverse (frameOm w φ ((frameG w φ).inverse (fourierTruncVec N b₂ φ))) +
        adjL (frameW w φ) (sympJ (fderiv ℝ E φ (ξ₁ φ))) := by
    rw [hr_eq]
    simp only [map_add]
    have ht1 : adjL (frameW w φ) (sympJ (E φ)) = rhsB1 h f I₀ ω ε w φ := rfl
    have ht2 : adjL (frameW w φ) (sympJ (frameL w φ (lineDerivR ξ₁ ω φ))) =
        fourierTruncVec N a₁ φ := by
      change sympPair (frameNormal (frameL w φ)) (frameL w φ) (lineDerivR ξ₁ ω φ) = _
      rw [sympPair_frameNormal_self hG_inv, hdξ1]; rfl
    have ht3 : adjL (frameW w φ) (sympJ (frameW w φ (lineDerivR ξ₂ ω φ))) =
        (frameG w φ).inverse (frameOm w φ ((frameG w φ).inverse (fourierTruncVec N b₂ φ))) := by
      change sympPair (frameNormal (frameL w φ)) (frameNormal (frameL w φ)) (lineDerivR ξ₂ ω φ) = _
      rw [sympPair_frameNormal_self_self hG_inv, hdξ2]
      simp only [frameG_def, frameOm_def, ContinuousLinearMap.comp_apply]
    have ht4 : adjL (frameW w φ) (sympJ (defectRW h f I₀ ω ε w φ (ξ₂ φ))) =
        torsionS h f I₀ ω ε w φ (ξ₂ φ) := rfl
    rw [ht1, ht2, ht3, ht4]
    have ha1_sub : rhsB1 h f I₀ ω ε w φ + torsionS h f I₀ ω ε w φ (ξ₂ φ) +
        fourierTruncVec N a₁ φ = -((a₁ - fourierTruncVec N a₁) φ) := by
      simp only [Pi.sub_apply, a₁, newtonRhsA1_def]; abel
    rw [← ha1_sub]; abel
  have hL_proj : adjL (frameL w φ) (sympJ r) =
      (b₂ - fourierTruncVec N b₂) φ + frameOm w φ (fourierTruncVec N a₁ φ) +
        sympPair (frameL w φ) (defectRW h f I₀ ω ε w φ) (ξ₂ φ) +
        adjL (frameL w φ) (sympJ (fderiv ℝ E φ (ξ₁ φ))) := by
    rw [hr_eq]
    simp only [map_add]
    have ht1 : adjL (frameL w φ) (sympJ (E φ)) = b₂ φ := rfl
    have ht2 : adjL (frameL w φ) (sympJ (frameL w φ (lineDerivR ξ₁ ω φ))) =
        frameOm w φ (fourierTruncVec N a₁ φ) := by
      change sympPair (frameL w φ) (frameL w φ) (lineDerivR ξ₁ ω φ) = _
      rw [hdξ1, frameOm_def, frameOmega_def]
    have ht3 : adjL (frameL w φ) (sympJ (frameW w φ (lineDerivR ξ₂ ω φ))) =
        -(fourierTruncVec N b₂ φ) := by
      change sympPair (frameL w φ) (frameNormal (frameL w φ)) (lineDerivR ξ₂ ω φ) = _
      rw [sympPair_self_frameNormal hG_inv, hdξ2]; rfl
    have ht4 : adjL (frameL w φ) (sympJ (defectRW h f I₀ ω ε w φ (ξ₂ φ))) =
        sympPair (frameL w φ) (defectRW h f I₀ ω ε w φ) (ξ₂ φ) := rfl
    rw [ht1, ht2, ht3, ht4, Pi.sub_apply]; abel
  have hW_bd : ‖adjL (frameW w φ) (sympJ r)‖ ≤
      ‖(a₁ - fourierTruncVec N a₁) φ‖ + 4 * ‖frameOm w φ‖ * ‖fourierTruncVec N b₂ φ‖ +
      8 * ‖fderiv ℝ E φ‖ * ‖ξ₁ φ‖ := by
    rw [hW_proj]
    have h1 : ‖-((a₁ - fourierTruncVec N a₁) φ)‖ = ‖(a₁ - fourierTruncVec N a₁) φ‖ := norm_neg _
    have h2 : ‖(frameG w φ).inverse (frameOm w φ ((frameG w φ).inverse
        (fourierTruncVec N b₂ φ)))‖ ≤ 4 * ‖frameOm w φ‖ * ‖fourierTruncVec N b₂ φ‖ := by
      have hi1 := ((frameG w φ).inverse).le_opNorm
        (frameOm w φ ((frameG w φ).inverse (fourierTruncVec N b₂ φ)))
      have hi2 := (frameOm w φ).le_opNorm ((frameG w φ).inverse (fourierTruncVec N b₂ φ))
      have hi3 := ((frameG w φ).inverse).le_opNorm (fourierTruncVec N b₂ φ)
      calc ‖(frameG w φ).inverse (frameOm w φ ((frameG w φ).inverse (fourierTruncVec N b₂ φ)))‖
          ≤ 2 * ‖frameOm w φ ((frameG w φ).inverse (fourierTruncVec N b₂ φ))‖ :=
            hi1.trans (mul_le_mul_of_nonneg_right hGi_le2 (norm_nonneg _))
        _ ≤ 2 * (‖frameOm w φ‖ * (2 * ‖fourierTruncVec N b₂ φ‖)) :=
            mul_le_mul_of_nonneg_left (hi2.trans (mul_le_mul_of_nonneg_left
              (hi3.trans (mul_le_mul_of_nonneg_right hGi_le2 (norm_nonneg _))) (norm_nonneg _)))
              (by norm_num)
        _ = 4 * ‖frameOm w φ‖ * ‖fourierTruncVec N b₂ φ‖ := by ring
    have h3 : ‖adjL (frameW w φ) (sympJ (fderiv ℝ E φ (ξ₁ φ)))‖ ≤
        8 * ‖fderiv ℝ E φ‖ * ‖ξ₁ φ‖ := by
      have hW8 : ‖adjL (frameW w φ)‖ ≤ 8 :=
        (norm_adjL_apply_le _).trans (by rw [frameW_def]; linarith only [hW_le4])
      calc ‖adjL (frameW w φ) (sympJ (fderiv ℝ E φ (ξ₁ φ)))‖
          ≤ ‖adjL (frameW w φ)‖ * ‖sympJ (fderiv ℝ E φ (ξ₁ φ))‖ :=
            (adjL (frameW w φ)).le_opNorm _
        _ ≤ 8 * ‖fderiv ℝ E φ (ξ₁ φ)‖ := by
            rw [norm_sympJ_apply]; exact mul_le_mul_of_nonneg_right hW8 (norm_nonneg _)
        _ ≤ 8 * (‖fderiv ℝ E φ‖ * ‖ξ₁ φ‖) :=
            mul_le_mul_of_nonneg_left ((fderiv ℝ E φ).le_opNorm _) (by norm_num)
        _ = 8 * ‖fderiv ℝ E φ‖ * ‖ξ₁ φ‖ := by ring
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (by rw [h1]; exact add_le_add le_rfl h2)) h3)
  have hL_bd : ‖adjL (frameL w φ) (sympJ r)‖ ≤
      ‖(b₂ - fourierTruncVec N b₂) φ‖ + ‖frameOm w φ‖ * ‖fourierTruncVec N a₁ φ‖ +
      8 * ‖fderiv ℝ E φ‖ * ‖ξ₂ φ‖ + 4 * ‖fderiv ℝ E φ‖ * ‖ξ₁ φ‖ := by
    rw [hL_proj]
    have h2 : ‖frameOm w φ (fourierTruncVec N a₁ φ)‖ ≤
        ‖frameOm w φ‖ * ‖fourierTruncVec N a₁ φ‖ := (frameOm w φ).le_opNorm _
    have h3 : ‖sympPair (frameL w φ) (defectRW h f I₀ ω ε w φ) (ξ₂ φ)‖ ≤
        8 * ‖fderiv ℝ E φ‖ * ‖ξ₂ φ‖ := by
      have hp := norm_sympPair_frameL_defectRW_le hD hh hf_sm I₀ ω ε hw_sm hw_per hw1 hwD φ
      calc ‖sympPair (frameL w φ) (defectRW h f I₀ ω ε w φ) (ξ₂ φ)‖
          ≤ ‖sympPair (frameL w φ) (defectRW h f I₀ ω ε w φ)‖ * ‖ξ₂ φ‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (2 * 4 * ‖fderiv ℝ E φ‖) * ‖ξ₂ φ‖ := mul_le_mul_of_nonneg_right
            (hp.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hW_le4 (by norm_num)) (norm_nonneg _))) (norm_nonneg _)
        _ = 8 * ‖fderiv ℝ E φ‖ * ‖ξ₂ φ‖ := by ring
    have h4 : ‖adjL (frameL w φ) (sympJ (fderiv ℝ E φ (ξ₁ φ)))‖ ≤
        4 * ‖fderiv ℝ E φ‖ * ‖ξ₁ φ‖ := by
      have hL4 : ‖adjL (frameL w φ)‖ ≤ 4 :=
        (norm_adjL_apply_le _).trans (by linarith only [hL_le2])
      calc ‖adjL (frameL w φ) (sympJ (fderiv ℝ E φ (ξ₁ φ)))‖
          ≤ ‖adjL (frameL w φ)‖ * ‖sympJ (fderiv ℝ E φ (ξ₁ φ))‖ :=
            (adjL (frameL w φ)).le_opNorm _
        _ ≤ 4 * ‖fderiv ℝ E φ (ξ₁ φ)‖ := by
            rw [norm_sympJ_apply]; exact mul_le_mul_of_nonneg_right hL4 (norm_nonneg _)
        _ ≤ 4 * (‖fderiv ℝ E φ‖ * ‖ξ₁ φ‖) :=
            mul_le_mul_of_nonneg_left ((fderiv ℝ E φ).le_opNorm _) (by norm_num)
        _ = 4 * ‖fderiv ℝ E φ‖ * ‖ξ₁ φ‖ := by ring
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl h2)) h3)) h4)
  have hrec := hrecon r
  change ‖r‖ ≤ 2 * (‖adjL (frameW w φ) (sympJ r)‖ + ‖adjL (frameL w φ) (sympJ r)‖) at hrec
  linarith only [hrec, hW_bd, hL_bd]

/-! ### Factored low-order, high-order tame, and DE/Ω estimates -/

private lemma newton_low_bounds
    {ω : EuclideanSpace ℝ ι} {γ τ : ℝ} (hdioph : IsDiophantineVector ω.ofLp γ τ)
    {M_S C_S0 : ℝ} (hMS0 : 0 ≤ M_S) (hCS0 : 0 ≤ C_S0) :
    ∃ (C_ξ2 C_a1 C_ξ1 C_dξ2 C_dξ1 : ℝ) (C_step : ℕ → ℝ),
      0 ≤ C_ξ2 ∧ 0 ≤ C_a1 ∧ 0 ≤ C_ξ1 ∧ 0 ≤ C_dξ2 ∧ 0 ≤ C_dξ1 ∧ (∀ k, 0 ≤ C_step k) ∧
      ∀ (h : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ)
        (I₀ : EuclideanSpace ℝ ι) (ε : ℝ) (N : ℕ) (_ : 1 ≤ N)
        (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι),
        ContDiff ℝ (⊤ : ℕ∞) w → IsTwoPiPeriodic w → cNorm 1 w ≤ 1 / 64 →
        IsSmoothBounded (frameW w) → IsTwoPiPeriodic (frameW w) →
        IsSmoothBounded (resError h f I₀ ω ε w) →
        IsSmoothBounded (rhsB1 h f I₀ ω ε w) → IsTwoPiPeriodic (rhsB1 h f I₀ ω ε w) →
        IsSmoothBounded (rhsB2 h f I₀ ω ε w) → IsTwoPiPeriodic (rhsB2 h f I₀ ω ε w) →
        IsSmoothBounded (torsionS h f I₀ ω ε w) → IsTwoPiPeriodic (torsionS h f I₀ ω ε w) →
        cNorm 0 (torsionS h f I₀ ω ε w) ≤ C_S0 →
        ‖(meanTorsion h f I₀ ω ε w).inverse‖ ≤ M_S →
          ‖newtonXi2Mean h f I₀ ω ε N w‖ ≤
            C_ξ2 * (N : ℝ) ^ (Nat.ceil τ + Fintype.card ι) *
              cNorm 0 (resError h f I₀ ω ε w) ∧
          cNorm 0 (newtonXi2 h f I₀ ω ε N w) ≤
            C_ξ2 * (N : ℝ) ^ (Nat.ceil τ + Fintype.card ι) *
              cNorm 0 (resError h f I₀ ω ε w) ∧
          cNorm 0 (newtonRhsA1 h f I₀ ω ε N w) ≤
            C_a1 * (N : ℝ) ^ (Nat.ceil τ + Fintype.card ι) *
              cNorm 0 (resError h f I₀ ω ε w) ∧
          cNorm 0 (newtonXi1 h f I₀ ω ε N w) ≤
            C_ξ1 * (N : ℝ) ^ (2 * Nat.ceil τ + 2 * Fintype.card ι) *
              cNorm 0 (resError h f I₀ ω ε w) ∧
          cNorm 0 (fourierTruncVec N (rhsB2 h f I₀ ω ε w)) ≤
            C_dξ2 * (N : ℝ) ^ Fintype.card ι * cNorm 0 (resError h f I₀ ω ε w) ∧
          cNorm 0 (fourierTruncVec N (newtonRhsA1 h f I₀ ω ε N w)) ≤
            C_dξ1 * (N : ℝ) ^ (Nat.ceil τ + 2 * Fintype.card ι) *
              cNorm 0 (resError h f I₀ ω ε w) ∧
          ∀ k : ℕ, cNorm k (newtonStep h f I₀ ω ε N w) ≤
            C_step k * (N : ℝ) ^ (k + (2 * Nat.ceil τ + 3 * Fintype.card ι)) *
              cNorm 0 (resError h f I₀ ω ε w) := by
  have hγ : 0 < γ := hdioph.gamma_pos
  let n := Fintype.card ι
  let τ₀ := Nat.ceil τ
  let C_hom0 : ℝ := (n : ℝ) * γ⁻¹ * (3 : ℝ) ^ n * ((0 + 1 : ℕ) : ℝ) *
    ((n + 1 : ℕ) : ℝ) ^ (0 + τ₀)
  let C_tr0 : ℝ := (n : ℝ) * (3 : ℝ) ^ n * ((0 + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 0
  let C_ξ2t : ℝ := 4 * C_hom0
  let C_c : ℝ := M_S * (8 + C_S0 * C_ξ2t)
  let C_ξ2 : ℝ := C_ξ2t + C_c
  let C_a1 : ℝ := 8 + C_S0 * C_ξ2
  let C_ξ1 : ℝ := C_hom0 * C_a1
  let C_dξ2 : ℝ := 4 * C_tr0
  let C_dξ1 : ℝ := C_tr0 * C_a1
  let C_δ : ℝ := 2 * C_ξ1 + 4 * C_ξ2
  let C_step : ℕ → ℝ := fun k ↦
    (2 * (n : ℝ) * (3 : ℝ) ^ n * ((k + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ k) * C_δ
  have hChom0 : 0 ≤ C_hom0 := by positivity
  have hCtr0 : 0 ≤ C_tr0 := by positivity
  refine ⟨C_ξ2, C_a1, C_ξ1, C_dξ2, C_dξ1, C_step, by positivity, by positivity, by positivity,
    by positivity, by positivity, fun k ↦ by positivity, ?_⟩
  intro h f I₀ ε N hN w hw_sm hw_per hw1 hW_sb hW_per hE_sb hb1_sb hb1_per hb2_sb hb2_per
    hS_sb hS_per hS0 hinv_bd
  have hsb := hw_per.isSmoothBounded hw_sm
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpow1 : (1 : ℝ) ≤ (N : ℝ) ^ (τ₀ + n) := one_le_pow₀ hNge1
  have hNpow_le : (N : ℝ) ^ (τ₀ + n) ≤ (N : ℝ) ^ (2 * τ₀ + 2 * n) :=
    pow_le_pow_right₀ hNge1 (by omega)
  have hE0_nn : 0 ≤ cNorm 0 (resError h f I₀ ω ε w) := cNorm_nonneg _ _
  have hframe : ∀ φ, ‖frameL w φ‖ ≤ 2 ∧ ‖frameW w φ‖ ≤ 4 := fun φ ↦ by
    have hLs : ‖frameL w φ - flatFrameL‖ ≤ 1 / 64 := by
      rw [frameL_sub_flatFrameL]; exact (norm_fderiv_le_cNorm_one hsb φ).trans hw1
    have hfe := frame_small_estimates hLs
    exact ⟨hfe.1, hfe.2.2.2.2.2.1⟩
  have hb2_0 : cNorm 0 (rhsB2 h f I₀ ω ε w) ≤ 4 * cNorm 0 (resError h f I₀ ω ε w) :=
    cNorm_zero_le fun φ ↦ by
      rw [rhsB2_def]
      calc ‖adjL (frameL w φ) (sympJ (resError h f I₀ ω ε w φ))‖
          ≤ ‖adjL (frameL w φ)‖ * ‖sympJ (resError h f I₀ ω ε w φ)‖ :=
            (adjL (frameL w φ)).le_opNorm _
        _ ≤ 4 * cNorm 0 (resError h f I₀ ω ε w) := by
            rw [norm_sympJ_apply]
            have hL4 : ‖adjL (frameL w φ)‖ ≤ 4 :=
              (norm_adjL_apply_le _).trans (by linarith only [(hframe φ).1])
            exact mul_le_mul hL4 (norm_apply_le_cNorm_zero hE_sb φ) (norm_nonneg _) (by norm_num)
  have hb1_0 : cNorm 0 (rhsB1 h f I₀ ω ε w) ≤ 8 * cNorm 0 (resError h f I₀ ω ε w) :=
    cNorm_zero_le fun φ ↦ by
      rw [rhsB1_def]
      calc ‖adjL (frameW w φ) (sympJ (resError h f I₀ ω ε w φ))‖
          ≤ ‖adjL (frameW w φ)‖ * ‖sympJ (resError h f I₀ ω ε w φ)‖ :=
            (adjL (frameW w φ)).le_opNorm _
        _ ≤ 8 * cNorm 0 (resError h f I₀ ω ε w) := by
            rw [norm_sympJ_apply]
            have hW8 : ‖adjL (frameW w φ)‖ ≤ 8 :=
              (norm_adjL_apply_le _).trans (by linarith only [(hframe φ).2])
            exact mul_le_mul hW8 (norm_apply_le_cNorm_zero hE_sb φ) (norm_nonneg _) (by norm_num)
  have hξ2t_0 : cNorm 0 (newtonXi2Tilde h f I₀ ω ε N w) ≤
      C_ξ2t * (N : ℝ) ^ (τ₀ + n) * cNorm 0 (resError h f I₀ ω ε w) := by
    have h1 := cNorm_homologicalTruncVec_low_to_high hdioph 0 N hN hb2_sb.1 hb2_per
    rw [zero_add] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hb2_0 (by positivity)).trans_eq
      (by simp only [C_ξ2t, C_hom0, n, τ₀]; ring))
  have hc_0 : ‖newtonXi2Mean h f I₀ ω ε N w‖ ≤
      C_c * (N : ℝ) ^ (τ₀ + n) * cNorm 0 (resError h f I₀ ω ε w) := by
    rw [newtonXi2Mean_def, norm_neg]
    have hmean_bd : ‖torusMeanV fun φ ↦
        rhsB1 h f I₀ ω ε w φ + torsionS h f I₀ ω ε w φ (newtonXi2Tilde h f I₀ ω ε N w φ)‖ ≤
        (8 + C_S0 * C_ξ2t) * (N : ℝ) ^ (τ₀ + n) * cNorm 0 (resError h f I₀ ω ε w) := by
      refine norm_torusMeanV_le fun φ ↦ (norm_add_le _ _).trans ?_
      have ht1 : ‖rhsB1 h f I₀ ω ε w φ‖ ≤ 8 * (N : ℝ) ^ (τ₀ + n) *
          cNorm 0 (resError h f I₀ ω ε w) :=
        (norm_apply_le_cNorm_zero hb1_sb φ).trans <| hb1_0.trans <|
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hNpow1) hE0_nn)
      have ht2 : ‖torsionS h f I₀ ω ε w φ (newtonXi2Tilde h f I₀ ω ε N w φ)‖ ≤
          C_S0 * C_ξ2t * (N : ℝ) ^ (τ₀ + n) * cNorm 0 (resError h f I₀ ω ε w) :=
        ((torsionS h f I₀ ω ε w φ).le_opNorm _).trans <|
          (mul_le_mul ((norm_apply_le_cNorm_zero hS_sb φ).trans hS0)
            ((norm_apply_le_cNorm_zero (isSmoothBounded_homologicalTruncVec ω N _) φ).trans
              hξ2t_0) (norm_nonneg _) hCS0).trans_eq (by ring)
      linarith only [ht1, ht2]
    exact ((meanTorsion h f I₀ ω ε w).inverse.le_opNorm _).trans <|
      (mul_le_mul hinv_bd hmean_bd (norm_nonneg _) hMS0).trans_eq (by simp only [C_c]; ring)
  have hc_0' : ‖newtonXi2Mean h f I₀ ω ε N w‖ ≤
      C_ξ2 * (N : ℝ) ^ (τ₀ + n) * cNorm 0 (resError h f I₀ ω ε w) :=
    hc_0.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by simp only [C_ξ2]; linarith only [hChom0]) (by positivity))
      hE0_nn)
  have hξ2_0 : cNorm 0 (newtonXi2 h f I₀ ω ε N w) ≤
      C_ξ2 * (N : ℝ) ^ (τ₀ + n) * cNorm 0 (resError h f I₀ ω ε w) := by
    have heq : newtonXi2 h f I₀ ω ε N w =
        newtonXi2Tilde h f I₀ ω ε N w + fun _ ↦ newtonXi2Mean h f I₀ ω ε N w := rfl
    rw [heq]
    have h1 := cNorm_add_le 0 (isSmoothBounded_homologicalTruncVec ω N (rhsB2 h f I₀ ω ε w))
      (isSmoothBounded_const (newtonXi2Mean h f I₀ ω ε N w))
    rw [cNorm_const] at h1
    exact h1.trans ((add_le_add hξ2t_0 hc_0).trans_eq (by simp only [C_ξ2]; ring))
  have ha1_0 : cNorm 0 (newtonRhsA1 h f I₀ ω ε N w) ≤
      C_a1 * (N : ℝ) ^ (τ₀ + n) * cNorm 0 (resError h f I₀ ω ε w) :=
    cNorm_zero_le fun φ ↦ by
      rw [newtonRhsA1_def, norm_neg]
      have ht1 : ‖rhsB1 h f I₀ ω ε w φ‖ ≤ 8 * (N : ℝ) ^ (τ₀ + n) *
          cNorm 0 (resError h f I₀ ω ε w) :=
        (norm_apply_le_cNorm_zero hb1_sb φ).trans <| hb1_0.trans <|
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hNpow1) hE0_nn)
      have ht2 : ‖torsionS h f I₀ ω ε w φ (newtonXi2 h f I₀ ω ε N w φ)‖ ≤
          C_S0 * C_ξ2 * (N : ℝ) ^ (τ₀ + n) * cNorm 0 (resError h f I₀ ω ε w) :=
        ((torsionS h f I₀ ω ε w φ).le_opNorm _).trans <|
          (mul_le_mul ((norm_apply_le_cNorm_zero hS_sb φ).trans hS0)
            ((norm_apply_le_cNorm_zero (isSmoothBounded_newtonXi2 h f I₀ ω ε N w) φ).trans hξ2_0)
            (norm_nonneg _) hCS0).trans_eq (by ring)
      exact (norm_add_le _ _).trans (by simp only [C_a1]; linarith only [ht1, ht2])
  have ha1_sm : ContDiff ℝ (⊤ : ℕ∞) (newtonRhsA1 h f I₀ ω ε N w) :=
    (hb1_sb.1.add (hS_sb.1.clm_apply (contDiff_newtonXi2 h f I₀ ω ε N w))).neg
  have ha1_per : IsTwoPiPeriodic (newtonRhsA1 h f I₀ ω ε N w) := fun φ k ↦ by
    simp only [newtonRhsA1_def, hb1_per φ k, hS_per φ k,
      isTwoPiPeriodic_newtonXi2 h f I₀ ω ε N w φ k]
  have hξ1_0 : cNorm 0 (newtonXi1 h f I₀ ω ε N w) ≤
      C_ξ1 * (N : ℝ) ^ (2 * τ₀ + 2 * n) * cNorm 0 (resError h f I₀ ω ε w) := by
    have h1 := cNorm_homologicalTruncVec_low_to_high hdioph 0 N hN ha1_sm ha1_per
    rw [zero_add] at h1
    have hpow : (N : ℝ) ^ (τ₀ + n) * (N : ℝ) ^ (τ₀ + n) = (N : ℝ) ^ (2 * τ₀ + 2 * n) := by
      rw [← pow_add]; congr 1; omega
    exact h1.trans ((mul_le_mul_of_nonneg_left ha1_0 (by positivity)).trans_eq <| by
      simp only [C_ξ1, C_hom0, n, τ₀]
      linear_combination C_hom0 * C_a1 * cNorm 0 (resError h f I₀ ω ε w) * hpow)
  have hdξ2_0 : cNorm 0 (fourierTruncVec N (rhsB2 h f I₀ ω ε w)) ≤
      C_dξ2 * (N : ℝ) ^ n * cNorm 0 (resError h f I₀ ω ε w) := by
    have h1 := cNorm_fourierTruncVec_low_to_high 0 N hN hb2_sb.1 hb2_per
    rw [zero_add] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hb2_0 (by positivity)).trans_eq
      (by simp only [C_dξ2, C_tr0, n]; ring))
  have hdξ1_0 : cNorm 0 (fourierTruncVec N (newtonRhsA1 h f I₀ ω ε N w)) ≤
      C_dξ1 * (N : ℝ) ^ (τ₀ + 2 * n) * cNorm 0 (resError h f I₀ ω ε w) := by
    have h1 := cNorm_fourierTruncVec_low_to_high 0 N hN ha1_sm ha1_per
    rw [zero_add] at h1
    have hpow : (N : ℝ) ^ n * (N : ℝ) ^ (τ₀ + n) = (N : ℝ) ^ (τ₀ + 2 * n) := by
      rw [← pow_add]; congr 1; omega
    exact h1.trans ((mul_le_mul_of_nonneg_left ha1_0 (by positivity)).trans_eq <| by
      simp only [C_dξ1, C_tr0, n, τ₀]
      linear_combination C_tr0 * C_a1 * cNorm 0 (resError h f I₀ ω ε w) * hpow)
  refine ⟨hc_0', hξ2_0, ha1_0, hξ1_0, hdξ2_0, hdξ1_0, fun k ↦ ?_⟩
  have hδ_sm : ContDiff ℝ (⊤ : ℕ∞) (newtonDelta h f I₀ ω ε N w) :=
    ((contDiff_frameL hw_sm).clm_apply (contDiff_newtonXi1 h f I₀ ω ε N w)).add
      (hW_sb.1.clm_apply (contDiff_newtonXi2 h f I₀ ω ε N w))
  have hδ_per : IsTwoPiPeriodic (newtonDelta h f I₀ ω ε N w) := fun φ m ↦ by
    simp only [newtonDelta_def, isTwoPiPeriodic_frameL hw_per φ m, hW_per φ m,
      isTwoPiPeriodic_newtonXi1 h f I₀ ω ε N w φ m,
      isTwoPiPeriodic_newtonXi2 h f I₀ ω ε N w φ m]
  have hδ_0 : cNorm 0 (newtonDelta h f I₀ ω ε N w) ≤
      C_δ * (N : ℝ) ^ (2 * τ₀ + 2 * n) * cNorm 0 (resError h f I₀ ω ε w) :=
    cNorm_zero_le fun φ ↦ by
      rw [newtonDelta_def]
      have ht1 : ‖frameL w φ (newtonXi1 h f I₀ ω ε N w φ)‖ ≤
          2 * C_ξ1 * (N : ℝ) ^ (2 * τ₀ + 2 * n) * cNorm 0 (resError h f I₀ ω ε w) :=
        ((frameL w φ).le_opNorm _).trans <|
          (mul_le_mul (hframe φ).1
            ((norm_apply_le_cNorm_zero (isSmoothBounded_newtonXi1 h f I₀ ω ε N w) φ).trans hξ1_0)
            (norm_nonneg _) (by norm_num)).trans_eq (by ring)
      have ht2 : ‖frameW w φ (newtonXi2 h f I₀ ω ε N w φ)‖ ≤
          4 * C_ξ2 * (N : ℝ) ^ (2 * τ₀ + 2 * n) * cNorm 0 (resError h f I₀ ω ε w) :=
        ((frameW w φ).le_opNorm _).trans <|
          (mul_le_mul (hframe φ).2
            (((norm_apply_le_cNorm_zero (isSmoothBounded_newtonXi2 h f I₀ ω ε N w) φ).trans
              hξ2_0).trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hNpow_le (by positivity)) hE0_nn))
            (norm_nonneg _) (by norm_num)).trans_eq (by ring)
      exact (norm_add_le _ _).trans (by simp only [C_δ]; linarith only [ht1, ht2])
  have hst := cNorm_fourierTruncProd_low_to_high k N hN hδ_sm hδ_per
  have hpow : (N : ℝ) ^ (k + n) * (N : ℝ) ^ (2 * τ₀ + 2 * n) =
      (N : ℝ) ^ (k + (2 * τ₀ + 3 * n)) := by rw [← pow_add]; congr 1; omega
  exact hst.trans ((mul_le_mul_of_nonneg_left hδ_0 (by positivity)).trans_eq <| by
    simp only [C_step, n, τ₀]
    linear_combination
      (2 * (n : ℝ) * (3 : ℝ) ^ n * ((k + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ k) * C_δ *
        cNorm 0 (resError h f I₀ ω ε w) * hpow)

private lemma newton_high_tame_bounds
    {ω : EuclideanSpace ℝ ι} {γ τ : ℝ} (hdioph : IsDiophantineVector ω.ofLp γ τ)
    (s : ℕ) {C_E0 C_S0 C_ξ2 C_ξ1 C_s : ℝ}
    (hCE0 : 0 ≤ C_E0) (hCS0 : 0 ≤ C_S0) (hCξ2 : 0 ≤ C_ξ2) (hCξ1 : 0 ≤ C_ξ1) (hCs : 0 ≤ C_s) :
    ∃ C_a1s C_δs : ℝ, 0 ≤ C_a1s ∧ 0 ≤ C_δs ∧
      ∀ (h : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ)
        (I₀ : EuclideanSpace ℝ ι) (ε : ℝ) (N : ℕ) (_ : 1 ≤ N)
        (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι),
        ContDiff ℝ (⊤ : ℕ∞) w → IsTwoPiPeriodic w → cNorm 1 w ≤ 1 / 64 →
        IsSmoothBounded (frameW w) → IsTwoPiPeriodic (frameW w) →
        IsSmoothBounded (rhsB1 h f I₀ ω ε w) → IsTwoPiPeriodic (rhsB1 h f I₀ ω ε w) →
        IsSmoothBounded (rhsB2 h f I₀ ω ε w) → IsTwoPiPeriodic (rhsB2 h f I₀ ω ε w) →
        IsSmoothBounded (torsionS h f I₀ ω ε w) → IsTwoPiPeriodic (torsionS h f I₀ ω ε w) →
        cNorm 0 (resError h f I₀ ω ε w) ≤ C_E0 →
        cNorm 0 (torsionS h f I₀ ω ε w) ≤ C_S0 →
        ‖newtonXi2Mean h f I₀ ω ε N w‖ ≤
          C_ξ2 * (N : ℝ) ^ (Nat.ceil τ + Fintype.card ι) * cNorm 0 (resError h f I₀ ω ε w) →
        cNorm 0 (newtonXi2 h f I₀ ω ε N w) ≤
          C_ξ2 * (N : ℝ) ^ (Nat.ceil τ + Fintype.card ι) * cNorm 0 (resError h f I₀ ω ε w) →
        cNorm 0 (newtonXi1 h f I₀ ω ε N w) ≤
          C_ξ1 * (N : ℝ) ^ (2 * Nat.ceil τ + 2 * Fintype.card ι) *
            cNorm 0 (resError h f I₀ ω ε w) →
        cNorm s (frameL w) ≤ C_s * (1 + cNorm (s + 1) w) →
        cNorm s (frameW w) ≤ C_s * (1 + cNorm (s + 1) w) →
        cNorm s (torsionS h f I₀ ω ε w) ≤ C_s * (1 + cNorm (s + 2) w) →
        cNorm s (rhsB1 h f I₀ ω ε w) ≤ C_s * (1 + cNorm (s + 1) w) →
        cNorm s (rhsB2 h f I₀ ω ε w) ≤ C_s * (1 + cNorm (s + 1) w) →
          IsSmoothBounded (newtonRhsA1 h f I₀ ω ε N w) ∧
          IsSmoothBounded (newtonDelta h f I₀ ω ε N w) ∧
          cNorm s (newtonRhsA1 h f I₀ ω ε N w) ≤
            C_a1s * (N : ℝ) ^ (Nat.ceil τ + Fintype.card ι) * (1 + cNorm (s + 2) w) ∧
          cNorm s (newtonDelta h f I₀ ω ε N w) ≤
            C_δs * (N : ℝ) ^ (2 * Nat.ceil τ + 2 * Fintype.card ι) * (1 + cNorm (s + 2) w) := by
  have hγ : 0 < γ := hdioph.gamma_pos
  have hsc : 1 ≤ torusScaleConst ι := one_le_torusScaleConst ι
  let n := Fintype.card ι
  let τ₀ := Nat.ceil τ
  let C_hs : ℝ := (n : ℝ) * γ⁻¹ * (3 : ℝ) ^ n * ((s + 1 : ℕ) : ℝ) *
    ((n + 1 : ℕ) : ℝ) ^ (s + τ₀) * (2 : ℝ) ^ (s + 1) * torusScaleConst ι ^ s
  let Kb : ℝ := ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ s * (9 : ℝ) ^ (s ^ 2)
  let C_ξ2s : ℝ := C_hs * C_s + C_ξ2 * C_E0
  let C_a1s : ℝ := C_s + Kb * (C_S0 * C_ξ2s + C_s * C_ξ2 * C_E0)
  let C_ξ1s : ℝ := C_hs * C_a1s
  let C_δs : ℝ := Kb * (2 * C_ξ1s + C_s * C_ξ1 * C_E0 + 4 * C_ξ2s + C_s * C_ξ2 * C_E0)
  have hChs0 : 0 ≤ C_hs := by positivity
  have hKb0 : 0 ≤ Kb := by positivity
  refine ⟨C_a1s, C_δs, by positivity, by positivity, ?_⟩
  intro h f I₀ ε N hN w hw_sm hw_per hw1 hW_sb hW_per hb1_sb hb1_per hb2_sb hb2_per
    hS_sb hS_per hE0_le hS0_le hc_0 hξ2_0 hξ1_0 hLs hWs hSs hb1s hb2s
  have hsb := hw_per.isSmoothBounded hw_sm
  have hL_sb := isSmoothBounded_frameL hw_sm hw_per
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpow1 : (1 : ℝ) ≤ (N : ℝ) ^ (τ₀ + n) := one_le_pow₀ hNge1
  have hNpow_le : (N : ℝ) ^ (τ₀ + n) ≤ (N : ℝ) ^ (2 * τ₀ + 2 * n) :=
    pow_le_pow_right₀ hNge1 (by omega)
  have h1p2 : 0 ≤ 1 + cNorm (s + 2) w := by linarith only [cNorm_nonneg (s + 2) w]
  have h1le1p2 : 1 ≤ 1 + cNorm (s + 2) w := by linarith only [cNorm_nonneg (s + 2) w]
  have hwm : 1 + cNorm (s + 1) w ≤ 1 + cNorm (s + 2) w := by
    linarith only [cNorm_mono (Nat.le_succ (s + 1)) w]
  have hL0 : cNorm 0 (frameL w) ≤ 2 := cNorm_zero_le fun φ ↦ by
    have hLs' : ‖frameL w φ - flatFrameL‖ ≤ 1 / 64 := by
      rw [frameL_sub_flatFrameL]; exact (norm_fderiv_le_cNorm_one hsb φ).trans hw1
    exact (frame_small_estimates hLs').1
  have hW0 : cNorm 0 (frameW w) ≤ 4 := cNorm_zero_le fun φ ↦ by
    have hLs' : ‖frameL w φ - flatFrameL‖ ≤ 1 / 64 := by
      rw [frameL_sub_flatFrameL]; exact (norm_fderiv_le_cNorm_one hsb φ).trans hw1
    exact (frame_small_estimates hLs').2.2.2.2.2.1
  have hc_le : ‖newtonXi2Mean h f I₀ ω ε N w‖ ≤
      C_ξ2 * C_E0 * (N : ℝ) ^ (τ₀ + n) * (1 + cNorm (s + 2) w) :=
    hc_0.trans <| (mul_le_mul_of_nonneg_left hE0_le (by positivity)).trans <|
      (le_mul_of_one_le_right (by positivity) h1le1p2).trans_eq (by ring)
  have hξ2_0' : cNorm 0 (newtonXi2 h f I₀ ω ε N w) ≤ C_ξ2 * C_E0 * (N : ℝ) ^ (τ₀ + n) :=
    hξ2_0.trans ((mul_le_mul_of_nonneg_left hE0_le (by positivity)).trans_eq (by ring))
  have hξ1_0' : cNorm 0 (newtonXi1 h f I₀ ω ε N w) ≤
      C_ξ1 * C_E0 * (N : ℝ) ^ (2 * τ₀ + 2 * n) :=
    hξ1_0.trans ((mul_le_mul_of_nonneg_left hE0_le (by positivity)).trans_eq (by ring))
  have hξ2t_s : cNorm s (newtonXi2Tilde h f I₀ ω ε N w) ≤
      C_hs * C_s * (N : ℝ) ^ (τ₀ + n) * (1 + cNorm (s + 2) w) := by
    have h1 := cNorm_homologicalTruncVec_same_order hdioph s N hN hb2_sb.1 hb2_per
    exact h1.trans <| (mul_le_mul_of_nonneg_left
      (hb2s.trans (mul_le_mul_of_nonneg_left hwm hCs)) (by positivity)).trans_eq
      (by simp only [C_hs, n, τ₀]; ring)
  have hξ2_s : cNorm s (newtonXi2 h f I₀ ω ε N w) ≤
      C_ξ2s * (N : ℝ) ^ (τ₀ + n) * (1 + cNorm (s + 2) w) := by
    have heq : newtonXi2 h f I₀ ω ε N w =
        newtonXi2Tilde h f I₀ ω ε N w + fun _ ↦ newtonXi2Mean h f I₀ ω ε N w := rfl
    rw [heq]
    have h1 := cNorm_add_le s (isSmoothBounded_homologicalTruncVec ω N (rhsB2 h f I₀ ω ε w))
      (isSmoothBounded_const (newtonXi2Mean h f I₀ ω ε N w))
    rw [cNorm_const] at h1
    exact h1.trans ((add_le_add hξ2t_s hc_le).trans_eq (by simp only [C_ξ2s]; ring))
  obtain ⟨hSξ2_sb, hSξ2_bd⟩ := cNorm_clm_apply_vec_le s hS_sb
    (isSmoothBounded_newtonXi2 h f I₀ ω ε N w)
  have ha1_eq : newtonRhsA1 h f I₀ ω ε N w =
      -(rhsB1 h f I₀ ω ε w + fun φ ↦ torsionS h f I₀ ω ε w φ (newtonXi2 h f I₀ ω ε N w φ)) := rfl
  have ha1_sb : IsSmoothBounded (newtonRhsA1 h f I₀ ω ε N w) :=
    ha1_eq ▸ (hb1_sb.add hSξ2_sb).neg
  have ha1_s : cNorm s (newtonRhsA1 h f I₀ ω ε N w) ≤
      C_a1s * (N : ℝ) ^ (τ₀ + n) * (1 + cNorm (s + 2) w) := by
    rw [ha1_eq, cNorm_neg]
    have hadd := cNorm_add_le s hb1_sb hSξ2_sb
    have hb1' : cNorm s (rhsB1 h f I₀ ω ε w) ≤ C_s * (N : ℝ) ^ (τ₀ + n) * (1 + cNorm (s + 2) w) :=
      (hb1s.trans (mul_le_mul_of_nonneg_left hwm hCs)).trans
        ((mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCs hNpow1) h1p2))
    have ht1 : cNorm 0 (torsionS h f I₀ ω ε w) * cNorm s (newtonXi2 h f I₀ ω ε N w) ≤
        C_S0 * C_ξ2s * (N : ℝ) ^ (τ₀ + n) * (1 + cNorm (s + 2) w) :=
      (mul_le_mul hS0_le hξ2_s (cNorm_nonneg _ _) hCS0).trans_eq (by ring)
    have ht2 : cNorm s (torsionS h f I₀ ω ε w) * cNorm 0 (newtonXi2 h f I₀ ω ε N w) ≤
        C_s * C_ξ2 * C_E0 * (N : ℝ) ^ (τ₀ + n) * (1 + cNorm (s + 2) w) :=
      (mul_le_mul hSs hξ2_0' (cNorm_nonneg _ _) (by positivity)).trans_eq (by ring)
    have hprod : cNorm s (fun φ ↦ torsionS h f I₀ ω ε w φ (newtonXi2 h f I₀ ω ε N w φ)) ≤
        Kb * (C_S0 * C_ξ2s + C_s * C_ξ2 * C_E0) * (N : ℝ) ^ (τ₀ + n) * (1 + cNorm (s + 2) w) :=
      hSξ2_bd.trans ((mul_le_mul_of_nonneg_left (show
          cNorm 0 (torsionS h f I₀ ω ε w) * cNorm s (newtonXi2 h f I₀ ω ε N w) +
          cNorm s (torsionS h f I₀ ω ε w) * cNorm 0 (newtonXi2 h f I₀ ω ε N w) ≤
          (C_S0 * C_ξ2s + C_s * C_ξ2 * C_E0) * (N : ℝ) ^ (τ₀ + n) * (1 + cNorm (s + 2) w) by
            linarith only [ht1, ht2]) hKb0).trans_eq (by simp only [Kb]; ring))
    exact (hadd.trans (add_le_add hb1' hprod)).trans_eq (by simp only [C_a1s]; ring)
  have ha1_per : IsTwoPiPeriodic (newtonRhsA1 h f I₀ ω ε N w) := fun φ k ↦ by
    simp only [newtonRhsA1_def, hb1_per φ k, hS_per φ k,
      isTwoPiPeriodic_newtonXi2 h f I₀ ω ε N w φ k]
  have hξ1_s : cNorm s (newtonXi1 h f I₀ ω ε N w) ≤
      C_ξ1s * (N : ℝ) ^ (2 * τ₀ + 2 * n) * (1 + cNorm (s + 2) w) := by
    have h1 := cNorm_homologicalTruncVec_same_order hdioph s N hN ha1_sb.1 ha1_per
    have hpow : (N : ℝ) ^ (τ₀ + n) * (N : ℝ) ^ (τ₀ + n) = (N : ℝ) ^ (2 * τ₀ + 2 * n) := by
      rw [← pow_add]; congr 1; omega
    exact h1.trans ((mul_le_mul_of_nonneg_left ha1_s (by positivity)).trans_eq <| by
      simp only [C_ξ1s, C_hs, n, τ₀]
      linear_combination C_hs * C_a1s * (1 + cNorm (s + 2) w) * hpow)
  obtain ⟨hLξ1_sb, hLξ1_bd⟩ := cNorm_clm_apply_vec_le s hL_sb
    (isSmoothBounded_newtonXi1 h f I₀ ω ε N w)
  obtain ⟨hWξ2_sb, hWξ2_bd⟩ := cNorm_clm_apply_vec_le s hW_sb
    (isSmoothBounded_newtonXi2 h f I₀ ω ε N w)
  have hδ_eq : newtonDelta h f I₀ ω ε N w =
      (fun φ ↦ frameL w φ (newtonXi1 h f I₀ ω ε N w φ)) +
      fun φ ↦ frameW w φ (newtonXi2 h f I₀ ω ε N w φ) := rfl
  have hδ_sb : IsSmoothBounded (newtonDelta h f I₀ ω ε N w) := hδ_eq ▸ hLξ1_sb.add hWξ2_sb
  refine ⟨ha1_sb, hδ_sb, ha1_s, ?_⟩
  rw [hδ_eq]
  have hadd := cNorm_add_le s hLξ1_sb hWξ2_sb
  have hL1 : cNorm 0 (frameL w) * cNorm s (newtonXi1 h f I₀ ω ε N w) ≤
      2 * C_ξ1s * (N : ℝ) ^ (2 * τ₀ + 2 * n) * (1 + cNorm (s + 2) w) :=
    (mul_le_mul hL0 hξ1_s (cNorm_nonneg _ _) (by norm_num)).trans_eq (by ring)
  have hL2 : cNorm s (frameL w) * cNorm 0 (newtonXi1 h f I₀ ω ε N w) ≤
      C_s * C_ξ1 * C_E0 * (N : ℝ) ^ (2 * τ₀ + 2 * n) * (1 + cNorm (s + 2) w) :=
    (mul_le_mul (hLs.trans (mul_le_mul_of_nonneg_left hwm hCs)) hξ1_0'
      (cNorm_nonneg _ _) (by positivity)).trans_eq (by ring)
  have hW1 : cNorm 0 (frameW w) * cNorm s (newtonXi2 h f I₀ ω ε N w) ≤
      4 * C_ξ2s * (N : ℝ) ^ (2 * τ₀ + 2 * n) * (1 + cNorm (s + 2) w) :=
    (mul_le_mul hW0 (hξ2_s.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hNpow_le (by positivity)) h1p2))
      (cNorm_nonneg _ _) (by norm_num)).trans_eq (by ring)
  have hW2 : cNorm s (frameW w) * cNorm 0 (newtonXi2 h f I₀ ω ε N w) ≤
      C_s * C_ξ2 * C_E0 * (N : ℝ) ^ (2 * τ₀ + 2 * n) * (1 + cNorm (s + 2) w) :=
    (mul_le_mul (hWs.trans (mul_le_mul_of_nonneg_left hwm hCs))
      (hξ2_0'.trans (mul_le_mul_of_nonneg_left hNpow_le (by positivity)))
      (cNorm_nonneg _ _) (by positivity)).trans_eq (by ring)
  have hp1 := hLξ1_bd.trans (mul_le_mul_of_nonneg_left (show
      cNorm 0 (frameL w) * cNorm s (newtonXi1 h f I₀ ω ε N w) +
      cNorm s (frameL w) * cNorm 0 (newtonXi1 h f I₀ ω ε N w) ≤
      (2 * C_ξ1s + C_s * C_ξ1 * C_E0) * (N : ℝ) ^ (2 * τ₀ + 2 * n) * (1 + cNorm (s + 2) w) by
        linarith only [hL1, hL2]) hKb0)
  have hp2 := hWξ2_bd.trans (mul_le_mul_of_nonneg_left (show
      cNorm 0 (frameW w) * cNorm s (newtonXi2 h f I₀ ω ε N w) +
      cNorm s (frameW w) * cNorm 0 (newtonXi2 h f I₀ ω ε N w) ≤
      (4 * C_ξ2s + C_s * C_ξ2 * C_E0) * (N : ℝ) ^ (2 * τ₀ + 2 * n) * (1 + cNorm (s + 2) w) by
        linarith only [hW1, hW2]) hKb0)
  exact (hadd.trans (add_le_add hp1 hp2)).trans_eq (by simp only [C_δs, Kb]; ring)

private lemma newton_dE_and_Om_bounds
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h D)
    {I₀ ω : EuclideanSpace ℝ ι} {γ τ : ℝ} (hdioph : IsDiophantineVector ω.ofLp γ τ)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D) (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.univ ×ˢ D))
    {s : ℕ} (hs : Nat.ceil τ + 2 * Fintype.card ι + 2 ≤ s)
    {C_s : ℝ} (hCs0 : 0 ≤ C_s) :
    ∃ C_dE_tail C_Om_tail : ℝ, 0 ≤ C_dE_tail ∧ 0 ≤ C_Om_tail ∧
      ∀ (ε : ℝ) (N : ℕ), 1 ≤ N →
      ∀ w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        ContDiff ℝ (⊤ : ℕ∞) w → IsTwoPiPeriodic w → cNorm 1 w ≤ 1 / 64 →
        (∀ φ, I₀ + (w φ).2 ∈ D) →
        IsSmoothBounded (resError h f I₀ ω ε w) →
        IsSmoothBounded (frameOm w) →
        cNorm s (resError h f I₀ ω ε w) ≤ C_s * (1 + cNorm (s + 1) w) →
        cNorm s (frameOm w) ≤ C_s * (1 + cNorm (s + 1) w) →
          cNorm 1 (resError h f I₀ ω ε w) ≤
            (4 * (Fintype.card ι : ℝ) * (3 : ℝ) ^ Fintype.card ι *
              ((Fintype.card ι + 1 : ℕ) : ℝ)) * (N : ℝ) ^ (Fintype.card ι + 1) *
              cNorm 0 (resError h f I₀ ω ε w) +
            C_dE_tail * ((N : ℝ) ^ (s - (Fintype.card ι + 2)))⁻¹ *
              (1 + cNorm (s + 1) w) ∧
          cNorm 0 (frameOm w) ≤
            (32 * (Fintype.card ι : ℝ) ^ 3 * γ⁻¹ * (9 : ℝ) ^ Fintype.card ι *
              ((Fintype.card ι + 1 : ℕ) : ℝ) ^ (Nat.ceil τ + 1)) *
              (N : ℝ) ^ (Nat.ceil τ + 2 * Fintype.card ι + 1) *
              cNorm 0 (resError h f I₀ ω ε w) +
            C_Om_tail * ((N : ℝ) ^ (s - (Nat.ceil τ + 2 * Fintype.card ι + 2)))⁻¹ *
              (1 + cNorm (s + 1) w) := by
  have hγ : 0 < γ := hdioph.gamma_pos
  have hsc : 1 ≤ torusScaleConst ι := one_le_torusScaleConst ι
  have hlw : 0 ≤ latticeWeightSum ι := latticeWeightSum_nonneg ι
  let n := Fintype.card ι
  let τ₀ := Nat.ceil τ
  let C_dE_tail : ℝ := (2 * (n : ℝ) * ((1 + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 1 *
    (2 : ℝ) ^ (s + 1) * torusScaleConst ι ^ s * latticeWeightSum ι) * C_s
  let C_rec1 : ℝ := (n : ℝ) ^ 2 * γ⁻¹ * (3 : ℝ) ^ n * ((n + 1 : ℕ) : ℝ) ^ τ₀
  let C_rec2 : ℝ := (n : ℝ) ^ 2 * (2 : ℝ) ^ (s + 1) * torusScaleConst ι ^ s * latticeWeightSum ι
  let C_Om_tail : ℝ := 8 * C_rec1 * C_dE_tail + C_rec2 * C_s
  have hCdEt : 0 ≤ C_dE_tail := by positivity
  have hCrec1 : 0 ≤ C_rec1 := by positivity
  have hCrec2 : 0 ≤ C_rec2 := by positivity
  refine ⟨C_dE_tail, C_Om_tail, hCdEt, by positivity, ?_⟩
  intro ε N hN w hw_sm hw_per hw1 hwD hE_sb hOm_sb hEs hOms
  have hsb := hw_per.isSmoothBounded hw_sm
  have h1p1 : 0 ≤ 1 + cNorm (s + 1) w := by linarith only [cNorm_nonneg (s + 1) w]
  obtain ⟨_, hOm_per, hE_per, _, _, _⟩ := frame_maps_periodic hD hf_per I₀ ω ε hw_per hwD
  have hE_split : resError h f I₀ ω ε w = fourierTruncProd N (resError h f I₀ ω ε w) +
      (resError h f I₀ ω ε w - fourierTruncProd N (resError h f I₀ ω ε w)) := by
    funext φ; simp
  have hE_low := cNorm_fourierTruncProd_low_to_high 1 N hN hE_sb.1 hE_per
  have hE_tail := cNorm_sub_fourierTruncProd_le 1 s N hN (by omega) hE_sb.1 hE_per
  have hdE : cNorm 1 (resError h f I₀ ω ε w) ≤
      (4 * (n : ℝ) * (3 : ℝ) ^ n * ((n + 1 : ℕ) : ℝ)) * (N : ℝ) ^ (n + 1) *
        cNorm 0 (resError h f I₀ ω ε w) +
      C_dE_tail * ((N : ℝ) ^ (s - (n + 2)))⁻¹ * (1 + cNorm (s + 1) w) := by
    have hadd := cNorm_add_le 1 (isSmoothBounded_fourierTruncProd N (resError h f I₀ ω ε w))
      (hE_sb.sub (isSmoothBounded_fourierTruncProd N (resError h f I₀ ω ε w)))
    rw [← hE_split] at hadd
    have hl : cNorm 1 (fourierTruncProd N (resError h f I₀ ω ε w)) ≤
        (4 * (n : ℝ) * (3 : ℝ) ^ n * ((n + 1 : ℕ) : ℝ)) * (N : ℝ) ^ (n + 1) *
          cNorm 0 (resError h f I₀ ω ε w) :=
      hE_low.trans_eq (by
        have he : (1 + n : ℕ) = n + 1 := add_comm 1 n
        rw [he]; simp only [n, pow_one]; push_cast; ring)
    have ht : cNorm 1 (resError h f I₀ ω ε w - fourierTruncProd N (resError h f I₀ ω ε w)) ≤
        C_dE_tail * ((N : ℝ) ^ (s - (n + 2)))⁻¹ * (1 + cNorm (s + 1) w) :=
      hE_tail.trans ((mul_le_mul_of_nonneg_left hEs (by positivity)).trans_eq
        (by
          have he : (1 + n + 1 : ℕ) = n + 2 := by omega
          simp only [C_dE_tail, n]; rw [he]; ring))
    exact hadd.trans (add_le_add hl ht)
  refine ⟨hdE, ?_⟩
  have hld_Om : cNorm 0 (lineDerivR (frameOm w) ω) ≤ 8 * cNorm 1 (resError h f I₀ ω ε w) :=
    cNorm_zero_le fun φ ↦ by
      have hLs : ‖frameL w φ - flatFrameL‖ ≤ 1 / 64 := by
        rw [frameL_sub_flatFrameL]; exact (norm_fderiv_le_cNorm_one hsb φ).trans hw1
      have hL2 : ‖frameL w φ‖ ≤ 2 := (frame_small_estimates hLs).1
      calc ‖lineDerivR (frameOm w) ω φ‖
          ≤ 4 * ‖frameL w φ‖ * ‖fderiv ℝ (resError h f I₀ ω ε w) φ‖ :=
            norm_lineDerivR_frameOm_le hD hh hf_sm I₀ ω ε hw_sm hwD φ
        _ ≤ 4 * 2 * cNorm 1 (resError h f I₀ ω ε w) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hL2 (by norm_num))
              (norm_fderiv_le_cNorm_one hE_sb φ) (norm_nonneg _) (by norm_num)
        _ = 8 * cNorm 1 (resError h f I₀ ω ε w) := by ring
  have hrec := cNorm_zero_clm_le_of_lineDerivR_of_torusMeanV_zero hdioph s N hN (by omega)
    hOm_sb.1 hOm_per (torusMeanV_frameOm_eq_zero hw_sm hw_per)
  have hterm1 : C_rec1 * (N : ℝ) ^ (τ₀ + n) * cNorm 0 (lineDerivR (frameOm w) ω) ≤
      (32 * (n : ℝ) ^ 3 * γ⁻¹ * (9 : ℝ) ^ n * ((n + 1 : ℕ) : ℝ) ^ (τ₀ + 1)) *
        (N : ℝ) ^ (τ₀ + 2 * n + 1) * cNorm 0 (resError h f I₀ ω ε w) +
      (8 * C_rec1 * C_dE_tail) * ((N : ℝ) ^ (s - (τ₀ + 2 * n + 2)))⁻¹ *
        (1 + cNorm (s + 1) w) := by
    have h1 := mul_le_mul_of_nonneg_left (hld_Om.trans (mul_le_mul_of_nonneg_left hdE
      (by norm_num))) (mul_nonneg hCrec1 (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (τ₀ + n)))
    have hp_low : C_rec1 * (N : ℝ) ^ (τ₀ + n) *
        (8 * ((4 * (n : ℝ) * (3 : ℝ) ^ n * ((n + 1 : ℕ) : ℝ)) * (N : ℝ) ^ (n + 1) *
          cNorm 0 (resError h f I₀ ω ε w))) =
        (32 * (n : ℝ) ^ 3 * γ⁻¹ * (9 : ℝ) ^ n * ((n + 1 : ℕ) : ℝ) ^ (τ₀ + 1)) *
          (N : ℝ) ^ (τ₀ + 2 * n + 1) * cNorm 0 (resError h f I₀ ω ε w) := by
      have h39 : (3 : ℝ) ^ n * (3 : ℝ) ^ n = (9 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      have hNpow : (N : ℝ) ^ (τ₀ + n) * (N : ℝ) ^ (n + 1) = (N : ℝ) ^ (τ₀ + 2 * n + 1) := by
        rw [← pow_add]; congr 1; omega
      have hn1 : ((n + 1 : ℕ) : ℝ) ^ τ₀ * ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) ^ (τ₀ + 1) := by
        rw [pow_succ]
      simp only [C_rec1]
      calc (n : ℝ) ^ 2 * γ⁻¹ * (3 : ℝ) ^ n * ((n + 1 : ℕ) : ℝ) ^ τ₀ * (N : ℝ) ^ (τ₀ + n) *
            (8 * (4 * (n : ℝ) * (3 : ℝ) ^ n * ((n + 1 : ℕ) : ℝ) * (N : ℝ) ^ (n + 1) *
              cNorm 0 (resError h f I₀ ω ε w)))
          = 32 * (n : ℝ) ^ 3 * γ⁻¹ * ((3 : ℝ) ^ n * (3 : ℝ) ^ n) *
            (((n + 1 : ℕ) : ℝ) ^ τ₀ * ((n + 1 : ℕ) : ℝ)) *
            ((N : ℝ) ^ (τ₀ + n) * (N : ℝ) ^ (n + 1)) * cNorm 0 (resError h f I₀ ω ε w) := by ring
        _ = _ := by rw [h39, hn1, hNpow]
    have hp_tail : C_rec1 * (N : ℝ) ^ (τ₀ + n) *
        (8 * (C_dE_tail * ((N : ℝ) ^ (s - (n + 2)))⁻¹ * (1 + cNorm (s + 1) w))) ≤
        (8 * C_rec1 * C_dE_tail) * ((N : ℝ) ^ (s - (τ₀ + 2 * n + 2)))⁻¹ *
          (1 + cNorm (s + 1) w) := by
      have hp := pow_mul_inv_pow_le (N := N) (a := τ₀ + n) (d := n + 2)
        (K := τ₀ + 2 * n + 2) (s := s) hN (by omega) hs
      calc C_rec1 * (N : ℝ) ^ (τ₀ + n) *
            (8 * (C_dE_tail * ((N : ℝ) ^ (s - (n + 2)))⁻¹ * (1 + cNorm (s + 1) w)))
          = (8 * C_rec1 * C_dE_tail) *
            ((N : ℝ) ^ (τ₀ + n) * ((N : ℝ) ^ (s - (n + 2)))⁻¹) * (1 + cNorm (s + 1) w) := by ring
        _ ≤ (8 * C_rec1 * C_dE_tail) * ((N : ℝ) ^ (s - (τ₀ + 2 * n + 2)))⁻¹ *
            (1 + cNorm (s + 1) w) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) h1p1
    linarith only [h1, hp_low, hp_tail]
  have hterm2 : C_rec2 * ((N : ℝ) ^ (s - (n + 1)))⁻¹ * cNorm s (frameOm w) ≤
      (C_rec2 * C_s) * ((N : ℝ) ^ (s - (τ₀ + 2 * n + 2)))⁻¹ * (1 + cNorm (s + 1) w) := by
    have hp := pow_mul_inv_pow_le (N := N) (a := 0) (d := n + 1)
      (K := τ₀ + 2 * n + 2) (s := s) hN (by omega) hs
    rw [pow_zero, one_mul] at hp
    calc C_rec2 * ((N : ℝ) ^ (s - (n + 1)))⁻¹ * cNorm s (frameOm w)
        ≤ C_rec2 * ((N : ℝ) ^ (s - (n + 1)))⁻¹ * (C_s * (1 + cNorm (s + 1) w)) :=
          mul_le_mul_of_nonneg_left hOms (by positivity)
      _ = (C_rec2 * C_s) * ((N : ℝ) ^ (s - (n + 1)))⁻¹ * (1 + cNorm (s + 1) w) := by ring
      _ ≤ (C_rec2 * C_s) * ((N : ℝ) ^ (s - (τ₀ + 2 * n + 2)))⁻¹ * (1 + cNorm (s + 1) w) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) h1p1
  have hrec' : cNorm 0 (frameOm w) ≤
      C_rec1 * (N : ℝ) ^ (τ₀ + n) * cNorm 0 (lineDerivR (frameOm w) ω) +
      C_rec2 * ((N : ℝ) ^ (s - (n + 1)))⁻¹ * cNorm s (frameOm w) := by
    simpa only [C_rec1, C_rec2, n, τ₀] using hrec
  have hsum := hrec'.trans (add_le_add hterm1 hterm2)
  exact hsum.trans_eq (by simp only [C_Om_tail, n, τ₀]; ring)

/-! ### Main smooth KAM Newton step theorem -/

/-- Uniform $C^k$ step bounds and quadratic-plus-tail residual contraction for the smoothed
KAM Newton step `newtonStep`. -/
theorem exists_kam_newton_step_bounds
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h D)
    {I₀ : EuclideanSpace ℝ ι} (hI₀ : I₀ ∈ D)
    (hnd : IsKolmogorovNondegenerate h I₀)
    {γ τ : ℝ} (hdioph : IsDiophantineVector (gradient h I₀).ofLp γ τ)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_sub : Metric.closedBall I₀ r₀ ⊆ D)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D) (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.univ ×ˢ D)) :
    ∃ (η₂ ε₁ C_init C_quad : ℝ) (C_step C_err : ℕ → ℝ),
      0 < η₂ ∧ η₂ ≤ min (1 / 64) (r₀ / 2) ∧ 0 < ε₁ ∧ ε₁ ≤ 1 ∧
      0 ≤ C_init ∧ 0 ≤ C_quad ∧ (∀ k, 0 ≤ C_step k) ∧ (∀ s, 0 ≤ C_err s) ∧
      (∀ ε : ℝ, cNorm 0 (resError h f I₀ (gradient h I₀) ε 0) ≤ C_init * |ε|) ∧
      ∀ (ε : ℝ), |ε| ≤ ε₁ → ∀ (N : ℕ), 1 ≤ N →
      ∀ w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        ContDiff ℝ (⊤ : ℕ∞) w → IsTwoPiPeriodic w → cNorm 2 w ≤ η₂ →
          let Δw := newtonStep h f I₀ (gradient h I₀) ε N w
          ContDiff ℝ (⊤ : ℕ∞) Δw ∧ IsTwoPiPeriodic Δw ∧
          (∀ k : ℕ, cNorm k Δw ≤
            C_step k * (N : ℝ) ^ (k + (2 * Nat.ceil τ + 3 * Fintype.card ι)) *
              cNorm 0 (resError h f I₀ (gradient h I₀) ε w)) ∧
          (cNorm 0 Δw ≤ r₀ / 2 →
            ∀ s : ℕ, 4 * Nat.ceil τ + 6 * Fintype.card ι + 2 ≤ s →
              cNorm 0 (resError h f I₀ (gradient h I₀) ε (w + Δw)) ≤
                C_quad * (N : ℝ) ^ (4 * Nat.ceil τ + 6 * Fintype.card ι + 2) *
                  (cNorm 0 (resError h f I₀ (gradient h I₀) ε w)) ^ 2 +
                C_err s *
                  ((N : ℝ) ^ (s - (4 * Nat.ceil τ + 6 * Fintype.card ι + 2)))⁻¹ *
                  (1 + cNorm (s + 2) w)) := by
  let ω := gradient h I₀
  let n := Fintype.card ι
  let τ₀ := Nat.ceil τ
  let K₀ := 4 * τ₀ + 6 * n + 2
  have hγ : 0 < γ := hdioph.gamma_pos
  have hsc : 1 ≤ torusScaleConst ι := one_le_torusScaleConst ι
  have hlw : 0 ≤ latticeWeightSum ι := latticeWeightSum_nonneg ι
  obtain ⟨η₂, hη₂_pos, hη₂_le, ε₁, hε₁_pos, hε₁_le, M_S, hMS_pos, hmean_inv⟩ :=
    exists_meanTorsion_invertible hD hh hI₀ hnd hr₀_pos hr₀_sub hf_per hf_sm ω
  obtain ⟨C_init, hCinit0, hCinit⟩ :=
    exists_cNorm_resError_zero_le hD hh hr₀_pos hr₀_sub hf_per hf_sm
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_uniform_bounds_perturbedField hD hh hr₀_sub hf_per hf_sm 1
  obtain ⟨C₂, hC₂0, hC₂⟩ := taylor_second_order_perturbedField hD hh hr₀_sub hf_per hf_sm
  have htame_all : ∀ s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, |ε| ≤ 1 →
      ∀ w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        ContDiff ℝ (⊤ : ℕ∞) w → IsTwoPiPeriodic w → cNorm 2 w ≤ min (1 / 64) (r₀ / 2) →
          IsSmoothBounded (frameW w) ∧ IsSmoothBounded (frameOm w) ∧
          IsSmoothBounded (resError h f I₀ ω ε w) ∧ IsSmoothBounded (torsionS h f I₀ ω ε w) ∧
          IsSmoothBounded (rhsB1 h f I₀ ω ε w) ∧ IsSmoothBounded (rhsB2 h f I₀ ω ε w) ∧
          cNorm s (frameL w) ≤ C * (1 + cNorm (s + 1) w) ∧
          cNorm s (frameW w) ≤ C * (1 + cNorm (s + 1) w) ∧
          cNorm s (frameOm w) ≤ C * (1 + cNorm (s + 1) w) ∧
          cNorm s (resError h f I₀ ω ε w) ≤ C * (1 + cNorm (s + 1) w) ∧
          cNorm s (torsionS h f I₀ ω ε w) ≤ C * (1 + cNorm (s + 2) w) ∧
          cNorm s (rhsB1 h f I₀ ω ε w) ≤ C * (1 + cNorm (s + 1) w) ∧
          cNorm s (rhsB2 h f I₀ ω ε w) ≤ C * (1 + cNorm (s + 1) w) :=
    fun s ↦ exists_tame_frame_bounds hD hh hr₀_pos hr₀_sub hf_per hf_sm ω s
  choose Ct hCt0 hCt using htame_all
  let C_E0 : ℝ := 2 * Ct 0
  let C_S0 : ℝ := 2 * Ct 0
  have hCE0 : 0 ≤ C_E0 := by have := hCt0 0; positivity
  have hCS0 : 0 ≤ C_S0 := by have := hCt0 0; positivity
  obtain ⟨C_ξ2, C_a1, C_ξ1, C_dξ2, C_dξ1, C_step, hCξ2, hCa1, hCξ1, hCdξ2, hCdξ1, hCstep0, hlow⟩ :=
    newton_low_bounds hdioph hMS_pos.le hCS0
  let C_dE_low : ℝ := 4 * (n : ℝ) * (3 : ℝ) ^ n * ((n + 1 : ℕ) : ℝ)
  let C_Om_low : ℝ := 32 * (n : ℝ) ^ 3 * γ⁻¹ * (9 : ℝ) ^ n * ((n + 1 : ℕ) : ℝ) ^ (τ₀ + 1)
  have hCdE_low : 0 ≤ C_dE_low := by positivity
  have hCOm_low : 0 ≤ C_Om_low := by positivity
  let C_quad : ℝ := 2 * (4 * C_Om_low * C_dξ2 + 8 * C_dE_low * C_ξ1 + C_Om_low * C_dξ1 +
    8 * C_dE_low * C_ξ2 + 4 * C_dE_low * C_ξ1) + C₂ * (C_step 0) ^ 2
  have hCquad0 : 0 ≤ C_quad := by have := hCstep0 0; positivity
  have herr_each : ∀ s : ℕ, ∃ C_es : ℝ, 0 ≤ C_es ∧ (K₀ ≤ s →
      ∀ (ε : ℝ), |ε| ≤ ε₁ → ∀ (N : ℕ), 1 ≤ N →
      ∀ w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        ContDiff ℝ (⊤ : ℕ∞) w → IsTwoPiPeriodic w → cNorm 2 w ≤ η₂ →
        cNorm 0 (newtonStep h f I₀ ω ε N w) ≤ r₀ / 2 →
          cNorm 0 (resError h f I₀ ω ε (w + newtonStep h f I₀ ω ε N w)) ≤
            C_quad * (N : ℝ) ^ K₀ * (cNorm 0 (resError h f I₀ ω ε w)) ^ 2 +
            C_es * ((N : ℝ) ^ (s - K₀))⁻¹ * (1 + cNorm (s + 2) w)) := by
    intro s
    by_cases hs : K₀ ≤ s
    · obtain ⟨C_a1s, C_δs, hCa1s, hCδs, hhigh⟩ :=
        newton_high_tame_bounds hdioph s hCE0 hCS0 hCξ2 hCξ1 (hCt0 s)
      obtain ⟨C_dE_tail, C_Om_tail, hCdEt, hCOmt, hdEOm⟩ :=
        newton_dE_and_Om_bounds hD hh hdioph hf_per hf_sm (s := s) (by omega) (hCt0 s)
      let C_trV0 : ℝ := (n : ℝ) * ((0 + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 0 *
        (2 : ℝ) ^ (s + 1) * torusScaleConst ι ^ s * latticeWeightSum ι
      let C_trP1 : ℝ := 2 * (n : ℝ) * ((1 + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 1 *
        (2 : ℝ) ^ (s + 1) * torusScaleConst ι ^ s * latticeWeightSum ι
      have hCtrV0 : 0 ≤ C_trV0 := by positivity
      have hCtrP1 : 0 ≤ C_trP1 := by positivity
      let C_es : ℝ := 2 * (C_trV0 * C_a1s + 4 * C_Om_tail * C_dξ2 * C_E0 +
        8 * C_dE_tail * C_ξ1 * C_E0 + C_trV0 * Ct s + C_Om_tail * C_dξ1 * C_E0 +
        8 * C_dE_tail * C_ξ2 * C_E0 + 4 * C_dE_tail * C_ξ1 * C_E0) +
        (‖ω‖ + C₁) * C_trP1 * C_δs
      refine ⟨C_es, by have := hCt0 s; positivity, fun _ ε hε N hN w hw_sm hw_per hw2 hΔ0 ↦ ?_⟩
      have hε1 : |ε| ≤ 1 := hε.trans hε₁_le
      have hw_min : cNorm 2 w ≤ min (1 / 64) (r₀ / 2) := hw2.trans hη₂_le
      have hw_64 : cNorm 2 w ≤ 1 / 64 := hw_min.trans (min_le_left _ _)
      have hw_r : cNorm 2 w ≤ r₀ / 2 := hw_min.trans (min_le_right _ _)
      have hw1 : cNorm 1 w ≤ 1 / 64 := (cNorm_mono (by norm_num) w).trans hw_64
      have hsb := hw_per.isSmoothBounded hw_sm
      have hw_ball2 : ∀ φ, ‖(w φ).2‖ ≤ r₀ / 2 := fun φ ↦
        (norm_snd_le (w φ)).trans ((norm_apply_le_cNorm (k := 2) hsb φ).trans hw_r)
      have hwD : ∀ φ, I₀ + (w φ).2 ∈ D := fun φ ↦ hr₀_sub <| by
        have h2 := hw_ball2 φ
        simpa [Metric.mem_closedBall, dist_eq_norm] using
          show ‖(w φ).2‖ ≤ r₀ by linarith only [h2, norm_nonneg (w φ).2]
      obtain ⟨hW_per, _, _, hb1_per, hb2_per, hS_per⟩ :=
        frame_maps_periodic hD hf_per I₀ ω ε hw_per hwD
      obtain ⟨hW_sb, hOm_sb, hE_sb, hS_sb, hb1_sb, hb2_sb, _, _, _, hE0_s, hS0_s, _, _⟩ :=
        hCt 0 ε hε1 w hw_sm hw_per hw_min
      obtain ⟨_, _, _, _, _, _, hLs, hWs, hOms, hEs, hSs, hb1s, hb2s⟩ :=
        hCt s ε hε1 w hw_sm hw_per hw_min
      obtain ⟨hinv, hinv_bd⟩ := hmean_inv ε hε w hw_sm hw_per hw2
      rw [zero_add] at hE0_s hS0_s
      have hE0_bd : cNorm 0 (resError h f I₀ ω ε w) ≤ C_E0 :=
        hE0_s.trans <| (mul_le_mul_of_nonneg_left (show 1 + cNorm 1 w ≤ 2 by linarith only [hw1])
          (hCt0 0)).trans_eq (by simp only [C_E0]; ring)
      have hS0_bd : cNorm 0 (torsionS h f I₀ ω ε w) ≤ C_S0 :=
        hS0_s.trans <| (mul_le_mul_of_nonneg_left (show 1 + cNorm 2 w ≤ 2 by linarith only [hw_64])
          (hCt0 0)).trans_eq (by simp only [C_S0]; ring)
      obtain ⟨hc_0, hξ2_0, _, hξ1_0, hdξ2_0, hdξ1_0, hstep_k⟩ :=
        hlow h f I₀ ε N hN w hw_sm hw_per hw1 hW_sb hW_per hE_sb hb1_sb hb1_per hb2_sb hb2_per
          hS_sb hS_per hS0_bd hinv_bd
      obtain ⟨ha1_sb, hδ_sb, ha1_s, hδ_s⟩ :=
        hhigh h f I₀ ε N hN w hw_sm hw_per hw1 hW_sb hW_per hb1_sb hb1_per hb2_sb hb2_per
          hS_sb hS_per hE0_bd hS0_bd hc_0 hξ2_0 hξ1_0 hLs hWs hSs hb1s hb2s
      obtain ⟨hdE, hOm0⟩ := hdEOm ε N hN w hw_sm hw_per hw1 hwD hE_sb hOm_sb hEs hOms
      have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hE0_nn : 0 ≤ cNorm 0 (resError h f I₀ ω ε w) := cNorm_nonneg _ _
      have h1p2 : 0 ≤ 1 + cNorm (s + 2) w := by linarith only [cNorm_nonneg (s + 2) w]
      have hwm : 1 + cNorm (s + 1) w ≤ 1 + cNorm (s + 2) w := by
        linarith only [cNorm_mono (Nat.le_succ (s + 1)) w]
      have ha1_per : IsTwoPiPeriodic (newtonRhsA1 h f I₀ ω ε N w) := fun φ k ↦ by
        simp only [newtonRhsA1_def, hb1_per φ k, hS_per φ k,
          isTwoPiPeriodic_newtonXi2 h f I₀ ω ε N w φ k]
      have hδ_per : IsTwoPiPeriodic (newtonDelta h f I₀ ω ε N w) := fun φ k ↦ by
        simp only [newtonDelta_def, isTwoPiPeriodic_frameL hw_per φ k, hW_per φ k,
          isTwoPiPeriodic_newtonXi1 h f I₀ ω ε N w φ k,
          isTwoPiPeriodic_newtonXi2 h f I₀ ω ε N w φ k]
      have ha1_tail : cNorm 0 (newtonRhsA1 h f I₀ ω ε N w -
            fourierTruncVec N (newtonRhsA1 h f I₀ ω ε N w)) ≤
          C_trV0 * C_a1s * ((N : ℝ) ^ (s - K₀))⁻¹ * (1 + cNorm (s + 2) w) := by
        have h1 := cNorm_sub_fourierTruncVec_le 0 s N hN (by omega) ha1_sb.1 ha1_per
        have hp := pow_mul_inv_pow_le (N := N) (a := τ₀ + n) (d := n + 1) (K := K₀) (s := s)
          hN (by omega) hs
        calc cNorm 0 (newtonRhsA1 h f I₀ ω ε N w - fourierTruncVec N (newtonRhsA1 h f I₀ ω ε N w))
            ≤ C_trV0 * ((N : ℝ) ^ (s - (n + 1)))⁻¹ * cNorm s (newtonRhsA1 h f I₀ ω ε N w) := by
              simpa only [C_trV0, n, zero_add] using h1
          _ ≤ C_trV0 * ((N : ℝ) ^ (s - (n + 1)))⁻¹ *
                (C_a1s * (N : ℝ) ^ (τ₀ + n) * (1 + cNorm (s + 2) w)) :=
              mul_le_mul_of_nonneg_left ha1_s (by positivity)
          _ = C_trV0 * C_a1s * ((N : ℝ) ^ (τ₀ + n) * ((N : ℝ) ^ (s - (n + 1)))⁻¹) *
                (1 + cNorm (s + 2) w) := by ring
          _ ≤ C_trV0 * C_a1s * ((N : ℝ) ^ (s - K₀))⁻¹ * (1 + cNorm (s + 2) w) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) h1p2
      have hb2_tail : cNorm 0 (rhsB2 h f I₀ ω ε w - fourierTruncVec N (rhsB2 h f I₀ ω ε w)) ≤
          C_trV0 * Ct s * ((N : ℝ) ^ (s - K₀))⁻¹ * (1 + cNorm (s + 2) w) := by
        have h1 := cNorm_sub_fourierTruncVec_le 0 s N hN (by omega) hb2_sb.1 hb2_per
        have hp := pow_mul_inv_pow_le (N := N) (a := 0) (d := n + 1) (K := K₀) (s := s)
          hN (by omega) hs
        rw [pow_zero, one_mul] at hp
        calc cNorm 0 (rhsB2 h f I₀ ω ε w - fourierTruncVec N (rhsB2 h f I₀ ω ε w))
            ≤ C_trV0 * ((N : ℝ) ^ (s - (n + 1)))⁻¹ * cNorm s (rhsB2 h f I₀ ω ε w) := by
              simpa only [C_trV0, n, zero_add] using h1
          _ ≤ C_trV0 * ((N : ℝ) ^ (s - (n + 1)))⁻¹ * (Ct s * (1 + cNorm (s + 2) w)) :=
              mul_le_mul_of_nonneg_left (hb2s.trans (mul_le_mul_of_nonneg_left hwm (hCt0 s)))
                (by positivity)
          _ = C_trV0 * Ct s * ((N : ℝ) ^ (s - (n + 1)))⁻¹ * (1 + cNorm (s + 2) w) := by ring
          _ ≤ C_trV0 * Ct s * ((N : ℝ) ^ (s - K₀))⁻¹ * (1 + cNorm (s + 2) w) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hp (by have := hCt0 s; positivity)) h1p2
      have hδ_tail : cNorm 1 (newtonDelta h f I₀ ω ε N w - newtonStep h f I₀ ω ε N w) ≤
          C_trP1 * C_δs * ((N : ℝ) ^ (s - K₀))⁻¹ * (1 + cNorm (s + 2) w) := by
        have h1 := cNorm_sub_fourierTruncProd_le 1 s N hN (by omega) hδ_sb.1 hδ_per
        have hp := pow_mul_inv_pow_le (N := N) (a := 2 * τ₀ + 2 * n) (d := n + 2) (K := K₀)
          (s := s) hN (by omega) hs
        have he : (1 + n + 1 : ℕ) = n + 2 := by omega
        calc cNorm 1 (newtonDelta h f I₀ ω ε N w - newtonStep h f I₀ ω ε N w)
            ≤ C_trP1 * ((N : ℝ) ^ (s - (n + 2)))⁻¹ * cNorm s (newtonDelta h f I₀ ω ε N w) := by
              simpa only [newtonStep_def, C_trP1, n, he] using h1
          _ ≤ C_trP1 * ((N : ℝ) ^ (s - (n + 2)))⁻¹ *
                (C_δs * (N : ℝ) ^ (2 * τ₀ + 2 * n) * (1 + cNorm (s + 2) w)) :=
              mul_le_mul_of_nonneg_left hδ_s (by positivity)
          _ = C_trP1 * C_δs * ((N : ℝ) ^ (2 * τ₀ + 2 * n) * ((N : ℝ) ^ (s - (n + 2)))⁻¹) *
                (1 + cNorm (s + 2) w) := by ring
          _ ≤ C_trP1 * C_δs * ((N : ℝ) ^ (s - K₀))⁻¹ * (1 + cNorm (s + 2) w) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) h1p2
      have hmul_prod : ∀ {A B A₁ A₂ B₁ : ℝ} {p₁ d₁ p₂ : ℕ},
          0 ≤ A → 0 ≤ B → 0 ≤ A₁ → 0 ≤ A₂ → 0 ≤ B₁ →
          p₁ + p₂ ≤ K₀ → p₂ + d₁ ≤ K₀ →
          A ≤ A₁ * (N : ℝ) ^ p₁ * cNorm 0 (resError h f I₀ ω ε w) +
              A₂ * ((N : ℝ) ^ (s - d₁))⁻¹ * (1 + cNorm (s + 1) w) →
          B ≤ B₁ * (N : ℝ) ^ p₂ * cNorm 0 (resError h f I₀ ω ε w) →
          A * B ≤ (A₁ * B₁) * (N : ℝ) ^ K₀ * (cNorm 0 (resError h f I₀ ω ε w)) ^ 2 +
              (A₂ * B₁ * C_E0) * ((N : ℝ) ^ (s - K₀))⁻¹ * (1 + cNorm (s + 2) w) := by
        intro A B A₁ A₂ B₁ p₁ d₁ p₂ hA0 hB0 hA1 hA2 hB1 hp12 hpd hA hB
        have h1p1_nn : 0 ≤ 1 + cNorm (s + 1) w := by linarith only [cNorm_nonneg (s + 1) w]
        have h1 : A * B ≤ (A₁ * (N : ℝ) ^ p₁ * cNorm 0 (resError h f I₀ ω ε w) +
            A₂ * ((N : ℝ) ^ (s - d₁))⁻¹ * (1 + cNorm (s + 1) w)) *
            (B₁ * (N : ℝ) ^ p₂ * cNorm 0 (resError h f I₀ ω ε w)) :=
          mul_le_mul hA hB hB0 (add_nonneg (mul_nonneg (mul_nonneg hA1 (by positivity)) hE0_nn)
            (mul_nonneg (mul_nonneg hA2 (by positivity)) h1p1_nn))
        have hq_pow : (N : ℝ) ^ p₁ * (N : ℝ) ^ p₂ ≤ (N : ℝ) ^ K₀ := by
          rw [← pow_add]; exact pow_le_pow_right₀ hNge1 hp12
        have hq : A₁ * (N : ℝ) ^ p₁ * cNorm 0 (resError h f I₀ ω ε w) *
            (B₁ * (N : ℝ) ^ p₂ * cNorm 0 (resError h f I₀ ω ε w)) ≤
            (A₁ * B₁) * (N : ℝ) ^ K₀ * (cNorm 0 (resError h f I₀ ω ε w)) ^ 2 := by
          calc A₁ * (N : ℝ) ^ p₁ * cNorm 0 (resError h f I₀ ω ε w) *
                (B₁ * (N : ℝ) ^ p₂ * cNorm 0 (resError h f I₀ ω ε w))
              = (A₁ * B₁) * ((N : ℝ) ^ p₁ * (N : ℝ) ^ p₂) *
                (cNorm 0 (resError h f I₀ ω ε w)) ^ 2 := by ring
            _ ≤ (A₁ * B₁) * (N : ℝ) ^ K₀ * (cNorm 0 (resError h f I₀ ω ε w)) ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_pow (by positivity))
                  (sq_nonneg _)
        have ht_pow := pow_mul_inv_pow_le (N := N) (a := p₂) (d := d₁) (K := K₀) (s := s)
          hN hpd hs
        have ht : A₂ * ((N : ℝ) ^ (s - d₁))⁻¹ * (1 + cNorm (s + 1) w) *
            (B₁ * (N : ℝ) ^ p₂ * cNorm 0 (resError h f I₀ ω ε w)) ≤
            (A₂ * B₁ * C_E0) * ((N : ℝ) ^ (s - K₀))⁻¹ * (1 + cNorm (s + 2) w) := by
          calc A₂ * ((N : ℝ) ^ (s - d₁))⁻¹ * (1 + cNorm (s + 1) w) *
                (B₁ * (N : ℝ) ^ p₂ * cNorm 0 (resError h f I₀ ω ε w))
              = (A₂ * B₁) * ((N : ℝ) ^ p₂ * ((N : ℝ) ^ (s - d₁))⁻¹) *
                (cNorm 0 (resError h f I₀ ω ε w) * (1 + cNorm (s + 1) w)) := by ring
            _ ≤ (A₂ * B₁) * ((N : ℝ) ^ (s - K₀))⁻¹ * (C_E0 * (1 + cNorm (s + 2) w)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left ht_pow (by positivity))
                  (mul_le_mul hE0_bd hwm (by linarith only [cNorm_nonneg (s + 1) w]) hCE0)
                  (by linarith only [mul_nonneg hE0_nn (show 0 ≤ 1 + cNorm (s + 1) w by
                    linarith only [cNorm_nonneg (s + 1) w])])
                  (by positivity)
            _ = (A₂ * B₁ * C_E0) * ((N : ℝ) ^ (s - K₀))⁻¹ * (1 + cNorm (s + 2) w) := by ring
        linarith only [h1, hq, ht]
      have hOm_dξ2 := hmul_prod (cNorm_nonneg _ _) (cNorm_nonneg _ _) hCOm_low hCOmt hCdξ2
        (by omega) (by omega) hOm0 hdξ2_0
      have hdE_ξ1 := hmul_prod (cNorm_nonneg _ _) (cNorm_nonneg _ _) hCdE_low hCdEt hCξ1
        (by omega) (by omega) hdE hξ1_0
      have hOm_dξ1 := hmul_prod (cNorm_nonneg _ _) (cNorm_nonneg _ _) hCOm_low hCOmt hCdξ1
        (by omega) (by omega) hOm0 hdξ1_0
      have hdE_ξ2 := hmul_prod (cNorm_nonneg _ _) (cNorm_nonneg _ _) hCdE_low hCdEt hCξ2
        (by omega) (by omega) hdE hξ2_0
      have htaylor_bd : C₂ * (cNorm 0 (newtonStep h f I₀ ω ε N w)) ^ 2 ≤
          C₂ * (C_step 0) ^ 2 * (N : ℝ) ^ K₀ * (cNorm 0 (resError h f I₀ ω ε w)) ^ 2 := by
        have hst0 := hstep_k 0
        rw [zero_add] at hst0
        have hsq : (cNorm 0 (newtonStep h f I₀ ω ε N w)) ^ 2 ≤
            (C_step 0) ^ 2 * ((N : ℝ) ^ (2 * τ₀ + 3 * n)) ^ 2 *
              (cNorm 0 (resError h f I₀ ω ε w)) ^ 2 := by
          calc (cNorm 0 (newtonStep h f I₀ ω ε N w)) ^ 2
              ≤ (C_step 0 * (N : ℝ) ^ (2 * τ₀ + 3 * n) * cNorm 0 (resError h f I₀ ω ε w)) ^ 2 :=
                pow_le_pow_left₀ (cNorm_nonneg _ _) hst0 2
            _ = _ := by ring
        have hpow : ((N : ℝ) ^ (2 * τ₀ + 3 * n)) ^ 2 ≤ (N : ℝ) ^ K₀ := by
          rw [← pow_mul]; exact pow_le_pow_right₀ hNge1 (by omega)
        calc C₂ * (cNorm 0 (newtonStep h f I₀ ω ε N w)) ^ 2
            ≤ C₂ * ((C_step 0) ^ 2 * ((N : ℝ) ^ (2 * τ₀ + 3 * n)) ^ 2 *
              (cNorm 0 (resError h f I₀ ω ε w)) ^ 2) := mul_le_mul_of_nonneg_left hsq hC₂0
          _ = C₂ * (C_step 0) ^ 2 * ((N : ℝ) ^ (2 * τ₀ + 3 * n)) ^ 2 *
              (cNorm 0 (resError h f I₀ ω ε w)) ^ 2 := by ring
          _ ≤ C₂ * (C_step 0) ^ 2 * (N : ℝ) ^ K₀ * (cNorm 0 (resError h f I₀ ω ε w)) ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow (mul_nonneg hC₂0 (sq_nonneg _))) (sq_nonneg _)
      refine cNorm_zero_le fun φ ↦ ?_
      rw [resError_add_eq h f I₀ ω ε hw_sm (contDiff_newtonStep h f I₀ ω ε N w) hδ_sb.1 φ]
      have hlin : ‖resError h f I₀ ω ε w φ + lineDerivR (newtonDelta h f I₀ ω ε N w) ω φ -
            fderiv ℝ (perturbedField h f ε) (torusMap I₀ w φ) (newtonDelta h f I₀ ω ε N w φ)‖ ≤
          2 * (cNorm 0 (newtonRhsA1 h f I₀ ω ε N w -
                fourierTruncVec N (newtonRhsA1 h f I₀ ω ε N w)) +
            4 * (cNorm 0 (frameOm w) * cNorm 0 (fourierTruncVec N (rhsB2 h f I₀ ω ε w))) +
            8 * (cNorm 1 (resError h f I₀ ω ε w) * cNorm 0 (newtonXi1 h f I₀ ω ε N w)) +
            cNorm 0 (rhsB2 h f I₀ ω ε w - fourierTruncVec N (rhsB2 h f I₀ ω ε w)) +
            (cNorm 0 (frameOm w) * cNorm 0 (fourierTruncVec N (newtonRhsA1 h f I₀ ω ε N w))) +
            8 * (cNorm 1 (resError h f I₀ ω ε w) * cNorm 0 (newtonXi2 h f I₀ ω ε N w)) +
            4 * (cNorm 1 (resError h f I₀ ω ε w) * cNorm 0 (newtonXi1 h f I₀ ω ε N w))) := by
        have hpt := norm_linearized_newtonDelta_le (N := N) hD hh hf_per hf_sm hdioph hw_sm hw_per
          hw1 hwD hW_sb.1 hb1_sb.1 hb1_per hb2_sb.1 hb2_per hS_sb.1 hS_per hinv φ
        have hp1 := norm_apply_le_cNorm_zero
          (ha1_sb.sub (isSmoothBounded_fourierTruncVec N (newtonRhsA1 h f I₀ ω ε N w))) φ
        have hp2 := mul_le_mul (norm_apply_le_cNorm_zero hOm_sb φ)
          (norm_apply_le_cNorm_zero (isSmoothBounded_fourierTruncVec N (rhsB2 h f I₀ ω ε w)) φ)
          (norm_nonneg _) (cNorm_nonneg _ _)
        have hp3 := mul_le_mul (norm_fderiv_le_cNorm_one hE_sb φ)
          (norm_apply_le_cNorm_zero (isSmoothBounded_newtonXi1 h f I₀ ω ε N w) φ)
          (norm_nonneg _) (cNorm_nonneg _ _)
        have hp4 := norm_apply_le_cNorm_zero
          (hb2_sb.sub (isSmoothBounded_fourierTruncVec N (rhsB2 h f I₀ ω ε w))) φ
        have hp5 := mul_le_mul (norm_apply_le_cNorm_zero hOm_sb φ)
          (norm_apply_le_cNorm_zero
            (isSmoothBounded_fourierTruncVec N (newtonRhsA1 h f I₀ ω ε N w)) φ)
          (norm_nonneg _) (cNorm_nonneg _ _)
        have hp6 := mul_le_mul (norm_fderiv_le_cNorm_one hE_sb φ)
          (norm_apply_le_cNorm_zero (isSmoothBounded_newtonXi2 h f I₀ ω ε N w) φ)
          (norm_nonneg _) (cNorm_nonneg _ _)
        linarith only [hpt, hp1, hp2, hp3, hp4, hp5, hp6]
      have htrunc : ‖lineDerivR (newtonStep h f I₀ ω ε N w - newtonDelta h f I₀ ω ε N w) ω φ -
            fderiv ℝ (perturbedField h f ε) (torusMap I₀ w φ)
              ((newtonStep h f I₀ ω ε N w - newtonDelta h f I₀ ω ε N w) φ)‖ ≤
          (‖ω‖ + C₁) * cNorm 1 (newtonDelta h f I₀ ω ε N w - newtonStep h f I₀ ω ε N w) := by
        have hsub_sb := hδ_sb.sub (isSmoothBounded_newtonStep h f I₀ ω ε N w)
        have hneg_eq : newtonStep h f I₀ ω ε N w - newtonDelta h f I₀ ω ε N w =
            -(newtonDelta h f I₀ ω ε N w - newtonStep h f I₀ ω ε N w) := (neg_sub _ _).symm
        have hfd_n : ‖lineDerivR (newtonStep h f I₀ ω ε N w - newtonDelta h f I₀ ω ε N w) ω φ‖ ≤
            ‖ω‖ * cNorm 1 (newtonDelta h f I₀ ω ε N w - newtonStep h f I₀ ω ε N w) := by
          rw [lineDerivR_def, hneg_eq, fderiv_neg, neg_apply, norm_neg]
          exact ((fderiv ℝ _ φ).le_opNorm ω).trans <|
            (mul_le_mul_of_nonneg_right
              (norm_fderiv_le_cNorm_one hsub_sb φ) (norm_nonneg ω)).trans_eq (mul_comm _ _)
        have hDX_n : ‖fderiv ℝ (perturbedField h f ε) (torusMap I₀ w φ)
            ((newtonStep h f I₀ ω ε N w - newtonDelta h f I₀ ω ε N w) φ)‖ ≤
            C₁ * cNorm 1 (newtonDelta h f I₀ ω ε N w - newtonStep h f I₀ ω ε N w) := by
          have hmem : torusMap I₀ w φ ∈ Set.univ ×ˢ Metric.closedBall I₀ r₀ := ⟨mem_univ _, by
            have h2 := hw_ball2 φ
            simpa [Metric.mem_closedBall, dist_eq_norm, torusMap_apply] using
              show ‖(w φ).2‖ ≤ r₀ by linarith only [h2, norm_nonneg (w φ).2]⟩
          have hC1' : ‖fderiv ℝ (perturbedField h f ε) (torusMap I₀ w φ)‖ ≤ C₁ := by
            rw [← norm_iteratedFDeriv_one]; exact hC₁ ε hε1 _ hmem
          have hval : ‖(newtonStep h f I₀ ω ε N w - newtonDelta h f I₀ ω ε N w) φ‖ ≤
              cNorm 1 (newtonDelta h f I₀ ω ε N w - newtonStep h f I₀ ω ε N w) := by
            rw [hneg_eq, Pi.neg_apply, norm_neg]
            exact norm_apply_le_cNorm (k := 1) hsub_sb φ
          exact ((fderiv ℝ (perturbedField h f ε) (torusMap I₀ w φ)).le_opNorm _).trans
            (mul_le_mul hC1' hval (norm_nonneg _) hC₁0)
        exact (norm_sub_le _ _).trans ((add_le_add hfd_n hDX_n).trans_eq (by ring))
      have htay : ‖perturbedField h f ε (torusMap I₀ w φ + newtonStep h f I₀ ω ε N w φ) -
            perturbedField h f ε (torusMap I₀ w φ) -
            fderiv ℝ (perturbedField h f ε) (torusMap I₀ w φ)
              (newtonStep h f I₀ ω ε N w φ)‖ ≤
          C₂ * (cNorm 0 (newtonStep h f I₀ ω ε N w)) ^ 2 := by
        have hmem2 : torusMap I₀ w φ ∈ Set.univ ×ˢ Metric.closedBall I₀ (r₀ / 2) := ⟨mem_univ _, by
          simpa [Metric.mem_closedBall, dist_eq_norm, torusMap_apply] using hw_ball2 φ⟩
        have hΔφ : ‖newtonStep h f I₀ ω ε N w φ‖ ≤ r₀ / 2 :=
          (norm_apply_le_cNorm_zero (isSmoothBounded_newtonStep h f I₀ ω ε N w) φ).trans hΔ0
        exact (hC₂ ε hε1 _ hmem2 _ hΔφ).trans <| mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _)
            (norm_apply_le_cNorm_zero (isSmoothBounded_newtonStep h f I₀ ω ε N w) φ) 2) hC₂0
      have htri := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add hlin (htrunc.trans (mul_le_mul_of_nonneg_left hδ_tail (by positivity)))))
        (htay.trans htaylor_bd))
      have hfinal : 2 * (C_trV0 * C_a1s * ((N : ℝ) ^ (s - K₀))⁻¹ * (1 + cNorm (s + 2) w) +
          4 * ((C_Om_low * C_dξ2) * (N : ℝ) ^ K₀ * (cNorm 0 (resError h f I₀ ω ε w)) ^ 2 +
            (C_Om_tail * C_dξ2 * C_E0) * ((N : ℝ) ^ (s - K₀))⁻¹ * (1 + cNorm (s + 2) w)) +
          8 * ((C_dE_low * C_ξ1) * (N : ℝ) ^ K₀ * (cNorm 0 (resError h f I₀ ω ε w)) ^ 2 +
            (C_dE_tail * C_ξ1 * C_E0) * ((N : ℝ) ^ (s - K₀))⁻¹ * (1 + cNorm (s + 2) w)) +
          C_trV0 * Ct s * ((N : ℝ) ^ (s - K₀))⁻¹ * (1 + cNorm (s + 2) w) +
          ((C_Om_low * C_dξ1) * (N : ℝ) ^ K₀ * (cNorm 0 (resError h f I₀ ω ε w)) ^ 2 +
            (C_Om_tail * C_dξ1 * C_E0) * ((N : ℝ) ^ (s - K₀))⁻¹ * (1 + cNorm (s + 2) w)) +
          8 * ((C_dE_low * C_ξ2) * (N : ℝ) ^ K₀ * (cNorm 0 (resError h f I₀ ω ε w)) ^ 2 +
            (C_dE_tail * C_ξ2 * C_E0) * ((N : ℝ) ^ (s - K₀))⁻¹ * (1 + cNorm (s + 2) w)) +
          4 * ((C_dE_low * C_ξ1) * (N : ℝ) ^ K₀ * (cNorm 0 (resError h f I₀ ω ε w)) ^ 2 +
            (C_dE_tail * C_ξ1 * C_E0) * ((N : ℝ) ^ (s - K₀))⁻¹ * (1 + cNorm (s + 2) w))) +
          (‖ω‖ + C₁) * (C_trP1 * C_δs * ((N : ℝ) ^ (s - K₀))⁻¹ * (1 + cNorm (s + 2) w)) +
          C₂ * (C_step 0) ^ 2 * (N : ℝ) ^ K₀ * (cNorm 0 (resError h f I₀ ω ε w)) ^ 2 =
          C_quad * (N : ℝ) ^ K₀ * (cNorm 0 (resError h f I₀ ω ε w)) ^ 2 +
          C_es * ((N : ℝ) ^ (s - K₀))⁻¹ * (1 + cNorm (s + 2) w) := by
        simp only [C_quad, C_es]; ring
      linarith only [htri, ha1_tail, hb2_tail, hOm_dξ2, hdE_ξ1, hOm_dξ1, hdE_ξ2, hfinal]
    · exact ⟨0, le_rfl, fun hle ↦ (hs hle).elim⟩
  choose C_err hCerr0 hCerr using herr_each
  refine ⟨η₂, ε₁, C_init, C_quad, C_step, C_err, hη₂_pos, hη₂_le, hε₁_pos, hε₁_le,
    hCinit0, hCquad0, hCstep0, hCerr0, hCinit, fun ε hε N hN w hw_sm hw_per hw2 ↦ ?_⟩
  have hε1 : |ε| ≤ 1 := hε.trans hε₁_le
  have hw_min : cNorm 2 w ≤ min (1 / 64) (r₀ / 2) := hw2.trans hη₂_le
  have hw_64 : cNorm 2 w ≤ 1 / 64 := hw_min.trans (min_le_left _ _)
  have hw_r : cNorm 2 w ≤ r₀ / 2 := hw_min.trans (min_le_right _ _)
  have hw1 : cNorm 1 w ≤ 1 / 64 := (cNorm_mono (by norm_num) w).trans hw_64
  have hsb := hw_per.isSmoothBounded hw_sm
  have hwD : ∀ φ, I₀ + (w φ).2 ∈ D := fun φ ↦ hr₀_sub <| by
    have h2 : ‖(w φ).2‖ ≤ r₀ / 2 :=
      (norm_snd_le (w φ)).trans ((norm_apply_le_cNorm (k := 2) hsb φ).trans hw_r)
    simpa [Metric.mem_closedBall, dist_eq_norm] using
      show ‖(w φ).2‖ ≤ r₀ by linarith only [h2, norm_nonneg (w φ).2]
  obtain ⟨hW_per, _, _, hb1_per, hb2_per, hS_per⟩ :=
    frame_maps_periodic hD hf_per I₀ ω ε hw_per hwD
  obtain ⟨hW_sb, _, hE_sb, hS_sb, hb1_sb, hb2_sb, _, _, _, _, hS0_s, _, _⟩ :=
    hCt 0 ε hε1 w hw_sm hw_per hw_min
  obtain ⟨_, hinv_bd⟩ := hmean_inv ε hε w hw_sm hw_per hw2
  have hS0_bd : cNorm 0 (torsionS h f I₀ ω ε w) ≤ C_S0 := by
    rw [zero_add] at hS0_s
    exact hS0_s.trans <| (mul_le_mul_of_nonneg_left
      (show 1 + cNorm 2 w ≤ 2 by linarith only [hw_64]) (hCt0 0)).trans_eq
      (by simp only [C_S0]; ring)
  obtain ⟨_, _, _, _, _, _, hstep_k⟩ :=
    hlow h f I₀ ε N hN w hw_sm hw_per hw1 hW_sb hW_per hE_sb hb1_sb hb1_per hb2_sb hb2_per
      hS_sb hS_per hS0_bd hinv_bd
  exact ⟨contDiff_newtonStep h f I₀ ω ε N w, isTwoPiPeriodic_newtonStep h f I₀ ω ε N w,
    hstep_k, fun hΔ0 s hs ↦ hCerr s hs ε hε N hN w hw_sm hw_per hw2 hΔ0⟩

end KamNewtonStep

end Dynamics
