module

public import PaperLib.LinearAlgebra.OperatorScaling.SpectralNorm

/-!
# Scaling Matrix Recurrences, Evolution Identities, and Truncation Stability

Quantitative stability and algebraic evolution of the unnormalized scaling recurrence
$S_0 = T_A^*(I)$, $S_j = T_A(S_{j-1}^{-1})$ ($j$ odd), $S_j = T_A^*(S_{j-1}^{-1})$ ($j$ even),
and its perturbed counterpart $U_j$:
- Positivity and exponential spectral/entrywise bounds `(α ^ (j + 1))⁻¹ ≤ l(S_j)`,
  `u(S_j) ≤ α ^ (j + 1)`, and `‖S_j k l‖ ≤ α ^ (j + 1)`.
- Perturbed scaling stability (`perturbedScalingSeq_bounds`) and geometric spectral difference
  bounds `‖S_j - U_j‖ ≤ (2 * α) ^ ((2 * t + 1) * (t + 1)) * δ`.
- Exact evolution identities expressing `dsDist (iterNormalizeKraus j A)` and
  `operatorCapacity (iterNormalizeKraus r A)` in terms of `scalingMatrixExt`, approximate fixed
  point extraction `isApproxFixedPt_of_dsDist_iterNormalizeKraus_le`, and quantitative truncation
  stability of double-stochasticity distance (`abs_dsDist_sub_perturbedDsDist_le`).

## Main declarations

- `scalingMatrixSeq`, `scalingMatrixExt`, `posDef_scalingMatrixSeq`, `posDef_scalingMatrixExt`,
  `HasKrausSpectralEnvelope.scalingMatrixSeq_bounds`, `perturbedScalingSeq`,
  `perturbedScalingExt`, `perturbedDsDist`.
-/

@[expose] public section

open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

/-- Unnormalized matrix scaling recurrence: `S_0 = T_A^*(I)`, `S_{j+1} = T_A(S_j⁻¹)` for even `j`
(odd `j + 1`), and `S_{j+1} = T_A^*(S_j⁻¹)` for odd `j` (even `j + 1`). -/
noncomputable def scalingMatrixSeq (A : ι → Matrix n n ℂ) : ℕ → Matrix n n ℂ
  | 0 => krausApply (dualKraus A) 1
  | j + 1 =>
      if j % 2 = 0 then krausApply A (scalingMatrixSeq A j)⁻¹
      else krausApply (dualKraus A) (scalingMatrixSeq A j)⁻¹

theorem scalingMatrixSeq_def (A : ι → Matrix n n ℂ) (j : ℕ) :
    scalingMatrixSeq A j =
      match j with
      | 0 => krausApply (dualKraus A) 1
      | k + 1 =>
          if k % 2 = 0 then krausApply A (scalingMatrixSeq A k)⁻¹
          else krausApply (dualKraus A) (scalingMatrixSeq A k)⁻¹ := by
  cases j <;> rfl

/-- Extended indexing `ext 0 = I`, `ext 1 = I`, `ext (j + 2) = S_j` implementing the convention
$S_{-2} = S_{-1} = I$. -/
noncomputable def scalingMatrixExt (A : ι → Matrix n n ℂ) : ℕ → Matrix n n ℂ
  | 0 => 1
  | 1 => 1
  | j + 2 => scalingMatrixSeq A j

theorem scalingMatrixExt_def (A : ι → Matrix n n ℂ) (k : ℕ) :
    scalingMatrixExt A k =
      match k with
      | 0 => 1
      | 1 => 1
      | j + 2 => scalingMatrixSeq A j := by
  cases k with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- Every matrix `S_j` in `scalingMatrixSeq A` is positive definite whenever `T_A(I)` and
`T_A^*(I)` are positive definite. -/
theorem posDef_scalingMatrixSeq {A : ι → Matrix n n ℂ}
    (h1 : (krausApply A 1).PosDef) (h2 : (krausApply (dualKraus A) 1).PosDef) (j : ℕ) :
    (scalingMatrixSeq A j).PosDef := by
  induction j with
  | zero => exact h2
  | succ j ih =>
    simp only [scalingMatrixSeq]
    split_ifs
    · exact h1.krausApply_of_posDef_one (posDef_inv_iff.mpr ih)
    · exact h2.krausApply_of_posDef_one (posDef_inv_iff.mpr ih)

theorem posDef_scalingMatrixExt {A : ι → Matrix n n ℂ}
    (h1 : (krausApply A 1).PosDef) (h2 : (krausApply (dualKraus A) 1).PosDef) (k : ℕ) :
    (scalingMatrixExt A k).PosDef := by
  match k with
  | 0 => exact PosDef.one
  | 1 => exact PosDef.one
  | j + 2 => exact posDef_scalingMatrixSeq h1 h2 j

/-- Eigenvalue and entrywise exponential bounds `(α ^ (j + 1))⁻¹ ≤ l(S_j)`, `u(S_j) ≤ α ^ (j + 1)`,
and `‖S_j k l‖ ≤ α ^ (j + 1)` under `HasKrausSpectralEnvelope A α`. -/
theorem HasKrausSpectralEnvelope.scalingMatrixSeq_bounds [Nonempty n]
    {A : ι → Matrix n n ℂ} {α : ℝ} (henv : HasKrausSpectralEnvelope A α) (j : ℕ) :
    ∃ hS : (scalingMatrixSeq A j).PosDef,
      (α ^ (j + 1))⁻¹ ≤ hS.isHermitian.minEigenvalue ∧
        hS.isHermitian.maxEigenvalue ≤ α ^ (j + 1) ∧
        ∀ k l, ‖scalingMatrixSeq A j k l‖ ≤ α ^ (j + 1) := by
  have hα_pos : 0 < α := by linarith [(hasKrausSpectralEnvelope_def A α).mp henv |>.1]
  induction j with
  | zero =>
    rcases (hasKrausSpectralEnvelope_def A α).mp henv with ⟨_, _, _, hlo_d, hhi_d⟩
    have hS0 : (scalingMatrixSeq A 0).PosDef :=
      (isHermitian_one.krausApply (dualKraus A)).posDef_of_minEigenvalue_pos
        ((inv_pos.mpr hα_pos).trans_le
          ((posSemidef_sub_smul_one_iff_le_minEigenvalue _).mp hlo_d))
    refine ⟨hS0, ?_, ?_, fun k l ↦ ?_⟩
    · simpa [pow_one] using (posSemidef_sub_smul_one_iff_le_minEigenvalue hS0.isHermitian).mp hlo_d
    · simpa [pow_one] using (posSemidef_smul_one_sub_iff_maxEigenvalue_le hS0.isHermitian).mp hhi_d
    · calc ‖scalingMatrixSeq A 0 k l‖
          ≤ ‖scalingMatrixSeq A 0‖ := norm_apply_le_l2_opNorm_spectral_norm _ k l
        _ = hS0.isHermitian.maxEigenvalue := hS0.posSemidef.l2_opNorm_eq_maxEigenvalue
        _ ≤ α ^ 1 := by
            simpa [pow_one] using
              (posSemidef_smul_one_sub_iff_maxEigenvalue_le hS0.isHermitian).mp hhi_d
  | succ j ih =>
    obtain ⟨hSj, hmin_j, hmax_j, _⟩ := ih
    have hinv_pd : (scalingMatrixSeq A j)⁻¹.PosDef := posDef_inv_iff.mpr hSj
    have hinv_min : (α ^ (j + 1))⁻¹ ≤ hinv_pd.isHermitian.minEigenvalue := by
      rw [hSj.minEigenvalue_inv]
      exact inv_anti₀ hSj.hermitianMaxEigenvalue_pos hmax_j
    have hinv_max : hinv_pd.isHermitian.maxEigenvalue ≤ α ^ (j + 1) := by
      rw [hSj.maxEigenvalue_inv]
      exact (inv_le_comm₀ (pow_pos hα_pos _) hSj.minEigenvalue_pos).mp hmin_j
    have hstep : ∀ B : ι → Matrix n n ℂ, HasKrausSpectralEnvelope B α →
        ∃ hN : (krausApply B (scalingMatrixSeq A j)⁻¹).PosDef,
          (α ^ (j + 2))⁻¹ ≤ hN.isHermitian.minEigenvalue ∧
            hN.isHermitian.maxEigenvalue ≤ α ^ (j + 2) ∧
            ∀ k l, ‖krausApply B (scalingMatrixSeq A j)⁻¹ k l‖ ≤ α ^ (j + 2) := by
      intro B hB
      obtain ⟨hN, hlo_N, hhi_N⟩ := hB.krausApply_eigenvalue_bounds hinv_pd
      have hlo' : (α ^ (j + 2))⁻¹ ≤ hN.isHermitian.minEigenvalue := by
        calc (α ^ (j + 2))⁻¹ = α⁻¹ * (α ^ (j + 1))⁻¹ := by rw [pow_succ', mul_inv]
          _ ≤ α⁻¹ * hinv_pd.isHermitian.minEigenvalue :=
              mul_le_mul_of_nonneg_left hinv_min (by positivity)
          _ ≤ hN.isHermitian.minEigenvalue := hlo_N
      have hhi' : hN.isHermitian.maxEigenvalue ≤ α ^ (j + 2) := by
        calc hN.isHermitian.maxEigenvalue ≤ α * hinv_pd.isHermitian.maxEigenvalue := hhi_N
          _ ≤ α * α ^ (j + 1) := mul_le_mul_of_nonneg_left hinv_max hα_pos.le
          _ = α ^ (j + 2) := (pow_succ' α (j + 1)).symm
      refine ⟨hN, hlo', hhi', fun k l ↦ ?_⟩
      calc ‖krausApply B (scalingMatrixSeq A j)⁻¹ k l‖
          ≤ ‖krausApply B (scalingMatrixSeq A j)⁻¹‖ := norm_apply_le_l2_opNorm_spectral_norm _ k l
        _ = hN.isHermitian.maxEigenvalue := hN.posSemidef.l2_opNorm_eq_maxEigenvalue
        _ ≤ α ^ (j + 2) := hhi'
    simp only [scalingMatrixSeq]
    split_ifs
    · exact hstep A henv
    · exact hstep (dualKraus A) henv.dual

/-- Perturbed scaling recurrence $U_0 = S_0$, $U_{j+1} = T_A(U_j^{-1}) + \Delta(j + 1)$ (even `j`)
or $T_A^*(U_j^{-1}) + \Delta(j + 1)$ (odd `j`). -/
noncomputable def perturbedScalingSeq (A : ι → Matrix n n ℂ) (Δ : ℕ → Matrix n n ℂ) :
    ℕ → Matrix n n ℂ
  | 0 => krausApply (dualKraus A) 1
  | j + 1 =>
      if j % 2 = 0 then krausApply A (perturbedScalingSeq A Δ j)⁻¹ + Δ (j + 1)
      else krausApply (dualKraus A) (perturbedScalingSeq A Δ j)⁻¹ + Δ (j + 1)

theorem perturbedScalingSeq_def (A : ι → Matrix n n ℂ) (Δ : ℕ → Matrix n n ℂ) (j : ℕ) :
    perturbedScalingSeq A Δ j =
      match j with
      | 0 => krausApply (dualKraus A) 1
      | k + 1 =>
          if k % 2 = 0 then krausApply A (perturbedScalingSeq A Δ k)⁻¹ + Δ (k + 1)
          else krausApply (dualKraus A) (perturbedScalingSeq A Δ k)⁻¹ + Δ (k + 1) := by
  cases j <;> rfl

/-- Extended perturbed scaling sequence `ext 0 = I`, `ext 1 = I`, `ext (j + 2) = U_j`. -/
noncomputable def perturbedScalingExt (A : ι → Matrix n n ℂ) (Δ : ℕ → Matrix n n ℂ) :
    ℕ → Matrix n n ℂ
  | 0 => 1
  | 1 => 1
  | j + 2 => perturbedScalingSeq A Δ j

theorem perturbedScalingExt_def (A : ι → Matrix n n ℂ) (Δ : ℕ → Matrix n n ℂ) (k : ℕ) :
    perturbedScalingExt A Δ k =
      match k with
      | 0 => 1
      | 1 => 1
      | j + 2 => perturbedScalingSeq A Δ j := by
  cases k with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- Perturbed double-stochasticity distance
`perturbedDsDist`. -/
noncomputable def perturbedDsDist (A : ι → Matrix n n ℂ) (Δ : ℕ → Matrix n n ℂ) (j : ℕ) : ℝ :=
  ((((perturbedScalingExt A Δ j)⁻¹ * perturbedScalingExt A Δ (j + 2) - 1) ^ 2).trace).re

theorem perturbedDsDist_def (A : ι → Matrix n n ℂ) (Δ : ℕ → Matrix n n ℂ) (j : ℕ) :
    perturbedDsDist A Δ j =
      ((((perturbedScalingExt A Δ j)⁻¹ * perturbedScalingExt A Δ (j + 2) - 1) ^ 2).trace).re :=
  rfl

/-- Perturbed eigenvalue stability: if Hermitian perturbations `Δ` satisfy
`‖Δ k‖ ≤ (2 ^ k * α ^ (k + 1))⁻¹` for `1 ≤ k ≤ j`, then `U_j` is positive definite with
`(2 ^ j * α ^ (j + 1))⁻¹ ≤ l(U_j)` and `u(U_j) ≤ 2 ^ j * α ^ (j + 1)`. -/
theorem HasKrausSpectralEnvelope.perturbedScalingSeq_bounds [Nonempty n]
    {A : ι → Matrix n n ℂ} {α : ℝ} (henv : HasKrausSpectralEnvelope A α)
    {Δ : ℕ → Matrix n n ℂ} (hΔ_herm : ∀ k, (Δ k).IsHermitian) (j : ℕ)
    (hΔ_norm : ∀ k, 1 ≤ k → k ≤ j → ‖Δ k‖ ≤ (2 ^ k * α ^ (k + 1))⁻¹) :
    ∃ hU : (perturbedScalingSeq A Δ j).PosDef,
      (2 ^ j * α ^ (j + 1))⁻¹ ≤ hU.isHermitian.minEigenvalue ∧
        hU.isHermitian.maxEigenvalue ≤ 2 ^ j * α ^ (j + 1) := by
  have hα_ge1 : 1 ≤ α := (hasKrausSpectralEnvelope_def A α).mp henv |>.1
  have hα_pos : 0 < α := by linarith
  induction j with
  | zero =>
    change ∃ hU : (scalingMatrixSeq A 0).PosDef,
      (2 ^ 0 * α ^ (0 + 1))⁻¹ ≤ hU.isHermitian.minEigenvalue ∧
        hU.isHermitian.maxEigenvalue ≤ 2 ^ 0 * α ^ (0 + 1)
    obtain ⟨hS0, hlo0, hhi0, _⟩ := henv.scalingMatrixSeq_bounds 0
    exact ⟨hS0, by simpa using hlo0, by simpa using hhi0⟩
  | succ j ih =>
    obtain ⟨hUj, hlo_j, hhi_j⟩ := ih fun k hk1 hkj ↦ hΔ_norm k hk1 (hkj.trans (Nat.le_succ j))
    have hinv_pd : (perturbedScalingSeq A Δ j)⁻¹.PosDef := posDef_inv_iff.mpr hUj
    have hinv_min : (2 ^ j * α ^ (j + 1))⁻¹ ≤ hinv_pd.isHermitian.minEigenvalue := by
      rw [hUj.minEigenvalue_inv]
      exact inv_anti₀ hUj.hermitianMaxEigenvalue_pos hhi_j
    have hinv_max : hinv_pd.isHermitian.maxEigenvalue ≤ 2 ^ j * α ^ (j + 1) := by
      rw [hUj.maxEigenvalue_inv]
      exact (inv_le_comm₀ (by positivity) hUj.minEigenvalue_pos).mp hlo_j
    have hΔ_le : ‖Δ (j + 1)‖ ≤ (2 ^ (j + 1) * α ^ (j + 2))⁻¹ :=
      hΔ_norm (j + 1) (Nat.succ_pos j) le_rfl
    have hstep : ∀ B : ι → Matrix n n ℂ, HasKrausSpectralEnvelope B α →
        ∃ hN : (krausApply B (perturbedScalingSeq A Δ j)⁻¹ + Δ (j + 1)).PosDef,
          (2 ^ (j + 1) * α ^ (j + 2))⁻¹ ≤ hN.isHermitian.minEigenvalue ∧
            hN.isHermitian.maxEigenvalue ≤ 2 ^ (j + 1) * α ^ (j + 2) := by
      intro B hB
      obtain ⟨hTB, hlo_B, hhi_B⟩ := hB.krausApply_eigenvalue_bounds hinv_pd
      have hH_sum : (krausApply B (perturbedScalingSeq A Δ j)⁻¹ + Δ (j + 1)).IsHermitian :=
        hTB.isHermitian.add (hΔ_herm (j + 1))
      have hmin_sum : (2 ^ (j + 1) * α ^ (j + 2))⁻¹ ≤ hH_sum.minEigenvalue := by
        have h1 : 2 * (2 ^ (j + 1) * α ^ (j + 2))⁻¹ ≤ hTB.isHermitian.minEigenvalue := by
          have hid : 2 * (2 ^ (j + 1) * α ^ (j + 2))⁻¹ = α⁻¹ * (2 ^ j * α ^ (j + 1))⁻¹ := by
            rw [pow_succ' (2 : ℝ) j, pow_succ' α (j + 1)]
            field_simp [hα_pos.ne']
          rw [hid]
          exact (mul_le_mul_of_nonneg_left hinv_min (by positivity)).trans hlo_B
        have h2 := minEigenvalue_add_ge_sub_norm hTB.isHermitian (hΔ_herm (j + 1))
        linarith
      have hN_pd : (krausApply B (perturbedScalingSeq A Δ j)⁻¹ + Δ (j + 1)).PosDef :=
        hH_sum.posDef_of_minEigenvalue_pos ((inv_pos.mpr (by positivity)).trans_le hmin_sum)
      have hmax_sum : hN_pd.isHermitian.maxEigenvalue ≤ 2 ^ (j + 1) * α ^ (j + 2) := by
        have h1 : hTB.isHermitian.maxEigenvalue ≤ 2 ^ j * α ^ (j + 2) := by
          calc hTB.isHermitian.maxEigenvalue ≤ α * hinv_pd.isHermitian.maxEigenvalue := hhi_B
            _ ≤ α * (2 ^ j * α ^ (j + 1)) := mul_le_mul_of_nonneg_left hinv_max hα_pos.le
            _ = 2 ^ j * α ^ (j + 2) := by rw [pow_succ' α (j + 1)]; ring
        have h2 := maxEigenvalue_add_le_add_norm hTB.isHermitian (hΔ_herm (j + 1))
        have hpow_ge1 : 1 ≤ 2 ^ j * α ^ (j + 2) :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ hα_ge1)
        have hinv_le1 : (2 ^ (j + 1) * α ^ (j + 2))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by rw [pow_succ' (2 : ℝ) j]; linarith)
        have h2j : 2 ^ j * α ^ (j + 2) + 1 ≤ 2 ^ (j + 1) * α ^ (j + 2) := by
          rw [pow_succ' (2 : ℝ) j]; linarith
        exact h2.trans (by linarith)
      exact ⟨hN_pd, hmin_sum, hmax_sum⟩
    simp only [perturbedScalingSeq]
    split_ifs
    · exact hstep A henv
    · exact hstep (dualKraus A) henv.dual

/-- Spectral difference bound `‖S_j - U_j‖ ≤ (2 * α) ^ ((2 * t + 1) * (t + 1)) * δ` for all
`0 ≤ j ≤ t` whenever `δ ≤ ((2 * α) ^ (t + 1))⁻¹` and `‖Δ k‖ ≤ δ` for `1 ≤ k ≤ t`. -/
theorem HasKrausSpectralEnvelope.norm_scalingMatrixSeq_sub_perturbed_le [Nonempty n]
    {A : ι → Matrix n n ℂ} {α : ℝ} (henv : HasKrausSpectralEnvelope A α)
    {Δ : ℕ → Matrix n n ℂ} (hΔ_herm : ∀ k, (Δ k).IsHermitian)
    {t : ℕ} {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ ((2 * α) ^ (t + 1))⁻¹)
    (hΔ_le : ∀ k, 1 ≤ k → k ≤ t → ‖Δ k‖ ≤ δ)
    {j : ℕ} (hjt : j ≤ t) :
    ‖scalingMatrixSeq A j - perturbedScalingSeq A Δ j‖ ≤
      (2 * α) ^ ((2 * t + 1) * (t + 1)) * δ := by
  have hα_ge1 : 1 ≤ α := (hasKrausSpectralEnvelope_def A α).mp henv |>.1
  have h2α_ge2 : 2 ≤ 2 * α := by linarith
  set R : ℝ := (2 * α) ^ (2 * t + 1)
  have hR_ge2 : 2 ≤ R := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 * α) ^ 1 := pow_le_pow_left₀ zero_le_two h2α_ge2 1
      _ ≤ (2 * α) ^ (2 * t + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hΔ_ind : ∀ k, 1 ≤ k → k ≤ t → ‖Δ k‖ ≤ (2 ^ k * α ^ (k + 1))⁻¹ := fun k hk1 hkt ↦ by
    refine (hΔ_le k hk1 hkt).trans (hδ_le.trans ?_)
    refine inv_anti₀ (by positivity) ?_
    calc 2 ^ k * α ^ (k + 1) ≤ 2 ^ (k + 1) * α ^ (k + 1) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ one_le_two (Nat.le_succ k)) (by positivity)
      _ = (2 * α) ^ (k + 1) := (mul_pow 2 α (k + 1)).symm
      _ ≤ (2 * α) ^ (t + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hrec : ∀ m, m ≤ t →
      ‖scalingMatrixSeq A m - perturbedScalingSeq A Δ m‖ ≤ (R ^ m - 1) * δ := by
    intro m hmt
    induction m with
    | zero => simp [scalingMatrixSeq, perturbedScalingSeq]
    | succ m ih =>
      have hm_lt : m < t := Nat.lt_of_succ_le hmt
      have ihm := ih hm_lt.le
      obtain ⟨hSm, hlo_S, _, _⟩ := henv.scalingMatrixSeq_bounds m
      obtain ⟨hUm, hlo_U, _⟩ :=
        henv.perturbedScalingSeq_bounds hΔ_herm m fun k hk1 hkm ↦
          hΔ_ind k hk1 (hkm.trans hm_lt.le)
      have hSm_inv : ‖(scalingMatrixSeq A m)⁻¹‖ ≤ α ^ (m + 1) := by
        rw [hSm.l2_opNorm_inv]
        exact (inv_le_comm₀ (by positivity) hSm.minEigenvalue_pos).mp hlo_S
      have hUm_inv : ‖(perturbedScalingSeq A Δ m)⁻¹‖ ≤ 2 ^ m * α ^ (m + 1) := by
        rw [hUm.l2_opNorm_inv]
        exact (inv_le_comm₀ (by positivity) hUm.minEigenvalue_pos).mp hlo_U
      have hinv_diff : ‖(scalingMatrixSeq A m)⁻¹ - (perturbedScalingSeq A Δ m)⁻¹‖ ≤
          2 ^ m * α ^ (2 * m + 2) * ‖scalingMatrixSeq A m - perturbedScalingSeq A Δ m‖ := by
        have hdetS : IsUnit (scalingMatrixSeq A m).det :=
          isUnit_iff_ne_zero.mpr (hSm.posSemidef.posDef_iff_det_ne_zero.mp hSm)
        have hdetU : IsUnit (perturbedScalingSeq A Δ m).det :=
          isUnit_iff_ne_zero.mpr (hUm.posSemidef.posDef_iff_det_ne_zero.mp hUm)
        have hid : (scalingMatrixSeq A m)⁻¹ - (perturbedScalingSeq A Δ m)⁻¹ =
            (scalingMatrixSeq A m)⁻¹ *
              (perturbedScalingSeq A Δ m - scalingMatrixSeq A m) *
              (perturbedScalingSeq A Δ m)⁻¹ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, mul_nonsing_inv _ hdetU,
            Matrix.mul_one, nonsing_inv_mul _ hdetS, Matrix.one_mul]
        rw [hid]
        calc ‖(scalingMatrixSeq A m)⁻¹ *
              (perturbedScalingSeq A Δ m - scalingMatrixSeq A m) *
              (perturbedScalingSeq A Δ m)⁻¹‖
            ≤ ‖(scalingMatrixSeq A m)⁻¹ *
                (perturbedScalingSeq A Δ m - scalingMatrixSeq A m)‖ *
                ‖(perturbedScalingSeq A Δ m)⁻¹‖ := l2_opNorm_mul _ _
          _ ≤ (‖(scalingMatrixSeq A m)⁻¹‖ *
                ‖scalingMatrixSeq A m - perturbedScalingSeq A Δ m‖) *
                ‖(perturbedScalingSeq A Δ m)⁻¹‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              rw [norm_sub_rev (scalingMatrixSeq A m) (perturbedScalingSeq A Δ m)]
              exact l2_opNorm_mul _ _
          _ ≤ (α ^ (m + 1) * ‖scalingMatrixSeq A m - perturbedScalingSeq A Δ m‖) *
                (2 ^ m * α ^ (m + 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hSm_inv (norm_nonneg _)) hUm_inv
                (norm_nonneg _) (by positivity)
          _ = 2 ^ m * α ^ (2 * m + 2) *
                ‖scalingMatrixSeq A m - perturbedScalingSeq A Δ m‖ := by
              have hexp : α ^ (m + 1) * α ^ (m + 1) = α ^ (2 * m + 2) := by
                rw [← pow_add]; congr 1; omega
              calc (α ^ (m + 1) * ‖scalingMatrixSeq A m - perturbedScalingSeq A Δ m‖) *
                    (2 ^ m * α ^ (m + 1))
                  = 2 ^ m * (α ^ (m + 1) * α ^ (m + 1)) *
                      ‖scalingMatrixSeq A m - perturbedScalingSeq A Δ m‖ := by ring
                _ = _ := by rw [hexp]
      have hinv_herm : ((scalingMatrixSeq A m)⁻¹ - (perturbedScalingSeq A Δ m)⁻¹).IsHermitian :=
        (posDef_inv_iff.mpr hSm).isHermitian.sub (posDef_inv_iff.mpr hUm).isHermitian
      have hfactor_le : α * (2 ^ m * α ^ (2 * m + 2)) ≤ R := by
        have h1 : α * (2 ^ m * α ^ (2 * m + 2)) ≤ (2 * α) ^ (2 * m + 3) := by
          have hexp : α * α ^ (2 * m + 2) = α ^ (2 * m + 3) := by
            rw [← pow_succ']
          calc α * (2 ^ m * α ^ (2 * m + 2)) = 2 ^ m * (α * α ^ (2 * m + 2)) := by ring
            _ = 2 ^ m * α ^ (2 * m + 3) := by rw [hexp]
            _ ≤ 2 ^ (2 * m + 3) * α ^ (2 * m + 3) :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_right₀ one_le_two (by omega)) (by positivity)
            _ = (2 * α) ^ (2 * m + 3) := (mul_pow 2 α _).symm
        exact h1.trans (pow_le_pow_right₀ (by linarith) (by omega))
      have hstep : ∀ B : ι → Matrix n n ℂ, HasKrausSpectralEnvelope B α →
          ‖krausApply B (scalingMatrixSeq A m)⁻¹ -
              (krausApply B (perturbedScalingSeq A Δ m)⁻¹ + Δ (m + 1))‖ ≤
            (R ^ (m + 1) - 1) * δ := by
        intro B hB
        have hsub_eq : krausApply B (scalingMatrixSeq A m)⁻¹ -
            (krausApply B (perturbedScalingSeq A Δ m)⁻¹ + Δ (m + 1)) =
            krausApply B ((scalingMatrixSeq A m)⁻¹ - (perturbedScalingSeq A Δ m)⁻¹) -
              Δ (m + 1) := by
          have hlin : krausApply B ((scalingMatrixSeq A m)⁻¹ - (perturbedScalingSeq A Δ m)⁻¹) =
              krausApply B (scalingMatrixSeq A m)⁻¹ -
                krausApply B (perturbedScalingSeq A Δ m)⁻¹ :=
            map_sub (krausMapLin B) _ _
          rw [hlin, sub_add_eq_sub_sub]
        rw [hsub_eq]
        have hB_lip := hB.l2_opNorm_krausApply_le hinv_herm
        have hΔm := hΔ_le (m + 1) (Nat.succ_pos m) hmt
        have hα_nn : 0 ≤ α := by linarith
        have hR_nn : 0 ≤ R := by linarith
        calc ‖krausApply B ((scalingMatrixSeq A m)⁻¹ - (perturbedScalingSeq A Δ m)⁻¹) -
              Δ (m + 1)‖
            ≤ ‖krausApply B ((scalingMatrixSeq A m)⁻¹ - (perturbedScalingSeq A Δ m)⁻¹)‖ +
                ‖Δ (m + 1)‖ := norm_sub_le _ _
          _ ≤ α * ‖(scalingMatrixSeq A m)⁻¹ - (perturbedScalingSeq A Δ m)⁻¹‖ + δ :=
              add_le_add hB_lip hΔm
          _ ≤ α * (2 ^ m * α ^ (2 * m + 2) *
                ‖scalingMatrixSeq A m - perturbedScalingSeq A Δ m‖) + δ :=
              add_le_add (mul_le_mul_of_nonneg_left hinv_diff hα_nn) le_rfl
          _ = (α * (2 ^ m * α ^ (2 * m + 2))) *
                ‖scalingMatrixSeq A m - perturbedScalingSeq A Δ m‖ + δ := by ring
          _ ≤ R * ((R ^ m - 1) * δ) + δ :=
              add_le_add (mul_le_mul hfactor_le ihm (norm_nonneg _) hR_nn) le_rfl
          _ = (R ^ (m + 1) - R + 1) * δ := by rw [pow_succ']; ring
          _ ≤ (R ^ (m + 1) - 1) * δ :=
              mul_le_mul_of_nonneg_right (by linarith) hδ_nn
      simp only [scalingMatrixSeq, perturbedScalingSeq]
      split_ifs
      · exact hstep A henv
      · exact hstep (dualKraus A) henv.dual
  have hj_bound := hrec j hjt
  have hRj_le : R ^ j - 1 ≤ (2 * α) ^ ((2 * t + 1) * (t + 1)) := by
    have hpow : R ^ j ≤ (2 * α) ^ ((2 * t + 1) * (t + 1)) := by
      calc R ^ j ≤ R ^ (t + 1) := pow_le_pow_right₀ (by linarith) (by omega)
        _ = (2 * α) ^ ((2 * t + 1) * (t + 1)) := (pow_mul (2 * α) (2 * t + 1) (t + 1)).symm
    linarith
  exact hj_bound.trans (mul_le_mul_of_nonneg_right hRj_le hδ_nn)

/-- Explicit invertible left-right scaling representation of `iterNormalizeKraus j A` in terms of
`scalingMatrixExt A`. -/
theorem exists_isUnit_iterNormalizeKraus_eq_scaleKraus {A : ι → Matrix n n ℂ}
    (h1 : (krausApply A 1).PosDef) (h2 : (krausApply (dualKraus A) 1).PosDef) (j : ℕ) :
    ∃ C D : Matrix n n ℂ, IsUnit C ∧ IsUnit D ∧
      iterNormalizeKraus j A = scaleKraus C D A ∧
      (if j % 2 = 1 then
        Cᴴ * C = (scalingMatrixExt A j)⁻¹ ∧ D * Dᴴ = (scalingMatrixExt A (j + 1))⁻¹
      else
        Cᴴ * C = (scalingMatrixExt A (j + 1))⁻¹ ∧ D * Dᴴ = (scalingMatrixExt A j)⁻¹) := by
  induction j with
  | zero =>
    refine ⟨1, 1, isUnit_one, isUnit_one, ?_, ?_⟩
    · rw [iterNormalizeKraus_def, scaleKraus_def]; dsimp only []; funext i; simp
    · simp [scalingMatrixExt]
  | succ j ih =>
    obtain ⟨C, D, hCu, hDu, hTj_eq, hPQ⟩ := ih
    have hdetD : IsUnit D.det := (isUnit_iff_isUnit_det D).mp hDu
    have hdetDh : IsUnit Dᴴ.det := by rw [det_conjTranspose]; exact hdetD.star
    have hdetC : IsUnit C.det := (isUnit_iff_isUnit_det C).mp hCu
    have hdetCh : IsUnit Cᴴ.det := by rw [det_conjTranspose]; exact hdetC.star
    by_cases hj_mod : j % 2 = 0
    · have hjeven : ¬ j % 2 = 1 := by omega
      simp only [hjeven, ↓reduceIte] at hPQ
      obtain ⟨hCC, hDD⟩ := hPQ
      have hS_next : krausApply (dualKraus A) (Cᴴ * C) = scalingMatrixExt A (j + 2) := by
        rw [hCC]
        match j, hj_mod with
        | 0, _ => simp [scalingMatrixExt, scalingMatrixSeq]
        | k + 1, hk =>
          have hk_odd : ¬ k % 2 = 0 := by omega
          simp [scalingMatrixExt, scalingMatrixSeq, hk_odd]
      set M := krausApply (dualKraus (iterNormalizeKraus j A)) 1
      have hM_eq : M = Dᴴ * scalingMatrixExt A (j + 2) * D := by
        simp only [M, hTj_eq, dualKraus_scaleKraus, krausApply_scaleKraus,
          conjTranspose_conjTranspose, Matrix.mul_one, hS_next]
      have hM_pd : M.PosDef := by
        rw [hM_eq]
        exact (posDef_scalingMatrixExt h1 h2 (j + 2)).conjTranspose_mul_mul_same
          (Matrix.mulVec_injective_of_isUnit hDu)
      set R := hermitianInvSqrt M
      have hR_herm : R.IsHermitian := hM_pd.isHermitian_hermitianInvSqrt
      have hRR : R * Rᴴ = M⁻¹ := by
        have heq : R = (posSemidefSqrt hM_pd.posSemidef)⁻¹ := by
          rw [show R = hermitianInvSqrt M from rfl, hermitianInvSqrt_def]
          split_ifs with h
          · rfl
          · exact absurd hM_pd.posSemidef h
        rw [hR_herm.eq, heq, ← Matrix.mul_inv_rev, posSemidefSqrt_mul_self hM_pd.posSemidef]
      refine ⟨C, D * R, hCu, hDu.mul hM_pd.isUnit_hermitianInvSqrt, ?_, ?_⟩
      · rw [iterNormalizeKraus_def]; dsimp only []
        simp only [hj_mod, ↓reduceIte, rightNormalizeKraus_def]
        change scaleKraus 1 R (iterNormalizeKraus j A) = scaleKraus C (D * R) A
        rw [hTj_eq, scaleKraus_def, scaleKraus_def, scaleKraus_def]
        funext i
        simp [Matrix.mul_assoc]
      · have hj1_odd : (j + 1) % 2 = 1 := by omega
        simp only [hj1_odd, ↓reduceIte]
        refine ⟨hCC, ?_⟩
        have hMinv : M⁻¹ = D⁻¹ * (scalingMatrixExt A (j + 2))⁻¹ * (Dᴴ)⁻¹ := by
          rw [hM_eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
        calc (D * R) * (D * R)ᴴ
            = D * (R * Rᴴ) * Dᴴ := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = (D * D⁻¹) * (scalingMatrixExt A (j + 2))⁻¹ * ((Dᴴ)⁻¹ * Dᴴ) := by
              rw [hRR, hMinv]; simp only [Matrix.mul_assoc]
          _ = (scalingMatrixExt A (j + 2))⁻¹ := by
              rw [mul_nonsing_inv _ hdetD, nonsing_inv_mul _ hdetDh, Matrix.one_mul,
                Matrix.mul_one]
    · have hj_odd : j % 2 = 1 := by omega
      simp only [hj_odd, ↓reduceIte] at hPQ
      obtain ⟨hCC, hDD⟩ := hPQ
      have hS_next : krausApply A (D * Dᴴ) = scalingMatrixExt A (j + 2) := by
        rw [hDD]
        match j, hj_odd with
        | k + 1, hk =>
          have hk_even : k % 2 = 0 := by omega
          simp [scalingMatrixExt, scalingMatrixSeq, hk_even]
      set M := krausApply (iterNormalizeKraus j A) 1
      have hM_eq : M = C * scalingMatrixExt A (j + 2) * Cᴴ := by
        simp only [M, hTj_eq, krausApply_scaleKraus, Matrix.mul_one, hS_next]
      have hM_pd : M.PosDef := by
        have hChu : IsUnit Cᴴ := (isUnit_iff_isUnit_det Cᴴ).mpr hdetCh
        have hpdW : ∀ (W : Matrix n n ℂ), IsUnit W →
            (Wᴴ * scalingMatrixExt A (j + 2) * W).PosDef := fun W hWu ↦
          (posDef_scalingMatrixExt h1 h2 (j + 2)).conjTranspose_mul_mul_same
            (Matrix.mulVec_injective_of_isUnit hWu)
        have hMW : M = (Cᴴ)ᴴ * scalingMatrixExt A (j + 2) * Cᴴ := by
          rw [conjTranspose_conjTranspose, hM_eq]
        rw [hMW]
        exact hpdW Cᴴ hChu
      set L := hermitianInvSqrt M
      have hL_herm : L.IsHermitian := hM_pd.isHermitian_hermitianInvSqrt
      have hLL : Lᴴ * L = M⁻¹ := by
        have heq : L = (posSemidefSqrt hM_pd.posSemidef)⁻¹ := by
          rw [show L = hermitianInvSqrt M from rfl, hermitianInvSqrt_def]
          split_ifs with h
          · rfl
          · exact absurd hM_pd.posSemidef h
        rw [hL_herm.eq, heq, ← Matrix.mul_inv_rev, posSemidefSqrt_mul_self hM_pd.posSemidef]
      refine ⟨L * C, D, hM_pd.isUnit_hermitianInvSqrt.mul hCu, hDu, ?_, ?_⟩
      · rw [iterNormalizeKraus_def]; dsimp only []
        simp only [hj_mod, ↓reduceIte, leftNormalizeKraus_def]
        change scaleKraus L 1 (iterNormalizeKraus j A) = scaleKraus (L * C) D A
        rw [hTj_eq, scaleKraus_def, scaleKraus_def, scaleKraus_def]
        funext i
        simp [Matrix.mul_assoc]
      · have hj1_not_odd : ¬ (j + 1) % 2 = 1 := by omega
        simp only [hj1_not_odd, ↓reduceIte]
        refine ⟨?_, hDD⟩
        have hMinv : M⁻¹ = (Cᴴ)⁻¹ * (scalingMatrixExt A (j + 2))⁻¹ * C⁻¹ := by
          rw [hM_eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
        calc (L * C)ᴴ * (L * C)
            = Cᴴ * (Lᴴ * L) * C := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = (Cᴴ * (Cᴴ)⁻¹) * (scalingMatrixExt A (j + 2))⁻¹ * (C⁻¹ * C) := by
              rw [hLL, hMinv]; simp only [Matrix.mul_assoc]
          _ = (scalingMatrixExt A (j + 2))⁻¹ := by
              rw [mul_nonsing_inv _ hdetCh, nonsing_inv_mul _ hdetC, Matrix.one_mul,
                Matrix.mul_one]

private lemma trace_sq_conj_isUnit_eq {G Q : Matrix n n ℂ} (hG : IsUnit G) :
    (((G * Q * G⁻¹ - 1) ^ 2).trace).re = (((Q - 1) ^ 2).trace).re := by
  have hdet : IsUnit G.det := (isUnit_iff_isUnit_det G).mp hG
  have hsub : G * Q * G⁻¹ - 1 = G * (Q - 1) * G⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_nonsing_inv _ hdet]
  have hsq : (G * Q * G⁻¹ - 1) ^ 2 = G * (Q - 1) ^ 2 * G⁻¹ := by
    rw [hsub, sq]
    calc (G * (Q - 1) * G⁻¹) * (G * (Q - 1) * G⁻¹)
        = G * ((Q - 1) * (G⁻¹ * G) * (Q - 1)) * G⁻¹ := by simp only [Matrix.mul_assoc]
      _ = G * (Q - 1) ^ 2 * G⁻¹ := by rw [nonsing_inv_mul _ hdet, Matrix.mul_one, sq]
  rw [hsq, trace_mul_comm, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Exact identity `dsDist (iterNormalizeKraus j A) = tr[((S_{j-2}⁻¹ * S_j - I)²)].re` for all
`1 ≤ j`. -/
theorem dsDist_iterNormalizeKraus_eq {A : ι → Matrix n n ℂ}
    (h1 : (krausApply A 1).PosDef) (h2 : (krausApply (dualKraus A) 1).PosDef)
    {j : ℕ} (hj : 1 ≤ j) :
    dsDist (iterNormalizeKraus j A) =
      ((((scalingMatrixExt A j)⁻¹ * scalingMatrixExt A (j + 2) - 1) ^ 2).trace).re := by
  obtain ⟨C, D, hCu, hDu, hTj_eq, hPQ⟩ := exists_isUnit_iterNormalizeKraus_eq_scaleKraus h1 h2 j
  have hdetC : IsUnit C.det := (isUnit_iff_isUnit_det C).mp hCu
  have hdetCh : IsUnit Cᴴ.det := by rw [det_conjTranspose]; exact hdetC.star
  have hdetD : IsUnit D.det := (isUnit_iff_isUnit_det D).mp hDu
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  by_cases hk_mod : k % 2 = 0
  · have hj_odd : (k + 1) % 2 = 1 := by omega
    simp only [hj_odd, ↓reduceIte] at hPQ
    obtain ⟨hCC, hDD⟩ := hPQ
    have htp : IsTracePreservingKraus (iterNormalizeKraus (k + 1) A) := by
      rw [iterNormalizeKraus_def]; dsimp only []; simp only [hk_mod, ↓reduceIte]
      exact isTracePreservingKraus_rightNormalize (posDef_iterNormalizeKraus h1 h2 k).2.1
    rw [dsDist_of_isTracePreserving htp, hTj_eq, krausApply_scaleKraus, Matrix.mul_one, hDD]
    have hSk : krausApply A (scalingMatrixExt A (k + 2))⁻¹ = scalingMatrixExt A (k + 3) := by
      simp [scalingMatrixExt, scalingMatrixSeq, hk_mod]
    rw [hSk]
    have hsim : C * scalingMatrixExt A (k + 3) * Cᴴ =
        (Cᴴ)⁻¹ * ((scalingMatrixExt A (k + 1))⁻¹ * scalingMatrixExt A (k + 3)) * (Cᴴ)⁻¹⁻¹ := by
      rw [← hCC, Matrix.nonsing_inv_nonsing_inv Cᴴ hdetCh]
      calc C * scalingMatrixExt A (k + 3) * Cᴴ
          = ((Cᴴ)⁻¹ * Cᴴ) * C * scalingMatrixExt A (k + 3) * Cᴴ := by
              rw [nonsing_inv_mul _ hdetCh, Matrix.one_mul]
        _ = (Cᴴ)⁻¹ * ((Cᴴ * C) * scalingMatrixExt A (k + 3)) * Cᴴ := by
              simp only [Matrix.mul_assoc]
    rw [hsim]
    exact trace_sq_conj_isUnit_eq
      ⟨⟨(Cᴴ)⁻¹, Cᴴ, nonsing_inv_mul _ hdetCh, mul_nonsing_inv _ hdetCh⟩, rfl⟩
  · have hj_not_odd : ¬ (k + 1) % 2 = 1 := by omega
    simp only [hj_not_odd, ↓reduceIte] at hPQ
    obtain ⟨hCC, hDD⟩ := hPQ
    have hun : IsUnitalKraus (iterNormalizeKraus (k + 1) A) := by
      rw [iterNormalizeKraus_def]; dsimp only []; simp only [hk_mod, ↓reduceIte]
      exact isUnitalKraus_leftNormalize (posDef_iterNormalizeKraus h1 h2 k).1
    rw [dsDist_of_isUnital hun, hTj_eq, dualKraus_scaleKraus, krausApply_scaleKraus,
      conjTranspose_conjTranspose, conjTranspose_conjTranspose, Matrix.mul_one, hCC]
    have hSk : krausApply (dualKraus A) (scalingMatrixExt A (k + 2))⁻¹ =
        scalingMatrixExt A (k + 3) := by
      simp [scalingMatrixExt, scalingMatrixSeq, hk_mod]
    rw [hSk]
    have hsim : Dᴴ * scalingMatrixExt A (k + 3) * D =
        D⁻¹ * ((scalingMatrixExt A (k + 1))⁻¹ * scalingMatrixExt A (k + 3)) * D⁻¹⁻¹ := by
      rw [← hDD, Matrix.nonsing_inv_nonsing_inv D hdetD]
      calc Dᴴ * scalingMatrixExt A (k + 3) * D
          = (D⁻¹ * D) * Dᴴ * scalingMatrixExt A (k + 3) * D := by
              rw [nonsing_inv_mul _ hdetD, Matrix.one_mul]
        _ = D⁻¹ * ((D * Dᴴ) * scalingMatrixExt A (k + 3)) * D := by
              simp only [Matrix.mul_assoc]
    rw [hsim]
    exact trace_sq_conj_isUnit_eq
      ⟨⟨D⁻¹, D, nonsing_inv_mul _ hdetD, mul_nonsing_inv _ hdetD⟩, rfl⟩

/-- Telescoping capacity product `operatorCapacity (iterNormalizeKraus r A) =
operatorCapacity A * (det S_{r-2})⁻¹ * (det S_{r-1})⁻¹` for all `r : ℕ`. -/
theorem operatorCapacity_iterNormalizeKraus_eq {A : ι → Matrix n n ℂ}
    (h1 : (krausApply A 1).PosDef) (h2 : (krausApply (dualKraus A) 1).PosDef) (r : ℕ) :
    operatorCapacity (iterNormalizeKraus r A) =
      operatorCapacity A * ((scalingMatrixExt A r).det.re)⁻¹ *
        ((scalingMatrixExt A (r + 1)).det.re)⁻¹ := by
  rcases isEmpty_or_nonempty n with _ | _
  · have hcap : ∀ B : ι → Matrix n n ℂ, operatorCapacity B = 1 := fun B ↦ by
      have hset : operatorCapacitySet B = {1} := by
        ext x
        rw [operatorCapacitySet_def, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, _, hx⟩ ↦ by rw [← hx, det_isEmpty, Complex.one_re],
          fun hx ↦ ⟨1, PosDef.one, det_isEmpty, by rw [hx, det_isEmpty, Complex.one_re]⟩⟩
      rw [operatorCapacity_def, hset, csInf_singleton]
    simp [hcap, det_isEmpty]
  · obtain ⟨C, D, hCu, hDu, hTr_eq, hPQ⟩ := exists_isUnit_iterNormalizeKraus_eq_scaleKraus h1 h2 r
    rw [hTr_eq, operatorCapacity_scaleKraus hCu hDu]
    have hnormC : ‖C.det‖ ^ 2 = ((Cᴴ * C).det).re := by
      rw [det_mul, det_conjTranspose, Complex.star_def, Complex.conj_mul']
      norm_cast
    have hnormD : ‖D.det‖ ^ 2 = ((D * Dᴴ).det).re := by
      rw [det_mul, det_conjTranspose, mul_comm, Complex.star_def, Complex.conj_mul']
      norm_cast
    have hdet_inv : ∀ k, (((scalingMatrixExt A k)⁻¹).det).re =
        ((scalingMatrixExt A k).det.re)⁻¹ := fun k ↦ by
      have hpd := posDef_scalingMatrixExt h1 h2 k
      conv_lhs =>
        rw [det_nonsing_inv, Ring.inverse_eq_inv, hpd.posSemidef.det_eq_ofReal_re,
          ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hnormC, hnormD]
    split_ifs at hPQ
    · rw [hPQ.1, hPQ.2, hdet_inv r, hdet_inv (r + 1)]; ring
    · rw [hPQ.1, hPQ.2, hdet_inv (r + 1), hdet_inv r]; ring

/-- Extracting an explicit `IsApproxFixedPt` witness from `dsDist (iterNormalizeKraus j A) ≤ ε`:
when `j ≥ 1` is even, `(scalingMatrixExt A j)⁻¹` lies in `Fixed(T_A, ε)`; when `j ≥ 1` is odd,
`(scalingMatrixExt A j)⁻¹` lies in `Fixed(T_A^*, ε)`. -/
theorem isApproxFixedPt_of_dsDist_iterNormalizeKraus_le {A : ι → Matrix n n ℂ}
    (h1 : (krausApply A 1).PosDef) (h2 : (krausApply (dualKraus A) 1).PosDef)
    {j : ℕ} (hj : 1 ≤ j) {ε : ℝ} (hds : dsDist (iterNormalizeKraus j A) ≤ ε) :
    if j % 2 = 0 then IsApproxFixedPt A ε (scalingMatrixExt A j)⁻¹
    else IsApproxFixedPt (dualKraus A) ε (scalingMatrixExt A j)⁻¹ := by
  rw [dsDist_iterNormalizeKraus_eq h1 h2 hj] at hds
  have hCj : ((scalingMatrixExt A j)⁻¹).PosDef :=
    posDef_inv_iff.mpr (posDef_scalingMatrixExt h1 h2 j)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  by_cases hk_mod : k % 2 = 0
  · have hj_ne0 : ¬ (k + 1) % 2 = 0 := by omega
    simp only [hj_ne0, ↓reduceIte]
    refine ⟨hCj, h2.krausApply_of_posDef_one hCj, ?_⟩
    rw [dualKraus_dualKraus]
    have hS1 : krausApply (dualKraus A) (scalingMatrixExt A (k + 1))⁻¹ =
        scalingMatrixExt A (k + 2) := by
      match k, hk_mod with
      | 0, _ => simp [scalingMatrixExt, scalingMatrixSeq]
      | m + 1, hm =>
        have hm_odd : ¬ m % 2 = 0 := by omega
        simp [scalingMatrixExt, scalingMatrixSeq, hm_odd]
    have hS2 : krausApply A (scalingMatrixExt A (k + 2))⁻¹ = scalingMatrixExt A (k + 3) := by
      simp [scalingMatrixExt, scalingMatrixSeq, hk_mod]
    rwa [hS1, hS2]
  · have hj_eq0 : (k + 1) % 2 = 0 := by omega
    simp only [hj_eq0, ↓reduceIte]
    refine ⟨hCj, h1.krausApply_of_posDef_one hCj, ?_⟩
    have hS1 : krausApply A (scalingMatrixExt A (k + 1))⁻¹ = scalingMatrixExt A (k + 2) := by
      match k, hk_mod with
      | m + 1, hm =>
        have hm_even : m % 2 = 0 := by omega
        simp [scalingMatrixExt, scalingMatrixSeq, hm_even]
    have hS2 : krausApply (dualKraus A) (scalingMatrixExt A (k + 2))⁻¹ =
        scalingMatrixExt A (k + 3) := by
      simp [scalingMatrixExt, scalingMatrixSeq, hk_mod]
    rwa [hS1, hS2]

private lemma scalingMatrixExt_perturbation_bounds [Nonempty n]
    {A : ι → Matrix n n ℂ} {α : ℝ} (henv : HasKrausSpectralEnvelope A α)
    {Δ : ℕ → Matrix n n ℂ} (hΔ_herm : ∀ k, (Δ k).IsHermitian)
    {t : ℕ} {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ ((2 * α) ^ (t + 1))⁻¹)
    (hΔ_le : ∀ k, 1 ≤ k → k ≤ t → ‖Δ k‖ ≤ δ)
    {m : ℕ} (hmt : m ≤ t) :
    (scalingMatrixExt A m).PosDef ∧ (perturbedScalingExt A Δ m).PosDef ∧
      ‖(scalingMatrixExt A m)⁻¹‖ ≤ α ^ m ∧
      ‖(perturbedScalingExt A Δ m)⁻¹‖ ≤ (2 * α) ^ m ∧
      ‖scalingMatrixExt A m - perturbedScalingExt A Δ m‖ ≤
        (2 * α) ^ ((2 * t + 1) * (t + 1)) * δ := by
  have hα_ge1 : 1 ≤ α := (hasKrausSpectralEnvelope_def A α).mp henv |>.1
  have hΔ_ind : ∀ k, 1 ≤ k → k ≤ t → ‖Δ k‖ ≤ (2 ^ k * α ^ (k + 1))⁻¹ := fun k hk1 hkt ↦ by
    refine (hΔ_le k hk1 hkt).trans (hδ_le.trans (inv_anti₀ (by positivity) ?_))
    calc 2 ^ k * α ^ (k + 1) ≤ 2 ^ (k + 1) * α ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_succ k)) (by positivity)
      _ = (2 * α) ^ (k + 1) := (mul_pow 2 α _).symm
      _ ≤ (2 * α) ^ (t + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  match m with
  | 0 =>
    refine ⟨PosDef.one, PosDef.one, ?_, ?_, ?_⟩
    · simp [scalingMatrixExt]
    · simp [perturbedScalingExt]
    · simp only [scalingMatrixExt, perturbedScalingExt, sub_self, norm_zero]
      positivity
  | 1 =>
    have h0 : ‖(1 : Matrix n n ℂ)⁻¹‖ ≤ 1 := by simp
    refine ⟨PosDef.one, PosDef.one, ?_, ?_, ?_⟩
    · simpa only [scalingMatrixExt, pow_one] using h0.trans hα_ge1
    · simpa only [perturbedScalingExt, pow_one] using h0.trans (by linarith : (1 : ℝ) ≤ 2 * α)
    · simp only [scalingMatrixExt, perturbedScalingExt, sub_self, norm_zero]
      positivity
  | r + 2 =>
    have hrt : r ≤ t := by omega
    obtain ⟨hSr, hlo_S, _, _⟩ := henv.scalingMatrixSeq_bounds r
    obtain ⟨hUr, hlo_U, _⟩ := henv.perturbedScalingSeq_bounds hΔ_herm r fun k hk1 hkr ↦
      hΔ_ind k hk1 (hkr.trans hrt)
    have hSinv : ‖(scalingMatrixSeq A r)⁻¹‖ ≤ α ^ (r + 2) := by
      rw [hSr.l2_opNorm_inv]
      exact ((inv_le_comm₀ (by positivity) hSr.minEigenvalue_pos).mp hlo_S).trans
        (pow_le_pow_right₀ hα_ge1 (by omega))
    have hUinv : ‖(perturbedScalingSeq A Δ r)⁻¹‖ ≤ (2 * α) ^ (r + 2) := by
      rw [hUr.l2_opNorm_inv]
      refine ((inv_le_comm₀ (by positivity) hUr.minEigenvalue_pos).mp hlo_U).trans ?_
      calc 2 ^ r * α ^ (r + 1) ≤ 2 ^ (r + 2) * α ^ (r + 2) :=
            mul_le_mul (pow_le_pow_right₀ one_le_two (by omega))
              (pow_le_pow_right₀ hα_ge1 (by omega)) (by positivity) (by positivity)
        _ = (2 * α) ^ (r + 2) := (mul_pow 2 α _).symm
    exact ⟨hSr, hUr, hSinv, hUinv, henv.norm_scalingMatrixSeq_sub_perturbed_le hΔ_herm
      hδ_nn hδ_le hΔ_le hrt⟩

private lemma norm_inv_mul_sub_inv_mul_le {S U S2 U2 : Matrix n n ℂ}
    (hS : S.PosDef) (hU : U.PosDef)
    {α B δ : ℝ} (hα_ge1 : 1 ≤ α) {j t : ℕ} (hjt : j ≤ t)
    (hSinv : ‖S⁻¹‖ ≤ α ^ j) (hUinv : ‖U⁻¹‖ ≤ (2 * α) ^ j)
    (hU2 : ‖U2‖ ≤ 2 ^ j * α ^ (j + 1))
    (hdiff : ‖S - U‖ ≤ B * δ) (hdiff2 : ‖S2 - U2‖ ≤ B * δ)
    (hB_nn : 0 ≤ B) (hδ_nn : 0 ≤ δ) :
    ‖S⁻¹ * S2 - U⁻¹ * U2‖ ≤ 2 * (2 * α) ^ (3 * t + 1) * (B * δ) := by
  have hα_pos : 0 < α := by linarith
  have hdetS : IsUnit S.det := isUnit_iff_ne_zero.mpr (hS.posSemidef.posDef_iff_det_ne_zero.mp hS)
  have hdetU : IsUnit U.det := isUnit_iff_ne_zero.mpr (hU.posSemidef.posDef_iff_det_ne_zero.mp hU)
  have hinv_sub : S⁻¹ - U⁻¹ = S⁻¹ * (U - S) * U⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, mul_nonsing_inv _ hdetU,
      Matrix.mul_one, nonsing_inv_mul _ hdetS, Matrix.one_mul]
  have hsplit : S⁻¹ * S2 - U⁻¹ * U2 = S⁻¹ * (S2 - U2) + (S⁻¹ - U⁻¹) * U2 := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  have ht1 : ‖S⁻¹ * (S2 - U2)‖ ≤ (2 * α) ^ (3 * t + 1) * (B * δ) := by
    calc ‖S⁻¹ * (S2 - U2)‖ ≤ ‖S⁻¹‖ * ‖S2 - U2‖ := l2_opNorm_mul _ _
      _ ≤ α ^ j * (B * δ) := mul_le_mul hSinv hdiff2 (norm_nonneg _) (by positivity)
      _ ≤ (2 * α) ^ (3 * t + 1) * (B * δ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (pow_le_pow_left₀ hα_pos.le (by linarith : α ≤ 2 * α) j).trans
            (pow_le_pow_right₀ (by linarith) (by omega))
  have ht2 : ‖(S⁻¹ - U⁻¹) * U2‖ ≤ (2 * α) ^ (3 * t + 1) * (B * δ) := by
    have hinv_norm : ‖S⁻¹ - U⁻¹‖ ≤ (2 * α) ^ (2 * j) * (B * δ) := by
      rw [hinv_sub]
      calc ‖S⁻¹ * (U - S) * U⁻¹‖ ≤ ‖S⁻¹ * (U - S)‖ * ‖U⁻¹‖ := l2_opNorm_mul _ _
        _ ≤ (‖S⁻¹‖ * ‖S - U‖) * ‖U⁻¹‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [norm_sub_rev S U]; exact l2_opNorm_mul _ _
        _ ≤ (α ^ j * (B * δ)) * (2 * α) ^ j :=
            mul_le_mul (mul_le_mul hSinv hdiff (norm_nonneg _) (by positivity))
              hUinv (norm_nonneg _) (by positivity)
        _ = (α ^ j * (2 * α) ^ j) * (B * δ) := by ring
        _ ≤ ((2 * α) ^ j * (2 * α) ^ j) * (B * δ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hα_pos.le (by linarith) j) (by positivity)
        _ = (2 * α) ^ (2 * j) * (B * δ) := by rw [← pow_add]; congr 2; omega
    calc ‖(S⁻¹ - U⁻¹) * U2‖ ≤ ‖S⁻¹ - U⁻¹‖ * ‖U2‖ := l2_opNorm_mul _ _
      _ ≤ ((2 * α) ^ (2 * j) * (B * δ)) * (2 ^ j * α ^ (j + 1)) :=
          mul_le_mul hinv_norm hU2 (norm_nonneg _) (by positivity)
      _ = ((2 * α) ^ (2 * j) * (2 ^ j * α ^ (j + 1))) * (B * δ) := by ring
      _ ≤ ((2 * α) ^ (2 * j) * (2 * α) ^ (j + 1)) * (B * δ) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (by positivity)
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ one_le_two (Nat.le_succ j)) (by positivity)
      _ = (2 * α) ^ (3 * j + 1) * (B * δ) := by rw [← pow_add]; congr 2; omega
      _ ≤ (2 * α) ^ (3 * t + 1) * (B * δ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity)
  rw [hsplit]
  calc ‖S⁻¹ * (S2 - U2) + (S⁻¹ - U⁻¹) * U2‖ ≤ _ := norm_add_le _ _
    _ ≤ (2 * α) ^ (3 * t + 1) * (B * δ) + (2 * α) ^ (3 * t + 1) * (B * δ) := add_le_add ht1 ht2
    _ = 2 * (2 * α) ^ (3 * t + 1) * (B * δ) := by ring

/-- Quantitative sensitivity of `dsDist` along perturbed scaling: for `1 ≤ j ≤ t`,
`δ ≤ ((2 * α) ^ (t + 1))⁻¹`, and Hermitian `Δ` with `‖Δ k‖ ≤ δ`,
`|dsDist (iterNormalizeKraus j A) - perturbedDsDist A Δ j| ≤
  8 * card n * (2 * α) ^ (5 * t + 2 + (2 * t + 1) * (t + 1)) * δ`. -/
theorem HasKrausSpectralEnvelope.abs_dsDist_sub_perturbedDsDist_le_mul [Nonempty n]
    {A : ι → Matrix n n ℂ} {α : ℝ} (henv : HasKrausSpectralEnvelope A α)
    {Δ : ℕ → Matrix n n ℂ} (hΔ_herm : ∀ k, (Δ k).IsHermitian)
    {t : ℕ} {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ ((2 * α) ^ (t + 1))⁻¹)
    (hΔ_le : ∀ k, 1 ≤ k → k ≤ t → ‖Δ k‖ ≤ δ)
    {j : ℕ} (hj1 : 1 ≤ j) (hjt : j ≤ t) :
    |dsDist (iterNormalizeKraus j A) - perturbedDsDist A Δ j| ≤
      8 * (Fintype.card n : ℝ) * (2 * α) ^ (5 * t + 2 + (2 * t + 1) * (t + 1)) * δ := by
  have henv_u := (hasKrausSpectralEnvelope_def A α).mp henv
  have hα_ge1 : 1 ≤ α := henv_u.1
  have hα_pos : 0 < α := by linarith
  have h1_pd : (krausApply A 1).PosDef :=
    (isHermitian_one.krausApply A).posDef_of_minEigenvalue_pos
      ((inv_pos.mpr hα_pos).trans_le
        ((posSemidef_sub_smul_one_iff_le_minEigenvalue _).mp henv_u.2.1))
  have h2_pd : (krausApply (dualKraus A) 1).PosDef :=
    (isHermitian_one.krausApply (dualKraus A)).posDef_of_minEigenvalue_pos
      ((inv_pos.mpr hα_pos).trans_le
        ((posSemidef_sub_smul_one_iff_le_minEigenvalue _).mp henv_u.2.2.2.1))
  rw [dsDist_iterNormalizeKraus_eq h1_pd h2_pd hj1, perturbedDsDist_def]
  have hΔ_ind : ∀ k, 1 ≤ k → k ≤ t → ‖Δ k‖ ≤ (2 ^ k * α ^ (k + 1))⁻¹ := fun k hk1 hkt ↦ by
    refine (hΔ_le k hk1 hkt).trans (hδ_le.trans (inv_anti₀ (by positivity) ?_))
    calc 2 ^ k * α ^ (k + 1) ≤ 2 ^ (k + 1) * α ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_succ k)) (by positivity)
      _ = (2 * α) ^ (k + 1) := (mul_pow 2 α _).symm
      _ ≤ (2 * α) ^ (t + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  set E_exp := (2 * t + 1) * (t + 1)
  obtain ⟨hSj_ext, hUj_ext, hSinv_j, hUinv_j, hdiff_j⟩ :=
    scalingMatrixExt_perturbation_bounds henv hΔ_herm hδ_nn hδ_le hΔ_le hjt
  obtain ⟨hSj2, _, hhi_S, _⟩ := henv.scalingMatrixSeq_bounds j
  obtain ⟨hUj2, _, hhi_U⟩ := henv.perturbedScalingSeq_bounds hΔ_herm j fun k hk1 hkj ↦
    hΔ_ind k hk1 (hkj.trans hjt)
  have hdiff_j2 := henv.norm_scalingMatrixSeq_sub_perturbed_le hΔ_herm hδ_nn hδ_le hΔ_le hjt
  have hSj2_norm : ‖scalingMatrixExt A (j + 2)‖ ≤ α ^ (j + 1) := by
    change ‖scalingMatrixSeq A j‖ ≤ _
    rw [hSj2.posSemidef.l2_opNorm_eq_maxEigenvalue]; exact hhi_S
  have hUj2_norm : ‖perturbedScalingExt A Δ (j + 2)‖ ≤ 2 ^ j * α ^ (j + 1) := by
    change ‖perturbedScalingSeq A Δ j‖ ≤ _
    rw [hUj2.posSemidef.l2_opNorm_eq_maxEigenvalue]; exact hhi_U
  set M_j := (scalingMatrixExt A j)⁻¹ * scalingMatrixExt A (j + 2)
  set N_j := (perturbedScalingExt A Δ j)⁻¹ * perturbedScalingExt A Δ (j + 2)
  have hMj_norm : ‖M_j‖ ≤ (2 * α) ^ (2 * t + 1) := by
    calc ‖M_j‖ ≤ ‖(scalingMatrixExt A j)⁻¹‖ * ‖scalingMatrixExt A (j + 2)‖ := l2_opNorm_mul _ _
      _ ≤ α ^ j * α ^ (j + 1) :=
          mul_le_mul hSinv_j hSj2_norm (norm_nonneg _) (by positivity)
      _ = α ^ (2 * j + 1) := by rw [← pow_add]; congr 1; omega
      _ ≤ (2 * α) ^ (2 * j + 1) := pow_le_pow_left₀ hα_pos.le (by linarith) _
      _ ≤ (2 * α) ^ (2 * t + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hNj_norm : ‖N_j‖ ≤ (2 * α) ^ (2 * t + 1) := by
    calc ‖N_j‖ ≤ ‖(perturbedScalingExt A Δ j)⁻¹‖ * ‖perturbedScalingExt A Δ (j + 2)‖ :=
          l2_opNorm_mul _ _
      _ ≤ (2 * α) ^ j * (2 ^ j * α ^ (j + 1)) :=
          mul_le_mul hUinv_j hUj2_norm (norm_nonneg _) (by positivity)
      _ ≤ (2 * α) ^ j * (2 * α) ^ (j + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ one_le_two (Nat.le_succ j)) (by positivity)
      _ = (2 * α) ^ (2 * j + 1) := by rw [← pow_add]; congr 1; omega
      _ ≤ (2 * α) ^ (2 * t + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hMN_diff : ‖M_j - N_j‖ ≤ 2 * (2 * α) ^ (3 * t + 1 + E_exp) * δ := by
    have h1 := norm_inv_mul_sub_inv_mul_le hSj_ext hUj_ext hα_ge1 hjt hSinv_j hUinv_j hUj2_norm
      hdiff_j hdiff_j2 (by positivity) hδ_nn
    calc ‖M_j - N_j‖ ≤ 2 * (2 * α) ^ (3 * t + 1) * ((2 * α) ^ E_exp * δ) := h1
      _ = 2 * ((2 * α) ^ (3 * t + 1) * (2 * α) ^ E_exp) * δ := by ring
      _ = 2 * (2 * α) ^ (3 * t + 1 + E_exp) * δ := by rw [← pow_add]
  have htr_diff := abs_trace_sq_sub_one_sub_le M_j N_j
  have hsum_MN : ‖M_j‖ + ‖N_j‖ + 2 ≤ 4 * (2 * α) ^ (2 * t + 1) := by
    have hge1 : 1 ≤ (2 * α) ^ (2 * t + 1) := one_le_pow₀ (by linarith)
    linarith
  calc |(((M_j - 1) ^ 2).trace).re - (((N_j - 1) ^ 2).trace).re|
      ≤ Fintype.card n * (‖M_j‖ + ‖N_j‖ + 2) * ‖M_j - N_j‖ := htr_diff
    _ ≤ Fintype.card n * (4 * (2 * α) ^ (2 * t + 1)) *
          (2 * (2 * α) ^ (3 * t + 1 + E_exp) * δ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsum_MN (Nat.cast_nonneg _)) hMN_diff
          (norm_nonneg _) (by positivity)
    _ = 8 * Fintype.card n * (2 * α) ^ (5 * t + 2 + E_exp) * δ := by
        have hexp : (2 * α) ^ (2 * t + 1) * (2 * α) ^ (3 * t + 1 + E_exp) =
            (2 * α) ^ (5 * t + 2 + E_exp) := by rw [← pow_add]; congr 1; omega
        calc Fintype.card n * (4 * (2 * α) ^ (2 * t + 1)) *
              (2 * (2 * α) ^ (3 * t + 1 + E_exp) * δ)
            = 8 * Fintype.card n *
                ((2 * α) ^ (2 * t + 1) * (2 * α) ^ (3 * t + 1 + E_exp)) * δ := by ring
          _ = _ := by rw [hexp]

/-- Truncation error bound `|dsDist (iterNormalizeKraus j A) - perturbedDsDist A Δ j| ≤
1 / (12 * card n)` whenever `2 ≤ t` and `δ ≤ 1 / (96 * (card n)^2 * (2 * α) ^ (10 * t^2))`. -/
theorem HasKrausSpectralEnvelope.abs_dsDist_sub_perturbedDsDist_le [Nonempty n]
    {A : ι → Matrix n n ℂ} {α : ℝ} (henv : HasKrausSpectralEnvelope A α)
    {Δ : ℕ → Matrix n n ℂ} (hΔ_herm : ∀ k, (Δ k).IsHermitian)
    {t : ℕ} (ht2 : 2 ≤ t) {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (hδ_small : δ ≤ 1 / (96 * (Fintype.card n : ℝ) ^ 2 * (2 * α) ^ (10 * t ^ 2)))
    (hΔ_le : ∀ k, 1 ≤ k → k ≤ t → ‖Δ k‖ ≤ δ)
    {j : ℕ} (hj1 : 1 ≤ j) (hjt : j ≤ t) :
    |dsDist (iterNormalizeKraus j A) - perturbedDsDist A Δ j| ≤
      1 / (12 * (Fintype.card n : ℝ)) := by
  have hα_ge1 : 1 ≤ α := (hasKrausSpectralEnvelope_def A α).mp henv |>.1
  have hN_ge1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos (α := n)
  have hexp_le : 5 * t + 2 + (2 * t + 1) * (t + 1) ≤ 10 * t ^ 2 := by nlinarith
  have hδ_le_t1 : δ ≤ ((2 * α) ^ (t + 1))⁻¹ := by
    refine hδ_small.trans ?_
    rw [one_div]
    refine inv_anti₀ (by positivity) ?_
    have hpow : (2 * α) ^ (t + 1) ≤ (2 * α) ^ (10 * t ^ 2) :=
      pow_le_pow_right₀ (by linarith) (by nlinarith)
    have h96 : (1 : ℝ) ≤ 96 * (Fintype.card n : ℝ) ^ 2 := by nlinarith
    calc (2 * α) ^ (t + 1) = 1 * (2 * α) ^ (t + 1) := (one_mul _).symm
      _ ≤ (96 * (Fintype.card n : ℝ) ^ 2) * (2 * α) ^ (10 * t ^ 2) :=
          mul_le_mul h96 hpow (by positivity) (by positivity)
  have hmain := henv.abs_dsDist_sub_perturbedDsDist_le_mul hΔ_herm hδ_nn hδ_le_t1 hΔ_le hj1 hjt
  refine hmain.trans ?_
  have hpow_le : (2 * α) ^ (5 * t + 2 + (2 * t + 1) * (t + 1)) ≤ (2 * α) ^ (10 * t ^ 2) :=
    pow_le_pow_right₀ (by linarith) hexp_le
  calc 8 * (Fintype.card n : ℝ) * (2 * α) ^ (5 * t + 2 + (2 * t + 1) * (t + 1)) * δ
      ≤ 8 * (Fintype.card n : ℝ) * (2 * α) ^ (10 * t ^ 2) *
          (1 / (96 * (Fintype.card n : ℝ) ^ 2 * (2 * α) ^ (10 * t ^ 2))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hδ_small
          hδ_nn (by positivity)
    _ = 1 / (12 * (Fintype.card n : ℝ)) := by
        have hN_ne : (Fintype.card n : ℝ) ≠ 0 := by positivity
        have h2a_ne : ((2 * α) ^ (10 * t ^ 2) : ℝ) ≠ 0 := by positivity
        field_simp [hN_ne, h2a_ne]
        ring

/-- Base value `scalingMatrixExt A 0 = 1`. -/
@[simp]
theorem scalingMatrixExt_zero (A : ι → Matrix n n ℂ) :
    scalingMatrixExt A 0 = 1 := rfl

/-- Base value `scalingMatrixExt A 1 = 1`. -/
@[simp]
theorem scalingMatrixExt_one (A : ι → Matrix n n ℂ) :
    scalingMatrixExt A 1 = 1 := rfl

/-- Base value `perturbedScalingExt A Δ 0 = 1`. -/
@[simp]
theorem perturbedScalingExt_zero (A : ι → Matrix n n ℂ) (Δ : ℕ → Matrix n n ℂ) :
    perturbedScalingExt A Δ 0 = 1 := rfl

/-- Base value `perturbedScalingExt A Δ 1 = 1`. -/
@[simp]
theorem perturbedScalingExt_one (A : ι → Matrix n n ℂ) (Δ : ℕ → Matrix n n ℂ) :
    perturbedScalingExt A Δ 1 = 1 := rfl

end Matrix
