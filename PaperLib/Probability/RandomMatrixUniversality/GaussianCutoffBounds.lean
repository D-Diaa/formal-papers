module

public import PaperLib.Probability.RandomMatrixUniversality.GaussianCutoff

/-!
# Exterior Cutoff Variance Bounds and Individual-Row Stein Identity

Using the smooth trace-moment cutoff `specCutoff` and master cutoff-Poincaré bound from
`GaussianCutoff`, this file proves:

* `integral_specCutoff_resolvent_pow_apply_eq_zero_of_ne`: sign-flip vanishing of off-diagonal
  expectations `E[χ ((A - z • 1)⁻¹ ^ m)_{uv}] = 0` for `u ≠ v`;
* `variance_specCutoff_resolventTrace_add_le`: cutoff variance bound `O(N⁻² δ⁻⁴)` for the
  perturbed normalized resolvent trace `N⁻¹ Tr((A + B - z • 1)⁻¹)`;
* `variance_specCutoff_resolvent_apply_le`: cutoff variance bound `O(N⁻¹ δ⁻⁴)` for each
  entrywise resolvent `(A - z • 1)⁻¹ u v`;
* `variance_specCutoff_trace_resolvent_sq_mul_le` and
  `integral_specCutoff_trace_resolvent_sq_mul_eq_zero_of_diag_zero`: cutoff variance bound
  `O(N⁻² δ⁻⁶)` and zero-diagonal expectation vanishing for `N⁻¹ Tr((A - z • 1)⁻² B)`;
* `norm_individual_row_stein_ibp_le`: individual-row complex Stein integration by parts identity
  with explicit cutoff boundary error bound.
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ComplexConjugate
open Filter MeasureTheory Metric Set

namespace ProbabilityTheory

section ExteriorCutoffBounds

/-- Real normed-algebra structure on complex matrices via the L2 operator norm. -/
private local instance matrixComplexNormedAlgebraRealBounds (n : Type*) [Fintype n]
    [DecidableEq n] : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

/-- Sign-flip vanishing of off-diagonal entries of cutoff resolvent powers `(A - z • 1)⁻¹ ^ m`. -/
theorem integral_specCutoff_resolvent_pow_apply_eq_zero_of_ne {N : ℕ}
    (a : Fin N → Fin N → ℝ) (k : ℕ) (L : ℝ) (z : ℂ) (m : ℕ) (hm : 0 < m)
    {u v : Fin N} (huv : u ≠ v) :
    ∫ g, (specCutoff a k L g : ℂ) * ((gaussianProfileMatrix a g - z • 1)⁻¹ ^ m) u v
      ∂gaussianMatrixMeasure N = 0 := by
  let s : Fin N → ℝ := Function.update (fun _ ↦ 1) u (-1)
  have hs : ∀ i, s i = 1 ∨ s i = -1 := fun i ↦ by
    by_cases hi : i = u
    · subst hi; exact .inr (by simp [s])
    · exact .inl (by simp [s, hi])
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun i ↦ (s i : ℂ))
  have hD2 : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; rcases hs i with h1 | h1 <;> simp [h1]
    · rfl
  have hD_inv : D⁻¹ = D := Matrix.inv_eq_right_inv hD2
  have hinv_s : ∀ i, s i * s i = 1 := fun i ↦ by rcases hs i with h | h <;> simp [h]
  let φ : (Fin N × Fin N → ℝ) ≃ᵐ (Fin N × Fin N → ℝ) :=
    { toFun := fun g p ↦ s p.1 * s p.2 * g p
      invFun := fun g p ↦ s p.1 * s p.2 * g p
      left_inv := fun g ↦ by
        ext p; dsimp only
        calc s p.1 * s p.2 * (s p.1 * s p.2 * g p)
            = (s p.1 * s p.1) * (s p.2 * s p.2) * g p := by ring
          _ = g p := by rw [hinv_s, hinv_s]; ring
      right_inv := fun g ↦ by
        ext p; dsimp only
        calc s p.1 * s p.2 * (s p.1 * s p.2 * g p)
            = (s p.1 * s p.1) * (s p.2 * s p.2) * g p := by ring
          _ = g p := by rw [hinv_s, hinv_s]; ring
      measurable_toFun := (continuous_pi fun p ↦
        continuous_const.mul (continuous_apply p)).measurable
      measurable_invFun := (continuous_pi fun p ↦
        continuous_const.mul (continuous_apply p)).measurable }
  have hmp : MeasurePreserving φ (gaussianMatrixMeasure N) (gaussianMatrixMeasure N) :=
    measurePreserving_signFlip_gaussianMatrixMeasure s hs
  let F : (Fin N × Fin N → ℝ) → ℂ :=
    fun g ↦ (specCutoff a k L g : ℂ) * ((gaussianProfileMatrix a g - z • 1)⁻¹ ^ m) u v
  have hflip (g : Fin N × Fin N → ℝ) : F (φ g) = -F g := by
    dsimp only [F]
    have hφg : φ g = fun p ↦ s p.1 * s p.2 * g p := rfl
    rw [hφg, specCutoff_signFlip a k L s hs g, gaussianProfileMatrix_signFlip a s g]
    have hsub : D * gaussianProfileMatrix a g * D - z • 1 =
        D * (gaussianProfileMatrix a g - z • 1) * D := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hD2]
    have hinv : (D * (gaussianProfileMatrix a g - z • 1) * D)⁻¹ =
        D * (gaussianProfileMatrix a g - z • 1)⁻¹ * D := by
      have h1 := Matrix.mul_inv_rev (D * (gaussianProfileMatrix a g - z • 1)) D
      have h2 := Matrix.mul_inv_rev D (gaussianProfileMatrix a g - z • 1)
      rw [h1, h2, hD_inv, Matrix.mul_assoc]
    have hpow : ∀ r : ℕ, 0 < r →
        (D * (gaussianProfileMatrix a g - z • 1)⁻¹ * D) ^ r =
          D * (gaussianProfileMatrix a g - z • 1)⁻¹ ^ r * D := by
      intro r hr
      induction r with
      | zero => omega
      | succ r ih =>
        cases r with
        | zero => simp
        | succ r =>
          rw [pow_succ, ih (Nat.succ_pos r)]
          have hassoc : (D * (gaussianProfileMatrix a g - z • 1)⁻¹ ^ (r + 1) * D) *
              (D * (gaussianProfileMatrix a g - z • 1)⁻¹ * D) =
              D * ((gaussianProfileMatrix a g - z • 1)⁻¹ ^ (r + 1) * (D * D) *
                (gaussianProfileMatrix a g - z • 1)⁻¹) * D := by
            simp only [Matrix.mul_assoc]
          rw [hassoc, hD2, Matrix.mul_one, ← pow_succ]
    rw [hsub, hinv, hpow m hm]
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hsu : s u = -1 := by simp [s]
    have hsv : s v = 1 := by simp [s, huv.symm]
    rw [hsu, hsv]; push_cast; ring
  have heq : ∫ g, F g ∂gaussianMatrixMeasure N =
      ∫ g, F (φ g) ∂gaussianMatrixMeasure N := (hmp.integral_comp' F).symm
  have hneg : ∫ g, F g ∂gaussianMatrixMeasure N = -(∫ g, F g ∂gaussianMatrixMeasure N) := by
    calc ∫ g, F g ∂gaussianMatrixMeasure N
        = ∫ g, F (φ g) ∂gaussianMatrixMeasure N := heq
      _ = ∫ g, -F g ∂gaussianMatrixMeasure N := by simp_rw [hflip]
      _ = -(∫ g, F g ∂gaussianMatrixMeasure N) := integral_neg F
  have h2 : (2 : ℂ) * ∫ g, F g ∂gaussianMatrixMeasure N = 0 := by
    calc (2 : ℂ) * ∫ g, F g ∂gaussianMatrixMeasure N
        = ∫ g, F g ∂gaussianMatrixMeasure N + ∫ g, F g ∂gaussianMatrixMeasure N := by ring
      _ = 0 := by nth_rw 2 [hneg]; ring
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Cutoff Poincaré variance bound for the perturbed normalized resolvent trace
`N⁻¹ Tr((A(g) + B - z • 1)⁻¹)`. -/
theorem variance_specCutoff_resolventTrace_add_le {N : ℕ} (hN : 0 < N)
    {a : Fin N → Fin N → ℝ} {c₂ : ℝ} (hsym : ∀ u v, a u v = a v u)
    (hnn : ∀ u v, 0 ≤ a u v) (hmax : ∀ i j, a i j ≤ c₂ / (N : ℝ)) (hc₂ : 0 ≤ c₂)
    {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian) {M_B : ℝ} (hBM : ‖B‖ ≤ M_B)
    {k : ℕ} (hk : 0 < k) {R₀ R₂ R₃ δ : ℝ} (hR₂ : 0 < R₂) (hR₂₃ : R₂ < R₃) (hδ : 0 < δ)
    (hNR₀ : (N : ℝ) * R₀ ^ (2 * k) ≤ R₂ ^ (2 * k) / 2)
    {z : ℂ} (hz : ∀ x ∈ Icc (-(R₃ + M_B)) (R₃ + M_B), δ ≤ ‖(x : ℂ) - z‖) :
    let χ := specCutoff a k (R₂ ^ (2 * k))
    let F := fun g ↦ ((N : ℂ)⁻¹) * (gaussianProfileMatrix a g + B - z • 1)⁻¹.trace
    ContDiff ℝ 1 (fun g ↦ (χ g : ℂ) * F g) ∧
    (∀ g, ‖(χ g : ℂ) * F g‖ ≤ δ⁻¹) ∧
    (∫ g, ‖(χ g : ℂ) * F g - ∫ h, (χ h : ℂ) * F h ∂gaussianMatrixMeasure N‖ ^ 2
        ∂gaussianMatrixMeasure N ≤
      4 * c₂ / ((N : ℝ) ^ 2 * δ ^ 4) +
        (144 * (k : ℝ) ^ 2 * c₂ * δ⁻¹ ^ 2 / R₂ ^ 2) *
          (gaussianMatrixMeasure N {g | R₀ < ‖gaussianProfileMatrix a g‖}).toReal) := by
  intro χ F
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hH_bd (g : Fin N × Fin N → ℝ) (hg : ‖gaussianProfileMatrix a g‖ < R₃) :
      (gaussianProfileMatrix a g + B).IsHermitian ∧
      ‖gaussianProfileMatrix a g + B‖ ≤ R₃ + M_B :=
    ⟨(isHermitian_gaussianProfileMatrix a g).add hB,
      (norm_add_le _ _).trans (add_le_add hg.le hBM)⟩
  have hmain := variance_specCutoff_mul_le hsym hnn hmax hc₂ hk hR₂ hR₂₃
    (inv_nonneg.mpr hδ.le) (by positivity) hNR₀ (F := F) (M_F := δ⁻¹)
    (G_F := 2 * c₂ / ((N : ℝ) ^ 2 * δ ^ 4))
    (fun g hg ↦ by
      have ⟨hH, hHle⟩ := hH_bd g hg
      have hu := isUnit_sub_smul_one_of_forall_Icc hH hδ hHle hz
      have htr : ContDiffAt ℝ 1 (fun h ↦ (gaussianProfileMatrix a h + B - z • 1)⁻¹.trace) g :=
        (Matrix.traceLinearMap (Fin N) ℝ ℂ).toContinuousLinearMap.contDiff.contDiffAt.comp g
          (contDiffAt_resolvent_gaussianProfileMatrix a B z hu)
      exact contDiffAt_const.mul htr)
    (fun g hg ↦ by
      have ⟨hH, hHle⟩ := hH_bd g hg
      have hR : ‖(gaussianProfileMatrix a g + B - z • 1)⁻¹‖ ≤ δ⁻¹ :=
        l2_opNorm_inv_sub_smul_one_le_of_forall_Icc hH hδ hHle hz
      dsimp only [F]
      calc ‖(N : ℂ)⁻¹ * (gaussianProfileMatrix a g + B - z • 1)⁻¹.trace‖
          = (N : ℝ)⁻¹ * ‖(gaussianProfileMatrix a g + B - z • 1)⁻¹.trace‖ := by
            rw [norm_mul, norm_inv, Complex.norm_natCast]
        _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ‖(gaussianProfileMatrix a g + B - z • 1)⁻¹‖) := by
            gcongr
            have htr := Matrix.norm_trace_le_card_mul_l2_opNorm
              (gaussianProfileMatrix a g + B - z • 1)⁻¹
            rwa [Fintype.card_fin] at htr
        _ = ‖(gaussianProfileMatrix a g + B - z • 1)⁻¹‖ := by field_simp [hNpos.ne']
        _ ≤ δ⁻¹ := hR)
    (fun g hg ↦ by
      have ⟨hH, hHle⟩ := hH_bd g hg
      have hu := isUnit_sub_smul_one_of_forall_Icc hH hδ hHle hz
      have hR : ‖(gaussianProfileMatrix a g + B - z • 1)⁻¹‖ ≤ δ⁻¹ :=
        l2_opNorm_inv_sub_smul_one_le_of_forall_Icc hH hδ hHle hz
      set R := (gaussianProfileMatrix a g + B - z • 1)⁻¹
      have hdp (p : Fin N × Fin N) :
          deriv (fun s ↦ F (Function.update g p s)) (g p) =
            -((N : ℂ)⁻¹) * (profileBasis a p * (R * R)).trace := by
        have hd1 := (Matrix.traceLinearMap (Fin N) ℝ ℂ).toContinuousLinearMap.hasFDerivAt
          |>.comp_hasDerivAt (g p) (hasDerivAt_resolvent_gaussianProfileMatrix_update a B z hu p)
        have hd2 := hd1.const_mul ((N : ℂ)⁻¹)
        have hval : deriv (fun s ↦ F (Function.update g p s)) (g p) =
            (N : ℂ)⁻¹ * (-(R * profileBasis a p * R)).trace := by
          simpa [F, Function.comp_def, R] using hd2.deriv
        have hcyc : (R * profileBasis a p * R).trace = (profileBasis a p * (R * R)).trace := by
          rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle, Matrix.mul_assoc]
        rw [hval, Matrix.trace_neg, hcyc]; ring
      simp_rw [hdp, norm_mul, norm_neg, norm_inv, Complex.norm_natCast, mul_pow,
        ← Finset.mul_sum]
      calc ((N : ℝ)⁻¹) ^ 2 * ∑ p : Fin N × Fin N, ‖(profileBasis a p * (R * R)).trace‖ ^ 2
          ≤ ((N : ℝ)⁻¹) ^ 2 * ((2 * c₂ / (N : ℝ)) *
              ∑ i : Fin N, ∑ j : Fin N, ‖(R * R) i j‖ ^ 2) := by
            gcongr; exact sum_normSq_trace_mul_profileBasis_le hsym hnn hmax (R * R)
        _ ≤ ((N : ℝ)⁻¹) ^ 2 * ((2 * c₂ / (N : ℝ)) * ((N : ℝ) * ‖R * R‖ ^ 2)) := by
            gcongr; exact sum_normSq_le_card_mul_opNorm_sq (R * R)
        _ ≤ ((N : ℝ)⁻¹) ^ 2 * ((2 * c₂ / (N : ℝ)) * ((N : ℝ) * (δ⁻¹ ^ 2) ^ 2)) := by
            gcongr
            exact (norm_mul_le R R).trans (by
              calc ‖R‖ * ‖R‖ ≤ δ⁻¹ * δ⁻¹ :=
                    mul_le_mul hR hR (norm_nonneg _) (inv_nonneg.mpr hδ.le)
                _ = δ⁻¹ ^ 2 := (sq _).symm)
        _ = 2 * c₂ / ((N : ℝ) ^ 2 * δ ^ 4) := by field_simp [hNpos.ne', hδ.ne'])
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.trans_eq (by ring)⟩

/-- Helper gradient bound for a single resolvent entry `(A(g) - z • 1)⁻¹ u v`. -/
private lemma sum_sq_deriv_resolvent_apply_le {N : ℕ} (hN : 0 < N)
    {a : Fin N → Fin N → ℝ} {c₂ : ℝ} (hsym : ∀ u v, a u v = a v u)
    (hnn : ∀ u v, 0 ≤ a u v) (hmax : ∀ i j, a i j ≤ c₂ / (N : ℝ)) (hc₂ : 0 ≤ c₂)
    {R₃ δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : ∀ x ∈ Icc (-R₃) R₃, δ ≤ ‖(x : ℂ) - z‖)
    (u v : Fin N) {g : Fin N × Fin N → ℝ} (hg : ‖gaussianProfileMatrix a g‖ < R₃) :
    ∑ p : Fin N × Fin N,
        ‖deriv (fun s ↦ (gaussianProfileMatrix a (Function.update g p s) - z • 1)⁻¹ u v)
          (g p)‖ ^ 2 ≤
      2 * c₂ / ((N : ℝ) * δ ^ 4) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hu := isUnit_sub_smul_one_of_forall_Icc (isHermitian_gaussianProfileMatrix a g) hδ hg.le hz
  have hR : ‖(gaussianProfileMatrix a g - z • 1)⁻¹‖ ≤ δ⁻¹ :=
    l2_opNorm_inv_sub_smul_one_le_of_forall_Icc (isHermitian_gaussianProfileMatrix a g) hδ hg.le hz
  set R := (gaussianProfileMatrix a g - z • 1)⁻¹
  let M : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ R i v * R u j
  have hdp (p : Fin N × Fin N) :
      deriv (fun s ↦ (gaussianProfileMatrix a (Function.update g p s) - z • 1)⁻¹ u v) (g p) =
        -(profileBasis a p * M).trace := by
    have hd1 := (Matrix.entryLinearMap ℝ ℂ u v).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      (g p) (by simpa only [add_zero] using
        hasDerivAt_resolvent_gaussianProfileMatrix_update a 0 z (by simpa using hu) p)
    have hval : deriv (fun s ↦
        (gaussianProfileMatrix a (Function.update g p s) - z • 1)⁻¹ u v) (g p) =
        -(R * profileBasis a p * R) u v := by
      simpa [Function.comp_def, R] using hd1.deriv
    rw [hval]; congr 1
    simp only [M, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hMfrob : ∑ i : Fin N, ∑ j : Fin N, ‖M i j‖ ^ 2 ≤ ‖R‖ ^ 4 := by
    have hsplit : ∑ i : Fin N, ∑ j : Fin N, ‖M i j‖ ^ 2 =
        (∑ i : Fin N, ‖R i v‖ ^ 2) * (∑ j : Fin N, ‖R u j‖ ^ 2) := by
      simp only [M, Matrix.of_apply, norm_mul, mul_pow, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsplit]
    calc (∑ i : Fin N, ‖R i v‖ ^ 2) * (∑ j : Fin N, ‖R u j‖ ^ 2)
        ≤ ‖R‖ ^ 2 * ‖R‖ ^ 2 :=
          mul_le_mul (sum_normSq_col_le_opNorm_sq R v) (sum_normSq_row_le_opNorm_sq R u)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
      _ = ‖R‖ ^ 4 := by ring
  simp_rw [hdp, norm_neg]
  calc ∑ p : Fin N × Fin N, ‖(profileBasis a p * M).trace‖ ^ 2
      ≤ (2 * c₂ / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, ‖M i j‖ ^ 2 :=
        sum_normSq_trace_mul_profileBasis_le hsym hnn hmax M
    _ ≤ (2 * c₂ / (N : ℝ)) * ‖R‖ ^ 4 := by gcongr
    _ ≤ (2 * c₂ / (N : ℝ)) * (δ⁻¹) ^ 4 := by gcongr
    _ = 2 * c₂ / ((N : ℝ) * δ ^ 4) := by field_simp [hNpos.ne', hδ.ne']

/-- Cutoff Poincaré variance bound for an individual resolvent entry `(A(g) - z • 1)⁻¹ u v`. -/
theorem variance_specCutoff_resolvent_apply_le {N : ℕ} (hN : 0 < N)
    {a : Fin N → Fin N → ℝ} {c₂ : ℝ} (hsym : ∀ u v, a u v = a v u)
    (hnn : ∀ u v, 0 ≤ a u v) (hmax : ∀ i j, a i j ≤ c₂ / (N : ℝ)) (hc₂ : 0 ≤ c₂)
    {k : ℕ} (hk : 0 < k) {R₀ R₂ R₃ δ : ℝ} (hR₂ : 0 < R₂) (hR₂₃ : R₂ < R₃) (hδ : 0 < δ)
    (hNR₀ : (N : ℝ) * R₀ ^ (2 * k) ≤ R₂ ^ (2 * k) / 2)
    {z : ℂ} (hz : ∀ x ∈ Icc (-R₃) R₃, δ ≤ ‖(x : ℂ) - z‖) (u v : Fin N) :
    let χ := specCutoff a k (R₂ ^ (2 * k))
    let F := fun g ↦ (gaussianProfileMatrix a g - z • 1)⁻¹ u v
    ContDiff ℝ 1 (fun g ↦ (χ g : ℂ) * F g) ∧
    (∀ g, ‖(χ g : ℂ) * F g‖ ≤ δ⁻¹) ∧
    (∫ g, ‖(χ g : ℂ) * F g - ∫ h, (χ h : ℂ) * F h ∂gaussianMatrixMeasure N‖ ^ 2
        ∂gaussianMatrixMeasure N ≤
      4 * c₂ / ((N : ℝ) * δ ^ 4) +
        (144 * (k : ℝ) ^ 2 * c₂ * δ⁻¹ ^ 2 / R₂ ^ 2) *
          (gaussianMatrixMeasure N {g | R₀ < ‖gaussianProfileMatrix a g‖}).toReal) := by
  intro χ F
  have hmain := variance_specCutoff_mul_le hsym hnn hmax hc₂ hk hR₂ hR₂₃
    (inv_nonneg.mpr hδ.le) (by positivity) hNR₀ (F := F) (M_F := δ⁻¹)
    (G_F := 2 * c₂ / ((N : ℝ) * δ ^ 4))
    (fun g hg ↦ by
      have hu :=
        isUnit_sub_smul_one_of_forall_Icc (isHermitian_gaussianProfileMatrix a g) hδ hg.le hz
      have hcdR : ContDiffAt ℝ 1 (fun h ↦ (gaussianProfileMatrix a h - z • 1)⁻¹) g := by
        simpa only [add_zero] using
          contDiffAt_resolvent_gaussianProfileMatrix a 0 z (by simpa using hu)
      exact (Matrix.entryLinearMap ℝ ℂ u v).toContinuousLinearMap.contDiff.contDiffAt.comp g hcdR)
    (fun g hg ↦ (Matrix.norm_apply_le_l2_opNorm _ u v).trans
      (l2_opNorm_inv_sub_smul_one_le_of_forall_Icc (isHermitian_gaussianProfileMatrix a g) hδ
        hg.le hz))
    (fun g hg ↦ sum_sq_deriv_resolvent_apply_le hN hsym hnn hmax hc₂ hδ hz u v hg)
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.trans_eq (by ring)⟩

/-- Cutoff Poincaré variance bound for the bilinear quadratic trace `N⁻¹ Tr((A - z • 1)⁻² B)`. -/
theorem variance_specCutoff_trace_resolvent_sq_mul_le {N : ℕ} (hN : 0 < N)
    {a : Fin N → Fin N → ℝ} {c₂ : ℝ} (hsym : ∀ u v, a u v = a v u)
    (hnn : ∀ u v, 0 ≤ a u v) (hmax : ∀ i j, a i j ≤ c₂ / (N : ℝ)) (hc₂ : 0 ≤ c₂)
    (B : Matrix (Fin N) (Fin N) ℂ) {M_B : ℝ} (hBM : ‖B‖ ≤ M_B) (hMB0 : 0 ≤ M_B)
    {k : ℕ} (hk : 0 < k) {R₀ R₂ R₃ δ : ℝ} (hR₂ : 0 < R₂) (hR₂₃ : R₂ < R₃) (hδ : 0 < δ)
    (hNR₀ : (N : ℝ) * R₀ ^ (2 * k) ≤ R₂ ^ (2 * k) / 2)
    {z : ℂ} (hz : ∀ x ∈ Icc (-R₃) R₃, δ ≤ ‖(x : ℂ) - z‖) :
    let χ := specCutoff a k (R₂ ^ (2 * k))
    let F := fun g ↦ ((N : ℂ)⁻¹) * (((gaussianProfileMatrix a g - z • 1)⁻¹ ^ 2) * B).trace
    ContDiff ℝ 1 (fun g ↦ (χ g : ℂ) * F g) ∧
    (∀ g, ‖(χ g : ℂ) * F g‖ ≤ M_B * δ⁻¹ ^ 2) ∧
    (∫ g, ‖(χ g : ℂ) * F g - ∫ h, (χ h : ℂ) * F h ∂gaussianMatrixMeasure N‖ ^ 2
        ∂gaussianMatrixMeasure N ≤
      16 * c₂ * M_B ^ 2 / ((N : ℝ) ^ 2 * δ ^ 6) +
        (144 * (k : ℝ) ^ 2 * c₂ * (M_B * δ⁻¹ ^ 2) ^ 2 / R₂ ^ 2) *
          (gaussianMatrixMeasure N {g | R₀ < ‖gaussianProfileMatrix a g‖}).toReal) := by
  intro χ F
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmain := variance_specCutoff_mul_le hsym hnn hmax hc₂ hk hR₂ hR₂₃
    (by positivity) (by positivity) hNR₀ (F := F) (M_F := M_B * δ⁻¹ ^ 2)
    (G_F := 8 * c₂ * M_B ^ 2 / ((N : ℝ) ^ 2 * δ ^ 6))
    (fun g hg ↦ by
      have hu := isUnit_sub_smul_one_of_forall_Icc
        (isHermitian_gaussianProfileMatrix a g) hδ hg.le hz
      have hcdR : ContDiffAt ℝ 1 (fun h ↦ (gaussianProfileMatrix a h - z • 1)⁻¹) g := by
        simpa only [add_zero] using
          contDiffAt_resolvent_gaussianProfileMatrix a 0 z (by simpa using hu)
      have hsq : ContDiffAt ℝ 1 (fun h ↦ ((gaussianProfileMatrix a h - z • 1)⁻¹ ^ 2) * B) g :=
        (hcdR.pow 2).mul contDiffAt_const
      exact contDiffAt_const.mul
        ((Matrix.traceLinearMap (Fin N) ℝ ℂ).toContinuousLinearMap.contDiff.contDiffAt.comp g hsq))
    (fun g hg ↦ by
      have hR : ‖(gaussianProfileMatrix a g - z • 1)⁻¹‖ ≤ δ⁻¹ :=
        l2_opNorm_inv_sub_smul_one_le_of_forall_Icc (isHermitian_gaussianProfileMatrix a g) hδ
          hg.le hz
      dsimp only [F]
      have hnorm : ‖((gaussianProfileMatrix a g - z • 1)⁻¹ ^ 2) * B‖ ≤ M_B * δ⁻¹ ^ 2 := by
        calc ‖((gaussianProfileMatrix a g - z • 1)⁻¹ ^ 2) * B‖
            ≤ ‖(gaussianProfileMatrix a g - z • 1)⁻¹ ^ 2‖ * ‖B‖ := norm_mul_le _ _
          _ ≤ ‖(gaussianProfileMatrix a g - z • 1)⁻¹‖ ^ 2 * M_B :=
              mul_le_mul (norm_pow_le' _ two_pos) hBM (norm_nonneg _)
                (pow_nonneg (norm_nonneg _) 2)
          _ ≤ δ⁻¹ ^ 2 * M_B := by gcongr
          _ = M_B * δ⁻¹ ^ 2 := mul_comm _ _
      calc ‖(N : ℂ)⁻¹ * (((gaussianProfileMatrix a g - z • 1)⁻¹ ^ 2) * B).trace‖
          = (N : ℝ)⁻¹ * ‖(((gaussianProfileMatrix a g - z • 1)⁻¹ ^ 2) * B).trace‖ := by
            rw [norm_mul, norm_inv, Complex.norm_natCast]
        _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ‖((gaussianProfileMatrix a g - z • 1)⁻¹ ^ 2) * B‖) := by
            gcongr
            have htr := Matrix.norm_trace_le_card_mul_l2_opNorm
              (((gaussianProfileMatrix a g - z • 1)⁻¹ ^ 2) * B)
            rwa [Fintype.card_fin] at htr
        _ = ‖((gaussianProfileMatrix a g - z • 1)⁻¹ ^ 2) * B‖ := by field_simp [hNpos.ne']
        _ ≤ M_B * δ⁻¹ ^ 2 := hnorm)
    (fun g hg ↦ by
      have hu := isUnit_sub_smul_one_of_forall_Icc
        (isHermitian_gaussianProfileMatrix a g) hδ hg.le hz
      have hR : ‖(gaussianProfileMatrix a g - z • 1)⁻¹‖ ≤ δ⁻¹ :=
        l2_opNorm_inv_sub_smul_one_le_of_forall_Icc (isHermitian_gaussianProfileMatrix a g) hδ
          hg.le hz
      set R := (gaussianProfileMatrix a g - z • 1)⁻¹
      let M : Matrix (Fin N) (Fin N) ℂ := R * R * B * R + R * B * R * R
      have hdp (p : Fin N × Fin N) :
          deriv (fun s ↦ F (Function.update g p s)) (g p) =
            -((N : ℂ)⁻¹) * (profileBasis a p * M).trace := by
        have hdR :
            HasDerivAt (fun s : ℝ ↦ (gaussianProfileMatrix a (Function.update g p s) - z • 1)⁻¹)
              (-(R * profileBasis a p * R)) (g p) := by
          simpa only [add_zero, R] using
            hasDerivAt_resolvent_gaussianProfileMatrix_update a 0 z (by simpa using hu) p
        have hdSq :
            HasDerivAt (fun s : ℝ ↦ (gaussianProfileMatrix a (Function.update g p s) - z • 1)⁻¹ ^ 2)
              (-(R * profileBasis a p * R) * R + R * -(R * profileBasis a p * R)) (g p) := by
          have hm := hdR.fun_mul hdR
          simp only [Function.update_eq_self] at hm
          convert hm using 1; funext s; exact sq _
        have hdB := hdSq.mul_const B
        have hdTr :=
          (Matrix.traceLinearMap (Fin N) ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
            (g p) hdB
        have hval : deriv (fun s ↦ F (Function.update g p s)) (g p) =
            (N : ℂ)⁻¹ *
              ((-(R * profileBasis a p * R) * R + R * -(R * profileBasis a p * R)) * B).trace := by
          simpa [F, Function.comp_def] using (hdTr.const_mul ((N : ℂ)⁻¹)).deriv
        rw [hval]
        have htr_eq :
            ((-(R * profileBasis a p * R) * R + R * -(R * profileBasis a p * R)) * B).trace =
              -(profileBasis a p * M).trace := by
          rw [add_mul, Matrix.trace_add]
          have h1 : (-(R * profileBasis a p * R) * R * B).trace =
              -(profileBasis a p * (R * R * B * R)).trace := by
            rw [neg_mul, neg_mul, Matrix.trace_neg]
            congr 1
            have : R * profileBasis a p * R * R * B = R * (profileBasis a p * (R * R * B)) := by
              simp only [Matrix.mul_assoc]
            rw [this, Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
          have h2 : (R * -(R * profileBasis a p * R) * B).trace =
              -(profileBasis a p * (R * B * R * R)).trace := by
            rw [mul_neg, neg_mul, Matrix.trace_neg]
            congr 1
            have : R * (R * profileBasis a p * R) * B = (R * R) * (profileBasis a p * (R * B)) := by
              simp only [Matrix.mul_assoc]
            rw [this, Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
          rw [h1, h2, mul_add, Matrix.trace_add]; ring
        rw [htr_eq]; ring
      have hMnorm : ‖M‖ ≤ 2 * M_B * δ⁻¹ ^ 3 := by
        have h1 : ‖R * R * B * R‖ ≤ M_B * δ⁻¹ ^ 3 := by
          calc ‖R * R * B * R‖ ≤ ‖R * R * B‖ * ‖R‖ := norm_mul_le _ _
            _ ≤ (‖R * R‖ * ‖B‖) * ‖R‖ := by gcongr; exact norm_mul_le _ _
            _ ≤ ((‖R‖ * ‖R‖) * M_B) * δ⁻¹ := by gcongr; exact norm_mul_le _ _
            _ ≤ ((δ⁻¹ * δ⁻¹) * M_B) * δ⁻¹ := by gcongr
            _ = M_B * δ⁻¹ ^ 3 := by ring
        have h2 : ‖R * B * R * R‖ ≤ M_B * δ⁻¹ ^ 3 := by
          calc ‖R * B * R * R‖ ≤ ‖R * B * R‖ * ‖R‖ := norm_mul_le _ _
            _ ≤ (‖R * B‖ * ‖R‖) * ‖R‖ := by gcongr; exact norm_mul_le _ _
            _ ≤ ((‖R‖ * ‖B‖) * ‖R‖) * ‖R‖ := by gcongr; exact norm_mul_le _ _
            _ ≤ ((δ⁻¹ * M_B) * δ⁻¹) * δ⁻¹ := by gcongr
            _ = M_B * δ⁻¹ ^ 3 := by ring
        exact (norm_add_le _ _).trans (by linarith)
      simp_rw [hdp, norm_mul, norm_neg, norm_inv, Complex.norm_natCast, mul_pow, ← Finset.mul_sum]
      calc ((N : ℝ)⁻¹) ^ 2 * ∑ p : Fin N × Fin N, ‖(profileBasis a p * M).trace‖ ^ 2
          ≤ ((N : ℝ)⁻¹) ^ 2 * ((2 * c₂ / (N : ℝ)) *
              ∑ i : Fin N, ∑ j : Fin N, ‖M i j‖ ^ 2) := by
            gcongr; exact sum_normSq_trace_mul_profileBasis_le hsym hnn hmax M
        _ ≤ ((N : ℝ)⁻¹) ^ 2 * ((2 * c₂ / (N : ℝ)) * ((N : ℝ) * ‖M‖ ^ 2)) := by
            gcongr; exact sum_normSq_le_card_mul_opNorm_sq M
        _ ≤ ((N : ℝ)⁻¹) ^ 2 * ((2 * c₂ / (N : ℝ)) * ((N : ℝ) * (2 * M_B * δ⁻¹ ^ 3) ^ 2)) := by
            gcongr
        _ = 8 * c₂ * M_B ^ 2 / ((N : ℝ) ^ 2 * δ ^ 6) := by
            field_simp [hNpos.ne', hδ.ne']; ring)
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.trans_eq (by ring)⟩

/-- Sign-flip vanishing of `E[χ · N⁻¹ Tr((A - z • 1)⁻² B)]` for zero-diagonal `B`. -/
theorem integral_specCutoff_trace_resolvent_sq_mul_eq_zero_of_diag_zero {N : ℕ}
    (a : Fin N → Fin N → ℝ) (k : ℕ) (L : ℝ) (z : ℂ) (B : Matrix (Fin N) (Fin N) ℂ)
    (hdiag : ∀ u, B u u = 0)
    (hint : ∀ u v, Integrable (fun g ↦ (specCutoff a k L g : ℂ) *
      ((gaussianProfileMatrix a g - z • 1)⁻¹ ^ 2) u v) (gaussianMatrixMeasure N)) :
    ∫ g, (specCutoff a k L g : ℂ) *
      (((N : ℂ)⁻¹) * (((gaussianProfileMatrix a g - z • 1)⁻¹ ^ 2) * B).trace)
      ∂gaussianMatrixMeasure N = 0 := by
  have hrewrite : (fun g ↦ (specCutoff a k L g : ℂ) *
      (((N : ℂ)⁻¹) * (((gaussianProfileMatrix a g - z • 1)⁻¹ ^ 2) * B).trace)) =
      fun g ↦ (N : ℂ)⁻¹ * ∑ u : Fin N, ∑ v : Fin N,
        B v u * ((specCutoff a k L g : ℂ) *
          ((gaussianProfileMatrix a g - z • 1)⁻¹ ^ 2) u v) := by
    ext g; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hrewrite, integral_const_mul, integral_finsetSum Finset.univ (fun u _ ↦
    integrable_finsetSum Finset.univ fun v _ ↦ (hint u v).const_mul (B v u))]
  have hzero (u : Fin N) :
      ∫ g, ∑ v : Fin N, B v u * ((specCutoff a k L g : ℂ) *
        ((gaussianProfileMatrix a g - z • 1)⁻¹ ^ 2) u v) ∂gaussianMatrixMeasure N = 0 := by
    rw [integral_finsetSum Finset.univ fun v _ ↦ (hint u v).const_mul (B v u)]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [integral_const_mul]
    by_cases huv : u = v
    · subst huv; simp [hdiag u]
    · rw [integral_specCutoff_resolvent_pow_apply_eq_zero_of_ne a k L z 2 two_pos huv, mul_zero]
  rw [Finset.sum_eq_zero fun u _ ↦ hzero u, mul_zero]

/-- Integrability of coordinate partial derivatives of `χ(g) * (A(g) - z • 1)⁻¹ u v`. -/
private lemma integrable_deriv_specCutoff_mul_resolvent_apply {N : ℕ} (hN : 0 < N)
    {a : Fin N → Fin N → ℝ} {c₂ : ℝ} (hsym : ∀ u v, a u v = a v u)
    (hnn : ∀ u v, 0 ≤ a u v) (hmax : ∀ i j, a i j ≤ c₂ / (N : ℝ)) (hc₂ : 0 ≤ c₂)
    {k : ℕ} (hk : 0 < k) {R₀ R₂ R₃ δ : ℝ} (hR₂ : 0 < R₂) (hR₂₃ : R₂ < R₃) (hδ : 0 < δ)
    (hNR₀ : (N : ℝ) * R₀ ^ (2 * k) ≤ R₂ ^ (2 * k) / 2)
    {z : ℂ} (hz : ∀ x ∈ Icc (-R₃) R₃, δ ≤ ‖(x : ℂ) - z‖) (u v : Fin N) (p : Fin N × Fin N) :
    let χ := specCutoff a k (R₂ ^ (2 * k))
    Integrable (fun g ↦ deriv (fun s ↦
      (χ (Function.update g p s) : ℂ) *
        (gaussianProfileMatrix a (Function.update g p s) - z • 1)⁻¹ u v) (g p))
      (gaussianMatrixMeasure N) := by
  intro χ
  set L : ℝ := R₂ ^ (2 * k)
  have hL : 0 < L := pow_pos hR₂ (2 * k)
  have hT_cont : Continuous (fun g ↦ ((gaussianProfileMatrix a g ^ (2 * k)).trace).re) :=
    (contDiff_re_trace_pow a (2 * k)).continuous
  have hcd := (variance_specCutoff_resolvent_apply_le hN hsym hnn hmax hc₂ hk hR₂ hR₂₃ hδ hNR₀
    hz u v).1
  have hc_p : Continuous (fun g ↦ deriv (fun s ↦ (χ (Function.update g p s) : ℂ) *
      (gaussianProfileMatrix a (Function.update g p s) - z • 1)⁻¹ u v) (g p)) := by
    have heq : (fun g ↦ deriv (fun s ↦ (χ (Function.update g p s) : ℂ) *
        (gaussianProfileMatrix a (Function.update g p s) - z • 1)⁻¹ u v) (g p)) =
        fun g ↦ fderiv ℝ (fun h ↦ (χ h : ℂ) * (gaussianProfileMatrix a h - z • 1)⁻¹ u v)
          g (Pi.single p 1) := by
      ext g
      exact ((hcd.differentiable one_ne_zero g).hasFDerivAt.comp_hasDerivAt_of_eq (g p)
        (hasDerivAt_update_self g p) (Function.update_eq_self p g).symm).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single p 1)).continuous.comp
      (hcd.continuous_fderiv one_ne_zero)
  refine Integrable.of_bound hc_p.aestronglyMeasurable
    (Real.sqrt (2 * (2 * c₂ / ((N : ℝ) * δ ^ 4)) + 144 * (k : ℝ) ^ 2 * c₂ * δ⁻¹ ^ 2 / R₂ ^ 2))
    (Eventually.of_forall fun g ↦ ?_)
  by_cases hgt : L < ((gaussianProfileMatrix a g ^ (2 * k)).trace).re
  · have hopen : IsOpen {h | L < ((gaussianProfileMatrix a h ^ (2 * k)).trace).re} :=
      isOpen_lt continuous_const hT_cont
    have hcont_upd : Continuous (fun s ↦ Function.update g p s) :=
      continuous_pi fun q ↦ by
        by_cases hq : q = p
        · subst hq; simpa using continuous_id'
        · simpa [hq] using continuous_const
    have hev : (fun s ↦ (χ (Function.update g p s) : ℂ) *
        (gaussianProfileMatrix a (Function.update g p s) - z • 1)⁻¹ u v) =ᶠ[𝓝 (g p)]
        fun _ ↦ (0 : ℂ) := by
      filter_upwards [(hopen.preimage hcont_upd).mem_nhds
        (by simpa [Function.update_eq_self] using hgt)] with s hs
      have hz0 : χ (Function.update g p s) = 0 := specCutoff_eq_zero_of_le a k hL hs.le
      simp [hz0]
    rw [hev.deriv_eq, deriv_const, norm_zero]
    exact Real.sqrt_nonneg _
  · have hAlt : ‖gaussianProfileMatrix a g‖ < R₃ :=
      (le_of_pow_le_pow_left₀ (by omega) hR₂.le
        ((opNorm_pow_two_mul_le_re_trace (isHermitian_gaussianProfileMatrix a g) hk).trans
          (not_lt.mp hgt))).trans_lt hR₂₃
    have hu := isUnit_sub_smul_one_of_forall_Icc (isHermitian_gaussianProfileMatrix a g) hδ
      hAlt.le hz
    have hRb : ‖(gaussianProfileMatrix a g - z • 1)⁻¹‖ ≤ δ⁻¹ :=
      l2_opNorm_inv_sub_smul_one_le_of_forall_Icc (isHermitian_gaussianProfileMatrix a g) hδ
        hAlt.le hz
    have hupd := hasDerivAt_update_self g p
    have hχd : DifferentiableAt ℝ (fun s ↦ χ (Function.update g p s)) (g p) :=
      ((contDiff_specCutoff a k L).differentiable one_ne_zero _).comp (g p) hupd.differentiableAt
    have hRhas : HasDerivAt (fun s ↦ (gaussianProfileMatrix a (Function.update g p s) - z • 1)⁻¹)
        (-((gaussianProfileMatrix a g - z • 1)⁻¹ * profileBasis a p *
          (gaussianProfileMatrix a g - z • 1)⁻¹)) (g p) := by
      simpa only [add_zero] using
        hasDerivAt_resolvent_gaussianProfileMatrix_update a 0 z (by simpa using hu) p
    have hRd : DifferentiableAt ℝ
        (fun s ↦ (gaussianProfileMatrix a (Function.update g p s) - z • 1)⁻¹ u v) (g p) :=
      ((Matrix.entryLinearMap ℝ ℂ u v).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        (g p) hRhas).differentiableAt
    have hmul := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (g p) hχd.hasDerivAt).fun_mul
      hRd.hasDerivAt
    have heq : deriv (fun s ↦ (χ (Function.update g p s) : ℂ) *
        (gaussianProfileMatrix a (Function.update g p s) - z • 1)⁻¹ u v) (g p) =
        Complex.ofReal (deriv (fun s ↦ χ (Function.update g p s)) (g p)) *
          (gaussianProfileMatrix a g - z • 1)⁻¹ u v +
        Complex.ofReal (χ g) *
          deriv (fun s ↦
            (gaussianProfileMatrix a (Function.update g p s) - z • 1)⁻¹ u v) (g p) := by
      have hd := hmul.deriv
      simp only [Function.comp_def, Complex.ofRealCLM_apply, Function.update_eq_self] at hd
      exact hd
    have hdR_bd : ‖deriv (fun s ↦
        (gaussianProfileMatrix a (Function.update g p s) - z • 1)⁻¹ u v) (g p)‖ ^ 2 ≤
        2 * c₂ / ((N : ℝ) * δ ^ 4) :=
      (Finset.single_le_sum
        (f := fun q ↦ ‖deriv (fun s ↦
          (gaussianProfileMatrix a (Function.update g q s) - z • 1)⁻¹ u v) (g q)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)).trans
        (sum_sq_deriv_resolvent_apply_le hN hsym hnn hmax hc₂ hδ hz u v hAlt)
    have hdχ_bd : (deriv (fun s ↦ χ (Function.update g p s)) (g p)) ^ 2 ≤
        72 * (k : ℝ) ^ 2 * c₂ / R₂ ^ 2 := by
      have hnn_c : 0 ≤ 72 * (k : ℝ) ^ 2 * c₂ / R₂ ^ 2 := by positivity
      calc (deriv (fun s ↦ χ (Function.update g p s)) (g p)) ^ 2
          ≤ ∑ q : Fin N × Fin N, (deriv (fun s ↦ χ (Function.update g q s)) (g q)) ^ 2 :=
            Finset.single_le_sum
              (f := fun q ↦ (deriv (fun s ↦ χ (Function.update g q s)) (g q)) ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)
        _ ≤ (72 * (k : ℝ) ^ 2 * c₂ / R₂ ^ 2) *
              (if R₀ < ‖gaussianProfileMatrix a g‖ then (1 : ℝ) else 0) :=
            sum_sq_deriv_specCutoff_le hsym hnn hmax hc₂ hk hR₂ hNR₀ g
        _ ≤ 72 * (k : ℝ) ^ 2 * c₂ / R₂ ^ 2 := by split_ifs <;> linarith
    have htri : ‖deriv (fun s ↦ (χ (Function.update g p s) : ℂ) *
        (gaussianProfileMatrix a (Function.update g p s) - z • 1)⁻¹ u v) (g p)‖ ≤
        δ⁻¹ * |deriv (fun s ↦ χ (Function.update g p s)) (g p)| +
          ‖deriv (fun s ↦ (gaussianProfileMatrix a (Function.update g p s) - z • 1)⁻¹ u v)
            (g p)‖ := by
      rw [heq]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right ((Matrix.norm_apply_le_l2_opNorm _ u v).trans hRb)
          (abs_nonneg _)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (specCutoff_nonneg _ _ _ _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (specCutoff_le_one _ _ _ _)
    refine Real.le_sqrt_of_sq_le ?_
    have hsq : ‖deriv (fun s ↦ (χ (Function.update g p s) : ℂ) *
        (gaussianProfileMatrix a (Function.update g p s) - z • 1)⁻¹ u v) (g p)‖ ^ 2 ≤
        (δ⁻¹ * |deriv (fun s ↦ χ (Function.update g p s)) (g p)| +
          ‖deriv (fun s ↦ (gaussianProfileMatrix a (Function.update g p s) - z • 1)⁻¹ u v)
            (g p)‖) ^ 2 := by gcongr
    have hχ_scaled : δ⁻¹ ^ 2 * (deriv (fun s ↦ χ (Function.update g p s)) (g p)) ^ 2 ≤
        δ⁻¹ ^ 2 * (72 * (k : ℝ) ^ 2 * c₂ / R₂ ^ 2) :=
      mul_le_mul_of_nonneg_left hdχ_bd (sq_nonneg δ⁻¹)
    have hring : 2 * (δ⁻¹ ^ 2 * (72 * (k : ℝ) ^ 2 * c₂ / R₂ ^ 2)) =
        144 * (k : ℝ) ^ 2 * c₂ * δ⁻¹ ^ 2 / R₂ ^ 2 := by ring
    nlinarith [sq_nonneg (δ⁻¹ * |deriv (fun s ↦ χ (Function.update g p s)) (g p)| -
      ‖deriv (fun s ↦ (gaussianProfileMatrix a (Function.update g p s) - z • 1)⁻¹ u v) (g p)‖),
      sq_abs (deriv (fun s ↦ χ (Function.update g p s)) (g p))]

/-- **Individual-row Stein integration by parts identity with smooth spectral cutoff.** -/
theorem norm_individual_row_stein_ibp_le {N : ℕ} (hN : 0 < N)
    {a : Fin N → Fin N → ℝ} {c₂ : ℝ} (hsym : ∀ u v, a u v = a v u)
    (hnn : ∀ u v, 0 ≤ a u v) (hmax : ∀ i j, a i j ≤ c₂ / (N : ℝ)) (hc₂ : 0 ≤ c₂)
    {k : ℕ} (hk : 0 < k) {R₀ R₂ R₃ δ : ℝ} (hR₂ : 0 < R₂) (hR₂₃ : R₂ < R₃) (hδ : 0 < δ)
    (hNR₀ : (N : ℝ) * R₀ ^ (2 * k) ≤ R₂ ^ (2 * k) / 2)
    {z : ℂ} (hz : ∀ x ∈ Icc (-R₃) R₃, δ ≤ ‖(x : ℂ) - z‖) (i : Fin N) :
    let χ := specCutoff a k (R₂ ^ (2 * k))
    let R := fun g ↦ (gaussianProfileMatrix a g - z • 1)⁻¹
    ‖z * (∫ g, (χ g : ℂ) * R g i i ∂gaussianMatrixMeasure N) +
        (∫ g, (χ g : ℂ) ∂gaussianMatrixMeasure N) +
        ∑ j : Fin N, (a i j : ℂ) *
          (∫ g, (χ g : ℂ) * (R g j j * R g i i) ∂gaussianMatrixMeasure N)‖ ≤
      (12 * (k : ℝ) * c₂ / (δ * R₂)) *
        (gaussianMatrixMeasure N {g | R₀ < ‖gaussianProfileMatrix a g‖}).toReal := by
  intro χ R
  set L : ℝ := R₂ ^ (2 * k)
  have hL : 0 < L := pow_pos hR₂ (2 * k)
  have hA_cont : Continuous (gaussianProfileMatrix a) :=
    (contDiff_gaussianProfileMatrix a).continuous
  have hT_cont : Continuous (fun g ↦ ((gaussianProfileMatrix a g ^ (2 * k)).trace).re) :=
    (contDiff_re_trace_pow a (2 * k)).continuous
  have hF_prop (u v : Fin N) :=
    variance_specCutoff_resolvent_apply_le hN hsym hnn hmax hc₂ hk hR₂ hR₂₃ hδ hNR₀ hz u v
  have hpoint (g : Fin N × Fin N → ℝ) :
      z * ((χ g : ℂ) * R g i i) + (χ g : ℂ) =
        ∑ j : Fin N, gaussianProfileMatrix a g i j * ((χ g : ℂ) * R g j i) := by
    by_cases hgt : L ≤ ((gaussianProfileMatrix a g ^ (2 * k)).trace).re
    · have hz0 : χ g = 0 := specCutoff_eq_zero_of_le a k hL hgt
      simp [hz0]
    · have hAlt : ‖gaussianProfileMatrix a g‖ < R₃ :=
        (le_of_pow_le_pow_left₀ (by omega) hR₂.le
          ((opNorm_pow_two_mul_le_re_trace (isHermitian_gaussianProfileMatrix a g) hk).trans
            (le_of_not_ge hgt))).trans_lt hR₂₃
      have hu := isUnit_sub_smul_one_of_forall_Icc (isHermitian_gaussianProfileMatrix a g) hδ
        hAlt.le hz
      have hmul1 : (gaussianProfileMatrix a g - z • 1) * R g = 1 :=
        Matrix.mul_nonsing_inv _ (by simpa [Matrix.isUnit_iff_isUnit_det] using hu)
      have hent : ((gaussianProfileMatrix a g - z • 1) * R g) i i = 1 := by rw [hmul1]; simp
      have hsum : (∑ j : Fin N, gaussianProfileMatrix a g i j * R g j i) - z * R g i i = 1 := by
        have hsub1 : (gaussianProfileMatrix a g - z • 1) * R g =
            gaussianProfileMatrix a g * R g - z • R g := by
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
        rw [hsub1, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hent
        exact hent
      calc z * ((χ g : ℂ) * R g i i) + (χ g : ℂ)
          = (χ g : ℂ) * (z * R g i i + 1) := by ring
        _ = (χ g : ℂ) * ∑ j : Fin N, gaussianProfileMatrix a g i j * R g j i := by
            congr 1; linear_combination -hsum
        _ = ∑ j : Fin N, gaussianProfileMatrix a g i j * ((χ g : ℂ) * R g j i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_χ : Integrable (fun g ↦ (χ g : ℂ)) (gaussianMatrixMeasure N) :=
    Integrable.of_bound
      (Complex.ofRealCLM.continuous.comp
        (contDiff_specCutoff a k L).continuous).aestronglyMeasurable
      1 (Eventually.of_forall fun g ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (specCutoff_nonneg _ _ _ _)]
        exact specCutoff_le_one _ _ _ _)
  have hint_χR (u v : Fin N) :
      Integrable (fun g ↦ (χ g : ℂ) * R g u v) (gaussianMatrixMeasure N) :=
    Integrable.of_bound (hF_prop u v).1.continuous.aestronglyMeasurable δ⁻¹
      (Eventually.of_forall fun g ↦ (hF_prop u v).2.1 g)
  have hint_χRR (j : Fin N) :
      Integrable (fun g ↦ (χ g : ℂ) * (R g j j * R g i i)) (gaussianMatrixMeasure N) := by
    have hcont : Continuous (fun g ↦ (χ g : ℂ) * (R g j j * R g i i)) := by
      rw [continuous_iff_continuousAt]
      intro g
      by_cases hgt : L < ((gaussianProfileMatrix a g ^ (2 * k)).trace).re
      · have hopen : IsOpen {h | L < ((gaussianProfileMatrix a h ^ (2 * k)).trace).re} :=
          isOpen_lt continuous_const hT_cont
        exact (continuousAt_const (y := (0 : ℂ))).congr
          (Filter.eventually_of_mem (hopen.mem_nhds hgt) fun h hh ↦ by
            have hz0 : χ h = 0 := specCutoff_eq_zero_of_le a k hL hh.le
            simp [hz0])
      · have hAlt : ‖gaussianProfileMatrix a g‖ < R₃ :=
          (le_of_pow_le_pow_left₀ (by omega) hR₂.le
            ((opNorm_pow_two_mul_le_re_trace (isHermitian_gaussianProfileMatrix a g) hk).trans
              (not_lt.mp hgt))).trans_lt hR₂₃
        have hu := isUnit_sub_smul_one_of_forall_Icc (isHermitian_gaussianProfileMatrix a g) hδ
          hAlt.le hz
        have hRcd : ContinuousAt R g := by
          have h1 := contDiffAt_resolvent_gaussianProfileMatrix a 0 z (by simpa using hu)
          simpa only [add_zero] using h1.continuousAt
        have h1 : ContinuousAt (fun h ↦ R h j j) g :=
          (Matrix.entryLinearMap ℝ ℂ j j).toContinuousLinearMap.continuous.continuousAt.comp hRcd
        have h2 : ContinuousAt (fun h ↦ R h i i) g :=
          (Matrix.entryLinearMap ℝ ℂ i i).toContinuousLinearMap.continuous.continuousAt.comp hRcd
        exact ((Complex.ofRealCLM.continuous.comp
          (contDiff_specCutoff a k L).continuous).continuousAt).mul (h1.mul h2)
    refine Integrable.of_bound hcont.aestronglyMeasurable (δ⁻¹ ^ 2)
      (Eventually.of_forall fun g ↦ ?_)
    by_cases hgt : L ≤ ((gaussianProfileMatrix a g ^ (2 * k)).trace).re
    · have hz0 : χ g = 0 := specCutoff_eq_zero_of_le a k hL hgt
      rw [hz0]; simp only [Complex.ofReal_zero, zero_mul, norm_zero]; positivity
    · have hAlt : ‖gaussianProfileMatrix a g‖ < R₃ :=
        (le_of_pow_le_pow_left₀ (by omega) hR₂.le
          ((opNorm_pow_two_mul_le_re_trace (isHermitian_gaussianProfileMatrix a g) hk).trans
            (le_of_not_ge hgt))).trans_lt hR₂₃
      have hRb : ‖R g‖ ≤ δ⁻¹ :=
        l2_opNorm_inv_sub_smul_one_le_of_forall_Icc (isHermitian_gaussianProfileMatrix a g) hδ
          hAlt.le hz
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (specCutoff_nonneg _ _ _ _)]
      calc χ g * (‖R g j j‖ * ‖R g i i‖)
          ≤ 1 * (δ⁻¹ * δ⁻¹) := mul_le_mul (specCutoff_le_one _ _ _ _)
            (mul_le_mul ((Matrix.norm_apply_le_l2_opNorm _ j j).trans hRb)
              ((Matrix.norm_apply_le_l2_opNorm _ i i).trans hRb) (norm_nonneg _)
              (inv_nonneg.mpr hδ.le)) (by positivity) zero_le_one
        _ = δ⁻¹ ^ 2 := by ring
  have hstein_j (j : Fin N) :
      ∫ g, gaussianProfileMatrix a g i j * ((χ g : ℂ) * R g j i) ∂gaussianMatrixMeasure N =
        ∫ g, profileComplexDeriv a (fun h ↦ (χ h : ℂ) * R h j i) g i j
          ∂gaussianMatrixMeasure N := by
    have hcd := (hF_prop j i).1
    have hbd := (hF_prop j i).2.1
    refine integral_gaussianProfileMatrix_mul_eq a i j (hcd.differentiable one_ne_zero) ?_ ?_
    · intro p
      have hmeas : AEStronglyMeasurable (fun g : Fin N × Fin N → ℝ ↦
          (g p : ℂ) * ((χ g : ℂ) * R g j i)) (gaussianMatrixMeasure N) :=
        ((Complex.ofRealCLM.continuous.comp (continuous_apply p)).mul
          hcd.continuous).aestronglyMeasurable
      have hnorm_int : Integrable (fun g : Fin N × Fin N → ℝ ↦ δ⁻¹ * (1 + ‖g‖) ^ 1)
          (gaussianMatrixMeasure N) :=
        (integrable_norm_pow_gaussianMatrixMeasure (N := N) 1).const_mul δ⁻¹
      refine hnorm_int.mono' hmeas (Eventually.of_forall fun g ↦ ?_)
      rw [norm_mul, Complex.norm_real, pow_one]
      calc ‖g p‖ * ‖(χ g : ℂ) * R g j i‖
          ≤ (1 + ‖g‖) * δ⁻¹ := mul_le_mul ((norm_le_pi_norm g p).trans (by linarith)) (hbd g)
            (norm_nonneg _) (by positivity)
        _ = δ⁻¹ * (1 + ‖g‖) := mul_comm _ _
    · intro p
      exact integrable_deriv_specCutoff_mul_resolvent_apply hN hsym hnn hmax hc₂ hk hR₂ hR₂₃
        hδ hNR₀ hz j i p
  let Bnd : (Fin N × Fin N → ℝ) → ℂ := fun g ↦
    ∑ j : Fin N, (profileComplexDeriv a (fun h ↦ (χ h : ℂ) * R h j i) g i j +
      (a i j : ℂ) * ((χ g : ℂ) * (R g j j * R g i i)))
  have hBnd_pt (g : Fin N × Fin N → ℝ) :
      ‖Bnd g‖ ≤ (12 * (k : ℝ) * c₂ / (δ * R₂)) *
        (if R₀ < ‖gaussianProfileMatrix a g‖ then (1 : ℝ) else 0) := by
    by_cases hgt : L < ((gaussianProfileMatrix a g ^ (2 * k)).trace).re
    · have hopen : IsOpen {h | L < ((gaussianProfileMatrix a h ^ (2 * k)).trace).re} :=
        isOpen_lt continuous_const hT_cont
      have hz0 : χ g = 0 := specCutoff_eq_zero_of_le a k hL hgt.le
      have hterm0 (j : Fin N) :
          profileComplexDeriv a (fun h ↦ (χ h : ℂ) * R h j i) g i j = 0 := by
        have hdp0 (p : Fin N × Fin N) :
            deriv (fun s ↦ (χ (Function.update g p s) : ℂ) * R (Function.update g p s) j i)
              (g p) = 0 := by
          have hcont_upd : Continuous (fun s ↦ Function.update g p s) :=
            continuous_pi fun q ↦ by
              by_cases hq : q = p
              · subst hq; simpa using continuous_id'
              · simpa [hq] using continuous_const
          have hev : (fun s ↦ (χ (Function.update g p s) : ℂ) * R (Function.update g p s) j i)
              =ᶠ[𝓝 (g p)] fun _ ↦ (0 : ℂ) := by
            filter_upwards [(hopen.preimage hcont_upd).mem_nhds
              (by simpa [Function.update_eq_self] using hgt)] with s hs
            have hz1 : χ (Function.update g p s) = 0 := specCutoff_eq_zero_of_le a k hL hs.le
            simp [hz1]
          exact hev.deriv_eq.trans (deriv_const (g p) (0 : ℂ))
        rw [profileComplexDeriv_def]; simp [hdp0]
      have hB0 : Bnd g = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [hterm0 j, hz0]
      rw [hB0, norm_zero]; split_ifs <;> positivity
    · have hAlt : ‖gaussianProfileMatrix a g‖ < R₃ :=
        (le_of_pow_le_pow_left₀ (by omega) hR₂.le
          ((opNorm_pow_two_mul_le_re_trace (isHermitian_gaussianProfileMatrix a g) hk).trans
            (not_lt.mp hgt))).trans_lt hR₂₃
      have hu := isUnit_sub_smul_one_of_forall_Icc (isHermitian_gaussianProfileMatrix a g) hδ
        hAlt.le hz
      have hRb : ‖R g‖ ≤ δ⁻¹ :=
        l2_opNorm_inv_sub_smul_one_le_of_forall_Icc (isHermitian_gaussianProfileMatrix a g) hδ
          hAlt.le hz
      have hprod (j : Fin N) :
          profileComplexDeriv a (fun h ↦ (χ h : ℂ) * R h j i) g i j +
            (a i j : ℂ) * ((χ g : ℂ) * (R g j j * R g i i)) =
          profileComplexDeriv a (fun h ↦ (χ h : ℂ)) g i j * R g j i := by
        have hmul_p (p : Fin N × Fin N) :
            deriv (fun s ↦ (χ (Function.update g p s) : ℂ) * R (Function.update g p s) j i) (g p) =
              deriv (fun s ↦ (χ (Function.update g p s) : ℂ)) (g p) * R g j i +
                (χ g : ℂ) * deriv (fun s ↦ R (Function.update g p s) j i) (g p) := by
          have hupd := hasDerivAt_update_self g p
          have hχd : DifferentiableAt ℝ (fun s ↦ (χ (Function.update g p s) : ℂ)) (g p) :=
            (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (g p)
              (((contDiff_specCutoff a k L).differentiable one_ne_zero _).comp (g p)
                hupd.differentiableAt).hasDerivAt).differentiableAt
          have hRhas : HasDerivAt (fun s ↦ R (Function.update g p s))
              (-(R g * profileBasis a p * R g)) (g p) := by
            simpa only [add_zero, R] using
              hasDerivAt_resolvent_gaussianProfileMatrix_update a 0 z (by simpa using hu) p
          have hRd : DifferentiableAt ℝ (fun s ↦ R (Function.update g p s) j i) (g p) :=
            ((Matrix.entryLinearMap ℝ ℂ j i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
              (g p) hRhas).differentiableAt
          simpa [Function.update_eq_self] using (hχd.hasDerivAt.fun_mul hRd.hasDerivAt).deriv
        have hlin : profileComplexDeriv a (fun h ↦ (χ h : ℂ) * R h j i) g i j =
            profileComplexDeriv a (fun h ↦ (χ h : ℂ)) g i j * R g j i +
              (χ g : ℂ) * profileComplexDeriv a (fun h ↦ R h j i) g i j := by
          rw [profileComplexDeriv_def, profileComplexDeriv_def, profileComplexDeriv_def]
          simp_rw [hmul_p]
          split_ifs <;> ring
        have hRder : profileComplexDeriv a (fun h ↦ R h j i) g i j =
            -(a i j : ℂ) * R g j j * R g i i := by
          simpa only [add_zero, R] using
            profileComplexDeriv_resolvent_apply hsym hnn 0 z (by simpa using hu) i j j i
        rw [hlin, hRder]; ring
      have hBnd_eq : Bnd g =
          ∑ j : Fin N, profileComplexDeriv a (fun h ↦ (χ h : ℂ)) g i j * R g j i :=
        Finset.sum_congr rfl fun j _ ↦ hprod j
      rw [hBnd_eq]
      have hdχ_norm (p : Fin N × Fin N) :
          ‖deriv (fun s ↦ (χ (Function.update g p s) : ℂ)) (g p)‖ =
            |deriv (fun s ↦ χ (Function.update g p s)) (g p)| := by
        have hupd := hasDerivAt_update_self g p
        have hχd : DifferentiableAt ℝ (fun s ↦ χ (Function.update g p s)) (g p) :=
          ((contDiff_specCutoff a k L).differentiable one_ne_zero _).comp
            (g p) hupd.differentiableAt
        have hd := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (g p) hχd.hasDerivAt).deriv
        simp only [Function.comp_def, Complex.ofRealCLM_apply] at hd
        rw [hd, Complex.norm_real, Real.norm_eq_abs]
      have hpc_sq (j : Fin N) :
          ‖profileComplexDeriv a (fun h ↦ (χ h : ℂ)) g i j‖ ^ 2 ≤
            (c₂ / (N : ℝ)) * ((deriv (fun s ↦ χ (Function.update g (i, j) s)) (g (i, j))) ^ 2 +
              (deriv (fun s ↦ χ (Function.update g (j, i) s)) (g (j, i))) ^ 2) := by
        rw [profileComplexDeriv_def]
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp only [hij.ne, hij, ↓reduceIte, norm_mul, mul_pow, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (div_nonneg (hnn i j) zero_le_two)]
          have htri : ‖deriv (fun s ↦ (χ (Function.update g (i, j) s) : ℂ)) (g (i, j)) +
              Complex.I * deriv (fun s ↦ (χ (Function.update g (j, i) s) : ℂ)) (g (j, i))‖ ≤
              |deriv (fun s ↦ χ (Function.update g (i, j) s)) (g (i, j))| +
                |deriv (fun s ↦ χ (Function.update g (j, i) s)) (g (j, i))| :=
            (norm_add_le _ _).trans (by rw [norm_mul, Complex.norm_I, one_mul, hdχ_norm, hdχ_norm])
          have hsq : ‖deriv (fun s ↦ (χ (Function.update g (i, j) s) : ℂ)) (g (i, j)) +
              Complex.I * deriv (fun s ↦ (χ (Function.update g (j, i) s) : ℂ)) (g (j, i))‖ ^ 2 ≤
              2 * ((deriv (fun s ↦ χ (Function.update g (i, j) s)) (g (i, j))) ^ 2 +
                (deriv (fun s ↦ χ (Function.update g (j, i) s)) (g (j, i))) ^ 2) := by
            have h1 : _ ^ 2 ≤ _ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
            nlinarith [sq_nonneg (|deriv (fun s ↦ χ (Function.update g (i, j) s)) (g (i, j))| -
              |deriv (fun s ↦ χ (Function.update g (j, i) s)) (g (j, i))|),
              sq_abs (deriv (fun s ↦ χ (Function.update g (i, j) s)) (g (i, j))),
              sq_abs (deriv (fun s ↦ χ (Function.update g (j, i) s)) (g (j, i)))]
          calc (a i j / 2) *
                  ‖deriv (fun s ↦ (χ (Function.update g (i, j) s) : ℂ)) (g (i, j)) +
                    Complex.I * deriv (fun s ↦ (χ (Function.update g (j, i) s) : ℂ))
                      (g (j, i))‖ ^ 2
              ≤ (a i j / 2) *
                  (2 * ((deriv (fun s ↦ χ (Function.update g (i, j) s)) (g (i, j))) ^ 2 +
                    (deriv (fun s ↦ χ (Function.update g (j, i) s)) (g (j, i))) ^ 2)) :=
                mul_le_mul_of_nonneg_left hsq (div_nonneg (hnn i j) zero_le_two)
            _ = a i j *
                  ((deriv (fun s ↦ χ (Function.update g (i, j) s)) (g (i, j))) ^ 2 +
                    (deriv (fun s ↦ χ (Function.update g (j, i) s)) (g (j, i))) ^ 2) := by ring
            _ ≤ (c₂ / (N : ℝ)) *
                  ((deriv (fun s ↦ χ (Function.update g (i, j) s)) (g (i, j))) ^ 2 +
                    (deriv (fun s ↦ χ (Function.update g (j, i) s)) (g (j, i))) ^ 2) :=
                mul_le_mul_of_nonneg_right (hmax i j) (by positivity)
        · simp only [↓reduceIte, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hnn i i), hdχ_norm, sq_abs]
          have hc : 0 ≤ c₂ / (N : ℝ) := (hnn i i).trans (hmax i i)
          nlinarith [hmax i i,
            sq_nonneg (deriv (fun s ↦ χ (Function.update g (i, i) s)) (g (i, i)))]
        · simp only [hji.ne', hji.not_gt, ↓reduceIte, norm_mul, mul_pow, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (div_nonneg (hnn j i) zero_le_two)]
          have htri : ‖deriv (fun s ↦ (χ (Function.update g (j, i) s) : ℂ)) (g (j, i)) -
              Complex.I * deriv (fun s ↦ (χ (Function.update g (i, j) s) : ℂ)) (g (i, j))‖ ≤
              |deriv (fun s ↦ χ (Function.update g (j, i) s)) (g (j, i))| +
                |deriv (fun s ↦ χ (Function.update g (i, j) s)) (g (i, j))| :=
            (norm_sub_le _ _).trans (by rw [norm_mul, Complex.norm_I, one_mul, hdχ_norm, hdχ_norm])
          have hsq : ‖deriv (fun s ↦ (χ (Function.update g (j, i) s) : ℂ)) (g (j, i)) -
              Complex.I * deriv (fun s ↦ (χ (Function.update g (i, j) s) : ℂ)) (g (i, j))‖ ^ 2 ≤
              2 * ((deriv (fun s ↦ χ (Function.update g (i, j) s)) (g (i, j))) ^ 2 +
                (deriv (fun s ↦ χ (Function.update g (j, i) s)) (g (j, i))) ^ 2) := by
            have h1 : _ ^ 2 ≤ _ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
            nlinarith [sq_nonneg (|deriv (fun s ↦ χ (Function.update g (j, i) s)) (g (j, i))| -
              |deriv (fun s ↦ χ (Function.update g (i, j) s)) (g (i, j))|),
              sq_abs (deriv (fun s ↦ χ (Function.update g (i, j) s)) (g (i, j))),
              sq_abs (deriv (fun s ↦ χ (Function.update g (j, i) s)) (g (j, i)))]
          calc (a j i / 2) *
                  ‖deriv (fun s ↦ (χ (Function.update g (j, i) s) : ℂ)) (g (j, i)) -
                    Complex.I * deriv (fun s ↦ (χ (Function.update g (i, j) s) : ℂ))
                      (g (i, j))‖ ^ 2
              ≤ (a j i / 2) *
                  (2 * ((deriv (fun s ↦ χ (Function.update g (i, j) s)) (g (i, j))) ^ 2 +
                    (deriv (fun s ↦ χ (Function.update g (j, i) s)) (g (j, i))) ^ 2)) :=
                mul_le_mul_of_nonneg_left hsq (div_nonneg (hnn j i) zero_le_two)
            _ = a i j *
                  ((deriv (fun s ↦ χ (Function.update g (i, j) s)) (g (i, j))) ^ 2 +
                    (deriv (fun s ↦ χ (Function.update g (j, i) s)) (g (j, i))) ^ 2) := by
                rw [hsym j i]; ring
            _ ≤ (c₂ / (N : ℝ)) *
                  ((deriv (fun s ↦ χ (Function.update g (i, j) s)) (g (i, j))) ^ 2 +
                    (deriv (fun s ↦ χ (Function.update g (j, i) s)) (g (j, i))) ^ 2) :=
                mul_le_mul_of_nonneg_right (hmax i j) (by positivity)
      have hsum_pc : ∑ j : Fin N, ‖profileComplexDeriv a (fun h ↦ (χ h : ℂ)) g i j‖ ^ 2 ≤
          (144 * (k : ℝ) ^ 2 * c₂ ^ 2 / R₂ ^ 2) *
            (if R₀ < ‖gaussianProfileMatrix a g‖ then (1 : ℝ) else 0) := by
        have hsub1 : ∑ j : Fin N, (deriv (fun s ↦ χ (Function.update g (i, j) s)) (g (i, j))) ^ 2 ≤
            ∑ p : Fin N × Fin N, (deriv (fun s ↦ χ (Function.update g p s)) (g p)) ^ 2 := by
          rw [Fintype.sum_prod_type]
          exact Finset.single_le_sum
            (f := fun u : Fin N ↦ ∑ v : Fin N,
              (deriv (fun s ↦ χ (Function.update g (u, v) s)) (g (u, v))) ^ 2)
            (fun u _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        have hsub2 : ∑ j : Fin N, (deriv (fun s ↦ χ (Function.update g (j, i) s)) (g (j, i))) ^ 2 ≤
            ∑ p : Fin N × Fin N, (deriv (fun s ↦ χ (Function.update g p s)) (g p)) ^ 2 := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          exact Finset.single_le_sum
            (f := fun v : Fin N ↦ ∑ u : Fin N,
              (deriv (fun s ↦ χ (Function.update g (u, v) s)) (g (u, v))) ^ 2)
            (fun u _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hcn : c₂ / (N : ℝ) ≤ c₂ := div_le_self hc₂ hN1
        calc ∑ j : Fin N, ‖profileComplexDeriv a (fun h ↦ (χ h : ℂ)) g i j‖ ^ 2
            ≤ ∑ j : Fin N, (c₂ / (N : ℝ)) *
                ((deriv (fun s ↦ χ (Function.update g (i, j) s)) (g (i, j))) ^ 2 +
                  (deriv (fun s ↦ χ (Function.update g (j, i) s)) (g (j, i))) ^ 2) :=
              Finset.sum_le_sum fun j _ ↦ hpc_sq j
          _ = (c₂ / (N : ℝ)) *
                ((∑ j : Fin N, (deriv (fun s ↦ χ (Function.update g (i, j) s)) (g (i, j))) ^ 2) +
                  (∑ j : Fin N,
                    (deriv (fun s ↦ χ (Function.update g (j, i) s)) (g (j, i))) ^ 2)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
          _ ≤ c₂ * (2 * ∑ p : Fin N × Fin N,
                (deriv (fun s ↦ χ (Function.update g p s)) (g p)) ^ 2) :=
              mul_le_mul hcn (by linarith) (by positivity) hc₂
          _ ≤ c₂ * (2 * ((72 * (k : ℝ) ^ 2 * c₂ / R₂ ^ 2) *
                (if R₀ < ‖gaussianProfileMatrix a g‖ then (1 : ℝ) else 0))) := by
              gcongr; exact sum_sq_deriv_specCutoff_le hsym hnn hmax hc₂ hk hR₂ hNR₀ g
          _ = (144 * (k : ℝ) ^ 2 * c₂ ^ 2 / R₂ ^ 2) *
                (if R₀ < ‖gaussianProfileMatrix a g‖ then (1 : ℝ) else 0) := by ring
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun j : Fin N ↦ ‖profileComplexDeriv a (fun h ↦ (χ h : ℂ)) g i j‖)
        (fun j : Fin N ↦ ‖R g j i‖)
      calc ‖∑ j : Fin N, profileComplexDeriv a (fun h ↦ (χ h : ℂ)) g i j * R g j i‖
          ≤ ∑ j : Fin N, ‖profileComplexDeriv a (fun h ↦ (χ h : ℂ)) g i j‖ * ‖R g j i‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
        _ ≤ Real.sqrt (∑ j : Fin N, ‖profileComplexDeriv a (fun h ↦ (χ h : ℂ)) g i j‖ ^ 2) *
              Real.sqrt (∑ j : Fin N, ‖R g j i‖ ^ 2) := hcs
        _ ≤ Real.sqrt ((144 * (k : ℝ) ^ 2 * c₂ ^ 2 / R₂ ^ 2) *
              (if R₀ < ‖gaussianProfileMatrix a g‖ then (1 : ℝ) else 0)) * δ⁻¹ := by
            gcongr
            exact (Real.sqrt_le_sqrt ((sum_normSq_col_le_opNorm_sq (R g) i).trans
              (pow_le_pow_left₀ (norm_nonneg _) hRb 2))).trans_eq
              (Real.sqrt_sq (inv_nonneg.mpr hδ.le))
        _ = (12 * (k : ℝ) * c₂ / (δ * R₂)) *
              (if R₀ < ‖gaussianProfileMatrix a g‖ then (1 : ℝ) else 0) := by
            split_ifs
            · rw [mul_one, show 144 * (k : ℝ) ^ 2 * c₂ ^ 2 / R₂ ^ 2 =
                  (12 * (k : ℝ) * c₂ / R₂) ^ 2 by ring,
                Real.sqrt_sq (by positivity)]
              field_simp [hδ.ne', hR₂.ne']
            · simp
  have hint_prod (j : Fin N) : Integrable (fun g ↦
      gaussianProfileMatrix a g i j * ((χ g : ℂ) * R g j i)) (gaussianMatrixMeasure N) := by
    have hcd := (hF_prop j i).1
    have hbd := (hF_prop j i).2.1
    have hmeas : AEStronglyMeasurable (fun g ↦
        gaussianProfileMatrix a g i j * ((χ g : ℂ) * R g j i)) (gaussianMatrixMeasure N) :=
      (((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.continuous.comp hA_cont).mul
        hcd.continuous).aestronglyMeasurable
    obtain ⟨Llin, hLlin⟩ := gaussianProfileMatrix_linear a
    have hnorm_int : Integrable (fun g : Fin N × Fin N → ℝ ↦ (‖Llin‖ * δ⁻¹) * (1 + ‖g‖) ^ 1)
        (gaussianMatrixMeasure N) :=
      (integrable_norm_pow_gaussianMatrixMeasure (N := N) 1).const_mul _
    refine hnorm_int.mono' hmeas (Eventually.of_forall fun g ↦ ?_)
    rw [norm_mul, pow_one]
    have hAg : ‖gaussianProfileMatrix a g i j‖ ≤ ‖Llin‖ * (1 + ‖g‖) := by
      calc ‖gaussianProfileMatrix a g i j‖ ≤ ‖gaussianProfileMatrix a g‖ :=
            Matrix.norm_apply_le_l2_opNorm _ i j
        _ = ‖Llin g‖ := by rw [hLlin g]
        _ ≤ ‖Llin‖ * ‖g‖ := Llin.le_opNorm g
        _ ≤ ‖Llin‖ * (1 + ‖g‖) := by gcongr; linarith
    calc ‖gaussianProfileMatrix a g i j‖ * ‖(χ g : ℂ) * R g j i‖
        ≤ (‖Llin‖ * (1 + ‖g‖)) * δ⁻¹ := mul_le_mul hAg (hbd g) (norm_nonneg _) (by positivity)
      _ = ‖Llin‖ * δ⁻¹ * (1 + ‖g‖) := by ring
  have hint_pc (j : Fin N) : Integrable (fun g ↦
      profileComplexDeriv a (fun h ↦ (χ h : ℂ) * R h j i) g i j) (gaussianMatrixMeasure N) := by
    have hd_int (p : Fin N × Fin N) :=
      integrable_deriv_specCutoff_mul_resolvent_apply hN hsym hnn hmax hc₂ hk hR₂ hR₂₃ hδ hNR₀
        hz j i p
    simp_rw [profileComplexDeriv_def]
    split_ifs
    · exact (hd_int (i, i)).const_mul _
    · exact ((hd_int (i, j)).add ((hd_int (j, i)).const_mul Complex.I)).const_mul _
    · exact ((hd_int (j, i)).sub ((hd_int (i, j)).const_mul Complex.I)).const_mul _
  have hint_Bnd : Integrable Bnd (gaussianMatrixMeasure N) :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hint_pc j).add ((hint_χRR j).const_mul _)
  have hlhs_eq :
      z * (∫ g, (χ g : ℂ) * R g i i ∂gaussianMatrixMeasure N) +
        (∫ g, (χ g : ℂ) ∂gaussianMatrixMeasure N) +
        ∑ j : Fin N, (a i j : ℂ) *
          (∫ g, (χ g : ℂ) * (R g j j * R g i i) ∂gaussianMatrixMeasure N) =
        ∫ g, Bnd g ∂gaussianMatrixMeasure N := by
    have h1 : z * (∫ g, (χ g : ℂ) * R g i i ∂gaussianMatrixMeasure N) +
        (∫ g, (χ g : ℂ) ∂gaussianMatrixMeasure N) =
        ∑ j : Fin N, ∫ g, profileComplexDeriv a (fun h ↦ (χ h : ℂ) * R h j i) g i j
          ∂gaussianMatrixMeasure N := by
      rw [← integral_const_mul, ← integral_add ((hint_χR i i).const_mul z) hint_χ]
      simp_rw [hpoint]
      rw [integral_finsetSum Finset.univ fun j _ ↦ hint_prod j]
      exact Finset.sum_congr rfl fun j _ ↦ hstein_j j
    rw [h1, ← Finset.sum_add_distrib]
    have hsum_eq :
        (∑ j : Fin N,
            (∫ g, profileComplexDeriv a (fun h ↦ (χ h : ℂ) * R h j i) g i j
                ∂gaussianMatrixMeasure N +
              (a i j : ℂ) *
                ∫ g, (χ g : ℂ) * (R g j j * R g i i) ∂gaussianMatrixMeasure N)) =
        ∑ j : Fin N, ∫ g,
            (profileComplexDeriv a (fun h ↦ (χ h : ℂ) * R h j i) g i j +
              (a i j : ℂ) * ((χ g : ℂ) * (R g j j * R g i i))) ∂gaussianMatrixMeasure N := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← integral_const_mul, ← integral_add (hint_pc j) ((hint_χRR j).const_mul _)]
    rw [hsum_eq]
    exact (integral_finsetSum Finset.univ
      (f := fun j g ↦ profileComplexDeriv a (fun h ↦ (χ h : ℂ) * R h j i) g i j +
        (a i j : ℂ) * ((χ g : ℂ) * (R g j j * R g i i)))
      (fun j _ ↦ (hint_pc j).add ((hint_χRR j).const_mul _))).symm
  have hmeas_E : MeasurableSet {g | R₀ < ‖gaussianProfileMatrix a g‖} :=
    (isOpen_lt continuous_const hA_cont.norm).measurableSet
  have h1 : (fun g ↦ (12 * (k : ℝ) * c₂ / (δ * R₂)) *
        (if R₀ < ‖gaussianProfileMatrix a g‖ then (1 : ℝ) else 0)) =
      fun g ↦ (12 * (k : ℝ) * c₂ / (δ * R₂)) *
        Set.indicator {g | R₀ < ‖gaussianProfileMatrix a g‖} (fun _ ↦ (1 : ℝ)) g := by
    ext g; by_cases hg : R₀ < ‖gaussianProfileMatrix a g‖ <;> simp [Set.indicator, hg]
  have hint_rhs : Integrable (fun g ↦ (12 * (k : ℝ) * c₂ / (δ * R₂)) *
      (if R₀ < ‖gaussianProfileMatrix a g‖ then (1 : ℝ) else 0)) (gaussianMatrixMeasure N) := by
    rw [h1]; exact ((integrable_const (1 : ℝ)).indicator hmeas_E).const_mul _
  rw [hlhs_eq]
  calc ‖∫ g, Bnd g ∂gaussianMatrixMeasure N‖
      ≤ ∫ g, ‖Bnd g‖ ∂gaussianMatrixMeasure N := norm_integral_le_integral_norm Bnd
    _ ≤ ∫ g, (12 * (k : ℝ) * c₂ / (δ * R₂)) *
          (if R₀ < ‖gaussianProfileMatrix a g‖ then (1 : ℝ) else 0) ∂gaussianMatrixMeasure N :=
        integral_mono hint_Bnd.norm hint_rhs hBnd_pt
    _ = (12 * (k : ℝ) * c₂ / (δ * R₂)) *
          (gaussianMatrixMeasure N {g | R₀ < ‖gaussianProfileMatrix a g‖}).toReal := by
        rw [h1, integral_const_mul, integral_indicator hmeas_E, setIntegral_const, smul_eq_mul,
          mul_one, Measure.real_def]

end ExteriorCutoffBounds

end ProbabilityTheory
