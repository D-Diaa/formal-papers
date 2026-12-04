module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BlowupReduction

/-!
# Master Reduction from Outward Bumping to Polynomial Model Containment

This module proves `Complex.hasDFModel_of_outward_bumping`, converting any real-analytic outward
Levi-pseudoconvex bumping of a `GraphNormalForm` (`m ≤ 1`, `1 ≤ L`) into a unified biholomorphic
polynomial model witnessing both `HasDFModelContainmentAt` (`m ≤ 1`) and
`HasDFBivarPolyContainmentAt` (`m = 1`).
-/

open Set Filter Topology Metric Real Complex
open scoped ComplexInnerProductSpace ComplexConjugate

namespace Complex

@[expose] public section

section MasterModelSec

private noncomputable def euclideanTailCLM (k : ℕ) :
    EuclideanSpace ℂ (Fin (k + 1)) →L[ℂ] EuclideanSpace ℂ (Fin k) :=
  (ContinuousLinearMap.snd ℂ ℂ (EuclideanSpace ℂ (Fin k))).comp
    (normalSplitCLE k).toContinuousLinearMap

private lemma norm_euclideanTail_le {k : ℕ} (w : EuclideanSpace ℂ (Fin (k + 1))) :
    ‖euclideanTail w‖ ≤ ‖w‖ := by
  have hsq : ‖euclideanTail w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [norm_sq_eq_norm_zero_sq_add_norm_euclideanTail_sq]
    nlinarith [sq_nonneg ‖w.ofLp 0‖]
  nlinarith [norm_nonneg (euclideanTail w), norm_nonneg w]

private lemma norm_leviForm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : E → ℝ} {w x y : E} {M : ℝ} (hM : ‖fderiv ℝ (fderiv ℝ r) w‖ ≤ M) :
    ‖TauCeti.leviForm r w x y‖ ≤ M * ‖x‖ * ‖y‖ := by
  set B := fderiv ℝ (fderiv ℝ r) w
  have hB : ∀ u v : E, |B u v| ≤ M * ‖u‖ * ‖v‖ := fun u v ↦ by
    calc |B u v| = ‖B u v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖B u‖ * ‖v‖ := (B u).le_opNorm v
      _ ≤ (‖B‖ * ‖u‖) * ‖v‖ := mul_le_mul_of_nonneg_right (B.le_opNorm u) (norm_nonneg v)
      _ ≤ (M * ‖u‖) * ‖v‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hM (norm_nonneg u)) (norm_nonneg v)
  have hre : |(TauCeti.leviForm r w x y).re| ≤ M * ‖x‖ * ‖y‖ / 2 := by
    rw [TauCeti.re_leviForm_apply, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 := abs_add_le (B x y) (B (I • x) (I • y))
    have h2 := hB x y
    have h3 : |B (I • x) (I • y)| ≤ M * ‖x‖ * ‖y‖ := by
      simpa [norm_smul] using hB (I • x) (I • y)
    linarith
  have him : |(TauCeti.leviForm r w x y).im| ≤ M * ‖x‖ * ‖y‖ / 2 := by
    rw [TauCeti.im_leviForm_apply, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 := abs_sub (B (I • x) y) (B x (I • y))
    have h2 : |B (I • x) y| ≤ M * ‖x‖ * ‖y‖ := by simpa [norm_smul] using hB (I • x) y
    have h3 : |B x (I • y)| ≤ M * ‖x‖ * ‖y‖ := by simpa [norm_smul] using hB x (I • y)
    linarith
  have hle := Complex.norm_le_abs_re_add_abs_im (TauCeti.leviForm r w x y)
  linarith

private lemma re_leviForm_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : E → ℝ} {w : E} (hr : ContDiffAt ℝ 2 r w) (v_tan e₀ : E) (lam : ℂ) :
    (TauCeti.leviForm r w (v_tan + lam • e₀) (v_tan + lam • e₀)).re =
      (TauCeti.leviForm r w v_tan v_tan).re +
      2 * (conj lam * TauCeti.leviForm r w e₀ v_tan).re +
      ‖lam‖ ^ 2 * (TauCeti.leviForm r w e₀ e₀).re := by
  have hsym := TauCeti.isSymm_leviForm hr
  have hswap : TauCeti.leviForm r w v_tan e₀ = conj (TauCeti.leviForm r w e₀ v_tan) :=
    (hsym.eq e₀ v_tan).symm
  have hlin : TauCeti.leviForm r w (v_tan + lam • e₀) (v_tan + lam • e₀) =
      TauCeti.leviForm r w v_tan v_tan +
      conj lam * TauCeti.leviForm r w e₀ v_tan +
      lam * conj (TauCeti.leviForm r w e₀ v_tan) +
      (lam * conj lam) * TauCeti.leviForm r w e₀ e₀ := by
    simp only [map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
      starRingEnd_apply, RingHom.id_apply, hswap]
    ring
  have hconj_mul : (lam * conj (TauCeti.leviForm r w e₀ v_tan)).re =
      (conj lam * TauCeti.leviForm r w e₀ v_tan).re := by
    have h := Complex.conj_re (conj lam * TauCeti.leviForm r w e₀ v_tan)
    simp only [map_mul, Complex.conj_conj] at h
    exact h
  have hlam_sq : ((lam * conj lam) * TauCeti.leviForm r w e₀ e₀).re =
      ‖lam‖ ^ 2 * (TauCeti.leviForm r w e₀ e₀).re := by
    rw [Complex.mul_conj, Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]
  rw [hlin, Complex.add_re, Complex.add_re, Complex.add_re, hconj_mul, hlam_sq]
  ring

private lemma norm_extendRCLike_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →L[ℝ] ℝ) (x : E) :
    ‖StrongDual.extendRCLike (𝕜 := ℂ) L x‖ ≤ 2 * ‖L‖ * ‖x‖ := by
  rw [StrongDual.extendRCLike_apply]
  calc ‖((L x : ℝ) : ℂ) - I * ((L (I • x) : ℝ) : ℂ)‖
      ≤ ‖((L x : ℝ) : ℂ)‖ + ‖I * ((L (I • x) : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ = |L x| + |L (I • x)| := by simp [Complex.norm_real]
    _ ≤ ‖L‖ * ‖x‖ + ‖L‖ * ‖I • x‖ := add_le_add (L.le_opNorm x) (L.le_opNorm (I • x))
    _ = 2 * ‖L‖ * ‖x‖ := by rw [norm_smul, norm_I, one_mul]; ring

private lemma model_perturbation_levi_combine {M : ℕ} (hM_pos : 1 ≤ M)
    {M₂ K_g K_tan K_E2 nz nv L_tan L_diag L_E2 L_main : ℝ} {lam L_cross : ℂ}
    (hK_g_nn : 0 ≤ K_g)
    (hnz_nn : 0 ≤ nz) (hnz_le1 : nz ≤ 1) (hnv_nn : 0 ≤ nv)
    (hL_tan_nn : 0 ≤ L_tan) (hL_main : (M : ℝ) * nz ^ (2 * M - 2) * nv ^ 2 ≤ L_main)
    (hlam_bnd : ‖lam‖ ≤ K_g * nz ^ (2 * M - 1) * nv)
    (hcross_bnd : ‖L_cross‖ ≤ M₂ * (K_tan * nv))
    (hdiag_le : |L_diag| ≤ M₂ / 2)
    (hE2_le : |L_E2| ≤ K_E2 / 2 * nz ^ (2 * M - 1) * nv ^ 2)
    (hK_lt_M : (K_E2 / 2 + 2 * M₂ * K_g * K_tan + M₂ * K_g ^ 2 / 2) * nz ≤ (M : ℝ)) :
    0 ≤ (L_tan + 2 * (conj lam * L_cross).re + ‖lam‖ ^ 2 * L_diag) + L_main - L_E2 := by
  have hcross_abs : |2 * (conj lam * L_cross).re| ≤
      2 * M₂ * K_g * K_tan * nz ^ (2 * M - 1) * nv ^ 2 := by
    calc |2 * (conj lam * L_cross).re|
        = 2 * |(conj lam * L_cross).re| := by rw [abs_mul]; norm_num
      _ ≤ 2 * ‖conj lam * L_cross‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
      _ = 2 * (‖lam‖ * ‖L_cross‖) := by rw [norm_mul, Complex.norm_conj]
      _ ≤ 2 * ((K_g * nz ^ (2 * M - 1) * nv) * (M₂ * (K_tan * nv))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hlam_bnd hcross_bnd (norm_nonneg _) (by positivity)) (by norm_num)
      _ = 2 * M₂ * K_g * K_tan * nz ^ (2 * M - 1) * nv ^ 2 := by ring
  have hdiag_abs : |‖lam‖ ^ 2 * L_diag| ≤ M₂ * K_g ^ 2 / 2 * nz ^ (2 * M - 1) * nv ^ 2 := by
    have hlam_sq : ‖lam‖ ^ 2 ≤ K_g ^ 2 * nz ^ (2 * M - 1) * nv ^ 2 := by
      have h1 : ‖lam‖ ^ 2 ≤ (K_g * nz ^ (2 * M - 1) * nv) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hlam_bnd 2
      have h2 : (nz ^ (2 * M - 1)) ^ 2 ≤ nz ^ (2 * M - 1) := by
        have hz1 := pow_le_one₀ hnz_nn hnz_le1 (n := 2 * M - 1)
        nlinarith [pow_nonneg hnz_nn (2 * M - 1)]
      calc ‖lam‖ ^ 2 ≤ K_g ^ 2 * (nz ^ (2 * M - 1)) ^ 2 * nv ^ 2 := by simpa [mul_pow] using h1
        _ ≤ K_g ^ 2 * nz ^ (2 * M - 1) * nv ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (sq_nonneg K_g)) (sq_nonneg nv)
    calc |‖lam‖ ^ 2 * L_diag|
        = ‖lam‖ ^ 2 * |L_diag| := by rw [abs_mul, abs_of_nonneg (sq_nonneg ‖lam‖)]
      _ ≤ (K_g ^ 2 * nz ^ (2 * M - 1) * nv ^ 2) * (M₂ / 2) :=
          mul_le_mul hlam_sq hdiag_le (abs_nonneg _) (by positivity)
      _ = M₂ * K_g ^ 2 / 2 * nz ^ (2 * M - 1) * nv ^ 2 := by ring
  have hpow_step : nz ^ (2 * M - 1) = nz ^ (2 * M - 2) * nz := by
    rw [← pow_succ, show 2 * M - 2 + 1 = 2 * M - 1 by omega]
  have herr_sum : (K_E2 / 2 + 2 * M₂ * K_g * K_tan + M₂ * K_g ^ 2 / 2) *
      nz ^ (2 * M - 1) * nv ^ 2 ≤ (M : ℝ) * nz ^ (2 * M - 2) * nv ^ 2 := by
    rw [hpow_step]
    have h1 := mul_le_mul_of_nonneg_right hK_lt_M
      (mul_nonneg (pow_nonneg hnz_nn (2 * M - 2)) (sq_nonneg nv))
    linarith
  have hE2_u := (abs_le.mp hE2_le).2
  have hcr_l := (abs_le.mp hcross_abs).1
  have hdg_l := (abs_le.mp hdiag_abs).1
  linarith

private lemma model_perturbation_levi_point {m M : ℕ} (hM_pos : 1 ≤ M)
    {ρ₂ M₁ M₂ K_E1 K_E2 : ℝ} (hM₁_pos : 0 < M₁) (hM₂_pos : 0 < M₂)
    (hK_E1_nn : 0 ≤ K_E1)
    {phiT₁ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hphiT₁_an : AnalyticOnNhd ℝ phiT₁ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ₂))
    (hrT₁_levi : ∀ u ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ₂, graphDefFn phiT₁ u = 0 →
      ∀ v : EuclideanSpace ℂ (Fin (m + 2)),
        StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (graphDefFn phiT₁) u) v = 0 →
        0 ≤ (TauCeti.leviForm (graphDefFn phiT₁) u v v).re)
    {E₁ : EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hE₁_an : AnalyticOnNhd ℝ E₁ (ball (0 : EuclideanSpace ℂ (Fin (m + 1))) ρ₂))
    {w v : EuclideanSpace ℂ (Fin (m + 2))}
    (hw_ρ₂ : w ∈ ball 0 ρ₂) (hz'_ρ₂ : euclideanTail w ∈ ball 0 ρ₂)
    (hz'_le1 : ‖euclideanTail w‖ ≤ 1)
    (hw₀_ρ₂ : w + (((‖euclideanTail w‖ ^ (2 * M) - E₁ (euclideanTail w) : ℝ)) : ℂ) •
      EuclideanSpace.single 0 1 ∈ ball 0 ρ₂)
    (ha_gt : (1 / 2 : ℝ) <
      ‖StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (graphDefFn phiT₁) w)
        (EuclideanSpace.single 0 1)‖)
    (hM₁_w : ‖fderiv ℝ (graphDefFn phiT₁) w‖ ≤ M₁)
    (hM₂_w : ‖fderiv ℝ (fderiv ℝ (graphDefFn phiT₁)) w‖ ≤ M₂)
    (hE1_le : ‖fderiv ℝ E₁ (euclideanTail w)‖ ≤ K_E1 * ‖euclideanTail w‖ ^ (2 * M - 1))
    (hE2_bnd : ‖fderiv ℝ (fderiv ℝ E₁) (euclideanTail w)‖ ≤ K_E2 * ‖euclideanTail w‖ ^ (2 * M - 1))
    (hK_lt_M : (K_E2 / 2 + 2 * M₂ * (4 * (2 * (M : ℝ) + K_E1)) * (4 * M₁ + 1) +
      M₂ * (4 * (2 * (M : ℝ) + K_E1)) ^ 2 / 2) * ‖euclideanTail w‖ ≤ (M : ℝ))
    (hrw : graphDefFn (fun q ↦ phiT₁ q + (‖q.2‖ ^ (2 * M) - E₁ q.2)) w = 0)
    (hv : StrongDual.extendRCLike (𝕜 := ℂ)
      (fderiv ℝ (graphDefFn (fun q ↦ phiT₁ q + (‖q.2‖ ^ (2 * M) - E₁ q.2))) w) v = 0) :
    0 ≤ (TauCeti.leviForm
      (graphDefFn (fun q ↦ phiT₁ q + (‖q.2‖ ^ (2 * M) - E₁ q.2))) w v v).re := by
  let rT₁ : EuclideanSpace ℂ (Fin (m + 2)) → ℝ := graphDefFn phiT₁
  let g : EuclideanSpace ℂ (Fin (m + 1)) → ℝ := fun z' ↦ ‖z'‖ ^ (2 * M) - E₁ z'
  let g_pull : EuclideanSpace ℂ (Fin (m + 2)) → ℝ := g ∘ (euclideanTailCLM (m + 1))
  let r_model : EuclideanSpace ℂ (Fin (m + 2)) → ℝ :=
    graphDefFn (fun q ↦ phiT₁ q + g q.2)
  let e₀ : EuclideanSpace ℂ (Fin (m + 2)) := EuclideanSpace.single 0 1
  let z' : EuclideanSpace ℂ (Fin (m + 1)) := euclideanTail w
  let v' : EuclideanSpace ℂ (Fin (m + 1)) := euclideanTail v
  let K_g : ℝ := 4 * (2 * (M : ℝ) + K_E1)
  let K_tan : ℝ := 4 * M₁ + 1
  let K_err : ℝ := K_E2 / 2 + 2 * M₂ * K_g * K_tan + M₂ * K_g ^ 2 / 2
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hrT₁_an : AnalyticOnNhd ℝ rT₁ (ball 0 ρ₂) := analyticOnNhd_graphDefFn hphiT₁_an
  have hr_model_split : ∀ u, r_model u = rT₁ u + g_pull u := fun u ↦ by
    simp [r_model, rT₁, g_pull, euclideanTailCLM]; ring
  let w₀ : EuclideanSpace ℂ (Fin (m + 2)) := w + ((g z' : ℝ) : ℂ) • e₀
  have hrT₁_w₀ : rT₁ w₀ = 0 := by
    have h1 := graphDefFn_add_real_single_zero phiT₁ w (g z')
    change rT₁ w₀ = rT₁ w + g z' at h1
    have hsp := hr_model_split w
    change r_model w = rT₁ w + g z' at hsp
    rw [h1, ← hsp]; exact hrw
  let a : ℂ := StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ rT₁ w) e₀
  have ha_ne : a ≠ 0 := norm_pos_iff.mp (by linarith)
  have hg_an_z' : AnalyticAt ℝ g z' :=
    (analyticOnNhd_norm_pow_two_mul M z' (mem_univ _)).sub (hE₁_an z' hz'_ρ₂)
  have hgp_has : HasFDerivAt g_pull
      ((fderiv ℝ g z').comp ((euclideanTailCLM (m + 1)).restrictScalars ℝ)) w :=
    hg_an_z'.differentiableAt.hasFDerivAt.comp w
      ((euclideanTailCLM (m + 1)).restrictScalars ℝ).hasFDerivAt
  have hgp_fd : fderiv ℝ g_pull w =
      (fderiv ℝ g z').comp ((euclideanTailCLM (m + 1)).restrictScalars ℝ) := hgp_has.fderiv
  have hrm_fd : fderiv ℝ r_model w = fderiv ℝ rT₁ w + fderiv ℝ g_pull w := by
    have h1 := (hrT₁_an w hw_ρ₂).differentiableAt.hasFDerivAt.add hgp_has
    have hsplit : r_model = rT₁ + g_pull := funext hr_model_split
    rw [hsplit, h1.fderiv, hgp_fd]
  let lam : ℂ := -(StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ g z') v') / a
  let v_tan : EuclideanSpace ℂ (Fin (m + 2)) := v - lam • e₀
  have hgp_ext : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ g_pull w) v =
      StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ g z') v' := by
    rw [hgp_fd, StrongDual.extendRCLike_apply, StrongDual.extendRCLike_apply]
    apply Complex.ext <;> simp [v', euclideanTailCLM]
  have hv_tan_ker : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ rT₁ w₀) v_tan = 0 := by
    rw [fderiv_graphDefFn_add_real_single_zero w (g z')]
    have hadd : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ r_model w) v =
        StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ rT₁ w) v +
        StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ g_pull w) v := by
      rw [hrm_fd, StrongDual.extendRCLike_apply, StrongDual.extendRCLike_apply,
        StrongDual.extendRCLike_apply]
      simp only [add_apply, map_add]
      ring
    rw [hadd, hgp_ext] at hv
    simp only [v_tan, map_sub, map_smul, smul_eq_mul]
    change StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ rT₁ w) v - lam * a = 0
    dsimp only [lam]
    rw [div_mul_cancel₀ _ ha_ne]
    linear_combination hv
  have hlevi_tan_nn : 0 ≤ (TauCeti.leviForm rT₁ w v_tan v_tan).re := by
    rw [← leviForm_graphDefFn_add_real_single_zero w (g z')]
    exact hrT₁_levi w₀ hw₀_ρ₂ hrT₁_w₀ v_tan hv_tan_ker
  have hfd_g_bnd : ‖fderiv ℝ g z'‖ ≤ (2 * (M : ℝ) + K_E1) * ‖z'‖ ^ (2 * M - 1) := by
    have hsub_fd : fderiv ℝ g z' =
        fderiv ℝ (fun u : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖u‖ ^ (2 * M)) z' - fderiv ℝ E₁ z' :=
      ((analyticOnNhd_norm_pow_two_mul M z' (mem_univ _)).differentiableAt.hasFDerivAt.sub
        (hE₁_an z' hz'_ρ₂).differentiableAt.hasFDerivAt).fderiv
    rw [hsub_fd]
    have h1 := norm_fderiv_norm_pow_two_mul_le hM_pos z'
    calc ‖fderiv ℝ (fun u ↦ ‖u‖ ^ (2 * M)) z' - fderiv ℝ E₁ z'‖
        ≤ ‖fderiv ℝ (fun u ↦ ‖u‖ ^ (2 * M)) z'‖ + ‖fderiv ℝ E₁ z'‖ := norm_sub_le _ _
      _ ≤ 2 * (M : ℝ) * ‖z'‖ ^ (2 * M - 1) + K_E1 * ‖z'‖ ^ (2 * M - 1) := add_le_add h1 hE1_le
      _ = (2 * (M : ℝ) + K_E1) * ‖z'‖ ^ (2 * M - 1) := by ring
  have hinv_a : (‖a‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  have hlam_bnd : ‖lam‖ ≤ K_g * ‖z'‖ ^ (2 * M - 1) * ‖v'‖ := by
    have hext_bnd := norm_extendRCLike_le (fderiv ℝ g z') v'
    dsimp only [lam]
    rw [norm_div, norm_neg]
    calc ‖StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ g z') v'‖ / ‖a‖
        = ‖StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ g z') v'‖ * (‖a‖)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (2 * ‖fderiv ℝ g z'‖ * ‖v'‖) * 2 :=
          mul_le_mul hext_bnd hinv_a (inv_nonneg.mpr (norm_nonneg a)) (by positivity)
      _ = 4 * ‖fderiv ℝ g z'‖ * ‖v'‖ := by ring
      _ ≤ 4 * ((2 * (M : ℝ) + K_E1) * ‖z'‖ ^ (2 * M - 1)) * ‖v'‖ := by
          have := mul_le_mul_of_nonneg_left hfd_g_bnd (show (0 : ℝ) ≤ 4 by norm_num)
          exact mul_le_mul_of_nonneg_right this (norm_nonneg v')
      _ = K_g * ‖z'‖ ^ (2 * M - 1) * ‖v'‖ := by dsimp only [K_g]; ring
  have hv_tan_tail : euclideanTail v_tan = v' := by
    ext j
    simp [euclideanTail_def, v_tan, v', e₀]
  have hv_tan_bnd : ‖v_tan‖ ≤ K_tan * ‖v'‖ := by
    have hdecomp : v_tan = (v_tan.ofLp 0) • e₀ + tangInc m v' := by
      apply (normalSplitCLE (m + 1)).injective
      apply Prod.ext
      · simp [e₀]
      · have h1 : (normalSplitCLE (m + 1) ((v_tan.ofLp 0) • e₀ + tangInc m v')).2 = v' := by
          have h2 : euclideanTail ((v_tan.ofLp 0) • e₀ + tangInc m v') = v' := by
            ext j
            have h3 := congrArg (fun u : EuclideanSpace ℂ (Fin (m + 1)) ↦ u.ofLp j)
              (euclideanTail_tangInc m v')
            simp only [euclideanTail_def] at h3 ⊢
            simpa [e₀] using h3
          exact h2
        exact hv_tan_tail.trans h1.symm
    have hker0 : (v_tan.ofLp 0) * a +
        StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ rT₁ w) (tangInc m v') = 0 := by
      rw [fderiv_graphDefFn_add_real_single_zero w (g z')] at hv_tan_ker
      conv_lhs at hv_tan_ker => rw [hdecomp]
      simpa [map_add, map_smul, smul_eq_mul, a] using hv_tan_ker
    have htang_norm : ‖tangInc m v'‖ ≤ ‖v'‖ := by
      have hsq : ‖tangInc m v'‖ ^ 2 = ‖v'‖ ^ 2 := by
        rw [norm_sq_eq_norm_zero_sq_add_norm_euclideanTail_sq]
        simp
      nlinarith [norm_nonneg (tangInc m v'), norm_nonneg v']
    have hv0_bnd : ‖v_tan.ofLp 0‖ ≤ 4 * M₁ * ‖v'‖ := by
      have heq : v_tan.ofLp 0 =
          -(StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ rT₁ w) (tangInc m v')) / a := by
        apply eq_div_of_mul_eq ha_ne
        linear_combination hker0
      rw [heq, norm_div, norm_neg]
      have hext_t : ‖StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ rT₁ w) (tangInc m v')‖ ≤
          2 * M₁ * ‖v'‖ := by
        calc ‖StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ rT₁ w) (tangInc m v')‖
            ≤ 2 * ‖fderiv ℝ rT₁ w‖ * ‖tangInc m v'‖ :=
              norm_extendRCLike_le (fderiv ℝ rT₁ w) (tangInc m v')
          _ ≤ 2 * M₁ * ‖v'‖ := by
              have h1 := mul_le_mul_of_nonneg_left hM₁_w (show (0 : ℝ) ≤ 2 by norm_num)
              exact mul_le_mul h1 htang_norm (norm_nonneg _) (by positivity)
      calc ‖StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ rT₁ w) (tangInc m v')‖ / ‖a‖
          = ‖StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ rT₁ w) (tangInc m v')‖ * (‖a‖)⁻¹ :=
            div_eq_mul_inv _ _
        _ ≤ (2 * M₁ * ‖v'‖) * 2 :=
            mul_le_mul hext_t hinv_a (inv_nonneg.mpr (norm_nonneg a)) (by positivity)
        _ = 4 * M₁ * ‖v'‖ := by ring
    calc ‖v_tan‖ = ‖(v_tan.ofLp 0) • e₀ + tangInc m v'‖ := by rw [← hdecomp]
      _ ≤ ‖(v_tan.ofLp 0) • e₀‖ + ‖tangInc m v'‖ := norm_add_le _ _
      _ ≤ 4 * M₁ * ‖v'‖ + ‖v'‖ := by
          rw [norm_smul, he₀_norm, mul_one]; exact add_le_add hv0_bnd htang_norm
      _ = K_tan * ‖v'‖ := by dsimp only [K_tan]; ring
  have hlevi_split : (TauCeti.leviForm r_model w v v).re =
      (TauCeti.leviForm rT₁ w v v).re +
      (TauCeti.leviForm (fun u : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖u‖ ^ (2 * M)) z' v' v').re -
      (TauCeti.leviForm E₁ z' v' v').re := by
    have hsplit : r_model = rT₁ + g_pull := funext hr_model_split
    have hgp_cd : ContDiffAt ℝ 2 g_pull w :=
      hg_an_z'.contDiffAt.comp w
        ((euclideanTailCLM (m + 1)).restrictScalars ℝ).contDiff.contDiffAt
    have hadd := TauCeti.leviForm_add (hrT₁_an w hw_ρ₂).contDiffAt hgp_cd
    have hgp_levi : TauCeti.leviForm g_pull w v v = TauCeti.leviForm g z' v' v' := by
      have hc := TauCeti.leviForm_comp_apply (f := g) (g := euclideanTailCLM (m + 1)) (b := w)
        hg_an_z'.contDiffAt (euclideanTailCLM (m + 1)).contDiff.contDiffAt v v
      simpa [g_pull, z', v', euclideanTailCLM] using hc
    have hg_sub : TauCeti.leviForm g z' v' v' =
        TauCeti.leviForm (fun u : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖u‖ ^ (2 * M)) z' v' v' -
        TauCeti.leviForm E₁ z' v' v' := by
      have h1 : g = (fun u ↦ ‖u‖ ^ (2 * M)) + (-E₁) := funext fun u ↦ sub_eq_add_neg _ _
      have hneg_cd : ContDiffAt ℝ 2 (-E₁) z' := (hE₁_an z' hz'_ρ₂).contDiffAt.neg
      have h2 := TauCeti.leviForm_add
        ((analyticOnNhd_norm_pow_two_mul M z' (mem_univ _)).contDiffAt) hneg_cd
      rw [h1, h2]
      simp only [LinearMap.add_apply, TauCeti.leviForm_neg, LinearMap.neg_apply, sub_eq_add_neg]
    rw [hsplit, hadd]
    simp only [LinearMap.add_apply, hgp_levi, hg_sub, Complex.add_re, Complex.sub_re]
    ring
  have hlevi_rT₁_exp : (TauCeti.leviForm rT₁ w v v).re =
      (TauCeti.leviForm rT₁ w v_tan v_tan).re +
      2 * (conj lam * TauCeti.leviForm rT₁ w e₀ v_tan).re +
      ‖lam‖ ^ 2 * (TauCeti.leviForm rT₁ w e₀ e₀).re := by
    have hv_eq : v = v_tan + lam • e₀ := by simp [v_tan]
    conv_lhs => rw [hv_eq]
    exact re_leviForm_add_smul (hrT₁_an w hw_ρ₂).contDiffAt v_tan e₀ lam
  have hcross_le : ‖TauCeti.leviForm rT₁ w e₀ v_tan‖ ≤ M₂ * ‖v_tan‖ := by
    simpa [he₀_norm, mul_one] using norm_leviForm_le hM₂_w (x := e₀) (y := v_tan)
  have hdiag_le : |(TauCeti.leviForm rT₁ w e₀ e₀).re| ≤ M₂ / 2 := by
    have h1 := ContinuousLinearMap.abs_re_leviForm_toBilinForm_apply_self_le
      (fderiv ℝ (fderiv ℝ rT₁) w) e₀
    rw [← TauCeti.leviForm_def, he₀_norm, one_pow, mul_one] at h1
    linarith
  have hE2_le : |(TauCeti.leviForm E₁ z' v' v').re| ≤
      K_E2 / 2 * ‖z'‖ ^ (2 * M - 1) * ‖v'‖ ^ 2 := by
    have h1 := ContinuousLinearMap.abs_re_leviForm_toBilinForm_apply_self_le
      (fderiv ℝ (fderiv ℝ E₁) z') v'
    rw [← TauCeti.leviForm_def] at h1
    calc |(TauCeti.leviForm E₁ z' v' v').re|
        ≤ ‖fderiv ℝ (fderiv ℝ E₁) z'‖ * ‖v'‖ ^ 2 / 2 := h1
      _ ≤ (K_E2 * ‖z'‖ ^ (2 * M - 1)) * ‖v'‖ ^ 2 / 2 := by
          have := mul_le_mul_of_nonneg_right hE2_bnd (sq_nonneg ‖v'‖); linarith
      _ = K_E2 / 2 * ‖z'‖ ^ (2 * M - 1) * ‖v'‖ ^ 2 := by ring
  change 0 ≤ (TauCeti.leviForm r_model w v v).re
  rw [hlevi_split, hlevi_rT₁_exp]
  exact model_perturbation_levi_combine hM_pos (by dsimp only [K_g]; positivity)
    (norm_nonneg z') hz'_le1 (norm_nonneg v') hlevi_tan_nn
    (re_leviForm_norm_pow_two_mul hM_pos z' v') hlam_bnd
    (hcross_le.trans (mul_le_mul_of_nonneg_left hv_tan_bnd hM₂_pos.le))
    hdiag_le hE2_le hK_lt_M

private lemma model_perturbation_levi {m M : ℕ} (hM_pos : 1 ≤ M)
    {ρ₂ : ℝ} (hρ₂_pos : 0 < ρ₂)
    {phiT₁ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hphiT₁_an : AnalyticOnNhd ℝ phiT₁ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ₂))
    (hphiT₁d : fderiv ℝ phiT₁ (0, 0) = 0)
    (hrT₁_levi : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ₂, graphDefFn phiT₁ w = 0 →
      ∀ v : EuclideanSpace ℂ (Fin (m + 2)),
        StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (graphDefFn phiT₁) w) v = 0 →
        0 ≤ (TauCeti.leviForm (graphDefFn phiT₁) w v v).re)
    {E₁ : EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hE₁_an : AnalyticOnNhd ℝ E₁ (ball (0 : EuclideanSpace ℂ (Fin (m + 1))) ρ₂))
    (hE₁0 : E₁ 0 = 0)
    (hE₁_O : Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1))))
      E₁ (fun z' ↦ ‖z'‖ ^ (2 * M + 1)))
    (hE₁_fd_O : Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1))))
      (fderiv ℝ E₁) (fun z' ↦ ‖z'‖ ^ (2 * M)))
    (hE₁_fd2_O : Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1))))
      (fderiv ℝ (fderiv ℝ E₁)) (fun z' ↦ ‖z'‖ ^ (2 * M - 1))) :
    ∃ (ρ₃ K_E0 : ℝ), 0 < ρ₃ ∧ ρ₃ < ρ₂ ∧ ρ₃ ≤ 1 ∧ 0 ≤ K_E0 ∧
      (∀ z' ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 1))) ρ₃, |E₁ z'| ≤ K_E0 * ‖z'‖ ^ (2 * M)) ∧
      (∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ₃,
        graphDefFn (fun q ↦ phiT₁ q + (‖q.2‖ ^ (2 * M) - E₁ q.2)) w = 0 →
        ∀ v : EuclideanSpace ℂ (Fin (m + 2)),
          StrongDual.extendRCLike (𝕜 := ℂ)
            (fderiv ℝ (graphDefFn (fun q ↦ phiT₁ q + (‖q.2‖ ^ (2 * M) - E₁ q.2))) w) v = 0 →
          0 ≤ (TauCeti.leviForm
            (graphDefFn (fun q ↦ phiT₁ q + (‖q.2‖ ^ (2 * M) - E₁ q.2))) w v v).re) := by
  let rT₁ : EuclideanSpace ℂ (Fin (m + 2)) → ℝ := graphDefFn phiT₁
  let g : EuclideanSpace ℂ (Fin (m + 1)) → ℝ := fun z' ↦ ‖z'‖ ^ (2 * M) - E₁ z'
  have hrT₁_an : AnalyticOnNhd ℝ rT₁ (ball 0 ρ₂) := analyticOnNhd_graphDefFn hphiT₁_an
  obtain ⟨C_E0, hC_E0_ev⟩ := Asymptotics.isBigO_iff.mp hE₁_O
  obtain ⟨ρ_E0, hρ_E0_pos, hρ_E0⟩ := Metric.eventually_nhds_iff_ball.mp hC_E0_ev
  obtain ⟨C_E1, hC_E1_ev⟩ := Asymptotics.isBigO_iff.mp hE₁_fd_O
  obtain ⟨ρ_E1, hρ_E1_pos, hρ_E1⟩ := Metric.eventually_nhds_iff_ball.mp hC_E1_ev
  obtain ⟨C_E2, hC_E2_ev⟩ := Asymptotics.isBigO_iff.mp hE₁_fd2_O
  obtain ⟨ρ_E2, hρ_E2_pos, hρ_E2⟩ := Metric.eventually_nhds_iff_ball.mp hC_E2_ev
  let e₀ : EuclideanSpace ℂ (Fin (m + 2)) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have ha0 : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ rT₁ 0) e₀ = 1 := by
    have h0_eq : fderiv ℝ rT₁ 0 e₀ = 1 :=
      fderiv_graphDefFn_single_zero hphiT₁_an (mem_ball_self hρ₂_pos)
    rw [StrongDual.extendRCLike_apply, RCLike.I_to_complex, h0_eq]
    have h1 : fderiv ℝ rT₁ 0 (I • e₀) = 0 := by
      have hphiT₁_fd0 : HasFDerivAt phiT₁
          (0 : (ℝ × EuclideanSpace ℂ (Fin (m + 1))) →L[ℝ] ℝ)
          (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) := by
        rw [← hphiT₁d]
        exact (hphiT₁_an 0 (mem_ball_self hρ₂_pos)).differentiableAt.hasFDerivAt
      let reProj : EuclideanSpace ℂ (Fin (m + 2)) →L[ℝ] ℝ :=
        Complex.reCLM.comp
          ((EuclideanSpace.proj (0 : Fin (m + 2)) :
            EuclideanSpace ℂ (Fin (m + 2)) →L[ℂ] ℂ).restrictScalars ℝ)
      have hcomp := reProj.hasFDerivAt.add
        (hphiT₁_fd0.comp (0 : EuclideanSpace ℂ (Fin (m + 2))) (imTailCLM m).hasFDerivAt)
      have hsame : fderiv ℝ rT₁ 0 = reProj := by
        rw [show rT₁ = (fun w ↦ reProj w) + (phiT₁ ∘ imTailCLM m) from rfl, hcomp.fderiv]
        ext v; simp
      rw [hsame]; simp [reProj, e₀]
    rw [h1]; simp
  have ha_cont : ContinuousAt
      (fun w ↦ StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ rT₁ w) e₀) 0 := by
    have hfd_cont : ContinuousAt (fderiv ℝ rT₁) 0 :=
      (hrT₁_an 0 (mem_ball_self hρ₂_pos)).contDiffAt.continuousAt_fderiv one_ne_zero
    have hre : ContinuousAt (fun w ↦ fderiv ℝ rT₁ w e₀) 0 :=
      hfd_cont.clm_apply continuousAt_const
    have him : ContinuousAt (fun w ↦ fderiv ℝ rT₁ w (I • e₀)) 0 :=
      hfd_cont.clm_apply continuousAt_const
    have hfun : (fun w ↦ StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ rT₁ w) e₀) =
        fun w ↦ (fderiv ℝ rT₁ w e₀ : ℂ) - I * (fderiv ℝ rT₁ w (I • e₀) : ℂ) := by
      funext w; rw [StrongDual.extendRCLike_apply, RCLike.I_to_complex]; rfl
    rw [hfun]
    exact (Complex.continuous_ofReal.continuousAt.comp hre).sub
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp him))
  have ha0_gt : (1 / 2 : ℝ) < ‖StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ rT₁ 0) e₀‖ := by
    rw [ha0, norm_one]; norm_num
  obtain ⟨ρ_a, hρ_a_pos, hρ_a⟩ := Metric.eventually_nhds_iff_ball.mp
    (ha_cont.norm.eventually (Ioi_mem_nhds ha0_gt))
  let ρ_c : ℝ := ρ₂ / 2
  have hρ_c_pos : 0 < ρ_c := half_pos hρ₂_pos
  have hsub_c : closedBall (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ_c ⊆ ball 0 ρ₂ :=
    closedBall_subset_ball (half_lt_self hρ₂_pos)
  have hcd2_rT₁ : ContDiffOn ℝ 2 rT₁ (ball 0 ρ₂) := hrT₁_an.contDiffOn isOpen_ball.uniqueDiffOn
  obtain ⟨wM1, _, hwM1⟩ := (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ_c
    ).exists_isMaxOn ⟨0, mem_closedBall_self hρ_c_pos.le⟩
    ((hcd2_rT₁.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).continuousOn.norm.mono hsub_c)
  obtain ⟨wM2, _, hwM2⟩ := (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ_c
    ).exists_isMaxOn ⟨0, mem_closedBall_self hρ_c_pos.le⟩
    (((hcd2_rT₁.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).fderiv_of_isOpen isOpen_ball
      (m := 0) le_rfl).continuousOn.norm.mono hsub_c)
  let M₁ : ℝ := max 1 ‖fderiv ℝ rT₁ wM1‖
  let M₂ : ℝ := max 1 ‖fderiv ℝ (fderiv ℝ rT₁) wM2‖
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K_E0 : ℝ := max C_E0 0
  let K_E1 : ℝ := max C_E1 0
  let K_E2 : ℝ := max C_E2 0
  let K_err : ℝ := K_E2 / 2 + 2 * M₂ * (4 * (2 * (M : ℝ) + K_E1)) * (4 * M₁ + 1) +
    M₂ * (4 * (2 * (M : ℝ) + K_E1)) ^ 2 / 2
  have hK_err_pos : 0 < K_err + 1 := by positivity
  have hg_cont0 : ContinuousAt g 0 :=
    ((analyticOnNhd_norm_pow_two_mul M 0 (mem_univ _)).sub (hE₁_an 0 (mem_ball_self hρ₂_pos))
      ).continuousAt
  have hg0 : g 0 = 0 := by simp [g, hE₁0, zero_pow (by omega : 2 * M ≠ 0)]
  obtain ⟨ρ_g, hρ_g_pos, hρ_g⟩ := Metric.eventually_nhds_iff_ball.mp
    (hg_cont0.tendsto.eventually
      (by rw [hg0]; exact Metric.ball_mem_nhds (0 : ℝ) (half_pos hρ_c_pos)))
  let ρ₃ : ℝ := min (min (min (ρ_c / 2) ρ_a) (min ρ_E0 ρ_E1))
    (min (min ρ_E2 ρ_g) (min 1 ((M : ℝ) / (K_err + 1))))
  have hρ₃_pos : 0 < ρ₃ := by
    have h1 : (0 : ℝ) < (M : ℝ) / (K_err + 1) := div_pos (by positivity) hK_err_pos
    exact lt_min (lt_min (lt_min (half_pos hρ_c_pos) hρ_a_pos) (lt_min hρ_E0_pos hρ_E1_pos))
      (lt_min (lt_min hρ_E2_pos hρ_g_pos) (lt_min zero_lt_one h1))
  have hρ₃_le_c : ρ₃ ≤ ρ_c / 2 :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hρ₃_le_a : ρ₃ ≤ ρ_a := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hρ₃_le_E0 : ρ₃ ≤ ρ_E0 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρ₃_le_E1 : ρ₃ ≤ ρ_E1 :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hρ₃_le_E2 : ρ₃ ≤ ρ_E2 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hρ₃_le_g : ρ₃ ≤ ρ_g := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hρ₃_le_1 : ρ₃ ≤ 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρ₃_le_M : ρ₃ ≤ (M : ℝ) / (K_err + 1) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hρ₃_lt : ρ₃ < ρ₂ := by
    have : ρ_c / 2 < ρ₂ := by dsimp only [ρ_c]; linarith
    exact hρ₃_le_c.trans_lt this
  refine ⟨ρ₃, K_E0, hρ₃_pos, hρ₃_lt, hρ₃_le_1, le_max_right _ _, ?_, ?_⟩
  · intro z' hz'
    have hz'_lt : ‖z'‖ < ρ₃ := mem_ball_zero_iff.mp hz'
    have hz'_le1 : ‖z'‖ ≤ 1 := (hz'_lt.trans_le hρ₃_le_1).le
    have hraw := hρ_E0 z' (mem_ball_zero_iff.mpr (hz'_lt.trans_le hρ₃_le_E0))
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] at hraw
    calc |E₁ z'| ≤ C_E0 * ‖z'‖ ^ (2 * M + 1) := hraw
      _ ≤ K_E0 * ‖z'‖ ^ (2 * M + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg _) _)
      _ ≤ K_E0 * ‖z'‖ ^ (2 * M) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (norm_nonneg _) hz'_le1 (by omega)) (le_max_right _ _)
  · intro w hw hrw v hv
    have hw_lt : ‖w‖ < ρ₃ := mem_ball_zero_iff.mp hw
    have hz'_lt : ‖euclideanTail w‖ < ρ₃ := (norm_euclideanTail_le w).trans_lt hw_lt
    have hz'_le1 : ‖euclideanTail w‖ ≤ 1 := (hz'_lt.trans_le hρ₃_le_1).le
    have hw_c : w ∈ closedBall 0 ρ_c :=
      mem_closedBall_zero_iff.mpr (hw_lt.le.trans (hρ₃_le_c.trans (by linarith)))
    have hw₀_ρ₂ : w + ((g (euclideanTail w) : ℝ) : ℂ) • e₀ ∈ ball 0 ρ₂ := by
      have hg_lt : |g (euclideanTail w)| < ρ_c / 2 := by
        simpa [Real.dist_eq, sub_zero] using
          hρ_g (euclideanTail w) (mem_ball_zero_iff.mpr (hz'_lt.trans_le hρ₃_le_g))
      rw [mem_ball_zero_iff]
      calc ‖w + ((g (euclideanTail w) : ℝ) : ℂ) • e₀‖
          ≤ ‖w‖ + ‖((g (euclideanTail w) : ℝ) : ℂ) • e₀‖ := norm_add_le _ _
        _ = ‖w‖ + |g (euclideanTail w)| := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, he₀_norm, mul_one]
        _ < ρ_c / 2 + ρ_c / 2 := add_lt_add (hw_lt.trans_le hρ₃_le_c) hg_lt
        _ = ρ_c := by ring
        _ < ρ₂ := half_lt_self hρ₂_pos
    have hE1_le : ‖fderiv ℝ E₁ (euclideanTail w)‖ ≤ K_E1 * ‖euclideanTail w‖ ^ (2 * M - 1) := by
      have hraw := hρ_E1 (euclideanTail w) (mem_ball_zero_iff.mpr (hz'_lt.trans_le hρ₃_le_E1))
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] at hraw
      calc ‖fderiv ℝ E₁ (euclideanTail w)‖ ≤ C_E1 * ‖euclideanTail w‖ ^ (2 * M) := hraw
        _ ≤ K_E1 * ‖euclideanTail w‖ ^ (2 * M) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg _) _)
        _ ≤ K_E1 * ‖euclideanTail w‖ ^ (2 * M - 1) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (norm_nonneg _) hz'_le1 (by omega)) (le_max_right _ _)
    have hE2_bnd : ‖fderiv ℝ (fderiv ℝ E₁) (euclideanTail w)‖ ≤
        K_E2 * ‖euclideanTail w‖ ^ (2 * M - 1) := by
      have hraw := hρ_E2 (euclideanTail w) (mem_ball_zero_iff.mpr (hz'_lt.trans_le hρ₃_le_E2))
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] at hraw
      exact hraw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg _) _))
    have hK_lt_M : K_err * ‖euclideanTail w‖ ≤ (M : ℝ) := by
      have h1 : ‖euclideanTail w‖ ≤ (M : ℝ) / (K_err + 1) := hz'_lt.le.trans hρ₃_le_M
      have h2 := (le_div_iff₀ hK_err_pos).mp h1
      nlinarith [norm_nonneg (euclideanTail w)]
    exact model_perturbation_levi_point hM_pos hM₁_pos hM₂_pos (le_max_right _ _)
      hphiT₁_an hrT₁_levi hE₁_an (hsub_c hw_c) (mem_ball_zero_iff.mpr (hz'_lt.trans hρ₃_lt))
      hz'_le1 hw₀_ρ₂ (hρ_a w (mem_ball_zero_iff.mpr (hw_lt.trans_le hρ₃_le_a)))
      ((hwM1 hw_c).trans (le_max_right _ _)) ((hwM2 hw_c).trans (le_max_right _ _))
      hE1_le hE2_bnd hK_lt_M hrw hv

private lemma model_extract_taylor {m L M : ℕ} (hm : m ≤ 1) (hM_ge_L1 : L + 1 ≤ M)
    {Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))} {p : EuclideanSpace ℂ (Fin (m + 2))}
    (G : GraphNormalForm m L Ω p)
    {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁)
    {φ₁ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ₁_an : AnalyticOnNhd ℝ φ₁ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ₁))
    (hφ₁0 : φ₁ (0, 0) = 0) (hφ₁d : fderiv ℝ φ₁ (0, 0) = 0)
    (hφ₁_levi : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ₁,
      graphDefFn φ₁ w = 0 → ∀ v : EuclideanSpace ℂ (Fin (m + 2)),
        StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (graphDefFn φ₁) w) v = 0 →
        0 ≤ (TauCeti.leviForm (graphDefFn φ₁) w v v).re)
    (hO_diff : Asymptotics.IsBigO (𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))))
      (fun q ↦ G.φ q - φ₁ q) (fun q ↦ ‖q‖ ^ (2 * L + 1))) :
    ∃ (H : EuclideanSpace ℂ (Fin (m + 1)) → ℂ) (R_poly H_poly : BivarMixedPoly)
      (k : ℕ) (ρ₂ : ℝ),
      AnalyticOnNhd ℂ H univ ∧ H 0 = 0 ∧ fderiv ℂ H 0 = 0 ∧
      0 < ρ₂ ∧ ρ₂ ≤ ρ₁ ∧
      (∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ₂, holoShearInv H w ∈ ball 0 ρ₁) ∧
      AnalyticOnNhd ℝ (shearedGraph φ₁ H) (ball 0 ρ₂) ∧
      shearedGraph φ₁ H (0, 0) = 0 ∧ fderiv ℝ (shearedGraph φ₁ H) (0, 0) = 0 ∧
      (∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ₂,
        graphDefFn (shearedGraph φ₁ H) w = 0 →
        ∀ v : EuclideanSpace ℂ (Fin (m + 2)),
          StrongDual.extendRCLike (𝕜 := ℂ)
            (fderiv ℝ (graphDefFn (shearedGraph φ₁ H)) w) v = 0 →
          0 ≤ (TauCeti.leviForm (graphDefFn (shearedGraph φ₁ H)) w v v).re) ∧
      1 ≤ k ∧ k ≤ L ∧
      IsPluriharmonicFreeBivarPoly R_poly ∧ IsPluriharmonicFreeBivarPoly H_poly ∧
      (∀ a ∈ H_poly.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k) ∧
      H_poly.support.Nonempty ∧
      (∃ z' : EuclideanSpace ℂ (Fin (m + 1)), hermitianPart H_poly (tangEmbed m z') ≠ 0) ∧
      AnalyticOnNhd ℝ (fun z' ↦ hermitianPart R_poly (tangEmbed m z')) univ ∧
      hermitianPart R_poly (tangEmbed m 0) = 0 ∧
      IsRealHomogeneous (m + 1) (2 * k : ℝ) (fun z' ↦ hermitianPart H_poly (tangEmbed m z')) ∧
      IsPlurisubharmonicOn (fun z' ↦ (hermitianPart H_poly (tangEmbed m z') : EReal)) univ ∧
      IsPlurisubharmonicOn (fun zw ↦ (hermitianPart H_poly zw : EReal)) univ ∧
      Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1))))
        (fun z' ↦ hermitianPart R_poly (tangEmbed m z') - hermitianPart H_poly (tangEmbed m z'))
        (fun z' ↦ ‖z'‖ ^ (2 * k + 1)) ∧
      Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1))))
        (fun z' ↦ shearedGraph φ₁ H (0, z') - hermitianPart R_poly (tangEmbed m z'))
        (fun z' ↦ ‖z'‖ ^ (2 * M + 1)) := by
  classical
  obtain ⟨H, Q, hH_an, hH0, hHd, hQ_props, hO_sheared⟩ :=
    exists_holoShear_elim hm hρ₁ hφ₁_an hφ₁0 hφ₁d (2 * M)
  let phiT₁ := shearedGraph φ₁ H
  let rT₁ := graphDefFn phiT₁
  obtain ⟨ρ₂', hρ₂'_pos, hρ₂'_le, _, hphiT₁_an', hphiT₁0, hphiT₁d⟩ :=
    shearedGraph_props hρ₁ hφ₁_an hφ₁0 hφ₁d hH_an hH0 hHd
  have hinv_cont : Continuous (holoShearInv H) :=
    continuousOn_univ.mp (analyticOnNhd_holoShearInv hH_an).continuousOn
  have hinv_zero : holoShearInv H 0 = 0 := by
    apply (normalSplitCLE (m + 1)).injective
    rw [show holoShearInv H 0 =
      (normalSplitCLE (m + 1)).symm ((0 : EuclideanSpace ℂ (Fin (m + 2))).ofLp 0 -
        H (euclideanTail (0 : EuclideanSpace ℂ (Fin (m + 2)))),
        euclideanTail (0 : EuclideanSpace ℂ (Fin (m + 2)))) from rfl]
    apply Prod.ext <;> simp [hH0]
  obtain ⟨δ_inv, hδ_inv_pos, hδ_inv_maps⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hinv_cont.continuousAt.tendsto.eventually (by
      rw [hinv_zero]; exact isOpen_ball.mem_nhds (mem_ball_self hρ₁))))
  let ρ₂ : ℝ := min ρ₂' δ_inv
  have hρ₂_pos : 0 < ρ₂ := lt_min hρ₂'_pos hδ_inv_pos
  have hρ₂_le' : ρ₂ ≤ ρ₂' := min_le_left _ _
  have hρ₂_le : ρ₂ ≤ ρ₁ := hρ₂_le'.trans hρ₂'_le
  have hphiT₁_an : AnalyticOnNhd ℝ phiT₁ (ball 0 ρ₂) :=
    hphiT₁_an'.mono (Metric.ball_subset_ball hρ₂_le')
  have hinv_maps : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ₂,
      holoShearInv H w ∈ ball 0 ρ₁ := fun w hw ↦
    hδ_inv_maps w (Metric.ball_subset_ball (min_le_right _ _) hw)
  have hrT₁_eq : ∀ w, rT₁ w = graphDefFn φ₁ (holoShearInv H w) :=
    fun w ↦ (graphDefFn_comp_holoShearInv φ₁ H w).symm
  have hrT₁_levi : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ₂, rT₁ w = 0 →
      ∀ v : EuclideanSpace ℂ (Fin (m + 2)),
        StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ rT₁ w) v = 0 →
        0 ≤ (TauCeti.leviForm rT₁ w v v).re := by
    intro w hw hrw v hv
    have hcomp_eq : rT₁ = graphDefFn φ₁ ∘ holoShearInv H := funext hrT₁_eq
    have hw1 : holoShearInv H w ∈ ball 0 ρ₁ := hinv_maps w hw
    have hr1_cd : ContDiffAt ℝ 2 (graphDefFn φ₁) (holoShearInv H w) :=
      (analyticOnNhd_graphDefFn hφ₁_an _ hw1).contDiffAt
    have hinv_an : AnalyticAt ℂ (holoShearInv H) w :=
      analyticOnNhd_holoShearInv hH_an w (mem_univ _)
    have hlevi_eq := TauCeti.leviForm_comp_apply hr1_cd hinv_an.contDiffAt v v
    rw [← hcomp_eq] at hlevi_eq
    rw [hlevi_eq]
    refine hφ₁_levi (holoShearInv H w) hw1 (hrT₁_eq w ▸ hrw) (fderiv ℂ (holoShearInv H) w v) ?_
    have hfd_comp : fderiv ℝ rT₁ w = (fderiv ℝ (graphDefFn φ₁) (holoShearInv H w)).comp
        ((fderiv ℂ (holoShearInv H) w).restrictScalars ℝ) := by
      have h1 := ((analyticOnNhd_graphDefFn hφ₁_an _ hw1).differentiableAt.hasFDerivAt).comp w
        (hinv_an.differentiableAt.restrictScalars ℝ).hasFDerivAt
      rw [← hcomp_eq] at h1
      rw [h1.fderiv, hinv_an.differentiableAt.fderiv_restrictScalars ℝ]
    have hext : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ rT₁ w) v =
        StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (graphDefFn φ₁) (holoShearInv H w))
          (fderiv ℂ (holoShearInv H) w v) := by
      rw [hfd_comp, StrongDual.extendRCLike_apply, StrongDual.extendRCLike_apply]
      apply Complex.ext <;> simp [map_smul]
    rwa [← hext]
  -- Some `Q j` (`2 ≤ j ≤ 2 * L`) is nonzero on `tangEmbed m` (by D'Angelo `1`-type).
  have hex_nz : ∃ j ∈ Finset.Icc 2 (2 * L),
      ∃ z' : EuclideanSpace ℂ (Fin (m + 1)), hermitianPart (Q j) (tangEmbed m z') ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum_O : Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1))))
        (fun z' ↦ ∑ j ∈ Finset.Icc 2 (2 * M), hermitianPart (Q j) (tangEmbed m z'))
        (fun z' ↦ ‖z'‖ ^ (2 * L + 1)) := by
      rw [show (fun z' ↦ ∑ j ∈ Finset.Icc 2 (2 * M), hermitianPart (Q j) (tangEmbed m z')) =
          ∑ j ∈ Finset.Icc 2 (2 * M), fun z' ↦ hermitianPart (Q j) (tangEmbed m z') from
        funext fun z' ↦ (Finset.sum_apply z' (Finset.Icc 2 (2 * M))
          (fun j z' ↦ hermitianPart (Q j) (tangEmbed m z'))).symm]
      refine Asymptotics.IsBigO.sum fun j hj ↦ ?_
      by_cases hjL : j ≤ 2 * L
      · have h0 : (fun z' ↦ hermitianPart (Q j) (tangEmbed m z')) = 0 :=
          funext fun z' ↦ hall j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, hjL⟩) z'
        rw [h0]
        exact Asymptotics.isBigO_zero _ _
      · have hO_j := hermitianPart_isBigO_pow (fun a ha ↦ ((hQ_props j hj).2.1 a ha).ge)
        have hO_comp : Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1))))
            (fun z' ↦ hermitianPart (Q j) (tangEmbed m z')) (fun z' ↦ ‖tangEmbed m z'‖ ^ j) :=
          hO_j.comp_tendsto (by
            simpa using (tangEmbed m).continuous.tendsto (0 : EuclideanSpace ℂ (Fin (m + 1))))
        have hO_norm : Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1))))
            (fun z' ↦ ‖tangEmbed m z'‖ ^ j) (fun z' ↦ ‖z'‖ ^ j) := by
          rw [Asymptotics.isBigO_iff]
          refine ⟨‖tangEmbed m‖ ^ j, Eventually.of_forall fun z' ↦ ?_⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
            Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _), ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) ((tangEmbed m).le_opNorm z') j
        have hO_pow : Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1))))
            (fun z' ↦ ‖z'‖ ^ j) (fun z' ↦ ‖z'‖ ^ (2 * L + 1)) := by
          rw [Asymptotics.isBigO_iff]
          refine ⟨1, Metric.eventually_nhds_iff_ball.mpr ⟨1, zero_lt_one, fun z' hz' ↦ ?_⟩⟩
          have hz1 : ‖z'‖ ≤ 1 := (mem_ball_zero_iff.mp hz').le
          rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
            Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
          exact pow_le_pow_of_le_one (norm_nonneg _) hz1 (by omega)
        exact (hO_comp.trans hO_norm).trans hO_pow
    have hO_tail : Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1))))
        (fun z' ↦ phiT₁ (0, z')) (fun z' ↦ ‖z'‖ ^ (2 * L + 1)) := by
      have hO_2M : Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1))))
          (fun z' ↦ ‖z'‖ ^ (2 * M + 1)) (fun z' ↦ ‖z'‖ ^ (2 * L + 1)) := by
        rw [Asymptotics.isBigO_iff]
        refine ⟨1, Metric.eventually_nhds_iff_ball.mpr ⟨1, zero_lt_one, fun z' hz' ↦ ?_⟩⟩
        have hz1 : ‖z'‖ ≤ 1 := (mem_ball_zero_iff.mp hz').le
        rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
          Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact pow_le_pow_of_le_one (norm_nonneg _) hz1 (by omega)
      simpa using (hO_sheared.trans hO_2M).add hsum_O
    let e₁' : EuclideanSpace ℂ (Fin (m + 1)) := EuclideanSpace.single 0 1
    have he₁'_norm : ‖e₁'‖ = 1 := by simp [e₁']
    let γ : ℂ → EuclideanSpace ℂ (Fin (m + 2)) :=
      fun ζ ↦ holoShearInv H (tangInc m (ζ • e₁'))
    have hlin_an : AnalyticAt ℂ (fun ζ : ℂ ↦ tangInc m (ζ • e₁')) 0 :=
      ((tangInc m).analyticAt 0).comp_of_eq
        ((analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).smul analyticAt_const) (by simp)
    have hγ_an : AnalyticAt ℂ γ 0 :=
      (analyticOnNhd_holoShearInv hH_an 0 (mem_univ _)).comp_of_eq hlin_an (by simp)
    have hγ0 : γ 0 = 0 := by simp only [γ, zero_smul, map_zero, hinv_zero]
    have hinv_fd0 : HasFDerivAt (holoShearInv H)
        (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (m + 2)))) 0 := by
      have hHeq : holoShearInv H = fun w ↦ w -
          (ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single 0 1)
            (H (euclideanTailCLM (m + 1) w)) := by
        funext w
        apply (normalSplitCLE (m + 1)).injective
        rw [show holoShearInv H w = (normalSplitCLE (m + 1)).symm
          (w.ofLp 0 - H (euclideanTail w), euclideanTail w) from rfl]
        apply Prod.ext
        · simp [euclideanTailCLM, PiLp.sub_apply, PiLp.smul_apply]
        · ext j
          simp [euclideanTailCLM, euclideanTail_def, PiLp.sub_apply, PiLp.smul_apply]
      rw [hHeq]
      have hH_fd0 : HasFDerivAt H (0 : EuclideanSpace ℂ (Fin (m + 1)) →L[ℂ] ℂ)
          (euclideanTailCLM (m + 1) 0) := by
        rw [map_zero, ← hHd]; exact (hH_an 0 (mem_univ _)).differentiableAt.hasFDerivAt
      have hHtail : HasFDerivAt (fun w ↦ H (euclideanTailCLM (m + 1) w))
          ((0 : EuclideanSpace ℂ (Fin (m + 1)) →L[ℂ] ℂ).comp (euclideanTailCLM (m + 1))) 0 :=
        hH_fd0.comp 0 (euclideanTailCLM (m + 1)).hasFDerivAt
      have hcomp := ((ContinuousLinearMap.id ℂ ℂ).smulRight
        (EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ))).hasFDerivAt.comp 0 hHtail
      exact ((hasFDerivAt_id (0 : EuclideanSpace ℂ (Fin (m + 2)))).sub hcomp).congr_fderiv
        (by ext v; simp)
    have hγ_deriv : HasDerivAt γ (tangInc m e₁') 0 := by
      have hline : HasDerivAt (fun ζ : ℂ ↦ tangInc m (ζ • e₁')) (tangInc m e₁') 0 :=
        (tangInc m).hasFDerivAt.comp_hasDerivAt 0
          (by simpa using (hasDerivAt_id (0 : ℂ)).smul_const e₁')
      exact (show HasFDerivAt (holoShearInv H)
        (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (m + 2))))
        (tangInc m ((0 : ℂ) • e₁')) by simpa using hinv_fd0).comp_hasDerivAt 0 hline
    have hγ_deriv_ne : deriv γ 0 ≠ 0 := by
      rw [hγ_deriv.deriv]
      intro h0
      have := congrArg euclideanTail h0
      simp only [euclideanTail_tangInc, euclideanTail_zero] at this
      exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [he₁'_norm] using congrArg norm this)
    have hγ_ord : analyticOrderAt γ 0 = ((1 : ℕ) : ℕ∞) := by
      rw [hγ_an.analyticOrderAt_eq_natCast]
      refine ⟨dslope γ 0, hγ_an.dslope 0, by rwa [dslope_same],
        Eventually.of_forall fun ζ ↦ ?_⟩
      simpa [sub_zero, pow_one, hγ0] using (sub_smul_dslope γ 0 ζ).symm
    have hγ_nt : analyticOrderAt γ 0 ≠ ⊤ := by rw [hγ_ord]; exact ENat.natCast_ne_top 1
    have hγ_nat : analyticOrderNatAt γ 0 = 1 := by rw [analyticOrderNatAt, hγ_ord]; rfl
    have hO_φ₁γ : Asymptotics.IsBigO (𝓝 (0 : ℂ)) (fun ζ ↦ graphDefFn φ₁ (γ ζ))
        (fun ζ : ℂ ↦ ‖ζ‖ ^ (2 * L + 1)) := by
      have heq : (fun ζ ↦ graphDefFn φ₁ (γ ζ)) = fun ζ ↦ phiT₁ (0, ζ • e₁') := funext fun ζ ↦ by
        rw [← hrT₁_eq]; simp [rT₁]
      rw [heq]
      have ht : Tendsto (fun ζ : ℂ ↦ ζ • e₁') (𝓝 (0 : ℂ))
          (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1)))) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).smul_const e₁'
      simpa [Function.comp_def, norm_smul, he₁'_norm] using hO_tail.comp_tendsto ht
    have hγ_O1 : Asymptotics.IsBigO (𝓝 (0 : ℂ)) (fun ζ ↦ imTailCLM m (γ ζ)) (fun ζ : ℂ ↦ ‖ζ‖) := by
      have hfd := (imTailCLM m).hasFDerivAt.comp 0
        (hγ_an.differentiableAt.restrictScalars ℝ).hasFDerivAt
      have h0 : imTailCLM m (γ 0) = 0 := by simp [hγ0]
      simpa [h0, sub_zero] using hfd.isBigO_sub.norm_right
    have hO_diff_γ : Asymptotics.IsBigO (𝓝 (0 : ℂ))
        (fun ζ ↦ G.φ (imTailCLM m (γ ζ)) - φ₁ (imTailCLM m (γ ζ)))
        (fun ζ : ℂ ↦ ‖ζ‖ ^ (2 * L + 1)) := by
      have ht_im : Tendsto (fun ζ ↦ imTailCLM m (γ ζ)) (𝓝 (0 : ℂ))
          (𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1)))) := by
        have hcont : ContinuousAt (fun ζ ↦ imTailCLM m (γ ζ)) 0 :=
          (imTailCLM m).continuous.continuousAt.comp hγ_an.continuousAt
        have h0 : imTailCLM m (γ 0) = (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) := by simp [hγ0]
        simpa [h0] using hcont.tendsto
      exact (hO_diff.comp_tendsto ht_im).trans (hγ_O1.norm_left.pow (2 * L + 1))
    have hO_Gγ : Asymptotics.IsBigO (𝓝 (0 : ℂ))
        (fun ζ ↦ ((γ ζ).ofLp 0).re + G.φ (((γ ζ).ofLp 0).im, euclideanTail (γ ζ)))
        (fun ζ : ℂ ↦ ‖ζ‖ ^ (2 * L + 1)) := by
      have heq : (fun ζ ↦ ((γ ζ).ofLp 0).re + G.φ (((γ ζ).ofLp 0).im, euclideanTail (γ ζ))) =
          fun ζ ↦ graphDefFn φ₁ (γ ζ) + (G.φ (imTailCLM m (γ ζ)) - φ₁ (imTailCLM m (γ ζ))) := by
        funext ζ; simp only [graphDefFn_apply, imTailCLM_apply]; ring
      rw [heq]; exact hO_φ₁γ.add hO_diff_γ
    have hbound := G.htype γ hγ_an hγ0 hγ_nt (2 * L + 1) hO_Gγ
    rw [hγ_nat] at hbound; push_cast at hbound; linarith
  -- Minimal nonzero degree `d_min = 2 * k` (`1 ≤ k ≤ L`) and PSH of `H_low`.
  let S_nz : Finset ℕ := (Finset.Icc 2 (2 * L)).filter
    fun j ↦ ∃ z' : EuclideanSpace ℂ (Fin (m + 1)), hermitianPart (Q j) (tangEmbed m z') ≠ 0
  have hS_ne : S_nz.Nonempty := by
    obtain ⟨j, hj, hnz⟩ := hex_nz
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hnz⟩⟩
  let d_min : ℕ := S_nz.min' hS_ne
  have hd_mem : d_min ∈ S_nz := Finset.min'_mem S_nz hS_ne
  have hd_Icc : d_min ∈ Finset.Icc 2 (2 * L) := (Finset.mem_filter.mp hd_mem).1
  have hd_ge2 : 2 ≤ d_min := (Finset.mem_Icc.mp hd_Icc).1
  have hd_le2L : d_min ≤ 2 * L := (Finset.mem_Icc.mp hd_Icc).2
  have hd_le2M : d_min ≤ 2 * M := by omega
  have hd_nz : ∃ z' : EuclideanSpace ℂ (Fin (m + 1)),
      hermitianPart (Q d_min) (tangEmbed m z') ≠ 0 := (Finset.mem_filter.mp hd_mem).2
  have hlt_zero : ∀ j ∈ Finset.Icc 2 (d_min - 1), ∀ z' : EuclideanSpace ℂ (Fin (m + 1)),
      hermitianPart (Q j) (tangEmbed m z') = 0 := by
    intro j hj z'
    by_contra hne
    have hj_Icc : j ∈ Finset.Icc 2 (2 * L) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega⟩
    have hle := Finset.min'_le S_nz j (Finset.mem_filter.mpr ⟨hj_Icc, ⟨z', hne⟩⟩)
    have := (Finset.mem_Icc.mp hj).2; omega
  let H_poly : BivarMixedPoly := Q d_min
  let H_low : EuclideanSpace ℂ (Fin (m + 1)) → ℝ := fun z' ↦ hermitianPart H_poly (tangEmbed m z')
  have hH_poly_Icc : d_min ∈ Finset.Icc 2 (2 * M) := Finset.mem_Icc.mpr ⟨hd_ge2, hd_le2M⟩
  have hH_poly_pf : IsPluriharmonicFreeBivarPoly H_poly := (hQ_props d_min hH_poly_Icc).1
  have hH_poly_deg : ∀ a ∈ H_poly.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = d_min :=
    (hQ_props d_min hH_poly_Icc).2.1
  have hH_poly_m0 : m = 0 → ∀ a ∈ H_poly.support, a.2.2.1 = 0 ∧ a.2.2.2 = 0 :=
    (hQ_props d_min hH_poly_Icc).2.2
  have hH_low_an : AnalyticOnNhd ℝ H_low univ := fun z' _ ↦
    (analyticOnNhd_hermitianPart H_poly _ (mem_univ _)).comp
      (((tangEmbed m).restrictScalars ℝ).analyticAt z')
  have hH_low_hom : ∀ t : ℝ, 0 < t → ∀ z', H_low (t • z') = t ^ d_min * H_low z' := by
    intro t ht z'
    have hsm : tangEmbed m (t • z') = t • tangEmbed m z' :=
      ((tangEmbed m).restrictScalars ℝ).map_smul t z'
    dsimp only [H_low]; rw [hsm]
    simpa [Real.rpow_natCast] using
      isRealHomogeneous_hermitianPart hH_poly_deg t ht.le (tangEmbed m z')
  let R_poly : BivarMixedPoly := ∑ j ∈ Finset.Icc d_min (2 * M), Q j
  let R : EuclideanSpace ℂ (Fin (m + 1)) → ℝ := fun z' ↦ hermitianPart R_poly (tangEmbed m z')
  have hR_eq_sum : ∀ z', R z' =
      ∑ j ∈ Finset.Icc d_min (2 * M), hermitianPart (Q j) (tangEmbed m z') := fun z' ↦
    hermitianPart_finset_sum _ Q (tangEmbed m z')
  have hsum_eq_R : ∀ z', ∑ j ∈ Finset.Icc 2 (2 * M), hermitianPart (Q j) (tangEmbed m z') =
      R z' := fun z' ↦ by
    rw [hR_eq_sum]
    have hsplit : Finset.Icc 2 (2 * M) =
        Finset.Icc 2 (d_min - 1) ∪ Finset.Icc d_min (2 * M) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 2 (d_min - 1)) (Finset.Icc d_min (2 * M)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_Icc] at hj1 hj2; omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_eq_zero fun j hj ↦ hlt_zero j hj z', zero_add]
  have hR_sub_H_O : Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1))))
      (fun z' ↦ R z' - H_low z') (fun z' ↦ ‖z'‖ ^ (d_min + 1)) := by
    have heq : (fun z' ↦ R z' - H_low z') =
        ∑ j ∈ Finset.Icc (d_min + 1) (2 * M), fun z' ↦ hermitianPart (Q j) (tangEmbed m z') := by
      funext z'
      rw [Finset.sum_apply, hR_eq_sum]
      have hcons : Finset.Icc d_min (2 * M) = insert d_min (Finset.Icc (d_min + 1) (2 * M)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hcons, Finset.sum_insert (by simp)]
      simp [H_low, H_poly]
    rw [heq]
    refine Asymptotics.IsBigO.sum fun j hj ↦ ?_
    have hj_full : j ∈ Finset.Icc 2 (2 * M) :=
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega, (Finset.mem_Icc.mp hj).2⟩
    have hO_j := hermitianPart_isBigO_pow (fun a ha ↦ ((hQ_props j hj_full).2.1 a ha).ge)
    have hO_comp : Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1))))
        (fun z' ↦ hermitianPart (Q j) (tangEmbed m z')) (fun z' ↦ ‖tangEmbed m z'‖ ^ j) :=
      hO_j.comp_tendsto (by
        simpa using (tangEmbed m).continuous.tendsto (0 : EuclideanSpace ℂ (Fin (m + 1))))
    have hO_norm : Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1))))
        (fun z' ↦ ‖tangEmbed m z'‖ ^ j) (fun z' ↦ ‖z'‖ ^ j) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨‖tangEmbed m‖ ^ j, Eventually.of_forall fun z' ↦ ?_⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
        Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((tangEmbed m).le_opNorm z') j
    have hO_pow : Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1))))
        (fun z' ↦ ‖z'‖ ^ j) (fun z' ↦ ‖z'‖ ^ (d_min + 1)) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, Metric.eventually_nhds_iff_ball.mpr ⟨1, zero_lt_one, fun z' hz' ↦ ?_⟩⟩
      have hz1 : ‖z'‖ ≤ 1 := (mem_ball_zero_iff.mp hz').le
      rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
        Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact pow_le_pow_of_le_one (norm_nonneg _) hz1 (Finset.mem_Icc.mp hj).1
    exact (hO_comp.trans hO_norm).trans hO_pow
  have hE₁_O : Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1))))
      (fun z' ↦ phiT₁ (0, z') - R z') (fun z' ↦ ‖z'‖ ^ (2 * M + 1)) := by
    have heq : (fun z' ↦ phiT₁ (0, z') - R z') = fun z' ↦
        phiT₁ (0, z') - ∑ j ∈ Finset.Icc 2 (2 * M), hermitianPart (Q j) (tangEmbed m z') :=
      funext fun z' ↦ by rw [hsum_eq_R]
    rw [heq]; exact hO_sheared
  have hphiT₁_sub_H_O : Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1))))
      (fun z' ↦ phiT₁ (0, z') - H_low z') (fun z' ↦ ‖z'‖ ^ (d_min + 1)) := by
    have heq : (fun z' ↦ phiT₁ (0, z') - H_low z') =
        fun z' ↦ (phiT₁ (0, z') - R z') + (R z' - H_low z') := by
      funext z'; ring
    rw [heq]
    have hO_pow : Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1))))
        (fun z' ↦ ‖z'‖ ^ (2 * M + 1)) (fun z' ↦ ‖z'‖ ^ (d_min + 1)) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, Metric.eventually_nhds_iff_ball.mpr ⟨1, zero_lt_one, fun z' hz' ↦ ?_⟩⟩
      have hz1 : ‖z'‖ ≤ 1 := (mem_ball_zero_iff.mp hz').le
      rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
        Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact pow_le_pow_of_le_one (norm_nonneg _) hz1 (by omega)
    exact (hE₁_O.trans hO_pow).add hR_sub_H_O
  have hH_low_psh : IsPlurisubharmonicOn (fun z' ↦ (H_low z' : EReal)) univ :=
    isPlurisubharmonicOn_lowestHomogeneous hd_ge2 hρ₂_pos hphiT₁_an hphiT₁0 hrT₁_levi
      hH_low_an hH_low_hom hphiT₁_sub_H_O
  have hH_poly_psh : IsPlurisubharmonicOn (fun zw ↦ (hermitianPart H_poly zw : EReal)) univ := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · have hpull : (fun zw ↦ (hermitianPart H_poly zw : EReal)) =
          fun zw ↦ (H_low (tangProj 0 zw) : EReal) := by
        funext zw; simp only [H_low, tangEmbed_tangProj_zero]; congr 1
        exact hermitianPart_onlyFirst (hH_poly_m0 rfl) zw
      rw [hpull]
      exact (hH_low_psh.comp_continuousLinearMap (tangProj 0)).mono (subset_univ _)
    · have hid : (fun zw ↦ (hermitianPart H_poly zw : EReal)) = fun zw ↦ (H_low zw : EReal) := by
        funext zw; simp [H_low, tangEmbed_one]
      rw [hid]; exact hH_low_psh
  have hd_even : Even d_min := by
    by_contra hnot
    rw [Nat.not_even_iff_odd] at hnot
    obtain ⟨z', hz'⟩ := hd_nz
    exact hz' (hermitianPart_eq_zero_of_odd_psh hH_poly_pf hH_poly_deg hnot hH_poly_psh
      (tangEmbed m z'))
  obtain ⟨k, hk_eq⟩ := hd_even
  have hd_eq_2k : d_min = 2 * k := by omega
  have hH_poly_supp_ne : H_poly.support.Nonempty := by
    obtain ⟨z', hz'⟩ := hd_nz
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hemp
    exact hz' (by rw [show Q d_min = H_poly from rfl, hemp, hermitianPart_zero])
  have hR_an : AnalyticOnNhd ℝ R univ := fun z' _ ↦
    (analyticOnNhd_hermitianPart R_poly _ (mem_univ _)).comp
      (((tangEmbed m).restrictScalars ℝ).analyticAt z')
  have hR0 : R 0 = 0 := by
    rw [hR_eq_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_full : j ∈ Finset.Icc 2 (2 * M) :=
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega, (Finset.mem_Icc.mp hj).2⟩
    have hhom := isRealHomogeneous_hermitianPart (hQ_props j hj_full).2.1 2 zero_le_two 0
    simp only [smul_zero] at hhom
    have hpow : (2 : ℝ) ^ (j : ℝ) ≠ 1 := by
      rw [Real.rpow_natCast]
      have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ j :=
        pow_le_pow_right₀ (by norm_num) (Finset.mem_Icc.mp hj_full).1
      linarith
    have hmul : ((2 : ℝ) ^ (j : ℝ) - 1) * hermitianPart (Q j) 0 = 0 := by linarith
    rw [map_zero]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hpow)
  refine ⟨H, R_poly, H_poly, k, ρ₂, hH_an, hH0, hHd, hρ₂_pos, hρ₂_le, hinv_maps,
    hphiT₁_an, hphiT₁0, hphiT₁d, hrT₁_levi, by omega, by omega,
    isPluriharmonicFreeBivarPoly_finset_sum _ (fun j hj ↦
      (hQ_props j (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
        (Finset.mem_Icc.mp hj).2⟩)).1),
    hH_poly_pf, fun a ha ↦ (hH_poly_deg a ha).trans hd_eq_2k, hH_poly_supp_ne, hd_nz,
    hR_an, hR0, ?_, hH_low_psh, hH_poly_psh, ?_, hE₁_O⟩
  · intro t ht z'
    have hsm : tangEmbed m (t • z') = t • tangEmbed m z' :=
      ((tangEmbed m).restrictScalars ℝ).map_smul t z'
    have hhom := isRealHomogeneous_hermitianPart hH_poly_deg t ht (tangEmbed m z')
    rw [hd_eq_2k, Nat.cast_mul, Nat.cast_ofNat] at hhom
    dsimp only; rw [hsm]; exact hhom
  · rw [hd_eq_2k] at hR_sub_H_O
    exact hR_sub_H_O

/-- **Unified Master Reduction Theorem**: from a `GraphNormalForm` (`m ≤ 1`, `1 ≤ L`) and an
outward real-analytic Levi-pseudoconvex bumping `φ₁` (`φ - φ₁ ≥ c₀ (y² + ‖z'‖²)^{N_b}` and
`φ - φ₁ = O(‖(y, z')‖^{2L+1})`), constructs for every `M₀ : ℕ` a unified biholomorphic polynomial
model `(U, V, Ω_tilde, Φ_hol, Ψ_hol, R_poly, H_poly, s, k, M, C)` proving simultaneously the
unfolded `HasDFModelContainmentAt` (`m ≤ 1`) and `HasDFBivarPolyContainmentAt` (`m = 1`). -/
theorem hasDFModel_of_outward_bumping {m L : ℕ} (hm : m ≤ 1) (hL : 1 ≤ L)
    {Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))} {p : EuclideanSpace ℂ (Fin (m + 2))}
    (G : GraphNormalForm m L Ω p)
    {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁_le : ρ₁ ≤ G.ρ)
    {φ₁ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ₁_an : AnalyticOnNhd ℝ φ₁ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ₁))
    (hφ₁0 : φ₁ (0, 0) = 0) (hφ₁d : fderiv ℝ φ₁ (0, 0) = 0)
    (hφ₁_levi : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ₁,
      graphDefFn φ₁ w = 0 → ∀ v : EuclideanSpace ℂ (Fin (m + 2)),
        StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (graphDefFn φ₁) w) v = 0 →
        0 ≤ (TauCeti.leviForm (graphDefFn φ₁) w v v).re)
    (hdom : ∃ (c₀ : ℝ) (N_b : ℕ), 0 < c₀ ∧
      ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ₁,
        c₀ * (q.1 ^ 2 + ‖q.2‖ ^ 2) ^ N_b ≤ G.φ q - φ₁ q)
    (hO_diff : Asymptotics.IsBigO (𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))))
      (fun q ↦ G.φ q - φ₁ q) (fun q ↦ ‖q‖ ^ (2 * L + 1)))
    (M₀ : ℕ) :
    ∃ (U V Ω_tilde : Set (EuclideanSpace ℂ (Fin (m + 2))))
      (Φ_hol Ψ_hol : EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)))
      (R_poly H_poly : BivarMixedPoly) (s : EuclideanSpace ℂ (Fin (m + 2)) → ℝ)
      (k M : ℕ) (C : ℝ),
      IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧ AnalyticOnNhd ℂ Φ_hol U ∧
      AnalyticOnNhd ℂ Ψ_hol V ∧ Φ_hol p = 0 ∧ BijOn Φ_hol U V ∧
      (∀ z ∈ U, Ψ_hol (Φ_hol z) = z) ∧ (∀ w ∈ V, Φ_hol (Ψ_hol w) = w) ∧
      1 ≤ k ∧ k ≤ L ∧ max M₀ (L + 1) ≤ M ∧ 0 < C ∧
      IsPluriharmonicFreeBivarPoly R_poly ∧ IsPluriharmonicFreeBivarPoly H_poly ∧
      (∀ a ∈ H_poly.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k) ∧
      H_poly.support.Nonempty ∧
      (∃ z' : EuclideanSpace ℂ (Fin (m + 1)), hermitianPart H_poly (tangEmbed m z') ≠ 0) ∧
      AnalyticOnNhd ℝ (fun z' ↦ hermitianPart R_poly (tangEmbed m z')) univ ∧
      hermitianPart R_poly (tangEmbed m 0) = 0 ∧
      IsRealHomogeneous (m + 1) (2 * k : ℝ) (fun z' ↦ hermitianPart H_poly (tangEmbed m z')) ∧
      IsPlurisubharmonicOn (fun z' ↦ (hermitianPart H_poly (tangEmbed m z') : EReal)) univ ∧
      IsPlurisubharmonicOn (fun zw ↦ (hermitianPart H_poly zw : EReal)) univ ∧
      Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1))))
        (fun z' ↦ hermitianPart R_poly (tangEmbed m z') - hermitianPart H_poly (tangEmbed m z'))
        (fun z' ↦ ‖z'‖ ^ (2 * k + 1)) ∧
      AnalyticOnNhd ℝ s V ∧
      (∃ C_s : ℝ, 0 < C_s ∧ ∀ᶠ w : EuclideanSpace ℂ (Fin (m + 2)) in 𝓝 0,
        |s w| ≤ C_s * (‖w.ofLp 0‖ ^ 2 + |(w.ofLp 0).im| * ‖euclideanTail w‖)) ∧
      IsPseudoconvex Ω_tilde ∧ 0 ∈ frontier Ω_tilde ∧
      Φ_hol '' (Ω ∩ U) ⊆ Ω_tilde ∧
      Ω_tilde ∩ V = {w | w ∈ V ∧ (w.ofLp 0).re +
        hermitianPart R_poly (tangEmbed m (euclideanTail w)) +
        C * ‖euclideanTail w‖ ^ (2 * M) + s w < 0} := by
  classical
  obtain ⟨c₀, N_b, hc₀, hdom_q⟩ := hdom
  let M : ℕ := max (max M₀ (L + 1)) (N_b + 1)
  have hM_ge_max : max M₀ (L + 1) ≤ M := le_max_left _ _
  have hM_ge_L1 : L + 1 ≤ M := (le_max_right M₀ (L + 1)).trans hM_ge_max
  have hM_ge_Nb1 : N_b + 1 ≤ M := le_max_right _ _
  have hM_pos : 1 ≤ M := by omega
  obtain ⟨H, R_poly, H_poly, k, ρ₂, hH_an, hH0, _, hρ₂_pos, _, hinv_maps,
      hphiT₁_an, hphiT₁0, hphiT₁d, hrT₁_levi, hk_ge1, hk_leL, hR_pf, hH_pf,
      hH_deg, hH_supp, hd_nz, hR_an, hR0, hH_hom, hH_low_psh, hH_poly_psh,
      hR_sub_H_O, hE₁_O⟩ :=
    model_extract_taylor hm hM_ge_L1 G hρ₁ hφ₁_an hφ₁0 hφ₁d hφ₁_levi hO_diff
  let phiT₁ := shearedGraph φ₁ H
  let rT₁ := graphDefFn phiT₁
  let R : EuclideanSpace ℂ (Fin (m + 1)) → ℝ := fun z' ↦ hermitianPart R_poly (tangEmbed m z')
  let E₁ : EuclideanSpace ℂ (Fin (m + 1)) → ℝ := fun z' ↦ phiT₁ (0, z') - R z'
  have hE₁_an : AnalyticOnNhd ℝ E₁ (ball 0 ρ₂) := fun z' hz' ↦ by
    have hq : ((0 : ℝ), z') ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ₂ := by
      simpa [mem_ball_zero_iff, Prod.norm_def] using hz'
    exact (hphiT₁_an _ hq).comp_of_eq (analyticAt_const.prod (analyticAt_id (𝕜 := ℝ) (z := z'))) rfl
      |>.sub (hR_an z' (mem_univ _))
  have hE₁_derivs := analyticAt_deriv_isBigO_of_isBigO
    (hE₁_an 0 (mem_ball_self hρ₂_pos)) (by omega : 2 ≤ 2 * M + 1) hE₁_O
  have hE₁0 : E₁ 0 = 0 := by
    dsimp only [E₁, phiT₁, R]
    rw [hphiT₁0, hR0, sub_self]
  obtain ⟨ρ₃, K_E0, hρ₃_pos, hρ₃_lt, hρ₃_le_1, hK_E0_nn, hE₁_bnd_all, hr_model_levi⟩ :=
    model_perturbation_levi hM_pos hρ₂_pos hphiT₁_an hphiT₁d hrT₁_levi hE₁_an hE₁0
      hE₁_O hE₁_derivs.1 hE₁_derivs.2
  let g : EuclideanSpace ℂ (Fin (m + 1)) → ℝ := fun z' ↦ ‖z'‖ ^ (2 * M) - E₁ z'
  let φ_model : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ := fun q ↦ phiT₁ q + g q.2
  let r_model : EuclideanSpace ℂ (Fin (m + 2)) → ℝ := graphDefFn φ_model
  let s : EuclideanSpace ℂ (Fin (m + 2)) → ℝ :=
    fun w ↦ phiT₁ ((w.ofLp 0).im, euclideanTail w) - phiT₁ (0, euclideanTail w)
  have hr_model_eq : ∀ w, r_model w = (w.ofLp 0).re + R (euclideanTail w) +
      1 * ‖euclideanTail w‖ ^ (2 * M) + s w := fun w ↦ by
    simp only [r_model, graphDefFn_apply, φ_model, g, E₁, s, one_mul]; ring
  have hr_model_split : ∀ w, r_model w = rT₁ w + g (euclideanTail w) := fun w ↦ by
    simp only [r_model, rT₁, graphDefFn_apply, φ_model]; ring
  have hφ_model_an : AnalyticOnNhd ℝ φ_model (ball 0 ρ₂) := fun q hq ↦ by
    have hq2 : q.2 ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 1))) ρ₂ := by
      rw [mem_ball_zero_iff] at hq ⊢
      exact (le_max_right ‖q.1‖ ‖q.2‖).trans_lt hq
    exact (hphiT₁_an q hq).add
      (((analyticOnNhd_norm_pow_two_mul M q.2 (mem_univ _)).sub (hE₁_an q.2 hq2)).comp
        (analyticAt_snd (𝕜 := ℝ)))
  have hr_model_an : AnalyticOnNhd ℝ r_model (ball 0 ρ₂) := analyticOnNhd_graphDefFn hφ_model_an
  have hφ_model0 : φ_model (0, 0) = 0 := by
    simp [φ_model, g, phiT₁, hphiT₁0, hE₁0, zero_pow (by omega : 2 * M ≠ 0)]
  let e₀ : EuclideanSpace ℂ (Fin (m + 2)) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hr_model0 : r_model 0 = 0 := by simp [r_model, hφ_model0]
  have hr_model_cont0 : ContinuousAt r_model 0 :=
    (hr_model_an 0 (mem_ball_self hρ₂_pos)).continuousAt
  obtain ⟨ρ_s, hρ_s_pos, hρ_s⟩ := Metric.eventually_nhds_iff_ball.mp
    (hr_model_cont0.tendsto.eventually
      (by rw [hr_model0]; exact Metric.ball_mem_nhds (0 : ℝ) (half_pos hρ₃_pos)))
  let ρ_cont : ℝ := Real.sqrt (c₀ / (1 + K_E0))
  have hρ_cont_pos : 0 < ρ_cont := Real.sqrt_pos.mpr (div_pos hc₀ (by positivity))
  let ρ_V : ℝ := min (min (ρ₃ / 3) ρ_s) ρ_cont
  have hρ_V_pos : 0 < ρ_V := lt_min (lt_min (by linarith) hρ_s_pos) hρ_cont_pos
  have hsub_V3 : closedBall (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ_V ⊆ ball 0 ρ₃ :=
    closedBall_subset_ball (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith))
  have hsub_V2 : ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ₃ ⊆ ball 0 ρ₂ :=
    ball_subset_ball hρ₃_lt.le
  have hproj_V : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ_V, r_model w < 0 →
      w + ((-r_model w : ℝ) : ℂ) • EuclideanSpace.single 0 1 ∈ ball 0 ρ₃ := by
    intro w hw _
    have hw_lt : ‖w‖ < ρ₃ / 3 :=
      (mem_ball_zero_iff.mp hw).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hw_s : w ∈ ball 0 ρ_s := mem_ball_zero_iff.mpr
      ((mem_ball_zero_iff.mp hw).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have hrw_lt : |r_model w| < ρ₃ / 2 := by simpa [Real.dist_eq, sub_zero] using hρ_s w hw_s
    rw [mem_ball_zero_iff]
    calc ‖w + ((-r_model w : ℝ) : ℂ) • e₀‖
        ≤ ‖w‖ + ‖((-r_model w : ℝ) : ℂ) • e₀‖ := norm_add_le _ _
      _ = ‖w‖ + |r_model w| := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          he₀_norm, mul_one]
      _ < ρ₃ / 3 + ρ₃ / 2 := add_lt_add hw_lt hrw_lt
      _ < ρ₃ := by linarith
  let V : Set (EuclideanSpace ℂ (Fin (m + 2))) := ball 0 ρ_V
  let Ω_tilde : Set (EuclideanSpace ℂ (Fin (m + 2))) := {w ∈ V | r_model w < 0}
  have hΩ_tilde_psc : IsPseudoconvex Ω_tilde :=
    isPseudoconvex_graph_sublevel hρ_V_pos
      ((hr_model_an.mono hsub_V2).contDiffOn isOpen_ball.uniqueDiffOn) hsub_V3
      (fun w _ t _ ↦ graphDefFn_add_real_single_zero φ_model w t) hproj_V hr_model_levi
  have h0_front : (0 : EuclideanSpace ℂ (Fin (m + 2))) ∈ frontier Ω_tilde :=
    zero_mem_frontier_graph_sublevel hρ_V_pos
      ((hr_model_an.mono hsub_V2).continuousOn.mono (ball_subset_closedBall.trans hsub_V3))
      (fun t _ ↦ by
        have h := graphDefFn_add_real_single_zero φ_model 0 t
        simpa [r_model, hφ_model0] using h)
  let Φ_hol : EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)) :=
    fun z ↦ holoShear H (G.U (z - p))
  let Ψ_hol : EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)) :=
    fun w ↦ G.U.symm (holoShearInv H w) + p
  have hΦ_an : AnalyticOnNhd ℂ Φ_hol univ := fun z _ ↦ by
    have hA : AnalyticAt ℂ (fun x ↦ G.U (x - p)) z := by
      have heq : (fun x ↦ G.U (x - p)) = fun x ↦ G.U x - G.U p := funext fun x ↦ map_sub G.U x p
      rw [heq]
      exact (G.U.toContinuousLinearEquiv.analyticAt z).sub analyticAt_const
    exact (analyticOnNhd_holoShear hH_an _ (mem_univ _)).comp hA
  have hΨ_an : AnalyticOnNhd ℂ Ψ_hol univ := fun w _ ↦
    ((G.U.symm.toContinuousLinearEquiv.analyticAt _).comp
      (analyticOnNhd_holoShearInv hH_an w (mem_univ _))).add analyticAt_const
  have hΨΦ : ∀ z, Ψ_hol (Φ_hol z) = z := fun z ↦ by
    simp [Φ_hol, Ψ_hol, holoShearInv_holoShear]
  have hΦΨ : ∀ w, Φ_hol (Ψ_hol w) = w := fun w ↦ by
    simp [Φ_hol, Ψ_hol, holoShear_holoShearInv]
  have hΦp : Φ_hol p = 0 := by
    simp only [Φ_hol, sub_self, map_zero]
    apply (normalSplitCLE (m + 1)).injective
    rw [show holoShear H 0 =
      (normalSplitCLE (m + 1)).symm ((0 : EuclideanSpace ℂ (Fin (m + 2))).ofLp 0 +
        H (euclideanTail (0 : EuclideanSpace ℂ (Fin (m + 2)))),
        euclideanTail (0 : EuclideanSpace ℂ (Fin (m + 2)))) from rfl]
    apply Prod.ext <;> simp [hH0]
  let U : Set (EuclideanSpace ℂ (Fin (m + 2))) := Φ_hol ⁻¹' V
  have hU_open : IsOpen U := isOpen_ball.preimage (continuousOn_univ.mp hΦ_an.continuousOn)
  have hpU : p ∈ U := by
    simp only [U, V, mem_preimage, hΦp]
    exact mem_ball_self hρ_V_pos
  have hBij : BijOn Φ_hol U V :=
    ⟨mapsTo_preimage Φ_hol V, fun x _ y _ hxy ↦ by
      have := congrArg Ψ_hol hxy; simpa [hΨΦ] using this,
      fun w hw ↦ ⟨Ψ_hol w, by simpa [U, hΦΨ] using hw, hΦΨ w⟩⟩
  have hcontain : Φ_hol '' (Ω ∩ U) ⊆ Ω_tilde := by
    rintro _ ⟨z, ⟨hzΩ, hzU⟩, rfl⟩
    let ξ : EuclideanSpace ℂ (Fin (m + 2)) := Φ_hol z
    have hξV : ξ ∈ V := hzU
    have hξ3 : ξ ∈ ball 0 ρ₃ := hsub_V3 (ball_subset_closedBall hξV)
    have hξ2 : ξ ∈ ball 0 ρ₂ := hsub_V2 hξ3
    let w : EuclideanSpace ℂ (Fin (m + 2)) := holoShearInv H ξ
    have hw_eq : w = G.U (z - p) := by simp [w, ξ, Φ_hol, holoShearInv_holoShear]
    have hw1 : w ∈ ball 0 ρ₁ := hinv_maps ξ hξ2
    have hwG : w ∈ ball 0 G.ρ :=
      mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hw1).trans_le hρ₁_le)
    have hrG_lt : graphDefFn G.φ w < 0 :=
      (G.hcut w hwG).mp (by simpa [hw_eq] using hzΩ)
    have hq_ball : imTailCLM m w ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ₁ :=
      imTail_mem_ball hw1
    have htail_eq : euclideanTail w = euclideanTail ξ :=
      euclideanTail_normalSplitCLE_symm _ _
    let z' : EuclideanSpace ℂ (Fin (m + 1)) := euclideanTail ξ
    have hz'_le_V : ‖z'‖ < ρ_V := (norm_euclideanTail_le ξ).trans_lt (mem_ball_zero_iff.mp hξV)
    have hz'_lt3 : ‖z'‖ < ρ₃ := hz'_le_V.trans_le
      (((min_le_left _ _).trans (min_le_left _ _)).trans (by linarith))
    have hz'_le1 : ‖z'‖ ≤ 1 := (hz'_lt3.trans_le hρ₃_le_1).le
    have hE₁_bnd : |E₁ z'| ≤ K_E0 * ‖z'‖ ^ (2 * M) :=
      hE₁_bnd_all z' (mem_ball_zero_iff.mpr hz'_lt3)
    have hdom_z' : c₀ * ‖z'‖ ^ (2 * N_b) ≤ G.φ (imTailCLM m w) - φ₁ (imTailCLM m w) := by
      have h1 := hdom_q (imTailCLM m w) hq_ball
      have hsq : ‖z'‖ ^ 2 ≤ (imTailCLM m w).1 ^ 2 + ‖(imTailCLM m w).2‖ ^ 2 := by
        simp only [imTailCLM_apply, htail_eq]
        nlinarith [sq_nonneg ((w.ofLp 0).im)]
      have hpow : ‖z'‖ ^ (2 * N_b) ≤ ((imTailCLM m w).1 ^ 2 + ‖(imTailCLM m w).2‖ ^ 2) ^ N_b := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) hsq N_b
      exact (mul_le_mul_of_nonneg_left hpow hc₀.le).trans h1
    have hrm_le : r_model ξ ≤ graphDefFn G.φ w - c₀ * ‖z'‖ ^ (2 * N_b) +
        (1 + K_E0) * ‖z'‖ ^ (2 * M) := by
      have h1 : rT₁ ξ = graphDefFn φ₁ w := (graphDefFn_comp_holoShearInv φ₁ H ξ).symm
      have h2 : graphDefFn φ₁ w =
          graphDefFn G.φ w - (G.φ (imTailCLM m w) - φ₁ (imTailCLM m w)) := by
        simp only [graphDefFn_apply, imTailCLM_apply]; ring
      have h3 : -E₁ z' ≤ K_E0 * ‖z'‖ ^ (2 * M) := by linarith [(abs_le.mp hE₁_bnd).1]
      rw [hr_model_split ξ, h1, h2]
      dsimp only [g, z'] at h3 ⊢
      linarith
    have hpow_dom : (1 + K_E0) * ‖z'‖ ^ (2 * M) ≤ c₀ * ‖z'‖ ^ (2 * N_b) := by
      have hz'_sq_le : ‖z'‖ ^ 2 ≤ c₀ / (1 + K_E0) := by
        have hle : ‖z'‖ ≤ ρ_cont := hz'_le_V.le.trans (min_le_right _ _)
        calc ‖z'‖ ^ 2 ≤ ρ_cont ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
          _ = c₀ / (1 + K_E0) := Real.sq_sqrt (div_nonneg hc₀.le (by positivity))
      have h1 : (1 + K_E0) * ‖z'‖ ^ 2 ≤ c₀ := by
        have hpos : (0 : ℝ) < 1 + K_E0 := by positivity
        have hmul := (le_div_iff₀ hpos).mp hz'_sq_le
        linarith
      have h2 : ‖z'‖ ^ (2 * M) ≤ ‖z'‖ ^ 2 * ‖z'‖ ^ (2 * N_b) := by
        rw [← pow_add]
        exact pow_le_pow_of_le_one (norm_nonneg _) hz'_le1 (by omega)
      calc (1 + K_E0) * ‖z'‖ ^ (2 * M)
          ≤ (1 + K_E0) * (‖z'‖ ^ 2 * ‖z'‖ ^ (2 * N_b)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((1 + K_E0) * ‖z'‖ ^ 2) * ‖z'‖ ^ (2 * N_b) := by ring
        _ ≤ c₀ * ‖z'‖ ^ (2 * N_b) :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg _) _)
    exact ⟨hξV, by linarith⟩
  have hs_an : AnalyticOnNhd ℝ s V := fun w hw ↦ by
    have hw2 : w ∈ ball 0 ρ₂ := hsub_V2 (hsub_V3 (ball_subset_closedBall hw))
    have hq1 : ((w.ofLp 0).im, euclideanTail w) ∈
        ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ₂ := imTail_mem_ball hw2
    have hq0 : ((0 : ℝ), euclideanTail w) ∈
        ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ₂ := by
      rw [mem_ball_zero_iff] at hw2 ⊢
      have : ‖((0 : ℝ), euclideanTail w)‖ = ‖euclideanTail w‖ := by simp [Prod.norm_def]
      rw [this]
      exact (norm_euclideanTail_le w).trans_lt hw2
    have h1 : AnalyticAt ℝ (fun u ↦ phiT₁ (imTailCLM m u)) w :=
      (hphiT₁_an _ hq1).comp_of_eq ((imTailCLM m).analyticAt w) rfl
    have h2 : AnalyticAt ℝ (fun u ↦ phiT₁ (0, euclideanTail u)) w :=
      (hphiT₁_an _ hq0).comp_of_eq
        (analyticAt_const.prod (((euclideanTailCLM (m + 1)).restrictScalars ℝ).analyticAt w)) rfl
    exact h1.sub h2
  refine ⟨U, V, Ω_tilde, Φ_hol, Ψ_hol, R_poly, H_poly, s, k, M, 1,
    hU_open, hpU, isOpen_ball, mem_ball_self hρ_V_pos, hΦ_an.mono (subset_univ _),
    hΨ_an.mono (subset_univ _), hΦp, hBij, fun z _ ↦ hΨΦ z, fun w _ ↦ hΦΨ w,
    hk_ge1, hk_leL, hM_ge_max, zero_lt_one, hR_pf, hH_pf, hH_deg, hH_supp, hd_nz,
    hR_an, hR0, hH_hom, hH_low_psh, hH_poly_psh, hR_sub_H_O, hs_an,
    isNormalRemainder_graph_slice hρ₂_pos hphiT₁_an hphiT₁d, hΩ_tilde_psc, h0_front, hcontain, ?_⟩
  ext w
  simp only [Ω_tilde, mem_inter_iff, mem_ofPred_eq, hr_model_eq]
  tauto

end MasterModelSec

end

end Complex
