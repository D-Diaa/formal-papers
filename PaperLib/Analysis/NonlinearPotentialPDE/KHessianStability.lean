/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianTruncation
import PaperLib.Analysis.NonlinearPotentialPDE.KSubharmonicComparison
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Trudinger–Wang Bounded $L^1$-to-$S_k$ Stability

This module proves the quantitative bounded $L^1$-to-$S_k$ stability estimate
(`TauCeti.PDE.bounded_L1_kHessian_stability`): for $1 \le k \le N$, $M \ge 1$, concentric balls
$B_r(x_0) \Subset B_R(x_0)$, uniformly bounded smooth $k$-admissible functions $-M \le u, v \le 0$
on $B_R(x_0)$, and $\varphi \in C_c^2(B_r(x_0))$ with $|D^2\varphi_{ij}| \le B$ ($B \ge 0$),
$$
  \Bigl|\int \varphi\,(F_k[u] - F_k[v])\Bigr|
  \le C(N, k, M, r, R)\, B\, \Bigl(\int_{B_R(x_0)} |u - v|\Bigr)^{3^{-(k-1)}}.
$$

## Main declarations

- `TauCeti.PDE.bounded_L1_kHessian_stability`: quantitative bounded $L^1$-to-$S_k$ stability
  estimate with Hölder exponent $3^{-(k-1)}$.
-/

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Matrix NNReal Topology

namespace TauCeti.PDE

section KHessianStability

open PaperLib.Analysis.NonlinearPotentialPDE

variable {N : ℕ}

/-! ### Bounded $L^1$-to-$S_k$ Stability -/

/-- Smooth $C^1$ quadratic spline $\psi_\lambda(s)$ satisfying $0 \le \psi_\lambda(s) \le s$,
$s \le \lambda + \psi_\lambda(s)$, $0 \le \psi_\lambda'(s) \le 1$, and $\psi_\lambda'(s) = 0$
for $s \le \lambda/2$. -/
private def psiSpline (lam s : ℝ) : ℝ :=
  piecewise3 (lam / 2) lam (fun _ ↦ 0) (fun t ↦ (t - lam / 2) ^ 2 / lam)
    (fun t ↦ t - 3 / 4 * lam) s

/-- Derivative of `psiSpline lam`. -/
private def psiSpline' (lam s : ℝ) : ℝ :=
  piecewise3 (lam / 2) lam (fun _ ↦ 0) (fun t ↦ 2 * (t - lam / 2) / lam) (fun _ ↦ 1) s

private lemma psiSpline_props {lam : ℝ} (hlam : 0 < lam) :
    ContDiff ℝ 1 (psiSpline lam) ∧
    (∀ s, deriv (psiSpline lam) s = psiSpline' lam s) ∧
    (∀ s, 0 ≤ psiSpline' lam s ∧ psiSpline' lam s ≤ 1) ∧
    (∀ s, s ≤ lam / 2 → psiSpline' lam s = 0) ∧
    (∀ s, 0 ≤ s → 0 ≤ psiSpline lam s ∧ psiSpline lam s ≤ s ∧ s ≤ lam + psiSpline lam s) := by
  have hab : lam / 2 < lam := half_lt_self hlam
  have hhas : ∀ s, HasDerivAt (psiSpline lam) (psiSpline' lam s) s := fun s ↦ by
    refine hasDerivAt_piecewise3 hab ?_ ?_ ?_ (by ring) (by field_simp [hlam.ne']; ring) s
    · intro t ht; simpa [psiSpline', piecewise3_of_le ht] using hasDerivAt_const t (0 : ℝ)
    · intro t ht
      have hd : HasDerivAt (fun x : ℝ ↦ (x - lam / 2) ^ 2 / lam) (2 * (t - lam / 2) / lam) t := by
        have h1 := (((hasDerivAt_id t).sub_const (lam / 2)).pow 2).div_const lam
        convert h1 using 1
        · ext x; simp [id]
        · norm_num
      by_cases htl : t ≤ lam / 2
      · have hteq : t = lam / 2 := le_antisymm htl ht.1
        have hval : psiSpline' lam t = 2 * (t - lam / 2) / lam := by
          rw [hteq, psiSpline', piecewise3_of_le le_rfl]; ring
        rw [hval]; exact hd
      · convert hd using 1; simp [psiSpline', piecewise3_of_lt_le (not_le.mp htl) ht.2]
    · intro t ht
      by_cases hteq : t = lam
      · have hval : psiSpline' lam t = 1 := by
          rw [hteq, psiSpline', piecewise3_of_lt_le hab le_rfl]
          field_simp [hlam.ne']; ring
        rw [hval]; exact (hasDerivAt_id t).sub_const (3 / 4 * lam)
      · have hnot2 : ¬ t ≤ lam := by linarith [lt_of_le_of_ne ht (Ne.symm hteq)]
        simpa [psiSpline', piecewise3_of_gt hab.le (not_le.mp hnot2)] using
          (hasDerivAt_id t).sub_const (3 / 4 * lam)
  have hcont' : Continuous (psiSpline' lam) :=
    continuous_piecewise3 hab continuous_const
      ((continuous_const.mul (continuous_id.sub continuous_const)).div_const lam)
      continuous_const (by ring) (by field_simp [hlam.ne']; ring)
  have hcd : ContDiff ℝ 1 (psiSpline lam) :=
    contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hhas s).differentiableAt,
      by rwa [show deriv (psiSpline lam) = psiSpline' lam from funext fun s ↦ (hhas s).deriv]⟩
  refine ⟨hcd, fun s ↦ (hhas s).deriv, fun s ↦ ?_,
    fun s hs ↦ by simp [psiSpline', piecewise3_of_le hs], fun s hs ↦ ?_⟩
  · by_cases h1 : s ≤ lam / 2
    · simp [psiSpline', piecewise3_of_le h1]
    · by_cases h2 : s ≤ lam
      · rw [psiSpline', piecewise3_of_lt_le (not_le.mp h1) h2]
        exact ⟨div_nonneg (by linarith) hlam.le, (div_le_one hlam).mpr (by linarith)⟩
      · rw [psiSpline', piecewise3_of_gt hab.le (not_le.mp h2)]
        exact ⟨zero_le_one, le_rfl⟩
  · by_cases h1 : s ≤ lam / 2
    · rw [psiSpline, piecewise3_of_le h1]
      exact ⟨le_rfl, hs, by linarith⟩
    · by_cases h2 : s ≤ lam
      · rw [psiSpline, piecewise3_of_lt_le (not_le.mp h1) h2]
        have hnn : 0 ≤ (s - lam / 2) ^ 2 / lam := div_nonneg (sq_nonneg _) hlam.le
        have hle : (s - lam / 2) ^ 2 / lam ≤ s := by
          rw [div_le_iff₀ hlam]
          nlinarith [sq_nonneg (s - lam)]
        exact ⟨hnn, hle, by linarith⟩
      · rw [psiSpline, piecewise3_of_gt hab.le (not_le.mp h2)]
        exact ⟨by linarith, by linarith, by linarith⟩

/-- Uniform Caccioppoli integral bounds for a uniformly bounded smooth $k$-admissible function
$w \in [-B_0, -1]$ on a ball $B_R(x_0)$ against a cutoff $\eta \in C_c^1(B_R(x_0))$. -/
private lemma cacc_uniform_bounded_kAdm {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m < k) (hkN : k ≤ N)
    {x₀ : EuclideanSpace ℝ (Fin N)} {R B₀ L : ℝ} (hB₀ : 1 ≤ B₀) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {w η : EuclideanSpace ℝ (Fin N) → ℝ},
        ContDiffOn ℝ 3 w (Metric.ball x₀ R) →
        (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian w x)) →
        (∀ x ∈ Metric.ball x₀ R, 1 ≤ -w x ∧ -w x ≤ B₀) →
        ContDiff ℝ 1 η → (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
        HasCompactSupport η → tsupport η ⊆ Metric.ball x₀ R →
        (∀ x, gradSq η x ≤ L ^ 2) →
        (∫ x in tsupport η, η x ^ (2 * m) * elemSymmMatrix m (euclidHessian w x) ∂volume ≤ C) ∧
        (∫ x in tsupport η, η x ^ (2 * m) * gradSq w x *
          elemSymmMatrix (m - 1) (euclidHessian w x) ∂volume ≤ C) ∧
        (∫ x in tsupport η, η x ^ (2 * (m + 1)) * gradSq w x ^ 2 *
          elemSymmMatrix (m - 1) (euclidHessian w x) ∂volume ≤ C) := by
  have hm_le_N : m ≤ N := by omega
  have hm1_le_N : m + 1 ≤ N := by omega
  have hhalf_lt_m : (1 / 2 : ℝ) < (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  have hhalf_lt_m1 : (1 / 2 : ℝ) < ((m + 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m + 1 by omega)
    linarith
  obtain ⟨C1, hC1_nn, hMC1⟩ := master_caccioppoli_estimate (N := N) hm1 hm_le_N hhalf_lt_m
  obtain ⟨C2, hC2_nn, hMC2⟩ := master_caccioppoli_estimate (N := N)
    (show 1 ≤ m + 1 by omega) hm1_le_N hhalf_lt_m1
  set V : ℝ := volume.real (Metric.ball x₀ R)
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  set K1 : ℝ := B₀ ^ ((m : ℝ) + 1) * (C1 * L ^ (2 * m) * (B₀ ^ (1 / 2 : ℝ) * V))
  set K2 : ℝ := B₀ ^ ((m : ℝ) + 3) * (C2 * L ^ (2 * (m + 1)) * (B₀ ^ (1 / 2 : ℝ) * V))
  refine ⟨max K1 K2, le_trans (by positivity : 0 ≤ K1) (le_max_left _ _),
    fun {w η} hw hw_adm hw_bnd hη hη_rng hη_supp hη_sub hgrad ↦ ?_⟩
  have hw_neg : ∀ x ∈ Metric.ball x₀ R, w x < 0 := fun x hx ↦ by linarith [(hw_bnd x hx).1]
  have hB₀_pos : 0 < B₀ := by linarith
  have hw_adm_m : ∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix m (euclidHessian w x) :=
    fun x hx ↦ (hw_adm x hx).mono_order (by omega)
  have hw_adm_m1 : ∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix (m + 1) (euclidHessian w x) :=
    fun x hx ↦ (hw_adm x hx).mono_order (by omega)
  have hint_half : ∫ x in tsupport η, (-w x) ^ (1 / 2 : ℝ) ∂volume ≤ B₀ ^ (1 / 2 : ℝ) * V := by
    have hcont : ContinuousOn (fun x ↦ (-w x) ^ (1 / 2 : ℝ)) (tsupport η) :=
      (hw.continuousOn.mono hη_sub).neg.rpow_const fun _ _ ↦ Or.inr (by positivity)
    have hmono := setIntegral_mono_on (hcont.integrableOn_compact hη_supp)
      (integrableOn_const (hs := (hη_supp.measure_lt_top (μ := volume)).ne))
      (isClosed_tsupport η).measurableSet fun x hx ↦
        Real.rpow_le_rpow (by linarith [(hw_bnd x (hη_sub hx)).1]) (hw_bnd x (hη_sub hx)).2
          (by positivity)
    rw [setIntegral_const, smul_eq_mul] at hmono
    have hvol : volume.real (tsupport η) ≤ V := by
      dsimp only [V]; rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono hη_sub)
    calc ∫ x in tsupport η, (-w x) ^ (1 / 2 : ℝ) ∂volume
        ≤ volume.real (tsupport η) * B₀ ^ (1 / 2 : ℝ) := hmono
      _ ≤ V * B₀ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hvol (by positivity)
      _ = B₀ ^ (1 / 2 : ℝ) * V := mul_comm _ _
  have hmc1 := hMC1 isOpen_ball hw hw_adm_m hw_neg hη (fun x ↦ (hη_rng x).1)
    hη_supp hη_sub hL hgrad
  have hmc2 := hMC2 isOpen_ball hw hw_adm_m1 hw_neg hη (fun x ↦ (hη_rng x).1)
    hη_supp hη_sub hL hgrad
  have hbound_twJ : ∀ {r j : ℕ} {P : ℝ}, 1 ≤ r → r ≤ k → j ≤ r →
      (r : ℝ) + (j : ℝ) - 1 / 2 ≤ P →
      ∫ x in tsupport η, η x ^ (2 * r) * gradSq w x ^ j *
          elemSymmMatrix (r - j) (euclidHessian w x) ∂volume ≤
        B₀ ^ P * twJ η w r j (1 / 2) := fun {r j P} hr1 hrk hjr hP ↦ by
    rw [twJ_def, ← integral_const_mul]
    have htw_int := twJ_integrableOn isOpen_ball hw hw_neg hη hη_supp hη_sub r j (1 / 2)
    have hlhs_int : IntegrableOn (fun x ↦ η x ^ (2 * r) * gradSq w x ^ j *
        elemSymmMatrix (r - j) (euclidHessian w x)) (tsupport η) volume := by
      have hc1 : ContinuousOn (fun x ↦ gradSq w x) (tsupport η) := fun x hx ↦
        (contDiffAt_gradSq ((hw.of_le (by norm_num)).contDiffAt
          (isOpen_ball.mem_nhds (hη_sub hx)))).continuousAt.continuousWithinAt
      have hc2 : ContinuousOn (fun x ↦ elemSymmMatrix (r - j) (euclidHessian w x))
          (tsupport η) := fun x hx ↦
        (contDiffAt_elemSymmMatrix_hessianMatrix
          (hw.contDiffAt (isOpen_ball.mem_nhds (hη_sub hx)))
          (r - j)).continuousAt.continuousWithinAt
      exact (((hη.continuous.pow (2 * r)).continuousOn.mul (hc1.pow j)).mul
        hc2).integrableOn_compact hη_supp
    refine setIntegral_mono_on hlhs_int (htw_int.const_mul _)
      (isClosed_tsupport η).measurableSet fun x hx ↦ ?_
    have hxB : x ∈ Metric.ball x₀ R := hη_sub hx
    have ⟨hge1, hleB⟩ := hw_bnd x hxB
    have h1 : (1 : ℝ) ≤ B₀ ^ P * (-w x) ^ ((1 / 2 : ℝ) - (r : ℝ) - (j : ℝ)) := by
      have hexp_nn : 0 ≤ (r : ℝ) + (j : ℝ) - 1 / 2 := by
        have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        linarith [Nat.cast_nonneg (α := ℝ) j]
      have hpow1 : (-w x) ^ ((r : ℝ) + (j : ℝ) - 1 / 2) ≤ B₀ ^ ((r : ℝ) + (j : ℝ) - 1 / 2) :=
        Real.rpow_le_rpow (by linarith) hleB hexp_nn
      have hpow2 : B₀ ^ ((r : ℝ) + (j : ℝ) - 1 / 2) ≤ B₀ ^ P :=
        Real.rpow_le_rpow_of_exponent_le hB₀ hP
      have hmul : (-w x) ^ ((r : ℝ) + (j : ℝ) - 1 / 2) *
          (-w x) ^ ((1 / 2 : ℝ) - (r : ℝ) - (j : ℝ)) = 1 := by
        rw [← Real.rpow_add (by linarith : 0 < -w x),
          show (r : ℝ) + (j : ℝ) - 1 / 2 + ((1 / 2 : ℝ) - (r : ℝ) - (j : ℝ)) = 0 by ring,
          Real.rpow_zero]
      have hle := mul_le_mul_of_nonneg_right (hpow1.trans hpow2)
        (Real.rpow_nonneg (by linarith : 0 ≤ -w x) ((1 / 2 : ℝ) - (r : ℝ) - (j : ℝ)))
      linarith
    have hfac_nn : 0 ≤ η x ^ (2 * r) * gradSq w x ^ j *
        elemSymmMatrix (r - j) (euclidHessian w x) :=
      mul_nonneg (mul_nonneg (pow_nonneg (hη_rng x).1 _) (pow_nonneg (gradSq_nonneg w x) j))
        (elemSymmMatrix_nonneg_of_adm (by omega) (hw_adm x hxB))
    have h2 := mul_le_mul_of_nonneg_left h1 hfac_nn
    linarith [show η x ^ (2 * r) * gradSq w x ^ j * elemSymmMatrix (r - j) (euclidHessian w x) *
        (B₀ ^ P * (-w x) ^ ((1 / 2 : ℝ) - (r : ℝ) - (j : ℝ))) =
      B₀ ^ P * (η x ^ (2 * r) * (-w x) ^ ((1 / 2 : ℝ) - (r : ℝ) - (j : ℝ)) *
        gradSq w x ^ j * elemSymmMatrix (r - j) (euclidHessian w x)) by ring]
  have hmc1_K : ∑ j ∈ Finset.range (m + 1), twJ η w m j (1 / 2) ≤
      C1 * L ^ (2 * m) * (B₀ ^ (1 / 2 : ℝ) * V) :=
    hmc1.trans (mul_le_mul_of_nonneg_left hint_half (by positivity))
  have hmc2_K : ∑ j ∈ Finset.range (m + 1 + 1), twJ η w (m + 1) j (1 / 2) ≤
      C2 * L ^ (2 * (m + 1)) * (B₀ ^ (1 / 2 : ℝ) * V) :=
    hmc2.trans (mul_le_mul_of_nonneg_left hint_half (by positivity))
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hbound_twJ (r := m) (j := 0) (P := (m : ℝ) + 1)
      hm1 (by omega) (by omega) (by push_cast; linarith)
    simp only [pow_zero, mul_one, Nat.sub_zero] at h0
    have hsing : twJ η w m 0 (1 / 2) ≤ ∑ j ∈ Finset.range (m + 1), twJ η w m j (1 / 2) :=
      Finset.single_le_sum (fun j _ ↦ twJ_nonneg (k := m) (r := m) (j := j) (by omega)
        hw_adm_m hw_neg (fun x ↦ (hη_rng x).1) hη_sub _) (Finset.mem_range.mpr (by omega))
    exact (h0.trans (mul_le_mul_of_nonneg_left (hsing.trans hmc1_K) (by positivity))).trans
      (le_max_left K1 K2)
  · have h1 := hbound_twJ (r := m) (j := 1) (P := (m : ℝ) + 1)
      hm1 (by omega) hm1 (by push_cast; linarith)
    simp only [pow_one] at h1
    have hsing : twJ η w m 1 (1 / 2) ≤ ∑ j ∈ Finset.range (m + 1), twJ η w m j (1 / 2) :=
      Finset.single_le_sum (fun j _ ↦ twJ_nonneg (k := m) (r := m) (j := j) (by omega)
        hw_adm_m hw_neg (fun x ↦ (hη_rng x).1) hη_sub _) (Finset.mem_range.mpr (by omega))
    exact (h1.trans (mul_le_mul_of_nonneg_left (hsing.trans hmc1_K) (by positivity))).trans
      (le_max_left K1 K2)
  · have h2 := hbound_twJ (r := m + 1) (j := 2) (P := (m : ℝ) + 3)
      (by omega) (by omega) (by omega) (by push_cast; linarith)
    rw [show m + 1 - 2 = m - 1 by omega] at h2
    have hsing : twJ η w (m + 1) 2 (1 / 2) ≤
        ∑ j ∈ Finset.range (m + 1 + 1), twJ η w (m + 1) j (1 / 2) :=
      Finset.single_le_sum (fun j _ ↦ twJ_nonneg (k := m + 1) (r := m + 1) (j := j) (by omega)
        hw_adm_m1 hw_neg (fun x ↦ (hη_rng x).1) hη_sub _) (Finset.mem_range.mpr (by omega))
    exact (h2.trans (mul_le_mul_of_nonneg_left (hsing.trans hmc2_K) (by positivity))).trans
      (le_max_right K1 K2)

/-- Squared Cauchy–Schwarz inequality for a real symmetric positive semidefinite matrix. -/
private lemma sq_dotProduct_mulVec_le_of_posSemidef {T : Matrix (Fin N) (Fin N) ℝ}
    (hT : T.PosSemidef) (u v : Fin N → ℝ) :
    (u ⬝ᵥ (T *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (T *ᵥ u)) * (v ⬝ᵥ (T *ᵥ v)) := by
  have hu0 : 0 ≤ u ⬝ᵥ (T *ᵥ u) := by
    simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hT).2 u
  have hv0 : 0 ≤ v ⬝ᵥ (T *ᵥ v) := by
    simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hT).2 v
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_dotProduct_mulVec_le_of_posSemidef hT u v) 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt hu0, Real.sq_sqrt hv0] at h1

/-- Pointwise bound for the cutoff-gradient term in the inductive stability step. -/
private lemma stability_induct_termA {k m : ℕ} (hmk : m < k)
    {T : Matrix (Fin N) (Fin N) ℝ} (hT_psd : T.PosSemidef)
    {S ηval gval M L lam θ gZ : ℝ}
    (hS_nn : 0 ≤ S) (hη01 : 0 ≤ ηval ∧ ηval ≤ 1) (hg0 : 0 ≤ gval ∧ gval ≤ M + 1)
    (hM_nn : 0 ≤ M) (hlam : 0 < lam) (hθ : 0 < θ) (hgZ_nn : 0 ≤ gZ)
    {vη vZ : Fin N → ℝ}
    (hqη : vη ⬝ᵥ (T *ᵥ vη) ≤ (N : ℝ) * S * L ^ 2)
    (hqZ : vZ ⬝ᵥ (T *ᵥ vZ) ≤ (N : ℝ) * S * gZ) :
    |2 * (k : ℝ) * ηval ^ (2 * k - 1) * psiSpline lam gval * (vη ⬝ᵥ (T *ᵥ vZ))| ≤
      (k : ℝ) * (N : ℝ) * L ^ 2 / θ * (gval * S) +
      θ * ((k : ℝ) * (N : ℝ) * (M + 1) * (ηval ^ (2 * m) * gZ * S)) := by
  have hψ0 := (psiSpline_props hlam).2.2.2.2 gval hg0.1
  have hquad_nn : 0 ≤ vZ ⬝ᵥ (T *ᵥ vZ) := by
    simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hT_psd).2 vZ
  have hcoef_nn : 0 ≤ 2 * (k : ℝ) * ηval ^ (2 * k - 1) * psiSpline lam gval :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg k))
      (pow_nonneg hη01.1 _)) hψ0.1
  rw [abs_mul, abs_of_nonneg hcoef_nn]
  set a := (k : ℝ) * (N : ℝ) * L ^ 2 / θ * (gval * S)
  set b := θ * ((k : ℝ) * (N : ℝ) * (M + 1) * (ηval ^ (2 * m) * gZ * S))
  set c := 2 * (k : ℝ) * ηval ^ (2 * k - 1) * psiSpline lam gval * |vη ⬝ᵥ (T *ᵥ vZ)|
  have ha_nn : 0 ≤ a := by dsimp only [a]; have := hg0.1; positivity
  have hb_nn : 0 ≤ b := by dsimp only [b]; have := hη01.1; positivity
  have hc_nn : 0 ≤ c := mul_nonneg hcoef_nn (abs_nonneg _)
  have hsqA : c ^ 2 ≤ (a + b) ^ 2 := by
    have hψ_sq : psiSpline lam gval ^ 2 ≤ (M + 1) * gval := by
      rw [sq]
      exact mul_le_mul (hψ0.2.1.trans hg0.2) hψ0.2.1 hψ0.1 (by linarith)
    have hη_pow : (ηval ^ (2 * k - 1)) ^ 2 ≤ ηval ^ (2 * m) := by
      rw [← pow_mul]; exact pow_le_pow_of_le_one hη01.1 hη01.2 (by omega)
    have hcs2 : |vη ⬝ᵥ (T *ᵥ vZ)| ^ 2 ≤ ((N : ℝ) * S * L ^ 2) * ((N : ℝ) * S * gZ) := by
      rw [sq_abs]
      exact (sq_dotProduct_mulVec_le_of_posSemidef hT_psd vη vZ).trans
        (mul_le_mul hqη hqZ hquad_nn (by positivity))
    have hprod1 : (ηval ^ (2 * k - 1)) ^ 2 * psiSpline lam gval ^ 2 ≤
        ηval ^ (2 * m) * ((M + 1) * gval) :=
      mul_le_mul hη_pow hψ_sq (sq_nonneg _) (pow_nonneg hη01.1 _)
    have hprod2 : 4 * (k : ℝ) ^ 2 * ((ηval ^ (2 * k - 1)) ^ 2 * psiSpline lam gval ^ 2) *
        |vη ⬝ᵥ (T *ᵥ vZ)| ^ 2 ≤
      4 * (k : ℝ) ^ 2 * (ηval ^ (2 * m) * ((M + 1) * gval)) *
        (((N : ℝ) * S * L ^ 2) * ((N : ℝ) * S * gZ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hprod1 (by positivity)) hcs2
        (sq_nonneg _) (by have := hg0.1; have := hη01.1; positivity)
    have hc_eq : c ^ 2 = 4 * (k : ℝ) ^ 2 * ((ηval ^ (2 * k - 1)) ^ 2 * psiSpline lam gval ^ 2) *
        |vη ⬝ᵥ (T *ᵥ vZ)| ^ 2 := by dsimp only [c]; ring
    have hab_eq : 4 * a * b = 4 * (k : ℝ) ^ 2 * (ηval ^ (2 * m) * ((M + 1) * gval)) *
        (((N : ℝ) * S * L ^ 2) * ((N : ℝ) * S * gZ)) := by
      dsimp only [a, b]; field_simp [hθ.ne']
    have h4ab : 4 * a * b ≤ (a + b) ^ 2 := by
      linarith [sq_nonneg (a - b), show (a + b) ^ 2 - (a - b) ^ 2 = 4 * a * b by ring]
    linarith
  have habs := sq_le_sq.mp hsqA
  rwa [abs_of_nonneg hc_nn, abs_of_nonneg (add_nonneg ha_nn hb_nn)] at habs

/-- Pointwise bound for the spline-gradient term in the inductive stability step. -/
private lemma stability_induct_termB {k m : ℕ} (hmk : m < k)
    {T : Matrix (Fin N) (Fin N) ℝ} (hT_psd : T.PosSemidef)
    {S S1 S2 ηval gval lam θ gZ gZ1 gZ2 gg : ℝ}
    (hS_nn : 0 ≤ S) (hS1 : S ≤ S1) (hS2 : S ≤ S2)
    (hη01 : 0 ≤ ηval ∧ ηval ≤ 1) (hg0 : 0 ≤ gval)
    (hlam : 0 < lam) (hθ : 0 < θ)
    (hgZ_nn : 0 ≤ gZ) (hgg_nn : 0 ≤ gg)
    (hgg_le : gg ≤ 2 * gZ2 + 2 * gZ1)
    {vg vZ : Fin N → ℝ}
    (hqg : vg ⬝ᵥ (T *ᵥ vg) ≤ (N : ℝ) * S * gg)
    (hqZ : vZ ⬝ᵥ (T *ᵥ vZ) ≤ (N : ℝ) * S * gZ) :
    |ηval ^ (2 * k) * psiSpline' lam gval * (vg ⬝ᵥ (T *ᵥ vZ))| ≤
      (N : ℝ) / (lam * θ) * (gval * S) +
      θ * ((N : ℝ) * (ηval ^ (2 * (m + 1)) * gZ ^ 2 * S +
        2 * (ηval ^ (2 * (m + 1)) * gZ1 ^ 2 * S1) +
        2 * (ηval ^ (2 * (m + 1)) * gZ2 ^ 2 * S2))) := by
  obtain ⟨_, _, hψ'_rng, hψ'_zero, _⟩ := psiSpline_props hlam
  have hψ'0 := hψ'_rng gval
  have hquad_nn : 0 ≤ vZ ⬝ᵥ (T *ᵥ vZ) := by
    simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hT_psd).2 vZ
  have hcoef_nn : 0 ≤ ηval ^ (2 * k) * psiSpline' lam gval :=
    mul_nonneg (pow_nonneg hη01.1 _) hψ'0.1
  rw [abs_mul, abs_of_nonneg hcoef_nn]
  by_cases hgl : gval ≤ lam / 2
  · rw [hψ'_zero gval hgl, mul_zero, zero_mul]
    have hS1_nn : 0 ≤ S1 := hS_nn.trans hS1
    have hS2_nn : 0 ≤ S2 := hS_nn.trans hS2
    have := hη01.1; positivity
  · have hg_gt : lam / 2 < gval := not_le.mp hgl
    have h1_le : 1 ≤ 2 * gval / lam := by rw [one_le_div hlam]; linarith
    have habs_gz : |vg ⬝ᵥ (T *ᵥ vZ)| ≤ (N : ℝ) * S * ((gg + gZ) / 2) := by
      have hsq : |vg ⬝ᵥ (T *ᵥ vZ)| ^ 2 ≤ ((N : ℝ) * S * ((gg + gZ) / 2)) ^ 2 := by
        rw [sq_abs]
        have h1 := (sq_dotProduct_mulVec_le_of_posSemidef hT_psd vg vZ).trans
          (mul_le_mul hqg hqZ hquad_nn (by positivity))
        have ham : gg * gZ ≤ ((gg + gZ) / 2) ^ 2 := by
          linarith [sq_nonneg ((gg - gZ) / 2),
            show ((gg + gZ) / 2) ^ 2 - ((gg - gZ) / 2) ^ 2 = gg * gZ by ring]
        have h2 := mul_le_mul_of_nonneg_left ham (sq_nonneg ((N : ℝ) * S))
        have heq1 : (N : ℝ) * S * gg * ((N : ℝ) * S * gZ) = ((N : ℝ) * S) ^ 2 * (gg * gZ) := by
          ring
        have heq2 : ((N : ℝ) * S) ^ 2 * ((gg + gZ) / 2) ^ 2 =
            ((N : ℝ) * S * ((gg + gZ) / 2)) ^ 2 := by ring
        linarith
      have habs := sq_le_sq.mp hsq
      rwa [abs_abs, abs_of_nonneg (show 0 ≤ (N : ℝ) * S * ((gg + gZ) / 2) by positivity)] at habs
    have hquad_y : ηval ^ (2 * k) * ((gg + gZ) / 2) ≤
        1 / (2 * θ) + θ * (ηval ^ (2 * (m + 1)) * (gZ ^ 2 + 2 * gZ1 ^ 2 + 2 * gZ2 ^ 2)) := by
      have hη_sq : (ηval ^ (2 * k)) ^ 2 ≤ ηval ^ (2 * (m + 1)) := by
        rw [← pow_mul]; exact pow_le_pow_of_le_one hη01.1 hη01.2 (by omega)
      have hY : ηval ^ (2 * k) * ((gg + gZ) / 2) ≤
          1 / (2 * θ) + θ / 2 * (ηval ^ (2 * k) * ((gg + gZ) / 2)) ^ 2 := by
        set u := ηval ^ (2 * k) * ((gg + gZ) / 2)
        have hmul : 2 * θ * u ≤ 1 + θ ^ 2 * u ^ 2 := by
          linarith [sq_nonneg (1 - θ * u),
            show 1 + θ ^ 2 * u ^ 2 - 2 * θ * u = (1 - θ * u) ^ 2 by ring]
        have hdiv := div_le_div_of_nonneg_right hmul (show 0 ≤ 2 * θ by positivity)
        have heq1 : 2 * θ * u / (2 * θ) = u := by field_simp [hθ.ne']
        have heq2 : (1 + θ ^ 2 * u ^ 2) / (2 * θ) = 1 / (2 * θ) + θ / 2 * u ^ 2 := by
          rw [add_div]; congr 1; field_simp [hθ.ne']
        linarith
      have hsq_bnd : ((gg + gZ) / 2) ^ 2 ≤ 2 * (gZ ^ 2 + 2 * gZ1 ^ 2 + 2 * gZ2 ^ 2) := by
        have hgg : gg ^ 2 ≤ 8 * gZ1 ^ 2 + 8 * gZ2 ^ 2 := by
          have h1 : gg ^ 2 ≤ (2 * gZ2 + 2 * gZ1) ^ 2 := pow_le_pow_left₀ hgg_nn hgg_le 2
          have h2 : (2 * gZ2 + 2 * gZ1) ^ 2 ≤ 8 * gZ1 ^ 2 + 8 * gZ2 ^ 2 := by
            linarith [sq_nonneg (2 * gZ2 - 2 * gZ1),
              show (2 * gZ2 + 2 * gZ1) ^ 2 + (2 * gZ2 - 2 * gZ1) ^ 2 =
                8 * gZ1 ^ 2 + 8 * gZ2 ^ 2 by ring]
          exact h1.trans h2
        have h1 : ((gg + gZ) / 2) ^ 2 ≤ (gg ^ 2 + gZ ^ 2) / 2 := by
          linarith [sq_nonneg ((gg - gZ) / 2),
            show ((gg + gZ) / 2) ^ 2 + ((gg - gZ) / 2) ^ 2 = (gg ^ 2 + gZ ^ 2) / 2 by ring]
        linarith [sq_nonneg gZ]
      have hstep : θ / 2 * (ηval ^ (2 * k) * ((gg + gZ) / 2)) ^ 2 ≤
          θ * (ηval ^ (2 * (m + 1)) * (gZ ^ 2 + 2 * gZ1 ^ 2 + 2 * gZ2 ^ 2)) := by
        rw [mul_pow]
        have h1 := mul_le_mul_of_nonneg_left
          (mul_le_mul hη_sq hsq_bnd (sq_nonneg _) (pow_nonneg hη01.1 _))
          (show 0 ≤ θ / 2 by positivity)
        linarith
      linarith
    have hstep1 : ηval ^ (2 * k) * psiSpline' lam gval * |vg ⬝ᵥ (T *ᵥ vZ)| ≤
        (N : ℝ) * S * (ηval ^ (2 * k) * ((gg + gZ) / 2)) := by
      have h1 := mul_le_mul_of_nonneg_left habs_gz hcoef_nn
      have h2 : ηval ^ (2 * k) * psiSpline' lam gval ≤ ηval ^ (2 * k) :=
        mul_le_of_le_one_right (pow_nonneg hη01.1 _) hψ'0.2
      have h3 := mul_le_mul_of_nonneg_right h2
        (show 0 ≤ (N : ℝ) * S * ((gg + gZ) / 2) by positivity)
      linarith
    have hstep2 := hstep1.trans (mul_le_mul_of_nonneg_left hquad_y (by positivity))
    have hterm1 : (N : ℝ) * S * (1 / (2 * θ)) ≤ (N : ℝ) / (lam * θ) * (gval * S) := by
      have h1 := mul_le_mul_of_nonneg_left h1_le
        (show 0 ≤ (N : ℝ) * S * (1 / (2 * θ)) by positivity)
      have heq : (N : ℝ) * S * (1 / (2 * θ)) * (2 * gval / lam) =
          (N : ℝ) / (lam * θ) * (gval * S) := by field_simp [hlam.ne', hθ.ne']
      linarith
    have hterm2 : (N : ℝ) * S *
        (θ * (ηval ^ (2 * (m + 1)) * (gZ ^ 2 + 2 * gZ1 ^ 2 + 2 * gZ2 ^ 2))) ≤
      θ * ((N : ℝ) * (ηval ^ (2 * (m + 1)) * gZ ^ 2 * S +
        2 * (ηval ^ (2 * (m + 1)) * gZ1 ^ 2 * S1) +
        2 * (ηval ^ (2 * (m + 1)) * gZ2 ^ 2 * S2))) := by
      have hs1 := mul_le_mul_of_nonneg_left hS1
        (show 0 ≤ 2 * (ηval ^ (2 * (m + 1)) * gZ1 ^ 2) by have := hη01.1; positivity)
      have hs2 := mul_le_mul_of_nonneg_left hS2
        (show 0 ≤ 2 * (ηval ^ (2 * (m + 1)) * gZ2 ^ 2) by have := hη01.1; positivity)
      have hsum : ηval ^ (2 * (m + 1)) * (gZ ^ 2 + 2 * gZ1 ^ 2 + 2 * gZ2 ^ 2) * S ≤
        ηval ^ (2 * (m + 1)) * gZ ^ 2 * S +
        2 * (ηval ^ (2 * (m + 1)) * gZ1 ^ 2 * S1) +
        2 * (ηval ^ (2 * (m + 1)) * gZ2 ^ 2 * S2) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ θ * (N : ℝ) by positivity)
      linarith
    linarith

/-- Pointwise Cauchy–Schwarz and Young inequality for the inductive step of bounded stability. -/
private lemma stability_induct_pointwise {k m : ℕ} (hmk : m < k)
    {T : Matrix (Fin N) (Fin N) ℝ} (hT_psd : T.PosSemidef)
    {S S1 S2 ηval gval M L lam θ gZ gZ1 gZ2 gη gg : ℝ}
    (hS_nn : 0 ≤ S) (hS1 : S ≤ S1) (hS2 : S ≤ S2) (htr_le_N : T.trace ≤ (N : ℝ) * S)
    (hη01 : 0 ≤ ηval ∧ ηval ≤ 1) (hg0 : 0 ≤ gval ∧ gval ≤ M + 1)
    (hM_nn : 0 ≤ M) (hlam : 0 < lam) (hθ : 0 < θ)
    (hgZ_nn : 0 ≤ gZ) (hgg_nn : 0 ≤ gg)
    (hgη_le : gη ≤ L ^ 2) (hgg_le : gg ≤ 2 * gZ2 + 2 * gZ1)
    {vψ vη vg vZ : Fin N → ℝ}
    (hsplit : vψ = (2 * (k : ℝ) * ηval ^ (2 * k - 1) * psiSpline lam gval) • vη +
      (ηval ^ (2 * k) * psiSpline' lam gval) • vg)
    (hvη : vη ⬝ᵥ vη = gη) (hvg : vg ⬝ᵥ vg = gg) (hvZ : vZ ⬝ᵥ vZ = gZ) :
    -(vψ ⬝ᵥ (T *ᵥ vZ)) ≤
      ((k : ℝ) * (N : ℝ) * L ^ 2 / θ + (N : ℝ) / (lam * θ)) * (gval * S) +
      θ * ((k : ℝ) * (N : ℝ) * (M + 1) * (ηval ^ (2 * m) * gZ * S) +
        (N : ℝ) * (ηval ^ (2 * (m + 1)) * gZ ^ 2 * S +
          2 * (ηval ^ (2 * (m + 1)) * gZ1 ^ 2 * S1) +
          2 * (ηval ^ (2 * (m + 1)) * gZ2 ^ 2 * S2))) := by
  have hquad_le : ∀ v : Fin N → ℝ, v ⬝ᵥ (T *ᵥ v) ≤ (N : ℝ) * S * (v ⬝ᵥ v) := fun v ↦
    (dotProduct_mulVec_le_trace_mul_dotProduct_of_posSemidef hT_psd v).trans
      (mul_le_mul_of_nonneg_right htr_le_N (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _))
  have hqη : vη ⬝ᵥ (T *ᵥ vη) ≤ (N : ℝ) * S * L ^ 2 := by
    have := hquad_le vη; rw [hvη] at this
    exact this.trans (mul_le_mul_of_nonneg_left hgη_le (by positivity))
  have hqZ : vZ ⬝ᵥ (T *ᵥ vZ) ≤ (N : ℝ) * S * gZ := by simpa [hvZ] using hquad_le vZ
  have hqg : vg ⬝ᵥ (T *ᵥ vg) ≤ (N : ℝ) * S * gg := by simpa [hvg] using hquad_le vg
  rw [hsplit, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have hA := stability_induct_termA hmk hT_psd hS_nn hη01 hg0 hM_nn hlam hθ hgZ_nn hqη hqZ
  have hB := stability_induct_termB hmk hT_psd hS_nn hS1 hS2 hη01 hg0.1 hlam hθ hgZ_nn
    hgg_nn hgg_le hqg hqZ
  have hneg_le : ∀ a b : ℝ, -(a + b) ≤ |a| + |b| := fun a b ↦ by
    have := neg_le_abs a; have := neg_le_abs b; linarith
  linarith [hneg_le (2 * (k : ℝ) * ηval ^ (2 * k - 1) * psiSpline lam gval * (vη ⬝ᵥ (T *ᵥ vZ)))
    (ηval ^ (2 * k) * psiSpline' lam gval * (vg ⬝ᵥ (T *ᵥ vZ)))]


/-- Parameterized integration-by-parts estimate underlying `stability_induct_step`. -/
private lemma stability_induct_key {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m < k) (hkN : k ≤ N)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r₁ r₀ M L CC lam θ : ℝ}
    (hr₁₀ : r₁ < r₀) (hM : 1 ≤ M) (hlam : 0 < lam) (hθ : 0 < θ)
    {η Z Z₁ Z₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hη1 : ContDiff ℝ 1 η) (hη_rng : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hη_one : ∀ x ∈ Metric.closedBall x₀ r₁, η x = 1)
    (hη_supp : HasCompactSupport η) (hη_sub : tsupport η ⊆ Metric.ball x₀ r₀)
    (hgrad : ∀ x, gradSq η x ≤ L ^ 2)
    (hZ : ContDiffOn ℝ 3 Z (Metric.ball x₀ r₀))
    (hZ₁ : ContDiffOn ℝ 3 Z₁ (Metric.ball x₀ r₀))
    (hZ₂ : ContDiffOn ℝ 3 Z₂ (Metric.ball x₀ r₀))
    (hZ_adm : ∀ x ∈ Metric.ball x₀ r₀, IsKAdmissibleMatrix k (euclidHessian Z x))
    (hZ₁_adm : ∀ x ∈ Metric.ball x₀ r₀, IsKAdmissibleMatrix k (euclidHessian Z₁ x))
    (hZ₂_adm : ∀ x ∈ Metric.ball x₀ r₀, IsKAdmissibleMatrix k (euclidHessian Z₂ x))
    (hS1 : ∀ x ∈ Metric.ball x₀ r₀,
      elemSymmMatrix (m - 1) (euclidHessian Z x) ≤ elemSymmMatrix (m - 1) (euclidHessian Z₁ x))
    (hS2 : ∀ x ∈ Metric.ball x₀ r₀,
      elemSymmMatrix (m - 1) (euclidHessian Z x) ≤ elemSymmMatrix (m - 1) (euclidHessian Z₂ x))
    (hg_bnd : ∀ x ∈ Metric.ball x₀ r₀, 0 ≤ Z₂ x - Z₁ x ∧ Z₂ x - Z₁ x ≤ M + 1)
    (hg_int : IntegrableOn (fun x ↦ (Z₂ x - Z₁ x) * elemSymmMatrix (m - 1) (euclidHessian Z x))
      (Metric.ball x₀ r₀) volume)
    (hmass_Sm : ∫ x in Metric.ball x₀ r₁, elemSymmMatrix m (euclidHessian Z x) ∂volume ≤ CC)
    (hCZ1 : ∫ x in tsupport η, η x ^ (2 * m) * gradSq Z x *
      elemSymmMatrix (m - 1) (euclidHessian Z x) ∂volume ≤ CC)
    (hCZ2 : ∫ x in tsupport η, η x ^ (2 * (m + 1)) * gradSq Z x ^ 2 *
      elemSymmMatrix (m - 1) (euclidHessian Z x) ∂volume ≤ CC)
    (hCZ₁2 : ∫ x in tsupport η, η x ^ (2 * (m + 1)) * gradSq Z₁ x ^ 2 *
      elemSymmMatrix (m - 1) (euclidHessian Z₁ x) ∂volume ≤ CC)
    (hCZ₂2 : ∫ x in tsupport η, η x ^ (2 * (m + 1)) * gradSq Z₂ x ^ 2 *
      elemSymmMatrix (m - 1) (euclidHessian Z₂ x) ∂volume ≤ CC) :
    ∫ x in Metric.ball x₀ r₁, (Z₂ x - Z₁ x) * elemSymmMatrix m (euclidHessian Z x) ∂volume ≤
      CC * lam +
      ((k : ℝ) * (N : ℝ) * L ^ 2 / θ + (N : ℝ) / (lam * θ)) *
        (∫ x in Metric.ball x₀ r₀,
          (Z₂ x - Z₁ x) * elemSymmMatrix (m - 1) (euclidHessian Z x) ∂volume) +
      ((k : ℝ) * (N : ℝ) * (M + 1) + (N : ℝ) * 5) * CC * θ := by
  set g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ Z₂ x - Z₁ x
  set KA : ℝ := (k : ℝ) * (N : ℝ) * L ^ 2
  set KB : ℝ := (N : ℝ)
  set KC : ℝ := ((k : ℝ) * (N : ℝ) * (M + 1) + (N : ℝ) * 5) * CC
  set I0 : ℝ := ∫ x in Metric.ball x₀ r₀,
    g x * elemSymmMatrix (m - 1) (euclidHessian Z x) ∂volume
  have hg_cd : ContDiffOn ℝ 3 g (Metric.ball x₀ r₀) := hZ₂.sub hZ₁
  obtain ⟨hψ_cd, hψ_d, _, _, hψ_bnd⟩ := psiSpline_props hlam
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    (Metric.ball x₀ r₀).indicator (fun y ↦ η y ^ (2 * k) * psiSpline lam (g y)) x
  have hψ_sub : tsupport ψ ⊆ tsupport η := by
    refine closure_minimal (fun x hx ↦ subset_closure ?_) (isClosed_tsupport η)
    rw [Function.mem_support] at hx ⊢
    intro h0; apply hx
    by_cases hm : x ∈ Metric.ball x₀ r₀
    · simp [ψ, indicator_of_mem hm, h0, zero_pow (by omega : 2 * k ≠ 0)]
    · simp [ψ, indicator_of_notMem hm]
  have hψ_supp : HasCompactSupport ψ := hη_supp.of_isClosed_subset (isClosed_tsupport ψ) hψ_sub
  have hψ_cd1 : ContDiff ℝ 1 ψ := by
    refine contDiff_of_contDiffOn_of_tsupport_subset isOpen_ball ?_ (hψ_sub.trans hη_sub)
    exact ((hη1.pow (2 * k)).contDiffOn.mul
      (hψ_cd.comp_contDiffOn (hg_cd.of_le (by norm_num)))).congr fun y hy ↦ indicator_of_mem hy _
  have hibp := integral_mul_trace_newtonMatrix_hessian isOpen_ball hZ
    (hZ.of_le (by norm_num)) hψ_cd1 hψ_supp (hψ_sub.trans hη_sub) (m - 1)
  have hlhs_ibp : (m : ℝ) * ∫ x in tsupport ψ,
      ψ x * elemSymmMatrix m (euclidHessian Z x) ∂volume =
      -∫ x in tsupport ψ,
        gradVec ψ x ⬝ᵥ (newtonMatrix (m - 1) (euclidHessian Z x) *ᵥ gradVec Z x) ∂volume := by
    rw [← integral_const_mul, ← hibp]
    refine setIntegral_congr_fun (isClosed_tsupport ψ).measurableSet fun x _ ↦ ?_
    rw [trace_newtonMatrix_mul, Nat.sub_add_cancel hm1]; ring
  have hψ_grad : ∀ x ∈ tsupport ψ, ∀ i : Fin N,
      pderiv i ψ x =
        2 * (k : ℝ) * η x ^ (2 * k - 1) * psiSpline lam (g x) * pderiv i η x +
          η x ^ (2 * k) * psiSpline' lam (g x) * pderiv i g x := fun x hx i ↦ by
    have hxB : x ∈ Metric.ball x₀ r₀ := hη_sub (hψ_sub hx)
    have hnhds : ψ =ᶠ[𝓝 x] fun y ↦ η y ^ (2 * k) * psiSpline lam (g y) := by
      filter_upwards [isOpen_ball.mem_nhds hxB] with y hy; exact indicator_of_mem hy _
    have hpd_eq : pderiv i ψ x = pderiv i (fun y ↦ η y ^ (2 * k) * psiSpline lam (g y)) x := by
      simp [pderiv_def, hnhds.fderiv_eq]
    have hηd : DifferentiableAt ℝ η x := hη1.differentiable one_ne_zero x
    have hgd : DifferentiableAt ℝ g x :=
      (hg_cd.of_le (by norm_num)).differentiableOn one_ne_zero x hxB |>.differentiableAt
        (isOpen_ball.mem_nhds hxB)
    have hψg_d : DifferentiableAt ℝ (fun y ↦ psiSpline lam (g y)) x :=
      (hψ_cd.differentiable one_ne_zero (g x)).comp x hgd
    have hψg_pd : pderiv i (fun y ↦ psiSpline lam (g y)) x =
        psiSpline' lam (g x) * pderiv i g x := by
      have hcomp : HasFDerivAt (fun y ↦ psiSpline lam (g y))
          ((fderiv ℝ (psiSpline lam) (g x)).comp (fderiv ℝ g x)) x :=
        (hψ_cd.differentiable one_ne_zero (g x)).hasFDerivAt.comp x hgd.hasFDerivAt
      change fderiv ℝ (fun y ↦ psiSpline lam (g y)) x (EuclideanSpace.single i 1) = _
      have h1 : fderiv ℝ (psiSpline lam) (g x) (fderiv ℝ g x (EuclideanSpace.single i 1)) =
          fderiv ℝ g x (EuclideanSpace.single i 1) * deriv (psiSpline lam) (g x) := by
        calc fderiv ℝ (psiSpline lam) (g x) (fderiv ℝ g x (EuclideanSpace.single i 1))
            = fderiv ℝ (psiSpline lam) (g x)
                ((fderiv ℝ g x (EuclideanSpace.single i 1)) • (1 : ℝ)) := by simp
          _ = fderiv ℝ g x (EuclideanSpace.single i 1) * deriv (psiSpline lam) (g x) := by
                rw [map_smul, smul_eq_mul]; rfl
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, h1, hψ_d]
      change pderiv i g x * psiSpline' lam (g x) = _; ring
    have hηpow_d : DifferentiableAt ℝ (fun y ↦ η y ^ (2 * k)) x := hηd.pow (2 * k)
    rw [hpd_eq, pderiv_mul hηpow_d hψg_d, pderiv_pow hηd (2 * k), hψg_pd]
    push_cast; ring
  let rhsFun : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    (KA / θ + KB / (lam * θ)) * (g x * elemSymmMatrix (m - 1) (euclidHessian Z x)) +
    θ * ((k : ℝ) * (N : ℝ) * (M + 1) *
        (η x ^ (2 * m) * gradSq Z x * elemSymmMatrix (m - 1) (euclidHessian Z x)) +
      (N : ℝ) * (η x ^ (2 * (m + 1)) * gradSq Z x ^ 2 *
          elemSymmMatrix (m - 1) (euclidHessian Z x) +
        2 * (η x ^ (2 * (m + 1)) * gradSq Z₁ x ^ 2 *
          elemSymmMatrix (m - 1) (euclidHessian Z₁ x)) +
        2 * (η x ^ (2 * (m + 1)) * gradSq Z₂ x ^ 2 *
          elemSymmMatrix (m - 1) (euclidHessian Z₂ x))))
  have hpt_rhs : ∀ x ∈ tsupport ψ,
      -(gradVec ψ x ⬝ᵥ (newtonMatrix (m - 1) (euclidHessian Z x) *ᵥ gradVec Z x)) ≤
        rhsFun x := fun x hx ↦ by
    have hxB : x ∈ Metric.ball x₀ r₀ := hη_sub (hψ_sub hx)
    set T : Matrix (Fin N) (Fin N) ℝ := newtonMatrix (m - 1) (euclidHessian Z x)
    have hT_psd : T.PosSemidef :=
      newtonMatrix_posSemidef (m := m - 1) (by omega) hkN (hZ_adm x hxB)
    have hS_nn : 0 ≤ elemSymmMatrix (m - 1) (euclidHessian Z x) :=
      elemSymmMatrix_nonneg_of_adm (by omega) (hZ_adm x hxB)
    have htr_le_N : T.trace ≤ (N : ℝ) * elemSymmMatrix (m - 1) (euclidHessian Z x) := by
      rw [trace_newtonMatrix (by omega) _]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show N - (m - 1) ≤ N by omega)) hS_nn
    have hsplit : gradVec ψ x =
        (2 * (k : ℝ) * η x ^ (2 * k - 1) * psiSpline lam (g x)) • gradVec η x +
        (η x ^ (2 * k) * psiSpline' lam (g x)) • gradVec g x := by
      ext i; simp [gradVec_def, hψ_grad x hx i]
    have hg_sq : gradSq g x ≤ 2 * gradSq Z₂ x + 2 * gradSq Z₁ x := by
      have hZ1d : DifferentiableAt ℝ Z₁ x :=
        (hZ₁.of_le (by norm_num)).differentiableOn one_ne_zero x hxB |>.differentiableAt
          (isOpen_ball.mem_nhds hxB)
      have hZ2d : DifferentiableAt ℝ Z₂ x :=
        (hZ₂.of_le (by norm_num)).differentiableOn one_ne_zero x hxB |>.differentiableAt
          (isOpen_ball.mem_nhds hxB)
      simp only [gradSq_def]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hpd : pderiv i g x = pderiv i Z₂ x - pderiv i Z₁ x := by
        have h1 := pderiv_add (i := i) hZ2d
          (show DifferentiableAt ℝ (fun y ↦ -Z₁ y) x from hZ1d.neg)
        rw [pderiv_neg] at h1
        simpa [g, sub_eq_add_neg] using h1
      rw [hpd]; nlinarith [sq_nonneg (pderiv i Z₂ x + pderiv i Z₁ x)]
    dsimp only [rhsFun, KA, KB]
    exact stability_induct_pointwise hmk hT_psd hS_nn (hS1 x hxB) (hS2 x hxB) htr_le_N
      (hη_rng x) (hg_bnd x hxB) (by linarith) hlam hθ
      (gradSq_nonneg Z x) (gradSq_nonneg g x)
      (hgrad x) hg_sq hsplit
      (gradVec_dotProduct_self η x) (gradVec_dotProduct_self g x)
      (gradVec_dotProduct_self Z x)
  have hψ_grad_int : IntegrableOn
      (fun x ↦ -(gradVec ψ x ⬝ᵥ (newtonMatrix (m - 1) (euclidHessian Z x) *ᵥ gradVec Z x)))
      (tsupport ψ) volume := by
    refine (ContinuousOn.integrableOn_compact hψ_supp fun x hx ↦ ?_).neg
    have hZx := hZ.contDiffAt (isOpen_ball.mem_nhds (hη_sub (hψ_sub hx)))
    have hcd : ContDiffAt ℝ 0
        (fun y ↦ ∑ i : Fin N, pderiv i ψ y *
          ∑ j : Fin N, newtonMatrix (m - 1) (euclidHessian Z y) i j * pderiv j Z y) x :=
      ContDiffAt.sum fun i _ ↦ (contDiffAt_pderiv (m := 0) hψ_cd1.contDiffAt).mul
        (ContDiffAt.sum fun j _ ↦
          ((contDiffAt_newtonMatrix_hessianMatrix hZx (m - 1) i j).of_le (by norm_num)).mul
            ((contDiffAt_pderiv (m := 1) (hZx.of_le (by norm_num))).of_le (by norm_num)))
    simpa [dotProduct, Matrix.mulVec, gradVec_def] using hcd.continuousAt.continuousWithinAt
  have hint_term : ∀ {w : EuclideanSpace ℝ (Fin N) → ℝ} (r j : ℕ),
      ContDiffOn ℝ 3 w (Metric.ball x₀ r₀) →
      IntegrableOn (fun x ↦ η x ^ (2 * r) * gradSq w x ^ j *
        elemSymmMatrix (m - 1) (euclidHessian w x)) (tsupport η) volume := fun {w} r j hw ↦ by
    have hc1 : ContinuousOn (fun x ↦ gradSq w x) (tsupport η) := fun x hx ↦
      (contDiffAt_gradSq ((hw.of_le (by norm_num)).contDiffAt
        (isOpen_ball.mem_nhds (hη_sub hx)))).continuousAt.continuousWithinAt
    have hc2 : ContinuousOn (fun x ↦ elemSymmMatrix (m - 1) (euclidHessian w x))
        (tsupport η) := fun x hx ↦
      (contDiffAt_elemSymmMatrix_hessianMatrix
        (hw.contDiffAt (isOpen_ball.mem_nhds (hη_sub hx)))
        (m - 1)).continuousAt.continuousWithinAt
    exact (((hη1.continuous.pow (2 * r)).continuousOn.mul (hc1.pow j)).mul
      hc2).integrableOn_compact hη_supp
  have h1_int : IntegrableOn (fun x ↦ η x ^ (2 * m) * gradSq Z x *
      elemSymmMatrix (m - 1) (euclidHessian Z x)) (tsupport η) volume := by
    simpa [pow_one] using hint_term m 1 hZ
  have hZ_g2_int := hint_term (m + 1) 2 hZ
  have hZ1_g2_int := hint_term (m + 1) 2 hZ₁
  have hZ2_g2_int := hint_term (m + 1) 2 hZ₂
  have hg_int_η : IntegrableOn (fun x ↦ g x * elemSymmMatrix (m - 1) (euclidHessian Z x))
      (tsupport η) volume := hg_int.mono_set hη_sub
  have hsum2_int : IntegrableOn (fun x ↦
      η x ^ (2 * (m + 1)) * gradSq Z x ^ 2 * elemSymmMatrix (m - 1) (euclidHessian Z x) +
      2 * (η x ^ (2 * (m + 1)) * gradSq Z₁ x ^ 2 * elemSymmMatrix (m - 1) (euclidHessian Z₁ x)))
      (tsupport η) volume := hZ_g2_int.add (hZ1_g2_int.const_mul 2)
  have hsum3_int : IntegrableOn (fun x ↦
      η x ^ (2 * (m + 1)) * gradSq Z x ^ 2 * elemSymmMatrix (m - 1) (euclidHessian Z x) +
      2 * (η x ^ (2 * (m + 1)) * gradSq Z₁ x ^ 2 * elemSymmMatrix (m - 1) (euclidHessian Z₁ x)) +
      2 * (η x ^ (2 * (m + 1)) * gradSq Z₂ x ^ 2 * elemSymmMatrix (m - 1) (euclidHessian Z₂ x)))
      (tsupport η) volume := hsum2_int.add (hZ2_g2_int.const_mul 2)
  have hinner_int : IntegrableOn (fun x ↦
      (k : ℝ) * (N : ℝ) * (M + 1) *
        (η x ^ (2 * m) * gradSq Z x * elemSymmMatrix (m - 1) (euclidHessian Z x)) +
      (N : ℝ) * (η x ^ (2 * (m + 1)) * gradSq Z x ^ 2 *
          elemSymmMatrix (m - 1) (euclidHessian Z x) +
        2 * (η x ^ (2 * (m + 1)) * gradSq Z₁ x ^ 2 *
          elemSymmMatrix (m - 1) (euclidHessian Z₁ x)) +
        2 * (η x ^ (2 * (m + 1)) * gradSq Z₂ x ^ 2 *
          elemSymmMatrix (m - 1) (euclidHessian Z₂ x))))
      (tsupport η) volume := (h1_int.const_mul _).add (hsum3_int.const_mul _)
  have hrhs_int_η : IntegrableOn rhsFun (tsupport η) volume :=
    (hg_int_η.const_mul _).add (hinner_int.const_mul _)
  have hmono_ibp := setIntegral_mono_on hψ_grad_int (hrhs_int_η.mono_set hψ_sub)
    (isClosed_tsupport ψ).measurableSet hpt_rhs
  have hrhs_mono_η : ∫ x in tsupport ψ, rhsFun x ∂volume ≤
      ∫ x in tsupport η, rhsFun x ∂volume := by
    refine setIntegral_mono_set hrhs_int_η ?_ (Eventually.of_forall hψ_sub)
    filter_upwards [ae_restrict_mem (isClosed_tsupport η).measurableSet] with x hx
    have hxB : x ∈ Metric.ball x₀ r₀ := hη_sub hx
    have := (hg_bnd x hxB).1; have := (hη_rng x).1
    have := gradSq_nonneg Z x; have := gradSq_nonneg Z₁ x; have := gradSq_nonneg Z₂ x
    have := elemSymmMatrix_nonneg_of_adm (m := m - 1) (by omega) (hZ_adm x hxB)
    have := elemSymmMatrix_nonneg_of_adm (m := m - 1) (by omega) (hZ₁_adm x hxB)
    have := elemSymmMatrix_nonneg_of_adm (m := m - 1) (by omega) (hZ₂_adm x hxB)
    dsimp only [rhsFun, KA, KB]; positivity
  have hη_eval : ∫ x in tsupport η, rhsFun x ∂volume ≤
      (KA / θ + KB / (lam * θ)) * I0 + KC * θ := by
    dsimp only [rhsFun]
    rw [integral_add (hg_int_η.const_mul _) (hinner_int.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_add (h1_int.const_mul _) (hsum3_int.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_add hsum2_int (hZ2_g2_int.const_mul 2),
      integral_add hZ_g2_int (hZ1_g2_int.const_mul 2),
      integral_const_mul, integral_const_mul]
    have hI0_mono : ∫ x in tsupport η, g x * elemSymmMatrix (m - 1) (euclidHessian Z x)
        ∂volume ≤ I0 := by
      refine setIntegral_mono_set hg_int ?_ (Eventually.of_forall hη_sub)
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact mul_nonneg (hg_bnd x hx).1 (elemSymmMatrix_nonneg_of_adm (by omega) (hZ_adm x hx))
    have hpart1 := mul_le_mul_of_nonneg_left hI0_mono
      (show 0 ≤ KA / θ + KB / (lam * θ) by positivity)
    have ht1 := mul_le_mul_of_nonneg_left hCZ1 (show 0 ≤ (k : ℝ) * (N : ℝ) * (M + 1) by positivity)
    have ht2 : (∫ x in tsupport η, η x ^ (2 * (m + 1)) * gradSq Z x ^ 2 *
          elemSymmMatrix (m - 1) (euclidHessian Z x) ∂volume) +
        2 * (∫ x in tsupport η, η x ^ (2 * (m + 1)) * gradSq Z₁ x ^ 2 *
          elemSymmMatrix (m - 1) (euclidHessian Z₁ x) ∂volume) +
        2 * (∫ x in tsupport η, η x ^ (2 * (m + 1)) * gradSq Z₂ x ^ 2 *
          elemSymmMatrix (m - 1) (euclidHessian Z₂ x) ∂volume) ≤ 5 * CC := by
      linarith [hCZ2, hCZ₁2, hCZ₂2]
    have ht3 := mul_le_mul_of_nonneg_left ht2 (Nat.cast_nonneg (α := ℝ) N)
    have hsum_CC : (k : ℝ) * (N : ℝ) * (M + 1) *
          (∫ x in tsupport η, η x ^ (2 * m) * gradSq Z x *
            elemSymmMatrix (m - 1) (euclidHessian Z x) ∂volume) +
        (N : ℝ) * ((∫ x in tsupport η, η x ^ (2 * (m + 1)) * gradSq Z x ^ 2 *
            elemSymmMatrix (m - 1) (euclidHessian Z x) ∂volume) +
          2 * (∫ x in tsupport η, η x ^ (2 * (m + 1)) * gradSq Z₁ x ^ 2 *
            elemSymmMatrix (m - 1) (euclidHessian Z₁ x) ∂volume) +
          2 * (∫ x in tsupport η, η x ^ (2 * (m + 1)) * gradSq Z₂ x ^ 2 *
            elemSymmMatrix (m - 1) (euclidHessian Z₂ x) ∂volume)) ≤ KC := by
      dsimp only [KC]; linarith
    have hpart2 := (mul_le_mul_of_nonneg_left hsum_CC hθ.le).trans_eq (mul_comm _ _)
    linarith
  have hψSm_nn : ∀ x ∈ Metric.ball x₀ r₀,
      0 ≤ ψ x * elemSymmMatrix m (euclidHessian Z x) := fun x hx ↦ by
    dsimp only [ψ]; rw [indicator_of_mem hx]
    exact mul_nonneg (mul_nonneg (pow_nonneg (hη_rng x).1 _)
      (hψ_bnd (g x) (hg_bnd x hx).1).1) (elemSymmMatrix_nonneg_of_adm (by omega) (hZ_adm x hx))
  have hψSm_int : IntegrableOn (fun x ↦ ψ x * elemSymmMatrix m (euclidHessian Z x))
      (tsupport ψ) volume :=
    (hψ_cd1.continuous.continuousOn.mul fun x hx ↦
      (contDiffAt_elemSymmMatrix_hessianMatrix
        (hZ.contDiffAt (isOpen_ball.mem_nhds (hη_sub (hψ_sub hx))))
        m).continuousAt.continuousWithinAt).integrableOn_compact hψ_supp
  have hcl : Metric.closedBall x₀ r₁ ⊆ Metric.ball x₀ r₀ := Metric.closedBall_subset_ball hr₁₀
  have hψ_le_ibp : ∫ x in Metric.ball x₀ r₁,
      psiSpline lam (g x) * elemSymmMatrix m (euclidHessian Z x) ∂volume ≤
      (KA / θ + KB / (lam * θ)) * I0 + KC * θ := by
    have hball_le : ∫ x in Metric.ball x₀ r₁,
        psiSpline lam (g x) * elemSymmMatrix m (euclidHessian Z x) ∂volume ≤
        ∫ x in tsupport ψ, ψ x * elemSymmMatrix m (euclidHessian Z x) ∂volume := by
      have heq1 : ∫ x in Metric.ball x₀ r₁,
          psiSpline lam (g x) * elemSymmMatrix m (euclidHessian Z x) ∂volume =
          ∫ x in Metric.ball x₀ r₁, ψ x * elemSymmMatrix m (euclidHessian Z x) ∂volume :=
        setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
          dsimp only [ψ]
          rw [indicator_of_mem (Metric.ball_subset_ball hr₁₀.le hx),
            hη_one x (Metric.ball_subset_closedBall hx), one_pow, one_mul]
      rw [heq1, ← integral_indicator measurableSet_ball,
        ← integral_indicator (isClosed_tsupport ψ).measurableSet]
      have h1_int_b : Integrable ((Metric.ball x₀ r₁).indicator
          (fun x ↦ ψ x * elemSymmMatrix m (euclidHessian Z x))) volume := by
        rw [integrable_indicator_iff measurableSet_ball]
        exact (hψ_cd1.continuous.continuousOn.mul fun x hx ↦
          (contDiffAt_elemSymmMatrix_hessianMatrix
            (hZ.contDiffAt (isOpen_ball.mem_nhds (hcl hx)))
            m).continuousAt.continuousWithinAt).integrableOn_compact
          (isCompact_closedBall x₀ r₁) |>.mono_set Metric.ball_subset_closedBall
      refine integral_mono h1_int_b
        ((integrable_indicator_iff (isClosed_tsupport ψ).measurableSet).mpr hψSm_int) fun x ↦ ?_
      by_cases hxψ : x ∈ tsupport ψ
      · rw [indicator_of_mem hxψ]
        by_cases hxb : x ∈ Metric.ball x₀ r₁
        · rw [indicator_of_mem hxb]
        · rw [indicator_of_notMem hxb]; exact hψSm_nn x (hη_sub (hψ_sub hxψ))
      · rw [indicator_of_notMem hxψ]
        have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hxψ
        by_cases hxb : x ∈ Metric.ball x₀ r₁
        · rw [indicator_of_mem hxb, hψ0, zero_mul]
        · rw [indicator_of_notMem hxb]
    have hψ_nonneg_int : 0 ≤ ∫ x in tsupport ψ,
        ψ x * elemSymmMatrix m (euclidHessian Z x) ∂volume :=
      setIntegral_nonneg (isClosed_tsupport ψ).measurableSet fun x hx ↦
        hψSm_nn x (hη_sub (hψ_sub hx))
    have hibp_chain : (m : ℝ) * ∫ x in tsupport ψ,
        ψ x * elemSymmMatrix m (euclidHessian Z x) ∂volume ≤
        (KA / θ + KB / (lam * θ)) * I0 + KC * θ := by
      rw [hlhs_ibp, ← integral_neg]
      exact hmono_ibp.trans (hrhs_mono_η.trans hη_eval)
    have hm_le := le_mul_of_one_le_left hψ_nonneg_int (by exact_mod_cast hm1 : (1 : ℝ) ≤ (m : ℝ))
    exact hball_le.trans (hm_le.trans hibp_chain)
  have hSm_int_r1 : IntegrableOn (fun x ↦ elemSymmMatrix m (euclidHessian Z x))
      (Metric.ball x₀ r₁) volume :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall x₀ r₁) fun x hx ↦
      (contDiffAt_elemSymmMatrix_hessianMatrix (hZ.contDiffAt (isOpen_ball.mem_nhds (hcl hx)))
        m).continuousAt.continuousWithinAt).mono_set Metric.ball_subset_closedBall
  have hgSm_int_r1 : IntegrableOn (fun x ↦ g x * elemSymmMatrix m (euclidHessian Z x))
      (Metric.ball x₀ r₁) volume :=
    ((hg_cd.continuousOn.mono hcl).mul fun x hx ↦
      (contDiffAt_elemSymmMatrix_hessianMatrix (hZ.contDiffAt (isOpen_ball.mem_nhds (hcl hx)))
        m).continuousAt.continuousWithinAt).integrableOn_compact
      (isCompact_closedBall x₀ r₁) |>.mono_set Metric.ball_subset_closedBall
  have hψ_int_r1 : IntegrableOn
      (fun x ↦ psiSpline lam (g x) * elemSymmMatrix m (euclidHessian Z x))
      (Metric.ball x₀ r₁) volume :=
    ((hψ_cd.continuous.comp_continuousOn (hg_cd.continuousOn.mono hcl)).mul fun x hx ↦
      (contDiffAt_elemSymmMatrix_hessianMatrix
        (hZ.contDiffAt (isOpen_ball.mem_nhds (hcl hx)))
        m).continuousAt.continuousWithinAt).integrableOn_compact
      (isCompact_closedBall x₀ r₁) |>.mono_set Metric.ball_subset_closedBall
  have hsplit_g : ∫ x in Metric.ball x₀ r₁, g x * elemSymmMatrix m (euclidHessian Z x) ∂volume ≤
      lam * (∫ x in Metric.ball x₀ r₁, elemSymmMatrix m (euclidHessian Z x) ∂volume) +
      ∫ x in Metric.ball x₀ r₁,
        psiSpline lam (g x) * elemSymmMatrix m (euclidHessian Z x) ∂volume := by
    rw [← integral_const_mul, ← integral_add (hSm_int_r1.const_mul lam) hψ_int_r1]
    refine setIntegral_mono_on hgSm_int_r1 ((hSm_int_r1.const_mul lam).add hψ_int_r1)
      measurableSet_ball fun x hx ↦ ?_
    have hx0 := Metric.ball_subset_ball hr₁₀.le hx
    have h1 := (hψ_bnd (g x) (hg_bnd x hx0).1).2.2
    have hS := elemSymmMatrix_nonneg_of_adm (m := m) (by omega) (hZ_adm x hx0)
    have hmul := mul_le_mul_of_nonneg_right h1 hS
    simpa [add_mul] using hmul
  have hmass_mul := (mul_le_mul_of_nonneg_left hmass_Sm hlam.le).trans_eq (mul_comm _ _)
  linarith

/-- Single inductive step for bounded $L^1$-to-$S_k$ stability:
for $1 \le m < k$, $\int_{B_{r_1}} g S_m(D^2 Z) \le C (\int_{B_{r_0}} g S_{m-1}(D^2 Z))^{1/3}$. -/
private lemma stability_induct_step {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m < k) (hkN : k ≤ N)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r₁ r₀ M : ℝ} (hr₁ : 0 < r₁) (hr₁₀ : r₁ < r₀) (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Z Z₁ Z₂ : EuclideanSpace ℝ (Fin N) → ℝ},
        ContDiffOn ℝ 3 Z (Metric.ball x₀ r₀) →
        ContDiffOn ℝ 3 Z₁ (Metric.ball x₀ r₀) →
        ContDiffOn ℝ 3 Z₂ (Metric.ball x₀ r₀) →
        (∀ x ∈ Metric.ball x₀ r₀, IsKAdmissibleMatrix k (euclidHessian Z x)) →
        (∀ x ∈ Metric.ball x₀ r₀, IsKAdmissibleMatrix k (euclidHessian Z₁ x)) →
        (∀ x ∈ Metric.ball x₀ r₀, IsKAdmissibleMatrix k (euclidHessian Z₂ x)) →
        (∀ x ∈ Metric.ball x₀ r₀, 1 ≤ -Z x ∧ -Z x ≤ 5 * M + 4) →
        (∀ x ∈ Metric.ball x₀ r₀, 1 ≤ -Z₁ x ∧ -Z₁ x ≤ 5 * M + 4) →
        (∀ x ∈ Metric.ball x₀ r₀, 1 ≤ -Z₂ x ∧ -Z₂ x ≤ 5 * M + 4) →
        (∀ x ∈ Metric.ball x₀ r₀,
          elemSymmMatrix (m - 1) (euclidHessian Z x) ≤
            elemSymmMatrix (m - 1) (euclidHessian Z₁ x)) →
        (∀ x ∈ Metric.ball x₀ r₀,
          elemSymmMatrix (m - 1) (euclidHessian Z x) ≤
            elemSymmMatrix (m - 1) (euclidHessian Z₂ x)) →
        let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ Z₂ x - Z₁ x
        (∀ x ∈ Metric.ball x₀ r₀, 0 ≤ g x ∧ g x ≤ M + 1) →
        IntegrableOn (fun x ↦ g x * elemSymmMatrix (m - 1) (euclidHessian Z x))
          (Metric.ball x₀ r₀) volume →
        ∫ x in Metric.ball x₀ r₁, g x * elemSymmMatrix m (euclidHessian Z x) ∂volume ≤
          C * (∫ x in Metric.ball x₀ r₀,
            g x * elemSymmMatrix (m - 1) (euclidHessian Z x) ∂volume) ^ (1 / 3 : ℝ) := by
  obtain ⟨η, L, hη2, hη_rng, hη_one, hη_supp, hη_sub, hL_nn, hgrad, _⟩ :=
    exists_smooth_cutoff_ball x₀ hr₁ hr₁₀
  obtain ⟨CC, hCC_nn, hCC⟩ := cacc_uniform_bounded_kAdm (N := N) hm1 hmk hkN
    (by linarith : 1 ≤ 5 * M + 4) hL_nn
  set K0 : ℝ := CC
  set KA : ℝ := (k : ℝ) * (N : ℝ) * L ^ 2
  set KB : ℝ := (N : ℝ)
  set KC : ℝ := ((k : ℝ) * (N : ℝ) * (M + 1) + (N : ℝ) * 5) * CC
  set Ctot : ℝ := max ((M + 1) * K0) (K0 + KA + KB + KC)
  refine ⟨Ctot, le_trans (by positivity : 0 ≤ (M + 1) * K0) (le_max_left _ _), ?_⟩
  intro Z Z₁ Z₂ hZ hZ₁ hZ₂ hZ_adm hZ₁_adm hZ₂_adm hZ_bnd hZ₁_bnd hZ₂_bnd hS1 hS2 g hg_bnd hg_int
  have hη1 : ContDiff ℝ 1 η := hη2.of_le (by norm_num)
  obtain ⟨hCZ0, hCZ1, hCZ2⟩ := hCC hZ hZ_adm hZ_bnd hη1 hη_rng hη_supp hη_sub hgrad
  obtain ⟨_, _, hCZ₁2⟩ := hCC hZ₁ hZ₁_adm hZ₁_bnd hη1 hη_rng hη_supp hη_sub hgrad
  obtain ⟨_, _, hCZ₂2⟩ := hCC hZ₂ hZ₂_adm hZ₂_bnd hη1 hη_rng hη_supp hη_sub hgrad
  set I0 : ℝ := ∫ x in Metric.ball x₀ r₀,
    g x * elemSymmMatrix (m - 1) (euclidHessian Z x) ∂volume
  set I1 : ℝ := ∫ x in Metric.ball x₀ r₁, g x * elemSymmMatrix m (euclidHessian Z x) ∂volume
  have hI0_nn : 0 ≤ I0 := setIntegral_nonneg measurableSet_ball fun x hx ↦
    mul_nonneg (hg_bnd x hx).1 (elemSymmMatrix_nonneg_of_adm (by omega) (hZ_adm x hx))
  have hr₁_sub_tsupp : Metric.ball x₀ r₁ ⊆ tsupport η := fun x hx ↦
    subset_closure (by rw [Function.mem_support, hη_one x (Metric.ball_subset_closedBall hx)]
                       exact one_ne_zero)
  have hSm_int_tsupp : IntegrableOn
      (fun x ↦ η x ^ (2 * m) * elemSymmMatrix m (euclidHessian Z x)) (tsupport η) volume :=
    ((hη1.continuous.pow (2 * m)).continuousOn.mul fun x hx ↦
      (contDiffAt_elemSymmMatrix_hessianMatrix (hZ.contDiffAt (isOpen_ball.mem_nhds (hη_sub hx)))
        m).continuousAt.continuousWithinAt).integrableOn_compact hη_supp
  have hmass_Sm : ∫ x in Metric.ball x₀ r₁, elemSymmMatrix m (euclidHessian Z x) ∂volume ≤ K0 := by
    have heq : ∫ x in Metric.ball x₀ r₁, elemSymmMatrix m (euclidHessian Z x) ∂volume =
        ∫ x in Metric.ball x₀ r₁, η x ^ (2 * m) * elemSymmMatrix m (euclidHessian Z x) ∂volume :=
      setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
        rw [hη_one x (Metric.ball_subset_closedBall hx), one_pow, one_mul]
    rw [heq]
    refine (setIntegral_mono_set hSm_int_tsupp ?_ (Eventually.of_forall hr₁_sub_tsupp)).trans hCZ0
    filter_upwards [ae_restrict_mem (isClosed_tsupport η).measurableSet] with x hx
    exact mul_nonneg (pow_nonneg (hη_rng x).1 _)
      (elemSymmMatrix_nonneg_of_adm (by omega) (hZ_adm x (hη_sub hx)))
  have hcl : Metric.closedBall x₀ r₁ ⊆ Metric.ball x₀ r₀ := Metric.closedBall_subset_ball hr₁₀
  have hSm_int_r1 : IntegrableOn (fun x ↦ elemSymmMatrix m (euclidHessian Z x))
      (Metric.ball x₀ r₁) volume :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall x₀ r₁) fun x hx ↦
      (contDiffAt_elemSymmMatrix_hessianMatrix (hZ.contDiffAt (isOpen_ball.mem_nhds (hcl hx)))
        m).continuousAt.continuousWithinAt).mono_set Metric.ball_subset_closedBall
  have hgSm_int_r1 : IntegrableOn (fun x ↦ g x * elemSymmMatrix m (euclidHessian Z x))
      (Metric.ball x₀ r₁) volume :=
    (((hZ₂.sub hZ₁).continuousOn.mono hcl).mul fun x hx ↦
      (contDiffAt_elemSymmMatrix_hessianMatrix (hZ.contDiffAt (isOpen_ball.mem_nhds (hcl hx)))
        m).continuousAt.continuousWithinAt).integrableOn_compact
      (isCompact_closedBall x₀ r₁) |>.mono_set Metric.ball_subset_closedBall
  by_cases hI0_ge1 : 1 ≤ I0
  · have h1 : I1 ≤ (M + 1) * K0 := by
      have hmono := setIntegral_mono_on hgSm_int_r1 (hSm_int_r1.const_mul (M + 1))
        measurableSet_ball fun x hx ↦ mul_le_mul_of_nonneg_right
          (hg_bnd x (Metric.ball_subset_ball hr₁₀.le hx)).2
          (elemSymmMatrix_nonneg_of_adm (by omega) (hZ_adm x (Metric.ball_subset_ball hr₁₀.le hx)))
      rw [integral_const_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left hmass_Sm (by positivity))
    have hpow_ge1 : 1 ≤ I0 ^ (1 / 3 : ℝ) := Real.one_le_rpow hI0_ge1 (by norm_num)
    have hCtot_nn : 0 ≤ Ctot := le_trans (by positivity : 0 ≤ (M + 1) * K0) (le_max_left _ _)
    calc I1 ≤ (M + 1) * K0 := h1
      _ ≤ Ctot := le_max_left _ _
      _ ≤ Ctot * I0 ^ (1 / 3 : ℝ) := le_mul_of_one_le_right hCtot_nn hpow_ge1
  · have hI0_lt1 : I0 < 1 := not_le.mp hI0_ge1
    have hkey : ∀ {lam θ : ℝ}, 0 < lam → 0 < θ →
        I1 ≤ K0 * lam + KA / θ * I0 + KB / (lam * θ) * I0 + KC * θ := fun {lam θ} hlam hθ ↦ by
      have hk := stability_induct_key hm1 hmk hkN hr₁₀ hM hlam hθ hη1 hη_rng hη_one hη_supp hη_sub
        hgrad hZ hZ₁ hZ₂ hZ_adm hZ₁_adm hZ₂_adm hS1 hS2 hg_bnd hg_int hmass_Sm hCZ1 hCZ2 hCZ₁2
        hCZ₂2
      dsimp only [I1, I0, K0, KA, KB, KC]; linarith
    by_cases hI0_eq0 : I0 = 0
    · have hI1_le0 : I1 ≤ 0 := by
        by_contra hpos
        push Not at hpos
        set eps : ℝ := I1 / (2 * (K0 + KC + 1))
        have heps_pos : 0 < eps := div_pos hpos (by positivity)
        have h1 := hkey heps_pos heps_pos
        rw [hI0_eq0, mul_zero, mul_zero, add_zero, add_zero] at h1
        have h2 : K0 * eps + KC * eps < I1 := by
          dsimp only [eps]
          have hden : (0 : ℝ) < 2 * (K0 + KC + 1) := by positivity
          rw [← add_mul, mul_div_assoc', div_lt_iff₀ hden]
          nlinarith
        linarith
      rw [hI0_eq0, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), mul_zero]
      exact hI1_le0
    · have hI0_pos : 0 < I0 := lt_of_le_of_ne hI0_nn (Ne.symm hI0_eq0)
      set t : ℝ := I0 ^ (1 / 3 : ℝ)
      have ht_pos : 0 < t := Real.rpow_pos_of_pos hI0_pos _
      have ht_le1 : t ≤ 1 := Real.rpow_le_one hI0_nn hI0_lt1.le (by norm_num)
      have ht3 : t ^ 3 = I0 := by
        dsimp only [t]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hI0_nn]; norm_num
      have h1 := hkey ht_pos ht_pos
      have hfrac1 : I0 / t ≤ t := by
        rw [div_le_iff₀ ht_pos, ← ht3]; nlinarith [sq_nonneg t]
      have hfrac2 : I0 / (t * t) = t := by
        rw [div_eq_iff (mul_pos ht_pos ht_pos).ne', ← ht3]; ring
      have hKA : KA / t * I0 ≤ KA * t := by
        rw [div_mul_eq_mul_div, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hfrac1 (by positivity)
      have hKB : KB / (t * t) * I0 = KB * t := by
        rw [div_mul_eq_mul_div, mul_div_assoc, hfrac2]
      have hle : I1 ≤ (K0 + KA + KB + KC) * t := by linarith
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht_pos.le)

/-- Smooth $k$-admissible regularized maximum
$h_\varepsilon = \frac{1}{2}(u + v + \sqrt{(u - v)^2 + \varepsilon^2})$. -/
private lemma smooth_max_kAdm {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {u v : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 3 u U) (hv : ContDiffOn ℝ 3 v U)
    (hu_adm : ∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian u x))
    (hv_adm : ∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian v x))
    {ε : ℝ} (hε : 0 < ε) :
    let h : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun x ↦ (u x + v x + Real.sqrt ((u x - v x) ^ 2 + ε ^ 2)) / 2
    ContDiffOn ℝ 3 h U ∧
    (∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian h x)) ∧
    (∀ x ∈ U, u x ≤ h x ∧ v x ≤ h x ∧
      h x - u x ≤ |u x - v x| + ε ∧ h x - v x ≤ |u x - v x| + ε ∧
      h x ≤ max (u x) (v x) + ε / 2) := by
  intro h
  let f : ℝ → ℝ := fun s ↦ Real.sqrt (s ^ 2 + ε ^ 2)
  have hpos : ∀ s : ℝ, 0 < s ^ 2 + ε ^ 2 := fun s ↦ by positivity
  have hf_cd : ContDiff ℝ 3 f :=
    ((contDiff_id.pow 2).add contDiff_const).sqrt fun s ↦ (hpos s).ne'
  have hf_d1 : ∀ s, deriv f s = s / f s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + ε ^ 2) (2 * s) s := by
      convert (hasDerivAt_pow 2 s).add_const (ε ^ 2) using 1; ring
    have h2 := (Real.hasDerivAt_sqrt (hpos s).ne').comp s h1
    have hval : 1 / (2 * f s) * (2 * s) = s / f s := by
      have hfp : 0 < f s := Real.sqrt_pos.mpr (hpos s)
      field_simp [hfp.ne']
    rw [hval] at h2; exact h2.deriv
  have hf_d2 : ∀ s, deriv (deriv f) s = ε ^ 2 / (f s ^ 3) := fun s ↦ by
    rw [show deriv f = fun t ↦ t / f t from funext hf_d1]
    have hfp : 0 < f s := Real.sqrt_pos.mpr (hpos s)
    have hfd : HasDerivAt f (s / f s) s := by
      rw [← hf_d1 s]; exact (hf_cd.differentiable (by norm_num) s).hasDerivAt
    have hq := (hasDerivAt_id s).div hfd hfp.ne'
    have hsq : f s ^ 2 = s ^ 2 + ε ^ 2 := Real.sq_sqrt (hpos s).le
    have hval : (1 * f s - s * (s / f s)) / f s ^ 2 = ε ^ 2 / f s ^ 3 := by
      field_simp [hfp.ne']; nlinarith
    dsimp only [id] at hq
    rw [hval] at hq; exact hq.deriv
  have hf_d1_abs : ∀ s, |deriv f s| ≤ 1 := fun s ↦ by
    rw [hf_d1 s, abs_div, abs_of_pos (Real.sqrt_pos.mpr (hpos s)),
      div_le_one (Real.sqrt_pos.mpr (hpos s))]
    calc |s| = Real.sqrt (s ^ 2) := (Real.sqrt_sq_eq_abs s).symm
      _ ≤ Real.sqrt (s ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have hf_d2_nn : ∀ s, 0 ≤ deriv (deriv f) s := fun s ↦ by
    rw [hf_d2 s]; exact div_nonneg (sq_nonneg ε) (pow_nonneg (Real.sqrt_nonneg _) 3)
  have hh_cd : ContDiffOn ℝ 3 h U :=
    ((hu.add hv).add (hf_cd.comp_contDiffOn (hu.sub hv))).div_const 2
  have hh_adm : ∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian h x) := fun x hx ↦ by
    have hu2 : ContDiffAt ℝ 2 u x := (hu.of_le (by norm_num)).contDiffAt (hU.mem_nhds hx)
    have hv2 : ContDiffAt ℝ 2 v x := (hv.of_le (by norm_num)).contDiffAt (hU.mem_nhds hx)
    have hfu : ContDiffAt ℝ 2 (f ∘ fun y ↦ u y - v y) x :=
      (hf_cd.of_le (by norm_num)).contDiffAt.comp x (hu2.sub hv2)
    have hh_eq : h = fun y ↦ (1 / 2 : ℝ) * (u y + v y + (f ∘ fun z ↦ u z - v z) y) := by
      ext y; dsimp only [h, f, Function.comp_apply]; ring
    rw [hh_eq, hessianMatrix_const_mul (1 / 2) ((hu2.add hv2).add hfu),
      hessianMatrix_add (hu2.add hv2) hfu, hessianMatrix_add hu2 hv2,
      hessianMatrix_comp_real (hf_cd.of_le (by norm_num)) (hu2.sub hv2),
      hessianMatrix_sub' hu2 hv2]
    set a : ℝ := deriv f (u x - v x)
    set b : ℝ := deriv (deriv f) (u x - v x)
    have ha1 : 0 ≤ (1 + a) / 2 := by linarith [(abs_le.mp (hf_d1_abs (u x - v x))).1]
    have ha2 : 0 ≤ (1 - a) / 2 := by linarith [(abs_le.mp (hf_d1_abs (u x - v x))).2]
    have hb : 0 ≤ b / 2 := div_nonneg (hf_d2_nn _) zero_le_two
    have hrearr : (1 / 2 : ℝ) •
        (euclidHessian u x + euclidHessian v x +
          (a • (euclidHessian u x - euclidHessian v x) +
            b • Matrix.vecMulVec (gradVec (fun y ↦ u y - v y) x)
              (gradVec (fun y ↦ u y - v y) x))) =
      ((1 + a) / 2) • euclidHessian u x +
        (((1 - a) / 2) • euclidHessian v x +
          (b / 2) • Matrix.vecMulVec (gradVec (fun y ↦ u y - v y) x)
            (gradVec (fun y ↦ u y - v y) x)) := by
      ext i j; simp; ring
    rw [hrearr]
    exact ((hu_adm x hx).smul ha1).add hk1 hkN (((hv_adm x hx).smul ha2).add hk1 hkN
      ((isKAdmissibleMatrix_vecMulVec_self hk1 hkN _).smul hb))
  refine ⟨hh_cd, hh_adm, fun x _ ↦ ?_⟩
  have h1 : |u x - v x| ≤ Real.sqrt ((u x - v x) ^ 2 + ε ^ 2) := by
    calc |u x - v x| = Real.sqrt ((u x - v x) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((u x - v x) ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have h2 : Real.sqrt ((u x - v x) ^ 2 + ε ^ 2) ≤ |u x - v x| + ε := by
    have hsq : (u x - v x) ^ 2 + ε ^ 2 ≤ (|u x - v x| + ε) ^ 2 := by
      rw [add_sq, sq_abs]; nlinarith [abs_nonneg (u x - v x)]
    calc Real.sqrt ((u x - v x) ^ 2 + ε ^ 2)
        ≤ Real.sqrt ((|u x - v x| + ε) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = |u x - v x| + ε := Real.sqrt_sq (by linarith [abs_nonneg (u x - v x)])
  have habs_max : (u x + v x + |u x - v x|) / 2 = max (u x) (v x) := by
    rcases le_total (u x) (v x) with huv | hvu
    · rw [max_eq_right huv, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left hvu, abs_of_nonneg (by linarith)]; ring
  dsimp only [h]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith [le_max_left (u x) (v x)]
  · linarith [le_max_right (u x) (v x)]
  · have := neg_le_abs (u x - v x); linarith
  · have := le_abs_self (u x - v x); linarith
  · linarith

/-- **Bounded $L^1$-to-$S_k$ Stability**: for $1 \le k \le N$, concentric balls
$B_r(x_0) \Subset B_R(x_0)$, and $M \ge 1$, there exists $C = C(N, k, M, r, R) \ge 0$ such that
for all smooth $k$-admissible $u, v \in [-M, 0]$ on $B_R(x_0)$, $B \ge 0$, and
$\varphi \in C_c^2(B_r(x_0))$ with $|D^2\varphi_{ij}| \le B$,
$$
  \Bigl|\int_{\mathrm{tsupport}\,\varphi} \varphi\,(F_k[u] - F_k[v])\Bigr|
  \le C\, B\, \Bigl(\int_{B_R(x_0)} |u - v|\Bigr)^{3^{-(k-1)}}.
$$ -/
public theorem bounded_L1_kHessian_stability {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r R M : ℝ} (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u v φ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ},
        ContDiffOn ℝ 3 u (Metric.ball x₀ R) →
        ContDiffOn ℝ 3 v (Metric.ball x₀ R) →
        (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian u x)) →
        (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian v x)) →
        (∀ x ∈ Metric.ball x₀ R, -M ≤ u x ∧ u x ≤ 0) →
        (∀ x ∈ Metric.ball x₀ R, -M ≤ v x ∧ v x ≤ 0) →
        ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball x₀ r →
        0 ≤ B → (∀ x i j, |euclidHessian φ x i j| ≤ B) →
        |∫ x in tsupport φ, φ x * (kHessianOp k u x - kHessianOp k v x) ∂volume| ≤
          C * B * (∫ x in Metric.ball x₀ R, |u x - v x| ∂volume) ^
            ((1 / 3 : ℝ) ^ (k - 1)) := by
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    refine ⟨((N - 0 : ℕ) : ℝ) * (N : ℝ) ^ 2, by positivity,
      fun {u v φ B} hu hv hu_adm hv_adm hu_bnd hv_bnd hφ hφ_supp hφ_sub hB hhess ↦ ?_⟩
    have hdiff := diff_kHessianOp_integral_le le_rfl hkN isOpen_ball hu hv hu_adm hv_adm
      hφ hφ_supp (hφ_sub.trans (Metric.ball_subset_ball hrR.le)) hB hhess
    simp only [Nat.sub_self, elemSymmMatrix_zero, mul_one, pow_zero, Real.rpow_one] at hdiff ⊢
    have huv_int : IntegrableOn (fun x ↦ |u x - v x|) (Metric.ball x₀ R) volume := by
      refine (integrableOn_const (hs := measure_ball_lt_top.ne) (C := 2 * M)).mono'
        ((hu.continuousOn.sub hv.continuousOn).abs.aestronglyMeasurable measurableSet_ball) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      have h1 := hu_bnd x hx; have h2 := hv_bnd x hx
      rw [abs_le]; constructor <;> linarith
    have hmono : ∫ x in tsupport φ, |u x - v x| ∂volume ≤
        ∫ x in Metric.ball x₀ R, |u x - v x| ∂volume :=
      setIntegral_mono_set huv_int (Eventually.of_forall fun x ↦ abs_nonneg _)
        (Eventually.of_forall (hφ_sub.trans (Metric.ball_subset_ball hrR.le)))
    exact hdiff.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
  · have hk2 : 2 ≤ k := by omega
    let rad : ℕ → ℝ := fun j ↦ R - (j : ℝ) / ((k - 1 : ℕ) : ℝ) * (R - r)
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrad_pos : ∀ j, j ≤ k - 1 → 0 < rad j := fun j hj ↦ by
      have hfrac : (j : ℝ) / ((k - 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hkm1_pos]; exact_mod_cast hj
      dsimp only [rad]; nlinarith
    have hrad_le : ∀ j, rad j ≤ R := fun j ↦ by
      have : 0 ≤ (j : ℝ) / ((k - 1 : ℕ) : ℝ) * (R - r) :=
        mul_nonneg (div_nonneg (Nat.cast_nonneg _) hkm1_pos.le) (by linarith)
      dsimp only [rad]; linarith
    have hrad_dec : ∀ j, rad (j + 1) < rad j := fun j ↦ by
      dsimp only [rad]
      have hlt : (j : ℝ) / ((k - 1 : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) := by
        rw [div_lt_div_iff_of_pos_right hkm1_pos]; push_cast; linarith
      nlinarith
    have hiter : ∀ m : ℕ, m ≤ k - 1 → ∃ Cm : ℝ, 0 ≤ Cm ∧
        ∀ {Z Z₁ Z₂ : EuclideanSpace ℝ (Fin N) → ℝ},
          ContDiffOn ℝ 3 Z (Metric.ball x₀ R) →
          ContDiffOn ℝ 3 Z₁ (Metric.ball x₀ R) →
          ContDiffOn ℝ 3 Z₂ (Metric.ball x₀ R) →
          (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian Z x)) →
          (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian Z₁ x)) →
          (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian Z₂ x)) →
          (∀ x ∈ Metric.ball x₀ R, 1 ≤ -Z x ∧ -Z x ≤ 5 * M + 4) →
          (∀ x ∈ Metric.ball x₀ R, 1 ≤ -Z₁ x ∧ -Z₁ x ≤ 5 * M + 4) →
          (∀ x ∈ Metric.ball x₀ R, 1 ≤ -Z₂ x ∧ -Z₂ x ≤ 5 * M + 4) →
          (∀ j ≤ m, ∀ x ∈ Metric.ball x₀ R,
            elemSymmMatrix j (euclidHessian Z x) ≤ elemSymmMatrix j (euclidHessian Z₁ x) ∧
            elemSymmMatrix j (euclidHessian Z x) ≤ elemSymmMatrix j (euclidHessian Z₂ x)) →
          let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ Z₂ x - Z₁ x
          (∀ x ∈ Metric.ball x₀ R, 0 ≤ g x ∧ g x ≤ M + 1) →
          ∫ x in Metric.ball x₀ (rad m), g x * elemSymmMatrix m (euclidHessian Z x) ∂volume ≤
            Cm * (∫ x in Metric.ball x₀ R, g x ∂volume) ^ ((1 / 3 : ℝ) ^ m) := by
      intro m
      induction m with
      | zero =>
        intro _
        refine ⟨1, zero_le_one, fun {Z Z₁ Z₂} _ _ _ _ _ _ _ _ _ _ _ ↦ ?_⟩
        simp [rad, elemSymmMatrix_zero]
      | succ m ih =>
        intro hm_le
        obtain ⟨Cprev, hCprev_nn, hprev⟩ := ih (by omega)
        obtain ⟨Cstep, hCstep_nn, hstep⟩ := stability_induct_step (N := N) (k := k) (m := m + 1)
          (by omega) (by omega) hkN (hrad_pos (m + 1) hm_le) (hrad_dec m) hM
        refine ⟨Cstep * Cprev ^ (1 / 3 : ℝ), by positivity, ?_⟩
        intro Z Z₁ Z₂ hZ hZ₁ hZ₂ hZ_adm hZ₁_adm hZ₂_adm hZ_bnd hZ₁_bnd hZ₂_bnd hS g hg_bnd
        have hsub : Metric.ball x₀ (rad m) ⊆ Metric.ball x₀ R := Metric.ball_subset_ball (hrad_le m)
        have hI_int_m : IntegrableOn
            (fun x ↦ g x * elemSymmMatrix m (euclidHessian Z x))
            (Metric.ball x₀ (rad m)) volume := by
          by_cases hm0 : m = 0
          · subst hm0
            have hrad0 : rad 0 = R := by simp [rad]
            rw [hrad0]
            simp only [elemSymmMatrix_zero, mul_one]
            exact (integrableOn_const (hs := measure_ball_lt_top.ne) (C := M + 1)).mono'
              ((hZ₂.continuousOn.sub hZ₁.continuousOn).aestronglyMeasurable measurableSet_ball)
              ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
                rw [Real.norm_of_nonneg (hg_bnd x hx).1]; exact (hg_bnd x hx).2)
          · have hlt : rad m < R := by
              have hmp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
              dsimp only [rad]
              have : 0 < (m : ℝ) / ((k - 1 : ℕ) : ℝ) * (R - r) :=
                mul_pos (div_pos hmp hkm1_pos) (by linarith)
              linarith
            have hcl : Metric.closedBall x₀ (rad m) ⊆ Metric.ball x₀ R :=
              Metric.closedBall_subset_ball hlt
            exact (((hZ₂.continuousOn.sub hZ₁.continuousOn).mono hcl).mul fun x hx ↦
              (contDiffAt_elemSymmMatrix_hessianMatrix
                (hZ.contDiffAt (isOpen_ball.mem_nhds (hcl hx)))
                m).continuousAt.continuousWithinAt).integrableOn_compact
              (isCompact_closedBall x₀ (rad m)) |>.mono_set Metric.ball_subset_closedBall
        have hst := hstep (hZ.mono hsub) (hZ₁.mono hsub) (hZ₂.mono hsub)
          (fun x hx ↦ hZ_adm x (hsub hx)) (fun x hx ↦ hZ₁_adm x (hsub hx))
          (fun x hx ↦ hZ₂_adm x (hsub hx)) (fun x hx ↦ hZ_bnd x (hsub hx))
          (fun x hx ↦ hZ₁_bnd x (hsub hx)) (fun x hx ↦ hZ₂_bnd x (hsub hx))
          (fun x hx ↦ (hS m (by omega) x (hsub hx)).1)
          (fun x hx ↦ (hS m (by omega) x (hsub hx)).2)
          (fun x hx ↦ hg_bnd x (hsub hx)) hI_int_m
        have hpr := hprev hZ hZ₁ hZ₂ hZ_adm hZ₁_adm hZ₂_adm hZ_bnd hZ₁_bnd hZ₂_bnd
          (fun j hj x hx ↦ hS j (by omega) x hx) hg_bnd
        have hIm_nn : 0 ≤ ∫ x in Metric.ball x₀ (rad m),
            g x * elemSymmMatrix m (euclidHessian Z x) ∂volume :=
          setIntegral_nonneg measurableSet_ball fun x hx ↦
            mul_nonneg (hg_bnd x (hsub hx)).1
              (elemSymmMatrix_nonneg_of_adm (by omega) (hZ_adm x (hsub hx)))
        have hg_nn : 0 ≤ ∫ x in Metric.ball x₀ R, g x ∂volume :=
          setIntegral_nonneg measurableSet_ball fun x hx ↦ (hg_bnd x hx).1
        have hpow := Real.rpow_le_rpow hIm_nn hpr (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [Real.mul_rpow hCprev_nn (Real.rpow_nonneg hg_nn _), ← Real.rpow_mul hg_nn,
          ← pow_succ] at hpow
        calc ∫ x in Metric.ball x₀ (rad (m + 1)),
              g x * elemSymmMatrix (m + 1) (euclidHessian Z x) ∂volume
            ≤ Cstep * (∫ x in Metric.ball x₀ (rad m),
                g x * elemSymmMatrix m (euclidHessian Z x) ∂volume) ^ (1 / 3 : ℝ) := hst
          _ ≤ Cstep * (Cprev ^ (1 / 3 : ℝ) *
                (∫ x in Metric.ball x₀ R, g x ∂volume) ^ ((1 / 3 : ℝ) ^ (m + 1))) :=
              mul_le_mul_of_nonneg_left hpow hCstep_nn
          _ = Cstep * Cprev ^ (1 / 3 : ℝ) *
                (∫ x in Metric.ball x₀ R, g x ∂volume) ^ ((1 / 3 : ℝ) ^ (m + 1)) := by ring
    obtain ⟨Citer, hCiter_nn, hCiter⟩ := hiter (k - 1) le_rfl
    have hrad_end : rad (k - 1) = r := by
      dsimp only [rad]; rw [div_self hkm1_pos.ne', one_mul]; ring
    set Ctot : ℝ := 2 * ((N - (k - 1) : ℕ) : ℝ) * (N : ℝ) ^ 2 * Citer
    refine ⟨Ctot, by positivity,
      fun {u v φ B} hu hv hu_adm hv_adm hu_bnd hv_bnd hφ hφ_supp hφ_sub hB hhess ↦ ?_⟩
    have huv_int : IntegrableOn (fun x ↦ |u x - v x|) (Metric.ball x₀ R) volume := by
      refine (integrableOn_const (hs := measure_ball_lt_top.ne) (C := 2 * M)).mono'
        ((hu.continuousOn.sub hv.continuousOn).abs.aestronglyMeasurable measurableSet_ball) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      have h1 := hu_bnd x hx; have h2 := hv_bnd x hx
      rw [abs_le]; constructor <;> linarith
    have heps_bnd : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        |∫ x in tsupport φ, φ x * (kHessianOp k u x - kHessianOp k v x) ∂volume| ≤
          Ctot * B * (∫ x in Metric.ball x₀ R, |u x - v x| ∂volume +
            ε * volume.real (Metric.ball x₀ R)) ^ ((1 / 3 : ℝ) ^ (k - 1)) := by
      intro ε hε hε1
      obtain ⟨hh_cd, hh_adm, hh_bnd⟩ := smooth_max_kAdm hk1 hkN isOpen_ball hu hv hu_adm hv_adm hε
      let h : EuclideanSpace ℝ (Fin N) → ℝ :=
        fun x ↦ (u x + v x + Real.sqrt ((u x - v x) ^ 2 + ε ^ 2)) / 2
      have hh_bnd' : ∀ x ∈ Metric.ball x₀ R,
          u x ≤ h x ∧ v x ≤ h x ∧ h x - u x ≤ |u x - v x| + ε ∧
          h x - v x ≤ |u x - v x| + ε ∧ h x ≤ max (u x) (v x) + ε / 2 := hh_bnd
      let Z : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ u x + v x + h x - (M + 2)
      let Zu : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ Z x + u x - 1
      let Zv : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ Z x + v x - 1
      let Zh : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ Z x + h x - 1
      have hZ_cd : ContDiffOn ℝ 3 Z (Metric.ball x₀ R) :=
        ((hu.add hv).add hh_cd).sub contDiffOn_const
      have hZu_cd : ContDiffOn ℝ 3 Zu (Metric.ball x₀ R) := (hZ_cd.add hu).sub contDiffOn_const
      have hZv_cd : ContDiffOn ℝ 3 Zv (Metric.ball x₀ R) := (hZ_cd.add hv).sub contDiffOn_const
      have hZh_cd : ContDiffOn ℝ 3 Zh (Metric.ball x₀ R) := (hZ_cd.add hh_cd).sub contDiffOn_const
      have hZ_hess : ∀ x ∈ Metric.ball x₀ R,
          euclidHessian Z x = euclidHessian u x + euclidHessian v x + euclidHessian h x :=
        fun x hx ↦ by
          have hu2 : ContDiffAt ℝ 2 u x :=
            (hu.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hx)
          have hv2 : ContDiffAt ℝ 2 v x :=
            (hv.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hx)
          have hh2 : ContDiffAt ℝ 2 h x :=
            (hh_cd.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hx)
          have hZ_eq : Z = fun y ↦ (u y + v y + h y) + (-(M + 2)) := by
            ext y; dsimp only [Z]; ring
          rw [hZ_eq, euclidHessian_add_const, hessianMatrix_add (hu2.add hv2) hh2,
            hessianMatrix_add hu2 hv2]
      have hZ_adm : ∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian Z x) :=
        fun x hx ↦ by
          rw [hZ_hess x hx]
          exact ((hu_adm x hx).add hk1 hkN (hv_adm x hx)).add hk1 hkN (hh_adm x hx)
      have hZu_hess : ∀ x ∈ Metric.ball x₀ R,
          euclidHessian Zu x = euclidHessian Z x + euclidHessian u x := fun x hx ↦ by
        have hZ2 : ContDiffAt ℝ 2 Z x :=
          (hZ_cd.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hx)
        have hu2 : ContDiffAt ℝ 2 u x :=
          (hu.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hx)
        have hZu_eq : Zu = fun y ↦ (Z y + u y) + (-1 : ℝ) := by ext y; dsimp only [Zu]; ring
        rw [hZu_eq, euclidHessian_add_const, hessianMatrix_add hZ2 hu2]
      have hZv_hess : ∀ x ∈ Metric.ball x₀ R,
          euclidHessian Zv x = euclidHessian Z x + euclidHessian v x := fun x hx ↦ by
        have hZ2 : ContDiffAt ℝ 2 Z x :=
          (hZ_cd.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hx)
        have hv2 : ContDiffAt ℝ 2 v x :=
          (hv.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hx)
        have hZv_eq : Zv = fun y ↦ (Z y + v y) + (-1 : ℝ) := by ext y; dsimp only [Zv]; ring
        rw [hZv_eq, euclidHessian_add_const, hessianMatrix_add hZ2 hv2]
      have hZh_hess : ∀ x ∈ Metric.ball x₀ R,
          euclidHessian Zh x = euclidHessian Z x + euclidHessian h x := fun x hx ↦ by
        have hZ2 : ContDiffAt ℝ 2 Z x :=
          (hZ_cd.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hx)
        have hh2 : ContDiffAt ℝ 2 h x :=
          (hh_cd.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hx)
        have hZh_eq : Zh = fun y ↦ (Z y + h y) + (-1 : ℝ) := by ext y; dsimp only [Zh]; ring
        rw [hZh_eq, euclidHessian_add_const, hessianMatrix_add hZ2 hh2]
      have hZu_adm : ∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian Zu x) :=
        fun x hx ↦ by rw [hZu_hess x hx]; exact (hZ_adm x hx).add hk1 hkN (hu_adm x hx)
      have hZv_adm : ∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian Zv x) :=
        fun x hx ↦ by rw [hZv_hess x hx]; exact (hZ_adm x hx).add hk1 hkN (hv_adm x hx)
      have hZh_adm : ∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian Zh x) :=
        fun x hx ↦ by rw [hZh_hess x hx]; exact (hZ_adm x hx).add hk1 hkN (hh_adm x hx)
      have hh_range : ∀ x ∈ Metric.ball x₀ R, -M ≤ h x ∧ h x ≤ 1 / 2 := fun x hx ↦ by
        have h1 := hu_bnd x hx; have h2 := hv_bnd x hx; have h3 := hh_bnd' x hx
        have hmax : max (u x) (v x) ≤ 0 := max_le h1.2 h2.2
        exact ⟨by linarith, by linarith⟩
      have hZ_bnd : ∀ x ∈ Metric.ball x₀ R, 1 ≤ -Z x ∧ -Z x ≤ 5 * M + 4 := fun x hx ↦ by
        have h1 := hu_bnd x hx; have h2 := hv_bnd x hx; have h3 := hh_range x hx
        dsimp only [Z]; constructor <;> linarith
      have hZu_bnd : ∀ x ∈ Metric.ball x₀ R, 1 ≤ -Zu x ∧ -Zu x ≤ 5 * M + 4 := fun x hx ↦ by
        have h1 := hu_bnd x hx; have h2 := hv_bnd x hx; have h3 := hh_range x hx
        dsimp only [Zu, Z]; constructor <;> linarith
      have hZv_bnd : ∀ x ∈ Metric.ball x₀ R, 1 ≤ -Zv x ∧ -Zv x ≤ 5 * M + 4 := fun x hx ↦ by
        have h1 := hu_bnd x hx; have h2 := hv_bnd x hx; have h3 := hh_range x hx
        dsimp only [Zv, Z]; constructor <;> linarith
      have hZh_bnd : ∀ x ∈ Metric.ball x₀ R, 1 ≤ -Zh x ∧ -Zh x ≤ 5 * M + 4 := fun x hx ↦ by
        have h1 := hu_bnd x hx; have h2 := hv_bnd x hx; have h3 := hh_range x hx
        dsimp only [Zh, Z]; constructor <;> linarith
      -- Apply hCiter to (Z, Zu, Zh) for g1 = h - u and (Z, Zv, Zh) for g2 = h - v
      have hiter1 := hCiter hZ_cd hZu_cd hZh_cd hZ_adm hZu_adm hZh_adm
        hZ_bnd hZu_bnd hZh_bnd
        (fun j hj x hx ↦
          ⟨(by rw [hZu_hess x hx]
               exact elemSymmMatrix_le_add_all (m := j) (by omega) hkN (hZ_adm x hx) (hu_adm x hx)),
           (by rw [hZh_hess x hx]
               exact elemSymmMatrix_le_add_all (m := j) (by omega) hkN
                 (hZ_adm x hx) (hh_adm x hx))⟩)
        (fun x hx ↦ by
          have h1 := hu_bnd x hx; have h3 := hh_bnd' x hx; have hr := hh_range x hx
          have heq : Zh x - Zu x = h x - u x := by dsimp only [Zh, Zu]; ring
          dsimp only; rw [heq]; constructor <;> linarith)
      have hiter2 := hCiter hZ_cd hZv_cd hZh_cd hZ_adm hZv_adm hZh_adm
        hZ_bnd hZv_bnd hZh_bnd
        (fun j hj x hx ↦
          ⟨(by rw [hZv_hess x hx]
               exact elemSymmMatrix_le_add_all (m := j) (by omega) hkN (hZ_adm x hx) (hv_adm x hx)),
           (by rw [hZh_hess x hx]
               exact elemSymmMatrix_le_add_all (m := j) (by omega) hkN
                 (hZ_adm x hx) (hh_adm x hx))⟩)
        (fun x hx ↦ by
          have h2 := hv_bnd x hx; have h3 := hh_bnd' x hx; have hr := hh_range x hx
          have heq : Zh x - Zv x = h x - v x := by dsimp only [Zh, Zv]; ring
          dsimp only; rw [heq]; constructor <;> linarith)
      rw [hrad_end] at hiter1 hiter2
      have hhh_cd : ContDiffOn ℝ 3 h (Metric.ball x₀ R) := hh_cd
      have htri : |∫ x in tsupport φ, φ x * (kHessianOp k u x - kHessianOp k v x) ∂volume| ≤
          |∫ x in tsupport φ, φ x * (kHessianOp k h x - kHessianOp k u x) ∂volume| +
          |∫ x in tsupport φ, φ x * (kHessianOp k h x - kHessianOp k v x) ∂volume| := by
        have hint_fn : ∀ {w : EuclideanSpace ℝ (Fin N) → ℝ},
            ContDiffOn ℝ 3 w (Metric.ball x₀ R) →
            IntegrableOn (fun x ↦ φ x * kHessianOp k w x) (tsupport φ) volume := fun {w} hw ↦ by
          simp only [kHessianOp_def]
          exact (hφ.continuous.continuousOn.mul fun x hx ↦
            (contDiffAt_elemSymmMatrix_hessianMatrix
              (hw.contDiffAt (isOpen_ball.mem_nhds
                (Metric.ball_subset_ball hrR.le (hφ_sub hx))))
              k).continuousAt.continuousWithinAt).integrableOn_compact hφ_supp
        have hsub1 : ∫ x in tsupport φ, φ x * (kHessianOp k u x - kHessianOp k v x) ∂volume =
            (∫ x in tsupport φ, φ x * (kHessianOp k h x - kHessianOp k v x) ∂volume) -
            (∫ x in tsupport φ, φ x * (kHessianOp k h x - kHessianOp k u x) ∂volume) := by
          have ha : IntegrableOn (fun x ↦ φ x * (kHessianOp k h x - kHessianOp k v x))
              (tsupport φ) volume := by
            convert (hint_fn hhh_cd).sub (hint_fn hv) using 1; ext x; simp [mul_sub]
          have hb : IntegrableOn (fun x ↦ φ x * (kHessianOp k h x - kHessianOp k u x))
              (tsupport φ) volume := by
            convert (hint_fn hhh_cd).sub (hint_fn hu) using 1; ext x; simp [mul_sub]
          rw [← integral_sub ha hb]
          refine setIntegral_congr_fun (isClosed_tsupport φ).measurableSet fun x _ ↦ by ring
        rw [hsub1]
        exact (abs_sub _ _).trans (by rw [add_comm])
      have hdiff1 := diff_kHessianOp_integral_le hk1 hkN isOpen_ball hh_cd hu hh_adm hu_adm
        hφ hφ_supp (hφ_sub.trans (Metric.ball_subset_ball hrR.le)) hB hhess
      have hdiff2 := diff_kHessianOp_integral_le hk1 hkN isOpen_ball hh_cd hv hh_adm hv_adm
        hφ hφ_supp (hφ_sub.trans (Metric.ball_subset_ball hrR.le)) hB hhess
      have hterm_le : ∀ (w Zw : EuclideanSpace ℝ (Fin N) → ℝ)
          (hw : ContDiffOn ℝ 3 w (Metric.ball x₀ R))
          (hw_adm : ∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian w x))
          (hw_le : ∀ x ∈ Metric.ball x₀ R, w x ≤ h x ∧ h x - w x ≤ |u x - v x| + ε)
          (hZw_eq : ∀ x, Zh x - Zw x = h x - w x)
          (hS_le_Z : ∀ x ∈ Metric.ball x₀ R,
            elemSymmMatrix (k - 1) (euclidHessian (fun y ↦ h y + w y) x) ≤
              elemSymmMatrix (k - 1) (euclidHessian Z x))
          (hiter_w : ∫ x in Metric.ball x₀ r,
              (Zh x - Zw x) * elemSymmMatrix (k - 1) (euclidHessian Z x) ∂volume ≤
            Citer * (∫ x in Metric.ball x₀ R, (Zh x - Zw x) ∂volume) ^ ((1 / 3 : ℝ) ^ (k - 1))),
          ∫ x in tsupport φ, |h x - w x| *
              elemSymmMatrix (k - 1) (euclidHessian (fun y ↦ h y + w y) x) ∂volume ≤
            Citer * (∫ x in Metric.ball x₀ R, |u x - v x| ∂volume +
              ε * volume.real (Metric.ball x₀ R)) ^ ((1 / 3 : ℝ) ^ (k - 1)) := by
        intro w Zw hw hw_adm hw_le hZw_eq hS_le_Z hiter_w
        have hcl : Metric.closedBall x₀ r ⊆ Metric.ball x₀ R := Metric.closedBall_subset_ball hrR
        have hInt1 : IntegrableOn
            (fun x ↦ |h x - w x| * elemSymmMatrix (k - 1) (euclidHessian (fun y ↦ h y + w y) x))
            (tsupport φ) volume :=
          ((((hh_cd.continuousOn.sub hw.continuousOn).mono
            (hφ_sub.trans (Metric.ball_subset_ball hrR.le))).abs).mul fun x hx ↦
            (contDiffAt_elemSymmMatrix_hessianMatrix
              ((hh_cd.add hw).contDiffAt (isOpen_ball.mem_nhds
                (Metric.ball_subset_ball hrR.le (hφ_sub hx))))
              (k - 1)).continuousAt.continuousWithinAt).integrableOn_compact hφ_supp
        have hIntZ : IntegrableOn
            (fun x ↦ (Zh x - Zw x) * elemSymmMatrix (k - 1) (euclidHessian Z x))
            (Metric.ball x₀ r) volume := by
          have hcont : ContinuousOn (fun x ↦ (Zh x - Zw x) *
              elemSymmMatrix (k - 1) (euclidHessian Z x)) (Metric.closedBall x₀ r) := by
            have heq_f : (fun x ↦ (Zh x - Zw x) * elemSymmMatrix (k - 1) (euclidHessian Z x)) =
                fun x ↦ (h x - w x) * elemSymmMatrix (k - 1) (euclidHessian Z x) := by
              ext x; rw [hZw_eq x]
            rw [heq_f]
            exact ((hh_cd.continuousOn.sub hw.continuousOn).mono hcl).mul fun x hx ↦
              (contDiffAt_elemSymmMatrix_hessianMatrix
                (hZ_cd.contDiffAt (isOpen_ball.mem_nhds (hcl hx)))
                (k - 1)).continuousAt.continuousWithinAt
          exact (hcont.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
            Metric.ball_subset_closedBall
        have hle1 : ∫ x in tsupport φ, |h x - w x| *
              elemSymmMatrix (k - 1) (euclidHessian (fun y ↦ h y + w y) x) ∂volume ≤
            ∫ x in Metric.ball x₀ r,
              (Zh x - Zw x) * elemSymmMatrix (k - 1) (euclidHessian Z x) ∂volume := by
          have h1 := setIntegral_mono_on hInt1 (hIntZ.mono_set hφ_sub)
            (isClosed_tsupport φ).measurableSet fun x hx ↦ by
              have hxR : x ∈ Metric.ball x₀ R := Metric.ball_subset_ball hrR.le (hφ_sub hx)
              rw [hZw_eq x, abs_of_nonneg (by linarith [(hw_le x hxR).1])]
              exact mul_le_mul_of_nonneg_left (hS_le_Z x hxR) (by linarith [(hw_le x hxR).1])
          refine h1.trans (setIntegral_mono_set hIntZ ?_ (Eventually.of_forall hφ_sub))
          filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
          have hxR := Metric.ball_subset_ball hrR.le hx
          rw [hZw_eq x]
          exact mul_nonneg (by linarith [(hw_le x hxR).1])
            (elemSymmMatrix_nonneg_of_adm (by omega) (hZ_adm x hxR))
        have hL1_le : ∫ x in Metric.ball x₀ R, (Zh x - Zw x) ∂volume ≤
            ∫ x in Metric.ball x₀ R, |u x - v x| ∂volume +
              ε * volume.real (Metric.ball x₀ R) := by
          have hadd_int : IntegrableOn (fun x ↦ |u x - v x| + ε) (Metric.ball x₀ R) volume :=
            huv_int.add (integrableOn_const (hs := measure_ball_lt_top.ne) (C := ε))
          have hInt_g : IntegrableOn (fun x ↦ Zh x - Zw x) (Metric.ball x₀ R) volume := by
            have heq_f : (fun x ↦ Zh x - Zw x) = fun x ↦ h x - w x := funext hZw_eq
            rw [heq_f]
            exact hadd_int.mono'
              ((hh_cd.continuousOn.sub hw.continuousOn).aestronglyMeasurable measurableSet_ball)
              ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
                rw [Real.norm_of_nonneg (by linarith [(hw_le x hx).1])]
                exact (hw_le x hx).2)
          have hmono := setIntegral_mono_on hInt_g hadd_int
            measurableSet_ball fun x hx ↦ by rw [hZw_eq x]; exact (hw_le x hx).2
          rw [integral_add huv_int (integrableOn_const (hs := measure_ball_lt_top.ne) (C := ε)),
            setIntegral_const, smul_eq_mul, mul_comm (volume.real _)] at hmono
          exact hmono
        have hInt_nn : 0 ≤ ∫ x in Metric.ball x₀ R, (Zh x - Zw x) ∂volume :=
          setIntegral_nonneg measurableSet_ball fun x hx ↦ by
            rw [hZw_eq x]; linarith [(hw_le x hx).1]
        exact (hle1.trans hiter_w).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hInt_nn hL1_le (by positivity)) hCiter_nn)
      have h1 := hterm_le u Zu hu hu_adm
        (fun x hx ↦ ⟨(hh_bnd x hx).1, (hh_bnd x hx).2.2.1⟩)
        (fun x ↦ by dsimp only [Zh, Zu]; ring)
        (fun x hx ↦ by
          have hh2 : ContDiffAt ℝ 2 h x := (hhh_cd.of_le (by norm_num)).contDiffAt
            (isOpen_ball.mem_nhds hx)
          have hu2 : ContDiffAt ℝ 2 u x := (hu.of_le (by norm_num)).contDiffAt
            (isOpen_ball.mem_nhds hx)
          rw [hessianMatrix_add hh2 hu2, hZ_hess x hx,
            show euclidHessian u x + euclidHessian v x + euclidHessian h x =
              (euclidHessian h x + euclidHessian u x) + euclidHessian v x by abel]
          exact elemSymmMatrix_le_add_all (m := k - 1) (by omega) hkN
            ((hh_adm x hx).add hk1 hkN (hu_adm x hx)) (hv_adm x hx)) hiter1
      have h2 := hterm_le v Zv hv hv_adm
        (fun x hx ↦ ⟨(hh_bnd x hx).2.1, (hh_bnd x hx).2.2.2.1⟩)
        (fun x ↦ by dsimp only [Zh, Zv]; ring)
        (fun x hx ↦ by
          have hh2 : ContDiffAt ℝ 2 h x := (hhh_cd.of_le (by norm_num)).contDiffAt
            (isOpen_ball.mem_nhds hx)
          have hv2 : ContDiffAt ℝ 2 v x := (hv.of_le (by norm_num)).contDiffAt
            (isOpen_ball.mem_nhds hx)
          rw [hessianMatrix_add hh2 hv2, hZ_hess x hx,
            show euclidHessian u x + euclidHessian v x + euclidHessian h x =
              (euclidHessian h x + euclidHessian v x) + euclidHessian u x by abel]
          exact elemSymmMatrix_le_add_all (m := k - 1) (by omega) hkN
            ((hh_adm x hx).add hk1 hkN (hv_adm x hx)) (hu_adm x hx)) hiter2
      have hb1 := hdiff1.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      have hb2 := hdiff2.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      dsimp only [Ctot]
      linarith
    -- Send ε = 1 / (n + 1) → 0+
    have hlim : Tendsto (fun n : ℕ ↦
        Ctot * B * (∫ x in Metric.ball x₀ R, |u x - v x| ∂volume +
          (1 / ((n : ℝ) + 1)) * volume.real (Metric.ball x₀ R)) ^ ((1 / 3 : ℝ) ^ (k - 1)))
        atTop
        (𝓝 (Ctot * B * (∫ x in Metric.ball x₀ R, |u x - v x| ∂volume) ^
          ((1 / 3 : ℝ) ^ (k - 1)))) := by
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hsum : Tendsto (fun n : ℕ ↦
          ∫ x in Metric.ball x₀ R, |u x - v x| ∂volume +
            (1 / ((n : ℝ) + 1)) * volume.real (Metric.ball x₀ R))
          atTop (𝓝 (∫ x in Metric.ball x₀ R, |u x - v x| ∂volume)) := by
        simpa using tendsto_const_nhds.add (hinv.mul tendsto_const_nhds)
      exact tendsto_const_nhds.mul
        ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (k - 1))).tendsto _
          |>.comp hsum)
    exact ge_of_tendsto' hlim fun n ↦
      heps_bnd (1 / ((n : ℝ) + 1)) (by positivity)
        (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))

end KHessianStability

end TauCeti.PDE
