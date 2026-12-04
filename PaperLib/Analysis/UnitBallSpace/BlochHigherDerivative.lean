module

public import PaperLib.Analysis.UnitBallSpace.BlochZygmund

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Higher-Order Radial Derivative Characterization for $\alpha$-Bloch Functions

Establishes the Li--Ouyang higher-order radial derivative characterization for $\alpha$-Bloch
functions on the open Euclidean unit ball $\mathbb{B}_n \subset \mathbb{C}^n$: for $\alpha > 0$,
$m \ge 1$, and $f$ holomorphic on $\mathbb{B}_n$, $f \in \mathcal{B}_{\mu_\alpha}(\mathbb{B}_n)$
if and only if $(1 - \|z\|^2)^{\alpha + m - 1} \|R^m f(z)\|$ is bounded above on $\mathbb{B}_n$.

## Main declarations

* `Complex.norm_iterate_radialDeriv_le_of_memBlochType_alphaBlochWeight`: forward bound
  $(1 - \|z\|^2)^{\alpha + m - 1} \|R^m f(z)\| \le C \|f\|_{\mathcal{B}_{\mu_\alpha}}$.
* `Complex.memBlochType_alphaBlochWeight_of_bddAbove_iterate_radialDeriv`: converse implication
  from boundedness of $(1 - \|z\|^2)^{\alpha + m - 1} \|R^m f(z)\|$ to $\alpha$-Bloch membership.
* `Complex.memBlochType_alphaBlochWeight_iff_bddAbove_iterate_radialDeriv`: Li--Ouyang equivalence.
* `Complex.blochHigherDerivative_fin2_witness`: concrete non-vacuity witness on
  `EuclideanSpace ℂ (Fin 2)` for $m = 3$, $\alpha = 1$.
-/

public section

open Filter Metric Set Topology
open scoped Real

namespace Complex

open PaperLib.Complex

section HigherOrderBloch

variable {n : ℕ}

private lemma hasDerivAt_comp_real_smul {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hg : DifferentiableOn ℂ g (unitBall n)) {z : EuclideanSpace ℂ (Fin n)} {t : ℝ}
    (ht : (t : ℝ) • z ∈ unitBall n) :
    HasDerivAt (fun s : ℝ ↦ g ((s : ℝ) • z)) ((fderiv ℂ g ((t : ℝ) • z)) z) t := by
  have hg_at : HasFDerivAt g ((fderiv ℂ g ((t : ℝ) • z)).restrictScalars ℝ) ((t : ℝ) • z) :=
    (((hg _ ht).differentiableAt ((isOpen_unitBall n).mem_nhds ht)).hasFDerivAt).restrictScalars ℝ
  exact hg_at.comp_hasDerivAt t (by simpa using (hasDerivAt_id' t).smul_const z)

private lemma norm_sub_zero_le_of_norm_radialDeriv_le {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hg : DifferentiableOn ℂ g (unitBall n)) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n)
    {M : ℝ} (hM : ∀ y ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) ‖z‖, ‖radialDeriv g y‖ ≤ M) :
    ‖g z - g 0‖ ≤ M := by
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self (norm_nonneg z)))
  by_cases hz0 : z = 0
  · subst hz0; simp [hM_nn]
  have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hr_lt : ‖z‖ < 1 := mem_unitBall_iff.mp hz
  let ε : ℝ := (1 - ‖z‖) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have h_ball_mem : ∀ u : ℂ, ‖u‖ ≤ 1 + ε → u • z ∈ unitBall n := fun u hu ↦ by
    rw [mem_unitBall_iff, norm_smul]
    have hmul : ‖u‖ * ‖z‖ ≤ (1 + ε) * ‖z‖ := mul_le_mul_of_nonneg_right hu hr_pos.le
    dsimp [ε] at hmul; nlinarith [norm_nonneg u]
  let G : ℂ → ℂ := fun u ↦ g (u • z)
  have hG_diff : DifferentiableOn ℂ G (ball 0 (1 + ε)) := fun u hu ↦ by
    have hu_mem : u • z ∈ unitBall n := h_ball_mem u (mem_ball_zero_iff.mp hu).le
    have hg_at := (hg _ hu_mem).differentiableAt ((isOpen_unitBall n).mem_nhds hu_mem)
    exact (hg_at.comp u (differentiableAt_id.smul_const z)).differentiableWithinAt
  have hG_deriv : ∀ u ∈ ball (0 : ℂ) (1 + ε), deriv G u = (fderiv ℂ g (u • z)) z := fun u hu ↦ by
    have hu_mem : u • z ∈ unitBall n := h_ball_mem u (mem_ball_zero_iff.mp hu).le
    have hg_at := (hg _ hu_mem).differentiableAt ((isOpen_unitBall n).mem_nhds hu_mem)
    exact (hg_at.hasFDerivAt.comp_hasDerivAt u
      (by simpa using (hasDerivAt_id' u).smul_const z)).deriv
  have hD_sph : ∀ w ∈ frontier (ball (0 : ℂ) 1), ‖deriv G w‖ ≤ M := fun w hw ↦ by
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
    have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    have hw_ball : w ∈ ball (0 : ℂ) (1 + ε) := by rw [mem_ball_zero_iff]; linarith
    have hrad : radialDeriv g (w • z) = w * deriv G w := by
      rw [hG_deriv w hw_ball, radialDeriv_apply, ContinuousLinearMap.map_smul, smul_eq_mul]
    have hle := hM (w • z) (by rw [mem_closedBall_zero_iff, norm_smul, hw_norm, one_mul])
    rwa [hrad, norm_mul, hw_norm, one_mul] at hle
  have hD_ball : ∀ u ∈ closedBall (0 : ℂ) 1, ‖deriv G u‖ ≤ M := fun u hu ↦ by
    by_cases hu_int : u ∈ ball (0 : ℂ) 1
    · refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball ?_ hD_sph
        (subset_closure hu_int)
      exact ((((hG_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn).mono
        (closedBall_subset_ball (by linarith))).mono closure_ball_subset_closedBall).diffContOnCl
    · refine hD_sph u ?_; rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm]
      exact le_antisymm (mem_closedBall_zero_iff.mp hu)
        (not_lt.mp (by simpa [mem_ball_zero_iff] using hu_int))
  have hderiv_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ ↦ g ((s : ℝ) • z)) ((fderiv ℂ g ((t : ℝ) • z)) z)
        (Set.Icc 0 1) t := fun t ht ↦
    (hasDerivAt_comp_real_smul hg (by
      rw [mem_unitBall_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      nlinarith [ht.2])).hasDerivWithinAt
  have hnorm_seg : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖(fderiv ℂ g ((t : ℝ) • z)) z‖ ≤ M := fun t ht ↦ by
    have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) (1 + ε) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      linarith [ht.2, hε_pos]
    have ht_cb : (t : ℂ) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ht.2.le
    rw [show (t : ℝ) • z = (t : ℂ) • z by rw [← Complex.coe_algebraMap, algebraMap_smul],
      ← hG_deriv (t : ℂ) ht_ball]
    exact hD_ball (t : ℂ) ht_cb
  simpa only [one_smul, zero_smul] using
    norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv_seg hnorm_seg

/-- **Li--Ouyang higher-order radial derivative bound for $\alpha$-Bloch functions**: for
$\alpha > 0$, $m \ge 1$, and $f \in \mathcal{B}_\alpha(\mathbb{B}_n)$, there exists $C > 0$
(depending only on $m$ and $\alpha$) such that
$(1 - |z|^2)^{\alpha + m - 1} |R^m f(z)| \le C \|f\|_{\mathcal{B}_\alpha}$ for all
$z \in \mathbb{B}_n$. -/
theorem norm_iterate_radialDeriv_le_of_memBlochType_alphaBlochWeight {m : ℕ} {α : ℝ}
    (hα : 0 < α) (hm : 1 ≤ m) {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : MemBlochType (alphaBlochWeight α) f) :
    ∃ C > (0 : ℝ), ∀ z ∈ unitBall n,
      (1 - ‖z‖ ^ 2) ^ (α + (m : ℝ) - 1) * ‖(radialDeriv^[m] f) z‖ ≤
        C * blochTypeSeminorm (alphaBlochWeight α) f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let C : ℝ := (k.factorial : ℝ) * (4 : ℝ) ^ (α + (k : ℝ))
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun z hz ↦ ?_⟩
  rw [show α + ((k + 1 : ℕ) : ℝ) - 1 = α + (k : ℝ) by push_cast; ring]
  set r : ℝ := ‖z‖
  have hr_nonneg : 0 ≤ r := norm_nonneg z
  have hr_lt : r < 1 := mem_unitBall_iff.mp hz
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  set R : ℝ := (1 - r) / 2
  have hR_pos : 0 < R := by dsimp [R]; linarith
  let g : EuclideanSpace ℂ (Fin n) → ℂ := radialDeriv f
  have hg_diff : DifferentiableOn ℂ g (unitBall n) :=
    differentiableOn_radialDeriv (isOpen_unitBall n) (memBlochType_iff.mp hf).1
  let φ : ℂ → ℂ := fun u ↦ g (Complex.exp u • z)
  have hball_mem : ∀ u ∈ closedBall (0 : ℂ) R, Complex.exp u • z ∈ unitBall n ∧
      (1 - r ^ 2) / 4 ≤ 1 - ‖Complex.exp u • z‖ ^ 2 := fun u hu ↦ by
    have h1R_pos : 0 < 1 - R := by dsimp [R]; linarith
    have hexp_neg : 1 - R ≤ Real.exp (-R) := by linarith [Real.add_one_le_exp (-R)]
    have hexp_R : Real.exp R ≤ (1 - R)⁻¹ := by
      rw [Real.exp_neg] at hexp_neg; exact (le_inv_comm₀ h1R_pos (Real.exp_pos R)).mp hexp_neg
    have hexp_u : Real.exp u.re ≤ (1 - R)⁻¹ :=
      (Real.exp_le_exp.mpr ((Complex.re_le_norm u).trans (by simpa using hu))).trans hexp_R
    have hnorm_uz : ‖Complex.exp u • z‖ ≤ 2 * r / (1 + r) := by
      rw [norm_smul, Complex.norm_exp]
      calc Real.exp u.re * r ≤ (1 - R)⁻¹ * r := mul_le_mul_of_nonneg_right hexp_u hr_nonneg
        _ = 2 * r / (1 + r) := by
            dsimp [R]; rw [show 1 - (1 - r) / 2 = (1 + r) / 2 by ring, inv_div]; ring
    have h1_sub_uz : (1 - r) / (1 + r) ≤ 1 - ‖Complex.exp u • z‖ := by
      have : 1 - 2 * r / (1 + r) = (1 - r) / (1 + r) := by
        field_simp [show 1 + r ≠ 0 by linarith]; ring
      linarith
    have h1_sub_uz_pos : 0 < 1 - ‖Complex.exp u • z‖ :=
      lt_of_lt_of_le (div_pos (by linarith) (by linarith)) h1_sub_uz
    refine ⟨mem_unitBall_iff.mpr (by linarith), ?_⟩
    have hhalf : (1 - r) / 2 ≤ 1 - ‖Complex.exp u • z‖ :=
      (div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)).trans h1_sub_uz
    have hprod := mul_le_mul hhalf (show (1 : ℝ) ≤ 1 + ‖Complex.exp u • z‖ by
      linarith [norm_nonneg (Complex.exp u • z)]) zero_le_one (by linarith)
    nlinarith
  have hφ_diff : DiffContOnCl ℂ φ (ball (0 : ℂ) R) :=
    (DifferentiableOn.mono (fun u hu ↦ (hasDerivAt_comp_exp_smul (isOpen_unitBall n) hg_diff
      (hball_mem u hu).1).differentiableAt.differentiableWithinAt)
      closure_ball_subset_closedBall).diffContOnCl
  let B : ℝ := blochTypeSeminorm (alphaBlochWeight α) f
  have hB_nonneg : 0 ≤ B := blochTypeSeminorm_nonneg hf
  let M_sph : ℝ := (4 : ℝ) ^ α * B / (1 - r ^ 2) ^ α
  have hφ_sph : ∀ u ∈ sphere (0 : ℂ) R, ‖φ u‖ ≤ M_sph := fun u hu ↦ by
    obtain ⟨huz_mem, huz_lower⟩ := hball_mem u (sphere_subset_closedBall hu)
    have hpt := norm_radialDeriv_le_of_memBlochType hf huz_mem
    rw [alphaBlochWeight_apply] at hpt
    have hle1 : ((1 - r ^ 2) / 4) ^ α * ‖φ u‖ ≤ B :=
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) huz_lower hα.le)
        (norm_nonneg _)).trans hpt
    rw [Real.div_rpow h1r2_pos.le (by norm_num : (0 : ℝ) ≤ 4) α, div_mul_eq_mul_div,
      div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) α)] at hle1
    dsimp [M_sph]; rw [le_div_iff₀ (Real.rpow_pos_of_pos h1r2_pos α)]
    linarith [mul_comm ((1 - r ^ 2) ^ α) ‖φ u‖, mul_comm B ((4 : ℝ) ^ α)]
  have hcauchy : ‖(radialDeriv^[k + 1] f) z‖ ≤ (k.factorial : ℝ) * M_sph / R ^ k := by
    rw [Function.iterate_succ_apply,
      ← iteratedDeriv_comp_exp_smul_zero (isOpen_unitBall n) hg_diff hz k]
    exact norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR_pos hφ_diff hφ_sph
  have hRk_lower : (1 - r ^ 2) ^ k / (4 : ℝ) ^ k ≤ R ^ k := by
    rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) (by dsimp [R]; nlinarith) k
  have hstep : ‖(radialDeriv^[k + 1] f) z‖ ≤
      (k.factorial : ℝ) * M_sph / ((1 - r ^ 2) ^ k / (4 : ℝ) ^ k) :=
    hcauchy.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hRk_lower)
  rw [← le_div_iff₀' (Real.rpow_pos_of_pos h1r2_pos _)]
  refine hstep.trans_eq ?_; dsimp [C, M_sph, B]
  rw [Real.rpow_add h1r2_pos, Real.rpow_natCast, Real.rpow_add (by norm_num), Real.rpow_natCast]
  have h1ra_pos : 0 < (1 - r ^ 2) ^ α := Real.rpow_pos_of_pos h1r2_pos α
  have h1rk_ne : (1 - r ^ 2) ^ k ≠ 0 := by positivity
  have h4a_ne : (4 : ℝ) ^ α ≠ 0 := by positivity
  have h4k_ne : (4 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h1ra_pos.ne', h1rk_ne, h4a_ne, h4k_ne]

private lemma single_step_radialDeriv_alphaBloch_bound {β M : ℝ} (hβ : 0 < β) (hM_nonneg : 0 ≤ M)
    {g : EuclideanSpace ℂ (Fin n) → ℂ} (hg : DifferentiableOn ℂ g (unitBall n)) (hg0 : g 0 = 0)
    (hbound : ∀ z ∈ unitBall n, (1 - ‖z‖ ^ 2) ^ (β + 1) * ‖radialDeriv g z‖ ≤ M) :
    ∃ M' ≥ (0 : ℝ), ∀ z ∈ unitBall n, (1 - ‖z‖ ^ 2) ^ β * ‖g z‖ ≤ M' := by
  let M' : ℝ := (2 : ℝ) ^ (β + 1) * M + (2 : ℝ) ^ (β + 2) * M / β
  have h_half_est : ∀ y : EuclideanSpace ℂ (Fin n), ‖y‖ ≤ 1 / 2 →
      ‖radialDeriv g y‖ ≤ (2 : ℝ) ^ (β + 1) * M := fun y hy_norm ↦ by
    have hpow_le : (1 / 2 : ℝ) ^ (β + 1) ≤ (1 - ‖y‖ ^ 2) ^ (β + 1) :=
      Real.rpow_le_rpow (by norm_num) (by nlinarith [norm_nonneg y]) (by linarith)
    have hmul : (1 / 2 : ℝ) ^ (β + 1) * ‖radialDeriv g y‖ ≤ M :=
      (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)).trans
        (hbound y (mem_unitBall_iff.mpr (by linarith)))
    rw [← le_div_iff₀' (Real.rpow_pos_of_pos (by norm_num) _)] at hmul
    refine hmul.trans_eq ?_; rw [div_eq_mul_inv, one_div, Real.inv_rpow (by norm_num), inv_inv]
    ring
  refine ⟨M', by positivity, fun z hz ↦ ?_⟩
  by_cases hz_half : ‖z‖ ≤ 1 / 2
  · have hgz : ‖g z‖ ≤ (2 : ℝ) ^ (β + 1) * M := by
      have hsub := norm_sub_zero_le_of_norm_radialDeriv_le hg hz
        (fun y hy ↦ h_half_est y ((mem_closedBall_zero_iff.mp hy).trans hz_half))
      rwa [hg0, sub_zero] at hsub
    have h1z_le : (1 - ‖z‖ ^ 2) ^ β ≤ 1 :=
      Real.rpow_le_one (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg z]) hβ.le
    calc (1 - ‖z‖ ^ 2) ^ β * ‖g z‖ ≤ 1 * ((2 : ℝ) ^ (β + 1) * M) :=
          mul_le_mul h1z_le hgz (norm_nonneg _) zero_le_one
      _ ≤ M' := by dsimp [M']; linarith [show 0 ≤ (2 : ℝ) ^ (β + 2) * M / β by positivity]
  · push Not at hz_half
    have hr_pos : 0 < ‖z‖ := by linarith
    have hr_lt : ‖z‖ < 1 := mem_unitBall_iff.mp hz
    let dg : ℝ → ℂ := fun t ↦ (fderiv ℂ g ((t : ℝ) • z)) z
    have hseg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℝ) • z ∈ unitBall n := fun t ht ↦ by
      rw [mem_unitBall_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]; nlinarith [ht.2]
    have hdg_cont : ContinuousOn dg (Set.Icc 0 1) :=
      (((hg.analyticOnNhd_of_finiteDimensional
        (isOpen_unitBall n)).fderiv.differentiableOn.continuousOn.comp
          ((continuous_id.smul continuous_const).continuousOn) hseg_mem).clm_apply
            continuousOn_const)
    have h_half_mem : ((1 / 2 : ℝ) • z) ∈ unitBall n := hseg_mem (1 / 2) ⟨by norm_num, by norm_num⟩
    have hg_half : ‖g ((1 / 2 : ℝ) • z)‖ ≤ (2 : ℝ) ^ (β + 1) * M := by
      have hsub := norm_sub_zero_le_of_norm_radialDeriv_le hg h_half_mem (fun y hy ↦ by
        have h1 : ‖(1 / 2 : ℝ) • z‖ ≤ 1 / 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]; nlinarith
        exact h_half_est y ((mem_closedBall_zero_iff.mp hy).trans h1))
      rwa [hg0, sub_zero] at hsub
    have hftc_tail : ∫ t in (1 / 2 : ℝ)..1, dg t = g z - g ((1 / 2 : ℝ) • z) := by
      simpa only [one_smul] using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hasDerivAt_comp_real_smul hg (hseg_mem t (by
          rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
          exact ⟨by linarith [ht.1], ht.2⟩)))
        ((hdg_cont.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable_of_Icc
          (by norm_num))
    let ψ : ℝ → ℝ := fun t ↦ (2 * M / (β * ‖z‖)) * (1 - t * ‖z‖) ^ (-β)
    let ψ' : ℝ → ℝ := fun t ↦ 2 * M * (1 - t * ‖z‖) ^ (-(β + 1))
    have hψ_deriv : ∀ t ∈ Set.uIcc (1 / 2 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
      have h1t_pos : 0 < 1 - t * ‖z‖ := by nlinarith [ht.1, ht.2]
      have hmul := ((Real.hasDerivAt_rpow_const (p := -β) (Or.inl h1t_pos.ne')).comp t
        (by simpa using ((hasDerivAt_id' t).mul_const ‖z‖).const_sub 1)).const_mul
        (2 * M / (β * ‖z‖))
      have heq_val : (2 * M / (β * ‖z‖)) * (-β * (1 - t * ‖z‖) ^ (-β - 1) * -‖z‖) = ψ' t := by
        dsimp [ψ']; rw [show -β - 1 = -(β + 1) by ring]; field_simp [hβ.ne', hr_pos.ne']
      exact heq_val ▸ hmul
    have hψ'_cont : ContinuousOn ψ' (Set.Icc (1 / 2) 1) :=
      continuousOn_const.mul (fun t ht ↦
        ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).rpow_const
          (Or.inl (by nlinarith [ht.1, ht.2] : (1 - t * ‖z‖) ≠ 0))).continuousWithinAt)
    have hdom : ∀ t ∈ Set.Ioc (1 / 2 : ℝ) 1, ‖dg t‖ ≤ ψ' t := fun t ht ↦ by
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
      have h1t_pos : 0 < 1 - t * ‖z‖ := by nlinarith [ht_icc.1, ht_icc.2]
      have hsq_ge : 1 - t * ‖z‖ ≤ 1 - ‖(t : ℝ) • z‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_icc.1]
        have hprod_le : t * ‖z‖ ≤ 1 := by nlinarith [ht_icc.1, ht_icc.2]
        have hprod_nn : 0 ≤ t * ‖z‖ := mul_nonneg ht_icc.1 hr_pos.le
        nlinarith
      have hrad_eq : radialDeriv g ((t : ℝ) • z) = (t : ℂ) * dg t := by
        dsimp [dg]; rw [radialDeriv_apply, ContinuousLinearMap.map_smul_of_tower, Complex.real_smul]
      have hmul : (1 - t * ‖z‖) ^ (β + 1) * ‖radialDeriv g ((t : ℝ) • z)‖ ≤ M :=
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h1t_pos.le hsq_ge (by linarith))
          (norm_nonneg _)).trans (hbound ((t : ℝ) • z) (hseg_mem t ht_icc))
      rw [← le_div_iff₀' (Real.rpow_pos_of_pos h1t_pos _), hrad_eq, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [ht.1])] at hmul
      have ht_inv : t⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith [ht.1]) zero_lt_two]; linarith [ht.1]
      have hdg_le : ‖dg t‖ ≤ t⁻¹ * (M * (1 - t * ‖z‖) ^ (-(β + 1))) := by
        rw [← le_div_iff₀' (by linarith [ht.1] : 0 < t)] at hmul
        refine hmul.trans_eq ?_; rw [Real.rpow_neg h1t_pos.le, div_eq_mul_inv, div_eq_mul_inv]; ring
      calc ‖dg t‖ ≤ t⁻¹ * (M * (1 - t * ‖z‖) ^ (-(β + 1))) := hdg_le
        _ ≤ 2 * (M * (1 - t * ‖z‖) ^ (-(β + 1))) :=
            mul_le_mul_of_nonneg_right ht_inv (by positivity)
        _ = ψ' t := by dsimp [ψ']; ring
    have htail_le : ‖g z - g ((1 / 2 : ℝ) • z)‖ ≤ (2 * M / (β * ‖z‖)) * (1 - ‖z‖) ^ (-β) := by
      rw [← hftc_tail]
      refine (intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
        (Filter.Eventually.of_forall hdom)
        (hψ'_cont.intervalIntegrable_of_Icc (by norm_num))).trans ?_
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv
        (hψ'_cont.intervalIntegrable_of_Icc (by norm_num))]
      dsimp [ψ]; simp only [one_mul]
      have h_half_pos : 0 ≤ 1 - (1 / 2 : ℝ) * ‖z‖ := by nlinarith
      linarith [show 0 ≤ (2 * M / (β * ‖z‖)) * (1 - (1 / 2 : ℝ) * ‖z‖) ^ (-β) by positivity]
    have hgz_le : ‖g z‖ ≤ (2 : ℝ) ^ (β + 1) * M + (2 * M / (β * ‖z‖)) * (1 - ‖z‖) ^ (-β) :=
      (norm_le_insert' (g z) (g ((1 / 2 : ℝ) • z))).trans (add_le_add hg_half htail_le)
    have h1z_pos : 0 < 1 - ‖z‖ := by linarith
    have h1z2_nn : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith
    have hrpow_z2 : (1 - ‖z‖ ^ 2) ^ β ≤ (2 : ℝ) ^ β * (1 - ‖z‖) ^ β :=
      (Real.rpow_le_rpow h1z2_nn (by nlinarith) hβ.le).trans_eq
        (Real.mul_rpow zero_le_two h1z_pos.le)
    have hcancel : (1 - ‖z‖) ^ β * (1 - ‖z‖) ^ (-β) = 1 := by
      rw [← Real.rpow_add h1z_pos, add_neg_cancel, Real.rpow_zero]
    have hinv_r : (‖z‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hr_pos zero_lt_two]; linarith
    have h1z_le1 : (1 - ‖z‖ ^ 2) ^ β ≤ 1 := Real.rpow_le_one h1z2_nn (by nlinarith) hβ.le
    calc (1 - ‖z‖ ^ 2) ^ β * ‖g z‖
        ≤ (1 - ‖z‖ ^ 2) ^ β * ((2 : ℝ) ^ (β + 1) * M) +
            ((2 : ℝ) ^ β * (1 - ‖z‖) ^ β) * ((2 * M / (β * ‖z‖)) * (1 - ‖z‖) ^ (-β)) := by
          have hmul := mul_le_mul_of_nonneg_left hgz_le (Real.rpow_nonneg h1z2_nn β)
          have h2nd := mul_le_mul_of_nonneg_right hrpow_z2
            (by positivity : 0 ≤ (2 * M / (β * ‖z‖)) * (1 - ‖z‖) ^ (-β))
          linarith [mul_add ((1 - ‖z‖ ^ 2) ^ β) ((2 : ℝ) ^ (β + 1) * M)
            ((2 * M / (β * ‖z‖)) * (1 - ‖z‖) ^ (-β))]
      _ ≤ 1 * ((2 : ℝ) ^ (β + 1) * M) +
            (2 : ℝ) ^ β * (2 * M / β) * (‖z‖)⁻¹ * ((1 - ‖z‖) ^ β * (1 - ‖z‖) ^ (-β)) := by
          have h1 := mul_le_mul_of_nonneg_right h1z_le1 (by positivity : 0 ≤ (2 : ℝ) ^ (β + 1) * M)
          have hring : ((2 : ℝ) ^ β * (1 - ‖z‖) ^ β) * ((2 * M / (β * ‖z‖)) * (1 - ‖z‖) ^ (-β)) =
              (2 : ℝ) ^ β * (2 * M / β) * (‖z‖)⁻¹ * ((1 - ‖z‖) ^ β * (1 - ‖z‖) ^ (-β)) := by
            rw [div_mul_eq_div_div, div_eq_mul_inv (2 * M / β) ‖z‖]; ring
          linarith
      _ ≤ M' := by
          rw [hcancel, mul_one, one_mul]
          have hpow2 := mul_le_mul_of_nonneg_left hinv_r
            (by positivity : 0 ≤ (2 : ℝ) ^ β * (2 * M / β))
          have hpow_eq : (2 : ℝ) ^ β * (2 * M / β) * 2 = (2 : ℝ) ^ (β + 2) * M / β := by
            rw [show β + 2 = β + 1 + 1 by ring, Real.rpow_add zero_lt_two,
              Real.rpow_add zero_lt_two, Real.rpow_one]; ring
          dsimp [M']; linarith

/-- **Converse of the Li--Ouyang higher-order radial derivative characterization**: if $f$ is
holomorphic on $\mathbb{B}_n$ and $(1 - |z|^2)^{\alpha + m - 1} |R^m f(z)|$ is bounded on
$\mathbb{B}_n$ for some $m \ge 1$ and $\alpha > 0$, then $f \in \mathcal{B}_\alpha(\mathbb{B}_n)$.
-/
theorem memBlochType_alphaBlochWeight_of_bddAbove_iterate_radialDeriv {m : ℕ} {α : ℝ}
    (hα : 0 < α) (hm : 1 ≤ m) {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n))
    (hbdd : BddAbove ((fun z ↦
      (1 - ‖z‖ ^ 2) ^ (α + (m : ℝ) - 1) * ‖(radialDeriv^[m] f) z‖) '' unitBall n)) :
    MemBlochType (alphaBlochWeight α) f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨M₀, hM₀⟩ := hbdd
  have hM_nonneg : 0 ≤ max M₀ 0 := le_max_right M₀ 0
  have hbound : ∀ z ∈ unitBall n,
      (1 - ‖z‖ ^ 2) ^ (α + (k : ℝ)) * ‖(radialDeriv^[k + 1] f) z‖ ≤ max M₀ 0 := fun z hz ↦ by
    rw [← show α + ((k + 1 : ℕ) : ℝ) - 1 = α + (k : ℝ) by push_cast; ring]
    exact (hM₀ ⟨z, hz, rfl⟩).trans (le_max_left M₀ 0)
  suffices h : ∀ d : ℕ, d ≤ k → ∃ M ≥ (0 : ℝ), ∀ z ∈ unitBall n,
      (1 - ‖z‖ ^ 2) ^ (α + ((k - d : ℕ) : ℝ)) * ‖(radialDeriv^[(k - d) + 1] f) z‖ ≤ M by
    obtain ⟨M, _, hM⟩ := h k le_rfl
    refine memBlochType_iff.mpr ⟨hf, ⟨M, ?_⟩⟩
    rintro _ ⟨z, hz, rfl⟩; dsimp only
    have h0 := hM z hz
    rw [Nat.sub_self, Nat.cast_zero, add_zero, zero_add, Function.iterate_one] at h0
    rwa [alphaBlochWeight_apply]
  intro d
  induction d with
  | zero =>
    intro _; refine ⟨max M₀ 0, hM_nonneg, fun z hz ↦ by rw [Nat.sub_zero]; exact hbound z hz⟩
  | succ d ih =>
    intro hd
    obtain ⟨M, hM_nn, hM⟩ := ih (Nat.le_of_succ_le hd)
    have hkd : k - d = (k - (d + 1)) + 1 := by omega
    have hM' : ∀ z ∈ unitBall n,
        (1 - ‖z‖ ^ 2) ^ ((α + ((k - (d + 1) : ℕ) : ℝ)) + 1) *
          ‖radialDeriv (radialDeriv^[(k - (d + 1)) + 1] f) z‖ ≤ M := fun z hz ↦ by
      rw [show (α + ((k - (d + 1) : ℕ) : ℝ)) + 1 = α + ((k - d : ℕ) : ℝ) by
            rw [hkd]; push_cast; ring,
        show radialDeriv (radialDeriv^[(k - (d + 1)) + 1] f) z =
            (radialDeriv^[(k - d) + 1] f) z by
          rw [hkd, ← Function.iterate_succ_apply' radialDeriv ((k - (d + 1)) + 1) f]]
      exact hM z hz
    exact single_step_radialDeriv_alphaBloch_bound (by positivity) hM_nn
      (differentiableOn_iterate_radialDeriv (isOpen_unitBall n) hf ((k - (d + 1)) + 1))
      (iterate_radialDeriv_at_zero f (by omega)) hM'

/-- **Li--Ouyang equivalence**: for $\alpha > 0$, $m \ge 1$, and $f$ holomorphic on
$\mathbb{B}_n$, $f \in \mathcal{B}_\alpha(\mathbb{B}_n)$ if and only if
$(1 - |z|^2)^{\alpha + m - 1} |R^m f(z)|$ is bounded on $\mathbb{B}_n$. -/
theorem memBlochType_alphaBlochWeight_iff_bddAbove_iterate_radialDeriv {m : ℕ} {α : ℝ}
    (hα : 0 < α) (hm : 1 ≤ m) {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) :
    MemBlochType (alphaBlochWeight α) f ↔
      BddAbove ((fun z ↦
        (1 - ‖z‖ ^ 2) ^ (α + (m : ℝ) - 1) * ‖(radialDeriv^[m] f) z‖) '' unitBall n) := by
  refine ⟨fun hmem ↦ ?_, memBlochType_alphaBlochWeight_of_bddAbove_iterate_radialDeriv hα hm hf⟩
  obtain ⟨C, _, hC⟩ := norm_iterate_radialDeriv_le_of_memBlochType_alphaBlochWeight hα hm hmem
  exact ⟨C * blochTypeSeminorm (alphaBlochWeight α) f, by rintro _ ⟨z, hz, rfl⟩; exact hC z hz⟩

end HigherOrderBloch

section Witness

/-- Concrete non-vacuity witness on `EuclideanSpace ℂ (Fin 2)` for the Li--Ouyang equivalence at
order $m = 3$ and exponent $\alpha = 1$. -/
theorem blochHigherDerivative_fin2_witness :
    let f₀ : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ 1 + z 0
    MemBlochType (alphaBlochWeight 1) f₀ ∧
      BddAbove ((fun z ↦
        (1 - ‖z‖ ^ 2) ^ ((1 : ℝ) + (3 : ℝ) - 1) * ‖(radialDeriv^[3] f₀) z‖) '' unitBall 2) := by
  let f₀ : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ 1 + z 0
  have hproj_diff : Differentiable ℂ (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) :=
    (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).differentiable
  have hf₀_diff : DifferentiableOn ℂ f₀ (unitBall 2) :=
    ((differentiable_const (1 : ℂ)).fun_add hproj_diff).differentiableOn
  have hcoord : ∀ z : EuclideanSpace ℂ (Fin 2),
      radialDeriv (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) z = z 0 := fun z ↦ by
    have hmon := radialDeriv_monomial ![1, 0] z
    rw [show (fun w : EuclideanSpace ℂ (Fin 2) ↦ ∏ j : Fin 2, w j ^ (![1, 0] j)) =
        fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0 from funext fun w ↦ by simp [Fin.prod_univ_two]]
      at hmon
    simpa [Fin.sum_univ_two, Fin.prod_univ_two] using hmon
  have hrad1 : ∀ z : EuclideanSpace ℂ (Fin 2), radialDeriv f₀ z = z 0 := fun z ↦ by
    rw [show f₀ = fun w : EuclideanSpace ℂ (Fin 2) ↦ (1 : ℂ) + w 0 from rfl,
      radialDeriv_add (differentiableAt_const 1) hproj_diff.differentiableAt,
      radialDeriv_const 1 z, zero_add, hcoord z]
  have hmem : MemBlochType (alphaBlochWeight 1) f₀ := by
    refine memBlochType_iff.mpr ⟨hf₀_diff, ⟨1, ?_⟩⟩
    rintro _ ⟨z, hz, rfl⟩; dsimp only
    rw [hrad1 z, alphaBlochWeight_apply, Real.rpow_one]
    have hz0 : ‖z 0‖ ≤ 1 :=
      ((PiLp.norm_apply_le z (0 : Fin 2)).trans_lt (mem_unitBall_iff.mp hz)).le
    have hw_le : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    have hw_nn : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_unitBall_iff.mp hz]
    nlinarith [norm_nonneg (z 0)]
  exact ⟨hmem, (memBlochType_alphaBlochWeight_iff_bddAbove_iterate_radialDeriv
    zero_lt_one (by decide : 1 ≤ 3) hf₀_diff).mp hmem⟩

end Witness

end Complex
