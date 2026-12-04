module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpMollifier
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Compactly Supported Lipschitz Core Density for Nonlocal Jump Dirichlet Forms

This module establishes density of compactly supported Lipschitz functions in the nonlocal
Euclidean jump Dirichlet energy norm
$$\|u\|_{L^2(\mathbb{R}^d)}^2 + \mathcal{E}_{\mathbb{R}^d}(u, u),$$
both globally on $\mathbb{R}^d$ (via radial cutoff and tent mollification) and locally inside any
open Euclidean ball $B(y_0, r)$ (via inward dilation and tent mollification).

## Main Results

- `ProbabilityTheory.integrable_min_sq_one_mul_norm_rpow`: integrability of
  $z \mapsto \min(\|z\|^2, 1)\|z\|^{-d-\alpha}$ on $\mathbb{R}^d$.
- `ProbabilityTheory.exists_lipschitz_hasCompactSupport_l2_and_dirichlet_sub_le`: global core
  density on $\mathbb{R}^d$.
- `exists_lipschitz_hasCompactSupport_tsupport_subset_ball_l2_and_dirichlet_sub_le`:
  localized core density inside any open ball $B(y_0, r)$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Global Radial Cutoff and Whole-Space Core Density -/

section GlobalCoreDensity

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Smoothly clamped radial cutoff equal to $1$ on $\overline{B}(0, R)$ and $0$ outside
$B(0, 2R)$. -/
noncomputable def radialCutoff (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max 0 (min 1 (2 - R⁻¹ * ‖x‖))

/-- Integrability of $z \mapsto \min(\|z\|^2, 1)\|z\|^{-d-\alpha}$ on $\mathbb{R}^d$. -/
theorem integrable_min_sq_one_mul_norm_rpow (hd : 1 ≤ d) (hα₀ : 0 < α) (hα₂ : α < 2) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      if z = 0 then (0 : ℝ) else min (‖z‖ ^ 2) 1 * ‖z‖ ^ (-(d : ℝ) - α)) volume := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    if z = 0 then (0 : ℝ) else min (‖z‖ ^ 2) 1 * ‖z‖ ^ (-(d : ℝ) - α)
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))) measurable_const
      (((continuous_norm.pow 2).min continuous_const).measurable.mul
        (continuous_norm.measurable.pow_const _))
  have hg_nn : ∀ z, 0 ≤ g z := fun z ↦ by
    dsimp only [g]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (le_min (sq_nonneg _) zero_le_one) (Real.rpow_nonneg (norm_nonneg _) _)
  have hfinrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) := by simp
  have hball_int : IntegrableOn g (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2) volume := by
    have hpow : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (2 - (d : ℝ) - α))
        (Metric.ball 0 2) volume :=
      TauCeti.integrableOn_norm_rpow_ball (by rw [hfinrank]; linarith)
    refine hpow.mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nn z)]; dsimp only [g]; split_ifs with hz
    · exact Real.rpow_nonneg (norm_nonneg z) _
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      calc min (‖z‖ ^ 2) 1 * ‖z‖ ^ (-(d : ℝ) - α)
          ≤ ‖z‖ ^ 2 * ‖z‖ ^ (-(d : ℝ) - α) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hz_pos.le _)
        _ = ‖z‖ ^ (2 : ℝ) * ‖z‖ ^ (-(d : ℝ) - α) := by rw [Real.rpow_two]
        _ = ‖z‖ ^ (2 - (d : ℝ) - α) := by rw [← Real.rpow_add hz_pos]; congr 1; ring
  have hcompl_int :
      IntegrableOn g (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ volume := by
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
    have hpow : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (-(d : ℝ) - α))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ volume :=
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (R := 1) zero_lt_one).mpr
        (by rw [hfinrank]; linarith)
    refine hpow.mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nn z)]; dsimp only [g]; split_ifs
    · exact Real.rpow_nonneg (norm_nonneg z) _
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Real.rpow_nonneg (norm_nonneg z) _)).trans_eq (one_mul _)
  have hunion : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 ∪
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = Set.univ := by
    ext z; simp only [mem_union, Metric.mem_ball, mem_compl_iff, Metric.mem_closedBall,
      dist_zero_right, mem_univ, iff_true, not_le]
    rcases le_or_gt ‖z‖ 1 with h | h; exacts [Or.inl (by linarith), Or.inr h]
  rw [← integrableOn_univ, ← hunion]; exact hball_int.union hcompl_int

private lemma abs_radialCutoff_sub_le {R : ℝ} (hR : 0 < R) (x y : EuclideanSpace ℝ (Fin d)) :
    |radialCutoff R x - radialCutoff R y| ≤ min (R⁻¹ * ‖x - y‖) 1 := by
  have h01 : ∀ z : EuclideanSpace ℝ (Fin d), 0 ≤ radialCutoff R z ∧ radialCutoff R z ≤ 1 :=
    fun z ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine le_min ?_ ?_
  · have h1 :=
      abs_max_sub_max_le_max 0 (min 1 (2 - R⁻¹ * ‖x‖)) 0 (min 1 (2 - R⁻¹ * ‖y‖))
    rw [sub_self, abs_zero] at h1
    have h2 := abs_min_sub_min_le_max 1 (2 - R⁻¹ * ‖x‖) 1 (2 - R⁻¹ * ‖y‖)
    rw [sub_self, abs_zero] at h2
    have h3 : |2 - R⁻¹ * ‖x‖ - (2 - R⁻¹ * ‖y‖)| ≤ R⁻¹ * ‖x - y‖ := by
      have heq : (2 - R⁻¹ * ‖x‖) - (2 - R⁻¹ * ‖y‖) = -(R⁻¹ * (‖x‖ - ‖y‖)) := by ring
      rw [heq, abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.mpr hR.le)]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (inv_nonneg.mpr hR.le)
    exact (h1.trans (max_le (abs_nonneg _) (h2.trans (max_le (abs_nonneg _) le_rfl)))).trans h3
  · rw [abs_le]; constructor <;> linarith [(h01 x).1, (h01 x).2, (h01 y).1, (h01 y).2]

private lemma radialCutoff_tail_pointwise {L₃ L₄ ρ_h : ℝ} (hψ : HasTemperingProfile β ψ)
    (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρ_h κ) {R : ℝ} (hR : 0 < R)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ((1 - radialCutoff R q.1) * u q.1 - (1 - radialCutoff R q.2) * u q.2) ^ 2 *
        stableLikeJumpKernel β α ψ κ q.1 q.2 ≤
      2 * ((1 - radialCutoff R q.1) ^ 2 *
        ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)) +
      (2 * L₃) * ((if q.1 - q.2 = 0 then (0 : ℝ) else
        min (R⁻¹ ^ 2 * ‖q.1 - q.2‖ ^ 2) 1 *
          ‖q.1 - q.2‖ ^ (-(d : ℝ) - α)) * u q.2 ^ 2) := by
  have hJ_nn := stableLikeJumpKernel_nonneg hψ hκ.hasEllipticHolderJumpCoeff q.1 q.2
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  by_cases hxy : q.1 = q.2
  · rw [hxy, sub_self, sq, zero_mul, zero_mul]
    simp only [sub_self, ↓reduceIte, zero_mul, mul_zero, add_zero, sq]
    exact le_rfl
  · have hsub_ne : q.1 - q.2 ≠ 0 := sub_ne_zero.mpr hxy
    have hnorm_pos : 0 < ‖q.1 - q.2‖ := norm_pos_iff.mpr hsub_ne
    have hdiff_sq : ((1 - radialCutoff R q.1) * u q.1 - (1 - radialCutoff R q.2) * u q.2) ^ 2 ≤
        2 * (1 - radialCutoff R q.1) ^ 2 * (u q.1 - u q.2) ^ 2 +
          2 * (radialCutoff R q.1 - radialCutoff R q.2) ^ 2 * u q.2 ^ 2 := by
      have hdec : (1 - radialCutoff R q.1) * u q.1 - (1 - radialCutoff R q.2) * u q.2 =
          (1 - radialCutoff R q.1) * (u q.1 - u q.2) -
            (radialCutoff R q.1 - radialCutoff R q.2) * u q.2 := by ring
      rw [hdec]
      nlinarith [sq_nonneg ((1 - radialCutoff R q.1) * (u q.1 - u q.2) +
        (radialCutoff R q.1 - radialCutoff R q.2) * u q.2)]
    have hlip : (radialCutoff R q.1 - radialCutoff R q.2) ^ 2 ≤
        min (R⁻¹ ^ 2 * ‖q.1 - q.2‖ ^ 2) 1 := by
      have habs := abs_radialCutoff_sub_le hR q.1 q.2
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hsq
      refine hsq.trans (le_min ?_ ?_)
      · rw [← mul_pow]; exact pow_le_pow_left₀ (le_min (by positivity) zero_le_one)
          (min_le_left _ _) 2
      · have hle1 := min_le_right (R⁻¹ * ‖q.1 - q.2‖) 1
        nlinarith [le_min (mul_nonneg (inv_nonneg.mpr hR.le) (norm_nonneg (q.1 - q.2)))
          zero_le_one]
    have hJ_ub : stableLikeJumpKernel β α ψ κ q.1 q.2 ≤
        L₃ * ‖q.1 - q.2‖ ^ (-(d : ℝ) - α) :=
      (stableLikeJumpKernel_bounds hψ hκ q.1 q.2).2.trans
        (mul_le_mul_of_nonneg_left (stableLikeRadialProfile_le_rpow d α hψ hnorm_pos) hL₃.le)
    have h1 : (radialCutoff R q.1 - radialCutoff R q.2) ^ 2 *
          stableLikeJumpKernel β α ψ κ q.1 q.2 ≤
        min (R⁻¹ ^ 2 * ‖q.1 - q.2‖ ^ 2) 1 * (L₃ * ‖q.1 - q.2‖ ^ (-(d : ℝ) - α)) :=
      mul_le_mul hlip hJ_ub hJ_nn (le_min (by positivity) zero_le_one)
    simp only [hsub_ne, ↓reduceIte]
    nlinarith [mul_le_mul_of_nonneg_right hdiff_sq hJ_nn,
      mul_le_mul_of_nonneg_right h1 (sq_nonneg (u q.2))]

/-- Step 1 of whole-space density: radial cutoff approximation in $L^2(\mathbb{R}^d)$ and
$\mathcal{E}_{\mathbb{R}^d}$. -/
private lemma exists_radialCutoff_approx (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_l2 : MemLp u 2 volume)
    (hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ univ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧
      let uR : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ radialCutoff R x * u x
      Integrable uR volume ∧ MemLp uR 2 volume ∧
        uR ∈ nonlocalEuclideanDirichletDomain β α ψ κ univ ∧
        (∀ x, 2 * R ≤ ‖x‖ → uR x = 0) ∧
        ∫ x, (u x - uR x) ^ 2 ≤ ε / 4 ∧
        nonlocalEuclideanDirichletForm β α ψ κ univ
          (fun x ↦ u x - uR x) (fun x ↦ u x - uR x) ≤ ε / 4 := by
  obtain ⟨L₃, L₄, ρ_h, hκ⟩ :=
    (hasEllipticHolderJumpCoeff_iff α κ).mp hadm.hasEllipticHolderJumpCoeff
  have hψ := hadm.hasTemperingProfile
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have hu2_int : Integrable (fun x ↦ u x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hu_l2.aestronglyMeasurable).mp hu_l2
  have huJ_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
    simpa only [univ_prod_univ, integrableOn_univ] using hu_dom.2
  let g₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    if z = 0 then (0 : ℝ) else min (‖z‖ ^ 2) 1 * ‖z‖ ^ (-(d : ℝ) - α)
  have hg₁_int : Integrable g₁ volume :=
    integrable_min_sq_one_mul_norm_rpow hadm.one_le_dim hadm.alpha_pos hadm.alpha_lt_two
  let φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n x ↦ 1 - radialCutoff ((n : ℝ) + 1) x
  have hφ_cont : ∀ n, Continuous (φ n) := fun n ↦
    continuous_const.sub (continuous_const.max (continuous_const.min
      (continuous_const.sub (continuous_const.mul continuous_norm))))
  have hφ_01 : ∀ n x, 0 ≤ φ n x ∧ φ n x ≤ 1 := fun n x ↦ by
    have h0 : 0 ≤ radialCutoff ((n : ℝ) + 1) x := le_max_left _ _
    have h1 : radialCutoff ((n : ℝ) + 1) x ≤ 1 := max_le zero_le_one (min_le_left _ _)
    dsimp only [φ]; constructor <;> linarith
  have hφ_zero : ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)), ‖x‖ ≤ (n : ℝ) + 1 → φ n x = 0 :=
    fun n x hx ↦ by
    have hRn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle : ((n : ℝ) + 1)⁻¹ * ‖x‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hRn.le)).trans_eq (inv_mul_cancel₀ hRn.ne')
    dsimp only [φ, radialCutoff]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, sub_self]
  have hlim_l2 : Tendsto (fun n : ℕ ↦ ∫ x, φ n x ^ 2 * u x ^ 2) atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ u x ^ 2)
      (fun n ↦ (((hφ_cont n).pow 2).aestronglyMeasurable.mul hu2_int.aestronglyMeasurable))
      hu2_int (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact (mul_le_mul_of_nonneg_right (by nlinarith [(hφ_01 n x).1, (hφ_01 n x).2])
        (sq_nonneg _)).trans_eq (one_mul _)
    · obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      rw [hφ_zero n x (hN.trans (by exact_mod_cast Nat.le_succ_of_le hn)), sq, zero_mul, zero_mul]
  have hlim_E1 : Tendsto (fun n : ℕ ↦
      ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        φ n q.1 ^ 2 * ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
        ∂(volume.prod volume)) atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), (0 : ℝ)
        ∂(volume.prod volume) by simp]
    refine tendsto_integral_of_dominated_convergence
      (fun q ↦ (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (fun n ↦ (((hφ_cont n).comp continuous_fst).pow 2).aestronglyMeasurable.mul
        huJ_int.aestronglyMeasurable)
      huJ_int (fun n ↦ ae_of_all _ fun q ↦ ?_) (ae_of_all _ fun q ↦ ?_)
    · have hJ_nn := stableLikeJumpKernel_nonneg hψ hκ_has q.1 q.2
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hJ_nn))]
      exact (mul_le_mul_of_nonneg_right (by nlinarith [(hφ_01 n q.1).1, (hφ_01 n q.1).2])
        (mul_nonneg (sq_nonneg _) hJ_nn)).trans_eq (one_mul _)
    · obtain ⟨N, hN⟩ := exists_nat_ge ‖q.1‖
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hxle : ‖q.1‖ ≤ (n : ℝ) + 1 := hN.trans (by exact_mod_cast Nat.le_succ_of_le hn)
      rw [hφ_zero n q.1 hxle, sq, zero_mul, zero_mul]
  let C_g : ℝ := 2 * L₃ * (∫ z, g₁ z) * (∫ y, u y ^ 2)
  have hlim_E2 : Tendsto (fun n : ℕ ↦ C_g * ((n : ℝ) + 1) ^ (-α)) atTop (nhds 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-α)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hadm.alpha_pos).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa only [mul_zero] using hpow.const_mul C_g
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp ((tendsto_order.mp hlim_l2).2 (ε / 4) (by positivity))
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.mp ((tendsto_order.mp hlim_E1).2 (ε / 16) (by positivity))
  obtain ⟨N₃, hN₃⟩ :=
    eventually_atTop.mp ((tendsto_order.mp hlim_E2).2 (ε / 8) (by positivity))
  let N : ℕ := max N₁ (max N₂ N₃)
  let R : ℝ := (N : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  let gR : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    if z = 0 then (0 : ℝ) else min (R⁻¹ ^ 2 * ‖z‖ ^ 2) 1 * ‖z‖ ^ (-(d : ℝ) - α)
  have hgR_scale : ∀ z, gR (R • z) = R ^ (-(d : ℝ) - α) * g₁ z := fun z ↦ by
    dsimp only [gR, g₁]
    by_cases hz : z = 0
    · simp [hz]
    · have hRz : R • z ≠ 0 := smul_ne_zero hR_pos.ne' hz
      simp only [hRz, hz, ↓reduceIte, norm_smul, Real.norm_of_nonneg hR_pos.le]
      rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hR_pos.ne', one_pow, one_mul,
        Real.mul_rpow hR_pos.le (norm_nonneg z)]
      ring
  have hgR_int : Integrable gR volume :=
    (integrable_comp_smul_iff volume gR hR_pos.ne').mp (by
      simp_rw [hgR_scale]; exact hg₁_int.const_mul _)
  have hgR_integral : ∫ z, gR z = R ^ (-α) * ∫ z, g₁ z := by
    have hsc := Measure.integral_comp_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin d)))
      gR R (hR := hR_pos.le)
    have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
    simp only [hfr, smul_eq_mul] at hsc
    simp_rw [hgR_scale, integral_const_mul] at hsc
    have hmul : R ^ d * ((R ^ d)⁻¹ * ∫ z, gR z) = R ^ d * (R ^ (-(d : ℝ) - α) * ∫ z, g₁ z) := by
      rw [← hsc]
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hR_pos.ne'), one_mul] at hmul
    rw [hmul, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hR_pos]; congr 2; ring
  have hgR_nn : ∀ z, 0 ≤ gR z := fun z ↦ by
    dsimp only [gR]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (le_min (by positivity) zero_le_one) (Real.rpow_nonneg (norm_nonneg _) _)
  have hgR_prod : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gR (q.1 - q.2) * u q.2 ^ 2) (volume.prod volume) := by
    have hgR_meas : Measurable gR :=
      Measurable.ite (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))) measurable_const
        ((((continuous_norm.pow 2).const_mul (R⁻¹ ^ 2)).min continuous_const).measurable.mul
          (continuous_norm.measurable.pow_const _))
    have hsm : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          gR (q.1 - q.2) * u q.2 ^ 2) (volume.prod volume) :=
      ((hgR_meas.comp (measurable_fst.sub measurable_snd)).mul
        ((hu_dom.1.comp measurable_snd).pow_const 2)).aestronglyMeasurable
    rw [integrable_prod_iff' hsm]
    refine ⟨ae_of_all _ fun y ↦ (hgR_int.comp_sub_right y).mul_const (u y ^ 2), ?_⟩
    have hinner : (fun y : EuclideanSpace ℝ (Fin d) ↦ ∫ x, ‖gR (x - y) * u y ^ 2‖) =
        fun y ↦ (∫ z, gR z) * u y ^ 2 := funext fun y ↦ by
      have hpt : (fun x ↦ ‖gR (x - y) * u y ^ 2‖) = fun x ↦ gR (x - y) * u y ^ 2 :=
        funext fun x ↦ Real.norm_of_nonneg (mul_nonneg (hgR_nn _) (sq_nonneg _))
      rw [hpt, integral_mul_const, integral_sub_right_eq_self (μ := volume) gR y]
    rw [hinner]; exact hu2_int.const_mul _
  have hdom1 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      2 * (φ N q.1 ^ 2 * ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)))
      (volume.prod volume) :=
    (huJ_int.const_mul 2).mono'
      (((((hφ_cont N).comp continuous_fst).pow 2).aestronglyMeasurable.mul
        huJ_int.aestronglyMeasurable).const_mul 2)
      (ae_of_all _ fun q ↦ by
        have hJ_nn := stableLikeJumpKernel_nonneg hψ hκ_has q.1 q.2
        rw [Real.norm_of_nonneg (mul_nonneg zero_le_two
          (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hJ_nn)))]
        have hsq : φ N q.1 ^ 2 ≤ 1 := by nlinarith [(hφ_01 N q.1).1, (hφ_01 N q.1).2]
        nlinarith [mul_le_mul_of_nonneg_right hsq (mul_nonneg (sq_nonneg (u q.1 - u q.2)) hJ_nn)])
  have hdom2 := hgR_prod.const_mul (2 * L₃)
  have hphiu_dom :
      (fun x ↦ φ N x * u x) ∈ nonlocalEuclideanDirichletDomain β α ψ κ univ := by
    have hmeas : Measurable (fun x ↦ φ N x * u x) := (hφ_cont N).measurable.mul hu_dom.1
    refine ⟨hmeas, ?_⟩
    rw [univ_prod_univ, integrableOn_univ]
    refine (hdom1.add hdom2).mono'
      ((((hmeas.comp measurable_fst).sub (hmeas.comp measurable_snd)).pow_const 2).mul
        (measurable_uncurry_stableLikeJumpKernel hψ hκ_has)).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
          (stableLikeJumpKernel_nonneg hψ hκ_has q.1 q.2))]
        exact radialCutoff_tail_pointwise hψ hκ hR_pos u q)
  have hphiu_E_le : nonlocalEuclideanDirichletForm β α ψ κ univ
      (fun x ↦ φ N x * u x) (fun x ↦ φ N x * u x) ≤ ε / 4 := by
    rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hphiu_dom, univ_prod_univ,
      Measure.restrict_univ]
    have hphiu_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (φ N q.1 * u q.1 - φ N q.2 * u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
        (volume.prod volume) := by
      simpa only [univ_prod_univ, integrableOn_univ] using hphiu_dom.2
    have hprod_eval : ∫ q, gR (q.1 - q.2) * u q.2 ^ 2 ∂(volume.prod volume) =
        R ^ (-α) * (∫ z, g₁ z) * (∫ y, u y ^ 2) := by
      rw [integral_prod_symm _ hgR_prod]
      have hinner : (fun y : EuclideanSpace ℝ (Fin d) ↦ ∫ x, gR (x - y) * u y ^ 2) =
          fun y ↦ (∫ z, gR z) * u y ^ 2 := funext fun y ↦ by
        rw [integral_mul_const, integral_sub_right_eq_self (μ := volume) gR y]
      rw [hinner, integral_const_mul, hgR_integral]
    have hle1 : ∫ q, (φ N q.1 * u q.1 - φ N q.2 * u q.2) ^ 2 *
          stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) ≤
        2 * (∫ q, φ N q.1 ^ 2 * ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
          ∂(volume.prod volume)) +
        (2 * L₃) * (∫ q, gR (q.1 - q.2) * u q.2 ^ 2 ∂(volume.prod volume)) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add hdom1 hdom2]
      exact integral_mono hphiu_int (hdom1.add hdom2) (radialCutoff_tail_pointwise hψ hκ hR_pos u)
    have hCg_eq : (2 * L₃) * (R ^ (-α) * (∫ z, g₁ z) * (∫ y, u y ^ 2)) = C_g * R ^ (-α) := by
      dsimp only [C_g]; ring
    rw [hprod_eval, hCg_eq] at hle1
    have hE1_lt := hN₂ N ((le_max_left _ _).trans (le_max_right _ _))
    have hE2_lt := hN₃ N ((le_max_right _ _).trans (le_max_right _ _))
    linarith
  let uR : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ radialCutoff R x * u x
  have huR_eq : uR = fun x ↦ u x - φ N x * u x :=
    funext fun x ↦ by dsimp only [uR, φ, R]; ring
  have huR_sub_eq : (fun x ↦ u x - uR x) = fun x ↦ φ N x * u x := funext fun x ↦ by
    dsimp only [uR, φ, R]; ring
  have huR_l2 : MemLp uR 2 volume :=
    hu_l2.mono ((continuous_const.max (continuous_const.min
      (continuous_const.sub (continuous_const.mul continuous_norm)))).aestronglyMeasurable.mul
      hu_l2.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
        simp_rw [Real.norm_eq_abs]
        rw [abs_mul, abs_of_nonneg (le_max_left _ _)]
        exact (mul_le_mul_of_nonneg_right (max_le zero_le_one (min_le_left _ _))
          (abs_nonneg _)).trans_eq (one_mul _))
  have huR_van : ∀ x, 2 * R ≤ ‖x‖ → uR x = 0 := fun x hx ↦ by
    have hge : 2 ≤ R⁻¹ * ‖x‖ := by
      have hmul := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hR_pos.le)
      rw [← mul_assoc, mul_comm R⁻¹ 2, mul_assoc, inv_mul_cancel₀ hR_pos.ne', mul_one] at hmul
      exact hmul
    have hle0 : min (1 : ℝ) (2 - R⁻¹ * ‖x‖) ≤ 0 := (min_le_right _ _).trans (by linarith)
    simp [uR, radialCutoff, max_eq_left hle0]
  refine ⟨R, hR_pos,
    integrable_of_memLp_two_vanish_closedBall huR_l2 0 (fun x hx ↦
      huR_van x (by simpa only [sub_zero] using hx.le)),
    huR_l2,
    by change uR ∈ _; rw [huR_eq]
       exact (mollifier_mem_nonlocalEuclideanDirichletDomain_sub hψ hκ_has hu_dom hphiu_dom).1,
    huR_van,
    ?_,
    by change nonlocalEuclideanDirichletForm β α ψ κ univ
        (fun x ↦ u x - uR x) (fun x ↦ u x - uR x) ≤ ε / 4
       rwa [huR_sub_eq]⟩
  have heq : (fun x ↦ (u x - uR x) ^ 2) = fun x ↦ φ N x ^ 2 * u x ^ 2 := funext fun x ↦ by
    dsimp only [uR, φ, R]; ring
  rw [heq]; exact (hN₁ N (le_max_left _ _)).le

/-- Global compactly supported Lipschitz core density in $L^2(\mathbb{R}^d) \cap
\mathcal{F}(\mathbb{R}^d)$ for any admissible jump kernel $(\beta, \alpha, \psi, \kappa)$. -/
theorem exists_lipschitz_hasCompactSupport_l2_and_dirichlet_sub_le
    (hadm : IsAdmissibleJumpKernel β α ψ κ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_l2 : MemLp u 2 volume) (hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ univ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℝ≥0) (g : EuclideanSpace ℝ (Fin d) → ℝ),
      HasCompactSupport g ∧ LipschitzWith K g ∧
        g ∈ nonlocalEuclideanDirichletDomain β α ψ κ univ ∧
        ∫ x, (u x - g x) ^ 2 ≤ ε ∧
        nonlocalEuclideanDirichletForm β α ψ κ univ
          (fun x ↦ u x - g x) (fun x ↦ u x - g x) ≤ ε := by
  obtain ⟨R, _, huR_int, huR_l2, huR_dom, huR_van, huR_l2_diff, huR_E_diff⟩ :=
    exists_radialCutoff_approx hadm hu_l2 hu_dom hε
  let uR : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ radialCutoff R x * u x
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := exists_tentMollify_l2_and_dirichlet_sub_le hadm huR_int huR_l2
    huR_dom (by positivity : 0 < ε / 4)
  let ρ : ℝ := min (ρ₀ / 2) 1
  have hρ_pos : 0 < ρ := lt_min (by positivity) zero_lt_one
  have hρ_mem : ρ ∈ Ioo 0 ρ₀ := ⟨hρ_pos, (min_le_left _ _).trans_lt (by linarith)⟩
  obtain ⟨hg_dom, hg_l2, hg_E⟩ := hρ₀ ρ hρ_mem
  obtain ⟨K, hK⟩ := exists_lipschitzWith_tentMollify hρ_pos huR_int
  let g : EuclideanSpace ℝ (Fin d) → ℝ := tentMollify d ρ uR
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : _) (2 * R + 1)) fun x hx ↦ ?_
    by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    have hρ_le1 : ρ ≤ 1 := min_le_right _ _
    exact hx (tentMollify_eq_zero_of_vanish_closedBall hρ_pos.le fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hy
      have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
        simpa [add_sub_cancel] using norm_add_le y (x - y)
      exact huR_van y (by linarith))
  have ⟨hl2_tot, hE_tot⟩ := l2_and_dirichlet_chain_two hadm hu_l2 huR_l2
    (hK.continuous.memLp_of_hasCompactSupport hg_supp) hu_dom huR_dom hg_dom
    huR_l2_diff hg_l2 huR_E_diff hg_E
  exact ⟨K, g, hg_supp, hK, hg_dom, hl2_tot, hE_tot⟩

end GlobalCoreDensity

/-! ### 2. Open-Ball Inward Dilation and Localized Core Density -/

section BallCoreDensity

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Pointwise domination of the inward-dilation difference integrand in
$\mathcal{E}_{\mathbb{R}^d}$. -/
private lemma inwardDilate_pointwise_le {L₃ L₄ ρ_h : ℝ} (hψ : HasTemperingProfile β ψ)
    (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρ_h κ) {t : ℝ} (ht_Ioo : t ∈ Ioo (1 : ℝ) 2)
    (y₀ : EuclideanSpace ℝ (Fin d)) (u' : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    let ut : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u' (y₀ + t • (x - y₀))
    let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ut x - u' x
    let G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
      if 0 < ‖p.1 - p.2‖ ∧ ‖p.1 - p.2‖ ≤ 1 then
        (u' p.1 - u' p.2) * ‖p.1 - p.2‖ ^ (-((d : ℝ) + α) / 2)
      else 0
    let k : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
      if (1 / 2 : ℝ) ≤ ‖z‖ then ‖z‖ ^ (-(d : ℝ) - α) else 0
    let T : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
      fun p ↦ (y₀, y₀) + t • (p - (y₀, y₀))
    (w q.1 - w q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ≤
      L₃ * (2 * (k (q.1 - q.2) * w q.1 ^ 2 + k (q.1 - q.2) * w q.2 ^ 2) +
        2 * (t ^ (((d : ℝ) + α) / 2) - 1) ^ 2 * G (T q) ^ 2 + 2 * (G (T q) - G q) ^ 2) := by
  intro ut w G k T
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have ht_pos : 0 < t := zero_lt_one.trans ht_Ioo.1
  have ht_lt : t < 2 := ht_Ioo.2
  have hk_nn : ∀ z : EuclideanSpace ℝ (Fin d), 0 ≤ k z := fun z ↦ by
    dsimp only [k]; split_ifs
    · exact Real.rpow_nonneg (norm_nonneg _) _
    · exact le_rfl
  have hfar_nn : 0 ≤ 2 * (k (q.1 - q.2) * w q.1 ^ 2 + k (q.1 - q.2) * w q.2 ^ 2) :=
    mul_nonneg zero_le_two (add_nonneg (mul_nonneg (hk_nn _) (sq_nonneg _))
      (mul_nonneg (hk_nn _) (sq_nonneg _)))
  have hnear_nn : 0 ≤ 2 * (t ^ (((d : ℝ) + α) / 2) - 1) ^ 2 * G (T q) ^ 2 +
      2 * (G (T q) - G q) ^ 2 := by positivity
  by_cases hxy : q.1 = q.2
  · rw [hxy, sub_self, sq, zero_mul, zero_mul]
    rw [hxy] at hfar_nn; exact mul_nonneg hL₃.le (by linarith)
  · have hnorm_pos : 0 < ‖q.1 - q.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    refine (mul_le_mul_of_nonneg_left (stableLikeJumpKernel_bounds hψ hκ q.1 q.2).2
      (sq_nonneg _)).trans ?_
    rw [show (w q.1 - w q.2) ^ 2 * (L₃ * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) =
        L₃ * ((w q.1 - w q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hL₃.le
    by_cases hhalf : (1 / 2 : ℝ) ≤ ‖q.1 - q.2‖
    · have hk_val : k (q.1 - q.2) = ‖q.1 - q.2‖ ^ (-(d : ℝ) - α) := by
        dsimp only [k]; split_ifs; rfl
      have hsq : (w q.1 - w q.2) ^ 2 ≤ 2 * (w q.1 ^ 2 + w q.2 ^ 2) := by
        nlinarith [sq_nonneg (w q.1 + w q.2)]
      have hm := mul_le_mul hsq (stableLikeRadialProfile_le_rpow d α hψ hnorm_pos)
        (stableLikeRadialProfile_nonneg d α hψ _) (by positivity)
      rw [← hk_val] at hm; linarith
    · push Not at hhalf
      have hq_le1 : ‖q.1 - q.2‖ ≤ 1 := hhalf.le.trans (by norm_num)
      have hTq_sub : (T q).1 - (T q).2 = t • (q.1 - q.2) := by
        dsimp only [T, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_sub, Prod.snd_sub]
        rw [add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right]
      have hTq_norm : ‖(T q).1 - (T q).2‖ = t * ‖q.1 - q.2‖ := by
        rw [hTq_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hTq_pos : 0 < ‖(T q).1 - (T q).2‖ := by rw [hTq_norm]; positivity
      have hTq_le1 : ‖(T q).1 - (T q).2‖ ≤ 1 := by rw [hTq_norm]; nlinarith
      have hGq : G q = (u' q.1 - u' q.2) * ‖q.1 - q.2‖ ^ (-((d : ℝ) + α) / 2) := by
        dsimp only [G]; exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hnorm_pos, hq_le1⟩)
      have hGTq : G (T q) =
          (ut q.1 - ut q.2) * (t * ‖q.1 - q.2‖) ^ (-((d : ℝ) + α) / 2) := by
        dsimp only [G]
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hTq_pos, hTq_le1⟩), hTq_norm]; rfl
      have hpow_mul :
          t ^ (((d : ℝ) + α) / 2) * (t * ‖q.1 - q.2‖) ^ (-((d : ℝ) + α) / 2) =
            ‖q.1 - q.2‖ ^ (-((d : ℝ) + α) / 2) := by
        rw [Real.mul_rpow ht_pos.le hnorm_pos.le, ← mul_assoc, ← Real.rpow_add ht_pos,
          show ((d : ℝ) + α) / 2 + -((d : ℝ) + α) / 2 = 0 by ring, Real.rpow_zero, one_mul]
      have hident : (w q.1 - w q.2) * ‖q.1 - q.2‖ ^ (-((d : ℝ) + α) / 2) =
          (t ^ (((d : ℝ) + α) / 2) - 1) * G (T q) + (G (T q) - G q) := by
        rw [hGq, hGTq]
        have h1 : t ^ (((d : ℝ) + α) / 2) *
              ((ut q.1 - ut q.2) * (t * ‖q.1 - q.2‖) ^ (-((d : ℝ) + α) / 2)) =
            (ut q.1 - ut q.2) * ‖q.1 - q.2‖ ^ (-((d : ℝ) + α) / 2) := by
          rw [← mul_assoc, mul_comm (t ^ _), mul_assoc, hpow_mul]
        dsimp only [w]; linarith
      have hsq_eq : (w q.1 - w q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ =
          ((w q.1 - w q.2) * ‖q.1 - q.2‖ ^ (-((d : ℝ) + α) / 2)) ^ 2 := by
        rw [stableLikeRadialProfile_of_mem_Ioc hψ ⟨hnorm_pos, hq_le1⟩, mul_pow,
          ← Real.rpow_natCast (‖q.1 - q.2‖ ^ (-((d : ℝ) + α) / 2)) 2,
          ← Real.rpow_mul hnorm_pos.le,
          show (-((d : ℝ) + α) / 2) * (2 : ℕ) = -(d : ℝ) - α by push_cast; ring]
      rw [hsq_eq, hident]
      have hsq2 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
        nlinarith [sq_nonneg (a - b)]
      calc ((t ^ (((d : ℝ) + α) / 2) - 1) * G (T q) + (G (T q) - G q)) ^ 2
          ≤ 2 * ((t ^ (((d : ℝ) + α) / 2) - 1) * G (T q)) ^ 2 + 2 * (G (T q) - G q) ^ 2 :=
            hsq2 _ _
        _ = 2 * (t ^ (((d : ℝ) + α) / 2) - 1) ^ 2 * G (T q) ^ 2 +
              2 * (G (T q) - G q) ^ 2 := by rw [mul_pow]; ring
        _ ≤ _ := by linarith

/-- Step 1 of localized open-ball density: inward dilation $x \mapsto u'(y_0 + t(x - y_0))$ for
$t \in (1, 2)$ close to $1$. -/
private lemma exists_inwardDilate_ball_approx (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {y₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    {u' : EuclideanSpace ℝ (Fin d) → ℝ} (hu'_l2 : MemLp u' 2 volume)
    (hu'_dom : u' ∈ nonlocalEuclideanDirichletDomain β α ψ κ univ)
    (hu'_van : ∀ x, x ∉ Metric.ball y₀ r → u' x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Ioo (1 : ℝ) 2,
      let ut : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u' (y₀ + t • (x - y₀))
      Integrable ut volume ∧ MemLp ut 2 volume ∧
        ut ∈ nonlocalEuclideanDirichletDomain β α ψ κ univ ∧
        (∀ x, r / t ≤ ‖x - y₀‖ → ut x = 0) ∧
        ∫ x, (u' x - ut x) ^ 2 ≤ ε / 4 ∧
        nonlocalEuclideanDirichletForm β α ψ κ univ
          (fun x ↦ u' x - ut x) (fun x ↦ u' x - ut x) ≤ ε / 4 := by
  obtain ⟨L₃, L₄, ρ_h, hκ⟩ :=
    (hasEllipticHolderJumpCoeff_iff α κ).mp hadm.hasEllipticHolderJumpCoeff
  have hψ := hadm.hasTemperingProfile
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have hu'_meas : Measurable u' := hu'_dom.1
  let G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    if 0 < ‖q.1 - q.2‖ ∧ ‖q.1 - q.2‖ ≤ 1 then
      (u' q.1 - u' q.2) * ‖q.1 - q.2‖ ^ (-((d : ℝ) + α) / 2)
    else 0
  have hG_meas : Measurable G :=
    Measurable.ite
      ((measurableSet_Ioi.preimage (continuous_fst.sub continuous_snd).norm.measurable).inter
        (measurableSet_Iic.preimage (continuous_fst.sub continuous_snd).norm.measurable))
      (((hu'_meas.comp measurable_fst).sub (hu'_meas.comp measurable_snd)).mul
        ((continuous_fst.sub continuous_snd).norm.measurable.pow_const _))
      measurable_const
  have hG_memLp : MemLp G 2 (volume.prod volume) := by
    rw [memLp_two_iff_integrable_sq hG_meas.aestronglyMeasurable]
    have hdom_u' : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u' q.1 - u' q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
      simpa only [univ_prod_univ, integrableOn_univ] using hu'_dom.2
    refine (hdom_u'.const_mul L₃).mono' (hG_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [G]; split_ifs with hq
    · rw [mul_pow, ← Real.rpow_natCast (‖q.1 - q.2‖ ^ (-((d : ℝ) + α) / 2)) 2,
        ← Real.rpow_mul (norm_nonneg _),
        show (-((d : ℝ) + α) / 2) * (2 : ℕ) = -(d : ℝ) - α by push_cast; ring,
        ← stableLikeRadialProfile_of_mem_Ioc hψ ⟨hq.1, hq.2⟩]
      have hlb := mul_le_mul_of_nonneg_left (stableLikeJumpKernel_bounds hψ hκ q.1 q.2).1 hL₃.le
      rw [← mul_assoc, mul_inv_cancel₀ hL₃.ne', one_mul] at hlb
      calc (u' q.1 - u' q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖
          ≤ (u' q.1 - u' q.2) ^ 2 * (L₃ * stableLikeJumpKernel β α ψ κ q.1 q.2) :=
            mul_le_mul_of_nonneg_left hlb (sq_nonneg _)
        _ = L₃ * ((u' q.1 - u' q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) := by ring
    · rw [sq, zero_mul]
      exact mul_nonneg hL₃.le (mul_nonneg (sq_nonneg _)
        (stableLikeJumpKernel_nonneg hψ hκ_has q.1 q.2))
  have hG2_int : Integrable (fun q ↦ G q ^ 2) (volume.prod volume) :=
    (memLp_two_iff_integrable_sq hG_meas.aestronglyMeasurable).mp hG_memLp
  let k : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    if (1 / 2 : ℝ) ≤ ‖z‖ then ‖z‖ ^ (-(d : ℝ) - α) else 0
  have hk_meas : Measurable k :=
    Measurable.ite (measurableSet_Ici.preimage continuous_norm.measurable)
      (continuous_norm.measurable.pow_const _) measurable_const
  have hk_nn : ∀ z, 0 ≤ k z := fun z ↦ by
    dsimp only [k]; split_ifs
    · exact Real.rpow_nonneg (norm_nonneg _) _
    · exact le_rfl
  have hk_int : Integrable k volume := by
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) := hadm.nontrivial_space
    have hfinrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) := by simp
    have hpow : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (-(d : ℝ) - α))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 4))ᶜ volume :=
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (R := 1 / 4) (by norm_num)).mpr
        (by rw [hfinrank]; linarith [hadm.alpha_pos])
    refine ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet.compl).mpr
      hpow).mono' hk_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hk_nn z)]; dsimp only [k]; split_ifs with hz
    · rw [Set.indicator_of_mem (by
        simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]; linarith)]
    · by_cases hmem : z ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 4))ᶜ
      · rw [Set.indicator_of_mem hmem]; exact Real.rpow_nonneg (norm_nonneg _) _
      · rw [Set.indicator_of_notMem hmem]
  let C_k : ℝ := ∫ z, k z
  have hCk_nn : 0 ≤ C_k := integral_nonneg hk_nn
  let G_norm : ℝ := ∫ q, G q ^ 2 ∂(volume.prod volume)
  have hG_norm_nn : 0 ≤ G_norm := integral_nonneg fun _ ↦ sq_nonneg _
  have hlim_pow : Tendsto (fun t : ℝ ↦ (t ^ (((d : ℝ) + α) / 2) - 1) ^ 2)
      (nhdsWithin 1 (Ioi 1)) (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t ^ (((d : ℝ) + α) / 2))
        (nhdsWithin 1 (Ioi 1)) (nhds 1) := by
      simpa only [Real.one_rpow] using
        (Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_self, sq, zero_mul] using (h1.sub (tendsto_const_nhds (x := (1 : ℝ)))).pow 2
  let η₁ : ℝ := min (ε / 4) (ε / (12 * L₃ * (4 * C_k + 1)))
  let η₂ : ℝ := ε / (24 * L₃)
  let η₃ : ℝ := ε / (24 * L₃ * (G_norm + 1))
  have hev_t : ∀ᶠ t : ℝ in nhdsWithin 1 (Ioi 1),
      t ∈ Ioo (1 : ℝ) 2 ∧
        (∫ x, (u' (y₀ + t • (x - y₀)) - u' x) ^ 2) < η₁ ∧
        (∫ q, (G ((y₀, y₀) + t • (q - (y₀, y₀))) - G q) ^ 2
          ∂(volume.prod volume)) < η₂ ∧
        (t ^ (((d : ℝ) + α) / 2) - 1) ^ 2 < η₃ := by
    have hIoo : Ioo (1 : ℝ) 2 ∈ nhdsWithin (1 : ℝ) (Ioi 1) := Ioo_mem_nhdsGT one_lt_two
    have hG_lim := tendsto_l2_dilate_one (μ := volume.prod volume) (y₀, y₀) hG_memLp
    filter_upwards [hIoo,
      (tendsto_order.mp (tendsto_l2_dilate_one (μ := volume) y₀ hu'_l2)).2 η₁
        (lt_min (by positivity) (by positivity)),
      (tendsto_order.mp hG_lim).2 η₂ (by positivity),
      (tendsto_order.mp hlim_pow).2 η₃ (by positivity)] with t ht h1 h2 h3
    exact ⟨ht, h1, h2, h3⟩
  have hne : (nhdsWithin (1 : ℝ) (Ioi 1)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨t, ht_Ioo, ht_u', ht_G, ht_pow⟩ := @Filter.Eventually.exists _ _ _ hne hev_t
  have ht_gt : 1 < t := ht_Ioo.1
  have ht_lt : t < 2 := ht_Ioo.2
  have ht_pos : 0 < t := zero_lt_one.trans ht_gt
  let ut : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u' (y₀ + t • (x - y₀))
  have hut_meas : Measurable ut :=
    hu'_meas.comp (measurable_const.add ((measurable_id.sub measurable_const).const_smul t))
  have hut_van : ∀ x, r / t ≤ ‖x - y₀‖ → ut x = 0 := fun x hx ↦
    hu'_van _ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le, not_lt]
      exact (div_le_iff₀' ht_pos).mp hx)
  have hut_l2 : MemLp ut 2 volume := by
    rw [memLp_two_iff_integrable_sq hut_meas.aestronglyMeasurable]
    exact ((((memLp_two_iff_integrable_sq hu'_l2.aestronglyMeasurable).mp hu'_l2).comp_add_left
      y₀).comp_smul ht_pos.ne').comp_sub_right y₀
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ut x - u' x
  have hw2_int : Integrable (fun x ↦ w x ^ 2) volume :=
    (memLp_two_iff_integrable_sq (hut_l2.sub hu'_l2).aestronglyMeasurable).mp (hut_l2.sub hu'_l2)
  have hk_prod1 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      k (q.1 - q.2) * w q.2 ^ 2) (volume.prod volume) := by
    have hsm : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          k (q.1 - q.2) * w q.2 ^ 2) (volume.prod volume) :=
      ((hk_meas.comp (measurable_fst.sub measurable_snd)).mul
        (((hut_meas.sub hu'_meas).comp measurable_snd).pow_const 2)).aestronglyMeasurable
    rw [integrable_prod_iff' hsm]
    refine ⟨ae_of_all _ fun y ↦ (hk_int.comp_sub_right y).mul_const (w y ^ 2), ?_⟩
    have hinner : (fun y : EuclideanSpace ℝ (Fin d) ↦ ∫ x, ‖k (x - y) * w y ^ 2‖) =
        fun y ↦ C_k * w y ^ 2 := funext fun y ↦ by
      have hpt : (fun x ↦ ‖k (x - y) * w y ^ 2‖) = fun x ↦ k (x - y) * w y ^ 2 :=
        funext fun x ↦ Real.norm_of_nonneg (mul_nonneg (hk_nn _) (sq_nonneg _))
      rw [hpt, integral_mul_const, integral_sub_right_eq_self (μ := volume) k y]
    rw [hinner]; exact hw2_int.const_mul C_k
  have hk_prod2 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      k (q.1 - q.2) * w q.1 ^ 2) (volume.prod volume) :=
    hk_prod1.swap.congr (ae_of_all _ fun q ↦ by
      simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, k, norm_sub_rev])
  let T : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun q ↦ (y₀, y₀) + t • (q - (y₀, y₀))
  have hGT_int : Integrable (fun q ↦ G (T q) ^ 2) (volume.prod volume) :=
    ((hG2_int.comp_add_left (y₀, y₀)).comp_smul ht_pos.ne').comp_sub_right (y₀, y₀)
  have hGT_diff_int : Integrable (fun q ↦ (G (T q) - G q) ^ 2) (volume.prod volume) :=
    ((hGT_int.add hG2_int).const_mul 2).mono'
      (((hG_meas.comp (measurable_const.add
        ((measurable_id.sub measurable_const).const_smul t))).sub hG_meas).pow_const
        2).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (G (T q) + G q)])
  let dom : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    L₃ * (2 * (k (q.1 - q.2) * w q.1 ^ 2 + k (q.1 - q.2) * w q.2 ^ 2) +
      2 * (t ^ (((d : ℝ) + α) / 2) - 1) ^ 2 * G (T q) ^ 2 + 2 * (G (T q) - G q) ^ 2)
  have hdom_int : Integrable dom (volume.prod volume) :=
    ((((hk_prod2.add hk_prod1).const_mul 2).add
      (hGT_int.const_mul (2 * (t ^ (((d : ℝ) + α) / 2) - 1) ^ 2))).add
      (hGT_diff_int.const_mul 2)).const_mul L₃
  have hdom_le : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (w q.1 - w q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ≤ dom q :=
    inwardDilate_pointwise_le hψ hκ ht_Ioo y₀ u'
  have hw_dom : w ∈ nonlocalEuclideanDirichletDomain β α ψ κ univ := by
    refine ⟨hut_meas.sub hu'_meas, ?_⟩
    rw [univ_prod_univ, integrableOn_univ]
    refine hdom_int.mono'
      ((((hut_meas.sub hu'_meas).comp measurable_fst).sub
        ((hut_meas.sub hu'_meas).comp measurable_snd)).pow_const 2 |>.mul
        (measurable_uncurry_stableLikeJumpKernel hψ hκ_has)).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
          (stableLikeJumpKernel_nonneg hψ hκ_has q.1 q.2))]
        exact hdom_le q)
  have hw_E_le : nonlocalEuclideanDirichletForm β α ψ κ univ w w ≤ ε / 4 := by
    rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hw_dom, univ_prod_univ,
      Measure.restrict_univ]
    have hw_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (w q.1 - w q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
      simpa only [univ_prod_univ, integrableOn_univ] using hw_dom.2
    have hfar1 :
        ∫ q, k (q.1 - q.2) * w q.2 ^ 2 ∂(volume.prod volume) = C_k * ∫ x, w x ^ 2 := by
      rw [integral_prod_symm _ hk_prod1]
      have hinner : (fun y : EuclideanSpace ℝ (Fin d) ↦ ∫ x, k (x - y) * w y ^ 2) =
          fun y ↦ C_k * w y ^ 2 := funext fun y ↦ by
        rw [integral_mul_const, integral_sub_right_eq_self (μ := volume) k y]
      rw [hinner, integral_const_mul]
    have hfar2 :
        ∫ q, k (q.1 - q.2) * w q.1 ^ 2 ∂(volume.prod volume) = C_k * ∫ x, w x ^ 2 := by
      calc ∫ q, k (q.1 - q.2) * w q.1 ^ 2 ∂(volume.prod volume)
          = ∫ q, k (q.swap.1 - q.swap.2) * w q.swap.2 ^ 2 ∂(volume.prod volume) :=
            integral_congr_ae (ae_of_all _ fun q ↦ by
              simp only [Prod.fst_swap, Prod.snd_swap, k, norm_sub_rev])
        _ = ∫ q, k (q.1 - q.2) * w q.2 ^ 2 ∂(volume.prod volume) :=
            Measure.measurePreserving_swap.integral_comp
              MeasurableEquiv.prodComm.measurableEmbedding
              (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
                k (q.1 - q.2) * w q.2 ^ 2)
        _ = C_k * ∫ x, w x ^ 2 := hfar1
    have hGT_le : ∫ q, G (T q) ^ 2 ∂(volume.prod volume) ≤ G_norm := by
      dsimp only [T, G_norm]
      rw [integral_sub_right_eq_self (μ := volume.prod volume)
          (fun q ↦ G ((y₀, y₀) + t • q) ^ 2) (y₀, y₀),
        Measure.integral_comp_smul_of_nonneg (volume.prod volume)
          (fun q ↦ G ((y₀, y₀) + q) ^ 2) t (hR := ht_pos.le),
        smul_eq_mul,
        integral_add_left_eq_self (μ := volume.prod volume) (fun q ↦ G q ^ 2) (y₀, y₀)]
      exact (mul_le_mul_of_nonneg_right
        (inv_le_one_of_one_le₀ (one_le_pow₀ ht_gt.le)) hG_norm_nn).trans_eq (one_mul _)
    refine (integral_mono hw_int hdom_int hdom_le).trans ?_
    have hA : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        2 * (k (q.1 - q.2) * w q.1 ^ 2 + k (q.1 - q.2) * w q.2 ^ 2)) (volume.prod volume) :=
      (hk_prod2.add hk_prod1).const_mul 2
    have hB : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        2 * (t ^ (((d : ℝ) + α) / 2) - 1) ^ 2 * G (T q) ^ 2) (volume.prod volume) :=
      hGT_int.const_mul (2 * (t ^ (((d : ℝ) + α) / 2) - 1) ^ 2)
    have hC : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        2 * (G (T q) - G q) ^ 2) (volume.prod volume) :=
      hGT_diff_int.const_mul 2
    have hAB : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        2 * (k (q.1 - q.2) * w q.1 ^ 2 + k (q.1 - q.2) * w q.2 ^ 2) +
          2 * (t ^ (((d : ℝ) + α) / 2) - 1) ^ 2 * G (T q) ^ 2) (volume.prod volume) :=
      hA.add hB
    have h1 : ∫ q, dom q ∂(volume.prod volume) =
        L₃ * (4 * C_k * (∫ x, w x ^ 2) +
          2 * (t ^ (((d : ℝ) + α) / 2) - 1) ^ 2 * (∫ q, G (T q) ^ 2 ∂(volume.prod volume)) +
          2 * (∫ q, (G (T q) - G q) ^ 2 ∂(volume.prod volume))) := by
      dsimp only [dom]
      rw [integral_const_mul, integral_add hAB hC, integral_add hA hB,
        integral_const_mul, integral_add hk_prod2 hk_prod1, integral_const_mul,
        integral_const_mul, hfar1, hfar2]
      ring
    rw [h1]
    have ha : 4 * C_k * (∫ x, w x ^ 2) ≤ ε / (12 * L₃) :=
      calc 4 * C_k * (∫ x, w x ^ 2)
          ≤ (4 * C_k + 1) * (ε / (12 * L₃ * (4 * C_k + 1))) :=
            mul_le_mul (by linarith) (ht_u'.le.trans (min_le_right _ _))
              (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
        _ = ε / (12 * L₃) := by
            rw [← div_div, mul_div_cancel₀ _ (by positivity : (4 * C_k + 1) ≠ 0)]
    have hb : 2 * (t ^ (((d : ℝ) + α) / 2) - 1) ^ 2 *
          (∫ q, G (T q) ^ 2 ∂(volume.prod volume)) ≤ ε / (12 * L₃) :=
      calc 2 * (t ^ (((d : ℝ) + α) / 2) - 1) ^ 2 * (∫ q, G (T q) ^ 2 ∂(volume.prod volume))
          ≤ 2 * η₃ * (G_norm + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ht_pow.le zero_le_two)
              (hGT_le.trans (by linarith)) (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
        _ = ε / (12 * L₃) := by
            dsimp only [η₃]
            rw [mul_assoc, mul_comm (ε / _), ← div_div,
              mul_div_cancel₀ _ (by positivity : G_norm + 1 ≠ 0)]
            ring
    have hc : 2 * (∫ q, (G (T q) - G q) ^ 2 ∂(volume.prod volume)) ≤ ε / (12 * L₃) :=
      calc 2 * (∫ q, (G (T q) - G q) ^ 2 ∂(volume.prod volume))
          ≤ 2 * (ε / (24 * L₃)) := mul_le_mul_of_nonneg_left ht_G.le zero_le_two
        _ = ε / (12 * L₃) := by ring
    calc L₃ * (4 * C_k * (∫ x, w x ^ 2) +
            2 * (t ^ (((d : ℝ) + α) / 2) - 1) ^ 2 *
              (∫ q, G (T q) ^ 2 ∂(volume.prod volume)) +
            2 * (∫ q, (G (T q) - G q) ^ 2 ∂(volume.prod volume)))
        ≤ L₃ * (ε / (12 * L₃) + ε / (12 * L₃) + ε / (12 * L₃)) :=
          mul_le_mul_of_nonneg_left (by linarith) hL₃.le
      _ = L₃ * (ε / (4 * L₃)) := by ring
      _ = ε / 4 := by
          rw [← div_div, mul_div_cancel₀ _ hL₃.ne']
  have hut_dom : ut ∈ nonlocalEuclideanDirichletDomain β α ψ κ univ := by
    have hadd := mollifier_mem_nonlocalEuclideanDirichletDomain_add hψ hκ_has hw_dom hu'_dom
    simpa only [w, sub_add_cancel] using hadd
  refine ⟨t, ht_Ioo,
    integrable_of_memLp_two_vanish_closedBall hut_l2 y₀ (fun x hx ↦ hut_van x hx.le),
    hut_l2, hut_dom, hut_van, ?_, ?_⟩
  · have hswap_sq : (fun x ↦ (u' x - ut x) ^ 2) = fun x ↦ (ut x - u' x) ^ 2 :=
      funext fun x ↦ by ring
    rw [hswap_sq]; exact ht_u'.le.trans (min_le_left _ _)
  · have hEq : nonlocalEuclideanDirichletForm β α ψ κ univ (fun x ↦ u' x - ut x)
        (fun x ↦ u' x - ut x) = nonlocalEuclideanDirichletForm β α ψ κ univ w w := by
      rw [nonlocalEuclideanDirichletForm_def, nonlocalEuclideanDirichletForm_def]
      exact integral_congr_ae (ae_of_all _ fun x ↦
        integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [w]; ring))
    rwa [hEq]

/-- Every $u \in L^2(\mathbb{R}^d) \cap \mathcal{F}(\mathbb{R}^d)$ vanishing almost everywhere
outside an open ball $B(y_0, r)$ ($r > 0$) can be approximated arbitrarily closely in both
$L^2(\mathbb{R}^d)$ and $\mathcal{E}_{\mathbb{R}^d}$ by a compactly supported Lipschitz function
whose closed support is contained in $B(y_0, r)$. -/
theorem exists_lipschitz_hasCompactSupport_tsupport_subset_ball_l2_and_dirichlet_sub_le
    (hadm : IsAdmissibleJumpKernel β α ψ κ) {y₀ : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_l2 : MemLp u 2 volume)
    (hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ univ)
    (hu_zero : ∀ᵐ x ∂volume, x ∉ Metric.ball y₀ r → u x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℝ≥0) (g : EuclideanSpace ℝ (Fin d) → ℝ),
      HasCompactSupport g ∧ LipschitzWith K g ∧ tsupport g ⊆ Metric.ball y₀ r ∧
        g ∈ nonlocalEuclideanDirichletDomain β α ψ κ univ ∧
        ∫ x, (u x - g x) ^ 2 ≤ ε ∧
        nonlocalEuclideanDirichletForm β α ψ κ univ
          (fun x ↦ u x - g x) (fun x ↦ u x - g x) ≤ ε := by
  have hψ := hadm.hasTemperingProfile
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball y₀ r
  let u' : EuclideanSpace ℝ (Fin d) → ℝ := B.indicator u
  have hu'_meas : Measurable u' := hu_dom.1.indicator Metric.isOpen_ball.measurableSet
  have hu'_ae : u' =ᵐ[volume] u := by
    filter_upwards [hu_zero] with x hx
    by_cases hxB : x ∈ B
    · exact Set.indicator_of_mem hxB u
    · dsimp only [u']; rw [Set.indicator_of_notMem hxB, hx hxB]
  have hu'_l2 : MemLp u' 2 volume := hu_l2.ae_eq hu'_ae.symm
  have hu'_dom : u' ∈ nonlocalEuclideanDirichletDomain β α ψ κ univ :=
    (nonlocalEuclideanDirichletForm_congr_ae (β := β) (α := α) (ψ := ψ) (κ := κ)
      hu'_meas hu_dom.1 hu'_ae).1.mpr hu_dom
  obtain ⟨t, ht_Ioo, hut_int, hut_l2, hut_dom, hut_van, hut_l2_diff, hut_E_diff⟩ :=
    exists_inwardDilate_ball_approx hadm hu'_l2 hu'_dom
      (fun x hx ↦ Set.indicator_of_notMem hx u) hε
  let ut : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u' (y₀ + t • (x - y₀))
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := exists_tentMollify_l2_and_dirichlet_sub_le hadm hut_int hut_l2
    hut_dom (by positivity : 0 < ε / 4)
  have hmargin : 0 < r - r / t := sub_pos.mpr (div_lt_self hr ht_Ioo.1)
  let ρ : ℝ := min (ρ₀ / 2) ((r - r / t) / 2)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ_mem : ρ ∈ Ioo 0 ρ₀ := ⟨hρ_pos, (min_le_left _ _).trans_lt (by linarith)⟩
  obtain ⟨hg_dom, hg_l2, hg_E⟩ := hρ₀ ρ hρ_mem
  obtain ⟨K, hK⟩ := exists_lipschitzWith_tentMollify hρ_pos hut_int
  let g : EuclideanSpace ℝ (Fin d) → ℝ := tentMollify d ρ ut
  have htsupp_sub : tsupport g ⊆ Metric.closedBall y₀ (r / t + ρ) := by
    refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    by_contra hnot
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
    exact hx (tentMollify_eq_zero_of_vanish_closedBall hρ_pos.le fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hy
      have htri : ‖x - y₀‖ ≤ ‖x - y‖ + ‖y - y₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x - y) (y - y₀)
      exact hut_van y (by linarith))
  have hg_supp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y₀ (r / t + ρ))
      (subset_closure.trans htsupp_sub)
  have hg_in_B : tsupport g ⊆ Metric.ball y₀ r :=
    htsupp_sub.trans (Metric.closedBall_subset_ball (by
      have hρ_le : ρ ≤ (r - r / t) / 2 := min_le_right _ _; linarith))
  have ⟨hl2_u', hE_u'⟩ := l2_and_dirichlet_chain_two hadm hu'_l2 hut_l2
    (hK.continuous.memLp_of_hasCompactSupport hg_supp) hu'_dom hut_dom hg_dom
    hut_l2_diff hg_l2 hut_E_diff hg_E
  have hl2_tot : ∫ x, (u x - g x) ^ 2 ≤ ε := by
    have heq : ∫ x, (u x - g x) ^ 2 = ∫ x, (u' x - g x) ^ 2 :=
      integral_congr_ae (by filter_upwards [hu'_ae] with x hx; rw [hx])
    rwa [heq]
  have hE_tot : nonlocalEuclideanDirichletForm β α ψ κ univ
      (fun x ↦ u x - g x) (fun x ↦ u x - g x) ≤ ε := by
    have hsub_ae : (fun x ↦ u x - g x) =ᵐ[volume] (fun x ↦ u' x - g x) := by
      filter_upwards [hu'_ae] with x hx; rw [hx]
    have heq := (nonlocalEuclideanDirichletForm_congr_ae (β := β) (α := α) (ψ := ψ) (κ := κ)
      (u := fun x ↦ u x - g x) (v := fun x ↦ u' x - g x)
      (hu_dom.1.sub hK.continuous.measurable) (hu'_meas.sub hK.continuous.measurable) hsub_ae).2
    rwa [heq]
  exact ⟨K, g, hg_supp, hK, hg_in_B, hg_dom, hl2_tot, hE_tot⟩

end BallCoreDensity

end ProbabilityTheory
