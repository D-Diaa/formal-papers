module

public import PaperLib.NumberTheory.LSeries.BarnesZeta
public import PaperLib.NumberTheory.LSeries.LerchZeta

import Mathlib.Analysis.Normed.Module.Connected

/-!
# Meromorphic Continuation, Special Values, and Hurwitz Reduction of the Barnes Zeta Function

This module establishes the global complex-analytic properties, simple-pole residues, nonpositive
integer special values, scaling and sublattice symmetries, and integer-period Lerch/Hurwitz zeta
reductions of `BarnesZeta.barnesZeta2` across $\mathbb{C} \setminus \{1, 2\}$ under standard Lean
axioms:
* complex differentiability and analyticity of `BarnesZeta.barnesZeta2` on
  $\mathbb{C} \setminus \{1, 2\}$, holomorphic polar subtraction on $\{s : \mathrm{Re}(s) > 0\}$,
  and simple-pole residues at $s = 2$ and $s = 1$;
* polynomial closed forms at all nonpositive integers $s = -k$ ($k \in \mathbb{N}$), including
  $s = -1$, in terms of `Real.doubleBernoulli`;
* connectedness of $\mathbb{C} \setminus \{1, 2\}$, global scaling homogeneity
  `BarnesZeta.barnesZeta2_smul`, and sublattice distribution `BarnesZeta.barnesZeta2_eq_sum_mod`;
* global integer-period reductions `BarnesZeta.barnesZeta2_nat_eq_sum_lerchZeta`,
  `BarnesZeta.deriv_barnesZeta2_nat_eq_sum_lerchZeta`, and
  `BarnesZeta.barnesZeta2_nat_eq_sum_hurwitzZeta`, unit-period specialization
  $\zeta_{B2}(s, 1 \mid 1, 1) = \zeta(s - 1)$ with its $s$-derivative, and period-$2$ parity sum
  $\zeta_{B2}(s, 1 \mid 2, 2) + \zeta_{B2}(s, 3 \mid 2, 2) = (1 - 2^{1-s})\,\zeta(s - 1)$.

## Main declarations

* `BarnesZeta.differentiableOn_barnesZetaAux`, `BarnesZeta.differentiableAt_barnesZeta2`,
  `BarnesZeta.differentiableOn_barnesZeta2`, `BarnesZeta.analyticOnNhd_barnesZeta2`,
  `BarnesZeta.differentiableOn_barnesZeta2_sub_polar`, `BarnesZeta.tendsto_mul_barnesZeta2_two`,
  `BarnesZeta.tendsto_mul_barnesZeta2_one`, `BarnesZeta.barnesZeta2_neg_nat`,
  `BarnesZeta.barnesZeta2_neg_one`, `BarnesZeta.barnesZeta2_neg_one_closed`.
* `BarnesZeta.isConnected_compl_one_two`, `BarnesZeta.isPreconnected_compl_one_two`,
  `BarnesZeta.barnesZeta2_smul`, `BarnesZeta.barnesZeta2_eq_sum_mod`.
* `BarnesZeta.differentiableAt_lerchZeta_zero`,
  `BarnesZeta.lerchZeta_zero_sub_one_add_one_sub_mul_eq_hurwitzZeta`,
  `BarnesZeta.barnesZeta2_nat_eq_sum_lerchZeta`,
  `BarnesZeta.deriv_barnesZeta2_nat_eq_sum_lerchZeta`,
  `BarnesZeta.barnesZeta2_nat_eq_sum_hurwitzZeta`, `BarnesZeta.barnesZeta2_one_one_one`,
  `BarnesZeta.deriv_barnesZeta2_one_one_one`,
  `BarnesZeta.barnesZeta2_one_two_two_add_three_two_two`.
-/

public section

open Complex Filter MeasureTheory Set intervalIntegral
open scoped Nat Topology

namespace BarnesZeta

/-! ### Holomorphy, simple-pole residues, and nonpositive-integer values -/

private lemma continuousOn_cpow_of_subset_Ioi {S : Set ℝ} (hS : S ⊆ Ioi 0) (w : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ w) S := fun _ ht ↦
  ((continuousAt_cpow_const (ofReal_mem_slitPlane.mpr (hS ht))).comp
    Complex.continuous_ofReal.continuousAt).continuousWithinAt

private lemma integrableOn_rpow_Ioc_one {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun t : ℝ ↦ t ^ p) (Ioc (0 : ℝ) 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' hp)

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-γ * t)) (Ioi (0 : ℝ)) := by
  have h1 := Real.GammaIntegral_convergent ha
  rw [← mul_zero γ, ← integrableOn_Ioi_comp_mul_left_iff _ _ hγ] at h1
  refine IntegrableOn.congr_fun (h1.const_mul (γ ^ (1 - a))) (fun t (ht : 0 < t) ↦ ?_)
    measurableSet_Ioi
  rw [Real.mul_rpow hγ.le ht.le, show -(γ * t) = -γ * t by ring]
  have hγpow : γ ^ (1 - a) * γ ^ (a - 1) = 1 := by
    rw [← Real.rpow_add hγ, show 1 - a + (a - 1) = 0 by ring, Real.rpow_zero]
  linear_combination (t ^ (a - 1) * Real.exp (-γ * t)) * hγpow

private lemma abs_log_mul_rpow_le_inv {ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Ioc (0 : ℝ) 1) :
    |Real.log t| * t ^ ε ≤ ε⁻¹ := by
  rw [abs_of_nonpos (Real.log_nonpos ht.1.le ht.2)]
  have hexp : -ε * Real.log t ≤ t ^ (-ε) := by
    calc -ε * Real.log t ≤ -ε * Real.log t + 1 := by linarith
      _ ≤ Real.exp (-ε * Real.log t) := Real.add_one_le_exp _
      _ = t ^ (-ε) := by rw [Real.rpow_def_of_pos ht.1]; congr 1; ring
  have hmul := mul_le_mul_of_nonneg_right hexp (div_nonneg (Real.rpow_nonneg ht.1.le ε) hε.le)
  have hrhs : t ^ (-ε) * (t ^ ε / ε) = ε⁻¹ := by
    rw [mul_div_assoc', ← Real.rpow_add ht.1, neg_add_cancel, Real.rpow_zero, one_div]
  linarith [show -ε * Real.log t * (t ^ ε / ε) = -Real.log t * t ^ ε by field_simp [hε.ne']]

private lemma hasDerivAt_ofReal_cpow_sub_three {t : ℝ} (ht : 0 < t) (x : ℂ) :
    HasDerivAt (fun s : ℂ ↦ (t : ℂ) ^ (s - 3)) ((t : ℂ) ^ (x - 3) * (Real.log t : ℂ)) x := by
  have hd := ((hasDerivAt_id x).sub_const (3 : ℂ)).const_cpow (Or.inl (ofReal_ne_zero.mpr ht.ne'))
  rwa [← Complex.ofReal_log ht.le, mul_one] at hd

private lemma differentiableOn_barnesIntegralIoc (M : ℕ) (γ : ℝ) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - 3) * (barnesRemainder M γ α β t : ℂ))
      {s : ℂ | -(M : ℝ) < s.re} := by
  intro s₀ (hs₀ : -(M : ℝ) < s₀.re)
  obtain ⟨C, hC0, hC⟩ := Real.exists_abs_barnesGeneratingKernel_sub_sum_le γ hα hβ (M + 2)
  let r : ℝ := (s₀.re + (M : ℝ)) / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  let ε : ℝ := r / 2
  have hε : 0 < ε := half_pos hr
  let F : ℂ → ℝ → ℂ := fun s t ↦ (t : ℂ) ^ (s - 3) * (barnesRemainder M γ α β t : ℂ)
  let F' : ℂ → ℝ → ℂ := fun s t ↦
    (t : ℂ) ^ (s - 3) * (Real.log t : ℂ) * (barnesRemainder M γ α β t : ℂ)
  let bound : ℝ → ℝ := fun t ↦ C * ε⁻¹ * t ^ (ε - 1)
  have hmeas_F : ∀ s : ℂ, AEStronglyMeasurable (F s) (volume.restrict (Ioc (0 : ℝ) 1)) := fun s ↦
    ((continuousOn_cpow_of_subset_Ioi Ioc_subset_Ioi_self (s - 3)).mul
      (Complex.continuous_ofReal.comp
        (continuous_barnesRemainder M γ α β)).continuousOn).aestronglyMeasurable measurableSet_Ioc
  have hmeas_F' : AEStronglyMeasurable (F' s₀) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (((continuousOn_cpow_of_subset_Ioi Ioc_subset_Ioi_self (s₀ - 3)).mul
      (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono fun _ ht ↦ ht.1.ne'))).mul
      (Complex.continuous_ofReal.comp
        (continuous_barnesRemainder M γ α β)).continuousOn).aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      ∀ x ∈ Metric.ball s₀ r, ‖F' x t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hx_re : r < x.re + (M : ℝ) := by
      have hdist := (Complex.abs_re_le_norm (x - s₀)).trans_lt hx
      rw [sub_re, abs_lt] at hdist; dsimp only [r] at hdist ⊢; linarith
    have hexp_ge : ε - 1 ≤ x.re + (M : ℝ) - 1 - ε := by dsimp only [ε]; linarith
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, show (x - 3).re = x.re - 3 by simp]
    have ht_split : t ^ (x.re - 3) * t ^ (M + 2) = t ^ ε * t ^ (x.re + (M : ℝ) - 1 - ε) := by
      rw [← Real.rpow_natCast t (M + 2), ← Real.rpow_add ht.1, ← Real.rpow_add ht.1]
      congr 1; push_cast; ring
    have hrem_le : |barnesRemainder M γ α β t| ≤ C * t ^ (M + 2) := by
      rw [barnesRemainder_def]; exact hC t (Ioc_subset_Icc_self ht)
    calc t ^ (x.re - 3) * |Real.log t| * |barnesRemainder M γ α β t|
        ≤ t ^ (x.re - 3) * |Real.log t| * (C * t ^ (M + 2)) :=
          mul_le_mul_of_nonneg_left hrem_le
            (mul_nonneg (Real.rpow_nonneg ht.1.le _) (abs_nonneg _))
      _ = C * (|Real.log t| * t ^ ε) * t ^ (x.re + (M : ℝ) - 1 - ε) := by
          linear_combination C * |Real.log t| * ht_split
      _ ≤ C * ε⁻¹ * t ^ (ε - 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (abs_log_mul_rpow_le_inv hε ht) hC0)
            (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 hexp_ge)
            (Real.rpow_nonneg ht.1.le _) (by positivity)
  have hdom : Integrable bound (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (integrableOn_rpow_Ioc_one (by linarith : -1 < ε - 1)).const_mul (C * ε⁻¹)
  have hdiff : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      ∀ x ∈ Metric.ball s₀ r, HasDerivAt (fun s ↦ F s t) (F' x t) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht x _
    exact (hasDerivAt_ofReal_cpow_sub_three ht.1 x).mul_const _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hr)
    (Filter.Eventually.of_forall hmeas_F) (integrableOn_barnesRemainder_Ioc M hs₀ γ hα hβ)
    hmeas_F' hbound hdom hdiff).2.differentiableAt.differentiableWithinAt

private lemma differentiable_barnesIntegralIoi {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hβ : 0 < β) :
    Differentiable ℂ (fun s : ℂ ↦
      ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s - 3) * ((Real.barnesGeneratingKernel γ α β t : ℝ) : ℂ)) := by
  intro s₀
  let σ₁ : ℝ := max 1 (s₀.re + 2)
  have hσ₁ : 0 < σ₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have h1α : 0 < 1 - Real.exp (-α) := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -α < 0)]
  have h1β : 0 < 1 - Real.exp (-β) := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -β < 0)]
  let K₀ : ℝ := ((1 - Real.exp (-α)) * (1 - Real.exp (-β)))⁻¹
  have hK₀ : 0 ≤ K₀ := inv_nonneg.mpr (mul_pos h1α h1β).le
  let F : ℂ → ℝ → ℂ := fun s t ↦
    (t : ℂ) ^ (s - 3) * ((Real.barnesGeneratingKernel γ α β t : ℝ) : ℂ)
  let F' : ℂ → ℝ → ℂ := fun s t ↦
    (t : ℂ) ^ (s - 3) * (Real.log t : ℂ) * ((Real.barnesGeneratingKernel γ α β t : ℝ) : ℂ)
  let bound : ℝ → ℝ := fun t ↦ K₀ * (t ^ (σ₁ - 1) * Real.exp (-γ * t))
  have hmeas_F : ∀ s : ℂ, AEStronglyMeasurable (F s) (volume.restrict (Ioi (1 : ℝ))) := fun s ↦
    ((continuousOn_cpow_of_subset_Ioi (Ioi_subset_Ioi zero_le_one) (s - 3)).mul
      (Complex.continuous_ofReal.comp
        (Real.continuous_barnesGeneratingKernel γ α β)).continuousOn).aestronglyMeasurable
      measurableSet_Ioi
  have hmeas_F' : AEStronglyMeasurable (F' s₀) (volume.restrict (Ioi (1 : ℝ))) :=
    (((continuousOn_cpow_of_subset_Ioi (Ioi_subset_Ioi zero_le_one) (s₀ - 3)).mul
      (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono fun _ ht ↦ (zero_lt_one.trans ht).ne'))).mul
      (Complex.continuous_ofReal.comp
        (Real.continuous_barnesGeneratingKernel γ α β)).continuousOn).aestronglyMeasurable
      measurableSet_Ioi
  have hbound : ∀ᵐ t ∂volume.restrict (Ioi (1 : ℝ)),
      ∀ x ∈ Metric.ball s₀ 1, ‖F' x t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hx_re : x.re ≤ σ₁ - 1 := by
      have hdist := (Complex.abs_re_le_norm (x - s₀)).trans_lt hx
      rw [sub_re, abs_lt] at hdist; linarith [le_max_right 1 (s₀.re + 2)]
    have hlog_le : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht0).trans (by linarith)
    have hpos := (Real.barnesGeneratingKernel_pos γ hα hβ t).le
    have hle := Real.barnesGeneratingKernel_le_of_one_le γ hα hβ ht.le
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht.le),
      abs_of_nonneg hpos, show (x - 3).re = x.re - 3 by simp]
    have htpow : t ^ (x.re - 3) * t * t ^ 2 = t ^ x.re := by
      rw [show (t ^ 2 : ℝ) = t ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast],
        ← Real.rpow_add_one ht0.ne', ← Real.rpow_add ht0]
      congr 1; push_cast; ring
    calc t ^ (x.re - 3) * Real.log t * Real.barnesGeneratingKernel γ α β t
        ≤ t ^ (x.re - 3) * t * (t ^ 2 * Real.exp (-γ * t) * K₀) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg ht0.le _))
            (by rwa [div_eq_mul_inv] at hle) hpos (mul_nonneg (Real.rpow_nonneg ht0.le _) ht0.le)
      _ = K₀ * (t ^ x.re * Real.exp (-γ * t)) := by
          linear_combination K₀ * Real.exp (-γ * t) * htpow
      _ ≤ K₀ * (t ^ (σ₁ - 1) * Real.exp (-γ * t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le ht.le hx_re) (Real.exp_pos _).le) hK₀
  have hdom : Integrable bound (volume.restrict (Ioi (1 : ℝ))) :=
    ((integrableOn_rpow_mul_exp_neg_mul_Ioi hσ₁ hγ).mono_set
      (Ioi_subset_Ioi zero_le_one)).const_mul K₀
  have hdiff : ∀ᵐ t ∂volume.restrict (Ioi (1 : ℝ)),
      ∀ x ∈ Metric.ball s₀ 1, HasDerivAt (fun s ↦ F s t) (F' x t) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x _
    exact (hasDerivAt_ofReal_cpow_sub_three (zero_lt_one.trans ht) x).mul_const _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ zero_lt_one)
    (Filter.Eventually.of_forall hmeas_F) (integrableOn_barnesZetaAux_Ioi s₀ hγ hα hβ)
    hmeas_F' hbound hdom hdiff).2.differentiableAt

/-- Complex differentiability of `BarnesZeta.barnesZetaAux M` on the punctured half-plane
$\{s \in \mathbb{C} : \mathrm{Re}(s) > -M \land s \neq 1 \land s \neq 2\}$ for
$\gamma, \alpha, \beta > 0$. -/
theorem differentiableOn_barnesZetaAux (M : ℕ) {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hβ : 0 < β) :
    DifferentiableOn ℂ (fun s ↦ barnesZetaAux M s γ α β)
      {s : ℂ | -(M : ℝ) < s.re ∧ s ≠ 1 ∧ s ≠ 2} := by
  let V : Set ℂ := {s : ℂ | -(M : ℝ) < s.re ∧ s ≠ 1 ∧ s ≠ 2}
  have hint_diff : DifferentiableOn ℂ
      (fun s : ℂ ↦ (Complex.Gamma s)⁻¹ *
        ((∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - 3) * (barnesRemainder M γ α β t : ℂ)) +
          ∫ t in Ioi (1 : ℝ),
            (t : ℂ) ^ (s - 3) * ((Real.barnesGeneratingKernel γ α β t : ℝ) : ℂ))) V :=
    Complex.differentiable_one_div_Gamma.differentiableOn.mul
      (((differentiableOn_barnesIntegralIoc M γ hα hβ).mono (s := V) fun _ hs ↦ hs.1).add
        (differentiable_barnesIntegralIoi hγ hα hβ).differentiableOn)
  have hp2 : DifferentiableOn ℂ
      (fun s : ℂ ↦ barnesTaylorCoeff 0 γ α β / (Complex.Gamma s * (s - 2))) V := by
    simp_rw [div_eq_mul_inv, mul_inv, ← mul_assoc]
    exact ((differentiableOn_const _).mul Complex.differentiable_one_div_Gamma.differentiableOn).mul
      ((differentiableOn_id.sub (differentiableOn_const 2)).inv fun _ hs ↦ sub_ne_zero.mpr hs.2.2)
  have hp1 : DifferentiableOn ℂ
      (fun s : ℂ ↦ barnesTaylorCoeff 1 γ α β / (Complex.Gamma s * (s - 1))) V := by
    simp_rw [div_eq_mul_inv, mul_inv, ← mul_assoc]
    exact ((differentiableOn_const _).mul Complex.differentiable_one_div_Gamma.differentiableOn).mul
      ((differentiableOn_id.sub (differentiableOn_const 1)).inv fun _ hs ↦ sub_ne_zero.mpr hs.2.1)
  have hsum : DifferentiableOn ℂ
      (fun s : ℂ ↦ ∑ m ∈ Finset.range M, barnesTaylorCoeff (m + 2) γ α β * barnesResolvedPole m s)
      V := fun s _ ↦ (DifferentiableAt.fun_sum fun m _ ↦
        (differentiableAt_const _).mul
          (differentiable_barnesResolvedPole m s)).differentiableWithinAt
  exact (((hint_diff.add hp2).add hp1).add hsum).congr fun s _ ↦
    barnesZetaAux_eq_barnesRemainder M s γ α β

private lemma isOpen_compl_one_two : IsOpen {s : ℂ | s ≠ 1 ∧ s ≠ 2} := isOpen_ne.inter isOpen_ne

/-- Pointwise complex differentiability of `BarnesZeta.barnesZeta2` at every
$s \in \mathbb{C} \setminus \{1, 2\}$ for all $\gamma, \alpha, \beta \in \mathbb{R}$. -/
theorem differentiableAt_barnesZeta2 {s : ℂ} (hs1 : s ≠ 1) (hs2 : s ≠ 2) (γ α β : ℝ) :
    DifferentiableAt ℂ (fun z : ℂ ↦ barnesZeta2 z γ α β) s := by
  by_cases h : 0 < γ ∧ 0 < α ∧ 0 < β
  · obtain ⟨M, hM⟩ := exists_nat_gt (-s.re)
    let U : Set ℂ := {z : ℂ | -(M : ℝ) < z.re ∧ z ≠ 1 ∧ z ≠ 2}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_one_two
    have hsU : s ∈ U := ⟨neg_lt.mp hM, hs1, hs2⟩
    refine ((differentiableOn_barnesZetaAux M h.1 h.2.1 h.2.2).differentiableAt
      (hU_open.mem_nhds hsU)).congr_of_eventuallyEq ?_
    filter_upwards [hU_open.mem_nhds hsU] with z hz
    exact barnesZeta2_eq_barnesZetaAux M hz.1 h.1 h.2.1 h.2.2
  · rw [show (fun z : ℂ ↦ barnesZeta2 z γ α β) = fun _ : ℂ ↦ 0 from
      funext fun z ↦ barnesZeta2_of_not_pos z h]
    exact differentiableAt_const 0

/-- Global holomorphy of `BarnesZeta.barnesZeta2` on $\mathbb{C} \setminus \{1, 2\}$ for all
$\gamma, \alpha, \beta \in \mathbb{R}$. -/
theorem differentiableOn_barnesZeta2 (γ α β : ℝ) :
    DifferentiableOn ℂ (fun s : ℂ ↦ barnesZeta2 s γ α β) {s : ℂ | s ≠ 1 ∧ s ≠ 2} := by
  exact fun _ hs ↦ (differentiableAt_barnesZeta2 hs.1 hs.2 γ α β).differentiableWithinAt

/-- Complex analyticity of `BarnesZeta.barnesZeta2` on $\mathbb{C} \setminus \{1, 2\}$ for all
$\gamma, \alpha, \beta \in \mathbb{R}$. -/
theorem analyticOnNhd_barnesZeta2 (γ α β : ℝ) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ barnesZeta2 s γ α β) {s : ℂ | s ≠ 1 ∧ s ≠ 2} := by
  exact (differentiableOn_barnesZeta2 γ α β).analyticOnNhd isOpen_compl_one_two

/-- Holomorphic polar subtraction on the open right half-plane: for $\gamma, \alpha, \beta > 0$,
subtracting $c_0 / (\Gamma(s)(s - 2))$ and $c_1 / (\Gamma(s)(s - 1))$ from
`BarnesZeta.barnesZeta2 s γ α β` yields a function that is complex differentiable on all of
$\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\}$ (including across $s = 1$ and $s = 2$). -/
theorem differentiableOn_barnesZeta2_sub_polar {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hβ : 0 < β) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ barnesZeta2 s γ α β -
        barnesTaylorCoeff 0 γ α β / (Complex.Gamma s * (s - 2)) -
        barnesTaylorCoeff 1 γ α β / (Complex.Gamma s * (s - 1)))
      {s : ℂ | 0 < s.re} := by
  have hint : DifferentiableOn ℂ
      (fun s : ℂ ↦ (Complex.Gamma s)⁻¹ *
        ((∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - 3) * (barnesRemainder 0 γ α β t : ℂ)) +
          ∫ t in Ioi (1 : ℝ),
            (t : ℂ) ^ (s - 3) * ((Real.barnesGeneratingKernel γ α β t : ℝ) : ℂ)))
      {s : ℂ | 0 < s.re} :=
    Complex.differentiable_one_div_Gamma.differentiableOn.mul
      (((differentiableOn_barnesIntegralIoc 0 γ hα hβ).mono fun _ hs ↦ by simpa using hs).add
        (differentiable_barnesIntegralIoi hγ hα hβ).differentiableOn)
  refine hint.congr fun s (hs : 0 < s.re) ↦ ?_
  rw [barnesZeta2_eq_barnesZetaAux 0 (by simpa using hs) hγ hα hβ, barnesZetaAux_eq_barnesRemainder]
  simp only [Finset.range_zero, Finset.sum_empty, add_zero]
  ring

private lemma tendsto_sub_mul_of_sub_polar {z₀ p c₁ c₂ : ℂ} {f : ℂ → ℂ} (hp : p ≠ z₀)
    (hcont : ContinuousAt (fun s : ℂ ↦ f s - c₁ / (Complex.Gamma s * (s - z₀)) -
      c₂ / (Complex.Gamma s * (s - p))) z₀) :
    Tendsto (fun s : ℂ ↦ (s - z₀) * f s) (𝓝[≠] z₀) (𝓝 (c₁ * (Complex.Gamma z₀)⁻¹)) := by
  let H : ℂ → ℂ := fun s ↦
    f s - c₁ / (Complex.Gamma s * (s - z₀)) - c₂ / (Complex.Gamma s * (s - p))
  let G : ℂ → ℂ := fun s ↦ (s - z₀) * H s + c₁ * (Complex.Gamma s)⁻¹ +
    (s - z₀) * (c₂ * (Complex.Gamma s)⁻¹ * (s - p)⁻¹)
  have hcΓ : ContinuousAt (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) z₀ :=
    Complex.differentiable_one_div_Gamma.continuous.continuousAt
  have hG : ContinuousAt G z₀ :=
    (((continuousAt_id.sub continuousAt_const).mul hcont).add (continuousAt_const.mul hcΓ)).add
      ((continuousAt_id.sub continuousAt_const).mul ((continuousAt_const.mul hcΓ).mul
        ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hp.symm))))
  rw [show c₁ * (Complex.Gamma z₀)⁻¹ = G z₀ by simp [G]]
  refine (hG.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ z₀)
  dsimp only [G, H]
  rw [div_eq_mul_inv c₁, mul_inv (Complex.Gamma s), div_eq_mul_inv c₂, mul_inv (Complex.Gamma s)]
  have hc : (s - z₀) * (c₁ * ((Complex.Gamma s)⁻¹ * (s - z₀)⁻¹)) = c₁ * (Complex.Gamma s)⁻¹ := by
    rw [show (s - z₀) * (c₁ * ((Complex.Gamma s)⁻¹ * (s - z₀)⁻¹)) =
      ((s - z₀) * (s - z₀)⁻¹) * (c₁ * (Complex.Gamma s)⁻¹) by ring,
      mul_inv_cancel₀ (sub_ne_zero.mpr hs), one_mul]
  linear_combination -hc

/-- Simple pole residue of `BarnesZeta.barnesZeta2` at $s = 2$: for $\gamma, \alpha, \beta > 0$,
`(s - 2) * barnesZeta2 s γ α β` tends to `1 / (α * β)` along `𝓝[≠] 2`. -/
theorem tendsto_mul_barnesZeta2_two {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun s : ℂ ↦ (s - 2) * barnesZeta2 s γ α β) (𝓝[≠] 2) (𝓝 (1 / ((α : ℂ) * (β : ℂ)))) := by
  have h := tendsto_sub_mul_of_sub_polar (z₀ := 2) (p := 1) (by norm_num)
    ((differentiableOn_barnesZeta2_sub_polar hγ hα hβ).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (0 : ℝ) < (2 : ℂ).re))).continuousAt
  simpa [barnesTaylorCoeff_zero] using h

/-- Simple pole residue of `BarnesZeta.barnesZeta2` at $s = 1$: for $\gamma, \alpha, \beta > 0$,
$\lim_{s \to 1,\, s \neq 1} (s - 1)\,\zeta_{B2}(s, \gamma \mid \alpha, \beta) =
(\alpha + \beta - 2\gamma) / (2\alpha\beta)$. -/
theorem tendsto_mul_barnesZeta2_one {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun s : ℂ ↦ (s - 1) * barnesZeta2 s γ α β) (𝓝[≠] 1)
      (𝓝 (((α + β - 2 * γ : ℝ) : ℂ) / (2 * (α : ℂ) * (β : ℂ)))) := by
  have hcont := ((differentiableOn_barnesZeta2_sub_polar hγ hα hβ).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (0 : ℝ) < (1 : ℂ).re))).continuousAt
  have h := tendsto_sub_mul_of_sub_polar (z₀ := 1) (p := 2) (by norm_num)
    (hcont.congr (Filter.Eventually.of_forall fun s ↦ sub_right_comm _ _ _))
  simpa [barnesTaylorCoeff_one] using h

private lemma prod_neg_nat_add_range (k : ℕ) :
    (∏ j ∈ Finset.range k, (-(k : ℂ) + (j : ℂ))) = (-1 : ℂ) ^ k * (k.factorial : ℂ) := by
  have hfac : ∀ n : ℕ, (∏ j ∈ Finset.range n, ((j + 1 : ℕ) : ℂ)) = (n.factorial : ℂ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring
  have hcongr : (∏ j ∈ Finset.range k, (-(k : ℂ) + (j : ℂ))) =
      ∏ j ∈ Finset.range k, ((-1 : ℂ) * ((k - 1 - j + 1 : ℕ) : ℂ)) :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [show k - 1 - j + 1 = k - j by have := Finset.mem_range.mp hj; omega,
        Nat.cast_sub (Finset.mem_range.mp hj).le]; ring
  rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    Finset.prod_range_reflect (fun j ↦ ((j + 1 : ℕ) : ℂ)) k, hfac]

/-- Closed form of `BarnesZeta.barnesZeta2` at nonpositive integers $s = -k$ ($k \in \mathbb{N}$)
for $\gamma, \alpha, \beta > 0$: $\zeta_{B2}(-k, \gamma \mid \alpha, \beta) =
B_{k+2}^{(2)}(\gamma \mid \alpha, \beta) / ((k + 1)(k + 2)\,\alpha\beta)$. -/
theorem barnesZeta2_neg_nat (k : ℕ) {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) :
    barnesZeta2 (-(k : ℂ)) γ α β =
      ((Real.doubleBernoulli (k + 2) γ α β /
        (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * α * β) : ℝ) : ℂ) := by
  have hre : -((k + 1 : ℕ) : ℝ) < (-(k : ℂ)).re := by simp
  rw [barnesZeta2_eq_barnesZetaAux (k + 1) hre hγ hα hβ, barnesZetaAux_def]
  simp only [Complex.Gamma_neg_nat_eq_zero k, inv_zero, zero_mul, div_zero, add_zero, zero_add]
  rw [Finset.sum_range_succ]
  have hsum_zero :
      (∑ m ∈ Finset.range k, barnesTaylorCoeff (m + 2) γ α β * barnesResolvedPole m (-(k : ℂ))) =
        0 := Finset.sum_eq_zero fun m hm ↦ by
    rw [Finset.mem_range] at hm
    rw [barnesResolvedPole_def]
    have hcast : (k : ℂ) = ((k - 1 - m : ℕ) : ℂ) + (m : ℂ) + 1 := by
      exact_mod_cast (by omega : k = k - 1 - m + m + 1)
    rw [show -(k : ℂ) + (m : ℂ) + 1 = -((k - 1 - m : ℕ) : ℂ) by rw [hcast]; ring,
      Complex.Gamma_neg_nat_eq_zero, inv_zero, zero_mul, mul_zero]
  rw [hsum_zero, zero_add, barnesResolvedPole_def, show -(k : ℂ) + (k : ℂ) + 1 = 1 by ring,
    Complex.Gamma_one, inv_one, one_mul, prod_neg_nat_add_range k, barnesTaylorCoeff_def]
  rw [show ((-1 : ℂ) ^ k * (k.factorial : ℂ)) = (((-1 : ℝ) ^ k * (k.factorial : ℝ) : ℝ) : ℂ) by
    push_cast; rfl, ← ofReal_mul]
  congr 1
  have hpow : (-1 : ℝ) ^ (k + 2) * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, show k + 2 + k = 2 * (k + 1) by ring, pow_mul, neg_one_sq, one_pow]
  have hfac : ((k + 2).factorial : ℝ) =
      ((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hk2_ne : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [hfac]
  field_simp [hα.ne', hβ.ne', hk_ne, hk1_ne, hk2_ne]
  linear_combination Real.doubleBernoulli (k + 2) γ α β * hpow

/-- Special value $\zeta_{B2}(-1, \gamma \mid \alpha, \beta) =
B_3^{(2)}(\gamma \mid \alpha, \beta) / (6\alpha\beta)$ for $\gamma, \alpha, \beta > 0$. -/
theorem barnesZeta2_neg_one {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) :
    barnesZeta2 (-1) γ α β = ((Real.doubleBernoulli 3 γ α β / (6 * α * β) : ℝ) : ℂ) := by
  have h := barnesZeta2_neg_nat 1 hγ hα hβ; norm_num at h ⊢; exact h

/-- Polynomial closed form of $\zeta_{B2}(-1, \gamma \mid \alpha, \beta)$ for
$\gamma, \alpha, \beta > 0$: $\zeta_{B2}(-1, \gamma \mid \alpha, \beta) =
(2\gamma - \alpha - \beta)(2\gamma(\gamma - \alpha - \beta) + \alpha\beta) / (24\alpha\beta)$. -/
theorem barnesZeta2_neg_one_closed {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) :
    barnesZeta2 (-1) γ α β =
      (((2 * γ - α - β) * (2 * γ * (γ - α - β) + α * β) / (24 * α * β) : ℝ) : ℂ) := by
  rw [barnesZeta2_neg_one hγ hα hβ, Real.doubleBernoulli_three]; congr 1; ring

/-! ### Connectedness of $\mathbb{C} \setminus \{1, 2\}$, scaling, and sublattice distribution -/

/-- The doubly punctured complex plane $\mathbb{C} \setminus \{1, 2\}$ is connected. -/
theorem isConnected_compl_one_two : IsConnected {s : ℂ | s ≠ 1 ∧ s ≠ 2} := by
  have heq : {s : ℂ | s ≠ 1 ∧ s ≠ 2} = ({1, 2} : Set ℂ)ᶜ := by ext; simp [not_or]
  rw [heq]
  exact ({1, 2} : Set ℂ).toFinite.countable.isConnected_compl_of_one_lt_rank (by simp)

/-- The doubly punctured complex plane $\mathbb{C} \setminus \{1, 2\}$ is preconnected. -/
theorem isPreconnected_compl_one_two : IsPreconnected {s : ℂ | s ≠ 1 ∧ s ≠ 2} :=
  isConnected_compl_one_two.isPreconnected

private lemma hasDerivAt_ofReal_cpow_neg {x : ℝ} (hx : 0 < x) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ (x : ℂ) ^ (-z)) (-(Real.log x : ℂ) * (x : ℂ) ^ (-s)) s := by
  have hd := (hasDerivAt_neg s).const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))
  rw [← Complex.ofReal_log hx.le] at hd
  exact hd.congr_deriv (by ring)

private lemma differentiable_ofReal_cpow_neg_global {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun s : ℂ ↦ (x : ℂ) ^ (-s)) :=
  fun s ↦ (hasDerivAt_ofReal_cpow_neg hx s).differentiableAt

/-- Global scaling homogeneity $\zeta_{B2}(s, c\gamma \mid c\alpha, c\beta) =
c^{-s}\,\zeta_{B2}(s, \gamma \mid \alpha, \beta)$ for $c > 0$, $\gamma, \alpha, \beta > 0$, and
$s \in \mathbb{C} \setminus \{1, 2\}$. -/
theorem barnesZeta2_smul {c : ℝ} (hc : 0 < c) {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hβ : 0 < β) {s : ℂ} (hs1 : s ≠ 1) (hs2 : s ≠ 2) :
    barnesZeta2 s (c * γ) (c * α) (c * β) = (c : ℂ) ^ (-s) * barnesZeta2 s γ α β := by
  let U : Set ℂ := {z : ℂ | z ≠ 1 ∧ z ≠ 2}
  have hf := analyticOnNhd_barnesZeta2 (c * γ) (c * α) (c * β)
  have hg := ((differentiable_ofReal_cpow_neg_global hc).differentiableOn.analyticOnNhd
    isOpen_compl_one_two).mul (analyticOnNhd_barnesZeta2 γ α β)
  have hev : (fun z : ℂ ↦ barnesZeta2 z (c * γ) (c * α) (c * β)) =ᶠ[𝓝 (3 : ℂ)]
      fun z : ℂ ↦ (c : ℂ) ^ (-z) * barnesZeta2 z γ α β := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℝ) < (3 : ℂ).re)] with z (hz : 2 < z.re)
    rw [barnesZeta2_eq_tsum_of_two_lt_re hz (mul_pos hc hγ) (mul_pos hc hα) (mul_pos hc hβ),
      barnesZeta2_eq_tsum_of_two_lt_re hz hγ hα hβ, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    have hp : 0 < γ + (p.1 : ℝ) * α + (p.2 : ℝ) * β := by positivity
    rw [show c * γ + (p.1 : ℝ) * (c * α) + (p.2 : ℝ) * (c * β) =
        c * (γ + (p.1 : ℝ) * α + (p.2 : ℝ) * β) by ring,
      ofReal_mul, mul_cpow_ofReal_nonneg hc.le hp.le, one_div, mul_inv, cpow_neg, one_div]
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_compl_one_two
    (⟨by norm_num, by norm_num⟩ : (3 : ℂ) ∈ U) hev ⟨hs1, hs2⟩

private def modDivProdEquiv {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (ℕ × ℕ) ≃ (Fin b × Fin a) × (ℕ × ℕ) where
  toFun p := ((⟨p.1 % b, Nat.mod_lt p.1 hb⟩, ⟨p.2 % a, Nat.mod_lt p.2 ha⟩), (p.1 / b, p.2 / a))
  invFun q := (b * q.2.1 + q.1.1.1, a * q.2.2 + q.1.2.1)
  left_inv p := Prod.ext (Nat.div_add_mod p.1 b) (Nat.div_add_mod p.2 a)
  right_inv q := by
    rcases q with ⟨⟨⟨j, hj⟩, ⟨k, hk⟩⟩, ⟨M, N⟩⟩
    ext <;> simp [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk,
      Nat.mul_add_div hb, Nat.mul_add_div ha, Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hk]

/-- Global sublattice distribution identity: for positive integers $a, b \ge 1$, real parameters
$\gamma, \alpha, \beta > 0$, and $s \in \mathbb{C} \setminus \{1, 2\}$, partitioning
$(m, n) \in \mathbb{N}^2$ modulo $(b, a)$ decomposes $\zeta_{B2}(s, \gamma \mid \alpha, \beta)$ into
the $ab$ sublattice Barnes zeta functions of periods $(b\alpha, a\beta)$. -/
theorem barnesZeta2_eq_sum_mod {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) {s : ℂ} (hs1 : s ≠ 1) (hs2 : s ≠ 2) :
    barnesZeta2 s γ α β =
      ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range a,
        barnesZeta2 s (γ + (j : ℝ) * α + (k : ℝ) * β) ((b : ℝ) * α) ((a : ℝ) * β) := by
  let U : Set ℂ := {z : ℂ | z ≠ 1 ∧ z ≠ 2}
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hf := analyticOnNhd_barnesZeta2 γ α β
  have hg : AnalyticOnNhd ℂ (fun z : ℂ ↦ ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range a,
      barnesZeta2 z (γ + (j : ℝ) * α + (k : ℝ) * β) ((b : ℝ) * α) ((a : ℝ) * β)) U :=
    DifferentiableOn.analyticOnNhd (fun z hz ↦
      (DifferentiableAt.fun_sum (u := Finset.range b) fun j _ ↦
        DifferentiableAt.fun_sum (u := Finset.range a) fun k _ ↦
          differentiableAt_barnesZeta2 hz.1 hz.2 (γ + (j : ℝ) * α + (k : ℝ) * β)
            ((b : ℝ) * α) ((a : ℝ) * β)).differentiableWithinAt) isOpen_compl_one_two
  have hev : (fun z : ℂ ↦ barnesZeta2 z γ α β) =ᶠ[𝓝 (3 : ℂ)] fun z : ℂ ↦
      ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range a,
        barnesZeta2 z (γ + (j : ℝ) * α + (k : ℝ) * β) ((b : ℝ) * α) ((a : ℝ) * β) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℝ) < (3 : ℂ).re)] with z (hz : 2 < z.re)
    let e := modDivProdEquiv ha hb
    have hsum_e : Summable (fun c : (Fin b × Fin a) × (ℕ × ℕ) ↦
        1 / ((γ + ((e.symm c).1 : ℝ) * α + ((e.symm c).2 : ℝ) * β : ℝ) : ℂ) ^ z) :=
      e.symm.summable_iff.mpr (summable_barnesDirichlet hz hγ hα hβ)
    rw [barnesZeta2_eq_tsum_of_two_lt_re hz hγ hα hβ, ← e.symm.tsum_eq, hsum_e.tsum_prod,
      tsum_fintype, Fintype.sum_prod_type]
    simp only [e, modDivProdEquiv, Equiv.coe_fn_symm_mk]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ ∑ y : Fin a, ∑' c : ℕ × ℕ,
      1 / ((γ + ((b * c.1 + j : ℕ) : ℝ) * α + ((a * c.2 + (y : ℕ) : ℕ) : ℝ) * β : ℝ) : ℂ) ^ z)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∑' c : ℕ × ℕ,
      1 / ((γ + ((b * c.1 + j : ℕ) : ℝ) * α + ((a * c.2 + k : ℕ) : ℝ) * β : ℝ) : ℂ) ^ z)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [barnesZeta2_eq_tsum_of_two_lt_re hz (by positivity) (mul_pos hbR hα) (mul_pos haR hβ)]
    exact tsum_congr fun q ↦ by congr 3; push_cast; ring
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_compl_one_two
    (⟨by norm_num, by norm_num⟩ : (3 : ℂ) ∈ U) hev ⟨hs1, hs2⟩

/-! ### Global integer-period Hurwitz zeta reduction and specializations -/

/-- Global complex differentiability of the shifted Hurwitz zeta function `lerchZeta 0 w` at every
$s \neq 1$ for $w > 0$. -/
theorem differentiableAt_lerchZeta_zero {w : ℝ} (hw : 0 < w) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (lerchZeta 0 w) s := by
  have hw₀ : 0 < w - (Nat.ceil (w - 1) : ℝ) := by
    by_cases hle : w ≤ 1
    · simp [Nat.ceil_eq_zero.mpr (by linarith : w - 1 ≤ 0), hw]
    · push Not at hle; linarith [Nat.ceil_lt_add_one (show 0 ≤ w - 1 by linarith)]
  rw [funext (lerchZeta_of_int (α := 0) ⟨0, by norm_num⟩ hw)]
  exact (HurwitzZeta.differentiableAt_hurwitzZeta _ hs).sub
    (DifferentiableAt.fun_sum fun k _ ↦ differentiable_ofReal_cpow_neg_global (by positivity) s)

/-- Cancellation of the initial-term shift between `lerchZeta 0 w` and `HurwitzZeta.hurwitzZeta`
across the entire interval $w \in (0, 2]$ for the combination
$\phi(0, w; s - 1) + (1 - w)\,\phi(0, w; s)$. -/
theorem lerchZeta_zero_sub_one_add_one_sub_mul_eq_hurwitzZeta {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) 2)
    (s : ℂ) :
    lerchZeta 0 w (s - 1) + ((1 - w : ℝ) : ℂ) * lerchZeta 0 w s =
      HurwitzZeta.hurwitzZeta (w : UnitAddCircle) (s - 1) +
        ((1 - w : ℝ) : ℂ) * HurwitzZeta.hurwitzZeta (w : UnitAddCircle) s := by
  by_cases hw1 : w ≤ 1
  · rw [lerchZeta_zero_eq_hurwitzZeta ⟨hw.1, hw1⟩ (s - 1),
      lerchZeta_zero_eq_hurwitzZeta ⟨hw.1, hw1⟩ s]
  · push Not at hw1
    let w₀ : ℝ := w - 1
    have hw₀ : w₀ ∈ Ioc (0 : ℝ) 1 := ⟨by dsimp only [w₀]; linarith,
      by dsimp only [w₀]; linarith [hw.2]⟩
    have hw_eq : w = w₀ + 1 := by dsimp only [w₀]; ring
    have huac : (w : UnitAddCircle) = (w₀ : UnitAddCircle) := by
      rw [hw_eq, AddCircle.coe_add_period]
    rw [hw_eq, lerchZeta_beta_add_one_of_int (α := 0) ⟨0, by norm_num⟩ hw₀.1 (s - 1),
      lerchZeta_beta_add_one_of_int (α := 0) ⟨0, by norm_num⟩ hw₀.1 s,
      lerchZeta_zero_eq_hurwitzZeta hw₀ (s - 1), lerchZeta_zero_eq_hurwitzZeta hw₀ s,
      ← hw_eq, huac]
    have hpow : (w₀ : ℂ) * (w₀ : ℂ) ^ (-s) = (w₀ : ℂ) ^ (-(s - 1)) := by
      nth_rw 1 [← cpow_one (w₀ : ℂ)]
      rw [← cpow_add _ _ (ofReal_ne_zero.mpr hw₀.1.ne')]; congr 1; ring
    rw [show ((1 - w : ℝ) : ℂ) = -(w₀ : ℂ) by dsimp only [w₀]; push_cast; ring, ← hpow]; ring

private def antidiagSigmaEquiv : (ℕ × ℕ) ≃ Σ ν : ℕ, Fin (ν + 1) where
  toFun q := ⟨q.1 + q.2, ⟨q.1, by omega⟩⟩
  invFun x := (x.2.1, x.1 - x.2.1)
  left_inv q := by ext <;> simp
  right_inv x := by
    rcases x with ⟨ν, ⟨M, hM⟩⟩
    have haux : ∀ (ν' : ℕ) (_ : M + (ν - M) = ν') (h1 : M < M + (ν - M) + 1) (h2 : M < ν' + 1),
        (⟨M + (ν - M), ⟨M, h1⟩⟩ : Σ n : ℕ, Fin (n + 1)) = ⟨ν', ⟨M, h2⟩⟩ := by
      rintro _ rfl _ _; rfl
    exact haux ν (Nat.add_sub_of_le (Nat.lt_succ_iff.mp hM)) _ hM

private lemma tsum_antidiag_cpow {w : ℝ} (hw : 0 < w) {s : ℂ} (hs : 2 < s.re) :
    (∑' q : ℕ × ℕ, 1 / ((((q.1 + q.2 : ℕ) : ℝ) + w : ℝ) : ℂ) ^ s) =
      lerchZeta 0 w (s - 1) + ((1 - w : ℝ) : ℂ) * lerchZeta 0 w s := by
  have hsum_pair : Summable (fun q : ℕ × ℕ ↦ 1 / ((((q.1 + q.2 : ℕ) : ℝ) + w : ℝ) : ℂ) ^ s) := by
    simpa [one_mul, add_assoc, add_comm w] using
      summable_barnesDirichlet hs hw zero_lt_one zero_lt_one
  have hsum_sig : Summable (fun x : (Σ ν : ℕ, Fin (ν + 1)) ↦
      1 / (((((antidiagSigmaEquiv.symm x).1 +
        (antidiagSigmaEquiv.symm x).2 : ℕ) : ℝ) + w : ℝ) : ℂ) ^ s) :=
    antidiagSigmaEquiv.symm.summable_iff.mpr hsum_pair
  rw [← antidiagSigmaEquiv.symm.tsum_eq, hsum_sig.tsum_sigma]
  have hinner : ∀ ν : ℕ,
      (∑' i : Fin (ν + 1),
        1 / (((((antidiagSigmaEquiv.symm ⟨ν, i⟩).1 +
          (antidiagSigmaEquiv.symm ⟨ν, i⟩).2 : ℕ) : ℝ) + w : ℝ) : ℂ) ^ s) =
      1 / (((ν : ℝ) + w : ℝ) : ℂ) ^ (s - 1) +
        ((1 - w : ℝ) : ℂ) * (1 / (((ν : ℝ) + w : ℝ) : ℂ) ^ s) := fun ν ↦ by
    have hconst : ∀ i : Fin (ν + 1),
        (((((antidiagSigmaEquiv.symm ⟨ν, i⟩).1 +
          (antidiagSigmaEquiv.symm ⟨ν, i⟩).2 : ℕ) : ℝ) + w : ℝ) : ℂ) =
        (((ν : ℝ) + w : ℝ) : ℂ) := fun i ↦ by
      simp [antidiagSigmaEquiv, Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.2)]
    simp_rw [hconst, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    set z : ℂ := (((ν : ℝ) + w : ℝ) : ℂ)
    have hz : z ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    have hzpow : z * (1 / z ^ s) = 1 / z ^ (s - 1) := by
      rw [one_div, one_div, ← cpow_neg, ← cpow_neg]
      nth_rw 1 [← cpow_one z]
      rw [← cpow_add _ _ hz]; congr 1; ring
    rw [show ((ν + 1 : ℕ) : ℂ) = z + ((1 - w : ℝ) : ℂ) by dsimp only [z]; push_cast; ring,
      add_mul, hzpow]
  simp_rw [hinner]
  have hs1 : HasSum (fun ν : ℕ ↦ 1 / (((ν : ℝ) + w : ℝ) : ℂ) ^ (s - 1))
      (lerchZeta 0 w (s - 1)) := by
    simpa using hasSum_lerchZeta_of_one_lt_re 0 hw (s := s - 1) (by simp; linarith)
  have hs2 : HasSum (fun ν : ℕ ↦ 1 / (((ν : ℝ) + w : ℝ) : ℂ) ^ s) (lerchZeta 0 w s) := by
    simpa using hasSum_lerchZeta_of_one_lt_re 0 hw (s := s) (by linarith)
  exact (hs1.add (hs2.mul_left ((1 - w : ℝ) : ℂ))).tsum_eq

private lemma hasDerivAt_barnesLerchSum {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {γ : ℝ} (hγ : 0 < γ)
    {s : ℂ} (hs1 : s ≠ 1) (hs2 : s ≠ 2) :
    HasDerivAt
      (fun z : ℂ ↦ (((a * b : ℕ) : ℂ) ^ (-z)) *
        ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range a,
          let w : ℝ := (γ + (j : ℝ) * (a : ℝ) + (k : ℝ) * (b : ℝ)) / ((a * b : ℕ) : ℝ)
          (lerchZeta 0 w (z - 1) + ((1 - w : ℝ) : ℂ) * lerchZeta 0 w z))
      ((-(Real.log ((a * b : ℕ) : ℝ) : ℂ) * (((a * b : ℕ) : ℂ) ^ (-s))) *
          (∑ j ∈ Finset.range b, ∑ k ∈ Finset.range a,
            let w : ℝ := (γ + (j : ℝ) * (a : ℝ) + (k : ℝ) * (b : ℝ)) / ((a * b : ℕ) : ℝ)
            (lerchZeta 0 w (s - 1) + ((1 - w : ℝ) : ℂ) * lerchZeta 0 w s)) +
        (((a * b : ℕ) : ℂ) ^ (-s)) *
          ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range a,
            let w : ℝ := (γ + (j : ℝ) * (a : ℝ) + (k : ℝ) * (b : ℝ)) / ((a * b : ℕ) : ℝ)
            (deriv (lerchZeta 0 w) (s - 1) + ((1 - w : ℝ) : ℂ) * deriv (lerchZeta 0 w) s)) s := by
  have habR : (0 : ℝ) < ((a * b : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos ha hb)
  have hpref : HasDerivAt (fun z : ℂ ↦ (((a * b : ℕ) : ℂ) ^ (-z)))
      (-(Real.log ((a * b : ℕ) : ℝ) : ℂ) * (((a * b : ℕ) : ℂ) ^ (-s))) s := by
    simpa only [ofReal_natCast] using hasDerivAt_ofReal_cpow_neg habR s
  refine hpref.mul (HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun k _ ↦ ?_)
  set w : ℝ := (γ + (j : ℝ) * (a : ℝ) + (k : ℝ) * (b : ℝ)) / ((a * b : ℕ) : ℝ)
  have hw : 0 < w := div_pos (by positivity) habR
  have hs2' : s - 1 ≠ 1 := fun h ↦ hs2 (by linear_combination h)
  exact (((differentiableAt_lerchZeta_zero hw hs2').hasDerivAt.comp s
    ((hasDerivAt_id s).sub_const 1)).congr_deriv (mul_one _)).add
    ((differentiableAt_lerchZeta_zero hw hs1).hasDerivAt.const_mul _)

/-- Global integer-period Hurwitz zeta reduction: for positive integers $a, b \ge 1$, real shift
$\gamma > 0$, and every $s \in \mathbb{C} \setminus \{1, 2\}$, `BarnesZeta.barnesZeta2 s γ a b`
decomposes into a finite sum of $ab$ shifted Hurwitz zeta combinations. -/
theorem barnesZeta2_nat_eq_sum_lerchZeta {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {γ : ℝ} (hγ : 0 < γ) {s : ℂ} (hs1 : s ≠ 1) (hs2 : s ≠ 2) :
    barnesZeta2 s γ (a : ℝ) (b : ℝ) =
      (((a * b : ℕ) : ℂ) ^ (-s)) *
        ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range a,
          let w : ℝ := (γ + (j : ℝ) * (a : ℝ) + (k : ℝ) * (b : ℝ)) / ((a * b : ℕ) : ℝ)
          (lerchZeta 0 w (s - 1) + ((1 - w : ℝ) : ℂ) * lerchZeta 0 w s) := by
  let U : Set ℂ := {z : ℂ | z ≠ 1 ∧ z ≠ 2}
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have habR : (0 : ℝ) < ((a * b : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos ha hb)
  have hf := analyticOnNhd_barnesZeta2 γ (a : ℝ) (b : ℝ)
  have hg : AnalyticOnNhd ℂ (fun z : ℂ ↦ (((a * b : ℕ) : ℂ) ^ (-z)) *
      ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range a,
        let w : ℝ := (γ + (j : ℝ) * (a : ℝ) + (k : ℝ) * (b : ℝ)) / ((a * b : ℕ) : ℝ)
        (lerchZeta 0 w (z - 1) + ((1 - w : ℝ) : ℂ) * lerchZeta 0 w z)) U :=
    DifferentiableOn.analyticOnNhd
      (fun _ hz ↦
        (hasDerivAt_barnesLerchSum ha hb hγ hz.1 hz.2).differentiableAt.differentiableWithinAt)
      isOpen_compl_one_two
  have hev : (fun z : ℂ ↦ barnesZeta2 z γ (a : ℝ) (b : ℝ)) =ᶠ[𝓝 (3 : ℂ)] fun z : ℂ ↦
      (((a * b : ℕ) : ℂ) ^ (-z)) *
        ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range a,
          let w : ℝ := (γ + (j : ℝ) * (a : ℝ) + (k : ℝ) * (b : ℝ)) / ((a * b : ℕ) : ℝ)
          (lerchZeta 0 w (z - 1) + ((1 - w : ℝ) : ℂ) * lerchZeta 0 w z) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℝ) < (3 : ℂ).re)] with z (hz : 2 < z.re)
    have hz1 : z ≠ 1 := fun h ↦ by subst h; norm_num at hz
    have hz2 : z ≠ 2 := fun h ↦ by subst h; norm_num at hz
    rw [barnesZeta2_eq_sum_mod ha hb hγ haR hbR hz1 hz2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set w : ℝ := (γ + (j : ℝ) * (a : ℝ) + (k : ℝ) * (b : ℝ)) / ((a * b : ℕ) : ℝ)
    have hw : 0 < w := div_pos (by positivity) habR
    rw [show γ + (j : ℝ) * (a : ℝ) + (k : ℝ) * (b : ℝ) = ((a * b : ℕ) : ℝ) * w by
        dsimp only [w]; field_simp [habR.ne'],
      show (b : ℝ) * (a : ℝ) = ((a * b : ℕ) : ℝ) * 1 by push_cast; ring,
      show (a : ℝ) * (b : ℝ) = ((a * b : ℕ) : ℝ) * 1 by push_cast; ring,
      barnesZeta2_smul habR hw zero_lt_one zero_lt_one hz1 hz2, ofReal_natCast,
      barnesZeta2_eq_tsum_of_two_lt_re hz hw zero_lt_one zero_lt_one, ← tsum_antidiag_cpow hw hz]
    congr 1; exact tsum_congr fun q ↦ by congr 3; push_cast; ring
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_compl_one_two
    (⟨by norm_num, by norm_num⟩ : (3 : ℂ) ∈ U) hev ⟨hs1, hs2⟩

/-- Complex $s$-derivative of `BarnesZeta.barnesZeta2` for positive integer periods $a, b \ge 1$
and $\gamma > 0$ at any $s \in \mathbb{C} \setminus \{1, 2\}$, expressed in terms of
`BarnesZeta.barnesZeta2` and derivatives of `lerchZeta 0 w`. -/
theorem deriv_barnesZeta2_nat_eq_sum_lerchZeta {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {γ : ℝ} (hγ : 0 < γ) {s : ℂ} (hs1 : s ≠ 1) (hs2 : s ≠ 2) :
    deriv (fun z : ℂ ↦ barnesZeta2 z γ (a : ℝ) (b : ℝ)) s =
      -(Real.log ((a * b : ℕ) : ℝ) : ℂ) * barnesZeta2 s γ (a : ℝ) (b : ℝ) +
        (((a * b : ℕ) : ℂ) ^ (-s)) *
          ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range a,
            let w : ℝ := (γ + (j : ℝ) * (a : ℝ) + (k : ℝ) * (b : ℝ)) / ((a * b : ℕ) : ℝ)
            (deriv (lerchZeta 0 w) (s - 1) + ((1 - w : ℝ) : ℂ) * deriv (lerchZeta 0 w) s) := by
  have hev : (fun z : ℂ ↦ barnesZeta2 z γ (a : ℝ) (b : ℝ)) =ᶠ[𝓝 s] fun z : ℂ ↦
      (((a * b : ℕ) : ℂ) ^ (-z)) *
        ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range a,
          let w : ℝ := (γ + (j : ℝ) * (a : ℝ) + (k : ℝ) * (b : ℝ)) / ((a * b : ℕ) : ℝ)
          (lerchZeta 0 w (z - 1) + ((1 - w : ℝ) : ℂ) * lerchZeta 0 w z) := by
    filter_upwards [isOpen_compl_one_two.mem_nhds ⟨hs1, hs2⟩] with z hz
    exact barnesZeta2_nat_eq_sum_lerchZeta ha hb hγ hz.1 hz.2
  rw [hev.deriv_eq, (hasDerivAt_barnesLerchSum ha hb hγ hs1 hs2).deriv,
    mul_assoc (-(Real.log ((a * b : ℕ) : ℝ) : ℂ)),
    ← barnesZeta2_nat_eq_sum_lerchZeta ha hb hγ hs1 hs2]

/-- Global integer-period decomposition directly into `HurwitzZeta.hurwitzZeta` whenever
$0 < \gamma \le a + b$ (so every residue-class shift $w_{j,k}$ lies in $(0, 2]$). -/
theorem barnesZeta2_nat_eq_sum_hurwitzZeta {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {γ : ℝ} (hγ : 0 < γ) (hγ_le : γ ≤ (a : ℝ) + (b : ℝ)) {s : ℂ} (hs1 : s ≠ 1) (hs2 : s ≠ 2) :
    barnesZeta2 s γ (a : ℝ) (b : ℝ) =
      (((a * b : ℕ) : ℂ) ^ (-s)) *
        ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range a,
          let w : ℝ := (γ + (j : ℝ) * (a : ℝ) + (k : ℝ) * (b : ℝ)) / ((a * b : ℕ) : ℝ)
          (HurwitzZeta.hurwitzZeta (w : UnitAddCircle) (s - 1) +
            ((1 - w : ℝ) : ℂ) * HurwitzZeta.hurwitzZeta (w : UnitAddCircle) s) := by
  rw [barnesZeta2_nat_eq_sum_lerchZeta ha hb hγ hs1 hs2]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hj hk
  have habR : (0 : ℝ) < ((a * b : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos ha hb)
  have hj_le : (j : ℝ) ≤ (b : ℝ) - 1 := by
    linarith [show (j : ℝ) + 1 ≤ (b : ℝ) by exact_mod_cast (hj : j + 1 ≤ b)]
  have hk_le : (k : ℝ) ≤ (a : ℝ) - 1 := by
    linarith [show (k : ℝ) + 1 ≤ (a : ℝ) by exact_mod_cast (hk : k + 1 ≤ a)]
  have haR : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hbR : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  exact lerchZeta_zero_sub_one_add_one_sub_mul_eq_hurwitzZeta
    ⟨div_pos (by positivity) habR, (div_le_iff₀ habR).mpr (by push_cast; nlinarith)⟩ s

/-- Unit-period Riemann zeta specialization $\zeta_{B2}(s, 1 \mid 1, 1) = \zeta(s - 1)$ for every
$s \in \mathbb{C} \setminus \{1, 2\}$. -/
theorem barnesZeta2_one_one_one {s : ℂ} (hs1 : s ≠ 1) (hs2 : s ≠ 2) :
    barnesZeta2 s 1 1 1 = riemannZeta (s - 1) := by
  have h := barnesZeta2_nat_eq_sum_lerchZeta (a := 1) (b := 1) le_rfl le_rfl zero_lt_one hs1 hs2
  norm_num at h; rw [h, lerchZeta_zero_one_eq_riemannZeta]

/-- Derivative of the unit-period Barnes zeta function:
$\left.\frac{d}{dw}\zeta_{B2}(w, 1 \mid 1, 1)\right|_{w=s} = \zeta'(s - 1)$ for all
$s \in \mathbb{C} \setminus \{1, 2\}$. -/
theorem deriv_barnesZeta2_one_one_one {s : ℂ} (hs1 : s ≠ 1) (hs2 : s ≠ 2) :
    deriv (fun w : ℂ ↦ barnesZeta2 w 1 1 1) s = deriv riemannZeta (s - 1) := by
  have hs2' : s - 1 ≠ 1 := fun h ↦ hs2 (by linear_combination h)
  have hev : (fun w : ℂ ↦ barnesZeta2 w 1 1 1) =ᶠ[𝓝 s] fun w : ℂ ↦ riemannZeta (w - 1) := by
    filter_upwards [isOpen_compl_one_two.mem_nhds ⟨hs1, hs2⟩] with w hw
    exact barnesZeta2_one_one_one hw.1 hw.2
  rw [hev.deriv_eq]
  exact (((differentiableAt_riemannZeta hs2').hasDerivAt.comp s
    ((hasDerivAt_id s).sub_const 1)).congr_deriv (mul_one _)).deriv

/-- Period-$2$ parity sum corollary of `barnesZeta2_eq_sum_mod` and `barnesZeta2_smul`: for every
$s \in \mathbb{C} \setminus \{1, 2\}$,
$\zeta_{B2}(s, 1 \mid 2, 2) + \zeta_{B2}(s, 3 \mid 2, 2) = (1 - 2^{1 - s})\,\zeta(s - 1)$. -/
theorem barnesZeta2_one_two_two_add_three_two_two {s : ℂ} (hs1 : s ≠ 1) (hs2 : s ≠ 2) :
    barnesZeta2 s 1 2 2 + barnesZeta2 s 3 2 2 =
      (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta (s - 1) := by
  have hmod := barnesZeta2_eq_sum_mod (a := 2) (b := 2) (by decide) (by decide)
    zero_lt_one zero_lt_one zero_lt_one hs1 hs2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hmod
  norm_num at hmod
  have h222 : barnesZeta2 s 2 2 2 = (2 : ℂ) ^ (-s) * riemannZeta (s - 1) := by
    have hsm := barnesZeta2_smul (c := 2) zero_lt_two zero_lt_one zero_lt_one zero_lt_one hs1 hs2
    norm_num at hsm; rw [hsm, barnesZeta2_one_one_one hs1 hs2]
  have hpow : (2 : ℂ) * (2 : ℂ) ^ (-s) = (2 : ℂ) ^ (1 - s) := by
    nth_rw 1 [← cpow_one (2 : ℂ)]; rw [← cpow_add _ _ two_ne_zero, sub_eq_add_neg]
  rw [barnesZeta2_one_one_one hs1 hs2, h222] at hmod
  linear_combination -hmod - riemannZeta (s - 1) * hpow

end BarnesZeta
