module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AvalancheBootstrap
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.TraceQuantization

/-!
# Proof of Avila's Quantization of Acceleration

This module combines the continued-fraction dichotomy on $\beta(\alpha)$ with the rational-trace
quantization bridge to give a complete proof under standard Lean axioms of Avila's Quantization of
Acceleration
(`Dynamics.avila_quantizationOfAcceleration_proof`):

1. **Shared trace extraction** (`trace_lower_bound_of_double_norm`): converts a pointwise
   lower bound on $\frac{1}{2 q_k} \log \|A_{2 q_k}(p_k/q_k, x + i y)\|$ into a pointwise
   lower bound on $\frac{1}{q_k} \log |T_{p_k, q_k}(x + i y)|$ via the Cayley–Hamilton inequality
   and the uniform upper bound.
2. **Branch A ($\beta(\alpha) > 0$, Liouville subsequence)**: along a subsequence with
   $q_{j_k + 1} \ge e^{c q_{j_k}}$, the telescoping rotation-perturbation bound transfers the
   $\alpha$-norm lower bound directly to $p_{j_k} / q_{j_k}$.
3. **Branch B ($\beta(\alpha) = 0$, subexponential denominators)**: applies
   `Dynamics.avalanche_bootstrap_zero_beta` to obtain the doubled-period lower bound directly.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real Interval Matrix Matrix.Norms.L2Operator

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ

namespace Dynamics

/-! ### 1. Shared Trace Extraction from Doubled-Period Norm Lower Bounds -/

section TraceExtraction

private lemma exists_ge_intervalIntegral {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ x ∈ Icc (0 : ℝ) 1, (∫ t in (0 : ℝ)..1, f t) ≤ f x := by
  obtain ⟨x, hx, hmax⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ hf.continuousOn
  refine ⟨x, hx, ?_⟩
  have hle : (∫ t in (0 : ℝ)..1, f t) ≤ ∫ _ in (0 : ℝ)..1, f x :=
    intervalIntegral.integral_mono_on zero_le_one (hf.intervalIntegrable 0 1)
      intervalIntegrable_const fun t ht ↦ hmax ht
  simpa using hle

private lemma complexIterate_two_mul_rat {δ₀ : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) (p : ℤ) {q : ℕ} (hq : 0 < q)
    {z : ℂ} (hz : z ∈ TransferCocycle.horizontalStrip δ₀) :
    TransferCocycle.complexIterate ((p : ℝ) / (q : ℝ)) A (2 * q) z =
      TransferCocycle.complexIterate ((p : ℝ) / (q : ℝ)) A q z *
        TransferCocycle.complexIterate ((p : ℝ) / (q : ℝ)) A q z := by
  rw [show 2 * q = q + q by ring, TransferCocycle.complexIterate_add]
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have harg : (q : ℂ) * (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) = (p : ℂ) := by
    push_cast
    field_simp [hq_ne]
  rw [harg, periodic_add_int_complexIterate hA q p z hz]

private lemma trace_lower_bound_of_double_norm {δ₀ α : ℝ} {A : ℂ → SL2ℂ}
    (hα : Irrational α) (hA : TransferCocycle.IsAnalyticCocycle δ₀ A)
    {p : ℕ → ℤ} {q : ℕ → ℕ} (hq_pos : ∀ k, 0 < q k) (hq_top : Tendsto q atTop atTop)
    (happrox : Tendsto (fun k ↦ (p k : ℝ) / (q k : ℝ)) atTop (𝓝 α))
    {y : ℝ} (hy : y ∈ Ioo (-δ₀) δ₀)
    (hL_pos : 0 < TransferCocycle.complexifiedLyapunov α A y)
    (hdouble : ∀ η' > 0, ∀ᶠ k in atTop, ∃ x : ℝ,
      TransferCocycle.complexifiedLyapunov α A y - η' ≤
        ((2 * q k : ℕ) : ℝ)⁻¹ *
          Real.log ‖(TransferCocycle.complexIterate ((p k : ℝ) / (q k : ℝ)) A (2 * q k)
            ((x : ℂ) + (y : ℂ) * I) : Mat2ℂ)‖)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∃ x : ℝ,
      TransferCocycle.complexifiedLyapunov α A y - η ≤
        (q k : ℝ)⁻¹ *
          Real.log ‖rationalTrace A (p k) (q k) ((x : ℂ) + (y : ℂ) * I)‖ := by
  set L : ℝ := TransferCocycle.complexifiedLyapunov α A y
  set η' : ℝ := min (η / 4) (L / 4)
  have hη'_pos : 0 < η' := lt_min (by positivity) (by positivity)
  have hη'_le_η : η' ≤ η / 4 := min_le_left _ _
  have hη'_le_L : η' ≤ L / 4 := min_le_right _ _
  obtain ⟨N₁, _, Δ₁, hΔ₁_pos, _, _, hupper, _⟩ :=
    uniform_upper_bound_cocycle hα (hA.continuous_complexifiedSlice hy)
      (hA.periodic_complexifiedSlice hy) hη'_pos
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max (Real.log 2 / η') (Real.log 2 / L))
  have hev_close : ∀ᶠ k in atTop, |(p k : ℝ) / (q k : ℝ) - α| < Δ₁ := by
    filter_upwards [happrox.eventually (Metric.ball_mem_nhds α hΔ₁_pos)] with k hk
    simpa only [Metric.mem_ball, Real.dist_eq] using hk
  have hev_large : ∀ᶠ k in atTop, max N₁ N₂ ≤ q k :=
    hq_top.eventually (Filter.eventually_ge_atTop (max N₁ N₂))
  filter_upwards [hev_close, hev_large, hdouble η' hη'_pos] with k hk_close hk_large ⟨x, hx⟩
  refine ⟨x, ?_⟩
  have hqk_pos : (0 : ℝ) < (q k : ℝ) := Nat.cast_pos.mpr (hq_pos k)
  have h2qk_pos : (0 : ℝ) < ((2 * q k : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos two_pos (hq_pos k))
  set M : SL2ℂ :=
    TransferCocycle.complexIterate ((p k : ℝ) / (q k : ℝ)) A (q k) ((x : ℂ) + (y : ℂ) * I)
  have hM2_eq :
      TransferCocycle.complexIterate ((p k : ℝ) / (q k : ℝ)) A (2 * q k)
        ((x : ℂ) + (y : ℂ) * I) = M * M :=
    complexIterate_two_mul_rat hA (p k) (hq_pos k)
      (TransferCocycle.slice_mem_horizontalStrip hy x)
  rw [hM2_eq] at hx
  have hlog_M2 : 2 * (q k : ℝ) * (L - η') ≤ Real.log ‖((M * M : SL2ℂ) : Mat2ℂ)‖ := by
    have hmul := mul_le_mul_of_nonneg_left hx h2qk_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ h2qk_pos.ne', one_mul] at hmul
    push_cast at hmul
    linarith
  have hM2_pos : 0 < ‖((M * M : SL2ℂ) : Mat2ℂ)‖ :=
    lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
  have hM2_ge : Real.exp (2 * (q k : ℝ) * (L - η')) ≤ ‖((M * M : SL2ℂ) : Mat2ℂ)‖ := by
    have hexp := Real.exp_le_exp.mpr hlog_M2
    rwa [Real.exp_log hM2_pos] at hexp
  have hqk_gt_log2L : Real.log 2 / L < (q k : ℝ) :=
    (le_max_right _ _).trans_lt
      (hN₂.trans_le (by exact_mod_cast (le_max_right N₁ N₂).trans hk_large))
  have hqk_gt_log2η : Real.log 2 / η' < (q k : ℝ) :=
    (le_max_left _ _).trans_lt
      (hN₂.trans_le (by exact_mod_cast (le_max_right N₁ N₂).trans hk_large))
  have hM2_ge2 : (2 : ℝ) ≤ ‖((M * M : SL2ℂ) : Mat2ℂ)‖ := by
    have h1 : Real.log 2 ≤ 2 * (q k : ℝ) * (L - η') := by
      have hmul := (div_lt_iff₀ hL_pos).mp hqk_gt_log2L
      nlinarith [hη'_le_L, hqk_pos]
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (2 * (q k : ℝ) * (L - η')) := Real.exp_le_exp.mpr h1
      _ ≤ ‖((M * M : SL2ℂ) : Mat2ℂ)‖ := hM2_ge
  have hM_upper : ‖(M : Mat2ℂ)‖ ≤ Real.exp ((q k : ℝ) * (L + η')) := by
    have h1 := hupper ((p k : ℝ) / (q k : ℝ)) hk_close (q k)
      ((le_max_left N₁ N₂).trans hk_large) x
    have hrew : TransferCocycle.qpIterate ((p k : ℝ) / (q k : ℝ))
        (TransferCocycle.complexifiedSlice A y) ((q k : ℕ) : ℤ) x = M :=
      TransferCocycle.qpIterate_complexifiedSlice_natCast _ _ _ _ _
    rw [hrew] at h1
    have hlog : Real.log ‖(M : Mat2ℂ)‖ ≤ (q k : ℝ) * (L + η') := by
      have hmul := mul_le_mul_of_nonneg_left h1 hqk_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hqk_pos.ne', one_mul] at hmul
    have hM_pos : 0 < ‖(M : Mat2ℂ)‖ :=
      lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
    have hexp := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log hM_pos] at hexp
  have hM_pos : 0 < ‖(M : Mat2ℂ)‖ :=
    lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
  have htr_ge : (1 / 2 : ℝ) * Real.exp ((q k : ℝ) * (L - 3 * η')) ≤
      ‖rationalTrace A (p k) (q k) ((x : ℂ) + (y : ℂ) * I)‖ := by
    have hch :
        (‖((M * M : SL2ℂ) : Mat2ℂ)‖ - 1) / ‖(M : Mat2ℂ)‖ ≤ ‖(M : Mat2ℂ).trace‖ :=
      norm_trace_ge_of_sl2 M
    have htr_eq :
        rationalTrace A (p k) (q k) ((x : ℂ) + (y : ℂ) * I) = (M : Mat2ℂ).trace := rfl
    rw [htr_eq]
    have hnum : (1 / 2 : ℝ) * Real.exp (2 * (q k : ℝ) * (L - η')) ≤
        ‖((M * M : SL2ℂ) : Mat2ℂ)‖ - 1 := by linarith
    have hfrac : (1 / 2 : ℝ) * Real.exp (2 * (q k : ℝ) * (L - η')) /
        Real.exp ((q k : ℝ) * (L + η')) ≤
        (‖((M * M : SL2ℂ) : Mat2ℂ)‖ - 1) / ‖(M : Mat2ℂ)‖ :=
      div_le_div₀ (by linarith [hM2_ge2]) hnum hM_pos hM_upper
    have hexp_simp : (1 / 2 : ℝ) * Real.exp (2 * (q k : ℝ) * (L - η')) /
        Real.exp ((q k : ℝ) * (L + η')) =
        (1 / 2 : ℝ) * Real.exp ((q k : ℝ) * (L - 3 * η')) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2; ring
    rw [hexp_simp] at hfrac
    exact hfrac.trans hch
  have hlog_tr : (q k : ℝ) * (L - 3 * η') - Real.log 2 ≤
      Real.log ‖rationalTrace A (p k) (q k) ((x : ℂ) + (y : ℂ) * I)‖ := by
    have hlog := Real.log_le_log (by positivity) htr_ge
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
      one_div, Real.log_inv] at hlog
    linarith
  have hlog2_le : Real.log 2 / (q k : ℝ) ≤ η' := by
    rw [div_le_iff₀ hqk_pos]
    have hmul := (div_lt_iff₀ hη'_pos).mp hqk_gt_log2η
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hlog_tr (inv_nonneg.mpr hqk_pos.le)
  have hrew : (q k : ℝ)⁻¹ * ((q k : ℝ) * (L - 3 * η') - Real.log 2) =
      L - 3 * η' - Real.log 2 / (q k : ℝ) := by
    field_simp [hqk_pos.ne']
  rw [hrew] at hdiv
  linarith

end TraceExtraction

/-! ### 2. Branch A (Positive Beta / Liouville Subsequence) -/

section PositiveBetaBranch

private lemma exp_inv_le_four_div_sq_aux {t : ℝ} (ht : 0 < t) :
    (Real.exp t)⁻¹ ≤ 4 / t ^ 2 := by
  have h1 : t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
  have h2 : (t / 2) ^ 2 ≤ Real.exp t := by
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rw [← Real.exp_nat_mul] at hsq
    rwa [show ((2 : ℕ) : ℝ) * (t / 2) = t by push_cast; ring] at hsq
  rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos t) (by positivity)]
  nlinarith only [h2]

private lemma avila_quantization_pos_beta {δ₀ α : ℝ} {A : ℂ → SL2ℂ}
    (hα : Irrational α) (hA : TransferCocycle.IsAnalyticCocycle δ₀ A)
    {ε : ℝ} (hε : ε ∈ Ioo (-δ₀) δ₀)
    {p : ℕ → ℤ} {q : ℕ → ℕ}
    (hq_pos : ∀ j, 0 < q j) (hcop : ∀ j, Nat.Coprime (p j).natAbs (q j))
    (happrox_cf : ∀ j, |α - (p j : ℝ) / (q j : ℝ)| ≤ 1 / ((q j : ℝ) * (q (j + 1) : ℝ)))
    (hq_top : Tendsto q atTop atTop)
    (happrox : Tendsto (fun j ↦ (p j : ℝ) / (q j : ℝ)) atTop (𝓝 α))
    (hβ : ∃ c > 0, ∀ N : ℕ, ∃ j ≥ N, Real.exp (c * (q j : ℝ)) ≤ (q (j + 1) : ℝ)) :
    ∃ k : ℤ, TransferCocycle.acceleration α A ε = (k : ℝ) := by
  obtain ⟨c, hc_pos, hinf⟩ := hβ
  let next : ℕ → ℕ := fun N ↦ Classical.choose (hinf N)
  have hnext_ge : ∀ N, N ≤ next N := fun N ↦ (Classical.choose_spec (hinf N)).1
  have hnext_exp : ∀ N, Real.exp (c * (q (next N) : ℝ)) ≤ (q (next N + 1) : ℝ) :=
    fun N ↦ (Classical.choose_spec (hinf N)).2
  let φ : ℕ → ℕ := Nat.rec (next 0) fun _ prev ↦ next (prev + 1)
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hnext_ge (φ k + 1))
  have hφ_exp : ∀ k, Real.exp (c * (q (φ k) : ℝ)) ≤ (q (φ k + 1) : ℝ) := fun k ↦ by
    cases k with
    | zero => exact hnext_exp 0
    | succ r => exact hnext_exp (φ r + 1)
  let p' : ℕ → ℤ := fun k ↦ p (φ k)
  let q' : ℕ → ℕ := fun k ↦ q (φ k)
  have hq'_pos : ∀ k, 0 < q' k := fun k ↦ hq_pos (φ k)
  have hcop' : ∀ k, Nat.Coprime (p' k).natAbs (q' k) := fun k ↦ hcop (φ k)
  have hq'_top : Tendsto q' atTop atTop := hq_top.comp hφ_strict.tendsto_atTop
  have happrox' : Tendsto (fun k ↦ (p' k : ℝ) / (q' k : ℝ)) atTop (𝓝 α) :=
    happrox.comp hφ_strict.tendsto_atTop
  have hdist_exp : ∀ k, |α - (p' k : ℝ) / (q' k : ℝ)| ≤
      1 / ((q' k : ℝ) * Real.exp (c * (q' k : ℝ))) := fun k ↦ by
    have hq_posR : (0 : ℝ) < (q' k : ℝ) := Nat.cast_pos.mpr (hq'_pos k)
    refine (happrox_cf (φ k)).trans ?_
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (hφ_exp k) hq_posR.le)
  set δ₁ : ℝ := (|ε| + δ₀) / 2
  have hε_abs : |ε| < δ₀ := abs_lt.mpr hε
  have hδ₁_pos : 0 < δ₁ := by dsimp only [δ₁]; linarith [abs_nonneg ε]
  have hδ₁_lt : δ₁ < δ₀ := by dsimp only [δ₁]; linarith
  have hε₁ : ε ∈ Ioo (-δ₁) δ₁ := abs_lt.mp (by dsimp only [δ₁]; linarith)
  have hA₁ : TransferCocycle.IsAnalyticCocycle δ₁ A :=
    isAnalyticCocycle_mono hδ₁_pos hδ₁_lt.le hA
  obtain ⟨_, _, C_Lip, hLip_pos, _, hA_lip⟩ :=
    cocycle_uniform_strip_bound hA hδ₁_pos hδ₁_lt
  refine quantizationOfAcceleration_of_trace_lower_bound hA₁ hε₁ hq'_pos hcop' hq'_top happrox'
    fun y hy hL_pos η hη ↦ ?_
  have hy₀ : y ∈ Ioo (-δ₀) δ₀ := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine trace_lower_bound_of_double_norm hα hA₁ hq'_pos hq'_top happrox' hy hL_pos ?_ hη
  intro η' hη'
  set L : ℝ := TransferCocycle.complexifiedLyapunov α A y
  set γ : ℝ := min (η' / 2) (min (c / 8) (L / 4))
  have hγ_pos : 0 < γ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hγ_le_η' : γ ≤ η' / 2 := min_le_left _ _
  have hγ_le_c : γ ≤ c / 8 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨_, _, Δ₁, hΔ₁_pos, C₁, hC₁_ge1, _, hbound_all⟩ :=
    uniform_upper_bound_cocycle hα (hA.continuous_complexifiedSlice hy₀)
      (hA.periodic_complexifiedSlice hy₀) hγ_pos
  have htend_L := TransferCocycle.tendsto_qpLyapunov α
    (hA.continuous_complexifiedSlice hy₀) (hA.periodic_complexifiedSlice hy₀)
  obtain ⟨N_lim, hN_lim⟩ := (Metric.tendsto_atTop.mp htend_L) γ hγ_pos
  obtain ⟨N_err, hN_err⟩ :=
    exists_nat_gt (max (128 * C₁ ^ 2 * C_Lip / c ^ 2) (Real.log 2 / (2 * γ)))
  have hev_close : ∀ᶠ k in atTop, |(p' k : ℝ) / (q' k : ℝ) - α| < Δ₁ := by
    filter_upwards [happrox'.eventually (Metric.ball_mem_nhds α hΔ₁_pos)] with k hk
    simpa only [Metric.mem_ball, Real.dist_eq] using hk
  have hev_large : ∀ᶠ k in atTop, max N_lim N_err ≤ q' k :=
    hq'_top.eventually (Filter.eventually_ge_atTop (max N_lim N_err))
  filter_upwards [hev_close, hev_large] with k hk_close hk_large
  have hqk_pos : (0 : ℝ) < (q' k : ℝ) := Nat.cast_pos.mpr (hq'_pos k)
  have h2qk_pos : (0 : ℝ) < ((2 * q' k : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos two_pos (hq'_pos k))
  let f : ℝ → ℝ := fun t ↦
    ((2 * q' k : ℕ) : ℝ)⁻¹ *
      Real.log ‖(TransferCocycle.qpIterate α
        (TransferCocycle.complexifiedSlice A y) ((2 * q' k : ℕ) : ℤ) t : Mat2ℂ)‖
  have hf_cont : Continuous f :=
    continuous_const.mul (TransferCocycle.continuous_log_norm_qpIterate α
      (hA.continuous_complexifiedSlice hy₀) (2 * q' k))
  obtain ⟨x, _, hx_ge⟩ := exists_ge_intervalIntegral hf_cont
  have havg_ge : L - γ ≤ ∫ t in (0 : ℝ)..1, f t := by
    have hdist := hN_lim (2 * q' k) (by
      have := (le_max_left N_lim N_err).trans hk_large; omega)
    rw [Real.dist_eq, abs_lt] at hdist
    have hrew : (∫ t in (0 : ℝ)..1, f t) =
        (∫ t in (0 : ℝ)..1,
          Real.log ‖(TransferCocycle.qpIterate α
            (TransferCocycle.complexifiedSlice A y) ((2 * q' k : ℕ) : ℤ) t : Mat2ℂ)‖) /
          ((2 * q' k : ℕ) : ℝ) := by
      dsimp only [f]
      rw [intervalIntegral.integral_const_mul, ← div_eq_inv_mul]
    have h1 : -γ < (∫ t in (0 : ℝ)..1, f t) - L := by
      rw [hrew]; exact hdist.1
    linarith
  have hnorm_α : Real.exp (((2 * q' k : ℕ) : ℝ) * (L - γ)) ≤
      ‖(TransferCocycle.qpIterate α (TransferCocycle.complexifiedSlice A y)
        ((2 * q' k : ℕ) : ℤ) x : Mat2ℂ)‖ := by
    have hlog : ((2 * q' k : ℕ) : ℝ) * (L - γ) ≤
        Real.log ‖(TransferCocycle.qpIterate α (TransferCocycle.complexifiedSlice A y)
          ((2 * q' k : ℕ) : ℤ) x : Mat2ℂ)‖ := by
      have hmul := mul_le_mul_of_nonneg_left (havg_ge.trans hx_ge) h2qk_pos.le
      dsimp only [f] at hmul
      rwa [← mul_assoc, mul_inv_cancel₀ h2qk_pos.ne', one_mul] at hmul
    have hpos : 0 < ‖(TransferCocycle.qpIterate α (TransferCocycle.complexifiedSlice A y)
        ((2 * q' k : ℕ) : ℤ) x : Mat2ℂ)‖ :=
      lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
    have hexp := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log hpos] at hexp
  have hdiff := cocycle_lipschitz_in_rot (B := TransferCocycle.complexifiedSlice A y)
    (α := α) (β := (p' k : ℝ) / (q' k : ℝ)) (C := C₁) (μ := L + γ) (C_Lip := C_Lip)
    (by linarith) (by positivity) hLip_pos.le (hA_lip y hy)
    (hbound_all α (by simpa using hΔ₁_pos))
    (hbound_all ((p' k : ℝ) / (q' k : ℝ)) hk_close) (2 * q' k) x
  have hdiff_small :
      ‖(TransferCocycle.qpIterate ((p' k : ℝ) / (q' k : ℝ))
            (TransferCocycle.complexifiedSlice A y) ((2 * q' k : ℕ) : ℤ) x : Mat2ℂ) -
          (TransferCocycle.qpIterate α
            (TransferCocycle.complexifiedSlice A y) ((2 * q' k : ℕ) : ℤ) x : Mat2ℂ)‖ ≤
        (1 / 2 : ℝ) * Real.exp (((2 * q' k : ℕ) : ℝ) * (L - γ)) := by
    have hbeta_dist : |(p' k : ℝ) / (q' k : ℝ) - α| ≤
        1 / ((q' k : ℝ) * Real.exp (c * (q' k : ℝ))) := by
      rw [abs_sub_comm]; exact hdist_exp k
    have h1 := hdiff.trans (mul_le_mul_of_nonneg_left hbeta_dist (by positivity))
    have hexp_split :
        ((2 * q' k : ℕ) : ℝ) ^ 2 * C₁ ^ 2 * C_Lip *
          Real.exp (((2 * q' k : ℕ) : ℝ) * (L + γ)) *
          (1 / ((q' k : ℝ) * Real.exp (c * (q' k : ℝ)))) =
        (4 * (q' k : ℝ) * C₁ ^ 2 * C_Lip *
          (Real.exp ((c - 4 * γ) * (q' k : ℝ)))⁻¹) *
          Real.exp (((2 * q' k : ℕ) : ℝ) * (L - γ)) := by
      push_cast
      have hexp_eq : Real.exp (2 * (q' k : ℝ) * (L + γ)) =
          Real.exp (2 * (q' k : ℝ) * (L - γ)) * Real.exp (4 * γ * (q' k : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp_c : Real.exp (c * (q' k : ℝ)) =
          Real.exp ((c - 4 * γ) * (q' k : ℝ)) * Real.exp (4 * γ * (q' k : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_eq, hexp_c]
      have hne1 : Real.exp (4 * γ * (q' k : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
      have hne2 : Real.exp ((c - 4 * γ) * (q' k : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hqk_pos.ne', hne1, hne2]
      ring
    rw [hexp_split] at h1
    have hcoeff_le : 4 * (q' k : ℝ) * C₁ ^ 2 * C_Lip *
        (Real.exp ((c - 4 * γ) * (q' k : ℝ)))⁻¹ ≤ 1 / 2 := by
      have hhalf : (c / 2) * (q' k : ℝ) ≤ (c - 4 * γ) * (q' k : ℝ) := by
        nlinarith [hγ_le_c, hqk_pos]
      have hinv1 : (Real.exp ((c - 4 * γ) * (q' k : ℝ)))⁻¹ ≤
          (Real.exp ((c / 2) * (q' k : ℝ)))⁻¹ :=
        inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hhalf)
      have hinv2 := exp_inv_le_four_div_sq_aux (by positivity : 0 < (c / 2) * (q' k : ℝ))
      have hinv := hinv1.trans hinv2
      have hqk_gt : 128 * C₁ ^ 2 * C_Lip / c ^ 2 < (q' k : ℝ) :=
        (le_max_left _ _).trans_lt
          (hN_err.trans_le (by exact_mod_cast (le_max_right N_lim N_err).trans hk_large))
      calc 4 * (q' k : ℝ) * C₁ ^ 2 * C_Lip * (Real.exp ((c - 4 * γ) * (q' k : ℝ)))⁻¹
          ≤ 4 * (q' k : ℝ) * C₁ ^ 2 * C_Lip * (4 / ((c / 2) * (q' k : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (64 * C₁ ^ 2 * C_Lip / c ^ 2) / (q' k : ℝ) := by
            field_simp [hc_pos.ne', hqk_pos.ne']; ring
        _ ≤ 1 / 2 := by
            rw [div_le_iff₀ hqk_pos]
            have hhalf_eq : 64 * C₁ ^ 2 * C_Lip / c ^ 2 =
                (1 / 2) * (128 * C₁ ^ 2 * C_Lip / c ^ 2) := by ring
            linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hcoeff_le (Real.exp_pos _).le)
  have hnorm_β : (1 / 2 : ℝ) * Real.exp (((2 * q' k : ℕ) : ℝ) * (L - γ)) ≤
      ‖(TransferCocycle.complexIterate ((p' k : ℝ) / (q' k : ℝ)) A (2 * q' k)
        ((x : ℂ) + (y : ℂ) * I) : Mat2ℂ)‖ := by
    rw [← TransferCocycle.qpIterate_complexifiedSlice_natCast]
    have hrev := norm_sub_norm_le
      (TransferCocycle.qpIterate α (TransferCocycle.complexifiedSlice A y)
        ((2 * q' k : ℕ) : ℤ) x : Mat2ℂ)
      (TransferCocycle.qpIterate ((p' k : ℝ) / (q' k : ℝ))
        (TransferCocycle.complexifiedSlice A y) ((2 * q' k : ℕ) : ℤ) x : Mat2ℂ)
    rw [norm_sub_rev] at hrev
    linarith [hnorm_α, hdiff_small, hrev]
  refine ⟨x, ?_⟩
  have hlog_β : ((2 * q' k : ℕ) : ℝ) * (L - γ) - Real.log 2 ≤
      Real.log ‖(TransferCocycle.complexIterate ((p' k : ℝ) / (q' k : ℝ)) A (2 * q' k)
        ((x : ℂ) + (y : ℂ) * I) : Mat2ℂ)‖ := by
    have hlog := Real.log_le_log (by positivity) hnorm_β
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
      one_div, Real.log_inv] at hlog
    linarith
  have hlog2_le : Real.log 2 / ((2 * q' k : ℕ) : ℝ) ≤ γ := by
    have hqk_gt : Real.log 2 / (2 * γ) < (q' k : ℝ) :=
      (le_max_right _ _).trans_lt
        (hN_err.trans_le (by exact_mod_cast (le_max_right N_lim N_err).trans hk_large))
    rw [div_le_iff₀ h2qk_pos]
    have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * γ)).mp hqk_gt
    push_cast
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hlog_β (inv_nonneg.mpr h2qk_pos.le)
  have hrew : ((2 * q' k : ℕ) : ℝ)⁻¹ * (((2 * q' k : ℕ) : ℝ) * (L - γ) - Real.log 2) =
      L - γ - Real.log 2 / ((2 * q' k : ℕ) : ℝ) := by
    field_simp [h2qk_pos.ne']
  rw [hrew] at hdiv
  linarith

end PositiveBetaBranch

/-! ### 3. Branch B (Zero Beta) and Main Proof -/

section MainTheorem

private lemma avila_quantization_zero_beta {δ₀ α : ℝ} {A : ℂ → SL2ℂ}
    (hα : Irrational α) (hA : TransferCocycle.IsAnalyticCocycle δ₀ A)
    {ε : ℝ} (hε : ε ∈ Ioo (-δ₀) δ₀)
    {p : ℕ → ℤ} {q : ℕ → ℕ}
    (hq_pos : ∀ j, 0 < q j) (hq_strict : StrictMono q)
    (hcop : ∀ j, Nat.Coprime (p j).natAbs (q j))
    (happrox_cf : ∀ j, |α - (p j : ℝ) / (q j : ℝ)| ≤ 1 / ((q j : ℝ) * (q (j + 1) : ℝ)))
    (hq_top : Tendsto q atTop atTop)
    (happrox : Tendsto (fun j ↦ (p j : ℝ) / (q j : ℝ)) atTop (𝓝 α))
    (hbeta0 : ∀ c > 0, ∀ᶠ j in atTop, (q (j + 1) : ℝ) < Real.exp (c * (q j : ℝ))) :
    ∃ k : ℤ, TransferCocycle.acceleration α A ε = (k : ℝ) := by
  refine quantizationOfAcceleration_of_trace_lower_bound hA hε hq_pos hcop hq_top happrox
    fun y hy hL_pos η hη ↦ ?_
  refine trace_lower_bound_of_double_norm hα hA hq_pos hq_top happrox hy hL_pos ?_ hη
  intro η' hη'
  have hboot := avalanche_bootstrap_zero_beta hα hA hq_pos hq_strict hcop hq_top happrox
    happrox_cf hbeta0 hy hL_pos hη'
  filter_upwards [hboot] with j hj
  let f : ℝ → ℝ := fun t ↦
    ((2 * q j : ℕ) : ℝ)⁻¹ *
      Real.log ‖(TransferCocycle.complexIterate ((p j : ℝ) / (q j : ℝ))
        (shiftCocycle A y) (2 * q j) (t : ℂ) : Mat2ℂ)‖
  have hf_cont : Continuous f := by
    dsimp only [f]
    have hrew : (fun t : ℝ ↦
        Real.log ‖(TransferCocycle.complexIterate ((p j : ℝ) / (q j : ℝ))
          (shiftCocycle A y) (2 * q j) (t : ℂ) : Mat2ℂ)‖) =
        fun t : ℝ ↦
          Real.log ‖(TransferCocycle.qpIterate ((p j : ℝ) / (q j : ℝ))
            (TransferCocycle.complexifiedSlice A y) ((2 * q j : ℕ) : ℤ) t : Mat2ℂ)‖ := by
      ext t
      rw [complexIterate_shiftCocycle, TransferCocycle.qpIterate_complexifiedSlice_natCast]
    refine continuous_const.mul ?_
    rw [hrew]
    exact TransferCocycle.continuous_log_norm_qpIterate _
      (hA.continuous_complexifiedSlice hy) (2 * q j)
  obtain ⟨x, _, hx⟩ := exists_ge_intervalIntegral hf_cont
  refine ⟨x, ?_⟩
  have hge := hj.trans hx
  dsimp only [f] at hge
  rwa [complexIterate_shiftCocycle] at hge

/-- Complete proof under standard Lean axioms of Avila's Quantization of Acceleration. -/
theorem avila_quantizationOfAcceleration_proof {δ₀ α : ℝ} {A : ℂ → SL2ℂ}
    (hα : Irrational α) (hA : TransferCocycle.IsAnalyticCocycle δ₀ A)
    {ε : ℝ} (hε : ε ∈ Ioo (-δ₀) δ₀) :
    ∃ k : ℤ, TransferCocycle.acceleration α A ε = (k : ℝ) := by
  obtain ⟨p, q, hq_pos, hq_strict, hcop, happrox_cf, hq_top, happrox⟩ :=
    exists_convergents_of_irrational hα
  by_cases hβ :
      ∃ c > 0, ∀ N : ℕ, ∃ j ≥ N, Real.exp (c * (q j : ℝ)) ≤ (q (j + 1) : ℝ)
  · exact avila_quantization_pos_beta hα hA hε hq_pos hcop happrox_cf hq_top happrox hβ
  · push Not at hβ
    have hbeta0 : ∀ c > 0, ∀ᶠ j in atTop, (q (j + 1) : ℝ) < Real.exp (c * (q j : ℝ)) := by
      intro c hc
      obtain ⟨N, hN⟩ := hβ c hc
      exact Filter.eventually_atTop.mpr ⟨N, hN⟩
    exact avila_quantization_zero_beta hα hA hε hq_pos hq_strict hcop happrox_cf
      hq_top happrox hbeta0

end MainTheorem

end Dynamics
