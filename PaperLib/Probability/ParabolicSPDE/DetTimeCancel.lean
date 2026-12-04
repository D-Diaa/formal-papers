module

public import PaperLib.Probability.ParabolicSPDE.StochCutEta

/-!
# Endpoint and Laplacian-Time-Derivative Cancellation Limits

For a fixed polynomially tempered realization `v`, this module establishes:
1. `tendsto_endpoint_pairing`: convergence of the terminal cutoff heat pairing
   `∫ v_t · φ_{k, M_k+1}` to `∫ v_t · (K_ε ⋆ ψ)`.
2. `tendsto_v_cancellation`: cancellation between the discrete time-derivative sum on `v` and
   the piecewise-linear Laplacian pairing sum, with remainder tending to `0`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Filter Finset Topology TauCeti
open scoped ENNReal NNReal Real Convolution InnerProductSpace Laplacian Gradient

section DetTimeCancel

variable {d : ℕ}

private lemma tendsto_integral_poly_gaussian_tail {α : ℝ} (hα : 0 < α) (N : ℕ) :
    Tendsto (fun n : ℕ => ∫ x : EuclideanSpace ℝ (Fin d),
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1))ᶜ.indicator
        (fun y => (1 + ‖y‖ ^ 2) ^ N * Real.exp (-α * ‖y‖ ^ 2)) x) atTop (𝓝 0) := by
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      (1 + ‖x‖ ^ 2) ^ N * Real.exp (-α * ‖x‖ ^ 2)) volume :=
    integrable_one_add_norm_sq_pow_mul_exp_neg hα N
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) =>
      (1 + ‖y‖ ^ 2) ^ N * Real.exp (-α * ‖y‖ ^ 2)) :=
    ((continuous_const.add (continuous_norm.pow 2)).pow N).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))
  have hlim : Tendsto (fun n : ℕ => ∫ x : EuclideanSpace ℝ (Fin d),
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1))ᶜ.indicator
        (fun y => (1 + ‖y‖ ^ 2) ^ N * Real.exp (-α * ‖y‖ ^ 2)) x)
      atTop (𝓝 (∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => (1 + ‖x‖ ^ 2) ^ N * Real.exp (-α * ‖x‖ ^ 2))
      (fun n => hcont.aestronglyMeasurable.indicator Metric.isOpen_ball.measurableSet.compl)
      hdom (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · by_cases hx : x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1))ᶜ
      · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (by positivity)]
      · rw [Set.indicator_of_notMem hx, norm_zero]; positivity
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
      have hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1) := by
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : ‖x‖ ≤ (n : ℝ) := (Nat.le_ceil ‖x‖).trans (Nat.cast_le.mpr hn)
        linarith
      exact (Set.indicator_of_notMem (by simp [hx]) _).symm
  simpa only [integral_zero] using hlim

/-- The terminal cutoff heat pairing converges to the uncutoff heat pairing `∫ v_t · (K_ε ⋆ ψ)`
as the spatial cutoff radius `r_seq k → ∞`. -/
theorem tendsto_endpoint_pairing {T t : ℝ≥0} (_htT : t ≤ T) {ε C_χ α_χ : ℝ} (hε : 0 < ε)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsHeatCutoffSeq ψ (ε / 2) ((T : ℝ) + 2 * ε) C_χ α_χ χ)
    {r_seq M_seq : ℕ → ℕ} (hr_seq : Tendsto r_seq atTop atTop)
    {v : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_sm : StronglyMeasurable (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => v q.1 q.2))
    {N_v : ℕ} {C_v : ℝ}
    (hv_temp : ∀ r ≤ t, ∀ x : EuclideanSpace ℝ (Fin d), |v r x| ≤ C_v * (1 + ‖x‖ ^ 2) ^ N_v) :
    Tendsto (fun k => ∫ x : EuclideanSpace ℝ (Fin d),
        v t x * cutPhi (χ (r_seq k)) ψ
          ((t : ℝ) - (weakTimeGrid t (M_seq k) (M_seq k + 1) : ℝ) + ε) x)
      atTop (𝓝 (∫ x : EuclideanSpace ℝ (Fin d), v t x * (heatKernel ε ⋆ ψ) x)) := by
  have hε_mem : ε ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε) :=
    ⟨by linarith, by linarith [NNReal.coe_nonneg T]⟩
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      |C_v| * C_χ * ((1 + ‖x‖ ^ 2) ^ N_v * Real.exp (-α_χ * ‖x‖ ^ 2))) volume :=
    (integrable_one_add_norm_sq_pow_mul_exp_neg hχ.2.1 N_v).const_mul (|C_v| * C_χ)
  have hvt_sm : StronglyMeasurable (v t) :=
    hv_sm.comp_measurable (measurable_const.prodMk measurable_id)
  have hrew : ∀ k, (fun x : EuclideanSpace ℝ (Fin d) =>
      v t x * cutPhi (χ (r_seq k)) ψ
        ((t : ℝ) - (weakTimeGrid t (M_seq k) (M_seq k + 1) : ℝ) + ε) x) =
      fun x => v t x * cutPhi (χ (r_seq k)) ψ ε x := fun k => by
    ext x
    rw [weakTimeGrid_last, sub_self, zero_add]
  simp_rw [hrew]
  refine tendsto_integral_of_dominated_convergence
    (fun x => |C_v| * C_χ * ((1 + ‖x‖ ^ 2) ^ N_v * Real.exp (-α_χ * ‖x‖ ^ 2)))
    (fun k => (hvt_sm.mul (hχ.2.2.2 (r_seq k) ε hε_mem).1.continuous.stronglyMeasurable
      ).aestronglyMeasurable)
    hdom (fun k => .of_forall fun x => ?_) (.of_forall fun x => ?_)
  · rw [Real.norm_eq_abs, abs_mul, cutPhi_def]
    have h1 : |v t x| ≤ |C_v| * (1 + ‖x‖ ^ 2) ^ N_v :=
      (hv_temp t le_rfl x).trans (mul_le_mul_of_nonneg_right (le_abs_self C_v) (by positivity))
    have h2 : |χ (r_seq k) x * (heatKernel ε ⋆ ψ) x| ≤ C_χ * Real.exp (-α_χ * ‖x‖ ^ 2) :=
      ((hχ.2.2.2 (r_seq k) ε hε_mem).2.2.2.2.2.2.2 x).2.2.2.2.1
    calc |v t x| * |χ (r_seq k) x * (heatKernel ε ⋆ ψ) x|
        ≤ (|C_v| * (1 + ‖x‖ ^ 2) ^ N_v) * (C_χ * Real.exp (-α_χ * ‖x‖ ^ 2)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = |C_v| * C_χ * ((1 + ‖x‖ ^ 2) ^ N_v * Real.exp (-α_χ * ‖x‖ ^ 2)) := by ring
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hr_seq.eventually (eventually_ge_atTop (Nat.ceil ‖x‖))] with k hk
    have hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((r_seq k : ℝ) + 1) := by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : ‖x‖ ≤ (r_seq k : ℝ) := (Nat.le_ceil ‖x‖).trans (Nat.cast_le.mpr hk)
      linarith
    rw [cutPhi_def, (hχ.2.2.1 (r_seq k)).2.2.2 x hx, one_mul]

/-- The discrete time-derivative pairing on `v` cancels the piecewise-linear Laplacian pairing
as `(r_seq k, M_seq k) → (∞, ∞)`, with remainder converging to `0`. -/
theorem tendsto_v_cancellation {T t : ℝ≥0} (ht0 : 0 < t) (htT : t ≤ T)
    {ε C_χ α_χ : ℝ} (hε : 0 < ε) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsHeatCutoffSeq ψ (ε / 2) ((T : ℝ) + 2 * ε) C_χ α_χ χ)
    {r_seq M_seq : ℕ → ℕ} (hr_seq : Tendsto r_seq atTop atTop)
    (hM_seq : Tendsto M_seq atTop atTop)
    {v : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_sm : StronglyMeasurable (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => v q.1 q.2))
    {N_v : ℕ} {C_v : ℝ}
    (hv_temp : ∀ r ≤ t, ∀ x : EuclideanSpace ℝ (Fin d), |v r x| ≤ C_v * (1 + ‖x‖ ^ 2) ^ N_v) :
    (∀ k, ∀ j ∈ range (M_seq k + 1),
      let φ := fun j x => cutPhi (χ (r_seq k)) ψ
        ((t : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ) + ε) x
      let cM := ((M_seq k + 1 : ℕ) : ℝ) / (t : ℝ)
      let I_j := Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1))
      IntegrableOn (fun r : ℝ≥0 =>
          (∫ x, v r x * φ (j + 1) x) - (∫ x, v r x * φ j x)) I_j nnvolume ∧
      IntegrableOn (fun r : ℝ≥0 =>
          (((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM) * (∫ x, v r x * Δ (φ j) x) +
          (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM) * (∫ x, v r x * Δ (φ (j + 1)) x))
        I_j nnvolume) ∧
    Tendsto (fun k =>
      let φ := fun j x => cutPhi (χ (r_seq k)) ψ
        ((t : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ) + ε) x
      let cM := ((M_seq k + 1 : ℕ) : ℝ) / (t : ℝ)
      (∑ j ∈ range (M_seq k + 1), cM *
          ∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
            ((∫ x, v r x * φ (j + 1) x) - (∫ x, v r x * φ j x)) ∂nnvolume) +
      (∑ j ∈ range (M_seq k + 1),
          ∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
            ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM) *
                (∫ x, v r x * Δ (φ j) x) +
              (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM) *
                (∫ x, v r x * Δ (φ (j + 1)) x)) ∂nnvolume))
      atTop (𝓝 0) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht0
  have ht_le : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr htT
  have hdom_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      (1 + ‖x‖ ^ 2) ^ N_v * Real.exp (-α_χ * ‖x‖ ^ 2)) volume :=
    integrable_one_add_norm_sq_pow_mul_exp_neg hχ.2.1 N_v
  set J_full : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), (1 + ‖x‖ ^ 2) ^ N_v * Real.exp (-α_χ * ‖x‖ ^ 2)
  have hJ_nn : 0 ≤ J_full := integral_nonneg fun _ => by positivity
  have hmem_u (k j : ℕ) (hj : j ≤ M_seq k + 1) :
      (t : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ) + ε ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε) :=
    ⟨by linarith [NNReal.coe_le_coe.mpr (weakTimeGrid_le t (M_seq k) hj)],
      by linarith [NNReal.coe_nonneg (weakTimeGrid t (M_seq k) j)]⟩
  have hv_pair_int (k j : ℕ) (hj : j ≤ M_seq k + 1) (r : ℝ≥0) (hrt : r ≤ t) :
      let φ := cutPhi (χ (r_seq k)) ψ ((t : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ) + ε)
      Integrable (fun x => v r x * φ x) volume ∧
      Integrable (fun x => v r x * Δ φ x) volume ∧
      |∫ x, v r x * φ x| ≤ |C_v| * C_χ * J_full ∧
      |∫ x, v r x * Δ φ x| ≤ |C_v| * C_χ * J_full := by
    intro φ
    have hu := hmem_u k j hj
    have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := (hχ.2.2.2 (r_seq k) _ hu).1
    have hvr_sm : StronglyMeasurable (v r) :=
      hv_sm.comp_measurable (measurable_const.prodMk measurable_id)
    have h1_int : Integrable (fun x => v r x * φ x) volume :=
      (hdom_int.const_mul (|C_v| * C_χ)).mono'
        (hvr_sm.mul hφ_cd.continuous.stronglyMeasurable).aestronglyMeasurable
        (.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul]
          have ha : |v r x| ≤ |C_v| * (1 + ‖x‖ ^ 2) ^ N_v :=
            (hv_temp r hrt x).trans (mul_le_mul_of_nonneg_right (le_abs_self C_v) (by positivity))
          have hb : |φ x| ≤ C_χ * Real.exp (-α_χ * ‖x‖ ^ 2) :=
            ((hχ.2.2.2 (r_seq k) _ hu).2.2.2.2.2.2.2 x).2.2.2.2.1
          calc |v r x| * |φ x|
              ≤ (|C_v| * (1 + ‖x‖ ^ 2) ^ N_v) * (C_χ * Real.exp (-α_χ * ‖x‖ ^ 2)) :=
                mul_le_mul ha hb (abs_nonneg _) (by positivity)
            _ = |C_v| * C_χ * ((1 + ‖x‖ ^ 2) ^ N_v * Real.exp (-α_χ * ‖x‖ ^ 2)) := by ring)
    have h2_int : Integrable (fun x => v r x * Δ φ x) volume :=
      (hdom_int.const_mul (|C_v| * C_χ)).mono'
        (hvr_sm.mul (hφ_cd.of_le (by simp)).continuous_laplacian.stronglyMeasurable
          ).aestronglyMeasurable (.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul]
          have ha : |v r x| ≤ |C_v| * (1 + ‖x‖ ^ 2) ^ N_v :=
            (hv_temp r hrt x).trans (mul_le_mul_of_nonneg_right (le_abs_self C_v) (by positivity))
          have hb : |Δ φ x| ≤ C_χ * Real.exp (-α_χ * ‖x‖ ^ 2) :=
            ((hχ.2.2.2 (r_seq k) _ hu).2.2.2.2.2.2.2 x).2.2.2.2.2.1
          calc |v r x| * |Δ φ x|
              ≤ (|C_v| * (1 + ‖x‖ ^ 2) ^ N_v) * (C_χ * Real.exp (-α_χ * ‖x‖ ^ 2)) :=
                mul_le_mul ha hb (abs_nonneg _) (by positivity)
            _ = |C_v| * C_χ * ((1 + ‖x‖ ^ 2) ^ N_v * Real.exp (-α_χ * ‖x‖ ^ 2)) := by ring)
    have h1_bd : |∫ x, v r x * φ x| ≤ |C_v| * C_χ * J_full := by
      calc |∫ x, v r x * φ x|
          ≤ ∫ x, |v r x * φ x| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun x => v r x * φ x)
        _ ≤ ∫ x, |C_v| * C_χ * ((1 + ‖x‖ ^ 2) ^ N_v * Real.exp (-α_χ * ‖x‖ ^ 2)) :=
            integral_mono h1_int.abs (hdom_int.const_mul _) fun x => by
              rw [abs_mul]
              have ha : |v r x| ≤ |C_v| * (1 + ‖x‖ ^ 2) ^ N_v :=
                (hv_temp r hrt x).trans
                  (mul_le_mul_of_nonneg_right (le_abs_self C_v) (by positivity))
              have hb : |φ x| ≤ C_χ * Real.exp (-α_χ * ‖x‖ ^ 2) :=
                ((hχ.2.2.2 (r_seq k) _ hu).2.2.2.2.2.2.2 x).2.2.2.2.1
              calc |v r x| * |φ x|
                  ≤ (|C_v| * (1 + ‖x‖ ^ 2) ^ N_v) * (C_χ * Real.exp (-α_χ * ‖x‖ ^ 2)) :=
                    mul_le_mul ha hb (abs_nonneg _) (by positivity)
                _ = |C_v| * C_χ * ((1 + ‖x‖ ^ 2) ^ N_v * Real.exp (-α_χ * ‖x‖ ^ 2)) := by ring
        _ = |C_v| * C_χ * J_full := integral_const_mul _ _
    have h2_bd : |∫ x, v r x * Δ φ x| ≤ |C_v| * C_χ * J_full := by
      calc |∫ x, v r x * Δ φ x|
          ≤ ∫ x, |v r x * Δ φ x| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun x => v r x * Δ φ x)
        _ ≤ ∫ x, |C_v| * C_χ * ((1 + ‖x‖ ^ 2) ^ N_v * Real.exp (-α_χ * ‖x‖ ^ 2)) :=
            integral_mono h2_int.abs (hdom_int.const_mul _) fun x => by
              rw [abs_mul]
              have ha : |v r x| ≤ |C_v| * (1 + ‖x‖ ^ 2) ^ N_v :=
                (hv_temp r hrt x).trans
                  (mul_le_mul_of_nonneg_right (le_abs_self C_v) (by positivity))
              have hb : |Δ φ x| ≤ C_χ * Real.exp (-α_χ * ‖x‖ ^ 2) :=
                ((hχ.2.2.2 (r_seq k) _ hu).2.2.2.2.2.2.2 x).2.2.2.2.2.1
              calc |v r x| * |Δ φ x|
                  ≤ (|C_v| * (1 + ‖x‖ ^ 2) ^ N_v) * (C_χ * Real.exp (-α_χ * ‖x‖ ^ 2)) :=
                    mul_le_mul ha hb (abs_nonneg _) (by positivity)
                _ = |C_v| * C_χ * ((1 + ‖x‖ ^ 2) ^ N_v * Real.exp (-α_χ * ‖x‖ ^ 2)) := by ring
        _ = |C_v| * C_χ * J_full := integral_const_mul _ _
    exact ⟨h1_int, h2_int, h1_bd, h2_bd⟩
  have hIoc_int : ∀ k, ∀ j ∈ range (M_seq k + 1),
      let φ := fun j x => cutPhi (χ (r_seq k)) ψ
        ((t : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ) + ε) x
      let cM := ((M_seq k + 1 : ℕ) : ℝ) / (t : ℝ)
      let I_j := Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1))
      IntegrableOn (fun r : ℝ≥0 =>
          (∫ x, v r x * φ (j + 1) x) - (∫ x, v r x * φ j x)) I_j nnvolume ∧
      IntegrableOn (fun r : ℝ≥0 =>
          (((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM) * (∫ x, v r x * Δ (φ j) x) +
          (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM) * (∫ x, v r x * Δ (φ (j + 1)) x))
        I_j nnvolume := by
    intro k j hj
    dsimp only
    have hj1 : j + 1 ≤ M_seq k + 1 := Nat.succ_le_of_lt (mem_range.mp hj)
    have hj0 : j ≤ M_seq k + 1 := (Nat.le_succ j).trans hj1
    have hsm_φ (l : ℕ) (hl : l ≤ M_seq k + 1) :
        StronglyMeasurable (fun r : ℝ≥0 => ∫ x, v r x *
          cutPhi (χ (r_seq k)) ψ ((t : ℝ) - (weakTimeGrid t (M_seq k) l : ℝ) + ε) x) :=
      (hv_sm.mul ((hχ.2.2.2 (r_seq k) _ (hmem_u k l hl)).1.continuous.stronglyMeasurable
        |>.comp_measurable measurable_snd)).integral_prod_right'
    have hsm_Δ (l : ℕ) (hl : l ≤ M_seq k + 1) :
        StronglyMeasurable (fun r : ℝ≥0 => ∫ x, v r x *
          Δ (cutPhi (χ (r_seq k)) ψ ((t : ℝ) - (weakTimeGrid t (M_seq k) l : ℝ) + ε)) x) :=
      (hv_sm.mul (((hχ.2.2.2 (r_seq k) _ (hmem_u k l hl)).1.of_le (by simp)
        ).continuous_laplacian.stronglyMeasurable.comp_measurable
        measurable_snd)).integral_prod_right'
    have hfin_I : nnvolume (Set.Ioc (weakTimeGrid t (M_seq k) j)
        (weakTimeGrid t (M_seq k) (j + 1))) < ⊤ := by
      rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top
    have hbd_on (l : ℕ) (hl : l ≤ M_seq k + 1) :
        IntegrableOn (fun r => ∫ x, v r x *
          cutPhi (χ (r_seq k)) ψ ((t : ℝ) - (weakTimeGrid t (M_seq k) l : ℝ) + ε) x)
          (Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1))) nnvolume ∧
        IntegrableOn (fun r => ∫ x, v r x *
          Δ (cutPhi (χ (r_seq k)) ψ ((t : ℝ) - (weakTimeGrid t (M_seq k) l : ℝ) + ε)) x)
          (Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1))) nnvolume := by
      constructor
      · refine (integrableOn_const (C := |C_v| * C_χ * J_full) (hs := hfin_I.ne)).mono'
          (hsm_φ l hl).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [Real.norm_eq_abs]
        exact (hv_pair_int k l hl r (hr.2.trans (weakTimeGrid_le t (M_seq k) hj1))).2.2.1
      · refine (integrableOn_const (C := |C_v| * C_χ * J_full) (hs := hfin_I.ne)).mono'
          (hsm_Δ l hl).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [Real.norm_eq_abs]
        exact (hv_pair_int k l hl r (hr.2.trans (weakTimeGrid_le t (M_seq k) hj1))).2.2.2
    refine ⟨(hbd_on (j + 1) hj1).1.sub (hbd_on j hj0).1, ?_⟩
    have hw_bd (r : ℝ≥0)
        (hr : r ∈ Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1))) :
        |((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) *
            (((M_seq k + 1 : ℕ) : ℝ) / (t : ℝ))| ≤ 1 ∧
        |((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) *
            (((M_seq k + 1 : ℕ) : ℝ) / (t : ℝ))| ≤ 1 := by
      have hstep : (weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ) =
          (t : ℝ) / ((M_seq k + 1 : ℕ) : ℝ) := weakTimeGrid_succ_sub_coe t (M_seq k) j
      have h1 : 0 ≤ (weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ) :=
        sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.2)
      have h2 : 0 ≤ (r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ) :=
        sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.1.le)
      have hcM_nn : 0 ≤ ((M_seq k + 1 : ℕ) : ℝ) / (t : ℝ) := by positivity
      have hprod : ((t : ℝ) / ((M_seq k + 1 : ℕ) : ℝ)) *
          (((M_seq k + 1 : ℕ) : ℝ) / (t : ℝ)) = 1 := by
        have hM_ne : (((M_seq k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        field_simp [ht_pos.ne', hM_ne]
      constructor
      · rw [abs_of_nonneg (mul_nonneg h1 hcM_nn)]
        calc ((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) *
              (((M_seq k + 1 : ℕ) : ℝ) / (t : ℝ))
            ≤ ((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) *
                (((M_seq k + 1 : ℕ) : ℝ) / (t : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith) hcM_nn
          _ = 1 := by rw [hstep, hprod]
      · rw [abs_of_nonneg (mul_nonneg h2 hcM_nn)]
        calc ((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) *
              (((M_seq k + 1 : ℕ) : ℝ) / (t : ℝ))
            ≤ ((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) *
                (((M_seq k + 1 : ℕ) : ℝ) / (t : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith) hcM_nn
          _ = 1 := by rw [hstep, hprod]
    have hw0_sm : StronglyMeasurable (fun r : ℝ≥0 =>
        ((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) *
          (((M_seq k + 1 : ℕ) : ℝ) / (t : ℝ))) :=
      ((continuous_const.sub NNReal.continuous_coe).mul continuous_const).stronglyMeasurable
    have hw1_sm : StronglyMeasurable (fun r : ℝ≥0 =>
        ((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) *
          (((M_seq k + 1 : ℕ) : ℝ) / (t : ℝ))) :=
      ((NNReal.continuous_coe.sub continuous_const).mul continuous_const).stronglyMeasurable
    refine Integrable.add ?_ ?_
    · refine (integrableOn_const (C := |C_v| * C_χ * J_full) (hs := hfin_I.ne)).mono'
        (hw0_sm.mul (hsm_Δ j hj0)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_eq_abs, abs_mul]
      calc |((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) *
              (((M_seq k + 1 : ℕ) : ℝ) / (t : ℝ))| *
            |∫ x, v r x * Δ (cutPhi (χ (r_seq k)) ψ
              ((t : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ) + ε)) x|
          ≤ 1 * (|C_v| * C_χ * J_full) := mul_le_mul (hw_bd r hr).1
            (hv_pair_int k j hj0 r (hr.2.trans (weakTimeGrid_le t (M_seq k) hj1))).2.2.2
            (abs_nonneg _) zero_le_one
        _ = |C_v| * C_χ * J_full := one_mul _
    · refine (integrableOn_const (C := |C_v| * C_χ * J_full) (hs := hfin_I.ne)).mono'
        (hw1_sm.mul (hsm_Δ (j + 1) hj1)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_eq_abs, abs_mul]
      calc |((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) *
              (((M_seq k + 1 : ℕ) : ℝ) / (t : ℝ))| *
            |∫ x, v r x * Δ (cutPhi (χ (r_seq k)) ψ
              ((t : ℝ) - (weakTimeGrid t (M_seq k) (j + 1) : ℝ) + ε)) x|
          ≤ 1 * (|C_v| * C_χ * J_full) := mul_le_mul (hw_bd r hr).2
            (hv_pair_int k (j + 1) hj1 r (hr.2.trans (weakTimeGrid_le t (M_seq k) hj1))).2.2.2
            (abs_nonneg _) zero_le_one
        _ = |C_v| * C_χ * J_full := one_mul _
  refine ⟨hIoc_int, ?_⟩
  let J_tail (n : ℕ) : ℝ := ∫ x : EuclideanSpace ℝ (Fin d),
    (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1))ᶜ.indicator
      (fun y => (1 + ‖y‖ ^ 2) ^ N_v * Real.exp (-α_χ * ‖y‖ ^ 2)) x
  let B_err (k : ℕ) : ℝ :=
    (t : ℝ) * (2 * |C_v| * C_χ *
      (((t : ℝ) / ((M_seq k + 1 : ℕ) : ℝ)) * J_full + J_tail (r_seq k)))
  have hB_tend : Tendsto B_err atTop (𝓝 0) := by
    have hΔ_tend : Tendsto (fun k => (t : ℝ) / ((M_seq k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).comp hM_seq)
    have htail_tend : Tendsto (fun k => J_tail (r_seq k)) atTop (𝓝 0) :=
      (tendsto_integral_poly_gaussian_tail (d := d) hχ.2.1 N_v).comp hr_seq
    have hsum : Tendsto (fun k => ((t : ℝ) / ((M_seq k + 1 : ℕ) : ℝ)) * J_full +
        J_tail (r_seq k)) atTop (𝓝 0) := by
      simpa [zero_mul, add_zero] using (hΔ_tend.mul_const J_full).add htail_tend
    simpa [B_err, mul_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.mul hsum)
  refine squeeze_zero_norm (a := B_err) (fun k => ?_) hB_tend
  dsimp only
  let φ := fun j x => cutPhi (χ (r_seq k)) ψ
    ((t : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ) + ε) x
  let cM : ℝ := ((M_seq k + 1 : ℕ) : ℝ) / (t : ℝ)
  let Δ_M : ℝ := (t : ℝ) / ((M_seq k + 1 : ℕ) : ℝ)
  have hcM_nn : 0 ≤ cM := by positivity
  have hΔ_nn : 0 ≤ Δ_M := by positivity
  have hM_ne : (((M_seq k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hcM_Δ : cM * Δ_M = 1 := by dsimp only [cM, Δ_M]; field_simp [ht_pos.ne', hM_ne]
  have htail_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((r_seq k : ℝ) + 1))ᶜ.indicator
        (fun y => (1 + ‖y‖ ^ 2) ^ N_v * Real.exp (-α_χ * ‖y‖ ^ 2)) x) volume :=
    hdom_int.indicator Metric.isOpen_ball.measurableSet.compl
  have hterm_bd (j : ℕ) (hj : j ∈ range (M_seq k + 1)) :
      |cM * (∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
          ((∫ x, v r x * φ (j + 1) x) - (∫ x, v r x * φ j x)) ∂nnvolume) +
        (∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
          ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM) *
              (∫ x, v r x * Δ (φ j) x) +
            (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM) *
              (∫ x, v r x * Δ (φ (j + 1)) x)) ∂nnvolume)| ≤
        Δ_M * (2 * |C_v| * C_χ * (Δ_M * J_full + J_tail (r_seq k))) := by
    have hj1 : j + 1 ≤ M_seq k + 1 := Nat.succ_le_of_lt (mem_range.mp hj)
    have hj0 : j ≤ M_seq k + 1 := (Nat.le_succ j).trans hj1
    have hu0 := hmem_u k j hj0
    have hu1 := hmem_u k (j + 1) hj1
    set u0 : ℝ := (t : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ) + ε
    set u1 : ℝ := (t : ℝ) - (weakTimeGrid t (M_seq k) (j + 1) : ℝ) + ε
    have hstep : (weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ) =
        Δ_M := weakTimeGrid_succ_sub_coe t (M_seq k) j
    have hu_diff : u1 - u0 = -Δ_M := by dsimp only [u1, u0]; linarith
    have hint1 := (hIoc_int k j hj).1
    have hint2 := (hIoc_int k j hj).2
    rw [← integral_const_mul, ← integral_add (hint1.const_mul cM) hint2]
    have hmeas_I : (nnvolume (Set.Ioc (weakTimeGrid t (M_seq k) j)
        (weakTimeGrid t (M_seq k) (j + 1)))).toReal = Δ_M := by
      rw [TauCeti.nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub (weakTimeGrid_mono t (M_seq k)
        (Nat.le_succ j)), hstep]
    have hpt_r : ∀ r ∈ Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
        |cM * ((∫ x, v r x * φ (j + 1) x) - (∫ x, v r x * φ j x)) +
          ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM) *
              (∫ x, v r x * Δ (φ j) x) +
            (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM) *
              (∫ x, v r x * Δ (φ (j + 1)) x))| ≤
          2 * |C_v| * C_χ * (Δ_M * J_full + J_tail (r_seq k)) := by
      intro r hr
      have hrt : r ≤ t := hr.2.trans (weakTimeGrid_le t (M_seq k) hj1)
      set w0 : ℝ := ((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM
      set w1 : ℝ := ((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM
      have hw01 : w0 + w1 = 1 := by
        dsimp only [w0, w1]; rw [← add_mul]
        have hs : ((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) +
            ((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) = Δ_M := by linarith
        rw [hs, mul_comm, hcM_Δ]
      have hw1_nn : 0 ≤ w1 := mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.1.le)) hcM_nn
      have hw1_le : w1 ≤ 1 := by
        have hw0_nn : 0 ≤ w0 := mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.2)) hcM_nn
        linarith
      have hp0 := hv_pair_int k j hj0 r hrt
      have hp1 := hv_pair_int k (j + 1) hj1 r hrt
      have hcomb_eq : cM * ((∫ x, v r x * φ (j + 1) x) - (∫ x, v r x * φ j x)) +
            (w0 * (∫ x, v r x * Δ (φ j) x) + w1 * (∫ x, v r x * Δ (φ (j + 1)) x)) =
          ∫ x, v r x * (cM * (φ (j + 1) x - φ j x) + w0 * Δ (φ j) x + w1 * Δ (φ (j + 1)) x) := by
        have hiA : Integrable (fun x => cM * (v r x * φ (j + 1) x - v r x * φ j x)) volume :=
          (hp1.1.sub hp0.1).const_mul cM
        have hiB : Integrable (fun x =>
            w0 * (v r x * Δ (φ j) x) + w1 * (v r x * Δ (φ (j + 1)) x)) volume :=
          (hp0.2.1.const_mul w0).add (hp1.2.1.const_mul w1)
        rw [← integral_sub hp1.1 hp0.1, ← integral_const_mul,
          ← integral_const_mul, ← integral_const_mul,
          ← integral_add (hp0.2.1.const_mul w0) (hp1.2.1.const_mul w1),
          ← integral_add hiA hiB]
        exact integral_congr_ae (.of_forall fun x => by ring)
      rw [hcomb_eq]
      have hcomb_int : Integrable (fun x => v r x *
          (cM * (φ (j + 1) x - φ j x) + w0 * Δ (φ j) x + w1 * Δ (φ (j + 1)) x)) volume := by
        have hrew_f : (fun x => v r x *
            (cM * (φ (j + 1) x - φ j x) + w0 * Δ (φ j) x + w1 * Δ (φ (j + 1)) x)) =
            fun x => cM * (v r x * φ (j + 1) x - v r x * φ j x) +
              (w0 * (v r x * Δ (φ j) x) + w1 * (v r x * Δ (φ (j + 1)) x)) :=
          funext fun x => by ring
        rw [hrew_f]
        exact ((hp1.1.sub hp0.1).const_mul cM).add
          ((hp0.2.1.const_mul w0).add (hp1.2.1.const_mul w1))
      have hpt_x (x : EuclideanSpace ℝ (Fin d)) :
          |cM * (φ (j + 1) x - φ j x) + w0 * Δ (φ j) x + w1 * Δ (φ (j + 1)) x| ≤
            2 * C_χ * Δ_M * Real.exp (-α_χ * ‖x‖ ^ 2) +
            2 * C_χ * (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((r_seq k : ℝ) + 1))ᶜ.indicator
              (fun y => Real.exp (-α_χ * ‖y‖ ^ 2)) x := by
        set T₁ : ℝ := cM * ((φ (j + 1) x - φ j x) -
          (u1 - u0) * (χ (r_seq k) x * (heatKernel u0 ⋆ Δ ψ) x))
        set T₂ : ℝ := (1 - χ (r_seq k) x) * (heatKernel u0 ⋆ Δ ψ) x
        set T₃ : ℝ := Δ (φ j) x - (heatKernel u0 ⋆ Δ ψ) x
        set T₄ : ℝ := w1 * (Δ (φ (j + 1)) x - Δ (φ j) x)
        have hdecomp : cM * (φ (j + 1) x - φ j x) + w0 * Δ (φ j) x + w1 * Δ (φ (j + 1)) x =
            T₁ + T₂ + T₃ + T₄ := by
          have hcM_u : cM * (u1 - u0) = -1 := by rw [hu_diff, mul_neg, hcM_Δ]
          have hw0_eq : w0 = 1 - w1 := by linarith
          dsimp only [T₁, T₂, T₃, T₄]
          rw [hw0_eq]
          linear_combination (χ (r_seq k) x * (heatKernel u0 ⋆ Δ ψ) x) * hcM_u
        have hT₁ : |T₁| ≤ C_χ * Δ_M * Real.exp (-α_χ * ‖x‖ ^ 2) := by
          dsimp only [T₁]; rw [abs_mul, abs_of_nonneg hcM_nn]
          have htay := hχ.abs_phi_taylor_le (r_seq k) hu1 hu0 x
          rw [hu_diff, abs_neg, abs_of_nonneg hΔ_nn] at htay
          calc cM * |(φ (j + 1) x - φ j x) -
                (u1 - u0) * (χ (r_seq k) x * (heatKernel u0 ⋆ Δ ψ) x)|
              ≤ cM * (C_χ * Real.exp (-α_χ * ‖x‖ ^ 2) * Δ_M ^ 2) := by
                refine mul_le_mul_of_nonneg_left ?_ hcM_nn
                rw [hu_diff]
                simpa only [φ, cutPhi_def, u1, u0] using htay
            _ = (cM * Δ_M) * (C_χ * Δ_M * Real.exp (-α_χ * ‖x‖ ^ 2)) := by ring
            _ = C_χ * Δ_M * Real.exp (-α_χ * ‖x‖ ^ 2) := by rw [hcM_Δ, one_mul]
        have hT₂ : |T₂| ≤ C_χ *
            (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((r_seq k : ℝ) + 1))ᶜ.indicator
              (fun y => Real.exp (-α_χ * ‖y‖ ^ 2)) x := by
          dsimp only [T₂]
          by_cases hx : x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((r_seq k : ℝ) + 1))ᶜ
          · rw [Set.indicator_of_mem hx, abs_mul]
            have hχI := (hχ.2.2.1 (r_seq k)).2.2.1 x
            have h1χ : |1 - χ (r_seq k) x| ≤ 1 := by
              rw [abs_of_nonneg (sub_nonneg.mpr hχI.2)]; linarith [hχI.1]
            have hΔψ := (hχ.2.2.2 (r_seq k) u0 hu0).2.2.2.1 x
            calc |1 - χ (r_seq k) x| * |(heatKernel u0 ⋆ Δ ψ) x|
                ≤ 1 * (C_χ * Real.exp (-α_χ * ‖x‖ ^ 2)) :=
                  mul_le_mul h1χ hΔψ (abs_nonneg _) zero_le_one
              _ = C_χ * Real.exp (-α_χ * ‖x‖ ^ 2) := one_mul _
          · rw [Set.indicator_of_notMem hx, mul_zero]
            have hball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((r_seq k : ℝ) + 1) := by
              simpa using hx
            rw [(hχ.2.2.1 (r_seq k)).2.2.2 x hball, sub_self, zero_mul, abs_zero]
        have hT₃ : |T₃| ≤ C_χ *
            (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((r_seq k : ℝ) + 1))ᶜ.indicator
              (fun y => Real.exp (-α_χ * ‖y‖ ^ 2)) x := by
          have h3 := (hχ.2.2.2 (r_seq k) u0 hu0).2.2.2.2.2.2.1 x
          have hφ_eq : φ j = fun y => χ (r_seq k) y * (heatKernel u0 ⋆ ψ) y :=
            funext fun y => cutPhi_def ..
          dsimp only [T₃]; rw [hφ_eq]
          refine h3.trans_eq ?_
          by_cases hx : x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((r_seq k : ℝ) + 1))ᶜ <;>
            simp [hx]
        have hT₄ : |T₄| ≤ C_χ * Δ_M * Real.exp (-α_χ * ‖x‖ ^ 2) := by
          dsimp only [T₄]; rw [abs_mul, abs_of_nonneg hw1_nn]
          have hlip := hχ.abs_lap_phi_sub_le (r_seq k) hu1 hu0 x
          rw [hu_diff, abs_neg, abs_of_nonneg hΔ_nn] at hlip
          have hφ0 : φ j = fun y => χ (r_seq k) y * (heatKernel u0 ⋆ ψ) y :=
            funext fun y => cutPhi_def ..
          have hφ1 : φ (j + 1) = fun y => χ (r_seq k) y * (heatKernel u1 ⋆ ψ) y :=
            funext fun y => cutPhi_def ..
          rw [hφ0, hφ1]
          calc w1 * |Δ (fun y => χ (r_seq k) y * (heatKernel u1 ⋆ ψ) y) x -
                Δ (fun y => χ (r_seq k) y * (heatKernel u0 ⋆ ψ) y) x|
              ≤ 1 * (C_χ * Real.exp (-α_χ * ‖x‖ ^ 2) * Δ_M) :=
                mul_le_mul hw1_le hlip (abs_nonneg _) zero_le_one
            _ = C_χ * Δ_M * Real.exp (-α_χ * ‖x‖ ^ 2) := by ring
        rw [hdecomp]
        linarith [abs_add_le (T₁ + T₂ + T₃) T₄, abs_add_le (T₁ + T₂) T₃, abs_add_le T₁ T₂]
      calc |∫ x, v r x * (cM * (φ (j + 1) x - φ j x) + w0 * Δ (φ j) x + w1 * Δ (φ (j + 1)) x)|
          ≤ ∫ x, |v r x * (cM * (φ (j + 1) x - φ j x) + w0 * Δ (φ j) x +
              w1 * Δ (φ (j + 1)) x)| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun x => v r x * (cM * (φ (j + 1) x - φ j x) + w0 * Δ (φ j) x +
                w1 * Δ (φ (j + 1)) x))
        _ ≤ ∫ x, (2 * |C_v| * C_χ * Δ_M * ((1 + ‖x‖ ^ 2) ^ N_v * Real.exp (-α_χ * ‖x‖ ^ 2)) +
              2 * |C_v| * C_χ *
                ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((r_seq k : ℝ) + 1))ᶜ.indicator
                  (fun y => (1 + ‖y‖ ^ 2) ^ N_v * Real.exp (-α_χ * ‖y‖ ^ 2)) x)) := by
            refine integral_mono hcomb_int.abs
              ((hdom_int.const_mul _).add (htail_int.const_mul _)) fun x => ?_
            rw [abs_mul]
            have ha : |v r x| ≤ |C_v| * (1 + ‖x‖ ^ 2) ^ N_v :=
              (hv_temp r hrt x).trans
                (mul_le_mul_of_nonneg_right (le_abs_self C_v) (by positivity))
            calc |v r x| * |cM * (φ (j + 1) x - φ j x) + w0 * Δ (φ j) x + w1 * Δ (φ (j + 1)) x|
                ≤ (|C_v| * (1 + ‖x‖ ^ 2) ^ N_v) *
                    (2 * C_χ * Δ_M * Real.exp (-α_χ * ‖x‖ ^ 2) +
                      2 * C_χ * (Metric.ball (0 : EuclideanSpace ℝ (Fin d))
                        ((r_seq k : ℝ) + 1))ᶜ.indicator (fun y => Real.exp (-α_χ * ‖y‖ ^ 2)) x) :=
                  mul_le_mul ha (hpt_x x) (abs_nonneg _) (by positivity)
              _ = 2 * |C_v| * C_χ * Δ_M * ((1 + ‖x‖ ^ 2) ^ N_v * Real.exp (-α_χ * ‖x‖ ^ 2)) +
                    2 * |C_v| * C_χ *
                      ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((r_seq k : ℝ) + 1))ᶜ.indicator
                        (fun y => (1 + ‖y‖ ^ 2) ^ N_v * Real.exp (-α_χ * ‖y‖ ^ 2)) x) := by
                  by_cases hx : x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d))
                      ((r_seq k : ℝ) + 1))ᶜ <;> simp [hx] <;> ring
        _ = 2 * |C_v| * C_χ * (Δ_M * J_full + J_tail (r_seq k)) := by
            rw [integral_add (hdom_int.const_mul _) (htail_int.const_mul _),
              integral_const_mul, integral_const_mul]
            dsimp only [J_full, J_tail]; ring
    have hfin_I : nnvolume (Set.Ioc (weakTimeGrid t (M_seq k) j)
        (weakTimeGrid t (M_seq k) (j + 1))) < ⊤ := by
      rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top
    calc |∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
            (cM * ((∫ x, v r x * φ (j + 1) x) - (∫ x, v r x * φ j x)) +
              ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM) *
                  (∫ x, v r x * Δ (φ j) x) +
                (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM) *
                  (∫ x, v r x * Δ (φ (j + 1)) x))) ∂nnvolume|
        ≤ ∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
            |cM * ((∫ x, v r x * φ (j + 1) x) - (∫ x, v r x * φ j x)) +
              ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM) *
                  (∫ x, v r x * Δ (φ j) x) +
                (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM) *
                  (∫ x, v r x * Δ (φ (j + 1)) x))| ∂nnvolume := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun r : ℝ≥0 =>
              cM * ((∫ x, v r x * φ (j + 1) x) - (∫ x, v r x * φ j x)) +
                ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM) *
                    (∫ x, v r x * Δ (φ j) x) +
                  (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM) *
                    (∫ x, v r x * Δ (φ (j + 1)) x)))
      _ ≤ ∫ _ in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
            (2 * |C_v| * C_χ * (Δ_M * J_full + J_tail (r_seq k))) ∂nnvolume :=
          setIntegral_mono_on ((hint1.const_mul cM).add hint2).abs
            (integrableOn_const (hs := hfin_I.ne)) measurableSet_Ioc hpt_r
      _ = Δ_M * (2 * |C_v| * C_χ * (Δ_M * J_full + J_tail (r_seq k))) := by
          rw [setIntegral_const, Measure.real_def, hmeas_I, smul_eq_mul]
  rw [Real.norm_eq_abs, ← Finset.sum_add_distrib]
  calc |∑ j ∈ range (M_seq k + 1),
          (cM * (∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
              ((∫ x, v r x * φ (j + 1) x) - (∫ x, v r x * φ j x)) ∂nnvolume) +
            (∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
              ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM) *
                  (∫ x, v r x * Δ (φ j) x) +
                (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM) *
                  (∫ x, v r x * Δ (φ (j + 1)) x)) ∂nnvolume))|
      ≤ ∑ j ∈ range (M_seq k + 1),
          |cM * (∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
              ((∫ x, v r x * φ (j + 1) x) - (∫ x, v r x * φ j x)) ∂nnvolume) +
            (∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
              ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM) *
                  (∫ x, v r x * Δ (φ j) x) +
                (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM) *
                  (∫ x, v r x * Δ (φ (j + 1)) x)) ∂nnvolume)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ range (M_seq k + 1),
          (Δ_M * (2 * |C_v| * C_χ * (Δ_M * J_full + J_tail (r_seq k)))) :=
        Finset.sum_le_sum hterm_bd
    _ = B_err k := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        dsimp only [B_err, Δ_M]
        field_simp [hM_ne]


end DetTimeCancel

end ProbabilityTheory
