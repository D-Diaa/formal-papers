module

public import PaperLib.Probability.Concentration.KmtSmoothTree

/-!
# Stage 2 Dyadic Tree Coupling: Truncated Quadratic Potential and Bad-Event Decay

This module provides the tail and bad-event estimates for the Stage 2 Gaussian-mixture KMT dyadic
tree coupling constructed in `KmtSmoothTree.lean`:

* `truncQuad`: truncated quadratic potential `min (s ^ 2) ((c * n) ^ 2) / n`, with Cramér Chernoff
  tail bounds (`measure_abs_sum_ge_le_of_kmtTiltParams`) and a uniform discrete-shell
  exponential-moment bound (`lintegral_exp_truncQuad_le`).
* `stage2GoodEvent`: moderate-deviation and Gaussian-presence event at dyadic level `m + 1`, with
  exponentially decaying bad-event probability (`measure_stage2GoodEvent_compl_le`), convexity
  a priori bounds, a uniform 3-factor AM-GM bad-event lintegral bound
  (`stage2BridgeKernel_bad_step_le`), and a finite base-case bound (`stage2BridgeKernel_base_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory PaperLib.Probability Set Filter
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### Section 1: Truncated Quadratic Potential and Cramér Shell Bound -/

section TruncQuadMoment

/-- Truncated quadratic potential `min (s ^ 2) ((c * n) ^ 2) / n` for Stage 2 dyadic induction. -/
noncomputable def truncQuad (c : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  min (s ^ 2) ((c * (n : ℝ)) ^ 2) / (n : ℝ)

lemma truncQuad_def (c : ℝ) (n : ℕ) (s : ℝ) :
    truncQuad c n s = min (s ^ 2) ((c * (n : ℝ)) ^ 2) / (n : ℝ) := rfl

lemma truncQuad_neg (c : ℝ) (n : ℕ) (s : ℝ) :
    truncQuad c n (-s) = truncQuad c n s := by
  simp [truncQuad]

lemma truncQuad_nonneg (c : ℝ) (n : ℕ) (s : ℝ) : 0 ≤ truncQuad c n s := by
  rw [truncQuad_def]
  exact div_nonneg (le_min (sq_nonneg s) (sq_nonneg _)) (Nat.cast_nonneg n)

lemma truncQuad_le_sq_div (c : ℝ) (n : ℕ) (s : ℝ) :
    truncQuad c n s ≤ s ^ 2 / (n : ℝ) := by
  rw [truncQuad_def]
  exact div_le_div_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)

lemma truncQuad_le_mul (c : ℝ) {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    truncQuad c n s ≤ c ^ 2 * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [truncQuad_def]
  calc min (s ^ 2) ((c * (n : ℝ)) ^ 2) / (n : ℝ)
      ≤ (c * (n : ℝ)) ^ 2 / (n : ℝ) := div_le_div_of_nonneg_right (min_le_right _ _) hn_pos.le
    _ = c ^ 2 * (n : ℝ) := by field_simp [hn_pos.ne']

lemma truncQuad_eq_sq_div {c : ℝ} {n : ℕ} {s : ℝ} (hs : |s| ≤ c * (n : ℝ)) :
    truncQuad c n s = s ^ 2 / (n : ℝ) := by
  rw [truncQuad_def]
  have hsq : s ^ 2 ≤ (c * (n : ℝ)) ^ 2 := by
    rw [← sq_abs s]
    exact sq_le_sq' (by nlinarith [abs_nonneg s, Nat.cast_nonneg (α := ℝ) n]) hs
  rw [min_eq_left hsq]

lemma measurable_truncQuad (c : ℝ) (n : ℕ) : Measurable (truncQuad c n) := by
  unfold truncQuad
  fun_prop

/-- Cramér MGF bound for i.i.d. sums under `KmtTiltParams`: for `|h| ≤ min P.h₁ (3 / P.C₃)`,
`∫⁻ exp (h * ∑ x_i) ≤ exp (n * h ^ 2)`. -/
lemma lintegral_exp_sum_le_of_kmtTiltParams {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (P : KmtTiltParams μ) (n : ℕ) {h : ℝ} (hh : |h| ≤ min P.h₁ (3 / P.C₃)) :
    ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (Real.exp (h * ∑ i : Fin n, x i))
        ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * h ^ 2)) := by
  have hh1 : |h| ≤ P.h₁ := hh.trans (min_le_left _ _)
  have hh2 : |h| ≤ 3 / P.C₃ := hh.trans (min_le_right _ _)
  have hmem : h ∈ integrableExpSet id μ := interior_subset (P.mem_interior h hh1)
  have hint : Integrable (fun x : ℝ ↦ Real.exp (h * x)) μ := by
    simpa [integrableExpSet] using hmem
  have hmgf_pos : 0 < mgf id μ h := mgf_pos' (IsProbabilityMeasure.ne_zero μ) hint
  have hC3_pos : 0 < P.C₃ := lt_of_lt_of_le zero_lt_one P.C₃_ge_one
  have hcgf_le : cgf id μ h ≤ h ^ 2 := by
    have h1 := (abs_le.mp (P.cgf_sub_le h hh1)).2
    have hcube : |h| ^ 3 = |h| * h ^ 2 := by
      rw [pow_succ', sq_abs]
    have h2 : (P.C₃ / 6) * |h| ^ 3 ≤ h ^ 2 / 2 := by
      rw [hcube]
      calc (P.C₃ / 6) * (|h| * h ^ 2)
          ≤ (P.C₃ / 6) * ((3 / P.C₃) * h ^ 2) := by gcongr
        _ = h ^ 2 / 2 := by field_simp [hC3_pos.ne']; ring
    linarith
  have hmgf_le : mgf id μ h ≤ Real.exp (h ^ 2) := by
    rw [← Real.exp_log hmgf_pos]
    exact Real.exp_le_exp.mpr hcgf_le
  have hsingle : ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (h * y)) ∂μ ≤
      ENNReal.ofReal (Real.exp (h ^ 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hmgf_le
  have hprod : (fun x : Fin n → ℝ ↦ ENNReal.ofReal (Real.exp (h * ∑ i : Fin n, x i))) =
      fun x ↦ ∏ i : Fin n, ENNReal.ofReal (Real.exp (h * x i)) := by
    ext x
    rw [Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  rw [hprod, lintegral_pi_prod_fin (fun _ ↦ μ) (fun _ y ↦ ENNReal.ofReal (Real.exp (h * y)))
    (fun _ ↦ by fun_prop)]
  calc ∏ _i : Fin n, ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (h * y)) ∂μ
      ≤ ∏ _i : Fin n, ENNReal.ofReal (Real.exp (h ^ 2)) :=
        Finset.prod_le_prod fun _ _ ↦ hsingle
    _ = ENNReal.ofReal (Real.exp ((n : ℝ) * h ^ 2)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]

/-- Cramér two-sided moderate-deviation Chernoff tail bound under `KmtTiltParams`. -/
lemma measure_abs_sum_ge_le_of_kmtTiltParams {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (P : KmtTiltParams μ) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht0 : 0 ≤ t)
    (ht_le : t ≤ 2 * min P.h₁ (3 / P.C₃) * (n : ℝ)) :
    (Measure.pi fun _ : Fin n ↦ μ) {x : Fin n → ℝ | t ≤ |∑ i : Fin n, x i|} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (4 * (n : ℝ)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set h : ℝ := t / (2 * (n : ℝ))
  have hh0 : 0 ≤ h := div_nonneg ht0 (by positivity)
  have hh_le : |h| ≤ min P.h₁ (3 / P.C₃) := by
    rw [abs_of_nonneg hh0, div_le_iff₀ (by positivity)]
    linarith
  have hneg_le : |-h| ≤ min P.h₁ (3 / P.C₃) := by rwa [abs_neg]
  have htail (s : ℝ) (hs : |s| ≤ min P.h₁ (3 / P.C₃)) (hs_eq : |s| = h) :
      (Measure.pi fun _ : Fin n ↦ μ) {x : Fin n → ℝ | h * t ≤ s * ∑ i : Fin n, x i} ≤
        ENNReal.ofReal (Real.exp (-(t ^ 2) / (4 * (n : ℝ)))) := by
    let c := ENNReal.ofReal (Real.exp (h * t))
    have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    have hc_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
    have hmarkov : c * (Measure.pi fun _ : Fin n ↦ μ)
          {x : Fin n → ℝ | h * t ≤ s * ∑ i : Fin n, x i} ≤
        ENNReal.ofReal (Real.exp ((n : ℝ) * s ^ 2)) := by
      have hsub : {x : Fin n → ℝ | h * t ≤ s * ∑ i : Fin n, x i} ⊆
          {x : Fin n → ℝ | c ≤ ENNReal.ofReal (Real.exp (s * ∑ i : Fin n, x i))} :=
        fun x hx ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hx)
      refine (mul_le_mul_right (measure_mono hsub) c).trans ?_
      have hm : Measurable (fun x : Fin n → ℝ ↦
          ENNReal.ofReal (Real.exp (s * ∑ i : Fin n, x i))) :=
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)))
      exact (mul_meas_ge_le_lintegral₀ hm.aemeasurable c).trans
        (lintegral_exp_sum_le_of_kmtTiltParams P n hs)
    have hsq_eq : s ^ 2 = h ^ 2 := by rw [← sq_abs s, hs_eq]
    have hexp_eq : (n : ℝ) * s ^ 2 - h * t = -(t ^ 2) / (4 * (n : ℝ)) := by
      rw [hsq_eq]; dsimp only [h]; field_simp [hn_pos.ne']; ring
    have hmul : c * (Measure.pi fun _ : Fin n ↦ μ)
          {x : Fin n → ℝ | h * t ≤ s * ∑ i : Fin n, x i} ≤
        c * ENNReal.ofReal (Real.exp (-(t ^ 2) / (4 * (n : ℝ)))) := by
      refine hmarkov.trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      linarith
    calc (Measure.pi fun _ : Fin n ↦ μ) {x : Fin n → ℝ | h * t ≤ s * ∑ i : Fin n, x i}
        = c⁻¹ * (c * (Measure.pi fun _ : Fin n ↦ μ)
            {x : Fin n → ℝ | h * t ≤ s * ∑ i : Fin n, x i}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc_pos.ne' hc_top, one_mul]
      _ ≤ c⁻¹ * (c * ENNReal.ofReal (Real.exp (-(t ^ 2) / (4 * (n : ℝ))))) :=
          mul_le_mul_right hmul c⁻¹
      _ = ENNReal.ofReal (Real.exp (-(t ^ 2) / (4 * (n : ℝ)))) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc_pos.ne' hc_top, one_mul]
  have hunion : {x : Fin n → ℝ | t ≤ |∑ i : Fin n, x i|} ⊆
      {x : Fin n → ℝ | h * t ≤ h * ∑ i : Fin n, x i} ∪
      {x : Fin n → ℝ | h * t ≤ (-h) * ∑ i : Fin n, x i} := by
    intro x hx
    simp only [Set.mem_ofPred, Set.mem_union] at hx ⊢
    rcases le_abs.mp hx with h1 | h2
    · left; exact mul_le_mul_of_nonneg_left h1 hh0
    · right
      have : h * t ≤ h * -(∑ i : Fin n, x i) := mul_le_mul_of_nonneg_left h2 hh0
      linarith
  have h1 := htail h hh_le (abs_of_nonneg hh0)
  have h2 := htail (-h) hneg_le (by rw [abs_neg, abs_of_nonneg hh0])
  calc (Measure.pi fun _ : Fin n ↦ μ) {x : Fin n → ℝ | t ≤ |∑ i : Fin n, x i|}
      ≤ (Measure.pi fun _ : Fin n ↦ μ)
          ({x : Fin n → ℝ | h * t ≤ h * ∑ i : Fin n, x i} ∪
           {x : Fin n → ℝ | h * t ≤ (-h) * ∑ i : Fin n, x i}) := measure_mono hunion
    _ ≤ (Measure.pi fun _ : Fin n ↦ μ) {x : Fin n → ℝ | h * t ≤ h * ∑ i : Fin n, x i} +
        (Measure.pi fun _ : Fin n ↦ μ)
          {x : Fin n → ℝ | h * t ≤ (-h) * ∑ i : Fin n, x i} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / (4 * (n : ℝ)))) +
        ENNReal.ofReal (Real.exp (-(t ^ 2) / (4 * (n : ℝ)))) := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (4 * (n : ℝ)))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

/-- Uniform discrete-shell exponential-moment bound for the truncated quadratic potential
`truncQuad c n (∑ i, x i)` under `KmtTiltParams`. -/
lemma lintegral_exp_truncQuad_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (P : KmtTiltParams μ) {c β : ℝ} (hc0 : 0 < c) (hc_le : c ≤ 2 * min P.h₁ (3 / P.C₃))
    (hβ0 : 0 ≤ β) (hβ_le : β ≤ 1 / 32) {n : ℕ} (hn : 1 ≤ n) :
    ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (Real.exp (β * truncQuad c n (∑ i : Fin n, x i)))
        ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
      ENNReal.ofReal (Real.exp 1 + 2 / (1 - Real.exp (-(1 / 8))) + 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set sq : ℝ := Real.sqrt (n : ℝ)
  have hsq_pos : 0 < sq := Real.sqrt_pos.mpr hn_pos
  have hsq_sq : sq ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  set N : ℕ := ⌊c * sq⌋₊
  set μn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  let shellSet (k : ℕ) : Set (Fin n → ℝ) := {x | (k : ℝ) * sq ≤ |∑ i : Fin n, x i|}
  let topSet : Set (Fin n → ℝ) := {x | c * (n : ℝ) ≤ |∑ i : Fin n, x i|}
  have hm_sum : Measurable (fun x : Fin n → ℝ ↦ |∑ i : Fin n, x i|) :=
    continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
  have hm_shell (k : ℕ) : MeasurableSet (shellSet k) :=
    measurableSet_le measurable_const hm_sum
  have hm_top : MeasurableSet topSet := measurableSet_le measurable_const hm_sum
  have hpt (x : Fin n → ℝ) :
      ENNReal.ofReal (Real.exp (β * truncQuad c n (∑ i : Fin n, x i))) ≤
        ENNReal.ofReal (Real.exp 1) +
        (∑ k ∈ Finset.Icc 1 N,
          (shellSet k).indicator
            (fun _ ↦ ENNReal.ofReal (Real.exp (β * ((k + 1 : ℕ) : ℝ) ^ 2))) x) +
        topSet.indicator
          (fun _ ↦ ENNReal.ofReal (Real.exp (β * c ^ 2 * (n : ℝ)))) x := by
    set S : ℝ := ∑ i : Fin n, x i
    by_cases hlow : |S| < sq
    · refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
        (le_trans le_self_add le_self_add)
      have hq : truncQuad c n S ≤ 1 := by
        calc truncQuad c n S ≤ S ^ 2 / (n : ℝ) := truncQuad_le_sq_div c n S
          _ = |S| ^ 2 / sq ^ 2 := by rw [sq_abs, hsq_sq]
          _ ≤ sq ^ 2 / sq ^ 2 := by gcongr
          _ = 1 := div_self (pow_ne_zero 2 hsq_pos.ne')
      nlinarith [truncQuad_nonneg c n S]
    · replace hlow : sq ≤ |S| := not_lt.mp hlow
      by_cases hhi : |S| < c * (n : ℝ)
      · set k : ℕ := ⌊|S| / sq⌋₊
        have hk1 : 1 ≤ k := Nat.le_floor (by simpa using (one_le_div hsq_pos).mpr hlow)
        have hkN : k ≤ N := by
          refine Nat.floor_mono ?_
          rw [div_le_iff₀ hsq_pos]
          calc |S| ≤ c * (n : ℝ) := hhi.le
            _ = c * sq * sq := by rw [← hsq_sq]; ring
        have hk_mem : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hk1, hkN⟩
        have hx_shell : x ∈ shellSet k := by
          change (k : ℝ) * sq ≤ |S|
          rw [← le_div_iff₀ hsq_pos]
          exact Nat.floor_le (div_nonneg (abs_nonneg S) hsq_pos.le)
        have hS_lt : |S| < ((k + 1 : ℕ) : ℝ) * sq := by
          rw [← div_lt_iff₀ hsq_pos]
          simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (|S| / sq)
        have hq : truncQuad c n S ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
          calc truncQuad c n S ≤ S ^ 2 / (n : ℝ) := truncQuad_le_sq_div c n S
            _ = (|S| / sq) ^ 2 := by rw [div_pow, sq_abs, hsq_sq]
            _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
                have hdiv : |S| / sq ≤ ((k + 1 : ℕ) : ℝ) :=
                  (div_le_iff₀ hsq_pos).mpr hS_lt.le
                exact sq_le_sq' (by linarith [div_nonneg (abs_nonneg S) hsq_pos.le]) hdiv
        have hterm : ENNReal.ofReal (Real.exp (β * truncQuad c n S)) ≤
            (shellSet k).indicator
              (fun _ ↦ ENNReal.ofReal (Real.exp (β * ((k + 1 : ℕ) : ℝ) ^ 2))) x := by
          rw [Set.indicator_of_mem hx_shell]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hq hβ0))
        have hsum := Finset.single_le_sum (f := fun j ↦ (shellSet j).indicator
          (fun _ ↦ ENNReal.ofReal (Real.exp (β * ((j + 1 : ℕ) : ℝ) ^ 2))) x)
          (fun _ _ ↦ bot_le) hk_mem
        exact (hterm.trans hsum).trans (le_trans le_add_self le_self_add)
      · replace hhi : c * (n : ℝ) ≤ |S| := not_lt.mp hhi
        have hx_top : x ∈ topSet := hhi
        have hq : truncQuad c n S ≤ c ^ 2 * (n : ℝ) := truncQuad_le_mul c hn S
        have hterm : ENNReal.ofReal (Real.exp (β * truncQuad c n S)) ≤
            topSet.indicator
              (fun _ ↦ ENNReal.ofReal (Real.exp (β * c ^ 2 * (n : ℝ)))) x := by
          rw [Set.indicator_of_mem hx_top]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have := mul_le_mul_of_nonneg_left hq hβ0
          linarith
        exact hterm.trans le_add_self
  have hm_mid : Measurable (fun x : Fin n → ℝ ↦
      ∑ k ∈ Finset.Icc 1 N, (shellSet k).indicator
        (fun _ ↦ ENNReal.ofReal (Real.exp (β * ((k + 1 : ℕ) : ℝ) ^ 2))) x) :=
    Finset.measurable_sum _ fun k _ ↦ measurable_const.indicator (hm_shell k)
  have hm_lhs : Measurable (fun x : Fin n → ℝ ↦
      ENNReal.ofReal (Real.exp 1) +
      ∑ k ∈ Finset.Icc 1 N, (shellSet k).indicator
        (fun _ ↦ ENNReal.ofReal (Real.exp (β * ((k + 1 : ℕ) : ℝ) ^ 2))) x) :=
    measurable_const.add hm_mid
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left hm_lhs, lintegral_add_left measurable_const,
    lintegral_const, measure_univ, mul_one,
    lintegral_finsetSum _ fun k _ ↦ measurable_const.indicator (hm_shell k),
    lintegral_indicator hm_top, setLIntegral_const]
  have hshell_bound : ∑ k ∈ Finset.Icc 1 N,
        ∫⁻ x, (shellSet k).indicator
          (fun _ ↦ ENNReal.ofReal (Real.exp (β * ((k + 1 : ℕ) : ℝ) ^ 2))) x ∂μn ≤
      ENNReal.ofReal (2 / (1 - Real.exp (-(1 / 8)))) := by
    set r : ℝ := Real.exp (-(1 / 8))
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hterm_le (k : ℕ) (hk : k ∈ Finset.Icc 1 N) :
        ∫⁻ x, (shellSet k).indicator
          (fun _ ↦ ENNReal.ofReal (Real.exp (β * ((k + 1 : ℕ) : ℝ) ^ 2))) x ∂μn ≤
        ENNReal.ofReal (2 * r ^ k) := by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
      rw [lintegral_indicator (hm_shell k), setLIntegral_const]
      have ht_le : (k : ℝ) * sq ≤ 2 * min P.h₁ (3 / P.C₃) * (n : ℝ) := by
        have hk_real : (k : ℝ) ≤ c * sq :=
          (Nat.cast_le.mpr hkN).trans (Nat.floor_le (mul_nonneg hc0.le hsq_pos.le))
        calc (k : ℝ) * sq ≤ (c * sq) * sq := mul_le_mul_of_nonneg_right hk_real hsq_pos.le
          _ = c * (n : ℝ) := by rw [mul_assoc, ← pow_two, hsq_sq]
          _ ≤ 2 * min P.h₁ (3 / P.C₃) * (n : ℝ) := by gcongr
      have hmeas := measure_abs_sum_ge_le_of_kmtTiltParams P hn
        (mul_nonneg (Nat.cast_nonneg k) hsq_pos.le) ht_le
      refine (mul_le_mul_right hmeas _).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hrk : r ^ k = Real.exp (-((k : ℝ) / 8)) := by
        dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hrk, show Real.exp (β * ((k + 1 : ℕ) : ℝ) ^ 2) *
          (2 * Real.exp (-((k : ℝ) * sq) ^ 2 / (4 * (n : ℝ)))) =
          2 * Real.exp (β * ((k + 1 : ℕ) : ℝ) ^ 2 - ((k : ℝ) * sq) ^ 2 / (4 * (n : ℝ))) by
        rw [← mul_assoc, mul_comm _ 2, mul_assoc, ← Real.exp_add]; congr 2; ring]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hksq : ((k : ℝ) * sq) ^ 2 / (4 * (n : ℝ)) = (k : ℝ) ^ 2 / 4 := by
        rw [mul_pow, hsq_sq]; field_simp [hn_pos.ne']
      rw [hksq]
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hkp1 : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by
        push_cast; nlinarith
      have hk_le_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      nlinarith
    calc ∑ k ∈ Finset.Icc 1 N,
            ∫⁻ x, (shellSet k).indicator
              (fun _ ↦ ENNReal.ofReal (Real.exp (β * ((k + 1 : ℕ) : ℝ) ^ 2))) x ∂μn
        ≤ ∑ k ∈ Finset.Icc 1 N, ENNReal.ofReal (2 * r ^ k) :=
          Finset.sum_le_sum hterm_le
      _ = ENNReal.ofReal (∑ k ∈ Finset.Icc 1 N, 2 * r ^ k) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
      _ ≤ ENNReal.ofReal (2 / (1 - r)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hsub : Finset.Icc 1 N ⊆ Finset.range (N + 1) := by
            intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
          have hsum_le : ∑ k ∈ Finset.Icc 1 N, 2 * r ^ k ≤
              ∑ k ∈ Finset.range (N + 1), 2 * r ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
          have hgeom : ∑ k ∈ Finset.range (N + 1), r ^ k = (1 - r ^ (N + 1)) / (1 - r) := by
            have := geom_sum_eq (ne_of_lt hr_lt1) (N + 1)
            have h1 : (r ^ (N + 1) - 1) / (r - 1) = (1 - r ^ (N + 1)) / (1 - r) := by
              have hne1 : r - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hr_lt1)
              have hne2 : 1 - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr_lt1)
              field_simp [hne1, hne2]; ring
            linarith
          calc ∑ k ∈ Finset.Icc 1 N, 2 * r ^ k
              ≤ ∑ k ∈ Finset.range (N + 1), 2 * r ^ k := hsum_le
            _ = 2 * ∑ k ∈ Finset.range (N + 1), r ^ k := (Finset.mul_sum _ _ _).symm
            _ = 2 * ((1 - r ^ (N + 1)) / (1 - r)) := by rw [hgeom]
            _ ≤ 2 * (1 / (1 - r)) := by
                have hpow_nn : 0 ≤ r ^ (N + 1) := pow_nonneg hr_pos.le _
                have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt1
                gcongr; linarith
            _ = 2 / (1 - r) := by ring
  have htop_bound :
      ENNReal.ofReal (Real.exp (β * c ^ 2 * (n : ℝ))) * μn topSet ≤ ENNReal.ofReal 2 := by
    have hmeas := measure_abs_sum_ge_le_of_kmtTiltParams P hn
      (mul_nonneg hc0.le hn_pos.le) (mul_le_mul_of_nonneg_right hc_le hn_pos.le)
    refine (mul_le_mul_right hmeas _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsimp : -(c * (n : ℝ)) ^ 2 / (4 * (n : ℝ)) = -(c ^ 2 * (n : ℝ)) / 4 := by
      field_simp [hn_pos.ne']
    rw [hsimp, show Real.exp (β * c ^ 2 * (n : ℝ)) * (2 * Real.exp (-(c ^ 2 * (n : ℝ)) / 4)) =
        2 * Real.exp ((β - 1 / 4) * c ^ 2 * (n : ℝ)) by
      rw [← mul_assoc, mul_comm _ 2, mul_assoc, ← Real.exp_add]; congr 2; ring]
    have hexp_le1 : Real.exp ((β - 1 / 4) * c ^ 2 * (n : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hc2n : 0 ≤ c ^ 2 * (n : ℝ) := by positivity
      nlinarith
    linarith
  have hden_pos : 0 < 1 - Real.exp (-(1 / 8)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  calc ENNReal.ofReal (Real.exp 1) +
        (∑ k ∈ Finset.Icc 1 N,
          ∫⁻ x, (shellSet k).indicator
            (fun _ ↦ ENNReal.ofReal (Real.exp (β * ((k + 1 : ℕ) : ℝ) ^ 2))) x ∂μn) +
        ENNReal.ofReal (Real.exp (β * c ^ 2 * (n : ℝ))) * μn topSet
      ≤ ENNReal.ofReal (Real.exp 1) +
          ENNReal.ofReal (2 / (1 - Real.exp (-(1 / 8)))) + ENNReal.ofReal 2 :=
        add_le_add (add_le_add le_rfl hshell_bound) htop_bound
    _ = ENNReal.ofReal (Real.exp 1 + 2 / (1 - Real.exp (-(1 / 8))) + 2) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by norm_num)]

end TruncQuadMoment

/-! ### Section 2: Good/Bad Event Decay, A Priori Bounds, and Bad-Event AM-GM -/

section Stage2GoodBad

/-- Good moderate-deviation and Gaussian-presence event at dyadic level `m + 1`. -/
def stage2GoodEvent (c₀ c₁ : ℝ) (m : ℕ) : Set (Fin (2 ^ (m + 1)) → ℝ × Bool) :=
  {z | dyadicLeft m z ∈ gaussianComponentEvent (2 ^ m) ∧
       dyadicRight m z ∈ gaussianComponentEvent (2 ^ m) ∧
       |sumFst (2 ^ m) (dyadicLeft m z) + sumFst (2 ^ m) (dyadicRight m z)| ≤
         c₀ * ((2 ^ m : ℕ) : ℝ) ∧
       |sumFst (2 ^ m) (dyadicLeft m z) - sumFst (2 ^ m) (dyadicRight m z)| ≤
         c₁ * ((2 ^ m : ℕ) : ℝ)}

lemma mem_stage2GoodEvent_iff {c₀ c₁ : ℝ} {m : ℕ} {z : Fin (2 ^ (m + 1)) → ℝ × Bool} :
    z ∈ stage2GoodEvent c₀ c₁ m ↔
      dyadicLeft m z ∈ gaussianComponentEvent (2 ^ m) ∧
      dyadicRight m z ∈ gaussianComponentEvent (2 ^ m) ∧
      |sumFst (2 ^ m) (dyadicLeft m z) + sumFst (2 ^ m) (dyadicRight m z)| ≤
        c₀ * ((2 ^ m : ℕ) : ℝ) ∧
      |sumFst (2 ^ m) (dyadicLeft m z) - sumFst (2 ^ m) (dyadicRight m z)| ≤
        c₁ * ((2 ^ m : ℕ) : ℝ) := Iff.rfl

lemma measurableSet_stage2GoodEvent (c₀ c₁ : ℝ) (m : ℕ) :
    MeasurableSet (stage2GoodEvent c₀ c₁ m) := by
  have hsL : Measurable (fun z : Fin (2 ^ (m + 1)) → ℝ × Bool ↦
      sumFst (2 ^ m) (dyadicLeft m z)) :=
    (measurable_sumFst (2 ^ m)).comp (measurable_dyadicLeft m)
  have hsR : Measurable (fun z : Fin (2 ^ (m + 1)) → ℝ × Bool ↦
      sumFst (2 ^ m) (dyadicRight m z)) :=
    (measurable_sumFst (2 ^ m)).comp (measurable_dyadicRight m)
  have heq : stage2GoodEvent c₀ c₁ m =
      ((dyadicLeft m ⁻¹' gaussianComponentEvent (2 ^ m)) ∩
        (dyadicRight m ⁻¹' gaussianComponentEvent (2 ^ m))) ∩
      ({z | |sumFst (2 ^ m) (dyadicLeft m z) + sumFst (2 ^ m) (dyadicRight m z)| ≤
          c₀ * ((2 ^ m : ℕ) : ℝ)} ∩
       {z | |sumFst (2 ^ m) (dyadicLeft m z) - sumFst (2 ^ m) (dyadicRight m z)| ≤
          c₁ * ((2 ^ m : ℕ) : ℝ)}) := by
    ext z; simp [stage2GoodEvent, and_assoc]
  rw [heq]
  exact ((measurable_dyadicLeft m (measurableSet_gaussianComponentEvent (2 ^ m))).inter
      (measurable_dyadicRight m (measurableSet_gaussianComponentEvent (2 ^ m)))).inter
    ((measurableSet_le (continuous_abs.measurable.comp (hsL.add hsR)) measurable_const).inter
     (measurableSet_le (continuous_abs.measurable.comp (hsL.sub hsR)) measurable_const))

/-- Projecting `M.νPair ^ n` onto the first coordinate preserves measure to `M.ν' ^ n`. -/
lemma measurePreserving_pi_fst {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (n : ℕ) :
    MeasurePreserving (fun z : Fin n → ℝ × Bool ↦ fun i : Fin n ↦ (z i).1)
      (Measure.pi fun _ : Fin n ↦ M.νPair) (Measure.pi fun _ : Fin n ↦ M.ν') := by
  refine ⟨measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i), ?_⟩
  have h1 := Measure.pi_map_pi (μ := fun _ : Fin n ↦ M.νPair) (f := fun _ : Fin n ↦ Prod.fst)
    (fun _ ↦ measurable_fst.aemeasurable)
  simpa only [GaussianMixtureTruncation.νPair_map_fst] using h1

/-- Exponential decay of the bad event `(stage2GoodEvent c₀ c₁ m)ᶜ` at rate
`γ = min (Real.log 4 / 2) (min (c₀ ^ 2 / 16) (c₁ ^ 2 / 32))`. -/
lemma measure_stage2GoodEvent_compl_le {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (hpS : 3 / 4 ≤ M.pS) (P : KmtTiltParams M.ν')
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ 2 * min P.h₁ (3 / P.C₃))
    (hc₁ : 0 < c₁) (hc₁_le : c₁ ≤ 2 * min P.h₁ (3 / P.C₃)) (m : ℕ) :
    let γ : ℝ := min (Real.log 4 / 2) (min (c₀ ^ 2 / 16) (c₁ ^ 2 / 32))
    (Measure.pi fun _ : Fin (2 ^ (m + 1)) ↦ M.νPair) (stage2GoodEvent c₀ c₁ m)ᶜ ≤
      ENNReal.ofReal (8 * Real.exp (-γ * ((2 ^ (m + 1) : ℕ) : ℝ))) := by
  intro γ
  set k : ℕ := 2 ^ m
  set n : ℕ := 2 ^ (m + 1)
  have hk1 : 1 ≤ k := Nat.one_le_two_pow
  have hn1 : 1 ≤ n := Nat.one_le_two_pow
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_eq : (n : ℝ) = 2 * (k : ℝ) := by
    dsimp only [n, k]; rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
  have hγ1 : γ ≤ Real.log 4 / 2 := min_le_left _ _
  have hγ2 : γ ≤ c₀ ^ 2 / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hγ3 : γ ≤ c₁ ^ 2 / 32 := (min_le_right _ _).trans (min_le_right _ _)
  set μn : Measure (Fin n → ℝ × Bool) := Measure.pi fun _ : Fin n ↦ M.νPair
  set μk : Measure (Fin k → ℝ × Bool) := Measure.pi fun _ : Fin k ↦ M.νPair
  have hmp_split : MeasurePreserving (dyadicSplitEquiv m) μn (μk.prod μk) :=
    measurePreserving_dyadicSplitEquiv M.νPair m
  have hmpL : MeasurePreserving (dyadicLeft m) μn μk :=
    (measurePreserving_fst (μ := μk) (ν := μk)).comp hmp_split
  have hmpR : MeasurePreserving (dyadicRight m) μn μk :=
    (measurePreserving_snd (μ := μk) (ν := μk)).comp hmp_split
  let B1 : Set (Fin n → ℝ × Bool) := dyadicLeft m ⁻¹' (gaussianComponentEvent k)ᶜ
  let B2 : Set (Fin n → ℝ × Bool) := dyadicRight m ⁻¹' (gaussianComponentEvent k)ᶜ
  let B3 : Set (Fin n → ℝ × Bool) := {z | c₀ * (k : ℝ) ≤ |sumFst n z|}
  let B4L : Set (Fin n → ℝ × Bool) :=
    {z | (c₁ / 2) * (k : ℝ) ≤ |sumFst k (dyadicLeft m z)|}
  let B4R : Set (Fin n → ℝ × Bool) :=
    {z | (c₁ / 2) * (k : ℝ) ≤ |sumFst k (dyadicRight m z)|}
  have hsub : (stage2GoodEvent c₀ c₁ m)ᶜ ⊆ B1 ∪ (B2 ∪ (B3 ∪ (B4L ∪ B4R))) := by
    intro z hz
    simp only [Set.mem_compl_iff, mem_stage2GoodEvent_iff, not_and_or, not_le] at hz
    rcases hz with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · refine Or.inr (Or.inr (Or.inl ?_))
      change c₀ * (k : ℝ) ≤ |sumFst n z|
      rw [sumFst_succ]
      exact h3.le
    · refine Or.inr (Or.inr (Or.inr ?_))
      have htri : |sumFst k (dyadicLeft m z) - sumFst k (dyadicRight m z)| ≤
          |sumFst k (dyadicLeft m z)| + |sumFst k (dyadicRight m z)| := abs_sub _ _
      by_cases hL : (c₁ / 2) * (k : ℝ) ≤ |sumFst k (dyadicLeft m z)|
      · exact Or.inl hL
      · right
        change (c₁ / 2) * (k : ℝ) ≤ |sumFst k (dyadicRight m z)|
        linarith
  have hB12 : μk (gaussianComponentEvent k)ᶜ ≤ ENNReal.ofReal (Real.exp (-γ * (n : ℝ))) := by
    have hνPair : M.νPair = gaussianMixturePairLaw M.pS M.pB M.μS M.vSNN M.νB := by
      rw [M.νPair_eq, M.gS_eq]; rfl
    have hμk : μk =
        Measure.pi fun _ : Fin k ↦ gaussianMixturePairLaw M.pS M.pB M.μS M.vSNN M.νB := by
      dsimp only [μk]
      exact congrArg Measure.pi (funext fun _ ↦ hνPair)
    have hmk : μk (gaussianComponentEvent k)ᶜ = ENNReal.ofReal (M.pB ^ k) := by
      rw [hμk]
      exact measure_gaussianComponentEvent_compl M.pS M.hpB_pos.le M.μS M.vSNN M.νB k
    rw [hmk]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpB_le : M.pB ≤ (1 / 4 : ℝ) := by linarith [hpS, M.hp_sum]
    have h14 : (1 / 4 : ℝ) = Real.exp (-Real.log 4) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4), one_div]
    calc M.pB ^ k ≤ (1 / 4 : ℝ) ^ k := pow_le_pow_left₀ M.hpB_pos.le hpB_le k
      _ = Real.exp (-(Real.log 4 / 2) * (n : ℝ)) := by
          rw [h14, ← Real.exp_nat_mul, hn_eq]; congr 1; ring
      _ ≤ Real.exp (-γ * (n : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_; nlinarith
  have hB1 : μn B1 ≤ ENNReal.ofReal (Real.exp (-γ * (n : ℝ))) := by
    rw [hmpL.measure_preimage (measurableSet_gaussianComponentEvent k).compl.nullMeasurableSet]
    exact hB12
  have hB2 : μn B2 ≤ ENNReal.ofReal (Real.exp (-γ * (n : ℝ))) := by
    rw [hmpR.measure_preimage (measurableSet_gaussianComponentEvent k).compl.nullMeasurableSet]
    exact hB12
  have hB3 : μn B3 ≤ ENNReal.ofReal (2 * Real.exp (-γ * (n : ℝ))) := by
    have hpre : B3 = (fun z : Fin n → ℝ × Bool ↦ fun i : Fin n ↦ (z i).1) ⁻¹'
        {x : Fin n → ℝ | c₀ * (k : ℝ) ≤ |∑ i : Fin n, x i|} := rfl
    have hms : MeasurableSet {x : Fin n → ℝ | c₀ * (k : ℝ) ≤ |∑ i : Fin n, x i|} :=
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i))
    rw [hpre, (measurePreserving_pi_fst M n).measure_preimage hms.nullMeasurableSet]
    have ht_le : c₀ * (k : ℝ) ≤ 2 * min P.h₁ (3 / P.C₃) * (n : ℝ) := by
      rw [hn_eq]; nlinarith [hc₀_le]
    refine (measure_abs_sum_ge_le_of_kmtTiltParams P hn1 (by positivity) ht_le).trans
      (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hcalc : -(c₀ * (k : ℝ)) ^ 2 / (4 * (n : ℝ)) = -(c₀ ^ 2 / 16) * (n : ℝ) := by
      rw [hn_eq]; field_simp [hk_pos.ne']; ring
    rw [hcalc]; nlinarith
  have hhalf_tail : μk {z : Fin k → ℝ × Bool | (c₁ / 2) * (k : ℝ) ≤ |sumFst k z|} ≤
      ENNReal.ofReal (2 * Real.exp (-γ * (n : ℝ))) := by
    have hpre : {z : Fin k → ℝ × Bool | (c₁ / 2) * (k : ℝ) ≤ |sumFst k z|} =
        (fun z : Fin k → ℝ × Bool ↦ fun i : Fin k ↦ (z i).1) ⁻¹'
          {x : Fin k → ℝ | (c₁ / 2) * (k : ℝ) ≤ |∑ i : Fin k, x i|} := rfl
    have hms : MeasurableSet
        {x : Fin k → ℝ | (c₁ / 2) * (k : ℝ) ≤ |∑ i : Fin k, x i|} :=
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i))
    rw [hpre, (measurePreserving_pi_fst M k).measure_preimage hms.nullMeasurableSet]
    have ht_le : (c₁ / 2) * (k : ℝ) ≤ 2 * min P.h₁ (3 / P.C₃) * (k : ℝ) := by
      nlinarith [hc₁_le]
    refine (measure_abs_sum_ge_le_of_kmtTiltParams P hk1 (by positivity) ht_le).trans
      (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hcalc : -((c₁ / 2) * (k : ℝ)) ^ 2 / (4 * (k : ℝ)) =
        -(c₁ ^ 2 / 32) * (n : ℝ) := by
      rw [hn_eq]; field_simp [hk_pos.ne']; ring
    rw [hcalc]; nlinarith
  have hm_half : MeasurableSet
      {z : Fin k → ℝ × Bool | (c₁ / 2) * (k : ℝ) ≤ |sumFst k z|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_sumFst k))
  have hB4L : μn B4L ≤ ENNReal.ofReal (2 * Real.exp (-γ * (n : ℝ))) := by
    rw [show B4L = dyadicLeft m ⁻¹' {z : Fin k → ℝ × Bool |
        (c₁ / 2) * (k : ℝ) ≤ |sumFst k z|} from rfl,
      hmpL.measure_preimage hm_half.nullMeasurableSet]
    exact hhalf_tail
  have hB4R : μn B4R ≤ ENNReal.ofReal (2 * Real.exp (-γ * (n : ℝ))) := by
    rw [show B4R = dyadicRight m ⁻¹' {z : Fin k → ℝ × Bool |
        (c₁ / 2) * (k : ℝ) ≤ |sumFst k z|} from rfl,
      hmpR.measure_preimage hm_half.nullMeasurableSet]
    exact hhalf_tail
  calc μn (stage2GoodEvent c₀ c₁ m)ᶜ
      ≤ μn (B1 ∪ (B2 ∪ (B3 ∪ (B4L ∪ B4R)))) := measure_mono hsub
    _ ≤ μn B1 + (μn B2 + (μn B3 + (μn B4L + μn B4R))) := by
        refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
        refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
        refine (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
    _ ≤ ENNReal.ofReal (Real.exp (-γ * (n : ℝ))) +
        (ENNReal.ofReal (Real.exp (-γ * (n : ℝ))) +
        (ENNReal.ofReal (2 * Real.exp (-γ * (n : ℝ))) +
        (ENNReal.ofReal (2 * Real.exp (-γ * (n : ℝ))) +
         ENNReal.ofReal (2 * Real.exp (-γ * (n : ℝ)))))) :=
        add_le_add hB1 (add_le_add hB2 (add_le_add hB3 (add_le_add hB4L hB4R)))
    _ = ENNReal.ofReal (8 * Real.exp (-γ * (n : ℝ))) := by
        have hpos : 0 ≤ Real.exp (-γ * (n : ℝ)) := (Real.exp_pos _).le
        repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- Convexity a priori exponential moment bound on `∑ i, |(z i).1|` under `M.νPair ^ n`. -/
lemma lintegral_exp_sum_abs_pi_νPair_le {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (ht₀ : 0 < t₀) (n : ℕ) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s ≤ t₀) :
    ∫⁻ z : Fin n → ℝ × Bool, ENNReal.ofReal (Real.exp (s * ∑ i : Fin n, |(z i).1|))
        ∂(Measure.pi fun _ : Fin n ↦ M.νPair) ≤
      ENNReal.ofReal
        (Real.exp ((n : ℝ) * (s / t₀) * ∫ x, Real.exp (t₀ * |x|) ∂M.ν')) := by
  set Mexp : ℝ := ∫ x, Real.exp (t₀ * |x|) ∂M.ν'
  have hMexp_nn : 0 ≤ Mexp := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hsingle_int : Integrable (fun x : ℝ ↦ Real.exp (s * |x|)) M.ν' := by
    refine M.ν'_exp.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs (abs_nonneg x))
  have hconv (x : ℝ) :
      Real.exp (s * |x|) ≤ (1 - s / t₀) + (s / t₀) * Real.exp (t₀ * |x|) := by
    have ha : 0 ≤ s / t₀ := div_nonneg hs0 ht₀.le
    have h1a : 0 ≤ 1 - s / t₀ := sub_nonneg.mpr ((div_le_one ht₀).mpr hs)
    have hsum : (1 - s / t₀) + s / t₀ = 1 := by ring
    have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (t₀ * |x|)) h1a ha hsum
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
    have heq : s / t₀ * (t₀ * |x|) = s * |x| := by field_simp [ht₀.ne']
    rwa [heq] at hc
  have hint_le : ∫ x, Real.exp (s * |x|) ∂M.ν' ≤ Real.exp ((s / t₀) * Mexp) := by
    have hrhs_int : Integrable
        (fun x : ℝ ↦ (1 - s / t₀) + (s / t₀) * Real.exp (t₀ * |x|)) M.ν' :=
      (integrable_const _).add (M.ν'_exp.const_mul _)
    calc ∫ x, Real.exp (s * |x|) ∂M.ν'
        ≤ ∫ x, ((1 - s / t₀) + (s / t₀) * Real.exp (t₀ * |x|)) ∂M.ν' :=
          integral_mono hsingle_int hrhs_int hconv
      _ = (1 - s / t₀) + (s / t₀) * Mexp := by
          rw [integral_add (integrable_const _) (M.ν'_exp.const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul]
      _ ≤ 1 + (s / t₀) * Mexp := by linarith [div_nonneg hs0 ht₀.le]
      _ ≤ Real.exp ((s / t₀) * Mexp) := by linarith [Real.add_one_le_exp ((s / t₀) * Mexp)]
  have hsingle : ∫⁻ p : ℝ × Bool, ENNReal.ofReal (Real.exp (s * |p.1|)) ∂M.νPair ≤
      ENNReal.ofReal (Real.exp ((s / t₀) * Mexp)) := by
    have hmg : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (s * |x|))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul continuous_abs.measurable))
    have h1 := lintegral_map (μ := M.νPair) hmg measurable_fst
    rw [GaussianMixtureTruncation.νPair_map_fst] at h1
    rw [← h1, ← ofReal_integral_eq_lintegral_ofReal hsingle_int
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hint_le
  have hprod : (fun z : Fin n → ℝ × Bool ↦
        ENNReal.ofReal (Real.exp (s * ∑ i : Fin n, |(z i).1|))) =
      fun z ↦ ∏ i : Fin n, ENNReal.ofReal (Real.exp (s * |(z i).1|)) := by
    ext z
    rw [Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  have hm_pair : Measurable (fun p : ℝ × Bool ↦ ENNReal.ofReal (Real.exp (s * |p.1|))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (continuous_abs.measurable.comp measurable_fst)))
  rw [hprod, lintegral_pi_prod_fin (fun _ ↦ M.νPair)
    (fun _ p ↦ ENNReal.ofReal (Real.exp (s * |p.1|))) (fun _ ↦ hm_pair)]
  calc ∏ _i : Fin n, ∫⁻ p : ℝ × Bool, ENNReal.ofReal (Real.exp (s * |p.1|)) ∂M.νPair
      ≤ ∏ _i : Fin n, ENNReal.ofReal (Real.exp ((s / t₀) * Mexp)) :=
        Finset.prod_le_prod fun _ _ ↦ hsingle
    _ = ENNReal.ofReal (Real.exp ((n : ℝ) * (s / t₀) * Mexp)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_assoc]

/-- Convexity a priori exponential moment bound for `N(0, 1)`:
`∫⁻ exp (s * |x|) ∂N(0, 1) ≤ exp (3 * s)` for all `0 ≤ s ≤ 1`. -/
lemma lintegral_exp_abs_stdGauss_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (s * |x|)) ∂(gaussianReal 0 1) ≤
      ENNReal.ofReal (Real.exp (3 * s)) := by
  have hp : Integrable (fun x : ℝ ↦ Real.exp (1 * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal 1
  have hn : Integrable (fun x : ℝ ↦ Real.exp ((-1) * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal (-1)
  have habs_int : Integrable (fun x : ℝ ↦ Real.exp |x|) (gaussianReal 0 1) := by
    refine (hp.add hn).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    dsimp only [Pi.add_apply]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, one_mul]
      linarith [Real.exp_pos ((-1 : ℝ) * x)]
    · rw [abs_of_nonpos hx, neg_one_mul]
      linarith [Real.exp_pos ((1 : ℝ) * x)]
  have hs_int : Integrable (fun x : ℝ ↦ Real.exp (s * |x|)) (gaussianReal 0 1) := by
    refine habs_int.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg x])
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have h2 : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
      calc (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ)
          ≤ (Real.exp (1 / 2 : ℝ))⁻¹ * Real.exp (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hpos.le
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    linarith
  have hint1 : ∫ x, Real.exp |x| ∂(gaussianReal 0 1) ≤ 4 := by
    have hmgf1 := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := 1)) 1
    have hmgfn := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := 1)) (-1)
    have hp_val : ∫ x, Real.exp (1 * x) ∂(gaussianReal 0 1) = Real.exp (1 / 2 : ℝ) := by
      simpa [mgf] using hmgf1
    have hn_val : ∫ x, Real.exp ((-1) * x) ∂(gaussianReal 0 1) = Real.exp (1 / 2 : ℝ) := by
      simpa [mgf] using hmgfn
    calc ∫ x, Real.exp |x| ∂(gaussianReal 0 1)
        ≤ ∫ x, (Real.exp (1 * x) + Real.exp ((-1) * x)) ∂(gaussianReal 0 1) := by
          refine integral_mono habs_int (hp.add hn) fun x ↦ ?_
          rcases le_total 0 x with hx | hx
          · rw [abs_of_nonneg hx, one_mul]; linarith [Real.exp_pos ((-1 : ℝ) * x)]
          · rw [abs_of_nonpos hx, neg_one_mul]; linarith [Real.exp_pos ((1 : ℝ) * x)]
      _ = 2 * Real.exp (1 / 2 : ℝ) := by rw [integral_add hp hn, hp_val, hn_val]; ring
      _ ≤ 4 := by linarith
  have hconv (x : ℝ) : Real.exp (s * |x|) ≤ (1 - s) + s * Real.exp |x| := by
    have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ |x|)
      (sub_nonneg.mpr hs1) hs0 (by ring)
    simpa [smul_eq_mul] using hc
  rw [← ofReal_integral_eq_lintegral_ofReal hs_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∫ x, Real.exp (s * |x|) ∂(gaussianReal 0 1)
      ≤ ∫ x, ((1 - s) + s * Real.exp |x|) ∂(gaussianReal 0 1) :=
        integral_mono hs_int ((integrable_const _).add (habs_int.const_mul _)) hconv
    _ = (1 - s) + s * ∫ x, Real.exp |x| ∂(gaussianReal 0 1) := by
        rw [integral_add (integrable_const _) (habs_int.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul]
    _ ≤ (1 - s) + s * 4 := by gcongr
    _ = 1 + 3 * s := by ring
    _ ≤ Real.exp (3 * s) := by linarith [Real.add_one_le_exp (3 * s)]

/-- Convexity a priori exponential moment bound on `∑ i, |b i|` under `gaussBridge n`. -/
lemma lintegral_exp_sum_abs_gaussBridge_le {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) :
    ∫⁻ b : Fin n → ℝ, ENNReal.ofReal (Real.exp (s * ∑ i : Fin n, |b i|))
        ∂(gaussBridge n) ≤
      ENNReal.ofReal (Real.exp (6 * s * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf : Measurable (fun b : Fin n → ℝ ↦
      ENNReal.ofReal (Real.exp (s * ∑ i : Fin n, |b i|))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        continuous_abs.measurable.comp (measurable_pi_apply i))))
  have hcm : Measurable (centerVec n) := (centerVecCLM n).continuous.measurable
  rw [gaussBridge_def, lintegral_map hf hcm]
  have hpt (g : Fin n → ℝ) :
      ENNReal.ofReal (Real.exp (s * ∑ i : Fin n, |centerVec n g i|)) ≤
        ∏ i : Fin n, ENNReal.ofReal (Real.exp ((2 * s) * |g i|)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le,
      ← Real.exp_sum, ← Finset.mul_sum]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hsum_le : ∑ i : Fin n, |centerVec n g i| ≤ 2 * ∑ i : Fin n, |g i| := by
      calc ∑ i : Fin n, |centerVec n g i|
          ≤ ∑ i : Fin n, (|g i| + (n : ℝ)⁻¹ * |∑ j : Fin n, g j|) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [centerVec_apply]
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        _ = (∑ i : Fin n, |g i|) + (n : ℝ) * ((n : ℝ)⁻¹ * |∑ j : Fin n, g j|) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
        _ = (∑ i : Fin n, |g i|) + |∑ j : Fin n, g j| := by
            rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
        _ ≤ (∑ i : Fin n, |g i|) + ∑ j : Fin n, |g j| :=
            add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
        _ = 2 * ∑ i : Fin n, |g i| := (two_mul _).symm
    calc s * ∑ i : Fin n, |centerVec n g i|
        ≤ s * (2 * ∑ i : Fin n, |g i|) := mul_le_mul_of_nonneg_left hsum_le hs0
      _ = (2 * s) * ∑ i : Fin n, |g i| := by ring
  refine (lintegral_mono hpt).trans ?_
  have hm_g : Measurable (fun y : ℝ ↦ ENNReal.ofReal (Real.exp ((2 * s) * |y|))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul continuous_abs.measurable))
  have hpi_eq : ∫⁻ g : Fin n → ℝ, ∏ i : Fin n, ENNReal.ofReal (Real.exp ((2 * s) * |g i|))
        ∂(stdGaussPi n) =
      ∏ _i : Fin n, ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp ((2 * s) * |y|)) ∂(gaussianReal 0 1) :=
    lintegral_pi_prod_fin (fun _ ↦ gaussianReal 0 1)
      (fun _ y ↦ ENNReal.ofReal (Real.exp ((2 * s) * |y|))) (fun _ ↦ hm_g)
  rw [hpi_eq]
  calc ∏ _i : Fin n,
          ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp ((2 * s) * |y|)) ∂(gaussianReal 0 1)
      ≤ ∏ _i : Fin n, ENNReal.ofReal (Real.exp (3 * (2 * s))) :=
        Finset.prod_le_prod fun _ _ ↦ lintegral_exp_abs_stdGauss_le (by linarith) (by linarith)
    _ = ENNReal.ofReal (Real.exp (6 * s * (n : ℝ))) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
        congr 2; ring

/-- Crude deterministic bound `|bridgePrefixDev n r x b| ≤ 2 * ∑ |x_i| + ∑ |b_i|`. -/
lemma abs_bridgePrefixDev_le_sum_abs {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n)
    (x b : Fin n → ℝ) :
    |bridgePrefixDev n r x b| ≤ 2 * (∑ i : Fin n, |x i|) + ∑ i : Fin n, |b i| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpref (u : Fin n → ℝ) : |prefixSum n r u| ≤ ∑ i : Fin n, |u i| := by
    rw [prefixSum_def]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_univ_sum_of_nonneg fun i ↦ abs_nonneg (u i))
  have hcoef_nn : 0 ≤ (r : ℝ) / (n : ℝ) := by positivity
  have hcoef_le : (r : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]; exact_mod_cast hr
  rw [bridgePrefixDev_def]
  calc |prefixSum n r x - ((r : ℝ) / (n : ℝ)) * (∑ i, x i) - prefixSum n r b|
      ≤ |prefixSum n r x - ((r : ℝ) / (n : ℝ)) * (∑ i, x i)| + |prefixSum n r b| :=
        abs_sub _ _
    _ ≤ |prefixSum n r x| + |((r : ℝ) / (n : ℝ)) * (∑ i, x i)| + |prefixSum n r b| := by
        linarith [abs_sub (prefixSum n r x) (((r : ℝ) / (n : ℝ)) * ∑ i, x i)]
    _ = |prefixSum n r x| + ((r : ℝ) / (n : ℝ)) * |∑ i, x i| + |prefixSum n r b| := by
        rw [abs_mul, abs_of_nonneg hcoef_nn]
    _ ≤ (∑ i, |x i|) + 1 * (∑ i, |x i|) + ∑ i, |b i| := by
        have h1 := hpref x
        have h2 : ((r : ℝ) / (n : ℝ)) * |∑ i, x i| ≤ 1 * ∑ i, |x i| :=
          mul_le_mul hcoef_le (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
        have h3 := hpref b
        linarith
    _ = 2 * (∑ i, |x i|) + ∑ i, |b i| := by ring

private lemma mul_mul_le_cube_add {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  set M : ℝ := max a (max b c)
  have hM : 0 ≤ M := le_trans ha (le_max_left _ _)
  have haM : a ≤ M := le_max_left _ _
  have hbM : b ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hcM : c ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hprod : a * b * c ≤ M ^ 3 := by
    calc a * b * c ≤ M * M * M :=
          mul_le_mul (mul_le_mul haM hbM hb hM) hcM hc (mul_nonneg hM hM)
      _ = M ^ 3 := by ring
  have hcube : M ^ 3 ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
    have ha3 : 0 ≤ a ^ 3 := pow_nonneg ha 3
    have hb3 : 0 ≤ b ^ 3 := pow_nonneg hb 3
    have hc3 : 0 ≤ c ^ 3 := pow_nonneg hc 3
    dsimp only [M]
    rcases max_choice a (max b c) with h1 | h1
    · rw [h1]; linarith
    · rcases max_choice b c with h2 | h2
      · rw [h1, h2]; linarith
      · rw [h1, h2]; linarith
  exact hprod.trans hcube

/-- Uniform 3-factor AM-GM bound (`≤ 10`) on the bad-event integral at dyadic level `m + 1`. -/
lemma stage2BridgeKernel_bad_step_le {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (hpS : 3 / 4 ≤ M.pS) (ht₀ : 0 < t₀)
    (P : KmtTiltParams M.ν')
    {c₀ c₁ c lam α : ℝ} (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ 2 * min P.h₁ (3 / P.C₃))
    (hc₁ : 0 < c₁) (hc₁_le : c₁ ≤ 2 * min P.h₁ (3 / P.C₃))
    (hlam : 0 < lam) (hα : 0 ≤ α)
    (h6lam : 6 * lam ≤ t₀) (h3lam : 3 * lam ≤ 1 / 2)
    (hγ_x : (6 * lam / t₀) * (∫ x, Real.exp (t₀ * |x|) ∂M.ν') ≤
      min (Real.log 4 / 2) (min (c₀ ^ 2 / 16) (c₁ ^ 2 / 32)) / 2)
    (hγ_b : 18 * lam + 3 * α * c ^ 2 ≤
      min (Real.log 4 / 2) (min (c₀ ^ 2 / 16) (c₁ ^ 2 / 32)) / 2)
    {m r : ℕ} (hr : r ≤ 2 ^ (m + 1)) :
    ∫⁻ z in (stage2GoodEvent c₀ c₁ m)ᶜ,
      (∫⁻ b : Fin (2 ^ (m + 1)) → ℝ,
        ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev (2 ^ (m + 1)) r (fun i ↦ (z i).1) b| +
          α * truncQuad c (2 ^ (m + 1)) (sumFst (2 ^ (m + 1)) z)))
        ∂(stage2BridgeKernel M (m + 1) z))
      ∂(Measure.pi fun _ : Fin (2 ^ (m + 1)) ↦ M.νPair) ≤ ENNReal.ofReal 10 := by
  set n : ℕ := 2 ^ (m + 1)
  have hn1 : 1 ≤ n := Nat.one_le_two_pow
  set nR : ℝ := (n : ℝ)
  set γ : ℝ := min (Real.log 4 / 2) (min (c₀ ^ 2 / 16) (c₁ ^ 2 / 32))
  set μn : Measure (Fin n → ℝ × Bool) := Measure.pi fun _ : Fin n ↦ M.νPair
  set Mexp : ℝ := ∫ x, Real.exp (t₀ * |x|) ∂M.ν'
  have hpt (z : Fin n → ℝ × Bool) (b : Fin n → ℝ) :
      ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev n r (fun i ↦ (z i).1) b| +
          α * truncQuad c n (sumFst n z))) ≤
        ENNReal.ofReal (Real.exp (γ * nR)) +
        ENNReal.ofReal (Real.exp (6 * lam * (∑ i : Fin n, |(z i).1|) - (γ / 2) * nR)) +
        ENNReal.ofReal (Real.exp (3 * lam * (∑ i : Fin n, |b i|) +
          (3 * α * c ^ 2 - γ / 2) * nR)) := by
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdev := abs_bridgePrefixDev_le_sum_abs hn1 hr (fun i ↦ (z i).1) b
    have hq := truncQuad_le_mul c hn1 (sumFst n z)
    have hexp_le : Real.exp (lam * |bridgePrefixDev n r (fun i ↦ (z i).1) b| +
          α * truncQuad c n (sumFst n z)) ≤
        Real.exp ((γ / 3) * nR) *
        Real.exp (2 * lam * (∑ i : Fin n, |(z i).1|) - (γ / 6) * nR) *
        Real.exp (lam * (∑ i : Fin n, |b i|) + (α * c ^ 2 - γ / 6) * nR) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : lam * |bridgePrefixDev n r (fun i ↦ (z i).1) b| ≤
          2 * lam * (∑ i : Fin n, |(z i).1|) + lam * (∑ i : Fin n, |b i|) := by
        have := mul_le_mul_of_nonneg_left hdev hlam.le; linarith
      have h2 : α * truncQuad c n (sumFst n z) ≤ α * c ^ 2 * nR := by
        have := mul_le_mul_of_nonneg_left hq hα; linarith
      linarith
    refine hexp_le.trans ((mul_mul_le_cube_add (Real.exp_pos _).le (Real.exp_pos _).le
      (Real.exp_pos _).le).trans ?_)
    refine le_of_eq ?_
    repeat rw [← Real.exp_nat_mul]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;> (congr 1; push_cast; ring)
  have hm_z : Measurable (fun z : Fin n → ℝ × Bool ↦
      ENNReal.ofReal (Real.exp (6 * lam * (∑ i : Fin n, |(z i).1|) - (γ / 2) * nR))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        continuous_abs.measurable.comp (measurable_fst.comp (measurable_pi_apply i)))).sub
        measurable_const))
  have hm_b : Measurable (fun b : Fin n → ℝ ↦
      ENNReal.ofReal (Real.exp (3 * lam * (∑ i : Fin n, |b i|) +
        (3 * α * c ^ 2 - γ / 2) * nR))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        continuous_abs.measurable.comp (measurable_pi_apply i))).add measurable_const))
  have hinner_le (z : Fin n → ℝ × Bool) :
      ∫⁻ b : Fin n → ℝ,
          ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev n r (fun i ↦ (z i).1) b| +
            α * truncQuad c n (sumFst n z)))
          ∂(stage2BridgeKernel M (m + 1) z) ≤
        ENNReal.ofReal (Real.exp (γ * nR)) +
        ENNReal.ofReal (Real.exp (6 * lam * (∑ i : Fin n, |(z i).1|) - (γ / 2) * nR)) +
        ∫⁻ b : Fin n → ℝ,
          ENNReal.ofReal (Real.exp (3 * lam * (∑ i : Fin n, |b i|) +
            (3 * α * c ^ 2 - γ / 2) * nR))
          ∂(stage2BridgeKernel M (m + 1) z) := by
    refine (lintegral_mono (hpt z)).trans ?_
    have hm_c12 : Measurable (fun _ : Fin n → ℝ ↦
        ENNReal.ofReal (Real.exp (γ * nR)) +
        ENNReal.ofReal (Real.exp (6 * lam * (∑ i : Fin n, |(z i).1|) - (γ / 2) * nR))) :=
      measurable_const
    rw [lintegral_add_left hm_c12, lintegral_const, measure_univ, mul_one]
  have hm_term3 : Measurable (fun z : Fin n → ℝ × Bool ↦
      ∫⁻ b : Fin n → ℝ,
        ENNReal.ofReal (Real.exp (3 * lam * (∑ i : Fin n, |b i|) +
          (3 * α * c ^ 2 - γ / 2) * nR))
        ∂(stage2BridgeKernel M (m + 1) z)) :=
    measurable_lintegral_measure_kernel (measurable_stage2BridgeKernel M (m + 1))
      (hm_b.comp measurable_snd)
  refine (setLIntegral_mono' (measurableSet_stage2GoodEvent c₀ c₁ m).compl
    fun z _ ↦ hinner_le z).trans ?_
  have hm_z_add : Measurable (fun z : Fin n → ℝ × Bool ↦
      ENNReal.ofReal (Real.exp (γ * nR)) +
      ENNReal.ofReal (Real.exp (6 * lam * (∑ i : Fin n, |(z i).1|) - (γ / 2) * nR))) :=
    measurable_const.add hm_z
  rw [lintegral_add_left hm_z_add, lintegral_add_left measurable_const, setLIntegral_const]
  have h1 : ENNReal.ofReal (Real.exp (γ * nR)) * μn (stage2GoodEvent c₀ c₁ m)ᶜ ≤
      ENNReal.ofReal 8 := by
    refine (mul_le_mul_right
      (measure_stage2GoodEvent_compl_le M hpS P hc₀ hc₀_le hc₁ hc₁_le m) _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have : Real.exp (γ * nR) * (8 * Real.exp (-γ * nR)) = 8 := by
      rw [← mul_assoc, mul_comm _ 8, mul_assoc, ← Real.exp_add]
      simp
    linarith
  have h2 : ∫⁻ z in (stage2GoodEvent c₀ c₁ m)ᶜ,
        ENNReal.ofReal (Real.exp (6 * lam * (∑ i : Fin n, |(z i).1|) - (γ / 2) * nR)) ∂μn ≤
      ENNReal.ofReal 1 := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    have hfac (z : Fin n → ℝ × Bool) :
        ENNReal.ofReal (Real.exp (6 * lam * (∑ i : Fin n, |(z i).1|) - (γ / 2) * nR)) =
          ENNReal.ofReal (Real.exp (-(γ / 2) * nR)) *
            ENNReal.ofReal (Real.exp ((6 * lam) * ∑ i : Fin n, |(z i).1|)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    have hm_z0 : Measurable (fun z : Fin n → ℝ × Bool ↦
        ENNReal.ofReal (Real.exp ((6 * lam) * ∑ i : Fin n, |(z i).1|))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
          continuous_abs.measurable.comp (measurable_fst.comp (measurable_pi_apply i)))))
    simp_rw [hfac]
    rw [lintegral_const_mul _ hm_z0]
    refine (mul_le_mul_right
      (lintegral_exp_sum_abs_pi_νPair_le M ht₀ n (by positivity) h6lam) _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.exp_le_one_iff]
    have hnn : 0 ≤ nR := Nat.cast_nonneg n
    nlinarith [hγ_x]
  have h3 : ∫⁻ z in (stage2GoodEvent c₀ c₁ m)ᶜ,
        (∫⁻ b : Fin n → ℝ,
          ENNReal.ofReal (Real.exp (3 * lam * (∑ i : Fin n, |b i|) +
            (3 * α * c ^ 2 - γ / 2) * nR))
          ∂(stage2BridgeKernel M (m + 1) z)) ∂μn ≤ ENNReal.ofReal 1 := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [← Measure.lintegral_bind (measurable_stage2BridgeKernel M (m + 1)).aemeasurable
        hm_b.aemeasurable, stage2BridgeKernel_marginal M (m + 1)]
    have hfac (b : Fin n → ℝ) :
        ENNReal.ofReal (Real.exp (3 * lam * (∑ i : Fin n, |b i|) +
            (3 * α * c ^ 2 - γ / 2) * nR)) =
          ENNReal.ofReal (Real.exp ((3 * α * c ^ 2 - γ / 2) * nR)) *
            ENNReal.ofReal (Real.exp ((3 * lam) * ∑ i : Fin n, |b i|)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    have hm_b0 : Measurable (fun b : Fin n → ℝ ↦
        ENNReal.ofReal (Real.exp ((3 * lam) * ∑ i : Fin n, |b i|))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
          continuous_abs.measurable.comp (measurable_pi_apply i))))
    simp_rw [hfac]
    rw [lintegral_const_mul _ hm_b0]
    refine (mul_le_mul_right
      (lintegral_exp_sum_abs_gaussBridge_le hn1 (by positivity) h3lam) _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.exp_le_one_iff]
    have hnn : 0 ≤ nR := Nat.cast_nonneg n
    nlinarith [hγ_b]
  calc ENNReal.ofReal (Real.exp (γ * nR)) * μn (stage2GoodEvent c₀ c₁ m)ᶜ +
        (∫⁻ z in (stage2GoodEvent c₀ c₁ m)ᶜ,
          ENNReal.ofReal (Real.exp (6 * lam * (∑ i : Fin n, |(z i).1|) - (γ / 2) * nR)) ∂μn) +
        (∫⁻ z in (stage2GoodEvent c₀ c₁ m)ᶜ,
          (∫⁻ b : Fin n → ℝ,
            ENNReal.ofReal (Real.exp (3 * lam * (∑ i : Fin n, |b i|) +
              (3 * α * c ^ 2 - γ / 2) * nR))
            ∂(stage2BridgeKernel M (m + 1) z)) ∂μn)
      ≤ ENNReal.ofReal 8 + ENNReal.ofReal 1 + ENNReal.ofReal 1 :=
        add_le_add (add_le_add h1 h2) h3
    _ = ENNReal.ofReal 10 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num

/-- AM-GM exponential inequality `exp (a + b) ≤ exp (2 * a) + exp (2 * b)`. -/
lemma exp_add_le_two_mul_add {a b : ℝ} :
    Real.exp (a + b) ≤ Real.exp (2 * a) + Real.exp (2 * b) := by
  rw [Real.exp_add]
  have hsq : 0 ≤ (Real.exp a - Real.exp b) ^ 2 := sq_nonneg _
  have ha : Real.exp a ^ 2 = Real.exp (2 * a) := by rw [← Real.exp_nat_mul]; simp
  have hb : Real.exp b ^ 2 = Real.exp (2 * b) := by rw [← Real.exp_nat_mul]; simp
  nlinarith

/-- Finite base-case exponential moment bound for `stage2BridgeKernel M m` at any level `m`. -/
lemma stage2BridgeKernel_base_le {ν : Measure ℝ} {t₀ : ℝ}
    (M : GaussianMixtureTruncation ν t₀) (ht₀ : 0 < t₀)
    {c lam α : ℝ} (hlam : 0 < lam) (hα : 0 ≤ α)
    (h4lam : 4 * lam ≤ t₀) (h2lam : 2 * lam ≤ 1 / 2)
    {m r : ℕ} (hr : r ≤ 2 ^ m) :
    ∫⁻ z : Fin (2 ^ m) → ℝ × Bool,
      (∫⁻ b : Fin (2 ^ m) → ℝ,
        ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev (2 ^ m) r (fun i ↦ (z i).1) b| +
          α * truncQuad c (2 ^ m) (sumFst (2 ^ m) z)))
        ∂(stage2BridgeKernel M m z))
      ∂(Measure.pi fun _ : Fin (2 ^ m) ↦ M.νPair) ≤
      ENNReal.ofReal (Real.exp (((2 ^ m : ℕ) : ℝ) * (4 * lam / t₀) *
          (∫ x, Real.exp (t₀ * |x|) ∂M.ν')) +
        Real.exp ((12 * lam + 2 * α * c ^ 2) * ((2 ^ m : ℕ) : ℝ))) := by
  set n : ℕ := 2 ^ m
  have hn1 : 1 ≤ n := Nat.one_le_two_pow
  set nR : ℝ := (n : ℝ)
  set μn : Measure (Fin n → ℝ × Bool) := Measure.pi fun _ : Fin n ↦ M.νPair
  have hpt (z : Fin n → ℝ × Bool) (b : Fin n → ℝ) :
      ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev n r (fun i ↦ (z i).1) b| +
          α * truncQuad c n (sumFst n z))) ≤
        ENNReal.ofReal (Real.exp ((4 * lam) * ∑ i : Fin n, |(z i).1|)) +
        ENNReal.ofReal (Real.exp ((2 * lam) * (∑ i : Fin n, |b i|) +
          (2 * α * c ^ 2) * nR)) := by
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdev := abs_bridgePrefixDev_le_sum_abs hn1 hr (fun i ↦ (z i).1) b
    have hq := truncQuad_le_mul c hn1 (sumFst n z)
    set u : ℝ := 2 * lam * ∑ i : Fin n, |(z i).1|
    set v : ℝ := lam * (∑ i : Fin n, |b i|) + α * c ^ 2 * nR
    have huv : lam * |bridgePrefixDev n r (fun i ↦ (z i).1) b| +
        α * truncQuad c n (sumFst n z) ≤ u + v := by
      have h1 := mul_le_mul_of_nonneg_left hdev hlam.le
      have h2 := mul_le_mul_of_nonneg_left hq hα
      dsimp only [u, v]; linarith
    refine (Real.exp_le_exp.mpr huv).trans (exp_add_le_two_mul_add.trans (le_of_eq ?_))
    congr 1 <;> congr 1 <;> dsimp only [u, v] <;> ring
  have hm_z : Measurable (fun z : Fin n → ℝ × Bool ↦
      ENNReal.ofReal (Real.exp ((4 * lam) * ∑ i : Fin n, |(z i).1|))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        continuous_abs.measurable.comp (measurable_fst.comp (measurable_pi_apply i)))))
  have hm_b : Measurable (fun b : Fin n → ℝ ↦
      ENNReal.ofReal (Real.exp ((2 * lam) * (∑ i : Fin n, |b i|) + (2 * α * c ^ 2) * nR))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        continuous_abs.measurable.comp (measurable_pi_apply i))).add measurable_const))
  have hinner (z : Fin n → ℝ × Bool) :
      ∫⁻ b : Fin n → ℝ,
          ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev n r (fun i ↦ (z i).1) b| +
            α * truncQuad c n (sumFst n z)))
          ∂(stage2BridgeKernel M m z) ≤
        ENNReal.ofReal (Real.exp ((4 * lam) * ∑ i : Fin n, |(z i).1|)) +
        ∫⁻ b : Fin n → ℝ,
          ENNReal.ofReal (Real.exp ((2 * lam) * (∑ i : Fin n, |b i|) + (2 * α * c ^ 2) * nR))
          ∂(stage2BridgeKernel M m z) := by
    refine (lintegral_mono (hpt z)).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  refine (lintegral_mono hinner).trans ?_
  rw [lintegral_add_left hm_z,
    ← Measure.lintegral_bind (measurable_stage2BridgeKernel M m).aemeasurable hm_b.aemeasurable,
    stage2BridgeKernel_marginal M m]
  have hterm1 := lintegral_exp_sum_abs_pi_νPair_le M ht₀ n (by positivity) h4lam
  have hterm2 : ∫⁻ b : Fin n → ℝ,
        ENNReal.ofReal (Real.exp ((2 * lam) * (∑ i : Fin n, |b i|) + (2 * α * c ^ 2) * nR))
        ∂(gaussBridge n) ≤
      ENNReal.ofReal (Real.exp ((12 * lam + 2 * α * c ^ 2) * nR)) := by
    have hfac (b : Fin n → ℝ) :
        ENNReal.ofReal (Real.exp ((2 * lam) * (∑ i : Fin n, |b i|) + (2 * α * c ^ 2) * nR)) =
          ENNReal.ofReal (Real.exp ((2 * α * c ^ 2) * nR)) *
            ENNReal.ofReal (Real.exp ((2 * lam) * ∑ i : Fin n, |b i|)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    have hm_b0 : Measurable (fun b : Fin n → ℝ ↦
        ENNReal.ofReal (Real.exp ((2 * lam) * ∑ i : Fin n, |b i|))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
          continuous_abs.measurable.comp (measurable_pi_apply i))))
    simp_rw [hfac]
    rw [lintegral_const_mul _ hm_b0]
    refine (mul_le_mul_right
      (lintegral_exp_sum_abs_gaussBridge_le hn1 (by positivity) h2lam) _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    congr 1; ring
  rw [ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  exact add_le_add hterm1 hterm2

end Stage2GoodBad

end ProbabilityTheory
