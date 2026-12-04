module

public import PaperLib.Analysis.FractionalSobolev.ChoquardNemytskii

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Pow.Holder

/-!
# Weak `L^r` Convergence and Nonlocal Choquard Brezis–Lieb Splittings

This module builds on `PaperLib.Analysis.FractionalSobolev.ChoquardNemytskii` (and
transitively `PaperLib.Analysis.FractionalSobolev.RieszChoquard`) to establish the weak
convergence and nonlocal Brezis–Lieb splitting theorems for two-exponent Choquard functionals:

1. **Weak `L^r` convergence and weighted strong `L^r` convergence**:
   `TauCeti.tendsto_integral_mul_zero_of_ae_tendsto_zero_of_eLpNorm_bdd` (a.e. convergence and
   `L^r` boundedness imply weak `L^r` convergence for `1 < r < ∞`) and
   `TauCeti.tendsto_eLpNorm_mul_zero_of_ae_tendsto_zero` (strong `L^r` convergence against a fixed
   weight `φ ∈ L^{r a}`).
2. **Nemytskii and nonlocal Choquard Brezis–Lieb splittings**:
   `TauCeti.tendsto_eLpNorm_primitive_sub_sub_zero` (`F ∘ u_n - F ∘ (u_n - u) - F ∘ u → 0` in
   `L^r`), `TauCeti.tendsto_choquardPairing_primitive_sub` (the nonlocal Choquard energy
   Brezis–Lieb splitting), and `TauCeti.tendsto_choquardPairing_primitive_mul_test` (weak
   continuity of the Choquard derivative against a fixed test function).

## Main declarations

* `TauCeti.tendsto_integral_mul_zero_of_ae_tendsto_zero_of_eLpNorm_bdd`,
  `TauCeti.tendsto_eLpNorm_mul_zero_of_ae_tendsto_zero`,
  `TauCeti.tendsto_eLpNorm_primitive_sub_sub_zero`.
* `TauCeti.tendsto_choquardPairing_primitive_sub`,
  `TauCeti.tendsto_choquardPairing_primitive_mul_test`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set Module Filter Topology
open scoped ENNReal NNReal

section GeneralMeasure

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Pointwise truncation bound for weak `L^r` convergence (`r > 1`): on `S` where `|φ₀| ≤ R`,
`|g * φ₀| ≤ R * min(|g|, K) + R * K^{1 - r} * |g|^r`. -/
private lemma abs_mul_le_trunc_add_rpow {r K R g φ₀ : ℝ} (hr : 1 < r) (hK : 0 < K)
    (hR : 0 < R) (hφ : |φ₀| ≤ R) :
    |g * φ₀| ≤ R * min |g| K + R * K ^ (1 - r) * |g| ^ r := by
  rw [abs_mul]
  by_cases hle : |g| ≤ K
  · rw [min_eq_left hle]
    have h1 : |g| * |φ₀| ≤ R * |g| := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hφ (abs_nonneg _)
    have h2 : 0 ≤ R * K ^ (1 - r) * |g| ^ r := by positivity
    linarith
  · push Not at hle
    have hg_pos : 0 < |g| := hK.trans hle
    have h1 : K ^ (r - 1) ≤ |g| ^ (r - 1) :=
      Real.rpow_le_rpow hK.le hle.le (sub_nonneg.mpr hr.le)
    have h2 : 1 ≤ K ^ (1 - r) * |g| ^ (r - 1) := by
      have hm := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hK.le (1 - r))
      rwa [← Real.rpow_add hK, show (1 - r) + (r - 1) = 0 by ring, Real.rpow_zero] at hm
    have hpow : |g| ≤ K ^ (1 - r) * |g| ^ r := by
      have hm := mul_le_mul_of_nonneg_right h2 hg_pos.le
      rwa [one_mul, mul_assoc, ← Real.rpow_add_one hg_pos.ne', sub_add_cancel] at hm
    have h3 : |g| * |φ₀| ≤ R * (K ^ (1 - r) * |g| ^ r) :=
      (mul_le_mul_of_nonneg_left hφ (abs_nonneg _)).trans
        ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hpow hR.le))
    have h4 : 0 ≤ R * min |g| K := by positivity
    linarith

/-- **Weak `L^r` convergence from a.e. convergence and norm boundedness**: for `1 < r < ∞` and
Hölder conjugate `q` (`1 / r + 1 / q = 1`), if `(g_n)` is bounded in `L^r(μ)` and `g_n → 0`
`μ`-almost everywhere, then `∫ x, g_n x * φ x ∂μ → 0` for every `φ ∈ L^q(μ)`. -/
theorem tendsto_integral_mul_zero_of_ae_tendsto_zero_of_eLpNorm_bdd
    {r q : ℝ≥0∞} (hr1 : 1 < r) (hr_top : r ≠ ∞)
    (hpq : r.toReal.HolderConjugate q.toReal) (hq_top : q ≠ ∞)
    {g : ℕ → α → ℝ} {φ : α → ℝ}
    (hg_meas : ∀ n, AEStronglyMeasurable (g n) μ) (hφ : MemLp φ q μ)
    (hg_ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 0))
    {M : ℝ≥0∞} (hM : M < ∞) (hg_bdd : ∀ n, eLpNorm (g n) r μ ≤ M) :
    Tendsto (fun n ↦ ∫ x, g n x * φ x ∂μ) atTop (𝓝 0) := by
  have hr₀ : r ≠ 0 := (zero_lt_one.trans hr1).ne'
  have hr_gt1 : 1 < r.toReal := hpq.lt
  have hq_pos : 0 < q.toReal := hpq.symm.pos
  have hq₀ : q ≠ 0 := fun h0 ↦ by rw [h0, ENNReal.toReal_zero] at hq_pos; exact lt_irrefl 0 hq_pos
  have htriple : ENNReal.HolderTriple r q 1 := by
    refine ⟨?_⟩
    rw [inv_one]
    conv_lhs =>
      rw [← ENNReal.ofReal_toReal hr_top, ← ENNReal.ofReal_toReal hq_top,
        ← ENNReal.ofReal_inv_of_pos hpq.pos, ← ENNReal.ofReal_inv_of_pos hq_pos,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hpq.pos.le) (inv_nonneg.mpr hq_pos.le),
        hpq.inv_add_inv_eq_one, ENNReal.ofReal_one]
  let φ₀ : α → ℝ := hφ.aestronglyMeasurable.mk φ
  have hφ₀_meas : Measurable φ₀ := hφ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hφ₀_abs : Measurable fun x ↦ |φ₀ x| := continuous_abs.measurable.comp hφ₀_meas
  have hφ₀_ae : φ =ᵐ[μ] φ₀ := hφ.aestronglyMeasurable.ae_eq_mk
  have hφ₀ : MemLp φ₀ q μ := hφ.ae_eq hφ₀_ae
  have hφ₀_intq : Integrable (fun x ↦ |φ₀ x| ^ q.toReal) μ := by
    simpa only [Real.norm_eq_abs] using hφ₀.integrable_norm_rpow hq₀ hq_top
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M_r : ℝ := M.toReal + 1
  have hM_r_pos : 0 < M_r := by positivity
  have htail_lim := tendsto_tail_integral_zero hφ₀_meas hφ₀_intq
    (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun x h0 ↦ by rw [h0, Real.zero_rpow hq_pos.ne'])
  obtain ⟨m₀, hm₀⟩ := (Metric.tendsto_atTop.mp htail_lim) ((ε / (3 * M_r)) ^ q.toReal)
    (Real.rpow_pos_of_pos (by positivity) _)
  set η : ℝ := 1 / ((m₀ : ℝ) + 1); set R : ℝ := (m₀ : ℝ) + 1
  have hR : 0 < R := by positivity
  have hm₀_lt : ∫ x, (if |φ₀ x| < η ∨ R < |φ₀ x| then |φ₀ x| ^ q.toReal else 0) ∂μ <
      (ε / (3 * M_r)) ^ q.toReal := by
    have h0 := hm₀ m₀ le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ by
      split_ifs <;> positivity)] at h0
  set S : Set α := {x : α | η ≤ |φ₀ x| ∧ |φ₀ x| ≤ R}
  have hS_meas : MeasurableSet S :=
    (measurableSet_le measurable_const hφ₀_abs).inter (measurableSet_le hφ₀_abs measurable_const)
  have hS_sub : S ⊆ {x : α | η ≤ |φ₀ x|} := fun _ hx ↦ hx.1
  have hS_fin : μ S < ∞ :=
    (measure_mono hS_sub).trans_lt (measure_ge_lt_top_of_memLp hq_pos (by positivity)
      hφ₀_meas (by rwa [ENNReal.ofReal_toReal hq_top]))
  let φ_tail : α → ℝ := Sᶜ.indicator φ₀
  have hφ_tail_lp : eLpNorm φ_tail q μ ≤ ENNReal.ofReal (ε / (3 * M_r)) := by
    have hm_tail : AEStronglyMeasurable φ_tail μ := hφ₀.aestronglyMeasurable.indicator hS_meas.compl
    have hpow_eq : ∀ x, |φ_tail x| ^ q.toReal =
        if |φ₀ x| < η ∨ R < |φ₀ x| then |φ₀ x| ^ q.toReal else 0 := fun x ↦ by
      by_cases hx : x ∈ S
      · have hnot : ¬(|φ₀ x| < η ∨ R < |φ₀ x|) := by push Not; exact hx
        simp [φ_tail, indicator_of_notMem (Set.notMem_compl_iff.mpr hx), hnot,
          Real.zero_rpow hq_pos.ne']
      · have hor : |φ₀ x| < η ∨ R < |φ₀ x| := by
          simp only [S, mem_ofPred_eq, not_and_or, not_le] at hx; exact hx
        simp [φ_tail, indicator_of_mem (Set.mem_compl hx), hor]
    have hpow_int : Integrable (fun x ↦ |φ_tail x| ^ q.toReal) μ :=
      hφ₀_intq.mono' (hm_tail.norm.aemeasurable.pow_const _).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), hpow_eq x]
          split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (abs_nonneg _) _])
    have hpow_fun : (fun x ↦ |φ_tail x| ^ q.toReal) =
        fun x ↦ if |φ₀ x| < η ∨ R < |φ₀ x| then |φ₀ x| ^ q.toReal else 0 := funext hpow_eq
    simpa only [ENNReal.ofReal_toReal hq_top] using
      eLpNorm_le_ofReal_of_integral_rpow_le hq_pos (by positivity) hm_tail hpow_int
        (hpow_fun ▸ hm₀_lt.le)
  set K : ℝ := max 1 ((3 * R * M_r ^ r.toReal / ε) ^ (1 / (r.toReal - 1)) + 1)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_bound : R * K ^ (1 - r.toReal) * M_r ^ r.toReal ≤ ε / 3 := by
    have hr1_pos : 0 < r.toReal - 1 := sub_pos.mpr hr_gt1
    have hKr : 3 * R * M_r ^ r.toReal / ε ≤ K ^ (r.toReal - 1) := by
      calc 3 * R * M_r ^ r.toReal / ε
          = ((3 * R * M_r ^ r.toReal / ε) ^ (1 / (r.toReal - 1))) ^ (r.toReal - 1) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr1_pos.ne', Real.rpow_one]
        _ ≤ K ^ (r.toReal - 1) := Real.rpow_le_rpow (by positivity)
            ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)) hr1_pos.le
    rw [show 1 - r.toReal = -(r.toReal - 1) by ring, Real.rpow_neg hK_pos.le]
    have hKp : 0 < K ^ (r.toReal - 1) := Real.rpow_pos_of_pos hK_pos _
    have hdiv : R * M_r ^ r.toReal / K ^ (r.toReal - 1) ≤ ε / 3 := by
      rw [div_le_iff₀ hKp]
      have hmul := mul_le_mul_of_nonneg_left hKr (div_nonneg hε.le (by norm_num : (0 : ℝ) ≤ 3))
      have hsimp : ε / 3 * (3 * R * M_r ^ r.toReal / ε) = R * M_r ^ r.toReal := by
        field_simp [hε.ne']
      linarith
    linarith [show R * (K ^ (r.toReal - 1))⁻¹ * M_r ^ r.toReal =
      R * M_r ^ r.toReal / K ^ (r.toReal - 1) by ring]
  let tr : ℕ → α → ℝ := fun n x ↦ S.indicator (fun y ↦ min |g n y| K) x
  have htr_meas : ∀ n, AEStronglyMeasurable (tr n) μ := fun n ↦ by
    have h1 : AEStronglyMeasurable (fun y ↦ min |g n y| K) μ :=
      ((hg_meas n).norm.inf (aestronglyMeasurable_const (b := K))).congr
        (.of_forall fun _ ↦ by simp [Real.norm_eq_abs])
    exact h1.indicator hS_meas
  have htr_bound : ∀ n x, ‖tr n x‖ ≤ S.indicator (fun _ : α ↦ K) x := fun n x ↦ by
    dsimp [tr]; by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, indicator_of_mem hx,
        abs_of_nonneg (le_min (abs_nonneg _) hK_pos.le)]
      exact min_le_right _ _
    · simp [indicator_of_notMem hx]
  have htr_lim : Tendsto (fun n ↦ ∫ x, tr n x ∂μ) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ ∫ x, tr n x ∂μ) atTop (𝓝 (∫ _ : α, (0 : ℝ) ∂μ)) :=
      tendsto_integral_of_dominated_convergence (S.indicator (fun _ : α ↦ K)) htr_meas
        ((integrableOn_const hS_fin.ne).integrable_indicator hS_meas)
        (fun n ↦ .of_forall (htr_bound n)) (by
          filter_upwards [hg_ae] with x hx
          by_cases hxS : x ∈ S
          · simp only [tr, indicator_of_mem hxS]
            simpa [min_eq_left hK_pos.le] using (by simpa using hx.abs :
              Tendsto (fun n ↦ |g n x|) atTop (𝓝 0)).min (tendsto_const_nhds (x := K))
          · simp [tr, indicator_of_notMem hxS])
    simpa using h0
  filter_upwards [htr_lim.eventually
      (gt_mem_nhds (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 3) hR)))] with n hn
  rw [Real.dist_eq, sub_zero]
  have hgn_lp : MemLp (g n) r μ := (hg_bdd n).trans_lt hM
  have hgn_r_int : Integrable (fun x ↦ |g n x| ^ r.toReal) μ := by
    simpa only [Real.norm_eq_abs] using hgn_lp.integrable_norm_rpow hr₀ hr_top
  have hgn_r_le : ∫ x, |g n x| ^ r.toReal ∂μ ≤ M_r ^ r.toReal :=
    (integral_abs_rpow_le_of_eLpNorm_le hpq.pos (hg_meas n) hM
      (by rw [ENNReal.ofReal_toReal hr_top]; exact hg_bdd n)).trans
      (Real.rpow_le_rpow ENNReal.toReal_nonneg (by dsimp [M_r]; linarith) hpq.pos.le)
  have hprod_int : Integrable (fun x ↦ g n x * φ x) μ :=
    memLp_one_iff_integrable.mp (hgn_lp.mul hφ)
  have htail_int : Integrable (fun x ↦ |g n x * φ_tail x|) μ :=
    (memLp_one_iff_integrable.mp (hgn_lp.mul (hφ₀.indicator hS_meas.compl.nullMeasurableSet))).norm
  have htr_int : Integrable (tr n) μ :=
    ((integrableOn_const hS_fin.ne).integrable_indicator hS_meas).mono'
      (htr_meas n) (.of_forall (htr_bound n))
  have hpt_split : ∀ᵐ x ∂μ, |g n x * φ x| ≤
      |g n x * φ_tail x| + R * tr n x + R * K ^ (1 - r.toReal) * |g n x| ^ r.toReal := by
    filter_upwards [hφ₀_ae] with x hx
    rw [hx]; by_cases hxS : x ∈ S
    · rw [show φ_tail x = 0 from indicator_of_notMem (Set.notMem_compl_iff.mpr hxS) φ₀, mul_zero,
        abs_zero, zero_add, show tr n x = min |g n x| K from indicator_of_mem hxS _]
      exact abs_mul_le_trunc_add_rpow hr_gt1 hK_pos hR hxS.2
    · rw [show φ_tail x = φ₀ x from indicator_of_mem (Set.mem_compl hxS) φ₀,
        show tr n x = 0 from indicator_of_notMem hxS _, mul_zero, add_zero]
      linarith [show 0 ≤ R * K ^ (1 - r.toReal) * |g n x| ^ r.toReal by positivity]
  have htail_bound : ∫ x, |g n x * φ_tail x| ∂μ ≤ ε / 3 := by
    have hhold := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := μ) (p := r) (q := q) (r := 1)
      (· * ·) (1 : ℝ≥0) (by fun_prop) (hg_meas n) (hφ₀.aestronglyMeasurable.indicator hS_meas.compl)
      (.of_forall fun x ↦ by simp [norm_mul])
    simp only [ENNReal.coe_one, one_mul] at hhold
    have h1 : ENNReal.ofReal (∫ x, |g n x * φ_tail x| ∂μ) ≤ M * ENNReal.ofReal (ε / (3 * M_r)) := by
      rw [ofReal_integral_eq_lintegral_ofReal htail_int (.of_forall fun _ ↦ abs_nonneg _),
        show (∫⁻ x, ENNReal.ofReal |g n x * φ_tail x| ∂μ) =
            eLpNorm (fun x ↦ g n x * φ_tail x) 1 μ by
          rw [eLpNorm_one_eq_lintegral_eNorm (f := fun x ↦ g n x * φ_tail x)
            ((hg_meas n).mul (hφ₀.aestronglyMeasurable.indicator hS_meas.compl))]
          exact lintegral_congr fun x ↦ (Real.eNorm_eq_ofReal_abs _).symm]
      exact hhold.trans (mul_le_mul (hg_bdd n) hφ_tail_lp zero_le zero_le)
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hM.ne ENNReal.ofReal_ne_top) h1
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at hreal
    calc ∫ x, |g n x * φ_tail x| ∂μ ≤ M.toReal * (ε / (3 * M_r)) := hreal
      _ ≤ M_r * (ε / (3 * M_r)) :=
        mul_le_mul_of_nonneg_right (by dsimp [M_r]; linarith) (by positivity)
      _ = ε / 3 := by field_simp [hM_r_pos.ne']
  have habs_int : |∫ x, g n x * φ x ∂μ| ≤
      (∫ x, |g n x * φ_tail x| ∂μ) + R * (∫ x, tr n x ∂μ) +
        R * K ^ (1 - r.toReal) * (∫ x, |g n x| ^ r.toReal ∂μ) := by
    have hsum1 : Integrable (fun x ↦ |g n x * φ_tail x| + R * tr n x) μ :=
      htail_int.add (htr_int.const_mul R)
    have hsum2 : Integrable (fun x ↦ R * K ^ (1 - r.toReal) * |g n x| ^ r.toReal) μ :=
      hgn_r_int.const_mul (R * K ^ (1 - r.toReal))
    calc |∫ x, g n x * φ x ∂μ|
        ≤ ∫ x, |g n x * φ x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, (|g n x * φ_tail x| + R * tr n x +
            R * K ^ (1 - r.toReal) * |g n x| ^ r.toReal) ∂μ :=
          integral_mono_ae hprod_int.norm (hsum1.add hsum2) hpt_split
      _ = (∫ x, (|g n x * φ_tail x| + R * tr n x) ∂μ) +
            ∫ x, R * K ^ (1 - r.toReal) * |g n x| ^ r.toReal ∂μ := integral_add hsum1 hsum2
      _ = (∫ x, |g n x * φ_tail x| ∂μ) + R * (∫ x, tr n x ∂μ) +
            R * K ^ (1 - r.toReal) * (∫ x, |g n x| ^ r.toReal ∂μ) := by
          rw [integral_add htail_int (htr_int.const_mul R), integral_const_mul, integral_const_mul]
  have hmid_lt : R * (∫ x, tr n x ∂μ) < ε / 3 :=
    (mul_lt_mul_of_pos_left hn hR).trans_eq (by field_simp [hR.ne'])
  have hlarge_le : R * K ^ (1 - r.toReal) * (∫ x, |g n x| ^ r.toReal ∂μ) ≤ ε / 3 :=
    (mul_le_mul_of_nonneg_left hgn_r_le (by positivity)).trans hK_bound
  linarith

/-- **Strong `L^r` convergence for a fixed weight against an a.e.-vanishing bounded sequence**:
for `1 ≤ r < ∞`, `1 < a`, a fixed `φ ∈ L^{r a}(μ)`, and a sequence `g_n` bounded in
`L^{r a / (a - 1)}(μ)` with `g_n → 0` `μ`-almost everywhere, `eLpNorm (g_n * φ) r μ → 0`. -/
theorem tendsto_eLpNorm_mul_zero_of_ae_tendsto_zero
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr_top : r ≠ ∞) {a : ℝ} (ha : 1 < a)
    {g : ℕ → α → ℝ} {φ : α → ℝ}
    (hg_meas : ∀ n, AEStronglyMeasurable (g n) μ)
    (hφ : MemLp φ (ENNReal.ofReal (r.toReal * a)) μ)
    (hg_ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 0))
    {M : ℝ≥0∞} (hM : M < ∞)
    (hg_bdd : ∀ n, eLpNorm (g n) (ENNReal.ofReal (r.toReal * a / (a - 1))) μ ≤ M) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ g n x * φ x) r μ) atTop (𝓝 0) := by
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr₀ hr_top
  have ha1 : 0 < a - 1 := sub_pos.mpr ha
  set r₁ : ℝ≥0∞ := ENNReal.ofReal (a / (a - 1))
  set q₁ : ℝ≥0∞ := ENNReal.ofReal a
  have hr₁_gt1 : 1 < r₁ := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ((one_lt_div ha1).mpr (by linarith))
  have hpq : r₁.toReal.HolderConjugate q₁.toReal := by
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by linarith),
      Real.holderConjugate_iff]
    exact ⟨(one_lt_div ha1).mpr (by linarith), by
      field_simp [ha1.ne', (show (0 : ℝ) < a by linarith).ne']; ring⟩
  have hgn_r_meas : ∀ n, AEStronglyMeasurable (fun x ↦ |g n x| ^ r.toReal) μ := fun n ↦
    ((hg_meas n).norm.aemeasurable.pow_const r.toReal).aestronglyMeasurable
  have hφ_r : MemLp (fun x ↦ |φ x| ^ r.toReal) q₁ μ := by
    change eLpNorm (fun x ↦ |φ x| ^ r.toReal) q₁ μ < ∞
    rw [eLpNorm_abs_rpow_eq (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top
      hrpos hφ.aestronglyMeasurable, ENNReal.toReal_ofReal (by linarith), mul_comm a r.toReal]
    exact ENNReal.rpow_lt_top_of_nonneg hrpos.le hφ.eLpNorm_ne_top
  have hgn_r_ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ |g n x| ^ r.toReal) atTop (𝓝 0) := by
    filter_upwards [hg_ae] with x hx
    have habs : Tendsto (fun n ↦ |g n x|) atTop (𝓝 0) := by simpa using hx.abs
    simpa [Function.comp_def, Real.zero_rpow hrpos.ne'] using
      (Real.continuousAt_rpow_const 0 r.toReal (Or.inr hrpos.le)).tendsto.comp habs
  have hgn_r_bdd : ∀ n, eLpNorm (fun x ↦ |g n x| ^ r.toReal) r₁ μ ≤ M ^ r.toReal := fun n ↦ by
    rw [eLpNorm_abs_rpow_eq (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
      hrpos (hg_meas n), ENNReal.toReal_ofReal (by positivity),
      show a / (a - 1) * r.toReal = r.toReal * a / (a - 1) by ring]
    exact ENNReal.rpow_le_rpow (hg_bdd n) hrpos.le
  have hint_lim := tendsto_integral_mul_zero_of_ae_tendsto_zero_of_eLpNorm_bdd
    hr₁_gt1 ENNReal.ofReal_ne_top hpq ENNReal.ofReal_ne_top hgn_r_meas hφ_r hgn_r_ae
    (ENNReal.rpow_lt_top_of_nonneg hrpos.le hM.ne) hgn_r_bdd
  have hofReal : Tendsto
      (fun n ↦ (ENNReal.ofReal (∫ x, |g n x| ^ r.toReal * |φ x| ^ r.toReal ∂μ)) ^ (1 / r.toReal))
      atTop (𝓝 0) := by
    have hc := (ENNReal.continuous_ofReal.tendsto 0 |>.comp hint_lim).ennrpow_const (1 / r.toReal)
    rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (div_pos zero_lt_one hrpos)] at hc
    exact hc
  refine hofReal.congr fun n ↦ ?_
  have htriple : ENNReal.HolderTriple r₁ q₁ 1 := by
    refine ⟨?_⟩
    rw [inv_one, ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < a / (a - 1)),
      ← ENNReal.ofReal_inv_of_pos (by linarith : 0 < a),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hsum : (a / (a - 1))⁻¹ + a⁻¹ = 1 := by
      field_simp [ha1.ne', (show (0 : ℝ) < a by linarith).ne']; ring
    rw [hsum, ENNReal.ofReal_one]
  have hgn_r_mem : MemLp (fun x ↦ |g n x| ^ r.toReal) r₁ μ :=
    (hgn_r_bdd n).trans_lt (ENNReal.rpow_lt_top_of_nonneg hrpos.le hM.ne)
  have hint_n : Integrable (fun x ↦ |g n x| ^ r.toReal * |φ x| ^ r.toReal) μ :=
    memLp_one_iff_integrable.mp (hgn_r_mem.mul hφ_r)
  have hprod_meas : AEStronglyMeasurable (fun x ↦ g n x * φ x) μ :=
    (hg_meas n).mul hφ.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr₀ hr_top hprod_meas,
    ofReal_integral_eq_lintegral_ofReal hint_n (.of_forall fun _ ↦ by positivity)]
  congr 1
  exact lintegral_congr fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_mul,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hrpos.le,
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]

/-- Weighted Young inequality `x ^ (q - 1) * y ≤ δ * x ^ q + Cδ * y ^ q` for `q > 1`, `δ > 0`. -/
private lemma exists_young_rpow_sub_one {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) :
    ∃ Cδ : ℝ, 0 ≤ Cδ ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ (q - 1) * y ≤ δ * x ^ q + Cδ * y ^ q := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hq0 : 0 < q := by linarith
  have hc : (q / (q - 1)).HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    exact ⟨(one_lt_div hq1).mpr (by linarith), by field_simp [hq1.ne', hq0.ne']; ring⟩
  refine ⟨(q * δ / (q - 1)) ^ (-(q - 1)) / q, by positivity, fun x y hx hy ↦ ?_⟩
  set α' : ℝ := (q * δ / (q - 1)) ^ ((q - 1) / q)
  have hα'_pos : 0 < α' := Real.rpow_pos_of_pos (by positivity) _
  have hyo := Real.young_inequality_of_nonneg
    (a := α' * x ^ (q - 1)) (b := α'⁻¹ * y)
    (mul_nonneg hα'_pos.le (Real.rpow_nonneg hx (q - 1)))
    (mul_nonneg (inv_nonneg.mpr hα'_pos.le) hy) hc
  have hprod : (α' * x ^ (q - 1)) * (α'⁻¹ * y) = x ^ (q - 1) * y := by field_simp [hα'_pos.ne']
  have hterm1 : (α' * x ^ (q - 1)) ^ (q / (q - 1)) / (q / (q - 1)) = δ * x ^ q := by
    rw [Real.mul_rpow hα'_pos.le (Real.rpow_nonneg hx _), ← Real.rpow_mul hx,
      show (q - 1) * (q / (q - 1)) = q by field_simp [hq1.ne']]
    dsimp [α']
    rw [← Real.rpow_mul (by positivity),
      show (q - 1) / q * (q / (q - 1)) = 1 by field_simp [hq1.ne', hq0.ne'], Real.rpow_one]
    field_simp [hq1.ne', hq0.ne']
  have hterm2 : (α'⁻¹ * y) ^ q / q = (q * δ / (q - 1)) ^ (-(q - 1)) / q * y ^ q := by
    rw [Real.mul_rpow (inv_nonneg.mpr hα'_pos.le) hy, Real.inv_rpow hα'_pos.le]
    dsimp [α']
    rw [← Real.rpow_mul (by positivity), show (q - 1) / q * q = q - 1 by field_simp [hq0.ne'],
      ← Real.rpow_neg (by positivity)]
    ring
  linarith

/-- Pointwise Brezis–Lieb Young domination for `|F(v + t) - F(v) - F(t)| ^ r`: for every `ε > 0`,
there exists `D ≥ 0` such that
`|F(v+t) - F(v) - F(t)|^r ≤ ε(|v|^{ra} + |v|^{rb}) + D(|t|^{ra} + |t|^{rb})`. -/
private lemma exists_brezisLieb_young_dom {f : ℝ → ℝ} (hf : Continuous f)
    {r C a b ε : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b) (hε : 0 < ε)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ v t : ℝ,
      |primitiveFromZero f (v + t) - primitiveFromZero f v - primitiveFromZero f t| ^ r ≤
        ε * (|v| ^ (r * a) + |v| ^ (r * b)) + D * (|t| ^ (r * a) + |t| ^ (r * b)) := by
  set K1 : ℝ := C * (2 ^ (a - 1) + 2 ^ (b - 1) + 1) + 1
  have hK1 : 0 < K1 := by positivity
  have hstep1 : ∀ v t : ℝ,
      |primitiveFromZero f (v + t) - primitiveFromZero f v - primitiveFromZero f t| ≤
        K1 * (|v| ^ (a - 1) * |t| + |v| ^ (b - 1) * |t| + |t| ^ a + |t| ^ b) := fun v t ↦ by
    have hint : |∫ θ in (0 : ℝ)..1, f (v + θ * t)| ≤
        C * (2 ^ (a - 1) * (|v| ^ (a - 1) + |t| ^ (a - 1)) +
          2 ^ (b - 1) * (|v| ^ (b - 1) + |t| ^ (b - 1))) := by
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := 1) (f := fun θ : ℝ ↦ f (v + θ * t)) (fun θ hθ ↦ by
          rw [uIoc_of_le zero_le_one] at hθ; rw [Real.norm_eq_abs]
          have hθt : |θ * t| ≤ |t| := by
            rw [abs_mul, abs_of_nonneg hθ.1.le]; exact mul_le_of_le_one_left (abs_nonneg t) hθ.2
          have hsum : |v + θ * t| ≤ |v| + |t| :=
            (abs_add_le v (θ * t)).trans (add_le_add_right hθt _)
          have hpa := (Real.rpow_le_rpow (abs_nonneg _) hsum (by linarith : 0 ≤ a - 1)).trans
            (add_rpow_le_two_rpow_mul (abs_nonneg v) (abs_nonneg t) (by linarith))
          have hpb := (Real.rpow_le_rpow (abs_nonneg _) hsum (by linarith : 0 ≤ b - 1)).trans
            (add_rpow_le_two_rpow_mul (abs_nonneg v) (abs_nonneg t) (by linarith))
          exact (hbound (v + θ * t)).trans (by gcongr))
    have hmul_pow : ∀ {q : ℝ}, 1 < q → |t| ^ (q - 1) * |t| = |t| ^ q := fun {q} hq ↦ by
      rcases (abs_nonneg t).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith), zero_mul, Real.zero_rpow (by linarith)]
      · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
    calc |primitiveFromZero f (v + t) - primitiveFromZero f v - primitiveFromZero f t|
        ≤ |primitiveFromZero f (v + t) - primitiveFromZero f v| + |primitiveFromZero f t| :=
          abs_sub _ _
      _ = |∫ θ in (0 : ℝ)..1, f (v + θ * t)| * |t| + |primitiveFromZero f t| := by
          rw [primitiveFromZero_sub_eq_integral hf, abs_mul]
      _ ≤ C * (2 ^ (a - 1) * (|v| ^ (a - 1) + |t| ^ (a - 1)) +
            2 ^ (b - 1) * (|v| ^ (b - 1) + |t| ^ (b - 1))) * |t| + C * (|t| ^ a + |t| ^ b) :=
          add_le_add (mul_le_mul_of_nonneg_right hint (abs_nonneg t))
            (abs_primitiveFromZero_le hf hC ha hb hbound t)
      _ = C * 2 ^ (a - 1) * (|v| ^ (a - 1) * |t|) + C * 2 ^ (b - 1) * (|v| ^ (b - 1) * |t|) +
          C * (2 ^ (a - 1) + 1) * |t| ^ a + C * (2 ^ (b - 1) + 1) * |t| ^ b := by
          rw [← hmul_pow ha, ← hmul_pow hb]; ring
      _ ≤ K1 * (|v| ^ (a - 1) * |t| + |v| ^ (b - 1) * |t| + |t| ^ a + |t| ^ b) := by
          have h2a : 0 ≤ (2 : ℝ) ^ (a - 1) := by positivity
          have h2b : 0 ≤ (2 : ℝ) ^ (b - 1) := by positivity
          have p1 : 0 ≤ |v| ^ (a - 1) * |t| := by positivity
          have p2 : 0 ≤ |v| ^ (b - 1) * |t| := by positivity
          have p3 : 0 ≤ |t| ^ a := by positivity
          have p4 : 0 ≤ |t| ^ b := by positivity
          have hc1 : C * 2 ^ (a - 1) ≤ K1 := by dsimp [K1]; nlinarith
          have hc2 : C * 2 ^ (b - 1) ≤ K1 := by dsimp [K1]; nlinarith
          have hc3 : C * (2 ^ (a - 1) + 1) ≤ K1 := by dsimp [K1]; nlinarith
          have hc4 : C * (2 ^ (b - 1) + 1) ≤ K1 := by dsimp [K1]; nlinarith
          nlinarith
  set δ₀ : ℝ := (ε / ((2 : ℝ) ^ r * (2 : ℝ) ^ r * K1 ^ r)) ^ (1 / r)
  have hδ₀ : 0 < δ₀ := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨Ca, hCa, hya⟩ := exists_young_rpow_sub_one ha hδ₀
  obtain ⟨Cb, hCb, hyb⟩ := exists_young_rpow_sub_one hb hδ₀
  set D0 : ℝ := (2 : ℝ) ^ r * (2 : ℝ) ^ r * K1 ^ r * max ((Ca + 1) ^ r) ((Cb + 1) ^ r)
  refine ⟨D0, by positivity, fun v t ↦ ?_⟩
  have hlin : |primitiveFromZero f (v + t) - primitiveFromZero f v - primitiveFromZero f t| ≤
      K1 * (δ₀ * (|v| ^ a + |v| ^ b) + ((Ca + 1) * |t| ^ a + (Cb + 1) * |t| ^ b)) := by
    have h1 := hstep1 v t
    have h2 := hya |v| |t| (abs_nonneg v) (abs_nonneg t)
    have h3 := hyb |v| |t| (abs_nonneg v) (abs_nonneg t)
    calc _ ≤ K1 * ((δ₀ * |v| ^ a + Ca * |t| ^ a) + (δ₀ * |v| ^ b + Cb * |t| ^ b) +
              |t| ^ a + |t| ^ b) := h1.trans (mul_le_mul_of_nonneg_left (by linarith) hK1.le)
      _ = _ := by ring
  have hpow_le : |primitiveFromZero f (v + t) - primitiveFromZero f v -
        primitiveFromZero f t| ^ r ≤
      K1 ^ r * (2 : ℝ) ^ r *
        ((δ₀ * (|v| ^ a + |v| ^ b)) ^ r + ((Ca + 1) * |t| ^ a + (Cb + 1) * |t| ^ b) ^ r) := by
    calc _ ≤ (K1 * (δ₀ * (|v| ^ a + |v| ^ b) +
            ((Ca + 1) * |t| ^ a + (Cb + 1) * |t| ^ b))) ^ r :=
          Real.rpow_le_rpow (abs_nonneg _) hlin hr.le
      _ = K1 ^ r * (δ₀ * (|v| ^ a + |v| ^ b) + ((Ca + 1) * |t| ^ a + (Cb + 1) * |t| ^ b)) ^ r :=
          Real.mul_rpow hK1.le (by positivity)
      _ ≤ K1 ^ r * ((2 : ℝ) ^ r *
            ((δ₀ * (|v| ^ a + |v| ^ b)) ^ r + ((Ca + 1) * |t| ^ a + (Cb + 1) * |t| ^ b) ^ r)) := by
          gcongr; exact add_rpow_le_two_rpow_mul (by positivity) (by positivity) hr.le
      _ = _ := by ring
  have hv_term : K1 ^ r * (2 : ℝ) ^ r * (δ₀ * (|v| ^ a + |v| ^ b)) ^ r ≤
      ε * (|v| ^ (r * a) + |v| ^ (r * b)) := by
    rw [Real.mul_rpow hδ₀.le (by positivity)]
    have hsum_v : (|v| ^ a + |v| ^ b) ^ r ≤ (2 : ℝ) ^ r * (|v| ^ (r * a) + |v| ^ (r * b)) := by
      have h := add_rpow_le_two_rpow_mul (Real.rpow_nonneg (abs_nonneg v) a)
        (Real.rpow_nonneg (abs_nonneg v) b) hr.le
      rwa [← Real.rpow_mul (abs_nonneg v), ← Real.rpow_mul (abs_nonneg v),
        mul_comm a r, mul_comm b r] at h
    have hδr : δ₀ ^ r = ε / ((2 : ℝ) ^ r * (2 : ℝ) ^ r * K1 ^ r) := by
      dsimp [δ₀]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr.ne', Real.rpow_one]
    calc K1 ^ r * (2 : ℝ) ^ r * (δ₀ ^ r * (|v| ^ a + |v| ^ b) ^ r)
        ≤ K1 ^ r * (2 : ℝ) ^ r * (δ₀ ^ r * ((2 : ℝ) ^ r * (|v| ^ (r * a) + |v| ^ (r * b)))) := by
          gcongr
      _ = ε * (|v| ^ (r * a) + |v| ^ (r * b)) := by
          rw [hδr]
          have h2r : (2 : ℝ) ^ r ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
          have hKr : K1 ^ r ≠ 0 := (Real.rpow_pos_of_pos hK1 _).ne'
          field_simp [h2r, hKr]
  have ht_term : K1 ^ r * (2 : ℝ) ^ r * ((Ca + 1) * |t| ^ a + (Cb + 1) * |t| ^ b) ^ r ≤
      D0 * (|t| ^ (r * a) + |t| ^ (r * b)) := by
    have hsum_t := add_rpow_le_two_rpow_mul
      (mul_nonneg (by linarith : (0 : ℝ) ≤ Ca + 1) (Real.rpow_nonneg (abs_nonneg t) a))
      (mul_nonneg (by linarith : (0 : ℝ) ≤ Cb + 1) (Real.rpow_nonneg (abs_nonneg t) b)) hr.le
    rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg (abs_nonneg t) a),
      Real.mul_rpow (by linarith) (Real.rpow_nonneg (abs_nonneg t) b),
      ← Real.rpow_mul (abs_nonneg t), ← Real.rpow_mul (abs_nonneg t),
      mul_comm a r, mul_comm b r] at hsum_t
    have hle_max : (Ca + 1) ^ r * |t| ^ (r * a) + (Cb + 1) ^ r * |t| ^ (r * b) ≤
        max ((Ca + 1) ^ r) ((Cb + 1) ^ r) * (|t| ^ (r * a) + |t| ^ (r * b)) := by
      have h1 := le_max_left ((Ca + 1) ^ r) ((Cb + 1) ^ r)
      have h2 := le_max_right ((Ca + 1) ^ r) ((Cb + 1) ^ r)
      have p1 : 0 ≤ |t| ^ (r * a) := Real.rpow_nonneg (abs_nonneg t) _
      have p2 : 0 ≤ |t| ^ (r * b) := Real.rpow_nonneg (abs_nonneg t) _
      nlinarith
    calc K1 ^ r * (2 : ℝ) ^ r * ((Ca + 1) * |t| ^ a + (Cb + 1) * |t| ^ b) ^ r
        ≤ K1 ^ r * (2 : ℝ) ^ r *
            ((2 : ℝ) ^ r * (max ((Ca + 1) ^ r) ((Cb + 1) ^ r) *
              (|t| ^ (r * a) + |t| ^ (r * b)))) := by
          gcongr; exact hsum_t.trans (mul_le_mul_of_nonneg_left hle_max (by positivity))
      _ = D0 * (|t| ^ (r * a) + |t| ^ (r * b)) := by dsimp [D0]; ring
  linarith

/-- **Nemytskii Brezis–Lieb convergence in `L^r`**: for `1 ≤ r < ∞`, `1 < a`, `1 < b`, continuous
`f` with `|f s| ≤ C * (|s|^{a-1} + |s|^{b-1})`, a sequence `(u_n)` bounded in
`L^{ra}(μ) ∩ L^{rb}(μ)` converging `μ`-a.e. to `u ∈ L^{ra}(μ) ∩ L^{rb}(μ)`, and `v_n = u_n - u`,
`eLpNorm (F ∘ u_n - F ∘ v_n - F ∘ u) r μ → 0`. -/
theorem tendsto_eLpNorm_primitive_sub_sub_zero
    {f : ℝ → ℝ} (hf : Continuous f)
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr_top : r ≠ ∞)
    {C a b : ℝ} (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1)))
    {u_seq : ℕ → α → ℝ} {u : α → ℝ}
    (huA : MemLp u (ENNReal.ofReal (r.toReal * a)) μ)
    (huB : MemLp u (ENNReal.ofReal (r.toReal * b)) μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u_seq n x) atTop (𝓝 (u x)))
    {MA MB : ℝ≥0∞} (hMA : MA < ∞) (hMB : MB < ∞)
    (hbddA : ∀ n, eLpNorm (u_seq n) (ENNReal.ofReal (r.toReal * a)) μ ≤ MA)
    (hbddB : ∀ n, eLpNorm (u_seq n) (ENNReal.ofReal (r.toReal * b)) μ ≤ MB) :
    Tendsto (fun n ↦ eLpNorm
      (fun x ↦ primitiveFromZero f (u_seq n x) -
        primitiveFromZero f (u_seq n x - u x) - primitiveFromZero f (u x)) r μ)
      atTop (𝓝 0) := by
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr₀ hr_top
  have hr1_real : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hr_top hr1
  set pA : ℝ≥0∞ := ENNReal.ofReal (r.toReal * a)
  set pB : ℝ≥0∞ := ENNReal.ofReal (r.toReal * b)
  have hpA_pos : 0 < r.toReal * a := by positivity
  have hpB_pos : 0 < r.toReal * b := by positivity
  have hpA_ne0 : pA ≠ 0 := (ENNReal.ofReal_pos.mpr hpA_pos).ne'
  have hpB_ne0 : pB ≠ 0 := (ENNReal.ofReal_pos.mpr hpB_pos).ne'
  have hpA_ge1 : 1 ≤ pA := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hpB_ge1 : 1 ≤ pB := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by nlinarith)
  set KvA : ℝ≥0∞ := MA + eLpNorm u pA μ
  set KvB : ℝ≥0∞ := MB + eLpNorm u pB μ
  have hKvA_lt : KvA < ∞ := ENNReal.add_lt_top.mpr ⟨hMA, huA.eLpNorm_lt_top⟩
  have hKvB_lt : KvB < ∞ := ENNReal.add_lt_top.mpr ⟨hMB, huB.eLpNorm_lt_top⟩
  set B_int : ℝ := KvA.toReal ^ (r.toReal * a) + KvB.toReal ^ (r.toReal * b) + 1
  have hB_pos : 0 < B_int := by positivity
  have hu_memA : ∀ n, MemLp (u_seq n) pA μ := fun n ↦ (hbddA n).trans_lt hMA
  have hu_memB : ∀ n, MemLp (u_seq n) pB μ := fun n ↦ (hbddB n).trans_lt hMB
  have hv_memA : ∀ n, MemLp (fun x ↦ u_seq n x - u x) pA μ := fun n ↦ (hu_memA n).sub huA
  have hv_memB : ∀ n, MemLp (fun x ↦ u_seq n x - u x) pB μ := fun n ↦ (hu_memB n).sub huB
  have hv_int_le : ∀ n, ∫ x, (|u_seq n x - u x| ^ (r.toReal * a) +
      |u_seq n x - u x| ^ (r.toReal * b)) ∂μ ≤ B_int := fun n ↦ by
    have hA_lp : eLpNorm (fun x ↦ u_seq n x - u x) pA μ ≤ KvA :=
      (eLpNorm_sub_le hpA_ge1).trans (add_le_add_left (hbddA n) _)
    have hB_lp : eLpNorm (fun x ↦ u_seq n x - u x) pB μ ≤ KvB :=
      (eLpNorm_sub_le hpB_ge1).trans (add_le_add_left (hbddB n) _)
    have hiA : Integrable (fun x ↦ |u_seq n x - u x| ^ (r.toReal * a)) μ := by
      simpa only [pA, Real.norm_eq_abs, ENNReal.toReal_ofReal hpA_pos.le] using
        (hv_memA n).integrable_norm_rpow hpA_ne0 ENNReal.ofReal_ne_top
    have hiB : Integrable (fun x ↦ |u_seq n x - u x| ^ (r.toReal * b)) μ := by
      simpa only [pB, Real.norm_eq_abs, ENNReal.toReal_ofReal hpB_pos.le] using
        (hv_memB n).integrable_norm_rpow hpB_ne0 ENNReal.ofReal_ne_top
    rw [integral_add hiA hiB]
    have h1 := integral_abs_rpow_le_of_eLpNorm_le hpA_pos (hv_memA n).aestronglyMeasurable
      hKvA_lt hA_lp
    have h2 := integral_abs_rpow_le_of_eLpNorm_le hpB_pos (hv_memB n).aestronglyMeasurable
      hKvB_lt hB_lp
    dsimp [B_int]; linarith
  let Rfun : ℕ → α → ℝ := fun n x ↦
    primitiveFromZero f (u_seq n x) - primitiveFromZero f (u_seq n x - u x) -
      primitiveFromZero f (u x)
  have hR_mem : ∀ n, MemLp (Rfun n) r μ := fun n ↦
    ((memLp_primitiveFromZero_comp hf hr1 hr_top hC ha hb hbound (hu_memA n) (hu_memB n)).sub
      (memLp_primitiveFromZero_comp hf hr1 hr_top hC ha hb hbound (hv_memA n) (hv_memB n))).sub
      (memLp_primitiveFromZero_comp hf hr1 hr_top hC ha hb hbound huA huB)
  have hR_int_lim : Tendsto (fun n ↦ ∫ x, |Rfun n x| ^ r.toReal ∂μ) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    set ε : ℝ := η / (2 * B_int)
    have hε : 0 < ε := by positivity
    obtain ⟨D, hD, hpt_D⟩ := exists_brezisLieb_young_dom hf hrpos hC ha hb hε hbound
    let W : ℕ → α → ℝ := fun n x ↦
      max (|Rfun n x| ^ r.toReal -
        ε * (|u_seq n x - u x| ^ (r.toReal * a) + |u_seq n x - u x| ^ (r.toReal * b))) 0
    have hint_uA : Integrable (fun x ↦ |u x| ^ (r.toReal * a)) μ := by
      simpa only [pA, Real.norm_eq_abs, ENNReal.toReal_ofReal hpA_pos.le] using
        huA.integrable_norm_rpow hpA_ne0 ENNReal.ofReal_ne_top
    have hint_uB : Integrable (fun x ↦ |u x| ^ (r.toReal * b)) μ := by
      simpa only [pB, Real.norm_eq_abs, ENNReal.toReal_ofReal hpB_pos.le] using
        huB.integrable_norm_rpow hpB_ne0 ENNReal.ofReal_ne_top
    have hdom_int : Integrable (fun x ↦ D * (|u x| ^ (r.toReal * a) + |u x| ^ (r.toReal * b))) μ :=
      (hint_uA.add hint_uB).const_mul D
    have hW_meas : ∀ n, AEStronglyMeasurable (W n) μ := fun n ↦ by
      have hmR : AEStronglyMeasurable (fun x ↦ |Rfun n x| ^ r.toReal) μ :=
        ((hR_mem n).aestronglyMeasurable.norm.aemeasurable.pow_const r.toReal).aestronglyMeasurable
      have hmA : AEStronglyMeasurable (fun x ↦ |u_seq n x - u x| ^ (r.toReal * a)) μ :=
        ((hv_memA n).aestronglyMeasurable.norm.aemeasurable.pow_const
          (r.toReal * a)).aestronglyMeasurable
      have hmB : AEStronglyMeasurable (fun x ↦ |u_seq n x - u x| ^ (r.toReal * b)) μ :=
        ((hv_memB n).aestronglyMeasurable.norm.aemeasurable.pow_const
          (r.toReal * b)).aestronglyMeasurable
      exact (hmR.sub ((hmA.add hmB).const_mul ε)).sup aestronglyMeasurable_const
    have hW_le : ∀ n, ∀ᵐ x ∂μ, ‖W n x‖ ≤
        D * (|u x| ^ (r.toReal * a) + |u x| ^ (r.toReal * b)) := fun n ↦ .of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      refine max_le ?_ (by positivity)
      have h := hpt_D (u_seq n x - u x) (u x)
      rw [sub_add_cancel] at h; dsimp [Rfun]; linarith
    have hW_ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ W n x) atTop (𝓝 0) := by
      filter_upwards [hae] with x hx
      have hsub0 : Tendsto (fun n ↦ u_seq n x - u x) atTop (𝓝 0) := by
        simpa using hx.sub_const (u x)
      have hsub0_abs : Tendsto (fun n ↦ |u_seq n x - u x|) atTop (𝓝 0) := by simpa using hsub0.abs
      have hF_un := (continuous_primitiveFromZero hf).continuousAt.tendsto.comp hx
      have hF_vn : Tendsto (fun n ↦ primitiveFromZero f (u_seq n x - u x)) atTop (𝓝 0) := by
        simpa [Function.comp_def, primitiveFromZero_zero] using
          (continuous_primitiveFromZero hf).continuousAt.tendsto.comp hsub0
      have hR0 : Tendsto (fun n ↦ |Rfun n x| ^ r.toReal) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.zero_rpow hrpos.ne'] using
          (Real.continuousAt_rpow_const 0 r.toReal (Or.inr hrpos.le)).tendsto.comp
            (by simpa [Rfun] using ((hF_un.sub hF_vn).sub_const (primitiveFromZero f (u x))).abs)
      have hvnA : Tendsto (fun n ↦ |u_seq n x - u x| ^ (r.toReal * a)) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.zero_rpow hpA_pos.ne'] using
          (Real.continuousAt_rpow_const 0 (r.toReal * a) (Or.inr hpA_pos.le)).tendsto.comp hsub0_abs
      have hvnB : Tendsto (fun n ↦ |u_seq n x - u x| ^ (r.toReal * b)) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.zero_rpow hpB_pos.ne'] using
          (Real.continuousAt_rpow_const 0 (r.toReal * b) (Or.inr hpB_pos.le)).tendsto.comp hsub0_abs
      simpa [W] using
        (hR0.sub ((hvnA.add hvnB).const_mul ε)).max (tendsto_const_nhds (x := (0 : ℝ)))
    have hW_lim : Tendsto (fun n ↦ ∫ x, W n x ∂μ) atTop (𝓝 0) := by
      simpa using tendsto_integral_of_dominated_convergence
        (fun x ↦ D * (|u x| ^ (r.toReal * a) + |u x| ^ (r.toReal * b))) hW_meas hdom_int hW_le hW_ae
    filter_upwards [hW_lim.eventually (gt_mem_nhds (half_pos hη))] with n hWn
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    have hR_int : Integrable (fun x ↦ |Rfun n x| ^ r.toReal) μ := by
      simpa only [Real.norm_eq_abs] using (hR_mem n).integrable_norm_rpow hr₀ hr_top
    have hW_int : Integrable (W n) μ := hdom_int.mono' (hW_meas n) (hW_le n)
    have hv_int : Integrable (fun x ↦ ε * (|u_seq n x - u x| ^ (r.toReal * a) +
        |u_seq n x - u x| ^ (r.toReal * b))) μ := by
      have hiA : Integrable (fun x ↦ |u_seq n x - u x| ^ (r.toReal * a)) μ := by
        simpa only [pA, Real.norm_eq_abs, ENNReal.toReal_ofReal hpA_pos.le] using
          (hv_memA n).integrable_norm_rpow hpA_ne0 ENNReal.ofReal_ne_top
      have hiB : Integrable (fun x ↦ |u_seq n x - u x| ^ (r.toReal * b)) μ := by
        simpa only [pB, Real.norm_eq_abs, ENNReal.toReal_ofReal hpB_pos.le] using
          (hv_memB n).integrable_norm_rpow hpB_ne0 ENNReal.ofReal_ne_top
      exact (hiA.add hiB).const_mul ε
    have hle_sum : ∫ x, |Rfun n x| ^ r.toReal ∂μ ≤
        (∫ x, W n x ∂μ) + ε * ∫ x, (|u_seq n x - u x| ^ (r.toReal * a) +
          |u_seq n x - u x| ^ (r.toReal * b)) ∂μ := by
      rw [← integral_const_mul, ← integral_add hW_int hv_int]
      exact integral_mono hR_int (hW_int.add hv_int) fun x ↦ by
        linarith [le_max_left (|Rfun n x| ^ r.toReal -
          ε * (|u_seq n x - u x| ^ (r.toReal * a) + |u_seq n x - u x| ^ (r.toReal * b))) 0]
    have hmul : ε * ∫ x, (|u_seq n x - u x| ^ (r.toReal * a) +
        |u_seq n x - u x| ^ (r.toReal * b)) ∂μ ≤ η / 2 :=
      (mul_le_mul_of_nonneg_left (hv_int_le n) hε.le).trans_eq
        (by dsimp [ε]; field_simp [hB_pos.ne'])
    linarith
  have hofReal : Tendsto (fun n ↦ (ENNReal.ofReal (∫ x, |Rfun n x| ^ r.toReal ∂μ)) ^ (1 / r.toReal))
      atTop (𝓝 0) := by
    have hc := (ENNReal.continuous_ofReal.tendsto 0 |>.comp hR_int_lim).ennrpow_const (1 / r.toReal)
    rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (div_pos zero_lt_one hrpos)] at hc
    exact hc
  refine hofReal.congr fun n ↦ ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr₀ hr_top (hR_mem n).aestronglyMeasurable]
  have hint_n : Integrable (fun x ↦ |Rfun n x| ^ r.toReal) μ := by
    simpa only [Real.norm_eq_abs] using (hR_mem n).integrable_norm_rpow hr₀ hr_top
  rw [ofReal_integral_eq_lintegral_ofReal hint_n
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  congr 1
  exact lintegral_congr fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hrpos.le]

end GeneralMeasure

section NonlocalChoquardBrezisLieb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- For `g ∈ L^{hlsExp E α}(μ)`, `rieszBochner μ α g` lies in `L^{2N/(N-α)}(μ)`. -/
private lemma memLp_rieszBochner_conj {α : ℝ} (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    {g : E → ℝ} (hg : MemLp g (hlsExp E α) μ) :
    MemLp (rieszBochner μ α g)
      (ENNReal.ofReal (2 * (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - α))) μ := by
  have hN : (0 : ℝ) < finrank ℝ E := hα₀.trans hαN
  have hadd : 0 < (finrank ℝ E : ℝ) + α := add_pos hN hα₀
  have hsub : 0 < (finrank ℝ E : ℝ) - α := sub_pos.mpr hαN
  set pNN : ℝ≥0 := (hlsExp E α).toNNReal
  set qNN : ℝ≥0 := Real.toNNReal (2 * (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - α))
  have hp_coe : ((pNN : ℝ≥0) : ℝ≥0∞) = hlsExp E α := ENNReal.coe_toNNReal hlsExp_ne_top
  have hp_val : (pNN : ℝ) = 2 * (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) + α) := by
    change (hlsExp E α).toReal = _; exact hlsExp_toReal hα₀ hαN
  have hq_val : (qNN : ℝ) = 2 * (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - α) :=
    Real.coe_toNNReal _ (div_nonneg (by positivity) hsub.le)
  have hq_coe : ((qNN : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal (2 * (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - α)) := by
    rw [ENNReal.ofReal]
  have hp1 : (1 : ℝ≥0) < pNN := by
    rw [← ENNReal.coe_lt_coe, ENNReal.coe_one, hp_coe]; exact one_lt_hlsExp hα₀ hαN
  have hpq_inv : (qNN : ℝ)⁻¹ = (pNN : ℝ)⁻¹ - α / (finrank ℝ E : ℝ) := by
    rw [hp_val, hq_val]; field_simp [hN.ne', hadd.ne', hsub.ne']; ring
  obtain ⟨C, hC⟩ := exists_eLpNorm_integral_norm_sub_rpow_smul_le (G := ℝ) μ hα₀ hp1 hpq_inv
  change eLpNorm (rieszBochner μ α g) _ μ < ∞
  rw [← hq_coe]
  have hfun : rieszBochner μ α g =
      fun x ↦ ∫ y, ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) • g y ∂μ :=
    funext fun x ↦ by rw [rieszBochner_def]; simp_rw [smul_eq_mul]
  have hle : eLpNorm (rieszBochner μ α g) qNN μ ≤ (C : ℝ≥0∞) * eLpNorm g (hlsExp E α) μ := by
    rw [hfun, ← hp_coe]; exact hC g
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hg.eLpNorm_lt_top)

/-- Weak convergence `choquardPairing μ α (g_n) φ → 0` when `g_n → 0` a.e. and `(g_n)` is
bounded in `L^{hlsExp E α}(μ)` and `φ ∈ L^{hlsExp E α}(μ)`. -/
private lemma tendsto_choquardPairing_zero_left_of_ae
    {α : ℝ} (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    {g : ℕ → E → ℝ} {φ : E → ℝ}
    (hg_meas : ∀ n, AEStronglyMeasurable (g n) μ) (hφ : MemLp φ (hlsExp E α) μ)
    (hg_ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 0))
    {M : ℝ≥0∞} (hM : M < ∞) (hg_bdd : ∀ n, eLpNorm (g n) (hlsExp E α) μ ≤ M) :
    Tendsto (fun n ↦ choquardPairing μ α (g n) φ) atTop (𝓝 0) := by
  have hN : (0 : ℝ) < finrank ℝ E := hα₀.trans hαN
  have hadd : 0 < (finrank ℝ E : ℝ) + α := add_pos hN hα₀
  have hsub : 0 < (finrank ℝ E : ℝ) - α := sub_pos.mpr hαN
  set q : ℝ≥0∞ := ENNReal.ofReal (2 * (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - α))
  have hpq : (hlsExp E α).toReal.HolderConjugate q.toReal := by
    rw [hlsExp_toReal hα₀ hαN, ENNReal.toReal_ofReal (div_nonneg (by positivity) hsub.le),
      Real.holderConjugate_iff]
    exact ⟨(one_lt_div hadd).mpr (by linarith), by field_simp [hN.ne', hadd.ne', hsub.ne']; ring⟩
  simpa only [choquardPairing_def] using
    tendsto_integral_mul_zero_of_ae_tendsto_zero_of_eLpNorm_bdd
      (one_lt_hlsExp hα₀ hαN) hlsExp_ne_top hpq ENNReal.ofReal_ne_top
      hg_meas (memLp_rieszBochner_conj hα₀ hαN hφ) hg_ae hM hg_bdd

/-- **Nonlocal Choquard Energy Brezis–Lieb Splitting**: for `0 < α < finrank ℝ E`, continuous `f`
with two-exponent growth `|f s| ≤ C * (|s|^{a-1} + |s|^{b-1})` (`1 < a`, `1 < b`), a sequence
`(u_n)` bounded in `L^{ra}(μ) ∩ L^{rb}(μ)` (`r = hlsExp E α`) converging `μ`-a.e. to
`u ∈ L^{ra}(μ) ∩ L^{rb}(μ)`, and `v_n = u_n - u`,
`choquardPairing μ α (F ∘ u_n) (F ∘ u_n) - choquardPairing μ α (F ∘ v_n) (F ∘ v_n)
→ choquardPairing μ α (F ∘ u) (F ∘ u)`. -/
theorem tendsto_choquardPairing_primitive_sub
    {α : ℝ} (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    {f : ℝ → ℝ} (hf : Continuous f)
    {C a b : ℝ} (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1)))
    {u_seq : ℕ → E → ℝ} {u : E → ℝ}
    (hu_meas : ∀ n, AEStronglyMeasurable (u_seq n) μ)
    (huA : MemLp u (ENNReal.ofReal ((hlsExp E α).toReal * a)) μ)
    (huB : MemLp u (ENNReal.ofReal ((hlsExp E α).toReal * b)) μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u_seq n x) atTop (𝓝 (u x)))
    {MA MB : ℝ≥0∞} (hMA : MA < ∞) (hMB : MB < ∞)
    (hbddA : ∀ n, eLpNorm (u_seq n) (ENNReal.ofReal ((hlsExp E α).toReal * a)) μ ≤ MA)
    (hbddB : ∀ n, eLpNorm (u_seq n) (ENNReal.ofReal ((hlsExp E α).toReal * b)) μ ≤ MB) :
    Tendsto (fun n ↦
      choquardPairing μ α (fun x ↦ primitiveFromZero f (u_seq n x))
        (fun x ↦ primitiveFromZero f (u_seq n x)) -
      choquardPairing μ α (fun x ↦ primitiveFromZero f (u_seq n x - u x))
        (fun x ↦ primitiveFromZero f (u_seq n x - u x)))
      atTop (𝓝 (choquardPairing μ α (fun x ↦ primitiveFromZero f (u x))
        (fun x ↦ primitiveFromZero f (u x)))) := by
  have hr1 : 1 ≤ hlsExp E α := (one_lt_hlsExp hα₀ hαN).le
  have hr1_real : 1 ≤ (hlsExp E α).toReal := by simpa using ENNReal.toReal_mono hlsExp_ne_top hr1
  set r := hlsExp E α
  set pA := ENNReal.ofReal (r.toReal * a)
  set pB := ENNReal.ofReal (r.toReal * b)
  have hpA_ge1 : 1 ≤ pA := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hpB_ge1 : 1 ≤ pB := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by nlinarith)
  let Fu : E → ℝ := fun x ↦ primitiveFromZero f (u x)
  let Fun : ℕ → E → ℝ := fun n x ↦ primitiveFromZero f (u_seq n x)
  let Fvn : ℕ → E → ℝ := fun n x ↦ primitiveFromZero f (u_seq n x - u x)
  let wn : ℕ → E → ℝ := fun n x ↦ Fun n x - Fvn n x - Fu x
  have hu_memA : ∀ n, MemLp (u_seq n) pA μ := fun n ↦ (hbddA n).trans_lt hMA
  have hu_memB : ∀ n, MemLp (u_seq n) pB μ := fun n ↦ (hbddB n).trans_lt hMB
  have hFu_lp : MemLp Fu r μ :=
    memLp_primitiveFromZero_comp hf hr1 hlsExp_ne_top hC ha hb hbound huA huB
  have hFun_lp : ∀ n, MemLp (Fun n) r μ := fun n ↦
    memLp_primitiveFromZero_comp hf hr1 hlsExp_ne_top hC ha hb hbound (hu_memA n) (hu_memB n)
  have hFvn_lp : ∀ n, MemLp (Fvn n) r μ := fun n ↦
    memLp_primitiveFromZero_comp hf hr1 hlsExp_ne_top hC ha hb hbound
      ((hu_memA n).sub huA) ((hu_memB n).sub huB)
  have hwn_lp : ∀ n, MemLp (wn n) r μ := fun n ↦ ((hFun_lp n).sub (hFvn_lp n)).sub hFu_lp
  set M_F : ℝ≥0∞ := ENNReal.ofReal C *
    ((MA + eLpNorm u pA μ) ^ a + (MB + eLpNorm u pB μ) ^ b)
  have hMF_lt : M_F < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.rpow_lt_top_of_nonneg (by linarith)
        (ENNReal.add_lt_top.mpr ⟨hMA, huA.eLpNorm_lt_top⟩).ne,
       ENNReal.rpow_lt_top_of_nonneg (by linarith)
        (ENNReal.add_lt_top.mpr ⟨hMB, huB.eLpNorm_lt_top⟩).ne⟩)
  have hFun_bdd : ∀ n, eLpNorm (Fun n) r μ ≤ M_F := fun n ↦
    (eLpNorm_primitiveFromZero_comp_le hf hr1 hlsExp_ne_top hC ha hb hbound (hu_meas n)).trans
      (by dsimp [M_F]; gcongr; exacts [(hbddA n).trans le_self_add, (hbddB n).trans le_self_add])
  have hFvn_bdd : ∀ n, eLpNorm (Fvn n) r μ ≤ M_F := fun n ↦
    (eLpNorm_primitiveFromZero_comp_le hf hr1 hlsExp_ne_top hC ha hb hbound
      ((hu_meas n).sub huA.aestronglyMeasurable)).trans (by
      dsimp [M_F]; gcongr
      · exact (eLpNorm_sub_le hpA_ge1).trans (add_le_add_left (hbddA n) _)
      · exact (eLpNorm_sub_le hpB_ge1).trans (add_le_add_left (hbddB n) _))
  have hwn_real : Tendsto (fun n ↦ (eLpNorm (wn n) r μ).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_eLpNorm_primitive_sub_sub_zero hf hr1 hlsExp_ne_top hC ha hb hbound
        huA huB hae hMA hMB hbddA hbddB)
  have hFvn_ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ Fvn n x) atTop (𝓝 0) := by
    filter_upwards [hae] with x hx
    simpa [Fvn, Function.comp_def, primitiveFromZero_zero] using
      (continuous_primitiveFromZero hf).continuousAt.tendsto.comp
        (by simpa using hx.sub_const (u x) : Tendsto (fun n ↦ u_seq n x - u x) atTop (𝓝 0))
  have hcross : Tendsto (fun n ↦ choquardPairing μ α (Fvn n) Fu) atTop (𝓝 0) :=
    tendsto_choquardPairing_zero_left_of_ae hα₀ hαN (fun n ↦ (hFvn_lp n).aestronglyMeasurable)
      hFu_lp hFvn_ae hMF_lt hFvn_bdd
  obtain ⟨C_hls, hC_hls, hHLS⟩ := exists_hls_const μ hα₀ hαN
  have halg : ∀ n,
      choquardPairing μ α (Fun n) (Fun n) - choquardPairing μ α (Fvn n) (Fvn n) -
        choquardPairing μ α Fu Fu =
      choquardPairing μ α (wn n) (Fun n) + choquardPairing μ α (wn n) (Fvn n) +
        choquardPairing μ α (wn n) Fu + 2 * choquardPairing μ α (Fvn n) Fu := fun n ↦ by
    have hEq : Fun n = wn n + (Fvn n + Fu) := by ext x; simp [wn]
    have h1 : choquardPairing μ α (Fun n) (Fun n) =
        choquardPairing μ α (wn n) (Fun n) + choquardPairing μ α (Fvn n + Fu) (Fun n) := by
      have := choquardPairing_add_left hα₀ hαN (hwn_lp n) ((hFvn_lp n).add hFu_lp) (hFun_lp n)
      rwa [← hEq] at this
    have h2 : choquardPairing μ α (Fvn n + Fu) (Fun n) =
        choquardPairing μ α (Fvn n + Fu) (wn n) +
          choquardPairing μ α (Fvn n + Fu) (Fvn n + Fu) := by
      have := choquardPairing_add_right hα₀ hαN ((hFvn_lp n).add hFu_lp) (hwn_lp n)
        ((hFvn_lp n).add hFu_lp)
      rwa [← hEq] at this
    have h3 : choquardPairing μ α (Fvn n + Fu) (wn n) =
        choquardPairing μ α (wn n) (Fvn n) + choquardPairing μ α (wn n) Fu := by
      rw [choquardPairing_symm hα₀ hαN ((hFvn_lp n).add hFu_lp) (hwn_lp n),
        choquardPairing_add_right hα₀ hαN (hwn_lp n) (hFvn_lp n) hFu_lp]
    have h4 : choquardPairing μ α (Fvn n + Fu) (Fvn n + Fu) =
        choquardPairing μ α (Fvn n) (Fvn n) + 2 * choquardPairing μ α (Fvn n) Fu +
          choquardPairing μ α Fu Fu := by
      rw [choquardPairing_add_left hα₀ hαN (hFvn_lp n) hFu_lp ((hFvn_lp n).add hFu_lp),
        choquardPairing_add_right hα₀ hαN (hFvn_lp n) (hFvn_lp n) hFu_lp,
        choquardPairing_add_right hα₀ hαN hFu_lp (hFvn_lp n) hFu_lp,
        choquardPairing_symm hα₀ hαN hFu_lp (hFvn_lp n)]
      ring
    linarith
  have hB_lim : ∀ (h_seq : ℕ → E → ℝ) (K : ℝ≥0∞), K < ∞ → (∀ n, MemLp (h_seq n) r μ) →
      (∀ n, eLpNorm (h_seq n) r μ ≤ K) →
      Tendsto (fun n ↦ choquardPairing μ α (wn n) (h_seq n)) atTop (𝓝 0) :=
    fun h_seq K hK hh_lp hh_bdd ↦ by
      refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hwn_real.const_mul (C_hls * K.toReal))
      rw [Real.norm_eq_abs]
      have hle := ENNReal.toReal_mono hK.ne (hh_bdd n)
      calc |choquardPairing μ α (wn n) (h_seq n)|
          ≤ C_hls * (eLpNorm (wn n) r μ).toReal * (eLpNorm (h_seq n) r μ).toReal :=
            hHLS (wn n) (h_seq n) (hwn_lp n) (hh_lp n)
        _ ≤ C_hls * (eLpNorm (wn n) r μ).toReal * K.toReal := by gcongr
        _ = C_hls * K.toReal * (eLpNorm (wn n) r μ).toReal := by ring
  have hrem_zero : Tendsto (fun n ↦
      choquardPairing μ α (Fun n) (Fun n) - choquardPairing μ α (Fvn n) (Fvn n) -
        choquardPairing μ α Fu Fu) atTop (𝓝 0) := by
    have hsum := (((hB_lim Fun M_F hMF_lt hFun_lp hFun_bdd).add
      (hB_lim Fvn M_F hMF_lt hFvn_lp hFvn_bdd)).add
      (hB_lim (fun _ ↦ Fu) (eLpNorm Fu r μ) hFu_lp.eLpNorm_lt_top (fun _ ↦ hFu_lp)
        (fun _ ↦ le_rfl))).add (hcross.const_mul 2)
    simpa [halg] using hsum
  simpa using hrem_zero.add_const (choquardPairing μ α Fu Fu)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- Single-exponent weighted convergence helper for truncated Nemytskii differences:
`min(|df n|, C * (|u_n|^{q-1} + |u|^{q-1})) * φ → 0` in `L^r`. -/
private lemma tendsto_eLpNorm_min_rpow_mul_zero
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr_top : r ≠ ∞) {C q : ℝ} (hC : 0 ≤ C) (hq : 1 < q)
    {u_seq df : ℕ → E → ℝ} {u φ : E → ℝ}
    (hu_meas : ∀ n, AEStronglyMeasurable (u_seq n) μ)
    (hdf_meas : ∀ n, AEStronglyMeasurable (df n) μ)
    (huq : MemLp u (ENNReal.ofReal (r.toReal * q)) μ)
    (hφq : MemLp φ (ENNReal.ofReal (r.toReal * q)) μ)
    (hdf_ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ df n x) atTop (𝓝 0))
    {Mq : ℝ≥0∞} (hMq : Mq < ∞)
    (hbdd : ∀ n, eLpNorm (u_seq n) (ENNReal.ofReal (r.toReal * q)) μ ≤ Mq) :
    Tendsto (fun n ↦ eLpNorm
      (fun x ↦ min |df n x| (C * (|u_seq n x| ^ (q - 1) + |u x| ^ (q - 1))) * φ x) r μ)
      atTop (𝓝 0) := by
  let gq : ℕ → E → ℝ := fun n x ↦ min |df n x| (C * (|u_seq n x| ^ (q - 1) + |u x| ^ (q - 1)))
  have hmeas : ∀ n, AEStronglyMeasurable (gq n) μ := fun n ↦ by
    have hm1 : AEStronglyMeasurable (fun x ↦ |u_seq n x| ^ (q - 1)) μ :=
      ((hu_meas n).norm.aemeasurable.pow_const (q - 1)).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun x ↦ |u x| ^ (q - 1)) μ :=
      (huq.aestronglyMeasurable.norm.aemeasurable.pow_const (q - 1)).aestronglyMeasurable
    exact (hdf_meas n).norm.inf ((hm1.add hm2).const_mul C)
  have hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ gq n x) atTop (𝓝 0) := by
    filter_upwards [hdf_ae] with x hx
    exact squeeze_zero (fun n ↦ le_min (abs_nonneg _) (by positivity))
      (fun n ↦ min_le_left _ _) (by simpa using hx.abs)
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr1).ne' hr_top
  set qq : ℝ≥0∞ := ENNReal.ofReal (r.toReal * q / (q - 1))
  have hqq_ge1 : 1 ≤ qq := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr1' : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hr_top hr1
    rw [le_div_iff₀ (sub_pos.mpr hq)]; nlinarith
  have hqq_ne0 : qq ≠ 0 := (zero_lt_one.trans_le hqq_ge1).ne'
  set Mgq : ℝ≥0∞ := ENNReal.ofReal C *
    (Mq ^ (q - 1) + eLpNorm u (ENNReal.ofReal (r.toReal * q)) μ ^ (q - 1))
  have hMgq_lt : Mgq < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.rpow_lt_top_of_nonneg (by linarith) hMq.ne,
       ENNReal.rpow_lt_top_of_nonneg (by linarith) huq.eLpNorm_ne_top⟩)
  have hbdd_gq : ∀ n, eLpNorm (gq n) qq μ ≤ Mgq := fun n ↦ by
    have hdom : ∀ x, ‖gq n x‖ ≤ C * (|u_seq n x| ^ (q - 1) + |u x| ^ (q - 1)) := fun x ↦ by
      rw [Real.norm_of_nonneg (le_min (abs_nonneg _) (by positivity))]; exact min_le_right _ _
    have hqq_mul : ENNReal.ofReal (qq.toReal * (q - 1)) = ENNReal.ofReal (r.toReal * q) := by
      rw [ENNReal.toReal_ofReal (by positivity)]; congr 1; field_simp [(sub_pos.mpr hq).ne']
    calc eLpNorm (gq n) qq μ
        ≤ eLpNorm (fun x ↦ C * (|u_seq n x| ^ (q - 1) + |u x| ^ (q - 1))) qq μ :=
          eLpNorm_mono_real (hmeas n) hdom
      _ = ENNReal.ofReal C * eLpNorm (fun x ↦ |u_seq n x| ^ (q - 1) + |u x| ^ (q - 1)) qq μ := by
          rw [show (fun x ↦ C * (|u_seq n x| ^ (q - 1) + |u x| ^ (q - 1))) =
            C • (fun x ↦ |u_seq n x| ^ (q - 1) + |u x| ^ (q - 1)) from rfl,
            eLpNorm_const_smul, Real.eNorm_of_nonneg hC]
      _ ≤ ENNReal.ofReal C * (eLpNorm (fun x ↦ |u_seq n x| ^ (q - 1)) qq μ +
            eLpNorm (fun x ↦ |u x| ^ (q - 1)) qq μ) := by gcongr; exact eLpNorm_add_le hqq_ge1
      _ = ENNReal.ofReal C * (eLpNorm (u_seq n) (ENNReal.ofReal (r.toReal * q)) μ ^ (q - 1) +
            eLpNorm u (ENNReal.ofReal (r.toReal * q)) μ ^ (q - 1)) := by
          rw [eLpNorm_abs_rpow_eq hqq_ne0 ENNReal.ofReal_ne_top (sub_pos.mpr hq) (hu_meas n),
            eLpNorm_abs_rpow_eq hqq_ne0 ENNReal.ofReal_ne_top (sub_pos.mpr hq)
              huq.aestronglyMeasurable, hqq_mul]
      _ ≤ Mgq := by dsimp [Mgq]; gcongr; exact hbdd n
  exact tendsto_eLpNorm_mul_zero_of_ae_tendsto_zero hr1 hr_top hq hmeas hφq hae hMgq_lt hbdd_gq

/-- **Weak continuity of the Choquard derivative against a fixed test function**: under the
hypotheses of `tendsto_choquardPairing_primitive_sub` and for any fixed
`φ ∈ L^{ra}(μ) ∩ L^{rb}(μ)` (`r = hlsExp E α`),
`choquardPairing μ α (F ∘ u_n) ((f ∘ u_n) * φ) → choquardPairing μ α (F ∘ u) ((f ∘ u) * φ)`. -/
theorem tendsto_choquardPairing_primitive_mul_test
    {α : ℝ} (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    {f : ℝ → ℝ} (hf : Continuous f)
    {C a b : ℝ} (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1)))
    {u_seq : ℕ → E → ℝ} {u φ : E → ℝ}
    (hu_meas : ∀ n, AEStronglyMeasurable (u_seq n) μ)
    (huA : MemLp u (ENNReal.ofReal ((hlsExp E α).toReal * a)) μ)
    (huB : MemLp u (ENNReal.ofReal ((hlsExp E α).toReal * b)) μ)
    (hφA : MemLp φ (ENNReal.ofReal ((hlsExp E α).toReal * a)) μ)
    (hφB : MemLp φ (ENNReal.ofReal ((hlsExp E α).toReal * b)) μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u_seq n x) atTop (𝓝 (u x)))
    {MA MB : ℝ≥0∞} (hMA : MA < ∞) (hMB : MB < ∞)
    (hbddA : ∀ n, eLpNorm (u_seq n) (ENNReal.ofReal ((hlsExp E α).toReal * a)) μ ≤ MA)
    (hbddB : ∀ n, eLpNorm (u_seq n) (ENNReal.ofReal ((hlsExp E α).toReal * b)) μ ≤ MB) :
    Tendsto (fun n ↦
      choquardPairing μ α (fun x ↦ primitiveFromZero f (u_seq n x))
        (fun x ↦ f (u_seq n x) * φ x))
      atTop (𝓝 (choquardPairing μ α (fun x ↦ primitiveFromZero f (u x))
        (fun x ↦ f (u x) * φ x))) := by
  have hr1 : 1 ≤ hlsExp E α := (one_lt_hlsExp hα₀ hαN).le
  set r := hlsExp E α
  let Fu : E → ℝ := fun x ↦ primitiveFromZero f (u x)
  let Fun : ℕ → E → ℝ := fun n x ↦ primitiveFromZero f (u_seq n x)
  let fuφ : E → ℝ := fun x ↦ f (u x) * φ x
  let funφ : ℕ → E → ℝ := fun n x ↦ f (u_seq n x) * φ x
  have hFu_lp : MemLp Fu r μ :=
    memLp_primitiveFromZero_comp hf hr1 hlsExp_ne_top hC ha hb hbound huA huB
  have hFun_lp : ∀ n, MemLp (Fun n) r μ := fun n ↦
    memLp_primitiveFromZero_comp hf hr1 hlsExp_ne_top hC ha hb hbound
      ((hbddA n).trans_lt hMA) ((hbddB n).trans_lt hMB)
  have hfuφ_lp : MemLp fuφ r μ :=
    memLp_mul_comp hf hr1 hlsExp_ne_top hC ha hb hbound huA huB hφA hφB
  have hfunφ_lp : ∀ n, MemLp (funφ n) r μ := fun n ↦
    memLp_mul_comp hf hr1 hlsExp_ne_top hC ha hb hbound
      ((hbddA n).trans_lt hMA) ((hbddB n).trans_lt hMB) hφA hφB
  set M_F : ℝ≥0∞ := ENNReal.ofReal C * (MA ^ a + MB ^ b)
  have hMF_lt : M_F < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.rpow_lt_top_of_nonneg (by linarith) hMA.ne,
       ENNReal.rpow_lt_top_of_nonneg (by linarith) hMB.ne⟩)
  have hFun_bdd : ∀ n, eLpNorm (Fun n) r μ ≤ M_F := fun n ↦
    (eLpNorm_primitiveFromZero_comp_le hf hr1 hlsExp_ne_top hC ha hb hbound (hu_meas n)).trans
      (by dsimp [M_F]; gcongr; exacts [hbddA n, hbddB n])
  let df : ℕ → E → ℝ := fun n x ↦ f (u_seq n x) - f (u x)
  have hdf_meas : ∀ n, AEStronglyMeasurable (df n) μ := fun n ↦
    (hf.comp_aestronglyMeasurable (hu_meas n)).sub
      (hf.comp_aestronglyMeasurable huA.aestronglyMeasurable)
  have hdf_ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ df n x) atTop (𝓝 0) := by
    filter_upwards [hae] with x hx
    simpa [df] using (hf.continuousAt.tendsto.comp hx).sub_const (f (u x))
  let gA : ℕ → E → ℝ := fun n x ↦ min |df n x| (C * (|u_seq n x| ^ (a - 1) + |u x| ^ (a - 1)))
  let gB : ℕ → E → ℝ := fun n x ↦ min |df n x| (C * (|u_seq n x| ^ (b - 1) + |u x| ^ (b - 1)))
  have hgA_lim := tendsto_eLpNorm_min_rpow_mul_zero hr1 hlsExp_ne_top hC ha
    hu_meas hdf_meas huA hφA hdf_ae hMA hbddA
  have hgB_lim := tendsto_eLpNorm_min_rpow_mul_zero hr1 hlsExp_ne_top hC hb
    hu_meas hdf_meas huB hφB hdf_ae hMB hbddB
  have hdfφ_lim : Tendsto (fun n ↦ (eLpNorm (fun x ↦ df n x * φ x) r μ).toReal) atTop (𝓝 0) := by
    have henn : Tendsto (fun n ↦ eLpNorm (fun x ↦ df n x * φ x) r μ) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hgA_lim.add hgB_lim) (fun _ ↦ zero_le) (fun n ↦ ?_)
      have hdom : ∀ x, ‖df n x * φ x‖ ≤ gA n x * |φ x| + gB n x * |φ x| := fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, ← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have h1 : |df n x| ≤ C * (|u_seq n x| ^ (a - 1) + |u x| ^ (a - 1)) +
            C * (|u_seq n x| ^ (b - 1) + |u x| ^ (b - 1)) := by
          have ha1 := hbound (u_seq n x); have ha2 := hbound (u x)
          have htri : |df n x| ≤ |f (u_seq n x)| + |f (u x)| := abs_sub _ _; linarith
        dsimp [gA, gB]
        rcases le_total |df n x| (C * (|u_seq n x| ^ (a - 1) + |u x| ^ (a - 1))) with hleA | hgtA
        · rw [min_eq_left hleA]; linarith [le_min (abs_nonneg (df n x)) (by positivity :
            0 ≤ C * (|u_seq n x| ^ (b - 1) + |u x| ^ (b - 1)))]
        · rw [min_eq_right hgtA]
          rcases le_total |df n x| (C * (|u_seq n x| ^ (b - 1) + |u x| ^ (b - 1))) with hleB | hgtB
          · rw [min_eq_left hleB]
            linarith [show 0 ≤ C * (|u_seq n x| ^ (a - 1) + |u x| ^ (a - 1)) by positivity]
          · rw [min_eq_right hgtB]; exact h1
      have hmgA : AEStronglyMeasurable (gA n) μ := by
        have hm1 : AEStronglyMeasurable (fun x ↦ |u_seq n x| ^ (a - 1)) μ :=
          ((hu_meas n).norm.aemeasurable.pow_const (a - 1)).aestronglyMeasurable
        have hm2 : AEStronglyMeasurable (fun x ↦ |u x| ^ (a - 1)) μ :=
          (huA.aestronglyMeasurable.norm.aemeasurable.pow_const (a - 1)).aestronglyMeasurable
        exact (hdf_meas n).norm.inf ((hm1.add hm2).const_mul C)
      have hmgB : AEStronglyMeasurable (gB n) μ := by
        have hm1 : AEStronglyMeasurable (fun x ↦ |u_seq n x| ^ (b - 1)) μ :=
          ((hu_meas n).norm.aemeasurable.pow_const (b - 1)).aestronglyMeasurable
        have hm2 : AEStronglyMeasurable (fun x ↦ |u x| ^ (b - 1)) μ :=
          (huB.aestronglyMeasurable.norm.aemeasurable.pow_const (b - 1)).aestronglyMeasurable
        exact (hdf_meas n).norm.inf ((hm1.add hm2).const_mul C)
      have hφ_abs : AEStronglyMeasurable (fun x ↦ |φ x|) μ := by
        simpa only [Real.norm_eq_abs] using hφA.aestronglyMeasurable.norm
      calc eLpNorm (fun x ↦ df n x * φ x) r μ
          ≤ eLpNorm (fun x ↦ gA n x * |φ x| + gB n x * |φ x|) r μ :=
            eLpNorm_mono_real ((hdf_meas n).mul hφA.aestronglyMeasurable) hdom
        _ ≤ eLpNorm (fun x ↦ gA n x * |φ x|) r μ + eLpNorm (fun x ↦ gB n x * |φ x|) r μ :=
            eLpNorm_add_le hr1
        _ = eLpNorm (fun x ↦ gA n x * φ x) r μ + eLpNorm (fun x ↦ gB n x * φ x) r μ := by
            congr 1
            · exact eLpNorm_congr_eNorm_ae (hmgA.mul hφ_abs) (hmgA.mul hφA.aestronglyMeasurable)
                (.of_forall fun _ ↦ by simp [eNorm_mul])
            · exact eLpNorm_congr_eNorm_ae (hmgB.mul hφ_abs) (hmgB.mul hφB.aestronglyMeasurable)
                (.of_forall fun _ ↦ by simp [eNorm_mul])
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp henn
  have hdiff_F_ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ Fun n x - Fu x) atTop (𝓝 0) := by
    filter_upwards [hae] with x hx
    simpa [Fun, Fu] using
      ((continuous_primitiveFromZero hf).continuousAt.tendsto.comp hx).sub_const
        (primitiveFromZero f (u x))
  have hterm2 : Tendsto (fun n ↦ choquardPairing μ α (fun x ↦ Fun n x - Fu x) fuφ) atTop (𝓝 0) :=
    tendsto_choquardPairing_zero_left_of_ae hα₀ hαN
      (fun n ↦ (hFun_lp n).aestronglyMeasurable.sub hFu_lp.aestronglyMeasurable) hfuφ_lp
      hdiff_F_ae (ENNReal.add_lt_top.mpr ⟨hMF_lt, hFu_lp.eLpNorm_lt_top⟩)
      (fun n ↦ (eLpNorm_sub_le hr1).trans (add_le_add_left (hFun_bdd n) _))
  obtain ⟨C_hls, hC_hls, hHLS⟩ := exists_hls_const μ hα₀ hαN
  have hlp_df : ∀ n, MemLp (fun x ↦ df n x * φ x) r μ := fun n ↦ by
    have heq : (fun x ↦ df n x * φ x) = funφ n - fuφ := funext fun x ↦ by
      simp [df, funφ, fuφ, sub_mul]
    rw [heq]; exact (hfunφ_lp n).sub hfuφ_lp
  have hterm1 : Tendsto (fun n ↦ choquardPairing μ α (Fun n) (fun x ↦ df n x * φ x))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hdfφ_lim.const_mul (C_hls * M_F.toReal))
    rw [Real.norm_eq_abs]
    have hle := ENNReal.toReal_mono hMF_lt.ne (hFun_bdd n)
    calc |choquardPairing μ α (Fun n) (fun x ↦ df n x * φ x)|
        ≤ C_hls * (eLpNorm (Fun n) r μ).toReal * (eLpNorm (fun x ↦ df n x * φ x) r μ).toReal :=
          hHLS (Fun n) (fun x ↦ df n x * φ x) (hFun_lp n) (hlp_df n)
      _ ≤ C_hls * M_F.toReal * (eLpNorm (fun x ↦ df n x * φ x) r μ).toReal := by gcongr
  have hsplit : ∀ n,
      choquardPairing μ α (Fun n) (funφ n) - choquardPairing μ α Fu fuφ =
      choquardPairing μ α (Fun n) (fun x ↦ df n x * φ x) +
        choquardPairing μ α (fun x ↦ Fun n x - Fu x) fuφ := fun n ↦ by
    have h1 : funφ n = (fun x ↦ df n x * φ x) + fuφ := funext fun x ↦ by
      simp only [Pi.add_apply, df, funφ, fuφ]; ring
    have h2 : Fun n = (Fun n - Fu) + Fu := funext fun x ↦ by
      simp only [Pi.add_apply, Pi.sub_apply]; ring
    have ha1 : choquardPairing μ α (Fun n) (funφ n) =
        choquardPairing μ α (Fun n) (fun x ↦ df n x * φ x) +
          choquardPairing μ α (Fun n) fuφ := by
      have := choquardPairing_add_right hα₀ hαN (hFun_lp n) (hlp_df n) hfuφ_lp
      rwa [← h1] at this
    have ha2 : choquardPairing μ α (Fun n) fuφ =
        choquardPairing μ α (fun x ↦ Fun n x - Fu x) fuφ +
          choquardPairing μ α Fu fuφ := by
      have := choquardPairing_add_left hα₀ hαN ((hFun_lp n).sub hFu_lp) hFu_lp hfuφ_lp
      rwa [← h2] at this
    linarith
  have hdiff_lim : Tendsto (fun n ↦
      choquardPairing μ α (Fun n) (funφ n) - choquardPairing μ α Fu fuφ) atTop (𝓝 0) := by
    simpa [hsplit] using hterm1.add hterm2
  simpa using hdiff_lim.add_const (choquardPairing μ α Fu fuφ)

end NonlocalChoquardBrezisLieb

end TauCeti
