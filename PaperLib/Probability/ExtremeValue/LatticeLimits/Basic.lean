module

public import PaperLib.Probability.Cdf.SurvivalInverse
public import PaperLib.Probability.ExtremeValue.MaxStability
public import PaperLib.Statistics.Survival.Defs
public import Mathlib.Probability.BorelCantelli

import PaperLib.Probability.BorelCantelli.AdjacentDiff
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Relations
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Discrete Anderson–Serfozo Gumbel Envelopes and Galambos Block-Maxima Foundations

Core discrete lattice extreme-value theory (Anderson 1970; Serfozo 1982) and Galambos (1978)
Borel–Cantelli block-maxima foundations:

1. **Prefix sample block maximum (`blockMax`)**: recursion, sublevel/exceedance characterizations,
   measurability, and i.i.d. cumulative distribution power formula.
2. **Discrete Anderson–Serfozo Gumbel envelopes and convergence in probability**:
   - Step-function constancy of `survivalFun` and `cdf` across unit intervals `[n, n + 1)` for
     probability measures supported on `Set.range ((↑) : ℕ → ℝ)`.
   - Anderson–Serfozo comparison predicate `HasLatticeTailComparison μ f q_lo q_hi r_lo r_hi`.
   - Shifted Gumbel lower envelope (`le_liminf_cdf_pow_genInvDecreasing_add_one`), unshifted Gumbel
     upper envelope (`limsup_cdf_pow_genInvDecreasing_le`), and positive-ratio unshifted Gumbel
     lower envelope (`le_liminf_cdf_pow_genInvDecreasing_of_pos`).
   - Lattice log-linear interpolation `latticeLogLinearFun`, Anderson's affine constants
     `latticeAndersonScale` and `latticeAndersonShift`, the two-sided Anderson Gumbel sandwich
     (`le_liminf_cdf_pow_latticeAnderson_and_limsup_le`), and relative quantile equivalence
     (`tendsto_genInvDecreasing_div_latticeAnderson`).
   - Relative convergence in probability of discrete block maxima `M_k / b_k → 1` both on finite
     product spaces `Measure.pi` (`tendsto_measureReal_pi_abs_sup_div_sub_one`) and for i.i.d.
     sequences (`tendsto_measureReal_abs_blockMax_div_sub_one`).
3. **Galambos Borel–Cantelli block-maxima criteria (Theorems 4.4.1 & 4.3.3)**:
   - Deterministic infinitely-often exceedance equivalence `setOf_forall_exists_lt_blockMax_eq`.
   - Galambos Theorem 4.4.1 zero–one law (`measure_frequently_lt_blockMax_eq_zero_iff`,
     `measure_frequently_lt_blockMax_eq_one_iff`) and eventual upper bound
     `ae_eventually_blockMax_le_of_summable`.
   - Galambos lower exceedance criteria: direct CDF-power summability
     (`ae_eventually_lt_blockMax_of_summable_cdf_pow`), exponential survival summability
     (`ae_eventually_lt_blockMax_of_summable_exp`), and sharp weighted-exponential Theorem 4.3.3
     (`ae_eventually_lt_blockMax_of_summable_mul_exp`).

## Main declarations

* `ProbabilityTheory.blockMax`, `ProbabilityTheory.blockMax_def`,
  `ProbabilityTheory.blockMax_apply`, `ProbabilityTheory.measureReal_blockMax_le_iid`.
* `ProbabilityTheory.HasLatticeTailComparison`,
  `ProbabilityTheory.le_liminf_cdf_pow_genInvDecreasing_add_one`,
  `ProbabilityTheory.limsup_cdf_pow_genInvDecreasing_le`,
  `ProbabilityTheory.le_liminf_cdf_pow_genInvDecreasing_of_pos`,
  `ProbabilityTheory.latticeLogLinearFun`, `ProbabilityTheory.latticeAndersonScale`,
  `ProbabilityTheory.latticeAndersonShift`,
  `ProbabilityTheory.le_liminf_cdf_pow_latticeAnderson_and_limsup_le`,
  `ProbabilityTheory.tendsto_genInvDecreasing_div_latticeAnderson`,
  `ProbabilityTheory.tendsto_measureReal_pi_abs_sup_div_sub_one`,
  `ProbabilityTheory.tendsto_measureReal_abs_blockMax_div_sub_one`.
* `ProbabilityTheory.setOf_forall_exists_lt_blockMax_eq`,
  `ProbabilityTheory.measure_frequently_lt_blockMax_eq_zero_iff`,
  `ProbabilityTheory.measure_frequently_lt_blockMax_eq_one_iff`,
  `ProbabilityTheory.ae_eventually_blockMax_le_of_summable`,
  `ProbabilityTheory.ae_eventually_lt_blockMax_of_summable_cdf_pow`,
  `ProbabilityTheory.ae_eventually_lt_blockMax_of_summable_exp`,
  `ProbabilityTheory.ae_eventually_lt_blockMax_of_summable_mul_exp`.
-/

@[expose] public section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Prefix Sample Block Maximum (`blockMax`) -/

section BlockMax

/-- Sample maximum `max_{0 ≤ j ≤ n} Y j ω` of the first `n + 1` variables of `Y : ℕ → Ω → ℝ`. -/
def blockMax {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ Y j ω)

/-- Function-level unfolding of `ProbabilityTheory.blockMax`. -/
theorem blockMax_def {Ω : Type*} (Y : ℕ → Ω → ℝ) :
    blockMax Y = fun n ω ↦
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ Y j ω) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.blockMax` at `(Y, n, ω)`. -/
@[simp, grind =]
theorem blockMax_apply {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    blockMax Y n ω =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ Y j ω) :=
  rfl

/-- Sublevel characterization `blockMax Y n ω ≤ x ↔ ∀ j ≤ n, Y j ω ≤ x`. -/
theorem blockMax_le_iff {Ω : Type*} {Y : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} {x : ℝ} :
    blockMax Y n ω ≤ x ↔ ∀ j ≤ n, Y j ω ≤ x := by
  simp only [blockMax_apply, Finset.sup'_le_iff, Finset.mem_range, Nat.lt_succ_iff]

/-- Exceedance characterization `x < blockMax Y n ω ↔ ∃ j ≤ n, x < Y j ω`. -/
theorem lt_blockMax_iff {Ω : Type*} {Y : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} {x : ℝ} :
    x < blockMax Y n ω ↔ ∃ j ≤ n, x < Y j ω := by
  simp only [blockMax_apply, Finset.lt_sup'_iff, Finset.mem_range, Nat.lt_succ_iff]

/-- At `n = 0`, `blockMax Y 0 ω = Y 0 ω`. -/
@[grind =]
theorem blockMax_zero {Ω : Type*} (Y : ℕ → Ω → ℝ) (ω : Ω) :
    blockMax Y 0 ω = Y 0 ω := by
  simp [blockMax_apply]

/-- One-step recursion `blockMax Y (n + 1) ω = max (blockMax Y n ω) (Y (n + 1) ω)`. -/
theorem blockMax_succ {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    blockMax Y (n + 1) ω = max (blockMax Y n ω) (Y (n + 1) ω) := by
  refine eq_of_forall_ge_iff fun x ↦ ?_
  rw [blockMax_le_iff, max_le_iff, blockMax_le_iff]
  exact ⟨fun h ↦ ⟨fun j hj ↦ h j (Nat.le_succ_of_le hj), h (n + 1) le_rfl⟩,
    fun ⟨h1, h2⟩ j hj ↦ (Nat.of_le_succ hj).elim (h1 j) (fun heq ↦ heq ▸ h2)⟩

/-- Each coordinate `Y j ω` (`j ≤ n`) is bounded above by `blockMax Y n ω`. -/
theorem le_blockMax_of_le {Ω : Type*} (Y : ℕ → Ω → ℝ) {j n : ℕ} (hjn : j ≤ n) (ω : Ω) :
    Y j ω ≤ blockMax Y n ω :=
  (blockMax_le_iff.mp le_rfl) j hjn

/-- Prefix sample maxima `n ↦ blockMax Y n ω` are monotone nondecreasing. -/
theorem monotone_blockMax {Ω : Type*} (Y : ℕ → Ω → ℝ) (ω : Ω) :
    Monotone (fun n ↦ blockMax Y n ω) :=
  fun _ _ hmn ↦ blockMax_le_iff.mpr fun _ hj ↦ le_blockMax_of_le Y (hj.trans hmn) ω

/-- Measurability of `blockMax Y n` when every `Y j` is measurable. -/
@[fun_prop]
theorem measurable_blockMax {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ}
    (hY : ∀ j, Measurable (Y j)) (n : ℕ) : Measurable (blockMax Y n) := by
  induction n with
  | zero =>
    have heq : blockMax Y 0 = Y 0 := funext (blockMax_zero Y)
    exact heq ▸ hY 0
  | succ n ih =>
    have heq : blockMax Y (n + 1) = fun ω ↦ max (blockMax Y n ω) (Y (n + 1) ω) :=
      funext (blockMax_succ Y n)
    exact heq ▸ ih.max (hY (n + 1))

/-- Almost-everywhere measurability of `blockMax Y n` when every `Y j` is a.e. measurable. -/
theorem aemeasurable_blockMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → ℝ}
    (hY : ∀ j, AEMeasurable (Y j) P) (n : ℕ) : AEMeasurable (blockMax Y n) P := by
  induction n with
  | zero =>
    have heq : blockMax Y 0 = Y 0 := funext (blockMax_zero Y)
    exact heq ▸ hY 0
  | succ n ih =>
    have heq : blockMax Y (n + 1) = fun ω ↦ max (blockMax Y n ω) (Y (n + 1) ω) :=
      funext (blockMax_succ Y n)
    exact heq ▸ ih.sup (hY (n + 1))

/-- For independent variables `Y : ℕ → Ω → ℝ` with common law `μ`,
`P.real {ω | blockMax Y n ω ≤ x} = cdf μ x ^ (n + 1)`. -/
theorem measureReal_blockMax_le_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {μ : Measure ℝ} (hindep : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i) μ P) (n : ℕ) (x : ℝ) :
    P.real {ω | blockMax Y n ω ≤ x} = cdf μ x ^ (n + 1) := by
  have hev : {ω | blockMax Y n ω ≤ x} =
      {ω | (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (n + 1) ↦ Y i ω) ≤ x} := by
    ext ω
    simp only [mem_ofPred_eq, blockMax_le_iff, Finset.sup'_le_iff, Finset.mem_univ,
      forall_true_left, Fin.forall_iff, Nat.lt_succ_iff]
  rw [hev, measureReal_setOf_max_le_iid (hindep.precomp Fin.val_injective) (fun i ↦ hlaw i) x,
    Fintype.card_fin]

/-- Measure-valued form `P {ω | blockMax Y n ω ≤ x} = ENNReal.ofReal (cdf μ x ^ (n + 1))` for an
independent sequence `Y` with common law `μ`. -/
theorem measure_blockMax_le_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {μ : Measure ℝ} (hindep : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i) μ P) (n : ℕ) (x : ℝ) :
    P {ω | blockMax Y n ω ≤ x} = ENNReal.ofReal (cdf μ x ^ (n + 1)) := by
  rw [← ofReal_measureReal (μ := P), measureReal_blockMax_le_iid hindep hlaw]

end BlockMax

/-! ### 2. Lattice Support Constancy and Anderson–Serfozo Gumbel Envelopes -/

section AndersonSerfozo

/-- For a Borel probability measure `μ` on `ℝ` supported on `Set.range ((↑) : ℕ → ℝ)` and any
`t ≥ 0`, `survivalFun μ t = survivalFun μ (⌊t⌋₊ : ℝ)`. -/
theorem survivalFun_eq_floor_of_measure_compl_range_natCast {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (range ((↑) : ℕ → ℝ))ᶜ = 0) {t : ℝ} (ht : 0 ≤ t) :
    survivalFun μ t = survivalFun μ (⌊t⌋₊ : ℝ) := by
  rw [survivalFun_eq_measureReal_Ioi, survivalFun_eq_measureReal_Ioi]
  refine measureReal_congr ?_
  have hae : ∀ᵐ x ∂μ, x ∈ range ((↑) : ℕ → ℝ) := ae_iff.mpr hsupp
  filter_upwards [hae] with x ⟨m, hm⟩
  subst hm
  simp only [mem_Ioi, Nat.cast_lt]
  exact (Nat.floor_lt ht).symm

/-- For a Borel probability measure `μ` on `ℝ` supported on `Set.range ((↑) : ℕ → ℝ)` and any
`t ≥ 0`, `cdf μ t = cdf μ (⌊t⌋₊ : ℝ)`. -/
theorem cdf_eq_floor_of_measure_compl_range_natCast {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (range ((↑) : ℕ → ℝ))ᶜ = 0) {t : ℝ} (ht : 0 ≤ t) :
    cdf μ t = cdf μ (⌊t⌋₊ : ℝ) := by
  have h := survivalFun_eq_floor_of_measure_compl_range_natCast hsupp ht
  rw [survivalFun_def, survivalFun_def] at h
  linarith

/-- **Anderson–Serfozo lattice tail comparison predicate**: `μ` is an unbounded `ℕ`-supported Borel
probability measure on `ℝ`, `f : ℝ → ℝ` is continuous and strictly decreasing on `[0, ∞)` with
`f t → 0` at `+∞`, and the lattice survival/step ratios satisfy
`q_lo ≤ liminf (S_μ(n) / f(n)) ≤ limsup (S_μ(n) / f(n)) ≤ q_hi` and
`r_lo ≤ liminf (f(n + 1) / f(n)) ≤ limsup (f(n + 1) / f(n)) ≤ r_hi` with `0 < q_lo ≤ q_hi` and
`0 ≤ r_lo ≤ r_hi < 1`. -/
structure HasLatticeTailComparison (μ : Measure ℝ) (f : ℝ → ℝ)
    (q_lo q_hi r_lo r_hi : ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  measure_compl_range_natCast : μ (range ((↑) : ℕ → ℝ))ᶜ = 0
  rightEndpoint_eq_top : rightEndpoint μ = ⊤
  continuousOn_f : ContinuousOn f (Ici 0)
  strictAntiOn_f : StrictAntiOn f (Ici 0)
  tendsto_f_atTop : Tendsto f atTop (𝓝 0)
  q_lo_pos : 0 < q_lo
  q_lo_le_q_hi : q_lo ≤ q_hi
  r_lo_nonneg : 0 ≤ r_lo
  r_lo_le_r_hi : r_lo ≤ r_hi
  r_hi_lt_one : r_hi < 1
  isBoundedUnder_survival_div :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ survivalFun μ (n : ℝ) / f (n : ℝ))
  q_lo_le_liminf_survival_div :
    q_lo ≤ liminf (fun n : ℕ ↦ survivalFun μ (n : ℝ) / f (n : ℝ)) atTop
  limsup_survival_div_le_q_hi :
    limsup (fun n : ℕ ↦ survivalFun μ (n : ℝ) / f (n : ℝ)) atTop ≤ q_hi
  isBoundedUnder_step_div :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ f ((n + 1 : ℕ) : ℝ) / f (n : ℝ))
  r_lo_le_liminf_step_div :
    r_lo ≤ liminf (fun n : ℕ ↦ f ((n + 1 : ℕ) : ℝ) / f (n : ℝ)) atTop
  limsup_step_div_le_r_hi :
    limsup (fun n : ℕ ↦ f ((n + 1 : ℕ) : ℝ) / f (n : ℝ)) atTop ≤ r_hi

/-- Constructor for `HasLatticeTailComparison` when `S_μ(n) / f(n) → q` (`0 < q`) and
`f(n + 1) / f(n) → r` (`0 ≤ r < 1`). -/
theorem hasLatticeTailComparison_of_tendsto {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {q r : ℝ} (hsupp : μ (range ((↑) : ℕ → ℝ))ᶜ = 0) (htop : rightEndpoint μ = ⊤)
    (hcont : ContinuousOn f (Ici 0)) (hanti : StrictAntiOn f (Ici 0))
    (htend0 : Tendsto f atTop (𝓝 0)) (hq : 0 < q) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hS : Tendsto (fun n : ℕ ↦ survivalFun μ (n : ℝ) / f (n : ℝ)) atTop (𝓝 q))
    (hf : Tendsto (fun n : ℕ ↦ f ((n + 1 : ℕ) : ℝ) / f (n : ℝ)) atTop (𝓝 r)) :
    HasLatticeTailComparison μ f q q r r where
  isProbabilityMeasure := inferInstance
  measure_compl_range_natCast := hsupp
  rightEndpoint_eq_top := htop
  continuousOn_f := hcont
  strictAntiOn_f := hanti
  tendsto_f_atTop := htend0
  q_lo_pos := hq
  q_lo_le_q_hi := le_rfl
  r_lo_nonneg := hr0
  r_lo_le_r_hi := le_rfl
  r_hi_lt_one := hr1
  isBoundedUnder_survival_div := hS.isBoundedUnder_le
  q_lo_le_liminf_survival_div := hS.liminf_eq.symm.le
  limsup_survival_div_le_q_hi := hS.limsup_eq.le
  isBoundedUnder_step_div := hf.isBoundedUnder_le
  r_lo_le_liminf_step_div := hf.liminf_eq.symm.le
  limsup_step_div_le_r_hi := hf.limsup_eq.le

private lemma pos_of_strictAntiOn_Ici_tendsto_zero {f : ℝ → ℝ}
    (hanti : StrictAntiOn f (Ici 0)) (htend0 : Tendsto f atTop (𝓝 0)) {t : ℝ} (ht : 0 ≤ t) :
    0 < f t := by
  have ht1 : (0 : ℝ) ≤ t + 1 := by linarith
  have hlt : f (t + 1) < f t := hanti ht ht1 (lt_add_one t)
  have hge0 : 0 ≤ f (t + 1) := le_of_tendsto htend0
    ((eventually_ge_atTop (t + 1)).mono fun s hs ↦ hanti.antitoneOn ht1 (ht1.trans hs) hs)
  linarith

private lemma isBounded_and_cobounded_cdf_pow (μ : Measure ℝ) (t : ℕ → ℝ) :
    IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ cdf μ (t k) ^ k) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ cdf μ (t k) ^ k) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ cdf μ (t k) ^ k) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ cdf μ (t k) ^ k) := by
  have h0 (k : ℕ) : 0 ≤ cdf μ (t k) ^ k := pow_nonneg (cdf_nonneg μ _) k
  have h1 (k : ℕ) : cdf μ (t k) ^ k ≤ 1 := pow_le_one₀ (cdf_nonneg μ _) (cdf_le_one μ _)
  have hb_le : IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ cdf μ (t k) ^ k) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall h1)⟩
  have hb_ge : IsBoundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ cdf μ (t k) ^ k) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall h0)⟩
  exact ⟨hb_le, hb_ge, hb_ge.isCobounded_le, hb_le.isCobounded_ge⟩

private lemma exp_neg_le_liminf_cdf_pow_of_mul_survivalFun_le {μ : Measure ℝ} {t : ℕ → ℝ} {c : ℝ}
    (hc : 0 ≤ c)
    (hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, (k : ℝ) * survivalFun μ (t k) ≤ c + ε) :
    exp (-c) ≤ liminf (fun k : ℕ ↦ cdf μ (t k) ^ k) atTop := by
  obtain ⟨hb_le, hb_ge, _, hcob_ge⟩ := isBounded_and_cobounded_cdf_pow μ t
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  let M : ℝ := log (1 + η * exp c)
  have hM_pos : 0 < M := log_pos (by linarith [mul_pos hη (exp_pos c)])
  let r : ℝ := min (M / (4 * (c + 1))) (1 / 2)
  have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
  have hr_lt1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hr_half : r ≤ 1 / 2 := min_le_right _ _
  have hr_M : r ≤ M / (4 * (c + 1)) := min_le_left _ _
  have h1r : 1 / 2 ≤ 1 - r := by linarith
  have h1r_pos : 0 < 1 - r := by linarith
  have hdiff_lt : (c + r) / (1 - r) < c + M := by
    have hle : (c + r) / (1 - r) - c ≤ 2 * (c + 1) * r := by
      rw [div_sub' h1r_pos.ne']
      have hnum : c + r - (1 - r) * c = (c + 1) * r := by ring
      rw [hnum, div_le_iff₀ h1r_pos]
      calc (c + 1) * r = ((c + 1) * r) * 1 := (mul_one _).symm
        _ ≤ ((c + 1) * r) * (2 * (1 - r)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * (c + 1) * r * (1 - r) := by ring
    have h2 : 2 * (c + 1) * r ≤ M / 2 := by
      have := mul_le_mul_of_nonneg_left hr_M (by positivity : 0 ≤ 2 * (c + 1))
      have heq : 2 * (c + 1) * (M / (4 * (c + 1))) = M / 2 := by
        field_simp [(by positivity : c + 1 ≠ 0)]; ring
      linarith
    linarith
  have hexp_gt : exp (-c) - η < exp (-((c + r) / (1 - r))) := by
    have h1 : exp (-(c + M)) < exp (-((c + r) / (1 - r))) := exp_lt_exp.mpr (neg_lt_neg hdiff_lt)
    have h2 : exp (-c) - η ≤ exp (-(c + M)) := by
      have hpos_den : 0 < 1 + η * exp c := by linarith [mul_pos hη (exp_pos c)]
      have hM_exp : exp (-M) = (1 + η * exp c)⁻¹ := by
        dsimp only [M]
        rw [exp_neg, exp_log hpos_den]
      rw [neg_add, exp_add, hM_exp, sub_le_iff_le_add]
      calc exp (-c)
          = exp (-c) * ((1 + η * exp c)⁻¹ + η * exp c * (1 + η * exp c)⁻¹) := by
            have : (1 + η * exp c)⁻¹ + η * exp c * (1 + η * exp c)⁻¹ = 1 := by
              field_simp [hpos_den.ne']
            rw [this, mul_one]
        _ = exp (-c) * (1 + η * exp c)⁻¹ + η * (exp (-c) * exp c) * (1 + η * exp c)⁻¹ := by ring
        _ = exp (-c) * (1 + η * exp c)⁻¹ + η * (1 + η * exp c)⁻¹ := by
            rw [← exp_add, neg_add_cancel, exp_zero, mul_one]
        _ ≤ exp (-c) * (1 + η * exp c)⁻¹ + η := by
            have hinv1 : (1 + η * exp c)⁻¹ ≤ 1 :=
              inv_le_one_of_one_le₀ (by linarith [mul_pos hη (exp_pos c)])
            nlinarith
    exact h2.trans_lt h1
  have hS_small : ∀ᶠ k : ℕ in atTop, survivalFun μ (t k) ≤ r := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((c + 1) / r)
    filter_upwards [eventually_ge_atTop N, hev 1 zero_lt_one] with k hk hkc
    have hk_pos : (0 : ℝ) < k := lt_of_le_of_lt (div_nonneg (by linarith) hr_pos.le)
      (hN.trans_le (by exact_mod_cast hk))
    have hkr : c + 1 < (k : ℝ) * r := (div_lt_iff₀ hr_pos).mp (hN.trans_le (by exact_mod_cast hk))
    exact le_of_mul_le_mul_left (hkc.trans hkr.le) hk_pos
  have hpow_ge : ∀ᶠ k : ℕ in atTop,
      exp (-((c + r) / (1 - r))) ≤ cdf μ (t k) ^ k := by
    filter_upwards [hev r hr_pos, hS_small] with k hkr hSr
    have h1S : 0 < 1 - survivalFun μ (t k) := by linarith
    have hexp_step : exp (-(survivalFun μ (t k) / (1 - r))) ≤ cdf μ (t k) := by
      rw [survivalFun_def] at hSr h1S ⊢
      have hcd_pos : 0 < cdf μ (t k) := by linarith
      rw [exp_neg, inv_le_comm₀ (exp_pos _) hcd_pos]
      have hdiv_le : (1 - cdf μ (t k)) / cdf μ (t k) ≤ (1 - cdf μ (t k)) / (1 - r) :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr (cdf_le_one μ _)) h1r_pos (by linarith)
      calc (cdf μ (t k))⁻¹
          = 1 + (1 - cdf μ (t k)) / cdf μ (t k) := by field_simp [hcd_pos.ne']; ring
        _ ≤ 1 + (1 - cdf μ (t k)) / (1 - r) := by linarith
        _ = (1 - cdf μ (t k)) / (1 - r) + 1 := add_comm _ _
        _ ≤ exp ((1 - cdf μ (t k)) / (1 - r)) := add_one_le_exp _
    have hp := pow_le_pow_left₀ (exp_pos _).le hexp_step k
    rw [← exp_nat_mul] at hp
    refine (exp_le_exp.mpr ?_).trans hp
    rw [mul_neg, neg_le_neg_iff, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hkr h1r_pos.le
  have hli : exp (-((c + r) / (1 - r))) ≤ liminf (fun k : ℕ ↦ cdf μ (t k) ^ k) atTop :=
    le_liminf_of_le hcob_ge hpow_ge
  linarith

private lemma apply_genInvDecreasing_of_lt_apply_one {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ici 0)) (hanti : StrictAntiOn f (Ici 0))
    (htend0 : Tendsto f atTop (𝓝 0)) {y : ℝ} (hy0 : 0 < y) (hy1 : y < f 1) :
    f (genInvDecreasing f y) = y :=
  apply_genInvDecreasing_of_lt (hcont.mono Ioi_subset_Ici_self)
    (hanti.antitoneOn.mono Ioi_subset_Ici_self) htend0 zero_lt_one hy0 hy1

private lemma tendsto_genInvDecreasing_nhdsGT_zero_of_strictAntiOn {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ici 0)) (hanti : StrictAntiOn f (Ici 0))
    (htend0 : Tendsto f atTop (𝓝 0)) :
    Tendsto (genInvDecreasing f) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.mpr fun M ↦ ?_
  let X : ℝ := max M 1
  have hX_pos : 0 < X := zero_lt_one.trans_le (le_max_right M 1)
  have hfX_pos : 0 < f X := pos_of_strictAntiOn_Ici_tendsto_zero hanti htend0 hX_pos.le
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Iio (f X), Iio_mem_nhds hfX_pos, fun y ⟨hy_lt, hy_pos⟩ ↦ ?_⟩
  exact (le_max_left M 1).trans
    (lt_genInvDecreasing_of_lt (hcont.mono Ioi_subset_Ici_self)
      (hanti.antitoneOn.mono Ioi_subset_Ici_self) htend0 hX_pos hy_pos hy_lt).le

private lemma tendsto_genInvDecreasing_exp_div_mul_nat {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ici 0)) (hanti : StrictAntiOn f (Ici 0))
    (htend0 : Tendsto f atTop (𝓝 0)) {q : ℝ} (hq : 0 < q) (x : ℝ) :
    Tendsto (fun k : ℕ ↦ exp (-x) / (q * (k : ℝ))) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ genInvDecreasing f (exp (-x) / (q * (k : ℝ)))) atTop atTop := by
  have hy_zero : Tendsto (fun k : ℕ ↦ exp (-x) / (q * (k : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop hq)
  refine ⟨hy_zero, (tendsto_genInvDecreasing_nhdsGT_zero_of_strictAntiOn hcont hanti htend0).comp
    (tendsto_nhdsWithin_iff.mpr ⟨hy_zero, (eventually_gt_atTop 0).mono fun k hk ↦
      div_pos (exp_pos _) (mul_pos hq (Nat.cast_pos.mpr hk))⟩)⟩

/-- **Anderson–Serfozo Theorem (1) — Shifted Gumbel Lower Envelope**: under
`HasLatticeTailComparison μ f q_lo q_hi r_lo r_hi`, for every `x : ℝ`,
`exp (-exp (-x)) ≤ liminf_{k → ∞} cdf μ (genInvDecreasing f (exp (-x) / (q_hi * k)) + 1) ^ k`. -/
theorem le_liminf_cdf_pow_genInvDecreasing_add_one {μ : Measure ℝ} {f : ℝ → ℝ}
    {q_lo q_hi r_lo r_hi : ℝ} (h : HasLatticeTailComparison μ f q_lo q_hi r_lo r_hi) (x : ℝ) :
    exp (-exp (-x)) ≤
      liminf (fun k : ℕ ↦ cdf μ (genInvDecreasing f (exp (-x) / (q_hi * (k : ℝ))) + 1) ^ k)
        atTop := by
  let _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hq_hi : 0 < q_hi := h.q_lo_pos.trans_le h.q_lo_le_q_hi
  obtain ⟨hy_zero, ht_top⟩ := tendsto_genInvDecreasing_exp_div_mul_nat
    h.continuousOn_f h.strictAntiOn_f h.tendsto_f_atTop hq_hi x
  let y : ℕ → ℝ := fun k ↦ exp (-x) / (q_hi * (k : ℝ))
  let t : ℕ → ℝ := fun k ↦ genInvDecreasing f (y k)
  have hm_top : Tendsto (fun k : ℕ ↦ ⌊t k + 1⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (ht_top.atTop_add tendsto_const_nhds)
  refine exp_neg_le_liminf_cdf_pow_of_mul_survivalFun_le (exp_pos (-x)).le fun ε hε ↦ ?_
  let δ := q_hi * ε * exp x
  have hδ_pos : 0 < δ := by positivity
  have hS_ev : ∀ᶠ n : ℕ in atTop, survivalFun μ (n : ℝ) / f (n : ℝ) < q_hi + δ :=
    eventually_lt_of_limsup_lt
      (h.limsup_survival_div_le_q_hi.trans_lt (lt_add_of_pos_right q_hi hδ_pos))
      h.isBoundedUnder_survival_div
  have hf1_pos : 0 < f 1 :=
    pos_of_strictAntiOn_Ici_tendsto_zero h.strictAntiOn_f h.tendsto_f_atTop zero_le_one
  filter_upwards [eventually_gt_atTop 0, hy_zero.eventually (Iio_mem_nhds hf1_pos),
    ht_top.eventually_gt_atTop 0, hm_top.eventually hS_ev] with k hk0 hy_lt htk_pos hSm
  have hyk_pos : 0 < y k := div_pos (exp_pos _) (mul_pos hq_hi (Nat.cast_pos.mpr hk0))
  have hftk : f (t k) = y k :=
    apply_genInvDecreasing_of_lt_apply_one h.continuousOn_f h.strictAntiOn_f h.tendsto_f_atTop
      hyk_pos hy_lt
  have hlt_fl : t k < (⌊t k + 1⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (t k + 1)]
  have hfm_lt : f (⌊t k + 1⌋₊ : ℝ) < y k :=
    hftk ▸ h.strictAntiOn_f htk_pos.le (Nat.cast_nonneg _) hlt_fl
  have hfm_pos : 0 < f (⌊t k + 1⌋₊ : ℝ) :=
    pos_of_strictAntiOn_Ici_tendsto_zero h.strictAntiOn_f h.tendsto_f_atTop (Nat.cast_nonneg _)
  have hS_eq : survivalFun μ (t k + 1) = survivalFun μ (⌊t k + 1⌋₊ : ℝ) :=
    survivalFun_eq_floor_of_measure_compl_range_natCast h.measure_compl_range_natCast (by linarith)
  have hS_le : survivalFun μ (t k + 1) ≤ (q_hi + δ) * y k := by
    rw [hS_eq]
    exact ((div_lt_iff₀ hfm_pos).mp hSm).le.trans
      (mul_le_mul_of_nonneg_left hfm_lt.le (by positivity))
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
  calc (k : ℝ) * survivalFun μ (t k + 1)
      ≤ (k : ℝ) * ((q_hi + δ) * (exp (-x) / (q_hi * (k : ℝ)))) :=
        mul_le_mul_of_nonneg_left hS_le (Nat.cast_nonneg k)
    _ = (1 + δ / q_hi) * exp (-x) := by
        field_simp [hq_hi.ne', hk_ne]
    _ = exp (-x) + ε := by
        have hdq : δ / q_hi = ε * exp x := by dsimp only [δ]; field_simp [hq_hi.ne']
        have hexp_mul : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
        rw [hdq, add_mul, one_mul, mul_assoc, hexp_mul, mul_one]

/-- **Anderson–Serfozo Theorem (2) — Unshifted Gumbel Upper Envelope**: under
`HasLatticeTailComparison μ f q_lo q_hi r_lo r_hi`, for every `x : ℝ`,
`limsup_{k → ∞} cdf μ (genInvDecreasing f (exp (-x) / (q_lo * k))) ^ k ≤ exp (-exp (-x))`. -/
theorem limsup_cdf_pow_genInvDecreasing_le {μ : Measure ℝ} {f : ℝ → ℝ}
    {q_lo q_hi r_lo r_hi : ℝ} (h : HasLatticeTailComparison μ f q_lo q_hi r_lo r_hi) (x : ℝ) :
    limsup (fun k : ℕ ↦ cdf μ (genInvDecreasing f (exp (-x) / (q_lo * (k : ℝ)))) ^ k) atTop ≤
      exp (-exp (-x)) := by
  let _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  let z : ℕ → ℝ := fun k ↦ exp (-x) / (q_lo * (k : ℝ))
  let s : ℕ → ℝ := fun k ↦ genInvDecreasing f (z k)
  obtain ⟨_, _, hcob_le, _⟩ := isBounded_and_cobounded_cdf_pow μ s
  obtain ⟨hz_zero, hs_top⟩ := tendsto_genInvDecreasing_exp_div_mul_nat
    h.continuousOn_f h.strictAntiOn_f h.tendsto_f_atTop h.q_lo_pos x
  have hn_top : Tendsto (fun k : ℕ ↦ ⌊s k⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp hs_top
  have hS_bdd_ge : IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ survivalFun μ (n : ℝ) / f (n : ℝ)) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦
      div_nonneg (survivalFun_nonneg μ _)
        (pos_of_strictAntiOn_Ici_tendsto_zero h.strictAntiOn_f h.tendsto_f_atTop
          (Nat.cast_nonneg n)).le)⟩
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  let r := min (q_lo * log (1 + η * exp (exp (-x))) / (2 * exp (-x))) (q_lo / 2)
  have hq_lo : 0 < q_lo := h.q_lo_pos
  have hlog_pos : 0 < log (1 + η * exp (exp (-x))) :=
    log_pos (by linarith [mul_pos hη (exp_pos (exp (-x)))])
  have hr_pos : 0 < r := lt_min (by positivity) (half_pos hq_lo)
  have hr_lt_q : r < q_lo := (min_le_right _ _).trans_lt (half_lt_self hq_lo)
  have hr_bound : r / q_lo * exp (-x) < log (1 + η * exp (exp (-x))) := by
    have h1 : r ≤ q_lo * log (1 + η * exp (exp (-x))) / (2 * exp (-x)) := min_le_left _ _
    have h2 : r / q_lo * exp (-x) ≤ log (1 + η * exp (exp (-x))) / 2 := by
      have hm := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hq_lo.le)
        (exp_pos (-x)).le
      have heq : q_lo * log (1 + η * exp (exp (-x))) / (2 * exp (-x)) / q_lo * exp (-x) =
          log (1 + η * exp (exp (-x))) / 2 := by
        field_simp [hq_lo.ne', (exp_pos (-x)).ne']
      rwa [heq] at hm
    linarith
  have hexp_close : exp (-((q_lo - r) / q_lo * exp (-x))) < exp (-exp (-x)) + η := by
    have hrew : -((q_lo - r) / q_lo * exp (-x)) = -exp (-x) + r / q_lo * exp (-x) := by
      field_simp [hq_lo.ne']; ring
    rw [hrew, exp_add]
    calc exp (-exp (-x)) * exp (r / q_lo * exp (-x))
        < exp (-exp (-x)) * exp (log (1 + η * exp (exp (-x)))) :=
          mul_lt_mul_of_pos_left (exp_lt_exp.mpr hr_bound) (exp_pos _)
      _ = exp (-exp (-x)) + η := by
          rw [exp_log (by linarith [mul_pos hη (exp_pos (exp (-x)))])]
          have : exp (-exp (-x)) * exp (exp (-x)) = 1 := by
            rw [← exp_add, neg_add_cancel, exp_zero]
          linear_combination η * this
  have hS_ev : ∀ᶠ n : ℕ in atTop, q_lo - r < survivalFun μ (n : ℝ) / f (n : ℝ) :=
    eventually_lt_of_lt_liminf
      (lt_of_lt_of_le (sub_lt_self q_lo hr_pos) h.q_lo_le_liminf_survival_div) hS_bdd_ge
  have hf1_pos : 0 < f 1 :=
    pos_of_strictAntiOn_Ici_tendsto_zero h.strictAntiOn_f h.tendsto_f_atTop zero_le_one
  have hpow_le : ∀ᶠ k : ℕ in atTop,
      cdf μ (s k) ^ k ≤ exp (-((q_lo - r) / q_lo * exp (-x))) := by
    filter_upwards [eventually_gt_atTop 0, hz_zero.eventually (Iio_mem_nhds hf1_pos),
      hs_top.eventually_gt_atTop 0, hn_top.eventually hS_ev] with k hk0 hz_lt hsk_pos hSn
    have hzk_pos : 0 < z k := div_pos (exp_pos _) (mul_pos hq_lo (Nat.cast_pos.mpr hk0))
    have hfsk : f (s k) = z k :=
      apply_genInvDecreasing_of_lt_apply_one h.continuousOn_f h.strictAntiOn_f h.tendsto_f_atTop
        hzk_pos hz_lt
    have hfn_ge : z k ≤ f (⌊s k⌋₊ : ℝ) :=
      hfsk ▸ h.strictAntiOn_f.antitoneOn (Nat.cast_nonneg _) hsk_pos.le (Nat.floor_le hsk_pos.le)
    have hfn_pos : 0 < f (⌊s k⌋₊ : ℝ) :=
      pos_of_strictAntiOn_Ici_tendsto_zero h.strictAntiOn_f h.tendsto_f_atTop (Nat.cast_nonneg _)
    have hS_eq : survivalFun μ (s k) = survivalFun μ (⌊s k⌋₊ : ℝ) :=
      survivalFun_eq_floor_of_measure_compl_range_natCast h.measure_compl_range_natCast hsk_pos.le
    have hS_ge : (q_lo - r) * z k ≤ survivalFun μ (s k) := by
      rw [hS_eq]
      exact (mul_le_mul_of_nonneg_left hfn_ge (sub_pos.mpr hr_lt_q).le).trans
        ((lt_div_iff₀ hfn_pos).mp hSn).le
    have hcdf_le : cdf μ (s k) ≤ exp (-survivalFun μ (s k)) := by
      rw [survivalFun_def]
      simpa using add_one_le_exp (-(1 - cdf μ (s k)))
    have hp := pow_le_pow_left₀ (cdf_nonneg μ _) hcdf_le k
    rw [← exp_nat_mul, mul_neg] at hp
    refine hp.trans (exp_le_exp.mpr (neg_le_neg ?_))
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
    calc (q_lo - r) / q_lo * exp (-x)
        = (k : ℝ) * ((q_lo - r) * (exp (-x) / (q_lo * (k : ℝ)))) := by
          field_simp [hq_lo.ne', hk_ne]
      _ ≤ (k : ℝ) * survivalFun μ (s k) :=
          mul_le_mul_of_nonneg_left hS_ge (Nat.cast_nonneg k)
  exact (limsup_le_of_le hcob_le hpow_le).trans_lt hexp_close

/-- **Anderson–Serfozo Theorem (3) — Unshifted Gumbel Lower Envelope under Positive Step Ratio**:
under `HasLatticeTailComparison μ f q_lo q_hi r_lo r_hi` with `0 < r_lo`, for every `x : ℝ`,
`exp (-r_lo⁻¹ * exp (-x)) ≤ liminf_{k → ∞} cdf μ (genInvDecreasing f (exp (-x) / (q_hi * k))) ^ k`.
-/
theorem le_liminf_cdf_pow_genInvDecreasing_of_pos {μ : Measure ℝ} {f : ℝ → ℝ}
    {q_lo q_hi r_lo r_hi : ℝ} (h : HasLatticeTailComparison μ f q_lo q_hi r_lo r_hi)
    (hr_pos : 0 < r_lo) (x : ℝ) :
    exp (-r_lo⁻¹ * exp (-x)) ≤
      liminf (fun k : ℕ ↦ cdf μ (genInvDecreasing f (exp (-x) / (q_hi * (k : ℝ)))) ^ k) atTop := by
  let _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hq_hi : 0 < q_hi := h.q_lo_pos.trans_le h.q_lo_le_q_hi
  obtain ⟨hy_zero, ht_top⟩ := tendsto_genInvDecreasing_exp_div_mul_nat
    h.continuousOn_f h.strictAntiOn_f h.tendsto_f_atTop hq_hi x
  let y : ℕ → ℝ := fun k ↦ exp (-x) / (q_hi * (k : ℝ))
  let t : ℕ → ℝ := fun k ↦ genInvDecreasing f (y k)
  have hn_top : Tendsto (fun k : ℕ ↦ ⌊t k⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ht_top
  have hf_bdd_ge : IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ f ((n + 1 : ℕ) : ℝ) / f (n : ℝ)) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦
      div_nonneg
        (pos_of_strictAntiOn_Ici_tendsto_zero h.strictAntiOn_f h.tendsto_f_atTop
          (Nat.cast_nonneg _)).le
        (pos_of_strictAntiOn_Ici_tendsto_zero h.strictAntiOn_f h.tendsto_f_atTop
          (Nat.cast_nonneg _)).le)⟩
  rw [neg_mul]
  refine exp_neg_le_liminf_cdf_pow_of_mul_survivalFun_le (by positivity) fun ε hε ↦ ?_
  let d := min (ε * exp x * q_hi * r_lo ^ 2 / (2 * (q_hi + r_lo))) (r_lo / 2)
  have hd_pos : 0 < d := lt_min (by positivity) (half_pos hr_pos)
  have hd_lt_r : d < r_lo := (min_le_right _ _).trans_lt (half_lt_self hr_pos)
  have hd_half : d ≤ r_lo / 2 := min_le_right _ _
  have hrd_pos : 0 < r_lo - d := sub_pos.mpr hd_lt_r
  have hrd_ge : r_lo / 2 ≤ r_lo - d := by linarith
  have hclose : (q_hi + d) / (q_hi * (r_lo - d)) * exp (-x) ≤ r_lo⁻¹ * exp (-x) + ε := by
    have hdiff : (q_hi + d) / (q_hi * (r_lo - d)) - r_lo⁻¹ ≤
        2 * (q_hi + r_lo) * d / (q_hi * r_lo ^ 2) := by
      have hrew : (q_hi + d) / (q_hi * (r_lo - d)) - r_lo⁻¹ =
          (q_hi + r_lo) * d / (q_hi * r_lo * (r_lo - d)) := by
        field_simp [hq_hi.ne', hr_pos.ne', hrd_pos.ne']
        ring
      rw [hrew]
      have hden_ge : q_hi * r_lo ^ 2 / 2 ≤ q_hi * r_lo * (r_lo - d) := by
        calc q_hi * r_lo ^ 2 / 2 = (q_hi * r_lo) * (r_lo / 2) := by ring
          _ ≤ (q_hi * r_lo) * (r_lo - d) :=
              mul_le_mul_of_nonneg_left hrd_ge (mul_pos hq_hi hr_pos).le
      have h1 := div_le_div_of_nonneg_left
        (by positivity : 0 ≤ (q_hi + r_lo) * d) (by positivity : 0 < q_hi * r_lo ^ 2 / 2) hden_ge
      refine h1.trans_eq ?_
      field_simp [hq_hi.ne', hr_pos.ne']
    have hm := mul_le_mul_of_nonneg_right hdiff (exp_pos (-x)).le
    have hd1 : d ≤ ε * exp x * q_hi * r_lo ^ 2 / (2 * (q_hi + r_lo)) := min_le_left _ _
    have hm2 : 2 * (q_hi + r_lo) * d / (q_hi * r_lo ^ 2) * exp (-x) ≤ ε := by
      have h3 := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hd1 (by positivity : 0 ≤ 2 * (q_hi + r_lo)))
          (by positivity : 0 ≤ q_hi * r_lo ^ 2)) (exp_pos (-x)).le
      refine h3.trans_eq ?_
      have hexp_mul : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      have hsimp : 2 * (q_hi + r_lo) * (ε * exp x * q_hi * r_lo ^ 2 / (2 * (q_hi + r_lo))) /
          (q_hi * r_lo ^ 2) * exp (-x) = ε * (exp x * exp (-x)) := by
        field_simp [hq_hi.ne', hr_pos.ne', (by positivity : q_hi + r_lo ≠ 0)]
      rw [hsimp, hexp_mul, mul_one]
    linarith [show ((q_hi + d) / (q_hi * (r_lo - d)) - r_lo⁻¹) * exp (-x) =
      (q_hi + d) / (q_hi * (r_lo - d)) * exp (-x) - r_lo⁻¹ * exp (-x) by ring]
  have hS_ev : ∀ᶠ n : ℕ in atTop, survivalFun μ (n : ℝ) / f (n : ℝ) < q_hi + d :=
    eventually_lt_of_limsup_lt
      (h.limsup_survival_div_le_q_hi.trans_lt (lt_add_of_pos_right q_hi hd_pos))
      h.isBoundedUnder_survival_div
  have hr_ev : ∀ᶠ n : ℕ in atTop, r_lo - d < f ((n + 1 : ℕ) : ℝ) / f (n : ℝ) :=
    eventually_lt_of_lt_liminf
      (lt_of_lt_of_le (sub_lt_self r_lo hd_pos) h.r_lo_le_liminf_step_div) hf_bdd_ge
  have hf1_pos : 0 < f 1 :=
    pos_of_strictAntiOn_Ici_tendsto_zero h.strictAntiOn_f h.tendsto_f_atTop zero_le_one
  filter_upwards [eventually_gt_atTop 0, hy_zero.eventually (Iio_mem_nhds hf1_pos),
    ht_top.eventually_gt_atTop 0, hn_top.eventually (hS_ev.and hr_ev)]
    with k hk0 hy_lt htk_pos ⟨hSn, hrn⟩
  have hyk_pos : 0 < y k := div_pos (exp_pos _) (mul_pos hq_hi (Nat.cast_pos.mpr hk0))
  have hftk : f (t k) = y k :=
    apply_genInvDecreasing_of_lt_apply_one h.continuousOn_f h.strictAntiOn_f h.tendsto_f_atTop
      hyk_pos hy_lt
  have hfn1_le : f ((⌊t k⌋₊ + 1 : ℕ) : ℝ) ≤ y k :=
    hftk ▸ h.strictAntiOn_f.antitoneOn htk_pos.le (Nat.cast_nonneg _)
      (by push_cast; exact (Nat.lt_floor_add_one (t k)).le)
  have hfn_pos : 0 < f (⌊t k⌋₊ : ℝ) :=
    pos_of_strictAntiOn_Ici_tendsto_zero h.strictAntiOn_f h.tendsto_f_atTop (Nat.cast_nonneg _)
  have hfn_le : f (⌊t k⌋₊ : ℝ) ≤ y k / (r_lo - d) := by
    rw [le_div_iff₀ hrd_pos, mul_comm]
    exact ((lt_div_iff₀ hfn_pos).mp hrn).le.trans hfn1_le
  have hS_eq : survivalFun μ (t k) = survivalFun μ (⌊t k⌋₊ : ℝ) :=
    survivalFun_eq_floor_of_measure_compl_range_natCast h.measure_compl_range_natCast htk_pos.le
  have hS_le : survivalFun μ (t k) ≤ (q_hi + d) * (y k / (r_lo - d)) := by
    rw [hS_eq]
    exact ((div_lt_iff₀ hfn_pos).mp hSn).le.trans
      (mul_le_mul_of_nonneg_left hfn_le (by positivity))
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
  have hmul_le : (k : ℝ) * survivalFun μ (t k) ≤
      (q_hi + d) / (q_hi * (r_lo - d)) * exp (-x) := by
    refine (mul_le_mul_of_nonneg_left hS_le (Nat.cast_nonneg k)).trans_eq ?_
    dsimp only [y]
    field_simp [hq_hi.ne', hrd_pos.ne', hk_ne]
  exact hmul_le.trans hclose

/-! ### 3. Log-Linear Lattice Interpolation and Anderson Affine Sandwich -/

/-- Lattice log-linear interpolation `g_f : ℝ → ℝ` of `f : ℝ → ℝ`, equal to `f 0` for `t < 0` and
`exp ((1 - (t - ⌊t⌋₊)) * log (f ⌊t⌋₊) + (t - ⌊t⌋₊) * log (f (⌊t⌋₊ + 1)))` for `t ≥ 0`. -/
noncomputable def latticeLogLinearFun (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < 0 then f 0
  else exp ((1 - (t - (⌊t⌋₊ : ℝ))) * log (f (⌊t⌋₊ : ℝ)) +
    (t - (⌊t⌋₊ : ℝ)) * log (f ((⌊t⌋₊ + 1 : ℕ) : ℝ)))

/-- Function-level unfolding of `ProbabilityTheory.latticeLogLinearFun`. -/
theorem latticeLogLinearFun_def (f : ℝ → ℝ) :
    latticeLogLinearFun f = fun t ↦
      if t < 0 then f 0
      else exp ((1 - (t - (⌊t⌋₊ : ℝ))) * log (f (⌊t⌋₊ : ℝ)) +
        (t - (⌊t⌋₊ : ℝ)) * log (f ((⌊t⌋₊ + 1 : ℕ) : ℝ))) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.latticeLogLinearFun`. -/
@[grind =]
theorem latticeLogLinearFun_apply (f : ℝ → ℝ) (t : ℝ) :
    latticeLogLinearFun f t =
      if t < 0 then f 0
      else exp ((1 - (t - (⌊t⌋₊ : ℝ))) * log (f (⌊t⌋₊ : ℝ)) +
        (t - (⌊t⌋₊ : ℝ)) * log (f ((⌊t⌋₊ + 1 : ℕ) : ℝ))) :=
  rfl

/-- At every natural lattice point `n : ℕ`, `latticeLogLinearFun f n = f n` whenever `0 < f n`. -/
theorem latticeLogLinearFun_natCast {f : ℝ → ℝ} {n : ℕ} (hfn : 0 < f (n : ℝ)) :
    latticeLogLinearFun f (n : ℝ) = f (n : ℝ) := by
  rw [latticeLogLinearFun_apply, ite_eq_right (not_lt.mpr (Nat.cast_nonneg n)),
    Nat.floor_natCast, sub_self, sub_zero, one_mul, zero_mul, add_zero, exp_log hfn]

/-- Anderson scale constant `a = 1 / log (1 / r)` associated with step ratio `r : ℝ`. -/
noncomputable def latticeAndersonScale (r : ℝ) : ℝ :=
  1 / log (1 / r)

/-- Unfolding of `ProbabilityTheory.latticeAndersonScale`. -/
@[simp, grind =]
theorem latticeAndersonScale_def (r : ℝ) : latticeAndersonScale r = 1 / log (1 / r) :=
  rfl

/-- For `r ∈ (0, 1)`, `0 < latticeAndersonScale r`. -/
theorem latticeAndersonScale_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < latticeAndersonScale r :=
  one_div_pos.mpr (log_pos ((one_lt_div hr0).mpr hr1))

/-- Anderson log-linear location shift `b k = (g_f)^←(1 / (q * max k 1))` at sample size `k : ℕ`. -/
noncomputable def latticeAndersonShift (f : ℝ → ℝ) (q : ℝ) (k : ℕ) : ℝ :=
  genInvDecreasing (latticeLogLinearFun f) (1 / (q * (max k 1 : ℕ)))

/-- Unfolding of `ProbabilityTheory.latticeAndersonShift`. -/
theorem latticeAndersonShift_def (f : ℝ → ℝ) (q : ℝ) :
    latticeAndersonShift f q =
      fun k ↦ genInvDecreasing (latticeLogLinearFun f) (1 / (q * (max k 1 : ℕ))) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.latticeAndersonShift`. -/
@[grind =]
theorem latticeAndersonShift_apply (f : ℝ → ℝ) (q : ℝ) (k : ℕ) :
    latticeAndersonShift f q k =
      genInvDecreasing (latticeLogLinearFun f) (1 / (q * (max k 1 : ℕ))) :=
  rfl

private lemma latticeLogLinearFun_eq_on_Icc {f : ℝ → ℝ}
    (hf_pos : ∀ m : ℕ, 0 < f (m : ℝ)) (n : ℕ) {t : ℝ} (ht : t ∈ Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :
    latticeLogLinearFun f t =
      exp ((1 - (t - (n : ℝ))) * log (f (n : ℝ)) +
        (t - (n : ℝ)) * log (f ((n + 1 : ℕ) : ℝ))) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [latticeLogLinearFun_natCast (hf_pos (n + 1))]
    push_cast
    rw [add_sub_cancel_left, sub_self, zero_mul, one_mul, zero_add,
      exp_log (by exact_mod_cast hf_pos (n + 1))]
  · have ht0 : 0 ≤ t := (Nat.cast_nonneg n).trans ht.1
    have hfl : ⌊t⌋₊ = n := (Nat.floor_eq_iff ht0).mpr ⟨ht.1, by exact_mod_cast hlt⟩
    rw [latticeLogLinearFun_apply, ite_eq_right (not_lt.mpr ht0), hfl]

/-- If `f : ℝ → ℝ` is strictly decreasing on `ℕ` with `f (n : ℝ) → 0` as `n → ∞`, then its
log-linear interpolation `latticeLogLinearFun f` is continuous and strictly decreasing on `[0, ∞)`
and tends to `0` at `+∞`. -/
theorem continuousOn_and_strictAntiOn_latticeLogLinearFun_of_nat {f : ℝ → ℝ}
    (hnat : StrictAnti (fun n : ℕ ↦ f (n : ℝ)))
    (htend_nat : Tendsto (fun n : ℕ ↦ f (n : ℝ)) atTop (𝓝 0)) :
    ContinuousOn (latticeLogLinearFun f) (Ici 0) ∧
      StrictAntiOn (latticeLogLinearFun f) (Ici 0) ∧
      Tendsto (latticeLogLinearFun f) atTop (𝓝 0) := by
  have hf_pos (n : ℕ) : 0 < f (n : ℝ) := by
    have hlt : f ((n + 1 : ℕ) : ℝ) < f (n : ℝ) := hnat (Nat.lt_succ_self n)
    have hge0 : 0 ≤ f ((n + 1 : ℕ) : ℝ) := le_of_tendsto htend_nat
      ((eventually_ge_atTop (n + 1)).mono fun m hm ↦ hnat.antitone hm)
    linarith
  have hpiece_cont (n : ℕ) :
      ContinuousOn (latticeLogLinearFun f) (Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    refine ContinuousOn.congr ?_ fun t ht ↦ latticeLogLinearFun_eq_on_Icc hf_pos n ht
    fun_prop
  have hcont : ContinuousOn (latticeLogLinearFun f) (Ici 0) := by
    intro t (ht : 0 ≤ t)
    rcases eq_or_lt_of_le (Nat.floor_le ht) with heq | hgt
    · rcases hn : ⌊t⌋₊ with _ | m
      · have ht0 : t = 0 := by rw [← heq, hn, Nat.cast_zero]
        subst ht0
        have hc0 := hpiece_cont 0 0 ⟨by simp, by simp⟩
        refine hc0.mono_of_mem_nhdsWithin ?_
        simpa using Icc_mem_nhdsGE (zero_lt_one' ℝ)
      · have ht_eq : t = ((m + 1 : ℕ) : ℝ) := by rw [← heq, hn]
        have h_union : ContinuousOn (latticeLogLinearFun f)
            (Icc (m : ℝ) ((m + 1 : ℕ) : ℝ) ∪ Icc ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ)) :=
          (hpiece_cont m).union_of_isClosed (hpiece_cont (m + 1)) isClosed_Icc isClosed_Icc
        have hmem_nhds : Icc (m : ℝ) ((m + 1 : ℕ) : ℝ) ∪
            Icc ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ) ∈ 𝓝 t := by
          have hsub : Icc (m : ℝ) ((m + 2 : ℕ) : ℝ) ⊆
              Icc (m : ℝ) ((m + 1 : ℕ) : ℝ) ∪ Icc ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ) := by
            intro s hs
            rcases le_total s ((m + 1 : ℕ) : ℝ) with h1 | h2
            · exact Or.inl ⟨hs.1, h1⟩
            · exact Or.inr ⟨h2, hs.2⟩
          refine Filter.mem_of_superset (Icc_mem_nhds ?_ ?_) hsub
          · rw [ht_eq]; push_cast; linarith
          · rw [ht_eq]; push_cast; linarith
        exact (h_union.continuousAt hmem_nhds).continuousWithinAt
    · have hlt1 : t < ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one t
      have hc := (hpiece_cont ⌊t⌋₊).continuousAt (Icc_mem_nhds hgt hlt1)
      exact hc.continuousWithinAt
  have hunit_anti (n : ℕ) :
      StrictAntiOn (latticeLogLinearFun f) (Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    intro s hs t ht hst
    rw [latticeLogLinearFun_eq_on_Icc hf_pos n hs, latticeLogLinearFun_eq_on_Icc hf_pos n ht]
    refine exp_lt_exp.mpr ?_
    have hlog_lt : log (f ((n + 1 : ℕ) : ℝ)) < log (f (n : ℝ)) :=
      log_lt_log (hf_pos (n + 1)) (hnat (Nat.lt_succ_self n))
    have hrew (u : ℝ) : (1 - (u - (n : ℝ))) * log (f (n : ℝ)) +
        (u - (n : ℝ)) * log (f ((n + 1 : ℕ) : ℝ)) =
        log (f (n : ℝ)) + (u - (n : ℝ)) * (log (f ((n + 1 : ℕ) : ℝ)) - log (f (n : ℝ))) := by
      ring
    rw [hrew s, hrew t]
    linarith [mul_lt_mul_of_neg_right hst (sub_neg.mpr hlog_lt)]
  have hnat_anti : StrictAnti (fun n : ℕ ↦ latticeLogLinearFun f (n : ℝ)) := by
    intro m n hmn
    dsimp only
    rw [latticeLogLinearFun_natCast (hf_pos m), latticeLogLinearFun_natCast (hf_pos n)]
    exact hnat hmn
  have hstr_anti : StrictAntiOn (latticeLogLinearFun f) (Ici 0) := by
    intro s (hs : 0 ≤ s) t (ht : 0 ≤ t) hst
    have hs_mem : s ∈ Icc (⌊s⌋₊ : ℝ) ((⌊s⌋₊ + 1 : ℕ) : ℝ) :=
      ⟨Nat.floor_le hs, by push_cast; exact (Nat.lt_floor_add_one s).le⟩
    have ht_mem : t ∈ Icc (⌊t⌋₊ : ℝ) ((⌊t⌋₊ + 1 : ℕ) : ℝ) :=
      ⟨Nat.floor_le ht, by push_cast; exact (Nat.lt_floor_add_one t).le⟩
    rcases eq_or_lt_of_le (Nat.floor_mono hst.le) with hfl_eq | hfl_lt
    · exact hunit_anti ⌊s⌋₊ hs_mem (hfl_eq ▸ ht_mem) hst
    · have h1 : latticeLogLinearFun f ((⌊s⌋₊ + 1 : ℕ) : ℝ) ≤ latticeLogLinearFun f s :=
        (hunit_anti ⌊s⌋₊).antitoneOn hs_mem ⟨by push_cast; linarith, le_rfl⟩ hs_mem.2
      have h2 : latticeLogLinearFun f (⌊t⌋₊ : ℝ) ≤ latticeLogLinearFun f ((⌊s⌋₊ + 1 : ℕ) : ℝ) :=
        hnat_anti.antitone (Nat.succ_le_of_lt hfl_lt)
      rcases eq_or_lt_of_le ht_mem.1 with heq_t | hlt_t
      · rcases eq_or_lt_of_le hs_mem.2 with heq_s | hlt_s
        · have hs_fl : ⌊s⌋₊ = ⌊s⌋₊ + 1 := by
            have := congrArg Nat.floor heq_s
            rwa [Nat.floor_natCast] at this
          omega
        · rw [← heq_t]
          exact h2.trans_lt (hunit_anti ⌊s⌋₊ hs_mem ⟨by push_cast; linarith, le_rfl⟩ hlt_s)
      · exact (hunit_anti ⌊t⌋₊ ⟨le_rfl, by push_cast; linarith⟩ ht_mem hlt_t).trans_le (h2.trans h1)
  have htend_g : Tendsto (latticeLogLinearFun f) atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
      (htend_nat.comp tendsto_nat_floor_atTop)
    · rw [latticeLogLinearFun_apply, ite_eq_right (not_lt.mpr ht)]
      exact (exp_pos _).le
    · dsimp only [Function.comp_apply]
      rw [← latticeLogLinearFun_natCast (hf_pos ⌊t⌋₊)]
      exact hstr_anti.antitoneOn (Nat.cast_nonneg _) ht (Nat.floor_le ht)
  exact ⟨hcont, hstr_anti, htend_g⟩

private lemma continuousOn_and_strictAntiOn_latticeLogLinearFun {f : ℝ → ℝ}
    (hanti : StrictAntiOn f (Ici 0)) (htend0 : Tendsto f atTop (𝓝 0)) :
    ContinuousOn (latticeLogLinearFun f) (Ici 0) ∧
      StrictAntiOn (latticeLogLinearFun f) (Ici 0) ∧
      Tendsto (latticeLogLinearFun f) atTop (𝓝 0) :=
  continuousOn_and_strictAntiOn_latticeLogLinearFun_of_nat
    (fun _ _ hmn ↦ hanti (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_lt.mpr hmn))
    (htend0.comp tendsto_natCast_atTop_atTop)

/-- Explicit log-linear formula for `latticeAndersonShift f q k` whenever `0 < q`, `1 ≤ k`, and
`1 / (q * k) < f 0`: setting `m = ⌊f^←(1 / (q * k))⌋₊`,
`latticeAndersonShift f q k = m + log (q * k * f m) / log (f m / f (m + 1))`. -/
theorem latticeAndersonShift_eq_add_div_log {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ici 0)) (hanti : StrictAntiOn f (Ici 0))
    (htend0 : Tendsto f atTop (𝓝 0)) {q : ℝ} (hq : 0 < q) {k : ℕ} (hk : 1 ≤ k)
    (h_lt : 1 / (q * (k : ℝ)) < f 0) :
    let m := ⌊genInvDecreasing f (1 / (q * (k : ℝ)))⌋₊
    latticeAndersonShift f q k =
      (m : ℝ) + log (q * (k : ℝ) * f (m : ℝ)) / log (f (m : ℝ) / f ((m + 1 : ℕ) : ℝ)) := by
  intro m
  obtain ⟨hg_cont, hg_anti, hg_tend⟩ :=
    continuousOn_and_strictAntiOn_latticeLogLinearFun hanti htend0
  have hf_pos (n : ℕ) : 0 < f (n : ℝ) :=
    pos_of_strictAntiOn_Ici_tendsto_zero hanti htend0 (Nat.cast_nonneg n)
  let u : ℝ := 1 / (q * (k : ℝ))
  have hu_pos : 0 < u := div_pos zero_lt_one (mul_pos hq (Nat.cast_pos.mpr (by omega)))
  have hmax : (max k 1 : ℕ) = k := max_eq_left hk
  rw [latticeAndersonShift_apply, hmax]
  change genInvDecreasing (latticeLogLinearFun f) u = _
  have h_ex_gt : ∃ x₀ > 0, u < f x₀ := by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hcont 0 le_rfl)
      ((f 0 - u) / 2) (by linarith)
    refine ⟨δ / 2, half_pos hδ_pos, ?_⟩
    have hb := hδ (half_pos hδ_pos).le (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos)
    rw [Real.dist_eq] at hb
    linarith [(abs_lt.mp hb).1]
  obtain ⟨x₀, hx₀_pos, hfx₀⟩ := h_ex_gt
  have htf_pos : 0 < genInvDecreasing f u :=
    genInvDecreasing_pos_of_lt (hcont.mono Ioi_subset_Ici_self)
      (hanti.antitoneOn.mono Ioi_subset_Ici_self) htend0 hx₀_pos hu_pos hfx₀
  have hfu : f (genInvDecreasing f u) = u :=
    apply_genInvDecreasing_of_lt (hcont.mono Ioi_subset_Ici_self)
      (hanti.antitoneOn.mono Ioi_subset_Ici_self) htend0 hx₀_pos hu_pos hfx₀
  have hfm_ge : u ≤ f (m : ℝ) :=
    hfu ▸ hanti.antitoneOn (Nat.cast_nonneg m) htf_pos.le (Nat.floor_le htf_pos.le)
  have hfm1_lt : f ((m + 1 : ℕ) : ℝ) < u :=
    hfu ▸ hanti htf_pos.le (Nat.cast_nonneg _) (by push_cast; exact Nat.lt_floor_add_one _)
  have h_rat_gt1 : 1 < f (m : ℝ) / f ((m + 1 : ℕ) : ℝ) :=
    (one_lt_div (hf_pos (m + 1))).mpr
      (hanti (Nat.cast_nonneg m) (Nat.cast_nonneg _) (by push_cast; linarith))
  have hden_pos : 0 < log (f (m : ℝ) / f ((m + 1 : ℕ) : ℝ)) := log_pos h_rat_gt1
  have hnum_nn : 0 ≤ log (q * (k : ℝ) * f (m : ℝ)) := by
    refine log_nonneg ?_
    have hqk_pos : 0 < q * (k : ℝ) := mul_pos hq (Nat.cast_pos.mpr (by omega))
    have := (div_le_iff₀' hqk_pos).mp hfm_ge
    linarith
  have hnum_lt : log (q * (k : ℝ) * f (m : ℝ)) < log (f (m : ℝ) / f ((m + 1 : ℕ) : ℝ)) := by
    refine log_lt_log (mul_pos (mul_pos hq (Nat.cast_pos.mpr (by omega))) (hf_pos m)) ?_
    rw [lt_div_iff₀ (hf_pos (m + 1))]
    have hqk_pos : 0 < q * (k : ℝ) := mul_pos hq (Nat.cast_pos.mpr (by omega))
    have hlt1 : q * (k : ℝ) * f ((m + 1 : ℕ) : ℝ) < 1 := by
      have := (lt_div_iff₀' hqk_pos).mp hfm1_lt
      linarith
    calc q * (k : ℝ) * f (m : ℝ) * f ((m + 1 : ℕ) : ℝ)
        = f (m : ℝ) * (q * (k : ℝ) * f ((m + 1 : ℕ) : ℝ)) := by ring
      _ < f (m : ℝ) * 1 := mul_lt_mul_of_pos_left hlt1 (hf_pos m)
      _ = f (m : ℝ) := mul_one _
  let θ := log (q * (k : ℝ) * f (m : ℝ)) / log (f (m : ℝ) / f ((m + 1 : ℕ) : ℝ))
  have hθ_nn : 0 ≤ θ := div_nonneg hnum_nn hden_pos.le
  have hθ_lt1 : θ < 1 := (div_lt_one hden_pos).mpr hnum_lt
  have hb_pos : 0 < (m : ℝ) + θ := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · rw [hm0, Nat.cast_zero, zero_add]
      refine div_pos (log_pos ?_) hden_pos
      have hqk_pos : 0 < q * (k : ℝ) := mul_pos hq (Nat.cast_pos.mpr (by omega))
      rw [hm0, Nat.cast_zero]
      exact (div_lt_iff₀' hqk_pos).mp h_lt
    · exact add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hm_pos) hθ_nn
  have hgb : latticeLogLinearFun f ((m : ℝ) + θ) = u := by
    rw [latticeLogLinearFun_eq_on_Icc hf_pos m ⟨by linarith, by push_cast; linarith⟩]
    rw [add_sub_cancel_left]
    have hqk_pos : 0 < q * (k : ℝ) := mul_pos hq (Nat.cast_pos.mpr (by omega))
    have hexp_eq : (1 - θ) * log (f (m : ℝ)) + θ * log (f ((m + 1 : ℕ) : ℝ)) = log u := by
      dsimp only [θ, u]
      rw [log_div (hf_pos m).ne' (hf_pos (m + 1)).ne', log_mul hqk_pos.ne' (hf_pos m).ne',
        one_div, log_inv]
      have hne : log (f (m : ℝ)) - log (f ((m + 1 : ℕ) : ℝ)) ≠ 0 := by
        rw [← log_div (hf_pos m).ne' (hf_pos (m + 1)).ne']
        exact hden_pos.ne'
      field_simp [hne]
      ring
    rw [hexp_eq, exp_log hu_pos]
  rw [← hgb]
  exact genInvDecreasing_apply_self (hg_anti.mono Ioi_subset_Ici_self) hb_pos

private lemma abs_log_latticeLogLinearFun_sub_le {f : ℝ → ℝ}
    (hf_pos : ∀ n : ℕ, 0 < f (n : ℝ)) {N : ℕ} {c ε : ℝ}
    (hslope : ∀ n ≥ N, |log (f ((n + 1 : ℕ) : ℝ)) - log (f (n : ℝ)) - c| ≤ ε) :
    ∀ {t t' : ℝ}, (N : ℝ) ≤ t → (N : ℝ) ≤ t' →
      |(log (latticeLogLinearFun f t') - c * t') -
        (log (latticeLogLinearFun f t) - c * t)| ≤ ε * |t' - t| := by
  let ψ : ℝ → ℝ := fun u ↦ log (latticeLogLinearFun f u) - c * u
  have hunit : ∀ n ≥ N, ∀ {s t : ℝ}, s ∈ Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) →
      t ∈ Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) → |ψ t - ψ s| ≤ ε * |t - s| := by
    intro n hn s t hs ht
    dsimp only [ψ]
    rw [latticeLogLinearFun_eq_on_Icc hf_pos n hs, latticeLogLinearFun_eq_on_Icc hf_pos n ht,
      log_exp, log_exp]
    have hlin : ((1 - (t - (n : ℝ))) * log (f (n : ℝ)) +
        (t - (n : ℝ)) * log (f ((n + 1 : ℕ) : ℝ)) - c * t) -
        ((1 - (s - (n : ℝ))) * log (f (n : ℝ)) +
          (s - (n : ℝ)) * log (f ((n + 1 : ℕ) : ℝ)) - c * s) =
        (log (f ((n + 1 : ℕ) : ℝ)) - log (f (n : ℝ)) - c) * (t - s) := by ring
    rw [hlin, abs_mul]
    exact mul_le_mul_of_nonneg_right (hslope n hn) (abs_nonneg _)
  have hordered : ∀ {s t : ℝ}, (N : ℝ) ≤ s → s ≤ t → |ψ t - ψ s| ≤ ε * (t - s) := by
    intro s t hs hst
    have hs0 : 0 ≤ s := (Nat.cast_nonneg N).trans hs
    have ht0 : 0 ≤ t := hs0.trans hst
    have hNs : N ≤ ⌊s⌋₊ := (Nat.le_floor_iff hs0).mpr hs
    have hk_eq : ⌊s⌋₊ + (⌊t⌋₊ - ⌊s⌋₊) = ⌊t⌋₊ := Nat.add_sub_of_le (Nat.floor_mono hst)
    suffices h_ind : ∀ (d : ℕ) {s t : ℝ}, (N : ℝ) ≤ s → s ≤ t → ⌊t⌋₊ = ⌊s⌋₊ + d →
        |ψ t - ψ s| ≤ ε * (t - s) from h_ind (⌊t⌋₊ - ⌊s⌋₊) hs hst hk_eq.symm
    intro d
    induction d with
    | zero =>
      intro s t hs hst hfl
      have hNs : N ≤ ⌊s⌋₊ := (Nat.le_floor_iff ((Nat.cast_nonneg N).trans hs)).mpr hs
      have hs_mem : s ∈ Icc (⌊s⌋₊ : ℝ) ((⌊s⌋₊ + 1 : ℕ) : ℝ) :=
        ⟨Nat.floor_le ((Nat.cast_nonneg N).trans hs),
          by push_cast; exact (Nat.lt_floor_add_one s).le⟩
      have ht_mem : t ∈ Icc (⌊s⌋₊ : ℝ) ((⌊s⌋₊ + 1 : ℕ) : ℝ) := by
        have hfl0 : ⌊t⌋₊ = ⌊s⌋₊ := by omega
        exact ⟨hfl0 ▸ Nat.floor_le ((Nat.cast_nonneg N).trans (hs.trans hst)),
          by push_cast; rw [← hfl0]; exact (Nat.lt_floor_add_one t).le⟩
      simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using hunit ⌊s⌋₊ hNs hs_mem ht_mem
    | succ d ih =>
      intro s t hs hst hfl
      have hNs : N ≤ ⌊s⌋₊ := (Nat.le_floor_iff ((Nat.cast_nonneg N).trans hs)).mpr hs
      let mid : ℝ := (⌊s⌋₊ : ℝ) + 1
      have hmid_eq : mid = ((⌊s⌋₊ + 1 : ℕ) : ℝ) := by dsimp only [mid]; push_cast; rfl
      have hsm : s ≤ mid := (Nat.lt_floor_add_one s).le
      have hmt : mid ≤ t := by
        have hle_fl : ⌊s⌋₊ + 1 ≤ ⌊t⌋₊ := by omega
        rw [hmid_eq]
        exact (Nat.cast_le.mpr hle_fl).trans
          (Nat.floor_le ((Nat.cast_nonneg N).trans (hs.trans hst)))
      have h1 : |ψ mid - ψ s| ≤ ε * (mid - s) := by
        simpa only [abs_of_nonneg (sub_nonneg.mpr hsm)] using
          hunit ⌊s⌋₊ hNs ⟨Nat.floor_le ((Nat.cast_nonneg N).trans hs), hmid_eq ▸ hsm⟩
            ⟨by linarith, hmid_eq.le⟩
      have h2 : |ψ t - ψ mid| ≤ ε * (t - mid) := by
        refine ih (hs.trans hsm) hmt ?_
        have hfl_mid : ⌊mid⌋₊ = ⌊s⌋₊ + 1 := by
          rw [hmid_eq]
          exact Nat.floor_natCast (⌊s⌋₊ + 1)
        omega
      calc |ψ t - ψ s|
          = |(ψ t - ψ mid) + (ψ mid - ψ s)| := by congr 1; ring
        _ ≤ |ψ t - ψ mid| + |ψ mid - ψ s| := abs_add_le _ _
        _ ≤ ε * (t - mid) + ε * (mid - s) := add_le_add h2 h1
        _ = ε * (t - s) := by ring
  intro t t' ht ht'
  rcases le_total t t' with hle | hge
  · simpa only [ψ, abs_of_nonneg (sub_nonneg.mpr hle)] using hordered ht hle
  · rw [abs_sub_comm, abs_sub_comm t' t]
    simpa only [ψ, abs_of_nonneg (sub_nonneg.mpr hge)] using hordered ht' hge

private lemma tendsto_latticeLogLinearFun_shift_div {f : ℝ → ℝ}
    (hanti : StrictAntiOn f (Ici 0)) (htend0 : Tendsto f atTop (𝓝 0)) {r : ℝ}
    (hr0 : 0 < r)
    (hr : Tendsto (fun n : ℕ ↦ f ((n + 1 : ℕ) : ℝ) / f (n : ℝ)) atTop (𝓝 r)) (s : ℝ) :
    Tendsto (fun t : ℝ ↦ latticeLogLinearFun f (t + s) / latticeLogLinearFun f t) atTop
      (𝓝 (exp (s * log r))) := by
  have hf_pos (n : ℕ) : 0 < f (n : ℝ) :=
    pos_of_strictAntiOn_Ici_tendsto_zero hanti htend0 (Nat.cast_nonneg n)
  have hg_pos (t : ℝ) : 0 < latticeLogLinearFun f t := by
    rw [latticeLogLinearFun_apply]
    split_ifs with ht
    · simpa using hf_pos 0
    · exact exp_pos _
  have hlog_step : Tendsto (fun n : ℕ ↦
      log (f ((n + 1 : ℕ) : ℝ)) - log (f (n : ℝ))) atTop (𝓝 (log r)) :=
    ((continuousAt_log hr0.ne').tendsto.comp hr).congr fun n ↦
      log_div (hf_pos (n + 1)).ne' (hf_pos n).ne'
  have hlog_shift : Tendsto (fun t : ℝ ↦
      log (latticeLogLinearFun f (t + s)) - log (latticeLogLinearFun f t)) atTop
      (𝓝 (s * log r)) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    let δ := ε / (2 * (|s| + 1))
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlog_step δ hδ_pos
    refine ⟨max (N : ℝ) ((N : ℝ) - s), fun t ht ↦ ?_⟩
    have htN : (N : ℝ) ≤ t := (le_max_left _ _).trans ht
    have htsN : (N : ℝ) ≤ t + s := by linarith [(le_max_right (N : ℝ) ((N : ℝ) - s)).trans ht]
    have hlip := abs_log_latticeLogLinearFun_sub_le hf_pos
      (fun n hn ↦ by
        have hd := hN n hn
        rw [Real.dist_eq] at hd
        exact hd.le) htN htsN
    rw [Real.dist_eq]
    have hrew : log (latticeLogLinearFun f (t + s)) - log (latticeLogLinearFun f t) - s * log r =
        (log (latticeLogLinearFun f (t + s)) - log r * (t + s)) -
          (log (latticeLogLinearFun f t) - log r * t) := by ring
    rw [hrew]
    refine hlip.trans_lt ?_
    rw [show t + s - t = s by ring]
    calc δ * |s| < δ * (|s| + 1) := mul_lt_mul_of_pos_left (lt_add_one |s|) hδ_pos
      _ = ε / 2 := by dsimp only [δ]; field_simp [(by positivity : |s| + 1 ≠ 0)]
      _ < ε := half_lt_self hε
  refine (continuous_exp.tendsto _ |>.comp hlog_shift).congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  rw [exp_sub, exp_log (hg_pos (t + s)), exp_log (hg_pos t)]

/-- **Anderson's Two-Sided Affine Gumbel Sandwich**: if `HasLatticeTailComparison μ f q_lo q_hi r r`
holds with `0 < r < 1` (in particular when `f(n + 1) / f(n) → r`), then for
`a = latticeAndersonScale r` and `b = latticeAndersonShift f q_lo`, one has `0 < a`,
`Tendsto b atTop atTop`, and for every `x : ℝ`,
`exp (-r⁻¹ * (q_hi / q_lo) * exp (-x)) ≤ liminf_{k → ∞} cdf μ (b k + a * x) ^ k` and
`limsup_{k → ∞} cdf μ (b k + a * x) ^ k ≤ exp (-exp (-x))` (specializing at `q_lo = q_hi` to
`exp (-r⁻¹ * exp (-x)) ≤ liminf ≤ limsup ≤ exp (-exp (-x))`). -/
theorem le_liminf_cdf_pow_latticeAnderson_and_limsup_le {μ : Measure ℝ} {f : ℝ → ℝ}
    {q_lo q_hi r : ℝ} (hr0 : 0 < r) (h : HasLatticeTailComparison μ f q_lo q_hi r r) :
    let a := latticeAndersonScale r
    let b := latticeAndersonShift f q_lo
    0 < a ∧ Tendsto b atTop atTop ∧
      ∀ x : ℝ,
        exp (-r⁻¹ * (q_hi / q_lo) * exp (-x)) ≤
          liminf (fun k : ℕ ↦ cdf μ (b k + a * x) ^ k) atTop ∧
        limsup (fun k : ℕ ↦ cdf μ (b k + a * x) ^ k) atTop ≤ exp (-exp (-x)) := by
  intro a b
  let _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hr1 : r < 1 := h.r_hi_lt_one
  have hq_lo : 0 < q_lo := h.q_lo_pos
  have hq_hi : 0 < q_hi := hq_lo.trans_le h.q_lo_le_q_hi
  have ha_pos : 0 < a := latticeAndersonScale_pos hr0 hr1
  obtain ⟨hg_cont, hg_anti, hg_tend⟩ :=
    continuousOn_and_strictAntiOn_latticeLogLinearFun h.strictAntiOn_f h.tendsto_f_atTop
  let g := latticeLogLinearFun f
  have hf_pos (n : ℕ) : 0 < f (n : ℝ) :=
    pos_of_strictAntiOn_Ici_tendsto_zero h.strictAntiOn_f h.tendsto_f_atTop (Nat.cast_nonneg n)
  have hgf_nat (n : ℕ) : g (n : ℝ) = f (n : ℝ) := latticeLogLinearFun_natCast (hf_pos n)
  have hg_comp : HasLatticeTailComparison μ g q_lo q_hi r r := by
    refine
      { isProbabilityMeasure := h.isProbabilityMeasure
        measure_compl_range_natCast := h.measure_compl_range_natCast
        rightEndpoint_eq_top := h.rightEndpoint_eq_top
        continuousOn_f := hg_cont
        strictAntiOn_f := hg_anti
        tendsto_f_atTop := hg_tend
        q_lo_pos := h.q_lo_pos
        q_lo_le_q_hi := h.q_lo_le_q_hi
        r_lo_nonneg := h.r_lo_nonneg
        r_lo_le_r_hi := le_rfl
        r_hi_lt_one := h.r_hi_lt_one
        isBoundedUnder_survival_div := ?_
        q_lo_le_liminf_survival_div := ?_
        limsup_survival_div_le_q_hi := ?_
        isBoundedUnder_step_div := ?_
        r_lo_le_liminf_step_div := ?_
        limsup_step_div_le_r_hi := ?_ }
    · simpa only [hgf_nat] using h.isBoundedUnder_survival_div
    · simpa only [hgf_nat] using h.q_lo_le_liminf_survival_div
    · simpa only [hgf_nat] using h.limsup_survival_div_le_q_hi
    · simpa only [hgf_nat] using h.isBoundedUnder_step_div
    · simpa only [hgf_nat] using h.r_lo_le_liminf_step_div
    · simpa only [hgf_nat] using h.limsup_step_div_le_r_hi
  have hf_ratio : Tendsto (fun n : ℕ ↦ f ((n + 1 : ℕ) : ℝ) / f (n : ℝ)) atTop (𝓝 r) := by
    have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop
        (fun n : ℕ ↦ f ((n + 1 : ℕ) : ℝ) / f (n : ℝ)) :=
      ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦
        div_nonneg (hf_pos (n + 1)).le (hf_pos n).le)⟩
    exact tendsto_of_le_liminf_of_limsup_le h.r_lo_le_liminf_step_div h.limsup_step_div_le_r_hi
      h.isBoundedUnder_step_div hbdd_ge
  have hb_top : Tendsto b atTop atTop := by
    have hu_zero : Tendsto (fun k : ℕ ↦ 1 / (q_lo * (max k 1 : ℕ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 / (q_lo * (k : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop hq_lo)
      exact h1.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ by simp [max_eq_left hk])
    refine (tendsto_genInvDecreasing_nhdsGT_zero_of_strictAntiOn hg_cont hg_anti hg_tend).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hu_zero, Eventually.of_forall fun k ↦ ?_⟩)
    have hmax_pos : (0 : ℝ) < (max k 1 : ℕ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right k 1))
    exact div_pos zero_lt_one (mul_pos hq_lo hmax_pos)
  refine ⟨ha_pos, hb_top, fun x ↦ ?_⟩
  obtain ⟨hb_le, hb_ge, hcob_le, hcob_ge⟩ :=
    isBounded_and_cobounded_cdf_pow μ (fun k ↦ b k + a * x)
  have hshift_lim : Tendsto (fun k : ℕ ↦ q_lo * (k : ℝ) * g (b k + a * x)) atTop
      (𝓝 (exp (-x))) := by
    have h1 := (tendsto_latticeLogLinearFun_shift_div h.strictAntiOn_f h.tendsto_f_atTop
      hr0 hf_ratio (a * x)).comp hb_top
    have ha_log : a * x * log r = -x := by
      dsimp only [a, latticeAndersonScale]
      have hlogr : log (1 / r) = -log r := by rw [one_div, log_inv]
      have hne : log r ≠ 0 := (log_neg hr0 hr1).ne
      rw [hlogr]; field_simp [hne]
    rw [ha_log] at h1
    have hg1_pos : 0 < g 1 := pos_of_strictAntiOn_Ici_tendsto_zero hg_anti hg_tend zero_le_one
    have hu_lt : ∀ᶠ k : ℕ in atTop, 1 / (q_lo * (k : ℝ)) < g 1 :=
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop hq_lo)).eventually
        (Iio_mem_nhds hg1_pos)
    refine h1.congr' (((eventually_ge_atTop 1).and hu_lt).mono fun k ⟨hk1, hlt⟩ ↦ ?_)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hgbk : g (b k) = 1 / (q_lo * (k : ℝ)) := by
      have hbk_eq : b k = genInvDecreasing g (1 / (q_lo * (k : ℝ))) := by
        dsimp only [b]; rw [latticeAndersonShift_apply, max_eq_left hk1]
      rw [hbk_eq]
      exact apply_genInvDecreasing_of_lt_apply_one hg_cont hg_anti hg_tend
        (div_pos zero_lt_one (mul_pos hq_lo hk_pos)) hlt
    dsimp only [Function.comp_apply, g] at hgbk ⊢
    rw [hgbk, one_div, div_inv_eq_mul, mul_comm]
  constructor
  · refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    let c₀ : ℝ := r⁻¹ * (q_hi / q_lo) * exp (-x)
    have hc₀_pos : 0 < c₀ := by positivity
    let M : ℝ := log (1 + η * exp c₀)
    have hM_pos : 0 < M := log_pos (by linarith [mul_pos hη (exp_pos c₀)])
    let d : ℝ := log (1 + M / (2 * c₀))
    have hd_pos : 0 < d := log_pos (by linarith [div_pos hM_pos (by positivity : 0 < 2 * c₀)])
    have hed_eq : exp d = 1 + M / (2 * c₀) :=
      exp_log (by linarith [div_pos hM_pos (by positivity : 0 < 2 * c₀)])
    have hdiff_lt : c₀ * exp d - c₀ < M := by
      rw [hed_eq]
      have heq : c₀ * (1 + M / (2 * c₀)) - c₀ = M / 2 := by
        field_simp [hc₀_pos.ne']; ring
      linarith
    have hclose : exp (-c₀) - η < exp (-c₀ * exp d) := by
      have h1 : exp (-(c₀ + M)) < exp (-c₀ * exp d) := exp_lt_exp.mpr (by linarith)
      have h2 : exp (-c₀) - η ≤ exp (-(c₀ + M)) := by
        have hpos_den : 0 < 1 + η * exp c₀ := by linarith [mul_pos hη (exp_pos c₀)]
        have hM_exp : exp (-M) = (1 + η * exp c₀)⁻¹ := by
          dsimp only [M]; rw [exp_neg, exp_log hpos_den]
        rw [neg_add, exp_add, hM_exp, sub_le_iff_le_add]
        calc exp (-c₀)
            = exp (-c₀) * ((1 + η * exp c₀)⁻¹ + η * exp c₀ * (1 + η * exp c₀)⁻¹) := by
              have : (1 + η * exp c₀)⁻¹ + η * exp c₀ * (1 + η * exp c₀)⁻¹ = 1 := by
                field_simp [hpos_den.ne']
              rw [this, mul_one]
          _ = exp (-c₀) * (1 + η * exp c₀)⁻¹ + η * (exp (-c₀) * exp c₀) * (1 + η * exp c₀)⁻¹ := by
              ring
          _ = exp (-c₀) * (1 + η * exp c₀)⁻¹ + η * (1 + η * exp c₀)⁻¹ := by
              rw [← exp_add, neg_add_cancel, exp_zero, mul_one]
          _ ≤ exp (-c₀) * (1 + η * exp c₀)⁻¹ + η := by
              have hinv1 : (1 + η * exp c₀)⁻¹ ≤ 1 :=
                inv_le_one_of_one_le₀ (by linarith [mul_pos hη (exp_pos c₀)])
              exact add_le_add_right (mul_le_of_le_one_right hη.le hinv1) _
      exact h2.trans_lt h1
    let x' := x - d - log (q_hi / q_lo)
    have hexp_x' : exp (-x') / q_hi = exp (-(x - d)) / q_lo := by
      dsimp only [x']
      rw [show -(x - d - log (q_hi / q_lo)) = -(x - d) + log (q_hi / q_lo) by ring,
        exp_add, exp_log (div_pos hq_hi hq_lo)]
      field_simp [hq_lo.ne', hq_hi.ne']
    have hlt_exp : exp (-x) < exp (-(x - d)) := exp_lt_exp.mpr (by linarith)
    have hg1_pos : 0 < g 1 := pos_of_strictAntiOn_Ici_tendsto_zero hg_anti hg_tend zero_le_one
    have hev_le : ∀ᶠ k : ℕ in atTop,
        genInvDecreasing g (exp (-x') / (q_hi * (k : ℝ))) ≤ b k + a * x := by
      have hu_lt : ∀ᶠ k : ℕ in atTop, exp (-x') / (q_hi * (k : ℝ)) < g 1 :=
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.const_mul_atTop hq_hi)).eventually (Iio_mem_nhds hg1_pos)
      filter_upwards [eventually_gt_atTop 0, hb_top.eventually_gt_atTop (-a * x),
        hshift_lim.eventually (Iio_mem_nhds hlt_exp), hu_lt] with k hk0 hbk_gt hgk hult
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
      have hbax_pos : 0 < b k + a * x := by linarith
      have hg_lt : g (b k + a * x) ≤ exp (-x') / (q_hi * (k : ℝ)) := by
        have h1 : g (b k + a * x) < exp (-(x - d)) / (q_lo * (k : ℝ)) := by
          rw [lt_div_iff₀ (mul_pos hq_lo hk_pos), mul_comm (g _)]
          exact hgk
        refine h1.le.trans_eq ?_
        have hrew1 : exp (-(x - d)) / (q_lo * (k : ℝ)) = (exp (-(x - d)) / q_lo) / (k : ℝ) :=
          (div_div _ _ _).symm
        have hrew2 : exp (-x') / (q_hi * (k : ℝ)) = (exp (-x') / q_hi) / (k : ℝ) :=
          (div_div _ _ _).symm
        rw [hrew1, hrew2, hexp_x']
      exact genInvDecreasing_le_of_le hbax_pos hg_lt
    have hcdf_mono : ∀ᶠ k : ℕ in atTop,
        cdf μ (genInvDecreasing g (exp (-x') / (q_hi * (k : ℝ)))) ^ k ≤
          cdf μ (b k + a * x) ^ k :=
      hev_le.mono fun k hle ↦ pow_le_pow_left₀ (cdf_nonneg μ _) (monotone_cdf μ hle) k
    obtain ⟨_, hb_ge', _, _⟩ := isBounded_and_cobounded_cdf_pow μ
      (fun k ↦ genInvDecreasing g (exp (-x') / (q_hi * (k : ℝ))))
    have hli_le : liminf (fun k : ℕ ↦
        cdf μ (genInvDecreasing g (exp (-x') / (q_hi * (k : ℝ)))) ^ k) atTop ≤
        liminf (fun k : ℕ ↦ cdf μ (b k + a * x) ^ k) atTop :=
      liminf_le_liminf hcdf_mono hb_ge' hcob_ge
    have hbase := le_liminf_cdf_pow_genInvDecreasing_of_pos hg_comp hr0 x'
    have hbase_eq : exp (-r⁻¹ * exp (-x')) = exp (-c₀ * exp d) := by
      congr 1
      dsimp only [x', c₀]
      rw [show -(x - d - log (q_hi / q_lo)) = (-x + d) + log (q_hi / q_lo) by ring,
        exp_add, exp_add, exp_log (div_pos hq_hi hq_lo)]
      ring
    rw [hbase_eq] at hbase
    have hfin : exp (-c₀) - η < liminf (fun k : ℕ ↦ cdf μ (b k + a * x) ^ k) atTop :=
      hclose.trans_le (hbase.trans hli_le)
    have hneg_c₀ : -c₀ = -r⁻¹ * (q_hi / q_lo) * exp (-x) := by dsimp only [c₀]; ring
    rw [hneg_c₀] at hfin
    exact sub_lt_iff_lt_add.mp hfin
  · refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    let c₁ : ℝ := exp (-x)
    let M₁ : ℝ := log (1 + η * exp c₁)
    have hM₁_pos : 0 < M₁ := log_pos (by linarith [mul_pos hη (exp_pos c₁)])
    let d : ℝ := -log (max (1 - M₁ / (2 * c₁)) (1 / 2))
    have hmax_pos : 0 < max (1 - M₁ / (2 * c₁)) (1 / 2) :=
      lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hmax_lt1 : max (1 - M₁ / (2 * c₁)) (1 / 2) < 1 :=
      max_lt (sub_lt_self 1 (div_pos hM₁_pos (by positivity))) (by norm_num)
    have hd_pos : 0 < d := neg_pos.mpr (log_neg hmax_pos hmax_lt1)
    have hed_eq : exp (-d) = max (1 - M₁ / (2 * c₁)) (1 / 2) := by
      dsimp only [d]; rw [neg_neg, exp_log hmax_pos]
    have hclose : exp (-exp (-(x + d))) < exp (-c₁) + η := by
      have harg_gt : c₁ - M₁ < c₁ * exp (-d) := by
        rw [hed_eq]
        have hge : 1 - M₁ / (2 * c₁) ≤ max (1 - M₁ / (2 * c₁)) (1 / 2) := le_max_left _ _
        have hm := mul_le_mul_of_nonneg_left hge (exp_pos (-x)).le
        have heq : c₁ * (1 - M₁ / (2 * c₁)) = c₁ - M₁ / 2 := by
          dsimp only [c₁]; field_simp [(exp_pos (-x)).ne']
        linarith
      have h1 : exp (-exp (-(x + d))) < exp (-(c₁ - M₁)) := by
        refine exp_lt_exp.mpr ?_
        rw [show -(x + d) = -x + (-d) by ring, exp_add]
        exact neg_lt_neg harg_gt
      have h2 : exp (-(c₁ - M₁)) = exp (-c₁) + η := by
        rw [neg_sub, sub_eq_add_neg, add_comm, exp_add,
          exp_log (by linarith [mul_pos hη (exp_pos c₁)])]
        have : exp (-c₁) * exp c₁ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
        linear_combination η * this
      exact h1.trans_eq h2
    have hgt_exp : exp (-(x + d)) < exp (-x) := exp_lt_exp.mpr (by linarith)
    have hg1_pos : 0 < g 1 := pos_of_strictAntiOn_Ici_tendsto_zero hg_anti hg_tend zero_le_one
    have hev_ge : ∀ᶠ k : ℕ in atTop,
        b k + a * x ≤ genInvDecreasing g (exp (-(x + d)) / (q_lo * (k : ℝ))) := by
      have hu_lt : ∀ᶠ k : ℕ in atTop, exp (-(x + d)) / (q_lo * (k : ℝ)) < g 1 :=
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.const_mul_atTop hq_lo)).eventually (Iio_mem_nhds hg1_pos)
      filter_upwards [eventually_gt_atTop 0, hb_top.eventually_gt_atTop (-a * x),
        hshift_lim.eventually (Ioi_mem_nhds hgt_exp), hu_lt] with k hk0 hbk_gt hgk hult
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
      have hbax_pos : 0 < b k + a * x := by linarith
      have hy_pos : 0 < exp (-(x + d)) / (q_lo * (k : ℝ)) :=
        div_pos (exp_pos _) (mul_pos hq_lo hk_pos)
      have hg_gt : exp (-(x + d)) / (q_lo * (k : ℝ)) < g (b k + a * x) := by
        rw [div_lt_iff₀ (mul_pos hq_lo hk_pos), mul_comm (g _)]
        exact hgk
      by_contra! hlt_inv
      have h_le_y : g (b k + a * x) ≤ exp (-(x + d)) / (q_lo * (k : ℝ)) := by
        have hg_inv := apply_genInvDecreasing_of_lt_apply_one hg_cont hg_anti hg_tend hy_pos hult
        have hpos_inv : 0 < genInvDecreasing g (exp (-(x + d)) / (q_lo * (k : ℝ))) :=
          genInvDecreasing_pos_of_lt (hg_cont.mono Ioi_subset_Ici_self)
            (hg_anti.antitoneOn.mono Ioi_subset_Ici_self) hg_tend zero_lt_one hy_pos hult
        exact (hg_anti hpos_inv.le hbax_pos.le hlt_inv).le.trans_eq hg_inv
      exact hg_gt.not_ge h_le_y
    have hcdf_mono : ∀ᶠ k : ℕ in atTop,
        cdf μ (b k + a * x) ^ k ≤
          cdf μ (genInvDecreasing g (exp (-(x + d)) / (q_lo * (k : ℝ)))) ^ k :=
      hev_ge.mono fun k hle ↦ pow_le_pow_left₀ (cdf_nonneg μ _) (monotone_cdf μ hle) k
    obtain ⟨hb_le', _, _, _⟩ := isBounded_and_cobounded_cdf_pow μ
      (fun k ↦ genInvDecreasing g (exp (-(x + d)) / (q_lo * (k : ℝ))))
    have hls_le : limsup (fun k : ℕ ↦ cdf μ (b k + a * x) ^ k) atTop ≤
        limsup (fun k : ℕ ↦
          cdf μ (genInvDecreasing g (exp (-(x + d)) / (q_lo * (k : ℝ)))) ^ k) atTop :=
      limsup_le_limsup hcdf_mono hcob_le hb_le'
    have hbase := limsup_cdf_pow_genInvDecreasing_le hg_comp (x + d)
    exact (hls_le.trans hbase).trans_lt hclose

/-- **Relative Quantile Equivalence of Anderson's Log-Linear Normalization**: if `f : ℝ → ℝ` is
continuous and strictly decreasing on `[0, ∞)` with `f → 0` and `f(n + 1) / f(n) → r ∈ (0, 1)`,
then for every `q > 0` and `y : ℝ`,
`genInvDecreasing f (exp (-y) / k) / (latticeAndersonScale r * y + latticeAndersonShift f q k) → 1`
as `k → ∞`. -/
theorem tendsto_genInvDecreasing_div_latticeAnderson {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ici 0)) (hanti : StrictAntiOn f (Ici 0))
    (htend0 : Tendsto f atTop (𝓝 0)) {r q : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hq : 0 < q)
    (hr : Tendsto (fun n : ℕ ↦ f ((n + 1 : ℕ) : ℝ) / f (n : ℝ)) atTop (𝓝 r)) (y : ℝ) :
    Tendsto (fun k : ℕ ↦ genInvDecreasing f (exp (-y) / (k : ℝ)) /
      (latticeAndersonScale r * y + latticeAndersonShift f q k)) atTop (𝓝 1) := by
  obtain ⟨hg_cont, hg_anti, hg_tend⟩ :=
    continuousOn_and_strictAntiOn_latticeLogLinearFun hanti htend0
  let g := latticeLogLinearFun f
  let a := latticeAndersonScale r
  let b := latticeAndersonShift f q
  have hf_pos (n : ℕ) : 0 < f (n : ℝ) :=
    pos_of_strictAntiOn_Ici_tendsto_zero hanti htend0 (Nat.cast_nonneg n)
  have hlogr_neg : log r < 0 := log_neg hr0 hr1
  have hlog_step : Tendsto (fun n : ℕ ↦
      log (f ((n + 1 : ℕ) : ℝ)) - log (f (n : ℝ))) atTop (𝓝 (log r)) :=
    ((continuousAt_log hr0.ne').tendsto.comp hr).congr fun n ↦
      log_div (hf_pos (n + 1)).ne' (hf_pos n).ne'
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlog_step (-log r / 2) (by linarith)
  have hb_top : Tendsto b atTop atTop := by
    have hu_zero : Tendsto (fun k : ℕ ↦ 1 / (q * (max k 1 : ℕ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 / (q * (k : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop hq)
      exact h1.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ by simp [max_eq_left hk])
    refine (tendsto_genInvDecreasing_nhdsGT_zero_of_strictAntiOn hg_cont hg_anti hg_tend).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hu_zero, Eventually.of_forall fun k ↦ ?_⟩)
    have hmax_pos : (0 : ℝ) < (max k 1 : ℕ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right k 1))
    exact div_pos zero_lt_one (mul_pos hq hmax_pos)
  let w : ℕ → ℝ := fun k ↦ genInvDecreasing g (exp (-y) / (k : ℝ))
  have hw_top : Tendsto w atTop atTop := by
    refine (tendsto_genInvDecreasing_nhdsGT_zero_of_strictAntiOn hg_cont hg_anti hg_tend).comp
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
        (eventually_gt_atTop 0).mono fun k hk ↦ div_pos (exp_pos _) (Nat.cast_pos.mpr hk)⟩)
  let tf : ℕ → ℝ := fun k ↦ genInvDecreasing f (exp (-y) / (k : ℝ))
  have htf_top : Tendsto tf atTop atTop := by
    refine (tendsto_genInvDecreasing_nhdsGT_zero_of_strictAntiOn hcont hanti htend0).comp
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
        (eventually_gt_atTop 0).mono fun k hk ↦ div_pos (exp_pos _) (Nat.cast_pos.mpr hk)⟩)
  have hf1_pos : 0 < f 1 := by simpa using hf_pos 1
  have hg1_pos : 0 < g 1 := pos_of_strictAntiOn_Ici_tendsto_zero hg_anti hg_tend zero_le_one
  have hdiff_bdd : ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, |tf k - (a * y + b k)| ≤ C := by
    refine ⟨1 + |a * y| + 2 * |log q - y| / (-log r), ?_⟩
    have hyk_lt_f1 : ∀ᶠ k : ℕ in atTop, exp (-y) / (k : ℝ) < min (f 1) (g 1) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
        (Iio_mem_nhds (lt_min hf1_pos hg1_pos))
    have hqk_lt_g1 : ∀ᶠ k : ℕ in atTop, 1 / (q * (k : ℝ)) < g 1 :=
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop hq)).eventually
        (Iio_mem_nhds hg1_pos)
    filter_upwards [eventually_ge_atTop 1, hyk_lt_f1, hqk_lt_g1,
      hb_top.eventually_ge_atTop (max (N : ℝ) 1),
      hw_top.eventually_ge_atTop (max (N : ℝ) 1),
      htf_top.eventually_gt_atTop 0] with k hk1 hy_lt hq_lt hbN hwN htf_pos
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hyk_pos : 0 < exp (-y) / (k : ℝ) := div_pos (exp_pos _) hk_pos
    have hftf : f (tf k) = exp (-y) / (k : ℝ) :=
      apply_genInvDecreasing_of_lt_apply_one hcont hanti htend0 hyk_pos
        (hy_lt.trans_le (min_le_left _ _))
    have hgw : g (w k) = exp (-y) / (k : ℝ) :=
      apply_genInvDecreasing_of_lt_apply_one hg_cont hg_anti hg_tend hyk_pos
        (hy_lt.trans_le (min_le_right _ _))
    have hgb : g (b k) = 1 / (q * (k : ℝ)) := by
      have hbk_eq : b k = genInvDecreasing g (1 / (q * (k : ℝ))) := by
        dsimp only [b]; rw [latticeAndersonShift_apply, max_eq_left hk1]
      rw [hbk_eq]
      exact apply_genInvDecreasing_of_lt_apply_one hg_cont hg_anti hg_tend
        (div_pos zero_lt_one (mul_pos hq hk_pos)) hq_lt
    have htf_w_le1 : |tf k - w k| ≤ 1 := by
      let m := ⌊tf k⌋₊
      have hgm_ge : exp (-y) / (k : ℝ) ≤ g (m : ℝ) := by
        dsimp only [g]
        rw [latticeLogLinearFun_natCast (hf_pos m), ← hftf]
        exact hanti.antitoneOn (Nat.cast_nonneg m) htf_pos.le (Nat.floor_le htf_pos.le)
      have hgm1_le : g ((m + 1 : ℕ) : ℝ) ≤ exp (-y) / (k : ℝ) := by
        dsimp only [g]
        rw [latticeLogLinearFun_natCast (hf_pos (m + 1)), ← hftf]
        exact hanti.antitoneOn htf_pos.le (Nat.cast_nonneg _)
          (by push_cast; exact (Nat.lt_floor_add_one (tf k)).le)
      have hw_pos : 0 < w k := zero_lt_one.trans_le ((le_max_right _ _).trans hwN)
      have hw_ge : (m : ℝ) ≤ w k := by
        by_contra! hlt
        have hlt_g : g (m : ℝ) < g (w k) := hg_anti hw_pos.le (Nat.cast_nonneg m) hlt
        linarith
      have hw_le : w k ≤ ((m + 1 : ℕ) : ℝ) := by
        by_contra! hgt
        have hgt_g : g (w k) < g ((m + 1 : ℕ) : ℝ) := hg_anti (Nat.cast_nonneg _) hw_pos.le hgt
        linarith
      have htf_ge : (m : ℝ) ≤ tf k := Nat.floor_le htf_pos.le
      have htf_le : tf k ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one _).le
      rw [abs_le]
      push_cast at hw_le htf_le
      exact ⟨by linarith, by linarith⟩
    have hwb_le : |w k - b k| ≤ 2 * |log q - y| / (-log r) := by
      have hlip := abs_log_latticeLogLinearFun_sub_le hf_pos
        (fun n hn ↦ by have hd := hN n hn; rw [Real.dist_eq] at hd; exact hd.le)
        ((le_max_left _ _).trans hbN) ((le_max_left _ _).trans hwN)
      have hlog_diff : log (g (w k)) - log (g (b k)) = log q - y := by
        dsimp only [g] at hgw hgb ⊢
        rw [hgw, hgb, log_div (exp_pos _).ne' hk_pos.ne', log_exp,
          one_div, log_inv, log_mul hq.ne' hk_pos.ne']
        ring
      have htri : (-log r) * |w k - b k| ≤ |log q - y| + (-log r / 2) * |w k - b k| := by
        have hrew : (-log r) * (w k - b k) =
            ((log (g (w k)) - log r * w k) - (log (g (b k)) - log r * b k)) -
              (log (g (w k)) - log (g (b k))) := by ring
        calc (-log r) * |w k - b k|
            = |(-log r) * (w k - b k)| := by
              rw [abs_mul, abs_of_pos (by linarith : 0 < -log r)]
          _ ≤ |(log (g (w k)) - log r * w k) - (log (g (b k)) - log r * b k)| +
              |log (g (w k)) - log (g (b k))| := by rw [hrew]; exact abs_sub _ _
          _ ≤ (-log r / 2) * |w k - b k| + |log q - y| := by
              rw [hlog_diff]; dsimp only [g]; exact add_le_add_left hlip _
          _ = |log q - y| + (-log r / 2) * |w k - b k| := add_comm _ _
      rw [le_div_iff₀ (by linarith : 0 < -log r)]
      linarith
    calc |tf k - (a * y + b k)|
        = |(tf k - w k) + (w k - b k) - a * y| := by congr 1; ring
      _ ≤ |(tf k - w k) + (w k - b k)| + |a * y| := abs_sub _ _
      _ ≤ |tf k - w k| + |w k - b k| + |a * y| := add_le_add_left (abs_add_le _ _) _
      _ ≤ 1 + |a * y| + 2 * |log q - y| / (-log r) := by linarith
  obtain ⟨C, hC⟩ := hdiff_bdd
  have hden_top : Tendsto (fun k : ℕ ↦ a * y + b k) atTop atTop :=
    (hb_top.atTop_add tendsto_const_nhds).congr fun _ ↦ add_comm _ _
  have hrem_zero : Tendsto (fun k : ℕ ↦ (tf k - (a * y + b k)) / (a * y + b k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop hden_top)
    filter_upwards [hC, hden_top.eventually_gt_atTop 0] with k hk hd_pos
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hd_pos]
    exact div_le_div_of_nonneg_right hk hd_pos.le
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hrem_zero
  rw [add_zero] at h1
  refine h1.congr' ((hden_top.eventually_gt_atTop 0).mono fun k hd_pos ↦ ?_)
  dsimp only [tf, a, b]
  rw [one_add_div hd_pos.ne', add_sub_cancel]

end AndersonSerfozo

end ProbabilityTheory
