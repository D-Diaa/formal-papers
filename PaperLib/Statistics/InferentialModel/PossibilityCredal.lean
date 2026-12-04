module

public import PaperLib.Statistics.InferentialModel.PossibilityContour

/-!
# Dominated Possibilistic Credal Sets and Dimension-Free Envelope Duality

This module develops dominated credal sets `possCredalSet q` on arbitrary measurable spaces
(without topological or Polish-space assumptions) on top of
`PaperLib.Statistics.InferentialModel.PossibilityContour`:

1. **Dominated credal set and sublevel p-value characterization**: `possCredalSet`, convexity
   `convex_possCredalSet`, and the Couso–Montes–Moral / Dubois–Prade sublevel characterization
   `mem_possCredalSet_iff_sublevel`.
2. **Dimension-free nonemptiness and exact envelope duality**: rescaled tail contours
   `rescaledContour`, dyadic tail probability mixtures, the nonemptiness dichotomy
   `nonempty_possCredalSet_iff`, pointwise Dirac–tail attainment
   `exists_mem_possCredalSet_dirac_part`, and exact recovery of upper and lower probabilities
   `upperProb_possCredalSet` and `lowerProb_possCredalSet`.

## Main declarations

- `ProbabilityTheory.possCredalSet`, `ProbabilityTheory.convex_possCredalSet`,
  `ProbabilityTheory.mem_possCredalSet_iff_sublevel`.
- `ProbabilityTheory.rescaledContour`,
  `ProbabilityTheory.isNormalPossibilityContour_rescaledContour`,
  `ProbabilityTheory.exists_mem_possCredalSet_dirac_part`,
  `ProbabilityTheory.exists_mem_possCredalSet_le_measureReal`,
  `ProbabilityTheory.nonempty_possCredalSet_iff`,
  `ProbabilityTheory.nonempty_possCredalSet_of_isNormalPossibilityContour`,
  `ProbabilityTheory.upperProb_possCredalSet`, `ProbabilityTheory.lowerProb_possCredalSet`,
  `ProbabilityTheory.exists_credal_ne_possCredalSet_finThree`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 2. Credal set characterization and exact upper-envelope duality -/

section CredalSet

variable {Θ : Type*} [MeasurableSpace Θ]

/-- The **possibility credal set** `possCredalSet q` of countably additive probability measures on
`Θ` dominated on all measurable events by `possUpperProb q`. -/
def possCredalSet (q : Θ → ℝ) : Set (Measure Θ) :=
  {Q | IsProbabilityMeasure Q ∧ ∀ H, MeasurableSet H → Q.real H ≤ possUpperProb q H}

/-- Definitional unfolding of `ProbabilityTheory.possCredalSet`. -/
theorem possCredalSet_def (q : Θ → ℝ) :
    possCredalSet q =
      {Q | IsProbabilityMeasure Q ∧ ∀ H, MeasurableSet H → Q.real H ≤ possUpperProb q H} := rfl

/-- Membership characterization for `ProbabilityTheory.possCredalSet`. -/
@[simp, grind =] theorem mem_possCredalSet_iff {q : Θ → ℝ} {Q : Measure Θ} :
    Q ∈ possCredalSet q ↔
      IsProbabilityMeasure Q ∧ ∀ H, MeasurableSet H → Q.real H ≤ possUpperProb q H := Iff.rfl

/-- Every measure in `possCredalSet q` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_possCredalSet {q : Θ → ℝ} {Q : Measure Θ}
    (hQ : Q ∈ possCredalSet q) : IsProbabilityMeasure Q := hQ.1

/-- Pointwise dominance `q₁ ≤ q₂` with `IsSubPossibilityContour q₂` induces credal inclusion
`possCredalSet q₁ ⊆ possCredalSet q₂`. -/
theorem possCredalSet_mono {q₁ q₂ : Θ → ℝ} (hq₂ : IsSubPossibilityContour q₂) (hle : q₁ ≤ q₂) :
    possCredalSet q₁ ⊆ possCredalSet q₂ := by
  rintro Q ⟨hprob, hdom⟩; refine ⟨hprob, fun H hH ↦ (hdom H hH).trans ?_⟩
  rcases H.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [possUpperProb_of_nonempty q₁ hne, possUpperProb_of_nonempty q₂ hne]
    by_cases hbdd₁ : BddAbove (q₁ '' H)
    · refine csSup_le (hne.image q₁) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      exact (hle θ).trans (le_csSup (hq₂.bddAbove_image H) (mem_image_of_mem q₂ hθ))
    · rw [Real.sSup_of_not_bddAbove hbdd₁]; obtain ⟨θ, hθ⟩ := hne
      exact (hq₂.nonneg θ).trans (le_csSup (hq₂.bddAbove_image H) (mem_image_of_mem q₂ hθ))

/-- **Convexity of `possCredalSet q`** over `ℝ≥0` on `Measure Θ`. -/
theorem convex_possCredalSet (q : Θ → ℝ) : Convex ℝ≥0 (possCredalSet q) := by
  rw [convex_iff_add_mem]; rintro Q₁ ⟨hprob₁, hdom₁⟩ Q₂ ⟨hprob₂, hdom₂⟩ a b _ _ hab
  have hprob : IsProbabilityMeasure (a • Q₁ + b • Q₂) :=
    ⟨by simp only [add_apply, smul_apply, measure_univ, ← add_smul, hab, one_smul]⟩
  refine ⟨hprob, fun H hH ↦ ?_⟩
  have hreal : (a • Q₁ + b • Q₂).real H = (a : ℝ) * Q₁.real H + (b : ℝ) * Q₂.real H := by
    simp only [measureReal_def, add_apply, smul_apply]
    have hne₁ : (a • Q₁ H : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top Q₁ H)
    have hne₂ : (b • Q₂ H : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top Q₂ H)
    rw [ENNReal.toReal_add hne₁ hne₂]
    simp [ENNReal.toReal_mul]
  rw [hreal]
  have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  calc (a : ℝ) * Q₁.real H + (b : ℝ) * Q₂.real H
      ≤ (a : ℝ) * possUpperProb q H + (b : ℝ) * possUpperProb q H :=
        add_le_add (mul_le_mul_of_nonneg_left (hdom₁ H hH) a.coe_nonneg)
          (mul_le_mul_of_nonneg_left (hdom₂ H hH) b.coe_nonneg)
    _ = possUpperProb q H := by rw [← add_mul, habR, one_mul]

/-- **Sublevel P-Value Characterization** (Couso–Montes–Moral; Dubois–Foulloy–Mauris–Prade):
for a measurable sub-possibility contour `q`, a measure `Q` belongs to `possCredalSet q` if and
only if `Q` is a probability measure and `Q.real {θ | q θ ≤ α} ≤ α` for all `α ∈ [0, 1]`. -/
theorem mem_possCredalSet_iff_sublevel {q : Θ → ℝ} (hq : IsSubPossibilityContour q)
    (hqm : Measurable q) {Q : Measure Θ} :
    Q ∈ possCredalSet q ↔
      IsProbabilityMeasure Q ∧ ∀ α ∈ Icc (0 : ℝ) 1, Q.real {θ | q θ ≤ α} ≤ α := by
  rw [mem_possCredalSet_iff]
  refine ⟨fun ⟨hprob, hdom⟩ ↦ ⟨hprob, fun α hα ↦
    (hdom _ (hqm measurableSet_Iic)).trans ((possUpperProb_le_iff hq hα.1).mpr fun _ hθ ↦ hθ)⟩,
    fun ⟨hprob, hsub⟩ ↦ ⟨hprob, fun H _ ↦ (measureReal_mono fun _ hθ ↦
      le_possUpperProb_of_mem hq hθ).trans
        (hsub _ ⟨possUpperProb_nonneg hq H, possUpperProb_le_one hq H⟩)⟩⟩

end CredalSet

section DyadicPoint

variable {Θ : Type*}

private theorem hasSum_dyadic_weights : HasSum (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1)) 1 := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (2⁻¹ : ℝ) < 1)).mul_right (2⁻¹ : ℝ)
  convert h using 1; · ext k; rw [pow_succ]
  · norm_num

private noncomputable def dyadicPoint {q : Θ → ℝ} (hq : IsNormalPossibilityContour q) (k : ℕ) : Θ :=
  Classical.choose (hq.exists_gt (r := 1 - (2⁻¹ : ℝ) ^ (k + 1)) (by
    have : (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 1) := by positivity
    linarith))

private theorem dyadicPoint_def {q : Θ → ℝ} (hq : IsNormalPossibilityContour q) :
    dyadicPoint hq = fun k ↦ Classical.choose (hq.exists_gt (r := 1 - (2⁻¹ : ℝ) ^ (k + 1)) (by
      have : (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 1) := by positivity
      linarith)) := rfl

private theorem dyadicPoint_spec {q : Θ → ℝ} (hq : IsNormalPossibilityContour q) (k : ℕ) :
    1 - (2⁻¹ : ℝ) ^ (k + 1) < q (dyadicPoint hq k) :=
  Classical.choose_spec (hq.exists_gt (r := 1 - (2⁻¹ : ℝ) ^ (k + 1)) (by
    have : (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 1) := by positivity
    linarith))

end DyadicPoint

section DyadicTailMeasure

variable {Θ : Type*} [MeasurableSpace Θ]

private noncomputable def dyadicTailMeasure {q : Θ → ℝ} (hq : IsNormalPossibilityContour q) :
    Measure Θ :=
  Measure.sum fun k : ℕ ↦
    ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 1)) • Measure.dirac (dyadicPoint hq k)

private theorem dyadicTailMeasure_def {q : Θ → ℝ} (hq : IsNormalPossibilityContour q) :
    dyadicTailMeasure hq =
      Measure.sum fun k : ℕ ↦
        ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 1)) • Measure.dirac (dyadicPoint hq k) := rfl

private theorem dyadicTailMeasure_apply {q : Θ → ℝ} (hq : IsNormalPossibilityContour q)
    {s : Set Θ} (hs : MeasurableSet s) :
    dyadicTailMeasure hq s =
      ∑' k : ℕ, ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 1)) * (Measure.dirac (dyadicPoint hq k)) s := by
  rw [dyadicTailMeasure_def, Measure.sum_apply _ hs]
  simp only [smul_apply, smul_eq_mul]

private theorem isProbabilityMeasure_dyadicTailMeasure {q : Θ → ℝ}
    (hq : IsNormalPossibilityContour q) :
    IsProbabilityMeasure (dyadicTailMeasure hq) :=
  HasSum.isProbabilityMeasure_sum_dirac (fun _ ↦ by positivity) hasSum_dyadic_weights

private theorem sum_dyadic_weights_range (N : ℕ) :
    (∑ k ∈ Finset.range N, (2⁻¹ : ℝ) ^ (k + 1)) = 1 - (2⁻¹ : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private theorem dyadicTailMeasure_mem_possCredalSet {q : Θ → ℝ} (hq : IsNormalPossibilityContour q)
    (hqm : Measurable q) : dyadicTailMeasure hq ∈ possCredalSet q := by
  have hprob := isProbabilityMeasure_dyadicTailMeasure hq
  rw [mem_possCredalSet_iff_sublevel hq.1 hqm]
  refine ⟨hprob, fun α hα ↦ ?_⟩
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · exact measureReal_le_one
  · classical
    have hex : ∃ n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) ≤ 1 - α :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).comp
        (tendsto_add_atTop_nat 1) |>.eventually (eventually_lt_nhds (sub_pos.mpr hα1))).exists.imp
          fun _ hn ↦ hn.le
    let N : ℕ := Nat.find hex
    have hN_spec : (2⁻¹ : ℝ) ^ (N + 1) ≤ 1 - α := Nat.find_spec hex
    have hL_meas : MeasurableSet {θ | q θ ≤ α} := hqm measurableSet_Iic
    have hvanish : ∀ k : ℕ, k ∉ Finset.range N →
        ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 1)) • (Measure.dirac (dyadicPoint hq k))
          {θ | q θ ≤ α} = 0 := fun k hk ↦ by
      have hpow_le : (2⁻¹ : ℝ) ^ (k + 1) ≤ (2⁻¹ : ℝ) ^ (N + 1) := pow_le_pow_of_le_one
        (by norm_num) (by norm_num)
        (Nat.add_le_add_right (Nat.le_of_not_lt (Finset.mem_range.not.mp hk)) 1)
      have hgt : α < q (dyadicPoint hq k) := by
        linarith [dyadicPoint_spec hq k, hpow_le, hN_spec]
      rw [Measure.dirac_apply' _ hL_meas, indicator_of_notMem (not_le.mpr hgt), smul_zero]
    have hmeas_le :
        (dyadicTailMeasure hq) {θ | q θ ≤ α} ≤ ENNReal.ofReal (1 - (2⁻¹ : ℝ) ^ N) := by
      rw [dyadicTailMeasure, Measure.sum_apply _ hL_meas]; simp only [smul_apply]
      rw [tsum_eq_sum (s := Finset.range N) hvanish]
      calc ∑ k ∈ Finset.range N,
            ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 1)) •
              (Measure.dirac (dyadicPoint hq k)) {θ | q θ ≤ α}
          ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 1)) :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [smul_eq_mul]; exact mul_le_of_le_one_right zero_le prob_le_one
        _ = ENNReal.ofReal (1 - (2⁻¹ : ℝ) ^ N) := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, sum_dyadic_weights_range]
    have hbound_le_α : 1 - (2⁻¹ : ℝ) ^ N ≤ α := by
      rcases N.eq_zero_or_pos with hN0 | hNpos
      · rw [hN0, pow_zero, sub_self]; exact hα.1
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hNpos.ne'
        have hm_lt : m < N := by omega
        have hlt : 1 - α < (2⁻¹ : ℝ) ^ (m + 1) := not_le.mp (Nat.find_min hex hm_lt)
        rw [hm, Nat.succ_eq_add_one]; linarith
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hmeas_le.trans (ENNReal.ofReal_le_ofReal hbound_le_α))).trans_eq (ENNReal.toReal_ofReal hα.1)

end DyadicTailMeasure

section RescaledContour

variable {Θ : Type*}

/-- Truncated linear rescaling `θ ↦ max 0 ((q θ - r) / (1 - r))` of a contour above level `r`. -/
noncomputable def rescaledContour (q : Θ → ℝ) (r : ℝ) (θ : Θ) : ℝ :=
  max 0 ((q θ - r) / (1 - r))

/-- Definitional unfolding of `ProbabilityTheory.rescaledContour`. -/
theorem rescaledContour_def (q : Θ → ℝ) (r : ℝ) :
    rescaledContour q r = fun θ ↦ max 0 ((q θ - r) / (1 - r)) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.rescaledContour`. -/
@[simp, grind =] theorem rescaledContour_apply (q : Θ → ℝ) (r : ℝ) (θ : Θ) :
    rescaledContour q r θ = max 0 ((q θ - r) / (1 - r)) := rfl

/-- Sublevel set characterization for `rescaledContour q r` when `r < 1` and `0 ≤ β`. -/
theorem rescaledContour_le_iff {q : Θ → ℝ} {r β : ℝ} (hr : r < 1) (hβ : 0 ≤ β) (θ : Θ) :
    rescaledContour q r θ ≤ β ↔ q θ ≤ r + (1 - r) * β := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  rw [rescaledContour_apply, max_le_iff, and_iff_right hβ, div_le_iff₀ h1r]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Rescaling a possibility contour above any `r < 1` yields a possibility contour. -/
theorem isNormalPossibilityContour_rescaledContour {q : Θ → ℝ} (hq : IsNormalPossibilityContour q)
    {r : ℝ} (hr : r < 1) : IsNormalPossibilityContour (rescaledContour q r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  have hsub : IsSubPossibilityContour (rescaledContour q r) := fun θ ↦
    ⟨le_max_left _ _, max_le zero_le_one ((div_le_one h1r).mpr (by linarith [hq.le_one θ]))⟩
  refine ⟨hsub, hq.nonempty,
    le_antisymm hsub.sSup_range_le_one (le_of_forall_pos_lt_add fun ε hε ↦ ?_)⟩
  let t : ℝ := max 0 (1 - ε / 2)
  have ht_lt : t < 1 := max_lt zero_lt_one (by linarith)
  obtain ⟨θ, hθ⟩ := hq.exists_gt (r := r + (1 - r) * t) (by nlinarith)
  have hgt : t < rescaledContour q r θ :=
    lt_of_lt_of_le (by rw [lt_div_iff₀ h1r, lt_sub_iff_add_lt']; linarith) (le_max_right _ _)
  linarith [le_csSup hsub.bddAbove_range (mem_range_self θ), le_max_right (0 : ℝ) (1 - ε / 2)]

end RescaledContour

section CredalDuality

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Measurability of `rescaledContour q r` for measurable `q`. -/
theorem measurable_rescaledContour {q : Θ → ℝ} (hqm : Measurable q) (r : ℝ) :
    Measurable (rescaledContour q r) :=
  measurable_const.max ((hqm.sub measurable_const).div_const (1 - r))

/-- Explicit Dirac-plus-tail decomposition witness in `possCredalSet q`: for any measurable
possibility contour `q` and point `θ₀`, there exists a probability measure `μ` such that
`ENNReal.ofReal (q θ₀) • Measure.dirac θ₀ + ENNReal.ofReal (1 - q θ₀) • μ ∈ possCredalSet q`. -/
theorem exists_mem_possCredalSet_dirac_part {q : Θ → ℝ} (hq : IsNormalPossibilityContour q)
    (hqm : Measurable q) (θ₀ : Θ) :
    ∃ μ : Measure Θ, IsProbabilityMeasure μ ∧
      ENNReal.ofReal (q θ₀) • Measure.dirac θ₀ +
        ENNReal.ofReal (1 - q θ₀) • μ ∈ possCredalSet q := by
  let r : ℝ := q θ₀
  have hr0 : 0 ≤ r := hq.nonneg θ₀
  rcases eq_or_lt_of_le (hq.le_one θ₀) with hr_eq | hr_lt
  · refine ⟨Measure.dirac θ₀, inferInstance, ?_⟩
    have hcomb : ENNReal.ofReal r • Measure.dirac θ₀ +
        ENNReal.ofReal (1 - r) • Measure.dirac θ₀ = Measure.dirac θ₀ := by simp [r, hr_eq]
    rw [show q θ₀ = r from rfl, hcomb, mem_possCredalSet_iff_sublevel hq.1 hqm]
    refine ⟨inferInstance, fun α hα ↦ ?_⟩
    rcases eq_or_lt_of_le hα.2 with rfl | hα1
    · exact measureReal_le_one
    · have hnotMem : θ₀ ∉ {θ | q θ ≤ α} := by simp only [mem_ofPred_eq, not_le]; linarith
      have hm : MeasurableSet {θ | q θ ≤ α} := hqm measurableSet_Iic
      rw [measureReal_def, Measure.dirac_apply' _ hm, indicator_of_notMem hnotMem,
        ENNReal.toReal_zero]
      exact hα.1
  · have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
    have hq_res := isNormalPossibilityContour_rescaledContour hq hr_lt
    let μ := dyadicTailMeasure hq_res
    have hμ_mem : μ ∈ possCredalSet (rescaledContour q r) :=
      dyadicTailMeasure_mem_possCredalSet hq_res (measurable_rescaledContour hqm r)
    have hμ_prob : IsProbabilityMeasure μ := hμ_mem.1
    let Q : Measure Θ := ENNReal.ofReal r • Measure.dirac θ₀ + ENNReal.ofReal (1 - r) • μ
    have hQ_prob : IsProbabilityMeasure Q := by
      refine ⟨?_⟩; simp only [Q, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add hr0 h1r.le, add_sub_cancel, ENNReal.ofReal_one]
    have hQ_real : ∀ A : Set Θ, Q.real A = r * (Measure.dirac θ₀).real A + (1 - r) * μ.real A :=
      fun A ↦ by
        simp only [Q, measureReal_def, add_apply, smul_apply, smul_eq_mul]
        rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr0,
          ENNReal.toReal_ofReal h1r.le]
    have hμ_sub := (mem_possCredalSet_iff_sublevel hq_res.1
      (measurable_rescaledContour hqm r)).mp hμ_mem
    refine ⟨μ, hμ_prob, ?_⟩
    change Q ∈ possCredalSet q
    rw [mem_possCredalSet_iff_sublevel hq.1 hqm]
    refine ⟨hQ_prob, fun α hα ↦ ?_⟩
    rcases eq_or_lt_of_le hα.2 with rfl | hα1
    · exact measureReal_le_one
    · rw [hQ_real]
      have hm : MeasurableSet {θ | q θ ≤ α} := hqm measurableSet_Iic
      by_cases hαr : α < r
      · have hdir0 : (Measure.dirac θ₀).real {θ | q θ ≤ α} = 0 := by
          rw [measureReal_def, Measure.dirac_apply' _ hm,
            indicator_of_notMem (not_le.mpr hαr), ENNReal.toReal_zero]
        have hsub0 : {θ | q θ ≤ α} ⊆ {θ | rescaledContour q r θ ≤ 0} := fun θ hθ ↦ by
          simp only [rescaledContour, mem_ofPred_eq, max_le_iff, le_refl, true_and]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith [mem_ofPred_eq.mp hθ]) h1r.le
        have hμ0 : μ.real {θ | q θ ≤ α} = 0 := le_antisymm
          ((measureReal_mono hsub0).trans (hμ_sub.2 0 ⟨le_rfl, zero_le_one⟩)) measureReal_nonneg
        rw [hdir0, hμ0]; simp [hα.1]
      · push Not at hαr
        let β : ℝ := (α - r) / (1 - r)
        have hβ : β ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hαr) h1r.le, (div_le_one h1r).mpr (by linarith [hα.2])⟩
        have hset_eq : {θ | q θ ≤ α} = {θ | rescaledContour q r θ ≤ β} := by
          ext θ; simp only [rescaledContour, mem_ofPred_eq, max_le_iff, hβ.1, true_and]
          exact ⟨fun h ↦ div_le_div_of_nonneg_right (sub_le_sub_right h r) h1r.le,
            fun h ↦ by linarith [(div_le_div_iff_of_pos_right h1r).mp h]⟩
        have hdir_le : (Measure.dirac θ₀).real {θ | q θ ≤ α} ≤ 1 := measureReal_le_one
        have hμ_le : μ.real {θ | q θ ≤ α} ≤ β := hset_eq ▸ hμ_sub.2 β hβ
        calc r * (Measure.dirac θ₀).real {θ | q θ ≤ α} + (1 - r) * μ.real {θ | q θ ≤ α}
            ≤ r * 1 + (1 - r) * β := add_le_add
              (mul_le_mul_of_nonneg_left hdir_le hr0) (mul_le_mul_of_nonneg_left hμ_le h1r.le)
          _ = α := by dsimp only [β]; rw [mul_div_cancel₀ _ h1r.ne']; ring

/-- Pointwise credal attainment: for any measurable possibility contour `q` and point `θ₀ : Θ`,
there exists `Q ∈ possCredalSet q` such that `q θ₀ ≤ Q.real H` for every `H` containing `θ₀`. -/
theorem exists_mem_possCredalSet_le_measureReal {q : Θ → ℝ} (hq : IsNormalPossibilityContour q)
    (hqm : Measurable q) (θ₀ : Θ) :
    ∃ Q ∈ possCredalSet q, ∀ H : Set Θ, θ₀ ∈ H → q θ₀ ≤ Q.real H := by
  obtain ⟨μ, hμ_prob, hQ_mem⟩ := exists_mem_possCredalSet_dirac_part hq hqm θ₀
  refine ⟨ENNReal.ofReal (q θ₀) • Measure.dirac θ₀ + ENNReal.ofReal (1 - q θ₀) • μ, hQ_mem, ?_⟩
  intro H hθ₀
  have h1 : (1 : ℝ) ≤ (Measure.dirac θ₀).real H :=
    (by simp [Measure.real] : (1 : ℝ) = (Measure.dirac θ₀).real {θ₀}).trans_le
      (measureReal_mono (singleton_subset_iff.mpr hθ₀))
  have hreal :
      (ENNReal.ofReal (q θ₀) • Measure.dirac θ₀ + ENNReal.ofReal (1 - q θ₀) • μ).real H =
        q θ₀ * (Measure.dirac θ₀).real H + (1 - q θ₀) * μ.real H := by
    simp only [measureReal_def, add_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hq.nonneg θ₀),
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hq.le_one θ₀))]
  rw [hreal]
  nlinarith [hq.nonneg θ₀,
    mul_nonneg (sub_nonneg.mpr (hq.le_one θ₀)) (measureReal_nonneg : 0 ≤ μ.real H)]

/-- **Credal Nonemptiness Dichotomy**: on any nonempty measurable space `Θ` without topological
hypotheses, for a measurable sub-possibility contour `q`, `possCredalSet q` is nonempty if and
only if `q` is a possibility contour. -/
theorem nonempty_possCredalSet_iff [Nonempty Θ] {q : Θ → ℝ} (hq : IsSubPossibilityContour q)
    (hqm : Measurable q) : (possCredalSet q).Nonempty ↔ IsNormalPossibilityContour q := by
  refine ⟨fun ⟨Q, hQ⟩ ↦ ?_, fun hposs ↦ ⟨dyadicTailMeasure hposs,
    dyadicTailMeasure_mem_possCredalSet hposs hqm⟩⟩
  have := hQ.1
  refine ⟨hq, ‹Nonempty Θ›, le_antisymm hq.sSup_range_le_one ?_⟩
  have hle := hQ.2 univ MeasurableSet.univ; rwa [probReal_univ, possUpperProb_univ] at hle

/-- Every measurable possibility contour has a nonempty credal set. -/
theorem nonempty_possCredalSet_of_isNormalPossibilityContour {q : Θ → ℝ}
    (hq : IsNormalPossibilityContour q)
    (hqm : Measurable q) : (possCredalSet q).Nonempty :=
  ⟨dyadicTailMeasure hq, dyadicTailMeasure_mem_possCredalSet hq hqm⟩

/-- **Exact Credal Upper-Envelope Identity**: for any measurable possibility contour `q` on any
measurable space `Θ` and any measurable event `H`, the credal upper probability
`upperProb (possCredalSet q) H` coincides with `possUpperProb q H`. -/
theorem upperProb_possCredalSet {q : Θ → ℝ} (hq : IsNormalPossibilityContour q) (hqm : Measurable q)
    {H : Set Θ} (hH : MeasurableSet H) : upperProb (possCredalSet q) H = possUpperProb q H := by
  have hne := nonempty_possCredalSet_of_isNormalPossibilityContour hq hqm
  have hprob : ∀ Q ∈ possCredalSet q, IsProbabilityMeasure Q := fun _ hQ ↦ hQ.1
  apply le_antisymm
  · rw [upperProb_apply]; exact csSup_le (hne.image _) (by rintro _ ⟨Q, hQ, rfl⟩; exact hQ.2 H hH)
  · rw [possUpperProb_le_iff hq.1 (upperProb_nonneg hne hprob H)]; intro θ₀ hθ₀
    obtain ⟨Q, hQ, hge⟩ := exists_mem_possCredalSet_le_measureReal hq hqm θ₀
    exact (hge H hθ₀).trans (le_upperProb_of_mem hprob hQ H)

/-- **Exact Credal Lower-Envelope Identity**: for any measurable possibility contour `q` on any
measurable space `Θ` and any measurable event `H`, the credal lower probability
`lowerProb (possCredalSet q) H` coincides with `possLowerProb q H`. -/
theorem lowerProb_possCredalSet {q : Θ → ℝ} (hq : IsNormalPossibilityContour q) (hqm : Measurable q)
    {H : Set Θ} (hH : MeasurableSet H) : lowerProb (possCredalSet q) H = possLowerProb q H := by
  have hne := nonempty_possCredalSet_of_isNormalPossibilityContour hq hqm
  have hprob : ∀ Q ∈ possCredalSet q, IsProbabilityMeasure Q := fun _ hQ ↦ hQ.1
  rw [lowerProb_eq_one_sub_upperProb_compl hne hprob hH,
    upperProb_possCredalSet hq hqm hH.compl, possLowerProb_eq_one_sub_possUpperProb_compl]

end CredalDuality


/-! ### Concrete credal separation witness on `Fin 3` -/

section SeparatingWitnesses

private noncomputable def finThreePossContour (i : Fin 3) : ℝ :=
  match i with
  | 0 => 1
  | 1 => 1 / 2
  | 2 => 1 / 3

private theorem isNormalPossibilityContour_finThreePossContour :
    IsNormalPossibilityContour finThreePossContour :=
  isNormalPossibilityContour_of_eq_one
    (fun i ↦ by fin_cases i <;> norm_num [finThreePossContour])
    (by simp [finThreePossContour] : finThreePossContour 0 = 1)

/-- Non-vacuity and credal separation witness on `Fin 3`: `Measure.dirac 0 ∈ possCredalSet`
whereas `Measure.dirac 1 ∉ possCredalSet` for an asymmetric normal possibility contour. -/
theorem exists_credal_ne_possCredalSet_finThree :
    ∃ q : Fin 3 → ℝ, IsNormalPossibilityContour q ∧
      Measure.dirac (0 : Fin 3) ∈ possCredalSet q ∧
      Measure.dirac (1 : Fin 3) ∉ possCredalSet q := by
  refine ⟨finThreePossContour, isNormalPossibilityContour_finThreePossContour, ?_, ?_⟩
  · rw [mem_possCredalSet_iff]
    refine ⟨inferInstance, fun H _ ↦ ?_⟩
    by_cases h0 : (0 : Fin 3) ∈ H
    · calc (Measure.dirac (0 : Fin 3)).real H ≤ 1 := measureReal_le_one
        _ = finThreePossContour 0 := rfl
        _ ≤ possUpperProb finThreePossContour H :=
            le_possUpperProb_of_mem isNormalPossibilityContour_finThreePossContour.1 h0
    · have hzero : (Measure.dirac (0 : Fin 3)).real H = 0 := by
        rw [measureReal_def, Measure.dirac_apply' _ .of_discrete, indicator_of_notMem h0,
          ENNReal.toReal_zero]
      rw [hzero]
      exact possUpperProb_nonneg isNormalPossibilityContour_finThreePossContour.1 H
  · intro hmem
    have hdom := hmem.2 {1} .of_discrete
    have h1 : (Measure.dirac (1 : Fin 3)).real {1} = 1 := by simp [Measure.real]
    have h2 : possUpperProb finThreePossContour {1} = 1 / 2 := by
      simp [possUpperProb_singleton, finThreePossContour]
    linarith

end SeparatingWitnesses

end ProbabilityTheory
