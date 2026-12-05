module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.Quantile

/-!
# Extended-Real Value-at-Risk

This module develops extended-real Value-at-Risk (upper quantile in `EReal`), the risk-level
budget set $\mathcal{Z}_\alpha(\nu)$, the Value-at-Risk Decomposition Theorem under regular
conditional distributions and Markov kernels, the Conditional VaR Inequality, right-continuity of
upper semicontinuous monotone maps, and the Quantile Transform Lemma for
$\mathcal{U}(E \times [0, 1])$.

## Main declarations

* `ProbabilityTheory.rvERealVaR`, `ProbabilityTheory.erealVaR`, `coe_le_rvERealVaR_iff`,
  `rvERealVaR_zero`, `erealVaR_eq_upperQuantile`, `abs_toReal_rvERealVaR_sub_le`: extended-real
  Value-at-Risk, Galois characterization, essential-infimum identity, `Measure.upperQuantile`
  bridge, and 1-Lipschitz continuity.
  Conditional VaR Inequality.
* `ProbabilityTheory.continuousWithinAt_Ici_of_upperSemicontinuous_monotone`: upper semicontinuity
  and monotonicity imply right-continuity.
  quantile family class $\mathcal{U}(E \times [0, 1])$ and the Quantile Transform Lemma.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal unitInterval ProbabilityTheory

namespace ProbabilityTheory

/-! ### Internal `EReal` and measure-real helpers -/

private lemma ereal_le_of_forall_coe_le {a b : EReal}
    (h : ∀ z : ℝ, (z : EReal) ≤ a → (z : EReal) ≤ b) : a ≤ b := by
  induction a using EReal.rec with
  | bot => exact bot_le
  | coe r => exact h r le_rfl
  | top =>
    induction b using EReal.rec with
    | bot => exact absurd (h 0 le_top) (by simp)
    | coe s => have hlt := EReal.coe_le_coe_iff.mp (h (s + 1) le_top); linarith
    | top => exact le_rfl

private lemma ereal_eq_of_coe_le_iff {a b : EReal}
    (h : ∀ z : ℝ, (z : EReal) ≤ a ↔ (z : EReal) ≤ b) : a = b :=
  le_antisymm (ereal_le_of_forall_coe_le fun z hz ↦ (h z).mp hz)
    (ereal_le_of_forall_coe_le fun z hz ↦ (h z).mpr hz)

private lemma iUnion_lt_natCast {Ω : Type*} (Z : Ω → EReal) :
    (⋃ n : ℕ, {ω : Ω | Z ω < ((n : ℝ) : EReal)}) = {ω : Ω | Z ω < ⊤} := by
  ext ω; simp only [mem_iUnion, mem_ofPred_eq]
  refine ⟨fun ⟨_, hn⟩ ↦ hn.trans (EReal.coe_lt_top _), fun hω ↦ ?_⟩
  cases h : Z ω using EReal.rec with
  | bot => exact ⟨0, by simp⟩
  | top => simp [h] at hω
  | coe r => obtain ⟨n, hn⟩ := exists_nat_gt r; exact ⟨n, EReal.coe_lt_coe_iff.mpr hn⟩

private lemma tendsto_measureReal_lt_sub_inv_nat {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (Z : Ω → EReal) (z : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | Z ω < ((z - 1 / ((n : ℝ) + 1) : ℝ) : EReal)})
      atTop (𝓝 (P.real {ω | Z ω < (z : EReal)})) := by
  have hmono : Monotone fun n : ℕ ↦ {ω : Ω | Z ω < ((z - 1 / ((n : ℝ) + 1) : ℝ) : EReal)} :=
    fun m n hmn _ hω ↦ hω.trans_le (EReal.coe_le_coe_iff.mpr (by
      have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
      linarith))
  have hunion : (⋃ n : ℕ, {ω : Ω | Z ω < ((z - 1 / ((n : ℝ) + 1) : ℝ) : EReal)}) =
      {ω : Ω | Z ω < (z : EReal)} := by
    ext ω; simp only [mem_iUnion, mem_ofPred_eq]
    refine ⟨fun ⟨n, hn⟩ ↦ hn.trans (EReal.coe_lt_coe_iff.mpr (by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith)), fun hω ↦ ?_⟩
    obtain ⟨q, hZq, hqz⟩ := EReal.exists_between_coe_real hω
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hqz))
    exact ⟨n, hZq.trans (EReal.coe_lt_coe_iff.mpr (by linarith))⟩
  have ht := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hunion] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp ht

private lemma tendsto_measureReal_lt_natCast {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (Z : Ω → EReal) :
    Tendsto (fun n : ℕ ↦ P.real {ω | Z ω < ((n : ℝ) : EReal)})
      atTop (𝓝 (P.real {ω | Z ω < ⊤})) := by
  have hmono : Monotone fun n : ℕ ↦ {ω : Ω | Z ω < ((n : ℝ) : EReal)} :=
    fun _ _ hmn _ hω ↦ hω.trans_le (EReal.coe_le_coe_iff.mpr (Nat.cast_le.mpr hmn))
  have ht := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [iUnion_lt_natCast] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp ht

private lemma measureReal_bind_eq_integral {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) (κ : Kernel E Ω) [IsMarkovKernel κ]
    {s : Set Ω} (hs : MeasurableSet s) :
    (κ ∘ₘ ν).real s = ∫ y, (κ y).real s ∂ν := by
  rw [measureReal_def, Measure.bind_apply hs κ.aemeasurable,
    ← integral_toReal (Kernel.measurable_coe κ hs).aemeasurable
      (ae_of_all ν fun y ↦ measure_lt_top (κ y) s)]
  rfl

private lemma integrable_kernel_measureReal {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) [IsFiniteMeasure ν] (κ : Kernel E Ω) [IsMarkovKernel κ]
    {s : Set Ω} (hs : MeasurableSet s) :
    Integrable (fun y ↦ (κ y).real s) ν :=
  Integrable.of_bound ((Kernel.measurable_coe κ hs).ennreal_toReal).aestronglyMeasurable 1 <|
    ae_of_all ν fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one

/-! ### Extended-real Value-at-Risk -/

section ERealVaRDefs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Extended-real Value-at-Risk (upper quantile) of an `EReal`-valued random variable `Z` under a
measure `P` at level `α`:
$$\mathrm{VaR}_\alpha[Z] := \sup \{ z \in \mathbb{R} : P(Z < z) \le \alpha \}$$
for `α < 1`, and `⊤` for `1 ≤ α`. -/
noncomputable def rvERealVaR (P : Measure Ω) (α : ℝ) (Z : Ω → EReal) : EReal :=
  if α < 1 then
    sSup ((fun z : ℝ ↦ (z : EReal)) '' {z : ℝ | P.real {ω | Z ω < (z : EReal)} ≤ α})
  else ⊤

/-- Definitional equality for `ProbabilityTheory.rvERealVaR`. -/
lemma rvERealVaR_def (P : Measure Ω) (α : ℝ) (Z : Ω → EReal) :
    rvERealVaR P α Z = if α < 1 then
      sSup ((fun z : ℝ ↦ (z : EReal)) '' {z : ℝ | P.real {ω | Z ω < (z : EReal)} ≤ α})
    else ⊤ := rfl

@[simp, grind =] lemma rvERealVaR_of_one_le (P : Measure Ω) {α : ℝ} (hα : 1 ≤ α)
    (Z : Ω → EReal) : rvERealVaR P α Z = ⊤ := by rw [rvERealVaR_def, ite_eq_right (not_lt.mpr hα)]

lemma rvERealVaR_one (P : Measure Ω) (Z : Ω → EReal) :
    rvERealVaR P 1 Z = ⊤ := rvERealVaR_of_one_le P le_rfl Z

@[simp, grind =] lemma rvERealVaR_of_neg (P : Measure Ω) {α : ℝ} (hα : α < 0) (Z : Ω → EReal) :
    rvERealVaR P α Z = ⊥ := by
  rw [rvERealVaR_def, ite_eq_left (hα.trans zero_lt_one)]
  have hempty : {z : ℝ | P.real {ω | Z ω < (z : EReal)} ≤ α} = ∅ := by
    ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact hα.trans_le measureReal_nonneg
  rw [hempty, image_empty, sSup_empty]

lemma rvERealVaR_of_lt_one (P : Measure Ω) {α : ℝ} (hα : α < 1) (Z : Ω → EReal) :
    rvERealVaR P α Z =
      sSup ((fun z : ℝ ↦ (z : EReal)) '' {z : ℝ | P.real {ω | Z ω < (z : EReal)} ≤ α}) := by
  rw [rvERealVaR_def, ite_eq_left hα]

/-- Extended-real Value-at-Risk (upper quantile) of a real measure `μ` at level `α`:
$$\mathrm{VaR}_\alpha(\mu) := \sup \{ z \in \mathbb{R} : \mu((-\infty, z)) \le \alpha \}$$
for `α < 1`, and `⊤` for `1 ≤ α`. -/
noncomputable def erealVaR (μ : Measure ℝ) (α : ℝ) : EReal :=
  if α < 1 then sSup ((fun z : ℝ ↦ (z : EReal)) '' {z : ℝ | μ.real (Iio z) ≤ α}) else ⊤

/-- Definitional equality for `ProbabilityTheory.erealVaR`. -/
lemma erealVaR_def (μ : Measure ℝ) (α : ℝ) :
    erealVaR μ α = if α < 1 then
      sSup ((fun z : ℝ ↦ (z : EReal)) '' {z : ℝ | μ.real (Iio z) ≤ α}) else ⊤ := rfl

/-- `erealVaR μ α` coincides with `rvERealVaR μ α` applied to the coercion `ℝ → EReal`. -/
lemma erealVaR_eq_rvERealVaR (μ : Measure ℝ) (α : ℝ) :
    erealVaR μ α = rvERealVaR μ α (fun x : ℝ ↦ (x : EReal)) := by
  simp only [erealVaR_def, rvERealVaR_def, EReal.coe_lt_coe_iff]; rfl

@[simp, grind =] lemma erealVaR_of_one_le (μ : Measure ℝ) {α : ℝ} (hα : 1 ≤ α) :
    erealVaR μ α = ⊤ := by rw [erealVaR_eq_rvERealVaR, rvERealVaR_of_one_le _ hα]

lemma erealVaR_one (μ : Measure ℝ) :
    erealVaR μ 1 = ⊤ := erealVaR_of_one_le μ le_rfl

@[simp, grind =] lemma erealVaR_of_neg (μ : Measure ℝ) {α : ℝ} (hα : α < 0) :
    erealVaR μ α = ⊥ := by rw [erealVaR_eq_rvERealVaR, rvERealVaR_of_neg _ hα]

/-- For an `AEMeasurable` real-valued random variable `Z`, its extended-real Value-at-Risk equals
the law-level `erealVaR` of its pushforward distribution. -/
theorem rvERealVaR_coe_eq_erealVaR (P : Measure Ω) (α : ℝ) {Z : Ω → ℝ} (hZ : AEMeasurable Z P) :
    rvERealVaR P α (fun ω ↦ (Z ω : EReal)) = erealVaR (P.map Z) α := by
  rw [rvERealVaR_def, erealVaR_def]
  split_ifs with hα
  · congr 1; congr 1; ext z; simp only [mem_ofPred_eq, EReal.coe_lt_coe_iff]
    rw [map_measureReal_apply_of_aemeasurable hZ measurableSet_Iio]; rfl
  · rfl

end ERealVaRDefs

section ERealVaRProperties

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Galois characterization of extended-real Value-at-Risk.** For a finite measure `P` and level
`α < 1`, a real threshold `z` lies below `rvERealVaR P α Z` iff `P.real {ω | Z ω < z} ≤ α`. -/
theorem coe_le_rvERealVaR_iff (P : Measure Ω) [IsFiniteMeasure P] {α : ℝ} (hα : α < 1)
    (Z : Ω → EReal) {z : ℝ} :
    (z : EReal) ≤ rvERealVaR P α Z ↔ P.real {ω | Z ω < (z : EReal)} ≤ α := by
  rw [rvERealVaR_of_lt_one P hα]
  refine ⟨fun hz ↦ le_of_tendsto (tendsto_measureReal_lt_sub_inv_nat P Z z)
      (Eventually.of_forall fun n ↦ ?_), fun hz ↦ le_sSup ⟨z, hz, rfl⟩⟩
  have hlt : ((z - 1 / ((n : ℝ) + 1) : ℝ) : EReal) <
      sSup ((fun w : ℝ ↦ (w : EReal)) '' {w : ℝ | P.real {ω | Z ω < (w : EReal)} ≤ α}) :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)) hz
  obtain ⟨_, ⟨w, hw, rfl⟩, hnw⟩ := lt_sSup_iff.mp hlt
  exact le_trans (measureReal_mono fun _ hω ↦ hω.trans hnw) hw

/-- Dual strict inequality characterization of `rvERealVaR` for `α < 1`. -/
theorem rvERealVaR_lt_coe_iff (P : Measure Ω) [IsFiniteMeasure P] {α : ℝ} (hα : α < 1)
    (Z : Ω → EReal) {z : ℝ} :
    rvERealVaR P α Z < (z : EReal) ↔ α < P.real {ω | Z ω < (z : EReal)} := by
  simpa only [not_le] using (coe_le_rvERealVaR_iff P hα Z (z := z)).not

/-- Galois characterization of law-level `erealVaR` for `α < 1`. -/
theorem coe_le_erealVaR_iff (μ : Measure ℝ) [IsFiniteMeasure μ] {α : ℝ} (hα : α < 1) {z : ℝ} :
    (z : EReal) ≤ erealVaR μ α ↔ μ.real (Iio z) ≤ α := by
  rw [erealVaR_eq_rvERealVaR, coe_le_rvERealVaR_iff μ hα]; simp only [EReal.coe_lt_coe_iff]; rfl

/-- Dual strict inequality characterization of law-level `erealVaR` for `α < 1`. -/
theorem erealVaR_lt_coe_iff (μ : Measure ℝ) [IsFiniteMeasure μ] {α : ℝ} (hα : α < 1) {z : ℝ} :
    erealVaR μ α < (z : EReal) ↔ α < μ.real (Iio z) := by
  simpa only [not_le] using (coe_le_erealVaR_iff μ hα (z := z)).not

/-- For `α ∈ [0, 1)`, the strict lower tail probability at `rvERealVaR P α Z` is at most `α`. -/
theorem measureReal_lt_rvERealVaR_le (P : Measure Ω) [IsFiniteMeasure P] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (Z : Ω → EReal) :
    P.real {ω | Z ω < rvERealVaR P α Z} ≤ α := by
  cases hv : rvERealVaR P α Z using EReal.rec with
  | bot => simp [measureReal_empty, hα0]
  | coe z => exact (coe_le_rvERealVaR_iff P hα1 Z).mp hv.ge
  | top =>
    exact le_of_tendsto (tendsto_measureReal_lt_natCast P Z) <| Eventually.of_forall fun _ ↦
      (coe_le_rvERealVaR_iff P hα1 Z).mp (hv ▸ le_top)

/-- At level `0`, `rvERealVaR` coincides with the essential infimum `MeasureTheory.essInf`. -/
theorem rvERealVaR_zero (P : Measure Ω) [IsFiniteMeasure P] (Z : Ω → EReal) :
    rvERealVaR P 0 Z = essInf Z P := by
  refine ereal_eq_of_coe_le_iff fun z ↦ ?_
  rw [coe_le_rvERealVaR_iff P zero_lt_one Z]
  have hiff : P.real {ω | Z ω < (z : EReal)} ≤ 0 ↔ ∀ᵐ ω ∂P, (z : EReal) ≤ Z ω := by
    rw [le_iff_eq_or_lt, or_iff_left (not_lt.mpr measureReal_nonneg), measureReal_eq_zero_iff,
      ae_iff]
    simp only [not_le]
  rw [hiff]
  exact ⟨fun h ↦ le_essInf_of_ae_le (z : EReal) h,
    fun h ↦ (ae_essInf_le (f := Z) (μ := P)).mono fun _ hω ↦ h.trans hω⟩

/-- At level `0`, `erealVaR μ 0` coincides with the essential infimum of the identity coercion. -/
theorem erealVaR_zero (μ : Measure ℝ) [IsFiniteMeasure μ] :
    erealVaR μ 0 = essInf (fun x : ℝ ↦ (x : EReal)) μ := by
  rw [erealVaR_eq_rvERealVaR, rvERealVaR_zero]

/-- On `(0, 1)`, `erealVaR` of a real probability measure agrees with `Measure.upperQuantile`. -/
theorem erealVaR_eq_upperQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) : erealVaR μ α = (μ.upperQuantile α : EReal) :=
  ereal_eq_of_coe_le_iff fun _ ↦ by
    rw [coe_le_erealVaR_iff μ h1, EReal.coe_le_coe_iff, Measure.le_upperQuantile_iff μ h0 h1]

/-- For a probability measure `P` and `α < 1`, if `Z ≠ ⊤` a.s. then `rvERealVaR P α Z ≠ ⊤`. -/
theorem rvERealVaR_ne_top_of_lt_one (P : Measure Ω) [IsProbabilityMeasure P] {α : ℝ}
    (hα : α < 1) {Z : Ω → EReal} (hZ : ∀ᵐ ω ∂P, Z ω ≠ ⊤) : rvERealVaR P α Z ≠ ⊤ := by
  have htop_one : P.real {ω | Z ω < ⊤} = 1 := by
    rw [measureReal_def, measure_eq_measure_of_null_sdiff (subset_univ _)
      (by convert ae_iff.mp hZ using 2; ext; simp [lt_top_iff_ne_top]),
      measure_univ, ENNReal.toReal_one]
  have ht := htop_one ▸ tendsto_measureReal_lt_natCast P Z
  obtain ⟨_, hn⟩ := (ht.eventually (eventually_gt_nhds hα)).exists
  exact (((rvERealVaR_lt_coe_iff P hα Z).mpr hn).trans (EReal.coe_lt_top _)).ne

/-- For a probability measure `P` and `0 < α`, if `Z` is `AEMeasurable` and `Z ≠ ⊥` a.s. then
`rvERealVaR P α Z ≠ ⊥`. -/
theorem rvERealVaR_ne_bot_of_pos (P : Measure Ω) [IsProbabilityMeasure P] {α : ℝ}
    (hα : 0 < α) {Z : Ω → EReal} (hZ : AEMeasurable Z P) (hbot : ∀ᵐ ω ∂P, Z ω ≠ ⊥) :
    rvERealVaR P α Z ≠ ⊥ := by
  rcases le_or_gt 1 α with h1 | h1
  · rw [rvERealVaR_of_one_le P h1]; exact top_ne_bot
  · have hanti : Antitone fun n : ℕ ↦ {ω : Ω | Z ω < ((-(n : ℝ) : ℝ) : EReal)} :=
      fun _ _ hmn _ hω ↦ hω.trans_le (EReal.coe_le_coe_iff.mpr (neg_le_neg (Nat.cast_le.mpr hmn)))
    have hinter : (⋂ n : ℕ, {ω : Ω | Z ω < ((-(n : ℝ) : ℝ) : EReal)}) = {ω : Ω | Z ω = ⊥} := by
      ext ω; simp only [mem_iInter, mem_ofPred_eq]
      refine ⟨fun hω ↦ ?_, fun hω _ ↦ by rw [hω]; exact EReal.bot_lt_coe _⟩
      cases h : Z ω using EReal.rec with
      | bot => rfl
      | top => exact absurd (hω 0) (by simp [h])
      | coe r =>
        obtain ⟨n, hn⟩ := exists_nat_gt (-r)
        have hlt : (r : EReal) < ((-(n : ℝ) : ℝ) : EReal) := by simpa [h] using hω n
        rw [EReal.coe_lt_coe_iff] at hlt; linarith
    have ht := tendsto_measure_iInter_atTop (μ := P)
      (s := fun n : ℕ ↦ {ω : Ω | Z ω < ((-(n : ℝ) : ℝ) : EReal)})
      (fun _ ↦ hZ.nullMeasurable measurableSet_Iio) hanti ⟨0, measure_ne_top P _⟩
    rw [hinter, show P {ω | Z ω = ⊥} = 0 by simpa only [ne_eq, not_not] using ae_iff.mp hbot] at ht
    have ht_real : Tendsto (fun n : ℕ ↦ P.real {ω | Z ω < ((-(n : ℝ) : ℝ) : EReal)}) atTop (𝓝 0) :=
      by simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    obtain ⟨_, hn⟩ := (ht_real.eventually (eventually_lt_nhds hα)).exists
    exact ne_of_gt ((EReal.bot_lt_coe _).trans_le ((coe_le_rvERealVaR_iff P h1 Z).mpr hn.le))

/-- For a real probability measure `μ` and level `α < 1`, `erealVaR μ α ≠ ⊤`. -/
theorem erealVaR_ne_top_of_lt_one (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ} (hα : α < 1) :
    erealVaR μ α ≠ ⊤ :=
  erealVaR_eq_rvERealVaR μ α ▸
    rvERealVaR_ne_top_of_lt_one μ hα (ae_of_all μ fun _ ↦ EReal.coe_ne_top _)

/-- For a real probability measure `μ` and level `0 < α`, `erealVaR μ α ≠ ⊥`. -/
theorem erealVaR_ne_bot_of_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) :
    erealVaR μ α ≠ ⊥ :=
  erealVaR_eq_rvERealVaR μ α ▸ rvERealVaR_ne_bot_of_pos μ hα
    measurable_coe_real_ereal.aemeasurable (ae_of_all μ fun _ ↦ EReal.coe_ne_bot _)

/-- `rvERealVaR` is monotone in the risk level `α`. -/
theorem monotone_rvERealVaR (P : Measure Ω) (Z : Ω → EReal) :
    Monotone (fun α ↦ rvERealVaR P α Z) := by
  intro α₁ α₂ hα; dsimp only
  by_cases h2 : α₂ < 1
  · rw [rvERealVaR_of_lt_one P (hα.trans_lt h2), rvERealVaR_of_lt_one P h2]
    exact sSup_le_sSup (image_mono fun _ hz ↦ le_trans hz hα)
  · rw [rvERealVaR_of_one_le P (not_lt.mp h2)]; exact le_top

/-- `erealVaR` is monotone in the risk level `α`. -/
theorem monotone_erealVaR (μ : Measure ℝ) : Monotone (erealVaR μ) := fun _ _ hα ↦ by
  rw [erealVaR_eq_rvERealVaR, erealVaR_eq_rvERealVaR]; exact monotone_rvERealVaR μ _ hα

/-- `rvERealVaR` is monotone under almost-everywhere pointwise inequality. -/
theorem rvERealVaR_mono_ae (P : Measure Ω) [IsFiniteMeasure P] (α : ℝ) {Z₁ Z₂ : Ω → EReal}
    (h : Z₁ ≤ᵐ[P] Z₂) : rvERealVaR P α Z₁ ≤ rvERealVaR P α Z₂ := by
  by_cases hα : α < 1
  · refine ereal_le_of_forall_coe_le fun z hz ↦ ?_
    rw [coe_le_rvERealVaR_iff P hα] at hz ⊢
    refine le_trans ?_ hz
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top P _)
      (measure_mono_ae (h.mono fun _ hω h2 ↦ hω.trans_lt h2))
  · rw [rvERealVaR_of_one_le P (not_lt.mp hα), rvERealVaR_of_one_le P (not_lt.mp hα)]

/-- Almost-everywhere equal random variables have the same `rvERealVaR`. -/
theorem rvERealVaR_congr_ae (P : Measure Ω) [IsFiniteMeasure P] (α : ℝ) {Z₁ Z₂ : Ω → EReal}
    (h : Z₁ =ᵐ[P] Z₂) : rvERealVaR P α Z₁ = rvERealVaR P α Z₂ :=
  le_antisymm (rvERealVaR_mono_ae P α h.le) (rvERealVaR_mono_ae P α h.symm.le)

/-- `rvERealVaR` of a constant random variable at level `α ∈ [0, 1)` equals the constant. -/
theorem rvERealVaR_const (P : Measure Ω) [IsProbabilityMeasure P] {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α < 1) (c : EReal) : rvERealVaR P α (fun _ ↦ c) = c :=
  ereal_eq_of_coe_le_iff fun z ↦ by
    rw [coe_le_rvERealVaR_iff P h1]
    by_cases hcz : c < (z : EReal)
    · simp [hcz, not_le.mpr h1, not_le.mpr hcz]
    · simp [hcz, h0, le_of_not_gt hcz]

/-- Translation equivariance of `rvERealVaR` by a real constant `c`. -/
theorem rvERealVaR_add_const (P : Measure Ω) [IsFiniteMeasure P] (α c : ℝ) (Z : Ω → EReal) :
    rvERealVaR P α (fun ω ↦ (c : EReal) + Z ω) = (c : EReal) + rvERealVaR P α Z := by
  by_cases hα : α < 1
  · refine ereal_eq_of_coe_le_iff fun z ↦ ?_
    rw [coe_le_rvERealVaR_iff P hα]
    have hset : {ω | (c : EReal) + Z ω < (z : EReal)} = {ω | Z ω < ((z - c : ℝ) : EReal)} := by
      ext ω; simp only [mem_ofPred_eq]
      cases h : Z ω using EReal.rec with
      | bot => rw [EReal.add_bot]; exact iff_of_true (EReal.bot_lt_coe _) (EReal.bot_lt_coe _)
      | top => simp
      | coe r => norm_cast; constructor <;> intro <;> linarith
    have hle : (z : EReal) ≤ (c : EReal) + rvERealVaR P α Z ↔
        ((z - c : ℝ) : EReal) ≤ rvERealVaR P α Z := by
      cases hv : rvERealVaR P α Z using EReal.rec with
      | bot => simp [EReal.add_bot, -EReal.coe_sub]
      | top => simp
      | coe r => norm_cast; constructor <;> intro <;> linarith
    rw [hset, hle, coe_le_rvERealVaR_iff P hα]
  · rw [rvERealVaR_of_one_le P (not_lt.mp hα), rvERealVaR_of_one_le P (not_lt.mp hα),
      EReal.coe_add_top]

/-- Positive homogeneity of `rvERealVaR` for strictly positive real scalars `γ`. -/
theorem rvERealVaR_const_mul (P : Measure Ω) [IsFiniteMeasure P] (α : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (Z : Ω → EReal) :
    rvERealVaR P α (fun ω ↦ (γ : EReal) * Z ω) = (γ : EReal) * rvERealVaR P α Z := by
  have hγpos : (0 : EReal) < (γ : EReal) := EReal.coe_pos.mpr hγ
  by_cases hα : α < 1
  · refine ereal_eq_of_coe_le_iff fun z ↦ ?_
    rw [coe_le_rvERealVaR_iff P hα]
    have hset : {ω | (γ : EReal) * Z ω < (z : EReal)} = {ω | Z ω < ((z / γ : ℝ) : EReal)} := by
      ext ω; simp only [mem_ofPred_eq]
      cases h : Z ω using EReal.rec with
      | bot => simp [EReal.mul_bot_of_pos hγpos, EReal.bot_lt_coe]
      | top => simp [EReal.mul_top_of_pos hγpos]
      | coe r => norm_cast; rw [lt_div_iff₀ hγ, mul_comm]
    have hle : (z : EReal) ≤ (γ : EReal) * rvERealVaR P α Z ↔
        ((z / γ : ℝ) : EReal) ≤ rvERealVaR P α Z := by
      cases hv : rvERealVaR P α Z using EReal.rec with
      | bot => simp [EReal.mul_bot_of_pos hγpos, EReal.coe_ne_bot]
      | top => simp [EReal.mul_top_of_pos hγpos]
      | coe r => norm_cast; rw [div_le_iff₀ hγ, mul_comm]
    rw [hset, hle, coe_le_rvERealVaR_iff P hα]
  · rw [rvERealVaR_of_one_le P (not_lt.mp hα), rvERealVaR_of_one_le P (not_lt.mp hα),
      EReal.mul_top_of_pos hγpos]

/-- One-sided Lipschitz bound for `rvERealVaR` under an almost-everywhere additive shift. -/
theorem rvERealVaR_le_add_of_ae_le_add (P : Measure Ω) [IsFiniteMeasure P] (α ε : ℝ)
    {Z₁ Z₂ : Ω → EReal} (h : ∀ᵐ ω ∂P, Z₁ ω ≤ (ε : EReal) + Z₂ ω) :
    rvERealVaR P α Z₁ ≤ (ε : EReal) + rvERealVaR P α Z₂ :=
  (rvERealVaR_mono_ae P α h).trans_eq (rvERealVaR_add_const P α ε Z₂)

/-- Non-expansiveness (1-Lipschitz continuity) of interior `rvERealVaR` for real random variables
under an almost-everywhere uniform bound `|Z₁ - Z₂| ≤ ε`. -/
theorem abs_toReal_rvERealVaR_sub_le (P : Measure Ω) [IsProbabilityMeasure P] {α ε : ℝ}
    (h0 : 0 < α) (h1 : α < 1) {Z₁ Z₂ : Ω → ℝ}
    (h1m : AEMeasurable Z₁ P) (h2m : AEMeasurable Z₂ P)
    (h : ∀ᵐ ω ∂P, |Z₁ ω - Z₂ ω| ≤ ε) :
    |(rvERealVaR P α (fun ω ↦ (Z₁ ω : EReal))).toReal -
      (rvERealVaR P α (fun ω ↦ (Z₂ ω : EReal))).toReal| ≤ ε := by
  have hfin : ∀ {Z : Ω → ℝ}, AEMeasurable Z P →
      ((rvERealVaR P α (fun ω ↦ (Z ω : EReal))).toReal : EReal) =
        rvERealVaR P α (fun ω ↦ (Z ω : EReal)) := fun hZ ↦ EReal.coe_toReal
    (rvERealVaR_ne_top_of_lt_one P h1 (ae_of_all P fun _ ↦ EReal.coe_ne_top _))
    (rvERealVaR_ne_bot_of_pos P h0 (measurable_coe_real_ereal.comp_aemeasurable hZ)
      (ae_of_all P fun _ ↦ EReal.coe_ne_bot _))
  have h12 := rvERealVaR_le_add_of_ae_le_add P α ε (h.mono fun _ hω ↦
    show (Z₁ _ : EReal) ≤ (ε : EReal) + (Z₂ _ : EReal) by norm_cast; linarith [(abs_le.mp hω).2])
  have h21 := rvERealVaR_le_add_of_ae_le_add P α ε (h.mono fun _ hω ↦
    show (Z₂ _ : EReal) ≤ (ε : EReal) + (Z₁ _ : EReal) by norm_cast; linarith [(abs_le.mp hω).1])
  rw [← hfin h1m, ← hfin h2m] at h12 h21; norm_cast at h12 h21
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Pushforward invariance of `rvERealVaR`. -/
theorem rvERealVaR_map {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω) (α : ℝ)
    {f : Ω → Ω'} {g : Ω' → EReal} (hf : AEMeasurable f P) (hg : Measurable g) :
    rvERealVaR (P.map f) α g = rvERealVaR P α (g ∘ f) := by
  rw [rvERealVaR_def, rvERealVaR_def]
  split_ifs with hα
  · congr 1; congr 1; ext z; simp only [mem_ofPred_eq]
    rw [map_measureReal_apply_of_aemeasurable hf (s := {ω | g ω < (z : EReal)})
      (hg measurableSet_Iio)]; rfl
  · rfl

/-- Law invariance of `rvERealVaR`: identically distributed `EReal`-valued random variables have
the same Value-at-Risk at every level. -/
theorem rvERealVaR_eq_of_map_eq {Ω' : Type*} [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') (α : ℝ) {Z₁ : Ω → EReal} {Z₂ : Ω' → EReal}
    (h1 : AEMeasurable Z₁ P) (h2 : AEMeasurable Z₂ Q) (hmap : P.map Z₁ = Q.map Z₂) :
    rvERealVaR P α Z₁ = rvERealVaR Q α Z₂ := by
  calc rvERealVaR P α Z₁ = rvERealVaR (P.map Z₁) α id := (rvERealVaR_map P α h1 measurable_id).symm
    _ = rvERealVaR (Q.map Z₂) α id := by rw [hmap]
    _ = rvERealVaR Q α Z₂ := rvERealVaR_map Q α h2 measurable_id

/-- As a function of the risk level `α ∈ [0, 1]`, `α ↦ rvERealVaR P (α : ℝ) Z` is right-continuous
at every point of `unitInterval`. -/
theorem continuousWithinAt_rvERealVaR_Ici (P : Measure Ω) [IsFiniteMeasure P] (Z : Ω → EReal)
    (α : I) :
    ContinuousWithinAt (fun t : I ↦ rvERealVaR P (t : ℝ) Z) (Ici α) α := by
  rw [continuousWithinAt_iff_lower_upperSemicontinuousWithinAt]
  refine ⟨fun y hy ↦ by
      filter_upwards [self_mem_nhdsWithin] with t ht using hy.trans_le (monotone_rvERealVaR P Z ht),
    fun y hy ↦ ?_⟩
  dsimp only at hy
  rcases eq_or_lt_of_le (unitInterval.le_one α) with hα1 | hα1
  · rw [hα1, rvERealVaR_one] at hy; exact absurd hy not_top_lt
  · obtain ⟨z, hvz, hzy⟩ := EReal.exists_between_coe_real hy
    have hlt := (rvERealVaR_lt_coe_iff P hα1 Z).mp hvz
    let βval : ℝ := min (((α : ℝ) + P.real {ω | Z ω < (z : EReal)}) / 2) (((α : ℝ) + 1) / 2)
    have hαβ : (α : ℝ) < βval := lt_min (by linarith) (by linarith)
    let β : I := ⟨βval, (unitInterval.nonneg α).trans hαβ.le,
      ((min_le_right _ _).trans_lt (by linarith)).le⟩
    filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (show α < β from hαβ))] with t ht
    have ht' : (t : ℝ) < βval := ht
    exact ((rvERealVaR_lt_coe_iff P (ht'.trans ((min_le_right _ _).trans_lt (by linarith))) Z).mpr
      (ht'.trans ((min_le_left _ _).trans_lt (by linarith)))).trans hzy

end ERealVaRProperties

/-! ### Right-continuity from upper semicontinuity and monotonicity -/

/-- An upper semicontinuous function `g : E × α → β` that is non-decreasing in its second argument
is right-continuous in its second argument at every point. -/
theorem continuousWithinAt_Ici_of_upperSemicontinuous_monotone
    {E α β : Type*} [TopologicalSpace E] [TopologicalSpace α] [LinearOrder α]
    [TopologicalSpace β] [LinearOrder β] [OrderTopology β]
    {g : E × α → β} (husc : UpperSemicontinuous g)
    (hmono : ∀ x : E, Monotone (fun t ↦ g (x, t))) (x : E) (t : α) :
    ContinuousWithinAt (fun s ↦ g (x, s)) (Ici t) t := by
  rw [continuousWithinAt_iff_lower_upperSemicontinuousWithinAt]
  exact ⟨fun y hy ↦ by
      filter_upwards [self_mem_nhdsWithin] with s hs using hy.trans_le (hmono x hs),
    fun y hy ↦ nhdsWithin_le_nhds
      ((continuous_const.prodMk continuous_id).continuousAt.eventually (husc (x, t) y hy))⟩

end ProbabilityTheory
