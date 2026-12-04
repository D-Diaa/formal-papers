module

public import PaperLib.Statistics.Asymptotic.StochasticEquicontinuity

/-!
# Asymptotic Stochastic Order ($O_p$ and $o_p$) with Random Rates and Event Restriction

This module develops a universe-polymorphic calculus of asymptotic stochastic order ($O_p$ and
$o_p$) for sequences in a seminormed additive commutative group, with random real-valued rates
and restriction to an arbitrary event $E \subseteq \Omega$. All results are proved under
standard Lean axioms.

## Main declarations

* `ProbabilityTheory.IsBigOpOn`, `ProbabilityTheory.isBigOpOn_def`,
  `ProbabilityTheory.isBigOpOn_iff`, `ProbabilityTheory.IsBigOp`, `ProbabilityTheory.isBigOp_def`,
  `ProbabilityTheory.isBigOp_iff`, `ProbabilityTheory.IsLittleOpOn`,
  `ProbabilityTheory.isLittleOpOn_def`, `ProbabilityTheory.isLittleOpOn_iff`,
  `ProbabilityTheory.IsLittleOp`, `ProbabilityTheory.isLittleOp_def`,
  `ProbabilityTheory.isLittleOp_iff`: event-restricted and global $O_p$ and $o_p$ API.
* `ProbabilityTheory.isBigOp_one_iff_isStochBounded`,
  `ProbabilityTheory.isLittleOp_one_iff_tendstoInMeasure_zero`: bridges to `IsStochBounded` and
  `MeasureTheory.TendstoInMeasure`.
* `ProbabilityTheory.IsLittleOpOn.isBigOpOn`, `ProbabilityTheory.IsLittleOp.isBigOp`,
  `ProbabilityTheory.IsBigOpOn.mono_event`, `ProbabilityTheory.IsLittleOpOn.mono_event`,
  `ProbabilityTheory.IsBigOp.isBigOpOn`, `ProbabilityTheory.IsLittleOp.isLittleOpOn`,
  `ProbabilityTheory.IsBigOpOn.of_norm_le`, `ProbabilityTheory.IsLittleOpOn.of_norm_le`,
  `ProbabilityTheory.IsBigOpOn.of_eventually_norm_le_const_mul`,
  `ProbabilityTheory.isBigOpOn_const`, `ProbabilityTheory.isBigOp_const`,
  `ProbabilityTheory.isLittleOpOn_zero`, `ProbabilityTheory.isLittleOp_zero`: structural lemmas.
* `ProbabilityTheory.IsBigOpOn.add`, `ProbabilityTheory.IsLittleOpOn.add`,
  `ProbabilityTheory.IsBigOpOn.neg`, `ProbabilityTheory.IsLittleOpOn.neg`,
  `ProbabilityTheory.IsBigOpOn.sub`, `ProbabilityTheory.IsLittleOpOn.sub`,
  `ProbabilityTheory.IsBigOpOn.smul`, `ProbabilityTheory.IsLittleOpOn.smul`,
  `ProbabilityTheory.IsBigOpOn.smul_isBigOpOn`, `ProbabilityTheory.IsBigOpOn.smul_isLittleOpOn`,
  `ProbabilityTheory.IsLittleOpOn.smul_isBigOpOn`, `ProbabilityTheory.IsBigOpOn.mul`,
  `ProbabilityTheory.IsBigOpOn.mul_isLittleOpOn`, `ProbabilityTheory.IsLittleOpOn.mul_isBigOpOn`,
  `ProbabilityTheory.isBigOpOn_iff_inv_smul_one`,
  `ProbabilityTheory.isLittleOpOn_iff_inv_smul_one`, `ProbabilityTheory.isBigOpOn_mul_rate`,
  `ProbabilityTheory.isLittleOpOn_mul_rate`: algebraic calculus and rate rescaling.
* `ProbabilityTheory.isBigOpOn_one_of_integral_norm_le`,
  `ProbabilityTheory.isBigOp_one_of_integral_norm_le`,
  `ProbabilityTheory.isLittleOpOn_one_of_ae_tendsto_zero`,
  `ProbabilityTheory.isBigOp_one_of_aeStronglyMeasurable`,
  `ProbabilityTheory.isBigOpOn_one_of_ae_tendsto`,
  `ProbabilityTheory.isLittleOpOn_one_of_integral_norm_sq_tendsto_zero`,
  `ProbabilityTheory.IsBigOpOn.comp_lipschitz`, `ProbabilityTheory.IsLittleOpOn.comp_lipschitz`:
  convergence criteria and local Lipschitz composition.
* `ProbabilityTheory.exists_isBigOpOn_witness`,
  `ProbabilityTheory.exists_isBigOp_not_isLittleOp`: non-vacuity and sharpness witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### 1. Definitions and Bridges -/

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω] {F : Type*} [SeminormedAddCommGroup F]

/-- A sequence `X : ℕ → Ω → F` is $O_p(r)$ on an event `E` under `P` if for every `ε > 0`,
there exists `M > 0` such that `P {ω ∈ E | M * |r n ω| < ‖X n ω‖} < ENNReal.ofReal ε`
eventually. -/
@[expose] def IsBigOpOn (P : Measure Ω) (E : Set Ω) (X : ℕ → Ω → F)
    (r : ℕ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
    ∀ᶠ n in atTop, P {ω ∈ E | M * |r n ω| < ‖X n ω‖} < ENNReal.ofReal ε

/-- Function-level unfolding of `ProbabilityTheory.IsBigOpOn`. -/
theorem isBigOpOn_def (P : Measure Ω) (E : Set Ω) (X : ℕ → Ω → F) (r : ℕ → Ω → ℝ) :
    IsBigOpOn P E X r = (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ n in atTop, P {ω ∈ E | M * |r n ω| < ‖X n ω‖} < ENNReal.ofReal ε) := rfl

/-- Characterization of `ProbabilityTheory.IsBigOpOn`. -/
@[simp] theorem isBigOpOn_iff (P : Measure Ω) (E : Set Ω) (X : ℕ → Ω → F) (r : ℕ → Ω → ℝ) :
    IsBigOpOn P E X r ↔ ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ n in atTop, P {ω ∈ E | M * |r n ω| < ‖X n ω‖} < ENNReal.ofReal ε := Iff.rfl

/-- Under a finite measure, `IsBigOpOn` is equivalent to the `P.real` exceedance bound. -/
theorem isBigOpOn_iff_measureReal (P : Measure Ω) [IsFiniteMeasure P] (E : Set Ω)
    (X : ℕ → Ω → F) (r : ℕ → Ω → ℝ) :
    IsBigOpOn P E X r ↔ ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ n in atTop, P.real {ω ∈ E | M * |r n ω| < ‖X n ω‖} < ε := by
  simp only [isBigOpOn_iff, Measure.real, ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top P _)]

/-- A sequence `X : ℕ → Ω → F` is $O_p(r)$ under `P` if it is $O_p(r)$ on `Set.univ`. -/
@[expose] def IsBigOp (P : Measure Ω) (X : ℕ → Ω → F) (r : ℕ → Ω → ℝ) : Prop :=
  IsBigOpOn P Set.univ X r

/-- Function-level unfolding of `ProbabilityTheory.IsBigOp`. -/
theorem isBigOp_def (P : Measure Ω) (X : ℕ → Ω → F) (r : ℕ → Ω → ℝ) :
    IsBigOp P X r = IsBigOpOn P Set.univ X r := rfl

/-- Characterization of `ProbabilityTheory.IsBigOp`. -/
@[simp] theorem isBigOp_iff (P : Measure Ω) (X : ℕ → Ω → F) (r : ℕ → Ω → ℝ) :
    IsBigOp P X r ↔ ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ n in atTop, P {ω | M * |r n ω| < ‖X n ω‖} < ENNReal.ofReal ε := by
  simp [IsBigOp, IsBigOpOn]

/-- Under a finite measure, `IsBigOp` is equivalent to the `P.real` exceedance bound. -/
theorem isBigOp_iff_measureReal (P : Measure Ω) [IsFiniteMeasure P]
    (X : ℕ → Ω → F) (r : ℕ → Ω → ℝ) :
    IsBigOp P X r ↔ ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ n in atTop, P.real {ω | M * |r n ω| < ‖X n ω‖} < ε := by
  simpa [IsBigOp] using isBigOpOn_iff_measureReal P Set.univ X r

/-- A sequence `X : ℕ → Ω → F` is $o_p(r)$ on an event `E` under `P` if for every `ε > 0`,
`P {ω ∈ E | ε * |r n ω| < ‖X n ω‖} → 0` as `n → ∞`. -/
@[expose] def IsLittleOpOn (P : Measure Ω) (E : Set Ω) (X : ℕ → Ω → F)
    (r : ℕ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω ∈ E | ε * |r n ω| < ‖X n ω‖}) atTop (𝓝 0)

/-- Function-level unfolding of `ProbabilityTheory.IsLittleOpOn`. -/
theorem isLittleOpOn_def (P : Measure Ω) (E : Set Ω) (X : ℕ → Ω → F) (r : ℕ → Ω → ℝ) :
    IsLittleOpOn P E X r = (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P {ω ∈ E | ε * |r n ω| < ‖X n ω‖}) atTop (𝓝 0)) := rfl

/-- Characterization of `ProbabilityTheory.IsLittleOpOn`. -/
@[simp] theorem isLittleOpOn_iff (P : Measure Ω) (E : Set Ω) (X : ℕ → Ω → F) (r : ℕ → Ω → ℝ) :
    IsLittleOpOn P E X r ↔ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P {ω ∈ E | ε * |r n ω| < ‖X n ω‖}) atTop (𝓝 0) := Iff.rfl

/-- Under a finite measure, `IsLittleOpOn` is equivalent to `P.real` convergence to `0`. -/
theorem isLittleOpOn_iff_measureReal (P : Measure Ω) [IsFiniteMeasure P] (E : Set Ω)
    (X : ℕ → Ω → F) (r : ℕ → Ω → ℝ) :
    IsLittleOpOn P E X r ↔ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω ∈ E | ε * |r n ω| < ‖X n ω‖}) atTop (𝓝 0) := by
  simp only [isLittleOpOn_iff, Measure.real]
  exact forall₂_congr fun _ _ ↦
    (ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top P _) ENNReal.zero_ne_top).symm

/-- A sequence `X : ℕ → Ω → F` is $o_p(r)$ under `P` if it is $o_p(r)$ on `Set.univ`. -/
@[expose] def IsLittleOp (P : Measure Ω) (X : ℕ → Ω → F) (r : ℕ → Ω → ℝ) : Prop :=
  IsLittleOpOn P Set.univ X r

/-- Function-level unfolding of `ProbabilityTheory.IsLittleOp`. -/
theorem isLittleOp_def (P : Measure Ω) (X : ℕ → Ω → F) (r : ℕ → Ω → ℝ) :
    IsLittleOp P X r = IsLittleOpOn P Set.univ X r := rfl

/-- Characterization of `ProbabilityTheory.IsLittleOp`. -/
@[simp] theorem isLittleOp_iff (P : Measure Ω) (X : ℕ → Ω → F) (r : ℕ → Ω → ℝ) :
    IsLittleOp P X r ↔ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P {ω | ε * |r n ω| < ‖X n ω‖}) atTop (𝓝 0) := by
  simp [IsLittleOp, IsLittleOpOn]

/-- Under a finite measure, `IsLittleOp` is equivalent to `P.real` convergence to `0`. -/
theorem isLittleOp_iff_measureReal (P : Measure Ω) [IsFiniteMeasure P]
    (X : ℕ → Ω → F) (r : ℕ → Ω → ℝ) :
    IsLittleOp P X r ↔ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε * |r n ω| < ‖X n ω‖}) atTop (𝓝 0) := by
  simpa [IsLittleOp] using isLittleOpOn_iff_measureReal P Set.univ X r

/-- For real-valued sequences at rate `1` under a finite measure, `IsBigOp` coincides with
`IsStochBounded`. -/
theorem isBigOp_one_iff_isStochBounded (P : Measure Ω) [IsFiniteMeasure P] (X : ℕ → Ω → ℝ) :
    IsBigOp P X (fun _ _ ↦ (1 : ℝ)) ↔ IsStochBounded P X := by
  rw [isBigOp_iff_measureReal]
  simp [Real.norm_eq_abs]

/-- `IsLittleOp` at rate `1` coincides with convergence in measure to `0` (`TendstoInMeasure`). -/
theorem isLittleOp_one_iff_tendstoInMeasure_zero (P : Measure Ω) (X : ℕ → Ω → F) :
    IsLittleOp P X (fun _ _ ↦ (1 : ℝ)) ↔ TendstoInMeasure P X atTop (fun _ ↦ (0 : F)) := by
  rw [isLittleOp_iff]
  constructor
  · intro h ε hε
    obtain ⟨r, hr0, hr_pos, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    have hr : 0 < r := ENNReal.ofReal_pos.mp hr_pos
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h r hr)
      (fun _ ↦ zero_le) (fun n ↦ measure_mono fun ω hω ↦ ?_)
    simp only [Set.mem_ofPred_eq, edist_zero_right, ← ofReal_norm] at hω ⊢
    have hlt : ENNReal.ofReal r < ENNReal.ofReal ‖X n ω‖ := lt_of_lt_of_le hr_lt hω
    simpa [abs_one, mul_one] using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr0).mp hlt
  · intro h ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε))
      (fun _ ↦ zero_le) (fun n ↦ measure_mono fun ω hω ↦ ?_)
    simp only [Set.mem_ofPred_eq, abs_one, mul_one, edist_zero_right,
      ← ofReal_norm] at hω ⊢
    exact ENNReal.ofReal_le_ofReal hω.le

end Definitions

/-! ### 2. Basic Structural Properties and Algebraic Calculus -/

section BasicCalculus

variable {Ω : Type*} [MeasurableSpace Ω] {F : Type*} [SeminormedAddCommGroup F]

private theorem tendsto_zero_of_measureReal_eventually_lt {P : Measure Ω} {s : ℕ → Set Ω}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, P.real (s n) < δ) :
    Tendsto (fun n ↦ P.real (s n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h δ hδ)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hN n hn

private theorem measureReal_sep_le_add {P : Measure Ω} [IsFiniteMeasure P] {E : Set Ω}
    {p q₁ q₂ : Ω → Prop} (himp : ∀ ω ∈ E, p ω → q₁ ω ∨ q₂ ω) :
    P.real {ω ∈ E | p ω} ≤ P.real {ω ∈ E | q₁ ω} + P.real {ω ∈ E | q₂ ω} := by
  have hsub : {ω ∈ E | p ω} ⊆ {ω ∈ E | q₁ ω} ∪ {ω ∈ E | q₂ ω} := fun ω ⟨hωE, hωp⟩ ↦
    (himp ω hωE hωp).imp (fun h ↦ ⟨hωE, h⟩) (fun h ↦ ⟨hωE, h⟩)
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Every $o_p(r)$ sequence on `E` is $O_p(r)$ on `E`. -/
theorem IsLittleOpOn.isBigOpOn {P : Measure Ω} {E : Set Ω} {X : ℕ → Ω → F}
    {r : ℕ → Ω → ℝ} (hX : IsLittleOpOn P E X r) : IsBigOpOn P E X r := fun _ hε ↦
  ⟨1, zero_lt_one, (hX 1 zero_lt_one).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))⟩

/-- Every $o_p(r)$ sequence is $O_p(r)$. -/
theorem IsLittleOp.isBigOp {P : Measure Ω} {X : ℕ → Ω → F} {r : ℕ → Ω → ℝ}
    (hX : IsLittleOp P X r) : IsBigOp P X r := IsLittleOpOn.isBigOpOn hX

/-- Monotonicity of `IsBigOpOn` with respect to shrinking the event. -/
theorem IsBigOpOn.mono_event {P : Measure Ω} {E₁ E₂ : Set Ω}
    {X : ℕ → Ω → F} {r : ℕ → Ω → ℝ} (hX : IsBigOpOn P E₂ X r) (hE : E₁ ⊆ E₂) :
    IsBigOpOn P E₁ X r := fun ε hε ↦ by
  obtain ⟨M, hM, hEv⟩ := hX ε hε
  refine ⟨M, hM, hEv.mono fun n hn ↦ lt_of_le_of_lt (measure_mono ?_) hn⟩
  exact fun ω ⟨hωE, hlt⟩ ↦ ⟨hE hωE, hlt⟩

/-- Monotonicity of `IsLittleOpOn` with respect to shrinking the event. -/
theorem IsLittleOpOn.mono_event {P : Measure Ω} {E₁ E₂ : Set Ω}
    {X : ℕ → Ω → F} {r : ℕ → Ω → ℝ} (hX : IsLittleOpOn P E₂ X r) (hE : E₁ ⊆ E₂) :
    IsLittleOpOn P E₁ X r := fun ε hε ↦ by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hX ε hε)
    (fun _ ↦ zero_le) (fun n ↦ measure_mono ?_)
  exact fun ω ⟨hωE, hlt⟩ ↦ ⟨hE hωE, hlt⟩

/-- Global `IsBigOp` restricts to any event `E`. -/
theorem IsBigOp.isBigOpOn {P : Measure Ω} {X : ℕ → Ω → F}
    {r : ℕ → Ω → ℝ} (hX : IsBigOp P X r) (E : Set Ω) : IsBigOpOn P E X r :=
  IsBigOpOn.mono_event hX (subset_univ E)

/-- Global `IsLittleOp` restricts to any event `E`. -/
theorem IsLittleOp.isLittleOpOn {P : Measure Ω} {X : ℕ → Ω → F}
    {r : ℕ → Ω → ℝ} (hX : IsLittleOp P X r) (E : Set Ω) : IsLittleOpOn P E X r :=
  IsLittleOpOn.mono_event hX (subset_univ E)

/-- Pointwise eventual norm domination preserves `IsBigOpOn`. -/
theorem IsBigOpOn.of_norm_le {G : Type*} [SeminormedAddCommGroup G]
    {P : Measure Ω} {E : Set Ω}
    {X : ℕ → Ω → F} {Y : ℕ → Ω → G} {r : ℕ → Ω → ℝ}
    (hY : IsBigOpOn P E Y r) (hle : ∀ᶠ n in atTop, ∀ ω ∈ E, ‖X n ω‖ ≤ ‖Y n ω‖) :
    IsBigOpOn P E X r := fun ε hε ↦ by
  obtain ⟨M, hM, hEv⟩ := hY ε hε
  refine ⟨M, hM, (hEv.and hle).mono fun n ⟨hn, hle_n⟩ ↦ lt_of_le_of_lt (measure_mono ?_) hn⟩
  exact fun ω ⟨hωE, hlt⟩ ↦ ⟨hωE, lt_of_lt_of_le hlt (hle_n ω hωE)⟩

/-- Pointwise eventual norm domination preserves `IsLittleOpOn`. -/
theorem IsLittleOpOn.of_norm_le {G : Type*} [SeminormedAddCommGroup G]
    {P : Measure Ω} {E : Set Ω}
    {X : ℕ → Ω → F} {Y : ℕ → Ω → G} {r : ℕ → Ω → ℝ}
    (hY : IsLittleOpOn P E Y r) (hle : ∀ᶠ n in atTop, ∀ ω ∈ E, ‖X n ω‖ ≤ ‖Y n ω‖) :
    IsLittleOpOn P E X r := fun ε hε ↦ by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY ε hε)
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  refine hle.mono fun n hle_n ↦ measure_mono ?_
  exact fun ω ⟨hωE, hlt⟩ ↦ ⟨hωE, lt_of_lt_of_le hlt (hle_n ω hωE)⟩

/-- If `‖X n ω‖ ≤ C * |r n ω|` eventually on `E` for a constant `C > 0`, then `X` is
`IsBigOpOn P E X r`. -/
theorem IsBigOpOn.of_eventually_norm_le_const_mul {P : Measure Ω} {E : Set Ω}
    {X : ℕ → Ω → F} {r : ℕ → Ω → ℝ}
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ ω ∈ E, ‖X n ω‖ ≤ C * |r n ω|) :
    IsBigOpOn P E X r := by
  obtain ⟨C, hC, hEv⟩ := h
  refine fun ε hε ↦ ⟨C, hC, hEv.mono fun n hn ↦ ?_⟩
  have hempty : {ω ∈ E | C * |r n ω| < ‖X n ω‖} = ∅ := by
    ext ω; simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    exact fun hωE ↦ hn ω hωE
  rw [hempty, measure_empty]; exact ENNReal.ofReal_pos.mpr hε

/-- Every deterministic constant sequence is $O_p(1)$ on any event `E`. -/
theorem isBigOpOn_const (P : Measure Ω) (E : Set Ω) (c : F) :
    IsBigOpOn P E (fun _ _ ↦ c) (fun _ _ ↦ (1 : ℝ)) :=
  IsBigOpOn.of_eventually_norm_le_const_mul
    ⟨‖c‖ + 1, by positivity, Eventually.of_forall fun _ _ _ ↦ by simp⟩

/-- Every deterministic constant sequence is $O_p(1)$. -/
theorem isBigOp_const (P : Measure Ω) (c : F) :
    IsBigOp P (fun _ _ ↦ c) (fun _ _ ↦ (1 : ℝ)) := isBigOpOn_const P Set.univ c

/-- The identically zero sequence is $o_p(r)$ on any event `E` for every rate `r`. -/
theorem isLittleOpOn_zero (P : Measure Ω) (E : Set Ω) (r : ℕ → Ω → ℝ) :
    IsLittleOpOn P E (fun _ _ ↦ (0 : F)) r := fun ε hε ↦ by
  have hzero : ∀ n, P {ω ∈ E | ε * |r n ω| < ‖(0 : F)‖} = 0 := fun n ↦ by
    have hempty : {ω ∈ E | ε * |r n ω| < ‖(0 : F)‖} = ∅ := by
      ext ω; simp only [Set.mem_sep_iff, norm_zero, Set.mem_empty_iff_false, iff_false, not_and,
        not_lt]; intro _; positivity
    rw [hempty, measure_empty]
  simpa only [hzero] using tendsto_const_nhds

/-- The identically zero sequence is $o_p(r)$ for every rate `r`. -/
theorem isLittleOp_zero (P : Measure Ω) (r : ℕ → Ω → ℝ) :
    IsLittleOp P (fun _ _ ↦ (0 : F)) r := isLittleOpOn_zero P Set.univ r

/-- Sum of two $O_p(r)$ sequences on `E` is $O_p(r)$ on `E` under a finite measure. -/
theorem IsBigOpOn.add {P : Measure Ω} [IsFiniteMeasure P] {E : Set Ω}
    {X Y : ℕ → Ω → F} {r : ℕ → Ω → ℝ}
    (hX : IsBigOpOn P E X r) (hY : IsBigOpOn P E Y r) :
    IsBigOpOn P E (fun n ω ↦ X n ω + Y n ω) r := by
  rw [isBigOpOn_iff_measureReal] at hX hY ⊢
  intro ε hε
  obtain ⟨MX, hMX, hEvX⟩ := hX (ε / 2) (by positivity)
  obtain ⟨MY, hMY, hEvY⟩ := hY (ε / 2) (by positivity)
  refine ⟨MX + MY, by positivity, (hEvX.and hEvY).mono fun n ⟨hnX, hnY⟩ ↦ ?_⟩
  have hle : P.real {ω ∈ E | (MX + MY) * |r n ω| < ‖X n ω + Y n ω‖} ≤
      P.real {ω ∈ E | MX * |r n ω| < ‖X n ω‖} + P.real {ω ∈ E | MY * |r n ω| < ‖Y n ω‖} :=
    measureReal_sep_le_add fun ω _ hlt ↦ by
      by_contra h; rw [not_or, not_lt, not_lt] at h; linarith [norm_add_le (X n ω) (Y n ω)]
  linarith

/-- Sum of two $o_p(r)$ sequences on `E` is $o_p(r)$ on `E` under a finite measure. -/
theorem IsLittleOpOn.add {P : Measure Ω} [IsFiniteMeasure P] {E : Set Ω}
    {X Y : ℕ → Ω → F} {r : ℕ → Ω → ℝ}
    (hX : IsLittleOpOn P E X r) (hY : IsLittleOpOn P E Y r) :
    IsLittleOpOn P E (fun n ω ↦ X n ω + Y n ω) r := by
  rw [isLittleOpOn_iff_measureReal] at hX hY ⊢
  intro ε hε
  have hsum : Tendsto (fun n ↦ P.real {ω ∈ E | (ε / 2) * |r n ω| < ‖X n ω‖} +
      P.real {ω ∈ E | (ε / 2) * |r n ω| < ‖Y n ω‖}) atTop (𝓝 0) := by
    simpa using (hX (ε / 2) (by positivity)).add (hY (ε / 2) (by positivity))
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
  exact measureReal_sep_le_add fun ω _ hlt ↦ by
    by_contra h; rw [not_or, not_lt, not_lt] at h; linarith [norm_add_le (X n ω) (Y n ω)]

/-- Negation preserves `IsBigOpOn`. -/
theorem IsBigOpOn.neg {P : Measure Ω} {E : Set Ω} {X : ℕ → Ω → F}
    {r : ℕ → Ω → ℝ} (hX : IsBigOpOn P E X r) : IsBigOpOn P E (fun n ω ↦ -X n ω) r := by
  simpa only [isBigOpOn_iff, norm_neg] using hX

/-- Negation preserves `IsLittleOpOn`. -/
theorem IsLittleOpOn.neg {P : Measure Ω} {E : Set Ω} {X : ℕ → Ω → F}
    {r : ℕ → Ω → ℝ} (hX : IsLittleOpOn P E X r) : IsLittleOpOn P E (fun n ω ↦ -X n ω) r := by
  simpa only [isLittleOpOn_iff, norm_neg] using hX

/-- Difference of two $O_p(r)$ sequences on `E` is $O_p(r)$ on `E` under a finite measure. -/
theorem IsBigOpOn.sub {P : Measure Ω} [IsFiniteMeasure P] {E : Set Ω}
    {X Y : ℕ → Ω → F} {r : ℕ → Ω → ℝ}
    (hX : IsBigOpOn P E X r) (hY : IsBigOpOn P E Y r) :
    IsBigOpOn P E (fun n ω ↦ X n ω - Y n ω) r := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- Difference of two $o_p(r)$ sequences on `E` is $o_p(r)$ on `E` under a finite measure. -/
theorem IsLittleOpOn.sub {P : Measure Ω} [IsFiniteMeasure P] {E : Set Ω}
    {X Y : ℕ → Ω → F} {r : ℕ → Ω → ℝ}
    (hX : IsLittleOpOn P E X r) (hY : IsLittleOpOn P E Y r) :
    IsLittleOpOn P E (fun n ω ↦ X n ω - Y n ω) r := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

section NormedSpaceCalculus

variable [NormedSpace ℝ F]

/-- Deterministic scalar multiplication preserves `IsBigOpOn`. -/
theorem IsBigOpOn.smul {P : Measure Ω} {E : Set Ω} {X : ℕ → Ω → F}
    {r : ℕ → Ω → ℝ} (hX : IsBigOpOn P E X r) (c : ℝ) :
    IsBigOpOn P E (fun n ω ↦ c • X n ω) r := by
  by_cases hc : c = 0
  · subst hc; simpa only [zero_smul] using (isLittleOpOn_zero P E r).isBigOpOn
  · intro ε hε
    obtain ⟨M, hM, hEv⟩ := hX ε hε
    refine ⟨|c| * M, mul_pos (abs_pos.2 hc) hM, hEv.mono fun n hn ↦ ?_⟩
    have heq : {ω ∈ E | |c| * M * |r n ω| < ‖c • X n ω‖} =
        {ω ∈ E | M * |r n ω| < ‖X n ω‖} := by
      ext ω; simp only [Set.mem_sep_iff, norm_smul, Real.norm_eq_abs, mul_assoc]
      exact and_congr_right fun _ ↦ mul_lt_mul_iff_right₀ (abs_pos.2 hc)
    rwa [heq]

/-- Deterministic scalar multiplication preserves `IsLittleOpOn`. -/
theorem IsLittleOpOn.smul {P : Measure Ω} {E : Set Ω} {X : ℕ → Ω → F}
    {r : ℕ → Ω → ℝ} (hX : IsLittleOpOn P E X r) (c : ℝ) :
    IsLittleOpOn P E (fun n ω ↦ c • X n ω) r := by
  by_cases hc : c = 0
  · subst hc; simpa only [zero_smul] using isLittleOpOn_zero P E r
  · intro ε hε
    have hc_pos : 0 < |c| := abs_pos.2 hc
    have hset : ∀ n, {ω ∈ E | ε * |r n ω| < ‖c • X n ω‖} =
        {ω ∈ E | (ε / |c|) * |r n ω| < ‖X n ω‖} := fun n ↦ by
      ext ω; simp only [Set.mem_sep_iff, norm_smul, Real.norm_eq_abs]
      exact and_congr_right fun _ ↦ by rw [div_mul_eq_mul_div, div_lt_iff₀' hc_pos]
    simpa only [hset] using hX (ε / |c|) (div_pos hε hc_pos)

private theorem smul_exceed_le_add {P : Measure Ω} [IsFiniteMeasure P] {E : Set Ω}
    {a : Ω → ℝ} {X : Ω → F} {r₁ r₂ : Ω → ℝ} {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) :
    P.real {ω ∈ E | M₁ * M₂ * |r₁ ω * r₂ ω| < ‖a ω • X ω‖} ≤
      P.real {ω ∈ E | M₁ * |r₁ ω| < ‖a ω‖} + P.real {ω ∈ E | M₂ * |r₂ ω| < ‖X ω‖} :=
  measureReal_sep_le_add fun ω _ hlt ↦ by
    by_contra h
    rw [not_or, not_lt, not_lt] at h
    have hmul : ‖a ω‖ * ‖X ω‖ ≤ (M₁ * |r₁ ω|) * (M₂ * |r₂ ω|) :=
      mul_le_mul h.1 h.2 (norm_nonneg _) (by positivity)
    rw [norm_smul, abs_mul] at hlt; linarith

/-- Product of a real $O_p(r_1)$ sequence with a vector $O_p(r_2)$ sequence is
$O_p(r_1 r_2)$ on `E`. -/
theorem IsBigOpOn.smul_isBigOpOn {P : Measure Ω} [IsFiniteMeasure P] {E : Set Ω}
    {a : ℕ → Ω → ℝ} {X : ℕ → Ω → F} {r₁ r₂ : ℕ → Ω → ℝ}
    (ha : IsBigOpOn P E a r₁) (hX : IsBigOpOn P E X r₂) :
    IsBigOpOn P E (fun n ω ↦ a n ω • X n ω) (fun n ω ↦ r₁ n ω * r₂ n ω) := by
  rw [isBigOpOn_iff_measureReal] at ha hX ⊢
  intro ε hε
  obtain ⟨M₁, hM₁, hEv₁⟩ := ha (ε / 2) (by positivity)
  obtain ⟨M₂, hM₂, hEv₂⟩ := hX (ε / 2) (by positivity)
  refine ⟨M₁ * M₂, mul_pos hM₁ hM₂, (hEv₁.and hEv₂).mono fun n ⟨hn₁, hn₂⟩ ↦ ?_⟩
  have hle := smul_exceed_le_add (P := P) (E := E) (a := a n) (X := X n)
    (r₁ := r₁ n) (r₂ := r₂ n) (M₂ := M₂) hM₁.le
  linarith

/-- Product of a real $O_p(r_1)$ sequence with a vector $o_p(r_2)$ sequence is
$o_p(r_1 r_2)$ on `E`. -/
theorem IsBigOpOn.smul_isLittleOpOn {P : Measure Ω} [IsFiniteMeasure P] {E : Set Ω}
    {a : ℕ → Ω → ℝ} {X : ℕ → Ω → F} {r₁ r₂ : ℕ → Ω → ℝ}
    (ha : IsBigOpOn P E a r₁) (hX : IsLittleOpOn P E X r₂) :
    IsLittleOpOn P E (fun n ω ↦ a n ω • X n ω) (fun n ω ↦ r₁ n ω * r₂ n ω) := by
  rw [isBigOpOn_iff_measureReal] at ha
  rw [isLittleOpOn_iff_measureReal] at hX ⊢
  intro ε hε
  refine tendsto_zero_of_measureReal_eventually_lt fun δ hδ ↦ ?_
  obtain ⟨M, hM, hEv₁⟩ := ha (δ / 2) (by positivity)
  have hEv₂ : ∀ᶠ n in atTop, P.real {ω ∈ E | (ε / M) * |r₂ n ω| < ‖X n ω‖} < δ / 2 :=
    (hX (ε / M) (div_pos hε hM)).eventually (gt_mem_nhds (by positivity))
  refine (hEv₁.and hEv₂).mono fun n ⟨hn₁, hn₂⟩ ↦ ?_
  have hle := smul_exceed_le_add (P := P) (E := E) (a := a n) (X := X n)
    (r₁ := r₁ n) (r₂ := r₂ n) (M₂ := ε / M) hM.le
  rw [mul_div_cancel₀ ε hM.ne'] at hle; linarith

/-- Product of a real $o_p(r_1)$ sequence with a vector $O_p(r_2)$ sequence is
$o_p(r_1 r_2)$ on `E`. -/
theorem IsLittleOpOn.smul_isBigOpOn {P : Measure Ω} [IsFiniteMeasure P] {E : Set Ω}
    {a : ℕ → Ω → ℝ} {X : ℕ → Ω → F} {r₁ r₂ : ℕ → Ω → ℝ}
    (ha : IsLittleOpOn P E a r₁) (hX : IsBigOpOn P E X r₂) :
    IsLittleOpOn P E (fun n ω ↦ a n ω • X n ω) (fun n ω ↦ r₁ n ω * r₂ n ω) := by
  rw [isLittleOpOn_iff_measureReal] at ha ⊢
  rw [isBigOpOn_iff_measureReal] at hX
  intro ε hε
  refine tendsto_zero_of_measureReal_eventually_lt fun δ hδ ↦ ?_
  obtain ⟨M, hM, hEv₂⟩ := hX (δ / 2) (by positivity)
  have hEv₁ : ∀ᶠ n in atTop, P.real {ω ∈ E | (ε / M) * |r₁ n ω| < ‖a n ω‖} < δ / 2 :=
    (ha (ε / M) (div_pos hε hM)).eventually (gt_mem_nhds (by positivity))
  refine (hEv₁.and hEv₂).mono fun n ⟨hn₁, hn₂⟩ ↦ ?_
  have hle := smul_exceed_le_add (P := P) (E := E) (a := a n) (X := X n)
    (r₁ := r₁ n) (r₂ := r₂ n) (M₂ := M) (div_pos hε hM).le
  rw [div_mul_cancel₀ ε hM.ne'] at hle; linarith

/-- Scalar product of two real $O_p$ sequences: $O_p(r_1) \cdot O_p(r_2) = O_p(r_1 r_2)$. -/
theorem IsBigOpOn.mul {P : Measure Ω} [IsFiniteMeasure P] {E : Set Ω}
    {a b r₁ r₂ : ℕ → Ω → ℝ} (ha : IsBigOpOn P E a r₁) (hb : IsBigOpOn P E b r₂) :
    IsBigOpOn P E (fun n ω ↦ a n ω * b n ω) (fun n ω ↦ r₁ n ω * r₂ n ω) :=
  ha.smul_isBigOpOn hb

/-- Scalar product $O_p(r_1) \cdot o_p(r_2) = o_p(r_1 r_2)$ for real-valued sequences. -/
theorem IsBigOpOn.mul_isLittleOpOn {P : Measure Ω} [IsFiniteMeasure P] {E : Set Ω}
    {a b r₁ r₂ : ℕ → Ω → ℝ} (ha : IsBigOpOn P E a r₁) (hb : IsLittleOpOn P E b r₂) :
    IsLittleOpOn P E (fun n ω ↦ a n ω * b n ω) (fun n ω ↦ r₁ n ω * r₂ n ω) :=
  ha.smul_isLittleOpOn hb

/-- Scalar product $o_p(r_1) \cdot O_p(r_2) = o_p(r_1 r_2)$ for real-valued sequences. -/
theorem IsLittleOpOn.mul_isBigOpOn {P : Measure Ω} [IsFiniteMeasure P] {E : Set Ω}
    {a b r₁ r₂ : ℕ → Ω → ℝ} (ha : IsLittleOpOn P E a r₁) (hb : IsBigOpOn P E b r₂) :
    IsLittleOpOn P E (fun n ω ↦ a n ω * b n ω) (fun n ω ↦ r₁ n ω * r₂ n ω) :=
  ha.smul_isBigOpOn hb

omit [MeasurableSpace Ω] in
private theorem inv_smul_exceed_eq {E : Set Ω} {X : ℕ → Ω → F} {r : ℕ → Ω → ℝ}
    (hr : ∀ᶠ n in atTop, ∀ ω ∈ E, r n ω ≠ 0) (c : ℝ) :
    ∀ᶠ n in atTop, {ω ∈ E | c * |r n ω| < ‖X n ω‖} =
      {ω ∈ E | c * |(1 : ℝ)| < ‖(r n ω)⁻¹ • X n ω‖} :=
  hr.mono fun n hn ↦ by
    ext ω; simp only [Set.mem_sep_iff, abs_one, mul_one, norm_smul, Real.norm_eq_abs, abs_inv]
    exact and_congr_right fun hωE ↦ by rw [inv_mul_eq_div, lt_div_iff₀ (abs_pos.2 (hn ω hωE))]

/-- Rate rescaling for `IsBigOpOn`: when `r n ω ≠ 0` eventually on `E`, `X` is $O_p(r)$ on
`E` if and only if `(r n ω)⁻¹ • X n ω` is $O_p(1)$ on `E`. -/
theorem isBigOpOn_iff_inv_smul_one {P : Measure Ω} {E : Set Ω}
    {X : ℕ → Ω → F} {r : ℕ → Ω → ℝ} (hr : ∀ᶠ n in atTop, ∀ ω ∈ E, r n ω ≠ 0) :
    IsBigOpOn P E X r ↔ IsBigOpOn P E (fun n ω ↦ (r n ω)⁻¹ • X n ω) (fun _ _ ↦ (1 : ℝ)) := by
  constructor <;> intro hX ε hε <;> obtain ⟨M, hM, hEv⟩ := hX ε hε
  · exact ⟨M, hM, (hEv.and (inv_smul_exceed_eq hr M)).mono fun _ ⟨hn, heq⟩ ↦ heq ▸ hn⟩
  · exact ⟨M, hM, (hEv.and (inv_smul_exceed_eq hr M)).mono fun _ ⟨hn, heq⟩ ↦ heq.symm ▸ hn⟩

/-- Rate rescaling for `IsLittleOpOn`: when `r n ω ≠ 0` eventually on `E`, `X` is $o_p(r)$ on
`E` if and only if `(r n ω)⁻¹ • X n ω` is $o_p(1)$ on `E`. -/
theorem isLittleOpOn_iff_inv_smul_one {P : Measure Ω} {E : Set Ω}
    {X : ℕ → Ω → F} {r : ℕ → Ω → ℝ} (hr : ∀ᶠ n in atTop, ∀ ω ∈ E, r n ω ≠ 0) :
    IsLittleOpOn P E X r ↔
      IsLittleOpOn P E (fun n ω ↦ (r n ω)⁻¹ • X n ω) (fun _ _ ↦ (1 : ℝ)) := by
  constructor <;> intro hX ε hε
  · exact (hX ε hε).congr' ((inv_smul_exceed_eq hr ε).mono fun _ heq ↦ congrArg P heq)
  · exact (hX ε hε).congr' ((inv_smul_exceed_eq hr ε).mono fun _ heq ↦ congrArg P heq.symm)

omit [MeasurableSpace Ω] in
private theorem mul_rate_exceed_subset {E : Set Ω} {X : Ω → F} {r s : Ω → ℝ} {c : ℝ} :
    {ω ∈ E | c * |s ω * r ω| < ‖s ω • X ω‖} ⊆ {ω ∈ E | c * |r ω| < ‖X ω‖} := by
  intro ω ⟨hωE, hωlt⟩
  refine ⟨hωE, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_mul] at hωlt
  by_cases hs : s ω = 0
  · simp [hs] at hωlt
  · exact lt_of_mul_lt_mul_left (by linarith : |s ω| * (c * |r ω|) < |s ω| * ‖X ω‖) (abs_nonneg _)

/-- Multiplying both a sequence and its rate by any random scalar `s` preserves `IsBigOpOn`. -/
theorem isBigOpOn_mul_rate {P : Measure Ω} {E : Set Ω}
    {X : ℕ → Ω → F} {r s : ℕ → Ω → ℝ} (hX : IsBigOpOn P E X r) :
    IsBigOpOn P E (fun n ω ↦ s n ω • X n ω) (fun n ω ↦ s n ω * r n ω) := fun ε hε ↦ by
  obtain ⟨M, hM, hEv⟩ := hX ε hε
  exact ⟨M, hM, hEv.mono fun _ hn ↦ lt_of_le_of_lt (measure_mono mul_rate_exceed_subset) hn⟩

/-- Multiplying both a sequence and its rate by any random scalar `s` preserves `IsLittleOpOn`. -/
theorem isLittleOpOn_mul_rate {P : Measure Ω} {E : Set Ω}
    {X : ℕ → Ω → F} {r s : ℕ → Ω → ℝ} (hX : IsLittleOpOn P E X r) :
    IsLittleOpOn P E (fun n ω ↦ s n ω • X n ω) (fun n ω ↦ s n ω * r n ω) := fun ε hε ↦
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hX ε hε)
    (fun _ ↦ zero_le) (fun _ ↦ measure_mono mul_rate_exceed_subset)

end NormedSpaceCalculus

end BasicCalculus

/-! ### 3. Convergence Criteria and Local Lipschitz Composition -/

section ConvergenceCriteria

variable {Ω : Type*} [MeasurableSpace Ω] {F : Type*} [SeminormedAddCommGroup F]

private theorem integrable_norm_of_integrable {P : Measure Ω} {f : Ω → F} (hf : Integrable f P) :
    Integrable (fun ω ↦ ‖f ω‖) P :=
  ⟨hf.aestronglyMeasurable.norm, by
    simpa [HasFiniteIntegral, eNorm_norm] using hf.hasFiniteIntegral⟩

/-- **Markov criterion for $O_p(1)$ on an event**: if `X n` is integrable and
`∫ ω, ‖X n ω‖ ∂P ≤ B` eventually, then `X` is $O_p(1)$ on any event `E`. -/
theorem isBigOpOn_one_of_integral_norm_le {P : Measure Ω} [IsFiniteMeasure P] {E : Set Ω}
    (X : ℕ → Ω → F) {B : ℝ}
    (hB : ∀ᶠ n in atTop, Integrable (X n) P ∧ ∫ ω, ‖X n ω‖ ∂P ≤ B) :
    IsBigOpOn P E X (fun _ _ ↦ (1 : ℝ)) := by
  rw [isBigOpOn_iff_measureReal]
  intro ε hε
  have hB0 : 0 ≤ B := by
    obtain ⟨n, _, hn2⟩ := hB.exists
    exact (integral_nonneg fun ω ↦ norm_nonneg (X n ω)).trans hn2
  refine ⟨(B + 1) / ε, by positivity, hB.mono fun n ⟨hint, hle⟩ ↦ ?_⟩
  have hM_pos : 0 < (B + 1) / ε := by positivity
  have hint_norm : Integrable (fun ω ↦ ‖X n ω‖) P := integrable_norm_of_integrable hint
  have hsub : {ω ∈ E | (B + 1) / ε * |(1 : ℝ)| < ‖X n ω‖} ⊆ {ω | (B + 1) / ε ≤ ‖X n ω‖} :=
    fun ω ⟨_, hlt⟩ ↦ by simp only [abs_one, mul_one] at hlt; exact hlt.le
  have hmarkov : P.real {ω | (B + 1) / ε ≤ ‖X n ω‖} ≤ (∫ ω, ‖X n ω‖ ∂P) / ((B + 1) / ε) :=
    (le_div_iff₀' hM_pos).2 <|
      mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        hint_norm ((B + 1) / ε)
  have hdiv : (∫ ω, ‖X n ω‖ ∂P) / ((B + 1) / ε) ≤ B / ((B + 1) / ε) :=
    div_le_div_of_nonneg_right hle hM_pos.le
  have hstrict : B / ((B + 1) / ε) < ε := by
    rw [div_div_eq_mul_div, div_lt_iff₀ (by positivity : 0 < B + 1)]; nlinarith
  have hne : P {ω | (B + 1) / ε ≤ ‖X n ω‖} ≠ ⊤ := (hint_norm.measure_ge_lt_top hM_pos).ne
  exact (measureReal_mono hsub hne).trans_lt (hmarkov.trans_lt (hdiv.trans_lt hstrict))

/-- **Markov criterion for global $O_p(1)$**: if `X n` is integrable and
`∫ ω, ‖X n ω‖ ∂P ≤ B` eventually, then `X` is $O_p(1)$. -/
theorem isBigOp_one_of_integral_norm_le {P : Measure Ω} [IsFiniteMeasure P] (X : ℕ → Ω → F) {B : ℝ}
    (hB : ∀ᶠ n in atTop, Integrable (X n) P ∧ ∫ ω, ‖X n ω‖ ∂P ≤ B) :
    IsBigOp P X (fun _ _ ↦ (1 : ℝ)) := isBigOpOn_one_of_integral_norm_le X hB

/-- **$L^2$ convergence implies $o_p(1)$ on any event**: if `‖X n ·‖ ^ 2` is eventually
integrable and `∫ ω, ‖X n ω‖ ^ 2 ∂P → 0`, then `X` is $o_p(1)$ on `E`. -/
theorem isLittleOpOn_one_of_integral_norm_sq_tendsto_zero {P : Measure Ω} [IsFiniteMeasure P]
    {E : Set Ω} {X : ℕ → Ω → F}
    (hint : ∀ᶠ n in atTop, Integrable (fun ω ↦ ‖X n ω‖ ^ 2) P)
    (hlim : Tendsto (fun n ↦ ∫ ω, ‖X n ω‖ ^ 2 ∂P) atTop (𝓝 0)) :
    IsLittleOpOn P E X (fun _ _ ↦ (1 : ℝ)) := by
  rw [isLittleOpOn_iff_measureReal]
  intro ε hε
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hdiv : Tendsto (fun n ↦ (∫ ω, ‖X n ω‖ ^ 2 ∂P) / ε ^ 2) atTop (𝓝 0) := by
    simpa using hlim.div_const (ε ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hdiv
  refine hint.mono fun n hn ↦ ?_
  have hsub : {ω ∈ E | ε * |(1 : ℝ)| < ‖X n ω‖} ⊆ {ω | ε ^ 2 ≤ ‖X n ω‖ ^ 2} :=
    fun ω ⟨_, hlt⟩ ↦ by
      simp only [abs_one, mul_one] at hlt; exact (sq_le_sq₀ hε.le (norm_nonneg _)).2 hlt.le
  have hmarkov : P.real {ω | ε ^ 2 ≤ ‖X n ω‖ ^ 2} ≤ (∫ ω, ‖X n ω‖ ^ 2 ∂P) / ε ^ 2 :=
    (le_div_iff₀' hε2).2 <|
      mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hn (ε ^ 2)
  exact (measureReal_mono hsub (hn.measure_ge_lt_top hε2).ne).trans hmarkov

/-- **Almost-sure convergence to `0` on an event implies $o_p(1)$ on that event**: on a
finite measure space, if each `X n` is a.e. strongly measurable and `X n ω → 0` for a.e.
`ω ∈ E`, then `X` is $o_p(1)$ on `E` (without requiring `E` to be measurable). -/
theorem isLittleOpOn_one_of_ae_tendsto_zero {P : Measure Ω} [IsFiniteMeasure P]
    {E : Set Ω} {X : ℕ → Ω → F}
    (hmeas : ∀ n, AEStronglyMeasurable (X n) P)
    (hae : ∀ᵐ ω ∂P, ω ∈ E → Tendsto (fun n ↦ X n ω) atTop (𝓝 0)) :
    IsLittleOpOn P E X (fun _ _ ↦ (1 : ℝ)) := by
  rw [isLittleOpOn_iff_measureReal]
  let Y : ℕ → Ω → F := fun n ↦ (hmeas n).mk (X n)
  have hgood : ∀ᵐ ω ∂P, (∀ n, X n ω = Y n ω) ∧
      (ω ∈ E → Tendsto (fun n ↦ X n ω) atTop (𝓝 0)) :=
    (ae_all_iff.2 fun n ↦ (hmeas n).ae_eq_mk).and hae
  let N : Set Ω :=
    {ω | ¬ ((∀ n, X n ω = Y n ω) ∧ (ω ∈ E → Tendsto (fun n ↦ X n ω) atTop (𝓝 0)))}
  have hPN : P N = 0 := by simpa [N, ae_iff] using hgood
  intro ε hε
  let U : ℕ → Set Ω := fun k ↦ ⋃ n ≥ k, {ω | ε < ‖Y n ω‖}
  have hU_meas : ∀ k, MeasurableSet (U k) := fun k ↦
    MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦
      measurableSet_lt measurable_const (hmeas n).stronglyMeasurable_mk.norm.measurable
  have hU_anti : Antitone U := fun k₁ k₂ hk ↦
    Set.iUnion₂_subset fun n hn ↦ Set.subset_iUnion₂_of_subset n (hk.trans hn) subset_rfl
  have hInter_sub : (⋂ k, U k) ∩ E ⊆ N := by
    intro ω ⟨hωU, hωE⟩
    by_contra hωN
    have hnot : (∀ n, X n ω = Y n ω) ∧ (ω ∈ E → Tendsto (fun n ↦ X n ω) atTop (𝓝 0)) := by
      simpa [N] using hωN
    have hlim : Tendsto (fun n ↦ ‖Y n ω‖) atTop (𝓝 0) := by
      have hYlim : Tendsto (fun n ↦ Y n ω) atTop (𝓝 0) := by
        simpa only [← hnot.1] using hnot.2 hωE
      simpa using hYlim.norm
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
    obtain ⟨n, hnK, hlt⟩ := Set.mem_iUnion₂.1 ((Set.mem_iInter.1 hωU) K)
    exact not_lt_of_ge (hK n hnK).le hlt
  have hQ_tendsto : Tendsto (fun k ↦ (P.restrict E) (U k)) atTop (𝓝 0) := by
    have hzero : (P.restrict E) (⋂ k, U k) = 0 := by
      rw [Measure.restrict_apply (MeasurableSet.iInter hU_meas)]
      exact measure_mono_null hInter_sub hPN
    simpa [Function.comp_def, hzero] using tendsto_measure_iInter_atTop
      (fun k ↦ (hU_meas k).nullMeasurableSet) hU_anti ⟨0, measure_ne_top (P.restrict E) _⟩
  have hQ_real : Tendsto (fun k ↦ ((P.restrict E) (U k)).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hQ_tendsto
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hQ_real
  have hsub : {ω ∈ E | ε * |(1 : ℝ)| < ‖X n ω‖} ⊆ (U n ∩ E) ∪ N := by
    intro ω ⟨hωE, hlt⟩
    simp only [abs_one, mul_one] at hlt
    by_cases hωN : ω ∈ N
    · exact Or.inr hωN
    · left
      have hnot : (∀ m, X m ω = Y m ω) ∧ (ω ∈ E → Tendsto (fun m ↦ X m ω) atTop (𝓝 0)) := by
        simpa [N] using hωN
      exact ⟨Set.mem_iUnion₂.2 ⟨n, le_rfl, by simpa [← hnot.1 n] using hlt⟩, hωE⟩
  have hle : P {ω ∈ E | ε * |(1 : ℝ)| < ‖X n ω‖} ≤ (P.restrict E) (U n) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans_eq
      (by rw [hPN, add_zero, Measure.restrict_apply (hU_meas n)]))
  exact ENNReal.toReal_mono (measure_ne_top _ _) hle

/-- Every single a.e. strongly measurable random variable on a finite measure space is
tight, i.e., $O_p(1)$ as a constant sequence. -/
theorem isBigOp_one_of_aeStronglyMeasurable {P : Measure Ω} [IsFiniteMeasure P]
    {L : Ω → F} (hL : AEStronglyMeasurable L P) :
    IsBigOp P (fun _ ω ↦ L ω) (fun _ _ ↦ (1 : ℝ)) := by
  let L' : Ω → F := hL.mk L
  let A : ℕ → Set Ω := fun k ↦ {ω | (k : ℝ) < ‖L' ω‖}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
    measurableSet_lt measurable_const hL.stronglyMeasurable_mk.norm.measurable
  have hA_anti : Antitone A := fun k₁ k₂ hk ω (hω : (k₂ : ℝ) < ‖L' ω‖) ↦
    show (k₁ : ℝ) < ‖L' ω‖ from lt_of_le_of_lt (Nat.cast_le.2 hk) hω
  have hA_inter : ⋂ k : ℕ, A k = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, A,
      Set.mem_ofPred_eq, not_lt]
    obtain ⟨k, hk⟩ := exists_nat_gt ‖L' ω‖; exact ⟨k, hk.le⟩
  have hlim : Tendsto (fun k ↦ P (A k)) atTop (𝓝 0) := by
    simpa [Function.comp_def, hA_inter] using
      tendsto_measure_iInter_atTop (fun k ↦ (hA_meas k).nullMeasurableSet) hA_anti
        ⟨0, measure_ne_top _ _⟩
  have hlim_real : Tendsto (fun k ↦ P.real (A k)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Measure.real] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  rw [isBigOp_iff_measureReal]
  intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hlim_real.eventually (gt_mem_nhds hε))
  refine ⟨(K + 1 : ℕ), by positivity, Eventually.of_forall fun _ ↦ ?_⟩
  have hae_set : ({ω | ((K + 1 : ℕ) : ℝ) * |(1 : ℝ)| < ‖L ω‖} : Set Ω) =ᵐ[P] A (K + 1) := by
    filter_upwards [hL.ae_eq_mk] with ω hω; simp [A, L', hω]
  rw [measureReal_congr hae_set]; exact hK (K + 1) (Nat.le_succ K)

/-- **Almost-sure convergence on an event implies $O_p(1)$ on that event**: on a finite
measure space, if `X n` and `L` are a.e. strongly measurable and `X n ω → L ω` for a.e.
`ω ∈ E`, then `X` is $O_p(1)$ on `E`. -/
theorem isBigOpOn_one_of_ae_tendsto {P : Measure Ω} [IsFiniteMeasure P]
    {E : Set Ω} {X : ℕ → Ω → F} {L : Ω → F}
    (hmeas : ∀ n, AEStronglyMeasurable (X n) P) (hL : AEStronglyMeasurable L P)
    (hae : ∀ᵐ ω ∂P, ω ∈ E → Tendsto (fun n ↦ X n ω) atTop (𝓝 (L ω))) :
    IsBigOpOn P E X (fun _ _ ↦ (1 : ℝ)) := by
  have hdiff_o : IsLittleOpOn P E (fun n ω ↦ X n ω - L ω) (fun _ _ ↦ (1 : ℝ)) := by
    refine isLittleOpOn_one_of_ae_tendsto_zero (fun n ↦ (hmeas n).sub hL) ?_
    filter_upwards [hae] with ω hω hωE; simpa [sub_self] using (hω hωE).sub_const (L ω)
  have hL_O : IsBigOpOn P E (fun _ ω ↦ L ω) (fun _ _ ↦ (1 : ℝ)) :=
    (isBigOp_one_of_aeStronglyMeasurable hL).isBigOpOn E
  simpa only [sub_add_cancel] using hdiff_o.isBigOpOn.add hL_O

private theorem comp_lipschitz_exceed_le_add {G : Type*} [SeminormedAddCommGroup G]
    {P : Measure Ω} [IsFiniteMeasure P] {E : Set Ω} {X : Ω → F} {r : Ω → ℝ} {f : F → G}
    {C δ K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hf : ∀ x : F, ‖x‖ ≤ δ → ‖f x‖ ≤ C * ‖x‖) :
    P.real {ω ∈ E | (C + 1) * K * |r ω| < ‖f (X ω)‖} ≤
      P.real {ω ∈ E | δ * |(1 : ℝ)| < ‖X ω‖} + P.real {ω ∈ E | K * |r ω| < ‖X ω‖} :=
  measureReal_sep_le_add fun ω _ hlt ↦ by
    by_contra h
    rw [not_or, not_lt, not_lt, abs_one, mul_one] at h
    have hfx : ‖f (X ω)‖ ≤ C * ‖X ω‖ := hf (X ω) h.1
    have hle1 : C * ‖X ω‖ ≤ C * (K * |r ω|) := mul_le_mul_of_nonneg_left h.2 hC
    have hnonneg : 0 ≤ K * |r ω| := by positivity
    nlinarith

/-- **Local Lipschitz preservation for $O_p$**: if `‖f x‖ ≤ C * ‖x‖` whenever `‖x‖ ≤ δ`
(with `0 ≤ C` and `0 < δ`), and `X` is both $o_p(1)$ and $O_p(r)$ on `E`, then `f ∘ X` is
$O_p(r)$ on `E`. -/
theorem IsBigOpOn.comp_lipschitz {G : Type*} [SeminormedAddCommGroup G]
    {P : Measure Ω} [IsFiniteMeasure P] {E : Set Ω}
    {X : ℕ → Ω → F} {r : ℕ → Ω → ℝ} {f : F → G} {C δ : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hf : ∀ x : F, ‖x‖ ≤ δ → ‖f x‖ ≤ C * ‖x‖)
    (hXo : IsLittleOpOn P E X (fun _ _ ↦ (1 : ℝ))) (hXO : IsBigOpOn P E X r) :
    IsBigOpOn P E (fun n ω ↦ f (X n ω)) r := by
  rw [isBigOpOn_iff_measureReal] at hXO ⊢
  rw [isLittleOpOn_iff_measureReal] at hXo
  intro ε hε
  obtain ⟨M, hM, hEvO⟩ := hXO (ε / 2) (by positivity)
  have hEvo : ∀ᶠ n in atTop, P.real {ω ∈ E | δ * |(1 : ℝ)| < ‖X n ω‖} < ε / 2 :=
    (hXo δ hδ).eventually (gt_mem_nhds (by positivity))
  refine ⟨(C + 1) * M, by positivity, (hEvo.and hEvO).mono fun n ⟨hno, hnO⟩ ↦ ?_⟩
  exact (comp_lipschitz_exceed_le_add hC hM.le hf).trans_lt
    ((add_lt_add hno hnO).trans_eq (add_halves ε))

/-- **Local Lipschitz preservation for $o_p$**: if `‖f x‖ ≤ C * ‖x‖` whenever `‖x‖ ≤ δ`
(with `0 ≤ C` and `0 < δ`), and `X` is both $o_p(1)$ and $o_p(r)$ on `E`, then `f ∘ X` is
$o_p(r)$ on `E`. -/
theorem IsLittleOpOn.comp_lipschitz {G : Type*} [SeminormedAddCommGroup G]
    {P : Measure Ω} [IsFiniteMeasure P] {E : Set Ω}
    {X : ℕ → Ω → F} {r : ℕ → Ω → ℝ} {f : F → G} {C δ : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hf : ∀ x : F, ‖x‖ ≤ δ → ‖f x‖ ≤ C * ‖x‖)
    (hXo : IsLittleOpOn P E X (fun _ _ ↦ (1 : ℝ))) (hXr : IsLittleOpOn P E X r) :
    IsLittleOpOn P E (fun n ω ↦ f (X n ω)) r := by
  rw [isLittleOpOn_iff_measureReal] at hXo hXr ⊢
  intro ε hε
  have hC1 : 0 < C + 1 := by positivity
  have hsum : Tendsto (fun n ↦ P.real {ω ∈ E | δ * |(1 : ℝ)| < ‖X n ω‖} +
      P.real {ω ∈ E | (ε / (C + 1)) * |r n ω| < ‖X n ω‖}) atTop (𝓝 0) := by
    simpa using (hXo δ hδ).add (hXr (ε / (C + 1)) (div_pos hε hC1))
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
  have hle := comp_lipschitz_exceed_le_add (P := P) (E := E) (X := X n) (r := r n)
    hC (div_pos hε hC1).le hf
  rwa [mul_div_cancel₀ ε hC1.ne'] at hle

end ConvergenceCriteria

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity and sharpness of event restriction**: on the fair Bernoulli space `Bool`,
there exist a probability measure `P`, a strict event `E` with `0 < P.real E < 1`, and
sequences `X`, `r` such that `IsBigOpOn P E X r` holds while global `IsBigOp P X r` fails. -/
theorem exists_isBigOpOn_witness :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (E : Set Bool)
      (X r : ℕ → Bool → ℝ),
      0 < P.real E ∧ P.real E < 1 ∧ IsBigOpOn P E X r ∧ ¬ IsBigOp P X r := by
  let P : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hP_prob : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  let E : Set Bool := {false}
  let X : ℕ → Bool → ℝ := fun n b ↦ if b then (n : ℝ) else 1
  let r : ℕ → Bool → ℝ := fun _ _ ↦ 1
  have hPE : P.real E = 1 / 2 := by
    have hmeas : P E = 1 / 2 := by simp [P, E]
    simp [Measure.real, hmeas]
  have hPtrue : P.real {true} = 1 / 2 := by
    have hmeas : P {true} = 1 / 2 := by simp [P]
    simp [Measure.real, hmeas]
  refine ⟨P, hP_prob, E, X, r, by linarith, by linarith, ?_, ?_⟩
  · refine IsBigOpOn.of_eventually_norm_le_const_mul
      ⟨2, by positivity, Eventually.of_forall fun _ b hb ↦ ?_⟩
    simp only [E, Set.mem_singleton_iff] at hb; subst hb; simp [X, r]
  · intro hbig
    rw [isBigOp_iff_measureReal] at hbig
    obtain ⟨M, _, hEv⟩ := hbig (1 / 4) (by norm_num)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hEv
    obtain ⟨K, hK⟩ := exists_nat_gt M
    let n := max N K
    have hMlt : M < (n : ℝ) := lt_of_lt_of_le hK (Nat.cast_le.2 (le_max_right N K))
    have hsub : ({true} : Set Bool) ⊆ {b | M * |r n b| < ‖X n b‖} := by
      intro b hb; simp only [Set.mem_singleton_iff] at hb; subst hb
      simp only [Set.mem_ofPred_eq, X, r, ↓reduceIte, abs_one, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      exact hMlt
    have hge : (1 / 2 : ℝ) ≤ P.real {b | M * |r n b| < ‖X n b‖} := by
      rw [← hPtrue]; exact measureReal_mono hsub
    have hlt : P.real {b | M * |r n b| < ‖X n b‖} < 1 / 4 := by
      simpa using hN n (le_max_left N K)
    linarith

/-- **Sharpness separating $O_p$ from $o_p$**: on the fair Bernoulli space `Bool`, a nonzero
constant sequence is `IsBigOp` at rate `1` while failing `IsLittleOp` at rate `1`. -/
theorem exists_isBigOp_not_isLittleOp :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (X r : ℕ → Bool → ℝ),
      IsBigOp P X r ∧ ¬ IsLittleOp P X r := by
  let P : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hP_prob : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  let X : ℕ → Bool → ℝ := fun _ _ ↦ 1
  let r : ℕ → Bool → ℝ := fun _ _ ↦ 1
  refine ⟨P, hP_prob, X, r, isBigOp_const P 1, ?_⟩
  intro hlit
  have htend : Tendsto (fun n ↦ P.real {b | (1 / 2 : ℝ) * |r n b| < ‖X n b‖}) atTop (𝓝 0) :=
    (isLittleOp_iff_measureReal P X r).1 hlit (1 / 2) (by norm_num)
  have heq : ∀ n, P.real {b | (1 / 2 : ℝ) * |r n b| < ‖X n b‖} = 1 := fun n ↦ by
    have huniv : {b : Bool | (1 / 2 : ℝ) * |r n b| < ‖X n b‖} = Set.univ := by
      ext b; simp [X, r]; norm_num
    rw [huniv, Measure.real, hP_prob.measure_univ, ENNReal.toReal_one]
  have h10 : (1 : ℝ) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds (by simpa only [heq] using htend)
  norm_num at h10

end Witnesses

end ProbabilityTheory
