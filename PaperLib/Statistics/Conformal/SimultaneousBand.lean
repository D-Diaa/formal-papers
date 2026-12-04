module

public import PaperLib.Statistics.Conformal.SplitConformal

/-!
# Simultaneous Split Conformal Prediction Bands

Coordinatewise conformal prediction bands, normalized supremum nonconformity scores, and
finite-sample simultaneous coverage guarantees in `EReal`:

1. **Conformal prediction bands (`PaperLib.ProbabilityTheory.conformalBand`)**: symmetric closed
   intervals `[center - r * scale, center + r * scale]` when the conformal quantile is finite
   `(r : ℝ)` in `EReal`, returning `∅` at `⊥` and `Set.univ` at `⊤`, with monotonicity and interval
   equivalence for `0 < scale`.
2. **Normalized max-type nonconformity scores (`PaperLib.ProbabilityTheory.normalizedMaxScore`)**:
   `sup_{k ∈ κ} |u k - uHat k| / σ k` over a nonempty finite index type `κ`, with Borel
   measurability and the band-containment equivalence
   `(∀ k, u k ∈ conformalBand (uHat k) (σ k) q) ↔ ((normalizedMaxScore u uHat σ : ℝ) : EReal) ≤ q`
   whenever `∀ k, 0 < σ k`.
3. **Simultaneous band coverage (`split_conformal_simultaneous_band_coverage_measure`,
   `split_conformal_simultaneous_band_coverage_ae`, `split_conformal_simultaneous_band_coverage`
   in `PaperLib.ProbabilityTheory`)**: for a nonempty finite coordinate index type `κ`, jointly
   measurable point predictor `fHat : T → X → κ → ℝ`, and strictly positive local scale
   `σ : T → X → κ → ℝ`, calibrating the normalized supremum score yields coordinatewise bands
   covering all coordinates `k ∈ κ` simultaneously with probability at least `1 - α` both
   conditionally given `σ(Θ)` and unconditionally.
4. **Sharpness counterexample
   (`PaperLib.ProbabilityTheory.conformalBand_nonpos_scale_counterexample`)**: demonstrates failure
   of the band-containment equivalence when `σ k ≤ 0`.

## Main declarations

- `PaperLib.ProbabilityTheory.conformalBand`, `PaperLib.ProbabilityTheory.conformalBand_def`,
  `PaperLib.ProbabilityTheory.conformalBand_bot`, `PaperLib.ProbabilityTheory.conformalBand_top`,
  `PaperLib.ProbabilityTheory.conformalBand_coe`,
  `PaperLib.ProbabilityTheory.mem_conformalBand_iff`,
  `PaperLib.ProbabilityTheory.abs_sub_div_le_iff_mem_conformalBand`,
  `PaperLib.ProbabilityTheory.conformalBand_mono`.
- `PaperLib.ProbabilityTheory.normalizedMaxScore`,
  `PaperLib.ProbabilityTheory.normalizedMaxScore_def`,
  `PaperLib.ProbabilityTheory.normalizedMaxScore_nonneg`,
  `PaperLib.ProbabilityTheory.le_normalizedMaxScore`,
  `PaperLib.ProbabilityTheory.normalizedMaxScore_le_iff`,
  `PaperLib.ProbabilityTheory.le_normalizedMaxScore_iff`,
  `PaperLib.ProbabilityTheory.Measurable.normalizedMaxScore`,
  `PaperLib.ProbabilityTheory.measurable_normalizedMaxScore`,
  `PaperLib.ProbabilityTheory.forall_mem_conformalBand_iff_normalizedMaxScore_le`.
- `PaperLib.ProbabilityTheory.split_conformal_simultaneous_band_coverage_measure`,
  `PaperLib.ProbabilityTheory.split_conformal_simultaneous_band_coverage_ae`,
  `PaperLib.ProbabilityTheory.split_conformal_simultaneous_band_coverage`.
- `PaperLib.ProbabilityTheory.conformalBand_nonpos_scale_counterexample`.
-/

public section

open MeasureTheory Set ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Conformal prediction bands -/

section ConformalBand

/-- Symmetric conformal prediction band around `center` with local scale `scale` and extended-real
radius `q : EReal`, returning `∅` at `⊥`, `Set.univ` at `⊤`, and
`Set.Icc (center - r * scale) (center + r * scale)` at `(r : ℝ)`. -/
@[expose] def conformalBand (center scale : ℝ) (q : EReal) : Set ℝ :=
  EReal.rec ∅ (fun r ↦ Set.Icc (center - r * scale) (center + r * scale)) Set.univ q

/-- Definitional unfolding of `conformalBand`. -/
theorem conformalBand_def (center scale : ℝ) (q : EReal) :
    conformalBand center scale q =
      EReal.rec ∅ (fun r ↦ Set.Icc (center - r * scale) (center + r * scale)) Set.univ q := rfl

/-- At threshold `⊥`, `conformalBand` equals `∅`. -/
@[simp]
theorem conformalBand_bot (center scale : ℝ) : conformalBand center scale ⊥ = ∅ := rfl

/-- At threshold `⊤`, `conformalBand` equals `Set.univ`. -/
@[simp]
theorem conformalBand_top (center scale : ℝ) : conformalBand center scale ⊤ = Set.univ := rfl

/-- At a finite threshold `(r : ℝ)`, `conformalBand` equals the closed interval
`[center - r * scale, center + r * scale]`. -/
@[simp]
theorem conformalBand_coe (center scale r : ℝ) :
    conformalBand center scale (r : EReal) = Set.Icc (center - r * scale) (center + r * scale) :=
  rfl

/-- Membership characterization for `conformalBand`. -/
theorem mem_conformalBand_iff (center scale : ℝ) (q : EReal) (u : ℝ) :
    u ∈ conformalBand center scale q ↔
      q ≠ ⊥ ∧ ∀ r : ℝ, q = (r : EReal) → center - r * scale ≤ u ∧ u ≤ center + r * scale := by
  cases q with
  | bot => simp
  | top => simp
  | coe r₀ => simp [Set.mem_Icc]

/-- For `0 < scale`, `|u - center| / scale ≤ q` holds in `EReal` if and only if
`u ∈ conformalBand center scale q`. -/
theorem abs_sub_div_le_iff_mem_conformalBand {center scale : ℝ} (hscale : 0 < scale)
    (q : EReal) (u : ℝ) :
    ((|u - center| / scale : ℝ) : EReal) ≤ q ↔ u ∈ conformalBand center scale q := by
  cases q with
  | bot =>
    simp only [conformalBand_bot, mem_empty_iff_false, iff_false]
    exact not_le_of_gt (EReal.bot_lt_coe _)
  | top => simp
  | coe r =>
    simp only [conformalBand_coe, Set.mem_Icc, EReal.coe_le_coe_iff, div_le_iff₀ hscale, abs_le]
    constructor <;> intro h <;> constructor <;> linarith

/-- Conformal bands with nonnegative scale are monotone in the radius `q : EReal`. -/
theorem conformalBand_mono {center scale : ℝ} (hscale : 0 ≤ scale) {q₁ q₂ : EReal}
    (hq : q₁ ≤ q₂) : conformalBand center scale q₁ ⊆ conformalBand center scale q₂ := by
  cases q₁ with
  | bot => simp
  | top =>
    cases q₂ with
    | bot => simp at hq
    | coe r₂ => simp at hq
    | top => simp
  | coe r₁ =>
    cases q₂ with
    | bot => simp at hq
    | top => simp
    | coe r₂ =>
      have hr : r₁ ≤ r₂ := EReal.coe_le_coe_iff.mp hq
      simp only [conformalBand_coe]
      exact Set.Icc_subset_Icc (by nlinarith) (by nlinarith)

end ConformalBand

/-! ### Normalized max-type nonconformity scores -/

section NormalizedMaxScore

/-- Normalized supremum nonconformity score `sup_k |u k - uHat k| / σ k` over a nonempty finite
index type `κ`. -/
@[expose] noncomputable def normalizedMaxScore {κ : Type*} [Fintype κ] [Nonempty κ]
    (u uHat σ : κ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ |u k - uHat k| / σ k

/-- Definitional unfolding of `normalizedMaxScore`. -/
theorem normalizedMaxScore_def {κ : Type*} [Fintype κ] [Nonempty κ] (u uHat σ : κ → ℝ) :
    normalizedMaxScore u uHat σ =
      Finset.univ.sup' Finset.univ_nonempty fun k ↦ |u k - uHat k| / σ k := rfl

/-- Nonnegativity of `normalizedMaxScore` whenever all scale weights `σ k` are nonnegative
(including `σ k = 0` under totalized division). -/
theorem normalizedMaxScore_nonneg {κ : Type*} [Fintype κ] [Nonempty κ]
    (u uHat : κ → ℝ) {σ : κ → ℝ} (hσ : ∀ k, 0 ≤ σ k) :
    0 ≤ normalizedMaxScore u uHat σ := by
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  rw [normalizedMaxScore_def]
  exact le_trans (div_nonneg (abs_nonneg _) (hσ k₀))
    (Finset.le_sup' (fun k ↦ |u k - uHat k| / σ k) (Finset.mem_univ k₀))

/-- Pointwise domination by `normalizedMaxScore`. -/
theorem le_normalizedMaxScore {κ : Type*} [Fintype κ] [Nonempty κ]
    (u uHat σ : κ → ℝ) (k : κ) :
    |u k - uHat k| / σ k ≤ normalizedMaxScore u uHat σ := by
  rw [normalizedMaxScore_def]
  exact Finset.le_sup' (fun k ↦ |u k - uHat k| / σ k) (Finset.mem_univ k)

/-- Upper-bound characterization for `normalizedMaxScore`. -/
theorem normalizedMaxScore_le_iff {κ : Type*} [Fintype κ] [Nonempty κ]
    (u uHat σ : κ → ℝ) (c : ℝ) :
    normalizedMaxScore u uHat σ ≤ c ↔ ∀ k, |u k - uHat k| / σ k ≤ c := by
  rw [normalizedMaxScore_def, Finset.sup'_le_iff]
  simp

/-- Lower-bound characterization for `normalizedMaxScore`. -/
theorem le_normalizedMaxScore_iff {κ : Type*} [Fintype κ] [Nonempty κ]
    (u uHat σ : κ → ℝ) (c : ℝ) :
    c ≤ normalizedMaxScore u uHat σ ↔ ∃ k, c ≤ |u k - uHat k| / σ k := by
  rw [normalizedMaxScore_def, Finset.le_sup'_iff]
  simp

/-- Compositional Borel measurability of `normalizedMaxScore`. -/
@[fun_prop]
theorem Measurable.normalizedMaxScore {κ Ω : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace Ω] {u uHat σ : Ω → κ → ℝ}
    (hu : Measurable u) (huHat : Measurable uHat) (hσ : Measurable σ) :
    Measurable fun ω ↦ PaperLib.ProbabilityTheory.normalizedMaxScore (u ω) (uHat ω) (σ ω) := by
  have heq : (fun ω ↦ PaperLib.ProbabilityTheory.normalizedMaxScore (u ω) (uHat ω) (σ ω)) =
      (Finset.univ : Finset κ).sup' (Finset.univ_nonempty (α := κ))
        (fun k ω ↦ |u ω k - uHat ω k| / σ ω k) := by
    ext ω
    simp [normalizedMaxScore_def]
  rw [heq]
  refine Finset.measurable_sup' (Finset.univ_nonempty (α := κ)) fun k _ ↦ ?_
  have hdiff : Measurable fun ω ↦ |u ω k - uHat ω k| :=
    continuous_abs.measurable.comp
      (((measurable_pi_apply k).comp hu).sub ((measurable_pi_apply k).comp huHat))
  exact hdiff.div ((measurable_pi_apply k).comp hσ)

/-- Uncurried Borel measurability of `((u, uHat), σ) ↦ normalizedMaxScore u uHat σ`. -/
@[fun_prop]
theorem measurable_normalizedMaxScore {κ : Type*} [Fintype κ] [Nonempty κ] :
    Measurable fun p : ((κ → ℝ) × (κ → ℝ)) × (κ → ℝ) ↦
      normalizedMaxScore p.1.1 p.1.2 p.2 := by
  have h1 : Measurable fun p : ((κ → ℝ) × (κ → ℝ)) × (κ → ℝ) ↦ p.1.1 :=
    measurable_fst.comp measurable_fst
  have h2 : Measurable fun p : ((κ → ℝ) × (κ → ℝ)) × (κ → ℝ) ↦ p.1.2 :=
    measurable_snd.comp measurable_fst
  exact Measurable.normalizedMaxScore h1 h2 measurable_snd

/-- For strictly positive scale weights `σ`, simultaneous coordinatewise membership in
`conformalBand` is equivalent to `((normalizedMaxScore u uHat σ : ℝ) : EReal) ≤ q`. -/
theorem forall_mem_conformalBand_iff_normalizedMaxScore_le
    {κ : Type*} [Fintype κ] [Nonempty κ] (u uHat : κ → ℝ) {σ : κ → ℝ}
    (hσ : ∀ k, 0 < σ k) (q : EReal) :
    (∀ k, u k ∈ conformalBand (uHat k) (σ k) q) ↔
      ((normalizedMaxScore u uHat σ : ℝ) : EReal) ≤ q := by
  cases q with
  | bot =>
    obtain ⟨k₀⟩ := ‹Nonempty κ›
    constructor
    · intro h
      exact absurd (h k₀) (by simp)
    · intro h
      exact absurd (le_bot_iff.mp h) (EReal.coe_ne_bot _)
  | top => simp
  | coe r =>
    simp only [EReal.coe_le_coe_iff, normalizedMaxScore_le_iff]
    refine forall_congr' fun k ↦ ?_
    rw [← abs_sub_div_le_iff_mem_conformalBand (hσ k), EReal.coe_le_coe_iff]

end NormalizedMaxScore

/-! ### Simultaneous split conformal band coverage -/

section SimultaneousBandCoverage

variable {Ω T X : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace X]

private noncomputable def bandScore {κ : Type*} [Fintype κ] [Nonempty κ]
    (fHat σ : T → X → κ → ℝ) (t : T) (x : X) (y : κ → ℝ) : ℝ :=
  normalizedMaxScore y (fHat t x) (σ t x)

/-- **Simultaneous normalized max-type band coverage (`σ(Θ)`-conditional measure form)**: for a
nonempty finite coordinate set `κ`, jointly measurable prediction map `fHat : T → X → κ → ℝ` and
strictly positive local scale `σ : T → X → κ → ℝ`, every `G ∈ σ(Θ)` satisfies
`ENNReal.ofReal (1 - α) * μ G ≤ μ (G ∩ {ω | ∀ k, Y_{n, k} ω ∈ conformalBand ...})`. -/
theorem split_conformal_simultaneous_band_coverage_measure {n : ℕ} {κ : Type*} [Fintype κ]
    [Nonempty κ] {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 ≤ α)
    {Θ : Ω → T} (hΘ : Measurable Θ)
    {fHat : T → X → κ → ℝ} (hfHat : Measurable (Function.uncurry fHat))
    {σ : T → X → κ → ℝ} (hσ_meas : Measurable (Function.uncurry σ))
    (hσ_pos : ∀ t x k, 0 < σ t x k)
    {Z : Fin (n + 1) → Ω → X × (κ → ℝ)} (hZ : ∀ i, Measurable (Z i))
    (hZ_cond : ConditionallyExchangeableFamily μ Z Θ)
    {G : Set Ω} (hG : MeasurableSet[MeasurableSpace.comap Θ ‹MeasurableSpace T›] G) :
    ENNReal.ofReal (1 - α) * μ G ≤
      μ (G ∩ {ω | ∀ k : κ, (Z (Fin.last n) ω).2 k ∈
        conformalBand (fHat (Θ ω) (Z (Fin.last n) ω).1 k) (σ (Θ ω) (Z (Fin.last n) ω).1 k)
          (conformalQuantile α (fun i : Fin n ↦
            normalizedMaxScore (Z i.castSucc ω).2 (fHat (Θ ω) (Z i.castSucc ω).1)
              (σ (Θ ω) (Z i.castSucc ω).1)))}) := by
  have hS : Measurable (fun p : (T × X) × (κ → ℝ) ↦
      bandScore fHat σ p.1.1 p.1.2 p.2) :=
    Measurable.normalizedMaxScore measurable_snd
      (hfHat.comp measurable_fst) (hσ_meas.comp measurable_fst)
  have hcov := split_conformal_conditional_coverage_measure
    (S := bandScore fHat σ) hα hΘ hS hZ hZ_cond hG
  have heq :
      {ω | (Z (Fin.last n) ω).2 ∈
        splitConformalSet (bandScore fHat σ (Θ ω))
          (fun i : Fin n ↦ Z i.castSucc ω) (Z (Fin.last n) ω).1 α} =
      {ω | ∀ k : κ, (Z (Fin.last n) ω).2 k ∈
        conformalBand (fHat (Θ ω) (Z (Fin.last n) ω).1 k) (σ (Θ ω) (Z (Fin.last n) ω).1 k)
          (conformalQuantile α (fun i : Fin n ↦
            normalizedMaxScore (Z i.castSucc ω).2 (fHat (Θ ω) (Z i.castSucc ω).1)
              (σ (Θ ω) (Z i.castSucc ω).1)))} := by
    ext ω
    simp only [mem_ofPred_eq, mem_splitConformalSet_iff]
    exact (forall_mem_conformalBand_iff_normalizedMaxScore_le _ _
      (hσ_pos (Θ ω) (Z (Fin.last n) ω).1) _).symm
  rwa [heq] at hcov

/-- **Simultaneous normalized max-type band coverage (`condExp` a.e. form)**. -/
theorem split_conformal_simultaneous_band_coverage_ae {n : ℕ} {κ : Type*} [Fintype κ]
    [Nonempty κ] {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 ≤ α)
    {Θ : Ω → T} (hΘ : Measurable Θ)
    {fHat : T → X → κ → ℝ} (hfHat : Measurable (Function.uncurry fHat))
    {σ : T → X → κ → ℝ} (hσ_meas : Measurable (Function.uncurry σ))
    (hσ_pos : ∀ t x k, 0 < σ t x k)
    {Z : Fin (n + 1) → Ω → X × (κ → ℝ)} (hZ : ∀ i, Measurable (Z i))
    (hZ_cond : ConditionallyExchangeableFamily μ Z Θ) :
    ∀ᵐ ω ∂μ, 1 - α ≤
      μ[{ω' | ∀ k : κ, (Z (Fin.last n) ω').2 k ∈
          conformalBand (fHat (Θ ω') (Z (Fin.last n) ω').1 k) (σ (Θ ω') (Z (Fin.last n) ω').1 k)
            (conformalQuantile α (fun i : Fin n ↦
              normalizedMaxScore (Z i.castSucc ω').2 (fHat (Θ ω') (Z i.castSucc ω').1)
                (σ (Θ ω') (Z i.castSucc ω').1)))}.indicator (1 : Ω → ℝ) |
        MeasurableSpace.comap Θ ‹MeasurableSpace T›] ω := by
  have hS : Measurable (fun p : (T × X) × (κ → ℝ) ↦
      bandScore fHat σ p.1.1 p.1.2 p.2) :=
    Measurable.normalizedMaxScore measurable_snd
      (hfHat.comp measurable_fst) (hσ_meas.comp measurable_fst)
  have hcov := split_conformal_conditional_coverage_ae
    (S := bandScore fHat σ) hα hΘ hS hZ hZ_cond
  have heq :
      {ω' | (Z (Fin.last n) ω').2 ∈
        splitConformalSet (bandScore fHat σ (Θ ω'))
          (fun i : Fin n ↦ Z i.castSucc ω') (Z (Fin.last n) ω').1 α} =
      {ω' | ∀ k : κ, (Z (Fin.last n) ω').2 k ∈
        conformalBand (fHat (Θ ω') (Z (Fin.last n) ω').1 k) (σ (Θ ω') (Z (Fin.last n) ω').1 k)
          (conformalQuantile α (fun i : Fin n ↦
            normalizedMaxScore (Z i.castSucc ω').2 (fHat (Θ ω') (Z i.castSucc ω').1)
              (σ (Θ ω') (Z i.castSucc ω').1)))} := by
    ext ω'
    simp only [mem_ofPred_eq, mem_splitConformalSet_iff]
    exact (forall_mem_conformalBand_iff_normalizedMaxScore_le _ _
      (hσ_pos (Θ ω') (Z (Fin.last n) ω').1) _).symm
  rwa [heq] at hcov

/-- **Simultaneous normalized max-type band coverage (unconditional marginalized form)**:
integrating over `Θ` yields simultaneous coverage across all coordinates `k : κ` with probability
at least `1 - α`. -/
theorem split_conformal_simultaneous_band_coverage {n : ℕ} {κ : Type*} [Fintype κ]
    [Nonempty κ] {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 ≤ α)
    {Θ : Ω → T} (hΘ : Measurable Θ)
    {fHat : T → X → κ → ℝ} (hfHat : Measurable (Function.uncurry fHat))
    {σ : T → X → κ → ℝ} (hσ_meas : Measurable (Function.uncurry σ))
    (hσ_pos : ∀ t x k, 0 < σ t x k)
    {Z : Fin (n + 1) → Ω → X × (κ → ℝ)} (hZ : ∀ i, Measurable (Z i))
    (hZ_cond : ConditionallyExchangeableFamily μ Z Θ) :
    ENNReal.ofReal (1 - α) ≤
      μ {ω | ∀ k : κ, (Z (Fin.last n) ω).2 k ∈
        conformalBand (fHat (Θ ω) (Z (Fin.last n) ω).1 k) (σ (Θ ω) (Z (Fin.last n) ω).1 k)
          (conformalQuantile α (fun i : Fin n ↦
            normalizedMaxScore (Z i.castSucc ω).2 (fHat (Θ ω) (Z i.castSucc ω).1)
              (σ (Θ ω) (Z i.castSucc ω).1)))} := by
  have h := split_conformal_simultaneous_band_coverage_measure hα hΘ hfHat hσ_meas hσ_pos
    hZ hZ_cond
    (MeasurableSet.univ : MeasurableSet[MeasurableSpace.comap Θ ‹MeasurableSpace T›] univ)
  rw [univ_inter, measure_univ, mul_one] at h
  exact h

/-- **Sharpness counterexample (failure of band equivalence for nonpositive scale)**: on `Fin 1`,
for `σ = ![-1]`, `u = ![0]`, `uHat = ![0]`, and `q = 1`, `normalizedMaxScore u uHat σ = 0 ≤ 1`,
yet `conformalBand 0 (-1) 1 = Set.Icc 1 (-1) = ∅` does not contain `u 0 = 0`; similarly, under
totalized `a / 0 = 0`, for `σ = ![0]`, `u = ![1]`, `uHat = ![0]`, and `q = 0`,
`normalizedMaxScore u uHat σ = 0 ≤ 0` while `u 0 = 1 ∉ conformalBand 0 0 0`. -/
theorem conformalBand_nonpos_scale_counterexample :
    (normalizedMaxScore ![0] ![0] ![-1] ≤ 1 ∧
      (![0] : Fin 1 → ℝ) 0 ∉ conformalBand ((![0] : Fin 1 → ℝ) 0) ((![-1] : Fin 1 → ℝ) 0)
        ((1 : ℝ) : EReal)) ∧
    (normalizedMaxScore ![1] ![0] ![0] ≤ 0 ∧
      (![1] : Fin 1 → ℝ) 0 ∉ conformalBand ((![0] : Fin 1 → ℝ) 0) ((![0] : Fin 1 → ℝ) 0)
        ((0 : ℝ) : EReal)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [normalizedMaxScore_le_iff]
    intro k
    fin_cases k
    norm_num
  · simp only [Matrix.cons_val_zero, conformalBand_coe, Set.mem_Icc]
    norm_num
  · rw [normalizedMaxScore_le_iff]
    intro k
    fin_cases k
    simp
  · simp only [Matrix.cons_val_zero, conformalBand_coe, Set.mem_Icc]
    norm_num

end SimultaneousBandCoverage

end PaperLib.ProbabilityTheory
