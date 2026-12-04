module

public import PaperLib.MeasureTheory.Function.LorentzSpace
public import PaperLib.MeasureTheory.Function.MaximalRearrangement
public import PaperLib.MeasureTheory.Function.CalderonNormability

import PaperLib.Analysis.Interpolation.RestrictedWeakType.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Distribution Functions, Rearrangements, and Lorentz Quasi-Norms

This module provides a unified `MeasureTheory.Lorentz` API for the four foundational objects of
Lorentz space theory and real interpolation on arbitrary measure spaces `(α, μ)` and `ENorm`-valued
functions `f : α → E`:

1. **Distribution function** `distributionFn f μ t := μ {x | t < ‖f x‖ₑ}`: antitonicity,
   unconditional right-continuity in `ℝ≥0∞`, almost-everywhere monotonicity and congruence,
   scaling, indicator evaluation, additive and multiplicative tail bounds, Chebyshev's inequality,
   and Cavalieri's layer-cake formula.
2. **Decreasing rearrangement** `decreasingRearrangement f μ s`: Galois characterization against
   `distributionFn`, `sInf` representation, antitonicity, measurability, right-continuity, value
   and right limit at `0`, scaling, indicators, subadditivity in the shifted argument,
   equimeasurability on `((0, ∞), volume)`, Cavalieri's `L^p` identity, and the Hardy–Littlewood
   rearrangement inequality.
3. **Maximal rearrangement** `maximalRearrangement f μ t`: Hardy average formula on `(0, ∞)`,
   pointwise domination of `decreasingRearrangement`, antitonicity, subadditivity, and scaling.
4. **Lorentz quasi-norm and spaces** `eLorentzNorm` and `MemLorentz`: algebraic and indicator
   identities, diagonal identification `L^{p,p} = L^p`, weak-`L^p` supremum and finite-`q`
   distribution-integral formulas, the exponent staircase `L^{p,q₁} ↪ L^{p,q₂}`, and strictness
   witnesses for both the Lorentz inclusion `L^{p,q} ⊊ L^{p,∞}` and the Hardy–Littlewood
   rearrangement inequality.

All results are proved under standard Lean axioms.

## Main declarations

* `MeasureTheory.Lorentz.distributionFn`, `MeasureTheory.Lorentz.antitone_distributionFn`,
  `MeasureTheory.Lorentz.continuousWithinAt_distributionFn`,
  `MeasureTheory.Lorentz.mul_rpow_distributionFn_le_lintegral_rpow`,
  `MeasureTheory.Lorentz.lintegral_rpow_eq_lintegral_distributionFn`.
* `MeasureTheory.Lorentz.decreasingRearrangement`,
  `MeasureTheory.Lorentz.decreasingRearrangement_eq_sInf`,
  `MeasureTheory.Lorentz.distributionFn_decreasingRearrangement`,
  `MeasureTheory.Lorentz.lintegral_rpow_eq_lintegral_decreasingRearrangement`,
  `MeasureTheory.Lorentz.hardyLittlewood_rearrangement_le`,
  `MeasureTheory.Lorentz.exists_hardyLittlewood_rearrangement_strict`.
* `MeasureTheory.Lorentz.maximalRearrangement`,
  `MeasureTheory.Lorentz.maximalRearrangement_eq_inv_mul_lintegral`,
  `MeasureTheory.Lorentz.decreasingRearrangement_le_maximalRearrangement`,
  `MeasureTheory.Lorentz.antitoneOn_maximalRearrangement`,
  `MeasureTheory.Lorentz.maximalRearrangement_add_le`.
* `MeasureTheory.Lorentz.eLorentzNorm`, `MeasureTheory.Lorentz.MemLorentz`,
  `MeasureTheory.Lorentz.eLorentzNorm_same_eq_eLpNorm`,
  `MeasureTheory.Lorentz.memLorentz_same_iff_memLp`,
  `MeasureTheory.Lorentz.eLorentzNorm_top_right_eq_iSup_distributionFn`,
  `MeasureTheory.Lorentz.eLorentzNorm_rpow_eq_lintegral_distributionFn`,
  `MeasureTheory.Lorentz.eLorentzNorm_le_of_exponent_le`,
  `MeasureTheory.Lorentz.MemLorentz.mono_exponent`,
  `MeasureTheory.Lorentz.exists_memLorentz_top_and_not_memLorentz`.
-/

public section

open Filter Set Topology MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Lorentz

/-! ### 1. Distribution Function -/

section DistributionFn

variable {α : Type*} [MeasurableSpace α]

/-- The **distribution function** `d_f(t) = μ {x | t < ‖f x‖ₑ}` of a function `f : α → E` with
respect to a measure `μ`. -/
noncomputable def distributionFn {E : Type*} [ENorm E]
    (f : α → E) (μ : Measure α) (t : ℝ≥0∞) : ℝ≥0∞ :=
  μ {x | t < ‖f x‖ₑ}

/-- Definitional unfolding of `MeasureTheory.Lorentz.distributionFn`. -/
theorem distributionFn_def {E : Type*} [ENorm E] (f : α → E) (μ : Measure α) (t : ℝ≥0∞) :
    distributionFn f μ t = μ {x | t < ‖f x‖ₑ} := by rfl

/-- The distribution function vanishes at `∞`. -/
@[simp, grind =]
theorem distributionFn_top {E : Type*} [ENorm E] (f : α → E) (μ : Measure α) :
    distributionFn f μ ∞ = 0 := by
  simp [distributionFn]

/-- The distribution function vanishes identically on the zero measure. -/
@[simp, grind =]
theorem distributionFn_zero_measure {E : Type*} [ENorm E] (f : α → E) (t : ℝ≥0∞) :
    distributionFn f (0 : Measure α) t = 0 := by
  simp [distributionFn]

/-- The distribution function of the zero function vanishes everywhere. -/
@[simp, grind =]
theorem distributionFn_zero {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]
    (μ : Measure α) (t : ℝ≥0∞) :
    distributionFn (0 : α → E) μ t = 0 := by
  simp [distributionFn]

/-- The distribution function is antitone in the threshold parameter `t : ℝ≥0∞`. -/
theorem antitone_distributionFn {E : Type*} [ENorm E] (f : α → E) (μ : Measure α) :
    Antitone (distributionFn f μ) := fun _ _ hle ↦
  measure_mono fun _ hx ↦ hle.trans_lt hx

/-- **Right-continuity of the distribution function.** For every function `f : α → E`, every
measure `μ` (without finiteness or measurability assumptions), and every threshold `t : ℝ≥0∞`,
`distributionFn f μ` is right-continuous at `t`. -/
theorem continuousWithinAt_distributionFn {E : Type*} [ENorm E]
    (f : α → E) (μ : Measure α) (t : ℝ≥0∞) :
    ContinuousWithinAt (distributionFn f μ) (Ici t) t := by
  rcases eq_or_ne t ∞ with rfl | ht
  · rw [Ici_top]
    exact continuousWithinAt_singleton
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let u : ℕ → ℝ≥0∞ := fun n ↦ t + ENNReal.ofReal (1 / ((n : ℝ) + 1))
    have hu_anti : Antitone u := fun m n hmn ↦ by
      dsimp only [u]
      gcongr
    have hS_mono : Monotone fun n ↦ {x | u n < ‖f x‖ₑ} := fun m n hmn x hx ↦
      (hu_anti hmn).trans_lt hx
    have hu_tendsto : Tendsto u atTop (𝓝 t) := by
      have hinv : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp
          tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [u] using (tendsto_const_nhds (x := t)).add hinv
    have htu : ∀ n, t < u n := fun n ↦
      ENNReal.lt_add_right ht (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hUnion : (⋃ n, {x | u n < ‖f x‖ₑ}) = {x | t < ‖f x‖ₑ} := by
      ext x
      simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨fun ⟨n, hn⟩ ↦ (htu n).trans hn, fun hx ↦
        (hu_tendsto.eventually (Iio_mem_nhds hx)).exists⟩
    have hmeas_sup : distributionFn f μ t = ⨆ n, distributionFn f μ (u n) := by
      rw [distributionFn, ← hUnion, hS_mono.measure_iUnion]
      rfl
    rw [hmeas_sup, lt_iSup_iff] at ha
    obtain ⟨n, hn⟩ := ha
    have hmem : Ico t (u n) ∈ 𝓝[≥] t := by
      rw [mem_nhdsWithin]
      exact ⟨Iio (u n), isOpen_Iio, htu n, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
    exact Filter.mem_of_superset hmem fun s hs ↦
      hn.trans_le (antitone_distributionFn f μ hs.2.le)
  · exact Filter.mem_of_superset self_mem_nhdsWithin fun s hs ↦
      (antitone_distributionFn f μ hs).trans_lt hb

/-- Almost-everywhere pointwise norm monotonicity of `distributionFn`. -/
theorem distributionFn_mono_ae {E F : Type*} [ENorm E] [ENorm F] {μ : Measure α}
    {f : α → E} {g : α → F} (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) (t : ℝ≥0∞) :
    distributionFn f μ t ≤ distributionFn g μ t :=
  measure_mono_ae (h.mono fun _ hx htx ↦ htx.trans_le hx)

/-- Pointwise norm monotonicity of `distributionFn`. -/
theorem distributionFn_mono {E F : Type*} [ENorm E] [ENorm F] {μ : Measure α}
    {f : α → E} {g : α → F} (h : ∀ x, ‖f x‖ₑ ≤ ‖g x‖ₑ) (t : ℝ≥0∞) :
    distributionFn f μ t ≤ distributionFn g μ t :=
  distributionFn_mono_ae (Filter.Eventually.of_forall h) t

/-- Almost-everywhere equal functions have equal distribution functions. -/
theorem distributionFn_congr_ae {E : Type*} [ENorm E] {μ : Measure α}
    {f g : α → E} (h : f =ᵐ[μ] g) (t : ℝ≥0∞) :
    distributionFn f μ t = distributionFn g μ t :=
  le_antisymm
    (distributionFn_mono_ae (h.mono fun _ hx ↦ by rw [hx]) t)
    (distributionFn_mono_ae (h.mono fun _ hx ↦ by rw [hx]) t)

/-- Negation invariance of `distributionFn`. -/
@[simp, grind =]
theorem distributionFn_neg {E : Type*} [SeminormedAddCommGroup E]
    (f : α → E) (μ : Measure α) (t : ℝ≥0∞) :
    distributionFn (-f) μ t = distributionFn f μ t := by
  simp [distributionFn]

/-- Scalar homogeneity of `distributionFn` for nonzero scalars `c ≠ 0`. -/
theorem distributionFn_const_smul {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {c : 𝕜} (hc : c ≠ 0) (f : α → E) (μ : Measure α) (t : ℝ≥0∞) :
    distributionFn (c • f) μ t = distributionFn f μ (t / ‖c‖ₑ) := by
  have hc0 : ‖c‖ₑ ≠ 0 := by simpa [eNorm_eq_zero] using hc
  have hctop : ‖c‖ₑ ≠ ∞ := eNorm_ne_top
  simp only [distributionFn, Pi.smul_apply, eNorm_smul]
  congr 1
  ext x
  simp only [mem_ofPred_eq, mul_comm ‖c‖ₑ]
  exact (ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hctop)).symm

/-- Distribution function of an indicator function `A.indicator (fun _ ↦ v)`. -/
theorem distributionFn_indicator {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]
    (A : Set α) (v : E) (μ : Measure α) (t : ℝ≥0∞) :
    distributionFn (A.indicator fun _ ↦ v) μ t = if t < ‖v‖ₑ then μ A else 0 := by
  simp only [distributionFn]
  split_ifs with hv
  · congr 1
    ext x
    by_cases hx : x ∈ A <;> simp [hx, hv]
  · have hempty : {x | t < ‖A.indicator (fun _ ↦ v) x‖ₑ} = ∅ := by
      ext x
      by_cases hx : x ∈ A <;> simp [hx, hv]
    simp [hempty]

/-- Subadditivity of `distributionFn` with respect to threshold splitting. -/
theorem distributionFn_add_le {E : Type*} [SeminormedAddCommGroup E]
    (f g : α → E) (μ : Measure α) (t₁ t₂ : ℝ≥0∞) :
    distributionFn (f + g) μ (t₁ + t₂) ≤ distributionFn f μ t₁ + distributionFn g μ t₂ := by
  have hsub : {x | t₁ + t₂ < ‖(f + g) x‖ₑ} ⊆ {x | t₁ < ‖f x‖ₑ} ∪ {x | t₂ < ‖g x‖ₑ} := by
    intro x hx
    by_contra h
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at h
    exact hx.not_ge ((eNorm_add_le (f x) (g x)).trans (add_le_add h.1 h.2))
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-- Multiplicative tail bound for `distributionFn` on a seminormed ring. -/
theorem distributionFn_mul_le {E : Type*} [SeminormedRing E]
    (f g : α → E) (μ : Measure α) (t₁ t₂ : ℝ≥0∞) :
    distributionFn (f * g) μ (t₁ * t₂) ≤ distributionFn f μ t₁ + distributionFn g μ t₂ := by
  have hsub : {x | t₁ * t₂ < ‖(f * g) x‖ₑ} ⊆ {x | t₁ < ‖f x‖ₑ} ∪ {x | t₂ < ‖g x‖ₑ} := by
    intro x hx
    by_contra h
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at h
    have hmul : ‖(f * g) x‖ₑ ≤ ‖f x‖ₑ * ‖g x‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_mul_le (f x) (g x))
    have hx' : t₁ * t₂ < ‖(f * g) x‖ₑ := hx
    exact hx'.not_ge (hmul.trans (mul_le_mul' h.1 h.2))
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-- **Chebyshev / Markov inequality** for `distributionFn` at exponent `p > 0`. -/
theorem mul_rpow_distributionFn_le_lintegral_rpow {E : Type*} [ENorm E]
    {f : α → E} {μ : Measure α} (hf : AEMeasurable (‖f ·‖ₑ) μ) (t : ℝ≥0∞)
    {p : ℝ} (hp : 0 < p) :
    t ^ p * distributionFn f μ t ≤ ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rcases eq_or_ne t ∞ with rfl | ht
  · simp
  have hsub : {x | t < ‖f x‖ₑ} ⊆ {x | t ^ p ≤ ‖f x‖ₑ ^ p} := fun x hx ↦
    ENNReal.rpow_le_rpow hx.le hp.le
  exact (mul_le_mul_right (measure_mono hsub) _).trans
    (mul_meas_ge_le_lintegral₀ (hf.pow_const p) (t ^ p))

/-- **Cavalieri layer-cake formula** expressing the `p`-th moment integral in terms of
`distributionFn`. -/
theorem lintegral_rpow_eq_lintegral_distributionFn {E : Type*} [ENorm E]
    {f : α → E} {μ : Measure α} (hf : AEMeasurable (‖f ·‖ₑ) μ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ =
      ENNReal.ofReal p *
        ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (p - 1)) * distributionFn f μ (ENNReal.ofReal t) := by
  rw [TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ hf hp]
  congr 1
  refine lintegral_congr fun t ↦ ?_
  rw [mul_comm, distributionFn_def]

end DistributionFn

/-! ### 2. Decreasing Rearrangement -/

section DecreasingRearrangement

variable {α : Type*} [MeasurableSpace α]

/-- The **decreasing rearrangement** `f*(s)` of `f : α → E` with respect to `μ`, defined as the
decreasing rearrangement of the extended norm `x ↦ ‖f x‖ₑ`. -/
noncomputable def decreasingRearrangement {E : Type*} [ENorm E]
    (f : α → E) (μ : Measure α) (s : ℝ) : ℝ≥0∞ :=
  μ.decreasingRearrangement (‖f ·‖ₑ) s

/-- Definitional unfolding of `MeasureTheory.Lorentz.decreasingRearrangement`. -/
theorem decreasingRearrangement_def {E : Type*} [ENorm E]
    (f : α → E) (μ : Measure α) (s : ℝ) :
    decreasingRearrangement f μ s = μ.decreasingRearrangement (‖f ·‖ₑ) s := by rfl

/-- Strict Galois equivalence between `decreasingRearrangement` and `distributionFn`. -/
theorem lt_decreasingRearrangement_iff {E : Type*} [ENorm E]
    {f : α → E} {μ : Measure α} {t : ℝ≥0∞} {s : ℝ} :
    t < decreasingRearrangement f μ s ↔ ENNReal.ofReal s < distributionFn f μ t :=
  μ.lt_decreasingRearrangement_iff

/-- Weak Galois equivalence between `decreasingRearrangement` and `distributionFn`. -/
theorem decreasingRearrangement_le_iff {E : Type*} [ENorm E]
    {f : α → E} {μ : Measure α} {t : ℝ≥0∞} {s : ℝ} :
    decreasingRearrangement f μ s ≤ t ↔ distributionFn f μ t ≤ ENNReal.ofReal s :=
  μ.decreasingRearrangement_le_iff

/-- **Textbook infimum representation of the decreasing rearrangement:**
`f*(s) = inf {t : ℝ≥0∞ | d_f(t) ≤ ofReal s}`. -/
theorem decreasingRearrangement_eq_sInf {E : Type*} [ENorm E]
    (f : α → E) (μ : Measure α) (s : ℝ) :
    decreasingRearrangement f μ s = sInf {t : ℝ≥0∞ | distributionFn f μ t ≤ ENNReal.ofReal s} :=
  le_antisymm
    (le_sInf fun _ ht ↦ decreasingRearrangement_le_iff.2 ht)
    (sInf_le (decreasingRearrangement_le_iff.1 le_rfl))

/-- The decreasing rearrangement is antitone in `s : ℝ`. -/
theorem antitone_decreasingRearrangement {E : Type*} [ENorm E] (f : α → E) (μ : Measure α) :
    Antitone (decreasingRearrangement f μ) :=
  μ.antitone_decreasingRearrangement (‖f ·‖ₑ)

/-- The decreasing rearrangement is Borel measurable. -/
theorem measurable_decreasingRearrangement {E : Type*} [ENorm E] (f : α → E) (μ : Measure α) :
    Measurable (decreasingRearrangement f μ) :=
  μ.measurable_decreasingRearrangement (‖f ·‖ₑ)

/-- The decreasing rearrangement is right-continuous at every `s : ℝ`. -/
theorem continuousWithinAt_decreasingRearrangement {E : Type*} [ENorm E]
    (f : α → E) (μ : Measure α) (s : ℝ) :
    ContinuousWithinAt (decreasingRearrangement f μ) (Ici s) s :=
  μ.continuousWithinAt_decreasingRearrangement (‖f ·‖ₑ) s

/-- For `s ≤ 0`, `decreasingRearrangement f μ s` equals the essential supremum of `‖f ·‖ₑ`. -/
theorem decreasingRearrangement_of_nonpos {E : Type*} [ENorm E]
    (f : α → E) (μ : Measure α) {s : ℝ} (hs : s ≤ 0) :
    decreasingRearrangement f μ s = essSup (‖f ·‖ₑ) μ :=
  μ.decreasingRearrangement_of_nonpos (‖f ·‖ₑ) hs

/-- At `s = 0`, `decreasingRearrangement f μ 0` equals the essential supremum of `‖f ·‖ₑ`. -/
@[simp]
theorem decreasingRearrangement_zero {E : Type*} [ENorm E] (f : α → E) (μ : Measure α) :
    decreasingRearrangement f μ 0 = essSup (‖f ·‖ₑ) μ :=
  μ.decreasingRearrangement_zero (‖f ·‖ₑ)

/-- The decreasing rearrangement of the zero function vanishes identically. -/
@[simp, grind =]
theorem decreasingRearrangement_zero_fun {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]
    (μ : Measure α) (s : ℝ) :
    decreasingRearrangement (0 : α → E) μ s = 0 :=
  le_antisymm (decreasingRearrangement_le_iff.2 (by simp)) zero_le

/-- The decreasing rearrangement is bounded above by the essential supremum of `‖f ·‖ₑ`. -/
theorem decreasingRearrangement_le_essSup {E : Type*} [ENorm E]
    (f : α → E) (μ : Measure α) (s : ℝ) :
    decreasingRearrangement f μ s ≤ essSup (‖f ·‖ₑ) μ :=
  μ.decreasingRearrangement_le_essSup (‖f ·‖ₑ) s

/-- As `s → 0⁺`, `decreasingRearrangement f μ s` converges to `essSup (‖f ·‖ₑ) μ`. -/
theorem tendsto_decreasingRearrangement_nhdsGT_zero {E : Type*} [ENorm E]
    (f : α → E) (μ : Measure α) :
    Tendsto (decreasingRearrangement f μ) (𝓝[>] 0) (𝓝 (essSup (‖f ·‖ₑ) μ)) :=
  μ.tendsto_decreasingRearrangement_nhdsGT_zero (‖f ·‖ₑ)

/-- Almost-everywhere norm monotonicity of `decreasingRearrangement`. -/
theorem decreasingRearrangement_mono_ae {E F : Type*} [ENorm E] [ENorm F] {μ : Measure α}
    {f : α → E} {g : α → F} (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    decreasingRearrangement f μ ≤ decreasingRearrangement g μ :=
  μ.decreasingRearrangement_mono_ae h

/-- Pointwise norm monotonicity of `decreasingRearrangement`. -/
theorem decreasingRearrangement_mono {E F : Type*} [ENorm E] [ENorm F] {μ : Measure α}
    {f : α → E} {g : α → F} (h : ∀ x, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    decreasingRearrangement f μ ≤ decreasingRearrangement g μ :=
  μ.decreasingRearrangement_mono h

/-- Almost-everywhere equal functions have equal decreasing rearrangements. -/
theorem decreasingRearrangement_congr_ae {E : Type*} [ENorm E] {μ : Measure α}
    {f g : α → E} (h : f =ᵐ[μ] g) :
    decreasingRearrangement f μ = decreasingRearrangement g μ :=
  μ.decreasingRearrangement_congr_ae (h.mono fun _ hx ↦ congrArg ENorm.eNorm hx)

/-- Negation invariance of `decreasingRearrangement`. -/
@[simp, grind =]
theorem decreasingRearrangement_neg {E : Type*} [SeminormedAddCommGroup E]
    (f : α → E) (μ : Measure α) (s : ℝ) :
    decreasingRearrangement (-f) μ s = decreasingRearrangement f μ s := by
  simp only [decreasingRearrangement, Pi.neg_apply, eNorm_neg]

/-- Scalar homogeneity of `decreasingRearrangement`. -/
theorem decreasingRearrangement_const_smul {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (c : 𝕜) (f : α → E) (μ : Measure α) (s : ℝ) :
    decreasingRearrangement (c • f) μ s = ‖c‖ₑ * decreasingRearrangement f μ s := by
  have h : (‖(c • f) ·‖ₑ) = fun x ↦ ‖c‖ₑ * ‖f x‖ₑ := by
    ext x
    exact eNorm_smul c (f x)
  rw [decreasingRearrangement_def, h, μ.decreasingRearrangement_const_mul,
    ← decreasingRearrangement_def]

/-- Decreasing rearrangement of an indicator function `A.indicator (fun _ ↦ v)`. -/
theorem decreasingRearrangement_indicator {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]
    (A : Set α) (v : E) (μ : Measure α) (s : ℝ) :
    decreasingRearrangement (A.indicator fun _ ↦ v) μ s =
      if ENNReal.ofReal s < μ A then ‖v‖ₑ else 0 := by
  have h : (‖A.indicator (fun _ ↦ v) ·‖ₑ) = A.indicator fun _ ↦ ‖v‖ₑ := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [decreasingRearrangement_def, h, μ.decreasingRearrangement_indicator]

/-- Shifted subadditivity of `decreasingRearrangement`:
`(f + g)*(s₁ + s₂) ≤ f*(s₁) + g*(s₂)` for `0 ≤ s₁, s₂`. -/
theorem decreasingRearrangement_add_le {E : Type*} [SeminormedAddCommGroup E]
    (f g : α → E) (μ : Measure α) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    decreasingRearrangement (f + g) μ (s₁ + s₂) ≤
      decreasingRearrangement f μ s₁ + decreasingRearrangement g μ s₂ :=
  (μ.decreasingRearrangement_mono (fun x ↦ eNorm_add_le (f x) (g x)) (s₁ + s₂)).trans
    (μ.decreasingRearrangement_add_le (‖f ·‖ₑ) (‖g ·‖ₑ) hs₁ hs₂)

/-- **Equimeasurability of the decreasing rearrangement.** On `((0, ∞), volume)`,
`decreasingRearrangement f μ` has the exact same distribution function as `f` on `(α, μ)`. -/
theorem distributionFn_decreasingRearrangement {E : Type*} [ENorm E]
    (f : α → E) (μ : Measure α) (t : ℝ≥0∞) :
    distributionFn (decreasingRearrangement f μ) (volume.restrict (Ioi (0 : ℝ))) t =
      distributionFn f μ t := by
  simpa [distributionFn, decreasingRearrangement] using
    μ.volume_restrict_setOf_lt_decreasingRearrangement (‖f ·‖ₑ) t

/-- **Cavalieri `L^p` identity for the decreasing rearrangement:** for `0 < p` and
`AEMeasurable (‖f ·‖ₑ) μ`, `∫⁻ x, ‖f x‖ₑ ^ p ∂μ = ∫⁻ s in Ioi 0, f*(s) ^ p`. -/
theorem lintegral_rpow_eq_lintegral_decreasingRearrangement {E : Type*} [ENorm E]
    {f : α → E} {μ : Measure α} (hf : AEMeasurable (‖f ·‖ₑ) μ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = ∫⁻ s in Ioi (0 : ℝ), decreasingRearrangement f μ s ^ p :=
  (μ.lintegral_rpow_decreasingRearrangement hf hp).symm

/-- **Hardy–Littlewood rearrangement inequality.** For arbitrary `ENorm`-valued functions
`f : α → E` and `g : α → F` whose extended norms are `AEMeasurable` with respect to `μ`,
`∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤ ∫⁻ s in Ioi 0, f*(s) * g*(s)`. -/
theorem hardyLittlewood_rearrangement_le {E F : Type*} [ENorm E] [ENorm F] {μ : Measure α}
    {f : α → E} {g : α → F} (hf : AEMeasurable (‖f ·‖ₑ) μ) (hg : AEMeasurable (‖g ·‖ₑ) μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤
      ∫⁻ s in Ioi (0 : ℝ), decreasingRearrangement f μ s * decreasingRearrangement g μ s := by
  rw [TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter μ hf hg,
    TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter (volume.restrict (Ioi (0 : ℝ)))
      (measurable_decreasingRearrangement f μ).aemeasurable
      (measurable_decreasingRearrangement g μ).aemeasurable]
  refine lintegral_mono fun s ↦ lintegral_mono fun t ↦ ?_
  have hSf : {u | ENNReal.ofReal t < decreasingRearrangement f μ u} =
      {u | ENNReal.ofReal u < distributionFn f μ (ENNReal.ofReal t)} :=
    μ.setOf_lt_decreasingRearrangement (‖f ·‖ₑ) (ENNReal.ofReal t)
  have hSg : {u | ENNReal.ofReal s < decreasingRearrangement g μ u} =
      {u | ENNReal.ofReal u < distributionFn g μ (ENNReal.ofReal s)} :=
    μ.setOf_lt_decreasingRearrangement (‖g ·‖ₑ) (ENNReal.ofReal s)
  rcases le_total (distributionFn f μ (ENNReal.ofReal t))
      (distributionFn g μ (ENNReal.ofReal s)) with hfg | hgf
  · have hinter :
        {u | ENNReal.ofReal t < decreasingRearrangement f μ u} ∩
          {u | ENNReal.ofReal s < decreasingRearrangement g μ u} =
        {u | ENNReal.ofReal t < decreasingRearrangement f μ u} := by
      rw [hSf, hSg]
      exact inter_eq_left.2 fun u hu ↦ hu.trans_le hfg
    rw [hinter]
    rw [show {u | ENNReal.ofReal t < decreasingRearrangement f μ u} =
        {u | ENNReal.ofReal t < μ.decreasingRearrangement (‖f ·‖ₑ) u} from rfl,
      μ.volume_restrict_setOf_lt_decreasingRearrangement (‖f ·‖ₑ) (ENNReal.ofReal t)]
    exact measure_mono inter_subset_left
  · have hinter :
        {u | ENNReal.ofReal t < decreasingRearrangement f μ u} ∩
          {u | ENNReal.ofReal s < decreasingRearrangement g μ u} =
        {u | ENNReal.ofReal s < decreasingRearrangement g μ u} := by
      rw [hSf, hSg]
      exact inter_eq_right.2 fun u hu ↦ hu.trans_le hgf
    rw [hinter]
    rw [show {u | ENNReal.ofReal s < decreasingRearrangement g μ u} =
        {u | ENNReal.ofReal s < μ.decreasingRearrangement (‖g ·‖ₑ) u} from rfl,
      μ.volume_restrict_setOf_lt_decreasingRearrangement (‖g ·‖ₑ) (ENNReal.ofReal s)]
    exact measure_mono inter_subset_right

end DecreasingRearrangement

/-! ### 3. Maximal Rearrangement -/

section MaximalRearrangement

variable {α : Type*} [MeasurableSpace α]

/-- The **maximal rearrangement** `f**(t)` of `f : α → E` with respect to `μ`, equal to
`essSup (‖f ·‖ₑ) μ` for `t ≤ 0` and `(1/t) ∫₀ᵗ f*(s) ds` for `t > 0`. -/
noncomputable def maximalRearrangement {E : Type*} [ENorm E]
    (f : α → E) (μ : Measure α) (t : ℝ) : ℝ≥0∞ :=
  μ.maximalRearrangement (‖f ·‖ₑ) t

/-- Definitional unfolding of `MeasureTheory.Lorentz.maximalRearrangement`. -/
theorem maximalRearrangement_def {E : Type*} [ENorm E]
    (f : α → E) (μ : Measure α) (t : ℝ) :
    maximalRearrangement f μ t = μ.maximalRearrangement (‖f ·‖ₑ) t := by rfl

/-- Hardy average formula for `maximalRearrangement` at positive `t > 0`. -/
theorem maximalRearrangement_eq_inv_mul_lintegral {E : Type*} [ENorm E]
    (f : α → E) (μ : Measure α) {t : ℝ} (ht : 0 < t) :
    maximalRearrangement f μ t =
      (ENNReal.ofReal t)⁻¹ * ∫⁻ s in Ioc 0 t, decreasingRearrangement f μ s :=
  μ.maximalRearrangement_of_pos (‖f ·‖ₑ) ht

/-- For `t ≤ 0`, `maximalRearrangement f μ t` equals `essSup (‖f ·‖ₑ) μ`. -/
theorem maximalRearrangement_of_nonpos {E : Type*} [ENorm E]
    (f : α → E) (μ : Measure α) {t : ℝ} (ht : t ≤ 0) :
    maximalRearrangement f μ t = essSup (‖f ·‖ₑ) μ :=
  μ.maximalRearrangement_of_nonpos (‖f ·‖ₑ) ht

/-- At `t = 0`, `maximalRearrangement f μ 0` equals `essSup (‖f ·‖ₑ) μ`. -/
@[simp]
theorem maximalRearrangement_zero {E : Type*} [ENorm E] (f : α → E) (μ : Measure α) :
    maximalRearrangement f μ 0 = essSup (‖f ·‖ₑ) μ :=
  μ.maximalRearrangement_zero (‖f ·‖ₑ)

/-- The maximal rearrangement of the zero function vanishes identically. -/
@[simp, grind =]
theorem maximalRearrangement_zero_fun {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]
    (μ : Measure α) (t : ℝ) :
    maximalRearrangement (0 : α → E) μ t = 0 := by
  have h0 : (‖(0 : α → E) ·‖ₑ) = (0 : α → ℝ≥0∞) := by ext x; simp
  rw [maximalRearrangement_def, h0, μ.maximalRearrangement_zero_fun]

/-- The maximal rearrangement pointwise dominates the decreasing rearrangement. -/
theorem decreasingRearrangement_le_maximalRearrangement {E : Type*} [ENorm E]
    (f : α → E) (μ : Measure α) (t : ℝ) :
    decreasingRearrangement f μ t ≤ maximalRearrangement f μ t :=
  μ.decreasingRearrangement_le_maximalRearrangement (‖f ·‖ₑ) t

/-- The maximal rearrangement is antitone on `ℝ`. -/
theorem antitone_maximalRearrangement {E : Type*} [ENorm E] (f : α → E) (μ : Measure α) :
    Antitone (maximalRearrangement f μ) :=
  μ.antitone_maximalRearrangement (‖f ·‖ₑ)

/-- The maximal rearrangement is antitone on `(0, ∞)`. -/
theorem antitoneOn_maximalRearrangement {E : Type*} [ENorm E] (f : α → E) (μ : Measure α) :
    AntitoneOn (maximalRearrangement f μ) (Ioi 0) :=
  (antitone_maximalRearrangement f μ).antitoneOn _

/-- Almost-everywhere norm monotonicity of `maximalRearrangement`. -/
theorem maximalRearrangement_mono_ae {E F : Type*} [ENorm E] [ENorm F] {μ : Measure α}
    {f : α → E} {g : α → F} (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    maximalRearrangement f μ ≤ maximalRearrangement g μ :=
  μ.maximalRearrangement_mono_ae h

/-- Almost-everywhere equal functions have equal maximal rearrangements. -/
theorem maximalRearrangement_congr_ae {E : Type*} [ENorm E] {μ : Measure α}
    {f g : α → E} (h : f =ᵐ[μ] g) :
    maximalRearrangement f μ = maximalRearrangement g μ :=
  μ.maximalRearrangement_congr_ae (h.mono fun _ hx ↦ congrArg ENorm.eNorm hx)

/-- Negation invariance of `maximalRearrangement`. -/
@[simp, grind =]
theorem maximalRearrangement_neg {E : Type*} [SeminormedAddCommGroup E]
    (f : α → E) (μ : Measure α) (t : ℝ) :
    maximalRearrangement (-f) μ t = maximalRearrangement f μ t := by
  simp only [maximalRearrangement, Pi.neg_apply, eNorm_neg]

/-- **Subadditivity of the maximal rearrangement (Calderón–Hardy–Littlewood):**
`(f + g)**(t) ≤ f**(t) + g**(t)` for all `t : ℝ`. -/
theorem maximalRearrangement_add_le {E : Type*} [SeminormedAddCommGroup E] {μ : Measure α}
    {f g : α → E} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) (t : ℝ) :
    maximalRearrangement (f + g) μ t ≤ maximalRearrangement f μ t + maximalRearrangement g μ t :=
  μ.maximalRearrangement_enorm_add_le hf hg t

/-- Scalar homogeneity of `maximalRearrangement`. -/
theorem maximalRearrangement_const_smul {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (c : 𝕜) (f : α → E) (μ : Measure α) (t : ℝ) :
    maximalRearrangement (c • f) μ t = ‖c‖ₑ * maximalRearrangement f μ t := by
  have h : (‖(c • f) ·‖ₑ) = fun x ↦ ‖c‖ₑ * ‖f x‖ₑ := by
    ext x
    exact eNorm_smul c (f x)
  rw [maximalRearrangement_def, h, μ.maximalRearrangement_const_mul, ← maximalRearrangement_def]

end MaximalRearrangement

/-! ### 4. Lorentz Quasi-Norm, `L^{p,p} = L^p`, Nesting, and Strictness Witnesses -/

section LorentzQuasiNorm

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The **Lorentz quasi-norm** `‖f‖_{L^{p,q}(μ)} : ℝ≥0∞`, bridged to the canonical
`MeasureTheory.eLorentzNorm`. -/
noncomputable def eLorentzNorm {E : Type*} [ENorm E]
    (f : α → E) (p q : ℝ≥0∞) (μ : Measure α) : ℝ≥0∞ :=
  MeasureTheory.eLorentzNorm f p q μ

/-- Membership in the **Lorentz space** `L^{p,q}(μ)`, bridged to the canonical
`MeasureTheory.MemLorentz`. -/
def MemLorentz {E : Type*} [TopologicalSpace E] [ENorm E]
    (f : α → E) (p q : ℝ≥0∞) (μ : Measure α) : Prop :=
  MeasureTheory.MemLorentz f p q μ

/-- Definitional bridge from `MeasureTheory.Lorentz.eLorentzNorm` to
`MeasureTheory.eLorentzNorm`. -/
theorem eLorentzNorm_def {E : Type*} [ENorm E] (f : α → E) (p q : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm f p q μ = MeasureTheory.eLorentzNorm f p q μ := by rfl

/-- Definitional bridge from `MeasureTheory.Lorentz.MemLorentz` to
`MeasureTheory.MemLorentz`. -/
theorem memLorentz_def {E : Type*} [TopologicalSpace E] [ENorm E]
    (f : α → E) (p q : ℝ≥0∞) (μ : Measure α) :
    MemLorentz f p q μ ↔ MeasureTheory.MemLorentz f p q μ := Iff.rfl

/-- Characterization of `MemLorentz`: almost-everywhere strong measurability and finiteness of
`eLorentzNorm`. -/
@[simp, grind =]
theorem memLorentz_iff {E : Type*} [TopologicalSpace E] [ENorm E] {f : α → E} {p q : ℝ≥0∞} :
    MemLorentz f p q μ ↔ AEStronglyMeasurable f μ ∧ eLorentzNorm f p q μ < ∞ :=
  MeasureTheory.memLorentz_iff

/-- `eLorentzNorm` vanishes on the zero function. -/
@[simp, grind =]
theorem eLorentzNorm_zero {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]
    (p q : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm (0 : α → E) p q μ = 0 :=
  MeasureTheory.eLorentzNorm_zero p q μ

/-- `eLorentzNorm` vanishes identically on the zero measure. -/
@[simp, grind =]
theorem eLorentzNorm_zero_measure {E : Type*} [ENorm E] (f : α → E) (p q : ℝ≥0∞) :
    eLorentzNorm f p q (0 : Measure α) = 0 :=
  MeasureTheory.eLorentzNorm_zero_measure f p q

/-- `eLorentzNorm` vanishes when the primary exponent is `0`. -/
@[simp, grind =]
theorem eLorentzNorm_exponent_zero_left {E : Type*} [ENorm E]
    (f : α → E) (q : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm f 0 q μ = 0 :=
  MeasureTheory.eLorentzNorm_exponent_zero_left f q μ

/-- `eLorentzNorm` vanishes when the secondary exponent is `0`. -/
@[simp, grind =]
theorem eLorentzNorm_exponent_zero_right {E : Type*} [ENorm E]
    (f : α → E) (p : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm f p 0 μ = 0 :=
  MeasureTheory.eLorentzNorm_exponent_zero_right f p μ

/-- Almost-everywhere equal functions have equal Lorentz quasi-norms. -/
theorem eLorentzNorm_congr_ae {E : Type*} [ENorm E] {f₁ f₂ : α → E} (h : f₁ =ᵐ[μ] f₂)
    (p q : ℝ≥0∞) :
    eLorentzNorm f₁ p q μ = eLorentzNorm f₂ p q μ :=
  MeasureTheory.eLorentzNorm_congr_ae h p q

/-- Negation invariance of `eLorentzNorm`. -/
@[simp, grind =]
theorem eLorentzNorm_neg {E : Type*} [SeminormedAddCommGroup E]
    (f : α → E) (p q : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm (-f) p q μ = eLorentzNorm f p q μ :=
  MeasureTheory.eLorentzNorm_neg f p q μ

/-- Scalar homogeneity of `eLorentzNorm`. -/
theorem eLorentzNorm_const_smul {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (k : 𝕜) (f : α → E) (p q : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm (k • f) p q μ = ‖k‖ₑ * eLorentzNorm f p q μ :=
  MeasureTheory.eLorentzNorm_const_smul k f p q μ

/-- Quasi-triangle inequality for `eLorentzNorm`. -/
theorem eLorentzNorm_add_le {E : Type*} [SeminormedAddCommGroup E]
    (f g : α → E) {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hq0 : q ≠ 0) (μ : Measure α) :
    eLorentzNorm (f + g) p q μ ≤
      ENNReal.ofReal (2 ^ ((p⁻¹).toReal + max ((q⁻¹).toReal - 1) 0)) *
        (eLorentzNorm f p q μ + eLorentzNorm g p q μ) :=
  MeasureTheory.eLorentzNorm_add_le f g hp0 hq0 μ

/-- Evaluation of `eLorentzNorm` on an indicator function for `0 < p, q < ∞`. -/
theorem eLorentzNorm_indicator {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]
    (A : Set α) (v : E) {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (hq0 : q ≠ 0) (hqtop : q ≠ ∞) (μ : Measure α) :
    eLorentzNorm (A.indicator fun _ ↦ v) p q μ =
      ENNReal.ofReal (p.toReal / q.toReal) ^ (q⁻¹).toReal * μ A ^ (p⁻¹).toReal * ‖v‖ₑ :=
  MeasureTheory.eLorentzNorm_indicator A v hp0 hptop hq0 hqtop μ

/-- Evaluation of the weak-`L^p` quasi-norm `eLorentzNorm · p ∞ μ` on an indicator function. -/
theorem eLorentzNorm_indicator_top_right {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]
    (A : Set α) (v : E) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (μ : Measure α) :
    eLorentzNorm (A.indicator fun _ ↦ v) p ∞ μ = μ A ^ (p⁻¹).toReal * ‖v‖ₑ :=
  MeasureTheory.eLorentzNorm_indicator_top_right A v hp0 hptop μ

/-- The zero function belongs to `L^{p,q}(μ)`. -/
theorem MemLorentz.zero {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]
    {p q : ℝ≥0∞} {μ : Measure α} :
    MemLorentz (0 : α → E) p q μ :=
  MeasureTheory.MemLorentz.zero

/-- Almost-everywhere invariance of `MemLorentz`. -/
theorem MemLorentz.congr_ae {E : Type*} [TopologicalSpace E] [ENorm E]
    {f₁ f₂ : α → E} {p q : ℝ≥0∞} (hf₁ : MemLorentz f₁ p q μ) (h : f₁ =ᵐ[μ] f₂) :
    MemLorentz f₂ p q μ :=
  MeasureTheory.MemLorentz.congr_ae hf₁ h

/-- Closure of `MemLorentz` under addition. -/
theorem MemLorentz.add {E : Type*} [SeminormedAddCommGroup E]
    {f g : α → E} {p q : ℝ≥0∞} (hf : MemLorentz f p q μ) (hg : MemLorentz g p q μ) :
    MemLorentz (f + g) p q μ :=
  MeasureTheory.MemLorentz.add hf hg

/-- Closure of `MemLorentz` under negation. -/
theorem MemLorentz.neg {E : Type*} [SeminormedAddCommGroup E]
    {f : α → E} {p q : ℝ≥0∞} (hf : MemLorentz f p q μ) :
    MemLorentz (-f) p q μ :=
  MeasureTheory.MemLorentz.neg hf

/-- Closure of `MemLorentz` under subtraction. -/
theorem MemLorentz.sub {E : Type*} [SeminormedAddCommGroup E]
    {f g : α → E} {p q : ℝ≥0∞} (hf : MemLorentz f p q μ) (hg : MemLorentz g p q μ) :
    MemLorentz (f - g) p q μ :=
  MeasureTheory.MemLorentz.sub hf hg

/-- Closure of `MemLorentz` under scalar multiplication. -/
theorem MemLorentz.const_smul {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f : α → E} {p q : ℝ≥0∞} (hf : MemLorentz f p q μ) (k : 𝕜) :
    MemLorentz (k • f) p q μ :=
  MeasureTheory.MemLorentz.const_smul hf k

/-- **Diagonal identification `L^{p,p} = L^p`:** for `AEStronglyMeasurable f μ`,
`eLorentzNorm f p p μ = eLpNorm f p μ`. -/
theorem eLorentzNorm_same_eq_eLpNorm {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    {f : α → E} (hf : AEStronglyMeasurable f μ) (p : ℝ≥0∞) :
    eLorentzNorm f p p μ = eLpNorm f p μ :=
  MeasureTheory.eLorentzNorm_same_eq_eLpNorm hf p

/-- **Diagonal space equality `L^{p,p}(μ) = L^p(μ)`:** `MemLorentz f p p μ ↔ MemLp f p μ`. -/
theorem memLorentz_same_iff_memLp {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    (f : α → E) (p : ℝ≥0∞) (μ : Measure α) :
    MemLorentz f p p μ ↔ MemLp f p μ :=
  MeasureTheory.memLorentz_same_iff_memLp f p μ

/-- **Weak-`L^p` duality formula:** for `0 < p < ∞`,
`eLorentzNorm f p ∞ μ = ⨆ t ∈ Ioi 0, t * d_f(t) ^ (1/p)`. -/
theorem eLorentzNorm_top_right_eq_iSup_distributionFn {E : Type*} [ENorm E]
    (f : α → E) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (μ : Measure α) :
    eLorentzNorm f p ∞ μ =
      ⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal t * distributionFn f μ (ENNReal.ofReal t) ^ (p⁻¹).toReal :=
  MeasureTheory.eLorentzNorm_top_right_eq_iSup_meas_lt f hp0 hptop μ

/-- **Distribution-integral formula for `L^{p,q}`:** for `0 < p, q < ∞`,
`‖f‖_{L^{p,q}}^q = p * ∫₀^∞ t^{q-1} d_f(t)^{q/p} dt`. -/
theorem eLorentzNorm_rpow_eq_lintegral_distributionFn {E : Type*} [ENorm E]
    (f : α → E) {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (hq0 : q ≠ 0) (hqtop : q ≠ ∞) (μ : Measure α) :
    eLorentzNorm f p q μ ^ q.toReal =
      ENNReal.ofReal p.toReal *
        ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal t ^ (q.toReal - 1) *
            distributionFn f μ (ENNReal.ofReal t) ^ (q.toReal / p.toReal) := by
  rw [eLorentzNorm_def,
    MeasureTheory.eLorentzNorm_rpow_eq_mul_lintegral_meas_lt f hp0 hptop hq0 hqtop μ]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [ENNReal.ofReal_rpow_of_pos ht, distributionFn_def]

/-- **Lorentz exponent nesting:** for `0 < p < ∞` and `0 < q₁ ≤ q₂ ≤ ∞`,
`eLorentzNorm f p q₂ μ ≤ (q₁ / p) ^ (1/q₁ - 1/q₂) * eLorentzNorm f p q₁ μ`. -/
theorem eLorentzNorm_le_of_exponent_le {E : Type*} [ENorm E]
    (f : α → E) {p q₁ q₂ : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (hq₁0 : q₁ ≠ 0) (hle : q₁ ≤ q₂) (μ : Measure α) :
    eLorentzNorm f p q₂ μ ≤
      ENNReal.ofReal ((q₁.toReal / p.toReal) ^ ((q₁⁻¹).toReal - (q₂⁻¹).toReal)) *
        eLorentzNorm f p q₁ μ :=
  MeasureTheory.eLorentzNorm_le_of_exponent_le f hp0 hptop hq₁0 hle μ

/-- **Lorentz space nesting `L^{p,q₁}(μ) ⊆ L^{p,q₂}(μ)`** for `0 < p < ∞` and `0 < q₁ ≤ q₂ ≤ ∞`. -/
theorem MemLorentz.mono_exponent {E : Type*} [TopologicalSpace E] [ENorm E]
    {f : α → E} {p q₁ q₂ : ℝ≥0∞} (hf : MemLorentz f p q₁ μ)
    (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hq₁0 : q₁ ≠ 0) (hle : q₁ ≤ q₂) :
    MemLorentz f p q₂ μ :=
  MeasureTheory.MemLorentz.mono_exponent hf hp0 hptop hq₁0 hle

/-- **Strictness of the Lorentz inclusion `L^{p,q} ⊊ L^{p,∞}`:** for every `0 < p < ∞`, there is a
function on `((0, ∞), volume)` with unit `L^{p,∞}` quasi-norm that lies outside `L^{p,q}` for every
finite `0 < q < ∞`. -/
theorem exists_memLorentz_top_and_not_memLorentz {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    ∃ f : ℝ → ℝ,
      eLorentzNorm f p ∞ (volume.restrict (Ioi 0)) = 1 ∧
      MemLorentz f p ∞ (volume.restrict (Ioi 0)) ∧
      ∀ q : ℝ≥0∞, q ≠ 0 → q ≠ ∞ → ¬ MemLorentz f p q (volume.restrict (Ioi 0)) :=
  MeasureTheory.exists_memLorentz_top_and_not_memLorentz hp0 hptop

/-- **Strictness and sharpness witness for the Hardy–Littlewood rearrangement inequality** on
`(Fin 2, Measure.count)`: the anti-aligned pair `f = (2, 1)`, `g = (1, 2)` achieves strict
inequality `4 < 5`, while the co-monotone pair `(f, f)` achieves equality `5 = 5`. -/
theorem exists_hardyLittlewood_rearrangement_strict :
    ∃ f g : Fin 2 → ℝ≥0∞,
      (∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂Measure.count <
        ∫⁻ s in Ioi (0 : ℝ),
          decreasingRearrangement f Measure.count s *
            decreasingRearrangement g Measure.count s) ∧
      (∫⁻ x, ‖f x‖ₑ * ‖f x‖ₑ ∂Measure.count =
        ∫⁻ s in Ioi (0 : ℝ),
          decreasingRearrangement f Measure.count s *
            decreasingRearrangement f Measure.count s) := by
  let f : Fin 2 → ℝ≥0∞ := fun i ↦ if i = 0 then 2 else 1
  let g : Fin 2 → ℝ≥0∞ := fun i ↦ if i = 0 then 1 else 2
  have hsq : ∀ a : ℝ≥0∞, a * a = a ^ (2 : ℝ) := fun a ↦ by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq]
  have hff : ∫⁻ x, ‖f x‖ₑ * ‖f x‖ₑ ∂Measure.count =
      ∫⁻ s in Ioi (0 : ℝ),
        decreasingRearrangement f Measure.count s *
          decreasingRearrangement f Measure.count s := by
    simpa [hsq] using
      lintegral_rpow_eq_lintegral_decreasingRearrangement (f := f) (μ := Measure.count)
        (Measurable.of_discrete.aemeasurable) (by norm_num : (0 : ℝ) < 2)
  refine ⟨f, g, ?_, hff⟩
  have hdist : ∀ t : ℝ≥0∞, distributionFn g Measure.count t = distributionFn f Measure.count t := by
    intro t
    simp only [distributionFn, eNorm_eq_self]
    rcases lt_or_ge t 1 with h1 | h1
    · have hg : {x : Fin 2 | t < g x} = univ := by
        ext x; fin_cases x <;> simp [g, h1, h1.trans (by norm_num : (1 : ℝ≥0∞) < 2)]
      have hf : {x : Fin 2 | t < f x} = univ := by
        ext x; fin_cases x <;> simp [f, h1, h1.trans (by norm_num : (1 : ℝ≥0∞) < 2)]
      rw [hg, hf]
    · rcases lt_or_ge t 2 with h2 | h2
      · have hg : {x : Fin 2 | t < g x} = {1} := by
          ext x; fin_cases x <;> simp [g, h1.not_gt, h2]
        have hf : {x : Fin 2 | t < f x} = {0} := by
          ext x; fin_cases x <;> simp [f, h1.not_gt, h2]
        rw [hg, hf, Measure.count_singleton, Measure.count_singleton]
      · have hg : {x : Fin 2 | t < g x} = ∅ := by
          ext x
          fin_cases x <;>
            simp [g, h2.not_gt, (le_trans (by norm_num : (1 : ℝ≥0∞) ≤ 2) h2).not_gt]
        have hf : {x : Fin 2 | t < f x} = ∅ := by
          ext x
          fin_cases x <;>
            simp [f, h2.not_gt, (le_trans (by norm_num : (1 : ℝ≥0∞) ≤ 2) h2).not_gt]
        rw [hg, hf]
  have hrearr : decreasingRearrangement g Measure.count =
      decreasingRearrangement f Measure.count := by
    ext s
    rw [decreasingRearrangement_eq_sInf, decreasingRearrangement_eq_sInf]
    simp only [hdist]
  rw [hrearr, ← hff, lintegral_count, lintegral_count, tsum_fintype, tsum_fintype]
  simp only [Fin.sum_univ_two, eNorm_eq_self, f, g, ↓reduceIte, Fin.one_eq_zero_iff,
    OfNat.ofNat_ne_one]
  norm_num

end LorentzQuasiNorm

end MeasureTheory.Lorentz
