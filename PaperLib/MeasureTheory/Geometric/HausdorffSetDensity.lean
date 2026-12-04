module

public import Mathlib.MeasureTheory.Measure.Hausdorff

import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Order.Filter.ENNReal
import TauCeti.MeasureTheory.Covering.HausdorffDensity
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Raw Hausdorff Set-Density (Federer 2.10.17–2.10.19) and Hausdorff Regularity

This module develops raw $d$-dimensional Hausdorff ball density, the supremum set-density ratio
over arbitrary small neighborhoods, Federer's fundamental density theorems (Federer 2.10.17–2.10.19)
on arbitrary metric Borel spaces without ambient separability or set measurability assumptions,
and raw $m$-Hausdorff regularity of finite-measure null-measurable sets.

## Main declarations

- **Definitions and APIs**:
  `MeasureTheory.hausdorffBallDensity` (`_def`, `_empty`, `_eq_zero_of_nonpos`, `_mono`,
  `_natCast`),
  `MeasureTheory.hausdorffSetSupRatio` (`_def`, `_empty`, `_zero`, `_mono_set`, `_mono`,
  `monotone_hausdorffSetSupRatio`, `le_hausdorffSetSupRatio`, `hausdorffSetSupRatio_le`,
  `hausdorffBallDensity_le_hausdorffSetSupRatio`),
  `MeasureTheory.IsHausdorffRegular` (`_def`, `_iff`, `.nullMeasurableSet`, `.measure_ne_top`,
  `.measure_lt_top`, `.ae_tendsto`, `.ae_tendsto_hausdorffBallDensity`,
  `_iff_hausdorffBallDensity`, `_iff_closedBall`, `.ae_tendsto_closedBall`,
  `isHausdorffRegular_empty`, `isHausdorffRegular_of_null`, `isHausdorffRegular_congr`).
- **Open- vs. closed-ball density equivalence**:
  `MeasureTheory.liminf_hausdorffMeasure_inter_ball_div_eq_closedBall`,
  `MeasureTheory.limsup_hausdorffMeasure_inter_ball_div_eq_closedBall`,
  `MeasureTheory.tendsto_hausdorffMeasure_inter_ball_div_iff_closedBall`,
  `MeasureTheory.tendsto_hausdorffBallDensity_iff_closedBall`.
- **Federer 2.10.19 upper and exterior zero density**:
  `MeasureTheory.ae_limsup_hausdorffMeasure_inter_ball_div_le_one`,
  `MeasureTheory.ae_limsup_hausdorffBallDensity_le_one`,
  `MeasureTheory.ae_tendsto_hausdorffMeasure_inter_ball_div_zero_of_notMem`,
  `MeasureTheory.ae_tendsto_hausdorffBallDensity_zero_of_notMem`.
- **Federer 2.10.17–2.10.18 set-density theorem**:
  `MeasureTheory.ae_tendsto_hausdorffSetSupRatio`,
  `MeasureTheory.IsHausdorffRegular.ae_tendsto_hausdorffSetSupRatio`.
- **Hausdorff regularity permanence and witnesses**:
  `MeasureTheory.IsHausdorffRegular.subset`,
  `MeasureTheory.IsHausdorffRegular.inter`,
  `MeasureTheory.IsHausdorffRegular.diff`,
  `MeasureTheory.IsHausdorffRegular.union`,
  `MeasureTheory.isHausdorffRegular_Icc`,
  `MeasureTheory.isHausdorffRegular_Icc_zero_one`,
  `MeasureTheory.not_isHausdorffRegular_univ_real`.
-/

@[expose] public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Definitions and Basic API -/

section BallDensityDef

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The raw `d`-dimensional Hausdorff ball density of `E` at `x` and scale `r`:
`μH[d] (E ∩ Metric.ball x r) / (2 * ENNReal.ofReal r) ^ d`. -/
noncomputable def hausdorffBallDensity (d : ℝ) (E : Set X) (x : X) (r : ℝ) : ℝ≥0∞ :=
  μH[d] (E ∩ Metric.ball x r) / (2 * ENNReal.ofReal r) ^ d

/-- Definitional unfolding of `MeasureTheory.hausdorffBallDensity`. -/
theorem hausdorffBallDensity_def (d : ℝ) (E : Set X) (x : X) (r : ℝ) :
    hausdorffBallDensity d E x r =
      μH[d] (E ∩ Metric.ball x r) / (2 * ENNReal.ofReal r) ^ d := rfl

@[simp, grind =]
theorem hausdorffBallDensity_empty (d : ℝ) (x : X) (r : ℝ) :
    hausdorffBallDensity d (∅ : Set X) x r = 0 := by
  simp [hausdorffBallDensity]

@[simp, grind =]
theorem hausdorffBallDensity_eq_zero_of_nonpos (d : ℝ) (E : Set X) (x : X) {r : ℝ}
    (hr : r ≤ 0) : hausdorffBallDensity d E x r = 0 := by
  simp [hausdorffBallDensity, Metric.ball_eq_empty.mpr hr]

/-- Monotonicity of `MeasureTheory.hausdorffBallDensity` in the set argument. -/
theorem hausdorffBallDensity_mono {d : ℝ} {E F : Set X} (hEF : E ⊆ F) (x : X) (r : ℝ) :
    hausdorffBallDensity d E x r ≤ hausdorffBallDensity d F x r :=
  ENNReal.div_le_div_right (measure_mono (inter_subset_inter_left _ hEF)) _

/-- Expression for `MeasureTheory.hausdorffBallDensity` at a natural-number dimension. -/
theorem hausdorffBallDensity_natCast (m : ℕ) (E : Set X) (x : X) (r : ℝ) :
    hausdorffBallDensity (m : ℝ) E x r =
      μH[(m : ℝ)] (E ∩ Metric.ball x r) / (2 * ENNReal.ofReal r) ^ m := by
  simp [hausdorffBallDensity, ENNReal.rpow_natCast]

end BallDensityDef

section SetSupRatioDef

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The raw `d`-dimensional Hausdorff supremum set-density ratio of `E` at `x` below extended
diameter scale `δ`: `sSup` of `μH[d] (E ∩ S) / Metric.ediam S ^ d` over sets `S` containing `x`
with `Metric.ediam S < δ`. -/
noncomputable def hausdorffSetSupRatio (d : ℝ) (E : Set X) (x : X) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  sSup ((fun S : Set X ↦ μH[d] (E ∩ S) / Metric.ediam S ^ d) ''
    {S : Set X | x ∈ S ∧ Metric.ediam S < δ})

/-- Definitional unfolding of `MeasureTheory.hausdorffSetSupRatio`. -/
theorem hausdorffSetSupRatio_def (d : ℝ) (E : Set X) (x : X) (δ : ℝ≥0∞) :
    hausdorffSetSupRatio d E x δ =
      sSup ((fun S : Set X ↦ μH[d] (E ∩ S) / Metric.ediam S ^ d) ''
        {S : Set X | x ∈ S ∧ Metric.ediam S < δ}) := rfl

@[simp, grind =]
theorem hausdorffSetSupRatio_empty (d : ℝ) (x : X) (δ : ℝ≥0∞) :
    hausdorffSetSupRatio d (∅ : Set X) x δ = 0 := by
  refine le_antisymm (sSup_le ?_) bot_le
  rintro _ ⟨S, _, rfl⟩
  simp

@[simp, grind =]
theorem hausdorffSetSupRatio_zero (d : ℝ) (E : Set X) (x : X) :
    hausdorffSetSupRatio d E x 0 = 0 := by
  simp [hausdorffSetSupRatio]

/-- Monotonicity of `MeasureTheory.hausdorffSetSupRatio` in the set argument. -/
theorem hausdorffSetSupRatio_mono_set {d : ℝ} {E F : Set X} (hEF : E ⊆ F) (x : X) (δ : ℝ≥0∞) :
    hausdorffSetSupRatio d E x δ ≤ hausdorffSetSupRatio d F x δ := by
  refine sSup_le ?_
  rintro _ ⟨S, hS, rfl⟩
  exact (ENNReal.div_le_div_right (measure_mono (inter_subset_inter_left _ hEF)) _).trans
    (le_sSup (mem_image_of_mem _ hS))

/-- Monotonicity of `MeasureTheory.hausdorffSetSupRatio` in the diameter scale `δ`. -/
theorem hausdorffSetSupRatio_mono (d : ℝ) (E : Set X) (x : X) {δ₁ δ₂ : ℝ≥0∞}
    (hδ : δ₁ ≤ δ₂) : hausdorffSetSupRatio d E x δ₁ ≤ hausdorffSetSupRatio d E x δ₂ := by
  refine sSup_le ?_
  rintro _ ⟨S, hS, rfl⟩
  exact le_sSup (mem_image_of_mem _ ⟨hS.1, hS.2.trans_le hδ⟩)

/-- `hausdorffSetSupRatio d E x` is monotone in the diameter scale. -/
theorem monotone_hausdorffSetSupRatio (d : ℝ) (E : Set X) (x : X) :
    Monotone (hausdorffSetSupRatio d E x) :=
  fun _ _ h ↦ hausdorffSetSupRatio_mono d E x h

/-- Upper bound on a single set ratio by `MeasureTheory.hausdorffSetSupRatio`. -/
theorem le_hausdorffSetSupRatio {d : ℝ} {E S : Set X} {x : X} {δ : ℝ≥0∞}
    (hx : x ∈ S) (hS : Metric.ediam S < δ) :
    μH[d] (E ∩ S) / Metric.ediam S ^ d ≤ hausdorffSetSupRatio d E x δ :=
  le_sSup (mem_image_of_mem _ ⟨hx, hS⟩)

/-- Upper bound criterion for `MeasureTheory.hausdorffSetSupRatio`. -/
theorem hausdorffSetSupRatio_le {d : ℝ} {E : Set X} {x : X} {δ c : ℝ≥0∞}
    (h : ∀ S : Set X, x ∈ S → Metric.ediam S < δ → μH[d] (E ∩ S) / Metric.ediam S ^ d ≤ c) :
    hausdorffSetSupRatio d E x δ ≤ c := by
  refine sSup_le ?_
  rintro _ ⟨S, hS, rfl⟩
  exact h S hS.1 hS.2

end SetSupRatioDef

section HausdorffRegularDef

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Comparison between `MeasureTheory.hausdorffBallDensity` and
`MeasureTheory.hausdorffSetSupRatio` when `0 ≤ d`, `0 < r`, and `2 * ENNReal.ofReal r < δ`. -/
theorem hausdorffBallDensity_le_hausdorffSetSupRatio {d : ℝ} (hd : 0 ≤ d) (E : Set X) (x : X)
    {r : ℝ} (hr : 0 < r) {δ : ℝ≥0∞} (hδ : 2 * ENNReal.ofReal r < δ) :
    hausdorffBallDensity d E x r ≤ hausdorffSetSupRatio d E x δ := by
  have hed : Metric.ediam (Metric.ball x r) ≤ 2 * ENNReal.ofReal r := by
    refine (Metric.ediam_le_of_forall_dist_le (C := 2 * r) fun y hy z hz ↦ ?_).trans_eq ?_
    · rw [Metric.mem_ball] at hy hz
      linarith [dist_triangle_right y z x]
    · rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hpow : Metric.ediam (Metric.ball x r) ^ d ≤ (2 * ENNReal.ofReal r) ^ d :=
    ENNReal.rpow_le_rpow hed hd
  exact (ENNReal.div_le_div_left hpow _).trans
    (le_hausdorffSetSupRatio (Metric.mem_ball_self hr) (hed.trans_lt hδ))

/-- A subset `E` of a metric Borel space `X` is `m`-Hausdorff regular if it is
`μH[(m : ℝ)]`-null-measurable, has finite `μH[(m : ℝ)]`-measure, and satisfies
`μH[(m : ℝ)] (E ∩ Metric.ball x r) / (2 * ENNReal.ofReal r) ^ m → 1` as `r → 0⁺` for
`μH[(m : ℝ)]`-almost every `x ∈ E`. -/
def IsHausdorffRegular (m : ℕ) (E : Set X) : Prop :=
  NullMeasurableSet E μH[(m : ℝ)] ∧ μH[(m : ℝ)] E ≠ ⊤ ∧
    ∀ᵐ x ∂μH[(m : ℝ)], x ∈ E →
      Tendsto (fun r ↦ μH[(m : ℝ)] (E ∩ Metric.ball x r) / (2 * ENNReal.ofReal r) ^ m)
        (𝓝[>] 0) (𝓝 1)

/-- Definitional unfolding of `MeasureTheory.IsHausdorffRegular`. -/
theorem isHausdorffRegular_def (m : ℕ) (E : Set X) :
    IsHausdorffRegular m E =
      (NullMeasurableSet E μH[(m : ℝ)] ∧ μH[(m : ℝ)] E ≠ ⊤ ∧
        ∀ᵐ x ∂μH[(m : ℝ)], x ∈ E →
          Tendsto (fun r ↦ μH[(m : ℝ)] (E ∩ Metric.ball x r) / (2 * ENNReal.ofReal r) ^ m)
            (𝓝[>] 0) (𝓝 1)) := rfl

@[simp, grind =]
theorem isHausdorffRegular_iff {m : ℕ} {E : Set X} :
    IsHausdorffRegular m E ↔
      NullMeasurableSet E μH[(m : ℝ)] ∧ μH[(m : ℝ)] E ≠ ⊤ ∧
        ∀ᵐ x ∂μH[(m : ℝ)], x ∈ E →
          Tendsto (fun r ↦ μH[(m : ℝ)] (E ∩ Metric.ball x r) / (2 * ENNReal.ofReal r) ^ m)
            (𝓝[>] 0) (𝓝 1) := Iff.rfl

/-- An `m`-Hausdorff regular set is `μH[(m : ℝ)]`-null-measurable. -/
theorem IsHausdorffRegular.nullMeasurableSet {m : ℕ} {E : Set X}
    (h : IsHausdorffRegular m E) : NullMeasurableSet E μH[(m : ℝ)] := h.1

/-- An `m`-Hausdorff regular set has finite `μH[(m : ℝ)]`-measure. -/
theorem IsHausdorffRegular.measure_ne_top {m : ℕ} {E : Set X}
    (h : IsHausdorffRegular m E) : μH[(m : ℝ)] E ≠ ⊤ := h.2.1

/-- An `m`-Hausdorff regular set has `μH[(m : ℝ)]`-measure strictly less than `⊤`. -/
theorem IsHausdorffRegular.measure_lt_top {m : ℕ} {E : Set X}
    (h : IsHausdorffRegular m E) : μH[(m : ℝ)] E < ⊤ := h.2.1.lt_top

/-- At `μH[(m : ℝ)]`-almost every point of an `m`-Hausdorff regular set, its raw `m`-dimensional
ball density tends to `1`. -/
theorem IsHausdorffRegular.ae_tendsto {m : ℕ} {E : Set X} (h : IsHausdorffRegular m E) :
    ∀ᵐ x ∂μH[(m : ℝ)], x ∈ E →
      Tendsto (fun r ↦ μH[(m : ℝ)] (E ∩ Metric.ball x r) / (2 * ENNReal.ofReal r) ^ m)
        (𝓝[>] 0) (𝓝 1) := h.2.2

/-- Ball-density form of `MeasureTheory.IsHausdorffRegular.ae_tendsto`. -/
theorem IsHausdorffRegular.ae_tendsto_hausdorffBallDensity {m : ℕ} {E : Set X}
    (h : IsHausdorffRegular m E) :
    ∀ᵐ x ∂μH[(m : ℝ)], x ∈ E →
      Tendsto (hausdorffBallDensity (m : ℝ) E x) (𝓝[>] 0) (𝓝 1) :=
  h.2.2.mono fun x hx hxE ↦ (hx hxE).congr fun r ↦ (hausdorffBallDensity_natCast m E x r).symm

/-- Characterization of `MeasureTheory.IsHausdorffRegular` in terms of
`MeasureTheory.hausdorffBallDensity`. -/
theorem isHausdorffRegular_iff_hausdorffBallDensity {m : ℕ} {E : Set X} :
    IsHausdorffRegular m E ↔
      NullMeasurableSet E μH[(m : ℝ)] ∧ μH[(m : ℝ)] E ≠ ⊤ ∧
        ∀ᵐ x ∂μH[(m : ℝ)], x ∈ E →
          Tendsto (hausdorffBallDensity (m : ℝ) E x) (𝓝[>] 0) (𝓝 1) := by
  have hfun (x : X) :
      hausdorffBallDensity (m : ℝ) E x =
        fun r ↦ μH[(m : ℝ)] (E ∩ Metric.ball x r) / (2 * ENNReal.ofReal r) ^ m :=
    funext (hausdorffBallDensity_natCast m E x)
  simp_rw [isHausdorffRegular_iff, hfun]

/-- The empty set is `m`-Hausdorff regular in every metric Borel space and every dimension `m`. -/
theorem isHausdorffRegular_empty (m : ℕ) : IsHausdorffRegular m (∅ : Set X) :=
  ⟨MeasurableSet.empty.nullMeasurableSet, by simp, Eventually.of_forall fun _ hx ↦ False.elim hx⟩

/-- Every `μH[(m : ℝ)]`-null set is `m`-Hausdorff regular. -/
theorem isHausdorffRegular_of_null {m : ℕ} {E : Set X} (hE : μH[(m : ℝ)] E = 0) :
    IsHausdorffRegular m E := by
  refine ⟨NullMeasurableSet.of_null hE, by simp [hE], ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hE] with x hx hxE
  exact False.elim (hx hxE)

/-- `MeasureTheory.IsHausdorffRegular` is invariant under `μH[(m : ℝ)]`-almost everywhere set
equality. -/
theorem isHausdorffRegular_congr {m : ℕ} {E F : Set X} (hEF : E =ᵐ[μH[(m : ℝ)]] F) :
    IsHausdorffRegular m E ↔ IsHausdorffRegular m F := by
  have hinter (x : X) (r : ℝ) :
      μH[(m : ℝ)] (E ∩ Metric.ball x r) = μH[(m : ℝ)] (F ∩ Metric.ball x r) :=
    measure_congr (hEF.inter .rfl)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine ⟨h.nullMeasurableSet.congr hEF, ?_, ?_⟩
    · rw [← measure_congr hEF]; exact h.measure_ne_top
    · filter_upwards [h.ae_tendsto, hEF] with x hx hxeq hxF
      simpa only [hinter] using hx (hxeq.mpr hxF)
  · refine ⟨h.nullMeasurableSet.congr hEF.symm, ?_, ?_⟩
    · rw [measure_congr hEF]; exact h.measure_ne_top
    · filter_upwards [h.ae_tendsto, hEF] with x hx hxeq hxE
      simpa only [← hinter] using hx (hxeq.mp hxE)

end HausdorffRegularDef

/-! ### 2. Open-Ball versus Closed-Ball Density Equivalence -/

section BallClosedBallEquiv

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma ofReal_two_mul_rpow_eq (r d : ℝ) :
    ENNReal.ofReal (2 * r) ^ d = (2 * ENNReal.ofReal r) ^ d := by
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

private lemma ofReal_rpow_ne_zero {r : ℝ} (hr : 0 < r) (d : ℝ) : ENNReal.ofReal r ^ d ≠ 0 :=
  (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hr) ENNReal.ofReal_ne_top).ne'

private lemma ofReal_rpow_ne_top {r : ℝ} (hr : 0 < r) (d : ℝ) : ENNReal.ofReal r ^ d ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top

private lemma tendsto_mul_nhdsGT_zero {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun r : ℝ ↦ θ * r) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using ((continuous_const_mul θ).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun _ (hr : 0 < _) ↦ mul_pos hθ hr)

private lemma continuousAt_ofReal_rpow_of_pos {r : ℝ} (hr : 0 < r) (d : ℝ) :
    ContinuousAt (fun s : ℝ ↦ ENNReal.ofReal s ^ d) r :=
  (ENNReal.continuous_ofReal.continuousAt.comp
    (Real.continuousAt_rpow_const r d (Or.inl hr.ne'))).congr
    (eventually_of_mem (Ioi_mem_nhds hr) fun _ (hs : 0 < _) ↦ (ENNReal.ofReal_rpow_of_pos hs).symm)

private lemma le_of_forall_Ioo_mul_le {a b : ℝ≥0∞} (d : ℝ)
    (h : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal θ ^ d * a ≤ b) : a ≤ b := by
  have h1 : Tendsto (fun θ : ℝ ↦ ENNReal.ofReal θ ^ d) (𝓝[<] 1) (𝓝 1) := by
    simpa using (continuousAt_ofReal_rpow_of_pos zero_lt_one d).tendsto.mono_left nhdsWithin_le_nhds
  simpa using le_of_tendsto (ENNReal.Tendsto.mul_const h1 (Or.inl one_ne_zero))
    (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) h)

private lemma closedBall_mul_div_le_ball_div (d : ℝ) (E : Set X) (x : X) {θ r : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hr : 0 < r) :
    ENNReal.ofReal θ ^ d *
        (μH[d] (E ∩ Metric.closedBall x (θ * r)) / (2 * ENNReal.ofReal (θ * r)) ^ d) ≤
      μH[d] (E ∩ Metric.ball x r) / (2 * ENNReal.ofReal r) ^ d := by
  have h2r0 : (2 : ℝ≥0∞) * ENNReal.ofReal r ≠ 0 :=
    mul_ne_zero two_ne_zero (ENNReal.ofReal_pos.mpr hr).ne'
  rw [ENNReal.ofReal_mul hθ.1.le, mul_left_comm,
    ENNReal.mul_rpow_of_ne_zero (ENNReal.ofReal_pos.mpr hθ.1).ne' h2r0, ← mul_div_assoc,
    ENNReal.mul_div_mul_left _ _ (ofReal_rpow_ne_zero hθ.1 d) (ofReal_rpow_ne_top hθ.1 d)]
  exact ENNReal.div_le_div_right (measure_mono
    (inter_subset_inter_right _ (Metric.closedBall_subset_ball (by nlinarith [hθ.2])))) _

private lemma liminf_comp_le {f : ℝ → ℝ≥0∞} {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝[>] 0)) :
    liminf f (𝓝[>] 0) ≤ liminf (fun r ↦ f (g r)) (𝓝[>] 0) :=
  sSup_le fun _ hb ↦ le_liminf_of_le (by isBoundedDefault) (hg.eventually hb)

private lemma limsup_comp_ge {f : ℝ → ℝ≥0∞} {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝[>] 0)) :
    limsup (fun r ↦ f (g r)) (𝓝[>] 0) ≤ limsup f (𝓝[>] 0) :=
  sInf_le_sInf fun _ hb ↦ hg.eventually hb

/-- Open-ball and closed-ball lower Hausdorff densities coincide at every point and exponent. -/
theorem liminf_hausdorffMeasure_inter_ball_div_eq_closedBall (d : ℝ) (E : Set X) (x : X) :
    liminf (fun r : ℝ ↦ μH[d] (E ∩ Metric.ball x r) / (2 * ENNReal.ofReal r) ^ d) (𝓝[>] 0) =
      liminf (fun r : ℝ ↦ μH[d] (E ∩ Metric.closedBall x r) / (2 * ENNReal.ofReal r) ^ d)
        (𝓝[>] 0) := by
  refine le_antisymm (liminf_le_liminf (Eventually.of_forall fun r ↦
    ENNReal.div_le_div_right (measure_mono
      (inter_subset_inter_right _ Metric.ball_subset_closedBall)) _)) ?_
  refine le_of_forall_Ioo_mul_le d fun θ hθ ↦ ?_
  rw [← ENNReal.liminf_const_mul_of_ne_top (ofReal_rpow_ne_top hθ.1 d)]
  refine (liminf_comp_le (tendsto_mul_nhdsGT_zero hθ.1)).trans ?_
  exact liminf_le_liminf (eventually_of_mem self_mem_nhdsWithin fun _ hr ↦
    closedBall_mul_div_le_ball_div d E x hθ hr)

/-- Open-ball and closed-ball upper Hausdorff densities coincide at every point and exponent. -/
theorem limsup_hausdorffMeasure_inter_ball_div_eq_closedBall (d : ℝ) (E : Set X) (x : X) :
    limsup (fun r : ℝ ↦ μH[d] (E ∩ Metric.ball x r) / (2 * ENNReal.ofReal r) ^ d) (𝓝[>] 0) =
      limsup (fun r : ℝ ↦ μH[d] (E ∩ Metric.closedBall x r) / (2 * ENNReal.ofReal r) ^ d)
        (𝓝[>] 0) := by
  refine le_antisymm (limsup_le_limsup (Eventually.of_forall fun r ↦
    ENNReal.div_le_div_right (measure_mono
      (inter_subset_inter_right _ Metric.ball_subset_closedBall)) _)) ?_
  refine le_of_forall_Ioo_mul_le d fun θ hθ ↦ ?_
  rw [← ENNReal.limsup_const_mul_of_ne_top (ofReal_rpow_ne_top hθ.1 d)]
  have hcomp :
      (fun r : ℝ ↦ ENNReal.ofReal θ ^ d *
        (μH[d] (E ∩ Metric.closedBall x r) / (2 * ENNReal.ofReal r) ^ d)) =
      fun r : ℝ ↦ ENNReal.ofReal θ ^ d *
        (μH[d] (E ∩ Metric.closedBall x (θ * (θ⁻¹ * r))) /
          (2 * ENNReal.ofReal (θ * (θ⁻¹ * r))) ^ d) := by
    ext r
    simp [mul_inv_cancel_left₀ hθ.1.ne']
  rw [hcomp]
  refine (limsup_comp_ge (f := fun s : ℝ ↦ ENNReal.ofReal θ ^ d *
    (μH[d] (E ∩ Metric.closedBall x (θ * s)) / (2 * ENNReal.ofReal (θ * s)) ^ d))
    (tendsto_mul_nhdsGT_zero (inv_pos.mpr hθ.1))).trans ?_
  exact limsup_le_limsup (eventually_of_mem self_mem_nhdsWithin fun _ hr ↦
    closedBall_mul_div_le_ball_div d E x hθ hr)

/-- Equivalence of open-ball and closed-ball Hausdorff density convergence to any limit
`c : ℝ≥0∞` (including `c = 1` and `c = 0`). -/
theorem tendsto_hausdorffMeasure_inter_ball_div_iff_closedBall (d : ℝ) (E : Set X) (x : X)
    (c : ℝ≥0∞) :
    Tendsto (fun r : ℝ ↦ μH[d] (E ∩ Metric.ball x r) / (2 * ENNReal.ofReal r) ^ d)
      (𝓝[>] 0) (𝓝 c) ↔
    Tendsto (fun r : ℝ ↦ μH[d] (E ∩ Metric.closedBall x r) / (2 * ENNReal.ofReal r) ^ d)
      (𝓝[>] 0) (𝓝 c) := by
  have hinf := liminf_hausdorffMeasure_inter_ball_div_eq_closedBall d E x
  have hsup := limsup_hausdorffMeasure_inter_ball_div_eq_closedBall d E x
  constructor <;> intro h
  · exact tendsto_of_le_liminf_of_limsup_le (hinf ▸ h.liminf_eq.ge) (hsup ▸ h.limsup_eq.le)
  · exact tendsto_of_le_liminf_of_limsup_le (hinf.symm ▸ h.liminf_eq.ge)
      (hsup.symm ▸ h.limsup_eq.le)

/-- Equivalence of `MeasureTheory.hausdorffBallDensity` convergence with its closed-ball
counterpart. -/
theorem tendsto_hausdorffBallDensity_iff_closedBall (d : ℝ) (E : Set X) (x : X) (c : ℝ≥0∞) :
    Tendsto (hausdorffBallDensity d E x) (𝓝[>] 0) (𝓝 c) ↔
      Tendsto (fun r : ℝ ↦ μH[d] (E ∩ Metric.closedBall x r) / (2 * ENNReal.ofReal r) ^ d)
        (𝓝[>] 0) (𝓝 c) :=
  tendsto_hausdorffMeasure_inter_ball_div_iff_closedBall d E x c

/-- Characterization of `MeasureTheory.IsHausdorffRegular` using closed balls. -/
theorem isHausdorffRegular_iff_closedBall {m : ℕ} {E : Set X} :
    IsHausdorffRegular m E ↔
      NullMeasurableSet E μH[(m : ℝ)] ∧ μH[(m : ℝ)] E ≠ ⊤ ∧
        ∀ᵐ x ∂μH[(m : ℝ)], x ∈ E →
          Tendsto (fun r ↦ μH[(m : ℝ)] (E ∩ Metric.closedBall x r) / (2 * ENNReal.ofReal r) ^ m)
            (𝓝[>] 0) (𝓝 1) := by
  simp only [isHausdorffRegular_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ eventually_congr (Eventually.of_forall ?_)
  intro x
  refine imp_congr_right fun _ ↦ ?_
  simpa only [ENNReal.rpow_natCast] using
    tendsto_hausdorffMeasure_inter_ball_div_iff_closedBall (m : ℝ) E x 1

/-- Closed-ball density convergence at almost every point of an `m`-Hausdorff regular set. -/
theorem IsHausdorffRegular.ae_tendsto_closedBall {m : ℕ} {E : Set X}
    (h : IsHausdorffRegular m E) :
    ∀ᵐ x ∂μH[(m : ℝ)], x ∈ E →
      Tendsto (fun r ↦ μH[(m : ℝ)] (E ∩ Metric.closedBall x r) / (2 * ENNReal.ofReal r) ^ m)
        (𝓝[>] 0) (𝓝 1) :=
  (isHausdorffRegular_iff_closedBall.mp h).2.2

end BallClosedBallEquiv

/-! ### 3. Federer 2.10.19: Upper Density ≤ 1 and Exterior Zero Density -/

section UpperAndExteriorDensity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Upper Hausdorff density bound** (Federer 2.10.19): for any set `E` (no measurability needed)
with `μH[d] E ≠ ⊤` (`0 ≤ d`), the upper `d`-dimensional ball density of `E` is at most `1` at
`μH[d]`-almost every point `x : X`. -/
theorem ae_limsup_hausdorffMeasure_inter_ball_div_le_one {d : ℝ} (hd : 0 ≤ d) (E : Set X)
    (hEfin : μH[d] E ≠ ⊤) :
    ∀ᵐ x ∂μH[d],
      limsup (fun r : ℝ ↦ μH[d] (E ∩ Metric.ball x r) / (2 * ENNReal.ofReal r) ^ d)
        (𝓝[>] 0) ≤ 1 := by
  let T : Set X := toMeasurable μH[d] E
  have hET : E ⊆ T := subset_toMeasurable μH[d] E
  have hT_meas : MeasurableSet T := measurableSet_toMeasurable μH[d] E
  have hT_fin : μH[d] T ≠ ⊤ := by simpa [T, measure_toMeasurable] using hEfin
  let μ : Measure X := μH[d].restrict T
  have hfin_μ : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hT_fin.lt_top⟩
  let c (k : ℕ) : ℝ≥0∞ := 1 + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
  let B (k : ℕ) : Set X :=
    {x | x ∈ T ∧ ∃ᶠ r in 𝓝[>] 0, c k * ENNReal.ofReal (2 * r) ^ d ≤ μ (Metric.closedBall x r)}
  have hB_null (k : ℕ) : μH[d] (B k) = 0 := by
    have hle : c k * μH[d] (B k) ≤ μH[d] (B k) :=
      (Measure.mul_hausdorffMeasure_le_measure μ hd (A := B k) fun _ hx ↦ hx.2).trans
        (Measure.restrict_apply_le T (B k))
    have hfin : μH[d] (B k) ≠ ⊤ := ne_top_of_le_ne_top hT_fin (measure_mono fun _ hx ↦ hx.1)
    by_contra hne
    have hgt : μH[d] (B k) * 1 < μH[d] (B k) * c k := ENNReal.mul_lt_mul_right hne hfin
      (ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.inv_ne_zero.2 (by simp)))
    rw [mul_one, mul_comm] at hgt
    exact hgt.not_ge hle
  have hext : ∀ᵐ x ∂μH[d], x ∉ T →
      Tendsto (fun r ↦ μH[d] (T ∩ Metric.closedBall x r) / ENNReal.ofReal (2 * r) ^ d)
        (𝓝[>] 0) (𝓝 0) :=
    TauCeti.ae_tendsto_hausdorffMeasure_inter_closedBall_div hd hT_meas.nullMeasurableSet hT_fin
  simp_rw [limsup_hausdorffMeasure_inter_ball_div_eq_closedBall]
  filter_upwards [hext, ae_all_iff.2 fun k ↦ measure_eq_zero_iff_ae_notMem.1 (hB_null k)]
    with x hx_ext hxB
  have hmono :
      limsup (fun r ↦ μH[d] (E ∩ Metric.closedBall x r) / (2 * ENNReal.ofReal r) ^ d) (𝓝[>] 0) ≤
        limsup (fun r ↦ μH[d] (T ∩ Metric.closedBall x r) / (2 * ENNReal.ofReal r) ^ d)
          (𝓝[>] 0) :=
    limsup_le_limsup (Eventually.of_forall fun r ↦
      ENNReal.div_le_div_right (measure_mono (inter_subset_inter_left _ hET)) _)
  refine hmono.trans ?_
  by_cases hxT : x ∈ T
  · have hle_ck (k : ℕ) :
        limsup (fun r ↦ μH[d] (T ∩ Metric.closedBall x r) / (2 * ENNReal.ofReal r) ^ d)
          (𝓝[>] 0) ≤ c k := by
      have hnot : ∀ᶠ r in 𝓝[>] (0 : ℝ),
          μ (Metric.closedBall x r) < c k * ENNReal.ofReal (2 * r) ^ d := by
        have h1 := hxB k
        simp only [B, mem_ofPred_eq, hxT, true_and, not_frequently, not_le] at h1
        exact h1
      refine limsup_le_of_le ⟨0, fun _ _ ↦ zero_le⟩ ?_
      filter_upwards [self_mem_nhdsWithin, hnot] with r _ hlt
      have hball_eq : μH[d] (T ∩ Metric.closedBall x r) = μ (Metric.closedBall x r) := by
        rw [Measure.restrict_apply isClosed_closedBall.measurableSet, inter_comm]
      rw [hball_eq, ← ofReal_two_mul_rpow_eq r d]
      exact ENNReal.div_le_of_le_mul hlt.le
    have hc_tend : Tendsto c atTop (𝓝 1) := by
      simpa [c] using tendsto_const_nhds.add
        (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
    exact ge_of_tendsto hc_tend (Eventually.of_forall hle_ck)
  · have hzero :
        Tendsto (fun r ↦ μH[d] (T ∩ Metric.closedBall x r) / (2 * ENNReal.ofReal r) ^ d)
          (𝓝[>] 0) (𝓝 0) := by
      refine (hx_ext hxT).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r _
      rw [ofReal_two_mul_rpow_eq r d]
    rw [hzero.limsup_eq]
    exact zero_le_one

/-- Ball-density form of `MeasureTheory.ae_limsup_hausdorffMeasure_inter_ball_div_le_one`. -/
theorem ae_limsup_hausdorffBallDensity_le_one {d : ℝ} (hd : 0 ≤ d) (E : Set X)
    (hEfin : μH[d] E ≠ ⊤) :
    ∀ᵐ x ∂μH[d], limsup (hausdorffBallDensity d E x) (𝓝[>] 0) ≤ 1 :=
  ae_limsup_hausdorffMeasure_inter_ball_div_le_one hd E hEfin

/-- **Exterior zero ball density** (Federer 2.10.19): if `E` is `μH[d]`-null-measurable with
`μH[d] E ≠ ⊤` (`0 ≤ d`), then `μH[d] (E ∩ Metric.ball x r) / (2 * ENNReal.ofReal r) ^ d → 0`
as `r → 0⁺` for `μH[d]`-almost every `x ∉ E`. -/
theorem ae_tendsto_hausdorffMeasure_inter_ball_div_zero_of_notMem {d : ℝ} (hd : 0 ≤ d)
    {E : Set X} (hE : NullMeasurableSet E μH[d]) (hEfin : μH[d] E ≠ ⊤) :
    ∀ᵐ x ∂μH[d], x ∉ E →
      Tendsto (fun r : ℝ ↦ μH[d] (E ∩ Metric.ball x r) / (2 * ENNReal.ofReal r) ^ d)
        (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [TauCeti.ae_tendsto_hausdorffMeasure_inter_closedBall_div hd hE hEfin]
    with x hx hxE
  rw [tendsto_hausdorffMeasure_inter_ball_div_iff_closedBall]
  refine (hx hxE).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  rw [ofReal_two_mul_rpow_eq r d]

/-- Ball-density form of
`MeasureTheory.ae_tendsto_hausdorffMeasure_inter_ball_div_zero_of_notMem`. -/
theorem ae_tendsto_hausdorffBallDensity_zero_of_notMem {d : ℝ} (hd : 0 ≤ d) {E : Set X}
    (hE : NullMeasurableSet E μH[d]) (hEfin : μH[d] E ≠ ⊤) :
    ∀ᵐ x ∂μH[d], x ∉ E → Tendsto (hausdorffBallDensity d E x) (𝓝[>] 0) (𝓝 0) :=
  ae_tendsto_hausdorffMeasure_inter_ball_div_zero_of_notMem hd hE hEfin

end UpperAndExteriorDensity

/-! ### 4. Federer 2.10.17–2.10.18 Set-Density Theorem -/

section FedererSetDensity

universe u

variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma hausdorffMeasure_setOf_hausdorffSetSupRatio_le_eq_zero {d : ℝ} (hd : 0 ≤ d)
    {E : Set X} (hEfin : μH[d] E ≠ ⊤) {c δ₀ : ℝ≥0∞} (hc0 : c ≠ 0) (hc1 : c < 1)
    (hδ₀ : 0 < δ₀) (hδ₁ : δ₀ ≤ 1) :
    μH[d] {x ∈ E | hausdorffSetSupRatio d E x δ₀ ≤ c} = 0 := by
  let B : Set X := {x ∈ E | hausdorffSetSupRatio d E x δ₀ ≤ c}
  have hB_sub : B ⊆ E := fun _ hx ↦ hx.1
  have hB_fin : μH[d] B ≠ ⊤ := ne_top_of_le_ne_top hEfin (measure_mono hB_sub)
  have hc_top : c ≠ ⊤ := hc1.ne_top
  let r : ℝ≥0∞ := δ₀ / 2
  have hr_pos : 0 < r := ENNReal.div_pos hδ₀.ne' (by simp)
  have hr_lt : r < δ₀ := by
    have hδ_top : δ₀ ≠ ⊤ := (hδ₁.trans_lt ENNReal.one_lt_top).ne
    exact ENNReal.half_lt_self hδ₀.ne' hδ_top
  have hr_top : r ≠ ⊤ := (hr_lt.trans_le hδ₁).ne_top
  have hle_mul : μH[d] B ≤ μH[d] B * c := by
    rw [← ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hc_top)]
    conv_rhs => rw [Measure.hausdorffMeasure_apply]
    refine le_trans ?_ (le_iSup₂ r hr_pos)
    refine le_iInf₂ fun t ht_cov ↦ le_iInf fun ht_diam ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hc_top), mul_comm]
    have hpiece (n : ℕ) :
        μH[d] (B ∩ t n) ≤ c * ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ d := by
      rcases (B ∩ t n).eq_empty_or_nonempty with hemp | ⟨x, hxB, hxt⟩
      · rw [hemp, measure_empty]
        exact zero_le
      have hne : (t n).Nonempty := ⟨x, hxt⟩
      simp only [hne, iSup_pos]
      have hdiam_lt : Metric.ediam (t n) < δ₀ := (ht_diam n).trans_lt hr_lt
      have hratio : μH[d] (E ∩ t n) / Metric.ediam (t n) ^ d ≤ c :=
        (le_hausdorffSetSupRatio hxt hdiam_lt).trans hxB.2
      have hE_le : μH[d] (B ∩ t n) ≤ μH[d] (E ∩ t n) :=
        measure_mono (inter_subset_inter_left _ hB_sub)
      rcases eq_or_lt_of_le hd with rfl | hd_pos
      · rw [ENNReal.rpow_zero, div_one] at hratio
        simpa using hE_le.trans hratio
      rcases eq_or_lt_of_le (zero_le (a := Metric.ediam (t n))) with hd0 | hd_diam_pos
      · have hsub_sing : (t n).Subsingleton := Metric.ediam_eq_zero_iff.mp hd0.symm
        have hsub : B ∩ t n ⊆ {x} := fun z ⟨_, hzt⟩ ↦ mem_singleton_iff.mpr (hsub_sing hzt hxt)
        have hsing := Measure.nullSingletonClass_hausdorff X hd_pos
        have hm0 : μH[d] (B ∩ t n) = 0 := measure_mono_null hsub (measure_singleton x)
        rw [hm0]
        exact zero_le
      · have hdiam_top : Metric.ediam (t n) ≠ ⊤ := ne_top_of_le_ne_top hr_top (ht_diam n)
        have hpow0 : Metric.ediam (t n) ^ d ≠ 0 := (ENNReal.rpow_pos hd_diam_pos hdiam_top).ne'
        have hpow_top : Metric.ediam (t n) ^ d ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_ne_zero hd_diam_pos.ne' hdiam_top
        exact hE_le.trans ((ENNReal.div_le_iff_le_mul (Or.inl hpow0) (Or.inl hpow_top)).mp hratio)
    calc μH[d] B ≤ μH[d] (⋃ n, B ∩ t n) :=
          measure_mono fun x hx ↦
            let ⟨n, hxn⟩ := mem_iUnion.mp (ht_cov hx)
            mem_iUnion.mpr ⟨n, hx, hxn⟩
      _ ≤ ∑' n, μH[d] (B ∩ t n) := measure_iUnion_le _
      _ ≤ ∑' n, c * ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ d := tsum_le_tsum hpiece
      _ = c * ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ d := ENNReal.tsum_mul_left
  by_contra hne0
  have hlt := ENNReal.mul_lt_mul_right hne0 hB_fin hc1
  rw [mul_one] at hlt
  exact hlt.not_ge hle_mul

private lemma ae_one_le_liminf_hausdorffSetSupRatio {d : ℝ} (hd : 0 ≤ d) {E : Set X}
    (hEfin : μH[d] E ≠ ⊤) :
    ∀ᵐ x ∂μH[d], x ∈ E → 1 ≤ liminf (hausdorffSetSupRatio d E x) (𝓝[>] 0) := by
  let c (k : ℕ) : ℝ≥0∞ := 1 - ((k + 2 : ℕ) : ℝ≥0∞)⁻¹
  let δ₀ (m : ℕ) : ℝ≥0∞ := ((m + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hc_lt (k : ℕ) : c k < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.inv_ne_zero.2 (by simp))
  have hc_pos (k : ℕ) : 0 < c k := tsub_pos_of_lt <|
    ENNReal.inv_lt_one.2 (by exact_mod_cast Nat.succ_lt_succ (Nat.succ_pos k))
  have hδ₀_pos (m : ℕ) : 0 < δ₀ m := ENNReal.inv_pos.2 (by simp)
  have hδ₀_le (m : ℕ) : δ₀ m ≤ 1 := ENNReal.inv_le_one.2 (by exact_mod_cast Nat.le_add_left 1 m)
  have hnull (p : ℕ × ℕ) :
      μH[d] {x ∈ E | hausdorffSetSupRatio d E x (δ₀ p.2) ≤ c p.1} = 0 :=
    hausdorffMeasure_setOf_hausdorffSetSupRatio_le_eq_zero hd hEfin (hc_pos p.1).ne'
      (hc_lt p.1) (hδ₀_pos p.2) (hδ₀_le p.2)
  filter_upwards [ae_all_iff.2 fun p : ℕ × ℕ ↦ measure_eq_zero_iff_ae_notMem.1 (hnull p)]
    with x hx hxE
  have hc_tend : Tendsto c atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 2)
    simpa [c] using ENNReal.Tendsto.sub tendsto_const_nhds hinv (Or.inl ENNReal.one_ne_top)
  refine le_of_tendsto hc_tend (Eventually.of_forall fun k ↦ ?_)
  by_contra! hlt
  obtain ⟨δ, hδ_lt, hδ_pos⟩ :=
    ((frequently_lt_of_liminf_lt (by isBoundedDefault) hlt).and_eventually
      self_mem_nhdsWithin).exists
  obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt hδ_pos.ne'
  have hm' : δ₀ m < δ := (ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.le_succ m)).trans_lt hm
  exact hx (k, m) ⟨hxE, (hausdorffSetSupRatio_mono d E x hm'.le).trans hδ_lt.le⟩

private lemma ae_limsup_hausdorffSetSupRatio_zero_le_one {E : Set X} (hEfin : μH[0] E ≠ ⊤) :
    ∀ᵐ x ∂μH[0], x ∈ E → limsup (hausdorffSetSupRatio 0 E x) (𝓝[>] 0) ≤ 1 := by
  have hE_count : E.Finite := by
    rw [TauCeti.hausdorffMeasure_zero_eq_count] at hEfin
    exact Measure.count_apply_lt_top.mp hEfin.lt_top
  refine Eventually.of_forall fun x hxE ↦ ?_
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ≥0∞), ∀ y ∈ E \ {x}, δ < edist x y := by
    rw [Filter.eventually_all_finite hE_count.sdiff]
    intro y hy
    exact eventually_of_mem (Ioo_mem_nhdsGT (edist_pos.2 (Ne.symm hy.2))) fun _ h ↦ h.2
  refine limsup_le_of_le ⟨0, fun _ _ ↦ zero_le⟩ ?_
  filter_upwards [hev] with δ hδ
  refine hausdorffSetSupRatio_le fun S hxS hS ↦ ?_
  have hES : E ∩ S = {x} := by
    ext y
    refine ⟨fun ⟨hyE, hyS⟩ ↦ mem_singleton_iff.mpr ?_, ?_⟩
    · by_contra hne
      exact ((hδ y ⟨hyE, hne⟩).trans_le ((edist_le_ediam_of_mem hxS hyS).trans hS.le)).false
    · rintro rfl
      exact ⟨hxE, hxS⟩
  simp [hES]

private lemma countable_and_tsum_ediam_le_of_pairwiseDisjoint (ν : Measure X) {d : ℝ}
    {c δn : ℝ≥0∞} (hc0 : c ≠ 0) (hδn_top : δn ≠ ⊤) {U : Set X} (hUfin : ν U ≠ ⊤)
    {u : Set (Set X)} (hud : u.PairwiseDisjoint id)
    (hu : ∀ S ∈ u, IsClosed S ∧ S ⊆ U ∧ 0 < Metric.ediam S ∧ Metric.ediam S ≤ δn ∧
      c * Metric.ediam S ^ d ≤ ν S) :
    u.Countable ∧ ∑' S : u, Metric.ediam S.1 ^ d ≤ ν U / c := by
  have hν_pos : ∀ S ∈ u, 0 < ν S := fun S hS ↦ by
    have hS' := hu S hS
    have hpow_pos : 0 < Metric.ediam S ^ d :=
      ENNReal.rpow_pos hS'.2.2.1 (ne_top_of_le_ne_top hδn_top hS'.2.2.2.1)
    exact (ENNReal.mul_pos hc0 hpow_pos.ne').trans_le hS'.2.2.2.2
  have hucnt : u.Countable := by
    have hcnt := Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top ν
      (As := fun S : u ↦ S.1) (fun S ↦ (hu S.1 S.2).1.measurableSet)
      (fun S₁ S₂ hne ↦ hud S₁.2 S₂.2 (Subtype.coe_ne_coe.2 hne))
      (ne_top_of_le_ne_top hUfin (measure_mono (iUnion_subset fun S ↦ (hu S.1 S.2).2.1)))
    have hall : {S : u | 0 < ν S.1} = univ := eq_univ_of_forall fun S ↦ hν_pos S.1 S.2
    rw [hall] at hcnt
    exact Set.countable_coe_iff.1 (countable_univ_iff.1 hcnt)
  refine ⟨hucnt, ?_⟩
  rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inr hUfin), ← ENNReal.tsum_mul_right]
  calc ∑' S : u, Metric.ediam S.1 ^ d * c
      ≤ ∑' S : u, ν S.1 := tsum_le_tsum fun S ↦ by rw [mul_comm]; exact (hu S.1 S.2).2.2.2.2
    _ = ν (⋃ S ∈ u, S) := (measure_biUnion hucnt hud fun S hS ↦ (hu S hS).1.measurableSet).symm
    _ ≤ ν U := measure_mono (iUnion₂_subset fun S hS ↦ (hu S hS).2.1)

omit [MeasurableSpace X] [BorelSpace X] in
private lemma tsum_ediam_cover_ite_le {ι : Type*} (F : Finset ι)
    (C orig : ι → Set X) (d : ℝ) (hd : 0 ≤ d) (hF_eq : ∀ S ∈ F, C S = orig S)
    (hF_compl : ∀ S ∉ F, Metric.ediam (C S) ≤ 6 * Metric.ediam (orig S)) :
    ∑' S : ι, Metric.ediam (C S) ^ d ≤
      (∑' S : ι, Metric.ediam (orig S) ^ d) +
        (6 : ℝ≥0∞) ^ d * ∑' S : {S : ι // S ∉ F}, Metric.ediam (orig S.1) ^ d := by
  classical
  have hterm (S : ι) :
      Metric.ediam (C S) ^ d ≤ Metric.ediam (orig S) ^ d +
        {S : ι | S ∉ F}.indicator (fun S ↦ (6 : ℝ≥0∞) ^ d * Metric.ediam (orig S) ^ d) S := by
    by_cases hSF : S ∈ F
    · rw [hF_eq S hSF]
      exact le_self_add
    · rw [indicator_of_mem hSF]
      have h1 : Metric.ediam (C S) ^ d ≤ (6 : ℝ≥0∞) ^ d * Metric.ediam (orig S) ^ d :=
        (ENNReal.rpow_le_rpow (hF_compl S hSF) hd).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hd)
      exact h1.trans le_add_self
  calc ∑' S : ι, Metric.ediam (C S) ^ d
      ≤ ∑' S : ι, (Metric.ediam (orig S) ^ d +
          {S : ι | S ∉ F}.indicator (fun S ↦ (6 : ℝ≥0∞) ^ d * Metric.ediam (orig S) ^ d) S) :=
        tsum_le_tsum hterm
    _ = (∑' S : ι, Metric.ediam (orig S) ^ d) +
          (6 : ℝ≥0∞) ^ d * ∑' S : {S : ι // S ∉ F}, Metric.ediam (orig S.1) ^ d := by
        rw [_root_.tsum_add, ← tsum_subtype, ENNReal.tsum_mul_left]; rfl

private lemma exists_cover_of_forall_gt_hausdorffSetSupRatio {d : ℝ} (hd_pos : 0 < d)
    {E T U : Set X} (hET : E ⊆ T) {c : ℝ≥0∞} (δn : ℝ≥0∞) (hc0 : c ≠ 0) (hδn_pos : 0 < δn)
    (hδn_top : δn ≠ ⊤) (hUo : IsOpen U) (hUfin : (μH[d].restrict T) U ≠ ⊤)
    {B : Set X} (hBU : B ⊆ U)
    (hB : ∀ x ∈ B, ∀ δ : ℝ≥0∞, 0 < δ → c < hausdorffSetSupRatio d E x δ) :
    ∃ (ι : Type u) (_ : Countable ι) (C : ι → Set X),
      (∀ i, Metric.ediam (C i) ≤ 6 * δn) ∧ B ⊆ ⋃ i, C i ∧
        ∑' i, Metric.ediam (C i) ^ d ≤ (μH[d].restrict T) U / c + δn := by
  classical
  let ν : Measure X := μH[d].restrict T
  let Tfam : Set (Set X) :=
    {S : Set X | IsClosed S ∧ S.Nonempty ∧ S ⊆ U ∧ 0 < Metric.ediam S ∧
      Metric.ediam S ≤ δn ∧ c * Metric.ediam S ^ d ≤ ν S}
  obtain ⟨u, huT, hud, hucov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun S : Set X ↦ S) Tfam (fun S ↦ (Metric.ediam S).toReal) 2 one_lt_two
    (fun _ _ ↦ ENNReal.toReal_nonneg) δn.toReal
    (fun _ hS ↦ ENNReal.toReal_mono hδn_top hS.2.2.2.2.1) (fun _ hS ↦ hS.2.1)
  obtain ⟨hucnt, hsum⟩ := countable_and_tsum_ediam_le_of_pairwiseDisjoint ν hc0 hδn_top hUfin hud
    fun S hS ↦ ⟨(huT hS).1, (huT hS).2.2.1, (huT hS).2.2.2.1, (huT hS).2.2.2.2.1,
      (huT hS).2.2.2.2.2⟩
  have : Countable u := hucnt.to_subtype
  have h6top : (6 : ℝ≥0∞) ^ d ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hd_pos.le ENNReal.ofNat_ne_top
  have hsum_top : (∑' S : u, Metric.ediam S.1 ^ d) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.div_lt_top hUfin hc0).ne hsum
  obtain ⟨F, hF⟩ := (ENNReal.tendsto_nhds_zero.1
    (ENNReal.tendsto_tsum_compl_atTop_zero hsum_top) (δn / (6 : ℝ≥0∞) ^ d)
    (ENNReal.div_pos hδn_pos.ne' h6top)).exists
  let C : u → Set X := fun S ↦
    if S ∈ F then S.1 else Metric.closedEBall (huT S.2).2.1.some (3 * Metric.ediam S.1)
  refine ⟨u, inferInstance, C, fun S ↦ ?_, fun x hxB ↦ ?_, ?_⟩
  · dsimp only [C]
    split_ifs
    · exact (huT S.2).2.2.2.2.1.trans (le_mul_of_one_le_left zero_le (by norm_num))
    · refine Metric.ediam_closedEBall_le.trans ?_
      rw [show (2 : ℝ≥0∞) * (3 * Metric.ediam S.1) = 6 * Metric.ediam S.1 by ring]
      gcongr
      exact (huT S.2).2.2.2.2.1
  · by_cases hxF : x ∈ ⋃ S ∈ F, S.1
    · obtain ⟨S, hSF, hxS⟩ := mem_iUnion₂.1 hxF
      exact mem_iUnion.2 ⟨S, by simpa [C, hSF] using hxS⟩
    have hK_closed : IsClosed (⋃ S ∈ F, S.1) := isClosed_biUnion_finset fun S _ ↦ (huT S.2).1
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.1 (hUo.sdiff hK_closed) x ⟨hBU hxB, hxF⟩
    let δ' : ℝ≥0∞ := min δn (ENNReal.ofReal (ρ / 2))
    have hδ'_pos : 0 < δ' := lt_min hδn_pos (ENNReal.ofReal_pos.2 (half_pos hρ_pos))
    obtain ⟨_, ⟨S₀, ⟨hxS₀, hS₀_diam⟩, rfl⟩, hS₀_gt⟩ := lt_sSup_iff.mp (hB x hxB δ' hδ'_pos)
    have hS₀_diam_pos : 0 < Metric.ediam S₀ := by
      by_contra! h0
      have hsub_sing : S₀.Subsingleton := Metric.ediam_eq_zero_iff.mp (le_antisymm h0 zero_le)
      have hES₀ : E ∩ S₀ ⊆ {x} := fun z ⟨_, hzS₀⟩ ↦ mem_singleton_iff.mpr (hsub_sing hzS₀ hxS₀)
      have hsing := Measure.nullSingletonClass_hausdorff X hd_pos
      have hm0 : μH[d] (E ∩ S₀) = 0 := measure_mono_null hES₀ (measure_singleton x)
      dsimp only at hS₀_gt
      rw [hm0, ENNReal.zero_div] at hS₀_gt
      exact not_lt_of_ge zero_le hS₀_gt
    have hS₀_diam_top : Metric.ediam S₀ ≠ ⊤ :=
      ne_top_of_le_ne_top hδn_top (hS₀_diam.le.trans (min_le_left _ _))
    have hpow_pos : Metric.ediam S₀ ^ d ≠ 0 := (ENNReal.rpow_pos hS₀_diam_pos hS₀_diam_top).ne'
    have hpow_top : Metric.ediam S₀ ^ d ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_ne_zero hS₀_diam_pos.ne' hS₀_diam_top
    have hS₀_meas : c * Metric.ediam S₀ ^ d ≤ μH[d] (E ∩ S₀) :=
      (ENNReal.le_div_iff_mul_le (Or.inl hpow_pos) (Or.inl hpow_top)).mp hS₀_gt.le
    let S : Set X := closure S₀
    have hS_sub_diff : S ⊆ U \ ⋃ S₁ ∈ F, S₁.1 := by
      have hS_ball : S ⊆ Metric.closedBall x (ρ / 2) := by
        refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
        rw [Metric.mem_closedBall, dist_edist]
        exact ENNReal.toReal_le_of_le_ofReal (half_pos hρ_pos).le
          ((edist_le_ediam_of_mem hy hxS₀).trans (hS₀_diam.le.trans (min_le_right _ _)))
      exact hS_ball.trans ((Metric.closedBall_subset_ball (half_lt_self hρ_pos)).trans hρ_sub)
    have hS_mem : S ∈ Tfam := by
      refine ⟨isClosed_closure, ⟨x, subset_closure hxS₀⟩, hS_sub_diff.trans sdiff_subset,
        ?_, ?_, ?_⟩
      · simpa [S, ediam_closure] using hS₀_diam_pos
      · simpa [S, ediam_closure] using hS₀_diam.le.trans (min_le_left _ _)
      · rw [show Metric.ediam S = Metric.ediam S₀ from ediam_closure S₀]
        refine hS₀_meas.trans ((measure_mono (inter_subset_inter hET subset_closure)).trans ?_)
        rw [Measure.restrict_apply isClosed_closure.measurableSet, inter_comm]
    obtain ⟨S', hS'u, ⟨w, hwS, hwS'⟩, hdiam_le⟩ := hucov S hS_mem
    have hS'_notF : (⟨S', hS'u⟩ : u) ∉ F := fun hF' ↦
      (hS_sub_diff hwS).2 (mem_iUnion₂.2 ⟨⟨S', hS'u⟩, hF', hwS'⟩)
    have hdiam_en : Metric.ediam S ≤ 2 * Metric.ediam S' := by
      rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top hδn_top hS_mem.2.2.2.2.1),
        ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top hδn_top (huT hS'u).2.2.2.2.1),
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
      exact ENNReal.ofReal_le_ofReal hdiam_le
    refine mem_iUnion.2 ⟨⟨S', hS'u⟩, ?_⟩
    simp only [C, hS'_notF, ↓reduceIte, Metric.mem_closedEBall]
    calc edist x (huT hS'u).2.1.some
        ≤ edist x w + edist w (huT hS'u).2.1.some := edist_triangle _ _ _
      _ ≤ Metric.ediam S + Metric.ediam S' :=
          add_le_add (edist_le_ediam_of_mem (subset_closure hxS₀) hwS)
            (edist_le_ediam_of_mem hwS' (huT hS'u).2.1.some_mem)
      _ ≤ 2 * Metric.ediam S' + Metric.ediam S' := add_le_add hdiam_en le_rfl
      _ = 3 * Metric.ediam S' := by ring
  · refine (tsum_ediam_cover_ite_le F C (fun S ↦ S.1) d hd_pos.le
      (fun S hSF ↦ by simp only [C, hSF, ↓reduceIte]) fun S hSF ↦ ?_).trans ?_
    · simp only [C, hSF, ↓reduceIte]
      refine Metric.ediam_closedEBall_le.trans ?_
      rw [show (2 : ℝ≥0∞) * (3 * Metric.ediam S.1) = 6 * Metric.ediam S.1 by ring]
    · calc (∑' S : u, Metric.ediam S.1 ^ d) +
            (6 : ℝ≥0∞) ^ d * ∑' S : {S : u // S ∉ F}, Metric.ediam S.1.1 ^ d
          ≤ ν U / c + (6 : ℝ≥0∞) ^ d * (δn / (6 : ℝ≥0∞) ^ d) :=
            add_le_add hsum (mul_le_mul_right hF _)
        _ ≤ ν U / c + δn := add_le_add le_rfl ENNReal.mul_div_le

private lemma hausdorffMeasure_setOf_forall_gt_hausdorffSetSupRatio_eq_zero {d : ℝ}
    (hd_pos : 0 < d) {E : Set X} (hEfin : μH[d] E ≠ ⊤) {c : ℝ≥0∞} (hc1 : 1 < c) :
    μH[d] {x ∈ E | ∀ δ : ℝ≥0∞, 0 < δ → c < hausdorffSetSupRatio d E x δ} = 0 := by
  let B : Set X := {x ∈ E | ∀ δ : ℝ≥0∞, 0 < δ → c < hausdorffSetSupRatio d E x δ}
  have hBE : B ⊆ E := fun _ hx ↦ hx.1
  have hBfin : μH[d] B ≠ ⊤ := ne_top_of_le_ne_top hEfin (measure_mono hBE)
  let T : Set X := toMeasurable μH[d] E
  have hET : E ⊆ T := subset_toMeasurable μH[d] E
  have hT_fin : μH[d] T ≠ ⊤ := by simpa [T, measure_toMeasurable] using hEfin
  let ν : Measure X := μH[d].restrict T
  have hν_fin : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hT_fin.lt_top⟩
  have hνB : ν B = μH[d] B := Measure.restrict_eq_self μH[d] (hBE.trans hET)
  have hc0 : c ≠ 0 := (zero_lt_one.trans hc1).ne'
  have hstep : ∀ ε : ℝ≥0, 0 < ε → c * μH[d] B ≤ μH[d] B + ε := fun ε hε ↦ by
    obtain ⟨U, hBU, hUo, hU_lt⟩ :=
      B.exists_isOpen_lt_add (μ := ν) (hνB.symm ▸ hBfin) (ENNReal.coe_ne_zero.2 hε.ne')
    choose ι hι C hC_diam hC_cov hC_sum using fun n : ℕ ↦
      exists_cover_of_forall_gt_hausdorffSetSupRatio hd_pos hET (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) hc0
        (ENNReal.inv_pos.2 (by simp)) (ENNReal.inv_ne_top.2 (by simp)) hUo (measure_ne_top ν U)
        hBU fun _ hx ↦ hx.2
    have : ∀ n, Countable (ι n) := hι
    have hr_tend : Tendsto (fun n : ℕ ↦ (6 : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
        ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa using ENNReal.Tendsto.const_mul hinv (Or.inr (by simp))
    have hlim_sum :
        Tendsto (fun n : ℕ ↦ ν U / c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 (ν U / c)) := by
      simpa using tendsto_const_nhds.add
        (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
    have hB_le : μH[d] B ≤ ν U / c := by
      calc μH[d] B
          ≤ liminf (fun n : ℕ ↦ ∑' i : ι n, Metric.ediam (C n i) ^ d) atTop :=
            Measure.hausdorffMeasure_le_liminf_tsum d B _ hr_tend C
              (Eventually.of_forall hC_diam) (Eventually.of_forall hC_cov)
        _ ≤ liminf (fun n : ℕ ↦ ν U / c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop :=
            liminf_le_liminf (Eventually.of_forall hC_sum)
        _ = ν U / c := hlim_sum.liminf_eq
    calc c * μH[d] B ≤ c * (ν U / c) := by gcongr
      _ ≤ ν U := ENNReal.mul_div_le
      _ ≤ ν B + ε := hU_lt.le
      _ = μH[d] B + ε := by rw [hνB]
  have hmul_le : c * μH[d] B ≤ μH[d] B :=
    ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ hstep ε hε
  by_contra hne
  have hgt : μH[d] B * 1 < μH[d] B * c := ENNReal.mul_lt_mul_right hne hBfin hc1
  rw [mul_one, mul_comm] at hgt
  exact hgt.not_ge hmul_le

private lemma ae_limsup_hausdorffSetSupRatio_le_one {d : ℝ} (hd : 0 ≤ d) {E : Set X}
    (hEfin : μH[d] E ≠ ⊤) :
    ∀ᵐ x ∂μH[d], x ∈ E → limsup (hausdorffSetSupRatio d E x) (𝓝[>] 0) ≤ 1 := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · exact ae_limsup_hausdorffSetSupRatio_zero_le_one hEfin
  let c (k : ℕ) : ℝ≥0∞ := 1 + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hc1 (k : ℕ) : 1 < c k :=
    ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.inv_ne_zero.2 (by simp))
  have hnull (k : ℕ) :
      μH[d] {x ∈ E | ∀ δ : ℝ≥0∞, 0 < δ → c k < hausdorffSetSupRatio d E x δ} = 0 :=
    hausdorffMeasure_setOf_forall_gt_hausdorffSetSupRatio_eq_zero hd_pos hEfin (hc1 k)
  filter_upwards [ae_all_iff.2 fun k ↦ measure_eq_zero_iff_ae_notMem.1 (hnull k)]
    with x hx hxE
  have hc_tend : Tendsto c atTop (𝓝 1) := by
    simpa [c] using tendsto_const_nhds.add
      (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
  refine ge_of_tendsto hc_tend (Eventually.of_forall fun k ↦ ?_)
  by_contra! hlt
  have hall : ∀ δ : ℝ≥0∞, 0 < δ → c k < hausdorffSetSupRatio d E x δ := fun δ hδ ↦ by
    obtain ⟨δ', hδ'_gt, hδ'_lt⟩ :=
      ((frequently_lt_of_lt_limsup (by isBoundedDefault) hlt).and_eventually
        (Ioo_mem_nhdsGT hδ)).exists
    exact hδ'_gt.trans_le (hausdorffSetSupRatio_mono d E x hδ'_lt.2.le)
  exact hx k ⟨hxE, hall⟩

/-- **Federer 2.10.17–2.10.18 Set-Density Theorem**: for any subset `E` (no measurability needed)
with `μH[d] E ≠ ⊤` (`0 ≤ d`) in a metric Borel space `X`, the supremum set-density ratio
`hausdorffSetSupRatio d E x δ` tends to `1` as `δ → 0⁺` for `μH[d]`-almost every `x ∈ E`. -/
theorem ae_tendsto_hausdorffSetSupRatio {d : ℝ} (hd : 0 ≤ d) {E : Set X}
    (hEfin : μH[d] E ≠ ⊤) :
    ∀ᵐ x ∂μH[d], x ∈ E → Tendsto (hausdorffSetSupRatio d E x) (𝓝[>] 0) (𝓝 1) := by
  filter_upwards [ae_one_le_liminf_hausdorffSetSupRatio hd hEfin,
    ae_limsup_hausdorffSetSupRatio_le_one hd hEfin] with x hlow hup hxE
  exact tendsto_of_le_liminf_of_limsup_le (hlow hxE) (hup hxE)

/-- An `m`-Hausdorff regular set has supremum set-density ratio tending to `1` at
`μH[(m : ℝ)]`-almost every point of `E`. -/
theorem IsHausdorffRegular.ae_tendsto_hausdorffSetSupRatio {m : ℕ} {E : Set X}
    (h : IsHausdorffRegular m E) :
    ∀ᵐ x ∂μH[(m : ℝ)], x ∈ E → Tendsto (hausdorffSetSupRatio (m : ℝ) E x) (𝓝[>] 0) (𝓝 1) :=
  MeasureTheory.ae_tendsto_hausdorffSetSupRatio (Nat.cast_nonneg m) h.measure_ne_top

end FedererSetDensity

/-! ### 5. Subset Stability, Set-Algebra Closure, and Concrete Witnesses -/

section SubsetAndWitnesses

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Subset stability of Hausdorff regularity**: every `μH[(m : ℝ)]`-null-measurable subset `E`
of an `m`-Hausdorff regular set `F` is itself `m`-Hausdorff regular. -/
theorem IsHausdorffRegular.subset {m : ℕ} {E F : Set X} (hF : IsHausdorffRegular m F)
    (hEF : E ⊆ F) (hE : NullMeasurableSet E μH[(m : ℝ)]) : IsHausdorffRegular m E := by
  refine ⟨hE, ne_top_of_le_ne_top hF.measure_ne_top (measure_mono hEF), ?_⟩
  have hFE_null : NullMeasurableSet (F \ E) μH[(m : ℝ)] := hF.nullMeasurableSet.diff hE
  have hFE_fin : μH[(m : ℝ)] (F \ E) ≠ ⊤ :=
    ne_top_of_le_ne_top hF.measure_ne_top (measure_mono sdiff_subset)
  have hzero := ae_tendsto_hausdorffMeasure_inter_ball_div_zero_of_notMem
    (Nat.cast_nonneg m) hFE_null hFE_fin
  filter_upwards [hF.ae_tendsto, hzero] with x hxF hx_diff hxE
  have hxF_tend :
      Tendsto (fun r ↦ μH[(m : ℝ)] (F ∩ Metric.ball x r) / (2 * ENNReal.ofReal r) ^ m)
        (𝓝[>] 0) (𝓝 1) := hxF (hEF hxE)
  have hx_diff_tend :
      Tendsto (fun r ↦ μH[(m : ℝ)] ((F \ E) ∩ Metric.ball x r) / (2 * ENNReal.ofReal r) ^ m)
        (𝓝[>] 0) (𝓝 0) := by
    simpa only [ENNReal.rpow_natCast] using hx_diff fun h ↦ h.2 hxE
  have hsub_tend := ENNReal.Tendsto.sub hxF_tend hx_diff_tend (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at hsub_tend
  refine hsub_tend.congr' ?_
  filter_upwards [hx_diff_tend.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))]
    with r hr_lt
  have hadd : μH[(m : ℝ)] (E ∩ Metric.ball x r) + μH[(m : ℝ)] ((F \ E) ∩ Metric.ball x r) =
      μH[(m : ℝ)] (F ∩ Metric.ball x r) := by
    have hpart := measure_inter_add_sdiff₀ (F ∩ Metric.ball x r) hE
    have h1 : (F ∩ Metric.ball x r) ∩ E = E ∩ Metric.ball x r := by
      rw [inter_right_comm, inter_comm F E, inter_eq_left.2 hEF]
    have h2 : (F ∩ Metric.ball x r) \ E = (F \ E) ∩ Metric.ball x r := inter_sdiff_right_comm
    rwa [h1, h2] at hpart
  have hdiv_add :
      μH[(m : ℝ)] (E ∩ Metric.ball x r) / (2 * ENNReal.ofReal r) ^ m +
          μH[(m : ℝ)] ((F \ E) ∩ Metric.ball x r) / (2 * ENNReal.ofReal r) ^ m =
        μH[(m : ℝ)] (F ∩ Metric.ball x r) / (2 * ENNReal.ofReal r) ^ m := by
    rw [← ENNReal.add_div, hadd]
  exact (ENNReal.eq_sub_of_add_eq (hr_lt.trans ENNReal.one_lt_top).ne hdiv_add).symm

/-- Intersection of two `m`-Hausdorff regular sets is `m`-Hausdorff regular. -/
theorem IsHausdorffRegular.inter {m : ℕ} {E F : Set X} (hE : IsHausdorffRegular m E)
    (hF : IsHausdorffRegular m F) : IsHausdorffRegular m (E ∩ F) :=
  hE.subset inter_subset_left (hE.nullMeasurableSet.inter hF.nullMeasurableSet)

/-- Difference of an `m`-Hausdorff regular set and a `μH[(m : ℝ)]`-null-measurable set is
`m`-Hausdorff regular. -/
theorem IsHausdorffRegular.diff {m : ℕ} {E F : Set X} (hE : IsHausdorffRegular m E)
    (hF : NullMeasurableSet F μH[(m : ℝ)]) : IsHausdorffRegular m (E \ F) :=
  hE.subset sdiff_subset (hE.nullMeasurableSet.diff hF)

/-- Union of two `m`-Hausdorff regular sets is `m`-Hausdorff regular. -/
theorem IsHausdorffRegular.union {m : ℕ} {E F : Set X} (hE : IsHausdorffRegular m E)
    (hF : IsHausdorffRegular m F) : IsHausdorffRegular m (E ∪ F) := by
  have hFE := hF.diff hE.nullMeasurableSet
  refine ⟨hE.nullMeasurableSet.union hF.nullMeasurableSet,
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hE.measure_ne_top, hF.measure_ne_top⟩)
      (measure_union_le E F), ?_⟩
  have hzeroE := ae_tendsto_hausdorffMeasure_inter_ball_div_zero_of_notMem
    (Nat.cast_nonneg m) hE.nullMeasurableSet hE.measure_ne_top
  have hzeroFE := ae_tendsto_hausdorffMeasure_inter_ball_div_zero_of_notMem
    (Nat.cast_nonneg m) hFE.nullMeasurableSet hFE.measure_ne_top
  filter_upwards [hE.ae_tendsto, hFE.ae_tendsto, hzeroE, hzeroFE]
    with x hxE_tend hxFE_tend h0E h0FE hx_union
  have hsum_fn (r : ℝ) :
      μH[(m : ℝ)] ((E ∪ F) ∩ Metric.ball x r) / (2 * ENNReal.ofReal r) ^ m =
        μH[(m : ℝ)] (E ∩ Metric.ball x r) / (2 * ENNReal.ofReal r) ^ m +
          μH[(m : ℝ)] ((F \ E) ∩ Metric.ball x r) / (2 * ENNReal.ofReal r) ^ m := by
    rw [← ENNReal.add_div]
    congr 1
    rw [← union_sdiff_self (s := E) (t := F), union_inter_distrib_right]
    exact measure_union₀ (hFE.nullMeasurableSet.inter measurableSet_ball.nullMeasurableSet)
      (disjoint_sdiff_self_right.mono inter_subset_left inter_subset_left).aedisjoint
  simp_rw [hsum_fn]
  by_cases hxE : x ∈ E
  · have h1 := hxE_tend hxE
    have h0 : Tendsto (fun r ↦ μH[(m : ℝ)] ((F \ E) ∩ Metric.ball x r) /
        (2 * ENNReal.ofReal r) ^ m) (𝓝[>] 0) (𝓝 0) := by
      simpa only [ENNReal.rpow_natCast] using h0FE fun h ↦ h.2 hxE
    simpa only [add_zero] using h1.add h0
  · have hxFE : x ∈ F \ E := ⟨hx_union.resolve_left hxE, hxE⟩
    have h0 : Tendsto (fun r ↦ μH[(m : ℝ)] (E ∩ Metric.ball x r) /
        (2 * ENNReal.ofReal r) ^ m) (𝓝[>] 0) (𝓝 0) := by
      simpa only [ENNReal.rpow_natCast] using h0E hxE
    have h1 := hxFE_tend hxFE
    simpa only [zero_add] using h0.add h1

/-- Every compact interval `Set.Icc a b ⊆ ℝ` is `1`-Hausdorff regular. -/
theorem isHausdorffRegular_Icc (a b : ℝ) : IsHausdorffRegular 1 (Set.Icc a b) := by
  refine ⟨measurableSet_Icc.nullMeasurableSet, ?_, ?_⟩
  · rw [Nat.cast_one, hausdorffMeasure_real, Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  · rcases le_or_gt b a with hba | hab
    · have hnull : μH[((1 : ℕ) : ℝ)] (Set.Icc a b) = 0 := by
        rw [Nat.cast_one, hausdorffMeasure_real, Real.volume_Icc,
          ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 hba)]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx hxIcc
      exact False.elim (hx hxIcc)
    · have hbd_null : μH[((1 : ℕ) : ℝ)] ({a, b} : Set ℝ) = 0 := by
        rw [Nat.cast_one, hausdorffMeasure_real]
        exact (Set.toFinite ({a, b} : Set ℝ)).measure_zero volume
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hbd_null] with x hx_not hx_Icc
      have hx_Ioo : x ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_ne hx_Icc.1 (fun h ↦ hx_not (Or.inl h.symm)),
         lt_of_le_of_ne hx_Icc.2 (fun h ↦ hx_not (Or.inr h))⟩
      have hr₀ : 0 < min (x - a) (b - x) := lt_min (sub_pos.2 hx_Ioo.1) (sub_pos.2 hx_Ioo.2)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hr₀] with r ⟨hr_pos, hr_lt⟩
      have hsub : Metric.ball x r ⊆ Set.Icc a b := by
        intro y hy
        rw [Real.ball_eq_Ioo] at hy
        exact ⟨by linarith [hy.1, min_le_left (x - a) (b - x)],
               by linarith [hy.2, min_le_right (x - a) (b - x)]⟩
      rw [inter_eq_right.2 hsub, Nat.cast_one, hausdorffMeasure_real, Real.ball_eq_Ioo,
        Real.volume_Ioo, show x + r - (x - r) = 2 * r by ring, pow_one,
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
        ENNReal.div_self (mul_ne_zero two_ne_zero (ENNReal.ofReal_pos.2 hr_pos).ne')
          (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)]

/-- The unit interval `Set.Icc (0 : ℝ) 1` is `1`-Hausdorff regular. -/
theorem isHausdorffRegular_Icc_zero_one : IsHausdorffRegular 1 (Set.Icc (0 : ℝ) 1) :=
  isHausdorffRegular_Icc 0 1

/-- `Set.univ : Set ℝ` is not `1`-Hausdorff regular, since `μH[1] Set.univ = ⊤`. -/
theorem not_isHausdorffRegular_univ_real : ¬ IsHausdorffRegular 1 (Set.univ : Set ℝ) := by
  intro h
  have htop := h.measure_ne_top
  rw [Nat.cast_one, hausdorffMeasure_real, Real.volume_univ] at htop
  exact htop rfl

end SubsetAndWitnesses

end MeasureTheory
