module

public import TauCeti.Analysis.GradientFlow.UpperGradient

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.Function.MetricDerivative.Reparameterization
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Affine

/-!
# Curve Modulus, Fuglede's Theorem, and Weak Upper Gradients

This module develops the variational `p`-modulus `MeasureTheory.curveModulus` of curve families
`Γ : Set (ℝ → X)` parameterized on `(0, 1]` in an extended pseudometric measure space, proves its
outer-measure properties and Fuglede's `Lᵖ` characterizations of `p`-exceptional curve families,
and introduces `p`-weak upper gradients `MeasureTheory.IsWeakUpperGradient` bridging
`TauCeti.metricDerivative` and `TauCeti.IsStrongUpperGradient`.

## Main declarations

* `MeasureTheory.IsAdmissibleModulusDensity`: measurability and unit lower line-integral bound
  `1 ≤ ∫⁻ t in Set.Ioc 0 1, ρ (γ t) * TauCeti.metricDerivative γ t` along every curve `γ ∈ Γ`.
* `MeasureTheory.curveModulus`: the `p`-modulus `Mod_p(Γ) = ⨅ ρ, ∫⁻ x, ρ x ^ p ∂μ` over measurable
  densities admissible for `Γ`.
* `MeasureTheory.curveModulus_mono`, `MeasureTheory.curveModulus_le_of_minorized`,
  `MeasureTheory.lintegral_metricDerivative_affineSubcurve_le`,
  `MeasureTheory.curveModulus_le_of_affineSubcurve`, `MeasureTheory.curveModulus_iUnion_le`,
  `MeasureTheory.curveModulusOuterMeasure`: monotonicity, curve-shortening and affine-subcurve
  minorization, countable subadditivity, and the bundled `OuterMeasure (ℝ → X)` for `1 ≤ p`.
* `MeasureTheory.curveModulus_eq_zero_iff`: Fuglede's characterization of `p`-exceptional curve
  families (`1 ≤ p`) via a measurable `Lᵖ(μ)` density `g` with infinite line integral along every
  curve in `Γ`.
* `MeasureTheory.curveModulus_pos_lintegral_indicator_eq_zero`: curves spending positive arc length
  inside a measurable `μ`-null set have `p`-modulus zero.
* `MeasureTheory.curveModulus_not_tendsto_lintegral_eq_zero`: Fuglede's summable `Lᵖ` convergence
  lemma showing line integrals along curves tend to `0` outside a `p`-exceptional family whenever
  `∑' k, (∫⁻ x, h k x ^ p ∂μ) ^ (1 / p) < ⊤`.
* `MeasureTheory.IsWeakUpperGradient`: `g : X → ℝ≥0∞` is a `p`-weak upper gradient of `u : X → ℝ`
  with respect to `μ` if the family of absolutely continuous curves on `[0, 1]` violating
  `edist (u (γ 0)) (u (γ 1)) ≤ ∫⁻ t in Set.Ioc 0 1, g (γ t) * TauCeti.metricDerivative γ t` has
  `p`-modulus zero.
* `TauCeti.IsStrongUpperGradient.isWeakUpperGradient`,
  `LocallyLipschitz.isWeakUpperGradient_descendingSlope`, `MeasureTheory.isWeakUpperGradient_const`,
  `MeasureTheory.IsWeakUpperGradient.mono`, `MeasureTheory.IsWeakUpperGradient.const_smul`,
  `MeasureTheory.IsWeakUpperGradient.add`, `MeasureTheory.IsWeakUpperGradient.congr_ae`: bridge from
  strong upper gradients and descending slopes, vector-lattice calculus, and `μ`-almost-everywhere
  invariance of weak upper gradients on Borel spaces.
* `MeasureTheory.curveModulus_singleton_const`, `MeasureTheory.curveModulus_singleton_id_real`,
  `MeasureTheory.isWeakUpperGradient_id_one_real`,
  `MeasureTheory.not_isWeakUpperGradient_id_zero_real`: exact modulus evaluations for constant
  curves and the unit segment on `ℝ`, together with nontrivial positive and negative witnesses for
  `IsWeakUpperGradient`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal Interval

namespace MeasureTheory

section Preliminaries

/-- The metric derivative of a constant curve in an extended pseudometric space vanishes
identically. -/
@[simp]
theorem _root_.TauCeti.metricDerivative_const {X : Type*} [PseudoEMetricSpace X]
    (x₀ : X) (t : ℝ) :
    TauCeti.metricDerivative (fun _ ↦ x₀) t = 0 := by
  simp [TauCeti.metricDerivative_def]

/-- On `ℝ`, the metric derivative of the identity parameterization `id : ℝ → ℝ` is identically
`1`. -/
@[simp]
theorem _root_.TauCeti.metricDerivative_id_real (t : ℝ) :
    TauCeti.metricDerivative (id : ℝ → ℝ) t = 1 := by
  simpa using (hasDerivAt_id t).metricDerivative_eq

private lemma sum_lintegral_le_lintegral_sum {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    ∑ i ∈ s, ∫⁻ a, f i a ∂μ ≤ ∫⁻ a, ∑ i ∈ s, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hjt ih =>
    rw [Finset.sum_insert hjt]
    calc ∫⁻ a, f j a ∂μ + ∑ i ∈ t, ∫⁻ a, f i a ∂μ
        ≤ ∫⁻ a, f j a ∂μ + ∫⁻ a, ∑ i ∈ t, f i a ∂μ := by gcongr
      _ ≤ ∫⁻ a, (f j a + ∑ i ∈ t, f i a) ∂μ := le_lintegral_add _ _
      _ = ∫⁻ a, ∑ i ∈ insert j t, f i a ∂μ := by simp_rw [Finset.sum_insert hjt]

private lemma lintegral_tsum_Lp_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p : ℝ} (hp : 1 ≤ p) {h : ℕ → X → ℝ≥0∞} (hm : ∀ k, Measurable (h k)) :
    (∫⁻ x, (∑' k : ℕ, h k x) ^ p ∂μ) ^ (1 / p) ≤
      ∑' k : ℕ, (∫⁻ x, h k x ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_inv_pos : 0 < 1 / p := one_div_pos.2 hp0
  have hfin (N : ℕ) : (∫⁻ x, (∑ k ∈ Finset.range N, h k x) ^ p ∂μ) ^ (1 / p) ≤
      ∑ k ∈ Finset.range N, (∫⁻ x, h k x ^ p ∂μ) ^ (1 / p) := by
    induction N with
    | zero => simp [hp0]
    | succ n ih =>
      have hsum_meas : Measurable (fun x ↦ ∑ k ∈ Finset.range n, h k x) :=
        Finset.measurable_sum _ fun k _ ↦ hm k
      rw [Finset.sum_range_succ]
      calc (∫⁻ x, (∑ k ∈ Finset.range (n + 1), h k x) ^ p ∂μ) ^ (1 / p)
          = (∫⁻ x, ((fun x ↦ ∑ k ∈ Finset.range n, h k x) + h n) x ^ p ∂μ) ^ (1 / p) := by
            simp_rw [Pi.add_apply, Finset.sum_range_succ]
        _ ≤ (∫⁻ x, (∑ k ∈ Finset.range n, h k x) ^ p ∂μ) ^ (1 / p) +
              (∫⁻ x, h n x ^ p ∂μ) ^ (1 / p) :=
            ENNReal.lintegral_Lp_add_le hsum_meas.aemeasurable (hm n).aemeasurable hp
        _ ≤ (∑ k ∈ Finset.range n, (∫⁻ x, h k x ^ p ∂μ) ^ (1 / p)) +
              (∫⁻ x, h n x ^ p ∂μ) ^ (1 / p) := by gcongr
  have hsup_fun : (fun x ↦ (∑' k : ℕ, h k x) ^ p) =
      fun x ↦ ⨆ N : ℕ, (∑ k ∈ Finset.range N, h k x) ^ p := by
    ext x
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_rpow_of_pos hp0]
  have hmeas_part (N : ℕ) : Measurable (fun x ↦ (∑ k ∈ Finset.range N, h k x) ^ p) :=
    (Finset.measurable_sum _ fun k _ ↦ hm k).pow_const p
  have hmono_part : Monotone (fun (N : ℕ) x ↦ (∑ k ∈ Finset.range N, h k x) ^ p) :=
    fun _ _ hmn _ ↦ ENNReal.rpow_le_rpow
      (Finset.sum_le_sum_of_subset (Finset.range_mono hmn)) hp0.le
  rw [hsup_fun, lintegral_iSup hmeas_part hmono_part, ENNReal.iSup_rpow_of_pos hp_inv_pos,
    ENNReal.tsum_eq_iSup_nat]
  exact iSup_mono hfin

end Preliminaries

/-- Along an orientation-preserving affine subcurve reparameterization
`t ↦ γ ((1 - t) * a + t * b)` on `[a, b] ⊆ [0, 1]`, the lower line integral of any density
`ρ : X → ℝ≥0∞` against `TauCeti.metricDerivative` over `(0, 1]` is bounded above by the
corresponding lower line integral along `γ`. -/
theorem lintegral_metricDerivative_affineSubcurve_le {X : Type*} [PseudoEMetricSpace X]
    (γ : ℝ → X) (ρ : X → ℝ≥0∞) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫⁻ t in Ioc (0 : ℝ) 1,
      ρ (γ ((1 - t) * a + t * b)) *
        TauCeti.metricDerivative (fun s ↦ γ ((1 - s) * a + s * b)) t ≤
      ∫⁻ u in Ioc (0 : ℝ) 1, ρ (γ u) * TauCeti.metricDerivative γ u := by
  have hsub_eq :
      ∫⁻ t in Ioc (0 : ℝ) 1,
        ρ (γ ((1 - t) * a + t * b)) *
          TauCeti.metricDerivative (fun s ↦ γ ((1 - s) * a + s * b)) t =
        ∫⁻ u in Ioc a b, ρ (γ u) * TauCeti.metricDerivative γ u := by
    rcases hab.eq_or_lt with rfl | hab_lt
    · have hconst : (fun s : ℝ ↦ γ ((1 - s) * a + s * a)) = fun _ ↦ γ a := by
        ext s; congr 1; ring
      simp [hconst]
    · set c : ℝ := b - a
      have hc_pos : 0 < c := sub_pos.2 hab_lt
      have hlin (s : ℝ) : (1 - s) * a + s * b = c * s + a := by dsimp [c]; ring
      let f : ℝ → ℝ≥0∞ := fun u ↦ ρ (γ u) * TauCeti.metricDerivative γ u
      have hint :
          (fun t : ℝ ↦ ρ (γ ((1 - t) * a + t * b)) *
            TauCeti.metricDerivative (fun s ↦ γ ((1 - s) * a + s * b)) t) =
            fun t ↦ ENNReal.ofReal |c| * f (c * t + a) := by
        ext t
        simp_rw [hlin, TauCeti.metricDerivative_comp_mul_add γ c a t]
        dsimp [f]; ring
      rw [hint, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← uIoc_of_le (zero_le_one' ℝ),
        TauCeti.setLIntegral_comp_mul_add_uIoc f hc_pos.ne' a 0 1]
      have h0 : c * 0 + a = a := by ring
      have h1 : c * 1 + a = b := by dsimp [c]; ring
      have hcancel : ENNReal.ofReal |c| * ENNReal.ofReal |c⁻¹| = 1 := by
        rw [abs_of_pos hc_pos, abs_of_pos (inv_pos.2 hc_pos), ← ENNReal.ofReal_mul hc_pos.le,
          mul_inv_cancel₀ hc_pos.ne', ENNReal.ofReal_one]
      rw [h0, h1, uIoc_of_le hab, ← mul_assoc, hcancel, one_mul]
  exact hsub_eq.trans_le (lintegral_mono_set (Ioc_subset_Ioc ha hb))

section CurveModulus

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]

/-- A density `ρ : X → ℝ≥0∞` is *admissible* for a curve family `Γ : Set (ℝ → X)` parameterized on
`(0, 1]` if `ρ` is measurable and its lower line integral against `TauCeti.metricDerivative` is at
least `1` along every curve `γ ∈ Γ`. -/
@[expose] def IsAdmissibleModulusDensity (Γ : Set (ℝ → X)) (ρ : X → ℝ≥0∞) : Prop :=
  Measurable ρ ∧
    ∀ γ ∈ Γ, 1 ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ρ (γ t) * TauCeti.metricDerivative γ t

/-- Explicit unfolding formula for `IsAdmissibleModulusDensity`. -/
theorem isAdmissibleModulusDensity_def (Γ : Set (ℝ → X)) (ρ : X → ℝ≥0∞) :
    IsAdmissibleModulusDensity Γ ρ =
      (Measurable ρ ∧
        ∀ γ ∈ Γ, 1 ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ρ (γ t) * TauCeti.metricDerivative γ t) :=
  rfl

/-- Logical characterization of `IsAdmissibleModulusDensity`. -/
@[grind =]
theorem isAdmissibleModulusDensity_iff {Γ : Set (ℝ → X)} {ρ : X → ℝ≥0∞} :
    IsAdmissibleModulusDensity Γ ρ ↔ Measurable ρ ∧
      ∀ γ ∈ Γ, 1 ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ρ (γ t) * TauCeti.metricDerivative γ t := Iff.rfl

/-- An admissible modulus density is measurable. -/
theorem IsAdmissibleModulusDensity.measurable {Γ : Set (ℝ → X)} {ρ : X → ℝ≥0∞}
    (hρ : IsAdmissibleModulusDensity Γ ρ) : Measurable ρ := hρ.1

/-- An admissible modulus density integrates to at least `1` against the metric speed along every
curve in the family. -/
theorem IsAdmissibleModulusDensity.one_le_lintegral {Γ : Set (ℝ → X)} {ρ : X → ℝ≥0∞}
    (hρ : IsAdmissibleModulusDensity Γ ρ) {γ : ℝ → X} (hγ : γ ∈ Γ) :
    1 ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ρ (γ t) * TauCeti.metricDerivative γ t :=
  hρ.2 γ hγ

/-- Upward monotonicity of admissibility in the measurable density `ρ`. -/
theorem IsAdmissibleModulusDensity.mono {Γ : Set (ℝ → X)} {ρ ρ' : X → ℝ≥0∞}
    (hρ : IsAdmissibleModulusDensity Γ ρ) (hρ' : Measurable ρ') (hle : ρ ≤ ρ') :
    IsAdmissibleModulusDensity Γ ρ' :=
  ⟨hρ', fun γ hγ ↦ (hρ.2 γ hγ).trans <|
    lintegral_mono fun t ↦ mul_le_mul_left (hle (γ t)) _⟩

/-- Anti-monotonicity of admissibility with respect to the curve family `Γ`. -/
theorem IsAdmissibleModulusDensity.anti {Γ₁ Γ₂ : Set (ℝ → X)} {ρ : X → ℝ≥0∞} (hΓ : Γ₁ ⊆ Γ₂)
    (hρ : IsAdmissibleModulusDensity Γ₂ ρ) : IsAdmissibleModulusDensity Γ₁ ρ :=
  ⟨hρ.1, fun γ hγ ↦ hρ.2 γ (hΓ hγ)⟩

/-- Every measurable density is vacuously admissible for the empty curve family. -/
theorem isAdmissibleModulusDensity_empty {ρ : X → ℝ≥0∞} (hρ : Measurable ρ) :
    IsAdmissibleModulusDensity (∅ : Set (ℝ → X)) ρ := ⟨hρ, by simp⟩

/-- The pointwise supremum of admissible densities for `Γ₁` and `Γ₂` is admissible for `Γ₁ ∪ Γ₂`. -/
theorem IsAdmissibleModulusDensity.sup {Γ₁ Γ₂ : Set (ℝ → X)} {ρ₁ ρ₂ : X → ℝ≥0∞}
    (hρ₁ : IsAdmissibleModulusDensity Γ₁ ρ₁) (hρ₂ : IsAdmissibleModulusDensity Γ₂ ρ₂) :
    IsAdmissibleModulusDensity (Γ₁ ∪ Γ₂) (ρ₁ ⊔ ρ₂) := by
  refine ⟨hρ₁.1.sup hρ₂.1, fun γ hγ ↦ ?_⟩
  rcases hγ with hγ₁ | hγ₂
  · exact (hρ₁.mono (hρ₁.1.sup hρ₂.1) le_sup_left).2 γ hγ₁
  · exact (hρ₂.mono (hρ₁.1.sup hρ₂.1) le_sup_right).2 γ hγ₂

/-- The `p`-modulus of a curve family `Γ : Set (ℝ → X)` with respect to a measure `μ` on `X`,
defined as the infimum of `∫⁻ x, ρ x ^ p ∂μ` over all admissible measurable densities `ρ`. -/
@[expose] def curveModulus (p : ℝ) (μ : Measure X) (Γ : Set (ℝ → X)) : ℝ≥0∞ :=
  ⨅ (ρ : X → ℝ≥0∞) (_ : IsAdmissibleModulusDensity Γ ρ), ∫⁻ x, ρ x ^ p ∂μ

/-- Explicit unfolding formula for `curveModulus`. -/
theorem curveModulus_def (p : ℝ) (μ : Measure X) (Γ : Set (ℝ → X)) :
    curveModulus p μ Γ =
      ⨅ (ρ : X → ℝ≥0∞) (_ : IsAdmissibleModulusDensity Γ ρ), ∫⁻ x, ρ x ^ p ∂μ :=
  rfl

/-- Any admissible density `ρ` bounds `curveModulus p μ Γ` from above by its `Lᵖ(μ)` energy
`∫⁻ x, ρ x ^ p ∂μ`. -/
theorem curveModulus_le_lintegral {p : ℝ} {μ : Measure X} {Γ : Set (ℝ → X)} {ρ : X → ℝ≥0∞}
    (hρ : IsAdmissibleModulusDensity Γ ρ) : curveModulus p μ Γ ≤ ∫⁻ x, ρ x ^ p ∂μ :=
  iInf₂_le ρ hρ

/-- Universal lower-bound characterization of `curveModulus`. -/
theorem le_curveModulus_iff {p : ℝ} {μ : Measure X} {Γ : Set (ℝ → X)} {c : ℝ≥0∞} :
    c ≤ curveModulus p μ Γ ↔
      ∀ ρ : X → ℝ≥0∞, IsAdmissibleModulusDensity Γ ρ → c ≤ ∫⁻ x, ρ x ^ p ∂μ :=
  le_iInf₂_iff

/-- For positive exponent `0 < p`, the `p`-modulus of the empty curve family vanishes. -/
@[simp]
theorem curveModulus_empty {p : ℝ} (hp : 0 < p) (μ : Measure X) :
    curveModulus p μ (∅ : Set (ℝ → X)) = 0 := by
  rw [← nonpos_iff_eq_zero]
  refine (curveModulus_le_lintegral (ρ := 0) (isAdmissibleModulusDensity_empty measurable_const))
    |>.trans ?_
  simp [ENNReal.zero_rpow_of_pos hp]

/-- Monotonicity of `curveModulus` with respect to inclusion of curve families. -/
@[gcongr]
theorem curveModulus_mono {p : ℝ} {μ : Measure X} {Γ₁ Γ₂ : Set (ℝ → X)} (hΓ : Γ₁ ⊆ Γ₂) :
    curveModulus p μ Γ₁ ≤ curveModulus p μ Γ₂ :=
  le_iInf₂ fun _ hρ ↦ curveModulus_le_lintegral (hρ.anti hΓ)

/-- Monotonicity of `curveModulus` with respect to the underlying measure `μ`. -/
theorem curveModulus_mono_measure {p : ℝ} {μ₁ μ₂ : Measure X} (hμ : μ₁ ≤ μ₂) (Γ : Set (ℝ → X)) :
    curveModulus p μ₁ Γ ≤ curveModulus p μ₂ Γ := iInf₂_mono fun _ _ ↦ lintegral_mono' hμ le_rfl

/-- **Curve-shortening minorization principle.** If every curve `γ ∈ Γ₁` admits a curve `σ ∈ Γ₂`
whose line integral against every measurable density `ρ` is at most that of `γ`, then
`curveModulus p μ Γ₁ ≤ curveModulus p μ Γ₂`. -/
theorem curveModulus_le_of_minorized {p : ℝ} {μ : Measure X} {Γ₁ Γ₂ : Set (ℝ → X)}
    (h : ∀ γ ∈ Γ₁, ∃ σ ∈ Γ₂, ∀ ρ : X → ℝ≥0∞, Measurable ρ →
      ∫⁻ t in Ioc (0 : ℝ) 1, ρ (σ t) * TauCeti.metricDerivative σ t ≤
        ∫⁻ t in Ioc (0 : ℝ) 1, ρ (γ t) * TauCeti.metricDerivative γ t) :
    curveModulus p μ Γ₁ ≤ curveModulus p μ Γ₂ := by
  refine le_iInf₂ fun ρ hρ ↦ curveModulus_le_lintegral ⟨hρ.1, fun γ hγ ↦ ?_⟩
  obtain ⟨σ, hσ, hle⟩ := h γ hγ
  exact (hρ.2 σ hσ).trans (hle ρ hρ.1)

/-- **Affine subcurve minorization of curve modulus.** If every curve `γ ∈ Γ₁` admits an
orientation-preserving affine subcurve `t ↦ γ ((1 - t) * a + t * b)` (`0 ≤ a ≤ b ≤ 1`) belonging
to `Γ₂`, then `curveModulus p μ Γ₁ ≤ curveModulus p μ Γ₂`. -/
theorem curveModulus_le_of_affineSubcurve {p : ℝ} {μ : Measure X} {Γ₁ Γ₂ : Set (ℝ → X)}
    (h : ∀ γ ∈ Γ₁, ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
      (fun t : ℝ ↦ γ ((1 - t) * a + t * b)) ∈ Γ₂) :
    curveModulus p μ Γ₁ ≤ curveModulus p μ Γ₂ := by
  refine curveModulus_le_of_minorized fun γ hγ ↦ ?_
  obtain ⟨a, b, ha, hab, hb, hmem⟩ := h γ hγ
  exact ⟨_, hmem, fun ρ _ ↦ lintegral_metricDerivative_affineSubcurve_le γ ρ ha hab hb⟩

/-- **Countable subadditivity of curve modulus.** For every positive exponent `0 < p` (and in
particular for `1 ≤ p`), the `p`-modulus of a countable union of curve families is at most the sum
of their `p`-moduli. -/
theorem curveModulus_iUnion_le {p : ℝ} (hp : 0 < p) {μ : Measure X} (Γ : ℕ → Set (ℝ → X)) :
    curveModulus p μ (⋃ n : ℕ, Γ n) ≤ ∑' n : ℕ, curveModulus p μ (Γ n) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hsum ↦ ?_
  obtain ⟨δ, hδ_pos, hδ_sum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.coe_pos.2 hε).ne' ℕ
  have hex (n : ℕ) : ∃ ρ : X → ℝ≥0∞, IsAdmissibleModulusDensity (Γ n) ρ ∧
      ∫⁻ x, ρ x ^ p ∂μ < curveModulus p μ (Γ n) + δ n := by
    have hfin : curveModulus p μ (Γ n) < ⊤ :=
      (le_tsum (fun k ↦ curveModulus p μ (Γ k)) n).trans_lt hsum
    have hlt : curveModulus p μ (Γ n) < curveModulus p μ (Γ n) + δ n :=
      ENNReal.lt_add_right hfin.ne (ENNReal.coe_ne_zero.2 (hδ_pos n).ne')
    nth_rw 1 [curveModulus_def] at hlt
    rw [iInf_lt_iff] at hlt
    obtain ⟨ρ, hlt'⟩ := hlt
    obtain ⟨hρ, hlt''⟩ := iInf_lt_iff.1 hlt'
    exact ⟨ρ, hρ, hlt''⟩
  choose ρ hρ_adm hρ_int using hex
  let ρ_tot : X → ℝ≥0∞ := fun x ↦ (∑' n : ℕ, ρ n x ^ p) ^ (1 / p)
  have hmeas_tot : Measurable ρ_tot :=
    (Measurable.tsum fun n ↦ (hρ_adm n).1.pow_const p).pow_const (1 / p)
  have hle_tot (n : ℕ) : ρ n ≤ ρ_tot := fun x ↦ by
    calc ρ n x = (ρ n x ^ p) ^ (1 / p) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
      _ ≤ (∑' k : ℕ, ρ k x ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (le_tsum (fun k ↦ ρ k x ^ p) n) (one_div_nonneg.2 hp.le)
  have hadm_tot : IsAdmissibleModulusDensity (⋃ n : ℕ, Γ n) ρ_tot := by
    refine ⟨hmeas_tot, fun γ hγ ↦ ?_⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 hγ
    exact ((hρ_adm n).mono hmeas_tot (hle_tot n)).2 γ hn
  calc curveModulus p μ (⋃ n : ℕ, Γ n)
      ≤ ∫⁻ x, ρ_tot x ^ p ∂μ := curveModulus_le_lintegral hadm_tot
    _ = ∫⁻ x, (∑' n : ℕ, ρ n x ^ p) ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        dsimp only [ρ_tot]
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    _ = ∑' n : ℕ, ∫⁻ x, ρ n x ^ p ∂μ :=
        lintegral_tsum fun n ↦ ((hρ_adm n).1.pow_const p).aemeasurable
    _ ≤ ∑' n : ℕ, (curveModulus p μ (Γ n) + δ n) := tsum_le_tsum fun n ↦ (hρ_int n).le
    _ = (∑' n : ℕ, curveModulus p μ (Γ n)) + ∑' n : ℕ, (δ n : ℝ≥0∞) := tsum_add
    _ ≤ (∑' n : ℕ, curveModulus p μ (Γ n)) + ε := by gcongr

/-- Binary subadditivity of `curveModulus` for `0 < p`. -/
theorem curveModulus_union_le {p : ℝ} (hp : 0 < p) {μ : Measure X}
    (Γ₁ Γ₂ : Set (ℝ → X)) :
    curveModulus p μ (Γ₁ ∪ Γ₂) ≤ curveModulus p μ Γ₁ + curveModulus p μ Γ₂ := by
  let F : ℕ → Set (ℝ → X)
    | 0 => Γ₁
    | 1 => Γ₂
    | _ + 2 => ∅
  have hunion : Γ₁ ∪ Γ₂ = ⋃ n : ℕ, F n := by
    ext γ
    simp only [mem_union, mem_iUnion]
    refine ⟨fun h ↦ h.elim (fun h₁ ↦ ⟨0, h₁⟩) (fun h₂ ↦ ⟨1, h₂⟩), ?_⟩
    rintro ⟨_ | _ | n, h⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim h
  rw [hunion]
  refine (curveModulus_iUnion_le hp F).trans ?_
  rw [tsum_eq_add_tsum_ite 0, tsum_eq_add_tsum_ite 1]
  have htail :
      (∑' n : ℕ, if n = 1 then 0 else if n = 0 then 0 else curveModulus p μ (F n)) = 0 := by
    refine tsum_eq_zero_iff.2 fun n ↦ ?_
    rcases n with _ | _ | n <;> simp [F, curveModulus_empty hp]
  simp [F, htail]

/-- For `1 ≤ p`, `curveModulus p μ` packaged as a `MeasureTheory.OuterMeasure` on the curve space
`ℝ → X`. -/
@[expose] def curveModulusOuterMeasure (p : ℝ) (hp : 1 ≤ p) (μ : Measure X) :
    OuterMeasure (ℝ → X) where
  measureOf := curveModulus p μ
  empty := curveModulus_empty (zero_lt_one.trans_le hp) μ
  mono h := curveModulus_mono h
  iUnion_nat Γ _ := curveModulus_iUnion_le (zero_lt_one.trans_le hp) Γ

/-- Evaluation of `curveModulusOuterMeasure` agrees with `curveModulus`. -/
@[simp, grind =]
theorem curveModulusOuterMeasure_apply (p : ℝ) (hp : 1 ≤ p) (μ : Measure X) (Γ : Set (ℝ → X)) :
    curveModulusOuterMeasure p hp μ Γ = curveModulus p μ Γ := rfl

/-- Any constant curve has vanishing metric speed everywhere, so no density is admissible for
`{fun _ ↦ x₀}` and its `p`-modulus equals `⊤` for every exponent `p : ℝ` and measure `μ`. -/
@[simp]
theorem curveModulus_singleton_const (p : ℝ) (μ : Measure X) (x₀ : X) :
    curveModulus p μ {fun _ ↦ x₀} = ⊤ := by
  rw [curveModulus_def, eq_top_iff]
  refine le_iInf₂ fun ρ hρ ↦ ?_
  have hbad := hρ.one_le_lintegral (mem_singleton (fun _ : ℝ ↦ x₀))
  simp at hbad

end CurveModulus

section Fuglede

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]

/-- If a measurable `Lᵖ(μ)`-integrable density `g : X → ℝ≥0∞` (`0 < p`) has infinite lower line
integral along every curve of `Γ`, then `curveModulus p μ Γ = 0`. -/
theorem curveModulus_eq_zero_of_exists_lintegral_eq_top {p : ℝ} (hp : 0 < p) {μ : Measure X}
    {Γ : Set (ℝ → X)} {g : X → ℝ≥0∞} (hg_meas : Measurable g)
    (hg_int : ∫⁻ x, g x ^ p ∂μ < ⊤)
    (hg_top : ∀ γ ∈ Γ, ∫⁻ t in Ioc (0 : ℝ) 1, g (γ t) * TauCeti.metricDerivative γ t = ⊤) :
    curveModulus p μ Γ = 0 := by
  rw [← nonpos_iff_eq_zero]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  set I := ∫⁻ x, g x ^ p ∂μ
  have hI1_ne_zero : I + 1 ≠ 0 := by simp
  have hI1_ne_top : I + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hg_int.ne, ENNReal.one_ne_top⟩
  have hq_pos : 0 < (ε : ℝ≥0∞) / (I + 1) :=
    ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' hI1_ne_top
  have hq_lt_top : (ε : ℝ≥0∞) / (I + 1) < ⊤ :=
    ENNReal.div_lt_top ENNReal.coe_ne_top hI1_ne_zero
  let c : ℝ≥0∞ := ((ε : ℝ≥0∞) / (I + 1)) ^ (1 / p)
  have hc_ne_zero : c ≠ 0 := (ENNReal.rpow_pos hq_pos hq_lt_top.ne).ne'
  have hc_ne_top : c ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hp.le) hq_lt_top.ne
  have hadm : IsAdmissibleModulusDensity Γ (fun x ↦ c * g x) := by
    refine ⟨hg_meas.const_mul c, fun γ hγ ↦ ?_⟩
    have hmul : (fun t ↦ (c * g (γ t)) * TauCeti.metricDerivative γ t) =
        fun t ↦ c * (g (γ t) * TauCeti.metricDerivative γ t) :=
      funext fun _ ↦ mul_assoc _ _ _
    rw [hmul, lintegral_const_mul' c _ hc_ne_top, hg_top γ hγ, ENNReal.mul_top hc_ne_zero]
    exact le_top
  calc curveModulus p μ Γ
      ≤ ∫⁻ x, (c * g x) ^ p ∂μ := curveModulus_le_lintegral hadm
    _ = c ^ p * I := by
        simp_rw [ENNReal.mul_rpow_of_nonneg c _ hp.le]
        exact lintegral_const_mul' (c ^ p) _ (ENNReal.rpow_ne_top_of_nonneg hp.le hc_ne_top)
    _ = ((ε : ℝ≥0∞) / (I + 1)) * I := by
        dsimp only [c]
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    _ ≤ ((ε : ℝ≥0∞) / (I + 1)) * (I + 1) := by gcongr; exact le_self_add
    _ = ε := ENNReal.div_mul_cancel hI1_ne_zero hI1_ne_top

/-- **Fuglede's characterization of `p`-exceptional curve families.** For `1 ≤ p`, a curve family
`Γ` has `p`-modulus zero if and only if there exists a measurable `Lᵖ(μ)`-integrable function
`g : X → ℝ≥0∞` whose lower line integral along every curve `γ ∈ Γ` is `⊤`. -/
theorem curveModulus_eq_zero_iff {p : ℝ} (hp : 1 ≤ p) {μ : Measure X} {Γ : Set (ℝ → X)} :
    curveModulus p μ Γ = 0 ↔
      ∃ g : X → ℝ≥0∞, Measurable g ∧ ∫⁻ x, g x ^ p ∂μ < ⊤ ∧
        ∀ γ ∈ Γ, ∫⁻ t in Ioc (0 : ℝ) 1, g (γ t) * TauCeti.metricDerivative γ t = ⊤ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine ⟨fun hmod ↦ ?_, fun ⟨g, hgm, hgi, hgt⟩ ↦
    curveModulus_eq_zero_of_exists_lintegral_eq_top hp0 hgm hgi hgt⟩
  obtain ⟨δ, hδ_pos, hδ_sum⟩ :=
    ENNReal.exists_pos_sum_of_countable (one_ne_zero' ℝ≥0∞) ℕ
  have hex (k : ℕ) : ∃ ρ : X → ℝ≥0∞, IsAdmissibleModulusDensity Γ ρ ∧
      ∫⁻ x, ρ x ^ p ∂μ < (δ k : ℝ≥0∞) ^ p := by
    have hlt : curveModulus p μ Γ < (δ k : ℝ≥0∞) ^ p := by
      rw [hmod]
      exact ENNReal.rpow_pos (ENNReal.coe_pos.2 (hδ_pos k)) ENNReal.coe_ne_top
    rw [curveModulus_def, iInf_lt_iff] at hlt
    obtain ⟨ρ, hlt'⟩ := hlt
    obtain ⟨hρ, hlt''⟩ := iInf_lt_iff.1 hlt'
    exact ⟨ρ, hρ, hlt''⟩
  choose ρ hρ_adm hρ_int using hex
  let g : X → ℝ≥0∞ := fun x ↦ ∑' k : ℕ, ρ k x
  have hg_meas : Measurable g := Measurable.tsum fun k ↦ (hρ_adm k).1
  have hg_norm : (∫⁻ x, g x ^ p ∂μ) ^ (1 / p) ≤ 1 := by
    calc (∫⁻ x, g x ^ p ∂μ) ^ (1 / p)
        ≤ ∑' k : ℕ, (∫⁻ x, ρ k x ^ p ∂μ) ^ (1 / p) :=
          lintegral_tsum_Lp_le μ hp fun k ↦ (hρ_adm k).1
      _ ≤ ∑' k : ℕ, (δ k : ℝ≥0∞) := by
          refine tsum_le_tsum fun k ↦ ?_
          calc (∫⁻ x, ρ k x ^ p ∂μ) ^ (1 / p)
              ≤ ((δ k : ℝ≥0∞) ^ p) ^ (1 / p) :=
                ENNReal.rpow_le_rpow (hρ_int k).le (one_div_nonneg.2 hp0.le)
            _ = (δ k : ℝ≥0∞) := by
                rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ 1 := hδ_sum.le
  have hg_int : ∫⁻ x, g x ^ p ∂μ < ⊤ := by
    have hle1 : ∫⁻ x, g x ^ p ∂μ ≤ 1 := by
      calc ∫⁻ x, g x ^ p ∂μ
          = ((∫⁻ x, g x ^ p ∂μ) ^ (1 / p)) ^ p := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
        _ ≤ (1 : ℝ≥0∞) ^ p := ENNReal.rpow_le_rpow hg_norm hp0.le
        _ = 1 := ENNReal.one_rpow p
    exact hle1.trans_lt ENNReal.one_lt_top
  refine ⟨g, hg_meas, hg_int, fun γ hγ ↦ ?_⟩
  refine eq_top_iff.2 <| ENNReal.le_of_forall_nnreal_lt fun r _ ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (r : ℝ)
  have hrN : (r : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by exact_mod_cast hN.le
  refine hrN.trans ?_
  calc (N : ℝ≥0∞)
      = ∑ _k ∈ Finset.range N, (1 : ℝ≥0∞) := by simp
    _ ≤ ∑ k ∈ Finset.range N, ∫⁻ t in Ioc (0 : ℝ) 1, ρ k (γ t) * TauCeti.metricDerivative γ t :=
        Finset.sum_le_sum fun k _ ↦ (hρ_adm k).2 γ hγ
    _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ∑ k ∈ Finset.range N,
          ρ k (γ t) * TauCeti.metricDerivative γ t :=
        sum_lintegral_le_lintegral_sum _ _ _
    _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, g (γ t) * TauCeti.metricDerivative γ t := by
        refine lintegral_mono fun t ↦ ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_left (sum_le_tsum (Finset.range N)) _

/-- Binary union closure of `p`-exceptional curve families (`0 < p`). -/
theorem curveModulus_eq_zero_union {p : ℝ} (hp : 0 < p) {μ : Measure X}
    {Γ₁ Γ₂ : Set (ℝ → X)} (h₁ : curveModulus p μ Γ₁ = 0) (h₂ : curveModulus p μ Γ₂ = 0) :
    curveModulus p μ (Γ₁ ∪ Γ₂) = 0 := by
  rw [← nonpos_iff_eq_zero]
  exact (curveModulus_union_le hp Γ₁ Γ₂).trans_eq (by simp [h₁, h₂])

/-- Countable union closure of `p`-exceptional curve families (`0 < p`). -/
theorem curveModulus_eq_zero_iUnion {p : ℝ} (hp : 0 < p) {μ : Measure X}
    {Γ : ℕ → Set (ℝ → X)} (h : ∀ n, curveModulus p μ (Γ n) = 0) :
    curveModulus p μ (⋃ n : ℕ, Γ n) = 0 := by
  rw [← nonpos_iff_eq_zero]
  exact (curveModulus_iUnion_le hp Γ).trans_eq (by simp [h])

/-- **Null-set positive-length lemma.** For `0 < p` (and in particular for `1 ≤ p`), if `E` is a
measurable `μ`-null set in `X`, then the family of curves spending positive arc length inside `E`
has `p`-modulus zero. -/
theorem curveModulus_pos_lintegral_indicator_eq_zero {p : ℝ} (hp : 0 < p) {μ : Measure X}
    {E : Set X} (hE_meas : MeasurableSet E) (hE_null : μ E = 0) :
    curveModulus p μ
      {γ : ℝ → X |
        0 < ∫⁻ t in Ioc (0 : ℝ) 1, E.indicator 1 (γ t) * TauCeti.metricDerivative γ t} = 0 := by
  let ρ : X → ℝ≥0∞ := E.indicator (fun _ ↦ ⊤)
  have hρ_meas : Measurable ρ := measurable_const.indicator hE_meas
  have hadm : IsAdmissibleModulusDensity
      {γ : ℝ → X |
        0 < ∫⁻ t in Ioc (0 : ℝ) 1, E.indicator 1 (γ t) * TauCeti.metricDerivative γ t} ρ := by
    refine ⟨hρ_meas, fun γ hγ ↦ ?_⟩
    set I := ∫⁻ t in Ioc (0 : ℝ) 1, E.indicator 1 (γ t) * TauCeti.metricDerivative γ t
    have hI_pos : 0 < I := hγ
    obtain ⟨n, hn⟩ : ∃ n : ℕ, 1 ≤ ((n + 1 : ℕ) : ℝ≥0∞) * I := by
      rcases eq_or_ne I ⊤ with hItop | hIfin
      · exact ⟨0, by simp [hItop]⟩
      · have hI_real : 0 < I.toReal := ENNReal.toReal_pos hI_pos.ne' hIfin
        obtain ⟨n, hn⟩ := exists_nat_ge (1 / I.toReal)
        refine ⟨n, ?_⟩
        have hpos : (n : ℝ) < (n + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self n
        have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * I.toReal :=
          (div_le_iff₀ hI_real).1 (hn.trans hpos.le)
        calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
          _ ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * I.toReal) := ENNReal.ofReal_le_ofReal h1
          _ = ((n + 1 : ℕ) : ℝ≥0∞) * I := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
                ENNReal.ofReal_toReal hIfin]
    refine hn.trans ?_
    rw [← lintegral_const_mul' ((n + 1 : ℕ) : ℝ≥0∞) _ (ENNReal.natCast_ne_top (n + 1))]
    refine lintegral_mono fun t ↦ ?_
    by_cases hx : γ t ∈ E
    · by_cases hm : TauCeti.metricDerivative γ t = 0 <;> simp [ρ, hx, hm, ENNReal.top_mul]
    · simp [ρ, hx]
  rw [← nonpos_iff_eq_zero]
  refine (curveModulus_le_lintegral hadm).trans ?_
  have hae : (fun x ↦ ρ x ^ p) =ᵐ[μ] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hE_null
    by_contra hxE
    exact hx (by simp [ρ, hxE, ENNReal.zero_rpow_of_pos hp])
  simp [lintegral_congr_ae hae]

/-- **Fuglede's summable `Lᵖ` convergence lemma.** For `1 ≤ p`, if `h : ℕ → X → ℝ≥0∞` is a sequence
of measurable functions with `∑' k : ℕ, (∫⁻ x, h k x ^ p ∂μ) ^ (1 / p) < ⊤`, then the lower line
integrals `∫⁻ t in Set.Ioc 0 1, h k (γ t) * TauCeti.metricDerivative γ t` converge to `0` as
`k → ∞` along `p`-almost every curve `γ`. -/
theorem curveModulus_not_tendsto_lintegral_eq_zero {p : ℝ} (hp : 1 ≤ p) {μ : Measure X}
    {h : ℕ → X → ℝ≥0∞} (hm : ∀ k, Measurable (h k))
    (hsum : ∑' k : ℕ, (∫⁻ x, h k x ^ p ∂μ) ^ (1 / p) < ⊤) :
    curveModulus p μ
      {γ : ℝ → X |
        ¬ Tendsto (fun k ↦ ∫⁻ t in Ioc (0 : ℝ) 1, h k (γ t) * TauCeti.metricDerivative γ t)
          atTop (𝓝 0)} = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let g : X → ℝ≥0∞ := fun x ↦ ∑' k : ℕ, h k x
  have hg_meas : Measurable g := Measurable.tsum hm
  have hg_int : ∫⁻ x, g x ^ p ∂μ < ⊤ := by
    have hnorm : (∫⁻ x, g x ^ p ∂μ) ^ (1 / p) < ⊤ :=
      (lintegral_tsum_Lp_le μ hp hm).trans_lt hsum
    calc ∫⁻ x, g x ^ p ∂μ
        = ((∫⁻ x, g x ^ p ∂μ) ^ (1 / p)) ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      _ < ⊤ := ENNReal.rpow_lt_top_of_nonneg hp0.le hnorm.ne
  refine curveModulus_eq_zero_of_exists_lintegral_eq_top hp0 hg_meas hg_int fun γ hγ ↦ ?_
  by_contra hne_top
  apply hγ
  refine ENNReal.tendsto_atTop_zero_of_tsum_ne_top ?_
  rw [ENNReal.tsum_eq_iSup_nat]
  refine ne_of_lt <| (iSup_le fun N ↦ ?_).trans_lt (lt_top_iff_ne_top.2 hne_top)
  calc ∑ k ∈ Finset.range N, ∫⁻ t in Ioc (0 : ℝ) 1, h k (γ t) * TauCeti.metricDerivative γ t
      ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ∑ k ∈ Finset.range N, h k (γ t) * TauCeti.metricDerivative γ t :=
        sum_lintegral_le_lintegral_sum _ _ _
    _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, g (γ t) * TauCeti.metricDerivative γ t := by
        refine lintegral_mono fun t ↦ ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_left (sum_le_tsum (Finset.range N)) _

end Fuglede

section WeakUpperGradient

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A function `g : X → ℝ≥0∞` is a *`p`-weak upper gradient* of `u : X → ℝ` with respect to `μ` if
the family of absolutely continuous curves `γ` on `[0, 1]` violating the upper-gradient inequality
`edist (u (γ 0)) (u (γ 1)) ≤ ∫⁻ t in Set.Ioc 0 1, g (γ t) * TauCeti.metricDerivative γ t` has
`p`-modulus zero. -/
@[expose] def IsWeakUpperGradient (p : ℝ) (μ : Measure X) (u : X → ℝ) (g : X → ℝ≥0∞) : Prop :=
  curveModulus p μ
    {γ : ℝ → X | AbsolutelyContinuousOnInterval γ 0 1 ∧
      ∫⁻ t in Ioc (0 : ℝ) 1, g (γ t) * TauCeti.metricDerivative γ t <
        edist (u (γ 0)) (u (γ 1))} = 0

/-- Explicit unfolding formula for `IsWeakUpperGradient`. -/
theorem isWeakUpperGradient_def (p : ℝ) (μ : Measure X) (u : X → ℝ) (g : X → ℝ≥0∞) :
    IsWeakUpperGradient p μ u g =
      (curveModulus p μ
        {γ : ℝ → X | AbsolutelyContinuousOnInterval γ 0 1 ∧
          ∫⁻ t in Ioc (0 : ℝ) 1, g (γ t) * TauCeti.metricDerivative γ t <
            edist (u (γ 0)) (u (γ 1))} = 0) :=
  rfl

/-- Logical characterization of `IsWeakUpperGradient`. -/
@[grind =]
theorem isWeakUpperGradient_iff {p : ℝ} {μ : Measure X} {u : X → ℝ} {g : X → ℝ≥0∞} :
    IsWeakUpperGradient p μ u g ↔ curveModulus p μ
      {γ : ℝ → X | AbsolutelyContinuousOnInterval γ 0 1 ∧
        ∫⁻ t in Ioc (0 : ℝ) 1, g (γ t) * TauCeti.metricDerivative γ t <
          edist (u (γ 0)) (u (γ 1))} = 0 := Iff.rfl

/-- Every strong upper gradient in the sense of `TauCeti.IsStrongUpperGradient` is a `p`-weak upper
gradient for every `0 < p` and every measure `μ`. -/
theorem _root_.TauCeti.IsStrongUpperGradient.isWeakUpperGradient {p : ℝ} (hp : 0 < p)
    (μ : Measure X) {u : X → ℝ} {g : X → ℝ≥0∞}
    (hg : TauCeti.IsStrongUpperGradient (fun x ↦ (u x : EReal)) g) :
    IsWeakUpperGradient p μ u g := by
  rw [isWeakUpperGradient_iff]
  have hempty : {γ : ℝ → X | AbsolutelyContinuousOnInterval γ 0 1 ∧
      ∫⁻ t in Ioc (0 : ℝ) 1, g (γ t) * TauCeti.metricDerivative γ t <
        edist (u (γ 0)) (u (γ 1))} = ∅ := by
    ext γ
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
    intro hγ
    simpa [uIoc_of_le (zero_le_one' ℝ)] using hg.edist_le_lintegral hγ
  rw [hempty, curveModulus_empty hp]

/-- For a `K`-Lipschitz real-valued function `u` on a pseudometric space, the constant `(K : ℝ≥0∞)`
is a `p`-weak upper gradient for every `0 < p` and every measure `μ`. -/
theorem _root_.LipschitzWith.isWeakUpperGradient_const {p : ℝ} (hp : 0 < p) (μ : Measure X)
    {u : X → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) :
    IsWeakUpperGradient p μ u (fun _ ↦ (K : ℝ≥0∞)) := by
  rw [isWeakUpperGradient_iff]
  have hempty : {γ : ℝ → X | AbsolutelyContinuousOnInterval γ 0 1 ∧
      ∫⁻ t in Ioc (0 : ℝ) 1, (K : ℝ≥0∞) * TauCeti.metricDerivative γ t <
        edist (u (γ 0)) (u (γ 1))} = ∅ := by
    ext γ
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
    intro hγ
    calc edist (u (γ 0)) (u (γ 1))
        ≤ (K : ℝ≥0∞) * edist (γ 0) (γ 1) := hu (γ 0) (γ 1)
      _ ≤ (K : ℝ≥0∞) * ∫⁻ t in Ι (0 : ℝ) 1, TauCeti.metricDerivative γ t :=
          mul_le_mul_right (hγ.edist_le_lintegral_metricDerivative left_mem_uIcc right_mem_uIcc) _
      _ = ∫⁻ t in Ioc (0 : ℝ) 1, (K : ℝ≥0∞) * TauCeti.metricDerivative γ t := by
          rw [uIoc_of_le (zero_le_one' ℝ), lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  rw [hempty, curveModulus_empty hp]

/-- Constant functions admit `0` as a `p`-weak upper gradient for every `0 < p`. -/
theorem isWeakUpperGradient_const {p : ℝ} (hp : 0 < p) (μ : Measure X) (c : ℝ) :
    IsWeakUpperGradient p μ (fun _ ↦ c) 0 := by
  simpa [Pi.zero_def] using (LipschitzWith.const c).isWeakUpperGradient_const hp μ

/-- Pointwise upward monotonicity of `IsWeakUpperGradient` in the gradient density `g`. -/
theorem IsWeakUpperGradient.mono {p : ℝ} {μ : Measure X} {u : X → ℝ} {g₁ g₂ : X → ℝ≥0∞}
    (hu : IsWeakUpperGradient p μ u g₁) (hg : g₁ ≤ g₂) :
    IsWeakUpperGradient p μ u g₂ := by
  rw [isWeakUpperGradient_iff] at hu ⊢
  rw [← nonpos_iff_eq_zero]
  have hsub :
      {γ : ℝ → X | AbsolutelyContinuousOnInterval γ 0 1 ∧
          ∫⁻ t in Ioc (0 : ℝ) 1, g₂ (γ t) * TauCeti.metricDerivative γ t <
            edist (u (γ 0)) (u (γ 1))} ⊆
        {γ : ℝ → X | AbsolutelyContinuousOnInterval γ 0 1 ∧
          ∫⁻ t in Ioc (0 : ℝ) 1, g₁ (γ t) * TauCeti.metricDerivative γ t <
            edist (u (γ 0)) (u (γ 1))} :=
    fun γ hγ ↦ ⟨hγ.1, (lintegral_mono fun t ↦ mul_le_mul_left (hg (γ t)) _).trans_lt hγ.2⟩
  exact (curveModulus_mono hsub).trans hu.le

/-- Negating `u` preserves `IsWeakUpperGradient`. -/
theorem IsWeakUpperGradient.neg {p : ℝ} {μ : Measure X} {u : X → ℝ} {g : X → ℝ≥0∞}
    (hu : IsWeakUpperGradient p μ u g) : IsWeakUpperGradient p μ (-u) g := by
  simpa [isWeakUpperGradient_iff, Pi.neg_apply, edist_neg_neg] using hu

/-- Adding a constant to `u` preserves `IsWeakUpperGradient`. -/
theorem IsWeakUpperGradient.add_const {p : ℝ} {μ : Measure X} {u : X → ℝ} {g : X → ℝ≥0∞}
    (hu : IsWeakUpperGradient p μ u g) (c : ℝ) :
    IsWeakUpperGradient p μ (fun x ↦ u x + c) g := by
  simpa [isWeakUpperGradient_iff, edist_add_right] using hu

/-- Scaling `u` by `c : ℝ` scales its weak upper gradient by `‖c‖ₑ`. -/
theorem IsWeakUpperGradient.const_smul {p : ℝ} {μ : Measure X} {u : X → ℝ} {g : X → ℝ≥0∞}
    (hu : IsWeakUpperGradient p μ u g) (c : ℝ) :
    IsWeakUpperGradient p μ (c • u) (‖c‖ₑ • g) := by
  rw [isWeakUpperGradient_iff] at hu ⊢
  rw [← nonpos_iff_eq_zero]
  have hsub :
      {γ : ℝ → X | AbsolutelyContinuousOnInterval γ 0 1 ∧
          ∫⁻ t in Ioc (0 : ℝ) 1, (‖c‖ₑ • g) (γ t) * TauCeti.metricDerivative γ t <
            edist ((c • u) (γ 0)) ((c • u) (γ 1))} ⊆
        {γ : ℝ → X | AbsolutelyContinuousOnInterval γ 0 1 ∧
          ∫⁻ t in Ioc (0 : ℝ) 1, g (γ t) * TauCeti.metricDerivative γ t <
            edist (u (γ 0)) (u (γ 1))} := by
    intro γ hγ
    refine ⟨hγ.1, ?_⟩
    have hint : ∫⁻ t in Ioc (0 : ℝ) 1, (‖c‖ₑ • g) (γ t) * TauCeti.metricDerivative γ t =
        ‖c‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, g (γ t) * TauCeti.metricDerivative γ t := by
      simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
      exact lintegral_const_mul' ‖c‖ₑ _ eNorm_ne_top
    have hedist : edist ((c • u) (γ 0)) ((c • u) (γ 1)) =
        ‖c‖ₑ * edist (u (γ 0)) (u (γ 1)) := by
      simp only [Pi.smul_apply, smul_eq_mul, eDist_eq_eNorm_sub, ← mul_sub, eNorm_mul]
    have hlt := hγ.2
    rw [hint, hedist] at hlt
    by_contra! hle
    exact hlt.not_ge (mul_le_mul_right hle ‖c‖ₑ)
  exact (curveModulus_mono hsub).trans hu.le

/-- Pointwise scalar-multiplication variant of `IsWeakUpperGradient.const_smul`. -/
theorem IsWeakUpperGradient.const_mul {p : ℝ} {μ : Measure X} {u : X → ℝ} {g : X → ℝ≥0∞}
    (hu : IsWeakUpperGradient p μ u g) (c : ℝ) :
    IsWeakUpperGradient p μ (fun x ↦ c * u x) (fun x ↦ ‖c‖ₑ * g x) :=
  hu.const_smul c

/-- Subadditivity of weak upper gradients under addition of functions (`0 < p`). -/
theorem IsWeakUpperGradient.add {p : ℝ} (hp : 0 < p) {μ : Measure X} {u₁ u₂ : X → ℝ}
    {g₁ g₂ : X → ℝ≥0∞} (hu₁ : IsWeakUpperGradient p μ u₁ g₁)
    (hu₂ : IsWeakUpperGradient p μ u₂ g₂) :
    IsWeakUpperGradient p μ (u₁ + u₂) (g₁ + g₂) := by
  rw [isWeakUpperGradient_iff] at hu₁ hu₂ ⊢
  rw [← nonpos_iff_eq_zero]
  refine (curveModulus_mono (Γ₂ :=
      {γ : ℝ → X | AbsolutelyContinuousOnInterval γ 0 1 ∧
          ∫⁻ t in Ioc (0 : ℝ) 1, g₁ (γ t) * TauCeti.metricDerivative γ t <
            edist (u₁ (γ 0)) (u₁ (γ 1))} ∪
        {γ : ℝ → X | AbsolutelyContinuousOnInterval γ 0 1 ∧
          ∫⁻ t in Ioc (0 : ℝ) 1, g₂ (γ t) * TauCeti.metricDerivative γ t <
            edist (u₂ (γ 0)) (u₂ (γ 1))}) fun γ hγ ↦ ?_).trans
    (curveModulus_eq_zero_union hp hu₁ hu₂).le
  have htri : edist ((u₁ + u₂) (γ 0)) ((u₁ + u₂) (γ 1)) ≤
      edist (u₁ (γ 0)) (u₁ (γ 1)) + edist (u₂ (γ 0)) (u₂ (γ 1)) := by
    simp only [Pi.add_apply, eDist_eq_eNorm_sub]
    calc ‖u₁ (γ 0) + u₂ (γ 0) - (u₁ (γ 1) + u₂ (γ 1))‖ₑ
        = ‖(u₁ (γ 0) - u₁ (γ 1)) + (u₂ (γ 0) - u₂ (γ 1))‖ₑ := by ring_nf
      _ ≤ ‖u₁ (γ 0) - u₁ (γ 1)‖ₑ + ‖u₂ (γ 0) - u₂ (γ 1)‖ₑ := eNorm_add_le _ _
  have hsuper : (∫⁻ t in Ioc (0 : ℝ) 1, g₁ (γ t) * TauCeti.metricDerivative γ t) +
      ∫⁻ t in Ioc (0 : ℝ) 1, g₂ (γ t) * TauCeti.metricDerivative γ t ≤
        ∫⁻ t in Ioc (0 : ℝ) 1, (g₁ + g₂) (γ t) * TauCeti.metricDerivative γ t := by
    refine (le_lintegral_add _ _).trans_eq <| lintegral_congr fun t ↦ ?_
    simp [Pi.add_apply, add_mul]
  have hsum_lt := hsuper.trans_lt (hγ.2.trans_le htri)
  by_contra hnot
  simp only [mem_union, mem_ofPred_eq, hγ.1, true_and, not_or, not_lt] at hnot
  exact hsum_lt.not_ge (add_le_add hnot.1 hnot.2)

/-- Subtraction closure of weak upper gradients (`0 < p`). -/
theorem IsWeakUpperGradient.sub {p : ℝ} (hp : 0 < p) {μ : Measure X} {u₁ u₂ : X → ℝ}
    {g₁ g₂ : X → ℝ≥0∞} (hu₁ : IsWeakUpperGradient p μ u₁ g₁)
    (hu₂ : IsWeakUpperGradient p μ u₂ g₂) : IsWeakUpperGradient p μ (u₁ - u₂) (g₁ + g₂) := by
  rw [sub_eq_add_neg]; exact hu₁.add hp hu₂.neg

end WeakUpperGradient

section WeakUpperGradientMetricSpace

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- The descending slope `TauCeti.descendingSlope` of a locally Lipschitz real-valued function on a
metric space is a `p`-weak upper gradient for every `0 < p` and every measure `μ`. -/
theorem _root_.LocallyLipschitz.isWeakUpperGradient_descendingSlope {p : ℝ} (hp : 0 < p)
    (μ : Measure X) {u : X → ℝ} (hu : LocallyLipschitz u) :
    IsWeakUpperGradient p μ u (TauCeti.descendingSlope fun x ↦ (u x : EReal)) :=
  hu.isStrongUpperGradient_descendingSlope.isWeakUpperGradient hp μ

end WeakUpperGradientMetricSpace

section WeakUpperGradientBorel

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Almost-everywhere invariance of weak upper gradients.** On a Borel pseudometric space, if `g₁`
is a `p`-weak upper gradient of `u` (`0 < p`) and `g₁ =ᵐ[μ] g₂`, then `g₂` is also a `p`-weak upper
gradient of `u`. -/
theorem IsWeakUpperGradient.congr_ae {p : ℝ} (hp : 0 < p) {μ : Measure X} {u : X → ℝ}
    {g₁ g₂ : X → ℝ≥0∞} (hu : IsWeakUpperGradient p μ u g₁) (hg : g₁ =ᵐ[μ] g₂) :
    IsWeakUpperGradient p μ u g₂ := by
  let E : Set X := toMeasurable μ {x | g₁ x ≠ g₂ x}
  have hE_meas : MeasurableSet E := measurableSet_toMeasurable μ _
  have hE_null : μ E = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hg
  have hmodE := curveModulus_pos_lintegral_indicator_eq_zero (p := p) hp hE_meas hE_null
  rw [isWeakUpperGradient_iff] at hu ⊢
  rw [← nonpos_iff_eq_zero]
  refine (curveModulus_mono (Γ₂ :=
      {γ : ℝ → X | AbsolutelyContinuousOnInterval γ 0 1 ∧
          ∫⁻ t in Ioc (0 : ℝ) 1, g₁ (γ t) * TauCeti.metricDerivative γ t <
            edist (u (γ 0)) (u (γ 1))} ∪
        {γ : ℝ → X |
          0 < ∫⁻ t in Ioc (0 : ℝ) 1, E.indicator 1 (γ t) * TauCeti.metricDerivative γ t})
      fun γ hγ ↦ ?_).trans (curveModulus_eq_zero_union hp hu hmodE).le
  rcases eq_or_ne
      (∫⁻ t in Ioc (0 : ℝ) 1, E.indicator 1 (γ t) * TauCeti.metricDerivative γ t) 0 with
      hzero | hne
  · refine Or.inl ⟨hγ.1, ?_⟩
    have hae_ind : AEMeasurable
        (fun t ↦ E.indicator (1 : X → ℝ≥0∞) (γ t) * TauCeti.metricDerivative γ t)
        (volume.restrict (Ioc (0 : ℝ) 1)) := by
      have hmd_ae :
          AEMeasurable (TauCeti.metricDerivative γ) (volume.restrict (Ioc (0 : ℝ) 1)) := by
        simpa [uIoc_of_le (zero_le_one' ℝ)] using hγ.1.aemeasurable_metricDerivative
      exact ((measurable_const.indicator hE_meas).comp_aemeasurable
        hγ.1.aemeasurable_restrict_Ioc).mul hmd_ae
    have hae_zero := (lintegral_eq_zero_iff' hae_ind).1 hzero
    have hcongr : ∫⁻ t in Ioc (0 : ℝ) 1, g₁ (γ t) * TauCeti.metricDerivative γ t =
        ∫⁻ t in Ioc (0 : ℝ) 1, g₂ (γ t) * TauCeti.metricDerivative γ t := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae_zero] with t ht
      by_cases hm : TauCeti.metricDerivative γ t = 0
      · simp [hm]
      · have hnotE : γ t ∉ E := fun hmem ↦ by simp [hmem, hm] at ht
        have heq : g₁ (γ t) = g₂ (γ t) := by
          by_contra hne'
          exact hnotE (subset_toMeasurable μ {x | g₁ x ≠ g₂ x} hne')
        rw [heq]
    exact hcongr.trans_lt hγ.2
  · exact Or.inr (pos_iff_ne_zero.2 hne)

/-- Equivalence form of `μ`-almost-everywhere invariance of `IsWeakUpperGradient` (`0 < p`). -/
theorem isWeakUpperGradient_congr_ae {p : ℝ} (hp : 0 < p) {μ : Measure X} {u : X → ℝ}
    {g₁ g₂ : X → ℝ≥0∞} (hg : g₁ =ᵐ[μ] g₂) :
    IsWeakUpperGradient p μ u g₁ ↔ IsWeakUpperGradient p μ u g₂ :=
  ⟨fun h ↦ h.congr_ae hp hg, fun h ↦ h.congr_ae hp hg.symm⟩

end WeakUpperGradientBorel

section RealExamples

/-- The indicator `(Set.Ioc 0 1).indicator 1` is an admissible modulus density for the unit
segment `{id}` on `ℝ`. -/
theorem isAdmissibleModulusDensity_indicator_Ioc_id_real :
    IsAdmissibleModulusDensity {(id : ℝ → ℝ)} ((Ioc (0 : ℝ) 1).indicator 1) := by
  refine ⟨measurable_const.indicator measurableSet_Ioc, fun γ hγ ↦ ?_⟩
  rw [mem_singleton_iff.1 hγ]
  simp only [id_eq, TauCeti.metricDerivative_id_real, mul_one]
  rw [setLIntegral_congr_fun measurableSet_Ioc
    (fun t ht ↦ indicator_of_mem ht (1 : ℝ → ℝ≥0∞))]
  simp [Real.volume_Ioc]

/-- The zero density is not admissible for the unit segment `{id}` on `ℝ`. -/
theorem not_isAdmissibleModulusDensity_zero_id_real :
    ¬ IsAdmissibleModulusDensity {(id : ℝ → ℝ)} 0 := by
  intro h
  have hbad := h.one_le_lintegral (mem_singleton (id : ℝ → ℝ))
  simp at hbad

/-- Non-vacuity and non-tautology witness for `IsAdmissibleModulusDensity` on `ℝ`. -/
theorem exists_admissible_and_nonadmissible_density_real :
    (∃ ρ : ℝ → ℝ≥0∞, IsAdmissibleModulusDensity {(id : ℝ → ℝ)} ρ) ∧
      ∃ ρ : ℝ → ℝ≥0∞, ¬ IsAdmissibleModulusDensity {(id : ℝ → ℝ)} ρ :=
  ⟨⟨(Ioc (0 : ℝ) 1).indicator 1, isAdmissibleModulusDensity_indicator_Ioc_id_real⟩,
    ⟨0, not_isAdmissibleModulusDensity_zero_id_real⟩⟩

/-- **Exact `p`-modulus of the unit interval segment on `ℝ`.** For every `1 ≤ p`, the `p`-modulus
of `{id}` with respect to Lebesgue measure on `ℝ` equals `1`. -/
theorem curveModulus_singleton_id_real {p : ℝ} (hp : 1 ≤ p) :
    curveModulus p (volume : Measure ℝ) {(id : ℝ → ℝ)} = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hvol : (volume : Measure ℝ) (Ioc (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Ioc]; norm_num
  refine le_antisymm ?_ (le_curveModulus_iff.2 fun ρ hρ ↦ ?_)
  · refine (curveModulus_le_lintegral isAdmissibleModulusDensity_indicator_Ioc_id_real).trans ?_
    have hind : (fun x : ℝ ↦ ((Ioc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) x) ^ p) =
        (Ioc (0 : ℝ) 1).indicator 1 := by
      ext x
      by_cases hx : x ∈ Ioc (0 : ℝ) 1 <;> simp [hx, ENNReal.zero_rpow_of_pos hp0]
    rw [hind, lintegral_indicator_one measurableSet_Ioc, hvol]
  · have h1 : 1 ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ρ t := by
      simpa using hρ.one_le_lintegral (mem_singleton (id : ℝ → ℝ))
    rcases hp.eq_or_lt with rfl | hp_lt
    · simpa [ENNReal.rpow_one] using h1.trans (setLIntegral_le_lintegral (Ioc (0 : ℝ) 1) ρ)
    · have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp_lt
      have hmul := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc (0 : ℝ) 1)) hpq
        hρ.1.aemeasurable aemeasurable_one
      have hq1 : (∫⁻ _t in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) ^ p.conjExponent) ^
          (1 / p.conjExponent) = 1 := by simp [hvol]
      have hlp : 1 ≤ (∫⁻ t in Ioc (0 : ℝ) 1, ρ t ^ p) ^ (1 / p) := by
        calc (1 : ℝ≥0∞) ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ρ t := h1
          _ = ∫⁻ t in Ioc (0 : ℝ) 1, ρ t * 1 := by simp
          _ ≤ (∫⁻ t in Ioc (0 : ℝ) 1, ρ t ^ p) ^ (1 / p) *
                (∫⁻ _t in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) ^ p.conjExponent) ^ (1 / p.conjExponent) := hmul
          _ = (∫⁻ t in Ioc (0 : ℝ) 1, ρ t ^ p) ^ (1 / p) := by rw [hq1, mul_one]
      have hlp' : 1 ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ρ t ^ p := by
        calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) ^ p := (ENNReal.one_rpow p).symm
          _ ≤ ((∫⁻ t in Ioc (0 : ℝ) 1, ρ t ^ p) ^ (1 / p)) ^ p :=
              ENNReal.rpow_le_rpow hlp hp0.le
          _ = ∫⁻ t in Ioc (0 : ℝ) 1, ρ t ^ p := by
              rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      exact hlp'.trans (setLIntegral_le_lintegral (Ioc (0 : ℝ) 1) fun x ↦ ρ x ^ p)

/-- Positive witness on `ℝ`: the constant `1` is a `p`-weak upper gradient of `id : ℝ → ℝ` with
respect to Lebesgue measure for every `0 < p`. -/
theorem isWeakUpperGradient_id_one_real {p : ℝ} (hp : 0 < p) :
    IsWeakUpperGradient p (volume : Measure ℝ) id 1 := by
  simpa [Pi.one_def] using LipschitzWith.id.isWeakUpperGradient_const hp (volume : Measure ℝ)

/-- Negative witness on `ℝ`: the zero function is *not* a `p`-weak upper gradient of `id : ℝ → ℝ`
with respect to Lebesgue measure for any `1 ≤ p`. -/
theorem not_isWeakUpperGradient_id_zero_real {p : ℝ} (hp : 1 ≤ p) :
    ¬ IsWeakUpperGradient p (volume : Measure ℝ) id 0 := by
  intro h
  rw [isWeakUpperGradient_iff] at h
  have hsub : {(id : ℝ → ℝ)} ⊆
      {γ : ℝ → ℝ | AbsolutelyContinuousOnInterval γ 0 1 ∧
        ∫⁻ t in Ioc (0 : ℝ) 1, (0 : ℝ → ℝ≥0∞) (γ t) * TauCeti.metricDerivative γ t <
          edist (id (γ 0)) (id (γ 1))} := by
    intro γ hγ
    rw [mem_singleton_iff.1 hγ]
    refine ⟨LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩
    simp [edist_dist]
  have hle : (1 : ℝ≥0∞) ≤ 0 := by
    calc (1 : ℝ≥0∞) = curveModulus p (volume : Measure ℝ) {(id : ℝ → ℝ)} :=
          (curveModulus_singleton_id_real hp).symm
      _ ≤ curveModulus p (volume : Measure ℝ) _ := curveModulus_mono hsub
      _ = 0 := h
  exact one_ne_zero (nonpos_iff_eq_zero.1 hle)

/-- Combined `[Nontrivial]` positive and negative witnesses for `IsWeakUpperGradient` on `ℝ`
(`1 ≤ p`). -/
theorem exists_weakUpperGradient_and_nonWeakUpperGradient_real {p : ℝ} (hp : 1 ≤ p) :
    (∃ g : ℝ → ℝ≥0∞, IsWeakUpperGradient p (volume : Measure ℝ) id g) ∧
      ∃ g : ℝ → ℝ≥0∞, ¬ IsWeakUpperGradient p (volume : Measure ℝ) id g :=
  ⟨⟨1, isWeakUpperGradient_id_one_real (zero_lt_one.trans_le hp)⟩,
    ⟨0, not_isWeakUpperGradient_id_zero_real hp⟩⟩

end RealExamples

end MeasureTheory

end

end
