module

public import PaperLib.Analysis.BoundedVariation.TwoValued.Structure
public import PaperLib.Analysis.Sobolev.OneDimensionalExtension.LocalSpace

import PaperLib.Analysis.BoundedVariation.Helly.Selection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.BoundedVariation.OneDimensional.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# First-Order Modica--Mortola Estimate and Compactness

This module formalizes the first-order one-dimensional Modica--Mortola lower bound and
compactness theorem for the Cahn--Hilliard / Allen--Cahn energy on a bounded open interval
`(a, b) ⊂ ℝ`:

`G_ε^{0,1}[W; u] = ∫ x in (a, b), (1 / ε) * W (u x) + ε * (u' x)^2`.

## Main declarations

* `TwoValuedBV.IsDoubleWellOn`, `TwoValuedBV.HasTailLowerBound`: canonical `Prop` predicates for a
  continuous nonnegative double-well potential vanishing precisely at `{-1, 1}` and its tail
  lower bound `δ₀ ≤ W t` for `R ≤ |t|` (`R > 1`, `δ₀ > 0`).
* `TwoValuedBV.truncDoubleWell`, `TwoValuedBV.modicaMortolaPhi`, `TwoValuedBV.modicaMortolaConst`:
  the truncated potential `min (W s) 1`, the truncated antiderivative `Φ_W`, and the first-order
  transition cost `c_W^{0,1} = Φ_W(1)`.
* `TwoValuedBV.modicaMortolaEnergy`, `TwoValuedBV.modicaMortolaTransitionEnergy`:
  the `W^{1,2}(a, b)` Modica--Mortola energy and whole-line transition energy (stated over
  `OneDimensionalSobolev.MemWkpLoc 1 2`).
* `TwoValuedBV.hasDerivAt_modicaMortolaPhi`, `TwoValuedBV.contDiff_modicaMortolaPhi`,
  `TwoValuedBV.strictMono_modicaMortolaPhi`, `TwoValuedBV.abs_deriv_modicaMortolaPhi_le_two`,
  `TwoValuedBV.tendsto_modicaMortolaPhi_atTop`, `TwoValuedBV.tendsto_modicaMortolaPhi_atBot`,
  `TwoValuedBV.modicaMortolaHomeomorph`, `TwoValuedBV.modicaMortolaConst_pos`,
  `TwoValuedBV.modicaMortolaConst_le_energy_of_w1p`,
  `TwoValuedBV.modicaMortolaConst_le_integral_of_hasWeakLineDerivOn`,
  `TwoValuedBV.modicaMortolaConst_le_transition_energy`: `C¹` regularity, strict monotonicity,
  coercive homeomorphism property, strict positivity of `c_W^{0,1}`, and lower bound on `(-1, 1)`
  transition energies.
* `TwoValuedBV.exists_subseq_tendsto_ae_memTwoValuedBV_of_modicaMortola`: first-order
  Modica--Mortola
  compactness extracting a subsequence converging almost everywhere and in measure on `(a, b)` to
  a two-valued BV function `u₀ ∈ BV((a, b); {-1, 1})`.
* `TwoValuedBV.quarticDoubleWell`, `TwoValuedBV.modicaMortolaConst_quarticDoubleWell`,
  `TwoValuedBV.linearTransition`, `TwoValuedBV.memWkpLoc_linearTransition`,
  `TwoValuedBV.quarticTransitionSeq`: active positive witnesses with `c_W^{0,1} = 8 / 3` and a
  non-constant bounded-energy family on `(-1, 1)`.
* `TwoValuedBV.zeroPlateauWell`, `TwoValuedBV.decayingDoubleWell`,
  `TwoValuedBV.exists_const_bounded_energy_no_tendsto_ae_decayingDoubleWell`: negative sharpness
  witnesses showing necessity of the `{-1, 1}` zero-set hypothesis and the tail lower bound.
-/

public section

noncomputable section

open Set Filter Topology MeasureTheory TopologicalSpace intervalIntegral OneDimensionalSobolev
  TauCeti
open scoped ENNReal NNReal ContDiff Distributions

namespace TwoValuedBV

/-! ### 1. Double-well potentials, truncation, and Modica--Mortola energies -/

section Definitions

/-- Predicate asserting that `W : ℝ → ℝ` is a continuous nonnegative double-well potential with
zero locus `{-1, 1}`. -/
def IsDoubleWellOn (W : ℝ → ℝ) : Prop :=
  Continuous W ∧ (∀ t, 0 ≤ W t) ∧ (∀ t, W t = 0 ↔ t = -1 ∨ t = 1)

/-- Characterization of `IsDoubleWellOn`. -/
@[simp, grind =]
theorem isDoubleWellOn_iff (W : ℝ → ℝ) :
    IsDoubleWellOn W ↔
      Continuous W ∧ (∀ t, 0 ≤ W t) ∧ (∀ t, W t = 0 ↔ t = -1 ∨ t = 1) := by rfl

/-- A double-well potential is continuous. -/
theorem IsDoubleWellOn.continuous {W : ℝ → ℝ} (hW : IsDoubleWellOn W) : Continuous W := hW.1

/-- A double-well potential is nonnegative everywhere on `ℝ`. -/
theorem IsDoubleWellOn.nonneg {W : ℝ → ℝ} (hW : IsDoubleWellOn W) (t : ℝ) : 0 ≤ W t := hW.2.1 t

/-- A double-well potential vanishes precisely at `-1` and `1`. -/
theorem IsDoubleWellOn.eq_zero_iff {W : ℝ → ℝ} (hW : IsDoubleWellOn W) (t : ℝ) :
    W t = 0 ↔ t = -1 ∨ t = 1 := hW.2.2 t

/-- A double-well potential is strictly positive away from `{-1, 1}`. -/
theorem IsDoubleWellOn.pos_of_ne {W : ℝ → ℝ} (hW : IsDoubleWellOn W) {t : ℝ}
    (ht1 : t ≠ -1) (ht2 : t ≠ 1) : 0 < W t :=
  lt_of_le_of_ne (hW.nonneg t) fun h ↦ ((hW.eq_zero_iff t).mp h.symm).elim ht1 ht2

/-- Tail lower-bound predicate for `W : ℝ → ℝ`: there exist `R > 1` and `δ₀ > 0` such that
`δ₀ ≤ W t` whenever `R ≤ |t|`. -/
def HasTailLowerBound (W : ℝ → ℝ) : Prop :=
  ∃ R > (1 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ t, R ≤ |t| → δ₀ ≤ W t

/-- Characterization of `HasTailLowerBound`. -/
@[simp, grind =]
theorem hasTailLowerBound_iff (W : ℝ → ℝ) :
    HasTailLowerBound W ↔
      ∃ R > (1 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ t, R ≤ |t| → δ₀ ≤ W t := by rfl

/-- The truncated double-well potential `s ↦ min (W s) 1`. -/
def truncDoubleWell (W : ℝ → ℝ) (s : ℝ) : ℝ := min (W s) 1

/-- Unfolding identity for `truncDoubleWell`. -/
theorem truncDoubleWell_def (W : ℝ → ℝ) (s : ℝ) : truncDoubleWell W s = min (W s) 1 := by rfl

/-- Evaluation of `truncDoubleWell`. -/
@[simp, grind =]
theorem truncDoubleWell_apply (W : ℝ → ℝ) (s : ℝ) : truncDoubleWell W s = min (W s) 1 := by rfl

/-- When `W s ≥ 0`, `truncDoubleWell W s ≥ 0`. -/
theorem truncDoubleWell_nonneg {W : ℝ → ℝ} (hW : ∀ t, 0 ≤ W t) (s : ℝ) :
    0 ≤ truncDoubleWell W s := le_min (hW s) zero_le_one

/-- Continuity of `truncDoubleWell W` from continuity of `W`. -/
theorem continuous_truncDoubleWell {W : ℝ → ℝ} (hW : Continuous W) :
    Continuous (truncDoubleWell W) := hW.min continuous_const

/-- The truncated Modica--Mortola antiderivative
`Φ_W(t) = ∫ s in (-1)..t, 2 * √(truncDoubleWell W s)`. -/
def modicaMortolaPhi (W : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (-1 : ℝ)..t, 2 * Real.sqrt (truncDoubleWell W s)

/-- Unfolding identity for `modicaMortolaPhi`. -/
theorem modicaMortolaPhi_def (W : ℝ → ℝ) (t : ℝ) :
    modicaMortolaPhi W t = ∫ s in (-1 : ℝ)..t, 2 * Real.sqrt (truncDoubleWell W s) := by rfl

/-- `modicaMortolaPhi W (-1) = 0`. -/
@[simp, grind =]
theorem modicaMortolaPhi_neg_one (W : ℝ → ℝ) : modicaMortolaPhi W (-1) = 0 := by
  rw [modicaMortolaPhi_def, intervalIntegral.integral_same]

/-- The first-order Modica--Mortola transition constant `c_W^{0,1} = Φ_W(1)`. -/
def modicaMortolaConst (W : ℝ → ℝ) : ℝ := modicaMortolaPhi W 1

/-- Unfolding identity for `modicaMortolaConst`. -/
theorem modicaMortolaConst_def (W : ℝ → ℝ) : modicaMortolaConst W = modicaMortolaPhi W 1 := by rfl

/-- The first-order Modica--Mortola energy on `(a, b)` for `u ∈ W^{1,2}(a, b)`:
`G_ε^{0,1}[W; u] = ∫ x in Ioo a b, (1 / ε) * W (u x) + ε * (u' x)^2`. -/
def modicaMortolaEnergy (ε : ℝ) (W : ℝ → ℝ) (a b : ℝ)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) : ℝ :=
  ∫ x in Ioo a b, (1 / ε) * W (W1p.value u x) + ε * (W1p.gradient u x) ^ 2

/-- Unfolding identity for `modicaMortolaEnergy`. -/
theorem modicaMortolaEnergy_def (ε : ℝ) (W : ℝ → ℝ) (a b : ℝ)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    modicaMortolaEnergy ε W a b u =
      ∫ x in Ioo a b, (1 / ε) * W (W1p.value u x) + ε * (W1p.gradient u x) ^ 2 := by rfl

/-- Integrability of the Modica--Mortola integrand on `(a, b)` whenever `W` is continuous. -/
theorem integrableOn_modicaMortolaEnergy (ε : ℝ) {W : ℝ → ℝ} (hW : Continuous W)
    (a b : ℝ) (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    IntegrableOn (fun x ↦ (1 / ε) * W (W1p.value u x) + ε * (W1p.gradient u x) ^ 2)
      (Ioo a b) volume := by
  rcases le_or_gt b a with hba | hab
  · have hzero : volume.restrict (Ioo a b) = 0 :=
      Measure.restrict_eq_zero.mpr (by rw [Ioo_eq_empty_of_le hba, measure_empty])
    exact integrable_zero_measure.mono_measure (le_of_eq hzero)
  · have hu_rep := W1p.value_ae_eq_intervalRepresentativeL hab u
    have hcont_rep : Continuous fun t ↦
        W (W1p.intervalRepresentativeL hab u (projIcc a b hab.le t)) :=
      hW.comp ((W1p.intervalRepresentativeL hab u).continuous.comp continuous_projIcc)
    have hW_int : IntegrableOn (fun x ↦ W (W1p.value u x)) (Ioo a b) volume :=
      (hcont_rep.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun_ae
        (hu_rep.mono fun _ hx ↦ by dsimp only; rw [hx])
    have hg_sq_int : IntegrableOn (fun x ↦ (W1p.gradient u x) ^ 2) (Ioo a b) volume := by
      have hg2 : MemLp (W1p.gradient u) 2 (volume.restrict (Ioo a b)) := by
        simpa only [Opens.coe_mk] using Lp.memLp (W1p.gradient u)
      rw [IntegrableOn]
      simpa only [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm hg2.aestronglyMeasurable).mp hg2
    exact (hW_int.const_mul (1 / ε)).add (hg_sq_int.const_mul ε)

/-- Nonnegativity of `modicaMortolaEnergy` when `0 ≤ ε` and `0 ≤ W`. -/
theorem modicaMortolaEnergy_nonneg {ε : ℝ} (hε : 0 ≤ ε) {W : ℝ → ℝ} (hW : ∀ t, 0 ≤ W t)
    (a b : ℝ) (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    0 ≤ modicaMortolaEnergy ε W a b u := by
  rw [modicaMortolaEnergy_def]
  exact setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
    add_nonneg (mul_nonneg (one_div_nonneg.mpr hε) (hW _)) (mul_nonneg hε (sq_nonneg _))

/-- Whole-line transition energy `∫ x : ℝ, W (f x) + (deriv f x)^2` for functions `f : ℝ → ℝ`.
Intended for continuous `W^{1,2}_{loc}(ℝ)` transitions `f` (whose classical `deriv f` agrees a.e.
with the weak derivative). -/
def modicaMortolaTransitionEnergy (W f : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, W (f x) + (deriv f x) ^ 2

/-- Unfolding identity for `modicaMortolaTransitionEnergy`. -/
theorem modicaMortolaTransitionEnergy_def (W f : ℝ → ℝ) :
    modicaMortolaTransitionEnergy W f = ∫ x : ℝ, W (f x) + (deriv f x) ^ 2 := by rfl

/-- Nonnegativity of `modicaMortolaTransitionEnergy` when `0 ≤ W`. -/
theorem modicaMortolaTransitionEnergy_nonneg {W : ℝ → ℝ} (hW : ∀ t, 0 ≤ W t) (f : ℝ → ℝ) :
    0 ≤ modicaMortolaTransitionEnergy W f :=
  integral_nonneg fun x ↦ add_nonneg (hW (f x)) (sq_nonneg _)

end Definitions

/-! ### 2. Properties of `Φ_W` and positive transition cost -/

section PhiProperties

/-- `modicaMortolaPhi W` has derivative `2 * √(truncDoubleWell W t)` everywhere on `ℝ` when `W`
is continuous. -/
theorem hasDerivAt_modicaMortolaPhi {W : ℝ → ℝ} (hW : Continuous W) (t : ℝ) :
    HasDerivAt (modicaMortolaPhi W) (2 * Real.sqrt (truncDoubleWell W t)) t := by
  have hcont : Continuous fun s ↦ 2 * Real.sqrt (truncDoubleWell W s) :=
    continuous_const.mul (continuous_truncDoubleWell hW).sqrt
  exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable (-1) t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (modicaMortolaPhi_def W s).symm)

/-- Exact classical derivative formula for `modicaMortolaPhi W` when `W` is continuous. -/
theorem deriv_modicaMortolaPhi {W : ℝ → ℝ} (hW : Continuous W) (t : ℝ) :
    deriv (modicaMortolaPhi W) t = 2 * Real.sqrt (truncDoubleWell W t) :=
  (hasDerivAt_modicaMortolaPhi hW t).deriv

/-- `modicaMortolaPhi W` belongs to `C¹(ℝ)` whenever `W` is continuous. -/
theorem contDiff_modicaMortolaPhi {W : ℝ → ℝ} (hW : Continuous W) :
    ContDiff ℝ 1 (modicaMortolaPhi W) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_modicaMortolaPhi hW t).differentiableAt,
    ?_⟩
  rw [show deriv (modicaMortolaPhi W) = fun t ↦ 2 * Real.sqrt (truncDoubleWell W t) from
    funext (deriv_modicaMortolaPhi hW)]
  exact continuous_const.mul (continuous_truncDoubleWell hW).sqrt

/-- Continuity of `modicaMortolaPhi W` when `W` is continuous. -/
theorem continuous_modicaMortolaPhi {W : ℝ → ℝ} (hW : Continuous W) :
    Continuous (modicaMortolaPhi W) := (contDiff_modicaMortolaPhi hW).continuous

/-- Uniform derivative bound `|deriv (modicaMortolaPhi W) t| ≤ 2` when `W` is continuous. -/
theorem abs_deriv_modicaMortolaPhi_le_two {W : ℝ → ℝ} (hW : Continuous W) (t : ℝ) :
    |deriv (modicaMortolaPhi W) t| ≤ 2 := by
  rw [deriv_modicaMortolaPhi hW]
  have h1 : 0 ≤ 2 * Real.sqrt (truncDoubleWell W t) := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  have h2 : 2 * Real.sqrt (truncDoubleWell W t) ≤ 2 := by
    rw [truncDoubleWell_apply]
    linarith [Real.sqrt_le_one.mpr (min_le_right (W t) 1)]
  exact abs_le.mpr ⟨by linarith, h2⟩

/-- `modicaMortolaPhi W` is globally `2`-Lipschitz whenever `W` is continuous. -/
theorem lipschitzWith_two_modicaMortolaPhi {W : ℝ → ℝ} (hW : Continuous W) :
    LipschitzWith 2 (modicaMortolaPhi W) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    ((contDiff_modicaMortolaPhi hW).differentiable one_ne_zero) fun t ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  exact abs_deriv_modicaMortolaPhi_le_two hW t

private lemma modicaMortolaPhi_sub {W : ℝ → ℝ} (hW : Continuous W) (t₁ t₂ : ℝ) :
    modicaMortolaPhi W t₂ - modicaMortolaPhi W t₁ =
      ∫ s in t₁..t₂, 2 * Real.sqrt (truncDoubleWell W s) := by
  have hcont : Continuous fun s ↦ 2 * Real.sqrt (truncDoubleWell W s) :=
    continuous_const.mul (continuous_truncDoubleWell hW).sqrt
  rw [modicaMortolaPhi_def, modicaMortolaPhi_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-1) t₁) (hcont.intervalIntegrable t₁ t₂),
    add_sub_cancel_left]

/-- Strict monotonicity of `modicaMortolaPhi W` for any double-well potential `W`. -/
theorem strictMono_modicaMortolaPhi {W : ℝ → ℝ} (hW : IsDoubleWellOn W) :
    StrictMono (modicaMortolaPhi W) := by
  intro t₁ t₂ hlt
  have hcont : Continuous fun s ↦ 2 * Real.sqrt (truncDoubleWell W s) :=
    continuous_const.mul (continuous_truncDoubleWell hW.continuous).sqrt
  have hsub := modicaMortolaPhi_sub hW.continuous t₁ t₂
  suffices hpos : 0 < ∫ s in t₁..t₂, 2 * Real.sqrt (truncDoubleWell W s) by linarith
  have hex : (Ioo t₁ t₂ \ ({-1, 1} : Set ℝ)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact (isOpen_Ioo.measure_pos volume ⟨(t₁ + t₂) / 2, by linarith, by linarith⟩).ne'
      (measure_mono_null hemp ((Set.toFinite ({-1, 1} : Set ℝ)).measure_zero volume))
  obtain ⟨s₀, hs₀_mem, hs₀_not⟩ := hex
  have hs1 : s₀ ≠ -1 := fun h ↦ hs₀_not (by simp [h])
  have hs2 : s₀ ≠ 1 := fun h ↦ hs₀_not (by simp [h])
  have hs₀_pos : 0 < 2 * Real.sqrt (truncDoubleWell W s₀) :=
    mul_pos zero_lt_two (Real.sqrt_pos.mpr (lt_min (hW.pos_of_ne hs1 hs2) zero_lt_one))
  obtain ⟨δ, _, hδ_ball⟩ := (Metric.continuousAt_iff.mp hcont.continuousAt) _ hs₀_pos
  set α := max t₁ (s₀ - δ / 2)
  set β := min t₂ (s₀ + δ / 2)
  have hαβ : α < β := by
    simp only [α, β, lt_min_iff, max_lt_iff]
    exact ⟨⟨hlt, by linarith [hs₀_mem.2]⟩, ⟨by linarith [hs₀_mem.1], by linarith⟩⟩
  have hIoo_pos : ∀ x ∈ Ioo α β, 0 < 2 * Real.sqrt (truncDoubleWell W x) := fun x hx ↦ by
    have hdist : dist x s₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right t₁ (s₀ - δ / 2)).trans_lt hx.1],
        by linarith [hx.2.trans_le (min_le_right t₂ (s₀ + δ / 2))]⟩
    have hlt' := hδ_ball hdist
    rw [Real.dist_eq, abs_sub_lt_iff] at hlt'
    linarith
  exact (intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable α β)
    hIoo_pos hαβ).trans_le (intervalIntegral.integral_mono_interval (le_max_left _ _) hαβ.le
    (min_le_left _ _) (Eventually.of_forall fun _ ↦ mul_nonneg zero_le_two (Real.sqrt_nonneg _))
    (hcont.intervalIntegrable t₁ t₂))

/-- Monotonicity of `modicaMortolaPhi W` when `W` is continuous. -/
theorem monotone_modicaMortolaPhi {W : ℝ → ℝ} (hW : Continuous W) :
    Monotone (modicaMortolaPhi W) := fun t₁ t₂ hle ↦ by
  have hnn : 0 ≤ ∫ s in t₁..t₂, 2 * Real.sqrt (truncDoubleWell W s) :=
    intervalIntegral.integral_nonneg hle fun _ _ ↦ mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  linarith [modicaMortolaPhi_sub hW t₁ t₂]

/-- Under a tail lower bound, `modicaMortolaPhi W t → +∞` as `t → +∞`. -/
theorem tendsto_modicaMortolaPhi_atTop {W : ℝ → ℝ} (hW : Continuous W)
    (hW_tail : HasTailLowerBound W) :
    Tendsto (modicaMortolaPhi W) atTop atTop := by
  obtain ⟨R, _, δ₀, hδ₀, htail⟩ := hW_tail
  set c₀ : ℝ := 2 * Real.sqrt (min δ₀ 1)
  have hc₀_pos : 0 < c₀ := mul_pos zero_lt_two (Real.sqrt_pos.mpr (lt_min hδ₀ zero_lt_one))
  have hcont : Continuous fun s ↦ 2 * Real.sqrt (truncDoubleWell W s) :=
    continuous_const.mul (continuous_truncDoubleWell hW).sqrt
  rw [Filter.tendsto_atTop_atTop]
  refine fun b ↦ ⟨max R (R + (b - modicaMortolaPhi W R) / c₀), fun t ht ↦ ?_⟩
  have hge : c₀ * (t - R) ≤ ∫ s in R..t, 2 * Real.sqrt (truncDoubleWell W s) := by
    rw [← show ∫ _s in R..t, c₀ = c₀ * (t - R) by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]]
    refine intervalIntegral.integral_mono_on ((le_max_left _ _).trans ht) intervalIntegrable_const
      (hcont.intervalIntegrable R t) fun s hs ↦ mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (min_le_min (htail s (hs.1.trans (le_abs_self s))) le_rfl)) zero_le_two
  have hmul := mul_le_mul_of_nonneg_left (show (b - modicaMortolaPhi W R) / c₀ ≤ t - R by
    linarith [(le_max_right R (R + (b - modicaMortolaPhi W R) / c₀)).trans ht]) hc₀_pos.le
  rw [mul_div_cancel₀ _ hc₀_pos.ne'] at hmul
  linarith [modicaMortolaPhi_sub hW R t]

/-- Under a tail lower bound, `modicaMortolaPhi W t → -∞` as `t → -∞`. -/
theorem tendsto_modicaMortolaPhi_atBot {W : ℝ → ℝ} (hW : Continuous W)
    (hW_tail : HasTailLowerBound W) :
    Tendsto (modicaMortolaPhi W) atBot atBot := by
  obtain ⟨R, _, δ₀, hδ₀, htail⟩ := hW_tail
  set c₀ : ℝ := 2 * Real.sqrt (min δ₀ 1)
  have hc₀_pos : 0 < c₀ := mul_pos zero_lt_two (Real.sqrt_pos.mpr (lt_min hδ₀ zero_lt_one))
  have hcont : Continuous fun s ↦ 2 * Real.sqrt (truncDoubleWell W s) :=
    continuous_const.mul (continuous_truncDoubleWell hW).sqrt
  rw [Filter.tendsto_atBot_atBot]
  refine fun b ↦ ⟨min (-R) (-R - (modicaMortolaPhi W (-R) - b) / c₀), fun t ht ↦ ?_⟩
  have hge : c₀ * (-R - t) ≤ ∫ s in t..(-R), 2 * Real.sqrt (truncDoubleWell W s) := by
    rw [← show ∫ _s in t..(-R), c₀ = c₀ * (-R - t) by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]]
    refine intervalIntegral.integral_mono_on (ht.trans (min_le_left _ _)) intervalIntegrable_const
      (hcont.intervalIntegrable t (-R)) fun s hs ↦ mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (min_le_min
          (htail s ((by linarith [hs.2] : R ≤ -s).trans (neg_le_abs s))) le_rfl)) zero_le_two
  have hmul := mul_le_mul_of_nonneg_left (show (modicaMortolaPhi W (-R) - b) / c₀ ≤ -R - t by
    linarith [ht.trans (min_le_right (-R) (-R - (modicaMortolaPhi W (-R) - b) / c₀))]) hc₀_pos.le
  rw [mul_div_cancel₀ _ hc₀_pos.ne'] at hmul
  linarith [modicaMortolaPhi_sub hW t (-R)]

/-- Surjectivity of `modicaMortolaPhi W` onto `ℝ` under a tail lower bound. -/
theorem surjective_modicaMortolaPhi {W : ℝ → ℝ} (hW : Continuous W)
    (hW_tail : HasTailLowerBound W) :
    Function.Surjective (modicaMortolaPhi W) := fun y ↦ by
  obtain ⟨b, hb⟩ := ((tendsto_modicaMortolaPhi_atTop hW hW_tail).eventually_ge_atTop y).exists
  obtain ⟨a, ha⟩ := ((tendsto_modicaMortolaPhi_atBot hW hW_tail).eventually_le_atBot y).exists
  rcases le_total a b with hab | hba
  · obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab (continuous_modicaMortolaPhi hW).continuousOn
      ⟨ha, hb⟩
    exact ⟨x, hx⟩
  · exact ⟨b, le_antisymm ((monotone_modicaMortolaPhi hW hba).trans ha) hb⟩

/-- Order isomorphism and homeomorphism `Φ_W : ℝ ≃ₜ ℝ` for a double-well potential `W`
satisfying `HasTailLowerBound W`. -/
def modicaMortolaHomeomorph {W : ℝ → ℝ} (hW : IsDoubleWellOn W)
    (hW_tail : HasTailLowerBound W) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (modicaMortolaPhi W) (strictMono_modicaMortolaPhi hW)
    (surjective_modicaMortolaPhi hW.continuous hW_tail)).toHomeomorph

/-- Forward evaluation of `modicaMortolaHomeomorph`. -/
@[simp, grind =]
theorem modicaMortolaHomeomorph_apply {W : ℝ → ℝ} (hW : IsDoubleWellOn W)
    (hW_tail : HasTailLowerBound W) (t : ℝ) :
    modicaMortolaHomeomorph hW hW_tail t = modicaMortolaPhi W t := by
  rw [modicaMortolaHomeomorph, OrderIso.coe_toHomeomorph]; rfl

/-- Left-inverse identity for `(modicaMortolaHomeomorph hW hW_tail).symm` applied to
`modicaMortolaPhi W t`. -/
@[simp, grind =]
theorem modicaMortolaHomeomorph_symm_apply_phi {W : ℝ → ℝ} (hW : IsDoubleWellOn W)
    (hW_tail : HasTailLowerBound W) (t : ℝ) :
    (modicaMortolaHomeomorph hW hW_tail).symm (modicaMortolaPhi W t) = t := by
  rw [← modicaMortolaHomeomorph_apply hW hW_tail]
  exact (modicaMortolaHomeomorph hW hW_tail).symm_apply_apply t

/-- `(modicaMortolaHomeomorph hW hW_tail).symm 0 = -1`. -/
@[simp, grind =]
theorem modicaMortolaHomeomorph_symm_zero {W : ℝ → ℝ} (hW : IsDoubleWellOn W)
    (hW_tail : HasTailLowerBound W) :
    (modicaMortolaHomeomorph hW hW_tail).symm 0 = -1 := by
  rw [← modicaMortolaPhi_neg_one W]
  exact modicaMortolaHomeomorph_symm_apply_phi hW hW_tail (-1)

/-- `(modicaMortolaHomeomorph hW hW_tail).symm (modicaMortolaConst W) = 1`. -/
@[simp, grind =]
theorem modicaMortolaHomeomorph_symm_const {W : ℝ → ℝ} (hW : IsDoubleWellOn W)
    (hW_tail : HasTailLowerBound W) :
    (modicaMortolaHomeomorph hW hW_tail).symm (modicaMortolaConst W) = 1 := by
  rw [modicaMortolaConst_def]
  exact modicaMortolaHomeomorph_symm_apply_phi hW hW_tail 1

/-- Strict positivity of the first-order Modica--Mortola transition cost `c_W^{0,1} > 0`. -/
theorem modicaMortolaConst_pos {W : ℝ → ℝ} (hW : IsDoubleWellOn W) :
    0 < modicaMortolaConst W := by
  rw [modicaMortolaConst_def, ← modicaMortolaPhi_neg_one W]
  exact strictMono_modicaMortolaPhi hW (by norm_num : (-1 : ℝ) < 1)

private lemma two_mul_sqrt_mul_abs_le {A B ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) :
    2 * Real.sqrt A * |B| ≤ (1 / ε) * A + ε * B ^ 2 := by
  have hsq : 0 ≤ (Real.sqrt (A / ε) - Real.sqrt ε * |B|) ^ 2 := sq_nonneg _
  have h1 : Real.sqrt (A / ε) ^ 2 = A / ε := Real.sq_sqrt (div_nonneg hA hε.le)
  have h2 : (Real.sqrt ε * |B|) ^ 2 = ε * B ^ 2 := by rw [mul_pow, Real.sq_sqrt hε.le, sq_abs]
  have h3 : Real.sqrt (A / ε) * Real.sqrt ε = Real.sqrt A := by
    rw [← Real.sqrt_mul (div_nonneg hA hε.le), div_mul_cancel₀ _ hε.ne']
  rw [sub_sq, h1, h2] at hsq
  have h4 : Real.sqrt (A / ε) * (Real.sqrt ε * |B|) = Real.sqrt A * |B| := by
    rw [← mul_assoc, h3]
  linarith [hsq, h4, show (1 / ε) * A = A / ε by ring]

private lemma continuousRep_eq_const_of_ae_eq_Ioo {a b c d c₀ : ℝ} (hab : a < b)
    (w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (hcd : c < d) (hsub : Ioo c d ⊆ Ioo a b)
    (hae : W1p.value w =ᵐ[volume.restrict (Ioo c d)] fun _ ↦ c₀)
    {t : ℝ} (ht : t ∈ Icc c d) :
    W1p.intervalRepresentativeL hab w (projIcc a b hab.le t) = c₀ := by
  let uExt : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hab w (projIcc a b hab.le x)
  have h1 : (W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo c d)] uExt :=
    (W1p.value_ae_eq_intervalRepresentativeL hab w).filter_mono
      (MeasureTheory.ae_mono (Measure.restrict_mono hsub le_rfl))
  have hu_ae : uExt =ᵐ[volume.restrict (Ioo c d)] fun _ ↦ c₀ := h1.symm.trans hae
  rw [restrict_Ioo_eq_restrict_Icc] at hu_ae
  exact Measure.eqOn_Icc_of_ae_eq volume hcd.ne hu_ae
    ((W1p.intervalRepresentativeL hab w).continuous.comp continuous_projIcc).continuousOn
    continuousOn_const ht

/-- First-order Modica--Mortola lower bound on `W^{1,2}(-T - 1, T + 1)` transitions: any
`w ∈ W^{1,2}(-T - 1, T + 1)` equal almost everywhere to `-1` on `(-T - 1, -T)` and to `1` on
`(T, T + 1)` has energy at least `modicaMortolaConst W`. -/
theorem modicaMortolaConst_le_energy_of_w1p {W : ℝ → ℝ} (hW : IsDoubleWellOn W)
    {T : ℝ} (hT : 0 < T) (w : W1p volume ⟨Ioo (-T - 1) (T + 1), isOpen_Ioo⟩ 2)
    (hw_left : W1p.value w =ᵐ[volume.restrict (Ioo (-T - 1) (-T))] fun _ ↦ -1)
    (hw_right : W1p.value w =ᵐ[volume.restrict (Ioo T (T + 1))] fun _ ↦ 1) :
    modicaMortolaConst W ≤ modicaMortolaEnergy 1 W (-T - 1) (T + 1) w := by
  let a : ℝ := -T - 1
  let b : ℝ := T + 1
  have hab : a < b := by dsimp [a, b]; linarith
  let uExt : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hab w (projIcc a b hab.le x)
  have hu_left : uExt (-T) = -1 :=
    continuousRep_eq_const_of_ae_eq_Ioo hab w (by dsimp [a]; linarith)
      (Ioo_subset_Ioo_right (by dsimp [b]; linarith)) hw_left
      (right_mem_Icc.mpr (by dsimp [a]; linarith))
  have hu_right : uExt T = 1 :=
    continuousRep_eq_const_of_ae_eq_Ioo hab w (by dsimp [b]; linarith)
      (Ioo_subset_Ioo_left (by dsimp [a]; linarith)) hw_right
      (left_mem_Icc.mpr (by dsimp [b]; linarith))
  have hTT_sub : uIcc (-T) T ⊆ uIcc a b := by
    rw [uIcc_of_le (by linarith : -T ≤ T), uIcc_of_le hab.le]
    exact Icc_subset_Icc (by dsimp [a]; linarith) (by dsimp [b]; linarith)
  have hu_deriv : ∀ᵐ t, t ∈ uIoc (-T) T → HasDerivAt uExt (W1p.gradient w t) t := by
    filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hab w] with t ht ht_mem
    refine ht ?_
    rw [uIoc_of_le (by linarith : -T ≤ T)] at ht_mem
    rw [uIoc_of_le hab.le]
    exact Ioc_subset_Ioc (by dsimp [a]; linarith) (by dsimp [b]; linarith) ht_mem
  have hftc := ((W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab w).mono
    hTT_sub).integral_fderiv_apply_eq_sub hu_deriv (contDiff_modicaMortolaPhi hW.continuous)
  have hfd : ∀ t : ℝ, fderiv ℝ (modicaMortolaPhi W) (uExt t) (W1p.gradient w t) =
      2 * Real.sqrt (truncDoubleWell W (uExt t)) * W1p.gradient w t := fun t ↦ by
    rw [fderiv_eq_smul_deriv, smul_eq_mul, deriv_modicaMortolaPhi hW.continuous, mul_comm]
  rw [show (∫ t in (-T)..T, fderiv ℝ (modicaMortolaPhi W) (uExt t) (W1p.gradient w t)) =
      ∫ t in (-T)..T, 2 * Real.sqrt (truncDoubleWell W (uExt t)) * W1p.gradient w t from
    intervalIntegral.integral_congr fun t _ ↦ hfd t] at hftc
  change ∫ t in (-T)..T, 2 * Real.sqrt (truncDoubleWell W (uExt t)) * W1p.gradient w t =
    modicaMortolaPhi W (uExt T) - modicaMortolaPhi W (uExt (-T)) at hftc
  rw [hu_right, hu_left, modicaMortolaPhi_neg_one, sub_zero, ← modicaMortolaConst_def] at hftc
  have hint_prod : IntervalIntegrable
      (fun t ↦ 2 * Real.sqrt (truncDoubleWell W (uExt t)) * W1p.gradient w t) volume (-T) T := by
    have hcont_phi : Continuous fun t ↦ 2 * Real.sqrt (truncDoubleWell W (uExt t)) :=
      (continuous_const.mul (continuous_truncDoubleWell hW.continuous).sqrt).comp
        ((W1p.intervalRepresentativeL hab w).continuous.comp continuous_projIcc)
    have : IsFiniteMeasure
        (volume.restrict ((⟨Ioo (-T - 1) (T + 1), isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩
    have hgrad_int : IntegrableOn (W1p.gradient w) (Ioo a b) volume := by
      change Integrable (W1p.gradient w) (volume.restrict (Ioo (-T - 1) (T + 1)))
      simpa only [Opens.coe_mk] using (Lp.memLp (W1p.gradient w)).integrable Fact.out
    have hg_int : IntervalIntegrable (W1p.gradient w) volume (-T) T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr
        (hgrad_int.mono_set (Ioo_subset_Ioo (by dsimp [a]; linarith) (by dsimp [b]; linarith)))
    exact hg_int.continuousOn_mul hcont_phi.continuousOn
  have hint_abs : IntervalIntegrable
      (fun t ↦ 2 * Real.sqrt (truncDoubleWell W (uExt t)) * |W1p.gradient w t|) volume (-T) T := by
    convert hint_prod.abs using 1
    ext t; rw [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))]
  have hae := W1p.value_ae_eq_intervalRepresentativeL hab w
  have hE_uExt : IntegrableOn (fun x ↦ W (uExt x) + (W1p.gradient w x) ^ 2) (Ioo a b) volume :=
    (integrableOn_modicaMortolaEnergy 1 hW.continuous a b w).congr_fun_ae
      (hae.mono fun _ hx ↦ by dsimp only; simp only [one_div, inv_one, one_mul, hx, uExt])
  have hE_TT : IntervalIntegrable (fun x ↦ W (uExt x) + (W1p.gradient w x) ^ 2) volume (-T) T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr
      (hE_uExt.mono_set (Ioo_subset_Ioo (by dsimp [a]; linarith) (by dsimp [b]; linarith)))
  calc
    modicaMortolaConst W
        = ‖∫ t in (-T)..T, 2 * Real.sqrt (truncDoubleWell W (uExt t)) * W1p.gradient w t‖ := by
            rw [hftc, Real.norm_eq_abs, abs_of_pos (modicaMortolaConst_pos hW)]
    _ ≤ ∫ t in (-T)..T, ‖2 * Real.sqrt (truncDoubleWell W (uExt t)) * W1p.gradient w t‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ = ∫ t in (-T)..T, 2 * Real.sqrt (truncDoubleWell W (uExt t)) * |W1p.gradient w t| :=
          intervalIntegral.integral_congr fun t _ ↦ by
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))]
    _ ≤ ∫ t in (-T)..T, (W (uExt t) + (W1p.gradient w t) ^ 2) :=
          intervalIntegral.integral_mono_on (by linarith) hint_abs hE_TT fun t _ ↦ by
            have h1 := two_mul_sqrt_mul_abs_le (A := min (W (uExt t)) 1) (B := W1p.gradient w t)
              (le_min (hW.nonneg _) zero_le_one) zero_lt_one
            simp only [one_div, inv_one, one_mul] at h1
            rw [truncDoubleWell_apply]
            exact h1.trans (add_le_add (min_le_left _ _) le_rfl)
    _ = ∫ x in Ioo (-T) T, (W (uExt x) + (W1p.gradient w x) ^ 2) := by
          rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T), integral_Ioc_eq_integral_Ioo]
    _ ≤ ∫ x in Ioo a b, (W (uExt x) + (W1p.gradient w x) ^ 2) :=
          setIntegral_mono_set hE_uExt
            (Eventually.of_forall fun _ ↦ add_nonneg (hW.nonneg _) (sq_nonneg _))
            (Eventually.of_forall fun _ hx ↦
              Ioo_subset_Ioo (by dsimp [a]; linarith) (by dsimp [b]; linarith) hx)
    _ = modicaMortolaEnergy 1 W a b w := by
          rw [modicaMortolaEnergy_def]
          refine setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp ?_)
          filter_upwards [hae] with x hx
          simp only [one_div, inv_one, one_mul, hx, uExt]

/-- Whole-line weak-derivative lower bound: any `f : ℝ → ℝ` with weak derivative `f'` on `ℝ`
(`f, f' ∈ L²((-T - 1, T + 1))`), equal a.e. to `-1` on `(-∞, -T)` and to `1` on `(T, ∞)`,
satisfies `modicaMortolaConst W ≤ ∫ x : ℝ, W (f x) + (f' x)^2`. -/
theorem modicaMortolaConst_le_integral_of_hasWeakLineDerivOn {W : ℝ → ℝ} (hW : IsDoubleWellOn W)
    {T : ℝ} (hT : 0 < T) {f f' : ℝ → ℝ}
    (hf_deriv : HasWeakLineDerivOn volume ⊤ f f' 1)
    (hf_memLp : MemLp f 2 (volume.restrict (Ioo (-T - 1) (T + 1))))
    (hf'_memLp : MemLp f' 2 (volume.restrict (Ioo (-T - 1) (T + 1))))
    (hf_left : f =ᵐ[volume.restrict (Iio (-T))] fun _ ↦ -1)
    (hf_right : f =ᵐ[volume.restrict (Ioi T)] fun _ ↦ 1) :
    modicaMortolaConst W ≤ ∫ x : ℝ, W (f x) + (f' x) ^ 2 := by
  let a : ℝ := -T - 1
  let b : ℝ := T + 1
  have hw_deriv : HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f (fun x ↦ innerSL ℝ (f' x)) := by
    rw [hasWeakFDerivOn_iff]
    intro v
    have h1 : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f (fun x ↦ v * f' x) v := by
      simpa only [Pi.smul_def, smul_eq_mul, mul_one] using
        (hf_deriv.mono (Ω' := ⟨Ioo a b, isOpen_Ioo⟩) le_top).smul_direction v
    exact h1.congr_ae_deriv (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [innerSL_apply_apply, RCLike.inner_apply, conj_trivial])
  obtain ⟨w, hw_val, hw_grad⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hf_memLp
    ((innerSL ℝ).comp_memLp' hf'_memLp) hw_deriv
  simp only [Opens.coe_mk] at hw_val hw_grad
  have hw_grad' : (W1p.gradient w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f' := by
    filter_upwards [hw_grad] with x hx
    dsimp only [Function.comp_def] at hx
    have h1 := congrArg (InnerProductSpace.toDual ℝ ℝ) hx
    rw [(InnerProductSpace.toDual ℝ ℝ).apply_symm_apply] at h1
    exact innerSL_inj.mp h1
  have hw_left : W1p.value w =ᵐ[volume.restrict (Ioo a (-T))] fun _ ↦ -1 :=
    (hw_val.filter_mono (MeasureTheory.ae_mono (Measure.restrict_mono
      (Ioo_subset_Ioo_right (by dsimp [b]; linarith)) le_rfl))).trans
      (hf_left.filter_mono
        (MeasureTheory.ae_mono (Measure.restrict_mono Ioo_subset_Iio_self le_rfl)))
  have hw_right : W1p.value w =ᵐ[volume.restrict (Ioo T b)] fun _ ↦ 1 :=
    (hw_val.filter_mono (MeasureTheory.ae_mono (Measure.restrict_mono
      (Ioo_subset_Ioo_left (by dsimp [a]; linarith)) le_rfl))).trans
      (hf_right.filter_mono
        (MeasureTheory.ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)))
  have hlow := modicaMortolaConst_le_energy_of_w1p hW hT w hw_left hw_right
  have hf'_left : f' =ᵐ[volume.restrict (Iio (-T))] 0 := by
    have h0 : HasWeakLineDerivOn volume ⟨Iio (-T), isOpen_Iio⟩ f 0 1 :=
      (hasWeakLineDerivOn_const (-1 : ℝ)).congr_ae (by simpa using hf_left.symm)
    simpa only [Opens.coe_mk] using (hf_deriv.mono (Ω' := ⟨Iio (-T), isOpen_Iio⟩) le_top).ae_eq h0
  have hf'_right : f' =ᵐ[volume.restrict (Ioi T)] 0 := by
    have h0 : HasWeakLineDerivOn volume ⟨Ioi T, isOpen_Ioi⟩ f 0 1 :=
      (hasWeakLineDerivOn_const (1 : ℝ)).congr_ae (by simpa using hf_right.symm)
    simpa only [Opens.coe_mk] using (hf_deriv.mono (Ω' := ⟨Ioi T, isOpen_Ioi⟩) le_top).ae_eq h0
  have hzero_left : ∀ᵐ x ∂volume, x < -T → W (f x) + (f' x) ^ 2 = 0 := by
    change ∀ᵐ x ∂volume, x ∈ Iio (-T) → W (f x) + (f' x) ^ 2 = 0
    rw [← ae_restrict_iff' measurableSet_Iio]
    filter_upwards [hf_left, hf'_left] with x hfx hf'x
    simp [hfx, (hW.eq_zero_iff (-1)).mpr (Or.inl rfl), hf'x]
  have hzero_right : ∀ᵐ x ∂volume, T < x → W (f x) + (f' x) ^ 2 = 0 := by
    change ∀ᵐ x ∂volume, x ∈ Ioi T → W (f x) + (f' x) ^ 2 = 0
    rw [← ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hf_right, hf'_right] with x hfx hf'x
    simp [hfx, (hW.eq_zero_iff 1).mpr (Or.inr rfl), hf'x]
  have hzero_out : ∀ᵐ x ∂volume, x ∉ Ioo a b → W (f x) + (f' x) ^ 2 = 0 := by
    filter_upwards [hzero_left, hzero_right,
      compl_mem_ae_iff.mpr ((Set.toFinite ({-T, T} : Set ℝ)).measure_zero volume)]
      with x hl hr _ hx_not
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx_not
    rcases hx_not with hxa | hbx
    · exact hl (by dsimp [a] at hxa; linarith)
    · exact hr (by dsimp [b] at hbx; linarith)
  have heq_int : ∫ x : ℝ, W (f x) + (f' x) ^ 2 = ∫ x in Ioo a b, W (f x) + (f' x) ^ 2 := by
    have h_ind : (Ioo a b).indicator (fun x ↦ W (f x) + (f' x) ^ 2) =ᵐ[volume]
        fun x ↦ W (f x) + (f' x) ^ 2 := by
      filter_upwards [hzero_out] with x hx
      by_cases hmem : x ∈ Ioo a b
      · rw [indicator_of_mem hmem]
      · rw [indicator_of_notMem hmem, hx hmem]
    rw [← integral_congr_ae h_ind, MeasureTheory.integral_indicator measurableSet_Ioo]
  have heq_w : ∫ x in Ioo a b, W (f x) + (f' x) ^ 2 = modicaMortolaEnergy 1 W a b w := by
    rw [modicaMortolaEnergy_def]
    refine setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp ?_)
    filter_upwards [hw_val, hw_grad'] with x hxv hxg
    simp only [one_div, inv_one, one_mul, hxv, hxg]
  linarith

private lemma ac_and_deriv_of_continuous_memWkpLoc {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_loc : MemWkpLoc 1 2 f) :
    ∃ w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      W1p.value w =ᵐ[volume.restrict (Ioo a b)] f ∧
      AbsolutelyContinuousOnInterval f a b ∧
      deriv f =ᵐ[volume.restrict (Ioo a b)] W1p.gradient w := by
  obtain ⟨u, hu⟩ := (memWkpLoc_def 1 2 f).mp hf_loc a b hab
  let w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := partialIterW1p 1 0 zero_lt_one u
  have hw : (W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f := by
    simpa only [Opens.coe_mk, w, value_partialIterW1p, partialIter_zero] using hu
  have hae : f =ᵐ[volume.restrict (Icc a b)]
      fun t ↦ W1p.intervalRepresentativeL hab w (projIcc a b hab.le t) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact hw.symm.trans (W1p.value_ae_eq_intervalRepresentativeL hab w)
  have hrep_eq : Set.EqOn f
      (fun x ↦ W1p.intervalRepresentativeL hab w (projIcc a b hab.le x)) (Icc a b) :=
    Measure.eqOn_Icc_of_ae_eq volume hab.ne hae hf_cont.continuousOn
      ((W1p.intervalRepresentativeL hab w).continuous.comp continuous_projIcc).continuousOn
  have hac : AbsolutelyContinuousOnInterval f a b :=
    (W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab w).congr
      (fun x hx ↦ (hrep_eq (uIcc_of_le hab.le ▸ hx)).symm)
  have hderiv_ae : deriv f =ᵐ[volume.restrict (Ioo a b)] W1p.gradient w := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hab w] with x hx hx_mem
    have hcongr : f =ᶠ[𝓝 x] fun y ↦ W1p.intervalRepresentativeL hab w (projIcc a b hab.le y) :=
      Eventually.mono (isOpen_Ioo.mem_nhds hx_mem) fun y hy ↦ hrep_eq (Ioo_subset_Icc_self hy)
    exact ((hx (uIoc_of_le hab.le ▸ Ioo_subset_Ioc_self hx_mem)).congr_of_eventuallyEq
      hcongr).deriv
  exact ⟨w, hw, hac, hderiv_ae⟩

/-- First-order Modica--Mortola transition lower bound for continuous `W^{1,2}_{loc}(ℝ)`
functions transitioning from `-1` on `(-∞, -T)` to `1` on `(T, ∞)`:
`modicaMortolaConst W ≤ modicaMortolaTransitionEnergy W f`. -/
theorem modicaMortolaConst_le_transition_energy {W : ℝ → ℝ} (hW : IsDoubleWellOn W)
    {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_loc : MemWkpLoc 1 2 f)
    (hf_left : ∀ x < -T, f x = -1) (hf_right : ∀ x > T, f x = 1) :
    modicaMortolaConst W ≤ modicaMortolaTransitionEnergy W f := by
  have hderiv : HasWeakLineDerivOn volume ⊤ f (deriv f) 1 := by
    refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
      hf_cont.locallyIntegrable.locallyIntegrableOn _, ?_, fun φ ↦ ?_⟩
    · rw [Opens.coe_top, locallyIntegrableOn_univ]
      refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
      let a := -|R| - 1; let b := |R| + 1
      have hab : a < b := by dsimp [a, b]; linarith [abs_nonneg R]
      obtain ⟨_, _, hac, _⟩ := ac_and_deriv_of_continuous_memWkpLoc hab hf_cont hf_loc
      have hK_sub : K ⊆ Icc a b := hR.trans <| (Metric.closedBall_subset_closedBall
        (le_abs_self R)).trans (by
          rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
          exact Icc_subset_Icc (by dsimp [a]; linarith) (by dsimp [b]; linarith))
      exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp
        hac.intervalIntegrable_deriv_of_finiteDimensional).mono_set hK_sub
    · obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_closedBall 0
      let a := -|R| - 1; let b := |R| + 1
      have hab : a < b := by dsimp [a, b]; linarith [abs_nonneg R]
      obtain ⟨_, _, hac, _⟩ := ac_and_deriv_of_continuous_memWkpLoc hab hf_cont hf_loc
      have hφ_supp : tsupport (φ : ℝ → ℝ) ⊆ Ioo a b := hR.trans <|
        (Metric.closedBall_subset_closedBall (le_abs_self R)).trans (by
          rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
          exact Icc_subset_Ioo (by dsimp [a]; linarith) (by dsimp [b]; linarith))
      let φ' : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ_supp⟩
      exact hac.hasWeakLineDerivOn.integral_lineDeriv_smul_eq_neg_integral_smul φ'
  let a := -T - 1; let b := T + 1
  have hab : a < b := by dsimp [a, b]; linarith
  obtain ⟨w, hw, _, hderiv_ae⟩ := ac_and_deriv_of_continuous_memWkpLoc hab hf_cont hf_loc
  rw [modicaMortolaTransitionEnergy_def]
  have hf_lp : MemLp f 2 (volume.restrict (Ioo a b)) := by
    have hv := Lp.memLp (W1p.value w)
    simp only [Opens.coe_mk] at hv
    exact hv.ae_eq hw
  have hf'_lp : MemLp (deriv f) 2 (volume.restrict (Ioo a b)) := by
    have hg := Lp.memLp (W1p.gradient w)
    simp only [Opens.coe_mk] at hg
    exact hg.ae_eq hderiv_ae.symm
  exact modicaMortolaConst_le_integral_of_hasWeakLineDerivOn hW hT hderiv hf_lp hf'_lp
    ((ae_restrict_iff' measurableSet_Iio).mpr (Eventually.of_forall hf_left))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hf_right))

end PhiProperties

/-! ### 3. First-order Modica--Mortola compactness on `(a, b)` -/

section Compactness

private lemma integrableOn_W_rep {a b : ℝ} (hab : a < b) {W : ℝ → ℝ} (hW : Continuous W)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    IntegrableOn
      (fun x ↦ W (W1p.intervalRepresentativeL hab u (projIcc a b hab.le x)))
      (Ioo a b) volume :=
  (hW.comp ((W1p.intervalRepresentativeL hab u).continuous.comp
    continuous_projIcc)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma integral_W_rep_le {a b ε M : ℝ} (hab : a < b) (hε : 0 < ε)
    {W : ℝ → ℝ} (hW : Continuous W) (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hE : modicaMortolaEnergy ε W a b u ≤ M) :
    ∫ x in Ioo a b, W (W1p.intervalRepresentativeL hab u (projIcc a b hab.le x)) ≤ ε * M := by
  let uRep : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le x)
  have hae := W1p.value_ae_eq_intervalRepresentativeL hab u
  have hE_int : IntegrableOn
      (fun x ↦ (1 / ε) * W (uRep x) + ε * (W1p.gradient u x) ^ 2) (Ioo a b) volume :=
    (integrableOn_modicaMortolaEnergy ε hW a b u).congr_fun_ae
      (hae.mono fun _ hx ↦ by dsimp only; rw [hx])
  have h1 : (1 / ε) * ∫ x in Ioo a b, W (uRep x) ≤ modicaMortolaEnergy ε W a b u := by
    rw [← MeasureTheory.integral_const_mul, modicaMortolaEnergy_def]
    calc
      ∫ x in Ioo a b, (1 / ε) * W (uRep x)
          ≤ ∫ x in Ioo a b, (1 / ε) * W (uRep x) + ε * (W1p.gradient u x) ^ 2 :=
            setIntegral_mono_on ((integrableOn_W_rep hab hW u).const_mul _) hE_int
              measurableSet_Ioo fun _ _ ↦ le_add_of_nonneg_right (mul_nonneg hε.le (sq_nonneg _))
      _ = ∫ x in Ioo a b, (1 / ε) * W (W1p.value u x) + ε * (W1p.gradient u x) ^ 2 := by
            refine setIntegral_congr_ae measurableSet_Ioo
              ((ae_restrict_iff' measurableSet_Ioo).mp ?_)
            filter_upwards [hae] with x hx; rw [hx]
  calc
    ∫ x in Ioo a b, W (uRep x) = ε * ((1 / ε) * ∫ x in Ioo a b, W (uRep x)) := by
          field_simp [hε.ne']
    _ ≤ ε * modicaMortolaEnergy ε W a b u := mul_le_mul_of_nonneg_left h1 hε.le
    _ ≤ ε * M := mul_le_mul_of_nonneg_left hE hε.le

private lemma eVariationOn_phi_comp_rep_le {a b ε M : ℝ} (hab : a < b) (hε : 0 < ε)
    {W : ℝ → ℝ} (hW : IsDoubleWellOn W) (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hE : modicaMortolaEnergy ε W a b u ≤ M) :
    eVariationOn (fun x ↦ modicaMortolaPhi W
      (W1p.intervalRepresentativeL hab u (projIcc a b hab.le x))) (Icc a b) ≤
      ENNReal.ofReal M := by
  let uRep : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le x)
  let v : ℝ → ℝ := fun x ↦ modicaMortolaPhi W (uRep x)
  have hv_ac : AbsolutelyContinuousOnInterval v a b :=
    (lipschitzWith_two_modicaMortolaPhi hW.continuous).comp_absolutelyContinuousOnInterval
      (W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab u)
  have hv_bv : eVariationOn v (Icc a b) ≠ ⊤ := by
    have hbv : BoundedVariationOn v (Icc a b) := by
      simpa only [uIcc_of_le hab.le] using hv_ac.boundedVariationOn'
    exact hbv
  have hv_deriv : ∀ᵐ x, x ∈ Ioc a b →
      HasDerivAt v (2 * Real.sqrt (truncDoubleWell W (uRep x)) * W1p.gradient u x) x := by
    filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hab u] with x hx hx_mem
    simpa only [v, Function.comp_def] using
      (hasDerivAt_modicaMortolaPhi hW.continuous (uRep x)).comp x (hx (uIoc_of_le hab.le ▸ hx_mem))
  have hvar_eq : (eVariationOn v (Icc a b)).toReal = ∫ x in a..b, |deriv v x| := by
    have h1 := hv_ac.integral_norm_deriv_eq_eVariationOn_toReal hab.le
    rw [uIcc_of_le hab.le] at h1
    simpa only [Real.norm_eq_abs] using h1.symm
  have hvar_ae : ∫ x in a..b, |deriv v x| =
      ∫ x in Ioo a b, 2 * Real.sqrt (truncDoubleWell W (uRep x)) * |W1p.gradient u x| := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hv_deriv] with x hx hx_mem
    rw [(hx (Ioo_subset_Ioc_self hx_mem)).deriv, abs_mul,
      abs_of_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))]
  have hv_int : IntegrableOn (fun x ↦ |deriv v x|) (Ioo a b) volume := by
    simpa only [Real.norm_eq_abs] using (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
      hv_ac.intervalIntegrable_deriv_of_finiteDimensional.norm
  have h2_int : IntegrableOn
      (fun x ↦ 2 * Real.sqrt (truncDoubleWell W (uRep x)) * |W1p.gradient u x|)
      (Ioo a b) volume := by
    refine hv_int.congr_fun_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hv_deriv] with x hx hx_mem
    rw [(hx (Ioo_subset_Ioc_self hx_mem)).deriv, abs_mul,
      abs_of_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))]
  have hae := W1p.value_ae_eq_intervalRepresentativeL hab u
  have hE_int : IntegrableOn
      (fun x ↦ (1 / ε) * W (uRep x) + ε * (W1p.gradient u x) ^ 2) (Ioo a b) volume :=
    (integrableOn_modicaMortolaEnergy ε hW.continuous a b u).congr_fun_ae
      (hae.mono fun _ hx ↦ by dsimp only; rw [hx])
  have h_int_le : (eVariationOn v (Icc a b)).toReal ≤ modicaMortolaEnergy ε W a b u := by
    rw [hvar_eq, hvar_ae]
    calc
      ∫ x in Ioo a b, 2 * Real.sqrt (truncDoubleWell W (uRep x)) * |W1p.gradient u x|
          ≤ ∫ x in Ioo a b, (1 / ε) * W (uRep x) + ε * (W1p.gradient u x) ^ 2 :=
            setIntegral_mono_on h2_int hE_int measurableSet_Ioo fun x _ ↦
              (two_mul_sqrt_mul_abs_le (le_min (hW.nonneg _) zero_le_one) hε).trans
                (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _)
                  (one_div_nonneg.mpr hε.le)) le_rfl)
      _ = modicaMortolaEnergy ε W a b u := by
            rw [modicaMortolaEnergy_def]
            refine setIntegral_congr_ae measurableSet_Ioo
              ((ae_restrict_iff' measurableSet_Ioo).mp ?_)
            filter_upwards [hae] with x hx; rw [hx]
  rw [← ENNReal.ofReal_toReal hv_bv]
  exact ENNReal.ofReal_le_ofReal (h_int_le.trans hE)

private lemma exists_anchor_bound_of_energy {a b ε M R δ₀ : ℝ} (hab : a < b) (hε : 0 < ε)
    (hδ₀ : 0 < δ₀) {W : ℝ → ℝ} (hW : IsDoubleWellOn W)
    (htail : ∀ t, R ≤ |t| → δ₀ ≤ W t) (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hE : modicaMortolaEnergy ε W a b u ≤ M) (hsmall : ε * M / min δ₀ 1 < b - a) :
    |modicaMortolaPhi W (W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.mpr hab.le⟩)| ≤
      max |modicaMortolaPhi W (-R)| |modicaMortolaPhi W R| + M := by
  let uRep : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le x)
  let v : ℝ → ℝ := fun x ↦ modicaMortolaPhi W (uRep x)
  set m₀ : ℝ := min δ₀ 1
  have hm₀_pos : 0 < m₀ := lt_min hδ₀ zero_lt_one
  have hW_int := integrableOn_W_rep hab hW.continuous u
  let E := {x ∈ Ioo a b | R ≤ |uRep x|}
  have hE_meas : MeasurableSet E :=
    measurableSet_Ioo.inter (isClosed_Ici.preimage
      ((W1p.intervalRepresentativeL hab u).continuous.comp continuous_projIcc).abs).measurableSet
  have hE_fin : volume E < ⊤ := (measure_mono (show E ⊆ Ioo a b from fun _ hx ↦ hx.1)).trans_lt
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  have hm₀_E : m₀ * volume.real E ≤ ε * M := by
    rw [← show ∫ _ in E, m₀ = m₀ * volume.real E by rw [setIntegral_const, smul_eq_mul, mul_comm]]
    calc
      ∫ _ in E, m₀ ≤ ∫ x in E, W (uRep x) :=
        setIntegral_mono_on (integrableOn_const hE_fin.ne)
          (hW_int.mono_set (show E ⊆ Ioo a b from fun _ hx ↦ hx.1))
          hE_meas fun _ hx ↦ (min_le_left δ₀ 1).trans (htail _ hx.2)
      _ ≤ ∫ x in Ioo a b, W (uRep x) :=
        setIntegral_mono_set hW_int (Eventually.of_forall fun _ ↦ hW.nonneg _)
          (Eventually.of_forall fun _ hx ↦ hx.1)
      _ ≤ ε * M := integral_W_rep_le hab hε hW.continuous u hE
  have hvol_lt : volume.real E < volume.real (Ioo a b) := by
    have h1 : volume.real E ≤ ε * M / m₀ := (le_div_iff₀ hm₀_pos).mpr (by linarith)
    have h2 : volume.real (Ioo a b) = b - a := by
      rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
    linarith
  have hne_sub : (Ioo a b \ E).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    linarith [measureReal_mono hemp hE_fin.ne]
  obtain ⟨x₀, hx₀_Ioo, hx₀_nE⟩ := hne_sub
  have hx₀_abs : |uRep x₀| < R := by by_contra hge; exact hx₀_nE ⟨hx₀_Ioo, not_lt.mp hge⟩
  have hv_x₀ : |v x₀| ≤ max |modicaMortolaPhi W (-R)| |modicaMortolaPhi W R| := by
    obtain ⟨hl, hr⟩ := abs_le.mp hx₀_abs.le
    exact abs_le_max_abs_abs (monotone_modicaMortolaPhi hW.continuous hl)
      (monotone_modicaMortolaPhi hW.continuous hr)
  have hbv : BoundedVariationOn v (Icc a b) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_phi_comp_rep_le hab hε hW u hE)
  have hdist : |v a - v x₀| ≤ M := by
    have hd := hbv.dist_le (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hx₀_Ioo)
    rw [Real.dist_eq] at hd
    exact hd.trans (ENNReal.toReal_le_of_le_ofReal
      (le_trans (modicaMortolaEnergy_nonneg hε.le hW.nonneg a b u) hE)
      (eVariationOn_phi_comp_rep_le hab hε hW u hE))
  have ha_eq : v a = modicaMortolaPhi W
      (W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.mpr hab.le⟩) := by
    simp only [v, uRep, projIcc_of_mem hab.le (left_mem_Icc.mpr hab.le)]
  have htri : |v a| ≤ |v a - v x₀| + |v x₀| := by simpa using abs_sub_le (v a) (v x₀) 0
  rw [← ha_eq]; linarith

private lemma memBV_affine_of_boundedVariationOn_Icc {a b c d : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : BoundedVariationOn g (Icc a b)) :
    MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ (fun x ↦ c + d * g x) := by
  let gExt : ℝ → ℝ := IccExtend hab.le (g ∘ Subtype.val)
  have hgExt_bv : BoundedVariationOn gExt Set.univ := hg.IccExtend hab.le
  let hExt : ℝ → ℝ := fun x ↦ c + d * gExt x
  have hlip : LipschitzWith ‖d‖₊ (fun y : ℝ ↦ c + d * y) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq, show c + d * x - (c + d * y) = d * (x - y) by ring,
        abs_mul, coe_nnNorm, Real.norm_eq_abs]
  have hhExt_bv : BoundedVariationOn hExt Set.univ :=
    ne_top_of_le_ne_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hgExt_bv.lt_top).ne
      (hlip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ gExt Set.univ))
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  refine (memBV_congr_ae ?_).mp
    (memBV_iff.mpr ⟨hhExt_bv.integrable, hhExt_bv.totalVariationOn_lt_top _⟩)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  dsimp only [hExt, gExt]
  rw [IccExtend_of_mem hab.le (g ∘ Subtype.val) (Ioo_subset_Icc_self hx)]
  rfl

/-- **First-order Modica--Mortola compactness theorem on `(a, b)`**: for `a < b`, a double-well
potential `W` with `HasTailLowerBound W`, `ε_k > 0` converging to `0`, and a sequence
`u_k ∈ W^{1,2}(a, b)` with uniformly bounded Modica--Mortola energy
`modicaMortolaEnergy (ε k) W a b (u k) ≤ M`, there exist a strictly increasing subsequence
`φ : ℕ → ℕ` and `u₀ : ℝ → ℝ` satisfying `MemTwoValuedBV a b (-1) 1 u₀` such that
`W1p.value (u (φ j)) x → u₀ x` for Lebesgue-almost every `x ∈ (a, b)` and
`W1p.value (u (φ j)) → u₀` in measure on `(a, b)`. -/
theorem exists_subseq_tendsto_ae_memTwoValuedBV_of_modicaMortola
    {a b : ℝ} (hab : a < b) {W : ℝ → ℝ} (hW : IsDoubleWellOn W)
    (hW_tail : HasTailLowerBound W) {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k)
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (u : ℕ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) {M : ℝ}
    (hM : ∀ k, modicaMortolaEnergy (ε k) W a b (u k) ≤ M) :
    ∃ (φ : ℕ → ℕ) (u₀ : ℝ → ℝ),
      StrictMono φ ∧
      MemTwoValuedBV a b (-1) 1 u₀ ∧
      (∀ᵐ x ∂volume.restrict (Ioo a b),
        Tendsto (fun j ↦ W1p.value (u (φ j)) x) atTop (𝓝 (u₀ x))) ∧
      TendstoInMeasure (volume.restrict (Ioo a b))
        (fun j ↦ (W1p.value (u (φ j)) : ℝ → ℝ)) atTop u₀ := by
  have hW_tail' := hW_tail
  obtain ⟨R, _, δ₀, hδ₀, htail⟩ := hW_tail'
  have hM_nn : 0 ≤ M := (modicaMortolaEnergy_nonneg (hε_pos 0).le hW.nonneg a b (u 0)).trans (hM 0)
  have hlim_ratio : Tendsto (fun k ↦ ε k * M / min δ₀ 1) atTop (𝓝 0) := by
    simpa only [zero_mul, zero_div] using (hε_lim.mul_const M).div_const (min δ₀ 1)
  obtain ⟨K₀, hK₀⟩ :=
    ((tendsto_order.1 hlim_ratio).2 (b - a) (sub_pos.mpr hab)).exists_forall_of_atTop
  let uRep : ℕ → ℝ → ℝ := fun k x ↦ W1p.intervalRepresentativeL hab (u k) (projIcc a b hab.le x)
  let v : ℕ → ℝ → ℝ := fun k x ↦ modicaMortolaPhi W (uRep k x)
  set C₀ : ℝ := max |modicaMortolaPhi W (-R)| |modicaMortolaPhi W R| + M
  set V₀ : ℝ≥0 := ⟨M, hM_nn⟩
  have hAnchor : ∀ n, ‖v (n + K₀) a‖ ≤ C₀ := fun n ↦ by
    rw [Real.norm_eq_abs]
    simpa only [v, uRep, projIcc_of_mem hab.le (left_mem_Icc.mpr hab.le)] using
      exists_anchor_bound_of_energy hab (hε_pos (n + K₀)) hδ₀ hW htail
        (u (n + K₀)) (hM (n + K₀)) (hK₀ (n + K₀) (Nat.le_add_left K₀ n))
  have hVar : ∀ n, eVariationOn (v (n + K₀)) (Icc a b) ≤ (V₀ : ℝ≥0∞) := fun n ↦ by
    have h1 := eVariationOn_phi_comp_rep_le hab (hε_pos (n + K₀)) hW (u (n + K₀)) (hM (n + K₀))
    rwa [← ENNReal.ofReal_coe_nnreal]
  obtain ⟨ψ, g, hψ_mono, hg_bv, hg_conv, -, -⟩ :=
    BoundedVariationOn.exists_subseq_tendsto_Icc (f := fun n ↦ v (n + K₀)) hAnchor hVar
  let φ : ℕ → ℕ := fun j ↦ ψ j + K₀
  have hφ_mono : StrictMono φ := fun _ _ hij ↦ Nat.add_lt_add_right (hψ_mono hij) K₀
  let hHomeo := modicaMortolaHomeomorph hW hW_tail
  let u₀ : ℝ → ℝ := fun x ↦ hHomeo.symm (g x)
  have huRep_conv : ∀ x ∈ Icc a b, Tendsto (fun j ↦ uRep (φ j) x) atTop (𝓝 (u₀ x)) := fun x hx ↦ by
    refine ((hHomeo.symm.continuous.tendsto (g x)).comp (hg_conv x hx)).congr fun j ↦ ?_
    exact modicaMortolaHomeomorph_symm_apply_phi hW hW_tail (uRep (ψ j + K₀) x)
  have hval_ae : ∀ᵐ x ∂volume.restrict (Ioo a b), ∀ j, W1p.value (u (φ j)) x = uRep (φ j) x :=
    ae_all_iff.mpr fun j ↦ W1p.value_ae_eq_intervalRepresentativeL hab (u (φ j))
  have hval_conv_ae : ∀ᵐ x ∂volume.restrict (Ioo a b),
      Tendsto (fun j ↦ W1p.value (u (φ j)) x) atTop (𝓝 (u₀ x)) := by
    filter_upwards [hval_ae, ae_restrict_mem measurableSet_Ioo] with x hxeq hx_mem
    exact (huRep_conv x (Ioo_subset_Icc_self hx_mem)).congr fun j ↦ (hxeq j).symm
  have hFatou : ∫⁻ x in Ioo a b, ENNReal.ofReal (W (u₀ x)) = 0 := by
    have hmeas : ∀ j, AEMeasurable (fun x ↦ ENNReal.ofReal (W (uRep (φ j) x)))
        (volume.restrict (Ioo a b)) := fun j ↦
      (ENNReal.continuous_ofReal.comp (hW.continuous.comp
        ((W1p.intervalRepresentativeL hab (u (φ j))).continuous.comp
          continuous_projIcc))).aemeasurable
    have hliminf_eq : (fun x ↦ ENNReal.ofReal (W (u₀ x))) =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ Filter.liminf (fun j ↦ ENNReal.ofReal (W (uRep (φ j) x))) atTop := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx_mem
      exact ((ENNReal.continuous_ofReal.comp hW.continuous).continuousAt.tendsto.comp
        (huRep_conv x (Ioo_subset_Icc_self hx_mem))).liminf_eq.symm
    have h_lim_zero : Tendsto (fun j ↦ ENNReal.ofReal (ε (φ j) * M)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal
        (by simpa only [zero_mul, Function.comp_apply] using
          (hε_lim.comp hφ_mono.tendsto_atTop).mul_const M)
    rw [lintegral_congr_ae hliminf_eq]
    refine le_bot_iff.mp ((lintegral_liminf_le' hmeas).trans ?_)
    calc
      Filter.liminf (fun j ↦ ∫⁻ x in Ioo a b, ENNReal.ofReal (W (uRep (φ j) x))) atTop
          ≤ Filter.liminf (fun j ↦ ENNReal.ofReal (ε (φ j) * M)) atTop :=
            liminf_le_liminf (Eventually.of_forall fun j ↦ by
              rw [← ofReal_integral_eq_lintegral_ofReal
                (integrableOn_W_rep hab hW.continuous (u (φ j)))
                (Eventually.of_forall fun _ ↦ hW.nonneg _)]
              exact ENNReal.ofReal_le_ofReal
                (integral_W_rep_le hab (hε_pos (φ j)) hW.continuous (u (φ j)) (hM (φ j))))
      _ = 0 := h_lim_zero.liminf_eq
  have hu₀_aem : AEMeasurable u₀ (volume.restrict (Ioo a b)) := by
    refine aemeasurable_of_tendsto_metrizable_ae' (f := fun j ↦ uRep (φ j))
      (fun j ↦ ((W1p.intervalRepresentativeL hab (u (φ j))).continuous.comp
        continuous_projIcc).aemeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact huRep_conv x (Ioo_subset_Icc_self hx)
  have hu₀_two_ae : ∀ᵐ x ∂volume.restrict (Ioo a b), u₀ x = -1 ∨ u₀ x = 1 := by
    have hae0 := (lintegral_eq_zero_iff'
      ((ENNReal.continuous_ofReal.comp hW.continuous).measurable.comp_aemeasurable
        hu₀_aem)).mp hFatou
    filter_upwards [hae0] with x hx
    exact (hW.eq_zero_iff (u₀ x)).mp ((ENNReal.ofReal_eq_zero.mp hx).antisymm (hW.nonneg _))
  set c : ℝ := modicaMortolaConst W
  have hc_pos : 0 < c := modicaMortolaConst_pos hW
  let u₁ : ℝ → ℝ := fun x ↦ -1 + (2 / c) * g x
  have hu₀_eq_u₁ : u₀ =ᵐ[volume.restrict (Ioo a b)] u₁ := by
    filter_upwards [hu₀_two_ae] with x hx
    have hgx : g x = modicaMortolaPhi W (u₀ x) := by
      dsimp only [u₀]
      rw [← modicaMortolaHomeomorph_apply hW hW_tail]
      exact (hHomeo.apply_symm_apply (g x)).symm
    dsimp only [u₁]
    rcases hx with hx_neg | hx_pos
    · rw [hx_neg, hgx, hx_neg, modicaMortolaPhi_neg_one]; ring
    · rw [hx_pos, hgx, hx_pos, ← modicaMortolaConst_def]; field_simp [hc_pos.ne']; ring
  have hu₀_memTwo : MemTwoValuedBV a b (-1) 1 u₀ := by
    refine (memTwoValuedBV_congr_ae hu₀_eq_u₁).mpr ?_
    refine (memTwoValuedBV_def _ _ _ _ _).mpr
      ⟨memBV_affine_of_boundedVariationOn_Icc hab hg_bv, ?_⟩
    filter_upwards [hu₀_eq_u₁, hu₀_two_ae] with x h1 h2
    rwa [← h1]
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  exact ⟨φ, u₀, hφ_mono, hu₀_memTwo, hval_conv_ae,
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ Lp.aestronglyMeasurable _) hval_conv_ae⟩

end Compactness

/-! ### 4. Active positive and negative witnesses -/

section Witnesses

/-- Canonical quartic double-well potential `t ↦ (t ^ 2 - 1) ^ 2`. -/
def quarticDoubleWell (t : ℝ) : ℝ := (t ^ 2 - 1) ^ 2

/-- Evaluation of `quarticDoubleWell`. -/
@[simp, grind =]
theorem quarticDoubleWell_apply (t : ℝ) : quarticDoubleWell t = (t ^ 2 - 1) ^ 2 := by rfl

/-- `quarticDoubleWell` satisfies `IsDoubleWellOn`. -/
theorem isDoubleWellOn_quarticDoubleWell : IsDoubleWellOn quarticDoubleWell := by
  refine ⟨?_, fun _ ↦ sq_nonneg _, fun t ↦ ?_⟩
  · rw [show quarticDoubleWell = fun t ↦ (t ^ 2 - 1) ^ 2 from funext quarticDoubleWell_apply]
    fun_prop
  · rw [quarticDoubleWell_apply, sq_eq_zero_iff, sub_eq_zero, sq_eq_one_iff, or_comm]

/-- `quarticDoubleWell` satisfies `HasTailLowerBound` (with `R = 2`, `δ₀ = 9`). -/
theorem hasTailLowerBound_quarticDoubleWell : HasTailLowerBound quarticDoubleWell := by
  refine ⟨2, by norm_num, 9, by norm_num, fun t ht ↦ ?_⟩
  have hsq : 4 ≤ t ^ 2 := by rcases le_abs.mp ht with h | h <;> nlinarith
  rw [quarticDoubleWell_apply]; nlinarith

/-- Exact Modica--Mortola transition constant for `quarticDoubleWell`: `c_W^{0,1} = 8 / 3`. -/
theorem modicaMortolaConst_quarticDoubleWell : modicaMortolaConst quarticDoubleWell = 8 / 3 := by
  rw [modicaMortolaConst_def, modicaMortolaPhi_def]
  have heq : EqOn (fun s ↦ 2 * Real.sqrt (truncDoubleWell quarticDoubleWell s))
      (fun s ↦ 2 * (1 - s ^ 2)) (uIcc (-1 : ℝ) 1) := fun s hs ↦ by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    have hs_sq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    dsimp only
    rw [truncDoubleWell_apply, quarticDoubleWell_apply, min_eq_left (by nlinarith),
      show (s ^ 2 - 1) ^ 2 = (1 - s ^ 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  rw [intervalIntegral.integral_congr heq,
    show ∫ s in (-1 : ℝ)..1, (2 : ℝ) * (1 - s ^ 2) =
      2 * ((∫ _s in (-1 : ℝ)..1, (1 : ℝ)) - ∫ s in (-1 : ℝ)..1, s ^ 2) by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
          intervalIntegrable_const ((continuous_pow 2).intervalIntegrable _ _)],
    intervalIntegral.integral_const, integral_pow]
  norm_num

/-- Piecewise-linear `(-1, 1)` transition profile `t ↦ max (-1) (min t 1)`. -/
def linearTransition (t : ℝ) : ℝ := max (-1) (min t 1)

/-- Evaluation of `linearTransition`. -/
@[simp, grind =]
theorem linearTransition_apply (t : ℝ) : linearTransition t = max (-1) (min t 1) := by rfl

private lemma lipschitzWith_clamp_affine (c : ℝ) (hc : 0 ≤ c) :
    LipschitzWith c.toNNReal (fun x : ℝ ↦ max (-1) (min (c * x) 1)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  have h1 : |max (-1) (min (c * x) 1) - max (-1) (min (c * y) 1)| ≤
      |min (c * x) 1 - min (c * y) 1| := by
    simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (min (c * x) 1 - min (c * y) 1))]
      using abs_max_sub_max_le_max (-1) (min (c * x) 1) (-1) (min (c * y) 1)
  have h2 : |min (c * x) 1 - min (c * y) 1| ≤ |c * x - c * y| := by
    simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (c * x - c * y))]
      using abs_min_sub_min_le_max (c * x) 1 (c * y) 1
  have h3 : |c * x - c * y| = (c.toNNReal : ℝ) * |x - y| := by
    rw [Real.coe_toNNReal c hc, ← mul_sub, abs_mul, abs_of_nonneg hc]
  exact h1.trans (h2.trans h3.le)

private lemma exists_w1p_of_clamp_affine {a b c : ℝ} (hc : 0 ≤ c) :
    ∃ w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      W1p.value w =ᵐ[volume.restrict (Ioo a b)] (fun x ↦ max (-1) (min (c * x) 1)) ∧
      W1p.gradient w =ᵐ[volume.restrict (Ioo a b)]
        deriv (fun x ↦ max (-1) (min (c * x) 1)) := by
  let f : ℝ → ℝ := fun x ↦ max (-1) (min (c * x) 1)
  have hlip : LipschitzWith c.toNNReal f := lipschitzWith_clamp_affine c hc
  have hac : AbsolutelyContinuousOnInterval f a b :=
    hlip.lipschitzOnWith.absolutelyContinuousOnInterval
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  have hdf : MemLp (deriv f) 2 (volume.restrict (Ioo a b)) :=
    MemLp.of_bound (measurable_deriv f).aestronglyMeasurable c
      (Eventually.of_forall fun _ ↦ by
        simpa only [Real.norm_eq_abs, Real.coe_toNNReal c hc] using
          norm_deriv_le_of_lipschitz hlip)
  exact hac.exists_w1p_value_gradient_ae_eq hdf

/-- `linearTransition` belongs to `W^{1,2}_{loc}(ℝ)`. -/
theorem memWkpLoc_linearTransition : MemWkpLoc 1 2 linearTransition := by
  rw [memWkpLoc_def]
  intro a b _
  let f : ℝ → ℝ := fun x ↦ max (-1) (min (1 * x) 1)
  have hlip : LipschitzWith (1 : ℝ).toNNReal f := lipschitzWith_clamp_affine 1 zero_le_one
  have hac : AbsolutelyContinuousOnInterval f a b :=
    hlip.lipschitzOnWith.absolutelyContinuousOnInterval
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  have hf_lp : MemLp f 2 (volume.restrict (Ioo a b)) :=
    MemLp.of_bound hlip.continuous.measurable.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩)
  have hdf_lp : MemLp (deriv f) 2 (volume.restrict (Ioo a b)) :=
    MemLp.of_bound (measurable_deriv f).aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ by
        simpa only [Real.norm_eq_abs, Real.coe_toNNReal 1 zero_le_one] using
          norm_deriv_le_of_lipschitz hlip)
  have hg_mem : ∀ j : Fin 2,
      MemLp (![f, deriv f] j) 2 (volume.restrict (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ)) :=
    Fin.forall_fin_two.mpr ⟨hf_lp, hdf_lp⟩
  have hg_deriv : ∀ j : Fin 1, HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (![f, deriv f] j.castSucc) (![f, deriv f] j.succ) 1 := by
    intro j
    obtain rfl : j = 0 := Fin.eq_zero j
    exact hac.hasWeakLineDerivOn
  obtain ⟨u, hu, -⟩ := exists_wkp_of_hasWeakLineDerivOn_fin
    (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2) 1 ![f, deriv f] hg_mem hg_deriv
  refine ⟨u, ?_⟩
  have hu₀ : (Wkp.value 1 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f := by
    simpa only [Opens.coe_mk, Fin.val_zero, partialIter_zero, Matrix.cons_val_zero] using hu 0
  exact hu₀.trans (Eventually.of_forall fun x ↦ by simp [f, linearTransition_apply])

/-- Active transition lower bound witness:
`8 / 3 ≤ modicaMortolaTransitionEnergy quarticDoubleWell linearTransition`. -/
theorem modicaMortolaConst_le_transition_energy_quarticDoubleWell :
    8 / 3 ≤ modicaMortolaTransitionEnergy quarticDoubleWell linearTransition := by
  rw [← modicaMortolaConst_quarticDoubleWell]
  refine modicaMortolaConst_le_transition_energy isDoubleWellOn_quarticDoubleWell
    (T := 1) zero_lt_one ?_ memWkpLoc_linearTransition (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [show linearTransition = fun t ↦ max (-1) (min t 1) from funext linearTransition_apply]
    fun_prop
  · rw [linearTransition_apply, min_eq_left (by linarith), max_eq_left (by linarith)]
  · rw [linearTransition_apply, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- Active non-constant `W^{1,2}(-1, 1)` transition sequence `(u_k)` for `quarticDoubleWell`
corresponding to `ε_k = 1 / (k + 2)`. -/
def quarticTransitionSeq (k : ℕ) : W1p volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 :=
  (exists_w1p_of_clamp_affine (a := -1) (b := 1) (c := (k : ℝ) + 2) (by positivity)).choose

/-- Each member `quarticTransitionSeq k` is non-constant almost everywhere on `(-1, 1)` and
satisfies
`modicaMortolaEnergy (1 / (k + 2)) quarticDoubleWell (-1) 1 (quarticTransitionSeq k) ≤ 4`. -/
theorem quarticTransitionSeq_nonconst_and_energy_le (k : ℕ) :
    (∀ a₀ : ℝ, ¬ (W1p.value (quarticTransitionSeq k) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        fun _ ↦ a₀)) ∧
      modicaMortolaEnergy (1 / ((k : ℝ) + 2)) quarticDoubleWell (-1) 1
        (quarticTransitionSeq k) ≤ 4 := by
  let c : ℝ := (k : ℝ) + 2
  have hc_pos : 0 < c := by positivity
  have hc_ge : 2 ≤ c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) k]
  let f : ℝ → ℝ := fun x ↦ max (-1) (min (c * x) 1)
  have hlip : LipschitzWith c.toNNReal f := lipschitzWith_clamp_affine c hc_pos.le
  have hspec := (exists_w1p_of_clamp_affine (a := (-1 : ℝ)) (b := 1) hc_pos.le).choose_spec
  change W1p.value (quarticTransitionSeq k) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] f ∧
      W1p.gradient (quarticTransitionSeq k) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] deriv f at hspec
  refine ⟨fun a₀ hae ↦ ?_, ?_⟩
  · have h_f_a₀ : f =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] fun _ ↦ a₀ := hspec.1.symm.trans hae
    have hpos1 : volume (Ioo (-1 : ℝ) (-1 / 2)) ≠ 0 :=
      (isOpen_Ioo.measure_pos volume ⟨-3 / 4, by norm_num, by norm_num⟩).ne'
    have hpos2 : volume (Ioo (1 / 2 : ℝ) 1) ≠ 0 :=
      (isOpen_Ioo.measure_pos volume ⟨3 / 4, by norm_num, by norm_num⟩).ne'
    obtain ⟨x₁, hx₁, hfx₁⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos1
      (h_f_a₀.filter_mono (MeasureTheory.ae_mono (Measure.restrict_mono
        (Ioo_subset_Ioo_right (by norm_num)) le_rfl)))
    obtain ⟨x₂, hx₂, hfx₂⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos2
      (h_f_a₀.filter_mono (MeasureTheory.ae_mono (Measure.restrict_mono
        (Ioo_subset_Ioo_left (by norm_num)) le_rfl)))
    have hl : f x₁ = -1 := by
      have h1 : c * x₁ ≤ -1 := by nlinarith [hx₁.2, hc_ge]
      dsimp [f]; rw [min_eq_left (by linarith), max_eq_left h1]
    have hr : f x₂ = 1 := by
      have h1 : 1 ≤ c * x₂ := by nlinarith [hx₂.1, hc_ge]
      dsimp [f]; rw [min_eq_right h1, max_eq_right (by norm_num)]
    linarith
  · have h_pt : ∀ x : ℝ, (x ∉ Icc (-c⁻¹) c⁻¹ →
        (1 / (1 / c)) * quarticDoubleWell (f x) + (1 / c) * (deriv f x) ^ 2 = 0) ∧
        (1 / (1 / c)) * quarticDoubleWell (f x) + (1 / c) * (deriv f x) ^ 2 ≤ 2 * c := by
      intro x
      have hf_range : -1 ≤ f x ∧ f x ≤ 1 :=
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
      have hsq : f x ^ 2 ≤ 1 := by nlinarith [hf_range.1, hf_range.2]
      have hW_le : quarticDoubleWell (f x) ≤ 1 := by rw [quarticDoubleWell_apply]; nlinarith
      have hderiv_le : |deriv f x| ≤ c := by
        simpa only [Real.norm_eq_abs, Real.coe_toNNReal c hc_pos.le] using
          norm_deriv_le_of_lipschitz hlip
      have hderiv_sq : (deriv f x) ^ 2 ≤ c ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hderiv_le 2
      refine ⟨fun hx ↦ ?_, ?_⟩
      · rw [mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with hx | hx
        · have hnhds : f =ᶠ[𝓝 x] fun _ ↦ -1 := by
            filter_upwards [eventually_lt_nhds hx] with y hy
            have hcy : c * y < -1 := by
              calc c * y < c * (-c⁻¹) := mul_lt_mul_of_pos_left hy hc_pos
                _ = -1 := by field_simp [hc_pos.ne']
            dsimp [f]; rw [min_eq_left (by linarith), max_eq_left hcy.le]
          rw [hnhds.eq_of_nhds, hnhds.deriv_eq, deriv_const]; simp [quarticDoubleWell_apply]
        · have hnhds : f =ᶠ[𝓝 x] fun _ ↦ 1 := by
            filter_upwards [eventually_gt_nhds hx] with y hy
            have hcy : 1 < c * y := by
              calc (1 : ℝ) = c * c⁻¹ := by field_simp [hc_pos.ne']
                _ < c * y := mul_lt_mul_of_pos_left hy hc_pos
            dsimp [f]; rw [min_eq_right hcy.le, max_eq_right (by norm_num)]
          rw [hnhds.eq_of_nhds, hnhds.deriv_eq, deriv_const]; simp [quarticDoubleWell_apply]
      · calc
          (1 / (1 / c)) * quarticDoubleWell (f x) + (1 / c) * (deriv f x) ^ 2
              = c * quarticDoubleWell (f x) + (1 / c) * (deriv f x) ^ 2 := by rw [one_div_one_div]
          _ ≤ c * 1 + (1 / c) * c ^ 2 := by gcongr
          _ = 2 * c := by field_simp [hc_pos.ne']; ring
    have hc_inv : c⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hc_ge
    have hsub : Icc (-c⁻¹) c⁻¹ ⊆ Ioo (-1) 1 := Icc_subset_Ioo (by linarith) (by linarith)
    have hE_int : IntegrableOn
        (fun x ↦ (1 / (1 / c)) * quarticDoubleWell (f x) + (1 / c) * (deriv f x) ^ 2)
        (Ioo (-1) 1) volume :=
      (integrableOn_modicaMortolaEnergy (1 / c) isDoubleWellOn_quarticDoubleWell.continuous
        (-1) 1 (quarticTransitionSeq k)).congr_fun_ae
        ((hspec.1.and hspec.2).mono fun _ ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2])
    rw [modicaMortolaEnergy_def]
    calc
      ∫ x in Ioo (-1) 1, (1 / (1 / c)) * quarticDoubleWell (W1p.value (quarticTransitionSeq k) x) +
          (1 / c) * (W1p.gradient (quarticTransitionSeq k) x) ^ 2
          = ∫ x in Ioo (-1) 1, (1 / (1 / c)) * quarticDoubleWell (f x) +
              (1 / c) * (deriv f x) ^ 2 := by
            refine setIntegral_congr_ae measurableSet_Ioo
              ((ae_restrict_iff' measurableSet_Ioo).mp ?_)
            filter_upwards [hspec.1, hspec.2] with x h1 h2; rw [h1, h2]
      _ = ∫ x in Ioo (-1) 1, (Icc (-c⁻¹) c⁻¹).indicator
            (fun x ↦ (1 / (1 / c)) * quarticDoubleWell (f x) + (1 / c) * (deriv f x) ^ 2) x := by
            refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
            by_cases hx : x ∈ Icc (-c⁻¹) c⁻¹
            · rw [indicator_of_mem hx]
            · rw [indicator_of_notMem hx, (h_pt x).1 hx]
      _ = ∫ x in Icc (-c⁻¹) c⁻¹,
            (1 / (1 / c)) * quarticDoubleWell (f x) + (1 / c) * (deriv f x) ^ 2 := by
            rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub]
      _ ≤ ∫ _x in Icc (-c⁻¹) c⁻¹, (2 * c) :=
            setIntegral_mono_on (hE_int.mono_set hsub) (integrableOn_const (by simp))
              isClosed_Icc.measurableSet fun x _ ↦ (h_pt x).2
      _ = 2 * c * (c⁻¹ - (-c⁻¹)) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith [inv_pos.mpr hc_pos]), mul_comm]
      _ = 4 := by field_simp [hc_pos.ne']; ring

/-- Negative double-well witness: `t ↦ max (|t| - 1) 0` is continuous, nonnegative, vanishes
at `±1`, and has `HasTailLowerBound`, yet vanishes on `[-1, 1]` so it fails `IsDoubleWellOn`,
has `modicaMortolaConst = 0`, and fails `StrictMono (modicaMortolaPhi _)`. -/
def zeroPlateauWell (t : ℝ) : ℝ := max (|t| - 1) 0

/-- Evaluation of `zeroPlateauWell`. -/
@[simp, grind =]
theorem zeroPlateauWell_apply (t : ℝ) : zeroPlateauWell t = max (|t| - 1) 0 := by rfl

/-- `zeroPlateauWell` is continuous, nonnegative, and satisfies `HasTailLowerBound`. -/
theorem continuous_nonneg_hasTailLowerBound_zeroPlateauWell :
    Continuous zeroPlateauWell ∧ (∀ t, 0 ≤ zeroPlateauWell t) ∧
      HasTailLowerBound zeroPlateauWell :=
  ⟨(continuous_abs.sub continuous_const).max continuous_const, fun _ ↦ le_max_right _ _,
    2, by norm_num, 1, zero_lt_one, fun t ht ↦ by
      rw [zeroPlateauWell_apply]; exact le_trans (by linarith) (le_max_left _ _)⟩

/-- `zeroPlateauWell` fails `IsDoubleWellOn` because it vanishes at `0`, has
`modicaMortolaConst zeroPlateauWell = 0`, and its `modicaMortolaPhi` is not strictly monotone. -/
theorem not_isDoubleWellOn_zeroPlateauWell :
    ¬ IsDoubleWellOn zeroPlateauWell ∧ modicaMortolaConst zeroPlateauWell = 0 ∧
      ¬ StrictMono (modicaMortolaPhi zeroPlateauWell) := by
  have hzero : ∀ s ∈ Icc (-1 : ℝ) 1, zeroPlateauWell s = 0 := fun s hs ↦ by
    rw [zeroPlateauWell_apply, max_eq_right]; linarith [abs_le.mpr hs]
  have hconst : modicaMortolaConst zeroPlateauWell = 0 := by
    rw [modicaMortolaConst_def, modicaMortolaPhi_def]
    have h0 : EqOn (fun s ↦ 2 * Real.sqrt (truncDoubleWell zeroPlateauWell s)) (fun _ ↦ 0)
        (uIcc (-1 : ℝ) 1) := fun s hs ↦ by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
      dsimp only; rw [truncDoubleWell_apply, hzero s hs]; simp
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  refine ⟨fun h ↦ ?_, hconst, fun hsm ↦ ?_⟩
  · have := (h.eq_zero_iff 0).mp (hzero 0 (by norm_num)); norm_num at this
  · have hlt := hsm (by norm_num : (-1 : ℝ) < 1)
    rw [modicaMortolaPhi_neg_one, ← modicaMortolaConst_def, hconst] at hlt
    exact lt_irrefl 0 hlt

/-- Decaying double-well potential `t ↦ (t ^ 2 - 1) ^ 2 / (1 + t ^ 2) ^ 4`: satisfies
`IsDoubleWellOn`, yet violates `HasTailLowerBound`, has uniformly bounded `modicaMortolaPhi`, and
violates compactness in `thm:modica-mortola-compactness`. -/
def decayingDoubleWell (t : ℝ) : ℝ := (t ^ 2 - 1) ^ 2 / (1 + t ^ 2) ^ 4

/-- Evaluation of `decayingDoubleWell`. -/
@[simp, grind =]
theorem decayingDoubleWell_apply (t : ℝ) :
    decayingDoubleWell t = (t ^ 2 - 1) ^ 2 / (1 + t ^ 2) ^ 4 := by rfl

/-- `decayingDoubleWell` satisfies `IsDoubleWellOn`. -/
theorem isDoubleWellOn_decayingDoubleWell : IsDoubleWellOn decayingDoubleWell := by
  have hpos : ∀ t : ℝ, 0 < (1 + t ^ 2) ^ 4 := fun t ↦ pow_pos (by positivity) 4
  refine ⟨?_, fun t ↦ div_nonneg (sq_nonneg _) (hpos t).le, fun t ↦ ?_⟩
  · refine (Continuous.sub (continuous_pow 2) continuous_const).pow 2 |>.div
      ((continuous_const.add (continuous_pow 2)).pow 4) fun t ↦ (hpos t).ne'
  · rw [decayingDoubleWell_apply, div_eq_zero_iff, or_iff_left (pow_ne_zero 4 (by positivity)),
      sq_eq_zero_iff, sub_eq_zero, sq_eq_one_iff, or_comm]

private lemma decayingDoubleWell_le_inv_sq (s : ℝ) :
    decayingDoubleWell s ≤ ((1 + s ^ 2) ^ 2)⁻¹ := by
  rw [decayingDoubleWell_apply, div_eq_mul_inv]
  have hnum : (s ^ 2 - 1) ^ 2 ≤ (1 + s ^ 2) ^ 2 := by nlinarith [sq_nonneg s]
  have hden : 0 < (1 + s ^ 2) ^ 2 := by positivity
  calc
    (s ^ 2 - 1) ^ 2 * ((1 + s ^ 2) ^ 4)⁻¹
        ≤ (1 + s ^ 2) ^ 2 * ((1 + s ^ 2) ^ 4)⁻¹ := mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = ((1 + s ^ 2) ^ 2)⁻¹ := by
          rw [show (1 + s ^ 2) ^ 4 = (1 + s ^ 2) ^ 2 * (1 + s ^ 2) ^ 2 by ring,
            mul_inv, ← mul_assoc, mul_inv_cancel₀ hden.ne', one_mul]

/-- `decayingDoubleWell` violates `HasTailLowerBound`. -/
theorem not_hasTailLowerBound_decayingDoubleWell : ¬ HasTailLowerBound decayingDoubleWell := by
  rintro ⟨R, hR, δ₀, hδ₀, htail⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max R (1 / δ₀ + 1))
  set t : ℝ := (N : ℝ)
  have ht_ge : R ≤ |t| := (le_max_left _ _).trans (hN.le.trans (le_abs_self t))
  have ht_gt : 1 / δ₀ < t := (lt_add_one (1 / δ₀)).trans_le ((le_max_right _ _).trans hN.le)
  have ht_pos : 0 < t := lt_trans (one_div_pos.mpr hδ₀) ht_gt
  have hW_le : decayingDoubleWell t ≤ 1 / t ^ 4 :=
    (decayingDoubleWell_le_inv_sq t).trans (by
      rw [← one_div]
      refine one_div_le_one_div_of_le (pow_pos ht_pos 4) ?_
      rw [show t ^ 4 = (t ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg t) (by linarith) 2)
  have ht1 : 1 ≤ t := by
    by_contra hlt; push Not at hlt
    linarith [ht_ge.trans_lt (by rwa [abs_of_pos ht_pos])]
  have h1 : 1 / t < δ₀ := (div_lt_iff₀ ht_pos).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hδ₀).mp ht_gt)
  have ht4 : t ≤ t ^ 4 := by
    have h2 : t ≤ t ^ 2 := by nlinarith
    have h4 : t ^ 2 ≤ t ^ 4 := by nlinarith
    linarith
  linarith [htail t ht_ge, (one_div_le_one_div_of_le ht_pos ht4).trans_lt h1]

/-- Boundedness of `modicaMortolaPhi decayingDoubleWell`, showing failure of `tendsto_atTop`
and `Surjective` when `HasTailLowerBound` is omitted. -/
theorem abs_modicaMortolaPhi_decayingDoubleWell_le (t : ℝ) :
    |modicaMortolaPhi decayingDoubleWell t| ≤ 2 * Real.pi ∧
      ¬ Tendsto (modicaMortolaPhi decayingDoubleWell) atTop atTop ∧
      ¬ Function.Surjective (modicaMortolaPhi decayingDoubleWell) := by
  have hbound : ∀ x : ℝ, |modicaMortolaPhi decayingDoubleWell x| ≤ 2 * Real.pi := by
    intro x
    have h_integrand : ∀ s : ℝ,
        2 * Real.sqrt (truncDoubleWell decayingDoubleWell s) ≤ 2 * (1 + s ^ 2)⁻¹ := fun s ↦ by
      have hsq : Real.sqrt (truncDoubleWell decayingDoubleWell s) ≤ (1 + s ^ 2)⁻¹ := by
        calc
          Real.sqrt (truncDoubleWell decayingDoubleWell s)
              ≤ Real.sqrt (decayingDoubleWell s) := Real.sqrt_le_sqrt (min_le_left _ _)
          _ ≤ Real.sqrt ((1 + s ^ 2)⁻¹ ^ 2) :=
                Real.sqrt_le_sqrt (by simpa only [inv_pow] using decayingDoubleWell_le_inv_sq s)
          _ = (1 + s ^ 2)⁻¹ := Real.sqrt_sq (inv_nonneg.mpr (by positivity))
      linarith
    have hcont_l : Continuous fun s ↦ 2 * Real.sqrt (truncDoubleWell decayingDoubleWell s) :=
      continuous_const.mul
        (continuous_truncDoubleWell isDoubleWellOn_decayingDoubleWell.continuous).sqrt
    have hcont_r : Continuous fun s : ℝ ↦ 2 * (1 + s ^ 2)⁻¹ := by
      fun_prop (disch := intro s; positivity)
    have h_abs : |modicaMortolaPhi decayingDoubleWell x| ≤
        2 * |Real.arctan x - Real.arctan (-1)| := by
      rcases le_total (-1) x with hx | hx
      · rw [modicaMortolaPhi_def, abs_of_nonneg (intervalIntegral.integral_nonneg hx fun _ _ ↦
            mul_nonneg zero_le_two (Real.sqrt_nonneg _))]
        calc
          ∫ s in (-1 : ℝ)..x, 2 * Real.sqrt (truncDoubleWell decayingDoubleWell s)
              ≤ ∫ s in (-1 : ℝ)..x, 2 * (1 + s ^ 2)⁻¹ :=
                intervalIntegral.integral_mono_on hx (hcont_l.intervalIntegrable _ _)
                  (hcont_r.intervalIntegrable _ _) fun s _ ↦ h_integrand s
          _ = 2 * (Real.arctan x - Real.arctan (-1)) := by
                rw [intervalIntegral.integral_const_mul, integral_inv_one_add_sq]
          _ ≤ 2 * |Real.arctan x - Real.arctan (-1)| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two
      · rw [modicaMortolaPhi_def, intervalIntegral.integral_symm, abs_neg,
          abs_of_nonneg (intervalIntegral.integral_nonneg hx fun _ _ ↦
            mul_nonneg zero_le_two (Real.sqrt_nonneg _))]
        calc
          ∫ s in x..(-1 : ℝ), 2 * Real.sqrt (truncDoubleWell decayingDoubleWell s)
              ≤ ∫ s in x..(-1 : ℝ), 2 * (1 + s ^ 2)⁻¹ :=
                intervalIntegral.integral_mono_on hx (hcont_l.intervalIntegrable _ _)
                  (hcont_r.intervalIntegrable _ _) fun s _ ↦ h_integrand s
          _ = 2 * (Real.arctan (-1) - Real.arctan x) := by
                rw [intervalIntegral.integral_const_mul, integral_inv_one_add_sq]
          _ ≤ 2 * |Real.arctan x - Real.arctan (-1)| := by
                rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two
    have harctan : |Real.arctan x - Real.arctan (-1)| ≤ Real.pi := by
      rw [abs_le]; constructor <;> linarith [Real.neg_pi_div_two_lt_arctan x,
        Real.arctan_lt_pi_div_two x, Real.neg_pi_div_two_lt_arctan (-1),
        Real.arctan_lt_pi_div_two (-1)]
    linarith
  refine ⟨hbound t, fun htop ↦ ?_, fun hsurj ↦ ?_⟩
  · obtain ⟨x, hx⟩ := (htop.eventually_ge_atTop (2 * Real.pi + 1)).exists
    linarith [(abs_le.mp (hbound x)).2]
  · obtain ⟨x, hx⟩ := hsurj (2 * Real.pi + 1)
    linarith [(abs_le.mp (hbound x)).2, hx]

/-- Counterexample showing `HasTailLowerBound` is essential in
`exists_subseq_tendsto_ae_memTwoValuedBV_of_modicaMortola`: for `decayingDoubleWell`, the sequence
`u_k ≡ k + 1` with `ε_k = 1 / (k + 1)` has uniformly bounded Modica--Mortola energy `≤ 1` on
`(0, 1)`, yet admits no subsequence converging almost everywhere on `(0, 1)`. -/
theorem exists_const_bounded_energy_no_tendsto_ae_decayingDoubleWell :
    ∃ (ε : ℕ → ℝ) (u : ℕ → W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2),
      (∀ k, 0 < ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
      (∀ k, modicaMortolaEnergy (ε k) decayingDoubleWell 0 1 (u k) ≤ 1) ∧
      ¬ ∃ (φ : ℕ → ℕ) (u₀ : ℝ → ℝ), StrictMono φ ∧
        ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
          Tendsto (fun j ↦ W1p.value (u (φ j)) x) atTop (𝓝 (u₀ x)) := by
  have : IsFiniteMeasure (volume.restrict ((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    ⟨by simp⟩
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let u : ℕ → W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := fun k ↦ W1p.const ((k : ℝ) + 1)
  refine ⟨ε, u, fun k ↦ by positivity, tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds), fun k ↦ ?_, ?_⟩
  · rw [modicaMortolaEnergy_def]
    have hcoe_val : W1p.value (u k) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (k : ℝ) + 1 := by
      rw [show W1p.value (u k) = Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) ((k : ℝ) + 1) from
        W1p.value_const _]
      exact Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) ((k : ℝ) + 1)
    have hcoe_grad : W1p.gradient (u k) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (0 : ℝ) := by
      rw [show W1p.gradient (u k) = 0 from W1p.gradient_const _]
      exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))
    have heq : ∫ x in Ioo (0 : ℝ) 1,
        (1 / ε k) * decayingDoubleWell (W1p.value (u k) x) + ε k * (W1p.gradient (u k) x) ^ 2 =
        ((k : ℝ) + 1) * decayingDoubleWell ((k : ℝ) + 1) := by
      have h1 : ∫ x in Ioo (0 : ℝ) 1,
          (1 / ε k) * decayingDoubleWell (W1p.value (u k) x) + ε k * (W1p.gradient (u k) x) ^ 2 =
          ∫ _x in Ioo (0 : ℝ) 1, ((k : ℝ) + 1) * decayingDoubleWell ((k : ℝ) + 1) := by
        refine setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp ?_)
        filter_upwards [hcoe_val, hcoe_grad] with x hv hg
        dsimp [ε]
        rw [hv, hg, one_div_one_div, zero_pow two_ne_zero, mul_zero, add_zero]
      rw [h1, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo]
      norm_num
    rw [heq]
    set t : ℝ := (k : ℝ) + 1
    have ht1 : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have ht_pos : 0 < t := by positivity
    calc
      t * decayingDoubleWell t ≤ t * ((1 + t ^ 2) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (decayingDoubleWell_le_inv_sq t) ht_pos.le
      _ = t / (1 + t ^ 2) ^ 2 := by rw [div_eq_mul_inv]
      _ ≤ t / t ^ 4 := by
            refine div_le_div_of_nonneg_left ht_pos.le (pow_pos ht_pos 4) ?_
            rw [show t ^ 4 = (t ^ 2) ^ 2 by ring]
            exact pow_le_pow_left₀ (sq_nonneg t) (by linarith) 2
      _ ≤ 1 := by
            rw [div_le_one (pow_pos ht_pos 4)]
            have h2 : t ≤ t ^ 2 := by nlinarith
            have h4 : t ^ 2 ≤ t ^ 4 := by nlinarith
            linarith
  · rintro ⟨φ, u₀, hφ, hconv⟩
    have hval_all : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
        ∀ j, W1p.value (u (φ j)) x = (φ j : ℝ) + 1 :=
      ae_all_iff.mpr fun j ↦ by
        rw [show W1p.value (u (φ j)) =
            Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) ((φ j : ℝ) + 1) from W1p.value_const _]
        exact Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) ((φ j : ℝ) + 1)
    have hpos : volume (Ioo (0 : ℝ) 1) ≠ 0 :=
      (isOpen_Ioo.measure_pos volume ⟨1 / 2, by norm_num, by norm_num⟩).ne'
    obtain ⟨x, _, hcon, hvals⟩ :=
      Measure.exists_mem_of_measure_ne_zero_of_ae hpos (hconv.and hval_all)
    exact not_tendsto_atTop_of_tendsto_nhds (hcon.congr fun j ↦ hvals j)
      ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds)

end Witnesses

end TwoValuedBV
