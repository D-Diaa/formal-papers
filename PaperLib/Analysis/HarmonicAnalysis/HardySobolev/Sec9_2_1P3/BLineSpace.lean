module

public import PaperLib.Analysis.MellinTransform.Plancherel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Function.WeightL2Isometry
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar

import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# $b$-Line Hardy–Sobolev Hilbert Spaces `W_b^{2N, 2}(ℝ_{>0})`, Cutoffs, and Spectral Isometry

This module defines the one-dimensional `b`-line Hardy–Sobolev Hilbert space
`W_b^{2N, 2}(ℝ_{>0})` (`BLineSobolevL2 b N`), establishes its unitary identification with
`L²(dt/t)` and with the vertical-line Mellin–Plancherel space `Lp ℂ 2 mellinVerticalMeasure`,
and constructs the bounded indicator cutoff projections `M_{[1/a, 1]}`, `M_{(1/a, ∞)}`, and
`M_{(1, ∞)}` together with their closed-range and exact-sequence properties.

## Main declarations

- `MeasureTheory.bLineSobolevWeight`, `MeasureTheory.bLineSobolevMeasure`,
  `MeasureTheory.BLineSobolevL2`, `MeasureTheory.bLineWeightIsometry`: weight
  `w_{b, 2N}(t) = t^{2b} (1 + (log t)^2)^N`, weighted measure, Hilbert space, and weight isometry.
- `MeasureTheory.bLineSobolevToMellinL2`, `MeasureTheory.bLineVerticalMellin`,
  `MeasureTheory.bLineSobolevMellinEquiv`: embedding into `Lp ℂ 2 (mellinMeasure b)` and unitary
  Mellin–Plancherel isometric isomorphism `W_b^{2N, 2}(ℝ_{>0}) ≃ₗᵢ[ℂ] Lp ℂ 2 mellinVerticalMeasure`.
- `MeasureTheory.bLineIndicatorCLM`, `MeasureTheory.bLineCompactCutoffCLM`,
  `MeasureTheory.bLineUpperCutoffCLM`, `MeasureTheory.bLineCompactSubspace`,
  `MeasureTheory.bLineUpperSubspace`, `MeasureTheory.bLineTailSubspace`,
  `MeasureTheory.bLineUpperCutoff_eq_compact_add_tail`,
  `MeasureTheory.mem_bLineCompactSubspace_iff_tail_eq_zero`: cutoff operators, closed subspaces,
  splitting, and exactness.
- `MeasureTheory.ae_pos_bLineSobolevWeight`, `MeasureTheory.ae_bLineSobolevMeasure_iff`,
  `MeasureTheory.multHaar_ac_bLineSobolevMeasure`: measure-equivalence helpers.

## Source correspondence

Foundational one-dimensional `b`-line space and cutoff infrastructure underlying Theorem 9.2.1.5,
Corollary 9.2.1.6, and Corollary 9.2.1.7.
-/

public section

open Filter MeasureTheory Set Real Complex Topology
open scoped ENNReal InnerProductSpace

namespace MeasureTheory

/-! ### The `b`-line Hardy–Sobolev space `W_b^{2N, 2}(ℝ_{>0})` -/

section BLineSpace

/-- The `b`-line Hardy–Sobolev weight of integer order `N` on `(0, ∞)`:
`w_{b, 2N}(t) = t^{2b} * (1 + (Real.log t) ^ 2) ^ N`. -/
noncomputable def bLineSobolevWeight (b : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  t ^ (2 * b) * (1 + (Real.log t) ^ 2) ^ N

/-- Definitional unfolding of `bLineSobolevWeight`. -/
theorem bLineSobolevWeight_def (b : ℝ) (N : ℕ) (t : ℝ) :
    bLineSobolevWeight b N t = t ^ (2 * b) * (1 + (Real.log t) ^ 2) ^ N := by rfl

/-- Strict positivity of `bLineSobolevWeight b N t` for `0 < t`. -/
theorem bLineSobolevWeight_pos (b : ℝ) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < bLineSobolevWeight b N t := by
  rw [bLineSobolevWeight_def]
  exact mul_pos (Real.rpow_pos_of_pos ht (2 * b)) (pow_pos (by positivity) N)

/-- Lower bound `t^{2b} ≤ bLineSobolevWeight b N t` for `0 < t`. -/
theorem rpow_le_bLineSobolevWeight (b : ℝ) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    t ^ (2 * b) ≤ bLineSobolevWeight b N t := by
  rw [bLineSobolevWeight_def]
  have h1 : (1 : ℝ) ≤ (1 + (Real.log t) ^ 2) ^ N :=
    one_le_pow₀ (by linarith [sq_nonneg (Real.log t)])
  exact le_mul_of_one_le_right (Real.rpow_pos_of_pos ht (2 * b)).le h1

/-- Pointwise dominance of logarithmic powers by `bLineSobolevWeight`: for `0 ≤ m ≤ N` and `t > 0`,
`t^{2b} * (log t)^{2m} ≤ bLineSobolevWeight b N t`. -/
theorem rpow_mul_log_pow_le_bLineSobolevWeight (b : ℝ) {m N : ℕ} (hm : m ≤ N)
    {t : ℝ} (ht : 0 < t) :
    t ^ (2 * b) * (Real.log t) ^ (2 * m) ≤ bLineSobolevWeight b N t := by
  rw [bLineSobolevWeight_def, pow_mul]
  have hbase : (Real.log t) ^ 2 ≤ 1 + (Real.log t) ^ 2 := by linarith
  have hpow1 : ((Real.log t) ^ 2) ^ m ≤ (1 + (Real.log t) ^ 2) ^ m :=
    pow_le_pow_left₀ (sq_nonneg _) hbase m
  have hpow2 : (1 + (Real.log t) ^ 2) ^ m ≤ (1 + (Real.log t) ^ 2) ^ N :=
    pow_le_pow_right₀ (by linarith [sq_nonneg (Real.log t)]) hm
  exact mul_le_mul_of_nonneg_left (hpow1.trans hpow2) (Real.rpow_pos_of_pos ht (2 * b)).le

/-- Measurability of `bLineSobolevWeight b N`. -/
theorem measurable_bLineSobolevWeight (b : ℝ) (N : ℕ) :
    Measurable (bLineSobolevWeight b N) := by
  unfold bLineSobolevWeight
  exact (measurable_id.pow_const (2 * b)).mul
    ((measurable_const.add (Real.measurable_log.pow_const 2)).pow_const N)

/-- Continuity of `bLineSobolevWeight b N` on `(0, ∞)`. -/
theorem continuousOn_bLineSobolevWeight (b : ℝ) (N : ℕ) :
    ContinuousOn (bLineSobolevWeight b N) (Ioi (0 : ℝ)) := by
  unfold bLineSobolevWeight
  refine (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht)).mul ?_
  refine (continuousOn_const.add ?_).pow N
  exact (Real.continuousOn_log.mono fun _ ht ↦ ne_of_gt ht).pow 2

/-- `multHaar`-a.e. positivity of `bLineSobolevWeight b N`. -/
theorem ae_pos_bLineSobolevWeight (b : ℝ) (N : ℕ) :
    ∀ᵐ t ∂TauCeti.multHaar, 0 < bLineSobolevWeight b N t :=
  TauCeti.ae_pos_multHaar.mono fun _ ht ↦ bLineSobolevWeight_pos b N ht

/-- The weighted multiplicative measure `w_{b, 2N}(t) dt/t` on `ℝ` (concentrated on `(0, ∞)`). -/
noncomputable def bLineSobolevMeasure (b : ℝ) (N : ℕ) : Measure ℝ :=
  TauCeti.multHaar.withDensity fun t ↦ ENNReal.ofReal (bLineSobolevWeight b N t)

/-- Definitional unfolding of `bLineSobolevMeasure`. -/
theorem bLineSobolevMeasure_def (b : ℝ) (N : ℕ) :
    bLineSobolevMeasure b N =
      TauCeti.multHaar.withDensity fun t ↦ ENNReal.ofReal (bLineSobolevWeight b N t) := by rfl

/-- `bLineSobolevMeasure b N` is σ-finite. -/
instance instSigmaFiniteBLineSobolevMeasure (b : ℝ) (N : ℕ) :
    SigmaFinite (bLineSobolevMeasure b N) := by
  rw [bLineSobolevMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)

/-- Almost-everywhere predicates for `bLineSobolevMeasure b N` agree with those for
`TauCeti.multHaar`. -/
theorem ae_bLineSobolevMeasure_iff {b : ℝ} {N : ℕ} {p : ℝ → Prop} :
    (∀ᵐ t ∂bLineSobolevMeasure b N, p t) ↔ ∀ᵐ t ∂TauCeti.multHaar, p t := by
  rw [bLineSobolevMeasure_def,
    ae_withDensity_iff (measurable_bLineSobolevWeight b N).ennreal_ofReal]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun _ ht _ ↦ ht⟩
  filter_upwards [h, ae_pos_bLineSobolevWeight b N] with _ ht hpos
  exact ht (ENNReal.ofReal_pos.2 hpos).ne'

/-- `TauCeti.multHaar` is absolutely continuous with respect to `bLineSobolevMeasure b N`. -/
theorem multHaar_ac_bLineSobolevMeasure (b : ℝ) (N : ℕ) :
    TauCeti.multHaar ≪ bLineSobolevMeasure b N :=
  Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    have h0 : ∀ᵐ t ∂bLineSobolevMeasure b N, t ∉ s := by
      rw [ae_iff]; simpa [Set.compl_def] using hs
    have h1 := ae_bLineSobolevMeasure_iff.mp h0
    rw [ae_iff] at h1
    simpa [Set.compl_def] using h1

/-- Almost-everywhere predicates for `bLineSobolevMeasure b N` agree with those for
`volume.restrict (Ioi 0)`. -/
theorem ae_bLineSobolevMeasure_iff_Ioi {b : ℝ} {N : ℕ} {p : ℝ → Prop} :
    (∀ᵐ t ∂bLineSobolevMeasure b N, p t) ↔ ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), p t := by
  rw [ae_bLineSobolevMeasure_iff, TauCeti.multHaar_def,
    ae_withDensity_iff (measurable_inv.ennreal_ofReal)]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun _ ht _ ↦ ht⟩
  filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with t ht (htpos : 0 < t)
  exact ht (ENNReal.ofReal_pos.2 (inv_pos.2 htpos)).ne'

/-- `TauCeti.multHaar` assigns measure `0` to any singleton `{c}`. -/
theorem multHaar_singleton (c : ℝ) : TauCeti.multHaar {c} = 0 := by
  rw [TauCeti.multHaar_def, withDensity_apply _ (measurableSet_singleton c),
    Measure.restrict_restrict (measurableSet_singleton c)]
  exact le_antisymm
    ((lintegral_mono_set (inter_subset_left : {c} ∩ Ioi 0 ⊆ {c})).trans_eq (by simp))
    zero_le

/-- The `b`-line Hardy–Sobolev Hilbert space `W_b^{2N, 2}(ℝ_{>0})`. -/
abbrev BLineSobolevL2 (b : ℝ) (N : ℕ) : Type := Lp ℂ 2 (bLineSobolevMeasure b N)

/-- Unitary weight-multiplication isometry `W_b^{2N, 2}(ℝ_{>0}) ≃ₗᵢ[ℂ] L²(dt/t)`. -/
noncomputable def bLineWeightIsometry (b : ℝ) (N : ℕ) :
    BLineSobolevL2 b N ≃ₗᵢ[ℂ] Lp ℂ 2 TauCeti.multHaar :=
  TauCeti.weightL2Isometry ℂ TauCeti.multHaar (bLineSobolevWeight b N)
    (ae_pos_bLineSobolevWeight b N) (measurable_bLineSobolevWeight b N).aemeasurable

/-- Almost-everywhere evaluation of `bLineWeightIsometry b N`. -/
theorem coeFn_bLineWeightIsometry (b : ℝ) (N : ℕ) (φ : BLineSobolevL2 b N) :
    (bLineWeightIsometry b N φ : ℝ → ℂ) =ᵐ[TauCeti.multHaar]
      fun t ↦ Real.sqrt (bLineSobolevWeight b N t) • φ t :=
  TauCeti.coeFn_weightL2Isometry ℂ TauCeti.multHaar (bLineSobolevWeight b N)
    (ae_pos_bLineSobolevWeight b N) (measurable_bLineSobolevWeight b N).aemeasurable φ

/-- `mellinMeasure b` coincides with `bLineSobolevMeasure b 0`. -/
theorem mellinMeasure_eq_bLineSobolevMeasure_zero (b : ℝ) :
    mellinMeasure b = bLineSobolevMeasure b 0 := by
  ext s hs
  rw [mellinMeasure_def, bLineSobolevMeasure_def, TauCeti.multHaar_def,
    withDensity_apply _ hs, withDensity_apply _ hs,
    setLIntegral_withDensity_eq_setLIntegral_mul _ measurable_inv.ennreal_ofReal
      (measurable_bLineSobolevWeight b 0).ennreal_ofReal hs]
  refine setLIntegral_congr_fun_ae hs ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) _
  rw [Pi.mul_apply, bLineSobolevWeight_def, pow_zero, mul_one,
    ← ENNReal.ofReal_mul (inv_nonneg.2 ht.le), mul_comm,
    ← Real.rpow_neg_one, ← Real.rpow_add ht, sub_eq_add_neg, add_comm]

/-- Squared `L²` norm formula in `W_b^{2N, 2}(ℝ_{>0})` as a multiplicative Haar integral. -/
theorem norm_sq_bLineSobolevL2 (b : ℝ) (N : ℕ) (φ : BLineSobolevL2 b N) :
    ‖φ‖ ^ 2 = ∫ t : ℝ, ‖φ t‖ ^ 2 * bLineSobolevWeight b N t ∂TauCeti.multHaar := by
  have h1 : ‖φ‖ ^ 2 = ∫ t : ℝ, ‖φ t‖ ^ 2 ∂bLineSobolevMeasure b N := by
    have hin : ⟪φ, φ⟫_ℂ = ∫ t : ℝ, ((‖φ t‖ ^ 2 : ℝ) : ℂ) ∂bLineSobolevMeasure b N := by
      rw [L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by simp)
    rw [inner_self_eq_norm_sq_to_K, integral_complex_ofReal] at hin
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using hin)
  have h2 : ∫ t : ℝ, ‖φ t‖ ^ 2 ∂bLineSobolevMeasure b N =
      ∫ t : ℝ, (ENNReal.ofReal (bLineSobolevWeight b N t)).toReal • ‖φ t‖ ^ 2
        ∂TauCeti.multHaar :=
    integral_withDensity_eq_integral_toReal_smul
      (measurable_bLineSobolevWeight b N).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (fun t ↦ ‖φ t‖ ^ 2)
  rw [h1, h2]
  refine integral_congr_ae ?_
  filter_upwards [ae_pos_bLineSobolevWeight b N] with t hpos
  rw [ENNReal.toReal_ofReal hpos.le, smul_eq_mul, mul_comm]

/-- Integrability of `t ↦ ‖φ t‖ ^ 2 * bLineSobolevWeight b N t` with respect to `TauCeti.multHaar`
for every `φ ∈ W_b^{2N, 2}(ℝ_{>0})`. -/
theorem integrable_norm_sq_mul_bLineSobolevWeight (b : ℝ) (N : ℕ) (φ : BLineSobolevL2 b N) :
    Integrable (fun t : ℝ ↦ ‖φ t‖ ^ 2 * bLineSobolevWeight b N t) TauCeti.multHaar := by
  have h1 : Integrable (fun t : ℝ ↦ ‖φ t‖ ^ 2)
      (TauCeti.multHaar.withDensity fun t ↦ ENNReal.ofReal (bLineSobolevWeight b N t)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable φ)).mp (Lp.memLp φ)
  rw [integrable_withDensity_iff_integrable_smul₀'
      (measurable_bLineSobolevWeight b N).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
  refine h1.congr ?_
  filter_upwards [ae_pos_bLineSobolevWeight b N] with t hpos
  rw [ENNReal.toReal_ofReal hpos.le, smul_eq_mul, mul_comm]

/-- Every `φ ∈ W_b^{2N, 2}(ℝ_{>0})` belongs to `MemLp · 2 (mellinMeasure b)`. -/
theorem memLp_mellinMeasure_of_bLineSobolev {b : ℝ} {N : ℕ} (φ : BLineSobolevL2 b N) :
    MemLp (φ : ℝ → ℂ) 2 (mellinMeasure b) := by
  rw [mellinMeasure_eq_bLineSobolevMeasure_zero]
  have hmeas : AEStronglyMeasurable (φ : ℝ → ℂ) (bLineSobolevMeasure b 0) :=
    (Lp.aestronglyMeasurable φ).mono_ac
      ((withDensity_absolutelyContinuous _ _).trans (multHaar_ac_bLineSobolevMeasure b N))
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  change Integrable (fun x : ℝ ↦ ‖(φ : ℝ → ℂ) x‖ ^ 2)
    (TauCeti.multHaar.withDensity fun t ↦ ENNReal.ofReal (bLineSobolevWeight b 0 t))
  rw [integrable_withDensity_iff_integrable_smul₀'
      (measurable_bLineSobolevWeight b 0).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (integrable_norm_sq_mul_bLineSobolevWeight b N φ).mono'
    (((measurable_bLineSobolevWeight b 0).ennreal_ofReal.ennreal_toReal.aestronglyMeasurable).smul
      ((Lp.aestronglyMeasurable φ).mono_ac (multHaar_ac_bLineSobolevMeasure b N) |>.norm.pow 2))
    ?_
  filter_upwards [TauCeti.ae_pos_multHaar] with t ht
  have hw0 := bLineSobolevWeight_pos b 0 ht
  rw [ENNReal.toReal_ofReal hw0.le, smul_eq_mul,
    Real.norm_of_nonneg (mul_nonneg hw0.le (sq_nonneg _)), mul_comm]
  exact mul_le_mul_of_nonneg_left
    (by simpa [bLineSobolevWeight_def] using rpow_le_bLineSobolevWeight b N ht) (sq_nonneg _)

/-- Bounded linear inclusion `W_b^{2N, 2}(ℝ_{>0}) →L[ℂ] Lp ℂ 2 (mellinMeasure b)`
with norm `≤ 1`. -/
noncomputable def bLineSobolevToMellinL2 (b : ℝ) (N : ℕ) :
    BLineSobolevL2 b N →L[ℂ] Lp ℂ 2 (mellinMeasure b) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ (memLp_mellinMeasure_of_bLineSobolev φ).toLp φ
      map_add' := fun φ₁ φ₂ ↦ by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        have hae := ae_bLineSobolevMeasure_iff.mp (Lp.coeFn_add φ₁ φ₂)
        rw [mellinMeasure_eq_bLineSobolevMeasure_zero]
        exact ae_bLineSobolevMeasure_iff.mpr hae
      map_smul' := fun c φ ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        have hae := ae_bLineSobolevMeasure_iff.mp (Lp.coeFn_smul c φ)
        rw [mellinMeasure_eq_bLineSobolevMeasure_zero]
        exact ae_bLineSobolevMeasure_iff.mpr hae }
    1 (fun φ ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
      have hsq : ‖(memLp_mellinMeasure_of_bLineSobolev φ).toLp φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
        rw [norm_sq_bLineSobolevL2 b N φ]
        have hnorm : ‖(memLp_mellinMeasure_of_bLineSobolev φ).toLp φ‖ ^ 2 =
            ∫ t : ℝ, ‖φ t‖ ^ 2 * bLineSobolevWeight b 0 t ∂TauCeti.multHaar := by
          have hin : ⟪(memLp_mellinMeasure_of_bLineSobolev φ).toLp φ,
              (memLp_mellinMeasure_of_bLineSobolev φ).toLp φ⟫_ℂ =
              ∫ t : ℝ, ((‖φ t‖ ^ 2 : ℝ) : ℂ) ∂mellinMeasure b := by
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [MemLp.coeFn_toLp (memLp_mellinMeasure_of_bLineSobolev φ)] with t ht
            simp [ht]
          rw [inner_self_eq_norm_sq_to_K, integral_complex_ofReal] at hin
          have hre : ‖(memLp_mellinMeasure_of_bLineSobolev φ).toLp φ‖ ^ 2 =
              ∫ t : ℝ, ‖φ t‖ ^ 2 ∂mellinMeasure b :=
            Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using hin)
          rw [hre, mellinMeasure_eq_bLineSobolevMeasure_zero, bLineSobolevMeasure_def,
            integral_withDensity_eq_integral_toReal_smul
              (measurable_bLineSobolevWeight b 0).ennreal_ofReal
              (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
          refine integral_congr_ae ?_
          filter_upwards [ae_pos_bLineSobolevWeight b 0] with t hpos
          rw [ENNReal.toReal_ofReal hpos.le, smul_eq_mul, mul_comm]
        rw [hnorm]
        refine integral_mono_ae
          ((integrable_norm_sq_mul_bLineSobolevWeight b N φ).mono'
            (((Lp.aestronglyMeasurable φ).mono_ac
              (multHaar_ac_bLineSobolevMeasure b N)).norm.pow 2 |>.mul
              (measurable_bLineSobolevWeight b 0).aestronglyMeasurable) ?_)
          (integrable_norm_sq_mul_bLineSobolevWeight b N φ) ?_
        · filter_upwards [TauCeti.ae_pos_multHaar] with t ht
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (bLineSobolevWeight_pos b 0 ht).le)]
          exact mul_le_mul_of_nonneg_left
            (by simpa [bLineSobolevWeight_def] using rpow_le_bLineSobolevWeight b N ht)
            (sq_nonneg _)
        · filter_upwards [TauCeti.ae_pos_multHaar] with t ht
          exact mul_le_mul_of_nonneg_left
            (by simpa [bLineSobolevWeight_def] using rpow_le_bLineSobolevWeight b N ht)
            (sq_nonneg _)
      rw [← Lp.norm_toLp (φ : ℝ → ℂ) (memLp_mellinMeasure_of_bLineSobolev φ)]
      exact le_of_sq_le_sq hsq (norm_nonneg _))

/-- Vertical-line Mellin transform of `φ ∈ W_b^{2N, 2}(ℝ_{>0})` as an element of
`Lp ℂ 2 mellinVerticalMeasure`, defined by composing `bLineSobolevToMellinL2` with
`mellinPlancherelₗᵢ ℂ b`. -/
noncomputable def bLineVerticalMellin (b : ℝ) (N : ℕ) :
    BLineSobolevL2 b N →L[ℂ] Lp ℂ 2 mellinVerticalMeasure :=
  (mellinPlancherelₗᵢ ℂ b).toLinearIsometry.toContinuousLinearMap.comp
    (bLineSobolevToMellinL2 b N)

private noncomputable def lpCongrMeasure {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (h : μ = ν) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν := by
  subst h
  exact LinearIsometryEquiv.refl ℂ _

/-- Unitary weight-multiplication equivalence `W_b^{2N, 2}(ℝ_{>0}) ≃ₗᵢ[ℂ] Lp ℂ 2 (mellinMeasure b)`
(multiplying by `(1 + (log t)^2)^{N/2}`). -/
noncomputable def bLineSobolevWeightToMellinZero (b : ℝ) (N : ℕ) :
    BLineSobolevL2 b N ≃ₗᵢ[ℂ] Lp ℂ 2 (mellinMeasure b) :=
  (bLineWeightIsometry b N).trans <|
    (bLineWeightIsometry b 0).symm.trans
      (lpCongrMeasure (mellinMeasure_eq_bLineSobolevMeasure_zero b).symm)

/-- Unitary `b`-line Mellin–Plancherel isometric isomorphism
`W_b^{2N, 2}(ℝ_{>0}) ≃ₗᵢ[ℂ] Lp ℂ 2 mellinVerticalMeasure`. -/
noncomputable def bLineSobolevMellinEquiv (b : ℝ) (N : ℕ) :
    BLineSobolevL2 b N ≃ₗᵢ[ℂ] Lp ℂ 2 mellinVerticalMeasure :=
  (bLineSobolevWeightToMellinZero b N).trans (mellinPlancherelₗᵢ ℂ b)

end BLineSpace

/-! ### Bounded indicator cutoff operators `M_S` on `W_b^{2N, 2}(ℝ_{>0})` -/

section CutoffOperators

/-- Multiplication by the indicator `1_S` of a measurable set `S ⊆ ℝ` as a bounded linear
projection operator on `W_b^{2N, 2}(ℝ_{>0})`, with operator norm `≤ 1`. -/
noncomputable def bLineIndicatorCLM (b : ℝ) (N : ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    BLineSobolevL2 b N →L[ℂ] BLineSobolevL2 b N :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ((Lp.memLp φ).indicator hS.nullMeasurableSet).toLp (S.indicator φ)
      map_add' := fun φ₁ φ₂ ↦ by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_add φ₁ φ₂] with t ht
        by_cases hmem : t ∈ S
        · simp only [Set.indicator_of_mem hmem, Pi.add_apply, ht]
        · simp [hmem]
      map_smul' := fun c φ ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_smul c φ] with t ht
        by_cases hmem : t ∈ S
        · simp only [Set.indicator_of_mem hmem, Pi.smul_apply, ht]
        · simp [hmem] }
    1 (fun φ ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_lt_top φ).ne
        (eLpNorm_mono_ae ((Lp.aestronglyMeasurable φ).indicator hS) ?_)
      refine ae_of_all _ fun t ↦ ?_
      by_cases hmem : t ∈ S <;> simp [hmem])

/-- Almost-everywhere evaluation of `bLineIndicatorCLM`. -/
theorem coeFn_bLineIndicatorCLM (b : ℝ) (N : ℕ) {S : Set ℝ} (hS : MeasurableSet S)
    (φ : BLineSobolevL2 b N) :
    (bLineIndicatorCLM b N hS φ : ℝ → ℂ) =ᵐ[bLineSobolevMeasure b N] S.indicator φ :=
  MemLp.coeFn_toLp ((Lp.memLp φ).indicator hS.nullMeasurableSet)

/-- `bLineIndicatorCLM` is idempotent: `M_S ∘ M_S = M_S`. -/
@[simp]
theorem bLineIndicatorCLM_idem (b : ℝ) (N : ℕ) {S : Set ℝ} (hS : MeasurableSet S)
    (φ : BLineSobolevL2 b N) :
    bLineIndicatorCLM b N hS (bLineIndicatorCLM b N hS φ) = bLineIndicatorCLM b N hS φ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_bLineIndicatorCLM b N hS (bLineIndicatorCLM b N hS φ),
    coeFn_bLineIndicatorCLM b N hS φ] with t h1 h2
  rw [h1]
  by_cases hmem : t ∈ S <;> simp [hmem, h2]

/-- The range of `bLineIndicatorCLM b N hS` is closed in `W_b^{2N, 2}(ℝ_{>0})`. -/
theorem isClosed_range_bLineIndicatorCLM (b : ℝ) (N : ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    IsClosed (Set.range (bLineIndicatorCLM b N hS)) := by
  have heq : Set.range (bLineIndicatorCLM b N hS) =
      {ψ : BLineSobolevL2 b N | bLineIndicatorCLM b N hS ψ = ψ} := by
    ext ψ
    refine ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ bLineIndicatorCLM_idem b N hS φ, fun hψ ↦ ⟨ψ, hψ⟩⟩
  rw [heq]
  exact isClosed_eq (bLineIndicatorCLM b N hS).continuous continuous_id

/-- The cutoff operator `M_{[1/a, 1]}` multiplying by `1_{[1/a, 1]}` on `W_b^{2N, 2}(ℝ_{>0})`. -/
noncomputable def bLineCompactCutoffCLM (b : ℝ) (N : ℕ) (a : ℝ) :
    BLineSobolevL2 b N →L[ℂ] BLineSobolevL2 b N :=
  bLineIndicatorCLM b N measurableSet_Icc (S := Icc a⁻¹ 1)

/-- The upper-cutoff operator `M_{(1/a, ∞)}` multiplying by `1_{(1/a, ∞)}` on
`W_b^{2N, 2}(ℝ_{>0})`. -/
noncomputable def bLineUpperCutoffCLM (b : ℝ) (N : ℕ) (a : ℝ) :
    BLineSobolevL2 b N →L[ℂ] BLineSobolevL2 b N :=
  bLineIndicatorCLM b N measurableSet_Ioi (S := Ioi a⁻¹)

/-- The tail-cutoff operator `M_{(1, ∞)}` multiplying by `1_{(1, ∞)}` on `W_b^{2N, 2}(ℝ_{>0})`. -/
noncomputable def bLineTailCutoffCLM (b : ℝ) (N : ℕ) :
    BLineSobolevL2 b N →L[ℂ] BLineSobolevL2 b N :=
  bLineIndicatorCLM b N measurableSet_Ioi (S := Ioi (1 : ℝ))

/-- Almost-everywhere evaluation of `bLineCompactCutoffCLM`. -/
theorem coeFn_bLineCompactCutoffCLM (b : ℝ) (N : ℕ) (a : ℝ) (φ : BLineSobolevL2 b N) :
    (bLineCompactCutoffCLM b N a φ : ℝ → ℂ) =ᵐ[bLineSobolevMeasure b N]
      (Icc a⁻¹ 1).indicator (φ : ℝ → ℂ) :=
  coeFn_bLineIndicatorCLM b N measurableSet_Icc φ

/-- Almost-everywhere evaluation of `bLineUpperCutoffCLM`. -/
theorem coeFn_bLineUpperCutoffCLM (b : ℝ) (N : ℕ) (a : ℝ) (φ : BLineSobolevL2 b N) :
    (bLineUpperCutoffCLM b N a φ : ℝ → ℂ) =ᵐ[bLineSobolevMeasure b N]
      (Ioi a⁻¹).indicator (φ : ℝ → ℂ) :=
  coeFn_bLineIndicatorCLM b N measurableSet_Ioi φ

/-- Almost-everywhere evaluation of `bLineTailCutoffCLM`. -/
theorem coeFn_bLineTailCutoffCLM (b : ℝ) (N : ℕ) (φ : BLineSobolevL2 b N) :
    (bLineTailCutoffCLM b N φ : ℝ → ℂ) =ᵐ[bLineSobolevMeasure b N]
      (Ioi (1 : ℝ)).indicator (φ : ℝ → ℂ) :=
  coeFn_bLineIndicatorCLM b N measurableSet_Ioi φ

/-- The canonical closed subspace `M_{[1/a, 1]} W_b^{2N, 2}(ℝ_{>0})`. -/
noncomputable def bLineCompactSubspace (b : ℝ) (N : ℕ) (a : ℝ) :
    Submodule ℂ (BLineSobolevL2 b N) :=
  LinearMap.range (bLineCompactCutoffCLM b N a).toLinearMap

/-- The canonical closed subspace `M_{(1/a, ∞)} W_b^{2N, 2}(ℝ_{>0})`. -/
noncomputable def bLineUpperSubspace (b : ℝ) (N : ℕ) (a : ℝ) :
    Submodule ℂ (BLineSobolevL2 b N) :=
  LinearMap.range (bLineUpperCutoffCLM b N a).toLinearMap

/-- The canonical closed tail subspace `M_{(1, ∞)} W_b^{2N, 2}(ℝ_{>0})`. -/
noncomputable def bLineTailSubspace (b : ℝ) (N : ℕ) :
    Submodule ℂ (BLineSobolevL2 b N) :=
  LinearMap.range (bLineTailCutoffCLM b N).toLinearMap

/-- `bLineCompactSubspace b N a` is closed in `W_b^{2N, 2}(ℝ_{>0})`. -/
theorem isClosed_bLineCompactSubspace (b : ℝ) (N : ℕ) (a : ℝ) :
    IsClosed (bLineCompactSubspace b N a : Set (BLineSobolevL2 b N)) :=
  isClosed_range_bLineIndicatorCLM b N measurableSet_Icc

/-- `bLineUpperSubspace b N a` is closed in `W_b^{2N, 2}(ℝ_{>0})`. -/
theorem isClosed_bLineUpperSubspace (b : ℝ) (N : ℕ) (a : ℝ) :
    IsClosed (bLineUpperSubspace b N a : Set (BLineSobolevL2 b N)) :=
  isClosed_range_bLineIndicatorCLM b N measurableSet_Ioi

/-- `bLineTailSubspace b N` is closed in `W_b^{2N, 2}(ℝ_{>0})`. -/
theorem isClosed_bLineTailSubspace (b : ℝ) (N : ℕ) :
    IsClosed (bLineTailSubspace b N : Set (BLineSobolevL2 b N)) :=
  isClosed_range_bLineIndicatorCLM b N measurableSet_Ioi

/-- Membership in `bLineUpperSubspace b N a` is equivalent to vanishing a.e. on `(0, 1/a]`. -/
theorem mem_bLineUpperSubspace_iff (b : ℝ) (N : ℕ) (a : ℝ) (φ : BLineSobolevL2 b N) :
    φ ∈ bLineUpperSubspace b N a ↔
      ∀ᵐ t ∂TauCeti.multHaar, t ≤ a⁻¹ → φ t = 0 := by
  constructor
  · rintro ⟨ψ, rfl⟩
    filter_upwards [ae_bLineSobolevMeasure_iff.mp
        (coeFn_bLineIndicatorCLM b N measurableSet_Ioi ψ)] with t ht hle
    change bLineIndicatorCLM b N measurableSet_Ioi (S := Ioi a⁻¹) ψ t = 0
    rw [ht, Set.indicator_of_notMem (not_lt.mpr hle)]
  · intro hvan
    refine ⟨φ, Lp.ext ?_⟩
    filter_upwards [coeFn_bLineIndicatorCLM b N measurableSet_Ioi (S := Ioi a⁻¹) φ,
      ae_bLineSobolevMeasure_iff.mpr hvan] with t ht hle
    change bLineIndicatorCLM b N measurableSet_Ioi (S := Ioi a⁻¹) φ t = φ t
    rw [ht]
    by_cases hgt : a⁻¹ < t
    · exact Set.indicator_of_mem hgt _
    · rw [Set.indicator_of_notMem hgt, hle (not_lt.mp hgt)]

/-- Splitting of `M_{(1/a, ∞)} φ` into its `[1/a, 1]` part and its `(1, ∞)` tail:
for `a > 1`, `M_{(1/a, ∞)} φ = M_{[1/a, 1]} φ + M_{(1, ∞)} φ`. -/
theorem bLineUpperCutoff_eq_compact_add_tail (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    (φ : BLineSobolevL2 b N) :
    bLineUpperCutoffCLM b N a φ =
      bLineCompactCutoffCLM b N a φ + bLineTailCutoffCLM b N φ := by
  refine Lp.ext ?_
  have hlt : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have hne_ae : ∀ᵐ t ∂bLineSobolevMeasure b N, t ≠ a⁻¹ := by
    rw [ae_bLineSobolevMeasure_iff, ae_iff]
    simpa [not_not] using multHaar_singleton a⁻¹
  filter_upwards [coeFn_bLineIndicatorCLM b N measurableSet_Ioi (S := Ioi a⁻¹) φ,
    Lp.coeFn_add (bLineCompactCutoffCLM b N a φ) (bLineTailCutoffCLM b N φ),
    coeFn_bLineIndicatorCLM b N measurableSet_Icc (S := Icc a⁻¹ 1) φ,
    coeFn_bLineIndicatorCLM b N measurableSet_Ioi (S := Ioi (1 : ℝ)) φ,
    hne_ae] with t h1 h2 h3 h4 hne
  change bLineIndicatorCLM b N measurableSet_Ioi (S := Ioi a⁻¹) φ t = _
  rw [h1, h2, Pi.add_apply]
  change (Ioi a⁻¹).indicator (φ : ℝ → ℂ) t =
    bLineIndicatorCLM b N measurableSet_Icc (S := Icc a⁻¹ 1) φ t +
      bLineIndicatorCLM b N measurableSet_Ioi (S := Ioi (1 : ℝ)) φ t
  rw [h3, h4]
  by_cases hgt1 : 1 < t
  · have hgta : a⁻¹ < t := hlt.trans hgt1
    have hnot : t ∉ Icc a⁻¹ (1 : ℝ) := fun h ↦ not_lt.mpr h.2 hgt1
    simp [hgta, hgt1, hnot]
  · by_cases hgta : a⁻¹ < t
    · have hmem : t ∈ Icc a⁻¹ (1 : ℝ) := ⟨hgta.le, not_lt.mp hgt1⟩
      simp [hgta, hgt1, hmem]
    · have hnot : t ∉ Icc a⁻¹ (1 : ℝ) := fun h ↦ hne (le_antisymm (not_lt.mp hgta) h.1)
      simp [hgta, hgt1, hnot]

/-- Every element of `M_{[1/a, 1]} W_b^{2N, 2}` lies in `M_{(1/a, ∞)} W_b^{2N, 2}` for `a > 1`. -/
theorem bLineCompactSubspace_le_upper (b : ℝ) (N : ℕ) {a : ℝ} (_ha : 1 < a) :
    bLineCompactSubspace b N a ≤ bLineUpperSubspace b N a := by
  rintro _ ⟨φ, rfl⟩
  rw [mem_bLineUpperSubspace_iff]
  have hsing : ∀ᵐ t ∂TauCeti.multHaar, t ≠ a⁻¹ := by
    rw [ae_iff]
    simpa [not_not] using multHaar_singleton a⁻¹
  filter_upwards [ae_bLineSobolevMeasure_iff.mp
      (coeFn_bLineIndicatorCLM b N measurableSet_Icc (S := Icc a⁻¹ 1) φ), hsing] with t ht hne hle
  change bLineIndicatorCLM b N measurableSet_Icc (S := Icc a⁻¹ 1) φ t = 0
  rw [ht]
  exact Set.indicator_of_notMem
    (fun hmem : t ∈ Icc a⁻¹ (1 : ℝ) ↦ hne (le_antisymm hle hmem.1)) (φ : ℝ → ℂ)

/-- Every element of `M_{(1, ∞)} W_b^{2N, 2}` lies in `M_{(1/a, ∞)} W_b^{2N, 2}` for `a > 1`. -/
theorem bLineTailSubspace_le_upper (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    bLineTailSubspace b N ≤ bLineUpperSubspace b N a := by
  rintro _ ⟨φ, rfl⟩
  rw [mem_bLineUpperSubspace_iff]
  have hlt : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  filter_upwards [ae_bLineSobolevMeasure_iff.mp
      (coeFn_bLineIndicatorCLM b N measurableSet_Ioi (S := Ioi (1 : ℝ)) φ)] with t ht hle
  change bLineIndicatorCLM b N measurableSet_Ioi (S := Ioi (1 : ℝ)) φ t = 0
  rw [ht]
  have hnot : t ∉ Ioi (1 : ℝ) := not_lt.mpr (hle.trans hlt.le)
  exact Set.indicator_of_notMem hnot (φ : ℝ → ℂ)

/-- Exactness of the 1D cutoff sequence
`M_{[1/a, 1]} W_b^{2N, 2} ↪ M_{(1/a, ∞)} W_b^{2N, 2} ↠ M_{(1, ∞)} W_b^{2N, 2}`:
for `φ ∈ bLineUpperSubspace b N a`, `M_{(1, ∞)} φ = 0` iff `φ ∈ bLineCompactSubspace b N a`. -/
theorem mem_bLineCompactSubspace_iff_tail_eq_zero (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    {φ : BLineSobolevL2 b N} (hφ : φ ∈ bLineUpperSubspace b N a) :
    φ ∈ bLineCompactSubspace b N a ↔ bLineTailCutoffCLM b N φ = 0 := by
  have hup : bLineUpperCutoffCLM b N a φ = φ := by
    rcases hφ with ⟨ψ, rfl⟩
    exact bLineIndicatorCLM_idem b N measurableSet_Ioi ψ
  constructor
  · rintro ⟨ψ, rfl⟩
    refine Lp.ext ?_
    filter_upwards [coeFn_bLineIndicatorCLM b N measurableSet_Ioi (S := Ioi (1 : ℝ))
        (bLineCompactCutoffCLM b N a ψ),
      coeFn_bLineIndicatorCLM b N measurableSet_Icc (S := Icc a⁻¹ 1) ψ,
      Lp.coeFn_zero ℂ 2 (bLineSobolevMeasure b N)] with t h1 h2 h0
    change bLineIndicatorCLM b N measurableSet_Ioi (S := Ioi (1 : ℝ))
      (bLineCompactCutoffCLM b N a ψ) t = (0 : BLineSobolevL2 b N) t
    rw [h1, h0]
    by_cases hgt : 1 < t
    · have hnot : t ∉ Icc a⁻¹ (1 : ℝ) := fun h ↦ not_lt.mpr h.2 hgt
      change (Ioi (1 : ℝ)).indicator (bLineIndicatorCLM b N measurableSet_Icc (S := Icc a⁻¹ 1) ψ)
        t = 0
      rw [Set.indicator_of_mem hgt, h2, Set.indicator_of_notMem hnot]
    · simp [hgt]
  · intro htail
    refine ⟨φ, ?_⟩
    have hsplit := bLineUpperCutoff_eq_compact_add_tail b N ha φ
    rw [hup, htail, add_zero] at hsplit
    exact hsplit.symm

/-- Composition identity `M_{(1/a, ∞)} ∘ M_{[1/a, 1]} = M_{[1/a, 1]}` for `a > 1`. -/
theorem bLineUpperCutoff_comp_compact (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    (bLineUpperCutoffCLM b N a).comp (bLineCompactCutoffCLM b N a) =
      bLineCompactCutoffCLM b N a :=
  ContinuousLinearMap.ext fun φ ↦ by
    have hmem : bLineCompactCutoffCLM b N a φ ∈ bLineUpperSubspace b N a :=
      bLineCompactSubspace_le_upper b N ha ⟨φ, rfl⟩
    rcases hmem with ⟨ψ, hψ⟩
    change bLineUpperCutoffCLM b N a (bLineCompactCutoffCLM b N a φ) =
      bLineCompactCutoffCLM b N a φ
    rw [← hψ]
    exact bLineIndicatorCLM_idem b N measurableSet_Ioi ψ

/-- Composition identity `M_{(1/a, ∞)} ∘ M_{(1, ∞)} = M_{(1, ∞)}` for `a > 1`. -/
theorem bLineUpperCutoff_comp_tail (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    (bLineUpperCutoffCLM b N a).comp (bLineTailCutoffCLM b N) =
      bLineTailCutoffCLM b N :=
  ContinuousLinearMap.ext fun φ ↦ by
    have hmem : bLineTailCutoffCLM b N φ ∈ bLineUpperSubspace b N a :=
      bLineTailSubspace_le_upper b N ha ⟨φ, rfl⟩
    rcases hmem with ⟨ψ, hψ⟩
    change bLineUpperCutoffCLM b N a (bLineTailCutoffCLM b N φ) =
      bLineTailCutoffCLM b N φ
    rw [← hψ]
    exact bLineIndicatorCLM_idem b N measurableSet_Ioi ψ

/-- Composition identity `M_{(1, ∞)} ∘ M_{[1/a, 1]} = 0` for `a > 1`. -/
theorem bLineTailCutoff_comp_compact (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    (bLineTailCutoffCLM b N).comp (bLineCompactCutoffCLM b N a) = 0 :=
  ContinuousLinearMap.ext fun φ ↦ by
    have hmem : bLineCompactCutoffCLM b N a φ ∈ bLineUpperSubspace b N a :=
      bLineCompactSubspace_le_upper b N ha ⟨φ, rfl⟩
    exact (mem_bLineCompactSubspace_iff_tail_eq_zero b N ha hmem).mp ⟨φ, rfl⟩

/-- Idempotence of `bLineCompactCutoffCLM`. -/
theorem bLineCompactCutoff_comp_self (b : ℝ) (N : ℕ) (a : ℝ) :
    (bLineCompactCutoffCLM b N a).comp (bLineCompactCutoffCLM b N a) =
      bLineCompactCutoffCLM b N a :=
  ContinuousLinearMap.ext fun φ ↦ bLineIndicatorCLM_idem b N measurableSet_Icc φ

/-- Idempotence of `bLineUpperCutoffCLM`. -/
theorem bLineUpperCutoff_comp_self (b : ℝ) (N : ℕ) (a : ℝ) :
    (bLineUpperCutoffCLM b N a).comp (bLineUpperCutoffCLM b N a) =
      bLineUpperCutoffCLM b N a :=
  ContinuousLinearMap.ext fun φ ↦ bLineIndicatorCLM_idem b N measurableSet_Ioi φ

/-- Idempotence of `bLineTailCutoffCLM`. -/
theorem bLineTailCutoff_comp_self (b : ℝ) (N : ℕ) :
    (bLineTailCutoffCLM b N).comp (bLineTailCutoffCLM b N) =
      bLineTailCutoffCLM b N :=
  ContinuousLinearMap.ext fun φ ↦ bLineIndicatorCLM_idem b N measurableSet_Ioi φ

end CutoffOperators

end MeasureTheory
