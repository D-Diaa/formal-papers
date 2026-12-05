module

public import PaperLib.Probability.PointProcess.ContinuumGibbs.GNZ

import PaperLib.Probability.PointProcess.ContinuumGibbs.DisagreementPercolation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Kirkwood–Salsburg Equations and Jansen–Ruelle Cluster-Expansion Uniqueness

Cluster-expansion uniqueness theory for continuum Gibbs point processes with nonnegative symmetric
pair potentials `φ : S → S → ℝ≥0∞`, activity `z : ℝ≥0`, and inverse temperature `β : ℝ≥0` on
`ProbabilityTheory.PointConfig S`.

## Main declarations
- `SatisfiesJansenClusterBound`, `satisfiesJansenClusterBound_def`,
  `satisfiesJansenClusterBound_iff`, `satisfiesJansenClusterBound_const`,
  `satisfiesJansenClusterBound_iff_real`,
  `exists_const_satisfiesJansenClusterBound_of_mul_lt_exp_neg_one`.
- `PointConfig.ofTuple`, `PointConfig.ofTuple_def`, `PointConfig.pts_ofTuple`, `measurable_ofTuple`.
- `correlationDensity`, `correlationDensity_def`, `correlationDensity_zero`,
  `correlationDensity_le_pow`, `correlationDensity_ne_top`, `measurable_correlationDensity`,
  `SatisfiesGNZ.lintegral_tsum_distinctTuples_eq_correlationDensity`.
- `SatisfiesGNZ.correlationDensity_cons_eq`, `correlationDensity_ae_eq_of_jansenClusterBound`.
- `SatisfiesGNZ.measureReal_ncard_inter_window_eq_tsum`,
  `eq_of_satisfiesGNZ_of_correlationDensity_ae_eq`, `eq_of_satisfiesGNZ_of_jansenClusterBound`,
  `eq_of_isContinuumGibbsMeasure_of_jansenClusterBound`,
  `eq_of_isContinuumGibbsMeasure_of_mayer_mul_lt_exp_neg_one`.
- `exists_satisfiesJansenClusterBound`, `exists_not_satisfiesJansenClusterBound`,
  `exists_clusterExpansion_uniqueness_witness`.
-/
public section
noncomputable section

open Bornology Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma measurable_mayerFun_left {S : Type*} [MeasurableSpace S] {φ : S → S → ℝ≥0∞}
    (hφ : Measurable (Function.uncurry φ)) (β : ℝ≥0) (x : S) : Measurable (mayerFun φ β x) :=
  (measurable_mayerFun hφ β).comp ((measurable_const (a := x)).prodMk measurable_id)

/-! ### Jansen–Ruelle cluster condition -/

section JansenClusterCondition
variable {S : Type*} [MeasurableSpace S]

/-- **Jansen–Ruelle cluster-expansion condition**: `a : S → ℝ` is measurable and nonnegative,
`t > 0`, and for `ν`-a.e. `x`, `z * exp t * ∫⁻ y, mayerFun φ β x y * exp (a y) ∂ν ≤ a x`. -/
def SatisfiesJansenClusterBound (ν : Measure S) (φ : S → S → ℝ≥0∞) (z β : ℝ≥0)
    (a : S → ℝ) (t : ℝ) : Prop :=
  Measurable a ∧ (∀ x, 0 ≤ a x) ∧ 0 < t ∧
    ∀ᵐ x ∂ν, (z : ℝ≥0∞) * ENNReal.ofReal (Real.exp t) *
      ∫⁻ y, mayerFun φ β x y * ENNReal.ofReal (Real.exp (a y)) ∂ν ≤ ENNReal.ofReal (a x)

theorem satisfiesJansenClusterBound_def (ν : Measure S) (φ : S → S → ℝ≥0∞) (z β : ℝ≥0)
    (a : S → ℝ) (t : ℝ) :
    SatisfiesJansenClusterBound ν φ z β a t =
      (Measurable a ∧ (∀ x, 0 ≤ a x) ∧ 0 < t ∧
        ∀ᵐ x ∂ν, (z : ℝ≥0∞) * ENNReal.ofReal (Real.exp t) *
          ∫⁻ y, mayerFun φ β x y * ENNReal.ofReal (Real.exp (a y)) ∂ν ≤ ENNReal.ofReal (a x)) :=
  (rfl)

@[grind =] theorem satisfiesJansenClusterBound_iff {ν : Measure S} {φ : S → S → ℝ≥0∞}
    {z β : ℝ≥0} {a : S → ℝ} {t : ℝ} :
    SatisfiesJansenClusterBound ν φ z β a t ↔
      Measurable a ∧ (∀ x, 0 ≤ a x) ∧ 0 < t ∧
        ∀ᵐ x ∂ν, (z : ℝ≥0∞) * ENNReal.ofReal (Real.exp t) *
          ∫⁻ y, mayerFun φ β x y * ENNReal.ofReal (Real.exp (a y)) ∂ν ≤ ENNReal.ofReal (a x) :=
  Iff.rfl

theorem satisfiesJansenClusterBound_zero_activity (ν : Measure S) (φ : S → S → ℝ≥0∞) (β : ℝ≥0)
    {a : S → ℝ} (ha_m : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {t : ℝ} (ht : 0 < t) :
    SatisfiesJansenClusterBound ν φ 0 β a t := ⟨ha_m, ha_nn, ht, ae_of_all _ fun _ ↦ by simp⟩

theorem satisfiesJansenClusterBound_zero_beta (ν : Measure S) (φ : S → S → ℝ≥0∞) (z : ℝ≥0)
    {a : S → ℝ} (ha_m : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {t : ℝ} (ht : 0 < t) :
    SatisfiesJansenClusterBound ν φ z 0 a t := ⟨ha_m, ha_nn, ht, ae_of_all _ fun _ ↦ by simp⟩

theorem satisfiesJansenClusterBound_zero_potential (ν : Measure S) (z β : ℝ≥0)
    {a : S → ℝ} (ha_m : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {t : ℝ} (ht : 0 < t) :
    SatisfiesJansenClusterBound ν (fun _ _ ↦ 0) z β a t :=
  ⟨ha_m, ha_nn, ht, ae_of_all _ fun _ ↦ by simp [mayerFun_def]⟩

/-- Constant-weight specialization of `SatisfiesJansenClusterBound` for `a ≡ a₀ ≥ 0`. -/
theorem satisfiesJansenClusterBound_const {ν : Measure S} {φ : S → S → ℝ≥0∞}
    (hφ_meas : Measurable (Function.uncurry φ)) {z β : ℝ≥0} {a₀ t : ℝ} (ha₀ : 0 ≤ a₀) (ht : 0 < t)
    (hle : ∀ᵐ x ∂ν, (z : ℝ≥0∞) * ENNReal.ofReal (Real.exp (t + a₀)) *
      ∫⁻ y, mayerFun φ β x y ∂ν ≤ ENNReal.ofReal a₀) :
    SatisfiesJansenClusterBound ν φ z β (fun _ ↦ a₀) t :=
  ⟨measurable_const, fun _ ↦ ha₀, ht, hle.mono fun x hx ↦ by
    rwa [lintegral_mul_const _ (measurable_mayerFun_left hφ_meas β x),
      mul_comm (∫⁻ y, mayerFun φ β x y ∂ν), ← mul_assoc, mul_assoc (z : ℝ≥0∞),
      ← ENNReal.ofReal_mul (Real.exp_nonneg t), ← Real.exp_add]⟩

/-- For `z ≠ 0`, `SatisfiesJansenClusterBound` implies `ν`-a.e. finiteness of the weighted Mayer
integral. -/
theorem SatisfiesJansenClusterBound.ae_lintegral_mayerFun_mul_exp_lt_top {ν : Measure S}
    {φ : S → S → ℝ≥0∞} {z β : ℝ≥0} {a : S → ℝ} {t : ℝ}
    (hj : SatisfiesJansenClusterBound ν φ z β a t) (hz : z ≠ 0) :
    ∀ᵐ x ∂ν, ∫⁻ y, mayerFun φ β x y * ENNReal.ofReal (Real.exp (a y)) ∂ν < ⊤ := by
  have hzt : (0 : ℝ≥0∞) < (z : ℝ≥0∞) * ENNReal.ofReal (Real.exp t) :=
    ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hz) (ENNReal.ofReal_pos.mpr (Real.exp_pos t)).ne'
  filter_upwards [hj.2.2.2] with x hx
  by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop, ENNReal.mul_top hzt.ne'] at hx
  exact not_top_lt (hx.trans_lt ENNReal.ofReal_lt_top)

/-- For `z ≠ 0`, `SatisfiesJansenClusterBound` implies `ν`-a.e. finiteness of the Mayer integral. -/
theorem SatisfiesJansenClusterBound.ae_lintegral_mayerFun_lt_top {ν : Measure S}
    {φ : S → S → ℝ≥0∞} {z β : ℝ≥0} {a : S → ℝ} {t : ℝ}
    (hj : SatisfiesJansenClusterBound ν φ z β a t) (hz : z ≠ 0) :
    ∀ᵐ x ∂ν, ∫⁻ y, mayerFun φ β x y ∂ν < ⊤ :=
  (hj.ae_lintegral_mayerFun_mul_exp_lt_top hz).mono fun _ hx ↦ lt_of_le_of_lt
    (lintegral_mono fun y ↦ le_mul_of_one_le_right bot_le
      (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (Real.one_le_exp (hj.2.1 y)))) hx

/-- Real Bochner-integral characterization of `SatisfiesJansenClusterBound` for `z ≠ 0`. -/
theorem satisfiesJansenClusterBound_iff_real {ν : Measure S} {φ : S → S → ℝ≥0∞}
    (hφ_meas : Measurable (Function.uncurry φ)) {z β : ℝ≥0} (hz : z ≠ 0) {a : S → ℝ} {t : ℝ} :
    SatisfiesJansenClusterBound ν φ z β a t ↔
      Measurable a ∧ (∀ x, 0 ≤ a x) ∧ 0 < t ∧
        ∀ᵐ x ∂ν, Integrable (fun y ↦ (mayerFun φ β x y).toReal * Real.exp (a y)) ν ∧
          (z : ℝ) * Real.exp t * (∫ y, (mayerFun φ β x y).toReal * Real.exp (a y) ∂ν) ≤ a x := by
  have hofR (x y : S) : ENNReal.ofReal ((mayerFun φ β x y).toReal * Real.exp (a y)) =
      mayerFun φ β x y * ENNReal.ofReal (Real.exp (a y)) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (mayerFun_ne_top φ β x y)]
  refine ⟨fun hj ↦ ⟨hj.1, hj.2.1, hj.2.2.1, ?_⟩,
    fun ⟨ha_m, ha_nn, ht, hae⟩ ↦ ⟨ha_m, ha_nn, ht, hae.mono fun x ⟨hint, hle⟩ ↦ ?_⟩⟩
  · filter_upwards [hj.2.2.2, hj.ae_lintegral_mayerFun_mul_exp_lt_top hz] with x hx hfin
    have hnn (y : S) : 0 ≤ (mayerFun φ β x y).toReal * Real.exp (a y) := by positivity
    have hint : Integrable (fun y ↦ (mayerFun φ β x y).toReal * Real.exp (a y)) ν :=
      ⟨((ENNReal.measurable_toReal.comp (measurable_mayerFun_left hφ_meas β x)).mul
        (Real.continuous_exp.measurable.comp hj.1)).aestronglyMeasurable, by
        simpa [HasFiniteIntegral, Real.eNorm_of_nonneg (hnn _), hofR] using hfin⟩
    refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff (hj.2.1 x)).mp ?_⟩
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul z.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
    exact (congrArg _ (lintegral_congr fun y ↦ hofR x y)).trans_le hx
  · rw [show ∫⁻ y, mayerFun φ β x y * ENNReal.ofReal (Real.exp (a y)) ∂ν =
        ENNReal.ofReal (∫ y, (mayerFun φ β x y).toReal * Real.exp (a y) ∂ν) by
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)]
      exact lintegral_congr fun y ↦ (hofR x y).symm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul z.coe_nonneg, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hle

/-- **Uniform Ruelle threshold reduction**: if `∫⁻ y, mayerFun φ β x y ∂ν ≤ C` for `ν`-a.e. `x`
with `(z : ℝ≥0∞) * C < ENNReal.ofReal (Real.exp (-1))`, then a constant weight `a₀ ≥ 0` and
`t > 0` satisfy `SatisfiesJansenClusterBound`. -/
theorem exists_const_satisfiesJansenClusterBound_of_mul_lt_exp_neg_one {ν : Measure S}
    {φ : S → S → ℝ≥0∞} (hφ_meas : Measurable (Function.uncurry φ)) {z β : ℝ≥0} {C : ℝ≥0∞}
    (hC : ∀ᵐ x ∂ν, ∫⁻ y, mayerFun φ β x y ∂ν ≤ C)
    (hbound : (z : ℝ≥0∞) * C < ENNReal.ofReal (Real.exp (-1))) :
    ∃ (a₀ t : ℝ), 0 ≤ a₀ ∧ 0 < t ∧ SatisfiesJansenClusterBound ν φ z β (fun _ ↦ a₀) t := by
  by_cases hz : z = 0
  · subst hz; exact ⟨0, 1, le_rfl, zero_lt_one,
      satisfiesJansenClusterBound_zero_activity ν φ β measurable_const (fun _ ↦ le_rfl) zero_lt_one⟩
  · have hz_pos : (0 : ℝ) < (z : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hz)
    have hC_lt : C < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
      rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hz)] at hbound
      exact not_top_lt (hbound.trans ENNReal.ofReal_lt_top)
    by_cases hC0 : C = 0
    · exact ⟨0, 1, le_rfl, zero_lt_one, satisfiesJansenClusterBound_const hφ_meas le_rfl
        zero_lt_one (hC.mono fun _ hx ↦ by rw [hC0, nonpos_iff_eq_zero] at hx; simp [hx])⟩
    · have hCr_pos : 0 < C.toReal := ENNReal.toReal_pos hC0 hC_lt.ne
      have hzC_lt : (z : ℝ) * C.toReal < Real.exp (-1) :=
        (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos (-1))).mp <| by
          rwa [ENNReal.ofReal_mul z.coe_nonneg, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_toReal hC_lt.ne]
      have hp_pos : 0 < (z : ℝ) * C.toReal * Real.exp 1 := by positivity
      let t : ℝ := -Real.log ((z : ℝ) * C.toReal * Real.exp 1)
      have ht : 0 < t := neg_pos.mpr (Real.log_neg hp_pos
        ((mul_lt_mul_of_pos_right hzC_lt (Real.exp_pos 1)).trans_eq (by rw [← Real.exp_add]; simp)))
      refine ⟨1, t, zero_le_one, ht, satisfiesJansenClusterBound_const hφ_meas zero_le_one ht
        (hC.mono fun x hx ↦ (mul_le_mul_right hx _).trans_eq ?_)⟩
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal hC_lt.ne,
        ← ENNReal.ofReal_mul z.coe_nonneg, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [Real.exp_add, show Real.exp t = ((z : ℝ) * C.toReal * Real.exp 1)⁻¹ by
        dsimp only [t]; rw [Real.exp_neg, Real.exp_log hp_pos]]
      field_simp [hz_pos.ne', hCr_pos.ne', (Real.exp_pos 1).ne']
end JansenClusterCondition

/-! ### Finite tuple configurations and correlation densities -/

section TupleConfigAndCorrelation

/-- Finite point configuration formed by the range of an `m`-tuple `t : Fin m → S`. -/
def PointConfig.ofTuple {S : Type*} [Bornology S] {m : ℕ} (t : Fin m → S) : PointConfig S :=
  ⟨range t, IsLocallyFiniteSet.of_finite (Set.finite_range t)⟩

theorem PointConfig.ofTuple_def {S : Type*} [Bornology S] {m : ℕ} (t : Fin m → S) :
    PointConfig.ofTuple t = ⟨range t, IsLocallyFiniteSet.of_finite (Set.finite_range t)⟩ := (rfl)

@[simp, grind =] theorem PointConfig.pts_ofTuple {S : Type*} [Bornology S] {m : ℕ}
    (t : Fin m → S) : (PointConfig.ofTuple t).pts = range t := (rfl)

/-- Measurability of `PointConfig.ofTuple : (Fin m → S) → PointConfig S`. -/
theorem measurable_ofTuple {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S]
    [BorelSpace S] : ∀ m : ℕ, Measurable (PointConfig.ofTuple : (Fin m → S) → PointConfig S)
  | 0 => by
    convert (measurable_const (a := (PointConfig.empty : PointConfig S))) using 1
    ext t x; simp [range_eq_empty]
  | m + 1 => by
    convert measurable_insertPt_pair.comp ((measurable_pi_apply (Fin.last m)).prodMk
      ((measurable_ofTuple m).comp (show Measurable (Fin.init : (Fin (m + 1) → S) → Fin m → S) from
        Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc))) using 1
    ext u y; simp [show range u = insert (u (Fin.last m)) (range (Fin.init u)) by
      conv_lhs => rw [← Fin.snoc_init_self u]; exact Fin.range_snoc _ _]

section CorrelationDefs
variable {S : Type*} [Bornology S] [MeasurableSpace S]
/-- The `m`-point correlation density `ρ_P^{(m)}(t)` in `ℝ≥0∞` of a measure `P` on `PointConfig S`
for pair potential `φ`, activity `z : ℝ≥0`, and inverse temperature `β : ℝ≥0`. -/
def correlationDensity (φ : S → S → ℝ≥0∞) (z β : ℝ≥0) (P : Measure (PointConfig S)) {m : ℕ}
    (t : Fin m → S) : ℝ≥0∞ :=
  (z : ℝ≥0∞) ^ m * ∫⁻ ω, expNegENNReal ((β : ℝ≥0∞) *
    (tupleInternalEnergy φ t + ∑ i : Fin m, insertionPairEnergy φ (t i) ω)) ∂P

theorem correlationDensity_def (φ : S → S → ℝ≥0∞) (z β : ℝ≥0) (P : Measure (PointConfig S))
    {m : ℕ} (t : Fin m → S) :
    correlationDensity φ z β P t =
      (z : ℝ≥0∞) ^ m * ∫⁻ ω, expNegENNReal ((β : ℝ≥0∞) *
        (tupleInternalEnergy φ t + ∑ i : Fin m, insertionPairEnergy φ (t i) ω)) ∂P := (rfl)

@[simp, grind =] theorem correlationDensity_zero (φ : S → S → ℝ≥0∞) (z β : ℝ≥0)
    (P : Measure (PointConfig S)) [IsProbabilityMeasure P] (t : Fin 0 → S) :
    correlationDensity φ z β P t = 1 := by simp [correlationDensity_def]

theorem correlationDensity_zero_activity (φ : S → S → ℝ≥0∞) (β : ℝ≥0)
    (P : Measure (PointConfig S)) {m : ℕ} (hm : m ≠ 0) (t : Fin m → S) :
    correlationDensity φ 0 β P t = 0 := by simp [correlationDensity_def, zero_pow hm]

/-- **Ruelle correlation bound**: `correlationDensity φ z β P t ≤ z ^ m` for every probability
measure `P` and nonnegative pair potential `φ`. -/
theorem correlationDensity_le_pow (φ : S → S → ℝ≥0∞) (z β : ℝ≥0) (P : Measure (PointConfig S))
    [IsProbabilityMeasure P] {m : ℕ} (t : Fin m → S) :
    correlationDensity φ z β P t ≤ (z : ℝ≥0∞) ^ m :=
  (mul_le_mul_right ((lintegral_mono fun _ ↦ expNegENNReal_le_one _).trans (by simp)) _).trans_eq
    (mul_one _)

theorem correlationDensity_ne_top (φ : S → S → ℝ≥0∞) (z β : ℝ≥0) (P : Measure (PointConfig S))
    [IsProbabilityMeasure P] {m : ℕ} (t : Fin m → S) : correlationDensity φ z β P t ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) (correlationDensity_le_pow φ z β P t)

theorem toReal_correlationDensity_le_pow (φ : S → S → ℝ≥0∞) (z β : ℝ≥0)
    (P : Measure (PointConfig S)) [IsProbabilityMeasure P] {m : ℕ} (t : Fin m → S) :
    (correlationDensity φ z β P t).toReal ≤ (z : ℝ) ^ m := by
  simpa [ENNReal.toReal_pow] using ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.coe_ne_top)
    (correlationDensity_le_pow φ z β P t)
end CorrelationDefs

section CorrelationMeas
variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
private lemma measurable_tupleBoltzmann_ce {φ : S → S → ℝ≥0∞}
    (hφ_meas : Measurable (Function.uncurry φ)) (β : ℝ≥0) (m : ℕ) :
    Measurable fun p : (Fin m → S) × PointConfig S ↦ expNegENNReal ((β : ℝ≥0∞) *
      (tupleInternalEnergy φ p.1 + ∑ i : Fin m, insertionPairEnergy φ (p.1 i) p.2)) :=
  measurable_expNegENNReal.comp (measurable_const.mul
    (((measurable_tupleInternalEnergy hφ_meas m).comp measurable_fst).add
      (Finset.measurable_sum _ fun i _ ↦ (measurable_insertionPairEnergy hφ_meas).comp
        (show Measurable fun p : (Fin m → S) × PointConfig S ↦ (p.1 i, p.2) from
          ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd))))

/-- Joint measurability of `correlationDensity φ z β P` on `Fin m → S`. -/
theorem measurable_correlationDensity {φ : S → S → ℝ≥0∞}
    (hφ_meas : Measurable (Function.uncurry φ)) (z β : ℝ≥0) (P : Measure (PointConfig S))
    [SFinite P] (m : ℕ) : Measurable fun t : Fin m → S ↦ correlationDensity φ z β P t :=
  measurable_const.mul (measurable_tupleBoltzmann_ce hφ_meas β m).lintegral_prod_right'

/-- For any GNZ measure `P`, `correlationDensity φ z β P` is the `m`-point factorial moment
density with respect to `Measure.pi (fun _ : Fin m ↦ ν)`. -/
theorem SatisfiesGNZ.lintegral_tsum_distinctTuples_eq_correlationDensity [ProperSpace S]
    {ν : Measure S} [SigmaFinite ν] {φ : S → S → ℝ≥0∞} (hφ : IsSymmetricPairPotential φ)
    (hφ_meas : Measurable (Function.uncurry φ)) {z β : ℝ≥0} {P : Measure (PointConfig S)}
    (hP : SatisfiesGNZ ν φ z β P) (m : ℕ) {g : (Fin m → S) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, (∑' t : distinctTuples m ω.pts, g t.1) ∂P =
      ∫⁻ t : Fin m → S, g t * correlationDensity φ z β P t ∂Measure.pi (fun _ : Fin m ↦ ν) := by
  have := hP.isProbabilityMeasure; have hb := measurable_tupleBoltzmann_ce hφ_meas β m
  rw [hP.lintegral_tsum_distinctTuples_eq hφ hφ_meas m (F := fun p ↦ g p.1)
    (hg.comp measurable_fst)]
  rw [← lintegral_const_mul _ (show Measurable fun t ↦ ∫⁻ ω, g t * expNegENNReal ((β : ℝ≥0∞) *
      (tupleInternalEnergy φ t + ∑ i : Fin m, insertionPairEnergy φ (t i) ω)) ∂P from
    ((hg.comp measurable_fst).mul hb).lintegral_prod_right')]
  refine lintegral_congr fun t ↦ ?_
  have hbt : Measurable fun ω : PointConfig S ↦ expNegENNReal ((β : ℝ≥0∞) *
      (tupleInternalEnergy φ t + ∑ i : Fin m, insertionPairEnergy φ (t i) ω)) :=
    hb.comp ((measurable_const (a := t)).prodMk measurable_id)
  rw [lintegral_const_mul (g t) hbt, correlationDensity_def]; ring
end CorrelationMeas
end TupleConfigAndCorrelation

/-! ### Private tuple, product-measure, and inclusion–exclusion helpers -/

section PrivateHelpers

private lemma norm_altFac_mul (k : ℕ) (x : ℝ) :
    ‖((-1 : ℝ) ^ k / (k.factorial : ℝ)) * x‖ = |x| / (k.factorial : ℝ) := by
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_nonneg (Nat.cast_nonneg _), one_div, inv_mul_eq_div]

private lemma enorm_altFac_mul_toReal_le (k : ℕ) (a : ℝ≥0∞) :
    ‖((-1 : ℝ) ^ k / (k.factorial : ℝ)) * a.toReal‖ₑ ≤ (k.factorial : ℝ≥0∞)⁻¹ * a := by
  rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs, norm_altFac_mul,
    abs_of_nonneg ENNReal.toReal_nonneg, div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)), ENNReal.ofReal_natCast]
  exact mul_le_mul_right ENNReal.ofReal_toReal_le _

private lemma tsum_inv_factorial_mul_pow_ne_top {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    (∑' k : ℕ, (k.factorial : ℝ≥0∞)⁻¹ * c ^ k) ≠ ⊤ :=
  ne_top_of_le_ne_top (by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (Real.summable_pow_div_factorial c.toReal)]
    exact ENNReal.ofReal_ne_top) (tsum_le_tsum fun k ↦ le_of_eq <| by
      rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)),
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc,
        ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul])

private def equivRange {S : Type*} {m : ℕ} {t : Fin m → S} (ht : Function.Injective t) :
    Fin m ≃ range t :=
  Equiv.ofBijective (fun i ↦ ⟨t i, ⟨i, rfl⟩⟩)
    ⟨fun _ _ h ↦ ht (congrArg Subtype.val h), fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩

private lemma tsum_distinctTuples_zero {S : Type*} (A : Set S) (f : distinctTuples 0 A → ℝ≥0∞) :
    (∑' u : distinctTuples 0 A, f u) = f ⟨Fin.elim0, by simp [distinctTuples_zero]⟩ :=
  tsum_eq_single _ fun _ hu ↦ False.elim (hu (Subtype.ext (funext fun i ↦ Fin.elim0 i)))

private lemma tsum_distinctTuples_mono {S : Type*} {A B : Set S} (hAB : A ⊆ B) (k : ℕ)
    (g : (Fin k → S) → ℝ≥0∞) :
    (∑' u : distinctTuples k A, g u.1) ≤ ∑' u : distinctTuples k B, g u.1 := by
  rw [tsum_subtype _ g, tsum_subtype _ g]
  exact tsum_le_tsum fun u ↦
    Set.indicator_le_indicator_of_subset (distinctTuples_mono k hAB) (fun _ ↦ bot_le) u

private lemma measurable_snoc_pair {α S : Type*} [MeasurableSpace α] [MeasurableSpace S] {m : ℕ}
    {u : α → Fin m → S} {v : α → S} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a : α ↦ Fin.snoc (α := fun _ ↦ S) (u a) (v a) :=
  Measurable.of_eval fun j ↦ Fin.eq_castSucc_or_eq_last j |>.elim
    (fun ⟨i, hi⟩ ↦ by
      subst hi; simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp hu)
    (fun hj ↦ by subst hj; simp only [Fin.snoc_last]; exact hv)

private lemma measurable_tsum_pts_prod_ce (X : Type*) [MeasurableSpace X] {S : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S] {g : X × S → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun p : X × PointConfig S ↦ ∑' y : p.2.pts, g (p.1, y.1) := by
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne
    let A := disjointed fun k : ℕ ↦ Metric.closedBall x₀ (k : ℝ)
    have heq : (fun p : X × PointConfig S ↦ ∑' y : p.2.pts, g (p.1, y.1)) =
        fun p ↦ ∑' k : ℕ, ∑' y : ↑(p.2.pts ∩ A k), g (p.1, y.1) := funext fun ⟨a, ω⟩ ↦ by
      rw [tsum_subtype ω.pts (fun y ↦ g (a, y))]
      simp_rw [tsum_subtype (ω.pts ∩ A _) (fun y ↦ g (a, y))]; rw [tsum_comm]
      refine tsum_congr fun y ↦ ?_
      have ⟨k, hyk⟩ : ∃ k : ℕ, y ∈ A k := mem_iUnion.mp <| by
        rw [iUnion_disjointed]; exact mem_iUnion.mpr (exists_nat_ge (dist y x₀))
      rw [tsum_eq_single k fun n hn ↦ indicator_of_notMem (fun (h : y ∈ ω.pts ∩ A n) ↦
        Set.disjoint_left.mp (disjoint_disjointed (fun k : ℕ ↦ Metric.closedBall x₀ (k : ℝ)) hn)
          h.2 hyk) _]
      by_cases hyω : y ∈ ω.pts <;> simp [hyω, hyk]
    rw [heq]; exact Measurable.tsum fun k ↦ measurable_tsum_window_prod
      (Metric.isBounded_closedBall.subset (disjointed_subset _ k))
      (MeasurableSet.disjointed (fun _ ↦ measurableSet_closedBall) k) hg
  · have : IsEmpty S := not_nonempty_iff.mp hne
    convert (measurable_const : Measurable fun _ : X × PointConfig S ↦ (0 : ℝ≥0∞)) using 1
    ext ⟨_, _⟩; exact tsum_empty

private lemma measurable_tsum_distinctTuples_pts {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] (m : ℕ) :
    ∀ {k : ℕ} {F : (Fin k → S) × (Fin m → S) → ℝ≥0∞}, Measurable F →
      Measurable fun p : (Fin k → S) × PointConfig S ↦
        ∑' x : distinctTuples m p.2.pts, F (p.1, x.1) := by
  induction m with
  | zero =>
    intro k F hF
    convert hF.comp (measurable_fst.prodMk (measurable_const (a := Fin.elim0))) using 1
    ext ⟨a, ω⟩; simp [tsum_distinctTuples_zero]
  | succ m ih =>
    intro k F hF
    let F' : (Fin (k + 1) → S) × (Fin m → S) → ℝ≥0∞ :=
      fun q ↦ F (Fin.init q.1, Fin.snoc (α := fun _ ↦ S) q.2 (q.1 (Fin.last k)))
    have hF' : Measurable F' := hF.comp
      ((show Measurable fun q : (Fin (k + 1) → S) × (Fin m → S) ↦ Fin.init q.1 from
        Measurable.of_eval fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_fst).prodMk
        (measurable_snoc_pair measurable_snd ((measurable_pi_apply (Fin.last k)).comp
          measurable_fst)))
    let mapG : ((Fin k → S) × PointConfig S) × S → (Fin (k + 1) → S) × PointConfig S :=
      fun q ↦ (Fin.snoc (α := fun _ ↦ S) q.1.1 q.2, q.1.2.erasePt q.2)
    have hmapG : Measurable mapG :=
      (measurable_snoc_pair (measurable_fst.comp measurable_fst) measurable_snd).prodMk
        (measurable_erasePt_pair.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    have hG_eq : (fun q : ((Fin k → S) × PointConfig S) × S ↦
        ∑' x : distinctTuples m (q.1.2.erasePt q.2).pts,
          F (q.1.1, Fin.snoc (α := fun _ ↦ S) x.1 q.2)) =
        (fun r : (Fin (k + 1) → S) × PointConfig S ↦
          ∑' x : distinctTuples m r.2.pts, F' (r.1, x.1)) ∘ mapG := by
      ext ⟨⟨a, ω⟩, y⟩; refine tsum_congr fun x ↦ ?_
      dsimp only [F', mapG, Function.comp_apply]
      rw [show Fin.init (Fin.snoc (α := fun _ ↦ S) a y) = a from by ext i; simp [Fin.init],
        Fin.snoc_last]
    convert (measurable_tsum_pts_prod_ce ((Fin k → S) × PointConfig S)
      (hG_eq ▸ (ih hF').comp hmapG)).comp (measurable_id.prodMk measurable_snd) using 1
    ext ⟨a, ω⟩; exact tsum_distinctTuples_succ_eq ω (fun z _ ↦ F (a, z))

private lemma measurable_tsum_distinctTuples_only {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] (m : ℕ) {g : (Fin m → S) → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun ω : PointConfig S ↦ ∑' x : distinctTuples m ω.pts, g x.1 :=
  (measurable_tsum_distinctTuples_pts m (k := 0) (hg.comp measurable_snd)).comp
    ((measurable_const (a := Fin.elim0)).prodMk measurable_id)

private lemma pi_zero_eq_dirac {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    Measure.pi (fun _ : Fin 0 ↦ μ) = Measure.dirac Fin.elim0 :=
  Measure.pi_eq fun _ hs ↦ by simp [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]

private lemma measure_ne_top_of_isBounded {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] {ν : Measure S} [IsLocallyFiniteMeasure ν] {Λ : Set S}
    (hΛb : IsBounded Λ) : ν Λ ≠ ⊤ := by
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne; obtain ⟨r, hr⟩ := hΛb.subset_closedBall x₀
    exact ((measure_mono hr).trans_lt (isCompact_closedBall x₀ r).measure_lt_top).ne
  · have : IsEmpty S := not_nonempty_iff.mp hne; simp [eq_empty_of_isEmpty Λ]

private lemma insertionPairEnergy_ofTuple {S : Type*} [Bornology S] (φ : S → S → ℝ≥0∞) {m : ℕ}
    {t : Fin m → S} (ht : Function.Injective t) (x : S) :
    insertionPairEnergy φ x (PointConfig.ofTuple t) = ∑ i : Fin m, φ x (t i) := by
  rw [insertionPairEnergy_def, show (∑' y : (PointConfig.ofTuple t).pts, φ x y.1) =
    ∑' y : range t, φ x y.1 from rfl, ← (equivRange ht).tsum_eq, tsum_fintype]; rfl

private lemma tupleInternalEnergy_cons {S : Type*} (φ : S → S → ℝ≥0∞) {m : ℕ} (x₀ : S)
    (x : Fin m → S) :
    tupleInternalEnergy φ (Fin.cons x₀ x) =
      (∑ j : Fin m, φ x₀ (x j)) + tupleInternalEnergy φ x := by
  simp only [tupleInternalEnergy_def, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    ↓reduceIte, zero_add, Fin.succ_pos, Fin.not_lt_zero, Fin.succ_lt_succ_iff]

private lemma tupleInternalEnergy_append {S : Type*} (φ : S → S → ℝ≥0∞) {m k : ℕ}
    (x : Fin m → S) (u : Fin k → S) :
    tupleInternalEnergy φ (Fin.append x u) =
      tupleInternalEnergy φ x + (∑ j : Fin m, ∑ r : Fin k, φ (x j) (u r)) +
        tupleInternalEnergy φ u := by
  simp only [tupleInternalEnergy_def, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, add_lt_add_iff_left,
    show ∀ (i : Fin m) (r : Fin k), (i : ℕ) < m + r from fun i r ↦ by omega,
    show ∀ (r : Fin k) (j : Fin m), ¬ m + (r : ℕ) < j from fun r j ↦ by omega,
    ite_true, ite_false, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib, add_assoc]

private def finAppendMeasEquiv {S : Type*} [MeasurableSpace S] (m k : ℕ) :
    (Fin m → S) × (Fin k → S) ≃ᵐ (Fin (m + k) → S) where
  toFun p := Fin.append p.1 p.2
  invFun w := (fun i ↦ w (Fin.castAdd k i), fun j ↦ w (Fin.natAdd m j))
  left_inv _ := Prod.ext (funext fun i ↦ Fin.append_left _ _ i)
    (funext fun j ↦ Fin.append_right _ _ j)
  right_inv _ := funext fun i ↦ Fin.addCases (Fin.append_left _ _) (Fin.append_right _ _) i
  measurable_toFun := Measurable.of_eval fun i ↦ Fin.addCases
    (fun a ↦ by convert (measurable_pi_apply a).comp measurable_fst using 1; ext; simp)
    (fun b ↦ by convert (measurable_pi_apply b).comp measurable_snd using 1; ext; simp) i
  measurable_invFun :=
    (Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castAdd k i)).prodMk
    (Measurable.of_eval fun j ↦ measurable_pi_apply (Fin.natAdd m j))

private lemma measurePreserving_finAppend {S : Type*} [MeasurableSpace S] (ν : Measure S)
    [SigmaFinite ν] (m k : ℕ) :
    MeasurePreserving (finAppendMeasEquiv (S := S) m k)
      ((Measure.pi (fun _ : Fin m ↦ ν)).prod (Measure.pi (fun _ : Fin k ↦ ν)))
      (Measure.pi (fun _ : Fin (m + k) ↦ ν)) := by
  refine ⟨(finAppendMeasEquiv m k).measurable, Eq.symm (Measure.pi_eq fun s hs ↦ ?_)⟩
  rw [Measure.map_apply (finAppendMeasEquiv m k).measurable (MeasurableSet.univ_pi hs),
    show (finAppendMeasEquiv m k) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i : Fin m ↦ s (Fin.castAdd k i)) ×ˢ
        (Set.univ.pi fun j : Fin k ↦ s (Fin.natAdd m j)) by
      ext ⟨u, v⟩; simp only [mem_preimage, Set.mem_pi, mem_prod, finAppendMeasEquiv,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, mem_univ, forall_true_left]
      exact ⟨fun h ↦ ⟨fun i ↦ by simpa using h (Fin.castAdd k i),
          fun j ↦ by simpa using h (Fin.natAdd m j)⟩,
        fun ⟨hu, hv⟩ i ↦ Fin.addCases (fun a ↦ by simpa using hu a)
          (fun b ↦ by simpa using hv b) i⟩,
    Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_add]

private lemma lintegral_pi_prod_eq_pow {S : Type*} [MeasurableSpace S] (ν : Measure S)
    [SigmaFinite ν] {g : S → ℝ≥0∞} (hg : Measurable g) :
    ∀ k : ℕ, ∫⁻ u : Fin k → S, (∏ r : Fin k, g (u r)) ∂Measure.pi (fun _ : Fin k ↦ ν) =
      (∫⁻ y, g y ∂ν) ^ k
  | 0 => by simp [pi_zero_eq_dirac]
  | k + 1 => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ S) 0).symm
    have hm (n : ℕ) : Measurable fun u : Fin n → S ↦ ∏ r : Fin n, g (u r) :=
      Finset.measurable_prod _ fun r _ ↦ hg.comp (measurable_pi_apply r)
    rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ν) 0).symm.lintegral_comp
        (hm (k + 1)), lintegral_prod _ (show Measurable fun p : S × (Fin k → S) ↦
          ∏ r : Fin (k + 1), g (e p r) from (hm (k + 1)).comp e.measurable).aemeasurable]
    simp_rw [show ∀ y u, (∏ r : Fin (k + 1), g (e (y, u) r)) = g y * ∏ r : Fin k, g (u r) from
      fun _ _ ↦ Fin.prod_univ_succ _, lintegral_const_mul _ (hm k), lintegral_pi_prod_eq_pow ν hg k]
    rw [lintegral_mul_const _ hg, pow_succ']

private lemma tsum_distinctTuples_prod_le_pow {S : Type*} [Bornology S] (ω : PointConfig S)
    (g : S → ℝ≥0∞) :
    ∀ k : ℕ, (∑' u : distinctTuples k ω.pts, ∏ r : Fin k, g (u.1 r)) ≤ (∑' y : ω.pts, g y.1) ^ k
  | 0 => by rw [tsum_distinctTuples_zero]; simp
  | k + 1 => by
    rw [tsum_distinctTuples_succ_eq (m := k) ω (fun u _ ↦ ∏ r : Fin (k + 1), g (u r))]
    refine (tsum_le_tsum fun y : ω.pts ↦ ?_).trans_eq (by rw [ENNReal.tsum_mul_right, pow_succ'])
    simp_rw [show ∀ u : distinctTuples k (ω.erasePt y.1).pts,
        (∏ r : Fin (k + 1), g (Fin.snoc (α := fun _ ↦ S) u.1 y.1 r)) =
          g y.1 * ∏ r : Fin k, g (u.1 r) from fun u ↦ by
      rw [Fin.prod_univ_castSucc, Fin.snoc_last, mul_comm]; congr 1
      exact Finset.prod_congr rfl fun r _ ↦ by rw [Fin.snoc_castSucc], ENNReal.tsum_mul_left]
    gcongr
    exact (tsum_distinctTuples_mono (by rw [PointConfig.pts_erasePt]; exact sdiff_subset) k
      (fun u ↦ ∏ r : Fin k, g (u r))).trans (tsum_distinctTuples_prod_le_pow ω g k)

private lemma isEmpty_distinctTuples_of_card_lt {S : Type*} {A : Finset S} {k : ℕ}
    (hk : A.card < k) : IsEmpty (distinctTuples k (A : Set S)) :=
  ⟨fun u ↦ by
    have hu := mem_distinctTuples_iff.mp u.2
    have hle := Fintype.card_le_of_injective (fun i : Fin k ↦ (⟨u.1 i, hu.2 ⟨i, rfl⟩⟩ : A))
      fun _ _ h ↦ hu.1 (congrArg Subtype.val h)
    simp only [Fintype.card_fin, Fintype.card_coe] at hle; omega⟩

private lemma tsum_distinctTuples_prod_insert {S : Type*} (g : S → ℝ≥0∞) {a : S} {A : Set S}
    (ha : a ∉ A) (k : ℕ) :
    (∑' u : distinctTuples (k + 1) (insert a A), ∏ r : Fin (k + 1), g (u.1 r)) =
      (∑' u : distinctTuples (k + 1) A, ∏ r : Fin (k + 1), g (u.1 r)) +
        ((k + 1 : ℕ) : ℝ≥0∞) * g a * (∑' v : distinctTuples k A, ∏ r : Fin k, g (v.1 r)) := by
  classical
  let D := distinctTuples (k + 1) (insert a A)
  let D₀ : Set D := {u | a ∉ range u.1}; let D₁ : Set D := {u | a ∈ range u.1}
  rw [show (∑' u : D, ∏ r : Fin (k + 1), g (u.1 r)) =
      (∑' u : D₀, ∏ r : Fin (k + 1), g (u.1.1 r)) + (∑' u : D₁, ∏ r : Fin (k + 1), g (u.1.1 r)) by
    rw [tsum_subtype D₀ (fun u : D ↦ ∏ r : Fin (k + 1), g (u.1 r)),
      tsum_subtype D₁ (fun u : D ↦ ∏ r : Fin (k + 1), g (u.1 r)), ← tsum_add]
    exact tsum_congr fun u ↦ by
      by_cases h : a ∈ range u.1
      · rw [indicator_of_notMem (show u ∉ D₀ from not_not.mpr h),
          indicator_of_mem (show u ∈ D₁ from h), zero_add]
      · rw [indicator_of_mem (show u ∈ D₀ from h),
          indicator_of_notMem (show u ∉ D₁ from h), add_zero]]
  congr 1
  · exact (Equiv.tsum_eq ⟨fun u : distinctTuples (k + 1) A ↦
        ⟨⟨u.1, distinctTuples_mono (k + 1) (subset_insert a A) u.2⟩,
          fun h ↦ ha ((mem_distinctTuples_iff.mp u.2).2 h)⟩,
      fun u : D₀ ↦ ⟨u.1.1, mem_distinctTuples_iff.mpr ⟨(mem_distinctTuples_iff.mp u.1.2).1,
        fun _ hy ↦ ((mem_distinctTuples_iff.mp u.1.2).2 hy).elim (fun h ↦ (u.2 (h ▸ hy)).elim) id⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ fun u : D₀ ↦ ∏ r : Fin (k + 1), g (u.1.1 r)).symm
  · let e₁ : Fin (k + 1) × distinctTuples k A ≃ D₁ :=
      { toFun := fun p ↦ ⟨⟨Fin.insertNth (α := fun _ ↦ S) p.1 a p.2.1, by
          have hv := mem_distinctTuples_iff.mp p.2.2
          refine mem_distinctTuples_iff.mpr ⟨fun r s hrs ↦ ?_, by
            rintro _ ⟨r, rfl⟩; rcases Fin.eq_self_or_eq_succAbove p.1 r with rfl | ⟨r', rfl⟩
            · simp [Fin.insertNth_apply_same]
            · rw [Fin.insertNth_apply_succAbove]; exact Or.inr (hv.2 ⟨r', rfl⟩)⟩
          rcases Fin.eq_self_or_eq_succAbove p.1 r with rfl | ⟨r', rfl⟩ <;>
            rcases Fin.eq_self_or_eq_succAbove p.1 s with hs | ⟨s', rfl⟩
          · exact hs.symm
          · simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hrs
            exact (ha (hrs ▸ hv.2 ⟨s', rfl⟩)).elim
          · subst hs; simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hrs
            exact (ha (hrs.symm ▸ hv.2 ⟨r', rfl⟩)).elim
          · simp only [Fin.insertNth_apply_succAbove] at hrs
            exact congrArg p.1.succAbove (hv.1 hrs)⟩,
          ⟨p.1, Fin.insertNth_apply_same (α := fun _ ↦ S) p.1 a p.2.1⟩⟩
        invFun := fun u ↦ let hu := mem_distinctTuples_iff.mp u.1.2; let i := u.2.choose
          ⟨i, ⟨u.1.1 ∘ i.succAbove, mem_distinctTuples_iff.mpr
            ⟨hu.1.comp Fin.succAbove_right_injective, by
              rintro _ ⟨r', rfl⟩; rcases hu.2 ⟨i.succAbove r', rfl⟩ with h | hA
              · exact (Fin.succAbove_ne i r' (hu.1 (h.trans u.2.choose_spec.symm))).elim
              · exact hA⟩⟩⟩
        left_inv := fun ⟨i, v⟩ ↦ by
          have hch : (⟨i, Fin.insertNth_apply_same (α := fun _ ↦ S) i a v.1⟩ :
              a ∈ range (Fin.insertNth (α := fun _ ↦ S) i a v.1)).choose = i := by
            have hs := (⟨i, Fin.insertNth_apply_same (α := fun _ ↦ S) i a v.1⟩ :
              a ∈ range (Fin.insertNth (α := fun _ ↦ S) i a v.1)).choose_spec
            rcases Fin.eq_self_or_eq_succAbove i _ with h | ⟨j', hj⟩
            · exact h
            · rw [hj, Fin.insertNth_apply_succAbove] at hs
              exact (ha (hs ▸ (mem_distinctTuples_iff.mp v.2).2 ⟨j', rfl⟩)).elim
          exact Prod.ext hch (Subtype.ext (funext fun r' ↦ by
            dsimp only [Function.comp_apply]; rw [hch, Fin.insertNth_apply_succAbove]))
        right_inv := fun u ↦ Subtype.ext (Subtype.ext (funext fun r ↦ by
          dsimp only; rcases Fin.eq_self_or_eq_succAbove u.2.choose r with rfl | ⟨r', rfl⟩
          · rw [Fin.insertNth_apply_same, u.2.choose_spec]
          · rw [Fin.insertNth_apply_succAbove]; rfl)) }
    rw [← e₁.tsum_eq, tsum_prod']
    simp_rw [show ∀ (i : Fin (k + 1)) (v : distinctTuples k A),
        (∏ r : Fin (k + 1), g ((e₁ (i, v)).1.1 r)) = g a * ∏ r : Fin k, g (v.1 r) from
      fun i v ↦ by
        change (∏ r : Fin (k + 1), g (Fin.insertNth (α := fun _ ↦ S) i a v.1 r)) = _
        rw [Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same]
        congr 1; exact Finset.prod_congr rfl fun r _ ↦ by rw [Fin.insertNth_apply_succAbove],
      ENNReal.tsum_mul_left, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_assoc, mul_left_comm]

private lemma finset_prod_one_sub_eq_tsum_distinctTuples {S : Type*} [Bornology S] (g : S → ℝ≥0∞)
    (hg : ∀ x, g x ≤ 1) (A : Finset S) :
    (∏ y ∈ A, (1 - (g y).toReal)) =
      ∑' k : ℕ, ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
        (∑' u : distinctTuples k (A : Set S), ∏ r : Fin k, g (u.1 r)).toReal := by
  classical
  let c (B' : Finset S) (k : ℕ) : ℝ :=
    (∑' u : distinctTuples k (B' : Set S), ∏ r : Fin k, g (u.1 r)).toReal
  have hfin (B : Finset S) (k : ℕ) :
      (∑' u : distinctTuples k (B : Set S), ∏ r : Fin k, g (u.1 r)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.pow_ne_top (ne_top_of_le_ne_top (ENNReal.natCast_ne_top B.card)
      (by rw [show (∑' y : (⟨(B : Set S), IsLocallyFiniteSet.of_finite B.finite_toSet⟩ :
            PointConfig S).pts, g y.1) = ∑ y ∈ B, g y by
              rw [tsum_fintype]; exact Finset.sum_attach B g]
          exact (Finset.sum_le_sum fun y _ ↦ hg y).trans_eq (by simp))))
      (tsum_distinctTuples_prod_le_pow ⟨B, IsLocallyFiniteSet.of_finite B.finite_toSet⟩ g k)
  have hzero (B : Finset S) {k : ℕ} (hk : B.card < k) : c B k = 0 := by
    have := isEmpty_distinctTuples_of_card_lt hk; simp [c, tsum_empty]
  have htsum_eq (B : Finset S) (N : ℕ) (hN : B.card ≤ N) :
      (∑' k : ℕ, ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * c B k) =
        ∑ k ∈ Finset.range (N + 1), ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * c B k :=
    tsum_eq_sum fun k hk ↦ by rw [Finset.mem_range, not_lt] at hk; rw [hzero B (by omega), mul_zero]
  induction A using Finset.induction_on with
  | empty => exact (htsum_eq ∅ 0 le_rfl).symm ▸ by simp [c]
  | insert a B ha ih =>
    rw [Finset.prod_insert ha, ih]
    change (1 - (g a).toReal) * (∑' k : ℕ, ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * c B k) =
      ∑' k : ℕ, ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * c (insert a B) k
    rw [htsum_eq (insert a B) (B.card + 1) (by rw [Finset.card_insert_of_notMem ha]),
      htsum_eq B B.card le_rfl]
    conv_rhs => rw [Finset.sum_range_succ']
    rw [Finset.sum_congr rfl fun k _ ↦ show
        ((-1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) * c (insert a B) (k + 1) =
          ((-1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) * c B (k + 1) -
            (g a).toReal * (((-1 : ℝ) ^ k / (k.factorial : ℝ)) * c B k) by
      rw [show c (insert a B) (k + 1) = c B (k + 1) + ((k + 1 : ℕ) : ℝ) * (g a).toReal * c B k by
          dsimp only [c]; rw [Finset.coe_insert, tsum_distinctTuples_prod_insert g ha k,
            ENNReal.toReal_add (hfin B (k + 1)) (ENNReal.mul_ne_top (ENNReal.mul_ne_top
              (ENNReal.natCast_ne_top _) (ne_top_of_le_ne_top ENNReal.one_ne_top (hg a)))
              (hfin B k)), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast],
        mul_add]; congr 1
      rw [show ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) by
        rw [Nat.factorial_succ]; push_cast; rfl, pow_succ]
      field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)],
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    let f := fun k ↦ ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * c B k
    have h1 := Finset.sum_range_succ' f (B.card + 1)
    have h2 := Finset.sum_range_succ f (B.card + 1)
    simp only [f, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
      show c (insert a B) 0 = 1 by simp [c], show c B 0 = 1 by simp [c],
      hzero B (Nat.lt_succ_self B.card), mul_zero, add_zero] at h1 h2 ⊢
    linarith

private lemma tsum_eq_iSup_of_monotone_cover {α : Type*} {U : ℕ → Set α} (hmono : Monotone U)
    (hcov : ∀ x : α, ∃ n : ℕ, x ∈ U n) (f : α → ℝ≥0∞) :
    (∑' x : α, f x) = ⨆ n : ℕ, ∑' x : U n, f x.1 := by
  classical
  refine le_antisymm ?_ (iSup_le fun n ↦ by
    rw [tsum_subtype (U n) f]; exact tsum_le_tsum fun x ↦ indicator_le_self (U n) f x)
  rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
  let n : ℕ := s.sup fun x ↦ (hcov x).choose
  let e : s ↪ U n := ⟨fun x ↦ ⟨x.1, hmono (Finset.le_sup (f := fun x ↦ (hcov x).choose) x.2)
    (hcov x.1).choose_spec⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun z : U n ↦ z.1) h)⟩
  exact (show ∑ x ∈ s, f x = ∑ x ∈ Finset.univ.map e, f x.1 by
    rw [Finset.sum_map]; exact (Finset.sum_attach s f).symm).trans_le
    ((sum_le_tsum _).trans (le_iSup (fun m : ℕ ↦ ∑' x : U m, f x.1) n))

private lemma toReal_insertionBoltzmannFactor_eq_tsum_distinctTuples {S : Type*} [MetricSpace S]
    (φ : S → S → ℝ≥0∞) (β : ℝ≥0) (x₀ : S) (ω : PointConfig S)
    (hfin : (∑' y : ω.pts, mayerFun φ β x₀ y.1) < ⊤) :
    (insertionBoltzmannFactor φ β x₀ ω).toReal =
      ∑' k : ℕ, ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
        (∑' u : distinctTuples k ω.pts, ∏ r : Fin k, mayerFun φ β x₀ (u.1 r)).toReal := by
  let B (n : ℕ) : Set S := ω.pts ∩ Metric.closedBall x₀ (n : ℝ)
  let A (n : ℕ) : Finset S :=
    (ω.finite_inter (Metric.isBounded_closedBall (x := x₀) (r := n))).toFinset
  have hA_coe (n : ℕ) : (A n : Set S) = B n := Set.Finite.coe_toFinset _
  have hB_mono : Monotone B := fun _ _ hmn ↦
    inter_subset_inter_right _ (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn))
  have hterm_eq (n : ℕ) :
      (expNegENNReal ((β : ℝ≥0∞) * ∑' y : B n, φ x₀ y.1)).toReal =
      ∑' k : ℕ, ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
        (∑' u : distinctTuples k (B n), ∏ r : Fin k, mayerFun φ β x₀ (u.1 r)).toReal := by
    rw [show (∑' y : B n, φ x₀ y.1) = ∑ y ∈ A n, φ x₀ y by
        rw [← hA_coe n, tsum_fintype]; exact Finset.sum_attach (A n) (fun y ↦ φ x₀ y),
      Finset.mul_sum, expNegENNReal_finset_sum, ENNReal.toReal_prod]
    simp_rw [show ∀ y : S, (expNegENNReal ((β : ℝ≥0∞) * φ x₀ y)).toReal =
        1 - (mayerFun φ β x₀ y).toReal from fun y ↦ by
      rw [mayerFun_def, ENNReal.toReal_sub_of_le (expNegENNReal_le_one _) ENNReal.one_ne_top,
        ENNReal.toReal_one]; ring]
    rw [finset_prod_one_sub_eq_tsum_distinctTuples (mayerFun φ β x₀) (mayerFun_le_one φ β x₀) (A n)]
    exact tsum_congr fun k ↦ by rw [hA_coe n]
  have hlim_lhs : Tendsto (fun n : ℕ ↦ (expNegENNReal ((β : ℝ≥0∞) * ∑' y : B n, φ x₀ y.1)).toReal)
      atTop (𝓝 (insertionBoltzmannFactor φ β x₀ ω).toReal) := by
    rw [insertionBoltzmannFactor_def]
    refine (ENNReal.continuousAt_toReal (expNegENNReal_ne_top _)).tendsto.comp
      ((continuous_expNegENNReal.comp (ENNReal.continuous_const_mul
        ENNReal.coe_ne_top)).continuousAt.tendsto.comp ?_)
    rw [show insertionPairEnergy φ x₀ ω = ⨆ n : ℕ, ∑' y : B n, φ x₀ y.1 by
      rw [insertionPairEnergy_def, tsum_eq_iSup_of_monotone_cover
        (U := fun n : ℕ ↦ {y : ω.pts | y.1 ∈ Metric.closedBall x₀ (n : ℝ)})
        (fun _ _ hmn _ hy ↦ Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn) hy)
        (fun y ↦ let ⟨n, hn⟩ := exists_nat_ge (dist y.1 x₀); ⟨n, Metric.mem_closedBall.mpr hn⟩)]
      exact iSup_congr fun n ↦
        (⟨fun y ↦ ⟨y.1.1, y.1.2, y.2⟩, fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
          {y : ω.pts | y.1 ∈ Metric.closedBall x₀ (n : ℝ)} ≃ B n).tsum_eq fun y ↦ φ x₀ y.1]
    exact tendsto_atTop_iSup fun _ _ hmn ↦ by
      rw [tsum_subtype _ (φ x₀), tsum_subtype _ (φ x₀)]
      exact tsum_le_tsum fun y ↦
        Set.indicator_le_indicator_of_subset (hB_mono hmn) (fun _ ↦ bot_le) y
  simp_rw [hterm_eq] at hlim_lhs
  refine tendsto_nhds_unique hlim_lhs (tendsto_tsum_of_dominated_convergence
    (Real.summable_pow_div_factorial (∑' y : ω.pts, mayerFun φ β x₀ y.1).toReal)
    (fun k ↦ tendsto_const_nhds.mul ((ENNReal.continuousAt_toReal (ne_top_of_le_ne_top
      (ENNReal.pow_ne_top hfin.ne)
      (tsum_distinctTuples_prod_le_pow ω (mayerFun φ β x₀) k))).tendsto.comp ?_))
    (Eventually.of_forall fun n k ↦ by
      rw [norm_altFac_mul, abs_of_nonneg ENNReal.toReal_nonneg]; gcongr
      simpa [ENNReal.toReal_pow] using ENNReal.toReal_mono (ENNReal.pow_ne_top hfin.ne)
        ((tsum_distinctTuples_mono (A := B n) inter_subset_left k
          (fun u ↦ ∏ r : Fin k, mayerFun φ β x₀ (u r))).trans
          (tsum_distinctTuples_prod_le_pow ω (mayerFun φ β x₀) k))))
  rw [show (∑' u : distinctTuples k ω.pts, ∏ r : Fin k, mayerFun φ β x₀ (u.1 r)) =
      ⨆ n : ℕ, ∑' u : distinctTuples k (B n), ∏ r : Fin k, mayerFun φ β x₀ (u.1 r) by
    rw [tsum_eq_iSup_of_monotone_cover
      (U := fun n : ℕ ↦ {u : distinctTuples k ω.pts |
        ∀ r : Fin k, u.1 r ∈ Metric.closedBall x₀ (n : ℝ)})
      (fun _ _ hmn _ hu r ↦ Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn) (hu r))
      (fun u ↦ let ⟨n, hn⟩ := exists_nat_ge (∑ r : Fin k, dist (u.1 r) x₀); ⟨n, fun r ↦
        Metric.mem_closedBall.mpr ((Finset.single_le_sum (fun _ _ ↦ dist_nonneg)
          (Finset.mem_univ r)).trans hn)⟩)]
    exact iSup_congr fun n ↦
      (⟨fun u ↦ ⟨u.1.1, mem_distinctTuples_iff.mpr ⟨(mem_distinctTuples_iff.mp u.1.2).1, by
          rintro _ ⟨r, rfl⟩; exact ⟨(mem_distinctTuples_iff.mp u.1.2).2 ⟨r, rfl⟩, u.2 r⟩⟩⟩,
        fun u ↦ ⟨⟨u.1, distinctTuples_mono k inter_subset_left u.2⟩, fun r ↦
          ((mem_distinctTuples_iff.mp u.2).2 ⟨r, rfl⟩).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        {u : distinctTuples k ω.pts | ∀ r : Fin k, u.1 r ∈ Metric.closedBall x₀ (n : ℝ)} ≃
          distinctTuples k (B n)).tsum_eq fun u ↦ ∏ r : Fin k, mayerFun φ β x₀ (u.1 r)]
  exact tendsto_atTop_iSup fun _ _ hmn ↦
    tsum_distinctTuples_mono (hB_mono hmn) k (fun u ↦ ∏ r : Fin k, mayerFun φ β x₀ (u r))

private lemma tsum_one_distinctTuples_eq_descFactorial {S : Type*} [Bornology S] :
    ∀ (k : ℕ) {B : Set S}, B.Finite →
      (∑' _ : distinctTuples k B, (1 : ℝ≥0∞)) = ((B.ncard.descFactorial k : ℕ) : ℝ≥0∞)
  | 0, _, _ => by rw [tsum_distinctTuples_zero]; simp
  | k + 1, B, hfin => by
    let ω : PointConfig S := ⟨B, IsLocallyFiniteSet.of_finite hfin⟩
    rw [show (∑' _ : distinctTuples (k + 1) B, (1 : ℝ≥0∞)) =
        ∑' _ : distinctTuples (k + 1) ω.pts, (1 : ℝ≥0∞) from rfl,
      tsum_distinctTuples_succ_eq (m := k) ω (fun _ _ ↦ (1 : ℝ≥0∞))]
    simp_rw [show ∀ y : ω.pts, (∑' _ : distinctTuples k (ω.erasePt y.1).pts, (1 : ℝ≥0∞)) =
        (((B.ncard - 1).descFactorial k : ℕ) : ℝ≥0∞) from fun y ↦ by
      rw [PointConfig.pts_erasePt, tsum_one_distinctTuples_eq_descFactorial k hfin.sdiff,
        Set.ncard_sdiff_singleton_of_mem y.2]]
    rw [show (∑' _ : ω.pts, (((B.ncard - 1).descFactorial k : ℕ) : ℝ≥0∞)) =
        (((B.ncard - 1).descFactorial k : ℕ) : ℝ≥0∞) * ∑' _ : B, (1 : ℝ≥0∞) by
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun _ ↦ (mul_one _).symm,
      ENNReal.tsum_set_one, ← hfin.cast_ncard_eq, ENat.toENNReal_coe, mul_comm, ← Nat.cast_mul]
    congr 1
    cases B.ncard with | zero => simp | succ n => exact (Nat.succ_descFactorial_succ n k).symm

private lemma tsum_const_distinctTuples {S : Type*} [Bornology S] {B : Set S} (hfin : B.Finite)
    (k : ℕ) (c : ℝ) : (∑' _ : distinctTuples k B, c) = (B.ncard.descFactorial k : ℝ) * c := by
  have := (finite_distinctTuples k hfin).to_subtype
  let _ := Fintype.ofFinite (distinctTuples k B)
  have hnat : Fintype.card (distinctTuples k B) = B.ncard.descFactorial k := by
    exact_mod_cast (by simpa [tsum_fintype] using tsum_one_distinctTuples_eq_descFactorial k hfin :
      (Fintype.card (distinctTuples k B) : ℝ≥0∞) = ((B.ncard.descFactorial k : ℕ) : ℝ≥0∞))
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hnat]

private lemma indicator_ncard_eq_tsum_distinctTuples {S : Type*} [Bornology S] {Λ : Set S}
    (hΛb : IsBounded Λ) (m : ℕ) (G : PointConfig S → ℝ) (ω : PointConfig S) :
    ({η : PointConfig S | (η.pts ∩ Λ).ncard = m}.indicator (fun η ↦ G (η.window Λ)) ω) =
      (m.factorial : ℝ)⁻¹ * ∑' k : ℕ, ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
        ∑' w : distinctTuples (m + k) (ω.pts ∩ Λ),
          G (PointConfig.ofTuple (w.1 ∘ Fin.castAdd k)) := by
  classical
  let A : Set S := ω.pts ∩ Λ; have hfin : A.Finite := ω.finite_inter hΛb
  have hsplit (k : ℕ) :
      (∑' w : distinctTuples (m + k) A, G (PointConfig.ofTuple (w.1 ∘ Fin.castAdd k))) =
        ((A.ncard - m).descFactorial k : ℝ) *
          ∑' t : distinctTuples m A, G (PointConfig.ofTuple t.1) := by
    let e : distinctTuples (m + k) A ≃
        Σ t : distinctTuples m A, distinctTuples k (A \ range t.1) :=
      { toFun := fun w ↦ let hw := mem_distinctTuples_iff.mp w.2
          ⟨⟨w.1 ∘ Fin.castAdd k, mem_distinctTuples_iff.mpr
            ⟨hw.1.comp (Fin.castAdd_injective m k), fun _ ⟨i, hi⟩ ↦ hw.2 ⟨Fin.castAdd k i, hi⟩⟩⟩,
           ⟨w.1 ∘ Fin.natAdd m, mem_distinctTuples_iff.mpr ⟨hw.1.comp (Fin.natAdd_injective k m),
            fun _ ⟨j, hj⟩ ↦ ⟨hw.2 ⟨Fin.natAdd m j, hj⟩, fun ⟨i, hi⟩ ↦ by
              have hval := congrArg Fin.val (hw.1 (hi.trans hj.symm))
              simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; omega⟩⟩⟩⟩
        invFun := fun ⟨t, u⟩ ↦ ⟨Fin.append t.1 u.1, by
          have ht := mem_distinctTuples_iff.mp t.2; have hu := mem_distinctTuples_iff.mp u.2
          refine mem_distinctTuples_iff.mpr ⟨fun a b ↦ Fin.addCases
            (fun i ↦ Fin.addCases (fun i' h ↦ congrArg _ (ht.1 (by simpa using h)))
              (fun j' h ↦ ((hu.2 ⟨j', rfl⟩).2 ⟨i, by simpa using h⟩).elim) b)
            (fun j ↦ Fin.addCases (fun i' h ↦ ((hu.2 ⟨j, rfl⟩).2 ⟨i', by simpa using h.symm⟩).elim)
              (fun j' h ↦ congrArg _ (hu.1 (by simpa using h))) b) a,
            by rintro _ ⟨a, rfl⟩; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a
               · rw [Fin.append_left]; exact ht.2 ⟨i, rfl⟩
               · rw [Fin.append_right]; exact (hu.2 ⟨j, rfl⟩).1⟩⟩
        left_inv := fun w ↦ Subtype.ext (funext fun a ↦
          Fin.addCases (Fin.append_left _ _) (Fin.append_right _ _) a)
        right_inv := fun ⟨t, u⟩ ↦ Sigma.ext (Subtype.ext (funext fun i ↦ Fin.append_left t.1 u.1 i))
          ((Subtype.heq_iff_coe_eq (fun _ ↦ by
            dsimp only; rw [show Fin.append t.1 u.1 ∘ Fin.castAdd k = t.1 from
              funext fun i ↦ Fin.append_left t.1 u.1 i])).mpr
            (funext fun j ↦ Fin.append_right t.1 u.1 j)) }
    have := (finite_distinctTuples (m + k) hfin).to_subtype
    have : Finite (Σ t : distinctTuples m A, distinctTuples k (A \ range t.1)) :=
      Finite.of_equiv _ e
    rw [← e.symm.tsum_eq, Summable.tsum_sigma' (fun t ↦ by
      have : Finite (distinctTuples k (A \ range t.1)) :=
        (finite_distinctTuples k (hfin.subset sdiff_subset)).to_subtype
      exact Summable.of_finite) Summable.of_finite]
    simp_rw [show ∀ (t : distinctTuples m A) (u : distinctTuples k (A \ range t.1)),
        G (PointConfig.ofTuple ((e.symm ⟨t, u⟩).1 ∘ Fin.castAdd k)) =
          G (PointConfig.ofTuple t.1) from fun t u ↦ by
        congr 2; ext i; exact Fin.append_left t.1 u.1 i,
      tsum_const_distinctTuples (hfin.subset sdiff_subset),
      show ∀ t : distinctTuples m A, (A \ range t.1).ncard = A.ncard - m from fun t ↦ by
        have ht := mem_distinctTuples_iff.mp t.2
        rw [Set.ncard_sdiff ht.2 (Set.finite_range t.1), ← image_univ,
          Set.ncard_image_of_injective univ ht.1, Set.ncard_univ, Nat.card_fin], tsum_mul_left]
  change _ = (m.factorial : ℝ)⁻¹ * ∑' k : ℕ, ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
    ∑' w : distinctTuples (m + k) A, G (PointConfig.ofTuple (w.1 ∘ Fin.castAdd k))
  simp_rw [hsplit, ← mul_assoc]; rw [tsum_mul_right]
  have hsum_r (r : ℕ) : (∑' k : ℕ, ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * (r.descFactorial k : ℝ)) =
      if r = 0 then (1 : ℝ) else 0 := by
    rw [tsum_eq_sum (s := Finset.range (r + 1)) fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk; rw [Nat.descFactorial_eq_zero_iff_lt.mpr hk]; simp]
    simp_rw [show ∀ k : ℕ, ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * (r.descFactorial k : ℝ) =
        (-1 : ℝ) ^ k * (r.choose k : ℝ) from fun k ↦ by
      rw [show (r.descFactorial k : ℝ) = (k.factorial : ℝ) * (r.choose k : ℝ) by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose r k]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]]
    rw [show ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ k * (r.choose k : ℝ) = ((-1 : ℝ) + 1) ^ r by
      rw [add_pow]; exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one], neg_add_cancel]
    cases r <;> simp
  rw [hsum_r]; by_cases hcm : A.ncard = m
  · rw [indicator_of_mem (show ω ∈ {η : PointConfig S | (η.pts ∩ Λ).ncard = m} from hcm)]
    simp only [show A.ncard - m = 0 by omega, ↓reduceIte, one_mul]
    simp_rw [show ∀ t : distinctTuples m A, PointConfig.ofTuple t.1 = ω.window Λ from fun t ↦
      let ht := mem_distinctTuples_iff.mp t.2; PointConfig.ext <| by
        rw [PointConfig.pts_ofTuple, PointConfig.pts_window]
        exact Set.eq_of_subset_of_ncard_le ht.2 (by
          rw [hcm, ← image_univ, Set.ncard_image_of_injective univ ht.1, Set.ncard_univ,
            Nat.card_fin]) hfin]
    rw [tsum_const_distinctTuples hfin, hcm, Nat.descFactorial_self, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_mul]
  · rw [indicator_of_notMem (show ω ∉ {η : PointConfig S | (η.pts ∩ Λ).ncard = m} from hcm)]
    by_cases hlt : A.ncard < m
    · have : IsEmpty (distinctTuples m A) := hfin.coe_toFinset ▸ isEmpty_distinctTuples_of_card_lt
        (by rwa [← Set.ncard_coe_finset, hfin.coe_toFinset])
      simp [tsum_empty]
    · simp [show A.ncard - m ≠ 0 by omega]
end PrivateHelpers

/-! ### Kirkwood–Salsburg integral equations and contraction uniqueness -/

section KirkwoodSalsburg
variable {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]

omit [ProperSpace S] in
private lemma measurable_prod_boltzmann {φ : S → S → ℝ≥0∞}
    (hφ_meas : Measurable (Function.uncurry φ)) (β : ℝ≥0) {m : ℕ} (x : Fin m → S) :
    Measurable fun ω : PointConfig S ↦ ∏ j : Fin m, insertionBoltzmannFactor φ β (x j) ω :=
  Finset.measurable_prod _ fun j _ ↦ (measurable_insertionBoltzmannFactor hφ_meas β).comp
    ((measurable_const (a := x j)).prodMk measurable_id)

omit [ProperSpace S] [MeasurableSpace S] [BorelSpace S] in
private lemma prod_boltzmann_eq_expNeg {φ : S → S → ℝ≥0∞} (β : ℝ≥0) {m : ℕ} (x : Fin m → S)
    (ω : PointConfig S) :
    (∏ j : Fin m, insertionBoltzmannFactor φ β (x j) ω) =
      expNegENNReal ((β : ℝ≥0∞) * ∑ j : Fin m, insertionPairEnergy φ (x j) ω) := by
  rw [Finset.mul_sum, expNegENNReal_finset_sum]; simp only [insertionBoltzmannFactor_def]

private lemma lintegral_distinctTuples_mayer_mul_boltzmann {ν : Measure S} [SigmaFinite ν]
    {φ : S → S → ℝ≥0∞} (hφ : IsSymmetricPairPotential φ)
    (hφ_meas : Measurable (Function.uncurry φ)) {z β : ℝ≥0} {P : Measure (PointConfig S)}
    (hP : SatisfiesGNZ ν φ z β P) (x₀ : S) {m : ℕ} (x : Fin m → S) (k : ℕ) :
    (z : ℝ≥0∞) ^ m * expNegENNReal ((β : ℝ≥0∞) * tupleInternalEnergy φ x) *
      ∫⁻ ω, (∑' u : distinctTuples k ω.pts, ∏ r : Fin k, mayerFun φ β x₀ (u.1 r)) *
        (∏ j : Fin m, insertionBoltzmannFactor φ β (x j) ω) ∂P =
      ∫⁻ u : Fin k → S, (∏ r : Fin k, mayerFun φ β x₀ (u r)) *
        correlationDensity φ z β P (Fin.append x u) ∂Measure.pi (fun _ : Fin k ↦ ν) := by
  have := hP.isProbabilityMeasure; have hm_x₀ := measurable_mayerFun_left hφ_meas β x₀
  let W (ω : PointConfig S) : ℝ≥0∞ := ∏ j : Fin m, insertionBoltzmannFactor φ β (x j) ω
  have hW_m : Measurable W := measurable_prod_boltzmann hφ_meas β x
  let F_k : (Fin k → S) × PointConfig S → ℝ≥0∞ := fun p ↦
    (∏ r : Fin k, mayerFun φ β x₀ (p.1 r)) *
      expNegENNReal ((β : ℝ≥0∞) * ∑ j : Fin m, ∑ r : Fin k, φ (x j) (p.1 r)) * W p.2
  have hF_k : Measurable F_k :=
    ((Finset.measurable_prod _ fun r _ ↦ hm_x₀.comp
        ((measurable_pi_apply r).comp measurable_fst)).mul
      (measurable_expNegENNReal.comp (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
        Finset.measurable_sum _ fun r _ ↦ hφ_meas.comp ((measurable_const (a := x j)).prodMk
          ((measurable_pi_apply r).comp measurable_fst)))))).mul (hW_m.comp measurable_snd)
  rw [show ∫⁻ ω, (∑' u : distinctTuples k ω.pts, ∏ r : Fin k, mayerFun φ β x₀ (u.1 r)) * W ω ∂P =
      ∫⁻ ω, (∑' u : distinctTuples k ω.pts, F_k (u.1, ω.eraseSet (range u.1))) ∂P by
    refine lintegral_congr fun ω ↦ ?_; rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun u ↦ ?_; have hu := mem_distinctTuples_iff.mp u.2
    have hunion : (ω.eraseSet (range u.1)).union (PointConfig.ofTuple u.1) = ω := by
      ext v; simp only [PointConfig.pts_union, PointConfig.pts_eraseSet, PointConfig.pts_ofTuple,
        mem_union, Set.mem_sdiff]
      exact ⟨fun h ↦ h.elim And.left fun hv ↦ hu.2 hv,
        fun hv ↦ (Classical.em (v ∈ range u.1)).elim Or.inr fun h' ↦ Or.inl ⟨hv, h'⟩⟩
    dsimp only [F_k]; rw [mul_assoc]; congr 1
    dsimp only [W]; rw [Finset.mul_sum, expNegENNReal_finset_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_; conv_lhs => rw [← hunion]
    rw [insertionBoltzmannFactor_def, insertionPairEnergy_union_disjoint φ (x j) (by
        rw [PointConfig.pts_eraseSet, PointConfig.pts_ofTuple]; exact disjoint_sdiff_left),
      insertionPairEnergy_ofTuple φ hu.1 (x j), mul_add, expNegENNReal_add, mul_comm,
      insertionBoltzmannFactor_def],
    hP.lintegral_tsum_distinctTuples_eq hφ hφ_meas k hF_k]
  have hb := measurable_tupleBoltzmann_ce hφ_meas β k
  rw [← mul_assoc, mul_comm ((z : ℝ≥0∞) ^ m * _), ← mul_assoc,
    ← lintegral_const_mul _ (show Measurable fun u : Fin k → S ↦ ∫⁻ ω, F_k (u, ω) *
      expNegENNReal ((β : ℝ≥0∞) *
        (tupleInternalEnergy φ u + ∑ i : Fin k, insertionPairEnergy φ (u i) ω)) ∂P from
      (hF_k.mul hb).lintegral_prod_right')]
  refine lintegral_congr fun u ↦ ?_; rw [correlationDensity_def, pow_add]
  have hη_m : Measurable fun η : PointConfig S ↦ expNegENNReal ((β : ℝ≥0∞) *
      (tupleInternalEnergy φ (Fin.append x u) +
        ∑ i : Fin (m + k), insertionPairEnergy φ (Fin.append x u i) η)) :=
    (measurable_tupleBoltzmann_ce hφ_meas β (m + k)).comp
      ((measurable_const (a := Fin.append x u)).prodMk measurable_id)
  have hc_m : Measurable fun η : PointConfig S ↦ F_k (u, η) * expNegENNReal ((β : ℝ≥0∞) *
      (tupleInternalEnergy φ u + ∑ i : Fin k, insertionPairEnergy φ (u i) η)) :=
    (hF_k.mul hb).comp ((measurable_const (a := u)).prodMk measurable_id)
  rw [← mul_assoc (∏ r : Fin k, mayerFun φ β x₀ (u r)),
    mul_comm (∏ r : Fin k, mayerFun φ β x₀ (u r)), mul_assoc ((z : ℝ≥0∞) ^ m * _),
    ← lintegral_const_mul _ hη_m,
    show (z : ℝ≥0∞) ^ k * (z : ℝ≥0∞) ^ m * expNegENNReal ((β : ℝ≥0∞) * tupleInternalEnergy φ x) =
      ((z : ℝ≥0∞) ^ m * (z : ℝ≥0∞) ^ k) * expNegENNReal ((β : ℝ≥0∞) * tupleInternalEnergy φ x) by
        ring,
    mul_assoc ((z : ℝ≥0∞) ^ m * (z : ℝ≥0∞) ^ k), ← lintegral_const_mul _ hc_m]
  congr 1; refine lintegral_congr fun η ↦ ?_; dsimp only [F_k, W]
  rw [tupleInternalEnergy_append, Fin.sum_univ_add]; simp_rw [Fin.append_left, Fin.append_right]
  rw [prod_boltzmann_eq_expNeg β x η, mul_left_comm (expNegENNReal _),
    mul_assoc (∏ r : Fin k, mayerFun φ β x₀ (u r)), mul_assoc (∏ r : Fin k, mayerFun φ β x₀ (u r))]
  congr 1
  rw [← expNegENNReal_add, ← expNegENNReal_add, ← expNegENNReal_add,
    ← mul_add, ← mul_add, ← mul_add]; congr 2; ac_rfl

/-- **Kirkwood–Salsburg integral equation**: for any GNZ measure `P` with symmetric jointly
measurable `φ`, at every `x₀ : S` with `∫⁻ y, mayerFun φ β x₀ y ∂ν < ⊤` and every
`x : Fin m → S`, `(correlationDensity φ z β P (Fin.cons x₀ x)).toReal` equals the alternating
Mayer-kernel integral series over `k : ℕ`. -/
theorem SatisfiesGNZ.correlationDensity_cons_eq {ν : Measure S} [SigmaFinite ν]
    {φ : S → S → ℝ≥0∞} (hφ : IsSymmetricPairPotential φ)
    (hφ_meas : Measurable (Function.uncurry φ)) {z β : ℝ≥0} {P : Measure (PointConfig S)}
    (hP : SatisfiesGNZ ν φ z β P) {x₀ : S} (hx₀ : ∫⁻ y, mayerFun φ β x₀ y ∂ν < ⊤)
    {m : ℕ} (x : Fin m → S) :
    (correlationDensity φ z β P (Fin.cons x₀ x)).toReal =
      (z : ℝ) * (expNegENNReal ((β : ℝ≥0∞) * ∑ j : Fin m, φ x₀ (x j))).toReal *
        ∑' k : ℕ, ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
          (∫⁻ u : Fin k → S, (∏ r : Fin k, mayerFun φ β x₀ (u r)) *
            correlationDensity φ z β P (Fin.append x u)
            ∂Measure.pi (fun _ : Fin k ↦ ν)).toReal := by
  have := hP.isProbabilityMeasure; have hm_x₀ := measurable_mayerFun_left hφ_meas β x₀
  let W (ω : PointConfig S) : ℝ≥0∞ := ∏ j : Fin m, insertionBoltzmannFactor φ β (x j) ω
  have hW_le (ω : PointConfig S) : W ω ≤ 1 :=
    Finset.prod_le_one fun j _ ↦ insertionBoltzmannFactor_le_one φ β (x j) ω
  have hW_m : Measurable W := measurable_prod_boltzmann hφ_meas β x
  have hbw_m : Measurable fun ω : PointConfig S ↦ insertionBoltzmannFactor φ β x₀ ω * W ω :=
    ((measurable_insertionBoltzmannFactor hφ_meas β).comp
      ((measurable_const (a := x₀)).prodMk measurable_id)).mul hW_m
  rw [show correlationDensity φ z β P (Fin.cons x₀ x) =
      (z : ℝ≥0∞) * expNegENNReal ((β : ℝ≥0∞) * ∑ j : Fin m, φ x₀ (x j)) *
        ((z : ℝ≥0∞) ^ m * expNegENNReal ((β : ℝ≥0∞) * tupleInternalEnergy φ x) *
          ∫⁻ ω, insertionBoltzmannFactor φ β x₀ ω * W ω ∂P) by
    rw [correlationDensity_def, pow_succ']
    simp_rw [show ∀ ω, expNegENNReal ((β : ℝ≥0∞) * (tupleInternalEnergy φ (Fin.cons x₀ x) +
          ∑ i : Fin (m + 1), insertionPairEnergy φ (Fin.cons (α := fun _ ↦ S) x₀ x i) ω)) =
        (expNegENNReal ((β : ℝ≥0∞) * ∑ j : Fin m, φ x₀ (x j)) *
          expNegENNReal ((β : ℝ≥0∞) * tupleInternalEnergy φ x)) *
          (insertionBoltzmannFactor φ β x₀ ω * W ω) from fun ω ↦ by
      dsimp only [W]; rw [tupleInternalEnergy_cons, Fin.sum_univ_succ, Fin.cons_zero]
      simp_rw [Fin.cons_succ]
      rw [prod_boltzmann_eq_expNeg β x ω, insertionBoltzmannFactor_def,
        ← expNegENNReal_add, ← expNegENNReal_add, ← expNegENNReal_add,
        ← mul_add, ← mul_add, ← mul_add]]
    rw [lintegral_const_mul _ hbw_m]; ring,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal,
    ← integral_toReal (μ := P) hbw_m.aemeasurable (ae_of_all P fun ω ↦
      (mul_le_one' (insertionBoltzmannFactor_le_one φ β x₀ ω) (hW_le ω)).trans_lt
        ENNReal.one_lt_top)]
  have hae_fin : ∀ᵐ ω ∂P, (∑' y : ω.pts, mayerFun φ β x₀ y.1) < ⊤ :=
    ae_lt_top ((measurable_tsum_pts_prod_ce Unit (hm_x₀.comp measurable_snd)).comp
      ((measurable_const (a := ())).prodMk measurable_id))
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hx₀.ne)
        (hP.lintegral_tsum_pts_le hm_x₀))
  let S_k (k : ℕ) (ω : PointConfig S) : ℝ≥0∞ :=
    ∑' u : distinctTuples k ω.pts, ∏ r : Fin k, mayerFun φ β x₀ (u.1 r)
  have hmp_k (k : ℕ) : Measurable fun u : Fin k → S ↦ ∏ r : Fin k, mayerFun φ β x₀ (u r) :=
    Finset.measurable_prod _ fun r _ ↦ hm_x₀.comp (measurable_pi_apply r)
  have hS_m (k : ℕ) : Measurable (S_k k) := measurable_tsum_distinctTuples_only k (hmp_k k)
  let term (k : ℕ) (ω : PointConfig S) : ℝ :=
    ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * (S_k k ω * W ω).toReal
  have hterm_m (k : ℕ) : Measurable (term k) :=
    measurable_const.mul (ENNReal.measurable_toReal.comp ((hS_m k).mul hW_m))
  have hsum_ne : (∑' k : ℕ, ∫⁻ ω, ‖term k ω‖ₑ ∂P) ≠ ⊤ := ne_top_of_le_ne_top
    (tsum_inv_factorial_mul_pow_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hx₀.ne))
    (tsum_le_tsum fun k ↦ (lintegral_mono fun ω ↦
      (enorm_altFac_mul_toReal_le k (S_k k ω * W ω)).trans
        (mul_le_mul_right (mul_le_of_le_one_right' (hW_le ω)) _)).trans <| by
      rw [lintegral_const_mul _ (hS_m k)]; gcongr
      exact (hP.lintegral_tsum_distinctTuples_pts_le hφ hφ_meas k (hmp_k k)).trans_eq
        (by rw [lintegral_pi_prod_eq_pow ν hm_x₀ k, mul_pow]))
  rw [integral_congr_ae (hae_fin.mono fun ω hω ↦
      show (insertionBoltzmannFactor φ β x₀ ω * W ω).toReal = ∑' k : ℕ, term k ω by
        rw [ENNReal.toReal_mul, toReal_insertionBoltzmannFactor_eq_tsum_distinctTuples φ β x₀ ω hω,
          ← tsum_mul_right]
        exact tsum_congr fun k ↦ by dsimp only [term]; rw [ENNReal.toReal_mul, mul_assoc]),
    integral_tsum (fun k ↦ (hterm_m k).aestronglyMeasurable) hsum_ne]
  congr 1; rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
  have hSW_m : Measurable fun ω ↦ S_k k ω * W ω := (hS_m k).mul hW_m
  rw [show ∫ ω, term k ω ∂P = ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * (∫⁻ ω, S_k k ω * W ω ∂P).toReal
      by dsimp only [term]
         rw [integral_const_mul, integral_toReal hSW_m.aemeasurable
           (hae_fin.mono fun ω hω ↦ ENNReal.mul_lt_top
             ((tsum_distinctTuples_prod_le_pow ω (mayerFun φ β x₀) k).trans_lt
               (ENNReal.pow_lt_top hω)) ((hW_le ω).trans_lt ENNReal.one_lt_top))],
    ← mul_assoc, mul_comm ((z : ℝ) ^ m * _), mul_assoc, ← ENNReal.coe_toReal (r := z),
    ← ENNReal.toReal_pow, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul,
    lintegral_distinctTuples_mayer_mul_boltzmann hφ hφ_meas hP x₀ x k]

omit [ProperSpace S] in
private lemma ks_diff_term_bound {ν : Measure S} [SigmaFinite ν] {φ : S → S → ℝ≥0∞}
    (hφ_meas : Measurable (Function.uncurry φ)) {z β : ℝ≥0} {a : S → ℝ} {t : ℝ}
    {P₁ P₂ : Measure (PointConfig S)} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {x₀ : S} (hx₀_fin : ∫⁻ y, mayerFun φ β x₀ y ∂ν < ⊤)
    (hx₀_int : Integrable (fun y ↦ (mayerFun φ β x₀ y).toReal * Real.exp (a y)) ν)
    {m N r : ℕ} (x : Fin m → S)
    (hx_ih : ∀ᵐ u ∂Measure.pi (fun _ : Fin r ↦ ν),
      |(correlationDensity φ z β P₁ (Fin.append x u)).toReal -
        (correlationDensity φ z β P₂ (Fin.append x u)).toReal| ≤
      (Real.exp (-t)) ^ N * ((z : ℝ) * Real.exp t) ^ (m + r) *
        ∏ i : Fin (m + r), Real.exp (a (Fin.append x u i))) :
    |(∫⁻ u : Fin r → S, (∏ j : Fin r, mayerFun φ β x₀ (u j)) *
        correlationDensity φ z β P₁ (Fin.append x u) ∂Measure.pi (fun _ : Fin r ↦ ν)).toReal -
      (∫⁻ u : Fin r → S, (∏ j : Fin r, mayerFun φ β x₀ (u j)) *
        correlationDensity φ z β P₂ (Fin.append x u) ∂Measure.pi (fun _ : Fin r ↦ ν)).toReal| ≤
      (Real.exp (-t)) ^ N * ((z : ℝ) * Real.exp t) ^ m * (∏ j : Fin m, Real.exp (a (x j))) *
        ((z : ℝ) * Real.exp t * ∫ y, (mayerFun φ β x₀ y).toReal * Real.exp (a y) ∂ν) ^ r := by
  have hm_x₀ := measurable_mayerFun_left hφ_meas β x₀
  have hprod_m : Measurable fun u : Fin r → S ↦ ∏ j : Fin r, mayerFun φ β x₀ (u j) :=
    Finset.measurable_prod _ fun j _ ↦ hm_x₀.comp (measurable_pi_apply j)
  have hint_P (P : Measure (PointConfig S)) [IsProbabilityMeasure P] :
      Integrable (fun u : Fin r → S ↦ (∏ j : Fin r, (mayerFun φ β x₀ (u j)).toReal) *
        (correlationDensity φ z β P (Fin.append x u)).toReal) (Measure.pi (fun _ : Fin r ↦ ν)) ∧
      (∫⁻ u : Fin r → S, (∏ j : Fin r, mayerFun φ β x₀ (u j)) *
        correlationDensity φ z β P (Fin.append x u) ∂Measure.pi (fun _ : Fin r ↦ ν)).toReal =
      ∫ u : Fin r → S, (∏ j : Fin r, (mayerFun φ β x₀ (u j)).toReal) *
        (correlationDensity φ z β P (Fin.append x u)).toReal ∂Measure.pi (fun _ : Fin r ↦ ν) := by
    have hmeas : Measurable fun u : Fin r → S ↦ (∏ j : Fin r, mayerFun φ β x₀ (u j)) *
        correlationDensity φ z β P (Fin.append x u) :=
      hprod_m.mul ((measurable_correlationDensity hφ_meas z β P (m + r)).comp
        ((finAppendMeasEquiv m r).measurable.comp
          ((measurable_const (a := x)).prodMk measurable_id)))
    have htr (u : Fin r → S) : ((∏ j : Fin r, mayerFun φ β x₀ (u j)) *
        correlationDensity φ z β P (Fin.append x u)).toReal =
        (∏ j : Fin r, (mayerFun φ β x₀ (u j)).toReal) *
          (correlationDensity φ z β P (Fin.append x u)).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_prod]
    refine ⟨(integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable ((lintegral_mono fun u ↦
      mul_le_mul_right (correlationDensity_le_pow φ z β P _) _).trans_lt (by
        rw [lintegral_mul_const _ hprod_m, lintegral_pi_prod_eq_pow ν hm_x₀ r]
        exact ENNReal.mul_lt_top (ENNReal.pow_lt_top hx₀_fin)
          (ENNReal.pow_lt_top ENNReal.coe_lt_top))).ne).congr (ae_of_all _ htr), ?_⟩
    rw [← integral_toReal hmeas.aemeasurable (ae_of_all _ fun u ↦ ENNReal.mul_lt_top
      (ENNReal.prod_lt_top fun j _ ↦ (mayerFun_ne_top φ β x₀ (u j)).lt_top)
      (correlationDensity_ne_top φ z β P _).lt_top)]
    exact integral_congr_ae (ae_of_all _ htr)
  obtain ⟨hint₁, hI₁⟩ := hint_P P₁; obtain ⟨hint₂, hI₂⟩ := hint_P P₂
  rw [hI₁, hI₂, ← integral_sub hint₁ hint₂, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae (hint₁.sub hint₂).norm
    ((Integrable.fintype_prod fun _ ↦ hx₀_int).const_mul ((Real.exp (-t)) ^ N *
      ((z : ℝ) * Real.exp t) ^ (m + r) * ∏ j : Fin m, Real.exp (a (x j)))) <|
    hx_ih.mono fun u hu ↦ by
      dsimp only [Pi.sub_apply]
      rw [← mul_sub, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)]
      refine (mul_le_mul_of_nonneg_left hu
        (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)).trans_eq ?_
      rw [Fin.prod_univ_add]; simp_rw [Fin.append_left, Fin.append_right]
      rw [Finset.prod_mul_distrib]; ring).trans_eq ?_)
  rw [integral_const_mul, MeasureTheory.integral_fintype_prod_eq_pow
    (f := fun y ↦ (mayerFun φ β x₀ y).toReal * Real.exp (a y)), Fintype.card_fin, pow_add, mul_pow]
  ring

private lemma ks_contraction_step {ν : Measure S} [SigmaFinite ν] {φ : S → S → ℝ≥0∞}
    (hφ : IsSymmetricPairPotential φ) (hφ_meas : Measurable (Function.uncurry φ)) {z β : ℝ≥0}
    {a : S → ℝ} {t : ℝ} {P₁ P₂ : Measure (PointConfig S)} (hP₁ : SatisfiesGNZ ν φ z β P₁)
    (hP₂ : SatisfiesGNZ ν φ z β P₂) {x₀ : S} (hx₀_fin : ∫⁻ y, mayerFun φ β x₀ y ∂ν < ⊤)
    (hx₀_int : Integrable (fun y ↦ (mayerFun φ β x₀ y).toReal * Real.exp (a y)) ν)
    (hx₀_bound : (z : ℝ) * Real.exp t * ∫ y, (mayerFun φ β x₀ y).toReal * Real.exp (a y) ∂ν ≤ a x₀)
    {m N : ℕ} (x : Fin m → S)
    (hx_ih : ∀ r : ℕ, ∀ᵐ u ∂Measure.pi (fun _ : Fin r ↦ ν),
      |(correlationDensity φ z β P₁ (Fin.append x u)).toReal -
        (correlationDensity φ z β P₂ (Fin.append x u)).toReal| ≤
      (Real.exp (-t)) ^ N * ((z : ℝ) * Real.exp t) ^ (m + r) *
        ∏ i : Fin (m + r), Real.exp (a (Fin.append x u i))) :
    |(correlationDensity φ z β P₁ (Fin.cons x₀ x)).toReal -
      (correlationDensity φ z β P₂ (Fin.cons x₀ x)).toReal| ≤
      (Real.exp (-t)) ^ (N + 1) * ((z : ℝ) * Real.exp t) ^ (m + 1) *
        ∏ i : Fin (m + 1), Real.exp (a (Fin.cons (α := fun _ ↦ S) x₀ x i)) := by
  have := hP₁.isProbabilityMeasure; have := hP₂.isProbabilityMeasure
  rw [hP₁.correlationDensity_cons_eq hφ hφ_meas hx₀_fin x,
    hP₂.correlationDensity_cons_eq hφ hφ_meas hx₀_fin x]
  let pref := (z : ℝ) * (expNegENNReal ((β : ℝ≥0∞) * ∑ j : Fin m, φ x₀ (x j))).toReal
  let I (P : Measure (PointConfig S)) (r : ℕ) :=
    (∫⁻ u : Fin r → S, (∏ j : Fin r, mayerFun φ β x₀ (u j)) *
      correlationDensity φ z β P (Fin.append x u) ∂Measure.pi (fun _ : Fin r ↦ ν)).toReal
  have hm_x₀ := measurable_mayerFun_left hφ_meas β x₀
  have hsum_I (P : Measure (PointConfig S)) [IsProbabilityMeasure P] :
      Summable fun r : ℕ ↦ ((-1 : ℝ) ^ r / (r.factorial : ℝ)) * I P r :=
    Summable.of_norm_bounded (g := fun r : ℕ ↦ (z : ℝ) ^ m *
        (((z : ℝ) * (∫⁻ y, mayerFun φ β x₀ y ∂ν).toReal) ^ r / (r.factorial : ℝ)))
      ((Real.summable_pow_div_factorial _).mul_left _) fun r ↦ by
      have hprod_m : Measurable fun u : Fin r → S ↦ ∏ j : Fin r, mayerFun φ β x₀ (u j) :=
        Finset.measurable_prod _ fun j _ ↦ hm_x₀.comp (measurable_pi_apply j)
      have hIr : I P r ≤ (z : ℝ) ^ (m + r) * (∫⁻ y, mayerFun φ β x₀ y ∂ν).toReal ^ r := by
        simpa [I, ENNReal.toReal_mul, ENNReal.toReal_pow] using ENNReal.toReal_mono
          (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
            (ENNReal.pow_ne_top hx₀_fin.ne))
          ((lintegral_mono fun u ↦ mul_le_mul_right (correlationDensity_le_pow φ z β P _)
            _).trans_eq (by rw [lintegral_mul_const _ hprod_m, lintegral_pi_prod_eq_pow ν hm_x₀ r,
              mul_comm]))
      rw [norm_altFac_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact (div_le_div_of_nonneg_right hIr (Nat.cast_nonneg _)).trans_eq
        (by rw [pow_add, mul_pow]; ring)
  let B := (z : ℝ) * Real.exp t * ∫ y, (mayerFun φ β x₀ y).toReal * Real.exp (a y) ∂ν
  let A := (Real.exp (-t)) ^ N * ((z : ℝ) * Real.exp t) ^ m * ∏ j : Fin m, Real.exp (a (x j))
  have hterm_le (r : ℕ) :
      ‖((-1 : ℝ) ^ r / (r.factorial : ℝ)) * I P₁ r - ((-1 : ℝ) ^ r / (r.factorial : ℝ)) * I P₂ r‖ ≤
        A * (B ^ r / (r.factorial : ℝ)) := by
    rw [← mul_sub, norm_altFac_mul]
    exact (div_le_div_of_nonneg_right (ks_diff_term_bound hφ_meas hx₀_fin hx₀_int x (hx_ih r))
      (Nat.cast_nonneg _)).trans_eq (by ring)
  have hsum_maj := (Real.summable_pow_div_factorial B).mul_left A
  have hsum_norm : Summable fun r : ℕ ↦ ‖((-1 : ℝ) ^ r / (r.factorial : ℝ)) * I P₁ r -
      ((-1 : ℝ) ^ r / (r.factorial : ℝ)) * I P₂ r‖ :=
    hsum_maj.of_norm_bounded fun r ↦ by rw [norm_norm]; exact hterm_le r
  rw [← mul_sub, ← (hsum_I P₁).tsum_sub (hsum_I P₂), abs_mul,
    abs_of_nonneg (mul_nonneg z.coe_nonneg ENNReal.toReal_nonneg)]
  refine (mul_le_mul (mul_le_of_le_one_right z.coe_nonneg (by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (expNegENNReal_le_one _)))
    ((norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hterm_le hsum_maj))
    (abs_nonneg _) z.coe_nonneg).trans ?_
  rw [tsum_mul_left, ← show Real.exp B = ∑' r : ℕ, B ^ r / (r.factorial : ℝ) by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx₀_bound)
    (by positivity)) z.coe_nonneg).trans_eq ?_
  rw [Fin.prod_univ_succ, Fin.cons_zero]; simp_rw [Fin.cons_succ]
  dsimp only [A]; rw [pow_succ, pow_succ]
  have hexp : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  linear_combination -((z : ℝ) * ((Real.exp (-t)) ^ N * ((z : ℝ) * Real.exp t) ^ m *
      (∏ j : Fin m, Real.exp (a (x j))) * Real.exp (a x₀))) * hexp

/-- **Weighted Kirkwood–Salsburg contraction**: under `SatisfiesJansenClusterBound`, any two GNZ
measures `P₁, P₂` have `ν^{\otimes n}`-almost everywhere equal `n`-point correlation densities for
every `n : ℕ`. -/
theorem correlationDensity_ae_eq_of_jansenClusterBound {ν : Measure S} [SigmaFinite ν]
    {φ : S → S → ℝ≥0∞} (hφ : IsSymmetricPairPotential φ)
    (hφ_meas : Measurable (Function.uncurry φ)) {z β : ℝ≥0} {a : S → ℝ} {t : ℝ}
    (hj : SatisfiesJansenClusterBound ν φ z β a t) {P₁ P₂ : Measure (PointConfig S)}
    (hP₁ : SatisfiesGNZ ν φ z β P₁) (hP₂ : SatisfiesGNZ ν φ z β P₂) (n : ℕ) :
    correlationDensity φ z β P₁ (m := n) =ᵐ[Measure.pi (fun _ : Fin n ↦ ν)]
      correlationDensity φ z β P₂ (m := n) := by
  have := hP₁.isProbabilityMeasure; have := hP₂.isProbabilityMeasure
  by_cases hz : z = 0
  · subst hz; rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ae_of_all _ fun _ ↦ by simp
    · exact ae_of_all _ fun _ ↦ by simp [correlationDensity_zero_activity _ _ _ hn.ne']
  · have ha_nn := hj.2.1; have ht := hj.2.2.1
    have hx0_good := (hj.ae_lintegral_mayerFun_lt_top hz).and
      ((satisfiesJansenClusterBound_iff_real hφ_meas hz).mp hj).2.2.2
    have hiter : ∀ N k : ℕ, ∀ᵐ w ∂Measure.pi (fun _ : Fin k ↦ ν),
        |(correlationDensity φ z β P₁ w).toReal - (correlationDensity φ z β P₂ w).toReal| ≤
          (Real.exp (-t)) ^ N * ((z : ℝ) * Real.exp t) ^ k * ∏ i : Fin k, Real.exp (a (w i)) := by
      intro N; induction N with
      | zero =>
        refine fun k ↦ ae_of_all _ fun w ↦ (show |(correlationDensity φ z β P₁ w).toReal -
            (correlationDensity φ z β P₂ w).toReal| ≤ (z : ℝ) ^ k from abs_le.mpr
          ⟨by linarith [toReal_correlationDensity_le_pow φ z β P₂ w,
              ENNReal.toReal_nonneg (a := correlationDensity φ z β P₁ w)],
           by linarith [toReal_correlationDensity_le_pow φ z β P₁ w,
              ENNReal.toReal_nonneg (a := correlationDensity φ z β P₂ w)]⟩).trans ?_
        rw [pow_zero, one_mul]
        exact (pow_le_pow_left₀ z.coe_nonneg (le_mul_of_one_le_right z.coe_nonneg
          (Real.one_le_exp ht.le)) k).trans (le_mul_of_one_le_right (by positivity)
            (show (1 : ℝ) ≤ ∏ i : Fin k, Real.exp (a (w i)) by
              rw [← Real.exp_sum]; exact Real.one_le_exp (Finset.sum_nonneg fun i _ ↦ ha_nn _)))
      | succ N ih =>
        intro k; rcases k with _ | m
        · exact ae_of_all _ fun _ ↦ by
            simp only [correlationDensity_zero, sub_self, abs_zero]; positivity
        · let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ S) 0).symm
          have hprod_ae : ∀ᵐ p ∂(ν.prod (Measure.pi (fun _ : Fin m ↦ ν))),
              |(correlationDensity φ z β P₁ (e p)).toReal -
                (correlationDensity φ z β P₂ (e p)).toReal| ≤
                (Real.exp (-t)) ^ (N + 1) * ((z : ℝ) * Real.exp t) ^ (m + 1) *
                  ∏ i : Fin (m + 1), Real.exp (a (e p i)) := by
            filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx0_good,
              Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr fun r ↦
                Measure.ae_ae_of_ae_prod
                  ((measurePreserving_finAppend ν m r).quasiMeasurePreserving.ae (ih (m + r))))]
              with ⟨x₀, x⟩ ⟨hf, hi, hb⟩ hih
            rw [show e (x₀, x) = Fin.cons x₀ x by
              ext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;>
                simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]]
            exact ks_contraction_step hφ hφ_meas hP₁ hP₂ hf hi hb x hih
          filter_upwards [(measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν)
            0).quasiMeasurePreserving.ae hprod_ae] with w hw
          simpa [e] using hw
    filter_upwards [ae_all_iff.mpr fun N ↦ hiter N n] with w hw
    exact (ENNReal.toReal_eq_toReal_iff' (correlationDensity_ne_top φ z β P₁ w)
      (correlationDensity_ne_top φ z β P₂ w)).mp (sub_eq_zero.mp (abs_nonpos_iff.mp
        (le_of_tendsto_of_tendsto' tendsto_const_nhds (by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _)
            (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).mul_const
            (((z : ℝ) * Real.exp t) ^ n * ∏ i : Fin n, Real.exp (a (w i))))
          fun N ↦ by rw [← mul_assoc]; exact hw N)))
end KirkwoodSalsburg

/-! ### Janossy window reconstruction and uniqueness theorems -/

section JanossyAndUniqueness
variable {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]

/-- **Janossy window reconstruction formula**: for any GNZ measure `P`, bounded measurable window
`Λ`, cardinality `m : ℕ`, and measurable event `E`, the real probability
`P.real ({ω | (ω.pts ∩ Λ).ncard = m} ∩ PointConfig.window Λ ⁻¹' E)` is given by the absolutely
convergent alternating series of `correlationDensity` integrals over `Λ^{m + k}`. -/
theorem SatisfiesGNZ.measureReal_ncard_inter_window_eq_tsum {ν : Measure S}
    [IsLocallyFiniteMeasure ν] {φ : S → S → ℝ≥0∞} (hφ : IsSymmetricPairPotential φ)
    (hφ_meas : Measurable (Function.uncurry φ)) {z β : ℝ≥0} {P : Measure (PointConfig S)}
    (hP : SatisfiesGNZ ν φ z β P) {Λ : Set S} (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ)
    (m : ℕ) {E : Set (PointConfig S)} (hE : MeasurableSet E) :
    P.real ({ω : PointConfig S | (ω.pts ∩ Λ).ncard = m} ∩ PointConfig.window Λ ⁻¹' E) =
      (m.factorial : ℝ)⁻¹ * ∑' k : ℕ, ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
        (∫⁻ w : Fin (m + k) → S,
          (Set.univ.pi fun _ : Fin (m + k) ↦ Λ).indicator
            (fun w ↦ E.indicator (1 : PointConfig S → ℝ≥0∞)
              (PointConfig.ofTuple (w ∘ Fin.castAdd k))) w *
            correlationDensity φ z β P w
          ∂Measure.pi (fun _ : Fin (m + k) ↦ ν)).toReal := by
  have := hP.isProbabilityMeasure
  let A_set : Set (PointConfig S) :=
    {ω : PointConfig S | (ω.pts ∩ Λ).ncard = m} ∩ PointConfig.window Λ ⁻¹' E
  rw [← integral_indicator_one (s := A_set) ((measurableSet_eq_fun
      (measurable_ncard_inter_of_isBounded hΛb hΛm) measurable_const).inter
      (measurable_window_of_measurableSet hΛm hE))]
  simp_rw [show ∀ ω, A_set.indicator (1 : PointConfig S → ℝ) ω =
      {η : PointConfig S | (η.pts ∩ Λ).ncard = m}.indicator
        (fun η ↦ E.indicator (1 : PointConfig S → ℝ) (η.window Λ)) ω from fun ω ↦ by
      by_cases h1 : (ω.pts ∩ Λ).ncard = m <;> by_cases h2 : ω.window Λ ∈ E <;> simp [A_set, h1, h2],
    indicator_ncard_eq_tsum_distinctTuples hΛb m (E.indicator (1 : PointConfig S → ℝ))]
  rw [integral_const_mul]; congr 1
  let g_enn (k : ℕ) : (Fin (m + k) → S) → ℝ≥0∞ := (Set.univ.pi fun _ : Fin (m + k) ↦ Λ).indicator
    (fun w ↦ E.indicator (1 : PointConfig S → ℝ≥0∞) (PointConfig.ofTuple (w ∘ Fin.castAdd k)))
  have hg_m (k : ℕ) : Measurable (g_enn k) :=
    ((measurable_one.indicator hE).comp ((measurable_ofTuple m).comp
      (Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castAdd k i)))).indicator
      (MeasurableSet.univ_pi fun _ ↦ hΛm)
  let S_enn (k : ℕ) (ω : PointConfig S) : ℝ≥0∞ := ∑' w : distinctTuples (m + k) ω.pts, g_enn k w.1
  have hS_m (k : ℕ) : Measurable (S_enn k) := measurable_tsum_distinctTuples_only (m + k) (hg_m k)
  have hS_sub (k : ℕ) (ω : PointConfig S) : S_enn k ω =
      ∑' w : distinctTuples (m + k) (ω.pts ∩ Λ),
        E.indicator (1 : PointConfig S → ℝ≥0∞) (PointConfig.ofTuple (w.1 ∘ Fin.castAdd k)) := by
    dsimp only [S_enn]; rw [tsum_subtype _ (g_enn k),
      tsum_subtype (distinctTuples (m + k) (ω.pts ∩ Λ))
        (fun w ↦ E.indicator (1 : PointConfig S → ℝ≥0∞) (PointConfig.ofTuple (w ∘ Fin.castAdd k)))]
    refine tsum_congr fun w ↦ ?_
    by_cases hw1 : w ∈ distinctTuples (m + k) ω.pts
    · by_cases hw2 : w ∈ Set.univ.pi fun _ : Fin (m + k) ↦ Λ
      · have hw3 : w ∈ distinctTuples (m + k) (ω.pts ∩ Λ) := mem_distinctTuples_iff.mpr
          ⟨(mem_distinctTuples_iff.mp hw1).1, by
            rintro _ ⟨i, rfl⟩; exact ⟨(mem_distinctTuples_iff.mp hw1).2 ⟨i, rfl⟩, hw2 i trivial⟩⟩
        simp [g_enn, hw1, hw2, hw3]
      · simp [g_enn, hw1, hw2, show w ∉ distinctTuples (m + k) (ω.pts ∩ Λ) from
          fun h ↦ hw2 fun i _ ↦ ((mem_distinctTuples_iff.mp h).2 ⟨i, rfl⟩).2]
    · simp [hw1, show w ∉ distinctTuples (m + k) (ω.pts ∩ Λ) from
        fun h ↦ hw1 (distinctTuples_mono (m + k) inter_subset_left h)]
  simp_rw [show ∀ k ω, (∑' w : distinctTuples (m + k) (ω.pts ∩ Λ),
      E.indicator (1 : PointConfig S → ℝ) (PointConfig.ofTuple (w.1 ∘ Fin.castAdd k))) =
      (S_enn k ω).toReal from fun k ω ↦ by
    rw [hS_sub k ω]; have := (finite_distinctTuples (m + k) (ω.finite_inter hΛb)).to_subtype
    let _ := Fintype.ofFinite (distinctTuples (m + k) (ω.pts ∩ Λ))
    rw [tsum_fintype, tsum_fintype, ENNReal.toReal_sum fun w _ ↦ by
      by_cases h : PointConfig.ofTuple (w.1 ∘ Fin.castAdd k) ∈ E <;> simp [h]]
    exact Finset.sum_congr rfl fun w _ ↦ by
      by_cases h : PointConfig.ofTuple (w.1 ∘ Fin.castAdd k) ∈ E <;> simp [h]]
  let term (k : ℕ) (ω : PointConfig S) : ℝ :=
    ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * (S_enn k ω).toReal
  have hterm_m (k : ℕ) : Measurable (term k) :=
    measurable_const.mul (ENNReal.measurable_toReal.comp (hS_m k))
  have hsum_ne : (∑' k : ℕ, ∫⁻ ω, ‖term k ω‖ₑ ∂P) ≠ ⊤ := by
    have hzΛ : (z : ℝ≥0∞) * ν Λ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top_of_isBounded (ν := ν) hΛb)
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (n := m) hzΛ)
      (tsum_inv_factorial_mul_pow_ne_top hzΛ)) ?_
    rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun k ↦
      ((lintegral_mono fun ω ↦ enorm_altFac_mul_toReal_le k (S_enn k ω)).trans <| by
        rw [lintegral_const_mul _ (hS_m k)]; gcongr
        refine (hP.lintegral_tsum_distinctTuples_pts_le hφ hφ_meas (m + k) (hg_m k)).trans ?_
        rw [mul_pow]; gcongr
        refine (lintegral_mono (g := (Set.univ.pi fun _ : Fin (m + k) ↦ Λ).indicator 1) fun w ↦ by
          by_cases hw : w ∈ Set.univ.pi fun _ : Fin (m + k) ↦ Λ
          · simp only [g_enn, indicator_of_mem hw, Pi.one_apply]
            by_cases hE' : PointConfig.ofTuple (w ∘ Fin.castAdd k) ∈ E <;> simp [hE']
          · simp [g_enn, hw]).trans_eq ?_
        rw [lintegral_indicator_one (MeasurableSet.univ_pi fun _ ↦ hΛm), Measure.pi_pi,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin] :
        ∫⁻ ω, ‖term k ω‖ₑ ∂P ≤ (k.factorial : ℝ≥0∞)⁻¹ * ((z : ℝ≥0∞) * ν Λ) ^ (m + k)).trans_eq
          (by rw [pow_add]; ring)
  change ∫ ω, ∑' k : ℕ, term k ω ∂P = _
  rw [integral_tsum (fun k ↦ (hterm_m k).aestronglyMeasurable) hsum_ne]
  refine tsum_congr fun k ↦ ?_; dsimp only [term]
  rw [integral_const_mul, integral_toReal (hS_m k).aemeasurable (ae_of_all _ fun ω ↦ hS_sub k ω ▸
      (tsum_le_tsum (g := fun _ ↦ (1 : ℝ≥0∞)) fun w ↦ by
        by_cases hE' : PointConfig.ofTuple (w.1 ∘ Fin.castAdd k) ∈ E <;> simp [hE']).trans_lt (by
          rw [tsum_one_distinctTuples_eq_descFactorial (m + k) (ω.finite_inter hΛb)]
          exact ENNReal.natCast_lt_top _)),
    hP.lintegral_tsum_distinctTuples_eq_correlationDensity hφ hφ_meas (m + k) (hg_m k)]

/-- **Correlation determination of GNZ measures**: if two GNZ measures `P₁, P₂` have
`ν^{\otimes n}`-almost everywhere equal `n`-point correlation densities for every `n ≥ 1`, then
`P₁ = P₂`. -/
theorem eq_of_satisfiesGNZ_of_correlationDensity_ae_eq {ν : Measure S} [IsLocallyFiniteMeasure ν]
    {φ : S → S → ℝ≥0∞} (hφ : IsSymmetricPairPotential φ)
    (hφ_meas : Measurable (Function.uncurry φ)) {z β : ℝ≥0} {P₁ P₂ : Measure (PointConfig S)}
    (hP₁ : SatisfiesGNZ ν φ z β P₁) (hP₂ : SatisfiesGNZ ν φ z β P₂)
    (hrho : ∀ n ≥ 1, correlationDensity φ z β P₁ (m := n) =ᵐ[Measure.pi (fun _ : Fin n ↦ ν)]
      correlationDensity φ z β P₂ (m := n)) : P₁ = P₂ := by
  have := hP₁.isProbabilityMeasure; have := hP₂.isProbabilityMeasure
  have hrho_all (n : ℕ) : correlationDensity φ z β P₁ (m := n) =ᵐ[Measure.pi (fun _ : Fin n ↦ ν)]
      correlationDensity φ z β P₂ (m := n) :=
    (Nat.eq_zero_or_pos n).elim (fun h ↦ h ▸ ae_of_all _ fun _ ↦ by simp) (hrho n)
  refine eq_of_forall_map_window_eq fun Λ hΛb hΛm ↦ Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply (measurable_window_of_measurableSet hΛm) hE,
    Measure.map_apply (measurable_window_of_measurableSet hΛm) hE]
  let N (m : ℕ) : Set (PointConfig S) :=
    {ω : PointConfig S | (ω.pts ∩ Λ).ncard = m} ∩ PointConfig.window Λ ⁻¹' E
  have hNm (m : ℕ) : MeasurableSet (N m) :=
    (measurableSet_eq_fun (measurable_ncard_inter_of_isBounded hΛb hΛm) measurable_const).inter
      (measurable_window_of_measurableSet hΛm hE)
  have hNdisj : Pairwise (Disjoint on N) := fun _ _ hne ↦
    disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
  rw [show PointConfig.window Λ ⁻¹' E = ⋃ m : ℕ, N m by
      ext ω; exact ⟨fun h ↦ mem_iUnion.mpr ⟨_, rfl, h⟩,
        fun h ↦ let ⟨_, _, h⟩ := mem_iUnion.mp h; h⟩,
    measure_iUnion hNdisj hNm, measure_iUnion hNdisj hNm]
  refine tsum_congr fun m ↦ (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P₁ (N m))
    (measure_ne_top P₂ (N m))).mp ?_
  change P₁.real (N m) = P₂.real (N m)
  rw [hP₁.measureReal_ncard_inter_window_eq_tsum hφ hφ_meas hΛb hΛm m hE,
    hP₂.measureReal_ncard_inter_window_eq_tsum hφ hφ_meas hΛb hΛm m hE]
  congr 1; refine tsum_congr fun k ↦ ?_; congr 2
  exact lintegral_congr_ae ((hrho_all (m + k)).mono fun _ hw ↦ by dsimp only; rw [hw])

/-- **Jansen–Ruelle / Kirkwood–Salsburg Uniqueness Theorem (GNZ form)**: if `φ` is a symmetric
jointly measurable nonnegative pair potential on a proper metric Borel space `S` with locally
finite measure `ν` satisfying `SatisfiesJansenClusterBound ν φ z β a t`, then any two GNZ
measures `P₁, P₂` for `(ν, φ, z, β)` are equal. -/
theorem eq_of_satisfiesGNZ_of_jansenClusterBound {ν : Measure S} [IsLocallyFiniteMeasure ν]
    {φ : S → S → ℝ≥0∞} (hφ : IsSymmetricPairPotential φ)
    (hφ_meas : Measurable (Function.uncurry φ)) {z β : ℝ≥0} {a : S → ℝ} {t : ℝ}
    (hj : SatisfiesJansenClusterBound ν φ z β a t) {P₁ P₂ : Measure (PointConfig S)}
    (hP₁ : SatisfiesGNZ ν φ z β P₁) (hP₂ : SatisfiesGNZ ν φ z β P₂) : P₁ = P₂ :=
  eq_of_satisfiesGNZ_of_correlationDensity_ae_eq hφ hφ_meas hP₁ hP₂ fun n _ ↦
    correlationDensity_ae_eq_of_jansenClusterBound hφ hφ_meas hj hP₁ hP₂ n

/-- **Jansen–Ruelle / Kirkwood–Salsburg Uniqueness Theorem (DLR form)**: if `φ` is a symmetric
jointly measurable nonnegative pair potential on a proper metric Borel space `S` with locally
finite atomless measure `ν` satisfying `SatisfiesJansenClusterBound ν φ z β a t`, then any two
continuum Gibbs (DLR) measures `P₁, P₂` for `(ν, φ, z, β)` are equal. -/
theorem eq_of_isContinuumGibbsMeasure_of_jansenClusterBound {ν : Measure S}
    [IsLocallyFiniteMeasure ν] [NullSingletonClass ν] {φ : S → S → ℝ≥0∞}
    (hφ : IsSymmetricPairPotential φ) (hφ_meas : Measurable (Function.uncurry φ))
    {z β : ℝ≥0} {a : S → ℝ} {t : ℝ} (hj : SatisfiesJansenClusterBound ν φ z β a t)
    {P₁ P₂ : Measure (PointConfig S)} (hP₁ : IsContinuumGibbsMeasure ν φ z β P₁)
    (hP₂ : IsContinuumGibbsMeasure ν φ z β P₂) : P₁ = P₂ :=
  eq_of_satisfiesGNZ_of_jansenClusterBound hφ hφ_meas hj
    (hP₁.satisfiesGNZ ν hφ hφ_meas) (hP₂.satisfiesGNZ ν hφ hφ_meas)

/-- **Uniform Ruelle `z e C < 1` Cluster-Expansion Uniqueness Theorem**: if
`∫⁻ y, mayerFun φ β x y ∂ν ≤ C` for `ν`-a.e. `x` with
`(z : ℝ≥0∞) * C < ENNReal.ofReal (Real.exp (-1))`, then there is at most one continuum Gibbs
(DLR) measure for `(ν, φ, z, β)`. -/
theorem eq_of_isContinuumGibbsMeasure_of_mayer_mul_lt_exp_neg_one {ν : Measure S}
    [IsLocallyFiniteMeasure ν] [NullSingletonClass ν] {φ : S → S → ℝ≥0∞}
    (hφ : IsSymmetricPairPotential φ) (hφ_meas : Measurable (Function.uncurry φ))
    {z β : ℝ≥0} {C : ℝ≥0∞} (hC : ∀ᵐ x ∂ν, ∫⁻ y, mayerFun φ β x y ∂ν ≤ C)
    (hbound : (z : ℝ≥0∞) * C < ENNReal.ofReal (Real.exp (-1)))
    {P₁ P₂ : Measure (PointConfig S)} (hP₁ : IsContinuumGibbsMeasure ν φ z β P₁)
    (hP₂ : IsContinuumGibbsMeasure ν φ z β P₂) : P₁ = P₂ := by
  obtain ⟨_, _, _, _, hj⟩ :=
    exists_const_satisfiesJansenClusterBound_of_mul_lt_exp_neg_one hφ_meas hC hbound
  exact eq_of_isContinuumGibbsMeasure_of_jansenClusterBound hφ hφ_meas hj hP₁ hP₂
end JanossyAndUniqueness

/-! ### Non-vacuity and separation witnesses -/

section Witnesses
private def unitStepPotential (x y : ℝ) : ℝ≥0∞ :=
  ({p : ℝ × ℝ | dist p.1 p.2 ≤ 1}).indicator 1 (x, y)

private lemma isSymmetricPairPotential_unitStep : IsSymmetricPairPotential unitStepPotential :=
  isSymmetricPairPotential_iff.mpr fun x y ↦ by
    dsimp only [unitStepPotential]; by_cases h : dist x y ≤ 1 <;> simp [h, dist_comm]

private lemma measurable_unitStep : Measurable (Function.uncurry unitStepPotential) :=
  measurable_one.indicator (isClosed_le continuous_dist continuous_const).measurableSet

private lemma exists_jansenClusterBound_unitStep (β : ℝ≥0) :
    ∃ (a : ℝ → ℝ) (t : ℝ), SatisfiesJansenClusterBound volume unitStepPotential (1 / 8) β a t := by
  have hmayer (x : ℝ) : ∫⁻ y : ℝ, mayerFun unitStepPotential β x y ∂volume ≤ 2 :=
    (lintegral_mono (g := (Icc (x - 1) (x + 1)).indicator 1) fun y ↦ by
      by_cases h : dist x y ≤ 1
      · rw [indicator_of_mem (by rw [Real.dist_eq, abs_le] at h; exact ⟨by linarith, by linarith⟩ :
          y ∈ Icc (x - 1) (x + 1)), Pi.one_apply]; exact mayerFun_le_one _ _ _ _
      · rw [mayerFun_of_eq_zero (show unitStepPotential x y = 0 from indicator_of_notMem
          (show (x, y) ∉ {p : ℝ × ℝ | dist p.1 p.2 ≤ 1} from h) _) β]; exact bot_le).trans_eq
      (by rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]; norm_num)
  have hbound : ((1 / 8 : ℝ≥0) : ℝ≥0∞) * (2 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-1)) := by
    rw [show ((1 / 8 : ℝ≥0) : ℝ≥0∞) * (2 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by
      rw [← ENNReal.ofReal_coe_nnreal, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]; congr 1; push_cast; norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos (-1))).mpr <| by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (Real.exp_pos 1) (Real.exp_one_lt_three.trans (by norm_num))
  obtain ⟨a₀, t, _, _, hj⟩ := exists_const_satisfiesJansenClusterBound_of_mul_lt_exp_neg_one
    measurable_unitStep (z := 1 / 8) (β := β) (ae_of_all _ hmayer) hbound
  exact ⟨fun _ ↦ a₀, t, hj⟩

/-- Positive non-vacuity witness for `SatisfiesJansenClusterBound` on `ℝ` with Lebesgue measure
and a nontrivial symmetric measurable step potential at positive activity and inverse
temperature. -/
theorem exists_satisfiesJansenClusterBound :
    ∃ (φ : ℝ → ℝ → ℝ≥0∞) (z β : ℝ≥0) (a : ℝ → ℝ) (t : ℝ),
      (∃ x y, φ x y ≠ 0) ∧ IsSymmetricPairPotential φ ∧ Measurable (Function.uncurry φ) ∧
      z ≠ 0 ∧ β ≠ 0 ∧ SatisfiesJansenClusterBound volume φ z β a t := by
  obtain ⟨a, t, hj⟩ := exists_jansenClusterBound_unitStep 1
  exact ⟨unitStepPotential, 1 / 8, 1, a, t, ⟨0, 0, by simp [unitStepPotential]⟩,
    isSymmetricPairPotential_unitStep, measurable_unitStep, by norm_num, one_ne_zero, hj⟩

/-- Negative non-tautology witness for `SatisfiesJansenClusterBound` on `ℝ` with Lebesgue measure
and the hard-core constant potential `φ ≡ ⊤`. -/
theorem exists_not_satisfiesJansenClusterBound :
    ∃ (φ : ℝ → ℝ → ℝ≥0∞) (z β : ℝ≥0) (a : ℝ → ℝ) (t : ℝ),
      IsSymmetricPairPotential φ ∧ Measurable (Function.uncurry φ) ∧
      z ≠ 0 ∧ β ≠ 0 ∧ Measurable a ∧ (∀ x, 0 ≤ a x) ∧ 0 < t ∧
      ¬ SatisfiesJansenClusterBound volume φ z β a t :=
  ⟨fun _ _ ↦ ⊤, 1, 1, fun _ ↦ 1, 1, isSymmetricPairPotential_const ⊤, measurable_const,
    one_ne_zero, one_ne_zero, measurable_const, fun _ ↦ zero_le_one, zero_lt_one, fun hj ↦ by
      have h := ae_iff.mp ((hj.ae_lintegral_mayerFun_lt_top one_ne_zero).mono fun _ h ↦ by
        simp_rw [mayerFun_of_eq_top (φ := fun _ _ : ℝ ↦ (⊤ : ℝ≥0∞)) one_ne_zero rfl,
          lintegral_const, one_mul, Real.volume_univ] at h; exact lt_irrefl ⊤ h)
      simp at h⟩

/-- End-to-end nontrivial witness for cluster-expansion uniqueness on `PointConfig ℝ`: exhibits a
nontrivial symmetric Borel step potential satisfying `SatisfiesJansenClusterBound` at `z = 1 / 8`
with uniqueness of continuum Gibbs measures for every `β : ℝ≥0` and existence-and-uniqueness at
`β = 0`. -/
theorem exists_clusterExpansion_uniqueness_witness :
    Nontrivial (PointConfig ℝ) ∧
      ∃ (φ : ℝ → ℝ → ℝ≥0∞) (z : ℝ≥0),
        (∃ x y, φ x y ≠ 0) ∧ IsSymmetricPairPotential φ ∧ Measurable (Function.uncurry φ) ∧
        z ≠ 0 ∧
        (∀ β : ℝ≥0, ∃ (a : ℝ → ℝ) (t : ℝ), SatisfiesJansenClusterBound volume φ z β a t) ∧
        (∀ (β : ℝ≥0) (P₁ P₂ : Measure (PointConfig ℝ)),
          IsContinuumGibbsMeasure volume φ z β P₁ →
          IsContinuumGibbsMeasure volume φ z β P₂ → P₁ = P₂) ∧
        (∃! P : Measure (PointConfig ℝ), IsContinuumGibbsMeasure volume φ z 0 P) := by
  have huniq (β : ℝ≥0) (P₁ P₂ : Measure (PointConfig ℝ))
      (hP₁ : IsContinuumGibbsMeasure volume unitStepPotential (1 / 8) β P₁)
      (hP₂ : IsContinuumGibbsMeasure volume unitStepPotential (1 / 8) β P₂) : P₁ = P₂ :=
    let ⟨_, _, hj⟩ := exists_jansenClusterBound_unitStep β
    eq_of_isContinuumGibbsMeasure_of_jansenClusterBound isSymmetricPairPotential_unitStep
      measurable_unitStep hj hP₁ hP₂
  exact ⟨⟨⟨PointConfig.empty, PointConfig.singleton 0, fun h ↦ by
      simpa [PointConfig.pts_empty, PointConfig.pts_singleton] using congrArg PointConfig.pts h⟩⟩,
    unitStepPotential, 1 / 8, ⟨0, 0, by simp [unitStepPotential]⟩,
    isSymmetricPairPotential_unitStep, measurable_unitStep, by norm_num,
    exists_jansenClusterBound_unitStep, huniq, poissonConfigMeasure (1 / 8) volume,
    isContinuumGibbsMeasure_poissonConfigMeasure_of_zero_beta volume unitStepPotential (1 / 8),
    fun P hP ↦ huniq 0 P _ hP
      (isContinuumGibbsMeasure_poissonConfigMeasure_of_zero_beta volume unitStepPotential (1 / 8))⟩
end Witnesses
end ProbabilityTheory
