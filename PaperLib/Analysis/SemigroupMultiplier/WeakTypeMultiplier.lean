/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.HormanderEstimate
public import PaperLib.Analysis.SemigroupMultiplier.BadFunctionSmoothing
public import PaperLib.Analysis.SemigroupMultiplier.WhitneyPartition

import PaperLib.Analysis.MetricMeasure.PoincareInequality
import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.MeasureTheory.Function.Lp.Adjoint
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.General

/-!
# Weak-Type `(1, 1)` and `Lᵖ` Spectral Multiplier Theorem

This file establishes the Duong–Ouhabaz–Sikora spectral multiplier theorem on a space of
homogeneous type `(Y, dist, μ)` satisfying polynomial volume doubling `(D)`, upper Gaussian heat
kernel bounds `(UG)`, Chapman–Kolmogorov composition, and the scale-invariant Plancherel condition
`(P_q)` (`1 ≤ q ≤ ∞`) with smoothness `β > d / 2`:

1. **Weak-type `(1, 1)` endpoint**: `spectralMultiplierOnPos E m` satisfies a weak-type `(1, 1)`
   inequality on `L²(μ)` with constant proportional to
   `scaleSobolevNorm dyadicPartitionCutoff q β m`, proved via a Calderón–Zygmund decomposition on
   the superlevel set of the uncentered Hardy–Littlewood maximal function, Whitney
   disjointification, heat-smoothed `L²` regularity (`BadFunctionSmoothing`), and the
   Duong–McIntosh exterior-ball `L¹` estimate (`HormanderEstimate`).
2. **Sharp Marcinkiewicz interpolation (`1 < p < 2`)**: for any bounded `ℂ`-linear operator
   `T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ` with weak-type `(1, 1)` constant `A` and `‖T‖ ≤ B`, rescaled
   Marcinkiewicz interpolation gives the geometric-mean `Lᵖ` bound with constant
   `C_p · A ^ ((2 - p) / p) · B ^ (2 * (p - 1) / p)`.
3. **Full `Lᵖ` (`1 < p < ∞`) boundedness and unique `Lᵖ` extension**: combining `1 < p < 2`,
   `p = 2`, and `2 < p < ∞` via Hilbert-space adjoint duality yields uniform `Lᵖ` estimates and a
   unique continuous `ℂ`-linear extension
   `Lp ℂ (ENNReal.ofReal p) μ →L[ℂ] Lp ℂ (ENNReal.ofReal p) μ`.

## Main declarations

* `MeasureTheory.exists_weakType_spectralMultiplierOnPos`: weak-type `(1, 1)` spectral multiplier
  bound on `L²(μ)` in `ℝ≥0∞`.
* `MeasureTheory.exists_weakType_spectralMultiplierOnPos_ofReal`: real-level weak-type `(1, 1)`
  bound in terms of `t > 0` and `eLpNorm f 1 μ`.
* `MeasureTheory.eLpNorm_le_interpolated_of_weakType_and_L2`: sharp geometric-mean Marcinkiewicz
  interpolation between weak `(1, 1)` and strong `(2, 2)` for `1 < p < 2`.
* `MeasureTheory.exists_eLpNorm_spectralMultiplierOnPos_le_of_lt_two`: `Lᵖ` spectral multiplier
  bound for `1 < p < 2`.
* `MeasureTheory.exists_eLpNorm_spectralMultiplierOnPos_le`: full `Lᵖ` spectral multiplier bound
  for all `1 < p < ∞`.
* `MeasureTheory.exists_strongTypeExtension_spectralMultiplierOnPos`: unique continuous `ℂ`-linear
  extension of `spectralMultiplierOnPos E m` to `Lp ℂ (ENNReal.ofReal p) μ` for `1 < p < ∞`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Real InnerProductSpace ComplexConjugate
open MeasureTheory Metric Set Filter Topology Real TemperedDistribution TauCeti
open PaperLib.Spectral PaperLib.MeasureTheory

namespace MeasureTheory

/-! ### 1. Auxiliary Degeneracy, Lebesgue Differentiation, and Whitney Disjointification Helpers -/

section Helpers

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] {μ : Measure Y}

/-- Under `(D)`, `(UG)`, and `IsSemigroupKernel`, if any positive-radius ball has infinite measure,
then `spectralMultiplierOnPos E m = 0`. -/
private lemma spectralMultiplierOnPos_eq_zero_of_measure_ball_eq_top [OpensMeasurableSpace Y]
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) {x₀ : Y} {r₀ : ℝ} (hr₀ : 0 < r₀) (htop : μ (ball x₀ r₀) = ⊤)
    (m : ℝ → ℂ) :
    spectralMultiplierOnPos E m = 0 := by
  have hj0 : ∀ j : ℤ, ∀ᶠ lam in E.ae, lam ∉ Icc ((2 : ℝ) ^ j / 2) (2 * (2 : ℝ) ^ j) := fun j ↦ by
    set R : ℝ := (2 : ℝ) ^ j
    have hR : 0 < R := zpow_pos two_pos j
    let g : BoundedBorelFunction ℝ := BoundedBorelFunction.ofFunction
      (fun lam ↦ if lam ∈ Icc (R / 2) (2 * R) then (1 : ℂ) else 0)
      (Measurable.ite measurableSet_Icc measurable_const measurable_const)
      ⟨1, zero_le_one, fun lam ↦ by split_ifs <;> simp⟩
    have hg_supp : ∀ lam, lam ∉ Icc (R / 2) (2 * R) → g lam = 0 := fun lam hlam ↦ by
      dsimp only [g]
      rw [BoundedBorelFunction.ofFunction_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hlam]
    have hEg0 : E.integral g = 0 := by
      ext f : 1
      rw [zero_apply]
      refine Lp.ext ?_
      obtain ⟨_, hrep0⟩ := inner_integral_eq_heatMultiplierKernel_zero hD hUG hK hR g hg_supp
      filter_upwards [hrep0 f, Lp.coeFn_zero ℂ 2 μ] with x hx1 hx2
      rw [hx1, hx2, Pi.zero_apply]
      refine integral_eq_zero_of_ae (.of_forall fun z ↦ ?_)
      dsimp only [Pi.zero_apply]
      have hz_top : μ (ball z (1 / Real.sqrt R)) = ⊤ :=
        (hD.measure_ball_eq_top_iff x₀ z hr₀ (by positivity)).mp htop
      rw [heatMultiplierKernel_eq_scaledHeatKernel,
        scaledHeatKernel_eq_zero_of_measure_ball_eq_top hD hUG hK hR _ 0 x z hz_top, zero_mul]
    have hae := ae_norm_le_of_norm_integral_le E g le_rfl (by simp [hEg0])
    filter_upwards [hae] with lam hlam hmem
    have hval : g lam = 1 := by
      dsimp only [g]
      rw [BoundedBorelFunction.ofFunction_apply, ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
    rw [hval, norm_one] at hlam
    linarith
  have hnonpos : ∀ᶠ lam in E.ae, ¬(0 < lam) := by
    rw [E.eventually_ae_iff]
    intro ξ
    have hall : ∀ᵐ lam ∂(E.diag ξ), ∀ j : ℤ, lam ∉ Icc ((2 : ℝ) ^ j / 2) (2 * (2 : ℝ) ^ j) :=
      ae_all_iff.mpr fun j ↦ E.ae_diag_of_ae ξ (hj0 j)
    filter_upwards [hall] with lam hlam hpos
    obtain ⟨j, hj⟩ : ∃ j : ℤ, lam ∈ Icc ((2 : ℝ) ^ j / 2) (2 * (2 : ℝ) ^ j) := by
      refine ⟨⌊Real.logb 2 lam⌋, ?_, ?_⟩
      · have hle : (2 : ℝ) ^ ⌊Real.logb 2 lam⌋ ≤ lam := by
          rw [← Real.rpow_intCast 2]
          conv_rhs => rw [← Real.rpow_logb two_pos one_lt_two.ne' hpos]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two (Int.floor_le _)
        linarith
      · have hlt : lam < (2 : ℝ) ^ (⌊Real.logb 2 lam⌋ + 1) := by
          rw [← Real.rpow_intCast 2]
          conv_lhs => rw [← Real.rpow_logb two_pos one_lt_two.ne' hpos]
          exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two
            (by push_cast; exact Int.lt_floor_add_one _)
        rw [zpow_add_one₀ two_ne_zero] at hlt
        linarith
    exact hlam j hj
  have hess0 : spectralEssSupOnPos E m = 0 := by
    refine le_antisymm ?_ zero_le
    rw [spectralEssSupOnPos_le_iff]
    filter_upwards [hnonpos] with lam hlam hpos
    exact absurd hpos hlam
  have hnorm0 : ‖spectralMultiplierOnPos E m‖ ≤ 0 := by
    simpa [hess0] using norm_spectralMultiplierOnPos_le E m
  exact norm_le_zero_iff.mp hnorm0

/-- Almost-everywhere pointwise domination of `‖f x‖ₑ` by `uncenteredMaximalFunction μ f x` for
`f : Lp ℂ 2 μ` on a separable Borel polynomial doubling space with positive finite ball measures. -/
private lemma ae_enorm_le_uncenteredMaximalFunction [BorelSpace Y]
    [TopologicalSpace.SeparableSpace Y] {d C_d : ℝ} (hD : IsPolyDoublingMeasure μ d C_d)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤) (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, ‖(f : Y → ℂ) x‖ₑ ≤ TauCeti.uncenteredMaximalFunction μ (f : Y → ℂ) x := by
  have : SecondCountableTopology Y := UniformSpace.secondCountable_of_separable Y
  have : IsLocallyFiniteMeasure μ :=
    ⟨fun x ↦ ⟨ball x 1, ball_mem_nhds x one_pos, (hBall x 1 one_pos).2⟩⟩
  have : μ.IsOpenPosMeasure := ⟨fun U hU hUne ↦ by
    obtain ⟨x, hx⟩ := hUne
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
    exact ((hBall x r hr).1.trans_le (measure_mono hsub)).ne'⟩
  have hloc : LocallyIntegrable (f : Y → ℂ) μ := by
    intro x
    refine ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩
    have : IsFiniteMeasure (μ.restrict (ball x 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (hBall x 1 one_pos).2⟩
    exact ((Lp.memLp f).restrict (ball x 1)).integrable one_le_two
  filter_upwards [hD.isDoublingMeasureWith.ae_isOpenBallLebesguePoint hloc] with x hx
  rw [isOpenBallLebesguePoint_iff] at hx
  have hle_max : ‖(f : Y → ℂ) x‖ₑ ≤ TauCeti.maximalFunction μ (f : Y → ℂ) x := by
    have hbound : ∀ r : ℝ, 0 < r →
        ‖⨍ z in ball x r, (f : Y → ℂ) z ∂μ‖ₑ ≤ TauCeti.maximalFunction μ (f : Y → ℂ) x :=
      fun r hr ↦ by
        have htop := (hBall x r hr).2.ne
        have h1 : ‖⨍ z in ball x r, (f : Y → ℂ) z ∂μ‖ₑ ≤
            ⨍⁻ z in ball x r, ‖(f : Y → ℂ) z‖ₑ ∂μ := by
          rw [setAverage_eq, setLAverage_eq, eNorm_smul, ← ofReal_norm, Real.norm_eq_abs,
            Measure.real_def, abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg),
            ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos (hBall x r hr).1.ne' htop),
            ENNReal.ofReal_toReal htop, div_eq_mul_inv, mul_comm _ (μ (ball x r))⁻¹]
          exact mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _
        exact h1.trans (TauCeti.setLAverage_le_maximalFunction μ (f : Y → ℂ) x hr)
    exact le_of_tendsto ((continuous_eNorm.tendsto _).comp hx)
      (eventually_nhdsWithin_of_forall fun r hr ↦ hbound r hr)
  exact hle_max.trans (TauCeti.maximalFunction_le_uncenteredMaximalFunction μ (f : Y → ℂ) x)

/-- Disjointification of a `WhitneyPartition Ω` preserving all core balls `ball i (r i / 2)` and
staying inside the covering balls `ball i (2 * r i) ⊆ Ω`. -/
private lemma exists_whitney_disjoint_sets [OpensMeasurableSpace Y] {Ω : Set Y}
    (hΩ_open : IsOpen Ω) (W : WhitneyPartition Ω) :
    ∃ Eset : W.S → Set Y,
      (∀ i, MeasurableSet (Eset i)) ∧
      (∀ i, ball i.1 (W.r i.1 / 2) ⊆ Eset i) ∧
      (∀ i, Eset i ⊆ ball i.1 (2 * W.r i.1)) ∧
      (∀ i, Eset i ⊆ Ω) ∧
      Pairwise (Function.onFun Disjoint Eset) ∧
      (⋃ i : W.S, Eset i) = Ω := by
  classical
  have : Countable W.S := W.countable.to_subtype
  obtain ⟨f_idx, hf_inj⟩ := Countable.exists_injective_nat W.S
  let idx : W.S ↪ ℕ := ⟨f_idx, hf_inj⟩
  let cores : Set Y := ⋃ j : W.S, ball j.1 (W.r j.1 / 2)
  let U : Set Y := Ω \ cores
  let extra : W.S → Set Y := fun i ↦
    (U ∩ ball i.1 (2 * W.r i.1)) \ ⋃ (j : W.S) (_ : idx j < idx i), ball j.1 (2 * W.r j.1)
  let Eset : W.S → Set Y := fun i ↦ ball i.1 (W.r i.1 / 2) ∪ extra i
  have hcores_meas : MeasurableSet cores :=
    MeasurableSet.iUnion fun _ ↦ measurableSet_ball
  have hU_meas : MeasurableSet U := hΩ_open.measurableSet.diff hcores_meas
  refine ⟨Eset, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine measurableSet_ball.union ((hU_meas.inter measurableSet_ball).diff ?_)
    exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_ball
  · intro i
    exact subset_union_left
  · intro i y hy
    rcases hy with hcore | hextra
    · exact ball_subset_ball (by linarith [W.r_pos i.1 (W.subset i.2)]) hcore
    · exact hextra.1.2
  · intro i y hy
    have h2 : y ∈ ball i.1 (2 * W.r i.1) := by
      rcases hy with hcore | hextra
      · exact ball_subset_ball (by linarith [W.r_pos i.1 (W.subset i.2)]) hcore
      · exact hextra.1.2
    exact W.four_ball_subset i (ball_subset_ball (by linarith [W.r_pos i.1 (W.subset i.2)]) h2)
  · intro i j hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro y hyi hyj
    rcases hyi with hci | hei <;> rcases hyj with hcj | hej
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      exact Set.disjoint_left.mp (W.disjoint_half i.2 j.2 hne) hci hcj
    · exact hej.1.1.2 (mem_iUnion.mpr ⟨i, hci⟩)
    · exact hei.1.1.2 (mem_iUnion.mpr ⟨j, hcj⟩)
    · rcases lt_or_gt_of_ne (idx.injective.ne hij) with hlt | hgt
      · exact hej.2 (mem_iUnion₂.mpr ⟨i, hlt, hei.1.2⟩)
      · exact hei.2 (mem_iUnion₂.mpr ⟨j, hgt, hej.1.2⟩)
  · refine Set.Subset.antisymm (iUnion_subset fun i y hy ↦ ?_) fun y hy ↦ ?_
    · have h2 : y ∈ ball i.1 (2 * W.r i.1) := by
        rcases hy with hcore | hextra
        · exact ball_subset_ball (by linarith [W.r_pos i.1 (W.subset i.2)]) hcore
        · exact hextra.1.2
      exact W.four_ball_subset i (ball_subset_ball (by linarith [W.r_pos i.1 (W.subset i.2)]) h2)
    · by_cases hcore : y ∈ cores
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hcore
        exact mem_iUnion.mpr ⟨i, Or.inl hi⟩
      · have hex : ∃ n : ℕ, ∃ k : W.S, idx k = n ∧ y ∈ ball k.1 (2 * W.r k.1) := by
          obtain ⟨k, hk⟩ := mem_iUnion.mp (W.cover hy)
          exact ⟨idx k, k, rfl, hk⟩
        set n₀ : ℕ := Nat.find hex
        obtain ⟨i, hi_idx, hi_ball⟩ := Nat.find_spec hex
        refine mem_iUnion.mpr ⟨i, Or.inr ⟨⟨⟨hy, hcore⟩, hi_ball⟩, ?_⟩⟩
        intro hmem
        obtain ⟨j, hj_lt, hj_ball⟩ := mem_iUnion₂.mp hmem
        rw [hi_idx] at hj_lt
        exact Nat.find_min hex hj_lt ⟨j, rfl, hj_ball⟩

omit [PseudoMetricSpace Y] in
/-- Chebyshev's inequality in `ℝ≥0∞` for `u : Lp ℂ 2 μ` at strict level `a`:
`a ^ 2 * μ {x | a < ‖u x‖ₑ} ≤ (eLpNorm u 2 μ) ^ 2`. -/
private lemma sq_mul_meas_lt_le_sq_eLpNorm_two (u : Lp ℂ 2 μ) (a : ℝ≥0∞) :
    a ^ 2 * μ {x | a < ‖(u : Y → ℂ) x‖ₑ} ≤ (eLpNorm (u : Y → ℂ) 2 μ) ^ 2 := by
  have hsub : {x | a < ‖(u : Y → ℂ) x‖ₑ} ⊆ {x | a ≤ ‖(u : Y → ℂ) x‖ₑ} :=
    fun _ (hx : a < _) ↦ le_of_lt hx
  have h1 := mul_meas_ge_le_pow_eLpNorm' (μ := μ) (p := 2) (by norm_num) (by norm_num)
    (f := (u : Y → ℂ)) a
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h1
  exact (mul_le_mul_right (measure_mono hsub) _).trans h1

omit [PseudoMetricSpace Y] in
/-- If `0 < s < ⊤`, then `s * μ {x | s / 4 < ‖u x‖ₑ} ≤ 16 * s⁻¹ * (eLpNorm u 2 μ) ^ 2`. -/
private lemma mul_meas_quarter_lt_le (u : Lp ℂ 2 μ) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs_top : s ≠ ⊤) :
    s * μ {x | s / 4 < ‖(u : Y → ℂ) x‖ₑ} ≤ 16 * s⁻¹ * (eLpNorm (u : Y → ℂ) 2 μ) ^ 2 := by
  have hcheb := sq_mul_meas_lt_le_sq_eLpNorm_two u (s / 4)
  have h16 : (s / 4) ^ 2 = s ^ 2 * 16⁻¹ := by
    rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow]
    norm_num
  rw [h16] at hcheb
  have h16_ne0 : (16 : ℝ≥0∞) ≠ 0 := by norm_num
  have h16_top : (16 : ℝ≥0∞) ≠ ⊤ := by norm_num
  calc s * μ {x | s / 4 < ‖(u : Y → ℂ) x‖ₑ}
      = 16 * s⁻¹ * (s ^ 2 * 16⁻¹ * μ {x | s / 4 < ‖(u : Y → ℂ) x‖ₑ}) := by
        have hcancel : 16 * s⁻¹ * (s ^ 2 * 16⁻¹) = s := by
          calc 16 * s⁻¹ * (s ^ 2 * 16⁻¹)
              = (16 * 16⁻¹) * (s⁻¹ * s) * s := by ring
            _ = 1 * 1 * s := by
                rw [ENNReal.mul_inv_cancel h16_ne0 h16_top, ENNReal.inv_mul_cancel hs0 hs_top]
            _ = s := by ring
        rw [← mul_assoc, hcancel]
    _ ≤ 16 * s⁻¹ * (eLpNorm (u : Y → ℂ) 2 μ) ^ 2 := mul_le_mul_right hcheb _

omit [PseudoMetricSpace Y] in
/-- Tail `L²` convergence for a countable measurable partition `⋃ i, Eset i = Ω` enumerated via an
injection `idx : ι ↪ ℕ`. -/
private lemma tendsto_sq_eLpNorm_partition_rem_zero {ι : Type*}
    {Ω : Set Y} (hΩ_meas : MeasurableSet Ω) (idx : ι ↪ ℕ) (Eset : ι → Set Y)
    (hEmeas : ∀ i, MeasurableSet (Eset i)) (hEΩ : ∀ i, Eset i ⊆ Ω)
    (hEdisj : Pairwise (Function.onFun Disjoint Eset)) (hEunion : (⋃ i, Eset i) = Ω)
    (f : Lp ℂ 2 μ) (g : Lp ℂ 2 μ) (hg_ae : (g : Y → ℂ) =ᵐ[μ] Ωᶜ.indicator (f : Y → ℂ))
    (b : ι → Lp ℂ 2 μ) (hb_ae : ∀ i, (b i : Y → ℂ) =ᵐ[μ] (Eset i).indicator (f : Y → ℂ)) :
    let F : ℕ → Finset ι := fun N ↦ (Finset.range N).preimage idx (fun _ _ _ _ h ↦ idx.injective h)
    Tendsto (fun N ↦ (eLpNorm ((f - g - ∑ i ∈ F N, b i : Lp ℂ 2 μ) : Y → ℂ) 2 μ) ^ 2)
      atTop (𝓝 0) := by
  intro F
  let f₀ : Y → ℂ := (Lp.aestronglyMeasurable f).mk (f : Y → ℂ)
  have hf₀_meas : Measurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hf₀_ae : (f : Y → ℂ) =ᵐ[μ] f₀ := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hsq_eq : ∀ N : ℕ,
      (eLpNorm ((f - g - ∑ i ∈ F N, b i : Lp ℂ 2 μ) : Y → ℂ) 2 μ) ^ 2 =
        ∫⁻ x, (Ω \ ⋃ i ∈ F N, Eset i).indicator (fun z ↦ ‖f₀ z‖ₑ ^ (2 : ℝ)) x ∂μ := fun N ↦ by
    have hpow : (eLpNorm ((f - g - ∑ i ∈ F N, b i : Lp ℂ 2 μ) : Y → ℂ) 2 μ) ^ 2 =
        ∫⁻ x, ‖((f - g - ∑ i ∈ F N, b i : Lp ℂ 2 μ) : Y → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable _), ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul]
      norm_num
    rw [hpow]
    have hfin_b : ∀ᵐ x ∂μ, ∀ i ∈ F N, (b i : Y → ℂ) x = (Eset i).indicator (f : Y → ℂ) x :=
      (ae_ball_iff (F N).countable_toSet).mpr fun i _ ↦ hb_ae i
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (f - g) (∑ i ∈ F N, b i), Lp.coeFn_sub f g,
      hg_ae, Lp.coeFn_finsetSum (F N) b, hfin_b, hf₀_ae] with x hsub1 hsub2 hxg hsum hb hf₀
    rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hxg, hsum, Finset.sum_apply]
    have hsum_ind : ∑ i ∈ F N, (b i : Y → ℂ) x = (⋃ i ∈ F N, Eset i).indicator (f : Y → ℂ) x := by
      have heq : ∑ i ∈ F N, (b i : Y → ℂ) x = ∑ i ∈ F N, (Eset i).indicator (f : Y → ℂ) x :=
        Finset.sum_congr rfl fun i hi ↦ hb i hi
      rw [heq]
      by_cases hxU : x ∈ ⋃ i ∈ F N, Eset i
      · rw [indicator_of_mem hxU]
        obtain ⟨i₀, hi₀, hxi₀⟩ := mem_iUnion₂.mp hxU
        rw [Finset.sum_eq_single i₀]
        · exact indicator_of_mem hxi₀ _
        · intro j _ hne
          exact indicator_of_notMem (fun hxj ↦ Set.disjoint_left.mp (hEdisj hne) hxj hxi₀) _
        · intro hnot; exact absurd hi₀ hnot
      · rw [indicator_of_notMem hxU]
        refine Finset.sum_eq_zero fun i hi ↦ indicator_of_notMem (fun hxi ↦ ?_) _
        exact hxU (mem_iUnion₂.mpr ⟨i, hi, hxi⟩)
    rw [hsum_ind]
    by_cases hxΩ : x ∈ Ω
    · have hxc : x ∉ Ωᶜ := fun h ↦ h hxΩ
      rw [indicator_of_notMem hxc, sub_zero]
      by_cases hxU : x ∈ ⋃ i ∈ F N, Eset i
      · have hnot : x ∉ Ω \ ⋃ i ∈ F N, Eset i := fun h ↦ h.2 hxU
        rw [indicator_of_mem hxU, sub_self, eNorm_zero, indicator_of_notMem hnot,
          ENNReal.zero_rpow_of_pos two_pos]
      · have hmem : x ∈ Ω \ ⋃ i ∈ F N, Eset i := ⟨hxΩ, hxU⟩
        rw [indicator_of_notMem hxU, sub_zero, indicator_of_mem hmem, hf₀]
    · rw [indicator_of_mem hxΩ, sub_self, zero_sub]
      have hxU : x ∉ ⋃ i ∈ F N, Eset i := fun h ↦ by
        obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp h
        exact hxΩ (hEΩ i hi)
      have hnot : x ∉ Ω \ ⋃ i ∈ F N, Eset i := fun h ↦ hxΩ h.1
      rw [indicator_of_notMem hxU, neg_zero, eNorm_zero, indicator_of_notMem hnot,
        ENNReal.zero_rpow_of_pos two_pos]
  simp_rw [hsq_eq]
  have hdom_fin : ∫⁻ x, ‖f₀ x‖ₑ ^ (2 : ℝ) ∂μ ≠ ⊤ := by
    have hlt := (Lp.memLp f).eLpNorm_lt_top
    rw [eLpNorm_congr_ae hf₀_ae, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hf₀_meas.aestronglyMeasurable, ENNReal.toReal_ofNat] at hlt
    exact ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp hlt).ne
  have htend0 : Tendsto (fun N ↦ ∫⁻ x,
      (Ω \ ⋃ i ∈ F N, Eset i).indicator (fun z ↦ ‖f₀ z‖ₑ ^ (2 : ℝ)) x ∂μ)
      atTop (𝓝 (∫⁻ _ : Y, (0 : ℝ≥0∞) ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun x ↦ ‖f₀ x‖ₑ ^ (2 : ℝ))
      (fun N ↦ ?_) (fun N ↦ .of_forall fun x ↦ indicator_le_self _ _ x) hdom_fin
      (.of_forall fun x ↦ ?_)
    · have hU_meas : MeasurableSet (Ω \ ⋃ i ∈ F N, Eset i) :=
        hΩ_meas.diff (MeasurableSet.biUnion (F N).countable_toSet fun i _ ↦ hEmeas i)
      exact (hf₀_meas.eNorm.pow_const (2 : ℝ)).indicator hU_meas
    · by_cases hxΩ : x ∈ Ω
      · rw [← hEunion] at hxΩ
        obtain ⟨i, hi⟩ := mem_iUnion.mp hxΩ
        refine tendsto_atTop_of_eventually_const (i₀ := idx i + 1) fun N hN ↦ ?_
        have hiFN : i ∈ F N := Finset.mem_preimage.mpr (Finset.mem_range.mpr (by omega))
        have hnot : x ∉ Ω \ ⋃ j ∈ F N, Eset j := fun h ↦ h.2 (mem_iUnion₂.mpr ⟨i, hiFN, hi⟩)
        exact indicator_of_notMem hnot _
      · refine tendsto_const_nhds.congr fun N ↦ ?_
        have hnot : x ∉ Ω \ ⋃ j ∈ F N, Eset j := fun h ↦ hxΩ h.1
        exact (indicator_of_notMem hnot _).symm
  simpa only [lintegral_zero] using htend0

end Helpers

/-! ### 2. Weak-Type `(1, 1)` Spectral Multiplier Theorem -/

section WeakType

universe u

variable {Y : Type u} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace.SeparableSpace Y] {μ : Measure Y}

omit [BorelSpace Y] [TopologicalSpace.SeparableSpace Y] in
/-- On each disjointified Whitney cell `E_i` with core ball `ball x_i (r_i / 2) ⊆ E_i ⊆
`ball x_i (2 r_i)`, the `L¹` integral of `f` over `E_i` is bounded by
`C_d * 30 ^ d * lam * μ (E_i)`. -/
private lemma whitney_bad_piece_avg_le
    {d C_d : ℝ} (hD : IsPolyDoublingMeasure μ d C_d)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    {f : Lp ℂ 2 μ} {lam : ℝ≥0∞} {Ω : Set Y}
    (hΩ_eq : Ω = {x | lam < TauCeti.uncenteredMaximalFunction μ (f : Y → ℂ) x})
    (W : WhitneyPartition Ω) {i : W.S} {E_i : Set Y}
    (hEmeas : MeasurableSet E_i) (hEcore : ball i.1 (W.r i.1 / 2) ⊆ E_i)
    (hEball : E_i ⊆ ball i.1 (2 * W.r i.1))
    {b_i : Lp ℂ 2 μ} (hb_ae : (b_i : Y → ℂ) =ᵐ[μ] E_i.indicator (f : Y → ℂ)) :
    ∫⁻ y in E_i, ‖(b_i : Y → ℂ) y‖ₑ ∂μ ≤
      ENNReal.ofReal (C_d * (30 : ℝ) ^ d) * lam * μ E_i := by
  obtain ⟨z_i, hz_ball, hz_compl⟩ := W.fifteen_ball_meets_compl i
  rw [hΩ_eq] at hz_compl
  have havg_le : ⨍⁻ y in ball i.1 (15 * W.r i.1), ‖(f : Y → ℂ) y‖ₑ ∂μ ≤ lam :=
    (TauCeti.setLAverage_le_uncenteredMaximalFunction μ (f : Y → ℂ) hz_ball).trans
      (not_lt.mp hz_compl)
  have h15_int : ∫⁻ y in ball i.1 (15 * W.r i.1), ‖(f : Y → ℂ) y‖ₑ ∂μ ≤
      lam * μ (ball i.1 (15 * W.r i.1)) := by
    have hr15 : 0 < 15 * W.r i.1 := by linarith [W.r_pos i.1 (W.subset i.2)]
    rw [setLAverage_eq] at havg_le
    calc ∫⁻ y in ball i.1 (15 * W.r i.1), ‖(f : Y → ℂ) y‖ₑ ∂μ
        = (∫⁻ y in ball i.1 (15 * W.r i.1), ‖(f : Y → ℂ) y‖ₑ ∂μ) /
            μ (ball i.1 (15 * W.r i.1)) * μ (ball i.1 (15 * W.r i.1)) := by
          rw [ENNReal.div_mul_cancel (hBall i.1 _ hr15).1.ne' (hBall i.1 _ hr15).2.ne]
      _ ≤ lam * μ (ball i.1 (15 * W.r i.1)) := mul_le_mul_left havg_le _
  have hvol : μ (ball i.1 (15 * W.r i.1)) ≤ ENNReal.ofReal (C_d * (30 : ℝ) ^ d) * μ E_i := by
    have h1 := hD.measure_ball_mul_le i.1 (half_pos (W.r_pos i.1 (W.subset i.2)))
      (show (1 : ℝ) ≤ 30 by norm_num)
    rw [show (30 : ℝ) * (W.r i.1 / 2) = 15 * W.r i.1 by ring] at h1
    exact h1.trans (mul_le_mul_right (measure_mono hEcore) _)
  calc ∫⁻ y in E_i, ‖(b_i : Y → ℂ) y‖ₑ ∂μ
      = ∫⁻ y in E_i, ‖(f : Y → ℂ) y‖ₑ ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae hb_ae, ae_restrict_mem hEmeas] with y hy hmem
        rw [hy, indicator_of_mem hmem]
    _ ≤ ∫⁻ y in ball i.1 (15 * W.r i.1), ‖(f : Y → ℂ) y‖ₑ ∂μ :=
        lintegral_mono_set (hEball.trans (ball_subset_ball
          (by linarith [W.r_pos i.1 (W.subset i.2)])))
    _ ≤ lam * μ (ball i.1 (15 * W.r i.1)) := h15_int
    _ ≤ lam * (ENNReal.ofReal (C_d * (30 : ℝ) ^ d) * μ E_i) := mul_le_mul_right hvol _
    _ = ENNReal.ofReal (C_d * (30 : ℝ) ^ d) * lam * μ E_i := by ring

omit [BorelSpace Y] [TopologicalSpace.SeparableSpace Y] in
/-- Weak-type tail bound outside `Ω` for a finite sum of rough bad pieces
`∑ i ∈ F, T (b i - P_{ρ_i²} (b i))` via Markov's inequality and the Hörmander estimate. -/
private lemma roughSum_compl_meas_le
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    {C_DM : ℝ} {M_e : ℝ≥0∞} (s : ℝ≥0∞) {Ω : Set Y} (hΩ_meas : MeasurableSet Ω)
    (W : WhitneyPartition Ω) (F : Finset W.S)
    {Eset : W.S → Set Y} (hEmeas : ∀ i, MeasurableSet (Eset i))
    (hEdisj : Pairwise (Function.onFun Disjoint Eset))
    {f : Lp ℂ 2 μ} {b : W.S → Lp ℂ 2 μ}
    (hb_supp_ball : ∀ i : W.S, ∀ᵐ y ∂μ, y ∉ ball i.1 (2 * W.r i.1) → (b i : Y → ℂ) y = 0)
    (hb_lint : ∀ i : W.S, ∫⁻ y, ‖(b i : Y → ℂ) y‖ₑ ∂μ = ∫⁻ y in Eset i, ‖(f : Y → ℂ) y‖ₑ ∂μ)
    (hDM_m : ∀ (y : Y) {r : ℝ}, 0 < r → ∀ (u : Lp ℂ 2 μ),
      (∀ᵐ z ∂μ, z ∉ ball y r → (u : Y → ℂ) z = 0) →
      ∫⁻ x in (ball y (2 * r))ᶜ,
          ‖(T (u - semigroupOp E ((r ^ 2 : ℝ) : ℂ) u) : Y → ℂ) x‖ₑ ∂μ ≤
        ENNReal.ofReal C_DM * M_e * ∫⁻ z, ‖(u : Y → ℂ) z‖ₑ ∂μ) :
    s * μ (Ωᶜ ∩ {x | s / 4 <
        ‖((∑ i ∈ F, T (b i - semigroupOp E (((2 * W.r i.1) ^ 2 : ℝ) : ℂ) (b i)) :
          Lp ℂ 2 μ) : Y → ℂ) x‖ₑ}) ≤
      ENNReal.ofReal (4 * C_DM) * M_e * ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ := by
  let rough : Lp ℂ 2 μ := ∑ i ∈ F, T (b i - semigroupOp E (((2 * W.r i.1) ^ 2 : ℝ) : ℂ) (b i))
  have hmarkov : (s / 4) * μ (Ωᶜ ∩ {x | s / 4 < ‖(rough : Y → ℂ) x‖ₑ}) ≤
      ∫⁻ x in Ωᶜ, ‖(rough : Y → ℂ) x‖ₑ ∂μ := by
    have hset_eq : μ (Ωᶜ ∩ {x | s / 4 < ‖(rough : Y → ℂ) x‖ₑ}) =
        (μ.restrict Ωᶜ) {x | s / 4 < ‖(rough : Y → ℂ) x‖ₑ} := by
      rw [Measure.restrict_apply' hΩ_meas.compl, Set.inter_comm]
    rw [hset_eq]
    have hsub : {x | s / 4 < ‖(rough : Y → ℂ) x‖ₑ} ⊆ {x | s / 4 ≤ ‖(rough : Y → ℂ) x‖ₑ} :=
      fun _ (hx : s / 4 < _) ↦ le_of_lt hx
    exact (mul_le_mul_right (measure_mono hsub) _).trans
      (mul_meas_ge_le_lintegral₀ (Lp.aestronglyMeasurable _).eNorm.restrict (s / 4))
  have hsum_ae : ∀ᵐ x ∂μ, ‖(rough : Y → ℂ) x‖ₑ ≤
      ∑ i ∈ F, ‖(T (b i - semigroupOp E (((2 * W.r i.1) ^ 2 : ℝ) : ℂ) (b i)) : Y → ℂ) x‖ₑ := by
    filter_upwards [Lp.coeFn_finsetSum F
      (fun i ↦ T (b i - semigroupOp E (((2 * W.r i.1) ^ 2 : ℝ) : ℂ) (b i)))] with x hx
    rw [hx, Finset.sum_apply]; exact eNorm_sum_le _ _
  have hL1_rough : ∫⁻ x in Ωᶜ, ‖(rough : Y → ℂ) x‖ₑ ∂μ ≤
      ENNReal.ofReal C_DM * M_e * ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ := by
    calc ∫⁻ x in Ωᶜ, ‖(rough : Y → ℂ) x‖ₑ ∂μ
        ≤ ∫⁻ x in Ωᶜ, ∑ i ∈ F,
            ‖(T (b i - semigroupOp E (((2 * W.r i.1) ^ 2 : ℝ) : ℂ) (b i)) : Y → ℂ) x‖ₑ ∂μ :=
          lintegral_mono_ae (ae_restrict_of_ae hsum_ae)
      _ = ∑ i ∈ F, ∫⁻ x in Ωᶜ,
            ‖(T (b i - semigroupOp E (((2 * W.r i.1) ^ 2 : ℝ) : ℂ) (b i)) : Y → ℂ) x‖ₑ ∂μ :=
          lintegral_finsetSum' _ fun i _ ↦ (Lp.aestronglyMeasurable _).eNorm.restrict
      _ ≤ ∑ i ∈ F, ∫⁻ x in (ball i.1 (2 * (2 * W.r i.1)))ᶜ,
            ‖(T (b i - semigroupOp E (((2 * W.r i.1) ^ 2 : ℝ) : ℂ) (b i)) : Y → ℂ) x‖ₑ ∂μ := by
          refine Finset.sum_le_sum fun i _ ↦ lintegral_mono_set ?_
          rw [show 2 * (2 * W.r i.1) = 4 * W.r i.1 by ring]
          exact Set.compl_subset_compl.mpr (W.four_ball_subset i)
      _ ≤ ∑ i ∈ F, ENNReal.ofReal C_DM * M_e * ∫⁻ z, ‖(b i : Y → ℂ) z‖ₑ ∂μ :=
          Finset.sum_le_sum fun i _ ↦
            hDM_m i.1 (mul_pos two_pos (W.r_pos i.1 (W.subset i.2))) (b i) (hb_supp_ball i)
      _ = ENNReal.ofReal C_DM * M_e * ∑ i ∈ F, ∫⁻ z in Eset i, ‖(f : Y → ℂ) z‖ₑ ∂μ := by
          rw [← Finset.mul_sum]; exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ hb_lint i)
      _ = ENNReal.ofReal C_DM * M_e * ∫⁻ z in ⋃ i ∈ F, Eset i, ‖(f : Y → ℂ) z‖ₑ ∂μ := by
          rw [lintegral_biUnion_finset (fun i _ j _ hij ↦ hEdisj hij) (fun i _ ↦ hEmeas i)]
      _ ≤ ENNReal.ofReal C_DM * M_e * ∫⁻ z, ‖(f : Y → ℂ) z‖ₑ ∂μ :=
          mul_le_mul_right (setLIntegral_le_lintegral _ _) _
  have h4 : (4 : ℝ≥0∞) * (s / 4) = s := by
    rw [div_eq_mul_inv, mul_comm s, ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  calc s * μ (Ωᶜ ∩ {x | s / 4 < ‖(rough : Y → ℂ) x‖ₑ})
      = 4 * ((s / 4) * μ (Ωᶜ ∩ {x | s / 4 < ‖(rough : Y → ℂ) x‖ₑ})) := by
        rw [← mul_assoc, h4]
    _ ≤ 4 * (ENNReal.ofReal C_DM * M_e * ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ) :=
        mul_le_mul_right (hmarkov.trans hL1_rough) 4
    _ = ENNReal.ofReal (4 * C_DM) * M_e * ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring

omit [PseudoMetricSpace Y] [BorelSpace Y] [TopologicalSpace.SeparableSpace Y] in
/-- Distribution-function union bound for a four-term decomposition `u = u₁ + u₂ + u₃ + u₄` in
`Lp ℂ 2 μ`, restricting the third term `u₃` to `Ωᶜ` at the cost of `μ Ω`. -/
private lemma meas_lt_decomp_four_le (Ω : Set Y) (s : ℝ≥0∞) (u₁ u₂ u₃ u₄ : Lp ℂ 2 μ) :
    μ {x | s < ‖((u₁ + u₂ + u₃ + u₄ : Lp ℂ 2 μ) : Y → ℂ) x‖ₑ} ≤
      μ Ω + μ {x | s / 4 < ‖(u₁ : Y → ℂ) x‖ₑ} + μ {x | s / 4 < ‖(u₂ : Y → ℂ) x‖ₑ} +
        μ (Ωᶜ ∩ {x | s / 4 < ‖(u₃ : Y → ℂ) x‖ₑ}) + μ {x | s / 4 < ‖(u₄ : Y → ℂ) x‖ₑ} := by
  have hsub_ae : {x | s < ‖((u₁ + u₂ + u₃ + u₄ : Lp ℂ 2 μ) : Y → ℂ) x‖ₑ} ≤ᵐ[μ]
      Ω ∪ {x | s / 4 < ‖(u₁ : Y → ℂ) x‖ₑ} ∪ {x | s / 4 < ‖(u₂ : Y → ℂ) x‖ₑ} ∪
        (Ωᶜ ∩ {x | s / 4 < ‖(u₃ : Y → ℂ) x‖ₑ}) ∪ {x | s / 4 < ‖(u₄ : Y → ℂ) x‖ₑ} := by
    filter_upwards [Lp.coeFn_add (u₁ + u₂ + u₃) u₄, Lp.coeFn_add (u₁ + u₂) u₃,
      Lp.coeFn_add u₁ u₂] with x hx1 hx2 hx3 hlt
    by_contra hnot
    simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_or, not_and,
      not_lt] at hnot hlt
    have hsum4 : s / 4 + s / 4 + s / 4 + s / 4 = s := by
      calc s / 4 + s / 4 + s / 4 + s / 4 = 4 * (s / 4) := by ring
        _ = s := by
            rw [div_eq_mul_inv, mul_comm s, ← mul_assoc,
              ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    refine (hlt.trans_le ?_).false
    rw [hx1, Pi.add_apply, hx2, Pi.add_apply, hx3, Pi.add_apply, ← hsum4]
    exact (eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans
      (add_le_add ((eNorm_add_le _ _).trans (add_le_add hnot.1.1.1.2 hnot.1.1.2))
        (hnot.1.2 hnot.1.1.1.1))) hnot.2)
  refine (measure_mono_ae hsub_ae).trans ?_
  refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
  exact measure_union_le _ _

/-- Core non-degenerate case of the Duong–Ouhabaz–Sikora weak-type `(1, 1)` bound. -/
private lemma weakType_spectralMultiplierOnPos_core
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)}
    {d C_d C_2 C_DM C_sm β : ℝ} {q : ℝ≥0∞}
    (hD : IsPolyDoublingMeasure μ d C_d)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hC2 : 0 < C_2) (hCDM : 0 < C_DM) (hCsm : 0 < C_sm)
    {m : ℝ → ℂ} (hMe_lt : scaleSobolevNorm dyadicPartitionCutoff q β m < ⊤)
    (hM0 : scaleSobolevNorm dyadicPartitionCutoff q β m ≠ 0)
    (hT_norm : ‖spectralMultiplierOnPos E m‖ ≤
      C_2 * (scaleSobolevNorm dyadicPartitionCutoff q β m).toReal)
    (hDM_m : ∀ (y : Y) {r : ℝ}, 0 < r → ∀ (b : Lp ℂ 2 μ),
      (∀ᵐ z ∂μ, z ∉ ball y r → (b : Y → ℂ) z = 0) →
      ∫⁻ x in (ball y (2 * r))ᶜ,
          ‖(spectralMultiplierOnPos E m (b - semigroupOp E ((r ^ 2 : ℝ) : ℂ) b) : Y → ℂ) x‖ₑ ∂μ ≤
        ENNReal.ofReal C_DM * scaleSobolevNorm dyadicPartitionCutoff q β m *
          ∫⁻ z, ‖(b : Y → ℂ) z‖ₑ ∂μ)
    (hsm : ∀ {ι : Type u} (s : Finset ι) (x : ι → Y) (r : ι → ℝ) (Eset : ι → Set Y)
      (b : ι → Lp ℂ 2 μ) (Ω : Set Y) (A : ℝ≥0∞),
      (∀ i ∈ s, 0 < r i) → (∀ i ∈ s, MeasurableSet (Eset i)) →
      (∀ i ∈ s, Eset i ⊆ ball (x i) (r i)) → (∀ i ∈ s, Eset i ⊆ Ω) →
      Set.PairwiseDisjoint (s : Set ι) Eset →
      (∀ i ∈ s, ∀ᵐ y ∂μ, y ∉ Eset i → (b i : Y → ℂ) y = 0) →
      (∀ i ∈ s, ∫⁻ y in Eset i, ‖(b i : Y → ℂ) y‖ₑ ∂μ ≤ A * μ (Eset i)) →
      eLpNorm ((∑ i ∈ s, semigroupOp E (((r i) ^ 2 : ℝ) : ℂ) (b i) : Lp ℂ 2 μ) : Y → ℂ) 2 μ ≤
        ENNReal.ofReal C_sm * A * (μ Ω) ^ (1 / (2 : ℝ)))
    (f : Lp ℂ 2 μ) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs_top : s ≠ ⊤) :
    let D₀ : ℝ≥0 := (Real.toNNReal (C_d * (2 : ℝ) ^ d)) ^ 2
    let C_HL : ℝ := (D₀ : ℝ) ^ 6
    let K_30 : ℝ := C_d * (30 : ℝ) ^ d
    let C_w : ℝ := C_HL + 16 * C_2 ^ 2 + 16 * (C_2 * C_sm * K_30) ^ 2 * C_HL + 4 * C_DM
    s * μ {x | s < ‖(spectralMultiplierOnPos E m f : Y → ℂ) x‖ₑ} ≤
      ENNReal.ofReal C_w * scaleSobolevNorm dyadicPartitionCutoff q β m *
        ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ := by
  intro D₀ C_HL K_30 C_w
  have hCHL_nn : 0 ≤ C_HL := by positivity
  have hK30_pos : 0 < K_30 := mul_pos hD.const_pos (Real.rpow_pos_of_pos (by norm_num) d)
  set T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := spectralMultiplierOnPos E m
  set M_e : ℝ≥0∞ := scaleSobolevNorm dyadicPartitionCutoff q β m
  have hT_eLp : ∀ u : Lp ℂ 2 μ,
      eLpNorm (T u : Y → ℂ) 2 μ ≤ ENNReal.ofReal C_2 * M_e * eLpNorm (u : Y → ℂ) 2 μ := fun u ↦ by
    rw [← Lp.eNorm_def, ← Lp.eNorm_def]
    refine T.le_of_opENorm_le ?_ u
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal hMe_lt.ne, ← ENNReal.ofReal_mul hC2.le]
    exact ENNReal.ofReal_le_ofReal hT_norm
  set lam : ℝ≥0∞ := s / M_e
  have hlam_top : lam ≠ ⊤ := by
    dsimp only [lam]; rw [div_eq_mul_inv]
    exact ENNReal.mul_ne_top hs_top (ENNReal.inv_ne_top.mpr hM0)
  have hMe_lam : M_e * lam = s := by
    dsimp only [lam]
    rw [div_eq_mul_inv, mul_comm s, ← mul_assoc, ENNReal.mul_inv_cancel hM0 hMe_lt.ne, one_mul]
  set Ω : Set Y := {x | lam < TauCeti.uncenteredMaximalFunction μ (f : Y → ℂ) x}
  have hΩ_open : IsOpen Ω :=
    (TauCeti.lowerSemicontinuous_uncenteredMaximalFunction μ (f : Y → ℂ)).isOpen_preimage lam
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have hμΩ : s * μ Ω ≤ ENNReal.ofReal C_HL * M_e * ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ := by
    have hHL := hD.isDoublingMeasureWith.mul_measure_lt_uncenteredMaximalFunction_le (f : Y → ℂ) lam
    have hD6 : (D₀ : ℝ≥0∞) ^ 6 = ENNReal.ofReal C_HL := by
      dsimp only [C_HL]; rw [ENNReal.ofReal_pow D₀.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    calc s * μ Ω = M_e * (lam * μ Ω) := by rw [← mul_assoc, hMe_lam]
      _ ≤ M_e * ((D₀ : ℝ≥0∞) ^ 6 * ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ) := mul_le_mul_right hHL M_e
      _ = ENNReal.ofReal C_HL * M_e * ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ := by rw [hD6]; ring
  by_cases hΩc_ne : Ωᶜ.Nonempty
  swap
  · have hΩ_univ : Ω = univ := by
      rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hΩc_ne; exact hΩc_ne
    calc s * μ {x | s < ‖(T f : Y → ℂ) x‖ₑ}
        ≤ s * μ Ω := mul_le_mul_right (measure_mono (by rw [hΩ_univ]; exact subset_univ _)) s
      _ ≤ ENNReal.ofReal C_HL * M_e * ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ := hμΩ
      _ ≤ ENNReal.ofReal C_w * M_e * ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ := by
          gcongr; dsimp only [C_w]
          have hnn : 0 ≤ 16 * (C_2 * C_sm * K_30) ^ 2 * C_HL := by positivity
          linarith [sq_nonneg C_2]
  -- Good part `g = Ωᶜ.indicator f`.
  have hg_mem : MemLp (Ωᶜ.indicator (f : Y → ℂ)) 2 μ :=
    (Lp.memLp f).indicator hΩ_meas.compl.nullMeasurableSet
  set g : Lp ℂ 2 μ := hg_mem.toLp (Ωᶜ.indicator (f : Y → ℂ))
  have hg_L2_sq : (eLpNorm (g : Y → ℂ) 2 μ) ^ 2 ≤ lam * ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ := by
    have hg_ae : ∀ᵐ x ∂μ, ‖(g : Y → ℂ) x‖ₑ ≤ lam ∧ ‖(g : Y → ℂ) x‖ₑ ≤ ‖(f : Y → ℂ) x‖ₑ := by
      filter_upwards [hg_mem.coeFn_toLp, ae_enorm_le_uncenteredMaximalFunction hD hBall f] with
        x hxg hleb
      rw [hxg]
      by_cases hx : x ∈ Ωᶜ
      · rw [indicator_of_mem hx]; exact ⟨hleb.trans (not_lt.mp hx), le_rfl⟩
      · rw [indicator_of_notMem hx, eNorm_zero]; exact ⟨zero_le, zero_le⟩
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable g), ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul]
    norm_num
    calc ∫⁻ x, ‖(g : Y → ℂ) x‖ₑ ^ 2 ∂μ
        = ∫⁻ x, ‖(g : Y → ℂ) x‖ₑ * ‖(g : Y → ℂ) x‖ₑ ∂μ := lintegral_congr fun x ↦ sq _
      _ ≤ ∫⁻ x, lam * ‖(f : Y → ℂ) x‖ₑ ∂μ :=
          lintegral_mono_ae (hg_ae.mono fun x ⟨h1, h2⟩ ↦ mul_le_mul' h1 h2)
      _ = lam * ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ := lintegral_const_mul' _ _ hlam_top
  have hterm_g : s * μ {x | s / 4 < ‖(T g : Y → ℂ) x‖ₑ} ≤
      ENNReal.ofReal (16 * C_2 ^ 2) * M_e * ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ := by
    calc s * μ {x | s / 4 < ‖(T g : Y → ℂ) x‖ₑ}
        ≤ 16 * s⁻¹ * (eLpNorm (T g : Y → ℂ) 2 μ) ^ 2 := mul_meas_quarter_lt_le (T g) hs0 hs_top
      _ ≤ 16 * s⁻¹ * ((ENNReal.ofReal C_2 * M_e) ^ 2 * (eLpNorm (g : Y → ℂ) 2 μ) ^ 2) := by
          rw [← mul_pow]; gcongr; exact hT_eLp g
      _ ≤ 16 * s⁻¹ * ((ENNReal.ofReal C_2 * M_e) ^ 2 * (lam * ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ)) := by
          gcongr
      _ = ENNReal.ofReal (16 * C_2 ^ 2) * M_e * (s⁻¹ * (M_e * lam)) *
            ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_pow hC2.le]
          ring
      _ = ENNReal.ofReal (16 * C_2 ^ 2) * M_e * ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ := by
          rw [hMe_lam, ENNReal.inv_mul_cancel hs0 hs_top, mul_one]
  -- Whitney partition, disjointification, and bad pieces `b i = (Eset i).indicator f`.
  obtain ⟨W, _⟩ := exists_whitneyPartition hD hBall hΩ_open hΩc_ne
  obtain ⟨Eset, hEmeas, hEcore, hEball, hEΩ, hEdisj, hEunion⟩ :=
    exists_whitney_disjoint_sets hΩ_open W
  have : Countable W.S := W.countable.to_subtype
  obtain ⟨f_idx, hf_inj⟩ := Countable.exists_injective_nat W.S
  let idx : W.S ↪ ℕ := ⟨f_idx, hf_inj⟩
  let ρ : W.S → ℝ := fun i ↦ 2 * W.r i.1
  have hb_mem : ∀ i : W.S, MemLp ((Eset i).indicator (f : Y → ℂ)) 2 μ := fun i ↦
    (Lp.memLp f).indicator (hEmeas i).nullMeasurableSet
  let b : W.S → Lp ℂ 2 μ := fun i ↦ (hb_mem i).toLp ((Eset i).indicator (f : Y → ℂ))
  have hb_supp : ∀ i : W.S, ∀ᵐ y ∂μ, y ∉ Eset i → (b i : Y → ℂ) y = 0 := fun i ↦
    (hb_mem i).coeFn_toLp.mono fun y hy hnot ↦ by rw [hy, indicator_of_notMem hnot]
  have hb_lint : ∀ i : W.S, ∫⁻ y, ‖(b i : Y → ℂ) y‖ₑ ∂μ = ∫⁻ y in Eset i, ‖(f : Y → ℂ) y‖ₑ ∂μ :=
    fun i ↦ by
      rw [← lintegral_indicator (hEmeas i)]
      refine lintegral_congr_ae ((hb_mem i).coeFn_toLp.mono fun y hy ↦ ?_)
      dsimp only [b]; rw [hy]; by_cases hmem : y ∈ Eset i <;> simp [hmem]
  have hb_avg : ∀ i : W.S,
      ∫⁻ y in Eset i, ‖(b i : Y → ℂ) y‖ₑ ∂μ ≤ ENNReal.ofReal K_30 * lam * μ (Eset i) := fun i ↦
    whitney_bad_piece_avg_le hD hBall rfl W (hEmeas i) (hEcore i) (hEball i) (hb_mem i).coeFn_toLp
  let F : ℕ → Finset W.S := fun N ↦
    (Finset.range N).preimage idx (fun _ _ _ _ h ↦ idx.injective h)
  let smoothSum : ℕ → Lp ℂ 2 μ := fun N ↦
    ∑ i ∈ F N, semigroupOp E (((ρ i) ^ 2 : ℝ) : ℂ) (b i)
  let roughSum : ℕ → Lp ℂ 2 μ := fun N ↦
    ∑ i ∈ F N, T (b i - semigroupOp E (((ρ i) ^ 2 : ℝ) : ℂ) (b i))
  let rem : ℕ → Lp ℂ 2 μ := fun N ↦ f - g - ∑ i ∈ F N, b i
  have hterm_smooth : ∀ N : ℕ, s * μ {x | s / 4 < ‖(T (smoothSum N) : Y → ℂ) x‖ₑ} ≤
      ENNReal.ofReal (16 * (C_2 * C_sm * K_30) ^ 2 * C_HL) * M_e *
        ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ := fun N ↦ by
    have hsm_N := hsm (F N) (fun i : W.S ↦ i.1) ρ Eset b Ω (ENNReal.ofReal K_30 * lam)
      (fun i _ ↦ mul_pos two_pos (W.r_pos i.1 (W.subset i.2))) (fun i _ ↦ hEmeas i)
      (fun i _ ↦ hEball i) (fun i _ ↦ hEΩ i) (fun i _ j _ hij ↦ hEdisj hij)
      (fun i _ ↦ hb_supp i) (fun i _ ↦ hb_avg i)
    have hT_sm : eLpNorm (T (smoothSum N) : Y → ℂ) 2 μ ≤
        ENNReal.ofReal (C_2 * C_sm * K_30) * s * (μ Ω) ^ (1 / (2 : ℝ)) := by
      calc eLpNorm (T (smoothSum N) : Y → ℂ) 2 μ
          ≤ ENNReal.ofReal C_2 * M_e * eLpNorm (smoothSum N : Y → ℂ) 2 μ := hT_eLp _
        _ ≤ ENNReal.ofReal C_2 * M_e *
              (ENNReal.ofReal C_sm * (ENNReal.ofReal K_30 * lam) * (μ Ω) ^ (1 / (2 : ℝ))) :=
            mul_le_mul_right hsm_N _
        _ = ENNReal.ofReal (C_2 * C_sm * K_30) * (M_e * lam) * (μ Ω) ^ (1 / (2 : ℝ)) := by
            rw [ENNReal.ofReal_mul (mul_nonneg hC2.le hCsm.le), ENNReal.ofReal_mul hC2.le]; ring
        _ = ENNReal.ofReal (C_2 * C_sm * K_30) * s * (μ Ω) ^ (1 / (2 : ℝ)) := by rw [hMe_lam]
    have hsq_half : ((μ Ω) ^ (1 / (2 : ℝ))) ^ 2 = μ Ω := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    have h16_eq : (16 : ℝ≥0∞) * (ENNReal.ofReal (C_2 * C_sm * K_30)) ^ 2 =
        ENNReal.ofReal (16 * (C_2 * C_sm * K_30) ^ 2) := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 16,
        ← ENNReal.ofReal_mul (by norm_num)]
    calc s * μ {x | s / 4 < ‖(T (smoothSum N) : Y → ℂ) x‖ₑ}
        ≤ 16 * s⁻¹ * (eLpNorm (T (smoothSum N) : Y → ℂ) 2 μ) ^ 2 :=
          mul_meas_quarter_lt_le _ hs0 hs_top
      _ ≤ 16 * s⁻¹ * ((ENNReal.ofReal (C_2 * C_sm * K_30) * s * (μ Ω) ^ (1 / (2 : ℝ))) ^ 2) := by
          gcongr
      _ = (16 * (ENNReal.ofReal (C_2 * C_sm * K_30)) ^ 2) * (s⁻¹ * s) * (s * μ Ω) := by
          rw [mul_pow, mul_pow, hsq_half]; ring
      _ = ENNReal.ofReal (16 * (C_2 * C_sm * K_30) ^ 2) * (s * μ Ω) := by
          rw [h16_eq, ENNReal.inv_mul_cancel hs0 hs_top, mul_one]
      _ ≤ ENNReal.ofReal (16 * (C_2 * C_sm * K_30) ^ 2) *
            (ENNReal.ofReal C_HL * M_e * ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ) := mul_le_mul_right hμΩ _
      _ = ENNReal.ofReal (16 * (C_2 * C_sm * K_30) ^ 2 * C_HL) * M_e *
            ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hrem_tend : Tendsto (fun N ↦ 16 * s⁻¹ * (eLpNorm (T (rem N) : Y → ℂ) 2 μ) ^ 2)
      atTop (𝓝 0) := by
    have hrem_sq := tendsto_sq_eLpNorm_partition_rem_zero hΩ_meas idx Eset hEmeas hEΩ hEdisj
      hEunion f g hg_mem.coeFn_toLp b (fun i ↦ (hb_mem i).coeFn_toLp)
    have hcoeff_top : 16 * s⁻¹ * (ENNReal.ofReal C_2 * M_e) ^ 2 ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.mpr hs0))
        (ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMe_lt.ne))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using ENNReal.Tendsto.const_mul hrem_sq (Or.inr hcoeff_top))
      (fun _ ↦ zero_le) fun N ↦ ?_
    rw [mul_assoc (16 * s⁻¹)]
    refine mul_le_mul_right ?_ (16 * s⁻¹)
    rw [← mul_pow]; exact pow_le_pow_left' (hT_eLp (rem N)) 2
  have hbound_all : ∀ N : ℕ, s * μ {x | s < ‖(T f : Y → ℂ) x‖ₑ} ≤
      ENNReal.ofReal C_w * M_e * ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ +
        16 * s⁻¹ * (eLpNorm (T (rem N) : Y → ℂ) 2 μ) ^ 2 := fun N ↦ by
    have hTf_eq : T f = T g + T (smoothSum N) + roughSum N + T (rem N) := by
      have hrough : roughSum N = T (∑ i ∈ F N, b i) - T (smoothSum N) := by
        dsimp only [roughSum, smoothSum]
        rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ map_sub T _ _
      rw [hrough]
      have hdecomp : f = g + ∑ i ∈ F N, b i + rem N := by dsimp only [rem]; abel
      conv_lhs => rw [hdecomp]
      rw [map_add, map_add]; abel
    have hrough_N := roughSum_compl_meas_le s hΩ_meas W (F N) hEmeas hEdisj
      (fun i ↦ (hb_supp i).mono fun y hy hnot ↦ hy fun hmem ↦ hnot (hEball i hmem)) hb_lint hDM_m
    have hCw_eq : ENNReal.ofReal C_w = ENNReal.ofReal C_HL + ENNReal.ofReal (16 * C_2 ^ 2) +
        ENNReal.ofReal (16 * (C_2 * C_sm * K_30) ^ 2 * C_HL) + ENNReal.ofReal (4 * C_DM) := by
      dsimp only [C_w]
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)]
    calc s * μ {x | s < ‖(T f : Y → ℂ) x‖ₑ}
        = s * μ {x | s < ‖((T g + T (smoothSum N) + roughSum N + T (rem N) :
            Lp ℂ 2 μ) : Y → ℂ) x‖ₑ} := by rw [hTf_eq]
      _ ≤ s * μ Ω + s * μ {x | s / 4 < ‖(T g : Y → ℂ) x‖ₑ} +
            s * μ {x | s / 4 < ‖(T (smoothSum N) : Y → ℂ) x‖ₑ} +
            s * μ (Ωᶜ ∩ {x | s / 4 < ‖(roughSum N : Y → ℂ) x‖ₑ}) +
            s * μ {x | s / 4 < ‖(T (rem N) : Y → ℂ) x‖ₑ} := by
          simpa only [mul_add] using
            mul_le_mul_right (meas_lt_decomp_four_le Ω s (T g) (T (smoothSum N))
              (roughSum N) (T (rem N))) s
      _ ≤ ENNReal.ofReal C_HL * M_e * ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ +
            ENNReal.ofReal (16 * C_2 ^ 2) * M_e * ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ +
            ENNReal.ofReal (16 * (C_2 * C_sm * K_30) ^ 2 * C_HL) * M_e *
              ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ +
            ENNReal.ofReal (4 * C_DM) * M_e * ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ +
            16 * s⁻¹ * (eLpNorm (T (rem N) : Y → ℂ) 2 μ) ^ 2 :=
          add_le_add (add_le_add (add_le_add (add_le_add hμΩ hterm_g) (hterm_smooth N))
            hrough_N) (mul_meas_quarter_lt_le (T (rem N)) hs0 hs_top)
      _ = ENNReal.ofReal C_w * M_e * ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ +
            16 * s⁻¹ * (eLpNorm (T (rem N) : Y → ℂ) 2 μ) ^ 2 := by
          rw [hCw_eq]; ring
  have hlim : Tendsto (fun N ↦ ENNReal.ofReal C_w * M_e * ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ +
      16 * s⁻¹ * (eLpNorm (T (rem N) : Y → ℂ) 2 μ) ^ 2)
      atTop (𝓝 (ENNReal.ofReal C_w * M_e * ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ + 0)) :=
    tendsto_const_nhds.add hrem_tend
  rw [add_zero] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall hbound_all)

/-- **Weak-type `(1, 1)` spectral multiplier theorem (Duong–Ouhabaz–Sikora)**: on a separable Borel
metric measure space `(Y, dist, μ)` satisfying polynomial volume doubling `(D)`, upper Gaussian heat
kernel bounds `(UG)`, `IsSemigroupKernel`, `HasChapmanKolmogorov`, and the scale-invariant
Plancherel condition `(P_q)` with `β > d / 2`, there exists `C_w > 0` depending only on
`(d, C_d, C, c, C_P, q, β)` such that for every measurable `m : ℝ → ℂ` satisfying `(S_q)`, every
`f : Lp ℂ 2 μ`, and every `s : ℝ≥0∞`,
`s * μ {x | s < ‖spectralMultiplierOnPos E m f x‖ₑ} ≤
  ENNReal.ofReal C_w * scaleSobolevNorm dyadicPartitionCutoff q β m * ∫⁻ x, ‖f x‖ₑ ∂μ`. -/
theorem exists_weakType_spectralMultiplierOnPos
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c C_P β : ℝ} {q : ℝ≥0∞}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hP : HasScalePlancherelBound E μ P q C_P) (hβ : d / 2 < β) :
    ∃ C_w > 0, ∀ {m : ℝ → ℂ}, Measurable m →
      HasScaleSobolevBound dyadicPartitionCutoff q β m →
      ∀ (f : Lp ℂ 2 μ) (s : ℝ≥0∞),
        s * μ {x | s < ‖(spectralMultiplierOnPos E m f : Y → ℂ) x‖ₑ} ≤
          ENNReal.ofReal C_w * scaleSobolevNorm dyadicPartitionCutoff q β m *
            ∫⁻ x, ‖(f : Y → ℂ) x‖ₑ ∂μ := by
  obtain ⟨C_2, hC2, hL2⟩ :=
    exists_spectralEssSupOnPos_and_norm_spectralMultiplierOnPos_le hD hUG hK hCK hP hβ
  obtain ⟨C_DM, hCDM, hDM⟩ :=
    exists_setLIntegral_spectralMultiplierOnPos_sub_semigroupOp_le hD hUG hK hCK hP hβ
  obtain ⟨C_sm, hCsm, hsm⟩ := exists_eLpNorm_sum_semigroupOp_le hD hUG hK
  set D₀ : ℝ≥0 := (Real.toNNReal (C_d * (2 : ℝ) ^ d)) ^ 2
  set C_HL : ℝ := (D₀ : ℝ) ^ 6
  set K_30 : ℝ := C_d * (30 : ℝ) ^ d
  have hK30_pos : 0 < K_30 := mul_pos hD.const_pos (Real.rpow_pos_of_pos (by norm_num) d)
  set C_w : ℝ := C_HL + 16 * C_2 ^ 2 + 16 * (C_2 * C_sm * K_30) ^ 2 * C_HL + 4 * C_DM
  have hCw_pos : 0 < C_w := by positivity
  refine ⟨C_w, hCw_pos, fun {m} hm hS f s ↦ ?_⟩
  by_cases hne : Nonempty Y
  swap
  · have : IsEmpty Y := not_nonempty_iff.mp hne
    simp [Set.eq_empty_of_isEmpty]
  obtain ⟨x₀⟩ := hne
  by_cases hball0 : μ (ball x₀ 1) = 0
  · have huniv0 : μ univ = 0 := hD.measure_univ_eq_zero_of_ball_eq_zero x₀ one_pos hball0
    have hset0 : μ {x | s < ‖(spectralMultiplierOnPos E m f : Y → ℂ) x‖ₑ} = 0 :=
      le_antisymm ((measure_mono (subset_univ _)).trans_eq huniv0) zero_le
    rw [hset0, mul_zero]; exact zero_le
  by_cases hball_top : μ (ball x₀ 1) = ⊤
  · have hT0 := spectralMultiplierOnPos_eq_zero_of_measure_ball_eq_top hD hUG hK one_pos
      hball_top m
    have hcoe0 : ∀ᵐ x ∂μ, (spectralMultiplierOnPos E m f : Y → ℂ) x = 0 := by
      rw [hT0, zero_apply]; exact Lp.coeFn_zero ℂ 2 μ
    have hset0 : μ {x | s < ‖(spectralMultiplierOnPos E m f : Y → ℂ) x‖ₑ} = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hcoe0)
      simp only [mem_ofPred_eq] at hx ⊢
      intro hfx; rw [hfx, eNorm_zero] at hx; exact not_lt_of_ge zero_le hx
    rw [hset0, mul_zero]; exact zero_le
  have hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤ := fun x r hr ↦
    ⟨pos_iff_ne_zero.mpr (mt (hD.measure_ball_eq_zero_iff x x₀ hr one_pos).mp hball0),
      lt_top_iff_ne_top.mpr (mt (hD.measure_ball_eq_top_iff x x₀ hr one_pos).mp hball_top)⟩
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  rcases eq_or_ne s ⊤ with rfl | hs_top
  · have hemp : {x | (⊤ : ℝ≥0∞) < ‖(spectralMultiplierOnPos E m f : Y → ℂ) x‖ₑ} = ∅ := by
      ext x; simp
    rw [hemp, measure_empty, mul_zero]; exact zero_le
  rcases eq_or_ne (scaleSobolevNorm dyadicPartitionCutoff q β m) 0 with hM0 | hM0
  · have hT0 : spectralMultiplierOnPos E m = 0 := by
      have hle : ‖spectralMultiplierOnPos E m‖ ≤ 0 := by simpa [hM0] using (hL2 hm hS).2
      exact norm_le_zero_iff.mp hle
    have hcoe0 : ∀ᵐ x ∂μ, (spectralMultiplierOnPos E m f : Y → ℂ) x = 0 := by
      rw [hT0, zero_apply]; exact Lp.coeFn_zero ℂ 2 μ
    have hset0 : μ {x | s < ‖(spectralMultiplierOnPos E m f : Y → ℂ) x‖ₑ} = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hcoe0)
      simp only [mem_ofPred_eq] at hx ⊢
      intro hfx; rw [hfx, eNorm_zero] at hx; exact not_lt_of_ge zero_le hx
    rw [hset0, mul_zero]; exact zero_le
  exact weakType_spectralMultiplierOnPos_core hD hBall hC2 hCDM hCsm hS.2 hM0 (hL2 hm hS).2
    (fun y {r} hr b hb ↦ hDM hm hS y hr b hb) hsm f hs0 hs_top

/-- Real-level weak-type `(1, 1)` corollary: for every `t > 0`,
`μ {x | ENNReal.ofReal t < ‖spectralMultiplierOnPos E m f x‖ₑ} ≤
  ENNReal.ofReal (C_w / t) * scaleSobolevNorm dyadicPartitionCutoff q β m * eLpNorm f 1 μ`. -/
theorem exists_weakType_spectralMultiplierOnPos_ofReal
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c C_P β : ℝ} {q : ℝ≥0∞}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hP : HasScalePlancherelBound E μ P q C_P) (hβ : d / 2 < β) :
    ∃ C_w > 0, ∀ {m : ℝ → ℂ}, Measurable m →
      HasScaleSobolevBound dyadicPartitionCutoff q β m →
      ∀ (f : Lp ℂ 2 μ) {t : ℝ}, 0 < t →
        μ {x | ENNReal.ofReal t < ‖(spectralMultiplierOnPos E m f : Y → ℂ) x‖ₑ} ≤
          ENNReal.ofReal (C_w / t) * scaleSobolevNorm dyadicPartitionCutoff q β m *
            eLpNorm (f : Y → ℂ) 1 μ := by
  obtain ⟨C_w, hCw, hweak⟩ := exists_weakType_spectralMultiplierOnPos hD hUG hK hCK hP hβ
  refine ⟨C_w, hCw, fun {m} hm hS f {t} ht ↦ ?_⟩
  have h1 := hweak hm hS f (ENNReal.ofReal t)
  rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)] at h1
  have ht0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  calc μ {x | ENNReal.ofReal t < ‖(spectralMultiplierOnPos E m f : Y → ℂ) x‖ₑ}
      = (ENNReal.ofReal t)⁻¹ *
          (ENNReal.ofReal t *
            μ {x | ENNReal.ofReal t < ‖(spectralMultiplierOnPos E m f : Y → ℂ) x‖ₑ}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel ht0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal t)⁻¹ *
          (ENNReal.ofReal C_w * scaleSobolevNorm dyadicPartitionCutoff q β m *
            eLpNorm (f : Y → ℂ) 1 μ) := mul_le_mul_right h1 _
    _ = ENNReal.ofReal (C_w / t) * scaleSobolevNorm dyadicPartitionCutoff q β m *
          eLpNorm (f : Y → ℂ) 1 μ := by
        rw [ENNReal.ofReal_div_of_pos ht, div_eq_mul_inv]; ring

end WeakType

/-! ### 3. Sharp Marcinkiewicz Interpolation (`1 < p < 2`) -/

section Interpolation

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

/-- **Sharp Marcinkiewicz interpolation between weak type `(1, 1)` and strong type `(2, 2)`**:
for any bounded `ℂ`-linear operator `T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ` with weak-type `(1, 1)` constant
`A ≥ 0` and `‖T‖ ≤ B` (`B ≥ 0`), and any `1 < p < 2`, rescaling `T` yields the sharp geometric-mean
`Lᵖ` estimate
`eLpNorm (T f) (ENNReal.ofReal p) μ ≤
  ENNReal.ofReal ((2 * p / (p - 1) + 4 * p / (2 - p)) ^ (1 / p) *
    A ^ ((2 - p) / p) * B ^ (2 * (p - 1) / p)) * eLpNorm f (ENNReal.ofReal p) μ`. -/
theorem eLpNorm_le_interpolated_of_weakType_and_L2
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) {A B p : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp1 : 1 < p) (hp2 : p < 2)
    (hweak : ∀ (g : Lp ℂ 2 μ) (s : ℝ≥0∞),
      s * μ {x | s < ‖(T g : Y → ℂ) x‖ₑ} ≤ ENNReal.ofReal A * ∫⁻ x, ‖(g : Y → ℂ) x‖ₑ ∂μ)
    (hL2 : ‖T‖ ≤ B) (f : Lp ℂ 2 μ) :
    eLpNorm (T f : Y → ℂ) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((2 * p / (p - 1) + 4 * p / (2 - p)) ^ (1 / p) *
        A ^ ((2 - p) / p) * B ^ (2 * (p - 1) / p)) *
        eLpNorm (f : Y → ℂ) (ENNReal.ofReal p) μ := by
  have hp_pos : 0 < p := by linarith
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · have hT0 : T = 0 := norm_le_zero_iff.mp hL2
    rw [hT0, zero_apply, eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 μ), eLpNorm_zero]
    exact zero_le
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · have hae0 : ∀ᵐ x ∂μ, (T f : Y → ℂ) x = 0 := by
      have hnull_n : ∀ n : ℕ,
          μ {x | ENNReal.ofReal (1 / ((n : ℝ) + 1)) < ‖(T f : Y → ℂ) x‖ₑ} = 0 := fun n ↦ by
        have h := hweak f (ENNReal.ofReal (1 / ((n : ℝ) + 1)))
        simp only [ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero, mul_eq_zero] at h
        exact h.resolve_left (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hsub : {x | (T f : Y → ℂ) x ≠ 0} ⊆
          ⋃ n : ℕ, {x | ENNReal.ofReal (1 / ((n : ℝ) + 1)) < ‖(T f : Y → ℂ) x‖ₑ} := fun x hx ↦ by
        have hpos : 0 < ‖(T f : Y → ℂ) x‖ := norm_pos_iff.mpr hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        refine mem_iUnion.mpr ⟨n, ?_⟩
        simp only [mem_ofPred_eq, ← ofReal_norm]
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hn
      rw [ae_iff]
      exact measure_mono_null hsub (measure_iUnion_null hnull_n)
    have h0 : (T f : Y → ℂ) =ᵐ[μ] (0 : Y → ℂ) := hae0
    rw [eLpNorm_congr_ae h0, eLpNorm_zero]
    exact zero_le
  set γ : ℝ := A / B ^ 2
  have hγ_pos : 0 < γ := div_pos hA_pos (sq_pos_of_pos hB_pos)
  let S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := (γ : ℂ) • T
  have hS_weak : ∀ (g : Lp ℂ 2 μ) (s : ℝ≥0∞),
      s ^ (1 : ℝ≥0∞).toReal * μ {x | s < ‖(S g : Y → ℂ) x‖ₑ} ≤
        ENNReal.ofReal (γ * A) * ∫⁻ x, ‖(g : Y → ℂ) x‖ₑ ^ (1 : ℝ≥0∞).toReal ∂μ := fun g s ↦ by
    simp only [ENNReal.toReal_one, ENNReal.rpow_one]
    have hcoe : (S g : Y → ℂ) =ᵐ[μ] fun x ↦ (γ : ℂ) * (T g : Y → ℂ) x := Lp.coeFn_smul (γ : ℂ) (T g)
    have hset : {x | s < ‖(S g : Y → ℂ) x‖ₑ} =ᵐ[μ]
        {x | s / ENNReal.ofReal γ < ‖(T g : Y → ℂ) x‖ₑ} := by
      filter_upwards [hcoe] with x hx
      rw [hx, eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγ_pos,
        ENNReal.div_lt_iff (.inl (ENNReal.ofReal_pos.mpr hγ_pos).ne') (.inl ENNReal.ofReal_ne_top),
        mul_comm]
    rw [measure_congr hset]
    have h1 := hweak g (s / ENNReal.ofReal γ)
    have hγ_cancel : ENNReal.ofReal γ * (s / ENNReal.ofReal γ) = s := by
      rw [div_eq_mul_inv, mul_comm s, ← mul_assoc,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hγ_pos).ne' ENNReal.ofReal_ne_top, one_mul]
    calc s * μ {x | s / ENNReal.ofReal γ < ‖(T g : Y → ℂ) x‖ₑ}
        = ENNReal.ofReal γ *
            ((s / ENNReal.ofReal γ) * μ {x | s / ENNReal.ofReal γ < ‖(T g : Y → ℂ) x‖ₑ}) := by
          rw [← mul_assoc, hγ_cancel]
      _ ≤ ENNReal.ofReal γ * (ENNReal.ofReal A * ∫⁻ x, ‖(g : Y → ℂ) x‖ₑ ∂μ) :=
          mul_le_mul_right h1 _
      _ = ENNReal.ofReal (γ * A) * ∫⁻ x, ‖(g : Y → ℂ) x‖ₑ ∂μ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hγ_pos.le]
  have hS_norm : ‖S‖ₑ ≤ ENNReal.ofReal (γ * B) := by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [S]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγ_pos]
    exact mul_le_mul_of_nonneg_left hL2 hγ_pos.le
  have hlt1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hp_pos).mpr hp1
  have hlt2 : ENNReal.ofReal p < 2 := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact (ENNReal.ofReal_lt_ofReal_iff two_pos).mpr hp2
  have hinterp := S.eLpNorm_le_of_rpow_mul_meas_lt_le zero_lt_one hlt1 hlt2 (by norm_num) hS_weak f
  simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hp_pos.le,
    ENNReal.rpow_one, ENNReal.rpow_ofNat] at hinterp
  have hS_eLp : eLpNorm (S f : Y → ℂ) (ENNReal.ofReal p) μ =
      ENNReal.ofReal γ * eLpNorm (T f : Y → ℂ) (ENNReal.ofReal p) μ := by
    dsimp only [S]
    rw [smul_apply, eLpNorm_congr_ae (Lp.coeFn_smul (γ : ℂ) (T f)),
      eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγ_pos]
  rw [hS_eLp] at hinterp
  have hconst_le :
      (ENNReal.ofReal (p / (p - 1)) * (2 * ENNReal.ofReal (γ * A)) +
        ENNReal.ofReal (p / (2 - p)) * (2 ^ 2 * ‖S‖ₑ ^ 2)) ^ (1 / p) ≤
      ENNReal.ofReal (γ * ((2 * p / (p - 1) + 4 * p / (2 - p)) ^ (1 / p) *
        A ^ ((2 - p) / p) * B ^ (2 * (p - 1) / p))) := by
    have hγA : γ * A = A ^ 2 / B ^ 2 := by dsimp [γ]; ring
    have hγB2 : (γ * B) ^ 2 = A ^ 2 / B ^ 2 := by dsimp [γ]; field_simp [hB_pos.ne']
    have hinner :
        ENNReal.ofReal (p / (p - 1)) * (2 * ENNReal.ofReal (γ * A)) +
          ENNReal.ofReal (p / (2 - p)) * (2 ^ 2 * ‖S‖ₑ ^ 2) ≤
        ENNReal.ofReal ((2 * p / (p - 1) + 4 * p / (2 - p)) * (A ^ 2 / B ^ 2)) := by
      have hterm1 : ENNReal.ofReal (p / (p - 1)) * (2 * ENNReal.ofReal (γ * A)) =
          ENNReal.ofReal (2 * p / (p - 1) * (A ^ 2 / B ^ 2)) := by
        rw [hγA, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      have hterm2 : ENNReal.ofReal (p / (2 - p)) * (2 ^ 2 * ‖S‖ₑ ^ 2) ≤
          ENNReal.ofReal (4 * p / (2 - p) * (A ^ 2 / B ^ 2)) := by
        calc ENNReal.ofReal (p / (2 - p)) * (2 ^ 2 * ‖S‖ₑ ^ 2)
            ≤ ENNReal.ofReal (p / (2 - p)) * (2 ^ 2 * (ENNReal.ofReal (γ * B)) ^ 2) := by
              gcongr
          _ = ENNReal.ofReal (4 * p / (2 - p) * (A ^ 2 / B ^ 2)) := by
              rw [← ENNReal.ofReal_pow (by positivity), hγB2,
                show (2 : ℝ≥0∞) ^ 2 = ENNReal.ofReal 4 by norm_num,
                ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
      rw [hterm1, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add_right hterm2 _
    refine (ENNReal.rpow_le_rpow hinner (by positivity)).trans_eq ?_
    have hpos_base : 0 < (2 * p / (p - 1) + 4 * p / (2 - p)) * (A ^ 2 / B ^ 2) := by
      have h1 : 0 < 2 * p / (p - 1) := div_pos (by positivity) (by linarith)
      have h2 : 0 < 4 * p / (2 - p) := div_pos (by positivity) (by linarith)
      exact mul_pos (by linarith) (div_pos (sq_pos_of_pos hA_pos) (sq_pos_of_pos hB_pos))
    rw [ENNReal.ofReal_rpow_of_pos hpos_base]
    congr 1
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.div_rpow (sq_nonneg A) (sq_nonneg B),
      ← Real.rpow_natCast A 2, ← Real.rpow_mul hA_pos.le,
      ← Real.rpow_natCast B 2, ← Real.rpow_mul hB_pos.le]
    have hAB : A ^ ((2 : ℝ) * (1 / p)) / B ^ ((2 : ℝ) * (1 / p)) =
        γ * (A ^ ((2 - p) / p) * B ^ (2 * (p - 1) / p)) := by
      dsimp only [γ]
      have hA_exp : A ^ ((2 : ℝ) * (1 / p)) = A * A ^ ((2 - p) / p) := by
        conv_rhs => lhs; rw [← Real.rpow_one A]
        rw [← Real.rpow_add hA_pos]
        congr 1; field_simp [hp_pos.ne']; ring
      have hB_exp : B ^ (2 : ℕ) = B ^ ((2 : ℝ) * (1 / p)) * B ^ (2 * (p - 1) / p) := by
        rw [← Real.rpow_natCast B 2, ← Real.rpow_add hB_pos]
        congr 1; field_simp [hp_pos.ne']; ring
      rw [hA_exp, hB_exp]
      field_simp [(Real.rpow_pos_of_pos hB_pos _).ne']
    push_cast
    rw [hAB]; ring
  have hmul : ENNReal.ofReal γ * eLpNorm (T f : Y → ℂ) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal γ *
        (ENNReal.ofReal ((2 * p / (p - 1) + 4 * p / (2 - p)) ^ (1 / p) *
          A ^ ((2 - p) / p) * B ^ (2 * (p - 1) / p)) *
          eLpNorm (f : Y → ℂ) (ENNReal.ofReal p) μ) := by
    refine hinterp.trans ((mul_le_mul_left hconst_le _).trans_eq ?_)
    rw [ENNReal.ofReal_mul hγ_pos.le, mul_assoc]
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hγ_pos).ne'
    ENNReal.ofReal_ne_top).mp hmul

end Interpolation

/-! ### 4. Strong-Type `Lᵖ` Bounds (`1 < p < 2` and `1 < p < ∞`) and Unique `Lᵖ` Extension -/

section StrongTypeLp

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace.SeparableSpace Y] {μ : Measure Y}

/-- **Strong-type `(p, p)` spectral multiplier theorem for `1 < p < 2`**: under `(D)`, `(UG)`,
`IsSemigroupKernel`, `HasChapmanKolmogorov`, and `(P_q)` with `β > d / 2`, there exists `C_p > 0`
depending only on `(d, C_d, C, c, C_P, q, β, p)` such that for every measurable `m : ℝ → ℂ`
satisfying `(S_q)` and every `f : Lp ℂ 2 μ`,
`eLpNorm (spectralMultiplierOnPos E m f) (ENNReal.ofReal p) μ ≤
  ENNReal.ofReal C_p * scaleSobolevNorm dyadicPartitionCutoff q β m *
    eLpNorm f (ENNReal.ofReal p) μ`. -/
theorem exists_eLpNorm_spectralMultiplierOnPos_le_of_lt_two
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c C_P β p : ℝ} {q : ℝ≥0∞}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hP : HasScalePlancherelBound E μ P q C_P) (hβ : d / 2 < β)
    (hp1 : 1 < p) (hp2 : p < 2) :
    ∃ C_p > 0, ∀ {m : ℝ → ℂ}, Measurable m →
      HasScaleSobolevBound dyadicPartitionCutoff q β m →
      ∀ (f : Lp ℂ 2 μ),
        eLpNorm (spectralMultiplierOnPos E m f : Y → ℂ) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal C_p * scaleSobolevNorm dyadicPartitionCutoff q β m *
            eLpNorm (f : Y → ℂ) (ENNReal.ofReal p) μ := by
  obtain ⟨C_w, hCw, hweak⟩ := exists_weakType_spectralMultiplierOnPos hD hUG hK hCK hP hβ
  obtain ⟨C_2, hC2, hL2⟩ :=
    exists_spectralEssSupOnPos_and_norm_spectralMultiplierOnPos_le hD hUG hK hCK hP hβ
  have hp_pos : 0 < p := by linarith
  set C_interp : ℝ := (2 * p / (p - 1) + 4 * p / (2 - p)) ^ (1 / p)
  have hCinterp_pos : 0 < C_interp := Real.rpow_pos_of_pos (by
    have h1 : 0 < 2 * p / (p - 1) := div_pos (by positivity) (by linarith)
    have h2 : 0 < 4 * p / (2 - p) := div_pos (by positivity) (by linarith)
    linarith) _
  set C_p : ℝ := C_interp * C_w ^ ((2 - p) / p) * C_2 ^ (2 * (p - 1) / p)
  have hCp_pos : 0 < C_p :=
    mul_pos (mul_pos hCinterp_pos (Real.rpow_pos_of_pos hCw _)) (Real.rpow_pos_of_pos hC2 _)
  refine ⟨C_p, hCp_pos, fun {m} hm hS f ↦ ?_⟩
  set M_e : ℝ≥0∞ := scaleSobolevNorm dyadicPartitionCutoff q β m
  have hMe_lt : M_e < ⊤ := hS.2
  set M : ℝ := M_e.toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hweak_m : ∀ (g : Lp ℂ 2 μ) (s : ℝ≥0∞),
      s * μ {x | s < ‖(spectralMultiplierOnPos E m g : Y → ℂ) x‖ₑ} ≤
        ENNReal.ofReal (C_w * M) * ∫⁻ x, ‖(g : Y → ℂ) x‖ₑ ∂μ := fun g s ↦ by
    rw [ENNReal.ofReal_mul hCw.le, ENNReal.ofReal_toReal hMe_lt.ne]
    exact hweak hm hS g s
  have hinterp := eLpNorm_le_interpolated_of_weakType_and_L2 (spectralMultiplierOnPos E m)
    (mul_nonneg hCw.le hM_nn) (mul_nonneg hC2.le hM_nn) hp1 hp2 hweak_m (hL2 hm hS).2 f
  refine hinterp.trans_eq ?_
  congr 1
  rw [← ENNReal.ofReal_toReal hMe_lt.ne, ← ENNReal.ofReal_mul hCp_pos.le]
  congr 1
  change C_interp * (C_w * M) ^ ((2 - p) / p) * (C_2 * M) ^ (2 * (p - 1) / p) = C_p * M
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · rw [← hM0, mul_zero, mul_zero, mul_zero,
      Real.zero_rpow (div_pos (by linarith) hp_pos).ne', mul_zero, zero_mul]
  · rw [Real.mul_rpow hCw.le hM_pos.le, Real.mul_rpow hC2.le hM_pos.le]
    have hM_exp : M ^ ((2 - p) / p) * M ^ (2 * (p - 1) / p) = M := by
      rw [← Real.rpow_add hM_pos]
      have hexp : (2 - p) / p + 2 * (p - 1) / p = 1 := by field_simp [hp_pos.ne']; ring
      rw [hexp, Real.rpow_one]
    calc C_interp * (C_w ^ ((2 - p) / p) * M ^ ((2 - p) / p)) *
            (C_2 ^ (2 * (p - 1) / p) * M ^ (2 * (p - 1) / p))
        = C_p * (M ^ ((2 - p) / p) * M ^ (2 * (p - 1) / p)) := by dsimp only [C_p]; ring
      _ = C_p * M := by rw [hM_exp]

/-- **Full `Lᵖ` (`1 < p < ∞`) spectral multiplier theorem (Duong–Ouhabaz–Sikora)**: under `(D)`,
`(UG)`, `IsSemigroupKernel`, `HasChapmanKolmogorov`, and `(P_q)` with `β > d / 2`, for every
`1 < p < ∞` there exists `C_p > 0` depending only on `(d, C_d, C, c, C_P, q, β, p)` such that for
every measurable `m : ℝ → ℂ` satisfying `(S_q)` and every `f : Lp ℂ 2 μ`,
`eLpNorm (spectralMultiplierOnPos E m f) (ENNReal.ofReal p) μ ≤
  ENNReal.ofReal C_p * scaleSobolevNorm dyadicPartitionCutoff q β m *
    eLpNorm f (ENNReal.ofReal p) μ`. -/
theorem exists_eLpNorm_spectralMultiplierOnPos_le
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c C_P β p : ℝ} {q : ℝ≥0∞}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hP : HasScalePlancherelBound E μ P q C_P) (hβ : d / 2 < β) (hp : 1 < p) :
    ∃ C_p > 0, ∀ {m : ℝ → ℂ}, Measurable m →
      HasScaleSobolevBound dyadicPartitionCutoff q β m →
      ∀ (f : Lp ℂ 2 μ),
        eLpNorm (spectralMultiplierOnPos E m f : Y → ℂ) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal C_p * scaleSobolevNorm dyadicPartitionCutoff q β m *
            eLpNorm (f : Y → ℂ) (ENNReal.ofReal p) μ := by
  rcases lt_trichotomy p 2 with hp_lt | rfl | hp_gt
  · exact exists_eLpNorm_spectralMultiplierOnPos_le_of_lt_two hD hUG hK hCK hP hβ hp hp_lt
  · obtain ⟨C_2, hC2, hL2⟩ :=
      exists_spectralEssSupOnPos_and_norm_spectralMultiplierOnPos_le hD hUG hK hCK hP hβ
    refine ⟨C_2, hC2, fun {m} hm hS f ↦ ?_⟩
    rw [ENNReal.ofReal_ofNat, ← Lp.eNorm_def, ← Lp.eNorm_def]
    refine (spectralMultiplierOnPos E m).le_of_opENorm_le ?_ f
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal hS.2.ne, ← ENNReal.ofReal_mul hC2.le]
    exact ENNReal.ofReal_le_ofReal (hL2 hm hS).2
  · set p' : ℝ := p / (p - 1)
    have hp'_gt1 : 1 < p' := by
      dsimp only [p']; rw [one_lt_div (by linarith)]; linarith
    have hp'_lt2 : p' < 2 := by
      dsimp only [p']; rw [div_lt_iff₀ (by linarith)]; linarith
    obtain ⟨C_p', hCp', hbound'⟩ :=
      exists_eLpNorm_spectralMultiplierOnPos_le_of_lt_two hD hUG hK hCK hP hβ hp'_gt1 hp'_lt2
    refine ⟨C_p', hCp', fun {m} hm hS f ↦ ?_⟩
    by_cases hne : Nonempty Y
    swap
    · have : IsEmpty Y := not_nonempty_iff.mp hne
      have hzero : (spectralMultiplierOnPos E m f : Y → ℂ) = 0 := funext fun x ↦ isEmptyElim x
      rw [hzero, eLpNorm_zero]
      exact zero_le
    obtain ⟨x₀⟩ := hne
    by_cases hball_top : μ (ball x₀ 1) = ⊤
    · have hT0 := spectralMultiplierOnPos_eq_zero_of_measure_ball_eq_top hD hUG hK one_pos
        hball_top m
      rw [hT0, zero_apply, eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 μ), eLpNorm_zero]
      exact zero_le
    have : SigmaFinite μ := hD.sigmaFinite_of_ball_ne_top x₀ one_pos hball_top
    have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal p') := by
      rw [ENNReal.holderConjugate_iff]
      have hp0 : 0 < p := by linarith
      have hp'0 : 0 < p' := by linarith
      rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hp'0,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      have hsum : p⁻¹ + p'⁻¹ = 1 := by dsimp only [p']; field_simp [hp0.ne']; ring
      rw [hsum, ENNReal.ofReal_one]
    refine (spectralMultiplierOnPos E m).eLpNorm_le_of_eLpNorm_adjoint_le
      (p := ENNReal.ofReal p) (p' := ENNReal.ofReal p')
      (q := ENNReal.ofReal p) (q' := ENNReal.ofReal p') ENNReal.ofReal_ne_top (fun g ↦ ?_) f
    rw [spectralMultiplierOnPos_adjoint]
    have hm_conj : Measurable (fun x : ℝ ↦ conj (m x)) := continuous_star.measurable.comp hm
    have hS_conj : HasScaleSobolevBound dyadicPartitionCutoff q β (fun x : ℝ ↦ conj (m x)) := by
      refine ⟨hS.1, ?_⟩
      rw [scaleSobolevNorm_conj]
      exact hS.2
    simpa only [scaleSobolevNorm_conj] using hbound' hm_conj hS_conj g

/-- **Unique continuous `ℂ`-linear `Lᵖ` extension of `spectralMultiplierOnPos E m`** for
`1 < p < ∞`: under `(D)`, `(UG)`, `IsSemigroupKernel`, `HasChapmanKolmogorov`, and `(P_q)` with
`β > d / 2`, for every `p : ℝ≥0∞` with `1 < p < ∞` there exists `C_p > 0` depending only on
`(d, C_d, C, c, C_P, q, β, p)` such that every measurable `m : ℝ → ℂ` satisfying `(S_q)` extends
uniquely from `L² ∩ Lᵖ` to a bounded `ℂ`-linear operator `T_p : Lp ℂ p μ →L[ℂ] Lp ℂ p μ` with
`‖T_p‖ ≤ C_p * (scaleSobolevNorm dyadicPartitionCutoff q β m).toReal`. -/
theorem exists_strongTypeExtension_spectralMultiplierOnPos
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c C_P β : ℝ} {q p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hP : HasScalePlancherelBound E μ P q C_P) (hβ : d / 2 < β) (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C_p > 0, ∀ {m : ℝ → ℂ}, Measurable m →
      HasScaleSobolevBound dyadicPartitionCutoff q β m →
      ∃! T_p : Lp ℂ p μ →L[ℂ] Lp ℂ p μ,
        ‖T_p‖ ≤ C_p * (scaleSobolevNorm dyadicPartitionCutoff q β m).toReal ∧
        ∀ (f : Lp ℂ 2 μ) (hf : MemLp (f : Y → ℂ) p μ),
          (T_p (hf.toLp (f : Y → ℂ)) : Y → ℂ) =ᵐ[μ] (spectralMultiplierOnPos E m f : Y → ℂ) := by
  have hp_real : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono hp_top hp1
  have hp_eq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_top
  obtain ⟨C_p, hCp, hbound⟩ :=
    exists_eLpNorm_spectralMultiplierOnPos_le hD hUG hK hCK hP hβ hp_real
  refine ⟨C_p, hCp, fun {m} hm hS ↦ ?_⟩
  set M_e : ℝ≥0∞ := scaleSobolevNorm dyadicPartitionCutoff q β m
  have hMe_lt : M_e < ⊤ := hS.2
  set K : ℝ≥0 := ⟨C_p * M_e.toReal, mul_nonneg hCp.le ENNReal.toReal_nonneg⟩
  set T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := spectralMultiplierOnPos E m
  let T_ℝ : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ := T.restrictScalars ℝ
  have hT_est : ∀ f : Lp ℂ 2 μ, MemLp (f : Y → ℂ) p μ →
      eLpNorm (T_ℝ f : Y → ℂ) p μ ≤ K * eLpNorm (f : Y → ℂ) p μ := fun f _ ↦ by
    have hK_eq : (K : ℝ≥0∞) = ENNReal.ofReal C_p * M_e := by
      rw [← ENNReal.ofReal_coe_nnreal]
      change ENNReal.ofReal (C_p * M_e.toReal) = ENNReal.ofReal C_p * M_e
      rw [ENNReal.ofReal_mul hCp.le, ENNReal.ofReal_toReal hMe_lt.ne]
    rw [hK_eq, ← hp_eq]
    exact hbound hm hS f
  let T_ext_ℝ : Lp ℂ p μ →L[ℝ] Lp ℂ p μ := T_ℝ.strongTypeExtension K hT_est hp_top
  have hsmul_ℂ : ∀ (c : ℂ) (x : Lp ℂ p μ), T_ext_ℝ (c • x) = c • T_ext_ℝ x := by
    intro c
    have hcont1 : Continuous (fun x : Lp ℂ p μ ↦ T_ext_ℝ (c • x)) :=
      T_ext_ℝ.continuous.comp (continuous_const_smul c)
    have hcont2 : Continuous (fun x : Lp ℂ p μ ↦ c • T_ext_ℝ x) :=
      (continuous_const_smul c).comp T_ext_ℝ.continuous
    have hdense : Dense (lpTwoSubmodule (E := ℂ) (p := p) (μ := μ) : Set (Lp ℂ p μ)) :=
      dense_lpTwoSubmodule hp_top
    intro x
    refine congrFun (hcont1.ext_on hdense hcont2 fun u hu ↦ ?_) x
    have hu2 : MemLp (u : Y → ℂ) 2 μ := (mem_lpTwoSubmodule u).mp hu
    let f2 : Lp ℂ 2 μ := hu2.toLp (u : Y → ℂ)
    have hf2p : MemLp (f2 : Y → ℂ) p μ := (Lp.memLp u).ae_eq hu2.coeFn_toLp.symm
    have hcf2p : MemLp ((c • f2 : Lp ℂ 2 μ) : Y → ℂ) p μ :=
      (hf2p.const_smul c).ae_eq (Lp.coeFn_smul c f2).symm
    have hu_eq : hf2p.toLp (f2 : Y → ℂ) = u :=
      Lp.ext (hf2p.coeFn_toLp.trans hu2.coeFn_toLp)
    have hcu_eq : hcf2p.toLp ((c • f2 : Lp ℂ 2 μ) : Y → ℂ) = c • u := by
      refine Lp.ext ?_
      filter_upwards [hcf2p.coeFn_toLp, Lp.coeFn_smul c f2, hu2.coeFn_toLp,
        Lp.coeFn_smul c u] with z h1 h2 h3 h4
      rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]
    refine Lp.ext ?_
    have hLHS := T_ℝ.strongTypeExtension_apply_of_memLp K hT_est hp_top (c • f2) hcf2p
    rw [hcu_eq] at hLHS
    have hRHS := T_ℝ.strongTypeExtension_apply_of_memLp K hT_est hp_top f2 hf2p
    rw [hu_eq] at hRHS
    filter_upwards [hLHS, hRHS, Lp.coeFn_smul c (T_ext_ℝ u), Lp.coeFn_smul c (T f2)] with
      z hz1 hz2 hz3 hz4
    have hTc : (T_ℝ (c • f2) : Y → ℂ) z = (c • T f2 : Lp ℂ 2 μ) z := by
      change (T (c • f2) : Y → ℂ) z = (c • T f2 : Lp ℂ 2 μ) z
      rw [map_smul]
    rw [hz1, hTc, hz4, Pi.smul_apply, hz3, Pi.smul_apply, hz2]
    rfl
  let T_p : Lp ℂ p μ →L[ℂ] Lp ℂ p μ :=
    { toLinearMap :=
        { toFun := T_ext_ℝ
          map_add' := T_ext_ℝ.map_add
          map_smul' := hsmul_ℂ }
      cont := T_ext_ℝ.continuous }
  have hTp_norm : ‖T_p‖ ≤ C_p * M_e.toReal := by
    refine ContinuousLinearMap.opNorm_le_bound T_p (mul_nonneg hCp.le ENNReal.toReal_nonneg)
      fun x ↦ ?_
    have h1 := T_ext_ℝ.le_opNorm x
    have h2 := T_ℝ.norm_strongTypeExtension_le K hT_est hp_top
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg x))
  have hTp_ae : ∀ (f : Lp ℂ 2 μ) (hf : MemLp (f : Y → ℂ) p μ),
      (T_p (hf.toLp (f : Y → ℂ)) : Y → ℂ) =ᵐ[μ] (T f : Y → ℂ) :=
    fun f hf ↦ T_ℝ.strongTypeExtension_apply_of_memLp K hT_est hp_top f hf
  refine ⟨T_p, ⟨hTp_norm, hTp_ae⟩, fun S ⟨_, hS_ae⟩ ↦ ?_⟩
  have hS_ℝ : S.restrictScalars ℝ = T_ext_ℝ :=
    T_ℝ.strongTypeExtension_unique_of_ae K hT_est hp_top (S.restrictScalars ℝ) hS_ae
  ext1 x
  exact congrArg (fun L : Lp ℂ p μ →L[ℝ] Lp ℂ p μ ↦ L x) hS_ℝ

end StrongTypeLp

end MeasureTheory
