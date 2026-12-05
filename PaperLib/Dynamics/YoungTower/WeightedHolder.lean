module

public import PaperLib.Dynamics.YoungTower.SpectralGap
public import Mathlib.Analysis.Normed.Operator.Banach

import PaperLib.Dynamics.YoungTower.HyperbolicTower
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Discounted Roof Envelopes, Weighted Hölder Spaces, and Base Transfer Operators

Constructs the discounted return-time roof envelope `roofEnvelope`, its full-measure invariant
domain `GoodRoofSet`, Jensen exponential integrability of `roofEnvelope`, the exponentially weighted
`γ`-Hölder Banach space `WeightedHolder` on `GoodRoofSet`, and the untwisted base Perron–Frobenius
operator `baseTransferCLM` together with its seminorm bounds and Koopman duality under standard Lean
axioms.

## Main declarations

- `Dynamics.equivOfPowNormLtOne`, `Dynamics.clm_mul_apply`
- `Dynamics.roofEnvelopeENN`, `Dynamics.GoodRoofSet`, `Dynamics.roofEnvelope`,
  `Dynamics.IsFullBranchGibbsMarkov.integrable_exp_mul_roofEnvelope`
- `Dynamics.WeightedHolder`, `Dynamics.WeightedHolder.one`, `Dynamics.WeightedHolder.extZero`,
  `Dynamics.WeightedHolder.intCLM`
- `Dynamics.IsFullBranchGibbsMarkov.baseTransferCLM`,
  `Dynamics.IsFullBranchGibbsMarkov.baseTransferCLM_seminorm_step`,
  `Dynamics.IsFullBranchGibbsMarkov.integral_baseTransferCLM_mul`,
  `Dynamics.IsFullBranchGibbsMarkov.integral_baseTransferCLM_pow_mul`,
  `Dynamics.IsFullBranchGibbsMarkov.intCLM_baseTransferCLM`
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Dynamics

lemma abs_tsum_le_tsum_abs_aux {J : Type*} {f : J → ℝ} (hf : Summable f) :
    |∑' j : J, f j| ≤ ∑' j : J, |f j| :=
  abs_le.mpr
    ⟨by rw [← tsum_neg]; exact hf.abs.neg.tsum_le_tsum (fun j ↦ neg_abs_le (f j)) hf,
      hf.tsum_le_tsum (fun j ↦ le_abs_self (f j)) hf.abs⟩

lemma exists_pow_le_of_lt_one_aux {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ n : ℕ, α ^ n ≤ ε := by
  rcases Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).eventually (gt_mem_nhds hε)) with ⟨n, hn⟩
  exact ⟨n, (hn n le_rfl).le⟩

lemma one_sub_mul_geom_sum_aux {R : Type*} [Ring R] (a : R) :
    ∀ M : ℕ, (1 - a) * (∑ i ∈ Finset.range M, a ^ i) = 1 - a ^ M ∧
      (∑ i ∈ Finset.range M, a ^ i) * (1 - a) = 1 - a ^ M
  | 0 => by simp
  | k + 1 => by
    rcases one_sub_mul_geom_sum_aux a k with ⟨ihl, ihr⟩
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_range_succ, mul_add, ihl, pow_succ', sub_mul, one_mul]
      abel
    · rw [Finset.sum_range_succ, add_mul, ihr, pow_succ, mul_sub, mul_one]
      abel

/-- In any complete normed space `E`, if a continuous linear endomorphism `T : E →L[ℝ] E` satisfies
`‖T ^ M‖ < 1` for some `M ≥ 1`, then `1 - T` is a Banach-space isomorphism `E ≃L[ℝ] E`. -/
noncomputable def equivOfPowNormLtOne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) {M : ℕ} (_hM : 1 ≤ M) (hnorm : ‖T ^ M‖ < 1) :
    E ≃L[ℝ] E :=
  let u : (E →L[ℝ] E)ˣ := Units.oneSub (T ^ M) hnorm
  let S : E →L[ℝ] E := ∑ i ∈ Finset.range M, T ^ i
  ContinuousLinearEquiv.ofUnit
    { val := 1 - T
      inv := S * ↑(u⁻¹)
      val_inv := by
        rw [← mul_assoc, (one_sub_mul_geom_sum_aux T M).1]
        exact u.mul_inv
      inv_val := by
        have hright_id : (1 - T) * (S * ↑(u⁻¹)) = 1 := by
          rw [← mul_assoc, (one_sub_mul_geom_sum_aux T M).1]
          exact u.mul_inv
        have hleft_id : (↑(u⁻¹) * S) * (1 - T) = 1 := by
          rw [mul_assoc, (one_sub_mul_geom_sum_aux T M).2]
          exact u.inv_mul
        have heq_inv : ↑(u⁻¹) * S = S * ↑(u⁻¹) := by
          calc ↑(u⁻¹) * S = (↑(u⁻¹) * S) * ((1 - T) * (S * ↑(u⁻¹))) := by rw [hright_id, mul_one]
            _ = ((↑(u⁻¹) * S) * (1 - T)) * (S * ↑(u⁻¹)) := (mul_assoc _ _ _).symm
            _ = S * ↑(u⁻¹) := by rw [hleft_id, one_mul]
        rw [← heq_inv]
        exact hleft_id }

@[simp]
lemma coe_equivOfPowNormLtOne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) {M : ℕ} (hM : 1 ≤ M) (hnorm : ‖T ^ M‖ < 1) :
    (equivOfPowNormLtOne T hM hnorm : E →L[ℝ] E) = 1 - T :=
  ContinuousLinearMap.ext fun _ ↦ rfl

lemma clm_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) (x : E) : (A * B) x = A (B x) := rfl

/-! ### Section 1: Discounted Roof Envelope and Exponential Integrability -/

section RoofEnvelope

/-- Extended-nonnegative discounted roof series `∑' i, Rbar (fbar^[i] y) * ρ ^ i`. -/
noncomputable def roofEnvelopeENN {Q : Type*} (fbar : Q → Q) (Rbar : Q → ℕ) (ρ : ℝ) (y : Q) :
    ℝ≥0∞ :=
  ∑' i : ℕ, (Rbar (fbar^[i] y) : ℝ≥0∞) * (ENNReal.ofReal ρ) ^ i

/-- Invariant full-measure domain `{ y | roofEnvelopeENN fbar Rbar ρ y < ⊤ }`. -/
def GoodRoofSet {Q : Type*} (fbar : Q → Q) (Rbar : Q → ℕ) (ρ : ℝ) : Set Q :=
  { y : Q | roofEnvelopeENN fbar Rbar ρ y < ⊤ }

/-- Real-valued discounted roof potential `(roofEnvelopeENN fbar Rbar ρ y).toReal`. -/
noncomputable def roofEnvelope {Q : Type*} (fbar : Q → Q) (Rbar : Q → ℕ) (ρ : ℝ) (y : Q) : ℝ :=
  (roofEnvelopeENN fbar Rbar ρ y).toReal

lemma measurable_roofEnvelopeENN {Q : Type*} [MeasurableSpace Q] {fbar : Q → Q} {Rbar : Q → ℕ}
    (hf : Measurable fbar) (hRm : Measurable Rbar) (ρ : ℝ) :
    Measurable (roofEnvelopeENN fbar Rbar ρ) :=
  Measurable.tsum fun i ↦
    ((measurable_from_top.comp (hRm.comp (hf.iterate i)) :
      Measurable fun y : Q ↦ (Rbar (fbar^[i] y) : ℝ≥0∞)).mul measurable_const)

lemma measurableSet_goodRoofSet {Q : Type*} [MeasurableSpace Q] {fbar : Q → Q} {Rbar : Q → ℕ}
    (hf : Measurable fbar) (hRm : Measurable Rbar) (ρ : ℝ) :
    MeasurableSet (GoodRoofSet fbar Rbar ρ) :=
  measurableSet_lt (measurable_roofEnvelopeENN hf hRm ρ) measurable_const

lemma measurable_roofEnvelope {Q : Type*} [MeasurableSpace Q] {fbar : Q → Q} {Rbar : Q → ℕ}
    (hf : Measurable fbar) (hRm : Measurable Rbar) (ρ : ℝ) :
    Measurable (roofEnvelope fbar Rbar ρ) :=
  ENNReal.measurable_toReal.comp (measurable_roofEnvelopeENN hf hRm ρ)

lemma roofEnvelope_nonneg {Q : Type*} (fbar : Q → Q) (Rbar : Q → ℕ) (ρ : ℝ) (y : Q) :
    0 ≤ roofEnvelope fbar Rbar ρ y :=
  ENNReal.toReal_nonneg

lemma roofEnvelopeENN_eq_add_mul {Q : Type*} (fbar : Q → Q) (Rbar : Q → ℕ) (ρ : ℝ) (y : Q) :
    roofEnvelopeENN fbar Rbar ρ y =
      (Rbar y : ℝ≥0∞) + ENNReal.ofReal ρ * roofEnvelopeENN fbar Rbar ρ (fbar y) := by
  unfold roofEnvelopeENN
  rw [← Summable.sum_add_tsum_nat_add' (k := 1) CompleteLattice.summable]
  simp only [Finset.sum_range_one, Function.iterate_zero_apply, pow_zero, mul_one]
  congr 1
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  rw [Function.iterate_succ_apply, pow_succ']
  ring

lemma mem_goodRoofSet_iff_fbar {Q : Type*} {fbar : Q → Q} {Rbar : Q → ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (y : Q) :
    y ∈ GoodRoofSet fbar Rbar ρ ↔ fbar y ∈ GoodRoofSet fbar Rbar ρ := by
  change roofEnvelopeENN fbar Rbar ρ y < ⊤ ↔ roofEnvelopeENN fbar Rbar ρ (fbar y) < ⊤
  rw [roofEnvelopeENN_eq_add_mul]
  have hρ_ne0 : ENNReal.ofReal ρ ≠ 0 := (ENNReal.ofReal_pos.mpr hρ).ne'
  constructor
  · intro hlt
    by_contra hge
    have htop : roofEnvelopeENN fbar Rbar ρ (fbar y) = ⊤ := top_unique (not_lt.mp hge)
    rw [htop, ENNReal.mul_top hρ_ne0, add_top] at hlt
    exact lt_irrefl ⊤ hlt
  · intro hlt
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top _,
      lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlt.ne)⟩

lemma roofEnvelope_eq_add_mul {Q : Type*} {fbar : Q → Q} {Rbar : Q → ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {y : Q} (hy : y ∈ GoodRoofSet fbar Rbar ρ) :
    roofEnvelope fbar Rbar ρ y =
      (Rbar y : ℝ) + ρ * roofEnvelope fbar Rbar ρ (fbar y) := by
  have hfy : fbar y ∈ GoodRoofSet fbar Rbar ρ := (mem_goodRoofSet_iff_fbar hρ y).mp hy
  unfold roofEnvelope
  rw [roofEnvelopeENN_eq_add_mul,
    ENNReal.toReal_add (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfy.ne),
    ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ.le]

lemma natCast_le_roofEnvelope {Q : Type*} {fbar : Q → Q} {Rbar : Q → ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {y : Q} (hy : y ∈ GoodRoofSet fbar Rbar ρ) :
    (Rbar y : ℝ) ≤ roofEnvelope fbar Rbar ρ y := by
  rw [roofEnvelope_eq_add_mul hρ hy]
  exact le_add_of_nonneg_right (mul_nonneg hρ.le (roofEnvelope_nonneg _ _ _ _))

lemma iterate_mem_goodRoofSet {Q : Type*} {fbar : Q → Q} {Rbar : Q → ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {y : Q} (hy : y ∈ GoodRoofSet fbar Rbar ρ) :
    ∀ k : ℕ, fbar^[k] y ∈ GoodRoofSet fbar Rbar ρ
  | 0 => hy
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (mem_goodRoofSet_iff_fbar hρ _).mp (iterate_mem_goodRoofSet hρ hy k)

lemma roofEnvelope_eq_sum_add_pow_mul {Q : Type*} {fbar : Q → Q} {Rbar : Q → ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) {y : Q} (hy : y ∈ GoodRoofSet fbar Rbar ρ) :
    ∀ k : ℕ, roofEnvelope fbar Rbar ρ y =
      (∑ i ∈ Finset.range k, (Rbar (fbar^[i] y) : ℝ) * ρ ^ i) +
        ρ ^ k * roofEnvelope fbar Rbar ρ (fbar^[k] y)
  | 0 => by simp
  | k + 1 => by
    rw [roofEnvelope_eq_sum_add_pow_mul hρ hy k, Finset.sum_range_succ,
      roofEnvelope_eq_add_mul hρ (iterate_mem_goodRoofSet hρ hy k),
      Function.iterate_succ_apply', pow_succ']
    ring

lemma hasSum_roofEnvelope {Q : Type*} {fbar : Q → Q} {Rbar : Q → ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {y : Q} (hy : y ∈ GoodRoofSet fbar Rbar ρ) :
    HasSum (fun i : ℕ ↦ (Rbar (fbar^[i] y) : ℝ) * ρ ^ i) (roofEnvelope fbar Rbar ρ y) := by
  have hne : ∀ i : ℕ, (Rbar (fbar^[i] y) : ℝ≥0∞) * (ENNReal.ofReal ρ) ^ i ≠ ⊤ := fun i ↦
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hsum : Summable (fun i : ℕ ↦
      ((Rbar (fbar^[i] y) : ℝ≥0∞) * (ENNReal.ofReal ρ) ^ i).toReal) :=
    ENNReal.summable_toReal hy.ne
  have htsum : (∑' i : ℕ,
      ((Rbar (fbar^[i] y) : ℝ≥0∞) * (ENNReal.ofReal ρ) ^ i).toReal) =
      roofEnvelope fbar Rbar ρ y :=
    (ENNReal.tsum_toReal_eq hne).symm
  have hcongr : (fun i : ℕ ↦
      ((Rbar (fbar^[i] y) : ℝ≥0∞) * (ENNReal.ofReal ρ) ^ i).toReal) =
      fun i : ℕ ↦ (Rbar (fbar^[i] y) : ℝ) * ρ ^ i := funext fun i ↦ by
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hρ.le]
  rw [hcongr] at hsum htsum
  exact htsum ▸ hsum.hasSum

lemma measure_compl_goodRoofSet_eq_zero {Q : Type*} [MeasurableSpace Q] {νbar : Measure Q}
    {fbar : Q → Q} {Rbar : Q → ℕ} (hmp : MeasurePreserving fbar νbar νbar)
    (hRm : Measurable Rbar) (hInt : Integrable (fun y ↦ (Rbar y : ℝ)) νbar)
    {ρ : ℝ} (_hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    νbar (GoodRoofSet fbar Rbar ρ)ᶜ = 0 := by
  have hlin_R : ∫⁻ y, (Rbar y : ℝ≥0∞) ∂νbar < ⊤ := by
    have heq : ∫⁻ y, (Rbar y : ℝ≥0∞) ∂νbar = ENNReal.ofReal (∫ y, (Rbar y : ℝ) ∂νbar) := by
      rw [ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)]
      simp [ENNReal.ofReal_natCast]
    rw [heq]; exact ENNReal.ofReal_lt_top
  have hlin_V : ∫⁻ y, roofEnvelopeENN fbar Rbar ρ y ∂νbar < ⊤ := by
    unfold roofEnvelopeENN
    rw [lintegral_tsum (f := fun i y ↦ (Rbar (fbar^[i] y) : ℝ≥0∞) * (ENNReal.ofReal ρ) ^ i)
      fun i ↦ ((measurable_from_top.comp (hRm.comp (hmp.measurable.iterate i)) :
        Measurable fun y : Q ↦ (Rbar (fbar^[i] y) : ℝ≥0∞)).mul measurable_const).aemeasurable]
    have hterm : ∀ i : ℕ,
        ∫⁻ y, (Rbar (fbar^[i] y) : ℝ≥0∞) * (ENNReal.ofReal ρ) ^ i ∂νbar =
          (∫⁻ y, (Rbar y : ℝ≥0∞) ∂νbar) * (ENNReal.ofReal ρ) ^ i := fun i ↦ by
      rw [lintegral_mul_const (f := fun y : Q ↦ (Rbar (fbar^[i] y) : ℝ≥0∞)) _
        (measurable_from_top.comp (hRm.comp (hmp.measurable.iterate i))),
        (hmp.iterate i).lintegral_comp (f := fun y : Q ↦ (Rbar y : ℝ≥0∞))
          (measurable_from_top.comp hRm)]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hsub_pos : 0 < 1 - ENNReal.ofReal ρ :=
      tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hρ1)
    exact ENNReal.mul_lt_top hlin_R (ENNReal.inv_lt_top.mpr hsub_pos)
  exact ae_lt_top (measurable_roofEnvelopeENN hmp.measurable hRm ρ) hlin_V.ne

namespace IsFullBranchGibbsMarkov

variable {Q J : Type*} [MetricSpace Q] [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  [Countable J] [Nonempty J]
  {fbar : Q → Q} {m νbar : Measure Q} {P : J → Set Q} {β₁ : ℝ}

lemma inverseBranch_mem_goodRoofSet_iff (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {ρ : ℝ} (hρ : 0 < ρ) (j : J) (y : Q) :
    h.inverseBranch j y ∈ GoodRoofSet fbar Rbar ρ ↔ y ∈ GoodRoofSet fbar Rbar ρ := by
  rw [mem_goodRoofSet_iff_fbar hρ, h.apply_inverseBranch]

lemma wordBranch_mem_goodRoofSet_iff (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ (w : List J) (y : Q),
      h.wordBranch w y ∈ GoodRoofSet fbar Rbar ρ ↔ y ∈ GoodRoofSet fbar Rbar ρ
  | [], _ => Iff.rfl
  | j :: w, y => by
    rw [wordBranch_cons, h.inverseBranch_mem_goodRoofSet_iff hρ j,
      h.wordBranch_mem_goodRoofSet_iff hρ w y]

lemma roofEnvelope_inverseBranch (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ : ℝ} (hρ : 0 < ρ) (j : J) {y : Q} (hy : y ∈ GoodRoofSet fbar Rbar ρ) :
    roofEnvelope fbar Rbar ρ (h.inverseBranch j y) =
      (Rj j : ℝ) + ρ * roofEnvelope fbar Rbar ρ y := by
  rw [roofEnvelope_eq_add_mul hρ ((h.inverseBranch_mem_goodRoofSet_iff hρ j y).mpr hy),
    hRj_eq j _ (h.inverseBranch_mem j y), h.apply_inverseBranch]

/-- Jensen exponential integrability of `roofEnvelope` from base piece exponential moments. -/
theorem integrable_exp_mul_roofEnvelope (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hInt : Integrable (fun y ↦ (Rbar y : ℝ)) νbar)
    {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {θ : ℝ} (_hθ : 0 < θ)
    (hsum_θ : Summable (fun j : J ↦ νbar.real (P j) * Real.exp (θ * ((Rj j - 1 : ℕ) : ℝ))))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {c : ℝ} (_hc0 : 0 ≤ c) (hc : c ≤ (1 - ρ) * θ) :
    Integrable (fun y : Q ↦ Real.exp (c * roofEnvelope fbar Rbar ρ y)) νbar := by
  have : IsProbabilityMeasure νbar := h.isProbabilityMeasure_inv
  have h1_sub : 0 < 1 - ρ := sub_pos.mpr hρ1
  set γc : ℝ := c / (1 - ρ)
  have hγc_le : γc ≤ θ := (div_le_iff₀ h1_sub).mpr (by linarith)
  have hlin_Rexp : ∫⁻ y, ENNReal.ofReal (Real.exp (γc * (Rbar y : ℝ))) ∂νbar < ⊤ := by
    have hcov : ∫⁻ y, ENNReal.ofReal (Real.exp (γc * (Rbar y : ℝ))) ∂νbar =
        ∑' j : J, ∫⁻ y in P j, ENNReal.ofReal (Real.exp (γc * (Rbar y : ℝ))) ∂νbar := by
      calc ∫⁻ y, ENNReal.ofReal (Real.exp (γc * (Rbar y : ℝ))) ∂νbar
        _ = ∫⁻ y in ⋃ j : J, P j, ENNReal.ofReal (Real.exp (γc * (Rbar y : ℝ))) ∂νbar := by
            rw [h.iUnion_piece, Measure.restrict_univ]
        _ = ∑' j : J, ∫⁻ y in P j, ENNReal.ofReal (Real.exp (γc * (Rbar y : ℝ))) ∂νbar :=
            lintegral_iUnion h.measurableSet_piece h.pairwise_disjoint _
    rw [hcov]
    have hpiece : ∀ j : J,
        ∫⁻ y in P j, ENNReal.ofReal (Real.exp (γc * (Rbar y : ℝ))) ∂νbar ≤
          ENNReal.ofReal (Real.exp θ *
            (νbar.real (P j) * Real.exp (θ * ((Rj j - 1 : ℕ) : ℝ)))) := fun j ↦ by
      have hcongr : ∫⁻ y in P j, ENNReal.ofReal (Real.exp (γc * (Rbar y : ℝ))) ∂νbar =
          ∫⁻ _y in P j, ENNReal.ofReal (Real.exp (γc * (Rj j : ℝ))) ∂νbar :=
        setLIntegral_congr_fun (h.measurableSet_piece j) fun y hy ↦ by rw [hRj_eq j y hy]
      rw [hcongr, setLIntegral_const, ← ofReal_measureReal,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : Real.exp (γc * (Rj j : ℝ)) ≤
          Real.exp θ * Real.exp (θ * ((Rj j - 1 : ℕ) : ℝ)) := by
        rw [← Real.exp_add, Nat.cast_sub (hRj1 j), Nat.cast_one]
        exact Real.exp_le_exp.mpr (by nlinarith [show (1 : ℝ) ≤ Rj j by exact_mod_cast hRj1 j])
      calc Real.exp (γc * (Rj j : ℝ)) * νbar.real (P j)
        _ ≤ (Real.exp θ * Real.exp (θ * ((Rj j - 1 : ℕ) : ℝ))) * νbar.real (P j) :=
          mul_le_mul_of_nonneg_right hexp measureReal_nonneg
        _ = Real.exp θ * (νbar.real (P j) * Real.exp (θ * ((Rj j - 1 : ℕ) : ℝ))) := by ring
    calc ∑' j : J, ∫⁻ y in P j, ENNReal.ofReal (Real.exp (γc * (Rbar y : ℝ))) ∂νbar
      _ ≤ ∑' j : J, ENNReal.ofReal (Real.exp θ *
            (νbar.real (P j) * Real.exp (θ * ((Rj j - 1 : ℕ) : ℝ)))) :=
          tsum_le_tsum hpiece
      _ = ENNReal.ofReal (∑' j : J, Real.exp θ *
            (νbar.real (P j) * Real.exp (θ * ((Rj j - 1 : ℕ) : ℝ)))) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            (hsum_θ.mul_left (Real.exp θ))).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hjensen_pt : ∀ y ∈ GoodRoofSet fbar Rbar ρ,
      ENNReal.ofReal (Real.exp (c * roofEnvelope fbar Rbar ρ y)) ≤
        ∑' i : ℕ, ENNReal.ofReal ((1 - ρ) * ρ ^ i *
          Real.exp (γc * (Rbar (fbar^[i] y) : ℝ))) := fun y hy ↦ by
    by_cases htop : (∑' i : ℕ, ENNReal.ofReal ((1 - ρ) * ρ ^ i *
        Real.exp (γc * (Rbar (fbar^[i] y) : ℝ)))) = ⊤
    · rw [htop]; exact le_top
    · set z : ℝ := c * roofEnvelope fbar Rbar ρ y
      let g : ℕ → ℝ := fun i ↦ (1 - ρ) * ρ ^ i * Real.exp (γc * (Rbar (fbar^[i] y) : ℝ))
      have hg_nn : ∀ i, 0 ≤ g i := fun _ ↦ by positivity
      have hg_sum : Summable g :=
        (ENNReal.summable_toReal htop).congr fun i ↦ ENNReal.toReal_ofReal (hg_nn i)
      have hgeom : HasSum (fun i : ℕ ↦ (1 - ρ) * ρ ^ i) 1 := by
        simpa [mul_inv_cancel₀ h1_sub.ne'] using
          (hasSum_geometric_of_lt_one hρ0.le hρ1).mul_left (1 - ρ)
      have hu_sum :
          HasSum (fun i : ℕ ↦ (1 - ρ) * ρ ^ i * (γc * (Rbar (fbar^[i] y) : ℝ))) z := by
        have hcongr : (fun i : ℕ ↦ (1 - ρ) * ρ ^ i * (γc * (Rbar (fbar^[i] y) : ℝ))) =
            fun i : ℕ ↦ c * ((Rbar (fbar^[i] y) : ℝ) * ρ ^ i) := funext fun i ↦ by
          dsimp only [γc]; field_simp [h1_sub.ne']
        rw [hcongr]
        exact (hasSum_roofEnvelope hρ0 hy).mul_left c
      let f_lin : ℕ → ℝ := fun i ↦ Real.exp z *
        ((1 - ρ) * ρ ^ i * (1 - z) + (1 - ρ) * ρ ^ i * (γc * (Rbar (fbar^[i] y) : ℝ)))
      have hf_hasSum : HasSum f_lin (Real.exp z) := by
        have h1 := ((hgeom.mul_right (1 - z)).add hu_sum).mul_left (Real.exp z)
        simpa [f_lin, one_mul, sub_add_cancel, mul_one] using h1
      have hf_le_g : ∀ i : ℕ, f_lin i ≤ g i := fun i ↦ by
        set ui : ℝ := γc * (Rbar (fbar^[i] y) : ℝ)
        have hexp_sub : Real.exp z * (1 + ui - z) ≤ Real.exp ui := by
          have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (ui - z)) (Real.exp_pos z).le
          rw [← Real.exp_add, add_sub_cancel] at h1
          linarith
        calc f_lin i = ((1 - ρ) * ρ ^ i) * (Real.exp z * (1 + ui - z)) := by
              dsimp only [f_lin, ui]; ring
          _ ≤ ((1 - ρ) * ρ ^ i) * Real.exp ui :=
              mul_le_mul_of_nonneg_left hexp_sub (by positivity)
          _ = g i := by dsimp only [g, ui]
      have hz_le : Real.exp z ≤ ∑' i : ℕ, g i :=
        hf_hasSum.tsum_eq ▸ hf_hasSum.summable.tsum_le_tsum hf_le_g hg_sum
      rw [← ENNReal.ofReal_tsum_of_nonneg hg_nn hg_sum]
      exact ENNReal.ofReal_le_ofReal hz_le
  have hmeas_V : Measurable (fun y : Q ↦ Real.exp (c * roofEnvelope fbar Rbar ρ y)) :=
    Real.measurable_exp.comp ((measurable_roofEnvelope h.measurable_f hRm ρ).const_mul c)
  refine ⟨hmeas_V.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  have hae_good : ∀ᵐ y ∂νbar, y ∈ GoodRoofSet fbar Rbar ρ :=
    ae_iff.mpr (measure_compl_goodRoofSet_eq_zero h.measurePreserving_inv hRm hInt hρ0 hρ1)
  have hlin_le : ∫⁻ y, ENNReal.ofReal (Real.exp (c * roofEnvelope fbar Rbar ρ y)) ∂νbar ≤
      ∑' i : ℕ, ∫⁻ y, ENNReal.ofReal ((1 - ρ) * ρ ^ i *
        Real.exp (γc * (Rbar (fbar^[i] y) : ℝ))) ∂νbar := by
    rw [← lintegral_tsum (f := fun i y ↦ ENNReal.ofReal ((1 - ρ) * ρ ^ i *
        Real.exp (γc * (Rbar (fbar^[i] y) : ℝ))))
      fun i ↦ (ENNReal.measurable_ofReal.comp
        ((Real.measurable_exp.comp
          ((measurable_from_top.comp (hRm.comp (h.measurable_f.iterate i))).const_mul
            γc)).const_mul _)).aemeasurable]
    exact lintegral_mono_ae (hae_good.mono hjensen_pt)
  have hterm_eq : ∀ i : ℕ,
      ∫⁻ y, ENNReal.ofReal ((1 - ρ) * ρ ^ i * Real.exp (γc * (Rbar (fbar^[i] y) : ℝ))) ∂νbar =
        ENNReal.ofReal ((1 - ρ) * ρ ^ i) *
          ∫⁻ y, ENNReal.ofReal (Real.exp (γc * (Rbar y : ℝ))) ∂νbar := fun i ↦ by
    have hmul : (fun y : Q ↦ ENNReal.ofReal
        ((1 - ρ) * ρ ^ i * Real.exp (γc * (Rbar (fbar^[i] y) : ℝ)))) =
        fun y : Q ↦ ENNReal.ofReal ((1 - ρ) * ρ ^ i) *
          ENNReal.ofReal (Real.exp (γc * (Rbar (fbar^[i] y) : ℝ))) :=
      funext fun _ ↦ ENNReal.ofReal_mul (by positivity)
    rw [hmul, lintegral_const_mul
      (f := fun y : Q ↦ ENNReal.ofReal (Real.exp (γc * (Rbar (fbar^[i] y) : ℝ)))) _
      (ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp
          ((measurable_from_top.comp (hRm.comp (h.measurable_f.iterate i))).const_mul γc))),
      (h.measurePreserving_inv.iterate i).lintegral_comp
        (f := fun y : Q ↦ ENNReal.ofReal (Real.exp (γc * (Rbar y : ℝ))))
        (ENNReal.measurable_ofReal.comp
          (Real.measurable_exp.comp ((measurable_from_top.comp hRm).const_mul γc)))]
  simp_rw [hterm_eq] at hlin_le
  rw [ENNReal.tsum_mul_right] at hlin_le
  have hsum_one : (∑' i : ℕ, ENNReal.ofReal ((1 - ρ) * ρ ^ i)) = 1 := by
    have hs : HasSum (fun i : ℕ ↦ (1 - ρ) * ρ ^ i) 1 := by
      simpa [mul_inv_cancel₀ h1_sub.ne'] using
        (hasSum_geometric_of_lt_one hρ0.le hρ1).mul_left (1 - ρ)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs.summable, hs.tsum_eq,
      ENNReal.ofReal_one]
  rw [hsum_one, one_mul] at hlin_le
  exact hlin_le.trans_lt hlin_Rexp

end IsFullBranchGibbsMarkov

end RoofEnvelope

/-! ### Section 2: Exponentially Weighted `γ`-Hölder Banach Space on `GoodRoofSet` -/

section WeightedHolderSpace

/-- Nonnegative supremum `sSup (Set.range f ∪ {0})`. -/
noncomputable def nonnegSupAux {ι : Type*} (f : ι → ℝ) : ℝ :=
  sSup (Set.range f ∪ {0})

lemma bddAbove_nonnegSup_aux {ι : Type*} {f : ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i, f i ≤ C) : BddAbove (Set.range f ∪ {0}) :=
  ⟨C, fun _ hx ↦ hx.elim (fun ⟨i, hi⟩ ↦ hi ▸ hf i) (fun h0 ↦ h0.symm ▸ hC)⟩

lemma nonnegSup_le_aux {ι : Type*} {f : ι → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i, f i ≤ C) :
    nonnegSupAux f ≤ C :=
  csSup_le ⟨0, Or.inr rfl⟩ fun _ hx ↦ hx.elim (fun ⟨i, hi⟩ ↦ hi ▸ hf i) (fun h0 ↦ h0.symm ▸ hC)

lemma nonnegSup_nonneg_aux {ι : Type*} {f : ι → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i, f i ≤ C) :
    0 ≤ nonnegSupAux f :=
  le_csSup (bddAbove_nonnegSup_aux hC hf) (Or.inr rfl)

lemma le_nonnegSup_aux {ι : Type*} {f : ι → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i, f i ≤ C)
    (i : ι) : f i ≤ nonnegSupAux f :=
  le_csSup (bddAbove_nonnegSup_aux hC hf) (Or.inl ⟨i, rfl⟩)

/-- Exponentially weighted `γ`-Hölder space on `S : Set Q` with weight `exp(α * V x)`. -/
structure WeightedHolder {Q : Type*} [MetricSpace Q] (S : Set Q) (V : Q → ℝ) (α γ : ℝ) where
  /-- Underlying function on the invariant subset `S`. -/
  toFun : S → ℝ
  /-- Existence of finite weighted supremum and weighted `γ`-Hölder constants. -/
  exists_bounds : ∃ A ≥ 0, ∃ B ≥ 0,
    (∀ x : S, |toFun x| ≤ A * Real.exp (α * V x.1)) ∧
    (∀ x y : S, |toFun x - toFun y| ≤
      B * max (Real.exp (α * V x.1)) (Real.exp (α * V y.1)) * dist x.1 y.1 ^ γ)

namespace WeightedHolder

section Metric

variable {Q : Type*} [MetricSpace Q] {S : Set Q} {V : Q → ℝ} {α γ : ℝ}

instance : CoeFun (WeightedHolder S V α γ) (fun _ ↦ S → ℝ) := ⟨WeightedHolder.toFun⟩

@[ext]
lemma ext {u v : WeightedHolder S V α γ} (h : ∀ x : S, u x = v x) : u = v := by
  cases u; cases v; congr; exact funext h

/-- Weighted supremum seminorm `sup_{x ∈ S} |v x| / exp(α * V x)`. -/
noncomputable def supSeminorm (v : WeightedHolder S V α γ) : ℝ :=
  nonnegSupAux fun x : S ↦ |v x| / Real.exp (α * V x.1)

/-- Weighted `γ`-Hölder seminorm on `S × S`. -/
noncomputable def holSeminorm (v : WeightedHolder S V α γ) : ℝ :=
  nonnegSupAux fun p : S × S ↦
    |v p.1 - v p.2| /
      (max (Real.exp (α * V p.1.1)) (Real.exp (α * V p.2.1)) * dist p.1.1 p.2.1 ^ γ)

lemma supSeminorm_le_of_bound (v : WeightedHolder S V α γ) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x : S, |v x| ≤ A * Real.exp (α * V x.1)) :
    v.supSeminorm ≤ A :=
  nonnegSup_le_aux hA0 fun x ↦ (div_le_iff₀ (Real.exp_pos _)).mpr (hA x)

lemma holSeminorm_le_of_bound (v : WeightedHolder S V α γ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x y : S, |v x - v y| ≤
      B * max (Real.exp (α * V x.1)) (Real.exp (α * V y.1)) * dist x.1 y.1 ^ γ) :
    v.holSeminorm ≤ B := by
  refine nonnegSup_le_aux hB0 fun ⟨x, y⟩ ↦ ?_
  by_cases hxy : x = y
  · rw [hxy, sub_self, abs_zero, zero_div]; exact hB0
  · have hd : 0 < dist x.1 y.1 := dist_pos.mpr fun heq ↦ hxy (Subtype.ext heq)
    have hden : 0 < max (Real.exp (α * V x.1)) (Real.exp (α * V y.1)) * dist x.1 y.1 ^ γ :=
      mul_pos (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)) (Real.rpow_pos_of_pos hd γ)
    rw [div_le_iff₀ hden, ← mul_assoc]
    exact hB x y

lemma supSeminorm_nonneg (v : WeightedHolder S V α γ) : 0 ≤ v.supSeminorm := by
  rcases v.exists_bounds with ⟨A, hA0, _, _, hA, _⟩
  exact nonnegSup_nonneg_aux hA0 fun x ↦ (div_le_iff₀ (Real.exp_pos _)).mpr (hA x)

lemma holSeminorm_nonneg (v : WeightedHolder S V α γ) : 0 ≤ v.holSeminorm := by
  rcases v.exists_bounds with ⟨_, _, B, hB0, _, hB⟩
  refine nonnegSup_nonneg_aux hB0 fun ⟨x, y⟩ ↦ ?_
  by_cases hxy : x = y
  · rw [hxy, sub_self, abs_zero, zero_div]; exact hB0
  · have hd : 0 < dist x.1 y.1 := dist_pos.mpr fun heq ↦ hxy (Subtype.ext heq)
    have hden : 0 < max (Real.exp (α * V x.1)) (Real.exp (α * V y.1)) * dist x.1 y.1 ^ γ :=
      mul_pos (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)) (Real.rpow_pos_of_pos hd γ)
    rw [div_le_iff₀ hden, ← mul_assoc]; exact hB x y

lemma abs_apply_le_supSeminorm (v : WeightedHolder S V α γ) (x : S) :
    |v x| ≤ v.supSeminorm * Real.exp (α * V x.1) := by
  rcases v.exists_bounds with ⟨A, hA0, _, _, hA, _⟩
  exact (div_le_iff₀ (Real.exp_pos _)).mp <|
    le_nonnegSup_aux hA0 (fun z ↦ (div_le_iff₀ (Real.exp_pos _)).mpr (hA z)) x

lemma abs_sub_le_holSeminorm (v : WeightedHolder S V α γ) (x y : S) :
    |v x - v y| ≤
      v.holSeminorm * max (Real.exp (α * V x.1)) (Real.exp (α * V y.1)) * dist x.1 y.1 ^ γ := by
  by_cases hxy : x = y
  · subst hxy; rw [sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg v.holSeminorm_nonneg
      (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).le) (Real.rpow_nonneg dist_nonneg γ)
  · rcases v.exists_bounds with ⟨_, _, B, hB0, _, hB⟩
    have hd : 0 < dist x.1 y.1 := dist_pos.mpr fun heq ↦ hxy (Subtype.ext heq)
    have hden : 0 < max (Real.exp (α * V x.1)) (Real.exp (α * V y.1)) * dist x.1 y.1 ^ γ :=
      mul_pos (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)) (Real.rpow_pos_of_pos hd γ)
    have hle := le_nonnegSup_aux
      (f := fun p : S × S ↦
        |v p.1 - v p.2| /
          (max (Real.exp (α * V p.1.1)) (Real.exp (α * V p.2.1)) * dist p.1.1 p.2.1 ^ γ))
      hB0 (fun ⟨a, b⟩ ↦ by
        by_cases hp : a = b
        · rw [hp, sub_self, abs_zero, zero_div]; exact hB0
        · have hd' : 0 < dist a.1 b.1 := dist_pos.mpr fun heq ↦ hp (Subtype.ext heq)
          have hden' : 0 < max (Real.exp (α * V a.1)) (Real.exp (α * V b.1)) *
              dist a.1 b.1 ^ γ :=
            mul_pos (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)) (Real.rpow_pos_of_pos hd' γ)
          rw [div_le_iff₀ hden', ← mul_assoc]; exact hB a b) (x, y)
    rwa [div_le_iff₀ hden, ← mul_assoc] at hle

noncomputable instance : Norm (WeightedHolder S V α γ) :=
  ⟨fun v ↦ v.supSeminorm + v.holSeminorm⟩

lemma norm_def (v : WeightedHolder S V α γ) : ‖v‖ = v.supSeminorm + v.holSeminorm := rfl

lemma supSeminorm_le_norm (v : WeightedHolder S V α γ) : v.supSeminorm ≤ ‖v‖ :=
  le_add_of_nonneg_right v.holSeminorm_nonneg

lemma holSeminorm_le_norm (v : WeightedHolder S V α γ) : v.holSeminorm ≤ ‖v‖ :=
  le_add_of_nonneg_left v.supSeminorm_nonneg

lemma abs_apply_le_norm (v : WeightedHolder S V α γ) (x : S) :
    |v x| ≤ ‖v‖ * Real.exp (α * V x.1) :=
  (v.abs_apply_le_supSeminorm x).trans
    (mul_le_mul_of_nonneg_right v.supSeminorm_le_norm (Real.exp_pos _).le)

lemma abs_sub_le_norm (v : WeightedHolder S V α γ) (x y : S) :
    |v x - v y| ≤
      ‖v‖ * max (Real.exp (α * V x.1)) (Real.exp (α * V y.1)) * dist x.1 y.1 ^ γ :=
  (v.abs_sub_le_holSeminorm x y).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right v.holSeminorm_le_norm
        (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).le)
      (Real.rpow_nonneg dist_nonneg γ))

lemma norm_le_of_bounds (v : WeightedHolder S V α γ) {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ x : S, |v x| ≤ A * Real.exp (α * V x.1))
    (hB : ∀ x y : S, |v x - v y| ≤
      B * max (Real.exp (α * V x.1)) (Real.exp (α * V y.1)) * dist x.1 y.1 ^ γ) :
    ‖v‖ ≤ A + B :=
  add_le_add (v.supSeminorm_le_of_bound hA0 hA) (v.holSeminorm_le_of_bound hB0 hB)

instance : Zero (WeightedHolder S V α γ) :=
  ⟨⟨fun _ ↦ 0, ⟨0, le_rfl, 0, le_rfl, fun _ ↦ by simp, fun _ _ ↦ by simp⟩⟩⟩

instance : Add (WeightedHolder S V α γ) :=
  ⟨fun u v ↦ ⟨fun x ↦ u x + v x,
    ⟨‖u‖ + ‖v‖, add_nonneg (add_nonneg u.supSeminorm_nonneg u.holSeminorm_nonneg)
        (add_nonneg v.supSeminorm_nonneg v.holSeminorm_nonneg),
      ‖u‖ + ‖v‖, add_nonneg (add_nonneg u.supSeminorm_nonneg u.holSeminorm_nonneg)
        (add_nonneg v.supSeminorm_nonneg v.holSeminorm_nonneg),
      fun x ↦ by
        calc |u x + v x| ≤ |u x| + |v x| := abs_add_le _ _
          _ ≤ ‖u‖ * Real.exp (α * V x.1) + ‖v‖ * Real.exp (α * V x.1) :=
              add_le_add (u.abs_apply_le_norm x) (v.abs_apply_le_norm x)
          _ = (‖u‖ + ‖v‖) * Real.exp (α * V x.1) := by ring,
      fun x y ↦ by
        rw [show (u x + v x) - (u y + v y) = (u x - u y) + (v x - v y) by ring]
        exact (abs_add_le _ _).trans
          ((add_le_add (u.abs_sub_le_norm x y) (v.abs_sub_le_norm x y)).trans_eq (by ring))⟩⟩⟩

instance : Neg (WeightedHolder S V α γ) :=
  ⟨fun u ↦ ⟨fun x ↦ -u x, ⟨u.supSeminorm, u.supSeminorm_nonneg, u.holSeminorm,
    u.holSeminorm_nonneg, fun x ↦ by simpa using u.abs_apply_le_supSeminorm x,
    fun x y ↦ by
      rw [show -u x - -u y = -(u x - u y) by ring, abs_neg]
      exact u.abs_sub_le_holSeminorm x y⟩⟩⟩

instance : Sub (WeightedHolder S V α γ) := ⟨fun u v ↦ u + -v⟩

instance : SMul ℝ (WeightedHolder S V α γ) :=
  ⟨fun c u ↦ ⟨fun x ↦ c * u x,
    ⟨|c| * u.supSeminorm, mul_nonneg (abs_nonneg c) u.supSeminorm_nonneg,
      |c| * u.holSeminorm, mul_nonneg (abs_nonneg c) u.holSeminorm_nonneg,
      fun x ↦ by
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (u.abs_apply_le_supSeminorm x) (abs_nonneg c),
      fun x y ↦ by
        rw [← mul_sub, abs_mul, mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((u.abs_sub_le_holSeminorm x y).trans_eq (mul_assoc _ _ _)) (abs_nonneg c)⟩⟩⟩

@[simp] lemma zero_apply (x : S) : (0 : WeightedHolder S V α γ) x = 0 := rfl

@[simp] lemma add_apply (u v : WeightedHolder S V α γ) (x : S) : (u + v) x = u x + v x := rfl

@[simp] lemma neg_apply (u : WeightedHolder S V α γ) (x : S) : (-u) x = -u x := rfl

@[simp] lemma sub_apply (u v : WeightedHolder S V α γ) (x : S) : (u - v) x = u x - v x := rfl

@[simp] lemma smul_apply (c : ℝ) (u : WeightedHolder S V α γ) (x : S) : (c • u) x = c * u x := rfl

instance : AddCommGroup (WeightedHolder S V α γ) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := rfl

lemma norm_sub_rev_aux (u v : WeightedHolder S V α γ) : ‖u - v‖ = ‖v - u‖ := by
  have hsup : (u - v).supSeminorm ≤ (v - u).supSeminorm :=
    (u - v).supSeminorm_le_of_bound (v - u).supSeminorm_nonneg fun x ↦ by
      simpa [abs_sub_comm] using (v - u).abs_apply_le_supSeminorm x
  have hsup' : (v - u).supSeminorm ≤ (u - v).supSeminorm :=
    (v - u).supSeminorm_le_of_bound (u - v).supSeminorm_nonneg fun x ↦ by
      simpa [abs_sub_comm] using (u - v).abs_apply_le_supSeminorm x
  have hhol : (u - v).holSeminorm ≤ (v - u).holSeminorm :=
    (u - v).holSeminorm_le_of_bound (v - u).holSeminorm_nonneg fun x y ↦ by
      rw [show (u - v) x - (u - v) y = -((v - u) x - (v - u) y) by simp; ring, abs_neg]
      exact (v - u).abs_sub_le_holSeminorm x y
  have hhol' : (v - u).holSeminorm ≤ (u - v).holSeminorm :=
    (v - u).holSeminorm_le_of_bound (u - v).holSeminorm_nonneg fun x y ↦ by
      rw [show (v - u) x - (v - u) y = -((u - v) x - (u - v) y) by simp; ring, abs_neg]
      exact (u - v).abs_sub_le_holSeminorm x y
  change (u - v).supSeminorm + (u - v).holSeminorm = (v - u).supSeminorm + (v - u).holSeminorm
  linarith

noncomputable instance : NormedAddCommGroup (WeightedHolder S V α γ) where
  dist u v := ‖u - v‖
  dist_eq u v := by
    rw [add_comm, ← sub_eq_add_neg]
    exact norm_sub_rev_aux u v
  dist_self u := by
    change (u - u).supSeminorm + (u - u).holSeminorm = 0
    have hs : (u - u).supSeminorm ≤ 0 :=
      (u - u).supSeminorm_le_of_bound le_rfl fun x ↦ by simp
    have hh : (u - u).holSeminorm ≤ 0 :=
      (u - u).holSeminorm_le_of_bound le_rfl fun x y ↦ by simp
    linarith [(u - u).supSeminorm_nonneg, (u - u).holSeminorm_nonneg]
  dist_comm u v := norm_sub_rev_aux u v
  dist_triangle u v w := by
    have hsup : (u - w).supSeminorm ≤ (u - v).supSeminorm + (v - w).supSeminorm :=
      (u - w).supSeminorm_le_of_bound
        (add_nonneg (u - v).supSeminorm_nonneg (v - w).supSeminorm_nonneg) fun x ↦ by
          rw [show (u - w) x = (u - v) x + (v - w) x by simp]
          exact (abs_add_le _ _).trans
            ((add_le_add ((u - v).abs_apply_le_supSeminorm x)
              ((v - w).abs_apply_le_supSeminorm x)).trans_eq (by ring))
    have hhol : (u - w).holSeminorm ≤ (u - v).holSeminorm + (v - w).holSeminorm :=
      (u - w).holSeminorm_le_of_bound
        (add_nonneg (u - v).holSeminorm_nonneg (v - w).holSeminorm_nonneg) fun x y ↦ by
          rw [show (u - w) x - (u - w) y = ((u - v) x - (u - v) y) + ((v - w) x - (v - w) y) by
            simp; ring]
          exact (abs_add_le _ _).trans
            ((add_le_add ((u - v).abs_sub_le_holSeminorm x y)
              ((v - w).abs_sub_le_holSeminorm x y)).trans_eq (by ring))
    change (u - w).supSeminorm + (u - w).holSeminorm ≤
      ((u - v).supSeminorm + (u - v).holSeminorm) + ((v - w).supSeminorm + (v - w).holSeminorm)
    linarith
  eq_of_dist_eq_zero {u v} h0 := by
    ext x
    have habs := (u - v).abs_apply_le_norm x
    rw [show ‖u - v‖ = 0 from h0, zero_mul] at habs
    exact sub_eq_zero.mp (abs_nonpos_iff.mp habs)

noncomputable instance : NormedSpace ℝ (WeightedHolder S V α γ) where
  one_smul _ := ext fun _ ↦ one_mul _
  mul_smul _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ ↦ mul_zero _
  smul_add _ _ _ := ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_mul _ _ _
  zero_smul _ := ext fun _ ↦ zero_mul _
  norm_smul_le c u := by
    have hs : (c • u).supSeminorm ≤ |c| * u.supSeminorm :=
      (c • u).supSeminorm_le_of_bound (mul_nonneg (abs_nonneg c) u.supSeminorm_nonneg) fun x ↦ by
        rw [smul_apply, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (u.abs_apply_le_supSeminorm x) (abs_nonneg c)
    have hh : (c • u).holSeminorm ≤ |c| * u.holSeminorm :=
      (c • u).holSeminorm_le_of_bound (mul_nonneg (abs_nonneg c) u.holSeminorm_nonneg) fun x y ↦ by
        rw [smul_apply, smul_apply, ← mul_sub, abs_mul, mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((u.abs_sub_le_holSeminorm x y).trans_eq (mul_assoc _ _ _)) (abs_nonneg c)
    rw [Real.norm_eq_abs, norm_def, norm_def]
    linarith

instance : CompleteSpace (WeightedHolder S V α γ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt_cauchy : ∀ x : S, CauchySeq (fun n ↦ u n x) := fun x ↦
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      have hw : 0 < Real.exp (α * V x.1) := Real.exp_pos _
      rcases Metric.cauchySeq_iff.mp hu (ε / Real.exp (α * V x.1)) (div_pos hε hw) with ⟨N, hN⟩
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [Real.dist_eq]
      exact ((u m - u n).abs_apply_le_norm x).trans_lt
        ((mul_lt_mul_of_pos_right (hN m hm n hn) hw).trans_eq (div_mul_cancel₀ ε hw.ne'))
  choose limFun hpt_lim using fun x : S ↦ cauchySeq_tendsto_of_complete (hpt_cauchy x)
  rcases cauchySeq_bdd hu with ⟨R, hR0, hR_dist⟩
  set C : ℝ := ‖u 0‖ + R
  have hC0 : 0 ≤ C := by linarith [norm_nonneg (u 0), hR0]
  have hu_norm : ∀ n : ℕ, ‖u n‖ ≤ C := fun n ↦ by
    have hd : ‖u n - u 0‖ ≤ R := by rw [← dist_eq_norm]; exact (hR_dist n 0).le
    have htri : ‖u n‖ ≤ ‖u 0‖ + ‖u n - u 0‖ := by
      simpa using norm_add_le (u 0) (u n - u 0)
    linarith
  let v_lim : WeightedHolder S V α γ := ⟨limFun, ⟨C, hC0, C, hC0,
    fun x ↦ le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hpt_lim x))
      (Eventually.of_forall fun n ↦ ((u n).abs_apply_le_norm x).trans
        (mul_le_mul_of_nonneg_right (hu_norm n) (Real.exp_pos _).le)),
    fun x y ↦ le_of_tendsto
      (continuous_abs.continuousAt.tendsto.comp ((hpt_lim x).sub (hpt_lim y)))
      (Eventually.of_forall fun n ↦ ((u n).abs_sub_le_norm x y).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hu_norm n)
            (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).le)
          (Real.rpow_nonneg dist_nonneg γ)))⟩⟩
  refine ⟨v_lim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  rcases Metric.cauchySeq_iff.mp hu (ε / 4) (by positivity) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hbound : ‖u n - v_lim‖ ≤ ε / 4 + ε / 4 :=
    (u n - v_lim).norm_le_of_bounds (by positivity) (by positivity)
      (fun x ↦ le_of_tendsto
        (continuous_abs.continuousAt.tendsto.comp (tendsto_const_nhds.sub (hpt_lim x)))
        (eventually_atTop.mpr ⟨N, fun m hm ↦ ((u n - u m).abs_apply_le_norm x).trans
          (mul_le_mul_of_nonneg_right (hN n hn m hm).le (Real.exp_pos _).le)⟩))
      (fun x y ↦ le_of_tendsto
        (continuous_abs.continuousAt.tendsto.comp
          ((tendsto_const_nhds.sub (hpt_lim x)).sub (tendsto_const_nhds.sub (hpt_lim y))))
        (eventually_atTop.mpr ⟨N, fun m hm ↦ by
          dsimp only [Function.comp_apply]
          rw [show (u n x - u m x) - (u n y - u m y) = (u n - u m) x - (u n - u m) y by simp]
          exact ((u n - u m).abs_sub_le_norm x y).trans
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hN n hn m hm).le
                (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).le)
              (Real.rpow_nonneg dist_nonneg γ))⟩))
  linarith

/-- Constant-one element in `WeightedHolder S V α γ` when `0 ≤ α * V x` on `S`. -/
def one (hV : ∀ x : S, 0 ≤ α * V x.1) : WeightedHolder S V α γ :=
  ⟨fun _ ↦ 1, ⟨1, zero_le_one, 0, le_rfl,
    fun x ↦ by rw [abs_one, one_mul]; exact Real.one_le_exp (hV x),
    fun _ _ ↦ by simp⟩⟩

@[simp] lemma one_apply (hV : ∀ x : S, 0 ≤ α * V x.1) (x : S) :
    (one (S := S) (V := V) (α := α) (γ := γ) hV) x = 1 := rfl

lemma norm_one_le_one (hV : ∀ x : S, 0 ≤ α * V x.1) :
    ‖one (S := S) (V := V) (α := α) (γ := γ) hV‖ ≤ 1 := by
  refine (norm_le_of_bounds _ zero_le_one le_rfl
    (fun x ↦ by rw [one_apply, abs_one, one_mul]; exact Real.one_le_exp (hV x))
    (fun _ _ ↦ by simp)).trans_eq (add_zero 1)

/-- Pointwise absolute value in `WeightedHolder S V α γ`. -/
def abs (v : WeightedHolder S V α γ) : WeightedHolder S V α γ :=
  ⟨fun x ↦ |v x|, ⟨v.supSeminorm, v.supSeminorm_nonneg, v.holSeminorm, v.holSeminorm_nonneg,
    fun x ↦ by simpa using v.abs_apply_le_supSeminorm x,
    fun x y ↦ (abs_abs_sub_abs_le_abs_sub _ _).trans (v.abs_sub_le_holSeminorm x y)⟩⟩

@[simp] lemma abs_apply (v : WeightedHolder S V α γ) (x : S) : v.abs x = |v x| := rfl

/-- Zero-extension of `v : WeightedHolder S V α γ` to the ambient space `Q`. -/
noncomputable def extZero (v : WeightedHolder S V α γ) (x : Q) : ℝ :=
  @dite ℝ (x ∈ S) (Classical.propDecidable _) (fun hx ↦ v ⟨x, hx⟩) (fun _ ↦ 0)

lemma extZero_of_mem (v : WeightedHolder S V α γ) {x : Q} (hx : x ∈ S) :
    v.extZero x = v ⟨x, hx⟩ := by
  unfold extZero; simp only [hx, ↓reduceDIte]

lemma extZero_of_notMem (v : WeightedHolder S V α γ) {x : Q} (hx : x ∉ S) :
    v.extZero x = 0 := by
  unfold extZero; simp only [hx, ↓reduceDIte]

lemma abs_extZero_le (v : WeightedHolder S V α γ) (x : Q) :
    |v.extZero x| ≤ v.supSeminorm * Real.exp (α * V x) := by
  by_cases hx : x ∈ S
  · rw [v.extZero_of_mem hx]; exact v.abs_apply_le_supSeminorm ⟨x, hx⟩
  · rw [v.extZero_of_notMem hx, abs_zero]
    exact mul_nonneg v.supSeminorm_nonneg (Real.exp_pos _).le

lemma abs_extZero_le_norm (v : WeightedHolder S V α γ) (x : Q) :
    |v.extZero x| ≤ ‖v‖ * Real.exp (α * V x) :=
  (v.abs_extZero_le x).trans (mul_le_mul_of_nonneg_right v.supSeminorm_le_norm (Real.exp_pos _).le)

end Metric

section Measure

variable {Q : Type*} [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  {S : Set Q} {V : Q → ℝ} {α γ : ℝ}

lemma measurable_extZero (hSm : MeasurableSet S) (hVm : Measurable V) (hγ : 0 < γ)
    (v : WeightedHolder S V α γ) : Measurable v.extZero := by
  let Sk : ℕ → Set Q := fun k ↦ { x : Q | x ∈ S ∧ |α * V x| ≤ (k : ℝ) }
  have hSk_m : ∀ k : ℕ, MeasurableSet (Sk k) := fun k ↦
    hSm.inter
      (measurableSet_le (continuous_abs.measurable.comp (hVm.const_mul α)) measurable_const)
  have hcont_k : ∀ k : ℕ, Continuous (fun x : Sk k ↦ v ⟨x.1, x.2.1⟩) := fun k ↦
    Metric.continuous_iff.mpr fun a ε hε ↦ by
      set L : ℝ := (‖v‖ + 1) * Real.exp (k : ℝ)
      have hL : 0 < L := by positivity
      refine ⟨(ε / L) ^ (1 / γ), Real.rpow_pos_of_pos (div_pos hε hL) _, fun b hb ↦ ?_⟩
      rw [Real.dist_eq]
      have hmax : max (Real.exp (α * V b.1)) (Real.exp (α * V a.1)) ≤ Real.exp (k : ℝ) :=
        max_le (Real.exp_le_exp.mpr ((le_abs_self _).trans b.2.2))
          (Real.exp_le_exp.mpr ((le_abs_self _).trans a.2.2))
      have hpow : dist b.1 a.1 ^ γ < ((ε / L) ^ (1 / γ)) ^ γ :=
        Real.rpow_lt_rpow dist_nonneg hb hγ
      rw [← Real.rpow_mul (div_pos hε hL).le, one_div_mul_cancel hγ.ne', Real.rpow_one] at hpow
      calc |v ⟨b.1, b.2.1⟩ - v ⟨a.1, a.2.1⟩|
        _ ≤ ‖v‖ * max (Real.exp (α * V b.1)) (Real.exp (α * V a.1)) * dist b.1 a.1 ^ γ :=
            v.abs_sub_le_norm ⟨b.1, b.2.1⟩ ⟨a.1, a.2.1⟩
        _ ≤ L * dist b.1 a.1 ^ γ := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg γ)
            dsimp only [L]
            exact mul_le_mul (by linarith) hmax
              (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).le (by positivity)
        _ < L * (ε / L) := mul_lt_mul_of_pos_left hpow hL
        _ = ε := mul_div_cancel₀ ε hL.ne'
  intro U hU
  have hpre : v.extZero ⁻¹' U =
      (⋃ k : ℕ, (Subtype.val : Sk k → Q) '' ((fun x : Sk k ↦ v ⟨x.1, x.2.1⟩) ⁻¹' U)) ∪
        (Sᶜ ∩ { _x : Q | (0 : ℝ) ∈ U }) := by
    ext x
    by_cases hx : x ∈ S
    · simp only [Set.mem_preimage, v.extZero_of_mem hx, Set.mem_union, Set.mem_iUnion,
        Set.mem_image, Subtype.exists, Set.mem_inter_iff, Set.mem_compl_iff, hx,
        not_true_eq_false, false_and, or_false]
      refine ⟨fun hxU ↦ ?_, fun ⟨_, _, _, hyU, hyx⟩ ↦ hyx ▸ hyU⟩
      obtain ⟨k, hk⟩ := exists_nat_ge |α * V x|
      exact ⟨k, x, ⟨hx, hk⟩, hxU, rfl⟩
    · simp only [Set.mem_preimage, v.extZero_of_notMem hx, Set.mem_union, Set.mem_iUnion,
        Set.mem_image, Subtype.exists, Set.mem_inter_iff, Set.mem_compl_iff, hx,
        not_false_eq_true, true_and]
      exact ⟨fun h0 ↦ Or.inr h0,
        fun h ↦ h.elim (fun ⟨_, _, hy, _, hyx⟩ ↦ False.elim (hx (hyx ▸ hy.1))) id⟩
  rw [hpre]
  exact (MeasurableSet.iUnion fun k ↦
    (MeasurableEmbedding.subtype_coe (hSk_m k)).measurableSet_image.mpr
      ((hcont_k k).measurable hU)).union (hSm.compl.inter (MeasurableSet.const _))

lemma integrable_extZero {νbar : Measure Q} (hSm : MeasurableSet S) (hVm : Measurable V)
    (hγ : 0 < γ) (hInt_w : Integrable (fun x : Q ↦ Real.exp (α * V x)) νbar)
    (v : WeightedHolder S V α γ) : Integrable v.extZero νbar :=
  Integrable.mono' (hInt_w.const_mul ‖v‖) (v.measurable_extZero hSm hVm hγ).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact v.abs_extZero_le_norm x)

/-- Continuous linear functional `v ↦ ∫ x, v.extZero x ∂νbar` on `WeightedHolder S V α γ`. -/
noncomputable def intCLM {νbar : Measure Q} (hSm : MeasurableSet S) (hVm : Measurable V)
    (hγ : 0 < γ) (hInt_w : Integrable (fun x : Q ↦ Real.exp (α * V x)) νbar) :
    WeightedHolder S V α γ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ x, v.extZero x ∂νbar
      map_add' := fun u v ↦ by
        have heq : (u + v).extZero = fun x ↦ u.extZero x + v.extZero x := funext fun x ↦ by
          by_cases hx : x ∈ S
          · simp [extZero_of_mem, hx]
          · simp [extZero_of_notMem, hx]
        rw [heq]
        exact integral_add (u.integrable_extZero hSm hVm hγ hInt_w)
          (v.integrable_extZero hSm hVm hγ hInt_w)
      map_smul' := fun c u ↦ by
        have heq : (c • u).extZero = fun x ↦ c * u.extZero x := funext fun x ↦ by
          by_cases hx : x ∈ S
          · simp [extZero_of_mem, hx]
          · simp [extZero_of_notMem, hx]
        rw [heq, RingHom.id_apply, smul_eq_mul, integral_const_mul] }
    (∫ x, Real.exp (α * V x) ∂νbar)
    (fun v ↦ by
      rw [Real.norm_eq_abs]
      calc |∫ x, v.extZero x ∂νbar|
        _ ≤ ∫ x, |v.extZero x| ∂νbar := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm v.extZero
        _ ≤ ∫ x, ‖v‖ * Real.exp (α * V x) ∂νbar :=
            integral_mono (v.integrable_extZero hSm hVm hγ hInt_w).abs (hInt_w.const_mul ‖v‖)
              fun x ↦ v.abs_extZero_le_norm x
        _ = (∫ x, Real.exp (α * V x) ∂νbar) * ‖v‖ := by rw [integral_const_mul, mul_comm])

@[simp]
lemma intCLM_apply {νbar : Measure Q} (hSm : MeasurableSet S) (hVm : Measurable V)
    (hγ : 0 < γ) (hInt_w : Integrable (fun x : Q ↦ Real.exp (α * V x)) νbar)
    (v : WeightedHolder S V α γ) :
    intCLM hSm hVm hγ hInt_w v = ∫ x, v.extZero x ∂νbar := rfl

lemma intCLM_one {νbar : Measure Q} [IsProbabilityMeasure νbar] (hSm : MeasurableSet S)
    (hSc : νbar Sᶜ = 0) (hVm : Measurable V) (hV : ∀ x : S, 0 ≤ α * V x.1) (hγ : 0 < γ)
    (hInt_w : Integrable (fun x : Q ↦ Real.exp (α * V x)) νbar) :
    intCLM hSm hVm hγ hInt_w (one hV) = 1 := by
  rw [intCLM_apply]
  have hae : (one (S := S) (V := V) (α := α) (γ := γ) hV).extZero =ᵐ[νbar] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_iff.mpr hSc] with x hx
    rw [extZero_of_mem _ hx, one_apply]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

end Measure

end WeightedHolder

end WeightedHolderSpace

/-! ### Section 3: Untwisted Base Transfer Operator and Koopman Duality -/

section BaseTransfer

namespace IsFullBranchGibbsMarkov

variable {Q J : Type*} [MetricSpace Q] [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  [Countable J] [Nonempty J]
  {fbar : Q → Q} {m νbar : Measure Q} {P : J → Set Q} {β₁ : ℝ}

lemma rpow_dist_le_dist (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (x y : Q) :
    dist x y ≤ dist x y ^ γ := by
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hd_pos
  · rw [← hd0, Real.zero_rpow hγ0.ne']
  · simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hd_pos (h.dist_le_one x y) hγ1

lemma baseTransfer_raw_bounds (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ M_α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hM_α1 : 1 ≤ M_α)
    (hM_α : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ≤ M_α)
    (v : WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ) :
    let hinv_S : ∀ (j : J) (y : GoodRoofSet fbar Rbar ρ),
        h.inverseBranch j y.1 ∈ GoodRoofSet fbar Rbar ρ :=
      fun j y ↦ (h.inverseBranch_mem_goodRoofSet_iff hρ0 j y.1).mpr y.2
    (∀ y : GoodRoofSet fbar Rbar ρ,
      Summable (fun j : J ↦ h.normWeight j y.1 * v ⟨h.inverseBranch j y.1, hinv_S j y⟩)) ∧
    (∀ y : GoodRoofSet fbar Rbar ρ,
      |∑' j : J, h.normWeight j y.1 * v ⟨h.inverseBranch j y.1, hinv_S j y⟩| ≤
        M_α * v.supSeminorm * Real.exp (α * ρ * roofEnvelope fbar Rbar ρ y.1)) ∧
    (∀ x y : GoodRoofSet fbar Rbar ρ,
      |(∑' j : J, h.normWeight j x.1 * v ⟨h.inverseBranch j x.1, hinv_S j x⟩) -
        (∑' j : J, h.normWeight j y.1 * v ⟨h.inverseBranch j y.1, hinv_S j y⟩)| ≤
        ((β₁ ^ γ * M_α) * v.holSeminorm + (h.normWeightLip * M_α) * v.supSeminorm) *
          max (Real.exp (α * roofEnvelope fbar Rbar ρ x.1))
            (Real.exp (α * roofEnvelope fbar Rbar ρ y.1)) * dist x.1 y.1 ^ γ) := by
  have hinv_S : ∀ (j : J) (y : GoodRoofSet fbar Rbar ρ),
      h.inverseBranch j y.1 ∈ GoodRoofSet fbar Rbar ρ :=
    fun j y ↦ (h.inverseBranch_mem_goodRoofSet_iff hρ0 j y.1).mpr y.2
  have hM_nn : 0 ≤ M_α := by linarith
  have hsum_v : ∀ y : GoodRoofSet fbar Rbar ρ,
      Summable (fun j : J ↦ h.normWeight j y.1 * v ⟨h.inverseBranch j y.1, hinv_S j y⟩) :=
    fun y ↦ Summable.of_norm_bounded
      (((hM_α y.1).1).mul_left
        (v.supSeminorm * Real.exp (α * ρ * roofEnvelope fbar Rbar ρ y.1))) fun j ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (h.normWeight_pos j y.1)]
        have hv := v.abs_apply_le_supSeminorm ⟨h.inverseBranch j y.1, hinv_S j y⟩
        rw [h.roofEnvelope_inverseBranch hRj_eq hρ0 j y.2, mul_add, ← mul_assoc, Real.exp_add] at hv
        exact (mul_le_mul_of_nonneg_left hv (h.normWeight_pos j y.1).le).trans_eq (by ring)
  have hsup_step : ∀ y : GoodRoofSet fbar Rbar ρ,
      |∑' j : J, h.normWeight j y.1 * v ⟨h.inverseBranch j y.1, hinv_S j y⟩| ≤
        M_α * v.supSeminorm * Real.exp (α * ρ * roofEnvelope fbar Rbar ρ y.1) := fun y ↦ by
    calc |∑' j : J, h.normWeight j y.1 * v ⟨h.inverseBranch j y.1, hinv_S j y⟩|
      _ ≤ ∑' j : J, |h.normWeight j y.1 * v ⟨h.inverseBranch j y.1, hinv_S j y⟩| :=
          abs_tsum_le_tsum_abs_aux (hsum_v y)
      _ ≤ ∑' j : J, (v.supSeminorm * Real.exp (α * ρ * roofEnvelope fbar Rbar ρ y.1)) *
            (h.normWeight j y.1 * Real.exp (α * (Rj j : ℝ))) :=
          (hsum_v y).abs.tsum_le_tsum (fun j ↦ by
            rw [abs_mul, abs_of_pos (h.normWeight_pos j y.1)]
            have hv := v.abs_apply_le_supSeminorm ⟨h.inverseBranch j y.1, hinv_S j y⟩
            rw [h.roofEnvelope_inverseBranch hRj_eq hρ0 j y.2, mul_add, ← mul_assoc,
              Real.exp_add] at hv
            exact (mul_le_mul_of_nonneg_left hv (h.normWeight_pos j y.1).le).trans_eq (by ring))
            (((hM_α y.1).1).mul_left _)
      _ = (v.supSeminorm * Real.exp (α * ρ * roofEnvelope fbar Rbar ρ y.1)) *
            ∑' j : J, h.normWeight j y.1 * Real.exp (α * (Rj j : ℝ)) := tsum_mul_left
      _ ≤ (v.supSeminorm * Real.exp (α * ρ * roofEnvelope fbar Rbar ρ y.1)) * M_α :=
          mul_le_mul_of_nonneg_left (hM_α y.1).2
            (mul_nonneg v.supSeminorm_nonneg (Real.exp_pos _).le)
      _ = M_α * v.supSeminorm * Real.exp (α * ρ * roofEnvelope fbar Rbar ρ y.1) := by ring
  have hhol_ord : ∀ {x y : GoodRoofSet fbar Rbar ρ},
      roofEnvelope fbar Rbar ρ x.1 ≤ roofEnvelope fbar Rbar ρ y.1 →
      |(∑' j : J, h.normWeight j x.1 * v ⟨h.inverseBranch j x.1, hinv_S j x⟩) -
        (∑' j : J, h.normWeight j y.1 * v ⟨h.inverseBranch j y.1, hinv_S j y⟩)| ≤
        ((β₁ ^ γ * M_α) * v.holSeminorm + (h.normWeightLip * M_α) * v.supSeminorm) *
          Real.exp (α * roofEnvelope fbar Rbar ρ y.1) * dist x.1 y.1 ^ γ :=
    fun {x y} hVxy ↦ by
      rw [← (hsum_v x).tsum_sub (hsum_v y)]
      have hexp_ρ : Real.exp (α * (ρ * roofEnvelope fbar Rbar ρ y.1)) ≤
          Real.exp (α * roofEnvelope fbar Rbar ρ y.1) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (roofEnvelope_nonneg fbar Rbar ρ y.1) hρ1.le) hα0.le)
      have hexp_x : Real.exp (α * (ρ * roofEnvelope fbar Rbar ρ x.1)) ≤
          Real.exp (α * roofEnvelope fbar Rbar ρ y.1) :=
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hVxy hρ0.le) hα0.le)).trans hexp_ρ
      have hterm_sharp : ∀ j : J,
          |h.normWeight j x.1 * v ⟨h.inverseBranch j x.1, hinv_S j x⟩ -
            h.normWeight j y.1 * v ⟨h.inverseBranch j y.1, hinv_S j y⟩| ≤
          ((β₁ ^ γ * v.holSeminorm + h.normWeightLip * v.supSeminorm) *
            Real.exp (α * roofEnvelope fbar Rbar ρ y.1) * dist x.1 y.1 ^ γ) *
            (h.normWeight j y.1 * Real.exp (α * (Rj j : ℝ))) := fun j ↦ by
        have hsplit : h.normWeight j x.1 * v ⟨h.inverseBranch j x.1, hinv_S j x⟩ -
            h.normWeight j y.1 * v ⟨h.inverseBranch j y.1, hinv_S j y⟩ =
            (h.normWeight j x.1 - h.normWeight j y.1) *
              v ⟨h.inverseBranch j x.1, hinv_S j x⟩ +
            h.normWeight j y.1 *
              (v ⟨h.inverseBranch j x.1, hinv_S j x⟩ -
                v ⟨h.inverseBranch j y.1, hinv_S j y⟩) := by ring
        have hw_diff : |h.normWeight j x.1 - h.normWeight j y.1| ≤
            h.normWeightLip * h.normWeight j y.1 * dist x.1 y.1 ^ γ :=
          (h.abs_normWeight_sub_le j x.1 y.1).trans
            (mul_le_mul_of_nonneg_left (h.rpow_dist_le_dist hγ0 hγ1 x.1 y.1)
              (mul_nonneg h.normWeightLip_nonneg (h.normWeight_pos j y.1).le))
        have hv_x : |v ⟨h.inverseBranch j x.1, hinv_S j x⟩| ≤
            v.supSeminorm * Real.exp (α * (Rj j : ℝ)) *
              Real.exp (α * roofEnvelope fbar Rbar ρ y.1) := by
          have hv := v.abs_apply_le_supSeminorm ⟨h.inverseBranch j x.1, hinv_S j x⟩
          rw [h.roofEnvelope_inverseBranch hRj_eq hρ0 j x.2, mul_add, Real.exp_add] at hv
          exact hv.trans ((mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_x (Real.exp_pos _).le)
            v.supSeminorm_nonneg).trans_eq (by ring))
        have hv_diff : |v ⟨h.inverseBranch j x.1, hinv_S j x⟩ -
            v ⟨h.inverseBranch j y.1, hinv_S j y⟩| ≤
            v.holSeminorm *
              (Real.exp (α * (Rj j : ℝ)) * Real.exp (α * roofEnvelope fbar Rbar ρ y.1)) *
              (β₁ ^ γ * dist x.1 y.1 ^ γ) := by
          have hl := v.abs_sub_le_holSeminorm ⟨h.inverseBranch j x.1, hinv_S j x⟩
            ⟨h.inverseBranch j y.1, hinv_S j y⟩
          have hVx_le : Real.exp (α * roofEnvelope fbar Rbar ρ (h.inverseBranch j x.1)) ≤
              Real.exp (α * roofEnvelope fbar Rbar ρ (h.inverseBranch j y.1)) := by
            rw [h.roofEnvelope_inverseBranch hRj_eq hρ0 j x.2,
              h.roofEnvelope_inverseBranch hRj_eq hρ0 j y.2]
            exact Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left
                (add_le_add le_rfl (mul_le_mul_of_nonneg_left hVxy hρ0.le)) hα0.le)
          rw [max_eq_right hVx_le, h.roofEnvelope_inverseBranch hRj_eq hρ0 j y.2,
            mul_add, Real.exp_add, h.dist_inverseBranch j x.1 y.1,
            Real.mul_rpow h.beta_pos.le dist_nonneg] at hl
          exact hl.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_ρ (Real.exp_pos _).le)
              v.holSeminorm_nonneg)
            (mul_nonneg (Real.rpow_nonneg h.beta_pos.le γ) (Real.rpow_nonneg dist_nonneg γ)))
        have hpart1 : |(h.normWeight j x.1 - h.normWeight j y.1) *
            v ⟨h.inverseBranch j x.1, hinv_S j x⟩| ≤
            (h.normWeightLip * v.supSeminorm *
              Real.exp (α * roofEnvelope fbar Rbar ρ y.1) * dist x.1 y.1 ^ γ) *
              (h.normWeight j y.1 * Real.exp (α * (Rj j : ℝ))) := by
          rw [abs_mul]
          exact (mul_le_mul hw_diff hv_x (abs_nonneg _)
            (mul_nonneg (mul_nonneg h.normWeightLip_nonneg (h.normWeight_pos j y.1).le)
              (Real.rpow_nonneg dist_nonneg γ))).trans_eq (by ring)
        have hpart2 : |h.normWeight j y.1 *
            (v ⟨h.inverseBranch j x.1, hinv_S j x⟩ -
              v ⟨h.inverseBranch j y.1, hinv_S j y⟩)| ≤
            (β₁ ^ γ * v.holSeminorm *
              Real.exp (α * roofEnvelope fbar Rbar ρ y.1) * dist x.1 y.1 ^ γ) *
              (h.normWeight j y.1 * Real.exp (α * (Rj j : ℝ))) := by
          rw [abs_mul, abs_of_pos (h.normWeight_pos j y.1)]
          exact (mul_le_mul_of_nonneg_left hv_diff (h.normWeight_pos j y.1).le).trans_eq (by ring)
        rw [hsplit]
        exact ((abs_add_le _ _).trans (add_le_add hpart1 hpart2)).trans_eq (by ring)
      calc |∑' j : J, _| ≤ ∑' j : J, |_| := abs_tsum_le_tsum_abs_aux ((hsum_v x).sub (hsum_v y))
        _ ≤ ∑' j : J, _ := ((hsum_v x).sub (hsum_v y)).abs.tsum_le_tsum hterm_sharp
              (((hM_α y.1).1).mul_left _)
        _ = ((β₁ ^ γ * v.holSeminorm + h.normWeightLip * v.supSeminorm) *
              Real.exp (α * roofEnvelope fbar Rbar ρ y.1) * dist x.1 y.1 ^ γ) *
              (∑' j : J, h.normWeight j y.1 * Real.exp (α * (Rj j : ℝ))) := tsum_mul_left
        _ ≤ ((β₁ ^ γ * v.holSeminorm + h.normWeightLip * v.supSeminorm) *
              Real.exp (α * roofEnvelope fbar Rbar ρ y.1) * dist x.1 y.1 ^ γ) * M_α :=
            mul_le_mul_of_nonneg_left (hM_α y.1).2
              (mul_nonneg (mul_nonneg
                (add_nonneg (mul_nonneg (Real.rpow_nonneg h.beta_pos.le γ) v.holSeminorm_nonneg)
                  (mul_nonneg h.normWeightLip_nonneg v.supSeminorm_nonneg))
                (Real.exp_pos _).le) (Real.rpow_nonneg dist_nonneg γ))
        _ = ((β₁ ^ γ * M_α) * v.holSeminorm + (h.normWeightLip * M_α) * v.supSeminorm) *
              Real.exp (α * roofEnvelope fbar Rbar ρ y.1) * dist x.1 y.1 ^ γ := by ring
  refine ⟨hsum_v, hsup_step, fun x y ↦ ?_⟩
  rcases le_total (roofEnvelope fbar Rbar ρ x.1) (roofEnvelope fbar Rbar ρ y.1) with hle | hle
  · rw [max_eq_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hα0.le))]
    exact hhol_ord hle
  · rw [abs_sub_comm, dist_comm,
      max_eq_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hα0.le))]
    exact hhol_ord hle

/-- Untwisted base Perron–Frobenius operator `L_0` as a bounded linear endomorphism of
`WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ`. -/
noncomputable def baseTransferCLM (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ M_α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hM_α1 : 1 ≤ M_α)
    (hM_α : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ≤ M_α) :
    WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ →L[ℝ]
      WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ := by
  have hinv_S : ∀ (j : J) (y : GoodRoofSet fbar Rbar ρ),
      h.inverseBranch j y.1 ∈ GoodRoofSet fbar Rbar ρ :=
    fun j y ↦ (h.inverseBranch_mem_goodRoofSet_iff hρ0 j y.1).mpr y.2
  have hraw := h.baseTransfer_raw_bounds hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α
  have hexp_le : ∀ y : GoodRoofSet fbar Rbar ρ,
      Real.exp (α * ρ * roofEnvelope fbar Rbar ρ y.1) ≤
        Real.exp (α * roofEnvelope fbar Rbar ρ y.1) :=
    fun y ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hα0.le hρ1.le)
        (roofEnvelope_nonneg fbar Rbar ρ y.1))
  let mkOp : WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ →
      WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ := fun v ↦
    ⟨fun y ↦ ∑' j : J, h.normWeight j y.1 * v ⟨h.inverseBranch j y.1, hinv_S j y⟩,
      ⟨M_α * v.supSeminorm, mul_nonneg (by positivity) v.supSeminorm_nonneg,
        (β₁ ^ γ * M_α) * v.holSeminorm + (h.normWeightLip * M_α) * v.supSeminorm,
        add_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg h.beta_pos.le γ) (by positivity))
          v.holSeminorm_nonneg)
          (mul_nonneg (mul_nonneg h.normWeightLip_nonneg (by positivity)) v.supSeminorm_nonneg),
        fun y ↦ ((hraw v).2.1 y).trans
          (mul_le_mul_of_nonneg_left (hexp_le y)
            (mul_nonneg (by positivity) v.supSeminorm_nonneg)),
        (hraw v).2.2⟩⟩
  refine LinearMap.mkContinuous
    { toFun := mkOp
      map_add' := fun u v ↦ WeightedHolder.ext fun y ↦ by
        change ∑' j : J, h.normWeight j y.1 * (u + v) ⟨h.inverseBranch j y.1, hinv_S j y⟩ =
          (∑' j : J, h.normWeight j y.1 * u ⟨h.inverseBranch j y.1, hinv_S j y⟩) +
            (∑' j : J, h.normWeight j y.1 * v ⟨h.inverseBranch j y.1, hinv_S j y⟩)
        rw [← ((hraw u).1 y).tsum_add ((hraw v).1 y)]
        exact tsum_congr fun j ↦ mul_add _ _ _
      map_smul' := fun c u ↦ WeightedHolder.ext fun y ↦ by
        change ∑' j : J, h.normWeight j y.1 * (c • u) ⟨h.inverseBranch j y.1, hinv_S j y⟩ =
          c * ∑' j : J, h.normWeight j y.1 * u ⟨h.inverseBranch j y.1, hinv_S j y⟩
        have hcongr : (fun j : J ↦ h.normWeight j y.1 *
            (c * u ⟨h.inverseBranch j y.1, hinv_S j y⟩)) =
            fun j : J ↦ c * (h.normWeight j y.1 * u ⟨h.inverseBranch j y.1, hinv_S j y⟩) :=
          funext fun _ ↦ by ring
        simpa only [WeightedHolder.smul_apply] using (congrArg tsum hcongr).trans tsum_mul_left }
    (M_α + h.normWeightLip * M_α + β₁ ^ γ * M_α)
    (fun v ↦ by
      have hA : (mkOp v).supSeminorm ≤ M_α * v.supSeminorm :=
        (mkOp v).supSeminorm_le_of_bound (mul_nonneg (by positivity) v.supSeminorm_nonneg)
          fun y ↦ ((hraw v).2.1 y).trans
            (mul_le_mul_of_nonneg_left (hexp_le y)
              (mul_nonneg (by positivity) v.supSeminorm_nonneg))
      have hB : (mkOp v).holSeminorm ≤
          (β₁ ^ γ * M_α) * v.holSeminorm + (h.normWeightLip * M_α) * v.supSeminorm :=
        (mkOp v).holSeminorm_le_of_bound
          (add_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg h.beta_pos.le γ) (by positivity))
            v.holSeminorm_nonneg)
            (mul_nonneg (mul_nonneg h.normWeightLip_nonneg (by positivity)) v.supSeminorm_nonneg))
          (hraw v).2.2
      change ‖mkOp v‖ ≤ (M_α + h.normWeightLip * M_α + β₁ ^ γ * M_α) * ‖v‖
      rw [WeightedHolder.norm_def, WeightedHolder.norm_def]
      have hm1 : 0 ≤ M_α * v.holSeminorm := mul_nonneg (by linarith) v.holSeminorm_nonneg
      have hm2 : 0 ≤ h.normWeightLip * M_α * v.holSeminorm :=
        mul_nonneg (mul_nonneg h.normWeightLip_nonneg (by linarith)) v.holSeminorm_nonneg
      have hm3 : 0 ≤ β₁ ^ γ * M_α * v.supSeminorm :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg h.beta_pos.le γ) (by linarith))
          v.supSeminorm_nonneg
      linarith)

lemma baseTransferCLM_apply (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ M_α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hM_α1 : 1 ≤ M_α)
    (hM_α : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ≤ M_α)
    (v : WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ)
    (y : GoodRoofSet fbar Rbar ρ) :
    h.baseTransferCLM hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α v y =
      ∑' j : J, h.normWeight j y.1 *
        v ⟨h.inverseBranch j y.1, (h.inverseBranch_mem_goodRoofSet_iff hρ0 j y.1).mpr y.2⟩ :=
  rfl

lemma baseTransferCLM_seminorm_step (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ M_α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hM_α1 : 1 ≤ M_α)
    (hM_α : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ≤ M_α)
    (v : WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ) :
    (∀ y : GoodRoofSet fbar Rbar ρ,
      |h.baseTransferCLM hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α v y| ≤
        M_α * v.supSeminorm * Real.exp (α * ρ * roofEnvelope fbar Rbar ρ y.1)) ∧
    (h.baseTransferCLM hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α v).holSeminorm ≤
      (β₁ ^ γ * M_α) * v.holSeminorm + (h.normWeightLip * M_α) * v.supSeminorm := by
  have hraw := h.baseTransfer_raw_bounds hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α v
  refine ⟨fun y ↦ by rw [h.baseTransferCLM_apply]; exact hraw.2.1 y,
    (h.baseTransferCLM hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α v).holSeminorm_le_of_bound
      (add_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg h.beta_pos.le γ) (by positivity))
        v.holSeminorm_nonneg)
        (mul_nonneg (mul_nonneg h.normWeightLip_nonneg (by positivity)) v.supSeminorm_nonneg))
      fun x y ↦ by rw [h.baseTransferCLM_apply, h.baseTransferCLM_apply]; exact hraw.2.2 x y⟩

lemma baseTransferCLM_one (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ M_α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hM_α1 : 1 ≤ M_α)
    (hM_α : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ≤ M_α) :
    let hV : ∀ x : GoodRoofSet fbar Rbar ρ, 0 ≤ α * roofEnvelope fbar Rbar ρ x.1 :=
      fun _ ↦ mul_nonneg hα0.le (roofEnvelope_nonneg _ _ _ _)
    h.baseTransferCLM hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α (WeightedHolder.one hV) =
      WeightedHolder.one hV := by
  intro hV
  ext y
  rw [h.baseTransferCLM_apply]
  simp only [WeightedHolder.one_apply, mul_one, h.tsum_normWeight]

lemma baseTransferCLM_nonneg (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ M_α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hM_α1 : 1 ≤ M_α)
    (hM_α : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ≤ M_α)
    {v : WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ}
    (hv0 : ∀ x, 0 ≤ v x) (y : GoodRoofSet fbar Rbar ρ) :
    0 ≤ h.baseTransferCLM hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α v y := by
  rw [h.baseTransferCLM_apply]
  exact tsum_nonneg fun j ↦ mul_nonneg (h.normWeight_pos j y.1).le (hv0 _)

lemma abs_baseTransferCLM_le (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ M_α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hM_α1 : 1 ≤ M_α)
    (hM_α : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ≤ M_α)
    (v : WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ)
    (y : GoodRoofSet fbar Rbar ρ) :
    |h.baseTransferCLM hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α v y| ≤
      h.baseTransferCLM hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α v.abs y := by
  rw [h.baseTransferCLM_apply, h.baseTransferCLM_apply]
  have hs := (h.baseTransfer_raw_bounds hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α v).1 y
  refine (abs_tsum_le_tsum_abs_aux hs).trans_eq (tsum_congr fun j ↦ ?_)
  rw [abs_mul, abs_of_pos (h.normWeight_pos j y.1), WeightedHolder.abs_apply]

/-- Koopman duality `∫ (L_0 v) * ψ dνbar = ∫ v * (ψ ∘ fbar) dνbar` for bounded measurable `ψ`. -/
lemma integral_baseTransferCLM_mul (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hInt : Integrable (fun y ↦ (Rbar y : ℝ)) νbar)
    {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ M_α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hM_α1 : 1 ≤ M_α)
    (hM_α : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ≤ M_α)
    (hInt_w : Integrable (fun x : Q ↦ Real.exp (α * roofEnvelope fbar Rbar ρ x)) νbar)
    (v : WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ)
    {ψ : Q → ℝ} (hψm : Measurable ψ) {Bψ : ℝ} (hBψ : ∀ y, |ψ y| ≤ Bψ) :
    ∫ y, (h.baseTransferCLM hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α v).extZero y * ψ y ∂νbar =
      ∫ x, v.extZero x * ψ (fbar x) ∂νbar := by
  let S := GoodRoofSet fbar Rbar ρ
  let V := roofEnvelope fbar Rbar ρ
  let L0 := h.baseTransferCLM hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α
  have hSm : MeasurableSet S := measurableSet_goodRoofSet h.measurable_f hRm ρ
  have hVm : Measurable V := measurable_roofEnvelope h.measurable_f hRm ρ
  have hSc : νbar Sᶜ = 0 :=
    measure_compl_goodRoofSet_eq_zero h.measurePreserving_inv hRm hInt hρ0 hρ1
  rcases h.nonempty_space with ⟨q₀⟩
  have hBψ0 : 0 ≤ Bψ := (abs_nonneg (ψ q₀)).trans (hBψ q₀)
  have hint_prod : ∀ (u : WeightedHolder S V α γ) {g : Q → ℝ},
      Measurable g → (∀ y, |g y| ≤ max Bψ 0) → Integrable (fun y ↦ u.extZero y * g y) νbar :=
    fun u {g} hgm hgb ↦ Integrable.mono'
      ((u.integrable_extZero hSm hVm hγ0 hInt_w).abs.mul_const (max Bψ 0))
      ((u.measurable_extZero hSm hVm hγ0).mul hgm).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hgb y) (abs_nonneg _))
  have hnonneg : ∀ {u : WeightedHolder S V α γ} {g : Q → ℝ},
      (∀ x, 0 ≤ u x) → Measurable g → (∀ y, 0 ≤ g y) → (∀ y, |g y| ≤ max Bψ 0) →
      ∫ y, (L0 u).extZero y * g y ∂νbar = ∫ x, u.extZero x * g (fbar x) ∂νbar :=
    fun {u} {g} hu0 hgm hg0 hgb ↦ by
      have hu_ext0 : ∀ x, 0 ≤ u.extZero x := fun x ↦ by
        by_cases hx : x ∈ S
        · rw [u.extZero_of_mem hx]; exact hu0 ⟨x, hx⟩
        · rw [u.extZero_of_notMem hx]
      have hLu_ext0 : ∀ y, 0 ≤ (L0 u).extZero y := fun y ↦ by
        by_cases hy : y ∈ S
        · rw [(L0 u).extZero_of_mem hy]
          exact h.baseTransferCLM_nonneg hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α hu0 ⟨y, hy⟩
        · rw [(L0 u).extZero_of_notMem hy]
      have hlin : ∫⁻ y, ENNReal.ofReal ((L0 u).extZero y * g y) ∂νbar =
          ∫⁻ x, ENNReal.ofReal (u.extZero x * g (fbar x)) ∂νbar := by
        have hpt : ∀ᵐ y ∂νbar, ENNReal.ofReal ((L0 u).extZero y * g y) =
            ∑' j : J, ENNReal.ofReal (h.normWeight j y) *
              ENNReal.ofReal (u.extZero (h.inverseBranch j y) *
                g (fbar (h.inverseBranch j y))) := by
          filter_upwards [ae_iff.mpr hSc] with y hy
          rw [ENNReal.ofReal_mul (hLu_ext0 y), (L0 u).extZero_of_mem hy]
          dsimp only [L0]
          rw [h.baseTransferCLM_apply]
          have hinv_S : ∀ j : J, h.inverseBranch j y ∈ S :=
            fun j ↦ (h.inverseBranch_mem_goodRoofSet_iff hρ0 j y).mpr hy
          have hs := (h.baseTransfer_raw_bounds hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α u).1 ⟨y, hy⟩
          rw [ENNReal.ofReal_tsum_of_nonneg
            (fun j ↦ mul_nonneg (h.normWeight_pos j y).le (hu0 _)) hs, ← ENNReal.tsum_mul_right]
          refine tsum_congr fun j ↦ ?_
          rw [ENNReal.ofReal_mul (h.normWeight_pos j y).le, mul_assoc,
            ← ENNReal.ofReal_mul (hu0 _), u.extZero_of_mem (hinv_S j), h.apply_inverseBranch]
        rw [lintegral_congr_ae hpt,
          lintegral_tsum (f := fun j y ↦ ENNReal.ofReal (h.normWeight j y) *
            ENNReal.ofReal (u.extZero (h.inverseBranch j y) * g (fbar (h.inverseBranch j y))))
            fun j ↦ ((ENNReal.measurable_ofReal.comp (h.measurable_normWeight j)).mul
              (ENNReal.measurable_ofReal.comp
                (((u.measurable_extZero hSm hVm hγ0).comp (h.measurable_inverseBranch j)).mul
                  (hgm.comp (h.measurable_f.comp (h.measurable_inverseBranch j)))))).aemeasurable]
        have hj_eq : ∀ j : J,
            ∫⁻ y, ENNReal.ofReal (h.normWeight j y) *
              ENNReal.ofReal (u.extZero (h.inverseBranch j y) *
                g (fbar (h.inverseBranch j y))) ∂νbar =
            ∫⁻ x in P j, ENNReal.ofReal (u.extZero x * g (fbar x)) ∂νbar := fun j ↦ by
          have hcov := h.setLIntegral_comp_inverseBranch_inv j MeasurableSet.univ
            (ENNReal.measurable_ofReal.comp
              ((u.measurable_extZero hSm hVm hγ0).mul
                (hgm.comp h.measurable_f : Measurable fun x ↦ g (fbar x))))
          simpa using hcov.symm
        simp_rw [hj_eq]
        rw [← lintegral_iUnion h.measurableSet_piece h.pairwise_disjoint, h.iUnion_piece,
          Measure.restrict_univ]
      have hofr1 := ofReal_integral_eq_lintegral_ofReal (hint_prod (L0 u) hgm hgb)
        (ae_of_all _ fun y ↦ mul_nonneg (hLu_ext0 y) (hg0 y))
      have hofr2 := ofReal_integral_eq_lintegral_ofReal
        (hint_prod u (g := fun x ↦ g (fbar x)) (hgm.comp h.measurable_f) fun x ↦ hgb (fbar x))
        (ae_of_all _ fun x ↦ mul_nonneg (hu_ext0 x) (hg0 (fbar x)))
      have hto := congrArg ENNReal.toReal (hofr1.trans (hlin.trans hofr2.symm))
      rwa [ENNReal.toReal_ofReal (integral_nonneg fun y ↦ mul_nonneg (hLu_ext0 y) (hg0 y)),
        ENNReal.toReal_ofReal (integral_nonneg fun x ↦ mul_nonneg (hu_ext0 x) (hg0 (fbar x)))]
        at hto
  let vp : WeightedHolder S V α γ := (1 / 2 : ℝ) • (v + v.abs)
  let vm : WeightedHolder S V α γ := (1 / 2 : ℝ) • (v.abs - v)
  have hvp0 : ∀ x, 0 ≤ vp x := fun x ↦ by
    dsimp only [vp, WeightedHolder.smul_apply, WeightedHolder.add_apply, WeightedHolder.abs_apply]
    linarith [neg_abs_le (v x)]
  have hvm0 : ∀ x, 0 ≤ vm x := fun x ↦ by
    dsimp only [vm, WeightedHolder.smul_apply, WeightedHolder.sub_apply, WeightedHolder.abs_apply]
    linarith [le_abs_self (v x)]
  let gp : Q → ℝ := fun y ↦ max (ψ y) 0
  let gm : Q → ℝ := fun y ↦ max (-ψ y) 0
  have hgp_m : Measurable gp := hψm.max measurable_const
  have hgm_m : Measurable gm := hψm.neg.max measurable_const
  have hgp_b : ∀ y, |gp y| ≤ max Bψ 0 := fun y ↦ by
    dsimp only [gp]; rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (le_trans (le_abs_self _) (hBψ y)) le_rfl
  have hgm_b : ∀ y, |gm y| ≤ max Bψ 0 := fun y ↦ by
    dsimp only [gm]; rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (le_trans (neg_le_abs _) (hBψ y)) le_rfl
  have hfor_u : ∀ {u : WeightedHolder S V α γ}, (∀ x, 0 ≤ u x) →
      ∫ y, (L0 u).extZero y * ψ y ∂νbar = ∫ x, u.extZero x * ψ (fbar x) ∂νbar := fun {u} hu0 ↦ by
    have hψ_split : ∀ y, ψ y = gp y - gm y := fun y ↦ by
      dsimp only [gp, gm]
      rcases le_total 0 (ψ y) with h0 | h0
      · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), sub_zero]
      · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), zero_sub, neg_neg]
    have hl : (fun y ↦ (L0 u).extZero y * ψ y) =
        fun y ↦ (L0 u).extZero y * gp y - (L0 u).extZero y * gm y :=
      funext fun y ↦ by rw [hψ_split y, mul_sub]
    have hr : (fun x ↦ u.extZero x * ψ (fbar x)) =
        fun x ↦ u.extZero x * gp (fbar x) - u.extZero x * gm (fbar x) :=
      funext fun x ↦ by rw [hψ_split (fbar x), mul_sub]
    rw [hl, hr, integral_sub (hint_prod (L0 u) hgp_m hgp_b) (hint_prod (L0 u) hgm_m hgm_b),
      integral_sub (hint_prod u (g := fun x ↦ gp (fbar x))
        (hgp_m.comp h.measurable_f) fun x ↦ hgp_b (fbar x))
        (hint_prod u (g := fun x ↦ gm (fbar x))
          (hgm_m.comp h.measurable_f) fun x ↦ hgm_b (fbar x)),
      hnonneg hu0 hgp_m (fun _ ↦ le_max_right _ _) hgp_b,
      hnonneg hu0 hgm_m (fun _ ↦ le_max_right _ _) hgm_b]
  have hv_split : v = vp - vm := WeightedHolder.ext fun x ↦ by
    dsimp only [vp, vm, WeightedHolder.sub_apply, WeightedHolder.smul_apply,
      WeightedHolder.add_apply, WeightedHolder.abs_apply]; ring
  have hext_sub : ∀ (a b : WeightedHolder S V α γ) (y : Q),
      (a - b).extZero y = a.extZero y - b.extZero y := fun a b y ↦ by
    by_cases hy : y ∈ S <;>
      simp [WeightedHolder.extZero_of_mem, WeightedHolder.extZero_of_notMem, hy]
  have hl2 : (fun y ↦ (L0 v).extZero y * ψ y) =
      fun y ↦ (L0 vp).extZero y * ψ y - (L0 vm).extZero y * ψ y :=
    funext fun y ↦ by rw [hv_split, map_sub, hext_sub, sub_mul]
  have hr2 : (fun x ↦ v.extZero x * ψ (fbar x)) =
      fun x ↦ vp.extZero x * ψ (fbar x) - vm.extZero x * ψ (fbar x) :=
    funext fun x ↦ by rw [hv_split, hext_sub, sub_mul]
  have hψ_b' : ∀ y, |ψ y| ≤ max Bψ 0 := fun y ↦ (hBψ y).trans (le_max_left _ _)
  rw [hl2, hr2, integral_sub (hint_prod (L0 vp) hψm hψ_b') (hint_prod (L0 vm) hψm hψ_b'),
    integral_sub (hint_prod vp (g := fun x ↦ ψ (fbar x))
      (hψm.comp h.measurable_f) fun x ↦ hψ_b' (fbar x))
      (hint_prod vm (g := fun x ↦ ψ (fbar x))
        (hψm.comp h.measurable_f) fun x ↦ hψ_b' (fbar x)),
    hfor_u hvp0, hfor_u hvm0]

/-- Iterated Koopman duality `∫ (L_0 ^ n v) * ψ dνbar = ∫ v * (ψ ∘ fbar^[n]) dνbar`. -/
lemma integral_baseTransferCLM_pow_mul (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hInt : Integrable (fun y ↦ (Rbar y : ℝ)) νbar)
    {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ M_α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hM_α1 : 1 ≤ M_α)
    (hM_α : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ≤ M_α)
    (hInt_w : Integrable (fun x : Q ↦ Real.exp (α * roofEnvelope fbar Rbar ρ x)) νbar)
    (n : ℕ) (v : WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ)
    {ψ : Q → ℝ} (hψm : Measurable ψ) {Bψ : ℝ} (hBψ : ∀ y, |ψ y| ≤ Bψ) :
    ∫ y, ((h.baseTransferCLM hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α ^ n) v).extZero y * ψ y ∂νbar =
      ∫ x, v.extZero x * ψ (fbar^[n] x) ∂νbar := by
  induction n generalizing ψ with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', clm_mul_apply,
      h.integral_baseTransferCLM_mul hRm hInt hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α hInt_w _
        hψm hBψ]
    simpa [Function.iterate_succ_apply'] using
      ih (ψ := fun x ↦ ψ (fbar x)) (hψm.comp h.measurable_f) (fun y ↦ hBψ (fbar y))

lemma intCLM_baseTransferCLM (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hInt : Integrable (fun y ↦ (Rbar y : ℝ)) νbar)
    {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ M_α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hM_α1 : 1 ≤ M_α)
    (hM_α : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ≤ M_α)
    (hInt_w : Integrable (fun x : Q ↦ Real.exp (α * roofEnvelope fbar Rbar ρ x)) νbar)
    (v : WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ) :
    let hSm := measurableSet_goodRoofSet h.measurable_f hRm ρ
    let hVm := measurable_roofEnvelope h.measurable_f hRm ρ
    WeightedHolder.intCLM hSm hVm hγ0 hInt_w
      (h.baseTransferCLM hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α v) =
      WeightedHolder.intCLM hSm hVm hγ0 hInt_w v := by
  intro hSm hVm
  rw [WeightedHolder.intCLM_apply, WeightedHolder.intCLM_apply]
  have h1 := h.integral_baseTransferCLM_mul hRm hInt hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α hInt_w v
    (ψ := fun _ ↦ (1 : ℝ)) measurable_const (Bψ := 1) (fun _ ↦ by norm_num)
  simpa only [mul_one] using h1

end IsFullBranchGibbsMarkov

end BaseTransfer

end Dynamics

end
