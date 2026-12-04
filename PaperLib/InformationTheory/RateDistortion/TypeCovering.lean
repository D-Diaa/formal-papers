module

public import PaperLib.InformationTheory.RateDistortion.Defs
public import PaperLib.Probability.LargeDeviations.Sanov

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Probability.Distributions.Multinomial.Sampling
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Operational Rate and Finite-Alphabet Discrete Type Covering Lemma

Yang–Zhang operational rate-distortion functions `eOperationalRate` (extended-real) and
`operationalRate` (real-valued), the variational infimum identity
$R(p, d, D) = \inf_q R_0(p, q, d, D)$, the Fannes-style modulus of continuity
`abs_negMulLog_sub_le` and monotonicity `negMulLog_add_id_mono` for `Real.negMulLog`, exact
`Sanov`-based type-class cardinality bounds, and the finite-alphabet Discrete Type Covering Lemma
(`exists_typeCovering_card_le` and `exists_typeCovering_of_feasible_lt`) under standard Lean axioms.

## Main declarations

- `InformationTheory.eOperationalRate`, `InformationTheory.eOperationalRate_def`,
  `InformationTheory.operationalRate`, `InformationTheory.operationalRate_def`,
  `InformationTheory.ofReal_rateDistortion_eq_iInf_eOperationalRate`,
  `InformationTheory.rateDistortion_eq_toReal_iInf_eOperationalRate`,
  `InformationTheory.rateDistortion_eq_iInf_operationalRate`.
- `InformationTheory.negMulLog_add_id_mono`, `InformationTheory.abs_negMulLog_sub_le`.
- `InformationTheory.exists_typeCovering_card_le`,
  `InformationTheory.exists_typeCovering_of_feasible_lt`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### Yang–Zhang operational rate-distortion function -/

section OperationalRate

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Extended-real Yang–Zhang operational rate function
$R_0(p, q, d, D) = \inf_{W \in \mathcal{W}(p, d, D)} \bigl(I_{\mathrm{nat}}(p, W) +
D_{\mathrm{KL}}(p W \Vert q)\bigr) \in [0, \infty]$
for source `p : PMF X`, reproduction distribution `q : PMF Y`, distortion `d : X → Y → ℝ`, and
distortion threshold `D : ℝ`. -/
def eOperationalRate (p : PMF X) (q : PMF Y) (d : X → Y → ℝ) (D : ℝ) : ℝ≥0∞ :=
  let _ : MeasurableSpace Y := ⊤
  sInf {r : ℝ≥0∞ | ∃ W ∈ rdFeasibleChannels p d D,
    r = ENNReal.ofReal (channelMutualInfoNat p W) +
      klDiv (channelOutputPMF p W).toMeasure q.toMeasure}

/-- Definitional unfolding of `eOperationalRate`. -/
lemma eOperationalRate_def (p : PMF X) (q : PMF Y) (d : X → Y → ℝ) (D : ℝ) :
    eOperationalRate p q d D =
      let _ : MeasurableSpace Y := ⊤
      sInf {r : ℝ≥0∞ | ∃ W ∈ rdFeasibleChannels p d D,
        r = ENNReal.ofReal (channelMutualInfoNat p W) +
          klDiv (channelOutputPMF p W).toMeasure q.toMeasure} := (rfl)

/-- Real-valued Yang–Zhang operational rate `(eOperationalRate p q d D).toReal`. -/
def operationalRate (p : PMF X) (q : PMF Y) (d : X → Y → ℝ) (D : ℝ) : ℝ :=
  (eOperationalRate p q d D).toReal

/-- Definitional unfolding of `operationalRate`. -/
lemma operationalRate_def (p : PMF X) (q : PMF Y) (d : X → Y → ℝ) (D : ℝ) :
    operationalRate p q d D = (eOperationalRate p q d D).toReal := (rfl)

private lemma eOperationalRate_le_of_mem_rdFeasibleChannels (p : PMF X) (q : PMF Y)
    (d : X → Y → ℝ) {D : ℝ} {W : DiscreteChannel X Y} (hW : W ∈ rdFeasibleChannels p d D) :
    eOperationalRate p q d D ≤ ENNReal.ofReal (channelMutualInfoNat p W) +
      @klDiv Y ⊤ (@PMF.toMeasure Y ⊤ (channelOutputPMF p W)) (@PMF.toMeasure Y ⊤ q) := by
  rw [eOperationalRate_def]
  exact sInf_le ⟨W, hW, rfl⟩

private lemma ofReal_rateDistortion_le_eOperationalRate (p : PMF X) (q : PMF Y)
    (d : X → Y → ℝ) (D : ℝ) :
    ENNReal.ofReal (rateDistortion p d D) ≤ eOperationalRate p q d D := by
  rw [eOperationalRate_def]
  refine le_sInf ?_
  rintro r ⟨W, hW, rfl⟩
  exact (ENNReal.ofReal_le_ofReal (rateDistortion_le_of_mem_rdFeasibleChannels hW)).trans
    le_self_add

/-- Extended-real variational identity relating `rateDistortion` and `eOperationalRate`:
when `rdFeasibleChannels p d D` is nonempty,
`ENNReal.ofReal (rateDistortion p d D) = ⨅ q : PMF Y, eOperationalRate p q d D`. -/
theorem ofReal_rateDistortion_eq_iInf_eOperationalRate (p : PMF X) (d : X → Y → ℝ) {D : ℝ}
    (hne : (rdFeasibleChannels p d D).Nonempty) :
    ENNReal.ofReal (rateDistortion p d D) = ⨅ q : PMF Y, eOperationalRate p q d D := by
  refine le_antisymm
    (le_iInf fun q ↦ ofReal_rateDistortion_le_eOperationalRate p q d D) ?_
  have hle_chan : ∀ W ∈ rdFeasibleChannels p d D,
      (⨅ q : PMF Y, eOperationalRate p q d D) ≤ ENNReal.ofReal (channelMutualInfoNat p W) := by
    intro W hW
    refine (iInf_le _ (channelOutputPMF p W)).trans ?_
    have hle := eOperationalRate_le_of_mem_rdFeasibleChannels p (channelOutputPMF p W) d hW
    rwa [@klDiv_self Y ⊤ (@PMF.toMeasure Y ⊤ (channelOutputPMF p W)), add_zero] at hle
  have ⟨W₀, hW₀⟩ := hne
  have hlt : (⨅ q : PMF Y, eOperationalRate p q d D) < ⊤ :=
    (hle_chan W₀ hW₀).trans_lt ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_toReal hlt.ne]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [rateDistortion_def]
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨W, hW, rfl⟩
  have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle_chan W hW)
  rwa [ENNReal.toReal_ofReal (channelMutualInfoNat_nonneg p W)] at hmono

/-- Real-valued bridge `rateDistortion p d D = (⨅ q : PMF Y, eOperationalRate p q d D).toReal`
whenever `rdFeasibleChannels p d D` is nonempty. -/
theorem rateDistortion_eq_toReal_iInf_eOperationalRate (p : PMF X) (d : X → Y → ℝ) {D : ℝ}
    (hne : (rdFeasibleChannels p d D).Nonempty) :
    rateDistortion p d D = (⨅ q : PMF Y, eOperationalRate p q d D).toReal := by
  rw [← ofReal_rateDistortion_eq_iInf_eOperationalRate p d hne,
    ENNReal.toReal_ofReal (rateDistortion_nonneg hne)]

/-- Variational identity `rateDistortion p d D = ⨅ q, operationalRate p q.1 d D` over all
reproduction `q : PMF Y` with finite operational rate (`eOperationalRate p q d D ≠ ⊤`),
whenever `rdFeasibleChannels p d D` is nonempty. -/
theorem rateDistortion_eq_iInf_operationalRate (p : PMF X) (d : X → Y → ℝ) {D : ℝ}
    (hne : (rdFeasibleChannels p d D).Nonempty) :
    rateDistortion p d D =
      ⨅ q : {q : PMF Y // eOperationalRate p q d D ≠ ⊤}, operationalRate p q.1 d D := by
  have ⟨W₀, hW₀⟩ := hne
  have hfin_W : ∀ W ∈ rdFeasibleChannels p d D,
      eOperationalRate p (channelOutputPMF p W) d D ≠ ⊤ := fun W hW ↦ by
    have hle := eOperationalRate_le_of_mem_rdFeasibleChannels p (channelOutputPMF p W) d hW
    rw [@klDiv_self Y ⊤ (@PMF.toMeasure Y ⊤ (channelOutputPMF p W)), add_zero] at hle
    exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
  let q₀ : {q : PMF Y // eOperationalRate p q d D ≠ ⊤} := ⟨channelOutputPMF p W₀, hfin_W W₀ hW₀⟩
  have hne_sub : Nonempty {q : PMF Y // eOperationalRate p q d D ≠ ⊤} := ⟨q₀⟩
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun q ↦ ?_
    rw [operationalRate_def]
    have hle := ENNReal.toReal_mono q.2 (ofReal_rateDistortion_le_eOperationalRate p q.1 d D)
    rwa [ENNReal.toReal_ofReal (rateDistortion_nonneg hne)] at hle
  · have hbdd : BddBelow (Set.range fun q : {q : PMF Y // eOperationalRate p q d D ≠ ⊤} ↦
        operationalRate p q.1 d D) :=
      ⟨0, by rintro _ ⟨q, rfl⟩; dsimp only; rw [operationalRate_def]; exact ENNReal.toReal_nonneg⟩
    rw [rateDistortion_def]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨W, hW, rfl⟩
    let qW : {q : PMF Y // eOperationalRate p q d D ≠ ⊤} := ⟨channelOutputPMF p W, hfin_W W hW⟩
    refine (ciInf_le hbdd qW).trans ?_
    rw [operationalRate_def]
    have hle := eOperationalRate_le_of_mem_rdFeasibleChannels p qW.1 d hW
    rw [@klDiv_self Y ⊤ (@PMF.toMeasure Y ⊤ (channelOutputPMF p W)), add_zero] at hle
    have hle' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (channelMutualInfoNat_nonneg p W)] at hle'

end OperationalRate

/-! ### Continuity and monotonicity of `Real.negMulLog` -/

section NegMulLogContinuity

/-- On `[0, 1]`, the function `t ↦ Real.negMulLog t + t` is monotone increasing. -/
theorem negMulLog_add_id_mono :
    MonotoneOn (fun t : ℝ ↦ Real.negMulLog t + t) (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) ?_ ?_
  · rw [interior_Icc]
    intro x hx
    exact ((Real.hasDerivAt_negMulLog hx.1.ne').add (hasDerivAt_id x)).differentiableAt
      |>.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    have hderiv : HasDerivAt (fun t : ℝ ↦ Real.negMulLog t + t) (-Real.log x) x :=
      (((Real.hasDerivAt_negMulLog hx.1.ne').add (hasDerivAt_id x)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    rw [hderiv.deriv]
    exact neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le)

/-- Fannes-style uniform modulus of continuity for `Real.negMulLog` on `[0, 1]`:
`|Real.negMulLog a - Real.negMulLog b| ≤ Real.negMulLog |a - b| + |a - b|`. -/
private theorem abs_negMulLog_sub_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |Real.negMulLog a - Real.negMulLog b| ≤ Real.negMulLog |a - b| + |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (Real.negMulLog a), abs_sub_comm a b]
    exact this hb0 hb1 ha0 ha1 (le_of_not_ge hab)
  set h : ℝ := b - a
  have hh0 : 0 ≤ h := sub_nonneg.mpr hab
  have hh1 : h ≤ 1 := by linarith
  have habs : |a - b| = h := by rw [abs_sub_comm, abs_of_nonneg hh0]
  rw [habs]
  have hlower : Real.negMulLog a - Real.negMulLog b ≤ h := by
    have hmono := negMulLog_add_id_mono ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ hab
    dsimp only at hmono
    linarith
  have hupper : Real.negMulLog b - Real.negMulLog a ≤ Real.negMulLog h := by
    rcases eq_or_lt_of_le hb0 with rfl | hb_pos
    · have ha_eq : a = 0 := le_antisymm hab ha0
      subst ha_eq
      simp [h]
    · have h1 : (a / b) * Real.negMulLog b ≤ Real.negMulLog a := by
        have hconc := @Real.concaveOn_negMulLog.2 0 (Set.mem_Ici.mpr le_rfl)
          b (Set.mem_Ici.mpr hb0) (1 - a / b) (a / b)
          (sub_nonneg.mpr ((div_le_one hb_pos).mpr hab)) (div_nonneg ha0 hb0) (by ring)
        have harg : (1 - a / b) • (0 : ℝ) + (a / b) • b = a := by
          simp only [smul_eq_mul, mul_zero, zero_add]
          exact div_mul_cancel₀ a hb_pos.ne'
        rw [harg, smul_eq_mul, smul_eq_mul, Real.negMulLog_zero, mul_zero, zero_add] at hconc
        exact hconc
      have h2 : (h / b) * Real.negMulLog b ≤ Real.negMulLog h := by
        have hconc := @Real.concaveOn_negMulLog.2 0 (Set.mem_Ici.mpr le_rfl)
          b (Set.mem_Ici.mpr hb0) (1 - h / b) (h / b)
          (sub_nonneg.mpr ((div_le_one hb_pos).mpr (by dsimp [h]; linarith)))
          (div_nonneg hh0 hb0) (by ring)
        have harg : (1 - h / b) • (0 : ℝ) + (h / b) • b = h := by
          simp only [smul_eq_mul, mul_zero, zero_add]
          exact div_mul_cancel₀ h hb_pos.ne'
        rw [harg, smul_eq_mul, smul_eq_mul, Real.negMulLog_zero, mul_zero, zero_add] at hconc
        exact hconc
      have hsum : a / b + h / b = 1 := by dsimp [h]; field_simp [hb_pos.ne']; ring
      have hadd := add_le_add h1 h2
      rw [← add_mul, hsum, one_mul] at hadd
      linarith
  exact abs_sub_le_iff.mpr ⟨by linarith [Real.negMulLog_nonneg hh0 hh1], by linarith⟩

private lemma negMulLog_sub_le_of_abs_sub_le {a b δ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hδ1 : δ ≤ 1) (hab : |a - b| ≤ δ) :
    Real.negMulLog a - Real.negMulLog b ≤ Real.negMulLog δ + δ := by
  have habs := abs_negMulLog_sub_le ha0 ha1 hb0 hb1
  have hmono := negMulLog_add_id_mono ⟨abs_nonneg _, hab.trans hδ1⟩
    ⟨(abs_nonneg _).trans hab, hδ1⟩ hab
  exact ((le_abs_self _).trans habs).trans hmono

end NegMulLogContinuity

/-! ### Quantization, Sanov type-class counting, and greedy bipartite covering -/

section CoveringHelpers

private lemma pmf_toReal_le_one {α : Type*} [Finite α] (ν : PMF α) (a : α) :
    (ν a).toReal ≤ 1 := by
  cases nonempty_fintype α
  rw [← ν.sum_toReal_eq_one]
  exact Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ a)

private lemma empiricalMeasureOfFintype_singleton_apply {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] {m : ℕ} (x : Fin (m + 1) → α) (a : α) :
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) {a} =
      ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ *
        ((Finset.univ.filter fun i : Fin (m + 1) ↦ x i = a).card : ℝ≥0∞) := by
  rw [TauCeti.Probability.empiricalMeasureOfFintype_apply (measurableSet_singleton a),
    Fintype.card_fin]
  congr 1; rw [Finset.card_filter]; push_cast
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : x i = a <;> simp [h]

private lemma pi_singleton_of_empirical_eq {Y : Type*} [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (q : PMF Y) {m : ℕ} {z : Fin (m + 1) → Y}
    (hz : TauCeti.Probability.empiricalMeasureOfFintype z =
      q.toMeasure.toProbabilityMeasure) :
    Measure.pi (fun _ : Fin (m + 1) ↦ (q.toMeasure.toProbabilityMeasure : Measure Y)) {z} =
      ENNReal.ofReal (Real.exp (-((m + 1 : ℝ) * pmfShannonEntropyReal q))) := by
  let ρ : ProbabilityMeasure Y := q.toMeasure.toProbabilityMeasure
  have hH_eq : TauCeti.Probability.finiteShannonEntropy ρ = pmfShannonEntropyReal q := by
    rw [TauCeti.Probability.finiteShannonEntropy_def, pmfShannonEntropyReal_def]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Measure.real, show (ρ : Measure Y) {b} = q b from
      q.toMeasure_apply_singleton b (measurableSet_singleton b)]
  have hac : (TauCeti.Probability.empiricalMeasureOfFintype z : Measure Y) ≪ (ρ : Measure Y) := by
    rw [hz]
  have hpi := (TauCeti.Probability.pi_singleton_eq_exp_neg_mul_entropy_add_sanovRate ρ hac).2
  rw [hz, TauCeti.Probability.sanovRate_self, EReal.coe_ennreal_zero, add_zero, hH_eq,
    ← EReal.coe_neg, ← EReal.coe_mul, EReal.exp_coe] at hpi
  rwa [show -((m + 1 : ℝ) * pmfShannonEntropyReal q) =
      -(m + 1 : ℝ) * pmfShannonEntropyReal q by ring]

private lemma exists_count_quantization_nat {Y : Type*} [Fintype Y] (ν : PMF Y) (m : ℕ) :
    ∃ k : Y → ℕ, (∑ b : Y, k b = m) ∧ (∀ b, ν b = 0 → k b = 0) ∧
      ∀ b, |(k b : ℝ) - (m : ℝ) * (ν b).toReal| ≤ 1 := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact ⟨fun _ ↦ 0, by simp, fun _ _ ↦ rfl, fun _ ↦ by simp⟩
  let q : Y → ℝ := fun b ↦ (m : ℝ) * (ν b).toReal
  have hq_nn : ∀ b, 0 ≤ q b := fun _ ↦ mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hq_sum : ∑ b : Y, q b = m := by
    simp only [q, ← Finset.mul_sum, ν.sum_toReal_eq_one]; ring
  let k0 : Y → ℕ := fun b ↦ ⌊q b⌋₊
  have hk0_le : ∀ b, (k0 b : ℝ) ≤ q b := fun b ↦ Nat.floor_le (hq_nn b)
  have hq_lt : ∀ b, q b < (k0 b : ℝ) + 1 := fun b ↦ Nat.lt_floor_add_one (q b)
  have hk0_sum_le : ∑ b : Y, k0 b ≤ m := by
    exact_mod_cast (by rw [Nat.cast_sum, ← hq_sum]; exact Finset.sum_le_sum fun b _ ↦ hk0_le b :
      ((∑ b : Y, k0 b : ℕ) : ℝ) ≤ m)
  let r : ℕ := m - ∑ b : Y, k0 b
  let F : Finset Y := Finset.univ.filter fun b ↦ (k0 b : ℝ) < q b
  have hr_le : r ≤ F.card := by
    have hr_real : (r : ℝ) = ∑ b ∈ F, (q b - (k0 b : ℝ)) := by
      rw [Nat.cast_sub hk0_sum_le, Nat.cast_sum, ← hq_sum, ← Finset.sum_sub_distrib]
      refine (Finset.sum_subset (Finset.subset_univ F) fun b _ hbF ↦ ?_).symm
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hbF
      linarith [hk0_le b]
    rcases F.eq_empty_or_nonempty with hF | hF
    · have hr0 : r = 0 := by exact_mod_cast (by simp [hr_real, hF] : (r : ℝ) = 0)
      omega
    · have hlt_card : (r : ℝ) < F.card :=
        hr_real.trans_lt <| (Finset.sum_lt_sum_of_nonempty hF fun b _ ↦
          show q b - (k0 b : ℝ) < 1 by linarith [hq_lt b]).trans_eq (by simp)
      exact (Nat.cast_lt.mp hlt_card).le
  obtain ⟨R, hRF, hRcard⟩ := Finset.exists_subset_card_eq hr_le
  refine ⟨fun b ↦ k0 b + if b ∈ R then 1 else 0, ?_, ?_, fun b ↦ ?_⟩
  · rw [Finset.sum_add_distrib, show (∑ b : Y, if b ∈ R then 1 else 0) = R.card by simp, hRcard]
    omega
  · intro b hb0
    have hqb : q b = 0 := by simp [q, hb0]
    have hk0b : k0 b = 0 := by simp [k0, hqb]
    simp [hk0b, show b ∉ R from fun h ↦ by have hbF := hRF h; simp [F, hk0b, hqb] at hbF]
  · by_cases hbR : b ∈ R <;> simp only [hbR, ↓reduceIte, Nat.cast_add, Nat.cast_one, add_zero]
    · exact abs_le.mpr ⟨by linarith [hq_lt b], by linarith [(Finset.mem_filter.mp (hRF hbR)).2]⟩
    · exact abs_le.mpr ⟨by linarith [hq_lt b], by linarith [hk0_le b]⟩

private lemma card_filter_counts_eq_multinomial {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (u : ι → ℕ) (hu : ∑ a : ι, u a = Fintype.card κ) :
    (Finset.univ.filter fun f : κ → ι ↦
      ∀ a : ι, (Finset.univ.filter fun j : κ ↦ f j = a).card = u a).card =
      Nat.multinomial Finset.univ u := by
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  have hm : (Fintype.card ι : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let p : Convexity.StdSimplex ℝ≥0 ι :=
    { weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (Fintype.card ι : ℝ≥0)⁻¹
      nonneg := fun _ ↦ bot_le
      total := by rw [Finsupp.sum_fintype _ _ (by simp)]; simp [hm] }
  let S : Finset (κ → ι) :=
    Finset.univ.filter fun f : κ → ι ↦
      ∀ a : ι, (Finset.univ.filter fun j : κ ↦ f j = a).card = u a
  let μκ : Measure (κ → ι) := Measure.pi fun _ : κ ↦ TauCeti.Probability.categoricalMeasure p
  have happ :=
    congrArg (fun μ ↦ μ {u})
      (TauCeti.Probability.map_card_filter_pi_categoricalMeasure (J := κ) p)
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton u),
    show ((fun (f : κ → ι) a ↦ (Finset.univ.filter fun j ↦ f j = a).card) ⁻¹' {u}) =
      (S : Set (κ → ι)) by ext f; simp [S, funext_iff]] at happ
  have hsing : ∀ f : κ → ι, μκ {f} = ((Fintype.card ι : ℝ≥0∞)⁻¹) ^ Fintype.card κ := fun f ↦ by
    rw [Measure.pi_singleton]
    have hfac : ∀ j : κ, TauCeti.Probability.categoricalMeasure p {f j} =
        (Fintype.card ι : ℝ≥0∞)⁻¹ := fun j ↦ by
      rw [TauCeti.Probability.categoricalMeasure_singleton]; simp [p]
    rw [Finset.prod_congr rfl fun j _ ↦ hfac j, Finset.prod_const, Finset.card_univ]
  have hlhs : μκ (S : Set (κ → ι)) =
      (S.card : ℝ≥0∞) * (((Fintype.card ι : ℝ≥0∞)⁻¹) ^ Fintype.card κ) := by
    rw [← sum_measure_singleton]; simp_rw [hsing]; rw [Finset.sum_const, nsmul_eq_mul]
  have hrhs : TauCeti.Probability.multinomialMeasure (Fintype.card κ) p {u} =
      (Nat.multinomial Finset.univ u : ℝ≥0∞) *
        (((Fintype.card ι : ℝ≥0∞)⁻¹) ^ Fintype.card κ) := by
    rw [TauCeti.Probability.multinomialMeasure_singleton, ite_eq_left_iff.mpr fun h ↦ absurd hu h,
      TauCeti.Probability.multinomialWeight_def]
    congr 1
    simp_rw [show ∀ a : ι, (p.weights a : ℝ≥0∞) = (Fintype.card ι : ℝ≥0∞)⁻¹ from
      fun _ ↦ by simp [p]]
    rw [Finset.prod_pow_eq_pow_sum, hu]
  rw [hlhs, hrhs] at happ
  have hpow_ne0 : ((Fintype.card ι : ℝ≥0∞)⁻¹) ^ Fintype.card κ ≠ 0 :=
    pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  have hpow_top : ((Fintype.card ι : ℝ≥0∞)⁻¹) ^ Fintype.card κ ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))
  exact_mod_cast (ENNReal.mul_left_inj hpow_ne0 hpow_top).mp happ

private lemma multinomial_ge_inv_pow_mul_exp {Y : Type*} [Fintype Y] [Nonempty Y]
    {k : Y → ℕ} {m n : ℕ} (hk : ∑ b : Y, k b = m) (hmn : m ≤ n + 1) (W : PMF Y)
    (hW : m ≠ 0 → ∀ b, (W b).toReal = (k b : ℝ) / (m : ℝ)) :
    ((n + 2 : ℝ) ^ Fintype.card Y)⁻¹ * Real.exp ((m : ℝ) * pmfShannonEntropyReal W) ≤
      (Nat.multinomial Finset.univ k : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hk0 : ∀ b, k b = 0 := fun b ↦
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ b)).trans_eq hk)
    rw [show Nat.multinomial Finset.univ k = 1 by simp [Nat.multinomial, hk0],
      Nat.cast_one, Nat.cast_zero, zero_mul, Real.exp_zero, mul_one]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : (1 : ℝ) ≤ n + 2))
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    let _ : MeasurableSpace Y := ⊤
    have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
    let ρ : ProbabilityMeasure Y := W.toMeasure.toProbabilityMeasure
    have hρ_sing : ∀ b : Y, (ρ : Measure Y) {b} = W b := fun b ↦
      W.toMeasure_apply_singleton b (measurableSet_singleton b)
    have hS_pos : 0 < (Finset.univ.filter fun f : Fin (m' + 1) → Y ↦
        ∀ b : Y, (Finset.univ.filter fun j : Fin (m' + 1) ↦ f j = b).card = k b).card := by
      rw [card_filter_counts_eq_multinomial k (by simpa using hk)]
      exact Nat.multinomial_pos Finset.univ k
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hS_pos
    have hz₀_counts := (Finset.mem_filter.mp hz₀).2
    have hρ_emp : TauCeti.Probability.empiricalMeasureOfFintype z₀ = ρ := by
      refine ProbabilityMeasure.toMeasure_injective (Measure.ext_of_singleton fun b ↦ ?_)
      rw [hρ_sing, empiricalMeasureOfFintype_singleton_apply, hz₀_counts b,
        ← ENNReal.ofReal_toReal (W.apply_ne_top b), hW hm_pos.ne' b, div_eq_inv_mul,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    have hρ_mem : ρ ∈ TauCeti.Probability.empiricalTypes Y m' := ⟨z₀, hρ_emp⟩
    have hlow := TauCeti.Probability.inv_pow_mul_exp_neg_mul_sanovRate_le_pi_typeClass ρ hρ_mem
    simp only [TauCeti.Probability.sanovRate_self, EReal.coe_ennreal_zero, mul_zero,
      EReal.exp_zero, mul_one] at hlow
    let S : Finset (Fin (m' + 1) → Y) := Finset.univ.filter fun f : Fin (m' + 1) → Y ↦
      ∀ b : Y, (Finset.univ.filter fun j : Fin (m' + 1) ↦ f j = b).card = k b
    have hT_eq : TauCeti.Probability.typeClass m' ρ = (S : Set (Fin (m' + 1) → Y)) := by
      ext f
      rw [TauCeti.Probability.mem_typeClass_iff, Finset.mem_coe, Finset.mem_filter]
      refine ⟨fun hf ↦ ⟨Finset.mem_univ f, fun b ↦ ?_⟩, fun hf ↦ ?_⟩
      · have hmeas : (TauCeti.Probability.empiricalMeasureOfFintype f : Measure Y) {b} =
            (ρ : Measure Y) {b} := by rw [hf]
        rw [← hρ_emp, empiricalMeasureOfFintype_singleton_apply,
          empiricalMeasureOfFintype_singleton_apply] at hmeas
        have hinj := (ENNReal.mul_right_inj
          (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (m' + 1)))
          (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m')))).mp hmeas
        exact (by exact_mod_cast hinj : _ = _).trans (hz₀_counts b)
      · refine ProbabilityMeasure.toMeasure_injective (Measure.ext_of_singleton fun b ↦ ?_)
        rw [← hρ_emp, empiricalMeasureOfFintype_singleton_apply,
          empiricalMeasureOfFintype_singleton_apply, hf.2 b, hz₀_counts b]
    have hpi_T : Measure.pi (fun _ : Fin (m' + 1) ↦ (ρ : Measure Y))
        (TauCeti.Probability.typeClass m' ρ) =
        (Nat.multinomial Finset.univ k : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-((m' + 1 : ℝ) * pmfShannonEntropyReal W))) := by
      rw [hT_eq, ← sum_measure_singleton]
      have hsing : ∀ z ∈ S, Measure.pi (fun _ : Fin (m' + 1) ↦ (ρ : Measure Y)) {z} =
          ENNReal.ofReal (Real.exp (-((m' + 1 : ℝ) * pmfShannonEntropyReal W))) := fun z hz ↦
        pi_singleton_of_empirical_eq W (TauCeti.Probability.mem_typeClass_iff.mp
          (hT_eq ▸ Finset.mem_coe.mpr hz))
      rw [Finset.sum_congr rfl hsing, Finset.sum_const, nsmul_eq_mul,
        card_filter_counts_eq_multinomial k (by simpa using hk)]
    rw [hpi_T] at hlow
    have hlow_real := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) hlow
    have hpow_eq : ((((m' : ℝ≥0∞) + 2) ^ Fintype.card Y)⁻¹).toReal =
        ((m' + 2 : ℝ) ^ Fintype.card Y)⁻¹ := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_pow]; congr 2
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, hpow_eq] at hlow_real
    have hpow_mono : ((n + 2 : ℝ) ^ Fintype.card Y)⁻¹ ≤ ((m' + 2 : ℝ) ^ Fintype.card Y)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast (by omega : m' + 2 ≤ n + 2)) _)
    have hfinal := mul_le_mul_of_nonneg_right (hpow_mono.trans hlow_real)
      (Real.exp_pos ((m' + 1 : ℝ) * pmfShannonEntropyReal W)).le
    have hexp_cancel : Real.exp (-((m' + 1 : ℝ) * pmfShannonEntropyReal W)) *
        Real.exp ((m' + 1 : ℝ) * pmfShannonEntropyReal W) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [mul_assoc, hexp_cancel, mul_one] at hfinal
    rw [Nat.cast_succ]; exact hfinal

private lemma card_typeClass_le_exp {Y : Type*} [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (q : PMF Y) (n : ℕ) :
    ((TauCeti.Probability.typeClass n q.toMeasure.toProbabilityMeasure).ncard : ℝ) ≤
      Real.exp ((n + 1 : ℝ) * pmfShannonEntropyReal q) := by
  classical
  let ρ : ProbabilityMeasure Y := q.toMeasure.toProbabilityMeasure
  let B : Finset (Fin (n + 1) → Y) :=
    Finset.univ.filter fun y ↦ y ∈ TauCeti.Probability.typeClass n ρ
  have hB_ncard : (TauCeti.Probability.typeClass n ρ).ncard = B.card := by
    rw [← Set.ncard_coe_finset B]; congr 1; ext y; simp [B]
  have hsing : ∀ y ∈ B,
      Measure.pi (fun _ : Fin (n + 1) ↦ (ρ : Measure Y)) {y} =
        ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * pmfShannonEntropyReal q))) := fun y hy ↦
    pi_singleton_of_empirical_eq q
      (TauCeti.Probability.mem_typeClass_iff.mp (Finset.mem_filter.mp hy).2)
  have hprob : (B.card : ℝ≥0∞) *
      ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * pmfShannonEntropyReal q))) ≤ 1 := by
    calc (B.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * pmfShannonEntropyReal q)))
        = ∑ y ∈ B, Measure.pi (fun _ : Fin (n + 1) ↦ (ρ : Measure Y)) {y} := by
            rw [Finset.sum_congr rfl hsing, Finset.sum_const, nsmul_eq_mul]
      _ = Measure.pi (fun _ : Fin (n + 1) ↦ (ρ : Measure Y)) (B : Set (Fin (n + 1) → Y)) := by
            rw [sum_measure_singleton]
      _ ≤ 1 := prob_le_one
  have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hprob
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_one] at hreal
  have hmul := mul_le_mul_of_nonneg_right hreal
    (Real.exp_pos ((n + 1 : ℝ) * pmfShannonEntropyReal q)).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul
  rw [hB_ncard]
  exact hmul

private lemma greedy_bipartite_covering {α β : Type*} (A : Finset α) (B : Finset β)
    (R : α → β → Prop) [DecidableRel R] {K : ℕ} (hK : 0 < K)
    (hdeg : ∀ x ∈ A, K ≤ (B.filter (R x)).card) :
    ∃ C ⊆ B, (∀ x ∈ A, ∃ y ∈ C, R x y) ∧
      (C.card : ℝ) ≤ (Real.log (A.card : ℝ) + 1) * (B.card : ℝ) / (K : ℝ) := by
  classical
  have hind : ∀ (m : ℕ) (U : Finset α), U.card = m → U ⊆ A →
      ∃ C ⊆ B, (∀ x ∈ U, ∃ y ∈ C, R x y) ∧
        (C.card : ℝ) ≤ (Real.log (U.card : ℝ) + 1) * (B.card : ℝ) / (K : ℝ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro U hmU hUA
      rcases U.eq_empty_or_nonempty with rfl | hUne
      · refine ⟨∅, Finset.empty_subset B, fun _ hx ↦ by simp at hx, ?_⟩
        simp only [Finset.card_empty, Nat.cast_zero, Real.log_zero, zero_add, one_mul]; positivity
      · have ⟨x₀, hx₀⟩ := hUne
        have hKB : K ≤ B.card :=
          (hdeg x₀ (hUA hx₀)).trans (Finset.card_le_card (Finset.filter_subset _ _))
        have hBne : B.Nonempty := Finset.card_pos.mp (hK.trans_le hKB)
        have hsum_dc :
            ∑ y ∈ B, (U.filter fun x ↦ R x y).card = ∑ x ∈ U, (B.filter fun y ↦ R x y).card := by
          simp_rw [Finset.card_filter]; exact Finset.sum_comm
        have hsum_ge : U.card * K ≤ ∑ y ∈ B, (U.filter fun x ↦ R x y).card := by
          rw [hsum_dc]
          calc U.card * K = ∑ _x ∈ U, K := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ x ∈ U, (B.filter fun y ↦ R x y).card :=
                Finset.sum_le_sum fun x hx ↦ hdeg x (hUA hx)
        have hex : ∃ y₀ ∈ B, U.card * K ≤ B.card * (U.filter fun x ↦ R x y₀).card := by
          by_contra hall
          push Not at hall
          have hlt := Finset.sum_lt_sum_of_nonempty hBne fun y hy ↦ hall y hy
          rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hlt
          exact absurd hlt (not_lt_of_ge (Nat.mul_le_mul_left B.card hsum_ge))
        obtain ⟨y₀, hy₀B, hy₀_ge⟩ := hex
        let hit := U.filter fun x ↦ R x y₀
        let U' := U.filter fun x ↦ ¬ R x y₀
        have hsplit : hit.card + U'.card = U.card := by
          simp only [hit, U', Finset.card_filter, ← Finset.sum_add_distrib]
          calc ∑ x ∈ U, ((if R x y₀ then 1 else 0) + (if ¬ R x y₀ then 1 else 0))
              = ∑ _x ∈ U, 1 :=
                Finset.sum_congr rfl fun x _ ↦ by by_cases h : R x y₀ <;> simp [h]
            _ = U.card := by simp
        have hhit_pos : 0 < hit.card :=
          Nat.pos_of_ne_zero fun h0 ↦ by
            have := (Nat.mul_pos hUne.card_pos hK).trans_le hy₀_ge; simp [hit, h0] at this
        have hU'_lt : U'.card < m := by omega
        have hB_pos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hBne.card_pos
        have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
        have hU_pos : (0 : ℝ) < U.card := Nat.cast_pos.mpr hUne.card_pos
        have hhit_real : (U.card : ℝ) * (K : ℝ) / (B.card : ℝ) ≤ (hit.card : ℝ) := by
          rw [div_le_iff₀ hB_pos, mul_comm (hit.card : ℝ)]; exact_mod_cast hy₀_ge
        have hU'_exp : (U'.card : ℝ) ≤ (U.card : ℝ) * Real.exp (-(K : ℝ) / (B.card : ℝ)) := by
          have hU'_eq : (U'.card : ℝ) = (U.card : ℝ) - (hit.card : ℝ) := by
            have : (hit.card : ℝ) + (U'.card : ℝ) = (U.card : ℝ) := by exact_mod_cast hsplit
            linarith
          have hlin : (U.card : ℝ) - (hit.card : ℝ) ≤
              (U.card : ℝ) * (1 - (K : ℝ) / (B.card : ℝ)) := by
            linarith [show (U.card : ℝ) * (1 - (K : ℝ) / (B.card : ℝ)) =
              (U.card : ℝ) - (U.card : ℝ) * (K : ℝ) / (B.card : ℝ) by ring]
          have hexp : 1 - (K : ℝ) / (B.card : ℝ) ≤ Real.exp (-(K : ℝ) / (B.card : ℝ)) :=
            (show 1 - (K : ℝ) / (B.card : ℝ) = -((K : ℝ) / (B.card : ℝ)) + 1 by ring).trans_le
              ((Real.add_one_le_exp _).trans_eq (by rw [← neg_div]))
          exact hU'_eq.trans_le (hlin.trans (mul_le_mul_of_nonneg_left hexp hU_pos.le))
        rcases U'.eq_empty_or_nonempty with hU'_empty | hU'_ne
        · refine ⟨{y₀}, Finset.singleton_subset_iff.mpr hy₀B, fun x hx ↦ ?_, ?_⟩
          · refine ⟨y₀, Finset.mem_singleton_self y₀, ?_⟩
            by_contra hnot; have : x ∈ U' := Finset.mem_filter.mpr ⟨hx, hnot⟩
            simp [hU'_empty] at this
          · have hlog_nn : 0 ≤ Real.log (U.card : ℝ) :=
              Real.log_nonneg (by exact_mod_cast hUne.card_pos)
            have hdiv_ge : 1 ≤ (B.card : ℝ) / (K : ℝ) :=
              (one_le_div hK_pos).mpr (by exact_mod_cast hKB)
            calc (({y₀} : Finset β).card : ℝ) = 1 * 1 := by simp
              _ ≤ (Real.log (U.card : ℝ) + 1) * ((B.card : ℝ) / (K : ℝ)) :=
                  mul_le_mul (by linarith) hdiv_ge zero_le_one (by linarith)
              _ = (Real.log (U.card : ℝ) + 1) * (B.card : ℝ) / (K : ℝ) := by ring
        · obtain ⟨C', hC'B, hC'cov, hC'card⟩ :=
            ih U'.card hU'_lt U' rfl (Finset.Subset.trans (Finset.filter_subset _ _) hUA)
          refine ⟨insert y₀ C', Finset.insert_subset_iff.mpr ⟨hy₀B, hC'B⟩, fun x hx ↦ ?_, ?_⟩
          · by_cases hRx : R x y₀
            · exact ⟨y₀, Finset.mem_insert_self y₀ C', hRx⟩
            · obtain ⟨y, hyC', hyR⟩ := hC'cov x (Finset.mem_filter.mpr ⟨hx, hRx⟩)
              exact ⟨y, Finset.mem_insert_of_mem hyC', hyR⟩
          · have hU'_pos : (0 : ℝ) < U'.card := Nat.cast_pos.mpr hU'_ne.card_pos
            have hlog_U' : Real.log (U'.card : ℝ) ≤
                Real.log (U.card : ℝ) - (K : ℝ) / (B.card : ℝ) := by
              have hle := Real.log_le_log hU'_pos hU'_exp
              rw [Real.log_mul hU_pos.ne' (Real.exp_pos _).ne', Real.log_exp, neg_div] at hle
              linarith
            have hcard_ins : ((insert y₀ C').card : ℝ) ≤ (C'.card : ℝ) + 1 := by
              exact_mod_cast Finset.card_insert_le y₀ C'
            have hstep : (Real.log (U'.card : ℝ) + 1) * (B.card : ℝ) / (K : ℝ) + 1 ≤
                (Real.log (U.card : ℝ) + 1) * (B.card : ℝ) / (K : ℝ) := by
              have := mul_le_mul_of_nonneg_right
                (show Real.log (U'.card : ℝ) + 1 ≤
                    Real.log (U.card : ℝ) - (K : ℝ) / (B.card : ℝ) + 1 by linarith)
                (div_nonneg hB_pos.le hK_pos.le)
              calc (Real.log (U'.card : ℝ) + 1) * (B.card : ℝ) / (K : ℝ) + 1
                  = (Real.log (U'.card : ℝ) + 1) * ((B.card : ℝ) / (K : ℝ)) + 1 := by ring
                _ ≤ (Real.log (U.card : ℝ) - (K : ℝ) / (B.card : ℝ) + 1) *
                      ((B.card : ℝ) / (K : ℝ)) + 1 := by linarith
                _ = (Real.log (U.card : ℝ) + 1) * (B.card : ℝ) / (K : ℝ) := by
                      field_simp [hB_pos.ne', hK_pos.ne']; ring
            linarith [hC'card, hcard_ins, hstep]
  exact hind A.card A rfl Finset.Subset.rfl

end CoveringHelpers

/-! ### Finite-alphabet Discrete Type Covering Lemma -/

section TypeCoveringLemma

/-- **Discrete Type Covering Lemma** (with local distortion slope bound): for finite nonempty
alphabets `X, Y`, nonnegative distortion `d : X → Y → ℝ`, distortion threshold `D`, and slope
parameters `L ≥ 0` and `δ₀ > 0`, there exists `n₀` such that for all `n ≥ n₀` and every
`(n + 1)`-type `p : PMF X` satisfying the feasibility and slope hypothesis on `[D - δ₀, D]`,
there is a nonempty codebook `C : Finset (Fin (n + 1) → Y)` covering `typeClass n p` within
average distortion `≤ D` and log-cardinality per symbol at most
`rateDistortion p d D + (6 * |X| * |Y| + 4) * log (n + 1) / (n + 1)`. -/
theorem exists_typeCovering_card_le
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (d : X → Y → ℝ) (hd : ∀ x y, 0 ≤ d x y) (D L δ₀ : ℝ) (hL : 0 ≤ L) (hδ : 0 < δ₀) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
      ∀ (p : PMF X),
        p.toMeasure.toProbabilityMeasure ∈ TauCeti.Probability.empiricalTypes X n →
        (∀ D' ∈ Set.Icc (D - δ₀) D,
          (rdFeasibleChannels p d D').Nonempty ∧
            rateDistortion p d D' ≤ rateDistortion p d D + L * (D - D')) →
        ∃ C : Finset (Fin (n + 1) → Y), C.Nonempty ∧
          (∀ x ∈ TauCeti.Probability.typeClass n p.toMeasure.toProbabilityMeasure,
            ∃ y ∈ C, (∑ i, d (x i) (y i)) / (n + 1 : ℝ) ≤ D) ∧
          Real.log (C.card : ℝ) / (n + 1 : ℝ) ≤
            rateDistortion p d D +
              ((6 * Fintype.card X * Fintype.card Y + 4 : ℕ) : ℝ) *
                Real.log (n + 1 : ℝ) / (n + 1 : ℝ) := by
  classical
  let dmax : ℝ := ∑ x : X, ∑ y : Y, d x y
  have hdmax_nn : 0 ≤ dmax :=
    Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hd x y
  have hd_le_dmax : ∀ x y, d x y ≤ dmax := fun x y ↦
    (Finset.single_le_sum (fun y' _ ↦ hd x y') (Finset.mem_univ y)).trans
      (Finset.single_le_sum (fun x' _ ↦ Finset.sum_nonneg fun y' _ ↦ hd x' y')
        (Finset.mem_univ x))
  let XYcard : ℝ := (Fintype.card X : ℝ) * (Fintype.card Y : ℝ)
  have hXY_pos : 0 < XYcard := mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_pos.mpr Fintype.card_pos)
  have hev_n2 : ∀ᶠ n : ℕ in atTop, 2 ≤ n := eventually_ge_atTop 2
  have hev_XY : ∀ᶠ n : ℕ in atTop, Fintype.card X * Fintype.card Y ≤ n + 1 :=
    (eventually_ge_atTop (Fintype.card X * Fintype.card Y)).mono fun _ h ↦ h.trans (Nat.le_succ _)
  have hev_X1 : ∀ᶠ n : ℕ in atTop, Fintype.card X + 1 ≤ n + 1 :=
    (eventually_ge_atTop (Fintype.card X)).mono fun _ h ↦ Nat.add_le_add_right h 1
  have hlog_nat : Tendsto (fun n : ℕ ↦ Real.log (n + 1 : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
  have hev_log1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (n + 1 : ℝ) :=
    hlog_nat.eventually_ge_atTop 1
  have hL1 : 0 < L + 1 := add_pos_of_nonneg_of_pos hL zero_lt_one
  have hev_logL : ∀ᶠ n : ℕ in atTop, XYcard * dmax ≤ Real.log (n + 1 : ℝ) / (L + 1) :=
    (hlog_nat.eventually_ge_atTop ((L + 1) * (XYcard * dmax))).mono fun _ hn ↦
      (le_div_iff₀ hL1).mpr (by rw [mul_comm]; exact hn)
  have hev_eps : ∀ᶠ n : ℕ in atTop, XYcard * dmax / (n + 1 : ℝ) ≤ δ₀ := by
    have ht : Tendsto (fun n : ℕ ↦ XYcard * dmax / (n + 1 : ℝ)) atTop (𝓝 0) := by
      simpa [mul_zero, div_eq_mul_inv] using (tendsto_const_nhds (x := XYcard * dmax)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0))
    exact (tendsto_order.mp ht).2 δ₀ hδ |>.mono fun _ h ↦ h.le
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp
    (hev_n2.and (hev_XY.and (hev_X1.and (hev_log1.and (hev_logL.and hev_eps)))))
  refine ⟨n₀, fun n hn p hp_type hslope ↦ ?_⟩
  obtain ⟨hn2, hXY_le, hX1_le, hlog1, hlogL, heps_le⟩ := hn₀ n hn
  let N : ℝ := (n + 1 : ℝ)
  have hN_pos : 0 < N := by positivity
  let ε : ℝ := XYcard * dmax / N
  have hε_nn : 0 ≤ ε := div_nonneg (mul_nonneg hXY_pos.le hdmax_nn) hN_pos.le
  obtain ⟨hfeas_eps, hslope_eps⟩ := hslope (D - ε) ⟨by linarith, by linarith⟩
  have hW_ex : ∃ W ∈ rdFeasibleChannels p d (D - ε),
      channelMutualInfoNat p W < rateDistortion p d (D - ε) + 1 / N := by
    rw [rateDistortion_def]
    rcases exists_lt_of_csInf_lt (hfeas_eps.image _)
        (lt_add_of_pos_right _ (one_div_pos.mpr hN_pos)) with
      ⟨_, ⟨W, hW, rfl⟩, hWlt⟩
    exact ⟨W, hW, hWlt⟩
  obtain ⟨W, hW_feas, hW_mi⟩ := hW_ex
  let pProb : ProbabilityMeasure X := p.toMeasure.toProbabilityMeasure
  obtain ⟨x₀, hx₀⟩ := hp_type
  let m : X → ℕ := fun a ↦ (Finset.univ.filter fun i : Fin (n + 1) ↦ x₀ i = a).card
  have hm_sum : ∑ a : X, m a = n + 1 := by
    have hu : (Finset.univ.biUnion fun a : X ↦
        Finset.univ.filter fun i : Fin (n + 1) ↦ x₀ i = a) = Finset.univ := by ext i; simp
    have hdisj : ((Finset.univ : Finset X) : Set X).PairwiseDisjoint
        (fun a ↦ Finset.univ.filter fun i : Fin (n + 1) ↦ x₀ i = a) :=
      fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun i hia hib ↦
        hab ((Finset.mem_filter.mp hia).2.symm.trans (Finset.mem_filter.mp hib).2)
    simpa [m, hu] using (Finset.card_biUnion hdisj).symm
  have hp_meas_sing : ∀ a : X, p a = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * (m a : ℝ≥0∞) := fun a ↦ by
    have h1 : (pProb : Measure X) {a} =
        (TauCeti.Probability.empiricalMeasureOfFintype x₀ : Measure X) {a} := by rw [hx₀]
    rw [show (pProb : Measure X) {a} = p a from
        p.toMeasure_apply_singleton a (measurableSet_singleton a),
      empiricalMeasureOfFintype_singleton_apply] at h1
    exact h1
  have hp_real : ∀ a : X, (p a).toReal = (m a : ℝ) / N := fun a ↦ by
    rw [hp_meas_sing a, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, div_eq_inv_mul]
    dsimp only [N]; push_cast; ring
  have htc_iff : ∀ x : Fin (n + 1) → X,
      x ∈ TauCeti.Probability.typeClass n pProb ↔
        ∀ a : X, (Finset.univ.filter fun i : Fin (n + 1) ↦ x i = a).card = m a := by
    intro x
    rw [TauCeti.Probability.mem_typeClass_iff]
    refine ⟨fun hx a ↦ ?_, fun hk ↦ ProbabilityMeasure.toMeasure_injective
      (Measure.ext_of_singleton fun a ↦ ?_)⟩
    · have h1 : (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) {a} =
          (pProb : Measure X) {a} := by rw [hx]
      rw [show (pProb : Measure X) {a} = p a from
          p.toMeasure_apply_singleton a (measurableSet_singleton a),
        hp_meas_sing a, empiricalMeasureOfFintype_singleton_apply] at h1
      exact_mod_cast (ENNReal.mul_right_inj
        (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (n + 1)))
        (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))).mp h1
    · rw [show (pProb : Measure X) {a} = p a from
          p.toMeasure_apply_singleton a (measurableSet_singleton a),
        hp_meas_sing a, empiricalMeasureOfFintype_singleton_apply, hk a]
  choose c hc_sum _ hc_err using fun a : X ↦ exists_count_quantization_nat (W a) (m a)
  let r : Y → ℕ := fun b ↦ ∑ a : X, c a b
  have hr_sum : ∑ b : Y, r b = n + 1 := by
    rw [show (∑ b : Y, r b) = ∑ a : X, ∑ b : Y, c a b from Finset.sum_comm]
    simp_rw [hc_sum]; exact hm_sum
  let qY : PMF Y :=
    PMF.ofFintype (fun b ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * (r b : ℝ≥0∞)) (by
      rw [← Finset.mul_sum, ← Nat.cast_sum, hr_sum,
        ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
          (ENNReal.natCast_ne_top (n + 1))])
  have hqY_real : ∀ b : Y, (qY b).toReal = (r b : ℝ) / N := fun b ↦ by
    rw [PMF.ofFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, div_eq_inv_mul]
    dsimp only [N]; push_cast; ring
  let Wc : DiscreteChannel X Y := fun a ↦
    if ha : m a = 0 then W a
    else PMF.ofFintype (fun b ↦ ((m a : ℕ) : ℝ≥0∞)⁻¹ * (c a b : ℝ≥0∞)) (by
      rw [← Finset.mul_sum, ← Nat.cast_sum, hc_sum a,
        ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr ha) (ENNReal.natCast_ne_top (m a))])
  have hWc_real : ∀ a : X, m a ≠ 0 → ∀ b : Y, (Wc a b).toReal = (c a b : ℝ) / (m a : ℝ) :=
    fun a ha b ↦ by
      dsimp only [Wc]
      split_ifs with h
      · exact absurd h ha
      · simp only [PMF.ofFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, div_eq_inv_mul, mul_comm]
  have hWc_out : channelOutputPMF p Wc = qY := by
    ext b
    rw [← ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF p Wc).apply_ne_top b)
      (qY.apply_ne_top b), toReal_channelOutputPMF_apply, hqY_real b]
    have hterm : ∀ a : X, (p a).toReal * (Wc a b).toReal = (c a b : ℝ) / N := fun a ↦ by
      by_cases ha : m a = 0
      · have hca0 : c a b = 0 :=
          Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ b)).trans_eq ((hc_sum a).trans ha))
        simp [hp_real a, ha, hca0]
      · rw [hp_real a, hWc_real a ha b]
        have hma : (m a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha
        field_simp
    simp_rw [hterm, ← Finset.sum_div, ← Nat.cast_sum]; rfl
  have hqY_diff : ∀ b : Y,
      |(qY b).toReal - (channelOutputPMF p W b).toReal| ≤ (Fintype.card X : ℝ) / N := fun b ↦ by
    rw [hqY_real b, toReal_channelOutputPMF_apply]
    have hsub : (r b : ℝ) / N - ∑ a : X, (p a).toReal * (W a b).toReal =
        (∑ a : X, ((c a b : ℝ) - (m a : ℝ) * (W a b).toReal)) / N := by
      simp_rw [hp_real, div_mul_eq_mul_div, ← Finset.sum_div, r, Nat.cast_sum,
        Finset.sum_sub_distrib, sub_div]
    rw [hsub, abs_div, abs_of_pos hN_pos]
    exact div_le_div_of_nonneg_right
      ((Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun a _ ↦ hc_err a b).trans_eq (by simp))) hN_pos.le
  have hH_out_diff :
      pmfShannonEntropyReal qY - pmfShannonEntropyReal (channelOutputPMF p W) ≤
        2 * XYcard * Real.log N / N := by
    rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, ← Finset.sum_sub_distrib]
    have hX_le_N : (Fintype.card X : ℝ) / N ≤ 1 := by
      rw [div_le_one hN_pos]; dsimp only [N]
      exact_mod_cast (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans hXY_le
    have hterm : ∀ b : Y,
        Real.negMulLog (qY b).toReal - Real.negMulLog (channelOutputPMF p W b).toReal ≤
          2 * (Fintype.card X : ℝ) * Real.log N / N := fun b ↦ by
      have hsub := negMulLog_sub_le_of_abs_sub_le ENNReal.toReal_nonneg (pmf_toReal_le_one _ _)
        ENNReal.toReal_nonneg (pmf_toReal_le_one _ _) hX_le_N (hqY_diff b)
      have hneg_le : Real.negMulLog ((Fintype.card X : ℝ) / N) ≤
          (Fintype.card X : ℝ) * Real.log N / N := by
        rw [Real.negMulLog_def]; dsimp only
        rw [neg_mul, neg_mul_eq_mul_neg, ← Real.log_inv, inv_div]
        have hlog_le := Real.log_le_log (div_pos hN_pos (Nat.cast_pos.mpr Fintype.card_pos))
          (div_le_self hN_pos.le (Nat.one_le_cast.mpr (Fintype.card_pos (α := X))))
        calc ((Fintype.card X : ℝ) / N) * Real.log (N / (Fintype.card X : ℝ))
            ≤ ((Fintype.card X : ℝ) / N) * Real.log N :=
              mul_le_mul_of_nonneg_left hlog_le (div_nonneg (Nat.cast_nonneg _) hN_pos.le)
          _ = (Fintype.card X : ℝ) * Real.log N / N := by ring
      have hid_le : (Fintype.card X : ℝ) / N ≤ (Fintype.card X : ℝ) * Real.log N / N := by
        refine div_le_div_of_nonneg_right ?_ hN_pos.le
        simpa [mul_one] using mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg (Fintype.card X))
      calc Real.negMulLog (qY b).toReal - Real.negMulLog (channelOutputPMF p W b).toReal
          ≤ Real.negMulLog ((Fintype.card X : ℝ) / N) + (Fintype.card X : ℝ) / N := hsub
        _ ≤ (Fintype.card X : ℝ) * Real.log N / N +
              (Fintype.card X : ℝ) * Real.log N / N := add_le_add hneg_le hid_le
        _ = 2 * (Fintype.card X : ℝ) * Real.log N / N := by ring
    calc ∑ b : Y, (Real.negMulLog (qY b).toReal -
            Real.negMulLog (channelOutputPMF p W b).toReal)
        ≤ ∑ _b : Y, (2 * (Fintype.card X : ℝ) * Real.log N / N) :=
          Finset.sum_le_sum fun b _ ↦ hterm b
      _ = 2 * XYcard * Real.log N / N := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp only [XYcard]; ring
  have hH_cond_diff :
      (∑ a : X, (p a).toReal * pmfShannonEntropyReal (W a)) -
          (∑ a : X, (p a).toReal * pmfShannonEntropyReal (Wc a)) ≤
        2 * XYcard * Real.log N / N := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ a : X,
        (p a).toReal * pmfShannonEntropyReal (W a) -
          (p a).toReal * pmfShannonEntropyReal (Wc a) ≤
          2 * (Fintype.card Y : ℝ) * Real.log N / N := fun a ↦ by
      by_cases ha : m a = 0
      · simp only [hp_real a, ha, Nat.cast_zero, zero_div, zero_mul, sub_zero]
        exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (by linarith))
          hN_pos.le
      · have hma_pos : (0 : ℝ) < m a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
        have hma_le : (m a : ℝ) ≤ N := by
          dsimp only [N]
          exact_mod_cast (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ a)).trans_eq hm_sum
        have hinv_le : 1 / (m a : ℝ) ≤ 1 :=
          (div_le_one hma_pos).mpr (by exact_mod_cast Nat.pos_of_ne_zero ha)
        have hrow_diff : ∀ b : Y,
            |(W a b).toReal - (Wc a b).toReal| ≤ 1 / (m a : ℝ) := fun b ↦ by
          rw [hWc_real a ha b, abs_sub_comm, show (c a b : ℝ) / (m a : ℝ) - (W a b).toReal =
            ((c a b : ℝ) - (m a : ℝ) * (W a b).toReal) / (m a : ℝ) by field_simp,
            abs_div, abs_of_pos hma_pos]
          exact div_le_div_of_nonneg_right (hc_err a b) hma_pos.le
        have hsub_term : ∀ b : Y,
            Real.negMulLog (W a b).toReal - Real.negMulLog (Wc a b).toReal ≤
              (Real.log N + 1) / (m a : ℝ) := fun b ↦ by
          have hsub := negMulLog_sub_le_of_abs_sub_le ENNReal.toReal_nonneg (pmf_toReal_le_one _ _)
            ENNReal.toReal_nonneg (pmf_toReal_le_one _ _) hinv_le (hrow_diff b)
          have hneg : Real.negMulLog (1 / (m a : ℝ)) ≤ Real.log N / (m a : ℝ) := by
            rw [Real.negMulLog_def]; dsimp only
            rw [neg_mul, neg_mul_eq_mul_neg, ← Real.log_inv, one_div, inv_inv]
            calc (m a : ℝ)⁻¹ * Real.log (m a : ℝ)
                ≤ (m a : ℝ)⁻¹ * Real.log N :=
                  mul_le_mul_of_nonneg_left (Real.log_le_log hma_pos hma_le)
                    (inv_nonneg.mpr hma_pos.le)
              _ = Real.log N / (m a : ℝ) := by ring
          calc Real.negMulLog (W a b).toReal - Real.negMulLog (Wc a b).toReal
              ≤ Real.negMulLog (1 / (m a : ℝ)) + 1 / (m a : ℝ) := hsub
            _ ≤ Real.log N / (m a : ℝ) + 1 / (m a : ℝ) := add_le_add hneg le_rfl
            _ = (Real.log N + 1) / (m a : ℝ) := by ring
        have hsum_row : pmfShannonEntropyReal (W a) - pmfShannonEntropyReal (Wc a) ≤
            (Fintype.card Y : ℝ) * (Real.log N + 1) / (m a : ℝ) := by
          rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, ← Finset.sum_sub_distrib]
          calc ∑ b : Y, (Real.negMulLog (W a b).toReal - Real.negMulLog (Wc a b).toReal)
              ≤ ∑ _b : Y, (Real.log N + 1) / (m a : ℝ) := Finset.sum_le_sum fun b _ ↦ hsub_term b
            _ = (Fintype.card Y : ℝ) * (Real.log N + 1) / (m a : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        calc (p a).toReal * pmfShannonEntropyReal (W a) -
              (p a).toReal * pmfShannonEntropyReal (Wc a)
            = ((m a : ℝ) / N) * (pmfShannonEntropyReal (W a) - pmfShannonEntropyReal (Wc a)) := by
              rw [hp_real a]; ring
          _ ≤ ((m a : ℝ) / N) * ((Fintype.card Y : ℝ) * (Real.log N + 1) / (m a : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_row (div_nonneg hma_pos.le hN_pos.le)
          _ = (Fintype.card Y : ℝ) * (Real.log N + 1) / N := by field_simp [hma_pos.ne']
          _ ≤ 2 * (Fintype.card Y : ℝ) * Real.log N / N := by
              refine div_le_div_of_nonneg_right ?_ hN_pos.le
              have := mul_le_mul_of_nonneg_left (by linarith : Real.log N + 1 ≤ 2 * Real.log N)
                (Nat.cast_nonneg (Fintype.card Y))
              linarith
    calc ∑ a : X, ((p a).toReal * pmfShannonEntropyReal (W a) -
            (p a).toReal * pmfShannonEntropyReal (Wc a))
        ≤ ∑ _a : X, (2 * (Fintype.card Y : ℝ) * Real.log N / N) :=
          Finset.sum_le_sum fun a _ ↦ hterm a
      _ = 2 * XYcard * Real.log N / N := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp only [XYcard]; ring
  have hmi_Wc_le : channelMutualInfoNat p Wc ≤
      rateDistortion p d D + (4 * XYcard + 2) * Real.log N / N := by
    have hdiff_mi : channelMutualInfoNat p Wc - channelMutualInfoNat p W =
        (pmfShannonEntropyReal qY - pmfShannonEntropyReal (channelOutputPMF p W)) +
          ((∑ a : X, (p a).toReal * pmfShannonEntropyReal (W a)) -
            (∑ a : X, (p a).toReal * pmfShannonEntropyReal (Wc a))) := by
      rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal,
        channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, hWc_out]; ring
    have h1_log : 1 / N ≤ Real.log N / N := div_le_div_of_nonneg_right hlog1 hN_pos.le
    have hL_log : L * ε ≤ Real.log N / N := by
      have hmul : L * (XYcard * dmax) ≤ Real.log N := by
        calc L * (XYcard * dmax)
            ≤ L * (Real.log N / (L + 1)) := mul_le_mul_of_nonneg_left hlogL hL
          _ ≤ (L + 1) * (Real.log N / (L + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (by linarith) hL1.le)
          _ = Real.log N := mul_div_cancel₀ _ hL1.ne'
      dsimp only [ε]; rw [show L * (XYcard * dmax / N) = L * (XYcard * dmax) / N by ring]
      exact div_le_div_of_nonneg_right hmul hN_pos.le
    have hslope_bound : rateDistortion p d (D - ε) ≤ rateDistortion p d D + Real.log N / N := by
      linarith [hslope_eps, hL_log]
    calc channelMutualInfoNat p Wc
        = channelMutualInfoNat p W + (channelMutualInfoNat p Wc - channelMutualInfoNat p W) := by
          ring
      _ ≤ (rateDistortion p d D + Real.log N / N + Real.log N / N) +
            (2 * XYcard * Real.log N / N + 2 * XYcard * Real.log N / N) := by
          linarith [hW_mi, hdiff_mi, hH_out_diff, hH_cond_diff, hslope_bound, h1_log]
      _ = rateDistortion p d D + (4 * XYcard + 2) * Real.log N / N := by ring
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  let qProb : ProbabilityMeasure Y := qY.toMeasure.toProbabilityMeasure
  let A : Finset (Fin (n + 1) → X) :=
    Finset.univ.filter fun x ↦ x ∈ TauCeti.Probability.typeClass n pProb
  let B : Finset (Fin (n + 1) → Y) :=
    Finset.univ.filter fun y ↦ y ∈ TauCeti.Probability.typeClass n qProb
  let matchJoint : (Fin (n + 1) → X) → (Fin (n + 1) → Y) → Prop :=
    fun x y ↦ ∀ a b, (Finset.univ.filter fun i : Fin (n + 1) ↦ x i = a ∧ y i = b).card = c a b
  have hmatch_dist : ∀ x ∈ A, ∀ y, matchJoint x y →
      (∑ i : Fin (n + 1), d (x i) (y i)) / N ≤ D := by
    intro x _ y hxy
    have hsum_eq : (∑ i : Fin (n + 1), d (x i) (y i)) =
        ∑ a : X, ∑ b : Y, (c a b : ℝ) * d a b := by
      have hpart : (Finset.univ : Finset (Fin (n + 1))) =
          (Finset.univ : Finset (X × Y)).biUnion
            fun z ↦ Finset.univ.filter fun i ↦ x i = z.1 ∧ y i = z.2 := by ext i; simp
      have hdisj : ((Finset.univ : Finset (X × Y)) : Set (X × Y)).PairwiseDisjoint
          (fun z ↦ Finset.univ.filter fun i : Fin (n + 1) ↦ x i = z.1 ∧ y i = z.2) :=
        fun z₁ _ z₂ _ hne ↦ Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
          hne (Prod.ext ((Finset.mem_filter.mp hi₁).2.1.symm.trans (Finset.mem_filter.mp hi₂).2.1)
            ((Finset.mem_filter.mp hi₁).2.2.symm.trans (Finset.mem_filter.mp hi₂).2.2))
      conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ x i = a ∧ y i = b),
          d (x i) (y i) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ x i = a ∧ y i = b), d a b :=
        Finset.sum_congr rfl fun i hi ↦ by have h := (Finset.mem_filter.mp hi).2; rw [h.1, h.2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hxy a b]
    have hdist_diff : (∑ i : Fin (n + 1), d (x i) (y i)) / N - expectedDistortion p W d ≤ ε := by
      rw [hsum_eq, expectedDistortion_def]
      have hterm : ∀ a : X, ∀ b : Y,
          (c a b : ℝ) * d a b / N - (p a).toReal * (W a b).toReal * d a b ≤ dmax / N := fun a b ↦ by
        rw [hp_real a, show (c a b : ℝ) * d a b / N - ((m a : ℝ) / N) * (W a b).toReal * d a b =
          (((c a b : ℝ) - (m a : ℝ) * (W a b).toReal) * d a b) / N by ring]
        refine div_le_div_of_nonneg_right ?_ hN_pos.le
        calc ((c a b : ℝ) - (m a : ℝ) * (W a b).toReal) * d a b
            ≤ 1 * d a b := mul_le_mul_of_nonneg_right (abs_le.mp (hc_err a b)).2 (hd a b)
          _ ≤ dmax := by rw [one_mul]; exact hd_le_dmax a b
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      calc ∑ a : X, ((∑ b : Y, (c a b : ℝ) * d a b) / N -
              ∑ b : Y, (p a).toReal * (W a b).toReal * d a b)
          = ∑ a : X, ∑ b : Y, ((c a b : ℝ) * d a b / N - (p a).toReal * (W a b).toReal * d a b) :=
            Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        _ ≤ ∑ _a : X, ∑ _b : Y, dmax / N :=
            Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hterm a b
        _ = ε := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ε, XYcard]; ring
    linarith [hdist_diff, show expectedDistortion p W d ≤ D - ε from hW_feas]
  have hmatch_mem_B : ∀ x ∈ A, ∀ y, matchJoint x y → y ∈ B := by
    intro x _ y hxy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
    rw [TauCeti.Probability.mem_typeClass_iff]
    refine ProbabilityMeasure.toMeasure_injective (Measure.ext_of_singleton fun b ↦ ?_)
    rw [show (qProb : Measure Y) {b} = qY b from
        qY.toMeasure_apply_singleton b (measurableSet_singleton b),
      PMF.ofFintype_apply, empiricalMeasureOfFintype_singleton_apply]
    have hcnt_y : (Finset.univ.filter fun i : Fin (n + 1) ↦ y i = b).card = r b := by
      have hpart : (Finset.univ.filter fun i : Fin (n + 1) ↦ y i = b) =
          Finset.univ.biUnion fun a : X ↦
            Finset.univ.filter fun i : Fin (n + 1) ↦ x i = a ∧ y i = b := by ext i; simp
      have hdisj : ((Finset.univ : Finset X) : Set X).PairwiseDisjoint
          (fun a ↦ Finset.univ.filter fun i : Fin (n + 1) ↦ x i = a ∧ y i = b) :=
        fun a₁ _ a₂ _ hne ↦ Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
          hne ((Finset.mem_filter.mp hi₁).2.1.symm.trans (Finset.mem_filter.mp hi₂).2.1)
      rw [hpart, Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun a _ ↦ hxy a b
    rw [hcnt_y]
  let K : ℕ := ∏ a : X, Nat.multinomial Finset.univ (c a)
  have hK_pos : 0 < K := Finset.prod_pos fun a _ ↦ Nat.multinomial_pos Finset.univ (c a)
  have hdeg : ∀ x ∈ A, K ≤ (B.filter (matchJoint x)).card := by
    intro x hxA
    have hx_counts := (htc_iff x).mp (Finset.mem_filter.mp hxA).2
    have hsub : (B.filter (matchJoint x)).card = (Finset.univ.filter (matchJoint x)).card := by
      congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨hmatch_mem_B x hxA y hy, hy⟩⟩
    rw [hsub]
    let F (a : X) := {i : Fin (n + 1) // x i = a}
    let Φ : (Fin (n + 1) → Y) ≃ (∀ a : X, F a → Y) :=
      { toFun := fun y a i ↦ y i.1
        invFun := fun f i ↦ f (x i) ⟨i, rfl⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ funext fun a ↦ funext fun ⟨i, ha⟩ ↦ by subst ha; rfl }
    have hcard_eq : (Finset.univ.filter (matchJoint x)).card =
        ∏ a : X, (Finset.univ.filter fun f : F a → Y ↦
          ∀ b : Y, (Finset.univ.filter fun i : F a ↦ f i = b).card = c a b).card := by
      rw [← Fintype.card_subtype, Finset.prod_congr rfl fun a _ ↦
        (Fintype.card_subtype (fun f : F a → Y ↦
          ∀ b : Y, (Finset.univ.filter fun i : F a ↦ f i = b).card = c a b)).symm,
        ← Fintype.card_pi]
      refine Fintype.card_congr ?_
      have hmatch_iff : ∀ y : Fin (n + 1) → Y,
          matchJoint x y ↔ ∀ a : X, ∀ b : Y,
            (Finset.univ.filter fun i : F a ↦ Φ y a i = b).card = c a b := by
        intro y
        refine ⟨fun hy a b ↦ ?_, fun hy a b ↦ ?_⟩ <;>
        · have heq_card : (Finset.univ.filter fun i : F a ↦ Φ y a i = b).card =
              (Finset.univ.filter fun i : Fin (n + 1) ↦ x i = a ∧ y i = b).card :=
            Finset.card_bij (fun i _ ↦ i.1)
              (fun i hi ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, i.2, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2.1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩, rfl⟩)
          first | exact heq_card.trans (hy a b) | exact heq_card.symm.trans (hy a b)
      exact
        { toFun := fun y a ↦ ⟨Φ y.1 a, (hmatch_iff y.1).mp y.2 a⟩
          invFun := fun g ↦ ⟨Φ.symm fun a ↦ (g a).1, (hmatch_iff _).mpr fun a b ↦ by
            rw [Φ.apply_symm_apply]; exact (g a).2 b⟩
          left_inv := fun y ↦ Subtype.ext (Φ.symm_apply_apply y.1)
          right_inv := fun g ↦ funext fun a ↦ Subtype.ext (congrFun (Φ.apply_symm_apply _) a) }
    rw [hcard_eq]
    refine le_of_eq (Finset.prod_congr rfl fun a _ ↦ ?_)
    have hFa_card : Fintype.card (F a) = m a := by
      dsimp only [F]; rw [Fintype.card_subtype]; exact hx_counts a
    exact (card_filter_counts_eq_multinomial (c a) (by rw [hFa_card, hc_sum a])).symm
  obtain ⟨C, hCB, hCcov, hCcard⟩ := greedy_bipartite_covering A B matchJoint hK_pos hdeg
  have hAne : A.Nonempty := by
    obtain ⟨x, hx⟩ := TauCeti.Probability.typeClass_nonempty_iff.mpr ⟨x₀, hx₀⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hCne : C.Nonempty := by
    have ⟨x, hxA⟩ := hAne; obtain ⟨y, hyC, _⟩ := hCcov x hxA; exact ⟨y, hyC⟩
  have hK_low : ((n + 2 : ℝ) ^ (Fintype.card X * Fintype.card Y))⁻¹ *
      Real.exp (N * ∑ a : X, (p a).toReal * pmfShannonEntropyReal (Wc a)) ≤ (K : ℝ) := by
    have hfactor : ∀ a : X,
        ((n + 2 : ℝ) ^ Fintype.card Y)⁻¹ * Real.exp ((m a : ℝ) * pmfShannonEntropyReal (Wc a)) ≤
          (Nat.multinomial Finset.univ (c a) : ℝ) := fun a ↦ by
      have hma_le : m a ≤ n + 1 :=
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)).trans_eq hm_sum
      exact multinomial_ge_inv_pow_mul_exp (hc_sum a) hma_le (Wc a) (hWc_real a)
    have hprod := Finset.prod_le_prod₀ (s := Finset.univ) (fun a _ ↦ by positivity) fun a _ ↦
      hfactor a
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← inv_pow, ← pow_mul,
      ← Real.exp_sum, mul_comm (Fintype.card Y)] at hprod
    have hsum_eq : ∑ a : X, (m a : ℝ) * pmfShannonEntropyReal (Wc a) =
        N * ∑ a : X, (p a).toReal * pmfShannonEntropyReal (Wc a) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [hp_real a]; field_simp [hN_pos.ne']
    rw [hsum_eq] at hprod
    simpa [K, Nat.cast_prod, ← inv_pow] using hprod
  have hB_up : (B.card : ℝ) ≤ Real.exp (N * pmfShannonEntropyReal qY) := by
    have hB_ncard : B.card = (TauCeti.Probability.typeClass n qProb).ncard := by
      rw [← Set.ncard_coe_finset B]; congr 1; ext y; simp [B]
    rw [hB_ncard]; exact card_typeClass_le_exp qY n
  have hA_up : Real.log (A.card : ℝ) ≤ N * Real.log (Fintype.card X : ℝ) := by
    have hle : (A.card : ℝ) ≤ (Fintype.card X : ℝ) ^ (n + 1) := by
      have hsub : A.card ≤ Fintype.card (Fin (n + 1) → X) := Finset.card_le_univ A
      rw [Fintype.card_fun, Fintype.card_fin] at hsub; exact_mod_cast hsub
    calc Real.log (A.card : ℝ) ≤ Real.log ((Fintype.card X : ℝ) ^ (n + 1)) :=
          Real.log_le_log (Nat.cast_pos.mpr hAne.card_pos) hle
      _ = N * Real.log (Fintype.card X : ℝ) := by rw [Real.log_pow]; dsimp only [N]; push_cast; rfl
  have hBK_up : (B.card : ℝ) / (K : ℝ) ≤
      (n + 2 : ℝ) ^ (Fintype.card X * Fintype.card Y) *
        Real.exp (N * channelMutualInfoNat p Wc) := by
    have hden_pos : 0 < ((n + 2 : ℝ) ^ (Fintype.card X * Fintype.card Y))⁻¹ *
        Real.exp (N * ∑ a : X, (p a).toReal * pmfShannonEntropyReal (Wc a)) := by positivity
    calc (B.card : ℝ) / (K : ℝ)
        ≤ Real.exp (N * pmfShannonEntropyReal qY) /
            (((n + 2 : ℝ) ^ (Fintype.card X * Fintype.card Y))⁻¹ *
              Real.exp (N * ∑ a : X, (p a).toReal * pmfShannonEntropyReal (Wc a))) :=
          div_le_div₀ (Real.exp_pos _).le hB_up hden_pos hK_low
      _ = (n + 2 : ℝ) ^ (Fintype.card X * Fintype.card Y) *
            Real.exp (N * (pmfShannonEntropyReal qY -
              ∑ a : X, (p a).toReal * pmfShannonEntropyReal (Wc a))) := by
          rw [div_eq_mul_inv, mul_inv, inv_inv, ← Real.exp_neg,
            mul_left_comm (Real.exp _), ← Real.exp_add]
          congr 2; ring
      _ = (n + 2 : ℝ) ^ (Fintype.card X * Fintype.card Y) *
            Real.exp (N * channelMutualInfoNat p Wc) := by
          rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, hWc_out]
  have hC_up : (C.card : ℝ) ≤
      (N * Real.log (Fintype.card X : ℝ) + 1) *
        (n + 2 : ℝ) ^ (Fintype.card X * Fintype.card Y) *
        Real.exp (N * channelMutualInfoNat p Wc) := by
    calc (C.card : ℝ) ≤ (Real.log (A.card : ℝ) + 1) * (B.card : ℝ) / (K : ℝ) := hCcard
      _ = (Real.log (A.card : ℝ) + 1) * ((B.card : ℝ) / (K : ℝ)) := by ring
      _ ≤ (N * Real.log (Fintype.card X : ℝ) + 1) *
            ((n + 2 : ℝ) ^ (Fintype.card X * Fintype.card Y) *
              Real.exp (N * channelMutualInfoNat p Wc)) :=
          mul_le_mul (by linarith) hBK_up (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (by positivity)
      _ = _ := by ring
  have hlog_C : Real.log (C.card : ℝ) ≤
      Real.log (N * Real.log (Fintype.card X : ℝ) + 1) +
        (Fintype.card X * Fintype.card Y : ℝ) * Real.log (n + 2 : ℝ) +
        N * channelMutualInfoNat p Wc := by
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hCne.card_pos) hC_up
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (pow_ne_zero _ (by positivity)),
      Real.log_pow, Real.log_exp] at hlog
    simpa [Nat.cast_mul, mul_assoc] using hlog
  have hterm1 : Real.log (N * Real.log (Fintype.card X : ℝ) + 1) ≤ 2 * Real.log N := by
    have hlogX_le : Real.log (Fintype.card X : ℝ) ≤ (Fintype.card X : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < Fintype.card X from
        Nat.cast_pos.mpr Fintype.card_pos)
      linarith
    have hpoly : N * Real.log (Fintype.card X : ℝ) + 1 ≤ N ^ 2 := by
      have hX1_r : (Fintype.card X : ℝ) + 1 ≤ N := by dsimp only [N]; exact_mod_cast hX1_le
      have hN1 : 1 ≤ N := by dsimp only [N]; exact_mod_cast (by omega : 1 ≤ n + 1)
      nlinarith
    calc Real.log (N * Real.log (Fintype.card X : ℝ) + 1)
        ≤ Real.log (N ^ 2) := Real.log_le_log (by positivity) hpoly
      _ = 2 * Real.log N := by rw [Real.log_pow]; norm_num
  have hterm2 : Real.log (n + 2 : ℝ) ≤ 2 * Real.log N := by
    have hquad : (n + 2 : ℝ) ≤ N ^ 2 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      dsimp only [N]; nlinarith
    calc Real.log (n + 2 : ℝ) ≤ Real.log (N ^ 2) := Real.log_le_log (by positivity) hquad
      _ = 2 * Real.log N := by rw [Real.log_pow]; norm_num
  refine ⟨C, hCne, fun x hx ↦ ?_, ?_⟩
  · have hxA : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    obtain ⟨y, hyC, hxy⟩ := hCcov x hxA
    exact ⟨y, hyC, hmatch_dist x hxA y hxy⟩
  · have hdiv_log : Real.log (C.card : ℝ) / N ≤
        channelMutualInfoNat p Wc + (2 * XYcard + 2) * Real.log N / N := by
      rw [div_le_iff₀ hN_pos]
      calc Real.log (C.card : ℝ)
          ≤ 2 * Real.log N + XYcard * (2 * Real.log N) + N * channelMutualInfoNat p Wc := by
            nlinarith [hlog_C, hterm1, hterm2, hXY_pos]
        _ = (channelMutualInfoNat p Wc + (2 * XYcard + 2) * Real.log N / N) * N := by
            field_simp [hN_pos.ne']; ring
    calc Real.log (C.card : ℝ) / N
        ≤ rateDistortion p d D + (4 * XYcard + 2) * Real.log N / N +
            (2 * XYcard + 2) * Real.log N / N := by linarith [hdiv_log, hmi_Wc_le]
      _ = rateDistortion p d D +
            ((6 * Fintype.card X * Fintype.card Y + 4 : ℕ) : ℝ) * Real.log N / N := by
          push_cast [XYcard]; ring

/-- **Discrete Type Covering Lemma** under strict feasibility `D₀ < D`: whenever
`rdFeasibleChannels p d D₀` is nonempty for some `D₀ < D`, the local convexity slope hypothesis on
`[D₀, D]` holds automatically with uniform Lipschitz constant `log |X| / (D - D₀)`, yielding the
same covering codebook cardinality bound. -/
theorem exists_typeCovering_of_feasible_lt
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (d : X → Y → ℝ) (hd : ∀ x y, 0 ≤ d x y) {D₀ D : ℝ} (hD : D₀ < D) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
      ∀ (p : PMF X),
        p.toMeasure.toProbabilityMeasure ∈ TauCeti.Probability.empiricalTypes X n →
        (rdFeasibleChannels p d D₀).Nonempty →
        ∃ C : Finset (Fin (n + 1) → Y), C.Nonempty ∧
          (∀ x ∈ TauCeti.Probability.typeClass n p.toMeasure.toProbabilityMeasure,
            ∃ y ∈ C, (∑ i, d (x i) (y i)) / (n + 1 : ℝ) ≤ D) ∧
          Real.log (C.card : ℝ) / (n + 1 : ℝ) ≤
            rateDistortion p d D +
              ((6 * Fintype.card X * Fintype.card Y + 4 : ℕ) : ℝ) *
                Real.log (n + 1 : ℝ) / (n + 1 : ℝ) := by
  let δ₀ : ℝ := D - D₀
  have hδ : 0 < δ₀ := sub_pos.mpr hD
  let L : ℝ := Real.log (Fintype.card X : ℝ) / δ₀
  have hL : 0 ≤ L := div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)) hδ.le
  obtain ⟨n₀, hn₀⟩ := exists_typeCovering_card_le d hd D L δ₀ hL hδ
  refine ⟨n₀, fun n hn p hp hfeas₀ ↦ hn₀ n hn p hp fun D' hD' ↦ ?_⟩
  have hD₀_le : D₀ ≤ D' := by dsimp [δ₀] at hD'; linarith [hD'.1]
  have hD'_le : D' ≤ D := hD'.2
  have hfeas' : (rdFeasibleChannels p d D').Nonempty :=
    hfeas₀.mono (rdFeasibleChannels_mono p d hD₀_le)
  have hfeasD : (rdFeasibleChannels p d D).Nonempty :=
    hfeas₀.mono (rdFeasibleChannels_mono p d hD.le)
  refine ⟨hfeas', ?_⟩
  let a : ℝ≥0 := ⟨(D - D') / δ₀, div_nonneg (sub_nonneg.mpr hD'_le) hδ.le⟩
  let b : ℝ≥0 := ⟨(D' - D₀) / δ₀, div_nonneg (sub_nonneg.mpr hD₀_le) hδ.le⟩
  have hab : a + b = 1 := Subtype.ext (by
    change (D - D') / δ₀ + (D' - D₀) / δ₀ = 1; dsimp [δ₀]; field_simp [hδ.ne']; ring)
  have hcomb : (a : ℝ) * D₀ + (b : ℝ) * D = D' := by
    change ((D - D') / δ₀) * D₀ + ((D' - D₀) / δ₀) * D = D'; dsimp [δ₀]; field_simp [hδ.ne']; ring
  have hconv := rateDistortion_mix_le p d hfeas₀ hfeasD hab
  rw [hcomb] at hconv
  obtain ⟨W₀, hW₀⟩ := hfeas₀
  have hR0_le : rateDistortion p d D₀ ≤ Real.log (Fintype.card X : ℝ) :=
    (rateDistortion_le_of_mem_rdFeasibleChannels hW₀).trans
      (channelMutualInfoNat_le_log_card_left p W₀)
  have hRD_nn : 0 ≤ rateDistortion p d D := rateDistortion_nonneg hfeasD
  have hb_eq : (b : ℝ) = 1 - (a : ℝ) := by
    have : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
    linarith
  have ha_mul : (a : ℝ) * rateDistortion p d D₀ ≤ L * (D - D') := by
    calc (a : ℝ) * rateDistortion p d D₀
        ≤ (a : ℝ) * Real.log (Fintype.card X : ℝ) :=
          mul_le_mul_of_nonneg_left hR0_le a.coe_nonneg
      _ = L * (D - D') := by
          change ((D - D') / δ₀) * Real.log (Fintype.card X : ℝ) =
            (Real.log (Fintype.card X : ℝ) / δ₀) * (D - D')
          ring
  have hb1 : (b : ℝ) ≤ 1 := by linarith [a.coe_nonneg, hb_eq]
  calc rateDistortion p d D'
      ≤ (a : ℝ) * rateDistortion p d D₀ + (b : ℝ) * rateDistortion p d D := hconv
    _ ≤ (a : ℝ) * rateDistortion p d D₀ + 1 * rateDistortion p d D := by
        linarith [mul_le_mul_of_nonneg_right hb1 hRD_nn]
    _ ≤ rateDistortion p d D + L * (D - D') := by linarith

end TypeCoveringLemma

end InformationTheory

end
