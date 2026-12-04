module

public import PaperLib.InformationTheory.ChannelCapacity.Basic

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Convex.StdSimplex
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Classical Channel Capacity, Output Uniqueness, KKT Optimality, and Minimax Radius

Variational theory of Shannon's single-letter capacity `InformationTheory.classicalCapacity`
(in nats, bridged to `InformationTheory.infoCapacity` and `InformationTheory.optimalInputSet`) for
discrete memoryless channels `W : DiscreteChannel X Y` on finite input alphabets `X`:

1. **Simplex compactness, existence, bridges, and output uniqueness**: compactness of the
   probability simplex `{p : X → ℝ | IsProbDist p}` via `Convexity.StdSimplex`, continuity of
   channel mutual information on finite input and output alphabets, attainment of
   `classicalCapacity W`, bridges `classicalCapacity_eq_log_two_mul_infoCapacity` and
   `channelMutualInfoReal_eq_classicalCapacity_iff_mem_optimalInputSet`, uniqueness of the
   capacity-achieving output law `channelOutputPMF p W`, and the zero-capacity characterization for
   constant channels.
2. **Gallager–KKT characterization**: support domination `W x₀ ≪ p* W` for all `x₀ : X` at any
   maximizer `p*` (for arbitrary `Y`), the KKT characterization
   `InformationTheory.channelMutualInfoReal_isMax_iff_kkt`, and exact equality on `p*.support`.
3. **Minimax / information-radius identity and explicit witnesses**: weak and strong duality
   `ENNReal.ofReal (classicalCapacity W) = ⨅ r : PMF Y, ⨆ x : X, pmfEKLDiv (W x) r`, unique
   attainment at `channelOutputPMF p* W`, exact BSC capacity
   `classicalCapacity_binarySymmetricChannel` over canonical `binarySymmetricChannel`, the `α = 1/4`
   witness `exists_bsc_classicalCapacity_witness`, and `exists_const_channel_nonunique_maximizer`.

## Main declarations

- `InformationTheory.isCompact_setOf_isProbDist`, `InformationTheory.convex_setOf_isProbDist`.
- `InformationTheory.classicalCapacity`, `InformationTheory.classicalCapacity_def`,
  `InformationTheory.channelMutualInfoReal_le_classicalCapacity`,
  `InformationTheory.classicalCapacity_eq_log_two_mul_infoCapacity`,
  `InformationTheory.channelMutualInfoReal_eq_classicalCapacity_iff_mem_optimalInputSet`,
  `InformationTheory.classicalCapacity_nonneg`, `InformationTheory.classicalCapacity_le_log_card`,
  `InformationTheory.classicalCapacity_le_log_card_output`,
  `InformationTheory.exists_isMax_channelMutualInfoReal`,
  `InformationTheory.channelOutputPMF_eq_of_isMax_channelMutualInfoReal`,
  `InformationTheory.classicalCapacity_eq_zero_iff`.
- `InformationTheory.support_le_support_channelOutputPMF_of_isMax`,
  `InformationTheory.channelMutualInfoReal_isMax_iff_kkt`,
  `InformationTheory.toReal_pmfEKLDiv_eq_channelMutualInfoReal_of_isMax`.
- `InformationTheory.ofReal_classicalCapacity_le_iInf_iSup_pmfEKLDiv`,
  `InformationTheory.classicalCapacity_eq_iInf_iSup_pmfEKLDiv`,
  `InformationTheory.eq_channelOutputPMF_of_iSup_pmfEKLDiv_le_classicalCapacity`,
  `InformationTheory.classicalCapacity_binarySymmetricChannel`,
  `InformationTheory.exists_bsc_classicalCapacity_witness`,
  `InformationTheory.exists_const_channel_nonunique_maximizer`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace InformationTheory

section ClassicalCapacity

variable {X Y : Type*}

/-- The set of real-valued probability distributions on a finite type `X` is compact. -/
theorem isCompact_setOf_isProbDist [Fintype X] :
    IsCompact {p : X → ℝ | IsProbDist p} := by
  have hEq : {p : X → ℝ | IsProbDist p} =
      Set.range (fun t : Convexity.StdSimplex ℝ X ↦ ⇑t.weights) := by
    ext p
    exact isProbDist_iff_mem_stdSimplex
  rw [hEq]
  exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ X).continuous

/-- The set of real-valued probability distributions on a finite type `X` is convex. -/
theorem convex_setOf_isProbDist [Fintype X] :
    Convex ℝ {p : X → ℝ | IsProbDist p} := by
  have hEq : {p : X → ℝ | IsProbDist p} =
      Set.range (fun t : Convexity.StdSimplex ℝ X ↦ ⇑t.weights) := by
    ext p
    exact isProbDist_iff_mem_stdSimplex
  rw [hEq]
  exact Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ X

/-- Classical single-letter capacity `C(W) = sup_{p : PMF X} I(p, W)` of a discrete channel
`W : X → PMF Y` on a finite input alphabet `X`. -/
def classicalCapacity [Fintype X] (W : DiscreteChannel X Y) : ℝ :=
  ⨆ p : PMF X, channelMutualInfoReal p W

/-- Definitional unfolding of `classicalCapacity`. -/
theorem classicalCapacity_def [Fintype X] (W : DiscreteChannel X Y) :
    classicalCapacity W = ⨆ p : PMF X, channelMutualInfoReal p W := by rfl

/-- The range of `p ↦ channelMutualInfoReal p W` is bounded above by `Real.log (Fintype.card X)`. -/
theorem bddAbove_range_channelMutualInfoReal [Fintype X] (W : DiscreteChannel X Y) :
    BddAbove (Set.range fun p : PMF X ↦ channelMutualInfoReal p W) :=
  ⟨Real.log (Fintype.card X), by rintro _ ⟨p, rfl⟩; exact channelMutualInfoReal_le_log_card p W⟩

/-- Every input distribution `p` satisfies `I(p, W) ≤ C(W)`. -/
theorem channelMutualInfoReal_le_classicalCapacity [Fintype X] (p : PMF X)
    (W : DiscreteChannel X Y) :
    channelMutualInfoReal p W ≤ classicalCapacity W :=
  le_ciSup (bddAbove_range_channelMutualInfoReal W) p

private lemma classicalCapacity_of_isEmpty [Fintype X] (h : IsEmpty X) (W : DiscreteChannel X Y) :
    classicalCapacity W = 0 := by
  have _ : IsEmpty (PMF X) := ⟨fun p ↦ h.elim p.support_nonempty.some⟩
  rw [classicalCapacity_def, iSup_of_empty']
  simp

/-- On finite input and output alphabets, `classicalCapacity W = Real.log 2 * infoCapacity W`. -/
theorem classicalCapacity_eq_log_two_mul_infoCapacity [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    classicalCapacity W = Real.log 2 * infoCapacity W := by
  by_cases hne : Nonempty X
  · have hgreat := isGreatest_range_channelMutualInfo W
    obtain ⟨p₀, hp₀_eq⟩ := hgreat.1
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    have hEqRange : (Set.range fun p : PMF X ↦ channelMutualInfoReal p W) =
        ((Real.log 2 * ·) '' (Set.range fun p : PMF X ↦ channelMutualInfo p W)) := by
      ext r
      simp only [Set.mem_range, Set.mem_image]
      exact ⟨fun ⟨p, hp⟩ ↦ ⟨_, ⟨p, rfl⟩, by
          rw [← hp, channelMutualInfoReal_eq_log_two_mul_channelMutualInfo]⟩,
        fun ⟨_, ⟨p, rfl⟩, hp⟩ ↦ ⟨p, by
          rw [← hp, channelMutualInfoReal_eq_log_two_mul_channelMutualInfo]⟩⟩
    have hgreatReal : IsGreatest (Set.range fun p : PMF X ↦ channelMutualInfoReal p W)
        (Real.log 2 * infoCapacity W) := by
      rw [hEqRange]
      refine ⟨⟨infoCapacity W, hgreat.1, rfl⟩, ?_⟩
      rintro _ ⟨r, hr, rfl⟩
      exact mul_le_mul_of_nonneg_left (hgreat.2 hr) hlog2
    rw [classicalCapacity_def]
    exact hgreatReal.csSup_eq
  · rw [classicalCapacity_of_isEmpty (not_nonempty_iff.mp hne), infoCapacity_def]
    have _ : IsEmpty (PMF X) := ⟨fun p ↦ (not_nonempty_iff.mp hne).elim p.support_nonempty.some⟩
    simp [Set.range_eq_empty]

/-- On finite input and output alphabets, an input `p : PMF X` attains `classicalCapacity W` iff
`p ∈ optimalInputSet W`. -/
theorem channelMutualInfoReal_eq_classicalCapacity_iff_mem_optimalInputSet [Fintype X] [Fintype Y]
    {p : PMF X} {W : DiscreteChannel X Y} :
    channelMutualInfoReal p W = classicalCapacity W ↔ p ∈ optimalInputSet W := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [mem_optimalInputSet_iff, channelMutualInfoReal_eq_log_two_mul_channelMutualInfo,
    classicalCapacity_eq_log_two_mul_infoCapacity, mul_right_inj' hlog2]

/-- Classical channel capacity is nonnegative. -/
theorem classicalCapacity_nonneg [Fintype X] (W : DiscreteChannel X Y) :
    0 ≤ classicalCapacity W := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    exact (channelMutualInfoReal_nonneg (PMF.pure x₀) W).trans
      (channelMutualInfoReal_le_classicalCapacity (PMF.pure x₀) W)
  · rw [classicalCapacity_of_isEmpty (not_nonempty_iff.mp hne)]

/-- Classical channel capacity is bounded above by `Real.log (Fintype.card X)`. -/
theorem classicalCapacity_le_log_card [Fintype X] (W : DiscreteChannel X Y) :
    classicalCapacity W ≤ Real.log (Fintype.card X) := by
  by_cases hne : Nonempty X
  · exact ciSup_le fun p ↦ channelMutualInfoReal_le_log_card p W
  · rw [classicalCapacity_of_isEmpty (not_nonempty_iff.mp hne),
      Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)]
    simp

/-- On finite input and output alphabets, `classicalCapacity W ≤ Real.log (Fintype.card Y)`. -/
theorem classicalCapacity_le_log_card_output [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) :
    classicalCapacity W ≤ Real.log (Fintype.card Y) := by
  by_cases hne : Nonempty X
  · exact ciSup_le fun p ↦ channelMutualInfoReal_le_log_card_output p W
  · rw [classicalCapacity_of_isEmpty (not_nonempty_iff.mp hne)]
    rcases Nat.eq_zero_or_pos (Fintype.card Y) with h0 | hpos
    · simp [h0]
    · exact Real.log_nonneg (by exact_mod_cast hpos)

/-- An input distribution attaining capacity exists whenever `X` and `Y` are finite and `X` is
nonempty. -/
theorem exists_isMax_channelMutualInfoReal [Fintype X] [Nonempty X] [Finite Y]
    (W : DiscreteChannel X Y) :
    ∃ p : PMF X, channelMutualInfoReal p W = classicalCapacity W ∧
      ∀ q : PMF X, channelMutualInfoReal q W ≤ channelMutualInfoReal p W := by
  classical
  let _ : Fintype Y := Fintype.ofFinite Y
  let g : (X → ℝ) → ℝ := fun p ↦
    (∑ y : Y, Real.negMulLog (∑ x : X, p x * (W x y).toReal)) -
      ∑ x : X, p x * pmfShannonEntropyReal (W x)
  have hg_cont : Continuous g := by
    dsimp only [g]
    refine (continuous_finsetSum Finset.univ fun y _ ↦
      Real.continuous_negMulLog.comp
        (continuous_finsetSum Finset.univ fun x _ ↦
          (continuous_apply x).mul continuous_const)).sub
      (continuous_finsetSum Finset.univ fun x _ ↦
        (continuous_apply x).mul continuous_const)
  have hg_eq : ∀ {p : X → ℝ} (hp : IsProbDist p),
      g p = channelMutualInfoReal hp.toPMF W := fun {p} hp ↦ by
    rw [channelMutualInfoReal_eq_sub_sum_pmfShannonEntropyReal, pmfShannonEntropyReal_def]
    dsimp only [g]
    congr 1
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [toReal_channelOutputPMF_apply]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hp.toReal_toPMF_apply]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hp.toReal_toPMF_apply]
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hne : ({p : X → ℝ | IsProbDist p}).Nonempty := ⟨_, isProbDist_ite_eq x₀⟩
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ :=
    isCompact_setOf_isProbDist.exists_isMaxOn hne hg_cont.continuousOn
  have hp₀ : IsProbDist p₀ := hp₀_mem
  refine ⟨hp₀.toPMF, ?_, fun q ↦ ?_⟩
  · refine le_antisymm (channelMutualInfoReal_le_classicalCapacity hp₀.toPMF W)
      (ciSup_le fun q ↦ ?_)
    have hq_mem : q.toProbDist ∈ {p : X → ℝ | IsProbDist p} := q.isProbDist_toProbDist
    have hle : g q.toProbDist ≤ g p₀ := hp₀_max hq_mem
    rw [hg_eq q.isProbDist_toProbDist, q.toPMF_toProbDist, hg_eq hp₀] at hle
    exact hle
  · have hq_mem : q.toProbDist ∈ {p : X → ℝ | IsProbDist p} := q.isProbDist_toProbDist
    have hle : g q.toProbDist ≤ g p₀ := hp₀_max hq_mem
    rwa [hg_eq q.isProbDist_toProbDist, q.toPMF_toProbDist, hg_eq hp₀] at hle

/-- **Uniqueness of the optimal output law**: any two capacity-achieving input distributions
induce the exact same channel output distribution. -/
theorem channelOutputPMF_eq_of_isMax_channelMutualInfoReal [Fintype X] {p q : PMF X}
    {W : DiscreteChannel X Y}
    (hp : ∀ r : PMF X, channelMutualInfoReal r W ≤ channelMutualInfoReal p W)
    (hq : ∀ r : PMF X, channelMutualInfoReal r W ≤ channelMutualInfoReal q W) :
    channelOutputPMF p W = channelOutputPMF q W := by
  have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by ext; norm_num
  have hpos : (0 : ℝ≥0) < 2⁻¹ := by norm_num
  set pm := p.mix hhalf q
  have hgap := channelMutualInfoReal_mix_sub_eq hpos hpos hhalf p q W
  have hhalf_coe : ((2⁻¹ : ℝ≥0) : ℝ) = 2⁻¹ := by norm_num
  change channelMutualInfoReal pm W -
      (((2⁻¹ : ℝ≥0) : ℝ) * channelMutualInfoReal p W +
        ((2⁻¹ : ℝ≥0) : ℝ) * channelMutualInfoReal q W) =
      ((2⁻¹ : ℝ≥0) : ℝ) * (pmfEKLDiv (channelOutputPMF p W) (channelOutputPMF pm W)).toReal +
      ((2⁻¹ : ℝ≥0) : ℝ) * (pmfEKLDiv (channelOutputPMF q W) (channelOutputPMF pm W)).toReal at hgap
  rw [hhalf_coe] at hgap
  have hle_p : channelMutualInfoReal pm W ≤ channelMutualInfoReal p W := hp pm
  have hle_q : channelMutualInfoReal pm W ≤ channelMutualInfoReal q W := hq pm
  have hgap_le : channelMutualInfoReal pm W -
      ((2⁻¹ : ℝ) * channelMutualInfoReal p W + (2⁻¹ : ℝ) * channelMutualInfoReal q W) ≤ 0 := by
    linarith
  have hp_tr0 : (pmfEKLDiv (channelOutputPMF p W) (channelOutputPMF pm W)).toReal = 0 := by
    have h1 := ENNReal.toReal_nonneg (a := pmfEKLDiv (channelOutputPMF p W) (channelOutputPMF pm W))
    have h2 := ENNReal.toReal_nonneg (a := pmfEKLDiv (channelOutputPMF q W) (channelOutputPMF pm W))
    linarith
  have hq_tr0 : (pmfEKLDiv (channelOutputPMF q W) (channelOutputPMF pm W)).toReal = 0 := by
    have h1 := ENNReal.toReal_nonneg (a := pmfEKLDiv (channelOutputPMF p W) (channelOutputPMF pm W))
    have h2 := ENNReal.toReal_nonneg (a := pmfEKLDiv (channelOutputPMF q W) (channelOutputPMF pm W))
    linarith
  set r := channelOutputPMF pm W
  have hp_gold := ofReal_channelMutualInfoReal_add_pmfEKLDiv_eq p W r
  have hq_gold := ofReal_channelMutualInfoReal_add_pmfEKLDiv_eq q W r
  have hpm_gold : ENNReal.ofReal (channelMutualInfoReal pm W) =
      ∑ x : X, pm x * pmfEKLDiv (W x) r := by
    simpa [r] using ofReal_channelMutualInfoReal_add_pmfEKLDiv_eq pm W r
  have hne_top : (2⁻¹ : ℝ≥0∞) * (ENNReal.ofReal (channelMutualInfoReal p W) +
        pmfEKLDiv (channelOutputPMF p W) r) +
      (2⁻¹ : ℝ≥0∞) * (ENNReal.ofReal (channelMutualInfoReal q W) +
        pmfEKLDiv (channelOutputPMF q W) r) ≠ ∞ := by
    have hcomb : (2⁻¹ : ℝ≥0∞) * (ENNReal.ofReal (channelMutualInfoReal p W) +
          pmfEKLDiv (channelOutputPMF p W) r) +
        (2⁻¹ : ℝ≥0∞) * (ENNReal.ofReal (channelMutualInfoReal q W) +
          pmfEKLDiv (channelOutputPMF q W) r) =
        ENNReal.ofReal (channelMutualInfoReal pm W) := by
      rw [hp_gold, hq_gold, hpm_gold, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [pm, PMF.mix_apply]
      have hhalf_coe : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 2⁻¹ := by norm_num
      rw [hhalf_coe]
      ring
    rw [hcomb]
    exact ENNReal.ofReal_ne_top
  have hp_ne : pmfEKLDiv (channelOutputPMF p W) r ≠ ∞ := by
    intro htop
    rw [htop, add_top, ENNReal.mul_top (by norm_num), top_add] at hne_top
    exact hne_top rfl
  have hq_ne : pmfEKLDiv (channelOutputPMF q W) r ≠ ∞ := by
    intro htop
    rw [htop, add_top, ENNReal.mul_top (by norm_num), add_top] at hne_top
    exact hne_top rfl
  have hpm_eq : channelOutputPMF p W = r :=
    (pmfEKLDiv_eq_zero_iff _ _).1 (((ENNReal.toReal_eq_zero_iff _).1 hp_tr0).resolve_right hp_ne)
  have hqm_eq : channelOutputPMF q W = r :=
    (pmfEKLDiv_eq_zero_iff _ _).1 (((ENNReal.toReal_eq_zero_iff _).1 hq_tr0).resolve_right hq_ne)
  exact hpm_eq.trans hqm_eq.symm

/-- Constant channels have zero classical capacity. -/
theorem classicalCapacity_eq_zero_of_const [Fintype X] (q : PMF Y) :
    classicalCapacity (fun _ : X ↦ q) = 0 := by
  refine le_antisymm ?_ (classicalCapacity_nonneg _)
  by_cases hne : Nonempty X
  · refine ciSup_le fun p ↦ ?_
    have h0 : channelMutualInfoReal p (fun _ : X ↦ q) = 0 :=
      (channelMutualInfoReal_eq_zero_iff p (fun _ : X ↦ q)).2 fun x _ ↦ by
        ext y
        simp only [channelOutputPMF_apply_fintype, ← Finset.sum_mul]
        have hsum1 : ∑ x : X, p x = 1 := (tsum_fintype fun x ↦ p x).symm.trans p.tsum_coe
        rw [hsum1, one_mul]
    exact h0.le
  · rw [classicalCapacity_of_isEmpty (not_nonempty_iff.mp hne)]

/-- On a finite nonempty input alphabet `X` and arbitrary `Y`, `C(W) = 0` iff `W` is constant. -/
theorem classicalCapacity_eq_zero_iff [Fintype X] [Nonempty X] (W : DiscreteChannel X Y) :
    classicalCapacity W = 0 ↔ ∃ q : PMF Y, ∀ x : X, W x = q := by
  refine ⟨fun h0 ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · let u := PMF.uniformFintype X
    have hu_le : channelMutualInfoReal u W ≤ 0 :=
      h0 ▸ channelMutualInfoReal_le_classicalCapacity u W
    have hu0 : channelMutualInfoReal u W = 0 := le_antisymm hu_le (channelMutualInfoReal_nonneg u W)
    refine ⟨channelOutputPMF u W, fun x ↦ ?_⟩
    exact (channelMutualInfoReal_eq_zero_iff u W).1 hu0 x (by simp [u])
  · rw [show W = fun _ : X ↦ q from funext hq]
    exact classicalCapacity_eq_zero_of_const q

end ClassicalCapacity

section KKTAndMinimax

variable {X Y : Type*}

private lemma klFun_le_sq_sub_one {z : ℝ} (hz : 0 ≤ z) : klFun z ≤ (z - 1) ^ 2 := by
  rw [klFun_apply]
  rcases hz.eq_or_lt with rfl | hz_pos
  · norm_num
  · have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hz_pos) hz
    linarith [show z * (z - 1) + 1 - z = (z - 1) ^ 2 by ring]

/-- **Support domination at a capacity-achieving input**: if `p` maximizes `q ↦ I(q, W)`, then
every channel slice `W x₀` (`x₀ : X`) has support contained in `(channelOutputPMF p W).support`. -/
theorem support_le_support_channelOutputPMF_of_isMax [Fintype X] {p : PMF X}
    {W : DiscreteChannel X Y}
    (hp : ∀ q : PMF X, channelMutualInfoReal q W ≤ channelMutualInfoReal p W) (x₀ : X) :
    (W x₀).support ⊆ (channelOutputPMF p W).support := by
  classical
  intro y₀ hy₀
  by_contra hy₀_not
  have hpx₀_out : channelOutputPMF p W y₀ = 0 := (PMF.apply_eq_zero_iff _ _).2 hy₀_not
  have hw0_ne : W x₀ y₀ ≠ 0 := (PMF.mem_support_iff _ _).1 hy₀
  set α : ℝ := (W x₀ y₀).toReal
  have hα_pos : 0 < α := ENNReal.toReal_pos hw0_ne ((W x₀).apply_ne_top y₀)
  have hα_le1 : α ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top ((W x₀).coe_le_one y₀)
  set M : ℝ := (channelMutualInfoReal p W + Real.negMulLog (1 - α) + 1) / α
  set t : ℝ := min (2⁻¹ : ℝ) (Real.exp (-M))
  have ht_pos : 0 < t := lt_min (by norm_num) (Real.exp_pos (-M))
  have ht_le_half : t ≤ 2⁻¹ := min_le_left _ _
  have ht_lt1 : t < 1 := lt_of_le_of_lt ht_le_half (by norm_num)
  have ht_le_exp : t ≤ Real.exp (-M) := min_le_right _ _
  have hlog_t : M ≤ -Real.log t := by
    have h := Real.log_le_log ht_pos ht_le_exp
    rw [Real.log_exp] at h
    linarith
  let a : ℝ≥0 := NNReal.mk (1 - t) (sub_nonneg.mpr ht_lt1.le)
  let b : ℝ≥0 := NNReal.mk t ht_pos.le
  have hab : a + b = 1 := NNReal.eq (by simp [a, b])
  have ha_pos : 0 < a := sub_pos.mpr ht_lt1
  have hb_pos : 0 < b := ht_pos
  let pt : PMF X := p.mix hab (PMF.pure x₀)
  let f : Y → Bool := fun y ↦ decide (y = y₀)
  have hdp : pmfEKLDiv ((W x₀).map f) ((channelOutputPMF pt W).map f) ≤
      pmfEKLDiv (W x₀) (channelOutputPMF pt W) :=
    pmfEKLDiv_map_le (W x₀) (channelOutputPMF pt W) f
  have hmap_w_t : (W x₀).map f true = W x₀ y₀ := by
    rw [PMF.map_apply, tsum_eq_single y₀]
    · simp [f]
    · intro y hy; simp [f, hy]
  have hmap_w_f : (W x₀).map f false = 1 - W x₀ y₀ := by
    have hsum : (W x₀).map f true + (W x₀).map f false = 1 := by
      simpa [Fintype.sum_bool] using ((W x₀).map f).tsum_coe
    rw [hmap_w_t] at hsum
    exact (ENNReal.sub_eq_of_eq_add_rev' ENNReal.one_ne_top hsum.symm).symm
  have hpt_out : channelOutputPMF pt W = (channelOutputPMF p W).mix hab (W x₀) := by
    rw [channelOutputPMF_mix_left hab p (PMF.pure x₀) W, channelOutputPMF_pure]
  have hpt_y₀ : channelOutputPMF pt W y₀ = (b : ℝ≥0∞) * W x₀ y₀ := by
    rw [hpt_out, PMF.mix_apply, hpx₀_out, mul_zero, zero_add]
  have hmap_pt_t : (channelOutputPMF pt W).map f true = (b : ℝ≥0∞) * W x₀ y₀ := by
    rw [PMF.map_apply, tsum_eq_single y₀]
    · simp [f, hpt_y₀]
    · intro y hy; simp [f, hy]
  have hmap_pt_f : (channelOutputPMF pt W).map f false = 1 - (b : ℝ≥0∞) * W x₀ y₀ := by
    have hsum : (channelOutputPMF pt W).map f true + (channelOutputPMF pt W).map f false = 1 := by
      simpa [Fintype.sum_bool] using ((channelOutputPMF pt W).map f).tsum_coe
    rw [hmap_pt_t] at hsum
    exact (ENNReal.sub_eq_of_eq_add_rev' ENNReal.one_ne_top hsum.symm).symm
  have hsub_bool : ((W x₀).map f).support ⊆ ((channelOutputPMF pt W).map f).support := by
    intro u _
    cases u
    · rw [PMF.mem_support_iff, hmap_pt_f, ne_eq, tsub_eq_zero_iff_le, not_le]
      have hb_lt1 : (b : ℝ≥0∞) < 1 := ENNReal.coe_lt_one_iff.mpr ht_lt1
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le ((W x₀).coe_le_one y₀)) hb_lt1
    · rw [PMF.mem_support_iff, hmap_pt_t]
      exact mul_ne_zero (ENNReal.coe_ne_zero.mpr hb_pos.ne') hw0_ne
  have hkl_bool : (pmfEKLDiv ((W x₀).map f) ((channelOutputPMF pt W).map f)).toReal =
      α * Real.log (α / (t * α)) +
        (1 - α) * Real.log ((1 - α) / (1 - t * α)) := by
    rw [toReal_pmfEKLDiv_eq_sum hsub_bool, Fintype.sum_bool, hmap_w_t, hmap_pt_t, hmap_w_f,
      hmap_pt_f]
    have h_ta_le1 : (b : ℝ≥0∞) * W x₀ y₀ ≤ 1 :=
      (mul_le_of_le_one_right zero_le ((W x₀).coe_le_one y₀)).trans
        (ENNReal.coe_le_one_iff.mpr ht_lt1.le)
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_sub_of_le ((W x₀).coe_le_one y₀) ENNReal.one_ne_top,
      ENNReal.toReal_sub_of_le h_ta_le1 ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.coe_toReal]
    rfl
  have hfalse_ge : -Real.negMulLog (1 - α) ≤ (1 - α) * Real.log ((1 - α) / (1 - t * α)) := by
    rcases (sub_nonneg.mpr hα_le1).eq_or_lt with h1 | h1
    · rw [← h1]; simp
    · have hden_pos : 0 < 1 - t * α := by nlinarith
      have hden_le1 : 1 - t * α ≤ 1 := by nlinarith
      rw [Real.log_div h1.ne' hden_pos.ne', mul_sub, Real.negMulLog]
      have hlog_np : Real.log (1 - t * α) ≤ 0 := Real.log_nonpos hden_pos.le hden_le1
      have hmul_np : (1 - α) * Real.log (1 - t * α) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h1.le hlog_np
      linarith
  have htrue_eq : α * Real.log (α / (t * α)) = α * (-Real.log t) := by
    rw [show α / (t * α) = 1 / t by field_simp, one_div, Real.log_inv]
  have hpt_x₀_ne : pmfEKLDiv (W x₀) (channelOutputPMF pt W) ≠ ∞ :=
    pmfEKLDiv_channelOutputPMF_ne_top (by
      rw [PMF.mem_support_iff, show pt x₀ = a * p x₀ + b * 1 by simp [pt, PMF.mix_apply]]
      exact ne_of_gt (lt_of_lt_of_le (by simp [ENNReal.coe_pos.mpr hb_pos]) le_add_self)) W
  have hkl_lower : channelMutualInfoReal p W + 1 ≤
      (pmfEKLDiv (W x₀) (channelOutputPMF pt W)).toReal := by
    have hmono := ENNReal.toReal_mono hpt_x₀_ne hdp
    rw [hkl_bool, htrue_eq] at hmono
    have hprod : channelMutualInfoReal p W + Real.negMulLog (1 - α) + 1 ≤ α * (-Real.log t) := by
      have h := mul_le_mul_of_nonneg_left hlog_t hα_pos.le
      rwa [show α * M = channelMutualInfoReal p W + Real.negMulLog (1 - α) + 1 by
        dsimp only [M]; field_simp [hα_pos.ne']] at h
    linarith
  have hp_sub_pt : ∀ x ∈ p.support, pmfEKLDiv (W x) (channelOutputPMF pt W) ≠ ∞ := fun x hx ↦ by
    refine pmfEKLDiv_channelOutputPMF_ne_top ?_ W
    rw [PMF.mem_support_iff] at hx ⊢
    rw [show pt x = (a : ℝ≥0∞) * p x + (b : ℝ≥0∞) * PMF.pure x₀ x by simp [pt, PMF.mix_apply]]
    intro hzero
    rw [add_eq_zero] at hzero
    exact mul_ne_zero (ENNReal.coe_ne_zero.mpr ha_pos.ne') hx hzero.1
  have hp_gold :=
    channelMutualInfoReal_le_sum_toReal_pmfEKLDiv p W (channelOutputPMF pt W) hp_sub_pt
  have hpt_expand : channelMutualInfoReal pt W =
      (1 - t) * (∑ x : X, (p x).toReal * (pmfEKLDiv (W x) (channelOutputPMF pt W)).toReal) +
        t * (pmfEKLDiv (W x₀) (channelOutputPMF pt W)).toReal := by
    rw [channelMutualInfoReal_def]
    have ha_coe : (a : ℝ) = 1 - t := rfl
    have hb_coe : (b : ℝ) = t := rfl
    have hterm : ∀ x : X, (pt x).toReal * (pmfEKLDiv (W x) (channelOutputPMF pt W)).toReal =
        (1 - t) * ((p x).toReal * (pmfEKLDiv (W x) (channelOutputPMF pt W)).toReal) +
          t * ((PMF.pure x₀ x).toReal *
            (pmfEKLDiv (W x) (channelOutputPMF pt W)).toReal) := fun x ↦ by
      rw [show pt x = (a : ℝ≥0∞) * p x + (b : ℝ≥0∞) * PMF.pure x₀ x by rfl,
        ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (p.apply_ne_top x))
          (ENNReal.mul_ne_top ENNReal.coe_ne_top ((PMF.pure x₀).apply_ne_top x)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
        ha_coe, hb_coe]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    rw [Finset.sum_eq_single x₀]
    · simp
    · intro x _ hx; simp [PMF.pure_apply, hx]
    · intro h; exact (h (Finset.mem_univ x₀)).elim
  have hgt : channelMutualInfoReal p W < channelMutualInfoReal pt W := by
    have h1 := mul_le_mul_of_nonneg_left hp_gold (sub_nonneg.mpr ht_lt1.le)
    have h2 := mul_le_mul_of_nonneg_left hkl_lower ht_pos.le
    linarith
  exact not_lt_of_ge (hp pt) hgt

/-- **Gallager–KKT optimality characterization** for discrete channel capacity: on finite
alphabets `X, Y`, `p` maximizes `q ↦ I(q, W)` iff `D(W(·|x) ‖ pW) ≤ I(p, W)` for every `x : X`. -/
theorem channelMutualInfoReal_isMax_iff_kkt [Fintype X] [Finite Y] (p : PMF X)
    (W : DiscreteChannel X Y) :
    (∀ q : PMF X, channelMutualInfoReal q W ≤ channelMutualInfoReal p W) ↔
      ∀ x : X,
        pmfEKLDiv (W x) (channelOutputPMF p W) ≤ ENNReal.ofReal (channelMutualInfoReal p W) := by
  classical
  let _ : Fintype Y := Fintype.ofFinite Y
  refine ⟨fun hp x₀ ↦ ?_, fun hkkt q ↦ ?_⟩
  · have hsub : (W x₀).support ⊆ (channelOutputPMF p W).support :=
      support_le_support_channelOutputPMF_of_isMax hp x₀
    have hfin_x₀ : pmfEKLDiv (W x₀) (channelOutputPMF p W) ≠ ∞ :=
      (pmfEKLDiv_ne_top_iff _ _).2 hsub
    rw [← ENNReal.ofReal_toReal hfin_x₀,
      ENNReal.ofReal_le_ofReal_iff (channelMutualInfoReal_nonneg p W)]
    by_contra! hlt
    set Pbar := channelOutputPMF p W
    let K : ℝ := ∑ y ∈ Finset.univ.filter (fun y ↦ Pbar y ≠ 0),
      (Pbar y).toReal * ((W x₀ y).toReal / (Pbar y).toReal - 1) ^ 2
    have hK_nn : 0 ≤ K := Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    set diff : ℝ := (pmfEKLDiv (W x₀) Pbar).toReal - channelMutualInfoReal p W
    have hdiff_pos : 0 < diff := sub_pos.mpr hlt
    set t : ℝ := min (2⁻¹ : ℝ) (diff / (2 * (K + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hdiff_pos (by positivity))
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let a : ℝ≥0 := NNReal.mk (1 - t) (sub_nonneg.mpr ht_lt1.le)
    let b : ℝ≥0 := NNReal.mk t ht_pos.le
    have hab : a + b = 1 := NNReal.eq (by simp [a, b])
    have ha_coe : (a : ℝ) = 1 - t := rfl
    have hb_coe : (b : ℝ) = t := rfl
    have ha_pos : 0 < a := sub_pos.mpr ht_lt1
    have hb_pos : 0 < b := ht_pos
    let pt : PMF X := p.mix hab (PMF.pure x₀)
    have hpt_out : channelOutputPMF pt W = Pbar.mix hab (W x₀) := by
      rw [channelOutputPMF_mix_left hab p (PMF.pure x₀) W, channelOutputPMF_pure]
    have hsub_pt : (channelOutputPMF pt W).support ⊆ Pbar.support := by
      intro y hy
      rw [hpt_out, PMF.support_mix ha_pos hb_pos hab] at hy
      rcases hy with hy | hy
      · exact hy
      · exact hsub hy
    have hpt_fin : pmfEKLDiv (channelOutputPMF pt W) Pbar ≠ ∞ :=
      (pmfEKLDiv_ne_top_iff _ _).2 hsub_pt
    have hgold := channelMutualInfoReal_add_toReal_pmfEKLDiv_eq pt W hpt_fin
    have hsum_pt : ∑ x : X, (pt x).toReal * (pmfEKLDiv (W x) Pbar).toReal =
        (1 - t) * channelMutualInfoReal p W + t * (pmfEKLDiv (W x₀) Pbar).toReal := by
      have hterm : ∀ x : X, (pt x).toReal * (pmfEKLDiv (W x) Pbar).toReal =
          (1 - t) * ((p x).toReal * (pmfEKLDiv (W x) Pbar).toReal) +
            t * ((PMF.pure x₀ x).toReal * (pmfEKLDiv (W x) Pbar).toReal) := fun x ↦ by
        rw [show pt x = (a : ℝ≥0∞) * p x + (b : ℝ≥0∞) * PMF.pure x₀ x by rfl,
          ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (p.apply_ne_top x))
            (ENNReal.mul_ne_top ENNReal.coe_ne_top ((PMF.pure x₀).apply_ne_top x)),
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
          ha_coe, hb_coe]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [← channelMutualInfoReal_def]
      congr 2
      rw [Finset.sum_eq_single x₀]
      · simp
      · intro x _ hx; simp [PMF.pure_apply, hx]
      · intro h; exact (h (Finset.mem_univ x₀)).elim
    have hkl_quad : (pmfEKLDiv (channelOutputPMF pt W) Pbar).toReal ≤ t ^ 2 * K := by
      have hsum_diff : ∑ y : Y, ((Pbar y).toReal - (channelOutputPMF pt W y).toReal) = 0 := by
        rw [Finset.sum_sub_distrib, Pbar.sum_toReal_eq_one,
          (channelOutputPMF pt W).sum_toReal_eq_one, sub_self]
      have hkl_eq : (pmfEKLDiv (channelOutputPMF pt W) Pbar).toReal =
          ∑ y : Y, if Pbar y = 0 then 0 else
            (Pbar y).toReal * klFun ((channelOutputPMF pt W y).toReal / (Pbar y).toReal) := by
        calc (pmfEKLDiv (channelOutputPMF pt W) Pbar).toReal
            = (∑ y : Y, (channelOutputPMF pt W y).toReal *
                  Real.log ((channelOutputPMF pt W y).toReal / (Pbar y).toReal)) +
              ∑ y : Y, ((Pbar y).toReal - (channelOutputPMF pt W y).toReal) := by
                rw [toReal_pmfEKLDiv_eq_sum hsub_pt, hsum_diff, add_zero]
          _ = ∑ y : Y, if Pbar y = 0 then 0 else
                (Pbar y).toReal * klFun ((channelOutputPMF pt W y).toReal / (Pbar y).toReal) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                by_cases hqy : Pbar y = 0
                · have hpty0 : channelOutputPMF pt W y = 0 :=
                    (PMF.apply_eq_zero_iff _ _).2 fun hm ↦
                      ((PMF.mem_support_iff _ _).1 (hsub_pt hm)) hqy
                  simp [hqy, hpty0]
                · have hq_pos : 0 < (Pbar y).toReal :=
                    ENNReal.toReal_pos hqy (Pbar.apply_ne_top y)
                  have hq_ne : (Pbar y).toReal ≠ 0 := hq_pos.ne'
                  simp only [hqy, ↓reduceIte, klFun_apply]
                  field_simp
                  ring
      rw [hkl_eq]
      have hterm_le : ∀ y : Y,
          (if Pbar y = 0 then 0 else
            (Pbar y).toReal * klFun ((channelOutputPMF pt W y).toReal / (Pbar y).toReal)) ≤
          if Pbar y = 0 then 0 else
            t ^ 2 * ((Pbar y).toReal * ((W x₀ y).toReal / (Pbar y).toReal - 1) ^ 2) := by
        intro y
        split_ifs with hqy
        · exact le_rfl
        · have hq_pos : 0 < (Pbar y).toReal := ENNReal.toReal_pos hqy (Pbar.apply_ne_top y)
          have hq_ne : (Pbar y).toReal ≠ 0 := hq_pos.ne'
          have hratio : (channelOutputPMF pt W y).toReal / (Pbar y).toReal - 1 =
              t * ((W x₀ y).toReal / (Pbar y).toReal - 1) := by
            have hpt_y : (channelOutputPMF pt W y).toReal =
                (1 - t) * (Pbar y).toReal + t * (W x₀ y).toReal := by
              rw [hpt_out, PMF.mix_apply,
                ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (Pbar.apply_ne_top y))
                  (ENNReal.mul_ne_top ENNReal.coe_ne_top ((W x₀).apply_ne_top y)),
                ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
                ha_coe, hb_coe]
            rw [hpt_y]
            field_simp
            ring
          have hle_kl := klFun_le_sq_sub_one
            (div_nonneg (ENNReal.toReal_nonneg (a := channelOutputPMF pt W y)) hq_pos.le)
          rw [hratio] at hle_kl
          exact (mul_le_mul_of_nonneg_left hle_kl hq_pos.le).trans_eq (by ring)
      refine (Finset.sum_le_sum fun y _ ↦ hterm_le y).trans_eq ?_
      dsimp only [K]
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs with hqy <;> simp [hqy]
    have hgt : channelMutualInfoReal p W < channelMutualInfoReal pt W := by
      have ht_K : t * K < diff := by
        have ht_le : t ≤ diff / (2 * (K + 1)) := min_le_right _ _
        have h1 : t * K ≤ diff / (2 * (K + 1)) * K :=
          mul_le_mul_of_nonneg_right ht_le hK_nn
        have h2 : diff / (2 * (K + 1)) * K < diff := by
          have hK1 : 0 < 2 * (K + 1) := by positivity
          rw [div_mul_eq_mul_div, div_lt_iff₀ hK1]
          nlinarith
        exact h1.trans_lt h2
      have ht_prod : 0 < t * (diff - t * K) := mul_pos ht_pos (sub_pos.mpr ht_K)
      linarith [show (1 - t) * channelMutualInfoReal p W + t * (pmfEKLDiv (W x₀) Pbar).toReal =
        channelMutualInfoReal p W + t * diff by dsimp only [diff]; ring]
    exact not_lt_of_ge (hp pt) hgt
  · have hfin : ∀ x ∈ q.support, pmfEKLDiv (W x) (channelOutputPMF p W) ≠ ∞ := fun x _ ↦
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkkt x)
    refine (channelMutualInfoReal_le_sum_toReal_pmfEKLDiv q W (channelOutputPMF p W) hfin).trans ?_
    calc ∑ x : X, (q x).toReal * (pmfEKLDiv (W x) (channelOutputPMF p W)).toReal
        ≤ ∑ x : X, (q x).toReal * channelMutualInfoReal p W :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (by
            have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkkt x)
            rwa [ENNReal.toReal_ofReal (channelMutualInfoReal_nonneg p W)] at h)
            ENNReal.toReal_nonneg
      _ = channelMutualInfoReal p W := by
        rw [← Finset.sum_mul, q.sum_toReal_eq_one, one_mul]

/-- At a capacity-achieving input `p`, every active symbol `x ∈ p.support` achieves equality
`(pmfEKLDiv (W x) (channelOutputPMF p W)).toReal = channelMutualInfoReal p W`. -/
theorem toReal_pmfEKLDiv_eq_channelMutualInfoReal_of_isMax [Fintype X] [Finite Y]
    {p : PMF X} {W : DiscreteChannel X Y}
    (hp : ∀ q : PMF X, channelMutualInfoReal q W ≤ channelMutualInfoReal p W)
    {x : X} (hx : x ∈ p.support) :
    (pmfEKLDiv (W x) (channelOutputPMF p W)).toReal = channelMutualInfoReal p W := by
  have hkkt := (channelMutualInfoReal_isMax_iff_kkt p W).1 hp
  have hle : ∀ y : X, (pmfEKLDiv (W y) (channelOutputPMF p W)).toReal ≤
      channelMutualInfoReal p W := fun y ↦ by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkkt y)
    rwa [ENNReal.toReal_ofReal (channelMutualInfoReal_nonneg p W)] at h
  have hdiff_nn : ∀ y : X, 0 ≤ (p y).toReal *
      (channelMutualInfoReal p W - (pmfEKLDiv (W y) (channelOutputPMF p W)).toReal) :=
    fun y ↦ mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hle y))
  have hsum0 : ∑ y : X, (p y).toReal *
      (channelMutualInfoReal p W - (pmfEKLDiv (W y) (channelOutputPMF p W)).toReal) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul,
      ← channelMutualInfoReal_def, sub_self]
  have hx_term := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hdiff_nn y).1 hsum0 x
    (Finset.mem_univ x)
  have hpx0 : (p x).toReal ≠ 0 :=
    (ENNReal.toReal_pos ((p.mem_support_iff x).1 hx) (p.apply_ne_top x)).ne'
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hx_term).resolve_left hpx0)).symm

/-- **Weak duality for channel capacity**: `C(W) ≤ inf_r sup_x D(W(·|x) ‖ r)`. -/
theorem ofReal_classicalCapacity_le_iInf_iSup_pmfEKLDiv [Fintype X] (W : DiscreteChannel X Y) :
    ENNReal.ofReal (classicalCapacity W) ≤ ⨅ r : PMF Y, ⨆ x : X, pmfEKLDiv (W x) r := by
  refine le_iInf fun r ↦ ?_
  by_cases hne : Nonempty X
  · by_cases htop : (⨆ x' : X, pmfEKLDiv (W x') r) = ∞
    · rw [htop]; exact le_top
    · rw [classicalCapacity_def, ENNReal.ofReal_le_iff_le_toReal htop]
      refine ciSup_le fun p ↦ (ENNReal.ofReal_le_iff_le_toReal htop).1 ?_
      refine (ofReal_channelMutualInfoReal_le_sum_pmfEKLDiv p W r).trans ?_
      calc ∑ x : X, p x * pmfEKLDiv (W x) r
          ≤ ∑ x : X, p x * (⨆ x' : X, pmfEKLDiv (W x') r) :=
            Finset.sum_le_sum fun x _ ↦
              mul_le_mul_of_nonneg_left (le_iSup (fun x' ↦ pmfEKLDiv (W x') r) x) zero_le
        _ = (∑ x : X, p x) * (⨆ x' : X, pmfEKLDiv (W x') r) := by rw [Finset.sum_mul]
        _ = ⨆ x' : X, pmfEKLDiv (W x') r := by
            have h1 : ∑ x : X, p x = 1 := (tsum_fintype fun x ↦ p x).symm.trans p.tsum_coe
            rw [h1, one_mul]
  · simp [classicalCapacity_of_isEmpty (not_nonempty_iff.mp hne)]

/-- **Information-radius / minimax theorem for classical channel capacity**: on finite nonempty
input and finite output alphabets,
`ENNReal.ofReal (classicalCapacity W) = ⨅ r : PMF Y, ⨆ x : X, pmfEKLDiv (W x) r`,
and the minimax radius is attained at the optimal output distribution `channelOutputPMF p* W`. -/
theorem classicalCapacity_eq_iInf_iSup_pmfEKLDiv [Fintype X] [Nonempty X] [Finite Y]
    (W : DiscreteChannel X Y) :
    ENNReal.ofReal (classicalCapacity W) = ⨅ r : PMF Y, ⨆ x : X, pmfEKLDiv (W x) r := by
  obtain ⟨p, hp_cap, hp_max⟩ := exists_isMax_channelMutualInfoReal W
  refine le_antisymm (ofReal_classicalCapacity_le_iInf_iSup_pmfEKLDiv W) ?_
  refine (iInf_le (fun r : PMF Y ↦ ⨆ x : X, pmfEKLDiv (W x) r) (channelOutputPMF p W)).trans ?_
  rw [← hp_cap]
  exact iSup_le ((channelMutualInfoReal_isMax_iff_kkt p W).1 hp_max)

/-- **Uniqueness of the minimizing minimax output distribution**: any output distribution `r`
with `⨆ x, pmfEKLDiv (W x) r ≤ ENNReal.ofReal (classicalCapacity W)` equals the unique optimal
output distribution `channelOutputPMF p W` of any capacity-achieving input `p`. -/
theorem eq_channelOutputPMF_of_iSup_pmfEKLDiv_le_classicalCapacity [Fintype X]
    {p : PMF X} {W : DiscreteChannel X Y} (hp_cap : channelMutualInfoReal p W = classicalCapacity W)
    {r : PMF Y} (hr : (⨆ x : X, pmfEKLDiv (W x) r) ≤ ENNReal.ofReal (classicalCapacity W)) :
    r = channelOutputPMF p W := by
  have hgold := ofReal_channelMutualInfoReal_add_pmfEKLDiv_eq p W r
  have hsum_le : ∑ x : X, p x * pmfEKLDiv (W x) r ≤ ENNReal.ofReal (classicalCapacity W) := by
    calc ∑ x : X, p x * pmfEKLDiv (W x) r
        ≤ ∑ x : X, p x * (⨆ x' : X, pmfEKLDiv (W x') r) :=
          Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (le_iSup (fun x' ↦ pmfEKLDiv (W x') r) x) zero_le
      _ = ⨆ x' : X, pmfEKLDiv (W x') r := by
          have h1 : ∑ x : X, p x = 1 := (tsum_fintype fun x ↦ p x).symm.trans p.tsum_coe
          rw [← Finset.sum_mul, h1, one_mul]
      _ ≤ ENNReal.ofReal (classicalCapacity W) := hr
  rw [← hgold, hp_cap] at hsum_le
  have hkl0 : pmfEKLDiv (channelOutputPMF p W) r = 0 := by
    have hle0 : pmfEKLDiv (channelOutputPMF p W) r ≤ 0 :=
      (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1
        (by simpa only [add_zero] using hsum_le)
    exact le_antisymm hle0 zero_le
  exact ((pmfEKLDiv_eq_zero_iff (channelOutputPMF p W) r).1 hkl0).symm

end KKTAndMinimax

section ClassicalWitnesses

/-- Exact natural-base capacity of the canonical binary symmetric channel
`binarySymmetricChannel α hα0 hα1`: `Real.log 2 - Real.binEntropy α`. -/
theorem classicalCapacity_binarySymmetricChannel (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    classicalCapacity (binarySymmetricChannel α hα0 hα1) = Real.log 2 - Real.binEntropy α := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [classicalCapacity_eq_log_two_mul_infoCapacity, infoCapacity_binarySymmetricChannel α hα0 hα1,
    Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two]
  field_simp

/-- **BSC capacity witness (`α = 1 / 4`)**: `0 < C(BSC(1/4)) = log 2 - h₂(1/4) < log 2`,
the uniform distribution `PMF.uniformFintype Bool` uniquely achieves capacity, and the Dirac
input `PMF.pure false` satisfies `I(PMF.pure false, BSC(1/4)) = 0`. -/
theorem exists_bsc_classicalCapacity_witness :
    ∃ (h0 : (0 : ℝ) ≤ 1 / 4) (h1 : (1 / 4 : ℝ) ≤ 1),
      0 < classicalCapacity (binarySymmetricChannel (1 / 4) h0 h1) ∧
      classicalCapacity (binarySymmetricChannel (1 / 4) h0 h1) =
        Real.log 2 - Real.binEntropy (1 / 4) ∧
      classicalCapacity (binarySymmetricChannel (1 / 4) h0 h1) < Real.log 2 ∧
      (∀ p : PMF Bool, channelMutualInfoReal p (binarySymmetricChannel (1 / 4) h0 h1) =
        classicalCapacity (binarySymmetricChannel (1 / 4) h0 h1) →
        p = PMF.uniformFintype Bool) ∧
      channelMutualInfoReal (PMF.pure false) (binarySymmetricChannel (1 / 4) h0 h1) = 0 := by
  have h0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have h1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
  set W := binarySymmetricChannel (1 / 4) h0 h1
  have hcap := classicalCapacity_binarySymmetricChannel (1 / 4) h0 h1
  set p0 := W true
  have hp0_ent : pmfShannonEntropyReal p0 = Real.binEntropy (1 / 4) := by
    have h := pmfShannonEntropyReal_binarySymmetricChannel_apply (1 / 4) h0 h1 true
    rw [Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two,
      mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne'] at h
    exact h
  have hp0_pos : 0 < Real.binEntropy (1 / 4) := by
    rw [← hp0_ent]
    refine lt_of_le_of_ne (pmfShannonEntropyReal_nonneg p0) fun heq ↦ ?_
    obtain ⟨b, hb⟩ := (pmfShannonEntropyReal_eq_zero_iff p0).1 heq.symm
    have hval := congrArg (fun r : PMF Bool ↦ r (!b)) hb
    have hval' := congrArg ENNReal.toReal hval
    cases b <;> simp [p0, W] at hval'; norm_num at hval'
  have hp0_lt : Real.binEntropy (1 / 4) < Real.log 2 := by
    rw [← hp0_ent]
    have hle := pmfShannonEntropyReal_le_log_card p0
    rw [Fintype.card_bool, Nat.cast_ofNat] at hle
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    rw [show (2 : ℝ) = (Fintype.card Bool : ℝ) by simp,
      pmfShannonEntropyReal_eq_log_card_iff] at heq
    have hval := congrArg (fun r : PMF Bool ↦ r true) heq
    simp only [p0, W, binarySymmetricChannel_apply, ↓reduceIte, PMF.uniformFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat] at hval
    have hval' := congrArg ENNReal.toReal hval
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hval'
    norm_num at hval'
  have hunif_max : ∀ p : PMF Bool, channelMutualInfoReal p W = classicalCapacity W →
      p = PMF.uniformFintype Bool := fun p hp ↦ by
    have hslice : ∀ x : Bool, pmfShannonEntropyReal (W x) = Real.binEntropy (1 / 4) := fun x ↦ by
      have h := pmfShannonEntropyReal_binarySymmetricChannel_apply (1 / 4) h0 h1 x
      rw [Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two,
        mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne'] at h
      exact h
    rw [channelMutualInfoReal_eq_sub_sum_pmfShannonEntropyReal, hcap] at hp
    simp_rw [hslice, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul] at hp
    have hent : pmfShannonEntropyReal (channelOutputPMF p W) = Real.log 2 := by linarith
    have hout : channelOutputPMF p W = PMF.uniformFintype Bool := by
      rw [show (2 : ℝ) = (Fintype.card Bool : ℝ) by simp,
        pmfShannonEntropyReal_eq_log_card_iff] at hent
      exact hent
    have htrue := congrArg (fun r : PMF Bool ↦ r true) hout
    rw [channelOutputPMF_apply_fintype, Fintype.sum_bool, PMF.uniformFintype_apply,
      Fintype.card_bool] at htrue
    have hsum : (p true).toReal + (p false).toReal = 1 := by
      simpa [Fintype.sum_bool] using p.sum_toReal_eq_one
    have htr_real := congrArg ENNReal.toReal htrue
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (p.apply_ne_top _) ((W _).apply_ne_top _))
        (ENNReal.mul_ne_top (p.apply_ne_top _) ((W _).apply_ne_top _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul] at htr_real
    simp only [W, toReal_binarySymmetricChannel_apply, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, Nat.cast_ofNat] at htr_real
    have hpt : (p true).toReal = 2⁻¹ := by linarith
    have hpf : (p false).toReal = 2⁻¹ := by linarith
    ext b
    cases b <;>
      [exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top false) (by simp)).1 (by simp [hpf]);
       exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top true) (by simp)).1 (by simp [hpt])]
  exact ⟨h0, h1, by linarith, hcap, by linarith, hunif_max, channelMutualInfoReal_pure false W⟩

/-- **Non-uniqueness of optimal input distributions**: on a constant channel `W`, two distinct
inputs (`PMF.pure false ≠ PMF.pure true`) both achieve `classicalCapacity W = 0`. -/
theorem exists_const_channel_nonunique_maximizer :
    ∃ (W : DiscreteChannel Bool Bool) (p q : PMF Bool), p ≠ q ∧
      channelMutualInfoReal p W = classicalCapacity W ∧
      channelMutualInfoReal q W = classicalCapacity W ∧ classicalCapacity W = 0 := by
  refine ⟨fun _ ↦ PMF.pure true, PMF.pure false, PMF.pure true, fun h ↦ ?_, ?_, ?_, ?_⟩
  · have := congrArg (fun r : PMF Bool ↦ r false) h
    simp [PMF.pure_apply] at this
  · simp [classicalCapacity_eq_zero_of_const]
  · simp [classicalCapacity_eq_zero_of_const]
  · exact classicalCapacity_eq_zero_of_const _

end ClassicalWitnesses

end InformationTheory
