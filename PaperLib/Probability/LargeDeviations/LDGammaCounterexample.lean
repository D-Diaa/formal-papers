module

public import PaperLib.Probability.LargeDeviations.LDGammaMetrizable

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Sharp Non-Hausdorff Counterexample on Baire Space for the Large Deviation $\Gamma$-Topology

This module constructs a sharp non-Hausdorff counterexample in the unified large deviation
$\Gamma$-convergence space `LDGammaQuotient X`, showing that the uniform positive speed lower
bound `HasUniformPosSpeedLB` used for metrizability in
`PaperLib.Probability.LargeDeviations.LDGammaMetrizable` cannot be dropped:

- On Baire space `ℕ → ℕ` (a Polish, non-locally-compact space), we construct the explicit countable
  subset `baireCounterexampleSet ⊆ LDGammaQuotient (ℕ → ℕ)` consisting of the two distinct rate
  functions `I₀ = indicatorClosed {0}`, `I₁ = 1 + I₀`, and the scaled two-point mixtures
  `(a_{m,k}, e^{-a_{m,k}} δ_0 + (1 - e^{-a_{m,k}}) δ_{y_{m,k}})` where
  `a_{m,k} = (max m k + 1)⁻¹ → 0⁺` and `y_{m,k}` equals `k` at coordinate `m` and `0` elsewhere.
- We prove that `baireCounterexampleSet` is countable (`countable_baireCounterexampleSet`) and
  cocompact-equicoercive (`isCocompactEquicoerciveLDSet_baireCounterexampleSet`), yet every open
  neighborhood of `I₀` intersects every open neighborhood of `I₁`
  (`not_t2Space_baireCounterexampleSet`), so `baireCounterexampleSet` is neither `T2Space` nor
  `MetrizableSpace` (`not_metrizableSpace_baireCounterexampleSet`,
  `exists_countable_cocompactEquicoercive_not_metrizable_baireSpace`).

## Main declarations

- `TauCeti.Probability.baireCounterexampleSet`
- `TauCeti.Probability.countable_baireCounterexampleSet`
- `TauCeti.Probability.isCocompactEquicoerciveLDSet_baireCounterexampleSet`
- `TauCeti.Probability.not_t2Space_baireCounterexampleSet`
- `TauCeti.Probability.not_metrizableSpace_baireCounterexampleSet`
- `TauCeti.Probability.exists_countable_cocompactEquicoercive_not_metrizable_baireSpace`
-/

public section

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal
open PaperLib.Probability.LargeDeviations

namespace TauCeti.Probability

section BaireCounterexample

/-- The zero sequence in Baire space `ℕ → ℕ`. -/
private def baireZero : ℕ → ℕ := fun _ ↦ 0

/-- The two-parameter escaping-and-converging sequence `y_{m, k} : ℕ → ℕ` equal to `k` at
coordinate `m` and `0` elsewhere. -/
private def baireSpike (m k : ℕ) : ℕ → ℕ := fun i ↦ if i = m then k else 0

/-- Lower rate function `I₀ = indicatorClosed {0}` on `ℕ → ℕ`. -/
private noncomputable def baireRateZero : LSCMap (ℕ → ℕ) :=
  LSCMap.indicatorClosed (C := ({baireZero} : Set (ℕ → ℕ))) isClosed_singleton

/-- Shifted rate function `I₁ = 1 + I₀` on `ℕ → ℕ` (value `1` at `0`, `⊤` elsewhere). -/
private noncomputable def baireRateOne : LSCMap (ℕ → ℕ) :=
  ⟨fun x ↦ 1 + baireRateZero x, by
    intro x c hc
    by_cases hc1 : c < 1
    · exact Eventually.of_forall fun y ↦ hc1.trans_le le_self_add
    · push Not at hc1
      have hlt : c - 1 < baireRateZero x := by
        by_contra hle
        push Not at hle
        have h1 : (1 : ℝ≥0∞) + baireRateZero x ≤ (1 : ℝ≥0∞) + (c - 1) := add_le_add_right hle 1
        rw [add_tsub_cancel_of_le hc1] at h1
        exact hc.not_ge h1
      filter_upwards [baireRateZero.lowerSemicontinuous x (c - 1) hlt] with y hy
      have hlt2 := ENNReal.add_lt_add_left ENNReal.one_ne_top hy
      rwa [add_tsub_cancel_of_le hc1] at hlt2⟩

private lemma baireRateZero_apply_zero : baireRateZero baireZero = 0 :=
  LSCMap.indicatorClosed_of_mem isClosed_singleton rfl

private lemma baireRateZero_apply_ne {x : ℕ → ℕ} (hx : x ≠ baireZero) : baireRateZero x = ⊤ :=
  LSCMap.indicatorClosed_of_notMem isClosed_singleton hx

private lemma baireRateOne_apply_zero : baireRateOne baireZero = 1 := by
  change (1 : ℝ≥0∞) + baireRateZero baireZero = 1
  rw [baireRateZero_apply_zero, add_zero]

private lemma baireRateOne_apply_ne {x : ℕ → ℕ} (hx : x ≠ baireZero) : baireRateOne x = ⊤ := by
  change (1 : ℝ≥0∞) + baireRateZero x = ⊤
  rw [baireRateZero_apply_ne hx, add_top]

/-- Positive speed parameter `a_{m, k} := (max m k + 1)⁻¹ > 0`. -/
private noncomputable def baireSpeed (m k : ℕ) : {a : ℝ // 0 < a} :=
  ⟨((max m k + 1 : ℕ) : ℝ)⁻¹, inv_pos.2 (by positivity)⟩

/-- Probability mixture `μ_{m, k} := e^{-a} δ_0 + (1 - e^{-a}) δ_{y_{m, k}}` on `ℕ → ℕ`. -/
private noncomputable def baireMixMeasure (m k : ℕ) : ProbabilityMeasure (ℕ → ℕ) :=
  let a : ℝ := (baireSpeed m k : ℝ)
  have ha : 0 < a := (baireSpeed m k).2
  have hexp_lt1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ha)
  ⟨ENNReal.ofReal (Real.exp (-a)) • Measure.dirac baireZero +
      ENNReal.ofReal (1 - Real.exp (-a)) • Measure.dirac (baireSpike m k), by
    constructor
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (sub_nonneg.2 hexp_lt1.le), add_sub_cancel,
      ENNReal.ofReal_one]⟩

private lemma baireMixMeasure_apply (m k : ℕ) {s : Set (ℕ → ℕ)} (hs : MeasurableSet s) :
    (baireMixMeasure m k : Measure (ℕ → ℕ)) s =
      ENNReal.ofReal (Real.exp (-(baireSpeed m k : ℝ))) * s.indicator 1 baireZero +
        ENNReal.ofReal (1 - Real.exp (-(baireSpeed m k : ℝ))) *
          s.indicator 1 (baireSpike m k) := by
  simp [baireMixMeasure, Measure.dirac_apply' _ hs]

/-- Explicit counterexample set on Baire space `ℕ → ℕ`: the countable subset of
`LDGammaQuotient (ℕ → ℕ)` consisting of `I₀ = indicatorClosed {0}`, `I₁ = 1 + I₀`, and the scaled
mixtures `(a_{m,k}, e^{-a_{m,k}} δ_0 + (1 - e^{-a_{m,k}}) δ_{y_{m,k}})` for `m, k : ℕ`. -/
noncomputable def baireCounterexampleSet : Set (LDGammaQuotient (ℕ → ℕ)) :=
  {ldGammaRate baireRateZero, ldGammaRate baireRateOne} ∪
    Set.range (fun p : ℕ × ℕ ↦ ldGammaMeasure (baireSpeed p.1 p.2) (baireMixMeasure p.1 p.2))

/-- `baireCounterexampleSet` is countable. -/
theorem countable_baireCounterexampleSet : baireCounterexampleSet.Countable :=
  ((Set.countable_singleton _).union (Set.countable_singleton _)).union (Set.countable_range _)

/-- `baireCounterexampleSet` is cocompact-equicoercive in `LDGammaQuotient (ℕ → ℕ)`. -/
theorem isCocompactEquicoerciveLDSet_baireCounterexampleSet :
    IsCocompactEquicoerciveLDSet baireCounterexampleSet := by
  intro M
  rcases eq_or_ne M 0 with rfl | hMne
  · exact ⟨⊥, fun _ _ _ _ ↦ bot_le⟩
  have hMpos : (0 : ℝ≥0) < M := pos_iff_ne_zero.2 hMne
  obtain ⟨N, hN⟩ := exists_nat_gt (3 * ((M : ℝ) + 2))
  let S : Finset (ℕ × ℕ) := Finset.range N ×ˢ Finset.range N
  let Kset : Set (ℕ → ℕ) := {baireZero} ∪ (fun p : ℕ × ℕ ↦ baireSpike p.1 p.2) '' (S : Set (ℕ × ℕ))
  have hKcomp : IsCompact Kset :=
    isCompact_singleton.union ((S.finite_toSet.image _).isCompact)
  refine ⟨⟨Kset, hKcomp⟩, fun w hw C hdisj ↦ ?_⟩
  have h0not : baireZero ∉ (C : Set (ℕ → ℕ)) := fun h ↦
    Set.disjoint_left.1 hdisj h (Or.inl rfl)
  rcases hw with (rfl | rfl) | ⟨⟨m, k⟩, rfl⟩
  · rw [ldGammaQuotientToSetMap_rate, infRateSetMap_def]
    refine le_iInf₂ fun x hxC ↦ ?_
    rw [baireRateZero_apply_ne (fun h ↦ h0not (h ▸ hxC))]
    exact le_top
  · rw [ldGammaQuotientToSetMap_rate, infRateSetMap_def]
    refine le_iInf₂ fun x hxC ↦ ?_
    rw [baireRateOne_apply_ne (fun h ↦ h0not (h ▸ hxC))]
    exact le_top
  · rw [ldGammaQuotientToSetMap_measure]
    by_cases hsmall : m < N ∧ k < N
    · have hspike_in : baireSpike m k ∈ Kset :=
        Or.inr ⟨(m, k), Finset.mem_product.2 ⟨Finset.mem_range.2 hsmall.1,
          Finset.mem_range.2 hsmall.2⟩, rfl⟩
      have hspikenot : baireSpike m k ∉ (C : Set (ℕ → ℕ)) := fun h ↦
        Set.disjoint_left.1 hdisj h hspike_in
      have hμ0 : (baireMixMeasure m k : Measure (ℕ → ℕ)) (C : Set (ℕ → ℕ)) = 0 := by
        rw [baireMixMeasure_apply m k C.isCompact.isClosed.measurableSet,
          Set.indicator_of_notMem h0not, Set.indicator_of_notMem hspikenot]
        simp
      rw [logMeasureSetMap_eq_top_of_measure_zero (baireSpeed m k).2 hμ0]
      exact le_top
    · have hgeN : N ≤ max m k := by
        by_contra hlt
        push Not at hlt
        exact hsmall ⟨(le_max_left m k).trans_lt hlt, (le_max_right m k).trans_lt hlt⟩
      let a : ℝ := (baireSpeed m k : ℝ)
      have ha : 0 < a := (baireSpeed m k).2
      have ha_le : a ≤ (3 * ((M : ℝ) + 2))⁻¹ := by
        have hpos : 0 < 3 * ((M : ℝ) + 2) := by positivity
        have hden : 3 * ((M : ℝ) + 2) ≤ ((max m k + 1 : ℕ) : ℝ) := by
          have : (N : ℝ) ≤ ((max m k + 1 : ℕ) : ℝ) := by exact_mod_cast (hgeN.trans (Nat.le_succ _))
          linarith
        exact inv_anti₀ hpos hden
      have haM_le1 : a * (M : ℝ) ≤ 1 := by
        have hM_nn : (0 : ℝ) ≤ (M : ℝ) := NNReal.coe_nonneg M
        have h1 : a * (M : ℝ) ≤ (3 * ((M : ℝ) + 2))⁻¹ * (M : ℝ) :=
          mul_le_mul_of_nonneg_right ha_le hM_nn
        have h2 : (3 * ((M : ℝ) + 2))⁻¹ * (M : ℝ) ≤ 1 := by
          rw [inv_mul_le_iff₀ (by positivity)]
          linarith
        exact h1.trans h2
      have hexp_ge : 1 - Real.exp (-a) ≤ Real.exp (-a * (M : ℝ)) := by
        have h1 : 1 - Real.exp (-a) ≤ a := by
          have := Real.add_one_le_exp (-a)
          linarith
        have h2 : Real.exp (a * (M : ℝ)) ≤ 3 :=
          (Real.exp_le_exp.2 haM_le1).trans Real.exp_one_lt_three.le
        have h3 : a * Real.exp (a * (M : ℝ)) ≤ 1 := by
          calc a * Real.exp (a * (M : ℝ))
              ≤ (3 * ((M : ℝ) + 2))⁻¹ * 3 :=
                mul_le_mul ha_le h2 (Real.exp_pos _).le (by positivity)
            _ ≤ 1 := by
                rw [inv_mul_le_iff₀ (by positivity)]
                linarith [NNReal.coe_nonneg M]
        have h4 : a ≤ Real.exp (-a * (M : ℝ)) := by
          rw [neg_mul, Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
          exact h3
        exact h1.trans h4
      rw [coe_le_logMeasureSetMap_iff ha _ _ hMpos]
      have hμC_le : (baireMixMeasure m k : Measure (ℕ → ℕ)) (C : Set (ℕ → ℕ)) ≤
          ENNReal.ofReal (1 - Real.exp (-a)) := by
        rw [baireMixMeasure_apply m k C.isCompact.isClosed.measurableSet,
          Set.indicator_of_notMem h0not, mul_zero, zero_add]
        by_cases hsp : baireSpike m k ∈ (C : Set (ℕ → ℕ))
        · rw [Set.indicator_of_mem hsp, Pi.one_apply, mul_one]
        · rw [Set.indicator_of_notMem hsp, mul_zero]; exact bot_le
      exact hμC_le.trans (ENNReal.ofReal_le_ofReal hexp_ge)

/-- Without a uniform positive speed lower bound, the two distinct rate-function classes
`ldGammaRate baireRateZero` and `ldGammaRate baireRateOne` in `baireCounterexampleSet` cannot be
separated by disjoint open neighborhoods. Consequently, `baireCounterexampleSet` is not
`T2Space`. -/
theorem not_t2Space_baireCounterexampleSet : ¬ T2Space baireCounterexampleSet := by
  intro hT2
  let w₀ : baireCounterexampleSet := ⟨ldGammaRate baireRateZero, Or.inl (Or.inl rfl)⟩
  let w₁ : baireCounterexampleSet := ⟨ldGammaRate baireRateOne, Or.inl (Or.inr rfl)⟩
  have hne : w₀ ≠ w₁ := by
    intro heq
    have hval := congrArg (fun u : baireCounterexampleSet ↦
      ldGammaQuotientToSetMap u.1 ({baireZero} : Compacts (ℕ → ℕ))) heq
    simp only [w₀, w₁, ldGammaQuotientToSetMap_rate, infRateSetMap_singleton,
      baireRateZero_apply_zero, baireRateOne_apply_zero] at hval
    exact zero_ne_one hval
  obtain ⟨U, V, hUopen, hVopen, hw₀U, hw₁V, hUVdisj⟩ := t2_separation hne
  have hgen : ∀ (O : Set baireCounterexampleSet) (w : baireCounterexampleSet),
      IsOpen O → w ∈ O →
      ∃ (F₁ : Finset (Set (Compacts (ℕ → ℕ)) × ℝ≥0))
        (F₂ : Finset (Set (Compacts (ℕ → ℕ)) × ℝ≥0)),
        (∀ p ∈ F₁, IsCompact p.1 ∧ w ∈ ldSubToLSCMap baireCounterexampleSet ⁻¹'
          LSCMap.gammaSubbasisUpper p.1 p.2) ∧
        (∀ p ∈ F₂, IsOpen p.1 ∧ w ∈ ldSubToLSCMap baireCounterexampleSet ⁻¹'
          LSCMap.gammaSubbasisLower p.1 p.2) ∧
        (∀ u : baireCounterexampleSet,
          (∀ p ∈ F₁, u ∈ ldSubToLSCMap baireCounterexampleSet ⁻¹'
            LSCMap.gammaSubbasisUpper p.1 p.2) →
          (∀ p ∈ F₂, u ∈ ldSubToLSCMap baireCounterexampleSet ⁻¹'
            LSCMap.gammaSubbasisLower p.1 p.2) →
          u ∈ O) := by
    intro O w hOopen hwO
    have hbasis := TopologicalSpace.isTopologicalBasis_of_subbasis
      (topologicalSpace_ldSub_eq_generateFrom baireCounterexampleSet)
    obtain ⟨T, ⟨B, ⟨hBfin, hBsub⟩, rfl⟩, hwB, hBO⟩ :=
      hbasis.mem_nhds_iff.1 (hOopen.mem_nhds hwO)
    classical
    have hB_mem : ∀ s ∈ B,
        (∃ p : Set (Compacts (ℕ → ℕ)) × ℝ≥0, IsCompact p.1 ∧
          s = ldSubToLSCMap baireCounterexampleSet ⁻¹' LSCMap.gammaSubbasisUpper p.1 p.2) ∨
        (∃ p : Set (Compacts (ℕ → ℕ)) × ℝ≥0, IsOpen p.1 ∧
          s = ldSubToLSCMap baireCounterexampleSet ⁻¹' LSCMap.gammaSubbasisLower p.1 p.2) := by
      intro s hs
      rcases hBsub hs with ⟨S, (⟨𝒜, t, h𝒜, rfl⟩ | ⟨G, t, hG, rfl⟩), rfl⟩
      · exact Or.inl ⟨(𝒜, t), h𝒜, rfl⟩
      · exact Or.inr ⟨(G, t), hG, rfl⟩
    let Bfin : Finset (Set baireCounterexampleSet) := hBfin.toFinset
    let F₁ : Finset (Set (Compacts (ℕ → ℕ)) × ℝ≥0) :=
      Bfin.biUnion fun s ↦
        if h : ∃ p : Set (Compacts (ℕ → ℕ)) × ℝ≥0, IsCompact p.1 ∧
            s = ldSubToLSCMap baireCounterexampleSet ⁻¹' LSCMap.gammaSubbasisUpper p.1 p.2
        then {Classical.choose h} else ∅
    let F₂ : Finset (Set (Compacts (ℕ → ℕ)) × ℝ≥0) :=
      Bfin.biUnion fun s ↦
        if h : ∃ p : Set (Compacts (ℕ → ℕ)) × ℝ≥0, IsCompact p.1 ∧
            s = ldSubToLSCMap baireCounterexampleSet ⁻¹' LSCMap.gammaSubbasisUpper p.1 p.2
        then ∅
        else if h₂ : ∃ p : Set (Compacts (ℕ → ℕ)) × ℝ≥0, IsOpen p.1 ∧
            s = ldSubToLSCMap baireCounterexampleSet ⁻¹' LSCMap.gammaSubbasisLower p.1 p.2
        then {Classical.choose h₂} else ∅
    refine ⟨F₁, F₂, ?_, ?_, fun u hu₁ hu₂ ↦ hBO (mem_sInter.2 fun s hs ↦ ?_)⟩
    · intro p hp
      obtain ⟨s, hsBfin, hps⟩ := Finset.mem_biUnion.1 hp
      split_ifs at hps with h
      · rw [Finset.mem_singleton] at hps; subst hps
        have hspec := Classical.choose_spec h
        exact ⟨hspec.1, hspec.2 ▸ mem_sInter.1 hwB s (hBfin.mem_toFinset.1 hsBfin)⟩
      · simp at hps
    · intro p hp
      obtain ⟨s, hsBfin, hps⟩ := Finset.mem_biUnion.1 hp
      split_ifs at hps with h h₂
      · simp at hps
      · rw [Finset.mem_singleton] at hps; subst hps
        have hspec := Classical.choose_spec h₂
        exact ⟨hspec.1, hspec.2 ▸ mem_sInter.1 hwB s (hBfin.mem_toFinset.1 hsBfin)⟩
      · simp at hps
    · have hsBfin : s ∈ Bfin := hBfin.mem_toFinset.2 hs
      by_cases h : ∃ p : Set (Compacts (ℕ → ℕ)) × ℝ≥0, IsCompact p.1 ∧
          s = ldSubToLSCMap baireCounterexampleSet ⁻¹' LSCMap.gammaSubbasisUpper p.1 p.2
      · have hpF₁ : Classical.choose h ∈ F₁ :=
          Finset.mem_biUnion.2 ⟨s, hsBfin, by simp [h]⟩
        exact (Classical.choose_spec h).2.symm ▸ hu₁ _ hpF₁
      · rcases hB_mem s hs with h₁ | h₂
        · exact (h h₁).elim
        · have hpF₂ : Classical.choose h₂ ∈ F₂ :=
            Finset.mem_biUnion.2 ⟨s, hsBfin, by simp [h, h₂]⟩
          exact (Classical.choose_spec h₂).2.symm ▸ hu₂ _ hpF₂
  obtain ⟨F₁U, F₂U, hF₁U, hF₂U, hUsub⟩ := hgen U w₀ hUopen hw₀U
  obtain ⟨F₁V, F₂V, hF₁V, hF₂V, hVsub⟩ := hgen V w₁ hVopen hw₁V
  have hF₂U_ex : ∀ p ∈ F₂U, ∃ (C : Compacts (ℕ → ℕ)) (W : Set (ℕ → ℕ)),
      IsOpen W ∧ baireZero ∈ W ∧ baireZero ∈ (C : Set (ℕ → ℕ)) ∧ (0 : ℝ≥0∞) < (p.2 : ℝ≥0∞) ∧
        ∀ y ∈ W, C ⊔ {y} ∈ p.1 := by
    intro p hp
    obtain ⟨hpOpen, hwp⟩ := hF₂U p hp
    simp only [mem_preimage, LSCMap.mem_gammaSubbasisLower_iff] at hwp
    obtain ⟨C, hC⟩ := iInf_lt_iff.1 hwp
    obtain ⟨hCp, hCw⟩ := iInf_lt_iff.1 hC
    have h0C : baireZero ∈ (C : Set (ℕ → ℕ)) := by
      by_contra hnot
      have htop : ldSubToLSCMap baireCounterexampleSet w₀ C = ⊤ := by
        rw [ldSubToLSCMap_apply, ldGammaQuotientToSetMap_rate, infRateSetMap_def]
        exact eq_top_iff.2 (le_iInf₂ fun x hxC ↦ by
          rw [baireRateZero_apply_ne (fun h ↦ hnot (h ▸ hxC))])
      rw [htop] at hCw
      exact not_top_lt hCw
    have h0lt : (0 : ℝ≥0∞) < (p.2 : ℝ≥0∞) := by
      have hzero : ldSubToLSCMap baireCounterexampleSet w₀ C = 0 := by
        rw [ldSubToLSCMap_apply, ldGammaQuotientToSetMap_rate, infRateSetMap_def, ← le_zero_iff]
        exact (iInf₂_le baireZero h0C).trans (le_of_eq baireRateZero_apply_zero)
      rwa [hzero] at hCw
    have hcont : Continuous (fun y : ℕ → ℕ ↦ C ⊔ ({y} : Compacts (ℕ → ℕ))) :=
      continuous_const.sup Compacts.continuous_singleton
    have h0eq : C ⊔ ({baireZero} : Compacts (ℕ → ℕ)) = C := by
      ext x; simp [h0C]
    have hWopen : IsOpen ((fun y : ℕ → ℕ ↦ C ⊔ ({y} : Compacts (ℕ → ℕ))) ⁻¹' p.1) :=
      hpOpen.preimage hcont
    exact ⟨C, _, hWopen, by simpa [h0eq] using hCp, h0C, h0lt, fun y hy ↦ hy⟩
  choose C_U W_U hW_Uopen h0W_U h0C_U h0lt_U hsup_U using hF₂U_ex
  have hWint_mem : (⋂ p : {p // p ∈ F₂U}, W_U p.1 p.2) ∈ 𝓝 baireZero :=
    (isOpen_iInter_of_finite fun (p : {p // p ∈ F₂U}) ↦ hW_Uopen p.1 p.2).mem_nhds
      (mem_iInter.2 fun (p : {p // p ∈ F₂U}) ↦ h0W_U p.1 p.2)
  rw [nhds_pi, Filter.mem_pi'] at hWint_mem
  obtain ⟨I, tI, htI_mem, htI_sub⟩ := hWint_mem
  let m : ℕ := I.sup id + 1
  have hm_notin : m ∉ I := fun hmI ↦ by
    have hle : m ≤ I.sup id := Finset.le_sup (f := id) hmI
    omega
  have hspike_W : ∀ k : ℕ, ∀ p (hp : p ∈ F₂U), baireSpike m k ∈ W_U p hp := by
    intro k p hp
    have hmem_pi : baireSpike m k ∈ Set.pi (I : Set ℕ) tI := by
      intro i hi
      have him : i ≠ m := fun h ↦ hm_notin (h ▸ hi)
      have h0i : baireZero i ∈ tI i := mem_of_mem_nhds (htI_mem i)
      simpa [baireSpike, baireZero, him] using h0i
    exact mem_iInter.1 (htI_sub hmem_pi) ⟨p, hp⟩
  let K_all : Set (ℕ → ℕ) :=
    (⋃ p ∈ F₁U, ⋃ C ∈ p.1, (C : Set (ℕ → ℕ))) ∪
      (⋃ p ∈ F₁V, ⋃ C ∈ p.1, (C : Set (ℕ → ℕ)))
  have hK_all_comp : IsCompact K_all :=
    (F₁U.isCompact_biUnion fun p hp ↦
        Compacts.isCompact_biUnion_coe_of_isCompact (hF₁U p hp).1).union
      (F₁V.isCompact_biUnion fun p hp ↦
        Compacts.isCompact_biUnion_coe_of_isCompact (hF₁V p hp).1)
  have hcoord_fin : ((fun z : ℕ → ℕ ↦ z m) '' K_all).Finite :=
    (hK_all_comp.image (continuous_apply m)).finite_of_discrete
  let k : ℕ := hcoord_fin.toFinset.sup id + 1
  have hspike_not_K : baireSpike m k ∉ K_all := by
    intro hmem
    have hkm : k ∈ hcoord_fin.toFinset :=
      hcoord_fin.mem_toFinset.2 ⟨baireSpike m k, hmem, by simp [baireSpike]⟩
    have hle : k ≤ hcoord_fin.toFinset.sup id := Finset.le_sup (f := id) hkm
    omega
  let u : baireCounterexampleSet :=
    ⟨ldGammaMeasure (baireSpeed m k) (baireMixMeasure m k), Or.inr ⟨(m, k), rfl⟩⟩
  have huU : u ∈ U := by
    refine hUsub u (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · simp only [mem_preimage, LSCMap.mem_gammaSubbasisUpper_iff]
      rw [LSCMap.coe_lt_biInf_iff_of_isCompact (hF₁U p hp).1]
      intro C hCp
      have h0C : baireZero ∉ (C : Set (ℕ → ℕ)) := by
        intro h0
        have hlt := (hF₁U p hp).2
        simp only [mem_preimage, LSCMap.mem_gammaSubbasisUpper_iff] at hlt
        have hle := hlt.trans_le (iInf₂_le C hCp)
        have hzero : ldSubToLSCMap baireCounterexampleSet w₀ C = 0 := by
          rw [ldSubToLSCMap_apply, ldGammaQuotientToSetMap_rate, infRateSetMap_def, ← le_zero_iff]
          exact (iInf₂_le baireZero h0).trans (le_of_eq baireRateZero_apply_zero)
        rw [hzero] at hle
        exact not_lt_zero hle
      have hspC : baireSpike m k ∉ (C : Set (ℕ → ℕ)) := fun h ↦
        hspike_not_K (Or.inl (mem_biUnion hp (mem_biUnion hCp h)))
      have hμ0 : (baireMixMeasure m k : Measure (ℕ → ℕ)) (C : Set (ℕ → ℕ)) = 0 := by
        rw [baireMixMeasure_apply m k C.isCompact.isClosed.measurableSet,
          Set.indicator_of_notMem h0C, Set.indicator_of_notMem hspC]
        simp
      rw [ldSubToLSCMap_apply, ldGammaQuotientToSetMap_measure,
        logMeasureSetMap_eq_top_of_measure_zero (baireSpeed m k).2 hμ0]
      exact ENNReal.coe_lt_top
    · simp only [mem_preimage, LSCMap.mem_gammaSubbasisLower_iff]
      let D : Compacts (ℕ → ℕ) := C_U p hp ⊔ {baireSpike m k}
      have hDp : D ∈ p.1 := hsup_U p hp (baireSpike m k) (hspike_W k p hp)
      have hμ1 : (baireMixMeasure m k : Measure (ℕ → ℕ)) (D : Set (ℕ → ℕ)) = 1 := by
        rw [baireMixMeasure_apply m k D.isCompact.isClosed.measurableSet,
          Set.indicator_of_mem (Or.inl (h0C_U p hp)),
          Set.indicator_of_mem (Or.inr rfl), Pi.one_apply, Pi.one_apply, mul_one, mul_one]
        have hexp_lt1 : Real.exp (-(baireSpeed m k : ℝ)) < 1 :=
          Real.exp_lt_one_iff.2 (neg_lt_zero.2 (baireSpeed m k).2)
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (sub_nonneg.2 hexp_lt1.le),
          add_sub_cancel, ENNReal.ofReal_one]
      have h0D : ldSubToLSCMap baireCounterexampleSet u D = 0 := by
        rw [ldSubToLSCMap_apply, ldGammaQuotientToSetMap_measure]
        exact logMeasureSetMap_eq_zero_of_measure_eq_one _ hμ1
      exact (iInf₂_le D hDp).trans_lt (h0D ▸ h0lt_U p hp)
  have huV : u ∈ V := by
    refine hVsub u (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · simp only [mem_preimage, LSCMap.mem_gammaSubbasisUpper_iff]
      rw [LSCMap.coe_lt_biInf_iff_of_isCompact (hF₁V p hp).1]
      intro C hCp
      have hspC : baireSpike m k ∉ (C : Set (ℕ → ℕ)) := fun h ↦
        hspike_not_K (Or.inr (mem_biUnion hp (mem_biUnion hCp h)))
      have hw₁C : (p.2 : ℝ≥0∞) < ldSubToLSCMap baireCounterexampleSet w₁ C := by
        have hlt := (hF₁V p hp).2
        simp only [mem_preimage, LSCMap.mem_gammaSubbasisUpper_iff] at hlt
        exact hlt.trans_le (iInf₂_le C hCp)
      rw [ldSubToLSCMap_apply, ldGammaQuotientToSetMap_measure]
      by_cases h0C : baireZero ∈ (C : Set (ℕ → ℕ))
      · have hμC : (baireMixMeasure m k : Measure (ℕ → ℕ)) (C : Set (ℕ → ℕ)) =
            ENNReal.ofReal (Real.exp (-(baireSpeed m k : ℝ))) := by
          rw [baireMixMeasure_apply m k C.isCompact.isClosed.measurableSet,
            Set.indicator_of_mem h0C, Set.indicator_of_notMem hspC, Pi.one_apply,
            mul_one, mul_zero, add_zero]
        have hl1 : logMeasureSetMap (baireSpeed m k : ℝ) (baireMixMeasure m k) C = 1 := by
          rw [logMeasureSetMap_eq_ofReal (baireSpeed m k).2
            (hμC ▸ (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne') (measure_ne_top _ _), hμC,
            ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
          have h1 : -((baireSpeed m k : ℝ)⁻¹ * -(baireSpeed m k : ℝ)) = 1 := by
            field_simp [(baireSpeed m k).2.ne']
          rw [h1, ENNReal.ofReal_one]
        have hw₁_eq : ldSubToLSCMap baireCounterexampleSet w₁ C = 1 := by
          rw [ldSubToLSCMap_apply, ldGammaQuotientToSetMap_rate, infRateSetMap_def]
          refine le_antisymm ((iInf₂_le baireZero h0C).trans (le_of_eq baireRateOne_apply_zero))
            (le_iInf₂ fun x _ ↦ ?_)
          by_cases hx : x = baireZero
          · rw [hx, baireRateOne_apply_zero]
          · rw [baireRateOne_apply_ne hx]; exact le_top
        rwa [hl1, ← hw₁_eq]
      · have hμ0 : (baireMixMeasure m k : Measure (ℕ → ℕ)) (C : Set (ℕ → ℕ)) = 0 := by
          rw [baireMixMeasure_apply m k C.isCompact.isClosed.measurableSet,
            Set.indicator_of_notMem h0C, Set.indicator_of_notMem hspC]
          simp
        rw [logMeasureSetMap_eq_top_of_measure_zero (baireSpeed m k).2 hμ0]
        exact ENNReal.coe_lt_top
    · simp only [mem_preimage, LSCMap.mem_gammaSubbasisLower_iff]
      have hwp := (hF₂V p hp).2
      simp only [mem_preimage, LSCMap.mem_gammaSubbasisLower_iff] at hwp
      obtain ⟨D, hD⟩ := iInf_lt_iff.1 hwp
      obtain ⟨hDp, hDw⟩ := iInf_lt_iff.1 hD
      have h0D : baireZero ∈ (D : Set (ℕ → ℕ)) := by
        by_contra hnot
        have htop : ldSubToLSCMap baireCounterexampleSet w₁ D = ⊤ := by
          rw [ldSubToLSCMap_apply, ldGammaQuotientToSetMap_rate, infRateSetMap_def]
          exact eq_top_iff.2 (le_iInf₂ fun x hxD ↦ by
            rw [baireRateOne_apply_ne (fun h ↦ hnot (h ▸ hxD))])
        rw [htop] at hDw
        exact not_top_lt hDw
      have h1lt : (1 : ℝ≥0∞) < (p.2 : ℝ≥0∞) := by
        have hw₁_eq : ldSubToLSCMap baireCounterexampleSet w₁ D = 1 := by
          rw [ldSubToLSCMap_apply, ldGammaQuotientToSetMap_rate, infRateSetMap_def]
          refine le_antisymm ((iInf₂_le baireZero h0D).trans (le_of_eq baireRateOne_apply_zero))
            (le_iInf₂ fun x _ ↦ ?_)
          by_cases hx : x = baireZero
          · rw [hx, baireRateOne_apply_zero]
          · rw [baireRateOne_apply_ne hx]; exact le_top
        rwa [hw₁_eq] at hDw
      have hμD_ge : ENNReal.ofReal (Real.exp (-(baireSpeed m k : ℝ) * (1 : ℝ≥0))) ≤
          (baireMixMeasure m k : Measure (ℕ → ℕ)) (D : Set (ℕ → ℕ)) := by
        rw [baireMixMeasure_apply m k D.isCompact.isClosed.measurableSet,
          Set.indicator_of_mem h0D, Pi.one_apply, mul_one]
        simp
      have hle1 : ldSubToLSCMap baireCounterexampleSet u D ≤ (1 : ℝ≥0∞) := by
        rw [ldSubToLSCMap_apply, ldGammaQuotientToSetMap_measure]
        exact (logMeasureSetMap_le_coe_iff (baireSpeed m k).2 _ D 1).2 hμD_ge
      exact (iInf₂_le D hDp).trans_lt (hle1.trans_lt h1lt)
  exact Set.disjoint_left.1 hUVdisj huU huV

/-- `baireCounterexampleSet` is not metrizable (`¬ TopologicalSpace.MetrizableSpace`). -/
theorem not_metrizableSpace_baireCounterexampleSet :
    ¬ TopologicalSpace.MetrizableSpace baireCounterexampleSet := fun hmet ↦ by
  have : T2Space baireCounterexampleSet :=
    @TopologicalSpace.t2Space_of_metrizableSpace _ _ hmet
  exact not_t2Space_baireCounterexampleSet this

/-- Bundled non-Hausdorff counterexample on Baire space `ℕ → ℕ`: there exists a countable
cocompact-equicoercive subset `E ⊆ LDGammaQuotient (ℕ → ℕ)` that is neither `T2Space` nor
`MetrizableSpace`. -/
theorem exists_countable_cocompactEquicoercive_not_metrizable_baireSpace :
    ∃ E : Set (LDGammaQuotient (ℕ → ℕ)),
      E.Countable ∧ IsCocompactEquicoerciveLDSet E ∧
        ¬ T2Space E ∧ ¬ TopologicalSpace.MetrizableSpace E :=
  ⟨baireCounterexampleSet, countable_baireCounterexampleSet,
    isCocompactEquicoerciveLDSet_baireCounterexampleSet,
    not_t2Space_baireCounterexampleSet,
    not_metrizableSpace_baireCounterexampleSet⟩

end BaireCounterexample

end TauCeti.Probability
