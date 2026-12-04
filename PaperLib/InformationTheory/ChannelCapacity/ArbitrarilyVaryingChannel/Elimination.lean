module

public import PaperLib.InformationTheory.ChannelCapacity.ArbitrarilyVaryingChannel.Basic
public import PaperLib.InformationTheory.ChannelCapacity.ArbitrarilyVaryingChannel.CodingTools

import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
import PaperLib.Topology.FixedPoint.KyFanEquilibrium
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Minimax Capacity and Ahlswede Elimination for Arbitrarily Varying Channels

This module develops the single-letter minimax capacity and Ahlswede codebook-elimination
machinery for discrete memoryless arbitrarily varying channels (AVCs):
1. **Single-letter minimax capacity**: `minAvgChannelCapacity W := ⨅ q, C(W_q)`, compact simplex
   attainment of a worst-case state distribution $q^*$, existence of a Ky Fan minimax equilibrium
   input distribution $p^*$ achieving $I(p^*; W_q) \ge \min_{q'} C(W_{q'})$ for all $q$, and strict
   positivity $\min_q C(W_q) > 0$ for every non-symmetrizable AVC.
2. **Finite-product concentration bounds**: Hoeffding and empirical-type deviation inequalities
   used to bound threshold-decoder miss probability and Ahlswede codebook-elimination tails.
3. **Threshold mutual-information random coding and Ahlswede elimination**: uniform ensemble error
   bound for the threshold decoder `threshDecoder` over all state sequences $s \in S^n$, and
   Ahlswede's elimination theorem `exists_ahlswede_codebook_tuple` extracting $K \le n^2$
   deterministic block codes whose $K$-codebook average error is uniformly small for every
   $s \in S^n$.

## Main declarations

- `PaperLib.InformationTheory.minAvgChannelCapacity`,
  `PaperLib.InformationTheory.minAvgChannelCapacity_def`,
  `PaperLib.InformationTheory.minAvgChannelCapacity_le_infoCapacity_avgChannel`,
  `PaperLib.InformationTheory.minAvgChannelCapacity_nonneg`,
  `PaperLib.InformationTheory.avcAvgCapacity_le_minAvgChannelCapacity`: single-letter minimax
  capacity and compound-channel upper bound.
- `PaperLib.InformationTheory.isLeast_range_infoCapacity_avgChannel`,
  `PaperLib.InformationTheory.exists_minimax_input_pmf`,
  `PaperLib.InformationTheory.minAvgChannelCapacity_pos_of_not_isSymmetrizable`: simplex
  attainment, Ky Fan minimax input distribution, and strict positivity for non-symmetrizable AVCs.
- `PaperLib.InformationTheory.pi_sum_abs_sub_prob_le_hoeffding`: two-sided Hoeffding inequality on
  finite product PMFs.
- `PaperLib.InformationTheory.threshDecoder`, `PaperLib.InformationTheory.threshDecoder_def`,
  `PaperLib.InformationTheory.sum_pi_avcStateAvgBlockError_threshDecoder_le`,
  `PaperLib.InformationTheory.exists_ahlswede_codebook_tuple`: threshold mutual-information
  decoder, uniform random-coding ensemble error bound, and Ahlswede codebook elimination.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal
open InformationTheory

namespace PaperLib.InformationTheory

/-! ### Single-letter minimax capacity and Ky Fan minimax input distribution -/

section MinimaxCapacity

variable {X Y S : Type*}

private def probSimplex (α : Type*) [Fintype α] : Set (α → ℝ) :=
  {w : α → ℝ | (∀ a, 0 ≤ w a) ∧ ∑ a : α, w a = 1}

private lemma isCompact_probSimplex (α : Type*) [Fintype α] : IsCompact (probSimplex α) := by
  have h_eq : probSimplex α =
      (⋂ a : α, {w : α → ℝ | 0 ≤ w a}) ∩ {w : α → ℝ | ∑ a : α, w a = 1} := by
    ext w; simp [probSimplex]
  exact isCompact_Icc.of_isClosed_subset
    (h_eq ▸ (isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)).inter
      (isClosed_eq (by fun_prop) continuous_const))
    fun w ⟨hw0, hw1⟩ ↦
      ⟨hw0, fun a ↦ (Finset.single_le_sum (fun a' _ ↦ hw0 a') (Finset.mem_univ a)).trans_eq hw1⟩

private lemma convex_probSimplex (α : Type*) [Fintype α] : Convex ℝ (probSimplex α) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun x ↦ add_nonneg (mul_nonneg ha (hu.1 x)) (mul_nonneg hb (hv.1 x)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hu.2, hv.2, mul_one, hab]

private def pmfToVec {α : Type*} (p : PMF α) : α → ℝ :=
  fun a ↦ (p a).toReal

private lemma pmfToVec_mem {α : Type*} [Fintype α] (p : PMF α) : pmfToVec p ∈ probSimplex α :=
  ⟨fun _ ↦ ENNReal.toReal_nonneg, p.sum_toReal_eq_one⟩

private lemma probSimplex_nonempty (α : Type*) [Fintype α] [Nonempty α] :
    (probSimplex α).Nonempty :=
  ⟨pmfToVec (PMF.uniformFintype α), pmfToVec_mem _⟩

private def vecToPMF {α : Type*} [Fintype α] {w : α → ℝ} (hw : w ∈ probSimplex α) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw.1 a), hw.2, ENNReal.ofReal_one])

private lemma pmfToVec_vecToPMF {α : Type*} [Fintype α] {w : α → ℝ} (hw : w ∈ probSimplex α) :
    pmfToVec (vecToPMF hw) = w := by
  funext a; simp only [pmfToVec, vecToPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw.1 a)]

private lemma pmfToVec_mix {α : Type*} {a b : ℝ≥0} (hab : a + b = 1) (p q : PMF α) :
    pmfToVec (p.mix hab q) = (a : ℝ) • pmfToVec p + (b : ℝ) • pmfToVec q := by
  funext x
  have hpa : (a : ℝ≥0∞) * p x ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top p x)
  have hqb : (b : ℝ≥0∞) * q x ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top q x)
  simp only [pmfToVec, PMF.mix_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ENNReal.toReal_add hpa hqb, ENNReal.toReal_mul, ENNReal.coe_toReal]

/-- Single-letter minimax capacity $\min_{q \in \mathrm{PMF}\,S} C(W_q)$ of an AVC
`W : AVC X Y S`, defined as the infimum of `infoCapacity (avgChannel W q)` over all state
distributions `q : PMF S`. -/
def minAvgChannelCapacity [Fintype X] [Fintype Y] (W : AVC X Y S) : ℝ :=
  sInf (Set.range fun q : PMF S ↦ infoCapacity (avgChannel W q))

/-- Definitional unfolding of `minAvgChannelCapacity`. -/
lemma minAvgChannelCapacity_def [Fintype X] [Fintype Y] (W : AVC X Y S) :
    minAvgChannelCapacity W = sInf (Set.range fun q : PMF S ↦ infoCapacity (avgChannel W q)) := by
  rfl

private lemma infoCapacity_nonneg_of_fintype [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) :
    0 ≤ infoCapacity W := by
  by_cases hX : Nonempty X
  · exact infoCapacity_nonneg W
  · rw [infoCapacity_def]
    have hempty : (Set.range fun p : PMF X ↦ channelMutualInfo p W) = ∅ := by
      ext r; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
      intro p _
      obtain ⟨x, _⟩ := p.support_nonempty
      exact hX ⟨x⟩
    rw [hempty, Real.sSup_empty]

private lemma bddBelow_range_infoCapacity_avgChannel [Fintype X] [Fintype Y]
    (W : AVC X Y S) : BddBelow (Set.range fun q : PMF S ↦ infoCapacity (avgChannel W q)) :=
  ⟨0, by rintro _ ⟨q, rfl⟩; exact infoCapacity_nonneg_of_fintype (avgChannel W q)⟩

/-- For every state distribution `q : PMF S`,
`minAvgChannelCapacity W ≤ infoCapacity (avgChannel W q)`. -/
theorem minAvgChannelCapacity_le_infoCapacity_avgChannel [Fintype X] [Fintype Y]
    (W : AVC X Y S) (q : PMF S) :
    minAvgChannelCapacity W ≤ infoCapacity (avgChannel W q) :=
  csInf_le (bddBelow_range_infoCapacity_avgChannel W) ⟨q, rfl⟩

/-- Nonnegativity of `minAvgChannelCapacity W`. -/
theorem minAvgChannelCapacity_nonneg [Fintype X] [Fintype Y] [Nonempty S]
    (W : AVC X Y S) : 0 ≤ minAvgChannelCapacity W :=
  le_csInf (Set.range_nonempty _) fun _ ⟨q, hq⟩ ↦
    hq ▸ infoCapacity_nonneg_of_fintype (avgChannel W q)

/-- Compound-channel upper bound `avcAvgCapacity W ≤ minAvgChannelCapacity W`. -/
theorem avcAvgCapacity_le_minAvgChannelCapacity [Fintype X] [Fintype Y] [Finite S] [Nonempty S]
    (W : AVC X Y S) : avcAvgCapacity W ≤ minAvgChannelCapacity W :=
  le_csInf (Set.range_nonempty _) fun _ ⟨q, hq⟩ ↦
    hq ▸ avcAvgCapacity_le_infoCapacity_avgChannel W q

private def avgMutualInfoVec [Fintype X] [Fintype Y] [Fintype S] (W : AVC X Y S)
    (u : X → ℝ) (v : S → ℝ) : ℝ :=
  ((∑ y : Y, Real.negMulLog (∑ x : X, u x * ∑ s : S, v s * (W x s y).toReal)) -
    ∑ x : X, u x * ∑ y : Y, Real.negMulLog (∑ s : S, v s * (W x s y).toReal)) / Real.log 2

private lemma continuous_sum_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i : ι, f i a) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun a ↦ ∑ i ∈ s, f i a) := fun s ↦
    Finset.induction_on s continuous_const fun i s hi ih ↦ by
      have hadd : Continuous (fun a ↦ f i a + ∑ j ∈ s, f j a) := (hf i).add ih
      simpa only [Finset.sum_insert hi] using hadd
  exact h Finset.univ

private lemma continuous_avgMutualInfoVec [Fintype X] [Fintype Y] [Fintype S] (W : AVC X Y S) :
    Continuous (fun z : (X → ℝ) × (S → ℝ) ↦ avgMutualInfoVec W z.1 z.2) := by
  have hinner : ∀ (x : X) (y : Y),
      Continuous (fun z : (X → ℝ) × (S → ℝ) ↦ ∑ s : S, z.2 s * (W x s y).toReal) :=
    fun x y ↦ continuous_sum_univ fun s ↦
      ((continuous_apply s).comp continuous_snd).mul continuous_const
  have h1 : Continuous (fun z : (X → ℝ) × (S → ℝ) ↦
      ∑ y : Y, Real.negMulLog (∑ x : X, z.1 x * ∑ s : S, z.2 s * (W x s y).toReal)) :=
    continuous_sum_univ fun y ↦ Real.continuous_negMulLog.comp
      (continuous_sum_univ fun x ↦ ((continuous_apply x).comp continuous_fst).mul (hinner x y))
  have h2 : Continuous (fun z : (X → ℝ) × (S → ℝ) ↦
      ∑ x : X, z.1 x * ∑ y : Y, Real.negMulLog (∑ s : S, z.2 s * (W x s y).toReal)) :=
    continuous_sum_univ fun x ↦ ((continuous_apply x).comp continuous_fst).mul
      (continuous_sum_univ fun y ↦ Real.continuous_negMulLog.comp (hinner x y))
  exact (h1.sub h2).div_const (Real.log 2)

private lemma continuous_avgMutualInfoVec_left [Fintype X] [Fintype Y] [Fintype S]
    (W : AVC X Y S) (v : S → ℝ) :
    Continuous (fun u : X → ℝ ↦ avgMutualInfoVec W u v) := by
  have h1 : Continuous (fun u : X → ℝ ↦
      ∑ y : Y, Real.negMulLog (∑ x : X, u x * ∑ s : S, v s * (W x s y).toReal)) :=
    continuous_sum_univ fun y ↦ Real.continuous_negMulLog.comp
      (continuous_sum_univ fun x ↦ (continuous_apply x).mul continuous_const)
  have h2 : Continuous (fun u : X → ℝ ↦
      ∑ x : X, u x * ∑ y : Y, Real.negMulLog (∑ s : S, v s * (W x s y).toReal)) :=
    continuous_sum_univ fun x ↦ (continuous_apply x).mul continuous_const
  exact (h1.sub h2).div_const (Real.log 2)

private lemma continuous_avgMutualInfoVec_right [Fintype X] [Fintype Y] [Fintype S]
    (W : AVC X Y S) (u : X → ℝ) :
    Continuous (fun v : S → ℝ ↦ avgMutualInfoVec W u v) := by
  have hinner : ∀ (x : X) (y : Y),
      Continuous (fun v : S → ℝ ↦ ∑ s : S, v s * (W x s y).toReal) :=
    fun x y ↦ continuous_sum_univ fun s ↦ (continuous_apply s).mul continuous_const
  have h1 : Continuous (fun v : S → ℝ ↦
      ∑ y : Y, Real.negMulLog (∑ x : X, u x * ∑ s : S, v s * (W x s y).toReal)) :=
    continuous_sum_univ fun y ↦ Real.continuous_negMulLog.comp
      (continuous_sum_univ fun x ↦ continuous_const.mul (hinner x y))
  have h2 : Continuous (fun v : S → ℝ ↦
      ∑ x : X, u x * ∑ y : Y, Real.negMulLog (∑ s : S, v s * (W x s y).toReal)) :=
    continuous_sum_univ fun x ↦
      continuous_const.mul (continuous_sum_univ fun y ↦ Real.continuous_negMulLog.comp (hinner x y))
  exact (h1.sub h2).div_const (Real.log 2)

private lemma avgMutualInfoVec_pmfToVec [Fintype X] [Fintype Y] [Fintype S] (W : AVC X Y S)
    (p : PMF X) (q : PMF S) :
    avgMutualInfoVec W (pmfToVec p) (pmfToVec q) = channelMutualInfo p (avgChannel W q) := by
  dsimp [avgMutualInfoVec, pmfToVec]
  rw [channelMutualInfo_def]; simp_rw [pmfShannonEntropyReal_def]
  have hcol : ∀ x : X, (∑ y : Y, Real.negMulLog (∑ s : S, (q s).toReal * (W x s y).toReal)) =
      ∑ y : Y, Real.negMulLog ((avgChannel W q x y).toReal) := fun x ↦
    Finset.sum_congr rfl fun y _ ↦ by rw [toReal_avgChannel_apply]
  have hout : ∀ y : Y,
      (∑ x : X, (p x).toReal * ∑ s : S, (q s).toReal * (W x s y).toReal) =
        (channelOutputPMF p (avgChannel W q) y).toReal := fun y ↦ by
    rw [toReal_channelOutputPMF_apply]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [toReal_avgChannel_apply]
  simp_rw [hcol, hout]

/-- Compact simplex attainment of `minAvgChannelCapacity W`: there exists a worst-case state
distribution `qStar : PMF S` achieving
`infoCapacity (avgChannel W qStar) = minAvgChannelCapacity W`. -/
theorem isLeast_range_infoCapacity_avgChannel [Fintype X] [Fintype Y] [Finite S] [Nonempty S]
    (W : AVC X Y S) :
    IsLeast (Set.range fun q : PMF S ↦ infoCapacity (avgChannel W q))
      (minAvgChannelCapacity W) := by
  classical
  have _ : Fintype S := Fintype.ofFinite S
  by_cases hX : Nonempty X
  · let KX := probSimplex X; let KS := probSimplex S
    have huc : UniformContinuousOn (fun z : (X → ℝ) × (S → ℝ) ↦ avgMutualInfoVec W z.1 z.2)
        (KX ×ˢ KS) :=
      ((isCompact_probSimplex X).prod (isCompact_probSimplex S)).uniformContinuousOn_of_continuous
        (continuous_avgMutualInfoVec W).continuousOn
    let g : (S → ℝ) → ℝ := fun v ↦ sSup ((fun u ↦ avgMutualInfoVec W u v) '' KX)
    have hg_eq : ∀ q : PMF S, g (pmfToVec q) = infoCapacity (avgChannel W q) := fun q ↦ by
      dsimp only [g]; rw [infoCapacity_def]; congr 1
      ext r; simp only [Set.mem_image, Set.mem_range]; constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨vecToPMF hu, by
          rw [← avgMutualInfoVec_pmfToVec W (vecToPMF hu) q, pmfToVec_vecToPMF]⟩
      · rintro ⟨p, rfl⟩; exact ⟨pmfToVec p, pmfToVec_mem p, avgMutualInfoVec_pmfToVec W p q⟩
    have hg_bdd : ∀ v : S → ℝ, BddAbove ((fun u ↦ avgMutualInfoVec W u v) '' KX) := fun v ↦
      ((isCompact_probSimplex X).image_of_continuousOn
        (continuous_avgMutualInfoVec_left W v).continuousOn).bddAbove
    have hg_cont : ContinuousOn g KS := by
      rw [Metric.continuousOn_iff]; intro v₀ hv₀ ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
      refine ⟨δ, hδ_pos, fun v hv hdist ↦ ?_⟩
      have hle_dir : ∀ v₁ ∈ KS, ∀ v₂ ∈ KS, dist v₁ v₂ < δ → g v₁ ≤ g v₂ + ε / 2 :=
        fun v₁ hv₁ v₂ hv₂ hd ↦ by
          refine csSup_le ((probSimplex_nonempty X).image _) ?_
          rintro _ ⟨u, hu, rfl⟩
          have hdz : dist (u, v₁) (u, v₂) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hd
          have habs := abs_lt.mp (Real.dist_eq _ _ ▸ hδ (u, v₁) ⟨hu, hv₁⟩ (u, v₂) ⟨hu, hv₂⟩ hdz)
          linarith [le_csSup (hg_bdd v₂) ⟨u, hu, rfl⟩]
      have h1 := hle_dir v hv v₀ hv₀ hdist
      have h2 := hle_dir v₀ hv₀ v hv (dist_comm v v₀ ▸ hdist)
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    obtain ⟨vStar, hvStar, hvStar_min⟩ :=
      (isCompact_probSimplex S).exists_isMinOn (probSimplex_nonempty S) hg_cont
    let qStar := vecToPMF hvStar
    have hleast : IsLeast (Set.range fun q : PMF S ↦ infoCapacity (avgChannel W q))
        (infoCapacity (avgChannel W qStar)) := by
      refine ⟨⟨qStar, rfl⟩, ?_⟩; rintro _ ⟨q, rfl⟩; dsimp only
      rw [← hg_eq q, ← hg_eq qStar, pmfToVec_vecToPMF]; exact hvStar_min (pmfToVec_mem q)
    rwa [minAvgChannelCapacity_def, hleast.csInf_eq]
  · have hzero : ∀ q : PMF S, infoCapacity (avgChannel W q) = 0 := fun q ↦ by
      rw [infoCapacity_def]
      have hempty : (Set.range fun p : PMF X ↦ channelMutualInfo p (avgChannel W q)) = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ⟨p, _⟩ ↦
          let ⟨x, _⟩ := p.support_nonempty; hX ⟨x⟩
      rw [hempty, Real.sSup_empty]
    have hleast : IsLeast (Set.range fun q : PMF S ↦ infoCapacity (avgChannel W q)) 0 :=
      ⟨⟨PMF.uniformFintype S, hzero _⟩, by rintro _ ⟨q, rfl⟩; exact (hzero q).ge⟩
    rwa [minAvgChannelCapacity_def, hleast.csInf_eq]

private lemma concaveOn_saddle [Fintype X] [Fintype Y] [Fintype S] (W : AVC X Y S)
    {u₁ u₁' u₂ : X → ℝ} (hu₁ : u₁ ∈ probSimplex X) (hu₁' : u₁' ∈ probSimplex X)
    (hu₂ : u₂ ∈ probSimplex X) {v₁ v₁' v₂ : S → ℝ} (hv₁ : v₁ ∈ probSimplex S)
    (hv₁' : v₁' ∈ probSimplex S) (hv₂ : v₂ ∈ probSimplex S) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    a * (avgMutualInfoVec W u₁ v₂ - avgMutualInfoVec W u₂ v₁) +
      b * (avgMutualInfoVec W u₁' v₂ - avgMutualInfoVec W u₂ v₁') ≤
    avgMutualInfoVec W (a • u₁ + b • u₁') v₂ - avgMutualInfoVec W u₂ (a • v₁ + b • v₁') := by
  let ab : ℝ≥0 := ⟨a, ha⟩; let bb : ℝ≥0 := ⟨b, hb⟩
  have habb : ab + bb = 1 := Subtype.ext hab
  let p₁ := vecToPMF hu₁; let p₁' := vecToPMF hu₁'; let q₂ := vecToPMF hv₂
  let p₂ := vecToPMF hu₂; let q₁ := vecToPMF hv₁; let q₁' := vecToPMF hv₁'
  have h1 : a * avgMutualInfoVec W u₁ v₂ + b * avgMutualInfoVec W u₁' v₂ ≤
      avgMutualInfoVec W (a • u₁ + b • u₁') v₂ := by
    have hp := add_mul_channelMutualInfo_le_mix habb p₁ p₁' (avgChannel W q₂)
    rw [← avgMutualInfoVec_pmfToVec W p₁ q₂, ← avgMutualInfoVec_pmfToVec W p₁' q₂,
      ← avgMutualInfoVec_pmfToVec W (p₁.mix habb p₁') q₂, pmfToVec_mix,
      pmfToVec_vecToPMF, pmfToVec_vecToPMF, pmfToVec_vecToPMF] at hp
    exact hp
  have h2 : avgMutualInfoVec W u₂ (a • v₁ + b • v₁') ≤
      a * avgMutualInfoVec W u₂ v₁ + b * avgMutualInfoVec W u₂ v₁' := by
    have hq := channelMutualInfo_channelMix_le habb p₂ (avgChannel W q₁) (avgChannel W q₁')
    rw [← avgChannel_mix, ← avgMutualInfoVec_pmfToVec W p₂ q₁,
      ← avgMutualInfoVec_pmfToVec W p₂ q₁', ← avgMutualInfoVec_pmfToVec W p₂ (q₁.mix habb q₁'),
      pmfToVec_mix, pmfToVec_vecToPMF, pmfToVec_vecToPMF, pmfToVec_vecToPMF] at hq
    exact hq
  linarith

/-- **Ky Fan minimax input distribution**: for any discrete AVC `W` on nonempty finite alphabets
`X` and `S`, there exists an input distribution `pStar : PMF X` achieving at least
`minAvgChannelCapacity W` against every averaged channel `avgChannel W q`. -/
theorem exists_minimax_input_pmf [Fintype X] [Fintype Y] [Finite S] [Nonempty X] [Nonempty S]
    (W : AVC X Y S) :
    ∃ pStar : PMF X,
      ∀ q : PMF S, minAvgChannelCapacity W ≤ channelMutualInfo pStar (avgChannel W q) := by
  classical
  have _ : Fintype S := Fintype.ofFinite S
  let inlV : ((X ⊕ S) → ℝ) → (X → ℝ) := fun w x ↦ w (Sum.inl x)
  let inrV : ((X ⊕ S) → ℝ) → (S → ℝ) := fun w s ↦ w (Sum.inr s)
  let K : Set ((X ⊕ S) → ℝ) := {w | inlV w ∈ probSimplex X ∧ inrV w ∈ probSimplex S}
  have hinl_cont : Continuous inlV := continuous_pi fun x ↦ continuous_apply (Sum.inl x)
  have hinr_cont : Continuous inrV := continuous_pi fun s ↦ continuous_apply (Sum.inr s)
  have hK_ne : K.Nonempty :=
    ⟨Sum.elim (pmfToVec (PMF.uniformFintype X)) (pmfToVec (PMF.uniformFintype S)),
      pmfToVec_mem _, pmfToVec_mem _⟩
  have hsub : K ⊆ Set.Icc (0 : (X ⊕ S) → ℝ) 1 := by
    rintro w ⟨hx, hs⟩
    refine ⟨by rintro (x | s); exacts [hx.1 x, hs.1 s], ?_⟩
    rintro (x | s)
    · exact (Finset.single_le_sum (fun x' _ ↦ hx.1 x') (Finset.mem_univ x)).trans_eq hx.2
    · exact (Finset.single_le_sum (fun s' _ ↦ hs.1 s') (Finset.mem_univ s)).trans_eq hs.2
  have hK_comp : IsCompact K := isCompact_Icc.of_isClosed_subset
    (((isCompact_probSimplex X).isClosed.preimage hinl_cont).inter
      ((isCompact_probSimplex S).isClosed.preimage hinr_cont)) hsub
  have hK_conv : Convex ℝ K := fun w₁ ⟨hx₁, hs₁⟩ w₂ ⟨hx₂, hs₂⟩ a b ha hb hab ↦
    ⟨convex_probSimplex X hx₁ hx₂ ha hb hab, convex_probSimplex S hs₁ hs₂ ha hb hab⟩
  let f : ((X ⊕ S) → ℝ) → ((X ⊕ S) → ℝ) → ℝ :=
    fun w₁ w₂ ↦ avgMutualInfoVec W (inlV w₁) (inrV w₂) - avgMutualInfoVec W (inlV w₂) (inrV w₁)
  have hdiag : ∀ w ∈ K, f w w ≤ 0 := fun w _ ↦ by dsimp [f]; rw [sub_self]
  have hlsc : ∀ w₁ ∈ K, LowerSemicontinuousOn (f w₁) K := fun w₁ _ ↦
    (((continuous_avgMutualInfoVec_right W (inlV w₁)).comp hinr_cont).sub
      ((continuous_avgMutualInfoVec_left W (inrV w₁)).comp
        hinl_cont)).continuousOn.lowerSemicontinuousOn
  have hconc : ∀ w₂ ∈ K, ConcaveOn ℝ K (fun w₁ ↦ f w₁ w₂) := fun w₂ ⟨hx₂, hs₂⟩ ↦
    ⟨hK_conv, fun w₁ hw₁ w₁' hw₁' a b ha hb hab ↦
      concaveOn_saddle W hw₁.1 hw₁'.1 hx₂ hw₁.2 hw₁'.2 hs₂ ha hb hab⟩
  obtain ⟨wStar, ⟨huStar, hvStar⟩, hsaddle⟩ :=
    exists_mem_forall_le_of_concaveOn hK_ne hK_comp hK_conv hdiag hconc hlsc
  let pStar := vecToPMF huStar; let qStar := vecToPMF hvStar
  have hcap_le :
      infoCapacity (avgChannel W qStar) ≤ channelMutualInfo pStar (avgChannel W qStar) := by
    rw [infoCapacity_def]; refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩; dsimp only
    have hle : avgMutualInfoVec W (pmfToVec p) (inrV wStar) -
        avgMutualInfoVec W (inlV wStar) (inrV wStar) ≤ 0 := by
      simpa only [f, inlV, inrV, Sum.elim_inl, Sum.elim_inr] using
        hsaddle (Sum.elim (pmfToVec p) (inrV wStar)) ⟨pmfToVec_mem p, hvStar⟩
    have h1 := avgMutualInfoVec_pmfToVec W p qStar
    have h2 := avgMutualInfoVec_pmfToVec W pStar qStar
    rw [pmfToVec_vecToPMF] at h1; rw [pmfToVec_vecToPMF, pmfToVec_vecToPMF] at h2; linarith
  refine ⟨pStar, fun q ↦ ?_⟩
  have hmin := minAvgChannelCapacity_le_infoCapacity_avgChannel W qStar
  have hle : avgMutualInfoVec W (inlV wStar) (inrV wStar) -
      avgMutualInfoVec W (inlV wStar) (pmfToVec q) ≤ 0 := by
    simpa only [f, inlV, inrV, Sum.elim_inl, Sum.elim_inr] using
      hsaddle (Sum.elim (inlV wStar) (pmfToVec q)) ⟨huStar, pmfToVec_mem q⟩
  have h1 := avgMutualInfoVec_pmfToVec W pStar qStar
  have h2 := avgMutualInfoVec_pmfToVec W pStar q
  rw [pmfToVec_vecToPMF, pmfToVec_vecToPMF] at h1; rw [pmfToVec_vecToPMF] at h2; linarith

/-- Strict positivity of `minAvgChannelCapacity W` for any non-symmetrizable AVC. -/
theorem minAvgChannelCapacity_pos_of_not_isSymmetrizable [Fintype X] [Fintype Y] [Fintype S]
    [Nonempty X] [Nonempty S] {W : AVC X Y S} (hnsym : ¬ IsSymmetrizable W) :
    0 < minAvgChannelCapacity W := by
  by_contra! hle
  have hzero : minAvgChannelCapacity W = 0 :=
    le_antisymm hle (minAvgChannelCapacity_nonneg W)
  obtain ⟨q₀, hq₀⟩ := (isLeast_range_infoCapacity_avgChannel W).1
  dsimp only at hq₀; rw [hzero] at hq₀
  let p₀ := PMF.uniformFintype X
  have hmi_zero : channelMutualInfo p₀ (avgChannel W q₀) = 0 :=
    le_antisymm ((channelMutualInfo_le_infoCapacity p₀ (avgChannel W q₀)).trans hq₀.le)
      (channelMutualInfo_nonneg p₀ (avgChannel W q₀))
  let _ : MeasurableSpace X := ⊤; have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace Y := ⊤; have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  let ρ := (channelJointPMF p₀ (avgChannel W q₀)).toMeasure
  have hfst : ρ.fst = p₀.toMeasure := by
    change (channelJointPMF p₀ (avgChannel W q₀)).toMeasure.map Prod.fst = p₀.toMeasure
    rw [PMF.toMeasure_map _ (channelJointPMF p₀ (avgChannel W q₀)) measurable_fst]; congr 1
    ext x : 1
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    have h1 : ∑ y : Y, avgChannel W q₀ x y = 1 := by
      simpa only [tsum_fintype] using (avgChannel W q₀ x).tsum_coe
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte, channelJointPMF_apply, ← Finset.mul_sum, h1, mul_one]
    · intro x' _ hx'; simp [hx'.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hsnd : ρ.snd = (channelOutputPMF p₀ (avgChannel W q₀)).toMeasure := by
    change (channelJointPMF p₀ (avgChannel W q₀)).toMeasure.map Prod.snd = _
    rw [PMF.toMeasure_map _ (channelJointPMF p₀ (avgChannel W q₀)) measurable_snd]; congr 1
    ext y : 1
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm,
      channelOutputPMF_apply_fintype]
    rw [Finset.sum_eq_single y]
    · simp only [↓reduceIte, channelJointPMF_apply]
    · intro y' _ hy'; simp [hy'.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have htoReal : (mutualInfo ρ).toReal / Real.log 2 = 0 := by
    dsimp only [ρ]; rw [toReal_mutualInfo_channelJointPMF p₀ (avgChannel W q₀), hmi_zero]
  have htoReal0 : (mutualInfo ρ).toReal = 0 :=
    (div_eq_zero_iff.mp htoReal).resolve_right (Real.log_pos (by norm_num)).ne'
  have hac : ρ ≪ ρ.fst.prod ρ.snd := by
    intro s hs0
    have hsing : ∀ z : X × Y, z ∈ s → channelJointPMF p₀ (avgChannel W q₀) z = 0 :=
      fun ⟨x, y⟩ hz ↦ by
        have hprod0 : (ρ.fst.prod ρ.snd) {(x, y)} = 0 :=
          le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hz)).trans_eq hs0) bot_le
        rw [← Set.singleton_prod_singleton, Measure.prod_prod, hfst, hsnd,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hprod0
        rw [channelJointPMF_apply]
        rcases mul_eq_zero.mp hprod0 with hx0 | hy0
        · rw [hx0, zero_mul]
        · have hle_y : p₀ x * avgChannel W q₀ x y ≤ channelOutputPMF p₀ (avgChannel W q₀) y := by
            rw [channelOutputPMF_apply_fintype]
            exact Finset.single_le_sum (f := fun x' : X ↦ p₀ x' * avgChannel W q₀ x' y)
              (fun _ _ ↦ bot_le) (Finset.mem_univ x)
          exact le_antisymm (hle_y.trans_eq hy0) bot_le
    dsimp only [ρ]; rw [PMF.toMeasure_apply _ (MeasurableSet.of_discrete (s := s)), tsum_fintype]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hzs : z ∈ s <;> simp [hzs, hsing]
  have hρ_zero : mutualInfo ρ = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp htoReal0).resolve_right
      (by rw [mutualInfo_def]; exact klDiv_ne_top_iff.mpr ⟨hac, Integrable.of_finite⟩)
  have hprod : ρ = ρ.fst.prod ρ.snd := mutualInfo_eq_zero_iff.mp hρ_zero
  have havg_eq :
      ∀ x : X, ∀ y : Y, avgChannel W q₀ x y = channelOutputPMF p₀ (avgChannel W q₀) y := by
    intro x y
    have hsing : ρ {(x, y)} = (ρ.fst.prod ρ.snd) {(x, y)} := by rw [← hprod]
    conv_lhs at hsing =>
      dsimp only [ρ]; rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        channelJointPMF_apply]
    conv_rhs at hsing =>
      rw [← Set.singleton_prod_singleton, Measure.prod_prod, hfst, hsnd,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact (ENNReal.mul_right_inj (by simp [p₀, PMF.uniformFintype_apply])
      (PMF.apply_ne_top p₀ x)).mp hsing
  refine hnsym (isSymmetrizable_iff.mpr ⟨fun _ : X ↦ q₀, ?_⟩)
  rw [mem_symmetrizerSet_iff_bind]; intro x x'; ext y
  rw [← avgChannel_apply, ← avgChannel_apply, havg_eq x y, havg_eq x' y]

end MinimaxCapacity

/-! ### Finite-product concentration and supermartingale helpers -/

section Concentration

private lemma ite_indicator_le_single {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (a₀ : α) (ha₀ : P a₀) :
    w a₀ ≤ ∑ a : α, if P a then w a else 0 := by
  calc w a₀ = if P a₀ then w a₀ else 0 := by split_ifs; rfl
    _ ≤ ∑ a : α, if P a then w a else 0 :=
        Finset.single_le_sum (f := fun a ↦ if P a then w a else 0)
          (fun a _ ↦ by split_ifs; exacts [hw a, le_rfl]) (Finset.mem_univ a₀)

private lemma exists_of_prob_lt_one {Ω : Type*} [Fintype Ω] (P : PMF Ω)
    (Bad : Ω → Prop) [DecidablePred Bad]
    (hlt : (∑ ω : Ω, if Bad ω then (P ω).toReal else 0) < 1) :
    ∃ ω : Ω, ¬ Bad ω := by
  by_contra! hall
  have h1 : (∑ ω : Ω, if Bad ω then (P ω).toReal else 0) = ∑ ω : Ω, (P ω).toReal :=
    Finset.sum_congr rfl fun ω _ ↦ by
      by_cases h : Bad ω
      · simp only [h, ↓reduceIte]
      · exact False.elim (h (hall ω))
  rw [h1, P.sum_toReal_eq_one] at hlt
  exact lt_irrefl 1 hlt

private lemma sum_pi_const_mul_one {M : ℕ} {α : Type*} [Fintype α]
    (μ : PMF α) (m : Fin M) (G : α → ℝ) :
    (∑ enc : Fin M → α, (PMF.pi (fun _ : Fin M ↦ μ) enc).toReal * G (enc m)) =
      ∑ a : α, (μ a).toReal * G a := by
  classical
  let H : Fin M → α → ℝ := fun k z ↦ if k = m then G z else 1
  have hprod : ∀ enc : Fin M → α, (∏ k : Fin M, H k (enc k)) = G (enc m) := fun enc ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
    have hrest : (∏ k ∈ Finset.univ.erase m, H k (enc k)) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by simp [H, (Finset.mem_erase.mp hk).1]
    simp [H, hrest]
  simp_rw [← hprod]
  rw [sum_toReal_pi_mul_prod (fun _ : Fin M ↦ μ) H,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
  have hrest : (∏ k ∈ Finset.univ.erase m, ∑ z : α, (μ z).toReal * H k z) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by simp [H, (Finset.mem_erase.mp hk).1, μ.sum_toReal_eq_one]
  rw [hrest, mul_one]; exact Finset.sum_congr rfl fun a _ ↦ by simp [H]

private lemma sum_pi_const_mul_pair {M : ℕ} {α : Type*} [Fintype α]
    (μ : PMF α) {m m' : Fin M} (hmm' : m' ≠ m) (G : α → α → ℝ) :
    (∑ enc : Fin M → α, (PMF.pi (fun _ : Fin M ↦ μ) enc).toReal * G (enc m) (enc m')) =
      ∑ a : α, ∑ b : α, (μ a).toReal * (μ b).toReal * G a b := by
  classical
  have hsingle : ∀ a : α,
      (∑ enc : Fin M → α, (PMF.pi (fun _ : Fin M ↦ μ) enc).toReal *
        ((if enc m = a then (1 : ℝ) else 0) * G a (enc m'))) =
      ∑ b : α, (μ a).toReal * (μ b).toReal * G a b := fun a ↦ by
    let H : Fin M → α → ℝ := fun k z ↦
      if k = m then (if z = a then 1 else 0) else if k = m' then G a z else 1
    have hprod : ∀ enc : Fin M → α,
        (∏ k : Fin M, H k (enc k)) = (if enc m = a then (1 : ℝ) else 0) * G a (enc m') :=
      fun enc ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
        have hm' : m' ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hmm', Finset.mem_univ m'⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase m) _ hm']
        have hm1 : H m (enc m) = if enc m = a then 1 else 0 := by simp [H]
        have hm2 : H m' (enc m') = G a (enc m') := by simp [H, hmm']
        have hrest : (∏ k ∈ (Finset.univ.erase m).erase m', H k (enc k)) = 1 :=
          Finset.prod_eq_one fun k hk ↦ by
            simp [H, (Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
        rw [hm1, hm2, hrest, mul_one]
    simp_rw [← hprod]
    rw [sum_toReal_pi_mul_prod (fun _ : Fin M ↦ μ) H,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
    have hm' : m' ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hmm', Finset.mem_univ m'⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase m) _ hm']
    have hm1 : (∑ z : α, (μ z).toReal * H m z) = (μ a).toReal := by simp [H]
    have hm2 : (∑ z : α, (μ z).toReal * H m' z) = ∑ b : α, (μ b).toReal * G a b :=
      Finset.sum_congr rfl fun b _ ↦ by simp [H, hmm']
    have hrest : (∏ k ∈ (Finset.univ.erase m).erase m', ∑ z : α, (μ z).toReal * H k z) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        simp [H, (Finset.mem_erase.mp hk).1,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, μ.sum_toReal_eq_one]
    rw [hm1, hm2, hrest, mul_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  have hdecomp : ∀ enc : Fin M → α, (PMF.pi (fun _ : Fin M ↦ μ) enc).toReal * G (enc m) (enc m') =
      ∑ a : α, (PMF.pi (fun _ : Fin M ↦ μ) enc).toReal *
        ((if enc m = a then (1 : ℝ) else 0) * G a (enc m')) := fun enc ↦ by
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_eq_single (enc m)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  simp_rw [hdecomp]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ hsingle a

private lemma exp_le_one_add_add_sq_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hb := Real.exp_bound hx (by omega : 0 < 2)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, Nat.factorial_one, pow_one,
    Nat.succ_eq_add_one, Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat] at hb
  have h1 := (abs_sub_le_iff.mp hb).1
  rw [sq_abs] at h1
  nlinarith [sq_nonneg x]

private lemma pi_sum_ge_prob_le_hoeffding {n : ℕ} {α : Type*} [Fintype α]
    (μ : Fin n → PMF α) (f : Fin n → α → ℝ) (hf0 : ∀ i a, 0 ≤ f i a)
    (hf1 : ∀ i a, f i a ≤ 1) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (∑ w : Fin n → α,
      if (∑ i : Fin n, ∑ a : α, (μ i a).toReal * f i a) + (n : ℝ) * η ≤
          ∑ i : Fin n, f i (w i) then (PMF.pi μ w).toReal else 0) ≤
      Real.exp (-(n : ℝ) * η ^ 2 / 4) := by
  classical
  let e : Fin n → ℝ := fun i ↦ ∑ a : α, (μ i a).toReal * f i a
  let m : ℝ := ∑ i : Fin n, e i
  let lam : ℝ := η / 2
  have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith
  have hlam1 : lam ≤ 1 := by dsimp [lam]; linarith
  have he0 : ∀ i, 0 ≤ e i := fun i ↦
    Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf0 i a)
  have he1 : ∀ i, e i ≤ 1 := fun i ↦
    (Finset.sum_le_sum fun a _ ↦
      mul_le_of_le_one_right ENNReal.toReal_nonneg (hf1 i a)).trans_eq (μ i).sum_toReal_eq_one
  have hmgf_i : ∀ i : Fin n,
      (∑ a : α, (μ i a).toReal * Real.exp (lam * (f i a - e i))) ≤ Real.exp (lam ^ 2) := fun i ↦ by
    have h1 : (∑ a : α, (μ i a).toReal * Real.exp (lam * (f i a - e i))) ≤
        ∑ a : α, (μ i a).toReal * (1 + lam * (f i a - e i) + lam ^ 2) := by
      refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hdiff : |f i a - e i| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hf0 i a, he1 i], by linarith [hf1 i a, he0 i]⟩
      have habs : |lam * (f i a - e i)| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hlam0]; nlinarith [abs_nonneg (f i a - e i)]
      have hstep := exp_le_one_add_add_sq_of_abs_le_one habs
      have hfsq : (f i a - e i) ^ 2 ≤ 1 := by nlinarith [hf0 i a, hf1 i a, he0 i, he1 i]
      have hsq : (lam * (f i a - e i)) ^ 2 ≤ lam ^ 2 := by
        rw [mul_pow]; nlinarith [sq_nonneg lam, hfsq]
      linarith
    have h2 : (∑ a : α, (μ i a).toReal * (1 + lam * (f i a - e i) + lam ^ 2)) =
        1 + lam ^ 2 := by
      have ht : ∀ a : α, (μ i a).toReal * (1 + lam * (f i a - e i) + lam ^ 2) =
          (1 + lam ^ 2) * (μ i a).toReal + lam * ((μ i a).toReal * f i a) -
            (lam * e i) * (μ i a).toReal := fun a ↦ by ring
      simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        (μ i).sum_toReal_eq_one]
      dsimp [e]; ring
    exact (h1.trans_eq h2).trans (by linarith [Real.add_one_le_exp (lam ^ 2)])
  have hmgf_pi :
      (∑ w : Fin n → α, (PMF.pi μ w).toReal *
        Real.exp (lam * ((∑ i : Fin n, f i (w i)) - m))) ≤ Real.exp ((n : ℝ) * lam ^ 2) := by
    have hprod : ∀ w : Fin n → α,
        Real.exp (lam * ((∑ i : Fin n, f i (w i)) - m)) =
          ∏ i : Fin n, Real.exp (lam * (f i (w i) - e i)) := fun w ↦ by
      rw [show lam * ((∑ i : Fin n, f i (w i)) - m) = ∑ i : Fin n, lam * (f i (w i) - e i) by
        dsimp [m]; rw [← Finset.sum_sub_distrib, Finset.mul_sum], Real.exp_sum]
    simp_rw [hprod]
    rw [sum_toReal_pi_mul_prod μ (fun i a ↦ Real.exp (lam * (f i a - e i)))]
    have hprod_le : ∀ {k : ℕ} (A B : Fin k → ℝ), (∀ i, 0 ≤ A i) → (∀ i, A i ≤ B i) →
        (∏ i : Fin k, A i) ≤ ∏ i : Fin k, B i := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        intro A B hA hAB; rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        exact mul_le_mul (hAB 0) (ih _ _ (fun i ↦ hA i.succ) (fun i ↦ hAB i.succ))
          (Finset.prod_nonneg fun i _ ↦ hA i.succ) ((hA 0).trans (hAB 0))
    calc (∏ i : Fin n, ∑ a : α, (μ i a).toReal * Real.exp (lam * (f i a - e i)))
        ≤ ∏ _i : Fin n, Real.exp (lam ^ 2) :=
          hprod_le _ _ (fun i ↦ Finset.sum_nonneg fun a _ ↦
            mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) hmgf_i
      _ = Real.exp ((n : ℝ) * lam ^ 2) := by
          rw [Finset.prod_const, Finset.card_fin, ← Real.exp_nat_mul]
  have hmarkov :
      (∑ w : Fin n → α,
        if m + (n : ℝ) * η ≤ ∑ i : Fin n, f i (w i) then (PMF.pi μ w).toReal else 0) *
        Real.exp (lam * ((n : ℝ) * η)) ≤ Real.exp ((n : ℝ) * lam ^ 2) := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun w _ ↦ ?_).trans hmgf_pi
    split_ifs with hw
    · exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hlam0)) ENNReal.toReal_nonneg
    · rw [zero_mul]; exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have hmul := mul_le_mul_of_nonneg_right hmarkov (Real.exp_pos (-(lam * ((n : ℝ) * η)))).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, ← Real.exp_add] at hmul
  exact hmul.trans_eq (congrArg Real.exp (by dsimp [lam]; ring))

/-- Two-sided Hoeffding inequality on a finite product space `Fin n → α` with product PMF
`PMF.pi μ`: for any coordinatewise `[0, 1]`-valued observables `f : Fin n → α → ℝ` and any
`0 ≤ η ≤ 1`, the probability that the sum `∑ i, f i (w i)` deviates from its expectation by
strictly more than `n * η` is at most `2 * Real.exp (-n * η ^ 2 / 4)`. -/
lemma pi_sum_abs_sub_prob_le_hoeffding {n : ℕ} {α : Type*} [Fintype α]
    (μ : Fin n → PMF α) (f : Fin n → α → ℝ) (hf0 : ∀ i a, 0 ≤ f i a)
    (hf1 : ∀ i a, f i a ≤ 1) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    [DecidablePred fun w : Fin n → α ↦ (n : ℝ) * η < |(∑ i : Fin n, f i (w i)) -
      (∑ i : Fin n, ∑ a : α, (μ i a).toReal * f i a)|] :
    (∑ w : Fin n → α,
      if (n : ℝ) * η < |(∑ i : Fin n, f i (w i)) -
          (∑ i : Fin n, ∑ a : α, (μ i a).toReal * f i a)| then
        (PMF.pi μ w).toReal else 0) ≤
      2 * Real.exp (-(n : ℝ) * η ^ 2 / 4) := by
  classical
  let m : ℝ := ∑ i : Fin n, ∑ a : α, (μ i a).toReal * f i a
  have hup := pi_sum_ge_prob_le_hoeffding μ f hf0 hf1 hη0 hη1
  have hlow := pi_sum_ge_prob_le_hoeffding μ (fun i a ↦ 1 - f i a)
    (fun i a ↦ sub_nonneg.mpr (hf1 i a)) (fun i a ↦ by linarith [hf0 i a]) hη0 hη1
  have hm_comp : (∑ i : Fin n, ∑ a : α, (μ i a).toReal * (1 - f i a)) = (n : ℝ) - m := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, (μ _).sum_toReal_eq_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; rfl
  have hsum_comp : ∀ w : Fin n → α, (∑ i : Fin n, (1 - f i (w i))) =
      (n : ℝ) - ∑ i : Fin n, f i (w i) := fun w ↦ by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hle :
      (∑ w : Fin n → α, if (n : ℝ) * η < |(∑ i : Fin n, f i (w i)) - m| then
        (PMF.pi μ w).toReal else 0) ≤
      (∑ w : Fin n → α, if m + (n : ℝ) * η ≤ ∑ i : Fin n, f i (w i) then
        (PMF.pi μ w).toReal else 0) +
      (∑ w : Fin n → α,
        if (∑ i : Fin n, ∑ a : α, (μ i a).toReal * (1 - f i a)) + (n : ℝ) * η ≤
            ∑ i : Fin n, (1 - f i (w i)) then (PMF.pi μ w).toReal else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [hm_comp, hsum_comp]
    split_ifs with h1 h2 h3 h3 <;> try linarith [ENNReal.toReal_nonneg (a := PMF.pi μ w)]
    rcases lt_abs.mp h1 with hgt | hlt <;> linarith
  linarith

private lemma exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  rw [Real.exp_neg, one_div]; exact inv_anti₀ hx (by linarith [Real.add_one_le_exp x])

private lemma prob_exists_empiricalType_dist_gt_le {n : ℕ} [NeZero n] {α : Type*}
    [Fintype α] [DecidableEq α] (μ : Fin n → PMF α) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    [DecidablePred fun w : Fin n → α ↦
      ∃ a : α, δ < |(empiricalType w a).toReal - (∑ i : Fin n, (μ i a).toReal) / (n : ℝ)|] :
    (∑ w : Fin n → α,
      if ∃ a : α, δ < |(empiricalType w a).toReal -
          (∑ i : Fin n, (μ i a).toReal) / (n : ℝ)| then
        (PMF.pi μ w).toReal else 0) ≤
      2 * (Fintype.card α : ℝ) * Real.exp (-(n : ℝ) * δ ^ 2 / 4) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hsingle : ∀ a : α,
      (∑ w : Fin n → α,
        if δ < |(empiricalType w a).toReal - (∑ i : Fin n, (μ i a).toReal) / (n : ℝ)| then
          (PMF.pi μ w).toReal else 0) ≤ 2 * Real.exp (-(n : ℝ) * δ ^ 2 / 4) := fun a ↦ by
    let f : Fin n → α → ℝ := fun _ b ↦ if b = a then 1 else 0
    have hh := pi_sum_abs_sub_prob_le_hoeffding μ f
      (fun _ b ↦ by dsimp [f]; split_ifs <;> norm_num)
      (fun _ b ↦ by dsimp [f]; split_ifs <;> norm_num) hδ0.le hδ1
    refine (Finset.sum_le_sum fun w _ ↦ ?_).trans hh
    have hm : (∑ i : Fin n, ∑ b : α, (μ i b).toReal * f i b) = ∑ i : Fin n, (μ i a).toReal :=
      Finset.sum_congr rfl fun i _ ↦ by simp [f]
    have hcnt : (∑ i : Fin n, f i (w i)) = (empiricalCount w a : ℝ) := by
      rw [empiricalCount_def, Finset.card_filter]; simp only [f, Finset.sum_boole]; norm_cast
    rw [hm, hcnt]
    split_ifs with h1 h2 h2
    · rfl
    · have hmul := mul_lt_mul_of_pos_left h1 hn_pos
      rw [← abs_of_pos hn_pos, ← _root_.abs_mul, mul_sub, toReal_empiricalType_apply,
        abs_of_pos hn_pos, mul_div_cancel₀ _ hn_pos.ne', mul_div_cancel₀ _ hn_pos.ne'] at hmul
      exact False.elim (h2 hmul)
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  calc (∑ w : Fin n → α,
        if ∃ a : α, δ < |(empiricalType w a).toReal -
            (∑ i : Fin n, (μ i a).toReal) / (n : ℝ)| then (PMF.pi μ w).toReal else 0)
      ≤ ∑ a : α, ∑ w : Fin n → α,
          if δ < |(empiricalType w a).toReal - (∑ i : Fin n, (μ i a).toReal) / (n : ℝ)| then
            (PMF.pi μ w).toReal else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun w _ ↦ ?_
        split_ifs with hex
        · obtain ⟨a₀, ha₀⟩ := hex
          exact ite_indicator_le_single _ (fun _ ↦ (PMF.pi μ w).toReal)
            (fun _ ↦ ENNReal.toReal_nonneg) a₀ ha₀
        · exact Finset.sum_nonneg fun _ _ ↦ by
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    _ ≤ ∑ _a : α, (2 * Real.exp (-(n : ℝ) * δ ^ 2 / 4)) := Finset.sum_le_sum fun a _ ↦ hsingle a
    _ = 2 * (Fintype.card α : ℝ) * Real.exp (-(n : ℝ) * δ ^ 2 / 4) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private lemma tendsto_nat_add_one_pow_mul_exp_neg (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ d * Real.exp (-(n : ℝ) * c))
      Filter.atTop (nhds 0) := by
  have hcomp : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) * c) ^ d * Real.exp (-((n : ℝ) * c)))
      Filter.atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hc)
  have hscaled : Filter.Tendsto
      (fun n : ℕ ↦ ((2 : ℝ) ^ d / c ^ d) * (((n : ℝ) * c) ^ d * Real.exp (-((n : ℝ) * c))))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ) ^ d / c ^ d)).mul hcomp
  refine squeeze_zero' ?_ ?_ hscaled
  · filter_upwards [Filter.eventually_ge_atTop 1] with n _
    exact mul_nonneg (pow_nonneg (by positivity) d) (Real.exp_pos _).le
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hc_ne : c ^ d ≠ 0 := (pow_pos hc d).ne'
    have hmul_eq : ((2 : ℝ) ^ d / c ^ d) * (((n : ℝ) * c) ^ d * Real.exp (-((n : ℝ) * c))) =
        (2 * (n : ℝ)) ^ d * Real.exp (-(n : ℝ) * c) := by
      calc ((2 : ℝ) ^ d / c ^ d) * (((n : ℝ) * c) ^ d * Real.exp (-((n : ℝ) * c)))
          = ((2 * (n : ℝ)) ^ d * Real.exp (-(n : ℝ) * c)) * (c ^ d / c ^ d) := by
            rw [mul_pow, mul_pow, neg_mul]; ring
        _ = (2 * (n : ℝ)) ^ d * Real.exp (-(n : ℝ) * c) := by rw [div_self hc_ne, mul_one]
    rw [hmul_eq]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith) (by linarith) d) (Real.exp_pos _).le

end Concentration

/-! ### Threshold mutual-information random coding and Ahlswede elimination -/

section ThresholdRandomCoding

variable {X Y S : Type*}

/-- Threshold mutual-information decoder for block length `n` and codebook size `M`: given
received sequence `y : Fin n → Y`, outputs the unique message `m : Fin M` whose empirical mutual
information with `y` strictly exceeds `τ`, or a default message if the threshold set does not
have cardinality `1`. -/
def threshDecoder {n M : ℕ} [NeZero n] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (hM : 0 < M) (enc : Fin M → (Fin n → X)) (τ : ℝ)
    (y : Fin n → Y) : Fin M :=
  let S := Finset.univ.filter fun m : Fin M ↦
    τ < jointMutualInfoReal (empiricalJointType (enc m) y)
  if h : S.card = 1 then (Finset.card_eq_one.mp h).choose else ⟨0, hM⟩

/-- Definitional unfolding of `threshDecoder`. -/
lemma threshDecoder_def {n M : ℕ} [NeZero n] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (hM : 0 < M) (enc : Fin M → (Fin n → X)) (τ : ℝ)
    (y : Fin n → Y) :
    threshDecoder hM enc τ y =
      let S := Finset.univ.filter fun m : Fin M ↦
        τ < jointMutualInfoReal (empiricalJointType (enc m) y)
      if h : S.card = 1 then (Finset.card_eq_one.mp h).choose else ⟨0, hM⟩ := by rfl

private lemma threshDecoder_ne_imp {n M : ℕ} [NeZero n] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (hM : 0 < M) (enc : Fin M → (Fin n → X)) (τ : ℝ)
    (y : Fin n → Y) (m : Fin M) (hne : threshDecoder hM enc τ y ≠ m) :
    jointMutualInfoReal (empiricalJointType (enc m) y) ≤ τ ∨
      ∃ m' ∈ Finset.univ.erase m, τ < jointMutualInfoReal (empiricalJointType (enc m') y) := by
  by_contra! hall
  obtain ⟨hgt, hle⟩ := hall
  let S := Finset.univ.filter fun m' : Fin M ↦
    τ < jointMutualInfoReal (empiricalJointType (enc m') y)
  have hS_eq : S = {m} := by
    ext m'
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hm' ↦ by_contra fun hne' ↦
      not_lt_of_ge (hle m' (Finset.mem_erase.mpr ⟨hne', Finset.mem_univ m'⟩)) hm',
      by rintro rfl; exact hgt⟩
  have hcard : S.card = 1 := by rw [hS_eq, Finset.card_singleton]
  have hdec : threshDecoder hM enc τ y = (Finset.card_eq_one.mp hcard).choose := by
    dsimp [threshDecoder]
    split_ifs with h
    · rfl
    · dsimp only [S] at hcard; exact False.elim (h hcard)
  have hmem : m ∈ S := by rw [hS_eq]; exact Finset.mem_singleton_self m
  rw [(Finset.card_eq_one.mp hcard).choose_spec, Finset.mem_singleton] at hmem
  exact hne (hdec.trans hmem.symm)

private lemma threshDecoder_miss_le {n : ℕ} [NeZero n] [Fintype X] [Fintype Y] [Fintype S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S] (W : AVC X Y S) (p : PMF X)
    {τ η δc : ℝ} (hδc_pos : 0 < δc)
    (hδc : ∀ u ∈ probSimplex (X × Y), ∀ v ∈ probSimplex (X × Y),
      dist u v < δc → |jointMutualInfoVec u - jointMutualInfoVec v| < η)
    (s : Fin n → S) (hmi : τ + η ≤ channelMutualInfo p (avgChannel W (empiricalType s))) :
    (∑ x : Fin n → X, (PMF.pi (fun _ : Fin n ↦ p) x).toReal *
      ∑ y : Fin n → Y, (avcExtend n W x s y).toReal *
        if jointMutualInfoReal (empiricalJointType x y) ≤ τ then 1 else 0) ≤
      (8 * (Fintype.card (X × Y) : ℝ) / (min (δc / 2) 1) ^ 2) / (n : ℝ) := by
  classical
  let δ₁ : ℝ := min (δc / 2) 1
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδc_pos) zero_lt_one
  have hδ₁_le1 : δ₁ ≤ 1 := min_le_right _ _
  have hδ₁_lt : δ₁ < δc := (min_le_left _ _).trans_lt (half_lt_self hδc_pos)
  let ν : Fin n → PMF (X × Y) := fun i ↦ channelJointPMF p (avcChannel W (s i))
  let eqv : ((Fin n → X) × (Fin n → Y)) ≃ (Fin n → X × Y) :=
    { toFun := fun z i ↦ (z.1 i, z.2 i)
      invFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hpi_eq : ∀ (x : Fin n → X) (y : Fin n → Y),
      (PMF.pi (fun _ : Fin n ↦ p) x).toReal * (avcExtend n W x s y).toReal =
        (PMF.pi ν (eqv (x, y))).toReal := fun x y ↦ by
    simp only [ν, eqv, PMF.pi_apply, avcExtend_apply, ENNReal.toReal_prod,
      ← Finset.prod_mul_distrib, Equiv.coe_fn_mk]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [channelJointPMF_apply, avcChannel_apply, ENNReal.toReal_mul]
  let P₀ : PMF (X × Y) := channelJointPMF p (avgChannel W (empiricalType s))
  have hpbar : ∀ z : X × Y, (∑ i : Fin n, (ν i z).toReal) / (n : ℝ) = (P₀ z).toReal := by
    rintro ⟨a, b⟩
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hsum : (∑ i : Fin n, (ν i (a, b)).toReal) = (n : ℝ) * (P₀ (a, b)).toReal := by
      have ht : ∀ i : Fin n, (ν i (a, b)).toReal = (p a).toReal * (W a (s i) b).toReal :=
        fun i ↦ by dsimp [ν]; rw [channelJointPMF_apply, avcChannel_apply, ENNReal.toReal_mul]
      simp_rw [ht, ← Finset.mul_sum,
        sum_comp_eq_mul_sum_empiricalType s (fun s₀ ↦ (W a s₀ b).toReal)]
      dsimp [P₀]; rw [channelJointPMF_apply, ENNReal.toReal_mul, toReal_avgChannel_apply]
      ring
    rw [hsum, mul_div_cancel_left₀ _ hn_ne]
  have hrew :
      (∑ x : Fin n → X, (PMF.pi (fun _ : Fin n ↦ p) x).toReal *
        ∑ y : Fin n → Y, (avcExtend n W x s y).toReal *
          if jointMutualInfoReal (empiricalJointType x y) ≤ τ then 1 else 0) ≤
      (∑ w : Fin n → X × Y,
        if ∃ z : X × Y, δ₁ < |(empiricalType w z).toReal -
            (∑ i : Fin n, (ν i z).toReal) / (n : ℝ)| then (PMF.pi ν w).toReal else 0) := by
    simp_rw [Finset.mul_sum]; rw [← Fintype.sum_prod_type', ← eqv.sum_comp]
    refine Finset.sum_le_sum fun ⟨x, y⟩ _ ↦ ?_
    dsimp only; rw [← mul_assoc, hpi_eq x y]
    split_ifs with hle hex hex
    · rw [mul_one]
    · exfalso
      have hdist : dist (pmfToVec (empiricalJointType x y)) (pmfToVec P₀) < δc := by
        rw [dist_pi_lt_iff hδc_pos]; intro z'; rw [Real.dist_eq]
        have hz' := not_exists.mp hex z'; rw [hpbar z'] at hz'
        rw [pmfToVec, pmfToVec, empiricalJointType_def]
        exact (not_lt.mp hz').trans_lt hδ₁_lt
      have habs := hδc (pmfToVec (empiricalJointType x y)) (pmfToVec_mem _)
        (pmfToVec P₀) (pmfToVec_mem _) hdist
      change |jointMutualInfoVec (fun z ↦ (empiricalJointType x y z).toReal) -
        jointMutualInfoVec (fun z ↦ (P₀ z).toReal)| < η at habs
      rw [jointMutualInfoVec_toReal, jointMutualInfoVec_toReal,
        jointMutualInfoReal_channelJointPMF] at habs
      linarith [(abs_lt.mp habs).1]
    · rw [mul_zero]; exact ENNReal.toReal_nonneg
    · rw [mul_zero]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have h1 : Real.exp (-(n : ℝ) * δ₁ ^ 2 / 4) ≤ 1 / ((n : ℝ) * δ₁ ^ 2 / 4) := by
    simpa [neg_div] using exp_neg_le_inv (by positivity : 0 < (n : ℝ) * δ₁ ^ 2 / 4)
  refine hrew.trans ((prob_exists_empiricalType_dist_gt_le ν hδ₁_pos hδ₁_le1).trans ?_)
  calc 2 * (Fintype.card (X × Y) : ℝ) * Real.exp (-(n : ℝ) * δ₁ ^ 2 / 4)
      ≤ 2 * (Fintype.card (X × Y) : ℝ) * (1 / ((n : ℝ) * δ₁ ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (8 * (Fintype.card (X × Y) : ℝ) / δ₁ ^ 2) / (n : ℝ) := by ring

private lemma threshDecoder_falseAlarm_le {n : ℕ} [NeZero n] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] (W : AVC X Y S) (p : PMF X) (τ : ℝ)
    (x : Fin n → X) (s : Fin n → S) :
    (∑ x' : Fin n → X, (PMF.pi (fun _ : Fin n ↦ p) x').toReal *
      ∑ y : Fin n → Y, (avcExtend n W x s y).toReal *
        if τ < jointMutualInfoReal (empiricalJointType x' y) then 1 else 0) ≤
      ((n + 1 : ℝ) ^ Fintype.card (X × Y)) * (2 : ℝ) ^ (-(n : ℝ) * τ) := by
  classical
  let μn : PMF (Fin n → X) := PMF.pi (fun _ : Fin n ↦ p)
  have hswap :
      (∑ x' : Fin n → X, (μn x').toReal *
        ∑ y : Fin n → Y, (avcExtend n W x s y).toReal *
          if τ < jointMutualInfoReal (empiricalJointType x' y) then 1 else 0) =
      ∑ y : Fin n → Y, (avcExtend n W x s y).toReal *
        ∑ x' : Fin n → X,
          if τ < jointMutualInfoReal (empiricalJointType x' y) then (μn x').toReal else 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    exact Finset.sum_congr rfl fun x' _ ↦ by split_ifs <;> ring
  rw [hswap]
  have hy_bound : ∀ y : Fin n → Y,
      (∑ x' : Fin n → X,
        if τ < jointMutualInfoReal (empiricalJointType x' y) then (μn x').toReal else 0) ≤
        ((n + 1 : ℝ) ^ Fintype.card (X × Y)) * (2 : ℝ) ^ (-(n : ℝ) * τ) := fun y ↦ by
    let Ty : Finset (PMF (X × Y)) :=
      Finset.univ.image (fun x' : Fin n → X ↦ empiricalJointType x' y)
    have hTy_card : (Ty.card : ℝ) ≤ (n + 1 : ℝ) ^ Fintype.card (X × Y) := by
      have hsub : Ty ⊆ Finset.univ.image (empiricalType (n := n) (α := X × Y)) := by
        intro P hP; obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp hP
        exact Finset.mem_image.mpr
          ⟨fun i ↦ (x' i, y i), Finset.mem_univ _, (empiricalJointType_def x' y).symm⟩
      exact_mod_cast (Finset.card_le_card hsub).trans card_range_empiricalType_le
    have hrew_ty :
        (∑ P ∈ Ty, if τ < jointMutualInfoReal P then
          ∑ x' : Fin n → X, if empiricalJointType x' y = P then (μn x').toReal else 0 else 0) =
        ∑ P ∈ Ty, ∑ x' : Fin n → X,
          if τ < jointMutualInfoReal P ∧ empiricalJointType x' y = P then
            (μn x').toReal else 0 :=
      Finset.sum_congr rfl fun P _ ↦ by
        split_ifs with hgt
        · exact Finset.sum_congr rfl fun x' _ ↦ by split_ifs <;> simp_all
        · symm; refine Finset.sum_eq_zero fun x' _ ↦ ?_
          split_ifs with h
          · exact False.elim (hgt h.1)
          · rfl
    have hpart :
        (∑ x' : Fin n → X,
          if τ < jointMutualInfoReal (empiricalJointType x' y) then (μn x').toReal else 0) ≤
        ∑ P ∈ Ty, (2 : ℝ) ^ (-(n : ℝ) * τ) := by
      calc (∑ x' : Fin n → X,
            if τ < jointMutualInfoReal (empiricalJointType x' y) then (μn x').toReal else 0)
          ≤ ∑ P ∈ Ty, if τ < jointMutualInfoReal P then
              ∑ x' : Fin n → X, if empiricalJointType x' y = P then
                (μn x').toReal else 0 else 0 := by
            rw [hrew_ty, Finset.sum_comm]
            refine Finset.sum_le_sum fun x' _ ↦ ?_
            split_ifs with hgt
            · have hmem : empiricalJointType x' y ∈ Ty :=
                Finset.mem_image.mpr ⟨x', Finset.mem_univ x', rfl⟩
              calc (μn x').toReal
                  = if τ < jointMutualInfoReal (empiricalJointType x' y) ∧
                      empiricalJointType x' y = empiricalJointType x' y then
                      (μn x').toReal else 0 := by simp only [hgt, true_and, ↓reduceIte]
                _ ≤ ∑ P ∈ Ty,
                      if τ < jointMutualInfoReal P ∧ empiricalJointType x' y = P then
                        (μn x').toReal else 0 :=
                    Finset.single_le_sum
                      (f := fun P ↦ if τ < jointMutualInfoReal P ∧ empiricalJointType x' y = P then
                        (μn x').toReal else 0)
                      (fun _ _ ↦ by split_ifs; exacts [ENNReal.toReal_nonneg, le_rfl]) hmem
            · exact Finset.sum_nonneg fun _ _ ↦ by
                split_ifs; exacts [ENNReal.toReal_nonneg, le_rfl]
        _ ≤ ∑ _P ∈ Ty, (2 : ℝ) ^ (-(n : ℝ) * τ) := by
            refine Finset.sum_le_sum fun P _ ↦ ?_
            split_ifs with hgt
            · exact (sum_pi_eq_empiricalJointType_le p y P).trans
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
            · exact Real.rpow_nonneg (by norm_num) _
    calc (∑ x' : Fin n → X,
          if τ < jointMutualInfoReal (empiricalJointType x' y) then (μn x').toReal else 0)
        ≤ (Ty.card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * τ) := by simpa using hpart
      _ ≤ ((n + 1 : ℝ) ^ Fintype.card (X × Y)) * (2 : ℝ) ^ (-(n : ℝ) * τ) :=
          mul_le_mul_of_nonneg_right hTy_card (Real.rpow_nonneg (by norm_num) _)
  calc (∑ y : Fin n → Y, (avcExtend n W x s y).toReal *
        (∑ x' : Fin n → X,
          if τ < jointMutualInfoReal (empiricalJointType x' y) then (μn x').toReal else 0))
      ≤ ∑ y : Fin n → Y, (avcExtend n W x s y).toReal *
          (((n + 1 : ℝ) ^ Fintype.card (X × Y)) * (2 : ℝ) ^ (-(n : ℝ) * τ)) :=
        Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hy_bound y) ENNReal.toReal_nonneg
    _ = ((n + 1 : ℝ) ^ Fintype.card (X × Y)) * (2 : ℝ) ^ (-(n : ℝ) * τ) := by
        rw [← Finset.sum_mul, (avcExtend n W x s).sum_toReal_eq_one, one_mul]

/-- Uniform single-state random-coding ensemble error bound for `threshDecoder`: for any `η > 0`,
there exists a constant `C ≥ 0` (depending only on `X`, `Y`, and `η`) such that for every
`n ≥ 1`, `M ≥ 1`, `p : PMF X`, `τ : ℝ`, and `s : Fin n → S` with
`τ + η ≤ channelMutualInfo p (avgChannel W (empiricalType s))`, the expected average block error
of a random codebook drawn from `PMF.pi (fun _ : Fin M ↦ PMF.pi (fun _ : Fin n ↦ p))` is at most
`C / n + M * (n + 1) ^ |X × Y| * 2 ^ (-n * τ)`. -/
theorem sum_pi_avcStateAvgBlockError_threshDecoder_le [Fintype X] [Fintype Y] [Fintype S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S] (W : AVC X Y S) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n M : ℕ) [NeZero n] (hM : 0 < M) (p : PMF X) (τ : ℝ) (s : Fin n → S),
        τ + η ≤ channelMutualInfo p (avgChannel W (empiricalType s)) →
        (∑ enc : Fin M → (Fin n → X),
          (PMF.pi (fun _ : Fin M ↦ PMF.pi (fun _ : Fin n ↦ p)) enc).toReal *
            avcStateAvgBlockError W
              { encoder := enc, decoder := threshDecoder hM enc τ } s) ≤
          C / (n : ℝ) +
            (M : ℝ) * ((n + 1 : ℝ) ^ Fintype.card (X × Y)) * (2 : ℝ) ^ (-(n : ℝ) * τ) := by
  classical
  have huc : UniformContinuousOn (jointMutualInfoVec (X := X) (Y := Y)) (probSimplex (X × Y)) :=
    (isCompact_probSimplex (X × Y)).uniformContinuousOn_of_continuous
      continuous_jointMutualInfoReal.continuousOn
  obtain ⟨δc, hδc_pos, hδc⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  let δ₁ : ℝ := min (δc / 2) 1
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδc_pos) zero_lt_one
  refine ⟨8 * (Fintype.card (X × Y) : ℝ) / δ₁ ^ 2, by positivity, ?_⟩
  intro n M _ hM p τ s hmi
  have _ : Nonempty X := let ⟨x, _⟩ := p.support_nonempty; ⟨x⟩
  let μn : PMF (Fin n → X) := PMF.pi (fun _ : Fin n ↦ p)
  let μC : PMF (Fin M → (Fin n → X)) := PMF.pi (fun _ : Fin M ↦ μn)
  have hmiss := threshDecoder_miss_le W p hδc_pos
    (fun u hu v hv hd ↦ Real.dist_eq _ _ ▸ hδc u hu v hv hd) s hmi
  let E1 : (Fin n → X) → ℝ := fun x ↦ ∑ y : Fin n → Y, (avcExtend n W x s y).toReal *
    if jointMutualInfoReal (empiricalJointType x y) ≤ τ then 1 else 0
  let E2 : (Fin n → X) → (Fin n → X) → ℝ := fun x x' ↦
    ∑ y : Fin n → Y, (avcExtend n W x s y).toReal *
      if τ < jointMutualInfoReal (empiricalJointType x' y) then 1 else 0
  have hcw : ∀ m : Fin M,
      (∑ enc : Fin M → (Fin n → X), (μC enc).toReal *
        avcCodeWordError W { encoder := enc, decoder := threshDecoder hM enc τ } s m) ≤
        8 * (Fintype.card (X × Y) : ℝ) / δ₁ ^ 2 / (n : ℝ) +
          (M : ℝ) * ((n + 1 : ℝ) ^ Fintype.card (X × Y)) * (2 : ℝ) ^ (-(n : ℝ) * τ) :=
    fun m ↦ by
      have hpt : ∀ enc : Fin M → (Fin n → X),
          avcCodeWordError W { encoder := enc, decoder := threshDecoder hM enc τ } s m ≤
            E1 (enc m) + ∑ m' ∈ Finset.univ.erase m, E2 (enc m) (enc m') := fun enc ↦ by
        rw [avcCodeWordError_def]
        have hsum_er : (∑ m' ∈ Finset.univ.erase m, E2 (enc m) (enc m')) =
            ∑ y : Fin n → Y, (avcExtend n W (enc m) s y).toReal *
              ∑ m' ∈ Finset.univ.erase m,
                if τ < jointMutualInfoReal (empiricalJointType (enc m') y) then 1 else 0 := by
          dsimp only [E2]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
        dsimp only [E1]; rw [hsum_er, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y _ ↦ ?_
        by_cases hdec : threshDecoder hM enc τ y ≠ m
        · have hlhs : (if threshDecoder hM enc τ y ≠ m then
              (avcExtend n W (enc m) s y).toReal else 0) = (avcExtend n W (enc m) s y).toReal := by
            split_ifs; rfl
          rw [hlhs]
          rcases threshDecoder_ne_imp hM enc τ y m hdec with h1 | ⟨m', hm', h2⟩
          · have hi1 : (if jointMutualInfoReal (empiricalJointType (enc m) y) ≤ τ then
                (1 : ℝ) else 0) = 1 := by split_ifs; rfl
            rw [hi1, mul_one]
            exact le_add_of_nonneg_right (mul_nonneg ENNReal.toReal_nonneg
              (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num))
          · have hge1 : (1 : ℝ) ≤ ∑ m'' ∈ Finset.univ.erase m,
                if τ < jointMutualInfoReal (empiricalJointType (enc m'') y) then 1 else 0 := by
              calc (1 : ℝ)
                  = if τ < jointMutualInfoReal (empiricalJointType (enc m') y) then 1 else 0 := by
                    split_ifs; rfl
                _ ≤ ∑ m'' ∈ Finset.univ.erase m,
                      if τ < jointMutualInfoReal (empiricalJointType (enc m'') y) then 1 else 0 :=
                    Finset.single_le_sum (f := fun m'' ↦
                      if τ < jointMutualInfoReal (empiricalJointType (enc m'') y) then 1 else 0)
                      (fun _ _ ↦ by split_ifs <;> norm_num) hm'
            have hnn1 : 0 ≤ (avcExtend n W (enc m) s y).toReal *
                if jointMutualInfoReal (empiricalJointType (enc m) y) ≤ τ then 1 else 0 :=
              mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
            nlinarith [ENNReal.toReal_nonneg (a := avcExtend n W (enc m) s y)]
        · have hlhs : (if threshDecoder hM enc τ y ≠ m then
              (avcExtend n W (enc m) s y).toReal else 0) = 0 := by split_ifs; rfl
          rw [hlhs]
          exact add_nonneg (mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
            (mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ ↦ by
              split_ifs <;> norm_num))
      have hexp1 : (∑ enc, (μC enc).toReal * E1 (enc m)) ≤
          8 * (Fintype.card (X × Y) : ℝ) / δ₁ ^ 2 / (n : ℝ) :=
        (sum_pi_const_mul_one μn m E1).le.trans hmiss
      have hexp2 : ∀ m' ∈ Finset.univ.erase m,
          (∑ enc, (μC enc).toReal * E2 (enc m) (enc m')) ≤
            ((n + 1 : ℝ) ^ Fintype.card (X × Y)) * (2 : ℝ) ^ (-(n : ℝ) * τ) := fun m' hm' ↦ by
        rw [sum_pi_const_mul_pair μn (Finset.mem_erase.mp hm').1 E2]
        calc ∑ x, ∑ x', (μn x).toReal * (μn x').toReal * E2 x x'
            = ∑ x, (μn x).toReal * ∑ x', (μn x').toReal * E2 x x' :=
              Finset.sum_congr rfl fun x _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x' _ ↦ by ring
          _ ≤ ∑ x, (μn x).toReal *
                (((n + 1 : ℝ) ^ Fintype.card (X × Y)) * (2 : ℝ) ^ (-(n : ℝ) * τ)) :=
              Finset.sum_le_sum fun x _ ↦
                mul_le_mul_of_nonneg_left (threshDecoder_falseAlarm_le W p τ x s)
                  ENNReal.toReal_nonneg
          _ = ((n + 1 : ℝ) ^ Fintype.card (X × Y)) * (2 : ℝ) ^ (-(n : ℝ) * τ) := by
              rw [← Finset.sum_mul, μn.sum_toReal_eq_one, one_mul]
      have hswap_er :
          (∑ enc, (μC enc).toReal * ∑ m' ∈ Finset.univ.erase m, E2 (enc m) (enc m')) =
          ∑ m' ∈ Finset.univ.erase m, ∑ enc, (μC enc).toReal * E2 (enc m) (enc m') := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have hsum_er :
          (∑ m' ∈ Finset.univ.erase m, ∑ enc, (μC enc).toReal * E2 (enc m) (enc m')) ≤
          (M : ℝ) * ((n + 1 : ℝ) ^ Fintype.card (X × Y)) * (2 : ℝ) ^ (-(n : ℝ) * τ) := by
        have h1 : (∑ m' ∈ Finset.univ.erase m, ∑ enc, (μC enc).toReal * E2 (enc m) (enc m')) ≤
            ((Finset.univ.erase m).card : ℝ) *
              (((n + 1 : ℝ) ^ Fintype.card (X × Y)) * (2 : ℝ) ^ (-(n : ℝ) * τ)) := by
          simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hexp2
        have hcard_le : ((Finset.univ.erase m).card : ℝ) ≤ (M : ℝ) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
          exact_mod_cast Nat.sub_le M 1
        exact h1.trans ((mul_le_mul_of_nonneg_right hcard_le
          (mul_nonneg (pow_nonneg (by positivity) _) (Real.rpow_nonneg (by norm_num) _))).trans_eq
          (by ring))
      calc (∑ enc, (μC enc).toReal *
            avcCodeWordError W { encoder := enc, decoder := threshDecoder hM enc τ } s m)
          ≤ ∑ enc, (μC enc).toReal *
              (E1 (enc m) + ∑ m' ∈ Finset.univ.erase m, E2 (enc m) (enc m')) :=
            Finset.sum_le_sum fun enc _ ↦ mul_le_mul_of_nonneg_left (hpt enc) ENNReal.toReal_nonneg
        _ = (∑ enc, (μC enc).toReal * E1 (enc m)) +
            ∑ enc, (μC enc).toReal * ∑ m' ∈ Finset.univ.erase m, E2 (enc m) (enc m') := by
            simp_rw [mul_add, Finset.sum_add_distrib]
        _ ≤ 8 * (Fintype.card (X × Y) : ℝ) / δ₁ ^ 2 / (n : ℝ) +
              (M : ℝ) * ((n + 1 : ℝ) ^ Fintype.card (X × Y)) * (2 : ℝ) ^ (-(n : ℝ) * τ) := by
            rw [hswap_er]; linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  calc (∑ enc : Fin M → (Fin n → X), (μC enc).toReal *
        avcStateAvgBlockError W { encoder := enc, decoder := threshDecoder hM enc τ } s)
      = (∑ m : Fin M, ∑ enc : Fin M → (Fin n → X), (μC enc).toReal *
          avcCodeWordError W { encoder := enc, decoder := threshDecoder hM enc τ } s m)
          / (M : ℝ) := by
        simp_rw [avcStateAvgBlockError_def, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
        rw [Finset.sum_comm]
    _ ≤ ((M : ℝ) * (8 * (Fintype.card (X × Y) : ℝ) / δ₁ ^ 2 / (n : ℝ) +
          (M : ℝ) * ((n + 1 : ℝ) ^ Fintype.card (X × Y)) * (2 : ℝ) ^ (-(n : ℝ) * τ)))
          / (M : ℝ) := by
        refine div_le_div_of_nonneg_right ((Finset.sum_le_sum fun m _ ↦ hcw m).trans_eq ?_)
          hM_pos.le
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = 8 * (Fintype.card (X × Y) : ℝ) / δ₁ ^ 2 / (n : ℝ) +
          (M : ℝ) * ((n + 1 : ℝ) ^ Fintype.card (X × Y)) * (2 : ℝ) ^ (-(n : ℝ) * τ) :=
        mul_div_cancel_left₀ _ hM_pos.ne'

/-- **Ahlswede codebook elimination**: for any AVC `W` on nonempty finite alphabets `X` and `S`
with `0 ≤ R < minAvgChannelCapacity W` and `ε > 0`, for all sufficiently large block lengths `n`,
there exist `K` with `2 ≤ K ≤ n ^ 2`, `M ≥ 1` with `R ≤ Real.logb 2 M / n`, and a family of `K`
deterministic `(n, M)` block codes `C : Fin K → ChannelBlockCode X Y n M` whose `K`-codebook
average error is at most `ε` for every state sequence `s : Fin n → S`. -/
theorem exists_ahlswede_codebook_tuple [Fintype X] [Fintype Y] [Finite S]
    [Nonempty X] [Nonempty S] (W : AVC X Y S) {R ε : ℝ}
    (hR0 : 0 ≤ R) (hR : R < minAvgChannelCapacity W) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ (K M : ℕ) (C : Fin K → ChannelBlockCode X Y n M),
        2 ≤ K ∧ K ≤ n ^ 2 ∧ 1 ≤ M ∧ R ≤ Real.logb 2 (M : ℝ) / (n : ℝ) ∧
        ∀ s : Fin n → S,
          (∑ k : Fin K, avcStateAvgBlockError W (C k) s) / (K : ℝ) ≤ ε := by
  classical
  have _ : Fintype S := Fintype.ofFinite S
  obtain ⟨pStar, hpStar⟩ := exists_minimax_input_pmf W
  let Cmin : ℝ := minAvgChannelCapacity W
  let η : ℝ := (Cmin - R) / 3
  have hη : 0 < η := by dsimp [η, Cmin]; linarith
  let τ : ℝ := R + η
  obtain ⟨C₀, _, hC₀⟩ := sum_pi_avcStateAvgBlockError_threshDecoder_le W hη
  have ht_sum : Filter.Tendsto
      (fun n : ℕ ↦ C₀ / (n : ℝ) + 2 * (((n : ℝ) + 1) ^ Fintype.card (X × Y) *
        Real.exp (-(n : ℝ) * (η * Real.log 2)))) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_const_nhds (x := C₀)).mul
      tendsto_one_div_atTop_nhds_zero_nat).add ((tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_nat_add_one_pow_mul_exp_neg (Fintype.card (X × Y))
        (mul_pos hη (Real.log_pos one_lt_two))))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (ht_sum.eventually (Iio_mem_nhds (by positivity : 0 < ε / 4)))
  let N₂ : ℕ := Nat.ceil (4 * (Real.log (Fintype.card S : ℝ) + 1) / ε) + 2
  refine ⟨max (max N₁ N₂) 2, le_max_right _ _, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn_ge2 : 2 ≤ n := (le_max_right _ _).trans hn
  have _ : NeZero n := ⟨by omega⟩
  let K : ℕ := n ^ 2
  have hK2 : 2 ≤ K := by dsimp [K]; nlinarith
  have hK_pos : 0 < K := by omega
  let M : ℕ := 2 ^ Nat.ceil ((n : ℝ) * R)
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (by positivity)
  have hM_rate : R ≤ Real.logb 2 (M : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ)), mul_comm R]
    dsimp [M]; push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    exact Nat.le_ceil ((n : ℝ) * R)
  have hM_upper : (M : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R) := by
    dsimp [M]; push_cast; rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two
      (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) hR0)).le).trans_eq
      (by rw [Real.rpow_add zero_lt_two, Real.rpow_one, mul_comm])
  let μn : PMF (Fin n → X) := PMF.pi (fun _ : Fin n ↦ pStar)
  let μC : PMF (Fin M → (Fin n → X)) := PMF.pi (fun _ : Fin M ↦ μn)
  let μK : PMF (Fin K → (Fin M → (Fin n → X))) := PMF.pi (fun _ : Fin K ↦ μC)
  let codeOf : (Fin M → (Fin n → X)) → ChannelBlockCode X Y n M :=
    fun enc ↦ { encoder := enc, decoder := threshDecoder hM_pos enc τ }
  have hexp_s : ∀ s : Fin n → S,
      (∑ enc, (μC enc).toReal * avcStateAvgBlockError W (codeOf enc) s) ≤ ε / 4 := fun s ↦ by
    have hmi : τ + η ≤ channelMutualInfo pStar (avgChannel W (empiricalType s)) := by
      have hmin := hpStar (empiricalType s); dsimp [τ, η, Cmin] at hmin ⊢; linarith
    have hbound := hC₀ n M hM_pos pStar τ s hmi
    have hpow_eq : (2 : ℝ) ^ ((n : ℝ) * R) * (2 : ℝ) ^ (-(n : ℝ) * τ) =
        Real.exp (-(n : ℝ) * (η * Real.log 2)) := by
      rw [← Real.rpow_add zero_lt_two,
        show (n : ℝ) * R + -(n : ℝ) * τ = -(n : ℝ) * η by dsimp [τ]; ring,
        Real.rpow_def_of_pos zero_lt_two]
      congr 1; ring
    have hterm2 :
        (M : ℝ) * ((n + 1 : ℝ) ^ Fintype.card (X × Y)) * (2 : ℝ) ^ (-(n : ℝ) * τ) ≤
          2 * (((n : ℝ) + 1) ^ Fintype.card (X × Y) *
            Real.exp (-(n : ℝ) * (η * Real.log 2))) :=
      ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hM_upper (pow_nonneg (by positivity) _))
        (Real.rpow_nonneg (by norm_num) _))).trans_eq (by rw [← hpow_eq]; ring)
    have hlt := hN₁ n hn1; dsimp [codeOf]; linarith
  have hsingle_s : ∀ s : Fin n → S,
      (∑ tuple, if (K : ℝ) * ε ≤ ∑ k : Fin K, avcStateAvgBlockError W (codeOf (tuple k)) s then
        (μK tuple).toReal else 0) ≤ Real.exp (-(K : ℝ) * (ε / 2)) := fun s ↦
    (pi_sum_ge_prob_le_chernoff (K := K) μC
      (fun enc ↦ avcStateAvgBlockError W (codeOf enc) s)
      (fun enc ↦ avcStateAvgBlockError_nonneg W (codeOf enc) s)
      (fun enc ↦ avcStateAvgBlockError_le_one W (codeOf enc) s)
      (hexp_s s) (δ := ε)).trans_eq (congrArg Real.exp (by ring))
  have hunion :
      (∑ tuple, if ∃ s : Fin n → S,
          (K : ℝ) * ε < ∑ k : Fin K, avcStateAvgBlockError W (codeOf (tuple k)) s then
        (μK tuple).toReal else 0) < 1 := by
    have hle_sum :
        (∑ tuple, if ∃ s : Fin n → S,
            (K : ℝ) * ε < ∑ k : Fin K, avcStateAvgBlockError W (codeOf (tuple k)) s then
          (μK tuple).toReal else 0) ≤
        ∑ s : Fin n → S, ∑ tuple,
          if (K : ℝ) * ε ≤ ∑ k : Fin K, avcStateAvgBlockError W (codeOf (tuple k)) s then
            (μK tuple).toReal else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_le_sum fun tuple _ ↦ ?_
      split_ifs with hex
      · obtain ⟨s₀, hs₀⟩ := hex
        exact ite_indicator_le_single
          (fun s : Fin n → S ↦ (K : ℝ) * ε ≤
            ∑ k : Fin K, avcStateAvgBlockError W (codeOf (tuple k)) s)
          (fun _ ↦ (μK tuple).toReal) (fun _ ↦ ENNReal.toReal_nonneg) s₀ hs₀.le
      · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs; exacts [ENNReal.toReal_nonneg, le_rfl]
    have hexp_lt : (Fintype.card S : ℝ) ^ n * Real.exp (-(K : ℝ) * (ε / 2)) < 1 := by
      have hN2_le : 4 * (Real.log (Fintype.card S : ℝ) + 1) / ε ≤ (n : ℝ) := by
        have h1 : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        dsimp [N₂] at h1; push_cast at h1
        linarith [Nat.le_ceil (4 * (Real.log (Fintype.card S : ℝ) + 1) / ε)]
      have hK_ge : (n : ℝ) * (4 * (Real.log (Fintype.card S : ℝ) + 1) / ε) ≤ (K : ℝ) := by
        dsimp [K]; push_cast; rw [sq]
        exact mul_le_mul_of_nonneg_left hN2_le (by positivity)
      have harg : (n : ℝ) * Real.log (Fintype.card S : ℝ) + -(K : ℝ) * (ε / 2) ≤ -2 := by
        have hmul := mul_le_mul_of_nonneg_right hK_ge hε.le
        rw [mul_assoc, div_mul_cancel₀ _ hε.ne'] at hmul
        have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
        linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ))
          (Real.log_natCast_nonneg (Fintype.card S)), hn_real]
      calc (Fintype.card S : ℝ) ^ n * Real.exp (-(K : ℝ) * (ε / 2))
          = Real.exp ((n : ℝ) * Real.log (Fintype.card S : ℝ) + -(K : ℝ) * (ε / 2)) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
            congr 1; ring
        _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr harg
        _ < 1 := by rw [Real.exp_lt_one_iff]; norm_num
    exact (hle_sum.trans (Finset.sum_le_sum fun s _ ↦ hsingle_s s)).trans_lt
      (by simpa using hexp_lt)
  obtain ⟨tuple, htuple⟩ := exists_of_prob_lt_one μK _ hunion
  push Not at htuple
  refine ⟨K, M, fun k ↦ codeOf (tuple k), hK2, le_rfl, hM_pos, hM_rate, fun s ↦ ?_⟩
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (K : ℝ))).mpr
    (by simpa [mul_comm] using htuple s)

end ThresholdRandomCoding

end PaperLib.InformationTheory
