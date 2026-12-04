module

public import PaperLib.Analysis.SilvaDistribution.Dual
public import PaperLib.Probability.LevyProcess.LevySupport.PathGrowth

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.PSeries
import Mathlib.Probability.BorelCantelli
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# Large-Jump Tail Growth and Power-Exponential Membership

This module establishes the first Borel–Cantelli upper-function criterion for almost-sure membership
in Sebastião e Silva's dual spaces `𝒦_β'` (`β > 0`) for canonical pure-jump real Lévy processes:

1. **Compound Poisson large-jump Borel–Cantelli upper functions (`IsPowerExpDistribution`)**:
   Bounding unit-interval increments of `PaperLib.ProbabilityTheory.largeJumpModulusProcess` by
   Poisson exponential Markov and first-moment tail Markov estimates
   (`PaperLib.ProbabilityTheory.measure_largeJumpModulusProcess_unit_increment_gt_le`) yields
   almost-sure sub-power-exponential growth `O(exp (c * t ^ β))` for every `c > 0` whenever
   `∑_k ν.real {|x| > √((1/2) exp (c (k + 1)^β))} < ∞`
   (`PaperLib.ProbabilityTheory.ae_exists_exp_bound_largeJumpProcess_of_summable`), placing the
   half-line distributions of `largeJumpProcess ν` and (for symmetric `ν`)
   `canonicalPureJumpProcess ν` in `𝒦_β'` almost surely
   (`PaperLib.ProbabilityTheory.ae_isPowerExpDistribution_largeJumpProcess_of_summable`,
   `PaperLib.ProbabilityTheory.ae_isPowerExpDistribution_canonicalPureJumpProcess_of_summable`).

## Main definitions

* `PaperLib.ProbabilityTheory.largeJumpModulusProcess`.

## Main results

* `PaperLib.ProbabilityTheory.monotoneOn_largeJumpModulusProcess`,
  `PaperLib.ProbabilityTheory.isCadlag_largeJumpModulusProcess`,
  `PaperLib.ProbabilityTheory.abs_largeJumpProcess_le_largeJumpModulusProcess`,
  `PaperLib.ProbabilityTheory.measure_largeJumpModulusProcess_unit_increment_gt_le`,
  `PaperLib.ProbabilityTheory.ae_exists_exp_bound_largeJumpProcess_of_summable`,
  `PaperLib.ProbabilityTheory.ae_isPowerExpDistribution_largeJumpProcess_of_summable`,
  `PaperLib.ProbabilityTheory.ae_isPowerExpDistribution_canonicalPureJumpProcess_of_summable`.

## References

* R. C. Dalang and T. Humeau, *Lévy processes and Lévy white noise as tempered distributions*,
  Ann. Probab. **45** (2017), 4389–4418, DOI: `10.1214/16-AOP1168`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  DOI: `10.1007/978-3-030-61871-1`.
* D. Applebaum, *Lévy Processes and Stochastic Calculus*, 2nd ed., Cambridge University Press,
  2009, DOI: `10.1017/CBO9780511809781`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open TauCeti.Probability (IsPoissonRandomMeasure)
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace PaperLib.ProbabilityTheory

/-! ### Compound Poisson large-jump Borel–Cantelli upper functions (`IsPowerExpDistribution`) -/

section LargeJumpPowerExp

/-- Total large-jump modulus subordinator `posLargeJumpProcess ν + negLargeJumpProcess ν` summing
all jump magnitudes `|x| ≥ 1`. -/
def largeJumpModulusProcess (ν : Measure ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) : ℝ :=
  posLargeJumpProcess ν t ω + negLargeJumpProcess ν t ω

/-- Defining equation for `PaperLib.ProbabilityTheory.largeJumpModulusProcess`. -/
theorem largeJumpModulusProcess_def (ν : Measure ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) :
    largeJumpModulusProcess ν t ω =
      posLargeJumpProcess ν t ω + negLargeJumpProcess ν t ω := by rfl

@[simp, grind =]
theorem largeJumpModulusProcess_zero (ν : Measure ℝ) (ω : Measure (ℝ × ℝ)) :
    largeJumpModulusProcess ν 0 ω = 0 := by
  simp [largeJumpModulusProcess_def]

/-- `largeJumpModulusProcess ν t ω` is nonnegative for all `ν`, `t`, and `ω`. -/
theorem largeJumpModulusProcess_nonneg (ν : Measure ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) :
    0 ≤ largeJumpModulusProcess ν t ω := by
  classical
  have hnn (Q : Measure ℝ) (ξ : Measure (ℝ × ℝ)) : 0 ≤ prmSubordinator Q t ξ := by
    rw [prmSubordinator_def]; split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  rw [largeJumpModulusProcess_def, posLargeJumpProcess_def, negLargeJumpProcess_def,
    oneSidedLargeJump_def, oneSidedLargeJump_def]
  exact add_nonneg (hnn _ _) (hnn _ _)

/-- `largeJumpModulusProcess ν · ω` is monotone nondecreasing on `[0, ∞)` for every `ω`. -/
theorem monotoneOn_largeJumpModulusProcess (ν : Measure ℝ) (ω : Measure (ℝ × ℝ)) :
    MonotoneOn (largeJumpModulusProcess ν · ω) (Ici 0) := by
  intro s hs t ht hst
  classical
  have hmono (Q : Measure ℝ) (ξ : Measure (ℝ × ℝ)) :
      prmSubordinator Q s ξ ≤ prmSubordinator Q t ξ := by
    rw [prmSubordinator_def, prmSubordinator_def]
    split_ifs with h1 h2 h3
    · obtain ⟨n, hn⟩ := exists_nat_ge t
      exact ENNReal.toReal_mono
        ((lintegral_mono_set (Set.prod_mono (Ioc_subset_Ioc_right hn) Subset.rfl)).trans_lt
          (h1.2.2 n)).ne
        (lintegral_mono_set (Set.prod_mono (Ioc_subset_Ioc_right hst) Subset.rfl))
    · exact absurd ⟨h1.1, ht, h1.2.2⟩ h2
    · exact absurd ⟨h3.1, hs, h3.2.2⟩ h1
    · exact le_rfl
  change largeJumpModulusProcess ν s ω ≤ largeJumpModulusProcess ν t ω
  rw [largeJumpModulusProcess_def, largeJumpModulusProcess_def, posLargeJumpProcess_def,
    posLargeJumpProcess_def, negLargeJumpProcess_def, negLargeJumpProcess_def,
    oneSidedLargeJump_def, oneSidedLargeJump_def, oneSidedLargeJump_def, oneSidedLargeJump_def]
  exact add_le_add (hmono _ _) (hmono _ _)

/-- Every sample path of `largeJumpModulusProcess ν` is càdlàg on `[0, ∞)` when `ν` is a Lévy
measure. -/
theorem isCadlag_largeJumpModulusProcess {ν : Measure ℝ} (hν : IsLevyMeasure ν)
    (ω : Measure (ℝ × ℝ)) :
    IsCadlag (fun t : ℝ≥0 ↦ largeJumpModulusProcess ν (t : ℝ) ω) := by
  exact ((isSubordinator_posLargeJumpProcess hν).1.isCadlag ω).add
    ((isSubordinator_negLargeJumpProcess hν).1.isCadlag ω)

/-- Pointwise bound `|largeJumpProcess ν t ω| ≤ largeJumpModulusProcess ν t ω`. -/
theorem abs_largeJumpProcess_le_largeJumpModulusProcess (ν : Measure ℝ) (t : ℝ)
    (ω : Measure (ℝ × ℝ)) :
    |largeJumpProcess ν t ω| ≤ largeJumpModulusProcess ν t ω := by
  classical
  have hnn (Q : Measure ℝ) (ξ : Measure (ℝ × ℝ)) : 0 ≤ prmSubordinator Q t ξ := by
    rw [prmSubordinator_def]; split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  have hp : 0 ≤ posLargeJumpProcess ν t ω := by
    rw [posLargeJumpProcess_def, oneSidedLargeJump_def]; exact hnn _ _
  have hn : 0 ≤ negLargeJumpProcess ν t ω := by
    rw [negLargeJumpProcess_def, oneSidedLargeJump_def]; exact hnn _ _
  rw [largeJumpProcess_def, largeJumpModulusProcess_def, abs_le]
  constructor <;> linarith

private lemma isSubordinatorLevyMeasure_pos_Ici_one {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    IsSubordinatorLevyMeasure ((posLevyMeasure ν).restrict (Ici 1)) := by
  have hpos := isSpectrallyPositiveLevyMeasure_posLevyMeasure hν
  refine isSubordinatorLevyMeasure_iff.mpr ⟨⟨hpos.1.restrict (Ici 1), ?_⟩, ?_⟩
  · rw [Measure.restrict_apply measurableSet_Iic,
      show Iic (0 : ℝ) ∩ Ici 1 = ∅ from eq_empty_iff_forall_notMem.mpr fun _ h ↦
        not_le_of_gt (lt_of_le_of_lt h.1 zero_lt_one) h.2, measure_empty]
  · rw [Measure.restrict_restrict measurableSet_Ioo,
      show Ioo (0 : ℝ) 1 ∩ Ici 1 = ∅ from eq_empty_iff_forall_notMem.mpr fun _ h ↦
        not_lt_of_ge h.2 h.1.2, Measure.restrict_empty, lintegral_zero_measure]
    exact ENNReal.zero_lt_top

private lemma isSubordinatorLevyMeasure_neg_Ici_one {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    IsSubordinatorLevyMeasure ((negLevyMeasure ν).restrict (Ici 1)) := by
  have hneg := isSpectrallyPositiveLevyMeasure_negLevyMeasure hν
  refine isSubordinatorLevyMeasure_iff.mpr ⟨⟨hneg.1.restrict (Ici 1), ?_⟩, ?_⟩
  · rw [Measure.restrict_apply measurableSet_Iic,
      show Iic (0 : ℝ) ∩ Ici 1 = ∅ from eq_empty_iff_forall_notMem.mpr fun _ h ↦
        not_le_of_gt (lt_of_le_of_lt h.1 zero_lt_one) h.2, measure_empty]
  · rw [Measure.restrict_restrict measurableSet_Ioo,
      show Ioo (0 : ℝ) 1 ∩ Ici 1 = ∅ from eq_empty_iff_forall_notMem.mpr fun _ h ↦
        not_lt_of_ge h.2 h.1.2, Measure.restrict_empty, lintegral_zero_measure]
    exact ENNReal.zero_lt_top

private lemma ae_largeJump_lintegral_rep {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    ∀ᵐ ω ∂canonicalPureJumpLaw ν,
      (∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ {x : ℝ | 1 ≤ |x|}, ENNReal.ofReal |p.2| ∂ω < ∞) ∧
      (∀ t : ℝ, 0 ≤ t →
        posLargeJumpProcess ν t ω = (∫⁻ p in Ioc 0 t ×ˢ Ici 1, ENNReal.ofReal p.2 ∂ω).toReal ∧
        negLargeJumpProcess ν t ω =
          (∫⁻ p in Ioc 0 t ×ˢ Iic (-1), ENNReal.ofReal (-p.2) ∂ω).toReal) := by
  let _ := hν.sigmaFinite
  have hprm := isPRM_canonicalPureJumpLaw hν
  let Λ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod ν
  have hS_fin (n : ℕ) : Λ (Ioc (0 : ℝ) n ×ˢ {x : ℝ | 1 ≤ |x|}) < ∞ := by
    have h_eq : Λ (Ioc (0 : ℝ) n ×ˢ {x : ℝ | 1 ≤ |x|}) =
        ENNReal.ofReal n * ν {x : ℝ | 1 ≤ |x|} := by
      simp [Λ, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc,
        inter_eq_self_of_subset_left Ioc_subset_Ioi_self, Real.volume_Ioc]
    rw [h_eq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (by simpa [Real.norm_eq_abs] using hν.measure_norm_ge_lt_top one_pos)
  have hae_fin : ∀ᵐ ω ∂canonicalPureJumpLaw ν,
      ∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ {x : ℝ | 1 ≤ |x|}, ENNReal.ofReal |p.2| ∂ω < ∞ := by
    rw [ae_all_iff]; intro n
    let A (k : ℕ) : Set (ℝ × ℝ) := Ioc (0 : ℝ) n ×ˢ {x : ℝ | (k : ℝ) + 1 ≤ |x|}
    have hAm (k : ℕ) : MeasurableSet (A k) :=
      measurableSet_Ioc.prod (measurableSet_le measurable_const continuous_abs.measurable)
    have hΛ (k : ℕ) : Λ (A k) < ∞ := by
      have hsub : A k ⊆ Ioc (0 : ℝ) n ×ˢ {x : ℝ | 1 ≤ |x|} :=
        Set.prod_mono Subset.rfl fun x (hx : (k : ℝ) + 1 ≤ |x|) ↦ by
          change (1 : ℝ) ≤ |x|
          linarith [Nat.cast_nonneg (α := ℝ) k]
      exact (measure_mono hsub).trans_lt (hS_fin n)
    have hA_empty : (⋂ k : ℕ, A k) = ∅ := eq_empty_iff_forall_notMem.mpr fun ⟨_, x⟩ hx ↦
      let ⟨k, hk⟩ := exists_nat_gt |x|; hk.not_ge (le_trans (by linarith) (mem_iInter.mp hx k).2)
    filter_upwards [hprm.ae_lt_top (hAm 0) (hΛ 0),
      ae_all_iff.mpr fun k ↦ hprm.ae_exists_eq_natCast (hAm k) (hΛ k)] with ω hω0 hωnat
    have htend : Tendsto (fun k ↦ ω (A k)) atTop (𝓝 0) := by
      simpa [hA_empty, Function.comp_def] using tendsto_measure_iInter_atTop
        (fun k ↦ (hAm k).nullMeasurableSet)
        (fun i j hij p hx ↦ ⟨hx.1, by
          have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
          have hx' : (j : ℝ) + 1 ≤ |p.2| := hx.2
          change (i : ℝ) + 1 ≤ |p.2|
          linarith⟩) ⟨0, hω0.ne⟩
    obtain ⟨K, hK⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds zero_lt_one))
    obtain ⟨m, hm⟩ := hωnat K; dsimp only [id_eq] at hm
    have hk0 : ω (A K) < 1 := hK K le_rfl
    have hAK0 : ω (A K) = 0 := by
      have hm0 : m = 0 := Nat.lt_one_iff.mp (by exact_mod_cast (hm ▸ hk0 : (m : ℝ≥0∞) < 1))
      rw [hm, hm0, Nat.cast_zero]
    have hun : Ioc (0 : ℝ) n ×ˢ {x : ℝ | 1 ≤ |x|} =
        (Ioc (0 : ℝ) n ×ˢ {x : ℝ | 1 ≤ |x| ∧ |x| < (K : ℝ) + 1}) ∪ A K := by
      ext ⟨t, x⟩; simp only [A, mem_prod, mem_Ioc, mem_ofPred_eq, mem_union]
      exact ⟨fun ⟨ht, hx⟩ ↦
          (lt_or_ge |x| ((K : ℝ) + 1)).imp (fun h ↦ ⟨ht, ⟨hx, h⟩⟩) (fun h ↦ ⟨ht, h⟩),
        fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.1⟩) (fun h2 ↦ ⟨h2.1,
          (by linarith [Nat.cast_nonneg (α := ℝ) K] : (1 : ℝ) ≤ (K : ℝ) + 1).trans h2.2⟩)⟩
    rw [hun, lintegral_union (hAm K) (Set.disjoint_prod.mpr (Or.inr (disjoint_left.mpr fun x
        (h1 : 1 ≤ |x| ∧ |x| < (K : ℝ) + 1) (h2 : (K : ℝ) + 1 ≤ |x|) ↦ not_lt_of_ge h2 h1.2))),
      Measure.restrict_eq_zero.mpr hAK0, lintegral_zero_measure, add_zero]
    have hle_K : ∫⁻ p in Ioc (0 : ℝ) n ×ˢ {x : ℝ | 1 ≤ |x| ∧ |x| < (K : ℝ) + 1},
        ENNReal.ofReal |p.2| ∂ω ≤ ENNReal.ofReal ((K : ℝ) + 1) * ω (A 0) := by
      have hsub : Ioc (0 : ℝ) n ×ˢ {x : ℝ | 1 ≤ |x| ∧ |x| < (K : ℝ) + 1} ⊆ A 0 :=
        Set.prod_mono Subset.rfl fun x (hx : 1 ≤ |x| ∧ |x| < (K : ℝ) + 1) ↦ by
          change (0 : ℕ) + (1 : ℝ) ≤ |x|; simpa using hx.1
      rw [← setLIntegral_const (A 0) (ENNReal.ofReal ((K : ℝ) + 1))]
      exact (setLIntegral_mono' (measurableSet_Ioc.prod
        ((measurableSet_le measurable_const continuous_abs.measurable).inter
          (measurableSet_lt continuous_abs.measurable measurable_const))) fun p hp ↦
        ENNReal.ofReal_le_ofReal hp.2.2.le).trans (lintegral_mono_set hsub)
    exact hle_K.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω0)
  filter_upwards [hae_fin] with ω hω
  refine ⟨hω, fun t ht ↦ ?_⟩
  have hpos_eq (u : ℝ) :
      ∫⁻ p in Ioc 0 u ×ˢ Ioi 0, ENNReal.ofReal p.2 ∂((posJumpPRM ω).restrict (univ ×ˢ Ici 1)) =
        ∫⁻ p in Ioc 0 u ×ˢ Ici 1, ENNReal.ofReal p.2 ∂ω := by
    rw [Measure.restrict_restrict (measurableSet_Ioc.prod measurableSet_Ioi),
      posJumpPRM_def, Measure.restrict_restrict ((measurableSet_Ioc.prod measurableSet_Ioi).inter
        (MeasurableSet.univ.prod measurableSet_Ici)),
      Set.prod_inter_prod, Set.prod_inter_prod, inter_univ, inter_univ,
      inter_eq_right.mpr (Ici_subset_Ioi.mpr zero_lt_one),
      inter_eq_left.mpr (Ici_subset_Ioi.mpr zero_lt_one)]
  have hneg_eq (u : ℝ) :
      ∫⁻ p in Ioc 0 u ×ˢ Ioi 0, ENNReal.ofReal p.2 ∂((negJumpPRM ω).restrict (univ ×ˢ Ici 1)) =
        ∫⁻ p in Ioc 0 u ×ˢ Iic (-1), ENNReal.ofReal (-p.2) ∂ω := by
    have hof : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2) :=
      ENNReal.measurable_ofReal.comp measurable_snd
    have hset : (Prod.map id Neg.neg ⁻¹' (Ioc 0 u ×ˢ Ici 1)) ∩ (univ ×ˢ Iio (0 : ℝ)) =
        Ioc 0 u ×ˢ Iic (-1 : ℝ) := by
      ext ⟨a, b⟩; simp only [mem_inter_iff, mem_preimage, Prod.map_apply, id_eq, mem_prod,
        mem_Ioc, mem_Ici, mem_univ, mem_Iio, mem_Iic, true_and]
      exact ⟨fun ⟨⟨ha, hb⟩, _⟩ ↦ ⟨ha, by linarith⟩,
        fun ⟨ha, hb⟩ ↦ ⟨⟨ha, by linarith⟩, by linarith⟩⟩
    rw [Measure.restrict_restrict (measurableSet_Ioc.prod measurableSet_Ioi),
      Set.prod_inter_prod, inter_univ, inter_eq_right.mpr (Ici_subset_Ioi.mpr zero_lt_one),
      negJumpPRM_def, Measure.restrict_map (measurable_id.prodMap measurable_neg)
        (measurableSet_Ioc.prod measurableSet_Ici),
      lintegral_map hof (measurable_id.prodMap measurable_neg),
      Measure.restrict_restrict ((measurable_id.prodMap measurable_neg)
        (measurableSet_Ioc.prod measurableSet_Ici)),
      hset]
    rfl
  have hsub_pos_abs : Ici (1 : ℝ) ⊆ {x : ℝ | 1 ≤ |x|} := fun x hx ↦ by
    change (1 : ℝ) ≤ |x|; rwa [abs_of_nonneg (zero_le_one.trans hx)]
  have hsub_neg_abs : Iic (-1 : ℝ) ⊆ {x : ℝ | 1 ≤ |x|} := fun x hx ↦ by
    change (1 : ℝ) ≤ |x|
    rw [abs_of_nonpos (by linarith [show x ≤ -1 from hx])]
    linarith [show x ≤ -1 from hx]
  have hgood_pos : ∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ), ENNReal.ofReal p.2
      ∂((posJumpPRM ω).restrict (univ ×ˢ Ici 1)) < ∞ := fun n ↦ by
    rw [hpos_eq n]
    refine (setLIntegral_mono' (measurableSet_Ioc.prod measurableSet_Ici) fun p hp ↦
      ENNReal.ofReal_le_ofReal (le_abs_self p.2)).trans_lt
      ((lintegral_mono_set (Set.prod_mono Subset.rfl hsub_pos_abs)).trans_lt (hω n))
  have hgood_neg : ∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ), ENNReal.ofReal p.2
      ∂((negJumpPRM ω).restrict (univ ×ˢ Ici 1)) < ∞ := fun n ↦ by
    rw [hneg_eq n]
    refine (setLIntegral_mono' (measurableSet_Ioc.prod measurableSet_Iic) fun p hp ↦
      ENNReal.ofReal_le_ofReal (neg_le_abs p.2)).trans_lt
      ((lintegral_mono_set (Set.prod_mono Subset.rfl hsub_neg_abs)).trans_lt (hω n))
  classical
  refine ⟨?_, ?_⟩
  · rw [posLargeJumpProcess_def, oneSidedLargeJump_def, prmSubordinator_def, ite_eq_left_iff.mpr
        fun hc ↦ absurd ⟨isSubordinatorLevyMeasure_pos_Ici_one hν, ht, hgood_pos⟩ hc, hpos_eq t]
  · rw [negLargeJumpProcess_def, oneSidedLargeJump_def, prmSubordinator_def, ite_eq_left_iff.mpr
        fun hc ↦ absurd ⟨isSubordinatorLevyMeasure_neg_Ici_one hν, ht, hgood_neg⟩ hc, hneg_eq t]

/-- Almost surely under `canonicalPureJumpLaw ν`, large-jump increments on `(s, t]` equal the
real-valued point-measure integrals over `Ioc s t ×ˢ Ici 1` and `Ioc s t ×ˢ Iic (-1)`. -/
theorem ae_largeJump_Ioc_sub_rep {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    ∀ᵐ ω ∂canonicalPureJumpLaw ν,
      (∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ {x : ℝ | 1 ≤ |x|}, ENNReal.ofReal |p.2| ∂ω < ∞) ∧
      (∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
        posLargeJumpProcess ν t ω - posLargeJumpProcess ν s ω =
          (∫⁻ p in Ioc s t ×ˢ Ici 1, ENNReal.ofReal p.2 ∂ω).toReal ∧
        negLargeJumpProcess ν t ω - negLargeJumpProcess ν s ω =
          (∫⁻ p in Ioc s t ×ˢ Iic (-1), ENNReal.ofReal (-p.2) ∂ω).toReal) := by
  filter_upwards [ae_largeJump_lintegral_rep hν] with ω ⟨hfin, hrep⟩
  refine ⟨hfin, fun s t hs hst ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have hdisj : Disjoint (Ioc 0 s) (Ioc s t) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
  have hsub_pos_abs : Ici (1 : ℝ) ⊆ {x : ℝ | 1 ≤ |x|} := fun x hx ↦ by
    change (1 : ℝ) ≤ |x|; rwa [abs_of_nonneg (zero_le_one.trans hx)]
  have hsub_neg_abs : Iic (-1 : ℝ) ⊆ {x : ℝ | 1 ≤ |x|} := fun x hx ↦ by
    change (1 : ℝ) ≤ |x|
    rw [abs_of_nonpos (by linarith [show x ≤ -1 from hx])]
    linarith [show x ≤ -1 from hx]
  have hpos_fin : ∫⁻ p in Ioc 0 t ×ˢ Ici 1, ENNReal.ofReal p.2 ∂ω ≠ ∞ := by
    refine ((setLIntegral_mono' (measurableSet_Ioc.prod measurableSet_Ici) fun p _ ↦
      ENNReal.ofReal_le_ofReal (le_abs_self p.2)).trans_lt ?_).ne
    exact (lintegral_mono_set (Set.prod_mono (Ioc_subset_Ioc_right hn) hsub_pos_abs)).trans_lt
      (hfin n)
  have hneg_fin : ∫⁻ p in Ioc 0 t ×ˢ Iic (-1), ENNReal.ofReal (-p.2) ∂ω ≠ ∞ := by
    refine ((setLIntegral_mono' (measurableSet_Ioc.prod measurableSet_Iic) fun p _ ↦
      ENNReal.ofReal_le_ofReal (neg_le_abs p.2)).trans_lt ?_).ne
    exact (lintegral_mono_set (Set.prod_mono (Ioc_subset_Ioc_right hn) hsub_neg_abs)).trans_lt
      (hfin n)
  have hpos_add : ∫⁻ p in Ioc 0 t ×ˢ Ici 1, ENNReal.ofReal p.2 ∂ω =
      (∫⁻ p in Ioc 0 s ×ˢ Ici 1, ENNReal.ofReal p.2 ∂ω) +
        ∫⁻ p in Ioc s t ×ˢ Ici 1, ENNReal.ofReal p.2 ∂ω := by
    have hset : Ioc 0 t ×ˢ Ici (1 : ℝ) =
        (Ioc 0 s ×ˢ Ici (1 : ℝ)) ∪ (Ioc s t ×ˢ Ici (1 : ℝ)) := by
      rw [← union_prod, Ioc_union_Ioc_eq_Ioc hs hst]
    rw [hset, lintegral_union (measurableSet_Ioc.prod measurableSet_Ici)
      (Set.disjoint_prod.mpr (Or.inl hdisj))]
  have hneg_add : ∫⁻ p in Ioc 0 t ×ˢ Iic (-1), ENNReal.ofReal (-p.2) ∂ω =
      (∫⁻ p in Ioc 0 s ×ˢ Iic (-1), ENNReal.ofReal (-p.2) ∂ω) +
        ∫⁻ p in Ioc s t ×ˢ Iic (-1), ENNReal.ofReal (-p.2) ∂ω := by
    have hset : Ioc 0 t ×ˢ Iic (-1 : ℝ) =
        (Ioc 0 s ×ˢ Iic (-1 : ℝ)) ∪ (Ioc s t ×ˢ Iic (-1 : ℝ)) := by
      rw [← union_prod, Ioc_union_Ioc_eq_Ioc hs hst]
    rw [hset, lintegral_union (measurableSet_Ioc.prod measurableSet_Iic)
      (Set.disjoint_prod.mpr (Or.inl hdisj))]
  refine ⟨?_, ?_⟩
  · rw [(hrep t (hs.trans hst)).1, (hrep s hs).1, hpos_add,
      ENNReal.toReal_add (fun h ↦ hpos_fin (by rw [hpos_add, h, top_add]))
        (fun h ↦ hpos_fin (by rw [hpos_add, h, add_top])), add_sub_cancel_left]
  · rw [(hrep t (hs.trans hst)).2, (hrep s hs).2, hneg_add,
      ENNReal.toReal_add (fun h ↦ hneg_fin (by rw [hneg_add, h, top_add]))
        (fun h ↦ hneg_fin (by rw [hneg_add, h, add_top])), add_sub_cancel_left]

/-- **Unit-interval tail bound for `largeJumpModulusProcess`**: for any Lévy measure `ν`, `k : ℕ`,
and `u > 1`, the probability that the unit-interval increment on `(k, k + 1]` exceeds `u` is at
most `exp (ν.real {|x| ≥ 1} * (e - 1) - √u) + 2 * ν {|x| > √u}`. -/
theorem measure_largeJumpModulusProcess_unit_increment_gt_le {ν : Measure ℝ} (hν : IsLevyMeasure ν)
    (k : ℕ) {u : ℝ} (hu : 1 < u) :
    canonicalPureJumpLaw ν
        {ω | u < largeJumpModulusProcess ν ((k : ℝ) + 1) ω - largeJumpModulusProcess ν k ω} ≤
      ENNReal.ofReal (Real.exp (ν.real {x : ℝ | 1 ≤ |x|} * (Real.exp 1 - 1) - Real.sqrt u)) +
        2 * ν {x : ℝ | Real.sqrt u < |x|} := by
  let _ := hν.sigmaFinite
  let P := canonicalPureJumpLaw ν
  let _ := isProbabilityMeasure_canonicalPureJumpLaw hν
  have hprm := isPRM_canonicalPureJumpLaw hν
  let Λ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod ν
  let B : Set (ℝ × ℝ) := Ioc (k : ℝ) ((k : ℝ) + 1) ×ˢ {x : ℝ | 1 ≤ |x|}
  let B_le : Set (ℝ × ℝ) := Ioc (k : ℝ) ((k : ℝ) + 1) ×ˢ {x : ℝ | 1 ≤ |x| ∧ |x| ≤ Real.sqrt u}
  let B_gt : Set (ℝ × ℝ) := Ioc (k : ℝ) ((k : ℝ) + 1) ×ˢ {x : ℝ | Real.sqrt u < |x|}
  have hBm : MeasurableSet B :=
    measurableSet_Ioc.prod (measurableSet_le measurable_const continuous_abs.measurable)
  have hBle_m : MeasurableSet B_le :=
    measurableSet_Ioc.prod ((measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const))
  have hBgt_m : MeasurableSet B_gt :=
    measurableSet_Ioc.prod (measurableSet_lt measurable_const continuous_abs.measurable)
  have hsqrt_gt1 : 1 < Real.sqrt u := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hu
  have hB_split : B = B_le ∪ B_gt := by
    ext ⟨t, x⟩; simp only [B, B_le, B_gt, mem_prod, mem_Ioc, mem_ofPred_eq, mem_union]
    exact ⟨fun ⟨ht, hx⟩ ↦
        (le_or_gt |x| (Real.sqrt u)).imp (fun h ↦ ⟨ht, ⟨hx, h⟩⟩) (fun h ↦ ⟨ht, h⟩),
      fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.1⟩) (fun h2 ↦ ⟨h2.1, hsqrt_gt1.le.trans h2.2.le⟩)⟩
  have hB_disj : Disjoint B_le B_gt :=
    Set.disjoint_prod.mpr (Or.inr (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2))
  have hΛ_B : Λ B = ν {x : ℝ | 1 ≤ |x|} := by
    simp [Λ, B, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (Nat.cast_nonneg k))),
      Real.volume_Ioc]
  have hΛ_Bgt : Λ B_gt = ν {x : ℝ | Real.sqrt u < |x|} := by
    simp [Λ, B_gt, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (Nat.cast_nonneg k))),
      Real.volume_Ioc]
  have hΛ_B_fin : Λ B < ∞ := by
    rw [hΛ_B]
    simpa [Real.norm_eq_abs] using hν.measure_norm_ge_lt_top one_pos
  have hΛ_Bgt_fin : Λ B_gt < ∞ := by
    rw [hΛ_Bgt]
    exact IsLevyMeasure.measure_abs_gt_lt_top hν (zero_lt_one.trans hsqrt_gt1)
  have hsub_ae : {ω | u < largeJumpModulusProcess ν ((k : ℝ) + 1) ω - largeJumpModulusProcess ν k ω}
      ≤ᵐ[P] ({ω | ENNReal.ofReal (Real.sqrt u) < ω B} ∪ {ω | 1 ≤ ω B_gt}) := by
    rw [ae_subset]
    have hnull :
        {ω | u < largeJumpModulusProcess ν ((k : ℝ) + 1) ω - largeJumpModulusProcess ν k ω} \
        ({ω | ENNReal.ofReal (Real.sqrt u) < ω B} ∪ {ω | 1 ≤ ω B_gt}) ⊆
        {ω | ¬ ((∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ {x : ℝ | 1 ≤ |x|}, ENNReal.ofReal |p.2| ∂ω < ∞) ∧
          (∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
            posLargeJumpProcess ν t ω - posLargeJumpProcess ν s ω =
              (∫⁻ p in Ioc s t ×ˢ Ici 1, ENNReal.ofReal p.2 ∂ω).toReal ∧
            negLargeJumpProcess ν t ω - negLargeJumpProcess ν s ω =
              (∫⁻ p in Ioc s t ×ˢ Iic (-1), ENNReal.ofReal (-p.2) ∂ω).toReal))} ∪
        {ω | ¬ ∃ n : ℕ, ω B_gt = n} := by
      rintro ω ⟨hgt, hnot⟩
      by_contra hgood
      simp only [mem_union, mem_ofPred_eq, not_or, Classical.not_not] at hgood hnot
      obtain ⟨⟨hfin, hrep⟩, ⟨m, hm⟩⟩ := hgood
      have hB_le_sqrt : ω B ≤ ENNReal.ofReal (Real.sqrt u) := not_lt.mp hnot.1
      have hBgt_lt1 : ω B_gt < 1 := not_le.mp hnot.2
      have hBgt_zero : ω B_gt = 0 := by
        have hm0 : m = 0 := Nat.lt_one_iff.mp (by exact_mod_cast (hm ▸ hBgt_lt1 : (m : ℝ≥0∞) < 1))
        rw [hm, hm0, Nat.cast_zero]
      have hinc_eq : largeJumpModulusProcess ν ((k : ℝ) + 1) ω - largeJumpModulusProcess ν k ω =
          (∫⁻ p in B, ENNReal.ofReal |p.2| ∂ω).toReal := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have h1 := hrep hk0 (le_add_of_nonneg_right zero_le_one)
        have hB_pn : B = (Ioc (k : ℝ) ((k : ℝ) + 1) ×ˢ Ici 1) ∪
            (Ioc (k : ℝ) ((k : ℝ) + 1) ×ˢ Iic (-1)) := by
          ext ⟨t, x⟩; simp only [B, mem_prod, mem_Ioc, mem_ofPred_eq, mem_union, mem_Ici, mem_Iic]
          exact ⟨fun ⟨ht, hx⟩ ↦ (le_abs'.mp hx).elim
              (fun h ↦ Or.inr ⟨ht, h⟩) (fun h ↦ Or.inl ⟨ht, h⟩),
            fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, le_abs'.mpr (Or.inr h1.2)⟩)
              (fun h2 ↦ ⟨h2.1, le_abs'.mpr (Or.inl h2.2)⟩)⟩
        have hdisj_pn : Disjoint (Ioc (k : ℝ) ((k : ℝ) + 1) ×ˢ Ici (1 : ℝ))
            (Ioc (k : ℝ) ((k : ℝ) + 1) ×ˢ Iic (-1 : ℝ)) :=
          Set.disjoint_prod.mpr
            (Or.inr (disjoint_left.mpr fun (x : ℝ) (h1 : 1 ≤ x) (h2 : x ≤ -1) ↦ by linarith))
        have hfin_B : ∫⁻ p in B, ENNReal.ofReal |p.2| ∂ω ≠ ∞ :=
          ((lintegral_mono_set (Set.prod_mono
            (Ioc_subset_Ioc (by positivity) (by push_cast; exact le_rfl)) Subset.rfl)).trans_lt
            (hfin (k + 1))).ne
        have hlin_B : ∫⁻ p in B, ENNReal.ofReal |p.2| ∂ω =
            (∫⁻ p in Ioc (k : ℝ) ((k : ℝ) + 1) ×ˢ Ici (1 : ℝ), ENNReal.ofReal p.2 ∂ω) +
              ∫⁻ p in Ioc (k : ℝ) ((k : ℝ) + 1) ×ˢ Iic (-1 : ℝ), ENNReal.ofReal (-p.2) ∂ω := by
          rw [hB_pn, lintegral_union (measurableSet_Ioc.prod (measurableSet_Iic (a := (-1 : ℝ))))
            hdisj_pn]
          congr 1
          · exact setLIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ici) fun p hp ↦ by
              rw [abs_of_nonneg (zero_le_one.trans hp.2)]
          · exact setLIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Iic) fun p hp ↦ by
              rw [abs_of_nonpos (hp.2.trans (by norm_num))]
        rw [largeJumpModulusProcess_def, largeJumpModulusProcess_def,
          show posLargeJumpProcess ν ((k : ℝ) + 1) ω + negLargeJumpProcess ν ((k : ℝ) + 1) ω -
            (posLargeJumpProcess ν k ω + negLargeJumpProcess ν k ω) =
            (posLargeJumpProcess ν ((k : ℝ) + 1) ω - posLargeJumpProcess ν k ω) +
              (negLargeJumpProcess ν ((k : ℝ) + 1) ω - negLargeJumpProcess ν k ω) by ring,
          h1.1, h1.2, hlin_B,
          ENNReal.toReal_add (fun h ↦ hfin_B (by rw [hlin_B, h, top_add]))
            (fun h ↦ hfin_B (by rw [hlin_B, h, add_top]))]
      have hu0 : 0 ≤ u := zero_le_one.trans hu.le
      have hlin_le : ∫⁻ p in B, ENNReal.ofReal |p.2| ∂ω ≤ ENNReal.ofReal u := by
        rw [hB_split, lintegral_union hBgt_m hB_disj, Measure.restrict_eq_zero.mpr hBgt_zero,
          lintegral_zero_measure, add_zero]
        calc ∫⁻ p in B_le, ENNReal.ofReal |p.2| ∂ω
            ≤ ∫⁻ _ in B_le, ENNReal.ofReal (Real.sqrt u) ∂ω :=
                setLIntegral_mono' hBle_m fun p hp ↦ ENNReal.ofReal_le_ofReal hp.2.2
          _ = ENNReal.ofReal (Real.sqrt u) * ω B_le := setLIntegral_const _ _
          _ ≤ ENNReal.ofReal (Real.sqrt u) * ω B :=
                mul_le_mul_right (measure_mono (hB_split ▸ subset_union_left)) _
          _ ≤ ENNReal.ofReal (Real.sqrt u) * ENNReal.ofReal (Real.sqrt u) :=
                mul_le_mul_right hB_le_sqrt _
          _ = ENNReal.ofReal u := by
                rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg u), Real.mul_self_sqrt hu0]
      have htoReal_le : (∫⁻ p in B, ENNReal.ofReal |p.2| ∂ω).toReal ≤ u :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_le).trans_eq (ENNReal.toReal_ofReal hu0)
      have hgt' : u < largeJumpModulusProcess ν ((k : ℝ) + 1) ω - largeJumpModulusProcess ν k ω :=
        hgt
      rw [hinc_eq] at hgt'
      linarith
    exact measure_mono_null hnull
      (measure_union_null (ae_iff.mp (ae_largeJump_Ioc_sub_rep hν))
        (ae_iff.mp (hprm.ae_exists_eq_natCast hBgt_m hΛ_Bgt_fin)))
  let r : ℝ≥0 := (Λ B).toNNReal
  have hr_eq : (r : ℝ) = ν.real {x : ℝ | 1 ≤ |x|} := by
    dsimp only [r]
    rw [ENNReal.coe_toNNReal_eq_toReal, hΛ_B]
    rfl
  have hlaw_B := hprm.hasLaw hBm hΛ_B_fin
  have hprob1 : P {ω | ENNReal.ofReal (Real.sqrt u) < ω B} ≤
      ENNReal.ofReal (Real.exp (ν.real {x : ℝ | 1 ≤ |x|} * (Real.exp 1 - 1) - Real.sqrt u)) := by
    have hmap : P {ω | ENNReal.ofReal (Real.sqrt u) < ω B} =
        (poissonMeasure r) {n : ℕ | Real.sqrt u < (n : ℝ)} := by
      have hm := congrArg (fun μ : Measure ℝ≥0∞ ↦ μ (Ioi (ENNReal.ofReal (Real.sqrt u))))
        hlaw_B.map_eq
      rw [show (fun ω : Measure (ℝ × ℝ) ↦ (id ω) B) = (fun ω ↦ ω B) from rfl,
        Measure.map_apply (Measure.measurable_coe hBm) measurableSet_Ioi,
        Measure.map_apply Measurable.of_discrete measurableSet_Ioi] at hm
      exact hm.trans (by
        congr 1; ext n
        simp only [mem_preimage, mem_Ioi, mem_ofPred_eq]
        constructor
        · intro h
          by_contra hle; push Not at hle
          have h1 : (n : ℝ≥0∞) ≤ ENNReal.ofReal (Real.sqrt u) := by
            simpa using ENNReal.ofReal_le_ofReal hle
          exact not_lt_of_ge h1 h
        · intro h
          have hn0 : n ≠ 0 := by rintro rfl; simp at h; linarith
          exact (ENNReal.ofReal_lt_natCast hn0).mpr h)
    rw [hmap]
    have hmarkov : ENNReal.ofReal (Real.exp (Real.sqrt u)) *
        (poissonMeasure r) {n : ℕ | Real.sqrt u < (n : ℝ)} ≤
        ∫⁻ n : ℕ, ENNReal.ofReal (Real.exp (n : ℝ)) ∂(poissonMeasure r) := by
      have hsub : {n : ℕ | Real.sqrt u < (n : ℝ)} ⊆
          {n : ℕ | ENNReal.ofReal (Real.exp (Real.sqrt u)) ≤ ENNReal.ofReal (Real.exp (n : ℝ))} :=
        fun n (hn : Real.sqrt u < (n : ℝ)) ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hn.le)
      exact (mul_le_mul_right (measure_mono hsub) _).trans
        (mul_meas_ge_le_lintegral₀ (by fun_prop) _)
    have hmgf : ∫⁻ n : ℕ, ENNReal.ofReal (Real.exp (n : ℝ)) ∂(poissonMeasure r) =
        ENNReal.ofReal (Real.exp ((r : ℝ) * (Real.exp 1 - 1))) := by
      have hint_exp : Integrable (fun n : ℕ ↦ Real.exp (n : ℝ)) (poissonMeasure r) := by
        have h1 := (integrable_map_measure (f := (Nat.cast : ℕ → ℝ))
          (g := fun x : ℝ ↦ Real.exp (1 * x))
          (by fun_prop) Measurable.of_discrete.aemeasurable).mp
          (TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure r 1)
        simpa [Function.comp_def, one_mul] using h1
      rw [← ofReal_integral_eq_lintegral_ofReal hint_exp (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
      congr 1
      have hmgf1 := (TauCeti.Probability.mgf_id_map_natCast (poissonMeasure r) 1).trans
        (TauCeti.Probability.pgf_poissonMeasure r (Real.exp 1))
      change ∫ x : ℝ, Real.exp (1 * x) ∂((poissonMeasure r).map Nat.cast) = _ at hmgf1
      rw [integral_map Measurable.of_discrete.aemeasurable (by fun_prop)] at hmgf1
      simpa [one_mul] using hmgf1
    rw [hmgf, hr_eq] at hmarkov
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_nonneg _)]
    have hmarkov' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
      ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hmarkov'
    rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _)]
    exact hmarkov'
  have hprob2 : P {ω | 1 ≤ ω B_gt} ≤ 2 * ν {x : ℝ | Real.sqrt u < |x|} := by
    have hmarkov : P {ω | 1 ≤ ω B_gt} ≤ ∫⁻ ω, ω B_gt ∂P := by
      simpa using mul_meas_ge_le_lintegral₀ (Measure.measurable_coe hBgt_m).aemeasurable (1 : ℝ≥0∞)
    have hmean : ∫⁻ ω, ω B_gt ∂P = Λ B_gt := by
      let _ := hν.sigmaFinite
      rw [show P = Λ.poissonLaw from canonicalPureJumpLaw_def ν]
      have hj := Measure.lintegral_join (m := Λ.poissonLaw)
        (measurable_const.indicator hBgt_m).aemeasurable (f := B_gt.indicator (fun _ ↦ 1))
      rw [Measure.join_poissonLaw] at hj
      simp_rw [lintegral_indicator_const hBgt_m, one_mul] at hj
      exact hj.symm
    calc P {ω | 1 ≤ ω B_gt}
        ≤ Λ B_gt := hmarkov.trans_eq hmean
      _ = 1 * ν {x : ℝ | Real.sqrt u < |x|} := by rw [one_mul, hΛ_Bgt]
      _ ≤ 2 * ν {x : ℝ | Real.sqrt u < |x|} :=
          mul_le_mul_left (by norm_num : (1 : ℝ≥0∞) ≤ 2) _
  calc P {ω | u < largeJumpModulusProcess ν ((k : ℝ) + 1) ω - largeJumpModulusProcess ν k ω}
      ≤ P ({ω | ENNReal.ofReal (Real.sqrt u) < ω B} ∪ {ω | 1 ≤ ω B_gt}) :=
          measure_mono_ae hsub_ae
    _ ≤ P {ω | ENNReal.ofReal (Real.sqrt u) < ω B} + P {ω | 1 ≤ ω B_gt} :=
          measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (ν.real {x : ℝ | 1 ≤ |x|} * (Real.exp 1 - 1) - Real.sqrt u)) +
          2 * ν {x : ℝ | Real.sqrt u < |x|} :=
          add_le_add hprob1 hprob2

private lemma summable_exp_neg_sqrt_exp_rpow {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) (A : ℝ) :
    Summable (fun k : ℕ ↦
      Real.exp (A - Real.sqrt ((1 / 2) * Real.exp (c * ((k : ℝ) + 1) ^ β)))) := by
  let m : ℕ := ⌈4 / β⌉₊ + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hmβ : 4 ≤ (m : ℝ) * β := by
    have h1 : 4 / β ≤ (⌈4 / β⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : 4 ≤ (⌈4 / β⌉₊ : ℝ) * β := (div_le_iff₀ hβ).mp h1
    dsimp [m]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) ⌈4 / β⌉₊]
  let c₁ : ℝ := Real.sqrt (1 / 2) * (c / (2 * (m : ℝ))) ^ m
  have hc₁ : 0 < c₁ := by positivity
  have hbound (k : ℕ) :
      Real.exp (A - Real.sqrt ((1 / 2) * Real.exp (c * ((k : ℝ) + 1) ^ β))) ≤
        (Real.exp A / c₁) * (((k : ℝ) + 1) ^ 2)⁻¹ := by
    let x : ℝ := (k : ℝ) + 1
    have hx1 : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hx_pos : 0 < x := zero_lt_one.trans_le hx1
    let z : ℝ := (c / 2) * x ^ β
    have hz : 0 ≤ z := by positivity
    have hexp_z : (z / (m : ℝ)) ^ m ≤ Real.exp z := by
      have h1 : z / (m : ℝ) ≤ Real.exp (z / (m : ℝ)) := by
        linarith [Real.add_one_le_exp (z / (m : ℝ))]
      calc (z / (m : ℝ)) ^ m
          ≤ (Real.exp (z / (m : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) h1 m
        _ = Real.exp ((m : ℝ) * (z / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
        _ = Real.exp z := by congr 1; field_simp
    have hsqrt_eq : Real.sqrt ((1 / 2) * Real.exp (c * x ^ β)) =
        Real.sqrt (1 / 2) * Real.exp z := by
      rw [Real.sqrt_mul (by norm_num),
        show c * x ^ β = 2 * z by dsimp [z]; ring,
        show (2 : ℝ) * z = z + z by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_nonneg z)]
    have hx_pow : x ^ 2 ≤ (x ^ β) ^ m := by
      rw [← Real.rpow_natCast (x ^ β) m, ← Real.rpow_mul hx_pos.le]
      have h2_le : (2 : ℝ) ≤ β * (m : ℝ) := by linarith
      calc x ^ (2 : ℕ) = x ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast x 2).symm
        _ ≤ x ^ (β * (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1 h2_le
    have hsqrt_ge : c₁ * x ^ 2 ≤ Real.sqrt ((1 / 2) * Real.exp (c * x ^ β)) := by
      rw [hsqrt_eq]
      calc c₁ * x ^ 2
          = Real.sqrt (1 / 2) * ((c / (2 * (m : ℝ))) ^ m * x ^ 2) := by dsimp [c₁]; ring
        _ ≤ Real.sqrt (1 / 2) * ((c / (2 * (m : ℝ))) ^ m * (x ^ β) ^ m) := by gcongr
        _ = Real.sqrt (1 / 2) * (z / (m : ℝ)) ^ m := by
              rw [← mul_pow]; congr 2; dsimp [z]; ring
        _ ≤ Real.sqrt (1 / 2) * Real.exp z := by gcongr
    have hexp_inv : Real.exp (-Real.sqrt ((1 / 2) * Real.exp (c * x ^ β))) ≤
        (c₁ * x ^ 2)⁻¹ := by
      have h1 : Real.exp (-(c₁ * x ^ 2)) ≤ (c₁ * x ^ 2)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (c₁ * x ^ 2)])
      exact (Real.exp_le_exp.mpr (neg_le_neg hsqrt_ge)).trans h1
    rw [sub_eq_add_neg, Real.exp_add]
    calc Real.exp A * Real.exp (-Real.sqrt ((1 / 2) * Real.exp (c * x ^ β)))
        ≤ Real.exp A * (c₁ * x ^ 2)⁻¹ := by gcongr
      _ = (Real.exp A / c₁) * (x ^ 2)⁻¹ := by rw [mul_inv, div_eq_mul_inv]; ring
  have hsumm_shift : Summable (fun k : ℕ ↦ (Real.exp A / c₁) * (((k : ℝ) + 1) ^ 2)⁻¹) := by
    have hbase : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num : 1 < 2)
    have hshift : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff 1).mpr hbase
    simpa using hshift.mul_left (Real.exp A / c₁)
  exact Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) hbound hsumm_shift

/-- Almost surely under `canonicalPureJumpLaw ν`, when the Borel–Cantelli tail sum converges for
all `c > 0`, `largeJumpProcess ν` satisfies `|largeJumpProcess ν t ω| ≤ C * exp (c * t ^ β)`
for all `c > 0` and all `t ≥ 0`. -/
theorem ae_exists_exp_bound_largeJumpProcess_of_summable {ν : Measure ℝ} (hν : IsLevyMeasure ν)
    {β : ℝ} (hβ : 0 < β)
    (hsum : ∀ c > 0, Summable (fun k : ℕ ↦
      ν.real {x : ℝ | Real.sqrt ((1 / 2) * Real.exp (c * ((k : ℝ) + 1) ^ β)) < |x|})) :
    ∀ᵐ ω ∂canonicalPureJumpLaw ν,
      ∀ c > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
        |largeJumpProcess ν t ω| ≤ C * Real.exp (c * t ^ β) := by
  let _ := isProbabilityMeasure_canonicalPureJumpLaw hν
  let P := canonicalPureJumpLaw ν
  have hrat : ∀ᵐ ω ∂P, ∀ q : {q : ℚ // 0 < q},
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
        largeJumpModulusProcess ν t ω ≤ C * Real.exp ((q.1 : ℝ) * t ^ β) := by
    rw [ae_all_iff]
    rintro ⟨q, hq⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
    let c₀ : ℝ := (q : ℝ) / (2 * (2 : ℝ) ^ β)
    have hc₀ : 0 < c₀ := by positivity
    let u (k : ℕ) : ℝ := (1 / 2 : ℝ) * Real.exp (c₀ * ((k : ℝ) + 1) ^ β)
    have hu_lim : Tendsto u atTop atTop := by
      have hpow : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ β) atTop atTop :=
        (tendsto_rpow_atTop hβ).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact (Real.tendsto_exp_atTop.comp (hpow.const_mul_atTop hc₀)).const_mul_atTop (by norm_num)
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hu_lim.eventually (eventually_gt_atTop (1 : ℝ)))
    let E (k : ℕ) : Set (Measure (ℝ × ℝ)) :=
      {ω | u k < largeJumpModulusProcess ν ((k : ℝ) + 1) ω - largeJumpModulusProcess ν k ω}
    let lam : ℝ := ν.real {x : ℝ | 1 ≤ |x|}
    have hterm (k : ℕ) : P (E (k + K₀)) ≤
        ENNReal.ofReal (Real.exp (lam * (Real.exp 1 - 1) - Real.sqrt (u (k + K₀))) +
          2 * ν.real {x : ℝ | Real.sqrt (u (k + K₀)) < |x|}) := by
      have hu_gt1 : 1 < u (k + K₀) := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
      have hsqrt_pos : 0 < Real.sqrt (u (k + K₀)) :=
        zero_lt_one.trans (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hu_gt1)
      have hfin : ν {x : ℝ | Real.sqrt (u (k + K₀)) < |x|} ≠ ∞ :=
        (IsLevyMeasure.measure_abs_gt_lt_top hν hsqrt_pos).ne
      calc P (E (k + K₀))
          ≤ ENNReal.ofReal (Real.exp (lam * (Real.exp 1 - 1) - Real.sqrt (u (k + K₀)))) +
              2 * ν {x : ℝ | Real.sqrt (u (k + K₀)) < |x|} :=
              measure_largeJumpModulusProcess_unit_increment_gt_le hν (k + K₀) hu_gt1
        _ = ENNReal.ofReal (Real.exp (lam * (Real.exp 1 - 1) - Real.sqrt (u (k + K₀))) +
              2 * ν.real {x : ℝ | Real.sqrt (u (k + K₀)) < |x|}) := by
              rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul zero_le_two,
                ← ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity), Measure.real]
    have hsumm_rhs : Summable (fun k : ℕ ↦
        Real.exp (lam * (Real.exp 1 - 1) - Real.sqrt (u (k + K₀))) +
          2 * ν.real {x : ℝ | Real.sqrt (u (k + K₀)) < |x|}) := by
      have hs1 := (summable_nat_add_iff K₀).mpr
        (summable_exp_neg_sqrt_exp_rpow hβ hc₀ (lam * (Real.exp 1 - 1)))
      have hs2 := ((summable_nat_add_iff K₀).mpr (hsum c₀ hc₀)).mul_left 2
      exact hs1.add hs2
    have hsum_ne : ∑' k, P (E (k + K₀)) ≠ ∞ := by
      refine ne_of_lt ((tsum_le_tsum hterm).trans_lt ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm_rhs]
      exact ENNReal.ofReal_lt_top
    filter_upwards [show ∀ᵐ ω ∂P, ω ∉ limsup (fun k ↦ E (k + K₀)) atTop by
      rw [ae_iff]
      simpa only [Classical.not_not, Set.ofPred_mem_eq] using
        measure_limsup_atTop_eq_zero hsum_ne] with ω hω
    rw [mem_limsup_iff_frequently_mem, Filter.not_frequently, Filter.eventually_atTop] at hω
    obtain ⟨K₁, hK₁⟩ := hω
    let K : ℕ := max 1 (K₁ + K₀)
    have hK1 : 1 ≤ K := le_max_left _ _
    have hstep_le {k : ℕ} (hk : K ≤ k) :
        largeJumpModulusProcess ν ((k : ℝ) + 1) ω - largeJumpModulusProcess ν k ω ≤ u k := by
      by_contra hgt; push Not at hgt
      have hge_K0 : K₀ ≤ k := (Nat.le_add_left K₀ K₁).trans ((le_max_right 1 _).trans hk)
      refine hK₁ (k - K₀) (by omega) ?_
      change u (k - K₀ + K₀) <
        largeJumpModulusProcess ν (((k - K₀ + K₀ : ℕ) : ℝ) + 1) ω -
          largeJumpModulusProcess ν ((k - K₀ + K₀ : ℕ) : ℝ) ω
      rwa [Nat.sub_add_cancel hge_K0]
    let m : ℕ := ⌈1 / β⌉₊ + 1
    have hmβ : 1 ≤ (m : ℝ) * β := by
      have h1 : 1 / β ≤ (⌈1 / β⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : 1 ≤ (⌈1 / β⌉₊ : ℝ) * β := (div_le_iff₀ hβ).mp h1
      dsimp [m]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) ⌈1 / β⌉₊]
    let C₁ : ℝ := (1 / 2) * (c₀ / (m : ℝ))⁻¹ ^ m
    have hC₁ : 0 ≤ C₁ := by positivity
    have hpoly_exp (y : ℝ) (hy : 1 ≤ y) :
        y * Real.exp (c₀ * y ^ β) ≤ (2 * C₁) * Real.exp (2 * c₀ * y ^ β) := by
      have hy_pos : 0 < y := zero_lt_one.trans_le hy
      let z : ℝ := c₀ * y ^ β
      have hz : 0 ≤ z := by positivity
      have hexp_z : (z / (m : ℝ)) ^ m ≤ Real.exp z := by
        have h1 : z / (m : ℝ) ≤ Real.exp (z / (m : ℝ)) := by
          linarith [Real.add_one_le_exp (z / (m : ℝ))]
        calc (z / (m : ℝ)) ^ m
            ≤ (Real.exp (z / (m : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) h1 m
          _ = Real.exp ((m : ℝ) * (z / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
          _ = Real.exp z := by congr 1; exact mul_div_cancel₀ z (by positivity)
      have hy_le : y ≤ (y ^ β) ^ m := by
        rw [← Real.rpow_natCast (y ^ β) m, ← Real.rpow_mul hy_pos.le]
        calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
          _ ≤ y ^ (β * (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le hy (by linarith)
      have hy_le' : y ≤ (c₀ / (m : ℝ))⁻¹ ^ m * Real.exp z := by
        have hm_pos : (0 : ℝ) < m := by positivity
        have hcm_pos : 0 < c₀ / (m : ℝ) := by positivity
        calc y ≤ (y ^ β) ^ m := hy_le
          _ = (c₀ / (m : ℝ))⁻¹ ^ m * (z / (m : ℝ)) ^ m := by
              rw [← mul_pow]; congr 1; dsimp [z]; field_simp
          _ ≤ (c₀ / (m : ℝ))⁻¹ ^ m * Real.exp z := by gcongr
      calc y * Real.exp (c₀ * y ^ β)
          ≤ ((c₀ / (m : ℝ))⁻¹ ^ m * Real.exp z) * Real.exp z := by gcongr
        _ = (2 * C₁) * (Real.exp z * Real.exp z) := by dsimp [C₁]; ring
        _ = (2 * C₁) * Real.exp (2 * c₀ * y ^ β) := by
              rw [← Real.exp_add]; congr 2; dsimp [z]; ring
    let C : ℝ := largeJumpModulusProcess ν K ω + 2 * C₁
    refine ⟨C, add_nonneg (largeJumpModulusProcess_nonneg ν K ω) (by positivity), fun t ht ↦ ?_⟩
    rcases le_or_gt t (K : ℝ) with htK | htK
    · have hexp1 : 1 ≤ Real.exp ((q : ℝ) * t ^ β) :=
        Real.one_le_exp (mul_nonneg hq_pos.le (Real.rpow_nonneg ht β))
      calc largeJumpModulusProcess ν t ω
          ≤ largeJumpModulusProcess ν K ω :=
              monotoneOn_largeJumpModulusProcess ν ω ht (Nat.cast_nonneg K) htK
        _ ≤ C := le_add_of_nonneg_right (by positivity)
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * Real.exp ((q : ℝ) * t ^ β) :=
              mul_le_mul_of_nonneg_left hexp1
                (add_nonneg (largeJumpModulusProcess_nonneg ν K ω) (by positivity))
    · let n : ℕ := ⌊t⌋₊
      have hKn : K ≤ n := Nat.le_floor htK.le
      have ht1 : 1 ≤ t := (by exact_mod_cast hK1 : (1 : ℝ) ≤ K).trans htK.le
      have htn1 : t ≤ (n : ℝ) + 1 := by
        have hlt1 := Nat.lt_floor_add_one t
        dsimp [n]
        linarith
      have htel : largeJumpModulusProcess ν ((n : ℝ) + 1) ω =
          largeJumpModulusProcess ν K ω +
            ∑ k ∈ Finset.Ico K (n + 1),
              (largeJumpModulusProcess ν ((k : ℝ) + 1) ω - largeJumpModulusProcess ν k ω) := by
        have h1 : ∀ m, K ≤ m → largeJumpModulusProcess ν (m : ℝ) ω =
            largeJumpModulusProcess ν K ω +
              ∑ k ∈ Finset.Ico K m,
                (largeJumpModulusProcess ν ((k : ℝ) + 1) ω - largeJumpModulusProcess ν k ω) := by
          intro m hKm
          induction m, hKm using Nat.le_induction with
          | base => simp
          | succ m hKm ih =>
            rw [Finset.sum_Ico_succ_top hKm, ← add_assoc, ← ih]
            push_cast
            ring
        have h := h1 (n + 1) (Nat.le_succ_of_le hKn)
        push_cast at h
        exact h
      have hsum_le : ∑ k ∈ Finset.Ico K (n + 1),
          (largeJumpModulusProcess ν ((k : ℝ) + 1) ω - largeJumpModulusProcess ν k ω) ≤
          ((n : ℝ) + 1) * Real.exp (c₀ * ((n : ℝ) + 1) ^ β) := by
        calc ∑ k ∈ Finset.Ico K (n + 1),
              (largeJumpModulusProcess ν ((k : ℝ) + 1) ω - largeJumpModulusProcess ν k ω)
            ≤ ∑ k ∈ Finset.Ico K (n + 1), u k :=
                Finset.sum_le_sum fun k hk ↦ hstep_le (Finset.mem_Ico.mp hk).1
          _ ≤ ∑ _ ∈ Finset.Ico K (n + 1), ((1 / 2) * Real.exp (c₀ * ((n : ℝ) + 1) ^ β)) := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                have hkn : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by
                  exact_mod_cast Nat.succ_le_of_lt (Finset.mem_Ico.mp hk).2
                dsimp [u]
                gcongr
          _ = ((n + 1 - K : ℕ) : ℝ) * ((1 / 2) * Real.exp (c₀ * ((n : ℝ) + 1) ^ β)) := by
                simp [Nat.card_Ico]
          _ ≤ ((n : ℝ) + 1) * Real.exp (c₀ * ((n : ℝ) + 1) ^ β) := by
                have hnK : ((n + 1 - K : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
                  have h1 : n + 1 - K ≤ n + 1 := Nat.sub_le (n + 1) K
                  have h2 : ((n + 1 - K : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h1
                  push_cast at h2
                  exact h2
                have hexp_nn : 0 ≤ Real.exp (c₀ * ((n : ℝ) + 1) ^ β) := Real.exp_nonneg _
                nlinarith
      have hn1_le_2t : (n : ℝ) + 1 ≤ 2 * t := by
        have hnt : (n : ℝ) ≤ t := Nat.floor_le ht
        linarith
      have hexp_cmp : Real.exp (2 * c₀ * ((n : ℝ) + 1) ^ β) ≤ Real.exp ((q : ℝ) * t ^ β) := by
        refine Real.exp_le_exp.mpr ?_
        have hpow_le : ((n : ℝ) + 1) ^ β ≤ (2 * t) ^ β :=
          Real.rpow_le_rpow (by positivity) hn1_le_2t hβ.le
        rw [Real.mul_rpow zero_le_two ht] at hpow_le
        calc 2 * c₀ * ((n : ℝ) + 1) ^ β
            ≤ 2 * c₀ * ((2 : ℝ) ^ β * t ^ β) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = (q : ℝ) * t ^ β := by
              dsimp [c₀]
              have h2β : (2 : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two β).ne'
              field_simp
      have hexp1 : 1 ≤ Real.exp ((q : ℝ) * t ^ β) :=
        Real.one_le_exp (mul_nonneg hq_pos.le (Real.rpow_nonneg ht β))
      calc largeJumpModulusProcess ν t ω
          ≤ largeJumpModulusProcess ν ((n : ℝ) + 1) ω :=
              monotoneOn_largeJumpModulusProcess ν ω ht
                (add_nonneg (Nat.cast_nonneg n) zero_le_one) htn1
        _ = largeJumpModulusProcess ν K ω +
              ∑ k ∈ Finset.Ico K (n + 1),
                (largeJumpModulusProcess ν ((k : ℝ) + 1) ω - largeJumpModulusProcess ν k ω) := htel
        _ ≤ largeJumpModulusProcess ν K ω +
              ((n : ℝ) + 1) * Real.exp (c₀ * ((n : ℝ) + 1) ^ β) := add_le_add le_rfl hsum_le
        _ ≤ largeJumpModulusProcess ν K ω +
              (2 * C₁) * Real.exp (2 * c₀ * ((n : ℝ) + 1) ^ β) :=
              add_le_add le_rfl (hpoly_exp ((n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        _ ≤ largeJumpModulusProcess ν K ω * Real.exp ((q : ℝ) * t ^ β) +
              (2 * C₁) * Real.exp ((q : ℝ) * t ^ β) :=
              add_le_add (le_mul_of_one_le_right (largeJumpModulusProcess_nonneg ν K ω) hexp1)
                (mul_le_mul_of_nonneg_left hexp_cmp (by positivity))
        _ = C * Real.exp ((q : ℝ) * t ^ β) := by dsimp [C]; ring
  filter_upwards [hrat] with ω hω c hc
  obtain ⟨q, hq0, hqc⟩ := exists_rat_btwn hc
  obtain ⟨C, hC0, hbound⟩ := hω ⟨q, Rat.cast_pos.mp hq0⟩
  refine ⟨C, hC0, fun t ht ↦ ?_⟩
  calc |largeJumpProcess ν t ω|
      ≤ largeJumpModulusProcess ν t ω := abs_largeJumpProcess_le_largeJumpModulusProcess ν t ω
    _ ≤ C * Real.exp ((q : ℝ) * t ^ β) := hbound t ht
    _ ≤ C * Real.exp (c * t ^ β) := by
          gcongr

/-- **Borel–Cantelli power-exponential membership for `largeJumpProcess`**: if `0 < β` and
`∑_k ν.real {|x| > √((1/2) exp (c (k + 1)^β))} < ∞` for every `c > 0`, then almost surely under
`canonicalPureJumpLaw ν` the half-line distribution of `largeJumpProcess ν` belongs to `𝒦_β'`. -/
theorem ae_isPowerExpDistribution_largeJumpProcess_of_summable {ν : Measure ℝ}
    (hν : IsLevyMeasure ν) {β : ℝ} (hβ : 0 < β)
    (hsum : ∀ c > 0, Summable (fun k : ℕ ↦
      ν.real {x : ℝ | Real.sqrt ((1 / 2) * Real.exp (c * ((k : ℝ) + 1) ^ β)) < |x|})) :
    ∀ᵐ ω ∂canonicalPureJumpLaw ν,
      Distribution.IsPowerExpDistribution β
        (cadlagHalfLineDistribution (fun t ↦ largeJumpProcess ν t ω)) := by
  filter_upwards [ae_exists_exp_bound_largeJumpProcess_of_summable hν hβ hsum] with ω hω
  obtain ⟨C, _, hbound⟩ := hω 1 zero_lt_one
  exact Distribution.isPowerExpDistribution_cadlagHalfLineDistribution_of_exp_bound hβ
    ((isLevyProcess_largeJumpProcess hν).isCadlag ω) (C := C) (c := 1)
    (fun t ht ↦ by simpa using hbound t ht)

/-- **Borel–Cantelli power-exponential membership for `canonicalPureJumpProcess`**: if `ν` is a
symmetric real Lévy measure, `0 < β`, and `∑_k ν.real {|x| > √((1/2) exp (c (k + 1)^β))} < ∞`
for every `c > 0`, then almost surely under `canonicalPureJumpLaw ν` the half-line distribution of
`canonicalPureJumpProcess ν` belongs to `𝒦_β'`. -/
theorem ae_isPowerExpDistribution_canonicalPureJumpProcess_of_summable {ν : Measure ℝ}
    (hν : IsLevyMeasure ν) (hsymm : ν.map Neg.neg = ν) {β : ℝ} (hβ : 0 < β)
    (hsum : ∀ c > 0, Summable (fun k : ℕ ↦
      ν.real {x : ℝ | Real.sqrt ((1 / 2) * Real.exp (c * ((k : ℝ) + 1) ^ β)) < |x|})) :
    ∀ᵐ ω ∂canonicalPureJumpLaw ν,
      Distribution.IsPowerExpDistribution β
        (cadlagHalfLineDistribution (fun t ↦ canonicalPureJumpProcess ν t ω)) := by
  filter_upwards [ae_isTemperedDistribution_symmSmallJumpProcess hν hsymm,
    ae_isPowerExpDistribution_largeJumpProcess_of_summable hν hβ hsum] with ω hsm hlg
  have hsum_dist : cadlagHalfLineDistribution (fun t ↦ canonicalPureJumpProcess ν t ω) =
      cadlagHalfLineDistribution (fun t ↦ symmSmallJumpProcess ν t ω) +
        cadlagHalfLineDistribution (fun t ↦ largeJumpProcess ν t ω) := by
    simpa [canonicalPureJumpProcess_def, Pi.add_def] using
      cadlagHalfLineDistribution_add ((isLevyProcess_symmSmallJumpProcess hν).isCadlag ω)
        ((isLevyProcess_largeJumpProcess hν).isCadlag ω)
  rw [hsum_dist]
  exact (hsm.isPowerExpDistribution hβ).add hlg

end LargeJumpPowerExp

end PaperLib.ProbabilityTheory
