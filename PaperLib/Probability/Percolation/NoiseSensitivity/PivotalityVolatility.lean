module

public import PaperLib.Probability.Percolation.NoiseSensitivity.ZeroCrossingVolatility

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Law
import TauCeti.Probability.PointProcess.Poisson.Superposition.Basic

/-!
# Large-Pivotality Sufficient Condition for Volatility

Sufficient condition for asymptotic volatility under the stationary continuous-time hypercube
random walk:

* `PaperLib.ProbabilityTheory.isVolatileSeq_of_pivotalFinset_card_gt_tendsto_one`: over finite
  coordinate sets, if $\lim_{n \to \infty} \mathbb{P}_{\iota_n}[|P_{f_n}(\omega)| > a_n] = 1$ for
  some sequence $a_n \to \infty$, then $(f_n)_{n \in \mathbb{N}}$ is volatile (Galicza).

## Main declarations

* `PaperLib.ProbabilityTheory.isVolatileSeq_of_pivotalFinset_card_gt_tendsto_one`

## References

* I. Benjamini, G. Kalai, and O. Schramm, *Noise sensitivity of Boolean functions and applications
  to percolation*, Publ. Math. IHÉS 90 (1999), 5–43, DOI `10.1007/bf02698830`.
* C. Garban and J. E. Steif, *Noise Sensitivity of Boolean Functions and Percolation*, Cambridge
  University Press, 2014, DOI `10.1017/cbo9781139924160`.
-/

public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Auxiliary path, shift, and grid-discretization lemmas -/

section WalkHelpers

private noncomputable def intervalCrossingCount {ι α : Type*} (f : (ι → Spin) → α)
    (a b : ℝ≥0) (w : HypercubeWalkSample ι) : ℕ :=
  pathChangeCount (fun t ↦ f (spinHypercubeWalk w t)) a b

private def GoodWalkEvent (ι : Type*) : Set (HypercubeWalkSample ι) :=
  {w | ∀ i : ι, (w.2 i).IsIntegerValued ∧ ∀ n : ℕ, (w.2 i) (Ioc 0 (n : ℝ≥0)) < ∞}

private lemma map_eval_snd_walk {ι : Type*} (i : ι) :
    (hypercubeWalkMeasure ι).map (fun w : HypercubeWalkSample ι ↦ w.2 i) =
      rateOnePoissonMeasure := by
  have hcomp : (fun w : HypercubeWalkSample ι ↦ w.2 i) =
      (fun η : ι → EdgeClockSpace ↦ η i) ∘ Prod.snd := rfl
  rw [hypercubeWalkMeasure_def, hcomp, ← Measure.map_map (measurable_pi_apply i) measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]

private lemma goodWalkEvent_ae {ι : Type*} [Finite ι] :
    ∀ᵐ w ∂hypercubeWalkMeasure ι, w ∈ GoodWalkEvent ι := by
  have : IsLocallyFiniteMeasure (((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume) :=
    TauCeti.nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  change ∀ᵐ w ∂hypercubeWalkMeasure ι,
    ∀ i : ι, (w.2 i).IsIntegerValued ∧ ∀ n : ℕ, (w.2 i) (Ioc 0 (n : ℝ≥0)) < ∞
  rw [ae_all_iff]; intro i
  have hm : Measurable (fun w : HypercubeWalkSample ι ↦ w.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hint := isPoissonRandomMeasure_rateOnePoissonMeasure.ae_isIntegerValued
  have hfin : ∀ᵐ η ∂rateOnePoissonMeasure, ∀ n : ℕ, η (Ioc 0 (n : ℝ≥0)) < ∞ :=
    ae_all_iff.mpr fun n ↦ isPoissonRandomMeasure_rateOnePoissonMeasure.ae_lt_top
      measurableSet_Ioc measure_Ioc_lt_top
  have hae := hint.and hfin
  rw [← map_eval_snd_walk i] at hae
  exact ae_of_ae_map hm.aemeasurable hae

private lemma goodWalk_measure_Ioc_eq_natCast {ι : Type*} {w : HypercubeWalkSample ι}
    (hw : w ∈ GoodWalkEvent ι) (i : ι) (a b : ℝ≥0) :
    (w.2 i) (Ioc a b) = (⌊((w.2 i) (Ioc a b)).toNNReal⌋₊ : ℝ≥0∞) := by
  have hfin : (w.2 i) (Ioc a b) < ∞ :=
    (measure_mono ((Ioc_subset_Ioc_left (zero_le)).trans
      (Ioc_subset_Ioc_right (Nat.le_ceil b)))).trans_lt ((hw i).2 ⌈b⌉₊)
  obtain ⟨k, hk⟩ := (hw i).1.exists_eq_natCast measurableSet_Ioc hfin
  simp [hk]

private lemma goodWalk_edgeClockCount_add {ι : Type*} {w : HypercubeWalkSample ι}
    (hw : w ∈ GoodWalkEvent ι) (i : ι) {a b : ℝ≥0} (hab : a ≤ b) :
    edgeClockCount (w.2 i) b = edgeClockCount (w.2 i) a + ⌊((w.2 i) (Ioc a b)).toNNReal⌋₊ := by
  have hunion : (w.2 i) (Ioc 0 b) = (w.2 i) (Ioc 0 a) + (w.2 i) (Ioc a b) := by
    rw [← Ioc_union_Ioc_eq_Ioc zero_le hab,
      measure_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
  rw [goodWalk_measure_Ioc_eq_natCast hw i 0 b,
    goodWalk_measure_Ioc_eq_natCast hw i 0 a,
    goodWalk_measure_Ioc_eq_natCast hw i a b, ← Nat.cast_add] at hunion
  rw [edgeClockCount_def, edgeClockCount_def]
  exact Nat.cast_injective (R := ℝ≥0∞) hunion

private lemma goodWalk_monotone_edgeClockCount {ι : Type*} {w : HypercubeWalkSample ι}
    (hw : w ∈ GoodWalkEvent ι) (i : ι) : Monotone (edgeClockCount (w.2 i)) := by
  intro a b hab; rw [goodWalk_edgeClockCount_add hw i hab]; exact Nat.le_add_right _ _

private lemma bddAbove_alternation_of_monotone_clock {ι α : Type*} [Finite ι]
    (f : (ι → Spin) → α) (w : HypercubeWalkSample ι) {a b : ℝ≥0}
    (hmono : ∀ i : ι, MonotoneOn (edgeClockCount (w.2 i)) (Icc a b)) :
    BddAbove {r : ℕ | ∃ t, IsPathAlternation (fun s ↦ f (spinHypercubeWalk w s)) a b r t} := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨∑ i : ι, edgeClockCount (w.2 i) b, ?_⟩
  simp only [isPathAlternation_def]
  rintro r ⟨t, ha, hb, ht_mono, hadj⟩
  have hmem_Icc : ∀ k : Fin (r + 1), t k ∈ Icc a b := fun k ↦
    ⟨ha.trans (ht_mono.monotone (Fin.zero_le k)), (ht_mono.monotone (Fin.le_last k)).trans hb⟩
  have hstep : ∀ j : Fin r,
      (∑ i : ι, edgeClockCount (w.2 i) (t j.castSucc)) + 1 ≤
        ∑ i : ι, edgeClockCount (w.2 i) (t j.succ) := by
    intro j
    have hne : ∃ i : ι, edgeClockCount (w.2 i) (t j.castSucc) ≠
        edgeClockCount (w.2 i) (t j.succ) := by
      by_contra hall; push Not at hall
      apply hadj j; congr 1; ext i; simp [spinHypercubeWalk_apply, hall i]
    obtain ⟨i₀, hi₀⟩ := hne
    have hle_all : ∀ i ∈ (Finset.univ : Finset ι),
        edgeClockCount (w.2 i) (t j.castSucc) ≤ edgeClockCount (w.2 i) (t j.succ) := fun i _ ↦
      hmono i (hmem_Icc j.castSucc) (hmem_Icc j.succ)
        (ht_mono (Fin.castSucc_lt_succ (i := j))).le
    exact Nat.succ_le_of_lt (Finset.sum_lt_sum hle_all ⟨i₀, Finset.mem_univ _,
      lt_of_le_of_ne (hle_all i₀ (Finset.mem_univ _)) hi₀⟩)
  have htele : ∀ k : ℕ, (hk : k ≤ r) →
      (∑ i : ι, edgeClockCount (w.2 i) (t 0)) + k ≤
        ∑ i : ι, edgeClockCount (w.2 i) (t ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < r := Nat.lt_of_succ_le hk
      calc (∑ i : ι, edgeClockCount (w.2 i) (t 0)) + (k + 1)
          = ((∑ i : ι, edgeClockCount (w.2 i) (t 0)) + k) + 1 := by omega
        _ ≤ (∑ i : ι, edgeClockCount (w.2 i) (t ⟨k, Nat.lt_succ_of_le hk'.le⟩)) + 1 :=
            Nat.add_le_add_right (ih hk'.le) 1
        _ ≤ ∑ i : ι, edgeClockCount (w.2 i) (t ⟨k + 1, Nat.lt_succ_of_le hk⟩) := hstep ⟨k, hk'⟩
  have hsum_b : (∑ i : ι, edgeClockCount (w.2 i) (t (Fin.last r))) ≤
      ∑ i : ι, edgeClockCount (w.2 i) b :=
    Finset.sum_le_sum fun i _ ↦ hmono i (hmem_Icc (Fin.last r))
      ⟨ha.trans ((ht_mono.monotone (Fin.zero_le _)).trans hb), le_rfl⟩ hb
  exact (Nat.le_add_left r _).trans ((htele r le_rfl).trans hsum_b)

private lemma goodWalk_bddAbove_alternation {ι α : Type*} [Finite ι]
    (f : (ι → Spin) → α) {w : HypercubeWalkSample ι} (hw : w ∈ GoodWalkEvent ι) (a b : ℝ≥0) :
    BddAbove {r : ℕ | ∃ t, IsPathAlternation (fun s ↦ f (spinHypercubeWalk w s)) a b r t} :=
  bddAbove_alternation_of_monotone_clock f w fun i _ _ _ _ hxy ↦
    goodWalk_monotone_edgeClockCount hw i hxy

private lemma goodWalk_intervalCrossingCount_eq_zero_iff {ι α : Type*} [Finite ι]
    (f : (ι → Spin) → α) {w : HypercubeWalkSample ι} (hw : w ∈ GoodWalkEvent ι)
    {a b : ℝ≥0} (hab : a ≤ b) :
    intervalCrossingCount f a b w = 0 ↔
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, f (spinHypercubeWalk w s) = f (spinHypercubeWalk w t) :=
  pathChangeCount_eq_zero_iff _ hab (goodWalk_bddAbove_alternation f hw a b)

private noncomputable def shiftClock (s : ℝ≥0) (η : EdgeClockSpace) : EdgeClockSpace :=
  (η.restrict (Ioi s)).map (fun u : ℝ≥0 ↦ u - s)

private lemma measurable_shiftClock (s : ℝ≥0) : Measurable (shiftClock s) := by
  have hsub : Measurable (fun u : ℝ≥0 ↦ u - s) := by fun_prop
  refine Measure.measurable_measure.mpr fun A hA ↦ ?_
  have hfn : (fun η : EdgeClockSpace ↦ shiftClock s η A) =
      fun η : EdgeClockSpace ↦ η ((fun u : ℝ≥0 ↦ u - s) ⁻¹' A ∩ Ioi s) := by
    ext η; simp [shiftClock, Measure.map_apply hsub hA, Measure.restrict_apply (hA.preimage hsub)]
  rw [hfn]
  exact Measure.measurable_coe ((hA.preimage hsub).inter measurableSet_Ioi)

private lemma identDistrib_shiftClock (s : ℝ≥0) :
    IdentDistrib (shiftClock s) id rateOnePoissonMeasure rateOnePoissonMeasure := by
  have : IsLocallyFiniteMeasure (((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume) :=
    TauCeti.nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  have hsub : Measurable (fun u : ℝ≥0 ↦ u - s) := by fun_prop
  have hprm : TauCeti.Probability.IsPoissonRandomMeasure rateOnePoissonMeasure (shiftClock s)
      (((((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume).restrict (Ioi s)).map
        (fun u : ℝ≥0 ↦ u - s)) :=
    (isPoissonRandomMeasure_rateOnePoissonMeasure.restrict measurableSet_Ioi).map hsub
  have hint : ((((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume).restrict (Ioi s)).map
      (fun u : ℝ≥0 ↦ u - s) = ((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume := by
    refine Measure.ext_of_Iic' _ _ (fun a ↦ ?_) (fun a ↦ ?_)
    · rw [Measure.map_apply hsub measurableSet_Iic,
        Measure.restrict_apply (measurableSet_Iic.preimage hsub)]
      have hpre : (fun u : ℝ≥0 ↦ u - s) ⁻¹' Iic a ∩ Ioi s = Ioc s (s + a) := by
        ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioi, mem_Ioc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, tsub_le_iff_left.mp h1⟩,
          fun ⟨h1, h2⟩ ↦ ⟨tsub_le_iff_left.mpr h2, h1⟩⟩
      simp [hpre]
    · rw [Measure.map_apply hsub measurableSet_Iic,
        Measure.restrict_apply (measurableSet_Iic.preimage hsub)]
      have hpre : (fun u : ℝ≥0 ↦ u - s) ⁻¹' Iic a ∩ Ioi s = Ioc s (s + a) := by
        ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioi, mem_Ioc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, tsub_le_iff_left.mp h1⟩,
          fun ⟨h1, h2⟩ ↦ ⟨tsub_le_iff_left.mpr h2, h1⟩⟩
      simp [hpre]
  rw [hint] at hprm
  exact hprm.identDistrib isPoissonRandomMeasure_rateOnePoissonMeasure

private lemma neg_one_spin_sq : negSpin ^ 2 = 1 :=
  Subtype.ext (by change (negSpin : ℤ) ^ 2 = (1 : ℤ); simp)

private lemma map_mul_pow_neg_one_spinUniformMeasure (k : ℕ) :
    spinUniformMeasure.map (fun s : Spin ↦ s * (-1 : Spin) ^ k) = spinUniformMeasure := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : negSpin ^ (m + m) = 1 := by rw [← two_mul, pow_mul, neg_one_spin_sq, one_pow]
    have hfn : (fun s : Spin ↦ s * (-1 : Spin) ^ (m + m)) = id := by ext s; simp [h1]
    rw [hfn, Measure.map_id]
  · have h1 : negSpin ^ (2 * m + 1) = negSpin := by
      rw [pow_add, pow_mul, neg_one_spin_sq, one_pow, one_mul, pow_one]
    have hfn : (fun s : Spin ↦ s * negSpin ^ (2 * m + 1)) = (Neg.neg : Spin → Spin) := by
      ext s; rw [h1]; change (s : ℤ) * (-1 : ℤ) = -(s : ℤ); ring
    simp [hfn]

private lemma infinitePi_prod_map_arrowProd {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ι → Measure α) (ν : ι → Measure β)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.infinitePi fun i ↦ (μ i).prod (ν i)).map
      (MeasurableEquiv.arrowProdEquivProdArrow α β ι) =
        (Measure.infinitePi μ).prod (Measure.infinitePi ν) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow α β ι
  have hsymm : ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map e.symm =
      Measure.infinitePi fun i ↦ (μ i).prod (ν i) := by
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
    let Φ : ((ι → α) × (ι → β)) → ((i : s) → α × β) := fun p i ↦ (p.1 i, p.2 i)
    have hΦ : Φ = (MeasurableEquiv.arrowProdEquivProdArrow α β s).symm ∘
        Prod.map (Finset.restrict s) (Finset.restrict s) := by ext p i <;> rfl
    have hpre : e.symm ⁻¹' ((s : Set ι).pi t) = Φ ⁻¹' (Set.univ.pi fun i : s ↦ t i) := by
      ext p; simp [e, Φ, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
    have hmap : ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map Φ =
        Measure.pi fun i : s ↦ (μ i).prod (ν i) := by
      rw [hΦ, ← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
        Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
      exact (measurePreserving_arrowProdEquivProdArrow α β s
        (fun i : s ↦ μ i) (fun i : s ↦ ν i)).symm.map_eq
    rw [hpre, ← Measure.map_apply (by fun_prop) (.univ_pi fun i : s ↦ ht i), hmap, Measure.pi_pi]
    exact s.prod_coe_sort (fun i ↦ ((μ i).prod (ν i)) (t i))
  rw [← hsymm, Measure.map_map e.measurable e.symm.measurable,
    MeasurableEquiv.self_comp_symm, Measure.map_id]

private lemma map_prod_walkTransform_single {K : EdgeClockSpace → ℕ} (hK : Measurable K)
    {T : EdgeClockSpace → EdgeClockSpace} (hT : Measurable T)
    (hT_law : rateOnePoissonMeasure.map T = rateOnePoissonMeasure) :
    (spinUniformMeasure.prod rateOnePoissonMeasure).map
      (fun p : Spin × EdgeClockSpace ↦ (p.1 * (-1 : Spin) ^ K p.2, T p.2)) =
        spinUniformMeasure.prod rateOnePoissonMeasure := by
  let ψ : Spin × EdgeClockSpace → Spin × EdgeClockSpace :=
    fun p ↦ (p.1 * (-1 : Spin) ^ K p.2, T p.2)
  have hmψ : Measurable ψ :=
    ((measurable_of_countable (fun q : Spin × Spin ↦ q.1 * q.2)).comp
      (measurable_fst.prodMk ((measurable_of_countable _).comp (hK.comp measurable_snd)))).prodMk
      (hT.comp measurable_snd)
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hmψ (hs.prod ht)]
  let ind : Spin × EdgeClockSpace → ℝ≥0∞ := (s ×ˢ t).indicator fun _ ↦ (1 : ℝ≥0∞)
  have hm_ind : Measurable (fun p : Spin × EdgeClockSpace ↦ ind (ψ p)) :=
    ((measurable_indicator_const_iff (1 : ℝ≥0∞)).mpr (hs.prod ht)).comp hmψ
  have hchar : (spinUniformMeasure.prod rateOnePoissonMeasure) (ψ ⁻¹' (s ×ˢ t)) =
      ∫⁻ p, ind (ψ p) ∂(spinUniformMeasure.prod rateOnePoissonMeasure) := by
    rw [← lintegral_indicator_one (hmψ (hs.prod ht))]; rfl
  rw [hchar, lintegral_prod _ hm_ind.aemeasurable, lintegral_lintegral_swap hm_ind.aemeasurable]
  have hinner : ∀ η : EdgeClockSpace,
      (∫⁻ u : Spin, ind (u * (-1 : Spin) ^ K η, T η) ∂spinUniformMeasure) =
        spinUniformMeasure s * t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (T η) := by
    intro η
    have hsplit : (fun u : Spin ↦ ind (u * (-1 : Spin) ^ K η, T η)) =
        fun u : Spin ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u * (-1 : Spin) ^ K η) *
          t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (T η) := by
      ext u
      change (s ×ˢ t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (u * negSpin ^ K η, T η) =
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u * negSpin ^ K η) *
          t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (T η)
      by_cases hu : u * negSpin ^ K η ∈ s <;> by_cases hv : T η ∈ t <;>
        simp [Set.mem_prod, hu, hv]
    rw [hsplit,
      lintegral_mul_const (t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (T η)) (measurable_of_countable _)]
    congr 1
    calc ∫⁻ u : Spin, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u * (-1 : Spin) ^ K η) ∂spinUniformMeasure
        = ∫⁻ u : Spin, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) u
            ∂(spinUniformMeasure.map (fun u : Spin ↦ u * (-1 : Spin) ^ K η)) := by
          rw [lintegral_map ((measurable_indicator_const_iff (1 : ℝ≥0∞)).mpr hs)
            (measurable_of_countable _)]
      _ = ∫⁻ u : Spin, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) u ∂spinUniformMeasure := by
          rw [map_mul_pow_neg_one_spinUniformMeasure]
      _ = spinUniformMeasure s := by rw [lintegral_indicator hs]; simp
  have hinner' : (fun η : EdgeClockSpace ↦ ∫⁻ u : Spin, ind (u * (-1 : Spin) ^ K η, T η)
      ∂spinUniformMeasure) =
      fun η : EdgeClockSpace ↦ spinUniformMeasure s * t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (T η) :=
    funext hinner
  have hm_tT : Measurable (fun η : EdgeClockSpace ↦ t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (T η)) :=
    ((measurable_indicator_const_iff (1 : ℝ≥0∞)).mpr ht).comp hT
  rw [hinner', lintegral_const_mul (spinUniformMeasure s) hm_tT,
    ← lintegral_map ((measurable_indicator_const_iff (1 : ℝ≥0∞)).mpr ht) hT, hT_law,
    lintegral_indicator ht]
  simp

private noncomputable def walkTransform {ι : Type*} (K : EdgeClockSpace → ℕ)
    (T : EdgeClockSpace → EdgeClockSpace) (w : HypercubeWalkSample ι) :
    HypercubeWalkSample ι :=
  (fun i ↦ w.1 i * (-1 : Spin) ^ K (w.2 i), fun i ↦ T (w.2 i))

private lemma measurable_walkTransform {ι : Type*} {K : EdgeClockSpace → ℕ} (hK : Measurable K)
    {T : EdgeClockSpace → EdgeClockSpace} (hT : Measurable T) :
    Measurable (walkTransform (ι := ι) K T) := by
  refine (Measurable.of_eval fun i ↦ ?_).prodMk (Measurable.of_eval fun i ↦ ?_)
  · have hm1 : Measurable (fun w : HypercubeWalkSample ι ↦ w.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    have hm2 : Measurable (fun w : HypercubeWalkSample ι ↦ (-1 : Spin) ^ K (w.2 i)) :=
      (measurable_of_countable (fun k : ℕ ↦ (-1 : Spin) ^ k)).comp
        (hK.comp ((measurable_pi_apply i).comp measurable_snd))
    exact (measurable_of_countable (fun q : Spin × Spin ↦ q.1 * q.2)).comp (hm1.prodMk hm2)
  · exact hT.comp ((measurable_pi_apply i).comp measurable_snd)

private def liftPi {ι α β : Type*} (g : α → β) (z : ι → α) (i : ι) : β := g (z i)

private lemma measurable_liftPi {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {g : α → β} (hg : Measurable g) : Measurable (liftPi (ι := ι) g) :=
  Measurable.of_eval fun i ↦ hg.comp (measurable_pi_apply i)

private lemma infinitePi_map_liftPi {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {g : α → β} (hg : Measurable g) :
    (Measure.infinitePi fun _ : ι ↦ μ).map (liftPi g) = Measure.infinitePi fun _ : ι ↦ μ.map g :=
  Measure.infinitePi_map_pi (fun _ : ι ↦ μ) (fun _ : ι ↦ hg)

private lemma map_walkTransform {ι : Type*} {K : EdgeClockSpace → ℕ} (hK : Measurable K)
    {T : EdgeClockSpace → EdgeClockSpace} (hT : Measurable T)
    (hT_law : rateOnePoissonMeasure.map T = rateOnePoissonMeasure) :
    (hypercubeWalkMeasure ι).map (walkTransform K T) = hypercubeWalkMeasure ι := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow Spin EdgeClockSpace ι
  let ψ : Spin × EdgeClockSpace → Spin × EdgeClockSpace :=
    fun p ↦ (p.1 * (-1 : Spin) ^ K p.2, T p.2)
  have hmψ : Measurable ψ :=
    ((measurable_of_countable (fun q : Spin × Spin ↦ q.1 * q.2)).comp
      (measurable_fst.prodMk ((measurable_of_countable _).comp (hK.comp measurable_snd)))).prodMk
      (hT.comp measurable_snd)
  have hcomp : walkTransform (ι := ι) K T ∘ e = e ∘ liftPi ψ := by
    ext z i <;> rfl
  have hpi_eq :
      (Measure.infinitePi fun _ : ι ↦ (spinUniformMeasure.prod rateOnePoissonMeasure).map ψ) =
        Measure.infinitePi fun _ : ι ↦ spinUniformMeasure.prod rateOnePoissonMeasure :=
    congrArg Measure.infinitePi (funext fun _ ↦ map_prod_walkTransform_single hK hT hT_law)
  rw [hypercubeWalkMeasure_def, hypercubeUniformMeasure_def,
    ← infinitePi_prod_map_arrowProd (fun _ : ι ↦ spinUniformMeasure)
      (fun _ : ι ↦ rateOnePoissonMeasure),
    Measure.map_map (measurable_walkTransform hK hT) e.measurable, hcomp,
    ← Measure.map_map e.measurable (measurable_liftPi hmψ),
    infinitePi_map_liftPi _ hmψ, hpi_eq, infinitePi_prod_map_arrowProd]

private noncomputable def shiftWalk {ι : Type*} (s : ℝ≥0) (w : HypercubeWalkSample ι) :
    HypercubeWalkSample ι :=
  walkTransform (fun η ↦ edgeClockCount η s) (shiftClock s) w

private lemma measurable_shiftWalk {ι : Type*} (s : ℝ≥0) : Measurable (shiftWalk (ι := ι) s) :=
  measurable_walkTransform (measurable_edgeClockCount s) (measurable_shiftClock s)

private lemma map_shiftWalk {ι : Type*} (s : ℝ≥0) :
    (hypercubeWalkMeasure ι).map (shiftWalk s) = hypercubeWalkMeasure ι :=
  map_walkTransform (measurable_edgeClockCount s) (measurable_shiftClock s)
    ((identDistrib_shiftClock s).map_eq.trans Measure.map_id)

private lemma shiftWalk_hypercubeWalk {ι : Type*} {w : HypercubeWalkSample ι}
    (hw : w ∈ GoodWalkEvent ι) (s t : ℝ≥0) :
    spinHypercubeWalk (shiftWalk s w) t = spinHypercubeWalk w (s + t) := by
  ext i
  simp only [spinHypercubeWalk_apply, shiftWalk, walkTransform]
  have hsub : (shiftClock s (w.2 i)) (Ioc 0 t) = (w.2 i) (Ioc s (s + t)) := by
    have hsub_meas : Measurable (fun u : ℝ≥0 ↦ u - s) := by fun_prop
    rw [shiftClock, Measure.map_apply hsub_meas measurableSet_Ioc,
      Measure.restrict_apply (measurableSet_Ioc.preimage hsub_meas)]
    congr 1; ext u; simp only [mem_inter_iff, mem_preimage, mem_Ioc]
    refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h3, tsub_le_iff_left.mp h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨tsub_pos_of_lt h1, tsub_le_iff_left.mpr h2⟩, h1⟩⟩
  have hadd : edgeClockCount (w.2 i) (s + t) =
      edgeClockCount (w.2 i) s + edgeClockCount (shiftClock s (w.2 i)) t := by
    rw [goodWalk_edgeClockCount_add hw i (le_self_add),
      edgeClockCount_def (shiftClock s (w.2 i)), hsub]
  rw [hadd, pow_add, mul_assoc]

private lemma past_future_indep_walk {ι : Type*} [Finite ι] (h : ℝ≥0) :
    IndepFun
      (fun w : HypercubeWalkSample ι ↦ (w.1, fun i : ι ↦ (w.2 i).restrict (Ioc 0 h)))
      (fun w : HypercubeWalkSample ι ↦ fun i : ι ↦ (w.2 i).restrict (Ioi h))
      (hypercubeWalkMeasure ι) := by
  let res₁ : EdgeClockSpace → EdgeClockSpace := fun η ↦ η.restrict (Ioc 0 h)
  let res₂ : EdgeClockSpace → EdgeClockSpace := fun η ↦ η.restrict (Ioi h)
  have hm_res1 : Measurable res₁ := by
    refine Measure.measurable_measure.mpr fun A hA ↦ ?_
    have hfn : (fun η : EdgeClockSpace ↦ res₁ η A) = fun η ↦ η (A ∩ Ioc 0 h) := by
      ext η; simp [res₁, Measure.restrict_apply hA]
    rw [hfn]; exact Measure.measurable_coe (hA.inter measurableSet_Ioc)
  have hm_res2 : Measurable res₂ := by
    refine Measure.measurable_measure.mpr fun A hA ↦ ?_
    have hfn : (fun η : EdgeClockSpace ↦ res₂ η A) = fun η ↦ η (A ∩ Ioi h) := by
      ext η; simp [res₂, Measure.restrict_apply hA]
    rw [hfn]; exact Measure.measurable_coe (hA.inter measurableSet_Ioi)
  have hsingle : IndepFun res₁ res₂ rateOnePoissonMeasure :=
    isPoissonRandomMeasure_rateOnePoissonMeasure.indepFun_restrict
      measurableSet_Ioc measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)
  let Q := Measure.infinitePi fun _ : ι ↦ rateOnePoissonMeasure
  let Ψ₁ : (ι → EdgeClockSpace) → (ι → EdgeClockSpace) := fun η i ↦ res₁ (η i)
  let Ψ₂ : (ι → EdgeClockSpace) → (ι → EdgeClockSpace) := fun η i ↦ res₂ (η i)
  have hΨ₁ : Measurable Ψ₁ := Measurable.of_eval fun i ↦ hm_res1.comp (measurable_pi_apply i)
  have hΨ₂ : Measurable Ψ₂ := Measurable.of_eval fun i ↦ hm_res2.comp (measurable_pi_apply i)
  have hpair_single : rateOnePoissonMeasure.map (fun η ↦ (res₁ η, res₂ η)) =
      (rateOnePoissonMeasure.map res₁).prod (rateOnePoissonMeasure.map res₂) := by
    refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
    rw [Measure.map_apply (hm_res1.prodMk hm_res2) (hA.prod hB),
      Measure.map_apply hm_res1 hA, Measure.map_apply hm_res2 hB]
    change rateOnePoissonMeasure (res₁ ⁻¹' A ∩ res₂ ⁻¹' B) = _
    exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hsingle) A B hA hB
  have hpair_Q : Q.map (fun η ↦ (Ψ₁ η, Ψ₂ η)) = (Q.map Ψ₁).prod (Q.map Ψ₂) := by
    let e := MeasurableEquiv.arrowProdEquivProdArrow EdgeClockSpace EdgeClockSpace ι
    let pairRes : EdgeClockSpace → EdgeClockSpace × EdgeClockSpace := fun η ↦ (res₁ η, res₂ η)
    have hm_pairRes : Measurable pairRes := hm_res1.prodMk hm_res2
    have hcomp : (fun η : ι → EdgeClockSpace ↦ (Ψ₁ η, Ψ₂ η)) = e ∘ liftPi pairRes := by
      ext η i <;> rfl
    have hpi2 : (Measure.infinitePi fun _ : ι ↦ rateOnePoissonMeasure).map Ψ₁ =
        Measure.infinitePi fun _ : ι ↦ rateOnePoissonMeasure.map res₁ :=
      Measure.infinitePi_map_pi (fun _ : ι ↦ rateOnePoissonMeasure) (fun _ : ι ↦ hm_res1)
    have hpi3 : (Measure.infinitePi fun _ : ι ↦ rateOnePoissonMeasure).map Ψ₂ =
        Measure.infinitePi fun _ : ι ↦ rateOnePoissonMeasure.map res₂ :=
      Measure.infinitePi_map_pi (fun _ : ι ↦ rateOnePoissonMeasure) (fun _ : ι ↦ hm_res2)
    dsimp [Q]
    rw [hcomp, ← Measure.map_map e.measurable (measurable_liftPi hm_pairRes),
      infinitePi_map_liftPi _ hm_pairRes,
      show (fun _ : ι ↦ rateOnePoissonMeasure.map pairRes) =
        fun _ : ι ↦ (rateOnePoissonMeasure.map res₁).prod (rateOnePoissonMeasure.map res₂) from
        funext fun _ ↦ hpair_single,
      infinitePi_prod_map_arrowProd, ← hpi2, ← hpi3]
  let Φ₁ : HypercubeWalkSample ι → (ι → Spin) × (ι → EdgeClockSpace) := fun w ↦ (w.1, Ψ₁ w.2)
  let Φ₂ : HypercubeWalkSample ι → (ι → EdgeClockSpace) := fun w ↦ Ψ₂ w.2
  have hm1 : Measurable Φ₁ := measurable_fst.prodMk (hΨ₁.comp measurable_snd)
  have hm2 : Measurable Φ₂ := hΨ₂.comp measurable_snd
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro E₁ E₂ hE₁ hE₂
  have hjoint : (hypercubeWalkMeasure ι).map (fun w ↦ (Φ₁ w, Φ₂ w)) =
      ((hypercubeUniformMeasure ι).prod (Q.map Ψ₁)).prod (Q.map Ψ₂) := by
    refine (Measure.prod_eq fun C₁ C₂ hC₁ hC₂ ↦ ?_).symm
    rw [Measure.map_apply (hm1.prodMk hm2) (hC₁.prod hC₂)]
    let αassoc : (ι → Spin) × ((ι → EdgeClockSpace) × (ι → EdgeClockSpace)) →
        ((ι → Spin) × (ι → EdgeClockSpace)) × (ι → EdgeClockSpace) :=
      fun p ↦ ((p.1, p.2.1), p.2.2)
    have hα : Measurable αassoc :=
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)
    let Φmid : HypercubeWalkSample ι →
        (ι → Spin) × ((ι → EdgeClockSpace) × (ι → EdgeClockSpace)) :=
      fun w ↦ (w.1, (Ψ₁ w.2, Ψ₂ w.2))
    have hm_mid : Measurable Φmid := measurable_fst.prodMk ((hΨ₁.prodMk hΨ₂).comp measurable_snd)
    have hpre : (fun w ↦ (Φ₁ w, Φ₂ w)) ⁻¹' (C₁ ×ˢ C₂) =
        Φmid ⁻¹' (αassoc ⁻¹' (C₁ ×ˢ C₂)) := rfl
    have hmap_mid : (hypercubeWalkMeasure ι).map Φmid =
        (hypercubeUniformMeasure ι).prod ((Q.map Ψ₁).prod (Q.map Ψ₂)) := by
      have hmprod : ((hypercubeUniformMeasure ι).prod Q).map
          (Prod.map id (fun η ↦ (Ψ₁ η, Ψ₂ η))) =
          ((hypercubeUniformMeasure ι).map id).prod (Q.map (fun η ↦ (Ψ₁ η, Ψ₂ η))) :=
        (Measure.map_prod_map (hypercubeUniformMeasure ι) Q measurable_id (hΨ₁.prodMk hΨ₂)).symm
      rw [show Φmid = Prod.map id (fun η ↦ (Ψ₁ η, Ψ₂ η)) from rfl, hypercubeWalkMeasure_def]
      exact hmprod.trans (by rw [Measure.map_id, hpair_Q])
    have hmeas_assoc :
        (((hypercubeUniformMeasure ι).prod ((Q.map Ψ₁).prod (Q.map Ψ₂))).map αassoc) =
          ((hypercubeUniformMeasure ι).prod (Q.map Ψ₁)).prod (Q.map Ψ₂) := by
      let _ : Fintype (ι → Spin) := Fintype.ofFinite (ι → Spin)
      refine Measure.ext_prod fun {A B} hA hB ↦ ?_
      rw [Measure.map_apply hα (hA.prod hB), Measure.prod_prod]
      have hdecomp1 : αassoc ⁻¹' (A ×ˢ B) =
          ⋃ x : ι → Spin, ({x} ×ˢ ((Prod.mk x ⁻¹' A) ×ˢ B)) := by
        ext p; simp [αassoc, Set.mem_iUnion, eq_comm]
      have hdecomp2 : A = ⋃ x : ι → Spin, ({x} ×ˢ (Prod.mk x ⁻¹' A)) := by
        ext q; simp [Set.mem_iUnion, eq_comm]
      have hdisj1 : Pairwise fun x y : ι → Spin ↦
          Disjoint ({x} ×ˢ ((Prod.mk x ⁻¹' A) ×ˢ B)) ({y} ×ˢ ((Prod.mk y ⁻¹' A) ×ˢ B)) := by
        intro x y hxy; rw [Set.disjoint_left]; intro p hp1 hp2
        exact hxy ((Set.mem_singleton_iff.mp (Set.mem_prod.mp hp1).1).symm.trans
          (Set.mem_singleton_iff.mp (Set.mem_prod.mp hp2).1))
      have hdisj2 : Pairwise fun x y : ι → Spin ↦
          Disjoint ({x} ×ˢ (Prod.mk x ⁻¹' A)) ({y} ×ˢ (Prod.mk y ⁻¹' A)) := by
        intro x y hxy; rw [Set.disjoint_left]; intro q hq1 hq2
        exact hxy ((Set.mem_singleton_iff.mp (Set.mem_prod.mp hq1).1).symm.trans
          (Set.mem_singleton_iff.mp (Set.mem_prod.mp hq2).1))
      have hm1_set : ∀ x : ι → Spin, MeasurableSet ({x} ×ˢ ((Prod.mk x ⁻¹' A) ×ˢ B)) :=
        fun x ↦ (measurableSet_singleton x).prod ((hA.preimage measurable_prodMk_left).prod hB)
      have hm2_set : ∀ x : ι → Spin, MeasurableSet ({x} ×ˢ (Prod.mk x ⁻¹' A)) :=
        fun x ↦ (measurableSet_singleton x).prod (hA.preimage measurable_prodMk_left)
      rw [hdecomp1, measure_iUnion hdisj1 hm1_set]
      conv_rhs => rw [hdecomp2, measure_iUnion hdisj2 hm2_set, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun x ↦ ?_
      rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, mul_assoc]
    rw [hpre, ← Measure.map_apply hm_mid (hα (hC₁.prod hC₂)),
      hmap_mid, ← Measure.map_apply hα (hC₁.prod hC₂), hmeas_assoc, Measure.prod_prod]
  have hm_eq : (hypercubeWalkMeasure ι).map Φ₁ = (hypercubeUniformMeasure ι).prod (Q.map Ψ₁) := by
    have hmprod : ((hypercubeUniformMeasure ι).prod Q).map (Prod.map id Ψ₁) =
        ((hypercubeUniformMeasure ι).map id).prod (Q.map Ψ₁) :=
      (Measure.map_prod_map (hypercubeUniformMeasure ι) Q measurable_id hΨ₁).symm
    rw [show Φ₁ = Prod.map id Ψ₁ from rfl, hypercubeWalkMeasure_def]
    exact hmprod.trans (by rw [Measure.map_id])
  have hm2_eq : (hypercubeWalkMeasure ι).map Φ₂ = Q.map Ψ₂ := by
    rw [show Φ₂ = Ψ₂ ∘ Prod.snd from rfl, hypercubeWalkMeasure_def,
      ← Measure.map_map hΨ₂ measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  change (hypercubeWalkMeasure ι) ((fun w ↦ (Φ₁ w, Φ₂ w)) ⁻¹' (E₁ ×ˢ E₂)) =
    (hypercubeWalkMeasure ι) (Φ₁ ⁻¹' E₁) * (hypercubeWalkMeasure ι) (Φ₂ ⁻¹' E₂)
  rw [← Measure.map_apply (hm1.prodMk hm2) (hE₁.prod hE₂), hjoint, Measure.prod_prod,
    ← hm_eq, ← hm2_eq, Measure.map_apply hm1 hE₁, Measure.map_apply hm2 hE₂]

private lemma single_step_stay_prob_le {ι α : Type*} [Fintype ι] (f : (ι → Spin) → α)
    {ω : ι → Spin} {a M : ℕ} (hM : 1 ≤ M) (hpiv : a < (spinPivotalFinset f ω).card) :
    (hypercubeWalkMeasure ι).real
      {w | f (fun i ↦ ω i * (-1 : Spin) ^ edgeClockCount (w.2 i) (1 / (M : ℝ≥0))) = f ω} ≤
        Real.exp (-(((a : ℝ) / (M : ℝ)) *
          Real.exp (-((Fintype.card ι : ℝ) / (M : ℝ))))) := by
  classical
  let P := hypercubeWalkMeasure ι
  let h : ℝ≥0 := 1 / (M : ℝ≥0)
  let E : ι → Set (HypercubeWalkSample ι) := fun i₀ ↦
    {w | edgeClockCount (w.2 i₀) h = 1 ∧ ∀ i : ι, i ≠ i₀ → edgeClockCount (w.2 i) h = 0}
  have hE_meas : ∀ i₀ : ι, MeasurableSet (E i₀) := by
    intro i₀
    have h1 : MeasurableSet {w : HypercubeWalkSample ι | edgeClockCount (w.2 i₀) h = 1} :=
      (measurableSet_singleton 1).preimage
        ((measurable_edgeClockCount h).comp ((measurable_pi_apply i₀).comp measurable_snd))
    have h2 : MeasurableSet {w : HypercubeWalkSample ι |
        ∀ i : ι, i ≠ i₀ → edgeClockCount (w.2 i) h = 0} := by
      have heq : {w : HypercubeWalkSample ι | ∀ i : ι, i ≠ i₀ → edgeClockCount (w.2 i) h = 0} =
          ⋂ (i : ι) (_ : i ≠ i₀), {w | edgeClockCount (w.2 i) h = 0} := by ext w; simp
      rw [heq]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
        (measurableSet_singleton 0).preimage
          ((measurable_edgeClockCount h).comp ((measurable_pi_apply i).comp measurable_snd))
    exact h1.inter h2
  have hE_disj : Pairwise fun i₁ i₂ : ι ↦ Disjoint (E i₁) (E i₂) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]; intro w hw1 hw2
    have h0 := hw1.2 i₂ hne.symm
    have h1 := hw2.1
    omega
  have hE_sub : (⋃ i₀ ∈ spinPivotalFinset f ω, E i₀) ⊆
      {w | f (fun i ↦ ω i * (-1 : Spin) ^ edgeClockCount (w.2 i) h) ≠ f ω} := by
    intro w hw
    rcases Set.mem_iUnion₂.mp hw with ⟨i₀, hi₀, h1, h0⟩
    have hcfg : (fun i ↦ ω i * (-1 : Spin) ^ edgeClockCount (w.2 i) h) = flipSpinCoord ω i₀ := by
      ext i; by_cases hii : i = i₀
      · subst hii; simp [h1]
      · simp [flipSpinCoord_of_ne _ hii, h0 i hii]
    change f (fun i ↦ ω i * (-1 : Spin) ^ edgeClockCount (w.2 i) h) ≠ f ω
    rw [hcfg]
    exact mem_spinPivotalFinset.mp hi₀
  have hE_prob : ∀ i₀ : ι, P.real (E i₀) =
      (1 / (M : ℝ)) * Real.exp (-((Fintype.card ι : ℝ) / (M : ℝ))) := by
    intro i₀
    let s : ι → Set EdgeClockSpace := fun i ↦
      if i = i₀ then {η | edgeClockCount η h = 1} else {η | edgeClockCount η h = 0}
    have hs_meas : ∀ i : ι, MeasurableSet (s i) := fun i ↦ by
      dsimp [s]; split_ifs
      · exact (measurableSet_singleton 1).preimage (measurable_edgeClockCount h)
      · exact (measurableSet_singleton 0).preimage (measurable_edgeClockCount h)
    have hpre : E i₀ = Prod.snd ⁻¹' (Set.univ.pi s) := by
      ext w; simp only [E, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, s,
        Set.mem_ofPred_eq]
      refine ⟨fun ⟨h1, h0⟩ i ↦ ?_, fun hall ↦ ?_⟩
      · split_ifs with hii
        · subst hii; exact h1
        · exact h0 i hii
      · exact ⟨by simpa using hall i₀, fun i hii ↦ by simpa [hii] using hall i⟩
    dsimp [P]
    rw [hpre, hypercubeWalkMeasure_def,
      ← map_measureReal_apply measurable_snd (MeasurableSet.univ_pi hs_meas),
      Measure.map_snd_prod, measure_univ, one_smul, Measure.infinitePi_eq_pi,
      measureReal_def, Measure.pi_pi]
    have h0_val : rateOnePoissonMeasure {η | edgeClockCount η h = 0} =
        ENNReal.ofReal (Real.exp (-(h : ℝ))) := by
      have hpre0 : {η : EdgeClockSpace | edgeClockCount η h = 0} =
          (fun η ↦ edgeClockCount η h) ⁻¹' {0} := rfl
      rw [hpre0, ← Measure.map_apply (measurable_edgeClockCount h) (measurableSet_singleton 0),
        (hasLaw_edgeClockCount h).map_eq, poissonMeasure_singleton]
      simp
    have h1_val : rateOnePoissonMeasure {η | edgeClockCount η h = 1} =
        ENNReal.ofReal ((h : ℝ) * Real.exp (-(h : ℝ))) := by
      have hpre1 : {η : EdgeClockSpace | edgeClockCount η h = 1} =
          (fun η ↦ edgeClockCount η h) ⁻¹' {1} := rfl
      rw [hpre1, ← Measure.map_apply (measurable_edgeClockCount h) (measurableSet_singleton 1),
        (hasLaw_edgeClockCount h).map_eq, poissonMeasure_singleton]
      simp [mul_comm]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hfirst : rateOnePoissonMeasure (s i₀) =
        ENNReal.ofReal ((h : ℝ) * Real.exp (-(h : ℝ))) := by
      simp [s, h1_val]
    have hrest : ∀ i ∈ Finset.univ.erase i₀,
        rateOnePoissonMeasure (s i) = ENNReal.ofReal (Real.exp (-(h : ℝ))) := by
      intro i hi; simp [s, (Finset.mem_erase.mp hi).1, h0_val]
    rw [hfirst, Finset.prod_congr rfl hrest, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (Real.exp_nonneg _),
      ← Real.exp_nat_mul]
    have hd_pos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
    have hh_coe : (h : ℝ) = 1 / (M : ℝ) := by simp [h]
    rw [hh_coe, mul_assoc, ← Real.exp_add]
    congr 2; push_cast [hd_pos]; ring
  let θ : ℝ := ((a : ℝ) / (M : ℝ)) * Real.exp (-((Fintype.card ι : ℝ) / (M : ℝ)))
  have hθ_ge : θ ≤ P.real
      {w | f (fun i ↦ ω i * (-1 : Spin) ^ edgeClockCount (w.2 i) h) ≠ f ω} := by
    calc θ ≤ ((spinPivotalFinset f ω).card : ℝ) *
          ((1 / (M : ℝ)) * Real.exp (-((Fintype.card ι : ℝ) / (M : ℝ)))) := by
          dsimp [θ]; rw [div_mul_eq_mul_div, mul_div_assoc, ← one_div_mul_eq_div]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hpiv.le)
            (by positivity : (0 : ℝ) ≤ (1 / (M : ℝ)) * Real.exp (-((Fintype.card ι : ℝ) / (M : ℝ))))
      _ = ∑ _i₀ ∈ spinPivotalFinset f ω,
            (1 / (M : ℝ)) * Real.exp (-((Fintype.card ι : ℝ) / (M : ℝ))) := by
          simp [nsmul_eq_mul]
      _ = ∑ i₀ ∈ spinPivotalFinset f ω, P.real (E i₀) :=
          Finset.sum_congr rfl fun i₀ _ ↦ (hE_prob i₀).symm
      _ = P.real (⋃ i₀ ∈ spinPivotalFinset f ω, E i₀) :=
          (measureReal_biUnion_finset (fun i₁ _ i₂ _ hne ↦ hE_disj hne)
            (fun i₀ _ ↦ hE_meas i₀)).symm
      _ ≤ P.real {w | f (fun i ↦ ω i * (-1 : Spin) ^ edgeClockCount (w.2 i) h) ≠ f ω} :=
          measureReal_mono hE_sub
  have hm_stay : MeasurableSet
      {w : HypercubeWalkSample ι |
        f (fun i ↦ ω i * (-1 : Spin) ^ edgeClockCount (w.2 i) h) = f ω} := by
    let Φ : HypercubeWalkSample ι → (ι → Spin) :=
      fun w i ↦ ω i * (-1 : Spin) ^ edgeClockCount (w.2 i) h
    have hΦ : Measurable Φ := Measurable.of_eval fun i ↦
      (measurable_of_countable (fun s : Spin ↦ ω i * s)).comp
        ((measurable_of_countable _).comp ((measurable_edgeClockCount h).comp
          ((measurable_pi_apply i).comp measurable_snd)))
    exact hΦ (Set.toFinite {y : ι → Spin | f y = f ω}).measurableSet
  have hcompl_eq : {w : HypercubeWalkSample ι |
      f (fun i ↦ ω i * (-1 : Spin) ^ edgeClockCount (w.2 i) h) ≠ f ω} =
      {w : HypercubeWalkSample ι |
        f (fun i ↦ ω i * (-1 : Spin) ^ edgeClockCount (w.2 i) h) = f ω}ᶜ := rfl
  have hprob_compl : P.real {w | f (fun i ↦ ω i * (-1 : Spin) ^ edgeClockCount (w.2 i) h) = f ω} =
      1 - P.real {w | f (fun i ↦ ω i * (-1 : Spin) ^ edgeClockCount (w.2 i) h) ≠ f ω} := by
    rw [hcompl_eq, measureReal_compl hm_stay, probReal_univ]; ring
  calc P.real {w | f (fun i ↦ ω i * (-1 : Spin) ^ edgeClockCount (w.2 i) h) = f ω}
      ≤ 1 - θ := by linarith
    _ ≤ Real.exp (-θ) := by linarith [Real.add_one_le_exp (-θ)]

private def suffixGridEvent {ι α : Type*} (f : (ι → Spin) → α) (A : Set (ι → Spin))
    (M : ℕ) (k r : ℕ) (ω₀ : ι → Spin) : Set (HypercubeWalkSample ι) :=
  {w | (∀ j ≤ k, f (fun i ↦ ω₀ i * (-1 : Spin) ^ edgeClockCount (w.2 i)
      ((j : ℝ≥0) / (M : ℝ≥0))) = f ω₀) ∧
    r ≤ ((Finset.range k).filter fun j : ℕ ↦
      @decide ((fun i ↦ ω₀ i * (-1 : Spin) ^ edgeClockCount (w.2 i)
        ((j : ℝ≥0) / (M : ℝ≥0))) ∉ A) (Classical.propDecidable _)).card}

private lemma measurableSet_suffixGridEvent {ι α : Type*} [Finite ι] (f : (ι → Spin) → α)
    (A : Set (ι → Spin)) (M k r : ℕ) (ω₀ : ι → Spin) :
    MeasurableSet (suffixGridEvent f A M k r ω₀) := by
  classical
  have hm_step : ∀ j : ℕ, Measurable (fun w : HypercubeWalkSample ι ↦
      fun i ↦ ω₀ i * (-1 : Spin) ^ edgeClockCount (w.2 i) ((j : ℝ≥0) / (M : ℝ≥0))) := fun j ↦
    Measurable.of_eval fun i ↦
      (measurable_of_countable (fun s : Spin ↦ ω₀ i * s)).comp
        ((measurable_of_countable _).comp ((measurable_edgeClockCount _).comp
          ((measurable_pi_apply i).comp measurable_snd)))
  have h1 : MeasurableSet {w : HypercubeWalkSample ι | ∀ j ≤ k,
      f (fun i ↦ ω₀ i * (-1 : Spin) ^ edgeClockCount (w.2 i)
        ((j : ℝ≥0) / (M : ℝ≥0))) = f ω₀} := by
    have heq : {w : HypercubeWalkSample ι | ∀ j ≤ k,
        f (fun i ↦ ω₀ i * (-1 : Spin) ^ edgeClockCount (w.2 i)
          ((j : ℝ≥0) / (M : ℝ≥0))) = f ω₀} =
        ⋂ (j : ℕ) (_ : j ≤ k), {w | f (fun i ↦ ω₀ i * (-1 : Spin) ^
          edgeClockCount (w.2 i) ((j : ℝ≥0) / (M : ℝ≥0))) = f ω₀} := by ext w; simp
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      (hm_step j) (Set.toFinite {y : ι → Spin | f y = f ω₀}).measurableSet
  have h2 : MeasurableSet {w : HypercubeWalkSample ι | r ≤ ((Finset.range k).filter fun j : ℕ ↦
      @decide ((fun i ↦ ω₀ i * (-1 : Spin) ^ edgeClockCount (w.2 i)
        ((j : ℝ≥0) / (M : ℝ≥0))) ∉ A) (Classical.propDecidable _)).card} := by
    let ind_j : ℕ → HypercubeWalkSample ι → ℕ := fun j w ↦
      if (fun i ↦ ω₀ i * (-1 : Spin) ^ edgeClockCount (w.2 i)
        ((j : ℝ≥0) / (M : ℝ≥0))) ∉ A then 1 else 0
    have hm_ind : ∀ j : ℕ, Measurable (ind_j j) := fun j ↦ by
      have hmem_m : MeasurableSet {w : HypercubeWalkSample ι |
          (fun i ↦ ω₀ i * (-1 : Spin) ^ edgeClockCount (w.2 i)
            ((j : ℝ≥0) / (M : ℝ≥0))) ∉ A} :=
        (hm_step j) (Set.toFinite Aᶜ).measurableSet
      exact Measurable.ite hmem_m measurable_const measurable_const
    let cnt : HypercubeWalkSample ι → ℕ := fun w ↦ ((Finset.range k).filter fun j : ℕ ↦
      @decide ((fun i ↦ ω₀ i * (-1 : Spin) ^ edgeClockCount (w.2 i)
        ((j : ℝ≥0) / (M : ℝ≥0))) ∉ A) (Classical.propDecidable _)).card
    have hcnt : Measurable cnt := by
      have heq_cnt : cnt = fun w ↦ ∑ j ∈ Finset.range k, ind_j j w := by
        ext w; simp [cnt, ind_j, Finset.card_filter]
      rw [heq_cnt]
      exact Finset.measurable_sum _ fun j _ ↦ hm_ind j
    exact hcnt (measurableSet_Ici (a := r))
  exact h1.inter h2

private lemma prob_suffixGridEvent_le {ι α : Type*} [Fintype ι] (f : (ι → Spin) → α)
    {a M : ℕ} (hM : 1 ≤ M) (k : ℕ) :
    ∀ (r : ℕ) (ω₀ : ι → Spin),
      (hypercubeWalkMeasure ι).real
        (suffixGridEvent f {ω | (spinPivotalFinset f ω).card ≤ a} M k r ω₀) ≤
          Real.exp (-(r : ℝ) * (((a : ℝ) / (M : ℝ)) *
            Real.exp (-((Fintype.card ι : ℝ) / (M : ℝ))))) := by
  let P := hypercubeWalkMeasure ι
  let A : Set (ι → Spin) := {ω | (spinPivotalFinset f ω).card ≤ a}
  let θ : ℝ := ((a : ℝ) / (M : ℝ)) * Real.exp (-((Fintype.card ι : ℝ) / (M : ℝ)))
  let h : ℝ≥0 := 1 / (M : ℝ≥0)
  induction k with
  | zero =>
    intro r ω₀
    cases r with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero]
      exact measureReal_le_one
    | succ r =>
      have hemp : suffixGridEvent f A M 0 (r + 1) ω₀ = ∅ := by
        ext w; simp [suffixGridEvent]
      rw [hemp, measureReal_empty]
      exact Real.exp_nonneg _
  | succ k ih =>
    intro r ω₀
    by_cases hr0 : r = 0
    · subst hr0
      simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero]
      exact measureReal_le_one
    · classical
      let r' : ℕ := if ω₀ ∈ A then r else r - 1
      let X₁ : HypercubeWalkSample ι → (ι → Spin) :=
        fun w i ↦ ω₀ i * (-1 : Spin) ^ edgeClockCount (w.2 i) h
      have hX₁_meas : Measurable X₁ := Measurable.of_eval fun i ↦
        (measurable_of_countable (fun s : Spin ↦ ω₀ i * s)).comp
          ((measurable_of_countable _).comp ((measurable_edgeClockCount h).comp
            ((measurable_pi_apply i).comp measurable_snd)))
      have hsub_ae : ∀ᵐ w ∂P, w ∈ suffixGridEvent f A M (k + 1) r ω₀ →
          f (X₁ w) = f ω₀ ∧ shiftWalk h w ∈ suffixGridEvent f A M k r' (X₁ w) := by
        filter_upwards [goodWalkEvent_ae] with w hw ⟨hall, hcnt⟩
        have hf1 : f (X₁ w) = f ω₀ := by
          simpa [X₁, h] using hall 1 (Nat.le_add_left 1 k)
        refine ⟨hf1, fun j hj ↦ ?_, ?_⟩
        · have hj1 : j + 1 ≤ k + 1 := Nat.add_le_add_right hj 1
          have hstep_walk : (fun i ↦ X₁ w i * (-1 : Spin) ^
              edgeClockCount (shiftClock h (w.2 i)) ((j : ℝ≥0) / (M : ℝ≥0))) =
              fun i ↦ ω₀ i * (-1 : Spin) ^
                edgeClockCount (w.2 i) (((j + 1 : ℕ) : ℝ≥0) / (M : ℝ≥0)) := by
            have hsw := shiftWalk_hypercubeWalk (w := (ω₀, w.2)) hw h ((j : ℝ≥0) / (M : ℝ≥0))
            have htime : h + (j : ℝ≥0) / (M : ℝ≥0) = ((j + 1 : ℕ) : ℝ≥0) / (M : ℝ≥0) := by
              dsimp [h]; push_cast; rw [← add_div, add_comm]
            rw [htime] at hsw
            ext i
            have hi := congrFun hsw i
            simp only [shiftWalk, walkTransform, spinHypercubeWalk_def] at hi
            exact congrArg (fun s : Spin ↦ (s : ℤ)) hi
          change (f fun i ↦ X₁ w i * (-1 : Spin) ^
            edgeClockCount (shiftClock h (w.2 i)) ((j : ℝ≥0) / (M : ℝ≥0))) = f (X₁ w)
          rw [hstep_walk, hall (j + 1) hj1, hf1]
        · let p₀ : ℕ → Prop := fun j ↦
            (fun i ↦ ω₀ i * (-1 : Spin) ^
              edgeClockCount (w.2 i) ((j : ℝ≥0) / (M : ℝ≥0))) ∉ A
          have hp₀_0 : p₀ 0 ↔ ω₀ ∉ A := by
            have h0 : (fun i ↦ ω₀ i * (-1 : Spin) ^
                edgeClockCount (w.2 i) (((0 : ℕ) : ℝ≥0) / (M : ℝ≥0))) = ω₀ := by
              ext i; simp
            exact iff_of_eq (congrArg (fun v ↦ v ∉ A) h0)
          have hrange_eq : ((Finset.range (k + 1)).filter fun j : ℕ ↦ p₀ j).card =
              (if ω₀ ∉ A then 1 else 0) +
                ((Finset.range k).filter fun j : ℕ ↦
                  (fun i ↦ X₁ w i * (-1 : Spin) ^
                    edgeClockCount (shiftClock h (w.2 i)) ((j : ℝ≥0) / (M : ℝ≥0))) ∉ A).card := by
            have hsplit : Finset.range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) := by
              ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
            have hshift_ico : ((Finset.Ico 1 (k + 1)).filter fun j : ℕ ↦ p₀ j).card =
                ((Finset.range k).filter fun j : ℕ ↦
                  (fun i ↦ X₁ w i * (-1 : Spin) ^
                    edgeClockCount (shiftClock h (w.2 i)) ((j : ℝ≥0) / (M : ℝ≥0))) ∉ A).card := by
              refine Finset.card_bij (fun j _ ↦ j - 1) ?_ ?_ ?_
              · intro j hj
                rcases Finset.mem_filter.mp hj with ⟨hj_ico, hjA⟩
                rcases Finset.mem_Ico.mp hj_ico with ⟨hj1, hj2⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
                have hj_eq : ((j - 1 : ℕ) + 1) = j := by omega
                have hsw := shiftWalk_hypercubeWalk (w := (ω₀, w.2)) hw h
                  (((j - 1 : ℕ) : ℝ≥0) / (M : ℝ≥0))
                have htime : h + ((j - 1 : ℕ) : ℝ≥0) / (M : ℝ≥0) = (j : ℝ≥0) / (M : ℝ≥0) := by
                  dsimp [h]; rw [← add_div, add_comm]; congr 1
                  exact_mod_cast hj_eq
                rw [htime] at hsw
                have hcfg_eq : (fun i ↦ X₁ w i * (-1 : Spin) ^
                    edgeClockCount (shiftClock h (w.2 i)) (((j - 1 : ℕ) : ℝ≥0) / (M : ℝ≥0))) =
                    fun i ↦ ω₀ i * (-1 : Spin) ^
                      edgeClockCount (w.2 i) ((j : ℝ≥0) / (M : ℝ≥0)) := by
                  ext i
                  have hi := congrFun hsw i
                  simp only [shiftWalk, walkTransform, spinHypercubeWalk_def] at hi
                  exact congrArg (fun s : Spin ↦ (s : ℤ)) hi
                rw [hcfg_eq]; exact hjA
              · intro j₁ hj₁ j₂ hj₂ heq
                have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj₁).1).1
                have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj₂).1).1
                omega
              · intro j hj
                rcases Finset.mem_filter.mp hj with ⟨hj_rng, hjA⟩
                have hjk := Finset.mem_range.mp hj_rng
                refine ⟨j + 1, Finset.mem_filter.mpr
                  ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
                have hsw := shiftWalk_hypercubeWalk (w := (ω₀, w.2)) hw h ((j : ℝ≥0) / (M : ℝ≥0))
                have htime : h + (j : ℝ≥0) / (M : ℝ≥0) = ((j + 1 : ℕ) : ℝ≥0) / (M : ℝ≥0) := by
                  dsimp [h]; push_cast; rw [← add_div, add_comm]
                rw [htime] at hsw
                have hcfg_eq : (fun i ↦ X₁ w i * (-1 : Spin) ^
                    edgeClockCount (shiftClock h (w.2 i)) ((j : ℝ≥0) / (M : ℝ≥0))) =
                    fun i ↦ ω₀ i * (-1 : Spin) ^
                      edgeClockCount (w.2 i) (((j + 1 : ℕ) : ℝ≥0) / (M : ℝ≥0)) := by
                  ext i
                  have hi := congrFun hsw i
                  simp only [shiftWalk, walkTransform, spinHypercubeWalk_def] at hi
                  exact congrArg (fun s : Spin ↦ (s : ℤ)) hi
                change (fun i ↦ ω₀ i * (-1 : Spin) ^
                  edgeClockCount (w.2 i) (((j + 1 : ℕ) : ℝ≥0) / (M : ℝ≥0))) ∉ A
                rw [← hcfg_eq]; exact hjA
            rw [Finset.card_filter, Finset.card_filter, hsplit,
              Finset.sum_insert (by simp), ← Finset.card_filter, hshift_ico,
              ← Finset.card_filter]
            by_cases hωA : ω₀ ∈ A
            · have hp₀0 : ¬p₀ 0 := by rwa [hp₀_0, not_not]
              simp [hp₀0, hωA]
            · have hp₀0 : p₀ 0 := by rwa [hp₀_0]
              simp [hp₀0, hωA]
          have hcnt' : r ≤ ((Finset.range (k + 1)).filter fun j : ℕ ↦ p₀ j).card := by
            simpa [p₀] using hcnt
          rw [hrange_eq] at hcnt'
          have hcard_eq : ((Finset.range k).filter fun j : ℕ ↦
              (fun i ↦ X₁ w i * (-1 : Spin) ^
                edgeClockCount (shiftClock h (w.2 i)) ((j : ℝ≥0) / (M : ℝ≥0))) ∉ A).card =
              ((Finset.range k).filter fun j : ℕ ↦
                @decide ((fun i ↦ X₁ w i * (-1 : Spin) ^
                  edgeClockCount ((shiftWalk h w).2 i) ((j : ℝ≥0) / (M : ℝ≥0))) ∉ A)
                  (Classical.propDecidable _)).card := by
            congr 1; ext j; simp [shiftWalk, walkTransform]
          rw [hcard_eq] at hcnt'
          by_cases hωA : ω₀ ∈ A
          · simp only [r', hωA, ↓reduceIte, not_true_eq_false, zero_add] at hcnt' ⊢; exact hcnt'
          · simp only [r', hωA, ↓reduceIte, not_false_eq_true] at hcnt' ⊢; omega
      let S₁ : Finset (ι → Spin) := Finset.univ.filter (fun ω₁ : ι → Spin ↦ f ω₁ = f ω₀)
      have hdecomp_union : {w : HypercubeWalkSample ι |
          f (X₁ w) = f ω₀ ∧ shiftWalk h w ∈ suffixGridEvent f A M k r' (X₁ w)} =
          ⋃ ω₁ ∈ S₁,
            ({w | X₁ w = ω₁} ∩ {w | shiftWalk h w ∈ suffixGridEvent f A M k r' ω₁}) := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop,
          S₁, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hf1, hs⟩ ↦ ⟨X₁ w, hf1, rfl, hs⟩,
          fun ⟨_, hf1, hxeq, hs⟩ ↦ ⟨hxeq ▸ hf1, hxeq ▸ hs⟩⟩
      have hindep_step : ∀ ω₁ : ι → Spin,
          P.real ({w | X₁ w = ω₁} ∩ {w | shiftWalk h w ∈ suffixGridEvent f A M k r' ω₁}) =
            P.real {w | X₁ w = ω₁} *
              P.real (suffixGridEvent f A M k r' ω₁) := by
        intro ω₁
        let Φ₁ : HypercubeWalkSample ι → (ι → Spin) × (ι → EdgeClockSpace) :=
          fun w ↦ (w.1, fun i ↦ (w.2 i).restrict (Ioc 0 h))
        let Φ₂ : HypercubeWalkSample ι → (ι → EdgeClockSpace) :=
          fun w ↦ fun i ↦ (w.2 i).restrict (Ioi h)
        let E₁ : Set ((ι → Spin) × (ι → EdgeClockSpace)) :=
          {q | (fun i ↦ ω₀ i * (-1 : Spin) ^ edgeClockCount (q.2 i) h) = ω₁}
        let E₂ : Set (ι → EdgeClockSpace) :=
          {ζ | ((fun _ : ι ↦ negSpin), fun i ↦ (ζ i).map (fun u : ℝ≥0 ↦ u - h)) ∈
            suffixGridEvent f A M k r' ω₁}
        have hE₁_m : MeasurableSet E₁ := by
          have hm : Measurable (fun q : (ι → Spin) × (ι → EdgeClockSpace) ↦
              fun i ↦ ω₀ i * (-1 : Spin) ^ edgeClockCount (q.2 i) h) :=
            Measurable.of_eval fun i ↦
              (measurable_of_countable (fun s : Spin ↦ ω₀ i * s)).comp
                ((measurable_of_countable _).comp ((measurable_edgeClockCount h).comp
                  ((measurable_pi_apply i).comp measurable_snd)))
          exact hm (measurableSet_singleton ω₁)
        have hE₂_m : MeasurableSet E₂ := by
          have hsub_meas : Measurable (fun u : ℝ≥0 ↦ u - h) := by fun_prop
          have hm : Measurable (fun ζ : ι → EdgeClockSpace ↦
              ((fun _ : ι ↦ negSpin), fun i ↦ (ζ i).map (fun u : ℝ≥0 ↦ u - h))) :=
            measurable_const.prodMk (Measurable.of_eval fun i ↦ by
              refine Measure.measurable_measure.mpr fun C hC ↦ ?_
              have hfn : (fun ζ : ι → EdgeClockSpace ↦ ((ζ i).map (fun u : ℝ≥0 ↦ u - h)) C) =
                  fun ζ ↦ ζ i ((fun u : ℝ≥0 ↦ u - h) ⁻¹' C) := by
                ext ζ; simp [Measure.map_apply hsub_meas hC]
              rw [hfn]; exact (Measure.measurable_coe (hC.preimage hsub_meas)).comp
                (measurable_pi_apply i))
          exact hm (measurableSet_suffixGridEvent f A M k r' ω₁)
        have hp1 : {w | X₁ w = ω₁} = Φ₁ ⁻¹' E₁ := by
          ext w; simp [X₁, Φ₁, E₁, edgeClockCount_def, Measure.restrict_apply measurableSet_Ioc]
        have hp2 : {w | shiftWalk h w ∈ suffixGridEvent f A M k r' ω₁} = Φ₂ ⁻¹' E₂ := by
          ext w; simp [shiftWalk, walkTransform, shiftClock, suffixGridEvent, Φ₂, E₂]
        have hp2_pre : {w | shiftWalk h w ∈ suffixGridEvent f A M k r' ω₁} =
            shiftWalk h ⁻¹' suffixGridEvent f A M k r' ω₁ := rfl
        rw [hp1, hp2, measureReal_def, measureReal_def,
          (indepFun_iff_measure_inter_preimage_eq_mul.mp (past_future_indep_walk h))
            E₁ E₂ hE₁_m hE₂_m, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← hp2,
          hp2_pre, ← map_measureReal_apply (measurable_shiftWalk h)
            (measurableSet_suffixGridEvent f A M k r' ω₁),
          map_shiftWalk]
      have hsum_le : P.real (suffixGridEvent f A M (k + 1) r ω₀) ≤
          P.real {w | f (X₁ w) = f ω₀} *
            Real.exp (-(r' : ℝ) * θ) := by
        have hstep1 : P.real (suffixGridEvent f A M (k + 1) r ω₀) ≤
            P.real {w | f (X₁ w) = f ω₀ ∧ shiftWalk h w ∈ suffixGridEvent f A M k r' (X₁ w)} := by
          rw [measureReal_def, measureReal_def]
          exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)
        have hdisj_S₁ : ∀ ω₁ ∈ S₁, ∀ ω₂ ∈ S₁, ω₁ ≠ ω₂ →
            Disjoint ({w : HypercubeWalkSample ι | X₁ w = ω₁} ∩
                {w | shiftWalk h w ∈ suffixGridEvent f A M k r' ω₁})
              ({w : HypercubeWalkSample ι | X₁ w = ω₂} ∩
                {w | shiftWalk h w ∈ suffixGridEvent f A M k r' ω₂}) := by
          intro ω₁ _ ω₂ _ hne
          rw [Set.disjoint_left]; intro w hw1 hw2
          exact hne (hw1.1.symm.trans hw2.1)
        rw [hdecomp_union, measureReal_biUnion_finset hdisj_S₁
          (fun ω₁ _ ↦ (hX₁_meas (measurableSet_singleton ω₁)).inter
            ((measurable_shiftWalk h) (measurableSet_suffixGridEvent f A M k r' ω₁)))
          (fun _ _ ↦ measure_ne_top P _)] at hstep1
        calc P.real (suffixGridEvent f A M (k + 1) r ω₀)
            ≤ ∑ ω₁ ∈ S₁,
                P.real ({w | X₁ w = ω₁} ∩
                  {w | shiftWalk h w ∈ suffixGridEvent f A M k r' ω₁}) := hstep1
          _ = ∑ ω₁ ∈ S₁,
                P.real {w | X₁ w = ω₁} * P.real (suffixGridEvent f A M k r' ω₁) :=
              Finset.sum_congr rfl fun ω₁ _ ↦ hindep_step ω₁
          _ ≤ ∑ ω₁ ∈ S₁,
                P.real {w | X₁ w = ω₁} * Real.exp (-(r' : ℝ) * θ) := by
              refine Finset.sum_le_sum fun ω₁ _ ↦ ?_
              exact mul_le_mul_of_nonneg_left (ih r' ω₁) measureReal_nonneg
          _ = (∑ ω₁ ∈ S₁,
                P.real {w | X₁ w = ω₁}) * Real.exp (-(r' : ℝ) * θ) := (Finset.sum_mul _ _ _).symm
          _ = P.real {w | f (X₁ w) = f ω₀} * Real.exp (-(r' : ℝ) * θ) := by
              congr 1
              have hdisj_X₁ : ∀ ω₁ ∈ S₁, ∀ ω₂ ∈ S₁, ω₁ ≠ ω₂ →
                  Disjoint {w : HypercubeWalkSample ι | X₁ w = ω₁}
                    {w : HypercubeWalkSample ι | X₁ w = ω₂} := by
                intro ω₁ _ ω₂ _ hne
                rw [Set.disjoint_left]; intro w hw1 hw2
                exact hne (hw1.symm.trans hw2)
              rw [← measureReal_biUnion_finset hdisj_X₁
                (fun ω₁ _ ↦ hX₁_meas (measurableSet_singleton ω₁))
                (fun _ _ ↦ measure_ne_top P _)]
              congr 1; ext w; simp [S₁, eq_comm]
      by_cases hωA : ω₀ ∈ A
      · have hr' : r' = r := by simp [r', hωA]
        rw [hr'] at hsum_le
        calc P.real (suffixGridEvent f A M (k + 1) r ω₀)
            ≤ P.real {w | f (X₁ w) = f ω₀} * Real.exp (-(r : ℝ) * θ) := hsum_le
          _ ≤ 1 * Real.exp (-(r : ℝ) * θ) :=
              mul_le_mul_of_nonneg_right measureReal_le_one (Real.exp_nonneg _)
          _ = Real.exp (-(r : ℝ) * θ) := one_mul _
      · have hr' : r' = r - 1 := by simp [r', hωA]
        have hpiv : a < (spinPivotalFinset f ω₀).card := by
          simpa [A] using hωA
        have hstep_stay : P.real {w | f (X₁ w) = f ω₀} ≤ Real.exp (-θ) :=
          single_step_stay_prob_le f hM hpiv
        rw [hr'] at hsum_le
        calc P.real (suffixGridEvent f A M (k + 1) r ω₀)
            ≤ P.real {w | f (X₁ w) = f ω₀} * Real.exp (-((r - 1 : ℕ) : ℝ) * θ) := hsum_le
          _ ≤ Real.exp (-θ) * Real.exp (-((r - 1 : ℕ) : ℝ) * θ) :=
              mul_le_mul_of_nonneg_right hstep_stay (Real.exp_nonneg _)
          _ = Real.exp (-θ + -((r - 1 : ℕ) : ℝ) * θ) := (Real.exp_add _ _).symm
          _ = Real.exp (-(r : ℝ) * θ) := by
              congr 1; push_cast [Nat.one_le_iff_ne_zero.mpr hr0]; ring

end WalkHelpers

/-- Large pivotality implies volatility:
if $\lim_{n \to \infty} \mathbb{P}_{\iota_n}[|P_{f_n}(\omega)| > a_n] = 1$ for a sequence
$a_n \to \infty$, then $(f_n)_{n \in \mathbb{N}}$ is volatile. -/
theorem isVolatileSeq_of_pivotalFinset_card_gt_tendsto_one {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {α : Type*} {f : ∀ n, (ι n → Spin) → α} {a : ℕ → ℕ}
    (ha : Filter.Tendsto a Filter.atTop Filter.atTop)
    (hpiv : Filter.Tendsto
      (fun n ↦ (hypercubeUniformMeasure (ι n)).real
        {ω | a n < (spinPivotalFinset (f n) ω).card})
      Filter.atTop (nhds 1)) :
    IsVolatileSeq f := by
  classical
  rw [isVolatileSeq_iff_tendsto_walkCrossingCount_eq_zero, Metric.tendsto_atTop]
  intro ε hε
  let ε₀ : ℝ := min (ε / 3) (1 / 4)
  have hε₀_pos : 0 < ε₀ := lt_min (by linarith) (by norm_num)
  have hε₀_lt_half : ε₀ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hA_tendsto : Filter.Tendsto
      (fun n ↦ (hypercubeUniformMeasure (ι n)).real
        {ω | (spinPivotalFinset (f n) ω).card ≤ a n})
      Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto
        (fun n ↦ (1 : ℝ) - (hypercubeUniformMeasure (ι n)).real
          {ω | a n < (spinPivotalFinset (f n) ω).card})
        Filter.atTop (nhds (1 - 1)) := tendsto_const_nhds.sub hpiv
    rw [sub_self] at hsub
    refine hsub.congr fun n ↦ ?_
    have hcompl : {ω : ι n → Spin | (spinPivotalFinset (f n) ω).card ≤ a n} =
        {ω : ι n → Spin | a n < (spinPivotalFinset (f n) ω).card}ᶜ := by
      ext ω; simp
    rw [hcompl, measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hA_tendsto) (ε₀ ^ 2) (sq_pos_of_pos hε₀_pos)
  have h1sub_pos : 0 < 1 - 2 * ε₀ := by linarith
  have h1sub1_pos : 0 < 1 - ε₀ := by linarith
  obtain ⟨N₂, hN₂⟩ := (tendsto_atTop_atTop.mp ha)
    (Nat.ceil ((Real.log (1 / (ε₀ / 2))) / (1 - 2 * ε₀)) + 1)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let P := hypercubeWalkMeasure (ι n)
  let U := hypercubeUniformMeasure (ι n)
  let A : Set (ι n → Spin) := {ω | (spinPivotalFinset (f n) ω).card ≤ a n}
  have hA_lt : U.real A < ε₀ ^ 2 := by
    have h1 := hN₁ n ((le_max_left N₁ N₂).trans hn)
    dsimp [U, A]
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h1
  have han_ge : Nat.ceil ((Real.log (1 / (ε₀ / 2))) / (1 - 2 * ε₀)) + 1 ≤ a n :=
    hN₂ n ((le_max_right N₁ N₂).trans hn)
  have hexp_lt : Real.exp (-(1 - 2 * ε₀) * (a n : ℝ)) < ε₀ / 2 := by
    have hlog_lt : Real.log (1 / (ε₀ / 2)) < (1 - 2 * ε₀) * (a n : ℝ) := by
      have hceil : (Real.log (1 / (ε₀ / 2))) / (1 - 2 * ε₀) < (a n : ℝ) := by
        calc (Real.log (1 / (ε₀ / 2))) / (1 - 2 * ε₀)
            ≤ (Nat.ceil ((Real.log (1 / (ε₀ / 2))) / (1 - 2 * ε₀)) : ℝ) := Nat.le_ceil _
          _ < (Nat.ceil ((Real.log (1 / (ε₀ / 2))) / (1 - 2 * ε₀)) : ℝ) + 1 := lt_add_one _
          _ ≤ (a n : ℝ) := by exact_mod_cast han_ge
      exact ((div_lt_iff₀ h1sub_pos).mp hceil).trans_eq (mul_comm _ _)
    calc Real.exp (-(1 - 2 * ε₀) * (a n : ℝ))
        = (Real.exp ((1 - 2 * ε₀) * (a n : ℝ)))⁻¹ := by rw [neg_mul, Real.exp_neg]
      _ < (Real.exp (Real.log (1 / (ε₀ / 2))))⁻¹ :=
          inv_strictAnti₀ (Real.exp_pos _) (Real.exp_lt_exp.mpr hlog_lt)
      _ = ε₀ / 2 := by rw [Real.exp_log (by positivity), one_div, inv_inv]
  let d : ℕ := Fintype.card (ι n)
  let M : ℕ := Nat.ceil ((d : ℝ) * (1 - ε₀) / ε₀) + 1
  have hM : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_div_M : (d : ℝ) / (M : ℝ) ≤ ε₀ / (1 - ε₀) := by
    have hceil_lt : (d : ℝ) * (1 - ε₀) / ε₀ < (M : ℝ) := by
      calc (d : ℝ) * (1 - ε₀) / ε₀
          ≤ (Nat.ceil ((d : ℝ) * (1 - ε₀) / ε₀) : ℝ) := Nat.le_ceil _
        _ < (Nat.ceil ((d : ℝ) * (1 - ε₀) / ε₀) : ℝ) + 1 := lt_add_one _
        _ = (M : ℝ) := by simp [M]
    rw [div_le_div_iff₀ hM_pos h1sub1_pos]
    have hmul := (div_lt_iff₀ hε₀_pos).mp hceil_lt
    linarith
  have hexp_dM : (1 - 2 * ε₀) / (1 - ε₀) ≤ Real.exp (-((d : ℝ) / (M : ℝ))) := by
    have h1 := Real.add_one_le_exp (-((d : ℝ) / (M : ℝ)))
    have h2 : (1 - 2 * ε₀) / (1 - ε₀) ≤ -((d : ℝ) / (M : ℝ)) + 1 := by
      have heq : (1 - 2 * ε₀) / (1 - ε₀) = 1 - ε₀ / (1 - ε₀) := by
        field_simp [h1sub1_pos.ne']; ring
      linarith
    exact h2.trans h1
  let r : ℕ := Nat.ceil ((1 - ε₀) * (M : ℝ))
  let θ : ℝ := ((a n : ℝ) / (M : ℝ)) * Real.exp (-((d : ℝ) / (M : ℝ)))
  have hrθ_ge : (1 - 2 * ε₀) * (a n : ℝ) ≤ (r : ℝ) * θ := by
    have hrc : (1 - ε₀) * (M : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
    calc (1 - 2 * ε₀) * (a n : ℝ)
        = ((1 - ε₀) * (M : ℝ)) * (((a n : ℝ) / (M : ℝ)) * ((1 - 2 * ε₀) / (1 - ε₀))) := by
          field_simp [hM_pos.ne', h1sub1_pos.ne']
      _ ≤ (r : ℝ) * θ := by
          dsimp [θ]; gcongr
  have hexp_rθ : Real.exp (-(r : ℝ) * θ) < ε₀ / 2 :=
    (Real.exp_le_exp.mpr (by linarith)).trans_lt hexp_lt
  let badCount : HypercubeWalkSample (ι n) → ℕ := fun w ↦
    ((Finset.range M).filter fun j : ℕ ↦ spinHypercubeWalk w ((j : ℝ≥0) / (M : ℝ≥0)) ∈ A).card
  let goodCount : HypercubeWalkSample (ι n) → ℕ := fun w ↦
    ((Finset.range M).filter fun j : ℕ ↦ spinHypercubeWalk w ((j : ℝ≥0) / (M : ℝ≥0)) ∉ A).card
  have hsum_counts : ∀ w : HypercubeWalkSample (ι n), badCount w + goodCount w = M := by
    intro w
    dsimp [badCount, goodCount]
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ j ∈ Finset.range M,
        ((if spinHypercubeWalk w ((j : ℝ≥0) / (M : ℝ≥0)) ∈ A then 1 else 0) +
         (if spinHypercubeWalk w ((j : ℝ≥0) / (M : ℝ≥0)) ∉ A then 1 else 0)) = 1 := fun j _ ↦ by
      by_cases hj : spinHypercubeWalk w ((j : ℝ≥0) / (M : ℝ≥0)) ∈ A <;> simp [hj]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hm_walk : ∀ j : ℕ, Measurable (fun w : HypercubeWalkSample (ι n) ↦
      spinHypercubeWalk w ((j : ℝ≥0) / (M : ℝ≥0))) := fun j ↦ by
    simp only [spinHypercubeWalk_def]
    refine Measurable.of_eval fun i ↦ ?_
    have hm1 : Measurable (fun w : HypercubeWalkSample (ι n) ↦ w.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    have hm2 : Measurable (fun w : HypercubeWalkSample (ι n) ↦
        (-1 : Spin) ^ edgeClockCount (w.2 i) ((j : ℝ≥0) / (M : ℝ≥0))) :=
      (measurable_of_countable (fun k : ℕ ↦ (-1 : Spin) ^ k)).comp
        ((measurable_edgeClockCount _).comp ((measurable_pi_apply i).comp measurable_snd))
    exact (measurable_of_countable (fun s : Spin × Spin ↦ s.1 * s.2)).comp (hm1.prodMk hm2)
  let g_step : ℕ → HypercubeWalkSample (ι n) → ℝ := fun j w ↦
    A.indicator (fun _ ↦ (1 : ℝ)) (spinHypercubeWalk w ((j : ℝ≥0) / (M : ℝ≥0)))
  have hm_g : ∀ j : ℕ, Measurable (g_step j) := fun j ↦
    Measurable.indicator measurable_const ((hm_walk j) (Set.toFinite A).measurableSet)
  have hint_g : ∀ j : ℕ, Integrable (g_step j) P := fun j ↦
    Integrable.of_bound (hm_g j).aestronglyMeasurable 1
      (ae_of_all P fun w ↦ by
        simp only [g_step, Real.norm_eq_abs, Set.indicator_apply]
        split_ifs <;> norm_num)
  have hbad_eq : (fun w : HypercubeWalkSample (ι n) ↦ (badCount w : ℝ)) =
      fun w ↦ ∑ j ∈ Finset.range M, g_step j w := by
    ext w; simp [badCount, g_step, Finset.sum_boole, Set.indicator_apply]
  have hsum_int_and_eq : ∀ s : Finset ℕ,
      Integrable (fun w ↦ ∑ j ∈ s, g_step j w) P ∧
        ∫ w, (∑ j ∈ s, g_step j w) ∂P = ∑ j ∈ s, ∫ w, g_step j w ∂P := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      refine ⟨(hint_g a).add ih.1, ?_⟩
      rw [integral_add (hint_g a) ih.1, ih.2]
  have hint_bad : ∫ w, (badCount w : ℝ) ∂P = (M : ℝ) * U.real A := by
    rw [hbad_eq, (hsum_int_and_eq (Finset.range M)).2]
    have hterm : ∀ j : ℕ, ∫ w, g_step j w ∂P = U.real A := fun j ↦ by
      have hg_pre : g_step j =
          ((fun w ↦ spinHypercubeWalk w ((j : ℝ≥0) / (M : ℝ≥0))) ⁻¹' A).indicator
            (fun _ ↦ (1 : ℝ)) := by
        ext w; simp [g_step, Set.indicator_apply]
      rw [hg_pre, integral_indicator_const (1 : ℝ) ((hm_walk j) (Set.toFinite A).measurableSet),
        smul_eq_mul, mul_one,
        ← map_measureReal_apply (hm_walk j) (Set.toFinite A).measurableSet,
        (hasLaw_spinHypercubeWalk (ι n) ((j : ℝ≥0) / (M : ℝ≥0))).map_eq]
    simp [hterm]
  have hbad_ge_prob : P.real {w | ε₀ * (M : ℝ) ≤ (badCount w : ℝ)} < ε₀ := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P fun _ ↦ Nat.cast_nonneg _)
      ((hsum_int_and_eq (Finset.range M)).1.congr (ae_of_all P fun w ↦
        (congrFun hbad_eq w).symm))
      (ε₀ * (M : ℝ))
    rw [hint_bad] at hmarkov
    have hmul_lt : (ε₀ * (M : ℝ)) * P.real {w | ε₀ * (M : ℝ) ≤ (badCount w : ℝ)} <
        (ε₀ * (M : ℝ)) * ε₀ := by
      calc (ε₀ * (M : ℝ)) * P.real {w | ε₀ * (M : ℝ) ≤ (badCount w : ℝ)}
          ≤ (M : ℝ) * U.real A := hmarkov
        _ < (M : ℝ) * ε₀ ^ 2 := mul_lt_mul_of_pos_left hA_lt hM_pos
        _ = (ε₀ * (M : ℝ)) * ε₀ := by ring
    exact lt_of_mul_lt_mul_left hmul_lt (by positivity)
  have hgood_part : P.real {w | walkCrossingCount (f n) w = 0 ∧
      (badCount w : ℝ) < ε₀ * (M : ℝ)} < ε₀ / 2 := by
    have hsub_ae : ∀ᵐ w ∂P,
        w ∈ {w | walkCrossingCount (f n) w = 0 ∧ (badCount w : ℝ) < ε₀ * (M : ℝ)} →
          w ∈ ⋃ ω₀ : ι n → Spin,
            ({w | w.1 = ω₀} ∩ suffixGridEvent (f n) A M M r ω₀) := by
      filter_upwards [goodWalkEvent_ae] with w hw ⟨hcross0, hbad_lt⟩
      have hcross0' : intervalCrossingCount (f n) 0 1 w = 0 := by
        rw [walkCrossingCount_def] at hcross0; exact hcross0
      refine Set.mem_iUnion.mpr ⟨w.1, rfl, fun j hj ↦ ?_, ?_⟩
      · have hj_le1 : ((j : ℝ≥0) / (M : ℝ≥0)) ≤ 1 :=
          div_le_one_of_le₀ (Nat.cast_le.mpr hj) zero_le
        have hconst := (goodWalk_intervalCrossingCount_eq_zero_iff (f n) hw zero_le).mp hcross0'
          ((j : ℝ≥0) / (M : ℝ≥0)) ⟨zero_le, hj_le1⟩ 0 ⟨zero_le, zero_le⟩
        rw [spinHypercubeWalk_def, spinHypercubeWalk_zero] at hconst
        exact hconst
      · have htot : (badCount w : ℝ) + (goodCount w : ℝ) = (M : ℝ) := by
          exact_mod_cast hsum_counts w
        have hgood_gt : (1 - ε₀) * (M : ℝ) ≤ (goodCount w : ℝ) := by linarith
        exact Nat.ceil_le.mpr (by simpa [goodCount, spinHypercubeWalk_def] using hgood_gt)
    have hdisj : Pairwise fun ω₁ ω₂ : ι n → Spin ↦
        Disjoint ({w : HypercubeWalkSample (ι n) | w.1 = ω₁} ∩
          suffixGridEvent (f n) A M M r ω₁)
          ({w | w.1 = ω₂} ∩ suffixGridEvent (f n) A M M r ω₂) := by
      intro ω₁ ω₂ hne; rw [Set.disjoint_left]; intro w hw1 hw2
      exact hne (hw1.1.symm.trans hw2.1)
    have hmeas_term : ∀ ω₀ : ι n → Spin,
        MeasurableSet ({w : HypercubeWalkSample (ι n) | w.1 = ω₀} ∩
          suffixGridEvent (f n) A M M r ω₀) := fun ω₀ ↦
      ((measurableSet_singleton ω₀).preimage measurable_fst).inter
        (measurableSet_suffixGridEvent (f n) A M M r ω₀)
    have hU_sum : ∑ ω₀ : ι n → Spin, U.real {ω₀} = 1 := by
      rw [← measureReal_iUnion_fintype
        (fun x y hxy ↦ Set.disjoint_singleton.mpr hxy) (fun _ ↦ measurableSet_singleton _)
        (fun _ ↦ measure_ne_top U _),
        Set.iUnion_of_singleton, probReal_univ]
    calc P.real {w | walkCrossingCount (f n) w = 0 ∧ (badCount w : ℝ) < ε₀ * (M : ℝ)}
        ≤ P.real (⋃ ω₀ : ι n → Spin,
            ({w | w.1 = ω₀} ∩ suffixGridEvent (f n) A M M r ω₀)) := by
          rw [measureReal_def, measureReal_def]
          exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)
      _ = ∑ ω₀ : ι n → Spin, P.real ({w | w.1 = ω₀} ∩
            suffixGridEvent (f n) A M M r ω₀) :=
          measureReal_iUnion_fintype hdisj hmeas_term (fun _ ↦ measure_ne_top P _)
      _ = ∑ ω₀ : ι n → Spin, U.real {ω₀} *
            P.real (suffixGridEvent (f n) A M M r ω₀) := by
          refine Finset.sum_congr rfl fun ω₀ _ ↦ ?_
          let S₀ : Set (ι n → EdgeClockSpace) :=
            {η | ((fun _ : ι n ↦ negSpin), η) ∈ suffixGridEvent (f n) A M M r ω₀}
          have hpre_pair : {w : HypercubeWalkSample (ι n) | w.1 = ω₀} ∩
              suffixGridEvent (f n) A M M r ω₀ = {ω₀} ×ˢ S₀ := by
            ext w
            simp only [S₀, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod,
              Set.mem_singleton_iff, eq_comm]
            refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
          have hpre_snd : suffixGridEvent (f n) A M M r ω₀ = Prod.snd ⁻¹' S₀ := by
            ext w
            simp only [S₀, Set.mem_preimage, Set.mem_ofPred_eq]
            rfl
          have hS₀_meas : MeasurableSet S₀ :=
            (measurableSet_suffixGridEvent (f n) A M M r ω₀).preimage
              (measurable_const.prodMk measurable_id)
          dsimp [P, U]
          rw [hpre_pair, hpre_snd, ← map_measureReal_apply measurable_snd hS₀_meas,
            hypercubeWalkMeasure_def, Measure.map_snd_prod, measure_univ, one_smul,
            measureReal_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
          rfl
      _ ≤ ∑ ω₀ : ι n → Spin, U.real {ω₀} * Real.exp (-(r : ℝ) * θ) := by
          refine Finset.sum_le_sum fun ω₀ _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (prob_suffixGridEvent_le (f n) hM M r ω₀)
            measureReal_nonneg
      _ = (∑ ω₀ : ι n → Spin, U.real {ω₀}) * Real.exp (-(r : ℝ) * θ) :=
          (Finset.sum_mul _ _ _).symm
      _ = Real.exp (-(r : ℝ) * θ) := by rw [hU_sum, one_mul]
      _ < ε₀ / 2 := hexp_rθ
  have hsub_two : {w : HypercubeWalkSample (ι n) | walkCrossingCount (f n) w = 0} ⊆
      {w | ε₀ * (M : ℝ) ≤ (badCount w : ℝ)} ∪
        {w | walkCrossingCount (f n) w = 0 ∧ (badCount w : ℝ) < ε₀ * (M : ℝ)} := by
    intro w hw
    by_cases hge : ε₀ * (M : ℝ) ≤ (badCount w : ℝ)
    · exact Or.inl hge
    · exact Or.inr ⟨hw, lt_of_not_ge hge⟩
  calc P.real {w | walkCrossingCount (f n) w = 0}
      ≤ P.real ({w | ε₀ * (M : ℝ) ≤ (badCount w : ℝ)} ∪
          {w | walkCrossingCount (f n) w = 0 ∧ (badCount w : ℝ) < ε₀ * (M : ℝ)}) :=
        measureReal_mono hsub_two
    _ ≤ P.real {w | ε₀ * (M : ℝ) ≤ (badCount w : ℝ)} +
          P.real {w | walkCrossingCount (f n) w = 0 ∧ (badCount w : ℝ) < ε₀ * (M : ℝ)} :=
        measureReal_union_le _ _
    _ < ε₀ + ε₀ / 2 := add_lt_add hbad_ge_prob hgood_part
    _ ≤ ε / 3 + (ε / 3) / 2 := by
        have hle : ε₀ ≤ ε / 3 := min_le_left _ _
        linarith
    _ < ε := by linarith

end PaperLib.ProbabilityTheory
