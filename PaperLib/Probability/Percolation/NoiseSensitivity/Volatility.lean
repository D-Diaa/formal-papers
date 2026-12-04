module

public import PaperLib.Probability.Percolation.NoiseSensitivity.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Probability.PointProcess.Poisson.Count
public import TauCeti.Probability.Distributions.Poisson.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Law
import TauCeti.Probability.PointProcess.Poisson.Superposition.Basic

/-!
# Continuous-Time Hypercube Random Walk, Volatility, and Tameness

Continuous-time stationary random walk on $\{-1, 1\}^\iota$ driven by independent rate-$1$
Poisson edge clocks, path value-change counts $C_n$ on $[0, 1]$, asymptotic volatility and
tameness, benchmark behavior on constants and dictatorships, equivalence of volatility with
$\mathbb{P}[C_n = 0] \to 0$, and the large-pivotality volatility criterion of Jonasson and Steif.

## Main declarations

* `PaperLib.ProbabilityTheory.EdgeClockSpace`, `PaperLib.ProbabilityTheory.rateOnePoissonMeasure`,
  `PaperLib.ProbabilityTheory.isPoissonRandomMeasure_rateOnePoissonMeasure`,
  `PaperLib.ProbabilityTheory.edgeClockCount`, `PaperLib.ProbabilityTheory.HypercubeWalkSample`,
  `PaperLib.ProbabilityTheory.hypercubeWalkMeasure`,
  `PaperLib.ProbabilityTheory.spinHypercubeWalk`,
  `PaperLib.ProbabilityTheory.hasLaw_spinHypercubeWalk`,
  `PaperLib.ProbabilityTheory.ae_eventually_eq_spinHypercubeWalk_nhdsGE`.
* `PaperLib.ProbabilityTheory.IsPathAlternation`, `PaperLib.ProbabilityTheory.pathChangeCount`,
  `PaperLib.ProbabilityTheory.walkCrossingCount`, `PaperLib.ProbabilityTheory.IsVolatileSeq`,
  `PaperLib.ProbabilityTheory.IsTameSeq`.
* `PaperLib.ProbabilityTheory.pathChangeCount_eq_zero_iff`,
  `PaperLib.ProbabilityTheory.pathChangeCount_add_le`,
  `PaperLib.ProbabilityTheory.aemeasurable_walkCrossingCount`,
  `PaperLib.ProbabilityTheory.isTameSeq_not_isVolatileSeq`,
  `PaperLib.ProbabilityTheory.isTameSeq_const`,
  `PaperLib.ProbabilityTheory.not_isVolatileSeq_const`,
  `PaperLib.ProbabilityTheory.isTameSeq_spinDictator`,
  `PaperLib.ProbabilityTheory.not_isVolatileSeq_spinDictator`,
  `PaperLib.ProbabilityTheory.tendsto_card_of_isVolatileSeq`.

## References

* I. Benjamini, G. Kalai, and O. Schramm, *Noise sensitivity of Boolean functions and applications
  to percolation*, Publ. Math. IHÉS 90 (1999), 5–43, DOI `10.1007/bf02698830`.
* C. Garban and J. E. Steif, *Noise Sensitivity of Boolean Functions and Percolation*, Cambridge
  University Press, 2014, DOI `10.1017/cbo9781139924160`.
* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997,
  DOI `10.1017/cbo9780511810633`.
-/

public section

universe u

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Stationary continuous-time hypercube random walk -/

section ContinuousWalk

/-- Sample space of a single coordinate's rate-1 Poisson edge clock on $\mathbb{R}_{\ge 0}$. -/
abbrev EdgeClockSpace : Type := Measure ℝ≥0

/-- Canonical law of a homogeneous rate-1 Poisson point process on $\mathbb{R}_{\ge 0}$. -/
noncomputable def rateOnePoissonMeasure : Measure EdgeClockSpace :=
  have : IsLocallyFiniteMeasure (((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume) :=
    TauCeti.nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  MeasureTheory.Measure.poissonLaw (((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume)

/-- Unfolding `rateOnePoissonMeasure`. -/
theorem rateOnePoissonMeasure_def :
    rateOnePoissonMeasure =
      have : IsLocallyFiniteMeasure (((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume) :=
        TauCeti.nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
      MeasureTheory.Measure.poissonLaw (((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume) := (rfl)

instance instIsProbabilityMeasureRateOnePoissonMeasure :
    IsProbabilityMeasure rateOnePoissonMeasure := by
  have : IsLocallyFiniteMeasure (((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume) :=
    TauCeti.nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  rw [rateOnePoissonMeasure_def]; infer_instance

/-- The identity random measure under `rateOnePoissonMeasure` is a rate-1 Poisson process. -/
theorem isPoissonRandomMeasure_rateOnePoissonMeasure :
    TauCeti.Probability.IsPoissonRandomMeasure
      rateOnePoissonMeasure id (((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume) := by
  have : IsLocallyFiniteMeasure (((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume) :=
    TauCeti.nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  exact TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun _ hf ↦ by
    simpa only [rateOnePoissonMeasure_def] using
      MeasureTheory.Measure.laplaceFunctional_poissonLaw
        (((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume) hf

/-- Cumulative clock ring count $N_\eta(t) = \lfloor \eta((0, t]) \rfloor$ on $(0, t]$. -/
noncomputable def edgeClockCount (η : EdgeClockSpace) (t : ℝ≥0) : ℕ :=
  ⌊(η (Ioc 0 t)).toNNReal⌋₊

/-- Unfolding `edgeClockCount`. -/
theorem edgeClockCount_def (η : EdgeClockSpace) (t : ℝ≥0) :
    edgeClockCount η t = ⌊(η (Ioc 0 t)).toNNReal⌋₊ := (rfl)

/-- At time `0`, the cumulative clock count is `0`. -/
@[simp, grind =]
theorem edgeClockCount_zero (η : EdgeClockSpace) : edgeClockCount η 0 = 0 := by
  simp [edgeClockCount_def]

/-- Measurability of `edgeClockCount · t`. -/
theorem measurable_edgeClockCount (t : ℝ≥0) :
    Measurable (fun η : EdgeClockSpace ↦ edgeClockCount η t) :=
  isPoissonRandomMeasure_rateOnePoissonMeasure.measurable_nat_count t

/-- Marginal law of `edgeClockCount · t` is `poissonMeasure t`. -/
theorem hasLaw_edgeClockCount (t : ℝ≥0) :
    HasLaw (fun η : EdgeClockSpace ↦ edgeClockCount η t)
      (poissonMeasure t) rateOnePoissonMeasure := by
  have : IsLocallyFiniteMeasure (((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume) :=
    TauCeti.nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  simpa [edgeClockCount_def] using
    isPoissonRandomMeasure_rateOnePoissonMeasure.hasLaw_nat_count_Ioc_smul_nnvolume 0 t

/-- Increment `edgeClockCount η t - edgeClockCount η s` for `s ≤ t` has law
`poissonMeasure (t - s)`. -/
theorem hasLaw_edgeClockCount_sub {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun η : EdgeClockSpace ↦ edgeClockCount η t - edgeClockCount η s)
      (poissonMeasure (t - s)) rateOnePoissonMeasure := by
  have : IsLocallyFiniteMeasure (((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume) :=
    TauCeti.nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  simpa [edgeClockCount_def] using
    isPoissonRandomMeasure_rateOnePoissonMeasure.hasLaw_nat_count_sub_smul_nnvolume hst

/-- The cumulative clock count process has independent increments. -/
theorem hasIndepIncrements_edgeClockCount :
    HasIndepIncrements (fun t (η : EdgeClockSpace) ↦ edgeClockCount η t) rateOnePoissonMeasure := by
  have : IsLocallyFiniteMeasure (((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume) :=
    TauCeti.nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  exact isPoissonRandomMeasure_rateOnePoissonMeasure.hasIndepIncrements_nat_count

/-- Almost surely, `edgeClockCount η` is monotone in `t : ℝ≥0`. -/
theorem ae_monotone_edgeClockCount :
    ∀ᵐ η ∂rateOnePoissonMeasure, Monotone (edgeClockCount η) := by
  have : IsLocallyFiniteMeasure (((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume) :=
    TauCeti.nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  exact isPoissonRandomMeasure_rateOnePoissonMeasure.ae_monotone_nat_count

private lemma rightCont_edgeClockCount_of_lt_top_bound (η : EdgeClockSpace) {B : ℝ≥0}
    (hfinB : η (Ioc 0 B) < ∞) {t : ℝ≥0} (htB : t < B) :
    ∀ᶠ s in nhdsWithin t (Ici t), edgeClockCount η s = edgeClockCount η t := by
  let A : ℕ → Set ℝ≥0 := fun k ↦ Ioc t (t + (B - t) / ((k : ℝ≥0) + 1))
  have hBt_pos : 0 < B - t := tsub_pos_of_lt htB
  have hA_anti : Antitone A := fun i j hij ↦ Ioc_subset_Ioc_right <|
    add_le_add_right (div_le_div_of_nonneg_left (zero_le (a := B - t)) (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hij) 1)) t
  have hA0_fin : η (A 0) ≠ ∞ := by
    refine ne_top_of_le_ne_top hfinB.ne (measure_mono ?_)
    have h1 : A 0 = Ioc t B := by simp [A, add_tsub_cancel_of_le htB.le]
    rw [h1]; exact Ioc_subset_Ioc (zero_le (a := t)) le_rfl
  have hA_inter : (⋂ k : ℕ, A k) = ∅ := by
    ext x; simp only [mem_iInter, mem_Ioc, mem_empty_iff_false, iff_false, not_forall, A]
    by_cases htx : t < x
    · obtain ⟨k, hk⟩ := exists_nat_gt (((B : ℝ) - (t : ℝ)) / ((x : ℝ) - (t : ℝ)))
      refine ⟨k, fun hle ↦ ?_⟩
      have hpos : (0 : ℝ) < (x : ℝ) - (t : ℝ) := sub_pos.mpr htx
      have hle' : (x : ℝ) - (t : ℝ) ≤ ((B : ℝ) - (t : ℝ)) / ((k : ℝ) + 1) := by
        have := NNReal.coe_le_coe.mpr hle.2; push_cast [htB.le] at this; linarith
      have hmul : (B : ℝ) - (t : ℝ) < ((k : ℝ) + 1) * ((x : ℝ) - (t : ℝ)) :=
        (div_lt_iff₀ hpos).mp (lt_trans hk (by linarith))
      have hmul2 : ((k : ℝ) + 1) * ((x : ℝ) - (t : ℝ)) ≤ (B : ℝ) - (t : ℝ) := by
        have := (le_div_iff₀' (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp hle'; linarith
      linarith
    · exact ⟨0, fun h ↦ htx h.1⟩
  have htend : Tendsto (fun k ↦ η (A k)) atTop (nhds 0) := by
    have ht := tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Ioc.nullMeasurableSet)
      hA_anti ⟨0, hA0_fin⟩
    rwa [hA_inter, measure_empty] at ht
  let m : ℕ := edgeClockCount η t
  have hgt_lt : (η (Ioc 0 t)).toNNReal < (m : ℝ≥0) + 1 := Nat.lt_floor_add_one _
  let ε : ℝ≥0 := ((m : ℝ≥0) + 1) - (η (Ioc 0 t)).toNNReal
  have hε : 0 < ε := tsub_pos_of_lt hgt_lt
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend)) (ε : ℝ) hε
  have hAK_lt : η (A K) < (ε : ℝ≥0∞) := by
    have hfinK : η (A K) ≠ ∞ := ne_top_of_le_ne_top hA0_fin (measure_mono (hA_anti (Nat.zero_le K)))
    have hd := hK K le_rfl
    simp only [Function.comp_apply, ENNReal.toReal_zero, Real.dist_eq, sub_zero,
      abs_of_nonneg ENNReal.toReal_nonneg] at hd
    rw [← ENNReal.ofReal_toReal hfinK, ENNReal.ofReal_lt_coe_iff (by positivity)]
    exact_mod_cast hd
  let δ : ℝ≥0 := (B - t) / ((K : ℝ≥0) + 1)
  have hδ : 0 < δ := div_pos hBt_pos (by positivity)
  filter_upwards [Ico_mem_nhdsGE (lt_add_of_pos_right t hδ)] with s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hts
  · rfl
  · have hsub_Ioc : Ioc t s ⊆ A K := Ioc_subset_Ioc_right hs.2.le
    have hadd : η (Ioc 0 s) = η (Ioc 0 t) + η (Ioc t s) := by
      rw [← Ioc_union_Ioc_eq_Ioc (zero_le (a := t)) hts.le,
        measure_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
    have hfin_t : η (Ioc 0 t) ≠ ∞ :=
      ne_top_of_le_ne_top hfinB.ne (measure_mono (Ioc_subset_Ioc_right htB.le))
    have hfin_ts : η (Ioc t s) ≠ ∞ :=
      ne_top_of_lt ((measure_mono hsub_Ioc).trans_lt (hAK_lt.trans_le le_top))
    have htoNN : (η (Ioc 0 s)).toNNReal < (m + 1 : ℕ) := by
      push_cast; rw [hadd, ENNReal.toNNReal_add hfin_t hfin_ts]
      have hts_lt : (η (Ioc t s)).toNNReal < ε :=
        (ENNReal.toNNReal_lt_toNNReal hfin_ts ENNReal.coe_ne_top).mpr
          ((measure_mono hsub_Ioc).trans_lt hAK_lt)
      calc (η (Ioc 0 t)).toNNReal + (η (Ioc t s)).toNNReal
          < (η (Ioc 0 t)).toNNReal + ε := add_lt_add_right hts_lt _
        _ = (m : ℝ≥0) + 1 := add_tsub_cancel_of_le hgt_lt.le
    have hle_m : edgeClockCount η s ≤ m :=
      Nat.le_of_lt_succ ((Nat.floor_lt (zero_le (a := _))).mpr htoNN)
    have hge_m : m ≤ edgeClockCount η s :=
      Nat.floor_mono (ENNReal.toNNReal_mono
        (by rw [hadd]; exact ENNReal.add_ne_top.mpr ⟨hfin_t, hfin_ts⟩)
        (measure_mono (Ioc_subset_Ioc_right hts.le)))
    exact le_antisymm hle_m hge_m

/-- Almost surely, `edgeClockCount η` is right-continuous at every `t : ℝ≥0`. -/
theorem ae_eventually_eq_edgeClockCount_nhdsGE :
    ∀ᵐ η ∂rateOnePoissonMeasure, ∀ t : ℝ≥0,
      ∀ᶠ s in nhdsWithin t (Ici t), edgeClockCount η s = edgeClockCount η t := by
  have : IsLocallyFiniteMeasure (((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume) :=
    TauCeti.nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  have hfin_all : ∀ᵐ η ∂rateOnePoissonMeasure, ∀ n : ℕ, η (Ioc 0 (n : ℝ≥0)) < ∞ :=
    ae_all_iff.mpr fun n ↦
      isPoissonRandomMeasure_rateOnePoissonMeasure.ae_lt_top measurableSet_Ioc measure_Ioc_lt_top
  filter_upwards [hfin_all] with η hfin t
  have htN : t < ((⌈t⌉₊ + 1 : ℕ) : ℝ≥0) := by
    push_cast; exact lt_of_le_of_lt (Nat.le_ceil t) (lt_add_one _)
  exact rightCont_edgeClockCount_of_lt_top_bound η (hfin (⌈t⌉₊ + 1)) htN

/-- Sample space $(\{-1, 1\}^\iota) \times (\mathrm{EdgeClockSpace}^\iota)$ of the continuous-time
hypercube random walk. -/
abbrev HypercubeWalkSample (ι : Type u) : Type u := (ι → Spin) × (ι → EdgeClockSpace)

/-- Canonical product probability measure
$\mathbb{P}_\iota \otimes \mathrm{Pois}(1)^{\otimes \iota}$ on `HypercubeWalkSample ι`. -/
noncomputable def hypercubeWalkMeasure (ι : Type u) : Measure (HypercubeWalkSample ι) :=
  (hypercubeUniformMeasure ι).prod (Measure.infinitePi (fun _ : ι ↦ rateOnePoissonMeasure))

/-- Unfolding `hypercubeWalkMeasure`. -/
theorem hypercubeWalkMeasure_def (ι : Type u) :
    hypercubeWalkMeasure ι =
      (hypercubeUniformMeasure ι).prod (Measure.infinitePi (fun _ : ι ↦ rateOnePoissonMeasure)) :=
  (rfl)

instance instIsProbabilityMeasureHypercubeWalkMeasure (ι : Type u) :
    IsProbabilityMeasure (hypercubeWalkMeasure ι) := by
  change IsProbabilityMeasure
    ((hypercubeUniformMeasure ι).prod (Measure.infinitePi (fun _ : ι ↦ rateOnePoissonMeasure)))
  infer_instance

/-- Stationary continuous-time hypercube random walk $X_t(w)_i = w_1(i) (-1)^{N_{w_2(i)}(t)}$. -/
noncomputable def spinHypercubeWalk {ι : Type*} (w : HypercubeWalkSample ι) (t : ℝ≥0)
    (i : ι) : Spin :=
  w.1 i * (-1 : Spin) ^ edgeClockCount (w.2 i) t

/-- Unfolding `spinHypercubeWalk`. -/
theorem spinHypercubeWalk_def {ι : Type*} (w : HypercubeWalkSample ι) (t : ℝ≥0) :
    spinHypercubeWalk w t = fun i ↦ w.1 i * (-1 : Spin) ^ edgeClockCount (w.2 i) t := (rfl)

/-- Evaluation of `spinHypercubeWalk`. -/
@[simp, grind =]
theorem spinHypercubeWalk_apply {ι : Type*} (w : HypercubeWalkSample ι) (t : ℝ≥0) (i : ι) :
    spinHypercubeWalk w t i = w.1 i * (-1 : Spin) ^ edgeClockCount (w.2 i) t := (rfl)

/-- At time `0`, the hypercube walk equals its initial configuration `w.1`. -/
theorem spinHypercubeWalk_zero {ι : Type*} (w : HypercubeWalkSample ι) :
    spinHypercubeWalk w 0 = w.1 := by
  ext i; simp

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

private lemma map_singleCoordWalk_measure (t : ℝ≥0) :
    (spinUniformMeasure.prod rateOnePoissonMeasure).map
      (fun p : Spin × EdgeClockSpace ↦ p.1 * (-1 : Spin) ^ edgeClockCount p.2 t) =
        spinUniformMeasure := by
  let ψ : Spin × EdgeClockSpace → Spin := fun p ↦ p.1 * (-1 : Spin) ^ edgeClockCount p.2 t
  have hmψ : Measurable ψ :=
    (measurable_of_countable (fun q : Spin × Spin ↦ q.1 * q.2)).comp
      (measurable_fst.prodMk ((measurable_of_countable _).comp
        ((measurable_edgeClockCount t).comp measurable_snd)))
  refine Measure.ext_iff_singleton.mpr fun u ↦ ?_
  rw [Measure.map_apply hmψ (measurableSet_singleton u)]
  let ind : Spin → ℝ≥0∞ := ({u} : Set Spin).indicator fun _ ↦ (1 : ℝ≥0∞)
  have hchar : (spinUniformMeasure.prod rateOnePoissonMeasure) (ψ ⁻¹' {u}) =
      ∫⁻ p, ind (ψ p) ∂(spinUniformMeasure.prod rateOnePoissonMeasure) := by
    rw [← lintegral_indicator_one (hmψ (measurableSet_singleton u))]; rfl
  have hm_ind : Measurable (fun p : Spin × EdgeClockSpace ↦ ind (ψ p)) :=
    ((measurable_indicator_const_iff (1 : ℝ≥0∞)).mpr (measurableSet_singleton u)).comp hmψ
  rw [hchar, lintegral_prod _ hm_ind.aemeasurable, lintegral_lintegral_swap hm_ind.aemeasurable]
  have hinner : ∀ η : EdgeClockSpace,
      (∫⁻ s : Spin, ind (s * (-1 : Spin) ^ edgeClockCount η t) ∂spinUniformMeasure) =
        spinUniformMeasure {u} := by
    intro η
    have hm_s : Measurable (fun s : Spin ↦ s * (-1 : Spin) ^ edgeClockCount η t) :=
      measurable_of_countable _
    calc ∫⁻ s : Spin, ind (s * (-1 : Spin) ^ edgeClockCount η t) ∂spinUniformMeasure
        = ∫⁻ s : Spin, ind s
            ∂(spinUniformMeasure.map (fun s : Spin ↦ s * (-1 : Spin) ^ edgeClockCount η t)) := by
          rw [lintegral_map ((measurable_indicator_const_iff (1 : ℝ≥0∞)).mpr
            (measurableSet_singleton u)) hm_s]
      _ = ∫⁻ s : Spin, ind s ∂spinUniformMeasure := by
          rw [map_mul_pow_neg_one_spinUniformMeasure]
      _ = spinUniformMeasure {u} := by
          rw [lintegral_indicator (measurableSet_singleton u)]; simp
  have hfun : (fun η : EdgeClockSpace ↦
      ∫⁻ s : Spin, ind (s * (-1 : Spin) ^ edgeClockCount η t) ∂spinUniformMeasure) =
      fun _ ↦ spinUniformMeasure {u} := funext hinner
  rw [hfun]
  exact (lintegral_const _).trans (by rw [measure_univ, mul_one])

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

private lemma measurable_hypercubeWalk {ι : Type*} (t : ℝ≥0) :
    Measurable (fun w : HypercubeWalkSample ι ↦ spinHypercubeWalk w t) := by
  refine Measurable.of_eval fun i ↦ ?_
  have h1 : Measurable (fun w : HypercubeWalkSample ι ↦ w.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have h2 : Measurable (fun w : HypercubeWalkSample ι ↦ (-1 : Spin) ^ edgeClockCount (w.2 i) t) :=
    (measurable_of_countable _).comp ((measurable_edgeClockCount t).comp
      ((measurable_pi_apply i).comp measurable_snd))
  exact (measurable_of_countable (fun q : Spin × Spin ↦ q.1 * q.2)).comp (h1.prodMk h2)

/-- Stationarity: at every time `t : ℝ≥0`, `spinHypercubeWalk · t` has law
`hypercubeUniformMeasure ι`. -/
theorem hasLaw_spinHypercubeWalk (ι : Type*) (t : ℝ≥0) :
    HasLaw (fun w : HypercubeWalkSample ι ↦ spinHypercubeWalk w t)
      (hypercubeUniformMeasure ι) (hypercubeWalkMeasure ι) := by
  refine ⟨(measurable_hypercubeWalk t).aemeasurable, ?_⟩
  let e := MeasurableEquiv.arrowProdEquivProdArrow Spin EdgeClockSpace ι
  let ψ : Spin × EdgeClockSpace → Spin := fun p ↦ p.1 * (-1 : Spin) ^ edgeClockCount p.2 t
  have hmψ : Measurable ψ :=
    (measurable_of_countable (fun q : Spin × Spin ↦ q.1 * q.2)).comp
      (measurable_fst.prodMk ((measurable_of_countable _).comp
        ((measurable_edgeClockCount t).comp measurable_snd)))
  have hcomp : (fun w : HypercubeWalkSample ι ↦ spinHypercubeWalk w t) ∘ e =
      fun z : ι → Spin × EdgeClockSpace ↦ fun i ↦ ψ (z i) := by ext z i; rfl
  rw [hypercubeWalkMeasure_def, hypercubeUniformMeasure_def,
    ← infinitePi_prod_map_arrowProd (fun _ : ι ↦ spinUniformMeasure)
      (fun _ : ι ↦ rateOnePoissonMeasure),
    Measure.map_map (measurable_hypercubeWalk t) e.measurable, hcomp,
    Measure.infinitePi_map_pi _ (fun _ ↦ hmψ)]
  exact congrArg Measure.infinitePi (funext fun _ ↦ map_singleCoordWalk_measure t)

private lemma map_eval_snd_hypercubeWalkMeasure {ι : Type*} (i : ι) :
    (hypercubeWalkMeasure ι).map (fun w : HypercubeWalkSample ι ↦ w.2 i) =
      rateOnePoissonMeasure := by
  have hcomp : (fun w : HypercubeWalkSample ι ↦ w.2 i) =
      (fun η : ι → EdgeClockSpace ↦ η i) ∘ Prod.snd := rfl
  rw [hypercubeWalkMeasure_def, hcomp, ← Measure.map_map (measurable_pi_apply i) measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]

/-- Over a finite coordinate set, the hypercube walk is almost surely right-continuous. -/
theorem ae_eventually_eq_spinHypercubeWalk_nhdsGE {ι : Type*} [Finite ι] :
    ∀ᵐ w ∂hypercubeWalkMeasure ι, ∀ t : ℝ≥0,
      ∀ᶠ s in nhdsWithin t (Ici t), spinHypercubeWalk w s = spinHypercubeWalk w t := by
  have hcoord : ∀ i : ι, ∀ᵐ w ∂hypercubeWalkMeasure ι, ∀ t : ℝ≥0,
      ∀ᶠ s in nhdsWithin t (Ici t), edgeClockCount (w.2 i) s = edgeClockCount (w.2 i) t := by
    intro i
    have hm : Measurable (fun w : HypercubeWalkSample ι ↦ w.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have hae := ae_eventually_eq_edgeClockCount_nhdsGE
    rw [← map_eval_snd_hypercubeWalkMeasure i] at hae
    exact ae_of_ae_map hm.aemeasurable hae
  filter_upwards [ae_all_iff.mpr hcoord] with w hw t
  filter_upwards [Filter.eventually_all.mpr fun i ↦ hw i t] with s hs
  ext i; simp [spinHypercubeWalk_apply, hs i]

end ContinuousWalk

/-! ### 2. Path value-change count, volatility, and tameness -/

section VolatilityDefs

/-- A tuple `t : Fin (r + 1) → ℝ≥0` witnesses `r` value alternations of `g` on `[a, b]`. -/
def IsPathAlternation {α : Type*} (g : ℝ≥0 → α) (a b : ℝ≥0) (r : ℕ)
    (t : Fin (r + 1) → ℝ≥0) : Prop :=
  a ≤ t 0 ∧ t (Fin.last r) ≤ b ∧ StrictMono t ∧ ∀ j : Fin r, g (t j.castSucc) ≠ g (t j.succ)

/-- Unfolding `IsPathAlternation`. -/
theorem isPathAlternation_def {α : Type*} (g : ℝ≥0 → α) (a b : ℝ≥0) (r : ℕ)
    (t : Fin (r + 1) → ℝ≥0) :
    IsPathAlternation g a b r t ↔
      a ≤ t 0 ∧ t (Fin.last r) ≤ b ∧ StrictMono t ∧ ∀ j : Fin r, g (t j.castSucc) ≠ g (t j.succ) :=
  Iff.rfl

/-- Maximum number of value alternations of `g` on `[a, b]` (defaulting to `0` if empty or
unbounded). -/
noncomputable def pathChangeCount {α : Type*} (g : ℝ≥0 → α) (a b : ℝ≥0) : ℕ :=
  sSup {r : ℕ | ∃ t, IsPathAlternation g a b r t}

/-- Unfolding `pathChangeCount`. -/
theorem pathChangeCount_def {α : Type*} (g : ℝ≥0 → α) (a b : ℝ≥0) :
    pathChangeCount g a b = sSup {r : ℕ | ∃ t, IsPathAlternation g a b r t} := (rfl)

/-- Number of value changes $C(f, w)$ of $t \mapsto f(X_t(w))$ on $[0, 1]$. -/
noncomputable def walkCrossingCount {ι α : Type*} (f : (ι → Spin) → α)
    (w : HypercubeWalkSample ι) : ℕ :=
  pathChangeCount (fun t ↦ f (spinHypercubeWalk w t)) 0 1

/-- Unfolding `walkCrossingCount`. -/
theorem walkCrossingCount_def {ι α : Type*} (f : (ι → Spin) → α)
    (w : HypercubeWalkSample ι) :
    walkCrossingCount f w = pathChangeCount (fun t ↦ f (spinHypercubeWalk w t)) 0 1 := (rfl)

/-- Asymptotic **volatility** of a sequence $f_n : \{-1, 1\}^{\iota_n} \to \alpha$:
$\lim_{n \to \infty} \mathbb{P}[C(f_n) \le m] = 0$ for every $m \in \mathbb{N}$. -/
def IsVolatileSeq {ι : ℕ → Type*} {α : Type*} (f : ∀ n, (ι n → Spin) → α) : Prop :=
  ∀ m : ℕ, Filter.Tendsto
    (fun n ↦ (hypercubeWalkMeasure (ι n)).real {w | walkCrossingCount (f n) w ≤ m})
    Filter.atTop (nhds 0)

/-- Unfolding `IsVolatileSeq`. -/
theorem isVolatileSeq_def {ι : ℕ → Type*} {α : Type*} (f : ∀ n, (ι n → Spin) → α) :
    IsVolatileSeq f = (∀ m : ℕ, Filter.Tendsto
      (fun n ↦ (hypercubeWalkMeasure (ι n)).real {w | walkCrossingCount (f n) w ≤ m})
      Filter.atTop (nhds 0)) := (rfl)

/-- Asymptotic **tameness** of a sequence $f_n : \{-1, 1\}^{\iota_n} \to \alpha$:
$(C(f_n))_{n \in \mathbb{N}}$ is tight, $\lim_{M \to \infty} \sup_n \mathbb{P}[C(f_n) > M] = 0$. -/
def IsTameSeq {ι : ℕ → Type*} {α : Type*} (f : ∀ n, (ι n → Spin) → α) : Prop :=
  Filter.Tendsto
    (fun M : ℕ ↦ ⨆ n : ℕ, (hypercubeWalkMeasure (ι n)).real {w | M < walkCrossingCount (f n) w})
    Filter.atTop (nhds 0)

/-- Unfolding `IsTameSeq`. -/
theorem isTameSeq_def {ι : ℕ → Type*} {α : Type*} (f : ∀ n, (ι n → Spin) → α) :
    IsTameSeq f = Filter.Tendsto
      (fun M : ℕ ↦ ⨆ n : ℕ, (hypercubeWalkMeasure (ι n)).real {w | M < walkCrossingCount (f n) w})
      Filter.atTop (nhds 0) := (rfl)

end VolatilityDefs

/-! ### 3. Structural properties, benchmarks, zero-crossing equivalence, and pivotality -/

section VolatilityProperties

private lemma zero_mem_pathAlternationSet {α : Type*} (g : ℝ≥0 → α) {a b : ℝ≥0} (hab : a ≤ b) :
    0 ∈ {r : ℕ | ∃ t, IsPathAlternation g a b r t} :=
  ⟨fun _ : Fin 1 ↦ a, le_rfl, hab, fun i j hij ↦ absurd (by omega : i = j) hij.ne,
    fun j ↦ Fin.elim0 j⟩

private lemma bddAbove_pathAlternationSet_of_monotone_clock {ι α : Type*} [Finite ι]
    (f : (ι → Spin) → α) (w : HypercubeWalkSample ι) {a b : ℝ≥0}
    (hmono : ∀ i : ι, MonotoneOn (edgeClockCount (w.2 i)) (Icc a b)) :
    BddAbove {r : ℕ | ∃ t, IsPathAlternation (fun s ↦ f (spinHypercubeWalk w s)) a b r t} := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨∑ i : ι, edgeClockCount (w.2 i) b, ?_⟩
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
      apply hadj j; dsimp only; congr 1; ext i; simp [spinHypercubeWalk_apply, hall i]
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

/-- On `[a, b]` with bounded alternation count, `pathChangeCount g a b = 0` iff `g` is constant. -/
theorem pathChangeCount_eq_zero_iff {α : Type*} (g : ℝ≥0 → α) {a b : ℝ≥0}
    (hab : a ≤ b) (hbdd : BddAbove {r : ℕ | ∃ t, IsPathAlternation g a b r t}) :
    pathChangeCount g a b = 0 ↔ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, g s = g t := by
  rw [pathChangeCount_def]
  refine ⟨fun h0 s hs t ht ↦ ?_, fun hconst ↦ ?_⟩
  · by_contra hne
    have hmem1 : 1 ∈ {r : ℕ | ∃ u, IsPathAlternation g a b r u} := by
      rcases lt_trichotomy s t with hst | rfl | hts
      · refine ⟨![s, t], hs.1, ht.2, ?_, fun j ↦ by fin_cases j; exact hne⟩
        intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
      · exact absurd rfl hne
      · refine ⟨![t, s], ht.1, hs.2, ?_, fun j ↦ by fin_cases j; exact fun h ↦ hne h.symm⟩
        intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    have hle := le_csSup hbdd hmem1; omega
  · refine le_antisymm (csSup_le ⟨0, zero_mem_pathAlternationSet g hab⟩ ?_) (Nat.zero_le _)
    rintro r ⟨t, ha, hb, hmono, hadj⟩
    by_cases hr0 : r = 0
    · exact hr0.le
    · let j0 : Fin r := ⟨0, Nat.pos_of_ne_zero hr0⟩
      have hj0 : t j0.castSucc ∈ Icc a b := ⟨ha, (hmono.monotone (Fin.zero_le _)).trans hb⟩
      have hj1 : t j0.succ ∈ Icc a b :=
        ⟨ha.trans (hmono.monotone (Fin.zero_le _)), (hmono.monotone (Fin.le_last _)).trans hb⟩
      exact absurd (hconst _ hj0 _ hj1) (hadj j0)

private lemma exists_pathAlternation_add_of_succ {α : Type*} (g : ℝ≥0 → α) {a b c : ℝ≥0}
    {r₁ k : ℕ} {t₁ : Fin (r₁ + 1) → ℝ≥0} {t₂ : Fin (k + 2) → ℝ≥0}
    (h₁ : IsPathAlternation g a b r₁ t₁) (h₂ : IsPathAlternation g b c (k + 1) t₂) :
    ∃ r, r₁ + (k + 1) ≤ r ∧ ∃ u, IsPathAlternation g a c r u := by
  rcases h₁ with ⟨ha₁, hb₁, hm₁, hd₁⟩; rcases h₂ with ⟨hb₂, hc₂, hm₂, hd₂⟩
  by_cases heq : g (t₁ (Fin.last r₁)) = g (t₂ 0)
  · let u : Fin ((r₁ + (k + 1)) + 1) → ℝ≥0 := fun idx ↦
      if h : idx.1 ≤ r₁ then t₁ ⟨idx.1, Nat.lt_succ_of_le h⟩ else t₂ ⟨idx.1 - r₁, by omega⟩
    refine ⟨r₁ + (k + 1), le_rfl, u, by simp [u, ha₁], ?_, ?_, ?_⟩
    · simp only [u, Fin.val_last, show ¬ (r₁ + (k + 1) ≤ r₁) by omega, ↓reduceDIte]
      have hidx : (⟨(r₁ + (k + 1)) - r₁, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) :=
        Fin.ext (by simp [Fin.val_last])
      rw [hidx]; exact hc₂
    · intro i j hij
      by_cases hi : i.1 ≤ r₁ <;> by_cases hj : j.1 ≤ r₁
      · simp only [u, hi, hj, ↓reduceDIte]; exact hm₁ (Fin.mk_lt_mk.mpr hij)
      · simp only [u, hi, hj, ↓reduceDIte]
        have hlt2 : t₂ 0 < t₂ ⟨j.1 - r₁, by omega⟩ :=
          hm₂ (Fin.mk_lt_mk.mpr (by dsimp; omega))
        exact (hm₁.monotone (Fin.le_last _)).trans_lt (hb₁.trans_lt (hb₂.trans_lt hlt2))
      · omega
      · simp only [u, hi, hj, ↓reduceDIte]; exact hm₂ (Fin.mk_lt_mk.mpr (by omega))
    · intro j
      have hjc_val : j.castSucc.1 = j.1 := rfl
      have hjs_val : j.succ.1 = j.1 + 1 := rfl
      by_cases hj1 : j.1 < r₁
      · have hjc : j.castSucc.1 ≤ r₁ := by omega
        have hjs : j.succ.1 ≤ r₁ := by omega
        simp only [u, hjc, hjs, ↓reduceDIte]; exact hd₁ ⟨j.1, hj1⟩
      · by_cases hj_eq : j.1 = r₁
        · have hjc : j.castSucc.1 ≤ r₁ := by omega
          have hjs : ¬ j.succ.1 ≤ r₁ := by omega
          have hlast : (⟨j.castSucc.1, Nat.lt_succ_of_le hjc⟩ : Fin (r₁ + 1)) = Fin.last r₁ :=
            Fin.ext (by simp [Fin.val_last, hj_eq])
          have hsucc1 : (⟨j.succ.1 - r₁, by omega⟩ : Fin (k + 2)) =
              (⟨0, by omega⟩ : Fin (k + 1)).succ := Fin.ext (by simp [hj_eq])
          simp only [u, hjc, hjs, ↓reduceDIte, hlast, hsucc1, heq]; exact hd₂ ⟨0, by omega⟩
        · have hjc : ¬ j.castSucc.1 ≤ r₁ := by omega
          have hjs : ¬ j.succ.1 ≤ r₁ := by omega
          simp only [u, hjc, hjs, ↓reduceDIte]
          have hstep : (⟨j.succ.1 - r₁, by omega⟩ : Fin (k + 2)) =
              (⟨j.castSucc.1 - r₁, by omega⟩ : Fin (k + 1)).succ :=
            Fin.ext (by simp; omega)
          rw [hstep]; exact hd₂ ⟨j.castSucc.1 - r₁, by omega⟩
  · have hlt_end : t₁ (Fin.last r₁) < t₂ 0 :=
      lt_of_le_of_ne (hb₁.trans hb₂) fun h ↦ heq (congrArg g h)
    let u : Fin ((r₁ + k + 2) + 1) → ℝ≥0 := fun idx ↦
      if h : idx.1 ≤ r₁ then t₁ ⟨idx.1, Nat.lt_succ_of_le h⟩ else t₂ ⟨idx.1 - (r₁ + 1), by omega⟩
    refine ⟨r₁ + k + 2, by omega, u, by simp [u, ha₁], ?_, ?_, ?_⟩
    · simp only [u, Fin.val_last, show ¬ (r₁ + k + 2 ≤ r₁) by omega, ↓reduceDIte]
      have hidx : (⟨(r₁ + k + 2) - (r₁ + 1), by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) :=
        Fin.ext (by simp [Fin.val_last]; omega)
      rw [hidx]; exact hc₂
    · intro i j hij
      by_cases hi : i.1 ≤ r₁ <;> by_cases hj : j.1 ≤ r₁
      · simp only [u, hi, hj, ↓reduceDIte]; exact hm₁ (Fin.mk_lt_mk.mpr hij)
      · simp only [u, hi, hj, ↓reduceDIte]
        exact (hm₁.monotone (Fin.le_last _)).trans_lt
          (hlt_end.trans_le (hm₂.monotone (Fin.zero_le _)))
      · omega
      · simp only [u, hi, hj, ↓reduceDIte]; exact hm₂ (Fin.mk_lt_mk.mpr (by omega))
    · intro j
      have hjc_val : j.castSucc.1 = j.1 := rfl
      have hjs_val : j.succ.1 = j.1 + 1 := rfl
      by_cases hj1 : j.1 < r₁
      · have hjc : j.castSucc.1 ≤ r₁ := by omega
        have hjs : j.succ.1 ≤ r₁ := by omega
        simp only [u, hjc, hjs, ↓reduceDIte]; exact hd₁ ⟨j.1, hj1⟩
      · by_cases hj_eq : j.1 = r₁
        · have hjc : j.castSucc.1 ≤ r₁ := by omega
          have hjs : ¬ j.succ.1 ≤ r₁ := by omega
          have hlast : (⟨j.castSucc.1, Nat.lt_succ_of_le hjc⟩ : Fin (r₁ + 1)) = Fin.last r₁ :=
            Fin.ext (by simp [Fin.val_last, hj_eq])
          have hzero : (⟨j.succ.1 - (r₁ + 1), by omega⟩ : Fin (k + 2)) = 0 :=
            Fin.ext (by simp [hj_eq])
          simp only [u, hjc, hjs, ↓reduceDIte, hlast, hzero]; exact heq
        · have hjc : ¬ j.castSucc.1 ≤ r₁ := by omega
          have hjs : ¬ j.succ.1 ≤ r₁ := by omega
          simp only [u, hjc, hjs, ↓reduceDIte]
          have hstep : (⟨j.succ.1 - (r₁ + 1), by omega⟩ : Fin (k + 2)) =
              (⟨j.castSucc.1 - (r₁ + 1), by omega⟩ : Fin (k + 1)).succ :=
            Fin.ext (by simp; omega)
          rw [hstep]; exact hd₂ ⟨j.castSucc.1 - (r₁ + 1), by omega⟩

/-- Superadditivity of `pathChangeCount` across adjacent intervals `[a, b]` and `[b, c]`. -/
theorem pathChangeCount_add_le {α : Type*} (g : ℝ≥0 → α) {a b c : ℝ≥0}
    (hab : a ≤ b) (hbc : b ≤ c)
    (hbdd : BddAbove {r : ℕ | ∃ t, IsPathAlternation g a c r t}) :
    pathChangeCount g a b + pathChangeCount g b c ≤ pathChangeCount g a c := by
  have hsub_ab : {r : ℕ | ∃ t, IsPathAlternation g a b r t} ⊆
      {r : ℕ | ∃ t, IsPathAlternation g a c r t} := by
    rintro r ⟨t, ha, hb, hm, hd⟩; exact ⟨t, ha, hb.trans hbc, hm, hd⟩
  have hsub_bc : {r : ℕ | ∃ t, IsPathAlternation g b c r t} ⊆
      {r : ℕ | ∃ t, IsPathAlternation g a c r t} := by
    rintro r ⟨t, hb, hc, hm, hd⟩; exact ⟨t, hab.trans hb, hc, hm, hd⟩
  obtain ⟨r₁, hr₁, t₁, ht₁⟩ : ∃ r₁, pathChangeCount g a b = r₁ ∧
      ∃ t₁, IsPathAlternation g a b r₁ t₁ :=
    ⟨_, rfl, Nat.sSup_mem ⟨0, zero_mem_pathAlternationSet g hab⟩ (hbdd.mono hsub_ab)⟩
  obtain ⟨r₂, hr₂, t₂, ht₂⟩ : ∃ r₂, pathChangeCount g b c = r₂ ∧
      ∃ t₂, IsPathAlternation g b c r₂ t₂ :=
    ⟨_, rfl, Nat.sSup_mem ⟨0, zero_mem_pathAlternationSet g hbc⟩ (hbdd.mono hsub_bc)⟩
  rw [hr₁, hr₂]
  cases r₂ with
  | zero => rw [add_zero]; exact le_csSup hbdd (hsub_ab ⟨t₁, ht₁⟩)
  | succ k =>
    obtain ⟨r, hle, u, hu⟩ := exists_pathAlternation_add_of_succ g ht₁ ht₂
    exact hle.trans (le_csSup hbdd ⟨u, hu⟩)

private noncomputable def rationalMeshPoint : Option ℚ → ℝ≥0
  | none => 1
  | some q => Real.toNNReal (max 0 (min 1 (q : ℝ)))

private lemma rationalMeshPoint_mem_Icc (x : Option ℚ) : rationalMeshPoint x ∈ Icc (0 : ℝ≥0) 1 := by
  cases x with
  | none => simp [rationalMeshPoint]
  | some q =>
    refine ⟨zero_le (a := _), ?_⟩
    rw [rationalMeshPoint, Real.toNNReal_le_iff_le_coe]
    exact max_le zero_le_one (min_le_left _ _)

private lemma exists_rationalMeshPoint_btwn {a b : ℝ≥0} (hab : a < b) (hb1 : b ≤ 1) :
    ∃ x : Option ℚ, a < rationalMeshPoint x ∧ rationalMeshPoint x < b := by
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hab)
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := (NNReal.coe_nonneg a).trans haq.le
  have hq1 : (q : ℝ) ≤ 1 := hqb.le.trans (NNReal.coe_le_coe.mpr hb1)
  refine ⟨some q, ?_, ?_⟩ <;>
    rw [rationalMeshPoint, max_eq_right (le_min zero_le_one hq0), min_eq_right hq1,
      ← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0] <;> assumption

private noncomputable def meshCrossingCount {ι α : Type*} (f : (ι → Spin) → α)
    (w : HypercubeWalkSample ι) : ℕ :=
  sSup {r : ℕ | ∃ x : Fin (r + 1) → Option ℚ,
    IsPathAlternation (fun t ↦ f (spinHypercubeWalk w t)) 0 1 r (rationalMeshPoint ∘ x)}

private def GoodClockEvent (ι : Type*) : Set (HypercubeWalkSample ι) :=
  {w | ∀ i : ι, w.2 i (Ioc 0 1) < ∞}

private lemma measurableSet_goodClockEvent (ι : Type*) [Finite ι] :
    MeasurableSet (GoodClockEvent ι) := by
  have heq : GoodClockEvent ι = ⋂ i : ι, ⋃ n : ℕ,
      {w : HypercubeWalkSample ι | w.2 i (Ioc 0 1) ≤ (n : ℝ≥0∞)} := by
    ext w; simp only [GoodClockEvent, mem_ofPred_eq, mem_iInter, mem_iUnion]
    refine forall_congr' fun i ↦
      ⟨fun hfin ↦ ?_, fun ⟨n, hle⟩ ↦ hle.trans_lt (ENNReal.natCast_lt_top n)⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (w.2 i (Ioc 0 1)).toReal
    exact ⟨n, by rw [← ENNReal.ofReal_toReal hfin.ne]; exact ENNReal.ofReal_le_natCast.mpr hn.le⟩
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iUnion fun n ↦
    measurableSet_Iic.preimage ((Measure.measurable_coe measurableSet_Ioc).comp
      ((measurable_pi_apply i).comp measurable_snd))

private lemma goodClockEvent_ae {ι : Type*} [Finite ι] :
    ∀ᵐ w ∂hypercubeWalkMeasure ι, w ∈ GoodClockEvent ι := by
  have : IsLocallyFiniteMeasure (((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume) :=
    TauCeti.nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  change ∀ᵐ w ∂hypercubeWalkMeasure ι, ∀ i : ι, w.2 i (Ioc 0 1) < ∞
  rw [ae_all_iff]; intro i
  have hm : Measurable (fun w : HypercubeWalkSample ι ↦ w.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hae := isPoissonRandomMeasure_rateOnePoissonMeasure.ae_lt_top
    (A := Ioc 0 1) measurableSet_Ioc measure_Ioc_lt_top
  rw [← map_eval_snd_hypercubeWalkMeasure i] at hae
  exact ae_of_ae_map hm.aemeasurable hae

private lemma monotoneOn_edgeClockCount_of_lt_top {η : EdgeClockSpace} (hfin : η (Ioc 0 1) < ∞) :
    MonotoneOn (edgeClockCount η) (Icc 0 1) := fun _ _ _ ht hst ↦
  Nat.floor_mono (ENNReal.toNNReal_mono
    (ne_top_of_le_ne_top hfin.ne (measure_mono (Ioc_subset_Ioc_right ht.2)))
    (measure_mono (Ioc_subset_Ioc_right hst)))

private lemma walkCrossingCount_eq_meshCrossingCount {ι α : Type*} [Finite ι]
    (f : (ι → Spin) → α) {w : HypercubeWalkSample ι} (hw : w ∈ GoodClockEvent ι) :
    walkCrossingCount f w = meshCrossingCount f w := by
  rw [walkCrossingCount_def, pathChangeCount_def, meshCrossingCount]
  congr 1; ext r
  refine ⟨?_, fun ⟨x, ha, hb, hm, hd⟩ ↦ ⟨rationalMeshPoint ∘ x, ha, hb, hm, hd⟩⟩
  rintro ⟨t, ha, hb, hmono, hadj⟩
  have hrc : ∀ u ∈ Ico (0 : ℝ≥0) 1,
      ∀ᶠ s in nhdsWithin u (Ici u), spinHypercubeWalk w s = spinHypercubeWalk w u := by
    intro u hu
    filter_upwards [Filter.eventually_all.mpr fun i : ι ↦
      rightCont_edgeClockCount_of_lt_top_bound (w.2 i) (hw i) hu.2] with s hs
    ext i; simp [spinHypercubeWalk_apply, hs i]
  have hchoose : ∀ j : Fin (r + 1), ∃ x : Option ℚ,
      t j ≤ rationalMeshPoint x ∧
      (∀ hlt : j.1 < r, rationalMeshPoint x < t ⟨j.1 + 1, Nat.add_lt_add_right hlt 1⟩) ∧
      spinHypercubeWalk w (rationalMeshPoint x) = spinHypercubeWalk w (t j) := by
    intro j
    by_cases hj1 : t j = 1
    · refine ⟨none, by simp [rationalMeshPoint, hj1],
        fun hlt ↦ ?_, by simp [rationalMeshPoint, hj1]⟩
      have hj_lt : j < ⟨j.1 + 1, Nat.add_lt_add_right hlt 1⟩ :=
        Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1)
      have hle1 : t ⟨j.1 + 1, Nat.add_lt_add_right hlt 1⟩ ≤ 1 :=
        (hmono.monotone (Fin.le_last _)).trans hb
      exact absurd ((hj1 ▸ hmono hj_lt).trans_le hle1) (lt_irrefl _)
    · have htj_lt1 : t j < 1 := lt_of_le_of_ne ((hmono.monotone (Fin.le_last j)).trans hb) hj1
      obtain ⟨δ, hδ_pos, hδ_mem⟩ := Metric.mem_nhdsWithin_iff.mp
        (hrc (t j) ⟨ha.trans (hmono.monotone (Fin.zero_le j)), htj_lt1⟩)
      let upper : ℝ≥0 := min (min (t j + Real.toNNReal (δ / 2)) 1)
        (if hlt : j.1 < r then t ⟨j.1 + 1, Nat.add_lt_add_right hlt 1⟩ else 1)
      have hhalf_pos : 0 < Real.toNNReal (δ / 2) := Real.toNNReal_pos.mpr (half_pos hδ_pos)
      have ht_lt_upper : t j < upper := by
        refine lt_min (lt_min (lt_add_of_pos_right _ hhalf_pos) htj_lt1) ?_
        split_ifs with hlt
        · exact hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))
        · exact htj_lt1
      obtain ⟨x, hx_gt, hx_lt⟩ :=
        exists_rationalMeshPoint_btwn ht_lt_upper ((min_le_left _ _).trans (min_le_right _ _))
      refine ⟨x, hx_gt.le, fun hlt ↦ hx_lt.trans_le ((min_le_right _ _).trans (by simp [hlt])), ?_⟩
      refine hδ_mem ⟨?_, hx_gt.le⟩
      rw [Metric.mem_ball, NNReal.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hx_gt.le))]
      have hlt_add : rationalMeshPoint x < t j + Real.toNNReal (δ / 2) :=
        hx_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hcoe := NNReal.coe_lt_coe.mpr hlt_add
      rw [NNReal.coe_add, Real.coe_toNNReal _ (half_pos hδ_pos).le] at hcoe
      linarith
  choose x hx_ge hx_lt hx_eq using hchoose
  refine ⟨x, (rationalMeshPoint_mem_Icc (x 0)).1, (rationalMeshPoint_mem_Icc (x (Fin.last r))).2,
    ?_, fun j ↦ by simp only [Function.comp_apply, hx_eq]; exact hadj j⟩
  exact Fin.strictMono_iff_lt_succ.mpr fun j ↦ (hx_lt j.castSucc j.2).trans_le (hx_ge j.succ)

/-- Over a finite coordinate set, `walkCrossingCount f` is `AEMeasurable` under
`hypercubeWalkMeasure ι`. -/
theorem aemeasurable_walkCrossingCount {ι α : Type*} [Finite ι] (f : (ι → Spin) → α) :
    AEMeasurable (walkCrossingCount f) (hypercubeWalkMeasure ι) := by
  classical
  let g : HypercubeWalkSample ι → ℕ :=
    fun w ↦ if w ∈ GoodClockEvent ι then meshCrossingCount f w else 0
  have hae_eq : walkCrossingCount f =ᵐ[hypercubeWalkMeasure ι] g := by
    filter_upwards [goodClockEvent_ae] with w hw
    simp [g, hw, walkCrossingCount_eq_meshCrossingCount f hw]
  have hm_g : Measurable g := by
    refine measurable_of_Iic fun m ↦ ?_
    have heq : g ⁻¹' Iic m = (GoodClockEvent ι)ᶜ ∪
        ((GoodClockEvent ι) ∩ ⋂ (r : {r : ℕ // m < r}) (x : Fin (r.1 + 1) → Option ℚ),
          {w : HypercubeWalkSample ι | ¬ IsPathAlternation
            (fun t ↦ f (spinHypercubeWalk w t)) 0 1 r.1 (rationalMeshPoint ∘ x)}) := by
      ext w
      by_cases hw : w ∈ GoodClockEvent ι
      · simp only [g, hw, ↓reduceIte, mem_preimage, mem_Iic, mem_union, mem_compl_iff,
          not_true_eq_false, false_or, mem_inter_iff, true_and, mem_iInter, mem_ofPred_eq,
          meshCrossingCount]
        have hbdd : BddAbove {k : ℕ | ∃ y : Fin (k + 1) → Option ℚ,
            IsPathAlternation (fun t ↦ f (spinHypercubeWalk w t)) 0 1 k
              (rationalMeshPoint ∘ y)} := by
          obtain ⟨B, hB⟩ := bddAbove_pathAlternationSet_of_monotone_clock f w
            (fun i ↦ monotoneOn_edgeClockCount_of_lt_top (hw i))
          exact ⟨B, fun k ⟨y, halt⟩ ↦ hB ⟨rationalMeshPoint ∘ y, halt⟩⟩
        refine ⟨fun hle r x halt ↦ not_lt_of_ge ((le_csSup hbdd ⟨x, halt⟩).trans hle) r.2,
          fun hno ↦ csSup_le ⟨0, ⟨fun _ ↦ some 0, (rationalMeshPoint_mem_Icc (some 0)).1,
            (rationalMeshPoint_mem_Icc (some 0)).2,
            fun i j hij ↦ absurd (by omega : i = j) hij.ne, fun j ↦ Fin.elim0 j⟩⟩ ?_⟩
        rintro k ⟨x, halt⟩; by_contra
        exact hno ⟨k, by omega⟩ x halt
      · simp [g, hw]
    rw [heq]
    refine (measurableSet_goodClockEvent ι).compl.union ((measurableSet_goodClockEvent ι).inter ?_)
    refine MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun x ↦ ?_
    suffices hpos : MeasurableSet {w : HypercubeWalkSample ι |
        IsPathAlternation (fun t ↦ f (spinHypercubeWalk w t)) 0 1 r.1 (rationalMeshPoint ∘ x)} from
      hpos.compl
    simp only [isPathAlternation_def, ofPred_and, Function.comp_apply]
    refine MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.inter (MeasurableSet.const _)
      (MeasurableSet.inter (MeasurableSet.const _) ?_))
    have hfin : {w : HypercubeWalkSample ι | ∀ j : Fin r.1,
        f (spinHypercubeWalk w (rationalMeshPoint (x j.castSucc))) ≠
          f (spinHypercubeWalk w (rationalMeshPoint (x j.succ)))} =
        ⋂ j : Fin r.1, {w | f (spinHypercubeWalk w (rationalMeshPoint (x j.castSucc))) ≠
          f (spinHypercubeWalk w (rationalMeshPoint (x j.succ)))} := by ext; simp
    rw [hfin]
    exact MeasurableSet.iInter fun j ↦
      ((measurable_hypercubeWalk _).prodMk (measurable_hypercubeWalk _))
        (MeasurableSet.of_discrete (s := {q : (ι → Spin) × (ι → Spin) | f q.1 ≠ f q.2}))
  exact hm_g.aemeasurable.congr hae_eq.symm

/-- Tame sequences are never volatile. -/
theorem isTameSeq_not_isVolatileSeq {ι : ℕ → Type*} {α : Type*}
    {f : ∀ n, (ι n → Spin) → α} (hf : IsTameSeq f) : ¬ IsVolatileSeq f := by
  intro hvol
  rw [isTameSeq_def] at hf
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hf) (1 / 2 : ℝ) (by norm_num)
  have hM0 := hM M le_rfl
  rw [Real.dist_eq, sub_zero] at hM0
  have hsup_lt : (⨆ n : ℕ, (hypercubeWalkMeasure (ι n)).real
      {w | M < walkCrossingCount (f n) w}) < 1 / 2 := (le_abs_self _).trans_lt hM0
  have hbdd : BddAbove (Set.range fun n : ℕ ↦
      (hypercubeWalkMeasure (ι n)).real {w | M < walkCrossingCount (f n) w}) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact measureReal_le_one⟩
  have hlow : ∀ n : ℕ, (1 / 2 : ℝ) ≤
      (hypercubeWalkMeasure (ι n)).real {w | walkCrossingCount (f n) w ≤ M} := by
    intro n
    have hgt_lt := (le_ciSup hbdd n).trans_lt hsup_lt
    have hcov : (univ : Set (HypercubeWalkSample (ι n))) ⊆
        {w | walkCrossingCount (f n) w ≤ M} ∪ {w | M < walkCrossingCount (f n) w} := by
      intro w _; simp only [mem_union, mem_ofPred_eq]; omega
    have huniv : (1 : ℝ) ≤ (hypercubeWalkMeasure (ι n)).real {w | walkCrossingCount (f n) w ≤ M} +
        (hypercubeWalkMeasure (ι n)).real {w | M < walkCrossingCount (f n) w} :=
      probReal_univ.symm.trans_le ((measureReal_mono hcov).trans (measureReal_union_le _ _))
    linarith
  have hbad := ge_of_tendsto' (hvol M) hlow
  norm_num at hbad

private lemma walkCrossingCount_const {ι α : Type*} (c : α) (w : HypercubeWalkSample ι) :
    walkCrossingCount (fun _ : ι → Spin ↦ c) w = 0 := by
  rw [walkCrossingCount_def]
  have hbdd : BddAbove {r : ℕ | ∃ t, IsPathAlternation (fun _ : ℝ≥0 ↦ c) 0 1 r t} :=
    ⟨0, fun r ⟨_, _, _, _, hadj⟩ ↦ by
      by_contra hr0; exact hadj ⟨0, Nat.pos_of_ne_zero (by omega)⟩ rfl⟩
  exact (pathChangeCount_eq_zero_iff (fun _ : ℝ≥0 ↦ c) zero_le_one hbdd).mpr fun _ _ _ _ ↦ rfl

/-- Constant sequences are tame. -/
theorem isTameSeq_const {ι : ℕ → Type*} {α : Type*} (c : ℕ → α) :
    IsTameSeq (fun n (_ : ι n → Spin) ↦ c n) := by
  rw [isTameSeq_def]; simp [walkCrossingCount_const]

/-- Constant sequences are not volatile. -/
theorem not_isVolatileSeq_const {ι : ℕ → Type*} {α : Type*} (c : ℕ → α) :
    ¬ IsVolatileSeq (fun n (_ : ι n → Spin) ↦ c n) :=
  isTameSeq_not_isVolatileSeq (isTameSeq_const c)

private lemma walkCrossingCount_spinDictator_le {ι : Type*} (i₀ : ι) (w : HypercubeWalkSample ι)
    (hmono : Monotone (edgeClockCount (w.2 i₀))) :
    walkCrossingCount (spinDictator i₀) w ≤ edgeClockCount (w.2 i₀) 1 := by
  rw [walkCrossingCount_def, pathChangeCount_def]
  refine csSup_le ⟨0, zero_mem_pathAlternationSet _ zero_le_one⟩ ?_
  rintro r ⟨t, _, hb, ht_mono, hadj⟩
  have hstep : ∀ j : Fin r,
      edgeClockCount (w.2 i₀) (t j.castSucc) + 1 ≤ edgeClockCount (w.2 i₀) (t j.succ) := by
    intro j
    have hne : edgeClockCount (w.2 i₀) (t j.castSucc) ≠ edgeClockCount (w.2 i₀) (t j.succ) := by
      intro heq; apply hadj j; simp [spinDictator_apply, spinHypercubeWalk_apply, heq]
    exact Nat.succ_le_of_lt
      (lt_of_le_of_ne (hmono (ht_mono (Fin.castSucc_lt_succ (i := j))).le) hne)
  have htele : ∀ k : ℕ, (hk : k ≤ r) →
      edgeClockCount (w.2 i₀) (t 0) + k ≤
        edgeClockCount (w.2 i₀) (t ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < r := Nat.lt_of_succ_le hk
      calc edgeClockCount (w.2 i₀) (t 0) + (k + 1)
          = (edgeClockCount (w.2 i₀) (t 0) + k) + 1 := by omega
        _ ≤ edgeClockCount (w.2 i₀) (t ⟨k, Nat.lt_succ_of_le hk'.le⟩) + 1 :=
            Nat.add_le_add_right (ih hk'.le) 1
        _ ≤ edgeClockCount (w.2 i₀) (t ⟨k + 1, Nat.lt_succ_of_le hk⟩) := hstep ⟨k, hk'⟩
  exact (Nat.le_add_left r _).trans ((htele r le_rfl).trans (hmono hb))

/-- Dictatorships are tame. -/
theorem isTameSeq_spinDictator {ι : ℕ → Type*} (i₀ : ∀ n, ι n) :
    IsTameSeq (fun n ↦ spinDictator (i₀ n)) := by
  rw [isTameSeq_def]
  have hbound : ∀ (M n : ℕ),
      (hypercubeWalkMeasure (ι n)).real {w | M < walkCrossingCount (spinDictator (i₀ n)) w} ≤
        (poissonMeasure 1).real (Ioi M) := by
    intro M n
    have hm : Measurable (fun w : HypercubeWalkSample (ι n) ↦ w.2 (i₀ n)) :=
      (measurable_pi_apply (i₀ n)).comp measurable_snd
    have hmap := map_eval_snd_hypercubeWalkMeasure (ι := ι n) (i₀ n)
    have hnull : (hypercubeWalkMeasure (ι n)).real
        {w | ¬ Monotone (edgeClockCount (w.2 (i₀ n)))} = 0 := by
      rw [measureReal_eq_zero_iff]
      have hae := ae_monotone_edgeClockCount; rw [← hmap] at hae
      exact ae_iff.mp (ae_of_ae_map hm.aemeasurable hae)
    have hsub : {w : HypercubeWalkSample (ι n) | M < walkCrossingCount (spinDictator (i₀ n)) w} ⊆
        {w | ¬ Monotone (edgeClockCount (w.2 (i₀ n)))} ∪
          {w | M < edgeClockCount (w.2 (i₀ n)) 1} := by
      intro w hw; simp only [mem_union, mem_ofPred_eq]
      by_cases hmono : Monotone (edgeClockCount (w.2 (i₀ n)))
      · exact Or.inr (lt_of_lt_of_le hw (walkCrossingCount_spinDictator_le (i₀ n) w hmono))
      · exact Or.inl hmono
    have hlaw : (hypercubeWalkMeasure (ι n)).real {w | M < edgeClockCount (w.2 (i₀ n)) 1} =
        (poissonMeasure 1).real (Ioi M) := by
      have h1 : {w : HypercubeWalkSample (ι n) | M < edgeClockCount (w.2 (i₀ n)) 1} =
          (fun w : HypercubeWalkSample (ι n) ↦ w.2 (i₀ n)) ⁻¹'
            ((fun η : EdgeClockSpace ↦ edgeClockCount η 1) ⁻¹' Ioi M) := rfl
      rw [h1, ← map_measureReal_apply hm (measurableSet_Ioi.preimage (measurable_edgeClockCount 1)),
        hmap, ← (hasLaw_edgeClockCount 1).map_eq,
        map_measureReal_apply (measurable_edgeClockCount 1) measurableSet_Ioi]
    calc (hypercubeWalkMeasure (ι n)).real {w | M < walkCrossingCount (spinDictator (i₀ n)) w}
        ≤ (hypercubeWalkMeasure (ι n)).real
            ({w | ¬ Monotone (edgeClockCount (w.2 (i₀ n)))} ∪
              {w | M < edgeClockCount (w.2 (i₀ n)) 1}) := measureReal_mono hsub
      _ ≤ (hypercubeWalkMeasure (ι n)).real {w | ¬ Monotone (edgeClockCount (w.2 (i₀ n)))} +
            (hypercubeWalkMeasure (ι n)).real {w | M < edgeClockCount (w.2 (i₀ n)) 1} :=
          measureReal_union_le _ _
      _ = (poissonMeasure 1).real (Ioi M) := by rw [hnull, zero_add, hlaw]
  have htend_pois : Tendsto (fun M : ℕ ↦ (poissonMeasure 1).real (Ioi M)) atTop (nhds 0) := by
    have hinter : (⋂ M : ℕ, (Ioi M : Set ℕ)) = ∅ := by
      ext k; simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall]
      exact ⟨k, not_lt_of_ge le_rfl⟩
    have ht := tendsto_measure_iInter_atTop (μ := poissonMeasure 1)
      (fun _ ↦ measurableSet_Ioi.nullMeasurableSet) (fun _ _ hij ↦ Ioi_subset_Ioi hij)
      ⟨0, measure_ne_top (poissonMeasure 1) _⟩
    rw [hinter, measure_empty] at ht
    simpa [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_pois
    (fun _ ↦ Real.iSup_nonneg fun _ ↦ measureReal_nonneg) fun M ↦ ciSup_le fun n ↦ hbound M n

/-- Dictatorships are not volatile. -/
theorem not_isVolatileSeq_spinDictator {ι : ℕ → Type*} (i₀ : ∀ n, ι n) :
    ¬ IsVolatileSeq (fun n ↦ spinDictator (i₀ n)) :=
  isTameSeq_not_isVolatileSeq (isTameSeq_spinDictator i₀)

/-- Any volatile sequence over finite coordinate sets requires the number of coordinates to diverge
to infinity. -/
theorem tendsto_card_of_isVolatileSeq {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {α : Type*}
    {f : ∀ n, (ι n → Spin) → α} (hf : IsVolatileSeq f) :
    Filter.Tendsto (fun n ↦ Fintype.card (ι n)) Filter.atTop Filter.atTop := by
  rw [tendsto_atTop_atTop]; intro B; by_contra hnot; push Not at hnot
  have hfreq : ∃ᶠ n in atTop, Fintype.card (ι n) ≤ B :=
    Filter.frequently_atTop.mpr fun N ↦ let ⟨n, hnN, hnB⟩ := hnot N; ⟨n, hnN, hnB.le⟩
  have hlow : ∀ n : ℕ, (Real.exp (-1)) ^ Fintype.card (ι n) ≤
      (hypercubeWalkMeasure (ι n)).real {w | walkCrossingCount (f n) w ≤ 0} := by
    intro n
    have hsub : {w : HypercubeWalkSample (ι n) | ∀ i : ι n, (w.2 i) (Ioc 0 1) = 0} ⊆
        {w | walkCrossingCount (f n) w ≤ 0} := by
      intro w hw
      have hwalk : ∀ t ∈ Icc (0 : ℝ≥0) 1, spinHypercubeWalk w t = w.1 := by
        intro t ht; ext i
        have hzero : (w.2 i) (Ioc 0 t) = 0 := le_antisymm
          ((measure_mono (Ioc_subset_Ioc_right ht.2)).trans (hw i).le) (zero_le (a := _))
        simp [spinHypercubeWalk_apply, edgeClockCount_def, hzero]
      have hconst : walkCrossingCount (f n) w = 0 := by
        rw [walkCrossingCount_def]
        have hbdd : BddAbove {r : ℕ | ∃ t,
            IsPathAlternation (fun s ↦ f n (spinHypercubeWalk w s)) 0 1 r t} := by
          refine ⟨0, fun r ⟨t, ha, hb, hmono, hadj⟩ ↦ ?_⟩
          by_contra hr0; let j0 : Fin r := ⟨0, Nat.pos_of_ne_zero (by omega)⟩
          have hs0 : t j0.castSucc ∈ Icc (0 : ℝ≥0) 1 :=
            ⟨ha, (hmono.monotone (Fin.zero_le _)).trans hb⟩
          have hs1 : t j0.succ ∈ Icc (0 : ℝ≥0) 1 :=
            ⟨ha.trans (hmono.monotone (Fin.zero_le _)), (hmono.monotone (Fin.le_last _)).trans hb⟩
          exact hadj j0 (by dsimp only; rw [hwalk _ hs0, hwalk _ hs1])
        exact (pathChangeCount_eq_zero_iff _ zero_le_one hbdd).mpr
          fun s hs t ht ↦ by rw [hwalk s hs, hwalk t ht]
      simp [hconst]
    have hprob : (hypercubeWalkMeasure (ι n)).real
        {w : HypercubeWalkSample (ι n) | ∀ i : ι n, (w.2 i) (Ioc 0 1) = 0} =
        (Real.exp (-1)) ^ Fintype.card (ι n) := by
      have hpre : {w : HypercubeWalkSample (ι n) | ∀ i : ι n, (w.2 i) (Ioc 0 1) = 0} =
          Prod.snd ⁻¹' (Set.univ.pi fun _ : ι n ↦
            (fun η : EdgeClockSpace ↦ η (Ioc 0 1)) ⁻¹' {0}) := by ext w; simp
      rw [hpre, hypercubeWalkMeasure_def, ← map_measureReal_apply measurable_snd
        (MeasurableSet.univ_pi fun _ ↦
          (Measure.measurable_coe measurableSet_Ioc) (measurableSet_singleton 0)),
        Measure.map_snd_prod, measure_univ, one_smul, Measure.infinitePi_eq_pi,
        measureReal_def, Measure.pi_pi]
      have : IsLocallyFiniteMeasure (((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume) :=
        TauCeti.nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
      have heach : ∀ _ : ι n,
          rateOnePoissonMeasure ((fun η : EdgeClockSpace ↦ η (Ioc 0 1)) ⁻¹' {0}) =
            ENNReal.ofReal (Real.exp (-1)) := by
        intro _
        have hae : (fun η : EdgeClockSpace ↦ η (Ioc 0 1)) =ᵐ[rateOnePoissonMeasure]
            (fun η : EdgeClockSpace ↦ (edgeClockCount η 1 : ℝ≥0∞)) := by
          filter_upwards [isPoissonRandomMeasure_rateOnePoissonMeasure.ae_natCast_natFloor_eq
            (A := Ioc 0 1) measurableSet_Ioc measure_Ioc_lt_top] with η hη
          exact hη.symm
        have hmeas_eq : rateOnePoissonMeasure ((fun η : EdgeClockSpace ↦ η (Ioc 0 1)) ⁻¹' {0}) =
            rateOnePoissonMeasure ((fun η : EdgeClockSpace ↦ edgeClockCount η 1) ⁻¹' {0}) := by
          refine measure_congr ?_
          filter_upwards [hae] with η hη
          simp [hη]
        rw [hmeas_eq, ← Measure.map_apply (measurable_edgeClockCount 1) (measurableSet_singleton 0),
          (hasLaw_edgeClockCount 1).map_eq, ← ofReal_measureReal,
          TauCeti.Probability.poissonMeasure_real_singleton_zero]
        simp
      have hprod_eq : (∏ _ : ι n,
          rateOnePoissonMeasure ((fun η : EdgeClockSpace ↦ η (Ioc 0 1)) ⁻¹' {0})) =
          ∏ i : ι n, ENNReal.ofReal (Real.exp (-1)) :=
        Finset.prod_congr rfl fun i _ ↦ heach i
      rw [hprod_eq, Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    exact hprob ▸ measureReal_mono hsub
  have heps_pos : 0 < (Real.exp (-1)) ^ B := pow_pos (Real.exp_pos _) B
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hf 0)) ((Real.exp (-1)) ^ B / 2) (half_pos heps_pos)
  obtain ⟨n, hnN, hnB⟩ := Filter.frequently_atTop.mp hfreq N
  have h1 := hN n hnN; rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h1
  have h2 := pow_le_pow_of_le_one (Real.exp_nonneg _)
    (Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)) hnB
  linarith [hlow n, h2]

end VolatilityProperties

end PaperLib.ProbabilityTheory
