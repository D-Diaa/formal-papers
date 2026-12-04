module

public import PaperLib.Probability.Renewal.CramerLundberg
public import PaperLib.Probability.Renewal.IntegratedTail.Basic

import PaperLib.Probability.Renewal.IntegratedTail.Laplace
import PaperLib.Probability.Renewal.PollaczekKhinchine.Volterra
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Pollaczek–Khinchine Ruin Formulas and Exponential Ruin Separation

This module lifts the step-space defective Volterra renewal analysis of
`PaperLib.Probability.Renewal.PollaczekKhinchine.Volterra` to general Cramér–Lundberg risk
processes, establishing the Pollaczek–Khinchine ruin series and compound-geometric representations,
strict-versus-weak ruin agreement for positive initial reserves, closed-form exponential ruin, and
the canonical product-space strict-versus-weak separation at zero initial reserve:

1. **Pollaczek–Khinchine ruin formulas**: defective Volterra renewal equation for
   `1 - strictRuinProb P u c N U`, zero-reserve ruin identity
   `strictRuinProb P 0 c N U = claimLoadRatio lam μU c`, both Pollaczek–Khinchine series formulas
   via `PaperLib.MeasureTheory.Measure.iteratedVolterraCum` and
   `MeasureTheory.Measure.convolutionPower`, and the compound-geometric representation
   `P'.real {ω' | u < ∑ i ∈ Finset.range (M ω'), U_star i ω'}`.
2. **Strict-versus-weak agreement and canonical exponential ruin**:
   `weakRuinProb P u c N U = strictRuinProb P u c N U` for `0 < u` under net profit, closed-form
   exponential ruin `strictRuinProb P u c N U = ρ * Real.exp (-(1 - ρ) * β * u)` when
   `μU = expMeasure β`, and the concrete realization on `Measure.infinitePi` of
   `(expMeasure lam).prod (expMeasure β)` witnessing `strictRuinHorizonProb ≤ strictRuinProb =
   lam / (β * c) < 1 = weakRuinHorizonProb = weakRuinProb` at `u = 0`.

## Main declarations

* `ProbabilityTheory.one_sub_strictRuinProb_eq_volterra`,
  `ProbabilityTheory.strictRuinProb_zero_eq_claimLoadRatio`,
  `ProbabilityTheory.one_sub_strictRuinProb_eq_tsum_iteratedVolterraCum`,
  `ProbabilityTheory.strictRuinProb_eq_tsum_convolutionPower_Ioi`,
  `ProbabilityTheory.strictRuinProb_eq_compoundGeometric`: defective Volterra equation and
  Pollaczek–Khinchine ruin formulas.
* `ProbabilityTheory.weakRuinProb_eq_strictRuinProb_of_pos`,
  `ProbabilityTheory.claimLoadRatio_expMeasure`,
  `ProbabilityTheory.strictRuinProb_expMeasure`,
  `ProbabilityTheory.strictRuinProb_zero_canonicalExpProduct`,
  `ProbabilityTheory.weakRuinHorizonProb_zero_canonicalExpProduct`,
  `ProbabilityTheory.weakRuinProb_zero_canonicalExpProduct`,
  `ProbabilityTheory.canonicalExpProduct_zero_ruin`: positive-reserve weak/strict agreement,
  exponential ruin formula, and canonical product-space strict-versus-weak separation at `u = 0`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

open PaperLib.MeasureTheory.Measure

/-! ### Pollaczek–Khinchine theorems for Cramér–Lundberg risk processes -/

section CramerLundbergTheorems

private lemma summable_pow_mul_of_bounds {ρ : ℝ} {a : ℕ → ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (ha0 : ∀ n, 0 ≤ a n) (ha1 : ∀ n, a n ≤ 1) :
    Summable fun n : ℕ ↦ ρ ^ n * a n :=
  Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (pow_nonneg hρ₀ n) (ha0 n))
    (fun n ↦ mul_le_of_le_one_right (pow_nonneg hρ₀ n) (ha1 n))
    (summable_geometric_of_lt_one hρ₀ hρ₁)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ} {lam c : ℝ} {μU : Measure ℝ}
  (hlam : 0 < lam) (hT_meas : ∀ k, Measurable (T_arr k)) (h0 : ∀ ω, T_arr 0 ω = 0)
  (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
  (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
  (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
  (hU_meas : ∀ i, Measurable (U i)) (hU_indep : iIndepFun U P) (hU_law : ∀ i, HasLaw (U i) μU P)
  (h_indep : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ U i ω) P)
  (h_supp : μU (Set.Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μU)
  (h_pos : 0 < ∫ x, x ∂μU) (hc : 0 < c)

include hlam hT_meas h0 hΔ_indep hΔ_law hN hU_meas hU_indep hU_law h_indep h_supp h_int h_pos hc

/-- **Defective Volterra renewal equation**: on a probability space `(Ω, P)` carrying measurable
arrival epochs `T_arr` starting at `0` with mutually independent `expMeasure lam` (`0 < lam`)
increments `ΔT k = T_arr (k + 1) - T_arr k`, counting process `N t ω = sSup {k | T_arr k ω ≤ t}`,
and mutually independent measurable claims `U` of common law `μU` (`μU (Set.Iio 0) = 0`,
`Integrable (|·|) μU`, `0 < ∫ x, x ∂μU`) independent of `ΔT`, for `0 < c` and `0 ≤ u`,
`1 - strictRuinProb P u c N U = (1 - strictRuinProb P 0 c N U) +
  claimLoadRatio lam μU c * ∫ s in Set.Ioc 0 u,
    (1 - strictRuinProb P (u - s) c N U) * integratedTailDensity μU s`. -/
theorem one_sub_strictRuinProb_eq_volterra {u : ℝ} (hu : 0 ≤ u) :
    1 - strictRuinProb P u c N U =
      (1 - strictRuinProb P 0 c N U) +
        claimLoadRatio lam μU c * ∫ s in Set.Ioc 0 u,
          (1 - strictRuinProb P (u - s) c N U) * integratedTailDensity μU s := by
  let _ : IsProbabilityMeasure μU := (hU_law 0).isProbabilityMeasure_iff.mp inferInstance
  simp_rw [one_sub_strictRuinProb_eq_ruinStepSurv _ hlam hT_meas h0 hΔ_indep hΔ_law hN
    hU_meas hU_indep hU_law h_indep hc.le]
  exact ruinStepSurv_eq_volterra h_supp h_int h_pos hlam hc hu

/-- **Zero-reserve strict ruin formula**: under the Cramér–Lundberg model with net profit
`claimLoadRatio lam μU c < 1`, `strictRuinProb P 0 c N U = claimLoadRatio lam μU c`. -/
theorem strictRuinProb_zero_eq_claimLoadRatio (h_net : claimLoadRatio lam μU c < 1) :
    strictRuinProb P 0 c N U = claimLoadRatio lam μU c := by
  let _ : IsProbabilityMeasure μU := (hU_law 0).isProbabilityMeasure_iff.mp inferInstance
  linarith [one_sub_strictRuinProb_eq_ruinStepSurv 0 hlam hT_meas h0 hΔ_indep hΔ_law hN
    hU_meas hU_indep hU_law h_indep hc.le,
    ruinStepSurv_zero_eq_one_sub_load h_supp h_int h_pos hlam hc h_net]

/-- **Pollaczek–Khinchine survival series**: under `claimLoadRatio lam μU c < 1`, for every
`0 ≤ u`, `1 - strictRuinProb P u c N U = (1 - ρ) * ∑' n : ℕ, ρ ^ n * iteratedVolterraCum μU n u`
where `ρ = claimLoadRatio lam μU c`. -/
theorem one_sub_strictRuinProb_eq_tsum_iteratedVolterraCum
    (h_net : claimLoadRatio lam μU c < 1) {u : ℝ} (hu : 0 ≤ u) :
    1 - strictRuinProb P u c N U =
      (1 - claimLoadRatio lam μU c) *
        ∑' n : ℕ, claimLoadRatio lam μU c ^ n * iteratedVolterraCum μU n u := by
  let _ : IsProbabilityMeasure μU := (hU_law 0).isProbabilityMeasure_iff.mp inferInstance
  rw [one_sub_strictRuinProb_eq_ruinStepSurv u hlam hT_meas h0 hΔ_indep hΔ_law hN
      hU_meas hU_indep hU_law h_indep hc.le,
    ruinStepSurv_eq_mul_tsum_iteratedVolterraCum h_supp h_int h_pos hlam hc h_net hu,
    ruinStepSurv_zero_eq_one_sub_load h_supp h_int h_pos hlam hc h_net]

/-- **Pollaczek–Khinchine ruin series**: under `claimLoadRatio lam μU c < 1`, for every `0 ≤ u`,
`strictRuinProb P u c N U = (1 - ρ) *
  ∑' n : ℕ, ρ ^ (n + 1) * ((integratedTailMeasure μU).convolutionPower (n + 1)).real (Set.Ioi u)`
where `ρ = claimLoadRatio lam μU c`. -/
theorem strictRuinProb_eq_tsum_convolutionPower_Ioi
    (h_net : claimLoadRatio lam μU c < 1) {u : ℝ} (hu : 0 ≤ u) :
    strictRuinProb P u c N U =
      (1 - claimLoadRatio lam μU c) * ∑' n : ℕ,
        claimLoadRatio lam μU c ^ (n + 1) *
          ((integratedTailMeasure μU).convolutionPower (n + 1)).real (Set.Ioi u) := by
  let _ : IsProbabilityMeasure μU := (hU_law 0).isProbabilityMeasure_iff.mp inferInstance
  let _ : IsProbabilityMeasure (integratedTailMeasure μU) :=
    isProbabilityMeasure_integratedTailMeasure h_supp h_int h_pos
  set ρ := claimLoadRatio lam μU c
  have hρ₀ : 0 ≤ ρ := claimLoadRatio_nonneg hlam.le hc.le h_supp
  have h_surv := one_sub_strictRuinProb_eq_tsum_iteratedVolterraCum hlam hT_meas h0 hΔ_indep hΔ_law
    hN hU_meas hU_indep hU_law h_indep h_supp h_int h_pos hc h_net hu
  have h_sum_ioi := summable_pow_mul_of_bounds (a := fun n ↦
    ((integratedTailMeasure μU).convolutionPower n).real (Set.Ioi u))
    hρ₀ h_net (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one)
  have h_add_tsum : (∑' n : ℕ, ρ ^ n *
        ((integratedTailMeasure μU).convolutionPower n).real (Set.Iic u)) +
      (∑' n : ℕ, ρ ^ n * ((integratedTailMeasure μU).convolutionPower n).real (Set.Ioi u)) =
      (1 - ρ)⁻¹ := by
    rw [← (summable_pow_mul_of_bounds hρ₀ h_net (fun _ ↦ measureReal_nonneg)
        (fun _ ↦ measureReal_le_one)).tsum_add h_sum_ioi, ← tsum_geometric_of_lt_one hρ₀ h_net]
    exact tsum_congr fun n ↦ by
      rw [← mul_add, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, add_sub_cancel,
        mul_one]
  have h_shift := h_sum_ioi.tsum_eq_zero_add
  rw [show ((integratedTailMeasure μU).convolutionPower 0).real (Set.Ioi u) = 0 by
    simp [Measure.convolutionPower_zero, measureReal_def, Measure.dirac_apply', hu],
    mul_zero, zero_add] at h_shift
  simp_rw [μU.iteratedVolterraCum_eq_convolutionPower_real_Iic h_supp h_int h_pos _ hu] at h_surv
  linarith [congrArg ((1 - ρ) * ·) h_add_tsum,
    mul_inv_cancel₀ (sub_ne_zero.mpr h_net.ne'), h_surv, congrArg ((1 - ρ) * ·) h_shift]

/-- **Pollaczek–Khinchine compound-geometric representation**: under `claimLoadRatio lam μU c < 1`,
for any probability space `(Ω', P')` carrying measurable `M : Ω' → ℕ` with geometric probabilities
`P'.real {ω' | M ω' = n} = (1 - ρ) * ρ ^ n` (`ρ = claimLoadRatio lam μU c`) and measurable i.i.d.
variables `U_star` of law `integratedTailMeasure μU` with `M` independent of
`∑ i ∈ Finset.range n, U_star i` for each `n : ℕ`, for every `0 ≤ u`,
`strictRuinProb P u c N U = P'.real {ω' | u < ∑ i ∈ Finset.range (M ω'), U_star i ω'}`. -/
theorem strictRuinProb_eq_compoundGeometric {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {M : Ω' → ℕ} {U_star : ℕ → Ω' → ℝ} {u : ℝ}
    (h_net : claimLoadRatio lam μU c < 1) (hM_meas : Measurable M)
    (hM_pmf : ∀ n : ℕ, P'.real {ω' | M ω' = n} =
      (1 - claimLoadRatio lam μU c) * claimLoadRatio lam μU c ^ n)
    (hUs_meas : ∀ i, Measurable (U_star i)) (hUs_indep : iIndepFun U_star P')
    (hUs_law : ∀ i, HasLaw (U_star i) (integratedTailMeasure μU) P')
    (hM_indep : ∀ n : ℕ, IndepFun M (fun ω' ↦ ∑ i ∈ Finset.range n, U_star i ω') P')
    (hu : 0 ≤ u) :
    strictRuinProb P u c N U = P'.real {ω' | u < ∑ i ∈ Finset.range (M ω'), U_star i ω'} := by
  let _ : IsProbabilityMeasure μU := (hU_law 0).isProbabilityMeasure_iff.mp inferInstance
  let _ : IsProbabilityMeasure (integratedTailMeasure μU) :=
    isProbabilityMeasure_integratedTailMeasure h_supp h_int h_pos
  set ρ := claimLoadRatio lam μU c
  have hρ₀ : 0 ≤ ρ := claimLoadRatio_nonneg hlam.le hc.le h_supp
  let E : ℕ → Set Ω' := fun n ↦
    M ⁻¹' {n} ∩ (fun ω' ↦ ∑ i ∈ Finset.range n, U_star i ω') ⁻¹' Set.Ioi u
  have h_disj : Pairwise (Disjoint on E) := fun _ _ hmn ↦
    disjoint_left.mpr fun _ h1 h2 ↦ hmn (h1.1.symm.trans h2.1)
  have h_mset : ∀ n, MeasurableSet (E n) := fun n ↦ (hM_meas (measurableSet_singleton n)).inter
    (measurableSet_Ioi.preimage (Finset.measurable_sum (Finset.range n) fun i _ ↦ hUs_meas i))
  rw [strictRuinProb_eq_tsum_convolutionPower_Ioi hlam hT_meas h0 hΔ_indep hΔ_law hN
      hU_meas hU_indep hU_law h_indep h_supp h_int h_pos hc h_net hu,
    show {ω' | u < ∑ i ∈ Finset.range (M ω'), U_star i ω'} = ⋃ n : ℕ, E n by
      ext ω'; simp only [E, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage,
        mem_singleton_iff, mem_Ioi]
      exact ⟨fun h ↦ ⟨M ω', rfl, h⟩, fun ⟨n, hn, h⟩ ↦ hn ▸ h⟩,
    measureReal_def, measure_iUnion h_disj h_mset,
    ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top P' _]
  simp_rw [show ∀ n : ℕ, (P' (E n)).toReal = (1 - ρ) * (ρ ^ n *
      ((integratedTailMeasure μU).convolutionPower n).real (Set.Ioi u)) from fun n ↦ by
    rw [(hM_indep n).measure_inter_preimage_eq_mul {n} (Set.Ioi u)
        (measurableSet_singleton n) measurableSet_Ioi,
      ENNReal.toReal_mul, ← measureReal_def, show M ⁻¹' {n} = {ω' | M ω' = n} from rfl, hM_pmf n,
      ← Measure.map_apply (Finset.measurable_sum (Finset.range n) fun i _ ↦ hUs_meas i)
        measurableSet_Ioi, (by simpa only [Finset.sum_fn, Finset.card_range] using
          hUs_indep.hasLaw_finset_sum_convolutionPower hUs_law (Finset.range n) :
          HasLaw _ ((integratedTailMeasure μU).convolutionPower n) P').map_eq,
      ← measureReal_def, mul_assoc]]
  rw [tsum_mul_left, (summable_pow_mul_of_bounds hρ₀ h_net (fun _ ↦ measureReal_nonneg)
    (fun _ ↦ measureReal_le_one)).tsum_eq_zero_add,
    show ((integratedTailMeasure μU).convolutionPower 0).real (Set.Ioi u) = 0 by
      simp [Measure.convolutionPower_zero, measureReal_def, Measure.dirac_apply', hu],
    mul_zero, zero_add]

/-- **Strict-versus-weak ruin agreement for positive initial reserve**: under
`claimLoadRatio lam μU c < 1`, for every `0 < u`,
`weakRuinProb P u c N U = strictRuinProb P u c N U`. -/
theorem weakRuinProb_eq_strictRuinProb_of_pos
    (h_net : claimLoadRatio lam μU c < 1) {u : ℝ} (hu : 0 < u) :
    weakRuinProb P u c N U = strictRuinProb P u c N U := by
  let _ : IsProbabilityMeasure μU := (hU_law 0).isProbabilityMeasure_iff.mp inferInstance
  let _ : IsProbabilityMeasure (integratedTailMeasure μU) :=
    isProbabilityMeasure_integratedTailMeasure h_supp h_int h_pos
  let u_seq : ℕ → ℝ := fun k ↦ u - u / ((k : ℝ) + 2)
  have hu_seq_nn : ∀ k, 0 ≤ u_seq k := fun k ↦ sub_nonneg.mpr <|
    div_le_self hu.le (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) ≤ (k : ℝ) + 2)
  have hu_seq_lt : ∀ k, u_seq k < u := fun k ↦
    sub_lt_self u (div_pos hu (by positivity : (0 : ℝ) < (k : ℝ) + 2))
  have hu_seq_mono : Monotone u_seq := fun a b hab ↦ sub_le_sub_left
    (div_le_div_of_nonneg_left hu.le (by positivity)
      (by linarith [Nat.cast_le (α := ℝ).mpr hab] : (a : ℝ) + 2 ≤ (b : ℝ) + 2)) u
  have h_small : ∀ {δ : ℝ}, 0 < δ → ∃ k : ℕ, u / ((k : ℝ) + 2) < δ := fun {δ} hδ ↦
    ⟨⌈u / δ⌉₊, (div_lt_comm₀ hδ (by positivity)).mp
      ((Nat.le_ceil _).trans_lt (by linarith : (⌈u / δ⌉₊ : ℝ) < (⌈u / δ⌉₊ : ℝ) + 2))⟩
  obtain ⟨hΦ_meas, hΦ_map⟩ := map_pairSeq_eq_ruinStepMeasure hlam hT_meas hΔ_indep hΔ_law
    hU_meas hU_indep hU_law h_indep
  let Φ : Ω → ℕ → ℝ × ℝ := fun ω k ↦ (T_arr (k + 1) ω - T_arr k ω, U k ω)
  have h_weak_ae : weakRuinEvent u c N U =ᵐ[P]
      ⋂ k : ℕ, (Φ ⁻¹' ruinStepSurvSet c (u_seq k))ᶜ := by
    filter_upwards [ae_arrival_ruinStepWalk_eq (U := U) u c hlam h0 hΔ_indep hΔ_law hN,
      ae_of_ae_map hΦ_meas.aemeasurable
        (hΦ_map.symm ▸ ae_tendsto_ruinStepWalk_atBot h_int hlam hc h_net)] with
      ω ⟨h_strict, h_unb, hR_arr⟩ h_bot
    simp only [mem_weakRuinEvent_iff, mem_iInter, mem_compl_iff, mem_preimage,
      mem_ruinStepSurvSet_iff, not_forall, not_le]
    constructor
    · rintro ⟨t, ht, hle⟩ k
      obtain ⟨K, hK⟩ := (tendsto_atTop.mp h_unb (t + 1)).exists_forall_of_atTop
      obtain ⟨n, _, h_arr_le⟩ := exists_arrival_le_riskReserve (fun s ↦ hN s ω) (h0 ω) hc.le ht
        (Or.inl ⟨K, fun m (hm : T_arr m ω ≤ t) ↦ by by_contra! hgt; linarith [hK m hgt.le]⟩)
      exact ⟨n, by linarith [hR_arr n, hu_seq_lt k]⟩
    · intro h_all
      obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atBot.mp h_bot 0
      let S_fin := (Finset.range (N₀ + 1)).image (ruinStepWalk c (Φ ω))
      obtain ⟨n_max, _, hn_max_eq⟩ := Finset.mem_image.mp (Finset.max'_mem S_fin (by simp [S_fin]))
      have h_ge_u : u ≤ ruinStepWalk c (Φ ω) n_max := by
        by_contra! h_lt_u
        obtain ⟨k₀, h_div_lt⟩ := h_small (sub_pos.mpr h_lt_u)
        obtain ⟨n, hn_gt⟩ := h_all k₀
        have hn_le_N₀ : n ≤ N₀ := by
          by_contra! hgt
          have hdiv : u / ((k₀ : ℝ) + 2) ≤ u / 2 := div_le_div_of_nonneg_left hu.le two_pos
            (by linarith [Nat.cast_nonneg (α := ℝ) k₀])
          dsimp only [u_seq] at hn_gt; linarith [hN₀ n hgt.le]
        dsimp only [u_seq] at hn_gt
        linarith [show ruinStepWalk c (Φ ω) n ≤ ruinStepWalk c (Φ ω) n_max from
          hn_max_eq.symm ▸ Finset.le_max' S_fin _
            (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩)]
      exact ⟨T_arr n_max ω, h0 ω ▸ h_strict.monotone (Nat.zero_le _), by linarith [hR_arr n_max]⟩
  refine tendsto_nhds_unique (l := atTop) (f := fun k : ℕ ↦ strictRuinProb P (u_seq k) c N U) ?_ ?_
  · simp_rw [show ∀ k : ℕ,
        strictRuinProb P (u_seq k) c N U = P.real ((Φ ⁻¹' ruinStepSurvSet c (u_seq k))ᶜ) from
      fun k ↦ by
        have h1 := one_sub_strictRuinProb_eq_ruinStepSurv (u_seq k) hlam hT_meas h0 hΔ_indep
          hΔ_law hN hU_meas hU_indep hU_law h_indep hc.le
        rw [ruinStepSurv_apply, ← hΦ_map, measureReal_def,
          Measure.map_apply hΦ_meas (measurableSet_ruinStepSurvSet c (u_seq k)),
          ← measureReal_def] at h1
        linarith [probReal_compl_eq_one_sub (μ := P)
          ((measurableSet_ruinStepSurvSet c (u_seq k)).preimage hΦ_meas)]]
    rw [weakRuinProb_apply, measureReal_def, measure_congr h_weak_ae]
    exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp (tendsto_measure_iInter_atTop
      (fun k ↦ (((measurableSet_ruinStepSurvSet c (u_seq k)).preimage
        hΦ_meas).compl).nullMeasurableSet)
      (fun _ _ hab _ hω h_in ↦ hω <| mem_ruinStepSurvSet_iff.mpr fun n ↦
        (mem_ruinStepSurvSet_iff.mp h_in n).trans (hu_seq_mono hab)) ⟨0, measure_ne_top P _⟩)
  · set ρ := claimLoadRatio lam μU c
    have hρ₀ : 0 ≤ ρ := claimLoadRatio_nonneg hlam.le hc.le h_supp
    simp_rw [fun k ↦ strictRuinProb_eq_tsum_convolutionPower_Ioi hlam hT_meas h0 hΔ_indep hΔ_law
      hN hU_meas hU_indep hU_law h_indep h_supp h_int h_pos hc h_net (hu_seq_nn k)]
    rw [strictRuinProb_eq_tsum_convolutionPower_Ioi hlam hT_meas h0 hΔ_indep hΔ_law
      hN hU_meas hU_indep hU_law h_indep h_supp h_int h_pos hc h_net hu.le]
    refine Tendsto.const_mul _ (tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one hρ₀ h_net).comp_injective Nat.succ_injective)
      (fun n ↦ ?_) (Eventually.of_forall fun _ n ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hρ₀ (n + 1)) measureReal_nonneg)]
        exact mul_le_of_le_one_right (pow_nonneg hρ₀ (n + 1)) measureReal_le_one))
    let ν := (integratedTailMeasure μU).convolutionPower (n + 1)
    have h_enn := tendsto_measure_iInter_atTop (μ := ν)
      (fun _ ↦ measurableSet_Ioi.nullMeasurableSet)
      (fun _ _ hab ↦ Set.Ioi_subset_Ioi (hu_seq_mono hab)) ⟨0, measure_ne_top ν _⟩
    rw [show (⋂ k : ℕ, Set.Ioi (u_seq k)) = Set.Ici u by
        ext x; simp only [mem_iInter, mem_Ioi, mem_Ici]
        refine ⟨fun hx ↦ ?_, fun hxu k ↦ (hu_seq_lt k).trans_le hxu⟩
        by_contra! hlt
        obtain ⟨k₁, h_div_lt⟩ := h_small (sub_pos.mpr hlt)
        have hk₁ := hx k₁; dsimp only [u_seq] at hk₁; linarith,
      measure_congr (Ioi_ae_eq_Ici (μ := ν)).symm] at h_enn
    exact ((ENNReal.tendsto_toReal (measure_ne_top ν _)).comp h_enn).const_mul (ρ ^ (n + 1))

end CramerLundbergTheorems

/-! ### Exponential ruin and canonical product separation -/

section ExponentialRuin

/-- For exponential claim law `expMeasure β` (`0 < β`), `claimLoadRatio lam (expMeasure β) c`
equals `lam / (β * c)`. -/
theorem claimLoadRatio_expMeasure (lam : ℝ) {β : ℝ} (hβ : 0 < β) (c : ℝ) :
    claimLoadRatio lam (expMeasure β) c = lam / (β * c) := by
  rw [claimLoadRatio_apply, TauCeti.Probability.integral_id_expMeasure hβ, ← div_eq_mul_inv,
    div_div]

/-- **Closed-form exponential ruin**: when `μU = expMeasure β` (`0 < lam`, `0 < β`, `0 < c`,
`lam < β * c`), for every `0 ≤ u`,
`strictRuinProb P u c N U = claimLoadRatio lam (expMeasure β) c *
  Real.exp (-(1 - claimLoadRatio lam (expMeasure β) c) * β * u)`. -/
theorem strictRuinProb_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ}
    {lam β c u : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (hT_meas : ∀ k, Measurable (T_arr k)) (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hU_meas : ∀ i, Measurable (U i)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ i, HasLaw (U i) (expMeasure β) P)
    (h_indep : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ U i ω) P)
    (hc : 0 < c) (h_net : lam < β * c) (hu : 0 ≤ u) :
    strictRuinProb P u c N U =
      claimLoadRatio lam (expMeasure β) c *
        Real.exp (-(1 - claimLoadRatio lam (expMeasure β) c) * β * u) := by
  let _ : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  have h_pos : 0 < ∫ x, x ∂expMeasure β := by
    rw [TauCeti.Probability.integral_id_expMeasure hβ]; positivity
  have h_int : Integrable (fun x : ℝ ↦ |x|) (expMeasure β) := by
    simpa [Real.norm_eq_abs] using (Integrable.of_integral_ne_zero h_pos.ne').norm
  have h_supp : expMeasure β (Set.Iio 0) = 0 :=
    measure_mono_null (fun x (hx : x < 0) ↦ not_lt.mpr hx.le)
      (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure β))
  set ρ := claimLoadRatio lam (expMeasure β) c
  have hρ_eq : ρ = lam / (β * c) := claimLoadRatio_expMeasure lam hβ c
  have hρpos : 0 < ρ := by rw [hρ_eq]; positivity
  have h_load : ρ < 1 := by rw [hρ_eq, div_lt_one (mul_pos hβ hc)]; exact h_net
  have hρ₀ : 0 ≤ ρ := claimLoadRatio_nonneg hlam.le hc.le h_supp
  let f_exp : ℝ → ℝ := fun v ↦ 1 - ρ * Real.exp (-(1 - ρ) * β * v)
  have hf_b : ∀ v ≥ 0, |f_exp v| ≤ 1 := fun v hv ↦ by
    have h1 : 0 ≤ (1 - ρ) * (β * v) := mul_nonneg (sub_nonneg.mpr h_load.le) (mul_nonneg hβ.le hv)
    have h2 : ρ * Real.exp (-(1 - ρ) * β * v) ≤ 1 :=
      (mul_le_of_le_one_right hρ₀ (Real.exp_le_one_iff.mpr (by linarith))).trans h_load.le
    dsimp only [f_exp]; rw [abs_of_nonneg (by linarith)]
    linarith [show 0 ≤ ρ * Real.exp (-(1 - ρ) * β * v) by positivity]
  have hf_vol : ∀ v ≥ 0, f_exp v =
      (1 - ρ) + ρ * ∫ s in Set.Ioc 0 v, f_exp (v - s) * integratedTailDensity (expMeasure β) s :=
    fun v hv ↦ by
      have h_congr : EqOn (fun s ↦ f_exp (v - s) * integratedTailDensity (expMeasure β) s)
          (fun s ↦ β * Real.exp (-β * s) -
            (ρ * β * Real.exp (-(1 - ρ) * β * v)) * Real.exp (-ρ * β * s)) (Set.Ioc 0 v) :=
        fun s hs ↦ by
          dsimp only [f_exp]; rw [integratedTailDensity_expMeasure_of_pos hβ hs.1]
          have hexp_split : Real.exp (-(1 - ρ) * β * (v - s)) * Real.exp (-β * s) =
              Real.exp (-(1 - ρ) * β * v) * Real.exp (-ρ * β * s) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          linear_combination -(ρ * β) * hexp_split
      rw [setIntegral_congr_fun measurableSet_Ioc h_congr, ← intervalIntegral.integral_of_le hv,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 v)
          (Continuous.intervalIntegrable (by fun_prop) 0 v),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        TauCeti.integral_exp_mul (neg_ne_zero.mpr hβ.ne'),
        TauCeti.integral_exp_mul (mul_ne_zero (neg_ne_zero.mpr hρpos.ne') hβ.ne')]
      have hexp_sum : Real.exp (-((1 - ρ) * β * v)) * Real.exp (-(ρ * β * v)) =
          Real.exp (-(β * v)) := by rw [← Real.exp_add]; congr 1; ring
      simp only [mul_zero, Real.exp_zero]
      dsimp only [f_exp]; field_simp [hρpos.ne', hβ.ne']; linear_combination -ρ * hexp_sum
  have h_eq := volterra_contraction_unique hρ₀ h_load (B := 1)
    (measurable_integratedTailDensity (expMeasure β))
    (integratedTailDensity_nonneg (expMeasure β))
    (integrable_integratedTailDensity h_int)
    (integral_integratedTailDensity h_supp h_int h_pos).le
    (monotone_ruinStepSurv lam (expMeasure β) hlam c).measurable (by dsimp only [f_exp]; fun_prop)
    (fun v _ ↦ (abs_of_nonneg (ruinStepSurv_bounds hlam (expMeasure β) c v).1).trans_le
      (ruinStepSurv_bounds hlam (expMeasure β) c v).2)
    hf_b (fun v hv ↦ by
      linarith [ruinStepSurv_zero_eq_one_sub_load h_supp h_int h_pos hlam hc h_load,
        ruinStepSurv_eq_volterra h_supp h_int h_pos hlam hc hv])
    hf_vol u hu
  dsimp only [f_exp] at h_eq
  linarith [one_sub_strictRuinProb_eq_ruinStepSurv u hlam hT_meas h0 hΔ_indep hΔ_law
    hN hU_meas hU_indep hU_law h_indep hc.le]

private lemma canonical_exp_props {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) :
    let P_exp := Measure.infinitePi fun _ : ℕ ↦ (expMeasure lam).prod (expMeasure β)
    let T_exp : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, (ω i).1
    let U_exp : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun i ω ↦ (ω i).2
    (∀ k, Measurable (T_exp k)) ∧
    (∀ ω, T_exp 0 ω = 0) ∧
    iIndepFun (fun k ω ↦ T_exp (k + 1) ω - T_exp k ω) P_exp ∧
    (∀ k, HasLaw (fun ω ↦ T_exp (k + 1) ω - T_exp k ω) (expMeasure lam) P_exp) ∧
    (∀ i, Measurable (U_exp i)) ∧
    iIndepFun U_exp P_exp ∧
    (∀ i, HasLaw (U_exp i) (expMeasure β) P_exp) ∧
    IndepFun (fun ω k ↦ T_exp (k + 1) ω - T_exp k ω) (fun ω i ↦ U_exp i ω) P_exp := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  have h_step : ∀ k (ω : ℕ → ℝ × ℝ),
      (∑ i ∈ Finset.range (k + 1), (ω i).1) - ∑ i ∈ Finset.range k, (ω i).1 = (ω k).1 :=
    fun k ω ↦ by rw [Finset.sum_range_succ, add_sub_cancel_left]
  refine ⟨fun k ↦ Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).fst,
    fun _ ↦ Finset.sum_range_zero _,
    ?_, fun k ↦ by
      simp_rw [h_step]
      exact (measurePreserving_fst.comp (measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ (expMeasure lam).prod (expMeasure β)) k)).hasLaw,
    fun i ↦ (measurable_pi_apply i).snd,
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ (expMeasure lam).prod (expMeasure β))
      (X := fun _ p ↦ p.2) fun _ ↦ measurable_snd,
    fun i ↦ (measurePreserving_snd.comp (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ (expMeasure lam).prod (expMeasure β)) i)).hasLaw,
    ?_⟩
  · simp_rw [h_step]
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ (expMeasure lam).prod (expMeasure β))
      (X := fun _ p ↦ p.1) fun _ ↦ measurable_fst
  · simp_rw [h_step]
    rw [indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).fst).aemeasurable
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).snd).aemeasurable,
      Measure.infinitePi_map_pi _ (f := fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst),
      Measure.infinitePi_map_pi _ (f := fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)]
    simp only [measurePreserving_fst.map_eq, measurePreserving_snd.map_eq]
    exact infinitePi_prod_map_arrowProdEquivProdArrow _ _

private lemma ae_count_zero_canonicalExpProduct {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (expMeasure lam).prod (expMeasure β)),
      arrivalEpochCount (fun k w ↦ ∑ i ∈ Finset.range k, (w i).1) 0 ω = 0 := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  obtain ⟨_, h0, hΔ_indep, hΔ_law, _, _, _, _⟩ := canonical_exp_props hlam hβ
  filter_upwards [ae_tendsto_arrival_atTop_of_exp
    (T_arr := fun k w ↦ ∑ i ∈ Finset.range k, (w i).1) hlam h0 hΔ_indep hΔ_law] with ω ⟨hpos, _⟩
  have h_strict : StrictMono (fun k ↦ ∑ i ∈ Finset.range k, (ω i).1) :=
    strictMono_nat_of_lt_succ fun k ↦ by
      have hk := hpos k; simp only [Finset.sum_range_succ, add_sub_cancel_left] at hk ⊢; linarith
  rw [arrivalEpochCount_apply, show {k : ℕ | (∑ i ∈ Finset.range k, (ω i).1) ≤ 0} = {0} by
    ext k; simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun hk ↦ ?_, fun hk ↦ by simp [hk]⟩
    by_contra hk0; linarith [show 0 < ∑ i ∈ Finset.range k, (ω i).1 by
      simpa using h_strict (Nat.pos_of_ne_zero hk0)], csSup_singleton]

/-- On the canonical exponential product space
`Measure.infinitePi (fun _ : ℕ ↦ (expMeasure lam).prod (expMeasure β))` (`0 < lam`, `0 < β`,
`0 < c`, `lam < β * c`), the zero-reserve ultimate strict ruin probability equals
`lam / (β * c)`. -/
theorem strictRuinProb_zero_canonicalExpProduct {lam β c : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (hc : 0 < c) (h_net : lam < β * c) :
    strictRuinProb (Measure.infinitePi fun _ : ℕ ↦ (expMeasure lam).prod (expMeasure β)) 0 c
      (arrivalEpochCount fun k ω ↦ ∑ i ∈ Finset.range k, (ω i).1)
      (fun i ω ↦ (ω i).2) = lam / (β * c) := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  obtain ⟨hT_meas, h0, hΔ_indep, hΔ_law, hU_meas, hU_indep, hU_law, h_indep⟩ :=
    canonical_exp_props hlam hβ
  simpa only [mul_zero, Real.exp_zero, mul_one, claimLoadRatio_expMeasure lam hβ c] using
    strictRuinProb_expMeasure (u := 0)
      (N := arrivalEpochCount fun k ω ↦ ∑ i ∈ Finset.range k, (ω i).1)
      hlam hβ hT_meas h0 hΔ_indep hΔ_law
      (fun t ω ↦ arrivalEpochCount_apply _ t ω) hU_meas hU_indep hU_law h_indep hc h_net le_rfl

/-- On the canonical exponential product space (`0 < lam`, `0 < β`), for every `0 ≤ T`, the
zero-reserve finite-horizon weak ruin probability equals `1`. -/
theorem weakRuinHorizonProb_zero_canonicalExpProduct {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (c : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    weakRuinHorizonProb (Measure.infinitePi fun _ : ℕ ↦ (expMeasure lam).prod (expMeasure β)) 0 c
      (arrivalEpochCount fun k ω ↦ ∑ i ∈ Finset.range k, (ω i).1)
      (fun i ω ↦ (ω i).2) T = 1 := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  exact weakRuinHorizonProb_zero_eq_one hT (ae_count_zero_canonicalExpProduct hlam hβ)

/-- On the canonical exponential product space (`0 < lam`, `0 < β`), the zero-reserve ultimate weak
ruin probability equals `1`. -/
theorem weakRuinProb_zero_canonicalExpProduct {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) (c : ℝ) :
    weakRuinProb (Measure.infinitePi fun _ : ℕ ↦ (expMeasure lam).prod (expMeasure β)) 0 c
      (arrivalEpochCount fun k ω ↦ ∑ i ∈ Finset.range k, (ω i).1)
      (fun i ω ↦ (ω i).2) = 1 := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  exact weakRuinProb_zero_eq_one (ae_count_zero_canonicalExpProduct hlam hβ)

/-- **Canonical exponential product separation at zero initial reserve**: on
`P_exp = Measure.infinitePi (fun _ : ℕ ↦ (expMeasure lam).prod (expMeasure β))` with `0 < lam`,
`0 < β`, `0 < c`, `lam < β * c`, and `0 ≤ T`, one has
`ψ_strict(0, T) ≤ ψ(0) = lam / (β * c) < 1 = ψ_weak(0, T) = ψ_weak(0)`. -/
theorem canonicalExpProduct_zero_ruin {lam β c T : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (hc : 0 < c) (h_net : lam < β * c) (hT : 0 ≤ T) :
    let P_exp := Measure.infinitePi fun _ : ℕ ↦ (expMeasure lam).prod (expMeasure β)
    let N_exp := arrivalEpochCount fun k (ω : ℕ → ℝ × ℝ) ↦ ∑ i ∈ Finset.range k, (ω i).1
    let U_exp : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun i ω ↦ (ω i).2
    strictRuinHorizonProb P_exp 0 c N_exp U_exp T ≤ strictRuinProb P_exp 0 c N_exp U_exp ∧
      strictRuinProb P_exp 0 c N_exp U_exp = lam / (β * c) ∧
      lam / (β * c) < 1 ∧
      weakRuinHorizonProb P_exp 0 c N_exp U_exp T = 1 ∧
      weakRuinProb P_exp 0 c N_exp U_exp = 1 := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  exact ⟨strictRuinHorizonProb_le_strictRuinProb _ 0 c _ _ T,
    strictRuinProb_zero_canonicalExpProduct hlam hβ hc h_net,
    (div_lt_one (mul_pos hβ hc)).mpr h_net,
    weakRuinHorizonProb_zero_canonicalExpProduct hlam hβ c hT,
    weakRuinProb_zero_canonicalExpProduct hlam hβ c⟩

end ExponentialRuin

end ProbabilityTheory

end
