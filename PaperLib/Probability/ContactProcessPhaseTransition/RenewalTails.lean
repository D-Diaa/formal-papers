module

public import PaperLib.Probability.ContactProcessPhaseTransition.RenewalSteps

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Exponential Moment Recursion, Almost-Sure Termination, and Renewal Tails

This module under standard Lean axioms establishes the quantitative tail estimates for the Kuczek
first-renewal step
constructed in `RenewalSteps`:

1. **One-step trial factorization**: showing that conditional on `(trialTime j, trialPos j) =
   (s, y)`, the duration until the next trial failure follows the unshifted extinction-duration law
   `extDurEvent`.
2. **MGF recursion**: using finite-cluster exponential decay from `ClusterDecay` to find `β > 0`
   with `ρ = ∑' d, exp (β * d) * P (extDurEvent d) < 1`, and proving in `ℝ≥0∞` that the
   `j`-th trial-time exponential moment equals `exp β * ρ ^ j`.
3. **Almost-sure termination & exponential tails**: deducing `∀ᵐ ω ∂P, trialDone rate ω`, an
   exponential tail for `firstRenewTime` under `contactGraphicalMeasure ℤ`, and a joint
   exponential tail for `max (firstRenewTime, firstRenewExcursion)` under the conditional survival
   measure `(contactGraphicalMeasure ℤ)[|globalSurvivalEvent intLineGraph rate {0}]`.

## Main declarations

* `ProbabilityTheory.ae_trialDone_of_supercritical`,
* `ProbabilityTheory.exists_exp_tail_firstRenewTime_of_supercritical`,
* `ProbabilityTheory.exists_exp_tail_max_firstRenew_of_supercritical`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Measure SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

section ExponentialTails

private theorem measure_trialStrictAt_inter_next_eq {rate : ℝ} (hrate : 0 < rate)
    (j s d : ℕ) (y : ℤ) :
    (contactGraphicalMeasure ℤ)
        (trialStrictAt rate j s y ∩ {ω | 1 ≤ d ∧ trialTime rate (j + 1) ω = s + d}) =
      (contactGraphicalMeasure ℤ) (trialStrictAt rate j s y) *
        (contactGraphicalMeasure ℤ) (extDurEvent rate d) := by
  let P := contactGraphicalMeasure ℤ
  by_cases hd : 1 ≤ d
  · have hae_eq :
        (trialStrictAt rate j s y ∩ {ω | 1 ≤ d ∧ trialTime rate (j + 1) ω = s + d} :
          Set (ContactGraphicalSample ℤ)) =ᵐ[P]
        (truncateSample rate (s : ℝ≥0) ⁻¹' trialStrictAt rate j s y) ∩
          (spaceTimeShift rate s y ⁻¹' extDurEvent rate d) := by
      filter_upwards [ae_mem_goodGraphicalSet (V := ℤ),
        ae_noMarkAt_canonicalHarrisEnv (V := ℤ) rate (Nat.cast_nonneg s)] with ω hgood hno
      change (ω ∈ trialStrictAt rate j s y ∧ (1 ≤ d ∧ trialTime rate (j + 1) ω = s + d)) ↔
        (truncateSample rate (s : ℝ≥0) ω ∈ trialStrictAt rate j s y ∧
          spaceTimeShift rate s y ω ∈ extDurEvent rate d)
      rw [mem_trialStrictAt_truncateSample_iff hrate le_rfl y hgood]
      refine and_congr_right fun hstrict ↦ ?_
      have htj : trialTime rate j ω = s := hstrict.2.1
      have hpj : trialPos rate j ω = y := hstrict.2.2
      have hsd : s < s + d := by omega
      have hsh_iff : spaceTimeShift rate s y ω ∈ extDurEvent rate d ↔
          (∀ m : ℕ, s < m → m < s + d → ∃ v : ℤ,
            (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate (s : ℝ) y (m : ℝ) v) ∧
          (∀ v : ℤ, ¬ (canonicalHarrisEnv rate ω).HasOpenPath
            intLineGraph rate (s : ℝ) y ((s + d : ℕ) : ℝ) v) := by
        simp only [mem_extDurEvent_iff, hd, true_and]
        constructor
        · rintro ⟨hmin, hfail⟩
          refine ⟨fun m hsm hmsd ↦ ?_, fun v hp ↦ ?_⟩
          · obtain ⟨v, hp⟩ := hmin (m - s) (by omega) (by omega)
            rw [hasOpenPath_spaceTimeShift_iff hrate hgood hno le_rfl] at hp
            have hms : (s : ℝ) + ((m - s : ℕ) : ℝ) = (m : ℝ) := by
              exact_mod_cast Nat.add_sub_of_le hsm.le
            rw [add_zero, zero_add, hms] at hp
            exact ⟨v + y, hp⟩
          · refine hfail (v - y) ?_
            rw [hasOpenPath_spaceTimeShift_iff hrate hgood hno le_rfl]
            simpa [add_zero, zero_add, sub_add_cancel, Nat.cast_add] using hp
        · rintro ⟨hmin, hfail⟩
          refine ⟨fun m hm0 hmd ↦ ?_, fun v hp ↦ ?_⟩
          · obtain ⟨v, hp⟩ := hmin (s + m) (by omega) (by omega)
            refine ⟨v - y, ?_⟩
            rw [hasOpenPath_spaceTimeShift_iff hrate hgood hno le_rfl]
            simpa [add_zero, zero_add, sub_add_cancel, Nat.cast_add] using hp
          · rw [hasOpenPath_spaceTimeShift_iff hrate hgood hno le_rfl] at hp
            exact hfail (v + y) (by simpa [add_zero, zero_add, Nat.cast_add] using hp)
      rw [hsh_iff]
      simp only [hd, true_and]
      constructor
      · intro hnext
        have hmem : ω ∈ trialStrictAt rate (j + 1) (s + d)
            (halfLineRightEdge rate 0 ((s + d : ℕ) : ℝ) 0 ω) := by
          refine ⟨(trialStrict_succ_iff rate j ω).mpr ⟨hstrict.1, ?_⟩, hnext, ?_⟩
          · exact (trialTime_lt_succ_iff rate j ω).mp (by omega)
          · rw [trialPos_def, hnext]
        obtain ⟨s', _, y', hstrict', hmin, hfail, _⟩ :=
          (mem_trialStrictAt_succ_iff rate j (s + d) _ ω).mp hmem
        have hs' : s' = s := hstrict'.2.1.symm.trans htj
        have hy' : y' = y := hstrict'.2.2.symm.trans hpj
        subst hs'; subst hy'
        exact ⟨hmin, hfail⟩
      · rintro ⟨hmin, hfail⟩
        have hmem : ω ∈ trialStrictAt rate (j + 1) (s + d)
            (halfLineRightEdge rate 0 ((s + d : ℕ) : ℝ) 0 ω) :=
          (mem_trialStrictAt_succ_iff rate j (s + d) _ ω).mpr
            ⟨s, hsd, y, hstrict, hmin, hfail, rfl⟩
        exact hmem.2.1
    rw [measure_congr hae_eq,
      (indepFun_truncateSample_spaceTimeShift rate s y).measure_inter_preimage_eq_mul _ _
        (measurableSet_trialStrictAt rate j s y) (measurableSet_extDurEvent rate d),
      (measurePreserving_spaceTimeShift rate s y).measure_preimage
        (measurableSet_extDurEvent rate d).nullMeasurableSet]
    congr 1
    refine measure_congr ?_
    filter_upwards [ae_mem_goodGraphicalSet (V := ℤ)] with ω hgood
    exact mem_trialStrictAt_truncateSample_iff hrate le_rfl y hgood
  · have h1 : trialStrictAt rate j s y ∩
        {ω | 1 ≤ d ∧ trialTime rate (j + 1) ω = s + d} = ∅ := by
      ext ω; simp [hd]
    have h2 : extDurEvent rate d = ∅ := by
      ext η; simp [mem_extDurEvent_iff, hd]
    rw [h1, h2, measure_empty, mul_zero]

private theorem exists_mgf_rate_lt_one {rate : ℝ}
    (hrate : contactCritRate intLineGraph 0 < ENNReal.ofReal rate) :
    ∃ β : ℝ, 0 < β ∧
      (∑' d : ℕ, ENNReal.ofReal (Real.exp (β * (d : ℝ))) *
        (contactGraphicalMeasure ℤ) (extDurEvent rate d)) < 1 := by
  let P := contactGraphicalMeasure ℤ
  have hθ_pos : 0 < P.real (globalSurvivalEvent intLineGraph rate {0}) :=
    pos_globalSurvival_of_contactCritRate_intLineGraph_lt hrate
  let θ : ℝ := P.real (globalSurvivalEvent intLineGraph rate {0})
  obtain ⟨c_fin, hc_fin_pos, hdecay⟩ := exists_finite_cluster_exp_decay_proof hrate
  have hp_le : ∀ d : ℕ, 2 ≤ d → P.real (extDurEvent rate d) ≤
      Real.exp (-c_fin * ((d - 1 : ℕ) : ℝ)) := fun d hd ↦ by
    have hsub : extDurEvent rate d ⊆
        {ω | ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0}
          ((d - 1 : ℕ) : ℝ)).Nonempty ∧
          ω ∉ globalSurvivalEvent intLineGraph rate {0}} := by
      intro η hη
      obtain ⟨v, hp⟩ := hη.2.1 (d - 1) (by omega) (by omega)
      refine ⟨⟨v, 0, Set.mem_singleton 0, hp⟩, fun hsurv ↦ ?_⟩
      obtain ⟨w, u, hu, hpw⟩ := hsurv (d : ℝ) (Nat.cast_nonneg d)
      rw [Set.mem_singleton_iff] at hu; subst hu
      exact hη.2.2 w hpw
    exact (measureReal_mono hsub (measure_ne_top P _)).trans
      (hdecay ((d - 1 : ℕ) : ℝ) (by exact_mod_cast (by omega : 0 < d - 1)))
  have hsum_q : (∑' d : ℕ, P (extDurEvent rate d)) =
      P (globalSurvivalEvent intLineGraph rate {0})ᶜ := by
    rw [← measure_iUnion (pairwise_disjoint_extDurEvent rate) (measurableSet_extDurEvent rate),
      iUnion_extDurEvent_eq_compl_globalSurvival]
  have hsum_p_le : ∀ D : ℕ,
      (∑ d ∈ Finset.range D, P.real (extDurEvent rate d)) ≤ 1 - θ := by
    intro D
    have hfin : ∑ d ∈ Finset.range D, P (extDurEvent rate d) ≤
        P (globalSurvivalEvent intLineGraph rate {0})ᶜ := by
      rw [← hsum_q]
      exact sum_le_tsum (Finset.range D)
    have h1 := ENNReal.toReal_mono (measure_ne_top P _) hfin
    rw [ENNReal.toReal_sum (fun d _ ↦ measure_ne_top P _)] at h1
    have hcompl : P.real (globalSurvivalEvent intLineGraph rate {0})ᶜ = 1 - θ :=
      probReal_compl_eq_one_sub (measurableSet_globalSurvivalEvent intLineGraph rate {0})
    have h1' : (∑ d ∈ Finset.range D, P.real (extDurEvent rate d)) ≤
        P.real (globalSurvivalEvent intLineGraph rate {0})ᶜ := by
      simpa [Measure.real_def] using h1
    exact h1'.trans_eq hcompl
  let r : ℝ := Real.exp (-(c_fin / 2))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have htend : Tendsto (fun D : ℕ ↦ Real.exp c_fin * r ^ D * (1 - r)⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul
      (Real.exp c_fin)).mul_const (1 - r)⁻¹
  obtain ⟨D₀, hD₀⟩ :=
    Filter.eventually_atTop.mp ((tendsto_order.mp htend).2 (θ / 2) (half_pos hθ_pos))
  let D : ℕ := max D₀ 2
  have hD_tail : Real.exp c_fin * r ^ D * (1 - r)⁻¹ < θ / 2 := hD₀ D (le_max_left _ _)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  let β : ℝ := min (c_fin / 2) (Real.log (1 + θ / 2) / (D : ℝ))
  have hβ_pos : 0 < β :=
    lt_min (half_pos hc_fin_pos) (div_pos (Real.log_pos (by linarith)) hD_pos)
  refine ⟨β, hβ_pos, ?_⟩
  have hterm_ge : ∀ d : ℕ, 2 ≤ d →
      Real.exp (β * (d : ℝ)) * P.real (extDurEvent rate d) ≤ Real.exp c_fin * r ^ d := by
    intro d hd
    have h1 := mul_le_mul_of_nonneg_left (hp_le d hd) (Real.exp_pos (β * (d : ℝ))).le
    refine h1.trans ?_
    rw [← Real.exp_add]
    have hpow : Real.exp c_fin * r ^ d = Real.exp (c_fin + (d : ℝ) * (-(c_fin / 2))) := by
      dsimp [r]; rw [← Real.exp_nat_mul, ← Real.exp_add]
    rw [hpow]
    refine Real.exp_le_exp.mpr ?_
    have hβ_le : β ≤ c_fin / 2 := min_le_left _ _
    have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [hd_sub]
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hsum_geom : Summable (fun d : ℕ ↦ Real.exp c_fin * r ^ (d + D)) := by
    have : (fun d : ℕ ↦ Real.exp c_fin * r ^ (d + D)) =
        fun d ↦ (Real.exp c_fin * r ^ D) * r ^ d := by
      ext d; rw [pow_add]; ring
    rw [this]
    exact (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have htsum_geom : (∑' d : ℕ, Real.exp c_fin * r ^ (d + D)) =
      Real.exp c_fin * r ^ D * (1 - r)⁻¹ := by
    have : (fun d : ℕ ↦ Real.exp c_fin * r ^ (d + D)) =
        fun d ↦ (Real.exp c_fin * r ^ D) * r ^ d := by
      ext d; rw [pow_add]; ring
    rw [this, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have hsummable_tail : Summable (fun d : ℕ ↦
      Real.exp (β * ((d + D : ℕ) : ℝ)) * P.real (extDurEvent rate (d + D))) :=
    Summable.of_nonneg_of_le (fun d ↦ mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
      (fun d ↦ hterm_ge (d + D) (by omega)) hsum_geom
  have hsummable_all : Summable (fun d : ℕ ↦
      Real.exp (β * (d : ℝ)) * P.real (extDurEvent rate d)) :=
    (summable_nat_add_iff D).mp hsummable_tail
  have hprefix_le : (∑ d ∈ Finset.range D,
      Real.exp (β * (d : ℝ)) * P.real (extDurEvent rate d)) < 1 - θ / 2 := by
    have h1 : (∑ d ∈ Finset.range D,
          Real.exp (β * (d : ℝ)) * P.real (extDurEvent rate d)) ≤
        ∑ d ∈ Finset.range D, Real.exp (β * (D : ℝ)) * P.real (extDurEvent rate d) := by
      refine Finset.sum_le_sum fun d hd ↦ mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.mem_range.mp hd).le) hβ_pos.le)
    rw [← Finset.mul_sum] at h1
    have h2 : Real.exp (β * (D : ℝ)) ≤ 1 + θ / 2 := by
      have hβD : β * (D : ℝ) ≤ Real.log (1 + θ / 2) := by
        have := mul_le_mul_of_nonneg_right (min_le_right (c_fin / 2)
          (Real.log (1 + θ / 2) / (D : ℝ))) hD_pos.le
        rwa [div_mul_cancel₀ _ hD_pos.ne'] at this
      exact (Real.exp_le_exp.mpr hβD).trans_eq (Real.exp_log (by linarith))
    have h3 := mul_le_mul h2 (hsum_p_le D)
      (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (by linarith)
    nlinarith [sq_pos_of_pos hθ_pos]
  have htail_lt : (∑' d : ℕ,
      Real.exp (β * ((d + D : ℕ) : ℝ)) * P.real (extDurEvent rate (d + D))) < θ / 2 := by
    have hle := hsummable_tail.tsum_le_tsum (fun d ↦ hterm_ge (d + D) (by omega)) hsum_geom
    rw [htsum_geom] at hle
    exact hle.trans_lt hD_tail
  have htot_lt : (∑' d : ℕ, Real.exp (β * (d : ℝ)) * P.real (extDurEvent rate d)) < 1 := by
    rw [← hsummable_all.sum_add_tsum_nat_add D]
    linarith
  have heq_enn : (∑' d : ℕ, ENNReal.ofReal (Real.exp (β * (d : ℝ))) *
        P (extDurEvent rate d)) =
      ENNReal.ofReal (∑' d : ℕ, Real.exp (β * (d : ℝ)) * P.real (extDurEvent rate d)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun d ↦ mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
      hsummable_all]
    refine tsum_congr fun d ↦ ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, Measure.real_def,
      ENNReal.ofReal_toReal (measure_ne_top P _)]
  rw [heq_enn]
  exact ENNReal.ofReal_lt_one.mpr htot_lt

private theorem trial_mgf_eq {rate β : ℝ} (hrate : 0 < rate) (j : ℕ) :
    let P := contactGraphicalMeasure ℤ
    let ρ := ∑' d : ℕ, ENNReal.ofReal (Real.exp (β * (d : ℝ))) * P (extDurEvent rate d)
    (∑' k : ℕ, ENNReal.ofReal (Real.exp (β * (k : ℝ))) *
      P {ω | trialStrict rate j ω ∧ trialTime rate j ω = k}) =
      ENNReal.ofReal (Real.exp β) * ρ ^ j := by
  let P := contactGraphicalMeasure ℤ
  let ρ := ∑' d : ℕ, ENNReal.ofReal (Real.exp (β * (d : ℝ))) * P (extDurEvent rate d)
  let F : ℕ → ℕ → Set (ContactGraphicalSample ℤ) := fun i k ↦
    {ω | trialStrict rate i ω ∧ trialTime rate i ω = k}
  have hF_eq (i k : ℕ) : F i k = ⋃ y : ℤ, trialStrictAt rate i k y := by
    ext ω; simp [F, mem_trialStrictAt_iff]
  have hF_disj (i k : ℕ) : Pairwise fun y₁ y₂ : ℤ ↦
      Disjoint (trialStrictAt rate i k y₁) (trialStrictAt rate i k y₂) := by
    intro y₁ y₂ hne
    exact Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.2.2.symm.trans h2.2.2)
  have hPF (i k : ℕ) : P (F i k) = ∑' y : ℤ, P (trialStrictAt rate i k y) := by
    rw [hF_eq, measure_iUnion (hF_disj i k) fun y ↦ measurableSet_trialStrictAt rate i k y]
  change (∑' k : ℕ, ENNReal.ofReal (Real.exp (β * (k : ℝ))) * P (F j k)) =
      ENNReal.ofReal (Real.exp β) * ρ ^ j
  induction j with
  | zero =>
    rw [pow_zero, mul_one]
    have hterm (k : ℕ) : ENNReal.ofReal (Real.exp (β * (k : ℝ))) * P (F 0 k) =
        if k = 1 then ENNReal.ofReal (Real.exp β) else 0 := by
      by_cases hk : k = 1
      · subst hk
        have huniv : F 0 1 = Set.univ := by
          ext ω; simp [F, trialStrict_zero]
        rw [ite_eq_left rfl, huniv, measure_univ, mul_one, Nat.cast_one, mul_one]
      · have hemp : F 0 k = ∅ := by
          ext ω; simp [F, trialTime_zero, Ne.symm hk]
        rw [ite_eq_right hk, hemp, measure_empty, mul_zero]
    simp_rw [hterm]
    exact tsum_ite_eq 1 fun _ ↦ ENNReal.ofReal (Real.exp β)
  | succ j ih =>
    let A : ℕ → ℕ → ℤ → Set (ContactGraphicalSample ℤ) := fun s d y ↦
      trialStrictAt rate j s y ∩ {ω | 1 ≤ d ∧ trialTime rate (j + 1) ω = s + d}
    have hA_meas (s d : ℕ) (y : ℤ) : MeasurableSet (A s d y) := by
      have heq : A s d y =
          if 1 ≤ d then
            ⋃ x : ℤ, trialStrictAt rate j s y ∩ trialStrictAt rate (j + 1) (s + d) x
          else ∅ := by
        by_cases hd : 1 ≤ d
        · rw [ite_eq_left hd]
          ext ω
          simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, hd, true_and]
          constructor
          · rintro ⟨hstrict, hnext⟩
            refine ⟨trialPos rate (j + 1) ω, hstrict, ?_, hnext, rfl⟩
            exact (trialStrict_succ_iff rate j ω).mpr ⟨hstrict.1,
              (trialTime_lt_succ_iff rate j ω).mp (by rw [hstrict.2.1, hnext]; omega)⟩
          · rintro ⟨_, hstrict, _, hnext, _⟩
            exact ⟨hstrict, hnext⟩
        · rw [ite_eq_right hd]
          ext ω; simp [A, hd]
      rw [heq]
      by_cases hd : 1 ≤ d
      · rw [ite_eq_left hd]
        exact MeasurableSet.iUnion fun x ↦
          (measurableSet_trialStrictAt rate j s y).inter
            (measurableSet_trialStrictAt rate (j + 1) (s + d) x)
      · rw [ite_eq_right hd]; exact MeasurableSet.empty
    have hFk_eq (k : ℕ) : F (j + 1) k =
        ⋃ (p : {p : ℕ × ℕ // p.1 + p.2 = k} × ℤ), A p.1.1.1 p.1.1.2 p.2 := by
      ext ω
      simp only [F, A, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨hs, hk⟩
        have hlt : trialTime rate j ω < k := by
          rw [← hk]; exact hs j (Nat.lt_succ_self j)
        refine ⟨⟨⟨(trialTime rate j ω, k - trialTime rate j ω),
          Nat.add_sub_of_le hlt.le⟩, trialPos rate j ω⟩,
          ⟨((trialStrict_succ_iff rate j ω).mp hs).1, rfl, rfl⟩,
          Nat.sub_pos_of_lt hlt, ?_⟩
        dsimp only
        exact hk.trans (Nat.add_sub_of_le hlt.le).symm
      · rintro ⟨⟨⟨⟨s, d⟩, hsd⟩, y⟩, hstrict, hd, hnext⟩
        have hk : trialTime rate (j + 1) ω = k := hnext.trans hsd
        have hsj1 : trialStrict rate (j + 1) ω :=
          (trialStrict_succ_iff rate j ω).mpr ⟨hstrict.1,
            (trialTime_lt_succ_iff rate j ω).mp (by rw [hstrict.2.1, hnext]; omega)⟩
        exact ⟨hsj1, hk⟩
    have hFk_disj (k : ℕ) : Pairwise fun p₁ p₂ : {p : ℕ × ℕ // p.1 + p.2 = k} × ℤ ↦
        Disjoint (A p₁.1.1.1 p₁.1.1.2 p₁.2) (A p₂.1.1.1 p₂.1.1.2 p₂.2) := by
      intro p₁ p₂ hne
      refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hne ?_
      have hs : p₁.1.1.1 = p₂.1.1.1 := h1.1.2.1.symm.trans h2.1.2.1
      have hd : p₁.1.1.2 = p₂.1.1.2 := by
        have := p₁.1.2.trans p₂.1.2.symm; omega
      have hy : p₁.2 = p₂.2 := h1.1.2.2.symm.trans h2.1.2.2
      exact Prod.ext (Subtype.ext (Prod.ext hs hd)) hy
    have hPF_succ (k : ℕ) : ENNReal.ofReal (Real.exp (β * (k : ℝ))) * P (F (j + 1) k) =
        ∑' (p : {p : ℕ × ℕ // p.1 + p.2 = k}),
          ENNReal.ofReal (Real.exp (β * ((p.1.1 + p.1.2 : ℕ) : ℝ))) *
            (∑' y : ℤ, P (A p.1.1 p.1.2 y)) := by
      rw [hFk_eq k, measure_iUnion (hFk_disj k) (fun p ↦ hA_meas _ _ _),
        tsum_prod', ← ENNReal.tsum_mul_left]
      refine tsum_congr fun p ↦ ?_
      dsimp only
      rw [p.2]
    calc (∑' k : ℕ, ENNReal.ofReal (Real.exp (β * (k : ℝ))) * P (F (j + 1) k))
        = ∑' k : ℕ, ∑' (p : {p : ℕ × ℕ // p.1 + p.2 = k}),
            ENNReal.ofReal (Real.exp (β * ((p.1.1 + p.1.2 : ℕ) : ℝ))) *
              (∑' y : ℤ, P (A p.1.1 p.1.2 y)) := tsum_congr hPF_succ
      _ = ∑' (p : ℕ × ℕ), ENNReal.ofReal (Real.exp (β * ((p.1 + p.2 : ℕ) : ℝ))) *
            (∑' y : ℤ, P (A p.1 p.2 y)) := by
          let e : (Σ k : ℕ, {p : ℕ × ℕ // p.1 + p.2 = k}) ≃ ℕ × ℕ :=
            { toFun := fun x ↦ x.2.1
              invFun := fun p ↦ ⟨p.1 + p.2, ⟨p, rfl⟩⟩
              left_inv := fun ⟨k, ⟨p, hp⟩⟩ ↦ by subst hp; rfl
              right_inv := fun _ ↦ rfl }
          rw [← tsum_sigma' (f := fun x : (k : ℕ) × {p : ℕ × ℕ // p.1 + p.2 = k} ↦
            ENNReal.ofReal (Real.exp (β * ((x.2.1.1 + x.2.1.2 : ℕ) : ℝ))) *
              (∑' y : ℤ, P (A x.2.1.1 x.2.1.2 y)))]
          exact e.tsum_eq fun p ↦ ENNReal.ofReal (Real.exp (β * ((p.1 + p.2 : ℕ) : ℝ))) *
            (∑' y : ℤ, P (A p.1 p.2 y))
      _ = ∑' s : ℕ, ∑' d : ℕ,
            (ENNReal.ofReal (Real.exp (β * (s : ℝ))) * P (F j s)) *
            (ENNReal.ofReal (Real.exp (β * (d : ℝ))) * P (extDurEvent rate d)) := by
          rw [tsum_prod']
          refine tsum_congr fun s ↦ tsum_congr fun d ↦ ?_
          have hsumA : (∑' y : ℤ, P (A s d y)) = P (F j s) * P (extDurEvent rate d) := by
            have htermA : ∀ y : ℤ, P (A s d y) =
                P (trialStrictAt rate j s y) * P (extDurEvent rate d) := fun y ↦
              measure_trialStrictAt_inter_next_eq hrate j s d y
            simp_rw [htermA]
            rw [ENNReal.tsum_mul_right, hPF j s]
          have hexp : ENNReal.ofReal (Real.exp (β * ((s + d : ℕ) : ℝ))) =
              ENNReal.ofReal (Real.exp (β * (s : ℝ))) *
                ENNReal.ofReal (Real.exp (β * (d : ℝ))) := by
            rw [Nat.cast_add, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
          rw [hsumA, hexp]; ring
      _ = (∑' s : ℕ, ENNReal.ofReal (Real.exp (β * (s : ℝ))) * P (F j s)) * ρ := by
          simp_rw [ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_mul_right]
      _ = ENNReal.ofReal (Real.exp β) * ρ ^ (j + 1) := by
          rw [ih, pow_succ, mul_assoc]

/-- Almost-sure termination of the Kuczek trial sequence for every supercritical rate. -/
theorem ae_trialDone_of_supercritical {rate : ℝ}
    (hrate : contactCritRate intLineGraph 0 < ENNReal.ofReal rate) :
    ∀ᵐ ω ∂contactGraphicalMeasure ℤ, trialDone rate ω := by
  let P := contactGraphicalMeasure ℤ
  have hrate_pos := rate_pos_of_contactCritRate_intLineGraph_lt hrate
  obtain ⟨β, hβ_pos, hρ_lt1⟩ := exists_mgf_rate_lt_one hrate
  let ρ : ℝ≥0∞ :=
    ∑' d : ℕ, ENNReal.ofReal (Real.exp (β * (d : ℝ))) * P (extDurEvent rate d)
  rw [ae_iff]
  refine nonpos_iff_eq_zero.mp ?_
  have hbound : ∀ j : ℕ,
      P {ω | ¬ trialDone rate ω} ≤ ENNReal.ofReal (Real.exp β) * ρ ^ j := by
    intro j
    have hsub : {ω | ¬ trialDone rate ω} ⊆ ⋃ k : ℕ,
        {ω | trialStrict rate j ω ∧ trialTime rate j ω = k} := fun ω hnd ↦
      Set.mem_iUnion.mpr ⟨trialTime rate j ω,
        (not_trialDone_iff_forall_trialStrict rate ω).mp hnd j, rfl⟩
    calc P {ω | ¬ trialDone rate ω}
        ≤ P (⋃ k : ℕ, {ω | trialStrict rate j ω ∧ trialTime rate j ω = k}) :=
          measure_mono hsub
      _ ≤ ∑' k : ℕ, P {ω | trialStrict rate j ω ∧ trialTime rate j ω = k} :=
          measure_iUnion_le _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (Real.exp (β * (k : ℝ))) *
            P {ω | trialStrict rate j ω ∧ trialTime rate j ω = k} := by
          refine tsum_le_tsum fun k ↦ ?_
          have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (β * (k : ℝ))) := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
          simpa using mul_le_mul_left h1
            (P {ω | trialStrict rate j ω ∧ trialTime rate j ω = k})
      _ = ENNReal.ofReal (Real.exp β) * ρ ^ j := trial_mgf_eq hrate_pos j
  have htend : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (Real.exp β) * ρ ^ j) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hρ_lt1) (Or.inr ENNReal.ofReal_ne_top)
  exact ge_of_tendsto' htend hbound

/-- Exponential tail bound for `firstRenewTime` under `contactGraphicalMeasure ℤ`. -/
theorem exists_exp_tail_firstRenewTime_of_supercritical {rate : ℝ}
    (hrate : contactCritRate intLineGraph 0 < ENNReal.ofReal rate) :
    ∃ C > (0 : ℝ), ∃ β > (0 : ℝ), ∀ m : ℝ, 0 ≤ m →
      (contactGraphicalMeasure ℤ).real {ω | m ≤ (firstRenewTime rate ω : ℝ)} ≤
        C * Real.exp (-β * m) := by
  let P := contactGraphicalMeasure ℤ
  have hrate_pos := rate_pos_of_contactCritRate_intLineGraph_lt hrate
  obtain ⟨β, hβ_pos, hρ_lt1⟩ := exists_mgf_rate_lt_one hrate
  let ρ : ℝ≥0∞ :=
    ∑' d : ℕ, ENNReal.ofReal (Real.exp (β * (d : ℝ))) * P (extDurEvent rate d)
  have hρ_ne_top : ρ ≠ ∞ := ne_top_of_lt hρ_lt1
  have hρ_toReal_lt1 : ρ.toReal < 1 := by
    simpa [ENNReal.toReal_one] using ENNReal.toReal_strict_mono ENNReal.one_ne_top hρ_lt1
  let C : ℝ := Real.exp β / (1 - ρ.toReal)
  have hC_pos : 0 < C := div_pos (Real.exp_pos β) (sub_pos.mpr hρ_toReal_lt1)
  refine ⟨C, hC_pos, β, hβ_pos, fun m hm ↦ ?_⟩
  have hae_sub :
      ({ω | m ≤ (firstRenewTime rate ω : ℝ)} : Set (ContactGraphicalSample ℤ)) ≤ᵐ[P]
      ⋃ j : ℕ, ⋃ k : ℕ, ⋃ (_ : m ≤ (k : ℝ)),
        {ω | trialStrict rate j ω ∧ trialTime rate j ω = k} := by
    filter_upwards [ae_trialDone_of_supercritical hrate] with ω hd hle
    have hda := trialDoneAt_firstRenewIndex hd
    exact Set.mem_iUnion.mpr ⟨firstRenewIndex rate ω, Set.mem_iUnion.mpr
      ⟨firstRenewTime rate ω, Set.mem_iUnion.mpr ⟨hle, hda.1, rfl⟩⟩⟩
  have hmul_le : ENNReal.ofReal (Real.exp (β * m)) *
      P {ω | m ≤ (firstRenewTime rate ω : ℝ)} ≤ ENNReal.ofReal C := by
    calc ENNReal.ofReal (Real.exp (β * m)) * P {ω | m ≤ (firstRenewTime rate ω : ℝ)}
        ≤ ENNReal.ofReal (Real.exp (β * m)) *
            P (⋃ j : ℕ, ⋃ k : ℕ, ⋃ (_ : m ≤ (k : ℝ)),
              {ω | trialStrict rate j ω ∧ trialTime rate j ω = k}) :=
          mul_le_mul_right (measure_mono_ae hae_sub) _
      _ ≤ ENNReal.ofReal (Real.exp (β * m)) *
            ∑' j : ℕ, ∑' k : ℕ,
              P (⋃ (_ : m ≤ (k : ℝ)),
                {ω | trialStrict rate j ω ∧ trialTime rate j ω = k}) := by
          refine mul_le_mul_right ?_ _
          exact (measure_iUnion_le _).trans (tsum_le_tsum fun j ↦ measure_iUnion_le _)
      _ ≤ ∑' j : ℕ, ∑' k : ℕ, ENNReal.ofReal (Real.exp (β * (k : ℝ))) *
            P {ω | trialStrict rate j ω ∧ trialTime rate j ω = k} := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_le_tsum fun j ↦ ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_le_tsum fun k ↦ ?_
          by_cases hmk : m ≤ (k : ℝ)
          · have hU : (⋃ (_ : m ≤ (k : ℝ)),
                {ω | trialStrict rate j ω ∧ trialTime rate j ω = k}) =
                {ω | trialStrict rate j ω ∧ trialTime rate j ω = k} := by
              ext ω; simp [hmk]
            rw [hU]
            exact mul_le_mul_left
              (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left hmk hβ_pos.le))) _
          · simp [hmk]
      _ = ∑' j : ℕ, ENNReal.ofReal (Real.exp β) * ρ ^ j :=
          tsum_congr fun j ↦ trial_mgf_eq hrate_pos j
      _ = ENNReal.ofReal (Real.exp β) * (1 - ρ)⁻¹ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      _ = ENNReal.ofReal C := by
          have hsub : 1 - ρ = ENNReal.ofReal (1 - ρ.toReal) := by
            rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
              ENNReal.ofReal_toReal hρ_ne_top]
          rw [hsub, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hρ_toReal_lt1),
            ← ENNReal.ofReal_mul (Real.exp_pos β).le, ← div_eq_mul_inv]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmul_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal hC_pos.le, ← Measure.real_def] at hreal
  have hexp_inv : Real.exp (-β * m) = (Real.exp (β * m))⁻¹ := by
    rw [neg_mul, Real.exp_neg]
  rw [hexp_inv, ← div_eq_mul_inv]
  exact (le_div_iff₀' (Real.exp_pos (β * m))).mpr hreal

/-- Joint exponential tail bound for `max (firstRenewTime, firstRenewExcursion)` under the
conditional probability measure `P[|globalSurvivalEvent]`. -/
theorem exists_exp_tail_max_firstRenew_of_supercritical {rate : ℝ}
    (hrate : contactCritRate intLineGraph 0 < ENNReal.ofReal rate) :
    let S_glob := globalSurvivalEvent intLineGraph rate {0}
    let P_cond := (contactGraphicalMeasure ℤ)[|S_glob]
    ∃ tailPrefactor tailRate : ℝ, 1 ≤ tailPrefactor ∧ 0 < tailRate ∧
      ∀ m : ℝ, 0 < m →
        P_cond.real
          {ω | m ≤ max (firstRenewTime rate ω : ℝ) (firstRenewExcursion rate ω : ℝ)} ≤
          tailPrefactor * Real.exp (-tailRate * m) := by
  let P := contactGraphicalMeasure ℤ
  let S_glob := globalSurvivalEvent intLineGraph rate {0}
  let P_cond := P[|S_glob]
  have hrate_pos := rate_pos_of_contactCritRate_intLineGraph_lt hrate
  have hθ_pos : 0 < P.real S_glob := pos_globalSurvival_of_contactCritRate_intLineGraph_lt hrate
  have hS_ne_zero : P S_glob ≠ 0 := fun h0 ↦ by
    have : P.real S_glob = 0 := by rw [Measure.real_def, h0, ENNReal.toReal_zero]
    linarith
  obtain ⟨C₁, hC₁_pos, β, hβ_pos, htail_t⟩ :=
    exists_exp_tail_firstRenewTime_of_supercritical hrate
  obtain ⟨CR, hCR_ge, hbarR⟩ := exists_linear_speed_right_bound hrate_pos
  obtain ⟨CL, hCL_ge, hbarL⟩ := exists_linear_speed_left_bound hrate_pos
  let C : ℕ := max CR CL
  have hC_ge : 1 ≤ C := hCR_ge.trans (le_max_left _ _)
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  let tailRate : ℝ := min (β / (2 * (C : ℝ))) (1 / (4 * (C : ℝ)))
  have htr_pos : 0 < tailRate :=
    lt_min (div_pos hβ_pos (by positivity)) (div_pos one_pos (by positivity))
  let tailPrefactor : ℝ :=
    max 1 (max ((C₁ + 2) / P.real S_glob) (Real.exp (tailRate * (2 * (C : ℝ)))))
  refine ⟨tailPrefactor, tailRate, le_max_left _ _, htr_pos, fun m hm ↦ ?_⟩
  have hcond_le : ∀ A : Set (ContactGraphicalSample ℤ),
      P_cond.real A ≤ P.real A / P.real S_glob := by
    intro A
    have h1 : P_cond A = (P S_glob)⁻¹ * P (S_glob ∩ A) := by
      rw [cond_apply (measurableSet_globalSurvivalEvent intLineGraph rate {0})]
    rw [Measure.real_def, h1, ENNReal.toReal_mul, ENNReal.toReal_inv,
      inv_mul_eq_div, ← Measure.real_def, ← Measure.real_def]
    exact div_le_div_of_nonneg_right
      (measureReal_mono Set.inter_subset_right (measure_ne_top P _)) hθ_pos.le
  by_cases hsmall : m < 2 * (C : ℝ)
  · have hprob : IsProbabilityMeasure P_cond := cond_isProbabilityMeasure hS_ne_zero
    have hle1 : P_cond.real
        {ω | m ≤ max (firstRenewTime rate ω : ℝ) (firstRenewExcursion rate ω : ℝ)} ≤
        1 := by
      simpa [Measure.real_def] using
        measureReal_mono (μ := P_cond) (Set.subset_univ _) (measure_ne_top P_cond _)
    refine hle1.trans ?_
    have hpref : Real.exp (tailRate * (2 * (C : ℝ))) ≤ tailPrefactor :=
      (le_max_right _ _).trans (le_max_right _ _)
    calc (1 : ℝ) = Real.exp (tailRate * m) * Real.exp (-tailRate * m) := by
            rw [← Real.exp_add]; simp
      _ ≤ Real.exp (tailRate * (2 * (C : ℝ))) * Real.exp (-tailRate * m) :=
            mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsmall.le htr_pos.le))
              (Real.exp_pos _).le
      _ ≤ tailPrefactor * Real.exp (-tailRate * m) :=
            mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le
  · push Not at hsmall
    let k₀ : ℕ := Nat.floor (m / (2 * (C : ℝ)))
    have hk₀_ge1 : 1 ≤ k₀ :=
      (Nat.le_floor_iff (by positivity)).mpr
        (by simpa using (one_le_div (by positivity)).mpr hsmall)
    have hk₀_le : (k₀ : ℝ) ≤ m / (2 * (C : ℝ)) := Nat.floor_le (by positivity)
    have hk₀_gt : m / (2 * (C : ℝ)) < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk₀_ge_quarter : m / (4 * (C : ℝ)) ≤ (k₀ : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_ge1
      have h2k : m / (2 * (C : ℝ)) ≤ 2 * (k₀ : ℝ) := by linarith
      have : m / (4 * (C : ℝ)) = (m / (2 * (C : ℝ))) / 2 := by ring
      linarith
    have hCk₀_lt : ((C * k₀ : ℕ) : ℝ) < m := by
      have h1 : (C : ℝ) * (k₀ : ℝ) ≤ m / 2 := by
        have := mul_le_mul_of_nonneg_left hk₀_le hC_pos.le
        have heq : (C : ℝ) * (m / (2 * (C : ℝ))) = m / 2 := by field_simp
        linarith
      push_cast; linarith
    have hae_sub :
        ({ω | m ≤ max (firstRenewTime rate ω : ℝ) (firstRenewExcursion rate ω : ℝ)} :
          Set (ContactGraphicalSample ℤ)) ≤ᵐ[P]
        {ω | m / (2 * (C : ℝ)) ≤ (firstRenewTime rate ω : ℝ)} ∪
        {ω | CR * k₀ ≤ iterBarrierRight rate k₀ ω} ∪
        {ω | CL * k₀ ≤ iterBarrierLeft rate k₀ ω} := by
      filter_upwards [ae_forall_reachRatSet_bounds hrate_pos] with ω hbounds hmax
      by_cases ht_big : k₀ < firstRenewTime rate ω
      · left; left
        have h1 : (k₀ : ℝ) + 1 ≤ (firstRenewTime rate ω : ℝ) := by exact_mod_cast ht_big
        exact hk₀_gt.le.trans h1
      · push Not at ht_big
        have ht_lt_m : (firstRenewTime rate ω : ℝ) < m := by
          have h1 : (firstRenewTime rate ω : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast ht_big
          have hC1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC_ge
          have : m / (2 * (C : ℝ)) ≤ m / 2 := by
            rw [div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith
          linarith
        have hM_ge : m ≤ (firstRenewExcursion rate ω : ℝ) := by
          rcases le_max_iff.mp hmax with hlt | hge
          · linarith
          · exact hge
        have hbdd : BddAbove (reachRatSet rate (firstRenewTime rate ω) ω) :=
          ⟨max (iterBarrierLeft rate k₀ ω) (iterBarrierRight rate k₀ ω), fun n hn ↦
            (hbounds k₀).2 n (reachRatSet_mono ht_big ω hn)⟩
        have hM_le_bar : firstRenewExcursion rate ω ≤
            max (iterBarrierLeft rate k₀ ω) (iterBarrierRight rate k₀ ω) := by
          rw [firstRenewExcursion_def, excursionUpTo_of_bddAbove hbdd]
          exact csSup_le ⟨0, (hbounds (firstRenewTime rate ω)).1⟩ fun n hn ↦
            (hbounds k₀).2 n (reachRatSet_mono ht_big ω hn)
        have hbar_gt : C * k₀ <
            max (iterBarrierLeft rate k₀ ω) (iterBarrierRight rate k₀ ω) := by
          have h1 : ((C * k₀ : ℕ) : ℝ) <
              ((max (iterBarrierLeft rate k₀ ω) (iterBarrierRight rate k₀ ω) : ℕ) : ℝ) :=
            hCk₀_lt.trans_le (hM_ge.trans (by exact_mod_cast hM_le_bar))
          exact_mod_cast h1
        rcases lt_max_iff.mp hbar_gt with hL | hR
        · right
          exact (Nat.mul_le_mul_right k₀ (le_max_right CR CL)).trans hL.le
        · left; right
          exact (Nat.mul_le_mul_right k₀ (le_max_left CR CL)).trans hR.le
    have hP_le : P.real
        {ω | m ≤ max (firstRenewTime rate ω : ℝ) (firstRenewExcursion rate ω : ℝ)} ≤
        (C₁ + 2) * Real.exp (-tailRate * m) := by
      have h1 : P.real
          {ω | m ≤ max (firstRenewTime rate ω : ℝ) (firstRenewExcursion rate ω : ℝ)} ≤
          P.real ({ω | m / (2 * (C : ℝ)) ≤ (firstRenewTime rate ω : ℝ)} ∪
            {ω | CR * k₀ ≤ iterBarrierRight rate k₀ ω} ∪
            {ω | CL * k₀ ≤ iterBarrierLeft rate k₀ ω}) :=
        ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_sub)
      have h2 := h1.trans (measureReal_union_le _ _)
      have h3 := (measureReal_union_le (μ := P)
        {ω | m / (2 * (C : ℝ)) ≤ (firstRenewTime rate ω : ℝ)}
        {ω | CR * k₀ ≤ iterBarrierRight rate k₀ ω})
      have ht_bound : P.real {ω | m / (2 * (C : ℝ)) ≤ (firstRenewTime rate ω : ℝ)} ≤
          C₁ * Real.exp (-tailRate * m) := by
        refine (htail_t (m / (2 * (C : ℝ))) (by positivity)).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₁_pos.le
        have htr_le : tailRate ≤ β / (2 * (C : ℝ)) := min_le_left _ _
        have : -β * (m / (2 * (C : ℝ))) = -(β / (2 * (C : ℝ))) * m := by ring
        rw [this]; nlinarith
      have hk₀_exp : Real.exp (-(k₀ : ℝ)) ≤ Real.exp (-tailRate * m) := by
        refine Real.exp_le_exp.mpr ?_
        have htr_le : tailRate ≤ 1 / (4 * (C : ℝ)) := min_le_right _ _
        have : (1 / (4 * (C : ℝ))) * m = m / (4 * (C : ℝ)) := by ring
        nlinarith
      have hR_bound : P.real {ω | CR * k₀ ≤ iterBarrierRight rate k₀ ω} ≤
          Real.exp (-tailRate * m) := ((hbarR k₀).1).trans hk₀_exp
      have hL_bound : P.real {ω | CL * k₀ ≤ iterBarrierLeft rate k₀ ω} ≤
          Real.exp (-tailRate * m) := ((hbarL k₀).1).trans hk₀_exp
      linarith
    refine (hcond_le _).trans ?_
    have hdiv : P.real
        {ω | m ≤ max (firstRenewTime rate ω : ℝ) (firstRenewExcursion rate ω : ℝ)} /
        P.real S_glob ≤ ((C₁ + 2) / P.real S_glob) * Real.exp (-tailRate * m) := by
      rw [← mul_div_right_comm]
      exact div_le_div_of_nonneg_right hP_le hθ_pos.le
    have hpref : (C₁ + 2) / P.real S_glob ≤ tailPrefactor :=
      (le_max_left _ _).trans (le_max_right _ _)
    exact hdiv.trans (mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le)

end ExponentialTails

end ProbabilityTheory

end
