module

public import PaperLib.Probability.ContactProcessPhaseTransition.BoxSurgery

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Finite-Box Top/Side Spawning and Multi-Time FKG Dichotomy

This module builds on `BoxSurgery` to prove the Bezuidenhout–Grimmett (1990) finite-box dichotomy
on `SimpleGraph.intLatticeGraph d` ($d \ge 1$):

* `boxTop_spawn_failure_le`: large top count spawns a full top `n`-ball in unit time.
* `boxSide_spawn_failure_le`: large boundary occupation spawns a full outward side `n`-ball.
* `exists_box_top_side_dichotomy`: Multi-Time FKG yields
  `(1 - boxTopProb d n L rate (T + 1)) * (1 - boxSideProb d n L rate T) < 4 * δ`
  uniformly for all `L ≥ L₁` and `T ≥ T₁`.
-/

open Combinatorics.Grid Finset Filter MeasureTheory Measure SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

@[expose] public section

noncomputable section

/-! ### Top Spawning and Outward Side Spawning -/

section TopAndSideSpawning

private lemma hasOpenPath_boxSubgraph_of_induce {d n R : ℕ} {z : Fin d → ℤ}
    (hsub : intLInfBall z n ⊆ intLInfBall (0 : Fin d → ℤ) R)
    {rate s₁ s₂ : ℝ} {ω : ContactGraphicalSample (Fin d → ℤ)}
    {u v : ↥(intLInfBall z n : Set _)}
    (hp : (canonicalHarrisEnv rate
      (comapGraphicalSample (Subtype.val : ↥(intLInfBall z n : Set _) → _) ω)).HasOpenPath
      ((intLatticeGraph d).induce (intLInfBall z n : Set _)) rate s₁ u s₂ v) :
    (canonicalHarrisEnv rate ω).HasOpenPath (boxSubgraph d R) rate s₁ u.1 s₂ v.1 := by
  have hrf (x : ↥(intLInfBall z n : Set _)) (a b : ℝ) :
      (canonicalHarrisEnv rate
        (comapGraphicalSample (Subtype.val : ↥(intLInfBall z n : Set _) → _) ω)).IsRecoveryFree
        x a b → (canonicalHarrisEnv rate ω).IsRecoveryFree x.1 a b := by
    intro hf
    rw [HarrisEnv.isRecoveryFree_iff] at hf ⊢
    intro τ hτ hmem
    refine hf τ hτ ?_
    simpa only [mem_recoveries_canonicalHarrisEnv_iff, recoveryArrival_def,
      comapGraphicalSample_inl] using hmem
  induction hp with
  | residence hle hf => exact .residence hle (hrf _ _ _ hf)
  | @arrowStep _ m _ u' w' _ hsm hmt hf ha _ ih =>
    have ha' : (canonicalHarrisEnv rate ω).HasActiveArrow (boxSubgraph d R) rate u'.1 w'.1 m := by
      rw [hasActiveArrow_canonicalHarrisEnv_iff] at ha ⊢
      refine ⟨⟨hsub (Finset.mem_coe.mp u'.2), hsub (Finset.mem_coe.mp w'.2), ha.1⟩, ?_⟩
      simpa only [comapGraphicalSample_inr] using ha.2
    exact .arrowStep hsm hmt (hrf _ _ _ hf) ha' ih

private lemma measurableSet_boxInfected_eq {d : ℕ} {n L : ℕ} (hnL : n ≤ L) (rate t : ℝ)
    (S : Finset (Fin d → ℤ)) :
    MeasurableSet {ω : ContactGraphicalSample (Fin d → ℤ) | boxInfected n L rate t ω = S} := by
  by_cases hS : S ⊆ intLInfBall (0 : Fin d → ℤ) L
  · have hset : {ω : ContactGraphicalSample (Fin d → ℤ) | boxInfected n L rate t ω = S} =
        (⋂ v ∈ (S : Set (Fin d → ℤ)),
          {ω | v ∈ (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d L) rate
            (intLInfBall (0 : Fin d → ℤ) n : Set _) t}) ∩
        (⋂ v ∈ ((intLInfBall (0 : Fin d → ℤ) L \ S : Finset _) : Set (Fin d → ℤ)),
          {ω | v ∈ (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d L) rate
            (intLInfBall (0 : Fin d → ℤ) n : Set _) t}ᶜ) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_coe, Set.mem_compl_iff,
        Set.mem_ofPred_eq, Finset.mem_sdiff, Finset.ext_iff, mem_boxInfected hnL]
      refine ⟨fun h ↦ ⟨fun v hv ↦ (h v).mpr hv, fun v ⟨_, hvS⟩ hi ↦ hvS ((h v).mp hi)⟩, ?_⟩
      rintro ⟨h1, h2⟩ v
      refine ⟨fun hi ↦ ?_, fun hv ↦ h1 v hv⟩
      by_contra hvS
      exact h2 v ⟨boxInfected_subset_ball n L rate t ω ((mem_boxInfected hnL ..).mpr hi), hvS⟩ hi
    rw [hset]
    exact (MeasurableSet.biInter (Finset.countable_toSet _) fun v _ ↦
      measurableSet_mem_infectedSet (boxSubgraph d L) rate _ v measurable_const).inter
      (MeasurableSet.biInter (Finset.countable_toSet _) fun v _ ↦
        (measurableSet_mem_infectedSet (boxSubgraph d L) rate _ v measurable_const).compl)
  · have hset : {ω : ContactGraphicalSample (Fin d → ℤ) | boxInfected n L rate t ω = S} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; exact hS (h ▸ boxInfected_subset_ball n L rate t ω)
    rw [hset]; exact MeasurableSet.empty

/-- **Top Spawning Bound**: if `boxInfected n L rate T` has at least `r * (4 * n + 1) ^ d`
vertices, then failing to produce a fully infected `n`-ball centered in `B(0, L)` by time `T + 1`
has probability at most `(1 - spawnBoxProb d n rate) ^ r`. -/
theorem boxTop_spawn_failure_le {d : ℕ} {n L : ℕ} (hnL : n ≤ L) {rate T : ℝ}
    (hr : 0 < rate) (hT : 0 ≤ T) (r : ℕ) :
    (contactGraphicalMeasure (Fin d → ℤ)).real
      ({ω | r * (4 * n + 1) ^ d ≤ (boxInfected n L rate T ω).card} ∩
        (boxTopEvent d n L rate (T + 1))ᶜ) ≤
      (1 - spawnBoxProb d n rate) ^ r := by
  classical
  let μ := contactGraphicalMeasure (Fin d → ℤ)
  let B := intLInfBall (0 : Fin d → ℤ) L
  let P_big : Finset (Finset (Fin d → ℤ)) :=
    B.powerset.filter fun S ↦ r * (4 * n + 1) ^ d ≤ S.card
  let E (S : Finset (Fin d → ℤ)) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | boxInfected n L rate T ω = S}
  have hE_meas (S : Finset (Fin d → ℤ)) : MeasurableSet (E S) :=
    measurableSet_boxInfected_eq hnL rate T S
  let TopC := (boxTopEvent d n L rate (T + 1))ᶜ
  have hTopC_meas : MeasurableSet TopC := (measurableSet_boxTopEvent d n L rate (T + 1)).compl
  have hunion : {ω | r * (4 * n + 1) ^ d ≤ (boxInfected n L rate T ω).card} ∩ TopC =
      ⋃ S ∈ P_big, (E S ∩ TopC) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, P_big,
      Finset.mem_filter, Finset.mem_powerset, E]
    constructor
    · rintro ⟨hcard, htop⟩
      exact ⟨boxInfected n L rate T ω,
        ⟨boxInfected_subset_ball n L rate T ω, hcard⟩, rfl, htop⟩
    · rintro ⟨S, ⟨_, hcard⟩, rfl, htop⟩
      exact ⟨hcard, htop⟩
  have hdisj_E : (P_big : Set _).PairwiseDisjoint E := fun S₁ _ S₂ _ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
  have hdisj_ET : (P_big : Set _).PairwiseDisjoint (fun S ↦ E S ∩ TopC) := fun S₁ h1 S₂ h2 hne ↦
    (hdisj_E h1 h2 hne).mono Set.inter_subset_left Set.inter_subset_left
  have hsum_eq : μ.real ({ω | r * (4 * n + 1) ^ d ≤ (boxInfected n L rate T ω).card} ∩ TopC) =
      ∑ S ∈ P_big, μ.real (E S ∩ TopC) := by
    rw [hunion, measureReal_biUnion_finset hdisj_ET (fun S _ ↦ (hE_meas S).inter hTopC_meas)]
  have hterm (S : Finset (Fin d → ℤ)) (hS : S ∈ P_big) :
      μ.real (E S ∩ TopC) ≤ μ.real (E S) * (1 - spawnBoxProb d n rate) ^ r := by
    have hS_sub : S ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hS_card : r * (4 * n + 1) ^ d ≤ S.card := (Finset.mem_filter.mp hS).2
    obtain ⟨TS, hTS_sub, hTS_card, hTS_disj⟩ := exists_separated_subset_intLInf n r S hS_card
    let F_S : Set (ContactGraphicalSample (Fin d → ℤ)) :=
      {ω' | ∀ x ∈ TS, ¬ ∀ v (hv : v ∈ intLInfBall x n),
        (canonicalHarrisEnv rate
          (comapGraphicalSample (Subtype.val : ↥(intLInfBall x n : Set _) → _) ω')).HasOpenPath
          ((intLatticeGraph d).induce (intLInfBall x n : Set _)) rate 0
            ⟨x, self_mem_intLInfBall x n⟩ 1 ⟨v, hv⟩}
    have hF_meas : MeasurableSet F_S := by
      have heq : F_S = ⋂ x ∈ (TS : Set (Fin d → ℤ)),
          (⋂ v : ↥(intLInfBall x n : Set (Fin d → ℤ)),
            comapGraphicalSample (Subtype.val : ↥(intLInfBall x n : Set (Fin d → ℤ)) → _) ⁻¹'
              {ω' | (canonicalHarrisEnv rate ω').HasOpenPath
                ((intLatticeGraph d).induce (intLInfBall x n : Set (Fin d → ℤ))) rate 0
                  ⟨x, self_mem_intLInfBall x n⟩ 1 v})ᶜ := by
        ext ω'; simp [F_S]
      rw [heq]
      exact MeasurableSet.biInter (Finset.countable_toSet TS) fun x _ ↦
        (MeasurableSet.iInter fun v : ↥(intLInfBall x n : Set (Fin d → ℤ)) ↦
          (measurable_comapGraphicalSample
            (Subtype.val : ↥(intLInfBall x n : Set (Fin d → ℤ)) → Fin d → ℤ))
            (measurableSet_hasOpenPath
              ((intLatticeGraph d).induce (intLInfBall x n : Set (Fin d → ℤ)))
              rate ⟨x, self_mem_intLInfBall x n⟩ v
              measurable_const measurable_const)).compl
    have hsub_ae : E S ∩ TopC ≤ᵐ[μ]
        (pastTruncSample rate T ⁻¹' E S) ∩ (bgmeShiftSample rate T ⁻¹' F_S) := by
      filter_upwards [ae_pastTruncSample_hasOpenPath_iff (boxSubgraph d L) rate hT,
        ae_timeShiftSample_hasOpenPath_iff (boxSubgraph d (L + 2 * n + 1)) rate hT]
        with ω hpB htBig ⟨hES, hnotTop⟩
      refine ⟨?_, ?_⟩
      · change boxInfected n L rate T (pastTruncSample rate T ω) = S
        rw [← hES]
        ext v
        rw [mem_boxInfected hnL, mem_boxInfected hnL, HarrisEnv.mem_infectedSet,
          HarrisEnv.mem_infectedSet]
        exact exists_congr fun u ↦ and_congr_right fun _ ↦ hpB le_rfl
      · intro x hx hspawn
        apply hnotTop
        refine ⟨x, hS_sub (hTS_sub hx), fun v hv ↦ ?_⟩
        have hx_inf : x ∈ boxInfected n L rate T ω := hES.symm ▸ hTS_sub hx
        rw [mem_boxInfected hnL, HarrisEnv.mem_infectedSet] at hx_inf
        obtain ⟨u, hu, hpu⟩ := hx_inf
        have hpu_big : (canonicalHarrisEnv rate ω).HasOpenPath
            (boxSubgraph d (L + 2 * n + 1)) rate 0 u T x :=
          hpu.mono (boxSubgraph_mono (by omega : L ≤ L + 2 * n + 1)) le_rfl
        have hsub_ball := intLInfBall_subset_bigBall_of_mem_ball (n := n) (hS_sub (hTS_sub hx))
        have hpx_ts : (canonicalHarrisEnv rate (bgmeShiftSample rate T ω)).HasOpenPath
            (boxSubgraph d (L + 2 * n + 1)) rate 0 x 1 v :=
          hasOpenPath_boxSubgraph_of_induce hsub_ball (hspawn v (Finset.mem_coe.mp hv))
        have hpx_ω : (canonicalHarrisEnv rate ω).HasOpenPath
            (boxSubgraph d (L + 2 * n + 1)) rate T x (T + 1) v := by
          simpa only [add_zero] using (htBig (s₁ := 0) (s₂ := 1) le_rfl).mp hpx_ts
        exact (HarrisEnv.mem_infectedSet ..).mpr ⟨u, hu, hpu_big.trans hpx_ω⟩
    have hE_ae : (pastTruncSample rate T ⁻¹' E S) =ᵐ[μ] E S := by
      filter_upwards [ae_pastTruncSample_hasOpenPath_iff (boxSubgraph d L) rate hT] with ω hpB
      simp only [Set.mem_preimage, E, Set.mem_ofPred_eq]
      have heq : boxInfected n L rate T (pastTruncSample rate T ω) = boxInfected n L rate T ω := by
        ext v
        rw [mem_boxInfected hnL, mem_boxInfected hnL, HarrisEnv.mem_infectedSet,
          HarrisEnv.mem_infectedSet]
        exact exists_congr fun u ↦ and_congr_right fun _ ↦ hpB le_rfl
      rw [heq]
    have hind : μ.real ((pastTruncSample rate T ⁻¹' E S) ∩ (bgmeShiftSample rate T ⁻¹' F_S)) =
        μ.real (pastTruncSample rate T ⁻¹' E S) * μ.real (bgmeShiftSample rate T ⁻¹' F_S) := by
      rw [measureReal_def,
        (indepFun_pastTruncSample_timeShiftSample (V := Fin d → ℤ)
          rate T).measure_inter_preimage_eq_mul _ _ (hE_meas S) hF_meas,
        ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have hts_eq : μ.real (bgmeShiftSample rate T ⁻¹' F_S) = μ.real F_S := by
      rw [measureReal_def, (bgasurePreserving_timeShiftSample rate T).measure_preimage
        hF_meas.nullMeasurableSet, ← measureReal_def]
    have hF_le : μ.real F_S ≤ (1 - spawnBoxProb d n rate) ^ r := by
      simpa only [hTS_card] using contactGraphicalMeasure_real_exists_spawn_of_disjoint n TS
        hTS_disj hr
    calc μ.real (E S ∩ TopC)
        ≤ μ.real ((pastTruncSample rate T ⁻¹' E S) ∩ (bgmeShiftSample rate T ⁻¹' F_S)) :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub_ae)
      _ = μ.real (pastTruncSample rate T ⁻¹' E S) * μ.real (bgmeShiftSample rate T ⁻¹' F_S) :=
          hind
      _ = μ.real (E S) * μ.real F_S := by rw [measureReal_congr hE_ae, hts_eq]
      _ ≤ μ.real (E S) * (1 - spawnBoxProb d n rate) ^ r :=
          mul_le_mul_of_nonneg_left hF_le measureReal_nonneg
  have hsum_le_one : ∑ S ∈ P_big, μ.real (E S) ≤ 1 := by
    rw [← measureReal_biUnion_finset hdisj_E fun S _ ↦ hE_meas S]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
  have hpow_nn : 0 ≤ (1 - spawnBoxProb d n rate) ^ r := by
    have hle1 : spawnBoxProb d n rate ≤ 1 := by
      rw [spawnBoxProb_def]
      have h1 : Real.exp (-(((2 * n + 1) ^ d : ℕ) : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) ((2 * n + 1) ^ d)])
      have h2 : (1 - Real.exp (-rate / ((2 * d * n + 1 : ℕ) : ℝ))) ^ ((2 * n + 1) ^ d) ≤ 1 :=
        pow_le_one₀ (by
          have : -rate / ((2 * d * n + 1 : ℕ) : ℝ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
          linarith [Real.exp_le_one_iff.mpr this])
          (by linarith [Real.exp_pos (-rate / ((2 * d * n + 1 : ℕ) : ℝ))])
      calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (by
              have : -rate / ((2 * d * n + 1 : ℕ) : ℝ) ≤ 0 :=
                div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
              exact pow_nonneg (by linarith [Real.exp_le_one_iff.mpr this]) _) zero_le_one
        _ = 1 := one_mul 1
    exact pow_nonneg (sub_nonneg.mpr hle1) r
  calc μ.real ({ω | r * (4 * n + 1) ^ d ≤ (boxInfected n L rate T ω).card} ∩ TopC)
      = ∑ S ∈ P_big, μ.real (E S ∩ TopC) := hsum_eq
    _ ≤ ∑ S ∈ P_big, μ.real (E S) * (1 - spawnBoxProb d n rate) ^ r :=
        Finset.sum_le_sum hterm
    _ = (∑ S ∈ P_big, μ.real (E S)) * (1 - spawnBoxProb d n rate) ^ r :=
        (Finset.sum_mul ..).symm
    _ ≤ 1 * (1 - spawnBoxProb d n rate) ^ r := mul_le_mul_of_nonneg_right hsum_le_one hpow_nn
    _ = (1 - spawnBoxProb d n rate) ^ r := one_mul _

private lemma linear_le_one_sub_exp {rate x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - Real.exp (-rate)) * x ≤ 1 - Real.exp (-rate * x) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-rate))
    (sub_nonneg.mpr hx1) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have heq : x * (-rate) = -rate * x := by ring
  rw [heq] at hconv
  linarith

private lemma hasOpenPath_bot_iff {V : Type*} (env : HarrisEnv V) (rate s₁ s₂ : ℝ) (u v : V) :
    env.HasOpenPath (⊥ : SimpleGraph V) rate s₁ u s₂ v ↔
      u = v ∧ s₁ ≤ s₂ ∧ env.IsRecoveryFree u s₁ s₂ := by
  constructor
  · intro hp
    induction hp with
    | residence hle hf => exact ⟨rfl, hle, hf⟩
    | arrowStep _ _ _ ha _ _ => exact False.elim ha.1
  · rintro ⟨rfl, hle, hf⟩
    exact .residence hle hf

private lemma isSortedDisjointIntervals_mono {a b : ℝ} (hab : a ≤ b) :
    ∀ {L : List (ℝ × ℝ)}, IsSortedDisjointIntervals b L → IsSortedDisjointIntervals a L
  | [], _ => trivial
  | _ :: _, ⟨h1, h2, h3⟩ => ⟨hab.trans h1, h2, h3⟩

/-- `comapGraphicalSample` commutes with `pastTruncSample`. -/
theorem comapGraphicalSample_pastTruncSample {V W : Type*} (f : V → W) (rate t : ℝ)
    (ω : ContactGraphicalSample W) :
    comapGraphicalSample f (pastTruncSample rate t ω) =
      pastTruncSample rate t (comapGraphicalSample f ω) := by
  funext idx; rcases idx with v | ⟨u, v⟩ <;> rfl

/-- `comapGraphicalSample` commutes with `bgmeShiftSample`. -/
theorem comapGraphicalSample_timeShiftSample {V W : Type*} (f : V → W) (rate t : ℝ)
    (ω : ContactGraphicalSample W) :
    comapGraphicalSample f (bgmeShiftSample rate t ω) =
      bgmeShiftSample rate t (comapGraphicalSample f ω) := by
  funext idx; rcases idx with v | ⟨u, v⟩ <;> rfl

/-- **Outward Side Spawning Bound**: if `boxSideOcc n L rate T ≥ M`, then failing to produce a
fully infected outward `n`-ball centered in `boxSideFaces d n L` at some integer time `k + 2`
(`k < ⌈T⌉₊`) has probability at most
`exp (-c_side * M)` with explicit positive constant `c_side`. -/
theorem boxSide_spawn_failure_le {d : ℕ} (hd : 1 ≤ d) {n L : ℕ} (hnL : n ≤ L) (hL : 1 ≤ L)
    {rate T M : ℝ} (hr : 0 < rate) (hT : 0 ≤ T) :
    let c_side : ℝ :=
      (1 - Real.exp (-rate)) * Real.exp (-1) * spawnBoxProb d n rate /
        ((2 * (2 * d * (2 * n + 1) ^ d) : ℕ) : ℝ)
    (contactGraphicalMeasure (Fin d → ℤ)).real
      ({ω | M ≤ boxSideOcc n L rate T ω} ∩ (boxSideEvent d n L rate T)ᶜ) ≤
      Real.exp (-c_side * M) := by
  classical
  intro c_side
  let μ := contactGraphicalMeasure (Fin d → ℤ)
  let I_in : Set (ContactStreamIndex (Fin d → ℤ)) := (ballStreams (0 : Fin d → ℤ) L : Set _)
  let μI := Measure.infinitePi (fun _ : I_in ↦ poissonStreamMeasure)
  let μIc := Measure.infinitePi (fun _ : (I_inᶜ : Set _) ↦ poissonStreamMeasure)
  have hA_meas : MeasurableSet
      {ω : ContactGraphicalSample (Fin d → ℤ) | M ≤ boxSideOcc n L rate T ω} :=
    (measurable_boxSideOcc n L rate T) measurableSet_Ici
  have hE_meas : MeasurableSet (boxSideEvent d n L rate T)ᶜ :=
    (measurableSet_boxSideEvent d n L rate T).compl
  have hA_in : ∀ ω₁ ω₂ : ContactGraphicalSample (Fin d → ℤ),
      (∀ i ∈ I_in, ω₁ i = ω₂ i) →
      (M ≤ boxSideOcc n L rate T ω₁ ↔ M ≤ boxSideOcc n L rate T ω₂) := by
    intro ω₁ ω₂ h
    rw [boxSideOcc_congr_ballStreams hnL rate T fun i hi ↦ h i (Finset.mem_coe.mpr hi)]
  refine measureReal_in_out_le I_in hA_meas hE_meas hA_in (Real.exp_pos _).le ?_
  -- Almost every ω_in has finite box arrivals on [0, T].
  have hfin_in : ∀ᵐ ω_in ∂μI,
      HasFiniteBoxArrivals d L rate T (joinSample I_in (ω_in, fun _ _ ↦ 0)) := by
    have hmp : MeasurePreserving (fun (ω : ContactGraphicalSample (Fin d → ℤ)) (i : I_in) ↦ ω i.1)
        μ μI := by
      rw [show μ = Measure.infinitePi (fun _ ↦ poissonStreamMeasure) from
        contactGraphicalMeasure_def _]
      exact measurePreserving_restrict_infinitePi I_in
    have hm : Measurable (fun ω_in ↦ joinSample I_in (ω_in, fun _ _ ↦ 0)) :=
      (measurable_joinSample I_in).comp (measurable_id.prodMk measurable_const)
    rw [← hmp.map_eq]
    refine (ae_map_iff hmp.measurable.aemeasurable
      (hm (measurableSet_hasFiniteBoxArrivals d L rate T))).mpr ?_
    filter_upwards [ae_hasFiniteBoxArrivals L hr T] with ω hfin
    refine ⟨fun v hv ↦ ?_, fun x hx y hy ↦ ?_⟩
    · obtain ⟨N, hN⟩ := hfin.1 v hv
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [recoveryArrival_def, joinSample_of_mem (I := I_in) (fun i ↦ ω i.1, fun _ _ ↦ 0)
        (Finset.mem_coe.mpr ((mem_ballStreams (idx := .inl v)).mpr hv))]
      exact hN k hk
    · obtain ⟨N, hN⟩ := hfin.2 x hx y hy
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [joinSample_of_mem (I := I_in) (fun i ↦ ω i.1, fun _ _ ↦ 0)
        (Finset.mem_coe.mpr ((mem_ballStreams (idx := .inr (x, y))).mpr ⟨hx, hy⟩))]
      exact hN k hk
  filter_upwards [hfin_in] with ω_in hfin hAω
  let η : ContactGraphicalSample (Fin d → ℤ) := joinSample I_in (ω_in, fun _ _ ↦ 0)
  have hM_le : M ≤ boxSideOcc n L rate T η := hAω (fun _ _ ↦ 0)
  -- Decompose boxSideOcc into unit slices and pigeonhole over (OutwardColor, parity).
  let occ (u : Fin d → ℤ) (k : ℕ) : ℝ :=
    boxOccInterval n L rate (k : ℝ) (min ((k : ℝ) + 1) T) u η
  have hsum_occ : ∑ p ∈ boxBoundary d L ×ˢ Finset.range ⌈T⌉₊, occ p.1 p.2 =
      boxSideOcc n L rate T η := by
    rw [Finset.sum_product]
    rw [boxSideOcc_def]
    exact Finset.sum_congr rfl fun u _ ↦ sum_boxOccInterval_unitSlices hnL hT u hfin
  let col : (Fin d → ℤ) × ℕ → OutwardColor d n × Fin 2 :=
    fun p ↦ (outwardColor hd n L p.1, ⟨p.2 % 2, Nat.mod_lt _ two_pos⟩)
  let C_col : ℕ := 2 * (2 * d * (2 * n + 1) ^ d)
  have hcard_col : Fintype.card (OutwardColor d n × Fin 2) = C_col := by
    rw [Fintype.card_prod, card_outwardColor, Fintype.card_fin]
    simp only [C_col]; ring
  have hC_pos : (0 : ℝ) < (C_col : ℝ) := by
    have : 0 < C_col := by
      have : 0 < (2 * n + 1) ^ d := pow_pos (by omega) d
      have : 0 < 2 * d := by omega
      exact Nat.mul_pos two_pos (Nat.mul_pos ‹_› ‹_›)
    exact_mod_cast this
  have hex_col : ∃ c : OutwardColor d n × Fin 2,
      M / (C_col : ℝ) ≤
        ∑ p ∈ (boxBoundary d L ×ˢ Finset.range ⌈T⌉₊).filter (fun p ↦ col p = c), occ p.1 p.2 := by
    by_contra hnot
    push Not at hnot
    have htot := Finset.sum_fiberwise_of_maps_to (s := boxBoundary d L ×ˢ Finset.range ⌈T⌉₊)
      (t := Finset.univ) (g := col) (f := fun p ↦ occ p.1 p.2) (fun _ _ ↦ Finset.mem_univ _)
    have hlt : ∑ c : OutwardColor d n × Fin 2,
        ∑ p ∈ (boxBoundary d L ×ˢ Finset.range ⌈T⌉₊).filter (fun p ↦ col p = c), occ p.1 p.2 <
        ∑ _c : OutwardColor d n × Fin 2, M / (C_col : ℝ) := by
      have hne : (Finset.univ : Finset (OutwardColor d n × Fin 2)).Nonempty := by
        rw [Finset.univ_nonempty_iff]
        have : 0 < Fintype.card (OutwardColor d n × Fin 2) := by
          rw [hcard_col]; exact_mod_cast hC_pos
        exact Fintype.card_pos_iff.mp this
      exact Finset.sum_lt_sum_of_nonempty hne fun c _ ↦ hnot c
    rw [htot, hsum_occ, Finset.sum_const, Finset.card_univ, hcard_col, nsmul_eq_mul,
      mul_div_cancel₀ M hC_pos.ne'] at hlt
    linarith
  obtain ⟨⟨c₀, p₀⟩, hc₀⟩ := hex_col
  let U : Finset (Fin d → ℤ) := (boxBoundary d L).filter fun u ↦ outwardColor hd n L u = c₀
  let Kset : Finset ℕ := (Finset.range ⌈T⌉₊).filter fun k ↦ k % 2 = p₀.1
  have hfilter_prod :
      (boxBoundary d L ×ˢ Finset.range ⌈T⌉₊).filter (fun p ↦ col p = (c₀, p₀)) = U ×ˢ Kset := by
    ext ⟨u, k⟩
    simp only [U, Kset, col, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq, Fin.ext_iff]
    tauto
  have hsum_UK : M / (C_col : ℝ) ≤ ∑ k ∈ Kset, ∑ u ∈ U, occ u k := by
    rw [hfilter_prod, Finset.sum_product_right] at hc₀
    exact hc₀
  -- Extract sorted interval decompositions for every (u, k).
  have hk_lt_T (k : ℕ) (hk : k ∈ Finset.range ⌈T⌉₊) : (k : ℝ) ≤ T := by
    have hk' : k < ⌈T⌉₊ := Finset.mem_range.mp hk
    by_contra hgt; push Not at hgt
    have : ⌈T⌉₊ ≤ k := Nat.ceil_le.mpr hgt.le
    omega
  have hint_uk (u : Fin d → ℤ) (k : ℕ) :
      ∃ (E : Finset ℝ) (I : List (ℝ × ℝ)),
        (k ∈ Kset → IsSortedDisjointIntervals (k : ℝ) I ∧
          (∀ p ∈ I, (k : ℝ) ≤ p.1 ∧ p.2 ≤ min ((k : ℝ) + 1) T) ∧
          occ u k = (I.map fun p ↦ p.2 - p.1).sum ∧
          (∀ τ ∈ Set.Ioc (k : ℝ) (min ((k : ℝ) + 1) T), τ ∉ E →
            (u ∈ boxInfected n L rate τ η ↔ ∃ p ∈ I, τ ∈ Set.Ioc p.1 p.2))) := by
    by_cases hk : k ∈ Kset
    · have hk_le : (k : ℝ) ≤ min ((k : ℝ) + 1) T :=
        le_min (by linarith) (hk_lt_T k (Finset.mem_filter.mp hk).1)
      have hfin_k : HasFiniteBoxArrivals d L rate (min ((k : ℝ) + 1) T) η :=
        ⟨fun v hv ↦ let ⟨N, hN⟩ := hfin.1 v hv;
          ⟨N, fun m hm ↦ (min_le_right _ _).trans_lt (hN m hm)⟩,
         fun x hx y hy ↦ let ⟨N, hN⟩ := hfin.2 x hx y hy;
          ⟨N, fun m hm ↦ (min_le_right _ _).trans_lt (hN m hm)⟩⟩
      obtain ⟨E, I, h1, h2, h3, h4⟩ :=
        exists_sortedIntervals_boxOccInterval hnL (Nat.cast_nonneg k) hk_le u hfin_k
      exact ⟨E, I, fun _ ↦ ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨∅, [], fun h ↦ absurd h hk⟩
  choose Euk Iuk huk_spec using hint_uk
  -- Define deterministic outward-spawning events on [k, k + 2].
  let ArrowEv (u : Fin d → ℤ) (k : ℕ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | ∃ m : ℕ, streamArrival rate m (ω (.inr (u, outwardNeighbor hd L u))) ∉ Euk u k ∧
      ∃ p ∈ Iuk u k, streamArrival rate m (ω (.inr (u, outwardNeighbor hd L u))) ∈ Set.Ioc p.1 p.2}
  let HoldEv (u : Fin d → ℤ) (k : ℕ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | (canonicalHarrisEnv rate ω).HasOpenPath (⊥ : SimpleGraph (Fin d → ℤ)) rate
      (k : ℝ) (outwardNeighbor hd L u) ((k : ℝ) + 1) (outwardNeighbor hd L u)}
  let SpawnEv' (u : Fin d → ℤ) (k : ℕ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | ∀ (_hu : u ∈ boxBoundary d L), ∀ v (hv : v ∈ intLInfBall (outwardCenter hd n L u) n),
      (canonicalHarrisEnv rate (comapGraphicalSample
        (Subtype.val : ↥(intLInfBall (outwardCenter hd n L u) n : Set _) → _) ω)).HasOpenPath
        ((intLatticeGraph d).induce (intLInfBall (outwardCenter hd n L u) n : Set _)) rate
        ((k : ℝ) + 1) ⟨outwardNeighbor hd L u, outwardNeighbor_mem_outwardBall hd n L u⟩
        ((k : ℝ) + 2) ⟨v, hv⟩}
  let SliceEv (u : Fin d → ℤ) (k : ℕ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    ArrowEv u k ∩ HoldEv u k ∩ SpawnEv' u k
  have hArrow_meas (u : Fin d → ℤ) (k : ℕ) : MeasurableSet (ArrowEv u k) := by
    have heq : ArrowEv u k = ⋃ m : ℕ,
        (((streamArrival rate m ∘ fun ω : ContactGraphicalSample (Fin d → ℤ) ↦
          ω (.inr (u, outwardNeighbor hd L u))) ⁻¹' (Euk u k : Set ℝ))ᶜ ∩
        ⋃ p ∈ ((Iuk u k).toFinset : Set (ℝ × ℝ)),
          (streamArrival rate m ∘ fun ω : ContactGraphicalSample (Fin d → ℤ) ↦
            ω (.inr (u, outwardNeighbor hd L u))) ⁻¹' Set.Ioc p.1 p.2) := by
      ext ω
      simp only [ArrowEv, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage,
        Function.comp_apply, Finset.mem_coe, List.mem_toFinset, Set.mem_ofPred_eq, exists_prop]
    rw [heq]
    refine MeasurableSet.iUnion fun m ↦ MeasurableSet.inter ?_ ?_
    · exact (((measurable_streamArrival rate m).comp (measurable_pi_apply _))
        (Finset.measurableSet (Euk u k))).compl
    · exact MeasurableSet.biUnion (Finset.countable_toSet (Iuk u k).toFinset) fun p _ ↦
        ((measurable_streamArrival rate m).comp (measurable_pi_apply _)) measurableSet_Ioc
  have hHold_meas (u : Fin d → ℤ) (k : ℕ) : MeasurableSet (HoldEv u k) :=
    measurableSet_hasOpenPath (⊥ : SimpleGraph (Fin d → ℤ)) rate
      (outwardNeighbor hd L u) (outwardNeighbor hd L u) measurable_const measurable_const
  have hSpawn_meas (u : Fin d → ℤ) (k : ℕ) : MeasurableSet (SpawnEv' u k) := by
    by_cases hu : u ∈ boxBoundary d L
    · have heq : SpawnEv' u k =
          ⋂ v : ↥(intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ)),
            comapGraphicalSample
              (Subtype.val : ↥(intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ)) → _) ⁻¹'
              {ω' | (canonicalHarrisEnv rate ω').HasOpenPath
                ((intLatticeGraph d).induce
                  (intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ))) rate
                ((k : ℝ) + 1) ⟨outwardNeighbor hd L u, outwardNeighbor_mem_outwardBall hd n L u⟩
                ((k : ℝ) + 2) v} := by
        ext ω
        simp only [SpawnEv', Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, Subtype.forall,
          Finset.mem_coe, hu, true_imp_iff]
      rw [heq]
      exact MeasurableSet.iInter
        fun v : ↥(intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ)) ↦
          (measurable_comapGraphicalSample
            (Subtype.val : ↥(intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ)) → _))
            (measurableSet_hasOpenPath
              ((intLatticeGraph d).induce
                (intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ)))
              rate ⟨outwardNeighbor hd L u, outwardNeighbor_mem_outwardBall hd n L u⟩ v
              measurable_const measurable_const)
    · have heq : SpawnEv' u k = Set.univ := by
        ext ω
        simp only [SpawnEv', Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact fun h ↦ absurd h hu
      rw [heq]; exact MeasurableSet.univ
  have hSlice_meas (u : Fin d → ℤ) (k : ℕ) : MeasurableSet (SliceEv u k) :=
    ((hArrow_meas u k).inter (hHold_meas u k)).inter (hSpawn_meas u k)
  let F_k (k : ℕ) : Set (ContactGraphicalSample (Fin d → ℤ)) := ⋂ u ∈ (U : Set _), (SliceEv u k)ᶜ
  have hFk_meas (k : ℕ) : MeasurableSet (F_k k) :=
    MeasurableSet.biInter (Finset.countable_toSet U) fun u _ ↦ (hSlice_meas u k).compl
  let F_all : Set (ContactGraphicalSample (Fin d → ℤ)) := ⋂ k ∈ (Kset : Set _), F_k k
  have hFall_meas : MeasurableSet F_all :=
    MeasurableSet.biInter (Finset.countable_toSet Kset) fun k _ ↦ hFk_meas k
  -- Step A: Every ω_out with joinSample ∈ (boxSideEvent)ᶜ satisfies joinSample ∈ F_all.
  have hE_sub_F : {ω_out | joinSample I_in (ω_in, ω_out) ∈ (boxSideEvent d n L rate T)ᶜ} ⊆
      {ω_out | joinSample I_in (ω_in, ω_out) ∈ F_all} := by
    intro ω_out hnotSide
    simp only [F_all, F_k, Set.mem_iInter, Finset.mem_coe, Set.mem_compl_iff, Set.mem_ofPred_eq]
    intro k hk u hu ⟨⟨hArr, hHold⟩, hSp⟩
    apply hnotSide
    have hu_bnd : u ∈ boxBoundary d L := (Finset.mem_filter.mp hu).1
    have hk_rng : k ∈ Finset.range ⌈T⌉₊ := (Finset.mem_filter.mp hk).1
    refine ⟨k, hk_rng, outwardCenter hd n L u, outwardCenter_mem_boxSideFaces hd n hL hu_bnd, ?_⟩
    set ω := joinSample I_in (ω_in, ω_out)
    obtain ⟨m, hm_notE, p, hpI, hm_Ioc⟩ := hArr
    set τ := streamArrival rate m (ω (.inr (u, outwardNeighbor hd L u)))
    have hp_bd := (huk_spec u k hk).2.1 p hpI
    have hτ_Ioc : τ ∈ Set.Ioc (k : ℝ) (min ((k : ℝ) + 1) T) :=
      ⟨lt_of_le_of_lt hp_bd.1 hm_Ioc.1, hm_Ioc.2.trans hp_bd.2⟩
    have hu_inf_η : u ∈ boxInfected n L rate τ η :=
      ((huk_spec u k hk).2.2.2 τ hτ_Ioc hm_notE).mpr ⟨p, hpI, hm_Ioc⟩
    have hu_inf_ω : u ∈ boxInfected n L rate τ ω := by
      have hcongr := boxInfected_congr_ballStreams hnL rate τ (ω₁ := η) (ω₂ := ω)
        fun idx hidx ↦ by
          have h1 := joinSample_of_mem (ω_in, fun _ _ ↦ 0) (Finset.mem_coe.mpr hidx)
          have h2 := joinSample_of_mem (ω_in, ω_out) (Finset.mem_coe.mpr hidx)
          exact h1.trans h2.symm
      rwa [← hcongr]
    rw [mem_boxInfected hnL, HarrisEnv.mem_infectedSet] at hu_inf_ω
    obtain ⟨u0, hu0, hpu⟩ := hu_inf_ω
    have hpu_big : (canonicalHarrisEnv rate ω).HasOpenPath
        (boxSubgraph d (L + 2 * n + 1)) rate 0 u0 τ u :=
      hpu.mono (boxSubgraph_mono (by omega : L ≤ L + 2 * n + 1)) le_rfl
    have hu_big : u ∈ intLInfBall (0 : Fin d → ℤ) (L + 2 * n + 1) :=
      mem_intLInfBall.mpr ((mem_boxBoundary.mp hu_bnd).le.trans (by omega))
    have hw_big : outwardNeighbor hd L u ∈ intLInfBall (0 : Fin d → ℤ) (L + 2 * n + 1) :=
      outwardBall_subset_bigBall hd n hL hu_bnd (outwardNeighbor_mem_outwardBall hd n L u)
    have ha_uw : (canonicalHarrisEnv rate ω).HasActiveArrow
        (boxSubgraph d (L + 2 * n + 1)) rate u (outwardNeighbor hd L u) τ := by
      rw [hasActiveArrow_canonicalHarrisEnv_iff]
      exact ⟨⟨hu_big, hw_big, outwardNeighbor_adj hd L u⟩, hr, m, rfl⟩
    have hrf_w : (canonicalHarrisEnv rate ω).IsRecoveryFree (outwardNeighbor hd L u) τ
        ((k : ℝ) + 1) := by
      have hrf_k := ((hasOpenPath_bot_iff _ _ _ _ _ _).mp hHold).2.2
      rw [HarrisEnv.isRecoveryFree_iff] at hrf_k ⊢
      intro s hs hmem
      exact hrf_k s ⟨hτ_Ioc.1.le.trans hs.1, hs.2⟩ hmem
    have hrf_u : (canonicalHarrisEnv rate ω).IsRecoveryFree u τ τ := by
      rw [HarrisEnv.isRecoveryFree_iff]
      intro s hs hmem
      have hst : s = τ := le_antisymm hs.2 hs.1
      exact hpu_big.not_mem_recoveries_right (hst ▸ hmem)
    have hτ_le_k1 : τ ≤ (k : ℝ) + 1 := hτ_Ioc.2.trans (min_le_left _ _)
    have hp_w1 : (canonicalHarrisEnv rate ω).HasOpenPath
        (boxSubgraph d (L + 2 * n + 1)) rate 0 u0 ((k : ℝ) + 1) (outwardNeighbor hd L u) :=
      hpu_big.trans (.arrowStep le_rfl hτ_le_k1 hrf_u ha_uw (.residence hτ_le_k1 hrf_w))
    intro v hv
    have hv_ball : v ∈ intLInfBall (outwardCenter hd n L u) n := Finset.mem_coe.mp hv
    have hpw_v : (canonicalHarrisEnv rate ω).HasOpenPath
        (boxSubgraph d (L + 2 * n + 1)) rate ((k : ℝ) + 1) (outwardNeighbor hd L u)
        ((k : ℝ) + 2) v :=
      hasOpenPath_boxSubgraph_of_induce (outwardBall_subset_bigBall hd n hL hu_bnd)
        (hSp hu_bnd v hv_ball)
    exact (HarrisEnv.mem_infectedSet ..).mpr ⟨u0, hu0, hp_w1.trans hpw_v⟩
  -- Step B: F_all depends only on I_inᶜ, so μIc-section equals μ.real F_all.
  have hSlice_coord (u : Fin d → ℤ) (_hu : u ∈ U) (k : ℕ) :
      ∀ ω₁ ω₂ : ContactGraphicalSample (Fin d → ℤ),
        (∀ idx ∈ outwardStreams hd n L u, ω₁ idx = ω₂ idx) →
        (ω₁ ∈ SliceEv u k ↔ ω₂ ∈ SliceEv u k) := by
    intro ω₁ ω₂ hagree
    have harr_iff : ω₁ ∈ ArrowEv u k ↔ ω₂ ∈ ArrowEv u k := by
      have heq := hagree (.inr (u, outwardNeighbor hd L u)) (Finset.mem_insert_self _ _)
      simp only [ArrowEv, Set.mem_ofPred_eq, heq]
    have hhold_iff : ω₁ ∈ HoldEv u k ↔ ω₂ ∈ HoldEv u k := by
      have hw_mem : (.inl (outwardNeighbor hd L u) : ContactStreamIndex _) ∈
          outwardStreams hd n L u :=
        Finset.mem_insert_of_mem
          ((mem_ballStreams (idx := .inl (outwardNeighbor hd L u))).mpr
            (outwardNeighbor_mem_outwardBall hd n L u))
      have heq := hagree (.inl (outwardNeighbor hd L u)) hw_mem
      simp only [HoldEv, Set.mem_ofPred_eq, hasOpenPath_bot_iff, HarrisEnv.isRecoveryFree_iff,
        mem_recoveries_canonicalHarrisEnv_iff, recoveryArrival_def, heq]
    have hsp_iff : ω₁ ∈ SpawnEv' u k ↔ ω₂ ∈ SpawnEv' u k := by
      have hcomap :
          comapGraphicalSample
            (Subtype.val : ↥(intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ)) → _) ω₁ =
          comapGraphicalSample
            (Subtype.val : ↥(intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ)) → _) ω₂ := by
        funext idx
        rcases idx with x | ⟨a, b⟩
        · exact hagree (.inl x.1)
            (Finset.mem_insert_of_mem ((mem_ballStreams (idx := .inl x.1)).mpr x.2))
        · exact hagree (.inr (a.1, b.1))
            (Finset.mem_insert_of_mem ((mem_ballStreams (idx := .inr (a.1, b.1))).mpr ⟨a.2, b.2⟩))
      simp only [SpawnEv', Set.mem_ofPred_eq, hcomap]
    exact (harr_iff.and hhold_iff).and hsp_iff
  have hFall_indep : ∀ ω₁ ω₂ : ContactGraphicalSample (Fin d → ℤ),
      (∀ idx ∉ I_in, ω₁ idx = ω₂ idx) → (ω₁ ∈ F_all ↔ ω₂ ∈ F_all) := by
    intro ω₁ ω₂ hagree
    simp only [F_all, F_k, Set.mem_iInter, Finset.mem_coe, Set.mem_compl_iff]
    refine forall₂_congr fun k _ ↦ forall₂_congr fun u hu ↦ not_congr ?_
    have hu_bnd : u ∈ boxBoundary d L := (Finset.mem_filter.mp hu).1
    exact hSlice_coord u hu k ω₁ ω₂ fun idx hidx ↦ hagree idx (fun hmem ↦
      Finset.disjoint_left.mp (outwardStreams_disjoint_ballStreams hd n hL hu_bnd) hidx hmem)
  have hsec_eq : μIc.real {ω_out | joinSample I_in (ω_in, ω_out) ∈ F_all} = μ.real F_all := by
    rw [measureReal_def, measure_joinSample_section_eq I_in ω_in hFall_meas hFall_indep,
      ← measureReal_def]
  -- Step C: Factor μ.real F_all across time slices k ∈ Kset (same parity ⇒ spacing ≥ 2).
  have htime_prod : ∀ S : Finset ℕ, S ⊆ Kset →
      μ.real (⋂ k ∈ (S : Set ℕ), F_k k) = ∏ k ∈ S, μ.real (F_k k) := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hSK
      by_cases hSne : S.Nonempty
      · let kmax := S.max' hSne
        have hkmax_S : kmax ∈ S := Finset.max'_mem S hSne
        have hkmax_K : kmax ∈ Kset := hSK hkmax_S
        let S' := S.erase kmax
        have hS'_sub : S' ⊂ S := Finset.erase_ssubset hkmax_S
        have hS'_K : S' ⊆ Kset := (Finset.erase_subset _ _).trans hSK
        have hlt_all : ∀ k ∈ S', (k : ℝ) + 2 ≤ (kmax : ℝ) := by
          intro k hk
          have hkS : k ∈ S := (Finset.erase_subset _ _) hk
          have hne : k ≠ kmax := (Finset.mem_erase.mp hk).1
          have hle : k ≤ kmax := Finset.le_max' S k hkS
          have hmod1 : k % 2 = p₀.1 := (Finset.mem_filter.mp (hSK hkS)).2
          have hmod2 : kmax % 2 = p₀.1 := (Finset.mem_filter.mp hkmax_K).2
          have : k + 2 ≤ kmax := by omega
          exact_mod_cast this
        -- Past event ⋂ k ∈ S', F_k k depends only on [0, kmax].
        let PastEv := ⋂ k ∈ (S' : Set ℕ), F_k k
        have hPast_meas : MeasurableSet PastEv :=
          MeasurableSet.biInter (Finset.countable_toSet S') fun k _ ↦ hFk_meas k
        have hPast_ae : PastEv =ᵐ[μ] pastTruncSample rate (kmax : ℝ) ⁻¹' PastEv := by
          have hSlice_pt (k : ℕ) (hk : k ∈ S') (u : Fin d → ℤ) (_hu : u ∈ U) :
              SliceEv u k =ᵐ[μ] pastTruncSample rate (kmax : ℝ) ⁻¹' SliceEv u k := by
            have hk_le : (k : ℝ) + 2 ≤ (kmax : ℝ) := hlt_all k hk
            have hmp_arr : MeasurePreserving
                (fun ω : ContactGraphicalSample (Fin d → ℤ) ↦ ω (.inr (u, outwardNeighbor hd L u)))
                μ poissonStreamMeasure := by
              rw [show μ = Measure.infinitePi (fun _ ↦ poissonStreamMeasure) from
                contactGraphicalMeasure_def _]
              exact measurePreserving_eval_infinitePi (fun _ ↦ poissonStreamMeasure)
                (.inr (u, outwardNeighbor hd L u) : ContactStreamIndex (Fin d → ℤ))
            have hArr_ae : ArrowEv u k =ᵐ[μ] pastTruncSample rate (kmax : ℝ) ⁻¹' ArrowEv u k := by
              filter_upwards [hmp_arr.quasiMeasurePreserving.ae
                (ae_pastTruncStream_arrivals_iff hr (Nat.cast_nonneg kmax))] with ω hω
              simp only [Set.mem_preimage, ArrowEv, Set.mem_ofPred_eq, pastTruncSample_def,
                streamClockRate_inr]
              constructor
              · rintro ⟨m, hnotE, p, hpI, hIoc⟩
                have hp2 :
                    streamArrival rate m (ω (.inr (u, outwardNeighbor hd L u))) ≤ (kmax : ℝ) :=
                  hIoc.2.trans (((huk_spec u k (hS'_K hk)).2.1 p hpI).2.trans
                    ((min_le_left _ _).trans (by linarith)))
                obtain ⟨m', hm'⟩ := (hω _ hp2).mpr ⟨m, rfl⟩
                exact ⟨m', hm'.symm ▸ hnotE, p, hpI, hm'.symm ▸ hIoc⟩
              · rintro ⟨m, hnotE, p, hpI, hIoc⟩
                have hp2 : streamArrival rate m (pastTruncStream
                    (Real.toNNReal rate * Real.toNNReal (kmax : ℝ))
                    (ω (.inr (u, outwardNeighbor hd L u)))) ≤ (kmax : ℝ) :=
                  hIoc.2.trans (((huk_spec u k (hS'_K hk)).2.1 p hpI).2.trans
                    ((min_le_left _ _).trans (by linarith)))
                obtain ⟨m', hm'⟩ := (hω _ hp2).mp ⟨m, rfl⟩
                exact ⟨m', hm'.symm ▸ hnotE, p, hpI, hm'.symm ▸ hIoc⟩
            have hHold_ae : HoldEv u k =ᵐ[μ] pastTruncSample rate (kmax : ℝ) ⁻¹' HoldEv u k := by
              filter_upwards [ae_pastTruncSample_hasOpenPath_iff (⊥ : SimpleGraph (Fin d → ℤ))
                rate (Nat.cast_nonneg kmax)] with ω hp
              simp only [Set.mem_preimage, HoldEv, Set.mem_ofPred_eq]
              exact (hp (by linarith : (k : ℝ) + 1 ≤ (kmax : ℝ))).symm
            have hSpawn_ae :
                SpawnEv' u k =ᵐ[μ] pastTruncSample rate (kmax : ℝ) ⁻¹' SpawnEv' u k := by
              have hmp_sub := measurePreserving_comapGraphicalSample
                (Subtype.val_injective (p := fun x ↦
                  x ∈ (intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ))))
              filter_upwards [hmp_sub.quasiMeasurePreserving.ae
                (ae_pastTruncSample_hasOpenPath_iff
                  ((intLatticeGraph d).induce
                    (intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ)))
                  rate (Nat.cast_nonneg kmax))] with ω hp
              simp only [Set.mem_preimage, SpawnEv', Set.mem_ofPred_eq,
                comapGraphicalSample_pastTruncSample]
              exact forall_congr' fun _ ↦ forall₂_congr fun v hv ↦ (hp hk_le).symm
            exact (hArr_ae.inter hHold_ae).inter hSpawn_ae
          have hall : ∀ᵐ ω ∂μ, ∀ k ∈ S', ∀ u ∈ U,
              (ω ∈ SliceEv u k ↔ pastTruncSample rate (kmax : ℝ) ω ∈ SliceEv u k) :=
            (ae_ball_iff (Finset.countable_toSet S')).mpr fun k hk ↦
              (ae_ball_iff (Finset.countable_toSet U)).mpr fun u hu ↦ hSlice_pt k hk u hu
          filter_upwards [hall] with ω hω
          simp only [PastEv, F_k, Set.mem_preimage, Set.mem_iInter, Finset.mem_coe,
            Set.mem_compl_iff]
          exact forall₂_congr fun k hk ↦ forall₂_congr fun u hu ↦ not_congr (hω k hk u hu)
        -- Future event F_k kmax depends only on [kmax, kmax + 2] via bgmeShiftSample rate kmax.
        let Arrow0 (u : Fin d → ℤ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
          {ω | ∃ m : ℕ, (kmax : ℝ) + streamArrival rate m (ω (.inr (u, outwardNeighbor hd L u))) ∉
              Euk u kmax ∧
            ∃ p ∈ Iuk u kmax,
              (kmax : ℝ) + streamArrival rate m (ω (.inr (u, outwardNeighbor hd L u))) ∈
                Set.Ioc p.1 p.2}
        let Hold0 (u : Fin d → ℤ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
          {ω | (canonicalHarrisEnv rate ω).HasOpenPath (⊥ : SimpleGraph (Fin d → ℤ)) rate
            0 (outwardNeighbor hd L u) 1 (outwardNeighbor hd L u)}
        let Spawn0 (u : Fin d → ℤ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
          {ω | ∀ (_hu : u ∈ boxBoundary d L), ∀ v (hv : v ∈ intLInfBall (outwardCenter hd n L u) n),
            (canonicalHarrisEnv rate (comapGraphicalSample
              (Subtype.val :
                ↥(intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ)) → _) ω)).HasOpenPath
              ((intLatticeGraph d).induce
                (intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ))) rate
              1 ⟨outwardNeighbor hd L u, outwardNeighbor_mem_outwardBall hd n L u⟩
              2 ⟨v, hv⟩}
        let F0 : Set (ContactGraphicalSample (Fin d → ℤ)) :=
          ⋂ u ∈ (U : Set _), (Arrow0 u ∩ Hold0 u ∩ Spawn0 u)ᶜ
        have hF0_meas : MeasurableSet F0 := by
          refine MeasurableSet.biInter (Finset.countable_toSet U) fun u _ ↦ MeasurableSet.compl ?_
          have h1 : MeasurableSet (Arrow0 u) := by
            have heq : Arrow0 u = ⋃ m : ℕ,
                (((fun ω : ContactGraphicalSample (Fin d → ℤ) ↦
                  (kmax : ℝ) + streamArrival rate m (ω (.inr (u, outwardNeighbor hd L u)))) ⁻¹'
                  (Euk u kmax : Set ℝ))ᶜ ∩
                ⋃ p ∈ ((Iuk u kmax).toFinset : Set (ℝ × ℝ)),
                  (fun ω : ContactGraphicalSample (Fin d → ℤ) ↦
                    (kmax : ℝ) + streamArrival rate m (ω (.inr (u, outwardNeighbor hd L u)))) ⁻¹'
                    Set.Ioc p.1 p.2) := by
              ext ω
              simp only [Arrow0, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff,
                Set.mem_preimage, Finset.mem_coe, List.mem_toFinset, Set.mem_ofPred_eq, exists_prop]
            rw [heq]
            refine MeasurableSet.iUnion fun m ↦ MeasurableSet.inter ?_ ?_
            · exact ((measurable_const.add ((measurable_streamArrival rate m).comp
                (measurable_pi_apply _))) (Finset.measurableSet (Euk u kmax))).compl
            · exact MeasurableSet.biUnion (Finset.countable_toSet (Iuk u kmax).toFinset) fun p _ ↦
                (measurable_const.add ((measurable_streamArrival rate m).comp
                  (measurable_pi_apply _))) measurableSet_Ioc
          have h2 : MeasurableSet (Hold0 u) :=
            measurableSet_hasOpenPath (⊥ : SimpleGraph (Fin d → ℤ)) rate
              (outwardNeighbor hd L u) (outwardNeighbor hd L u) measurable_const measurable_const
          have h3 : MeasurableSet (Spawn0 u) := by
            by_cases hu : u ∈ boxBoundary d L
            · have heq : Spawn0 u =
                  ⋂ v : ↥(intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ)),
                    comapGraphicalSample
                      (Subtype.val :
                        ↥(intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ)) → _) ⁻¹'
                      {ω' | (canonicalHarrisEnv rate ω').HasOpenPath
                        ((intLatticeGraph d).induce
                          (intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ)))
                        rate 1 ⟨outwardNeighbor hd L u, outwardNeighbor_mem_outwardBall hd n L u⟩
                        2 v} := by
                ext ω
                simp only [Spawn0, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq,
                  Subtype.forall, Finset.mem_coe, hu, true_imp_iff]
              rw [heq]
              exact MeasurableSet.iInter
                fun v : ↥(intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ)) ↦
                  (measurable_comapGraphicalSample
                    (Subtype.val :
                      ↥(intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ)) → _))
                    (measurableSet_hasOpenPath
                      ((intLatticeGraph d).induce
                        (intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ)))
                      rate ⟨outwardNeighbor hd L u, outwardNeighbor_mem_outwardBall hd n L u⟩ v
                      measurable_const measurable_const)
            · have heq : Spawn0 u = Set.univ := by
                ext ω
                simp only [Spawn0, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
                exact fun h ↦ absurd h hu
              rw [heq]; exact MeasurableSet.univ
          exact (h1.inter h2).inter h3
        have hFkmax_ae : F_k kmax =ᵐ[μ] bgmeShiftSample rate (kmax : ℝ) ⁻¹' F0 := by
          have hSlice_ts (u : Fin d → ℤ) (_hu : u ∈ U) :
              SliceEv u kmax =ᵐ[μ]
                bgmeShiftSample rate (kmax : ℝ) ⁻¹' (Arrow0 u ∩ Hold0 u ∩ Spawn0 u) := by
            have hArr_ae : ArrowEv u kmax =ᵐ[μ]
                bgmeShiftSample rate (kmax : ℝ) ⁻¹' Arrow0 u := by
              have hpos_ts : ∀ᵐ ω ∂μ, ∀ m : ℕ,
                  0 ≤ streamArrival rate m
                    (bgmeShiftSample rate (kmax : ℝ) ω (.inr (u, outwardNeighbor hd L u))) :=
                Eventually.of_forall fun ω m ↦ by
                  simp only [streamArrival_def, hr, ↓reduceIte]
                  exact div_nonneg (streamPartialSum_nonneg _ _) hr.le
              filter_upwards [ae_timeShiftSample_arrowArrival_iff hr (Nat.cast_nonneg kmax),
                hpos_ts] with ω hts hnn
              simp only [Set.mem_preimage, ArrowEv, Arrow0, Set.mem_ofPred_eq]
              constructor
              · rintro ⟨m, hnotE, p, hpI, hIoc⟩
                have hp1 : (kmax : ℝ) ≤ p.1 := ((huk_spec u kmax hkmax_K).2.1 p hpI).1
                have hdiff_nn : 0 ≤ streamArrival rate m (ω (.inr (u, outwardNeighbor hd L u))) -
                    (kmax : ℝ) := by linarith [hIoc.1]
                obtain ⟨m', hm'⟩ := (hts (u, outwardNeighbor hd L u) hdiff_nn).mpr
                  ⟨m, by ring⟩
                refine ⟨m', ?_, p, hpI, ?_⟩ <;> simpa [hm']
              · rintro ⟨m, hnotE, p, hpI, hIoc⟩
                obtain ⟨m', hm'⟩ := (hts (u, outwardNeighbor hd L u) (hnn m)).mp ⟨m, rfl⟩
                exact ⟨m', hm'.symm ▸ hnotE, p, hpI, hm'.symm ▸ hIoc⟩
            have hHold_ae : HoldEv u kmax =ᵐ[μ]
                bgmeShiftSample rate (kmax : ℝ) ⁻¹' Hold0 u := by
              filter_upwards [ae_timeShiftSample_hasOpenPath_iff (⊥ : SimpleGraph (Fin d → ℤ))
                rate (Nat.cast_nonneg kmax)] with ω hp
              simp only [Set.mem_preimage, HoldEv, Hold0, Set.mem_ofPred_eq]
              simpa only [add_zero] using (hp (s₁ := 0) (s₂ := 1) le_rfl).symm
            have hSpawn_ae : SpawnEv' u kmax =ᵐ[μ]
                bgmeShiftSample rate (kmax : ℝ) ⁻¹' Spawn0 u := by
              have hmp_sub := measurePreserving_comapGraphicalSample
                (Subtype.val_injective (p := fun x ↦
                  x ∈ (intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ))))
              filter_upwards [hmp_sub.quasiMeasurePreserving.ae
                (ae_timeShiftSample_hasOpenPath_iff
                  ((intLatticeGraph d).induce
                    (intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ)))
                  rate (Nat.cast_nonneg kmax))] with ω hp
              simp only [Set.mem_preimage, SpawnEv', Spawn0, Set.mem_ofPred_eq,
                comapGraphicalSample_timeShiftSample]
              exact forall_congr' fun _ ↦ forall₂_congr fun v hv ↦
                (hp (s₁ := 1) (s₂ := 2) zero_le_one).symm
            exact (hArr_ae.inter hHold_ae).inter hSpawn_ae
          have hall : ∀ᵐ ω ∂μ, ∀ u ∈ U,
              (ω ∈ SliceEv u kmax ↔
                bgmeShiftSample rate (kmax : ℝ) ω ∈ Arrow0 u ∩ Hold0 u ∩ Spawn0 u) :=
            (ae_ball_iff (Finset.countable_toSet U)).mpr fun u hu ↦ hSlice_ts u hu
          filter_upwards [hall] with ω hω
          simp only [F_k, F0, Set.mem_preimage, Set.mem_iInter, Finset.mem_coe, Set.mem_compl_iff]
          exact forall₂_congr fun u hu ↦ not_congr (hω u hu)
        have hsplit : (⋂ k ∈ (S : Set ℕ), F_k k) = PastEv ∩ F_k kmax := by
          ext ω
          simp only [PastEv, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_coe, S',
            Finset.mem_erase]
          constructor
          · intro h; exact ⟨fun k hk ↦ h k hk.2, h kmax hkmax_S⟩
          · rintro ⟨h1, h2⟩ k hk
            by_cases hkeq : k = kmax
            · exact hkeq ▸ h2
            · exact h1 k ⟨hkeq, hk⟩
        have hind : μ.real ((pastTruncSample rate (kmax : ℝ) ⁻¹' PastEv) ∩
            (bgmeShiftSample rate (kmax : ℝ) ⁻¹' F0)) =
            μ.real (pastTruncSample rate (kmax : ℝ) ⁻¹' PastEv) *
            μ.real (bgmeShiftSample rate (kmax : ℝ) ⁻¹' F0) := by
          rw [measureReal_def,
            (indepFun_pastTruncSample_timeShiftSample (V := Fin d → ℤ)
              rate (kmax : ℝ)).measure_inter_preimage_eq_mul _ _ hPast_meas hF0_meas,
            ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
        have hS_prod :
            ∏ k ∈ S, μ.real (F_k k) = (∏ k ∈ S', μ.real (F_k k)) * μ.real (F_k kmax) := by
          rw [← Finset.mul_prod_erase S _ hkmax_S, mul_comm]
        calc μ.real (⋂ k ∈ (S : Set ℕ), F_k k)
            = μ.real (PastEv ∩ F_k kmax) := by rw [hsplit]
          _ = μ.real ((pastTruncSample rate (kmax : ℝ) ⁻¹' PastEv) ∩
                (bgmeShiftSample rate (kmax : ℝ) ⁻¹' F0)) :=
              measureReal_congr (hPast_ae.inter hFkmax_ae)
          _ = μ.real (pastTruncSample rate (kmax : ℝ) ⁻¹' PastEv) *
                μ.real (bgmeShiftSample rate (kmax : ℝ) ⁻¹' F0) := hind
          _ = μ.real PastEv * μ.real (F_k kmax) := by
              rw [← measureReal_congr hPast_ae, ← measureReal_congr hFkmax_ae]
          _ = (∏ k ∈ S', μ.real (F_k k)) * μ.real (F_k kmax) := by rw [ih S' hS'_sub hS'_K]
          _ = ∏ k ∈ S, μ.real (F_k k) := hS_prod.symm
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp [measureReal_def]
  -- Step D: For each k ∈ Kset, factor μ.real (F_k k) across disjoint u ∈ U.
  have hspace_prod (k : ℕ) : μ.real (F_k k) = ∏ u ∈ U, (1 - μ.real (SliceEv u k)) := by
    have hdisj_U : Pairwise (Function.onFun Disjoint fun u : ↥U ↦
        (outwardStreams hd n L u.1 : Set (ContactStreamIndex (Fin d → ℤ)))) := by
      intro u₁ u₂ hne
      have hne' : u₁.1 ≠ u₂.1 := fun h ↦ hne (Subtype.ext h)
      have hu₁ := Finset.mem_filter.mp u₁.2
      have hu₂ := Finset.mem_filter.mp u₂.2
      exact Finset.disjoint_coe.mpr (outwardStreams_disjoint_of_outwardColor_eq hd n hL
        hu₁.1 hu₂.1 hne' (hu₁.2.trans hu₂.2.symm))
    have hEq : F_k k = ⋂ u ∈ (Finset.univ : Finset ↥U), (SliceEv u.1 k)ᶜ := by
      ext ω; simp [F_k]
    rw [hEq, measureReal_iInter_compl_eq_prod_of_disjoint_coords
      (s := (Finset.univ : Finset ↥U))
      (coord := fun u : ↥U ↦ outwardStreams hd n L u.1)
      (E := fun u : ↥U ↦ SliceEv u.1 k) hdisj_U
      (fun u _ ↦ hSlice_meas u.1 k)
      (fun u _ ↦ by
        let coordU : Set (ContactStreamIndex (Fin d → ℤ)) := (outwardStreams hd n L u.1 : Set _)
        let extU (x : coordU → ℕ → ℝ) : ContactGraphicalSample (Fin d → ℤ) :=
          joinSample coordU (x, fun _ _ ↦ 0)
        refine ⟨extU ⁻¹' (SliceEv u.1 k)ᶜ,
          ((measurable_joinSample coordU).comp (measurable_id.prodMk measurable_const))
            (hSlice_meas u.1 k).compl, ?_⟩
        ext ω
        simp only [Set.mem_preimage, Set.mem_compl_iff]
        exact not_congr (hSlice_coord u.1 u.2 k ω _ fun idx hidx ↦
          (joinSample_of_mem (I := coordU) (fun i ↦ ω i.1, fun _ _ ↦ 0)
            (Finset.mem_coe.mpr hidx)).symm))]
    exact Finset.prod_coe_sort U fun u ↦ 1 - μ.real (SliceEv u k)
  -- Step E: Lower bound μ.real (SliceEv u k) ≥ c_unit * occ u k for u ∈ U, k ∈ Kset.
  let c_unit : ℝ := (1 - Real.exp (-rate)) * Real.exp (-1) * spawnBoxProb d n rate
  have hSlice_ge (k : ℕ) (hk : k ∈ Kset) (u : Fin d → ℤ) (hu : u ∈ U) :
      c_unit * occ u k ≤ μ.real (SliceEv u k) := by
    have hu_bnd : u ∈ boxBoundary d L := (Finset.mem_filter.mp hu).1
    let Spawn01 : Set (ContactGraphicalSample (Fin d → ℤ)) :=
      {ω | ∀ v (hv : v ∈ intLInfBall (outwardCenter hd n L u) n),
        (canonicalHarrisEnv rate (comapGraphicalSample
          (Subtype.val :
            ↥(intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ)) → _) ω)).HasOpenPath
          ((intLatticeGraph d).induce
            (intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ))) rate
          0 ⟨outwardNeighbor hd L u, outwardNeighbor_mem_outwardBall hd n L u⟩
          1 ⟨v, hv⟩}
    have hSp01_meas : MeasurableSet Spawn01 := by
      have heq : Spawn01 =
          ⋂ v : ↥(intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ)),
            comapGraphicalSample
              (Subtype.val :
                ↥(intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ)) → _) ⁻¹'
              {ω' | (canonicalHarrisEnv rate ω').HasOpenPath
                ((intLatticeGraph d).induce
                  (intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ)))
                rate 0 ⟨outwardNeighbor hd L u, outwardNeighbor_mem_outwardBall hd n L u⟩
                1 v} := by
        ext ω
        simp only [Spawn01, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, Subtype.forall,
          Finset.mem_coe]
      rw [heq]
      exact MeasurableSet.iInter
        fun v : ↥(intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ)) ↦
          (measurable_comapGraphicalSample
            (Subtype.val :
              ↥(intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ)) → _))
            (measurableSet_hasOpenPath
              ((intLatticeGraph d).induce
                (intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ)))
              rate ⟨outwardNeighbor hd L u, outwardNeighbor_mem_outwardBall hd n L u⟩ v
              measurable_const measurable_const)
    have hAH_ae : ArrowEv u k ∩ HoldEv u k =ᵐ[μ]
        pastTruncSample rate ((k : ℝ) + 1) ⁻¹' (ArrowEv u k ∩ HoldEv u k) := by
      have hmp_arr : MeasurePreserving
          (fun ω : ContactGraphicalSample (Fin d → ℤ) ↦ ω (.inr (u, outwardNeighbor hd L u)))
          μ poissonStreamMeasure := by
        rw [show μ = Measure.infinitePi (fun _ ↦ poissonStreamMeasure) from
          contactGraphicalMeasure_def _]
        exact measurePreserving_eval_infinitePi (fun _ ↦ poissonStreamMeasure)
          (.inr (u, outwardNeighbor hd L u) : ContactStreamIndex (Fin d → ℤ))
      have hA_ae : ArrowEv u k =ᵐ[μ] pastTruncSample rate ((k : ℝ) + 1) ⁻¹' ArrowEv u k := by
        filter_upwards [hmp_arr.quasiMeasurePreserving.ae
          (ae_pastTruncStream_arrivals_iff hr (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1))] with ω hω
        simp only [Set.mem_preimage, ArrowEv, Set.mem_ofPred_eq, pastTruncSample_def,
          streamClockRate_inr]
        constructor
        · rintro ⟨m, hnotE, p, hpI, hIoc⟩
          have hp2 : streamArrival rate m (ω (.inr (u, outwardNeighbor hd L u))) ≤ (k : ℝ) + 1 :=
            hIoc.2.trans (((huk_spec u k hk).2.1 p hpI).2.trans (min_le_left _ _))
          obtain ⟨m', hm'⟩ := (hω _ hp2).mpr ⟨m, rfl⟩
          exact ⟨m', hm'.symm ▸ hnotE, p, hpI, hm'.symm ▸ hIoc⟩
        · rintro ⟨m, hnotE, p, hpI, hIoc⟩
          have hp2 : streamArrival rate m (pastTruncStream
              (Real.toNNReal rate * Real.toNNReal ((k : ℝ) + 1))
              (ω (.inr (u, outwardNeighbor hd L u)))) ≤ (k : ℝ) + 1 :=
            hIoc.2.trans (((huk_spec u k hk).2.1 p hpI).2.trans (min_le_left _ _))
          obtain ⟨m', hm'⟩ := (hω _ hp2).mp ⟨m, rfl⟩
          exact ⟨m', hm'.symm ▸ hnotE, p, hpI, hm'.symm ▸ hIoc⟩
      have hH_ae : HoldEv u k =ᵐ[μ] pastTruncSample rate ((k : ℝ) + 1) ⁻¹' HoldEv u k := by
        filter_upwards [ae_pastTruncSample_hasOpenPath_iff (⊥ : SimpleGraph (Fin d → ℤ))
          rate (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)] with ω hp
        simp only [Set.mem_preimage, HoldEv, Set.mem_ofPred_eq]
        exact (hp le_rfl).symm
      exact hA_ae.inter hH_ae
    have hSp_ae : SpawnEv' u k =ᵐ[μ] bgmeShiftSample rate ((k : ℝ) + 1) ⁻¹' Spawn01 := by
      have hmp_sub := measurePreserving_comapGraphicalSample
        (Subtype.val_injective (p := fun x ↦
          x ∈ (intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ))))
      filter_upwards [hmp_sub.quasiMeasurePreserving.ae
        (ae_timeShiftSample_hasOpenPath_iff
          ((intLatticeGraph d).induce
            (intLInfBall (outwardCenter hd n L u) n : Set (Fin d → ℤ)))
          rate (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1))] with ω hp
      simp only [Set.mem_preimage, SpawnEv', Spawn01, Set.mem_ofPred_eq,
        comapGraphicalSample_timeShiftSample]
      constructor
      · intro h v hv
        have h' := h hu_bnd v hv
        rw [show (k : ℝ) + 1 = (k : ℝ) + 1 + 0 by ring,
            show (k : ℝ) + 2 = (k : ℝ) + 1 + 1 by ring] at h'
        exact (hp le_rfl).mpr h'
      · intro h _ v hv
        have := (hp (s₁ := 0) (s₂ := 1) le_rfl).mp (h v hv)
        rwa [add_zero, show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring] at this
    have hind : μ.real ((pastTruncSample rate ((k : ℝ) + 1) ⁻¹' (ArrowEv u k ∩ HoldEv u k)) ∩
        (bgmeShiftSample rate ((k : ℝ) + 1) ⁻¹' Spawn01)) =
        μ.real (pastTruncSample rate ((k : ℝ) + 1) ⁻¹' (ArrowEv u k ∩ HoldEv u k)) *
        μ.real (bgmeShiftSample rate ((k : ℝ) + 1) ⁻¹' Spawn01) := by
      rw [measureReal_def,
        (indepFun_pastTruncSample_timeShiftSample (V := Fin d → ℤ)
          rate ((k : ℝ) + 1)).measure_inter_preimage_eq_mul _ _
          ((hArrow_meas u k).inter (hHold_meas u k)) hSp01_meas,
        ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have hts_sp : μ.real (bgmeShiftSample rate ((k : ℝ) + 1) ⁻¹' Spawn01) = μ.real Spawn01 := by
      rw [measureReal_def, (bgasurePreserving_timeShiftSample rate ((k : ℝ) + 1)).measure_preimage
        hSp01_meas.nullMeasurableSet, ← measureReal_def]
    have hSlice_fac :
        μ.real (SliceEv u k) = μ.real (ArrowEv u k ∩ HoldEv u k) * μ.real Spawn01 := by
      calc μ.real (SliceEv u k)
          = μ.real ((pastTruncSample rate ((k : ℝ) + 1) ⁻¹' (ArrowEv u k ∩ HoldEv u k)) ∩
              (bgmeShiftSample rate ((k : ℝ) + 1) ⁻¹' Spawn01)) :=
            measureReal_congr (hAH_ae.inter hSp_ae)
        _ = μ.real (pastTruncSample rate ((k : ℝ) + 1) ⁻¹' (ArrowEv u k ∩ HoldEv u k)) *
              μ.real (bgmeShiftSample rate ((k : ℝ) + 1) ⁻¹' Spawn01) := hind
        _ = μ.real (ArrowEv u k ∩ HoldEv u k) * μ.real Spawn01 := by
            rw [← measureReal_congr hAH_ae, hts_sp]
    -- Factor ArrowEv u k ∩ HoldEv u k across two distinct coordinates.
    let idxA : ContactStreamIndex (Fin d → ℤ) := .inr (u, outwardNeighbor hd L u)
    let idxH : ContactStreamIndex (Fin d → ℤ) := .inl (outwardNeighbor hd L u)
    have hne_idx : idxA ≠ idxH := Sum.inr_ne_inl
    let SA : Set (ℕ → ℝ) :=
      {w | ∃ m : ℕ, streamArrival rate m w ∉ Euk u k ∧
        ∃ p ∈ Iuk u k, streamArrival rate m w ∈ Set.Ioc p.1 p.2}
    let SH : Set (ℕ → ℝ) := {w | ∀ m : ℕ, streamArrival 1 m w ∉ Set.Icc (k : ℝ) ((k : ℝ) + 1)}
    have hSA_meas : MeasurableSet SA := by
      have heq : SA = ⋃ m : ℕ, ((streamArrival rate m ⁻¹' (Euk u k : Set ℝ))ᶜ ∩
          ⋃ p ∈ ((Iuk u k).toFinset : Set (ℝ × ℝ)), streamArrival rate m ⁻¹' Set.Ioc p.1 p.2) := by
        ext w
        simp only [SA, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage,
          Finset.mem_coe, List.mem_toFinset, Set.mem_ofPred_eq, exists_prop]
      rw [heq]
      exact MeasurableSet.iUnion fun m ↦
        ((measurable_streamArrival rate m) (Finset.measurableSet _)).compl.inter
          (MeasurableSet.biUnion (Finset.countable_toSet (Iuk u k).toFinset) fun p _ ↦
            (measurable_streamArrival rate m) measurableSet_Ioc)
    have hSH_meas : MeasurableSet SH := by
      have heq : SH = ⋂ m : ℕ, (streamArrival 1 m ⁻¹' Set.Icc (k : ℝ) ((k : ℝ) + 1))ᶜ := by
        ext w; simp [SH]
      rw [heq]
      exact MeasurableSet.iInter fun m ↦ ((measurable_streamArrival 1 m) measurableSet_Icc).compl
    have hAH_pi : ArrowEv u k ∩ HoldEv u k =
        Set.pi ({idxA, idxH} : Set _) (fun idx ↦ if idx = idxA then SA else SH) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_insert_iff, Set.mem_singleton_iff,
        forall_eq_or_imp, forall_eq, ↓reduceIte, hne_idx.symm]
      refine and_congr Iff.rfl ?_
      simp only [HoldEv, SH, Set.mem_ofPred_eq, hasOpenPath_bot_iff, true_and,
        show (k : ℝ) ≤ (k : ℝ) + 1 by linarith, HarrisEnv.isRecoveryFree_iff,
        mem_recoveries_canonicalHarrisEnv_iff, recoveryArrival_def]
      constructor
      · intro h m hm; exact h _ hm ⟨m, rfl⟩
      · rintro h τ hτ ⟨m, rfl⟩; exact h m hτ
    have hAH_prod : μ.real (ArrowEv u k ∩ HoldEv u k) =
        poissonStreamMeasure.real SA * poissonStreamMeasure.real SH := by
      have hfin_pi : ({idxA, idxH} : Set _) = (({idxA, idxH} : Finset _) : Set _) := by simp
      rw [hAH_pi, hfin_pi, measureReal_def,
        show μ = Measure.infinitePi (fun _ ↦ poissonStreamMeasure) from
          contactGraphicalMeasure_def _,
        Measure.infinitePi_pi _ fun i _ ↦ by
          by_cases h : i = idxA
          · simp [h, hSA_meas]
          · simp [h, hSH_meas],
        ENNReal.toReal_prod, Finset.prod_pair hne_idx]
      simp [hne_idx.symm, measureReal_def]
    have hSH_val : poissonStreamMeasure.real SH = Real.exp (-1) := by
      have h := poissonStreamMeasure_real_noArrival_Icc one_pos (Nat.cast_nonneg k)
        (show (k : ℝ) ≤ (k : ℝ) + 1 by linarith)
      simpa [SH] using h
    have hSA_val : poissonStreamMeasure.real SA = 1 - Real.exp (-rate * occ u k) := by
      let SNo : Set (ℕ → ℝ) :=
        {w | ∀ p ∈ Iuk u k, ∀ m : ℕ, streamArrival rate m w ∉ Set.Ioc p.1 p.2}
      have hSNo_meas : MeasurableSet SNo := by
        have heq : SNo = ⋂ p ∈ ((Iuk u k).toFinset : Set (ℝ × ℝ)), ⋂ m : ℕ,
            (streamArrival rate m ⁻¹' Set.Ioc p.1 p.2)ᶜ := by
          ext w
          simp only [SNo, Set.mem_iInter, Set.mem_compl_iff, Set.mem_preimage,
            Finset.mem_coe, List.mem_toFinset, Set.mem_ofPred_eq]
        rw [heq]
        exact MeasurableSet.biInter (Finset.countable_toSet (Iuk u k).toFinset) fun p _ ↦
          MeasurableSet.iInter fun m ↦ ((measurable_streamArrival rate m) measurableSet_Ioc).compl
      have hSA_ae : SA =ᵐ[poissonStreamMeasure] SNoᶜ := by
        have hnoE :
            ∀ᵐ w ∂poissonStreamMeasure, ∀ t ∈ Euk u k, ∀ m : ℕ, streamArrival rate m w ≠ t :=
          (ae_ball_iff (Finset.countable_toSet (Euk u k))).mpr fun t _ ↦
            ae_all_iff.mpr fun m ↦ by
              simpa [ae_iff] using poissonStreamMeasure_streamArrival_eq_zero hr m t
        filter_upwards [hnoE] with w hw
        simp only [SA, SNo, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not]
        constructor
        · rintro ⟨m, _, p, hp, hIoc⟩; exact ⟨p, hp, m, hIoc⟩
        · rintro ⟨p, hp, m, hIoc⟩; exact ⟨m, fun hmem ↦ hw _ hmem m rfl, p, hp, hIoc⟩
      have hsort0 : IsSortedDisjointIntervals 0 (Iuk u k) :=
        isSortedDisjointIntervals_mono (Nat.cast_nonneg k) (huk_spec u k hk).1
      rw [measureReal_congr hSA_ae, probReal_compl_eq_one_sub hSNo_meas,
        poissonStreamMeasure_real_noArrival_sortedIoc hr (Iuk u k) hsort0,
        ← (huk_spec u k hk).2.2.1]
    have hSp01_ge : spawnBoxProb d n rate ≤ μ.real Spawn01 :=
      contactGraphicalMeasure_real_spawn_intLInfBall (outwardCenter hd n L u)
        (outwardNeighbor hd L u) n (outwardNeighbor_mem_outwardBall hd n L u) hr
    have hocc_bd : 0 ≤ occ u k ∧ occ u k ≤ 1 := by
      have hk_le : (k : ℝ) ≤ min ((k : ℝ) + 1) T :=
        le_min (by linarith) (hk_lt_T k (Finset.mem_filter.mp hk).1)
      have hb := boxOccInterval_bounds n L rate hk_le u η
      exact ⟨hb.1, hb.2.trans (by linarith [min_le_left ((k : ℝ) + 1) T])⟩
    have hlin := linear_le_one_sub_exp (rate := rate) hocc_bd.1 hocc_bd.2
    rw [hSlice_fac, hAH_prod, hSA_val, hSH_val]
    have h1 : (1 - Real.exp (-rate)) * occ u k * Real.exp (-1) ≤
        (1 - Real.exp (-rate * occ u k)) * Real.exp (-1) :=
      mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
    have h2 : ((1 - Real.exp (-rate)) * occ u k * Real.exp (-1)) * spawnBoxProb d n rate ≤
        ((1 - Real.exp (-rate * occ u k)) * Real.exp (-1)) * μ.real Spawn01 :=
      mul_le_mul h1 hSp01_ge (spawnBoxProb_pos d n hr).le
        (mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hocc_bd.1])))
          (Real.exp_pos _).le)
    calc c_unit * occ u k
        = ((1 - Real.exp (-rate)) * occ u k * Real.exp (-1)) * spawnBoxProb d n rate := by
          simp only [c_unit]; ring
      _ ≤ _ := h2
  -- Step F: Combine with 1 - x ≤ exp (-x).
  have hF_le : μ.real F_all ≤ Real.exp (-c_side * M) := by
    have hprod_le : ∏ k ∈ Kset, ∏ u ∈ U, (1 - μ.real (SliceEv u k)) ≤
        ∏ k ∈ Kset, ∏ u ∈ U, Real.exp (-(c_unit * occ u k)) := by
      refine Finset.prod_le_prod₀ (fun k _ ↦ Finset.prod_nonneg fun u _ ↦
        sub_nonneg.mpr measureReal_le_one) fun k hk ↦ ?_
      refine Finset.prod_le_prod₀ (fun u _ ↦ sub_nonneg.mpr measureReal_le_one) fun u hu ↦ ?_
      have h1 : 1 - μ.real (SliceEv u k) ≤ 1 - c_unit * occ u k :=
        sub_le_sub_left (hSlice_ge k hk u hu) 1
      exact h1.trans (by simpa [sub_eq_add_neg, add_comm] using
        Real.add_one_le_exp (-(c_unit * occ u k)))
    have hexp_eq : ∏ k ∈ Kset, ∏ u ∈ U, Real.exp (-(c_unit * occ u k)) =
        Real.exp (-c_unit * ∑ k ∈ Kset, ∑ u ∈ U, occ u k) := by
      simp_rw [← Real.exp_sum]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ by ring
    have hc_unit_nn : 0 ≤ c_unit := by
      have h1 : 0 ≤ 1 - Real.exp (-rate) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      exact mul_nonneg (mul_nonneg h1 (Real.exp_pos _).le) (spawnBoxProb_pos d n hr).le
    have hfinal_exp : -c_unit * ∑ k ∈ Kset, ∑ u ∈ U, occ u k ≤ -c_side * M := by
      have hmul := mul_le_mul_of_nonneg_left hsum_UK hc_unit_nn
      have hcs : c_side * M = c_unit * (M / (C_col : ℝ)) := by
        simp only [c_side, c_unit, C_col]; ring
      linarith
    calc μ.real F_all
        = ∏ k ∈ Kset, μ.real (F_k k) := htime_prod Kset Subset.rfl
      _ = ∏ k ∈ Kset, ∏ u ∈ U, (1 - μ.real (SliceEv u k)) :=
          Finset.prod_congr rfl fun k _ ↦ hspace_prod k
      _ ≤ ∏ k ∈ Kset, ∏ u ∈ U, Real.exp (-(c_unit * occ u k)) := hprod_le
      _ = Real.exp (-c_unit * ∑ k ∈ Kset, ∑ u ∈ U, occ u k) := hexp_eq
      _ ≤ Real.exp (-c_side * M) := Real.exp_le_exp.mpr hfinal_exp
  exact (measureReal_mono hE_sub_F).trans (hsec_eq.le.trans hF_le)

end TopAndSideSpawning

/-! ### Multi-Time FKG Dichotomy -/

section Dichotomy

/-- **Finite-Box Top/Side Dichotomy (Bezuidenhout–Grimmett 1990)**:
if the contact process on `intLatticeGraph d` ($d \ge 1$) survives globally at `rate > 0`, then for
every `δ > 0` there exist `n`, `L₁ ≥ n + 1`, and `T₁ ≥ 1` such that `ℙ(S_global(B(0, n))) > 1 - δ`
and for all `L ≥ L₁` and all `T ≥ T₁`,
`(1 - boxTopProb d n L rate (T + 1)) * (1 - boxSideProb d n L rate T) < 4 * δ`. -/
theorem exists_box_top_side_dichotomy {d : ℕ} (hd : 1 ≤ d) {rate : ℝ} (hr : 0 < rate)
    (hpos : 0 < contactThetaVert (intLatticeGraph d) rate 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n L₁ T₁ : ℕ, 1 ≤ T₁ ∧ n + 1 ≤ L₁ ∧
      1 - δ < (contactGraphicalMeasure (Fin d → ℤ)).real
        (globalSurvivalEvent (intLatticeGraph d) rate
          (intLInfBall (0 : Fin d → ℤ) n : Set (Fin d → ℤ))) ∧
      ∀ L ≥ L₁, ∀ T : ℝ, (T₁ : ℝ) ≤ T →
        (1 - boxTopProb d n L rate (T + 1)) * (1 - boxSideProb d n L rate T) < 4 * δ := by
  classical
  let μ := contactGraphicalMeasure (Fin d → ℤ)
  obtain ⟨n, hn_surv⟩ := tendsto_globalSurvivalEvent_intLInfBall hd hpos hδ
  have hsp_pos : 0 < spawnBoxProb d n rate := spawnBoxProb_pos d n hr
  have hsp_lt1 : 1 - spawnBoxProb d n rate < 1 := by linarith
  have hsp_nn : 0 ≤ 1 - spawnBoxProb d n rate := by
    rw [spawnBoxProb_def]
    have h1 : Real.exp (-(((2 * n + 1) ^ d : ℕ) : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) ((2 * n + 1) ^ d)])
    have h2 : (1 - Real.exp (-rate / ((2 * d * n + 1 : ℕ) : ℝ))) ^ ((2 * n + 1) ^ d) ≤ 1 :=
      pow_le_one₀ (by
        have : -rate / ((2 * d * n + 1 : ℕ) : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        linarith [Real.exp_le_one_iff.mpr this])
        (by linarith [Real.exp_pos (-rate / ((2 * d * n + 1 : ℕ) : ℝ))])
    have hprod : Real.exp (-(((2 * n + 1) ^ d : ℕ) : ℝ)) *
        (1 - Real.exp (-rate / ((2 * d * n + 1 : ℕ) : ℝ))) ^ ((2 * n + 1) ^ d) ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (pow_nonneg (by
            have : -rate / ((2 * d * n + 1 : ℕ) : ℝ) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
            linarith [Real.exp_le_one_iff.mpr this]) _) zero_le_one
        _ = 1 := one_mul 1
    linarith
  have htend_pow : Tendsto (fun r : ℕ ↦ (1 - spawnBoxProb d n rate) ^ r) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hsp_nn hsp_lt1
  obtain ⟨r, hr_pow⟩ := (Metric.tendsto_atTop.mp htend_pow δ hδ)
  have hr_lt : (1 - spawnBoxProb d n rate) ^ r < δ := by
    have h := hr_pow r le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hsp_nn r)] at h
  let K : ℕ := r * (4 * n + 1) ^ d
  let c_side : ℝ :=
    (1 - Real.exp (-rate)) * Real.exp (-1) * spawnBoxProb d n rate /
      ((2 * (2 * d * (2 * n + 1) ^ d) : ℕ) : ℝ)
  have hc_pos : 0 < c_side := by
    have h1 : 0 < 1 - Real.exp (-rate) := by
      linarith [Real.exp_lt_one_iff.mpr (by linarith : -rate < 0)]
    have h2 : 0 < (2 * (2 * d * (2 * n + 1) ^ d) : ℕ) :=
      Nat.mul_pos two_pos (Nat.mul_pos (by omega) (pow_pos (by omega) d))
    exact div_pos (mul_pos (mul_pos h1 (Real.exp_pos _)) hsp_pos) (by exact_mod_cast h2)
  let M : ℝ := max 0 ((Real.log (1 / δ) + 1) / c_side)
  have hM_nn : 0 ≤ M := le_max_left _ _
  have hM_exp : Real.exp (-c_side * M) < δ := by
    have h1 : (Real.log (1 / δ) + 1) / c_side ≤ M := le_max_right _ _
    have h2 : Real.log (1 / δ) + 1 ≤ c_side * M := by
      have := mul_le_mul_of_nonneg_left h1 hc_pos.le
      rwa [mul_div_cancel₀ _ hc_pos.ne'] at this
    calc Real.exp (-c_side * M)
        ≤ Real.exp (-(Real.log (1 / δ) + 1)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-Real.log (1 / δ)) * Real.exp (-1) := by
          rw [neg_add, Real.exp_add]
      _ = δ * Real.exp (-1) := by
          rw [Real.exp_neg, Real.exp_log (div_pos one_pos hδ), one_div, inv_inv]
      _ < δ * 1 := mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (by norm_num)) hδ
      _ = δ := mul_one δ
  obtain ⟨L₁, T₁, hT₁, hL₁, hlow⟩ := exists_box_lowCount_lt hd hr n K hM_nn hδ
  refine ⟨n, L₁, T₁, hT₁, hL₁, hn_surv, fun L hL T hT ↦ ?_⟩
  have hnL : n ≤ L := by omega
  have hL_pos : 1 ≤ L := by omega
  have hT_nn : 0 ≤ T := le_trans (Nat.cast_nonneg T₁) hT
  let Sglob := globalSurvivalEvent (intLatticeGraph d) rate (intLInfBall (0 : Fin d → ℤ) n : Set _)
  let TopE := boxTopEvent d n L rate (T + 1)
  let SideE := boxSideEvent d n L rate T
  -- Step 1: Union bound for ℙ(TopEᶜ ∩ SideEᶜ) < 4 * δ.
  have hjoint_lt : μ.real (TopEᶜ ∩ SideEᶜ) < 4 * δ := by
    let U₁ := Sglobᶜ
    let U₂ := Sglob ∩ {ω | (boxInfected n L rate T ω).card < K} ∩ {ω | boxSideOcc n L rate T ω < M}
    let U₃ := {ω | K ≤ (boxInfected n L rate T ω).card} ∩ TopEᶜ
    let U₄ := {ω | M ≤ boxSideOcc n L rate T ω} ∩ SideEᶜ
    have hsub : TopEᶜ ∩ SideEᶜ ⊆ U₁ ∪ U₂ ∪ U₃ ∪ U₄ := by
      intro ω ⟨hnt, hns⟩
      by_cases hg : ω ∈ Sglob
      · by_cases hc : (boxInfected n L rate T ω).card < K
        · by_cases hm : boxSideOcc n L rate T ω < M
          · exact Or.inl (Or.inl (Or.inr ⟨⟨hg, hc⟩, hm⟩))
          · exact Or.inr ⟨not_lt.mp hm, hns⟩
        · exact Or.inl (Or.inr ⟨not_lt.mp hc, hnt⟩)
      · exact Or.inl (Or.inl (Or.inl hg))
    have hb1 : μ.real U₁ < δ := by
      rw [probReal_compl_eq_one_sub (measurableSet_globalSurvivalEvent ..)]
      linarith
    have hb2 : μ.real U₂ < δ := hlow L hL T hT
    have hb3 : μ.real U₃ < δ := (boxTop_spawn_failure_le hnL hr hT_nn r).trans_lt hr_lt
    have hb4 : μ.real U₄ < δ := (boxSide_spawn_failure_le hd hnL hL_pos hr hT_nn).trans_lt hM_exp
    have hm0 : μ.real (TopEᶜ ∩ SideEᶜ) ≤ μ.real (U₁ ∪ U₂ ∪ U₃ ∪ U₄) := measureReal_mono hsub
    have hm1 : μ.real (U₁ ∪ U₂ ∪ U₃ ∪ U₄) ≤ μ.real (U₁ ∪ U₂ ∪ U₃) + μ.real U₄ :=
      measureReal_union_le _ _
    have hm2 : μ.real (U₁ ∪ U₂ ∪ U₃) ≤ μ.real (U₁ ∪ U₂) + μ.real U₃ := measureReal_union_le _ _
    have hm3 : μ.real (U₁ ∪ U₂) ≤ μ.real U₁ + μ.real U₂ := measureReal_union_le _ _
    linarith
  -- Step 2: Multi-Time FKG lower bound on ℙ(TopEᶜ ∩ SideEᶜ).
  let R := L + 2 * n + 1
  have hnR : n ≤ R := by omega
  let B := intLInfBall (0 : Fin d → ℤ) R
  let H : SimpleGraph ↥(B : Set (Fin d → ℤ)) := (intLatticeGraph d).induce (B : Set (Fin d → ℤ))
  let ts : Finset ℝ := insert (T + 1) ((Finset.range ⌈T⌉₊).image fun k : ℕ ↦ (k : ℝ) + 2)
  let l : List ℝ := ts.sort (· ≤ ·)
  let Δs : List ℝ := diffsFrom 0 l
  have hts_nn : ∀ t ∈ l, (0 : ℝ) ≤ t := by
    intro t ht
    rw [Finset.mem_sort] at ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · linarith
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht'
      positivity
  have hΔs_nn : ∀ Δ ∈ Δs, 0 ≤ Δ := diffsFrom_nonneg (ts.pairwise_sort (· ≤ ·)) hts_nn
  have hmem_l {t : ℝ} (ht : t ∈ ts) : ∃ i : Fin Δs.length, cumulativeTimes Δs i = t := by
    have htl : t ∈ l := (Finset.mem_sort (· ≤ ·)).mpr ht
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem htl
    refine ⟨⟨idx, by simpa [Δs] using hidx⟩, ?_⟩
    have h0 := add_cumulativeTimes_diffsFrom 0 l ⟨idx, by simpa [Δs] using hidx⟩
    simpa [Δs, zero_add] using h0.trans heq
  obtain ⟨iTop, hiTop⟩ := hmem_l (Finset.mem_insert_self (T + 1) _)
  have hiSide_ex (k : ℕ) (hk : k ∈ Finset.range ⌈T⌉₊) :
      ∃ i : Fin Δs.length, cumulativeTimes Δs i = (k : ℝ) + 2 :=
    hmem_l (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk))
  choose iSide hiSide using hiSide_ex
  let P_top (x : Fin Δs.length → Finset ↥(B : Set (Fin d → ℤ))) : Prop :=
    ∃ z, ∃ hz : z ∈ intLInfBall (0 : Fin d → ℤ) L, ∀ v (hv : v ∈ intLInfBall z n),
      ⟨v, Finset.mem_coe.mpr (intLInfBall_subset_bigBall_of_mem_ball hz hv)⟩ ∈ x iTop
  let P_side (x : Fin Δs.length → Finset ↥(B : Set (Fin d → ℤ))) : Prop :=
    ∃ k, ∃ hk : k ∈ Finset.range ⌈T⌉₊, ∃ z, ∃ hz : z ∈ boxSideFaces d n L,
      ∀ v (hv : v ∈ intLInfBall z n),
        ⟨v, Finset.mem_coe.mpr (intLInfBall_subset_bigBall_of_mem_boxSideFaces hz hv)⟩ ∈
          x (iSide k hk)
  let P : Bool → (Fin Δs.length → Finset ↥(B : Set (Fin d → ℤ))) → Prop
    | false => P_top
    | true => P_side
  have hP_mono : ∀ b ∈ ({false, true} : Finset Bool),
      ∀ ⦃x y⦄, x ≤ y → P b x → P b y := by
    intro b _ x y hxy hp
    cases b with
    | false =>
      obtain ⟨z, hz, hv⟩ := hp
      exact ⟨z, hz, fun v hv' ↦ hxy iTop (hv v hv')⟩
    | true =>
      obtain ⟨k, hk, z, hz, hv⟩ := hp
      exact ⟨k, hk, z, hz, fun v hv' ↦ hxy (iSide k hk) (hv v hv')⟩
  let ξ₀ : Finset ↥(B : Set (Fin d → ℤ)) := boxInducedInit hnR
  have hfkg := prod_one_sub_le_contactMultiExpect_prod_compl H rate Δs hΔs_nn
    ({false, true} : Finset Bool) P hP_mono ξ₀
  rw [Finset.prod_pair (by decide : false ≠ true)] at hfkg
  let stateOf (ω : ContactGraphicalSample (Fin d → ℤ)) :
      Fin Δs.length → Finset ↥(B : Set (Fin d → ℤ)) :=
    fun i ↦ boxInducedInfected n R rate (cumulativeTimes Δs i) ω
  have htop_iff (ω : ContactGraphicalSample (Fin d → ℤ)) : P_top (stateOf ω) ↔ ω ∈ TopE := by
    dsimp only [P_top, stateOf, TopE]
    rw [mem_boxTopEvent]
    refine exists_congr fun z ↦ ⟨fun ⟨hz, h⟩ ↦ ⟨hz, ?_⟩, fun ⟨hz, h⟩ ↦ ⟨hz, ?_⟩⟩
    · intro v hv
      have hv' : v ∈ intLInfBall z n := Finset.mem_coe.mp hv
      have hmem := h v hv'
      rw [hiTop, mem_boxInducedInfected] at hmem
      exact hmem
    · intro v hv
      rw [hiTop, mem_boxInducedInfected]
      exact h (Finset.mem_coe.mpr hv)
  have hside_iff (ω : ContactGraphicalSample (Fin d → ℤ)) : P_side (stateOf ω) ↔ ω ∈ SideE := by
    dsimp only [P_side, stateOf, SideE]
    rw [mem_boxSideEvent]
    refine exists_congr fun k ↦ ⟨fun ⟨hk, z, hz, h⟩ ↦ ⟨hk, z, hz, ?_⟩,
      fun ⟨hk, z, hz, h⟩ ↦ ⟨hk, z, hz, ?_⟩⟩
    · intro v hv
      have hv' : v ∈ intLInfBall z n := Finset.mem_coe.mp hv
      have hmem := h v hv'
      rw [hiSide k hk, mem_boxInducedInfected] at hmem
      exact hmem
    · intro v hv
      rw [hiSide k hk, mem_boxInducedInfected]
      exact h (Finset.mem_coe.mpr hv)
  have hE_top : contactMultiExpect H rate Δs (fun x ↦ if P false x then (0 : ℝ) else 1) ξ₀ =
      1 - boxTopProb d n L rate (T + 1) := by
    have hfun : (fun x ↦ if P false x then (0 : ℝ) else 1) =
        fun x ↦ if ¬ P_top x then (1 : ℝ) else 0 := by
      funext x; by_cases h : P_top x <;> simp [P, h]
    rw [hfun, boxMultiExpect_indicator_eq_measureReal hnR hr.le Δs hΔs_nn (fun x ↦ ¬ P_top x)]
    have hset : {ω | ¬ P_top (stateOf ω)} = TopEᶜ := by ext ω; simp [htop_iff]
    rw [show {ω | ¬ P_top (fun i ↦ boxInducedInfected n R rate (cumulativeTimes Δs i) ω)} =
        TopEᶜ from hset,
      probReal_compl_eq_one_sub (measurableSet_boxTopEvent d n L rate (T + 1))]
    rfl
  have hE_side : contactMultiExpect H rate Δs (fun x ↦ if P true x then (0 : ℝ) else 1) ξ₀ =
      1 - boxSideProb d n L rate T := by
    have hfun : (fun x ↦ if P true x then (0 : ℝ) else 1) =
        fun x ↦ if ¬ P_side x then (1 : ℝ) else 0 := by
      funext x; by_cases h : P_side x <;> simp [P, h]
    rw [hfun, boxMultiExpect_indicator_eq_measureReal hnR hr.le Δs hΔs_nn (fun x ↦ ¬ P_side x)]
    have hset : {ω | ¬ P_side (stateOf ω)} = SideEᶜ := by ext ω; simp [hside_iff]
    rw [show {ω | ¬ P_side (fun i ↦ boxInducedInfected n R rate (cumulativeTimes Δs i) ω)} =
        SideEᶜ from hset,
      probReal_compl_eq_one_sub (measurableSet_boxSideEvent d n L rate T)]
    rfl
  have hE_both : contactMultiExpect H rate Δs
      (fun x ↦ if ∀ b ∈ ({false, true} : Finset Bool), ¬ P b x then (1 : ℝ) else 0) ξ₀ =
      μ.real (TopEᶜ ∩ SideEᶜ) := by
    rw [boxMultiExpect_indicator_eq_measureReal hnR hr.le Δs hΔs_nn
      (fun x ↦ ∀ b ∈ ({false, true} : Finset Bool), ¬ P b x)]
    have hset : {ω | ∀ b ∈ ({false, true} : Finset Bool), ¬ P b (stateOf ω)} = TopEᶜ ∩ SideEᶜ := by
      ext ω
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, P,
        htop_iff, hside_iff, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact congrArg μ.real hset
  have hprod_le : (1 - boxTopProb d n L rate (T + 1)) * (1 - boxSideProb d n L rate T) ≤
      μ.real (TopEᶜ ∩ SideEᶜ) := by
    calc (1 - boxTopProb d n L rate (T + 1)) * (1 - boxSideProb d n L rate T)
        = contactMultiExpect H rate Δs (fun x ↦ if P false x then (0 : ℝ) else 1) ξ₀ *
          contactMultiExpect H rate Δs (fun x ↦ if P true x then (0 : ℝ) else 1) ξ₀ := by
          rw [hE_top, hE_side]
      _ ≤ contactMultiExpect H rate Δs
            (fun x ↦ if ∀ b ∈ ({false, true} : Finset Bool), ¬ P b x then (1 : ℝ) else 0) ξ₀ := by
          convert hfkg
      _ = μ.real (TopEᶜ ∩ SideEᶜ) := hE_both
  exact hprod_le.trans_lt hjoint_lt

end Dichotomy

end

end

end ProbabilityTheory
