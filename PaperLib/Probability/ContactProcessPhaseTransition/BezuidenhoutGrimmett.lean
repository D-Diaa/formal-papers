module

public import PaperLib.Probability.ContactProcessPhaseTransition.BlockPercolation
public import Mathlib.Probability.ConditionalProbability

/-!
# Bezuidenhout–Grimmett (1990) Critical Extinction and Complete Convergence on `ℤ^d`

This module completes the pure-proof under standard Lean axioms of the Bezuidenhout–Grimmett
lattice phase-transition
theorem on `SimpleGraph.intLatticeGraph d` ($d \ge 1$):

* `bezuidenhoutGrimmett_criticalExtinction`: openness of the supercritical phase yields extinction
  at criticality, `ℙ(globalSurvivalEvent (intLatticeGraph d) rate {0}) = 0` for all
  `ENNReal.ofReal rate ≤ contactCritRate (intLatticeGraph d) 0`.
* `bezuidenhoutGrimmett_supercritical_localSurvival`: coordinate-wise supercritical block steering
  and a deterministic `NoHit` recurrence yield conditional local survival probability `1` above
  `contactCritRate (intLatticeGraph d) 0`.
* `bezuidenhoutGrimmett_intLattice_phaseTransition_proof`: assembled theorem matching the exact
  target signature in `LatticeTree.lean`.
-/

open Combinatorics.Grid Finset Filter MeasureTheory Measure SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory
@[expose] public section
noncomputable section

/-! ### Part 1: Openness of Supercritical Phase and Critical Extinction -/

section CriticalExtinction

/-- **Bezuidenhout–Grimmett critical extinction**: on `SimpleGraph.intLatticeGraph d` ($d \ge 1$),
global survival from `{0}` has probability `0` for every `rate` with
`ENNReal.ofReal rate ≤ contactCritRate (intLatticeGraph d) 0`. -/
theorem bezuidenhoutGrimmett_criticalExtinction {d : ℕ} (hd : 1 ≤ d) (rate : ℝ)
    (hle : ENNReal.ofReal rate ≤ contactCritRate (intLatticeGraph d) 0) :
    (contactGraphicalMeasure (Fin d → ℤ)).real
      (globalSurvivalEvent (intLatticeGraph d) rate {0}) = 0 := by
  let μ := contactGraphicalMeasure (Fin d → ℤ)
  let G := intLatticeGraph d
  refine le_antisymm ?_ measureReal_nonneg
  by_contra hgt
  push Not at hgt
  have hpos : 0 < contactThetaVert G rate 0 := by
    rwa [← contactGraphicalMeasure_real_globalSurvivalEvent_singleton_eq]
  have hr : 0 < rate := by
    by_contra hle0
    have h0 := contactThetaVert_eq_zero_of_nonpos G (not_lt.mp hle0) 0
    linarith
  let η : ℝ := (min (1 / 32 : ℝ) ((1 / 2 : ℝ) / 32)) ^ 20 / 2
  obtain ⟨n, L, T_macro, rate', hr'_pos, hr'_lt, hL, hnL, hT, hrenorm⟩ :=
    exists_fixedTime_blockRenormalization hd hr hpos (η := η) (by dsimp only [η]; positivity)
  let v₁ : Fin d → ℤ := (2 * (L : ℤ)) • Pi.single ⟨0, hd⟩ (1 : ℤ)
  let v₂ : Fin d → ℤ := -v₁
  have hv₁ : v₁ ∈ intLInfBall (0 : Fin d → ℤ) (4 * L) := by
    rw [mem_intLInfBall, intLInfDist_le_iff]
    intro j
    by_cases hj : j = ⟨0, hd⟩
    · subst hj; simp only [v₁, Pi.zero_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        mul_one, zero_sub, Int.natAbs_neg]; omega
    · simp [v₁, hj]
  have hv₂ : v₂ ∈ intLInfBall (0 : Fin d → ℤ) (4 * L) := by
    rw [mem_intLInfBall, intLInfDist_le_iff]
    intro j
    have h1 := intLInfDist_le_iff.mp (mem_intLInfBall.mp hv₁) j
    simp only [v₂, Pi.zero_apply, Pi.neg_apply, zero_sub] at h1 ⊢; omega
  have hsep : 2 * L ≤ intLInfDist v₁ v₂ := by
    have h0 := intLInfDist_le_iff.mp (le_refl (intLInfDist v₁ v₂)) ⟨0, hd⟩
    have hlhs : (v₁ ⟨0, hd⟩ - v₂ ⟨0, hd⟩).natAbs = 4 * L := by
      simp only [v₂, v₁, Pi.neg_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        sub_neg_eq_add]
      omega
    omega
  have hchain := orientedPercolation_blockSurvival (n := n) (L := L) (T_macro := T_macro)
    hL hnL (r := rate') (γ := 1 / 2) (by norm_num) hsep (fun y hy v hv ↦ by
      have hv4 : v ∈ intLInfBall (0 : Fin d → ℤ) (4 * L) := by
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact hv₁
        · rw [Finset.mem_singleton.mp hv']; exact hv₂
      exact hrenorm rate' (Or.inl rfl) y hy v hv4)
  have hsub_glob :
      {ω | ∀ M : ℕ, ∃ f : Fin (M + 1) → ℕ × ℕ,
        f 0 = (0, 0) ∧
        (∀ m : Fin M, OrientedQuadStep (f m.castSucc) (f m.succ)) ∧
        ∀ m : Fin (M + 1), ∃ y ∈ intLInfBall (0 : Fin d → ℤ) L,
          (intLInfBall (((f m).1 : ℤ) • v₁ + ((f m).2 : ℤ) • v₂ + y) n : Set (Fin d → ℤ)) ⊆
            (canonicalHarrisEnv rate' ω).infectedSet G rate'
              (intLInfBall (0 : Fin d → ℤ) n : Set (Fin d → ℤ))
              (((m.1 * T_macro : ℕ) : ℝ))} ⊆
      globalSurvivalEvent G rate' (intLInfBall (0 : Fin d → ℤ) n : Set (Fin d → ℤ)) := by
    intro ω hω t ht
    let M : ℕ := ⌈t⌉₊
    obtain ⟨f, _, _, hballs⟩ := hω M
    obtain ⟨y, _, hinf⟩ := hballs (Fin.last M)
    let c := ((f (Fin.last M)).1 : ℤ) • v₁ + ((f (Fin.last M)).2 : ℤ) • v₂ + y
    have hc : c ∈ (canonicalHarrisEnv rate' ω).infectedSet G rate'
        (intLInfBall (0 : Fin d → ℤ) n : Set (Fin d → ℤ)) (((M * T_macro : ℕ) : ℝ)) :=
      hinf (Finset.mem_coe.mpr (self_mem_intLInfBall c n))
    obtain ⟨u, hu, hp⟩ := (HarrisEnv.mem_infectedSet ..).mp hc
    have ht_le : t ≤ ((M * T_macro : ℕ) : ℝ) := by
      have h1 : t ≤ (M : ℝ) := Nat.le_ceil t
      have h2 : M ≤ M * T_macro := Nat.le_mul_of_pos_right M (by omega)
      exact h1.trans (by exact_mod_cast h2)
    obtain ⟨w, hpw, _⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid ht ht_le).mp hp
    exact ⟨w, (HarrisEnv.mem_infectedSet ..).mpr ⟨u, hu, hpw⟩⟩
  have hhalf_le : (1 : ℝ) / 2 ≤
      μ.real (globalSurvivalEvent G rate' (intLInfBall (0 : Fin d → ℤ) n : Set (Fin d → ℤ))) :=
    (by linarith : (1 : ℝ) / 2 ≤ 1 - 1 / 2).trans (hchain.trans (measureReal_mono hsub_glob))
  have hunion :
      μ.real (globalSurvivalEvent G rate' (intLInfBall (0 : Fin d → ℤ) n : Set (Fin d → ℤ))) ≤
        ((intLInfBall (0 : Fin d → ℤ) n).card : ℝ) * contactThetaVert G rate' 0 := by
    calc μ.real (globalSurvivalEvent G rate' (intLInfBall (0 : Fin d → ℤ) n : Set (Fin d → ℤ)))
        ≤ μ.real (⋃ u ∈ intLInfBall (0 : Fin d → ℤ) n, globalSurvivalEvent G rate' {u}) :=
          measureReal_mono (globalSurvivalEvent_finset_subset_biUnion G rate' _)
            (measure_ne_top μ _)
      _ ≤ ∑ u ∈ intLInfBall (0 : Fin d → ℤ) n, μ.real (globalSurvivalEvent G rate' {u}) :=
          measureReal_biUnion_finset_le _ _
      _ = ∑ _u ∈ intLInfBall (0 : Fin d → ℤ) n, contactThetaVert G rate' 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [contactGraphicalMeasure_real_globalSurvivalEvent_singleton_eq,
            contactThetaVert_intLatticeGraph_eq]
      _ = ((intLInfBall (0 : Fin d → ℤ) n).card : ℝ) * contactThetaVert G rate' 0 := by
          simp [nsmul_eq_mul]
  have htheta'_pos : 0 < contactThetaVert G rate' 0 := by
    by_contra hle0; push Not at hle0
    have hprod : ((intLInfBall (0 : Fin d → ℤ) n).card : ℝ) * contactThetaVert G rate' 0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle0
    linarith
  have hcrit_le : contactCritRate G 0 ≤ ENNReal.ofReal rate' := by
    rw [contactCritRate_def]
    exact sInf_le ⟨rate', ⟨hr'_pos.le, htheta'_pos⟩, rfl⟩
  have hlt_enn : ENNReal.ofReal rate' < ENNReal.ofReal rate :=
    (ENNReal.ofReal_lt_ofReal_iff hr).mpr hr'_lt
  exact not_lt_of_ge (hle.trans hcrit_le) hlt_enn

end CriticalExtinction

/-! ### Part 2: Supercritical Coordinate Steering and Conditional Local Survival -/

section SupercriticalLocalSurvival

private lemma oriented_stepSum_bounds {M : ℕ} {f : Fin (M + 1) → ℕ × ℕ}
    (hf0 : f 0 = (0, 0)) (hfstep : ∀ m : Fin M, OrientedQuadStep (f m.castSucc) (f m.succ)) :
    (∀ m : Fin (M + 1), m.1 ≤ (f m).1 + 2 * (f m).2) ∧
    (∀ m : Fin M,
      (f m.succ).1 + 2 * (f m.succ).2 ≤ (f m.castSucc).1 + 2 * (f m.castSucc).2 + 2) := by
  refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
  · obtain ⟨j, hj⟩ := m
    induction j with
    | zero =>
      have : (⟨0, hj⟩ : Fin (M + 1)) = 0 := rfl
      rw [this, hf0]; simp
    | succ j ih =>
      have hst := hfstep ⟨j, by omega⟩
      have hprev := ih (by omega)
      rcases hst with h | h <;> simp only [Fin.succ_mk, Fin.castSucc_mk] at h <;>
        rw [h] <;> simp only at hprev ⊢ <;> omega
  · rcases hfstep m with h | h <;> rw [h] <;> omega

private def coordHitTime (L T_macro : ℕ) {d : ℕ} (z₀ : Fin d → ℤ) : ℕ :=
  (∑ i ∈ Finset.range d, ((intLInfDist 0 z₀ + i * L) / (2 * L) + 1) * T_macro) + 1

private lemma coord_march_bound {d n L T_macro : ℕ} (hL : 1 ≤ L) (hnL : n + 1 ≤ L)
    {rate γ : ℝ} (hγ_pos : 0 < γ)
    (hrenorm : ∀ y ∈ intLInfBall (0 : Fin d → ℤ) L, ∀ v ∈ intLInfBall (0 : Fin d → ℤ) (4 * L),
      1 - (min (1 / 32 : ℝ) (γ / 32)) ^ 20 / 2 ≤
        (contactGraphicalMeasure (Fin d → ℤ)).real
          {ω | ∃ z ∈ intLInfBall v L,
            (intLInfBall z n : Set (Fin d → ℤ)) ⊆
              (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d (9 * L)) rate
                (intLInfBall y n : Set (Fin d → ℤ)) (T_macro : ℝ)})
    (k : Fin d) (w : Fin d → ℤ) :
    let M := (w k).natAbs / (2 * L) + 1
    let W_tgt : Finset (Fin d → ℤ) :=
      (intLInfBall (0 : Fin d → ℤ) (intLInfDist 0 w + 3 * L)).filter fun w' ↦
        (w' k).natAbs ≤ 3 * L ∧ ∀ j : Fin d, j ≠ k → (w' j - w j).natAbs ≤ L
    1 - γ ≤ (contactGraphicalMeasure (Fin d → ℤ)).real
      {ω | ∃ m ∈ Finset.range (M + 1), ∃ w' ∈ W_tgt,
        (intLInfBall w' n : Set (Fin d → ℤ)) ⊆
          (canonicalHarrisEnv rate ω).infectedSet (intLatticeGraph d) rate
            (intLInfBall w n : Set (Fin d → ℤ)) (((m * T_macro : ℕ) : ℝ))} := by
  classical
  let μ := contactGraphicalMeasure (Fin d → ℤ)
  let G := intLatticeGraph d
  intro M W_tgt
  by_cases hsmall : (w k).natAbs ≤ 2 * L
  · have hw_tgt : w ∈ W_tgt := Finset.mem_filter.mpr
      ⟨mem_intLInfBall.mpr (by omega), by omega, fun j _ ↦ by simp⟩
    have hae : ∀ᵐ ω ∂μ, ω ∈ {ω | ∃ m ∈ Finset.range (M + 1), ∃ w' ∈ W_tgt,
        (intLInfBall w' n : Set (Fin d → ℤ)) ⊆
          (canonicalHarrisEnv rate ω).infectedSet G rate
            (intLInfBall w n : Set (Fin d → ℤ)) (((m * T_macro : ℕ) : ℝ))} := by
      filter_upwards [(ae_ball_iff (Finset.countable_toSet (intLInfBall w n))).mpr
        fun u _ ↦ ae_not_mem_recoveries_zero rate u] with ω hrec
      refine ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), w, hw_tgt, fun u hu ↦ ?_⟩
      simp only [zero_mul, Nat.cast_zero]
      exact (HarrisEnv.mem_infectedSet ..).mpr ⟨u, hu, .residence le_rfl
        ((HarrisEnv.isRecoveryFree_iff ..).mpr fun τ hτ ↦ by
          rw [le_antisymm hτ.2 hτ.1]; exact hrec u (Finset.mem_coe.mp hu))⟩
    have h1 : (1 : ℝ) ≤ μ.real {ω | ∃ m ∈ Finset.range (M + 1), ∃ w' ∈ W_tgt,
        (intLInfBall w' n : Set (Fin d → ℤ)) ⊆
          (canonicalHarrisEnv rate ω).infectedSet G rate
            (intLInfBall w n : Set (Fin d → ℤ)) (((m * T_macro : ℕ) : ℝ))} := by
      have hle : (μ Set.univ).toReal ≤ _ :=
        ENNReal.toReal_mono (measure_ne_top μ _)
          (measure_mono_ae (s := Set.univ) (hae.mono fun ω h _ ↦ h))
      simpa [measureReal_def, measure_univ] using hle
    linarith
  · push Not at hsmall
    let s : ℤ := if 0 ≤ w k then 1 else -1
    have hs_mul : s * w k = ((w k).natAbs : ℤ) := by
      dsimp only [s]; split_ifs with h0 <;> omega
    let v₁ : Fin d → ℤ := (-s * (2 * (L : ℤ))) • Pi.single k (1 : ℤ)
    let v₂ : Fin d → ℤ := (-s * (4 * (L : ℤ))) • Pi.single k (1 : ℤ)
    have hv₁ : v₁ ∈ intLInfBall (0 : Fin d → ℤ) (4 * L) := by
      rw [mem_intLInfBall, intLInfDist_le_iff]; intro j
      by_cases hj : j = k
      · subst hj; simp only [v₁, s, Pi.zero_apply, Pi.smul_apply, Pi.single_eq_same,
          smul_eq_mul, mul_one, zero_sub]
        split_ifs <;> omega
      · simp [v₁, hj]
    have hv₂ : v₂ ∈ intLInfBall (0 : Fin d → ℤ) (4 * L) := by
      rw [mem_intLInfBall, intLInfDist_le_iff]; intro j
      by_cases hj : j = k
      · subst hj; simp only [v₂, s, Pi.zero_apply, Pi.smul_apply, Pi.single_eq_same,
          smul_eq_mul, mul_one, zero_sub]
        split_ifs <;> omega
      · simp [v₂, hj]
    have hsep : 2 * L ≤ intLInfDist v₁ v₂ := by
      have hk0 := intLInfDist_le_iff.mp (le_refl (intLInfDist v₁ v₂)) k
      have hlhs : (v₁ k - v₂ k).natAbs = 2 * L := by
        simp only [v₁, v₂, s, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        split_ifs <;> omega
      omega
    have hchain := orientedPercolation_blockSurvival (n := n) (L := L) (T_macro := T_macro)
      hL hnL (r := rate) (γ := γ) hγ_pos hsep (fun y hy v hv ↦ by
        have hv4 : v ∈ intLInfBall (0 : Fin d → ℤ) (4 * L) := by
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact hv₁
          · rw [Finset.mem_singleton.mp hv']; exact hv₂
        exact hrenorm y hy v hv4)
    let E_at0 : Set (ContactGraphicalSample (Fin d → ℤ)) :=
      {ω | ∃ m ∈ Finset.range (M + 1), ∃ w' ∈ W_tgt,
        (intLInfBall (w' - w) n : Set (Fin d → ℤ)) ⊆
          (canonicalHarrisEnv rate ω).infectedSet G rate
            (intLInfBall (0 : Fin d → ℤ) n : Set (Fin d → ℤ)) (((m * T_macro : ℕ) : ℝ))}
    have hE0_meas : MeasurableSet E_at0 := by
      have heq : E_at0 = ⋃ m ∈ Finset.range (M + 1), ⋃ w' ∈ W_tgt,
          ⋂ u ∈ intLInfBall (w' - w) n,
            {ω | u ∈ (canonicalHarrisEnv rate ω).infectedSet G rate
              (intLInfBall (0 : Fin d → ℤ) n : Set (Fin d → ℤ)) (((m * T_macro : ℕ) : ℝ))} := by
        ext ω; simp [E_at0, Set.subset_def]
      rw [heq]
      exact MeasurableSet.biUnion (Finset.countable_toSet (Finset.range (M + 1))) fun m _ ↦
        MeasurableSet.biUnion (Finset.countable_toSet W_tgt) fun w' _ ↦
          MeasurableSet.biInter (Finset.countable_toSet (intLInfBall (w' - w) n)) fun u _ ↦
            measurableSet_mem_infectedSet G rate _ u measurable_const
    have hsub_E0 :
        {ω | ∀ N : ℕ, ∃ f : Fin (N + 1) → ℕ × ℕ,
          f 0 = (0, 0) ∧
          (∀ m : Fin N, OrientedQuadStep (f m.castSucc) (f m.succ)) ∧
          ∀ m : Fin (N + 1), ∃ y ∈ intLInfBall (0 : Fin d → ℤ) L,
            (intLInfBall (((f m).1 : ℤ) • v₁ + ((f m).2 : ℤ) • v₂ + y) n : Set (Fin d → ℤ)) ⊆
              (canonicalHarrisEnv rate ω).infectedSet G rate
                (intLInfBall (0 : Fin d → ℤ) n : Set (Fin d → ℤ))
                (((m.1 * T_macro : ℕ) : ℝ))} ⊆ E_at0 := by
      intro ω hω
      obtain ⟨f, hf0, hfstep, hballs⟩ := hω M
      obtain ⟨hge, hinc⟩ := oriented_stepSum_bounds hf0 hfstep
      let stepSum (m : Fin (M + 1)) : ℕ := (f m).1 + 2 * (f m).2
      let S_hit : Finset (Fin (M + 1)) :=
        Finset.univ.filter fun m ↦ (w k).natAbs ≤ 2 * L * stepSum m + 2 * L
      have hlast_mem : Fin.last M ∈ S_hit := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h1 : M ≤ stepSum (Fin.last M) := hge (Fin.last M)
        have h2 : (w k).natAbs < 2 * L * M := by
          dsimp only [M]
          have hdiv := Nat.lt_div_mul_add (a := (w k).natAbs) (b := 2 * L) (by omega)
          nlinarith
        nlinarith
      let m₀ : Fin (M + 1) := S_hit.min' ⟨Fin.last M, hlast_mem⟩
      have hm₀_mem : m₀ ∈ S_hit := Finset.min'_mem S_hit ⟨Fin.last M, hlast_mem⟩
      have hm₀_ne0 : m₀.1 ≠ 0 := by
        intro h0
        have hm0_eq : m₀ = 0 := Fin.ext h0
        have hcond := (Finset.mem_filter.mp (hm0_eq ▸ hm₀_mem)).2
        have hs0 : stepSum 0 = 0 := by simp [stepSum, hf0]
        rw [hs0] at hcond; omega
      have hm₀_prev : 2 * L * stepSum ⟨m₀.1 - 1, by omega⟩ + 2 * L < (w k).natAbs := by
        by_contra hle; push Not at hle
        have hmem_p : (⟨m₀.1 - 1, by omega⟩ : Fin (M + 1)) ∈ S_hit :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
        have hmin := Finset.min'_le S_hit ⟨m₀.1 - 1, by omega⟩ hmem_p
        change m₀.1 ≤ m₀.1 - 1 at hmin; omega
      have hstep_le2 : stepSum m₀ ≤ stepSum ⟨m₀.1 - 1, by omega⟩ + 2 := by
        have h1 := hinc ⟨m₀.1 - 1, by omega⟩
        have hcast : (⟨m₀.1 - 1, by omega⟩ : Fin M).succ = m₀ := Fin.ext (by simp; omega)
        simpa only [stepSum, hcast, Fin.castSucc_mk] using h1
      have hbound_hi : 2 * L * stepSum m₀ < (w k).natAbs + 2 * L := by nlinarith
      have hbound_lo : (w k).natAbs ≤ 2 * L * stepSum m₀ + 2 * L :=
        (Finset.mem_filter.mp hm₀_mem).2
      obtain ⟨y, hy, hinf⟩ := hballs m₀
      let disp : Fin d → ℤ := ((f m₀).1 : ℤ) • v₁ + ((f m₀).2 : ℤ) • v₂ + y
      let w' : Fin d → ℤ := w + disp
      have hw'_k : (w' k).natAbs ≤ 3 * L := by
        have hyk := intLInfDist_le_iff.mp (mem_intLInfBall.mp hy) k
        simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg] at hyk
        have hdisp_k : disp k = -s * (2 * (L : ℤ) * (stepSum m₀ : ℤ)) + y k := by
          simp only [disp, v₁, v₂, stepSum, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
            smul_eq_mul, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          ring
        have hmul_k : s * (w k + (-s * (2 * (L : ℤ) * (stepSum m₀ : ℤ)))) =
            ((w k).natAbs : ℤ) - 2 * (L : ℤ) * (stepSum m₀ : ℤ) := by
          have hs2 : s * s = 1 := by dsimp only [s]; split_ifs <;> norm_num
          calc s * (w k + -s * (2 * (L : ℤ) * (stepSum m₀ : ℤ)))
              = s * w k - (s * s) * (2 * (L : ℤ) * (stepSum m₀ : ℤ)) := by ring
            _ = ((w k).natAbs : ℤ) - 2 * (L : ℤ) * (stepSum m₀ : ℤ) := by
              rw [hs_mul, hs2, one_mul]
        have habs_mid : (w k + (-s * (2 * (L : ℤ) * (stepSum m₀ : ℤ)))).natAbs ≤ 2 * L := by
          have h1 : (s * (w k + (-s * (2 * (L : ℤ) * (stepSum m₀ : ℤ))))).natAbs =
              (w k + (-s * (2 * (L : ℤ) * (stepSum m₀ : ℤ)))).natAbs := by
            rw [Int.natAbs_mul]; have : s.natAbs = 1 := by dsimp only [s]; split_ifs <;> rfl
            rw [this, one_mul]
          have hmul_eq : 2 * (L : ℤ) * (stepSum m₀ : ℤ) = ((2 * L * stepSum m₀ : ℕ) : ℤ) := by
            push_cast; ring
          rw [← h1, hmul_k, hmul_eq]; omega
        have hw'_eq : w' k = (w k + (-s * (2 * (L : ℤ) * (stepSum m₀ : ℤ)))) + y k := by
          simp only [w', Pi.add_apply, hdisp_k]; ring
        rw [hw'_eq]; omega
      have hw'_other (j : Fin d) (hj : j ≠ k) : (w' j - w j).natAbs ≤ L := by
        have hyj := intLInfDist_le_iff.mp (mem_intLInfBall.mp hy) j
        simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg] at hyj
        have hdisp_j : disp j = y j := by simp [disp, v₁, v₂, hj]
        simp only [w', Pi.add_apply, add_sub_cancel_left, hdisp_j]; exact hyj
      have hw'_mem : w' ∈ W_tgt := by
        refine Finset.mem_filter.mpr ⟨mem_intLInfBall.mpr (intLInfDist_le_iff.mpr fun j ↦ ?_),
          hw'_k, hw'_other⟩
        simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg]
        by_cases hj : j = k
        · subst hj; omega
        · have hwj := intLInfDist_le_iff.mp (le_refl (intLInfDist 0 w)) j
          simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg] at hwj
          have hother := hw'_other j hj
          omega
      refine ⟨m₀.1, Finset.mem_range.mpr m₀.2, w', hw'_mem, ?_⟩
      simpa only [w', add_sub_cancel_left] using hinf
    have hE0_ge : 1 - γ ≤ μ.real E_at0 := hchain.trans (measureReal_mono hsub_E0)
    have hpre_sub : comapGraphicalSample (intLatticeTranslateIso w) ⁻¹' E_at0 ⊆
        {ω | ∃ m ∈ Finset.range (M + 1), ∃ w' ∈ W_tgt,
          (intLInfBall w' n : Set (Fin d → ℤ)) ⊆
            (canonicalHarrisEnv rate ω).infectedSet G rate
              (intLInfBall w n : Set (Fin d → ℤ)) (((m * T_macro : ℕ) : ℝ))} := by
      rintro ω ⟨m, hm, w', hw', hinf⟩
      refine ⟨m, hm, w', hw', fun u hu ↦ ?_⟩
      have hu_sh : u - w ∈ intLInfBall (w' - w) n := by
        rw [mem_intLInfBall, intLInfDist_le_iff]; intro j
        have h1 := intLInfDist_le_iff.mp (mem_intLInfBall.mp (Finset.mem_coe.mp hu)) j
        simp only [Pi.sub_apply]; omega
      obtain ⟨u₀, hu₀, hp⟩ := (HarrisEnv.mem_infectedSet ..).mp (hinf (Finset.mem_coe.mpr hu_sh))
      rw [canonicalHarrisEnv_comapGraphicalSample (intLatticeTranslateIso w) rate ω] at hp
      have hp' := hp.map_hom (intLatticeTranslateIso w).toHom
      have hu₀_tr : u₀ + w ∈ intLInfBall w n := by
        rw [mem_intLInfBall, intLInfDist_le_iff]; intro j
        have h1 := intLInfDist_le_iff.mp (mem_intLInfBall.mp (Finset.mem_coe.mp hu₀)) j
        simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg] at h1
        simp only [Pi.add_apply]; omega
      refine (HarrisEnv.mem_infectedSet ..).mpr ⟨u₀ + w, Finset.mem_coe.mpr hu₀_tr, ?_⟩
      simpa [sub_add_cancel] using hp'
    have hmp := measurePreserving_comapGraphicalSample
      (f := (intLatticeTranslateIso w : (Fin d → ℤ) → Fin d → ℤ))
      (intLatticeTranslateIso w).injective
    have hpre_eq : μ.real (comapGraphicalSample (intLatticeTranslateIso w) ⁻¹' E_at0) =
        μ.real E_at0 := by
      rw [measureReal_def, hmp.measure_preimage hE0_meas.nullMeasurableSet, ← measureReal_def]
    exact hE0_ge.trans (hpre_eq.symm.trans_le (measureReal_mono hpre_sub))

private lemma hit_origin_uniform_bound {d n L T_macro : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L)
    (hnL : n + 1 ≤ L) {rate : ℝ} (hr : 0 < rate)
    (hrenorm : ∀ y ∈ intLInfBall (0 : Fin d → ℤ) L, ∀ v ∈ intLInfBall (0 : Fin d → ℤ) (4 * L),
      1 - (min (1 / 32 : ℝ) ((1 / (2 * (d : ℝ))) / 32)) ^ 20 / 2 ≤
        (contactGraphicalMeasure (Fin d → ℤ)).real
          {ω | ∃ z ∈ intLInfBall v L,
            (intLInfBall z n : Set (Fin d → ℤ)) ⊆
              (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d (9 * L)) rate
                (intLInfBall y n : Set (Fin d → ℤ)) (T_macro : ℝ)})
    (z₀ : Fin d → ℤ) :
    (1 / 2 : ℝ) * spawnBoxProb d ((d + 2) * L) rate ≤
      (contactGraphicalMeasure (Fin d → ℤ)).real
        {ω | ∃ t ∈ Finset.range (coordHitTime L T_macro z₀ + 1),
          0 ∈ (canonicalHarrisEnv rate ω).infectedSet (intLatticeGraph d) rate
            (intLInfBall z₀ n : Set (Fin d → ℤ)) (t : ℝ)} := by
  classical
  let μ := contactGraphicalMeasure (Fin d → ℤ)
  let G := intLatticeGraph d
  let γ : ℝ := 1 / (2 * (d : ℝ))
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  let ΔT (k : ℕ) : ℕ := ((intLInfDist 0 z₀ + k * L) / (2 * L) + 1) * T_macro
  let T_cum (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, ΔT i
  let B_step (k : ℕ) : Finset (Fin d → ℤ) :=
    (intLInfBall (0 : Fin d → ℤ) (intLInfDist 0 z₀ + (k + 2) * L)).filter fun w ↦
      ∀ j : Fin d, (w j).natAbs ≤ if j.1 < k then (k + 2) * L else intLInfDist 0 z₀ + k * L
  let Reach (k : ℕ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | ∃ t ∈ Finset.range (T_cum k + 1), ∃ w ∈ B_step k,
      (intLInfBall w n : Set (Fin d → ℤ)) ⊆
        (canonicalHarrisEnv rate ω).infectedSet G rate
          (intLInfBall z₀ n : Set (Fin d → ℤ)) (t : ℝ)}
  have hReach_ge : ∀ k ≤ d, 1 - (k : ℝ) * γ ≤ μ.real (Reach k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      have hz₀_mem : z₀ ∈ B_step 0 := Finset.mem_filter.mpr
        ⟨mem_intLInfBall.mpr (by omega), fun j ↦ by
          have h1 := intLInfDist_le_iff.mp (le_refl (intLInfDist 0 z₀)) j
          simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg] at h1
          simp only [Nat.not_lt_zero, ↓reduceIte, zero_mul, add_zero]; exact h1⟩
      have hae : ∀ᵐ ω ∂μ, ω ∈ Reach 0 := by
        filter_upwards [(ae_ball_iff (Finset.countable_toSet (intLInfBall z₀ n))).mpr
          fun u _ ↦ ae_not_mem_recoveries_zero rate u] with ω hrec
        refine ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), z₀, hz₀_mem, fun u hu ↦ ?_⟩
        rw [Nat.cast_zero]
        exact (HarrisEnv.mem_infectedSet ..).mpr ⟨u, hu, .residence le_rfl
          ((HarrisEnv.isRecoveryFree_iff ..).mpr fun τ hτ ↦ by
            rw [le_antisymm hτ.2 hτ.1]; exact hrec u (Finset.mem_coe.mp hu))⟩
      have hle : (μ Set.univ).toReal ≤ (μ (Reach 0)).toReal :=
        ENNReal.toReal_mono (measure_ne_top μ _)
          (measure_mono_ae (s := Set.univ) (hae.mono fun ω h _ ↦ h))
      simpa [measureReal_def, measure_univ] using hle
    | succ k ih =>
      intro hk
      have hih := ih (by omega)
      let idx : Fin d := ⟨k, hk⟩
      let W_tgt (w : Fin d → ℤ) : Finset (Fin d → ℤ) :=
        (intLInfBall (0 : Fin d → ℤ) (intLInfDist 0 w + 3 * L)).filter fun w' ↦
          (w' idx).natAbs ≤ 3 * L ∧ ∀ j : Fin d, j ≠ idx → (w' j - w j).natAbs ≤ L
      let F_k (_ : ℕ) (w : Fin d → ℤ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
        {ω | ∃ m ∈ Finset.range ((w idx).natAbs / (2 * L) + 1 + 1), ∃ w' ∈ W_tgt w,
          (intLInfBall w' n : Set (Fin d → ℤ)) ⊆
            (canonicalHarrisEnv rate ω).infectedSet G rate
              (intLInfBall w n : Set (Fin d → ℤ)) (((m * T_macro : ℕ) : ℝ))}
      have hF_meas (t : ℕ) (_ : t ∈ Finset.range (T_cum k + 1)) (w : Fin d → ℤ)
          (_ : w ∈ B_step k) : MeasurableSet (F_k t w) := by
        have heq : F_k t w =
            ⋃ m ∈ Finset.range ((w idx).natAbs / (2 * L) + 1 + 1), ⋃ w' ∈ W_tgt w,
              ⋂ u ∈ intLInfBall w' n,
                {ω | u ∈ (canonicalHarrisEnv rate ω).infectedSet G rate
                  (intLInfBall w n : Set (Fin d → ℤ)) (((m * T_macro : ℕ) : ℝ))} := by
          ext ω; simp [F_k, Set.subset_def]
        rw [heq]
        exact MeasurableSet.biUnion
          (Finset.countable_toSet (Finset.range ((w idx).natAbs / (2 * L) + 1 + 1))) fun m _ ↦
            MeasurableSet.biUnion (Finset.countable_toSet (W_tgt w)) fun w' _ ↦
              MeasurableSet.biInter (Finset.countable_toSet (intLInfBall w' n)) fun u _ ↦
                measurableSet_mem_infectedSet G rate _ u measurable_const
      have hF_prob (t : ℕ) (_ : t ∈ Finset.range (T_cum k + 1)) (w : Fin d → ℤ)
          (_ : w ∈ B_step k) : 1 - γ ≤ μ.real (F_k t w) :=
        coord_march_bound hL hnL hγ_pos hrenorm idx w
      have hstep_k (t : ℕ) (ht : t ∈ Finset.range (T_cum k + 1)) (w : Fin d → ℤ)
          (hw : w ∈ B_step k) :
          ∀ᵐ ω ∂μ, (intLInfBall w n : Set (Fin d → ℤ)) ⊆
              (canonicalHarrisEnv rate ω).infectedSet G rate
                (intLInfBall z₀ n : Set (Fin d → ℤ)) (t : ℝ) →
            bgmeShiftSample rate (t : ℝ) ω ∈ F_k t w → ω ∈ Reach (k + 1) := by
        filter_upwards [ae_timeShiftSample_hasOpenPath_iff G rate (Nat.cast_nonneg t)]
          with ω hshift hsub hfut
        obtain ⟨m, hm, w', hw', hinf⟩ := hfut
        obtain ⟨_, hw_coords⟩ := Finset.mem_filter.mp hw
        obtain ⟨_, hw'_idx, hw'_other⟩ := Finset.mem_filter.mp hw'
        have hwk_le : (w idx).natAbs ≤ intLInfDist 0 z₀ + k * L := by
          have h1 := hw_coords idx; simp only [idx, lt_irrefl, ↓reduceIte] at h1; exact h1
        have hm_le : m * T_macro ≤ ΔT k := by
          have h1 : m ≤ (w idx).natAbs / (2 * L) + 1 :=
            Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have h2 : (w idx).natAbs / (2 * L) ≤ (intLInfDist 0 z₀ + k * L) / (2 * L) :=
            Nat.div_le_div_right hwk_le
          exact Nat.mul_le_mul_right T_macro (by omega)
        have ht_le : t + m * T_macro ≤ T_cum (k + 1) := by
          have ht1 : t ≤ T_cum k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          have hcum : T_cum (k + 1) = T_cum k + ΔT k := by
            dsimp only [T_cum]; rw [Finset.sum_range_succ]
          omega
        have hw'_B : w' ∈ B_step (k + 1) := by
          have hcoords (j : Fin d) :
              (w' j).natAbs ≤ if j.1 < k + 1 then (k + 1 + 2) * L
                else intLInfDist 0 z₀ + (k + 1) * L := by
            by_cases hjk : j = idx
            · subst hjk
              dsimp only [idx] at hw'_idx ⊢
              simp only [Nat.lt_succ_self, ↓reduceIte]
              have h3 : 3 * L ≤ (k + 1 + 2) * L := Nat.mul_le_mul_right L (by omega)
              omega
            · have hwj := hw_coords j
              have hdiff := hw'_other j hjk
              by_cases hjlt : j.1 < k
              · have hjlt' : j.1 < k + 1 := by omega
                simp only [hjlt, ↓reduceIte] at hwj
                simp only [hjlt', ↓reduceIte]
                have hadd : (k + 2) * L + L = (k + 1 + 2) * L := by ring
                omega
              · have hjne : j.1 ≠ k := fun heq ↦ hjk (Fin.ext heq)
                have hjge' : ¬ j.1 < k + 1 := by omega
                simp only [hjlt, ↓reduceIte] at hwj
                simp only [hjge', ↓reduceIte]
                have hadd : intLInfDist 0 z₀ + k * L + L = intLInfDist 0 z₀ + (k + 1) * L := by
                  ring
                omega
          refine Finset.mem_filter.mpr ⟨mem_intLInfBall.mpr (intLInfDist_le_iff.mpr fun j ↦ ?_),
            hcoords⟩
          simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg]
          have h1 := hcoords j
          split_ifs at h1
          · omega
          · have h2 : (k + 1) * L ≤ (k + 1 + 2) * L := Nat.mul_le_mul_right L (by omega)
            omega
        refine ⟨t + m * T_macro, Finset.mem_range.mpr (by omega), w', hw'_B, fun u hu ↦ ?_⟩
        obtain ⟨u₀, hu₀, hp2⟩ := (HarrisEnv.mem_infectedSet ..).mp (hinf hu)
        obtain ⟨a, ha, hp1⟩ := (HarrisEnv.mem_infectedSet ..).mp (hsub hu₀)
        have hp2' := (hshift (s₁ := 0) (s₂ := ((m * T_macro : ℕ) : ℝ)) le_rfl).mp hp2
        rw [add_zero, ← Nat.cast_add] at hp2'
        exact (HarrisEnv.mem_infectedSet ..).mpr ⟨a, ha, hp1.trans hp2'⟩
      have hch := boxSteer_chain_step G hγ_pos.le (intLInfBall z₀ n : Set (Fin d → ℤ))
        (Finset.range (T_cum k + 1)) (B_step k) F_k hF_meas hF_prob (Reach (k + 1)) hstep_k
      push_cast; linarith
  have hReach_d : (1 : ℝ) / 2 ≤ μ.real (Reach d) := by
    have h1 := hReach_ge d le_rfl
    have hdg : (d : ℝ) * γ = 1 / 2 := by
      dsimp only [γ]
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      field_simp [hd_ne]
    linarith
  let F_sp (_ : ℕ) (w : Fin d → ℤ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | 0 ∈ (canonicalHarrisEnv rate ω).infectedSet G rate {w} 1}
  have hFsp_meas (t : ℕ) (_ : t ∈ Finset.range (T_cum d + 1)) (w : Fin d → ℤ)
      (_ : w ∈ B_step d) : MeasurableSet (F_sp t w) :=
    measurableSet_mem_infectedSet G rate {w} 0 measurable_const
  have hFsp_prob (t : ℕ) (_ : t ∈ Finset.range (T_cum d + 1)) (w : Fin d → ℤ)
      (hw : w ∈ B_step d) : spawnBoxProb d ((d + 2) * L) rate ≤ μ.real (F_sp t w) := by
    have hw_ball : w ∈ intLInfBall (0 : Fin d → ℤ) ((d + 2) * L) := by
      rw [mem_intLInfBall, intLInfDist_le_iff]; intro j
      have h1 := (Finset.mem_filter.mp hw).2 j
      simp only [j.isLt, ↓reduceIte] at h1
      simpa only [Pi.zero_apply, zero_sub, Int.natAbs_neg] using h1
    have hsp := contactGraphicalMeasure_real_spawn_intLInfBall 0 w ((d + 2) * L) hw_ball hr
    refine hsp.trans (measureReal_mono fun ω hω ↦ ?_)
    have hp := hω 0 (self_mem_intLInfBall 0 ((d + 2) * L))
    rw [canonicalHarrisEnv_comapGraphicalSample
      (Subtype.val : ↥(intLInfBall (0 : Fin d → ℤ) ((d + 2) * L) : Set (Fin d → ℤ)) →
        Fin d → ℤ) rate ω] at hp
    have hp' := hp.map_hom (SimpleGraph.Embedding.induce
      (intLInfBall (0 : Fin d → ℤ) ((d + 2) * L) : Set (Fin d → ℤ))).toHom
    exact (HarrisEnv.mem_infectedSet ..).mpr ⟨w, Set.mem_singleton w, hp'⟩
  have hstep_sp (t : ℕ) (ht : t ∈ Finset.range (T_cum d + 1)) (w : Fin d → ℤ)
      (_ : w ∈ B_step d) :
      ∀ᵐ ω ∂μ, (intLInfBall w n : Set (Fin d → ℤ)) ⊆
          (canonicalHarrisEnv rate ω).infectedSet G rate
            (intLInfBall z₀ n : Set (Fin d → ℤ)) (t : ℝ) →
        bgmeShiftSample rate (t : ℝ) ω ∈ F_sp t w →
          ω ∈ {ω | ∃ s ∈ Finset.range (coordHitTime L T_macro z₀ + 1),
            0 ∈ (canonicalHarrisEnv rate ω).infectedSet G rate
              (intLInfBall z₀ n : Set (Fin d → ℤ)) (s : ℝ)} := by
    filter_upwards [ae_timeShiftSample_hasOpenPath_iff G rate (Nat.cast_nonneg t)]
      with ω hshift hsub hfut
    have ht_le : t ≤ T_cum d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    obtain ⟨w₁, hw₁, hp2⟩ := (HarrisEnv.mem_infectedSet ..).mp hfut
    rw [Set.mem_singleton_iff] at hw₁; subst w₁
    obtain ⟨a, ha, hp1⟩ :=
      (HarrisEnv.mem_infectedSet ..).mp (hsub (Finset.mem_coe.mpr (self_mem_intLInfBall w n)))
    have hp2' := (hshift (s₁ := 0) (s₂ := 1) le_rfl).mp hp2
    rw [add_zero, show (t : ℝ) + 1 = ((t + 1 : ℕ) : ℝ) by push_cast; ring] at hp2'
    exact ⟨t + 1, Finset.mem_range.mpr (by dsimp only [coordHitTime, T_cum, ΔT] at ht_le ⊢; omega),
      (HarrisEnv.mem_infectedSet ..).mpr ⟨a, ha, hp1.trans hp2'⟩⟩
  have hmul := boxSteer_chain_step_mul (n := n) G (intLInfBall z₀ n : Set (Fin d → ℤ))
    (Finset.range (T_cum d + 1)) (B_step d) F_sp hFsp_meas hFsp_prob _ hstep_sp
  exact (mul_le_mul_of_nonneg_right hReach_d (spawnBoxProb_pos d ((d + 2) * L) hr).le).trans hmul

/-- **Bezuidenhout–Grimmett supercritical local survival**: on `SimpleGraph.intLatticeGraph d`
($d \ge 1$), for every `rate` with `contactCritRate (intLatticeGraph d) 0 < ENNReal.ofReal rate`,
conditioned on global survival from `{0}`, the origin survives locally with probability `1`. -/
theorem bezuidenhoutGrimmett_supercritical_localSurvival {d : ℕ} (hd : 1 ≤ d) (rate : ℝ)
    (hgt : contactCritRate (intLatticeGraph d) 0 < ENNReal.ofReal rate) :
    ((contactGraphicalMeasure (Fin d → ℤ))[|
      globalSurvivalEvent (intLatticeGraph d) rate {0}]).real
      (localSurvivalEvent (intLatticeGraph d) rate {0} 0) = 1 := by
  classical
  let μ := contactGraphicalMeasure (Fin d → ℤ)
  let G := intLatticeGraph d
  have hbounds := intLatticeGraph_contactCritRate_bounds hd 0
  have hcrit_pos : 0 < contactCritRate G 0 := hbounds.1.trans_le hbounds.2.1
  have hr : 0 < rate := ENNReal.ofReal_pos.mp (hcrit_pos.trans hgt)
  have htheta_pos : 0 < contactThetaVert G rate 0 :=
    contactThetaVert_pos_of_contactCritRate_lt G hr.le hgt
  -- Step 1: Fixed-time block renormalization at rate with per-coordinate error γ = 1 / (2d).
  let γ : ℝ := 1 / (2 * (d : ℝ))
  let η : ℝ := (min (1 / 32 : ℝ) (γ / 32)) ^ 20 / 2
  obtain ⟨n, L, T_macro, _, _, _, hL, hnL, _, hrenorm⟩ :=
    exists_fixedTime_blockRenormalization hd hr htheta_pos (η := η)
      (by dsimp only [η, γ]; positivity)
  -- Step 2: Uniform hitting probability c₀ > 0 from any infected n-ball B(z₀, n) to 0.
  let c₀ : ℝ := (1 / 2 : ℝ) * spawnBoxProb d ((d + 2) * L) rate
  have hc₀_pos : 0 < c₀ := mul_pos (by norm_num) (spawnBoxProb_pos d ((d + 2) * L) hr)
  have hc₀_le1 : c₀ ≤ 1 := by
    have hsp : spawnBoxProb d ((d + 2) * L) rate ≤ 1 :=
      (contactGraphicalMeasure_real_spawn_intLInfBall (0 : Fin d → ℤ) 0 ((d + 2) * L)
        (self_mem_intLInfBall _ _) hr).trans measureReal_le_one
    dsimp only [c₀]; linarith
  let T_hit (z₀ : Fin d → ℤ) : ℕ := coordHitTime L T_macro z₀
  have hhit_uniform (z₀ : Fin d → ℤ) :
      c₀ ≤ μ.real {ω | ∃ t ∈ Finset.range (T_hit z₀ + 1),
        0 ∈ (canonicalHarrisEnv rate ω).infectedSet G rate
          (intLInfBall z₀ n : Set (Fin d → ℤ)) (t : ℝ)} :=
    hit_origin_uniform_bound hd hL hnL hr (fun y hy v hv ↦ hrenorm rate (Or.inr rfl) y hy v hv) z₀
  -- Step 3: Deterministic NoHit recurrence proving μ.real (S_glob ∩ NeverAfter M) = 0.
  let S_glob : Set (ContactGraphicalSample (Fin d → ℤ)) := globalSurvivalEvent G rate {0}
  let S_loc : Set (ContactGraphicalSample (Fin d → ℤ)) := localSurvivalEvent G rate {0} 0
  let Alive (N : ℕ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | ((canonicalHarrisEnv rate ω).infectedSet G rate {0} (N : ℝ)).Nonempty}
  have hAlive_meas (N : ℕ) : MeasurableSet (Alive N) :=
    measurableSet_nonempty_infectedSet G rate {0} measurable_const
  have hAlive_anti : Antitone Alive := fun N₁ N₂ hle ω ⟨v, hv⟩ ↦ by
    obtain ⟨u, hu, hp⟩ := (HarrisEnv.mem_infectedSet ..).mp hv
    obtain ⟨w, hpw, _⟩ :=
      (HarrisEnv.hasOpenPath_iff_exists_mid (Nat.cast_nonneg N₁) (by exact_mod_cast hle)).mp hp
    exact ⟨w, (HarrisEnv.mem_infectedSet ..).mpr ⟨u, hu, hpw⟩⟩
  have hSglob_eq : S_glob = ⋂ N : ℕ, Alive N := by
    ext ω
    simp only [S_glob, mem_globalSurvivalEvent_iff, Set.mem_iInter, Alive, Set.mem_ofPred_eq]
    refine ⟨fun h N ↦ h (N : ℝ) (Nat.cast_nonneg N), fun h t ht ↦ ?_⟩
    obtain ⟨v, hv⟩ := h ⌈t⌉₊
    obtain ⟨u, hu, hp⟩ := (HarrisEnv.mem_infectedSet ..).mp hv
    obtain ⟨w, hpw, _⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid ht (Nat.le_ceil t)).mp hp
    exact ⟨w, (HarrisEnv.mem_infectedSet ..).mpr ⟨u, hu, hpw⟩⟩
  have hAlive_tend : Tendsto (fun N : ℕ ↦ μ.real (Alive N \ S_glob)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ μ (Alive N)) atTop (𝓝 (μ S_glob)) := by
      rw [hSglob_eq]
      exact tendsto_measure_iInter_atTop (fun N ↦ (hAlive_meas N).nullMeasurableSet) hAlive_anti
        ⟨0, measure_ne_top μ _⟩
    have h2 : Tendsto (fun N : ℕ ↦ μ.real (Alive N) - μ.real S_glob) atTop (𝓝 0) := by
      have ht := (ENNReal.continuousAt_toReal (measure_ne_top μ S_glob)).tendsto.comp h1
      simpa only [Function.comp_def, sub_self, measureReal_def] using
        ht.sub (tendsto_const_nhds (x := (μ S_glob).toReal))
    refine h2.congr fun N ↦ ?_
    have hsub : S_glob ⊆ Alive N := hSglob_eq ▸ Set.iInter_subset Alive N
    have hadd : μ S_glob + μ (Alive N \ S_glob) = μ (Alive N) := by
      have hm := measure_inter_add_sdiff (μ := μ) (Alive N)
        (measurableSet_globalSurvivalEvent G rate {0})
      rwa [Set.inter_eq_right.mpr hsub] at hm
    have hto := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hto
    simp only [measureReal_def]; linarith
  have hNever_zero (M : ℕ) :
      μ.real (S_glob ∩ {ω | ∀ m : ℕ, M < m →
        0 ∉ (canonicalHarrisEnv rate ω).infectedSet G rate {0} (m : ℝ)}) = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let δ : ℝ := c₀ * ε / 2
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    let NoHit (T : ℕ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
      {ω | ∀ m ∈ Finset.Icc (M + 1) T,
        0 ∉ (canonicalHarrisEnv rate ω).infectedSet G rate {0} (m : ℝ)}
    have hNoHit_meas (T : ℕ) : MeasurableSet (NoHit T) := by
      have heq : NoHit T = ⋂ m ∈ Finset.Icc (M + 1) T,
          {ω | 0 ∈ (canonicalHarrisEnv rate ω).infectedSet G rate {0} (m : ℝ)}ᶜ := by
        ext ω; simp [NoHit]
      rw [heq]
      exact MeasurableSet.biInter (Finset.countable_toSet (Finset.Icc (M + 1) T)) fun m _ ↦
        (measurableSet_mem_infectedSet G rate {0} 0 measurable_const).compl
    have hstep_exists (T_k : ℕ) (hTk : M ≤ T_k) :
        ∃ T_next : ℕ, T_k < T_next ∧
          μ.real (S_glob ∩ NoHit T_next) ≤ (1 - c₀) * μ.real (S_glob ∩ NoHit T_k) + δ := by
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hAlive_tend (δ / 3) (by positivity)
      obtain ⟨N₂, hN₂⟩ :=
        tendsto_globalSurvivalEvent_diff_exists_intLInfBall ({0} : Finset (Fin d → ℤ)) hr n
          (ε := δ / 3) (by positivity)
      let N : ℕ := max (max T_k N₁) N₂ + 1
      have hTk_lt_N : T_k < N := by dsimp only [N]; omega
      have hAlive_lt : μ.real (Alive N \ S_glob) < δ / 3 := by
        have h := hN₁ N (by dsimp only [N]; omega)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
      have hExBall_lt :
          μ.real (S_glob \ {ω | ∃ z : Fin d → ℤ, (intLInfBall z n : Set (Fin d → ℤ)) ⊆
            (canonicalHarrisEnv rate ω).infectedSet G rate {0} (N : ℝ)}) < δ / 3 := by
        have h := hN₂ (N - 1) (by dsimp only [N]; omega)
        have hN_eq : N - 1 + 1 = N := by dsimp only [N]; omega
        simpa only [Finset.coe_singleton, hN_eq] using h
      obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp
        (tendsto_escape_intLInfBall_zero (d := d) (rate := rate) (T := (N : ℝ)) hr
          (Nat.cast_nonneg N) 0) (δ / 3) (by positivity)
      let R : ℕ := R₀
      let Esc : Set (ContactGraphicalSample (Fin d → ℤ)) :=
        {ω | ∃ u ∈ intLInfBall (0 : Fin d → ℤ) 0, ∃ v : Fin d → ℤ, R + 1 ≤ intLInfDist 0 v ∧
          ∃ t ∈ Set.Icc (0 : ℝ) (N : ℝ), (canonicalHarrisEnv rate ω).HasOpenPath G rate 0 u t v}
      have hEsc_lt : μ.real Esc < δ / 3 := by
        have h := hR₀ (R + 1) (by dsimp only [R]; omega)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
      let Found : Set (ContactGraphicalSample (Fin d → ℤ)) :=
        {ω | ∃ z ∈ intLInfBall (0 : Fin d → ℤ) R, (intLInfBall z n : Set (Fin d → ℤ)) ⊆
          (canonicalHarrisEnv rate ω).infectedSet G rate {0} (N : ℝ)}
      have hFound_sub_Alive : Found ⊆ Alive N := by
        rintro ω ⟨z, _, hinf⟩
        exact ⟨z, hinf (Finset.mem_coe.mpr (self_mem_intLInfBall z n))⟩
      have hSglob_diff_Found :
          S_glob \ Found ⊆
            (S_glob \ {ω | ∃ z : Fin d → ℤ, (intLInfBall z n : Set (Fin d → ℤ)) ⊆
              (canonicalHarrisEnv rate ω).infectedSet G rate {0} (N : ℝ)}) ∪ Esc := by
        rintro ω ⟨hsg, hnf⟩
        by_cases hex : ∃ z : Fin d → ℤ, (intLInfBall z n : Set (Fin d → ℤ)) ⊆
            (canonicalHarrisEnv rate ω).infectedSet G rate {0} (N : ℝ)
        · right
          obtain ⟨z, hinf⟩ := hex
          have hz_out : R + 1 ≤ intLInfDist 0 z := by
            by_contra hle; push Not at hle
            exact hnf ⟨z, mem_intLInfBall.mpr (by omega), hinf⟩
          obtain ⟨u, hu, hp⟩ :=
            (HarrisEnv.mem_infectedSet ..).mp (hinf (Finset.mem_coe.mpr (self_mem_intLInfBall z n)))
          rw [Set.mem_singleton_iff] at hu; subst hu
          exact ⟨0, self_mem_intLInfBall 0 0, z, hz_out, (N : ℝ), ⟨Nat.cast_nonneg N, le_rfl⟩, hp⟩
        · exact Or.inl ⟨hsg, hex⟩
      have hdiff_lt : μ.real (S_glob \ Found) < 2 * δ / 3 := by
        have h1 : μ.real (S_glob \ Found) ≤
            μ.real (S_glob \ {ω | ∃ z : Fin d → ℤ, (intLInfBall z n : Set (Fin d → ℤ)) ⊆
              (canonicalHarrisEnv rate ω).infectedSet G rate {0} (N : ℝ)}) + μ.real Esc :=
          (measureReal_mono hSglob_diff_Found).trans (measureReal_union_le _ _)
        linarith
      let T_next : ℕ := N + (intLInfBall (0 : Fin d → ℤ) R).sup T_hit
      refine ⟨T_next, by dsimp only [T_next]; omega, ?_⟩
      let B_R : List (Fin d → ℤ) := (intLInfBall (0 : Fin d → ℤ) R).toList
      let HasB (z : Fin d → ℤ) (ω : ContactGraphicalSample (Fin d → ℤ)) : Prop :=
        (intLInfBall z n : Set (Fin d → ℤ)) ⊆
          (canonicalHarrisEnv rate ω).infectedSet G rate {0} (N : ℝ)
      have hHasB_meas (z : Fin d → ℤ) : MeasurableSet {ω | HasB z ω} := by
        have heq : {ω | HasB z ω} = ⋂ u ∈ intLInfBall z n,
            {ω | u ∈ (canonicalHarrisEnv rate ω).infectedSet G rate {0} (N : ℝ)} := by
          ext ω; simp [HasB, Set.subset_def]
        rw [heq]
        exact MeasurableSet.biInter (Finset.countable_toSet _) fun u _ ↦
          measurableSet_mem_infectedSet G rate {0} u measurable_const
      let pickZ (ω : ContactGraphicalSample (Fin d → ℤ)) : Fin d → ℤ :=
        firstSat (0 : Fin d → ℤ) B_R (fun z ↦ HasB z ω)
      let Slice (z : Fin d → ℤ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
        Found ∩ NoHit T_k ∩ {ω | pickZ ω = z}
      have hFound_meas : MeasurableSet Found := by
        have heq : Found = ⋃ z ∈ intLInfBall (0 : Fin d → ℤ) R, {ω | HasB z ω} := by
          ext ω; simp [Found, HasB]
        rw [heq]
        exact MeasurableSet.biUnion (Finset.countable_toSet _) fun z _ ↦ hHasB_meas z
      have hSlice_meas (z : Fin d → ℤ) : MeasurableSet (Slice z) :=
        (hFound_meas.inter (hNoHit_meas T_k)).inter
          (measurableSet_firstSat_eq 0 B_R HasB (fun a _ ↦ hHasB_meas a) z)
      have hSlice_disj : (intLInfBall (0 : Fin d → ℤ) R : Set (Fin d → ℤ)).PairwiseDisjoint Slice :=
        fun z₁ _ z₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.2.symm.trans h2.2)
      have hSlice_union : (⋃ z ∈ intLInfBall (0 : Fin d → ℤ) R, Slice z) = Found ∩ NoHit T_k := by
        ext ω
        simp only [Set.mem_iUnion, Slice, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, _, ⟨hf, hn⟩, _⟩; exact ⟨hf, hn⟩
        · rintro ⟨hf, hn⟩
          exact ⟨pickZ ω, firstSat_mem (self_mem_intLInfBall 0 R)
            (fun _ ha ↦ Finset.mem_toList.mp ha), ⟨hf, hn⟩, rfl⟩
      have hSlice_ae (z : Fin d → ℤ) :
          pastTruncSample rate (N : ℝ) ⁻¹' Slice z =ᵐ[μ] Slice z := by
        filter_upwards [ae_pastTruncSample_hasOpenPath_iff G rate (Nat.cast_nonneg N)] with ω hpast
        have hhasB_iff (u : Fin d → ℤ) :
            HasB u (pastTruncSample rate (N : ℝ) ω) ↔ HasB u ω := by
          simp only [HasB, Set.subset_def, Finset.mem_coe, HarrisEnv.mem_infectedSet]
          exact forall₂_congr fun v _ ↦ exists_congr fun a ↦ and_congr_right fun _ ↦ hpast le_rfl
        have hpick_eq : pickZ (pastTruncSample rate (N : ℝ) ω) = pickZ ω :=
          firstSat_congr 0 B_R fun u _ ↦ hhasB_iff u
        have hno_iff : pastTruncSample rate (N : ℝ) ω ∈ NoHit T_k ↔ ω ∈ NoHit T_k := by
          simp only [NoHit, Set.mem_ofPred_eq, HarrisEnv.mem_infectedSet]
          refine forall₂_congr fun m hm ↦
            not_congr (exists_congr fun a ↦ and_congr_right fun _ ↦ ?_)
          have hm_le : (m : ℝ) ≤ (N : ℝ) := by
            have h1 := (Finset.mem_Icc.mp hm).2; exact_mod_cast (show m ≤ N by omega)
          exact hpast hm_le
        have hf_iff : pastTruncSample rate (N : ℝ) ω ∈ Found ↔ ω ∈ Found :=
          exists_congr fun u ↦ and_congr_right fun _ ↦ hhasB_iff u
        change pastTruncSample rate (N : ℝ) ω ∈ Slice z ↔ ω ∈ Slice z
        exact and_congr (and_congr hf_iff hno_iff)
          (by simp only [Set.mem_ofPred_eq, hpick_eq])
      let HitFut (z : Fin d → ℤ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
        {ω | ∃ s ∈ Finset.range (T_hit z + 1),
          0 ∈ (canonicalHarrisEnv rate ω).infectedSet G rate
            (intLInfBall z n : Set (Fin d → ℤ)) (s : ℝ)}
      have hHitFut_meas (z : Fin d → ℤ) : MeasurableSet (HitFut z) := by
        have heq : HitFut z = ⋃ s ∈ Finset.range (T_hit z + 1),
            {ω | 0 ∈ (canonicalHarrisEnv rate ω).infectedSet G rate
              (intLInfBall z n : Set (Fin d → ℤ)) (s : ℝ)} := by
          ext ω; simp [HitFut]
        rw [heq]
        exact MeasurableSet.biUnion (Finset.countable_toSet (Finset.range (T_hit z + 1))) fun s _ ↦
          measurableSet_mem_infectedSet G rate _ 0 measurable_const
      have hSlice_next_ae (z : Fin d → ℤ) (hz : z ∈ intLInfBall (0 : Fin d → ℤ) R) :
          (Slice z ∩ NoHit T_next) ≤ᵐ[μ]
            (pastTruncSample rate (N : ℝ) ⁻¹' Slice z) ∩
              (bgmeShiftSample rate (N : ℝ) ⁻¹' (HitFut z)ᶜ) := by
        filter_upwards [hSlice_ae z, ae_timeShiftSample_hasOpenPath_iff G rate (Nat.cast_nonneg N)]
          with ω hpast hshift ⟨hSl, hno⟩
        refine ⟨hpast.mpr hSl, fun hhit ↦ ?_⟩
        obtain ⟨s, hs, h0⟩ := hhit
        obtain ⟨u, hu, hp2⟩ := (HarrisEnv.mem_infectedSet ..).mp h0
        have hhasB_z : HasB z ω := by
          have hex : ∃ u ∈ B_R, HasB u ω := by
            obtain ⟨u, huR, hinf⟩ := hSl.1.1
            exact ⟨u, Finset.mem_toList.mpr huR, hinf⟩
          have hspec := firstSat_spec (dflt := (0 : Fin d → ℤ)) (P := fun u ↦ HasB u ω) hex
          rwa [show firstSat 0 B_R (fun u ↦ HasB u ω) = z from hSl.2] at hspec
        obtain ⟨a, ha, hp1⟩ := (HarrisEnv.mem_infectedSet ..).mp (hhasB_z hu)
        have hp2' := (hshift (s₁ := 0) (s₂ := (s : ℝ)) le_rfl).mp hp2
        rw [add_zero, ← Nat.cast_add] at hp2'
        have hmem_Icc : N + s ∈ Finset.Icc (M + 1) T_next := by
          refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
          have hs_le : s ≤ T_hit z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          have hsup : T_hit z ≤ (intLInfBall (0 : Fin d → ℤ) R).sup T_hit := Finset.le_sup hz
          dsimp only [T_next]; omega
        exact hno (N + s) hmem_Icc ((HarrisEnv.mem_infectedSet ..).mpr ⟨a, ha, hp1.trans hp2'⟩)
      have hFound_next_le :
          μ.real (Found ∩ NoHit T_next) ≤ (1 - c₀) * μ.real (Found ∩ NoHit T_k) := by
        have hsub : Found ∩ NoHit T_next ⊆
            ⋃ z ∈ intLInfBall (0 : Fin d → ℤ) R, (Slice z ∩ NoHit T_next) := by
          rintro ω ⟨hf, hno⟩
          have hno_k : ω ∈ NoHit T_k := fun m hm ↦
            hno m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, by
              have := (Finset.mem_Icc.mp hm).2; dsimp only [T_next]; omega⟩)
          have hmem : ω ∈ ⋃ z ∈ intLInfBall (0 : Fin d → ℤ) R, Slice z :=
            hSlice_union.symm ▸ ⟨hf, hno_k⟩
          obtain ⟨z, hz, hSl⟩ := Set.mem_iUnion₂.mp hmem
          exact Set.mem_iUnion₂.mpr ⟨z, hz, hSl, hno⟩
        have hterm (z : Fin d → ℤ) (hz : z ∈ intLInfBall (0 : Fin d → ℤ) R) :
            μ.real (Slice z ∩ NoHit T_next) ≤ (1 - c₀) * μ.real (Slice z) := by
          have hle1 : μ.real (Slice z ∩ NoHit T_next) ≤
              μ.real ((pastTruncSample rate (N : ℝ) ⁻¹' Slice z) ∩
                (bgmeShiftSample rate (N : ℝ) ⁻¹' (HitFut z)ᶜ)) :=
            ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae (hSlice_next_ae z hz))
          refine hle1.trans ?_
          rw [measureReal_def,
            (indepFun_pastTruncSample_timeShiftSample rate (N : ℝ)).measure_inter_preimage_eq_mul
              (Slice z) (HitFut z)ᶜ (hSlice_meas z) (hHitFut_meas z).compl,
            measure_congr (hSlice_ae z),
            (bgasurePreserving_timeShiftSample rate (N : ℝ)).measure_preimage
              (hHitFut_meas z).compl.nullMeasurableSet,
            ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
            probReal_compl_eq_one_sub (hHitFut_meas z), mul_comm]
          exact mul_le_mul_of_nonneg_right (by linarith [hhit_uniform z]) measureReal_nonneg
        have hsum_sl : ∑ z ∈ intLInfBall (0 : Fin d → ℤ) R, μ.real (Slice z) =
            μ.real (Found ∩ NoHit T_k) := by
          rw [← hSlice_union, measureReal_biUnion_finset hSlice_disj fun z _ ↦ hSlice_meas z]
        calc μ.real (Found ∩ NoHit T_next)
            ≤ ∑ z ∈ intLInfBall (0 : Fin d → ℤ) R, μ.real (Slice z ∩ NoHit T_next) :=
              (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le _ _)
          _ ≤ ∑ z ∈ intLInfBall (0 : Fin d → ℤ) R, (1 - c₀) * μ.real (Slice z) :=
              Finset.sum_le_sum hterm
          _ = (1 - c₀) * μ.real (Found ∩ NoHit T_k) := by rw [← Finset.mul_sum, hsum_sl]
      have hFound_k_le :
          μ.real (Found ∩ NoHit T_k) ≤ μ.real (S_glob ∩ NoHit T_k) + δ / 3 := by
        have hsub : Found ∩ NoHit T_k ⊆ (S_glob ∩ NoHit T_k) ∪ (Alive N \ S_glob) := by
          rintro ω ⟨hf, hno⟩
          by_cases hsg : ω ∈ S_glob
          · exact Or.inl ⟨hsg, hno⟩
          · exact Or.inr ⟨hFound_sub_Alive hf, hsg⟩
        have h1 := (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
        linarith
      have htot_sub : S_glob ∩ NoHit T_next ⊆ (S_glob \ Found) ∪ (Found ∩ NoHit T_next) := by
        rintro ω ⟨hsg, hno⟩
        by_cases hf : ω ∈ Found
        · exact Or.inr ⟨hf, hno⟩
        · exact Or.inl ⟨hsg, hf⟩
      have htot := (measureReal_mono htot_sub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
      have h1mc0_le1 : 1 - c₀ ≤ 1 := by linarith
      have h1mc0_nn : 0 ≤ 1 - c₀ := by linarith
      nlinarith
    have hrec : ∀ k : ℕ, ∃ T : ℕ, M ≤ T ∧
        μ.real (S_glob ∩ NoHit T) ≤ (1 - c₀) ^ k + ε / 2 := by
      intro k
      induction k with
      | zero =>
        refine ⟨M, le_rfl, ?_⟩
        have h1 : μ.real (S_glob ∩ NoHit M) ≤ 1 := measureReal_le_one
        simp only [pow_zero]; linarith
      | succ k ih =>
        obtain ⟨T_k, hTk_ge, hTk_le⟩ := ih
        obtain ⟨T_next, hTk_lt, hstep⟩ := hstep_exists T_k hTk_ge
        refine ⟨T_next, by omega, ?_⟩
        have h1 : (1 - c₀) * μ.real (S_glob ∩ NoHit T_k) ≤
            (1 - c₀) * ((1 - c₀) ^ k + ε / 2) :=
          mul_le_mul_of_nonneg_left hTk_le (by linarith)
        have h2 : (1 - c₀) * ((1 - c₀) ^ k + ε / 2) + δ = (1 - c₀) ^ (k + 1) + ε / 2 := by
          dsimp only [δ]; rw [pow_succ']; ring
        linarith
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show 1 - c₀ < 1 by linarith)
    obtain ⟨T, _, hT_le⟩ := hrec k
    have hsub : S_glob ∩ {ω | ∀ m : ℕ, M < m →
        0 ∉ (canonicalHarrisEnv rate ω).infectedSet G rate {0} (m : ℝ)} ⊆ S_glob ∩ NoHit T := by
      rintro ω ⟨hsg, hnev⟩
      exact ⟨hsg, fun m hm ↦ hnev m (by have := (Finset.mem_Icc.mp hm).1; omega)⟩
    exact (measureReal_mono hsub).trans (by linarith)
  -- Step 4: Countable union over M : ℕ gives μ (S_glob \ S_loc) = 0, hence conditional prob = 1.
  have hdiff_sub : S_glob \ S_loc ⊆
      ⋃ M : ℕ, (S_glob ∩ {ω | ∀ m : ℕ, M < m →
        0 ∉ (canonicalHarrisEnv rate ω).infectedSet G rate {0} (m : ℝ)}) := by
    rintro ω ⟨hsg, hnl⟩
    rw [mem_localSurvivalEvent_iff] at hnl
    push Not at hnl
    obtain ⟨t₀, ht₀⟩ := hnl
    refine Set.mem_iUnion.mpr ⟨⌈max t₀ 0⌉₊, hsg, fun m hm ↦ ht₀ (m : ℝ) ?_⟩
    have h1 : t₀ ≤ max t₀ 0 := le_max_left _ _
    have h2 : max t₀ 0 ≤ (⌈max t₀ 0⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈max t₀ 0⌉₊ : ℝ) < (m : ℝ) := by exact_mod_cast hm
    linarith
  have hdiff_zero : μ (S_glob \ S_loc) = 0 := by
    refine measure_mono_null hdiff_sub (measure_iUnion_null fun M ↦ ?_)
    have h0 := hNever_zero M
    rw [measureReal_def] at h0
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top μ _)
  have hmg : MeasurableSet S_glob := measurableSet_globalSurvivalEvent G rate {0}
  have hml : MeasurableSet S_loc := measurableSet_localSurvivalEvent G rate {0} 0
  have hinter_eq : μ (S_glob ∩ S_loc) = μ S_glob := by
    have hadd := measure_sdiff_add_inter (μ := μ) S_glob hml
    rw [hdiff_zero, zero_add] at hadd
    exact hadd
  have hSglob_ne0 : μ S_glob ≠ 0 := by
    intro h0
    have hr0 : μ.real S_glob = 0 := by simp [measureReal_def, h0]
    rw [show μ.real S_glob = contactThetaVert G rate 0 from
      contactGraphicalMeasure_real_globalSurvivalEvent_singleton_eq G rate 0] at hr0
    linarith
  rw [measureReal_def, cond_apply hmg μ S_loc, hinter_eq,
    ENNReal.inv_mul_cancel hSglob_ne0 (measure_ne_top μ S_glob), ENNReal.toReal_one]

/-- Assembled pure-proof under standard Lean axioms of
`ProbabilityTheory.bezuidenhoutGrimmett_intLattice_phaseTransition`.
-/
theorem bezuidenhoutGrimmett_intLattice_phaseTransition_proof {d : ℕ} (hd : 1 ≤ d) :
    (∀ rate : ℝ, ENNReal.ofReal rate ≤ contactCritRate (intLatticeGraph d) 0 →
      (contactGraphicalMeasure (Fin d → ℤ)).real
        (globalSurvivalEvent (intLatticeGraph d) rate {0}) = 0) ∧
    (∀ rate : ℝ, contactCritRate (intLatticeGraph d) 0 < ENNReal.ofReal rate →
      ((contactGraphicalMeasure (Fin d → ℤ))[|
        globalSurvivalEvent (intLatticeGraph d) rate {0}]).real
        (localSurvivalEvent (intLatticeGraph d) rate {0} 0) = 1) :=
  ⟨bezuidenhoutGrimmett_criticalExtinction hd, bezuidenhoutGrimmett_supercritical_localSurvival hd⟩

end SupercriticalLocalSurvival

end
end
end ProbabilityTheory
