module

public import PaperLib.Probability.ContactProcessPhaseTransition.SurvivalEvents

import Mathlib.Probability.Independence.InfinitePi

/-!
# One-Dimensional Right-Edge Process and Continuous-Time Infection Rays

This module under standard Lean axioms develops the right-edge process $r_t = \sup \xi_t^{\{0\}}$
of the
one-dimensional contact process on `SimpleGraph.intLineGraph` and continuous-time image-confined
infection rays `ProbabilityTheory.IsInfectionRay` on arbitrary simple graphs:

1. **Right-edge process on $\mathbb{Z}$**: almost-sure two-sided boundedness of the pathwise
   infected set $\xi_t^{\{0\}}(\omega)$ for all $t \ge 0$
   (`ProbabilityTheory.ae_forall_bdd_infectedSet_int`), guarded `sSup` right edge
   `ProbabilityTheory.contactRightEdge`, attainment and upper-bound properties, almost-sure
   initialization $r_0 = 0$ (`ProbabilityTheory.ae_contactRightEdge_zero_eq`), and measurability
   (`ProbabilityTheory.measurable_contactRightEdge`).
2. **Continuous-time infection rays**: `ProbabilityTheory.IsInfectionRay` defined via the canonical
   induced spanning subgraph `(G.induce (γ '' Set.Icc s t)).spanningCoe`, positive and negative
   nontrivial witnesses (`ProbabilityTheory.exists_isInfectionRay`,
   `ProbabilityTheory.exists_not_isInfectionRay`), pathwise renewal-epoch gluing
   (`ProbabilityTheory.exists_isInfectionRay_of_renewal_chain`), and discrete intermediate-value
   truncation onto finite segments `SimpleGraph.pathGraph`
   (`ProbabilityTheory.exists_hasOpenPath_pathGraph_of_isInfectionRay`).

## Main declarations

* `ProbabilityTheory.ae_forall_bdd_infectedSet_int`, `ProbabilityTheory.contactRightEdge`,
  `ProbabilityTheory.contactRightEdge_of_nonempty_bddAbove`,
  `ProbabilityTheory.mem_infectedSet_contactRightEdge`,
  `ProbabilityTheory.ae_contactRightEdge_zero_eq`,
  `ProbabilityTheory.measurable_contactRightEdge`.
* `ProbabilityTheory.IsInfectionRay`, `ProbabilityTheory.isInfectionRay_iff`,
  `ProbabilityTheory.IsInfectionRay.hasOpenPath`,
  `ProbabilityTheory.IsInfectionRay.mem_infectedSet`,
  `ProbabilityTheory.exists_isInfectionRay`, `ProbabilityTheory.exists_not_isInfectionRay`,
  `ProbabilityTheory.exists_isInfectionRay_of_renewal_chain`,
  `ProbabilityTheory.exists_hasOpenPath_pathGraph_of_isInfectionRay`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Measure SimpleGraph
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### One-dimensional right-edge process -/

section RightEdge

private theorem div_le_streamArrival_zero {rate : ℝ} (hrate : 0 < rate) (n : ℕ) (w : ℕ → ℝ) :
    max (w 0) 0 / rate ≤ streamArrival rate n w := by
  have h1 : streamPartialSum 1 w = max (w 0) 0 := by
    simp [streamPartialSum_succ, streamPartialSum_zero]
  have hle : max (w 0) 0 ≤ streamPartialSum (n + 1) w := by
    rw [← h1]
    exact monotone_streamPartialSum w (Nat.succ_le_succ (Nat.zero_le n))
  simpa only [streamArrival_def, hrate, ↓reduceIte] using div_le_div_of_nonneg_right hle hrate.le

private theorem ae_exists_no_arrow_stream (c : ℝ) (hc : 0 ≤ c)
    (idx : ℕ → ContactStreamIndex ℤ) (hinj : Function.Injective idx) :
    ∀ᵐ ω ∂(contactGraphicalMeasure ℤ), ∃ M : ℕ, c < max (ω (idx M) 0) 0 := by
  rw [ae_iff]
  push Not
  refine nonpos_iff_eq_zero.mp ?_
  let q : ℝ := 1 - Real.exp (-c)
  have hq0 : 0 ≤ q := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc))
  have hq1 : q < 1 := sub_lt_self 1 (Real.exp_pos (-c))
  have hbound (K : ℕ) : (contactGraphicalMeasure ℤ)
      {ω | ∀ M : ℕ, max (ω (idx M) 0) 0 ≤ c} ≤ ENNReal.ofReal (q ^ K) := by
    let idxK : Fin K → ContactStreamIndex ℤ := fun i ↦ idx i.1
    have hinjK : Function.Injective idxK := fun _ _ h ↦ Fin.ext (hinj h)
    have hmpK : MeasurePreserving (fun ω : ContactGraphicalSample ℤ ↦ fun i : Fin K ↦ ω (idxK i))
        (contactGraphicalMeasure ℤ) (Measure.pi fun _ : Fin K ↦ poissonStreamMeasure) := by
      refine ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (idxK i), ?_⟩
      rw [contactGraphicalMeasure_def, ← Measure.infinitePi_eq_pi]
      exact Measure.map_infinitePi_infinitePi_of_inj hinjK
    let S : Set (ℕ → ℝ) := {w | max (w 0) 0 ≤ c}
    have hmS : MeasurableSet S :=
      measurableSet_le ((measurable_pi_apply 0).max measurable_const) measurable_const
    have hsub : {ω : ContactGraphicalSample ℤ | ∀ M : ℕ, max (ω (idx M) 0) 0 ≤ c} ⊆
        (fun ω : ContactGraphicalSample ℤ ↦ fun i : Fin K ↦ ω (idxK i)) ⁻¹'
          (Set.univ.pi fun _ : Fin K ↦ S) := fun _ hω i _ ↦ hω i.1
    have hpS : poissonStreamMeasure S = ENNReal.ofReal q := by
      have hcompl : S = {w : ℕ → ℝ | 1 * c < max (w 0) 0}ᶜ := by ext w; simp [S]
      have hm_lt : MeasurableSet {w : ℕ → ℝ | 1 * c < max (w 0) 0} :=
        measurableSet_lt measurable_const ((measurable_pi_apply 0).max measurable_const)
      have hreal : poissonStreamMeasure.real S = q := by
        rw [hcompl, probReal_compl_eq_one_sub hm_lt,
          poissonStreamMeasure_real_noMark one_pos hc, neg_one_mul]
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ S), ← Measure.real_def, hreal]
    calc (contactGraphicalMeasure ℤ) {ω | ∀ M : ℕ, max (ω (idx M) 0) 0 ≤ c}
        ≤ (contactGraphicalMeasure ℤ)
            ((fun ω : ContactGraphicalSample ℤ ↦ fun i : Fin K ↦ ω (idxK i)) ⁻¹'
              (Set.univ.pi fun _ : Fin K ↦ S)) := measure_mono hsub
      _ = (Measure.pi fun _ : Fin K ↦ poissonStreamMeasure)
            (Set.univ.pi fun _ : Fin K ↦ S) :=
          hmpK.measure_preimage (MeasurableSet.univ_pi fun _ ↦ hmS).nullMeasurableSet
      _ = ENNReal.ofReal (q ^ K) := by
          rw [Measure.pi_pi, prod_const, card_fin, hpS, ENNReal.ofReal_pow hq0]
  have hlim : Tendsto (fun K : ℕ ↦ ENNReal.ofReal (q ^ K)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
  exact ge_of_tendsto' hlim hbound

/-- Almost surely under `contactGraphicalMeasure ℤ`, for every time $t \ge 0$ the pathwise infected
set $\xi_t^{\{0\}}(\omega)$ on `SimpleGraph.intLineGraph` is bounded both above and below. -/
theorem ae_forall_bdd_infectedSet_int (rate : ℝ) :
    ∀ᵐ ω ∂(contactGraphicalMeasure ℤ), ∀ t : ℝ, 0 ≤ t →
      BddAbove ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t) ∧
      BddBelow ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t) := by
  by_cases hrate : rate ≤ 0
  · refine Eventually.of_forall fun ω t _ ↦ ⟨⟨0, fun y ⟨x, hx, hp⟩ ↦ ?_⟩,
      ⟨0, fun y ⟨x, hx, hp⟩ ↦ ?_⟩⟩
    · rw [Set.mem_singleton_iff] at hx; subst hx
      exact le_of_eq ((HarrisEnv.hasOpenPath_iff_of_nonpos hrate).mp hp).1.symm
    · rw [Set.mem_singleton_iff] at hx; subst hx
      exact ge_of_eq ((HarrisEnv.hasOpenPath_iff_of_nonpos hrate).mp hp).1.symm
  · push Not at hrate
    have hae_pos (N : ℕ) : ∀ᵐ ω ∂(contactGraphicalMeasure ℤ),
        ∃ M : ℕ, rate * (N : ℝ) < max (ω (.inr ((M : ℤ), (M : ℤ) + 1)) 0) 0 :=
      ae_exists_no_arrow_stream (rate * (N : ℝ)) (by positivity)
        (fun M ↦ .inr ((M : ℤ), (M : ℤ) + 1))
        (fun _ _ h ↦ by injection h with h1; injection h1 with h2 _; exact Int.ofNat.inj h2)
    have hae_neg (N : ℕ) : ∀ᵐ ω ∂(contactGraphicalMeasure ℤ),
        ∃ M : ℕ, rate * (N : ℝ) < max (ω (.inr (-(M : ℤ), -(M : ℤ) - 1)) 0) 0 :=
      ae_exists_no_arrow_stream (rate * (N : ℝ)) (by positivity)
        (fun M ↦ .inr (-(M : ℤ), -(M : ℤ) - 1))
        (fun _ _ h ↦ by injection h with h1; injection h1 with h2 _; omega)
    rw [← ae_all_iff] at hae_pos hae_neg
    filter_upwards [hae_pos, hae_neg] with ω hpos hneg t _
    obtain ⟨N, hN⟩ := exists_nat_ge t
    obtain ⟨M₁, hM₁⟩ := hpos N
    obtain ⟨M₂, hM₂⟩ := hneg N
    refine ⟨⟨(M₁ : ℤ), fun y ⟨x, hx, hp⟩ ↦ ?_⟩, ⟨-(M₂ : ℤ), fun y ⟨x, hx, hp⟩ ↦ ?_⟩⟩
    · rw [Set.mem_singleton_iff] at hx; subst hx
      have hle : ∀ {s₁ s₂ : ℝ} {u v : ℤ},
          (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate s₁ u s₂ v →
          0 ≤ s₁ → s₂ ≤ (N : ℝ) → u ≤ (M₁ : ℤ) → v ≤ (M₁ : ℤ) := by
        intro s₁ s₂ u v hpath hs1 hs2 huM
        induction hpath with
        | residence _ _ => exact huM
        | @arrowStep a m b u₀ w v₀ ham _ _ harrow _ ih =>
          refine ih (hs1.trans ham) hs2 ?_
          rcases (hasActiveArrow_canonicalHarrisEnv_iff intLineGraph rate ω u₀ w m).mp harrow with
            ⟨hadj, _, n, hn⟩
          rcases (intLineGraph_adj_iff_eq_add_or_sub u₀ w).mp hadj with rfl | rfl
          · rcases lt_or_eq_of_le huM with hlt | rfl
            · omega
            · have hle_arr := div_le_streamArrival_zero hrate n
                (ω (.inr ((M₁ : ℤ), (M₁ : ℤ) + 1)))
              have hgt_N : (N : ℝ) < max (ω (.inr ((M₁ : ℤ), (M₁ : ℤ) + 1)) 0) 0 / rate :=
                (lt_div_iff₀' hrate).mpr hM₁
              linarith
          · omega
      exact hle hp le_rfl hN (Int.natCast_nonneg M₁)
    · rw [Set.mem_singleton_iff] at hx; subst hx
      have hge : ∀ {s₁ s₂ : ℝ} {u v : ℤ},
          (canonicalHarrisEnv rate ω).HasOpenPath intLineGraph rate s₁ u s₂ v →
          0 ≤ s₁ → s₂ ≤ (N : ℝ) → -(M₂ : ℤ) ≤ u → -(M₂ : ℤ) ≤ v := by
        intro s₁ s₂ u v hpath hs1 hs2 huM
        induction hpath with
        | residence _ _ => exact huM
        | @arrowStep a m b u₀ w v₀ ham _ _ harrow _ ih =>
          refine ih (hs1.trans ham) hs2 ?_
          rcases (hasActiveArrow_canonicalHarrisEnv_iff intLineGraph rate ω u₀ w m).mp harrow with
            ⟨hadj, _, n, hn⟩
          rcases (intLineGraph_adj_iff_eq_add_or_sub u₀ w).mp hadj with rfl | rfl
          · omega
          · rcases lt_or_eq_of_le huM with hlt | h_eq
            · omega
            · rw [← h_eq] at hn
              have hle_arr := div_le_streamArrival_zero hrate n
                (ω (.inr (-(M₂ : ℤ), -(M₂ : ℤ) - 1)))
              have hgt_N : (N : ℝ) < max (ω (.inr (-(M₂ : ℤ), -(M₂ : ℤ) - 1)) 0) 0 / rate :=
                (lt_div_iff₀' hrate).mpr hM₂
              linarith
      exact hge hp le_rfl hN (neg_nonpos.mpr (Int.natCast_nonneg M₂))

/-- Guarded right-edge process $r_t(\omega) = \sup \xi_t^{\{0\}}(\omega)$ of the one-dimensional
contact process started from $\{0\}$ on `SimpleGraph.intLineGraph`, returning `sSup` when
$\xi_t^{\{0\}}(\omega)$ is nonempty and bounded above and $0$ otherwise. -/
def contactRightEdge (rate t : ℝ) (ω : ContactGraphicalSample ℤ) : ℤ :=
  @ite _ (((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t).Nonempty ∧
      BddAbove ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t))
    (Classical.propDecidable _)
    (sSup ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t)) 0

/-- Definitional expansion of `contactRightEdge`. -/
theorem contactRightEdge_def (rate t : ℝ) (ω : ContactGraphicalSample ℤ) :
    contactRightEdge rate t ω =
      @ite _ (((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t).Nonempty ∧
          BddAbove ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t))
        (Classical.propDecidable _)
        (sSup ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t)) 0 := rfl

/-- Exact `sSup` evaluation of `contactRightEdge` when $\xi_t^{\{0\}}(\omega)$ is nonempty and
bounded above. -/
theorem contactRightEdge_of_nonempty_bddAbove {rate t : ℝ} {ω : ContactGraphicalSample ℤ}
    (hne : ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t).Nonempty)
    (hbdd : BddAbove ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t)) :
    contactRightEdge rate t ω =
      sSup ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t) :=
  ite_eq_left ⟨hne, hbdd⟩

/-- Whenever $\xi_t^{\{0\}}(\omega)$ is nonempty and bounded above, `contactRightEdge` belongs to
$\xi_t^{\{0\}}(\omega)$ and upper-bounds every infected site at time $t$. -/
theorem mem_infectedSet_contactRightEdge {rate t : ℝ} {ω : ContactGraphicalSample ℤ}
    (hne : ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t).Nonempty)
    (hbdd : BddAbove ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t)) :
    contactRightEdge rate t ω ∈
      (canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t ∧
    ∀ x ∈ (canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t,
      x ≤ contactRightEdge rate t ω := by
  rw [contactRightEdge_of_nonempty_bddAbove hne hbdd]
  exact ⟨Int.csSup_mem hne hbdd, fun _ hx ↦ le_csSup hbdd hx⟩

/-- Almost surely at $t = 0$, the right edge `contactRightEdge` equals $0$. -/
theorem ae_contactRightEdge_zero_eq (rate : ℝ) :
    ∀ᵐ ω ∂(contactGraphicalMeasure ℤ), contactRightEdge rate 0 ω = 0 := by
  have hrec0 : ∀ᵐ ω ∂(contactGraphicalMeasure ℤ), ∀ n : ℕ, streamArrival 1 n (ω (.inl 0)) ≠ 0 := by
    rw [ae_all_iff]; intro n
    have hmp : MeasurePreserving (Function.eval (Sum.inl (0 : ℤ) : ContactStreamIndex ℤ))
        (contactGraphicalMeasure ℤ) poissonStreamMeasure :=
      ⟨measurable_pi_apply _, by
        rw [contactGraphicalMeasure_def]; exact Measure.infinitePi_map_eval _ _⟩
    refine hmp.quasiMeasurePreserving.ae (p := fun w ↦ streamArrival 1 n w ≠ 0) ?_
    rw [ae_iff]; simp only [ne_eq, not_not]
    exact poissonStreamMeasure_streamArrival_eq_zero one_pos n 0
  filter_upwards [hrec0, ae_noSimultaneousArrows_canonicalHarrisEnv intLineGraph rate] with ω hr hns
  have hset : (canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} 0 = {0} := by
    ext y
    simp only [HarrisEnv.mem_infectedSet, Set.mem_singleton_iff]
    refine ⟨fun ⟨x, hx, hp⟩ ↦ ?_, fun hy ↦ ?_⟩
    · subst hx
      cases hp with
      | residence => rfl
      | @arrowStep _ m _ _ w _ h0m hm0 _ harrow _ =>
        have hm : m = 0 := le_antisymm hm0 h0m
        subst hm
        exact False.elim (hns.1 0 w harrow)
    · subst hy
      refine ⟨0, rfl, .residence le_rfl ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr
        fun τ ⟨h1, h2⟩ hτ ↦ ?_)⟩
      have hτ0 : τ = 0 := le_antisymm h2 h1
      subst hτ0
      obtain ⟨n, hn⟩ := (mem_recoveries_canonicalHarrisEnv_iff rate ω 0 0).mp hτ
      exact hr n hn
  have hne : ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} 0).Nonempty := by
    rw [hset]; exact Set.singleton_nonempty 0
  have hbdd : BddAbove ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} 0) := by
    rw [hset]; exact bddAbove_singleton
  rw [contactRightEdge_of_nonempty_bddAbove hne hbdd, hset, csSup_singleton]

/-- Measurability of `contactRightEdge` at any deterministic time $t \in \mathbb{R}$. -/
theorem measurable_contactRightEdge (rate t : ℝ) : Measurable (contactRightEdge rate t) := by
  classical
  refine measurable_to_countable' fun z ↦ ?_
  let ξ_mem : ℤ → Set (ContactGraphicalSample ℤ) := fun y ↦
    {ω | y ∈ (canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t}
  have hm_ξ (y : ℤ) : MeasurableSet (ξ_mem y) :=
    measurableSet_mem_infectedSet intLineGraph rate {0} y (ft := fun _ ↦ t) measurable_const
  let Good : Set (ContactGraphicalSample ℤ) :=
    (⋃ y : ℤ, ξ_mem y) ∩ (⋃ B : ℤ, ⋂ y : {y : ℤ // B < y}, (ξ_mem y.1)ᶜ)
  have hGood_eq : Good = {ω |
      ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t).Nonempty ∧
      BddAbove ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t)} := by
    ext ω
    simp only [Good, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_compl_iff,
      Subtype.forall, ξ_mem, Set.mem_ofPred_eq, Set.Nonempty, BddAbove, upperBounds]
    refine and_congr Iff.rfl ⟨fun ⟨B, hB⟩ ↦ ⟨B, fun y hy ↦ not_lt.mp fun hlt ↦ hB y hlt hy⟩,
      fun ⟨B, hB⟩ ↦ ⟨B, fun y hlt hy ↦ not_le_of_gt hlt (hB hy)⟩⟩
  have hm_Good : MeasurableSet Good :=
    (MeasurableSet.iUnion hm_ξ).inter
      (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun y ↦ (hm_ξ y.1).compl)
  let SupEq : ℤ → Set (ContactGraphicalSample ℤ) := fun k ↦
    Good ∩ ξ_mem k ∩ (⋂ y : {y : ℤ // k < y}, (ξ_mem y.1)ᶜ)
  have hm_SupEq (k : ℤ) : MeasurableSet (SupEq k) :=
    (hm_Good.inter (hm_ξ k)).inter (MeasurableSet.iInter fun y ↦ (hm_ξ y.1).compl)
  have hpre : contactRightEdge rate t ⁻¹' {z} = if z = 0 then SupEq 0 ∪ Goodᶜ else SupEq z := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    by_cases hG : ω ∈ Good
    · obtain ⟨hne, hbdd⟩ := hGood_eq ▸ hG
      obtain ⟨hmem_r, hle_r⟩ := mem_infectedSet_contactRightEdge hne hbdd
      have hiff : contactRightEdge rate t ω = z ↔ ω ∈ SupEq z := by
        simp only [SupEq, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall, Set.mem_compl_iff,
          ξ_mem, Set.mem_ofPred_eq, hG, true_and]
        refine ⟨fun heq ↦ ⟨heq ▸ hmem_r, fun y hlt hy ↦ not_le_of_gt hlt (heq ▸ hle_r y hy)⟩,
          fun ⟨hz, hno⟩ ↦ le_antisymm (not_lt.mp fun hlt ↦ hno _ hlt hmem_r) (hle_r z hz)⟩
      by_cases hz0 : z = 0
      · subst hz0; simp [hiff, hG]
      · simp [hz0, hiff]
    · have hnot : ¬ (((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t).Nonempty ∧
          BddAbove ((canonicalHarrisEnv rate ω).infectedSet intLineGraph rate {0} t)) :=
        fun hc ↦ hG (hGood_eq.symm ▸ hc)
      have hr0 : contactRightEdge rate t ω = 0 := by
        rw [contactRightEdge_def, ite_eq_right hnot]
      have hnotS (k : ℤ) : ω ∉ SupEq k := fun hk ↦ hG hk.1.1
      by_cases hz0 : z = 0
      · subst hz0; simp [hr0, hG]
      · simp [hz0, hr0, Ne.symm hz0, hnotS z]
  rw [hpre]
  split_ifs
  · exact (hm_SupEq 0).union hm_Good.compl
  · exact hm_SupEq z

end RightEdge

/-! ### Continuous-time infection rays, renewal gluing, and segment truncation -/

section InfectionRays

variable {V : Type*}

private theorem spanningCoe_induce_adj_iff (G : SimpleGraph V) (S : Set V) (u v : V) :
    (G.induce S).spanningCoe.Adj u v ↔ u ∈ S ∧ v ∈ S ∧ G.Adj u v := by
  constructor
  · rintro ⟨_, ⟨u', hu'⟩, ⟨v', hv'⟩, hadj, rfl, rfl⟩
    exact ⟨hu', hv', hadj⟩
  · rintro ⟨hu, hv, hadj⟩
    exact ⟨hadj.ne, ⟨u, hu⟩, ⟨v, hv⟩, hadj, rfl, rfl⟩

private theorem spanningCoe_induce_mono (G : SimpleGraph V) {S T : Set V} (hST : S ⊆ T) :
    (G.induce S).spanningCoe ≤ (G.induce T).spanningCoe := fun _ _ h ↦ by
  rw [spanningCoe_induce_adj_iff] at h ⊢
  exact ⟨hST h.1, hST h.2.1, h.2.2⟩

/-- Continuous-time infection ray $\gamma : \mathbb{R} \to V$ on $[0, \infty)$ in a Harris
graphical environment $\omega$: for every $0 \le s \le t$, there is an open infection path from
$(s, \gamma(s))$ to $(t, \gamma(t))$ confined to the trajectory image $\gamma([s, t])$. -/
def IsInfectionRay (G : SimpleGraph V) (rate : ℝ) (ω : HarrisEnv V) (γ : ℝ → V) : Prop :=
  ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
    ω.HasOpenPath ((G.induce (γ '' Set.Icc s t)).spanningCoe) rate s (γ s) t (γ t)

/-- Definitional characterization of `IsInfectionRay`. -/
@[simp, grind =]
theorem isInfectionRay_iff {G : SimpleGraph V} {rate : ℝ} {ω : HarrisEnv V} {γ : ℝ → V} :
    IsInfectionRay G rate ω γ ↔
      ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
        ω.HasOpenPath ((G.induce (γ '' Set.Icc s t)).spanningCoe) rate s (γ s) t (γ t) := Iff.rfl

/-- Any `IsInfectionRay` yields an open infection path in the ambient graph `G` between any two
times $0 \le s \le t$. -/
theorem IsInfectionRay.hasOpenPath {G : SimpleGraph V} {rate : ℝ} {ω : HarrisEnv V} {γ : ℝ → V}
    (hγ : IsInfectionRay G rate ω γ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ω.HasOpenPath G rate s (γ s) t (γ t) :=
  (hγ hs hst).mono (G.spanningCoe_induce_le _) le_rfl

/-- At every nonnegative time $t \ge 0$, an `IsInfectionRay` lies in the infected set started from
$\{\gamma(0)\}$. -/
theorem IsInfectionRay.mem_infectedSet {G : SimpleGraph V} {rate : ℝ} {ω : HarrisEnv V} {γ : ℝ → V}
    (hγ : IsInfectionRay G rate ω γ) {t : ℝ} (ht : 0 ≤ t) :
    γ t ∈ ω.infectedSet G rate {γ 0} t :=
  ⟨γ 0, Set.mem_singleton _, hγ.hasOpenPath le_rfl ht⟩

/-- Positive nontrivial witness for `IsInfectionRay` jumping across distinct vertices $u \neq v$ at
time $1$. -/
theorem exists_isInfectionRay [Nontrivial V] :
    ∃ (G : SimpleGraph V) (ω : HarrisEnv V) (γ : ℝ → V),
      γ 0 ≠ γ 1 ∧ IsInfectionRay G 1 ω γ := by
  classical
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  let ω : HarrisEnv V := ⟨fun _ ↦ ∅, fun x y ↦ if x = u ∧ y = v then {(1, 0)} else ∅⟩
  have hrec_empty (z : V) (a b : ℝ) : ω.IsRecoveryFree z a b :=
    (HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun _ _ hτ ↦ by simp [ω] at hτ
  let γ : ℝ → V := fun t ↦ if t < 1 then u else v
  refine ⟨⊤, ω, γ, ?_, fun s t _ hst ↦ ?_⟩
  · simp [γ, huv]
  · by_cases ht1 : t < 1
    · have hs1 : s < 1 := hst.trans_lt ht1
      simpa [γ, hs1, ht1] using HarrisEnv.HasOpenPath.residence hst (hrec_empty u s t)
    · by_cases hs1 : s < 1
      · have hu_mem : u ∈ γ '' Set.Icc s t := ⟨s, ⟨le_rfl, hst⟩, by simp [γ, hs1]⟩
        have hv_mem : v ∈ γ '' Set.Icc s t := ⟨1, ⟨hs1.le, not_lt.mp ht1⟩, by simp [γ]⟩
        have harr : ω.HasActiveArrow (((⊤ : SimpleGraph V).induce (γ '' Set.Icc s t)).spanningCoe)
            1 u v 1 := by
          rw [HarrisEnv.hasActiveArrow_iff, spanningCoe_induce_adj_iff]
          exact ⟨⟨hu_mem, hv_mem, huv⟩, 0, ⟨le_rfl, zero_lt_one⟩, by simp [ω]⟩
        have hstep := HarrisEnv.HasOpenPath.arrowStep hs1.le (not_lt.mp ht1) (hrec_empty u s 1) harr
          (.residence (not_lt.mp ht1) (hrec_empty v 1 t))
        simpa [γ, hs1, ht1] using hstep
      · simpa [γ, hs1, ht1] using HarrisEnv.HasOpenPath.residence hst (hrec_empty v s t)

/-- Negative non-tautology witness for `IsInfectionRay` on any nontrivial vertex type `V`. -/
theorem exists_not_isInfectionRay [Nontrivial V] :
    ∃ (G : SimpleGraph V) (ω : HarrisEnv V) (γ : ℝ → V), ¬ IsInfectionRay G 1 ω γ := by
  obtain ⟨u, _⟩ := exists_pair_ne V
  refine ⟨⊤, ⟨fun _ ↦ {0}, fun _ _ ↦ ∅⟩, fun _ ↦ u, fun hγ ↦ ?_⟩
  exact (hγ le_rfl (le_refl (0 : ℝ))).not_mem_recoveries_left (Set.mem_singleton 0)

private theorem exists_cadlag_of_hasOpenPath {G : SimpleGraph V} {rate : ℝ} {ω : HarrisEnv V}
    (hns : ∀ (t : ℝ) (u₁ v₁ u₂ v₂ : V),
      ω.HasActiveArrow G rate u₁ v₁ t → ω.HasActiveArrow G rate u₂ v₂ t → u₁ = u₂ ∧ v₁ = v₂)
    {a b : ℝ} {u v : V} (hp : ω.HasOpenPath G rate a u b v)
    (hno_a : ∀ w : V, ¬ ω.HasActiveArrow G rate u w a) :
    ∃ γ : ℝ → V,
      γ a = u ∧ γ b = v ∧
      (∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b →
        ω.HasOpenPath ((G.induce (γ '' Set.Icc s t)).spanningCoe) rate s (γ s) t (γ t)) ∧
      (∀ t ∈ Set.Icc a b, ω.HasOpenPath G rate a u t (γ t)) := by
  classical
  induction hp with
  | @residence a₀ b₀ u₀ hab hrec =>
    refine ⟨fun _ ↦ u₀, rfl, rfl, fun s t hs hst htb ↦
      .residence hst (hrec.mono hs htb), fun t ht ↦
      .residence ht.1 (hrec.mono le_rfl ht.2)⟩
  | @arrowStep a₀ m₁ b₀ u₀ w₀ v₀ ham₁ hm₁b hrec harrow _ ih =>
    have hlt_am₁ : a₀ < m₁ := lt_of_le_of_ne ham₁ fun heq ↦ hno_a w₀ (heq ▸ harrow)
    have hno_m₁ : ∀ z : V, ¬ ω.HasActiveArrow G rate w₀ z m₁ := fun z hz ↦
      G.loopless.irrefl u₀ ((hns m₁ u₀ w₀ w₀ z harrow hz).1 ▸ harrow.adj)
    obtain ⟨γ_r, hγ_m₁, hγ_b, hγ_seg, hγ_pre⟩ := ih hno_m₁
    let γ : ℝ → V := fun r ↦ if r < m₁ then u₀ else γ_r r
    have hγa : γ a₀ = u₀ := by simp [γ, hlt_am₁]
    have hγb : γ b₀ = v₀ := by simp [γ, not_lt.mpr hm₁b, hγ_b]
    refine ⟨γ, hγa, hγb, fun s t hs hst htb ↦ ?_, fun t ht ↦ ?_⟩
    · by_cases htm : t < m₁
      · have hsm : s < m₁ := hst.trans_lt htm
        simpa [γ, hsm, htm] using HarrisEnv.HasOpenPath.residence hst (hrec.mono hs htm.le)
      · have hm₁t : m₁ ≤ t := not_lt.mp htm
        by_cases hsm : s < m₁
        · have hu_in : u₀ ∈ γ '' Set.Icc s t := ⟨s, ⟨le_rfl, hst⟩, by simp [γ, hsm]⟩
          have hw_in : w₀ ∈ γ '' Set.Icc s t := ⟨m₁, ⟨hsm.le, hm₁t⟩, by simp [γ, hγ_m₁]⟩
          have harr' : ω.HasActiveArrow ((G.induce (γ '' Set.Icc s t)).spanningCoe) rate
              u₀ w₀ m₁ := by
            rw [HarrisEnv.hasActiveArrow_iff, spanningCoe_induce_adj_iff]
            rw [HarrisEnv.hasActiveArrow_iff] at harrow
            exact ⟨⟨hu_in, hw_in, harrow.1⟩, harrow.2⟩
          have hsub_img : γ_r '' Set.Icc m₁ t ⊆ γ '' Set.Icc s t := by
            rintro _ ⟨r, ⟨hmr, hrt⟩, rfl⟩
            exact ⟨r, ⟨hsm.le.trans hmr, hrt⟩, by simp [γ, not_lt.mpr hmr]⟩
          have hp_tail := (hγ_seg m₁ t le_rfl hm₁t htb).mono
            (spanningCoe_induce_mono G hsub_img) le_rfl
          rw [hγ_m₁] at hp_tail
          have htot := HarrisEnv.HasOpenPath.arrowStep hsm.le hm₁t (hrec.mono hs le_rfl) harr'
            hp_tail
          simpa [γ, hsm, htm] using htot
        · have hm₁s : m₁ ≤ s := not_lt.mp hsm
          have himg_eq : γ '' Set.Icc s t = γ_r '' Set.Icc s t :=
            Set.image_congr fun r hr ↦ by simp [γ, not_lt.mpr (hm₁s.trans hr.1)]
          rw [himg_eq]
          simpa [γ, hsm, htm] using hγ_seg s t hm₁s hst htb
    · by_cases htm : t < m₁
      · simpa [γ, htm] using HarrisEnv.HasOpenPath.residence ht.1 (hrec.mono le_rfl htm.le)
      · have hm₁t : m₁ ≤ t := not_lt.mp htm
        simpa [γ, htm] using
          HarrisEnv.HasOpenPath.arrowStep ham₁ hm₁t hrec harrow (hγ_pre t ⟨hm₁t, ht.2⟩)

/-- Pathwise construction of a global `IsInfectionRay` by gluing open infection paths across
strictly separated renewal epochs $(\sigma_n)_{n \in \mathbb{N}}$ with $\sigma_0 = 0$ and
$\sigma_n + 1 \le \sigma_{n+1}$. -/
theorem exists_isInfectionRay_of_renewal_chain {G : SimpleGraph V} {rate : ℝ} {ω : HarrisEnv V}
    (hns : ∀ (t : ℝ) (u₁ v₁ u₂ v₂ : V),
      ω.HasActiveArrow G rate u₁ v₁ t → ω.HasActiveArrow G rate u₂ v₂ t → u₁ = u₂ ∧ v₁ = v₂)
    {σ : ℕ → ℝ} {x : ℕ → V} (hσ0 : σ 0 = 0) (hσ_step : ∀ n : ℕ, σ n + 1 ≤ σ (n + 1))
    (hno_σ : ∀ n : ℕ, ∀ w : V, ¬ ω.HasActiveArrow G rate (x n) w (σ n))
    (hpath : ∀ n : ℕ, ω.HasOpenPath G rate (σ n) (x n) (σ (n + 1)) (x (n + 1))) :
    ∃ γ : ℝ → V,
      IsInfectionRay G rate ω γ ∧
      (∀ n : ℕ, γ (σ n) = x n) ∧
      (∀ n : ℕ, ∀ t ∈ Set.Icc (σ n) (σ (n + 1)), ω.HasOpenPath G rate (σ n) (x n) t (γ t)) := by
  classical
  have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun n ↦ by linarith [hσ_step n]
  have hσ_ge (n : ℕ) : (n : ℝ) ≤ σ n := by
    induction n with
    | zero => simp [hσ0]
    | succ k ih => push_cast; linarith [hσ_step k]
  choose γ_seg hseg_l hseg_r hseg_ray hseg_pre using fun n ↦
    exists_cadlag_of_hasOpenPath hns (hpath n) (hno_σ n)
  have hex_gt (r : ℝ) : ∃ k : ℕ, r < σ (k + 1) := by
    obtain ⟨k, hk⟩ := exists_nat_gt r
    exact ⟨k, hk.trans_le ((Nat.cast_le.mpr (Nat.le_succ k)).trans (hσ_ge (k + 1)))⟩
  let idxOf : ℝ → ℕ := fun r ↦ Nat.find (hex_gt r)
  have hidx_lt (r : ℝ) : r < σ (idxOf r + 1) := Nat.find_spec (hex_gt r)
  have hidx_ge {r : ℝ} (hr : 0 ≤ r) : σ (idxOf r) ≤ r := by
    rcases eq_or_ne (idxOf r) 0 with h0 | hne
    · rw [h0, hσ0]; exact hr
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have hmin := Nat.find_min (hex_gt r) (show m < idxOf r by omega)
      rw [hm]; exact not_lt.mp hmin
  have hidx_unique {n : ℕ} {r : ℝ} (h1 : σ n ≤ r) (h2 : r < σ (n + 1)) : idxOf r = n := by
    refine le_antisymm (Nat.find_min' (hex_gt r) h2) ?_
    by_contra! hlt
    have hle_σ : σ (idxOf r + 1) ≤ σ n := hσ_mono.monotone (Nat.succ_le_of_lt hlt)
    linarith [hidx_lt r]
  let γ : ℝ → V := fun r ↦ if 0 ≤ r then γ_seg (idxOf r) r else x 0
  have hγ_on_Icc (n : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (σ n) (σ (n + 1))) : γ r = γ_seg n r := by
    have hr0 : 0 ≤ r := (Nat.cast_nonneg n).trans ((hσ_ge n).trans hr.1)
    rcases lt_or_eq_of_le hr.2 with hlt | rfl
    · dsimp only [γ]; rw [ite_eq_left hr0, hidx_unique hr.1 hlt]
    · dsimp only [γ]
      rw [ite_eq_left hr0, hidx_unique (le_refl _) (hσ_mono (Nat.lt_succ_self _)),
        hseg_l (n + 1), hseg_r n]
  have hγ_σ (n : ℕ) : γ (σ n) = x n := by
    rw [hγ_on_Icc n ⟨le_rfl, (hσ_mono (Nat.lt_succ_self n)).le⟩, hseg_l n]
  have hmulti : ∀ (d m : ℕ) {s t : ℝ},
      0 ≤ s → s ≤ t → σ m ≤ s → s ≤ σ (m + 1) → σ (m + d) ≤ t → t ≤ σ (m + d + 1) →
      ω.HasOpenPath ((G.induce (γ '' Set.Icc s t)).spanningCoe) rate s (γ s) t (γ t) := by
    intro d
    induction d with
    | zero =>
      intro m s t _ hst hms _ _ ht_hi
      have himg : γ '' Set.Icc s t = γ_seg m '' Set.Icc s t :=
        Set.image_congr fun r hr ↦ hγ_on_Icc m ⟨hms.trans hr.1, hr.2.trans ht_hi⟩
      rw [himg, hγ_on_Icc m ⟨hms, hst.trans ht_hi⟩, hγ_on_Icc m ⟨hms.trans hst, ht_hi⟩]
      exact hseg_ray m s t hms hst ht_hi
    | succ d ih =>
      intro m s t hs hst hms hs_hi ht_lo ht_hi
      let k := m + d + 1
      have hk_eq : m + (d + 1) + 1 = k + 1 := by dsimp [k]; omega
      have ht_hi' : t ≤ σ (k + 1) := hk_eq ▸ ht_hi
      have ht_lo' : σ k ≤ t := by simpa [k, Nat.add_assoc] using ht_lo
      have hsmid : s ≤ σ k := hs_hi.trans (hσ_mono.monotone (by dsimp [k]; omega))
      have hp₁ := (ih m hs hsmid hms hs_hi (hσ_mono.monotone (by omega)) le_rfl).mono
        (spanningCoe_induce_mono G (Set.image_mono (Set.Icc_subset_Icc_right ht_lo'))) le_rfl
      have himg₂ : γ '' Set.Icc (σ k) t = γ_seg k '' Set.Icc (σ k) t :=
        Set.image_congr fun r hr ↦ hγ_on_Icc k ⟨hr.1, hr.2.trans ht_hi'⟩
      have hp₂_raw : ω.HasOpenPath ((G.induce (γ '' Set.Icc (σ k) t)).spanningCoe) rate
          (σ k) (γ (σ k)) t (γ t) := by
        rw [himg₂, hγ_on_Icc k ⟨le_rfl, (hσ_mono (Nat.lt_succ_self k)).le⟩,
          hγ_on_Icc k ⟨ht_lo', ht_hi'⟩]
        exact hseg_ray k (σ k) t le_rfl ht_lo' ht_hi'
      have hp₂ := hp₂_raw.mono
        (spanningCoe_induce_mono G (Set.image_mono (Set.Icc_subset_Icc_left hsmid))) le_rfl
      exact hp₁.trans hp₂
  refine ⟨γ, fun s t hs hst ↦ ?_, hγ_σ, fun n t ht ↦ ?_⟩
  · have ht0 : 0 ≤ t := hs.trans hst
    have hm_le_k : idxOf s ≤ idxOf t := by
      by_contra! hgt
      have hle : σ (idxOf s) ≥ σ (idxOf t + 1) := hσ_mono.monotone (Nat.succ_le_of_lt hgt)
      linarith [hidx_ge hs, hidx_lt t]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm_le_k
    exact hmulti d (idxOf s) hs hst (hidx_ge hs) (hidx_lt s).le
      (hd ▸ hidx_ge ht0) (hd ▸ (hidx_lt t).le)
  · rw [hγ_on_Icc n ht]; exact hseg_pre n t ht

/-- Discrete intermediate-value truncation of a nonnegative `IsInfectionRay` on
`SimpleGraph.intLineGraph` onto the finite segment `SimpleGraph.pathGraph (n + 1)`: if
$\gamma(0) = 0$, $\gamma(t) \ge 0$ on $[0, T]$, and $\gamma(T) \ge n$, then there exists
$t \in [0, T]$ with an open path from $(0, 0)$ to $(t, n)$ inside `pathGraph (n + 1)`. -/
theorem exists_hasOpenPath_pathGraph_of_isInfectionRay {rate : ℝ} {ω : HarrisEnv ℤ}
    {γ : ℝ → ℤ} (hγ : IsInfectionRay intLineGraph rate ω γ) (hγ0 : γ 0 = 0)
    {T : ℝ} (hT : 0 ≤ T) (hnonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ γ t) (n : ℕ)
    (hreach : (n : ℤ) ≤ γ T) :
    ∃ t ∈ Set.Icc 0 T,
      (ω.comap (pathGraphIntEmbedding n)).HasOpenPath (pathGraph (n + 1)) rate
        0 0 t ⟨n, Nat.lt_succ_self n⟩ := by
  have hsub_nn : γ '' Set.Icc 0 T ⊆ {z : ℤ | 0 ≤ z} := by
    rintro _ ⟨r, hr, rfl⟩; exact hnonneg r hr
  have hp_nn : ω.HasOpenPath ((intLineGraph.induce {z : ℤ | 0 ≤ z}).spanningCoe)
      rate 0 0 T (γ T) := by
    have h0 := (hγ le_rfl hT).mono (spanningCoe_induce_mono intLineGraph hsub_nn) le_rfl
    rwa [hγ0] at h0
  have htrunc : ∀ {a b : ℝ} {u v : ℤ},
      ω.HasOpenPath ((intLineGraph.induce {z : ℤ | 0 ≤ z}).spanningCoe) rate a u b v →
      0 ≤ u → u ≤ (n : ℤ) → (n : ℤ) ≤ v →
      ∃ t ∈ Set.Icc a b,
        ω.HasOpenPath ((intLineGraph.induce {z : ℤ | 0 ≤ z ∧ z ≤ (n : ℤ)}).spanningCoe)
          rate a u t (n : ℤ) := by
    intro a b u v hp hu0 hun hnv
    induction hp with
    | @residence a₀ b₀ u₀ hab hrec =>
      have hun_eq : u₀ = (n : ℤ) := le_antisymm hun hnv
      subst hun_eq
      exact ⟨a₀, ⟨le_rfl, hab⟩, .residence le_rfl (hrec.mono le_rfl hab)⟩
    | @arrowStep a₀ m₁ b₀ u₀ w₀ v₀ ham₁ hm₁b hrec harrow _ ih =>
      rcases lt_or_eq_of_le hun with hlt | rfl
      · rw [HarrisEnv.hasActiveArrow_iff, spanningCoe_induce_adj_iff] at harrow
        obtain ⟨⟨_, hw0, hadj⟩, hrest_arr⟩ := harrow
        have hadj' := (intLineGraph_adj_iff_eq_add_or_sub u₀ w₀).mp hadj
        have hwn : w₀ ≤ (n : ℤ) := by omega
        obtain ⟨t, ht, hp_rest⟩ := ih hw0 hwn hnv
        have harr_seg : ω.HasActiveArrow
            ((intLineGraph.induce {z : ℤ | 0 ≤ z ∧ z ≤ (n : ℤ)}).spanningCoe) rate u₀ w₀ m₁ := by
          rw [HarrisEnv.hasActiveArrow_iff, spanningCoe_induce_adj_iff]
          exact ⟨⟨⟨hu0, hlt.le⟩, ⟨hw0, hwn⟩, hadj⟩, hrest_arr⟩
        exact ⟨t, ⟨ham₁.trans ht.1, ht.2⟩, .arrowStep ham₁ ht.1 hrec harr_seg hp_rest⟩
      · exact ⟨a₀, ⟨le_rfl, ham₁.trans hm₁b⟩, .residence le_rfl (hrec.mono le_rfl ham₁)⟩
  obtain ⟨t, ht, hp_seg⟩ := htrunc hp_nn le_rfl (Int.natCast_nonneg n) hreach
  refine ⟨t, ht, ?_⟩
  have hlift : ∀ {a b : ℝ} {u v : ℤ},
      ω.HasOpenPath ((intLineGraph.induce {z : ℤ | 0 ≤ z ∧ z ≤ (n : ℤ)}).spanningCoe)
        rate a u b v →
      ∀ (hu : 0 ≤ u ∧ u ≤ (n : ℤ)) (hv : 0 ≤ v ∧ v ≤ (n : ℤ)),
      (ω.comap (pathGraphIntEmbedding n)).HasOpenPath (pathGraph (n + 1)) rate
        a ⟨u.toNat, by omega⟩ b ⟨v.toNat, by omega⟩ := by
    intro a b u v hp hu hv
    induction hp with
    | @residence a₀ b₀ u₀ hab hrec =>
      refine .residence hab ((HarrisEnv.isRecoveryFree_comap_iff _ _ _ _ _).mpr ?_)
      simpa only [pathGraphIntEmbedding_apply, Int.toNat_of_nonneg hu.1] using hrec
    | @arrowStep a₀ m₁ b₀ u₀ w₀ v₀ ham₁ hm₁b hrec harrow _ ih =>
      rw [HarrisEnv.hasActiveArrow_iff, spanningCoe_induce_adj_iff] at harrow
      obtain ⟨⟨_, ⟨hw0, hwn⟩, hadj⟩, hrest_arr⟩ := harrow
      have hadj_path : (pathGraph (n + 1)).Adj ⟨u₀.toNat, by omega⟩ ⟨w₀.toNat, by omega⟩ := by
        have h1 := (intLineGraph_adj_iff_eq_add_or_sub u₀ w₀).mp hadj
        have hu_eq : (u₀.toNat : ℤ) = u₀ := Int.toNat_of_nonneg hu.1
        have hw_eq : (w₀.toNat : ℤ) = w₀ := Int.toNat_of_nonneg hw0
        rw [pathGraph_adj]; dsimp only; omega
      have harr_path : (ω.comap (pathGraphIntEmbedding n)).HasActiveArrow (pathGraph (n + 1)) rate
          ⟨u₀.toNat, by omega⟩ ⟨w₀.toNat, by omega⟩ m₁ := by
        rw [HarrisEnv.hasActiveArrow_iff]
        refine ⟨hadj_path, ?_⟩
        simpa only [HarrisEnv.comap_arrows, pathGraphIntEmbedding_apply,
          Int.toNat_of_nonneg hu.1, Int.toNat_of_nonneg hw0] using hrest_arr
      refine .arrowStep ham₁ hm₁b ((HarrisEnv.isRecoveryFree_comap_iff _ _ _ _ _).mpr ?_)
        harr_path (ih ⟨hw0, hwn⟩ hv)
      simpa only [pathGraphIntEmbedding_apply, Int.toNat_of_nonneg hu.1] using hrec
  simpa using hlift hp_seg ⟨le_rfl, Int.natCast_nonneg n⟩ ⟨Int.natCast_nonneg n, le_rfl⟩

end InfectionRays

end ProbabilityTheory
