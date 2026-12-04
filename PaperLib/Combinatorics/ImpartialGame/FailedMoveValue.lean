module

public import PaperLib.Combinatorics.ImpartialGame.FailedMove

/-!
# Independent Failed-Move Impartial Games: Almost Sure Termination, Bellman Value, and Remoteness

This module establishes the game-theoretic value, minimax equilibrium, and closed-form remoteness
formula for impartial normal-play games with independent Bernoulli(`p`) move failures (`0 < p ≤ 1`),
building on `PaperLib.Combinatorics.ImpartialGame.FailedMove` and
`PaperLib.Combinatorics.ImpartialGame.Remoteness`:

1. **One-step disintegration and almost sure termination (`\label{lem:bellman}`)**:
   `Digraph.playMeasure_terminatesEvent` (`P(terminates) = 1`) and
   `Digraph.playMeasure_real_player1WinsEvent_add_player2WinsEvent` (`P(P1 wins) + P(P2 wins) = 1`)
   under every history-dependent randomized strategy pair `(π₁, π₂)` for `0 < p ≤ 1`.
2. **Bellman value, stationary strategies, and minimax saddle point (`\label{lem:bellman}`)**:
   `Digraph.failedMoveValue`, `Digraph.optimalFailedMoveStrategy`, general stationary saddle-point
   inequalities `Digraph.le_playMeasure_real_player1WinsEvent_stationary`,
   `Digraph.playMeasure_real_player1WinsEvent_le_stationary`, and
   `Digraph.playMeasure_real_player1WinsEvent_stationary_eq` (with `optimal` specializations),
   maximin/minimax values `Digraph.sSup_sInf_playMeasure_real_player1WinsEvent` and
   `Digraph.sInf_sSup_playMeasure_real_player1WinsEvent`, and the one-step deviation identity
   `Digraph.one_step_failedMoveValue_sub` and `Digraph.one_step_failedMoveValue_eq_iff`.
3. **Closed-form value via Smith's remoteness and strategy invariance (`\label{thm:random}`,
   `\label{cor:invariance}`)**: `Digraph.failedMoveValue_eq_remoteness`,
   `Digraph.failedMoveValue_eq_half_add_remoteness`,
   `Digraph.isValueOptimal_iff_isRemotenessOptimal`,
   `Digraph.failedMoveValue_lt_half_iff_isPPosition`,
   `Digraph.half_lt_failedMoveValue_iff_isNPosition`, `Digraph.failedMoveValue_ne_half`,
   `Digraph.remoteness_eq_log_failedMoveValue`, and a `[Nontrivial]` witness on `Fin 3`.

## Main declarations

- `Digraph.playMeasure_terminatesEvent`,
  `Digraph.playMeasure_real_player1WinsEvent_add_player2WinsEvent`
- `Digraph.failedMoveValue`, `Digraph.failedMoveValue_def`,
  `Digraph.failedMoveValue_eq_zero_of_isSink`, `Digraph.failedMoveValue_of_not_isSink`,
  `Digraph.failedMoveValue_mem_Icc`
- `Digraph.le_playMeasure_real_player1WinsEvent_stationary`,
  `Digraph.playMeasure_real_player1WinsEvent_le_stationary`,
  `Digraph.playMeasure_real_player1WinsEvent_stationary_eq`
- `Digraph.optimalFailedMoveChoice`, `Digraph.optimalFailedMoveStrategy`,
  `Digraph.le_playMeasure_real_player1WinsEvent_optimal`,
  `Digraph.playMeasure_real_player1WinsEvent_le_optimal`,
  `Digraph.playMeasure_real_player1WinsEvent_optimal_optimal`,
  `Digraph.sSup_sInf_playMeasure_real_player1WinsEvent`,
  `Digraph.sInf_sSup_playMeasure_real_player1WinsEvent`
- `Digraph.one_step_failedMoveValue_sub`, `Digraph.one_step_failedMoveValue_eq_iff`
- `Digraph.failedMoveValue_eq_remoteness`, `Digraph.failedMoveValue_eq_half_add_remoteness`,
  `Digraph.isValueOptimal_iff_isRemotenessOptimal`
- `Digraph.failedMoveValue_lt_half_iff_isPPosition`,
  `Digraph.half_lt_failedMoveValue_iff_isNPosition`, `Digraph.failedMoveValue_ne_half`,
  `Digraph.remoteness_eq_log_failedMoveValue`
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Preorder ProbabilityTheory Relation Set
open scoped ENNReal NNReal Topology

namespace Digraph

section OneStepAndTermination
variable {V : Type*}

/-- Play state reached from `s₀` upon a successful attempt at legal option `t`. -/
abbrev succPlayState {G : Digraph V} {s₀ : V} (t : {t : V // G.Adj s₀ t}) : G.PlayState s₀ :=
  ⟨⟨t.1, .single t.2⟩, some ⟨t.1, .single t.2⟩, true⟩

/-- Play state reached from `s₀` upon a failed attempt at legal option `t`. -/
abbrev failPlayState {G : Digraph V} {s₀ : V} (t : {t : V // G.Adj s₀ t}) : G.PlayState s₀ :=
  ⟨⟨s₀, .refl⟩, some ⟨t.1, .single t.2⟩, false⟩

/-- If the initial position of a trajectory is a sink, its termination time is `0`. -/
theorem terminationTime_eq_zero_of_isSink {G : Digraph V} {s₀ : V}
    {ω : ℕ → G.PlayState s₀} (hs : G.IsSink (ω 0).pos.1) : G.terminationTime ω = 0 := by
  rw [terminationTime_def]
  exact le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨0, rfl, hs⟩) zero_le

/-- If `s₀` is not a sink and `ω 0` sits at `y.pos.1`, then prepending step `y` shifts the
termination time up by `1`. -/
theorem terminationTime_prependStep_of_not_isSink {G : Digraph V} {s₀ : V} (hs : ¬ G.IsSink s₀)
    {y : G.PlayState s₀} {ω : ℕ → G.PlayState y.pos.1} (hω0 : (ω 0).pos.1 = y.pos.1) :
    G.terminationTime (G.prependStep y ω) = G.terminationTime ω + 1 := by
  have hpos : ∀ m : ℕ, (G.prependStep y ω (m + 1)).pos.1 = (ω m).pos.1 := fun
    | 0 => by simpa using hω0.symm
    | _ + 1 => by simp
  set S : Set ℕ∞ := {n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧ G.IsSink (ω m).pos.1}
  set T : Set ℕ∞ := {n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧ G.IsSink (G.prependStep y ω m).pos.1}
  have hT : T = (· + 1) '' S := by
    ext n; simp only [T, S, mem_ofPred_eq, mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨(_ | k), rfl, hm⟩
      · exact (hs (by simpa using hm)).elim
      · exact ⟨(k : ℕ∞), ⟨k, rfl, (hpos k) ▸ hm⟩, by push_cast; rfl⟩
    · rintro ⟨_, ⟨k, rfl, hk⟩, rfl⟩
      exact ⟨k + 1, by push_cast; rfl, (hpos k).symm ▸ hk⟩
  rw [terminationTime_def, terminationTime_def]; change sInf T = sInf S + 1; rw [hT]
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · refine le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨sInf S, csInf_mem hS, rfl⟩) (le_csInf
      (hS.image _) ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact add_le_add_left (csInf_le (OrderBot.bddBelow _) hx) 1

/-- Under `playMeasure` started at a sink `s₀`, `terminationTime` equals `0` almost surely. -/
theorem playMeasure_terminationTime_eq_zero_of_isSink {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite) (p : ℝ)
    (π₁ π₂ : G.FailedMoveStrategy) {s₀ : V} (hs : G.IsSink s₀) :
    (G.playMeasure hwf hfin p π₁ π₂ s₀) {ω | G.terminationTime ω = (0 : ℕ∞)} = 1 :=
  le_antisymm prob_le_one <| (G.playMeasure_eval_zero_eq hwf hfin p π₁ π₂ s₀).symm.trans_le <|
    measure_mono fun _ hω ↦
      terminationTime_eq_zero_of_isSink (by rw [hω, initialPlayState_pos]; exact hs)

/-- Under `playMeasure` started at a non-sink `s₀`, `terminationTime = 0` has probability `0`. -/
theorem playMeasure_terminationTime_eq_zero_of_not_isSink {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite) (p : ℝ)
    (π₁ π₂ : G.FailedMoveStrategy) {s₀ : V} (hs : ¬ G.IsSink s₀) :
    (G.playMeasure hwf hfin p π₁ π₂ s₀) {ω | G.terminationTime ω = (0 : ℕ∞)} = 0 := by
  have hdisj : Disjoint {ω : ℕ → G.PlayState s₀ | G.terminationTime ω = (0 : ℕ∞)}
      {ω : ℕ → G.PlayState s₀ | ω 0 = G.initialPlayState s₀} :=
    Set.disjoint_left.mpr fun ω h0 hinit ↦ by
      have hne : ({n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧ G.IsSink (ω m).pos.1}).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        exact ENat.zero_ne_top (h0.symm.trans (by rw [terminationTime_def, hemp, sInf_empty]))
      rcases (show (0 : ℕ∞) ∈ _ by rw [← h0, terminationTime_def]; exact csInf_mem hne) with
        ⟨m, hm0, hmsink⟩
      obtain rfl : m = 0 := ENat.natCast_inj.mp hm0.symm
      exact hs (by rwa [hinit, initialPlayState_pos] at hmsink)
  have hmeas : MeasurableSet {ω : ℕ → G.PlayState s₀ | ω 0 = G.initialPlayState s₀} :=
    @measurable_pi_apply ℕ (fun _ ↦ G.PlayState s₀) _ 0 {G.initialPlayState s₀} trivial
  refine le_antisymm ((measure_mono hdisj.subset_compl_right).trans_eq ?_) zero_le
  rw [measure_compl hmeas (measure_ne_top _ _), measure_univ,
    G.playMeasure_eval_zero_eq hwf hfin p π₁ π₂ s₀, tsub_self]

/-- Helper evaluating a Lebesgue integral against step `0` of `failedMoveStepPMF`. -/
private lemma lintegral_failedMoveStepPMF_zero {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (π₁ π₂ : G.FailedMoveStrategy) {s₀ : V} (hs : ¬ G.IsSink s₀)
    (F : G.PlayState s₀ → ℝ≥0∞) :
    ∫⁻ y, F y ∂(G.failedMoveStepPMF p π₁ π₂ s₀ 0 (fun _ ↦ G.initialPlayState s₀)).toMeasure =
      ∑' t : {t : V // G.Adj s₀ t}, (π₁.chooseOption [] s₀ hs) t *
        (ENNReal.ofReal p * F (succPlayState t) +
          ENNReal.ofReal (1 - p) * F (failPlayState t)) := by
  classical
  have : Finite (G.PlayState s₀) := finite_playState hwf hfin s₀
  have : Fintype (G.PlayState s₀) := Fintype.ofFinite _
  have : Finite {t : V // G.Adj s₀ t} := (hfin s₀).to_subtype
  have : Fintype {t : V // G.Adj s₀ t} := Fintype.ofFinite _
  rw [G.failedMoveStepPMF_zero_of_not_isSink p π₁ π₂ hs, lintegral_fintype, tsum_fintype]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hinner : ∀ g : G.PlayState s₀ → ℝ≥0∞,
      ∑ y : G.PlayState s₀, F y * ((π₁.chooseOption [] s₀ hs) t * g y) =
        (π₁.chooseOption [] s₀ hs) t * ∑ y : G.PlayState s₀, F y * g y := fun g ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hinner]; congr 1
  have hterm : ∀ y : G.PlayState s₀,
      F y * ((bernoulliBoolPMF (toUnitInterval p)).map fun b ↦
          if b then succPlayState t else failPlayState t) y =
        (if y = succPlayState t then ENNReal.ofReal p * F y else 0) +
        (if y = failPlayState t then ENNReal.ofReal (1 - p) * F y else 0) := fun y ↦ by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool,
      bernoulliBoolPMF_true, bernoulliBoolPMF_false, coe_toUnitInterval hp0 hp1]
    simp only [↓reduceIte, Bool.false_eq_true, mul_add]
    congr 1 <;> (split_ifs <;> simp [mul_comm])
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **One-step disintegration for any measurable event** `E` at a non-sink `s₀`. -/
theorem playMeasure_apply_eq_tsum_step_zero {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (π₁ π₂ : G.FailedMoveStrategy) {s₀ : V} (hs : ¬ G.IsSink s₀)
    {E : Set (ℕ → G.PlayState s₀)} (hE : MeasurableSet E) :
    (G.playMeasure hwf hfin p π₁ π₂ s₀) E =
      ∑' t : {t : V // G.Adj s₀ t}, (π₁.chooseOption [] s₀ hs) t *
        (ENNReal.ofReal p *
          (G.playMeasure hwf hfin p (π₂.prependHistory [(succPlayState t).toRaw])
            (π₁.prependHistory [(succPlayState t).toRaw]) t.1)
            (G.prependStep (succPlayState t) ⁻¹' E) +
        ENNReal.ofReal (1 - p) *
          (G.playMeasure hwf hfin p (π₂.prependHistory [(failPlayState t).toRaw])
            (π₁.prependHistory [(failPlayState t).toRaw]) s₀)
            (G.prependStep (failPlayState t) ⁻¹' E)) := by
  have : Finite (G.PlayState s₀) := finite_playState hwf hfin s₀
  rw [G.playMeasure_eq_bind_step_zero hwf hfin p π₁ π₂ s₀,
    Measure.bind_apply hE (measurable_of_countable _).aemeasurable]
  simp_rw [Measure.map_apply (G.measurable_prependStep hwf hfin _) hE]
  exact lintegral_failedMoveStepPMF_zero hwf hfin hp0 hp1 π₁ π₂ hs _

private lemma playMeasure_preimage_prependStep_eq {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (p : ℝ) (π₁ π₂ : G.FailedMoveStrategy) {s₀ : V}
    (y : G.PlayState s₀) {E : Set (ℕ → G.PlayState s₀)} {F : Set (ℕ → G.PlayState y.pos.1)}
    (hiff : ∀ ω : ℕ → G.PlayState y.pos.1, ω 0 = G.initialPlayState y.pos.1 →
      (G.prependStep y ω ∈ E ↔ ω ∈ F)) :
    (G.playMeasure hwf hfin p π₁ π₂ y.pos.1) (G.prependStep y ⁻¹' E) =
      (G.playMeasure hwf hfin p π₁ π₂ y.pos.1) F := by
  have hae : ∀ᵐ ω ∂(G.playMeasure hwf hfin p π₁ π₂ y.pos.1),
      ω 0 = G.initialPlayState y.pos.1 := by
    rw [ae_iff]
    have hmeas : MeasurableSet {ω : ℕ → G.PlayState y.pos.1 | ω 0 = G.initialPlayState y.pos.1} :=
      @measurable_pi_apply ℕ (fun _ ↦ G.PlayState y.pos.1) _ 0 {G.initialPlayState y.pos.1} trivial
    change (G.playMeasure hwf hfin p π₁ π₂ y.pos.1)
      ({ω : ℕ → G.PlayState y.pos.1 | ω 0 = G.initialPlayState y.pos.1})ᶜ = 0
    rw [measure_compl hmeas (measure_ne_top _ _), measure_univ,
      G.playMeasure_eval_zero_eq hwf hfin p π₁ π₂ y.pos.1, tsub_self]
  exact measure_congr (by filter_upwards [hae] with ω hω; exact hiff ω hω)

private lemma enat_add_one_eq_natCast_succ {a : ℕ∞} {n : ℕ} :
    a + 1 = ((n + 1 : ℕ) : ℕ∞) ↔ a = (n : ℕ∞) := by
  cases a with
  | top =>
    exact iff_of_false (by rw [top_add]; exact (ENat.natCast_ne_top _).symm)
      (ENat.natCast_ne_top _).symm
  | coe k =>
    rw [← Nat.cast_one, ← Nat.cast_add, ENat.natCast_inj, ENat.natCast_inj,
      Nat.add_right_cancel_iff]

/-- One-step disintegration for the hitting-time event `{terminationTime = n + 1}` at a non-sink
`s₀`. -/
theorem playMeasure_terminationTime_succ_eq_tsum {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (π₁ π₂ : G.FailedMoveStrategy) {s₀ : V} (hs : ¬ G.IsSink s₀) (n : ℕ) :
    (G.playMeasure hwf hfin p π₁ π₂ s₀) {ω | G.terminationTime ω = ((n + 1 : ℕ) : ℕ∞)} =
      ∑' t : {t : V // G.Adj s₀ t}, (π₁.chooseOption [] s₀ hs) t *
        (ENNReal.ofReal p *
          (G.playMeasure hwf hfin p (π₂.prependHistory [(succPlayState t).toRaw])
            (π₁.prependHistory [(succPlayState t).toRaw]) t.1)
            {ω | G.terminationTime ω = (n : ℕ∞)} +
        ENNReal.ofReal (1 - p) *
          (G.playMeasure hwf hfin p (π₂.prependHistory [(failPlayState t).toRaw])
            (π₁.prependHistory [(failPlayState t).toRaw]) s₀)
            {ω | G.terminationTime ω = (n : ℕ∞)}) := by
  rw [playMeasure_apply_eq_tsum_step_zero hwf hfin hp0 hp1 π₁ π₂ hs
    (G.measurableSet_terminationTime_eq_nat (n + 1))]
  refine tsum_congr fun t ↦ ?_
  have hshift : ∀ (y : G.PlayState s₀) (ω : ℕ → G.PlayState y.pos.1),
      ω 0 = G.initialPlayState y.pos.1 →
      (G.prependStep y ω ∈ {ω' | G.terminationTime ω' = ((n + 1 : ℕ) : ℕ∞)} ↔
        ω ∈ {ω' | G.terminationTime ω' = (n : ℕ∞)}) := fun y ω hω0 ↦ by
    simp only [mem_ofPred_eq]
    rw [terminationTime_prependStep_of_not_isSink hs (by rw [hω0, initialPlayState_pos])]
    exact enat_add_one_eq_natCast_succ
  rw [playMeasure_preimage_prependStep_eq hwf hfin p _ _ (succPlayState t) (hshift _),
    playMeasure_preimage_prependStep_eq hwf hfin p _ _ (failPlayState t) (hshift _)]

/-- **Almost sure termination**: for every `0 < p ≤ 1`, every starting position `s₀`, and every
history-dependent randomized strategy pair `(π₁, π₂)`, the failed-move game terminates almost
surely. -/
theorem playMeasure_terminatesEvent {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (π₁ π₂ : G.FailedMoveStrategy) (s₀ : V) :
    (G.playMeasure hwf hfin p π₁ π₂ s₀) (G.terminatesEvent s₀) = 1 := by
  suffices hzero : ∀ s : V, ∀ σ₁ σ₂ : G.FailedMoveStrategy,
      (G.playMeasure hwf hfin p σ₁ σ₂ s) (G.terminatesEvent s)ᶜ = 0 by
    have h := hzero s₀ π₁ π₂
    rw [measure_compl (G.measurableSet_terminatesEvent s₀) (measure_ne_top _ _),
      measure_univ, tsub_eq_zero_iff_le] at h
    exact le_antisymm prob_le_one h
  intro s
  induction s using hwf.induction with
  | h s ih =>
    by_cases hs : G.IsSink s
    · intro σ₁ σ₂
      have hterm : (G.playMeasure hwf hfin p σ₁ σ₂ s) (G.terminatesEvent s) = 1 :=
        le_antisymm prob_le_one <|
          (playMeasure_terminationTime_eq_zero_of_isSink hwf hfin p σ₁ σ₂ hs).symm.trans_le <|
            measure_mono fun ω h0 ↦ by
              rw [mem_terminatesEvent_iff_terminationTime_ne_top, h0]; exact ENat.zero_ne_top
      rw [measure_compl (G.measurableSet_terminatesEvent s) (measure_ne_top _ _),
        measure_univ, hterm, tsub_self]
    · have hpow : ∀ k : ℕ, ∀ σ₁ σ₂ : G.FailedMoveStrategy,
          (G.playMeasure hwf hfin p σ₁ σ₂ s) (G.terminatesEvent s)ᶜ ≤
            ENNReal.ofReal ((1 - p) ^ k) := fun k ↦ by
        induction k with
        | zero =>
          intro σ₁ σ₂
          simpa using prob_le_one (μ := G.playMeasure hwf hfin p σ₁ σ₂ s)
            (s := (G.terminatesEvent s)ᶜ)
        | succ k ihk =>
          intro σ₁ σ₂
          rw [playMeasure_apply_eq_tsum_step_zero hwf hfin hp0.le hp1 σ₁ σ₂ hs
            (G.measurableSet_terminatesEvent s).compl]
          have hshift : ∀ (y : G.PlayState s) (ω : ℕ → G.PlayState y.pos.1),
              ω 0 = G.initialPlayState y.pos.1 →
              (G.prependStep y ω ∈ (G.terminatesEvent s)ᶜ ↔ ω ∈ (G.terminatesEvent y.pos.1)ᶜ) :=
            fun y ω hω0 ↦ by
              simp only [mem_compl_iff, mem_terminatesEvent_iff_terminationTime_ne_top, not_not]
              rw [terminationTime_prependStep_of_not_isSink hs (by rw [hω0, initialPlayState_pos])]
              simp
          have hle : ∀ t : {t : V // G.Adj s t},
              (σ₁.chooseOption [] s hs) t *
                (ENNReal.ofReal p *
                  (G.playMeasure hwf hfin p (σ₂.prependHistory [(succPlayState t).toRaw])
                    (σ₁.prependHistory [(succPlayState t).toRaw]) t.1)
                    (G.prependStep (succPlayState t) ⁻¹' (G.terminatesEvent s)ᶜ) +
                ENNReal.ofReal (1 - p) *
                  (G.playMeasure hwf hfin p (σ₂.prependHistory [(failPlayState t).toRaw])
                    (σ₁.prependHistory [(failPlayState t).toRaw]) s)
                    (G.prependStep (failPlayState t) ⁻¹' (G.terminatesEvent s)ᶜ)) ≤
              (σ₁.chooseOption [] s hs) t * ENNReal.ofReal ((1 - p) ^ (k + 1)) := fun t ↦ by
            rw [playMeasure_preimage_prependStep_eq hwf hfin p _ _ (succPlayState t) (hshift _),
              playMeasure_preimage_prependStep_eq hwf hfin p _ _ (failPlayState t) (hshift _),
              ih t.1 t.2, mul_zero, zero_add]
            refine mul_le_mul_right ?_ _
            calc ENNReal.ofReal (1 - p) * (G.playMeasure hwf hfin p _ _ s) (G.terminatesEvent s)ᶜ
                ≤ ENNReal.ofReal (1 - p) * ENNReal.ofReal ((1 - p) ^ k) :=
                  mul_le_mul_right (ihk _ _) _
              _ = ENNReal.ofReal ((1 - p) ^ (k + 1)) := by
                  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hp1), pow_succ']
          calc _ ≤ ∑' t : {t : V // G.Adj s t},
                (σ₁.chooseOption [] s hs) t * ENNReal.ofReal ((1 - p) ^ (k + 1)) := tsum_le_tsum hle
            _ = (∑' t : {t : V // G.Adj s t}, (σ₁.chooseOption [] s hs) t) *
                ENNReal.ofReal ((1 - p) ^ (k + 1)) := ENNReal.tsum_mul_right
            _ = ENNReal.ofReal ((1 - p) ^ (k + 1)) := by rw [PMF.tsum_coe, one_mul]
      intro σ₁ σ₂
      have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 - p) ^ k)) atTop (nhds 0) := by
        have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp1) (by linarith))
        rwa [ENNReal.ofReal_zero] at hcomp
      exact le_antisymm (ge_of_tendsto' htend fun k ↦ hpow k σ₁ σ₂) zero_le

/-- Because the failed-move game terminates almost surely, the winning probabilities of Player 1
and Player 2 sum to `1` under every history-dependent randomized strategy pair for `0 < p ≤ 1`. -/
theorem playMeasure_real_player1WinsEvent_add_player2WinsEvent {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (π₁ π₂ : G.FailedMoveStrategy) (s₀ : V) :
    (G.playMeasure hwf hfin p π₁ π₂ s₀).real (G.player1WinsEvent s₀) +
      (G.playMeasure hwf hfin p π₁ π₂ s₀).real (G.player2WinsEvent s₀) = 1 := by
  rw [← measureReal_union (G.disjoint_player1WinsEvent_player2WinsEvent s₀)
    (G.measurableSet_player2WinsEvent s₀), G.player1WinsEvent_union_player2WinsEvent s₀,
    measureReal_def, G.playMeasure_terminatesEvent hwf hfin hp0 hp1 π₁ π₂ s₀, ENNReal.toReal_one]

/-- At a sink `s₀`, Player 1 wins with probability `0`. -/
theorem playMeasure_real_player1WinsEvent_of_isSink {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite) (p : ℝ)
    (π₁ π₂ : G.FailedMoveStrategy) {s₀ : V} (hs : G.IsSink s₀) :
    (G.playMeasure hwf hfin p π₁ π₂ s₀).real (G.player1WinsEvent s₀) = 0 := by
  have hsub : G.player1WinsEvent s₀ ⊆
      ({ω : ℕ → G.PlayState s₀ | G.terminationTime ω = (0 : ℕ∞)})ᶜ := fun ω hω h0 ↦ by
    rcases mem_player1WinsEvent_iff.mp hω with ⟨m, hodd, hm⟩
    obtain rfl : m = 0 := ENat.natCast_inj.mp (hm.symm.trans h0)
    exact Nat.not_odd_zero hodd
  have hmeas0 : MeasurableSet {ω : ℕ → G.PlayState s₀ | G.terminationTime ω = (0 : ℕ∞)} := by
    simpa using G.measurableSet_terminationTime_eq_nat (s₀ := s₀) 0
  have hzero : (G.playMeasure hwf hfin p π₁ π₂ s₀) (G.player1WinsEvent s₀) = 0 := by
    refine le_antisymm ((measure_mono hsub).trans_eq ?_) zero_le
    rw [measure_compl hmeas0 (measure_ne_top _ _), measure_univ,
      playMeasure_terminationTime_eq_zero_of_isSink hwf hfin p π₁ π₂ hs, tsub_self]
  rw [measureReal_def, hzero, ENNReal.toReal_zero]

/-- One-step real-valued recursion for Player 1's winning probability at a non-sink `s₀`. -/
private lemma playMeasure_real_player1WinsEvent_eq_sum_step_zero {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (π₁ π₂ : G.FailedMoveStrategy)
    {s₀ : V} (hs : ¬ G.IsSink s₀) :
    (G.playMeasure hwf hfin p π₁ π₂ s₀).real (G.player1WinsEvent s₀) =
      ∑' t : {t : V // G.Adj s₀ t}, ((π₁.chooseOption [] s₀ hs) t).toReal *
        (p * (1 - (G.playMeasure hwf hfin p (π₂.prependHistory [(succPlayState t).toRaw])
            (π₁.prependHistory [(succPlayState t).toRaw]) t.1).real (G.player1WinsEvent t.1)) +
          (1 - p) * (1 - (G.playMeasure hwf hfin p (π₂.prependHistory [(failPlayState t).toRaw])
            (π₁.prependHistory [(failPlayState t).toRaw]) s₀).real (G.player1WinsEvent s₀))) := by
  classical
  have : Finite {t : V // G.Adj s₀ t} := (hfin s₀).to_subtype
  have : Fintype {t : V // G.Adj s₀ t} := Fintype.ofFinite _
  have hshift : ∀ (y : G.PlayState s₀) (ω : ℕ → G.PlayState y.pos.1),
      ω 0 = G.initialPlayState y.pos.1 →
      (G.prependStep y ω ∈ G.player1WinsEvent s₀ ↔ ω ∈ G.player2WinsEvent y.pos.1) := by
    intro y ω hω0; simp only [mem_player1WinsEvent_iff, mem_player2WinsEvent_iff]
    rw [terminationTime_prependStep_of_not_isSink hs (by rw [hω0, initialPlayState_pos])]
    refine ⟨?_, fun ⟨k, hev, hk⟩ ↦ ⟨k + 1, hev.add_one, enat_add_one_eq_natCast_succ.mpr hk⟩⟩
    rintro ⟨(_ | k), hodd, hm⟩
    · exact (Nat.not_odd_zero hodd).elim
    · exact ⟨k, Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd),
        enat_add_one_eq_natCast_succ.mp hm⟩
  rw [measureReal_def, playMeasure_apply_eq_tsum_step_zero hwf hfin hp0.le hp1 π₁ π₂ hs
    (G.measurableSet_player1WinsEvent s₀), tsum_fintype, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [playMeasure_preimage_prependStep_eq hwf hfin p _ _ (succPlayState t) (hshift _),
      playMeasure_preimage_prependStep_eq hwf hfin p _ _ (failPlayState t) (hshift _),
      ENNReal.toReal_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
      ← measureReal_def, ← measureReal_def]
    let σ₂t := π₂.prependHistory [(succPlayState t).toRaw]
    let σ₁t := π₁.prependHistory [(succPlayState t).toRaw]
    let σ₂s := π₂.prependHistory [(failPlayState t).toRaw]
    let σ₁s := π₁.prependHistory [(failPlayState t).toRaw]
    have h1 := G.playMeasure_real_player1WinsEvent_add_player2WinsEvent hwf hfin hp0 hp1 σ₂t σ₁t t.1
    have h2 := G.playMeasure_real_player1WinsEvent_add_player2WinsEvent hwf hfin hp0 hp1 σ₂s σ₁s s₀
    rw [show (G.playMeasure hwf hfin p σ₂t σ₁t t.1).real (G.player2WinsEvent t.1) =
        1 - (G.playMeasure hwf hfin p σ₂t σ₁t t.1).real (G.player1WinsEvent t.1) by linarith,
      show (G.playMeasure hwf hfin p σ₂s σ₁s s₀).real (G.player2WinsEvent s₀) =
        1 - (G.playMeasure hwf hfin p σ₂s σ₁s s₀).real (G.player1WinsEvent s₀) by linarith]
  · intro t _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩)

end OneStepAndTermination

section BellmanValue
variable {V : Type*}

/-- The Bellman value function `w_p(s)` of the impartial game with independent Bernoulli(`p`)
move failures, defined by well-founded recursion on `flip G.Adj`: `0` at sinks and
`(1 - p * min_{s → t} w_p(t)) / (2 - p)` at non-sinks. -/
def failedMoveValue (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (p : ℝ) : V → ℝ :=
  hwf.fix fun s f ↦ by
    classical
    exact if hs : (G.outNeighborSet s).Nonempty then
      (1 - p * ((hfin s).toFinset.attach.image fun t ↦
        f t.1 ((hfin s).mem_toFinset.mp t.2)).min'
        (by
          obtain ⟨t, ht⟩ := hs
          exact ⟨f t ht, Finset.mem_image.mpr ⟨⟨t, (hfin s).mem_toFinset.mpr ht⟩,
            Finset.mem_attach _ _, rfl⟩⟩)) / (2 - p)
    else 0

/-- Definitional recurrence of `Digraph.failedMoveValue`. -/
lemma failedMoveValue_def (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (p : ℝ) (s : V) :
    G.failedMoveValue hwf hfin p s =
      @ite _ (G.outNeighborSet s).Nonempty (Classical.propDecidable _)
        ((1 - p * sInf (G.failedMoveValue hwf hfin p '' G.outNeighborSet s)) / (2 - p)) 0 := by
  classical
  conv_lhs => rw [failedMoveValue, WellFounded.fix_eq]
  set S : Finset ℝ := (hfin s).toFinset.attach.image fun t ↦ G.failedMoveValue hwf hfin p t.1
  have hcoe : (S : Set ℝ) = G.failedMoveValue hwf hfin p '' G.outNeighborSet s := by
    ext x
    simp only [S, Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_attach, true_and,
      Subtype.exists, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨a, ha, heq⟩ ↦ ⟨a, ha, heq⟩, fun ⟨a, ha, heq⟩ ↦ ⟨a, ha, heq⟩⟩
  change (if hs : (G.outNeighborSet s).Nonempty then
      (1 - p * S.min' (by
        obtain ⟨t, ht⟩ := hs
        exact ⟨G.failedMoveValue hwf hfin p t, Finset.mem_image.mpr
          ⟨⟨t, (hfin s).mem_toFinset.mpr ht⟩, Finset.mem_attach _ _, rfl⟩⟩)) / (2 - p)
    else 0) = _
  by_cases hs : (G.outNeighborSet s).Nonempty
  · have hS : S.Nonempty := by
      obtain ⟨t, ht⟩ := hs
      exact ⟨G.failedMoveValue hwf hfin p t, Finset.mem_image.mpr
        ⟨⟨t, (hfin s).mem_toFinset.mpr ht⟩, Finset.mem_attach _ _, rfl⟩⟩
    rw [dite_eq_left hs, ite_eq_left hs, ← hcoe, ← Finset.inf'_id_eq_csInf S hS]
    rfl
  · rw [dite_eq_right hs, ite_eq_right hs]

/-- At any sink, `failedMoveValue` equals `0`. -/
@[simp] theorem failedMoveValue_eq_zero_of_isSink {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {p : ℝ} {s : V} (hs : G.IsSink s) :
    G.failedMoveValue hwf hfin p s = 0 := by
  rw [failedMoveValue_def]
  exact ite_eq_right (Set.not_nonempty_iff_eq_empty.mpr
    (isSink_iff_outNeighborSet_eq_empty.mp hs))

/-- At any non-sink, `failedMoveValue` satisfies the Bellman equation
`w_p(s) = (1 - p * min_{s → t} w_p(t)) / (2 - p)`. -/
theorem failedMoveValue_of_not_isSink {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {p : ℝ} {s : V} (hs : ¬ G.IsSink s) :
    G.failedMoveValue hwf hfin p s =
      (1 - p * sInf (G.failedMoveValue hwf hfin p '' G.outNeighborSet s)) / (2 - p) := by
  rw [failedMoveValue_def]
  exact ite_eq_left (Set.nonempty_iff_ne_empty.mpr
    fun h ↦ hs (isSink_iff_outNeighborSet_eq_empty.mpr h))

/-- For every option `t` of `s`, the infimum of `failedMoveValue` over options of `s` is at most
`failedMoveValue t`. -/
theorem sInf_failedMoveValue_le_of_adj {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {p : ℝ} {s t : V} (hst : G.Adj s t) :
    sInf (G.failedMoveValue hwf hfin p '' G.outNeighborSet s) ≤
      G.failedMoveValue hwf hfin p t :=
  csInf_le ((hfin s).image (G.failedMoveValue hwf hfin p)).bddBelow ⟨t, hst, rfl⟩

/-- Every non-sink position `s` has a legal option `t` attaining the minimum of `failedMoveValue`
over `N⁺(s)`. -/
theorem exists_adj_failedMoveValue_eq_sInf {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} (p : ℝ) {s : V} (hs : ¬ G.IsSink s) :
    ∃ t : V, G.Adj s t ∧
      G.failedMoveValue hwf hfin p t =
        sInf (G.failedMoveValue hwf hfin p '' G.outNeighborSet s) := by
  have hne : (G.outNeighborSet s).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h ↦ hs (isSink_iff_outNeighborSet_eq_empty.mpr h)
  obtain ⟨t, hst, hteq⟩ :=
    ((hfin s).image (G.failedMoveValue hwf hfin p)).isCompact.sInf_mem (hne.image _)
  exact ⟨t, hst, hteq⟩

/-- For `0 ≤ p ≤ 1`, `failedMoveValue` always lies in `[0, 1]`. -/
theorem failedMoveValue_mem_Icc {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : V) :
    G.failedMoveValue hwf hfin p s ∈ Set.Icc (0 : ℝ) 1 := by
  induction s using hwf.induction with
  | h s ih =>
    by_cases hs : G.IsSink s
    · rw [failedMoveValue_eq_zero_of_isSink hs]; exact ⟨le_rfl, zero_le_one⟩
    · rw [failedMoveValue_of_not_isSink hs]
      obtain ⟨t, hst, ht⟩ := exists_adj_failedMoveValue_eq_sInf (hwf := hwf) (hfin := hfin) p hs
      rw [← ht]
      obtain ⟨ht0, ht1⟩ := ih t hst
      have hden : 0 < 2 - p := by linarith
      exact ⟨div_nonneg (by nlinarith) hden.le, (div_le_one hden).mpr (by nlinarith)⟩

/-- Deterministic choice of a legal option minimizing `failedMoveValue` at each non-sink `s`. -/
def optimalFailedMoveChoice (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (p : ℝ) (s : V) (hs : ¬ G.IsSink s) : {t : V // G.Adj s t} :=
  let h := G.exists_adj_failedMoveValue_eq_sInf (hwf := hwf) (hfin := hfin) p hs
  ⟨Classical.choose h, (Classical.choose_spec h).1⟩

/-- The option selected by `optimalFailedMoveChoice` attains the minimum `failedMoveValue` among
all options of `s`. -/
theorem optimalFailedMoveChoice_spec (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (p : ℝ) {s : V} (hs : ¬ G.IsSink s) :
    G.failedMoveValue hwf hfin p (G.optimalFailedMoveChoice hwf hfin p s hs).1 =
      sInf (G.failedMoveValue hwf hfin p '' G.outNeighborSet s) :=
  (Classical.choose_spec
    (G.exists_adj_failedMoveValue_eq_sInf (hwf := hwf) (hfin := hfin) p hs)).2

/-- The optimal deterministic stationary strategy selecting a `failedMoveValue`-minimizing option
at every non-sink position. -/
def optimalFailedMoveStrategy (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (p : ℝ) : G.FailedMoveStrategy :=
  FailedMoveStrategy.stationary (G.optimalFailedMoveChoice hwf hfin p)

@[simp] theorem optimalFailedMoveStrategy_chooseOption (G : Digraph V)
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite) (p : ℝ)
    (hist : List (RawStep V)) (s : V) (hs : ¬ G.IsSink s) :
    (G.optimalFailedMoveStrategy hwf hfin p).chooseOption hist s hs =
      PMF.pure (G.optimalFailedMoveChoice hwf hfin p s hs) := rfl

@[simp] theorem optimalFailedMoveStrategy_prependHistory (G : Digraph V)
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite) (p : ℝ)
    (pref : List (RawStep V)) :
    (G.optimalFailedMoveStrategy hwf hfin p).prependHistory pref =
      G.optimalFailedMoveStrategy hwf hfin p := rfl

/-- One-step algebraic deviation identity: attempting option `t` from `s` followed by optimal
continuation yields `w_p(s) - p * (w_p(t) - min_{s → u} w_p(u))`. -/
theorem one_step_failedMoveValue_sub {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) {p : ℝ} (hp1 : p ≤ 1) {s t : V} (hst : G.Adj s t) :
    p * (1 - G.failedMoveValue hwf hfin p t) + (1 - p) * (1 - G.failedMoveValue hwf hfin p s) =
      G.failedMoveValue hwf hfin p s -
        p * (G.failedMoveValue hwf hfin p t -
          sInf (G.failedMoveValue hwf hfin p '' G.outNeighborSet s)) := by
  rw [failedMoveValue_of_not_isSink (fun h ↦ h t hst)]
  have hden : 2 - p ≠ 0 := by linarith
  field_simp [hden]; ring

/-- For `0 < p ≤ 1`, attempting option `t` from `s` followed by optimal continuation achieves the
value `w_p(s)` if and only if `t` minimizes `w_p` among all options of `s`. -/
theorem one_step_failedMoveValue_eq_iff {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {s t : V}
    (hst : G.Adj s t) :
    p * (1 - G.failedMoveValue hwf hfin p t) + (1 - p) * (1 - G.failedMoveValue hwf hfin p s) =
      G.failedMoveValue hwf hfin p s ↔
    G.failedMoveValue hwf hfin p t =
      sInf (G.failedMoveValue hwf hfin p '' G.outNeighborSet s) := by
  rw [one_step_failedMoveValue_sub hwf hfin hp1 hst]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, sub_self, mul_zero, sub_zero]⟩
  rcases mul_eq_zero.mp (show p * (G.failedMoveValue hwf hfin p t -
      sInf (G.failedMoveValue hwf hfin p '' G.outNeighborSet s)) = 0 by linarith) with hp | hsub
  · exact (hp0.ne' hp).elim
  · linarith

/-- Helper bounding `playMeasure.real (player1WinsEvent s₀)` in `[0, 1]`. -/
private lemma playMeasure_real_player1WinsEvent_mem_Icc {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite) (p : ℝ)
    (π₁ π₂ : G.FailedMoveStrategy) (s₀ : V) :
    (G.playMeasure hwf hfin p π₁ π₂ s₀).real (G.player1WinsEvent s₀) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨measureReal_nonneg, ?_⟩
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- Mutual saddle-point proof for any `failedMoveValue`-minimizing choice rule `c` by well-founded
induction on `flip G.Adj` and one-step contraction in `(1 - p)^k`. -/
private lemma failedMoveValue_saddle_point {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {c : (s : V) → ¬ G.IsSink s → {t : V // G.Adj s t}}
    (hc : ∀ (s : V) (hs : ¬ G.IsSink s), G.failedMoveValue hwf hfin p (c s hs).1 =
      sInf (G.failedMoveValue hwf hfin p '' G.outNeighborSet s)) (s₀ : V) :
    (∀ π₂ : G.FailedMoveStrategy, G.failedMoveValue hwf hfin p s₀ ≤
      (G.playMeasure hwf hfin p (.stationary c) π₂ s₀).real (G.player1WinsEvent s₀)) ∧
    (∀ π₁ : G.FailedMoveStrategy,
      (G.playMeasure hwf hfin p π₁ (.stationary c) s₀).real (G.player1WinsEvent s₀) ≤
        G.failedMoveValue hwf hfin p s₀) := by
  classical
  let πs : G.FailedMoveStrategy := .stationary c
  induction s₀ using hwf.induction with
  | h s ih =>
    by_cases hs : G.IsSink s
    · simp only [failedMoveValue_eq_zero_of_isSink hs,
        playMeasure_real_player1WinsEvent_of_isSink hwf hfin p _ _ hs, le_refl, implies_true,
        and_self]
    · have : Finite {t : V // G.Adj s t} := (hfin s).to_subtype
      have : Fintype {t : V // G.Adj s t} := Fintype.ofFinite _
      set m : ℝ := sInf (G.failedMoveValue hwf hfin p '' G.outNeighborSet s)
      set w : ℝ := G.failedMoveValue hwf hfin p s
      have hw_mem := G.failedMoveValue_mem_Icc hwf hfin hp0.le hp1 s
      have hbell : p * (1 - m) + (1 - p) * (1 - w) = w := by
        simpa [m, w, hc s hs] using (one_step_failedMoveValue_eq_iff hwf hfin hp0 hp1
          (c s hs).2).mpr (hc s hs)
      have hcontr : ∀ k : ℕ,
          (∀ π₂ : G.FailedMoveStrategy, w - (1 - p) ^ k ≤
            (G.playMeasure hwf hfin p πs π₂ s).real (G.player1WinsEvent s)) ∧
          (∀ π₁ : G.FailedMoveStrategy,
            (G.playMeasure hwf hfin p π₁ πs s).real (G.player1WinsEvent s) ≤
              w + (1 - p) ^ k) := fun k ↦ by
        induction k with
        | zero =>
          exact ⟨fun π₂ ↦ by linarith [(playMeasure_real_player1WinsEvent_mem_Icc
              hwf hfin p πs π₂ s).1, hw_mem.2],
            fun π₁ ↦ by linarith [(playMeasure_real_player1WinsEvent_mem_Icc
              hwf hfin p π₁ πs s).2, hw_mem.1]⟩
        | succ k ihk =>
          refine ⟨fun π₂ ↦ ?_, fun π₁ ↦ ?_⟩
          · rw [playMeasure_real_player1WinsEvent_eq_sum_step_zero hwf hfin hp0 hp1 πs π₂ hs,
              tsum_fintype, Finset.sum_eq_single (c s hs)]
            · simp only [πs, FailedMoveStrategy.stationary_chooseOption, PMF.pure_apply_self,
                ENNReal.toReal_one, one_mul, FailedMoveStrategy.prependHistory_stationary]
              have h1 := (ih (c s hs).1 (c s hs).2).2
                (π₂.prependHistory [(succPlayState (c s hs)).toRaw])
              have h2 := ihk.2 (π₂.prependHistory [(failPlayState (c s hs)).toRaw])
              rw [hc s hs] at h1
              nlinarith [pow_succ (1 - p) k]
            · intro t _ hne; simp [πs, PMF.pure_apply, hne]
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
          · rw [playMeasure_real_player1WinsEvent_eq_sum_step_zero hwf hfin hp0 hp1 π₁ πs hs,
              tsum_fintype]
            have hsum_prob :
                ∑ t : {t : V // G.Adj s t}, ((π₁.chooseOption [] s hs) t).toReal = 1 := by
              have hts : ∑ t : {t : V // G.Adj s t}, (π₁.chooseOption [] s hs) t =
                  ∑' t : {t : V // G.Adj s t}, (π₁.chooseOption [] s hs) t := (tsum_fintype _).symm
              rw [← ENNReal.toReal_sum (fun t _ ↦ PMF.apply_ne_top _ _), hts,
                PMF.tsum_coe, ENNReal.toReal_one]
            calc _ ≤ ∑ t : {t : V // G.Adj s t},
                    ((π₁.chooseOption [] s hs) t).toReal * (w + (1 - p) ^ (k + 1)) := by
                  refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_
                    ENNReal.toReal_nonneg
                  simp only [πs, FailedMoveStrategy.prependHistory_stationary]
                  have h1 := (sInf_failedMoveValue_le_of_adj t.2).trans
                    ((ih t.1 t.2).1 (π₁.prependHistory [(succPlayState t).toRaw]))
                  have h2 := ihk.1 (π₁.prependHistory [(failPlayState t).toRaw])
                  nlinarith [pow_succ (1 - p) k]
              _ = (∑ t : {t : V // G.Adj s t}, ((π₁.chooseOption [] s hs) t).toReal) *
                    (w + (1 - p) ^ (k + 1)) := (Finset.sum_mul _ _ _).symm
              _ = w + (1 - p) ^ (k + 1) := by rw [hsum_prob, one_mul]
      have htend : Tendsto (fun k : ℕ ↦ (1 - p) ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp1) (by linarith)
      exact ⟨fun π₂ ↦ le_of_tendsto' (by simpa using tendsto_const_nhds.sub htend)
          fun k ↦ (hcontr k).1 π₂,
        fun π₁ ↦ ge_of_tendsto' (by simpa using tendsto_const_nhds.add htend)
          fun k ↦ (hcontr k).2 π₁⟩

/-- **Saddle-point lower bound for any minimizing stationary strategy**: for `0 < p ≤ 1`, any
choice rule `c` attaining the minimum of `failedMoveValue` at every non-sink guarantees Player 1
winning probability at least `w_p(s₀)` against every strategy `π₂` of Player 2. -/
theorem le_playMeasure_real_player1WinsEvent_stationary {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {c : (s : V) → ¬ G.IsSink s → {t : V // G.Adj s t}}
    (hc : ∀ (s : V) (hs : ¬ G.IsSink s), G.failedMoveValue hwf hfin p (c s hs).1 =
      sInf (G.failedMoveValue hwf hfin p '' G.outNeighborSet s))
    (π₂ : G.FailedMoveStrategy) (s₀ : V) :
    G.failedMoveValue hwf hfin p s₀ ≤
      (G.playMeasure hwf hfin p (.stationary c) π₂ s₀).real (G.player1WinsEvent s₀) :=
  (failedMoveValue_saddle_point hwf hfin hp0 hp1 hc s₀).1 π₂

/-- **Saddle-point upper bound for any minimizing stationary strategy**: for `0 < p ≤ 1`, any
choice rule `c` attaining the minimum of `failedMoveValue` at every non-sink holds every strategy
`π₁` of Player 1 to winning probability at most `w_p(s₀)`. -/
theorem playMeasure_real_player1WinsEvent_le_stationary {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {c : (s : V) → ¬ G.IsSink s → {t : V // G.Adj s t}}
    (hc : ∀ (s : V) (hs : ¬ G.IsSink s), G.failedMoveValue hwf hfin p (c s hs).1 =
      sInf (G.failedMoveValue hwf hfin p '' G.outNeighborSet s))
    (π₁ : G.FailedMoveStrategy) (s₀ : V) :
    (G.playMeasure hwf hfin p π₁ (.stationary c) s₀).real (G.player1WinsEvent s₀) ≤
      G.failedMoveValue hwf hfin p s₀ :=
  (failedMoveValue_saddle_point hwf hfin hp0 hp1 hc s₀).2 π₁

/-- When both players use `failedMoveValue`-minimizing deterministic stationary strategies `c₁` and
`c₂`, Player 1's winning probability equals `failedMoveValue`. -/
theorem playMeasure_real_player1WinsEvent_stationary_eq {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {c₁ c₂ : (s : V) → ¬ G.IsSink s → {t : V // G.Adj s t}}
    (hc₁ : ∀ (s : V) (hs : ¬ G.IsSink s), G.failedMoveValue hwf hfin p (c₁ s hs).1 =
      sInf (G.failedMoveValue hwf hfin p '' G.outNeighborSet s))
    (hc₂ : ∀ (s : V) (hs : ¬ G.IsSink s), G.failedMoveValue hwf hfin p (c₂ s hs).1 =
      sInf (G.failedMoveValue hwf hfin p '' G.outNeighborSet s)) (s₀ : V) :
    (G.playMeasure hwf hfin p (.stationary c₁) (.stationary c₂) s₀).real
        (G.player1WinsEvent s₀) = G.failedMoveValue hwf hfin p s₀ :=
  le_antisymm (playMeasure_real_player1WinsEvent_le_stationary hwf hfin hp0 hp1 hc₂ _ s₀)
    (le_playMeasure_real_player1WinsEvent_stationary hwf hfin hp0 hp1 hc₁ _ s₀)

/-- **Saddle-point lower bound**: using `optimalFailedMoveStrategy` as Player 1 guarantees winning
probability at least `w_p(s₀)` against every history-dependent randomized strategy `π₂`. -/
theorem le_playMeasure_real_player1WinsEvent_optimal {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (π₂ : G.FailedMoveStrategy) (s₀ : V) :
    G.failedMoveValue hwf hfin p s₀ ≤
      (G.playMeasure hwf hfin p (G.optimalFailedMoveStrategy hwf hfin p) π₂ s₀).real
        (G.player1WinsEvent s₀) :=
  le_playMeasure_real_player1WinsEvent_stationary hwf hfin hp0 hp1
    (fun _ hs ↦ G.optimalFailedMoveChoice_spec hwf hfin p hs) π₂ s₀

/-- **Saddle-point upper bound**: using `optimalFailedMoveStrategy` as Player 2 holds every
history-dependent randomized strategy `π₁` of Player 1 to winning probability at most `w_p(s₀)`. -/
theorem playMeasure_real_player1WinsEvent_le_optimal {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (π₁ : G.FailedMoveStrategy) (s₀ : V) :
    (G.playMeasure hwf hfin p π₁ (G.optimalFailedMoveStrategy hwf hfin p) s₀).real
      (G.player1WinsEvent s₀) ≤ G.failedMoveValue hwf hfin p s₀ :=
  playMeasure_real_player1WinsEvent_le_stationary hwf hfin hp0 hp1
    (fun _ hs ↦ G.optimalFailedMoveChoice_spec hwf hfin p hs) π₁ s₀

/-- When both players use `optimalFailedMoveStrategy`, Player 1's winning probability equals
`failedMoveValue`. -/
theorem playMeasure_real_player1WinsEvent_optimal_optimal {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (s₀ : V) :
    (G.playMeasure hwf hfin p (G.optimalFailedMoveStrategy hwf hfin p)
        (G.optimalFailedMoveStrategy hwf hfin p) s₀).real (G.player1WinsEvent s₀) =
      G.failedMoveValue hwf hfin p s₀ :=
  playMeasure_real_player1WinsEvent_stationary_eq hwf hfin hp0 hp1
    (fun _ hs ↦ G.optimalFailedMoveChoice_spec hwf hfin p hs)
    (fun _ hs ↦ G.optimalFailedMoveChoice_spec hwf hfin p hs) s₀

/-- **Maximin value**: the maximin winning probability over all history-dependent randomized
strategies equals `G.failedMoveValue hwf hfin p s₀`. -/
theorem sSup_sInf_playMeasure_real_player1WinsEvent {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (s₀ : V) :
    sSup (Set.range fun π₁ : G.FailedMoveStrategy ↦
      sInf (Set.range fun π₂ : G.FailedMoveStrategy ↦
        (G.playMeasure hwf hfin p π₁ π₂ s₀).real (G.player1WinsEvent s₀))) =
      G.failedMoveValue hwf hfin p s₀ := by
  let πs := G.optimalFailedMoveStrategy hwf hfin p
  have hne : Nonempty G.FailedMoveStrategy := ⟨πs⟩
  have hle : ∀ π₁ : G.FailedMoveStrategy,
      sInf (Set.range fun π₂ : G.FailedMoveStrategy ↦
        (G.playMeasure hwf hfin p π₁ π₂ s₀).real (G.player1WinsEvent s₀)) ≤
      G.failedMoveValue hwf hfin p s₀ := fun π₁ ↦
    (csInf_le ⟨0, by rintro _ ⟨π₂, rfl⟩; exact
        (playMeasure_real_player1WinsEvent_mem_Icc hwf hfin p π₁ π₂ s₀).1⟩
      (Set.mem_range_self πs)).trans
      (playMeasure_real_player1WinsEvent_le_optimal hwf hfin hp0 hp1 π₁ s₀)
  refine le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨π₁, rfl⟩; exact hle π₁)) ?_
  refine (le_csInf (Set.range_nonempty _) (by rintro _ ⟨π₂, rfl⟩; exact
      le_playMeasure_real_player1WinsEvent_optimal hwf hfin hp0 hp1 π₂ s₀)).trans
    (le_csSup ⟨_, by rintro _ ⟨π₁, rfl⟩; exact hle π₁⟩ (Set.mem_range_self πs))

/-- **Minimax value**: the minimax winning probability over all history-dependent randomized
strategies equals `G.failedMoveValue hwf hfin p s₀`. -/
theorem sInf_sSup_playMeasure_real_player1WinsEvent {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (s₀ : V) :
    sInf (Set.range fun π₂ : G.FailedMoveStrategy ↦
      sSup (Set.range fun π₁ : G.FailedMoveStrategy ↦
        (G.playMeasure hwf hfin p π₁ π₂ s₀).real (G.player1WinsEvent s₀))) =
      G.failedMoveValue hwf hfin p s₀ := by
  let πs := G.optimalFailedMoveStrategy hwf hfin p
  have hne : Nonempty G.FailedMoveStrategy := ⟨πs⟩
  have hge : ∀ π₂ : G.FailedMoveStrategy,
      G.failedMoveValue hwf hfin p s₀ ≤
        sSup (Set.range fun π₁ : G.FailedMoveStrategy ↦
          (G.playMeasure hwf hfin p π₁ π₂ s₀).real (G.player1WinsEvent s₀)) := fun π₂ ↦
    (le_playMeasure_real_player1WinsEvent_optimal hwf hfin hp0 hp1 π₂ s₀).trans
      (le_csSup ⟨1, by rintro _ ⟨π₁, rfl⟩; exact
        (playMeasure_real_player1WinsEvent_mem_Icc hwf hfin p π₁ π₂ s₀).2⟩
        (Set.mem_range_self πs))
  refine le_antisymm
    ((csInf_le ⟨_, by rintro _ ⟨π₂, rfl⟩; exact hge π₂⟩ (Set.mem_range_self πs)).trans
      (csSup_le (Set.range_nonempty _) (by rintro _ ⟨π₁, rfl⟩; exact
        playMeasure_real_player1WinsEvent_le_optimal hwf hfin hp0 hp1 π₁ s₀)))
    (le_csInf (Set.range_nonempty _) (by rintro _ ⟨π₂, rfl⟩; exact hge π₂))

end BellmanValue

section RemotenessFormula
variable {V : Type*}

/-- **Closed-form value via Smith's remoteness**: for `0 < p ≤ 1` and `λ = p / (2 - p)`, every
position `s` satisfies `w_p(s) = (1 - (-λ)^(R(s))) / 2`. -/
theorem failedMoveValue_eq_remoteness {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (s : V) :
    G.failedMoveValue hwf hfin p s =
      (1 - (-(p / (2 - p))) ^ (G.remoteness hwf hfin s)) / 2 := by
  set lam : ℝ := p / (2 - p)
  have hden : 0 < 2 - p := by linarith
  have hlam0 : 0 < lam := div_pos hp0 hden
  have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
  induction s using hwf.induction with
  | h s ih =>
    by_cases hs : G.IsSink s
    · rw [failedMoveValue_eq_zero_of_isSink hs, remoteness_eq_zero_of_isSink hs]; norm_num
    · rw [failedMoveValue_of_not_isSink hs]
      have hbell : ∀ m : ℝ, (1 - p * m) / (2 - p) = 1 / 2 - lam * (m - 1 / 2) := fun m ↦ by
        dsimp only [lam]; field_simp [hden.ne']; ring
      rw [hbell]
      obtain ⟨t_min, hst_min, ht_min⟩ :=
        G.exists_adj_failedMoveValue_eq_sInf (hwf := hwf) (hfin := hfin) p hs
      have hmin_eq : ∀ t₀ : V, G.Adj s t₀ →
          (∀ t : V, G.Adj s t → G.failedMoveValue hwf hfin p t₀ ≤ G.failedMoveValue hwf hfin p t) →
          sInf (G.failedMoveValue hwf hfin p '' G.outNeighborSet s) =
            G.failedMoveValue hwf hfin p t₀ := fun t₀ hst₀ hle ↦
        le_antisymm (sInf_failedMoveValue_le_of_adj hst₀) (ht_min ▸ hle t_min hst_min)
      by_cases hev : ∃ t : V, G.Adj s t ∧ Even (G.remoteness hwf hfin t)
      · obtain ⟨t₀, hst₀, ht₀_ev, ht₀_eq⟩ :=
          exists_adj_even_remoteness_add_one_of_exists_even (hwf := hwf) (hfin := hfin) hev
        have ht₀_min : sInf (G.failedMoveValue hwf hfin p '' G.outNeighborSet s) =
            G.failedMoveValue hwf hfin p t₀ := hmin_eq t₀ hst₀ fun t hst ↦ by
          rw [ih t₀ hst₀, ih t hst]
          rcases Nat.even_or_odd (G.remoteness hwf hfin t) with ht_ev | ht_odd
          · have hle : G.remoteness hwf hfin t₀ ≤ G.remoteness hwf hfin t := by
              have := remoteness_le_succ_of_adj_even (hwf := hwf) (hfin := hfin) hst ht_ev; omega
            rw [ht₀_ev.neg_pow, ht_ev.neg_pow]
            linarith [pow_le_pow_of_le_one hlam0.le hlam1 hle]
          · rw [ht₀_ev.neg_pow, ht_odd.neg_pow]
            linarith [pow_pos hlam0 (G.remoteness hwf hfin t₀),
              pow_pos hlam0 (G.remoteness hwf hfin t)]
        rw [ht₀_min, ih t₀ hst₀, ← ht₀_eq, pow_succ']; ring
      · push Not at hev
        have hodd : ∀ t : V, G.Adj s t → Odd (G.remoteness hwf hfin t) := hev
        obtain ⟨t₀, hst₀, ht₀_eq⟩ :=
          exists_adj_remoteness_add_one_of_forall_odd (hwf := hwf) (hfin := hfin) hs hodd
        have ht₀_min : sInf (G.failedMoveValue hwf hfin p '' G.outNeighborSet s) =
            G.failedMoveValue hwf hfin p t₀ := hmin_eq t₀ hst₀ fun t hst ↦ by
          rw [ih t₀ hst₀, ih t hst, (hodd t₀ hst₀).neg_pow, (hodd t hst).neg_pow]
          have hle : G.remoteness hwf hfin t ≤ G.remoteness hwf hfin t₀ := by
            have := succ_remoteness_le_of_forall_odd (hwf := hwf) (hfin := hfin) hodd hst; omega
          linarith [pow_le_pow_of_le_one hlam0.le hlam1 hle]
        rw [ht₀_min, ih t₀ hst₀, ← ht₀_eq, pow_succ']; ring

/-- Alternative signed-amplitude form of `failedMoveValue_eq_remoteness`:
`w_p(s) = 1/2 + ((-1)^(R(s) + 1) / 2) * (p / (2 - p))^(R(s))`. -/
theorem failedMoveValue_eq_half_add_remoteness {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (s : V) :
    G.failedMoveValue hwf hfin p s =
      1 / 2 + ((-1 : ℝ) ^ (G.remoteness hwf hfin s + 1) / 2) *
        (p / (2 - p)) ^ (G.remoteness hwf hfin s) := by
  rw [failedMoveValue_eq_remoteness hwf hfin hp0 hp1 s]
  set r := G.remoteness hwf hfin s
  set lam := p / (2 - p)
  have hneg : (-lam) ^ r = (-1 : ℝ) ^ r * lam ^ r := by rw [neg_eq_neg_one_mul, mul_pow]
  rw [hneg, pow_succ]; ring

/-- **Strategy invariance across `p ∈ (0, 1)`**: for `0 < p < 1`, a legal option `t` of `s`
minimizes `failedMoveValue` if and only if it is remoteness-optimal (`R(t) + 1 = R(s)`). -/
theorem isValueOptimal_iff_isRemotenessOptimal {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {s t : V}
    (hst : G.Adj s t) :
    G.failedMoveValue hwf hfin p t =
      sInf (G.failedMoveValue hwf hfin p '' G.outNeighborSet s) ↔
    G.IsRemotenessOptimal hwf hfin s t := by
  set lam : ℝ := p / (2 - p)
  have hden : 0 < 2 - p := by linarith
  have hlam0 : 0 < lam := div_pos hp0 hden
  have hlam1 : lam < 1 := (div_lt_one hden).mpr (by linarith)
  rw [← one_step_failedMoveValue_eq_iff hwf hfin hp0 hp1.le hst,
    failedMoveValue_eq_remoteness hwf hfin hp0 hp1.le s,
    failedMoveValue_eq_remoteness hwf hfin hp0 hp1.le t, isRemotenessOptimal_iff]
  have halg :
      p * (1 - (1 - (-lam) ^ G.remoteness hwf hfin t) / 2) +
          (1 - p) * (1 - (1 - (-lam) ^ G.remoteness hwf hfin s) / 2) =
        (1 - (-lam) ^ G.remoteness hwf hfin s) / 2 ↔
      (-lam) ^ (G.remoteness hwf hfin t + 1) = (-lam) ^ G.remoteness hwf hfin s := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 : p * (-lam) ^ G.remoteness hwf hfin t =
          -(2 - p) * (-lam) ^ G.remoteness hwf hfin s := by linarith
      rw [pow_succ']; dsimp only [lam] at h1 ⊢; field_simp [hden.ne'] at h1 ⊢; linarith
    · rw [pow_succ'] at h; dsimp only [lam] at h; field_simp [hden.ne'] at h; linarith
  rw [halg]
  refine ⟨fun heq ↦ ⟨hst, ?_⟩, fun ⟨_, hreq⟩ ↦ by rw [hreq]⟩
  exact (pow_right_strictAnti₀ hlam0 hlam1).injective
    (by simpa [abs_pow, abs_neg, abs_of_pos hlam0] using congrArg abs heq)

/-- **P-position invariance**: for `0 < p ≤ 1`, `w_p(s) < 1/2` if and only if `s` is a
deterministic P-position. -/
theorem failedMoveValue_lt_half_iff_isPPosition {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (s : V) :
    G.failedMoveValue hwf hfin p s < 1 / 2 ↔ G.IsPPosition hwf s := by
  rw [failedMoveValue_eq_remoteness hwf hfin hp0 hp1 s,
    isPPosition_iff_even_remoteness (hfin := hfin)]
  have hlam0 : 0 < p / (2 - p) := div_pos hp0 (by linarith)
  rcases Nat.even_or_odd (G.remoteness hwf hfin s) with hev | hodd
  · rw [hev.neg_pow]; exact iff_of_true (by linarith [pow_pos hlam0 (G.remoteness hwf hfin s)]) hev
  · rw [hodd.neg_pow]
    exact iff_of_false (by linarith [pow_pos hlam0 (G.remoteness hwf hfin s)])
      (Nat.not_even_iff_odd.mpr hodd)

/-- **N-position invariance**: for `0 < p ≤ 1`, `1/2 < w_p(s)` if and only if `s` is a
deterministic N-position. -/
theorem half_lt_failedMoveValue_iff_isNPosition {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (s : V) :
    1 / 2 < G.failedMoveValue hwf hfin p s ↔ G.IsNPosition hwf s := by
  rw [failedMoveValue_eq_remoteness hwf hfin hp0 hp1 s,
    isNPosition_iff_odd_remoteness (hfin := hfin)]
  have hlam0 : 0 < p / (2 - p) := div_pos hp0 (by linarith)
  rcases Nat.even_or_odd (G.remoteness hwf hfin s) with hev | hodd
  · rw [hev.neg_pow]
    exact iff_of_false (by linarith [pow_pos hlam0 (G.remoteness hwf hfin s)])
      (Nat.not_odd_iff_even.mpr hev)
  · rw [hodd.neg_pow]
    exact iff_of_true (by linarith [pow_pos hlam0 (G.remoteness hwf hfin s)]) hodd

/-- For `0 < p ≤ 1`, no position has failed-move value equal to `1 / 2`. -/
theorem failedMoveValue_ne_half {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (s : V) :
    G.failedMoveValue hwf hfin p s ≠ 1 / 2 := by
  by_cases hP : G.IsPPosition hwf s
  · exact ((failedMoveValue_lt_half_iff_isPPosition hwf hfin hp0 hp1 s).mpr hP).ne
  · exact ((half_lt_failedMoveValue_iff_isNPosition hwf hfin hp0 hp1 s).mpr
      (isNPosition_iff_not_isPPosition.mpr hP)).ne'

/-- **Logarithmic recovery of remoteness**: for `0 < p < 1`, Smith's remoteness is recovered from
`w_p(s)` by `R(s) = log |2 w_p(s) - 1| / log (p / (2 - p))`. -/
theorem remoteness_eq_log_failedMoveValue {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (s : V) :
    (G.remoteness hwf hfin s : ℝ) =
      Real.log |2 * G.failedMoveValue hwf hfin p s - 1| / Real.log (p / (2 - p)) := by
  set lam : ℝ := p / (2 - p)
  have hden : 0 < 2 - p := by linarith
  have hlam0 : 0 < lam := div_pos hp0 hden
  have hlog_ne : Real.log lam ≠ 0 := (Real.log_neg hlam0 ((div_lt_one hden).mpr (by linarith))).ne
  rw [failedMoveValue_eq_remoteness hwf hfin hp0 hp1.le s]
  have habs : |2 * ((1 - (-lam) ^ G.remoteness hwf hfin s) / 2) - 1| =
      lam ^ G.remoteness hwf hfin s := by
    rw [show 2 * ((1 - (-lam) ^ G.remoteness hwf hfin s) / 2) - 1 =
      -((-lam) ^ G.remoteness hwf hfin s) by ring, abs_neg, abs_pow, abs_neg, abs_of_pos hlam0]
  rw [habs, Real.log_pow, mul_div_cancel_right₀ _ hlog_ne]

end RemotenessFormula

section Witnesses

/-- Nontrivial witness on `Fin 3` (`2 → 1 → 0` and `2 → 0`) at `p = 1 / 2`: `w_{1/2}(0) = 0`,
`w_{1/2}(1) = 2 / 3`, `w_{1/2}(2) = 2 / 3`, with `2 → 0` value-optimal and `2 → 1` non-optimal. -/
theorem exists_fin_three_failedMoveValue_witness :
    ∃ (G : Digraph (Fin 3)) (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite),
      G.failedMoveValue hwf hfin (1 / 2) 0 = 0 ∧
      G.failedMoveValue hwf hfin (1 / 2) 1 = 2 / 3 ∧
      G.failedMoveValue hwf hfin (1 / 2) 2 = 2 / 3 ∧
      G.failedMoveValue hwf hfin (1 / 2) 0 =
        sInf (G.failedMoveValue hwf hfin (1 / 2) '' G.outNeighborSet 2) ∧
      G.failedMoveValue hwf hfin (1 / 2) 1 ≠
        sInf (G.failedMoveValue hwf hfin (1 / 2) '' G.outNeighborSet 2) := by
  obtain ⟨G, hwf, hfin, -, -, -, hr0, hr1, hr2, -, hopt20, -⟩ :=
    exists_fin_three_remoteness_lt_height_and_optimal_witness
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hw0 : G.failedMoveValue hwf hfin (1 / 2) 0 = 0 := by
    rw [failedMoveValue_eq_remoteness hwf hfin hp0 hp1.le 0, hr0]; norm_num
  have hw1 : G.failedMoveValue hwf hfin (1 / 2) 1 = 2 / 3 := by
    rw [failedMoveValue_eq_remoteness hwf hfin hp0 hp1.le 1, hr1]; norm_num
  have hw2 : G.failedMoveValue hwf hfin (1 / 2) 2 = 2 / 3 := by
    rw [failedMoveValue_eq_remoteness hwf hfin hp0 hp1.le 2, hr2]; norm_num
  have hmin0 := (isValueOptimal_iff_isRemotenessOptimal hwf hfin hp0 hp1 hopt20.1).mpr hopt20
  exact ⟨G, hwf, hfin, hw0, hw1, hw2, hmin0, by rw [← hmin0, hw0, hw1]; norm_num⟩

end Witnesses

end Digraph

end
