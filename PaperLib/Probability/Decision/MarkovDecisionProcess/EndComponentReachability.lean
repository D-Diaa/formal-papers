module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.EndComponentLimit

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Almost-Sure Reachability Inside End Components

Establishes that for any end component `E` of a finite Markov decision process and any target state
`u ∈ ecStates E`, there exists a memoryless deterministic scheduler `σ` that selects actions in `E`
at every state of `ecStates E` and reaches `u` almost surely from every starting state in
`ecStates E` (de Alfaro 1997; Baier and Katoen 2008, Lemma 10.119 / Theorem 10.120), together with a
concrete non-degenerate witness on `exampleMECFiniteMDP`, all under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.EnabledFiniteMDP.IsEndComponent.exists_mdScheduler_reach_eq_one`:
  existence of a staying memoryless deterministic scheduler reaching any target state inside an end
  component with probability `1` from every state of the end component.
- `ProbabilityTheory.exampleMECFiniteMDP_exists_mdScheduler_reach`:
  concrete non-degenerate witness instantiating almost-sure reachability on `exampleMECFiniteMDP`.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory Filter

universe u v

namespace ProbabilityTheory

namespace EnabledFiniteMDP

/-! ### Almost-sure reachability inside an end component -/

section ECReachability

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A]

private def reachLayer (M : EnabledFiniteMDP S A) (E : Set (S × A)) (u : S) : ℕ → Set S
  | 0 => {u}
  | k + 1 => reachLayer M E u k ∪
      {s ∈ ecStates E | ∃ a : A, (s, a) ∈ E ∧ ∃ t ∈ reachLayer M E u k, 0 < M.trans s a t}

private theorem reachLayer_mono (M : EnabledFiniteMDP S A) (E : Set (S × A)) (u : S) {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) : reachLayer M E u k₁ ⊆ reachLayer M E u k₂ := by
  induction k₂, hle using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ k _ ih => exact ih.trans Set.subset_union_left

private theorem reachLayer_subset_ecStates {M : EnabledFiniteMDP S A} {E : Set (S × A)} {u : S}
    (hu : u ∈ ecStates E) (k : ℕ) : reachLayer M E u k ⊆ ecStates E := by
  induction k with
  | zero => exact Set.singleton_subset_iff.mpr hu
  | succ k ih =>
    rintro s (hs | ⟨hs, _⟩)
    · exact ih hs
    · exact hs

private theorem exists_mem_reachLayer_of_reflTransGen {M : EnabledFiniteMDP S A} {E : Set (S × A)}
    {u : S} (v : S) (hreach : Relation.ReflTransGen (M.ECStepRel E) v u) :
    ∃ k : ℕ, v ∈ reachLayer M E u k := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, Set.mem_singleton u⟩
  | @head x y hstep _ ih =>
    rcases ih with ⟨k, hk⟩
    rcases (ecStepRel_iff M).mp hstep with ⟨a, hmem, hpos⟩
    refine ⟨k + 1, Or.inr ⟨(mem_ecStates_iff.mpr ⟨a, hmem⟩), a, hmem, y, hk, hpos⟩⟩

private theorem mdsScheduler_residual_toScheduler
    (M : EnabledFiniteMDP S A) (σ : MDScheduler M) (g : FiniteHistory S A) :
    σ.toScheduler.schedResidual g = σ.toScheduler := by
  have heq : σ.toScheduler = σ.toMRScheduler.toScheduler := by
    ext h; simp [MDScheduler.toScheduler_choose, MRScheduler.toScheduler_choose,
      MDScheduler.toMRScheduler_actDist]
  rw [heq, MRScheduler.schedResidual_toScheduler]

/-- **Almost-Sure Reachability Inside an End Component**: for any end component `E` and any
target state `u ∈ ecStates E`, there exists a memoryless deterministic scheduler `σ` that selects
actions inside `E` at every state of `ecStates E` and reaches `u` with probability `1` from every
starting state `v ∈ ecStates E`. -/
theorem IsEndComponent.exists_mdScheduler_reach_eq_one
    {M : EnabledFiniteMDP S A} {E : Set (S × A)} (hE : M.IsEndComponent E)
    {u : S} (hu : u ∈ ecStates E) :
    ∃ σ : MDScheduler M,
      (∀ s ∈ ecStates E, (s, σ.act s) ∈ E) ∧
        ∀ v ∈ ecStates E, M.mdpEventProb σ.toScheduler v (eventuallyEvent {u}) = 1 := by
  classical
  have hex : ∀ v : S, v ∈ ecStates E → ∃ k : ℕ, v ∈ reachLayer M E u k := fun v hv ↦
    exists_mem_reachLayer_of_reflTransGen v
      (hE.stronglyConnected ((ecStates_def E) ▸ hv) ((ecStates_def E) ▸ hu))
  let distTo : S → ℕ := fun v ↦
    if hv : v ∈ ecStates E then Nat.find (hex v hv) else 0
  have hdistSpec : ∀ {v : S} (hv : v ∈ ecStates E), v ∈ reachLayer M E u (distTo v) := by
    intro v hv; simp only [distTo, hv, ↓reduceDIte]; exact Nat.find_spec (hex v hv)
  have hdistLeOfMem : ∀ {v : S} {k : ℕ} (hv : v ∈ ecStates E),
      v ∈ reachLayer M E u k → distTo v ≤ k := by
    intro v k hv hmem; simp only [distTo, hv, ↓reduceDIte]; exact Nat.find_min' (hex v hv) hmem
  have hdistSucc : ∀ {v : S}, v ∈ ecStates E → v ≠ u →
      ∃ a : A, (v, a) ∈ E ∧ ∃ t ∈ ecStates E, 0 < M.trans v a t ∧ distTo t < distTo v := by
    intro v hv hvne
    have hmem := hdistSpec hv
    cases hd : distTo v with
    | zero => rw [hd] at hmem; exact absurd (Set.mem_singleton_iff.mp hmem) hvne
    | succ k =>
      rw [hd] at hmem
      rcases hmem with hk | ⟨_, a, haE, t, htk, hpos⟩
      · have hle : distTo v ≤ k := hdistLeOfMem hv hk; omega
      · have htE : t ∈ ecStates E := reachLayer_subset_ecStates hu k htk
        exact ⟨a, haE, t, htE, hpos, Nat.lt_succ_of_le (hdistLeOfMem htE htk)⟩
  have hdistBound : ∀ {v : S}, v ∈ ecStates E → distTo v ≤ Fintype.card S := by
    intro v hv
    have hcardStep : ∀ k ≤ distTo v,
        k + 1 ≤ (Finset.univ.filter (· ∈ reachLayer M E u k)).card := by
      intro k hk
      induction k with
      | zero => refine Finset.card_pos.mpr ⟨u, ?_⟩; simp [reachLayer]
      | succ k ih =>
        have hlt : (Finset.univ.filter (· ∈ reachLayer M E u k)).card <
            (Finset.univ.filter (· ∈ reachLayer M E u (k + 1))).card := by
          refine Finset.card_lt_card ⟨fun x hx ↦ ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact reachLayer_mono M E u (Nat.le_succ k) hx
          · intro hsub
            have heqLayer : reachLayer M E u (k + 1) = reachLayer M E u k := by
              ext x
              have hx := @hsub x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              exact ⟨hx, fun h ↦ reachLayer_mono M E u (Nat.le_succ k) h⟩
            have hconst : ∀ m : ℕ, reachLayer M E u (k + m) = reachLayer M E u k := by
              intro m; induction m with
              | zero => rfl
              | succ m ihm => rw [← Nat.add_assoc, reachLayer, ihm, ← reachLayer, heqLayer]
            have hmem := hdistSpec hv
            have hdecomp : distTo v = k + (distTo v - k) := by omega
            rw [hdecomp, hconst] at hmem
            have hle := hdistLeOfMem hv hmem; omega
        have := ih (by omega); omega
    have hleCard : (Finset.univ.filter (· ∈ reachLayer M E u (distTo v))).card ≤ Fintype.card S :=
      Finset.card_filter_le _ _
    have := hcardStep (distTo v) le_rfl; omega
  let a₀ : A := hE.ec_nonempty.some.2
  have hexAct : ∀ s : S, ∃ a : A,
      (∀ hs : s ∈ ecStates E, (s, a) ∈ E ∧
        (s ≠ u → ∃ t ∈ ecStates E, 0 < M.trans s a t ∧ distTo t < distTo s)) ∧
      (¬ M.IsMDPTerminal s → a ∈ M.enabled s) := by
    intro s
    by_cases hs : s ∈ ecStates E
    · by_cases hsu : s = u
      · subst hsu
        rcases mem_ecStates_iff.mp hu with ⟨a, haE⟩
        exact ⟨a, fun _ ↦ ⟨haE, fun hne ↦ absurd rfl hne⟩, fun _ ↦ hE.enabled_of_mem haE⟩
      · obtain ⟨a, haE, t, htE, hpos, hlt⟩ := hdistSucc hs hsu
        exact ⟨a, fun _ ↦ ⟨haE, fun _ ↦ ⟨t, htE, hpos, hlt⟩⟩, fun _ ↦ hE.enabled_of_mem haE⟩
    · by_cases hnt : ¬ M.IsMDPTerminal s
      · obtain ⟨a, ha⟩ := (M.not_isMDPTerminal_iff_nonempty).mp hnt
        exact ⟨a, fun hs' ↦ absurd hs' hs, fun _ ↦ ha⟩
      · exact ⟨a₀, fun hs' ↦ absurd hs' hs, fun hnt' ↦ absurd hnt' hnt⟩
  choose actFn hactSpec using hexAct
  let σ : MDScheduler M := ⟨actFn, fun s hnt ↦ (hactSpec s).2 hnt⟩
  have hstay : ∀ s ∈ ecStates E, (s, σ.act s) ∈ E := fun s hs ↦ ((hactSpec s).1 hs).1
  refine ⟨σ, hstay, fun v hv ↦ ?_⟩
  obtain ⟨pMin, hp0, hp1, hminTrans⟩ := M.exists_min_pos_trans
  let N := Fintype.card S
  let μ (w : S) := M.mdpPathMeasure σ.toScheduler w
  have hdirac0 : ∀ w : S, μ w {ω | ω 0 = FiniteHistory.histSingleton w} = 1 := fun w ↦
    (prob_compl_eq_zero_iff
      ((MeasurableSet.of_discrete
        (s := ({FiniteHistory.histSingleton w} : Set (FiniteHistory S A)))).preimage
        (measurable_pi_apply 0))).mp
      (ae_iff.mp (by
        filter_upwards [validTraj_ae M σ.toScheduler w] with ω hω
        exact (validTraj_iff.mp hω).1))
  have hreachK : ∀ (k : ℕ) (w : S), w ∈ ecStates E → distTo w ≤ k →
      ENNReal.ofReal (pMin ^ k) ≤ μ w {ω | ∃ j ≤ k, (ω j).histLast = u} := by
    intro k
    induction k with
    | zero =>
      intro w hw hdk
      have hwu : w = u := by
        have hmem := hdistSpec hw
        rw [Nat.eq_zero_of_le_zero hdk] at hmem
        exact Set.mem_singleton_iff.mp hmem
      subst hwu
      calc ENNReal.ofReal (pMin ^ 0) = 1 := by simp
        _ = μ w {ω | ω 0 = FiniteHistory.histSingleton w} := (hdirac0 w).symm
        _ ≤ μ w {ω | ∃ j ≤ 0, (ω j).histLast = w} :=
            measure_mono fun ω h0 ↦ ⟨0, le_rfl, by rw [h0, FiniteHistory.histLast_histSingleton]⟩
    | succ k ih =>
      intro w hw hdk
      by_cases hwu : w = u
      · subst hwu
        calc ENNReal.ofReal (pMin ^ (k + 1)) ≤ 1 :=
              ENNReal.ofReal_le_one.mpr (pow_le_one₀ (le_of_lt hp0) hp1)
          _ = μ w {ω | ω 0 = FiniteHistory.histSingleton w} := (hdirac0 w).symm
          _ ≤ μ w {ω | ∃ j ≤ k + 1, (ω j).histLast = w} :=
              measure_mono fun ω h0 ↦ ⟨0, Nat.zero_le _, by rw [h0,
                FiniteHistory.histLast_histSingleton]⟩
      · obtain ⟨t, htE, hpos, hlt⟩ := ((hactSpec w).1 hw).2 hwu
        have hdt : distTo t ≤ k := by omega
        let g₁ : FiniteHistory S A := (FiniteHistory.histSingleton w).histSnoc (σ.act w) t
        have hcylProb : μ w (mdpCylinderEvent g₁) = ENNReal.ofReal (M.trans w (σ.act w) t) := by
          have hh : g₁.head = w := by simp [g₁]
          dsimp only [μ]
          rw [← hh, M.mdpPathMeasure_mdpCylinderEvent σ.toScheduler g₁]
          simp [g₁, pathProb_snoc, MDScheduler.toScheduler_choose]
        have hsub : mdpCylinderEvent g₁ ∩
            (fun ω i ↦ mdpSuffixFrom g₁ (ω (g₁.histLength + i))) ⁻¹' {ω' | ∃ j ≤
              k, (ω' j).histLast = u} ∩
            {ω | ValidTraj M w ω} ⊆ {ω | ∃ j ≤ k + 1, (ω j).histLast = u} := by
          rintro ω ⟨⟨hcyl, j, hj, hlast⟩, hvalid⟩
          rw [mem_mdpCylinderEvent_iff] at hcyl
          obtain ⟨ζ, hζ, heq⟩ := validTraj_append_of_cylinder hvalid hcyl j
          have hgl : g₁.histLength = 1 := by simp [g₁]
          refine ⟨g₁.histLength + j, by omega, ?_⟩
          have hlastEq : (mdpSuffixFrom g₁ (ω (g₁.histLength + j))).histLast =
              (ω (g₁.histLength + j)).histLast := by
            rw [heq, mdpSuffixFrom_histAppend hζ, FiniteHistory.histLast_histAppend_eq g₁ ζ hζ.symm]
          rw [← hlastEq]; exact hlast
        have hmeasReach : MeasurableSet
            {ω' : ℕ → FiniteHistory S A | ∃ j ≤ k, (ω' j).histLast = u} := by
          have hEq : {ω' : ℕ → FiniteHistory S A | ∃ j ≤ k, (ω' j).histLast = u} =
              ⋃ j ∈ Finset.range (k + 1),
                (fun ω' : ℕ → FiniteHistory S A ↦ ω' j) ⁻¹' {h | h.histLast = u} := by
            ext ω'; simp
          rw [hEq]
          exact Finset.measurableSet_biUnion _ fun j _ ↦
            (measurable_pi_apply j) MeasurableSet.of_discrete
        calc ENNReal.ofReal (pMin ^ (k + 1))
            = ENNReal.ofReal pMin * ENNReal.ofReal (pMin ^ k) := by
              rw [pow_succ', ENNReal.ofReal_mul (le_of_lt hp0)]
          _ ≤ ENNReal.ofReal (M.trans w (σ.act w) t) * μ t {ω' | ∃ j ≤ k, (ω' j).histLast = u} := by
              gcongr
              · exact hminTrans w (σ.act w) t hpos
              · exact ih t htE hdt
          _ = ((μ w).restrict (mdpCylinderEvent g₁)).map
                (fun ω i ↦ mdpSuffixFrom g₁ (ω (g₁.histLength + i)))
                {ω' | ∃ j ≤ k, (ω' j).histLast = u} := by
              dsimp only [μ]
              rw [pathMeasure_restrict_cylinderEvent_map_suffix, smul_apply,
                smul_eq_mul, hcylProb, mdsScheduler_residual_toScheduler]
              simp [g₁]
          _ = μ w (mdpCylinderEvent g₁ ∩
                (fun ω i ↦ mdpSuffixFrom g₁ (ω (g₁.histLength + i))) ⁻¹'
                  {ω' | ∃ j ≤ k, (ω' j).histLast = u}) := by
              rw [Measure.map_apply (measurable_mdpSuffixFrom g₁) hmeasReach,
                Measure.restrict_apply (hmeasReach.preimage (measurable_mdpSuffixFrom g₁)),
                Set.inter_comm]
          _ ≤ μ w {ω | ∃ j ≤ k + 1, (ω j).histLast = u} := by
              dsimp only [μ]
              rw [measure_eq_measure_inter_validTraj M σ.toScheduler w (mdpCylinderEvent g₁ ∩ _)]
              exact measure_mono hsub
  let q := 1 - pMin ^ N
  have hq0 : 0 ≤ q := sub_nonneg.mpr (pow_le_one₀ (le_of_lt hp0) hp1)
  have hq1 : q < 1 := sub_lt_self 1 (pow_pos hp0 N)
  let NoHit (m : ℕ) : Set (ℕ → FiniteHistory S A) := {ω | ∀ j ≤ m * N, (ω j).histLast ≠ u}
  have hmeasNoHit : ∀ m : ℕ, MeasurableSet (NoHit m) := by
    intro m
    have hEq : NoHit m = ⋂ j ∈ Finset.range (m * N + 1),
        (fun ω : ℕ → FiniteHistory S A ↦ ω j) ⁻¹' {h | h.histLast ≠ u} := by
      ext ω; simp [NoHit]
    rw [hEq]
    exact Finset.measurableSet_biInter _ fun j _ ↦
      (measurable_pi_apply j) MeasurableSet.of_discrete
  have hnoHitOne : ∀ w ∈ ecStates E, μ w (NoHit 1) ≤ ENNReal.ofReal q := by
    intro w hw
    have hcompl : (NoHit 1)ᶜ = {ω | ∃ j ≤ N, (ω j).histLast = u} := by ext ω; simp [NoHit]
    have hsum1 := prob_add_prob_compl (μ := μ w) (hmeasNoHit 1)
    rw [hcompl] at hsum1
    have hge := hreachK N w hw (hdistBound hw)
    have hleAdd : μ w (NoHit 1) + ENNReal.ofReal (pMin ^ N) ≤ 1 := by
      calc μ w (NoHit 1) + ENNReal.ofReal (pMin ^ N)
          = ENNReal.ofReal (pMin ^ N) + μ w (NoHit 1) := add_comm _ _
        _ ≤ μ w {ω | ∃ j ≤ N, (ω j).histLast = u} + μ w (NoHit 1) := add_le_add_left hge _
        _ = μ w (NoHit 1) + μ w {ω | ∃ j ≤ N, (ω j).histLast = u} := add_comm _ _
        _ = 1 := hsum1
    have hleSub := ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hleAdd
    rwa [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (pow_nonneg (le_of_lt hp0) N)] at hleSub
  have hnoHitM : ∀ (m : ℕ) (w : S), w ∈ ecStates E → μ w (NoHit m) ≤ ENNReal.ofReal (q ^ m) := by
    intro m
    induction m with
    | zero => intro w _; simp only [pow_zero, ENNReal.ofReal_one]; exact prob_le_one
    | succ m ih =>
      intro w hw
      let Hm : Finset (FiniteHistory S A) :=
        (Finset.univ.image fun f : Fin (m * N) → A × S ↦
          (⟨w, List.ofFn f⟩ : FiniteHistory S A)).filter
          fun g ↦ σ.toScheduler.IsSchedPath g ∧ ∀ j ≤ m * N, (g.histTake j).histLast ≠ u
      have hHmLen : ∀ g ∈ Hm, g.histLength = m * N := by
        intro g hg
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hg).1 with ⟨f, _, rfl⟩
        simp [FiniteHistory.histLength_def]
      have hdecomp : NoHit (m + 1) ∩ {ω | ValidTraj M w ω} ∩
          {ω | ∀ n, σ.toScheduler.IsSchedPath (ω n)} ⊆
          ⋃ g ∈ Hm, mdpCylinderEvent g ∩
            (fun ω i ↦ mdpSuffixFrom g (ω (g.histLength + i))) ⁻¹' NoHit 1 := by
        rintro ω ⟨⟨hno, hvalid⟩, hschedAll⟩
        have hsched := hschedAll (m * N)
        have hlastEC : (ω (m * N)).histLast ∈ Prod.fst '' E :=
          hE.mem_states_of_isSchedPath_stay (fun s hs ↦ hstay s ((ecStates_def E).symm ▸ hs))
            hsched (by rw [validTraj_head hvalid (m * N), ← ecStates_def]; exact hw)
        have hlenEq : (ω (m * N)).histLength = m * N := by
          by_contra hne
          have hexTerm : ∃ j < m * N, M.IsMDPTerminal (ω j).histLast := by
            by_contra hnoTerm; push Not at hnoTerm
            exact hne (validTraj_length_eq_of_forall_not_isTerminal hvalid (m * N)
              fun j hj ↦ hnoTerm j hj)
          rcases hexTerm with ⟨j, hj, ht⟩
          have hstut := validTraj_stutter hvalid ht (Nat.le_of_lt hj)
          exact hE.ec_not_isMDPTerminal hlastEC (by rw [hstut]; exact ht)
        have hstepsLen : (ω (m * N)).steps.length = m * N := by
          rw [← FiniteHistory.histLength_def]; exact hlenEq
        let f : Fin (m * N) → A × S := fun i ↦ (ω (m * N)).steps[i.1]'(by omega)
        have hωEq : (⟨w, List.ofFn f⟩ : FiniteHistory S A) = ω (m * N) := by
          refine FiniteHistory.ext (validTraj_head hvalid (m * N)).symm
            (List.ext_getElem (by simp [hstepsLen]) ?_)
          intro i _ _; simp [f]
        have hmemHm : ω (m * N) ∈ Hm := by
          rw [← hωEq]
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨f, Finset.mem_univ f, rfl⟩, ?_, ?_⟩
          · rw [hωEq]; exact hsched
          · rw [hωEq]; intro j hj
            rw [← validTraj_take_of_length_eq hvalid hlenEq hj]
            exact hno j (by nlinarith)
        refine Set.mem_biUnion hmemHm ⟨by rw [mem_mdpCylinderEvent_iff, hlenEq], fun i hi ↦ ?_⟩
        have hcylSelf : ω (ω (m * N)).histLength = ω (m * N) := by rw [hlenEq]
        obtain ⟨ζ, hζ, heq⟩ := validTraj_append_of_cylinder hvalid hcylSelf i
        have hlastEq : (mdpSuffixFrom (ω (m * N)) (ω ((ω (m * N)).histLength + i))).histLast =
            (ω ((ω (m * N)).histLength + i)).histLast := by
          rw [heq, mdpSuffixFrom_histAppend hζ, FiniteHistory.histLast_histAppend_eq _ ζ hζ.symm]
        rw [hlastEq, hlenEq]
        have hiLe : i ≤ N := by simpa using hi
        exact hno (m * N + i) (by nlinarith)
      have hhmDisj := pairwiseDisjoint_cylinderEvent_of_length_eq hHmLen
      have hhmSub : (⋃ g ∈ Hm, mdpCylinderEvent g) ∩ {ω | ValidTraj M w ω} ⊆ NoHit m := by
        rintro ω ⟨hmem, hvalid⟩
        rcases Set.mem_iUnion₂.mp hmem with ⟨g, hg, hcyl⟩
        have hlenG := hHmLen g hg
        rw [mem_mdpCylinderEvent_iff, hlenG] at hcyl
        have hlenΩ : (ω (m * N)).histLength = m * N := by rw [hcyl, hlenG]
        intro j hj
        rw [validTraj_take_of_length_eq hvalid hlenΩ hj, hcyl]
        exact (Finset.mem_filter.mp hg).2.2 j hj
      have hmeasNoHitM : μ w (NoHit (m + 1)) =
          μ w (NoHit (m + 1) ∩ {ω | ValidTraj M w ω} ∩
            {ω | ∀ n, σ.toScheduler.IsSchedPath (ω n)}) := by
        refine measure_congr ?_
        filter_upwards [validTraj_ae M σ.toScheduler w,
          pathMeasure_ae_isSchedPath M σ.toScheduler w] with ω hv hs
        exact ⟨fun h ↦ ⟨⟨h, hv⟩, hs⟩, fun h ↦ h.1.1⟩
      rw [hmeasNoHitM]
      calc μ w (NoHit (m + 1) ∩ {ω | ValidTraj M w ω} ∩
              {ω | ∀ n, σ.toScheduler.IsSchedPath (ω n)})
          ≤ μ w (⋃ g ∈ Hm, mdpCylinderEvent g ∩
              (fun ω i ↦ mdpSuffixFrom g (ω (g.histLength + i))) ⁻¹' NoHit 1) :=
                measure_mono hdecomp
        _ = ∑ g ∈ Hm, μ w (mdpCylinderEvent g) *
              M.mdpPathMeasure (σ.toScheduler.schedResidual g) g.histLast (NoHit 1) :=
            pathMeasure_biUnion_cylinderEvent_inter_suffix M σ.toScheduler w Hm hhmDisj
              (hmeasNoHit 1)
        _ ≤ ∑ g ∈ Hm, μ w (mdpCylinderEvent g) * ENNReal.ofReal q := by
            refine Finset.sum_le_sum fun g hg ↦ ?_
            gcongr
            rw [mdsScheduler_residual_toScheduler]
            refine hnoHitOne _ ((ecStates_def E).symm ▸
              hE.mem_states_of_isSchedPath_stay (fun s hs ↦ hstay s ((ecStates_def E).symm ▸ hs))
                (Finset.mem_filter.mp hg).2.1 ?_)
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hg).1 with ⟨f, _, rfl⟩
            exact (ecStates_def E) ▸ hw
        _ = (∑ g ∈ Hm, μ w (mdpCylinderEvent g)) * ENNReal.ofReal q := (Finset.sum_mul _ _ _).symm
        _ = μ w (⋃ g ∈ Hm, mdpCylinderEvent g) * ENNReal.ofReal q := by
            rw [measure_biUnion_finset hhmDisj (fun _ _ ↦ measurableSet_mdpCylinderEvent _)]
        _ ≤ μ w (NoHit m) * ENNReal.ofReal q := by
            have hle : μ w (⋃ g ∈ Hm, mdpCylinderEvent g) ≤ μ w (NoHit m) := by
              dsimp only [μ]
              rw [measure_eq_measure_inter_validTraj M σ.toScheduler w (⋃ g ∈ Hm,
                mdpCylinderEvent g)]
              exact measure_mono hhmSub
            exact mul_le_mul_of_nonneg_right hle (zero_le (a := ENNReal.ofReal q))
        _ ≤ ENNReal.ofReal (q ^ m) * ENNReal.ofReal q := by gcongr; exact ih w hw
        _ = ENNReal.ofReal (q ^ (m + 1)) := by
            rw [← ENNReal.ofReal_mul (pow_nonneg hq0 m), pow_succ]
  have hNpos : 0 < N := Fintype.card_pos_iff.mpr ⟨u⟩
  have hcomplEq : (eventuallyEvent (A := A) {u})ᶜ = ⋂ m : ℕ, NoHit m := by
    ext ω
    simp only [Set.mem_compl_iff, mem_eventuallyEvent_iff, Set.mem_singleton_iff, not_exists,
      Set.mem_iInter, NoHit, Set.mem_ofPred_eq]
    exact ⟨fun hno m j _ ↦ hno j, fun hall j ↦ hall (j + 1) j (by nlinarith)⟩
  have hnullCompl : μ v (eventuallyEvent (A := A) {u})ᶜ = 0 := by
    rw [hcomplEq, ← nonpos_iff_eq_zero]
    have hlim : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (q ^ m)) atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun m ↦ ?_
    exact (measure_mono (Set.iInter_subset _ m)).trans (hnoHitM m v hv)
  have huniv := prob_add_prob_compl
    (μ := μ v) (measurableSet_eventuallyEvent (A := A) {u})
  rw [hnullCompl, add_zero] at huniv
  rw [mdpEventProb_def]
  change (μ v (eventuallyEvent {u})).toReal = 1
  rw [huniv, ENNReal.toReal_one]

end ECReachability

end EnabledFiniteMDP

/-! ### Concrete non-degenerate witnesses -/

section Witnesses

/-- Instantiation of `IsEndComponent.exists_mdScheduler_reach_eq_one` on the 2-state MEC
`{(0, 0), (1, 0)}` of `exampleMECFiniteMDP` with target state `1`. -/
theorem exampleMECFiniteMDP_exists_mdScheduler_reach :
    ∃ σ : MDScheduler exampleMECFiniteMDP,
      (∀ s ∈ EnabledFiniteMDP.ecStates ({((0 : Fin 3), (0 : Fin 2)), ((1 : Fin 3), (0 : Fin 2))} :
          Set (Fin 3 × Fin 2)),
        (s, σ.act s) ∈ ({((0 : Fin 3), (0 : Fin 2)), ((1 : Fin 3), (0 : Fin 2))} :
          Set (Fin 3 × Fin 2))) ∧
      ∀ v ∈ EnabledFiniteMDP.ecStates ({((0 : Fin 3), (0 : Fin 2)), ((1 : Fin 3), (0 : Fin 2))} :
          Set (Fin 3 × Fin 2)),
        exampleMECFiniteMDP.mdpEventProb σ.toScheduler v (EnabledFiniteMDP.eventuallyEvent {1}) =
          1 :=
  exampleMECFiniteMDP_isMEC.isEndComponent.exists_mdScheduler_reach_eq_one
    (EnabledFiniteMDP.mem_ecStates_iff.mpr ⟨0, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩)

end Witnesses

end ProbabilityTheory
