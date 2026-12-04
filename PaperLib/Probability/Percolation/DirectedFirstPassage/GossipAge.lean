module

public import PaperLib.Probability.Distributions.CompetingExponentials.Restart
public import PaperLib.Probability.Percolation.DirectedFirstPassage.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Age of Information in Poissonian Gossip Networks

This module constructs the continuous-time Poissonian gossip timestamp and age-of-information (AoI)
processes on locally finite directed gossip networks and proves under standard Lean axioms their
pathwise bounds, time monotonicity, source and reachability properties, and measurability:

1. **Causal relay schedules and gossip timestamps (`PaperLib.ProbabilityTheory.HasCausalRelay`,
   `PaperLib.ProbabilityTheory.gossipTimestamp`)**:
   inductive characterization of source-originated packet propagation along directed walks with
   non-decreasing edge clock ring times on `StreamNetworkSample G.Edge`, giving the node timestamp
   process `gossipTimestamp G ω u t` with initial condition `0` at `t = 0`, source maintenance
   `gossipTimestamp G ω G.source t = t` for `0 ≤ t`, bounds
   `0 ≤ gossipTimestamp G ω u t ≤ max t 0`, time monotonicity
   (`PaperLib.ProbabilityTheory.gossipTimestamp_mono`), vanishing on vertices unreachable from
   `G.source` (`PaperLib.ProbabilityTheory.gossipTimestamp_eq_zero_of_not_reachable`), and
   measurability on countable vertex types.
2. **Node and subset age of information (`PaperLib.ProbabilityTheory.gossipAge`,
   `PaperLib.ProbabilityTheory.subsetGossipAge`)**:
   single-node AoI `gossipAge G ω u t = t - gossipTimestamp G ω u t` and nonempty finite-subset AoI
   `subsetGossipAge G ω S hS t = S.inf' hS (fun u ↦ gossipAge G ω u t)`, with nonnegativity,
   upper bound `t`, source vanishing (`PaperLib.ProbabilityTheory.gossipAge_source`,
   `PaperLib.ProbabilityTheory.subsetGossipAge_of_source_mem`), unreachability identities
   (`PaperLib.ProbabilityTheory.gossipAge_eq_of_not_reachable`,
   `PaperLib.ProbabilityTheory.subsetGossipAge_eq_of_not_reachable`), antitonicity in `S`, and
   measurability.

The finite-horizon truncated FPP duality (`subsetGossipAge G · S hS t =^d min (fppTime G S ·) t`
for `0 ≤ t`, together with the `ℝ≥0∞` version), weak and moment convergence as `t → ∞`,
refutation of untruncated fixed-time equality, and unconditional Yates moment recursions are
established in `PaperLib.Probability.Percolation.DirectedFirstPassage.AgeDuality`.

## Main definitions

* `PaperLib.ProbabilityTheory.HasCausalRelay`, `PaperLib.ProbabilityTheory.gossipTimestamp`,
  `PaperLib.ProbabilityTheory.gossipTimestamp_def`:
  causal packet propagation and continuous-time gossip timestamp process.
* `PaperLib.ProbabilityTheory.gossipAge`, `PaperLib.ProbabilityTheory.gossipAge_def`,
  `PaperLib.ProbabilityTheory.subsetGossipAge`, `PaperLib.ProbabilityTheory.subsetGossipAge_def`:
  single-node and nonempty finite-subset age of information processes.

## Main results

* `PaperLib.ProbabilityTheory.gossipTimestamp_nonneg`,
  `PaperLib.ProbabilityTheory.gossipTimestamp_le_max_zero`,
  `PaperLib.ProbabilityTheory.gossipTimestamp_le_of_nonneg`,
  `PaperLib.ProbabilityTheory.gossipTimestamp_zero`,
  `PaperLib.ProbabilityTheory.gossipTimestamp_source`,
  `PaperLib.ProbabilityTheory.gossipTimestamp_mono`,
  `PaperLib.ProbabilityTheory.gossipTimestamp_eq_zero_of_not_reachable`,
  `PaperLib.ProbabilityTheory.measurable_gossipTimestamp`:
  bounds, boundary values, monotonicity, unreachability vanishing, and measurability of the gossip
  timestamp process.
* `PaperLib.ProbabilityTheory.gossipAge_nonneg`, `PaperLib.ProbabilityTheory.gossipAge_le`,
  `PaperLib.ProbabilityTheory.gossipAge_source`,
  `PaperLib.ProbabilityTheory.gossipAge_eq_of_not_reachable`,
  `PaperLib.ProbabilityTheory.measurable_gossipAge`:
  nonnegativity, upper bound, source vanishing, unreachability identity, and measurability for
  single-node AoI.
* `PaperLib.ProbabilityTheory.subsetGossipAge_nonneg`,
  `PaperLib.ProbabilityTheory.subsetGossipAge_le`,
  `PaperLib.ProbabilityTheory.subsetGossipAge_anti`,
  `PaperLib.ProbabilityTheory.subsetGossipAge_of_source_mem`,
  `PaperLib.ProbabilityTheory.subsetGossipAge_eq_of_not_reachable`,
  `PaperLib.ProbabilityTheory.measurable_subsetGossipAge`:
  nonnegativity, upper bound, subset antitonicity, source-membership vanishing, unreachability
  identity, and measurability for subset AoI.

## References

* A. Auffinger, M. Damron, and J. Hanson, *50 Years of First-Passage Percolation*, American
  Mathematical Society, 2017, DOI: 10.1090/ulect/068.
* J. T. Cox and R. T. Durrett, *Some limit theorems for percolation processes with necessary and
  sufficient conditions*, Ann. Probab. **9** (1981), no. 4, 583–603,
  DOI: 10.1214/aop/1176994364.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  DOI: 10.1007/978-3-030-61871-1.
* R. D. Yates, *The age of gossip in networks*, IEEE International Symposium on Information Theory
  (ISIT), 2021, DOI: 10.1109/isit45174.2021.9517796.
* R. D. Yates and S. K. Kaul, *The age of information: Real-time status updating by multiple
  sources*, IEEE Trans. Inform. Theory (2018), DOI: 10.1109/tit.2018.2871079.

## Tags

age of information, gossip network, first-passage percolation, causal relay
-/

public section

noncomputable section

open Finset MeasureTheory _root_.ProbabilityTheory Set

namespace PaperLib.ProbabilityTheory

/-! ### 1. Causal Relay Schedules and Gossip Timestamps -/

section GossipTimestamp

/-- `HasCausalRelay G ω t s n u` holds when clock sample `ω` admits an `n`-hop causal sequence of
directed edge clock rings from `G.source` to `u` within `[s, t]` (with `0 ≤ s ≤ t`). -/
@[expose]
def HasCausalRelay {V : Type*} (G : GossipNetwork V) (ω : StreamNetworkSample G.Edge)
    (t s : ℝ) : ℕ → V → Prop
  | 0, u => u = G.source ∧ 0 ≤ s ∧ s ≤ t
  | n + 1, u =>
    ∃ (u' : V) (h : G.digraph.Adj u' u) (k : ℕ),
      let e : G.Edge := ⟨u', u, h⟩
      let τ : ℝ := streamArrival (G.edgeRate e) k (ω e)
      τ ≤ t ∧ HasCausalRelay G ω τ s n u'

private theorem hasCausalRelay_bounds {V : Type*} {G : GossipNetwork V}
    {ω : StreamNetworkSample G.Edge} {t s : ℝ} {n : ℕ} {u : V}
    (h : HasCausalRelay G ω t s n u) :
    0 ≤ s ∧ s ≤ t := by
  induction n generalizing u t with
  | zero => exact ⟨h.2.1, h.2.2⟩
  | succ n ih =>
    rcases h with ⟨u', hadj, k, hτ, hprev⟩
    have hb := ih hprev
    exact ⟨hb.1, hb.2.trans hτ⟩

private inductive CausalSchedule {V : Type*} (G : GossipNetwork V) : ℕ → V → Type _
  | nil : CausalSchedule G 0 G.source
  | cons {n : ℕ} {u' u : V} (σ : CausalSchedule G n u') (h : G.digraph.Adj u' u) (k : ℕ) :
      CausalSchedule G (n + 1) u

private def CausalSchedule.toList {V : Type*} {G : GossipNetwork V} :
    ∀ {n : ℕ} {u : V}, CausalSchedule G n u → List (G.Edge × ℕ)
  | _, _, .nil => []
  | _, _, .cons σ h k => (⟨_, _, h⟩, k) :: σ.toList

private theorem causalSchedule_toList_injective {V : Type*} (G : GossipNetwork V) (u : V) :
    Function.Injective (fun p : Σ n : ℕ, CausalSchedule G n u ↦ p.2.toList) := by
  suffices h : ∀ {n₁ n₂ : ℕ} {u₁ u₂ : V} (σ₁ : CausalSchedule G n₁ u₁)
      (σ₂ : CausalSchedule G n₂ u₂),
      σ₁.toList = σ₂.toList → n₁ = n₂ ∧ HEq u₁ u₂ ∧ HEq σ₁ σ₂ by
    rintro ⟨n₁, σ₁⟩ ⟨n₂, σ₂⟩ heq
    obtain ⟨rfl, _, hσ⟩ := h σ₁ σ₂ heq
    exact Sigma.ext rfl hσ
  intro n₁ n₂ u₁ u₂ σ₁
  induction σ₁ generalizing n₂ u₂ with
  | nil =>
    intro σ₂ heq
    cases σ₂ with
    | nil => exact ⟨rfl, HEq.rfl, HEq.rfl⟩
    | cons _ _ _ => simp [CausalSchedule.toList] at heq
  | @cons n₁ u₁' u₁ σ₁ h₁ k₁ ih =>
    intro σ₂ heq
    cases σ₂ with
    | nil => simp [CausalSchedule.toList] at heq
    | @cons n₂ u₂' u₂ σ₂ h₂ k₂ =>
      simp only [CausalSchedule.toList, List.cons.injEq, Prod.mk.injEq,
        GossipNetwork.Edge.mk.injEq] at heq
      rcases heq with ⟨⟨⟨hu', hu⟩, hk⟩, htail⟩
      subst hu' hu hk
      obtain ⟨rfl, _, hσ⟩ := ih σ₂ htail
      cases eq_of_heq hσ
      exact ⟨rfl, HEq.rfl, HEq.rfl⟩

private instance instCountableSigmaCausalSchedule {V : Type*} [Countable V]
    (G : GossipNetwork V) (u : V) : Countable (Σ n : ℕ, CausalSchedule G n u) :=
  Function.Injective.countable (causalSchedule_toList_injective G u)

private def CausalSchedule.validAt {V : Type*} {G : GossipNetwork V} :
    ∀ {n : ℕ} {u : V}, CausalSchedule G n u → StreamNetworkSample G.Edge → ℝ → Prop
  | _, _, .nil, _, t => 0 ≤ t
  | _, _, .cons σ h k, ω, t =>
    let e : G.Edge := ⟨_, _, h⟩
    let τ : ℝ := streamArrival (G.edgeRate e) k (ω e)
    τ ≤ t ∧ σ.validAt ω τ

private def CausalSchedule.birthTime {V : Type*} {G : GossipNetwork V} :
    ∀ {n : ℕ} {u : V}, CausalSchedule G n u → StreamNetworkSample G.Edge → ℝ → ℝ
  | _, _, .nil, _, t => max t 0
  | _, _, .cons σ h k, ω, _ =>
    let e : G.Edge := ⟨_, _, h⟩
    σ.birthTime ω (streamArrival (G.edgeRate e) k (ω e))

private theorem CausalSchedule.validAt_bounds {V : Type*} {G : GossipNetwork V}
    {n : ℕ} {u : V} (σ : CausalSchedule G n u) {ω : StreamNetworkSample G.Edge} {t : ℝ}
    (hv : σ.validAt ω t) :
    0 ≤ σ.birthTime ω t ∧ σ.birthTime ω t ≤ t := by
  induction σ generalizing t with
  | nil =>
    simp only [CausalSchedule.validAt] at hv
    simp [CausalSchedule.birthTime, hv]
  | cons σ h k ih =>
    rcases hv with ⟨hτ, hv'⟩
    have hb := ih hv'
    exact ⟨hb.1, hb.2.trans hτ⟩

private theorem hasCausalRelay_iff_exists_schedule {V : Type*} {G : GossipNetwork V}
    {ω : StreamNetworkSample G.Edge} {t s : ℝ} {n : ℕ} {u : V} :
    HasCausalRelay G ω t s n u ↔
      ∃ σ : CausalSchedule G n u, σ.validAt ω t ∧ 0 ≤ s ∧ s ≤ σ.birthTime ω t := by
  induction n generalizing u t with
  | zero =>
    constructor
    · rintro ⟨rfl, hs0, hst⟩
      exact ⟨CausalSchedule.nil, hs0.trans hst, hs0, hst.trans (le_max_left t 0)⟩
    · rintro ⟨σ, hv, hs0, hsb⟩
      cases σ with
      | nil =>
        simp only [CausalSchedule.validAt] at hv
        simp only [CausalSchedule.birthTime, max_eq_left hv] at hsb
        exact ⟨rfl, hs0, hsb⟩
  | succ n ih =>
    constructor
    · rintro ⟨u', h, k, hτ, hprev⟩
      obtain ⟨σ, hv, hs0, hsb⟩ := (ih (t := streamArrival (G.edgeRate ⟨u', u, h⟩) k
        (ω ⟨u', u, h⟩)) (u := u')).mp hprev
      exact ⟨CausalSchedule.cons σ h k, ⟨hτ, hv⟩, hs0, hsb⟩
    · rintro ⟨σ, hv, hs0, hsb⟩
      cases σ with
      | @cons _ u' _ σ h k =>
        rcases hv with ⟨hτ, hv'⟩
        refine ⟨u', h, k, hτ, (ih (t := streamArrival (G.edgeRate ⟨u', u, h⟩) k
          (ω ⟨u', u, h⟩)) (u := u')).mpr ⟨σ, hv', hs0, hsb⟩⟩

private theorem measurable_causalSchedule_validAt_and_birthTime {V : Type*} {G : GossipNetwork V}
    {n : ℕ} {u : V} (σ : CausalSchedule G n u) :
    (∀ {f : StreamNetworkSample G.Edge → ℝ}, Measurable f →
        MeasurableSet {ω | σ.validAt ω (f ω)}) ∧
      (∀ {f : StreamNetworkSample G.Edge → ℝ}, Measurable f →
        Measurable fun ω ↦ σ.birthTime ω (f ω)) := by
  induction σ with
  | nil =>
    refine ⟨fun hf ↦ measurableSet_le measurable_const hf, fun hf ↦ hf.max measurable_const⟩
  | @cons _ u' u σ h k ih =>
    let e : G.Edge := ⟨u', u, h⟩
    let τ : StreamNetworkSample G.Edge → ℝ := fun ω ↦ streamArrival (G.edgeRate e) k (ω e)
    have hτ : Measurable τ :=
      (measurable_streamArrival (G.edgeRate e) k).comp (measurable_pi_apply e)
    refine ⟨fun {f} hf ↦ ?_, fun _ ↦ ih.2 hτ⟩
    have hset : {ω | (CausalSchedule.cons σ h k).validAt ω (f ω)} =
        {ω | τ ω ≤ f ω} ∩ {ω | σ.validAt ω (τ ω)} := by
      ext ω
      rfl
    rw [hset]
    exact (measurableSet_le hτ hf).inter (ih.1 hτ)

/-- Timestamp `N_u(t)` of the latest source-originated packet stored at node `u` at time `t` in
gossip network `G` under Poisson clock sample `ω : StreamNetworkSample G.Edge`. -/
def gossipTimestamp {V : Type*} (G : GossipNetwork V) (ω : StreamNetworkSample G.Edge)
    (u : V) (t : ℝ) : ℝ :=
  sSup ({(0 : ℝ)} ∪ {s : ℝ | ∃ n : ℕ, HasCausalRelay G ω t s n u})

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.gossipTimestamp`. -/
theorem gossipTimestamp_def {V : Type*} (G : GossipNetwork V) (ω : StreamNetworkSample G.Edge)
    (u : V) (t : ℝ) :
    gossipTimestamp G ω u t =
      sSup ({(0 : ℝ)} ∪ {s : ℝ | ∃ n : ℕ, HasCausalRelay G ω t s n u}) := by rfl

private theorem bddAbove_gossipTimestamp_set {V : Type*} (G : GossipNetwork V)
    (ω : StreamNetworkSample G.Edge) (u : V) (t : ℝ) :
    BddAbove ({(0 : ℝ)} ∪ {s : ℝ | ∃ n : ℕ, HasCausalRelay G ω t s n u}) := by
  refine ⟨max t 0, ?_⟩
  rintro s (hs0 | ⟨n, hn⟩)
  · rw [Set.mem_singleton_iff] at hs0
    rw [hs0]
    exact le_max_right t 0
  · exact (hasCausalRelay_bounds hn).2.trans (le_max_left t 0)

/-- `gossipTimestamp G ω u t` is always nonnegative. -/
theorem gossipTimestamp_nonneg {V : Type*} (G : GossipNetwork V)
    (ω : StreamNetworkSample G.Edge) (u : V) (t : ℝ) :
    0 ≤ gossipTimestamp G ω u t :=
  le_csSup (bddAbove_gossipTimestamp_set G ω u t) (Or.inl rfl)

/-- `gossipTimestamp G ω u t` is bounded above by `max t 0`. -/
theorem gossipTimestamp_le_max_zero {V : Type*} (G : GossipNetwork V)
    (ω : StreamNetworkSample G.Edge) (u : V) (t : ℝ) :
    gossipTimestamp G ω u t ≤ max t 0 := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro s (hs0 | ⟨n, hn⟩)
  · rw [Set.mem_singleton_iff] at hs0
    rw [hs0]
    exact le_max_right t 0
  · exact (hasCausalRelay_bounds hn).2.trans (le_max_left t 0)

/-- For `0 ≤ t`, `gossipTimestamp G ω u t ≤ t`. -/
theorem gossipTimestamp_le_of_nonneg {V : Type*} (G : GossipNetwork V)
    (ω : StreamNetworkSample G.Edge) (u : V) {t : ℝ} (ht : 0 ≤ t) :
    gossipTimestamp G ω u t ≤ t :=
  (gossipTimestamp_le_max_zero G ω u t).trans_eq (max_eq_left ht)

/-- At time `t = 0`, every node stores initial timestamp `0`. -/
@[simp]
theorem gossipTimestamp_zero {V : Type*} (G : GossipNetwork V)
    (ω : StreamNetworkSample G.Edge) (u : V) :
    gossipTimestamp G ω u 0 = 0 :=
  le_antisymm (gossipTimestamp_le_of_nonneg G ω u le_rfl) (gossipTimestamp_nonneg G ω u 0)

/-- For `0 ≤ t`, the distinguished source vertex maintains `gossipTimestamp G ω G.source t = t`. -/
@[simp]
theorem gossipTimestamp_source {V : Type*} (G : GossipNetwork V)
    (ω : StreamNetworkSample G.Edge) {t : ℝ} (ht : 0 ≤ t) :
    gossipTimestamp G ω G.source t = t := by
  refine le_antisymm (gossipTimestamp_le_of_nonneg G ω G.source ht) ?_
  refine le_csSup (bddAbove_gossipTimestamp_set G ω G.source t) (Or.inr ⟨0, ?_⟩)
  exact ⟨rfl, ht, le_rfl⟩

private lemma hasCausalRelay_mono_right {V : Type*} {G : GossipNetwork V}
    {ω : StreamNetworkSample G.Edge} {t₁ t₂ s : ℝ} {n : ℕ} {u : V}
    (ht : t₁ ≤ t₂) (h : HasCausalRelay G ω t₁ s n u) :
    HasCausalRelay G ω t₂ s n u := by
  cases n with
  | zero =>
    rcases h with ⟨rfl, hs0, hst⟩
    exact ⟨rfl, hs0, hst.trans ht⟩
  | succ n =>
    rcases h with ⟨u', hadj, k, hτ, hprev⟩
    exact ⟨u', hadj, k, hτ.trans ht, hprev⟩

/-- `gossipTimestamp G ω u` is monotone in time `t`. -/
theorem gossipTimestamp_mono {V : Type*} (G : GossipNetwork V)
    (ω : StreamNetworkSample G.Edge) (u : V) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    gossipTimestamp G ω u t₁ ≤ gossipTimestamp G ω u t₂ := by
  rw [gossipTimestamp_def, gossipTimestamp_def]
  refine csSup_le_csSup (bddAbove_gossipTimestamp_set G ω u t₂) ⟨0, Or.inl rfl⟩ ?_
  rintro s (hs0 | ⟨n, hn⟩)
  · exact Or.inl hs0
  · exact Or.inr ⟨n, hasCausalRelay_mono_right ht hn⟩

private lemma hasCausalRelay_reflTransGen {V : Type*} {G : GossipNetwork V}
    {ω : StreamNetworkSample G.Edge} {t s : ℝ} {n : ℕ} {u : V}
    (h : HasCausalRelay G ω t s n u) :
    Relation.ReflTransGen G.digraph.Adj G.source u := by
  induction n generalizing t u with
  | zero =>
    rcases h with ⟨rfl, _, _⟩
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    rcases h with ⟨u', hadj, _, _, hprev⟩
    exact (ih hprev).tail hadj

/-- If `u` is not reachable from `G.source` in `G.digraph`, then
`gossipTimestamp G ω u t = 0`. -/
theorem gossipTimestamp_eq_zero_of_not_reachable {V : Type*} (G : GossipNetwork V)
    (ω : StreamNetworkSample G.Edge) (u : V) (t : ℝ)
    (hnot : ¬ Relation.ReflTransGen G.digraph.Adj G.source u) :
    gossipTimestamp G ω u t = 0 := by
  rw [gossipTimestamp_def]
  have hset : ({(0 : ℝ)} ∪ {s : ℝ | ∃ n : ℕ, HasCausalRelay G ω t s n u}) = {(0 : ℝ)} := by
    ext s
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, or_iff_left_iff_imp]
    rintro ⟨n, hn⟩
    exact absurd (hasCausalRelay_reflTransGen hn) hnot
  rw [hset, csSup_singleton]

private theorem gossipTimestamp_eq_iSup_schedule {V : Type*}
    (G : GossipNetwork V) (ω : StreamNetworkSample G.Edge) (u : V) (t : ℝ) :
    gossipTimestamp G ω u t =
      by
        classical
        exact ⨆ p : Σ n : ℕ, CausalSchedule G n u,
          if p.2.validAt ω t then p.2.birthTime ω t else 0 := by
  classical
  let f : (Σ n : ℕ, CausalSchedule G n u) → ℝ :=
    fun p ↦ if p.2.validAt ω t then p.2.birthTime ω t else 0
  have hbdd : BddAbove (Set.range f) := by
    refine ⟨max t 0, ?_⟩
    rintro _ ⟨p, rfl⟩
    dsimp only [f]
    split_ifs with hv
    · exact (p.2.validAt_bounds hv).2.trans (le_max_left t 0)
    · exact le_max_right t 0
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro s (hs0 | ⟨n, hn⟩)
    · rw [Set.mem_singleton_iff] at hs0
      rw [hs0]
      by_cases hne : Nonempty (Σ n : ℕ, CausalSchedule G n u)
      · obtain ⟨p⟩ := hne
        refine le_trans ?_ (le_ciSup hbdd p)
        dsimp only [f]
        split_ifs with hv
        · exact (p.2.validAt_bounds hv).1
        · exact le_rfl
      · rw [not_nonempty_iff] at hne
        rw [Real.iSup_of_isEmpty]
    · obtain ⟨σ, hv, _, hsb⟩ := hasCausalRelay_iff_exists_schedule.mp hn
      refine hsb.trans ?_
      have hval : f ⟨n, σ⟩ = σ.birthTime ω t := ite_eq_left hv
      rw [← hval]
      exact le_ciSup hbdd ⟨n, σ⟩
  · refine Real.iSup_le (fun p ↦ ?_) (gossipTimestamp_nonneg G ω u t)
    split_ifs with hv
    · refine le_csSup (bddAbove_gossipTimestamp_set G ω u t) (Or.inr ⟨p.1, ?_⟩)
      exact hasCausalRelay_iff_exists_schedule.mpr
        ⟨p.2, hv, (p.2.validAt_bounds hv).1, le_rfl⟩
    · exact gossipTimestamp_nonneg G ω u t

/-- When `V` is countable, `fun ω ↦ gossipTimestamp G ω u t` is measurable on
`StreamNetworkSample G.Edge`. -/
theorem measurable_gossipTimestamp {V : Type*} [Countable V] (G : GossipNetwork V)
    (u : V) (t : ℝ) :
    Measurable fun ω : StreamNetworkSample G.Edge ↦ gossipTimestamp G ω u t := by
  simp_rw [gossipTimestamp_eq_iSup_schedule G _ u t]
  refine Measurable.iSup fun p ↦ ?_
  have hm := measurable_causalSchedule_validAt_and_birthTime p.2
  exact Measurable.ite (hm.1 measurable_const) (hm.2 measurable_const) measurable_const

end GossipTimestamp

/-! ### 2. Node and Subset Age of Information -/

section GossipAgeDefs

/-- Age of information `X_u(t) := t - N_u(t)` of vertex `u` at time `t` in gossip network `G`. -/
def gossipAge {V : Type*} (G : GossipNetwork V) (ω : StreamNetworkSample G.Edge)
    (u : V) (t : ℝ) : ℝ :=
  t - gossipTimestamp G ω u t

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.gossipAge`. -/
theorem gossipAge_def {V : Type*} (G : GossipNetwork V) (ω : StreamNetworkSample G.Edge)
    (u : V) (t : ℝ) :
    gossipAge G ω u t = t - gossipTimestamp G ω u t := by rfl

/-- For `0 ≤ t`, the single-node AoI `gossipAge G ω u t` is nonnegative. -/
theorem gossipAge_nonneg {V : Type*} (G : GossipNetwork V) (ω : StreamNetworkSample G.Edge)
    (u : V) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ gossipAge G ω u t :=
  sub_nonneg.mpr (gossipTimestamp_le_of_nonneg G ω u ht)

/-- The single-node AoI `gossipAge G ω u t` is at most `t`. -/
theorem gossipAge_le {V : Type*} (G : GossipNetwork V) (ω : StreamNetworkSample G.Edge)
    (u : V) (t : ℝ) :
    gossipAge G ω u t ≤ t :=
  sub_le_self t (gossipTimestamp_nonneg G ω u t)

/-- For `0 ≤ t`, the distinguished source vertex has AoI `0`. -/
@[simp]
theorem gossipAge_source {V : Type*} (G : GossipNetwork V) (ω : StreamNetworkSample G.Edge)
    {t : ℝ} (ht : 0 ≤ t) :
    gossipAge G ω G.source t = 0 := by
  rw [gossipAge_def, gossipTimestamp_source G ω ht, sub_self]

/-- If `u` is not reachable from `G.source` in `G.digraph`, then `gossipAge G ω u t = t`. -/
theorem gossipAge_eq_of_not_reachable {V : Type*} (G : GossipNetwork V)
    (ω : StreamNetworkSample G.Edge) (u : V) (t : ℝ)
    (hnot : ¬ Relation.ReflTransGen G.digraph.Adj G.source u) :
    gossipAge G ω u t = t := by
  rw [gossipAge_def, gossipTimestamp_eq_zero_of_not_reachable G ω u t hnot, sub_zero]

/-- When `V` is countable, `fun ω ↦ gossipAge G ω u t` is measurable on
`StreamNetworkSample G.Edge`. -/
theorem measurable_gossipAge {V : Type*} [Countable V] (G : GossipNetwork V)
    (u : V) (t : ℝ) :
    Measurable fun ω : StreamNetworkSample G.Edge ↦ gossipAge G ω u t :=
  measurable_const.sub (measurable_gossipTimestamp G u t)

/-- Age of information `X_S(t) := min_{u ∈ S} X_u(t)` of a nonempty finite vertex subset `S` at
time `t` in gossip network `G`. -/
def subsetGossipAge {V : Type*} (G : GossipNetwork V) (ω : StreamNetworkSample G.Edge)
    (S : Finset V) (hS : S.Nonempty) (t : ℝ) : ℝ :=
  S.inf' hS fun u ↦ gossipAge G ω u t

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.subsetGossipAge`. -/
theorem subsetGossipAge_def {V : Type*} (G : GossipNetwork V) (ω : StreamNetworkSample G.Edge)
    (S : Finset V) (hS : S.Nonempty) (t : ℝ) :
    subsetGossipAge G ω S hS t = S.inf' hS fun u ↦ gossipAge G ω u t := by rfl

/-- For `0 ≤ t`, the subset AoI `subsetGossipAge G ω S hS t` is nonnegative. -/
theorem subsetGossipAge_nonneg {V : Type*} (G : GossipNetwork V)
    (ω : StreamNetworkSample G.Edge) (S : Finset V) (hS : S.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ subsetGossipAge G ω S hS t :=
  (Finset.le_inf'_iff hS _).mpr fun u _ ↦ gossipAge_nonneg G ω u ht

/-- The subset AoI `subsetGossipAge G ω S hS t` is at most `t`. -/
theorem subsetGossipAge_le {V : Type*} (G : GossipNetwork V)
    (ω : StreamNetworkSample G.Edge) (S : Finset V) (hS : S.Nonempty) (t : ℝ) :
    subsetGossipAge G ω S hS t ≤ t := by
  obtain ⟨u, hu⟩ := hS
  exact (Finset.inf'_le (fun v ↦ gossipAge G ω v t) hu).trans (gossipAge_le G ω u t)

/-- Subset AoI is antitone in the nonempty finite subset `S`. -/
theorem subsetGossipAge_anti {V : Type*} (G : GossipNetwork V)
    (ω : StreamNetworkSample G.Edge) {S₁ S₂ : Finset V} (hS₁ : S₁.Nonempty)
    (hsub : S₁ ⊆ S₂) (t : ℝ) :
    subsetGossipAge G ω S₂ (hS₁.mono hsub) t ≤ subsetGossipAge G ω S₁ hS₁ t :=
  Finset.inf'_mono (fun u ↦ gossipAge G ω u t) hsub hS₁

/-- For `0 ≤ t`, if `G.source ∈ S`, then `subsetGossipAge G ω S hS t = 0`. -/
theorem subsetGossipAge_of_source_mem {V : Type*} (G : GossipNetwork V)
    (ω : StreamNetworkSample G.Edge) (S : Finset V) (hS : S.Nonempty)
    (h0 : G.source ∈ S) {t : ℝ} (ht : 0 ≤ t) :
    subsetGossipAge G ω S hS t = 0 := by
  refine le_antisymm ?_ (subsetGossipAge_nonneg G ω S hS ht)
  rw [subsetGossipAge_def]
  exact (Finset.inf'_le (fun u ↦ gossipAge G ω u t) h0).trans_eq (gossipAge_source G ω ht)

/-- If no vertex in `S` is reachable from `G.source` in `G.digraph`, then
`subsetGossipAge G ω S hS t = t`. -/
theorem subsetGossipAge_eq_of_not_reachable {V : Type*} (G : GossipNetwork V)
    (ω : StreamNetworkSample G.Edge) (S : Finset V) (hS : S.Nonempty) (t : ℝ)
    (hnot : ∀ v ∈ S, ¬ Relation.ReflTransGen G.digraph.Adj G.source v) :
    subsetGossipAge G ω S hS t = t := by
  rw [subsetGossipAge_def]
  have hinf : S.inf' hS (fun v ↦ gossipAge G ω v t) = S.inf' hS (fun _ ↦ t) :=
    Finset.inf'_congr hS rfl fun v hv ↦ gossipAge_eq_of_not_reachable G ω v t (hnot v hv)
  rw [hinf, Finset.inf'_const]

/-- When `V` is countable, `fun ω ↦ subsetGossipAge G ω S hS t` is measurable on
`StreamNetworkSample G.Edge`. -/
theorem measurable_subsetGossipAge {V : Type*} [Countable V] (G : GossipNetwork V)
    (S : Finset V) (hS : S.Nonempty) (t : ℝ) :
    Measurable fun ω : StreamNetworkSample G.Edge ↦ subsetGossipAge G ω S hS t := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton u =>
    simpa [subsetGossipAge_def] using measurable_gossipAge G u t
  | @cons u T hu hT ih =>
    have heq : (fun ω : StreamNetworkSample G.Edge ↦
        subsetGossipAge G ω (Finset.cons u T hu) (Finset.cons_nonempty hu) t) =
        fun ω ↦ min (gossipAge G ω u t) (subsetGossipAge G ω T hT t) := by
      funext ω
      simp only [subsetGossipAge_def, Finset.cons_eq_insert]
      rw [Finset.inf'_insert hT]
    rw [heq]
    exact (measurable_gossipAge G u t).min ih

end GossipAgeDefs

/-! ### 3. Concrete Two-Node Network Witness -/

section TwoNodeWitness

-- Concrete non-degenerate witness on `twoNodeNetwork`: for `S = {1}`, the subset AoI at `t = 1`
-- is measurable and lies in `[0, 1]`, vanishes at `t = 0`, and for `S = {0, 1}` (which contains
-- the source `0`) vanishes at `t = 1` by `subsetGossipAge_of_source_mem`.
example :
    Measurable (fun ω : StreamNetworkSample twoNodeNetwork.Edge ↦
      subsetGossipAge twoNodeNetwork ω ({1} : Finset (Fin 2)) (Finset.singleton_nonempty 1) 1) ∧
    (∀ ω : StreamNetworkSample twoNodeNetwork.Edge,
      subsetGossipAge twoNodeNetwork ω ({1} : Finset (Fin 2)) (Finset.singleton_nonempty 1) 0 = 0) ∧
    (∀ ω : StreamNetworkSample twoNodeNetwork.Edge,
      0 ≤ subsetGossipAge twoNodeNetwork ω ({1} : Finset (Fin 2)) (Finset.singleton_nonempty 1) 1 ∧
        subsetGossipAge twoNodeNetwork ω ({1} : Finset (Fin 2))
          (Finset.singleton_nonempty 1) 1 ≤ 1) ∧
    (∀ ω : StreamNetworkSample twoNodeNetwork.Edge,
      subsetGossipAge twoNodeNetwork ω ({0, 1} : Finset (Fin 2))
        (Finset.insert_nonempty 0 {1}) 1 = 0) := by
  refine ⟨measurable_subsetGossipAge twoNodeNetwork {1} (Finset.singleton_nonempty 1) 1,
    fun ω ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_⟩
  · simp [subsetGossipAge_def, gossipAge_def]
  · exact ⟨subsetGossipAge_nonneg twoNodeNetwork ω {1} (Finset.singleton_nonempty 1) zero_le_one,
      subsetGossipAge_le twoNodeNetwork ω {1} (Finset.singleton_nonempty 1) 1⟩
  · exact subsetGossipAge_of_source_mem twoNodeNetwork ω {0, 1} (Finset.insert_nonempty 0 {1})
      (Finset.mem_insert_self 0 {1}) zero_le_one

end TwoNodeWitness

end PaperLib.ProbabilityTheory
