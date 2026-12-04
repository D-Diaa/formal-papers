module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import PaperLib.Probability.Distributions.CompetingExponentials.TimeReversal
public import PaperLib.Probability.Percolation.DirectedFirstPassage.GossipAge
public import PaperLib.Probability.Percolation.DirectedFirstPassage.ReversedCausalLaw

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PaperLib.Probability.Percolation.DirectedFirstPassage.MomentRecursion
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Large-Time Age-of-Information Duality and Moment Recursions

This module establishes the pathwise and distributional duality between finite-horizon subset
age of information (AoI) in locally finite Poissonian gossip networks and directed first-passage
percolation (FPP), proves weak convergence in law and convergence of all positive integer moments as
the time horizon grows, derives unconditional Yates moment recursions for the long-term subset
AoI, and refutes literal finite-time distributional equality:

1. **Pathwise time-reversal duality
   (`PaperLib.ProbabilityTheory.ofReal_subsetGossipAge_eq_min_revCausalTime`)**:
   for positive nonexplosive Poisson clock samples and `t ≥ 0`, the subset AoI
   `subsetGossipAge G ω S hS t` satisfies
   `ENNReal.ofReal (subsetGossipAge G ω S hS t) =
     min (revCausalTime G S (reverseNetwork G.edgeRate t ω)) (ENNReal.ofReal t)`.
2. **Finite-horizon distributional identity, weak convergence, and moment convergence**:
   pushing forward across network time reversal and the reversed-causal / FPP equivalence yields
   `PaperLib.ProbabilityTheory.map_ofReal_subsetGossipAge_eq_map_min_efppTime`,
   `PaperLib.ProbabilityTheory.map_subsetGossipAge_eq_map_min_fppTime`, and
   `PaperLib.ProbabilityTheory.integral_pow_subsetGossipAge_eq_integral_min_fppTime`. Dominated
   convergence gives weak convergence in `MeasureTheory.ProbabilityMeasure`
   (`PaperLib.ProbabilityTheory.tendsto_probabilityMeasure_ofReal_subsetGossipAge_atTop`
   unconditionally in `ℝ≥0∞`, and
   `PaperLib.ProbabilityTheory.tendsto_probabilityMeasure_subsetGossipAge_atTop` in `ℝ` under
   reachability) as well as moment convergence
   (`PaperLib.ProbabilityTheory.tendsto_integral_pow_subsetGossipAge_atTop` and
   `PaperLib.ProbabilityTheory.tendsto_integral_subsetGossipAge_atTop`).
3. **Long-term subset AoI moments and unconditional Yates recursions**:
   defining `PaperLib.ProbabilityTheory.longTermSubsetAoIMoment` and
   `PaperLib.ProbabilityTheory.longTermSubsetAoI` via `Filter.limUnder Filter.atTop`,
   we identify them with the FPP moments
   (`PaperLib.ProbabilityTheory.longTermSubsetAoIMoment_eq_integral_pow_fppTime`,
   `PaperLib.ProbabilityTheory.longTermSubsetAoI_eq_integral_fppTime`) and deduce unconditional
   first-moment and higher-moment recursions (`PaperLib.ProbabilityTheory.longTermSubsetAoI_eq`,
   `PaperLib.ProbabilityTheory.longTermSubsetAoIMoment_succ_eq`).
4. **Refutation of literal finite-time distributional equality**:
   for every `t : ℝ`, `subsetGossipAge G · S hS t ≤ t` everywhere whereas `fppTime G S` assigns
   positive probability to `(t, ∞)`, refuting literal equality of pushforward laws
   (`PaperLib.ProbabilityTheory.map_subsetGossipAge_ne_map_fppTime_of_reachable`) and eventual
   equality `∃ t₀, ∀ t > t₀, ...`
   (`PaperLib.ProbabilityTheory.not_exists_forall_map_subsetGossipAge_eq_map_fppTime`).

## Main definitions

* `PaperLib.ProbabilityTheory.longTermSubsetAoIMoment`,
  `PaperLib.ProbabilityTheory.longTermSubsetAoIMoment_def`,
  `PaperLib.ProbabilityTheory.longTermSubsetAoI`,
  `PaperLib.ProbabilityTheory.longTermSubsetAoI_def`:
  long-term `k`-th moment and expected subset age of information.

## Main results

* `PaperLib.ProbabilityTheory.ofReal_subsetGossipAge_eq_min_revCausalTime`:
  pathwise time-reversal duality between subset AoI and reversed causal hitting time.
* `PaperLib.ProbabilityTheory.map_ofReal_subsetGossipAge_eq_map_min_efppTime`,
  `PaperLib.ProbabilityTheory.map_subsetGossipAge_eq_map_min_fppTime`:
  finite-horizon distributional duality in `ℝ≥0∞` and `ℝ`.
* `PaperLib.ProbabilityTheory.tendsto_probabilityMeasure_ofReal_subsetGossipAge_atTop`,
  `PaperLib.ProbabilityTheory.tendsto_probabilityMeasure_subsetGossipAge_atTop`:
  weak convergence of finite-horizon subset AoI laws to the FPP laws as `t → ∞`.
* `PaperLib.ProbabilityTheory.integral_pow_subsetGossipAge_eq_integral_min_fppTime`,
  `PaperLib.ProbabilityTheory.tendsto_integral_pow_subsetGossipAge_atTop`,
  `PaperLib.ProbabilityTheory.tendsto_integral_subsetGossipAge_atTop`:
  finite-horizon moment identities and convergence of all positive integer moments as `t → ∞`.
* `PaperLib.ProbabilityTheory.longTermSubsetAoIMoment_eq_integral_pow_fppTime`,
  `PaperLib.ProbabilityTheory.longTermSubsetAoI_eq_integral_fppTime`,
  `PaperLib.ProbabilityTheory.longTermSubsetAoI_eq`,
  `PaperLib.ProbabilityTheory.longTermSubsetAoIMoment_succ_eq`:
  identification of long-term subset AoI moments with FPP moments and unconditional Yates moment
  recursions.
* `PaperLib.ProbabilityTheory.map_subsetGossipAge_ne_map_fppTime_of_reachable`,
  `PaperLib.ProbabilityTheory.not_exists_forall_map_subsetGossipAge_eq_map_fppTime`:
  refutation of literal finite-time and large-time distributional equality.

## References

* G. Grimmett, *Percolation*, 2nd ed., Springer, 1999, DOI: 10.1007/978-3-662-03981-6.
* G. Grimmett, *Probability on Graphs*, Cambridge University Press, 2010,
  DOI: 10.1017/cbo9780511762550.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  DOI: 10.1007/978-3-030-61871-1.
* T. M. Liggett, R. H. Schonmann, and A. M. Stacey, *Domination by product measures*,
  Ann. Probab. **25** (1997), no. 1, 71–95, DOI: 10.1214/aop/1024404279.
* R. D. Yates, *The age of gossip in networks*, IEEE International Symposium on Information Theory
  (ISIT), 2021, DOI: 10.1109/isit45174.2021.9517796.

## Tags

age of information, gossip network, first-passage percolation, time reversal, moment recursion
-/

public section

noncomputable section

open Filter Finset MeasureTheory _root_.ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Pathwise Time-Reversal Duality -/

section PathwiseDuality

private def HasForwardRelay {V : Type*} (G : GossipNetwork V) (ω : StreamNetworkSample G.Edge)
    (u v : V) (a b : ℝ) : ℕ → Prop
  | 0 => u = v ∧ a ≤ b
  | n + 1 =>
    ∃ (u' : V) (h : G.digraph.Adj u u') (k : ℕ),
      let e : G.Edge := ⟨u, u', h⟩
      let τ : ℝ := streamArrival (G.edgeRate e) k (ω e)
      a ≤ τ ∧ τ ≤ b ∧ HasForwardRelay G ω u' v τ b n

private lemma hasForwardRelay_le {V : Type*} {G : GossipNetwork V}
    {ω : StreamNetworkSample G.Edge} {u v : V} {a b : ℝ} {n : ℕ}
    (h : HasForwardRelay G ω u v a b n) : a ≤ b := by
  induction n generalizing u a with
  | zero => exact h.2
  | succ n ih =>
    rcases h with ⟨u', _, _, haτ, _, hnext⟩
    exact haτ.trans (ih hnext)

private lemma hasForwardRelay_mono_left {V : Type*} {G : GossipNetwork V}
    {ω : StreamNetworkSample G.Edge} {u v : V} {a₁ a₂ b : ℝ} {n : ℕ}
    (ha : a₁ ≤ a₂) (h : HasForwardRelay G ω u v a₂ b n) :
    HasForwardRelay G ω u v a₁ b n := by
  cases n with
  | zero => exact ⟨h.1, ha.trans h.2⟩
  | succ n =>
    rcases h with ⟨u', hadj, k, haτ, hτb, hnext⟩
    exact ⟨u', hadj, k, ha.trans haτ, hτb, hnext⟩

private lemma hasForwardRelay_succ_right_iff {V : Type*} {G : GossipNetwork V}
    {ω : StreamNetworkSample G.Edge} {u v : V} {a b : ℝ} {n : ℕ} :
    HasForwardRelay G ω u v a b (n + 1) ↔
      ∃ (u' : V) (h : G.digraph.Adj u' v) (k : ℕ),
        let e : G.Edge := ⟨u', v, h⟩
        let τ : ℝ := streamArrival (G.edgeRate e) k (ω e)
        τ ≤ b ∧ HasForwardRelay G ω u u' a τ n := by
  induction n generalizing u a with
  | zero =>
    constructor
    · rintro ⟨u₁, hadj₁, k₁, haτ₁, hτ₁b, rfl, _⟩
      exact ⟨u, hadj₁, k₁, hτ₁b, rfl, haτ₁⟩
    · rintro ⟨u', hadj, k, hτb, rfl, haτ⟩
      exact ⟨v, hadj, k, haτ, hτb, rfl, hτb⟩
  | succ n ih =>
    constructor
    · rintro ⟨u₁, hadj₁, k₁, haτ₁, _, hnext⟩
      obtain ⟨u', hadj, k, hτb, hmid⟩ := ih.mp hnext
      have hτ₁τ : streamArrival (G.edgeRate ⟨u, u₁, hadj₁⟩) k₁ (ω ⟨u, u₁, hadj₁⟩) ≤
          streamArrival (G.edgeRate ⟨u', v, hadj⟩) k (ω ⟨u', v, hadj⟩) :=
        hasForwardRelay_le hmid
      exact ⟨u', hadj, k, hτb, u₁, hadj₁, k₁, haτ₁, hτ₁τ, hmid⟩
    · rintro ⟨u', hadj, k, hτb, u₁, hadj₁, k₁, haτ₁, _, hmid⟩
      have hτ₁b : streamArrival (G.edgeRate ⟨u, u₁, hadj₁⟩) k₁ (ω ⟨u, u₁, hadj₁⟩) ≤ b :=
        (hasForwardRelay_le hmid).trans hτb
      exact ⟨u₁, hadj₁, k₁, haτ₁, hτ₁b, ih.mpr ⟨u', hadj, k, hτb, hmid⟩⟩

private lemma hasCausalRelay_iff_hasForwardRelay {V : Type*} {G : GossipNetwork V}
    {ω : StreamNetworkSample G.Edge} {t s : ℝ} {n : ℕ} {u : V} :
    HasCausalRelay G ω t s n u ↔ 0 ≤ s ∧ HasForwardRelay G ω G.source u s t n := by
  induction n generalizing u t with
  | zero =>
    constructor
    · rintro ⟨rfl, hs0, hst⟩
      exact ⟨hs0, rfl, hst⟩
    · rintro ⟨hs0, rfl, hst⟩
      exact ⟨rfl, hs0, hst⟩
  | succ n ih =>
    rw [hasForwardRelay_succ_right_iff]
    constructor
    · rintro ⟨u', hadj, k, hτt, hprev⟩
      obtain ⟨hs0, hfor⟩ := ih.mp hprev
      exact ⟨hs0, u', hadj, k, hτt, hfor⟩
    · rintro ⟨hs0, u', hadj, k, hτt, hfor⟩
      exact ⟨u', hadj, k, hτt, ih.mpr ⟨hs0, hfor⟩⟩

private lemma hasRevCausalPath_nonneg {V : Type*} {G : GossipNetwork V}
    {ω : StreamNetworkSample G.Edge} {S : Finset V} {x : ℝ} {n : ℕ} {u : V}
    (h : HasRevCausalPath G ω S x n u) : 0 ≤ x := by
  induction n generalizing u x with
  | zero => exact h.2
  | succ n ih =>
    rcases h with ⟨u', _, _, hτx, hprev⟩
    exact (ih hprev).trans hτx

private lemma exists_hasForwardRelay_iff_hasRevCausalPath {V : Type*} (G : GossipNetwork V)
    [IsGossipNetwork G] {ω : StreamNetworkSample G.Edge}
    (hpos : ∀ e : G.Edge, ∀ k : ℕ, 0 < ω e k)
    (htend : ∀ e : G.Edge, Tendsto (fun n ↦ arrival streamNNReal n (ω e)) atTop atTop)
    {t : ℝ} (ht : 0 ≤ t) (S : Finset V) :
    ∀ (n : ℕ) (u : V) (y : ℝ), 0 ≤ y → y ≤ t →
      ((∃ v ∈ S, HasForwardRelay G ω u v (t - y) t n) ↔
        HasRevCausalPath G (reverseNetwork G.edgeRate t ω) S y n u) := by
  intro n
  induction n with
  | zero =>
    intro u y hy0 _
    simp only [HasForwardRelay, HasRevCausalPath_zero]
    constructor
    · rintro ⟨v, hvS, rfl, _⟩
      exact ⟨hvS, hy0⟩
    · rintro ⟨huS, _⟩
      exact ⟨u, huS, rfl, by linarith⟩
  | succ n ih =>
    intro u y _ hyt
    rw [HasRevCausalPath_succ]
    constructor
    · rintro ⟨v, hvS, u', hadj, k, hty_τ, hτ_t, hnext⟩
      let e : G.Edge := ⟨u, u', hadj⟩
      let τ : ℝ := streamArrival (G.edgeRate e) k (ω e)
      let τ' : ℝ := t - τ
      have hτ'0 : 0 ≤ τ' := sub_nonneg.mpr hτ_t
      have hτ'y : τ' ≤ y := by linarith
      have hτ't : τ' ≤ t := hτ'y.trans hyt
      have hex_rev : ∃ j : ℕ,
          streamArrival (G.edgeRate e) j (reverseNetwork G.edgeRate t ω e) = τ' :=
        (mem_range_streamArrival_reverseNetwork_iff (hpos e) (htend e) (G.edgeRate_pos e)
          ht hτ'0 hτ't).mpr ⟨k, by simp [τ', τ]⟩
      obtain ⟨j, hj⟩ := hex_rev
      have hτ'eq : t - τ' = τ := sub_sub_cancel t τ
      have hrev_next := (ih u' τ' hτ'0 hτ't).mp ⟨v, hvS, hτ'eq ▸ hnext⟩
      refine ⟨u', hadj, j, ?_, ?_⟩
      · change streamArrival (G.edgeRate e) j (reverseNetwork G.edgeRate t ω e) ≤ y
        rw [hj]
        exact hτ'y
      · change HasRevCausalPath G (reverseNetwork G.edgeRate t ω) S
          (streamArrival (G.edgeRate e) j (reverseNetwork G.edgeRate t ω e)) n u'
        rw [hj]
        exact hrev_next
    · rintro ⟨u', hadj, j, hτ'y, hprev⟩
      let e : G.Edge := ⟨u, u', hadj⟩
      let τ' : ℝ := streamArrival (G.edgeRate e) j (reverseNetwork G.edgeRate t ω e)
      have hτ'0 : 0 ≤ τ' := hasRevCausalPath_nonneg hprev
      have hτ't : τ' ≤ t := hτ'y.trans hyt
      obtain ⟨k, hk⟩ :=
        (mem_range_streamArrival_reverseNetwork_iff (hpos e) (htend e) (G.edgeRate_pos e)
          ht hτ'0 hτ't).mp ⟨j, rfl⟩
      obtain ⟨v, hvS, hnext⟩ := (ih u' τ' hτ'0 hτ't).mpr hprev
      refine ⟨v, hvS, u', hadj, k, ?_, ?_, ?_⟩
      · change t - y ≤ streamArrival (G.edgeRate e) k (ω e)
        rw [hk]
        linarith
      · change streamArrival (G.edgeRate e) k (ω e) ≤ t
        rw [hk]
        linarith
      · change HasForwardRelay G ω u' v (streamArrival (G.edgeRate e) k (ω e)) t n
        rw [hk]
        exact hnext

private lemma bddAbove_gossipTimestamp_relaySet {V : Type*} (G : GossipNetwork V)
    (ω : StreamNetworkSample G.Edge) (v : V) (t : ℝ) :
    BddAbove ({(0 : ℝ)} ∪ {s : ℝ | ∃ n : ℕ, HasCausalRelay G ω t s n v}) := by
  refine ⟨max t 0, ?_⟩
  rintro s (hs0 | ⟨_, hn⟩)
  · rw [Set.mem_singleton_iff] at hs0
    rw [hs0]
    exact le_max_right t 0
  · exact (hasForwardRelay_le (hasCausalRelay_iff_hasForwardRelay.mp hn).2).trans
      (le_max_left t 0)

/-- Pathwise time-reversal duality: for a positive nonexplosive Poisson clock sample `ω` and
`t ≥ 0`, `ENNReal.ofReal (subsetGossipAge G ω S hS t)` equals
`min (revCausalTime G S (reverseNetwork G.edgeRate t ω)) (ENNReal.ofReal t)`. -/
theorem ofReal_subsetGossipAge_eq_min_revCausalTime
    {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G] {ω : StreamNetworkSample G.Edge}
    (hpos : ∀ e : G.Edge, ∀ k : ℕ, 0 < ω e k)
    (htend : ∀ e : G.Edge, Tendsto (fun n ↦ arrival streamNNReal n (ω e)) atTop atTop)
    {S : Finset V} (hS : S.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (subsetGossipAge G ω S hS t) =
      min (revCausalTime G S (reverseNetwork G.edgeRate t ω)) (ENNReal.ofReal t) := by
  let ω_rev := reverseNetwork G.edgeRate t ω
  refine le_antisymm ?_ ?_
  · refine le_min ?_ (ENNReal.ofReal_le_ofReal (subsetGossipAge_le G ω S hS t))
    rw [revCausalTime_def]
    refine le_iInf fun y ↦ le_iInf fun ⟨n, hn⟩ ↦ ?_
    by_cases ht_y : t ≤ (y : ℝ)
    · exact (ENNReal.ofReal_le_ofReal ((subsetGossipAge_le G ω S hS t).trans ht_y)).trans_eq
        ENNReal.ofReal_coe_nnreal
    · push Not at ht_y
      obtain ⟨v, hvS, hfor⟩ :=
        (exists_hasForwardRelay_iff_hasRevCausalPath G hpos htend ht S n G.source
          (y : ℝ) y.2 ht_y.le).mpr hn
      have hcausal : HasCausalRelay G ω t (t - (y : ℝ)) n v :=
        hasCausalRelay_iff_hasForwardRelay.mpr ⟨sub_nonneg.mpr ht_y.le, hfor⟩
      have hts_le : t - (y : ℝ) ≤ gossipTimestamp G ω v t := by
        rw [gossipTimestamp_def]
        exact le_csSup (bddAbove_gossipTimestamp_relaySet G ω v t) (Or.inr ⟨n, hcausal⟩)
      have hage_le : subsetGossipAge G ω S hS t ≤ (y : ℝ) := by
        rw [subsetGossipAge_def]
        refine (Finset.inf'_le (fun u ↦ gossipAge G ω u t) hvS).trans ?_
        rw [gossipAge_def]
        linarith
      exact (ENNReal.ofReal_le_ofReal hage_le).trans_eq ENNReal.ofReal_coe_nnreal
  · refine le_of_forall_gt_imp_ge_of_dense fun w hw ↦ ?_
    by_cases htw : ENNReal.ofReal t ≤ w
    · exact (min_le_right _ _).trans htw
    · push Not at htw
      have hw_top : w ≠ ⊤ := (htw.trans_le le_top).ne
      set z : ℝ := w.toReal
      have hw_eq : ENNReal.ofReal z = w := ENNReal.ofReal_toReal hw_top
      have hz_pos : 0 < z := ENNReal.ofReal_pos.mp (hw_eq ▸ (zero_le.trans_lt hw))
      have haz : subsetGossipAge G ω S hS t < z :=
        (ENNReal.ofReal_lt_ofReal_iff hz_pos).mp (hw_eq.symm ▸ hw)
      have ht_pos : 0 < t :=
        ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hz_pos).trans (hw_eq ▸ htw))
      have hzt : z < t := (ENNReal.ofReal_lt_ofReal_iff ht_pos).mp (hw_eq.symm ▸ htw)
      rw [subsetGossipAge_def, Finset.inf'_lt_iff] at haz
      obtain ⟨v, hvS, hvz⟩ := haz
      rw [gossipAge_def, gossipTimestamp_def] at hvz
      have htz_lt : t - z < sSup ({(0 : ℝ)} ∪ {s : ℝ | ∃ n : ℕ, HasCausalRelay G ω t s n v}) := by
        linarith
      obtain ⟨s, hs_mem, htz_s⟩ :=
        (lt_csSup_iff (bddAbove_gossipTimestamp_relaySet G ω v t) ⟨0, Or.inl rfl⟩).mp htz_lt
      rcases hs_mem with rfl | ⟨n, hn⟩
      · linarith
      · obtain ⟨_, hfor⟩ := hasCausalRelay_iff_hasForwardRelay.mp hn
        have hfor' : HasForwardRelay G ω G.source v (t - z) t n :=
          hasForwardRelay_mono_left htz_s.le hfor
        have hm :=
          (exists_hasForwardRelay_iff_hasRevCausalPath G hpos htend ht S n G.source
            z hz_pos.le hzt.le).mp ⟨v, hvS, hfor'⟩
        let z_nn : ℝ≥0 := ⟨z, hz_pos.le⟩
        have hrev_le : revCausalTime G S ω_rev ≤ (z_nn : ℝ≥0∞) := iInf₂_le z_nn ⟨n, hm⟩
        have hz_eq : (z_nn : ℝ≥0∞) = w := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact hw_eq
        exact (min_le_left _ _).trans (hrev_le.trans_eq hz_eq)

end PathwiseDuality

/-! ### 2. Finite-Horizon Distributional Duality and Moment Convergence -/

section DistributionalDualityAndMoments

/-- Finite-horizon distributional duality in `ℝ≥0∞`: for `0 ≤ t`, the pushforward of
`streamNetworkMeasure G.Edge` under `fun ω ↦ ENNReal.ofReal (subsetGossipAge G ω S hS t)` equals
the pushforward of `fppMeasure G` under `fun w ↦ min (efppTime G S w) (ENNReal.ofReal t)`. -/
theorem map_ofReal_subsetGossipAge_eq_map_min_efppTime
    {V : Type*} [Countable V] (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) (hS : S.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    (streamNetworkMeasure G.Edge).map (fun ω ↦ ENNReal.ofReal (subsetGossipAge G ω S hS t)) =
      (fppMeasure G).map (fun w ↦ min (efppTime G S w) (ENNReal.ofReal t)) := by
  let P := streamNetworkMeasure G.Edge
  have hpos_ae : ∀ᵐ ω ∂P, ∀ (e : G.Edge) (k : ℕ), 0 < ω e k :=
    ae_all_iff.mpr fun e ↦ ae_of_ae_map (measurable_pi_apply e).aemeasurable
      ((hasLaw_eval_streamNetworkMeasure e).map_eq.symm ▸ ae_pos_poissonStreamMeasure)
  have htend_ae : ∀ᵐ ω ∂P,
      ∀ e : G.Edge, Tendsto (fun n ↦ arrival streamNNReal n (ω e)) atTop atTop :=
    ae_all_iff.mpr fun e ↦ ae_of_ae_map (measurable_pi_apply e).aemeasurable
      ((hasLaw_eval_streamNetworkMeasure e).map_eq.symm ▸ ae_tendsto_arrival_streamNNReal)
  have hae : (fun ω : StreamNetworkSample G.Edge ↦
        ENNReal.ofReal (subsetGossipAge G ω S hS t)) =ᵐ[P]
      fun ω ↦ min (revCausalTime G S (reverseNetwork G.edgeRate t ω)) (ENNReal.ofReal t) := by
    filter_upwards [hpos_ae, htend_ae] with ω hpos htend
    exact ofReal_subsetGossipAge_eq_min_revCausalTime G hpos htend hS ht
  rw [Measure.map_congr hae]
  have htrunc_meas : Measurable (fun x : ℝ≥0∞ ↦ min x (ENNReal.ofReal t)) :=
    measurable_id.min measurable_const
  change P.map ((fun x : ℝ≥0∞ ↦ min x (ENNReal.ofReal t)) ∘
      (revCausalTime G S ∘ reverseNetwork G.edgeRate t)) =
    (fppMeasure G).map ((fun x : ℝ≥0∞ ↦ min x (ENNReal.ofReal t)) ∘ efppTime G S)
  rw [← Measure.map_map htrunc_meas
      ((measurable_revCausalTime G S).comp (measurable_reverseNetwork G.edgeRate t)),
    ← Measure.map_map (measurable_revCausalTime G S) (measurable_reverseNetwork G.edgeRate t),
    (measurePreserving_reverseNetwork G.edgeRate t).map_eq,
    map_revCausalTime_eq_map_efppTime G S,
    Measure.map_map htrunc_meas (measurable_efppTime G S)]

/-- Real-valued finite-horizon distributional duality: when `S` is reachable from `G.source` and
`0 ≤ t`, the law of `subsetGossipAge G · S hS t` under `streamNetworkMeasure G.Edge` equals the law
of `min (fppTime G S ·) t` under `fppMeasure G`. -/
theorem map_subsetGossipAge_eq_map_min_fppTime
    {V : Type*} [Countable V] (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) (hS : S.Nonempty)
    (hreach : ∃ v ∈ S, Relation.ReflTransGen G.digraph.Adj G.source v)
    {t : ℝ} (ht : 0 ≤ t) :
    (streamNetworkMeasure G.Edge).map (fun ω ↦ subsetGossipAge G ω S hS t) =
      (fppMeasure G).map (fun w ↦ min (fppTime G S w) t) := by
  have hlhs : (fun ω : StreamNetworkSample G.Edge ↦ subsetGossipAge G ω S hS t) =
      ENNReal.toReal ∘ fun ω ↦ ENNReal.ofReal (subsetGossipAge G ω S hS t) := by
    funext ω
    exact (ENNReal.toReal_ofReal (subsetGossipAge_nonneg G ω S hS ht)).symm
  have hrhs : (fun w : FPPSample G ↦ min (fppTime G S w) t) =
      ENNReal.toReal ∘ fun w ↦ min (efppTime G S w) (ENNReal.ofReal t) := by
    funext w
    dsimp only [Function.comp_apply]
    rw [← ofReal_fppTime_eq_efppTime_of_reachable G hreach w, ← ENNReal.ofReal_min,
      ENNReal.toReal_ofReal (le_min (fppTime_nonneg G S w) ht)]
  rw [hlhs, hrhs,
    ← Measure.map_map ENNReal.measurable_toReal
      (measurable_subsetGossipAge G S hS t).ennreal_ofReal,
    ← Measure.map_map ENNReal.measurable_toReal
      ((measurable_efppTime G S).min measurable_const),
    map_ofReal_subsetGossipAge_eq_map_min_efppTime G S hS ht]

/-- Weak convergence of the `ℝ≥0∞`-valued subset AoI law as `t → ∞`: unconditionally (without
assuming reachability of `S` from `G.source`), the pushforward probability measure of
`fun ω ↦ ENNReal.ofReal (subsetGossipAge G ω S hS t)` under `streamNetworkMeasure G.Edge`
converges weakly in `MeasureTheory.ProbabilityMeasure ℝ≥0∞` to the pushforward probability measure
of `efppTime G S` under `fppMeasure G`. -/
theorem tendsto_probabilityMeasure_ofReal_subsetGossipAge_atTop
    {V : Type*} [Countable V] (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) (hS : S.Nonempty) :
    Tendsto
      (fun t : ℝ ↦
        ((streamNetworkMeasure G.Edge).map
          (fun ω ↦ ENNReal.ofReal (subsetGossipAge G ω S hS t))).toProbabilityMeasure)
      atTop
      (nhds ((fppMeasure G).map (efppTime G S)).toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hcongr : (fun t : ℝ ↦
        ∫ x : ℝ≥0∞, f x
          ∂(((streamNetworkMeasure G.Edge).map
            (fun ω ↦ ENNReal.ofReal (subsetGossipAge G ω S hS t))).toProbabilityMeasure :
              Measure ℝ≥0∞)) =ᶠ[atTop]
      fun t : ℝ ↦
        ∫ w : FPPSample G, f (min (efppTime G S w) (ENNReal.ofReal t)) ∂(fppMeasure G) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Measure.coe_toProbabilityMeasure,
      map_ofReal_subsetGossipAge_eq_map_min_efppTime G S hS ht,
      integral_map ((measurable_efppTime G S).min measurable_const).aemeasurable
        f.continuous.measurable.aestronglyMeasurable]
  rw [Measure.coe_toProbabilityMeasure ((fppMeasure G).map (efppTime G S)),
    integral_map (measurable_efppTime G S).aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
  refine Tendsto.congr' hcongr.symm ?_
  exact tendsto_integral_filter_of_dominated_convergence
    (F := fun (t : ℝ) (w : FPPSample G) ↦ f (min (efppTime G S w) (ENNReal.ofReal t)))
    (f := fun w : FPPSample G ↦ f (efppTime G S w))
    (l := (atTop : Filter ℝ)) (μ := fppMeasure G)
    (fun _ ↦ ‖f‖)
    (Filter.Eventually.of_forall fun t ↦
      (f.continuous.measurable.comp
        ((measurable_efppTime G S).min measurable_const)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ↦ ae_of_all _ fun w ↦ f.norm_coe_le_norm _)
    (integrable_const ‖f‖)
    (ae_of_all _ fun w ↦ by
      have hmin : Tendsto (fun t : ℝ ↦ min (efppTime G S w) (ENNReal.ofReal t))
          atTop (nhds (efppTime G S w)) := by
        simpa only [min_top_right] using tendsto_const_nhds.min ENNReal.tendsto_ofReal_atTop
      exact (f.continuous.tendsto (efppTime G S w)).comp hmin)

/-- Weak convergence of the real-valued subset AoI law as `t → ∞`: when `S` is reachable from
`G.source`, the pushforward probability measure of `fun ω ↦ subsetGossipAge G ω S hS t` under
`streamNetworkMeasure G.Edge` converges weakly in `MeasureTheory.ProbabilityMeasure ℝ` to the
pushforward probability measure of `fppTime G S` under `fppMeasure G`. -/
theorem tendsto_probabilityMeasure_subsetGossipAge_atTop
    {V : Type*} [Countable V] (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) (hS : S.Nonempty)
    (hreach : ∃ v ∈ S, Relation.ReflTransGen G.digraph.Adj G.source v) :
    Tendsto
      (fun t : ℝ ↦
        ((streamNetworkMeasure G.Edge).map
          (fun ω ↦ subsetGossipAge G ω S hS t)).toProbabilityMeasure)
      atTop
      (nhds ((fppMeasure G).map (fppTime G S)).toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hcongr : (fun t : ℝ ↦
        ∫ x : ℝ, f x
          ∂(((streamNetworkMeasure G.Edge).map
            (fun ω ↦ subsetGossipAge G ω S hS t)).toProbabilityMeasure : Measure ℝ)) =ᶠ[atTop]
      fun t : ℝ ↦ ∫ w : FPPSample G, f (min (fppTime G S w) t) ∂(fppMeasure G) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Measure.coe_toProbabilityMeasure,
      map_subsetGossipAge_eq_map_min_fppTime G S hS hreach ht,
      integral_map ((measurable_fppTime G S).min measurable_const).aemeasurable
        f.continuous.measurable.aestronglyMeasurable]
  rw [Measure.coe_toProbabilityMeasure ((fppMeasure G).map (fppTime G S)),
    integral_map (measurable_fppTime G S).aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
  refine Tendsto.congr' hcongr.symm ?_
  exact tendsto_integral_filter_of_dominated_convergence
    (F := fun (t : ℝ) (w : FPPSample G) ↦ f (min (fppTime G S w) t))
    (f := fun w : FPPSample G ↦ f (fppTime G S w))
    (l := (atTop : Filter ℝ)) (μ := fppMeasure G)
    (fun _ ↦ ‖f‖)
    (Filter.Eventually.of_forall fun t ↦
      (f.continuous.measurable.comp
        ((measurable_fppTime G S).min measurable_const)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ↦ ae_of_all _ fun w ↦ f.norm_coe_le_norm _)
    (integrable_const ‖f‖)
    (ae_of_all _ fun w ↦ tendsto_const_nhds.congr'
      ((eventually_ge_atTop (fppTime G S w)).mono fun t ht ↦ by
        dsimp only
        rw [min_eq_left ht]))

/-- Equality of `k`-th moments at horizon `t ≥ 0` between `subsetGossipAge G · S hS t` and
`min (fppTime G S ·) t` whenever `S` is reachable from `G.source`. -/
theorem integral_pow_subsetGossipAge_eq_integral_min_fppTime
    {V : Type*} [Countable V] (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) (hS : S.Nonempty)
    (hreach : ∃ v ∈ S, Relation.ReflTransGen G.digraph.Adj G.source v)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ∫ ω : StreamNetworkSample G.Edge, (subsetGossipAge G ω S hS t) ^ k
        ∂(streamNetworkMeasure G.Edge) =
      ∫ w : FPPSample G, (min (fppTime G S w) t) ^ k ∂(fppMeasure G) := by
  rw [← integral_map (measurable_subsetGossipAge G S hS t).aemeasurable
      (continuous_pow k).aestronglyMeasurable,
    ← integral_map ((measurable_fppTime G S).min measurable_const).aemeasurable
      (continuous_pow k).aestronglyMeasurable,
    map_subsetGossipAge_eq_map_min_fppTime G S hS hreach ht]

/-- Convergence of all positive integer moments of `subsetGossipAge G · S hS t` as `t → ∞` to the
corresponding moments of `fppTime G S` under reachability of `S` from `G.source`. -/
theorem tendsto_integral_pow_subsetGossipAge_atTop
    {V : Type*} [Countable V] (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) (hS : S.Nonempty)
    (hreach : ∃ v ∈ S, Relation.ReflTransGen G.digraph.Adj G.source v) (k : ℕ) :
    Tendsto (fun t : ℝ ↦ ∫ ω : StreamNetworkSample G.Edge,
        (subsetGossipAge G ω S hS t) ^ k ∂(streamNetworkMeasure G.Edge))
      atTop (nhds (∫ w : FPPSample G, (fppTime G S w) ^ k ∂(fppMeasure G))) := by
  have hcongr : (fun t : ℝ ↦ ∫ ω : StreamNetworkSample G.Edge,
        (subsetGossipAge G ω S hS t) ^ k ∂(streamNetworkMeasure G.Edge)) =ᶠ[atTop]
      fun t : ℝ ↦ ∫ w : FPPSample G, (min (fppTime G S w) t) ^ k ∂(fppMeasure G) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact integral_pow_subsetGossipAge_eq_integral_min_fppTime G S hS hreach ht k
  refine Tendsto.congr' hcongr.symm ?_
  exact tendsto_integral_filter_of_dominated_convergence
    (F := fun (t : ℝ) (w : FPPSample G) ↦ (min (fppTime G S w) t) ^ k)
    (f := fun w : FPPSample G ↦ (fppTime G S w) ^ k)
    (l := (atTop : Filter ℝ)) (μ := fppMeasure G)
    (fun w : FPPSample G ↦ (fppTime G S w) ^ k)
    (Filter.Eventually.of_forall fun t ↦
      (((measurable_fppTime G S).min measurable_const).pow_const k).aestronglyMeasurable)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ae_of_all _ fun w ↦ by
      have hmin_nonneg : 0 ≤ min (fppTime G S w) t := le_min (fppTime_nonneg G S w) ht
      rw [Real.norm_of_nonneg (pow_nonneg hmin_nonneg k)]
      exact pow_le_pow_left₀ hmin_nonneg (min_le_left _ _) k)
    (integrable_pow_fppTime G hreach k)
    (ae_of_all _ fun w ↦ tendsto_const_nhds.congr'
      ((eventually_ge_atTop (fppTime G S w)).mono fun t ht ↦ by dsimp only; rw [min_eq_left ht]))

/-- Convergence of the expected subset AoI `E[subsetGossipAge G · S hS t]` as `t → ∞` to the
expected directed first-passage time `E[fppTime G S]`. -/
theorem tendsto_integral_subsetGossipAge_atTop
    {V : Type*} [Countable V] (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) (hS : S.Nonempty)
    (hreach : ∃ v ∈ S, Relation.ReflTransGen G.digraph.Adj G.source v) :
    Tendsto (fun t : ℝ ↦ ∫ ω : StreamNetworkSample G.Edge,
        subsetGossipAge G ω S hS t ∂(streamNetworkMeasure G.Edge))
      atTop (nhds (∫ w : FPPSample G, fppTime G S w ∂(fppMeasure G))) := by
  simpa only [pow_one] using tendsto_integral_pow_subsetGossipAge_atTop G S hS hreach 1

end DistributionalDualityAndMoments

/-! ### 3. Long-Term Subset AoI Moments and Unconditional Yates Recursions -/

section LongTermAoIRecursion

/-- Long-term `k`-th moment `lim_{t → ∞} E[X_S(t)^k]` of the subset age of information of `S`
in gossip network `G`. -/
@[expose]
def longTermSubsetAoIMoment {V : Type*} (G : GossipNetwork V) (S : Finset V) (hS : S.Nonempty)
    (k : ℕ) : ℝ :=
  limUnder atTop (fun t : ℝ ↦ ∫ ω : StreamNetworkSample G.Edge,
    (subsetGossipAge G ω S hS t) ^ k ∂(streamNetworkMeasure G.Edge))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.longTermSubsetAoIMoment`. -/
theorem longTermSubsetAoIMoment_def {V : Type*} (G : GossipNetwork V) (S : Finset V)
    (hS : S.Nonempty) (k : ℕ) :
    longTermSubsetAoIMoment G S hS k =
      limUnder atTop (fun t : ℝ ↦ ∫ ω : StreamNetworkSample G.Edge,
        (subsetGossipAge G ω S hS t) ^ k ∂(streamNetworkMeasure G.Edge)) :=
  rfl

/-- Long-term expected subset age of information `lim_{t → ∞} E[X_S(t)]` of `S` in `G`. -/
@[expose]
def longTermSubsetAoI {V : Type*} (G : GossipNetwork V) (S : Finset V) (hS : S.Nonempty) : ℝ :=
  longTermSubsetAoIMoment G S hS 1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.longTermSubsetAoI`. -/
theorem longTermSubsetAoI_def {V : Type*} (G : GossipNetwork V) (S : Finset V)
    (hS : S.Nonempty) :
    longTermSubsetAoI G S hS = longTermSubsetAoIMoment G S hS 1 :=
  rfl

/-- Under reachability of `S` from `G.source`, `longTermSubsetAoIMoment G S hS k` equals the
`k`-th FPP moment `E[fppTime G S ^ k]`. -/
theorem longTermSubsetAoIMoment_eq_integral_pow_fppTime
    {V : Type*} [Countable V] (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) (hS : S.Nonempty)
    (hreach : ∃ v ∈ S, Relation.ReflTransGen G.digraph.Adj G.source v) (k : ℕ) :
    longTermSubsetAoIMoment G S hS k =
      ∫ w : FPPSample G, (fppTime G S w) ^ k ∂(fppMeasure G) :=
  (tendsto_integral_pow_subsetGossipAge_atTop G S hS hreach k).limUnder_eq

/-- Under reachability of `S` from `G.source`, `longTermSubsetAoI G S hS` equals the expected
directed first-passage time `E[fppTime G S]`. -/
theorem longTermSubsetAoI_eq_integral_fppTime
    {V : Type*} [Countable V] (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) (hS : S.Nonempty)
    (hreach : ∃ v ∈ S, Relation.ReflTransGen G.digraph.Adj G.source v) :
    longTermSubsetAoI G S hS = ∫ w : FPPSample G, fppTime G S w ∂(fppMeasure G) := by
  simpa only [longTermSubsetAoI_def, pow_one] using
    longTermSubsetAoIMoment_eq_integral_pow_fppTime G S hS hreach 1

/-- **Unconditional Yates first-moment recursion.** For any locally finite gossip network `G` on a
countable vertex type with `G.source ∉ S` and `S` reachable from `G.source`,
`longTermSubsetAoI G S hS = (1 + ∑ e ∈ G.interiorInBoundary S,
G.edgeRate e * longTermSubsetAoI G (insert e.src S) ...) / G.totalBoundaryRate S`. -/
theorem longTermSubsetAoI_eq {V : Type*} [Countable V] [DecidableEq V]
    (G : GossipNetwork V) [IsGossipNetwork G] {S : Finset V} (hS : S.Nonempty)
    (h0 : G.source ∉ S)
    (hreach : ∃ v ∈ S, Relation.ReflTransGen G.digraph.Adj G.source v) :
    longTermSubsetAoI G S hS =
      (1 + ∑ e ∈ G.interiorInBoundary S,
          G.edgeRate e *
            longTermSubsetAoI G (insert e.src S) (Finset.insert_nonempty e.src S)) /
        G.totalBoundaryRate S := by
  rw [longTermSubsetAoI_eq_integral_fppTime G S hS hreach, integral_fppTime_eq G h0 hreach]
  congr 2
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hreach_ins : ∃ v ∈ insert e.src S, Relation.ReflTransGen G.digraph.Adj G.source v := by
    rcases hreach with ⟨v, hvS, hrv⟩
    exact ⟨v, Finset.mem_insert_of_mem hvS, hrv⟩
  rw [longTermSubsetAoI_eq_integral_fppTime G (insert e.src S)
    (Finset.insert_nonempty e.src S) hreach_ins]

/-- **Unconditional `(k + 1)`-st moment recursion for long-term subset AoI.** For any locally
finite gossip network `G` on a countable vertex type with `G.source ∉ S` and `S` reachable from
`G.source`, `longTermSubsetAoIMoment G S hS (k + 1)` satisfies Yates' recursion. -/
theorem longTermSubsetAoIMoment_succ_eq {V : Type*} [Countable V] [DecidableEq V]
    (G : GossipNetwork V) [IsGossipNetwork G] {S : Finset V} (hS : S.Nonempty)
    (h0 : G.source ∉ S)
    (hreach : ∃ v ∈ S, Relation.ReflTransGen G.digraph.Adj G.source v) (k : ℕ) :
    longTermSubsetAoIMoment G S hS (k + 1) =
      ((k + 1 : ℝ) * longTermSubsetAoIMoment G S hS k +
          ∑ e ∈ G.interiorInBoundary S,
            G.edgeRate e *
              longTermSubsetAoIMoment G (insert e.src S) (Finset.insert_nonempty e.src S)
                (k + 1)) /
        G.totalBoundaryRate S := by
  rw [longTermSubsetAoIMoment_eq_integral_pow_fppTime G S hS hreach (k + 1),
    longTermSubsetAoIMoment_eq_integral_pow_fppTime G S hS hreach k,
    integral_pow_fppTime_eq G h0 hreach k]
  congr 2
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hreach_ins : ∃ v ∈ insert e.src S, Relation.ReflTransGen G.digraph.Adj G.source v := by
    rcases hreach with ⟨v, hvS, hrv⟩
    exact ⟨v, Finset.mem_insert_of_mem hvS, hrv⟩
  rw [longTermSubsetAoIMoment_eq_integral_pow_fppTime G (insert e.src S)
    (Finset.insert_nonempty e.src S) hreach_ins (k + 1)]

end LongTermAoIRecursion

/-! ### 4. Refutation of Literal Finite-Time Duality -/

section DualityRefutation

/-- For every reachable non-source target set `S` and every finite time `t : ℝ`, literal
distributional equality between `subsetGossipAge G · S hS t` and `fppTime G S` fails:
`subsetGossipAge G · S hS t ≤ t` everywhere, whereas `fppTime G S` assigns strictly positive
probability to `(t, ∞)`. -/
theorem map_subsetGossipAge_ne_map_fppTime_of_reachable
    {V : Type*} [Countable V] (G : GossipNetwork V) [IsGossipNetwork G]
    {S : Finset V} (hS : S.Nonempty) (h0 : G.source ∉ S)
    (hreach : ∃ v ∈ S, Relation.ReflTransGen G.digraph.Adj G.source v) (t : ℝ) :
    (streamNetworkMeasure G.Edge).map (fun ω ↦ subsetGossipAge G ω S hS t) ≠
      (fppMeasure G).map (fppTime G S) := by
  intro hlaw
  have hmeas_eq := congrArg (fun μ : Measure ℝ ↦ μ (Set.Ioi t)) hlaw
  have hpre_age : (fun ω : StreamNetworkSample G.Edge ↦ subsetGossipAge G ω S hS t) ⁻¹'
      Set.Ioi t = ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_lt]
    exact subsetGossipAge_le G ω S hS t
  have hlhs : ((streamNetworkMeasure G.Edge).map (fun ω ↦ subsetGossipAge G ω S hS t))
      (Set.Ioi t) = 0 := by
    rw [Measure.map_apply (measurable_subsetGossipAge G S hS t) measurableSet_Ioi, hpre_age,
      measure_empty]
  have hB : (G.inBoundary S).Nonempty := G.nonempty_inBoundary_of_reachable h0 hreach
  let _ : Nonempty (G.inBoundary S) := hB.coe_sort
  let W := boundaryClock G S
  have hmin_law : HasLaw (expMin W) (expMeasure (G.totalBoundaryRate S)) (fppMeasure G) := by
    have h1 := hasLaw_expMin (fun e : G.inBoundary S ↦ G.edgeRate_pos e.1)
      (iIndepFun_boundaryClock G S) (hasLaw_boundaryClock G S)
    rwa [Finset.sum_coe_sort (G.inBoundary S) G.edgeRate, ← G.totalBoundaryRate_def] at h1
  have hmin_pos : 0 < (fppMeasure G) {w : FPPSample G | t < expMin W w} := by
    have hpre_min : {w : FPPSample G | t < expMin W w} = expMin W ⁻¹' Set.Ioi t := rfl
    rw [hpre_min, ← Measure.map_apply (measurable_expMin (measurable_boundaryClock G S))
        measurableSet_Ioi,
      hmin_law.map_eq,
      TauCeti.Probability.measure_Ioi_expMeasure (G.totalBoundaryRate_pos_of_nonempty_inBoundary hB)
        t]
    split_ifs <;> exact ENNReal.ofReal_pos.mpr (by positivity)
  have hsub : {w : FPPSample G | t < expMin W w} ⊆ {w : FPPSample G | t < fppTime G S w} := by
    intro w hw
    change t < expMin W w at hw
    change t < fppTime G S w
    rcases lt_or_ge t 0 with ht0 | ht0
    · exact ht0.trans_le (fppTime_nonneg G S w)
    · have hm_pos : 0 < expMin W w := ht0.trans_lt hw
      have hm_le : ENNReal.ofReal (expMin W w) ≤ efppTime G S w := by
        rw [efppTime_eq_iInf_inBoundary G h0 w]
        refine le_iInf₂ fun e he ↦ ?_
        refine le_trans ?_ le_self_add
        have hmin_le : expMin W w ≤ w e := by
          simpa only [W, boundaryClock_apply] using expMin_le W w ⟨e, he⟩
        exact ENNReal.ofReal_le_ofReal hmin_le
      rw [← ofReal_fppTime_eq_efppTime_of_reachable G hreach w] at hm_le
      have hfpp_pos : 0 < fppTime G S w :=
        ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hm_pos).trans_le hm_le)
      exact (ENNReal.ofReal_lt_ofReal_iff hfpp_pos).mp
        ((ENNReal.ofReal_lt_ofReal_iff hm_pos).mpr hw |>.trans_le hm_le)
  have hrhs_pos : 0 < ((fppMeasure G).map (fppTime G S)) (Set.Ioi t) := by
    rw [Measure.map_apply (measurable_fppTime G S) measurableSet_Ioi]
    exact hmin_pos.trans_le (measure_mono hsub)
  rw [hlhs] at hmeas_eq
  exact hrhs_pos.ne' hmeas_eq.symm

/-- No non-source nonempty finite target set `S` has subset AoI law matching `fppTime G S` for
all sufficiently large `t`. -/
theorem not_exists_forall_map_subsetGossipAge_eq_map_fppTime
    {V : Type*} [Countable V] (G : GossipNetwork V) [IsGossipNetwork G]
    {S : Finset V} (hS : S.Nonempty) (h0 : G.source ∉ S) :
    ¬ ∃ t₀ : ℝ, ∀ t > t₀,
      (streamNetworkMeasure G.Edge).map (fun ω ↦ subsetGossipAge G ω S hS t) =
        (fppMeasure G).map (fppTime G S) := by
  rintro ⟨t₀, ht₀⟩
  let t : ℝ := max t₀ 0 + 1
  have ht_gt : t > t₀ := by linarith [le_max_left t₀ 0]
  have ht_pos : 0 < t := by linarith [le_max_right t₀ 0]
  by_cases hreach : ∃ v ∈ S, Relation.ReflTransGen G.digraph.Adj G.source v
  · exact map_subsetGossipAge_ne_map_fppTime_of_reachable G hS h0 hreach t (ht₀ t ht_gt)
  · have hlaw := ht₀ t ht_gt
    have hmeas_eq := congrArg (fun μ : Measure ℝ ↦ μ (Set.Ioi (0 : ℝ))) hlaw
    have hefpp_top : ∀ w : FPPSample G, efppTime G S w = ⊤ := by
      intro w
      rw [efppTime_def, eq_top_iff]
      refine le_iInf fun v ↦ le_iInf fun hvS ↦ le_iInf fun p ↦ ?_
      exact absurd ⟨v, hvS, (Digraph.nonempty_arrowWalk_iff_reflTransGen).mp ⟨p⟩⟩ hreach
    have hfpp_zero : fppTime G S = fun _ ↦ 0 := by
      funext w
      rw [fppTime_def, hefpp_top w, ENNReal.toReal_top]
    have hage_t : ∀ ω : StreamNetworkSample G.Edge, subsetGossipAge G ω S hS t = t := fun ω ↦
      subsetGossipAge_eq_of_not_reachable G ω S hS t fun v hv hrv ↦ hreach ⟨v, hv, hrv⟩
    have hlhs : ((streamNetworkMeasure G.Edge).map (fun ω ↦ subsetGossipAge G ω S hS t))
        (Set.Ioi (0 : ℝ)) = 1 := by
      simp_rw [hage_t]
      rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_apply' _ measurableSet_Ioi,
        Set.indicator_of_mem ht_pos, Pi.one_apply]
    have hrhs : ((fppMeasure G).map (fppTime G S)) (Set.Ioi (0 : ℝ)) = 0 := by
      rw [hfpp_zero, Measure.map_const, measure_univ, one_smul,
        Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_notMem (lt_irrefl (0 : ℝ))]
    rw [hlhs, hrhs] at hmeas_eq
    exact one_ne_zero hmeas_eq

-- Concrete non-degenerate witness on `twoNodeNetwork`: the long-term subset AoI of `{1}` is
-- `1`, its long-term second moment is `2`, and literal finite-time distributional equality fails at
-- `t = 1`.
example :
    longTermSubsetAoI twoNodeNetwork ({1} : Finset (Fin 2)) (Finset.singleton_nonempty 1) = 1 ∧
      longTermSubsetAoIMoment twoNodeNetwork ({1} : Finset (Fin 2))
        (Finset.singleton_nonempty 1) 2 = 2 ∧
      (streamNetworkMeasure twoNodeNetwork.Edge).map
          (fun ω ↦ subsetGossipAge twoNodeNetwork ω ({1} : Finset (Fin 2))
            (Finset.singleton_nonempty 1) 1) ≠
        (fppMeasure twoNodeNetwork).map (fppTime twoNodeNetwork ({1} : Finset (Fin 2))) := by
  have h0 : twoNodeNetwork.source ∉ ({1} : Finset (Fin 2)) := by decide
  have hreach : ∃ v ∈ ({1} : Finset (Fin 2)),
      Relation.ReflTransGen twoNodeNetwork.digraph.Adj twoNodeNetwork.source v :=
    ⟨1, Finset.mem_singleton_self 1, Relation.ReflTransGen.single ⟨rfl, rfl⟩⟩
  have h1 : ∫ w, fppTime twoNodeNetwork ({1} : Finset (Fin 2)) w ∂(fppMeasure twoNodeNetwork) =
      1 := by
    rw [integral_fppTime_eq twoNodeNetwork h0 hreach,
      twoNodeNetwork_interiorInBoundary_singleton_one,
      twoNodeNetwork_totalBoundaryRate_singleton_one, Finset.sum_empty, add_zero, div_one]
  refine ⟨?_, ?_,
    map_subsetGossipAge_ne_map_fppTime_of_reachable twoNodeNetwork
      (Finset.singleton_nonempty 1) h0 hreach 1⟩
  · rw [longTermSubsetAoI_eq_integral_fppTime twoNodeNetwork {1}
      (Finset.singleton_nonempty 1) hreach, h1]
  · rw [longTermSubsetAoIMoment_eq_integral_pow_fppTime twoNodeNetwork {1}
      (Finset.singleton_nonempty 1) hreach 2]
    have h2 := integral_pow_fppTime_eq twoNodeNetwork h0 hreach 1
    rw [twoNodeNetwork_interiorInBoundary_singleton_one,
      twoNodeNetwork_totalBoundaryRate_singleton_one, Finset.sum_empty, add_zero, div_one] at h2
    simp only [pow_one] at h2
    rw [h2, h1]
    norm_num

end DualityRefutation

end PaperLib.ProbabilityTheory
