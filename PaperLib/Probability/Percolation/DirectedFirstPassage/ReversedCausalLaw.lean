module

public import PaperLib.Probability.Distributions.CompetingExponentials.Restart
public import PaperLib.Probability.Percolation.DirectedFirstPassage.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import PaperLib.Probability.Percolation.DirectedFirstPassage.MomentRecursion
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Reversed-Time Causal Paths and First-Passage Distributional Law

This module defines reversed-time causal relay paths and their first hitting time
`PaperLib.ProbabilityTheory.revCausalTime` on independent Poisson clock networks
`StreamNetworkSample G.Edge`, and proves under standard Lean axioms that for every locally finite
gossip network `G` on a countable vertex type and every finite vertex subset `S`, the law of
`revCausalTime G S` under `streamNetworkMeasure G.Edge` equals the law of `efppTime G S` under
`fppMeasure G`.

## Main definitions

* `PaperLib.ProbabilityTheory.HasRevCausalPath`:
  `n`-hop reversed-time causal walk relation on clock streams.
* `PaperLib.ProbabilityTheory.revCausalTime`:
  extended first hitting time along reversed-time causal walks from `G.source`.

## Main results

* `PaperLib.ProbabilityTheory.HasRevCausalPath_def`,
  `PaperLib.ProbabilityTheory.HasRevCausalPath_zero`,
  `PaperLib.ProbabilityTheory.HasRevCausalPath_succ`:
  definitional and recursive characterizations of reversed-time causal paths.
* `PaperLib.ProbabilityTheory.revCausalTime_def`,
  `PaperLib.ProbabilityTheory.revCausalTime_of_mem`,
  `PaperLib.ProbabilityTheory.revCausalTime_empty`,
  `PaperLib.ProbabilityTheory.revCausalTime_lt_iff`,
  `PaperLib.ProbabilityTheory.revCausalTime_lt_ofReal_iff`,
  `PaperLib.ProbabilityTheory.measurable_revCausalTime`:
  boundary values, strict upper-bound characterizations, and measurability of `revCausalTime`.
* `PaperLib.ProbabilityTheory.map_revCausalTime_eq_map_efppTime_of_fintype`:
  distributional equivalence between `revCausalTime` and `efppTime` on finite gossip networks.
* `PaperLib.ProbabilityTheory.map_revCausalTime_eq_map_efppTime`:
  distributional equivalence between `revCausalTime` and `efppTime` on countable locally finite
  gossip networks.

## Implementation notes

## References

* G. Grimmett, *Percolation*, 2nd ed., Springer, 1999, DOI: 10.1007/978-3-662-03981-6.
* G. Grimmett, *Probability on Graphs*, Cambridge University Press, 2010,
  DOI: 10.1017/cbo9780511762550.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  DOI: 10.1007/978-3-030-61871-1.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  DOI: 10.1017/9781316672815.

## Tags

first-passage percolation, gossip network, Poisson clock stream, reversed causal path
-/

public section

noncomputable section

open Filter Finset MeasureTheory _root_.ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Reversed Causal Paths and Hitting Time -/

section RevCausalDefs

/-- `HasRevCausalPath G ω S x n u` holds when clock sample `ω` admits an `n`-hop reversed-time
causal walk starting at `u` and ending in `S` whose edge ring times decrease from at most `x`
down to `0`. -/
@[expose]
def HasRevCausalPath {V : Type*} (G : GossipNetwork V) (ω : StreamNetworkSample G.Edge)
    (S : Finset V) (x : ℝ) : ℕ → V → Prop
  | 0, u => u ∈ S ∧ 0 ≤ x
  | n + 1, u =>
    ∃ (u' : V) (h : G.digraph.Adj u u') (k : ℕ),
      let e : G.Edge := ⟨u, u', h⟩
      let τ : ℝ := streamArrival (G.edgeRate e) k (ω e)
      τ ≤ x ∧ HasRevCausalPath G ω S τ n u'

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.HasRevCausalPath`. -/
theorem HasRevCausalPath_def {V : Type*} (G : GossipNetwork V)
    (ω : StreamNetworkSample G.Edge) (S : Finset V) (x : ℝ) :
    HasRevCausalPath G ω S x =
      fun n u ↦ match n with
        | 0 => u ∈ S ∧ 0 ≤ x
        | n + 1 =>
          ∃ (u' : V) (h : G.digraph.Adj u u') (k : ℕ),
            let e : G.Edge := ⟨u, u', h⟩
            let τ : ℝ := streamArrival (G.edgeRate e) k (ω e)
            τ ≤ x ∧ HasRevCausalPath G ω S τ n u' := by
  funext n u; cases n <;> rfl

/-- Zero-step base case of `PaperLib.ProbabilityTheory.HasRevCausalPath`. -/
@[simp]
theorem HasRevCausalPath_zero {V : Type*} (G : GossipNetwork V)
    (ω : StreamNetworkSample G.Edge) (S : Finset V) (x : ℝ) (u : V) :
    HasRevCausalPath G ω S x 0 u ↔ u ∈ S ∧ 0 ≤ x :=
  Iff.rfl

/-- Inductive step of `PaperLib.ProbabilityTheory.HasRevCausalPath`. -/
@[simp]
theorem HasRevCausalPath_succ {V : Type*} (G : GossipNetwork V)
    (ω : StreamNetworkSample G.Edge) (S : Finset V) (x : ℝ) (n : ℕ) (u : V) :
    HasRevCausalPath G ω S x (n + 1) u ↔
      ∃ (u' : V) (h : G.digraph.Adj u u') (k : ℕ),
        let e : G.Edge := ⟨u, u', h⟩
        let τ : ℝ := streamArrival (G.edgeRate e) k (ω e)
        τ ≤ x ∧ HasRevCausalPath G ω S τ n u' :=
  Iff.rfl

/-- Extended first hitting time `revCausalTime G S ω : ℝ≥0∞` of a finite vertex set `S` from
`G.source` along reversed-time causal walks under Poisson clock sample `ω`. -/
@[expose]
def revCausalTime {V : Type*} (G : GossipNetwork V) (S : Finset V)
    (ω : StreamNetworkSample G.Edge) : ℝ≥0∞ :=
  ⨅ (x : ℝ≥0) (_ : ∃ n : ℕ, HasRevCausalPath G ω S (x : ℝ) n G.source), (x : ℝ≥0∞)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.revCausalTime`. -/
theorem revCausalTime_def {V : Type*} (G : GossipNetwork V) (S : Finset V)
    (ω : StreamNetworkSample G.Edge) :
    revCausalTime G S ω =
      ⨅ (x : ℝ≥0) (_ : ∃ n : ℕ, HasRevCausalPath G ω S (x : ℝ) n G.source), (x : ℝ≥0∞) :=
  rfl

/-- When `G.source ∈ S`, `revCausalTime G S ω` vanishes. -/
@[simp]
theorem revCausalTime_of_mem {V : Type*} (G : GossipNetwork V) {S : Finset V}
    (h0 : G.source ∈ S) (ω : StreamNetworkSample G.Edge) :
    revCausalTime G S ω = 0 :=
  le_antisymm ((iInf₂_le (0 : ℝ≥0) ⟨0, ⟨h0, le_rfl⟩⟩).trans_eq ENNReal.coe_zero) zero_le

private lemma not_hasRevCausalPath_empty {V : Type*} (G : GossipNetwork V)
    (ω : StreamNetworkSample G.Edge) :
    ∀ (n : ℕ) (u : V) (x : ℝ), ¬ HasRevCausalPath G ω ∅ x n u
  | 0, u, _, h => absurd h.1 (Finset.notMem_empty u)
  | n + 1, _, _, ⟨u', _, _, _, hprev⟩ => not_hasRevCausalPath_empty G ω n u' _ hprev

/-- The reversed causal hitting time of the empty vertex set is `⊤`. -/
@[simp]
theorem revCausalTime_empty {V : Type*} (G : GossipNetwork V)
    (ω : StreamNetworkSample G.Edge) :
    revCausalTime G ∅ ω = ⊤ :=
  eq_top_iff.mpr <| le_iInf fun x ↦ le_iInf fun ⟨n, hn⟩ ↦
    absurd hn (not_hasRevCausalPath_empty G ω n G.source (x : ℝ))

/-- Strict upper-bound characterization `revCausalTime G S ω < a` in `ℝ≥0∞`. -/
theorem revCausalTime_lt_iff {V : Type*} (G : GossipNetwork V) (S : Finset V)
    (ω : StreamNetworkSample G.Edge) (a : ℝ≥0∞) :
    revCausalTime G S ω < a ↔
      ∃ y : ℝ≥0, (y : ℝ≥0∞) < a ∧ ∃ n : ℕ, HasRevCausalPath G ω S (y : ℝ) n G.source := by
  rw [revCausalTime_def, iInf_lt_iff]
  exact exists_congr fun y ↦ by
    by_cases hy : ∃ n : ℕ, HasRevCausalPath G ω S (y : ℝ) n G.source <;> simp [hy]

/-- Strict upper-bound characterization `revCausalTime G S ω < ENNReal.ofReal x` in `ℝ`. -/
theorem revCausalTime_lt_ofReal_iff {V : Type*} (G : GossipNetwork V) (S : Finset V)
    (ω : StreamNetworkSample G.Edge) (x : ℝ) :
    revCausalTime G S ω < ENNReal.ofReal x ↔
      ∃ y : ℝ, 0 ≤ y ∧ y < x ∧ ∃ n : ℕ, HasRevCausalPath G ω S y n G.source := by
  rw [revCausalTime_lt_iff]
  refine ⟨fun ⟨y, hy_lt, hy_path⟩ ↦ ?_, fun ⟨y, hy0, hyx, hy_path⟩ ↦ ?_⟩
  · have hx_pos : 0 < x := by
      by_contra hx; rw [ENNReal.ofReal_of_nonpos (not_lt.mp hx)] at hy_lt; exact not_lt_zero hy_lt
    rw [← ENNReal.ofReal_coe_nnreal] at hy_lt
    exact ⟨(y : ℝ), y.2, (ENNReal.ofReal_lt_ofReal_iff hx_pos).mp hy_lt, hy_path⟩
  · let y' : ℝ≥0 := ⟨y, hy0⟩
    refine ⟨y', ?_, hy_path⟩
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (hy0.trans_lt hyx)).mpr hyx

private inductive RevSchedule {V : Type*} (G : GossipNetwork V) (S : Finset V) :
    ℕ → V → Type _
  | nil {u : V} (hu : u ∈ S) : RevSchedule G S 0 u
  | cons {n : ℕ} {u u' : V} (h : G.digraph.Adj u u') (k : ℕ)
      (σ : RevSchedule G S n u') : RevSchedule G S (n + 1) u

private def RevSchedule.toList {V : Type*} {G : GossipNetwork V} {S : Finset V} :
    ∀ {n : ℕ} {u : V}, RevSchedule G S n u → List (G.Edge × ℕ)
  | _, _, .nil _ => []
  | _, _, .cons h k σ => (⟨_, _, h⟩, k) :: σ.toList

private lemma revSchedule_toList_inj {V : Type*} (G : GossipNetwork V) (S : Finset V) (u : V) :
    Function.Injective (fun p : Σ n : ℕ, RevSchedule G S n u ↦ p.2.toList) := by
  suffices h : ∀ {n₁ n₂ : ℕ} {u₁ u₂ : V} (σ₁ : RevSchedule G S n₁ u₁)
      (σ₂ : RevSchedule G S n₂ u₂),
      u₁ = u₂ → σ₁.toList = σ₂.toList → n₁ = n₂ ∧ HEq u₁ u₂ ∧ HEq σ₁ σ₂ by
    rintro ⟨n₁, σ₁⟩ ⟨n₂, σ₂⟩ heq; obtain ⟨rfl, _, hσ⟩ := h σ₁ σ₂ rfl heq; exact Sigma.ext rfl hσ
  intro n₁ n₂ u₁ u₂ σ₁
  induction σ₁ generalizing n₂ u₂ with
  | nil _ =>
    intro σ₂ hu heq; cases σ₂ with
    | nil _ => subst hu; exact ⟨rfl, HEq.rfl, HEq.rfl⟩
    | cons _ _ _ => simp [RevSchedule.toList] at heq
  | @cons _ _ _ _ _ σ₁ ih =>
    intro σ₂ _ heq; cases σ₂ with
    | nil _ => simp [RevSchedule.toList] at heq
    | cons _ _ σ₂ =>
      simp only [RevSchedule.toList, List.cons.injEq, Prod.mk.injEq,
        GossipNetwork.Edge.mk.injEq] at heq
      rcases heq with ⟨⟨⟨hu, hu'⟩, hk⟩, htail⟩; subst hu hu' hk
      obtain ⟨rfl, _, hσ⟩ := ih σ₂ rfl htail; cases eq_of_heq hσ; exact ⟨rfl, HEq.rfl, HEq.rfl⟩

private instance instCountableSigmaRevSchedule {V : Type*} [Countable V]
    (G : GossipNetwork V) (S : Finset V) (u : V) :
    Countable (Σ n : ℕ, RevSchedule G S n u) :=
  Function.Injective.countable (revSchedule_toList_inj G S u)

private def RevSchedule.startTime {V : Type*} {G : GossipNetwork V} {S : Finset V} :
    ∀ {n : ℕ} {u : V}, RevSchedule G S n u → StreamNetworkSample G.Edge → ℝ
  | _, _, .nil _, _ => 0
  | _, _, .cons h k _, ω => streamArrival (G.edgeRate ⟨_, _, h⟩) k (ω ⟨_, _, h⟩)

private def RevSchedule.valid {V : Type*} {G : GossipNetwork V} {S : Finset V} :
    ∀ {n : ℕ} {u : V}, RevSchedule G S n u → StreamNetworkSample G.Edge → Prop
  | _, _, .nil _, _ => True
  | _, _, .cons h k σ, ω =>
    σ.startTime ω ≤ streamArrival (G.edgeRate ⟨_, _, h⟩) k (ω ⟨_, _, h⟩) ∧ σ.valid ω

private lemma RevSchedule.startTime_nonneg {V : Type*} {G : GossipNetwork V} {S : Finset V} :
    ∀ {n : ℕ} {u : V} (σ : RevSchedule G S n u) {ω : StreamNetworkSample G.Edge},
      σ.valid ω → 0 ≤ σ.startTime ω
  | _, _, .nil _, _, _ => le_rfl
  | _, _, .cons _ _ σ, _, hv => (σ.startTime_nonneg hv.2).trans hv.1

private lemma hasRevCausalPath_iff_exists_schedule {V : Type*} {G : GossipNetwork V}
    {ω : StreamNetworkSample G.Edge} {S : Finset V} {x : ℝ} {n : ℕ} {u : V} :
    HasRevCausalPath G ω S x n u ↔
      ∃ σ : RevSchedule G S n u, σ.valid ω ∧ σ.startTime ω ≤ x := by
  induction n generalizing u x with
  | zero =>
    exact ⟨fun ⟨hu, hx⟩ ↦ ⟨.nil hu, trivial, hx⟩,
      fun ⟨σ, _, hx⟩ ↦ by cases σ with | nil hu => exact ⟨hu, hx⟩⟩
  | succ _ ih =>
    refine ⟨fun ⟨u', h, k, hτ, hprev⟩ ↦ ?_, fun ⟨σ, hv, hx⟩ ↦ ?_⟩
    · obtain ⟨σ, hv, hs⟩ := ih.mp hprev; exact ⟨.cons h k σ, ⟨hs, hv⟩, hτ⟩
    · cases σ with | cons h k σ => exact ⟨_, h, k, hx, ih.mpr ⟨σ, hv.2, hv.1⟩⟩

private lemma measurable_revSchedule {V : Type*} {G : GossipNetwork V} {S : Finset V} :
    ∀ {n : ℕ} {u : V} (σ : RevSchedule G S n u),
      Measurable (σ.startTime) ∧ MeasurableSet {ω | σ.valid ω}
  | _, _, .nil _ => ⟨measurable_const, MeasurableSet.univ⟩
  | _, _, .cons h k σ => by
    have ih := measurable_revSchedule σ
    have hτ : Measurable (fun ω : StreamNetworkSample G.Edge ↦
        streamArrival (G.edgeRate ⟨_, _, h⟩) k (ω ⟨_, _, h⟩)) :=
      (measurable_streamArrival (G.edgeRate ⟨_, _, h⟩) k).comp (measurable_pi_apply _)
    exact ⟨hτ, (measurableSet_le ih.1 hτ).inter ih.2⟩

/-- When `V` is countable, `revCausalTime G S` is measurable on `StreamNetworkSample G.Edge`. -/
theorem measurable_revCausalTime {V : Type*} [Countable V] (G : GossipNetwork V)
    (S : Finset V) : Measurable (revCausalTime G S) := by
  classical
  have heq : revCausalTime G S = fun ω ↦ ⨅ p : Σ n : ℕ, RevSchedule G S n G.source,
      if p.2.valid ω then ENNReal.ofReal (p.2.startTime ω) else ⊤ := by
    ext ω; rw [revCausalTime_def]
    refine le_antisymm (le_iInf fun ⟨n, σ⟩ ↦ ?_) (le_iInf fun x ↦ le_iInf fun ⟨n, hn⟩ ↦ ?_)
    · by_cases hv : σ.valid ω
      · rw [ite_eq_left hv]
        let x : ℝ≥0 := ⟨σ.startTime ω, σ.startTime_nonneg hv⟩
        exact (iInf₂_le x ⟨n, hasRevCausalPath_iff_exists_schedule.mpr ⟨σ, hv, le_rfl⟩⟩).trans_eq
          (ENNReal.ofReal_coe_nnreal (p := x)).symm
      · rw [ite_eq_right hv]; exact le_top
    · obtain ⟨σ, hv, hs⟩ := hasRevCausalPath_iff_exists_schedule.mp hn
      refine (iInf_le _ ⟨n, σ⟩).trans ?_
      rw [ite_eq_left hv]; exact (ENNReal.ofReal_le_ofReal hs).trans_eq ENNReal.ofReal_coe_nnreal
  rw [heq]
  exact Measurable.iInf fun p ↦
    Measurable.ite (measurable_revSchedule p.2).2 (measurable_revSchedule p.2).1.ennreal_ofReal
      measurable_const

end RevCausalDefs

/-! ### 2. Almost-Sure Pathwise Restart Identity on Clock Streams -/

section StreamPathwiseRestart

private def GoodStreamSample {V : Type*} (G : GossipNetwork V) :
    Set (StreamNetworkSample G.Edge) :=
  {ω | (∀ (e : G.Edge) (k : ℕ), 0 < ω e k) ∧
    (∀ e : G.Edge, Tendsto (fun k ↦ arrival streamNNReal k (ω e)) atTop atTop) ∧
    (∀ (e₁ e₂ : G.Edge), e₁ ≠ e₂ → ∀ k₁ k₂ : ℕ,
      streamArrival (G.edgeRate e₁) k₁ (ω e₁) ≠ streamArrival (G.edgeRate e₂) k₂ (ω e₂))}

private lemma ae_mem_goodStreamSample {V : Type*} [Countable V] (G : GossipNetwork V)
    [IsGossipNetwork G] :
    ∀ᵐ ω ∂(streamNetworkMeasure G.Edge), ω ∈ GoodStreamSample G := by
  have hpos : ∀ᵐ ω ∂(streamNetworkMeasure G.Edge), ∀ (e : G.Edge) (k : ℕ), 0 < ω e k :=
    ae_all_iff.mpr fun e ↦ ae_of_ae_map (measurable_pi_apply e).aemeasurable
      ((hasLaw_eval_streamNetworkMeasure e).map_eq.symm ▸ ae_pos_poissonStreamMeasure)
  have htend : ∀ᵐ ω ∂(streamNetworkMeasure G.Edge),
      ∀ e : G.Edge, Tendsto (fun k ↦ arrival streamNNReal k (ω e)) atTop atTop :=
    ae_all_iff.mpr fun e ↦ ae_of_ae_map (measurable_pi_apply e).aemeasurable
      ((hasLaw_eval_streamNetworkMeasure e).map_eq.symm ▸ ae_tendsto_arrival_streamNNReal)
  have hdist : ∀ᵐ ω ∂(streamNetworkMeasure G.Edge),
      ∀ (e₁ e₂ : G.Edge), e₁ ≠ e₂ → ∀ k₁ k₂ : ℕ,
        streamArrival (G.edgeRate e₁) k₁ (ω e₁) ≠ streamArrival (G.edgeRate e₂) k₂ (ω e₂) := by
    refine ae_all_iff.mpr fun e₁ ↦ ae_all_iff.mpr fun e₂ ↦ ?_
    by_cases hne : e₁ = e₂
    · exact ae_of_all _ fun _ h ↦ absurd hne h
    · refine (ae_all_iff.mpr fun k₁ ↦ ae_all_iff.mpr fun k₂ ↦ ?_).mono fun _ h _ ↦ h
      let f₁ := streamArrival (G.edgeRate e₁) k₁; let f₂ := streamArrival (G.edgeRate e₂) k₂
      let A : Set ((ℕ → ℝ) × (ℕ → ℝ)) := {p | f₁ p.1 = f₂ p.2}
      have hA : MeasurableSet A := measurableSet_eq_fun
        ((measurable_streamArrival (G.edgeRate e₁) k₁).comp measurable_fst)
        ((measurable_streamArrival (G.edgeRate e₂) k₂).comp measurable_snd)
      rw [ae_iff, show {ω : StreamNetworkSample G.Edge | ¬ f₁ (ω e₁) ≠ f₂ (ω e₂)} =
          (fun ω : StreamNetworkSample G.Edge ↦ (ω e₁, ω e₂)) ⁻¹' A from by ext; simp [A],
        ← Measure.map_apply ((measurable_pi_apply e₁).prodMk (measurable_pi_apply e₂)) hA,
        streamNetworkMeasure_def, Measure.infinitePi_map_eval_prod hne, Measure.prod_apply hA]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hA)).mpr
        (ae_of_all _ fun w₁ ↦ ?_)
      dsimp only [Pi.zero_apply]
      rw [show Prod.mk w₁ ⁻¹' A = {w₂ | f₂ w₂ = f₁ w₁} from by ext; simp [A, eq_comm]]
      exact poissonStreamMeasure_streamArrival_eq_zero (G.edgeRate_pos e₂) k₂ (f₁ w₁)
  filter_upwards [hpos, htend, hdist] with ω h1 h2 h3; exact ⟨h1, h2, h3⟩

private lemma streamArrival_pos_of_pos {r : ℝ} (hr : 0 < r) {w : ℕ → ℝ}
    (hpos : ∀ k, 0 < w k) (k : ℕ) : 0 < streamArrival r k w := by
  rw [streamArrival_def, ite_eq_left hr]
  have h1 : 0 < streamPartialSum 1 w := by
    rw [streamPartialSum_succ, streamPartialSum_zero, zero_add, max_eq_left (hpos 0).le]
    exact hpos 0
  exact div_pos (h1.trans_le (monotone_streamPartialSum w (Nat.succ_le_succ (Nat.zero_le k)))) hr

private lemma streamArrival_shiftStream_pos {r t : ℝ} (hr : 0 < r) {w : ℕ → ℝ}
    (hw : Tendsto (fun n ↦ arrival streamNNReal n w) atTop atTop) (j : ℕ) :
    0 < streamArrival r j (shiftStream (Real.toNNReal (r * t)) w) := by
  let rt : ℝ≥0 := Real.toNNReal (r * t)
  have hps := streamPartialSum_shiftStream hw rt j
  have hlt := lt_streamPartialSum_of_streamCount_lt hw rt
    (by omega : streamCount rt w < streamCount rt w + j + 1)
  rw [streamArrival_def, ite_eq_left hr]; exact div_pos (by linarith) hr

private lemma hasRevCausalPath_notMem_imp_nonempty_inBoundary {V : Type*}
    (G : GossipNetwork V) [IsGossipNetwork G] (ω : StreamNetworkSample G.Edge) (S : Finset V) :
    ∀ (n : ℕ) (u : V) (x : ℝ), u ∉ S → HasRevCausalPath G ω S x n u →
      (G.inBoundary S).Nonempty
  | 0, _, _, hu, h => absurd h.1 hu
  | n + 1, u, _, hu, ⟨u', hadj, _, _, hprev⟩ => by
    by_cases hu' : u' ∈ S
    · exact ⟨⟨u, u', hadj⟩, (G.mem_inBoundary_iff _).mpr ⟨hu, hu'⟩⟩
    · exact hasRevCausalPath_notMem_imp_nonempty_inBoundary G ω S n u' _ hu' hprev

private lemma revCausalTime_eq_top_of_inBoundary_empty {V : Type*} (G : GossipNetwork V)
    [IsGossipNetwork G] {S : Finset V} (h0 : G.source ∉ S)
    (hB : G.inBoundary S = ∅) (ω : StreamNetworkSample G.Edge) :
    revCausalTime G S ω = ⊤ := by
  rw [revCausalTime_def, eq_top_iff]
  refine le_iInf fun x ↦ le_iInf fun ⟨n, hn⟩ ↦ ?_
  have hne := hasRevCausalPath_notMem_imp_nonempty_inBoundary G ω S n G.source (x : ℝ) h0 hn
  rw [hB] at hne; exact (Finset.not_nonempty_empty hne).elim

private lemma expMin_le_streamArrival_of_notMem {V : Type*} (G : GossipNetwork V)
    [IsGossipNetwork G] {S : Finset V} (hB : (G.inBoundary S).Nonempty)
    {ω : StreamNetworkSample G.Edge} :
    let _ : Nonempty (G.inBoundary S) := hB.coe_sort
    let W : G.inBoundary S → StreamNetworkSample G.Edge → ℝ :=
      fun e ω ↦ firstArrival G.edgeRate e.1 ω
    ∀ (n : ℕ) (u : V) (x : ℝ), u ∉ S → HasRevCausalPath G ω S x n u → expMin W ω ≤ x := by
  intro _ W n
  induction n with
  | zero => intro _ _ hu h; exact absurd h.1 hu
  | succ _ ih =>
    intro u x hu ⟨u', hadj, k, hτ, hprev⟩
    let e : G.Edge := ⟨u, u', hadj⟩
    by_cases hu' : u' ∈ S
    · have hmin := expMin_le W ω ⟨e, (G.mem_inBoundary_iff e).mpr ⟨hu, hu'⟩⟩
      dsimp only [W] at hmin; rw [firstArrival_apply] at hmin
      exact hmin.trans ((monotone_streamArrival (G.edgeRate e) (ω e) (Nat.zero_le k)).trans hτ)
    · exact (ih u' _ hu' hprev).trans hτ

private lemma revCausalTime_eq_of_source {V : Type*} (G : GossipNetwork V)
    [IsGossipNetwork G] {S : Finset V} (h0 : G.source ∉ S)
    (hB : (G.inBoundary S).Nonempty) {ω : StreamNetworkSample G.Edge}
    (hω : ω ∈ GoodStreamSample G) :
    let _ : Nonempty (G.inBoundary S) := hB.coe_sort
    let W : G.inBoundary S → StreamNetworkSample G.Edge → ℝ :=
      fun e ω ↦ firstArrival G.edgeRate e.1 ω
    (expArgmin W ω).1.src = G.source →
      revCausalTime G S ω = ENNReal.ofReal (expMin W ω) := by
  intro _ W hsrc
  let e₀ := expArgmin W ω; let t₀ := expMin W ω
  have ht₀_eq : t₀ = streamArrival (G.edgeRate e₀.1) 0 (ω e₀.1) :=
    (expMin_eq_apply_expArgmin W ω).trans (firstArrival_apply G.edgeRate e₀.1 ω)
  have ht₀_pos : 0 < t₀ := ht₀_eq ▸ streamArrival_pos_of_pos (G.edgeRate_pos e₀.1) (hω.1 e₀.1) 0
  refine le_antisymm ?_ ?_
  · let x₀ : ℝ≥0 := ⟨t₀, ht₀_pos.le⟩
    have hv₀ : e₀.1.dst ∈ S := ((G.mem_inBoundary_iff e₀.1).mp e₀.2).2
    have hadj : G.digraph.Adj G.source e₀.1.dst := hsrc ▸ e₀.1.adj
    have he_eq : (⟨G.source, e₀.1.dst, hadj⟩ : G.Edge) = e₀.1 :=
      GossipNetwork.Edge.ext hsrc.symm rfl
    refine (iInf₂_le x₀ ⟨1, e₀.1.dst, hadj, 0, ?_, hv₀, ?_⟩).trans_eq
      (ENNReal.ofReal_coe_nnreal (p := x₀)).symm <;>
      · rw [he_eq, ← ht₀_eq]; first | exact le_rfl | exact ht₀_pos.le
  · rw [revCausalTime_def]
    refine le_iInf fun x ↦ le_iInf fun ⟨n, hn⟩ ↦ ?_
    exact (ENNReal.ofReal_le_ofReal
      (expMin_le_streamArrival_of_notMem G hB n G.source (x : ℝ) h0 hn)).trans_eq
      ENNReal.ofReal_coe_nnreal

private abbrev inBoundaryFirstArrival {V : Type*} (G : GossipNetwork V)
    [IsGossipNetwork G] (S : Finset V)
    (e : G.inBoundary S) (ω : StreamNetworkSample G.Edge) : ℝ :=
  firstArrival G.edgeRate e.1 ω

private lemma exists_revCausalPath_shiftNetwork_of_notMem {V : Type*} [DecidableEq V]
    (G : GossipNetwork V) [IsGossipNetwork G] {S : Finset V}
    (hB : (G.inBoundary S).Nonempty) {ω : StreamNetworkSample G.Edge}
    (hω : ω ∈ GoodStreamSample G) :
    let _ : Nonempty (G.inBoundary S) := hB.coe_sort
    let W := inBoundaryFirstArrival G S
    let t₀ := expMin W ω
    let ω' := shiftNetwork G.edgeRate t₀ ω
    ∀ (n : ℕ) (u : V) (x : ℝ), u ∉ S → HasRevCausalPath G ω S x n u →
      t₀ ≤ x ∧ ∃ m : ℕ,
        HasRevCausalPath G ω' (insert (expArgmin W ω).1.src S) (x - t₀) m u := by
  intro _ W t₀ ω'
  let u₀ := (expArgmin W ω).1.src
  let e₀ := expArgmin W ω
  have ht₀_eq : t₀ = streamArrival (G.edgeRate e₀.1) 0 (ω e₀.1) :=
    (expMin_eq_apply_expArgmin W ω).trans (firstArrival_apply G.edgeRate e₀.1 ω)
  have ht₀_nonneg : 0 ≤ t₀ :=
    ht₀_eq ▸ (streamArrival_pos_of_pos (G.edgeRate_pos e₀.1) (hω.1 e₀.1) 0).le
  intro n
  induction n with
  | zero => intro _ _ hu h; exact absurd h.1 hu
  | succ _ ih =>
    intro u x hu ⟨u', hadj, k, hτx, hprev⟩
    let e : G.Edge := ⟨u, u', hadj⟩
    let τ : ℝ := streamArrival (G.edgeRate e) k (ω e)
    have ht₀_le_τ : t₀ ≤ τ := by
      by_cases hu' : u' ∈ S
      · have hmin := expMin_le W ω ⟨e, (G.mem_inBoundary_iff e).mpr ⟨hu, hu'⟩⟩
        dsimp only [W, inBoundaryFirstArrival] at hmin; rw [firstArrival_apply] at hmin
        exact hmin.trans (monotone_streamArrival (G.edgeRate e) (ω e) (Nat.zero_le k))
      · exact (ih u' τ hu' hprev).1
    have ht₀_le_x : t₀ ≤ x := ht₀_le_τ.trans hτx
    refine ⟨ht₀_le_x, ?_⟩
    rcases eq_or_lt_of_le ht₀_le_τ with h_eq | h_lt
    · have he_eq : e = e₀.1 := by
        by_contra hne; exact hω.2.2 e e₀.1 hne k 0 (h_eq.symm.trans ht₀_eq)
      have hu_eq : u = u₀ := congrArg (fun z : G.Edge ↦ z.src) he_eq
      exact ⟨0, hu_eq ▸ Finset.mem_insert_self u₀ S, sub_nonneg.mpr ht₀_le_x⟩
    · obtain ⟨j, hj⟩ := (mem_range_streamArrival_shiftNetwork_iff (hω.1 e) (hω.2.1 e)
        (G.edgeRate_pos e) ht₀_nonneg h_lt).mpr ⟨k, rfl⟩
      have hj' : streamArrival (G.edgeRate e) j (ω' e) = τ - t₀ := by
        dsimp only [ω']; rw [shiftNetwork_apply]; exact hj
      by_cases hu' : u' ∈ S
      · refine ⟨1, u', hadj, j, hj'.le.trans (sub_le_sub_right hτx t₀), ?_⟩
        rw [HasRevCausalPath_zero]
        change u' ∈ insert u₀ S ∧ 0 ≤ streamArrival (G.edgeRate e) j (ω' e)
        rw [hj']; exact ⟨Finset.mem_insert_of_mem hu', sub_nonneg.mpr h_lt.le⟩
      · obtain ⟨m', hm'⟩ := (ih u' τ hu' hprev).2
        refine ⟨m' + 1, u', hadj, j, hj'.le.trans (sub_le_sub_right hτx t₀), ?_⟩
        change HasRevCausalPath G ω' (insert u₀ S) (streamArrival (G.edgeRate e) j (ω' e)) m' u'
        rw [hj']; exact hm'

private lemma exists_revCausalPath_of_shiftNetwork {V : Type*} [DecidableEq V]
    (G : GossipNetwork V) [IsGossipNetwork G] {S : Finset V}
    (hB : (G.inBoundary S).Nonempty) {ω : StreamNetworkSample G.Edge}
    (hω : ω ∈ GoodStreamSample G) :
    let _ : Nonempty (G.inBoundary S) := hB.coe_sort
    let W := inBoundaryFirstArrival G S
    let t₀ := expMin W ω
    let ω' := shiftNetwork G.edgeRate t₀ ω
    ∀ (m : ℕ) (u : V) (y : ℝ),
      HasRevCausalPath G ω' (insert (expArgmin W ω).1.src S) y m u →
      ∃ n : ℕ, HasRevCausalPath G ω S (t₀ + y) n u := by
  intro _ W t₀ ω'
  let e₀ := expArgmin W ω
  have ht₀_eq : t₀ = streamArrival (G.edgeRate e₀.1) 0 (ω e₀.1) :=
    (expMin_eq_apply_expArgmin W ω).trans (firstArrival_apply G.edgeRate e₀.1 ω)
  have ht₀_nonneg : 0 ≤ t₀ :=
    ht₀_eq ▸ (streamArrival_pos_of_pos (G.edgeRate_pos e₀.1) (hω.1 e₀.1) 0).le
  intro m
  induction m with
  | zero =>
    intro u y h; rw [HasRevCausalPath_zero, Finset.mem_insert] at h
    rcases h with ⟨rfl | huS, hy0⟩
    · have hv₀ : e₀.1.dst ∈ S := ((G.mem_inBoundary_iff e₀.1).mp e₀.2).2
      refine ⟨1, e₀.1.dst, e₀.1.adj, 0, ?_, hv₀, ?_⟩
      · change streamArrival (G.edgeRate e₀.1) 0 (ω e₀.1) ≤ t₀ + y
        rw [← ht₀_eq]; exact le_add_of_nonneg_right hy0
      · change 0 ≤ streamArrival (G.edgeRate e₀.1) 0 (ω e₀.1)
        rw [← ht₀_eq]; exact ht₀_nonneg
    · exact ⟨0, huS, add_nonneg ht₀_nonneg hy0⟩
  | succ _ ih =>
    intro u y ⟨u', hadj, j, hτ'y, hprev⟩
    let e : G.Edge := ⟨u, u', hadj⟩
    let τ' : ℝ := streamArrival (G.edgeRate e) j (ω' e)
    have hτ'_pos : 0 < τ' := by
      dsimp only [τ', ω']; rw [shiftNetwork_apply]
      exact streamArrival_shiftStream_pos (G.edgeRate_pos e) (hω.2.1 e) j
    obtain ⟨k, hk⟩ := (mem_range_streamArrival_shiftNetwork_iff (hω.1 e) (hω.2.1 e)
      (G.edgeRate_pos e) ht₀_nonneg (lt_add_of_pos_right t₀ hτ'_pos)).mp ⟨j, by
        dsimp only [τ', ω']; rw [shiftNetwork_apply, add_sub_cancel_left]⟩
    obtain ⟨n', hn'⟩ := ih u' τ' hprev
    refine ⟨n' + 1, u', hadj, k, ?_, ?_⟩
    · change streamArrival (G.edgeRate e) k (ω e) ≤ t₀ + y; rw [hk]; exact add_le_add_right hτ'y t₀
    · change HasRevCausalPath G ω S (streamArrival (G.edgeRate e) k (ω e)) _ u'; rw [hk]; exact hn'

private lemma revCausalTime_eq_of_ne_source {V : Type*} [DecidableEq V] (G : GossipNetwork V)
    [IsGossipNetwork G] {S : Finset V} (h0 : G.source ∉ S)
    (hB : (G.inBoundary S).Nonempty) {ω : StreamNetworkSample G.Edge}
    (hω : ω ∈ GoodStreamSample G) :
    let _ : Nonempty (G.inBoundary S) := hB.coe_sort
    let W := inBoundaryFirstArrival G S
    let t₀ := expMin W ω
    let ω' := shiftNetwork G.edgeRate t₀ ω
    revCausalTime G S ω =
      ENNReal.ofReal t₀ + revCausalTime G (insert (expArgmin W ω).1.src S) ω' := by
  intro _ W t₀ ω'
  let u₀ := (expArgmin W ω).1.src
  have ht₀_eq : t₀ = streamArrival (G.edgeRate (expArgmin W ω).1) 0 (ω (expArgmin W ω).1) :=
    (expMin_eq_apply_expArgmin W ω).trans (firstArrival_apply G.edgeRate (expArgmin W ω).1 ω)
  have ht₀_nonneg : 0 ≤ t₀ := ht₀_eq ▸ (streamArrival_pos_of_pos (G.edgeRate_pos _) (hω.1 _) 0).le
  let t₀_nn : ℝ≥0 := ⟨t₀, ht₀_nonneg⟩
  have ht₀_coe : ENNReal.ofReal t₀ = (t₀_nn : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal (p := t₀_nn)
  rw [ht₀_coe]
  refine le_antisymm ?_ ?_
  · by_cases hex : ∃ (y : ℝ≥0) (m : ℕ), HasRevCausalPath G ω' (insert u₀ S) (y : ℝ) m G.source
    · let _ : Nonempty {y : ℝ≥0 // ∃ m : ℕ,
          HasRevCausalPath G ω' (insert u₀ S) (y : ℝ) m G.source} := ⟨⟨hex.choose, hex.choose_spec⟩⟩
      conv_rhs => rw [revCausalTime_def, iInf_subtype', ENNReal.add_iInf]
      refine le_iInf fun ⟨y, m, hm⟩ ↦ ?_
      obtain ⟨n, hn⟩ := exists_revCausalPath_of_shiftNetwork G hB hω m G.source (y : ℝ) hm
      exact (iInf₂_le (t₀_nn + y) ⟨n, hn⟩).trans_eq (ENNReal.coe_add t₀_nn y)
    · have htop : revCausalTime G (insert u₀ S) ω' = ⊤ :=
        eq_top_iff.mpr <| le_iInf fun y ↦ le_iInf fun hy ↦ absurd ⟨y, hy⟩ hex
      rw [htop, add_top]; exact le_top
  · rw [revCausalTime_def]
    refine le_iInf fun x ↦ le_iInf fun ⟨n, hn⟩ ↦ ?_
    obtain ⟨htx, m, hm⟩ :=
      exists_revCausalPath_shiftNetwork_of_notMem G hB hω n G.source (x : ℝ) h0 hn
    let y : ℝ≥0 := ⟨(x : ℝ) - t₀, sub_nonneg.mpr htx⟩
    have hx_eq : x = t₀_nn + y := Subtype.ext (add_sub_cancel t₀ (x : ℝ)).symm
    calc
      (t₀_nn : ℝ≥0∞) + revCausalTime G (insert u₀ S) ω'
          ≤ (t₀_nn : ℝ≥0∞) + (y : ℝ≥0∞) := by gcongr; exact iInf₂_le y ⟨m, hm⟩
      _ = ((t₀_nn + y : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_add t₀_nn y).symm
      _ = (x : ℝ≥0∞) := by rw [← hx_eq]

end StreamPathwiseRestart

/-! ### 3. Finite-Network Distributional Equality -/

section FintypeDistributionalLaw

private def spliceBoundaryWeights {V : Type*} [DecidableEq V] (G : GossipNetwork V)
    [IsGossipNetwork G] (S : Finset V) (z : G.inBoundary S → ℝ)
    (y : {e : G.Edge // e ∉ G.inBoundary S} → ℝ) : FPPSample G :=
  fun e ↦ if h : e ∈ G.inBoundary S then z ⟨e, h⟩ else y ⟨e, h⟩

private lemma measurable_spliceBoundaryWeights {V : Type*} [DecidableEq V]
    (G : GossipNetwork V) [IsGossipNetwork G] (S : Finset V) :
    Measurable (fun p : (G.inBoundary S → ℝ) × ({e : G.Edge // e ∉ G.inBoundary S} → ℝ) ↦
      spliceBoundaryWeights G S p.1 p.2) := by
  refine measurable_pi_iff.mpr fun e ↦ ?_
  dsimp only [spliceBoundaryWeights]
  by_cases h : e ∈ G.inBoundary S
  · rw [show (fun p : (G.inBoundary S → ℝ) × ({e : G.Edge // e ∉ G.inBoundary S} → ℝ) ↦
        if h' : e ∈ G.inBoundary S then p.1 ⟨e, h'⟩ else p.2 ⟨e, h'⟩) =
        fun p ↦ p.1 ⟨e, h⟩ from funext fun _ ↦ dite_eq_left h]
    exact (measurable_pi_apply (⟨e, h⟩ : G.inBoundary S)).comp measurable_fst
  · rw [show (fun p : (G.inBoundary S → ℝ) × ({e : G.Edge // e ∉ G.inBoundary S} → ℝ) ↦
        if h' : e ∈ G.inBoundary S then p.1 ⟨e, h'⟩ else p.2 ⟨e, h'⟩) =
        fun p ↦ p.2 ⟨e, h⟩ from funext fun _ ↦ dite_eq_right h]
    exact (measurable_pi_apply (⟨e, h⟩ : {e : G.Edge // e ∉ G.inBoundary S})).comp measurable_snd

private lemma prod_subtype_eq_prod_filter {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] (f : {a : α // P a} → ℝ≥0∞) (g : α → ℝ≥0∞)
    (hfg : ∀ a (ha : P a), f ⟨a, ha⟩ = g a) :
    (∏ j ∈ s.subtype P, f j) = ∏ a ∈ s.filter P, g a :=
  Finset.prod_bij (fun j _ ↦ j.1)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hj, j.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩,
      Finset.mem_subtype.mpr (Finset.mem_filter.mp ha).1, rfl⟩)
    (fun j _ ↦ hfg j.1 j.2)

private lemma map_spliceBoundaryWeights_eq_map_update {V : Type*} [DecidableEq V]
    (G : GossipNetwork V) [IsGossipNetwork G] (S : Finset V) (e₀ : G.inBoundary S) :
    let r : G.inBoundary S → ℝ := fun e ↦ G.edgeRate e.1
    let Z : FPPSample G → ({e : G.Edge // e ∉ G.inBoundary S} → ℝ) := fun w e ↦ w e.1
    ((competingExpResidualLaw r e₀).prod ((fppMeasure G).map Z)).map
        (fun p ↦ spliceBoundaryWeights G S p.1 p.2) =
      (fppMeasure G).map (fun w ↦ Function.update w e₀.1 (0 : ℝ)) := by
  intro r Z
  have hr : ∀ e : G.inBoundary S, 0 < r e := fun e ↦ G.edgeRate_pos e.1
  have hprob_fpp : ∀ e : G.Edge, IsProbabilityMeasure (expMeasure (G.edgeRate e)) := fun e ↦
    isProbabilityMeasure_expMeasure (G.edgeRate_pos e)
  let _ : IsProbabilityMeasure (competingExpResidualLaw r e₀) :=
    isProbabilityMeasure_competingExpResidualLaw hr e₀
  have hZ : Measurable Z := measurable_pi_iff.mpr fun e ↦ measurable_pi_apply e.1
  let _ : IsProbabilityMeasure ((fppMeasure G).map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  let ν : G.Edge → Measure ℝ :=
    fun e ↦ if e = e₀.1 then Measure.dirac 0 else expMeasure (G.edgeRate e)
  have hprob_ν : ∀ e : G.Edge, IsProbabilityMeasure (ν e) := fun e ↦ by
    dsimp only [ν]; split_ifs
    · infer_instance
    · exact hprob_fpp e
  have h_upd : (fppMeasure G).map (fun w ↦ Function.update w e₀.1 (0 : ℝ)) =
      Measure.infinitePi ν := by
    let g : G.Edge → ℝ → ℝ := fun e ↦ if e = e₀.1 then (fun _ ↦ 0) else id
    have hg : ∀ e : G.Edge, Measurable (g e) := fun e ↦ by
      dsimp only [g]; split_ifs
      · exact measurable_const
      · exact measurable_id
    have hfun : (fun w : FPPSample G ↦ Function.update w e₀.1 (0 : ℝ)) =
        fun w e ↦ g e (w e) := by
      ext w e; dsimp only [g]
      by_cases he : e = e₀.1
      · subst he; simp
      · rw [Function.update_of_ne he, ite_eq_right he, id_eq]
    rw [hfun, fppMeasure_def, Measure.infinitePi_map_pi _ hg]
    congr 1; funext e; dsimp only [g, ν]
    by_cases he : e = e₀.1
    · rw [ite_eq_left he, ite_eq_left he, Measure.map_const, measure_univ, one_smul]
    · rw [ite_eq_right he, ite_eq_right he, Measure.map_id]
  rw [h_upd]
  refine Measure.eq_infinitePi ν fun s t ht ↦ ?_
  have hpre : (fun p : (G.inBoundary S → ℝ) × ({e : G.Edge // e ∉ G.inBoundary S} → ℝ) ↦
        spliceBoundaryWeights G S p.1 p.2) ⁻¹' (Set.pi s t) =
      (Set.pi (s.subtype (· ∈ G.inBoundary S)) (fun j : G.inBoundary S ↦ t j.1)) ×ˢ
        (Set.pi (s.subtype (· ∉ G.inBoundary S))
          (fun j : {e : G.Edge // e ∉ G.inBoundary S} ↦ t j.1)) := by
    ext ⟨z, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod,
      Finset.mem_subtype, spliceBoundaryWeights]
    refine ⟨fun h ↦ ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩, fun ⟨hz, hy⟩ e he ↦ ?_⟩
    · have h1 := h j.1 hj; rwa [dite_eq_left j.2] at h1
    · have h1 := h j.1 hj; rwa [dite_eq_right j.2] at h1
    · by_cases hmem : e ∈ G.inBoundary S
      · rw [dite_eq_left hmem]; exact hz ⟨e, hmem⟩ he
      · rw [dite_eq_right hmem]; exact hy ⟨e, hmem⟩ he
  rw [Measure.map_apply (measurable_spliceBoundaryWeights G S)
      (MeasurableSet.pi s.countable_toSet fun e _ ↦ ht e), hpre, Measure.prod_prod]
  let μ₁ : G.inBoundary S → Measure ℝ :=
    fun j ↦ if j = e₀ then Measure.dirac 0 else expMeasure (r j)
  have hprob_μ₁ : ∀ j : G.inBoundary S, IsProbabilityMeasure (μ₁ j) := fun j ↦ by
    dsimp only [μ₁]; split_ifs
    · infer_instance
    · exact hprob_fpp j.1
  have hres_eq : competingExpResidualLaw r e₀ = Measure.infinitePi μ₁ := by
    let _ : ∀ j, IsProbabilityMeasure (μ₁ j) := hprob_μ₁
    have hσ₁ : ∀ j, SigmaFinite (μ₁ j) := fun j ↦ inferInstance
    rw [competingExpResidualLaw_def, Measure.infinitePi_eq_pi]
    refine (@Measure.pi_eq _ _ _ _ μ₁ hσ₁ _ fun u _ ↦ ?_).symm
    dsimp only
    let _ : ∀ j : G.inBoundary S,
        IsProbabilityMeasure (@ite _ (j = e₀) (Classical.decEq _ j e₀)
          (Measure.dirac 0) (expMeasure (r j))) := fun j ↦ by
      split_ifs
      · infer_instance
      · exact hprob_fpp j.1
    rw [Measure.pi_pi _ u]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [μ₁]; split_ifs <;> rfl
  have hext_eq : (fppMeasure G).map Z =
      Measure.infinitePi
        (fun j : {e : G.Edge // e ∉ G.inBoundary S} ↦ expMeasure (G.edgeRate j.1)) := by
    rw [fppMeasure_def]; exact Measure.map_infinitePi_infinitePi_of_inj Subtype.val_injective
  rw [hres_eq, hext_eq, Measure.infinitePi_pi _ (fun j _ ↦ ht j.1),
    Measure.infinitePi_pi _ (fun j _ ↦ ht j.1),
    prod_subtype_eq_prod_filter s (· ∈ G.inBoundary S) (fun j ↦ μ₁ j (t j.1)) (fun e ↦ ν e (t e))
      (fun a ha ↦ by
        dsimp only [μ₁, ν]; split_ifs with h1 h2 h2
        · rfl
        · exact absurd (congrArg Subtype.val h1) h2
        · exact absurd (Subtype.ext h2) h1
        · rfl),
    prod_subtype_eq_prod_filter s (· ∉ G.inBoundary S)
      (fun j ↦ expMeasure (G.edgeRate j.1) (t j.1)) (fun e ↦ ν e (t e))
      (fun a ha ↦ by
        have ha' : a ≠ e₀.1 := fun h ↦ ha (h ▸ e₀.2)
        dsimp only [ν]; rw [ite_eq_right ha']),
    Finset.prod_filter_mul_prod_filter_not]

private lemma biInf_finset_eq_min_erase {α : Type*} [DecidableEq α] (s : Finset α) {a : α}
    (ha : a ∈ s) (f : α → ℝ≥0∞) :
    (⨅ x ∈ s, f x) = min (f a) (⨅ x ∈ s.erase a, f x) := by
  refine le_antisymm (le_min (iInf₂_le a ha) (le_iInf₂ fun x hx ↦
    iInf₂_le x (Finset.mem_of_mem_erase hx))) (le_iInf₂ fun x hx ↦ ?_)
  rcases eq_or_ne x a with rfl | hxa
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (iInf₂_le x (Finset.mem_erase.mpr ⟨hxa, hx⟩))

private lemma lintegral_eq_sum_expArgmin {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] (P : Measure Ω) {W : ι → Ω → ℝ} (hW : ∀ i, Measurable (W i))
    (f : Ω → ℝ≥0∞) :
    ∫⁻ ω, f ω ∂P = ∑ i : ι, ∫⁻ ω in {ω | expArgmin W ω = i}, f ω ∂P := by
  let _ : MeasurableSpace ι := ⊤
  have hdisj : Pairwise (Function.onFun Disjoint fun i : ι ↦ {ω | expArgmin W ω = i}) :=
    fun i j hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hij (h1.symm.trans h2)
  have hmeas : ∀ i : ι, MeasurableSet {ω | expArgmin W ω = i} := fun i ↦
    (measurableSet_singleton i).preimage (measurable_expArgmin hW)
  have hunion : (⋃ i : ι, {ω | expArgmin W ω = i}) = Set.univ := by ext ω; simp
  rw [← setLIntegral_univ, ← hunion, lintegral_iUnion hmeas hdisj, tsum_fintype]

private lemma map_apply_eq_lintegral_indicator {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f : α → ℝ≥0∞} (hf : Measurable f) {A : Set ℝ≥0∞} (hA : MeasurableSet A) :
    (μ.map f) A = ∫⁻ x, A.indicator (1 : ℝ≥0∞ → ℝ≥0∞) (f x) ∂μ := by
  rw [Measure.map_apply hf hA, ← setLIntegral_one (f ⁻¹' A), ← lintegral_indicator (hf hA)]
  refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : f x ∈ A <;> simp [Set.indicator, hx]

private lemma lintegral_map_add_prod {Ω : Type*} [MeasurableSpace Ω] (μ : Measure ℝ)
    (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → ℝ≥0∞} (hf : Measurable f)
    {A : Set ℝ≥0∞} (hA : MeasurableSet A) :
    ((μ.prod P).map (fun p : ℝ × Ω ↦ ENNReal.ofReal p.1 + f p.2)) A =
      ∫⁻ x, ∫⁻ t, A.indicator 1 (ENNReal.ofReal x + t) ∂(P.map f) ∂μ := by
  let φ : ℝ≥0∞ → ℝ≥0∞ := A.indicator 1
  have hφ : Measurable φ := measurable_const.indicator hA
  have hg : Measurable (fun p : ℝ × Ω ↦ ENNReal.ofReal p.1 + f p.2) :=
    measurable_fst.ennreal_ofReal.add (hf.comp measurable_snd)
  rw [map_apply_eq_lintegral_indicator _ hg hA]
  refine (lintegral_prod (fun p : ℝ × Ω ↦ φ (ENNReal.ofReal p.1 + f p.2))
    (hφ.comp hg).aemeasurable).trans (lintegral_congr_ae (ae_of_all _ fun x ↦ ?_))
  exact (lintegral_map (hφ.comp (measurable_id.const_add (ENNReal.ofReal x))) hf).symm

private lemma measure_map_revCausalTime_eq_sum {V : Type*} [Countable V] [DecidableEq V]
    (G : GossipNetwork V) [IsGossipNetwork G] {S : Finset V}
    (h0 : G.source ∉ S) (hB : (G.inBoundary S).Nonempty)
    {A : Set ℝ≥0∞} (hA : MeasurableSet A) :
    ((streamNetworkMeasure G.Edge).map (revCausalTime G S)) A =
      ∑ e₀ : G.inBoundary S,
        (ENNReal.ofReal (G.edgeRate e₀.1) / ENNReal.ofReal (G.totalBoundaryRate S)) *
          if e₀.1.src = G.source then
            ∫⁻ x, A.indicator 1 (ENNReal.ofReal x) ∂(expMeasure (G.totalBoundaryRate S))
          else
            ∫⁻ x, ∫⁻ t, A.indicator 1 (ENNReal.ofReal x + t)
              ∂((streamNetworkMeasure G.Edge).map (revCausalTime G (insert e₀.1.src S)))
              ∂(expMeasure (G.totalBoundaryRate S)) := by
  let _ : Nonempty (G.inBoundary S) := hB.coe_sort
  let _ : MeasurableSpace (G.inBoundary S) := ⊤
  let P := streamNetworkMeasure G.Edge
  let W : G.inBoundary S → StreamNetworkSample G.Edge → ℝ :=
    fun e ω ↦ firstArrival G.edgeRate e.1 ω
  let R := G.totalBoundaryRate S
  have hr : ∀ e : G.inBoundary S, 0 < G.edgeRate e.1 := fun e ↦ G.edgeRate_pos e.1
  let _ : IsProbabilityMeasure (expMeasure R) :=
    isProbabilityMeasure_expMeasure (G.totalBoundaryRate_pos_of_nonempty_inBoundary hB)
  have hW_meas : ∀ e : G.inBoundary S, Measurable (W e) :=
    fun e ↦ measurable_firstArrival G.edgeRate e.1
  have hW_law : ∀ e : G.inBoundary S, HasLaw (W e) (expMeasure (G.edgeRate e.1)) P :=
    fun e ↦ hasLaw_firstArrival (G.edgeRate_pos e.1)
  have hW_ind : iIndepFun W P := by
    have hpre : iIndepFun (fun (e : G.inBoundary S) (ω : StreamNetworkSample G.Edge) ↦ ω e.1) P :=
      (iIndepFun_eval_streamNetworkMeasure G.Edge).precomp Subtype.val_injective
    have hWeq : W = fun e ω ↦ streamArrival (G.edgeRate e.1) 0 (ω e.1) :=
      funext fun e ↦ funext fun ω ↦ firstArrival_apply G.edgeRate e.1 ω
    rw [hWeq]
    exact hpre.comp (fun e ↦ streamArrival (G.edgeRate e.1) 0)
      (fun e ↦ measurable_streamArrival (G.edgeRate e.1) 0)
  rw [map_apply_eq_lintegral_indicator P (measurable_revCausalTime G S) hA,
    lintegral_eq_sum_expArgmin P hW_meas]
  refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
  let E₀ := {ω | expArgmin W ω = e₀}
  have hE₀_meas : MeasurableSet E₀ :=
    (measurableSet_singleton e₀).preimage (measurable_expArgmin hW_meas)
  have hP_E₀ : P E₀ = ENNReal.ofReal (G.edgeRate e₀.1) / ENNReal.ofReal R := by
    rw [measure_expArgmin_eq hr hW_ind hW_law e₀,
      Finset.sum_coe_sort (G.inBoundary S) G.edgeRate, ← G.totalBoundaryRate_def]
  have hE₀_pos : P E₀ ≠ 0 := by
    rw [hP_E₀]; exact ENNReal.div_ne_zero.mpr ⟨(ENNReal.ofReal_pos.mpr (hr e₀)).ne',
      ENNReal.ofReal_ne_top⟩
  have hE₀_top : P E₀ ≠ ⊤ := measure_ne_top P E₀
  have hcond_eq : (∫⁻ ω in E₀, A.indicator (1 : ℝ≥0∞ → ℝ≥0∞) (revCausalTime G S ω) ∂P) =
      P E₀ * ((P[|E₀]).map (revCausalTime G S)) A := by
    rw [map_apply_eq_lintegral_indicator (P[|E₀]) (measurable_revCausalTime G S) hA,
      _root_.ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hE₀_pos hE₀_top, one_mul]
  rw [hcond_eq, hP_E₀]; congr 1
  have hae_good : ∀ᵐ ω ∂(P[|E₀]), ω ∈ GoodStreamSample G := by
    rw [ae_iff, _root_.ProbabilityTheory.cond, smul_apply, smul_eq_mul]
    have hle : (P.restrict E₀) {ω | ω ∉ GoodStreamSample G} ≤ P {ω | ω ∉ GoodStreamSample G} :=
      Measure.restrict_le_self _
    rw [le_zero_iff.mp (hle.trans_eq (ae_iff.mp (ae_mem_goodStreamSample G))), mul_zero]
  have hae_mem : ∀ᵐ ω ∂(P[|E₀]), ω ∈ E₀ := by
    rw [ae_iff, _root_.ProbabilityTheory.cond, smul_apply, smul_eq_mul]
    change (P E₀)⁻¹ * (P.restrict E₀) E₀ᶜ = 0
    rw [Measure.restrict_apply hE₀_meas.compl, Set.compl_inter_self, measure_empty, mul_zero]
  let Φ : StreamNetworkSample G.Edge → ℝ × StreamNetworkSample G.Edge :=
    fun ω ↦ (expMin W ω, shiftNetwork G.edgeRate (expMin W ω) ω)
  have hΦ_meas : Measurable Φ :=
    (measurable_expMin hW_meas).prodMk
      ((measurable_shiftNetwork G.edgeRate).comp ((measurable_expMin hW_meas).prodMk measurable_id))
  have hΦ_law : HasLaw Φ ((expMeasure R).prod P) (P[|E₀]) := by
    have hraw := hasLaw_cond_firstArrival_prod_shiftNetwork G.edgeRate (G.inBoundary S) hB
      (fun e _ ↦ G.edgeRate_pos e) e₀
    have hR_eq : ∑ e ∈ G.inBoundary S, G.edgeRate e = R := (G.totalBoundaryRate_def S).symm
    rwa [hR_eq] at hraw
  by_cases he₀ : e₀.1.src = G.source
  · rw [ite_eq_left he₀]
    have hcongr : revCausalTime G S =ᵐ[P[|E₀]] fun ω ↦ ENNReal.ofReal (Φ ω).1 := by
      filter_upwards [hae_good, hae_mem] with ω hgood hmem
      exact revCausalTime_eq_of_source G h0 hB hgood
        ((congrArg (fun z : G.inBoundary S ↦ z.1.src) hmem).trans he₀)
    rw [Measure.map_congr hcongr]
    change ((P[|E₀]).map (ENNReal.ofReal ∘ Prod.fst ∘ Φ)) A = _
    rw [← Measure.map_map ENNReal.measurable_ofReal (measurable_fst.comp hΦ_meas),
      ← Measure.map_map measurable_fst hΦ_meas, hΦ_law.map_eq, Measure.map_fst_prod,
      measure_univ, one_smul, map_apply_eq_lintegral_indicator _ ENNReal.measurable_ofReal hA]
  · rw [ite_eq_right he₀]
    let T' := insert e₀.1.src S
    have hcongr : revCausalTime G S =ᵐ[P[|E₀]]
        fun ω ↦ ENNReal.ofReal (Φ ω).1 + revCausalTime G T' (Φ ω).2 := by
      filter_upwards [hae_good, hae_mem] with ω hgood hmem
      have h1 := revCausalTime_eq_of_ne_source G h0 hB hgood
      dsimp only at h1; have hmem' : expArgmin W ω = e₀ := hmem; rw [hmem'] at h1; exact h1
    let g : ℝ × StreamNetworkSample G.Edge → ℝ≥0∞ :=
      fun p ↦ ENNReal.ofReal p.1 + revCausalTime G T' p.2
    have hg_meas : Measurable g :=
      measurable_fst.ennreal_ofReal.add ((measurable_revCausalTime G T').comp measurable_snd)
    rw [Measure.map_congr hcongr]
    change ((P[|E₀]).map (g ∘ Φ)) A = _
    rw [← Measure.map_map hg_meas hΦ_meas, hΦ_law.map_eq]
    exact lintegral_map_add_prod (expMeasure R) P (measurable_revCausalTime G T') hA

private lemma efppTime_eq_add_splice {V : Type*} [DecidableEq V] (G : GossipNetwork V)
    [IsGossipNetwork G] {S : Finset V} [Nonempty (G.inBoundary S)] (h0 : G.source ∉ S)
    (e₀ : G.inBoundary S) (he₀ : e₀.1.src ≠ G.source) (w : FPPSample G)
    (hpos : ∀ e : G.inBoundary S, 0 < boundaryClock G S e w)
    (hw : expArgmin (boundaryClock G S) w = e₀) :
    let W := boundaryClock G S
    efppTime G S w = ENNReal.ofReal (expMin W w) +
      efppTime G (insert e₀.1.src S)
        (spliceBoundaryWeights G S (fun j ↦ W j w - expMin W w) (fun e ↦ w e.1)) := by
  intro W
  let x := expMin W w
  let z : G.inBoundary S → ℝ := fun j ↦ W j w - x
  let w' := spliceBoundaryWeights G S z (fun e ↦ w e.1)
  have hx_nonneg : 0 ≤ x := ((lt_expMin_iff W w 0).mpr hpos).le
  have hz_nonneg : ∀ j : G.inBoundary S, 0 ≤ z j := fun j ↦ sub_nonneg.mpr (expMin_le W w j)
  have hze₀ : z e₀ = 0 := by
    dsimp only [z, x]; rw [expMin_eq_apply_expArgmin W w, hw, sub_self]
  have hout_eq : ∀ u : V, efppOutsideTime G S u w = efppOutsideTime G S u w' := fun u ↦
    efppOutsideTime_eq_of_eq_on_compl G S u fun e he ↦ by
      change w e = if h : e ∈ G.inBoundary S then z ⟨e, h⟩ else w e
      rw [dite_eq_right he]
  rw [efppTime_eq_iInf_inBoundary G h0 w, efppTime_insert_eq_min G h0 w' e₀.2 he₀]
  have hterm : ∀ e : G.Edge, (he : e ∈ G.inBoundary S) →
      ENNReal.ofReal (w e) + efppOutsideTime G S e.src w =
        ENNReal.ofReal x + (ENNReal.ofReal (w' e) + efppOutsideTime G S e.src w') := by
    intro e he
    have hw_add : w e = x + z ⟨e, he⟩ := by
      dsimp only [z, W]; rw [boundaryClock_apply, add_sub_cancel]
    have hw'_eq : w' e = z ⟨e, he⟩ := dite_eq_left he
    rw [hw_add, ENNReal.ofReal_add hx_nonneg (hz_nonneg ⟨e, he⟩), hw'_eq, hout_eq e.src, add_assoc]
  have h2 : (⨅ e ∈ G.inBoundary S,
        (ENNReal.ofReal (w' e) + efppOutsideTime G S e.src w')) =
      ⨅ e : G.inBoundary S,
        (ENNReal.ofReal (w' e.1) + efppOutsideTime G S e.1.src w') :=
    iInf_subtype'
  rw [iInf_congr fun e ↦ iInf_congr fun he ↦ hterm e he, iInf_subtype', ← ENNReal.add_iInf,
    ← h2, biInf_finset_eq_min_erase (G.inBoundary S) e₀.2]
  have hw'e₀ : w' e₀.1 = 0 := by
    dsimp only [w', spliceBoundaryWeights]; rw [dite_eq_left e₀.2, hze₀]
  rw [hw'e₀, ENNReal.ofReal_zero, zero_add]

private lemma measure_map_efppTime_eq_sum {V : Type*} [Countable V] [DecidableEq V]
    (G : GossipNetwork V) [IsGossipNetwork G] {S : Finset V}
    (h0 : G.source ∉ S) (hB : (G.inBoundary S).Nonempty)
    {A : Set ℝ≥0∞} (hA : MeasurableSet A) :
    ((fppMeasure G).map (efppTime G S)) A =
      ∑ e₀ : G.inBoundary S,
        (ENNReal.ofReal (G.edgeRate e₀.1) / ENNReal.ofReal (G.totalBoundaryRate S)) *
          if e₀.1.src = G.source then
            ∫⁻ x, A.indicator 1 (ENNReal.ofReal x) ∂(expMeasure (G.totalBoundaryRate S))
          else
            ∫⁻ x, ∫⁻ t, A.indicator 1 (ENNReal.ofReal x + t)
              ∂((fppMeasure G).map (efppTime G (insert e₀.1.src S)))
              ∂(expMeasure (G.totalBoundaryRate S)) := by
  let _ : Nonempty (G.inBoundary S) := hB.coe_sort
  let _ : MeasurableSpace (G.inBoundary S) := ⊤
  let W := boundaryClock G S
  let r : G.inBoundary S → ℝ := fun e ↦ G.edgeRate e.1
  have hr : ∀ e : G.inBoundary S, 0 < r e := fun e ↦ G.edgeRate_pos e.1
  let _ : IsProbabilityMeasure (expMeasure (G.totalBoundaryRate S)) :=
    isProbabilityMeasure_expMeasure (G.totalBoundaryRate_pos_of_nonempty_inBoundary hB)
  have hW_meas : ∀ e : G.inBoundary S, Measurable (W e) := measurable_boundaryClock G S
  rw [map_apply_eq_lintegral_indicator (fppMeasure G) (measurable_efppTime G S) hA,
    lintegral_eq_sum_expArgmin (fppMeasure G) hW_meas]
  refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
  have hE_meas : MeasurableSet {w | expArgmin W w = e₀} :=
    (measurableSet_singleton e₀).preimage (measurable_expArgmin hW_meas)
  by_cases he₀ : e₀.1.src = G.source
  · rw [ite_eq_left he₀]
    have hcongr : Set.EqOn (fun w : FPPSample G ↦ A.indicator (1 : ℝ≥0∞ → ℝ≥0∞) (efppTime G S w))
        (fun w ↦ A.indicator (1 : ℝ≥0∞ → ℝ≥0∞) (ENNReal.ofReal (expMin W w)))
        {w | expArgmin W w = e₀} := by
      intro w hw; change expArgmin W w = e₀ at hw; dsimp only; congr 1
      rw [efppTime_eq_iInf_inBoundary G h0 w]
      refine le_antisymm ?_ ?_
      · refine (iInf₂_le e₀.1 e₀.2).trans_eq ?_
        rw [he₀, efppOutsideTime_source, add_zero, expMin_eq_apply_expArgmin W w, hw]
        dsimp only [W]
        rw [boundaryClock_apply]
      · refine le_iInf₂ fun e he ↦ ?_
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
        rw [← boundaryClock_apply G S ⟨e, he⟩ w]
        exact expMin_le W w ⟨e, he⟩
    rw [setLIntegral_congr_fun hE_meas hcongr]
    have hdis := lintegral_competingExp hr (iIndepFun_boundaryClock G S) (hasLaw_boundaryClock G S)
      e₀ (f := fun (x : ℝ) (_ : G.inBoundary S → ℝ) ↦ A.indicator 1 (ENNReal.ofReal x))
      ((measurable_const.indicator hA).comp measurable_fst.ennreal_ofReal)
    have hprob_res : IsProbabilityMeasure (competingExpResidualLaw r e₀) :=
      isProbabilityMeasure_competingExpResidualLaw hr e₀
    simp_rw [lintegral_const, measure_univ, mul_one] at hdis
    rw [hdis, Finset.sum_coe_sort (G.inBoundary S) G.edgeRate, ← G.totalBoundaryRate_def]
  · rw [ite_eq_right he₀]
    let Z : FPPSample G → ({e : G.Edge // e ∉ G.inBoundary S} → ℝ) := fun w e ↦ w e.1
    have hZ : Measurable Z := measurable_pi_iff.mpr fun e ↦ measurable_pi_apply e.1
    have hindepZ : IndepFun (fun w (e : G.inBoundary S) ↦ W e w) Z (fppMeasure G) := by
      have hW_eq : (fun w (e : G.inBoundary S) ↦ W e w) =
          fun w (e : G.inBoundary S) ↦ w e.1 :=
        funext fun w ↦ funext fun e ↦ boundaryClock_apply G S e w
      rw [hW_eq]
      exact (iIndepFun_eval_fppMeasure G).indepFun_set {e : G.Edge | e ∈ G.inBoundary S}
        {e : G.Edge | e ∉ G.inBoundary S} (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1)
        (fun e ↦ measurable_pi_apply e)
    have hae_pos : ∀ᵐ w ∂(fppMeasure G), ∀ e : G.inBoundary S, 0 < W e w :=
      ae_all_iff.mpr fun e ↦
        TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_boundaryClock G S e)
    let T' := insert e₀.1.src S
    have hae_eq : ∀ᵐ w ∂(fppMeasure G), w ∈ {w | expArgmin W w = e₀} →
        A.indicator (1 : ℝ≥0∞ → ℝ≥0∞) (efppTime G S w) =
          A.indicator (1 : ℝ≥0∞ → ℝ≥0∞) (ENNReal.ofReal (expMin W w) +
            efppTime G T' (spliceBoundaryWeights G S (fun j ↦ W j w - expMin W w) (Z w))) := by
      filter_upwards [hae_pos] with w hpos hw
      congr 1; exact efppTime_eq_add_splice G h0 e₀ he₀ w hpos hw
    rw [lintegral_congr_ae ((ae_restrict_iff' hE_meas).mpr hae_eq)]
    let φ : ℝ≥0∞ → ℝ≥0∞ := A.indicator 1
    have hφ : Measurable φ := measurable_const.indicator hA
    let ψ : (G.inBoundary S → ℝ) × ({e : G.Edge // e ∉ G.inBoundary S} → ℝ) → FPPSample G :=
      fun p ↦ spliceBoundaryWeights G S p.1 p.2
    have hψ_meas : Measurable ψ := measurable_spliceBoundaryWeights G S
    let f : ℝ → (G.inBoundary S → ℝ) → ({e : G.Edge // e ∉ G.inBoundary S} → ℝ) → ℝ≥0∞ :=
      fun x z y ↦ φ (ENNReal.ofReal x + efppTime G T' (ψ (z, y)))
    have hf_meas : Measurable (fun p : (ℝ × (G.inBoundary S → ℝ)) ×
        ({e : G.Edge // e ∉ G.inBoundary S} → ℝ) ↦ f p.1.1 p.1.2 p.2) :=
      hφ.comp ((measurable_fst.comp measurable_fst).ennreal_ofReal.add
        ((measurable_efppTime G T').comp (hψ_meas.comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
    have hdis := lintegral_competingExp_prod hr (iIndepFun_boundaryClock G S)
      (hasLaw_boundaryClock G S) e₀ hZ hindepZ hf_meas
    change ∫⁻ w in {w | expArgmin W w = e₀},
        f (expMin W w) (fun j ↦ W j w - expMin W w) (Z w) ∂(fppMeasure G) = _
    rw [hdis, Finset.sum_coe_sort (G.inBoundary S) G.edgeRate, ← G.totalBoundaryRate_def]
    congr 1
    let _ : IsProbabilityMeasure (competingExpResidualLaw r e₀) :=
      isProbabilityMeasure_competingExpResidualLaw hr e₀
    let _ : IsProbabilityMeasure ((fppMeasure G).map Z) :=
      (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
    have hψ_map : (((competingExpResidualLaw r e₀).prod ((fppMeasure G).map Z)).map ψ).map
        (efppTime G T') = (fppMeasure G).map (efppTime G T') := by
      have hupd_meas : Measurable (fun w : FPPSample G ↦ Function.update w e₀.1 (0 : ℝ)) :=
        measurable_pi_iff.mpr fun e ↦ by
          by_cases he : e = e₀.1
          · subst he; simp [measurable_const]
          · simp [he, measurable_pi_apply]
      rw [map_spliceBoundaryWeights_eq_map_update G S e₀,
        Measure.map_map (measurable_efppTime G T') hupd_meas]
      congr 1; funext w; exact efppTime_insert_update_eq G h0 e₀.2 he₀ w 0
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hg_meas : Measurable (fun w : FPPSample G ↦ φ (ENNReal.ofReal x + efppTime G T' w)) :=
      hφ.comp ((measurable_efppTime G T').const_add (ENNReal.ofReal x))
    change (∫⁻ z, ∫⁻ y, φ (ENNReal.ofReal x + efppTime G T' (ψ (z, y)))
        ∂((fppMeasure G).map Z) ∂(competingExpResidualLaw r e₀)) =
      ∫⁻ t, φ (ENNReal.ofReal x + t) ∂((fppMeasure G).map (efppTime G T'))
    rw [← lintegral_prod (fun p ↦ φ (ENNReal.ofReal x + efppTime G T' (ψ p)))
        (hg_meas.comp hψ_meas).aemeasurable,
      ← lintegral_map hg_meas hψ_meas, ← hψ_map,
      lintegral_map (f := fun t : ℝ≥0∞ ↦ φ (ENNReal.ofReal x + t))
        (hφ.comp (measurable_id.const_add (ENNReal.ofReal x))) (measurable_efppTime G T')]

/-- **Finite-network reversed-causal / FPP distributional identity.**
For any finite locally finite gossip network `G` and any subset `S : Finset V`, the reversed
causal hitting time `revCausalTime G S` under `streamNetworkMeasure G.Edge` has the same law as
the directed first-passage time `efppTime G S` under `fppMeasure G`. -/
theorem map_revCausalTime_eq_map_efppTime_of_fintype {V : Type*} [Finite V]
    (G : GossipNetwork V) [IsGossipNetwork G] (S : Finset V) :
    (streamNetworkMeasure G.Edge).map (revCausalTime G S) =
      (fppMeasure G).map (efppTime G S) := by
  classical
  let _ := Fintype.ofFinite V
  suffices h : ∀ (m : ℕ) (S : Finset V), (Finset.univ \ S).card = m →
      (streamNetworkMeasure G.Edge).map (revCausalTime G S) =
        (fppMeasure G).map (efppTime G S) from
    h (Finset.univ \ S).card S rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro S hm
    by_cases h0 : G.source ∈ S
    · have h1 : revCausalTime G S = fun _ ↦ (0 : ℝ≥0∞) := funext (revCausalTime_of_mem G h0)
      have h2 : efppTime G S = fun _ ↦ (0 : ℝ≥0∞) := funext fun w ↦ le_antisymm
        ((efppTime_le_walkPassageTime G h0 (ArrowWalk.nil G.source) w).trans_eq
          (walkPassageTime_nil G G.source w)) zero_le
      rw [h1, h2, Measure.map_const, measure_univ, one_smul, Measure.map_const, measure_univ,
        one_smul]
    · by_cases hB : (G.inBoundary S).Nonempty
      · ext A hA
        rw [measure_map_revCausalTime_eq_sum G h0 hB hA,
          measure_map_efppTime_eq_sum G h0 hB hA]
        refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
        congr 1
        by_cases he₀ : e₀.1.src = G.source
        · rw [ite_eq_left he₀, ite_eq_left he₀]
        · rw [ite_eq_right he₀, ite_eq_right he₀]
          have hu₀S : e₀.1.src ∉ S := ((G.mem_inBoundary_iff e₀.1).mp e₀.2).1
          have hsub : Finset.univ \ insert e₀.1.src S ⊂ Finset.univ \ S := by
            rw [Finset.ssubset_iff_of_subset
              (Finset.sdiff_subset_sdiff (fun _ h ↦ h) (Finset.subset_insert _ _))]
            exact ⟨e₀.1.src, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₀S⟩,
              fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)⟩
          rw [ih _ (hm ▸ Finset.card_lt_card hsub) (insert e₀.1.src S) rfl]
      · have hB_empty : G.inBoundary S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
        have h1 : revCausalTime G S = fun _ ↦ (⊤ : ℝ≥0∞) :=
          funext (revCausalTime_eq_top_of_inBoundary_empty G h0 hB_empty)
        have h2 : efppTime G S = fun _ ↦ (⊤ : ℝ≥0∞) := funext fun w ↦ by
          rw [efppTime_eq_iInf_inBoundary G h0 w, hB_empty]; simp
        rw [h1, h2, Measure.map_const, measure_univ, one_smul, Measure.map_const, measure_univ,
          one_smul]

end FintypeDistributionalLaw

/-! ### 4. Countable Locally Finite Exhaustion and Two-Node Witness -/

section CountableExhaustionAndWitness

private lemma measure_ennreal_eq_of_Iio_eq (μ ν : Measure ℝ≥0∞)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hIio : ∀ a : ℝ≥0∞, μ (Set.Iio a) = ν (Set.Iio a)) :
    μ = ν := by
  have hIci : ∀ a : ℝ≥0∞, μ (Set.Ici a) = ν (Set.Ici a) := fun a ↦ by
    rw [← Set.compl_Iio, measure_compl measurableSet_Iio (measure_ne_top μ _),
      measure_compl measurableSet_Iio (measure_ne_top ν _), measure_univ, measure_univ, hIio a]
  have hpi : IsPiSystem (Set.range (Set.Ici : ℝ≥0∞ → Set ℝ≥0∞)) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact ⟨a ⊔ b, Set.Ici_inter_Ici.symm⟩
  refine Measure.ext_of_generateFrom_of_iUnion
    (Set.range (Set.Ici : ℝ≥0∞ → Set ℝ≥0∞)) (fun _ : ℕ ↦ Set.Ici (0 : ℝ≥0∞))
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ici ℝ≥0∞)) hpi ?_
    (fun _ ↦ ⟨0, rfl⟩) (fun _ ↦ measure_ne_top μ _) fun s hs ↦ ?_
  · ext x; simp
  · rcases hs with ⟨a, rfl⟩; exact hIci a

private lemma restrictFinset_adj {V : Type*} (G : GossipNetwork V) (U : Finset V)
    (hU0 : G.source ∈ U) {u v : U} :
    (G.restrictFinset U hU0).digraph.Adj u v ↔ G.digraph.Adj u.1 v.1 :=
  Digraph.induce_adj

private def mapDigraphWalk {V₁ V₂ : Type*} {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (f : V₁ → V₂) (hf : ∀ {u v : V₁}, D₁.Adj u v → D₂.Adj (f u) (f v))
    {s : V₁} : ∀ {t : V₁}, ArrowWalk D₁.AdjHom s t → ArrowWalk D₂.AdjHom (f s) (f t)
  | _, .nil _ => .nil (f s)
  | _, .cons p h => (mapDigraphWalk f hf p).cons ⟨hf h.down⟩

private lemma walkPassageTime_mapDigraphWalk {V₁ V₂ : Type*}
    {G₁ : GossipNetwork V₁} {G₂ : GossipNetwork V₂}
    (f : V₁ → V₂) (hf : ∀ {u v : V₁}, G₁.digraph.Adj u v → G₂.digraph.Adj (f u) (f v))
    (w₁ : FPPSample G₁) (w₂ : FPPSample G₂)
    (hw : ∀ {u v : V₁} (h : G₁.digraph.Adj u v), w₁ ⟨u, v, h⟩ = w₂ ⟨f u, f v, hf h⟩)
    {s : V₁} : ∀ {t : V₁} (p : ArrowWalk G₁.digraph.AdjHom s t),
      walkPassageTime G₂ (mapDigraphWalk f hf p) w₂ = walkPassageTime G₁ p w₁
  | _, .nil _ => by
    change walkPassageTime G₂ (ArrowWalk.nil (f s)) w₂ = walkPassageTime G₁ (ArrowWalk.nil s) w₁
    rw [walkPassageTime_nil, walkPassageTime_nil]
  | _, .cons p h => by
    change walkPassageTime G₂ ((mapDigraphWalk f hf p).cons ⟨hf h.down⟩) w₂ = _
    rw [walkPassageTime_cons, walkPassageTime_cons,
      walkPassageTime_mapDigraphWalk f hf w₁ w₂ hw p, hw h.down]

private lemma exists_walkPassageTime_restrictFinset {V : Type*} (G : GossipNetwork V)
    (U : Finset V) (hU0 : G.source ∈ U) (w : FPPSample G)
    (wU : FPPSample (G.restrictFinset U hU0))
    (hw : ∀ {u v : V} (hu : u ∈ U) (hv : v ∈ U) (h : G.digraph.Adj u v),
      wU ⟨⟨u, hu⟩, ⟨v, hv⟩, (restrictFinset_adj G U hU0).mpr h⟩ = w ⟨u, v, h⟩)
    {s : V} (hs : s ∈ U) : ∀ {t : V} (ht : t ∈ U) (p : ArrowWalk G.digraph.AdjHom s t),
      (∀ v ∈ @Quiver.Path.vertices V ⟨G.digraph.AdjHom⟩ s t p, v ∈ (U : Set V)) →
      ∃ q : ArrowWalk (G.restrictFinset U hU0).digraph.AdjHom ⟨s, hs⟩ ⟨t, ht⟩,
        walkPassageTime (G.restrictFinset U hU0) q wU = walkPassageTime G p w
  | _, _, .nil _, _ =>
    ⟨@Quiver.Path.nil (↥U) ⟨(G.restrictFinset U hU0).digraph.AdjHom⟩ ⟨s, hs⟩,
      by rw [walkPassageTime_nil, walkPassageTime_nil]⟩
  | t, ht, @Quiver.Path.cons _ .(_) _ x _ p h, hp => by
    have hp_sub : ∀ v ∈ @Quiver.Path.vertices V ⟨G.digraph.AdjHom⟩ s x p, v ∈ (U : Set V) :=
      fun v hv ↦ hp v <| by
        rw [@Quiver.Path.vertices_cons V ⟨G.digraph.AdjHom⟩ s x t p,
          List.concat_eq_append, List.mem_append]
        exact Or.inl hv
    have hx : x ∈ (U : Set V) := hp x <| by
      rw [@Quiver.Path.vertices_cons V ⟨G.digraph.AdjHom⟩ s x t p,
        List.concat_eq_append, List.mem_append]
      exact Or.inl (@Quiver.Path.end_mem_vertices V ⟨G.digraph.AdjHom⟩ s x p)
    obtain ⟨q, hq⟩ := exists_walkPassageTime_restrictFinset G U hU0 w wU hw hs hx p hp_sub
    refine ⟨@Quiver.Path.cons (↥U) ⟨(G.restrictFinset U hU0).digraph.AdjHom⟩
      ⟨s, hs⟩ ⟨x, hx⟩ ⟨t, ht⟩ q ⟨(restrictFinset_adj G U hU0).mpr h.down⟩, ?_⟩
    rw [walkPassageTime_cons, walkPassageTime_cons, hq, hw hx ht h.down]

private lemma hasRevCausalPath_map {V₁ V₂ : Type*}
    {G₁ : GossipNetwork V₁} {G₂ : GossipNetwork V₂}
    (f : V₁ → V₂) (hf : ∀ {u v : V₁}, G₁.digraph.Adj u v → G₂.digraph.Adj (f u) (f v))
    {S₁ : Finset V₁} {S₂ : Finset V₂} (hS : ∀ u ∈ S₁, f u ∈ S₂)
    (ω₁ : StreamNetworkSample G₁.Edge) (ω₂ : StreamNetworkSample G₂.Edge)
    (hrate : ∀ {u v : V₁} (h : G₁.digraph.Adj u v),
      G₁.edgeRate ⟨u, v, h⟩ = G₂.edgeRate ⟨f u, f v, hf h⟩)
    (hω : ∀ {u v : V₁} (h : G₁.digraph.Adj u v),
      ω₁ ⟨u, v, h⟩ = ω₂ ⟨f u, f v, hf h⟩) :
    ∀ (n : ℕ) (u : V₁) (x : ℝ),
      HasRevCausalPath G₁ ω₁ S₁ x n u → HasRevCausalPath G₂ ω₂ S₂ x n (f u)
  | 0, u, _, ⟨hu, hx⟩ => ⟨hS u hu, hx⟩
  | n + 1, u, _, ⟨u', hadj, k, hτ, hprev⟩ => by
    have hprev' := hasRevCausalPath_map f hf hS ω₁ ω₂ hrate hω n u' _ hprev
    have hτeq : streamArrival (G₁.edgeRate ⟨u, u', hadj⟩) k (ω₁ ⟨u, u', hadj⟩) =
        streamArrival (G₂.edgeRate ⟨f u, f u', hf hadj⟩) k
          (ω₂ ⟨f u, f u', hf hadj⟩) := by
      rw [hrate hadj, hω hadj]
    refine ⟨f u', hf hadj, k, hτeq ▸ hτ, ?_⟩
    rw [← hτeq]; exact hprev'

private lemma exists_mem_U_of_list {V : Type*} (U : ℕ → Finset V) (hU_mono : Monotone U)
    (hU_cov : ∀ v : V, ∃ n : ℕ, v ∈ U n) (l : List V) :
    ∃ N : ℕ, ∀ v ∈ l, v ∈ U N := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a t ih =>
    obtain ⟨N₁, hN₁⟩ := hU_cov a; obtain ⟨N₂, hN₂⟩ := ih
    refine ⟨max N₁ N₂, fun v hv ↦ ?_⟩
    rcases List.mem_cons.mp hv with rfl | hvt
    · exact hU_mono (le_max_left N₁ N₂) hN₁
    · exact hU_mono (le_max_right N₁ N₂) (hN₂ v hvt)

private def subEmb {V : Type*} (G : GossipNetwork V) (U : ℕ → Finset V)
    (hU0 : ∀ n, G.source ∈ U n) (n : ℕ) (e : (G.restrictFinset (U n) (hU0 n)).Edge) :
    G.Edge :=
  ⟨e.src.1, e.dst.1, (restrictFinset_adj G (U n) (hU0 n)).mp e.adj⟩

private lemma subEmb_inj {V : Type*} (G : GossipNetwork V) (U : ℕ → Finset V)
    (hU0 : ∀ n, G.source ∈ U n) (n : ℕ) :
    Function.Injective (subEmb G U hU0 n) := by
  rintro ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩, h₁⟩ ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩, h₂⟩ h
  have hu : u₁ = u₂ := congrArg (fun z : G.Edge ↦ z.src) h
  have hv : v₁ = v₂ := congrArg (fun z : G.Edge ↦ z.dst) h
  subst hu hv; rfl

private lemma subEmb_map {V : Type*} (G : GossipNetwork V) (U : ℕ → Finset V)
    (hU0 : ∀ n, G.source ∈ U n) {m n : ℕ} (hmn : m ≤ n) (hU_mono : Monotone U)
    {u v : U m} (h : (G.restrictFinset (U m) (hU0 m)).digraph.Adj u v) :
    subEmb G U hU0 n ⟨⟨u.1, hU_mono hmn u.2⟩, ⟨v.1, hU_mono hmn v.2⟩,
      (restrictFinset_adj G (U n) (hU0 n)).mpr ((restrictFinset_adj G (U m) (hU0 m)).mp h)⟩ =
    subEmb G U hU0 m ⟨u, v, h⟩ :=
  GossipNetwork.Edge.ext rfl rfl

private lemma exists_hasRevCausalPath_restrictFinset {V : Type*} [DecidableEq V]
    (G : GossipNetwork V) (U : ℕ → Finset V) (hU0 : ∀ n, G.source ∈ U n)
    (hU_mono : Monotone U) (hU_cov : ∀ v : V, ∃ n : ℕ, v ∈ U n)
    (S : Finset V) (hSU : ∀ n, S ⊆ U n) (ω : StreamNetworkSample G.Edge) :
    ∀ (k : ℕ) (u : V) (x : ℝ), HasRevCausalPath G ω S x k u →
      ∃ (N : ℕ) (hu : u ∈ U N),
        HasRevCausalPath (G.restrictFinset (U N) (hU0 N))
          (fun e ↦ ω (subEmb G U hU0 N e)) (S.subtype (· ∈ U N)) x k ⟨u, hu⟩
  | 0, u, _, h => ⟨0, hSU 0 h.1, Finset.mem_subtype.mpr h.1, h.2⟩
  | k + 1, u, _, ⟨u', hadj, j, hτ, hprev⟩ => by
    obtain ⟨N₁, hu', hprev'⟩ :=
      exists_hasRevCausalPath_restrictFinset G U hU0 hU_mono hU_cov S hSU ω k u' _ hprev
    obtain ⟨N₂, hu⟩ := hU_cov u
    let N := max N₁ N₂
    let G₁ := G.restrictFinset (U N₁) (hU0 N₁)
    let G₂ := G.restrictFinset (U N) (hU0 N)
    let f : U N₁ → U N := fun v ↦ ⟨v.1, hU_mono (le_max_left N₁ N₂) v.2⟩
    let hf : ∀ {a b : U N₁}, G₁.digraph.Adj a b → G₂.digraph.Adj (f a) (f b) :=
      fun h' ↦ (restrictFinset_adj G (U N) (hU0 N)).mpr
        ((restrictFinset_adj G (U N₁) (hU0 N₁)).mp h')
    have hprevN := hasRevCausalPath_map f hf
      (fun v hv ↦ by
        have hvS : v.1 ∈ S := (Finset.mem_subtype (a := v)).mp hv
        exact (Finset.mem_subtype (a := f v)).mpr hvS)
      (fun e ↦ ω (subEmb G U hU0 N₁ e)) (fun e ↦ ω (subEmb G U hU0 N e))
      (fun _ ↦ rfl)
      (fun h' ↦ congrArg ω (subEmb_map G U hU0 (le_max_left N₁ N₂) hU_mono h').symm)
      k ⟨u', hu'⟩ _ hprev'
    let huN : u ∈ U N := hU_mono (le_max_right N₁ N₂) hu
    let hu'N : u' ∈ U N := hU_mono (le_max_left N₁ N₂) hu'
    let hadjN : G₂.digraph.Adj ⟨u, huN⟩ ⟨u', hu'N⟩ :=
      (restrictFinset_adj G (U N) (hU0 N)).mpr hadj
    let eN : G₂.Edge := ⟨⟨u, huN⟩, ⟨u', hu'N⟩, hadjN⟩
    have heN : subEmb G U hU0 N eN = ⟨u, u', hadj⟩ := GossipNetwork.Edge.ext rfl rfl
    have hτN : streamArrival (G₂.edgeRate eN) j (ω (subEmb G U hU0 N eN)) =
        streamArrival (G.edgeRate ⟨u, u', hadj⟩) j (ω ⟨u, u', hadj⟩) := by
      rw [heN]; rfl
    exact ⟨N, huN, ⟨u', hu'N⟩, hadjN, j, hτN.le.trans hτ, hτN ▸ hprevN⟩

private lemma efppTime_restrictFinset_anti {V : Type*} [DecidableEq V] (G : GossipNetwork V)
    (U : ℕ → Finset V) (hU0 : ∀ n, G.source ∈ U n) (hU_mono : Monotone U)
    (S : Finset V) (w : FPPSample G) {m n : ℕ} (hmn : m ≤ n) :
    efppTime (G.restrictFinset (U n) (hU0 n)) (S.subtype (· ∈ U n))
        (fun e ↦ w (subEmb G U hU0 n e)) ≤
      efppTime (G.restrictFinset (U m) (hU0 m)) (S.subtype (· ∈ U m))
        (fun e ↦ w (subEmb G U hU0 m e)) := by
  let G₁ := G.restrictFinset (U m) (hU0 m)
  let G₂ := G.restrictFinset (U n) (hU0 n)
  let f : U m → U n := fun x ↦ ⟨x.1, hU_mono hmn x.2⟩
  let hf : ∀ {a b : U m}, G₁.digraph.Adj a b → G₂.digraph.Adj (f a) (f b) :=
    fun h ↦ (restrictFinset_adj G (U n) (hU0 n)).mpr ((restrictFinset_adj G (U m) (hU0 m)).mp h)
  rw [efppTime_def (G.restrictFinset (U m) (hU0 m))]
  refine le_iInf fun v ↦ le_iInf fun hv ↦ le_iInf fun p ↦ ?_
  have hvS : v.1 ∈ S := (Finset.mem_subtype (a := v)).mp hv
  have hv' : f v ∈ S.subtype (· ∈ U n) := (Finset.mem_subtype (a := f v)).mpr hvS
  have h1 := efppTime_le_walkPassageTime G₂ hv' (mapDigraphWalk f hf p)
    (fun e ↦ w (subEmb G U hU0 n e))
  have h2 := walkPassageTime_mapDigraphWalk f hf (fun e ↦ w (subEmb G U hU0 m e))
    (fun e ↦ w (subEmb G U hU0 n e))
    (fun h ↦ congrArg w (subEmb_map G U hU0 hmn hU_mono h).symm) p
  exact h1.trans_eq h2

private lemma efppTime_restrictFinset_eq_iInf {V : Type*} [DecidableEq V] (G : GossipNetwork V)
    (U : ℕ → Finset V) (hU0 : ∀ n, G.source ∈ U n) (hU_mono : Monotone U)
    (hU_cov : ∀ v : V, ∃ n : ℕ, v ∈ U n) (S : Finset V) (hSU : ∀ n, S ⊆ U n)
    (w : FPPSample G) :
    efppTime G S w = ⨅ n : ℕ,
      efppTime (G.restrictFinset (U n) (hU0 n)) (S.subtype (· ∈ U n))
        (fun e ↦ w (subEmb G U hU0 n e)) := by
  refine le_antisymm (le_iInf fun n ↦ ?_) ?_
  · rw [efppTime_def (G.restrictFinset (U n) (hU0 n))]
    refine le_iInf fun v ↦ le_iInf fun hv ↦ le_iInf fun p ↦ ?_
    exact (efppTime_le_walkPassageTime G (Finset.mem_subtype.mp hv)
      (mapDigraphWalk Subtype.val
        (fun h ↦ (restrictFinset_adj G (U n) (hU0 n)).mp h) p) w).trans_eq
      (walkPassageTime_mapDigraphWalk (G₁ := G.restrictFinset (U n) (hU0 n)) (G₂ := G)
        Subtype.val (fun h ↦ (restrictFinset_adj G (U n) (hU0 n)).mp h)
        (fun e ↦ w (subEmb G U hU0 n e)) w (fun _ ↦ rfl) p)
  · rw [efppTime_def G S w]
    refine le_iInf fun v ↦ le_iInf fun hv ↦ le_iInf fun p ↦ ?_
    obtain ⟨N, hN⟩ := exists_mem_U_of_list U hU_mono hU_cov
      (@Quiver.Path.vertices V ⟨G.digraph.AdjHom⟩ G.source v p)
    obtain ⟨q, hq⟩ := exists_walkPassageTime_restrictFinset G (U N) (hU0 N) w
      (fun e ↦ w (subEmb G U hU0 N e)) (fun _ _ _ ↦ rfl) (hU0 N) (hSU N hv) p hN
    exact (iInf_le _ N).trans ((efppTime_le_walkPassageTime (G.restrictFinset (U N) (hU0 N))
      (Finset.mem_subtype.mpr hv) q _).trans_eq hq)

private lemma revCausalTime_restrictFinset_anti {V : Type*} [DecidableEq V] (G : GossipNetwork V)
    (U : ℕ → Finset V) (hU0 : ∀ n, G.source ∈ U n) (hU_mono : Monotone U)
    (S : Finset V) (ω : StreamNetworkSample G.Edge) {m n : ℕ} (hmn : m ≤ n) :
    revCausalTime (G.restrictFinset (U n) (hU0 n)) (S.subtype (· ∈ U n))
        (fun e ↦ ω (subEmb G U hU0 n e)) ≤
      revCausalTime (G.restrictFinset (U m) (hU0 m)) (S.subtype (· ∈ U m))
        (fun e ↦ ω (subEmb G U hU0 m e)) := by
  let G₁ := G.restrictFinset (U m) (hU0 m)
  let G₂ := G.restrictFinset (U n) (hU0 n)
  let f : U m → U n := fun u ↦ ⟨u.1, hU_mono hmn u.2⟩
  let hf : ∀ {a b : U m}, G₁.digraph.Adj a b → G₂.digraph.Adj (f a) (f b) :=
    fun h ↦ (restrictFinset_adj G (U n) (hU0 n)).mpr ((restrictFinset_adj G (U m) (hU0 m)).mp h)
  refine le_iInf fun x ↦ le_iInf fun ⟨k, hk⟩ ↦ iInf₂_le x ⟨k, hasRevCausalPath_map f hf
    (fun u hu ↦ by
      have huS : u.1 ∈ S := (Finset.mem_subtype (a := u)).mp hu
      exact (Finset.mem_subtype (a := f u)).mpr huS)
    (fun e ↦ ω (subEmb G U hU0 m e)) (fun e ↦ ω (subEmb G U hU0 n e))
    (fun _ ↦ rfl) (fun h ↦ congrArg ω (subEmb_map G U hU0 hmn hU_mono h).symm)
    k G₁.source (x : ℝ) hk⟩

private lemma revCausalTime_restrictFinset_eq_iInf {V : Type*} [DecidableEq V] (G : GossipNetwork V)
    (U : ℕ → Finset V) (hU0 : ∀ n, G.source ∈ U n) (hU_mono : Monotone U)
    (hU_cov : ∀ v : V, ∃ n : ℕ, v ∈ U n) (S : Finset V) (hSU : ∀ n, S ⊆ U n)
    (ω : StreamNetworkSample G.Edge) :
    revCausalTime G S ω = ⨅ n : ℕ,
      revCausalTime (G.restrictFinset (U n) (hU0 n)) (S.subtype (· ∈ U n))
        (fun e ↦ ω (subEmb G U hU0 n e)) := by
  refine le_antisymm (le_iInf fun n ↦ le_iInf fun x ↦ le_iInf fun ⟨k, hk⟩ ↦
    iInf₂_le x ⟨k, hasRevCausalPath_map
      (G₁ := G.restrictFinset (U n) (hU0 n)) (G₂ := G)
      Subtype.val (fun h ↦ (restrictFinset_adj G (U n) (hU0 n)).mp h)
      (fun _ hu ↦ Finset.mem_subtype.mp hu)
      (fun e ↦ ω (subEmb G U hU0 n e)) ω
      (fun _ ↦ rfl) (fun _ ↦ rfl) k
      (G.restrictFinset (U n) (hU0 n)).source (x : ℝ) hk⟩)
    (le_iInf fun x ↦ le_iInf fun ⟨k, hk⟩ ↦ ?_)
  obtain ⟨N, hsrc, hkN⟩ :=
    exists_hasRevCausalPath_restrictFinset G U hU0 hU_mono hU_cov S hSU ω k G.source (x : ℝ) hk
  have hsrc_eq : (⟨G.source, hsrc⟩ : U N) = (G.restrictFinset (U N) (hU0 N)).source := rfl
  rw [hsrc_eq] at hkN
  exact (iInf_le _ N).trans (iInf₂_le x ⟨k, hkN⟩)

private lemma map_iInf_Iio_eq_iSup {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → ℝ≥0∞) (hf : Measurable f) (g : ℕ → Ω → ℝ≥0∞) (hg : ∀ n, Measurable (g n))
    (hanti : ∀ ω {m n : ℕ}, m ≤ n → g n ω ≤ g m ω)
    (heq : ∀ ω, f ω = ⨅ n : ℕ, g n ω) (a : ℝ≥0∞) :
    (P.map f) (Set.Iio a) = ⨆ n : ℕ, (P.map (g n)) (Set.Iio a) := by
  rw [Measure.map_apply hf measurableSet_Iio]
  have hpre : f ⁻¹' Set.Iio a = ⋃ n : ℕ, (g n) ⁻¹' Set.Iio a := by
    ext ω; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, heq ω, iInf_lt_iff]
  have hmono : Monotone (fun n : ℕ ↦ (g n) ⁻¹' Set.Iio a) :=
    fun _ _ hmn _ hω ↦ (hanti _ hmn).trans_lt hω
  rw [hpre, hmono.measure_iUnion]
  exact iSup_congr fun n ↦ (Measure.map_apply (hg n) measurableSet_Iio).symm

/-- **Countable locally finite reversed-causal / FPP distributional identity.**
For every locally finite gossip network `G` on a countable vertex type `V` and every finite vertex
subset `S : Finset V`, the reversed causal hitting time `revCausalTime G S` under
`streamNetworkMeasure G.Edge` equals in distribution the directed first-passage time `efppTime G S`
under `fppMeasure G`. -/
theorem map_revCausalTime_eq_map_efppTime {V : Type*} [Countable V]
    (G : GossipNetwork V) [IsGossipNetwork G] (S : Finset V) :
    (streamNetworkMeasure G.Edge).map (revCausalTime G S) =
      (fppMeasure G).map (efppTime G S) := by
  classical
  have hne : Nonempty V := ⟨G.source⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat V
  let U : ℕ → Finset V := fun n ↦ insert G.source (S ∪ (Finset.range (n + 1)).image enum)
  have hU0 : ∀ n : ℕ, G.source ∈ U n := fun n ↦ Finset.mem_insert_self G.source _
  have hSU : ∀ n : ℕ, S ⊆ U n := fun n _ hv ↦
    Finset.mem_insert_of_mem (Finset.mem_union_left _ hv)
  have hU_mono : Monotone U := fun m n hmn ↦ Finset.insert_subset_insert _
    (Finset.union_subset_union_right (Finset.image_subset_image
      (Finset.range_mono (Nat.succ_le_succ hmn))))
  have hU_cov : ∀ v : V, ∃ n : ℕ, v ∈ U n := fun v ↦ by
    obtain ⟨n, rfl⟩ := henum v
    exact ⟨n, Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self n))))⟩
  let G_sub : ∀ n : ℕ, GossipNetwork (U n) := fun n ↦ G.restrictFinset (U n) (hU0 n)
  let S_sub : ∀ n : ℕ, Finset (U n) := fun n ↦ S.subtype (· ∈ U n)
  let restStream : ∀ n : ℕ, StreamNetworkSample G.Edge → StreamNetworkSample (G_sub n).Edge :=
    fun n ω e ↦ ω (subEmb G U hU0 n e)
  have hrestStream_meas : ∀ n : ℕ, Measurable (restStream n) := fun n ↦
    measurable_pi_iff.mpr fun e ↦ measurable_pi_apply (subEmb G U hU0 n e)
  let restFpp : ∀ n : ℕ, FPPSample G → FPPSample (G_sub n) :=
    fun n w e ↦ w (subEmb G U hU0 n e)
  have hrestFpp_meas : ∀ n : ℕ, Measurable (restFpp n) := fun n ↦
    measurable_pi_iff.mpr fun e ↦ measurable_pi_apply (subEmb G U hU0 n e)
  have hprob_rev : IsProbabilityMeasure ((streamNetworkMeasure G.Edge).map (revCausalTime G S)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_revCausalTime G S).aemeasurable).mpr
      inferInstance
  have hprob_fpp : IsProbabilityMeasure ((fppMeasure G).map (efppTime G S)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_efppTime G S).aemeasurable).mpr
      inferInstance
  refine measure_ennreal_eq_of_Iio_eq _ _ fun a ↦ ?_
  rw [map_iInf_Iio_eq_iSup (streamNetworkMeasure G.Edge) (revCausalTime G S)
      (measurable_revCausalTime G S) (fun n ω ↦ revCausalTime (G_sub n) (S_sub n) (restStream n ω))
      (fun n ↦ (measurable_revCausalTime (G_sub n) (S_sub n)).comp (hrestStream_meas n))
      (fun ω _ _ hmn ↦ revCausalTime_restrictFinset_anti G U hU0 hU_mono S ω hmn)
      (revCausalTime_restrictFinset_eq_iInf G U hU0 hU_mono hU_cov S hSU),
    map_iInf_Iio_eq_iSup (fppMeasure G) (efppTime G S) (measurable_efppTime G S)
      (fun n w ↦ efppTime (G_sub n) (S_sub n) (restFpp n w))
      (fun n ↦ (measurable_efppTime (G_sub n) (S_sub n)).comp (hrestFpp_meas n))
      (fun w _ _ hmn ↦ efppTime_restrictFinset_anti G U hU0 hU_mono S w hmn)
      (efppTime_restrictFinset_eq_iInf G U hU0 hU_mono hU_cov S hSU)]
  refine iSup_congr fun n ↦ ?_
  have hmap_s : (streamNetworkMeasure G.Edge).map (restStream n) =
      streamNetworkMeasure (G_sub n).Edge := by
    rw [streamNetworkMeasure_def, streamNetworkMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj (subEmb_inj G U hU0 n)
  have hmap_f : (fppMeasure G).map (restFpp n) = fppMeasure (G_sub n) := by
    have hprob : ∀ e : G.Edge, IsProbabilityMeasure (expMeasure (G.edgeRate e)) := fun e ↦
      isProbabilityMeasure_expMeasure (G.edgeRate_pos e)
    rw [fppMeasure_def, fppMeasure_def,
      Measure.map_infinitePi_infinitePi_of_inj (subEmb_inj G U hU0 n)]
    congr 1
  change ((streamNetworkMeasure G.Edge).map (revCausalTime (G_sub n) (S_sub n) ∘ restStream n))
      (Set.Iio a) =
    ((fppMeasure G).map (efppTime (G_sub n) (S_sub n) ∘ restFpp n)) (Set.Iio a)
  rw [← Measure.map_map (measurable_revCausalTime (G_sub n) (S_sub n)) (hrestStream_meas n),
    ← Measure.map_map (measurable_efppTime (G_sub n) (S_sub n)) (hrestFpp_meas n),
    hmap_s, hmap_f, map_revCausalTime_eq_map_efppTime_of_fintype (G_sub n) (S_sub n)]

-- Concrete non-degenerate witness on `twoNodeNetwork`: for any positive clock stream on
-- `twoNodeEdge`, the reversed causal hitting time of `{1}` equals
-- `ENNReal.ofReal (firstArrival twoNodeNetwork.edgeRate twoNodeEdge ω)`.
example (ω : StreamNetworkSample twoNodeNetwork.Edge)
    (hpos : ∀ k : ℕ, 0 < ω twoNodeEdge k) :
    revCausalTime twoNodeNetwork ({1} : Finset (Fin 2)) ω =
      ENNReal.ofReal (firstArrival twoNodeNetwork.edgeRate twoNodeEdge ω) := by
  have ht0_pos : 0 < firstArrival twoNodeNetwork.edgeRate twoNodeEdge ω := by
    rw [firstArrival_apply]
    exact streamArrival_pos_of_pos (twoNodeNetwork.edgeRate_pos twoNodeEdge) hpos 0
  refine le_antisymm ?_ ?_
  · let x₀ : ℝ≥0 := ⟨firstArrival twoNodeNetwork.edgeRate twoNodeEdge ω, ht0_pos.le⟩
    refine (iInf₂_le x₀ ⟨1, 1, ⟨rfl, rfl⟩, 0, ?_, Finset.mem_singleton_self 1, ?_⟩).trans_eq
      (ENNReal.ofReal_coe_nnreal (p := x₀)).symm <;>
      · rw [eq_twoNodeEdge ⟨twoNodeNetwork.source, 1, ⟨rfl, rfl⟩⟩,
          ← firstArrival_apply twoNodeNetwork.edgeRate twoNodeEdge ω]
        first | exact le_rfl | exact ht0_pos.le
  · rw [revCausalTime_def]
    refine le_iInf fun x ↦ le_iInf fun ⟨n, hn⟩ ↦ ?_
    cases n with
    | zero => exact absurd hn.1 (by decide)
    | succ _ =>
      rcases hn with ⟨u', hadj, k, hτ, _⟩
      have hu' : u' = 1 := hadj.2
      subst hu'
      have he : (⟨twoNodeNetwork.source, 1, hadj⟩ : twoNodeNetwork.Edge) = twoNodeEdge :=
        eq_twoNodeEdge _
      have hτ' : streamArrival (twoNodeNetwork.edgeRate twoNodeEdge) k (ω twoNodeEdge) ≤
          (x : ℝ) := by simpa [he] using hτ
      have hle : firstArrival twoNodeNetwork.edgeRate twoNodeEdge ω ≤ (x : ℝ) := by
        rw [firstArrival_apply]
        exact (monotone_streamArrival (twoNodeNetwork.edgeRate twoNodeEdge)
          (ω twoNodeEdge) (Nat.zero_le k)).trans hτ'
      exact (ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_coe_nnreal

end CountableExhaustionAndWitness

end PaperLib.ProbabilityTheory
