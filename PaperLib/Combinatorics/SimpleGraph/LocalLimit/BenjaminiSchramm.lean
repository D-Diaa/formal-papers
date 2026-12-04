module

public import PaperLib.Combinatorics.SimpleGraph.LocalLimit.LocalWeakConvergence
public import PaperLib.Combinatorics.SimpleGraph.LocalLimit.UnimodularGraph

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Benjamini–Schramm Unimodularity of Local Weak Limits

Proves the Benjamini–Schramm theorem that every local weak distributional limit of finite random
marked graphs is unimodular (`SimpleGraph.isUnimodularMeasure_of_tendstoLocalWeakDist`), together
with the unmarked specialization `SimpleGraph.isUnimodularRandomGraph_of_tendstoLocalWeakDist` and
the general weak-limit closure theorem
`SimpleGraph.isUnimodularMeasure_of_tendsto_probabilityMeasure` under standard Lean axioms.

## Main declarations

* `SimpleGraph.isUnimodularMeasure_empiricalMeasure`: the empirical neighborhood measure
  `g.empiricalMeasure` of any finite marked graph `g : MarkedFiniteGraphClass X` is unimodular.
* `SimpleGraph.isUnimodularMeasure_annealedEmpiricalLaw`: the annealed empirical law of any
  measurable random finite marked graph is unimodular.
* `SimpleGraph.isUnimodularMeasure_of_tendsto_probabilityMeasure`: any weak limit of unimodular
  probability measures on `MarkedRootedGraphClass X` is unimodular.
* `SimpleGraph.isUnimodularMeasure_of_tendstoLocalWeakDist`: every local weak distributional limit
  of random finite marked graphs is unimodular.
* `SimpleGraph.isUnimodularRandomGraph_of_tendstoLocalWeakDist`: every local weak distributional
  limit of random finite graphs is a unimodular random graph.
-/

public section

universe u v w

open Filter Set MeasureTheory BoundedContinuousFunction
open scoped ENNReal NNReal Topology

namespace SimpleGraph

open LocalLimit

section BenjaminiSchramm

private lemma mk_induce_reachable_eq {X : Type u} {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (x : V → X) {u v : V} (h : G.Reachable u v) :
    MarkedBiRootedGraphClass.mk (G.induce {w : V | G.Reachable u w})
        (G.connected_induce_setOf_reachable u) ⟨u, Reachable.refl u⟩ ⟨v, h⟩ (fun w ↦ x w.1) =
      MarkedBiRootedGraphClass.mk (G.induce {w : V | G.Reachable v w})
        (G.connected_induce_setOf_reachable v) ⟨u, h.symm⟩ ⟨v, Reachable.refl v⟩
        (fun w ↦ x w.1) := by
  let φ : G.induce {w : V | G.Reachable u w} ≃g G.induce {w : V | G.Reachable v w} :=
    { toFun := fun w ↦ ⟨w.1, h.symm.trans w.2⟩
      invFun := fun w ↦ ⟨w.1, h.trans w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  rw [MarkedBiRootedGraphClass.mk_def, MarkedBiRootedGraphClass.mk_def]
  exact VertexEdgeMarkedBiRootedGraphClass.mk_eq_iff.mpr
    ⟨φ, rfl, rfl, fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

private lemma sum_subtype_eq_sum_dite {V : Type*} [Fintype V] (p : V → Prop) [DecidablePred p]
    (f : ∀ v : V, p v → ℝ≥0∞) :
    (∑ b : {v : V | p v}, f b.1 b.2) = ∑ v : V, if h : p v then f v h else 0 := by
  symm
  calc ∑ v : V, (if h : p v then f v h else 0)
      = ∑ v ∈ Finset.univ.filter p, if h : p v then f v h else 0 := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> rfl
    _ = ∑ b : {v : V | p v}, f b.1 b.2 :=
          Finset.sum_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun b _ ↦ ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
            (fun v hv ↦ by simp only [(Finset.mem_filter.mp hv).2, ↓reduceDIte])

/-- The empirical neighborhood distribution `g.empiricalMeasure` of any finite marked graph
`g : MarkedFiniteGraphClass X` is unimodular. -/
theorem isUnimodularMeasure_empiricalMeasure {X : Type u} [PseudoMetricSpace X]
    (g : MarkedFiniteGraphClass X) :
    MarkedRootedGraphClass.IsUnimodularMeasure g.empiricalMeasure := by
  rw [MarkedRootedGraphClass.isUnimodularMeasure_def]
  refine ⟨inferInstance, fun F hF ↦ ?_⟩
  induction g using MarkedFiniteGraphClass.ind with | _ V G x =>
    classical
    have hof := @VertexEdgeMarkedRootedGraphClass.measurable_ofMarkedRooted X
    have h1 := MarkedFiniteGraphClass.lintegral_empiricalMeasure G x
      ((measurable_outgoingMass hF).comp hof)
    have h2 := MarkedFiniteGraphClass.lintegral_empiricalMeasure G x
      ((measurable_incomingMass hF).comp hof)
    dsimp only [Function.comp_apply] at h1 h2
    rw [h1, h2]
    congr 1
    have hout : ∀ u : V,
        outgoingMass F (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted
            (G.markedComponent x u)) =
          ∑ v : V, if h : G.Reachable u v then
            F (MarkedBiRootedGraphClass.mk (G.induce {w : V | G.Reachable u w})
              (G.connected_induce_setOf_reachable u) ⟨u, Reachable.refl u⟩ ⟨v, h⟩
              (fun w ↦ x w.1)) else 0 := fun u ↦ by
      rw [markedComponent_def, VertexEdgeMarkedRootedGraphClass.ofMarkedRooted_mk,
        outgoingMass_mk, tsum_fintype]
      simp_rw [← MarkedBiRootedGraphClass.mk_def]
      exact sum_subtype_eq_sum_dite (G.Reachable u) fun v h ↦
        F (MarkedBiRootedGraphClass.mk (G.induce {w : V | G.Reachable u w})
          (G.connected_induce_setOf_reachable u) ⟨u, Reachable.refl u⟩ ⟨v, h⟩
          (fun w ↦ x w.1))
    have hin : ∀ v : V,
        incomingMass F (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted
            (G.markedComponent x v)) =
          ∑ u : V, if h : G.Reachable v u then
            F (MarkedBiRootedGraphClass.mk (G.induce {w : V | G.Reachable v w})
              (G.connected_induce_setOf_reachable v) ⟨u, h⟩ ⟨v, Reachable.refl v⟩
              (fun w ↦ x w.1)) else 0 := fun v ↦ by
      rw [markedComponent_def, VertexEdgeMarkedRootedGraphClass.ofMarkedRooted_mk,
        incomingMass_mk, tsum_fintype]
      simp_rw [← MarkedBiRootedGraphClass.mk_def]
      exact sum_subtype_eq_sum_dite (G.Reachable v) fun u h ↦
        F (MarkedBiRootedGraphClass.mk (G.induce {w : V | G.Reachable v w})
          (G.connected_induce_setOf_reachable v) ⟨u, h⟩ ⟨v, Reachable.refl v⟩
          (fun w ↦ x w.1))
    simp_rw [hout, hin]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h : G.Reachable u v
    · simp only [h, ↓reduceDIte, h.symm]
      exact congrArg F (mk_induce_reachable_eq G x h)
    · have h' : ¬ G.Reachable v u := fun hr ↦ h hr.symm
      simp [h, h']

/-- The annealed empirical law `annealedEmpiricalLaw Q hG` of any measurable random finite marked
graph `G : Ω → MarkedFiniteGraphClass X` on a probability space `(Ω, Q)` is unimodular. -/
theorem isUnimodularMeasure_annealedEmpiricalLaw {X : Type u} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {G : Ω → MarkedFiniteGraphClass X} (hG : AEMeasurable G Q) :
    MarkedRootedGraphClass.IsUnimodularMeasure
      (annealedEmpiricalLaw Q hG : Measure (MarkedRootedGraphClass X)) := by
  rw [MarkedRootedGraphClass.isUnimodularMeasure_def]
  refine ⟨inferInstance, fun F hF ↦ ?_⟩
  have hof : Measurable (@VertexEdgeMarkedRootedGraphClass.ofMarkedRooted X) :=
    VertexEdgeMarkedRootedGraphClass.measurable_ofMarkedRooted
  have hK : AEMeasurable (fun ω ↦ (G ω).empiricalMeasure) Q :=
    MarkedFiniteGraphClass.measurable_empiricalMeasure.comp_aemeasurable hG
  rw [coe_annealedEmpiricalLaw]
  change ∫⁻ q, (outgoingMass F ∘ VertexEdgeMarkedRootedGraphClass.ofMarkedRooted) q
        ∂(Q.bind fun ω ↦ (G ω).empiricalMeasure) =
      ∫⁻ q, (incomingMass F ∘ VertexEdgeMarkedRootedGraphClass.ofMarkedRooted) q
        ∂(Q.bind fun ω ↦ (G ω).empiricalMeasure)
  rw [Measure.lintegral_bind hK ((measurable_outgoingMass hF).comp hof).aemeasurable,
    Measure.lintegral_bind hK ((measurable_incomingMass hF).comp hof).aemeasurable]
  exact lintegral_congr fun ω ↦
    ((MarkedRootedGraphClass.isUnimodularMeasure_def _).mp
      (isUnimodularMeasure_empiricalMeasure (G ω))).2 F hF

private lemma ncard_metricBall_le_of_ball {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (o : V) {R D : ℕ} (hD : ∀ u ∈ G.metricBall o R, G.degree u ≤ D) :
    ∀ r ≤ R, (G.metricBall o r).ncard ≤ (D + 1) ^ r := by
  classical
  intro r hr
  induction r with
  | zero => simp
  | succ r ih =>
    have hrR : r ≤ R := Nat.le_of_succ_le hr
    have ih' := ih hrR
    have hfin := G.finite_metricBall o r
    have hsub : G.metricBall o (r + 1) ⊆
        (hfin.toFinset ∪ hfin.toFinset.biUnion fun u ↦ G.neighborFinset u : Finset V) := by
      intro y hy
      obtain ⟨p, hp⟩ := mem_metricBall_iff_exists_walk.mp hy
      cases p with
      | nil =>
        exact Finset.mem_coe.mpr (Finset.mem_union_left _
          (hfin.mem_toFinset.mpr (G.self_mem_metricBall o r)))
      | cons hadj q =>
        have hnp : ¬ (Walk.cons hadj q).Nil := Walk.not_nil_cons
        have hlen : (Walk.cons hadj q).dropLast.length ≤ r := by
          have := Walk.length_dropLast (Walk.cons hadj q)
          omega
        refine Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨(Walk.cons hadj q).penultimate, hfin.mem_toFinset.mpr
            (mem_metricBall_iff_exists_walk.mpr ⟨(Walk.cons hadj q).dropLast, hlen⟩),
          (G.mem_neighborFinset _ _).mpr ((Walk.cons hadj q).adj_penultimate hnp)⟩))
    have hcard : (G.metricBall o (r + 1)).ncard ≤
        hfin.toFinset.card + (hfin.toFinset.biUnion fun u ↦ G.neighborFinset u).card :=
      (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans (by
        rw [Set.ncard_coe_finset]
        exact Finset.card_union_le _ _)
    have hbi : (hfin.toFinset.biUnion fun u ↦ G.neighborFinset u).card ≤
        hfin.toFinset.card * D := by
      calc (hfin.toFinset.biUnion fun u ↦ G.neighborFinset u).card
          ≤ ∑ u ∈ hfin.toFinset, (G.neighborFinset u).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ hfin.toFinset, D := Finset.sum_le_sum fun u hu ↦
            hD u (G.metricBall_mono hrR (hfin.mem_toFinset.mp hu))
        _ = hfin.toFinset.card * D := by simp
    have hfin_eq : hfin.toFinset.card = (G.metricBall o r).ncard := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    calc (G.metricBall o (r + 1)).ncard
        ≤ hfin.toFinset.card + hfin.toFinset.card * D := hcard.trans (Nat.add_le_add_left hbi _)
      _ = (G.metricBall o r).ncard * (D + 1) := by
          rw [hfin_eq, Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ (D + 1) ^ r * (D + 1) := Nat.mul_le_mul_right _ ih'
      _ = (D + 1) ^ (r + 1) := (Nat.pow_succ _ _).symm

private def boundedBiBallSet (X : Type u) (D R : ℕ) : Set (MarkedBiRootedGraphClass X) :=
  {b | ∃ (V : Type) (G : SimpleGraph V) (_ : G.LocallyFinite) (hconn : G.Connected)
      (o₁ o₂ : V) (x : V → X),
      b = MarkedBiRootedGraphClass.mk G hconn o₁ o₂ x ∧ G.edist o₁ o₂ ≤ R ∧
      (∀ u ∈ G.metricBall o₁ R, G.degree u ≤ D) ∧
      (∀ u ∈ G.metricBall o₂ R, G.degree u ≤ D)}

private lemma mem_boundedBiBallSet_mk_iff {X : Type u} {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o₁ o₂ : V) (x : V → X)
    (D R : ℕ) :
    MarkedBiRootedGraphClass.mk G hconn o₁ o₂ x ∈ boundedBiBallSet X D R ↔
      G.edist o₁ o₂ ≤ R ∧ (∀ u ∈ G.metricBall o₁ R, G.degree u ≤ D) ∧
        (∀ u ∈ G.metricBall o₂ R, G.degree u ≤ D) := by
  constructor
  · rintro ⟨V', G', hLF', hconn', o₁', o₂', x', heq, hdist, hdeg1, hdeg2⟩
    let _ : G'.LocallyFinite := hLF'
    rw [MarkedBiRootedGraphClass.mk_def, MarkedBiRootedGraphClass.mk_def] at heq
    obtain ⟨φ, ho1, ho2, _, _⟩ := VertexEdgeMarkedBiRootedGraphClass.mk_eq_iff.mp heq
    refine ⟨?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · rw [← φ.edist_eq, ho1, ho2]; exact hdist
    · have hu' : φ u ∈ G'.metricBall o₁' R := by
        rw [← ho1, ← φ.image_metricBall]; exact Set.mem_image_of_mem φ hu
      rw [← φ.degree_eq u]; exact hdeg1 (φ u) hu'
    · have hu' : φ u ∈ G'.metricBall o₂' R := by
        rw [← ho2, ← φ.image_metricBall]; exact Set.mem_image_of_mem φ hu
      rw [← φ.degree_eq u]; exact hdeg2 (φ u) hu'
  · rintro ⟨hdist, hdeg1, hdeg2⟩
    obtain ⟨S, H, hLF, hc, r₁, r₂, y, eMark, heq⟩ :=
      (MarkedBiRootedGraphClass.mk G hconn o₁ o₂ x).exists_nat_rep
    let _ : H.LocallyFinite := hLF
    have heMark : eMark = fun _ ↦ () := funext fun _ ↦ Subsingleton.elim _ _
    subst heMark
    rw [MarkedBiRootedGraphClass.mk_def] at heq
    dsimp only at heq
    obtain ⟨φ, ho1, ho2, _, _⟩ := VertexEdgeMarkedBiRootedGraphClass.mk_eq_iff.mp heq
    have heq'' : MarkedBiRootedGraphClass.mk G hconn o₁ o₂ x =
        MarkedBiRootedGraphClass.mk H hc r₁ r₂ y := by
      rw [MarkedBiRootedGraphClass.mk_def, MarkedBiRootedGraphClass.mk_def]
      exact heq.symm
    refine ⟨S, H, hLF, hc, r₁, r₂, y, heq'', ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · rw [← φ.edist_eq, ho1, ho2]; exact hdist
    · have hu' : φ u ∈ G.metricBall o₁ R := by
        rw [← ho1, ← φ.image_metricBall]; exact Set.mem_image_of_mem φ hu
      rw [← φ.degree_eq u]; exact hdeg1 (φ u) hu'
    · have hu' : φ u ∈ G.metricBall o₂ R := by
        rw [← ho2, ← φ.image_metricBall]; exact Set.mem_image_of_mem φ hu
      rw [← φ.degree_eq u]; exact hdeg2 (φ u) hu'

private lemma degree_induce_eq_of_neighbor_subset {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] {s : Set V} {u : V} (hu : u ∈ s) (hsub : ∀ w, G.Adj u w → w ∈ s) :
    (G.induce s).degree ⟨u, hu⟩ = G.degree u := by
  classical
  change ((G.induce s).neighborFinset ⟨u, hu⟩).card = (G.neighborFinset u).card
  refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ?_)
  · rw [mem_neighborFinset] at hw ⊢; exact hw
  · rw [mem_neighborFinset] at hw
    exact ⟨⟨w, hsub w hw⟩, (mem_neighborFinset _ _ _).mpr hw, rfl⟩

private lemma deg_ball_le_of_biIso {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {o₁ : V₁} {s₁ : Set V₁}
    {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {o₂ : V₂} {s₂ : Set V₂}
    (φ : G₁.induce s₁ ≃g G₂.induce s₂) {ho₁ : o₁ ∈ s₁} {ho₂ : o₂ ∈ s₂}
    (hr : φ ⟨o₁, ho₁⟩ = ⟨o₂, ho₂⟩) {R D : ℕ}
    (hs₁ : G₁.metricBall o₁ (R + 1) ⊆ s₁) (hs₂ : G₂.metricBall o₂ (R + 1) ⊆ s₂)
    (hD : ∀ u ∈ G₁.metricBall o₁ R, G₁.degree u ≤ D) :
    ∀ u ∈ G₂.metricBall o₂ R, G₂.degree u ≤ D := by
  intro u₂ hu₂
  have hs₁R : G₁.metricBall o₁ R ⊆ s₁ := (G₁.metricBall_mono (Nat.le_succ R)).trans hs₁
  have hs₂R : G₂.metricBall o₂ R ⊆ s₂ := (G₂.metricBall_mono (Nat.le_succ R)).trans hs₂
  let u₂_sub : s₂ := ⟨u₂, hs₂R hu₂⟩
  let u₁ := φ.symm u₂_sub
  have hu₁ : u₁.1 ∈ G₁.metricBall o₁ R := by
    have hi := (edist_induce_le_iff_mem_metricBall hs₂R u₂_sub).mpr hu₂
    change (G₂.induce s₂).edist ⟨o₂, ho₂⟩ u₂_sub ≤ R at hi
    rw [← φ.symm.edist_eq, (RelIso.symm_apply_eq φ).mpr hr.symm] at hi
    exact (edist_induce_le_iff_mem_metricBall hs₁R u₁).mp hi
  have hsub₁ : ∀ w, G₁.Adj u₁.1 w → w ∈ s₁ := fun w hw ↦ hs₁ (G₁.adj_mem_metricBall_succ hu₁ hw)
  have hsub₂ : ∀ w, G₂.Adj u₂ w → w ∈ s₂ := fun w hw ↦ hs₂ (G₂.adj_mem_metricBall_succ hu₂ hw)
  rw [← degree_induce_eq_of_neighbor_subset G₂ (hs₂R hu₂) hsub₂]
  change (G₂.induce s₂).degree u₂_sub ≤ D
  rw [← φ.symm.degree_eq u₂_sub]
  change (G₁.induce s₁).degree u₁ ≤ D
  rw [degree_induce_eq_of_neighbor_subset G₁ u₁.2 hsub₁]
  exact hD u₁.1 hu₁

private lemma approxBiBallIso_mem_boundedBiBallSet_iff {X : Type u} [PseudoMetricSpace X]
    {b b' : MarkedBiRootedGraphClass X} {D R : ℕ}
    (h : b'.ApproxBiBallIso b (R + 1) 1) :
    b' ∈ boundedBiBallSet X D R ↔ b ∈ boundedBiBallSet X D R := by
  induction b using VertexEdgeMarkedBiRootedGraphClass.ind with
  | _ V G hc o₁ o₂ x y =>
    induction b' using VertexEdgeMarkedBiRootedGraphClass.ind with
    | _ V' G' hc' o₁' o₂' x' y' =>
      have hy : y = fun _ ↦ () := funext fun _ ↦ Subsingleton.elim _ _
      have hy' : y' = fun _ ↦ () := funext fun _ ↦ Subsingleton.elim _ _
      subst hy; subst hy'
      obtain ⟨φ, hr1, hr2, _, _⟩ :=
        (VertexEdgeMarkedBiRootedGraphClass.approxBiBallIso_mk_iff zero_lt_one).mp h
      simp only [← MarkedBiRootedGraphClass.mk_def]
      rw [mem_boundedBiBallSet_mk_iff, mem_boundedBiBallSet_mk_iff]
      have hs1' : G'.metricBall o₁' R ⊆ G'.biBallSet o₁' o₂' (R + 1) :=
        (G'.metricBall_mono (Nat.le_succ R)).trans (G'.metricBall_subset_biBallSet_left o₁' o₂' _)
      have hs1 : G.metricBall o₁ R ⊆ G.biBallSet o₁ o₂ (R + 1) :=
        (G.metricBall_mono (Nat.le_succ R)).trans (G.metricBall_subset_biBallSet_left o₁ o₂ _)
      have heq_dist : G'.edist o₁' o₂' ≤ R ↔ G.edist o₁ o₂ ≤ R := by
        constructor
        · intro h1
          have hi := (edist_induce_le_iff_mem_metricBall hs1'
            ⟨o₂', mem_biBallSet_iff.mpr (Or.inr (G'.self_mem_metricBall o₂' (R + 1)))⟩).mpr
            (mem_metricBall_iff.mpr h1)
          change (G'.induce (G'.biBallSet o₁' o₂' (R + 1))).edist _ _ ≤ R at hi
          rw [← φ.edist_eq, hr1, hr2] at hi
          exact mem_metricBall_iff.mp ((edist_induce_le_iff_mem_metricBall hs1 _).mp hi)
        · intro h2
          have hi := (edist_induce_le_iff_mem_metricBall hs1
            ⟨o₂, mem_biBallSet_iff.mpr (Or.inr (G.self_mem_metricBall o₂ (R + 1)))⟩).mpr
            (mem_metricBall_iff.mpr h2)
          change (G.induce (G.biBallSet o₁ o₂ (R + 1))).edist _ _ ≤ R at hi
          rw [← φ.symm.edist_eq, (RelIso.symm_apply_eq φ).mpr hr1.symm,
            (RelIso.symm_apply_eq φ).mpr hr2.symm] at hi
          exact mem_metricBall_iff.mp ((edist_induce_le_iff_mem_metricBall hs1' _).mp hi)
      have heq_deg1 :
          (∀ u' ∈ G'.metricBall o₁' R, G'.degree u' ≤ D) ↔
            ∀ u ∈ G.metricBall o₁ R, G.degree u ≤ D :=
        ⟨fun h' ↦ deg_ball_le_of_biIso φ hr1
            (G'.metricBall_subset_biBallSet_left _ _ _) (G.metricBall_subset_biBallSet_left _ _ _)
            h',
          fun h0 ↦ deg_ball_le_of_biIso φ.symm ((RelIso.symm_apply_eq φ).mpr hr1.symm)
            (G.metricBall_subset_biBallSet_left _ _ _) (G'.metricBall_subset_biBallSet_left _ _ _)
            h0⟩
      have heq_deg2 :
          (∀ u' ∈ G'.metricBall o₂' R, G'.degree u' ≤ D) ↔
            ∀ u ∈ G.metricBall o₂ R, G.degree u ≤ D :=
        ⟨fun h' ↦ deg_ball_le_of_biIso φ hr2
            (G'.metricBall_subset_biBallSet_right _ _ _)
            (G.metricBall_subset_biBallSet_right _ _ _) h',
          fun h0 ↦ deg_ball_le_of_biIso φ.symm ((RelIso.symm_apply_eq φ).mpr hr2.symm)
            (G.metricBall_subset_biBallSet_right _ _ _)
            (G'.metricBall_subset_biBallSet_right _ _ _) h0⟩
      exact and_congr heq_dist (and_congr heq_deg1 heq_deg2)

private lemma isClopen_boundedBiBallSet {X : Type u} [PseudoMetricSpace X] (D R : ℕ) :
    IsClopen (boundedBiBallSet X D R) := by
  have hopen : IsOpen (boundedBiBallSet X D R) :=
    VertexEdgeMarkedBiRootedGraphClass.isOpen_iff_forall_exists_approxBiBallIso.mpr
      fun b hb ↦ ⟨R + 1, 1, zero_lt_one, fun b' h' ↦
        (approxBiBallIso_mem_boundedBiBallSet_iff h').mpr hb⟩
  have hclosed : IsClosed (boundedBiBallSet X D R) := by
    rw [← isOpen_compl_iff,
      VertexEdgeMarkedBiRootedGraphClass.isOpen_iff_forall_exists_approxBiBallIso]
    intro b hb
    exact ⟨R + 1, 1, zero_lt_one, fun b' h' hb' ↦
      hb ((approxBiBallIso_mem_boundedBiBallSet_iff h').mp hb')⟩
  exact ⟨hclosed, hopen⟩

private lemma swapRoots_mem_boundedBiBallSet_iff {X : Type u} (b : MarkedBiRootedGraphClass X)
    (D R : ℕ) :
    b.swapRoots ∈ boundedBiBallSet X D R ↔ b ∈ boundedBiBallSet X D R := by
  induction b using VertexEdgeMarkedBiRootedGraphClass.ind with
  | _ V G hc o₁ o₂ x y =>
    have hy : y = fun _ ↦ () := funext fun _ ↦ Subsingleton.elim _ _
    subst hy
    rw [VertexEdgeMarkedBiRootedGraphClass.swapRoots_mk]
    simp only [← MarkedBiRootedGraphClass.mk_def]
    rw [mem_boundedBiBallSet_mk_iff, mem_boundedBiBallSet_mk_iff, G.edist_comm]
    tauto

private lemma outgoingMass_boundedBiBallSet_mk {X : Type u} {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V) (x : V → X)
    (D R : ℕ) (f : MarkedBiRootedGraphClass X → ℝ≥0∞) :
    outgoingMass ((boundedBiBallSet X D R).indicator f)
        (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted
          (MarkedRootedGraphClass.mk G hconn o x)) =
      ∑ v ∈ (G.finite_metricBall o R).toFinset,
        (boundedBiBallSet X D R).indicator f (MarkedBiRootedGraphClass.mk G hconn o v x) := by
  rw [VertexEdgeMarkedRootedGraphClass.ofMarkedRooted_mk, outgoingMass_mk]
  simp_rw [← MarkedBiRootedGraphClass.mk_def]
  refine tsum_eq_sum fun v hv ↦ ?_
  rw [Set.Finite.mem_toFinset, mem_metricBall_iff] at hv
  refine Set.indicator_of_notMem (fun hmem ↦ hv ?_) _
  exact ((mem_boundedBiBallSet_mk_iff G hconn o v x D R).mp hmem).1

private lemma outgoingMass_boundedBiBallSet_toReal_mk {X : Type u} {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V) (x : V → X)
    (D R : ℕ) {f : MarkedBiRootedGraphClass X → ℝ} (hf0 : ∀ b, 0 ≤ f b) :
    (outgoingMass ((boundedBiBallSet X D R).indicator (ENNReal.ofReal ∘ f))
        (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted
          (MarkedRootedGraphClass.mk G hconn o x))).toReal =
      ∑ v ∈ (G.finite_metricBall o R).toFinset,
        (boundedBiBallSet X D R).indicator f (MarkedBiRootedGraphClass.mk G hconn o v x) := by
  classical
  rw [outgoingMass_boundedBiBallSet_mk, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [MarkedBiRootedGraphClass.mk_def]
    by_cases hv : VertexEdgeMarkedBiRootedGraphClass.mk G hconn o v x (fun _ ↦ ()) ∈
        boundedBiBallSet X D R
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, Function.comp_apply,
        ENNReal.toReal_ofReal (hf0 _)]
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, ENNReal.toReal_zero]
  · intro v _
    simp only [MarkedBiRootedGraphClass.mk_def]
    by_cases hv : VertexEdgeMarkedBiRootedGraphClass.mk G hconn o v x (fun _ ↦ ()) ∈
        boundedBiBallSet X D R
    · rw [Set.indicator_of_mem hv, Function.comp_apply]
      exact ENNReal.ofReal_ne_top
    · rw [Set.indicator_of_notMem hv]
      simp

private lemma outgoingMass_boundedBiBallSet_le {X : Type u} (D R : ℕ)
    {f : MarkedBiRootedGraphClass X → ℝ≥0∞} {C : ℝ≥0∞} (hfC : ∀ b, f b ≤ C)
    (q : MarkedRootedGraphClass X) :
    outgoingMass ((boundedBiBallSet X D R).indicator f)
      (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) ≤ ((D + 1) ^ R : ℝ≥0∞) * C := by
  induction q using MarkedRootedGraphClass.ind with | _ V G hconn o x =>
    rw [outgoingMass_boundedBiBallSet_mk]
    by_cases hne : ∃ v ∈ (G.finite_metricBall o R).toFinset,
        MarkedBiRootedGraphClass.mk G hconn o v x ∈ boundedBiBallSet X D R
    · obtain ⟨v, _, hv⟩ := hne
      have hdeg := ((mem_boundedBiBallSet_mk_iff G hconn o v x D R).mp hv).2.1
      have hcard : ((G.finite_metricBall o R).toFinset.card : ℝ≥0∞) ≤ ((D + 1) ^ R : ℝ≥0∞) := by
        have hnc : (G.finite_metricBall o R).toFinset.card ≤ (D + 1) ^ R := by
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
          exact ncard_metricBall_le_of_ball G o hdeg R le_rfl
        exact_mod_cast hnc
      calc ∑ v ∈ (G.finite_metricBall o R).toFinset,
            (boundedBiBallSet X D R).indicator f (MarkedBiRootedGraphClass.mk G hconn o v x)
          ≤ ∑ _ ∈ (G.finite_metricBall o R).toFinset, C :=
            Finset.sum_le_sum fun w _ ↦ Set.indicator_le (fun _ _ ↦ hfC _) _
        _ = ((G.finite_metricBall o R).toFinset.card : ℝ≥0∞) * C := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((D + 1) ^ R : ℝ≥0∞) * C := by gcongr
    · push Not at hne
      rw [Finset.sum_eq_zero fun v hv ↦ Set.indicator_of_notMem (hne v hv) _]
      simp

private lemma approxBiBallIso_of_rooted_sup {X : Type u} [PseudoMetricSpace X]
    {V V' : Type*} {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected) {o v : V}
    {x : V → X} {G' : SimpleGraph V'} [G'.LocallyFinite] (hconn' : G'.Connected) {o' : V'}
    {x' : V' → X} {R k K : ℕ} {δ : ℝ} (hvR : v ∈ G.metricBall o R) (hk : R + k ≤ K)
    (hδ_pos : 0 < δ)
    (φ : G'.induce (G'.metricBall o' K) ≃g G.induce (G.metricBall o K))
    (hr : φ ⟨o', G'.self_mem_metricBall o' K⟩ = ⟨o, G.self_mem_metricBall o K⟩)
    (hdv : ∀ u : G'.metricBall o' K, Dist.dist (x' u.1) (x (φ u).1) < min δ 1) :
    let hvK : v ∈ G.metricBall o K := G.metricBall_mono (by omega) hvR
    let w : G'.metricBall o' K := φ.symm ⟨v, hvK⟩
    w.1 ∈ G'.metricBall o' R ∧
      (MarkedBiRootedGraphClass.mk G' hconn' o' w.1 x').ApproxBiBallIso
        (MarkedBiRootedGraphClass.mk G hconn o v x) k δ := by
  intro hvK w
  have hRK : R ≤ K := by omega
  have hkK : k ≤ K := by omega
  have hr_symm : φ.symm ⟨o, G.self_mem_metricBall o K⟩ = ⟨o', G'.self_mem_metricBall o' K⟩ :=
    (RelIso.symm_apply_eq φ).mpr hr.symm
  have hwR : w.1 ∈ G'.metricBall o' R := by
    have hd := (edist_induce_le_iff_mem_metricBall (G.metricBall_mono hRK) ⟨v, hvK⟩).mpr hvR
    change (G.induce (G.metricBall o K)).edist ⟨o, G.self_mem_metricBall o K⟩ ⟨v, hvK⟩ ≤ R at hd
    rw [← φ.symm.edist_eq, hr_symm] at hd
    exact (edist_induce_le_iff_mem_metricBall (G'.metricBall_mono hRK) w).mp hd
  refine ⟨hwR, ?_⟩
  have h1o : G'.metricBall o' k ⊆ G'.metricBall o' K := G'.metricBall_mono hkK
  have h2o : G.metricBall o k ⊆ G.metricBall o K := G.metricBall_mono hkK
  have h1v : G'.metricBall w.1 k ⊆ G'.metricBall o' K := fun u hu ↦ by
    rw [mem_metricBall_iff] at hwR hu ⊢
    calc G'.edist o' u ≤ G'.edist o' w.1 + G'.edist w.1 u := G'.edist_triangle
      _ ≤ (R : ℕ∞) + (k : ℕ∞) := add_le_add hwR hu
      _ = ((R + k : ℕ) : ℕ∞) := (Nat.cast_add R k).symm
      _ ≤ (K : ℕ∞) := Nat.cast_le.mpr hk
  have h2v : G.metricBall v k ⊆ G.metricBall o K := fun u hu ↦ by
    rw [mem_metricBall_iff] at hvR hu ⊢
    calc G.edist o u ≤ G.edist o v + G.edist v u := G.edist_triangle
      _ ≤ (R : ℕ∞) + (k : ℕ∞) := add_le_add hvR hu
      _ = ((R + k : ℕ) : ℕ∞) := (Nat.cast_add R k).symm
      _ ≤ (K : ℕ∞) := Nat.cast_le.mpr hk
  have h1sub : G'.biBallSet o' w.1 k ⊆ G'.metricBall o' K := fun u hu ↦
    (mem_biBallSet_iff.mp hu).elim (fun h ↦ h1o h) (fun h ↦ h1v h)
  have h2sub : G.biBallSet o v k ⊆ G.metricBall o K := fun u hu ↦
    (mem_biBallSet_iff.mp hu).elim (fun h ↦ h2o h) (fun h ↦ h2v h)
  have hmap1 : ∀ u : G'.biBallSet o' w.1 k, (φ ⟨u.1, h1sub u.2⟩).1 ∈ G.biBallSet o v k :=
    fun u ↦ by
      rcases mem_biBallSet_iff.mp u.2 with huo | huv
      · refine mem_biBallSet_iff.mpr (Or.inl ?_)
        have hd := (edist_induce_le_iff_mem_metricBall h1o ⟨u.1, h1o huo⟩).mpr huo
        change (G'.induce (G'.metricBall o' K)).edist
          ⟨o', G'.self_mem_metricBall o' K⟩ ⟨u.1, h1sub u.2⟩ ≤ k at hd
        rw [← φ.edist_eq, hr] at hd
        exact (edist_induce_le_iff_mem_metricBall h2o _).mp hd
      · refine mem_biBallSet_iff.mpr (Or.inr ?_)
        have hd := (edist_induce_le_iff_mem_metricBall h1v ⟨u.1, h1v huv⟩).mpr huv
        change (G'.induce (G'.metricBall o' K)).edist w ⟨u.1, h1sub u.2⟩ ≤ k at hd
        rw [← φ.edist_eq, RelIso.apply_symm_apply] at hd
        exact (edist_induce_le_iff_mem_metricBall h2v _).mp hd
  have hmap2 : ∀ z : G.biBallSet o v k, (φ.symm ⟨z.1, h2sub z.2⟩).1 ∈ G'.biBallSet o' w.1 k :=
    fun z ↦ by
      rcases mem_biBallSet_iff.mp z.2 with hzo | hzv
      · refine mem_biBallSet_iff.mpr (Or.inl ?_)
        have hd := (edist_induce_le_iff_mem_metricBall h2o ⟨z.1, h2o hzo⟩).mpr hzo
        change (G.induce (G.metricBall o K)).edist
          ⟨o, G.self_mem_metricBall o K⟩ ⟨z.1, h2sub z.2⟩ ≤ k at hd
        rw [← φ.symm.edist_eq, hr_symm] at hd
        exact (edist_induce_le_iff_mem_metricBall h1o _).mp hd
      · refine mem_biBallSet_iff.mpr (Or.inr ?_)
        have hd := (edist_induce_le_iff_mem_metricBall h2v ⟨z.1, h2v hzv⟩).mpr hzv
        change (G.induce (G.metricBall o K)).edist ⟨v, hvK⟩ ⟨z.1, h2sub z.2⟩ ≤ k at hd
        rw [← φ.symm.edist_eq] at hd
        exact (edist_induce_le_iff_mem_metricBall h1v _).mp hd
  let ψ : G'.induce (G'.biBallSet o' w.1 k) ≃g G.induce (G.biBallSet o v k) :=
    { toFun := fun u ↦ ⟨(φ ⟨u.1, h1sub u.2⟩).1, hmap1 u⟩
      invFun := fun z ↦ ⟨(φ.symm ⟨z.1, h2sub z.2⟩).1, hmap2 z⟩
      left_inv := fun u ↦ Subtype.ext <| by
        change (φ.symm ⟨(φ ⟨u.1, h1sub u.2⟩).1, _⟩).1 = u.1
        rw [show (⟨(φ ⟨u.1, h1sub u.2⟩).1, _⟩ : G.metricBall o K) = φ ⟨u.1, h1sub u.2⟩ from
          Subtype.ext rfl, RelIso.symm_apply_apply],
      right_inv := fun z ↦ Subtype.ext <| by
        change (φ ⟨(φ.symm ⟨z.1, h2sub z.2⟩).1, _⟩).1 = z.1
        rw [show (⟨(φ.symm ⟨z.1, h2sub z.2⟩).1, _⟩ : G'.metricBall o' K) =
          φ.symm ⟨z.1, h2sub z.2⟩ from Subtype.ext rfl, RelIso.apply_symm_apply],
      map_rel_iff' := @fun a b ↦ φ.map_rel_iff' (a := ⟨a.1, h1sub a.2⟩) (b := ⟨b.1, h1sub b.2⟩) }
  rw [MarkedBiRootedGraphClass.mk_def, MarkedBiRootedGraphClass.mk_def]
  refine (VertexEdgeMarkedBiRootedGraphClass.approxBiBallIso_mk_iff hδ_pos).mpr
    ⟨ψ, Subtype.ext <| by change (φ ⟨o', _⟩).1 = o; exact congrArg Subtype.val hr,
      Subtype.ext <| by
        change (φ ⟨w.1, _⟩).1 = v
        rw [show (⟨w.1, h1sub (mem_biBallSet_iff.mpr (Or.inr (G'.self_mem_metricBall w.1 k)))⟩ :
            G'.metricBall o' K) = w from Subtype.ext rfl, RelIso.apply_symm_apply],
      fun u ↦ hdv ⟨u.1, h1sub u.2⟩,
      fun _ _ _ ↦ by
        rw [show Dist.dist () () = (0 : ℝ) from _root_.dist_self ()]
        exact lt_min hδ_pos zero_lt_one⟩

private noncomputable def outgoingBoundedBCF {X : Type u} [PseudoMetricSpace X] (D R : ℕ)
    (f : MarkedBiRootedGraphClass X →ᵇ ℝ) (hf0 : ∀ b, 0 ≤ f b) :
    MarkedRootedGraphClass X →ᵇ ℝ where
  toFun q := (outgoingMass ((boundedBiBallSet X D R).indicator (ENNReal.ofReal ∘ f))
    (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)).toReal
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro q
    induction q using MarkedRootedGraphClass.ind with | _ V G hconn o x =>
      classical
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨B, hB⟩ : ∃ B : Finset V, B = (G.finite_metricBall o R).toFinset := ⟨_, rfl⟩
      have hoB : o ∈ B :=
        hB ▸ (G.finite_metricBall o R).mem_toFinset.mpr (G.self_mem_metricBall o R)
      have hex : ∀ v : B, ∃ (k₀ : ℕ) (η : ℝ), 0 < η ∧
          ∀ b', b'.ApproxBiBallIso (MarkedBiRootedGraphClass.mk G hconn o v.1 x) k₀ η →
            |f b' - f (MarkedBiRootedGraphClass.mk G hconn o v.1 x)| < ε / (B.card + 1) :=
        fun v ↦ by
          have hopen : IsOpen (f ⁻¹' Metric.ball
              (f (MarkedBiRootedGraphClass.mk G hconn o v.1 x)) (ε / (B.card + 1))) :=
            Metric.isOpen_ball.preimage f.continuous
          obtain ⟨k₀, η, hη, hball⟩ :=
            VertexEdgeMarkedBiRootedGraphClass.isOpen_iff_forall_exists_approxBiBallIso.mp hopen
              (MarkedBiRootedGraphClass.mk G hconn o v.1 x) (Metric.mem_ball_self (by positivity))
          exact ⟨k₀, η, hη, fun b' hb' ↦ Real.dist_eq _ _ ▸ Metric.mem_ball.mp (hball b' hb')⟩
      let k₁ : B → ℕ := fun v ↦ (hex v).choose
      let η : B → ℝ := fun v ↦ (hex v).choose_spec.choose
      have hη_pos : ∀ v : B, 0 < η v := fun v ↦ (hex v).choose_spec.choose_spec.1
      have hη_bd : ∀ v : B, ∀ b',
          b'.ApproxBiBallIso (MarkedBiRootedGraphClass.mk G hconn o v.1 x) (k₁ v) (η v) →
          |f b' - f (MarkedBiRootedGraphClass.mk G hconn o v.1 x)| < ε / (B.card + 1) :=
        fun v ↦ (hex v).choose_spec.choose_spec.2
      let k : B → ℕ := fun v ↦ max (k₁ v) (R + 1)
      let δv : B → ℝ := fun v ↦ min (η v) 1
      have hδv_pos : ∀ v : B, 0 < δv v := fun v ↦ lt_min (hη_pos v) zero_lt_one
      have huniv : (Finset.univ : Finset B).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨o, hoB⟩⟩
      obtain ⟨K, hK⟩ : ∃ K : ℕ, K = R + Finset.univ.sup k := ⟨_, rfl⟩
      obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = Finset.univ.inf' huniv δv := ⟨_, rfl⟩
      have hδ_pos : 0 < δ := hδ ▸ (Finset.lt_inf'_iff huniv).mpr fun v _ ↦ hδv_pos v
      refine ⟨(2 : ℝ)⁻¹ ^ (K + 1) * min δ 1, mul_pos (by positivity) (lt_min hδ_pos zero_lt_one),
        fun {q'} hq' ↦ ?_⟩
      have hq'disc : q'.ballDiscrepancy (MarkedRootedGraphClass.mk G hconn o x) (K + 1) <
          min δ 1 := (mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (K + 1))).mp
        ((q'.mul_ballDiscrepancy_le_dist _ K).trans_lt hq')
      have hq'approx : q'.ApproxBallIso (MarkedRootedGraphClass.mk G hconn o x) K (min δ 1) :=
        (MarkedRootedGraphClass.ballDiscrepancy_lt_iff _ _ K (min_le_right _ _)).mp
          ((q'.ballDiscrepancy_mono _ (Nat.le_succ K)).trans_lt hq'disc)
      induction q' using MarkedRootedGraphClass.ind with | _ V' G' hconn' o' x' =>
        obtain ⟨φ, hrφ, hdv⟩ := MarkedRootedGraphClass.approxBallIso_mk_iff.mp hq'approx
        rw [Real.dist_eq, outgoingMass_boundedBiBallSet_toReal_mk G' hconn' o' x' D R hf0,
          outgoingMass_boundedBiBallSet_toReal_mk G hconn o x D R hf0, ← hB]
        obtain ⟨B', hB'⟩ : ∃ B' : Finset V', B' = (G'.finite_metricBall o' R).toFinset := ⟨_, rfl⟩
        rw [← hB']
        let g : V → V' := fun v ↦ if hv : v ∈ G.metricBall o K then (φ.symm ⟨v, hv⟩).1 else o'
        have hRK : R ≤ K := hK ▸ Nat.le_add_right R _
        have hbij : ∑ w ∈ B', (boundedBiBallSet X D R).indicator f
              (MarkedBiRootedGraphClass.mk G' hconn' o' w x') =
            ∑ v ∈ B, (boundedBiBallSet X D R).indicator f
              (MarkedBiRootedGraphClass.mk G' hconn' o' (g v) x') := by
          refine (Finset.sum_bij (fun v _ ↦ g v) (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_)
            (fun w hw ↦ ?_) (fun _ _ ↦ rfl)).symm
          · have hvR : v ∈ G.metricBall o R :=
              (G.finite_metricBall o R).mem_toFinset.mp (hB ▸ hv)
            have hvK : v ∈ G.metricBall o K := G.metricBall_mono hRK hvR
            have hle : R + (R + 1) ≤ K :=
              (Nat.add_le_add_left ((le_max_right (k₁ ⟨v, hv⟩) (R + 1)).trans
                (Finset.le_sup (f := k) (Finset.mem_univ (⟨v, hv⟩ : B)))) R).trans_eq hK.symm
            have hmem := (approxBiBallIso_of_rooted_sup (k := R + 1) (δ := (1 : ℝ)) hconn hconn'
              hvR hle zero_lt_one φ hrφ (fun u ↦ (hdv u).trans_le
                ((min_le_right δ 1).trans_eq (min_self 1).symm))).1
            simpa only [g, hvK, ↓reduceDIte, hB', Set.Finite.mem_toFinset] using hmem
          · have hv₁K : v₁ ∈ G.metricBall o K := G.metricBall_mono hRK
              ((G.finite_metricBall o R).mem_toFinset.mp (hB ▸ hv₁))
            have hv₂K : v₂ ∈ G.metricBall o K := G.metricBall_mono hRK
              ((G.finite_metricBall o R).mem_toFinset.mp (hB ▸ hv₂))
            dsimp only [g] at heq
            simp only [hv₁K, hv₂K, ↓reduceDIte] at heq
            exact congrArg Subtype.val (φ.symm.injective (Subtype.ext heq))
          · have hwR : w ∈ G'.metricBall o' R :=
              (G'.finite_metricBall o' R).mem_toFinset.mp (hB' ▸ hw)
            have hwK : w ∈ G'.metricBall o' K := G'.metricBall_mono hRK hwR
            let v_sub := φ ⟨w, hwK⟩
            have hvR : v_sub.1 ∈ G.metricBall o R := by
              have hd := (edist_induce_le_iff_mem_metricBall
                (G'.metricBall_mono hRK) ⟨w, hwK⟩).mpr hwR
              change (G'.induce (G'.metricBall o' K)).edist _ _ ≤ R at hd
              rw [← φ.edist_eq, hrφ] at hd
              exact (edist_induce_le_iff_mem_metricBall
                (G.metricBall_mono hRK) v_sub).mp hd
            refine ⟨v_sub.1, hB ▸ (G.finite_metricBall o R).mem_toFinset.mpr hvR, ?_⟩
            have hvK : v_sub.1 ∈ G.metricBall o K := G.metricBall_mono hRK hvR
            dsimp only [g]
            simp only [hvK, ↓reduceDIte]
            change (φ.symm v_sub).1 = w
            rw [RelIso.symm_apply_apply]
        rw [hbij, ← Finset.sum_sub_distrib]
        have hterm : ∀ v ∈ B,
            |(boundedBiBallSet X D R).indicator f
                (MarkedBiRootedGraphClass.mk G' hconn' o' (g v) x') -
              (boundedBiBallSet X D R).indicator f
                (MarkedBiRootedGraphClass.mk G hconn o v x)| < ε / (B.card + 1) := by
          intro v hv
          have hvR : v ∈ G.metricBall o R :=
            (G.finite_metricBall o R).mem_toFinset.mp (hB ▸ hv)
          have hvK : v ∈ G.metricBall o K := G.metricBall_mono hRK hvR
          have hgv : g v = (φ.symm ⟨v, hvK⟩).1 := by simp only [g, hvK, ↓reduceDIte]
          have hle1 : R + (R + 1) ≤ K :=
            (Nat.add_le_add_left ((le_max_right (k₁ ⟨v, hv⟩) (R + 1)).trans
              (Finset.le_sup (f := k) (Finset.mem_univ (⟨v, hv⟩ : B)))) R).trans_eq hK.symm
          have hsupR1 := approxBiBallIso_of_rooted_sup (k := R + 1) (δ := (1 : ℝ)) hconn hconn'
            hvR hle1 zero_lt_one φ hrφ (fun u ↦ (hdv u).trans_le
              ((min_le_right δ 1).trans_eq (min_self 1).symm))
          have hle2 : R + k₁ ⟨v, hv⟩ ≤ K :=
            (Nat.add_le_add_left ((le_max_left (k₁ ⟨v, hv⟩) (R + 1)).trans
              (Finset.le_sup (f := k) (Finset.mem_univ (⟨v, hv⟩ : B)))) R).trans_eq hK.symm
          have hsup_k1 := approxBiBallIso_of_rooted_sup (k := k₁ ⟨v, hv⟩) (δ := η ⟨v, hv⟩)
            hconn hconn' hvR hle2 (hη_pos ⟨v, hv⟩) φ hrφ (fun u ↦ (hdv u).trans_le
              ((min_le_left _ _).trans (hδ.symm ▸ Finset.inf'_le δv (Finset.mem_univ ⟨v, hv⟩))))
          dsimp only at hsupR1 hsup_k1
          rw [← hgv] at hsupR1 hsup_k1
          let b' := MarkedBiRootedGraphClass.mk G' hconn' o' (g v) x'
          let b := MarkedBiRootedGraphClass.mk G hconn o v x
          have hmem_iff := approxBiBallIso_mem_boundedBiBallSet_iff (D := D) hsupR1.2
          by_cases hb : b ∈ boundedBiBallSet X D R
          · have hb' : b' ∈ boundedBiBallSet X D R := hmem_iff.mpr hb
            change |(boundedBiBallSet X D R).indicator f b' -
              (boundedBiBallSet X D R).indicator f b| < _
            simp only [Set.indicator_of_mem hb', Set.indicator_of_mem hb]
            exact hη_bd ⟨v, hv⟩ b' hsup_k1.2
          · have hb' : b' ∉ boundedBiBallSet X D R := fun h ↦ hb (hmem_iff.mp h)
            change |(boundedBiBallSet X D R).indicator f b' -
              (boundedBiBallSet X D R).indicator f b| < _
            simp only [Set.indicator_of_notMem hb', Set.indicator_of_notMem hb,
              sub_self, abs_zero]
            positivity
        calc |∑ v ∈ B, _|
            ≤ ∑ v ∈ B, |(boundedBiBallSet X D R).indicator f
                (MarkedBiRootedGraphClass.mk G' hconn' o' (g v) x') -
              (boundedBiBallSet X D R).indicator f
                (MarkedBiRootedGraphClass.mk G hconn o v x)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ B, (ε / (B.card + 1)) := Finset.sum_le_sum fun v hv ↦ (hterm v hv).le
          _ = (B.card : ℝ) * (ε / (B.card + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ < ((B.card : ℝ) + 1) * (ε / (B.card + 1)) :=
              mul_lt_mul_of_pos_right (lt_add_one (B.card : ℝ)) (by positivity)
          _ = ε := by field_simp
  map_bounded' := by
    refine ⟨2 * (((D + 1 : ℝ) ^ R) * ‖f‖), fun q₁ q₂ ↦ ?_⟩
    have hbd : ∀ q : MarkedRootedGraphClass X,
        |(outgoingMass ((boundedBiBallSet X D R).indicator (ENNReal.ofReal ∘ f))
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)).toReal| ≤
          ((D + 1 : ℝ) ^ R) * ‖f‖ := fun q ↦ by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      have hle := outgoingMass_boundedBiBallSet_le D R (C := ENNReal.ofReal ‖f‖)
        (fun b ↦ ENNReal.ofReal_le_ofReal
          ((le_abs_self (f b)).trans (Real.norm_eq_abs (f b) ▸ f.norm_coe_le_norm b)))
        q
      have hne_top : (((D + 1 : ℝ≥0∞) ^ R) * ENNReal.ofReal ‖f‖) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) ENNReal.ofReal_ne_top
      have hr := ENNReal.toReal_mono hne_top hle
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_add (ENNReal.natCast_ne_top D) ENNReal.one_ne_top,
        ENNReal.toReal_natCast, ENNReal.toReal_one, ENNReal.toReal_ofReal (norm_nonneg f)] at hr
      exact hr
    rw [Real.dist_eq]
    calc |_ - _| ≤ |_| + |_| := abs_sub _ _
      _ ≤ ((D + 1 : ℝ) ^ R) * ‖f‖ + ((D + 1 : ℝ) ^ R) * ‖f‖ := add_le_add (hbd q₁) (hbd q₂)
      _ = 2 * (((D + 1 : ℝ) ^ R) * ‖f‖) := by ring

private lemma outgoingBoundedBCF_apply {X : Type u} [PseudoMetricSpace X] (D R : ℕ)
    (f : MarkedBiRootedGraphClass X →ᵇ ℝ) (hf0 : ∀ b, 0 ≤ f b) (q : MarkedRootedGraphClass X) :
    outgoingBoundedBCF D R f hf0 q =
      (outgoingMass ((boundedBiBallSet X D R).indicator (ENNReal.ofReal ∘ f))
        (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)).toReal := rfl

private lemma outgoingMass_mono {X : Type u} {Y : Type w}
    {f g : VertexEdgeMarkedBiRootedGraphClass X Y → ℝ≥0∞} (h : ∀ b, f b ≤ g b)
    (q : VertexEdgeMarkedRootedGraphClass X Y) :
    outgoingMass f q ≤ outgoingMass g q := by
  induction q using VertexEdgeMarkedRootedGraphClass.ind with | _ V G hconn o x y =>
    simp only [outgoingMass_mk]
    exact tsum_le_tsum fun v ↦ h _

private lemma incomingMass_mono {X : Type u} {Y : Type w}
    {f g : VertexEdgeMarkedBiRootedGraphClass X Y → ℝ≥0∞} (h : ∀ b, f b ≤ g b)
    (q : VertexEdgeMarkedRootedGraphClass X Y) :
    incomingMass f q ≤ incomingMass g q := by
  simp only [incomingMass_def]
  exact outgoingMass_mono (fun b ↦ h _) q

private lemma iSup_add_iSup_of_monotone {a b : ℕ → ℝ≥0∞} (ha : Monotone a) (hb : Monotone b) :
    (⨆ n, a n) + (⨆ n, b n) = ⨆ n, (a n + b n) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ add_le_add (le_iSup a n) (le_iSup b n))
  rw [ENNReal.iSup_add]
  refine iSup_le fun m ↦ ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun n ↦ ?_
  exact (add_le_add (ha (le_max_left m n)) (hb (le_max_right m n))).trans
    (le_iSup (fun k ↦ a k + b k) (max m n))

private lemma outgoingMass_iSup_of_monotone {X : Type u} {Y : Type w}
    {f : ℕ → VertexEdgeMarkedBiRootedGraphClass X Y → ℝ≥0∞}
    (hf : ∀ ⦃m n⦄, m ≤ n → ∀ b, f m b ≤ f n b)
    (q : VertexEdgeMarkedRootedGraphClass X Y) :
    outgoingMass (fun b ↦ ⨆ n, f n b) q = ⨆ n, outgoingMass (f n) q := by
  simp_rw [outgoingMass_eq_iSup_outgoingMassBall]
  rw [iSup_comm]
  refine iSup_congr fun R ↦ ?_
  induction q using VertexEdgeMarkedRootedGraphClass.ind with | _ V G hconn o x y =>
    classical
    simp only [outgoingMassBall_mk]
    induction (G.finite_metricBall o R).toFinset using Finset.induction with
    | empty => simp
    | @insert v s hv ihs =>
      simp_rw [Finset.sum_insert hv]
      rw [ihs]
      exact iSup_add_iSup_of_monotone (fun m n hmn ↦ hf hmn _)
        (fun m n hmn ↦ Finset.sum_le_sum fun u _ ↦ hf hmn _)

private lemma incomingMass_iSup_of_monotone {X : Type u} {Y : Type w}
    {f : ℕ → VertexEdgeMarkedBiRootedGraphClass X Y → ℝ≥0∞}
    (hf : ∀ ⦃m n⦄, m ≤ n → ∀ b, f m b ≤ f n b)
    (q : VertexEdgeMarkedRootedGraphClass X Y) :
    incomingMass (fun b ↦ ⨆ n, f n b) q = ⨆ n, incomingMass (f n) q := by
  simp_rw [incomingMass_def]
  exact outgoingMass_iSup_of_monotone (fun _ _ h b ↦ hf h b.swapRoots) q

private lemma outgoingMass_boundedBiBallSet_eq_incoming {X : Type u} [PseudoMetricSpace X]
    {μs : ℕ → ProbabilityMeasure (MarkedRootedGraphClass X)}
    {μ : ProbabilityMeasure (MarkedRootedGraphClass X)}
    (hconv : Filter.Tendsto μs Filter.atTop (nhds μ))
    (hunim : ∀ n, MarkedRootedGraphClass.IsUnimodularMeasure
      (μs n : Measure (MarkedRootedGraphClass X)))
    (D R : ℕ) (f : MarkedBiRootedGraphClass X →ᵇ ℝ) (hf0 : ∀ b, 0 ≤ f b) :
    ∫⁻ q, outgoingMass ((boundedBiBallSet X D R).indicator (ENNReal.ofReal ∘ f))
        (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)
        ∂(μ : Measure (MarkedRootedGraphClass X)) =
      ∫⁻ q, incomingMass ((boundedBiBallSet X D R).indicator (ENNReal.ofReal ∘ f))
        (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)
        ∂(μ : Measure (MarkedRootedGraphClass X)) := by
  let f' : MarkedBiRootedGraphClass X →ᵇ ℝ :=
    f.compContinuous ⟨VertexEdgeMarkedBiRootedGraphClass.swapRoots,
      VertexEdgeMarkedBiRootedGraphClass.isometry_swapRoots.continuous⟩
  have hf'0 : ∀ b, 0 ≤ f' b := fun b ↦ hf0 _
  let gPlus := outgoingBoundedBCF D R f hf0
  let gMinus := outgoingBoundedBCF D R f' hf'0
  have hin_eq : ∀ q : MarkedRootedGraphClass X,
      incomingMass ((boundedBiBallSet X D R).indicator (ENNReal.ofReal ∘ f))
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) =
        outgoingMass ((boundedBiBallSet X D R).indicator (ENNReal.ofReal ∘ f'))
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) := fun q ↦ by
    rw [incomingMass_def]
    congr 1
    ext b
    dsimp only [Function.comp_apply, f', BoundedContinuousFunction.compContinuous_apply,
      ContinuousMap.coe_mk]
    by_cases hb : b.swapRoots ∈ boundedBiBallSet X D R
    · have hb' : b ∈ boundedBiBallSet X D R := (swapRoots_mem_boundedBiBallSet_iff b D R).mp hb
      simp [hb, hb']
    · have hb' : b ∉ boundedBiBallSet X D R :=
        fun h ↦ hb ((swapRoots_mem_boundedBiBallSet_iff b D R).mpr h)
      simp [hb, hb']
  have hofReal_plus : ∀ (ν : ProbabilityMeasure (MarkedRootedGraphClass X)),
      ENNReal.ofReal (∫ q, gPlus q ∂(ν : Measure (MarkedRootedGraphClass X))) =
        ∫⁻ q, outgoingMass ((boundedBiBallSet X D R).indicator (ENNReal.ofReal ∘ f))
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)
          ∂(ν : Measure (MarkedRootedGraphClass X)) := fun ν ↦ by
    have hint : Integrable gPlus (ν : Measure (MarkedRootedGraphClass X)) :=
      Integrable.of_bound gPlus.continuous.aestronglyMeasurable ‖gPlus‖
        (Filter.Eventually.of_forall fun q ↦ gPlus.norm_coe_le_norm q)
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun q ↦ by
      dsimp only [gPlus]; rw [outgoingBoundedBCF_apply]; exact ENNReal.toReal_nonneg)]
    refine lintegral_congr fun q ↦ ?_
    dsimp only [gPlus]
    rw [outgoingBoundedBCF_apply]
    have hlt : outgoingMass ((boundedBiBallSet X D R).indicator (ENNReal.ofReal ∘ f))
        (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) < ⊤ :=
      (outgoingMass_boundedBiBallSet_le D R (C := ENNReal.ofReal ‖f‖)
        (fun b ↦ ENNReal.ofReal_le_ofReal
          ((le_abs_self (f b)).trans (Real.norm_eq_abs (f b) ▸ f.norm_coe_le_norm b)))
        q).trans_lt (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top)
    exact ENNReal.ofReal_toReal hlt.ne
  have hofReal_minus : ∀ (ν : ProbabilityMeasure (MarkedRootedGraphClass X)),
      ENNReal.ofReal (∫ q, gMinus q ∂(ν : Measure (MarkedRootedGraphClass X))) =
        ∫⁻ q, incomingMass ((boundedBiBallSet X D R).indicator (ENNReal.ofReal ∘ f))
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)
          ∂(ν : Measure (MarkedRootedGraphClass X)) := fun ν ↦ by
    have hint : Integrable gMinus (ν : Measure (MarkedRootedGraphClass X)) :=
      Integrable.of_bound gMinus.continuous.aestronglyMeasurable ‖gMinus‖
        (Filter.Eventually.of_forall fun q ↦ gMinus.norm_coe_le_norm q)
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun q ↦ by
      dsimp only [gMinus]; rw [outgoingBoundedBCF_apply]; exact ENNReal.toReal_nonneg)]
    refine lintegral_congr fun q ↦ ?_
    dsimp only [gMinus]
    rw [outgoingBoundedBCF_apply, hin_eq q]
    have hlt : outgoingMass ((boundedBiBallSet X D R).indicator (ENNReal.ofReal ∘ f'))
        (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) < ⊤ :=
      (outgoingMass_boundedBiBallSet_le D R (C := ENNReal.ofReal ‖f'‖)
        (fun b ↦ ENNReal.ofReal_le_ofReal
          ((le_abs_self (f' b)).trans (Real.norm_eq_abs (f' b) ▸ f'.norm_coe_le_norm b)))
        q).trans_lt (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top)
    exact ENNReal.ofReal_toReal hlt.ne
  have hreal_n : ∀ n, ∫ q, gPlus q ∂(μs n : Measure (MarkedRootedGraphClass X)) =
      ∫ q, gMinus q ∂(μs n : Measure (MarkedRootedGraphClass X)) := fun n ↦ by
    have hmeas : Measurable ((boundedBiBallSet X D R).indicator (ENNReal.ofReal ∘ f)) :=
      (ENNReal.continuous_ofReal.measurable.comp f.continuous.measurable).indicator
        (isClopen_boundedBiBallSet D R).isOpen.measurableSet
    have h1 := (hofReal_plus (μs n)).trans
      (((MarkedRootedGraphClass.isUnimodularMeasure_def _).mp (hunim n)).2 _ hmeas) |>.trans
      (hofReal_minus (μs n)).symm
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun q ↦ by
        dsimp only [gPlus]; rw [outgoingBoundedBCF_apply]; exact ENNReal.toReal_nonneg)
      (integral_nonneg fun q ↦ by
        dsimp only [gMinus]; rw [outgoingBoundedBCF_apply]; exact ENNReal.toReal_nonneg)).mp h1
  have ht1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv gPlus).congr
    (fun n ↦ hreal_n n)
  have ht2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv gMinus
  exact (hofReal_plus μ).symm.trans
    ((congrArg ENNReal.ofReal (tendsto_nhds_unique ht1 ht2)).trans (hofReal_minus μ))

private lemma outgoingMass_boundedBiBallSet_open_eq {X : Type u} [PseudoMetricSpace X]
    {μs : ℕ → ProbabilityMeasure (MarkedRootedGraphClass X)}
    {μ : ProbabilityMeasure (MarkedRootedGraphClass X)}
    (hconv : Filter.Tendsto μs Filter.atTop (nhds μ))
    (hunim : ∀ n, MarkedRootedGraphClass.IsUnimodularMeasure
      (μs n : Measure (MarkedRootedGraphClass X)))
    (D R : ℕ) {U : Set (MarkedBiRootedGraphClass X)} (hU : IsOpen U) :
    ∫⁻ q, outgoingMass ((boundedBiBallSet X D R).indicator (U.indicator 1))
        (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)
        ∂(μ : Measure (MarkedRootedGraphClass X)) =
      ∫⁻ q, incomingMass ((boundedBiBallSet X D R).indicator (U.indicator 1))
        (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)
        ∂(μ : Measure (MarkedRootedGraphClass X)) := by
  by_cases hUniv : U = Set.univ
  · subst hUniv
    have heq : (Set.univ.indicator 1 : MarkedBiRootedGraphClass X → ℝ≥0∞) =
        ENNReal.ofReal ∘
          (BoundedContinuousFunction.const (MarkedBiRootedGraphClass X) (1 : ℝ)) := by
      ext b; simp
    rw [heq]
    exact outgoingMass_boundedBiBallSet_eq_incoming hconv hunim D R
      (BoundedContinuousFunction.const _ (1 : ℝ)) (fun _ ↦ zero_le_one)
  · have hne : Uᶜ.Nonempty := Set.nonempty_compl.mpr hUniv
    let fn : ℕ → MarkedBiRootedGraphClass X →ᵇ ℝ := fun m ↦
      { toFun := fun b ↦ min ((m : ℝ) * Metric.infDist b Uᶜ) 1
        continuous_toFun := ((continuous_const.mul (Metric.continuous_infDist_pt Uᶜ)).min
          continuous_const)
        map_bounded' := ⟨1, fun a b ↦ by
          rw [Real.dist_eq, abs_le]
          have h0 : ∀ x, 0 ≤ min ((m : ℝ) * Metric.infDist x Uᶜ) 1 := fun x ↦
            le_min (mul_nonneg (Nat.cast_nonneg m) Metric.infDist_nonneg) zero_le_one
          have h1 : ∀ x, min ((m : ℝ) * Metric.infDist x Uᶜ) 1 ≤ 1 := fun x ↦ min_le_right _ _
          constructor <;> linarith [h0 a, h0 b, h1 a, h1 b]⟩ }
    have hfn0 : ∀ m b, 0 ≤ fn m b := fun m b ↦
      le_min (mul_nonneg (Nat.cast_nonneg m) Metric.infDist_nonneg) zero_le_one
    have hmono :
        Monotone fun m b ↦ (boundedBiBallSet X D R).indicator (ENNReal.ofReal ∘ fn m) b :=
      fun m₁ m₂ hm b ↦ by
        by_cases hb : b ∈ boundedBiBallSet X D R
        · simp only [Set.indicator_of_mem hb, Function.comp_apply]
          exact ENNReal.ofReal_le_ofReal (min_le_min
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) Metric.infDist_nonneg) le_rfl)
        · simp [hb]
    have hsup : (boundedBiBallSet X D R).indicator (U.indicator 1) =
        fun b ↦ ⨆ m : ℕ, (boundedBiBallSet X D R).indicator (ENNReal.ofReal ∘ fn m) b := by
      ext b
      by_cases hb : b ∈ boundedBiBallSet X D R
      · simp only [Set.indicator_of_mem hb, Function.comp_apply]
        by_cases hbu : b ∈ U
        · have hdpos : 0 < Metric.infDist b Uᶜ := by
            refine lt_of_le_of_ne Metric.infDist_nonneg (fun h0 ↦ ?_)
            have hmem : b ∈ Uᶜ := (hU.isClosed_compl.mem_iff_infDist_zero hne).mpr h0.symm
            exact hmem hbu
          rw [Set.indicator_of_mem hbu, Pi.one_apply]
          refine le_antisymm ?_ (iSup_le fun m ↦ ENNReal.ofReal_le_one.mpr (min_le_right _ _))
          obtain ⟨m, hm⟩ := exists_nat_gt (1 / Metric.infDist b Uᶜ)
          have h1le : 1 ≤ (m : ℝ) * Metric.infDist b Uᶜ := by
            have h := mul_lt_mul_of_pos_right hm hdpos
            rw [one_div_mul_cancel hdpos.ne'] at h
            exact h.le
          have hfn_eq : fn m b = 1 := min_eq_right h1le
          exact le_iSup_of_le m (by rw [hfn_eq, ENNReal.ofReal_one])
        · have hd0 : Metric.infDist b Uᶜ = 0 :=
            (hU.isClosed_compl.mem_iff_infDist_zero hne).mp hbu
          simp [hbu, fn, hd0]
      · simp [hb]
    have hmeas : ∀ m, Measurable ((boundedBiBallSet X D R).indicator (ENNReal.ofReal ∘ fn m)) :=
      fun m ↦ (ENNReal.continuous_ofReal.measurable.comp (fn m).continuous.measurable).indicator
        (isClopen_boundedBiBallSet D R).isOpen.measurableSet
    have hof : Measurable (@VertexEdgeMarkedRootedGraphClass.ofMarkedRooted X) :=
      VertexEdgeMarkedRootedGraphClass.measurable_ofMarkedRooted
    rw [hsup]
    have hout_sup : ∀ q,
        outgoingMass (fun b ↦ ⨆ m : ℕ,
            (boundedBiBallSet X D R).indicator (ENNReal.ofReal ∘ fn m) b)
            (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) =
          ⨆ m : ℕ, outgoingMass ((boundedBiBallSet X D R).indicator (ENNReal.ofReal ∘ fn m))
            (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) :=
      fun q ↦ outgoingMass_iSup_of_monotone (fun m n h b ↦ hmono h b)
        (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)
    have hin_sup : ∀ q,
        incomingMass (fun b ↦ ⨆ m : ℕ,
            (boundedBiBallSet X D R).indicator (ENNReal.ofReal ∘ fn m) b)
            (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) =
          ⨆ m : ℕ, incomingMass ((boundedBiBallSet X D R).indicator (ENNReal.ofReal ∘ fn m))
            (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) :=
      fun q ↦ incomingMass_iSup_of_monotone (fun m n h b ↦ hmono h b)
        (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)
    simp_rw [hout_sup, hin_sup]
    rw [lintegral_iSup
        (f := fun m q ↦ outgoingMass ((boundedBiBallSet X D R).indicator (ENNReal.ofReal ∘ fn m))
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q))
        (fun m ↦ (measurable_outgoingMass (hmeas m)).comp hof)
        (fun _ _ h q ↦ outgoingMass_mono (hmono h) _),
      lintegral_iSup
        (f := fun m q ↦ incomingMass ((boundedBiBallSet X D R).indicator (ENNReal.ofReal ∘ fn m))
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q))
        (fun m ↦ (measurable_incomingMass (hmeas m)).comp hof)
        (fun _ _ h q ↦ incomingMass_mono (hmono h) _)]
    exact iSup_congr fun m ↦
      outgoingMass_boundedBiBallSet_eq_incoming hconv hunim D R (fn m) (hfn0 m)

private lemma outgoingMass_boundedBiBallSet_compl {X : Type u}
    (D R : ℕ) (S : Set (MarkedBiRootedGraphClass X)) (q : MarkedRootedGraphClass X) :
    outgoingMass ((boundedBiBallSet X D R).indicator (Sᶜ.indicator 1))
        (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) =
      outgoingMass ((boundedBiBallSet X D R).indicator (Set.univ.indicator 1))
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) -
        outgoingMass ((boundedBiBallSet X D R).indicator (S.indicator 1))
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) := by
  let oneF : MarkedBiRootedGraphClass X → ℝ≥0∞ := 1
  induction q using MarkedRootedGraphClass.ind with | _ V G hconn o x =>
    rw [outgoingMass_boundedBiBallSet_mk, outgoingMass_boundedBiBallSet_mk,
      outgoingMass_boundedBiBallSet_mk]
    have hsum : (∑ v ∈ (G.finite_metricBall o R).toFinset,
          (boundedBiBallSet X D R).indicator (Sᶜ.indicator oneF)
            (MarkedBiRootedGraphClass.mk G hconn o v x)) +
        (∑ v ∈ (G.finite_metricBall o R).toFinset,
          (boundedBiBallSet X D R).indicator (S.indicator oneF)
            (MarkedBiRootedGraphClass.mk G hconn o v x)) =
        ∑ v ∈ (G.finite_metricBall o R).toFinset,
          (boundedBiBallSet X D R).indicator (Set.univ.indicator oneF)
            (MarkedBiRootedGraphClass.mk G hconn o v x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hb : MarkedBiRootedGraphClass.mk G hconn o v x ∈ boundedBiBallSet X D R <;>
        simp only [MarkedBiRootedGraphClass.mk_def] at hb
      · by_cases hS : MarkedBiRootedGraphClass.mk G hconn o v x ∈ S <;>
          simp only [MarkedBiRootedGraphClass.mk_def] at hS <;>
          simp [oneF, hb, hS]
      · simp [hb]
    have hne_top : (∑ v ∈ (G.finite_metricBall o R).toFinset,
        (boundedBiBallSet X D R).indicator (S.indicator oneF)
          (MarkedBiRootedGraphClass.mk G hconn o v x)) ≠ ⊤ := by
      rw [← outgoingMass_boundedBiBallSet_mk]
      exact ((outgoingMass_boundedBiBallSet_le D R (C := 1)
        (fun b ↦ Set.indicator_le (fun _ _ ↦ le_rfl) b) _).trans_lt (by simp)).ne
    exact ENNReal.eq_sub_of_add_eq hne_top hsum

private lemma outgoingMass_boundedBiBallSet_measurable_eq {X : Type u} [PseudoMetricSpace X]
    {μs : ℕ → ProbabilityMeasure (MarkedRootedGraphClass X)}
    {μ : ProbabilityMeasure (MarkedRootedGraphClass X)}
    (hconv : Filter.Tendsto μs Filter.atTop (nhds μ))
    (hunim : ∀ n, MarkedRootedGraphClass.IsUnimodularMeasure
      (μs n : Measure (MarkedRootedGraphClass X)))
    (D R : ℕ) {A : Set (MarkedBiRootedGraphClass X)} (hA : MeasurableSet A) :
    ∫⁻ q, outgoingMass ((boundedBiBallSet X D R).indicator (A.indicator 1))
        (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)
        ∂(μ : Measure (MarkedRootedGraphClass X)) =
      ∫⁻ q, incomingMass ((boundedBiBallSet X D R).indicator (A.indicator 1))
        (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)
        ∂(μ : Measure (MarkedRootedGraphClass X)) := by
  let s : Set (Set (MarkedBiRootedGraphClass X)) := {U | IsOpen U}
  have hpi : IsPiSystem s := fun _ h1 _ h2 _ ↦ by
    simp only [s, Set.mem_ofPred_eq] at h1 h2 ⊢; exact h1.inter h2
  have hgen : (inferInstance : MeasurableSpace (MarkedBiRootedGraphClass X)) =
      MeasurableSpace.generateFrom s := BorelSpace.measurable_eq
  refine MeasurableSpace.induction_on_inter (s := s)
    (C := fun t _ ↦
      ∫⁻ q, outgoingMass ((boundedBiBallSet X D R).indicator (t.indicator 1))
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)
          ∂(μ : Measure (MarkedRootedGraphClass X)) =
        ∫⁻ q, incomingMass ((boundedBiBallSet X D R).indicator (t.indicator 1))
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)
          ∂(μ : Measure (MarkedRootedGraphClass X)))
    hgen hpi ?_ ?_ ?_ ?_ A hA
  · simp [outgoingMass_def, incomingMass_def]
  · intro U hU; exact outgoingMass_boundedBiBallSet_open_eq hconv hunim D R hU
  · intro B hBm ih
    have hof : Measurable (@VertexEdgeMarkedRootedGraphClass.ofMarkedRooted X) :=
      VertexEdgeMarkedRootedGraphClass.measurable_ofMarkedRooted
    have hcl := (isClopen_boundedBiBallSet (X := X) D R).isOpen.measurableSet
    have hBm_ind : Measurable ((boundedBiBallSet X D R).indicator
        (B.indicator (1 : MarkedBiRootedGraphClass X → ℝ≥0∞))) :=
      (measurable_const.indicator hBm).indicator hcl
    have hin_sub : ∀ q : MarkedRootedGraphClass X,
        incomingMass ((boundedBiBallSet X D R).indicator (Bᶜ.indicator 1))
            (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) =
          incomingMass ((boundedBiBallSet X D R).indicator (Set.univ.indicator 1))
              (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) -
            incomingMass ((boundedBiBallSet X D R).indicator (B.indicator 1))
              (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) := fun q ↦ by
      simp only [incomingMass_def]
      have hswap : ∀ S : Set (MarkedBiRootedGraphClass X),
          (boundedBiBallSet X D R).indicator
            (S.indicator (1 : MarkedBiRootedGraphClass X → ℝ≥0∞)) ∘
            VertexEdgeMarkedBiRootedGraphClass.swapRoots =
          (boundedBiBallSet X D R).indicator
            ((VertexEdgeMarkedBiRootedGraphClass.swapRoots ⁻¹' S).indicator 1) := fun S ↦ by
        ext b; simp only [Function.comp_apply]
        by_cases hb : b.swapRoots ∈ boundedBiBallSet X D R
        · have hb' := (swapRoots_mem_boundedBiBallSet_iff b D R).mp hb
          by_cases hS : b.swapRoots ∈ S <;> simp [hb, hb', hS]
        · have hb' : b ∉ boundedBiBallSet X D R :=
            fun h ↦ hb ((swapRoots_mem_boundedBiBallSet_iff b D R).mpr h)
          simp [hb, hb']
      rw [hswap Bᶜ, hswap Set.univ, hswap B, Set.preimage_compl, Set.preimage_univ]
      exact outgoingMass_boundedBiBallSet_compl D R
        (VertexEdgeMarkedBiRootedGraphClass.swapRoots ⁻¹' B) q
    have hout_fin : ∫⁻ q, outgoingMass ((boundedBiBallSet X D R).indicator (B.indicator 1))
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)
          ∂(μ : Measure (MarkedRootedGraphClass X)) ≠ ⊤ := by
      have hle : ∫⁻ q, outgoingMass ((boundedBiBallSet X D R).indicator (B.indicator 1))
            (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)
            ∂(μ : Measure (MarkedRootedGraphClass X)) ≤ ((D + 1) ^ R : ℝ≥0∞) * 1 :=
        (lintegral_mono fun q ↦ outgoingMass_boundedBiBallSet_le D R (C := 1)
          (fun b ↦ Set.indicator_le (fun _ _ ↦ le_rfl) b) q).trans_eq (by simp)
      exact ne_top_of_le_ne_top (by simp) hle
    have hin_fin : ∫⁻ q, incomingMass ((boundedBiBallSet X D R).indicator (B.indicator 1))
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)
          ∂(μ : Measure (MarkedRootedGraphClass X)) ≠ ⊤ := ih ▸ hout_fin
    have hle_univ : ∀ b,
        (boundedBiBallSet X D R).indicator
          (B.indicator (1 : MarkedBiRootedGraphClass X → ℝ≥0∞)) b ≤
          (boundedBiBallSet X D R).indicator (Set.univ.indicator 1) b := fun b ↦ by
      by_cases hb : b ∈ boundedBiBallSet X D R <;> by_cases hB : b ∈ B <;> simp [hb, hB]
    have hout_m : Measurable fun q ↦
        outgoingMass ((boundedBiBallSet X D R).indicator (B.indicator 1))
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) :=
      (measurable_outgoingMass hBm_ind).comp hof
    have hin_m : Measurable fun q ↦
        incomingMass ((boundedBiBallSet X D R).indicator (B.indicator 1))
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) :=
      (measurable_incomingMass hBm_ind).comp hof
    simp_rw [outgoingMass_boundedBiBallSet_compl D R B, hin_sub]
    rw [lintegral_sub hout_m hout_fin
        (Filter.Eventually.of_forall fun q ↦ outgoingMass_mono hle_univ _),
      lintegral_sub hin_m hin_fin
        (Filter.Eventually.of_forall fun q ↦ incomingMass_mono hle_univ _),
      outgoingMass_boundedBiBallSet_open_eq hconv hunim D R isOpen_univ, ih]
  · intro f hdisj hfm ih
    have hof : Measurable (@VertexEdgeMarkedRootedGraphClass.ofMarkedRooted X) :=
      VertexEdgeMarkedRootedGraphClass.measurable_ofMarkedRooted
    have hcl := (isClopen_boundedBiBallSet (X := X) D R).isOpen.measurableSet
    have hind : ∀ b : MarkedBiRootedGraphClass X,
        (boundedBiBallSet X D R).indicator
          ((⋃ i, f i).indicator (1 : MarkedBiRootedGraphClass X → ℝ≥0∞)) b =
          ∑' i, (boundedBiBallSet X D R).indicator ((f i).indicator 1) b := fun b ↦ by
      by_cases hb : b ∈ boundedBiBallSet X D R
      · simp only [Set.indicator_of_mem hb]
        by_cases hbi : b ∈ ⋃ i, f i
        · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hbi
          rw [Set.indicator_of_mem hbi, tsum_eq_single i₀]
          · simp [hi₀]
          · intro i hi
            have hnot : b ∉ f i := Set.disjoint_left.mp (hdisj hi.symm) hi₀
            simp [hnot]
        · rw [Set.indicator_of_notMem hbi]
          have hzero : ∀ i, (f i).indicator (1 : MarkedBiRootedGraphClass X → ℝ≥0∞) b = 0 :=
            fun i ↦ Set.indicator_of_notMem (fun h ↦ hbi (Set.mem_iUnion.mpr ⟨i, h⟩)) _
          simp [hzero]
      · simp [hb]
    have hout_tsum : ∀ q : MarkedRootedGraphClass X,
        outgoingMass ((boundedBiBallSet X D R).indicator ((⋃ i, f i).indicator 1))
            (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) =
          ∑' i, outgoingMass ((boundedBiBallSet X D R).indicator ((f i).indicator 1))
            (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) := fun q ↦ by
      induction q using MarkedRootedGraphClass.ind with | _ V G hconn o x =>
        simp only [outgoingMass_boundedBiBallSet_mk]
        simp_rw [hind]
        classical
        induction (G.finite_metricBall o R).toFinset using Finset.induction with
        | empty => simp
        | @insert v s hv ihs =>
          simp_rw [Finset.sum_insert hv]
          rw [ihs, tsum_add]
    have hin_tsum : ∀ q : MarkedRootedGraphClass X,
        incomingMass ((boundedBiBallSet X D R).indicator ((⋃ i, f i).indicator 1))
            (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) =
          ∑' i, incomingMass ((boundedBiBallSet X D R).indicator ((f i).indicator 1))
            (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) := fun q ↦ by
      simp only [incomingMass_def]
      induction q using MarkedRootedGraphClass.ind with | _ V G hconn o x =>
        rw [VertexEdgeMarkedRootedGraphClass.ofMarkedRooted_mk, outgoingMass_mk]
        simp_rw [outgoingMass_mk, Function.comp_apply, ← MarkedBiRootedGraphClass.mk_def]
        have hswap : ∀ b : MarkedBiRootedGraphClass X,
            (boundedBiBallSet X D R).indicator
              ((⋃ i, f i).indicator (1 : MarkedBiRootedGraphClass X → ℝ≥0∞)) b.swapRoots =
              ∑' i, (boundedBiBallSet X D R).indicator ((f i).indicator 1) b.swapRoots :=
          fun b ↦ hind b.swapRoots
        simp_rw [hswap]
        exact tsum_comm
    simp_rw [hout_tsum, hin_tsum]
    rw [lintegral_tsum (f := fun i q ↦ outgoingMass
          ((boundedBiBallSet X D R).indicator ((f i).indicator 1))
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q))
        (fun i ↦ ((measurable_outgoingMass
          ((measurable_const.indicator (hfm i)).indicator hcl)).comp hof).aemeasurable),
      lintegral_tsum (f := fun i q ↦ incomingMass
          ((boundedBiBallSet X D R).indicator ((f i).indicator 1))
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q))
        (fun i ↦ ((measurable_incomingMass
          ((measurable_const.indicator (hfm i)).indicator hcl)).comp hof).aemeasurable)]
    exact tsum_congr ih

private lemma outgoingMass_indicator_eq_incoming {X : Type u} [PseudoMetricSpace X]
    {μs : ℕ → ProbabilityMeasure (MarkedRootedGraphClass X)}
    {μ : ProbabilityMeasure (MarkedRootedGraphClass X)}
    (hconv : Filter.Tendsto μs Filter.atTop (nhds μ))
    (hunim : ∀ n, MarkedRootedGraphClass.IsUnimodularMeasure
      (μs n : Measure (MarkedRootedGraphClass X)))
    {A : Set (MarkedBiRootedGraphClass X)} (hA : MeasurableSet A) :
    ∫⁻ q, outgoingMass (A.indicator 1) (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)
        ∂(μ : Measure (MarkedRootedGraphClass X)) =
      ∫⁻ q, incomingMass (A.indicator 1) (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)
        ∂(μ : Measure (MarkedRootedGraphClass X)) := by
  have hof : Measurable (@VertexEdgeMarkedRootedGraphClass.ofMarkedRooted X) :=
    VertexEdgeMarkedRootedGraphClass.measurable_ofMarkedRooted
  let B : ℕ → Set (MarkedBiRootedGraphClass X) := fun R ↦ ⋃ D : ℕ, boundedBiBallSet X D R
  have hB_meas : ∀ R, MeasurableSet (B R) := fun R ↦
    MeasurableSet.iUnion fun D ↦ (isClopen_boundedBiBallSet D R).isOpen.measurableSet
  have hB_eq : ∀ R,
      ∫⁻ q, outgoingMass ((B R).indicator (A.indicator 1))
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)
          ∂(μ : Measure (MarkedRootedGraphClass X)) =
        ∫⁻ q, incomingMass ((B R).indicator (A.indicator 1))
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)
          ∂(μ : Measure (MarkedRootedGraphClass X)) := fun R ↦ by
    have hmonoD : Monotone fun D b ↦
        (boundedBiBallSet X D R).indicator (A.indicator (1 : MarkedBiRootedGraphClass X → ℝ≥0∞))
          b := fun D₁ D₂ hD b ↦ by
      by_cases hb1 : b ∈ boundedBiBallSet X D₁ R
      · have hb2 : b ∈ boundedBiBallSet X D₂ R := by
          rcases hb1 with ⟨V, G, hLF, hconn, o₁, o₂, x, rfl, hd, h1, h2⟩
          exact ⟨V, G, hLF, hconn, o₁, o₂, x, rfl, hd,
            fun u hu ↦ (h1 u hu).trans hD, fun u hu ↦ (h2 u hu).trans hD⟩
        simp [hb1, hb2]
      · simp [hb1]
    have hsupD : (B R).indicator (A.indicator (1 : MarkedBiRootedGraphClass X → ℝ≥0∞)) =
        fun b ↦ ⨆ D : ℕ, (boundedBiBallSet X D R).indicator (A.indicator 1) b := by
      ext b
      by_cases hb : b ∈ B R
      · obtain ⟨D, hD⟩ := Set.mem_iUnion.mp hb
        rw [Set.indicator_of_mem hb]
        refine le_antisymm ?_ (iSup_le fun d ↦ Set.indicator_le (fun _ _ ↦ le_rfl) b)
        exact le_iSup_of_le D (by rw [Set.indicator_of_mem hD])
      · have hnot : ∀ D, b ∉ boundedBiBallSet X D R := fun D h ↦ hb (Set.mem_iUnion.mpr ⟨D, h⟩)
        simp [hb, hnot]
    have hmeasD : ∀ D,
        Measurable ((boundedBiBallSet X D R).indicator
          (A.indicator (1 : MarkedBiRootedGraphClass X → ℝ≥0∞))) :=
      fun D ↦ (measurable_const.indicator hA).indicator
        (isClopen_boundedBiBallSet D R).isOpen.measurableSet
    rw [hsupD]
    have hout_sup : ∀ q,
        outgoingMass (fun b ↦ ⨆ D : ℕ, (boundedBiBallSet X D R).indicator (A.indicator 1) b)
            (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) =
          ⨆ D : ℕ, outgoingMass ((boundedBiBallSet X D R).indicator (A.indicator 1))
            (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) :=
      fun q ↦ outgoingMass_iSup_of_monotone (fun _ _ h b ↦ hmonoD h b)
        (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)
    have hin_sup : ∀ q,
        incomingMass (fun b ↦ ⨆ D : ℕ, (boundedBiBallSet X D R).indicator (A.indicator 1) b)
            (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) =
          ⨆ D : ℕ, incomingMass ((boundedBiBallSet X D R).indicator (A.indicator 1))
            (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) :=
      fun q ↦ incomingMass_iSup_of_monotone (fun _ _ h b ↦ hmonoD h b)
        (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)
    simp_rw [hout_sup, hin_sup]
    rw [lintegral_iSup
        (f := fun D q ↦ outgoingMass ((boundedBiBallSet X D R).indicator (A.indicator 1))
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q))
        (fun D ↦ (measurable_outgoingMass (hmeasD D)).comp hof)
        (fun _ _ h q ↦ outgoingMass_mono (hmonoD h) _),
      lintegral_iSup
        (f := fun D q ↦ incomingMass ((boundedBiBallSet X D R).indicator (A.indicator 1))
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q))
        (fun D ↦ (measurable_incomingMass (hmeasD D)).comp hof)
        (fun _ _ h q ↦ incomingMass_mono (hmonoD h) _)]
    exact iSup_congr fun D ↦ outgoingMass_boundedBiBallSet_measurable_eq hconv hunim D R hA
  have hmem_B_of_edist : ∀ {V : Type} (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected)
      (o₁ o₂ : V) (x : V → X) (R : ℕ), G.edist o₁ o₂ ≤ R →
      MarkedBiRootedGraphClass.mk G hconn o₁ o₂ x ∈ B R :=
    fun {V} G _ hconn o₁ o₂ x R hd ↦ by
      classical
      let s₁ := (G.finite_metricBall o₁ R).toFinset
      let s₂ := (G.finite_metricBall o₂ R).toFinset
      let D : ℕ := max (s₁.sup fun u ↦ G.degree u) (s₂.sup fun u ↦ G.degree u)
      refine Set.mem_iUnion.mpr ⟨D,
        (mem_boundedBiBallSet_mk_iff G hconn o₁ o₂ x D R).mpr ⟨hd, fun u hu ↦ ?_, fun u hu ↦ ?_⟩⟩
      · exact (Finset.le_sup (f := fun u ↦ G.degree u)
            ((G.finite_metricBall o₁ R).mem_toFinset.mpr hu)).trans (le_max_left _ _)
      · exact (Finset.le_sup (f := fun u ↦ G.degree u)
            ((G.finite_metricBall o₂ R).mem_toFinset.mpr hu)).trans (le_max_right _ _)
  have hmonoR : Monotone fun R b ↦
      (B R).indicator (A.indicator (1 : MarkedBiRootedGraphClass X → ℝ≥0∞)) b :=
    fun R₁ R₂ hR b ↦ by
      by_cases hb1 : b ∈ B R₁
      · obtain ⟨D, hD⟩ := Set.mem_iUnion.mp hb1
        have hb2 : b ∈ B R₂ := by
          rcases hD with ⟨V, G, hLF, hconn, o₁, o₂, x, rfl, hd, _, _⟩
          let _ : G.LocallyFinite := hLF
          exact hmem_B_of_edist G hconn o₁ o₂ x R₂ (hd.trans (Nat.cast_le.mpr hR))
        simp [hb1, hb2]
      · simp [hb1]
  have hsupR : A.indicator (1 : MarkedBiRootedGraphClass X → ℝ≥0∞) =
      fun b ↦ ⨆ R : ℕ, (B R).indicator (A.indicator 1) b := by
    ext b
    have hcov : ∃ R : ℕ, b ∈ B R := by
      induction b using VertexEdgeMarkedBiRootedGraphClass.ind with | _ V G hc o₁ o₂ x y =>
        have hy : y = fun _ ↦ () := funext fun _ ↦ Subsingleton.elim _ _
        subst hy
        rw [← MarkedBiRootedGraphClass.mk_def]
        obtain ⟨p⟩ := hc.preconnected o₁ o₂
        exact ⟨p.length, hmem_B_of_edist G hc o₁ o₂ x p.length (G.edist_le p)⟩
    obtain ⟨R, hR⟩ := hcov
    refine le_antisymm ?_ (iSup_le fun r ↦ Set.indicator_le (fun _ _ ↦ le_rfl) b)
    exact le_iSup_of_le R (by rw [Set.indicator_of_mem hR])
  have hmeasR : ∀ R,
      Measurable ((B R).indicator (A.indicator (1 : MarkedBiRootedGraphClass X → ℝ≥0∞))) :=
    fun R ↦ (measurable_const.indicator hA).indicator (hB_meas R)
  rw [hsupR]
  have hout_supR : ∀ q,
      outgoingMass (fun b ↦ ⨆ R : ℕ, (B R).indicator (A.indicator 1) b)
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) =
        ⨆ R : ℕ, outgoingMass ((B R).indicator (A.indicator 1))
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) :=
    fun q ↦ outgoingMass_iSup_of_monotone (fun _ _ h b ↦ hmonoR h b)
      (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)
  have hin_supR : ∀ q,
      incomingMass (fun b ↦ ⨆ R : ℕ, (B R).indicator (A.indicator 1) b)
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) =
        ⨆ R : ℕ, incomingMass ((B R).indicator (A.indicator 1))
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) :=
    fun q ↦ incomingMass_iSup_of_monotone (fun _ _ h b ↦ hmonoR h b)
      (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)
  simp_rw [hout_supR, hin_supR]
  rw [lintegral_iSup
      (f := fun R q ↦ outgoingMass ((B R).indicator (A.indicator 1))
        (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q))
      (fun R ↦ (measurable_outgoingMass (hmeasR R)).comp hof)
      (fun _ _ h q ↦ outgoingMass_mono (hmonoR h) _),
    lintegral_iSup
      (f := fun R q ↦ incomingMass ((B R).indicator (A.indicator 1))
        (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q))
      (fun R ↦ (measurable_incomingMass (hmeasR R)).comp hof)
      (fun _ _ h q ↦ incomingMass_mono (hmonoR h) _)]
  exact iSup_congr hB_eq

/-- **Benjamini–Schramm Unimodularity of Weak Limits**: any weak limit of unimodular probability
measures on `MarkedRootedGraphClass X` is unimodular. -/
theorem isUnimodularMeasure_of_tendsto_probabilityMeasure {X : Type u} [PseudoMetricSpace X]
    {μs : ℕ → ProbabilityMeasure (MarkedRootedGraphClass X)}
    {μ : ProbabilityMeasure (MarkedRootedGraphClass X)}
    (hconv : Filter.Tendsto μs Filter.atTop (nhds μ))
    (hunim : ∀ n, MarkedRootedGraphClass.IsUnimodularMeasure
      (μs n : Measure (MarkedRootedGraphClass X))) :
    MarkedRootedGraphClass.IsUnimodularMeasure (μ : Measure (MarkedRootedGraphClass X)) := by
  rw [MarkedRootedGraphClass.isUnimodularMeasure_def]
  refine ⟨inferInstance, fun F hF ↦ ?_⟩
  have hof : Measurable (@VertexEdgeMarkedRootedGraphClass.ofMarkedRooted X) :=
    VertexEdgeMarkedRootedGraphClass.measurable_ofMarkedRooted
  refine Measurable.ennreal_induction
    (motive := fun G ↦
      ∫⁻ q, outgoingMass G (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)
          ∂(μ : Measure (MarkedRootedGraphClass X)) =
        ∫⁻ q, incomingMass G (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)
          ∂(μ : Measure (MarkedRootedGraphClass X)))
    ?_ ?_ ?_ hF
  · intro c s hs
    have hsm_out : ∀ q,
        outgoingMass (s.indicator fun _ ↦ c) q = c * outgoingMass (s.indicator 1) q := fun q ↦ by
      induction q using VertexEdgeMarkedRootedGraphClass.ind with | _ V G hconn o x y =>
        simp only [outgoingMass_mk, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun v ↦ ?_
        by_cases hv : VertexEdgeMarkedBiRootedGraphClass.mk G hconn o v x y ∈ s <;> simp [hv]
    have hsm_in : ∀ q,
        incomingMass (s.indicator fun _ ↦ c) q = c * incomingMass (s.indicator 1) q := fun q ↦ by
      simp only [incomingMass_def]
      induction q using VertexEdgeMarkedRootedGraphClass.ind with | _ V G hconn o x y =>
        simp only [outgoingMass_mk, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun v ↦ ?_
        by_cases hv : (VertexEdgeMarkedBiRootedGraphClass.mk G hconn o v x y).swapRoots ∈ s
        · rw [VertexEdgeMarkedBiRootedGraphClass.swapRoots_mk] at hv
          simp [hv]
        · rw [VertexEdgeMarkedBiRootedGraphClass.swapRoots_mk] at hv
          simp [hv]
    simp_rw [hsm_out, hsm_in]
    rw [lintegral_const_mul c
        (f := fun q ↦ outgoingMass (s.indicator 1)
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q))
        ((measurable_outgoingMass (measurable_const.indicator hs)).comp hof),
      lintegral_const_mul c
        (f := fun q ↦ incomingMass (s.indicator 1)
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q))
        ((measurable_incomingMass (measurable_const.indicator hs)).comp hof),
      outgoingMass_indicator_eq_incoming hconv hunim hs]
  · intro f g _ hf _ ihf ihg
    have hadd_out : ∀ q,
        outgoingMass (f + g) q = outgoingMass f q + outgoingMass g q := fun q ↦ by
      induction q using VertexEdgeMarkedRootedGraphClass.ind with | _ V G hconn o x y =>
        simp only [outgoingMass_mk, Pi.add_apply, tsum_add]
    have hadd_in : ∀ q,
        incomingMass (f + g) q = incomingMass f q + incomingMass g q := fun q ↦ by
      simp only [incomingMass_def]
      induction q using VertexEdgeMarkedRootedGraphClass.ind with | _ V G hconn o x y =>
        simp only [outgoingMass_mk, Function.comp_apply, Pi.add_apply, tsum_add]
    simp_rw [hadd_out, hadd_in]
    rw [lintegral_add_left (f := fun q ↦ outgoingMass f
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q))
        ((measurable_outgoingMass hf).comp hof),
      lintegral_add_left (f := fun q ↦ incomingMass f
          (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q))
        ((measurable_incomingMass hf).comp hof),
      ihf, ihg]
  · intro f hf hmono ih
    have hout_sup : ∀ q,
        outgoingMass (fun b ↦ ⨆ n, f n b) (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) =
          ⨆ n, outgoingMass (f n) (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) :=
      fun q ↦ outgoingMass_iSup_of_monotone (fun _ _ h b ↦ hmono h b)
        (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)
    have hin_sup : ∀ q,
        incomingMass (fun b ↦ ⨆ n, f n b) (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) =
          ⨆ n, incomingMass (f n) (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) :=
      fun q ↦ incomingMass_iSup_of_monotone (fun _ _ h b ↦ hmono h b)
        (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)
    simp_rw [hout_sup, hin_sup]
    rw [lintegral_iSup
        (f := fun n q ↦ outgoingMass (f n) (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q))
        (fun n ↦ (measurable_outgoingMass (hf n)).comp hof)
        (fun _ _ h q ↦ outgoingMass_mono (hmono h) _),
      lintegral_iSup
        (f := fun n q ↦ incomingMass (f n) (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q))
        (fun n ↦ (measurable_incomingMass (hf n)).comp hof)
        (fun _ _ h q ↦ incomingMass_mono (hmono h) _)]
    exact iSup_congr ih

/-- **Benjamini–Schramm Theorem (Marked Local Weak Limits)**: every local weak distributional
limit of random finite marked graphs is a unimodular measure on `MarkedRootedGraphClass X`. -/
theorem isUnimodularMeasure_of_tendstoLocalWeakDist {X : Type u} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {G : ℕ → Ω → MarkedFiniteGraphClass X} (hG : ∀ n, AEMeasurable (G n) Q)
    {Ω' : Type*} [MeasurableSpace Ω'] (Q' : Measure Ω') [IsProbabilityMeasure Q']
    {L : Ω' → MarkedRootedGraphClass X} (hL : AEMeasurable L Q')
    (hconv : TendstoLocalWeakDist Q G Q' L) :
    MarkedRootedGraphClass.IsUnimodularMeasure (Q'.map L) := by
  rw [← coe_limitGraphLaw Q' hL]
  exact isUnimodularMeasure_of_tendsto_probabilityMeasure
    ((tendstoLocalWeakDist_iff_tendsto_annealed hG hL).mp hconv)
    (fun n ↦ isUnimodularMeasure_annealedEmpiricalLaw Q (hG n))

/-- **Benjamini–Schramm Theorem (Unmarked Local Weak Limits)**: every local weak distributional
limit of random finite graphs is a unimodular random graph. -/
theorem isUnimodularRandomGraph_of_tendstoLocalWeakDist
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {G : ℕ → Ω → FiniteGraphClass} (hG : ∀ n, AEMeasurable (G n) Q)
    {Ω' : Type*} [MeasurableSpace Ω'] (Q' : Measure Ω') [IsProbabilityMeasure Q']
    {L : Ω' → CountableRootedGraphClass} (hL : AEMeasurable L Q')
    (hconv : TendstoLocalWeakDist Q G Q' L) :
    IsUnimodularRandomGraph Q' L :=
  (isUnimodularRandomGraph_def Q' L).symm ▸
    isUnimodularMeasure_of_tendstoLocalWeakDist Q hG Q' hL hconv

end BenjaminiSchramm

end SimpleGraph

end
