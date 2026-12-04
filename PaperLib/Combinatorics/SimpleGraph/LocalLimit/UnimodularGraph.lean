module

public import PaperLib.Combinatorics.SimpleGraph.IntLineAut
public import PaperLib.Combinatorics.SimpleGraph.LocalLimit.BiRootedGraph
public import PaperLib.Combinatorics.SimpleGraph.LocalLimit.EdgeMarkedGraph
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Mass-Transport Principle and Unimodular Random Graphs

Defines outgoing and incoming mass-transport functionals (`SimpleGraph.outgoingMass`,
`SimpleGraph.incomingMass`) on vertex-edge-marked rooted graph isomorphism classes, establishes
their Borel measurability via finite-ball lower semicontinuity and Dynkin $\pi$-$\lambda$
induction, formalizes Aldous–Lyons unimodularity for probability measures and random graphs
(`SimpleGraph.VertexEdgeMarkedRootedGraphClass.IsUnimodularMeasure`,
`SimpleGraph.LocalLimit.MarkedRootedGraphClass.IsUnimodularMeasure`,
`SimpleGraph.CountableRootedGraphClass.IsUnimodularMeasure`,
`SimpleGraph.IsUnimodularRandomGraph`), proves unimodularity of uniform rootings of finite
connected graphs and functoriality under continuous mark pushforwards, and provides infinite
unimodular (`intLineGraph`) and non-unimodular (`pathGraph 3`) witnesses under standard Lean
axioms.

## Main declarations

* `SimpleGraph.outgoingMass`, `SimpleGraph.outgoingMass_def`, `SimpleGraph.outgoingMass_mk`,
  `SimpleGraph.incomingMass`, `SimpleGraph.incomingMass_def`, `SimpleGraph.incomingMass_mk`,
  `SimpleGraph.outgoingMassBall`, `SimpleGraph.outgoingMass_eq_iSup_outgoingMassBall`.
* `SimpleGraph.measurable_outgoingMass`, `SimpleGraph.measurable_incomingMass`.
* `SimpleGraph.VertexEdgeMarkedRootedGraphClass.IsUnimodularMeasure`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.IsUnimodularMeasure`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.isUnimodularMeasure_iff`,
  `SimpleGraph.CountableRootedGraphClass.IsUnimodularMeasure`,
  `SimpleGraph.IsUnimodularRandomGraph`.
* `SimpleGraph.isUnimodularMeasure_uniform_of_finite`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.IsUnimodularMeasure.mapMarks`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.IsUnimodularMeasure.forgetEdgeMarks`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.IsUnimodularMeasure.mapMarks`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.IsUnimodularMeasure.forgetMarks`,
  `SimpleGraph.isUnimodularMeasure_dirac_intLineGraph`,
  `SimpleGraph.not_isUnimodularMeasure_dirac_path_three`.
-/

public section

universe u u' v w w'

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace SimpleGraph

open LocalLimit

/-! ### 1. Mass-Transport Functionals and Finite-Ball Truncations -/

section MassTransportFunctionals

/-- Total outgoing mass-transport functional `q ↦ ∑' v, F (G, o, v)` associated with a
bi-rooted observable `F : VertexEdgeMarkedBiRootedGraphClass X Y → ℝ≥0∞`. -/
noncomputable def outgoingMass {X : Type u} {Y : Type w}
    (F : VertexEdgeMarkedBiRootedGraphClass X Y → ℝ≥0∞)
    (q : VertexEdgeMarkedRootedGraphClass X Y) : ℝ≥0∞ :=
  q.lift
    (fun {V : Type} G _ hconn o x y ↦
      ∑' v : V, F (VertexEdgeMarkedBiRootedGraphClass.mk G hconn o v x y))
    (fun ⟨φ, ho, hx, hy⟩ ↦ by
      rw [← φ.toEquiv.tsum_eq]
      exact tsum_congr fun v ↦ congrArg F
        (VertexEdgeMarkedBiRootedGraphClass.mk_eq_iff.mpr ⟨φ, ho, rfl, hx, hy⟩))

/-- Definitional unfolding of `SimpleGraph.outgoingMass`. -/
theorem outgoingMass_def {X : Type u} {Y : Type w}
    (F : VertexEdgeMarkedBiRootedGraphClass X Y → ℝ≥0∞) :
    outgoingMass F = fun q ↦ q.lift
      (fun {V : Type} G _ hconn o x y ↦
        ∑' v : V, F (VertexEdgeMarkedBiRootedGraphClass.mk G hconn o v x y))
      (fun ⟨φ, ho, hx, hy⟩ ↦ by
        rw [← φ.toEquiv.tsum_eq]
        exact tsum_congr fun v ↦ congrArg F
          (VertexEdgeMarkedBiRootedGraphClass.mk_eq_iff.mpr ⟨φ, ho, rfl, hx, hy⟩)) := by
  rfl

/-- Evaluation of `SimpleGraph.outgoingMass` on a representative in an arbitrary universe. -/
@[simp]
theorem outgoingMass_mk {X : Type u} {Y : Type w} {V : Type v}
    (F : VertexEdgeMarkedBiRootedGraphClass X Y → ℝ≥0∞)
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V)
    (x : V → X) (y : G.edgeSet → Y) :
    outgoingMass F (VertexEdgeMarkedRootedGraphClass.mk G hconn o x y) =
      ∑' v : V, F (VertexEdgeMarkedBiRootedGraphClass.mk G hconn o v x y) := by
  obtain ⟨S, H, hLF, hc, r, x', y', heq⟩ :=
    (VertexEdgeMarkedRootedGraphClass.mk G hconn o x y).exists_nat_rep
  let _ : H.LocallyFinite := hLF
  change VertexEdgeMarkedRootedGraphClass.mk H hc r x' y' = _ at heq
  have hinv : ∀ {V₁ V₂ : Type} {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {h₁ : G₁.Connected}
      {o₁ : V₁} {x₁ : V₁ → X} {y₁ : G₁.edgeSet → Y} {G₂ : SimpleGraph V₂} [G₂.LocallyFinite]
      {h₂ : G₂.Connected} {o₂ : V₂} {x₂ : V₂ → X} {y₂ : G₂.edgeSet → Y},
      (∃ φ : G₁ ≃g G₂, φ o₁ = o₂ ∧ (∀ v, x₂ (φ v) = x₁ v) ∧
        ∀ a b (hadj : G₁.Adj a b), y₂ ⟨s(φ a, φ b), φ.map_rel_iff.mpr hadj⟩ = y₁ ⟨s(a, b), hadj⟩) →
      ∑' v : V₁, F (VertexEdgeMarkedBiRootedGraphClass.mk G₁ h₁ o₁ v x₁ y₁) =
        ∑' v : V₂, F (VertexEdgeMarkedBiRootedGraphClass.mk G₂ h₂ o₂ v x₂ y₂) :=
    fun ⟨φ, ho, hx, hy⟩ ↦ by
      rw [← φ.toEquiv.tsum_eq]
      exact tsum_congr fun v ↦ congrArg F
        (VertexEdgeMarkedBiRootedGraphClass.mk_eq_iff.mpr ⟨φ, ho, rfl, hx, hy⟩)
  rw [← heq, outgoingMass, VertexEdgeMarkedRootedGraphClass.lift_mk _ hinv]
  obtain ⟨φ, ho, hx, hy⟩ := VertexEdgeMarkedRootedGraphClass.mk_eq_iff.mp heq
  rw [← φ.toEquiv.tsum_eq]
  exact tsum_congr fun u ↦ congrArg F
    (VertexEdgeMarkedBiRootedGraphClass.mk_eq_iff.mpr ⟨φ, ho, rfl, hx, hy⟩)

/-- Total incoming mass-transport functional `q ↦ ∑' u, F (G, u, o)` associated with a
bi-rooted observable `F : VertexEdgeMarkedBiRootedGraphClass X Y → ℝ≥0∞`. -/
noncomputable def incomingMass {X : Type u} {Y : Type w}
    (F : VertexEdgeMarkedBiRootedGraphClass X Y → ℝ≥0∞)
    (q : VertexEdgeMarkedRootedGraphClass X Y) : ℝ≥0∞ :=
  outgoingMass (F ∘ VertexEdgeMarkedBiRootedGraphClass.swapRoots) q

/-- Definitional unfolding of `SimpleGraph.incomingMass`. -/
theorem incomingMass_def {X : Type u} {Y : Type w}
    (F : VertexEdgeMarkedBiRootedGraphClass X Y → ℝ≥0∞) :
    incomingMass F = outgoingMass (F ∘ VertexEdgeMarkedBiRootedGraphClass.swapRoots) := by
  rfl

/-- Evaluation of `SimpleGraph.incomingMass` on a representative in an arbitrary universe. -/
@[simp]
theorem incomingMass_mk {X : Type u} {Y : Type w} {V : Type v}
    (F : VertexEdgeMarkedBiRootedGraphClass X Y → ℝ≥0∞)
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V)
    (x : V → X) (y : G.edgeSet → Y) :
    incomingMass F (VertexEdgeMarkedRootedGraphClass.mk G hconn o x y) =
      ∑' u : V, F (VertexEdgeMarkedBiRootedGraphClass.mk G hconn u o x y) := by
  rw [incomingMass, outgoingMass_mk]
  exact tsum_congr fun u ↦ by
    simp [Function.comp_apply, VertexEdgeMarkedBiRootedGraphClass.swapRoots_mk]

/-- Finite-ball truncation of `outgoingMass F` summing over vertices within graph distance `R` of
the root. -/
noncomputable def outgoingMassBall {X : Type u} {Y : Type w} (R : ℕ)
    (F : VertexEdgeMarkedBiRootedGraphClass X Y → ℝ≥0∞)
    (q : VertexEdgeMarkedRootedGraphClass X Y) : ℝ≥0∞ :=
  q.lift
    (fun {_} G _ hconn o x y ↦
      ∑ v ∈ (G.finite_metricBall o R).toFinset,
        F (VertexEdgeMarkedBiRootedGraphClass.mk G hconn o v x y))
    (fun ⟨φ, ho, hx, hy⟩ ↦ by
      refine Finset.sum_bij (fun v _ ↦ φ v) ?_ ?_ ?_ ?_
      · intro v hv
        rw [(SimpleGraph.finite_metricBall _ _ _).mem_toFinset, mem_metricBall_iff] at hv ⊢
        rwa [← ho, φ.edist_eq]
      · intro _ _ _ _ heq; exact φ.injective heq
      · intro w hw
        rw [(SimpleGraph.finite_metricBall _ _ _).mem_toFinset, mem_metricBall_iff] at hw
        refine ⟨φ.symm w,
          (SimpleGraph.finite_metricBall _ _ _).mem_toFinset.mpr (mem_metricBall_iff.mpr ?_),
          φ.apply_symm_apply w⟩
        rw [← φ.edist_eq, φ.apply_symm_apply, ho]
        exact hw
      · intro v _; exact congrArg F
          (VertexEdgeMarkedBiRootedGraphClass.mk_eq_iff.mpr ⟨φ, ho, rfl, hx, hy⟩))

/-- Definitional unfolding of `SimpleGraph.outgoingMassBall`. -/
theorem outgoingMassBall_def {X : Type u} {Y : Type w} (R : ℕ)
    (F : VertexEdgeMarkedBiRootedGraphClass X Y → ℝ≥0∞) :
    outgoingMassBall R F = fun q ↦ q.lift
      (fun {_} G _ hconn o x y ↦
        ∑ v ∈ (G.finite_metricBall o R).toFinset,
          F (VertexEdgeMarkedBiRootedGraphClass.mk G hconn o v x y))
      (fun ⟨φ, ho, hx, hy⟩ ↦ by
        refine Finset.sum_bij (fun v _ ↦ φ v) ?_ ?_ ?_ ?_
        · intro v hv
          rw [(SimpleGraph.finite_metricBall _ _ _).mem_toFinset, mem_metricBall_iff] at hv ⊢
          rwa [← ho, φ.edist_eq]
        · intro _ _ _ _ heq; exact φ.injective heq
        · intro w hw
          rw [(SimpleGraph.finite_metricBall _ _ _).mem_toFinset, mem_metricBall_iff] at hw
          refine ⟨φ.symm w,
            (SimpleGraph.finite_metricBall _ _ _).mem_toFinset.mpr (mem_metricBall_iff.mpr ?_),
            φ.apply_symm_apply w⟩
          rw [← φ.edist_eq, φ.apply_symm_apply, ho]
          exact hw
        · intro v _; exact congrArg F
            (VertexEdgeMarkedBiRootedGraphClass.mk_eq_iff.mpr ⟨φ, ho, rfl, hx, hy⟩)) := by
  rfl

/-- Evaluation of `SimpleGraph.outgoingMassBall` on a representative in an arbitrary universe. -/
@[simp]
theorem outgoingMassBall_mk {X : Type u} {Y : Type w} {V : Type v} (R : ℕ)
    (F : VertexEdgeMarkedBiRootedGraphClass X Y → ℝ≥0∞)
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V)
    (x : V → X) (y : G.edgeSet → Y) :
    outgoingMassBall R F (VertexEdgeMarkedRootedGraphClass.mk G hconn o x y) =
      ∑ v ∈ (G.finite_metricBall o R).toFinset,
        F (VertexEdgeMarkedBiRootedGraphClass.mk G hconn o v x y) := by
  obtain ⟨S, H, hLF, hc, r, x', y', heq⟩ :=
    (VertexEdgeMarkedRootedGraphClass.mk G hconn o x y).exists_nat_rep
  let _ : H.LocallyFinite := hLF
  change VertexEdgeMarkedRootedGraphClass.mk H hc r x' y' = _ at heq
  have hinv : ∀ {V₁ V₂ : Type} {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {h₁ : G₁.Connected}
      {o₁ : V₁} {x₁ : V₁ → X} {y₁ : G₁.edgeSet → Y} {G₂ : SimpleGraph V₂} [G₂.LocallyFinite]
      {h₂ : G₂.Connected} {o₂ : V₂} {x₂ : V₂ → X} {y₂ : G₂.edgeSet → Y},
      (∃ φ : G₁ ≃g G₂, φ o₁ = o₂ ∧ (∀ v, x₂ (φ v) = x₁ v) ∧
        ∀ a b (hadj : G₁.Adj a b), y₂ ⟨s(φ a, φ b), φ.map_rel_iff.mpr hadj⟩ = y₁ ⟨s(a, b), hadj⟩) →
      ∑ v ∈ (G₁.finite_metricBall o₁ R).toFinset,
          F (VertexEdgeMarkedBiRootedGraphClass.mk G₁ h₁ o₁ v x₁ y₁) =
        ∑ v ∈ (G₂.finite_metricBall o₂ R).toFinset,
          F (VertexEdgeMarkedBiRootedGraphClass.mk G₂ h₂ o₂ v x₂ y₂) :=
    fun ⟨φ, ho, hx, hy⟩ ↦ by
      refine Finset.sum_bij (fun v _ ↦ φ v) ?_ ?_ ?_ ?_
      · intro v hv
        rw [(SimpleGraph.finite_metricBall _ _ _).mem_toFinset, mem_metricBall_iff] at hv ⊢
        rwa [← ho, φ.edist_eq]
      · intro _ _ _ _ heq'; exact φ.injective heq'
      · intro w hw
        rw [(SimpleGraph.finite_metricBall _ _ _).mem_toFinset, mem_metricBall_iff] at hw
        refine ⟨φ.symm w,
          (SimpleGraph.finite_metricBall _ _ _).mem_toFinset.mpr (mem_metricBall_iff.mpr ?_),
          φ.apply_symm_apply w⟩
        rw [← φ.edist_eq, φ.apply_symm_apply, ho]
        exact hw
      · intro v _; exact congrArg F
          (VertexEdgeMarkedBiRootedGraphClass.mk_eq_iff.mpr ⟨φ, ho, rfl, hx, hy⟩)
  rw [← heq, outgoingMassBall, VertexEdgeMarkedRootedGraphClass.lift_mk _ hinv]
  obtain ⟨φ, ho, hx, hy⟩ := VertexEdgeMarkedRootedGraphClass.mk_eq_iff.mp heq
  refine Finset.sum_bij (fun u _ ↦ φ u) ?_ ?_ ?_ ?_
  · intro u hu
    rw [(H.finite_metricBall r R).mem_toFinset, mem_metricBall_iff] at hu
    rw [(G.finite_metricBall o R).mem_toFinset, mem_metricBall_iff, ← ho, φ.edist_eq]
    exact hu
  · intro _ _ _ _ heq'; exact φ.injective heq'
  · intro w hw
    rw [(G.finite_metricBall o R).mem_toFinset, mem_metricBall_iff] at hw
    refine ⟨φ.symm w, (H.finite_metricBall r R).mem_toFinset.mpr (mem_metricBall_iff.mpr ?_),
      φ.apply_symm_apply w⟩
    rw [← φ.edist_eq, φ.apply_symm_apply, ho]
    exact hw
  · intro u _; exact congrArg F
      (VertexEdgeMarkedBiRootedGraphClass.mk_eq_iff.mpr ⟨φ, ho, rfl, hx, hy⟩)

/-- Monotone exhaustion of `outgoingMass F` by finite-ball truncations `outgoingMassBall R F`. -/
theorem outgoingMass_eq_iSup_outgoingMassBall {X : Type u} {Y : Type w}
    (F : VertexEdgeMarkedBiRootedGraphClass X Y → ℝ≥0∞)
    (q : VertexEdgeMarkedRootedGraphClass X Y) :
    outgoingMass F q = ⨆ R : ℕ, outgoingMassBall R F q := by
  induction q using VertexEdgeMarkedRootedGraphClass.ind with | _ V G hconn o x y =>
    rw [outgoingMass_mk]
    simp_rw [outgoingMassBall_mk]
    refine tsum_eq_iSup_sum' (fun R : ℕ ↦ (G.finite_metricBall o R).toFinset) fun t ↦ ?_
    classical
    let r : V → ℕ := fun v ↦ (hconn.preconnected o v).some.length
    refine ⟨t.sup r, fun v hv ↦ (G.finite_metricBall o (t.sup r)).mem_toFinset.mpr ?_⟩
    exact G.metricBall_mono (Finset.le_sup hv)
      (mem_metricBall_iff_exists_walk.mpr ⟨(hconn.preconnected o v).some, le_rfl⟩)

end MassTransportFunctionals

/-! ### 2. Borel Measurability of Mass-Transport Functionals -/

section Measurability

private lemma approxBiBallIso_of_approxBallIso_sup {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {V V' : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] {hconn : G.Connected} {o v : V}
    {x : V → X} {y : G.edgeSet → Y}
    {G' : SimpleGraph V'} [G'.LocallyFinite] {hconn' : G'.Connected} {o' : V'}
    {x' : V' → X} {y' : G'.edgeSet → Y} {R k K : ℕ} {δ ε : ℝ}
    (hvR : v ∈ G.metricBall o R) (hk : R + k ≤ K) (hδ_pos : 0 < δ) (hδ_le : δ ≤ ε)
    (φ : G'.induce (G'.metricBall o' K) ≃g G.induce (G.metricBall o K))
    (hr : φ ⟨o', G'.self_mem_metricBall o' K⟩ = ⟨o, G.self_mem_metricBall o K⟩)
    (hdv : ∀ u : G'.metricBall o' K, Dist.dist (x' u.1) (x (φ u).1) < min δ 1)
    (hde : ∀ a b (hadj : (G'.induce (G'.metricBall o' K)).Adj a b),
      Dist.dist (y' ⟨s(a.1, b.1), hadj⟩)
        (y ⟨s((φ a).1, (φ b).1), φ.map_rel_iff.mpr hadj⟩) < min δ 1) :
    let hvK : v ∈ G.metricBall o K := G.metricBall_mono (by omega) hvR
    let w : G'.metricBall o' K := φ.symm ⟨v, hvK⟩
    w.1 ∈ G'.metricBall o' R ∧
      (VertexEdgeMarkedBiRootedGraphClass.mk G' hconn' o' w.1 x' y').ApproxBiBallIso
        (VertexEdgeMarkedBiRootedGraphClass.mk G hconn o v x y) k ε := by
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
  have hε_pos : 0 < ε := lt_of_lt_of_le hδ_pos hδ_le
  have hmin : min δ 1 ≤ min ε 1 := min_le_min hδ_le le_rfl
  refine (VertexEdgeMarkedBiRootedGraphClass.approxBiBallIso_mk_iff hε_pos).mpr
    ⟨ψ, Subtype.ext <| by change (φ ⟨o', _⟩).1 = o; exact congrArg Subtype.val hr,
      Subtype.ext <| by
        change (φ ⟨w.1, _⟩).1 = v
        rw [show (⟨w.1, h1sub (mem_biBallSet_iff.mpr (Or.inr (G'.self_mem_metricBall w.1 k)))⟩ :
            G'.metricBall o' K) = w from Subtype.ext rfl, RelIso.apply_symm_apply],
      fun u ↦ (hdv ⟨u.1, h1sub u.2⟩).trans_le hmin,
      fun a b hadj ↦ (hde ⟨a.1, h1sub a.2⟩ ⟨b.1, h1sub b.2⟩ hadj).trans_le hmin⟩

private lemma lowerSemicontinuous_outgoingMassBall_open {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (R : ℕ)
    {U : Set (VertexEdgeMarkedBiRootedGraphClass X Y)} (hU : IsOpen U) :
    LowerSemicontinuous (outgoingMassBall R (U.indicator 1)) := by
  intro q t ht
  induction q using VertexEdgeMarkedRootedGraphClass.ind with | _ V G hconn o x y =>
    classical
    let B := (G.finite_metricBall o R).toFinset
    let S := B.filter (fun v ↦ VertexEdgeMarkedBiRootedGraphClass.mk G hconn o v x y ∈ U)
    have hcard_eq : outgoingMassBall R (U.indicator 1)
        (VertexEdgeMarkedRootedGraphClass.mk G hconn o x y) = (S.card : ℝ≥0∞) := by
      rw [outgoingMassBall_mk, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : VertexEdgeMarkedBiRootedGraphClass.mk G hconn o v x y ∈ U <;> simp [hv]
    rw [hcard_eq] at ht
    rcases S.eq_empty_or_nonempty with hS | hS
    · rw [hS, Finset.card_empty, Nat.cast_zero] at ht
      exact absurd ht not_lt_zero
    · have hex : ∀ v : S, ∃ k ε, 0 < ε ∧
          ∀ b', b'.ApproxBiBallIso
            (VertexEdgeMarkedBiRootedGraphClass.mk G hconn o v.1 x y) k ε → b' ∈ U :=
        fun v ↦ VertexEdgeMarkedBiRootedGraphClass.isOpen_iff_forall_exists_approxBiBallIso.mp
          hU _ (Finset.mem_filter.mp v.2).2
      let k : S → ℕ := fun v ↦ (hex v).choose
      let ε : S → ℝ := fun v ↦ (hex v).choose_spec.choose
      have hε_pos : ∀ v : S, 0 < ε v := fun v ↦ (hex v).choose_spec.choose_spec.1
      have hε_mem : ∀ v : S, ∀ b', b'.ApproxBiBallIso
          (VertexEdgeMarkedBiRootedGraphClass.mk G hconn o v.1 x y) (k v) (ε v) → b' ∈ U :=
        fun v ↦ (hex v).choose_spec.choose_spec.2
      let _ : Nonempty S := hS.to_subtype
      have huniv : (Finset.univ : Finset S).Nonempty := Finset.univ_nonempty
      let K : ℕ := R + Finset.univ.sup k
      let δ : ℝ := Finset.univ.inf' huniv ε
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff huniv).mpr fun v _ ↦ hε_pos v
      filter_upwards [Metric.ball_mem_nhds (VertexEdgeMarkedRootedGraphClass.mk G hconn o x y)
        (mul_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (K + 1)) (lt_min hδ_pos zero_lt_one))]
        with q' hq'
      have happrox := VertexEdgeMarkedRootedGraphClass.approxBallIso_of_dist_lt
        hδ_pos (Metric.mem_ball.mp hq')
      induction q' using VertexEdgeMarkedRootedGraphClass.ind with | _ V' G' hconn' o' x' y' =>
        obtain ⟨φ, hr, hdv, hde⟩ :=
          (VertexEdgeMarkedRootedGraphClass.approxBallIso_mk_iff hδ_pos).mp happrox
        let B' := (G'.finite_metricBall o' R).toFinset
        let S' := B'.filter (fun w ↦ VertexEdgeMarkedBiRootedGraphClass.mk G' hconn' o' w x' y' ∈ U)
        have hcard'_eq : outgoingMassBall R (U.indicator 1)
            (VertexEdgeMarkedRootedGraphClass.mk G' hconn' o' x' y') = (S'.card : ℝ≥0∞) := by
          rw [outgoingMassBall_mk, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
            Finset.sum_filter]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          by_cases hw : VertexEdgeMarkedBiRootedGraphClass.mk G' hconn' o' w x' y' ∈ U <;>
            simp [hw]
        rw [hcard'_eq]
        let f : V → V' := fun v ↦ if hv : v ∈ G.metricBall o K then (φ.symm ⟨v, hv⟩).1 else o'
        have hcard_le : S.card ≤ S'.card := by
          refine Finset.card_le_card_of_injOn f (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_)
          · have hvR : v ∈ G.metricBall o R :=
              (G.finite_metricBall o R).mem_toFinset.mp (Finset.mem_filter.mp hv).1
            have hvK : v ∈ G.metricBall o K := G.metricBall_mono (Nat.le_add_right R _) hvR
            have hk_le : R + k ⟨v, hv⟩ ≤ K :=
              Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ (⟨v, hv⟩ : S))) R
            have hδ_le : δ ≤ ε ⟨v, hv⟩ := Finset.inf'_le ε (Finset.mem_univ (⟨v, hv⟩ : S))
            obtain ⟨hwR, hbi⟩ := approxBiBallIso_of_approxBallIso_sup hvR hk_le hδ_pos hδ_le
              φ hr hdv hde
            have hf_eq : f v = (φ.symm ⟨v, hvK⟩).1 := by dsimp only [f]; split_ifs; rfl
            rw [hf_eq]
            exact Finset.mem_filter.mpr
              ⟨(G'.finite_metricBall o' R).mem_toFinset.mpr hwR, hε_mem ⟨v, hv⟩ _ hbi⟩
          · have hv₁K : v₁ ∈ G.metricBall o K := G.metricBall_mono (Nat.le_add_right R _)
              ((G.finite_metricBall o R).mem_toFinset.mp (Finset.mem_filter.mp hv₁).1)
            have hv₂K : v₂ ∈ G.metricBall o K := G.metricBall_mono (Nat.le_add_right R _)
              ((G.finite_metricBall o R).mem_toFinset.mp (Finset.mem_filter.mp hv₂).1)
            dsimp only [f] at heq
            split_ifs at heq
            exact congrArg Subtype.val (φ.symm.injective (Subtype.ext heq))
        exact lt_of_lt_of_le ht (Nat.cast_le.mpr hcard_le)

private lemma measurable_outgoingMassBall_indicator {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (R : ℕ)
    {A : Set (VertexEdgeMarkedBiRootedGraphClass X Y)} (hA : MeasurableSet A) :
    Measurable (outgoingMassBall R (A.indicator 1)) := by
  let s : Set (Set (VertexEdgeMarkedBiRootedGraphClass X Y)) := {U | IsOpen U}
  have hpi : IsPiSystem s := fun _ h1 _ h2 _ ↦ by
    simp only [s, Set.mem_ofPred_eq] at h1 h2 ⊢
    exact h1.inter h2
  refine MeasurableSpace.induction_on_inter
    (m := instMeasurableSpaceVertexEdgeMarkedBiRootedGraphClass) (s := s)
    (C := fun t _ ↦ Measurable (outgoingMassBall R (t.indicator 1))) rfl hpi ?_ ?_ ?_ ?_ A hA
  · have h0 : outgoingMassBall R ((∅ : Set (VertexEdgeMarkedBiRootedGraphClass X Y)).indicator 1) =
        fun _ ↦ 0 := by
      ext q
      induction q using VertexEdgeMarkedRootedGraphClass.ind with | _ V G hconn o x y =>
        simp
    rw [h0]
    exact measurable_const
  · intro U hU
    exact (lowerSemicontinuous_outgoingMassBall_open R hU).measurable
  · intro B hBm ih
    have huniv : Measurable (outgoingMassBall R
        ((Set.univ : Set (VertexEdgeMarkedBiRootedGraphClass X Y)).indicator 1)) :=
      (lowerSemicontinuous_outgoingMassBall_open R isOpen_univ).measurable
    let oneF : VertexEdgeMarkedBiRootedGraphClass X Y → ℝ≥0∞ := 1
    have hdiff : outgoingMassBall R (Bᶜ.indicator 1) =
        fun q ↦ outgoingMassBall R (Set.univ.indicator 1) q -
          outgoingMassBall R (B.indicator 1) q := by
      ext q
      induction q using VertexEdgeMarkedRootedGraphClass.ind with | _ V G hconn o x y =>
        simp only [outgoingMassBall_mk]
        have hsum : (∑ v ∈ (G.finite_metricBall o R).toFinset,
              Bᶜ.indicator oneF (VertexEdgeMarkedBiRootedGraphClass.mk G hconn o v x y)) +
            (∑ v ∈ (G.finite_metricBall o R).toFinset,
              B.indicator oneF (VertexEdgeMarkedBiRootedGraphClass.mk G hconn o v x y)) =
            ∑ v ∈ (G.finite_metricBall o R).toFinset,
              Set.univ.indicator oneF
                (VertexEdgeMarkedBiRootedGraphClass.mk G hconn o v x y) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hv : VertexEdgeMarkedBiRootedGraphClass.mk G hconn o v x y ∈ B <;>
            simp [oneF, hv]
        have hlt_top : (∑ v ∈ (G.finite_metricBall o R).toFinset,
            B.indicator oneF
              (VertexEdgeMarkedBiRootedGraphClass.mk G hconn o v x y)) ≠ ∞ := by
          refine ne_top_of_le_ne_top
            (ENNReal.natCast_ne_top (G.finite_metricBall o R).toFinset.card) ?_
          calc ∑ v ∈ (G.finite_metricBall o R).toFinset,
                B.indicator oneF
                  (VertexEdgeMarkedBiRootedGraphClass.mk G hconn o v x y)
            _ ≤ ∑ _ ∈ (G.finite_metricBall o R).toFinset, (1 : ℝ≥0∞) :=
                Finset.sum_le_sum fun v _ ↦ by
                  by_cases hv : VertexEdgeMarkedBiRootedGraphClass.mk G hconn o v x y ∈ B <;>
                    simp [oneF, hv]
            _ = ((G.finite_metricBall o R).toFinset.card : ℝ≥0∞) := by
                rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
        exact ENNReal.eq_sub_of_add_eq hlt_top hsum
    rw [hdiff]
    exact huniv.sub ih
  · intro f hdisj hfm ih
    let oneF : VertexEdgeMarkedBiRootedGraphClass X Y → ℝ≥0∞ := 1
    have htsum : outgoingMassBall R ((⋃ i, f i).indicator 1) =
        fun q ↦ ∑' i, outgoingMassBall R ((f i).indicator 1) q := by
      ext q
      induction q using VertexEdgeMarkedRootedGraphClass.ind with | _ V G hconn o x y =>
        classical
        simp only [outgoingMassBall_mk]
        have hind : ∀ b : VertexEdgeMarkedBiRootedGraphClass X Y,
            (⋃ i, f i).indicator oneF b = ∑' i, (f i).indicator oneF b := fun b ↦ by
          by_cases hb : b ∈ ⋃ i, f i
          · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hb
            rw [Set.indicator_of_mem hb, tsum_eq_single i₀]
            · simp [oneF, hi₀]
            · intro i hi
              have hnot : b ∉ f i := Set.disjoint_left.mp (hdisj hi.symm) hi₀
              simp [oneF, hnot]
          · rw [Set.indicator_of_notMem hb]
            have hzero : ∀ i, (f i).indicator oneF b = 0 := fun i ↦ by
              have hnot : b ∉ f i := fun hbi ↦ hb (Set.mem_iUnion.mpr ⟨i, hbi⟩)
              simp [oneF, hnot]
            simp_rw [hzero]
            exact tsum_zero.symm
        dsimp only [oneF] at hind
        simp_rw [hind]
        induction (G.finite_metricBall o R).toFinset using Finset.induction with
        | empty => simp
        | @insert v s hv ihs =>
          simp_rw [Finset.sum_insert hv]
          rw [ihs, tsum_add]
    rw [htsum]
    simp_rw [ENNReal.tsum_eq_iSup_nat]
    exact .iSup fun N ↦ (Finset.range N).measurable_fun_sum fun i _ ↦ ih i

private lemma iSup_add_iSup_of_monotone {a b : ℕ → ℝ≥0∞} (ha : Monotone a) (hb : Monotone b) :
    (⨆ n, a n) + (⨆ n, b n) = ⨆ n, (a n + b n) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ add_le_add (le_iSup a n) (le_iSup b n))
  rw [ENNReal.iSup_add]
  refine iSup_le fun m ↦ ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun n ↦ ?_
  exact (add_le_add (ha (le_max_left m n)) (hb (le_max_right m n))).trans
    (le_iSup (fun k ↦ a k + b k) (max m n))

/-- Borel measurability of the outgoing mass-transport functional `SimpleGraph.outgoingMass F`
for every Borel measurable observable `F : VertexEdgeMarkedBiRootedGraphClass X Y → ℝ≥0∞`. -/
theorem measurable_outgoingMass {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F : VertexEdgeMarkedBiRootedGraphClass X Y → ℝ≥0∞} (hF : Measurable F) :
    Measurable (outgoingMass F) := by
  refine Measurable.ennreal_induction
    (motive := fun G ↦ Measurable (outgoingMass G)) ?_ ?_ ?_ hF
  · intro c s hs
    have hsm : outgoingMass (Set.indicator s fun _ ↦ c) =
        fun q ↦ c * ⨆ R : ℕ, outgoingMassBall R (s.indicator 1) q := by
      ext q
      rw [← outgoingMass_eq_iSup_outgoingMassBall]
      induction q using VertexEdgeMarkedRootedGraphClass.ind with | _ V G hconn o x y =>
        simp only [outgoingMass_mk, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun v ↦ ?_
        by_cases hv : VertexEdgeMarkedBiRootedGraphClass.mk G hconn o v x y ∈ s <;> simp [hv]
    rw [hsm]
    exact (Measurable.iSup fun R ↦ measurable_outgoingMassBall_indicator R hs).const_mul c
  · intro f g _ _ _ ihf ihg
    have hadd : outgoingMass (f + g) = fun q ↦ outgoingMass f q + outgoingMass g q := by
      ext q
      induction q using VertexEdgeMarkedRootedGraphClass.ind with | _ V G hconn o x y =>
        simp only [outgoingMass_mk, Pi.add_apply, tsum_add]
    rw [hadd]
    exact ihf.add ihg
  · intro f _ hmono ih
    have hsup : outgoingMass (fun b ↦ ⨆ n, f n b) = fun q ↦ ⨆ n, outgoingMass (f n) q := by
      ext q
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
          exact iSup_add_iSup_of_monotone (fun m n hmn ↦ hmono hmn _)
            (fun m n hmn ↦ Finset.sum_le_sum fun u _ ↦ hmono hmn _)
    rw [hsup]
    exact .iSup ih

/-- Borel measurability of the incoming mass-transport functional `SimpleGraph.incomingMass F`
for every Borel measurable observable `F : VertexEdgeMarkedBiRootedGraphClass X Y → ℝ≥0∞`. -/
theorem measurable_incomingMass {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F : VertexEdgeMarkedBiRootedGraphClass X Y → ℝ≥0∞} (hF : Measurable F) :
    Measurable (incomingMass F) :=
  measurable_outgoingMass (hF.comp VertexEdgeMarkedBiRootedGraphClass.measurable_swapRoots)

end Measurability

/-! ### 3. Unimodular Measures and Unimodular Random Graphs -/

section Unimodularity

/-- A probability measure `μ` on `VertexEdgeMarkedRootedGraphClass X Y` is unimodular if it
satisfies the Mass-Transport Principle: for every Borel measurable `F`, expected outgoing mass
equals expected incoming mass. -/
def VertexEdgeMarkedRootedGraphClass.IsUnimodularMeasure {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (μ : Measure (VertexEdgeMarkedRootedGraphClass X Y)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ F : VertexEdgeMarkedBiRootedGraphClass X Y → ℝ≥0∞, Measurable F →
      ∫⁻ q, outgoingMass F q ∂μ = ∫⁻ q, incomingMass F q ∂μ

/-- Definitional unfolding of `VertexEdgeMarkedRootedGraphClass.IsUnimodularMeasure`. -/
theorem VertexEdgeMarkedRootedGraphClass.isUnimodularMeasure_def {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (μ : Measure (VertexEdgeMarkedRootedGraphClass X Y)) :
    VertexEdgeMarkedRootedGraphClass.IsUnimodularMeasure μ =
      (IsProbabilityMeasure μ ∧
        ∀ F : VertexEdgeMarkedBiRootedGraphClass X Y → ℝ≥0∞, Measurable F →
          ∫⁻ q, outgoingMass F q ∂μ = ∫⁻ q, incomingMass F q ∂μ) := by
  rfl

/-- A probability measure `μ` on `MarkedRootedGraphClass X` is unimodular if it satisfies the
Mass-Transport Principle for all Borel measurable `F : MarkedBiRootedGraphClass X → ℝ≥0∞`. -/
def LocalLimit.MarkedRootedGraphClass.IsUnimodularMeasure {X : Type u} [PseudoMetricSpace X]
    (μ : Measure (MarkedRootedGraphClass X)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ F : MarkedBiRootedGraphClass X → ℝ≥0∞, Measurable F →
      ∫⁻ q, outgoingMass F (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) ∂μ =
        ∫⁻ q, incomingMass F (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) ∂μ

/-- Definitional unfolding of `MarkedRootedGraphClass.IsUnimodularMeasure`. -/
theorem LocalLimit.MarkedRootedGraphClass.isUnimodularMeasure_def {X : Type u} [PseudoMetricSpace X]
    (μ : Measure (MarkedRootedGraphClass X)) :
    MarkedRootedGraphClass.IsUnimodularMeasure μ =
      (IsProbabilityMeasure μ ∧
        ∀ F : MarkedBiRootedGraphClass X → ℝ≥0∞, Measurable F →
          ∫⁻ q, outgoingMass F (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) ∂μ =
            ∫⁻ q, incomingMass F (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) ∂μ) := by
  rfl

/-- Unimodularity of `μ : Measure (MarkedRootedGraphClass X)` is equivalent to unimodularity of
its canonical pushforward `μ.map VertexEdgeMarkedRootedGraphClass.ofMarkedRooted`. -/
theorem LocalLimit.MarkedRootedGraphClass.isUnimodularMeasure_iff {X : Type u} [PseudoMetricSpace X]
    (μ : Measure (MarkedRootedGraphClass X)) :
    MarkedRootedGraphClass.IsUnimodularMeasure μ ↔
      VertexEdgeMarkedRootedGraphClass.IsUnimodularMeasure
        (μ.map VertexEdgeMarkedRootedGraphClass.ofMarkedRooted) := by
  have hof : Measurable (@VertexEdgeMarkedRootedGraphClass.ofMarkedRooted X) :=
    VertexEdgeMarkedRootedGraphClass.measurable_ofMarkedRooted
  constructor
  · rintro ⟨hprob, hmtp⟩
    refine ⟨(Measure.isProbabilityMeasure_map_iff hof.aemeasurable).mpr hprob, fun F hF ↦ ?_⟩
    rw [lintegral_map (measurable_outgoingMass hF) hof,
      lintegral_map (measurable_incomingMass hF) hof]
    exact hmtp F hF
  · rintro ⟨hprob, hmtp⟩
    refine ⟨(Measure.isProbabilityMeasure_map_iff hof.aemeasurable).mp hprob, fun F hF ↦ ?_⟩
    have h := hmtp F hF
    rwa [lintegral_map (measurable_outgoingMass hF) hof,
      lintegral_map (measurable_incomingMass hF) hof] at h

/-- A probability measure `μ` on `CountableRootedGraphClass` is unimodular if it satisfies the
Mass-Transport Principle as a measure on `MarkedRootedGraphClass Unit`. -/
abbrev CountableRootedGraphClass.IsUnimodularMeasure
    (μ : Measure CountableRootedGraphClass) : Prop :=
  MarkedRootedGraphClass.IsUnimodularMeasure μ

/-- Characterization of unimodularity for probability measures on `CountableRootedGraphClass`. -/
theorem CountableRootedGraphClass.isUnimodularMeasure_iff
    (μ : Measure CountableRootedGraphClass) :
    CountableRootedGraphClass.IsUnimodularMeasure μ ↔
      IsProbabilityMeasure μ ∧
        ∀ F : CountableBiRootedGraphClass → ℝ≥0∞, Measurable F →
          ∫⁻ q, outgoingMass F (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) ∂μ =
            ∫⁻ q, incomingMass F (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q) ∂μ :=
  Iff.rfl

/-- A random rooted graph `L : Ω → CountableRootedGraphClass` on `(Ω, Q)` is unimodular if its
law `Q.map L` is a unimodular probability measure on `CountableRootedGraphClass`. -/
def IsUnimodularRandomGraph {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (L : Ω → CountableRootedGraphClass) : Prop :=
  CountableRootedGraphClass.IsUnimodularMeasure (Q.map L)

/-- Definitional unfolding of `SimpleGraph.IsUnimodularRandomGraph`. -/
theorem isUnimodularRandomGraph_def {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (L : Ω → CountableRootedGraphClass) :
    IsUnimodularRandomGraph Q L = CountableRootedGraphClass.IsUnimodularMeasure (Q.map L) := by
  rfl

/-- Mass-Transport Principle characterization of `IsUnimodularRandomGraph Q L` on a probability
space `(Ω, Q)` for a measurable random rooted graph `L`. -/
theorem isUnimodularRandomGraph_iff {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] {L : Ω → CountableRootedGraphClass} (hL : Measurable L) :
    IsUnimodularRandomGraph Q L ↔
      ∀ F : CountableBiRootedGraphClass → ℝ≥0∞, Measurable F →
        ∫⁻ ω, outgoingMass F (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted (L ω)) ∂Q =
          ∫⁻ ω, incomingMass F (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted (L ω)) ∂Q := by
  rw [isUnimodularRandomGraph_def, CountableRootedGraphClass.isUnimodularMeasure_iff,
    and_iff_right ((Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance)]
  refine forall₂_congr fun F hF ↦ ?_
  change ∫⁻ q, (outgoingMass F ∘ VertexEdgeMarkedRootedGraphClass.ofMarkedRooted) q ∂(Q.map L) =
      ∫⁻ q, (incomingMass F ∘ VertexEdgeMarkedRootedGraphClass.ofMarkedRooted) q ∂(Q.map L) ↔ _
  rw [lintegral_map ((measurable_outgoingMass hF).comp
      VertexEdgeMarkedRootedGraphClass.measurable_ofMarkedRooted) hL,
    lintegral_map ((measurable_incomingMass hF).comp
      VertexEdgeMarkedRootedGraphClass.measurable_ofMarkedRooted) hL]
  rfl

end Unimodularity

/-! ### 4. Finite Uniform Unimodularity, Functoriality, and Infinite Witnesses -/

section ExamplesAndFunctoriality

/-- Uniformly rooting a finite connected vertex-edge-marked graph `G` yields a unimodular
probability measure on `VertexEdgeMarkedRootedGraphClass X Y`. -/
theorem isUnimodularMeasure_uniform_of_finite {X : Type u} {Y : Type w} {V : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected)
    (x : V → X) (y : G.edgeSet → Y) :
    VertexEdgeMarkedRootedGraphClass.IsUnimodularMeasure
      ((Fintype.card V : ℝ≥0∞)⁻¹ •
        ∑ u : V, Measure.dirac (VertexEdgeMarkedRootedGraphClass.mk G hconn u x y)) := by
  refine ⟨⟨?_⟩, fun F hF ↦ ?_⟩
  · rw [smul_apply, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ,
      smul_eq_mul, tsum_fintype]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
      (ENNReal.natCast_ne_top _)
  · rw [lintegral_smul_measure, lintegral_smul_measure, ← Measure.sum_fintype,
      lintegral_sum_measure, lintegral_sum_measure, smul_eq_mul, smul_eq_mul,
      tsum_fintype, tsum_fintype]
    congr 1
    simp_rw [lintegral_dirac' _ (measurable_outgoingMass hF),
      lintegral_dirac' _ (measurable_incomingMass hF), outgoingMass_mk, incomingMass_mk,
      tsum_fintype]
    exact Finset.sum_comm

/-- Continuous vertex-mark and edge-mark pushforwards preserve unimodularity on
`VertexEdgeMarkedRootedGraphClass X Y`. -/
theorem VertexEdgeMarkedRootedGraphClass.IsUnimodularMeasure.mapMarks
    {X : Type u} {Y : Type w} {X' : Type u'} {Y' : Type w'}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace X'] [PseudoMetricSpace Y']
    {μ : Measure (VertexEdgeMarkedRootedGraphClass X Y)}
    (hμ : VertexEdgeMarkedRootedGraphClass.IsUnimodularMeasure μ)
    {fX : X → X'} {fY : Y → Y'} (hfX : Continuous fX) (hfY : Continuous fY) :
    VertexEdgeMarkedRootedGraphClass.IsUnimodularMeasure
      (μ.map (VertexEdgeMarkedRootedGraphClass.mapMarks fX fY)) := by
  have _ : IsProbabilityMeasure μ := hμ.1
  have hmap_meas := VertexEdgeMarkedRootedGraphClass.measurable_mapMarks hfX hfY
  refine ⟨(Measure.isProbabilityMeasure_map_iff hmap_meas.aemeasurable).mpr hμ.1, fun F hF ↦ ?_⟩
  rw [lintegral_map (measurable_outgoingMass hF) hmap_meas,
    lintegral_map (measurable_incomingMass hF) hmap_meas]
  have hout : (fun q : VertexEdgeMarkedRootedGraphClass X Y ↦ outgoingMass F (q.mapMarks fX fY)) =
      outgoingMass (F ∘ VertexEdgeMarkedBiRootedGraphClass.mapMarks fX fY) := by
    ext q
    induction q using VertexEdgeMarkedRootedGraphClass.ind with | _ V G hconn o x y =>
      simp [Function.comp_apply, VertexEdgeMarkedBiRootedGraphClass.mapMarks_mk]
  have hin : (fun q : VertexEdgeMarkedRootedGraphClass X Y ↦ incomingMass F (q.mapMarks fX fY)) =
      incomingMass (F ∘ VertexEdgeMarkedBiRootedGraphClass.mapMarks fX fY) := by
    ext q
    induction q using VertexEdgeMarkedRootedGraphClass.ind with | _ V G hconn o x y =>
      simp [Function.comp_apply, VertexEdgeMarkedBiRootedGraphClass.mapMarks_mk]
  rw [hout, hin]
  exact hμ.2 _ (hF.comp (VertexEdgeMarkedBiRootedGraphClass.measurable_mapMarks hfX hfY))

/-- Forgetting edge marks preserves unimodularity from `VertexEdgeMarkedRootedGraphClass X Y` to
`MarkedRootedGraphClass X`. -/
theorem VertexEdgeMarkedRootedGraphClass.IsUnimodularMeasure.forgetEdgeMarks
    {X : Type u} {Y : Type w} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {μ : Measure (VertexEdgeMarkedRootedGraphClass X Y)}
    (hμ : VertexEdgeMarkedRootedGraphClass.IsUnimodularMeasure μ) :
    MarkedRootedGraphClass.IsUnimodularMeasure
      (μ.map VertexEdgeMarkedRootedGraphClass.forgetEdgeMarks) := by
  have _ : IsProbabilityMeasure μ := hμ.1
  have hf_meas := VertexEdgeMarkedRootedGraphClass.measurable_forgetEdgeMarks (X := X) (Y := Y)
  refine ⟨(Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).mpr hμ.1, fun F hF ↦ ?_⟩
  change ∫⁻ q, (outgoingMass F ∘ VertexEdgeMarkedRootedGraphClass.ofMarkedRooted) q
      ∂(μ.map VertexEdgeMarkedRootedGraphClass.forgetEdgeMarks) =
    ∫⁻ q, (incomingMass F ∘ VertexEdgeMarkedRootedGraphClass.ofMarkedRooted) q
      ∂(μ.map VertexEdgeMarkedRootedGraphClass.forgetEdgeMarks)
  rw [lintegral_map ((measurable_outgoingMass hF).comp
      VertexEdgeMarkedRootedGraphClass.measurable_ofMarkedRooted) hf_meas,
    lintegral_map ((measurable_incomingMass hF).comp
      VertexEdgeMarkedRootedGraphClass.measurable_ofMarkedRooted) hf_meas]
  have hout : (fun q : VertexEdgeMarkedRootedGraphClass X Y ↦
        (outgoingMass F ∘ VertexEdgeMarkedRootedGraphClass.ofMarkedRooted) q.forgetEdgeMarks) =
      outgoingMass (F ∘ VertexEdgeMarkedBiRootedGraphClass.forgetEdgeMarks) := by
    ext q
    induction q using VertexEdgeMarkedRootedGraphClass.ind with | _ V G hconn o x y =>
      simp [Function.comp_apply, VertexEdgeMarkedBiRootedGraphClass.forgetEdgeMarks_mk]
  have hin : (fun q : VertexEdgeMarkedRootedGraphClass X Y ↦
        (incomingMass F ∘ VertexEdgeMarkedRootedGraphClass.ofMarkedRooted) q.forgetEdgeMarks) =
      incomingMass (F ∘ VertexEdgeMarkedBiRootedGraphClass.forgetEdgeMarks) := by
    ext q
    induction q using VertexEdgeMarkedRootedGraphClass.ind with | _ V G hconn o x y =>
      simp [Function.comp_apply, VertexEdgeMarkedBiRootedGraphClass.forgetEdgeMarks_mk]
  rw [hout, hin]
  exact hμ.2 _ (hF.comp VertexEdgeMarkedBiRootedGraphClass.measurable_forgetEdgeMarks)

/-- Continuous vertex-mark pushforwards preserve unimodularity on `MarkedRootedGraphClass X`. -/
theorem LocalLimit.MarkedRootedGraphClass.IsUnimodularMeasure.mapMarks
    {X : Type u} {X' : Type u'} [PseudoMetricSpace X] [PseudoMetricSpace X']
    {μ : Measure (MarkedRootedGraphClass X)}
    (hμ : MarkedRootedGraphClass.IsUnimodularMeasure μ)
    {f : X → X'} (hf : Continuous f) :
    MarkedRootedGraphClass.IsUnimodularMeasure (μ.map (MarkedRootedGraphClass.mapMarks f)) := by
  rw [MarkedRootedGraphClass.isUnimodularMeasure_iff,
    Measure.map_map VertexEdgeMarkedRootedGraphClass.measurable_ofMarkedRooted
      (MarkedRootedGraphClass.continuous_mapMarks hf).measurable]
  have hcomp : VertexEdgeMarkedRootedGraphClass.ofMarkedRooted ∘ MarkedRootedGraphClass.mapMarks f =
      VertexEdgeMarkedRootedGraphClass.mapMarks f id ∘
        VertexEdgeMarkedRootedGraphClass.ofMarkedRooted := by
    ext q
    exact VertexEdgeMarkedRootedGraphClass.ofMarkedRooted_mapMarks f q
  rw [hcomp, ← Measure.map_map
    (VertexEdgeMarkedRootedGraphClass.measurable_mapMarks hf continuous_id)
    VertexEdgeMarkedRootedGraphClass.measurable_ofMarkedRooted]
  exact (MarkedRootedGraphClass.isUnimodularMeasure_iff μ |>.mp hμ).mapMarks hf continuous_id

/-- Forgetting vertex marks preserves unimodularity from `MarkedRootedGraphClass X` to
`CountableRootedGraphClass`. -/
theorem LocalLimit.MarkedRootedGraphClass.IsUnimodularMeasure.forgetMarks
    {X : Type u} [PseudoMetricSpace X] {μ : Measure (MarkedRootedGraphClass X)}
    (hμ : MarkedRootedGraphClass.IsUnimodularMeasure μ) :
    CountableRootedGraphClass.IsUnimodularMeasure (μ.map MarkedRootedGraphClass.forgetMarks) := by
  have hf : MarkedRootedGraphClass.forgetMarks = MarkedRootedGraphClass.mapMarks (fun _ : X ↦ ()) :=
    funext fun q ↦ MarkedRootedGraphClass.forgetMarks_def q
  rw [CountableRootedGraphClass.IsUnimodularMeasure, hf]
  exact hμ.mapMarks continuous_const

/-- The Dirac mass at the rooted two-way infinite path `ℤ` (`intLineGraph` rooted at `0`) is a
unimodular probability measure on `CountableRootedGraphClass` (an infinite unimodular witness). -/
theorem isUnimodularMeasure_dirac_intLineGraph :
    CountableRootedGraphClass.IsUnimodularMeasure
      (Measure.dirac (CountableRootedGraphClass.mk intLineGraph connected_intLineGraph 0)) := by
  let q₀ := CountableRootedGraphClass.mk intLineGraph connected_intLineGraph 0
  refine ⟨Measure.dirac.isProbabilityMeasure, fun F hF ↦ ?_⟩
  rw [lintegral_dirac' (f := fun q ↦ outgoingMass F
      (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)) _
      ((measurable_outgoingMass hF).comp
        VertexEdgeMarkedRootedGraphClass.measurable_ofMarkedRooted),
    lintegral_dirac' (f := fun q ↦ incomingMass F
      (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)) _
      ((measurable_incomingMass hF).comp
        VertexEdgeMarkedRootedGraphClass.measurable_ofMarkedRooted)]
  have hq₀ : VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q₀ =
      VertexEdgeMarkedRootedGraphClass.mk intLineGraph connected_intLineGraph 0
        (fun _ ↦ ()) (fun _ ↦ ()) := by
    simp [q₀, CountableRootedGraphClass.mk_def]
  change outgoingMass F (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q₀) =
    incomingMass F (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q₀)
  rw [hq₀, outgoingMass_mk, incomingMass_mk]
  refine tsum_congr fun k ↦ congrArg F ?_
  exact VertexEdgeMarkedBiRootedGraphClass.mk_eq_iff.mpr
    ⟨intLineGraphReflect k, by rw [intLineGraphReflect_apply, sub_zero],
      by rw [intLineGraphReflect_apply, sub_self], fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The Dirac mass at the 3-vertex path graph `pathGraph 3` rooted at an endpoint `0 : Fin 3` is
not unimodular, witnessing that unimodularity fails for deterministic non-transitive graphs. -/
theorem not_isUnimodularMeasure_dirac_path_three :
    ¬ CountableRootedGraphClass.IsUnimodularMeasure
      (Measure.dirac (CountableRootedGraphClass.mk (pathGraph 3)
        (connected_pathGraph.mpr (by decide)) 0)) := by
  intro h
  have hc : (pathGraph 3).Connected := connected_pathGraph.mpr (by decide)
  let q₃ := CountableRootedGraphClass.mk (pathGraph 3) hc 0
  let b₀ : CountableBiRootedGraphClass :=
    VertexEdgeMarkedBiRootedGraphClass.mk (pathGraph 3) hc 0 1 (fun _ ↦ ()) (fun _ ↦ ())
  let F : CountableBiRootedGraphClass → ℝ≥0∞ := ({b₀} : Set CountableBiRootedGraphClass).indicator 1
  have hF : Measurable F := measurable_const.indicator (measurableSet_singleton b₀)
  have hmtp := h.2 F hF
  rw [lintegral_dirac' (f := fun q ↦ outgoingMass F
      (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)) _
      ((measurable_outgoingMass hF).comp
        VertexEdgeMarkedRootedGraphClass.measurable_ofMarkedRooted),
    lintegral_dirac' (f := fun q ↦ incomingMass F
      (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q)) _
      ((measurable_incomingMass hF).comp
        VertexEdgeMarkedRootedGraphClass.measurable_ofMarkedRooted)]
    at hmtp
  change outgoingMass F (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q₃) =
    incomingMass F (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q₃) at hmtp
  have hq₃ : VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q₃ =
      VertexEdgeMarkedRootedGraphClass.mk (pathGraph 3) hc 0 (fun _ ↦ ()) (fun _ ↦ ()) := by
    simp [q₃, CountableRootedGraphClass.mk_def]
  rw [hq₃, outgoingMass_mk, incomingMass_mk, tsum_fintype, tsum_fintype,
    Fin.sum_univ_three, Fin.sum_univ_three] at hmtp
  have h00 : VertexEdgeMarkedBiRootedGraphClass.mk (pathGraph 3) hc 0 0
      (fun _ ↦ ()) (fun _ ↦ ()) ≠ b₀ := by
    intro heq
    obtain ⟨φ, hφ0, hφ1, _, _⟩ := VertexEdgeMarkedBiRootedGraphClass.mk_eq_iff.mp heq
    exact absurd (hφ0.symm.trans hφ1) (by decide)
  have h01 : VertexEdgeMarkedBiRootedGraphClass.mk (pathGraph 3) hc 0 1
      (fun _ ↦ ()) (fun _ ↦ ()) = b₀ := rfl
  have h02 : VertexEdgeMarkedBiRootedGraphClass.mk (pathGraph 3) hc 0 2
      (fun _ ↦ ()) (fun _ ↦ ()) ≠ b₀ := by
    intro heq
    obtain ⟨φ, hφ0, hφ2, _, _⟩ := VertexEdgeMarkedBiRootedGraphClass.mk_eq_iff.mp heq
    have hadj : (pathGraph 3).Adj 0 2 := φ.map_rel_iff.mp (by rw [hφ0, hφ2]; decide)
    exact absurd hadj (by decide)
  have h10 : VertexEdgeMarkedBiRootedGraphClass.mk (pathGraph 3) hc 1 0
      (fun _ ↦ ()) (fun _ ↦ ()) ≠ b₀ := by
    intro heq
    obtain ⟨φ, hφ1, hφ0, _, _⟩ := VertexEdgeMarkedBiRootedGraphClass.mk_eq_iff.mp heq
    have hadj1 : (pathGraph 3).Adj (φ 1) (φ 2) :=
      φ.map_rel_iff.mpr (by decide : (pathGraph 3).Adj 1 2)
    rw [hφ1] at hadj1
    have h2 : φ 2 = 2 := by
      have hne0 : φ 2 ≠ 0 := hφ1 ▸ φ.injective.ne (by decide)
      have hne1 : φ 2 ≠ 1 := hφ0 ▸ φ.injective.ne (by decide)
      match h2eq : φ 2 with
      | 0 => exact absurd h2eq hne0
      | 1 => exact absurd h2eq hne1
      | 2 => rfl
    rw [h2] at hadj1
    exact absurd hadj1 (by decide)
  have h20 : VertexEdgeMarkedBiRootedGraphClass.mk (pathGraph 3) hc 2 0
      (fun _ ↦ ()) (fun _ ↦ ()) ≠ b₀ := by
    intro heq
    obtain ⟨φ, hφ2, hφ0, _, _⟩ := VertexEdgeMarkedBiRootedGraphClass.mk_eq_iff.mp heq
    have hadj : (pathGraph 3).Adj 2 0 := φ.map_rel_iff.mp (by rw [hφ2, hφ0]; decide)
    exact absurd hadj (by decide)
  simp only [F, Set.indicator_of_mem (Set.mem_singleton_iff.mpr h01),
    Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr h00),
    Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr h02),
    Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr h10),
    Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr h20),
    Pi.one_apply, zero_add, add_zero] at hmtp
  exact one_ne_zero hmtp

end ExamplesAndFunctoriality

end SimpleGraph

end
