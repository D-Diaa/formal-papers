module

public import PaperLib.Combinatorics.LocalGraphTopology.Completeness
public import PaperLib.Combinatorics.SimpleGraph.LocalLimit.MarkedRootedMetric
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Polish Space Structure, Bounded-Degree Compactness, and Cycle Limits on Marked Rooted Graphs

Establishes the Polish metric topology of `SimpleGraph.LocalLimit.MarkedRootedGraphClass X` and its
unmarked specialization `SimpleGraph.CountableRootedGraphClass` under standard Lean axioms:

1. **Unmarked homeomorphism and bounded-degree compactness**: constructs the canonical bijection
   and homeomorphism between `CountableRootedGraphClass` (under the $2^{-k}$ series metric) and
   `LocallyFiniteRootedClass` (under the $\exp(-r)$ ultrametric), proves compatibility of
   combinatorial ball truncations and sequential local convergence, and deduces compactness and
   closedness of uniformly bounded-degree graph classes.
2. **Finite-ball approximation and separability**: proves exponential ball-approximation bounds
   `dist (q.ball (k + 1)) q ≤ 2⁻¹ ^ (k + 1)`, convergence `q.ball k → q`, density of finite marked
   rooted graphs, and `SeparableSpace (MarkedRootedGraphClass X)` whenever `X` is separable.
3. **Contractive mark-forgetting, completeness, and Polishness**: proves that `forgetMarks` is
   $1$-Lipschitz (hence uniformly continuous and Cauchy-preserving), constructs projective limits
   of Cauchy sequences in `MarkedRootedGraphClass X` via Tychonoff coherence of rooted ball
   isomorphisms and geometric mark convergence, and deduces `CompleteSpace` and `PolishSpace`.
4. **Cycle-to-line local limit witness**: proves exact `k`-ball agreement for `2 * k ≤ n` and
   local convergence of rooted cycle graphs `cycleGraph (n + 3)` to `SimpleGraph.intLineGraph`.

## Main declarations

* `SimpleGraph.CountableRootedGraphClass.equivLocallyFiniteRootedClass`,
  `SimpleGraph.CountableRootedGraphClass.equivLocallyFiniteRootedClass_ball`,
  `SimpleGraph.CountableRootedGraphClass.ball_eq_iff_ballClass_eq`,
  `SimpleGraph.CountableRootedGraphClass.tendsto_equivLocallyFiniteRootedClass_atTop_iff`,
  `SimpleGraph.CountableRootedGraphClass.homeomorphLocallyFiniteRootedClass`.
* `SimpleGraph.CountableRootedGraphClass.hasBoundedDegree_iff_exists_rep`,
  `SimpleGraph.CountableRootedGraphClass.isCompact_hasBoundedDegree`,
  `SimpleGraph.CountableRootedGraphClass.isClosed_hasBoundedDegree`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.isClosed_hasBoundedDegree`.
* `SimpleGraph.LocalLimit.MarkedRootedGraphClass.dist_le_of_ball_eq`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.dist_ball_succ_le`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.tendsto_ball_atTop`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.dense_isFiniteGraph`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.instSeparableSpace`.
* `SimpleGraph.LocalLimit.MarkedRootedGraphClass.ballDiscrepancy_forgetMarks_le`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.dist_forgetMarks_le`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.lipschitzWith_forgetMarks`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.uniformContinuous_forgetMarks`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.forgetMarks_ball_eq_of_dist_lt`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.cauchySeq_forgetMarks`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.instCompleteSpace`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.polishSpace`,
  `SimpleGraph.CountableRootedGraphClass.polishSpace`.
* `SimpleGraph.ball_cycleGraph_eq_ball_intLineGraph`,
  `SimpleGraph.tendsto_cycleGraph_intLineGraph`.
-/

public section

universe u v v₁ v₂

namespace SimpleGraph

open LocalLimit

/-! ### 1. Homeomorphism with `LocallyFiniteRootedClass` and Bounded-Degree Compactness -/

section UnmarkedHomeomorphismAndCompactness

private noncomputable def toLocallyFiniteAux {V : Type} (G : SimpleGraph V) [G.LocallyFinite]
    (hconn : G.Connected) (o : V) : LocallyFiniteRootedClass :=
  let _ : Countable V := hconn.countable_of_locallyFinite
  let rcg := RootedCountableGraph.ofCountable G hconn o
  ⟨RootedCountableClass.mk rcg, (RootedCountableClass.isLocallyFinite_mk rcg).mpr
    ((RootedCountableGraph.ofCountablePointedIso G hconn o).toIso.isLocallyFinite_iff.mp
      IsLocallyFinite.of_locallyFinite)⟩

private lemma toLocallyFiniteAux_congr {V₁ V₂ : Type}
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {h₁ : G₁.Connected} {o₁ : V₁} {x₁ : V₁ → Unit}
    {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {h₂ : G₂.Connected} {o₂ : V₂} {x₂ : V₂ → Unit}
    (h : ∃ φ : G₁ ≃g G₂, φ o₁ = o₂ ∧ ∀ u, x₂ (φ u) = x₁ u) :
    toLocallyFiniteAux G₁ h₁ o₁ = toLocallyFiniteAux G₂ h₂ o₂ := by
  obtain ⟨φ, hr, -⟩ := h
  let _ : Countable V₁ := h₁.countable_of_locallyFinite
  let _ : Countable V₂ := h₂.countable_of_locallyFinite
  refine Subtype.ext (RootedCountableClass.mk_eq_iff.mpr ?_)
  exact ⟨((RootedCountableGraph.ofCountablePointedIso G₁ h₁ o₁).symm.trans ⟨φ, hr⟩).trans
    (RootedCountableGraph.ofCountablePointedIso G₂ h₂ o₂)⟩

private noncomputable def toLocallyFiniteClass
    (q : CountableRootedGraphClass) : LocallyFiniteRootedClass :=
  MarkedRootedGraphClass.lift (fun G _ hconn o _ ↦ toLocallyFiniteAux G hconn o)
    (fun h ↦ toLocallyFiniteAux_congr h) q

private lemma toLocallyFiniteClass_mk_small {V : Type} (G : SimpleGraph V) [G.LocallyFinite]
    (hconn : G.Connected) (o : V) :
    toLocallyFiniteClass (CountableRootedGraphClass.mk G hconn o) =
      toLocallyFiniteAux G hconn o := by
  unfold toLocallyFiniteClass
  rw [CountableRootedGraphClass.mk_def, MarkedRootedGraphClass.lift_mk]

private noncomputable def ofRootedCountableGraphAux
    (x : RootedCountableGraph) : CountableRootedGraphClass := by
  classical
  exact if hx : x.IsLocallyFinite then
    @CountableRootedGraphClass.mk x.verts x.graph
      (Classical.choice (isLocallyFinite_iff_nonempty_locallyFinite.mp hx)) x.connected x.root
  else
    CountableRootedGraphClass.mk (⊥ : SimpleGraph Unit) connected_bot_unit ()

private lemma ofRootedCountableGraphAux_congr {x y : RootedCountableGraph} (h : x.IsIso y) :
    ofRootedCountableGraphAux x = ofRootedCountableGraphAux y := by
  classical
  unfold ofRootedCountableGraphAux
  by_cases hx : x.IsLocallyFinite
  · have hy : y.IsLocallyFinite := h.isLocallyFinite_iff.mp hx
    simp only [hx, hy, ↓reduceDIte]
    obtain ⟨e⟩ := h
    exact @CountableRootedGraphClass.mk_eq_iff x.verts y.verts x.graph
      (Classical.choice (isLocallyFinite_iff_nonempty_locallyFinite.mp hx)) x.connected x.root
      y.graph (Classical.choice (isLocallyFinite_iff_nonempty_locallyFinite.mp hy))
      y.connected y.root |>.mpr ⟨e.toIso, e.map_root⟩
  · have hy : ¬ y.IsLocallyFinite := fun hy' ↦ hx (h.isLocallyFinite_iff.mpr hy')
    simp only [hx, hy, ↓reduceDIte]

private lemma ofRootedCountableGraphAux_eq_mk (x : RootedCountableGraph)
    [instLF : x.graph.LocallyFinite] :
    ofRootedCountableGraphAux x = CountableRootedGraphClass.mk x.graph x.connected x.root := by
  classical
  have hx : x.IsLocallyFinite := IsLocallyFinite.of_locallyFinite
  unfold ofRootedCountableGraphAux
  simp only [hx, ↓reduceDIte]
  exact @CountableRootedGraphClass.mk_eq_iff x.verts x.verts x.graph
    (Classical.choice (isLocallyFinite_iff_nonempty_locallyFinite.mp hx)) x.connected x.root
    x.graph instLF x.connected x.root |>.mpr ⟨Iso.refl, rfl⟩

private noncomputable def ofLocallyFiniteClass
    (c : LocallyFiniteRootedClass) : CountableRootedGraphClass :=
  RootedCountableClass.lift ofRootedCountableGraphAux
    (fun _ _ h ↦ ofRootedCountableGraphAux_congr h) c.1

/-- Canonical bijection between `CountableRootedGraphClass` and `LocallyFiniteRootedClass`. -/
noncomputable def CountableRootedGraphClass.equivLocallyFiniteRootedClass :
    CountableRootedGraphClass ≃ LocallyFiniteRootedClass where
  toFun := toLocallyFiniteClass
  invFun := ofLocallyFiniteClass
  left_inv q := by
    induction q using CountableRootedGraphClass.ind with
    | _ V G hconn o =>
      rw [toLocallyFiniteClass_mk_small]
      unfold ofLocallyFiniteClass toLocallyFiniteAux
      let _ : Countable V := hconn.countable_of_locallyFinite
      let rcg := RootedCountableGraph.ofCountable G hconn o
      have hrcg : rcg.IsLocallyFinite :=
        (RootedCountableGraph.ofCountablePointedIso G hconn o).toIso.isLocallyFinite_iff.mp
          IsLocallyFinite.of_locallyFinite
      have _ : rcg.graph.LocallyFinite :=
        Classical.choice (isLocallyFinite_iff_nonempty_locallyFinite.mp hrcg)
      rw [RootedCountableClass.lift_mk, ofRootedCountableGraphAux_eq_mk,
        CountableRootedGraphClass.mk_eq_iff]
      exact ⟨(RootedCountableGraph.ofCountablePointedIso G hconn o).symm.toIso,
        (RootedCountableGraph.ofCountablePointedIso G hconn o).symm.map_root⟩
  right_inv c := by
    obtain ⟨x, hx⟩ := RootedCountableClass.exists_rep c.1
    have hxLF : x.IsLocallyFinite := (RootedCountableClass.isLocallyFinite_mk x).mp (hx ▸ c.2)
    have _ : x.graph.LocallyFinite :=
      Classical.choice (isLocallyFinite_iff_nonempty_locallyFinite.mp hxLF)
    apply Subtype.ext
    have hinv : ofLocallyFiniteClass c =
        CountableRootedGraphClass.mk x.graph x.connected x.root := by
      unfold ofLocallyFiniteClass
      rw [← hx, RootedCountableClass.lift_mk, ofRootedCountableGraphAux_eq_mk]
    rw [hinv, toLocallyFiniteClass_mk_small]
    dsimp only [toLocallyFiniteAux]
    rw [← hx, RootedCountableClass.mk_eq_iff]
    let _ : Countable x.verts := x.connected.countable_of_locallyFinite
    exact ⟨(RootedCountableGraph.ofCountablePointedIso x.graph x.connected x.root).symm⟩

@[simp]
theorem CountableRootedGraphClass.equivLocallyFiniteRootedClass_mk_val {V : Type v} [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V) :
    (CountableRootedGraphClass.equivLocallyFiniteRootedClass
      (CountableRootedGraphClass.mk G hconn o)).1 =
      RootedCountableClass.mk (RootedCountableGraph.ofCountable G hconn o) := by
  obtain ⟨S, H, hLF, hc, r, y, heq⟩ := (CountableRootedGraphClass.mk G hconn o).exists_nat_rep
  have hy : y = fun _ ↦ () := funext fun _ ↦ Subsingleton.elim _ _
  have heq' : @CountableRootedGraphClass.mk S H hLF hc r =
      CountableRootedGraphClass.mk G hconn o := by
    simpa only [hy, ← CountableRootedGraphClass.mk_def] using heq
  let _ : H.LocallyFinite := hLF
  obtain ⟨φ, hr⟩ := CountableRootedGraphClass.mk_eq_iff.mp heq'
  rw [← heq']
  unfold CountableRootedGraphClass.equivLocallyFiniteRootedClass
  dsimp only [Equiv.coe_fn_mk]
  rw [toLocallyFiniteClass_mk_small]
  dsimp only [toLocallyFiniteAux]
  let _ : Countable S := hc.countable_of_locallyFinite
  rw [RootedCountableClass.mk_eq_iff]
  exact ⟨((RootedCountableGraph.ofCountablePointedIso H hc r).symm.trans ⟨φ, hr⟩).trans
    (RootedCountableGraph.ofCountablePointedIso G hconn o)⟩

/-- Explicit inverse evaluation of `equivLocallyFiniteRootedClass` on a locally finite
`RootedCountableGraph`. -/
theorem CountableRootedGraphClass.equivLocallyFiniteRootedClass_symm_mk
    (x : RootedCountableGraph) [x.graph.LocallyFinite]
    (hx : (RootedCountableClass.mk x).IsLocallyFinite) :
    CountableRootedGraphClass.equivLocallyFiniteRootedClass.symm ⟨RootedCountableClass.mk x, hx⟩ =
      CountableRootedGraphClass.mk x.graph x.connected x.root := by
  change ofLocallyFiniteClass ⟨RootedCountableClass.mk x, hx⟩ = _
  unfold ofLocallyFiniteClass
  rw [RootedCountableClass.lift_mk, ofRootedCountableGraphAux_eq_mk]

private def metricBallPointedIsoClosedBall {V : Type v} (G : SimpleGraph V) (o : V) (r : ℕ) :
    PointedIso (G.induce (G.metricBall o r)) ⟨o, G.self_mem_metricBall o r⟩
      (G.closedBallGraph o r) (G.closedBallRoot o r) where
  toIso :=
    { toFun := fun u ↦ ⟨u.1, mem_closedBallSet.mpr (mem_metricBall_iff.mp u.2)⟩
      invFun := fun u ↦ ⟨u.1, mem_metricBall_iff.mpr (mem_closedBallSet.mp u.2)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  map_root' := Subtype.ext rfl

/-- `equivLocallyFiniteRootedClass` intertwines `MarkedRootedGraphClass.ball` with
`RootedCountableClass.ballClass`. -/
@[simp]
theorem CountableRootedGraphClass.equivLocallyFiniteRootedClass_ball
    (q : CountableRootedGraphClass) (r : ℕ) :
    (CountableRootedGraphClass.equivLocallyFiniteRootedClass (q.ball r)).1 =
      (CountableRootedGraphClass.equivLocallyFiniteRootedClass q).1.ballClass r := by
  induction q using CountableRootedGraphClass.ind with
  | _ V G hconn o =>
    have _ : Countable (G.metricBall o r) := Subtype.countable
    rw [CountableRootedGraphClass.ball_mk,
      CountableRootedGraphClass.equivLocallyFiniteRootedClass_mk_val,
      CountableRootedGraphClass.equivLocallyFiniteRootedClass_mk_val,
      RootedCountableClass.ballClass_mk, RootedCountableClass.mk_eq_iff]
    let e := RootedCountableGraph.ofCountablePointedIso G hconn o
    let rcg := RootedCountableGraph.ofCountable G hconn o
    exact ⟨(((RootedCountableGraph.ofCountablePointedIso (G.induce (G.metricBall o r))
        (G.connected_induce_metricBall o r) ⟨o, G.self_mem_metricBall o r⟩).symm.trans
        (metricBallPointedIsoClosedBall G o r)).trans (e.restrictClosedBall r)).trans
      (rcg.closedBallPointedIso r).symm⟩

/-- Equality of `r`-balls in `CountableRootedGraphClass` is equivalent to equality of
`ballClass r` under `equivLocallyFiniteRootedClass`. -/
theorem CountableRootedGraphClass.ball_eq_iff_ballClass_eq
    (q₁ q₂ : CountableRootedGraphClass) (r : ℕ) :
    q₁.ball r = q₂.ball r ↔
      (CountableRootedGraphClass.equivLocallyFiniteRootedClass q₁).1.ballClass r =
        (CountableRootedGraphClass.equivLocallyFiniteRootedClass q₂).1.ballClass r := by
  rw [← CountableRootedGraphClass.equivLocallyFiniteRootedClass_ball,
    ← CountableRootedGraphClass.equivLocallyFiniteRootedClass_ball, ← Subtype.ext_iff,
    CountableRootedGraphClass.equivLocallyFiniteRootedClass.apply_eq_iff_eq]

/-- Sequential convergence in `LocallyFiniteRootedClass` along `equivLocallyFiniteRootedClass` is
equivalent to convergence in `CountableRootedGraphClass`. -/
theorem CountableRootedGraphClass.tendsto_equivLocallyFiniteRootedClass_atTop_iff
    {qs : ℕ → CountableRootedGraphClass} {q : CountableRootedGraphClass} :
    Filter.Tendsto (fun n ↦ CountableRootedGraphClass.equivLocallyFiniteRootedClass (qs n))
        Filter.atTop (nhds (CountableRootedGraphClass.equivLocallyFiniteRootedClass q)) ↔
      Filter.Tendsto qs Filter.atTop (nhds q) := by
  rw [LocallyFiniteRootedClass.tendsto_atTop_iff,
    CountableRootedGraphClass.tendsto_nhds_iff_tendstoLocally,
    CountableRootedGraphClass.tendstoLocally_def]
  refine forall_congr' fun r ↦ ?_
  rw [Filter.eventually_atTop]
  exact exists_congr fun N ↦ forall_congr' fun n ↦ forall_congr' fun _ ↦
    (CountableRootedGraphClass.ball_eq_iff_ballClass_eq (qs n) q r).symm

/-- Canonical homeomorphism between `CountableRootedGraphClass` and `LocallyFiniteRootedClass`. -/
noncomputable def CountableRootedGraphClass.homeomorphLocallyFiniteRootedClass :
    CountableRootedGraphClass ≃ₜ LocallyFiniteRootedClass where
  toEquiv := CountableRootedGraphClass.equivLocallyFiniteRootedClass
  continuous_toFun := continuous_iff_seqContinuous.mpr fun _ _ h ↦
    CountableRootedGraphClass.tendsto_equivLocallyFiniteRootedClass_atTop_iff.mpr h
  continuous_invFun := continuous_iff_seqContinuous.mpr fun cs c h ↦ by
    let e := CountableRootedGraphClass.equivLocallyFiniteRootedClass
    refine CountableRootedGraphClass.tendsto_equivLocallyFiniteRootedClass_atTop_iff.mp ?_
    have hcomp : (fun n ↦ e (e.symm (cs n))) = cs := funext fun n ↦ e.apply_symm_apply (cs n)
    change Filter.Tendsto (fun n ↦ e (e.symm (cs n))) Filter.atTop (nhds (e (e.symm c)))
    rwa [hcomp, e.apply_symm_apply]

@[simp]
theorem CountableRootedGraphClass.toEquiv_homeomorphLocallyFiniteRootedClass :
    CountableRootedGraphClass.homeomorphLocallyFiniteRootedClass.toEquiv =
      CountableRootedGraphClass.equivLocallyFiniteRootedClass := by rfl

@[simp]
theorem CountableRootedGraphClass.coe_homeomorphLocallyFiniteRootedClass :
    (CountableRootedGraphClass.homeomorphLocallyFiniteRootedClass :
      CountableRootedGraphClass → LocallyFiniteRootedClass) =
      CountableRootedGraphClass.equivLocallyFiniteRootedClass := by rfl

@[simp]
theorem CountableRootedGraphClass.coe_homeomorphLocallyFiniteRootedClass_symm :
    (CountableRootedGraphClass.homeomorphLocallyFiniteRootedClass.symm :
      LocallyFiniteRootedClass → CountableRootedGraphClass) =
      CountableRootedGraphClass.equivLocallyFiniteRootedClass.symm := by rfl

private lemma encard_neighborSet_eq_of_iso {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) (u : V₁) :
    (G₁.neighborSet u).encard = (G₂.neighborSet (φ u)).encard := by
  rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
  exact ENat.card_congr
    { toFun := fun w ↦ ⟨φ w.1, φ.map_rel_iff'.mpr w.2⟩
      invFun := fun z ↦ ⟨φ.symm z.1, φ.map_rel_iff'.mp (by
        have hz : G₂.Adj (φ u) z.1 := z.2
        rwa [← RelIso.apply_symm_apply φ z.1] at hz)⟩
      left_inv := fun w ↦ Subtype.ext (RelIso.symm_apply_apply φ w.1)
      right_inv := fun z ↦ Subtype.ext (RelIso.apply_symm_apply φ z.1) }

private lemma encard_neighborSet_eq_degree {V : Type v} (G : SimpleGraph V) [G.LocallyFinite]
    (u : V) : (G.neighborSet u).encard = (G.degree u : ℕ∞) := by
  rw [← ENat.card_coe_set_eq, ENat.card_eq_coe_fintype_card, G.card_neighborSet_eq_degree]

/-- `HasBoundedDegree D` on `CountableRootedGraphClass` matches existence of a bounded-degree
representative in `LocallyFiniteRootedClass`. -/
theorem CountableRootedGraphClass.hasBoundedDegree_iff_exists_rep
    (D : ℕ) (q : CountableRootedGraphClass) :
    q.HasBoundedDegree D ↔
      ∃ y : RootedCountableGraph,
        RootedCountableClass.mk y =
          (CountableRootedGraphClass.equivLocallyFiniteRootedClass q).1 ∧
        ∀ v : y.verts, (y.graph.neighborSet v).encard ≤ (D : ℕ∞) := by
  induction q using CountableRootedGraphClass.ind with
  | _ V G hconn o =>
    rw [CountableRootedGraphClass.hasBoundedDegree_mk_iff,
      CountableRootedGraphClass.equivLocallyFiniteRootedClass_mk_val]
    let rcg := RootedCountableGraph.ofCountable G hconn o
    let e := (RootedCountableGraph.ofCountablePointedIso G hconn o).toIso
    refine ⟨fun hdeg ↦ ⟨rcg, rfl, fun v ↦ ?_⟩, fun ⟨y, hy, hdeg⟩ u ↦ ?_⟩
    · rw [← RelIso.apply_symm_apply e v, ← encard_neighborSet_eq_of_iso e,
        encard_neighborSet_eq_degree]
      exact Nat.cast_le.mpr (hdeg _)
    · obtain ⟨pIso⟩ := RootedCountableClass.mk_eq_iff.mp hy
      let ψ : G ≃g y.graph := e.trans pIso.symm.toIso
      have hle : (G.degree u : ℕ∞) ≤ (D : ℕ∞) := by
        rw [← encard_neighborSet_eq_degree, encard_neighborSet_eq_of_iso ψ]
        exact hdeg (ψ u)
      exact Nat.cast_le.mp hle

/-- Uniformly bounded-degree rooted graph classes form a compact subset of
`CountableRootedGraphClass`. -/
theorem CountableRootedGraphClass.isCompact_hasBoundedDegree (D : ℕ) :
    IsCompact {q : CountableRootedGraphClass | q.HasBoundedDegree D} := by
  have hset : {q : CountableRootedGraphClass | q.HasBoundedDegree D} =
      CountableRootedGraphClass.homeomorphLocallyFiniteRootedClass.symm ''
        {x : LocallyFiniteRootedClass |
          ∃ y : RootedCountableGraph,
            RootedCountableClass.mk y = x.1 ∧
              ∀ v : y.verts, (y.graph.neighborSet v).encard ≤ (D : ℕ∞)} := by
    ext q
    simp only [Set.mem_ofPred_eq, CountableRootedGraphClass.hasBoundedDegree_iff_exists_rep,
      CountableRootedGraphClass.coe_homeomorphLocallyFiniteRootedClass_symm, Set.mem_image]
    exact ⟨fun h ↦ ⟨CountableRootedGraphClass.equivLocallyFiniteRootedClass q, h,
        CountableRootedGraphClass.equivLocallyFiniteRootedClass.symm_apply_apply q⟩,
      fun ⟨x, hx, hxq⟩ ↦ by
        rwa [← hxq, CountableRootedGraphClass.equivLocallyFiniteRootedClass.apply_symm_apply]⟩
  rw [hset]
  exact (isCompact_locallyFiniteRootedClass_degree_le D).image
    CountableRootedGraphClass.homeomorphLocallyFiniteRootedClass.symm.continuous

/-- Uniformly bounded-degree rooted graph classes form a closed subset of
`CountableRootedGraphClass`. -/
theorem CountableRootedGraphClass.isClosed_hasBoundedDegree (D : ℕ) :
    IsClosed {q : CountableRootedGraphClass | q.HasBoundedDegree D} :=
  (CountableRootedGraphClass.isCompact_hasBoundedDegree D).isClosed

@[simp]
theorem LocalLimit.MarkedRootedGraphClass.hasBoundedDegree_forgetMarks_iff {X : Type u} (D : ℕ)
    (q : MarkedRootedGraphClass X) :
    q.forgetMarks.HasBoundedDegree D ↔ q.HasBoundedDegree D := by
  induction q using MarkedRootedGraphClass.ind with
  | _ V G hconn o x => simp

/-- For any pseudometric mark space `X`, uniformly bounded-degree classes form a closed subset of
`MarkedRootedGraphClass X`. -/
theorem LocalLimit.MarkedRootedGraphClass.isClosed_hasBoundedDegree {X : Type u}
    [PseudoMetricSpace X]
    (D : ℕ) : IsClosed {q : MarkedRootedGraphClass X | q.HasBoundedDegree D} := by
  have hset : {q : MarkedRootedGraphClass X | q.HasBoundedDegree D} =
      MarkedRootedGraphClass.forgetMarks ⁻¹'
        {q : CountableRootedGraphClass | q.HasBoundedDegree D} := by
    ext q; simp
  rw [hset]
  exact (CountableRootedGraphClass.isClosed_hasBoundedDegree D).preimage
    MarkedRootedGraphClass.continuous_forgetMarks

end UnmarkedHomeomorphismAndCompactness

/-! ### 2. Finite-Ball Approximation and Separability of `MarkedRootedGraphClass X` -/

section Separability

/-- If two marked rooted graph classes have identical `(k + 1)`-balls, their local distance is at
most `2⁻¹ ^ (k + 1)`. -/
theorem LocalLimit.MarkedRootedGraphClass.dist_le_of_ball_eq {X : Type u} [PseudoMetricSpace X]
    {q₁ q₂ : MarkedRootedGraphClass X} {k : ℕ} (h : q₁.ball (k + 1) = q₂.ball (k + 1)) :
    Dist.dist q₁ q₂ ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
  have hzero : q₁.ballDiscrepancy q₂ (k + 1) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (q₁.ballDiscrepancy_nonneg q₂ (k + 1))
    rw [zero_add]
    let δ : ℝ := min ε 1
    have hδ_pos : 0 < δ := lt_min hε zero_lt_one
    have happ : q₁.ApproxBallIso q₂ (k + 1) δ := by
      revert h
      induction q₁ using MarkedRootedGraphClass.ind with
      | _ V₁ G₁ h₁ o₁ x₁ =>
        induction q₂ using MarkedRootedGraphClass.ind with
        | _ V₂ G₂ h₂ o₂ x₂ =>
          rw [MarkedRootedGraphClass.ball_mk, MarkedRootedGraphClass.ball_mk,
            MarkedRootedGraphClass.mk_eq_iff, MarkedRootedGraphClass.approxBallIso_mk_iff]
          rintro ⟨φ, hr, hm⟩
          exact ⟨φ, hr, fun v ↦ by rw [hm v]; simpa using hδ_pos⟩
    exact ((q₁.ballDiscrepancy_lt_iff q₂ (k + 1) (min_le_right ε 1)).mpr happ).le.trans
      (min_le_left ε 1)
  simpa using MarkedRootedGraphClass.dist_le_of_ballDiscrepancy_le hzero.le

/-- Quantitative truncation bound: the `(k + 1)`-ball of `q` is within distance `2⁻¹ ^ (k + 1)`
of `q`. -/
theorem LocalLimit.MarkedRootedGraphClass.dist_ball_succ_le {X : Type u} [PseudoMetricSpace X]
    (q : MarkedRootedGraphClass X) (k : ℕ) :
    Dist.dist (q.ball (k + 1)) q ≤ (2 : ℝ)⁻¹ ^ (k + 1) :=
  MarkedRootedGraphClass.dist_le_of_ball_eq (q.ball_idem (k + 1))

/-- Every marked rooted graph class is the limit of its finite-radius ball truncations
`q.ball k` as `k → ∞`. -/
theorem LocalLimit.MarkedRootedGraphClass.tendsto_ball_atTop {X : Type u} [PseudoMetricSpace X]
    (q : MarkedRootedGraphClass X) :
    Filter.Tendsto (fun k : ℕ ↦ q.ball k) Filter.atTop (nhds q) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨N + 1, fun k hk ↦ ?_⟩
  have heq : (q.ball k).ball (N + 1) = q.ball (N + 1) := q.ball_ball_of_le hk
  have hpow : (2 : ℝ)⁻¹ ^ (N + 1) ≤ (2 : ℝ)⁻¹ ^ N :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ N)
  exact ((MarkedRootedGraphClass.dist_le_of_ball_eq heq).trans hpow).trans_lt hN

/-- Finite marked rooted graph classes form a dense subset of `MarkedRootedGraphClass X`. -/
theorem LocalLimit.MarkedRootedGraphClass.dense_isFiniteGraph {X : Type u} [PseudoMetricSpace X] :
    Dense {q : MarkedRootedGraphClass X | q.IsFiniteGraph} := by
  rw [Metric.dense_iff]
  intro q ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨q.ball (N + 1), ?_, q.isFiniteGraph_ball (N + 1)⟩
  rw [Metric.mem_ball]
  have hpow : (2 : ℝ)⁻¹ ^ (N + 1) ≤ (2 : ℝ)⁻¹ ^ N :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ N)
  exact ((q.dist_ball_succ_le N).trans hpow).trans_lt hN

private lemma exists_fin_rep_of_isFiniteGraph {X : Type u} {q : MarkedRootedGraphClass X}
    (hq : q.IsFiniteGraph) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin (n + 1))) (hconn : G.Connected) (y : Fin (n + 1) → X),
      (let _ : DecidableRel G.Adj := Classical.decRel G.Adj
       MarkedRootedGraphClass.mk G hconn 0 y) = q := by
  classical
  induction q using MarkedRootedGraphClass.ind with
  | _ V H hconn o x =>
    have hfin : Finite V := (MarkedRootedGraphClass.isFiniteGraph_mk_iff H hconn o x).mp hq
    let _ : Fintype V := Fintype.ofFinite V
    have _ : Nonempty V := hconn.nonempty
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := V))
    let e₀ : V ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hn
    let e : V ≃ Fin (n + 1) := e₀.trans (Equiv.swap (e₀ o) 0)
    have heo : e o = 0 := Equiv.swap_apply_left (e₀ o) 0
    let G : SimpleGraph (Fin (n + 1)) := H.comap e.symm
    let iso : H ≃g G := { toEquiv := e, map_rel_iff' := by simp [G] }
    have hGconn : G.Connected :=
      { preconnected := fun a b ↦ by
          obtain ⟨p⟩ := hconn (e.symm a) (e.symm b)
          exact ⟨(p.map iso.toHom).copy (e.apply_symm_apply a) (e.apply_symm_apply b)⟩
        nonempty := ⟨0⟩ }
    refine ⟨n, G, hGconn, fun i ↦ x (e.symm i), ?_⟩
    exact MarkedRootedGraphClass.mk_eq_iff.mpr
      ⟨iso.symm, (RelIso.symm_apply_eq iso).mpr heo.symm, fun i ↦ rfl⟩

/-- `MarkedRootedGraphClass X` is separable whenever the mark space `X` is separable. -/
instance LocalLimit.MarkedRootedGraphClass.instSeparableSpace {X : Type u} [PseudoMetricSpace X]
    [TopologicalSpace.SeparableSpace X] :
    TopologicalSpace.SeparableSpace (MarkedRootedGraphClass X) := by
  classical
  by_cases hX : Nonempty X
  · obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
    have _ : Countable D := hD_count.to_subtype
    let Idx : Type u :=
      Σ (n : ℕ) (G : {G : SimpleGraph (Fin (n + 1)) // G.Connected}), (Fin (n + 1) → D)
    have _ : ∀ n : ℕ, Finite {G : SimpleGraph (Fin (n + 1)) // G.Connected} := fun n ↦ by
      have _ : Finite (SimpleGraph (Fin (n + 1))) :=
        Finite.of_injective (fun G : SimpleGraph (Fin (n + 1)) ↦ G.Adj)
          fun _ _ h ↦ SimpleGraph.ext h
      infer_instance
    have _ : Countable Idx := inferInstance
    let enumClass : Idx → MarkedRootedGraphClass X := fun p ↦
      MarkedRootedGraphClass.mk p.2.1.1 p.2.1.2 0 (fun i ↦ (p.2.2 i).1)
    refine ⟨⟨Set.range enumClass, Set.countable_range enumClass, Metric.dense_iff.mpr ?_⟩⟩
    intro q ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (2 : ℝ)⁻¹ < 1)
    have hpow : (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ ^ k :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ k)
    have hq_ball : Dist.dist (q.ball (k + 1)) q < ε / 2 :=
      ((q.dist_ball_succ_le k).trans hpow).trans_lt hk
    obtain ⟨n, G, hGconn, y, hy⟩ := exists_fin_rep_of_isFiniteGraph (q.isFiniteGraph_ball (k + 1))
    have hd_ex : ∀ i : Fin (n + 1), ∃ d : D, Dist.dist d.1 (y i) < ε / 2 := fun i ↦ by
      obtain ⟨z, hz_ball, hzD⟩ := Metric.dense_iff.mp hD_dense (y i) (ε / 2) (half_pos hε)
      exact ⟨⟨z, hzD⟩, Metric.mem_ball.mp hz_ball⟩
    let d : Fin (n + 1) → D := fun i ↦ (hd_ex i).choose
    let p : Idx := ⟨n, ⟨G, hGconn⟩, d⟩
    refine ⟨enumClass p, Metric.mem_ball.mpr ?_, ⟨p, rfl⟩⟩
    have hmark : Dist.dist (enumClass p) (q.ball (k + 1)) ≤ ε / 2 := by
      rw [← hy]
      exact MarkedRootedGraphClass.dist_mk_le_of_forall_dist_le G hGconn 0
        (fun i ↦ (d i).1) y fun i ↦ ((hd_ex i).choose_spec).le
    calc Dist.dist (enumClass p) q
        ≤ Dist.dist (enumClass p) (q.ball (k + 1)) + Dist.dist (q.ball (k + 1)) q :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hmark hq_ball
      _ = ε := add_halves ε
  · have hEmptyX : IsEmpty X := not_nonempty_iff.mp hX
    have _ : IsEmpty (MarkedRootedGraphClass X) := ⟨fun q ↦ hEmptyX.false q.rootMark⟩
    exact ⟨⟨∅, Set.countable_empty, fun q ↦ (IsEmpty.false q).elim⟩⟩

end Separability

/-! ### 3. Lipschitz Mark-Forgetting, Completeness, and Polish Structure -/

section CompletenessAndPolish

/-- Forgetting vertex marks does not increase the truncated `k`-ball discrepancy. -/
theorem LocalLimit.MarkedRootedGraphClass.ballDiscrepancy_forgetMarks_le {X : Type u}
    [PseudoMetricSpace X]
    (q₁ q₂ : MarkedRootedGraphClass X) (k : ℕ) :
    q₁.forgetMarks.ballDiscrepancy q₂.forgetMarks k ≤ q₁.ballDiscrepancy q₂ k := by
  by_cases heq : q₁.forgetMarks.ball k = q₂.forgetMarks.ball k
  · rw [(CountableRootedGraphClass.ballDiscrepancy_eq_zero_iff _ _ k).mpr heq]
    exact q₁.ballDiscrepancy_nonneg q₂ k
  · rw [(CountableRootedGraphClass.ballDiscrepancy_eq_one_iff _ _ k).mpr heq]
    by_contra hlt
    push Not at hlt
    have happ := (q₁.ballDiscrepancy_lt_iff q₂ k le_rfl).mp hlt
    apply heq
    revert happ
    induction q₁ using MarkedRootedGraphClass.ind with
    | _ V₁ G₁ h₁ o₁ x₁ =>
      induction q₂ using MarkedRootedGraphClass.ind with
      | _ V₂ G₂ h₂ o₂ x₂ =>
        rw [MarkedRootedGraphClass.approxBallIso_mk_iff,
          MarkedRootedGraphClass.forgetMarks_mk, MarkedRootedGraphClass.forgetMarks_mk,
          CountableRootedGraphClass.ball_mk, CountableRootedGraphClass.ball_mk,
          CountableRootedGraphClass.mk_eq_iff]
        rintro ⟨φ, hr, -⟩
        exact ⟨φ, hr⟩

private lemma summable_weighted_ballDiscrepancy {X : Type u} [PseudoMetricSpace X]
    (q₁ q₂ : MarkedRootedGraphClass X) :
    Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) * q₁.ballDiscrepancy q₂ (k + 1) := by
  have hgeom : Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)).comp_injective
      fun _ _ h ↦ by omega
  exact Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (by positivity) (q₁.ballDiscrepancy_nonneg q₂ (k + 1)))
    (fun k ↦ mul_le_of_le_one_right (by positivity) (q₁.ballDiscrepancy_le_one q₂ (k + 1)))
    hgeom

/-- `MarkedRootedGraphClass.forgetMarks` is distance-nonincreasing (`1`-Lipschitz). -/
theorem LocalLimit.MarkedRootedGraphClass.dist_forgetMarks_le {X : Type u} [PseudoMetricSpace X]
    (q₁ q₂ : MarkedRootedGraphClass X) :
    Dist.dist q₁.forgetMarks q₂.forgetMarks ≤ Dist.dist q₁ q₂ := by
  rw [MarkedRootedGraphClass.dist_eq_tsum, MarkedRootedGraphClass.dist_eq_tsum]
  exact (summable_weighted_ballDiscrepancy q₁.forgetMarks q₂.forgetMarks).tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_left
      (q₁.ballDiscrepancy_forgetMarks_le q₂ (k + 1)) (by positivity))
    (summable_weighted_ballDiscrepancy q₁ q₂)

/-- `MarkedRootedGraphClass.forgetMarks` is `1`-Lipschitz. -/
theorem LocalLimit.MarkedRootedGraphClass.lipschitzWith_forgetMarks {X : Type u}
    [PseudoMetricSpace X] :
    LipschitzWith 1 (MarkedRootedGraphClass.forgetMarks (X := X)) :=
  LipschitzWith.mk_one MarkedRootedGraphClass.dist_forgetMarks_le

/-- `MarkedRootedGraphClass.forgetMarks` is uniformly continuous. -/
theorem LocalLimit.MarkedRootedGraphClass.uniformContinuous_forgetMarks {X : Type u}
    [PseudoMetricSpace X] :
    UniformContinuous (MarkedRootedGraphClass.forgetMarks (X := X)) :=
  MarkedRootedGraphClass.lipschitzWith_forgetMarks.uniformContinuous

/-- If `dist q₁ q₂ < 2⁻¹ ^ (k + 1)`, then the unmarked `(k + 1)`-balls of `q₁` and `q₂` coincide.
-/
theorem LocalLimit.MarkedRootedGraphClass.forgetMarks_ball_eq_of_dist_lt {X : Type u}
    [PseudoMetricSpace X]
    {q₁ q₂ : MarkedRootedGraphClass X} {k : ℕ} (h : Dist.dist q₁ q₂ < (2 : ℝ)⁻¹ ^ (k + 1)) :
    q₁.forgetMarks.ball (k + 1) = q₂.forgetMarks.ball (k + 1) := by
  by_contra hne
  have h1 : q₁.forgetMarks.ballDiscrepancy q₂.forgetMarks (k + 1) = 1 :=
    (CountableRootedGraphClass.ballDiscrepancy_eq_one_iff _ _ (k + 1)).mpr hne
  have hle : (2 : ℝ)⁻¹ ^ (k + 1) ≤ Dist.dist q₁.forgetMarks q₂.forgetMarks := by
    simpa [h1] using q₁.forgetMarks.mul_ballDiscrepancy_le_dist q₂.forgetMarks k
  exact not_lt_of_ge (hle.trans (q₁.dist_forgetMarks_le q₂)) h

/-- `MarkedRootedGraphClass.forgetMarks` maps Cauchy sequences to Cauchy sequences. -/
theorem LocalLimit.MarkedRootedGraphClass.cauchySeq_forgetMarks {X : Type u} [PseudoMetricSpace X]
    {u : ℕ → MarkedRootedGraphClass X} (hu : CauchySeq u) :
    CauchySeq (MarkedRootedGraphClass.forgetMarks ∘ u) :=
  MarkedRootedGraphClass.uniformContinuous_forgetMarks.comp_cauchySeq hu

private lemma exists_tendsto_of_cauchySeq_countableRootedGraphClass
    {u : ℕ → CountableRootedGraphClass} (hu : CauchySeq u) :
    ∃ q₀ : CountableRootedGraphClass, Filter.Tendsto u Filter.atTop (nhds q₀) := by
  let f := CountableRootedGraphClass.equivLocallyFiniteRootedClass
  have hfu : CauchySeq (f ∘ u) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨r, hr⟩ := exists_nat_gt ε⁻¹
    have hexp : Real.exp (-(r : ℝ)) < ε := by
      rw [Real.exp_neg]
      have h1 : ε⁻¹ < Real.exp (r : ℝ) := hr.trans (by linarith [Real.add_one_le_exp (r : ℝ)])
      simpa [inv_inv] using (inv_lt_inv₀ (Real.exp_pos (r : ℝ)) (inv_pos.mpr hε)).mpr h1
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ((2 : ℝ)⁻¹ ^ (r + 1)) (by positivity)
    refine ⟨N, fun m hm n hn ↦ lt_of_le_of_lt (localDist_le_exp_neg_iff.mpr ?_) hexp⟩
    dsimp only [Function.comp_apply, f]
    rw [← CountableRootedGraphClass.ball_eq_iff_ballClass_eq]
    have hsucc : (u m).ball (r + 1) = (u n).ball (r + 1) := by
      have hforget : ∀ q : CountableRootedGraphClass, q.forgetMarks = q := fun q ↦ by
        rw [MarkedRootedGraphClass.forgetMarks_def]
        simp [show (fun _ : Unit ↦ ()) = id from funext fun _ ↦ rfl]
      simpa [hforget] using
        MarkedRootedGraphClass.forgetMarks_ball_eq_of_dist_lt (hN m hm n hn)
    rw [← (u m).ball_ball_of_le (Nat.le_succ r), ← (u n).ball_ball_of_le (Nat.le_succ r), hsucc]
  obtain ⟨c₀, hc₀⟩ := cauchySeq_tendsto_of_complete hfu
  refine ⟨f.symm c₀,
    CountableRootedGraphClass.tendsto_equivLocallyFiniteRootedClass_atTop_iff.mp ?_⟩
  change Filter.Tendsto (f ∘ u) Filter.atTop (nhds (f (f.symm c₀)))
  rwa [f.apply_symm_apply]

private abbrev PolishRootedBallIso {V₁ : Type v₁} {V₂ : Type v₂}
    (G₁ : SimpleGraph V₁) (o₁ : V₁) (G₂ : SimpleGraph V₂) (o₂ : V₂) (k : ℕ) :=
  { φ : G₁.induce (G₁.metricBall o₁ k) ≃g G₂.induce (G₂.metricBall o₂ k) //
    φ ⟨o₁, G₁.self_mem_metricBall o₁ k⟩ = ⟨o₂, G₂.self_mem_metricBall o₂ k⟩ }

private def polishRootedBallIsoSymm {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} {o₁ : V₁} {G₂ : SimpleGraph V₂} {o₂ : V₂} {k : ℕ}
    (φ : PolishRootedBallIso G₁ o₁ G₂ o₂ k) : PolishRootedBallIso G₂ o₂ G₁ o₁ k :=
  ⟨φ.1.symm, (RelIso.symm_apply_eq φ.1).mpr φ.2.symm⟩

private def polishRootedBallIsoTrans {V₁ : Type v₁} {V₂ : Type v₂} {V₃ : Type*}
    {G₁ : SimpleGraph V₁} {o₁ : V₁} {G₂ : SimpleGraph V₂} {o₂ : V₂}
    {G₃ : SimpleGraph V₃} {o₃ : V₃} {k : ℕ}
    (φ₁ : PolishRootedBallIso G₁ o₁ G₂ o₂ k) (φ₂ : PolishRootedBallIso G₂ o₂ G₃ o₃ k) :
    PolishRootedBallIso G₁ o₁ G₃ o₃ k :=
  ⟨φ₁.1.trans φ₂.1, by change φ₂.1 (φ₁.1 _) = _; rw [φ₁.2, φ₂.2]⟩

private def restrictPolishRootedBallIso {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} {o₁ : V₁} {G₂ : SimpleGraph V₂} {o₂ : V₂} {k n : ℕ}
    (hkn : k ≤ n) (φ : PolishRootedBallIso G₁ o₁ G₂ o₂ n) :
    PolishRootedBallIso G₁ o₁ G₂ o₂ k :=
  let lift₁ (u : G₁.metricBall o₁ k) : G₁.metricBall o₁ n := ⟨u.1, G₁.metricBall_mono hkn u.2⟩
  let lift₂ (w : G₂.metricBall o₂ k) : G₂.metricBall o₂ n := ⟨w.1, G₂.metricBall_mono hkn w.2⟩
  let map₁ (u : G₁.metricBall o₁ k) : G₂.metricBall o₂ k :=
    ⟨(φ.1 (lift₁ u)).1, by
      have h := φ.1.edist_eq ⟨o₁, G₁.self_mem_metricBall o₁ n⟩ (lift₁ u)
      rw [φ.2, edist_induce_metricBall_eq, edist_induce_metricBall_eq] at h
      exact mem_metricBall_iff.mpr (h ▸ mem_metricBall_iff.mp u.2)⟩
  let map₂ (w : G₂.metricBall o₂ k) : G₁.metricBall o₁ k :=
    ⟨(φ.1.symm (lift₂ w)).1, by
      have h := φ.1.symm.edist_eq ⟨o₂, G₂.self_mem_metricBall o₂ n⟩ (lift₂ w)
      rw [(RelIso.symm_apply_eq φ.1).mpr φ.2.symm, edist_induce_metricBall_eq,
        edist_induce_metricBall_eq] at h
      exact mem_metricBall_iff.mpr (h ▸ mem_metricBall_iff.mp w.2)⟩
  ⟨{ toFun := map₁, invFun := map₂,
     left_inv := fun u ↦ by
       apply Subtype.ext; change (φ.1.symm (lift₂ (map₁ u))).1 = u.1
       have hEq : lift₂ (map₁ u) = φ.1 (lift₁ u) := Subtype.ext rfl
       rw [hEq, RelIso.symm_apply_apply],
     right_inv := fun w ↦ by
       apply Subtype.ext; change (φ.1 (lift₁ (map₂ w))).1 = w.1
       have hEq : lift₁ (map₂ w) = φ.1.symm (lift₂ w) := Subtype.ext rfl
       rw [hEq, RelIso.apply_symm_apply],
     map_rel_iff' := @fun u v ↦ φ.1.map_rel_iff' (a := lift₁ u) (b := lift₁ v) },
   by apply Subtype.ext; change (φ.1 ⟨o₁, _⟩).1 = o₂; exact congrArg Subtype.val φ.2⟩

private lemma finite_polishRootedBallIso {V₁ : Type v₁} {V₂ : Type v₂}
    (G₁ : SimpleGraph V₁) [G₁.LocallyFinite] (o₁ : V₁)
    (G₂ : SimpleGraph V₂) [G₂.LocallyFinite] (o₂ : V₂) (k : ℕ) :
    Finite (PolishRootedBallIso G₁ o₁ G₂ o₂ k) := by
  have _ := (G₁.finite_metricBall o₁ k).to_subtype
  have _ := (G₂.finite_metricBall o₂ k).to_subtype
  exact Finite.of_injective (fun φ : PolishRootedBallIso G₁ o₁ G₂ o₂ k ↦ (φ.1 : _ → _))
    fun _ _ h ↦ Subtype.ext (RelIso.ext fun v ↦ congrFun h v)

private lemma exists_prefix_coherent {J : ℕ → Type*} [∀ k, Nonempty (J k)]
    (π : ∀ k, J (k + 1) → J k) :
    ∀ (N : ℕ) (x : J N), ∃ f : ∀ k, J k, f N = x ∧ ∀ k < N, π k (f (k + 1)) = f k
  | 0, x =>
    ⟨fun k ↦ if hk : k = 0 then hk ▸ x else Classical.arbitrary (J k),
     by simp, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  | N + 1, x => by
    obtain ⟨g, hgN, hg⟩ := exists_prefix_coherent π N (π N x)
    refine ⟨fun k ↦ if hk : k = N + 1 then hk ▸ x else g k, by simp, fun k hk ↦ ?_⟩
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
    · simp only [ ↓reduceDIte, show k ≠ k + 1 by omega, hgN]
    · simp only [show k + 1 ≠ N + 1 by omega, show k ≠ N + 1 by omega, ↓reduceDIte]
      exact hg k hlt

private lemma exists_compatible_seq_of_finite_tower {J : ℕ → Type*} [∀ k, Finite (J k)]
    [∀ k, Nonempty (J k)] (π : ∀ k, J (k + 1) → J k) :
    ∃ γ : ∀ k, J k, ∀ k, π k (γ (k + 1)) = γ k := by
  let _ : ∀ k, TopologicalSpace (J k) := fun _ ↦ ⊥
  let _ : ∀ k, DiscreteTopology (J k) := fun _ ↦ ⟨rfl⟩
  have _ : ∀ k, CompactSpace (J k) := fun _ ↦ Finite.compactSpace
  let C : ℕ → Set (∀ k, J k) := fun N ↦ {f | ∀ k < N, π k (f (k + 1)) = f k}
  have hC_closed : ∀ N, IsClosed (C N) := fun N ↦ by
    have hEq : C N = ⋂ k : Fin N, {f : ∀ m, J m | π k.1 (f (k.1 + 1)) = f k.1} := by
      ext f; simp [C, Fin.forall_iff]
    rw [hEq]
    exact isClosed_iInter fun k ↦ isClosed_eq
      ((continuous_of_discreteTopology (f := π k.1)).comp (continuous_apply (k.1 + 1)))
      (continuous_apply k.1)
  have hC_nonempty : ∀ N, (C N).Nonempty := fun N ↦ by
    obtain ⟨f, -, hf⟩ := exists_prefix_coherent π N (Classical.arbitrary (J N))
    exact ⟨f, hf⟩
  obtain ⟨γ, hγ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun N f hf k hk ↦ hf k (lt_of_lt_of_le hk (Nat.le_succ N))) hC_nonempty
    (hC_closed 0).isCompact hC_closed
  exact ⟨γ, fun k ↦ (Set.mem_iInter.mp hγ (k + 1)) k (Nat.lt_succ_self k)⟩

private structure MarkedNatRep (X : Type u) : Type u where
  verts : Set ℕ
  graph : SimpleGraph verts
  locallyFinite : graph.LocallyFinite
  connected : graph.Connected
  root : verts
  mark : verts → X

private local instance instLocallyFiniteMarkedNatRep {X : Type u} (R : MarkedNatRep X) :
    R.graph.LocallyFinite := R.locallyFinite

private noncomputable def unpackMarkedNatRep {X : Type u}
    (q : MarkedRootedGraphClass X) : MarkedNatRep X :=
  let h := q.exists_nat_rep
  let h1 := h.choose_spec
  let h2 := h1.choose_spec
  let h3 := h2.choose_spec
  let h4 := h3.choose_spec
  let h5 := h4.choose_spec
  ⟨h.choose, h1.choose, h2.choose, h3.choose, h4.choose, h5.choose⟩

private lemma mk_unpackMarkedNatRep {X : Type u} (q : MarkedRootedGraphClass X) :
    MarkedRootedGraphClass.mk (unpackMarkedNatRep q).graph (unpackMarkedNatRep q).connected
      (unpackMarkedNatRep q).root (unpackMarkedNatRep q).mark = q :=
  q.exists_nat_rep.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

/-- `MarkedRootedGraphClass X` is a complete metric space whenever `X` is a complete metric space.
-/
instance LocalLimit.MarkedRootedGraphClass.instCompleteSpace {X : Type u} [MetricSpace X]
    [CompleteSpace X] :
    CompleteSpace (MarkedRootedGraphClass X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨q₀, hq₀⟩ :=
    exists_tendsto_of_cauchySeq_countableRootedGraphClass
      (MarkedRootedGraphClass.cauchySeq_forgetMarks hu)
  induction q₀ using CountableRootedGraphClass.ind with
  | _ V₀ G₀ hconn₀ o₀ =>
    have hM₁ : ∀ k : ℕ, ∃ M : ℕ, ∀ n ≥ M,
        (u n).forgetMarks.ball (k + 1) =
          (CountableRootedGraphClass.mk G₀ hconn₀ o₀).ball (k + 1) := by
      have hloc := CountableRootedGraphClass.tendsto_nhds_iff_tendstoLocally.mp hq₀
      rw [CountableRootedGraphClass.tendstoLocally_def] at hloc
      exact fun k ↦ Filter.eventually_atTop.mp (hloc (k + 1))
    have hM₂ : ∀ k : ℕ, ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ M,
        Dist.dist (u m) (u n) < (2 : ℝ)⁻¹ ^ (2 * k + 4) :=
      fun k ↦ Metric.cauchySeq_iff.mp hu ((2 : ℝ)⁻¹ ^ (2 * k + 4)) (by positivity)
    let M : ℕ → ℕ := fun k ↦ max (hM₁ k).choose (hM₂ k).choose
    let ns : ℕ → ℕ := Nat.rec (M 0) fun k prev ↦ max (prev + 1) (M (k + 1))
    have hns_strict : StrictMono ns :=
      strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (le_max_left (ns k + 1) (M (k + 1)))
    have hM_le_ns : ∀ k : ℕ, M k ≤ ns k := fun k ↦ by
      cases k with
      | zero => exact le_rfl
      | succ k => exact le_max_right _ _
    have hball_ns : ∀ k : ℕ,
        (u (ns k)).forgetMarks.ball (k + 1) =
          (CountableRootedGraphClass.mk G₀ hconn₀ o₀).ball (k + 1) :=
      fun k ↦ (hM₁ k).choose_spec (ns k) ((le_max_left _ _).trans (hM_le_ns k))
    have hdist_ns : ∀ k : ℕ, Dist.dist (u (ns k)) (u (ns (k + 1))) < (2 : ℝ)⁻¹ ^ (2 * k + 4) :=
      fun k ↦ (hM₂ k).choose_spec (ns k) ((le_max_right _ _).trans (hM_le_ns k)) (ns (k + 1))
        (((le_max_right _ _).trans (hM_le_ns k)).trans (hns_strict (Nat.lt_succ_self k)).le)
    let R : ℕ → MarkedNatRep X := fun k ↦ unpackMarkedNatRep (u (ns k))
    have hrep_eq : ∀ k : ℕ,
        MarkedRootedGraphClass.mk (R k).graph (R k).connected (R k).root (R k).mark = u (ns k) :=
      fun k ↦ mk_unpackMarkedNatRep (u (ns k))
    have hα_ex : ∀ k : ℕ, ∃ α : PolishRootedBallIso (R k).graph (R k).root
          (R (k + 1)).graph (R (k + 1)).root (k + 2),
        ∀ w : (R k).graph.metricBall (R k).root (k + 2),
          Dist.dist ((R k).mark w.1) ((R (k + 1)).mark (α.1 w).1) < (2 : ℝ)⁻¹ ^ (k + 2) :=
      fun k ↦ by
        have hmul := (u (ns k)).mul_ballDiscrepancy_le_dist (u (ns (k + 1))) (k + 1)
        have hpow_split : (2 : ℝ)⁻¹ ^ (2 * k + 4) =
            (2 : ℝ)⁻¹ ^ (k + 2) * (2 : ℝ)⁻¹ ^ (k + 2) := by
          rw [← pow_add]; congr 1; omega
        have hlt_disc : (u (ns k)).ballDiscrepancy (u (ns (k + 1))) (k + 2) <
            (2 : ℝ)⁻¹ ^ (k + 2) :=
          (mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 2))).mp
            (hmul.trans_lt (hpow_split ▸ hdist_ns k))
        have hpow_le_one : (2 : ℝ)⁻¹ ^ (k + 2) ≤ 1 :=
          pow_le_one₀ (by positivity) (by norm_num)
        have happ := ((u (ns k)).ballDiscrepancy_lt_iff (u (ns (k + 1))) (k + 2) hpow_le_one).mp
          hlt_disc
        rw [← hrep_eq k, ← hrep_eq (k + 1), MarkedRootedGraphClass.approxBallIso_mk_iff] at happ
        obtain ⟨φ, hr, hd⟩ := happ
        exact ⟨⟨φ, hr⟩, hd⟩
    let α : ∀ k : ℕ, PolishRootedBallIso (R k).graph (R k).root
        (R (k + 1)).graph (R (k + 1)).root (k + 2) := fun k ↦ (hα_ex k).choose
    have hα_dist : ∀ (k : ℕ) (w : (R k).graph.metricBall (R k).root (k + 2)),
        Dist.dist ((R k).mark w.1) ((R (k + 1)).mark ((α k).1 w).1) < (2 : ℝ)⁻¹ ^ (k + 2) :=
      fun k ↦ (hα_ex k).choose_spec
    let J : ℕ → Type := fun k ↦ PolishRootedBallIso G₀ o₀ (R k).graph (R k).root (k + 1)
    have _ : ∀ k : ℕ, Finite (J k) := fun k ↦
      finite_polishRootedBallIso G₀ o₀ (R k).graph (R k).root (k + 1)
    have _ : ∀ k : ℕ, Nonempty (J k) := fun k ↦ by
      have hb := (hball_ns k).symm
      rw [← hrep_eq k, MarkedRootedGraphClass.forgetMarks_mk,
        CountableRootedGraphClass.ball_mk, CountableRootedGraphClass.ball_mk,
        CountableRootedGraphClass.mk_eq_iff] at hb
      obtain ⟨φ, hr⟩ := hb
      exact ⟨⟨φ, hr⟩⟩
    let π : ∀ k : ℕ, J (k + 1) → J k := fun k ψ ↦
      restrictPolishRootedBallIso (Nat.le_succ (k + 1))
        (polishRootedBallIsoTrans ψ (polishRootedBallIsoSymm (α k)))
    obtain ⟨γ, hγ⟩ := exists_compatible_seq_of_finite_tower π
    have hcoh_apply : ∀ (k : ℕ) (u₀ : G₀.metricBall o₀ (k + 1)),
        ((α k).1 ⟨((γ k).1 u₀).1,
          (R k).graph.metricBall_mono (Nat.le_succ (k + 1)) ((γ k).1 u₀).2⟩).1 =
          ((γ (k + 1)).1 ⟨u₀.1, G₀.metricBall_mono (Nat.le_succ (k + 1)) u₀.2⟩).1 := by
      intro k u₀
      have hπ := congrArg (fun ψ : J k ↦ (ψ.1 u₀).1) (hγ k)
      dsimp only [π, restrictPolishRootedBallIso, polishRootedBallIsoTrans,
        polishRootedBallIsoSymm] at hπ
      have hsub : (⟨((γ k).1 u₀).1,
          (R k).graph.metricBall_mono (Nat.le_succ (k + 1)) ((γ k).1 u₀).2⟩ :
          (R k).graph.metricBall (R k).root (k + 2)) =
          (α k).1.symm ((γ (k + 1)).1
            ⟨u₀.1, G₀.metricBall_mono (Nat.le_succ (k + 1)) u₀.2⟩) :=
        Subtype.ext hπ.symm
      rw [hsub, RelIso.apply_symm_apply]
    let k₀ : V₀ → ℕ := fun v ↦ G₀.dist o₀ v
    have hmem_k₀ : ∀ (v : V₀) (m : ℕ), v ∈ G₀.metricBall o₀ (k₀ v + m + 1) := fun v m ↦ by
      rw [mem_metricBall_iff, ← (hconn₀ o₀ v).coe_dist_eq_edist]
      exact Nat.cast_le.mpr (by dsimp only [k₀]; omega)
    let seqX : V₀ → ℕ → X := fun v m ↦
      (R (k₀ v + m)).mark ((γ (k₀ v + m)).1 ⟨v, hmem_k₀ v m⟩).1
    have hseqX_eval : ∀ (v : V₀) (m k : ℕ) (hmk : k₀ v + m = k)
        (hv : v ∈ G₀.metricBall o₀ (k + 1)),
        seqX v m = (R k).mark ((γ k).1 ⟨v, hv⟩).1 := by
      intro v m k hmk hv
      subst hmk
      rfl
    have hseqX_step : ∀ (v : V₀) (m : ℕ),
        Dist.dist (seqX v m) (seqX v (m + 1)) ≤
          (2 : ℝ)⁻¹ ^ (k₀ v + 1) / 2 / 2 ^ m := fun v m ↦ by
      let u₀ : G₀.metricBall o₀ (k₀ v + m + 1) := ⟨v, hmem_k₀ v m⟩
      let w₀ : (R (k₀ v + m)).graph.metricBall (R (k₀ v + m)).root (k₀ v + m + 2) :=
        ⟨((γ (k₀ v + m)).1 u₀).1,
          (R (k₀ v + m)).graph.metricBall_mono (Nat.le_succ _) ((γ (k₀ v + m)).1 u₀).2⟩
      have h1 : seqX v m = (R (k₀ v + m)).mark w₀.1 := rfl
      have h2 : seqX v (m + 1) = (R (k₀ v + m + 1)).mark ((α (k₀ v + m)).1 w₀).1 := by
        rw [hseqX_eval v (m + 1) (k₀ v + m + 1) (by omega)
          (G₀.metricBall_mono (Nat.le_succ _) u₀.2), ← hcoh_apply (k₀ v + m) u₀]
      rw [h1, h2]
      refine (hα_dist (k₀ v + m) w₀).le.trans_eq ?_
      rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← pow_succ, ← pow_add]
      congr 1
      omega
    have hseqX_conv : ∀ v : V₀, ∃ z : X,
        Filter.Tendsto (seqX v) Filter.atTop (nhds z) := fun v ↦
      cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (hseqX_step v))
    let x₀ : V₀ → X := fun v ↦ (hseqX_conv v).choose
    have hx₀_tail : ∀ (v : V₀) (m : ℕ),
        Dist.dist (seqX v m) (x₀ v) ≤ (2 : ℝ)⁻¹ ^ (k₀ v + m + 1) := fun v m ↦ by
      refine (dist_le_of_le_geometric_two_of_tendsto (hseqX_step v)
        (hseqX_conv v).choose_spec m).trans_eq ?_
      rw [div_eq_mul_inv, ← inv_pow, ← pow_add]
      congr 1
      omega
    have hpointwise : ∀ (k : ℕ) (v : G₀.metricBall o₀ k),
        Dist.dist ((R k).mark ((γ k).1 ⟨v.1, G₀.metricBall_mono (Nat.le_succ k) v.2⟩).1)
          (x₀ v.1) ≤ (2 : ℝ)⁻¹ ^ (k + 1) := fun k v ↦ by
      have hk₀ : k₀ v.1 ≤ k := by
        have hv2 : (G₀.dist o₀ v.1 : ℕ∞) ≤ (k : ℕ∞) := by
          rw [(hconn₀ o₀ v.1).coe_dist_eq_edist]
          exact mem_metricBall_iff.mp v.2
        exact Nat.cast_le.mp hv2
      let m := k - k₀ v.1
      have hmk : k₀ v.1 + m = k := Nat.add_sub_of_le hk₀
      rw [← hseqX_eval v.1 m k hmk (G₀.metricBall_mono (Nat.le_succ k) v.2)]
      simpa [hmk] using hx₀_tail v.1 m
    let qLim := MarkedRootedGraphClass.mk G₀ hconn₀ o₀ x₀
    have hsub_tendsto : Filter.Tendsto (u ∘ ns) Filter.atTop (nhds qLim) := by
      rw [MarkedRootedGraphClass.tendsto_nhds_iff_tendstoLocally,
        MarkedRootedGraphClass.tendstoLocally_def]
      intro r ε hε
      obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
      refine Filter.eventually_atTop.mpr ⟨max r K, fun k hk ↦ ?_⟩
      simp only [Function.comp_apply, ← hrep_eq k, qLim,
        MarkedRootedGraphClass.approxBallIso_mk_iff]
      have hrk : r ≤ k := (le_max_left r K).trans hk
      have hKk : K ≤ k := (le_max_right r K).trans hk
      let ψ : PolishRootedBallIso (R k).graph (R k).root G₀ o₀ r :=
        restrictPolishRootedBallIso (hrk.trans (Nat.le_succ k)) (polishRootedBallIsoSymm (γ k))
      refine ⟨ψ.1, ψ.2, fun w ↦ ?_⟩
      let w_lift : (R k).graph.metricBall (R k).root (k + 1) :=
        ⟨w.1, (R k).graph.metricBall_mono (hrk.trans (Nat.le_succ k)) w.2⟩
      let v_pre : G₀.metricBall o₀ r := ψ.1 w
      have hv_k : v_pre.1 ∈ G₀.metricBall o₀ k := G₀.metricBall_mono hrk v_pre.2
      have hγ_inv : (γ k).1 ⟨v_pre.1, G₀.metricBall_mono (Nat.le_succ k) hv_k⟩ = w_lift := by
        have hcoe : (⟨v_pre.1, G₀.metricBall_mono (Nat.le_succ k) hv_k⟩ :
            G₀.metricBall o₀ (k + 1)) = (γ k).1.symm w_lift := Subtype.ext rfl
        rw [hcoe, RelIso.apply_symm_apply]
      have hpt := hpointwise k ⟨v_pre.1, hv_k⟩
      have hw_eq : ((γ k).1 ⟨v_pre.1, G₀.metricBall_mono (Nat.le_succ k) hv_k⟩).1 = w.1 :=
        congrArg Subtype.val hγ_inv
      rw [hw_eq] at hpt
      have hpow : (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ ^ K :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (hKk.trans (Nat.le_succ k))
      exact (hpt.trans hpow).trans_lt hK
    exact ⟨qLim, tendsto_nhds_of_cauchySeq_of_subseq hu hns_strict.tendsto_atTop hsub_tendsto⟩

/-- `MarkedRootedGraphClass X` is a Polish space whenever `X` is a complete separable metric
space. -/
theorem LocalLimit.MarkedRootedGraphClass.polishSpace {X : Type u} [MetricSpace X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] : PolishSpace (MarkedRootedGraphClass X) :=
  inferInstance

/-- `CountableRootedGraphClass` is a Polish space. -/
theorem CountableRootedGraphClass.polishSpace : PolishSpace CountableRootedGraphClass :=
  inferInstance

end CompletenessAndPolish

/-! ### 4. Local Convergence of Cycle Graphs to the Integer Line -/

section CycleLimitWitness

private lemma fin_sub_val_eq_one_iff {n : ℕ} (a b : Fin (n + 3)) :
    (a - b).val = 1 ↔ a.val = b.val + 1 ∨ (b.val = n + 2 ∧ a.val = 0) := by
  rw [Fin.sub_def]
  dsimp only
  have ha := a.isLt
  have hb := b.isLt
  by_cases hlt : n + 3 - b.val + a.val < n + 3
  · rw [Nat.mod_eq_of_lt hlt]
    omega
  · have hsub : (n + 3 - b.val + a.val) % (n + 3) = n + 3 - b.val + a.val - (n + 3) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsub]
    omega

private lemma cycleGraph_adj_iff_val {n : ℕ} {i j : Fin (n + 3)} :
    (cycleGraph (n + 3)).Adj i j ↔
      i.val = j.val + 1 ∨ (j.val = n + 2 ∧ i.val = 0) ∨
      j.val = i.val + 1 ∨ (i.val = n + 2 ∧ j.val = 0) := by
  rw [cycleGraph_adj', fin_sub_val_eq_one_iff, fin_sub_val_eq_one_iff, or_assoc]

private def cycleBalancedLift (n : ℕ) (i : Fin (n + 3)) : ℤ :=
  if 2 * i.val ≤ n + 3 then (i.val : ℤ) else (i.val : ℤ) - ((n + 3 : ℕ) : ℤ)

private def intBallToFin {k n : ℕ} (hkn : 2 * k ≤ n) (z : ℤ) (hz : z.natAbs ≤ k) : Fin (n + 3) :=
  if h0 : 0 ≤ z then ⟨z.toNat, by omega⟩ else ⟨n + 3 - z.natAbs, by omega⟩

private lemma cycleBalancedLift_intBallToFin {k n : ℕ} (hkn : 2 * k ≤ n) {z : ℤ}
    (hz : z.natAbs ≤ k) : cycleBalancedLift n (intBallToFin hkn z hz) = z := by
  dsimp only [cycleBalancedLift, intBallToFin]
  split_ifs <;> dsimp only at * <;> omega

private lemma intBallToFin_cycleBalancedLift {k n : ℕ} (hkn : 2 * k ≤ n) (i : Fin (n + 3))
    (hi : (cycleBalancedLift n i).natAbs ≤ k) :
    intBallToFin hkn (cycleBalancedLift n i) hi = i := by
  apply Fin.ext
  have hi_lt := i.isLt
  dsimp only [cycleBalancedLift, intBallToFin] at hi ⊢
  split_ifs at hi ⊢ <;> dsimp only <;> omega

private lemma cycleBalancedLift_adj_of_le {k n : ℕ} (hkn : 2 * k ≤ n) {i j : Fin (n + 3)}
    (hi : (cycleBalancedLift n i).natAbs ≤ k) (hadj : (cycleGraph (n + 3)).Adj i j) :
    intLineGraph.Adj (cycleBalancedLift n i) (cycleBalancedLift n j) := by
  rw [intLineGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
  rw [cycleGraph_adj_iff_val] at hadj
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  dsimp only [cycleBalancedLift] at hi ⊢
  split_ifs at hi ⊢ <;> rcases hadj with h | h | h | h <;> omega

private lemma intBallToFin_adj_iff {k n : ℕ} (hkn : 2 * k ≤ n) {z₁ z₂ : ℤ}
    (hz₁ : z₁.natAbs ≤ k) (hz₂ : z₂.natAbs ≤ k) :
    (cycleGraph (n + 3)).Adj (intBallToFin hkn z₁ hz₁) (intBallToFin hkn z₂ hz₂) ↔
      intLineGraph.Adj z₁ z₂ := by
  rw [cycleGraph_adj_iff_val, intLineGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
  dsimp only [intBallToFin]
  split_ifs <;> dsimp only <;> omega

private lemma cycleBalancedLift_walk_bound {k n : ℕ} (hkn : 2 * k ≤ n)
    {u v : Fin (n + 3)} (p : (cycleGraph (n + 3)).Walk u v)
    (hbound : (cycleBalancedLift n u).natAbs + p.length ≤ k) :
    (cycleBalancedLift n v).natAbs ≤ k := by
  induction p with
  | nil => simpa using hbound
  | @cons u w v hadj q ih =>
    rw [Walk.length_cons] at hbound
    have hadjZ := cycleBalancedLift_adj_of_le hkn (by omega) hadj
    rw [intLineGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hadjZ
    have hw_step : (cycleBalancedLift n w).natAbs ≤ (cycleBalancedLift n u).natAbs + 1 := by
      rcases hadjZ with h | h <;> omega
    exact ih (by omega)

private lemma intBallToFin_mem_metricBall {k n : ℕ} (hkn : 2 * k ≤ n) :
    ∀ (m : ℕ) (hm : m ≤ k) (z : ℤ) (hz : z.natAbs ≤ m),
      intBallToFin hkn z (hz.trans hm) ∈ (cycleGraph (n + 3)).metricBall 0 m
  | 0, hm, z, hz => by
    have hz0 : z = 0 := by omega
    subst hz0
    have h0 : intBallToFin hkn 0 (hz.trans hm) = 0 := by
      apply Fin.ext; simp [intBallToFin]
    rw [h0]
    exact (cycleGraph (n + 3)).self_mem_metricBall 0 0
  | m + 1, hm, z, hz => by
    by_cases hzm : z.natAbs ≤ m
    · exact (cycleGraph (n + 3)).metricBall_mono (Nat.le_succ m)
        (intBallToFin_mem_metricBall hkn m (Nat.le_of_succ_le hm) z hzm)
    · let z' : ℤ := if 0 < z then z - 1 else z + 1
      have hz' : z'.natAbs ≤ m := by dsimp only [z']; split_ifs <;> omega
      have hadjZ : intLineGraph.Adj z' z := by
        rw [intLineGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
        dsimp only [z']
        split_ifs <;> omega
      have hadjC : (cycleGraph (n + 3)).Adj
          (intBallToFin hkn z' (hz'.trans (Nat.le_of_succ_le hm)))
          (intBallToFin hkn z (hz.trans hm)) :=
        (intBallToFin_adj_iff hkn _ _).mpr hadjZ
      exact adj_mem_metricBall_succ
        (intBallToFin_mem_metricBall hkn m (Nat.le_of_succ_le hm) z' hz') hadjC

/-- For `2 * k ≤ n`, the rooted closed `k`-ball of `cycleGraph (n + 3)` around `0` is isomorphic
to the rooted closed `k`-ball of `intLineGraph` around `0`. -/
theorem ball_cycleGraph_eq_ball_intLineGraph {k n : ℕ} (hkn : 2 * k ≤ n) :
    (CountableRootedGraphClass.mk (cycleGraph (n + 3)) connected_cycleGraph_add_one 0).ball k =
      (CountableRootedGraphClass.mk intLineGraph connected_intLineGraph 0).ball k := by
  rw [CountableRootedGraphClass.ball_mk, CountableRootedGraphClass.ball_mk,
    CountableRootedGraphClass.mk_eq_iff]
  have hmemZ : ∀ {z : ℤ}, z ∈ intLineGraph.metricBall 0 k ↔ z.natAbs ≤ k := fun {z} ↦ by
    rw [mem_metricBall_iff, edist_intLineGraph, zero_sub, Int.natAbs_neg, Nat.cast_le]
  have htoZ : ∀ i : (cycleGraph (n + 3)).metricBall 0 k,
      cycleBalancedLift n i.1 ∈ intLineGraph.metricBall 0 k := fun i ↦ by
    obtain ⟨p, hp⟩ := mem_metricBall_iff_exists_walk.mp i.2
    have h0 : (cycleBalancedLift n 0).natAbs = 0 := by simp [cycleBalancedLift]
    exact hmemZ.mpr (cycleBalancedLift_walk_bound hkn p (by omega))
  let φ : intLineGraph.induce (intLineGraph.metricBall 0 k) ≃g
      (cycleGraph (n + 3)).induce ((cycleGraph (n + 3)).metricBall 0 k) :=
    { toFun := fun z ↦ ⟨intBallToFin hkn z.1 (hmemZ.mp z.2),
        intBallToFin_mem_metricBall hkn k le_rfl z.1 (hmemZ.mp z.2)⟩
      invFun := fun i ↦ ⟨cycleBalancedLift n i.1, htoZ i⟩
      left_inv := fun z ↦ Subtype.ext (cycleBalancedLift_intBallToFin hkn (hmemZ.mp z.2))
      right_inv := fun i ↦
        Subtype.ext (intBallToFin_cycleBalancedLift hkn i.1 (hmemZ.mp (htoZ i)))
      map_rel_iff' := @fun z₁ z₂ ↦ intBallToFin_adj_iff hkn (hmemZ.mp z₁.2) (hmemZ.mp z₂.2) }
  have hroot : φ ⟨0, intLineGraph.self_mem_metricBall 0 k⟩ =
      ⟨0, (cycleGraph (n + 3)).self_mem_metricBall 0 k⟩ := by
    apply Subtype.ext; apply Fin.ext; simp [φ, intBallToFin]
  exact ⟨φ.symm, (RelIso.symm_apply_eq φ).mpr hroot.symm⟩

/-- Rooted cycle graphs `cycleGraph (n + 3)` converge locally in `CountableRootedGraphClass` to
the rooted integer line graph `intLineGraph` as `n → ∞`. -/
theorem tendsto_cycleGraph_intLineGraph :
    Filter.Tendsto
      (fun n : ℕ ↦
        CountableRootedGraphClass.mk (cycleGraph (n + 3)) connected_cycleGraph_add_one 0)
      Filter.atTop
      (nhds (CountableRootedGraphClass.mk intLineGraph connected_intLineGraph 0)) := by
  rw [CountableRootedGraphClass.tendsto_nhds_iff_tendstoLocally,
    CountableRootedGraphClass.tendstoLocally_def]
  intro k
  exact Filter.eventually_atTop.mpr ⟨2 * k, fun n hn ↦ ball_cycleGraph_eq_ball_intLineGraph hn⟩

end CycleLimitWitness

end SimpleGraph

end
