/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Network.MultiCommodity
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Network.Acyclic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Unsplittable Multiflows, Digraph Acyclicity, and Single-Source Routing Conjectures

This module introduces directed-graph acyclicity, real-valued multi-commodity flows,
unsplittable commodity and multi-commodity flows along simple directed paths, maximum demand
bounds, and the single-source unsplittable flow conjectures of Dinitz–Garg–Goemans (1999) /
Goemans (1999) and Morell–Skutella (2021) on finite directed networks (`TauCeti.Assignment`,
`TauCeti.SimplePath`, `TauCeti.totalArcFlow`).

## Main declarations

* `Combinatorics.Network.IsAcyclicDigraph`, `Combinatorics.Network.isAcyclicDigraph_def`,
  `Combinatorics.Network.isAcyclicDigraph_iff`,
  `Combinatorics.Network.isAcyclicDigraph_iff_const_one`,
  `Combinatorics.Network.IsAcyclicDigraph.assignment_isAcyclic`,
  `Combinatorics.Network.IsAcyclicDigraph.eq_zero_of_isCirculation`:
  acyclic arrow families and vanishing of nonnegative circulations.
* `Combinatorics.Network.IsMultiflow`, `Combinatorics.Network.isMultiflow_def`,
  `Combinatorics.Network.isMultiflow_iff`, `Combinatorics.Network.IsMultiflow.nonneg`,
  `Combinatorics.Network.IsMultiflow.excessAt_eq`,
  `Combinatorics.Network.IsMultiflow.totalArcFlow_nonneg`,
  `Combinatorics.Network.IsMultiflow.convex_comb`,
  `Combinatorics.Network.IsMultiflow.convex_finset`:
  real multi-commodity arc flows and convex-combination closure.
* `Combinatorics.Network.IsUnsplittableCommodity`,
  `Combinatorics.Network.isUnsplittableCommodity_def`,
  `Combinatorics.Network.isUnsplittableCommodity_iff`,
  `Combinatorics.Network.IsUnsplittableCommodity.apply_eq_zero_or_eq`,
  `Combinatorics.Network.IsUnsplittableCommodity.nonneg`,
  `Combinatorics.Network.IsUnsplittableCommodity.excessAt_eq`,
  `Combinatorics.Network.isUnsplittableCommodity_of_mem_pair`,
  `Combinatorics.Network.IsUnsplittableMultiflow`,
  `Combinatorics.Network.isUnsplittableMultiflow_def`,
  `Combinatorics.Network.isUnsplittableMultiflow_iff`,
  `Combinatorics.Network.IsUnsplittableMultiflow.nonneg`,
  `Combinatorics.Network.IsUnsplittableMultiflow.isMultiflow`:
  unsplittable single-path flows and their `{0, d}` characterization on finite acyclic digraphs.
* `Combinatorics.Network.maxDemand`, `Combinatorics.Network.maxDemand_def`,
  `Combinatorics.Network.le_maxDemand`, `Combinatorics.Network.maxDemand_pos`,
  `Combinatorics.Network.maxDemand_nonneg`, `Combinatorics.Network.maxDemand_eq_of_subsingleton`:
  maximum commodity demand.
* `Combinatorics.Network.GoemansUnsplittableConjecture`,
  `Combinatorics.Network.goemansUnsplittableConjecture_def`,
  `Combinatorics.Network.goemansUnsplittableConjecture_iff`,
  `Combinatorics.Network.MorellSkutellaConjecture`,
  `Combinatorics.Network.morellSkutellaConjecture_def`,
  `Combinatorics.Network.morellSkutellaConjecture_iff`,
  `Combinatorics.Network.morellSkutella_implies_goemans_acyclic`,
  `Combinatorics.Network.single_commodity_morellSkutella`:
  open single-source routing conjectures, the acyclic cost-congestion deduction, and the
  unconditional single-commodity theorem on finite acyclic digraphs.
* `Combinatorics.Network.exists_nontrivial_isAcyclicDigraph_and_not`,
  `Combinatorics.Network.exists_nontrivial_isUnsplittableMultiflow_and_not`:
  nontrivial positive and negative witnesses on `Fin 2` and `Fin 3`.
-/

namespace Combinatorics.Network

open Finset

universe u v w

/-! ### Digraph acyclicity -/

section AcyclicDigraph

variable {V : Type u} {Q : V → V → Type v}

/-- An arrow family `Q` defines an *acyclic digraph* if it admits no directed cycle `c` at any
vertex `v`. -/
@[expose] public def IsAcyclicDigraph (Q : V → V → Type v) : Prop :=
  ∀ ⦃v : V⦄ (c : TauCeti.ArrowWalk Q v v), ¬c.IsCycle

/-- Definitional unfolding of `Combinatorics.Network.IsAcyclicDigraph`. -/
public theorem isAcyclicDigraph_def (Q : V → V → Type v) :
    IsAcyclicDigraph Q = ∀ ⦃v : V⦄ (c : TauCeti.ArrowWalk Q v v), ¬c.IsCycle :=
  rfl

/-- Characterization of `Combinatorics.Network.IsAcyclicDigraph` by absence of directed cycles. -/
public theorem isAcyclicDigraph_iff (Q : V → V → Type v) :
    IsAcyclicDigraph Q ↔ ∀ ⦃v : V⦄ (c : TauCeti.ArrowWalk Q v v), ¬c.IsCycle :=
  Iff.rfl

/-- An arrow family is acyclic if and only if the constant `1` real assignment is acyclic. -/
public theorem isAcyclicDigraph_iff_const_one (Q : V → V → Type v) :
    IsAcyclicDigraph Q ↔
      TauCeti.Assignment.IsAcyclic (Q := Q) (fun _ _ _ ↦ (1 : ℝ)) := by
  rw [isAcyclicDigraph_iff, TauCeti.Assignment.isAcyclic_def]
  constructor
  · intro hQ v c hc _
    exact hQ c hc
  · intro h1 v c hc
    exact h1 c hc fun _ _ ↦ zero_lt_one

/-- Every arrow assignment on an acyclic digraph is acyclic. -/
theorem IsAcyclicDigraph.assignment_isAcyclic {K : Type*} [Zero K] [LT K]
    (hQ : IsAcyclicDigraph Q) (f : TauCeti.Assignment Q K) :
    f.IsAcyclic :=
  (TauCeti.Assignment.isAcyclic_def f).2 fun _ c hc _ ↦ hQ c hc

/-- On a finite acyclic digraph, every nonnegative circulation vanishes identically. -/
theorem IsAcyclicDigraph.eq_zero_of_isCirculation [Fintype V] [∀ x y, Fintype (Q x y)]
    {K : Type*} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (hQ : IsAcyclicDigraph Q) {f : TauCeti.Assignment Q K} (hf : 0 ≤ f)
    (hcirc : TauCeti.IsCirculation f) :
    f = 0 := by
  obtain ⟨D⟩ := TauCeti.nonempty_pathCycleDecomposition hf
  have hpaths : D.paths = [] := D.paths_eq_nil hcirc
  have hcycles : D.cycles = [] := D.cycles_eq_nil_of_isAcyclic (hQ.assignment_isAcyclic f)
  exact (D.paths_eq_nil_and_cycles_eq_nil_iff).1 ⟨hpaths, hcycles⟩

end AcyclicDigraph

/-! ### Multi-commodity arc flows -/

section Multiflow

variable {V : Type u} {Q : V → V → Type v} {ι : Type w}

/-- A *multi-commodity flow* (multiflow) for origins `s`, destinations `t`, and demands `d` is a
family of nonnegative real arrow assignments `X i` whose excess at every vertex `v` equals `d i`
at `t i`, `-d i` at `s i`, and `0` elsewhere. -/
def IsMultiflow [Fintype V] [∀ x y, Fintype (Q x y)]
    (s t : ι → V) (d : ι → ℝ) (X : ι → TauCeti.Assignment Q ℝ) : Prop :=
  (∀ i, 0 ≤ X i) ∧
    ∀ i v, TauCeti.excessAt (X i) v =
      @ite ℝ (v = t i) (Classical.propDecidable _) (d i) 0 -
        @ite ℝ (v = s i) (Classical.propDecidable _) (d i) 0

/-- Definitional unfolding of `Combinatorics.Network.IsMultiflow`. -/
theorem isMultiflow_def [Fintype V] [∀ x y, Fintype (Q x y)]
    (s t : ι → V) (d : ι → ℝ) (X : ι → TauCeti.Assignment Q ℝ) :
    IsMultiflow s t d X =
      ((∀ i, 0 ≤ X i) ∧
        ∀ i v, TauCeti.excessAt (X i) v =
          @ite ℝ (v = t i) (Classical.propDecidable _) (d i) 0 -
            @ite ℝ (v = s i) (Classical.propDecidable _) (d i) 0) :=
  rfl

/-- Characterization of `Combinatorics.Network.IsMultiflow` by nonnegativity and per-commodity
flow conservation. -/
@[simp, grind =]
theorem isMultiflow_iff [Fintype V] [∀ x y, Fintype (Q x y)] [DecidableEq V]
    (s t : ι → V) (d : ι → ℝ) (X : ι → TauCeti.Assignment Q ℝ) :
    IsMultiflow s t d X ↔
      (∀ i, 0 ≤ X i) ∧
        ∀ i v, TauCeti.excessAt (X i) v =
          (if v = t i then d i else 0) - (if v = s i then d i else 0) := by
  rw [isMultiflow_def]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun i v ↦ ?_⟩ <;> convert h2 i v

/-- Each commodity component of a multiflow is arrowwise nonnegative. -/
theorem IsMultiflow.nonneg [Fintype V] [∀ x y, Fintype (Q x y)]
    {s t : ι → V} {d : ι → ℝ} {X : ι → TauCeti.Assignment Q ℝ}
    (hX : IsMultiflow s t d X) (i : ι) : 0 ≤ X i :=
  hX.1 i

/-- Each commodity component of a multiflow satisfies point-to-point excess conservation. -/
theorem IsMultiflow.excessAt_eq [Fintype V] [∀ x y, Fintype (Q x y)] [DecidableEq V]
    {s t : ι → V} {d : ι → ℝ} {X : ι → TauCeti.Assignment Q ℝ}
    (hX : IsMultiflow s t d X) (i : ι) (v : V) :
    TauCeti.excessAt (X i) v = (if v = t i then d i else 0) - (if v = s i then d i else 0) :=
  (isMultiflow_iff s t d X).1 hX |>.2 i v

/-- The aggregate arc flow of a multiflow is nonnegative on every arrow. -/
theorem IsMultiflow.totalArcFlow_nonneg [Fintype V] [∀ x y, Fintype (Q x y)] [Fintype ι]
    {s t : ι → V} {d : ι → ℝ} {X : ι → TauCeti.Assignment Q ℝ}
    (hX : IsMultiflow s t d X) :
    0 ≤ TauCeti.totalArcFlow X :=
  TauCeti.totalArcFlow_nonneg hX.nonneg

/-- Multiflows with fixed terminals and demands are closed under pairwise convex combinations. -/
theorem IsMultiflow.convex_comb [Fintype V] [∀ x y, Fintype (Q x y)]
    {s t : ι → V} {d : ι → ℝ} {X Y : ι → TauCeti.Assignment Q ℝ}
    (hX : IsMultiflow s t d X) (hY : IsMultiflow s t d Y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsMultiflow s t d (fun i ↦ a • X i + b • Y i) := by
  classical
  refine (isMultiflow_iff s t d _).2 ⟨fun i x y e ↦ ?_, fun i v ↦ ?_⟩
  · exact add_nonneg (mul_nonneg ha (hX.nonneg i x y e)) (mul_nonneg hb (hY.nonneg i x y e))
  · have hadd : TauCeti.excessAt (a • X i + b • Y i) v =
        a * TauCeti.excessAt (X i) v + b * TauCeti.excessAt (Y i) v := by
      simp only [TauCeti.excessAt_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hadd, hX.excessAt_eq i v, hY.excessAt_eq i v, ← add_mul, hab, one_mul]

/-- Multiflows with fixed terminals and demands are closed under arbitrary finite convex
combinations. -/
theorem IsMultiflow.convex_finset [Fintype V] [∀ x y, Fintype (Q x y)]
    {s t : ι → V} {d : ι → ℝ} {κ : Type*} (J : Finset κ) (w : κ → ℝ)
    (F : κ → ι → TauCeti.Assignment Q ℝ)
    (hw₀ : ∀ j ∈ J, 0 ≤ w j) (hw₁ : ∑ j ∈ J, w j = 1)
    (hF : ∀ j ∈ J, IsMultiflow s t d (F j)) :
    IsMultiflow s t d (fun i ↦ ∑ j ∈ J, w j • F j i) := by
  classical
  refine (isMultiflow_iff s t d _).2 ⟨fun i x y e ↦ ?_, fun i v ↦ ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun j hj ↦ mul_nonneg (hw₀ j hj) ((hF j hj).nonneg i x y e)
  · have hlin : TauCeti.excessAt (∑ j ∈ J, w j • F j i) v =
        ∑ j ∈ J, w j * TauCeti.excessAt (F j i) v := by
      have hmap : TauCeti.excessAt (∑ j ∈ J, w j • F j i) v =
          ∑ j ∈ J, TauCeti.excessAt (w j • F j i) v := by
        rw [← TauCeti.excessHom_apply, map_sum, Finset.sum_apply]
        simp only [TauCeti.excessHom_apply]
      rw [hmap]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [TauCeti.excessAt_def, Pi.smul_apply, smul_eq_mul, ← mul_sum]
      ring
    rw [hlin]
    have hconst : ∑ j ∈ J, w j * TauCeti.excessAt (F j i) v =
        ∑ j ∈ J, w j * ((if v = t i then d i else 0) - (if v = s i then d i else 0)) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [(hF j hj).excessAt_eq i v]
    rw [hconst, ← Finset.sum_mul, hw₁, one_mul]

end Multiflow

/-! ### Unsplittable commodity flows and multiflows -/

section Unsplittable

variable {V : Type u} {Q : V → V → Type v} {ι : Type w}

/-- A single-commodity assignment `f` is *unsplittable* from `s` to `t` for demand `d` if there
exists a simple directed path `p` from `s` to `t` such that `f = walkAssignment p.1 d`. -/
def IsUnsplittableCommodity (s t : V) (d : ℝ) (f : TauCeti.Assignment Q ℝ) : Prop :=
  ∃ p : TauCeti.SimplePath Q s t, f = TauCeti.walkAssignment p.1 d

/-- Definitional unfolding of `Combinatorics.Network.IsUnsplittableCommodity`. -/
theorem isUnsplittableCommodity_def (s t : V) (d : ℝ) (f : TauCeti.Assignment Q ℝ) :
    IsUnsplittableCommodity s t d f =
      ∃ p : TauCeti.SimplePath Q s t, f = TauCeti.walkAssignment p.1 d :=
  rfl

/-- Characterization of `Combinatorics.Network.IsUnsplittableCommodity`. -/
theorem isUnsplittableCommodity_iff (s t : V) (d : ℝ) (f : TauCeti.Assignment Q ℝ) :
    IsUnsplittableCommodity s t d f ↔
      ∃ p : TauCeti.SimplePath Q s t, f = TauCeti.walkAssignment p.1 d :=
  Iff.rfl

/-- Every arrow value of an unsplittable commodity flow of demand `d` is either `0` or `d`. -/
theorem IsUnsplittableCommodity.apply_eq_zero_or_eq {s t : V} {d : ℝ}
    {f : TauCeti.Assignment Q ℝ} (hf : IsUnsplittableCommodity s t d f)
    {x y : V} (e : Q x y) :
    f e = 0 ∨ f e = d := by
  classical
  obtain ⟨p, rfl⟩ := hf
  by_cases he : (⟨x, y, e⟩ : Σ a b, Q a b) ∈ p.1.arrows
  · exact Or.inr (TauCeti.walkAssignment_eq_of_mem p.2.nodup_arrows d he)
  · exact Or.inl (TauCeti.walkAssignment_eq_zero_of_notMem p.1 d he)

/-- An unsplittable commodity flow of nonnegative demand is arrowwise nonnegative. -/
theorem IsUnsplittableCommodity.nonneg {s t : V} {d : ℝ}
    {f : TauCeti.Assignment Q ℝ} (hf : IsUnsplittableCommodity s t d f) (hd : 0 ≤ d) :
    0 ≤ f := by
  obtain ⟨p, rfl⟩ := hf
  exact TauCeti.walkAssignment_nonneg p.1 hd

/-- An unsplittable commodity flow from `s` to `t` of demand `d` has excess `d` at `t`, `-d` at
`s`, and `0` elsewhere. -/
theorem IsUnsplittableCommodity.excessAt_eq [Fintype V] [∀ x y, Fintype (Q x y)] [DecidableEq V]
    {s t : V} {d : ℝ} {f : TauCeti.Assignment Q ℝ}
    (hf : IsUnsplittableCommodity s t d f) (v : V) :
    TauCeti.excessAt f v = (if v = t then d else 0) - (if v = s then d else 0) := by
  obtain ⟨p, rfl⟩ := hf
  exact TauCeti.excessAt_walkAssignment p.1 d v

/-- **Two-value unsplittability characterization on finite acyclic digraphs.** On a finite acyclic
digraph, if `0 < d` and a nonnegative assignment `f` satisfies `s`–`t` excess conservation with
demand `d` and takes only the values `0` and `d` on every arrow, then `f` is unsplittable. -/
theorem isUnsplittableCommodity_of_mem_pair [Fintype V] [∀ x y, Fintype (Q x y)] [DecidableEq V]
    (hQ : IsAcyclicDigraph Q) {s t : V} {d : ℝ} (hd : 0 < d) {f : TauCeti.Assignment Q ℝ}
    (hf : 0 ≤ f)
    (hex : ∀ v, TauCeti.excessAt f v = (if v = t then d else 0) - (if v = s then d else 0))
    (hmem : ∀ ⦃x y : V⦄ (e : Q x y), f e = 0 ∨ f e = d) :
    IsUnsplittableCommodity s t d f := by
  by_cases hst : s = t
  · subst hst
    have hcirc : TauCeti.IsCirculation f := (TauCeti.isCirculation_iff f).2 fun v ↦ by
      rw [hex v, sub_self]
    have hf0 : f = 0 := hQ.eq_zero_of_isCirculation hf hcirc
    exact ⟨TauCeti.SimplePath.nil s, by simp [hf0]⟩
  · obtain ⟨x, hx0, hxsum, hxle, hxcirc⟩ :=
      TauCeti.exists_pathFlow_of_arcFlow (s := fun _ : Unit ↦ s) (t := fun _ : Unit ↦ t)
        (d := fun _ : Unit ↦ d) (f := fun _ : Unit ↦ f)
        (fun _ ↦ hf) (fun _ ↦ hd.le) (fun _ ↦ hex)
    have hres_nonneg : 0 ≤ f - TauCeti.pathFlowToArc x () := sub_nonneg.2 (hxle ())
    have hres0 : f - TauCeti.pathFlowToArc x () = 0 :=
      hQ.eq_zero_of_isCirculation hres_nonneg (hxcirc ())
    have hfeq : f = TauCeti.pathFlowToArc x () := sub_eq_zero.1 hres0
    have hpos_sum : ∑ _p ∈ TauCeti.simplePathFinset Q s t, (0 : ℝ) <
        ∑ p ∈ TauCeti.simplePathFinset Q s t, x () p := by
      simpa [hxsum ()] using hd
    obtain ⟨p₀, -, hp₀⟩ := Finset.exists_lt_of_sum_lt hpos_sum
    have hp₀_le : TauCeti.walkAssignment p₀.1 (x () p₀) ≤ f := by
      rw [hfeq, TauCeti.pathFlowToArc_def]
      exact Finset.single_le_sum
        (fun p _ ↦ TauCeti.walkAssignment_nonneg p.1 (hx0 () p))
        (TauCeti.mem_simplePathFinset p₀)
    have hp₀_eq : ∀ ⦃u v : V⦄ (e : Q u v),
        (⟨u, v, e⟩ : Σ a b, Q a b) ∈ p₀.1.arrows → f e = d := by
      intro u v e he
      have hpos_e : 0 < f e := by
        have h1 : TauCeti.walkAssignment p₀.1 (x () p₀) e = x () p₀ :=
          TauCeti.walkAssignment_eq_of_mem p₀.2.nodup_arrows (x () p₀) he
        exact lt_of_lt_of_le (h1.symm ▸ hp₀) (hp₀_le u v e)
      exact (hmem e).resolve_left hpos_e.ne'
    have hd_le : TauCeti.walkAssignment p₀.1 d ≤ f := by
      intro u v e
      by_cases he : (⟨u, v, e⟩ : Σ a b, Q a b) ∈ p₀.1.arrows
      · rw [TauCeti.walkAssignment_eq_of_mem p₀.2.nodup_arrows d he, hp₀_eq e he]
      · rw [TauCeti.walkAssignment_eq_zero_of_notMem p₀.1 d he]
        exact hf u v e
    have hcirc2 : TauCeti.IsCirculation (f - TauCeti.walkAssignment p₀.1 d) :=
      (TauCeti.isCirculation_iff _).2 fun v ↦ by
        rw [TauCeti.excessAt_sub, hex v, TauCeti.excessAt_walkAssignment, sub_self]
    have hzero : f - TauCeti.walkAssignment p₀.1 d = 0 :=
      hQ.eq_zero_of_isCirculation (sub_nonneg.2 hd_le) hcirc2
    exact ⟨p₀, sub_eq_zero.1 hzero⟩

/-- A multi-commodity assignment `Y : ι → TauCeti.Assignment Q ℝ` is an *unsplittable multiflow*
if every commodity `i` is routed unsplittably along a single simple path from `s i` to `t i`. -/
def IsUnsplittableMultiflow (s t : ι → V) (d : ι → ℝ)
    (Y : ι → TauCeti.Assignment Q ℝ) : Prop :=
  ∀ i, IsUnsplittableCommodity (s i) (t i) (d i) (Y i)

/-- Definitional unfolding of `Combinatorics.Network.IsUnsplittableMultiflow`. -/
theorem isUnsplittableMultiflow_def (s t : ι → V) (d : ι → ℝ)
    (Y : ι → TauCeti.Assignment Q ℝ) :
    IsUnsplittableMultiflow s t d Y =
      ∀ i, IsUnsplittableCommodity (s i) (t i) (d i) (Y i) :=
  rfl

/-- Characterization of `Combinatorics.Network.IsUnsplittableMultiflow`. -/
@[simp, grind =]
theorem isUnsplittableMultiflow_iff (s t : ι → V) (d : ι → ℝ)
    (Y : ι → TauCeti.Assignment Q ℝ) :
    IsUnsplittableMultiflow s t d Y ↔
      ∀ i, IsUnsplittableCommodity (s i) (t i) (d i) (Y i) :=
  Iff.rfl

/-- Every commodity component of an unsplittable multiflow with nonnegative demands is
nonnegative. -/
theorem IsUnsplittableMultiflow.nonneg {s t : ι → V} {d : ι → ℝ}
    {Y : ι → TauCeti.Assignment Q ℝ} (hY : IsUnsplittableMultiflow s t d Y)
    (hd : ∀ i, 0 ≤ d i) (i : ι) :
    0 ≤ Y i :=
  (hY i).nonneg (hd i)

/-- Every unsplittable multiflow with nonnegative demands is a multiflow. -/
theorem IsUnsplittableMultiflow.isMultiflow [Fintype V] [∀ x y, Fintype (Q x y)]
    {s t : ι → V} {d : ι → ℝ} {Y : ι → TauCeti.Assignment Q ℝ}
    (hY : IsUnsplittableMultiflow s t d Y) (hd : ∀ i, 0 ≤ d i) :
    IsMultiflow s t d Y := by
  classical
  refine (isMultiflow_iff s t d Y).2 ⟨hY.nonneg hd, fun i v ↦ (hY i).excessAt_eq v⟩

end Unsplittable

/-! ### Maximum demand -/

section MaxDemand

variable {ι : Type w} [Fintype ι] [Nonempty ι]

/-- The maximum demand `maxDemand d` across a nonempty finite commodity index type `ι`. -/
def maxDemand (d : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty d

/-- Definitional unfolding of `Combinatorics.Network.maxDemand`. -/
theorem maxDemand_def (d : ι → ℝ) :
    maxDemand d = Finset.univ.sup' Finset.univ_nonempty d :=
  rfl

/-- Every commodity demand is bounded above by `maxDemand d`. -/
theorem le_maxDemand (d : ι → ℝ) (i : ι) : d i ≤ maxDemand d :=
  Finset.le_sup' d (Finset.mem_univ i)

/-- If at least one commodity has strictly positive demand, then `maxDemand d` is strictly
positive. -/
theorem maxDemand_pos {d : ι → ℝ} (hd : ∃ i, 0 < d i) : 0 < maxDemand d := by
  obtain ⟨i, hi⟩ := hd
  exact lt_of_lt_of_le hi (le_maxDemand d i)

/-- If at least one commodity has nonnegative demand, then `maxDemand d` is nonnegative. -/
theorem maxDemand_nonneg {d : ι → ℝ} (hd : ∃ i, 0 ≤ d i) : 0 ≤ maxDemand d := by
  obtain ⟨i, hi⟩ := hd
  exact le_trans hi (le_maxDemand d i)

/-- For a singleton commodity index type, `maxDemand d` equals the unique commodity demand. -/
theorem maxDemand_eq_of_subsingleton [Subsingleton ι] (d : ι → ℝ) (i : ι) :
    maxDemand d = d i := by
  refine le_antisymm ?_ (le_maxDemand d i)
  exact Finset.sup'_le Finset.univ_nonempty d fun j _ ↦ by rw [Subsingleton.elim j i]

end MaxDemand

/-! ### Single-source unsplittable flow conjectures and theorems -/

section Conjectures

/-- **Goemans' Unsplittable Min-Cost Flow Conjecture** (Goemans 1999; see Dinitz, Garg, and
Goemans, *Combinatorica* 19(1), 1999, pp. 17–41; Skutella, *Math. Program.* 91, 2002,
pp. 493–514): given a finite directed network `Q`, single source `s₀`, targets `t : ι → V`,
positive demands `d : ι → ℝ`, a multiflow `X`, and nonnegative arc costs `c`, there exists an
unsplittable multiflow `Y` whose aggregate arc flow satisfies `totalArcFlow Y e ≤
totalArcFlow X e + maxDemand d` on every arc `e` and whose total arc cost is at most that of
`X`. -/
def GoemansUnsplittableConjecture : Prop :=
  ∀ {V : Type u} {Q : V → V → Type v} {ι : Type w}
    [Fintype V] [∀ x y, Fintype (Q x y)] [Fintype ι] [Nonempty ι]
    (s₀ : V) (t : ι → V) (d : ι → ℝ) (X : ι → TauCeti.Assignment Q ℝ)
    (c : TauCeti.Assignment Q ℝ),
    (∀ i, 0 < d i) →
    IsMultiflow (fun _ ↦ s₀) t d X →
    0 ≤ c →
    ∃ Y : ι → TauCeti.Assignment Q ℝ,
      IsUnsplittableMultiflow (fun _ ↦ s₀) t d Y ∧
      (∀ ⦃x y : V⦄ (e : Q x y),
        TauCeti.totalArcFlow Y e ≤ TauCeti.totalArcFlow X e + maxDemand d) ∧
      TauCeti.assignmentCost c (TauCeti.totalArcFlow Y) ≤
        TauCeti.assignmentCost c (TauCeti.totalArcFlow X)

/-- Definitional unfolding of `Combinatorics.Network.GoemansUnsplittableConjecture`. -/
theorem goemansUnsplittableConjecture_def :
    GoemansUnsplittableConjecture.{u, v, w} =
      (∀ {V : Type u} {Q : V → V → Type v} {ι : Type w}
        [Fintype V] [∀ x y, Fintype (Q x y)] [Fintype ι] [Nonempty ι]
        (s₀ : V) (t : ι → V) (d : ι → ℝ) (X : ι → TauCeti.Assignment Q ℝ)
        (c : TauCeti.Assignment Q ℝ),
        (∀ i, 0 < d i) →
        IsMultiflow (fun _ ↦ s₀) t d X →
        0 ≤ c →
        ∃ Y : ι → TauCeti.Assignment Q ℝ,
          IsUnsplittableMultiflow (fun _ ↦ s₀) t d Y ∧
          (∀ ⦃x y : V⦄ (e : Q x y),
            TauCeti.totalArcFlow Y e ≤ TauCeti.totalArcFlow X e + maxDemand d) ∧
          TauCeti.assignmentCost c (TauCeti.totalArcFlow Y) ≤
            TauCeti.assignmentCost c (TauCeti.totalArcFlow X)) :=
  rfl

/-- Characterization of `Combinatorics.Network.GoemansUnsplittableConjecture`. -/
theorem goemansUnsplittableConjecture_iff :
    GoemansUnsplittableConjecture.{u, v, w} ↔
      ∀ {V : Type u} {Q : V → V → Type v} {ι : Type w}
        [Fintype V] [∀ x y, Fintype (Q x y)] [Fintype ι] [Nonempty ι]
        (s₀ : V) (t : ι → V) (d : ι → ℝ) (X : ι → TauCeti.Assignment Q ℝ)
        (c : TauCeti.Assignment Q ℝ),
        (∀ i, 0 < d i) →
        IsMultiflow (fun _ ↦ s₀) t d X →
        0 ≤ c →
        ∃ Y : ι → TauCeti.Assignment Q ℝ,
          IsUnsplittableMultiflow (fun _ ↦ s₀) t d Y ∧
          (∀ ⦃x y : V⦄ (e : Q x y),
            TauCeti.totalArcFlow Y e ≤ TauCeti.totalArcFlow X e + maxDemand d) ∧
          TauCeti.assignmentCost c (TauCeti.totalArcFlow Y) ≤
            TauCeti.assignmentCost c (TauCeti.totalArcFlow X) :=
  Iff.rfl

/-- **Morell–Skutella Convex-Hull Conjecture** (Morell and Skutella, 2021; convex-combination
strengthening of Goemans 1999 on acyclic digraphs): on every finite acyclic digraph `Q`, for
any single-source multiflow `X` with positive demands `d`, the aggregate arc flow
`totalArcFlow X` lies in the convex hull of aggregate arc flows of unsplittable multiflows `Y`
satisfying both `totalArcFlow X e - maxDemand d ≤ totalArcFlow Y e` and
`totalArcFlow Y e ≤ totalArcFlow X e + maxDemand d` on every arc `e`. -/
def MorellSkutellaConjecture : Prop :=
  ∀ {V : Type u} {Q : V → V → Type v} {ι : Type w}
    [Fintype V] [∀ x y, Fintype (Q x y)] [Fintype ι] [Nonempty ι],
    IsAcyclicDigraph Q →
    ∀ (s₀ : V) (t : ι → V) (d : ι → ℝ) (X : ι → TauCeti.Assignment Q ℝ),
      (∀ i, 0 < d i) →
      IsMultiflow (fun _ ↦ s₀) t d X →
      TauCeti.totalArcFlow X ∈
        convexHull ℝ
          {f : TauCeti.Assignment Q ℝ |
            ∃ Y : ι → TauCeti.Assignment Q ℝ,
              IsUnsplittableMultiflow (fun _ ↦ s₀) t d Y ∧
              f = TauCeti.totalArcFlow Y ∧
              ∀ ⦃x y : V⦄ (e : Q x y),
                TauCeti.totalArcFlow X e - maxDemand d ≤ TauCeti.totalArcFlow Y e ∧
                TauCeti.totalArcFlow Y e ≤ TauCeti.totalArcFlow X e + maxDemand d}

/-- Definitional unfolding of `Combinatorics.Network.MorellSkutellaConjecture`. -/
theorem morellSkutellaConjecture_def :
    MorellSkutellaConjecture.{u, v, w} =
      (∀ {V : Type u} {Q : V → V → Type v} {ι : Type w}
        [Fintype V] [∀ x y, Fintype (Q x y)] [Fintype ι] [Nonempty ι],
        IsAcyclicDigraph Q →
        ∀ (s₀ : V) (t : ι → V) (d : ι → ℝ) (X : ι → TauCeti.Assignment Q ℝ),
          (∀ i, 0 < d i) →
          IsMultiflow (fun _ ↦ s₀) t d X →
          TauCeti.totalArcFlow X ∈
            convexHull ℝ
              {f : TauCeti.Assignment Q ℝ |
                ∃ Y : ι → TauCeti.Assignment Q ℝ,
                  IsUnsplittableMultiflow (fun _ ↦ s₀) t d Y ∧
                  f = TauCeti.totalArcFlow Y ∧
                  ∀ ⦃x y : V⦄ (e : Q x y),
                    TauCeti.totalArcFlow X e - maxDemand d ≤ TauCeti.totalArcFlow Y e ∧
                    TauCeti.totalArcFlow Y e ≤ TauCeti.totalArcFlow X e + maxDemand d}) :=
  rfl

/-- Characterization of `Combinatorics.Network.MorellSkutellaConjecture`. -/
theorem morellSkutellaConjecture_iff :
    MorellSkutellaConjecture.{u, v, w} ↔
      ∀ {V : Type u} {Q : V → V → Type v} {ι : Type w}
        [Fintype V] [∀ x y, Fintype (Q x y)] [Fintype ι] [Nonempty ι],
        IsAcyclicDigraph Q →
        ∀ (s₀ : V) (t : ι → V) (d : ι → ℝ) (X : ι → TauCeti.Assignment Q ℝ),
          (∀ i, 0 < d i) →
          IsMultiflow (fun _ ↦ s₀) t d X →
          TauCeti.totalArcFlow X ∈
            convexHull ℝ
              {f : TauCeti.Assignment Q ℝ |
                ∃ Y : ι → TauCeti.Assignment Q ℝ,
                  IsUnsplittableMultiflow (fun _ ↦ s₀) t d Y ∧
                  f = TauCeti.totalArcFlow Y ∧
                  ∀ ⦃x y : V⦄ (e : Q x y),
                    TauCeti.totalArcFlow X e - maxDemand d ≤ TauCeti.totalArcFlow Y e ∧
                    TauCeti.totalArcFlow Y e ≤ TauCeti.totalArcFlow X e + maxDemand d} :=
  Iff.rfl

/-- **Convex-hull minimum-cost extraction.** If `f` lies in the convex hull of a set `S` of
assignments, then every real cost functional `assignmentCost c` attains at most
`assignmentCost c f` on some element of `S`. -/
private lemma exists_assignmentCost_le_of_mem_convexHull
    {V : Type u} {Q : V → V → Type v} [Fintype V] [∀ x y, Fintype (Q x y)]
    {S : Set (TauCeti.Assignment Q ℝ)} {f : TauCeti.Assignment Q ℝ}
    (hf : f ∈ convexHull ℝ S) (c : TauCeti.Assignment Q ℝ) :
    ∃ g ∈ S, TauCeti.assignmentCost c g ≤ TauCeti.assignmentCost c f := by
  classical
  rw [_root_.convexHull_eq] at hf
  rcases hf with ⟨κ, t, w, z, hw₀, hw₁, hz, hcm⟩
  have hsum : ∑ i ∈ t, w i • z i = f := by
    rw [← Finset.centerMass_eq_of_sum_1 t z hw₁, hcm]
  let tpos : Finset κ := t.filter fun i ↦ 0 < w i
  have htpos_ne : tpos.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : ∀ i ∈ t, w i = 0 := fun i hi ↦ by
      have hnot : ¬(0 < w i) := fun hlt ↦ by
        have hm : i ∈ tpos := Finset.mem_filter.2 ⟨hi, hlt⟩
        rw [hemp] at hm
        exact Finset.notMem_empty i hm
      exact le_antisymm (not_lt.1 hnot) (hw₀ i hi)
    have hsum0 : ∑ i ∈ t, w i = 0 := Finset.sum_eq_zero hzero
    linarith
  obtain ⟨i₀, hi₀, hmin⟩ :=
    Finset.exists_min_image tpos (fun i ↦ TauCeti.assignmentCost c (z i)) htpos_ne
  have hi₀_t : i₀ ∈ t := (Finset.mem_filter.1 hi₀).1
  refine ⟨z i₀, hz i₀ hi₀_t, ?_⟩
  have hcost_f :
      TauCeti.assignmentCost c f = ∑ i ∈ t, w i * TauCeti.assignmentCost c (z i) := by
    rw [← hsum]
    clear hsum hcm hmin i₀ hi₀ hi₀_t htpos_ne tpos hz hw₀ hw₁
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, TauCeti.assignmentCost_add_right,
        TauCeti.assignmentCost_smul_right, smul_eq_mul, ih]
  have hsplit : ∑ i ∈ t, w i * TauCeti.assignmentCost c (z i) =
      ∑ i ∈ tpos, w i * TauCeti.assignmentCost c (z i) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    by_cases hpos : 0 < w i
    · simp [hpos]
    · have hwzero : w i = 0 := le_antisymm (not_lt.1 hpos) (hw₀ i hi)
      simp [hwzero]
  have hwpos_sum : ∑ i ∈ tpos, w i = 1 := by
    rw [← hw₁, Finset.sum_filter]
    symm
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    by_cases hpos : 0 < w i
    · simp [hpos]
    · have hwzero : w i = 0 := le_antisymm (not_lt.1 hpos) (hw₀ i hi)
      simp [hwzero]
  have hle : TauCeti.assignmentCost c (z i₀) =
      ∑ i ∈ tpos, w i * TauCeti.assignmentCost c (z i₀) := by
    rw [← Finset.sum_mul, hwpos_sum, one_mul]
  rw [hle, hcost_f, hsplit]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hwi : 0 ≤ w i := hw₀ i (Finset.mem_filter.1 hi).1
  exact mul_le_mul_of_nonneg_left (hmin i hi) hwi

/-- Assuming `MorellSkutellaConjecture`, Goemans' congestion-and-cost bound holds on every finite
acyclic digraph (even without sign restrictions on the cost assignment `c`). -/
theorem morellSkutella_implies_goemans_acyclic
    (hMS : MorellSkutellaConjecture.{u, v, w})
    {V : Type u} {Q : V → V → Type v} {ι : Type w}
    [Fintype V] [∀ x y, Fintype (Q x y)] [Fintype ι] [Nonempty ι]
    (hQ : IsAcyclicDigraph Q) (s₀ : V) (t : ι → V) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) (X : ι → TauCeti.Assignment Q ℝ)
    (hX : IsMultiflow (fun _ ↦ s₀) t d X) (c : TauCeti.Assignment Q ℝ) :
    ∃ Y : ι → TauCeti.Assignment Q ℝ,
      IsUnsplittableMultiflow (fun _ ↦ s₀) t d Y ∧
      (∀ ⦃x y : V⦄ (e : Q x y),
        TauCeti.totalArcFlow Y e ≤ TauCeti.totalArcFlow X e + maxDemand d) ∧
      TauCeti.assignmentCost c (TauCeti.totalArcFlow Y) ≤
        TauCeti.assignmentCost c (TauCeti.totalArcFlow X) := by
  have hmem := hMS hQ s₀ t d X hd hX
  obtain ⟨g, ⟨Y, hY, rfl, hbd⟩, hcost⟩ := exists_assignmentCost_le_of_mem_convexHull hmem c
  exact ⟨Y, hY, fun x y e ↦ (hbd e).2, hcost⟩

/-- **Single-commodity case of the Morell–Skutella conjecture.** On any finite acyclic digraph,
every single-commodity multiflow with positive demand lies in the convex hull of unsplittable
simple-path flows satisfying both two-sided additive `maxDemand d` bounds. -/
theorem single_commodity_morellSkutella
    {V : Type u} {Q : V → V → Type v} {ι : Type w}
    [Fintype V] [∀ x y, Fintype (Q x y)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
    (hQ : IsAcyclicDigraph Q) (s₀ : V) (t : ι → V) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) (X : ι → TauCeti.Assignment Q ℝ)
    (hX : IsMultiflow (fun _ ↦ s₀) t d X) :
    TauCeti.totalArcFlow X ∈
      convexHull ℝ
        {f : TauCeti.Assignment Q ℝ |
          ∃ Y : ι → TauCeti.Assignment Q ℝ,
            IsUnsplittableMultiflow (fun _ ↦ s₀) t d Y ∧
            f = TauCeti.totalArcFlow Y ∧
            ∀ ⦃x y : V⦄ (e : Q x y),
              TauCeti.totalArcFlow X e - maxDemand d ≤ TauCeti.totalArcFlow Y e ∧
              TauCeti.totalArcFlow Y e ≤ TauCeti.totalArcFlow X e + maxDemand d} := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  have htot_eq : TauCeti.totalArcFlow X = X i₀ := by
    funext x y e
    rw [TauCeti.totalArcFlow_apply, Fintype.sum_eq_single i₀ fun j hj ↦
      False.elim (hj (Subsingleton.elim j i₀))]
  obtain ⟨x, hx0, hxsum, hxle, hxcirc⟩ :=
    TauCeti.exists_pathFlow_of_arcFlow (s := fun _ : ι ↦ s₀) (t := t) (d := d) (f := X)
      hX.nonneg (fun i ↦ (hd i).le) hX.excessAt_eq
  have hres0 : X i₀ - TauCeti.pathFlowToArc x i₀ = 0 :=
    hQ.eq_zero_of_isCirculation (sub_nonneg.2 (hxle i₀)) (hxcirc i₀)
  have hXeq : X i₀ = TauCeti.pathFlowToArc x i₀ := sub_eq_zero.1 hres0
  have hX_le : ∀ ⦃u v : V⦄ (e : Q u v), TauCeti.totalArcFlow X e ≤ maxDemand d := by
    intro u v e
    rw [htot_eq, hXeq, TauCeti.pathFlowToArc_apply]
    calc
      ∑ p ∈ TauCeti.simplePathFinset Q s₀ (t i₀), TauCeti.walkAssignment p.1 (x i₀ p) e
          ≤ ∑ p ∈ TauCeti.simplePathFinset Q s₀ (t i₀), x i₀ p :=
            Finset.sum_le_sum fun p _ ↦ TauCeti.walkAssignment_le p.2.nodup_arrows (hx0 i₀ p) e
      _ = d i₀ := hxsum i₀
      _ ≤ maxDemand d := le_maxDemand d i₀
  have hpath_mem : ∀ p : TauCeti.SimplePath Q s₀ (t i₀),
      TauCeti.walkAssignment p.1 (d i₀) ∈
        {f : TauCeti.Assignment Q ℝ |
          ∃ Y : ι → TauCeti.Assignment Q ℝ,
            IsUnsplittableMultiflow (fun _ ↦ s₀) t d Y ∧
            f = TauCeti.totalArcFlow Y ∧
            ∀ ⦃x y : V⦄ (e : Q x y),
              TauCeti.totalArcFlow X e - maxDemand d ≤ TauCeti.totalArcFlow Y e ∧
              TauCeti.totalArcFlow Y e ≤ TauCeti.totalArcFlow X e + maxDemand d} := by
    intro p
    let Y : ι → TauCeti.Assignment Q ℝ := fun _ ↦ TauCeti.walkAssignment p.1 (d i₀)
    have hY_tot : TauCeti.totalArcFlow Y = TauCeti.walkAssignment p.1 (d i₀) := by
      funext x y e
      rw [TauCeti.totalArcFlow_apply, Fintype.sum_eq_single i₀ fun j hj ↦
        False.elim (hj (Subsingleton.elim j i₀))]
    refine ⟨Y, fun i ↦ ?_, hY_tot.symm, fun x y e ↦ ?_⟩
    · obtain rfl : i = i₀ := Subsingleton.elim i i₀
      exact ⟨p, rfl⟩
    · rw [hY_tot]
      have h0 : 0 ≤ TauCeti.walkAssignment p.1 (d i₀) e :=
        TauCeti.walkAssignment_nonneg p.1 (hd i₀).le x y e
      have h1 : TauCeti.walkAssignment p.1 (d i₀) e ≤ d i₀ :=
        TauCeti.walkAssignment_le p.2.nodup_arrows (hd i₀).le e
      have h2 : d i₀ ≤ maxDemand d := le_maxDemand d i₀
      have h3 : 0 ≤ TauCeti.totalArcFlow X e := hX.totalArcFlow_nonneg x y e
      have h4 : TauCeti.totalArcFlow X e ≤ maxDemand d := hX_le e
      exact ⟨by linarith, by linarith⟩
  let P := TauCeti.simplePathFinset Q s₀ (t i₀)
  let w : TauCeti.SimplePath Q s₀ (t i₀) → ℝ := fun p ↦ x i₀ p / d i₀
  have hw₀ : ∀ p ∈ P, 0 ≤ w p := fun p _ ↦ div_nonneg (hx0 i₀ p) (hd i₀).le
  have hwsum : ∑ p ∈ P, w p = 1 := by
    have hdne : d i₀ ≠ 0 := (hd i₀).ne'
    calc
      ∑ p ∈ P, x i₀ p / d i₀ = (∑ p ∈ P, x i₀ p) / d i₀ := (Finset.sum_div P (x i₀) (d i₀)).symm
      _ = d i₀ / d i₀ := by rw [hxsum i₀]
      _ = 1 := div_self hdne
  have hwcm : P.centerMass w (fun p ↦ TauCeti.walkAssignment p.1 (d i₀)) =
      TauCeti.totalArcFlow X := by
    rw [Finset.centerMass_eq_of_sum_1 P _ hwsum, htot_eq, hXeq, TauCeti.pathFlowToArc_def]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    funext u v e
    simp only [Pi.smul_apply, smul_eq_mul, TauCeti.walkAssignment_apply]
    have hmul : w p * ((p.1.arrows.count ⟨u, v, e⟩ : ℕ) • d i₀) =
        (p.1.arrows.count ⟨u, v, e⟩ : ℕ) • (w p * d i₀) := by
      simp only [nsmul_eq_mul]
      ring
    rw [hmul, show w p * d i₀ = x i₀ p from div_mul_cancel₀ _ (hd i₀).ne']
  have hmem := Finset.centerMass_mem_convexHull P hw₀ (by linarith) fun p _ ↦ hpath_mem p
  rwa [hwcm] at hmem

end Conjectures

/-! ### Nontrivial witnesses -/

section Witnesses

private def fin2CycleHom (u v : Fin 2) : Type :=
  PLift ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))

private def fin3DagHom (u v : Fin 3) : Type :=
  PLift ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2))

private instance instFintypeFin3DagHom (u v : Fin 3) : Fintype (fin3DagHom u v) := by
  unfold fin3DagHom
  infer_instance

private instance instSubsingletonFin3DagHom (u v : Fin 3) : Subsingleton (fin3DagHom u v) :=
  ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩

private noncomputable def fin3SplitFlow : Fin 2 → TauCeti.Assignment fin3DagHom ℝ :=
  fun _ u v _ ↦
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2) then (1 / 2 : ℝ) else 0

private lemma fin3DagHom_isAcyclic : IsAcyclicDigraph fin3DagHom := by
  intro v c hc
  have hne : c.arrows ≠ [] := hc.arrows_ne_nil
  have hlt : ∀ ⦃a b : Fin 3⦄, fin3DagHom a b → a.val < b.val := by
    intro a b e
    rcases e with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> decide
  have hwalk : ∀ ⦃a b : Fin 3⦄ (p : TauCeti.ArrowWalk fin3DagHom a b), a.val ≤ b.val := by
    intro a b p
    induction p with
    | nil => exact le_rfl
    | cons _ e ih => exact le_trans ih (hlt e).le
  cases c with
  | nil => exact hne (TauCeti.ArrowWalk.arrows_nil _)
  | cons p e => exact absurd (lt_of_le_of_lt (hwalk p) (hlt e)) (lt_irrefl v.val)

/-- Positive and negative witnesses for `IsAcyclicDigraph` on `Fin 2` and `Fin 3`. -/
theorem exists_nontrivial_isAcyclicDigraph_and_not :
    (∃ (V : Type) (Q : V → V → Type), Nonempty V ∧ (∃ x y : V, Nonempty (Q x y)) ∧
      IsAcyclicDigraph Q) ∧
    (∃ (V : Type) (Q : V → V → Type), Nonempty V ∧ ¬IsAcyclicDigraph Q) := by
  refine ⟨⟨Fin 3, fin3DagHom, ⟨0⟩, ⟨0, 1, ⟨⟨Or.inl ⟨rfl, rfl⟩⟩⟩⟩, fin3DagHom_isAcyclic⟩,
      ⟨Fin 2, fin2CycleHom, ⟨0⟩, ?_⟩⟩
  intro hacyc
  have e01 : fin2CycleHom 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩
  have e10 : fin2CycleHom 1 0 := ⟨Or.inr ⟨rfl, rfl⟩⟩
  have hp : ((TauCeti.ArrowWalk.nil (0 : Fin 2)).cons e01).IsPath :=
    TauCeti.ArrowWalk.isPath_nil_cons e01 (by decide)
  exact hacyc (((TauCeti.ArrowWalk.nil (0 : Fin 2)).cons e01).cons e10) (hp.isCycle_cons e10)

/-- Positive and negative witnesses for `IsUnsplittableMultiflow` on a 3-vertex acyclic digraph
with two unit-demand commodities. -/
theorem exists_nontrivial_isUnsplittableMultiflow_and_not :
    ∃ (Q : Fin 3 → Fin 3 → Type) (_ : ∀ u v, Fintype (Q u v))
      (s t : Fin 2 → Fin 3) (d : Fin 2 → ℝ)
      (X Y : Fin 2 → TauCeti.Assignment Q ℝ),
      IsAcyclicDigraph Q ∧
      (∀ i, 0 < d i) ∧
      IsMultiflow s t d X ∧
      ¬IsUnsplittableMultiflow s t d X ∧
      IsUnsplittableMultiflow s t d Y ∧
      (∀ ⦃x y : Fin 3⦄ (e : Q x y),
        TauCeti.totalArcFlow Y e ≤ TauCeti.totalArcFlow X e + maxDemand d) := by
  let s : Fin 2 → Fin 3 := fun _ ↦ 0
  let t : Fin 2 → Fin 3 := fun _ ↦ 2
  let d : Fin 2 → ℝ := fun _ ↦ 1
  have e01 : fin3DagHom 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩
  have e12 : fin3DagHom 1 2 := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have e02 : fin3DagHom 0 2 := ⟨Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  let p012 : TauCeti.SimplePath fin3DagHom 0 2 :=
    ⟨((TauCeti.ArrowWalk.nil (0 : Fin 3)).cons e01).cons e12, by
      rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
        TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]
      decide⟩
  let p02 : TauCeti.SimplePath fin3DagHom 0 2 := TauCeti.SimplePath.single e02 (by decide)
  let Y : Fin 2 → TauCeti.Assignment fin3DagHom ℝ := fun i ↦
    if i = 0 then TauCeti.walkAssignment p012.1 1 else TauCeti.walkAssignment p02.1 1
  have hsum (i : Fin 2) (u v : Fin 3) :
      (∑ e : fin3DagHom u v, fin3SplitFlow i e) =
        if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2) then (1 / 2 : ℝ) else 0 := by
    by_cases h : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2)
    · rw [Fintype.sum_eq_single ⟨h⟩ fun e hne ↦ False.elim (hne (Subsingleton.elim e ⟨h⟩))]
      simp [fin3SplitFlow, h]
    · rw [Fintype.sum_eq_zero _ fun e ↦ False.elim (h e.down)]
      simp [h]
  have hX : IsMultiflow s t d fin3SplitFlow := by
    refine (isMultiflow_iff s t d fin3SplitFlow).2 ⟨fun i u v e ↦ ?_, fun i v ↦ ?_⟩
    · fin_cases u <;> fin_cases v <;> norm_num [fin3SplitFlow]
    · fin_cases i <;> fin_cases v <;>
        simp [TauCeti.excessAt_def, Fin.sum_univ_three, hsum, s, t, d] <;> norm_num
  have hnot : ¬IsUnsplittableMultiflow s t d fin3SplitFlow := by
    intro huns
    have h0 := (huns 0).apply_eq_zero_or_eq e01
    norm_num [fin3SplitFlow] at h0
  have hY : IsUnsplittableMultiflow s t d Y := fun i ↦ by
    fin_cases i
    · exact ⟨p012, rfl⟩
    · exact ⟨p02, rfl⟩
  have hbd : ∀ ⦃x y : Fin 3⦄ (e : fin3DagHom x y),
      TauCeti.totalArcFlow Y e ≤ TauCeti.totalArcFlow fin3SplitFlow e + maxDemand d := by
    intro x y e
    have hmax : maxDemand d = 1 := by
      refine le_antisymm ?_ (le_maxDemand d 0)
      exact Finset.sup'_le Finset.univ_nonempty d fun _ _ ↦ le_rfl
    rw [hmax, TauCeti.totalArcFlow_apply, TauCeti.totalArcFlow_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    rcases e with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have he : (⟨Or.inl ⟨rfl, rfl⟩⟩ : fin3DagHom 0 1) = e01 := Subsingleton.elim _ _
      rw [he]
      have hy0 : Y 0 e01 = 1 :=
        TauCeti.walkAssignment_eq_of_mem p012.2.nodup_arrows 1 (by simp [p012])
      have hy1 : Y 1 e01 = 0 :=
        TauCeti.walkAssignment_eq_zero_of_notMem p02.1 1 (by simp [p02])
      have hx0 : fin3SplitFlow 0 e01 = 1 / 2 := by simp [fin3SplitFlow]
      have hx1 : fin3SplitFlow 1 e01 = 1 / 2 := by simp [fin3SplitFlow]
      linarith
    · have he : (⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ : fin3DagHom 1 2) = e12 := Subsingleton.elim _ _
      rw [he]
      have hy0 : Y 0 e12 = 1 :=
        TauCeti.walkAssignment_eq_of_mem p012.2.nodup_arrows 1 (by simp [p012])
      have hy1 : Y 1 e12 = 0 :=
        TauCeti.walkAssignment_eq_zero_of_notMem p02.1 1 (by simp [p02])
      have hx0 : fin3SplitFlow 0 e12 = 1 / 2 := by simp [fin3SplitFlow]
      have hx1 : fin3SplitFlow 1 e12 = 1 / 2 := by simp [fin3SplitFlow]
      linarith
    · have he : (⟨Or.inr (Or.inr ⟨rfl, rfl⟩)⟩ : fin3DagHom 0 2) = e02 := Subsingleton.elim _ _
      rw [he]
      have hy0 : Y 0 e02 = 0 :=
        TauCeti.walkAssignment_eq_zero_of_notMem p012.1 1 (by simp [p012])
      have hy1 : Y 1 e02 = 1 :=
        TauCeti.walkAssignment_eq_of_mem p02.2.nodup_arrows 1 (by simp [p02])
      have hx0 : fin3SplitFlow 0 e02 = 1 / 2 := by simp [fin3SplitFlow]
      have hx1 : fin3SplitFlow 1 e02 = 1 / 2 := by simp [fin3SplitFlow]
      linarith
  exact ⟨fin3DagHom, instFintypeFin3DagHom, s, t, d, fin3SplitFlow, Y,
    fin3DagHom_isAcyclic, fun _ ↦ zero_lt_one, hX, hnot, hY, hbd⟩

end Witnesses

end Combinatorics.Network
