/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.IrregularSubgraph.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Irregularity Strength and the Alon--Wei and Faudree--Lehel Conjectures

This module develops foundational results for irregular-subgraph and edge-weighting problems on
simple graphs (`SimpleGraph V`). Given an edge-weighting `f : Sym2 V → ℕ`, we introduce the
finiteness- and decidability-free incident weight sum
`PaperLib.SimpleGraph.weightedDegree G f v = ∑ᶠ e ∈ G.incidenceSet v, f e`, the predicate
`PaperLib.SimpleGraph.IsIrregularEdgeWeighting G s f` requiring edge weights in `Set.Icc 1 s` and
injectivity of `PaperLib.SimpleGraph.weightedDegree G f`, existence
`PaperLib.SimpleGraph.HasIrregularEdgeWeighting G s`, and the irregularity strength
`PaperLib.SimpleGraph.irregularityStrength G = sInf {s | 1 ≤ s ∧`
`PaperLib.SimpleGraph.HasIrregularEdgeWeighting G s}`. We establish monotonicity in `s`, subtype
equivalence with `G.edgeSet → ℕ`, isomorphism invariance under `G ≃g G'`, and `sInf`-guarded
attainment and order characterizations.

For every finite `d`-regular simple graph `G` with `2 ≤ d`, we prove under standard Lean axioms
via binary-power edge weights `2 ^ j` that `G` admits an irregular
`2 ^ G.edgeSet.ncard`-edge-weighting, so `PaperLib.SimpleGraph.irregularityStrength G` is attained
and satisfies `1 ≤ PaperLib.SimpleGraph.irregularityStrength G ≤ 2 ^ G.edgeSet.ncard`.

Following the canonical `Prop` pattern for open problems, we then formulate the Alon--Wei regular
irregular-subgraph conjecture (`PaperLib.SimpleGraph.AlonWeiConjectureAt`,
`PaperLib.SimpleGraph.AlonWeiConjecture`), the Alon--Wei minimum-degree conjecture
(`PaperLib.SimpleGraph.AlonWeiMinDegreeConjecture`), and the Faudree--Lehel irregularity-strength
conjecture (`PaperLib.SimpleGraph.FaudreeLehelConjecture`), together with universe-polymorphic
`Fintype` equivalences, decidability-free `Graph.ofSimpleGraph` equivalences, and minimum-degree
transfer. Finally, we prove `PaperLib.SimpleGraph.AlonWeiConjectureAt 0` and
`PaperLib.SimpleGraph.AlonWeiConjectureAt 1` unconditionally, establish sharpness of the additive
constant `2` at `d = 2` on `C_4 ⊔ C_4` (`PaperLib.SimpleGraph.twoCycleFour` on `Fin 8`, where
every subgraph has maximum multiplicity discrepancy at least `4 / 3 > 1` with equality attained),
and give sharp boundary witnesses on `K_2` (no irregular edge-weighting for any `s`) and `K_3`
(`PaperLib.SimpleGraph.irregularityStrength = 3`).

## Main declarations

* `PaperLib.SimpleGraph.weightedDegree`, `PaperLib.SimpleGraph.IsIrregularEdgeWeighting`,
  `PaperLib.SimpleGraph.HasIrregularEdgeWeighting`, `PaperLib.SimpleGraph.irregularityStrength`:
  incident edge-weight sums, irregular `s`-edge-weightings, and irregularity strength of a simple
  graph.
* `PaperLib.SimpleGraph.hasIrregularEdgeWeighting_two_pow_of_isRegularOfDegree`,
  `PaperLib.SimpleGraph.IsRegularOfDegree.one_le_irregularityStrength`,
  `PaperLib.SimpleGraph.IsRegularOfDegree.irregularityStrength_le_two_pow`,
  `PaperLib.SimpleGraph.IsRegularOfDegree.hasIrregularEdgeWeighting_irregularityStrength`:
  unconditional existence and binary-power upper bound `1 ≤ s(G) ≤ 2 ^ |E(G)|` under standard
  Lean axioms for finite `d`-regular simple graphs with `2 ≤ d`.
* `PaperLib.SimpleGraph.AlonWeiConjectureAt`, `PaperLib.SimpleGraph.AlonWeiConjecture`,
  `PaperLib.SimpleGraph.AlonWeiMinDegreeConjecture`,
  `PaperLib.SimpleGraph.FaudreeLehelConjecture`: canonical `Prop` formulations of the Alon--Wei
  and Faudree--Lehel conjectures with universe-polymorphic `Fintype` and decidability-free
  `Graph.ofSimpleGraph` equivalences.
* `PaperLib.SimpleGraph.alonWeiConjectureAt_zero`, `PaperLib.SimpleGraph.alonWeiConjectureAt_one`:
  unconditional proofs of the Alon--Wei conjecture at degrees `0` and `1`.
* `PaperLib.SimpleGraph.twoCycleFour`,
  `PaperLib.SimpleGraph.exists_four_div_three_le_abs_degreeMultiplicity_sub_of_le_twoCycleFour`,
  `PaperLib.SimpleGraph.not_exists_le_twoCycleFour_abs_degreeMultiplicity_sub_le_one`,
  `PaperLib.SimpleGraph.exists_le_twoCycleFour_abs_degreeMultiplicity_sub_le_four_div_three`:
  sharpness of the additive bound `2` on `C_4 ⊔ C_4` at `d = 2`.
* `PaperLib.SimpleGraph.not_hasIrregularEdgeWeighting_top_fin_two`,
  `PaperLib.SimpleGraph.irregularityStrength_top_fin_three`: boundary witnesses on `K_2` and `K_3`.
-/

public section

open Function Set
open scoped Finset Graph Sym2

universe u v

namespace PaperLib.SimpleGraph
open _root_.SimpleGraph

/-! ### Irregular Edge-Weightings and Irregularity Strength -/

section IrregularEdgeWeighting

variable {V : Type u} {W : Type v}

/-- The incident edge-weight sum `w_f(v) = ∑ᶠ e ∈ G.incidenceSet v, f e` assigned to vertex `v` by
an edge-weighting `f : Sym2 V → ℕ` on a simple graph `G`. -/
noncomputable def weightedDegree (G : SimpleGraph V) (f : Sym2 V → ℕ) (v : V) : ℕ :=
  ∑ᶠ e ∈ G.incidenceSet v, f e

/-- Unfolding characterization of `PaperLib.SimpleGraph.weightedDegree`. -/
theorem weightedDegree_def (G : SimpleGraph V) (f : Sym2 V → ℕ) (v : V) :
    weightedDegree G f v = ∑ᶠ e ∈ G.incidenceSet v, f e :=
  (rfl)

/-- Every vertex of the edgeless graph `⊥` has weighted degree `0` under any edge-weighting. -/
@[simp, grind =]
theorem weightedDegree_bot (f : Sym2 V → ℕ) (v : V) :
    weightedDegree (⊥ : SimpleGraph V) f v = 0 := by
  have hemp : (⊥ : SimpleGraph V).incidenceSet v = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ he ↦ by simpa using he.1
  rw [weightedDegree_def, hemp, finsum_mem_empty]

/-- Under the identically zero weighting, every vertex has weighted degree `0`. -/
@[simp, grind =]
theorem weightedDegree_zero (G : SimpleGraph V) (v : V) :
    weightedDegree G 0 v = 0 := by
  simp [weightedDegree_def]

/-- `weightedDegree G f v` depends only on the values of `f` on `G.incidenceSet v`. -/
theorem weightedDegree_congr {G : SimpleGraph V} {f₁ f₂ : Sym2 V → ℕ} {v : V}
    (h : ∀ e ∈ G.incidenceSet v, f₁ e = f₂ e) :
    weightedDegree G f₁ v = weightedDegree G f₂ v :=
  finsum_mem_congr rfl h

/-- Two weightings agreeing on `G.edgeSet` induce identical weighted degrees at every vertex. -/
theorem weightedDegree_congr_edgeSet {G : SimpleGraph V} {f₁ f₂ : Sym2 V → ℕ}
    (h : ∀ e ∈ G.edgeSet, f₁ e = f₂ e) (v : V) :
    weightedDegree G f₁ v = weightedDegree G f₂ v :=
  weightedDegree_congr fun e he ↦ h e (G.incidenceSet_subset v he)

/-- When `G.incidenceSet v` is finite (in particular under `[Fintype V] [DecidableRel G.Adj]`),
`weightedDegree G f v` equals the finite sum `∑ e ∈ G.incidenceFinset v, f e`. -/
theorem weightedDegree_eq_sum_incidenceFinset (G : SimpleGraph V) (f : Sym2 V → ℕ) (v : V)
    [Fintype (G.incidenceSet v)] :
    weightedDegree G f v = ∑ e ∈ G.incidenceFinset v, f e := by
  rw [weightedDegree_def, ← G.coe_incidenceFinset v, finsum_mem_coe_finset]

/-- An edge-weighting `f : Sym2 V → ℕ` is an irregular `s`-edge-weighting of `G` if every edge of
`G` receives a weight in `Set.Icc 1 s` and the induced vertex-sum map `weightedDegree G f` is
injective. -/
def IsIrregularEdgeWeighting (G : SimpleGraph V) (s : ℕ) (f : Sym2 V → ℕ) : Prop :=
  (∀ e ∈ G.edgeSet, f e ∈ Set.Icc 1 s) ∧ Function.Injective (weightedDegree G f)

/-- Unfolding characterization of `PaperLib.SimpleGraph.IsIrregularEdgeWeighting`. -/
theorem isIrregularEdgeWeighting_def (G : SimpleGraph V) (s : ℕ) (f : Sym2 V → ℕ) :
    IsIrregularEdgeWeighting G s f =
      ((∀ e ∈ G.edgeSet, f e ∈ Set.Icc 1 s) ∧ Function.Injective (weightedDegree G f)) :=
  (rfl)

/-- Equivalence characterization of `PaperLib.SimpleGraph.IsIrregularEdgeWeighting`. -/
@[grind =]
theorem isIrregularEdgeWeighting_iff {G : SimpleGraph V} {s : ℕ} {f : Sym2 V → ℕ} :
    IsIrregularEdgeWeighting G s f ↔
      (∀ e ∈ G.edgeSet, f e ∈ Set.Icc 1 s) ∧ Function.Injective (weightedDegree G f) :=
  Iff.rfl

/-- Every edge of `G` receives weight in `Set.Icc 1 s` under an irregular `s`-edge-weighting. -/
theorem IsIrregularEdgeWeighting.mem_Icc {G : SimpleGraph V} {s : ℕ} {f : Sym2 V → ℕ}
    (hf : IsIrregularEdgeWeighting G s f) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    f e ∈ Set.Icc 1 s :=
  hf.1 e he

/-- Under an irregular `s`-edge-weighting, the vertex-sum map `weightedDegree G f` is injective. -/
theorem IsIrregularEdgeWeighting.injective_weightedDegree {G : SimpleGraph V} {s : ℕ}
    {f : Sym2 V → ℕ} (hf : IsIrregularEdgeWeighting G s f) :
    Function.Injective (weightedDegree G f) :=
  hf.2

/-- Monotonicity of irregular `s`-edge-weightings in the weight bound `s`. -/
theorem IsIrregularEdgeWeighting.mono {G : SimpleGraph V} {s s' : ℕ} {f : Sym2 V → ℕ}
    (hf : IsIrregularEdgeWeighting G s f) (hss' : s ≤ s') :
    IsIrregularEdgeWeighting G s' f :=
  ⟨fun e he ↦ ⟨(hf.1 e he).1, (hf.1 e he).2.trans hss'⟩, hf.2⟩

/-- A simple graph `G` admits an irregular `s`-edge-weighting if there exists `f : Sym2 V → ℕ`
satisfying `IsIrregularEdgeWeighting G s f`. -/
def HasIrregularEdgeWeighting (G : SimpleGraph V) (s : ℕ) : Prop :=
  ∃ f : Sym2 V → ℕ, IsIrregularEdgeWeighting G s f

/-- Unfolding characterization of `PaperLib.SimpleGraph.HasIrregularEdgeWeighting`. -/
theorem hasIrregularEdgeWeighting_def (G : SimpleGraph V) (s : ℕ) :
    HasIrregularEdgeWeighting G s = ∃ f : Sym2 V → ℕ, IsIrregularEdgeWeighting G s f :=
  (rfl)

/-- Equivalence characterization of `PaperLib.SimpleGraph.HasIrregularEdgeWeighting`. -/
@[grind =]
theorem hasIrregularEdgeWeighting_iff {G : SimpleGraph V} {s : ℕ} :
    HasIrregularEdgeWeighting G s ↔ ∃ f : Sym2 V → ℕ, IsIrregularEdgeWeighting G s f :=
  Iff.rfl

/-- Monotonicity of `PaperLib.SimpleGraph.HasIrregularEdgeWeighting` in the weight bound `s`. -/
theorem HasIrregularEdgeWeighting.mono {G : SimpleGraph V} {s s' : ℕ}
    (h : HasIrregularEdgeWeighting G s) (hss' : s ≤ s') :
    HasIrregularEdgeWeighting G s' :=
  let ⟨f, hf⟩ := h
  ⟨f, hf.mono hss'⟩

/-- Subtype equivalence between irregular `s`-edge-weightings represented on `Sym2 V` and functions
`g : G.edgeSet → ℕ` taking values in `Set.Icc 1 s` with injective incident weight sums. -/
theorem hasIrregularEdgeWeighting_iff_edgeSet {G : SimpleGraph V} {s : ℕ} :
    HasIrregularEdgeWeighting G s ↔
      ∃ g : G.edgeSet → ℕ, (∀ e, g e ∈ Set.Icc 1 s) ∧
        Function.Injective
          (fun v ↦ ∑ᶠ e : G.incidenceSet v, g ⟨e.1, G.incidenceSet_subset v e.2⟩) := by
  constructor
  · rintro ⟨f, hfIcc, hinj⟩
    refine ⟨fun e ↦ f e.1, fun e ↦ hfIcc e.1 e.2, ?_⟩
    have hsum : (fun v ↦ ∑ᶠ e : G.incidenceSet v, f e.1) = weightedDegree G f := by
      ext v
      rw [weightedDegree_def, finsum_set_coe_eq_finsum_mem]
    rwa [hsum]
  · rintro ⟨g, hgIcc, hinj⟩
    classical
    let f : Sym2 V → ℕ := fun e ↦ if he : e ∈ G.edgeSet then g ⟨e, he⟩ else 0
    refine ⟨f, fun e he ↦ by simpa [f, he] using hgIcc ⟨e, he⟩, ?_⟩
    have hsum : weightedDegree G f =
        fun v ↦ ∑ᶠ e : G.incidenceSet v, g ⟨e.1, G.incidenceSet_subset v e.2⟩ := by
      ext v
      rw [weightedDegree_def, ← finsum_set_coe_eq_finsum_mem]
      refine finsum_congr fun e ↦ ?_
      simp [f, G.incidenceSet_subset v e.2]
    rwa [hsum]

/-- A simple-graph isomorphism `φ : G ≃g G'` maps `G.incidenceSet v` onto
`G'.incidenceSet (φ v)` via `Sym2.map φ`. -/
theorem Iso.image_incidenceSet {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G') (v : V) :
    Sym2.map φ '' G.incidenceSet v = G'.incidenceSet (φ v) := by
  ext e'
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨(_root_.SimpleGraph.Iso.map_mem_edgeSet_iff φ).mpr he.1,
      Sym2.mem_map.mpr ⟨v, he.2, rfl⟩⟩
  · intro he'
    refine ⟨Sym2.map φ.symm e', ?_, ?_⟩
    · refine ⟨(_root_.SimpleGraph.Iso.map_mem_edgeSet_iff φ.symm).mpr he'.1, ?_⟩
      simpa using (Sym2.mem_map.mpr ⟨φ v, he'.2, rfl⟩ : φ.symm (φ v) ∈ Sym2.map φ.symm e')
    · simp [Sym2.map_map]

/-- Pulling back an edge-weighting `f'` along `φ : G ≃g G'` intertwines `weightedDegree` with
`φ`. -/
theorem Iso.weightedDegree_comp_map {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    (f' : Sym2 W → ℕ) (v : V) :
    weightedDegree G (fun e ↦ f' (Sym2.map φ e)) v = weightedDegree G' f' (φ v) := by
  rw [weightedDegree_def, weightedDegree_def, ← Iso.image_incidenceSet φ v,
    finsum_mem_image (Sym2.map.injective φ.injective).injOn]

/-- Pulling back `f'` along `φ : G ≃g G'` preserves and reflects `IsIrregularEdgeWeighting`. -/
theorem Iso.isIrregularEdgeWeighting_comp_map_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') {s : ℕ} {f' : Sym2 W → ℕ} :
    IsIrregularEdgeWeighting G s (fun e ↦ f' (Sym2.map φ e)) ↔
      IsIrregularEdgeWeighting G' s f' := by
  have hdeg : weightedDegree G (fun e ↦ f' (Sym2.map φ e)) = weightedDegree G' f' ∘ φ :=
    funext (Iso.weightedDegree_comp_map φ f')
  refine ⟨fun ⟨hIcc, hinj⟩ ↦ ⟨fun e' he' ↦ ?_, ?_⟩, fun ⟨hIcc, hinj⟩ ↦ ⟨fun e he ↦ ?_, ?_⟩⟩
  · have hmem : Sym2.map φ.symm e' ∈ G.edgeSet :=
      (_root_.SimpleGraph.Iso.map_mem_edgeSet_iff φ.symm).mpr he'
    simpa [Sym2.map_map] using hIcc (Sym2.map φ.symm e') hmem
  · rw [hdeg] at hinj
    intro w₁ w₂ hw
    obtain ⟨v₁, rfl⟩ := φ.surjective w₁
    obtain ⟨v₂, rfl⟩ := φ.surjective w₂
    exact congrArg φ (hinj hw)
  · exact hIcc (Sym2.map φ e) ((_root_.SimpleGraph.Iso.map_mem_edgeSet_iff φ).mpr he)
  · rw [hdeg]
    exact hinj.comp φ.injective

/-- Simple-graph isomorphisms preserve existence of irregular `s`-edge-weightings. -/
theorem Iso.hasIrregularEdgeWeighting_iff {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    {s : ℕ} :
    HasIrregularEdgeWeighting G s ↔ HasIrregularEdgeWeighting G' s := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨fun e' ↦ f (Sym2.map φ.symm e'), ?_⟩, fun ⟨f', hf'⟩ ↦
    ⟨fun e ↦ f' (Sym2.map φ e), (Iso.isIrregularEdgeWeighting_comp_map_iff φ).mpr hf'⟩⟩
  have hf' : IsIrregularEdgeWeighting G s (fun e ↦ f (Sym2.map φ.symm (Sym2.map φ e))) := by
    simpa [Sym2.map_map] using hf
  exact (Iso.isIrregularEdgeWeighting_comp_map_iff φ
    (f' := fun e' ↦ f (Sym2.map φ.symm e'))).mp hf'

/-- The irregularity strength `s(G) = sInf {s : ℕ | 1 ≤ s ∧ HasIrregularEdgeWeighting G s}` of a
simple graph `G` (taking the `ℕ` infimum value `0` when no positive irregular edge-weighting
exists). -/
noncomputable def irregularityStrength (G : SimpleGraph V) : ℕ :=
  sInf {s : ℕ | 1 ≤ s ∧ HasIrregularEdgeWeighting G s}

/-- Unfolding characterization of `PaperLib.SimpleGraph.irregularityStrength`. -/
theorem irregularityStrength_def (G : SimpleGraph V) :
    irregularityStrength G = sInf {s : ℕ | 1 ≤ s ∧ HasIrregularEdgeWeighting G s} :=
  (rfl)

/-- Simple-graph isomorphisms preserve `irregularityStrength`. -/
theorem Iso.irregularityStrength_eq {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G') :
    irregularityStrength G = irregularityStrength G' := by
  rw [irregularityStrength_def, irregularityStrength_def]
  simp only [Iso.hasIrregularEdgeWeighting_iff φ]

/-- Every positive integer `s ≥ 1` admitting an irregular `s`-edge-weighting bounds
`irregularityStrength G` from above. -/
theorem irregularityStrength_le {G : SimpleGraph V} {s : ℕ} (hs : 1 ≤ s)
    (h : HasIrregularEdgeWeighting G s) :
    irregularityStrength G ≤ s :=
  Nat.sInf_le ⟨hs, h⟩

/-- Whenever `G` admits an irregular `s`-edge-weighting for some `s ≥ 1`,
`1 ≤ irregularityStrength G`. -/
theorem one_le_irregularityStrength {G : SimpleGraph V}
    (h : ∃ s, 1 ≤ s ∧ HasIrregularEdgeWeighting G s) :
    1 ≤ irregularityStrength G :=
  (Nat.sInf_mem (s := {s : ℕ | 1 ≤ s ∧ HasIrregularEdgeWeighting G s}) h).1

/-- Whenever `G` admits an irregular `s`-edge-weighting for some `s ≥ 1`,
`0 < irregularityStrength G`. -/
theorem irregularityStrength_pos {G : SimpleGraph V}
    (h : ∃ s, 1 ≤ s ∧ HasIrregularEdgeWeighting G s) :
    0 < irregularityStrength G :=
  Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp (one_le_irregularityStrength h))

/-- Attainment of irregularity strength: whenever `G` admits an irregular `s`-edge-weighting for
some `s ≥ 1`, `G` admits an irregular `(irregularityStrength G)`-edge-weighting. -/
theorem hasIrregularEdgeWeighting_irregularityStrength {G : SimpleGraph V}
    (h : ∃ s, 1 ≤ s ∧ HasIrregularEdgeWeighting G s) :
    HasIrregularEdgeWeighting G (irregularityStrength G) :=
  (Nat.sInf_mem (s := {s : ℕ | 1 ≤ s ∧ HasIrregularEdgeWeighting G s}) h).2

/-- Guarded order characterization of `irregularityStrength G`: when `G` admits at least one
positive irregular edge-weighting, `irregularityStrength G ≤ s` holds iff `1 ≤ s` and
`HasIrregularEdgeWeighting G s`. -/
theorem irregularityStrength_le_iff {G : SimpleGraph V}
    (h : ∃ s, 1 ≤ s ∧ HasIrregularEdgeWeighting G s) {s : ℕ} :
    irregularityStrength G ≤ s ↔ 1 ≤ s ∧ HasIrregularEdgeWeighting G s :=
  ⟨fun hle ↦ ⟨(one_le_irregularityStrength h).trans hle,
    (hasIrregularEdgeWeighting_irregularityStrength h).mono hle⟩,
    fun ⟨hs1, hs⟩ ↦ irregularityStrength_le hs1 hs⟩

/-- `irregularityStrength G = 0` holds if and only if `G` admits no irregular `s`-edge-weighting
for any `s ≥ 1`. -/
theorem irregularityStrength_eq_zero_iff {G : SimpleGraph V} :
    irregularityStrength G = 0 ↔ ¬ ∃ s, 1 ≤ s ∧ HasIrregularEdgeWeighting G s := by
  refine ⟨fun h0 hex ↦ ?_, fun hne ↦ ?_⟩
  · have h1 := one_le_irregularityStrength hex
    omega
  · have hemp : {s : ℕ | 1 ≤ s ∧ HasIrregularEdgeWeighting G s} = ∅ :=
      Set.eq_empty_of_forall_notMem fun s hs ↦ hne ⟨s, hs⟩
    rw [irregularityStrength_def, hemp, Nat.sInf_empty]

end IrregularEdgeWeighting

/-! ### Binary-Power Existence and Upper Bound on Regular Simple Graphs -/

section BinaryPowerBound

private lemma sum_range_two_pow_lt (k : ℕ) : ∑ i ∈ Finset.range k, 2 ^ i < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma lt_sum_two_pow_of_mem_sdiff {m : ℕ} {A B : Finset (Fin m)} {r : Fin m}
    (hrA : r ∈ A) (hrB : r ∉ B) (hgt : ∀ i : Fin m, r < i → (i ∈ A ↔ i ∈ B)) :
    ∑ i ∈ B, 2 ^ (i : ℕ) < ∑ i ∈ A, 2 ^ (i : ℕ) := by
  have hBsplit : B = B.filter (· < r) ∪ B.filter (r < ·) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hi ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases lt_trichotomy i r with hir | rfl | hri
    · exact .inl ⟨hi, hir⟩
    · exact absurd hi hrB
    · exact .inr ⟨hi, hri⟩
  have hBdisj : Disjoint (B.filter (· < r)) (B.filter (r < ·)) :=
    Finset.disjoint_left.mpr fun i hi1 hi2 ↦
      lt_asymm (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2
  have hBsum : ∑ i ∈ B, 2 ^ (i : ℕ) =
      (∑ i ∈ B.filter (· < r), 2 ^ (i : ℕ)) + ∑ i ∈ B.filter (r < ·), 2 ^ (i : ℕ) := by
    conv_lhs => rw [hBsplit]
    exact Finset.sum_union hBdisj
  have hBlt : ∑ i ∈ B.filter (· < r), 2 ^ (i : ℕ) < 2 ^ (r : ℕ) := by
    have hsub : (B.filter (· < r)).map ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.range (r : ℕ) := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    have hmap : ∑ j ∈ (B.filter (· < r)).map ⟨Fin.val, Fin.val_injective⟩, 2 ^ j =
        ∑ i ∈ B.filter (· < r), 2 ^ (i : ℕ) := by
      rw [Finset.sum_map]
      rfl
    exact (hmap ▸ Finset.sum_le_sum_of_subset hsub).trans_lt (sum_range_two_pow_lt (r : ℕ))
  have hAgt_eq : A.filter (r < ·) = B.filter (r < ·) := by
    ext i
    simp only [Finset.mem_filter]
    exact and_congr_left fun hri ↦ hgt i hri
  have hAsub : insert r (A.filter (r < ·)) ⊆ A :=
    Finset.insert_subset hrA (Finset.filter_subset _ A)
  have hr_notMem : r ∉ A.filter (r < ·) := by simp
  have hAle : 2 ^ (r : ℕ) + ∑ i ∈ B.filter (r < ·), 2 ^ (i : ℕ) ≤ ∑ i ∈ A, 2 ^ (i : ℕ) := by
    rw [← hAgt_eq, ← Finset.sum_insert (f := fun i : Fin m ↦ 2 ^ (i : ℕ)) hr_notMem]
    exact Finset.sum_le_sum_of_subset hAsub
  omega

private lemma injective_sum_two_pow (m : ℕ) :
    Function.Injective (fun S : Finset (Fin m) ↦ ∑ i ∈ S, 2 ^ (i : ℕ)) := by
  intro S T hsum
  by_contra hST
  have hDne : ((S \ T) ∪ (T \ S)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hST
    have h1 : S \ T = ∅ := Finset.union_eq_empty.mp hemp |>.1
    have h2 : T \ S = ∅ := Finset.union_eq_empty.mp hemp |>.2
    exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h1)
      (Finset.sdiff_eq_empty_iff_subset.mp h2)
  let r : Fin m := ((S \ T) ∪ (T \ S)).max' hDne
  have hr : r ∈ (S \ T) ∪ (T \ S) := Finset.max'_mem _ hDne
  have hgt : ∀ i : Fin m, r < i → (i ∈ S ↔ i ∈ T) := by
    intro i hri
    have hnot : i ∉ (S \ T) ∪ (T \ S) := fun hi ↦
      (Finset.le_max' _ i hi).not_gt hri
    simp only [Finset.mem_union, Finset.mem_sdiff] at hnot
    tauto
  rcases Finset.mem_union.mp hr with hrST | hrTS
  · obtain ⟨hrS, hrT⟩ := Finset.mem_sdiff.mp hrST
    exact (lt_sum_two_pow_of_mem_sdiff hrS hrT hgt).ne hsum.symm
  · obtain ⟨hrT, hrS⟩ := Finset.mem_sdiff.mp hrTS
    exact (lt_sum_two_pow_of_mem_sdiff hrT hrS fun i hi ↦ (hgt i hi).symm).ne hsum

private lemma injective_incidenceSet_of_ofSimpleGraph_isRegularOfDegree {V : Type u}
    {G : SimpleGraph V} {d : ℕ} (hreg : (Graph.ofSimpleGraph G).IsRegularOfDegree d) (hd : 2 ≤ d) :
    Function.Injective G.incidenceSet := by
  intro u v hinc
  by_contra huv
  have hsub : G.incidenceSet u ⊆ {s(u, v)} := by
    intro e heu
    have hev : e ∈ G.incidenceSet v := hinc ▸ heu
    exact Set.mem_singleton_iff.mpr ((Sym2.mem_and_mem_iff huv).mp ⟨heu.2, hev.2⟩)
  have hle : (G.incidenceSet u).ncard ≤ 1 := by
    calc
      (G.incidenceSet u).ncard ≤ ({s(u, v)} : Set (Sym2 V)).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_singleton _)
      _ = 1 := Set.ncard_singleton _
  have hdu : (G.incidenceSet u).ncard = d := by
    have hcount := hreg.incidenceCount_eq (x := u) (by simp)
    rwa [Graph.incidenceCount_def, Graph.incidenceSet_ofSimpleGraph] at hcount
  omega

/-- **Existence of Binary-Power Irregular Edge-Weighting (`Graph.ofSimpleGraph` form)**: every
finite simple graph `G` with `(Graph.ofSimpleGraph G).IsRegularOfDegree d` and `2 ≤ d` admits an
irregular `2 ^ G.edgeSet.ncard`-edge-weighting (without decidability hypotheses). -/
theorem hasIrregularEdgeWeighting_two_pow_of_ofSimpleGraph_isRegularOfDegree {V : Type u}
    [Finite V] {G : SimpleGraph V} {d : ℕ}
    (hreg : (Graph.ofSimpleGraph G).IsRegularOfDegree d) (hd : 2 ≤ d) :
    HasIrregularEdgeWeighting G (2 ^ G.edgeSet.ncard) := by
  classical
  cases nonempty_fintype V
  let m := G.edgeSet.ncard
  have hm_card : Fintype.card G.edgeSet = m := Set.fintypeCard_eq_ncard G.edgeSet
  let φ : G.edgeSet ≃ Fin m := Fintype.equivFinOfCardEq hm_card
  let f : Sym2 V → ℕ := fun e ↦ if he : e ∈ G.edgeSet then 2 ^ (φ ⟨e, he⟩ : ℕ) else 0
  refine ⟨f, fun e he ↦ ?_, ?_⟩
  · simp only [f, he, ↓reduceDIte, Set.mem_Icc]
    exact ⟨Nat.one_le_two_pow, Nat.pow_le_pow_right (by decide) (φ ⟨e, he⟩).isLt.le⟩
  · let J : V → Finset (Fin m) := fun v ↦
      Finset.univ.filter fun j : Fin m ↦ (φ.symm j : Sym2 V) ∈ G.incidenceSet v
    have hdeg : ∀ v : V, weightedDegree G f v = ∑ j ∈ J v, 2 ^ (j : ℕ) := by
      intro v
      rw [weightedDegree_def, ← finsum_mem_coe_finset]
      symm
      refine finsum_mem_eq_of_bijOn (fun j : Fin m ↦ (φ.symm j : Sym2 V))
        ⟨fun j hj ↦ ?_, (Subtype.val_injective.comp φ.symm.injective).injOn, fun e he ↦ ?_⟩
        fun j _ ↦ ?_
      · exact (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
      · refine ⟨φ ⟨e, G.incidenceSet_subset v he⟩, ?_, by simp⟩
        simp [J, he]
      · simp [f, (φ.symm j).2]
    intro u v huv
    rw [hdeg u, hdeg v] at huv
    have hJ : J u = J v := injective_sum_two_pow m huv
    apply injective_incidenceSet_of_ofSimpleGraph_isRegularOfDegree hreg hd
    ext e
    constructor <;> intro he
    · have hj : φ ⟨e, G.incidenceSet_subset u he⟩ ∈ J u := by simp [J, he]
      rw [hJ] at hj
      simpa [J] using hj
    · have hj : φ ⟨e, G.incidenceSet_subset v he⟩ ∈ J v := by simp [J, he]
      rw [← hJ] at hj
      simpa [J] using hj

/-- On any finite simple graph `G` with `(Graph.ofSimpleGraph G).IsRegularOfDegree d` and `2 ≤ d`,
`1 ≤ irregularityStrength G`. -/
theorem one_le_irregularityStrength_of_ofSimpleGraph_isRegularOfDegree {V : Type u} [Finite V]
    {G : SimpleGraph V} {d : ℕ} (hreg : (Graph.ofSimpleGraph G).IsRegularOfDegree d)
    (hd : 2 ≤ d) :
    1 ≤ irregularityStrength G :=
  one_le_irregularityStrength ⟨2 ^ G.edgeSet.ncard, Nat.one_le_two_pow,
    hasIrregularEdgeWeighting_two_pow_of_ofSimpleGraph_isRegularOfDegree hreg hd⟩

/-- **Binary-Power Upper Bound (`Graph.ofSimpleGraph` form)**: on any finite simple graph `G` with
`(Graph.ofSimpleGraph G).IsRegularOfDegree d` and `2 ≤ d`,
`irregularityStrength G ≤ 2 ^ G.edgeSet.ncard`. -/
theorem irregularityStrength_le_two_pow_of_ofSimpleGraph_isRegularOfDegree {V : Type u} [Finite V]
    {G : SimpleGraph V} {d : ℕ} (hreg : (Graph.ofSimpleGraph G).IsRegularOfDegree d)
    (hd : 2 ≤ d) :
    irregularityStrength G ≤ 2 ^ G.edgeSet.ncard :=
  irregularityStrength_le Nat.one_le_two_pow
    (hasIrregularEdgeWeighting_two_pow_of_ofSimpleGraph_isRegularOfDegree hreg hd)

/-- On any finite simple graph `G` with `(Graph.ofSimpleGraph G).IsRegularOfDegree d` and `2 ≤ d`,
`G` admits an irregular `(irregularityStrength G)`-edge-weighting. -/
theorem hasIrregularEdgeWeighting_irregularityStrength_of_ofSimpleGraph_isRegularOfDegree
    {V : Type u} [Finite V] {G : SimpleGraph V} {d : ℕ}
    (hreg : (Graph.ofSimpleGraph G).IsRegularOfDegree d) (hd : 2 ≤ d) :
    HasIrregularEdgeWeighting G (irregularityStrength G) :=
  hasIrregularEdgeWeighting_irregularityStrength ⟨2 ^ G.edgeSet.ncard, Nat.one_le_two_pow,
    hasIrregularEdgeWeighting_two_pow_of_ofSimpleGraph_isRegularOfDegree hreg hd⟩

/-- **Existence of Binary-Power Irregular Edge-Weighting**: every finite `d`-regular simple graph
`G` with `2 ≤ d` admits an irregular `2 ^ G.edgeSet.ncard`-edge-weighting. -/
theorem hasIrregularEdgeWeighting_two_pow_of_isRegularOfDegree {V : Type u} [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) :
    HasIrregularEdgeWeighting G (2 ^ G.edgeSet.ncard) :=
  hasIrregularEdgeWeighting_two_pow_of_ofSimpleGraph_isRegularOfDegree
    (Graph.isRegularOfDegree_ofSimpleGraph_iff.mpr hreg) hd

/-- On a finite `d`-regular simple graph `G` with `2 ≤ d`, `1 ≤ irregularityStrength G`. -/
theorem IsRegularOfDegree.one_le_irregularityStrength {V : Type u} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) :
    1 ≤ irregularityStrength G :=
  one_le_irregularityStrength_of_ofSimpleGraph_isRegularOfDegree
    (Graph.isRegularOfDegree_ofSimpleGraph_iff.mpr hreg) hd

/-- **Binary-Power Upper Bound on Irregularity Strength**: on a finite `d`-regular simple graph `G`
with `2 ≤ d`, `irregularityStrength G ≤ 2 ^ G.edgeSet.ncard`. -/
theorem IsRegularOfDegree.irregularityStrength_le_two_pow {V : Type u} [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) :
    irregularityStrength G ≤ 2 ^ G.edgeSet.ncard :=
  irregularityStrength_le_two_pow_of_ofSimpleGraph_isRegularOfDegree
    (Graph.isRegularOfDegree_ofSimpleGraph_iff.mpr hreg) hd

/-- `Finset` form of the binary-power upper bound: on a finite `d`-regular simple graph `G` with
`2 ≤ d`, `irregularityStrength G ≤ 2 ^ #G.edgeFinset`. -/
theorem IsRegularOfDegree.irregularityStrength_le_two_pow_card_edgeFinset {V : Type u} [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] [Fintype G.edgeSet] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) :
    irregularityStrength G ≤ 2 ^ #G.edgeFinset := by
  have hcard : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  exact hcard ▸ IsRegularOfDegree.irregularityStrength_le_two_pow hreg hd

/-- On a finite `d`-regular simple graph `G` with `2 ≤ d`, `irregularityStrength G` is attained by
an irregular edge-weighting. -/
theorem IsRegularOfDegree.hasIrregularEdgeWeighting_irregularityStrength {V : Type u} [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) :
    HasIrregularEdgeWeighting G (irregularityStrength G) :=
  hasIrregularEdgeWeighting_irregularityStrength_of_ofSimpleGraph_isRegularOfDegree
    (Graph.isRegularOfDegree_ofSimpleGraph_iff.mpr hreg) hd

end BinaryPowerBound

/-! ### The Alon--Wei and Faudree--Lehel Open Conjectures -/

section OpenConjectures

/-- **Alon--Wei Regular Irregular-Subgraph Property at Degree `d`**: for every `n : ℕ` and every
`d`-regular simple graph `G` on `Fin n`, there exists a spanning subgraph `H ≤ G` whose degree
multiplicities satisfy `|(degreeMultiplicity H k : ℝ) - n / (d + 1)| ≤ 2` for all `k ≤ d`. -/
def AlonWeiConjectureAt (d : ℕ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsRegularOfDegree d →
      ∃ H : SimpleGraph (Fin n), H ≤ G ∧
        ∀ k ≤ d, |(degreeMultiplicity H k : ℝ) - (n : ℝ) / (d + 1 : ℝ)| ≤ 2

/-- Unfolding characterization of `PaperLib.SimpleGraph.AlonWeiConjectureAt`. -/
theorem alonWeiConjectureAt_def (d : ℕ) :
    AlonWeiConjectureAt d =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsRegularOfDegree d →
          ∃ H : SimpleGraph (Fin n), H ≤ G ∧
            ∀ k ≤ d, |(degreeMultiplicity H k : ℝ) - (n : ℝ) / (d + 1 : ℝ)| ≤ 2 :=
  (rfl)

/-- **Alon--Wei Conjecture**: the open assertion that `PaperLib.SimpleGraph.AlonWeiConjectureAt d`
holds for every regularity `d : ℕ`. -/
def AlonWeiConjecture : Prop :=
  ∀ d : ℕ, AlonWeiConjectureAt d

/-- Unfolding characterization of `PaperLib.SimpleGraph.AlonWeiConjecture`. -/
theorem alonWeiConjecture_def :
    AlonWeiConjecture = ∀ d : ℕ, AlonWeiConjectureAt d :=
  (rfl)

/-- **Alon--Wei Minimum-Degree Conjecture**: the open assertion that every simple graph `G` on
`Fin n` admits a spanning subgraph `H ≤ G` satisfying
`(degreeMultiplicity H k : ℝ) ≤ n / (G.minDegree + 1) + 2` for all `k : ℕ`. -/
def AlonWeiMinDegreeConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧
      ∀ k : ℕ, (degreeMultiplicity H k : ℝ) ≤ (n : ℝ) / (G.minDegree + 1 : ℝ) + 2

/-- Unfolding characterization of `PaperLib.SimpleGraph.AlonWeiMinDegreeConjecture`. -/
theorem alonWeiMinDegreeConjecture_def :
    AlonWeiMinDegreeConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        ∃ H : SimpleGraph (Fin n), H ≤ G ∧
          ∀ k : ℕ, (degreeMultiplicity H k : ℝ) ≤ (n : ℝ) / (G.minDegree + 1 : ℝ) + 2 :=
  (rfl)

/-- **Faudree--Lehel Irregularity-Strength Conjecture**: the open assertion that there exists a
real constant `c > 0` such that `(irregularityStrength G : ℝ) ≤ n / d + c` for all integers
`2 ≤ d < n` and every `d`-regular simple graph `G` on `Fin n`. -/
def FaudreeLehelConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n d : ℕ), 2 ≤ d → d < n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsRegularOfDegree d → (irregularityStrength G : ℝ) ≤ (n : ℝ) / (d : ℝ) + c

/-- Unfolding characterization of `PaperLib.SimpleGraph.FaudreeLehelConjecture`. -/
theorem faudreeLehelConjecture_def :
    FaudreeLehelConjecture =
      ∃ c : ℝ, 0 < c ∧ ∀ (n d : ℕ), 2 ≤ d → d < n →
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          G.IsRegularOfDegree d → (irregularityStrength G : ℝ) ≤ (n : ℝ) / (d : ℝ) + c :=
  (rfl)

private lemma iso_minDegree_eq {V₁ : Type*} {V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (φ : G₁ ≃g G₂) :
    G₁.minDegree = G₂.minDegree := by
  rcases isEmpty_or_nonempty V₁ with hE | hNE
  · rw [@minDegree_of_subsingleton V₁ G₁ _ _ inferInstance,
      @minDegree_of_subsingleton V₂ G₂ _ _ φ.toEquiv.symm.injective.subsingleton]
  · refine le_antisymm ?_ ?_
    · refine @le_minDegree_of_forall_le_degree V₂ G₂ _ _ (hNE.map φ) _ fun v₂ ↦ ?_
      rw [← φ.symm.degree_eq v₂]
      exact G₁.minDegree_le_degree _
    · refine @le_minDegree_of_forall_le_degree V₁ G₁ _ _ hNE _ fun v₁ ↦ ?_
      rw [← φ.degree_eq v₁]
      exact G₂.minDegree_le_degree _

private lemma exists_le_transport {V₁ : Type*} {V₂ : Type*} (e : V₁ ≃ V₂) (G₂ : SimpleGraph V₂)
    (P : (ℕ → ℕ) → Prop) (h : ∃ H₁ ≤ G₂.comap e, P (degreeMultiplicity H₁)) :
    ∃ H₂ ≤ G₂, P (degreeMultiplicity H₂) := by
  obtain ⟨H₁, hle₁, hP⟩ := h
  let H₂ : SimpleGraph V₂ := H₁.comap e.symm
  have hle₂ : H₂ ≤ G₂ := fun x y hxy ↦ by
    simpa [H₂] using @hle₁ (e.symm x) (e.symm y) hxy
  let isoH : H₁ ≃g H₂ :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp [H₂] }
  have hmult : degreeMultiplicity H₂ = degreeMultiplicity H₁ :=
    funext (Iso.degreeMultiplicity_eq isoH)
  exact ⟨H₂, hle₂, hmult ▸ hP⟩

/-- Universe-polymorphic equivalence between `PaperLib.SimpleGraph.AlonWeiConjectureAt d`
formulated on `Fin n` and formulated over arbitrary finite vertex types `V : Type u`. -/
theorem alonWeiConjectureAt_iff_fintype {d : ℕ} :
    AlonWeiConjectureAt d ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsRegularOfDegree d →
          ∃ H : SimpleGraph V, H ≤ G ∧
            ∀ k ≤ d, |(degreeMultiplicity H k : ℝ) - (Fintype.card V : ℝ) / (d + 1 : ℝ)| ≤ 2 := by
  constructor
  · intro h V _ G _ hreg
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let instDec : DecidableRel (G.comap e).Adj :=
      fun i j ↦ inferInstanceAs (Decidable (G.Adj (e i) (e j)))
    let iso : G.comap e ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
    have hreg' : (G.comap e).IsRegularOfDegree d := fun i ↦ by
      rw [← iso.degree_eq i]
      exact hreg (iso i)
    exact exists_le_transport e G
      (fun m ↦ ∀ k ≤ d, |(m k : ℝ) - (Fintype.card V : ℝ) / (d + 1 : ℝ)| ≤ 2)
      (@h (Fintype.card V) (G.comap e) instDec hreg')
  · intro h n G _ hreg
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let instDec : DecidableRel (G.comap e).Adj :=
      fun i j ↦ inferInstanceAs (Decidable (G.Adj (e i) (e j)))
    let iso : G.comap e ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
    have hreg' : (G.comap e).IsRegularOfDegree d := fun i ↦ by
      rw [← iso.degree_eq i]
      exact hreg (iso i)
    have hex := @h (ULift.{u} (Fin n)) inferInstance (G.comap e) instDec hreg'
    rw [Fintype.card_ulift, Fintype.card_fin] at hex
    exact exists_le_transport e G
      (fun m ↦ ∀ k ≤ d, |(m k : ℝ) - (n : ℝ) / (d + 1 : ℝ)| ≤ 2) hex

/-- Universe-polymorphic equivalence for the global `PaperLib.SimpleGraph.AlonWeiConjecture` over
arbitrary finite vertex types `V : Type u`. -/
theorem alonWeiConjecture_iff_fintype :
    AlonWeiConjecture ↔
      ∀ (d : ℕ) (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsRegularOfDegree d →
          ∃ H : SimpleGraph V, H ≤ G ∧
            ∀ k ≤ d, |(degreeMultiplicity H k : ℝ) - (Fintype.card V : ℝ) / (d + 1 : ℝ)| ≤ 2 :=
  forall_congr' fun _ ↦ alonWeiConjectureAt_iff_fintype.{u}

/-- Universe-polymorphic equivalence between `PaperLib.SimpleGraph.AlonWeiMinDegreeConjecture` on
`Fin n` and over arbitrary finite vertex types `V : Type u`. -/
theorem alonWeiMinDegreeConjecture_iff_fintype :
    AlonWeiMinDegreeConjecture ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        ∃ H : SimpleGraph V, H ≤ G ∧
          ∀ k : ℕ,
            (degreeMultiplicity H k : ℝ) ≤ (Fintype.card V : ℝ) / (G.minDegree + 1 : ℝ) + 2 := by
  constructor
  · intro h V _ G _
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let instDec : DecidableRel (G.comap e).Adj :=
      fun i j ↦ inferInstanceAs (Decidable (G.Adj (e i) (e j)))
    let iso : G.comap e ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
    have hex := @h (Fintype.card V) (G.comap e) instDec
    have hmin : @minDegree _ (G.comap e) _ instDec = G.minDegree :=
      @iso_minDegree_eq _ _ _ _ (G.comap e) G instDec _ iso
    rw [hmin] at hex
    exact exists_le_transport e G
      (fun m ↦ ∀ k : ℕ, (m k : ℝ) ≤ (Fintype.card V : ℝ) / (G.minDegree + 1 : ℝ) + 2) hex
  · intro h n G _
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let instDec : DecidableRel (G.comap e).Adj :=
      fun i j ↦ inferInstanceAs (Decidable (G.Adj (e i) (e j)))
    let iso : G.comap e ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
    have hex := @h (ULift.{u} (Fin n)) inferInstance (G.comap e) instDec
    have hmin : @minDegree _ (G.comap e) _ instDec = G.minDegree :=
      @iso_minDegree_eq _ _ _ _ (G.comap e) G instDec _ iso
    rw [Fintype.card_ulift, Fintype.card_fin, hmin] at hex
    exact exists_le_transport e G
      (fun m ↦ ∀ k : ℕ, (m k : ℝ) ≤ (n : ℝ) / (G.minDegree + 1 : ℝ) + 2) hex

/-- Universe-polymorphic equivalence between `PaperLib.SimpleGraph.FaudreeLehelConjecture` on
`Fin n` and over arbitrary finite vertex types `V : Type u`. -/
theorem faudreeLehelConjecture_iff_fintype :
    FaudreeLehelConjecture ↔
      ∃ c : ℝ, 0 < c ∧ ∀ (V : Type u) [Fintype V] (d : ℕ),
        2 ≤ d → d < Fintype.card V →
          ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
            G.IsRegularOfDegree d →
              (irregularityStrength G : ℝ) ≤ (Fintype.card V : ℝ) / (d : ℝ) + c := by
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ⟨fun h V _ d hd hdn G _ hreg ↦ ?_,
    fun h n d hd hdn G _ hreg ↦ ?_⟩
  · let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let instDec : DecidableRel (G.comap e).Adj :=
      fun i j ↦ inferInstanceAs (Decidable (G.Adj (e i) (e j)))
    let iso : G.comap e ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
    have hreg' : (G.comap e).IsRegularOfDegree d := fun i ↦ by
      rw [← iso.degree_eq i]
      exact hreg (iso i)
    rw [← Iso.irregularityStrength_eq iso]
    exact @h (Fintype.card V) d hd hdn (G.comap e) instDec hreg'
  · let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let instDec : DecidableRel (G.comap e).Adj :=
      fun i j ↦ inferInstanceAs (Decidable (G.Adj (e i) (e j)))
    let iso : G.comap e ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
    have hreg' : (G.comap e).IsRegularOfDegree d := fun i ↦ by
      rw [← iso.degree_eq i]
      exact hreg (iso i)
    have hdn' : d < Fintype.card (ULift.{u} (Fin n)) := by
      simpa [Fintype.card_ulift, Fintype.card_fin] using hdn
    have hle := @h (ULift.{u} (Fin n)) inferInstance d hd hdn' (G.comap e) instDec hreg'
    rwa [Iso.irregularityStrength_eq iso, Fintype.card_ulift, Fintype.card_fin] at hle

/-- Conditional minimum-degree bound: assuming `PaperLib.SimpleGraph.AlonWeiMinDegreeConjecture`,
every finite simple graph `G` whose vertex degrees are all at least `δ` admits `H ≤ G` with
`(degreeMultiplicity H k : ℝ) ≤ Fintype.card V / (δ + 1) + 2` for all `k : ℕ`. -/
theorem AlonWeiMinDegreeConjecture.exists_le_of_forall_le_degree
    (hconj : AlonWeiMinDegreeConjecture) {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {δ : ℕ} (hdeg : ∀ v : V, δ ≤ G.degree v) :
    ∃ H : SimpleGraph V, H ≤ G ∧
      ∀ k : ℕ, (degreeMultiplicity H k : ℝ) ≤ (Fintype.card V : ℝ) / (δ + 1 : ℝ) + 2 := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · refine ⟨G, le_rfl, fun k ↦ ?_⟩
    have h0 : degreeMultiplicity G k = 0 :=
      Nat.eq_zero_of_le_zero ((degreeMultiplicity_le_card G k).trans_eq Fintype.card_eq_zero)
    rw [h0, Fintype.card_eq_zero]
    norm_num
  · obtain ⟨H, hle, hH⟩ := alonWeiMinDegreeConjecture_iff_fintype.{u}.mp hconj V G
    have hδ : δ ≤ G.minDegree := G.le_minDegree_of_forall_le_degree δ hdeg
    refine ⟨H, hle, fun k ↦ (hH k).trans ?_⟩
    have hpos : (0 : ℝ) < (δ + 1 : ℝ) := by positivity
    have hle_denom : (δ + 1 : ℝ) ≤ (G.minDegree + 1 : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hδ 1
    have hdiv : (Fintype.card V : ℝ) / (G.minDegree + 1 : ℝ) ≤
        (Fintype.card V : ℝ) / (δ + 1 : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hle_denom
    linarith

/-- Decidability-free multigraph equivalence for `PaperLib.SimpleGraph.AlonWeiConjectureAt d` via
`Graph.ofSimpleGraph`. -/
theorem alonWeiConjectureAt_iff_ofSimpleGraph {d : ℕ} :
    AlonWeiConjectureAt d ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        (Graph.ofSimpleGraph G).IsRegularOfDegree d →
          ∃ H : Graph V (Sym2 V), H ≤s Graph.ofSimpleGraph G ∧
            ∀ k ≤ d,
              |(PaperLib.Graph.degreeMultiplicity H k : ℝ) -
                (Fintype.card V : ℝ) / (d + 1 : ℝ)| ≤ 2 := by
  rw [alonWeiConjectureAt_iff_fintype.{u}]
  constructor
  · intro h V _ G hreg
    classical
    have hreg' : G.IsRegularOfDegree d := Graph.isRegularOfDegree_ofSimpleGraph_iff.mp hreg
    obtain ⟨H, hle, hH⟩ := h V G hreg'
    exact exists_le_and_ofSimpleGraph_iff.mp
      ⟨H, hle, fun k hk ↦ by simpa only [degreeMultiplicity_ofSimpleGraph] using hH k hk⟩
  · intro h V _ G _ hreg
    have hreg' : (Graph.ofSimpleGraph G).IsRegularOfDegree d :=
      Graph.isRegularOfDegree_ofSimpleGraph_iff.mpr hreg
    obtain ⟨H, hle, hH⟩ := exists_le_and_ofSimpleGraph_iff.mpr (h V G hreg')
    exact ⟨H, hle, fun k hk ↦ by simpa only [degreeMultiplicity_ofSimpleGraph] using hH k hk⟩

/-- Decidability-free multigraph equivalence for `PaperLib.SimpleGraph.AlonWeiConjecture` via
`Graph.ofSimpleGraph`. -/
theorem alonWeiConjecture_iff_ofSimpleGraph :
    AlonWeiConjecture ↔
      ∀ (d : ℕ) (V : Type u) [Fintype V] (G : SimpleGraph V),
        (Graph.ofSimpleGraph G).IsRegularOfDegree d →
          ∃ H : Graph V (Sym2 V), H ≤s Graph.ofSimpleGraph G ∧
            ∀ k ≤ d,
              |(PaperLib.Graph.degreeMultiplicity H k : ℝ) -
                (Fintype.card V : ℝ) / (d + 1 : ℝ)| ≤ 2 :=
  forall_congr' fun _ ↦ alonWeiConjectureAt_iff_ofSimpleGraph.{u}

/-- Decidability-free multigraph equivalence for `PaperLib.SimpleGraph.AlonWeiMinDegreeConjecture`
via `Graph.ofSimpleGraph`, matching the `∀ v, δ ≤ deg_G(v)` formulation in the literature. -/
theorem alonWeiMinDegreeConjecture_iff_ofSimpleGraph :
    AlonWeiMinDegreeConjecture ↔
      ∀ (V : Type u) [Fintype V] (δ : ℕ) (G : SimpleGraph V),
        (∀ v : V, δ ≤ (Graph.ofSimpleGraph G).degree v) →
          ∃ H : Graph V (Sym2 V), H ≤s Graph.ofSimpleGraph G ∧
            ∀ k : ℕ,
              (PaperLib.Graph.degreeMultiplicity H k : ℝ) ≤
                (Fintype.card V : ℝ) / (δ + 1 : ℝ) + 2 := by
  constructor
  · intro hconj V _ δ G hdeg
    classical
    have hdeg' : ∀ v : V, δ ≤ G.degree v := fun v ↦ by
      rw [← Graph.degree_ofSimpleGraph G v]
      exact hdeg v
    obtain ⟨H, hle, hH⟩ := AlonWeiMinDegreeConjecture.exists_le_of_forall_le_degree hconj hdeg'
    exact exists_le_and_ofSimpleGraph_iff.mp
      ⟨H, hle, fun k ↦ by simpa only [degreeMultiplicity_ofSimpleGraph] using hH k⟩
  · intro h
    rw [alonWeiMinDegreeConjecture_iff_fintype.{u}]
    intro V _ G _
    have hdeg : ∀ v : V, G.minDegree ≤ (Graph.ofSimpleGraph G).degree v := fun v ↦ by
      rw [Graph.degree_ofSimpleGraph G v]
      exact G.minDegree_le_degree v
    obtain ⟨H, hle, hH⟩ := exists_le_and_ofSimpleGraph_iff.mpr (h V G.minDegree G hdeg)
    exact ⟨H, hle, fun k ↦ by simpa only [degreeMultiplicity_ofSimpleGraph] using hH k⟩

/-- Decidability-free equivalence for `PaperLib.SimpleGraph.FaudreeLehelConjecture` via
`(Graph.ofSimpleGraph G).IsRegularOfDegree d`. -/
theorem faudreeLehelConjecture_iff_ofSimpleGraph :
    FaudreeLehelConjecture ↔
      ∃ c : ℝ, 0 < c ∧ ∀ (V : Type u) [Fintype V] (d : ℕ),
        2 ≤ d → d < Fintype.card V →
          ∀ (G : SimpleGraph V),
            (Graph.ofSimpleGraph G).IsRegularOfDegree d →
              (irregularityStrength G : ℝ) ≤ (Fintype.card V : ℝ) / (d : ℝ) + c := by
  rw [faudreeLehelConjecture_iff_fintype.{u}]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ⟨fun h V _ d hd hdn G hreg ↦ ?_,
    fun h V _ d hd hdn G _ hreg ↦ ?_⟩
  · classical
    exact h V d hd hdn G (Graph.isRegularOfDegree_ofSimpleGraph_iff.mp hreg)
  · exact h V d hd hdn G (Graph.isRegularOfDegree_ofSimpleGraph_iff.mpr hreg)

end OpenConjectures

/-! ### Unconditional Base Cases (`d = 0, 1`) and `2 C_4` Sharpness at `d = 2` -/

section SmallDegreesAndSharpness

/-- Every `0`-regular finite simple graph `G` satisfies
`|(degreeMultiplicity G 0 : ℝ) - Fintype.card V / (0 + 1)| = 0` with zero discrepancy. -/
theorem exists_le_abs_degreeMultiplicity_sub_eq_zero_of_isRegularOfDegree_zero {V : Type u}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 0) :
    ∃ H : SimpleGraph V, H ≤ G ∧
      ∀ k ≤ 0, |(degreeMultiplicity H k : ℝ) - (Fintype.card V : ℝ) / (0 + 1 : ℝ)| = 0 := by
  refine ⟨G, le_rfl, fun k hk ↦ ?_⟩
  obtain rfl := Nat.le_zero.mp hk
  have hmult : degreeMultiplicity G 0 = Fintype.card V := by
    rw [degreeMultiplicity_eq_card_filter G 0, Finset.filter_true_of_mem fun v _ ↦ hreg v,
      Finset.card_univ]
  rw [hmult]
  norm_num

/-- **Unconditional Alon--Wei Property at `d = 0`**. -/
theorem alonWeiConjectureAt_zero : AlonWeiConjectureAt 0 := by
  intro n G _ hreg
  obtain ⟨H, hle, hH⟩ := exists_le_abs_degreeMultiplicity_sub_eq_zero_of_isRegularOfDegree_zero hreg
  refine ⟨H, hle, fun k hk ↦ ?_⟩
  have h0 := hH k hk
  rw [Fintype.card_fin] at h0
  linarith

/-- Every `1`-regular finite simple graph `G` admits a spanning subgraph `H ≤ G` whose degree
multiplicities lie within `1` of `Fintype.card V / 2`. -/
theorem exists_le_abs_degreeMultiplicity_sub_le_one_of_isRegularOfDegree_one {V : Type u}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 1) :
    ∃ H : SimpleGraph V, H ≤ G ∧
      ∀ k ≤ 1, |(degreeMultiplicity H k : ℝ) - (Fintype.card V : ℝ) / (1 + 1 : ℝ)| ≤ 1 := by
  classical
  let E := G.edgeFinset
  let t := #E
  have hn : Fintype.card V = 2 * t := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    simp only [hreg.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
    exact hsum
  obtain ⟨F, hFE, hFcard⟩ := Finset.exists_subset_card_eq (Nat.div_le_self t 2)
  obtain ⟨H, hHdef⟩ : ∃ H : SimpleGraph V, H = fromEdgeSet (F : Set (Sym2 V)) :=
    ⟨_, rfl⟩
  have hHG : H ≤ G := by
    rw [hHdef, fromEdgeSet_le]
    refine Set.sdiff_subset.trans ?_
    simpa [E] using Finset.coe_subset.mpr hFE
  have hHedge : H.edgeSet = (F : Set (Sym2 V)) := by
    rw [hHdef, edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    intro e heF heDiag
    have heG : e ∈ G.edgeSet := by
      have hsub : (F : Set (Sym2 V)) ⊆ G.edgeSet := by simpa [E] using Finset.coe_subset.mpr hFE
      exact hsub heF
    exact G.not_isDiag_of_mem_edgeSet heG heDiag
  have hHcard : #H.edgeFinset = t / 2 := by
    have hF_eq : H.edgeFinset = F :=
      Finset.coe_inj.mp (by rw [H.coe_edgeFinset, hHedge])
    rw [hF_eq, hFcard]
  have hdeg_le : ∀ v : V, H.degree v ≤ 1 := fun v ↦
    (H.degree_le_of_le hHG).trans (hreg v).le
  have hm1 : degreeMultiplicity H 1 = 2 * (t / 2) := by
    rw [degreeMultiplicity_eq_card_filter H 1, Finset.card_filter]
    have hsum := H.sum_degrees_eq_twice_card_edges
    rw [hHcard] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hdeg_le v) with hv | hv <;> simp [hv]
  have hm0 : degreeMultiplicity H 0 = 2 * t - 2 * (t / 2) := by
    have hpart := sum_degreeMultiplicity_eq_card (G := H) (d := 1) fun v ↦ by
      rw [H.ncard_neighborSet v]
      exact hdeg_le v
    rw [Finset.sum_range_succ, Finset.sum_range_one, hm1, hn] at hpart
    omega
  have hr_bounds : t ≤ 2 * (t / 2) + 1 ∧ 2 * (t / 2) ≤ t := by omega
  refine ⟨H, hHG, fun k hk ↦ ?_⟩
  have hdiv : (Fintype.card V : ℝ) / (1 + 1 : ℝ) = (t : ℝ) := by
    rw [hn]
    push_cast
    linarith
  rw [hdiv]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · rw [hm0, Nat.cast_sub (by omega)]
    push_cast
    rw [abs_le]
    have h1 : (t : ℝ) ≤ 2 * ((t / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hr_bounds.1
    have h2 : 2 * ((t / 2 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr_bounds.2
    constructor <;> linarith
  · rw [hm1]
    push_cast
    rw [abs_le]
    have h1 : (t : ℝ) ≤ 2 * ((t / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hr_bounds.1
    have h2 : 2 * ((t / 2 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr_bounds.2
    constructor <;> linarith

/-- **Unconditional Alon--Wei Property at `d = 1`**. -/
theorem alonWeiConjectureAt_one : AlonWeiConjectureAt 1 := by
  intro n G _ hreg
  obtain ⟨H, hle, hH⟩ := exists_le_abs_degreeMultiplicity_sub_le_one_of_isRegularOfDegree_one hreg
  refine ⟨H, hle, fun k hk ↦ ?_⟩
  have h1 := hH k hk
  rw [Fintype.card_fin] at h1
  linarith

/-- The `8`-vertex `2`-regular simple graph `C_4 ⊔ C_4` on `Fin 8` formed by the vertex-disjoint
union of the two `4`-cycles `0-1-2-3-0` and `4-5-6-7-4`. -/
def twoCycleFour : SimpleGraph (Fin 8) :=
  fromEdgeSet
    (({s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(4, 5), s(5, 6), s(6, 7), s(7, 4)} :
        Finset (Sym2 (Fin 8))) : Set (Sym2 (Fin 8)))

/-- Unfolding characterization of `PaperLib.SimpleGraph.twoCycleFour`. -/
theorem twoCycleFour_def :
    twoCycleFour =
      fromEdgeSet
        (({s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(4, 5), s(5, 6), s(6, 7), s(7, 4)} :
            Finset (Sym2 (Fin 8))) : Set (Sym2 (Fin 8))) :=
  (rfl)

/-- Adjacency characterization of `PaperLib.SimpleGraph.twoCycleFour`. -/
@[simp, grind =]
theorem twoCycleFour_adj (u v : Fin 8) :
    twoCycleFour.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(4, 5), s(5, 6), s(6, 7), s(7, 4)} :
        Finset (Sym2 (Fin 8))) := by
  rw [twoCycleFour_def, fromEdgeSet_adj, Finset.mem_coe]
  revert u v
  decide

/-- Computable adjacency decision procedure on `PaperLib.SimpleGraph.twoCycleFour`. -/
instance instDecidableRelTwoCycleFourAdj : DecidableRel twoCycleFour.Adj :=
  fun u v ↦ decidable_of_iff' _ (twoCycleFour_adj u v)

/-- `PaperLib.SimpleGraph.twoCycleFour` is `2`-regular. -/
theorem isRegularOfDegree_twoCycleFour : twoCycleFour.IsRegularOfDegree 2 := by
  intro v
  fin_cases v <;> decide

private lemma degree_of_le_two_neighbors {H G : SimpleGraph (Fin 8)} [DecidableRel H.Adj]
    (hHG : H ≤ G) {u v w : Fin 8} (hvw : v ≠ w) (hN : ∀ x : Fin 8, G.Adj u x ↔ x = v ∨ x = w) :
    H.degree u = (if H.Adj u v then 1 else 0) + (if H.Adj u w then 1 else 0) := by
  have hfin : H.neighborFinset u = ({v, w} : Finset (Fin 8)).filter (H.Adj u) := by
    ext x
    simp only [mem_neighborFinset, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hx ↦ ⟨(hN x).mp (hHG hx), hx⟩, fun ⟨_, hx⟩ ↦ hx⟩
  rw [← H.card_neighborFinset_eq_degree, hfin, Finset.filter_insert]
  by_cases huv : H.Adj u v
  · simp only [huv, ↓reduceIte, Finset.filter_singleton]
    by_cases huw : H.Adj u w
    · simp [huw, Finset.card_insert_of_notMem, hvw]
    · simp [huw]
  · simp only [huv, ↓reduceIte, Finset.filter_singleton]
    by_cases huw : H.Adj u w <;> simp [huw]

private lemma c4_deg_counts {a b c d : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1) :
    let m0 := (if a + d = 0 then 1 else 0) + (if a + b = 0 then 1 else 0) +
      (if b + c = 0 then 1 else 0) + (if c + d = 0 then 1 else 0)
    let m1 := (if a + d = 1 then 1 else 0) + (if a + b = 1 then 1 else 0) +
      (if b + c = 1 then 1 else 0) + (if c + d = 1 then 1 else 0)
    let m2 := (if a + d = 2 then 1 else 0) + (if a + b = 2 then 1 else 0) +
      (if b + c = 2 then 1 else 0) + (if c + d = 2 then 1 else 0)
    (m0 = 4 ∧ m1 = 0 ∧ m2 = 0) ∨
      (m0 = 0 ∧ m1 = 0 ∧ m2 = 4) ∨
      (m1 = 2 ∧ m0 + m2 = 2) ∨
      (m0 = 0 ∧ m1 = 4 ∧ m2 = 0) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl <;>
  decide

/-- **`C_4 ⊔ C_4` Sharpness Theorem at `d = 2`**: every spanning subgraph `H ≤ twoCycleFour`
satisfies `4 / 3 ≤ |(degreeMultiplicity H k : ℝ) - 8 / 3|` for some `k ≤ 2`. -/
theorem exists_four_div_three_le_abs_degreeMultiplicity_sub_of_le_twoCycleFour
    {H : SimpleGraph (Fin 8)} (hH : H ≤ twoCycleFour) :
    ∃ k ≤ 2, (4 : ℝ) / 3 ≤ |(degreeMultiplicity H k : ℝ) - 8 / 3| := by
  classical
  by_contra! hlt
  have hmem_two_three : ∀ k ≤ 2, degreeMultiplicity H k = 2 ∨ degreeMultiplicity H k = 3 := by
    intro k hk
    obtain ⟨h1, h2⟩ := abs_lt.mp (hlt k hk)
    have hgt : (4 : ℝ) < 3 * (degreeMultiplicity H k : ℝ) := by linarith
    have hlt' : 3 * (degreeMultiplicity H k : ℝ) < 12 := by linarith
    have hnat1 : 4 < 3 * degreeMultiplicity H k := by exact_mod_cast hgt
    have hnat2 : 3 * degreeMultiplicity H k < 12 := by exact_mod_cast hlt'
    omega
  let e01 : ℕ := if H.Adj 0 1 then 1 else 0
  let e12 : ℕ := if H.Adj 1 2 then 1 else 0
  let e23 : ℕ := if H.Adj 2 3 then 1 else 0
  let e30 : ℕ := if H.Adj 3 0 then 1 else 0
  let e45 : ℕ := if H.Adj 4 5 then 1 else 0
  let e56 : ℕ := if H.Adj 5 6 then 1 else 0
  let e67 : ℕ := if H.Adj 6 7 then 1 else 0
  let e74 : ℕ := if H.Adj 7 4 then 1 else 0
  have hd0 : H.degree 0 = e01 + e30 := by
    rw [degree_of_le_two_neighbors hH (v := 1) (w := 3) (by decide) (by decide), H.adj_comm 0 3]
  have hd1 : H.degree 1 = e01 + e12 := by
    rw [degree_of_le_two_neighbors hH (v := 0) (w := 2) (by decide) (by decide), H.adj_comm 1 0]
  have hd2 : H.degree 2 = e12 + e23 := by
    rw [degree_of_le_two_neighbors hH (v := 1) (w := 3) (by decide) (by decide), H.adj_comm 2 1]
  have hd3 : H.degree 3 = e23 + e30 := by
    rw [degree_of_le_two_neighbors hH (v := 2) (w := 0) (by decide) (by decide), H.adj_comm 3 2]
  have hd4 : H.degree 4 = e45 + e74 := by
    rw [degree_of_le_two_neighbors hH (v := 5) (w := 7) (by decide) (by decide), H.adj_comm 4 7]
  have hd5 : H.degree 5 = e45 + e56 := by
    rw [degree_of_le_two_neighbors hH (v := 4) (w := 6) (by decide) (by decide), H.adj_comm 5 4]
  have hd6 : H.degree 6 = e56 + e67 := by
    rw [degree_of_le_two_neighbors hH (v := 5) (w := 7) (by decide) (by decide), H.adj_comm 6 5]
  have hd7 : H.degree 7 = e67 + e74 := by
    rw [degree_of_le_two_neighbors hH (v := 6) (w := 4) (by decide) (by decide), H.adj_comm 7 6]
  have hmult : ∀ k : ℕ, degreeMultiplicity H k =
      ((if e01 + e30 = k then 1 else 0) + (if e01 + e12 = k then 1 else 0) +
        (if e12 + e23 = k then 1 else 0) + (if e23 + e30 = k then 1 else 0)) +
      ((if e45 + e74 = k then 1 else 0) + (if e45 + e56 = k then 1 else 0) +
        (if e56 + e67 = k then 1 else 0) + (if e67 + e74 = k then 1 else 0)) := by
    intro k
    rw [degreeMultiplicity_eq_card_filter H k, Finset.card_filter,
      show (Finset.univ : Finset (Fin 8)) = {0, 1, 2, 3, 4, 5, 6, 7} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, hd0, hd1, hd2, hd3, hd4, hd5,
      hd6, hd7]
    omega
  have hc1 := c4_deg_counts (a := e01) (b := e12) (c := e23) (d := e30)
    (by dsimp [e01]; split_ifs <;> decide) (by dsimp [e12]; split_ifs <;> decide)
    (by dsimp [e23]; split_ifs <;> decide) (by dsimp [e30]; split_ifs <;> decide)
  have hc2 := c4_deg_counts (a := e45) (b := e56) (c := e67) (d := e74)
    (by dsimp [e45]; split_ifs <;> decide) (by dsimp [e56]; split_ifs <;> decide)
    (by dsimp [e67]; split_ifs <;> decide) (by dsimp [e74]; split_ifs <;> decide)
  dsimp only at hc1 hc2
  have hm0 := hmem_two_three 0 (by decide)
  have hm1 := hmem_two_three 1 (by decide)
  have hm2 := hmem_two_three 2 (by decide)
  rw [hmult 0] at hm0
  rw [hmult 1] at hm1
  rw [hmult 2] at hm2
  omega

/-- The additive constant `2` in `PaperLib.SimpleGraph.AlonWeiConjectureAt 2` cannot be improved
to `1`: `PaperLib.SimpleGraph.twoCycleFour` admits no subgraph `H` with
`|(degreeMultiplicity H k : ℝ) - 8 / 3| ≤ 1` for all `k ≤ 2`. -/
theorem not_exists_le_twoCycleFour_abs_degreeMultiplicity_sub_le_one :
    ¬ ∃ H : SimpleGraph (Fin 8), H ≤ twoCycleFour ∧
      ∀ k ≤ 2, |(degreeMultiplicity H k : ℝ) - 8 / 3| ≤ 1 := by
  rintro ⟨H, hH, hbound⟩
  obtain ⟨k, hk, hge⟩ := exists_four_div_three_le_abs_degreeMultiplicity_sub_of_le_twoCycleFour hH
  linarith [hbound k hk]

/-- Attainment of the `4 / 3` lower bound on `PaperLib.SimpleGraph.twoCycleFour`: restricting each
`4`-cycle component to a `3`-vertex path plus an isolated vertex yields `H ≤ twoCycleFour` with
`(m(H, 0), m(H, 1), m(H, 2)) = (2, 4, 2)` and discrepancy at most `4 / 3` across `k ≤ 2`. -/
theorem exists_le_twoCycleFour_abs_degreeMultiplicity_sub_le_four_div_three :
    ∃ H : SimpleGraph (Fin 8), H ≤ twoCycleFour ∧
      ∀ k ≤ 2, |(degreeMultiplicity H k : ℝ) - 8 / 3| ≤ 4 / 3 := by
  let S : Finset (Sym2 (Fin 8)) := {s(0, 1), s(1, 2), s(4, 5), s(5, 6)}
  let H : SimpleGraph (Fin 8) := fromEdgeSet (S : Set (Sym2 (Fin 8)))
  have hle : H ≤ twoCycleFour := by
    intro u v huv
    rw [fromEdgeSet_adj, Finset.mem_coe] at huv
    rw [twoCycleFour_adj]
    revert u v
    decide
  let instDecH : DecidableRel H.Adj :=
    inferInstanceAs (DecidableRel (fromEdgeSet (S : Set (Sym2 (Fin 8)))).Adj)
  have hm0 : degreeMultiplicity H 0 = 2 := by
    rw [@degreeMultiplicity_eq_card_filter _ H _ instDecH 0]
    decide
  have hm1 : degreeMultiplicity H 1 = 4 := by
    rw [@degreeMultiplicity_eq_card_filter _ H _ instDecH 1]
    decide
  have hm2 : degreeMultiplicity H 2 = 2 := by
    rw [@degreeMultiplicity_eq_card_filter _ H _ instDecH 2]
    decide
  refine ⟨H, hle, fun k hk ↦ ?_⟩
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · rw [hm0]; norm_num
  · rw [hm1]; norm_num
  · rw [hm2]; norm_num

end SmallDegreesAndSharpness

/-! ### Boundary Sharpness Witnesses for Irregularity Strength (`K_2` and `K_3`) -/

section BoundaryWitnesses

/-- **Sharpness of `2 ≤ d` on `K_2`**: the `1`-regular complete graph `⊤ : SimpleGraph (Fin 2)`
admits no irregular `s`-edge-weighting for any `s : ℕ`. -/
theorem not_hasIrregularEdgeWeighting_top_fin_two (s : ℕ) :
    ¬ HasIrregularEdgeWeighting (⊤ : SimpleGraph (Fin 2)) s := by
  rintro ⟨f, -, hinj⟩
  have hinc : (⊤ : SimpleGraph (Fin 2)).incidenceSet 0 =
      (⊤ : SimpleGraph (Fin 2)).incidenceSet 1 := by
    ext e
    refine Sym2.ind (fun u v ↦ ?_) e
    simp only [mk'_mem_incidenceSet_iff, top_adj]
    fin_cases u <;> fin_cases v <;> decide
  have heq : weightedDegree (⊤ : SimpleGraph (Fin 2)) f 0 =
      weightedDegree (⊤ : SimpleGraph (Fin 2)) f 1 := by
    rw [weightedDegree_def, weightedDegree_def, hinc]
  exact absurd (hinj heq) (by decide)

/-- Because `K_2` admits no positive irregular edge-weighting, its `ℕ`-valued `sInf` irregularity
strength evaluates to the empty-infimum sentinel `0`. -/
theorem irregularityStrength_top_fin_two :
    irregularityStrength (⊤ : SimpleGraph (Fin 2)) = 0 :=
  irregularityStrength_eq_zero_iff.mpr fun ⟨s, _, hs⟩ ↦
    not_hasIrregularEdgeWeighting_top_fin_two s hs

private lemma incidenceSet_top_fin_three_zero :
    (⊤ : SimpleGraph (Fin 3)).incidenceSet 0 = {s(0, 1), s(0, 2)} := by
  ext e
  refine Sym2.ind (fun u v ↦ ?_) e
  simp only [mk'_mem_incidenceSet_iff, top_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases u <;> fin_cases v <;> decide

private lemma incidenceSet_top_fin_three_one :
    (⊤ : SimpleGraph (Fin 3)).incidenceSet 1 = {s(0, 1), s(1, 2)} := by
  ext e
  refine Sym2.ind (fun u v ↦ ?_) e
  simp only [mk'_mem_incidenceSet_iff, top_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases u <;> fin_cases v <;> decide

private lemma incidenceSet_top_fin_three_two :
    (⊤ : SimpleGraph (Fin 3)).incidenceSet 2 = {s(0, 2), s(1, 2)} := by
  ext e
  refine Sym2.ind (fun u v ↦ ?_) e
  simp only [mk'_mem_incidenceSet_iff, top_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases u <;> fin_cases v <;> decide

private lemma weightedDegree_top_fin_three_zero (f : Sym2 (Fin 3) → ℕ) :
    weightedDegree (⊤ : SimpleGraph (Fin 3)) f 0 = f s(0, 1) + f s(0, 2) := by
  rw [weightedDegree_def, incidenceSet_top_fin_three_zero, finsum_mem_pair (by decide)]

private lemma weightedDegree_top_fin_three_one (f : Sym2 (Fin 3) → ℕ) :
    weightedDegree (⊤ : SimpleGraph (Fin 3)) f 1 = f s(0, 1) + f s(1, 2) := by
  rw [weightedDegree_def, incidenceSet_top_fin_three_one, finsum_mem_pair (by decide)]

private lemma weightedDegree_top_fin_three_two (f : Sym2 (Fin 3) → ℕ) :
    weightedDegree (⊤ : SimpleGraph (Fin 3)) f 2 = f s(0, 2) + f s(1, 2) := by
  rw [weightedDegree_def, incidenceSet_top_fin_three_two, finsum_mem_pair (by decide)]

/-- Positive `[Nontrivial]` witness on `K_3`: the `2`-regular triangle `⊤ : SimpleGraph (Fin 3)`
admits an irregular `3`-edge-weighting (assigning `1, 2, 3` to `{0, 1}, {0, 2}, {1, 2}`). -/
theorem hasIrregularEdgeWeighting_three_top_fin_three :
    HasIrregularEdgeWeighting (⊤ : SimpleGraph (Fin 3)) 3 := by
  let f : Sym2 (Fin 3) → ℕ := Sym2.lift ⟨fun u v ↦ u.val + v.val, fun u v ↦ add_comm u.val v.val⟩
  refine ⟨f, fun e he ↦ ?_, ?_⟩
  · refine Sym2.ind (fun u v huv ↦ ?_) e he
    rw [mem_edgeSet, top_adj] at huv
    fin_cases u <;> fin_cases v <;> simp_all [f]
  · have hw0 : weightedDegree (⊤ : SimpleGraph (Fin 3)) f 0 = 3 := by
      rw [weightedDegree_top_fin_three_zero]
      rfl
    have hw1 : weightedDegree (⊤ : SimpleGraph (Fin 3)) f 1 = 4 := by
      rw [weightedDegree_top_fin_three_one]
      rfl
    have hw2 : weightedDegree (⊤ : SimpleGraph (Fin 3)) f 2 = 5 := by
      rw [weightedDegree_top_fin_three_two]
      rfl
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all

/-- Negative `[Nontrivial]` witness on `K_3`: `⊤ : SimpleGraph (Fin 3)` admits no irregular
`2`-edge-weighting. -/
theorem not_hasIrregularEdgeWeighting_two_top_fin_three :
    ¬ HasIrregularEdgeWeighting (⊤ : SimpleGraph (Fin 3)) 2 := by
  rintro ⟨f, hfIcc, hinj⟩
  have h01 : f s(0, 1) ∈ Set.Icc 1 2 := hfIcc s(0, 1) (by simp)
  have h02 : f s(0, 2) ∈ Set.Icc 1 2 := hfIcc s(0, 2) (by simp)
  have h12 : f s(1, 2) ∈ Set.Icc 1 2 := hfIcc s(1, 2) (by simp)
  rw [Set.mem_Icc] at h01 h02 h12
  have hne01 : weightedDegree (⊤ : SimpleGraph (Fin 3)) f 0 ≠
      weightedDegree (⊤ : SimpleGraph (Fin 3)) f 1 := fun h ↦ absurd (hinj h) (by decide)
  have hne02 : weightedDegree (⊤ : SimpleGraph (Fin 3)) f 0 ≠
      weightedDegree (⊤ : SimpleGraph (Fin 3)) f 2 := fun h ↦ absurd (hinj h) (by decide)
  have hne12 : weightedDegree (⊤ : SimpleGraph (Fin 3)) f 1 ≠
      weightedDegree (⊤ : SimpleGraph (Fin 3)) f 2 := fun h ↦ absurd (hinj h) (by decide)
  rw [weightedDegree_top_fin_three_zero, weightedDegree_top_fin_three_one] at hne01
  rw [weightedDegree_top_fin_three_zero, weightedDegree_top_fin_three_two] at hne02
  rw [weightedDegree_top_fin_three_one, weightedDegree_top_fin_three_two] at hne12
  omega

/-- **Exact Irregularity Strength of `K_3`**: `irregularityStrength (⊤ : SimpleGraph (Fin 3)) = 3`,
sharpening `2 ^ |E(K_3)| = 8`. -/
theorem irregularityStrength_top_fin_three :
    irregularityStrength (⊤ : SimpleGraph (Fin 3)) = 3 := by
  have hex : ∃ s, 1 ≤ s ∧ HasIrregularEdgeWeighting (⊤ : SimpleGraph (Fin 3)) s :=
    ⟨3, by decide, hasIrregularEdgeWeighting_three_top_fin_three⟩
  have hle : irregularityStrength (⊤ : SimpleGraph (Fin 3)) ≤ 3 :=
    irregularityStrength_le (by decide) hasIrregularEdgeWeighting_three_top_fin_three
  have h1 : 1 ≤ irregularityStrength (⊤ : SimpleGraph (Fin 3)) :=
    one_le_irregularityStrength hex
  have hatt : HasIrregularEdgeWeighting (⊤ : SimpleGraph (Fin 3))
      (irregularityStrength (⊤ : SimpleGraph (Fin 3))) :=
    hasIrregularEdgeWeighting_irregularityStrength hex
  by_contra hne
  have hle2 : irregularityStrength (⊤ : SimpleGraph (Fin 3)) ≤ 2 := by omega
  exact not_hasIrregularEdgeWeighting_two_top_fin_three (hatt.mono hle2)

end BoundaryWitnesses

end PaperLib.SimpleGraph
