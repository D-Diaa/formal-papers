/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.ComprehensiveDigraph
public import PaperLib.Probability.Combinatorics.ExtremalGraph.Tournament
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Uniform Random Orientations, Edge-Star Independence, and Pattern-Match Tails

This module develops (under standard Lean axioms) the uniform random orientation probability space
`PaperLib.SimpleGraph.uniformOrientationMeasure` on orientations of a finite simple graph, exact
joint probabilities and mutual independence of orientation pattern matching across disjoint edge
stars, the exact binomial distribution of `PaperLib.Digraph.patternMatchCount` under
`Digraph.uniformTournamentMeasure`, and multiplicative Chernoff lower-tail inequalities for
probabilistic constructions of universal target digraphs and comprehensive tournaments.

## Main definitions

- `PaperLib.SimpleGraph.uniformOrientationMeasure`: uniform probability measure on orientations
  of a simple graph `G : SimpleGraph V`.
- `PaperLib.Digraph.patternMatchCount`: number of vertices `z : V` matching an orientation pattern
  `a : V → Bool` on `U : Finset V` in `D : Digraph V`.

## Main results

- `PaperLib.SimpleGraph.uniformOrientationMeasure_top`,
  `PaperLib.SimpleGraph.natCard_isOrientationOf`,
  `PaperLib.SimpleGraph.uniformOrientationMeasure_real_singleton_of_isOrientationOf`,
  `PaperLib.SimpleGraph.uniformOrientationMeasure_real_singleton_of_not_isOrientationOf`,
  `PaperLib.SimpleGraph.ae_isOrientationOf_uniformOrientationMeasure`: characterization, total count
  `2 ^ |E(G)|`, point masses, and almost-sure orientation support.
- `PaperLib.SimpleGraph.uniformOrientationMeasure_real_adj_orientation`,
  `PaperLib.SimpleGraph.uniformOrientationMeasure_real_matchesPattern`,
  `PaperLib.SimpleGraph.iIndepFun_matchesPattern_of_disjoint_edges`,
  `PaperLib.SimpleGraph.uniformOrientationMeasure_real_forall_not_matchesPattern_of_disjoint_edges`:
  joint edge-orientation probabilities and mutual independence across disjoint edge stars.
- `PaperLib.Digraph.isComprehensive_iff_patternMatchCount`,
  `PaperLib.Digraph.hasLaw_patternMatchCount_uniformTournamentMeasure`,
  `PaperLib.Digraph.uniformTournamentMeasure_real_patternMatchCount_le_one_sub_mul_le_exp`,
  `PaperLib.Digraph.uniformTournamentMeasure_real_patternMatchCount_lt_le_exp`: exact binomial law
  `Bin(|V| - |U|, 2 ^ (-|U|))` and multiplicative Chernoff lower-tail bounds.

## References

- Noga Alon and Joel H. Spencer, *The Probabilistic Method*, 2nd ed., John Wiley & Sons (2000),
  `doi:10.1002/0471722154`.
- Paul Erdős, *On a Problem in Graph Theory*, The Mathematical Gazette 47 (1963), no. 361,
  220--223, `doi:10.2307/3613396`.
- John W. Moon, *Topics on Tournaments*, Holt, Rinehart and Winston (1968).
- Michael Mitzenmacher and Eli Upfal, *Probability and Computing*, Cambridge University Press
  (2005), `doi:10.1017/cbo9780511813603`.

## Tags

random orientation, tournament, pattern matching, binomial distribution, Chernoff bound
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset
open SimpleGraph (fromRel_adj card_edgeFinset_top_eq_card_choose_two completeEquipartiteGraph)
open Digraph (uniformTournamentMeasure isComprehensive_iff_ncard matchesPattern_iff
  cycTournamentFinThree cycleFourEquipartite isOrientationOf_cycleFourEquipartite)

namespace PaperLib

@[instance_reducible]
private noncomputable def fintypeDigraph (V : Type*) [Fintype V] : Fintype (Digraph V) := by
  classical
  exact Fintype.ofEquiv (V → V → Bool)
    { toFun := fun f ↦ ⟨fun u v ↦ f u v = true⟩
      invFun := fun D u v ↦ decide (D.Adj u v)
      left_inv := fun f ↦ by ext u v; cases h : f u v <;> simp [h]
      right_inv := fun D ↦ by ext u v; simp }

private lemma iIndepFun_blocks_pi {ι κ : Type*} [Fintype ι] [Finite κ]
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    {B : κ → Finset ι} (hdisj : Pairwise fun r s ↦ Disjoint (B r) (B s))
    {β : κ → Type*} [∀ r, MeasurableSpace (β r)]
    (g : ∀ r : κ, (↥(B r) → α) → β r) (hg : ∀ r, Measurable (g r)) :
    iIndepFun (fun r (ω : ι → α) ↦ g r (fun e : ↥(B r) ↦ ω e.1))
      (Measure.pi fun _ : ι ↦ ν) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  -- Step 1: Embed disjoint blocks `Σ r, B r` into `ι` and project `Measure.pi`.
  let emb : (Σ r : κ, ↥(B r)) ↪ ι :=
    { toFun := fun p ↦ p.2.1
      inj' := fun ⟨r₁, e₁⟩ ⟨r₂, e₂⟩ heq ↦ by
        have hr : r₁ = r₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hne) e₁.2 (by dsimp at heq; rw [heq]; exact e₂.2)
        subst hr; exact congrArg (Sigma.mk r₁) (Subtype.ext heq) }
  let μ : Measure (ι → α) := Measure.pi fun _ : ι ↦ ν
  let μB : ∀ r : κ, Measure (↥(B r) → α) := fun r ↦ Measure.pi fun _ : ↥(B r) ↦ ν
  have hmp : MeasurePreserving (fun (ω : ι → α) r (e : ↥(B r)) ↦ ω e.1) μ (Measure.pi μB) :=
    (TauCeti.measurePreserving_piCurry (fun r (_ : ↥(B r)) ↦ ν)).comp
      (TauCeti.measurePreserving_pi_comp_embedding (fun _ : ι ↦ ν) emb)
  -- Step 2: Factor the block-wise map through `Measure.pi μB` to identify the joint pushforward.
  have hmeas_fun : ∀ r : κ, Measurable (fun ω : ι → α ↦ g r (fun e : ↥(B r) ↦ ω e.1)) :=
    fun r ↦ (hg r).comp (measurable_pi_iff.mpr fun e ↦ measurable_pi_apply e.1)
  rw [iIndepFun_iff_map_fun_eq_pi_map fun r ↦ (hmeas_fun r).aemeasurable]
  let G : (∀ r : κ, ↥(B r) → α) → ∀ r : κ, β r := fun y r ↦ g r (y r)
  have hG : Measurable G := measurable_pi_iff.mpr fun r ↦ (hg r).comp (measurable_pi_apply r)
  change Measure.map (G ∘ (fun ω r (e : ↥(B r)) ↦ ω e.1)) μ =
    Measure.pi fun r ↦ Measure.map (fun ω ↦ g r (fun e : ↥(B r) ↦ ω e.1)) μ
  rw [← Measure.map_map hG hmp.measurable, hmp.map_eq,
    Measure.pi_map_pi fun r ↦ (hg r).aemeasurable]
  congr 1; funext r
  have hmpr : MeasurePreserving (fun ω : ι → α ↦ fun e : ↥(B r) ↦ ω e.1) μ (μB r) :=
    TauCeti.measurePreserving_pi_comp_embedding (fun _ : ι ↦ ν) ⟨Subtype.val, Subtype.val_injective⟩
  rw [← hmpr.map_eq, Measure.map_map (hg r) (measurable_pi_iff.mpr fun e ↦ measurable_pi_apply e.1)]
  rfl

namespace SimpleGraph

/-! ### 1. Uniform Random Orientation Measure and Disjoint-Edge Independence -/

section UniformOrientationMeasure

/-- The uniform random orientation measure on `Digraph V` for a simple graph `G : SimpleGraph V`,
defined as `ProbabilityTheory.uniformOn {D : Digraph V | D.IsOrientationOf G}`. -/
@[expose]
noncomputable def uniformOrientationMeasure {V : Type*} (G : SimpleGraph V) : Measure (Digraph V) :=
  ProbabilityTheory.uniformOn {D : Digraph V | D.IsOrientationOf G}

/-- Definitional expansion of `PaperLib.SimpleGraph.uniformOrientationMeasure`. -/
theorem uniformOrientationMeasure_def {V : Type*} (G : SimpleGraph V) :
    uniformOrientationMeasure G =
      ProbabilityTheory.uniformOn {D : Digraph V | D.IsOrientationOf G} := rfl

/-- On the complete graph `⊤`, `uniformOrientationMeasure` coincides with
`Digraph.uniformTournamentMeasure V`. -/
theorem uniformOrientationMeasure_top (V : Type*) :
    uniformOrientationMeasure (⊤ : SimpleGraph V) = Digraph.uniformTournamentMeasure V := by
  rw [uniformOrientationMeasure_def, Digraph.uniformTournamentMeasure_def]
  simp_rw [Digraph.isTournament_iff]

/-- For every finite vertex type `V`, `uniformOrientationMeasure G` is a probability measure. -/
instance instIsProbabilityMeasureUniformOrientationMeasure {V : Type*} [Finite V]
    (G : SimpleGraph V) : IsProbabilityMeasure (uniformOrientationMeasure G) := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (Digraph V) := fintypeDigraph V
  rw [uniformOrientationMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) G.exists_isOrientationOf

private noncomputable def orientationEquivBoolEdgeSet {V : Type*} (G : SimpleGraph V) :
    {D : Digraph V // D.IsOrientationOf G} ≃ (G.edgeSet → Bool) := by
  classical
  refine
    { toFun := fun D e ↦ decide (D.1.Adj (Quot.out e.1).1 (Quot.out e.1).2)
      invFun := fun ω ↦
        ⟨{ Adj := fun u v ↦ ∃ huv : G.Adj u v,
            (if ω ⟨s(u, v), (G.mem_edgeSet).mpr huv⟩
              then (Quot.out s(u, v)).1 else (Quot.out s(u, v)).2) = u },
          by
            rw [Digraph.isOrientationOf_iff]
            refine ⟨fun u v ⟨huv, hu⟩ ⟨hvu, hv⟩ ↦ ?_, ?_⟩
            · have hpair : (⟨s(v, u), (G.mem_edgeSet).mpr hvu⟩ : G.edgeSet) =
                  ⟨s(u, v), (G.mem_edgeSet).mpr huv⟩ := Subtype.ext Sym2.eq_swap
              rw [hpair, congrArg Quot.out Sym2.eq_swap] at hv
              exact G.ne_of_adj huv (hu.symm.trans hv)
            · ext u v; simp only [Digraph.toSimpleGraphInclusive, fromRel_adj]
              refine ⟨fun ⟨_, h⟩ ↦ h.elim (·.1) (·.1.symm), fun huv ↦ ⟨G.ne_of_adj huv, ?_⟩⟩
              have hp : s((Quot.out s(u, v)).1, (Quot.out s(u, v)).2) = s(u, v) := Quot.out_eq _
              cases hω : ω ⟨s(u, v), (G.mem_edgeSet).mpr huv⟩ <;>
                rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact .inr ⟨huv.symm, by simp [Sym2.eq_swap, hω, h2]⟩
              · exact .inl ⟨huv, by simp [hω, h2]⟩
              · exact .inl ⟨huv, by simp [hω, h1]⟩
              · exact .inr ⟨huv.symm, by simp [Sym2.eq_swap, hω, h1]⟩⟩
      left_inv := ?_, right_inv := ?_ }
  · rintro ⟨D, hD⟩; ext u v; dsimp only
    by_cases huv : G.Adj u v
    · set a := (Quot.out s(u, v)).1; set b := (Quot.out s(u, v)).2
      have hp : s(a, b) = s(u, v) := Quot.out_eq s(u, v)
      have hiff : (if @decide (D.Adj a b) (Classical.propDecidable _) = true then a else b) = u ↔
          D.Adj u v := by
        rcases Sym2.eq_iff.mp hp with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
        · by_cases hadj : D.Adj u v <;> simp [hadj, (G.ne_of_adj huv).symm]
        · by_cases hadj : D.Adj v u
          · simp [hadj, (G.ne_of_adj huv).symm, hD.isOriented.not_adj_symm hadj]
          · simp [hadj, (hD.adj_or_adj_of_adj huv).resolve_right hadj]
      exact ⟨fun ⟨_, h⟩ ↦ hiff.mp h, fun h ↦ ⟨huv, hiff.mpr h⟩⟩
    · exact ⟨fun ⟨h, _⟩ ↦ (huv h).elim, fun h ↦ (huv (hD.adj_of_adj h)).elim⟩
  · intro ω; ext e; dsimp only
    set a := (Quot.out e.1).1; set b := (Quot.out e.1).2
    have hp : s(a, b) = e.1 := Quot.out_eq e.1
    have hab : G.Adj a b := (G.mem_edgeSet).mp (hp.symm ▸ e.2)
    have heq_e : (⟨s(a, b), (G.mem_edgeSet).mpr hab⟩ : G.edgeSet) = e := Subtype.ext hp
    have hout_eq : Quot.out s(a, b) = Quot.out e.1 := congrArg Quot.out hp
    cases hω : ω e
    · refine @decide_eq_false _ (Classical.propDecidable _) fun ⟨_, h⟩ ↦ ?_
      simp only [heq_e, hω, Bool.false_eq_true, ↓reduceIte, hout_eq] at h
      exact G.ne_of_adj hab h.symm
    · refine @decide_eq_true _ (Classical.propDecidable _) ⟨hab, ?_⟩
      simp only [heq_e, hω, ↓reduceIte, hout_eq]; rfl

private lemma orientationEquivBoolEdgeSet_symm_adj_iff {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (ω : G.edgeSet → Bool) {u v : V} (huv : G.Adj u v) :
    ((orientationEquivBoolEdgeSet G).symm ω).1.Adj u v ↔
      ω ⟨s(u, v), (G.mem_edgeSet).mpr huv⟩ = decide ((Quot.out s(u, v)).1 = u) := by
  change (∃ _ : G.Adj u v, (if ω ⟨s(u, v), (G.mem_edgeSet).mpr huv⟩
    then (Quot.out s(u, v)).1 else (Quot.out s(u, v)).2) = u) ↔ _
  have hp : s((Quot.out s(u, v)).1, (Quot.out s(u, v)).2) = s(u, v) := Quot.out_eq s(u, v)
  have hne : u ≠ v := G.ne_of_adj huv
  cases hω : ω ⟨s(u, v), (G.mem_edgeSet).mpr huv⟩ <;>
    rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hne.symm, huv]

/-- On any finite vertex type `V`, the number of orientations of `G` equals `2 ^ G.edgeSet.ncard`.
-/
theorem natCard_isOrientationOf {V : Type*} [Finite V] (G : SimpleGraph V) :
    Nat.card {D : Digraph V // D.IsOrientationOf G} = 2 ^ G.edgeSet.ncard := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let _ : Fintype G.edgeSet := Subtype.fintype _
  rw [Nat.card_congr (orientationEquivBoolEdgeSet G), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- Under `uniformOrientationMeasure G`, every orientation `D` of `G` has point mass
`2 ^ (-G.edgeSet.ncard)`. -/
theorem uniformOrientationMeasure_real_singleton_of_isOrientationOf {V : Type*} [Finite V]
    {G : SimpleGraph V} {D : Digraph V} (hD : D.IsOrientationOf G) :
    (uniformOrientationMeasure G).real {D} = ((2 : ℝ) ^ G.edgeSet.ncard)⁻¹ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype (Digraph V) := fintypeDigraph V
  let OFin : Finset (Digraph V) := Finset.univ.filter fun E ↦ E.IsOrientationOf G
  have hcard : #OFin = 2 ^ G.edgeSet.ncard := by
    rw [← natCard_isOrientationOf G, Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
      fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  rw [uniformOrientationMeasure_def,
    show {E : Digraph V | E.IsOrientationOf G} = (OFin : Set (Digraph V)) by ext; simp [OFin],
    measureReal_def, Finset.uniformOn_coe_finset_apply_singleton,
    ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ D, hD⟩), hcard, ENNReal.toReal_inv]
  norm_cast

/-- Any digraph `D` that is not an orientation of `G` has point mass `0` under
`uniformOrientationMeasure G`. -/
theorem uniformOrientationMeasure_real_singleton_of_not_isOrientationOf {V : Type*} [Finite V]
    {G : SimpleGraph V} {D : Digraph V} (hD : ¬ D.IsOrientationOf G) :
    (uniformOrientationMeasure G).real {D} = 0 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype (Digraph V) := fintypeDigraph V
  rw [uniformOrientationMeasure_def, show {E : Digraph V | E.IsOrientationOf G} =
      ((Finset.univ.filter fun E : Digraph V ↦ E.IsOrientationOf G : Finset _) : Set _) by
      ext; simp, measureReal_def, Finset.uniformOn_coe_finset_apply_singleton]
  simp [hD]

/-- Almost every digraph under `uniformOrientationMeasure G` is an orientation of `G`. -/
theorem ae_isOrientationOf_uniformOrientationMeasure {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∀ᵐ D ∂uniformOrientationMeasure G, D.IsOrientationOf G := by
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype (Digraph V) := fintypeDigraph V
  rw [ae_iff, uniformOrientationMeasure_def, ProbabilityTheory.uniformOn,
    cond_apply (Set.toFinite _).measurableSet]
  simp [show {D : Digraph V | D.IsOrientationOf G} ∩ {D : Digraph V | ¬ D.IsOrientationOf G} =
    ∅ by ext D; simp]

private lemma isProbabilityMeasure_uniformOn_bool :
    IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set Bool)) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty

private lemma uniformOn_bool_singleton (b : Bool) :
    ProbabilityTheory.uniformOn (Set.univ : Set Bool) {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton,
    ite_eq_left (Finset.mem_univ b), Finset.card_univ, Fintype.card_bool]; norm_num

private lemma uniformOrientationMeasure_eq_map_pi {V : Type*} [Finite V] (G : SimpleGraph V)
    (hE : Fintype G.edgeSet) :
    uniformOrientationMeasure G =
      (@Measure.pi G.edgeSet (fun _ ↦ Bool) hE (fun _ ↦ inferInstance)
        (fun _ ↦ ProbabilityTheory.uniformOn (Set.univ : Set Bool))).map
        (fun ω ↦ ((orientationEquivBoolEdgeSet G).symm ω).1) := by
  classical
  have _ : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set Bool)) :=
    isProbabilityMeasure_uniformOn_bool
  let _ : Fintype G.edgeSet := hE; let _ : Fintype (G.edgeSet → Bool) := Pi.instFintype
  have hpi_eq : (Measure.pi fun _ : G.edgeSet ↦ ProbabilityTheory.uniformOn (Set.univ : Set Bool)) =
      ProbabilityTheory.uniformOn (Set.univ : Set (G.edgeSet → Bool)) := by
    refine Measure.ext_of_singleton fun ω ↦ ?_
    have hsing : ({ω} : Set (G.edgeSet → Bool)) = Set.univ.pi (fun e ↦ {ω e}) := by
      ext ω'; simp [funext_iff]
    have hlhs : (Measure.pi fun _ : G.edgeSet ↦
          ProbabilityTheory.uniformOn (Set.univ : Set Bool)) {ω} =
        (2 : ℝ≥0∞)⁻¹ ^ Fintype.card G.edgeSet := by
      rw [hsing, Measure.pi_pi]
      simp_rw [uniformOn_bool_singleton, Finset.prod_const, Finset.card_univ]
    have hrhs : ProbabilityTheory.uniformOn (Set.univ : Set (G.edgeSet → Bool)) {ω} =
        (2 : ℝ≥0∞)⁻¹ ^ Fintype.card G.edgeSet := by
      rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton,
        ite_eq_left (Finset.mem_univ ω), Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
      push_cast; rw [ENNReal.inv_pow]
    exact hlhs.trans hrhs.symm
  have hbij : Set.BijOn (fun ω : G.edgeSet → Bool ↦ ((orientationEquivBoolEdgeSet G).symm ω).1)
      Set.univ {D : Digraph V | D.IsOrientationOf G} :=
    ⟨fun ω _ ↦ ((orientationEquivBoolEdgeSet G).symm ω).2,
     fun _ _ _ _ h ↦ (orientationEquivBoolEdgeSet G).symm.injective (Subtype.ext h),
     fun D hD ↦ ⟨orientationEquivBoolEdgeSet G ⟨D, hD⟩, Set.mem_univ _,
       congrArg Subtype.val ((orientationEquivBoolEdgeSet G).symm_apply_apply ⟨D, hD⟩)⟩⟩
  rw [hpi_eq, hbij.map_uniformOn, uniformOrientationMeasure_def]

private lemma measurable_orientationEquivBoolEdgeSet_symm {V : Type*} (G : SimpleGraph V) :
    Measurable (fun ω : G.edgeSet → Bool ↦ ((orientationEquivBoolEdgeSet G).symm ω).1) := by
  classical
  refine measurable_comap_iff.mpr (measurable_pi_iff.mpr fun u ↦ measurable_pi_iff.mpr fun v ↦ ?_)
  dsimp only [Function.comp_def]
  by_cases huv : G.Adj u v
  · rw [show (fun ω : G.edgeSet → Bool ↦ ((orientationEquivBoolEdgeSet G).symm ω).1.Adj u v) =
        fun ω ↦ ω ⟨s(u, v), (G.mem_edgeSet).mpr huv⟩ = decide ((Quot.out s(u, v)).1 = u) from
      funext fun ω ↦ propext (orientationEquivBoolEdgeSet_symm_adj_iff G ω huv)]
    exact (Measurable.of_discrete :
      Measurable fun b : Bool ↦ b = decide ((Quot.out s(u, v)).1 = u)).comp
      (measurable_pi_apply (⟨s(u, v), (G.mem_edgeSet).mpr huv⟩ : G.edgeSet))
  · rw [show (fun ω : G.edgeSet → Bool ↦ ((orientationEquivBoolEdgeSet G).symm ω).1.Adj u v) =
        fun _ ↦ False from funext fun ω ↦ propext
      ⟨fun h ↦ huv (((orientationEquivBoolEdgeSet G).symm ω).2.adj_of_adj h), False.elim⟩]
    exact measurable_const

private lemma measurableSet_matchesPattern {V : Type*} (U : Finset V) (z : V) (a : V → Bool) :
    MeasurableSet {D : Digraph V | D.MatchesPattern U z a} := by
  have hset : {D : Digraph V | D.MatchesPattern U z a} =
      ⋂ u ∈ U, if a u then {D : Digraph V | D.Adj z u} else {D : Digraph V | D.Adj u z} := by
    ext D; simp only [Set.mem_ofPred_eq, Digraph.matchesPattern_iff, Set.mem_iInter]
    exact forall₂_congr fun u _ ↦ by cases a u <;> simp
  have hmeas_adj : ∀ x y : V, MeasurableSet {D : Digraph V | D.Adj x y} := fun x y ↦ by
    have hm : Measurable (fun D : Digraph V ↦ D.Adj x y) :=
      (measurable_pi_apply y).comp ((measurable_pi_apply x).comp (comap_measurable _))
    simpa using hm (MeasurableSet.singleton True)
  rw [hset]
  refine Finset.measurableSet_biInter U fun u _ ↦ ?_
  cases a u <;> [exact hmeas_adj u z; exact hmeas_adj z u]

private lemma measurable_matchesPattern_eval {V : Type*} (U : Finset V) (z : V) (a : V → Bool) :
    Measurable (fun D : Digraph V ↦
      @decide (D.MatchesPattern U z a) (Classical.propDecidable _)) := by
  rw [show (fun D : Digraph V ↦ @decide (D.MatchesPattern U z a) (Classical.propDecidable _)) =
      fun D ↦ @ite Bool (D.MatchesPattern U z a) (Classical.propDecidable _) true false from
    funext fun D ↦ by by_cases D.MatchesPattern U z a <;> simp]
  exact Measurable.ite (measurableSet_matchesPattern U z a) measurable_const measurable_const

/-- **Joint edge-orientation probability**: on a finite vertex type `V`, pairwise edge-distinct
adjacent pairs `(u i, v i)` (`i ∈ I`) are jointly oriented from `u i` to `v i` with probability
`2 ^ (-#I)` under `uniformOrientationMeasure G`. -/
theorem uniformOrientationMeasure_real_adj_orientation {V ι : Type*} [Finite V]
    {G : SimpleGraph V} (I : Finset ι) {u v : ι → V} (hadj : ∀ i ∈ I, G.Adj (u i) (v i))
    (hinj : Set.InjOn (fun i : ι ↦ s(u i, v i)) (I : Set ι)) :
    (uniformOrientationMeasure G).real {D : Digraph V | ∀ i ∈ I, D.Adj (u i) (v i)} =
      ((2 : ℝ) ^ #I)⁻¹ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (Digraph V) := fintypeDigraph V
  let hE : Fintype G.edgeSet := Subtype.fintype _
  have _ : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set Bool)) :=
    isProbabilityMeasure_uniformOn_bool
  -- Step 1: Collect the distinct target edges `S ⊆ G.edgeSet` and build the cylinder `target`.
  let ψ : (G.edgeSet → Bool) → Digraph V := fun ω ↦ ((orientationEquivBoolEdgeSet G).symm ω).1
  let S : Finset G.edgeSet :=
    I.attach.image fun x ↦ ⟨s(u x.1, v x.1), (G.mem_edgeSet).mpr (hadj x.1 x.2)⟩
  have hS_card : #S = #I := by
    rw [Finset.card_image_of_injOn, Finset.card_attach]
    exact fun x _ y _ hxy ↦ Subtype.ext
      (hinj (Finset.mem_coe.mpr x.2) (Finset.mem_coe.mpr y.2) (congrArg Subtype.val hxy))
  let target (e : G.edgeSet) : Set Bool :=
    if he : e ∈ S then {decide ((Quot.out s(u (Finset.mem_image.mp he).choose.1,
      v (Finset.mem_image.mp he).choose.1)).1 = u (Finset.mem_image.mp he).choose.1)}
    else Set.univ
  -- Step 2: Identify the preimage under `ψ` with `Set.univ.pi target` and evaluate `Measure.pi`.
  have hpre : ψ ⁻¹' {D : Digraph V | ∀ i ∈ I, D.Adj (u i) (v i)} = Set.univ.pi target := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
      true_implies, target]
    refine ⟨fun h e ↦ ?_, fun h i hi ↦ ?_⟩
    · by_cases he : e ∈ S
      · rw [dite_eq_left he, Set.mem_singleton_iff]
        set x := (Finset.mem_image.mp he).choose
        have hx_eq : (⟨s(u x.1, v x.1), (G.mem_edgeSet).mpr (hadj x.1 x.2)⟩ : G.edgeSet) = e :=
          (Finset.mem_image.mp he).choose_spec.2
        rw [← hx_eq, ← orientationEquivBoolEdgeSet_symm_adj_iff G ω (hadj x.1 x.2)]
        exact h x.1 x.2
      · rw [dite_eq_right he]; trivial
    · have he_mem : (⟨s(u i, v i), (G.mem_edgeSet).mpr (hadj i hi)⟩ : G.edgeSet) ∈ S :=
        Finset.mem_image_of_mem _ (Finset.mem_attach I ⟨i, hi⟩)
      have hω := h ⟨s(u i, v i), (G.mem_edgeSet).mpr (hadj i hi)⟩
      rw [dite_eq_left he_mem, Set.mem_singleton_iff, hinj
        (Finset.mem_coe.mpr (Finset.mem_image.mp he_mem).choose.2) (Finset.mem_coe.mpr hi)
        (congrArg Subtype.val (Finset.mem_image.mp he_mem).choose_spec.2)] at hω
      exact (orientationEquivBoolEdgeSet_symm_adj_iff G ω (hadj i hi)).mpr hω
  rw [uniformOrientationMeasure_eq_map_pi G hE, measureReal_def, Measure.map_apply
    (measurable_orientationEquivBoolEdgeSet_symm G) (Set.toFinite _).measurableSet,
    hpre, @Measure.pi_pi G.edgeSet (fun _ ↦ Bool) hE]
  have hprod : ∏ e : G.edgeSet, ProbabilityTheory.uniformOn (Set.univ : Set Bool) (target e) =
      ∏ _e ∈ S, (2 : ℝ≥0∞)⁻¹ := by
    rw [← Finset.prod_subset (Finset.subset_univ S)]
    · exact Finset.prod_congr rfl fun e he ↦ by
        dsimp only [target]; rw [dite_eq_left he]; exact uniformOn_bool_singleton _
    · intro e _ he; dsimp only [target]; rw [dite_eq_right he]; exact measure_univ
  rw [hprod, Finset.prod_const, hS_card, ENNReal.toReal_pow, ENNReal.toReal_inv, inv_pow]; norm_cast

/-- Under `uniformOrientationMeasure G`, if every `u ∈ U` is adjacent to `z` in `G`, then
`D.MatchesPattern U z a` holds with probability `2 ^ (-#U)`. -/
theorem uniformOrientationMeasure_real_matchesPattern {V : Type*} [Finite V] {G : SimpleGraph V}
    (U : Finset V) (z : V) (hadj : ∀ u ∈ U, G.Adj u z) (a : V → Bool) :
    (uniformOrientationMeasure G).real {D : Digraph V | D.MatchesPattern U z a} =
      ((2 : ℝ) ^ #U)⁻¹ := by
  let u₀ : V → V := fun x ↦ if a x then z else x
  let v₀ : V → V := fun x ↦ if a x then x else z
  have hadj₀ : ∀ x ∈ U, G.Adj (u₀ x) (v₀ x) := fun x hx ↦ by
    dsimp only [u₀, v₀]; cases ha : a x
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hadj x hx
    · simp only [↓reduceIte]; exact (hadj x hx).symm
  have hinj₀ : Set.InjOn (fun x : V ↦ s(u₀ x, v₀ x)) (U : Set V) := fun x hx y _ hxy ↦ by
    have hzx : s(u₀ x, v₀ x) = s(z, x) := by cases ha : a x <;> simp [u₀, v₀, ha, Sym2.eq_swap]
    have hzy : s(u₀ y, v₀ y) = s(z, y) := by cases ha : a y <;> simp [u₀, v₀, ha, Sym2.eq_swap]
    dsimp only at hxy; rw [hzx, hzy] at hxy
    rcases Sym2.eq_iff.mp hxy with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2
    · exact (G.ne_of_adj (hadj x (Finset.mem_coe.mp hx)) h2).elim
  rw [show {D : Digraph V | D.MatchesPattern U z a} =
      {D : Digraph V | ∀ x ∈ U, D.Adj (u₀ x) (v₀ x)} from by
    ext D; simp only [Set.mem_ofPred_eq, Digraph.matchesPattern_iff]
    exact forall₂_congr fun x _ ↦ by cases ha : a x <;> simp [u₀, v₀, ha]]
  exact uniformOrientationMeasure_real_adj_orientation U hadj₀ hinj₀

/-- **Mutual independence of pattern matching on disjoint edge stars**: if for each `r : κ`,
every `u ∈ U r` is adjacent to `z r` in `G` and the edge stars `{s(u, z r) | u ∈ U r}` are
pairwise disjoint across `r`, then the pattern-match indicators `D ↦ decide (D.MatchesPattern ...)`
are mutually independent under `uniformOrientationMeasure G`. -/
theorem iIndepFun_matchesPattern_of_disjoint_edges {V κ : Type*} [Finite V] [Finite κ]
    {G : SimpleGraph V} (U : κ → Finset V) (z : κ → V) (a : κ → V → Bool)
    (hadj : ∀ r, ∀ u ∈ U r, G.Adj u (z r))
    (hdisj : ∀ ⦃r₁ r₂⦄, r₁ ≠ r₂ → ∀ u₁ ∈ U r₁, ∀ u₂ ∈ U r₂, s(u₁, z r₁) ≠ s(u₂, z r₂)) :
    iIndepFun (fun r (D : Digraph V) ↦
      @decide (D.MatchesPattern (U r) (z r) (a r)) (Classical.propDecidable _))
      (uniformOrientationMeasure G) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype κ := Fintype.ofFinite κ
  let hE : Fintype G.edgeSet := Subtype.fintype _
  have _ : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set Bool)) :=
    isProbabilityMeasure_uniformOn_bool
  -- Step 1: Partition `G.edgeSet` into disjoint star blocks `B r` and define evaluators `g r`.
  let ψ : (G.edgeSet → Bool) → Digraph V := fun ω ↦ ((orientationEquivBoolEdgeSet G).symm ω).1
  have hψ_meas : Measurable ψ := measurable_orientationEquivBoolEdgeSet_symm G
  let B : κ → Finset G.edgeSet := fun r ↦
    (U r).attach.image fun u ↦ ⟨s(u.1, z r), (G.mem_edgeSet).mpr (hadj r u.1 u.2)⟩
  have hB_disj : Pairwise fun r₁ r₂ ↦ Disjoint (B r₁) (B r₂) := fun r₁ r₂ hne ↦
    Finset.disjoint_left.mpr fun e he1 he2 ↦ by
      obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨u₂, _, he2'⟩ := Finset.mem_image.mp he2
      exact hdisj hne u₁.1 u₁.2 u₂.1 u₂.2 (congrArg Subtype.val he2').symm
  let g : ∀ r : κ, (↥(B r) → Bool) → Bool := fun r η ↦
    @decide (∀ u : ↥(U r), η ⟨⟨s(u.1, z r), (G.mem_edgeSet).mpr (hadj r u.1 u.2)⟩,
      Finset.mem_image_of_mem _ (Finset.mem_attach (U r) u)⟩ =
        decide ((Quot.out s(u.1, z r)).1 = if a r u.1 then z r else u.1))
      (Classical.propDecidable _)
  have hg_indep := iIndepFun_blocks_pi
    (ProbabilityTheory.uniformOn (Set.univ : Set Bool)) hB_disj g (fun _ ↦ measurable_of_finite _)
  -- Step 2: Identify each block evaluator `g r` with the `MatchesPattern` indicator along `ψ`.
  have hg_eq (r : κ) (ω : G.edgeSet → Bool) : g r (fun e : ↥(B r) ↦ ω e.1) =
      @decide ((ψ ω).MatchesPattern (U r) (z r) (a r)) (Classical.propDecidable _) := by
    simp only [g, decide_eq_decide, Digraph.matchesPattern_iff]
    have hstep (u : V) (hu : u ∈ U r) : ω ⟨s(u, z r), (G.mem_edgeSet).mpr (hadj r u hu)⟩ =
          decide ((Quot.out s(u, z r)).1 = if a r u then z r else u) ↔
        (if a r u then (ψ ω).Adj (z r) u else (ψ ω).Adj u (z r)) := by
      have hadj_ux : G.Adj (if a r u then z r else u) (if a r u then u else z r) := by
        cases a r u <;> [exact hadj r u hu; exact (hadj r u hu).symm]
      have hs_eq : s(if a r u then z r else u, if a r u then u else z r) = s(u, z r) := by
        cases a r u <;> simp [Sym2.eq_swap]
      have hedge : (⟨s(if a r u then z r else u, if a r u then u else z r),
          (G.mem_edgeSet).mpr hadj_ux⟩ : G.edgeSet) =
          ⟨s(u, z r), (G.mem_edgeSet).mpr (hadj r u hu)⟩ := Subtype.ext hs_eq
      have hiff := orientationEquivBoolEdgeSet_symm_adj_iff G ω hadj_ux; rw [hedge, hs_eq] at hiff
      cases ha : a r u <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] at hiff ⊢ <;>
        exact hiff.symm
    exact ⟨fun h u hu ↦ (hstep u hu).mp (h ⟨u, hu⟩), fun h ⟨u, hu⟩ ↦ (hstep u hu).mpr (h u hu)⟩
  rw [show (fun r ω ↦ g r (fun e : ↥(B r) ↦ ω e.1)) = fun r ω ↦
      @decide ((ψ ω).MatchesPattern (U r) (z r) (a r)) (Classical.propDecidable _) from
    funext fun r ↦ funext (hg_eq r)] at hg_indep
  -- Step 3: Push independence forward to `uniformOrientationMeasure G`.
  let F : κ → Digraph V → Bool := fun r D ↦
    @decide (D.MatchesPattern (U r) (z r) (a r)) (Classical.propDecidable _)
  have hF_meas : ∀ r, Measurable (F r) := fun r ↦ measurable_matchesPattern_eval (U r) (z r) (a r)
  rw [iIndepFun_iff_map_fun_eq_pi_map fun r ↦ (hF_meas r).aemeasurable,
    uniformOrientationMeasure_eq_map_pi G hE,
    Measure.map_map (measurable_pi_iff.mpr hF_meas) hψ_meas]
  have hpi_map := (iIndepFun_iff_map_fun_eq_pi_map fun r ↦
    ((hF_meas r).comp hψ_meas).aemeasurable).mp hg_indep
  rw [show (fun x r ↦
        @decide (x.MatchesPattern (U r) (z r) (a r)) (Classical.propDecidable _)) ∘ ψ =
      fun ω r ↦ (F r ∘ ψ) ω from rfl, hpi_map]
  congr 1; funext r; rw [Measure.map_map (hF_meas r) hψ_meas]

/-- On disjoint edge stars of size `t`, the event that none of the vertices `z r` matches `a r`
on `U r` has exact probability `(1 - 2 ^ (-t)) ^ Nat.card κ`. -/
theorem uniformOrientationMeasure_real_forall_not_matchesPattern_of_disjoint_edges
    {V κ : Type*} [Finite V] [Finite κ] {G : SimpleGraph V} (U : κ → Finset V) (z : κ → V)
    (a : κ → V → Bool) {t : ℕ} (hcard : ∀ r, #(U r) = t)
    (hadj : ∀ r, ∀ u ∈ U r, G.Adj u (z r))
    (hdisj : ∀ ⦃r₁ r₂⦄, r₁ ≠ r₂ → ∀ u₁ ∈ U r₁, ∀ u₂ ∈ U r₂, s(u₁, z r₁) ≠ s(u₂, z r₂)) :
    (uniformOrientationMeasure G).real
        {D : Digraph V | ∀ r : κ, ¬ D.MatchesPattern (U r) (z r) (a r)} =
      (1 - ((2 : ℝ) ^ t)⁻¹) ^ Nat.card κ := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let P := uniformOrientationMeasure G
  let F : κ → Digraph V → Bool := fun r D ↦
    @decide (D.MatchesPattern (U r) (z r) (a r)) (Classical.propDecidable _)
  have hindep : iIndepFun F P := iIndepFun_matchesPattern_of_disjoint_edges U z a hadj hdisj
  have hS_eq : {D : Digraph V | ∀ r : κ, ¬ D.MatchesPattern (U r) (z r) (a r)} =
      ⋂ r ∈ (Finset.univ : Finset κ), F r ⁻¹' {false} := by ext D; simp [F]
  rw [hS_eq, measureReal_def,
    hindep.measure_inter_preimage_eq_mul Finset.univ (fun _ _ ↦ MeasurableSet.singleton false),
    ENNReal.toReal_prod]
  have hterm : ∀ r : κ, (P (F r ⁻¹' {false})).toReal = 1 - ((2 : ℝ) ^ t)⁻¹ := fun r ↦ by
    have hcomp : F r ⁻¹' {false} = ({D : Digraph V | D.MatchesPattern (U r) (z r) (a r)})ᶜ := by
      ext D; simp [F]
    rw [hcomp, ← measureReal_def,
      probReal_compl_eq_one_sub (measurableSet_matchesPattern (U r) (z r) (a r)),
      uniformOrientationMeasure_real_matchesPattern (U r) (z r) (hadj r) (a r), hcard r]
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]

end UniformOrientationMeasure

end SimpleGraph

namespace Digraph

/-! ### 2. Pattern-Match Counts and Binomial Chernoff Bounds in `uniformTournamentMeasure` -/

section PatternMatchCount

/-- The number of vertices `z : V` matching the orientation pattern `a : V → Bool` on
`U : Finset V` in `D : Digraph V`. -/
@[expose]
noncomputable def patternMatchCount {V : Type*} (D : Digraph V) (U : Finset V) (a : V → Bool) : ℕ :=
  {z : V | D.MatchesPattern U z a}.ncard

/-- Definitional expansion of `PaperLib.Digraph.patternMatchCount`. -/
lemma patternMatchCount_def {V : Type*} (D : Digraph V) (U : Finset V) (a : V → Bool) :
    patternMatchCount D U a = {z : V | D.MatchesPattern U z a}.ncard := rfl

/-- On finite vertex types with decidable adjacency, `patternMatchCount` equals the filtered
finset cardinality. -/
theorem patternMatchCount_eq_card_filter {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] (U : Finset V) (a : V → Bool) :
    patternMatchCount D U a = #{z : V | D.MatchesPattern U z a} := by
  rw [patternMatchCount_def, ← Set.ncard_coe_finset, Finset.coe_filter]
  simp only [Finset.mem_univ, true_and]

/-- On finite vertex types, `D.IsComprehensive k t` holds if and only if
`t ≤ patternMatchCount D U a` for every `k`-subset `U` and pattern `a`. -/
theorem isComprehensive_iff_patternMatchCount {V : Type*} [Finite V] {D : Digraph V} {k t : ℕ} :
    D.IsComprehensive k t ↔
      ∀ U : Finset V, #U = k → ∀ a : V → Bool, t ≤ patternMatchCount D U a := by
  rw [isComprehensive_iff_ncard]; rfl

/-- Every vertex matches the empty pattern on `∅`, so
`patternMatchCount D ∅ a = Fintype.card V`. -/
@[simp]
theorem patternMatchCount_empty {V : Type*} [Fintype V] (D : Digraph V) (a : V → Bool) :
    patternMatchCount D ∅ a = Fintype.card V := by
  classical
  rw [patternMatchCount_eq_card_filter]
  have h : Finset.univ.filter (fun z : V ↦ D.MatchesPattern ∅ z a) = Finset.univ := by
    ext z; simp [matchesPattern_iff]
  rw [h, Finset.card_univ]

/-- `patternMatchCount` depends only on the restriction of `a` to `U`. -/
theorem patternMatchCount_congr {V : Type*} (D : Digraph V) {U : Finset V} {a₁ a₂ : V → Bool}
    (h : ∀ u ∈ U, a₁ u = a₂ u) :
    patternMatchCount D U a₁ = patternMatchCount D U a₂ := by
  simp only [patternMatchCount_def]; congr 2; ext z; simp only [matchesPattern_iff]
  exact forall₂_congr fun u hu ↦ by rw [h u hu]

private lemma patternMatchCount_eq_sum_compl_of_isLoopless {V : Type*} [Fintype V]
    [DecidableEq V] {D : Digraph V} (hD : D.IsLoopless) (U : Finset V) (a : V → Bool) :
    patternMatchCount D U a =
      ∑ z : ↥Uᶜ, @ite ℕ (D.MatchesPattern U z.1 a) (Classical.propDecidable _) 1 0 := by
  classical
  rw [patternMatchCount_eq_card_filter, Finset.card_filter]
  have hsub : (∑ z ∈ (Finset.univ : Finset V),
        @ite ℕ (D.MatchesPattern U z a) (Classical.propDecidable _) 1 0) =
      ∑ z ∈ Uᶜ, @ite ℕ (D.MatchesPattern U z a) (Classical.propDecidable _) 1 0 := by
    refine (Finset.sum_subset (Finset.subset_univ Uᶜ) fun z _ hz ↦ ?_).symm
    rw [Finset.mem_compl, not_not] at hz
    exact ite_eq_right fun hm ↦ (hm.notMem_of_isLoopless hD hz).elim
  convert hsub.trans (Finset.sum_coe_sort Uᶜ fun z ↦
    @ite ℕ (D.MatchesPattern U z a) (Classical.propDecidable _) 1 0).symm

/-- **Binomial law of pattern-match counts**: in `uniformTournamentMeasure V` on a finite type `V`,
for any `U : Finset V` and `a : V → Bool`, `D ↦ patternMatchCount D U a` has distribution
`Bin(Fintype.card V - #U, 2^{-#U})`. -/
theorem hasLaw_patternMatchCount_uniformTournamentMeasure {V : Type*} [Fintype V]
    (U : Finset V) (a : V → Bool) :
    HasLaw (fun D : Digraph V ↦ patternMatchCount D U a)
      Bin(Fintype.card V - #U,
        ⟨((2 : ℝ) ^ #U)⁻¹, by positivity,
          inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩)
      (uniformTournamentMeasure V) := by
  classical
  let _ : Fintype (Digraph V) := fintypeDigraph V
  let P := uniformTournamentMeasure V
  let p : unitInterval :=
    ⟨((2 : ℝ) ^ #U)⁻¹, by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩
  let κ := ↥Uᶜ
  let Z : κ → Digraph V → ℕ := fun z D ↦
    @ite ℕ (D.MatchesPattern U z.1 a) (Classical.propDecidable _) 1 0
  -- Step 1: Establish mutual independence of candidate-vertex match indicators `Z r` over `Uᶜ`.
  have htop_adj : ∀ r : κ, ∀ u ∈ U, (⊤ : SimpleGraph V).Adj u r.1 := fun r u hu heq ↦
    (Finset.mem_compl.mp r.2) (heq ▸ hu)
  have htop_disj : ∀ ⦃r₁ r₂ : κ⦄, r₁ ≠ r₂ → ∀ u₁ ∈ U, ∀ u₂ ∈ U, s(u₁, r₁.1) ≠ s(u₂, r₂.1) := by
    intro r₁ r₂ hne u₁ hu₁ u₂ _ hs
    rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hne (Subtype.ext h2)
    · exact (Finset.mem_compl.mp r₂.2) (h1 ▸ hu₁)
  have hindep_bool := SimpleGraph.iIndepFun_matchesPattern_of_disjoint_edges
    (G := (⊤ : SimpleGraph V)) (fun _ : κ ↦ U) (fun r : κ ↦ r.1) (fun _ : κ ↦ a)
    htop_adj htop_disj
  rw [SimpleGraph.uniformOrientationMeasure_top V] at hindep_bool
  have hindep_Z : iIndepFun Z P := by
    rw [show Z = fun r ↦ (fun b : Bool ↦ if b then (1 : ℕ) else 0) ∘
        (fun D : Digraph V ↦ @decide (D.MatchesPattern U r.1 a) (Classical.propDecidable _)) from
      funext fun r ↦ funext fun D ↦ by by_cases D.MatchesPattern U r.1 a <;> simp [Z]]
    exact hindep_bool.comp (fun _ b ↦ if b then (1 : ℕ) else 0) (fun _ ↦ measurable_of_finite _)
  -- Step 2: Verify each indicator `Z r` has law `Ber(1, 0, p)`.
  have hlaw_Z : ∀ r : κ, HasLaw (Z r) Ber((1 : ℕ), 0, p) P := fun r ↦ by
    refine ⟨measurable_of_finite (Z r) |>.aemeasurable, Measure.ext_of_singleton fun k ↦ ?_⟩
    rw [Measure.map_apply (measurable_of_finite (Z r)) (measurableSet_singleton k)]
    have hprob_match : P.real {D : Digraph V | D.MatchesPattern U r.1 a} = (p : ℝ) := by
      dsimp only [P]; rw [← SimpleGraph.uniformOrientationMeasure_top V]
      exact SimpleGraph.uniformOrientationMeasure_real_matchesPattern U r.1 (htop_adj r) a
    rcases k with _ | _ | k
    · have hpre : Z r ⁻¹' {0} = ({D : Digraph V | D.MatchesPattern U r.1 a})ᶜ := by
        ext D; by_cases D.MatchesPattern U r.1 a <;> simp [Z]
      rw [hpre, ← ofReal_measureReal,
        probReal_compl_eq_one_sub (SimpleGraph.measurableSet_matchesPattern U r.1 a), hprob_match,
        bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton 0) (by simp) rfl]
      exact ENNReal.ofReal_eq_coe_nnreal (unitInterval.symm p).2.1
    · have hpre : Z r ⁻¹' {1} = {D : Digraph V | D.MatchesPattern U r.1 a} := by
        ext D; by_cases D.MatchesPattern U r.1 a <;> simp [Z]
      rw [hpre, ← ofReal_measureReal, hprob_match,
        bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton 1) rfl (by simp)]
      exact ENNReal.ofReal_eq_coe_nnreal p.2.1
    · have hpre : Z r ⁻¹' {k + 2} = ∅ := by
        ext D; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, Z]
        split_ifs <;> simp
      rw [hpre, measure_empty, bernoulliMeasure_apply_of_notMem_of_notMem p
        (measurableSet_singleton (k + 2)) (by simp) (by simp)]
  -- Step 3: Sum the independent Bernoulli indicators and identify `patternMatchCount` a.e.
  have hsum_law := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep_Z hlaw_Z
  rw [Fintype.card_coe, Finset.card_compl] at hsum_law
  refine hsum_law.congr ?_
  have hae_orient : ∀ᵐ D ∂P, D.IsOrientationOf (⊤ : SimpleGraph V) := by
    dsimp only [P]; rw [← SimpleGraph.uniformOrientationMeasure_top V]
    exact SimpleGraph.ae_isOrientationOf_uniformOrientationMeasure (⊤ : SimpleGraph V)
  filter_upwards [hae_orient] with D hD
  dsimp only [Z]; exact patternMatchCount_eq_sum_compl_of_isLoopless hD.isOriented.isLoopless U a

/-- Universal quadratic lower-tail multiplicative Chernoff bound for `patternMatchCount` under
`uniformTournamentMeasure V` (`0 ≤ δ`). -/
theorem uniformTournamentMeasure_real_patternMatchCount_le_one_sub_mul_le_exp {V : Type*}
    [Fintype V] (U : Finset V) (a : V → Bool) {δ : ℝ} (hδ : 0 ≤ δ) :
    (uniformTournamentMeasure V).real
        {D : Digraph V | (patternMatchCount D U a : ℝ) ≤
          (1 - δ) * (((Fintype.card V - #U : ℕ) : ℝ) / (2 : ℝ) ^ #U)} ≤
      Real.exp (-(((Fintype.card V - #U : ℕ) : ℝ) / (2 : ℝ) ^ #U) * δ ^ 2 / 2) := by
  have hch := measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial
    (hasLaw_patternMatchCount_uniformTournamentMeasure U a) hδ
  have hμ : ((⟨((2 : ℝ) ^ #U)⁻¹, by positivity,
      inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩ : unitInterval) : ℝ) *
      ((Fintype.card V - #U : ℕ) : ℝ) = ((Fintype.card V - #U : ℕ) : ℝ) / (2 : ℝ) ^ #U := by
    simp [div_eq_mul_inv, mul_comm]
  simpa only [hμ] using hch

/-- Multiplicative lower-tail Chernoff bound for `{D | patternMatchCount D U a < t}` under
`uniformTournamentMeasure V` when `0 < μ` and `(t : ℝ) ≤ μ`. -/
theorem uniformTournamentMeasure_real_patternMatchCount_lt_le_exp {V : Type*} [Fintype V]
    (U : Finset V) (a : V → Bool) {t : ℕ}
    (ht : (t : ℝ) ≤ ((Fintype.card V - #U : ℕ) : ℝ) / (2 : ℝ) ^ #U)
    (hμ : 0 < ((Fintype.card V - #U : ℕ) : ℝ) / (2 : ℝ) ^ #U) :
    (uniformTournamentMeasure V).real {D : Digraph V | patternMatchCount D U a < t} ≤
      Real.exp ((t : ℝ) - (((Fintype.card V - #U : ℕ) : ℝ) / (2 : ℝ) ^ #U) / 2 -
        (t : ℝ) ^ 2 / (2 * (((Fintype.card V - #U : ℕ) : ℝ) / (2 : ℝ) ^ #U))) := by
  set μ : ℝ := ((Fintype.card V - #U : ℕ) : ℝ) / (2 : ℝ) ^ #U
  let δ : ℝ := 1 - (t : ℝ) / μ
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr ((div_le_one hμ).mpr ht)
  have h1d : (1 - δ) * μ = (t : ℝ) := by dsimp [δ]; field_simp [hμ.ne']; ring
  have hexp : -μ * δ ^ 2 / 2 = (t : ℝ) - μ / 2 - (t : ℝ) ^ 2 / (2 * μ) := by
    dsimp [δ]; field_simp [hμ.ne']; ring
  calc (uniformTournamentMeasure V).real {D : Digraph V | patternMatchCount D U a < t}
      ≤ (uniformTournamentMeasure V).real
          {D : Digraph V | (patternMatchCount D U a : ℝ) ≤ (1 - δ) * μ} :=
        measureReal_mono fun D hD ↦ by rw [h1d]; exact ((Nat.cast_lt (α := ℝ)).mpr hD).le
    _ ≤ Real.exp (-μ * δ ^ 2 / 2) :=
        uniformTournamentMeasure_real_patternMatchCount_le_one_sub_mul_le_exp U a hδ0
    _ = Real.exp ((t : ℝ) - μ / 2 - (t : ℝ) ^ 2 / (2 * μ)) := by rw [hexp]

end PatternMatchCount

/-! ### 3. Concrete Probability Sanity Example -/

-- Non-vacuity and concrete probability sanity example on `Fin 3` and `Fin 2 × Fin 2`.
example :
    Nontrivial (Fin 3) ∧ Nontrivial (Digraph (Fin 3)) ∧ Nontrivial (Fin 2 × Fin 2) ∧
      Nat.card {D : Digraph (Fin 3) // D.IsOrientationOf (⊤ : SimpleGraph (Fin 3))} = 8 ∧
      (uniformTournamentMeasure (Fin 3)).real
        {D : Digraph (Fin 3) | D.MatchesPattern {0, 1} 2 (fun _ ↦ true)} = 1 / 4 ∧
      HasLaw (fun D : Digraph (Fin 3) ↦ patternMatchCount D {0, 1} (fun _ ↦ true))
        Bin(1, ⟨1 / 4, by norm_num, by norm_num⟩) (uniformTournamentMeasure (Fin 3)) ∧
      Nat.card {K : Digraph (Fin 2 × Fin 2) //
        K.IsOrientationOf (completeEquipartiteGraph 2 2)} = 16 ∧
      (SimpleGraph.uniformOrientationMeasure (completeEquipartiteGraph 2 2)).real
        {cycleFourEquipartite} = 1 / 16 ∧
      (SimpleGraph.uniformOrientationMeasure (completeEquipartiteGraph 2 2)).real
        {(⊤ : Digraph (Fin 2 × Fin 2))} = 0 ∧
      patternMatchCount cycTournamentFinThree ∅ (fun _ ↦ true) = 3 := by
  have hed_top : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
    rw [← (⊤ : SimpleGraph (Fin 3)).coe_edgeFinset, Set.ncard_coe_finset,
      card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; norm_num
  have hlaw : HasLaw (fun D : Digraph (Fin 3) ↦ patternMatchCount D {0, 1} (fun _ ↦ true))
      Bin(1, ⟨1 / 4, by norm_num, by norm_num⟩) (uniformTournamentMeasure (Fin 3)) := by
    have h := hasLaw_patternMatchCount_uniformTournamentMeasure (V := Fin 3) {0, 1} (fun _ ↦ true)
    have hcard : Fintype.card (Fin 3) - #({0, 1} : Finset (Fin 3)) = 1 := by decide
    have hp : (⟨((2 : ℝ) ^ #({0, 1} : Finset (Fin 3)))⁻¹, by positivity,
        inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩ : unitInterval) =
        ⟨1 / 4, by norm_num, by norm_num⟩ :=
      Subtype.ext (by rw [show #({0, 1} : Finset (Fin 3)) = 2 by decide]; norm_num)
    rwa [hcard, hp] at h
  have hed_k22 : (completeEquipartiteGraph 2 2).edgeSet.ncard = 4 := by
    have hfin : #(completeEquipartiteGraph 2 2).edgeFinset = 4 := by decide
    rw [← (completeEquipartiteGraph 2 2).coe_edgeFinset, Set.ncard_coe_finset, hfin]
  have hnot_orient_top :
      ¬ (⊤ : Digraph (Fin 2 × Fin 2)).IsOrientationOf (completeEquipartiteGraph 2 2) := fun h ↦
    h.isOriented.isLoopless.not_adj_self ((0, 0) : Fin 2 × Fin 2) trivial
  refine ⟨inferInstance, inferInstance, inferInstance,
    by rw [SimpleGraph.natCard_isOrientationOf, hed_top]; norm_num,
    by rw [← SimpleGraph.uniformOrientationMeasure_top (Fin 3),
        SimpleGraph.uniformOrientationMeasure_real_matchesPattern {0, 1} 2 (fun u hu ↦ by
          rcases Finset.mem_insert.mp hu with rfl | hu
          · decide
          · rw [Finset.mem_singleton.mp hu]; decide) (fun _ ↦ true)]; norm_num,
    hlaw,
    by rw [SimpleGraph.natCard_isOrientationOf, hed_k22]; norm_num,
    by rw [SimpleGraph.uniformOrientationMeasure_real_singleton_of_isOrientationOf
        isOrientationOf_cycleFourEquipartite, hed_k22]; norm_num,
    SimpleGraph.uniformOrientationMeasure_real_singleton_of_not_isOrientationOf hnot_orient_top,
    by rw [patternMatchCount_empty, Fintype.card_fin]⟩

end Digraph

end PaperLib
