/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import PaperLib.Probability.Combinatorics.ConfigurationModel.Concentration

import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Clique Factors, Threshold Polynomial Roots, and Random Clique-Factor Perturbation

This module develops the combinatorial, measure-theoretic, and analytic foundations for random
clique-factor perturbations of finite simple graphs, together with the sharp minimum-degree
Hamiltonicity threshold conjecture of Alberto Espuny Díaz and António Girão (Conjecture 6.2):

1. **Clique factors (`SimpleGraph.IsCliqueFactor`)**: an `r`-clique factor (`K_r`-factor) on `V` is
   a simple graph with `1 ≤ r` whose connected components each have support of cardinality `r`
   forming a clique. Every `r`-clique factor is `(r - 1)`-regular, satisfies
   `G.Adj u v ↔ u ≠ v ∧ G.connectedComponentMk u = G.connectedComponentMk v`, forces
   `r ∣ Fintype.card V` on finite vertex types, is invariant under graph isomorphism, specializes at
   `r = 1` to `G = ⊥`, and specializes at `r = 2` on finite vertex types to `1`-regular graphs
   `prescribedDegreeSet (fun _ ↦ 1)`.
2. **Clique-factor space and uniform measure (`SimpleGraph.cliqueFactorSet`,
   `SimpleGraph.uniformCliqueFactorMeasure`)**: the set of `r`-clique factors on `V`, its
   nonemptiness criterion `1 ≤ r ∧ r ∣ Fintype.card V`, the uniform probability measure
   `ProbabilityTheory.uniformOn (cliqueFactorSet V r)`, and its exact agreement at `r = 2` with
   `uniformPrescribedDegreeMeasure (fun _ : V ↦ 1)` and `(uniformPairingMeasure V).map
   involutionGraph`.
3. **Threshold polynomial root (`SimpleGraph.cliqueFactorThresholdRoot`)**: for `1 ≤ r`, the
   polynomial `x ^ r + r * x - 1` has a unique positive real root `α^*(r)` satisfying
   `0 < α^*(r) < 1 / r`, strict monotonicity `StrictAntiOn` on `[1, ∞)`, `α^*(r) < 1 / 2` for
   `2 ≤ r`, `α^*(1) = 1 / 2`, and `α^*(2) = √2 - 1`.
4. **Clique-factor perturbation conjecture (`SimpleGraph.CliqueFactorPerturbationConjecture`)**:
   Conjecture 6.2 of Espuny Díaz and Girão for `2 ≤ r`, conditional corollaries, and the
   unconditional `r = 1` Dirac threshold theorem `SimpleGraph.cliqueFactorPerturbationAt_one`.

## Main definitions

- `SimpleGraph.IsCliqueFactor`: `r`-clique factor predicate on `SimpleGraph V`.
- `SimpleGraph.cliqueFactorSet`, `SimpleGraph.uniformCliqueFactorMeasure`: the set of `r`-clique
  factors on `V` and its uniform probability measure.
- `SimpleGraph.cliqueFactorThresholdRoot`: the unique positive real root `α^*(r)` of
  `x ^ r + r * x - 1 = 0` for `1 ≤ r` (and `0` for `r = 0`).
- `SimpleGraph.CliqueFactorPerturbationAt`, `SimpleGraph.CliqueFactorPerturbationConjecture`: the
  sharp minimum-degree threshold property at clique size `r` and the Espuny Díaz–Girão conjecture
  for `2 ≤ r`.

## Main results

- `SimpleGraph.isCliqueFactor_iff`, `SimpleGraph.IsCliqueFactor.one_le`,
  `SimpleGraph.IsCliqueFactor.ncard_supp`, `SimpleGraph.IsCliqueFactor.isClique_supp`,
  `SimpleGraph.IsCliqueFactor.adj_iff_connectedComponent_eq`,
  `SimpleGraph.IsCliqueFactor.ncard_neighborSet`, `SimpleGraph.IsCliqueFactor.degree_eq`,
  `SimpleGraph.IsCliqueFactor.dvd_card`, `SimpleGraph.Iso.isCliqueFactor_iff`,
  `SimpleGraph.isCliqueFactor_one_iff`, `SimpleGraph.isCliqueFactor_two_iff`.
- `SimpleGraph.cliqueFactorSet_two_eq`, `SimpleGraph.cliqueFactorSet_nonempty_iff`,
  `SimpleGraph.isProbabilityMeasure_uniformCliqueFactorMeasure`,
  `SimpleGraph.uniformCliqueFactorMeasure_two_eq`,
  `SimpleGraph.map_involutionGraph_uniformPairingMeasure_two`.
- `SimpleGraph.existsUnique_pos_root_cliqueFactorPoly`,
  `SimpleGraph.cliqueFactorThresholdRoot_pos`, `SimpleGraph.cliqueFactorThresholdRoot_spec`,
  `SimpleGraph.eq_cliqueFactorThresholdRoot_of_pos_of_eq_zero`,
  `SimpleGraph.cliqueFactorThresholdRoot_lt_inv`, `SimpleGraph.cliqueFactorThresholdRoot_le_inv`,
  `SimpleGraph.strictAntiOn_cliqueFactorThresholdRoot`,
  `SimpleGraph.cliqueFactorThresholdRoot_lt_half`, `SimpleGraph.cliqueFactorThresholdRoot_one`,
  `SimpleGraph.cliqueFactorThresholdRoot_two`.
- `SimpleGraph.CliqueFactorPerturbationConjecture.tendsto_isHamiltonian`,
  `SimpleGraph.CliqueFactorPerturbationConjecture.exists_not_tendsto_isHamiltonian`,
  `SimpleGraph.CliqueFactorPerturbationConjecture.tendsto_isHamiltonian_two`,
  `SimpleGraph.cliqueFactorPerturbationAt_one`.

## References

* Alberto Espuny Díaz and António Girão, *Hamiltonicity of graphs perturbed by a random regular
  graph*, Random Structures & Algorithms **62** (2023), 857–886.
-/

public section

namespace SimpleGraph

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Finset Topology

/-! ### 1. Clique factors (`SimpleGraph.IsCliqueFactor`) -/

section CliqueFactor

/-- A simple graph `G` on `V` is an *`r`-clique factor* (or *`K_r`-factor*) if `1 ≤ r` and every
connected component of `G` has support of finite cardinality `r` forming a clique in `G`. -/
@[expose] def IsCliqueFactor {V : Type*} (r : ℕ) (G : SimpleGraph V) : Prop :=
  1 ≤ r ∧ ∀ C : G.ConnectedComponent, C.supp.ncard = r ∧ G.IsClique C.supp

/-- Definitional equality for `SimpleGraph.IsCliqueFactor`. -/
theorem isCliqueFactor_def {V : Type*} (r : ℕ) (G : SimpleGraph V) :
    G.IsCliqueFactor r =
      (1 ≤ r ∧ ∀ C : G.ConnectedComponent, C.supp.ncard = r ∧ G.IsClique C.supp) :=
  rfl

theorem isCliqueFactor_iff {V : Type*} {r : ℕ} {G : SimpleGraph V} :
    G.IsCliqueFactor r ↔
      1 ≤ r ∧ ∀ C : G.ConnectedComponent, C.supp.ncard = r ∧ G.IsClique C.supp :=
  Iff.rfl

/-- An `r`-clique factor satisfies `1 ≤ r`. -/
theorem IsCliqueFactor.one_le {V : Type*} {r : ℕ} {G : SimpleGraph V}
    (hG : G.IsCliqueFactor r) : 1 ≤ r := hG.1

/-- An `r`-clique factor has positive clique size `0 < r`. -/
theorem IsCliqueFactor.pos {V : Type*} {r : ℕ} {G : SimpleGraph V}
    (hG : G.IsCliqueFactor r) : 0 < r := hG.1

/-- Every connected component of an `r`-clique factor has vertex support of cardinality `r`. -/
theorem IsCliqueFactor.ncard_supp {V : Type*} {r : ℕ} {G : SimpleGraph V}
    (hG : G.IsCliqueFactor r) (C : G.ConnectedComponent) : C.supp.ncard = r := (hG.2 C).1

/-- Every connected component of an `r`-clique factor induces a clique on its support. -/
theorem IsCliqueFactor.isClique_supp {V : Type*} {r : ℕ} {G : SimpleGraph V}
    (hG : G.IsCliqueFactor r) (C : G.ConnectedComponent) : G.IsClique C.supp := (hG.2 C).2

/-- Every connected component of an `r`-clique factor has finite vertex support. -/
theorem IsCliqueFactor.finite_supp {V : Type*} {r : ℕ} {G : SimpleGraph V}
    (hG : G.IsCliqueFactor r) (C : G.ConnectedComponent) : C.supp.Finite :=
  Set.finite_of_ncard_pos (by rw [hG.ncard_supp C]; exact hG.pos)

/-- In a clique factor, two vertices are adjacent iff they are distinct and share a component. -/
theorem IsCliqueFactor.adj_iff_connectedComponent_eq {V : Type*} {r : ℕ} {G : SimpleGraph V}
    (hG : G.IsCliqueFactor r) {u v : V} :
    G.Adj u v ↔ u ≠ v ∧ G.connectedComponentMk u = G.connectedComponentMk v := by
  refine ⟨fun hadj ↦ ⟨hadj.ne, ConnectedComponent.connectedComponentMk_eq_of_adj hadj⟩,
    fun ⟨hne, heq⟩ ↦ hG.isClique_supp (G.connectedComponentMk v)
      ((ConnectedComponent.mem_supp_iff _ _).mpr heq)
      ((ConnectedComponent.mem_supp_iff _ _).mpr rfl) hne⟩

/-- In a clique factor, `G.neighborSet v` equals `(G.connectedComponentMk v).supp \ {v}`. -/
theorem IsCliqueFactor.neighborSet_eq {V : Type*} {r : ℕ} {G : SimpleGraph V}
    (hG : G.IsCliqueFactor r) (v : V) :
    G.neighborSet v = (G.connectedComponentMk v).supp \ {v} := by
  ext w
  simp only [mem_neighborSet, hG.adj_iff_connectedComponent_eq, Set.mem_sdiff,
    ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hne, heq⟩ ↦ ⟨heq.symm, Ne.symm hne⟩, fun ⟨heq, hne⟩ ↦ ⟨Ne.symm hne, heq.symm⟩⟩

/-- Every vertex in an `r`-clique factor has neighbor set of cardinality `r - 1`. -/
theorem IsCliqueFactor.ncard_neighborSet {V : Type*} {r : ℕ} {G : SimpleGraph V}
    (hG : G.IsCliqueFactor r) (v : V) :
    (G.neighborSet v).ncard = r - 1 := by
  have hmem : v ∈ (G.connectedComponentMk v).supp := (ConnectedComponent.mem_supp_iff _ _).mpr rfl
  rw [hG.neighborSet_eq, Set.ncard_sdiff_singleton_of_mem hmem, hG.ncard_supp]

/-- On a finite vertex type, every vertex of an `r`-clique factor has degree `r - 1`. -/
theorem IsCliqueFactor.degree_eq {V : Type*} [Fintype V] {r : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsCliqueFactor r) (v : V) :
    G.degree v = r - 1 := by
  rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset,
    hG.ncard_neighborSet]

/-- On a finite vertex type, every `r`-clique factor is regular of degree `r - 1`. -/
theorem IsCliqueFactor.isRegularOfDegree {V : Type*} [Fintype V] {r : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsCliqueFactor r) :
    G.IsRegularOfDegree (r - 1) :=
  hG.degree_eq

/-- On a finite vertex type, `r * Nat.card G.ConnectedComponent = Fintype.card V`. -/
theorem IsCliqueFactor.mul_natCard_connectedComponent {V : Type*} [Fintype V] {r : ℕ}
    {G : SimpleGraph V} (hG : G.IsCliqueFactor r) :
    r * Nat.card G.ConnectedComponent = Fintype.card V := by
  classical
  have hcard : Fintype.card V = ∑ c : G.ConnectedComponent, Fintype.card c := by
    rw [Fintype.card_congr G.verticesEquivSigmaConnectedComponent, Fintype.card_sigma]
  have hsupp : ∀ c : G.ConnectedComponent, Fintype.card c = r := fun c ↦ by
    rw [← Nat.card_eq_fintype_card, ← ConnectedComponent.ncard_supp, hG.ncard_supp c]
  rw [hcard, Finset.sum_congr rfl fun c _ ↦ hsupp c, Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]

/-- On a finite vertex type, the clique size `r` of an `r`-clique factor divides
`Fintype.card V`. -/
theorem IsCliqueFactor.dvd_card {V : Type*} [Fintype V] {r : ℕ} {G : SimpleGraph V}
    (hG : G.IsCliqueFactor r) :
    r ∣ Fintype.card V :=
  ⟨Nat.card G.ConnectedComponent, hG.mul_natCard_connectedComponent.symm⟩

private lemma Iso.isCliqueFactor {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {r : ℕ} (hG : G.IsCliqueFactor r) : H.IsCliqueFactor r := by
  refine ⟨hG.one_le, fun D ↦ ?_⟩
  let C : G.ConnectedComponent := e.symm.connectedComponentEquiv D
  have hCD : e.connectedComponentEquiv C = D := by simp [C]
  refine ⟨?_, fun x hx y hy hxy ↦ ?_⟩
  · have hncard := Set.ncard_congr' (C.isoEquivSupp e)
    rwa [hCD, hG.ncard_supp C, eq_comm] at hncard
  · have hxC : e.symm x ∈ C.supp := by simpa [C, ConnectedComponent.mem_supp_iff] using hx
    have hyC : e.symm y ∈ C.supp := by simpa [C, ConnectedComponent.mem_supp_iff] using hy
    simpa using e.map_rel_iff.mpr
      (hG.isClique_supp C hxC hyC fun h ↦ hxy (e.symm.injective h))

/-- Graph isomorphisms preserve `r`-clique factors. -/
theorem Iso.isCliqueFactor_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {r : ℕ} :
    G.IsCliqueFactor r ↔ H.IsCliqueFactor r :=
  ⟨e.isCliqueFactor, e.symm.isCliqueFactor⟩

/-- Every pairing `σ` on `V` induces a `2`-clique factor via `involutionGraph σ`. -/
theorem IsPairing.isCliqueFactor_involutionGraph {V : Type*} {σ : Equiv.Perm V}
    (hσ : IsPairing σ) : (involutionGraph σ).IsCliqueFactor 2 := by
  refine ⟨by omega, fun C ↦ ?_⟩
  induction C using ConnectedComponent.ind with | _ v =>
  have hreach : ∀ {x y : V}, (involutionGraph σ).Walk x y → y = x ∨ y = σ x := by
    intro x y p
    induction p with
    | nil => exact Or.inl rfl
    | @cons a b _ hab _ ih =>
      have hab' : σ a = b := (hσ.involutionGraph_adj).mp hab
      exact ih.elim (fun h ↦ Or.inr (h.trans hab'.symm))
        fun h ↦ Or.inl (by rw [h, ← hab', hσ.apply_apply])
  have hsupp : ((involutionGraph σ).connectedComponentMk v).supp = {v, σ v} := by
    ext w
    simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun hw ↦ Nonempty.elim hw.symm fun p ↦ hreach p, ?_⟩
    rintro (rfl | rfl)
    · exact Reachable.rfl
    · exact ((hσ.involutionGraph_adj).mpr (hσ.apply_apply v)).reachable
  rw [hsupp]
  exact ⟨Set.ncard_pair (hσ.apply_ne v).symm, isClique_pair.mpr fun _ ↦
    (hσ.involutionGraph_adj).mpr rfl⟩

/-- A `1`-clique factor on `V` is precisely the empty graph `⊥`. -/
theorem isCliqueFactor_one_iff {V : Type*} {G : SimpleGraph V} :
    G.IsCliqueFactor 1 ↔ G = ⊥ := by
  refine ⟨fun hG ↦ ?_, ?_⟩
  · ext u v
    simp only [bot_adj, iff_false]
    intro hadj
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp (hG.ncard_supp (G.connectedComponentMk u))
    have hu : u = a := Set.mem_singleton_iff.mp
      (ha ▸ (ConnectedComponent.mem_supp_iff _ _).mpr rfl)
    have hv : v = a := Set.mem_singleton_iff.mp <|
      ha ▸ (ConnectedComponent.mem_supp_iff _ _).mpr
        (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm
    exact hadj.ne (hu.trans hv.symm)
  · rintro rfl
    refine ⟨le_rfl, fun C ↦ ?_⟩
    induction C using ConnectedComponent.ind with | _ v =>
    have hsupp : ((⊥ : SimpleGraph V).connectedComponentMk v).supp = {v} := by
      ext w
      simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_singleton_iff]
      refine ⟨fun h ↦ Nonempty.elim h fun p ↦ ?_, fun h ↦ h ▸ Reachable.rfl⟩
      cases p with
      | nil => rfl
      | cons hadj _ => exact False.elim hadj
    rw [hsupp]
    exact ⟨Set.ncard_singleton v, isClique_singleton v⟩

/-- On a finite vertex type `V`, a simple graph is a `2`-clique factor (perfect matching) if and
only if it belongs to `prescribedDegreeSet (fun _ : V ↦ 1)`. -/
theorem isCliqueFactor_two_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.IsCliqueFactor 2 ↔ G ∈ prescribedDegreeSet (fun _ : V ↦ 1) := by
  refine ⟨fun hG ↦ mem_prescribedDegreeSet.mpr fun v ↦ hG.ncard_neighborSet v, fun hG ↦ ?_⟩
  obtain ⟨σ, hσ, rfl⟩ := bijOn_involutionGraph_isPairing.surjOn hG
  exact hσ.isCliqueFactor_involutionGraph

end CliqueFactor

/-! ### 2. Clique-factor set and uniform random `K_r`-factor measure -/

section UniformCliqueFactorMeasure

/-- The set of all `r`-clique factors on `V`. -/
@[expose] def cliqueFactorSet (V : Type*) (r : ℕ) : Set (SimpleGraph V) :=
  {G | G.IsCliqueFactor r}

/-- Definitional equality for `SimpleGraph.cliqueFactorSet`. -/
theorem cliqueFactorSet_def (V : Type*) (r : ℕ) :
    cliqueFactorSet V r = {G | G.IsCliqueFactor r} := rfl

@[simp, grind =]
theorem mem_cliqueFactorSet {V : Type*} {r : ℕ} {G : SimpleGraph V} :
    G ∈ cliqueFactorSet V r ↔ G.IsCliqueFactor r := Iff.rfl

/-- There are no `0`-clique factors on any vertex type `V`. -/
@[simp]
theorem cliqueFactorSet_zero_eq (V : Type*) : cliqueFactorSet V 0 = ∅ := by
  ext G; simp [isCliqueFactor_iff]

/-- The set of `1`-clique factors on `V` is the singleton `{⊥}`. -/
theorem cliqueFactorSet_one_eq (V : Type*) : cliqueFactorSet V 1 = {⊥} := by
  ext G; rw [mem_cliqueFactorSet, isCliqueFactor_one_iff, Set.mem_singleton_iff]

/-- On a finite vertex type `V`, the set of `2`-clique factors coincides with
`prescribedDegreeSet (fun _ : V ↦ 1)`. -/
theorem cliqueFactorSet_two_eq {V : Type*} [Finite V] :
    cliqueFactorSet V 2 = prescribedDegreeSet (fun _ : V ↦ 1) := by
  ext G; exact isCliqueFactor_two_iff

private def blockCliqueGraph (m r : ℕ) : SimpleGraph (Fin m × Fin r) where
  Adj x y := x ≠ y ∧ x.1 = y.1
  symm := ⟨fun _ _ ⟨hne, heq⟩ ↦ ⟨hne.symm, heq.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma isCliqueFactor_blockCliqueGraph {m r : ℕ} (hr : 1 ≤ r) :
    (blockCliqueGraph m r).IsCliqueFactor r := by
  refine ⟨hr, fun C ↦ ?_⟩
  induction C using ConnectedComponent.ind with | _ x₀ =>
  rcases x₀ with ⟨i, j₀⟩
  have hwalk : ∀ {x y : Fin m × Fin r}, (blockCliqueGraph m r).Walk x y → x.1 = y.1 := by
    intro x y p
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact hadj.2.trans ih
  have hsupp : ((blockCliqueGraph m r).connectedComponentMk (i, j₀)).supp =
      Prod.mk i '' (Set.univ : Set (Fin r)) := by
    ext ⟨i', j'⟩
    simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_image,
      Set.mem_univ, true_and, Prod.mk.injEq]
    refine ⟨fun hr' ↦ ⟨j', (Nonempty.elim hr' fun p ↦ hwalk p).symm, rfl⟩,
      fun ⟨_, hi, _⟩ ↦ ?_⟩
    by_cases hxy : (i', j') = (i, j₀)
    · exact hxy ▸ Reachable.rfl
    · exact (show (blockCliqueGraph m r).Adj (i', j') (i, j₀) from ⟨hxy, hi.symm⟩).reachable
  rw [hsupp]
  refine ⟨?_, by rintro _ ⟨j₁, -, rfl⟩ _ ⟨j₂, -, rfl⟩ hne; exact ⟨hne, rfl⟩⟩
  rw [Set.ncard_image_of_injective _ (Prod.mk_right_injective i), Set.ncard_univ, Nat.card_fin]

/-- On a finite vertex type `V`, an `r`-clique factor exists iff `1 ≤ r` and
`r ∣ Fintype.card V`. -/
theorem cliqueFactorSet_nonempty_iff {V : Type*} [Fintype V] {r : ℕ} :
    (cliqueFactorSet V r).Nonempty ↔ 1 ≤ r ∧ r ∣ Fintype.card V := by
  refine ⟨fun ⟨G, hG⟩ ↦ ⟨hG.one_le, hG.dvd_card⟩, fun ⟨hr, ⟨m, hm⟩⟩ ↦ ?_⟩
  have hcard : Fintype.card V = Fintype.card (Fin m × Fin r) := by
    rw [hm, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  let e : V ≃ Fin m × Fin r := Fintype.equivOfCardEq hcard
  exact ⟨SimpleGraph.comap e (blockCliqueGraph m r),
    (Iso.comap e (blockCliqueGraph m r)).isCliqueFactor_iff.mpr
      (isCliqueFactor_blockCliqueGraph hr)⟩

/-- The uniform probability measure on all `r`-clique factors on `V`, defined as
`ProbabilityTheory.uniformOn (cliqueFactorSet V r)`. -/
@[expose] noncomputable def uniformCliqueFactorMeasure (V : Type*) (r : ℕ) :
    Measure (SimpleGraph V) :=
  ProbabilityTheory.uniformOn (cliqueFactorSet V r)

/-- Definitional equality for `SimpleGraph.uniformCliqueFactorMeasure`. -/
theorem uniformCliqueFactorMeasure_def (V : Type*) (r : ℕ) :
    uniformCliqueFactorMeasure V r = ProbabilityTheory.uniformOn (cliqueFactorSet V r) := rfl

/-- Whenever `1 ≤ r` and `r ∣ Fintype.card V`, `uniformCliqueFactorMeasure V r` is a probability
measure. -/
theorem isProbabilityMeasure_uniformCliqueFactorMeasure {V : Type*} [Fintype V] {r : ℕ}
    (hr : 1 ≤ r) (hdvd : r ∣ Fintype.card V) :
    IsProbabilityMeasure (uniformCliqueFactorMeasure V r) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _)
    (cliqueFactorSet_nonempty_iff.mpr ⟨hr, hdvd⟩)

/-- On a finite vertex type `V`, `uniformCliqueFactorMeasure V 2` equals
`uniformPrescribedDegreeMeasure (fun _ : V ↦ 1)`. -/
theorem uniformCliqueFactorMeasure_two_eq {V : Type*} [Finite V] :
    uniformCliqueFactorMeasure V 2 = uniformPrescribedDegreeMeasure (fun _ : V ↦ 1) := by
  rw [uniformCliqueFactorMeasure_def, cliqueFactorSet_two_eq, uniformPrescribedDegreeMeasure_def]

/-- Pushing forward `uniformPairingMeasure V` along `involutionGraph` yields
`uniformCliqueFactorMeasure V 2`. -/
theorem map_involutionGraph_uniformPairingMeasure_two
    (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)] :
    (uniformPairingMeasure V).map involutionGraph = uniformCliqueFactorMeasure V 2 := by
  rw [map_involutionGraph_uniformPairingMeasure_eq V, uniformCliqueFactorMeasure_two_eq]

end UniformCliqueFactorMeasure

/-! ### 3. Threshold polynomial root (`SimpleGraph.cliqueFactorThresholdRoot`) -/

section ThresholdRoot

private lemma strictMonoOn_cliqueFactorPoly {r : ℕ} (hr : 1 ≤ r) :
    StrictMonoOn (fun x : ℝ ↦ x ^ r + (r : ℝ) * x - 1) (Set.Ici 0) := by
  intro x hx y _ hxy
  have hpow : x ^ r ≤ y ^ r := pow_le_pow_left₀ hx hxy.le r
  have hlin : (r : ℝ) * x < (r : ℝ) * y := mul_lt_mul_of_pos_left hxy (Nat.cast_pos.mpr hr)
  linarith

/-- For every `1 ≤ r`, `x ^ r + r * x - 1` has a unique positive real root. -/
theorem existsUnique_pos_root_cliqueFactorPoly {r : ℕ} (hr : 1 ≤ r) :
    ∃! x : ℝ, 0 < x ∧ x ^ r + (r : ℝ) * x - 1 = 0 := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hinv_pos : (0 : ℝ) < 1 / (r : ℝ) := div_pos one_pos hr_pos
  have hf_cont : Continuous (fun x : ℝ ↦ x ^ r + (r : ℝ) * x - 1) := by fun_prop
  have hf0 : (0 : ℝ) ^ r + (r : ℝ) * 0 - 1 = -1 := by simp [zero_pow (by omega : r ≠ 0)]
  have hfinv : (1 / (r : ℝ)) ^ r + (r : ℝ) * (1 / (r : ℝ)) - 1 = (1 / (r : ℝ)) ^ r := by
    rw [mul_one_div_cancel hr_pos.ne']; ring
  obtain ⟨x, hxIcc, hfx⟩ := intermediate_value_Icc hinv_pos.le hf_cont.continuousOn
    (f := fun x : ℝ ↦ x ^ r + (r : ℝ) * x - 1)
    (by rw [hf0, hfinv]; exact ⟨by norm_num, (pow_pos hinv_pos r).le⟩)
  dsimp only at hfx
  have hx_pos : 0 < x := lt_of_le_of_ne hxIcc.1 fun h0 ↦ by
    rw [← h0, hf0] at hfx; norm_num at hfx
  refine ⟨x, ⟨hx_pos, hfx⟩, fun y ⟨hy_pos, hfy⟩ ↦
    (strictMonoOn_cliqueFactorPoly hr).injOn hy_pos.le hx_pos.le (by linarith)⟩

/-- The threshold constant `α^*(r)` for random `K_r`-factor perturbations: for `1 ≤ r`, the unique
positive real root of `x ^ r + r * x - 1 = 0`, and `0` when `r = 0`. -/
@[expose] noncomputable def cliqueFactorThresholdRoot (r : ℕ) : ℝ :=
  if hr : 1 ≤ r then (existsUnique_pos_root_cliqueFactorPoly hr).choose else 0

/-- Definitional equality for `SimpleGraph.cliqueFactorThresholdRoot`. -/
theorem cliqueFactorThresholdRoot_def (r : ℕ) :
    cliqueFactorThresholdRoot r =
      if hr : 1 ≤ r then (existsUnique_pos_root_cliqueFactorPoly hr).choose else 0 := rfl

@[simp]
theorem cliqueFactorThresholdRoot_zero : cliqueFactorThresholdRoot 0 = 0 := by
  simp [cliqueFactorThresholdRoot_def]

/-- For `1 ≤ r`, `cliqueFactorThresholdRoot r` is strictly positive. -/
theorem cliqueFactorThresholdRoot_pos {r : ℕ} (hr : 1 ≤ r) :
    0 < cliqueFactorThresholdRoot r := by
  simp only [cliqueFactorThresholdRoot_def, hr, ↓reduceDIte]
  exact (existsUnique_pos_root_cliqueFactorPoly hr).choose_spec.1.1

/-- For every `r : ℕ`, `cliqueFactorThresholdRoot r` is nonnegative. -/
theorem cliqueFactorThresholdRoot_nonneg (r : ℕ) :
    0 ≤ cliqueFactorThresholdRoot r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · exact (cliqueFactorThresholdRoot_pos hr).le

/-- Defining polynomial identity `x ^ r + r * x - 1 = 0` for `cliqueFactorThresholdRoot r`
(`1 ≤ r`). -/
theorem cliqueFactorThresholdRoot_spec {r : ℕ} (hr : 1 ≤ r) :
    cliqueFactorThresholdRoot r ^ r + (r : ℝ) * cliqueFactorThresholdRoot r - 1 = 0 := by
  simp only [cliqueFactorThresholdRoot_def, hr, ↓reduceDIte]
  exact (existsUnique_pos_root_cliqueFactorPoly hr).choose_spec.1.2

/-- Any positive real root of `x ^ r + r * x - 1 = 0` (`1 ≤ r`) equals
`cliqueFactorThresholdRoot r`. -/
theorem eq_cliqueFactorThresholdRoot_of_pos_of_eq_zero {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx : 0 < x) (hroot : x ^ r + (r : ℝ) * x - 1 = 0) :
    x = cliqueFactorThresholdRoot r := by
  simp only [cliqueFactorThresholdRoot_def, hr, ↓reduceDIte]
  exact (existsUnique_pos_root_cliqueFactorPoly hr).choose_spec.2 x ⟨hx, hroot⟩

private lemma cliqueFactorThresholdRoot_lt_of_pos_val {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx : 0 ≤ x) (hpos : 0 < x ^ r + (r : ℝ) * x - 1) :
    cliqueFactorThresholdRoot r < x := by
  by_contra! hle
  have hmono : x ^ r + (r : ℝ) * x - 1 ≤
      cliqueFactorThresholdRoot r ^ r + (r : ℝ) * cliqueFactorThresholdRoot r - 1 :=
    (strictMonoOn_cliqueFactorPoly hr).monotoneOn hx (cliqueFactorThresholdRoot_pos hr).le hle
  linarith [cliqueFactorThresholdRoot_spec hr]

/-- For every `1 ≤ r`, `cliqueFactorThresholdRoot r < 1 / r`. -/
theorem cliqueFactorThresholdRoot_lt_inv {r : ℕ} (hr : 1 ≤ r) :
    cliqueFactorThresholdRoot r < 1 / (r : ℝ) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hinv_pos : (0 : ℝ) < 1 / (r : ℝ) := div_pos one_pos hr_pos
  refine cliqueFactorThresholdRoot_lt_of_pos_val hr hinv_pos.le ?_
  rw [mul_one_div_cancel hr_pos.ne']
  linarith [pow_pos hinv_pos r]

/-- For every `1 ≤ r`, `cliqueFactorThresholdRoot r ≤ 1 / r`. -/
theorem cliqueFactorThresholdRoot_le_inv {r : ℕ} (hr : 1 ≤ r) :
    cliqueFactorThresholdRoot r ≤ 1 / (r : ℝ) :=
  (cliqueFactorThresholdRoot_lt_inv hr).le

/-- Closed form at `r = 1`: `cliqueFactorThresholdRoot 1 = 1 / 2`. -/
theorem cliqueFactorThresholdRoot_one : cliqueFactorThresholdRoot 1 = 1 / 2 :=
  (eq_cliqueFactorThresholdRoot_of_pos_of_eq_zero le_rfl (by norm_num) (by norm_num)).symm

/-- Closed form at `r = 2`: `cliqueFactorThresholdRoot 2 = √2 - 1`. -/
theorem cliqueFactorThresholdRoot_two : cliqueFactorThresholdRoot 2 = Real.sqrt 2 - 1 := by
  have hsqrt : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hroot : (Real.sqrt 2 - 1) ^ 2 + (2 : ℝ) * (Real.sqrt 2 - 1) - 1 = 0 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  exact (eq_cliqueFactorThresholdRoot_of_pos_of_eq_zero (by omega) (by linarith) hroot).symm

private lemma cliqueFactorThresholdRoot_succ_lt {r : ℕ} (hr : 1 ≤ r) :
    cliqueFactorThresholdRoot (r + 1) < cliqueFactorThresholdRoot r := by
  set x := cliqueFactorThresholdRoot r
  have hx_pos : 0 < x := cliqueFactorThresholdRoot_pos hr
  have hx_lt_one : x < 1 := (cliqueFactorThresholdRoot_lt_inv hr).trans_le <|
    div_le_one_of_le₀ (Nat.one_le_cast.mpr hr) (by positivity)
  refine cliqueFactorThresholdRoot_lt_of_pos_val (by omega) hx_pos.le ?_
  have hspec := cliqueFactorThresholdRoot_spec hr
  have hdiff : x ^ (r + 1) + ((r + 1 : ℕ) : ℝ) * x - 1 - (x ^ r + (r : ℝ) * x - 1) =
      x * (1 - x ^ (r - 1) * (1 - x)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr; push_cast; ring
  have h1 : x ^ (r - 1) ≤ 1 := pow_le_one₀ hx_pos.le hx_lt_one.le
  have hmul : 0 < x * (1 - x ^ (r - 1) * (1 - x)) := mul_pos hx_pos (by nlinarith)
  linarith

/-- `cliqueFactorThresholdRoot` is strictly decreasing on `{r : ℕ | 1 ≤ r}`. -/
theorem strictAntiOn_cliqueFactorThresholdRoot :
    StrictAntiOn cliqueFactorThresholdRoot (Set.Ici 1) := by
  intro r hr s hs hrs
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hrs
  clear hs hrs
  induction k with
  | zero => simpa using cliqueFactorThresholdRoot_succ_lt hr
  | succ k ih =>
    have hstep := cliqueFactorThresholdRoot_succ_lt (r := r + k + 1)
      (by have : 1 ≤ r := hr; omega)
    simpa [Nat.add_assoc] using hstep.trans ih

/-- For every `2 ≤ r`, `cliqueFactorThresholdRoot r < 1 / 2`. -/
theorem cliqueFactorThresholdRoot_lt_half {r : ℕ} (hr : 2 ≤ r) :
    cliqueFactorThresholdRoot r < 1 / 2 := by
  rw [← cliqueFactorThresholdRoot_one]
  exact strictAntiOn_cliqueFactorThresholdRoot (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr (by omega)) (by omega)

end ThresholdRoot

/-! ### 4. Espuny Díaz–Girão clique-factor perturbation conjecture -/

section PerturbationConjecture

/-- Sharp threshold property at clique size `r` for random `K_r`-factor perturbations. -/
@[expose] def CliqueFactorPerturbationAt (r : ℕ) : Prop :=
  (∀ (ε : ℝ), 0 < ε → ∀ (n : ℕ → ℕ) (H : ∀ k, SimpleGraph (Fin (n k))),
    Filter.Tendsto n Filter.atTop Filter.atTop →
    (∀ k, r ∣ n k) →
    (∀ k (v : Fin (n k)),
      (1 + ε) * cliqueFactorThresholdRoot r * (n k : ℝ) ≤ ((H k).neighborSet v).ncard) →
    Filter.Tendsto
      (fun k ↦ (uniformCliqueFactorMeasure (Fin (n k)) r).real {G | (H k ⊔ G).IsHamiltonian})
      Filter.atTop (nhds 1)) ∧
  (∀ (ε : ℝ), 0 < ε → ε < 1 → ∃ (n : ℕ → ℕ) (H : ∀ k, SimpleGraph (Fin (n k))),
    Filter.Tendsto n Filter.atTop Filter.atTop ∧
    (∀ k, r ∣ n k) ∧
    (∀ k (v : Fin (n k)),
      (1 - ε) * cliqueFactorThresholdRoot r * (n k : ℝ) ≤ ((H k).neighborSet v).ncard) ∧
    ¬ Filter.Tendsto
      (fun k ↦ (uniformCliqueFactorMeasure (Fin (n k)) r).real {G | (H k ⊔ G).IsHamiltonian})
      Filter.atTop (nhds 1))

/-- Definitional equality for `SimpleGraph.CliqueFactorPerturbationAt`. -/
theorem cliqueFactorPerturbationAt_def (r : ℕ) :
    CliqueFactorPerturbationAt r =
      ((∀ (ε : ℝ), 0 < ε → ∀ (n : ℕ → ℕ) (H : ∀ k, SimpleGraph (Fin (n k))),
        Filter.Tendsto n Filter.atTop Filter.atTop → (∀ k, r ∣ n k) →
        (∀ k (v : Fin (n k)),
          (1 + ε) * cliqueFactorThresholdRoot r * (n k : ℝ) ≤ ((H k).neighborSet v).ncard) →
        Filter.Tendsto
          (fun k ↦ (uniformCliqueFactorMeasure (Fin (n k)) r).real {G | (H k ⊔ G).IsHamiltonian})
          Filter.atTop (nhds 1)) ∧
      (∀ (ε : ℝ), 0 < ε → ε < 1 → ∃ (n : ℕ → ℕ) (H : ∀ k, SimpleGraph (Fin (n k))),
        Filter.Tendsto n Filter.atTop Filter.atTop ∧ (∀ k, r ∣ n k) ∧
        (∀ k (v : Fin (n k)),
          (1 - ε) * cliqueFactorThresholdRoot r * (n k : ℝ) ≤ ((H k).neighborSet v).ncard) ∧
        ¬ Filter.Tendsto
          (fun k ↦ (uniformCliqueFactorMeasure (Fin (n k)) r).real {G | (H k ⊔ G).IsHamiltonian})
          Filter.atTop (nhds 1))) := rfl

theorem cliqueFactorPerturbationAt_iff {r : ℕ} :
    CliqueFactorPerturbationAt r ↔
      (∀ (ε : ℝ), 0 < ε → ∀ (n : ℕ → ℕ) (H : ∀ k, SimpleGraph (Fin (n k))),
        Filter.Tendsto n Filter.atTop Filter.atTop → (∀ k, r ∣ n k) →
        (∀ k (v : Fin (n k)),
          (1 + ε) * cliqueFactorThresholdRoot r * (n k : ℝ) ≤ ((H k).neighborSet v).ncard) →
        Filter.Tendsto
          (fun k ↦ (uniformCliqueFactorMeasure (Fin (n k)) r).real {G | (H k ⊔ G).IsHamiltonian})
          Filter.atTop (nhds 1)) ∧
      (∀ (ε : ℝ), 0 < ε → ε < 1 → ∃ (n : ℕ → ℕ) (H : ∀ k, SimpleGraph (Fin (n k))),
        Filter.Tendsto n Filter.atTop Filter.atTop ∧ (∀ k, r ∣ n k) ∧
        (∀ k (v : Fin (n k)),
          (1 - ε) * cliqueFactorThresholdRoot r * (n k : ℝ) ≤ ((H k).neighborSet v).ncard) ∧
        ¬ Filter.Tendsto
          (fun k ↦ (uniformCliqueFactorMeasure (Fin (n k)) r).real {G | (H k ⊔ G).IsHamiltonian})
          Filter.atTop (nhds 1)) := Iff.rfl

/-- **Espuny Díaz–Girão clique-factor perturbation conjecture** (Alberto Espuny Díaz and António
Girão, *Hamiltonicity of graphs perturbed by a random regular graph*, Random Structures &
Algorithms 62 (2023), 857–886, Conjecture 6.2): for every `2 ≤ r`, `cliqueFactorThresholdRoot r`
is the sharp minimum-degree threshold for asymptotic almost sure Hamiltonicity under perturbation
by a uniformly random `r`-clique factor. -/
@[expose] def CliqueFactorPerturbationConjecture : Prop :=
  ∀ r : ℕ, 2 ≤ r → CliqueFactorPerturbationAt r

/-- Definitional equality for `SimpleGraph.CliqueFactorPerturbationConjecture`. -/
theorem cliqueFactorPerturbationConjecture_def :
    CliqueFactorPerturbationConjecture = (∀ r : ℕ, 2 ≤ r → CliqueFactorPerturbationAt r) := rfl

theorem cliqueFactorPerturbationConjecture_iff :
    CliqueFactorPerturbationConjecture ↔ ∀ r : ℕ, 2 ≤ r → CliqueFactorPerturbationAt r := Iff.rfl

/-- Conditional specialization of `CliqueFactorPerturbationConjecture` to `r ≥ 2`. -/
theorem CliqueFactorPerturbationConjecture.cliqueFactorPerturbationAt
    (h : CliqueFactorPerturbationConjecture) {r : ℕ} (hr : 2 ≤ r) :
    CliqueFactorPerturbationAt r := h r hr

/-- Conditional upper-threshold corollary of `CliqueFactorPerturbationConjecture`. -/
theorem CliqueFactorPerturbationConjecture.tendsto_isHamiltonian
    (h : CliqueFactorPerturbationConjecture) {r : ℕ} (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε)
    {n : ℕ → ℕ} {H : ∀ k, SimpleGraph (Fin (n k))}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (hdvd : ∀ k, r ∣ n k)
    (hdeg : ∀ k (v : Fin (n k)),
      (1 + ε) * cliqueFactorThresholdRoot r * (n k : ℝ) ≤ ((H k).neighborSet v).ncard) :
    Filter.Tendsto
      (fun k ↦ (uniformCliqueFactorMeasure (Fin (n k)) r).real {G | (H k ⊔ G).IsHamiltonian})
      Filter.atTop (nhds 1) :=
  (h r hr).1 ε hε n H hn hdvd hdeg

/-- Conditional lower-threshold sharpness corollary of `CliqueFactorPerturbationConjecture`. -/
theorem CliqueFactorPerturbationConjecture.exists_not_tendsto_isHamiltonian
    (h : CliqueFactorPerturbationConjecture) {r : ℕ} (hr : 2 ≤ r) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ (n : ℕ → ℕ) (H : ∀ k, SimpleGraph (Fin (n k))),
      Filter.Tendsto n Filter.atTop Filter.atTop ∧ (∀ k, r ∣ n k) ∧
      (∀ k (v : Fin (n k)),
        (1 - ε) * cliqueFactorThresholdRoot r * (n k : ℝ) ≤ ((H k).neighborSet v).ncard) ∧
      ¬ Filter.Tendsto
        (fun k ↦ (uniformCliqueFactorMeasure (Fin (n k)) r).real {G | (H k ⊔ G).IsHamiltonian})
        Filter.atTop (nhds 1) :=
  (h r hr).2 ε hε₀ hε₁

/-- Conditional `r = 2` specialization in terms of `√2 - 1` and
`uniformPrescribedDegreeMeasure (fun _ ↦ 1)`. -/
theorem CliqueFactorPerturbationConjecture.tendsto_isHamiltonian_two
    (h : CliqueFactorPerturbationConjecture) {ε : ℝ} (hε : 0 < ε)
    {n : ℕ → ℕ} {H : ∀ k, SimpleGraph (Fin (n k))}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (hdvd : ∀ k, 2 ∣ n k)
    (hdeg : ∀ k (v : Fin (n k)),
      (1 + ε) * (Real.sqrt 2 - 1) * (n k : ℝ) ≤ ((H k).neighborSet v).ncard) :
    Filter.Tendsto
      (fun k ↦ (uniformPrescribedDegreeMeasure (fun _ : Fin (n k) ↦ 1)).real
        {G | (H k ⊔ G).IsHamiltonian})
      Filter.atTop (nhds 1) := by
  have hdeg' : ∀ k (v : Fin (n k)),
      (1 + ε) * cliqueFactorThresholdRoot 2 * (n k : ℝ) ≤ ((H k).neighborSet v).ncard := by
    rwa [cliqueFactorThresholdRoot_two]
  simpa only [uniformCliqueFactorMeasure_two_eq] using
    h.tendsto_isHamiltonian le_rfl hε hn hdvd hdeg'

private def twoEqualCliques (m : ℕ) : SimpleGraph (Fin (2 * m)) where
  Adj u v := u ≠ v ∧ (u.val < m ↔ v.val < m)
  symm := ⟨fun _ _ ⟨hne, hiff⟩ ↦ ⟨hne.symm, hiff.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma isCliqueFactor_twoEqualCliques {m : ℕ} (hm : 1 ≤ m) :
    (twoEqualCliques m).IsCliqueFactor m := by
  let f : Fin (2 * m) ≃ Fin 2 × Fin m :=
    { toFun := fun u ↦ if h : u.val < m then (0, ⟨u.val, h⟩) else (1, ⟨u.val - m, by omega⟩)
      invFun := fun ⟨i, j⟩ ↦ if i = 0 then ⟨j.val, by omega⟩ else ⟨m + j.val, by omega⟩
      left_inv := fun u ↦ by
        by_cases h : u.val < m
        · apply Fin.ext; simp [h]
        · apply Fin.ext; simp only [h, ↓reduceDIte, Fin.isValue, one_ne_zero, ↓reduceIte]; omega
      right_inv := fun ⟨i, j⟩ ↦ by
        fin_cases i
        · ext <;> simp [j.isLt]
        · have hnlt : ¬ m + j.val < m := by omega
          ext <;> simp [hnlt] }
  have hiso : twoEqualCliques m = SimpleGraph.comap f (blockCliqueGraph 2 m) := by
    ext u v
    simp only [twoEqualCliques, comap_adj, blockCliqueGraph, ne_eq, f.apply_eq_iff_eq]
    by_cases hu : u.val < m <;> by_cases hv : v.val < m <;> simp [f, hu, hv]
  rw [hiso]
  exact (Iso.comap f (blockCliqueGraph 2 m)).isCliqueFactor_iff.mpr
    (isCliqueFactor_blockCliqueGraph hm)

private lemma not_isHamiltonian_twoEqualCliques {m : ℕ} (hm : 1 ≤ m) :
    ¬ (twoEqualCliques m).IsHamiltonian := by
  intro hH
  obtain ⟨p⟩ := hH.connected (⟨0, by omega⟩ : Fin (2 * m)) ⟨m, by omega⟩
  have hpres : ∀ {x y : Fin (2 * m)}, (twoEqualCliques m).Walk x y → (x.val < m ↔ y.val < m) := by
    intro x y w
    induction w with
    | nil => exact Iff.rfl
    | cons hadj _ ih => exact hadj.2.trans ih
  have hlt := (hpres p).mp (by dsimp only; omega)
  dsimp only at hlt; omega

private lemma uniformCliqueFactorMeasure_one_eq_dirac (V : Type*) [Finite V] :
    uniformCliqueFactorMeasure V 1 = Measure.dirac ⊥ := by
  rw [uniformCliqueFactorMeasure_def, cliqueFactorSet_one_eq, ← Finset.coe_singleton,
    Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  simp [Measure.uniformOfFinset]

/-- **Unconditional `r = 1` threshold theorem**: at `r = 1`, `CliqueFactorPerturbationAt 1` holds
by Dirac's theorem above `1 / 2` and disconnected `K_m ⊔ K_m` graphs below `1 / 2`. -/
theorem cliqueFactorPerturbationAt_one : CliqueFactorPerturbationAt 1 := by
  refine ⟨?_, ?_⟩
  · intro ε hε n H hn _ hdeg
    have hev : ∀ᶠ k in Filter.atTop,
        (uniformCliqueFactorMeasure (Fin (n k)) 1).real {G | (H k ⊔ G).IsHamiltonian} = 1 := by
      filter_upwards [hn.eventually_ge_atTop 3] with k hk
      classical
      have hH_ham : (H k).IsHamiltonian := by
        refine isHamiltonian_of_dirac (by simpa using hk) fun v ↦ ?_
        have hdv := hdeg k v
        rw [cliqueFactorThresholdRoot_one, ← coe_neighborFinset, Set.ncard_coe_finset,
          card_neighborFinset_eq_degree] at hdv
        have hlt : (n k : ℝ) ≤ 2 * ((H k).degree v : ℝ) := by nlinarith
        rw [Fintype.card_fin]; exact_mod_cast hlt
      rw [uniformCliqueFactorMeasure_one_eq_dirac]
      simp [hH_ham]
    exact tendsto_const_nhds.congr' (hev.mono fun _ hk ↦ hk.symm)
  · intro ε hε₀ _
    let m₀ : ℕ := ⌈1 / ε⌉₊ + 1
    let m : ℕ → ℕ := fun k ↦ k + m₀
    refine ⟨fun k ↦ 2 * m k, fun k ↦ twoEqualCliques (m k), ?_, fun _ ↦ one_dvd _, ?_, ?_⟩
    · exact Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by dsimp only [m, m₀]; omega⟩
    · intro k v
      have hm1 : 1 ≤ m k := by dsimp only [m, m₀]; omega
      rw [cliqueFactorThresholdRoot_one, (isCliqueFactor_twoEqualCliques hm1).ncard_neighborSet]
      have hceil : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil (1 / ε)
      have h1 : 1 ≤ ε * (⌈1 / ε⌉₊ : ℝ) := by rw [div_le_iff₀ hε₀, mul_comm] at hceil; exact hceil
      have h2 : (⌈1 / ε⌉₊ : ℝ) ≤ (m k : ℝ) := by
        exact_mod_cast (show ⌈1 / ε⌉₊ ≤ k + (⌈1 / ε⌉₊ + 1) by omega)
      rw [Nat.cast_sub hm1, Nat.cast_mul, Nat.cast_two, Nat.cast_one]; nlinarith
    · intro htend
      have hzero : ∀ k, (uniformCliqueFactorMeasure (Fin (2 * m k)) 1).real
          {G | (twoEqualCliques (m k) ⊔ G).IsHamiltonian} = 0 := fun k ↦ by
        have hm1 : 1 ≤ m k := by dsimp only [m, m₀]; omega
        rw [uniformCliqueFactorMeasure_one_eq_dirac]
        simp [not_isHamiltonian_twoEqualCliques hm1]
      have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique
        (tendsto_const_nhds.congr fun k ↦ (hzero k).symm) htend
      norm_num at h01

end PerturbationConjecture

end SimpleGraph
