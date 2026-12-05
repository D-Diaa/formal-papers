/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import CslibFrontier.Foundations.Combinatorics.Expander.Multigraph
public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Foundations.Combinatorics.Multigraph.CutSpace
import PaperLib.Computability.ProofComplexity.CountPrincipleExpander
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modular Tseitin Contradictions in Polynomial Calculus and Nullstellensatz

This module formalizes mod-`q` Tseitin contradictions on finite oriented multigraphs and the linear
degree separation between characteristics of Buss, Grigoriev, Impagliazzo, and Pitassi (2001),
proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

* Over any field `K` of characteristic `p`, mod-`p` Tseitin instances of degree `≤ Δ` have
  degree-`≤ Δ` Nullstellensatz (and Polynomial Calculus) refutations.
* Over any field `K` with `(q : K) ≠ 0`, every PC or NS refutation on a connected oriented
  multigraph has degree `d` satisfying `minBalancedCut ≤ 2 * d`.
* On degree-`≤ 3` simple expanders this yields `Ω(n)` vs. `≤ 3` degree separation across
  characteristics.

## Main definitions

* `PaperLib.ProofComplexity.orientedEnds`, `PaperLib.ProofComplexity.orientedSign`,
  `PaperLib.ProofComplexity.modQDiv`, `PaperLib.ProofComplexity.modQCoboundary`
* `PaperLib.ProofComplexity.oneHotSumAxiom`, `PaperLib.ProofComplexity.oneHotExclAxiom`,
  `PaperLib.ProofComplexity.modQVertexClausePoly`, `PaperLib.ProofComplexity.modQTseitinPolys`
* `PaperLib.ProofComplexity.rotationSrc`, `PaperLib.ProofComplexity.rotationTgt`

## Main results

* `PaperLib.ProofComplexity.sum_modQDiv_eq_zero`,
  `PaperLib.ProofComplexity.sum_mul_modQCoboundary_eq_sum_mul_modQDiv`
* `PaperLib.ProofComplexity.isBoolSolution_modQTseitinPolys_iff`,
  `PaperLib.ProofComplexity.not_isBoolSolution_modQTseitinPolys`
* `PaperLib.ProofComplexity.ns_refutableInDegree_modQTseitinPolys_of_charP`,
  `PaperLib.ProofComplexity.pc_refutableInDegree_modQTseitinPolys_of_charP`,
  `PaperLib.ProofComplexity.pc_refutableInDegree_map_ringHom`
* `PaperLib.ProofComplexity.minBalancedCut_le_two_mul_of_pc_refutableInDegree_modQTseitin`,
  `PaperLib.ProofComplexity.minBalancedCut_le_two_mul_of_ns_refutableInDegree_modQTseitin`
* `PaperLib.ProofComplexity.edgeExpansion_mul_card_div_six_le_of_pc_refutableInDegree_modQTseitin`,
  `PaperLib.ProofComplexity.exists_modQTseitin_linear_degree_lower_bound`

## References

* S. R. Buss, D. Grigoriev, R. Impagliazzo, and T. Pitassi, *Linear gaps between degrees for the
  polynomial calculus modulo distinct primes*, Journal of Computer and System Sciences 62(2),
  2001, pp. 267–289, doi:10.1006/jcss.2000.1726, zbMATH 0987.03037.
* D. Grigoriev, *Tseitin's tautologies and lower bounds for Nullstellensatz proofs*,
  Computational Complexity 7(4), 1998, pp. 356–369, doi:10.1007/s000370050007.
* E. Ben-Sasson and A. Wigderson, *Short proofs are narrow—resolution made simple*, Journal of the
  ACM 48(2), 2001, pp. 149–169, doi:10.1145/375827.375835, zbMATH 1089.03507.
* J. Krajíček, *Proof Complexity*, Cambridge University Press, 2019, ISBN 978-1-108-41684-9,
  doi:10.1017/9781108242066, zbMATH 1532.03002.
-/

public section

namespace PaperLib.ProofComplexity

open Finset MvPolynomial Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.Algebraic

universe u

/-! ### Oriented multigraphs, divergence, and coboundary duality -/

section OrientedMultigraph

variable {V E : Type*}

/-- The undirected endpoint map `e ↦ s(src e, tgt e)` underlying an oriented multigraph. -/
def orientedEnds (src tgt : E → V) (e : E) : Sym2 V := s(src e, tgt e)

/-- The undirected endpoints of edge `e` are `s(src e, tgt e)`. -/
@[simp] theorem orientedEnds_apply (src tgt : E → V) (e : E) :
    orientedEnds src tgt e = s(src e, tgt e) := by rfl

/-- Signed incidence entry in `ZMod q` for vertex `v` and oriented edge `e`: `+1` at `src e`,
`-1` at `tgt e`, and `0` on self-loops and non-incident edges. -/
def orientedSign {q : ℕ} [DecidableEq V] (src tgt : E → V) (v : V) (e : E) : ZMod q :=
  (if src e = v then 1 else 0) - (if tgt e = v then 1 else 0)

/-- Every self-loop has signed incidence entry `0`. -/
@[simp] theorem orientedSign_self_loop {q : ℕ} [DecidableEq V] (src tgt : E → V) (v : V) (e : E)
    (h : src e = tgt e) : orientedSign (q := q) src tgt v e = 0 := by simp [orientedSign, h]

/-- Edges not in the non-loop incidence set of `v` have signed incidence entry `0` at `v`. -/
theorem orientedSign_eq_zero_of_notMem_incidence {q : ℕ} [Fintype E] [DecidableEq V]
    (src tgt : E → V) {v : V} {e : E} (he : e ∉ Multigraph.incidence (orientedEnds src tgt) v) :
    orientedSign (q := q) src tgt v e = 0 := by
  rw [Multigraph.mem_incidence_of_ends_eq (orientedEnds_apply src tgt e)] at he
  by_cases hst : src e = tgt e
  · exact orientedSign_self_loop src tgt v e hst
  · simp [orientedSign, show src e ≠ v from fun h ↦ he ⟨Or.inl h.symm, hst⟩,
      show tgt e ≠ v from fun h ↦ he ⟨Or.inr h.symm, hst⟩]

/-- Summing signed incidence entries over all vertices yields `0` for every edge. -/
theorem sum_orientedSign_eq_zero {q : ℕ} [Fintype V] [DecidableEq V] (src tgt : E → V) (e : E) :
    ∑ v : V, orientedSign (q := q) src tgt v e = 0 := by simp [orientedSign, sum_sub_distrib]

/-- The mod-`q` divergence of an edge assignment `a : E → ZMod q` at vertex `v`. -/
def modQDiv {q : ℕ} [Fintype E] [DecidableEq V] (src tgt : E → V) (a : E → ZMod q) (v : V) :
    ZMod q :=
  ∑ e : E, orientedSign src tgt v e * a e

/-- Vertex divergence restricts to the non-loop incident edges at `v`. -/
theorem modQDiv_eq_sum_incidence {q : ℕ} [Fintype E] [DecidableEq V] (src tgt : E → V)
    (a : E → ZMod q) (v : V) :
    modQDiv src tgt a v =
      ∑ e ∈ Multigraph.incidence (orientedEnds src tgt) v, orientedSign src tgt v e * a e :=
  (Finset.sum_subset (subset_univ _) fun _ _ he ↦ by
    rw [orientedSign_eq_zero_of_notMem_incidence src tgt he, zero_mul]).symm

/-- **Modular handshake lemma**: the divergences of any `ZMod q` edge assignment sum to `0`. -/
theorem sum_modQDiv_eq_zero {q : ℕ} [Fintype V] [Fintype E] [DecidableEq V]
    (src tgt : E → V) (a : E → ZMod q) : ∑ v : V, modQDiv src tgt a v = 0 := by
  unfold modQDiv; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun _ _ ↦ by rw [← Finset.sum_mul, sum_orientedSign_eq_zero, zero_mul]

/-- The mod-`q` coboundary of a vertex potential `ψ : V → ZMod q` on edge `e`. -/
def modQCoboundary {q : ℕ} (src tgt : E → V) (ψ : V → ZMod q) (e : E) : ZMod q :=
  ψ (src e) - ψ (tgt e)

/-- Unfolding value of `modQCoboundary` on an edge. -/
@[simp] theorem modQCoboundary_apply {q : ℕ} (src tgt : E → V) (ψ : V → ZMod q) (e : E) :
    modQCoboundary src tgt ψ e = ψ (src e) - ψ (tgt e) := by rfl

/-- The coboundary of the zero potential is zero. -/
@[simp] theorem modQCoboundary_zero {q : ℕ} (src tgt : E → V) :
    modQCoboundary (q := q) src tgt 0 = 0 := by ext e; simp [modQCoboundary]

/-- The coboundary operator is additive. -/
theorem modQCoboundary_add {q : ℕ} (src tgt : E → V) (ψ₁ ψ₂ : V → ZMod q) :
    modQCoboundary src tgt (ψ₁ + ψ₂) = modQCoboundary src tgt ψ₁ + modQCoboundary src tgt ψ₂ := by
  ext e; simp only [modQCoboundary, Pi.add_apply]; ring

/-- The coboundary operator respects subtraction. -/
theorem modQCoboundary_sub {q : ℕ} (src tgt : E → V) (ψ₁ ψ₂ : V → ZMod q) :
    modQCoboundary src tgt (ψ₁ - ψ₂) = modQCoboundary src tgt ψ₁ - modQCoboundary src tgt ψ₂ := by
  ext e; simp only [modQCoboundary, Pi.sub_apply]; ring

/-- The coboundary of `Pi.single v 1` equals the signed incidence row at vertex `v`. -/
theorem modQCoboundary_single_one {q : ℕ} [DecidableEq V] (src tgt : E → V) (v : V) (e : E) :
    modQCoboundary (q := q) src tgt (Pi.single v 1) e = orientedSign src tgt v e := by
  simp only [modQCoboundary, orientedSign, Pi.single_apply]

/-- **Coboundary-divergence duality**: `∑ e, ∂* ψ e * a e = ∑ v, ψ v * ∂ a v`. -/
theorem sum_mul_modQCoboundary_eq_sum_mul_modQDiv {q : ℕ} [Fintype V] [Fintype E] [DecidableEq V]
    (src tgt : E → V) (ψ : V → ZMod q) (a : E → ZMod q) :
    ∑ e : E, modQCoboundary src tgt ψ e * a e = ∑ v : V, ψ v * modQDiv src tgt a v := by
  unfold modQDiv; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [show (∑ v : V, ψ v * (orientedSign src tgt v e * a e)) =
      (∑ v : V, ψ v * orientedSign src tgt v e) * a e from by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ ↦ by ring]
  congr 1; simp only [orientedSign, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  simp [modQCoboundary]

end OrientedMultigraph

/-! ### Boolean one-hot polynomial encoding of mod-`q` Tseitin systems -/

section Encoding

variable {V E : Type*}

/-- The one-hot sum axiom `(∑ r : ZMod q, X (e, r)) - 1` for edge `e`. -/
@[expose] noncomputable def oneHotSumAxiom {q : ℕ} [NeZero q] (R : Type*) [CommRing R] (e : E) :
    MvPolynomial (E × ZMod q) R :=
  (∑ r : ZMod q, X (e, r)) - 1

/-- The mutual-exclusion axiom `X (e, r) * X (e, s)` for edge `e` and values `r, s`. -/
@[expose] noncomputable def oneHotExclAxiom {q : ℕ} (R : Type*) [CommRing R]
    (e : E) (r s : ZMod q) : MvPolynomial (E × ZMod q) R :=
  X (e, r) * X (e, s)

/-- The vertex-clause monomial `∏ e : I_v, X (e.val, b e)` excluding local assignment `b` on the
non-loop incident edges of vertex `v`. -/
@[expose] noncomputable def modQVertexClausePoly {q : ℕ} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (R : Type*) [CommRing R] (v : V)
    (b : Multigraph.incidence (orientedEnds src tgt) v → ZMod q) :
    MvPolynomial (E × ZMod q) R :=
  ∏ e : Multigraph.incidence (orientedEnds src tgt) v, X (e.val, b e)

/-- The Boolean one-hot polynomial encoding of the mod-`q` Tseitin system on `(src, tgt)` with
vertex charges `χ`, over commutative ring `R`. -/
noncomputable def modQTseitinPolys (q : ℕ) [NeZero q] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (src tgt : E → V) (χ : V → ZMod q)
    (R : Type*) [CommRing R] : List (MvPolynomial (E × ZMod q) R) :=
  Finset.univ.toList.map (oneHotSumAxiom (q := q) R) ++
  (Finset.univ.filter fun p : E × ZMod q × ZMod q ↦ p.snd.fst ≠ p.snd.snd).toList.map
    (fun p ↦ oneHotExclAxiom R p.fst p.snd.fst p.snd.snd) ++
  Finset.univ.toList.flatMap fun v : V ↦
    (Finset.univ.filter fun b : Multigraph.incidence (orientedEnds src tgt) v → ZMod q ↦
      (∑ e : Multigraph.incidence (orientedEnds src tgt) v,
        orientedSign src tgt v e.val * b e) ≠ χ v).toList.map
      (modQVertexClausePoly src tgt R v)

/-- Membership characterization for `modQTseitinPolys`. -/
theorem mem_modQTseitinPolys {q : ℕ} [NeZero q] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (src tgt : E → V) (χ : V → ZMod q)
    (R : Type*) [CommRing R] {f : MvPolynomial (E × ZMod q) R} :
    f ∈ modQTseitinPolys q src tgt χ R ↔
      (∃ e : E, oneHotSumAxiom (q := q) R e = f) ∨
      (∃ (e : E) (r s : ZMod q), r ≠ s ∧ oneHotExclAxiom R e r s = f) ∨
      (∃ (v : V) (b : Multigraph.incidence (orientedEnds src tgt) v → ZMod q),
        (∑ e : Multigraph.incidence (orientedEnds src tgt) v,
          orientedSign src tgt v e.val * b e) ≠ χ v ∧
        modQVertexClausePoly src tgt R v b = f) := by
  simp only [modQTseitinPolys, List.mem_append, List.mem_map, List.mem_flatMap,
    Finset.mem_toList, Finset.mem_univ, Finset.mem_filter, true_and, or_assoc]
  exact ⟨fun | Or.inl h => Or.inl h
             | Or.inr (Or.inl ⟨⟨e, r, s⟩, h, he⟩) => Or.inr (Or.inl ⟨e, r, s, h, he⟩)
             | Or.inr (Or.inr h) => Or.inr (Or.inr h),
         fun | Or.inl h => Or.inl h
             | Or.inr (Or.inl ⟨e, r, s, h, he⟩) => Or.inr (Or.inl ⟨(e, r, s), h, he⟩)
             | Or.inr (Or.inr h) => Or.inr (Or.inr h)⟩

private theorem totalDegree_X_le_one_mt {σ R : Type*} [CommRing R] (i : σ) :
    (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [X]; exact (totalDegree_monomial_le _ _).trans (by simp)

private theorem totalDegree_finsetSum_le_mt {ι σ R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (d : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d) : (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (totalDegree_add _ _).trans
      (max_le (h a (mem_insert_self a s)) (ih fun i hi ↦ h i (mem_insert_of_mem hi)))

private theorem totalDegree_finsetProd_le_mt {ι σ R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- Every one-hot sum axiom has total degree at most `1`. -/
theorem totalDegree_oneHotSumAxiom_le {q : ℕ} [NeZero q] (R : Type*) [CommRing R] (e : E) :
    (oneHotSumAxiom (q := q) R e).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (max_le
    (totalDegree_finsetSum_le_mt _ _ 1 fun r _ ↦ totalDegree_X_le_one_mt (e, r)) (by simp))

/-- Every mutual-exclusion axiom has total degree at most `2`. -/
theorem totalDegree_oneHotExclAxiom_le {q : ℕ} (R : Type*) [CommRing R] (e : E) (r s : ZMod q) :
    (oneHotExclAxiom R e r s).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans
    (Nat.add_le_add (totalDegree_X_le_one_mt (e, r)) (totalDegree_X_le_one_mt (e, s)))

/-- Every vertex-clause monomial has total degree at most the non-loop degree of vertex `v`. -/
theorem totalDegree_modQVertexClausePoly_le {q : ℕ} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (R : Type*) [CommRing R] (v : V)
    (b : Multigraph.incidence (orientedEnds src tgt) v → ZMod q) :
    (modQVertexClausePoly src tgt R v b).totalDegree ≤
      #(Multigraph.incidence (orientedEnds src tgt) v) :=
  (totalDegree_finsetProd_le_mt _ _).trans
    ((Finset.sum_le_sum fun e _ ↦ totalDegree_X_le_one_mt (e.val, b e)).trans (by simp))

private theorem totalDegree_modQVertexClausePoly_eq {q : ℕ} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (R : Type*) [CommRing R] [Nontrivial R] (v : V)
    (b : Multigraph.incidence (orientedEnds src tgt) v → ZMod q) :
    (modQVertexClausePoly src tgt R v b).totalDegree =
      #(Multigraph.incidence (orientedEnds src tgt) v) := by
  classical
  have hgen : ∀ s : Finset (Multigraph.incidence (orientedEnds src tgt) v),
      ∃ m : (E × ZMod q) →₀ ℕ,
        (∏ e ∈ s, (X (e.val, b e) : MvPolynomial (E × ZMod q) R)) = monomial m 1 ∧
        m.sum (fun _ n ↦ n) = #s := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp [monomial_zero'], by simp⟩
    | insert a s ha ih =>
      obtain ⟨m, hm, hdeg⟩ := ih
      exact ⟨Finsupp.single (a.val, b a) 1 + m,
        by rw [Finset.prod_insert ha, hm, X, monomial_mul_monomial, mul_one],
        by rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
          hdeg, Finset.card_insert_of_notMem ha, add_comm]⟩
  obtain ⟨m, hm, hdeg⟩ := hgen Finset.univ
  rw [modQVertexClausePoly, hm, totalDegree_monomial _ (one_ne_zero : (1 : R) ≠ 0), hdeg]; simp

section EncodingFinite

variable {q : ℕ} [NeZero q] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- If every vertex has non-loop degree at most `Δ`, then every polynomial in
`modQTseitinPolys q src tgt χ R ++ boolAxioms (E × ZMod q) R` has total degree at most `max Δ 2`. -/
theorem totalDegree_le_of_mem_modQTseitinPolys {src tgt : E → V} {χ : V → ZMod q} {R : Type*}
    [CommRing R] {Δ : ℕ} (hΔ : ∀ v : V, #(Multigraph.incidence (orientedEnds src tgt) v) ≤ Δ)
    {f : MvPolynomial (E × ZMod q) R}
    (hf : f ∈ modQTseitinPolys q src tgt χ R ++ boolAxioms (E × ZMod q) R) :
    f.totalDegree ≤ max Δ 2 := by
  rcases List.mem_append.1 hf with hf | hf
  · rcases (mem_modQTseitinPolys src tgt χ R).1 hf with
        ⟨e, rfl⟩ | ⟨e, r, s, _, rfl⟩ | ⟨v, b, _, rfl⟩
    · exact (totalDegree_oneHotSumAxiom_le R e).trans (by omega)
    · exact (totalDegree_oneHotExclAxiom_le R e r s).trans (le_max_right Δ 2)
    · exact (totalDegree_modQVertexClausePoly_le src tgt R v b).trans
        ((hΔ v).trans (le_max_left Δ 2))
  · obtain ⟨i, rfl⟩ := mem_boolAxioms.1 hf
    exact (totalDegree_boolAxiom_le i).trans (le_max_right Δ 2)

/-- **Boolean solution semantics**: over any nontrivial commutative ring, the Boolean solutions of
`modQTseitinPolys q src tgt χ R` correspond bijectively to edge assignments `a : E → ZMod q`
satisfying `modQDiv src tgt a = χ`. -/
theorem isBoolSolution_modQTseitinPolys_iff (src tgt : E → V) (χ : V → ZMod q)
    (R : Type*) [CommRing R] [Nontrivial R] (x : E × ZMod q → Bool) :
    IsBoolSolution (modQTseitinPolys q src tgt χ R) x ↔
      ∃ a : E → ZMod q, (∀ e r, x (e, r) = decide (r = a e)) ∧ modQDiv src tgt a = χ := by
  constructor
  · intro hsol
    have huniq : ∀ e : E, ∃ a : ZMod q, ∀ r : ZMod q, x (e, r) = decide (r = a) := fun e ↦ by
      have hsum := hsol _ ((mem_modQTseitinPolys src tgt χ R).2 (Or.inl ⟨e, rfl⟩))
      have hex : ∃ a : ZMod q, x (e, a) = true := by
        by_contra hnone; push Not at hnone
        have hzero : ∀ r : ZMod q, bitVal R (x (e, r)) = 0 := fun r ↦ by
          simp [Bool.eq_false_iff.2 (hnone r), bitVal]
        simp only [oneHotSumAxiom, map_sub, map_sum, map_one, eval_X, bitPoint, hzero,
          Finset.sum_const_zero, zero_sub, neg_eq_zero] at hsum
        exact one_ne_zero hsum
      obtain ⟨a, ha⟩ := hex
      refine ⟨a, fun r ↦ ?_⟩
      by_cases hra : r = a
      · simp [hra, ha]
      · have hmul := hsol _ ((mem_modQTseitinPolys src tgt χ R).2
          (Or.inr (Or.inl ⟨e, r, a, hra, rfl⟩)))
        simp only [oneHotExclAxiom, map_mul, eval_X, bitPoint, ha, bitVal] at hmul
        cases hxr : x (e, r) <;> simp [hra, hxr] at hmul ⊢
    choose a ha using huniq
    refine ⟨a, ha, funext fun v ↦ by_contra fun hne ↦ ?_⟩
    let b : Multigraph.incidence (orientedEnds src tgt) v → ZMod q := fun e ↦ a e.val
    have hb : (∑ e : Multigraph.incidence (orientedEnds src tgt) v,
        orientedSign src tgt v e.val * b e) ≠ χ v := by
      rw [Finset.sum_coe_sort _ (fun e ↦ orientedSign src tgt v e * a e),
        ← modQDiv_eq_sum_incidence]; exact hne
    have hcl := hsol _ ((mem_modQTseitinPolys src tgt χ R).2 (Or.inr (Or.inr ⟨v, b, hb, rfl⟩)))
    exact one_ne_zero ((show eval (bitPoint x) (modQVertexClausePoly src tgt R v b) = 1 from by
      simp only [modQVertexClausePoly, map_prod, eval_X, bitPoint]
      exact Finset.prod_eq_one fun e _ ↦ by simp [b, ha, bitVal]) ▸ hcl)
  · rintro ⟨a, ha, hdiv⟩ f hf
    rcases (mem_modQTseitinPolys src tgt χ R).1 hf with
        ⟨e, rfl⟩ | ⟨e, r, s, hrs, rfl⟩ | ⟨v, b, hb, rfl⟩
    · simp only [oneHotSumAxiom, map_sub, map_sum, map_one, eval_X, bitPoint, ha]
      simp [show ∀ r : ZMod q, bitVal R (decide (r = a e)) = if r = a e then (1 : R) else 0 from
        fun r ↦ by by_cases hr : r = a e <;> simp [hr, bitVal]]
    · simp only [oneHotExclAxiom, map_mul, eval_X, bitPoint, ha]
      by_cases hr : r = a e
      · simp [hr, show s ≠ a e from fun h ↦ hrs (hr.trans h.symm), bitVal]
      · simp [hr, bitVal]
    · simp only [modQVertexClausePoly, map_prod, eval_X, bitPoint, ha]
      obtain ⟨e, he⟩ : ∃ e : Multigraph.incidence (orientedEnds src tgt) v, b e ≠ a e.val := by
        by_contra hall; push Not at hall; apply hb
        rw [Finset.sum_congr rfl fun e _ ↦ by rw [hall e],
          Finset.sum_coe_sort _ (fun e ↦ orientedSign src tgt v e * a e),
          ← modQDiv_eq_sum_incidence, congrFun hdiv v]
      exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he, bitVal])

/-- **Unsatisfiability**: whenever `∑ v, χ v ≠ 0` in `ZMod q`, the mod-`q` Tseitin system has no
Boolean solution over any nontrivial commutative ring. -/
theorem not_isBoolSolution_modQTseitinPolys {src tgt : E → V} {χ : V → ZMod q}
    {R : Type*} [CommRing R] [Nontrivial R] (hχ : ∑ v : V, χ v ≠ 0)
    (x : E × ZMod q → Bool) : ¬ IsBoolSolution (modQTseitinPolys q src tgt χ R) x := fun hx ↦ by
  obtain ⟨a, _, hdiv⟩ := (isBoolSolution_modQTseitinPolys_iff src tgt χ R x).1 hx
  exact hχ (hdiv ▸ sum_modQDiv_eq_zero src tgt a)

end EncodingFinite

end Encoding

/-! ### Constant-degree Nullstellensatz and PC refutations in characteristic `p` -/

section CharPUpperBound

section CharPHelpers

variable {σ R : Type*} [CommRing R] {F : List (MvPolynomial σ R)}

private theorem ns_isProof_add_degree {P Q : Fin F.length → MvPolynomial σ R}
    {p q : MvPolynomial σ R} {d : ℕ} (hP : NS.IsProof F P p) (hPd : NS.degree F P ≤ d)
    (hQ : NS.IsProof F Q q) (hQd : NS.degree F Q ≤ d) :
    ∃ M, NS.IsProof F M (p + q) ∧ NS.degree F M ≤ d := by
  refine ⟨fun i ↦ P i + Q i, hP.add hQ, NS.degree_le_iff.2 fun i hi ↦ ?_⟩
  have hP' := NS.degree_le_iff.1 hPd i; have hQ' := NS.degree_le_iff.1 hQd i
  by_cases hPi : P i = 0
  · rw [hPi, zero_add] at hi ⊢; exact hQ' hi
  · by_cases hQi : Q i = 0
    · rw [hQi, add_zero] at hi ⊢; exact hP' hPi
    · have := hP' hPi; have := hQ' hQi; have := totalDegree_add (P i) (Q i); omega

private theorem ns_isProof_mul_left_degree {P : Fin F.length → MvPolynomial σ R}
    {q : MvPolynomial σ R} {d : ℕ} (hP : NS.IsProof F P q) (hPd : NS.degree F P ≤ d)
    (r : MvPolynomial σ R) : ∃ M, NS.IsProof F M (r * q) ∧ NS.degree F M ≤ d + r.totalDegree := by
  refine ⟨fun i ↦ r * P i, hP.mul_left r, NS.degree_le_iff.2 fun i hi ↦ ?_⟩
  have := NS.degree_le_iff.1 hPd i (right_ne_zero_of_mul hi); have := totalDegree_mul r (P i); omega

private theorem ns_isProof_finsetSum_degree {ι : Type*} (s : Finset ι) (q : ι → MvPolynomial σ R)
    (d : ℕ) (hq : ∀ i ∈ s, ∃ P, NS.IsProof F P (q i) ∧ NS.degree F P ≤ d) :
    ∃ P, NS.IsProof F P (∑ i ∈ s, q i) ∧ NS.degree F P ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp [NS.IsProof], NS.degree_le_iff.2 fun _ h ↦ absurd rfl h⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨Pa, hPa, hPad⟩ := hq a (mem_insert_self a s)
    obtain ⟨Ps, hPs, hPsd⟩ := ih fun i hi ↦ hq i (mem_insert_of_mem hi)
    exact ns_isProof_add_degree hPa hPad hPs hPsd

end CharPHelpers

variable {V E K : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

private theorem ns_isProof_one_sub_prod_sumX {p : ℕ} [NeZero p] {src tgt : E → V} {χ : V → ZMod p}
    [CommRing K] (S : Finset E) :
    ∃ P, NS.IsProof (modQTseitinPolys p src tgt χ K) P
        (1 - ∏ e ∈ S, ∑ r : ZMod p, (X (e, r) : MvPolynomial (E × ZMod p) K)) ∧
      NS.degree (modQTseitinPolys p src tgt χ K) P ≤ #S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp [NS.IsProof], NS.degree_le_iff.2 fun _ h ↦ absurd rfl h⟩
  | insert e₀ S he₀ ih =>
    rw [Finset.prod_insert he₀, Finset.card_insert_of_notMem he₀]
    obtain ⟨Ps, hPs, hPsd⟩ := ih
    let sPoly : E → MvPolynomial (E × ZMod p) K := fun e ↦ ∑ r : ZMod p, X (e, r)
    have hprod_deg : (-(∏ e ∈ S, sPoly e)).totalDegree ≤ #S := by
      rw [totalDegree_neg]
      exact (totalDegree_finsetProd_le_mt S sPoly).trans
        ((Finset.sum_le_sum fun e _ ↦ totalDegree_finsetSum_le_mt _ _ 1
          fun r _ ↦ totalDegree_X_le_one_mt (e, r)).trans (by simp))
    obtain ⟨P₀, hP₀, hP₀d⟩ := NS.exists_isProof_of_sum ({()} : Finset Unit)
      (fun _ ↦ oneHotSumAxiom (q := p) K e₀) (fun _ ↦ -(∏ e ∈ S, sPoly e))
      (fun _ _ ↦ (mem_modQTseitinPolys src tgt χ K).2 (Or.inl ⟨e₀, rfl⟩)) (d := #S + 1)
      (fun _ _ _ ↦ by have := totalDegree_oneHotSumAxiom_le (q := p) K e₀; omega)
    rw [show (∑ _t ∈ ({()} : Finset Unit), oneHotSumAxiom (q := p) K e₀ * -(∏ e ∈ S, sPoly e)) =
        (1 - sPoly e₀) * (∏ e ∈ S, sPoly e) from by
      simp only [Finset.sum_singleton, oneHotSumAxiom, sPoly]; ring] at hP₀
    obtain ⟨P, hP, hPd⟩ := ns_isProof_add_degree hP₀ hP₀d hPs (hPsd.trans (Nat.le_succ _))
    exact ⟨P, by rwa [show (1 - sPoly e₀) * (∏ e ∈ S, sPoly e) + (1 - ∏ e ∈ S, sPoly e) =
      1 - sPoly e₀ * ∏ e ∈ S, sPoly e by ring] at hP, hPd⟩

/-- **Characteristic-`p` Nullstellensatz upper bound**: over any field `K` of characteristic `p`, a
mod-`p` Tseitin system on a multigraph of maximum non-loop degree at most `Δ` with nonzero total
charge admits a Nullstellensatz refutation of degree at most `Δ`, without Boolean axioms. -/
theorem ns_refutableInDegree_modQTseitinPolys_of_charP {p : ℕ} [NeZero p]
    {src tgt : E → V} {χ : V → ZMod p} [Field K] [CharP K p] {Δ : ℕ}
    (hΔ : ∀ v : V, #(Multigraph.incidence (orientedEnds src tgt) v) ≤ Δ)
    (hχ : ∑ v : V, χ v ≠ 0) :
    NS.RefutableInDegree (modQTseitinPolys p src tgt χ K) Δ := by
  let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  let sPoly : E → MvPolynomial (E × ZMod p) K := fun e ↦ ∑ r : ZMod p, X (e, r)
  let valPoly : E → MvPolynomial (E × ZMod p) K := fun e ↦ ∑ r : ZMod p, C (φ r) * X (e, r)
  let cV (v : V) (e : E) : MvPolynomial (E × ZMod p) K :=
    C (φ (orientedSign src tgt v e)) * valPoly e
  let L : V → MvPolynomial (E × ZMod p) K := fun v ↦
    (∑ e ∈ Multigraph.incidence (orientedEnds src tgt) v, cV v e) - C (φ (χ v))
  have hcVdeg : ∀ v e, (cV v e).totalDegree ≤ 1 := fun v e ↦
    (totalDegree_mul _ _).trans (by
      rw [totalDegree_C, zero_add]
      exact totalDegree_finsetSum_le_mt _ _ 1 fun r _ ↦
        (totalDegree_mul _ _).trans
          (by rw [totalDegree_C, zero_add]; exact totalDegree_X_le_one_mt _))
  have hLv : ∀ v : V, ∃ P, NS.IsProof (modQTseitinPolys p src tgt χ K) P (L v) ∧
      NS.degree (modQTseitinPolys p src tgt χ K) P ≤ Δ := fun v ↦ by
    set I := Multigraph.incidence (orientedEnds src tgt) v
    let M : MvPolynomial (E × ZMod p) K :=
      (∑ e₀ ∈ I, cV v e₀ * ∏ e ∈ I.erase e₀, sPoly e) - C (φ (χ v)) * ∏ e ∈ I, sPoly e
    obtain ⟨P₁, hP₁, hP₁d⟩ := ns_isProof_finsetSum_degree I
      (fun e₀ ↦ cV v e₀ * (1 - ∏ e ∈ I.erase e₀, sPoly e)) #I fun e₀ he₀ ↦ by
        obtain ⟨P₀, hP₀, hP₀d⟩ := ns_isProof_one_sub_prod_sumX (src := src) (tgt := tgt)
          (χ := χ) (K := K) (I.erase e₀)
        obtain ⟨P', hP', hP'd⟩ := ns_isProof_mul_left_degree hP₀ hP₀d (cV v e₀)
        have := hcVdeg v e₀; have := Finset.card_erase_add_one he₀
        exact ⟨P', hP', hP'd.trans (by omega)⟩
    obtain ⟨P₀, hP₀, hP₀d⟩ := ns_isProof_one_sub_prod_sumX (src := src) (tgt := tgt)
      (χ := χ) (K := K) I
    obtain ⟨P₂, hP₂, hP₂d⟩ := ns_isProof_mul_left_degree hP₀ hP₀d (-C (φ (χ v)))
    rw [totalDegree_neg, totalDegree_C, add_zero] at hP₂d
    obtain ⟨Pdiff, hPdiff, hPdiffd⟩ := ns_isProof_add_degree hP₁ hP₁d hP₂ hP₂d
    rw [show (∑ e₀ ∈ I, cV v e₀ * (1 - ∏ e ∈ I.erase e₀, sPoly e)) +
        (-C (φ (χ v))) * (1 - ∏ e ∈ I, sPoly e) = L v - M from by
      simp only [L, M]
      rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun e₀ _ ↦
        (by ring : cV v e₀ - cV v e₀ * ∏ e ∈ I.erase e₀, sPoly e =
          cV v e₀ * (1 - ∏ e ∈ I.erase e₀, sPoly e))]; ring] at hPdiff
    have hprod_s : (∏ e ∈ I, sPoly e) = ∑ b : I → ZMod p, modQVertexClausePoly src tgt K v b := by
      rw [← Finset.prod_coe_sort I sPoly]
      exact Fintype.prod_sum fun (e : I) (r : ZMod p) ↦ (X (e.val, r) : MvPolynomial (E × ZMod p) K)
    have hprod_val : ∀ e₀ : I, valPoly e₀.val * (∏ e ∈ I.erase e₀.val, sPoly e) =
        ∑ b : I → ZMod p, C (φ (b e₀)) * modQVertexClausePoly src tgt K v b := fun e₀ ↦ by
      have hprod_eq : valPoly e₀.val * (∏ e ∈ I.erase e₀.val, sPoly e) =
          ∏ e : I, ∑ r : ZMod p, (if e = e₀ then C (φ r) else 1) * X (e.val, r) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
        refine congrArg₂ (· * ·) (by simp [valPoly]) (Finset.prod_bij
          (fun e he ↦ ⟨e, Finset.mem_of_mem_erase he⟩)
          (fun e he ↦ Finset.mem_erase.2
            ⟨fun h ↦ (Finset.mem_erase.1 he).left (congrArg Subtype.val h), Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun ⟨e, he⟩ hne ↦ ⟨e, Finset.mem_erase.2
            ⟨fun h ↦ (Finset.mem_erase.1 hne).left (Subtype.ext h), he⟩, rfl⟩)
          (fun e he ↦ by
            have hne : (⟨e, Finset.mem_of_mem_erase he⟩ : I) ≠ e₀ :=
              fun h ↦ (Finset.mem_erase.1 he).left (congrArg Subtype.val h)
            simp [sPoly, hne]))
      rw [hprod_eq, Fintype.prod_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by
        rw [Finset.prod_mul_distrib]; congr 1
        rw [Finset.prod_eq_single e₀ (fun e _ hne ↦ by simp [hne]) (fun h ↦ absurd (mem_univ _) h)]
        simp
    let ldiv : (I → ZMod p) → ZMod p := fun b ↦ ∑ e₀ : I, orientedSign src tgt v e₀.val * b e₀
    let bad : Finset (I → ZMod p) := Finset.univ.filter fun b ↦ ldiv b ≠ χ v
    have hM_bad : M = ∑ b ∈ bad, modQVertexClausePoly src tgt K v b * C (φ (ldiv b - χ v)) := by
      have hsum1 : ∑ e₀ ∈ I, cV v e₀ * ∏ e ∈ I.erase e₀, sPoly e =
          ∑ b : I → ZMod p, C (φ (ldiv b)) * modQVertexClausePoly src tgt K v b := by
        rw [← Finset.sum_coe_sort I (fun e₀ ↦ cV v e₀ * ∏ e ∈ I.erase e₀, sPoly e),
          Finset.sum_congr rfl fun e₀ _ ↦ by rw [show cV v e₀.val * ∏ e ∈ I.erase e₀.val, sPoly e =
            C (φ (orientedSign src tgt v e₀.val)) * (valPoly e₀.val * ∏ e ∈ I.erase e₀.val, sPoly e)
            from mul_assoc _ _ _, hprod_val e₀, Finset.mul_sum], Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ ↦ by
          simp_rw [← mul_assoc, ← C_mul, ← map_mul]; rw [← Finset.sum_mul, map_sum, map_sum]
      have hM_eq : M = ∑ b : I → ZMod p,
          modQVertexClausePoly src tgt K v b * C (φ (ldiv b - χ v)) := by
        simp only [M, hsum1, hprod_s, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [map_sub, map_sub]; ring
      rw [hM_eq]; symm
      refine Finset.sum_subset (subset_univ _) fun b _ hb ↦ ?_
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hb
      rw [hb, sub_self, map_zero, C_0, mul_zero]
    obtain ⟨PM, hPM, hPMd⟩ := NS.exists_isProof_of_sum bad (modQVertexClausePoly src tgt K v)
      (fun b ↦ C (φ (ldiv b - χ v))) (fun b hb ↦ (mem_modQTseitinPolys src tgt χ K).2
        (Or.inr (Or.inr ⟨v, b, (Finset.mem_filter.1 hb).right, rfl⟩))) (d := #I)
      (fun b _ _ ↦ by rw [totalDegree_C, add_zero]; exact totalDegree_modQVertexClausePoly_le ..)
    rw [← hM_bad] at hPM
    obtain ⟨PL, hPL, hPLd⟩ := ns_isProof_add_degree hPdiff hPdiffd hPM hPMd
    rw [sub_add_cancel] at hPL; exact ⟨PL, hPL, hPLd.trans (hΔ v)⟩
  obtain ⟨Psum, hPsum, hPsumd⟩ := ns_isProof_finsetSum_degree Finset.univ L Δ fun v _ ↦ hLv v
  have hsumL_eq : ∑ v : V, L v = C (-φ (∑ v : V, χ v)) := by
    simp only [L, Finset.sum_sub_distrib]
    have hhand : ∑ v : V, ∑ e ∈ Multigraph.incidence (orientedEnds src tgt) v, cV v e = 0 := by
      simp_rw [show ∀ v : V, ∑ e ∈ Multigraph.incidence (orientedEnds src tgt) v, cV v e =
          ∑ e : E, cV v e from fun v ↦ Finset.sum_subset (subset_univ _) fun e _ he ↦ by
        simp only [cV, orientedSign_eq_zero_of_notMem_incidence src tgt he, map_zero, zero_mul]]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun e _ ↦ by
        simp only [cV]; rw [← Finset.sum_mul, ← map_sum, ← map_sum, sum_orientedSign_eq_zero,
          map_zero, C_0, zero_mul]
    rw [hhand, zero_sub, ← map_sum, ← map_sum, map_neg]
  rw [hsumL_eq] at hPsum
  have hφ_ne : φ (∑ v : V, χ v) ≠ 0 := fun h0 ↦ hχ ((ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt
    ((CharP.cast_eq_zero_iff K p _).1 (by simpa only [φ, ZMod.castHom_apply, ZMod.cast_eq_val]
      using h0)) (ZMod.val_lt _)))
  obtain ⟨Pfin, hPfin, hPfind⟩ := ns_isProof_mul_left_degree hPsum hPsumd (C (-φ (∑ v : V, χ v))⁻¹)
  rw [show C (-φ (∑ v : V, χ v))⁻¹ * C (-φ (∑ v : V, χ v)) =
    (1 : MvPolynomial (E × ZMod p) K) from by
    rw [← C_mul, inv_mul_cancel₀ (neg_ne_zero.2 hφ_ne), C_1]] at hPfin
  rw [totalDegree_C, add_zero] at hPfind; exact ⟨Pfin, hPfin, hPfind⟩

/-- Characteristic-`p` Nullstellensatz upper bound with Boolean axioms appended. -/
theorem ns_refutableInDegree_modQTseitinPolys_append_boolAxioms_of_charP {p : ℕ} [NeZero p]
    {src tgt : E → V} {χ : V → ZMod p} [Field K] [CharP K p] {Δ : ℕ}
    (hΔ : ∀ v : V, #(Multigraph.incidence (orientedEnds src tgt) v) ≤ Δ)
    (hχ : ∑ v : V, χ v ≠ 0) :
    NS.RefutableInDegree (modQTseitinPolys p src tgt χ K ++ boolAxioms (E × ZMod p) K) Δ :=
  (ns_refutableInDegree_modQTseitinPolys_of_charP hΔ hχ).mono
    (List.subset_append_left _ _) (le_refl Δ)

/-- Characteristic-`p` Polynomial Calculus upper bound with Boolean axioms appended. -/
theorem pc_refutableInDegree_modQTseitinPolys_of_charP {p : ℕ} [NeZero p]
    {src tgt : E → V} {χ : V → ZMod p} [Field K] [CharP K p] {Δ : ℕ}
    (hΔ : ∀ v : V, #(Multigraph.incidence (orientedEnds src tgt) v) ≤ Δ)
    (hχ : ∑ v : V, χ v ≠ 0) :
    PC.RefutableInDegree (modQTseitinPolys p src tgt χ K ++ boolAxioms (E × ZMod p) K) Δ :=
  PC.RefutableInDegree.of_ns
    (ns_refutableInDegree_modQTseitinPolys_append_boolAxioms_of_charP hΔ hχ)

/-- Specialization of the characteristic-`p` Nullstellensatz upper bound to `ZMod p` for prime `p`.
-/
theorem ns_refutableInDegree_modQTseitinPolys_zmod {p : ℕ} [Fact p.Prime]
    {src tgt : E → V} {χ : V → ZMod p} {Δ : ℕ}
    (hΔ : ∀ v : V, #(Multigraph.incidence (orientedEnds src tgt) v) ≤ Δ)
    (hχ : ∑ v : V, χ v ≠ 0) :
    NS.RefutableInDegree (modQTseitinPolys p src tgt χ (ZMod p)) Δ :=
  ns_refutableInDegree_modQTseitinPolys_of_charP hΔ hχ

end CharPUpperBound

/-! ### Base change for Polynomial Calculus refutations -/

section BaseChange

private theorem pc_isProof_map_ringHom {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {F ls : List (MvPolynomial σ R)} (h : PC.IsProof F ls) :
    PC.IsProof (F.map (MvPolynomial.map f)) (ls.map (MvPolynomial.map f)) := by
  induction h with
  | nil => exact PC.IsProof.nil
  | mem _ hp ih => exact PC.IsProof.mem ih (List.mem_map_of_mem hp)
  | linear a b _ hp hq ih =>
    simpa only [List.map_cons, map_add, map_mul, MvPolynomial.map_C] using
      PC.IsProof.linear (f a) (f b) ih (List.mem_map_of_mem hp) (List.mem_map_of_mem hq)
  | mulVar v _ hp ih =>
    simpa only [List.map_cons, map_mul, MvPolynomial.map_X] using
      PC.IsProof.mulVar v ih (List.mem_map_of_mem hp)

/-- **Base-change stability of Polynomial Calculus degree**: mapping coefficients along any ring
homomorphism `f : R →+* S` preserves Polynomial Calculus refutability in degree at most `d`. -/
theorem pc_refutableInDegree_map_ringHom {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {F : List (MvPolynomial σ R)} {d : ℕ} (h : PC.RefutableInDegree F d) :
    PC.RefutableInDegree (F.map (MvPolynomial.map f)) d := by
  obtain ⟨ls, hls, h1, hdeg⟩ := h
  refine ⟨ls.map (MvPolynomial.map f), pc_isProof_map_ringHom f hls,
    by simpa only [map_one] using List.mem_map_of_mem (f := MvPolynomial.map f) h1, ?_⟩
  rw [PC.degree_le_iff] at hdeg ⊢
  intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact (Finset.sup_mono (MvPolynomial.support_map_subset f q)).trans (hdeg q hq)

end BaseChange

/-! ### Fourier invariant method and BGIP degree lower bound -/

section FourierLowerBound

variable {V E K L : Type*}

/-! #### Splitting-field primitive roots of unity, additive characters, and support -/

private theorem exists_primitiveRoot_splittingField {q : ℕ} [NeZero q] [Field K]
    (hq : (q : K) ≠ 0) :
    ∃ ζ : (Polynomial.X ^ q - 1 : Polynomial K).SplittingField, IsPrimitiveRoot ζ q := by
  classical
  set L := (Polynomial.X ^ q - 1 : Polynomial K).SplittingField
  let f : Polynomial L := Polynomial.X ^ q - 1
  have hqL : (q : L) ≠ 0 := by
    rw [← map_natCast (algebraMap K L)]
    exact (map_ne_zero_iff (algebraMap K L) (RingHom.injective _)).2 hq
  have hsep : f.Separable := by
    simpa only [f, map_one] using Polynomial.separable_X_pow_sub_C (1 : L) hqL one_ne_zero
  have hsplits : f.Splits := by
    have hs : (Polynomial.map (algebraMap K L) (Polynomial.X ^ q - 1)).Splits :=
      Polynomial.SplittingField.splits (Polynomial.X ^ q - 1 : Polynomial K)
    simpa only [f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
      using hs
  have hcard_fin : (Polynomial.nthRoots q (1 : L)).toFinset.card = q := by
    have hcard : f.roots.card = q := by
      rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits]
      simpa only [f, map_one] using Polynomial.natDegree_X_pow_sub_C (n := q) (1 : L)
    have hnth : Polynomial.nthRoots q (1 : L) = f.roots := rfl
    rw [hnth, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep), hcard]
  have hcard_units : Nat.card (rootsOfUnity q L) = q := by
    have hbij : Function.Bijective (fun u : rootsOfUnity q L ↦ (⟨((u.val : Lˣ) : L), by
        rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (NeZero.pos q)]
        simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
          congrArg Units.val ((mem_rootsOfUnity q u.val).1 u.property)⟩ :
        (Polynomial.nthRoots q (1 : L)).toFinset)) :=
      ⟨fun a b hab ↦ Subtype.ext (Units.ext (congrArg Subtype.val hab)), fun ⟨x, hx⟩ ↦ by
        rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (NeZero.pos q)] at hx
        have hx0 : x ≠ 0 := fun h0 ↦ by
          rw [h0, zero_pow (NeZero.ne q)] at hx; exact zero_ne_one hx
        exact ⟨⟨Units.mk0 x hx0, (mem_rootsOfUnity q (Units.mk0 x hx0)).2
          (Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
            using hx))⟩, Subtype.ext rfl⟩⟩
    rw [Nat.card_eq_of_bijective _ hbij, Nat.card_eq_fintype_card, Fintype.card_coe, hcard_fin]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := rootsOfUnity q L)
  have hord : orderOf ((g.val : Lˣ) : L) = q := by
    rw [orderOf_units, Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hg, hcard_units]
  exact ⟨((g.val : Lˣ) : L), (IsPrimitiveRoot.iff_def ((g.val : Lˣ) : L) q).2
    ⟨by have h1 := pow_orderOf_eq_one ((g.val : Lˣ) : L); rwa [hord] at h1,
     fun l hl ↦ by have h2 := orderOf_dvd_of_pow_eq_one hl; rwa [hord] at h2⟩⟩

section FourierChar

variable {q : ℕ} [NeZero q]

private def zmodChar [CommRing L] (ζ : L) (a : ZMod q) : L := ζ ^ a.val

private theorem zmodChar_add [CommRing L] {ζ : L} (hζ : IsPrimitiveRoot ζ q) (a b : ZMod q) :
    zmodChar ζ (a + b) = zmodChar ζ a * zmodChar ζ b := by
  simp only [zmodChar, ZMod.val_add, ← pow_add]
  conv_rhs =>
    rw [← Nat.mod_add_div (a.val + b.val) q, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

private theorem zmodChar_eq_one_iff [CommRing L] {ζ : L} (hζ : IsPrimitiveRoot ζ q) (a : ZMod q) :
    zmodChar ζ a = 1 ↔ a = 0 := by
  rw [zmodChar, hζ.pow_eq_one_iff_dvd]
  exact ⟨fun hdvd ↦ (ZMod.val_eq_zero a).1 (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt a)),
    by rintro rfl; simp⟩

private theorem sum_zmodChar_mul [Field L] {ζ : L} (hζ : IsPrimitiveRoot ζ q) (a : ZMod q) :
    ∑ k : ZMod q, zmodChar ζ (k * a) = if a = 0 then (q : L) else 0 := by
  by_cases ha : a = 0
  · simp [ha, zmodChar, ZMod.card]
  · simp only [ha, ↓reduceIte]
    have hshift : zmodChar ζ a * ∑ k : ZMod q, zmodChar ζ (k * a) =
        ∑ k : ZMod q, zmodChar ζ (k * a) := by
      rw [Finset.mul_sum]
      exact (Finset.sum_congr rfl fun k _ ↦ by
          rw [← zmodChar_add hζ]; congr 1; simp only [Equiv.coe_addRight]; ring).trans
        (Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) fun k ↦ zmodChar ζ (k * a))
    exact (mul_eq_zero.1 (by rw [sub_mul, one_mul, hshift, sub_self] :
      (zmodChar ζ a - 1) * ∑ k : ZMod q, zmodChar ζ (k * a) = 0)).resolve_left
      (sub_ne_zero.2 fun h ↦ ha ((zmodChar_eq_one_iff hζ a).1 h))

end FourierChar

private def zmodSupp {α : Type*} {q : ℕ} [Fintype α] (f : α → ZMod q) : Finset α :=
  Finset.univ.filter fun i ↦ f i ≠ 0

private theorem zmodSupp_zero {α : Type*} {q : ℕ} [Fintype α] :
    zmodSupp (α := α) (q := q) 0 = ∅ := by simp [zmodSupp]

private theorem zmodSupp_neg {α : Type*} {q : ℕ} [Fintype α] (f : α → ZMod q) :
    zmodSupp (-f) = zmodSupp f := by ext i; simp [zmodSupp]

private theorem card_zmodSupp_add_le {α : Type*} {q : ℕ} [Fintype α] (f g : α → ZMod q) :
    #(zmodSupp (f + g)) ≤ #(zmodSupp f) + #(zmodSupp g) := by
  classical
  refine (Finset.card_le_card fun i hi ↦ ?_).trans (Finset.card_union_le _ _)
  simp only [zmodSupp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
    Finset.mem_union] at hi ⊢
  by_contra h; push Not at h; exact hi (by rw [h.left, h.right, add_zero])

private theorem card_zmodSupp_sub_le {α : Type*} {q : ℕ} [Fintype α] (f g : α → ZMod q) :
    #(zmodSupp (f - g)) ≤ #(zmodSupp f) + #(zmodSupp g) := by
  rw [sub_eq_add_neg]; simpa only [zmodSupp_neg] using card_zmodSupp_add_le f (-g)

private theorem card_zmodSupp_single_le {α : Type*} {q : ℕ} [Fintype α] [DecidableEq α]
    (i : α) (k : ZMod q) : #(zmodSupp (Pi.single i k : α → ZMod q)) ≤ 1 := by
  refine (Finset.card_le_card fun j hj ↦ ?_).trans (by simp : #({i} : Finset α) ≤ 1)
  simp only [zmodSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hj ⊢
  by_contra hne; exact hj (by simp [Pi.single_eq_of_ne hne])

/-! #### Fourier algebra homomorphism and edge-support degree bound -/

section FourierAlg

variable {q : ℕ} [NeZero q] [DecidableEq E] [Field L]

private noncomputable def fourierVar (ζ : L) (e : E) (r : ZMod q) :
    AddMonoidAlgebra L (E → ZMod q) :=
  (q : L)⁻¹ • ∑ k : ZMod q,
    AddMonoidAlgebra.single (Pi.single e k : E → ZMod q) (zmodChar ζ (-(k * r)))

private noncomputable def fourierHom (ζ : L) :
    MvPolynomial (E × ZMod q) L →ₐ[L] AddMonoidAlgebra L (E → ZMod q) :=
  MvPolynomial.aeval fun p ↦ fourierVar ζ p.fst p.snd

private theorem fourierVar_mul_fourierVar {ζ : L} (hζ : IsPrimitiveRoot ζ q) (hq : (q : L) ≠ 0)
    (e : E) (r s : ZMod q) :
    fourierVar ζ e r * fourierVar ζ e s = if r = s then fourierVar ζ e r else 0 := by
  let sg (k : ZMod q) (c : L) : AddMonoidAlgebra L (E → ZMod q) :=
    AddMonoidAlgebra.single (Pi.single e k) c
  unfold fourierVar; rw [smul_mul_smul_comm, Finset.sum_mul]
  simp_rw [Finset.mul_sum, AddMonoidAlgebra.single_mul_single, ← Pi.single_add, ← zmodChar_add hζ]
  rw [show (∑ k₁ : ZMod q, ∑ k₂ : ZMod q, sg (k₁ + k₂) (zmodChar ζ (-(k₁ * r) + -(k₂ * s)))) =
      ∑ k : ZMod q, sg k (zmodChar ζ (-(k * s)) * ∑ k₁ : ZMod q, zmodChar ζ (k₁ * (s - r))) from by
    rw [Finset.sum_congr rfl fun k₁ _ ↦
        (Finset.sum_congr rfl fun k₂ _ ↦ by
          change sg (k₁ + k₂) (zmodChar ζ (-(k₁ * r) + -(k₂ * s))) =
            sg (k₁ + k₂) (zmodChar ζ (-(k₁ * r) + -((k₁ + k₂ - k₁) * s)))
          rw [add_sub_cancel_left]).trans
          (Equiv.sum_comp (Equiv.addLeft k₁) fun k ↦
            sg k (zmodChar ζ (-(k₁ * r) + -((k - k₁) * s)))), Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (∑ k₁ : ZMod q, sg k (zmodChar ζ (-(k₁ * r) + -((k - k₁) * s)))) =
        sg k (∑ k₁ : ZMod q, zmodChar ζ (-(k₁ * r) + -((k - k₁) * s))) from
      (map_sum (AddMonoidAlgebra.singleAddHom (Pi.single e k : E → ZMod q)) _ _).symm]
    congr 1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k₁ _ ↦ by rw [← zmodChar_add hζ]; congr 1; ring]
  by_cases hrs : r = s
  · subst hrs; simp only [↓reduceIte, sub_self, sum_zmodChar_mul hζ, Finset.smul_sum, sg]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [AddMonoidAlgebra.smul_single, AddMonoidAlgebra.smul_single, smul_eq_mul, smul_eq_mul]
      congr 1; field_simp [hq]
  · simp only [hrs, ↓reduceIte, sum_zmodChar_mul hζ, sub_ne_zero.2 (Ne.symm hrs), mul_zero, sg,
      AddMonoidAlgebra.single_zero, Finset.sum_const_zero, smul_zero]

private theorem fourierHom_oneHotSumAxiom {ζ : L} (hζ : IsPrimitiveRoot ζ q) (hq : (q : L) ≠ 0)
    (e : E) : fourierHom ζ (oneHotSumAxiom (q := q) L e) = 0 := by
  rw [oneHotSumAxiom, map_sub, map_sum, map_one]
  simp only [fourierHom, MvPolynomial.aeval_X, fourierVar]; rw [← Finset.smul_sum, Finset.sum_comm]
  simp_rw [show ∀ k : ZMod q,
      ∑ r : ZMod q, AddMonoidAlgebra.single (Pi.single e k : E → ZMod q) (zmodChar ζ (-(k * r))) =
        if k = 0 then AddMonoidAlgebra.single (0 : E → ZMod q) (q : L) else 0 from fun k ↦ by
    rw [show (∑ r : ZMod q, AddMonoidAlgebra.single (Pi.single e k : E → ZMod q)
        (zmodChar ζ (-(k * r)))) = AddMonoidAlgebra.single (Pi.single e k : E → ZMod q)
          (∑ r : ZMod q, zmodChar ζ (-(k * r))) from
      (map_sum (AddMonoidAlgebra.singleAddHom (Pi.single e k : E → ZMod q)) _ _).symm,
      Finset.sum_congr rfl fun r _ ↦ (by congr 1; ring : zmodChar ζ (-(k * r)) =
        zmodChar ζ (r * (-k))), sum_zmodChar_mul hζ]
    by_cases hk : k = 0 <;> simp [hk]]
  rw [Finset.sum_ite_eq' Finset.univ (0 : ZMod q)]
  simp only [Finset.mem_univ, ↓reduceIte, AddMonoidAlgebra.smul_single, smul_eq_mul,
    inv_mul_cancel₀ hq, ← AddMonoidAlgebra.one_def, sub_self]

private theorem exists_mem_support_of_mem_support_sum {ι α R : Type*} [AddCommMonoid R]
    {s : Finset ι} {f : ι → α →₀ R} {a : α} (ha : a ∈ (∑ i ∈ s, f i).support) :
    ∃ i ∈ s, a ∈ (f i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ha
  | insert x s hx ih =>
    rw [Finset.sum_insert hx] at ha
    rcases Finset.mem_union.1 (Finsupp.support_add ha) with h | h
    · exact ⟨x, mem_insert_self x s, h⟩
    · obtain ⟨i, hi, hai⟩ := ih h; exact ⟨i, mem_insert_of_mem hi, hai⟩

private theorem card_zmodSupp_le_of_mem_support_fourierHom [Fintype E] (ζ : L)
    (P : MvPolynomial (E × ZMod q) L) {γ : E → ZMod q}
    (hγ : γ ∈ (fourierHom ζ P).coeff.support) : #(zmodSupp γ) ≤ P.totalDegree := by
  have hmulSup : ∀ {x y : AddMonoidAlgebra L (E → ZMod q)} {δ},
      δ ∈ (x * y).coeff.support → ∃ γ₁ ∈ x.coeff.support, ∃ γ₂ ∈ y.coeff.support, γ₁ + γ₂ = δ :=
    fun {x y δ} hδ ↦ by
      rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul] at hδ
      obtain ⟨γ₁, hγ₁, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hδ
      obtain ⟨γ₂, hγ₂, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      exact ⟨γ₁, hγ₁, γ₂, hγ₂, by_contra fun hne ↦ h2 (by simp [hne])⟩
  have hvar : ∀ (e : E) (r : ZMod q) {δ : E → ZMod q},
      δ ∈ (fourierVar ζ e r).coeff.support → #(zmodSupp δ) ≤ 1 := fun e r δ hδ ↦ by
    rw [fourierVar, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_sum] at hδ
    obtain ⟨k, _, hk⟩ := exists_mem_support_of_mem_support_sum (Finsupp.support_smul hδ)
    rw [AddMonoidAlgebra.coeff_single] at hk
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hk)]
    exact card_zmodSupp_single_le e k
  have hmon : ∀ (m : (E × ZMod q) →₀ ℕ) (c : L), ∀ δ ∈ (fourierHom ζ (monomial m c)).coeff.support,
      #(zmodSupp δ) ≤ m.sum fun _ n ↦ n := fun m c ↦ by
    induction m using Finsupp.induction with
    | zero =>
      intro δ hδ
      rw [show fourierHom ζ (monomial 0 c) = AddMonoidAlgebra.single (0 : E → ZMod q) c from by
        rw [← C_apply, fourierHom, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
          AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one],
        AddMonoidAlgebra.coeff_single] at hδ
      simp [Finset.mem_singleton.1 (Finsupp.support_single_subset hδ), zmodSupp_zero]
    | single_add a n m _ _ ih =>
      have hpow : ∀ k : ℕ, ∀ δ ∈ (fourierHom ζ (X a ^ k * monomial m c)).coeff.support,
          #(zmodSupp δ) ≤ k + m.sum fun _ r ↦ r := fun k ↦ by
        induction k with
        | zero => simpa using ih
        | succ k ihk =>
          intro δ hδ
          rw [pow_succ', mul_assoc, map_mul, fourierHom, MvPolynomial.aeval_X] at hδ
          obtain ⟨γ₁, hγ₁, γ₂, hγ₂, rfl⟩ := hmulSup hδ
          have := hvar a.fst a.snd hγ₁; have := ihk γ₂ hγ₂
          exact (card_zmodSupp_add_le γ₁ γ₂).trans (by omega)
      intro δ hδ
      rw [show monomial (Finsupp.single a n + m) c = X a ^ n * monomial m c from by
        rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]] at hδ
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      exact hpow n δ hδ
  rw [P.as_sum, map_sum, AddMonoidAlgebra.coeff_sum] at hγ
  obtain ⟨m, hm, hγm⟩ := exists_mem_support_of_mem_support_sum hγ
  exact (hmon m (P.coeff m) γ hγm).trans (MvPolynomial.le_totalDegree hm)

end FourierAlg

/-! #### Small coboundaries, multiplicative signs, and coboundary functionals -/

private theorem edgeCut_zmodSupp_subset {q : ℕ} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (ψ : V → ZMod q) :
    Multigraph.edgeCut (orientedEnds src tgt) (zmodSupp ψ) ⊆
      zmodSupp (modQCoboundary src tgt ψ) := fun e he ↦ by
  rw [Multigraph.mem_edgeCut_of_ends_eq (orientedEnds_apply src tgt e)] at he
  simp only [zmodSupp, Finset.mem_filter, Finset.mem_univ, true_and] at he
  refine Finset.mem_filter.2 ⟨Finset.mem_univ e, fun hsub ↦ ?_⟩
  rw [modQCoboundary_apply] at hsub; rw [sub_eq_zero.1 hsub] at he; exact iff_not_self he

private theorem eq_const_of_modQCoboundary_eq_zero {q : ℕ} [Finite V] [Finite E]
    {src tgt : E → V} (hG : (Multigraph.toSimpleGraph (orientedEnds src tgt)).Connected)
    {ψ : V → ZMod q} (hψ : modQCoboundary src tgt ψ = 0) (u v : V) : ψ u = ψ v := by
  classical
  have := Fintype.ofFinite V; have := Fintype.ofFinite E
  let S : Finset V := Finset.univ.filter fun w ↦ ψ w = ψ u
  have hcut : Multigraph.edgeCut (orientedEnds src tgt) S = ∅ := by
    ext e
    simp only [Finset.notMem_empty, iff_false,
      Multigraph.mem_edgeCut_of_ends_eq (orientedEnds_apply src tgt e), S,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rw [sub_eq_zero.1 (congrFun hψ e)]; exact iff_not_self
  rcases Multigraph.eq_empty_or_eq_univ_of_edgeCut_eq_empty hG hcut with hS | hS
  · exact absurd (hS ▸ (by simp [S] : u ∈ S)) (Finset.notMem_empty u)
  · exact (Finset.mem_filter.1 (hS ▸ Finset.mem_univ v)).right.symm

private def IsSmallCoboundary {q : ℕ} [Fintype V] (src tgt : E → V)
    (γ : E → ZMod q) (ψ : V → ZMod q) : Prop :=
  3 * #(zmodSupp ψ) < Fintype.card V ∧ modQCoboundary src tgt ψ = γ

private theorem eq_of_isSmallCoboundary {q : ℕ} [Fintype V] [Finite E] {src tgt : E → V}
    (hG : (Multigraph.toSimpleGraph (orientedEnds src tgt)).Connected)
    {γ : E → ZMod q} {ψ₁ ψ₂ : V → ZMod q}
    (h₁ : IsSmallCoboundary src tgt γ ψ₁) (h₂ : IsSmallCoboundary src tgt γ ψ₂) : ψ₁ = ψ₂ := by
  have hcob : modQCoboundary src tgt (ψ₁ - ψ₂) = 0 := by
    rw [modQCoboundary_sub, h₁.right, h₂.right, sub_self]
  have hcard : #(zmodSupp (ψ₁ - ψ₂)) < Fintype.card V := by
    have := card_zmodSupp_sub_le ψ₁ ψ₂; have := h₁.left; have := h₂.left; omega
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, (ψ₁ - ψ₂) v₀ = 0 := by
    by_contra hall; push Not at hall
    rw [show zmodSupp (ψ₁ - ψ₂) = Finset.univ by
      ext v; simp only [zmodSupp, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hall v, Finset.card_univ] at hcard; exact lt_irrefl _ hcard
  ext v; have hconst := eq_const_of_modQCoboundary_eq_zero hG hcob v v₀
  rw [hv₀, Pi.sub_apply] at hconst; exact sub_eq_zero.1 hconst

section CoboundaryFunctionalSec

variable {q : ℕ} [Fintype V] [CommRing L]

private noncomputable def coboundarySign (src tgt : E → V) (χ : V → ZMod q) (ζ : L)
    (γ : E → ZMod q) : L :=
  @dite L (∃ ψ, IsSmallCoboundary src tgt γ ψ) (Classical.propDecidable _)
    (fun h ↦ zmodChar ζ (∑ v : V, h.choose v * χ v)) (fun _ ↦ 0)

private theorem coboundarySign_of_isSmallCoboundary [Finite E] {src tgt : E → V}
    (hG : (Multigraph.toSimpleGraph (orientedEnds src tgt)).Connected)
    (χ : V → ZMod q) (ζ : L) {γ : E → ZMod q} {ψ : V → ZMod q}
    (hψ : IsSmallCoboundary src tgt γ ψ) :
    coboundarySign src tgt χ ζ γ = zmodChar ζ (∑ v : V, ψ v * χ v) := by
  have hex : ∃ ψ', IsSmallCoboundary src tgt γ ψ' := ⟨ψ, hψ⟩
  rw [coboundarySign, dite_eq_left hex, eq_of_isSmallCoboundary hG hex.choose_spec hψ]

private theorem coboundarySign_add [NeZero q] [DecidableEq V] [Fintype E] {src tgt : E → V}
    (hG : (Multigraph.toSimpleGraph (orientedEnds src tgt)).Connected)
    (χ : V → ZMod q) {ζ : L} (hζ : IsPrimitiveRoot ζ q)
    {γ₁ γ₂ : E → ZMod q} {ψ₂ : V → ZMod q} (h₂ : IsSmallCoboundary src tgt γ₂ ψ₂)
    (hγ₁ : #(zmodSupp γ₁) < Multigraph.minBalancedCut (orientedEnds src tgt))
    (hγ : #(zmodSupp (γ₁ + γ₂)) < Multigraph.minBalancedCut (orientedEnds src tgt)) :
    coboundarySign src tgt χ ζ (γ₁ + γ₂) =
      coboundarySign src tgt χ ζ γ₁ * coboundarySign src tgt χ ζ γ₂ := by
  rw [coboundarySign_of_isSmallCoboundary hG χ ζ h₂]
  by_cases h₁ : ∃ ψ₁, IsSmallCoboundary src tgt γ₁ ψ₁
  · obtain ⟨ψ₁, hψ₁⟩ := h₁
    have hcob : modQCoboundary src tgt (ψ₁ + ψ₂) = γ₁ + γ₂ := by
      rw [modQCoboundary_add, hψ₁.right, h₂.right]
    have hsmall : 3 * #(zmodSupp (ψ₁ + ψ₂)) < Fintype.card V :=
      Multigraph.three_mul_card_lt_of_card_edgeCut_lt
        ((Finset.card_le_card (edgeCut_zmodSupp_subset src tgt (ψ₁ + ψ₂))).trans_lt (hcob ▸ hγ))
        (by have := card_zmodSupp_add_le ψ₁ ψ₂; have := hψ₁.left; have := h₂.left; omega)
    rw [coboundarySign_of_isSmallCoboundary hG χ ζ ⟨hsmall, hcob⟩,
      coboundarySign_of_isSmallCoboundary hG χ ζ hψ₁, ← zmodChar_add hζ]
    congr 1; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by simp only [Pi.add_apply]; ring
  · rw [show coboundarySign src tgt χ ζ γ₁ = 0 by rw [coboundarySign, dite_eq_right h₁], zero_mul]
    have hnot : ¬ ∃ ψ, IsSmallCoboundary src tgt (γ₁ + γ₂) ψ := fun ⟨ψ, hψ⟩ ↦ h₁ <| by
      have hcob : modQCoboundary src tgt (ψ - ψ₂) = γ₁ := by
        rw [modQCoboundary_sub, hψ.right, h₂.right, add_sub_cancel_right]
      exact ⟨ψ - ψ₂, Multigraph.three_mul_card_lt_of_card_edgeCut_lt
        ((Finset.card_le_card (edgeCut_zmodSupp_subset src tgt (ψ - ψ₂))).trans_lt (hcob ▸ hγ₁))
        (by have := card_zmodSupp_sub_le ψ ψ₂; have := hψ.left; have := h₂.left; omega), hcob⟩
    rw [coboundarySign, dite_eq_right hnot]

private noncomputable def coboundaryFunctional (src tgt : E → V) (χ : V → ZMod q) (ζ : L)
    (τ : E → ZMod q) : AddMonoidAlgebra L (E → ZMod q) →ₗ[L] L where
  toFun f := f.coeff.sum fun γ c ↦ c * coboundarySign src tgt χ ζ (τ + γ)
  map_add' f g := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
  map_smul' a f := by
    simp only [RingHom.id_apply, smul_eq_mul, AddMonoidAlgebra.coeff_smul]
    rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
    simp only [Finsupp.sum, Finset.mul_sum, smul_eq_mul, mul_assoc]

private theorem coboundaryFunctional_single (src tgt : E → V) (χ : V → ZMod q) (ζ : L)
    (τ γ : E → ZMod q) (c : L) :
    coboundaryFunctional src tgt χ ζ τ (AddMonoidAlgebra.single γ c) =
      c * coboundarySign src tgt χ ζ (τ + γ) := by
  change (AddMonoidAlgebra.single γ c).coeff.sum
    (fun δ a ↦ a * coboundarySign src tgt χ ζ (τ + δ)) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _)]

private theorem coboundaryFunctional_single_mul (src tgt : E → V) (χ : V → ZMod q) (ζ : L)
    (τ δ : E → ZMod q) (c : L) (f : AddMonoidAlgebra L (E → ZMod q)) :
    coboundaryFunctional src tgt χ ζ τ (AddMonoidAlgebra.single δ c * f) =
      c * coboundaryFunctional src tgt χ ζ (τ + δ) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => rw [mul_add, map_add, map_add, mul_add, ih₁, ih₂]
  | single γ a =>
    rw [AddMonoidAlgebra.single_mul_single, coboundaryFunctional_single,
      coboundaryFunctional_single, add_assoc, mul_assoc]

end CoboundaryFunctionalSec

private theorem coboundaryFunctional_eq_zero_of_card_le_succ {q : ℕ} [NeZero q] [Fintype V]
    [DecidableEq V] [Fintype E] [Field L] {src tgt : E → V}
    (hG : (Multigraph.toSimpleGraph (orientedEnds src tgt)).Connected)
    (χ : V → ZMod q) {ζ : L} (hζ : IsPrimitiveRoot ζ q) {d k : ℕ}
    (hd : 2 * d < Multigraph.minBalancedCut (orientedEnds src tgt)) (hk : k + 1 ≤ d)
    {f : AddMonoidAlgebra L (E → ZMod q)} (hf : ∀ γ ∈ f.coeff.support, #(zmodSupp γ) ≤ k)
    (h0 : ∀ σ : E → ZMod q, #(zmodSupp σ) ≤ d → coboundaryFunctional src tgt χ ζ σ f = 0)
    {τ : E → ZMod q} (hτ : #(zmodSupp τ) ≤ d + 1) :
    coboundaryFunctional src tgt χ ζ τ f = 0 := by
  by_cases hex : ∃ γ₀ ∈ f.coeff.support, coboundarySign src tgt χ ζ (τ + γ₀) ≠ 0
  · obtain ⟨γ₀, hγ₀, hne⟩ := hex
    obtain ⟨ψ₀, hψ₀⟩ : ∃ ψ₀, IsSmallCoboundary src tgt (τ + γ₀) ψ₀ :=
      Classical.byContradiction fun h' ↦ hne (by rw [coboundarySign, dite_eq_right h'])
    have hkey : ∀ γ ∈ f.coeff.support, coboundarySign src tgt χ ζ (τ + γ) =
        coboundarySign src tgt χ ζ (-γ₀ + γ) * coboundarySign src tgt χ ζ (τ + γ₀) := fun γ hγ ↦ by
      have hsplit : τ + γ = (-γ₀ + γ) + (τ + γ₀) := by abel
      have := hf γ₀ hγ₀; have := hf γ hγ; have := card_zmodSupp_add_le τ γ
      have h1c := card_zmodSupp_add_le (-γ₀) γ; rw [zmodSupp_neg] at h1c
      rw [hsplit]; exact coboundarySign_add hG χ hζ hψ₀ (by omega) (by rw [← hsplit]; omega)
    rw [show coboundaryFunctional src tgt χ ζ τ f =
        coboundaryFunctional src tgt χ ζ (-γ₀) f * coboundarySign src tgt χ ζ (τ + γ₀) from by
      change (∑ γ ∈ f.coeff.support, f.coeff γ * coboundarySign src tgt χ ζ (τ + γ)) =
        (∑ γ ∈ f.coeff.support, f.coeff γ * coboundarySign src tgt χ ζ (-γ₀ + γ)) *
          coboundarySign src tgt χ ζ (τ + γ₀)
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun γ hγ ↦ by rw [hkey γ hγ, mul_assoc],
      h0 (-γ₀) (by rw [zmodSupp_neg]; exact (hf γ₀ hγ₀).trans (by omega)), zero_mul]
  · push Not at hex
    change ∑ γ ∈ f.coeff.support, f.coeff γ * coboundarySign src tgt χ ζ (τ + γ) = 0
    exact Finset.sum_eq_zero fun γ hγ ↦ by rw [hex γ hγ, mul_zero]

section FourierMain

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

private theorem coboundaryFunctional_fourierHom_vertexClause {q : ℕ} [NeZero q] [Field L]
    {src tgt : E → V} (hG : (Multigraph.toSimpleGraph (orientedEnds src tgt)).Connected)
    (χ : V → ZMod q) {ζ : L} (hζ : IsPrimitiveRoot ζ q) {d : ℕ}
    (hd : 2 * d < Multigraph.minBalancedCut (orientedEnds src tgt))
    {v : V} {b : Multigraph.incidence (orientedEnds src tgt) v → ZMod q}
    (hb : (∑ e : Multigraph.incidence (orientedEnds src tgt) v,
      orientedSign src tgt v e.val * b e) ≠ χ v)
    (hvdeg : #(Multigraph.incidence (orientedEnds src tgt) v) ≤ d)
    {τ : E → ZMod q} (hτ : #(zmodSupp τ) ≤ d) :
    coboundaryFunctional src tgt χ ζ τ (fourierHom ζ (modQVertexClausePoly src tgt L v b)) = 0 := by
  let I := Multigraph.incidence (orientedEnds src tgt) v
  have hvdegI : #I ≤ d := hvdeg
  let embed : (I → ZMod q) → (E → ZMod q) := fun κ ↦ ∑ e : I, (Pi.single e.val (κ e) : E → ZMod q)
  have hembed_add : ∀ κ₁ κ₂ : I → ZMod q, embed (κ₁ + κ₂) = embed κ₁ + embed κ₂ := fun _ _ ↦ by
    simp only [embed, Pi.add_apply, Pi.single_add, Finset.sum_add_distrib]
  have hembed_supp : ∀ κ : I → ZMod q, #(zmodSupp (embed κ)) ≤ #I := fun κ ↦
    Finset.card_le_card fun e he ↦ by
      simp only [zmodSupp, Finset.mem_filter, Finset.mem_univ, true_and] at he
      by_contra hnot; apply he; simp only [embed, Finset.sum_apply]
      exact Finset.sum_eq_zero fun e' _ ↦
        Pi.single_eq_of_ne (fun h : e = e'.val ↦ hnot (h ▸ e'.property)) _
  have hprod_single : ∀ (κ : I → ZMod q) (s : Finset I),
      (∏ e ∈ s, AddMonoidAlgebra.single (Pi.single e.val (κ e) : E → ZMod q)
          (zmodChar ζ (-(κ e * b e)))) =
        AddMonoidAlgebra.single (∑ e ∈ s, (Pi.single e.val (κ e) : E → ZMod q))
          (zmodChar ζ (-∑ e ∈ s, κ e * b e)) := fun κ s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.one_def, zmodChar]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, AddMonoidAlgebra.single_mul_single,
        Finset.sum_insert ha, Finset.sum_insert ha, neg_add, zmodChar_add hζ]
  rw [show fourierHom ζ (modQVertexClausePoly src tgt L v b) =
      ((q : L)⁻¹ ^ #I) • ∑ κ : I → ZMod q,
        AddMonoidAlgebra.single (embed κ) (zmodChar ζ (-∑ e : I, κ e * b e)) from by
    rw [modQVertexClausePoly, map_prod]; simp_rw [fourierHom, MvPolynomial.aeval_X, fourierVar]
    rw [← Finset.smul_prod, Finset.card_univ, Fintype.card_coe, Fintype.prod_sum]
    congr 1; exact Finset.sum_congr rfl fun κ _ ↦ hprod_single κ Finset.univ,
    map_smul, map_sum, smul_eq_mul]
  refine mul_eq_zero_of_right _ ?_; simp_rw [coboundaryFunctional_single]
  let δ : I → ZMod q := fun e ↦ orientedSign src tgt v e.val
  have hembed_δ : embed δ = modQCoboundary src tgt (Pi.single v 1) := by
    ext e; rw [modQCoboundary_single_one]; simp only [embed, Finset.sum_apply, δ]
    by_cases he : e ∈ I
    · rw [Finset.sum_eq_single ⟨e, he⟩ (fun e' _ hne ↦
        Pi.single_eq_of_ne (fun h ↦ hne (Subtype.ext h.symm)) _) (fun h ↦ absurd (mem_univ _) h)]
      simp
    · rw [orientedSign_eq_zero_of_notMem_incidence src tgt he]
      exact Finset.sum_eq_zero fun e' _ ↦
        Pi.single_eq_of_ne (fun h : e = e'.val ↦ he (h ▸ e'.property)) _
  have hcardV : 2 ≤ Fintype.card V := by
    by_contra hlt
    have := Fintype.card_le_one_iff_subsingleton.1 (by omega : Fintype.card V ≤ 1)
    rw [Multigraph.minBalancedCut_eq_zero_of_subsingleton] at hd; omega
  have hsmall_v : IsSmallCoboundary src tgt (embed δ) (Pi.single v 1) :=
    ⟨Multigraph.three_mul_card_lt_of_card_edgeCut_lt
        ((Finset.card_le_card (edgeCut_zmodSupp_subset src tgt (Pi.single v 1))).trans_lt
          (by rw [← hembed_δ]; have := hembed_supp δ; omega))
        (by have := card_zmodSupp_single_le v (1 : ZMod q); omega), hembed_δ.symm⟩
  have hsign_δ : coboundarySign src tgt χ ζ (embed δ) = zmodChar ζ (χ v) := by
    rw [coboundarySign_of_isSmallCoboundary hG χ ζ hsmall_v]; congr 1
    rw [Finset.sum_eq_single v (fun w _ hw ↦ by simp [Pi.single_eq_of_ne hw])
      (fun h ↦ absurd (mem_univ _) h)]; simp
  set S : L := ∑ κ : I → ZMod q,
    zmodChar ζ (-∑ e : I, κ e * b e) * coboundarySign src tgt χ ζ (τ + embed κ)
  let diff : ZMod q := χ v - ∑ e : I, orientedSign src tgt v e.val * b e
  have hscale : S = zmodChar ζ diff * S := by
    dsimp only [S]
    conv_lhs =>
      rw [← Equiv.sum_comp (Equiv.addRight δ) fun κ : I → ZMod q ↦
        zmodChar ζ (-∑ e : I, κ e * b e) * coboundarySign src tgt χ ζ (τ + embed κ)]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun κ _ ↦ ?_
    have h1 : #(zmodSupp (τ + embed κ)) < Multigraph.minBalancedCut (orientedEnds src tgt) := by
      have := (card_zmodSupp_add_le τ (embed κ)).trans (Nat.add_le_add hτ (hembed_supp κ)); omega
    have h2 : #(zmodSupp (τ + embed (κ + δ))) <
        Multigraph.minBalancedCut (orientedEnds src tgt) := by
      have := (card_zmodSupp_add_le τ (embed (κ + δ))).trans
        (Nat.add_le_add hτ (hembed_supp (κ + δ))); omega
    have hcs : coboundarySign src tgt χ ζ (τ + embed (κ + δ)) =
        coboundarySign src tgt χ ζ (τ + embed κ) * zmodChar ζ (χ v) := by
      rw [hembed_add, ← add_assoc, coboundarySign_add hG χ hζ hsmall_v h1
        (by rwa [add_assoc, ← hembed_add]), hsign_δ]
    have hphase : zmodChar ζ (-∑ e : I, (κ + δ) e * b e) = zmodChar ζ (-∑ e : I, κ e * b e) *
        zmodChar ζ (-∑ e : I, orientedSign src tgt v e.val * b e) := by
      rw [← zmodChar_add hζ]; congr 1
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, neg_add, δ]
    have hcomb : zmodChar ζ diff =
        zmodChar ζ (χ v) * zmodChar ζ (-∑ e : I, orientedSign src tgt v e.val * b e) := by
      rw [← zmodChar_add hζ]; simp [diff, sub_eq_add_neg]
    simp only [Equiv.coe_addRight, hcs, hphase, hcomb]; ring
  exact (mul_eq_zero.1 (by rw [sub_mul, one_mul, ← hscale, sub_self] :
    (zmodChar ζ diff - 1) * S = 0)).resolve_left
    (sub_ne_zero.2 fun h ↦ sub_ne_zero.2 (Ne.symm hb) ((zmodChar_eq_one_iff hζ diff).1 h))

private theorem minBalancedCut_le_two_mul_of_pc_refutableInDegree_with_root {q : ℕ} [NeZero q]
    [Field L] {src tgt : E → V} {χ : V → ZMod q} {ζ : L} (hζ : IsPrimitiveRoot ζ q)
    (hq : (q : L) ≠ 0) (hG : (Multigraph.toSimpleGraph (orientedEnds src tgt)).Connected) {d : ℕ}
    (h : PC.RefutableInDegree
      (modQTseitinPolys q src tgt χ L ++ boolAxioms (E × ZMod q) L) d) :
    Multigraph.minBalancedCut (orientedEnds src tgt) ≤ 2 * d := by
  by_contra! hd; obtain ⟨ls, hls, h1, hdeg⟩ := h
  let M : Submodule L (MvPolynomial (E × ZMod q) L) :=
    { carrier := {P | ∀ τ : E → ZMod q, #(zmodSupp τ) ≤ d →
        coboundaryFunctional src tgt χ ζ τ (fourierHom ζ P) = 0}
      add_mem' := fun hP hQ τ hτ ↦ by rw [map_add, map_add, hP τ hτ, hQ τ hτ, add_zero]
      zero_mem' := fun _ _ ↦ by rw [map_zero, map_zero]
      smul_mem' := fun _ _ hP τ hτ ↦ by rw [map_smul, map_smul, hP τ hτ, smul_zero] }
  have hF : ∀ f ∈ modQTseitinPolys q src tgt χ L ++ boolAxioms (E × ZMod q) L,
      f.totalDegree ≤ d → f ∈ M := fun f hf hfd τ hτ ↦ by
    rcases List.mem_append.1 hf with hf | hf
    · rcases (mem_modQTseitinPolys src tgt χ L).1 hf with
          ⟨e, rfl⟩ | ⟨e, r, s, hrs, rfl⟩ | ⟨v, b, hb, rfl⟩
      · rw [fourierHom_oneHotSumAxiom hζ hq, map_zero]
      · rw [oneHotExclAxiom, map_mul, fourierHom, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
          fourierVar_mul_fourierVar hζ hq]; simp [hrs]
      · rw [totalDegree_modQVertexClausePoly_eq] at hfd
        exact coboundaryFunctional_fourierHom_vertexClause hG χ hζ hd hb hfd hτ
    · obtain ⟨⟨e, r⟩, rfl⟩ := mem_boolAxioms.1 hf
      rw [boolAxiom, map_sub, map_pow, sq, fourierHom, MvPolynomial.aeval_X,
        fourierVar_mul_fourierVar hζ hq]; simp
  have hX : ∀ i : E × ZMod q, ∀ P ∈ M, (X i * P).totalDegree ≤ d → X i * P ∈ M := by
    rintro ⟨e, r⟩ P hP hPd τ hτ
    by_cases hP0 : P = 0
    · rw [hP0, mul_zero, map_zero, map_zero]
    rw [totalDegree_mul_of_isDomain (X_ne_zero (e, r)) hP0, totalDegree_X, add_comm] at hPd
    rw [map_mul, fourierHom, MvPolynomial.aeval_X, fourierVar, smul_mul_assoc, map_smul,
      smul_eq_mul, Finset.sum_mul, map_sum]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
    rw [coboundaryFunctional_single_mul]
    exact mul_eq_zero_of_right _ (coboundaryFunctional_eq_zero_of_card_le_succ hG χ hζ hd hPd
      (fun γ hγ ↦ card_zmodSupp_le_of_mem_support_fourierHom ζ P hγ) hP
      ((card_zmodSupp_add_le τ (Pi.single e k)).trans
        (Nat.add_le_add hτ (card_zmodSupp_single_le e k))))
  have h1mem := hls.mem_of_degree_le hdeg M hF hX 1 h1 0 (by simp [zmodSupp_zero])
  have hsmall0 : IsSmallCoboundary src tgt (0 : E → ZMod q) 0 :=
    ⟨by have : Nonempty V := hG.nonempty; simp [zmodSupp_zero, Fintype.card_pos],
      modQCoboundary_zero src tgt⟩
  rw [map_one, AddMonoidAlgebra.one_def, coboundaryFunctional_single, one_mul, add_zero,
    coboundarySign_of_isSmallCoboundary hG χ ζ hsmall0] at h1mem
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zmodChar, ZMod.val_zero,
    pow_zero] at h1mem
  exact one_ne_zero h1mem

private theorem map_modQTseitinPolys_append_boolAxioms {q : ℕ} [NeZero q]
    (src tgt : E → V) (χ : V → ZMod q) {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (modQTseitinPolys q src tgt χ R ++ boolAxioms (E × ZMod q) R).map (MvPolynomial.map f) =
      modQTseitinPolys q src tgt χ S ++ boolAxioms (E × ZMod q) S := by
  simp only [modQTseitinPolys, boolAxioms, List.map_append, List.map_map, List.map_flatMap]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·)
    (by congr 1; ext e; simp [oneHotSumAxiom]) (by congr 1; ext p; simp [oneHotExclAxiom]))
    (List.flatMap_congr fun v _ ↦ by congr 1; ext b; simp [modQVertexClausePoly]))
    (by congr 1; ext i; simp [boolAxiom])

/-- **Buss–Grigoriev–Impagliazzo–Pitassi Polynomial Calculus degree lower bound**: over any field
`K` with `(q : K) ≠ 0`, on a connected finite oriented multigraph, every Polynomial Calculus
refutation of `modQTseitinPolys q src tgt χ K ++ boolAxioms (E × ZMod q) K` has degree `d`
satisfying `minBalancedCut (orientedEnds src tgt) ≤ 2 * d`. -/
theorem minBalancedCut_le_two_mul_of_pc_refutableInDegree_modQTseitin {q : ℕ} [NeZero q]
    {src tgt : E → V} {χ : V → ZMod q} [Field K] (hq : (q : K) ≠ 0)
    (hG : (Multigraph.toSimpleGraph (orientedEnds src tgt)).Connected) {d : ℕ}
    (h : PC.RefutableInDegree
      (modQTseitinPolys q src tgt χ K ++ boolAxioms (E × ZMod q) K) d) :
    Multigraph.minBalancedCut (orientedEnds src tgt) ≤ 2 * d := by
  let L := (Polynomial.X ^ q - 1 : Polynomial K).SplittingField
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_splittingField (q := q) hq
  have hqL : (q : L) ≠ 0 := by
    rw [← map_natCast (algebraMap K L)]
    exact (map_ne_zero_iff (algebraMap K L) (RingHom.injective _)).2 hq
  have hL := pc_refutableInDegree_map_ringHom (algebraMap K L) h
  rw [map_modQTseitinPolys_append_boolAxioms] at hL
  exact minBalancedCut_le_two_mul_of_pc_refutableInDegree_with_root hζ hqL hG hL

/-- **Nullstellensatz degree lower bound for mod-`q` Tseitin**: over any field `K` with
`(q : K) ≠ 0`, on a connected finite oriented multigraph, every Nullstellensatz refutation has
degree `d` satisfying `minBalancedCut (orientedEnds src tgt) ≤ 2 * d`. -/
theorem minBalancedCut_le_two_mul_of_ns_refutableInDegree_modQTseitin {q : ℕ} [NeZero q]
    {src tgt : E → V} {χ : V → ZMod q} [Field K] (hq : (q : K) ≠ 0)
    (hG : (Multigraph.toSimpleGraph (orientedEnds src tgt)).Connected) {d : ℕ}
    (h : NS.RefutableInDegree
      (modQTseitinPolys q src tgt χ K ++ boolAxioms (E × ZMod q) K) d) :
    Multigraph.minBalancedCut (orientedEnds src tgt) ≤ 2 * d :=
  minBalancedCut_le_two_mul_of_pc_refutableInDegree_modQTseitin hq hG
    (PC.RefutableInDegree.of_ns h)

/-- Specialization of the PC degree lower bound to `ZMod p` for prime `p` with `¬ p ∣ q`. -/
theorem minBalancedCut_le_two_mul_of_pc_refutableInDegree_modQTseitin_zmod {p q : ℕ}
    [Fact p.Prime] [NeZero q] (hpq : ¬ p ∣ q) {src tgt : E → V} {χ : V → ZMod q} {d : ℕ}
    (hG : (Multigraph.toSimpleGraph (orientedEnds src tgt)).Connected)
    (h : PC.RefutableInDegree
      (modQTseitinPolys q src tgt χ (ZMod p) ++ boolAxioms (E × ZMod q) (ZMod p)) d) :
    Multigraph.minBalancedCut (orientedEnds src tgt) ≤ 2 * d :=
  minBalancedCut_le_two_mul_of_pc_refutableInDegree_modQTseitin
    (by rwa [Ne, ZMod.natCast_eq_zero_iff]) hG h

/-- Specialization of the NS degree lower bound to `ZMod p` for prime `p` with `¬ p ∣ q`. -/
theorem minBalancedCut_le_two_mul_of_ns_refutableInDegree_modQTseitin_zmod {p q : ℕ}
    [Fact p.Prime] [NeZero q] (hpq : ¬ p ∣ q) {src tgt : E → V} {χ : V → ZMod q} {d : ℕ}
    (hG : (Multigraph.toSimpleGraph (orientedEnds src tgt)).Connected)
    (h : NS.RefutableInDegree
      (modQTseitinPolys q src tgt χ (ZMod p) ++ boolAxioms (E × ZMod q) (ZMod p)) d) :
    Multigraph.minBalancedCut (orientedEnds src tgt) ≤ 2 * d :=
  minBalancedCut_le_two_mul_of_pc_refutableInDegree_modQTseitin_zmod hpq hG
    (PC.RefutableInDegree.of_ns h)

end FourierMain

end FourierLowerBound

/-! ### Expander families and BGIP linear gap between characteristics -/

section ExpanderBounds

section RotationExpander

variable {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

/-- Canonical source vertex of an edge in a `Cslib.RotationMap` obtained via `Quot.out`. -/
@[expose] noncomputable def rotationSrc (G : RotationMap V D) (e : G.edges) : V :=
  (Quot.out (G.edgeEnds e)).fst

/-- Canonical target vertex of an edge in a `Cslib.RotationMap` obtained via `Quot.out`. -/
@[expose] noncomputable def rotationTgt (G : RotationMap V D) (e : G.edges) : V :=
  (Quot.out (G.edgeEnds e)).snd

/-- The canonical orientation of a `Cslib.RotationMap` recovers `G.edgeEnds`. -/
theorem orientedEnds_rotation (G : RotationMap V D) :
    orientedEnds (rotationSrc G) (rotationTgt G) = G.edgeEnds :=
  funext fun e ↦ Sym2.mk_fst_out_snd_out (G.edgeEnds e)

/-- **Modular Tseitin degree lower bound on `Cslib.RotationMap` expanders**: for any orientation
`(src, tgt)` of `G` with `0 < G.edgeExpansion`, over any field `K` with `(q : K) ≠ 0`, every PC
refutation has degree at least `G.edgeExpansion * |V| / 6`. -/
theorem edgeExpansion_mul_card_div_six_le_of_pc_refutableInDegree_modQTseitin
    {K : Type*} [Field K] (G : RotationMap V D) {q : ℕ} [NeZero q] (hq : (q : K) ≠ 0)
    (hG : 0 < G.edgeExpansion) {src tgt : G.edges → V} (horient : orientedEnds src tgt = G.edgeEnds)
    {χ : V → ZMod q} {d : ℕ}
    (h : PC.RefutableInDegree
      (modQTseitinPolys q src tgt χ K ++ boolAxioms (G.edges × ZMod q) K) d) :
    G.edgeExpansion * Fintype.card V / 6 ≤ d := by
  have hconn : (Multigraph.toSimpleGraph (orientedEnds src tgt)).Connected := by
    rw [horient, G.toSimpleGraph_edgeEnds]
    exact G.connected_toSimpleGraph_of_edgeExpansion_pos hG
  have he := G.edgeExpansion_mul_card_div_three_le_minBalancedCut
  have hd : (Multigraph.minBalancedCut G.edgeEnds : ℝ) ≤ 2 * d := by
    rw [← horient]
    exact_mod_cast minBalancedCut_le_two_mul_of_pc_refutableInDegree_modQTseitin hq hconn h
  linarith

end RotationExpander

/-- **Buss–Grigoriev–Impagliazzo–Pitassi linear degree gap on degree-`≤ 3` simple expanders**:
for every `q ≥ 2` and `n ≥ 2`, there exists a connected simple oriented multigraph on `V` vertices
(`2 ≤ V ≤ 120 * n`) and `E ≤ 240 * n` edges of maximum vertex degree at most `3` with nonzero
total charge `χ : Fin V → ZMod q` such that every PC/NS refutation over any field `K` with
`(q : K) ≠ 0` has degree `d` satisfying `n ≤ 2000000000 * d`, while over any field `K` of
characteristic `q` the system admits degree-`≤ 3` NS and PC refutations. -/
theorem exists_modQTseitin_linear_degree_lower_bound {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ (V E : ℕ) (src tgt : Fin E → Fin V) (χ : Fin V → ZMod q),
      2 ≤ V ∧ V ≤ 120 * n ∧ E ≤ 240 * n ∧ (∀ e, src e ≠ tgt e) ∧
      Function.Injective (orientedEnds src tgt) ∧
      (∀ v, #(Multigraph.incidence (orientedEnds src tgt) v) ≤ 3) ∧
      (Multigraph.toSimpleGraph (orientedEnds src tgt)).Connected ∧ ∑ v : Fin V, χ v ≠ 0 ∧
      (∀ (K : Type u) [Field K], (q : K) ≠ 0 → ∀ d : ℕ,
        PC.RefutableInDegree
          (modQTseitinPolys q src tgt χ K ++ boolAxioms (Fin E × ZMod q) K) d →
          n ≤ 2000000000 * d) ∧
      (∀ (K : Type u) [Field K], (q : K) ≠ 0 → ∀ d : ℕ,
        NS.RefutableInDegree
          (modQTseitinPolys q src tgt χ K ++ boolAxioms (Fin E × ZMod q) K) d →
          n ≤ 2000000000 * d) ∧
      (∀ (K : Type u) [Field K] [CharP K q],
        NS.RefutableInDegree
          (modQTseitinPolys q src tgt χ K ++ boolAxioms (Fin E × ZMod q) K) 3 ∧
        PC.RefutableInDegree
          (modQTseitinPolys q src tgt χ K ++ boolAxioms (Fin E × ZMod q) K) 3) := by
  obtain ⟨V, E, ends, hVlo, hVhi, hEhi, hnod, hinj, hdeg, hconn, hcut⟩ := exists_deg3_expander n hn
  let src : Fin E → Fin V := fun e ↦ (Quot.out (ends e)).fst
  let tgt : Fin E → Fin V := fun e ↦ (Quot.out (ends e)).snd
  have horient : orientedEnds src tgt = ends := funext fun e ↦ Sym2.mk_fst_out_snd_out (ends e)
  let χ : Fin V → ZMod q := fun v ↦ if v = ⟨0, by omega⟩ then 1 else 0
  have hχ : ∑ v : Fin V, χ v ≠ 0 := by
    rw [show ∑ v : Fin V, χ v = (1 : ZMod q) by simp [χ]]
    have : Fact (1 < q) := ⟨by omega⟩; exact one_ne_zero
  have hdeg3 : ∀ v, #(Multigraph.incidence (orientedEnds src tgt) v) ≤ 3 := fun v ↦
    horient.symm ▸ (hdeg v).right
  have hconn' : (Multigraph.toSimpleGraph (orientedEnds src tgt)).Connected := horient.symm ▸ hconn
  have hpc : ∀ (K : Type u) [Field K], (q : K) ≠ 0 → ∀ d : ℕ,
      PC.RefutableInDegree
        (modQTseitinPolys q src tgt χ K ++ boolAxioms (Fin E × ZMod q) K) d →
        n ≤ 2000000000 * d := fun K _ hqK d hd ↦ by
    have hlb : (Multigraph.minBalancedCut (orientedEnds src tgt) : ℝ) ≤ 2 * (d : ℝ) := by
      exact_mod_cast minBalancedCut_le_two_mul_of_pc_refutableInDegree_modQTseitin hqK hconn' hd
    rw [horient] at hlb
    exact_mod_cast (by linarith : (n : ℝ) ≤ 2000000000 * (d : ℝ))
  refine ⟨V, E, src, tgt, χ, hVlo, hVhi, hEhi,
    fun e heq ↦ hnod e (by rw [← horient, orientedEnds_apply, heq]; exact Sym2.mk_isDiag_iff.2 rfl),
    horient.symm ▸ hinj, hdeg3, hconn', hχ, hpc,
    fun K _ hqK d hd ↦ hpc K hqK d (PC.RefutableInDegree.of_ns hd),
    fun K _ _ ↦ ⟨ns_refutableInDegree_modQTseitinPolys_append_boolAxioms_of_charP hdeg3 hχ,
      pc_refutableInDegree_modQTseitinPolys_of_charP hdeg3 hχ⟩⟩

end ExpanderBounds

/-! ### Private non-degenerate triangle witness (`Fin 3`, `q = 3`) -/

section PrivateWitness

private def triSrc : Fin 3 → Fin 3 := id

private def triTgt : Fin 3 → Fin 3 := fun i ↦ i + 1

private def triCharge : Fin 3 → ZMod 3 := fun v ↦ if v = 0 then 1 else 0

private example :
    ∀ x, ¬ IsBoolSolution (modQTseitinPolys 3 triSrc triTgt triCharge (ZMod 3)) x :=
  not_isBoolSolution_modQTseitinPolys (by decide : ∑ v : Fin 3, triCharge v ≠ 0)

private example :
    NS.RefutableInDegree
      (modQTseitinPolys 3 triSrc triTgt triCharge (ZMod 3) ++
        boolAxioms (Fin 3 × ZMod 3) (ZMod 3)) 2 :=
  (ns_refutableInDegree_modQTseitinPolys_zmod
    (fun v ↦ by fin_cases v <;> decide) (by decide : ∑ v : Fin 3, triCharge v ≠ 0)).mono
    (List.subset_append_left _ _) (le_refl 2)

end PrivateWitness

end PaperLib.ProofComplexity
