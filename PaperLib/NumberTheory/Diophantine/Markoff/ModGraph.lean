/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Diophantine.Markoff.ModularGraph
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import TauCeti.NumberTheory.Markoff.Descent

import PaperLib.NumberTheory.Markoff.Coprime
import Mathlib.Data.Fintype.Pi

/-!
# Nonzero Markoff Graphs, Modulo-`n` Specializations, and Baragar's Conjecture

This module develops the graph-theoretic and congruence-reduction theory of the nonzero Markoff
locus `markoffSetNonzero R` over an arbitrary commutative ring `R`, its modulo-`n` specialization
`markoffModGraph n` over `ZMod n`, Baragar's connectivity conjecture, the equivalence between
connectivity and lifting modulo-`n` solutions to positive integer Markoff triples, and the explicit
structure of `markoffModGraph p` at the small primes `p ∈ {2, 3, 5}`.

## Main definitions

* `PaperLib.NumberTheory.Diophantine.markoffVietaNonzero`, `markoffOneNonzero`:
  bundled Vieta involutions and the basepoint `(1, 1, 1)` on `markoffSetNonzero R`.
* `PaperLib.NumberTheory.Diophantine.markoffNonzeroGraph`, `markoffPermIso`, `markoffModGraph`,
  `instNonemptyConnectedComponentMarkoffNonzeroGraph`,
  `instNonemptyConnectedComponentMarkoffModGraph`: nonzero and modulo-`n` Markoff graphs and their
  `S₃`-automorphisms.
* `PaperLib.NumberTheory.Diophantine.positiveMarkoffToNonzero`: canonical reduction map from
  `positiveMarkoffTriples` to `markoffSetNonzero R`.
* `PaperLib.NumberTheory.Diophantine.BaragarConjectureAt`, `BaragarConjecture`: pointwise and
  universal statements of Baragar's modulo-`p` connectivity conjecture.
* `PaperLib.NumberTheory.Diophantine.markoffNonzeroGraphToGenHom`: canonical bijective-on-vertices
  graph homomorphism from `markoffNonzeroGraph R` into `genMarkoffGraph (3 : R) 0`.

## Main results

* **Bundled Vieta involutions and basepoint on `markoffSetNonzero R`**:
  `PaperLib.NumberTheory.Diophantine.markoffVietaNonzero_def`, `coe_markoffVietaNonzero`,
  `markoffVietaNonzero_symm`, `markoffVietaNonzero_markoffVietaNonzero`,
  `markoffVietaNonzero_involutive`, `coe_foldr_markoffVietaNonzero`, `one_mem_markoffSetNonzero`,
  `markoffOneNonzero_def`, `coe_markoffOneNonzero`, `nonempty_markoffSetNonzero`.
* **Nonzero and modulo-`n` Markoff graphs**:
  `PaperLib.NumberTheory.Diophantine.markoffNonzeroGraph_def`, `markoffNonzeroGraph_adj`,
  `markoffNonzeroGraph_adj_iff_markoffVietaNonzero`, `adj_or_eq_markoffVietaNonzero`,
  `reachable_markoffVietaNonzero`, `reachable_foldr_markoffVietaNonzero`,
  `reachable_markoffNonzeroGraph_iff_exists_foldr`, `connectedComponentMk_markoffVietaNonzero`,
  `markoffVietaNonzero_mem_supp_iff`, `markoffVietaNonzero_mem_connectedComponent_iff`,
  `coe_markoffPermIso`, `markoffPermIso_markoffOneNonzero`,
  `reachable_markoffOneNonzero_comp_perm_iff`, `markoffModGraph_def`, `markoffModGraph_adj`,
  `connectedComponentMk_markoffModGraph_markoffVietaNonzero`,
  `markoffVietaNonzero_mem_supp_markoffModGraph_iff`.
* **Ring homomorphism pushforward and positive-triple reduction**:
  `PaperLib.NumberTheory.Diophantine.comp_mem_markoffSetNonzero`, `comp_ne_zero_of_reachable`,
  `reachable_comp_of_reachable`, `intCast_comp_ne_zero_of_mem_positiveMarkoffTriples`,
  `intCast_mem_markoffSetNonzero_of_mem_positiveMarkoffTriples`, `positiveMarkoffToNonzero_def`,
  `coe_positiveMarkoffToNonzero`, `positiveMarkoffToNonzero_one`,
  `positiveMarkoffToNonzero_markoffVieta`, `adj_or_eq_positiveMarkoffToNonzero_of_adj`,
  `reachable_positiveMarkoffToNonzero_of_reachable`,
  `reachable_markoffOneNonzero_positiveMarkoffToNonzero`.
* **Baragar's conjecture and lifting characterization**:
  `PaperLib.NumberTheory.Diophantine.baragarConjectureAt_def`, `baragarConjectureAt_iff`,
  `baragarConjecture_def`, `baragarConjecture_iff`,
  `connected_markoffNonzeroGraph_iff_forall_lifts_positive`,
  `baragarConjectureAt_iff_forall_lifts_positive`,
  `BaragarConjecture.exists_mem_positiveMarkoffTriples_intCast_eq`,
  `supp_connectedComponent_markoffModGraph_eq_univ`,
  `ncard_supp_connectedComponent_markoffModGraph`, `BaragarConjectureAt.baragarBgsConjectureAt`,
  `dvd_card_connectedComponent_genMarkoffGraph_of_forall_markoffModGraph`.
* **Small-prime structure (`p = 2, 3, 5`)**:
  `PaperLib.NumberTheory.Diophantine.mem_markoffSetNonzero_zmod_two_iff`,
  `ncard_markoffSetNonzero_zmod_two`, `card_markoffSetNonzero_zmod_two`, `baragarConjectureAt_two`,
  `ncard_supp_connectedComponent_markoffModGraph_two`,
  `two_dvd_ncard_supp_connectedComponent_markoffModGraph_two`,
  `mem_markoffSetNonzero_zmod_three_iff`, `ncard_markoffSetNonzero_zmod_three`,
  `card_markoffSetNonzero_zmod_three`, `baragarConjectureAt_three`,
  `ncard_supp_connectedComponent_markoffModGraph_three`,
  `not_three_dvd_ncard_supp_connectedComponent_markoffModGraph_three`,
  `ncard_markoffSetNonzero_zmod_five`, `card_markoffSetNonzero_zmod_five`,
  `baragarConjectureAt_five`, `ncard_supp_connectedComponent_markoffModGraph_five`,
  `five_dvd_ncard_supp_connectedComponent_markoffModGraph_five`.

## Implementation notes

All results in this module are proved unconditionally under standard Lean axioms.

## References

* A. Baragar (1991), *The Markoff equation and equations of Hurwitz*, PhD thesis, Brown University.
* A. Baragar (1996), *On the Unicity Conjecture for Markoff Numbers*, Canad. Math. Bull. **39**,
  3–9, DOI: 10.4153/cmb-1996-001-x.
* J. Bourgain, A. Gamburd, and P. Sarnak (2016), *Markoff triples and strong approximation*,
  C. R. Math. Acad. Sci. Paris **354**, no. 2, 131–135, DOI: 10.1016/j.crma.2015.12.006.
* M. Aigner (2013), *Markov's Theorem and 100 Years of the Uniqueness Conjecture*, Springer,
  DOI: 10.1007/978-3-319-00888-2.
-/

public section

namespace PaperLib.NumberTheory.Diophantine

open TauCeti

/-! ### 1. Bundled Vieta involutions and basepoint on `markoffSetNonzero R` -/

section BundledVieta

variable {R : Type*} [CommRing R]

/-- The `i`-th Vieta involution restricted to a self-equivalence of the nonzero Markoff locus
`markoffSetNonzero R`. -/
@[expose] def markoffVietaNonzero (i : Fin 3) : markoffSetNonzero R ≃ markoffSetNonzero R where
  toFun x := ⟨markoffVieta i x.1, markoffVieta_mem_markoffSetNonzero_iff.mpr x.2⟩
  invFun x := ⟨markoffVieta i x.1, markoffVieta_mem_markoffSetNonzero_iff.mpr x.2⟩
  left_inv x := Subtype.ext (markoffVieta_markoffVieta i x.1)
  right_inv x := Subtype.ext (markoffVieta_markoffVieta i x.1)

/-- Definitional evaluation of `PaperLib.NumberTheory.Diophantine.markoffVietaNonzero`. -/
lemma markoffVietaNonzero_def (i : Fin 3) (x : markoffSetNonzero R) :
    markoffVietaNonzero i x =
      ⟨markoffVieta i x.1, markoffVieta_mem_markoffSetNonzero_iff.mpr x.2⟩ :=
  rfl

@[simp, grind =]
theorem coe_markoffVietaNonzero (i : Fin 3) (x : markoffSetNonzero R) :
    (markoffVietaNonzero i x : Fin 3 → R) = markoffVieta i x.1 :=
  rfl

@[simp, grind =]
theorem markoffVietaNonzero_symm (i : Fin 3) :
    (markoffVietaNonzero (R := R) i).symm = markoffVietaNonzero i :=
  rfl

@[simp, grind =]
theorem markoffVietaNonzero_markoffVietaNonzero (i : Fin 3) (x : markoffSetNonzero R) :
    markoffVietaNonzero i (markoffVietaNonzero i x) = x :=
  (markoffVietaNonzero i).left_inv x

/-- Each bundled Vieta move `markoffVietaNonzero i` is an involution of `markoffSetNonzero R`. -/
theorem markoffVietaNonzero_involutive (i : Fin 3) :
    Function.Involutive (markoffVietaNonzero (R := R) i) :=
  markoffVietaNonzero_markoffVietaNonzero i

@[simp, grind =]
theorem coe_foldr_markoffVietaNonzero (l : List (Fin 3)) (x : markoffSetNonzero R) :
    ((l.foldr (fun i ↦ ⇑(markoffVietaNonzero i)) x : markoffSetNonzero R) : Fin 3 → R) =
      l.foldr markoffVieta x.1 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih]

section Nontrivial

variable [Nontrivial R]

/-- Over any nontrivial commutative ring `R`, the fundamental triple `(1, 1, 1)` belongs to the
nonzero Markoff locus `markoffSetNonzero R`. -/
@[simp, grind ←]
theorem one_mem_markoffSetNonzero : (1 : Fin 3 → R) ∈ markoffSetNonzero R :=
  mem_markoffSetNonzero.mpr ⟨one_mem_markoffSet, fun h ↦ one_ne_zero (congrFun h 0)⟩

/-- The fundamental triple `(1, 1, 1)` as a bundled vertex of `markoffSetNonzero R` over any
nontrivial commutative ring `R`. -/
@[expose] def markoffOneNonzero : markoffSetNonzero R :=
  ⟨1, one_mem_markoffSetNonzero⟩

/-- Definitional equality for `PaperLib.NumberTheory.Diophantine.markoffOneNonzero`. -/
lemma markoffOneNonzero_def :
    (markoffOneNonzero : markoffSetNonzero R) = ⟨1, one_mem_markoffSetNonzero⟩ :=
  rfl

@[simp, grind =]
theorem coe_markoffOneNonzero :
    ((markoffOneNonzero : markoffSetNonzero R) : Fin 3 → R) = 1 :=
  rfl

/-- Over any nontrivial commutative ring `R`, the nonzero Markoff locus `markoffSetNonzero R` is
nonempty. -/
theorem nonempty_markoffSetNonzero : Nonempty (markoffSetNonzero R) :=
  ⟨markoffOneNonzero⟩

end Nontrivial

end BundledVieta

/-! ### 2. Nonzero Markoff graphs, connected components, and functoriality -/

/-- The nonzero Markoff graph `𝒢(R)` over a commutative ring `R`: its vertices are the nonzero
points `markoffSetNonzero R` of the Markoff surface, and two distinct vertices are adjacent when
one is obtained from the other by a Vieta move. -/
@[expose] def markoffNonzeroGraph (R : Type*) [CommRing R] : SimpleGraph (markoffSetNonzero R) :=
  SimpleGraph.fromRel fun x y ↦ ∃ i : Fin 3, markoffVieta i x.1 = y.1

/-- Definitional equality for `PaperLib.NumberTheory.Diophantine.markoffNonzeroGraph`. -/
lemma markoffNonzeroGraph_def (R : Type*) [CommRing R] :
    markoffNonzeroGraph R =
      SimpleGraph.fromRel fun x y ↦ ∃ i : Fin 3, markoffVieta i x.1 = y.1 :=
  rfl

section NonzeroGraph

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Adjacency in `markoffNonzeroGraph R` characterizes pairs of distinct nonzero Markoff triples
related by a single Vieta move. -/
theorem markoffNonzeroGraph_adj {x y : markoffSetNonzero R} :
    (markoffNonzeroGraph R).Adj x y ↔ x ≠ y ∧ ∃ i : Fin 3, markoffVieta i x.1 = y.1 := by
  rw [markoffNonzeroGraph, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ ↦ or_iff_left_of_imp ?_
  rintro ⟨i, hi⟩
  exact ⟨i, by rw [← hi, markoffVieta_markoffVieta]⟩

/-- Adjacency in `markoffNonzeroGraph R` expressed in terms of the bundled Vieta involutions
`markoffVietaNonzero`. -/
theorem markoffNonzeroGraph_adj_iff_markoffVietaNonzero {x y : markoffSetNonzero R} :
    (markoffNonzeroGraph R).Adj x y ↔ x ≠ y ∧ ∃ i : Fin 3, markoffVietaNonzero i x = y := by
  simp only [markoffNonzeroGraph_adj, Subtype.ext_iff, coe_markoffVietaNonzero]

/-- For every vertex `x` of `markoffNonzeroGraph R` and index `i : Fin 3`, `markoffVietaNonzero i x`
is either adjacent to `x` or equal to `x`. -/
theorem adj_or_eq_markoffVietaNonzero (i : Fin 3) (x : markoffSetNonzero R) :
    (markoffNonzeroGraph R).Adj x (markoffVietaNonzero i x) ∨ markoffVietaNonzero i x = x := by
  rcases eq_or_ne (markoffVietaNonzero i x) x with h | h
  · exact Or.inr h
  · exact Or.inl (markoffNonzeroGraph_adj.mpr ⟨h.symm, i, rfl⟩)

/-- Every vertex `x` of `markoffNonzeroGraph R` can reach `markoffVietaNonzero i x` in at most one
step. -/
theorem reachable_markoffVietaNonzero (i : Fin 3) (x : markoffSetNonzero R) :
    (markoffNonzeroGraph R).Reachable x (markoffVietaNonzero i x) := by
  rcases adj_or_eq_markoffVietaNonzero i x with hadj | heq
  · exact hadj.reachable
  · rw [heq]

/-- Every finite word of Vieta moves applied to `x : markoffSetNonzero R` produces a vertex
reachable from `x` in `markoffNonzeroGraph R`. -/
theorem reachable_foldr_markoffVietaNonzero (l : List (Fin 3)) (x : markoffSetNonzero R) :
    (markoffNonzeroGraph R).Reachable x (l.foldr (fun i ↦ ⇑(markoffVietaNonzero i)) x) := by
  induction l with
  | nil => rfl
  | cons i l ih => exact ih.trans (reachable_markoffVietaNonzero i _)

/-- Helper extracting a Vieta-move word from an explicit walk in `markoffNonzeroGraph R`. -/
private lemma exists_foldr_of_walk {x y : markoffSetNonzero R}
    (p : (markoffNonzeroGraph R).Walk x y) :
    ∃ l : List (Fin 3), l.foldr (fun i ↦ ⇑(markoffVietaNonzero i)) x = y := by
  induction p with
  | nil => exact ⟨[], rfl⟩
  | @cons u w v hadj _ ih =>
    obtain ⟨_, i, hi⟩ := markoffNonzeroGraph_adj_iff_markoffVietaNonzero.mp hadj
    obtain ⟨l, hl⟩ := ih
    refine ⟨l ++ [i], ?_⟩
    rw [List.foldr_append, List.foldr_cons, List.foldr_nil, hi, hl]

/-- Two vertices of `markoffNonzeroGraph R` are mutually reachable if and only if one is obtained
from the other by a finite word in `markoffVietaNonzero`. -/
theorem reachable_markoffNonzeroGraph_iff_exists_foldr {x y : markoffSetNonzero R} :
    (markoffNonzeroGraph R).Reachable x y ↔
      ∃ l : List (Fin 3), l.foldr (fun i ↦ ⇑(markoffVietaNonzero i)) x = y :=
  ⟨fun ⟨p⟩ ↦ exists_foldr_of_walk p, fun ⟨l, hl⟩ ↦ hl ▸ reachable_foldr_markoffVietaNonzero l x⟩

@[simp, grind =]
theorem connectedComponentMk_markoffVietaNonzero (i : Fin 3) (x : markoffSetNonzero R) :
    (markoffNonzeroGraph R).connectedComponentMk (markoffVietaNonzero i x) =
      (markoffNonzeroGraph R).connectedComponentMk x :=
  SimpleGraph.ConnectedComponent.eq.mpr (reachable_markoffVietaNonzero i x).symm

/-- Connected components of `markoffNonzeroGraph R` are invariant under each Vieta involution. -/
@[grind =]
theorem markoffVietaNonzero_mem_supp_iff {c : (markoffNonzeroGraph R).ConnectedComponent}
    {x : markoffSetNonzero R} (i : Fin 3) :
    markoffVietaNonzero i x ∈ c.supp ↔ x ∈ c.supp := by
  simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, connectedComponentMk_markoffVietaNonzero]

/-- `SetLike` membership form of Vieta-invariance of connected components of
`markoffNonzeroGraph R`. -/
theorem markoffVietaNonzero_mem_connectedComponent_iff
    {c : (markoffNonzeroGraph R).ConnectedComponent} {x : markoffSetNonzero R} (i : Fin 3) :
    markoffVietaNonzero i x ∈ c ↔ x ∈ c :=
  markoffVietaNonzero_mem_supp_iff i

/-- Every coordinate permutation `σ : Equiv.Perm (Fin 3)` induces a graph automorphism
`x ↦ x ∘ σ⁻¹` of `markoffNonzeroGraph R`. -/
@[expose] def markoffPermIso (σ : Equiv.Perm (Fin 3)) :
    markoffNonzeroGraph R ≃g markoffNonzeroGraph R where
  toFun x := ⟨x.1 ∘ σ.symm, comp_perm_mem_markoffSetNonzero_iff.mpr x.2⟩
  invFun x := ⟨x.1 ∘ σ, comp_perm_mem_markoffSetNonzero_iff.mpr x.2⟩
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  map_rel_iff' := by
    intro x y
    let e : markoffSetNonzero R ≃ markoffSetNonzero R :=
      { toFun := fun z ↦ ⟨z.1 ∘ σ.symm, comp_perm_mem_markoffSetNonzero_iff.mpr z.2⟩
        invFun := fun z ↦ ⟨z.1 ∘ σ, comp_perm_mem_markoffSetNonzero_iff.mpr z.2⟩
        left_inv := fun z ↦ by ext i; simp
        right_inv := fun z ↦ by ext i; simp }
    change (markoffNonzeroGraph R).Adj (e x) (e y) ↔ (markoffNonzeroGraph R).Adj x y
    simp only [markoffNonzeroGraph_adj, ne_eq, e.injective.eq_iff]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      refine ⟨σ.symm i, ?_⟩
      have hperm := markoffVieta_comp_perm σ (σ.symm i) x.1
      rw [σ.apply_symm_apply] at hperm
      have hcomp : markoffVieta (σ.symm i) x.1 ∘ σ.symm = y.1 ∘ σ.symm :=
        hperm.symm.trans hi
      ext j
      simpa using congrFun hcomp (σ j)
    · rintro ⟨i, hi⟩
      refine ⟨σ i, ?_⟩
      change markoffVieta (σ i) (x.1 ∘ σ.symm) = y.1 ∘ σ.symm
      rw [markoffVieta_comp_perm, hi]

@[simp, grind =]
theorem coe_markoffPermIso (σ : Equiv.Perm (Fin 3)) (x : markoffSetNonzero R) :
    ((markoffPermIso σ x : markoffSetNonzero R) : Fin 3 → R) = x.1 ∘ σ.symm :=
  rfl

@[simp, grind =]
theorem markoffPermIso_markoffOneNonzero [Nontrivial R] (σ : Equiv.Perm (Fin 3)) :
    markoffPermIso σ (markoffOneNonzero : markoffSetNonzero R) = markoffOneNonzero := by
  ext _i
  simp

/-- Reachability from `markoffOneNonzero` in `markoffNonzeroGraph R` is invariant under all
coordinate permutations `σ : Equiv.Perm (Fin 3)`. -/
theorem reachable_markoffOneNonzero_comp_perm_iff [Nontrivial R] (σ : Equiv.Perm (Fin 3))
    (x : markoffSetNonzero R) :
    (markoffNonzeroGraph R).Reachable markoffOneNonzero
        ⟨x.1 ∘ σ, comp_perm_mem_markoffSetNonzero_iff.mpr x.2⟩ ↔
      (markoffNonzeroGraph R).Reachable markoffOneNonzero x := by
  have hiso :
      (markoffNonzeroGraph R).Reachable
          (markoffPermIso σ.symm (markoffOneNonzero : markoffSetNonzero R))
          (markoffPermIso σ.symm x) ↔
        (markoffNonzeroGraph R).Reachable markoffOneNonzero x :=
    (markoffPermIso (R := R) σ.symm).reachable_iff
  rw [markoffPermIso_markoffOneNonzero] at hiso
  exact hiso

/-- A ring homomorphism `f : R →+* S` maps a point `x ∈ markoffSet R` into `markoffSetNonzero S`
whenever `f ∘ x ≠ 0`. -/
theorem comp_mem_markoffSetNonzero {x : Fin 3 → R} (hx : x ∈ markoffSet R) (f : R →+* S)
    (hne : f ∘ x ≠ 0) : f ∘ x ∈ markoffSetNonzero S :=
  mem_markoffSetNonzero.mpr ⟨comp_mem_markoffSet hx f, hne⟩

/-- Ring homomorphisms commute with finite words of Vieta moves. -/
private lemma comp_foldr_markoffVieta (f : R →+* S) (l : List (Fin 3)) (x : Fin 3 → R) :
    f ∘ l.foldr markoffVieta x = l.foldr markoffVieta (f ∘ x) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, List.foldr_cons, comp_markoffVieta, ih]

/-- Along any ring homomorphism `f : R →+* S`, nonvanishing of `f ∘ x` is preserved along walks in
`markoffNonzeroGraph R`. -/
theorem comp_ne_zero_of_reachable (f : R →+* S) {x y : markoffSetNonzero R}
    (h : (markoffNonzeroGraph R).Reachable x y) (hx : f ∘ x.1 ≠ 0) : f ∘ y.1 ≠ 0 := by
  obtain ⟨l, hl⟩ := reachable_markoffNonzeroGraph_iff_exists_foldr.mp h
  have hy : y.1 = l.foldr markoffVieta x.1 := by
    rw [← hl, coe_foldr_markoffVietaNonzero]
  rw [hy, comp_foldr_markoffVieta]
  clear h hl hy
  induction l with
  | nil => exact hx
  | cons i l ih =>
    rw [List.foldr_cons]
    exact mt markoffVieta_eq_zero_iff.mp ih

/-- Any ring homomorphism `f : R →+* S` pushes reachability in `markoffNonzeroGraph R` forward to
`markoffNonzeroGraph S` on every connected component whose image avoids `0`. -/
theorem reachable_comp_of_reachable (f : R →+* S) {x y : markoffSetNonzero R}
    (h : (markoffNonzeroGraph R).Reachable x y) (hx : f ∘ x.1 ≠ 0) :
    (markoffNonzeroGraph S).Reachable
      ⟨f ∘ x.1, comp_mem_markoffSetNonzero (markoffSetNonzero_subset_markoffSet x.2) f hx⟩
      ⟨f ∘ y.1, comp_mem_markoffSetNonzero (markoffSetNonzero_subset_markoffSet y.2) f
        (comp_ne_zero_of_reachable f h hx)⟩ := by
  obtain ⟨l, hl⟩ := reachable_markoffNonzeroGraph_iff_exists_foldr.mp h
  let xS : markoffSetNonzero S :=
    ⟨f ∘ x.1, comp_mem_markoffSetNonzero (markoffSetNonzero_subset_markoffSet x.2) f hx⟩
  suffices hfold : l.foldr (fun i ↦ ⇑(markoffVietaNonzero i)) xS =
      ⟨f ∘ y.1, comp_mem_markoffSetNonzero (markoffSetNonzero_subset_markoffSet y.2) f
        (comp_ne_zero_of_reachable f h hx)⟩ by
    rw [← hfold]
    exact reachable_foldr_markoffVietaNonzero l xS
  apply Subtype.ext
  rw [coe_foldr_markoffVietaNonzero]
  change l.foldr markoffVieta (f ∘ x.1) = f ∘ y.1
  have hy : y.1 = l.foldr markoffVieta x.1 := by
    rw [← hl, coe_foldr_markoffVietaNonzero]
  rw [hy, comp_foldr_markoffVieta]

/-- Over any nontrivial commutative ring `R`, `markoffNonzeroGraph R` has at least one connected
component (containing `markoffOneNonzero`). -/
instance instNonemptyConnectedComponentMarkoffNonzeroGraph [Nontrivial R] :
    Nonempty (markoffNonzeroGraph R).ConnectedComponent :=
  ⟨(markoffNonzeroGraph R).connectedComponentMk markoffOneNonzero⟩

/-- For any nontrivial commutative ring `R` and any positive integer Markoff triple
`x ∈ positiveMarkoffTriples`, reducing the coordinates of `x` into `R` never produces the zero
triple `(0, 0, 0)` (by pairwise coprimality of `x 0` and `x 1` in `ℤ`). -/
theorem intCast_comp_ne_zero_of_mem_positiveMarkoffTriples [Nontrivial R] {x : Fin 3 → ℤ}
    (hx : x ∈ positiveMarkoffTriples) : ((Int.cast : ℤ → R) ∘ x) ≠ 0 := by
  intro h0
  obtain ⟨u, v, huv⟩ := isCoprime_of_mem_positiveMarkoffTriples hx (i := 0) (j := 1) (by decide)
  have hx0 : (x 0 : R) = 0 := congrFun h0 0
  have hx1 : (x 1 : R) = 0 := congrFun h0 1
  have h1 : (1 : R) = 0 := by
    calc
      (1 : R) = ((u * x 0 + v * x 1 : ℤ) : R) := by rw [huv, Int.cast_one]
      _ = u * (x 0 : R) + v * (x 1 : R) := by push_cast; rfl
      _ = 0 := by rw [hx0, hx1]; ring
  exact one_ne_zero h1

/-- Every positive integer Markoff triple `x ∈ positiveMarkoffTriples` reduces to a nonzero point of
the Markoff surface `markoffSetNonzero R` over any nontrivial commutative ring `R`. -/
theorem intCast_mem_markoffSetNonzero_of_mem_positiveMarkoffTriples [Nontrivial R] {x : Fin 3 → ℤ}
    (hx : x ∈ positiveMarkoffTriples) :
    ((Int.cast : ℤ → R) ∘ x) ∈ markoffSetNonzero R :=
  comp_mem_markoffSetNonzero (positiveMarkoffTriples_subset_markoffSet hx) (Int.castRingHom R)
    (intCast_comp_ne_zero_of_mem_positiveMarkoffTriples hx)

end NonzeroGraph

/-- Canonical reduction map from positive integer Markoff triples `positiveMarkoffTriples` to the
nonzero Markoff locus `markoffSetNonzero R` over a nontrivial commutative ring `R`. -/
@[expose] def positiveMarkoffToNonzero (R : Type*) [CommRing R] [Nontrivial R]
    (x : positiveMarkoffTriples) : markoffSetNonzero R :=
  ⟨(Int.cast : ℤ → R) ∘ x.1, intCast_mem_markoffSetNonzero_of_mem_positiveMarkoffTriples x.2⟩

section PositiveMarkoffReduction

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Definitional equality for `PaperLib.NumberTheory.Diophantine.positiveMarkoffToNonzero`. -/
lemma positiveMarkoffToNonzero_def (x : positiveMarkoffTriples) :
    positiveMarkoffToNonzero R x =
      ⟨(Int.cast : ℤ → R) ∘ x.1,
        intCast_mem_markoffSetNonzero_of_mem_positiveMarkoffTriples x.2⟩ :=
  rfl

@[simp, grind =]
theorem coe_positiveMarkoffToNonzero (x : positiveMarkoffTriples) :
    ((positiveMarkoffToNonzero R x : markoffSetNonzero R) : Fin 3 → R) =
      (Int.cast : ℤ → R) ∘ x.1 :=
  rfl

@[simp, grind =]
theorem positiveMarkoffToNonzero_one :
    positiveMarkoffToNonzero R ⟨1, one_mem_positiveMarkoffTriples⟩ = markoffOneNonzero := by
  ext i
  simp

@[simp, grind =]
theorem positiveMarkoffToNonzero_markoffVieta (i : Fin 3)
    (x : positiveMarkoffTriples) :
    positiveMarkoffToNonzero R ⟨markoffVieta i x.1, markoffVieta_mem_positiveMarkoffTriples x.2 i⟩ =
      markoffVietaNonzero i (positiveMarkoffToNonzero R x) := by
  ext j
  simpa using congrFun (comp_markoffVieta (Int.castRingHom R) i x.1) j

/-- Adjacent positive Markoff triples map under `positiveMarkoffToNonzero R` either to adjacent
vertices or to the same vertex of `markoffNonzeroGraph R`. -/
theorem adj_or_eq_positiveMarkoffToNonzero_of_adj {x y : positiveMarkoffTriples}
    (hadj : markoffGraph.Adj x y) :
    (markoffNonzeroGraph R).Adj (positiveMarkoffToNonzero R x) (positiveMarkoffToNonzero R y) ∨
      positiveMarkoffToNonzero R x = positiveMarkoffToNonzero R y := by
  obtain ⟨_, i, hi⟩ := markoffGraph_adj.mp hadj
  have hy : y = ⟨markoffVieta i x.1, markoffVieta_mem_positiveMarkoffTriples x.2 i⟩ :=
    Subtype.ext hi.symm
  rw [hy, positiveMarkoffToNonzero_markoffVieta]
  exact (adj_or_eq_markoffVietaNonzero i (positiveMarkoffToNonzero R x)).imp_right Eq.symm

/-- `positiveMarkoffToNonzero R` preserves reachability from `markoffGraph` to
`markoffNonzeroGraph R`. -/
theorem reachable_positiveMarkoffToNonzero_of_reachable
    {x y : positiveMarkoffTriples} (h : markoffGraph.Reachable x y) :
    (markoffNonzeroGraph R).Reachable
      (positiveMarkoffToNonzero R x) (positiveMarkoffToNonzero R y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons u w v hadj _ ih =>
    rcases adj_or_eq_positiveMarkoffToNonzero_of_adj (R := R) hadj with hadjR | heqR
    · exact hadjR.reachable.trans ih
    · rwa [heqR]

/-- For every positive Markoff triple `x ∈ positiveMarkoffTriples`, its reduction
`positiveMarkoffToNonzero R x` lies in the connected component of `markoffOneNonzero` in
`markoffNonzeroGraph R`. -/
theorem reachable_markoffOneNonzero_positiveMarkoffToNonzero
    (x : positiveMarkoffTriples) :
    (markoffNonzeroGraph R).Reachable markoffOneNonzero (positiveMarkoffToNonzero R x) := by
  rw [← positiveMarkoffToNonzero_one (R := R)]
  exact reachable_positiveMarkoffToNonzero_of_reachable
    (markoffGraph_connected.preconnected ⟨1, one_mem_positiveMarkoffTriples⟩ x)

end PositiveMarkoffReduction

/-! ### 3. Modulo-`n` Markoff graphs, Baragar's conjecture, and lifting characterization -/

/-- The modulo-`n` Markoff graph `𝒢_n := 𝒢(ℤ/nℤ)` on `markoffSetNonzero (ZMod n)`. -/
@[expose] def markoffModGraph (n : ℕ) : SimpleGraph (markoffSetNonzero (ZMod n)) :=
  markoffNonzeroGraph (ZMod n)

/-- Definitional equality for `PaperLib.NumberTheory.Diophantine.markoffModGraph`. -/
lemma markoffModGraph_def (n : ℕ) :
    markoffModGraph n = markoffNonzeroGraph (ZMod n) :=
  rfl

/-- Adjacency in `markoffModGraph n` characterizes pairs of distinct nonzero Markoff triples over
`ZMod n` related by a single Vieta move. -/
theorem markoffModGraph_adj {n : ℕ} {x y : markoffSetNonzero (ZMod n)} :
    (markoffModGraph n).Adj x y ↔ x ≠ y ∧ ∃ i : Fin 3, markoffVieta i x.1 = y.1 :=
  markoffNonzeroGraph_adj

@[simp, grind =]
theorem connectedComponentMk_markoffModGraph_markoffVietaNonzero {n : ℕ} (i : Fin 3)
    (x : markoffSetNonzero (ZMod n)) :
    (markoffModGraph n).connectedComponentMk (markoffVietaNonzero i x) =
      (markoffModGraph n).connectedComponentMk x :=
  connectedComponentMk_markoffVietaNonzero i x

/-- Connected components of `markoffModGraph n` are invariant under each Vieta involution. -/
@[grind =]
theorem markoffVietaNonzero_mem_supp_markoffModGraph_iff {n : ℕ}
    {c : (markoffModGraph n).ConnectedComponent} {x : markoffSetNonzero (ZMod n)} (i : Fin 3) :
    markoffVietaNonzero i x ∈ c.supp ↔ x ∈ c.supp :=
  markoffVietaNonzero_mem_supp_iff i

/-- Whenever `ZMod n` is nontrivial (in particular for every `n > 1` via `[Fact (1 < n)]`),
`markoffModGraph n` has at least one connected component. -/
instance instNonemptyConnectedComponentMarkoffModGraph (n : ℕ) [Nontrivial (ZMod n)] :
    Nonempty (markoffModGraph n).ConnectedComponent :=
  instNonemptyConnectedComponentMarkoffNonzeroGraph

/-- *Baragar's conjecture at `p`* (1991): the modulo-`p` Markoff graph `markoffModGraph p` is
connected. -/
@[expose] def BaragarConjectureAt (p : ℕ) : Prop :=
  (markoffModGraph p).Connected

/-- Definitional equality for `PaperLib.NumberTheory.Diophantine.BaragarConjectureAt`. -/
lemma baragarConjectureAt_def (p : ℕ) :
    BaragarConjectureAt p = (markoffModGraph p).Connected :=
  rfl

/-- Unfolding characterization of `BaragarConjectureAt p` as connectivity of
`markoffModGraph p`. -/
@[grind =]
theorem baragarConjectureAt_iff {p : ℕ} :
    BaragarConjectureAt p ↔ (markoffModGraph p).Connected :=
  Iff.rfl

/-- **Baragar's Conjecture** (A. Baragar, *The Markoff equation and equations of Hurwitz*, PhD
thesis, Brown University, 1991): for every prime `p`, the modulo-`p` Markoff graph
`markoffModGraph p` is connected. -/
@[expose] def BaragarConjecture : Prop :=
  ∀ p : ℕ, p.Prime → BaragarConjectureAt p

/-- Definitional equality for `PaperLib.NumberTheory.Diophantine.BaragarConjecture`. -/
lemma baragarConjecture_def :
    BaragarConjecture = ∀ p : ℕ, p.Prime → BaragarConjectureAt p :=
  rfl

/-- Unfolding characterization of `BaragarConjecture` as universal connectivity of
`markoffModGraph p` across all primes `p`. -/
theorem baragarConjecture_iff :
    BaragarConjecture ↔ ∀ p : ℕ, p.Prime → BaragarConjectureAt p :=
  Iff.rfl

/-- Over any nontrivial commutative ring `R`, the nonzero Markoff graph `markoffNonzeroGraph R` is
connected if and only if every `y ∈ markoffSetNonzero R` lifts to a positive integer Markoff triple
`x ∈ positiveMarkoffTriples`. -/
theorem connected_markoffNonzeroGraph_iff_forall_lifts_positive {R : Type*} [CommRing R]
    [Nontrivial R] :
    (markoffNonzeroGraph R).Connected ↔
      ∀ y ∈ markoffSetNonzero R, ∃ x ∈ positiveMarkoffTriples, ((Int.cast : ℤ → R) ∘ x) = y := by
  constructor
  · intro hconn y hy
    have hreach : (markoffNonzeroGraph R).Reachable markoffOneNonzero ⟨y, hy⟩ :=
      hconn.preconnected markoffOneNonzero ⟨y, hy⟩
    obtain ⟨l, hl⟩ := reachable_markoffNonzeroGraph_iff_exists_foldr.mp hreach
    refine ⟨l.foldr markoffVieta 1, foldr_markoffVieta_mem_positiveMarkoffTriples l, ?_⟩
    have hcoe : l.foldr markoffVieta (1 : Fin 3 → R) = y := by
      simpa using congrArg Subtype.val hl
    rw [← hcoe]
    have hcast : ((Int.cast : ℤ → R) ∘ (1 : Fin 3 → ℤ)) = (1 : Fin 3 → R) := by
      ext i
      simp
    rw [← hcast]
    exact comp_foldr_markoffVieta (Int.castRingHom R) l 1
  · intro hlift
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨markoffOneNonzero, fun ⟨y, hy⟩ ↦ ?_⟩
    obtain ⟨x, hx, hxy⟩ := hlift y hy
    have heq : positiveMarkoffToNonzero R ⟨x, hx⟩ = ⟨y, hy⟩ := Subtype.ext hxy
    rw [← heq]
    exact reachable_markoffOneNonzero_positiveMarkoffToNonzero ⟨x, hx⟩

/-- For every modulus `n` with `ZMod n` nontrivial (i.e., `n ≠ 1`), `BaragarConjectureAt n` holds
if and only if every nonzero solution in `markoffSetNonzero (ZMod n)` lifts to a positive integer
Markoff triple `x ∈ positiveMarkoffTriples`. -/
theorem baragarConjectureAt_iff_forall_lifts_positive {n : ℕ} [Nontrivial (ZMod n)] :
    BaragarConjectureAt n ↔
      ∀ y ∈ markoffSetNonzero (ZMod n),
        ∃ x ∈ positiveMarkoffTriples, ((Int.cast : ℤ → ZMod n) ∘ x) = y :=
  connected_markoffNonzeroGraph_iff_forall_lifts_positive

/-- Conditional consequence of Baragar's conjecture: assuming `BaragarConjecture`, every nonzero
modulo-`p` Markoff triple at a prime `p` lifts to a positive integer Markoff triple. -/
theorem BaragarConjecture.exists_mem_positiveMarkoffTriples_intCast_eq (h : BaragarConjecture)
    {p : ℕ} (hp : p.Prime) {y : Fin 3 → ZMod p} (hy : y ∈ markoffSetNonzero (ZMod p)) :
    ∃ x ∈ positiveMarkoffTriples, ((Int.cast : ℤ → ZMod p) ∘ x) = y := by
  have : Fact p.Prime := ⟨hp⟩
  exact baragarConjectureAt_iff_forall_lifts_positive.mp (h p hp) y hy

/-- Whenever `BaragarConjectureAt n` holds, every connected component of `markoffModGraph n` has
full support `Set.univ`. -/
theorem supp_connectedComponent_markoffModGraph_eq_univ {n : ℕ} (hn : BaragarConjectureAt n)
    (c : (markoffModGraph n).ConnectedComponent) : c.supp = Set.univ := by
  obtain ⟨u, hu⟩ := c.nonempty_supp
  ext v
  simp only [Set.mem_univ, iff_true]
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu ⊢
  rw [← hu, SimpleGraph.ConnectedComponent.eq]
  exact hn.preconnected v u

/-- Whenever `BaragarConjectureAt n` holds, every connected component `c` of `markoffModGraph n`
has cardinality `c.supp.ncard = (markoffSetNonzero (ZMod n)).ncard`. -/
theorem ncard_supp_connectedComponent_markoffModGraph {n : ℕ} (hn : BaragarConjectureAt n)
    (c : (markoffModGraph n).ConnectedComponent) :
    c.supp.ncard = (markoffSetNonzero (ZMod n)).ncard := by
  rw [supp_connectedComponent_markoffModGraph_eq_univ hn c, Set.ncard_univ, Nat.card_coe_set_eq]

/-- Canonical bijective-on-vertices graph homomorphism embedding the Vieta-only nonzero Markoff
graph `markoffNonzeroGraph R` into the generalized Markoff solution graph
`genMarkoffGraph (3 : R) 0`. -/
@[expose] def markoffNonzeroGraphToGenHom (R : Type*) [CommRing R] :
    markoffNonzeroGraph R →g genMarkoffGraph (3 : R) 0 where
  toFun u := ⟨u.1, (genMarkoffSetNonzero_three_zero (R := R)).symm ▸ u.2⟩
  map_rel' {u v} hadj := by
    obtain ⟨hne, i, hi⟩ := markoffNonzeroGraph_adj.mp hadj
    refine ⟨fun h ↦ hne (Subtype.ext (Subtype.mk.inj h)), ?_⟩
    exact Or.inr (Or.inr ⟨i, by rw [genMarkoffVieta_three]; exact hi.symm⟩)

/-- Connectivity of the Vieta-only modulo-`m` Markoff graph (`BaragarConjectureAt m`) implies
connectivity of the generalized modular Markoff graph (`BaragarBgsConjectureAt m`). -/
theorem BaragarConjectureAt.baragarBgsConjectureAt {m : ℕ} (h : BaragarConjectureAt m) :
    BaragarBgsConjectureAt m := by
  rw [baragarBgsConjectureAt_iff]
  obtain ⟨u₀⟩ := h.nonempty
  have : Nonempty (genMarkoffSetNonzero (3 : ZMod m) 0) :=
    ⟨markoffNonzeroGraphToGenHom (ZMod m) u₀⟩
  refine ⟨fun u v ↦ ?_⟩
  let u' : markoffSetNonzero (ZMod m) :=
    ⟨u.1, genMarkoffSetNonzero_three_zero (R := ZMod m) ▸ u.2⟩
  let v' : markoffSetNonzero (ZMod m) :=
    ⟨v.1, genMarkoffSetNonzero_three_zero (R := ZMod m) ▸ v.2⟩
  exact (h.preconnected u' v').map (markoffNonzeroGraphToGenHom (ZMod m))

/-- If `d` divides `c.supp.ncard` for every connected component `c` of `markoffModGraph m`, then `d`
divides `PaperLib.SimpleGraph.ConnectedComponent.card D` for every connected component `D` of
`genMarkoffGraph (3 : ZMod m) 0`. -/
theorem dvd_card_connectedComponent_genMarkoffGraph_of_forall_markoffModGraph {m d : ℕ}
    [Finite (markoffSetNonzero (ZMod m))]
    (hd : ∀ c : (markoffModGraph m).ConnectedComponent, d ∣ c.supp.ncard)
    (D : (genMarkoffGraph (3 : ZMod m) 0).ConnectedComponent) :
    d ∣ PaperLib.SimpleGraph.ConnectedComponent.card D := by
  classical
  have : Fintype (markoffSetNonzero (ZMod m)) := Fintype.ofFinite _
  have : Fintype (markoffModGraph m).ConnectedComponent := Fintype.ofFinite _
  let φ : markoffModGraph m →g genMarkoffGraph (3 : ZMod m) 0 :=
    markoffNonzeroGraphToGenHom (ZMod m)
  let U : Finset (markoffSetNonzero (ZMod m)) := Finset.univ.filter fun u ↦ φ u ∈ D.supp
  have hcard : PaperLib.SimpleGraph.ConnectedComponent.card D = U.card := by
    rw [PaperLib.SimpleGraph.ConnectedComponent.card_def, ← Fintype.card_coe U,
      ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      ({ toFun := fun v : D.supp ↦
            ⟨⟨v.1.1, genMarkoffSetNonzero_three_zero (R := ZMod m) ▸ v.1.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩
         invFun := fun u : U ↦ ⟨φ u.1, (Finset.mem_filter.mp u.2).2⟩
         left_inv := fun _ ↦ rfl
         right_inv := fun _ ↦ rfl } : D.supp ≃ U)
  rw [hcard, Finset.card_eq_sum_card_fiberwise
    (f := fun u : markoffSetNonzero (ZMod m) ↦ (markoffModGraph m).connectedComponentMk u)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.dvd_sum fun c _ ↦ ?_
  by_cases hne : ∃ u ∈ U, (markoffModGraph m).connectedComponentMk u = c
  · obtain ⟨u, huU, rfl⟩ := hne
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.ConnectedComponent.mem_supp_iff] at huU
    have hfilt :
        U.filter (fun v ↦ (markoffModGraph m).connectedComponentMk v =
          (markoffModGraph m).connectedComponentMk u) =
        ((markoffModGraph m).connectedComponentMk u).supp.toFinset := by
      ext v
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
        SimpleGraph.ConnectedComponent.mem_supp_iff]
      refine ⟨fun h ↦ h.2, fun hv ↦ ⟨?_, hv⟩⟩
      have hreach : (genMarkoffGraph (3 : ZMod m) 0).Reachable (φ u) (φ v) :=
        (SimpleGraph.ConnectedComponent.exact hv.symm).map φ
      exact (SimpleGraph.ConnectedComponent.eq.mpr hreach).symm.trans huU
    rw [hfilt, ← Set.ncard_eq_toFinset_card']
    exact hd _
  · have hemp : U.filter (fun v ↦ (markoffModGraph m).connectedComponentMk v = c) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v hvU hvc
      exact hne ⟨v, hvU, hvc⟩
    rw [hemp, Finset.card_empty]
    exact dvd_zero d

/-! ### 4. Explicit structure and unconditional base cases at `p = 2, 3, 5` -/

/-- Explicit action of `markoffVieta 0` on a `3`-vector `![a, b, c]`. -/
private lemma markoffVieta_zero_vec {R : Type*} [CommRing R] (a b c : R) :
    markoffVieta 0 ![a, b, c] = ![3 * b * c - a, b, c] := by
  ext j
  fin_cases j <;> simp

/-- Explicit action of `markoffVieta 1` on a `3`-vector `![a, b, c]`. -/
private lemma markoffVieta_one_vec {R : Type*} [CommRing R] (a b c : R) :
    markoffVieta 1 ![a, b, c] = ![a, 3 * c * a - b, c] := by
  ext j
  fin_cases j <;> simp

/-- Explicit action of `markoffVieta 2` on a `3`-vector `![a, b, c]`. -/
private lemma markoffVieta_two_vec {R : Type*} [CommRing R] (a b c : R) :
    markoffVieta 2 ![a, b, c] = ![a, b, 3 * a * b - c] := by
  ext j
  fin_cases j <;> simp

/-- Identification of `(1 : Fin 3 → R)` with `![1, 1, 1]`. -/
private lemma one_eq_vec {R : Type*} [CommRing R] :
    (1 : Fin 3 → R) = ![1, 1, 1] := by
  ext j
  fin_cases j <;> rfl

/-- Helper expressing `(markoffSetNonzero (ZMod n)).ncard` as the cardinality of an explicit
filtered `Finset` on `Fin 3 → ZMod n` when `n ≠ 0`. -/
private lemma ncard_markoffSetNonzero_zmod_eq_card_filter (n : ℕ) [NeZero n] :
    (markoffSetNonzero (ZMod n)).ncard =
      (Finset.univ.filter fun x : Fin 3 → ZMod n ↦
        x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 3 * x 0 * x 1 * x 2 ∧ x ≠ 0).card := by
  have hset : markoffSetNonzero (ZMod n) =
      ↑(Finset.univ.filter fun x : Fin 3 → ZMod n ↦
        x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 3 * x 0 * x 1 * x 2 ∧ x ≠ 0) := by
    ext x
    simp [mem_markoffSetNonzero, mem_markoffSet]
  rw [hset, Set.ncard_coe_finset]

/-- Helper transferring reachability from `markoffOneNonzero` across a coordinate permutation. -/
private lemma reachable_markoffOneNonzero_of_eq_comp_perm {R : Type*} [CommRing R] [Nontrivial R]
    {z : markoffSetNonzero R} (hz : (markoffNonzeroGraph R).Reachable markoffOneNonzero z)
    (σ : Equiv.Perm (Fin 3)) {y : markoffSetNonzero R} (hy : y.1 = z.1 ∘ σ) :
    (markoffNonzeroGraph R).Reachable markoffOneNonzero y := by
  have hy_eq : y = ⟨z.1 ∘ σ, comp_perm_mem_markoffSetNonzero_iff.mpr z.2⟩ := Subtype.ext hy
  rw [hy_eq]
  exact (reachable_markoffOneNonzero_comp_perm_iff σ z).mpr hz

/-! #### `p = 2` -/

/-- Over `ZMod 2`, the nonzero Markoff locus consists precisely of `(1, 1, 1)` and the three
weight-`2` triples `(0, 1, 1)`, `(1, 0, 1)`, and `(1, 1, 0)`. -/
theorem mem_markoffSetNonzero_zmod_two_iff {x : Fin 3 → ZMod 2} :
    x ∈ markoffSetNonzero (ZMod 2) ↔
      x = 1 ∨ x = ![0, 1, 1] ∨ x = ![1, 0, 1] ∨ x = ![1, 1, 0] := by
  rw [mem_markoffSetNonzero, mem_markoffSet]
  revert x
  decide

/-- `markoffSetNonzero (ZMod 2)` has cardinality `4`. -/
@[simp]
theorem ncard_markoffSetNonzero_zmod_two : (markoffSetNonzero (ZMod 2)).ncard = 4 := by
  rw [ncard_markoffSetNonzero_zmod_eq_card_filter 2]
  decide

/-- `Nat.card` form of `ncard_markoffSetNonzero_zmod_two`. -/
theorem card_markoffSetNonzero_zmod_two : Nat.card (markoffSetNonzero (ZMod 2)) = 4 := by
  rw [Nat.card_coe_set_eq, ncard_markoffSetNonzero_zmod_two]

/-- **Unconditional base case (`p = 2`).** The modulo-`2` Markoff graph `markoffModGraph 2` is
connected. -/
theorem baragarConjectureAt_two : BaragarConjectureAt 2 := by
  rw [baragarConjectureAt_iff, markoffModGraph_def,
    SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨markoffOneNonzero, fun y ↦ ?_⟩
  rcases mem_markoffSetNonzero_zmod_two_iff.mp y.2 with hy | hy | hy | hy
  · have h : y = markoffOneNonzero := Subtype.ext hy
    rw [h]
  · have h : y = markoffVietaNonzero 0 markoffOneNonzero := by
      apply Subtype.ext
      rw [hy, coe_markoffVietaNonzero, coe_markoffOneNonzero, one_eq_vec, markoffVieta_zero_vec]
      decide
    rw [h]
    exact reachable_markoffVietaNonzero 0 markoffOneNonzero
  · have h : y = markoffVietaNonzero 1 markoffOneNonzero := by
      apply Subtype.ext
      rw [hy, coe_markoffVietaNonzero, coe_markoffOneNonzero, one_eq_vec, markoffVieta_one_vec]
      decide
    rw [h]
    exact reachable_markoffVietaNonzero 1 markoffOneNonzero
  · have h : y = markoffVietaNonzero 2 markoffOneNonzero := by
      apply Subtype.ext
      rw [hy, coe_markoffVietaNonzero, coe_markoffOneNonzero, one_eq_vec, markoffVieta_two_vec]
      decide
    rw [h]
    exact reachable_markoffVietaNonzero 2 markoffOneNonzero

/-- Every connected component of `markoffModGraph 2` has `4` vertices. -/
theorem ncard_supp_connectedComponent_markoffModGraph_two
    (c : (markoffModGraph 2).ConnectedComponent) : c.supp.ncard = 4 := by
  rw [ncard_supp_connectedComponent_markoffModGraph baragarConjectureAt_two c,
    ncard_markoffSetNonzero_zmod_two]

/-- At `p = 2`, the size of every connected component of `markoffModGraph 2` is divisible by `2`. -/
theorem two_dvd_ncard_supp_connectedComponent_markoffModGraph_two
    (c : (markoffModGraph 2).ConnectedComponent) : 2 ∣ c.supp.ncard := by
  rw [ncard_supp_connectedComponent_markoffModGraph_two c]
  exact ⟨2, rfl⟩

/-! #### `p = 3` -/

/-- Over `ZMod 3`, a triple lies in `markoffSetNonzero (ZMod 3)` if and only if each coordinate is
`1` or `-1` (`X*(𝔽₃) = {±1}³`). -/
theorem mem_markoffSetNonzero_zmod_three_iff {x : Fin 3 → ZMod 3} :
    x ∈ markoffSetNonzero (ZMod 3) ↔ ∀ i : Fin 3, x i = 1 ∨ x i = -1 := by
  rw [mem_markoffSetNonzero, mem_markoffSet]
  revert x
  decide

/-- `markoffSetNonzero (ZMod 3)` has cardinality `8`. -/
@[simp]
theorem ncard_markoffSetNonzero_zmod_three : (markoffSetNonzero (ZMod 3)).ncard = 8 := by
  rw [ncard_markoffSetNonzero_zmod_eq_card_filter 3]
  decide

/-- `Nat.card` form of `ncard_markoffSetNonzero_zmod_three`. -/
theorem card_markoffSetNonzero_zmod_three : Nat.card (markoffSetNonzero (ZMod 3)) = 8 := by
  rw [Nat.card_coe_set_eq, ncard_markoffSetNonzero_zmod_three]

/-- **Unconditional base case (`p = 3`).** The modulo-`3` Markoff graph `markoffModGraph 3` is
connected. -/
theorem baragarConjectureAt_three : BaragarConjectureAt 3 := by
  rw [baragarConjectureAt_iff, markoffModGraph_def,
    SimpleGraph.connected_iff_exists_forall_reachable]
  have h3 : (3 : ZMod 3) = 0 := by decide
  refine ⟨markoffOneNonzero, fun y ↦ ?_⟩
  have hsign := mem_markoffSetNonzero_zmod_three_iff.mp y.2
  have hstep₀ : ∃ z₀ : markoffSetNonzero (ZMod 3),
      (markoffNonzeroGraph (ZMod 3)).Reachable markoffOneNonzero z₀ ∧
        z₀.1 = ![y.1 0, 1, 1] := by
    rcases hsign 0 with h0 | h0
    · exact ⟨markoffOneNonzero, .refl _, by rw [h0, coe_markoffOneNonzero, one_eq_vec]⟩
    · refine ⟨markoffVietaNonzero 0 markoffOneNonzero, reachable_markoffVietaNonzero 0 _, ?_⟩
      rw [h0, coe_markoffVietaNonzero, coe_markoffOneNonzero, one_eq_vec, markoffVieta_zero_vec]
      decide
  obtain ⟨z₀, hr₀, hz₀⟩ := hstep₀
  have hstep₁ : ∃ z₁ : markoffSetNonzero (ZMod 3),
      (markoffNonzeroGraph (ZMod 3)).Reachable z₀ z₁ ∧
        z₁.1 = ![y.1 0, y.1 1, 1] := by
    rcases hsign 1 with h1 | h1
    · exact ⟨z₀, .refl _, by rw [h1, hz₀]⟩
    · refine ⟨markoffVietaNonzero 1 z₀, reachable_markoffVietaNonzero 1 z₀, ?_⟩
      rw [h1, coe_markoffVietaNonzero, hz₀, markoffVieta_one_vec, h3, zero_mul, zero_mul, zero_sub]
  obtain ⟨z₁, hr₁, hz₁⟩ := hstep₁
  have hstep₂ : ∃ z₂ : markoffSetNonzero (ZMod 3),
      (markoffNonzeroGraph (ZMod 3)).Reachable z₁ z₂ ∧
        z₂.1 = ![y.1 0, y.1 1, y.1 2] := by
    rcases hsign 2 with h2 | h2
    · exact ⟨z₁, .refl _, by rw [h2, hz₁]⟩
    · refine ⟨markoffVietaNonzero 2 z₁, reachable_markoffVietaNonzero 2 z₁, ?_⟩
      rw [h2, coe_markoffVietaNonzero, hz₁, markoffVieta_two_vec, h3, zero_mul, zero_mul, zero_sub]
  obtain ⟨z₂, hr₂, hz₂⟩ := hstep₂
  have hy_eq : z₂ = y := by
    ext j
    rw [hz₂]
    fin_cases j <;> rfl
  exact hy_eq ▸ (hr₀.trans (hr₁.trans hr₂))

/-- Every connected component of `markoffModGraph 3` has `8` vertices. -/
theorem ncard_supp_connectedComponent_markoffModGraph_three
    (c : (markoffModGraph 3).ConnectedComponent) : c.supp.ncard = 8 := by
  rw [ncard_supp_connectedComponent_markoffModGraph baragarConjectureAt_three c,
    ncard_markoffSetNonzero_zmod_three]

/-- At `p = 3`, the size `8` of the connected component of `markoffModGraph 3` is **not** divisible
by `3` (demonstrating why Chen's congruence `p ∣ |𝒞|` requires `p ≠ 3`). -/
theorem not_three_dvd_ncard_supp_connectedComponent_markoffModGraph_three
    (c : (markoffModGraph 3).ConnectedComponent) : ¬ 3 ∣ c.supp.ncard := by
  rw [ncard_supp_connectedComponent_markoffModGraph_three c]
  omega

/-! #### `p = 5` -/

/-- `markoffSetNonzero (ZMod 5)` has cardinality `40`. -/
@[simp]
theorem ncard_markoffSetNonzero_zmod_five : (markoffSetNonzero (ZMod 5)).ncard = 40 := by
  rw [ncard_markoffSetNonzero_zmod_eq_card_filter 5]
  decide

/-- `Nat.card` form of `ncard_markoffSetNonzero_zmod_five`. -/
theorem card_markoffSetNonzero_zmod_five : Nat.card (markoffSetNonzero (ZMod 5)) = 40 := by
  rw [Nat.card_coe_set_eq, ncard_markoffSetNonzero_zmod_five]

/-- **Unconditional base case (`p = 5`).** The modulo-`5` Markoff graph `markoffModGraph 5` is
connected. -/
theorem baragarConjectureAt_five : BaragarConjectureAt 5 := by
  have : Fact (1 < 5) := ⟨by decide⟩
  rw [baragarConjectureAt_iff, markoffModGraph_def,
    SimpleGraph.connected_iff_exists_forall_reachable]
  let u₀ : markoffSetNonzero (ZMod 5) := markoffOneNonzero
  let u₁ := markoffVietaNonzero 2 u₀
  let u₂ := markoffVietaNonzero 1 u₁
  let u₃ := markoffVietaNonzero 0 u₂
  let u₄ := markoffVietaNonzero 2 u₂
  let u₅ := markoffVietaNonzero 0 u₄
  let u₆ := markoffVietaNonzero 1 u₄
  let u₇ := markoffVietaNonzero 1 u₃
  let u₈ := markoffVietaNonzero 2 u₇
  have hr₀ : (markoffNonzeroGraph (ZMod 5)).Reachable markoffOneNonzero u₀ :=
    SimpleGraph.Reachable.refl _
  have hr₁ := hr₀.trans (reachable_markoffVietaNonzero 2 u₀)
  have hr₂ := hr₁.trans (reachable_markoffVietaNonzero 1 u₁)
  have hr₃ := hr₂.trans (reachable_markoffVietaNonzero 0 u₂)
  have hr₄ := hr₂.trans (reachable_markoffVietaNonzero 2 u₂)
  have hr₅ := hr₄.trans (reachable_markoffVietaNonzero 0 u₄)
  have hr₆ := hr₄.trans (reachable_markoffVietaNonzero 1 u₄)
  have hr₇ := hr₃.trans (reachable_markoffVietaNonzero 1 u₃)
  have hr₈ := hr₇.trans (reachable_markoffVietaNonzero 2 u₇)
  have hu₀ : u₀.1 = ![1, 1, 1] := one_eq_vec
  have hu₁ : u₁.1 = ![1, 1, 2] := by
    rw [coe_markoffVietaNonzero, hu₀, markoffVieta_two_vec]; decide
  have hu₂ : u₂.1 = ![1, 0, 2] := by
    rw [coe_markoffVietaNonzero, hu₁, markoffVieta_one_vec]; decide
  have hu₃ : u₃.1 = ![4, 0, 2] := by
    rw [coe_markoffVietaNonzero, hu₂, markoffVieta_zero_vec]; decide
  have hu₄ : u₄.1 = ![1, 0, 3] := by
    rw [coe_markoffVietaNonzero, hu₂, markoffVieta_two_vec]; decide
  have hu₅ : u₅.1 = ![4, 0, 3] := by
    rw [coe_markoffVietaNonzero, hu₄, markoffVieta_zero_vec]; decide
  have hu₆ : u₆.1 = ![1, 4, 3] := by
    rw [coe_markoffVietaNonzero, hu₄, markoffVieta_one_vec]; decide
  have hu₇ : u₇.1 = ![4, 4, 2] := by
    rw [coe_markoffVietaNonzero, hu₃, markoffVieta_one_vec]; decide
  have hu₈ : u₈.1 = ![4, 4, 1] := by
    rw [coe_markoffVietaNonzero, hu₇, markoffVieta_two_vec]; decide
  let L : List (ZMod 5 × ZMod 5 × ZMod 5) :=
    [(1, 1, 1), (1, 1, 2), (1, 0, 2), (4, 0, 2), (1, 0, 3), (4, 0, 3),
     (1, 4, 3), (4, 4, 2), (4, 4, 1)]
  have hmem_reach : ∀ {y : markoffSetNonzero (ZMod 5)} (τ : Equiv.Perm (Fin 3)),
      (y.1 (τ 0), y.1 (τ 1), y.1 (τ 2)) ∈ L →
        (markoffNonzeroGraph (ZMod 5)).Reachable markoffOneNonzero y := by
    intro y τ hmem
    have hpull : ∀ {z : markoffSetNonzero (ZMod 5)} {a b c : ZMod 5},
        (markoffNonzeroGraph (ZMod 5)).Reachable markoffOneNonzero z →
          z.1 = ![a, b, c] → (y.1 (τ 0), y.1 (τ 1), y.1 (τ 2)) = (a, b, c) →
          (markoffNonzeroGraph (ZMod 5)).Reachable markoffOneNonzero y := by
      intro z a b c hz hza hyz
      simp only [Prod.mk.injEq] at hyz
      obtain ⟨h0, h1, h2⟩ := hyz
      refine reachable_markoffOneNonzero_of_eq_comp_perm hz τ.symm ?_
      ext i
      have hτ : y.1 i = y.1 (τ (τ.symm i)) := by rw [τ.apply_symm_apply]
      rw [hτ, hza]
      change y.1 (τ (τ.symm i)) = ![a, b, c] (τ.symm i)
      generalize τ.symm i = k
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h
    · exact hpull hr₀ hu₀ h
    · exact hpull hr₁ hu₁ h
    · exact hpull hr₂ hu₂ h
    · exact hpull hr₃ hu₃ h
    · exact hpull hr₄ hu₄ h
    · exact hpull hr₅ hu₅ h
    · exact hpull hr₆ hu₆ h
    · exact hpull hr₇ hu₇ h
    · exact hpull hr₈ hu₈ h
  have hcover : ∀ a b c : ZMod 5,
      a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c → ¬(a = 0 ∧ b = 0 ∧ c = 0) →
        (a, b, c) ∈ L ∨ (b, a, c) ∈ L ∨ (c, b, a) ∈ L ∨
          (a, c, b) ∈ L ∨ (b, c, a) ∈ L ∨ (c, a, b) ∈ L := by
    decide
  refine ⟨markoffOneNonzero, fun y ↦ ?_⟩
  obtain ⟨hset, hne⟩ := mem_markoffSetNonzero.mp y.2
  rw [mem_markoffSet] at hset
  have hnot0 : ¬(y.1 0 = 0 ∧ y.1 1 = 0 ∧ y.1 2 = 0) := by
    rintro ⟨h0, h1, h2⟩
    apply hne
    ext j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  have hs01 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have hs02 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
  have hs12 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  rcases hcover (y.1 0) (y.1 1) (y.1 2) hset hnot0 with h | h | h | h | h | h
  · exact hmem_reach 1 h
  · exact hmem_reach (Equiv.swap 0 1) (by simpa [hs01] using h)
  · exact hmem_reach (Equiv.swap 0 2) (by simpa [hs02] using h)
  · exact hmem_reach (Equiv.swap 1 2) (by simpa [hs12] using h)
  · exact hmem_reach (Equiv.swap 0 1 * Equiv.swap 1 2) (by simpa [hs12, hs01] using h)
  · exact hmem_reach (Equiv.swap 1 2 * Equiv.swap 0 1) (by simpa [hs12, hs01] using h)

/-- Every connected component of `markoffModGraph 5` has `40` vertices. -/
theorem ncard_supp_connectedComponent_markoffModGraph_five
    (c : (markoffModGraph 5).ConnectedComponent) : c.supp.ncard = 40 := by
  rw [ncard_supp_connectedComponent_markoffModGraph baragarConjectureAt_five c,
    ncard_markoffSetNonzero_zmod_five]

/-- At `p = 5`, the size `40` of every connected component of `markoffModGraph 5` is divisible by
`5`. -/
theorem five_dvd_ncard_supp_connectedComponent_markoffModGraph_five
    (c : (markoffModGraph 5).ConnectedComponent) : 5 ∣ c.supp.ncard := by
  rw [ncard_supp_connectedComponent_markoffModGraph_five c]
  exact ⟨8, rfl⟩

end PaperLib.NumberTheory.Diophantine
