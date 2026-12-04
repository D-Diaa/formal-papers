/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Artin.RightAngledInvolutionWord.InvolutionNormalForm
public import Mathlib.GroupTheory.Coprod.Basic

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Find
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Schreier–Kurosh Subgroup Decomposition and Rational Euler Characteristic Formula

This module establishes the subgroup structure theory of the universal right-angled Coxeter group
`W_I = UniversalCoxeterWord I` via its left-coset Schreier graph inside
`namespace PaperLib.GroupTheory.InvolutionCoxeterTree`:

1. **General Schreier–Kurosh subgroup decomposition**: for every subgroup `H ≤ W_I` (of finite or
   infinite index), constructs a breadth-first spanning tree on `CosetVert H = W_I ⧸ H` and a
   Schreier cocycle yielding an explicit free-product isomorphism
   `subgroupKuroshEquiv H : Monoid.Coprod (FreeGroup (OrientedNonTreeDart H))
   (UniversalCoxeterWord (MirrorDart H)) ≃* H`.
2. **Finite-index rational Euler characteristic formula**:
   `finiteIndexSubgroup_universalCoxeter_eulerFormula` proves that every finite-index subgroup `H`
   of `W_I` (`[Fintype I]`) satisfies `H ≃* FreeGroup (Fin r) ∗ UniversalCoxeterWord (Fin t)`
   with `d * n = t + 2 * (d - 1) + 2 * r`, `2 * r + t - 2 = d * (n - 2)`, and
   `r - 1 + t / 2 = d * (n / 2 - 1)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
for arbitrary index types `I : Type u`. Tree automorphism groups, color-preserving rigidity,
Burger–Mozes portraits, and bipartite actions live in sibling module `InvolutionTreeAut`.

## Main definitions

* `PaperLib.GroupTheory.InvolutionCoxeterTree.CosetVert`,
  `PaperLib.GroupTheory.InvolutionCoxeterTree.baseCoset`,
  `PaperLib.GroupTheory.InvolutionCoxeterTree.cosetStep`,
  `PaperLib.GroupTheory.InvolutionCoxeterTree.schreierRev`: left-coset vertices, basepoint,
  involutive generator steps, and dart reversal on the Schreier graph of `H ≤ W_I`.
* `PaperLib.GroupTheory.InvolutionCoxeterTree.cosetDist`,
  `PaperLib.GroupTheory.InvolutionCoxeterTree.parentDart`,
  `PaperLib.GroupTheory.InvolutionCoxeterTree.treeRep`,
  `PaperLib.GroupTheory.InvolutionCoxeterTree.treeDartSet`: breadth-first spanning tree, coset
  representatives, and spanning-tree dart set.
* `PaperLib.GroupTheory.InvolutionCoxeterTree.schreierGen`,
  `PaperLib.GroupTheory.InvolutionCoxeterTree.MirrorDart`,
  `PaperLib.GroupTheory.InvolutionCoxeterTree.orbitChoice`,
  `PaperLib.GroupTheory.InvolutionCoxeterTree.OrientedNonTreeDart`,
  `PaperLib.GroupTheory.InvolutionCoxeterTree.KuroshProduct`,
  `PaperLib.GroupTheory.InvolutionCoxeterTree.kuroshToSubgroup`: Schreier loop generators, mirror
  and oriented non-tree darts, Kurosh free product, and canonical homomorphism into `H`.
* `PaperLib.GroupTheory.InvolutionCoxeterTree.subgroupKuroshEquiv`: explicit free-product group
  isomorphism `FreeGroup (OrientedNonTreeDart H) ∗ UniversalCoxeterWord (MirrorDart H) ≃* H`.

## Main results

* `PaperLib.GroupTheory.InvolutionCoxeterTree.schreierGen_mem`,
  `PaperLib.GroupTheory.InvolutionCoxeterTree.schreierGen_rev`,
  `PaperLib.GroupTheory.InvolutionCoxeterTree.schreierGen_sq_of_mirror`,
  `PaperLib.GroupTheory.InvolutionCoxeterTree.schreierGen_eq_one_of_treeDart`: fundamental
  algebraic identities for Schreier generators.
* `PaperLib.GroupTheory.InvolutionCoxeterTree.subgroupKuroshEquiv_inl_of`,
  `PaperLib.GroupTheory.InvolutionCoxeterTree.subgroupKuroshEquiv_inr_of`,
  `PaperLib.GroupTheory.InvolutionCoxeterTree.subgroupKuroshEquiv_symm_schreierGen_oriented`,
  `PaperLib.GroupTheory.InvolutionCoxeterTree.subgroupKuroshEquiv_symm_schreierGen_mirror`:
  explicit generator evaluations for the Kurosh isomorphism and its inverse.
* `PaperLib.GroupTheory.InvolutionCoxeterTree.finiteIndexSubgroup_universalCoxeter_eulerFormula`:
  finite-index Kurosh decomposition `H ≃* F_r ∗ W_t` and rational Euler characteristic identities.

## References

* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory* (1977), Springer-Verlag,
  Berlin–Heidelberg–New York, Ch. I, §3 & Ch. IV, §1, ISBN 3-540-07642-5; cf. J.-P. Serre,
  *Trees* (1980), Springer-Verlag, Ch. I, §§2–3, 5.5.
* [N. Bourbaki, *Lie groups and Lie algebras. Chapters 4–6*][bourbaki1968] (2002),
  Springer-Verlag, Berlin, Ch. IV, §1, ISBN 3-540-42650-7, MR1890629.
* [A. Björner and F. Brenti, *Combinatorics of Coxeter groups*][bjorner2005] (2005),
  Graduate Texts in Mathematics 231, Springer, New York, Ch. 1, ISBN 3-540-44238-3, MR2133266.

## Tags

Coxeter group, Kurosh subgroup theorem, Schreier graph, Euler characteristic, free product
-/

public section

open GroupTheory.InvolutionCoxeterTree
open GroupTheory.InvolutionCoxeterTree.UniversalCoxeterWord

namespace PaperLib.GroupTheory.InvolutionCoxeterTree

universe u v

private lemma prod_map_of_coxeterReduce {I : Type u} [DecidableEq I] (ω : List I) :
    (ω.coxeterReduce.map of).prod = (ω.map of).prod := by
  induction ω with
  | nil => rfl
  | cons a tl ih =>
    rw [List.coxeterReduce_cons]
    cases hred : tl.coxeterReduce with
    | nil =>
      rw [hred] at ih
      simp only [List.map_cons, List.prod_cons, ← ih, List.map_nil, List.prod_nil]
    | cons b bs =>
      rw [hred] at ih
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, List.map_cons, List.prod_cons]
        rw [← ih, List.map_cons, List.prod_cons, ← mul_assoc, of_mul_self, one_mul]
      · simp only [hab, ↓reduceIte, List.map_cons, List.prod_cons, ← ih]

private noncomputable def wordCongr {A : Type u} {B : Type v} (e : A ≃ B) :
    UniversalCoxeterWord A ≃* UniversalCoxeterWord B :=
  let fwd := UniversalCoxeterWord.lift (fun a ↦ of (e a)) (fun a ↦ of_mul_self (e a))
  let bwd := UniversalCoxeterWord.lift (fun b ↦ of (e.symm b)) (fun b ↦ of_mul_self (e.symm b))
  MonoidHom.toMulEquiv fwd bwd
    (UniversalCoxeterWord.hom_ext fun a ↦ by simp [fwd, bwd])
    (UniversalCoxeterWord.hom_ext fun b ↦ by simp [fwd, bwd])

/-! ### 1. Direct Schreier–Kurosh Decomposition and Rational Euler Characteristic Formula -/

section SchreierKurosh

variable {I : Type u} (H : Subgroup (UniversalCoxeterWord I))

/-- Left-coset vertex set `V = W_I ⧸ H` of the Schreier graph of `H ≤ W_I`. -/
abbrev CosetVert (H : Subgroup (UniversalCoxeterWord I)) := UniversalCoxeterWord I ⧸ H

/-- Base coset `1 · H` of the Schreier graph. -/
noncomputable def baseCoset (H : Subgroup (UniversalCoxeterWord I)) : CosetVert H :=
  (1 : UniversalCoxeterWord I)

/-- Definitional equation for `baseCoset H`. -/
theorem baseCoset_def (H : Subgroup (UniversalCoxeterWord I)) :
    baseCoset H = (1 : UniversalCoxeterWord I) := by rfl

/-- Generator step `i` acting on the left on cosets: `cosetStep H i (x H) = (of i * x) H`. -/
noncomputable def cosetStep (H : Subgroup (UniversalCoxeterWord I)) (i : I) (v : CosetVert H) :
    CosetVert H := of i • v

/-- Definitional equation for `cosetStep H i v`. -/
theorem cosetStep_def (H : Subgroup (UniversalCoxeterWord I)) (i : I) (v : CosetVert H) :
    cosetStep H i v = of i • v := by rfl

/-- Each generator step `cosetStep H i` is an involution on `CosetVert H`. -/
@[simp]
theorem cosetStep_involutive (i : I) (v : CosetVert H) :
    cosetStep H i (cosetStep H i v) = v := by
  simp only [cosetStep, ← mul_smul, of_mul_self, one_smul]

/-- Dart reversal `(u, i) ↦ (of i • u, i)` on the Schreier graph of `H`. -/
noncomputable def schreierRev (H : Subgroup (UniversalCoxeterWord I))
    (d : CosetVert H × I) : CosetVert H × I := (cosetStep H d.2 d.1, d.2)

/-- Definitional equation for `schreierRev H d`. -/
theorem schreierRev_def (H : Subgroup (UniversalCoxeterWord I)) (d : CosetVert H × I) :
    schreierRev H d = (cosetStep H d.2 d.1, d.2) := by rfl

/-- First coordinate of `schreierRev H d` is `cosetStep H d.2 d.1`. -/
@[simp]
theorem schreierRev_fst (d : CosetVert H × I) :
    (schreierRev H d).1 = cosetStep H d.2 d.1 := by rfl

/-- Second coordinate of `schreierRev H d` is `d.2`. -/
@[simp]
theorem schreierRev_snd (d : CosetVert H × I) : (schreierRev H d).2 = d.2 := by rfl

/-- Dart reversal `schreierRev H` is an involution on `CosetVert H × I`. -/
@[simp]
theorem schreierRev_involutive (d : CosetVert H × I) :
    schreierRev H (schreierRev H d) = d :=
  Prod.ext (cosetStep_involutive H d.2 d.1) rfl

private lemma exists_word_smul_base (v : CosetVert H) :
    ∃ n : ℕ, ∃ ω : List I, ω.length = n ∧ (ω.map of).prod • baseCoset H = v :=
  QuotientGroup.induction_on v fun x ↦ ⟨x.toList.length, x.toList, rfl, by
    rw [prod_map_of_toList]
    change ((x * 1 : UniversalCoxeterWord I) : CosetVert H) = x
    rw [mul_one]⟩

/-- Breadth-first distance from `baseCoset H` to a coset `v` in the Schreier graph. -/
noncomputable def cosetDist (H : Subgroup (UniversalCoxeterWord I)) (v : CosetVert H) : ℕ := by
  classical exact Nat.find (exists_word_smul_base H v)

/-- The base coset `baseCoset H` has BFS distance `0`. -/
@[simp]
theorem cosetDist_base : cosetDist H (baseCoset H) = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero (Nat.find_min' (exists_word_smul_base H (baseCoset H))
    ⟨[], rfl, by simp⟩)

private lemma eq_base_of_cosetDist_zero {v : CosetVert H} (hv : cosetDist H v = 0) :
    v = baseCoset H := by
  classical
  obtain ⟨ω, hlen, hsmul⟩ := Nat.find_spec (exists_word_smul_base H v)
  have hlen0 : ω.length = 0 := hlen.trans (by simpa [cosetDist] using hv)
  have hnil : ω = [] := List.length_eq_zero_iff.mp hlen0
  subst hnil; simpa using hsmul.symm

/-- A coset has BFS distance `0` if and only if it equals `baseCoset H`. -/
@[simp]
theorem cosetDist_eq_zero_iff {v : CosetVert H} : cosetDist H v = 0 ↔ v = baseCoset H :=
  ⟨eq_base_of_cosetDist_zero H, fun h ↦ h ▸ cosetDist_base H⟩

/-- Taking one generator step increases `cosetDist` by at most `1`. -/
theorem cosetDist_step_le (i : I) (v : CosetVert H) :
    cosetDist H (cosetStep H i v) ≤ cosetDist H v + 1 := by
  classical
  obtain ⟨ω, hlen, hsmul⟩ := Nat.find_spec (exists_word_smul_base H v)
  have hlen' : ω.length = cosetDist H v := by simpa [cosetDist] using hlen
  refine Nat.find_min' (exists_word_smul_base H (cosetStep H i v)) ⟨i :: ω, by simp [hlen'], ?_⟩
  simp only [List.map_cons, List.prod_cons, mul_smul, hsmul]; rfl

private lemma exists_parentDart {v : CosetVert H} (hv : v ≠ baseCoset H) :
    ∃ d : CosetVert H × I, cosetStep H d.2 d.1 = v ∧ cosetDist H d.1 + 1 = cosetDist H v := by
  classical
  obtain ⟨ω, hlen, hsmul⟩ := Nat.find_spec (exists_word_smul_base H v)
  have hlen' : ω.length = cosetDist H v := by simpa [cosetDist] using hlen
  cases ω with
  | nil => exact absurd (by simpa using hsmul.symm) hv
  | cons a tl =>
    let u := (tl.map of).prod • baseCoset H
    have hstep : cosetStep H a u = v := by
      simpa only [cosetStep, u, List.map_cons, List.prod_cons, mul_smul] using hsmul
    have hle1 : cosetDist H u ≤ tl.length :=
      Nat.find_min' (exists_word_smul_base H u) ⟨tl, rfl, rfl⟩
    have hle2 : cosetDist H v ≤ cosetDist H u + 1 := hstep ▸ cosetDist_step_le H a u
    have htl : tl.length + 1 = cosetDist H v := by simpa using hlen'
    exact ⟨(u, a), hstep, by dsimp only; omega⟩

/-- Chosen BFS parent dart `(u, i)` into each non-base coset `v ≠ baseCoset H`, with
`cosetStep H i u = v` and `cosetDist H u + 1 = cosetDist H v`. -/
noncomputable def parentDart (H : Subgroup (UniversalCoxeterWord I)) {v : CosetVert H}
    (hv : v ≠ baseCoset H) : CosetVert H × I :=
  (exists_parentDart H hv).choose

/-- The chosen BFS parent dart of `v ≠ baseCoset H` steps into `v`. -/
theorem parentDart_step {v : CosetVert H} (hv : v ≠ baseCoset H) :
    cosetStep H (parentDart H hv).2 (parentDart H hv).1 = v :=
  (exists_parentDart H hv).choose_spec.1

/-- The chosen BFS parent dart of `v ≠ baseCoset H` strictly decreases `cosetDist` by `1`. -/
theorem parentDart_dist {v : CosetVert H} (hv : v ≠ baseCoset H) :
    cosetDist H (parentDart H hv).1 + 1 = cosetDist H v :=
  (exists_parentDart H hv).choose_spec.2

private noncomputable def treeRepAux (H : Subgroup (UniversalCoxeterWord I)) :
    ℕ → CosetVert H → UniversalCoxeterWord I
  | 0, _ => 1
  | n + 1, v => by
    classical
    exact if hv : v = baseCoset H then 1
      else of (parentDart H hv).2 * treeRepAux H n (parentDart H hv).1

/-- Spanning-tree coset representative `treeRep H v` of `v : CosetVert H`. -/
noncomputable def treeRep (H : Subgroup (UniversalCoxeterWord I)) (v : CosetVert H) :
    UniversalCoxeterWord I := treeRepAux H (cosetDist H v) v

/-- The spanning-tree representative of `baseCoset H` is `1`. -/
@[simp]
theorem treeRep_base : treeRep H (baseCoset H) = 1 := by
  simp [treeRep, cosetDist_base, treeRepAux]

/-- Recursion formula expressing `treeRep H v` via `parentDart H hv`. -/
theorem treeRep_parent {v : CosetVert H} (hv : v ≠ baseCoset H) :
    treeRep H v = of (parentDart H hv).2 * treeRep H (parentDart H hv).1 := by
  have hpdist := parentDart_dist H hv
  rw [treeRep, show cosetDist H v = (cosetDist H v - 1) + 1 by omega]
  simp only [treeRepAux, hv, ↓reduceDIte]
  rw [show cosetDist H v - 1 = cosetDist H (parentDart H hv).1 by omega]; rfl

/-- Left action of `treeRep H v` sends `baseCoset H` to `v`. -/
@[simp]
theorem treeRep_smul_base (v : CosetVert H) : treeRep H v • baseCoset H = v := by
  suffices ∀ n : ℕ, ∀ v : CosetVert H, cosetDist H v = n → treeRep H v • baseCoset H = v from
    this (cosetDist H v) v rfl
  intro n; induction n with
  | zero => intro v hv; rw [eq_base_of_cosetDist_zero H hv, treeRep_base, one_smul]
  | succ n ih =>
    intro v hv
    have hv_ne : v ≠ baseCoset H := fun h ↦ by
      rw [h, cosetDist_base] at hv; exact Nat.zero_ne_add_one n hv
    rw [treeRep_parent H hv_ne, mul_smul, ih _ (by have := parentDart_dist H hv_ne; omega)]
    exact parentDart_step H hv_ne

/-- Schreier loop element `γ(u, i) = (treeRep (of i • u))⁻¹ * of i * treeRep u ∈ H`. -/
noncomputable def schreierGen (H : Subgroup (UniversalCoxeterWord I))
    (d : CosetVert H × I) : UniversalCoxeterWord I :=
  (treeRep H (cosetStep H d.2 d.1))⁻¹ * of d.2 * treeRep H d.1

/-- Definitional equation for `schreierGen H d`. -/
theorem schreierGen_def (H : Subgroup (UniversalCoxeterWord I)) (d : CosetVert H × I) :
    schreierGen H d = (treeRep H (cosetStep H d.2 d.1))⁻¹ * of d.2 * treeRep H d.1 := by rfl

/-- Every Schreier loop element `schreierGen H d` belongs to `H`. -/
theorem schreierGen_mem (d : CosetVert H × I) : schreierGen H d ∈ H := by
  have h1 : ((treeRep H (cosetStep H d.2 d.1) : UniversalCoxeterWord I) : CosetVert H) =
      ((of d.2 * treeRep H d.1 : UniversalCoxeterWord I) : CosetVert H) := by
    have ha : ((treeRep H (cosetStep H d.2 d.1) : UniversalCoxeterWord I) : CosetVert H) =
        cosetStep H d.2 d.1 := by
      have := treeRep_smul_base H (cosetStep H d.2 d.1)
      change ((treeRep H (cosetStep H d.2 d.1) * 1 : UniversalCoxeterWord I) : CosetVert H) = _
        at this
      rwa [mul_one] at this
    have hb : ((of d.2 * treeRep H d.1 : UniversalCoxeterWord I) : CosetVert H) =
        cosetStep H d.2 d.1 := by
      have hsm := treeRep_smul_base H d.1
      have hstep : of d.2 • (treeRep H d.1 • baseCoset H) = cosetStep H d.2 d.1 := by
        rw [hsm]; rfl
      rw [← mul_smul] at hstep
      change ((of d.2 * treeRep H d.1 * 1 : UniversalCoxeterWord I) : CosetVert H) = _ at hstep
      rwa [mul_one] at hstep
    exact ha.trans hb.symm
  rw [QuotientGroup.eq] at h1
  simpa [schreierGen, mul_assoc] using h1

/-- Reversing a dart inverts its Schreier loop element `schreierGen H d`. -/
theorem schreierGen_rev (d : CosetVert H × I) :
    schreierGen H (schreierRev H d) = (schreierGen H d)⁻¹ := by
  simp only [schreierGen, schreierRev, cosetStep_involutive, mul_inv_rev, inv_inv, inv_of,
    mul_assoc]

/-- Every mirror dart yields an involution Schreier generator `γ(d) ^ 2 = 1`. -/
theorem schreierGen_sq_of_mirror {d : CosetVert H × I} (hm : cosetStep H d.2 d.1 = d.1) :
    schreierGen H d ^ 2 = 1 := by
  simp only [schreierGen, hm, sq, mul_assoc]
  rw [← mul_assoc (treeRep H d.1), mul_inv_cancel, one_mul, ← mul_assoc (of d.2), of_mul_self,
    one_mul, inv_mul_cancel]

/-- Set of tree darts `{parentDart v, rev (parentDart v) | v ≠ baseCoset H}`. -/
def treeDartSet (H : Subgroup (UniversalCoxeterWord I)) : Set (CosetVert H × I) :=
  {d | ∃ (v : CosetVert H) (hv : v ≠ baseCoset H),
    d = parentDart H hv ∨ d = schreierRev H (parentDart H hv)}

/-- Membership characterization for the spanning-tree dart set `treeDartSet H`. -/
theorem mem_treeDartSet_iff (H : Subgroup (UniversalCoxeterWord I))
    (d : CosetVert H × I) :
    d ∈ treeDartSet H ↔ ∃ (v : CosetVert H) (hv : v ≠ baseCoset H),
      d = parentDart H hv ∨ d = schreierRev H (parentDart H hv) := Iff.rfl

private lemma treeDartSet_rev {d : CosetVert H × I} (hd : d ∈ treeDartSet H) :
    schreierRev H d ∈ treeDartSet H := by
  rcases hd with ⟨v, hv, rfl | rfl⟩
  · exact ⟨v, hv, Or.inr rfl⟩
  · exact ⟨v, hv, Or.inl (schreierRev_involutive H _)⟩

/-- Reversing a dart preserves membership in `treeDartSet H`. -/
@[simp]
theorem schreierRev_mem_treeDartSet_iff (d : CosetVert H × I) :
    schreierRev H d ∈ treeDartSet H ↔ d ∈ treeDartSet H :=
  ⟨fun h ↦ by have := treeDartSet_rev H h; rwa [schreierRev_involutive] at this,
    treeDartSet_rev H⟩

/-- Every spanning-tree dart has trivial Schreier loop element `1`. -/
theorem schreierGen_eq_one_of_treeDart {d : CosetVert H × I} (hd : d ∈ treeDartSet H) :
    schreierGen H d = 1 := by
  rcases hd with ⟨v, hv, rfl | rfl⟩
  · simp only [schreierGen, parentDart_step H hv, treeRep_parent H hv]; group
  · rw [schreierGen_rev]
    have h1 : schreierGen H (parentDart H hv) = 1 := by
      simp only [schreierGen, parentDart_step H hv, treeRep_parent H hv]; group
    rw [h1, inv_one]

/-- Mirror (loop) dart `(vertex, gen)` fixed by `cosetStep H gen` in the Schreier graph of `H`. -/
@[ext]
structure MirrorDart {I : Type u} (H : Subgroup (UniversalCoxeterWord I)) where
  /-- Left-coset vertex of the mirror dart. -/
  vertex : CosetVert H
  /-- Generator index labeling the mirror loop. -/
  gen : I
  /-- Mirror condition: stepping by `gen` fixes `vertex`. -/
  step_eq : cosetStep H gen vertex = vertex

/-- Underlying dart pair `(m.vertex, m.gen)` of a `MirrorDart H`. -/
@[expose]
def MirrorDart.toDart {I : Type u} {H : Subgroup (UniversalCoxeterWord I)}
    (m : MirrorDart H) : CosetVert H × I :=
  (m.vertex, m.gen)

/-- Constructor evaluation for `MirrorDart.toDart`. -/
@[simp]
theorem MirrorDart.toDart_mk {I : Type u} {H : Subgroup (UniversalCoxeterWord I)}
    (v : CosetVert H) (i : I) (h : cosetStep H i v = v) :
    (MirrorDart.mk v i h).toDart = (v, i) := rfl

/-- `MirrorDart.toDart` is injective. -/
theorem MirrorDart.toDart_injective {I : Type u} {H : Subgroup (UniversalCoxeterWord I)} :
    Function.Injective (MirrorDart.toDart (H := H)) :=
  fun _ _ h ↦ MirrorDart.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Every `MirrorDart H` is fixed by `schreierRev H`. -/
@[simp]
theorem MirrorDart.schreierRev_toDart {I : Type u} {H : Subgroup (UniversalCoxeterWord I)}
    (m : MirrorDart H) : schreierRev H m.toDart = m.toDart :=
  Prod.ext m.step_eq rfl

/-- Canonical `Finite` instance for `MirrorDart H` when `I` is finite and `H` has finite index. -/
instance MirrorDart.instFinite {I : Type u} (H : Subgroup (UniversalCoxeterWord I))
    [Finite I] [H.FiniteIndex] : Finite (MirrorDart H) :=
  Finite.of_injective MirrorDart.toDart MirrorDart.toDart_injective

private lemma not_mem_treeDartSet_of_mirror {d : CosetVert H × I}
    (hm : cosetStep H d.2 d.1 = d.1) : d ∉ treeDartSet H := by
  rintro ⟨v, hv, rfl | rfl⟩
  · have h1 := parentDart_step H hv; have h2 := parentDart_dist H hv
    rw [hm] at h1; rw [h1] at h2; omega
  · have h1 := parentDart_step H hv; have h2 := parentDart_dist H hv
    simp only [schreierRev, cosetStep_involutive] at hm
    rw [h1] at hm; rw [hm] at h2; omega

/-- Canonical representative of the unordered dart pair `{d, schreierRev H d}`. -/
noncomputable def orbitChoice (H : Subgroup (UniversalCoxeterWord I))
    (d : CosetVert H × I) : CosetVert H × I :=
  (show ({d, schreierRev H d} : Set (CosetVert H × I)).Nonempty from ⟨d, Or.inl rfl⟩).choose

/-- `orbitChoice H d` equals either `d` or `schreierRev H d`. -/
theorem orbitChoice_mem (d : CosetVert H × I) :
    orbitChoice H d = d ∨ orbitChoice H d = schreierRev H d :=
  (show ({d, schreierRev H d} : Set (CosetVert H × I)).Nonempty from ⟨d, Or.inl rfl⟩).choose_spec

/-- `orbitChoice H` is invariant under dart reversal `schreierRev H`. -/
@[simp]
theorem orbitChoice_rev (d : CosetVert H × I) :
    orbitChoice H (schreierRev H d) = orbitChoice H d := by
  have hset : ({schreierRev H d, schreierRev H (schreierRev H d)} : Set (CosetVert H × I)) =
      {d, schreierRev H d} := by
    rw [schreierRev_involutive, Set.pair_comm]
  simp only [orbitChoice, hset]

/-- Oriented non-tree, non-mirror dart `(vertex, gen)`, canonically selecting one representative
per `{d, schreierRev H d}` orbit via `orbitChoice`. -/
@[ext]
structure OrientedNonTreeDart {I : Type u} (H : Subgroup (UniversalCoxeterWord I)) where
  /-- Left-coset vertex of the oriented dart. -/
  vertex : CosetVert H
  /-- Generator index labeling the oriented dart. -/
  gen : I
  /-- The dart does not belong to the chosen BFS spanning tree. -/
  not_mem_tree : (vertex, gen) ∉ treeDartSet H
  /-- The dart is not a mirror (loop) dart. -/
  step_ne : cosetStep H gen vertex ≠ vertex
  /-- Canonical orientation: `(vertex, gen)` equals its chosen orbit representative. -/
  eq_orbitChoice : (vertex, gen) = orbitChoice H (vertex, gen)

/-- Underlying dart pair `(e.vertex, e.gen)` of an `OrientedNonTreeDart H`. -/
@[expose]
def OrientedNonTreeDart.toDart {I : Type u} {H : Subgroup (UniversalCoxeterWord I)}
    (e : OrientedNonTreeDart H) : CosetVert H × I :=
  (e.vertex, e.gen)

/-- Constructor evaluation for `OrientedNonTreeDart.toDart`. -/
@[simp]
theorem OrientedNonTreeDart.toDart_mk {I : Type u} {H : Subgroup (UniversalCoxeterWord I)}
    (v : CosetVert H) (i : I) (ht : (v, i) ∉ treeDartSet H) (hm : cosetStep H i v ≠ v)
    (hor : (v, i) = orbitChoice H (v, i)) :
    (OrientedNonTreeDart.mk v i ht hm hor).toDart = (v, i) := rfl

/-- `OrientedNonTreeDart.toDart` is injective. -/
theorem OrientedNonTreeDart.toDart_injective {I : Type u}
    {H : Subgroup (UniversalCoxeterWord I)} :
    Function.Injective (OrientedNonTreeDart.toDart (H := H)) :=
  fun _ _ h ↦ OrientedNonTreeDart.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Canonical `Finite` instance for `OrientedNonTreeDart H` when `I` is finite and `H` has
finite index. -/
instance OrientedNonTreeDart.instFinite {I : Type u} (H : Subgroup (UniversalCoxeterWord I))
    [Finite I] [H.FiniteIndex] : Finite (OrientedNonTreeDart H) :=
  Finite.of_injective OrientedNonTreeDart.toDart OrientedNonTreeDart.toDart_injective

/-- Kurosh free-product target group `FreeGroup O ∗ UniversalCoxeterWord M` for `H ≤ W_I`. -/
abbrev KuroshProduct (H : Subgroup (UniversalCoxeterWord I)) :=
  Monoid.Coprod (FreeGroup (OrientedNonTreeDart H)) (UniversalCoxeterWord (MirrorDart H))

private lemma rev_mem_oriented_of_not {d : CosetVert H × I}
    (ht : d ∉ treeDartSet H) (hm : cosetStep H d.2 d.1 ≠ d.1) (hor : d ≠ orbitChoice H d) :
    schreierRev H d ∉ treeDartSet H ∧
      cosetStep H (schreierRev H d).2 (schreierRev H d).1 ≠ (schreierRev H d).1 ∧
      schreierRev H d = orbitChoice H (schreierRev H d) := by
  refine ⟨fun h ↦ ht ((schreierRev_mem_treeDartSet_iff H d).mp h), ?_, ?_⟩
  · simp only [schreierRev, cosetStep_involutive]; exact Ne.symm hm
  · rw [orbitChoice_rev]
    rcases orbitChoice_mem H d with h1 | h2
    · exact absurd h1.symm hor
    · exact h2.symm

private noncomputable def orientedDartOfRev {d : CosetVert H × I}
    (ht : d ∉ treeDartSet H) (hm : cosetStep H d.2 d.1 ≠ d.1) (hor : d ≠ orbitChoice H d) :
    OrientedNonTreeDart H :=
  have hrev := rev_mem_oriented_of_not H ht hm hor
  ⟨(schreierRev H d).1, (schreierRev H d).2, hrev.1, hrev.2.1, hrev.2.2⟩

/-- Schreier cocycle sending each dart `d : CosetVert H × I` into `KuroshProduct H`. -/
private noncomputable def schreierCocycle (H : Subgroup (UniversalCoxeterWord I))
    (d : CosetVert H × I) : KuroshProduct H := by
  classical
  exact if ht : d ∈ treeDartSet H then 1
    else if hm : cosetStep H d.2 d.1 = d.1 then
      Monoid.Coprod.inr (UniversalCoxeterWord.of ⟨d.1, d.2, hm⟩)
    else if hor : d = orbitChoice H d then
      Monoid.Coprod.inl (FreeGroup.of ⟨d.1, d.2, ht, hm, hor⟩)
    else
      (Monoid.Coprod.inl (FreeGroup.of (orientedDartOfRev H ht hm hor)))⁻¹

private lemma schreierCocycle_tree {d : CosetVert H × I} (hd : d ∈ treeDartSet H) :
    schreierCocycle H d = 1 := by
  classical
  simp only [schreierCocycle, hd, ↓reduceDIte]

private lemma schreierCocycle_mirror (m : MirrorDart H) :
    schreierCocycle H m.toDart = Monoid.Coprod.inr (UniversalCoxeterWord.of m) := by
  classical
  have hnt : (m.vertex, m.gen) ∉ treeDartSet H :=
    not_mem_treeDartSet_of_mirror H (d := (m.vertex, m.gen)) m.step_eq
  change schreierCocycle H (m.vertex, m.gen) = _
  rw [schreierCocycle, dite_eq_right hnt, dite_eq_left m.step_eq]

private lemma schreierCocycle_oriented (e : OrientedNonTreeDart H) :
    schreierCocycle H e.toDart = Monoid.Coprod.inl (FreeGroup.of e) := by
  classical
  change schreierCocycle H (e.vertex, e.gen) = _
  rw [schreierCocycle, dite_eq_right e.not_mem_tree, dite_eq_right e.step_ne,
    dite_eq_left e.eq_orbitChoice]

private lemma schreierCocycle_rev_mul (d : CosetVert H × I) :
    schreierCocycle H (schreierRev H d) * schreierCocycle H d = 1 := by
  classical
  by_cases ht : d ∈ treeDartSet H
  · rw [schreierCocycle_tree H ht, schreierCocycle_tree H (treeDartSet_rev H ht), one_mul]
  · by_cases hm : cosetStep H d.2 d.1 = d.1
    · have hrev : schreierRev H d = d := Prod.ext hm rfl
      have hmir : schreierCocycle H d =
          Monoid.Coprod.inr (UniversalCoxeterWord.of (⟨d.1, d.2, hm⟩ : MirrorDart H)) :=
        schreierCocycle_mirror H ⟨d.1, d.2, hm⟩
      rw [hrev, hmir, ← map_mul, of_mul_self, map_one]
    · by_cases hor : d = orbitChoice H d
      · have hrev_nt : schreierRev H d ∉ treeDartSet H := fun h ↦
          ht ((schreierRev_mem_treeDartSet_iff H d).mp h)
        have hrev_nm :
            cosetStep H (schreierRev H d).2 (schreierRev H d).1 ≠ (schreierRev H d).1 := by
          simp only [schreierRev, cosetStep_involutive]; exact Ne.symm hm
        have hnot_rev : schreierRev H d ≠ orbitChoice H (schreierRev H d) := by
          rw [orbitChoice_rev, ← hor]; intro heq; exact hm (congrArg Prod.fst heq)
        let e : OrientedNonTreeDart H := ⟨d.1, d.2, ht, hm, hor⟩
        have h1 : schreierCocycle H d = Monoid.Coprod.inl (FreeGroup.of e) :=
          schreierCocycle_oriented H e
        have h2 : schreierCocycle H (schreierRev H d) =
            (Monoid.Coprod.inl (FreeGroup.of e))⁻¹ := by
          simp only [schreierCocycle, hrev_nt, ↓reduceDIte, hrev_nm, hnot_rev]
          congr 3
          apply OrientedNonTreeDart.toDart_injective
          exact schreierRev_involutive H d
        rw [h2, h1, inv_mul_cancel]
      · have hrev := rev_mem_oriented_of_not H ht hm hor
        let e : OrientedNonTreeDart H :=
          ⟨(schreierRev H d).1, (schreierRev H d).2, hrev.1, hrev.2.1, hrev.2.2⟩
        have h1 : schreierCocycle H (schreierRev H d) = Monoid.Coprod.inl (FreeGroup.of e) :=
          schreierCocycle_oriented H e
        have h2 : schreierCocycle H d = (Monoid.Coprod.inl (FreeGroup.of e))⁻¹ := by
          simp only [schreierCocycle, ht, ↓reduceDIte, hm, hor, orientedDartOfRev, e]
        rw [h1, h2, mul_inv_cancel]

/-- Forward Kurosh homomorphism `Φ : FreeGroup O ∗ W_M →* H`. -/
noncomputable def kuroshToSubgroup (H : Subgroup (UniversalCoxeterWord I)) :
    KuroshProduct H →* H :=
  Monoid.Coprod.lift
    (FreeGroup.lift fun e ↦ ⟨schreierGen H e.toDart, schreierGen_mem H e.toDart⟩)
    (UniversalCoxeterWord.lift (fun m ↦ ⟨schreierGen H m.toDart, schreierGen_mem H m.toDart⟩)
      (fun m ↦ Subtype.ext (by simpa [sq] using schreierGen_sq_of_mirror H m.step_eq)))

/-- Evaluation of `kuroshToSubgroup H` on a free generator `inl (FreeGroup.of e)`. -/
@[simp, grind =] theorem kuroshToSubgroup_inl_of (H : Subgroup (UniversalCoxeterWord I))
    (e : OrientedNonTreeDart H) :
    (kuroshToSubgroup H (Monoid.Coprod.inl (FreeGroup.of e)) : UniversalCoxeterWord I) =
      schreierGen H e.toDart := by
  simp [kuroshToSubgroup]

/-- Evaluation of `kuroshToSubgroup H` on an involution generator `inr (of m)`. -/
@[simp, grind =] theorem kuroshToSubgroup_inr_of (H : Subgroup (UniversalCoxeterWord I))
    (m : MirrorDart H) :
    (kuroshToSubgroup H (Monoid.Coprod.inr (UniversalCoxeterWord.of m)) :
      UniversalCoxeterWord I) = schreierGen H m.toDart := by
  simp [kuroshToSubgroup]

private lemma kuroshToSubgroup_cocycle (d : CosetVert H × I) :
    (kuroshToSubgroup H (schreierCocycle H d) : UniversalCoxeterWord I) = schreierGen H d := by
  classical
  by_cases ht : d ∈ treeDartSet H
  · rw [schreierCocycle_tree H ht, map_one, OneMemClass.coe_one,
      schreierGen_eq_one_of_treeDart H ht]
  · by_cases hm : cosetStep H d.2 d.1 = d.1
    · have hmir := schreierCocycle_mirror H ⟨d.1, d.2, hm⟩
      change schreierCocycle H d = _ at hmir
      rw [hmir, kuroshToSubgroup_inr_of]; rfl
    · by_cases hor : d = orbitChoice H d
      · have hori := schreierCocycle_oriented H ⟨d.1, d.2, ht, hm, hor⟩
        change schreierCocycle H d = _ at hori
        rw [hori, kuroshToSubgroup_inl_of]; rfl
      · have hcoc : schreierCocycle H d =
            (Monoid.Coprod.inl (FreeGroup.of (orientedDartOfRev H ht hm hor)))⁻¹ := by
          simp only [schreierCocycle, ht, ↓reduceDIte, hm, hor]
        rw [hcoc, map_inv, Subgroup.coe_inv, kuroshToSubgroup_inl_of]
        change (schreierGen H (schreierRev H d))⁻¹ = _
        rw [schreierGen_rev, inv_inv]

/-- List-level evaluation of the Schreier cocycle along a word `ω` acting from coset `v`. -/
private noncomputable def evalCocycleList (H : Subgroup (UniversalCoxeterWord I))
    (v : CosetVert H) : List I → KuroshProduct H
  | [] => 1
  | i :: tl => schreierCocycle H ((tl.map of).prod • v, i) * evalCocycleList H v tl

private lemma evalCocycleList_append (v : CosetVert H) (ω₁ ω₂ : List I) :
    evalCocycleList H v (ω₁ ++ ω₂) =
      evalCocycleList H ((ω₂.map of).prod • v) ω₁ * evalCocycleList H v ω₂ := by
  induction ω₁ with
  | nil => simp [evalCocycleList]
  | cons a tl ih =>
    simp only [List.cons_append, evalCocycleList, List.map_append, List.prod_append, mul_smul,
      ih, mul_assoc]

private lemma evalCocycleList_coxeterReduce [DecidableEq I] (v : CosetVert H) (ω : List I) :
    evalCocycleList H v ω.coxeterReduce = evalCocycleList H v ω := by
  induction ω with
  | nil => rfl
  | cons a tl ih =>
    rw [List.coxeterReduce_cons]
    have hprod_red : (tl.coxeterReduce.map of).prod = (tl.map of).prod :=
      prod_map_of_coxeterReduce tl
    cases hred : tl.coxeterReduce with
    | nil =>
      rw [hred] at ih hprod_red
      simp only [evalCocycleList, hprod_red, ← ih]
    | cons b bs =>
      rw [hred] at ih hprod_red
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]
        have h1 : evalCocycleList H v (a :: tl) =
            schreierCocycle H (((a :: bs).map of).prod • v, a) *
              (schreierCocycle H ((bs.map of).prod • v, a) * evalCocycleList H v bs) := by
          simp only [evalCocycleList, ← hprod_red, ← ih]
        rw [h1, ← mul_assoc]
        have hstep : ((a :: bs).map of).prod • v = cosetStep H a ((bs.map of).prod • v) := by
          simp only [List.map_cons, List.prod_cons, mul_smul]; rfl
        rw [hstep,
          show (cosetStep H a ((bs.map of).prod • v), a) = schreierRev H ((bs.map of).prod • v, a)
            from rfl,
          schreierCocycle_rev_mul, one_mul]
      · simp only [hab, ↓reduceIte, evalCocycleList, ← hprod_red, ← ih]

private noncomputable def evalCocycleWord (H : Subgroup (UniversalCoxeterWord I))
    (v : CosetVert H) (w : UniversalCoxeterWord I) : KuroshProduct H :=
  evalCocycleList H v w.toList

private lemma evalCocycleWord_mul (v : CosetVert H) (w₁ w₂ : UniversalCoxeterWord I) :
    evalCocycleWord H v (w₁ * w₂) =
      evalCocycleWord H (w₂ • v) w₁ * evalCocycleWord H v w₂ := by
  classical
  simp only [evalCocycleWord, toList_mul, evalCocycleList_coxeterReduce, evalCocycleList_append,
    prod_map_of_toList]

private lemma evalCocycleWord_one (v : CosetVert H) : evalCocycleWord H v 1 = 1 := by
  simp [evalCocycleWord, evalCocycleList]

private lemma evalCocycleWord_of (v : CosetVert H) (i : I) :
    evalCocycleWord H v (of i) = schreierCocycle H (v, i) := by
  simp [evalCocycleWord, evalCocycleList]

private lemma evalCocycleWord_treeRep (v : CosetVert H) :
    evalCocycleWord H (baseCoset H) (treeRep H v) = 1 := by
  suffices ∀ n : ℕ, ∀ v : CosetVert H, cosetDist H v = n →
      evalCocycleWord H (baseCoset H) (treeRep H v) = 1 from this (cosetDist H v) v rfl
  intro n; induction n with
  | zero => intro v hv; rw [eq_base_of_cosetDist_zero H hv, treeRep_base, evalCocycleWord_one]
  | succ n ih =>
    intro v hv
    have hv_ne : v ≠ baseCoset H := fun h ↦ by
      rw [h, cosetDist_base] at hv; exact Nat.zero_ne_add_one n hv
    rw [treeRep_parent H hv_ne, evalCocycleWord_mul,
      ih _ (by have := parentDart_dist H hv_ne; omega), mul_one,
      treeRep_smul_base, evalCocycleWord_of,
      schreierCocycle_tree H ⟨v, hv_ne, Or.inl rfl⟩]

private lemma evalCocycleWord_treeRep_inv (v : CosetVert H) :
    evalCocycleWord H v (treeRep H v)⁻¹ = 1 := by
  have h := evalCocycleWord_mul H (baseCoset H) (treeRep H v)⁻¹ (treeRep H v)
  rw [inv_mul_cancel, evalCocycleWord_one, treeRep_smul_base, evalCocycleWord_treeRep, mul_one] at h
  exact h.symm

private lemma evalCocycleWord_schreierGen (d : CosetVert H × I) :
    evalCocycleWord H (baseCoset H) (schreierGen H d) = schreierCocycle H d := by
  simp only [schreierGen, evalCocycleWord_mul, evalCocycleWord_treeRep, mul_one,
    treeRep_smul_base, evalCocycleWord_of]
  have hsmul : of d.2 • d.1 = cosetStep H d.2 d.1 := rfl
  rw [hsmul, evalCocycleWord_treeRep_inv, one_mul]

private lemma kuroshToSubgroup_evalCocycleList (v : CosetVert H) (ω : List I) :
    (kuroshToSubgroup H (evalCocycleList H v ω) : UniversalCoxeterWord I) =
      (treeRep H ((ω.map of).prod • v))⁻¹ * (ω.map of).prod * treeRep H v := by
  induction ω with
  | nil => simp [evalCocycleList]
  | cons a tl ih =>
    simp only [evalCocycleList, map_mul, Subgroup.coe_mul, kuroshToSubgroup_cocycle, ih,
      List.map_cons, List.prod_cons, mul_smul]
    change (treeRep H (of a • ((tl.map of).prod • v)))⁻¹ * of a *
        treeRep H ((tl.map of).prod • v) *
        ((treeRep H ((tl.map of).prod • v))⁻¹ * (tl.map of).prod * treeRep H v) =
      (treeRep H (of a • ((tl.map of).prod • v)))⁻¹ * (of a * (tl.map of).prod) * treeRep H v
    group

/-- **General Kurosh Subgroup Isomorphism**: every subgroup `H ≤ UniversalCoxeterWord I`
(of finite or infinite index) is canonically isomorphic to the free product
`FreeGroup (OrientedNonTreeDart H) ∗ UniversalCoxeterWord (MirrorDart H)`. -/
noncomputable def subgroupKuroshEquiv (H : Subgroup (UniversalCoxeterWord I)) :
    KuroshProduct H ≃* H := by
  -- Step 1: Restrict the Schreier cocycle at `baseCoset H` to obtain `H →* KuroshProduct H`.
  let invHom : H →* KuroshProduct H :=
    { toFun := fun h ↦ evalCocycleWord H (baseCoset H) h.1
      map_one' := evalCocycleWord_one H _
      map_mul' := fun h₁ h₂ ↦ by
        change evalCocycleWord H (baseCoset H) (h₁.1 * h₂.1) = _
        rw [evalCocycleWord_mul]
        have hsmul : h₂.1 • baseCoset H = baseCoset H := by
          change ((h₂.1 * 1 : UniversalCoxeterWord I) : CosetVert H) = (1 : UniversalCoxeterWord I)
          rw [mul_one, QuotientGroup.eq]; simp [h₂.2]
        rw [hsmul] }
  -- Step 2: Check `invHom ∘ kuroshToSubgroup = id` on free and involution generators.
  have hleft : invHom.comp (kuroshToSubgroup H) = MonoidHom.id _ := by
    apply Monoid.Coprod.hom_ext
    · apply FreeGroup.ext_hom; intro e
      change evalCocycleWord H (baseCoset H)
        (kuroshToSubgroup H (Monoid.Coprod.inl (FreeGroup.of e)) : UniversalCoxeterWord I) =
        Monoid.Coprod.inl (FreeGroup.of e)
      rw [kuroshToSubgroup_inl_of, evalCocycleWord_schreierGen, schreierCocycle_oriented]
    · apply UniversalCoxeterWord.hom_ext; intro m
      change evalCocycleWord H (baseCoset H)
        (kuroshToSubgroup H (Monoid.Coprod.inr (UniversalCoxeterWord.of m)) :
          UniversalCoxeterWord I) =
        Monoid.Coprod.inr (UniversalCoxeterWord.of m)
      rw [kuroshToSubgroup_inr_of, evalCocycleWord_schreierGen, schreierCocycle_mirror]
  -- Step 3: Telescope `kuroshToSubgroup ∘ invHom = id` along reduced words.
  have hright : ∀ h : H, kuroshToSubgroup H (invHom h) = h := fun h ↦ by
    apply Subtype.ext
    change (kuroshToSubgroup H (evalCocycleList H (baseCoset H) h.1.toList) :
      UniversalCoxeterWord I) = h.1
    rw [kuroshToSubgroup_evalCocycleList, prod_map_of_toList]
    have hsmul : h.1 • baseCoset H = baseCoset H := by
      change ((h.1 * 1 : UniversalCoxeterWord I) : CosetVert H) = (1 : UniversalCoxeterWord I)
      rw [mul_one, QuotientGroup.eq]; simp [h.2]
    rw [hsmul, treeRep_base]; group
  exact MonoidHom.toMulEquiv (kuroshToSubgroup H) invHom hleft (MonoidHom.ext hright)

/-- Forward action of `subgroupKuroshEquiv H` agrees with `kuroshToSubgroup H`. -/
theorem subgroupKuroshEquiv_apply (H : Subgroup (UniversalCoxeterWord I))
    (x : KuroshProduct H) : subgroupKuroshEquiv H x = kuroshToSubgroup H x := by rfl

/-- Evaluation of `subgroupKuroshEquiv H` on an oriented free generator. -/
@[simp, grind =] theorem subgroupKuroshEquiv_inl_of (H : Subgroup (UniversalCoxeterWord I))
    (e : OrientedNonTreeDart H) :
    (subgroupKuroshEquiv H (Monoid.Coprod.inl (FreeGroup.of e)) : UniversalCoxeterWord I) =
      schreierGen H e.toDart := kuroshToSubgroup_inl_of H e

/-- Evaluation of `subgroupKuroshEquiv H` on a mirror involution generator. -/
@[simp, grind =] theorem subgroupKuroshEquiv_inr_of (H : Subgroup (UniversalCoxeterWord I))
    (m : MirrorDart H) :
    (subgroupKuroshEquiv H (Monoid.Coprod.inr (UniversalCoxeterWord.of m)) :
      UniversalCoxeterWord I) = schreierGen H m.toDart := kuroshToSubgroup_inr_of H m

/-- Inverse evaluation of `subgroupKuroshEquiv H` on an oriented Schreier generator. -/
@[simp, grind =] theorem subgroupKuroshEquiv_symm_schreierGen_oriented
    (H : Subgroup (UniversalCoxeterWord I)) (e : OrientedNonTreeDart H) :
    (subgroupKuroshEquiv H).symm ⟨schreierGen H e.toDart, schreierGen_mem H e.toDart⟩ =
      Monoid.Coprod.inl (FreeGroup.of e) := by
  apply (subgroupKuroshEquiv H).injective
  rw [MulEquiv.apply_symm_apply]
  exact Subtype.ext (subgroupKuroshEquiv_inl_of H e).symm

/-- Inverse evaluation of `subgroupKuroshEquiv H` on a mirror Schreier generator. -/
@[simp, grind =] theorem subgroupKuroshEquiv_symm_schreierGen_mirror
    (H : Subgroup (UniversalCoxeterWord I)) (m : MirrorDart H) :
    (subgroupKuroshEquiv H).symm ⟨schreierGen H m.toDart, schreierGen_mem H m.toDart⟩ =
      Monoid.Coprod.inr (UniversalCoxeterWord.of m) := by
  apply (subgroupKuroshEquiv H).injective
  rw [MulEquiv.apply_symm_apply]
  exact Subtype.ext (subgroupKuroshEquiv_inr_of H m).symm

/-! #### Finite-Index Counting and Rational Euler Characteristic Formula -/

private lemma parentDart_injective :
    Function.Injective fun v : {v : CosetVert H // v ≠ baseCoset H} ↦ parentDart H v.2 :=
  fun v₁ v₂ h ↦ Subtype.ext (by
    dsimp only at h
    have h1 := parentDart_step H v₁.2
    have h2 := parentDart_step H v₂.2
    rw [h] at h1; exact h1.symm.trans h2)

private lemma parentDart_ne_rev_parentDart {v₁ v₂ : CosetVert H}
    (hv₁ : v₁ ≠ baseCoset H) (hv₂ : v₂ ≠ baseCoset H) :
    parentDart H hv₁ ≠ schreierRev H (parentDart H hv₂) := by
  intro h
  have h1 := parentDart_dist H hv₁
  have h2 := parentDart_dist H hv₂
  have h3 := parentDart_step H hv₂
  have hfst : (parentDart H hv₁).1 = v₂ := by
    have := congrArg Prod.fst h; simpa [schreierRev, h3] using this
  have h4 := parentDart_step H hv₁
  have hstep : cosetStep H (parentDart H hv₁).2 (parentDart H hv₁).1 = (parentDart H hv₂).1 := by
    rw [h]; simp [schreierRev, cosetStep_involutive]
  have hv₁_eq : v₁ = (parentDart H hv₂).1 := h4.symm.trans hstep
  rw [hfst] at h1; rw [hv₁_eq] at h1; omega

private lemma card_treeDartSet [Fintype I] [Fintype (CosetVert H)]
    [DecidablePred (· ∈ treeDartSet H)] :
    (Finset.univ.filter (· ∈ treeDartSet H)).card =
      2 * (Fintype.card (CosetVert H) - 1) := by
  classical
  let nonBase := {v : CosetVert H // v ≠ baseCoset H}
  let f₁ : nonBase → CosetVert H × I := fun v ↦ parentDart H v.2
  let f₂ : nonBase → CosetVert H × I := fun v ↦ schreierRev H (parentDart H v.2)
  have hEq : Finset.univ.filter (· ∈ treeDartSet H) =
      Finset.univ.image f₁ ∪ Finset.univ.image f₂ := by
    ext d
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, f₁, f₂]
    exact ⟨fun ⟨v, hv, h⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨⟨v, hv⟩, h1.symm⟩)
        (fun h2 ↦ Or.inr ⟨⟨v, hv⟩, h2.symm⟩),
      fun h ↦ h.elim (fun ⟨⟨v, hv⟩, h1⟩ ↦ ⟨v, hv, Or.inl h1.symm⟩)
        (fun ⟨⟨v, hv⟩, h2⟩ ↦ ⟨v, hv, Or.inr h2.symm⟩)⟩
  have hdisj : Disjoint (Finset.univ.image f₁) (Finset.univ.image f₂) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    rcases Finset.mem_image.mp h1 with ⟨v₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨v₂, _, h2'⟩
    exact parentDart_ne_rev_parentDart H v₁.2 v₂.2 h2'.symm
  have hinj₁ : Function.Injective f₁ := parentDart_injective H
  have hinj₂ : Function.Injective f₂ := fun v₁ v₂ h ↦
    parentDart_injective H (by
      have := congrArg (schreierRev H) h; simpa [f₂, schreierRev_involutive] using this)
  have hnb : Fintype.card nonBase = Fintype.card (CosetVert H) - 1 := by
    have hsub := Fintype.card_subtype_compl (fun v : CosetVert H ↦ v = baseCoset H)
    have h1 : Fintype.card {v : CosetVert H // v = baseCoset H} = 1 := Fintype.card_unique
    change Fintype.card {v : CosetVert H // ¬ v = baseCoset H} = _
    rw [hsub, h1]
  rw [hEq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj₁,
    Finset.card_image_of_injective _ hinj₂, Finset.card_univ, hnb]; omega

private lemma card_finite_schreier_partition [Fintype I] [H.FiniteIndex] :
    H.index * Fintype.card I =
      Nat.card (MirrorDart H) + 2 * (H.index - 1) +
        2 * Nat.card (OrientedNonTreeDart H) := by
  classical
  let _ : Fintype (CosetVert H) := Fintype.ofFinite _
  let _ : Fintype (MirrorDart H) := Fintype.ofFinite _
  let _ : Fintype (OrientedNonTreeDart H) := Fintype.ofFinite _
  let S_tree : Finset (CosetVert H × I) := Finset.univ.filter (· ∈ treeDartSet H)
  let S_mir : Finset (CosetVert H × I) := Finset.univ.filter fun d ↦ cosetStep H d.2 d.1 = d.1
  let S_ori : Finset (CosetVert H × I) := Finset.univ.filter fun d ↦
    d ∉ treeDartSet H ∧ cosetStep H d.2 d.1 ≠ d.1 ∧ d = orbitChoice H d
  let S_rori : Finset (CosetVert H × I) := S_ori.image (schreierRev H)
  -- Step 1: Compute the cardinalities of the four dart classes.
  have hcard_tree : S_tree.card = 2 * (Fintype.card (CosetVert H) - 1) := card_treeDartSet H
  have hcard_mir : S_mir.card = Nat.card (MirrorDart H) := by
    let eMir : MirrorDart H ≃ {d : CosetVert H × I // cosetStep H d.2 d.1 = d.1} :=
      { toFun := fun m ↦ ⟨m.toDart, m.step_eq⟩
        invFun := fun d ↦ ⟨d.1.1, d.1.2, d.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eMir, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard_ori : S_ori.card = Nat.card (OrientedNonTreeDart H) := by
    let eOri : OrientedNonTreeDart H ≃
        {d : CosetVert H × I // d ∉ treeDartSet H ∧ cosetStep H d.2 d.1 ≠ d.1 ∧
          d = orbitChoice H d} :=
      { toFun := fun e ↦ ⟨e.toDart, e.not_mem_tree, e.step_ne, e.eq_orbitChoice⟩
        invFun := fun d ↦ ⟨d.1.1, d.1.2, d.2.1, d.2.2.1, d.2.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eOri, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard_rori : S_rori.card = S_ori.card :=
    Finset.card_image_of_injective _ fun _ _ h ↦ by
      have := congrArg (schreierRev H) h; simpa [schreierRev_involutive] using this
  -- Step 2: Verify pairwise disjointness and full coverage of `CosetVert H × I`.
  have hdisj_tm : Disjoint S_tree S_mir := by
    rw [Finset.disjoint_left]; intro d ht hm
    exact not_mem_treeDartSet_of_mirror H (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp ht).2
  have hdisj_tmo : Disjoint (S_tree ∪ S_mir) S_ori := by
    rw [Finset.disjoint_left]; intro d htm ho
    have ho' := (Finset.mem_filter.mp ho).2
    rcases Finset.mem_union.mp htm with ht | hm
    · exact ho'.1 (Finset.mem_filter.mp ht).2
    · exact ho'.2.1 (Finset.mem_filter.mp hm).2
  have hdisj_all : Disjoint (S_tree ∪ S_mir ∪ S_ori) S_rori := by
    rw [Finset.disjoint_left]; intro d h1 hr
    rcases Finset.mem_image.mp hr with ⟨e, he, rfl⟩
    have he' := (Finset.mem_filter.mp he).2
    rcases Finset.mem_union.mp h1 with htm | ho
    · rcases Finset.mem_union.mp htm with ht | hm
      · exact he'.1 ((schreierRev_mem_treeDartSet_iff H e).mp (Finset.mem_filter.mp ht).2)
      · have hme : cosetStep H (schreierRev H e).2 (schreierRev H e).1 = (schreierRev H e).1 :=
          (Finset.mem_filter.mp hm).2
        simp only [schreierRev, cosetStep_involutive] at hme
        exact he'.2.1 hme.symm
    · have ho' : schreierRev H e = orbitChoice H (schreierRev H e) :=
        (Finset.mem_filter.mp ho).2.2.2
      rw [orbitChoice_rev, ← he'.2.2] at ho'
      exact he'.2.1 (congrArg Prod.fst ho')
  have huniv : S_tree ∪ S_mir ∪ S_ori ∪ S_rori = Finset.univ := by
    ext d; simp only [Finset.mem_univ, iff_true, Finset.mem_union]
    by_cases ht : d ∈ treeDartSet H
    · exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ d, ht⟩)))
    · by_cases hm : cosetStep H d.2 d.1 = d.1
      · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hm⟩)))
      · by_cases hor : d = orbitChoice H d
        · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ d, ht, hm, hor⟩))
        · right
          refine Finset.mem_image.mpr ⟨schreierRev H d, ?_, schreierRev_involutive H d⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rev_mem_oriented_of_not H ht hm hor⟩
  -- Step 3: Sum the partition cardinalities.
  have htot := congrArg Finset.card huniv
  have hidx : Fintype.card (CosetVert H) = H.index := by
    rw [H.index_eq_card, Nat.card_eq_fintype_card]
  rw [Finset.card_univ, Fintype.card_prod,
    Finset.card_union_of_disjoint hdisj_all,
    Finset.card_union_of_disjoint hdisj_tmo,
    Finset.card_union_of_disjoint hdisj_tm,
    hcard_tree, hcard_mir, hcard_rori, hcard_ori, hidx] at htot
  omega

/-- **Finite-Index Kurosh Subgroup Decomposition and Rational Euler Characteristic Formula**:
for any finite index type `I` (`n = |I|`) and any finite-index subgroup `H ≤ UniversalCoxeterWord I`
of index `d = H.index ≥ 1`, there exist exact non-negative integers `r, t : ℕ` such that
`H ≃* FreeGroup (Fin r) ∗ UniversalCoxeterWord (Fin t)` and:
- `d * n = t + 2 * (d - 1) + 2 * r`,
- `(2 * r + t - 2 : ℤ) = (d : ℤ) * ((n : ℤ) - 2)`,
- `(r : ℚ) - 1 + (t : ℚ) / 2 = (d : ℚ) * ((n : ℚ) / 2 - 1)`. -/
theorem finiteIndexSubgroup_universalCoxeter_eulerFormula {I : Type u} [Fintype I]
    (H : Subgroup (UniversalCoxeterWord I)) [H.FiniteIndex] :
    ∃ r t : ℕ,
      Nonempty (H ≃* Monoid.Coprod (FreeGroup (Fin r)) (UniversalCoxeterWord (Fin t))) ∧
      H.index * Fintype.card I = t + 2 * (H.index - 1) + 2 * r ∧
      (2 * (r : ℤ) + (t : ℤ) - 2) = (H.index : ℤ) * ((Fintype.card I : ℤ) - 2) ∧
      ((r : ℚ) - 1 + (t : ℚ) / 2) = (H.index : ℚ) * ((Fintype.card I : ℚ) / 2 - 1) := by
  let _ : Fintype (CosetVert H) := Fintype.ofFinite _
  let _ : Fintype (OrientedNonTreeDart H) := Fintype.ofFinite _
  let _ : Fintype (MirrorDart H) := Fintype.ofFinite _
  let r := Nat.card (OrientedNonTreeDart H)
  let t := Nat.card (MirrorDart H)
  let eO : OrientedNonTreeDart H ≃ Fin r :=
    (Fintype.equivFin (OrientedNonTreeDart H)).trans
      (finCongr (Nat.card_eq_fintype_card (α := OrientedNonTreeDart H)).symm)
  let eM : MirrorDart H ≃ Fin t :=
    (Fintype.equivFin (MirrorDart H)).trans
      (finCongr (Nat.card_eq_fintype_card (α := MirrorDart H)).symm)
  let hiso : H ≃* Monoid.Coprod (FreeGroup (Fin r)) (UniversalCoxeterWord (Fin t)) :=
    (subgroupKuroshEquiv H).symm.trans
      (MulEquiv.coprodCongr (FreeGroup.freeGroupCongr eO) (wordCongr eM))
  have hidx_pos : 1 ≤ H.index := by
    rw [H.index_eq_card, Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨baseCoset H⟩
  have hpart := card_finite_schreier_partition H
  have hint : (2 * (r : ℤ) + (t : ℤ) - 2) = (H.index : ℤ) * ((Fintype.card I : ℤ) - 2) := by
    have hsub : ((H.index - 1 : ℕ) : ℤ) = (H.index : ℤ) - 1 := by omega
    have hcast : ((H.index * Fintype.card I : ℕ) : ℤ) =
        ((t + 2 * (H.index - 1) + 2 * r : ℕ) : ℤ) := by exact_mod_cast hpart
    push_cast at hcast
    linarith
  have hrat : ((r : ℚ) - 1 + (t : ℚ) / 2) = (H.index : ℚ) * ((Fintype.card I : ℚ) / 2 - 1) := by
    have hint_q : (2 * (r : ℚ) + (t : ℚ) - 2) = (H.index : ℚ) * ((Fintype.card I : ℚ) - 2) := by
      exact_mod_cast hint
    linarith
  exact ⟨r, t, ⟨hiso⟩, hpart, hint, hrat⟩

end SchreierKurosh

/-! ### 2. Concrete Finite-Index Non-Vacuity Examples on `W₃` -/

section ConcreteExamples

private noncomputable def w3ToSym3 : UniversalCoxeterWord (Fin 3) →* Equiv.Perm (Fin 3) :=
  UniversalCoxeterWord.lift
    (fun i : Fin 3 ↦ match i with
      | ⟨0, _⟩ => Equiv.swap 1 2
      | ⟨1, _⟩ => Equiv.swap 0 2
      | ⟨2, _⟩ => Equiv.swap 0 1)
    (fun i ↦ by fin_cases i <;> decide)

private noncomputable def w3Index3Subgroup : Subgroup (UniversalCoxeterWord (Fin 3)) :=
  (MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)).comap w3ToSym3

private noncomputable def w3ToKlein4 :
    UniversalCoxeterWord (Fin 3) →* Multiplicative (ZMod 2 × ZMod 2) :=
  UniversalCoxeterWord.lift
    (fun i : Fin 3 ↦ match i with
      | ⟨0, _⟩ => Multiplicative.ofAdd (1, 0)
      | ⟨1, _⟩ => Multiplicative.ofAdd (0, 1)
      | ⟨2, _⟩ => Multiplicative.ofAdd (1, 1))
    (fun i ↦ by fin_cases i <;> decide)

private noncomputable def w3Index4Subgroup : Subgroup (UniversalCoxeterWord (Fin 3)) :=
  w3ToKlein4.ker

private noncomputable def w3Index3OrbitMap (v : CosetVert w3Index3Subgroup) : Fin 3 :=
  Quotient.liftOn' v (fun g ↦ w3ToSym3 g 0) fun g h hgh ↦ by
    rw [QuotientGroup.leftRel_apply] at hgh
    change w3ToSym3 (g⁻¹ * h) 0 = 0 at hgh
    have h1 : w3ToSym3 g (w3ToSym3 (g⁻¹ * h) 0) = w3ToSym3 g 0 := congrArg (w3ToSym3 g) hgh
    simpa [map_mul, map_inv] using h1.symm

private lemma w3Index3OrbitMap_bijective : Function.Bijective w3Index3OrbitMap := by
  refine ⟨fun a b hab ↦ ?_, fun k ↦ ?_⟩
  · refine QuotientGroup.induction_on a (fun g ↦ QuotientGroup.induction_on b fun h hgh ↦ ?_) hab
    rw [QuotientGroup.eq]
    change w3ToSym3 (g⁻¹ * h) 0 = 0
    change w3ToSym3 g 0 = w3ToSym3 h 0 at hgh
    simp [map_mul, map_inv, ← hgh]
  · fin_cases k
    · exact ⟨(1 : UniversalCoxeterWord (Fin 3)), by
        change w3ToSym3 1 0 = 0; simp⟩
    · exact ⟨(of (2 : Fin 3) : UniversalCoxeterWord (Fin 3)), by
        change w3ToSym3 (of 2) 0 = 1; simp [w3ToSym3]⟩
    · exact ⟨(of (1 : Fin 3) : UniversalCoxeterWord (Fin 3)), by
        change w3ToSym3 (of 1) 0 = 2; simp [w3ToSym3]⟩

private lemma index_w3Index3Subgroup : w3Index3Subgroup.index = 3 := by
  rw [Subgroup.index_eq_card,
    Nat.card_congr (Equiv.ofBijective w3Index3OrbitMap w3Index3OrbitMap_bijective), Nat.card_fin]

private lemma index_w3Index4Subgroup : w3Index4Subgroup.index = 4 := by
  have hsurj : Function.Surjective w3ToKlein4 := by
    intro y
    rcases y with ⟨a, b⟩
    fin_cases a <;> fin_cases b
    · exact ⟨1, map_one w3ToKlein4⟩
    · exact ⟨of 1, by simp only [w3ToKlein4, lift_of]; rfl⟩
    · exact ⟨of 0, by simp only [w3ToKlein4, lift_of]; rfl⟩
    · exact ⟨of 2, by simp only [w3ToKlein4, lift_of]; rfl⟩
  have heq : (UniversalCoxeterWord (Fin 3) ⧸ w3Index4Subgroup) ≃
      Multiplicative (ZMod 2 × ZMod 2) :=
    (QuotientGroup.quotientKerEquivOfSurjective w3ToKlein4 hsurj).toEquiv
  rw [Subgroup.index_eq_card, Nat.card_congr heq, Nat.card_congr Multiplicative.toAdd,
    Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]

private lemma card_mirrors_parityKer_fin3 :
    Nat.card (MirrorDart (parityKer (Fin 3))) = 0 := by
  have hempty : IsEmpty (MirrorDart (parityKer (Fin 3))) := ⟨fun ⟨v, i, hm⟩ ↦ by
    refine QuotientGroup.induction_on v (fun x hx ↦ ?_) hm
    change ((of i * x : UniversalCoxeterWord (Fin 3)) : CosetVert (parityKer (Fin 3))) =
      (x : CosetVert (parityKer (Fin 3))) at hx
    rw [QuotientGroup.eq, parityKer_def, MonoidHom.mem_ker] at hx
    simp only [mul_inv_rev, inv_of, map_mul, map_inv] at hx
    rw [mul_right_comm, inv_mul_cancel, one_mul, parityHom_of] at hx
    exact absurd hx (by decide)⟩
  exact Nat.card_of_isEmpty

private lemma card_mirrors_w3Index4 :
    Nat.card (MirrorDart w3Index4Subgroup) = 0 := by
  have hempty : IsEmpty (MirrorDart w3Index4Subgroup) := ⟨fun ⟨v, i, hm⟩ ↦ by
    refine QuotientGroup.induction_on v (fun x hx ↦ ?_) hm
    change ((of i * x : UniversalCoxeterWord (Fin 3)) : CosetVert w3Index4Subgroup) =
      (x : CosetVert w3Index4Subgroup) at hx
    rw [QuotientGroup.eq] at hx
    have hk : w3ToKlein4 ((of i * x)⁻¹ * x) = 1 := hx
    simp only [mul_inv_rev, inv_of, map_mul, map_inv] at hk
    rw [mul_right_comm, inv_mul_cancel, one_mul] at hk
    fin_cases i <;> simp [w3ToKlein4] at hk⟩
  exact Nat.card_of_isEmpty

private lemma card_mirrors_w3Index3 :
    Nat.card (MirrorDart w3Index3Subgroup) = 3 := by
  have hf_inj : Function.Injective w3Index3OrbitMap := w3Index3OrbitMap_bijective.1
  have hf_step : ∀ (i : Fin 3) (v : CosetVert w3Index3Subgroup),
      w3Index3OrbitMap (cosetStep w3Index3Subgroup i v) = w3ToSym3 (of i) (w3Index3OrbitMap v) :=
    fun i v ↦ QuotientGroup.induction_on v fun x ↦ by
      change w3ToSym3 (of i * x) 0 = w3ToSym3 (of i) (w3ToSym3 x 0); simp [map_mul]
  let rep3 : Fin 3 → CosetVert w3Index3Subgroup
    | ⟨0, _⟩ => (1 : UniversalCoxeterWord (Fin 3))
    | ⟨1, _⟩ => (of (2 : Fin 3) : UniversalCoxeterWord (Fin 3))
    | ⟨2, _⟩ => (of (1 : Fin 3) : UniversalCoxeterWord (Fin 3))
  have hf_rep3 : ∀ k : Fin 3, w3Index3OrbitMap (rep3 k) = k := fun k ↦ by
    fin_cases k
    · change w3ToSym3 1 0 = 0; simp
    · change w3ToSym3 (of 2) 0 = 1; simp [w3ToSym3]
    · change w3ToSym3 (of 1) 0 = 2; simp [w3ToSym3]
  have hfix : ∀ (i k : Fin 3), w3ToSym3 (of i) k = k ↔ k = i := fun i k ↦ by
    fin_cases i <;> fin_cases k <;> (simp only [w3ToSym3, UniversalCoxeterWord.lift_of]; decide)
  let e : MirrorDart w3Index3Subgroup ≃ Fin 3 :=
    { toFun := fun m ↦ m.gen
      invFun := fun i ↦ ⟨rep3 i, i, hf_inj (by rw [hf_step, hf_rep3, (hfix i i).mpr rfl])⟩
      left_inv := fun ⟨v, i, hm⟩ ↦ by
        apply MirrorDart.ext
        · apply hf_inj
          have h1 : w3ToSym3 (of i) (w3Index3OrbitMap v) = w3Index3OrbitMap v := by
            rw [← hf_step, hm]
          rw [hf_rep3, (hfix i (w3Index3OrbitMap v)).mp h1]
        · rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_fin]

-- Non-degeneracy check on `W₃`: explicit Kurosh decompositions for indices `2`, `3`, and `4`.
example :
    (parityKer (Fin 3)).index = 2 ∧
      Nonempty (parityKer (Fin 3) ≃*
        Monoid.Coprod (FreeGroup (Fin 2)) (UniversalCoxeterWord (Fin 0))) ∧
      w3Index3Subgroup.index = 3 ∧
      Nonempty (w3Index3Subgroup ≃*
        Monoid.Coprod (FreeGroup (Fin 1)) (UniversalCoxeterWord (Fin 3))) ∧
      w3Index4Subgroup.index = 4 ∧
      Nonempty (w3Index4Subgroup ≃*
        Monoid.Coprod (FreeGroup (Fin 3)) (UniversalCoxeterWord (Fin 0))) := by
  have hidx2 : (parityKer (Fin 3)).index = 2 := index_parityKer_of_nonempty ⟨0⟩
  have hidx3 : w3Index3Subgroup.index = 3 := index_w3Index3Subgroup
  have hidx4 : w3Index4Subgroup.index = 4 := index_w3Index4Subgroup
  have hfin2 : (parityKer (Fin 3)).FiniteIndex := Subgroup.finiteIndex_iff.mpr (by omega)
  have hfin3 : w3Index3Subgroup.FiniteIndex := Subgroup.finiteIndex_iff.mpr (by omega)
  have hfin4 : w3Index4Subgroup.FiniteIndex := Subgroup.finiteIndex_iff.mpr (by omega)
  have hbuild : ∀ (H : Subgroup (UniversalCoxeterWord (Fin 3))) [H.FiniteIndex] (r t : ℕ),
      Nat.card (OrientedNonTreeDart H) = r → Nat.card (MirrorDart H) = t →
      Nonempty (H ≃* Monoid.Coprod (FreeGroup (Fin r)) (UniversalCoxeterWord (Fin t))) := by
    intro H _ r t hr ht
    let _ : Fintype (OrientedNonTreeDart H) := Fintype.ofFinite _
    let _ : Fintype (MirrorDart H) := Fintype.ofFinite _
    let eO : OrientedNonTreeDart H ≃ Fin r :=
      (Fintype.equivFin _).trans (finCongr (by rw [← Nat.card_eq_fintype_card, hr]))
    let eM : MirrorDart H ≃ Fin t :=
      (Fintype.equivFin _).trans (finCongr (by rw [← Nat.card_eq_fintype_card, ht]))
    exact ⟨(subgroupKuroshEquiv H).symm.trans
      (MulEquiv.coprodCongr (FreeGroup.freeGroupCongr eO) (wordCongr eM))⟩
  have hr2 : Nat.card (OrientedNonTreeDart (parityKer (Fin 3))) = 2 := by
    have hp := card_finite_schreier_partition (parityKer (Fin 3))
    rw [hidx2, Fintype.card_fin, card_mirrors_parityKer_fin3] at hp; omega
  have hr3 : Nat.card (OrientedNonTreeDart w3Index3Subgroup) = 1 := by
    have hp := card_finite_schreier_partition w3Index3Subgroup
    rw [hidx3, Fintype.card_fin, card_mirrors_w3Index3] at hp; omega
  have hr4 : Nat.card (OrientedNonTreeDart w3Index4Subgroup) = 3 := by
    have hp := card_finite_schreier_partition w3Index4Subgroup
    rw [hidx4, Fintype.card_fin, card_mirrors_w3Index4] at hp; omega
  exact ⟨hidx2, hbuild (parityKer (Fin 3)) 2 0 hr2 card_mirrors_parityKer_fin3,
    hidx3, hbuild w3Index3Subgroup 1 3 hr3 card_mirrors_w3Index3,
    hidx4, hbuild w3Index4Subgroup 3 0 hr4 card_mirrors_w3Index4⟩

end ConcreteExamples

end PaperLib.GroupTheory.InvolutionCoxeterTree
