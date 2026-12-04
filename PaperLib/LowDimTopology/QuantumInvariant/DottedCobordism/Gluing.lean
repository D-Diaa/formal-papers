module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Weighted Two-Involution Gluings and Two-Stage Contraction for Dotted Cobordisms

This module develops the finite dihedral gluing theory of weighted two-involution systems
(`PaperLib.DottedCobordism.TwoInvGluing V`), providing the combinatorial engine for composing,
tensoring, relabelling, and closing dotted 1-cobordisms and sheeted foams.

A `PaperLib.DottedCobordism.TwoInvGluing V` packages involutions `arc, glue : Equiv.Perm V` with
an `arc`-invariant dot map `dots : V → ℕ`. Assigning half-weight `2 * dots v` at `arc`-fixed
vertices and `dots v` elsewhere makes the sum over any `arc`-invariant finset even, yielding
`arcDotSum`, `compDots`, and closed component histograms `newIntervals, newCircles : ℕ →₀ ℕ`.
Walking by `walkPerm = glue * arc` from `Outer` defines `inducedArc` and `inducedDots`, which
commute with equivariant bijections, split across `TwoInvGluing.sum`, reduce to `(arc, dots)`
when `glue = 1`, and contract across two-stage gluings along involutions with disjoint non-fixed
supports.

## Main definitions

* `PaperLib.DottedCobordism.TwoInvGluing`, `Adj`, `compSetoid`, `Comp`, `compFinset`, `Outer`.
* `PaperLib.DottedCobordism.TwoInvGluing.walkPerm`, `halfWeight`, `arcDotSum`, `compDots`,
  `hasOuter`, `hasInner`, `isClosedInterval`, `isClosedCircle`, `newIntervals`, `newCircles`,
  `inducedArc`, `inducedDots`.
* `PaperLib.DottedCobordism.TwoInvGluing.outerMap`, `compMap`, `congr`, `sum`, `sumOuterEquiv`,
  `restrictGlue`, `stageTwo`, `totalGluing`, `stageOuterEquiv`.

## Main results

* `PaperLib.DottedCobordism.TwoInvGluing.two_mul_arcDotSum`, `arcDotSum_union`,
  `arcDotSum_biUnion`, `two_mul_compDots`: exact additivity of half-edge dot weights on
  `arc`-invariant finsets and components.
* `PaperLib.DottedCobordism.TwoInvGluing.inducedArc_involutive`, `mk_compSetoid_outer_eq_iff`,
  `inducedArc_eq_self_iff`, `inducedDots_inducedArc`: induced boundary involution and dot weights.
* `PaperLib.DottedCobordism.TwoInvGluing.inducedArc_outerMap`, `inducedDots_outerMap`,
  `newIntervals_eq_of_equiv`, `newCircles_eq_of_equiv`, `sumOuterEquiv_inducedArc`,
  `inducedDots_sum`, `newIntervals_sum`, `newCircles_sum`: equivariant transport and disjoint-sum
  splitting.
* `PaperLib.DottedCobordism.TwoInvGluing.stageOuterEquiv_inducedArc`, `inducedDots_stageTwo`,
  `newIntervals_add_stageTwo`, `newCircles_add_stageTwo`: two-stage gluing contraction identities.

## References

* R. Brauer, *On Algebras Which are Connected with the Semisimple Continuous Groups*,
  Ann. of Math. **38** (1937), no. 4, 857–872, `doi:10.2307/1968843`.
* J. Kock, *Frobenius Algebras and 2D Topological Quantum Field Theories*, London Mathematical
  Society Student Texts **59**, Cambridge University Press, 2003,
  `doi:10.1017/cbo9780511615443`.
* G. I. Lehrer and R. B. Zhang, *The Brauer category and invariant theory*,
  J. Eur. Math. Soc. **17** (2015), `doi:10.4171/jems/558`.
-/
public section
open Finset

namespace PaperLib.DottedCobordism

/-! ### 1. Weighted two-involution gluings, components, and half-edge dot weights -/
/-- A **weighted two-involution gluing** on `V`: involutions `arc, glue : Equiv.Perm V` and an
`arc`-invariant dot-multiplicity map `dots : V → ℕ`. -/
@[ext]
structure TwoInvGluing (V : Type*) where
  /-- The internal arc involution pairing strand endpoints and fixing inner cap/cup endpoints. -/
  arc : Equiv.Perm V
  /-- The arc permutation `arc` is involutive. -/
  arc_involutive : Function.Involutive arc
  /-- The gluing involution pairing identified boundary points and fixing outer boundary points. -/
  glue : Equiv.Perm V
  /-- The gluing permutation `glue` is involutive. -/
  glue_involutive : Function.Involutive glue
  /-- Nonnegative integer dot weight assigned to each vertex. -/
  dots : V → ℕ
  /-- Paired arc endpoints carry equal dot weight. -/
  dots_arc : ∀ v, dots (arc v) = dots v

namespace TwoInvGluing

section Basic
variable {V : Type*} (S : TwoInvGluing V)
@[simp, grind =] theorem arc_apply_arc (v : V) : S.arc (S.arc v) = v := S.arc_involutive v
@[simp] theorem arc_inv : S.arc⁻¹ = S.arc :=
  Equiv.ext fun v ↦ S.arc.symm_apply_eq.mpr (S.arc_apply_arc v).symm
@[simp, grind =] theorem glue_apply_glue (v : V) : S.glue (S.glue v) = v := S.glue_involutive v
@[simp] theorem glue_inv : S.glue⁻¹ = S.glue :=
  Equiv.ext fun v ↦ S.glue.symm_apply_eq.mpr (S.glue_apply_glue v).symm
@[simp, grind =] theorem dots_arc_apply (v : V) : S.dots (S.arc v) = S.dots v := S.dots_arc v
/-- The **walk permutation** `glue * arc` advancing one arc step followed by one gluing step. -/
@[expose] def walkPerm : Equiv.Perm V := S.glue * S.arc
/-- Unfolding formula for `TwoInvGluing.walkPerm`. -/
theorem walkPerm_def : S.walkPerm = S.glue * S.arc := rfl
@[simp, grind =] theorem walkPerm_apply (v : V) : S.walkPerm v = S.glue (S.arc v) := rfl
@[simp, grind =] theorem walkPerm_inv_apply (v : V) : S.walkPerm⁻¹ v = S.arc (S.glue v) := by
  rw [walkPerm, mul_inv_rev, arc_inv, glue_inv, Equiv.Perm.mul_apply]
private lemma walkPerm_pow_minimalPeriod (v : V) :
    (S.walkPerm ^ Function.minimalPeriod S.walkPerm v) v = v := by
  rw [← Equiv.Perm.iterate_eq_pow]; exact Function.iterate_minimalPeriod
private lemma walkPerm_pow_mod_minimalPeriod (n : ℕ) (v : V) :
    (S.walkPerm ^ (n % Function.minimalPeriod S.walkPerm v)) v = (S.walkPerm ^ n) v := by
  simp only [← Equiv.Perm.iterate_eq_pow, Function.iterate_mod_minimalPeriod_eq]
private lemma walkPerm_pow_eq_iff_of_lt (v : V) {i j : ℕ}
    (hi : i < Function.minimalPeriod S.walkPerm v) (hj : j < Function.minimalPeriod S.walkPerm v) :
    (S.walkPerm ^ i) v = (S.walkPerm ^ j) v ↔ i = j := by
  simp only [← Equiv.Perm.iterate_eq_pow]
  exact Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj
/-- Single-step adjacency in `S`: `y` is reached from `x` along either `arc` or `glue`. -/
def Adj (x y : V) : Prop := y = S.arc x ∨ y = S.glue x
/-- Unfolding characterization of `TwoInvGluing.Adj`. -/
theorem adj_def (x y : V) : S.Adj x y ↔ y = S.arc x ∨ y = S.glue x := by rfl
/-- Every vertex is adjacent to its `arc` partner. -/
theorem adj_arc (x : V) : S.Adj x (S.arc x) := Or.inl rfl
/-- Every vertex is adjacent to its `glue` partner. -/
theorem adj_glue (x : V) : S.Adj x (S.glue x) := Or.inr rfl
/-- Adjacency in a two-involution gluing is symmetric since both `arc` and `glue` are involutive. -/
theorem Adj.symm {S : TwoInvGluing V} {x y : V} (h : S.Adj x y) : S.Adj y x := by
  rcases h with rfl | rfl
  exacts [Or.inl (S.arc_apply_arc x).symm, Or.inr (S.glue_apply_glue x).symm]
/-- Symmetry equivalence for `TwoInvGluing.Adj`. -/
theorem adj_comm (x y : V) : S.Adj x y ↔ S.Adj y x := ⟨Adj.symm, Adj.symm⟩
private lemma reflTransGen_adj_symm {x y : V} (h : Relation.ReflTransGen S.Adj x y) :
    Relation.ReflTransGen S.Adj y x := by
  induction h with
  | refl => exact .refl
  | tail _ huv ih => exact Relation.ReflTransGen.head huv.symm ih
/-- The connected-component equivalence relation generated by `S.Adj`. -/
@[expose] def compSetoid : Setoid V := Relation.EqvGen.setoid S.Adj
/-- Two vertices lie in the same `S.compSetoid`-class iff connected by `ReflTransGen S.Adj`. -/
theorem compSetoid_rel_iff_reflTransGen {x y : V} :
    S.compSetoid x y ↔ Relation.ReflTransGen S.Adj x y := by
  change Relation.EqvGen S.Adj x y ↔ Relation.ReflTransGen S.Adj x y
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | rel _ _ huv => exact .single huv
    | refl _ => exact .refl
    | symm _ _ _ ih => exact S.reflTransGen_adj_symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · induction h with
    | refl => exact .refl _
    | tail _ huv ih => exact .trans _ _ _ ih (.rel _ _ huv)
/-- The type of connected components of `S`, defined as the quotient of `V` by `S.compSetoid`. -/
abbrev Comp : Type _ := Quotient S.compSetoid
/-- The **outer boundary** of `S`: vertices fixed by the gluing involution `S.glue`. -/
abbrev Outer : Type _ := {v : V // S.glue v = v}
@[simp] theorem mk_compSetoid_arc (v : V) :
    Quotient.mk S.compSetoid (S.arc v) = Quotient.mk S.compSetoid v :=
  Quotient.sound (S.compSetoid_rel_iff_reflTransGen.mpr (.single (S.adj_arc v).symm))
@[simp] theorem mk_compSetoid_glue (v : V) :
    Quotient.mk S.compSetoid (S.glue v) = Quotient.mk S.compSetoid v :=
  Quotient.sound (S.compSetoid_rel_iff_reflTransGen.mpr (.single (S.adj_glue v).symm))
/-- Applying `S.walkPerm` preserves the dihedral component class in `S.Comp`. -/
theorem mk_compSetoid_walkPerm (v : V) :
    Quotient.mk S.compSetoid (S.walkPerm v) = Quotient.mk S.compSetoid v := by
  rw [walkPerm_apply, mk_compSetoid_glue, mk_compSetoid_arc]
@[simp] theorem mk_compSetoid_walkPerm_pow (k : ℕ) (v : V) :
    Quotient.mk S.compSetoid ((S.walkPerm ^ k) v) = Quotient.mk S.compSetoid v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, mk_compSetoid_walkPerm, ih]
private lemma reflTransGen_walkPerm_pow (k : ℕ) (x : V) :
    Relation.ReflTransGen S.Adj x ((S.walkPerm ^ k) x) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, walkPerm_apply]
    exact (ih.tail (S.adj_arc _)).tail (S.adj_glue _)
/-- Applying `glue` after `k` steps of `walkPerm` equals `walkPerm⁻¹ ^ k` from `S.glue v`. -/
theorem glue_walkPerm_pow (k : ℕ) (v : V) :
    S.glue ((S.walkPerm ^ k) v) = (S.walkPerm⁻¹ ^ k) (S.glue v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, walkPerm_apply,
      glue_apply_glue, ← ih, walkPerm_inv_apply, glue_apply_glue]
/-- Applying `arc` after `k` steps of `walkPerm` equals `walkPerm⁻¹ ^ (k + 1)` from `S.glue v`. -/
theorem arc_walkPerm_pow (k : ℕ) (v : V) :
    S.arc ((S.walkPerm ^ k) v) = (S.walkPerm⁻¹ ^ (k + 1)) (S.glue v) := by
  have h : S.arc ((S.walkPerm ^ k) v) = S.glue ((S.walkPerm ^ (k + 1)) v) := by
    rw [pow_succ', Equiv.Perm.mul_apply, walkPerm_apply, glue_apply_glue]
  rw [h, S.glue_walkPerm_pow]
/-- From `x : S.Outer`, `S.arc ((S.walkPerm ^ k) x.1)` equals `(S.walkPerm⁻¹ ^ (k + 1)) x.1`. -/
theorem arc_walkPerm_pow_outer (x : S.Outer) (k : ℕ) :
    S.arc ((S.walkPerm ^ k) x.1) = (S.walkPerm⁻¹ ^ (k + 1)) x.1 := by rw [S.arc_walkPerm_pow, x.2]
/-- From `x : S.Outer`, `S.glue ((S.walkPerm ^ k) x.1)` equals `(S.walkPerm⁻¹ ^ k) x.1`. -/
theorem glue_walkPerm_pow_outer (x : S.Outer) (k : ℕ) :
    S.glue ((S.walkPerm ^ k) x.1) = (S.walkPerm⁻¹ ^ k) x.1 := by rw [S.glue_walkPerm_pow, x.2]
private lemma walkPerm_inv_pow_outer_eq_sub (x : S.Outer) {k : ℕ}
    (hk : k ≤ Function.minimalPeriod S.walkPerm x.1) :
    (S.walkPerm⁻¹ ^ k) x.1 = (S.walkPerm ^ (Function.minimalPeriod S.walkPerm x.1 - k)) x.1 := by
  set L := Function.minimalPeriod S.walkPerm x.1
  have hadd : (S.walkPerm ^ k) ((S.walkPerm ^ (L - k)) x.1) = x.1 := by
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hk]
    exact S.walkPerm_pow_minimalPeriod x.1
  calc
    (S.walkPerm⁻¹ ^ k) x.1 = (S.walkPerm ^ k)⁻¹ ((S.walkPerm ^ k) ((S.walkPerm ^ (L - k)) x.1)) :=
      by rw [inv_pow, hadd]
    _ = (S.walkPerm ^ (L - k)) x.1 := by simp
private lemma glue_walkPerm_pow_outer_eq_sub (x : S.Outer) {k : ℕ}
    (hk : k ≤ Function.minimalPeriod S.walkPerm x.1) :
    S.glue ((S.walkPerm ^ k) x.1) =
      (S.walkPerm ^ (Function.minimalPeriod S.walkPerm x.1 - k)) x.1 := by
  rw [S.glue_walkPerm_pow_outer, S.walkPerm_inv_pow_outer_eq_sub x hk]
private lemma arc_walkPerm_pow_outer_eq_sub (x : S.Outer) {k : ℕ}
    (hk : k < Function.minimalPeriod S.walkPerm x.1) :
    S.arc ((S.walkPerm ^ k) x.1) =
      (S.walkPerm ^ (Function.minimalPeriod S.walkPerm x.1 - 1 - k)) x.1 := by
  have hsub : Function.minimalPeriod S.walkPerm x.1 - (k + 1) =
      Function.minimalPeriod S.walkPerm x.1 - 1 - k := by omega
  rw [S.arc_walkPerm_pow_outer, S.walkPerm_inv_pow_outer_eq_sub x (Nat.succ_le_of_lt hk), hsub]
private lemma glue_walkPerm_pow_eq_self_iff_of_lt (x : S.Outer) {k : ℕ}
    (hk : k < Function.minimalPeriod S.walkPerm x.1) :
    S.glue ((S.walkPerm ^ k) x.1) = (S.walkPerm ^ k) x.1 ↔
      k = 0 ∨ 2 * k = Function.minimalPeriod S.walkPerm x.1 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [x.2]
  · rw [S.glue_walkPerm_pow_outer_eq_sub x hk.le, S.walkPerm_pow_eq_iff_of_lt x.1 (by omega) hk]
    omega
private lemma arc_walkPerm_pow_eq_self_iff_of_lt (x : S.Outer) {k : ℕ}
    (hk : k < Function.minimalPeriod S.walkPerm x.1) :
    S.arc ((S.walkPerm ^ k) x.1) = (S.walkPerm ^ k) x.1 ↔
      2 * k + 1 = Function.minimalPeriod S.walkPerm x.1 := by
  rw [S.arc_walkPerm_pow_outer_eq_sub x hk, S.walkPerm_pow_eq_iff_of_lt x.1 (by omega) hk]; omega
/-- For odd `L = minimalPeriod S.walkPerm x.1`, `(S.walkPerm ^ (L / 2)) x.1` is `S.arc`-fixed. -/
theorem arc_walkPerm_half_period_of_odd (x : S.Outer)
    (hodd : Odd (Function.minimalPeriod S.walkPerm x.1)) :
    S.arc ((S.walkPerm ^ (Function.minimalPeriod S.walkPerm x.1 / 2)) x.1) =
      (S.walkPerm ^ (Function.minimalPeriod S.walkPerm x.1 / 2)) x.1 := by
  obtain ⟨m, hm⟩ := hodd; exact (S.arc_walkPerm_pow_eq_self_iff_of_lt x (by omega)).mpr (by omega)
end Basic

section HalfWeight
variable {V : Type*} [DecidableEq V] (S : TwoInvGluing V)
/-- Half-edge dot weight at `v`: `2 * S.dots v` if `S.arc v = v`, and `S.dots v` otherwise. -/
def halfWeight (v : V) : ℕ := if S.arc v = v then 2 * S.dots v else S.dots v
/-- Unfolding formula for `TwoInvGluing.halfWeight`. -/
theorem halfWeight_def (v : V) :
    S.halfWeight v = if S.arc v = v then 2 * S.dots v else S.dots v := by rfl
@[simp, grind =] theorem halfWeight_arc (v : V) : S.halfWeight (S.arc v) = S.halfWeight v := by
  have hfix : (S.arc (S.arc v) = S.arc v) ↔ (S.arc v = v) := by rw [S.arc_apply_arc, eq_comm]
  simp only [halfWeight, hfix, S.dots_arc]
/-- Over any `arc`-orbit `{v, S.arc v}`, `halfWeight` sums to `2 * S.dots v`. -/
theorem sum_halfWeight_pair (v : V) :
    ∑ u ∈ ({v, S.arc v} : Finset V), S.halfWeight u = 2 * S.dots v := by
  by_cases h : S.arc v = v
  · simp [halfWeight, h]
  · have h' : S.arc (S.arc v) ≠ S.arc v := by rw [S.arc_apply_arc]; exact Ne.symm h
    rw [Finset.sum_pair (Ne.symm h)]; simp only [halfWeight, h, h', ↓reduceIte, S.dots_arc]; omega
/-- On every `S.arc`-invariant finite vertex set `A`, the total `halfWeight` sum is even. -/
theorem even_sum_halfWeight {A : Finset V} (hA : ∀ v ∈ A, S.arc v ∈ A) :
    Even (∑ v ∈ A, S.halfWeight v) := by
  induction A using Finset.strongInduction with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hsub : ({x, S.arc x} : Finset V) ⊆ A := by
        simp [Finset.insert_subset_iff, hx, hA x hx]
      have hssub : A \ {x, S.arc x} ⊂ A :=
        ssubset_iff.mpr ⟨x, by simp, by simp [Finset.insert_subset_iff, hx, hA x hx]⟩
      have hinv : ∀ v ∈ A \ {x, S.arc x}, S.arc v ∈ A \ {x, S.arc x} := by
        intro v hv
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hv ⊢
        refine ⟨hA v hv.1, fun h1 ↦ hv.2.2 ?_, fun h2 ↦ hv.2.1 (S.arc.injective h2)⟩
        rw [← h1, S.arc_apply_arc]
      rw [← Finset.sum_sdiff hsub]
      exact (ih _ hssub hinv).add ⟨S.dots x, by rw [S.sum_halfWeight_pair]; omega⟩
/-- Total dot multiplicity on `A : Finset V`, defined as half the sum of `S.halfWeight` over `A`. -/
def arcDotSum (A : Finset V) : ℕ := (∑ v ∈ A, S.halfWeight v) / 2
/-- Unfolding formula for `TwoInvGluing.arcDotSum`. -/
theorem arcDotSum_def (A : Finset V) : S.arcDotSum A = (∑ v ∈ A, S.halfWeight v) / 2 := by rfl
@[simp, grind =] theorem arcDotSum_empty : S.arcDotSum ∅ = 0 := by simp [arcDotSum]
/-- Twice `S.arcDotSum A` recovers `∑ v ∈ A, S.halfWeight v` on any `S.arc`-invariant finset `A`. -/
theorem two_mul_arcDotSum {A : Finset V} (hA : ∀ v ∈ A, S.arc v ∈ A) :
    2 * S.arcDotSum A = ∑ v ∈ A, S.halfWeight v := by
  obtain ⟨k, hk⟩ := S.even_sum_halfWeight hA; rw [arcDotSum_def, hk]; omega
/-- Exact additivity of `arcDotSum` across disjoint `S.arc`-invariant finsets. -/
theorem arcDotSum_union {A B : Finset V} (hAB : Disjoint A B) (hA : ∀ v ∈ A, S.arc v ∈ A)
    (hB : ∀ v ∈ B, S.arc v ∈ B) : S.arcDotSum (A ∪ B) = S.arcDotSum A + S.arcDotSum B := by
  have hAB_inv : ∀ v ∈ A ∪ B, S.arc v ∈ A ∪ B := fun v hv ↦
    (Finset.mem_union.mp hv).elim (fun h ↦ Finset.mem_union_left _ (hA v h))
      (fun h ↦ Finset.mem_union_right _ (hB v h))
  have hsum := S.two_mul_arcDotSum hAB_inv
  rw [Finset.sum_union hAB, ← S.two_mul_arcDotSum hA, ← S.two_mul_arcDotSum hB] at hsum; omega
/-- Exact additivity of `arcDotSum` across pairwise-disjoint `S.arc`-invariant finsets. -/
theorem arcDotSum_biUnion {ι : Type*} {I : Finset ι} {f : ι → Finset V}
    (hdisj : (I : Set ι).PairwiseDisjoint f) (hf : ∀ i ∈ I, ∀ v ∈ f i, S.arc v ∈ f i) :
    S.arcDotSum (I.biUnion f) = ∑ i ∈ I, S.arcDotSum (f i) := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert a I ha ih =>
    have hdisjI : (I : Set ι).PairwiseDisjoint f := hdisj.subset (Finset.subset_insert a I)
    have hdisja : Disjoint (f a) (I.biUnion f) := Finset.disjoint_left.mpr fun v hva hvI ↦ by
      obtain ⟨b, hb, hvb⟩ := Finset.mem_biUnion.mp hvI
      exact Finset.disjoint_left.mp (hdisj (Finset.mem_insert_self a I)
        (Finset.mem_insert_of_mem hb) fun hab ↦ ha (hab ▸ hb)) hva hvb
    have hinvI : ∀ v ∈ I.biUnion f, S.arc v ∈ I.biUnion f := fun v hv ↦
      let ⟨b, hb, hvb⟩ := Finset.mem_biUnion.mp hv
      Finset.mem_biUnion.mpr ⟨b, hb, hf b (Finset.mem_insert_of_mem hb) v hvb⟩
    rw [Finset.biUnion_insert, S.arcDotSum_union hdisja (hf a (Finset.mem_insert_self a I)) hinvI,
      Finset.sum_insert ha, ih hdisjI fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]
/-- On a single `arc`-orbit `{v, S.arc v}`, `S.arcDotSum` recovers `S.dots v`. -/
@[simp, grind =] theorem arcDotSum_pair (v : V) : S.arcDotSum {v, S.arc v} = S.dots v := by
  rw [arcDotSum_def, S.sum_halfWeight_pair]; omega
end HalfWeight

/-! ### 2. Boundary involution on `[Finite V]` and finite component invariants -/

section FiniteOrbit
variable {V : Type*} [Finite V] (S : TwoInvGluing V)
/-- On a finite vertex type, every vertex has positive `walkPerm` minimal period. -/
theorem minimalPeriod_walkPerm_pos (v : V) : 0 < Function.minimalPeriod S.walkPerm v :=
  Function.minimalPeriod_pos_of_mem_periodicPts (S.walkPerm.injective.mem_periodicPts v)
/-- For even `L = minimalPeriod S.walkPerm x.1`, `(S.walkPerm ^ (L / 2)) x.1` is `S.glue`-fixed. -/
theorem glue_walkPerm_half_period_of_even (x : S.Outer)
    (heven : Even (Function.minimalPeriod S.walkPerm x.1)) :
    S.glue ((S.walkPerm ^ (Function.minimalPeriod S.walkPerm x.1 / 2)) x.1) =
      (S.walkPerm ^ (Function.minimalPeriod S.walkPerm x.1 / 2)) x.1 := by
  have hLpos : 0 < Function.minimalPeriod S.walkPerm x.1 := S.minimalPeriod_walkPerm_pos x.1
  obtain ⟨m, hm⟩ := heven
  exact (S.glue_walkPerm_pow_eq_self_iff_of_lt x (by omega)).mpr (Or.inr (by omega))
/-- For even `L = minimalPeriod S.walkPerm x.1`, `(S.walkPerm ^ (L / 2)) x.1 ≠ x.1`. -/
theorem walkPerm_half_period_ne_self_of_even (x : S.Outer)
    (heven : Even (Function.minimalPeriod S.walkPerm x.1)) :
    (S.walkPerm ^ (Function.minimalPeriod S.walkPerm x.1 / 2)) x.1 ≠ x.1 := by
  have hLpos : 0 < Function.minimalPeriod S.walkPerm x.1 := S.minimalPeriod_walkPerm_pos x.1
  obtain ⟨m, hm⟩ := heven
  have h := S.walkPerm_pow_eq_iff_of_lt x.1
    (i := Function.minimalPeriod S.walkPerm x.1 / 2) (j := 0) (by omega) hLpos
  simpa [show Function.minimalPeriod S.walkPerm x.1 / 2 ≠ 0 by omega] using h
/-- **Induced boundary arc involution** on `S.Outer`, sending even-period `x` to midpoint
`(S.walkPerm ^ (L / 2)) x.1` and fixing odd-period `x`. -/
@[expose] noncomputable def inducedArc : Equiv.Perm S.Outer :=
  Function.Involutive.toPerm
    (fun x : S.Outer ↦
      ⟨if Even (Function.minimalPeriod S.walkPerm x.1) then
          (S.walkPerm ^ (Function.minimalPeriod S.walkPerm x.1 / 2)) x.1
        else x.1, by
        split_ifs with heven
        · exact S.glue_walkPerm_half_period_of_even x heven
        · exact x.2⟩)
    fun x ↦ by
      apply Subtype.ext; dsimp only
      by_cases heven : Even (Function.minimalPeriod S.walkPerm x.1)
      · have hper : Function.minimalPeriod S.walkPerm
            ((S.walkPerm ^ (Function.minimalPeriod S.walkPerm x.1 / 2)) x.1) =
            Function.minimalPeriod S.walkPerm x.1 := by
          rw [← Equiv.Perm.iterate_eq_pow]
          exact Function.minimalPeriod_apply_iterate
            (S.walkPerm.injective.mem_periodicPts x.1) _
        simp only [heven, ↓reduceIte, hper, ← Equiv.Perm.mul_apply, ← pow_add]
        obtain ⟨m, hm⟩ := heven
        have hsum : Function.minimalPeriod S.walkPerm x.1 / 2 +
            Function.minimalPeriod S.walkPerm x.1 / 2 =
            Function.minimalPeriod S.walkPerm x.1 := by omega
        rw [hsum]; exact S.walkPerm_pow_minimalPeriod x.1
      · simp [heven]
/-- Explicit underlying-vertex formula for `TwoInvGluing.inducedArc`. -/
theorem coe_inducedArc_apply (x : S.Outer) : (S.inducedArc x).1 =
      if Even (Function.minimalPeriod S.walkPerm x.1) then
        (S.walkPerm ^ (Function.minimalPeriod S.walkPerm x.1 / 2)) x.1
      else x.1 := by rfl
/-- The induced boundary permutation `S.inducedArc` is involutive. -/
theorem inducedArc_involutive : Function.Involutive S.inducedArc := fun x ↦ S.inducedArc.left_inv x
@[simp, grind =] theorem inducedArc_apply_inducedArc (x : S.Outer) :
    S.inducedArc (S.inducedArc x) = x := S.inducedArc_involutive x
/-- Every outer vertex `x` lies in the same connected component as `S.inducedArc x`. -/
@[simp] theorem mk_compSetoid_inducedArc (x : S.Outer) :
    Quotient.mk S.compSetoid (S.inducedArc x).1 = Quotient.mk S.compSetoid x.1 := by
  rw [S.coe_inducedArc_apply]; split_ifs; exacts [S.mk_compSetoid_walkPerm_pow _ x.1, rfl]
private lemma compSetoid_iff_exists_lt_minimalPeriod {x y : V} : S.compSetoid x y ↔
      ∃ k < Function.minimalPeriod S.walkPerm x,
        y = (S.walkPerm ^ k) x ∨ y = S.arc ((S.walkPerm ^ k) x) := by
  rw [S.compSetoid_rel_iff_reflTransGen]
  set L := Function.minimalPeriod S.walkPerm x
  have hLpos : 0 < L := S.minimalPeriod_walkPerm_pos x
  have hbound : ∀ {w : V} (n : ℕ), (w = (S.walkPerm ^ n) x ∨ w = S.arc ((S.walkPerm ^ n) x)) →
      ∃ k < L, w = (S.walkPerm ^ k) x ∨ w = S.arc ((S.walkPerm ^ k) x) :=
    fun n hn ↦ ⟨n % L, Nat.mod_lt n hLpos, by rwa [S.walkPerm_pow_mod_minimalPeriod]⟩
  refine ⟨fun hxy ↦ ?_, ?_⟩
  · induction hxy with
    | refl => exact hbound 0 (Or.inl rfl)
    | @tail u v _ huv ih =>
      obtain ⟨k, _, rfl | rfl⟩ := ih <;> rcases huv with rfl | rfl
      · exact hbound k (Or.inr rfl)
      · have hstep : (S.walkPerm ^ (k + L - 1 + 1)) x = (S.walkPerm ^ k) x := by
          rw [Nat.sub_add_cancel (by omega), pow_add, Equiv.Perm.mul_apply,
            S.walkPerm_pow_minimalPeriod]
        have hglue : S.glue ((S.walkPerm ^ k) x) = S.arc ((S.walkPerm ^ (k + L - 1)) x) := by
          rw [← hstep, pow_succ', Equiv.Perm.mul_apply, walkPerm_apply, glue_apply_glue]
        exact hbound (k + L - 1) (Or.inr hglue)
      · rw [arc_apply_arc]; exact hbound k (Or.inl rfl)
      · exact hbound (k + 1) (Or.inl (by rw [pow_succ', Equiv.Perm.mul_apply, walkPerm_apply]))
  · rintro ⟨k, _, rfl | rfl⟩
    exacts [S.reflTransGen_walkPerm_pow k x, (S.reflTransGen_walkPerm_pow k x).tail (S.adj_arc _)]
/-- Two outer boundary vertices share a component of `S` iff equal or paired by `S.inducedArc`. -/
theorem mk_compSetoid_outer_eq_iff (x y : S.Outer) :
    Quotient.mk S.compSetoid x.1 = Quotient.mk S.compSetoid y.1 ↔ y = x ∨ y = S.inducedArc x := by
  refine ⟨fun hxy ↦ ?_, ?_⟩
  · obtain ⟨k, hk, hky⟩ := S.compSetoid_iff_exists_lt_minimalPeriod.mp (Quotient.exact hxy)
    have hpow : ∃ m < Function.minimalPeriod S.walkPerm x.1, (S.walkPerm ^ m) x.1 = y.1 := by
      rcases hky with hy | hy
      · exact ⟨k, hk, hy.symm⟩
      · exact ⟨_, by omega, (S.arc_walkPerm_pow_outer_eq_sub x hk).symm.trans hy.symm⟩
    obtain ⟨m, hm, hmy⟩ := hpow
    have hgm : S.glue ((S.walkPerm ^ m) x.1) = (S.walkPerm ^ m) x.1 := by rw [hmy, y.2]
    rcases (S.glue_walkPerm_pow_eq_self_iff_of_lt x hm).mp hgm with rfl | hm2
    · exact Or.inl (Subtype.ext hmy.symm)
    · have heven : Even (Function.minimalPeriod S.walkPerm x.1) := ⟨m, by omega⟩
      refine Or.inr (Subtype.ext ?_)
      rw [← hmy, S.coe_inducedArc_apply]; simp only [heven, ↓reduceIte]; congr 2; omega
  · rintro (rfl | rfl); exacts [rfl, (S.mk_compSetoid_inducedArc x).symm]
/-- When `S.glue = 1`, `S.inducedArc` acts as `S.arc` on every outer boundary vertex. -/
theorem coe_inducedArc_of_glue_eq_one (hglue : S.glue = 1) (x : S.Outer) :
    (S.inducedArc x).1 = S.arc x.1 := by
  have hwalk : ∀ v, S.walkPerm v = S.arc v := fun v ↦ by simp [walkPerm, hglue]
  have hw : (S.walkPerm : V → V) = S.arc := funext hwalk
  by_cases hfix : S.arc x.1 = x.1
  · have hper : Function.minimalPeriod S.walkPerm x.1 = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.mpr (by rw [Function.IsFixedPt, hwalk, hfix])
    simp [S.coe_inducedArc_apply, hper, Nat.not_even_one, hfix]
  · have h2 : Function.IsPeriodicPt S.walkPerm 2 x.1 := by
      simp [Function.IsPeriodicPt, Function.IsFixedPt, hw]
    have hle : Function.minimalPeriod S.walkPerm x.1 ≤ 2 := h2.minimalPeriod_le (by omega)
    have hpos : 0 < Function.minimalPeriod S.walkPerm x.1 := S.minimalPeriod_walkPerm_pos x.1
    have hne1 : Function.minimalPeriod S.walkPerm x.1 ≠ 1 := by
      rw [ne_eq, Function.minimalPeriod_eq_one_iff_isFixedPt, Function.IsFixedPt, hwalk]; exact hfix
    have hper : Function.minimalPeriod S.walkPerm x.1 = 2 := by omega
    rw [S.coe_inducedArc_apply, hper]; simp [hwalk]
end FiniteOrbit

section FintypeComponents
variable {V : Type*} [Fintype V] (S : TwoInvGluing V)
/-- `S.compSetoid x y` holds iff `y` is in the dihedral `walkPerm`-orbit of length `< card V`. -/
theorem compSetoid_rel_iff_exists_walkPerm_pow {x y : V} : S.compSetoid x y ↔
      ∃ k < Fintype.card V, y = (S.walkPerm ^ k) x ∨ y = S.arc ((S.walkPerm ^ k) x) := by
  rw [S.compSetoid_iff_exists_lt_minimalPeriod]
  refine ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk.trans_le Function.minimalPeriod_le_card, h⟩, fun ⟨k, _, h⟩ ↦
    ⟨k % Function.minimalPeriod S.walkPerm x, Nat.mod_lt _ (S.minimalPeriod_walkPerm_pos x), ?_⟩⟩
  rwa [S.walkPerm_pow_mod_minimalPeriod]
end FintypeComponents

section ComponentInvariants
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- Decidability of `S.compSetoid.r` on a finite vertex type with decidable equality. -/
instance instDecidableRelCompSetoidR (S : TwoInvGluing V) : DecidableRel S.compSetoid.r := fun x y ↦
  decidable_of_iff
    (∃ k ∈ Finset.range (Fintype.card V), y = (S.walkPerm ^ k) x ∨ y = S.arc ((S.walkPerm ^ k) x))
    (by simp [Finset.mem_range, ← S.compSetoid_rel_iff_exists_walkPerm_pow])
/-- Decidable equality on connected components `S.Comp`. -/
instance instDecidableEqComp (S : TwoInvGluing V) : DecidableEq S.Comp :=
  @Quotient.decidableEq V S.compSetoid (instDecidableRelCompSetoidR S)
/-- Fintype structure on connected components `S.Comp`. -/
instance instFintypeComp (S : TwoInvGluing V) : Fintype S.Comp :=
  Fintype.ofSurjective (Quotient.mk S.compSetoid) Quotient.mk_surjective
variable (S : TwoInvGluing V)
/-- The finite set of vertices belonging to a connected component `c : S.Comp`. -/
def compFinset (c : S.Comp) : Finset V :=
  @Finset.filter V (fun v ↦ Quotient.mk S.compSetoid v = c)
    (fun v ↦ instDecidableEqComp S (Quotient.mk S.compSetoid v) c) Finset.univ
/-- Unfolding formula for `TwoInvGluing.compFinset`. -/
theorem compFinset_def (c : S.Comp) :
    S.compFinset c = @Finset.filter V (fun v ↦ Quotient.mk S.compSetoid v = c)
      (fun v ↦ instDecidableEqComp S (Quotient.mk S.compSetoid v) c) Finset.univ := by rfl
@[simp, grind =] theorem mem_compFinset {c : S.Comp} {v : V} :
    v ∈ S.compFinset c ↔ Quotient.mk S.compSetoid v = c := by simp [compFinset]
/-- Every vertex `v` belongs to the vertex finset of its own component class. -/
theorem mem_compFinset_mk (v : V) : v ∈ S.compFinset (Quotient.mk S.compSetoid v) := by simp
/-- Every connected component `c : S.Comp` has a nonempty vertex finset. -/
theorem compFinset_nonempty (c : S.Comp) : (S.compFinset c).Nonempty :=
  Quotient.inductionOn c fun v ↦ ⟨v, S.mem_compFinset_mk v⟩
/-- Each component vertex set `S.compFinset c` is closed under `S.arc`. -/
theorem arc_mem_compFinset {c : S.Comp} {v : V} (hv : v ∈ S.compFinset c) :
    S.arc v ∈ S.compFinset c := by simpa using hv
/-- Each component vertex set `S.compFinset c` is closed under `S.glue`. -/
theorem glue_mem_compFinset {c : S.Comp} {v : V} (hv : v ∈ S.compFinset c) :
    S.glue v ∈ S.compFinset c := by simpa using hv
/-- Distinct connected components have disjoint vertex finsets. -/
theorem disjoint_compFinset {c₁ c₂ : S.Comp} (h : c₁ ≠ c₂) :
    Disjoint (S.compFinset c₁) (S.compFinset c₂) :=
  Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦
    h ((S.mem_compFinset.mp hv₁).symm.trans (S.mem_compFinset.mp hv₂))
/-- For `x : S.Outer`, the `S.walkPerm`-orbit of `x.1` equals `S.compFinset ⟦x.1⟧`. -/
theorem compFinset_mk_outer (x : S.Outer) : S.compFinset (Quotient.mk S.compSetoid x.1) =
      (Finset.range (Function.minimalPeriod S.walkPerm x.1)).image
        (fun k ↦ (S.walkPerm ^ k) x.1) := by
  ext v; simp only [mem_compFinset, Finset.mem_image, Finset.mem_range]
  refine ⟨fun hv ↦ ?_, fun ⟨k, _, h⟩ ↦ h ▸ S.mk_compSetoid_walkPerm_pow k x.1⟩
  obtain ⟨k, hk, rfl | rfl⟩ :=
    S.compSetoid_iff_exists_lt_minimalPeriod.mp (Quotient.exact hv.symm)
  · exact ⟨k, hk, rfl⟩
  · exact ⟨_, by omega, (S.arc_walkPerm_pow_outer_eq_sub x hk).symm⟩
/-- Membership in `S.compFinset ⟦x.1⟧` for `x : S.Outer` via `walkPerm` powers. -/
theorem mem_compFinset_mk_outer_iff (x : S.Outer) {v : V} :
    v ∈ S.compFinset (Quotient.mk S.compSetoid x.1) ↔
      ∃ k < Function.minimalPeriod S.walkPerm x.1, (S.walkPerm ^ k) x.1 = v := by
  rw [S.compFinset_mk_outer]; simp
/-- Any `S.glue`-fixed vertex in `S.compFinset ⟦x.1⟧` is `x.1` or `(S.walkPerm ^ (L / 2)) x.1`. -/
theorem eq_or_eq_walkPerm_half_period (x : S.Outer) {v : V}
    (hv : v ∈ S.compFinset (Quotient.mk S.compSetoid x.1)) (hg : S.glue v = v) :
    v = x.1 ∨ v = (S.walkPerm ^ (Function.minimalPeriod S.walkPerm x.1 / 2)) x.1 := by
  obtain ⟨k, hk, rfl⟩ := (S.mem_compFinset_mk_outer_iff x).mp hv
  rcases (S.glue_walkPerm_pow_eq_self_iff_of_lt x hk).mp hg with rfl | hk2
  exacts [Or.inl rfl, Or.inr (by congr 2; omega)]
/-- For odd `L = minimalPeriod S.walkPerm x.1`, `x.1` is the unique outer vertex in `⟦x.1⟧`. -/
theorem eq_self_of_mem_compFinset_of_odd (x : S.Outer)
    (hodd : Odd (Function.minimalPeriod S.walkPerm x.1)) {v : V}
    (hv : v ∈ S.compFinset (Quotient.mk S.compSetoid x.1)) (hg : S.glue v = v) : v = x.1 := by
  obtain ⟨k, hk, rfl⟩ := (S.mem_compFinset_mk_outer_iff x).mp hv
  rcases (S.glue_walkPerm_pow_eq_self_iff_of_lt x hk).mp hg with rfl | hk2
  · rfl
  · obtain ⟨m, hm⟩ := hodd; omega
/-- Any `S.arc`-fixed vertex in `S.compFinset ⟦x.1⟧` equals `(S.walkPerm ^ (L / 2)) x.1`. -/
theorem eq_walkPerm_half_period_of_arc_eq (x : S.Outer) {v : V}
    (hv : v ∈ S.compFinset (Quotient.mk S.compSetoid x.1)) (harc : S.arc v = v) :
    v = (S.walkPerm ^ (Function.minimalPeriod S.walkPerm x.1 / 2)) x.1 := by
  obtain ⟨k, hk, rfl⟩ := (S.mem_compFinset_mk_outer_iff x).mp hv
  have hk2 := (S.arc_walkPerm_pow_eq_self_iff_of_lt x hk).mp harc; congr 2; omega
/-- Total dot multiplicity on a connected component `c : S.Comp`. -/
def compDots (c : S.Comp) : ℕ := S.arcDotSum (S.compFinset c)
/-- Unfolding formula for `TwoInvGluing.compDots`. -/
theorem compDots_def (c : S.Comp) : S.compDots c = S.arcDotSum (S.compFinset c) := by rfl
/-- Twice `S.compDots c` equals the sum of `S.halfWeight` over `S.compFinset c`. -/
theorem two_mul_compDots (c : S.Comp) : 2 * S.compDots c = ∑ v ∈ S.compFinset c, S.halfWeight v :=
  S.two_mul_arcDotSum fun _ hv ↦ S.arc_mem_compFinset hv
/-- Predicate that component `c` meets the outer boundary (`∃ v ∈ S.compFinset c, S.glue v = v`). -/
def hasOuter (c : S.Comp) : Prop := ∃ v ∈ S.compFinset c, S.glue v = v
/-- Unfolding characterization of `TwoInvGluing.hasOuter`. -/
theorem hasOuter_def (c : S.Comp) : S.hasOuter c ↔ ∃ v ∈ S.compFinset c, S.glue v = v := by rfl
/-- Decidability of `S.hasOuter`. -/
instance instDecidablePredHasOuter : DecidablePred S.hasOuter := fun c ↦
  inferInstanceAs (Decidable (∃ v ∈ S.compFinset c, S.glue v = v))
@[simp] theorem hasOuter_mk_outer (x : S.Outer) : S.hasOuter (Quotient.mk S.compSetoid x.1) :=
  ⟨x.1, S.mem_compFinset_mk x.1, x.2⟩
/-- Predicate that component `c` contains an inner `arc`-fixed endpoint. -/
def hasInner (c : S.Comp) : Prop := ∃ v ∈ S.compFinset c, S.arc v = v
/-- Unfolding characterization of `TwoInvGluing.hasInner`. -/
theorem hasInner_def (c : S.Comp) : S.hasInner c ↔ ∃ v ∈ S.compFinset c, S.arc v = v := by rfl
/-- Decidability of `S.hasInner`. -/
instance instDecidablePredHasInner : DecidablePred S.hasInner := fun c ↦
  inferInstanceAs (Decidable (∃ v ∈ S.compFinset c, S.arc v = v))
/-- When `L = Function.minimalPeriod S.walkPerm x.1` is even, `⟦x.1⟧` has no inner point. -/
theorem not_hasInner_mk_outer_of_even (x : S.Outer)
    (heven : Even (Function.minimalPeriod S.walkPerm x.1)) :
    ¬ S.hasInner (Quotient.mk S.compSetoid x.1) := by
  rintro ⟨v, hv, harc⟩; obtain ⟨k, hk, rfl⟩ := (S.mem_compFinset_mk_outer_iff x).mp hv
  have hodd := (S.arc_walkPerm_pow_eq_self_iff_of_lt x hk).mp harc
  obtain ⟨m, hm⟩ := heven; omega
/-- When `L = Function.minimalPeriod S.walkPerm x.1` is odd, `⟦x.1⟧` has an inner point. -/
theorem hasInner_mk_outer_of_odd (x : S.Outer)
    (hodd : Odd (Function.minimalPeriod S.walkPerm x.1)) :
    S.hasInner (Quotient.mk S.compSetoid x.1) := by
  have hlt : Function.minimalPeriod S.walkPerm x.1 / 2 <
      Function.minimalPeriod S.walkPerm x.1 := by obtain ⟨m, hm⟩ := hodd; omega
  exact ⟨(S.walkPerm ^ (Function.minimalPeriod S.walkPerm x.1 / 2)) x.1,
    (S.mem_compFinset_mk_outer_iff x).mpr ⟨_, hlt, rfl⟩, S.arc_walkPerm_half_period_of_odd x hodd⟩
/-- An outer vertex `x : S.Outer` is fixed by `S.inducedArc` iff `⟦x.1⟧` has an inner point. -/
theorem inducedArc_eq_self_iff (x : S.Outer) :
    S.inducedArc x = x ↔ S.hasInner (Quotient.mk S.compSetoid x.1) := by
  by_cases heven : Even (Function.minimalPeriod S.walkPerm x.1)
  · refine ⟨fun h ↦ False.elim ?_, fun h ↦ False.elim (S.not_hasInner_mk_outer_of_even x heven h)⟩
    have hval : (S.inducedArc x).1 = x.1 := congrArg Subtype.val h
    simp only [S.coe_inducedArc_apply, heven, ↓reduceIte] at hval
    exact S.walkPerm_half_period_ne_self_of_even x heven hval
  · refine ⟨fun _ ↦ S.hasInner_mk_outer_of_odd x (Nat.not_even_iff_odd.mp heven),
      fun _ ↦ Subtype.ext (by simp [S.coe_inducedArc_apply, heven])⟩
/-- Induced dot multiplicity on `S.Outer`, equal to `S.compDots` of its connected component. -/
def inducedDots (x : S.Outer) : ℕ := S.compDots (Quotient.mk S.compSetoid x.1)
/-- Unfolding formula for `TwoInvGluing.inducedDots`. -/
theorem inducedDots_def (x : S.Outer) :
    S.inducedDots x = S.compDots (Quotient.mk S.compSetoid x.1) := by rfl
/-- Paired outer endpoints carry equal `inducedDots` weight. -/
@[simp, grind =] theorem inducedDots_inducedArc (x : S.Outer) :
    S.inducedDots (S.inducedArc x) = S.inducedDots x := by
  rw [inducedDots, inducedDots, S.mk_compSetoid_inducedArc]
/-- Component `c` is a **closed interval** if it has no outer point and at least one inner point. -/
def isClosedInterval (c : S.Comp) : Prop := ¬ S.hasOuter c ∧ S.hasInner c
/-- Unfolding characterization of `TwoInvGluing.isClosedInterval`. -/
theorem isClosedInterval_def (c : S.Comp) :
    S.isClosedInterval c ↔ ¬ S.hasOuter c ∧ S.hasInner c := by rfl
/-- Decidability of `S.isClosedInterval`. -/
instance instDecidablePredIsClosedInterval : DecidablePred S.isClosedInterval := fun c ↦
  inferInstanceAs (Decidable (¬ S.hasOuter c ∧ S.hasInner c))
/-- Component `c` is a **closed circle** if it has neither outer nor inner fixed points. -/
def isClosedCircle (c : S.Comp) : Prop := ¬ S.hasOuter c ∧ ¬ S.hasInner c
/-- Unfolding characterization of `TwoInvGluing.isClosedCircle`. -/
theorem isClosedCircle_def (c : S.Comp) :
    S.isClosedCircle c ↔ ¬ S.hasOuter c ∧ ¬ S.hasInner c := by rfl
/-- Decidability of `S.isClosedCircle`. -/
instance instDecidablePredIsClosedCircle : DecidablePred S.isClosedCircle := fun c ↦
  inferInstanceAs (Decidable (¬ S.hasOuter c ∧ ¬ S.hasInner c))
private lemma finsupp_sum_apply {α : Type*} (s : Finset α) (f : α → ℕ →₀ ℕ) (d : ℕ) :
    (∑ a ∈ s, f a) d = ∑ a ∈ s, f a d := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
/-- Dot-multiplicity histogram of newly formed closed intervals in `S`. -/
noncomputable def newIntervals : ℕ →₀ ℕ :=
  ∑ c ∈ Finset.univ.filter S.isClosedInterval, Finsupp.single (S.compDots c) 1
/-- Unfolding formula for `TwoInvGluing.newIntervals`. -/
theorem newIntervals_def : S.newIntervals =
      ∑ c ∈ Finset.univ.filter S.isClosedInterval, Finsupp.single (S.compDots c) 1 := by rfl
@[simp, grind =] theorem newIntervals_apply (d : ℕ) :
    S.newIntervals d = #{c : S.Comp | S.isClosedInterval c ∧ S.compDots c = d} := by
  rw [newIntervals, finsupp_sum_apply]; simp [Finsupp.single_apply, Finset.filter_filter]
/-- Dot-multiplicity histogram of newly formed closed circles in `S`. -/
noncomputable def newCircles : ℕ →₀ ℕ :=
  ∑ c ∈ Finset.univ.filter S.isClosedCircle, Finsupp.single (S.compDots c) 1
/-- Unfolding formula for `TwoInvGluing.newCircles`. -/
theorem newCircles_def : S.newCircles =
      ∑ c ∈ Finset.univ.filter S.isClosedCircle, Finsupp.single (S.compDots c) 1 := by rfl
@[simp, grind =] theorem newCircles_apply (d : ℕ) :
    S.newCircles d = #{c : S.Comp | S.isClosedCircle c ∧ S.compDots c = d} := by
  rw [newCircles, finsupp_sum_apply]; simp [Finsupp.single_apply, Finset.filter_filter]
end ComponentInvariants

/-! ### 3. Equivariant transport, disjoint sum, and identity tail -/
private lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (φ : α ≃ β)
    {P₁ : α → Prop} {P₂ : β → Prop} [DecidablePred P₁] [DecidablePred P₂]
    (hP : ∀ a, P₂ (φ a) ↔ P₁ a) : #{a : α | P₁ a} = #{b : β | P₂ b} :=
  Finset.card_bij (fun a _ ↦ φ a)
    (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP a).mpr (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h ↦ φ.injective h)
    fun b hb ↦ ⟨φ.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hP (φ.symm b)).mp (by rw [φ.apply_symm_apply]; exact (Finset.mem_filter.mp hb).2)⟩,
      φ.apply_symm_apply b⟩

section EquivariantTransport
variable {V₁ V₂ : Type*} {S₁ : TwoInvGluing V₁} {S₂ : TwoInvGluing V₂}
/-- Transport of outer boundary points along a bijection `e : V₁ ≃ V₂` intertwining `glue`. -/
@[expose] def outerMap (e : V₁ ≃ V₂) (hglue : ∀ v, S₂.glue (e v) = e (S₁.glue v)) :
    S₁.Outer ≃ S₂.Outer where
  toFun x := ⟨e x.1, by rw [hglue, x.2]⟩
  invFun y := ⟨e.symm y.1, e.injective (by
    rw [e.apply_symm_apply, ← hglue, e.apply_symm_apply, y.2])⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
@[simp, grind =] theorem coe_outerMap_apply (e : V₁ ≃ V₂)
    (hglue : ∀ v, S₂.glue (e v) = e (S₁.glue v)) (x : S₁.Outer) :
    (outerMap e hglue x).1 = e x.1 := rfl
@[simp, grind =] theorem coe_outerMap_symm_apply (e : V₁ ≃ V₂)
    (hglue : ∀ v, S₂.glue (e v) = e (S₁.glue v)) (y : S₂.Outer) :
    ((outerMap e hglue).symm y).1 = e.symm y.1 := rfl
/-- Intertwining `arc` and `glue` along `e : V₁ ≃ V₂` preserves `compSetoid`. -/
theorem compSetoid_equiv_iff (e : V₁ ≃ V₂) (harc : ∀ v, S₂.arc (e v) = e (S₁.arc v))
    (hglue : ∀ v, S₂.glue (e v) = e (S₁.glue v)) {x y : V₁} :
    S₂.compSetoid (e x) (e y) ↔ S₁.compSetoid x y := by
  have hadj : ∀ {a b : V₁}, S₂.Adj (e a) (e b) ↔ S₁.Adj a b := fun {a b} ↦ by
    simp [Adj, harc, hglue, e.injective.eq_iff]
  rw [S₁.compSetoid_rel_iff_reflTransGen, S₂.compSetoid_rel_iff_reflTransGen]
  refine ⟨fun h ↦ ?_, fun h ↦ h.lift e fun _ _ huv ↦ hadj.mpr huv⟩
  have h' : Relation.ReflTransGen S₁.Adj (e.symm (e x)) (e.symm (e y)) :=
    h.lift e.symm fun u v huv ↦ hadj.mp (by simpa using huv)
  simpa using h'
/-- Equivalence on connected components induced by `e : V₁ ≃ V₂` intertwining `arc` and `glue`. -/
def compMap (e : V₁ ≃ V₂) (harc : ∀ v, S₂.arc (e v) = e (S₁.arc v))
    (hglue : ∀ v, S₂.glue (e v) = e (S₁.glue v)) : S₁.Comp ≃ S₂.Comp where
  toFun := Quotient.map' e fun _ _ h ↦ (compSetoid_equiv_iff e harc hglue).mpr h
  invFun := Quotient.map' e.symm fun _ _ h ↦
    (compSetoid_equiv_iff e harc hglue).mp (by simpa using h)
  left_inv := Quotient.ind fun x ↦ Quotient.sound (by simp [S₁.compSetoid.refl x])
  right_inv := Quotient.ind fun y ↦ Quotient.sound (by simp [S₂.compSetoid.refl y])
@[simp, grind =] theorem compMap_mk (e : V₁ ≃ V₂) (harc : ∀ v, S₂.arc (e v) = e (S₁.arc v))
    (hglue : ∀ v, S₂.glue (e v) = e (S₁.glue v)) (v : V₁) :
    compMap e harc hglue (Quotient.mk S₁.compSetoid v) = Quotient.mk S₂.compSetoid (e v) := by rfl
private lemma walkPerm_pow_equiv (e : V₁ ≃ V₂) (harc : ∀ v, S₂.arc (e v) = e (S₁.arc v))
    (hglue : ∀ v, S₂.glue (e v) = e (S₁.glue v)) (k : ℕ) (v : V₁) :
    (S₂.walkPerm ^ k) (e v) = e ((S₁.walkPerm ^ k) v) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih,
      walkPerm_apply, walkPerm_apply, harc, hglue]
private lemma minimalPeriod_walkPerm_equiv (e : V₁ ≃ V₂)
    (harc : ∀ v, S₂.arc (e v) = e (S₁.arc v)) (hglue : ∀ v, S₂.glue (e v) = e (S₁.glue v))
    (v : V₁) : Function.minimalPeriod S₂.walkPerm (e v) = Function.minimalPeriod S₁.walkPerm v :=
  Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun n ↦ by
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow,
      walkPerm_pow_equiv e harc hglue, e.injective.eq_iff]
/-- Pushforward of `S : TwoInvGluing V₁` along a bijection `e : V₁ ≃ V₂`. -/
def congr (S : TwoInvGluing V₁) (e : V₁ ≃ V₂) : TwoInvGluing V₂ where
  arc := e.permCongr S.arc
  arc_involutive v := by simp [Equiv.permCongr_apply]
  glue := e.permCongr S.glue
  glue_involutive v := by simp [Equiv.permCongr_apply]
  dots v := S.dots (e.symm v)
  dots_arc v := by simp [Equiv.permCongr_apply]
/-- Equivariant transport of `inducedArc` along an intertwining bijection `e : V₁ ≃ V₂`. -/
theorem inducedArc_outerMap [Finite V₁] [Finite V₂] (e : V₁ ≃ V₂)
    (harc : ∀ v, S₂.arc (e v) = e (S₁.arc v)) (hglue : ∀ v, S₂.glue (e v) = e (S₁.glue v))
    (x : S₁.Outer) : S₂.inducedArc (outerMap e hglue x) = outerMap e hglue (S₁.inducedArc x) := by
  apply Subtype.ext
  rw [coe_outerMap_apply, S₂.coe_inducedArc_apply, S₁.coe_inducedArc_apply, coe_outerMap_apply,
    minimalPeriod_walkPerm_equiv e harc hglue]
  split_ifs; exacts [walkPerm_pow_equiv e harc hglue _ x.1, rfl]
variable [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
private lemma compFinset_compMap (e : V₁ ≃ V₂) (harc : ∀ v, S₂.arc (e v) = e (S₁.arc v))
    (hglue : ∀ v, S₂.glue (e v) = e (S₁.glue v)) (c : S₁.Comp) :
    S₂.compFinset (compMap e harc hglue c) = (S₁.compFinset c).map e.toEmbedding := by
  ext w; simp only [mem_compFinset, Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨fun hw ↦ ⟨e.symm w, (compMap e harc hglue).injective ?_, e.apply_symm_apply w⟩, ?_⟩
  · rw [compMap_mk, e.apply_symm_apply, hw]
  · rintro ⟨v, rfl, rfl⟩; rfl
private lemma compDots_compMap (e : V₁ ≃ V₂) (harc : ∀ v, S₂.arc (e v) = e (S₁.arc v))
    (hglue : ∀ v, S₂.glue (e v) = e (S₁.glue v)) (hdots : ∀ v, S₂.dots (e v) = S₁.dots v)
    (c : S₁.Comp) : S₂.compDots (compMap e harc hglue c) = S₁.compDots c := by
  have hhw : ∀ v, S₂.halfWeight (e v) = S₁.halfWeight v := fun v ↦ by
    simp only [halfWeight, harc, e.injective.eq_iff, hdots]
  rw [compDots, compDots, compFinset_compMap e harc hglue, arcDotSum, arcDotSum, Finset.sum_map]
  simp [hhw]
private lemma hasOuter_compMap_iff (e : V₁ ≃ V₂) (harc : ∀ v, S₂.arc (e v) = e (S₁.arc v))
    (hglue : ∀ v, S₂.glue (e v) = e (S₁.glue v)) (c : S₁.Comp) :
    S₂.hasOuter (compMap e harc hglue c) ↔ S₁.hasOuter c := by
  rw [hasOuter, hasOuter, compFinset_compMap e harc hglue]
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, hg⟩ ↦ ⟨v, hv, e.injective (hglue v ▸ hg)⟩,
    fun ⟨v, hv, hg⟩ ↦ ⟨e v, ⟨v, hv, rfl⟩, by rw [hglue, hg]⟩⟩
private lemma hasInner_compMap_iff (e : V₁ ≃ V₂) (harc : ∀ v, S₂.arc (e v) = e (S₁.arc v))
    (hglue : ∀ v, S₂.glue (e v) = e (S₁.glue v)) (c : S₁.Comp) :
    S₂.hasInner (compMap e harc hglue c) ↔ S₁.hasInner c := by
  rw [hasInner, hasInner, compFinset_compMap e harc hglue]
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, ha⟩ ↦ ⟨v, hv, e.injective (harc v ▸ ha)⟩,
    fun ⟨v, hv, ha⟩ ↦ ⟨e v, ⟨v, hv, rfl⟩, by rw [harc, ha]⟩⟩
/-- Equivariant transport of `inducedDots` along an intertwining bijection `e : V₁ ≃ V₂`. -/
theorem inducedDots_outerMap (e : V₁ ≃ V₂) (harc : ∀ v, S₂.arc (e v) = e (S₁.arc v))
    (hglue : ∀ v, S₂.glue (e v) = e (S₁.glue v)) (hdots : ∀ v, S₂.dots (e v) = S₁.dots v)
    (x : S₁.Outer) : S₂.inducedDots (outerMap e hglue x) = S₁.inducedDots x := by
  rw [inducedDots, inducedDots, coe_outerMap_apply, ← compMap_mk e harc hglue,
    compDots_compMap e harc hglue hdots]
/-- Equivariant invariance of `newIntervals` along an intertwining bijection `e : V₁ ≃ V₂`. -/
theorem newIntervals_eq_of_equiv (e : V₁ ≃ V₂) (harc : ∀ v, S₂.arc (e v) = e (S₁.arc v))
    (hglue : ∀ v, S₂.glue (e v) = e (S₁.glue v)) (hdots : ∀ v, S₂.dots (e v) = S₁.dots v) :
    S₁.newIntervals = S₂.newIntervals := by
  ext d; rw [newIntervals_apply, newIntervals_apply]
  exact card_filter_equiv (compMap e harc hglue) fun c ↦ by
    rw [isClosedInterval_def, isClosedInterval_def, hasOuter_compMap_iff e harc hglue,
      hasInner_compMap_iff e harc hglue, compDots_compMap e harc hglue hdots]
/-- Equivariant invariance of `newCircles` along an intertwining bijection `e : V₁ ≃ V₂`. -/
theorem newCircles_eq_of_equiv (e : V₁ ≃ V₂) (harc : ∀ v, S₂.arc (e v) = e (S₁.arc v))
    (hglue : ∀ v, S₂.glue (e v) = e (S₁.glue v)) (hdots : ∀ v, S₂.dots (e v) = S₁.dots v) :
    S₁.newCircles = S₂.newCircles := by
  ext d; rw [newCircles_apply, newCircles_apply]
  exact card_filter_equiv (compMap e harc hglue) fun c ↦ by
    rw [isClosedCircle_def, isClosedCircle_def, hasOuter_compMap_iff e harc hglue,
      hasInner_compMap_iff e harc hglue, compDots_compMap e harc hglue hdots]
end EquivariantTransport

section IdentityGluing
variable {V : Type*} [Fintype V] [DecidableEq V] (S : TwoInvGluing V)
/-- When `S.glue = 1`, `S.inducedDots` recovers `S.dots` at every outer boundary vertex. -/
theorem inducedDots_of_glue_eq_one (hglue : S.glue = 1) (x : S.Outer) :
    S.inducedDots x = S.dots x.1 := by
  let u : V := x.1
  have hwalk : ∀ w, S.walkPerm w = S.arc w := fun w ↦ by simp [walkPerm, hglue]
  have hpow : ∀ k : ℕ, (S.walkPerm ^ k) u = u ∨ (S.walkPerm ^ k) u = S.arc u := fun k ↦ by
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hwalk]; rcases ih with h | h <;> simp [h]
  have hcomp : S.compFinset (Quotient.mk S.compSetoid u) = {u, S.arc u} := by
    ext v; rw [mem_compFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hv ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ rfl) fun h ↦ h ▸ S.mk_compSetoid_arc u⟩
    obtain ⟨k, _, hk⟩ := S.compSetoid_rel_iff_exists_walkPerm_pow.mp (Quotient.exact hv.symm)
    rcases hk with rfl | rfl <;> rcases hpow k with h | h <;> simp [h]
  rw [inducedDots, compDots, hcomp, S.arcDotSum_pair]
/-- When `S.glue = 1`, every component meets the outer boundary so `S.newIntervals = 0`. -/
theorem newIntervals_of_glue_eq_one (hglue : S.glue = 1) : S.newIntervals = 0 := by
  ext d; rw [newIntervals_apply, Finsupp.coe_zero, Pi.zero_apply, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  rintro c _ ⟨⟨hout, _⟩, _⟩
  exact hout (Quotient.inductionOn c fun v ↦ ⟨v, S.mem_compFinset_mk v, by simp [hglue]⟩)
/-- When `S.glue = 1`, every component meets the outer boundary so `S.newCircles = 0`. -/
theorem newCircles_of_glue_eq_one (hglue : S.glue = 1) : S.newCircles = 0 := by
  ext d; rw [newCircles_apply, Finsupp.coe_zero, Pi.zero_apply, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  rintro c _ ⟨⟨hout, _⟩, _⟩
  exact hout (Quotient.inductionOn c fun v ↦ ⟨v, S.mem_compFinset_mk v, by simp [hglue]⟩)
end IdentityGluing

section DisjointSum
variable {V₁ V₂ : Type*}
/-- Disjoint union of two weighted two-involution gluings on `V₁ ⊕ V₂`. -/
@[expose] def sum (S₁ : TwoInvGluing V₁) (S₂ : TwoInvGluing V₂) : TwoInvGluing (V₁ ⊕ V₂) where
  arc := Equiv.Perm.sumCongr S₁.arc S₂.arc
  arc_involutive := by rintro (v₁ | v₂) <;> simp
  glue := Equiv.Perm.sumCongr S₁.glue S₂.glue
  glue_involutive := by rintro (v₁ | v₂) <;> simp
  dots := Sum.elim S₁.dots S₂.dots
  dots_arc := by rintro (v₁ | v₂) <;> simp
/-- Canonical splitting `(S₁.sum S₂).Outer ≃ S₁.Outer ⊕ S₂.Outer` of the outer boundary. -/
@[expose] def sumOuterEquiv (S₁ : TwoInvGluing V₁) (S₂ : TwoInvGluing V₂) :
    (S₁.sum S₂).Outer ≃ S₁.Outer ⊕ S₂.Outer where
  toFun
    | ⟨Sum.inl v₁, hv₁⟩ => Sum.inl ⟨v₁, Sum.inl.inj hv₁⟩
    | ⟨Sum.inr v₂, hv₂⟩ => Sum.inr ⟨v₂, Sum.inr.inj hv₂⟩
  invFun
    | Sum.inl x₁ => ⟨Sum.inl x₁.1, congrArg Sum.inl x₁.2⟩
    | Sum.inr x₂ => ⟨Sum.inr x₂.1, congrArg Sum.inr x₂.2⟩
  left_inv := by rintro ⟨v₁ | v₂, _⟩ <;> rfl
  right_inv := by rintro (x₁ | x₂) <;> rfl
@[simp, grind =] theorem sumOuterEquiv_inl (S₁ : TwoInvGluing V₁) (S₂ : TwoInvGluing V₂) (v₁ : V₁)
    (hv₁ : (S₁.sum S₂).glue (Sum.inl v₁) = Sum.inl v₁) :
    S₁.sumOuterEquiv S₂ ⟨Sum.inl v₁, hv₁⟩ = Sum.inl ⟨v₁, Sum.inl.inj hv₁⟩ := rfl
@[simp, grind =] theorem sumOuterEquiv_inr (S₁ : TwoInvGluing V₁) (S₂ : TwoInvGluing V₂) (v₂ : V₂)
    (hv₂ : (S₁.sum S₂).glue (Sum.inr v₂) = Sum.inr v₂) :
    S₁.sumOuterEquiv S₂ ⟨Sum.inr v₂, hv₂⟩ = Sum.inr ⟨v₂, Sum.inr.inj hv₂⟩ := rfl
@[simp, grind =] theorem coe_sumOuterEquiv_symm_inl (S₁ : TwoInvGluing V₁) (S₂ : TwoInvGluing V₂)
    (x₁ : S₁.Outer) : ((S₁.sumOuterEquiv S₂).symm (Sum.inl x₁)).1 = Sum.inl x₁.1 := rfl
@[simp, grind =] theorem coe_sumOuterEquiv_symm_inr (S₁ : TwoInvGluing V₁) (S₂ : TwoInvGluing V₂)
    (x₂ : S₂.Outer) : ((S₁.sumOuterEquiv S₂).symm (Sum.inr x₂)).1 = Sum.inr x₂.1 := rfl
private lemma coe_inducedArc_sum_inl [Finite V₁] [Finite V₂] (S₁ : TwoInvGluing V₁)
    (S₂ : TwoInvGluing V₂) (x₁ : S₁.Outer) :
    ((S₁.sum S₂).inducedArc ⟨Sum.inl x₁.1, congrArg Sum.inl x₁.2⟩).1 =
      Sum.inl (S₁.inducedArc x₁).1 := by
  have hwalk : ∀ (k : ℕ) (v₁ : V₁),
      ((S₁.sum S₂).walkPerm ^ k) (Sum.inl v₁) = Sum.inl ((S₁.walkPerm ^ k) v₁) := fun k v₁ ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]; rfl
  have hper : Function.minimalPeriod (S₁.sum S₂).walkPerm (Sum.inl x₁.1) =
      Function.minimalPeriod S₁.walkPerm x₁.1 :=
    Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun n ↦ by
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow,
        hwalk, Sum.inl.injEq]
  rw [(S₁.sum S₂).coe_inducedArc_apply, S₁.coe_inducedArc_apply, hper]
  split_ifs <;> simp only [hwalk]
private lemma sumComm_arc (S₁ : TwoInvGluing V₁) (S₂ : TwoInvGluing V₂) (w : V₂ ⊕ V₁) :
    (S₁.sum S₂).arc (Equiv.sumComm V₂ V₁ w) = Equiv.sumComm V₂ V₁ ((S₂.sum S₁).arc w) := by
  rcases w with _ | _ <;> rfl
private lemma sumComm_glue (S₁ : TwoInvGluing V₁) (S₂ : TwoInvGluing V₂) (w : V₂ ⊕ V₁) :
    (S₁.sum S₂).glue (Equiv.sumComm V₂ V₁ w) = Equiv.sumComm V₂ V₁ ((S₂.sum S₁).glue w) := by
  rcases w with _ | _ <;> rfl
private lemma sumComm_dots (S₁ : TwoInvGluing V₁) (S₂ : TwoInvGluing V₂) (w : V₂ ⊕ V₁) :
    (S₁.sum S₂).dots (Equiv.sumComm V₂ V₁ w) = (S₂.sum S₁).dots w := by
  rcases w with _ | _ <;> rfl
/-- Under `sumOuterEquiv`, `(S₁.sum S₂).inducedArc` splits via `Equiv.Perm.sumCongr`. -/
theorem sumOuterEquiv_inducedArc [Finite V₁] [Finite V₂] (S₁ : TwoInvGluing V₁)
    (S₂ : TwoInvGluing V₂) (x : (S₁.sum S₂).Outer) :
    S₁.sumOuterEquiv S₂ ((S₁.sum S₂).inducedArc x) =
      Equiv.Perm.sumCongr S₁.inducedArc S₂.inducedArc (S₁.sumOuterEquiv S₂ x) := by
  apply (S₁.sumOuterEquiv S₂).symm.injective; apply Subtype.ext; rw [Equiv.symm_apply_apply]
  rcases x with ⟨v₁ | v₂, hv⟩
  · exact coe_inducedArc_sum_inl S₁ S₂ ⟨v₁, Sum.inl.inj hv⟩
  · have h := congrArg Subtype.val (inducedArc_outerMap (S₁ := S₂.sum S₁) (S₂ := S₁.sum S₂)
      (Equiv.sumComm V₂ V₁) (sumComm_arc S₁ S₂) (sumComm_glue S₁ S₂)
      ⟨Sum.inl v₂, congrArg Sum.inl (Sum.inr.inj hv)⟩)
    exact h.trans (congrArg (Equiv.sumComm V₂ V₁)
      (coe_inducedArc_sum_inl S₂ S₁ ⟨v₂, Sum.inr.inj hv⟩))
private lemma reflTransGen_sum_inl_iff (S₁ : TwoInvGluing V₁) (S₂ : TwoInvGluing V₂)
    {u : V₁} {w : V₁ ⊕ V₂} :
    Relation.ReflTransGen (S₁.sum S₂).Adj (Sum.inl u) w ↔
      ∃ v : V₁, w = Sum.inl v ∧ Relation.ReflTransGen S₁.Adj u v := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | refl => exact ⟨u, rfl, .refl⟩
    | @tail a b _ hab ih =>
      obtain ⟨v, rfl, huv⟩ := ih; rcases hab with rfl | rfl
      exacts [⟨S₁.arc v, rfl, huv.tail (S₁.adj_arc v)⟩, ⟨S₁.glue v, rfl, huv.tail (S₁.adj_glue v)⟩]
  · rintro ⟨v, rfl, huv⟩
    exact huv.lift Sum.inl fun _ _ hab ↦
      hab.elim (fun h ↦ Or.inl (congrArg Sum.inl h)) fun h ↦ Or.inr (congrArg Sum.inl h)
private lemma compSetoid_sum_inl_iff (S₁ : TwoInvGluing V₁) (S₂ : TwoInvGluing V₂) {u v : V₁} :
    (S₁.sum S₂).compSetoid (Sum.inl u) (Sum.inl v) ↔ S₁.compSetoid u v := by
  rw [(S₁.sum S₂).compSetoid_rel_iff_reflTransGen, S₁.compSetoid_rel_iff_reflTransGen,
    reflTransGen_sum_inl_iff]
  exact ⟨fun ⟨_, h, huv⟩ ↦ Sum.inl.inj h ▸ huv, fun huv ↦ ⟨v, rfl, huv⟩⟩
variable [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
private lemma compFinset_mk_sum_inl (S₁ : TwoInvGluing V₁) (S₂ : TwoInvGluing V₂) (u : V₁) :
    (S₁.sum S₂).compFinset (Quotient.mk (S₁.sum S₂).compSetoid (Sum.inl u)) =
      (S₁.compFinset (Quotient.mk S₁.compSetoid u)).map Function.Embedding.inl := by
  ext w; simp only [mem_compFinset, Finset.mem_map, Function.Embedding.inl_apply]
  refine ⟨fun hw ↦ ?_, fun ⟨v, hv, hw⟩ ↦ ?_⟩
  · obtain ⟨v, rfl, huv⟩ := (reflTransGen_sum_inl_iff S₁ S₂).mp
      ((S₁.sum S₂).compSetoid_rel_iff_reflTransGen.mp (Quotient.exact hw.symm))
    exact ⟨v, Quotient.sound (S₁.compSetoid_rel_iff_reflTransGen.mpr huv).symm, rfl⟩
  · rw [← hw]
    exact Quotient.sound ((compSetoid_sum_inl_iff S₁ S₂).mpr (Quotient.exact hv))
private lemma compDots_mk_sum_inl (S₁ : TwoInvGluing V₁) (S₂ : TwoInvGluing V₂) (u : V₁) :
    (S₁.sum S₂).compDots (Quotient.mk (S₁.sum S₂).compSetoid (Sum.inl u)) =
      S₁.compDots (Quotient.mk S₁.compSetoid u) := by
  have hhw : ∀ v, (S₁.sum S₂).halfWeight (Sum.inl v) = S₁.halfWeight v := fun v ↦ by
    change (if Sum.inl (S₁.arc v) = Sum.inl v then 2 * S₁.dots v else S₁.dots v) = _
    simp only [Sum.inl.injEq]; rfl
  rw [compDots, compDots, compFinset_mk_sum_inl, arcDotSum, arcDotSum, Finset.sum_map]
  simp only [Function.Embedding.inl_apply, hhw]
private lemma hasOuter_mk_sum_inl (S₁ : TwoInvGluing V₁) (S₂ : TwoInvGluing V₂) (u : V₁) :
    (S₁.sum S₂).hasOuter (Quotient.mk (S₁.sum S₂).compSetoid (Sum.inl u)) ↔
      S₁.hasOuter (Quotient.mk S₁.compSetoid u) := by
  rw [hasOuter, hasOuter, compFinset_mk_sum_inl]
  simp only [Finset.mem_map, Function.Embedding.inl_apply]
  exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, hg⟩ ↦ ⟨v, hv, Sum.inl.inj hg⟩,
    fun ⟨v, hv, hg⟩ ↦ ⟨Sum.inl v, ⟨v, hv, rfl⟩, congrArg Sum.inl hg⟩⟩
private lemma hasInner_mk_sum_inl (S₁ : TwoInvGluing V₁) (S₂ : TwoInvGluing V₂) (u : V₁) :
    (S₁.sum S₂).hasInner (Quotient.mk (S₁.sum S₂).compSetoid (Sum.inl u)) ↔
      S₁.hasInner (Quotient.mk S₁.compSetoid u) := by
  rw [hasInner, hasInner, compFinset_mk_sum_inl]
  simp only [Finset.mem_map, Function.Embedding.inl_apply]
  exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, ha⟩ ↦ ⟨v, hv, Sum.inl.inj ha⟩,
    fun ⟨v, hv, ha⟩ ↦ ⟨Sum.inl v, ⟨v, hv, rfl⟩, congrArg Sum.inl ha⟩⟩
/-- Under `sumOuterEquiv`, `(S₁.sum S₂).inducedDots` splits via `Sum.elim`. -/
theorem inducedDots_sum (S₁ : TwoInvGluing V₁) (S₂ : TwoInvGluing V₂) (x : (S₁.sum S₂).Outer) :
    (S₁.sum S₂).inducedDots x = Sum.elim S₁.inducedDots S₂.inducedDots (S₁.sumOuterEquiv S₂ x) := by
  rcases x with ⟨v₁ | v₂, hv⟩
  · exact compDots_mk_sum_inl S₁ S₂ v₁
  · exact (inducedDots_outerMap (S₁ := S₂.sum S₁) (S₂ := S₁.sum S₂) (Equiv.sumComm V₂ V₁)
      (sumComm_arc S₁ S₂) (sumComm_glue S₁ S₂) (sumComm_dots S₁ S₂)
      ⟨Sum.inl v₂, congrArg Sum.inl (Sum.inr.inj hv)⟩).trans (compDots_mk_sum_inl S₂ S₁ v₂)
private lemma count_closed_sum_left (S₁ : TwoInvGluing V₁) (S₂ : TwoInvGluing V₂) (b : Bool)
    (d : ℕ) :
    #{C : (S₁.sum S₂).Comp |
      ((¬ (S₁.sum S₂).hasOuter C ∧ ((S₁.sum S₂).hasInner C ↔ b = true)) ∧
        (S₁.sum S₂).compDots C = d) ∧ ∃ u : V₁, Sum.inl u ∈ (S₁.sum S₂).compFinset C} =
      #{c₁ : S₁.Comp | (¬ S₁.hasOuter c₁ ∧ (S₁.hasInner c₁ ↔ b = true)) ∧ S₁.compDots c₁ = d} := by
  symm
  refine Finset.card_bij
    (fun c₁ _ ↦ Quotient.liftOn c₁ (fun u ↦ Quotient.mk (S₁.sum S₂).compSetoid (Sum.inl u))
      fun _ _ h ↦ Quotient.sound ((compSetoid_sum_inl_iff S₁ S₂).mpr h)) ?_ ?_ ?_
  · intro c₁ hc₁; induction c₁ using Quotient.inductionOn with | h u =>
    rw [Finset.mem_filter] at hc₁ ⊢; dsimp only [Quotient.liftOn_mk]
    refine ⟨Finset.mem_univ _, ?_, u, (S₁.sum S₂).mem_compFinset_mk _⟩
    rw [hasOuter_mk_sum_inl, hasInner_mk_sum_inl, compDots_mk_sum_inl]; exact hc₁.2
  · intro c₁ _ c₁' _ h
    induction c₁ using Quotient.inductionOn with | h u =>
    induction c₁' using Quotient.inductionOn with | h v =>
    exact Quotient.sound ((compSetoid_sum_inl_iff S₁ S₂).mp (Quotient.exact h))
  · rintro C hC; rw [Finset.mem_filter] at hC; obtain ⟨_, hP, u, huC⟩ := hC
    have hu : Quotient.mk (S₁.sum S₂).compSetoid (Sum.inl u) = C :=
      (S₁.sum S₂).mem_compFinset.mp huC
    refine ⟨Quotient.mk S₁.compSetoid u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hu⟩
    rw [← hu, hasOuter_mk_sum_inl, hasInner_mk_sum_inl, compDots_mk_sum_inl] at hP; exact hP
private lemma count_closed_sum (S₁ : TwoInvGluing V₁) (S₂ : TwoInvGluing V₂) (b : Bool) (d : ℕ) :
    #{C : (S₁.sum S₂).Comp |
      (¬ (S₁.sum S₂).hasOuter C ∧ ((S₁.sum S₂).hasInner C ↔ b = true)) ∧
        (S₁.sum S₂).compDots C = d} =
      #{c₁ : S₁.Comp | (¬ S₁.hasOuter c₁ ∧ (S₁.hasInner c₁ ↔ b = true)) ∧ S₁.compDots c₁ = d} +
      #{c₂ : S₂.Comp | (¬ S₂.hasOuter c₂ ∧ (S₂.hasInner c₂ ↔ b = true)) ∧ S₂.compDots c₂ = d} := by
  let isL : (S₁.sum S₂).Comp → Prop := fun C ↦ ∃ u : V₁, Sum.inl u ∈ (S₁.sum S₂).compFinset C
  rw [← Finset.card_filter_add_card_filter_not isL, Finset.filter_filter, Finset.filter_filter,
    count_closed_sum_left S₁ S₂ b d]; congr 1
  rw [← count_closed_sum_left S₂ S₁ b d]
  refine card_filter_equiv (compMap (Equiv.sumComm V₁ V₂) (sumComm_arc S₂ S₁)
    (sumComm_glue S₂ S₁)) fun C ↦ ?_
  have hside : (∃ v₂ : V₂, Sum.inl v₂ ∈ (S₂.sum S₁).compFinset
      (compMap (Equiv.sumComm V₁ V₂) (sumComm_arc S₂ S₁) (sumComm_glue S₂ S₁) C)) ↔ ¬ isL C := by
    rw [compFinset_compMap (Equiv.sumComm V₁ V₂) (sumComm_arc S₂ S₁) (sumComm_glue S₂ S₁)]
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, isL]; refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨v₂, ⟨w, hwC, hw⟩⟩ ⟨u, huC⟩
      cases w with
      | inl _ => cases hw
      | inr v₂' =>
        have hrel : (S₁.sum S₂).compSetoid (Sum.inl u) (Sum.inr v₂') := Quotient.exact
          (((S₁.sum S₂).mem_compFinset.mp huC).trans ((S₁.sum S₂).mem_compFinset.mp hwC).symm)
        obtain ⟨_, hinj, _⟩ := (reflTransGen_sum_inl_iff S₁ S₂).mp
          ((S₁.sum S₂).compSetoid_rel_iff_reflTransGen.mp hrel)
        cases hinj
    · obtain ⟨w, hwC⟩ := (S₁.sum S₂).compFinset_nonempty C
      rcases w with u | v₂; exacts [False.elim (h ⟨u, hwC⟩), ⟨v₂, Sum.inr v₂, hwC, rfl⟩]
  rw [hasOuter_compMap_iff _ (sumComm_arc S₂ S₁) (sumComm_glue S₂ S₁),
    hasInner_compMap_iff _ (sumComm_arc S₂ S₁) (sumComm_glue S₂ S₁),
    compDots_compMap _ (sumComm_arc S₂ S₁) (sumComm_glue S₂ S₁) (sumComm_dots S₂ S₁), hside]
/-- Closed-interval histograms add across disjoint sums `S₁.sum S₂`. -/
@[simp] theorem newIntervals_sum (S₁ : TwoInvGluing V₁) (S₂ : TwoInvGluing V₂) :
    (S₁.sum S₂).newIntervals = S₁.newIntervals + S₂.newIntervals := by
  ext d; simp only [newIntervals_apply, Finsupp.add_apply]
  simpa only [iff_true, ← isClosedInterval_def] using count_closed_sum S₁ S₂ true d
/-- Closed-circle histograms add across disjoint sums `S₁.sum S₂`. -/
@[simp] theorem newCircles_sum (S₁ : TwoInvGluing V₁) (S₂ : TwoInvGluing V₂) :
    (S₁.sum S₂).newCircles = S₁.newCircles + S₂.newCircles := by
  ext d; simp only [newCircles_apply, Finsupp.add_apply]
  simpa only [Bool.false_eq_true, iff_false, ← isClosedCircle_def] using
    count_closed_sum S₁ S₂ false d
/-- Adding an unglued identity tail (`S₂.glue = 1`) leaves `newIntervals` unchanged. -/
theorem newIntervals_sum_of_glue_eq_one_right (S₁ : TwoInvGluing V₁) (S₂ : TwoInvGluing V₂)
    (hglue : S₂.glue = 1) : (S₁.sum S₂).newIntervals = S₁.newIntervals := by
  rw [newIntervals_sum, S₂.newIntervals_of_glue_eq_one hglue, add_zero]
/-- Adding an unglued identity tail (`S₂.glue = 1`) leaves `newCircles` unchanged. -/
theorem newCircles_sum_of_glue_eq_one_right (S₁ : TwoInvGluing V₁) (S₂ : TwoInvGluing V₂)
    (hglue : S₂.glue = 1) : (S₁.sum S₂).newCircles = S₁.newCircles := by
  rw [newCircles_sum, S₂.newCircles_of_glue_eq_one hglue, add_zero]
end DisjointSum
end TwoInvGluing

/-! ### 4. Two-stage gluing contraction -/

section DisjointSupportInvolutions
variable {V : Type*}
private lemma fix_other_of_ne {g₁ g₂ : Equiv.Perm V} (hg₁ : Function.Involutive g₁)
    (hdisj : ∀ v : V, g₁ v = v ∨ g₂ v = v) {v : V} (hv : g₁ v ≠ v) :
    g₂ v = v ∧ g₂ (g₁ v) = g₁ v :=
  ⟨(hdisj v).resolve_left hv,
    (hdisj (g₁ v)).resolve_left fun h ↦ hv ((hg₁ v).symm.trans h).symm⟩
/-- Two involutions with disjoint non-fixed supports (`∀ v, g₁ v = v ∨ g₂ v = v`) commute. -/
theorem mul_comm_of_disjoint_support {g₁ g₂ : Equiv.Perm V} (hg₁ : Function.Involutive g₁)
    (hg₂ : Function.Involutive g₂) (hdisj : ∀ v : V, g₁ v = v ∨ g₂ v = v) :
    g₁ * g₂ = g₂ * g₁ := by
  ext v; by_cases h₁ : g₁ v = v
  · by_cases h₂ : g₂ v = v
    · simp [h₁, h₂]
    · simp [h₁, (fix_other_of_ne hg₂ (fun u ↦ (hdisj u).symm) h₂).2]
  · have hf := fix_other_of_ne hg₁ hdisj h₁; simp [hf.1, hf.2]
/-- The product `g₁ * g₂` of involutions with disjoint non-fixed supports is involutive. -/
theorem involutive_mul_of_disjoint_support {g₁ g₂ : Equiv.Perm V} (hg₁ : Function.Involutive g₁)
    (hg₂ : Function.Involutive g₂) (hdisj : ∀ v : V, g₁ v = v ∨ g₂ v = v) :
    Function.Involutive (g₁ * g₂) := fun v ↦ by
  have hcomm := mul_comm_of_disjoint_support hg₁ hg₂ hdisj
  calc
    (g₁ * g₂) ((g₁ * g₂) v) = ((g₁ * g₂) * (g₁ * g₂)) v := rfl
    _ = ((g₁ * g₁) * (g₂ * g₂)) v := by
      rw [mul_assoc, ← mul_assoc g₂ g₁ g₂, ← hcomm, mul_assoc, mul_assoc]
    _ = v := by simp [Equiv.Perm.mul_apply, hg₁ _, hg₂ _]
/-- Under disjoint non-fixed supports, `(g₁ * g₂) v = v` holds iff `g₁ v = v` and `g₂ v = v`. -/
theorem mul_apply_eq_self_iff_of_disjoint_support {g₁ g₂ : Equiv.Perm V}
    (hg₁ : Function.Involutive g₁) (hg₂ : Function.Involutive g₂)
    (hdisj : ∀ v : V, g₁ v = v ∨ g₂ v = v) (v : V) :
    (g₁ * g₂) v = v ↔ g₁ v = v ∧ g₂ v = v := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ by simp [h₁, h₂]⟩
  by_cases h₁ : g₁ v = v
  · refine ⟨h₁, ?_⟩; by_contra h₂
    rw [Equiv.Perm.mul_apply, (fix_other_of_ne hg₂ (fun u ↦ (hdisj u).symm) h₂).2] at h; exact h₂ h
  · rw [Equiv.Perm.mul_apply, (fix_other_of_ne hg₁ hdisj h₁).1] at h; exact False.elim (h₁ h)
end DisjointSupportInvolutions

namespace TwoInvGluing

section TwoStageDefs
variable {V : Type*} (S : TwoInvGluing V) {g : Equiv.Perm V}
/-- Restriction of a disjoint-support involution `g : Equiv.Perm V` to `S.Outer`. -/
@[expose] def restrictGlue (hg : Function.Involutive g) (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) :
    Equiv.Perm S.Outer :=
  Function.Involutive.toPerm
    (fun x : S.Outer ↦ ⟨g x.1, by
      by_cases hx : g x.1 = x.1
      · rw [hx, x.2]
      · exact (hdisj (g x.1)).resolve_right fun h ↦ hx ((hg x.1).symm.trans h).symm⟩)
    fun x ↦ Subtype.ext (hg x.1)
@[simp, grind =] theorem coe_restrictGlue_apply (hg : Function.Involutive g)
    (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) (x : S.Outer) :
    (S.restrictGlue hg hdisj x).1 = g x.1 := rfl
/-- The restricted second-stage permutation `S.restrictGlue hg hdisj` is involutive. -/
theorem restrictGlue_involutive (hg : Function.Involutive g)
    (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) :
    Function.Involutive (S.restrictGlue hg hdisj) := fun x ↦ Subtype.ext (hg x.1)
/-- Combined single-shot gluing `(S.arc, S.glue * g, S.dots)` on `V`. -/
@[expose] def totalGluing (hg : Function.Involutive g) (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) :
    TwoInvGluing V where
  arc := S.arc
  arc_involutive := S.arc_involutive
  glue := S.glue * g
  glue_involutive := involutive_mul_of_disjoint_support S.glue_involutive hg hdisj
  dots := S.dots
  dots_arc := S.dots_arc
@[simp] theorem totalGluing_arc (hg : Function.Involutive g)
    (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) : (S.totalGluing hg hdisj).arc = S.arc := rfl
@[simp] theorem totalGluing_glue (hg : Function.Involutive g)
    (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) : (S.totalGluing hg hdisj).glue = S.glue * g := rfl
@[simp] theorem totalGluing_dots (hg : Function.Involutive g)
    (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) : (S.totalGluing hg hdisj).dots = S.dots := rfl
private lemma compSetoid_le_totalGluing (hg : Function.Involutive g)
    (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) {u v : V} (h : S.compSetoid u v) :
    (S.totalGluing hg hdisj).compSetoid u v := by
  replace h := S.compSetoid_rel_iff_reflTransGen.mp h
  rw [(S.totalGluing hg hdisj).compSetoid_rel_iff_reflTransGen]
  induction h with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    rcases hab with rfl | rfl
    · exact ih.tail (Or.inl rfl)
    · by_cases hga : S.glue a = a
      · simpa [hga] using ih
      · have htot : (S.totalGluing hg hdisj).glue a = S.glue a := by
          rw [totalGluing_glue, Equiv.Perm.mul_apply,
            (fix_other_of_ne S.glue_involutive hdisj hga).1]
        exact ih.tail (Or.inr htot.symm)
private lemma totalGluing_adj_cases (hg : Function.Involutive g)
    (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) {u v : V}
    (h : (S.totalGluing hg hdisj).Adj u v) :
    S.Adj u v ∨ ∃ x : S.Outer, u = x.1 ∧ v = (S.restrictGlue hg hdisj x).1 := by
  rcases h with rfl | rfl
  · exact Or.inl (Or.inl rfl)
  · by_cases hgu : g u = u
    · refine Or.inl (Or.inr ?_); rw [totalGluing_glue, Equiv.Perm.mul_apply, hgu]
    · have hf := fix_other_of_ne hg (fun w ↦ (hdisj w).symm) hgu
      exact Or.inr ⟨⟨u, hf.1⟩, rfl, hf.2⟩
end TwoStageDefs

section TwoStageContraction
variable {V : Type*} [Fintype V] [DecidableEq V] (S : TwoInvGluing V) {g : Equiv.Perm V}
/-- Second-stage gluing `(S.inducedArc, S.restrictGlue hg hdisj, S.inducedDots)` on `S.Outer`. -/
@[expose] noncomputable def stageTwo (hg : Function.Involutive g)
    (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) :
    TwoInvGluing S.Outer where
  arc := S.inducedArc
  arc_involutive := S.inducedArc_involutive
  glue := S.restrictGlue hg hdisj
  glue_involutive := S.restrictGlue_involutive hg hdisj
  dots := S.inducedDots
  dots_arc := S.inducedDots_inducedArc
@[simp] theorem stageTwo_arc (hg : Function.Involutive g)
    (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) :
    (S.stageTwo hg hdisj).arc = S.inducedArc := by rfl
@[simp] theorem stageTwo_glue (hg : Function.Involutive g)
    (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) :
    (S.stageTwo hg hdisj).glue = S.restrictGlue hg hdisj := by rfl
@[simp] theorem stageTwo_dots (hg : Function.Involutive g)
    (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) :
    (S.stageTwo hg hdisj).dots = S.inducedDots := by rfl
/-- Canonical identification `(S.stageTwo hg hdisj).Outer ≃ (S.totalGluing hg hdisj).Outer`. -/
@[expose]
def stageOuterEquiv (hg : Function.Involutive g) (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) :
    (S.stageTwo hg hdisj).Outer ≃ (S.totalGluing hg hdisj).Outer where
  toFun x := ⟨x.1.1, (mul_apply_eq_self_iff_of_disjoint_support S.glue_involutive hg hdisj
    x.1.1).mpr ⟨x.1.2, by simpa using congrArg Subtype.val x.2⟩⟩
  invFun y :=
    let hy := (mul_apply_eq_self_iff_of_disjoint_support S.glue_involutive hg hdisj y.1).mp y.2
    ⟨⟨y.1, hy.1⟩, by rw [stageTwo_glue]; exact Subtype.ext hy.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp, grind =] theorem coe_stageOuterEquiv_apply (hg : Function.Involutive g)
    (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) (x : (S.stageTwo hg hdisj).Outer) :
    (S.stageOuterEquiv hg hdisj x).1 = x.1.1 := rfl
@[simp, grind =] theorem coe_stageOuterEquiv_symm_apply (hg : Function.Involutive g)
    (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) (y : (S.totalGluing hg hdisj).Outer) :
    (((S.stageOuterEquiv hg hdisj).symm y).1).1 = y.1 := rfl
private lemma exists_stageTwo_of_totalGluing (hg : Function.Involutive g)
    (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) {x : S.Outer} {v : V}
    (h : (S.totalGluing hg hdisj).compSetoid x.1 v) :
    ∃ z : S.Outer, (S.stageTwo hg hdisj).compSetoid x z ∧ S.compSetoid z.1 v := by
  let S₁₂ := S.stageTwo hg hdisj
  replace h := (S.totalGluing hg hdisj).compSetoid_rel_iff_reflTransGen.mp h
  induction h with
  | refl => exact ⟨x, S₁₂.compSetoid.refl x, S.compSetoid.refl x.1⟩
  | @tail a b _ hab ih =>
    obtain ⟨z, hxz, hza⟩ := ih
    rcases S.totalGluing_adj_cases hg hdisj hab with hab₁ | ⟨w, rfl, hbw⟩
    · exact ⟨z, hxz, S.compSetoid.trans hza (S.compSetoid_rel_iff_reflTransGen.mpr (.single hab₁))⟩
    · have hzw : S₁₂.compSetoid z w := by
        rcases (S.mk_compSetoid_outer_eq_iff z w).mp (Quotient.sound hza) with hwz | hwz
        · exact hwz ▸ S₁₂.compSetoid.refl z
        · rw [hwz]; exact S₁₂.compSetoid_rel_iff_reflTransGen.mpr (.single (S₁₂.adj_arc z))
      exact ⟨S.restrictGlue hg hdisj w,
        S₁₂.compSetoid.trans hxz (S₁₂.compSetoid.trans hzw
          (S₁₂.compSetoid_rel_iff_reflTransGen.mpr (.single (S₁₂.adj_glue w)))),
        hbw ▸ S.compSetoid.refl _⟩
private lemma stageTwo_compSetoid_iff_totalGluing (hg : Function.Involutive g)
    (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) {x y : S.Outer} :
    (S.stageTwo hg hdisj).compSetoid x y ↔ (S.totalGluing hg hdisj).compSetoid x.1 y.1 := by
  let S₁₂ := S.stageTwo hg hdisj
  let Stot := S.totalGluing hg hdisj
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · replace h := S₁₂.compSetoid_rel_iff_reflTransGen.mp h
    induction h with
    | refl => exact Stot.compSetoid.refl _
    | @tail a b _ hab ih =>
      rcases hab with rfl | rfl
      · exact Stot.compSetoid.trans ih (S.compSetoid_le_totalGluing hg hdisj
          (Quotient.exact (S.mk_compSetoid_inducedArc a).symm))
      · by_cases hga : g a.1 = a.1
        · simpa [S₁₂, stageTwo_glue, coe_restrictGlue_apply, hga] using ih
        · have hf := fix_other_of_ne hg (fun w ↦ (hdisj w).symm) hga
          have hadj : Stot.Adj a.1 (g a.1) :=
            Or.inr (by rw [totalGluing_glue, Equiv.Perm.mul_apply, hf.2])
          exact Stot.compSetoid.trans ih (Stot.compSetoid_rel_iff_reflTransGen.mpr (.single hadj))
  · obtain ⟨z, hxz, hzy⟩ := S.exists_stageTwo_of_totalGluing hg hdisj h
    rcases (S.mk_compSetoid_outer_eq_iff z y).mp (Quotient.sound hzy) with hyz | hyz
    · exact hyz ▸ hxz
    · rw [hyz]
      exact S₁₂.compSetoid.trans hxz
        (S₁₂.compSetoid_rel_iff_reflTransGen.mpr (.single (S₁₂.adj_arc z)))
private lemma compFinset_totalGluing_mk_outer (hg : Function.Involutive g)
    (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) (x : S.Outer) :
    (S.totalGluing hg hdisj).compFinset (Quotient.mk (S.totalGluing hg hdisj).compSetoid x.1) =
      (((S.stageTwo hg hdisj).compFinset
          (Quotient.mk (S.stageTwo hg hdisj).compSetoid x)).image
        (fun z : S.Outer ↦ Quotient.mk S.compSetoid z.1)).biUnion S.compFinset := by
  ext v; simp only [mem_compFinset, Finset.mem_biUnion, Finset.mem_image]
  refine ⟨fun hv ↦ ?_, ?_⟩
  · obtain ⟨z, hxz, hzv⟩ := S.exists_stageTwo_of_totalGluing hg hdisj (Quotient.exact hv.symm)
    exact ⟨Quotient.mk S.compSetoid z.1, ⟨z, Quotient.sound hxz.symm, rfl⟩,
      Quotient.sound hzv.symm⟩
  · rintro ⟨_, ⟨z, hzx, rfl⟩, hzv⟩
    exact Quotient.sound ((S.totalGluing hg hdisj).compSetoid.trans
      ((S.stageTwo_compSetoid_iff_totalGluing hg hdisj).mp (Quotient.exact hzx.symm))
      (S.compSetoid_le_totalGluing hg hdisj (Quotient.exact hzv.symm))).symm
private lemma compDots_stageTwo_mk (hg : Function.Involutive g)
    (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) (x : S.Outer) :
    (S.stageTwo hg hdisj).compDots (Quotient.mk (S.stageTwo hg hdisj).compSetoid x) =
      (S.totalGluing hg hdisj).compDots (Quotient.mk (S.totalGluing hg hdisj).compSetoid x.1) := by
  let f : S.Outer → S.Comp := fun z ↦ Quotient.mk S.compSetoid z.1
  let I : Finset S.Comp :=
    ((S.stageTwo hg hdisj).compFinset (Quotient.mk (S.stageTwo hg hdisj).compSetoid x)).image f
  have hStot : (S.totalGluing hg hdisj).compDots
      (Quotient.mk (S.totalGluing hg hdisj).compSetoid x.1) = ∑ c ∈ I, S.compDots c := by
    have hads : ∀ A : Finset V, (S.totalGluing hg hdisj).arcDotSum A = S.arcDotSum A := fun _ ↦ rfl
    rw [compDots, S.compFinset_totalGluing_mk_outer hg hdisj x, hads,
      S.arcDotSum_biUnion (fun _ _ _ _ hne ↦ S.disjoint_compFinset hne)
        fun _ _ _ hv ↦ S.arc_mem_compFinset hv]; rfl
  have hS12 : 2 * (S.stageTwo hg hdisj).compDots
      (Quotient.mk (S.stageTwo hg hdisj).compSetoid x) = ∑ c ∈ I, 2 * S.compDots c := by
    rw [(S.stageTwo hg hdisj).two_mul_compDots _,
      ← Finset.sum_fiberwise_of_maps_to (g := f) fun _ hz ↦ Finset.mem_image_of_mem f hz]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    obtain ⟨z, hzc, rfl⟩ := Finset.mem_image.mp hc
    have hfib : ((S.stageTwo hg hdisj).compFinset
        (Quotient.mk (S.stageTwo hg hdisj).compSetoid x)).filter
        (fun w : S.Outer ↦ f w = f z) = {z, (S.stageTwo hg hdisj).arc z} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, f]
      exact ⟨fun ⟨_, hwz⟩ ↦ (S.mk_compSetoid_outer_eq_iff z w).mp hwz.symm, fun h ↦
        h.elim (fun hw ↦ ⟨hw ▸ hzc, hw ▸ rfl⟩) fun hw ↦
          ⟨hw ▸ (S.stageTwo hg hdisj).arc_mem_compFinset hzc, hw ▸ S.mk_compSetoid_inducedArc z⟩⟩
    rw [hfib, (S.stageTwo hg hdisj).sum_halfWeight_pair z]; rfl
  rw [← Finset.mul_sum] at hS12; rw [hStot]; omega
private lemma hasOuter_stageTwo_mk_iff (hg : Function.Involutive g)
    (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) (x : S.Outer) :
    (S.stageTwo hg hdisj).hasOuter (Quotient.mk (S.stageTwo hg hdisj).compSetoid x) ↔
      (S.totalGluing hg hdisj).hasOuter
        (Quotient.mk (S.totalGluing hg hdisj).compSetoid x.1) := by
  let S₁₂ := S.stageTwo hg hdisj
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hzx, hzg⟩
    refine ⟨z.1, ?_, (mul_apply_eq_self_iff_of_disjoint_support S.glue_involutive hg hdisj
      z.1).mpr ⟨z.2, by simpa [S₁₂] using congrArg Subtype.val hzg⟩⟩
    rw [mem_compFinset] at hzx ⊢
    exact Quotient.sound ((S.stageTwo_compSetoid_iff_totalGluing hg hdisj).mp (Quotient.exact hzx))
  · rintro ⟨v, hvx, hvg⟩
    have hv := (mul_apply_eq_self_iff_of_disjoint_support S.glue_involutive hg hdisj v).mp hvg
    refine ⟨⟨v, hv.1⟩, ?_, Subtype.ext (by simpa [S₁₂] using hv.2)⟩
    rw [mem_compFinset] at hvx ⊢
    exact Quotient.sound ((S.stageTwo_compSetoid_iff_totalGluing hg hdisj).mpr (Quotient.exact hvx))
private lemma hasInner_stageTwo_mk_iff (hg : Function.Involutive g)
    (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) (x : S.Outer) :
    (S.stageTwo hg hdisj).hasInner (Quotient.mk (S.stageTwo hg hdisj).compSetoid x) ↔
      (S.totalGluing hg hdisj).hasInner
        (Quotient.mk (S.totalGluing hg hdisj).compSetoid x.1) := by
  rw [hasInner, hasInner, S.compFinset_totalGluing_mk_outer hg hdisj x]
  simp only [Finset.mem_biUnion, Finset.mem_image, stageTwo_arc, S.inducedArc_eq_self_iff,
    totalGluing_arc]
  exact ⟨fun ⟨z, hzx, v, hvz, harc⟩ ↦ ⟨v, ⟨_, ⟨z, hzx, rfl⟩, hvz⟩, harc⟩,
    fun ⟨v, ⟨_, ⟨z, hzx, rfl⟩, hvz⟩, harc⟩ ↦ ⟨z, hzx, v, hvz, harc⟩⟩
/-- **First two-stage gluing contraction identity**: `stageOuterEquiv` intertwines
`(S.stageTwo hg hdisj).inducedArc` with `(S.totalGluing hg hdisj).inducedArc`. -/
theorem stageOuterEquiv_inducedArc (hg : Function.Involutive g)
    (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) (x : (S.stageTwo hg hdisj).Outer) :
    S.stageOuterEquiv hg hdisj ((S.stageTwo hg hdisj).inducedArc x) =
      (S.totalGluing hg hdisj).inducedArc (S.stageOuterEquiv hg hdisj x) := by
  let S₁₂ := S.stageTwo hg hdisj
  let Stot := S.totalGluing hg hdisj
  let x' : Stot.Outer := S.stageOuterEquiv hg hdisj x
  let y : S₁₂.Outer := S₁₂.inducedArc x
  let y' : Stot.Outer := S.stageOuterEquiv hg hdisj y
  change y' = Stot.inducedArc x'
  have hsame : Quotient.mk Stot.compSetoid x'.1 = Quotient.mk Stot.compSetoid y'.1 :=
    Quotient.sound ((S.stageTwo_compSetoid_iff_totalGluing hg hdisj).mp
      (Quotient.exact (S₁₂.mk_compSetoid_inducedArc x).symm))
  rcases (Stot.mk_compSetoid_outer_eq_iff x' y').mp hsame with hxy' | hy'
  · have hinner12 := (S₁₂.inducedArc_eq_self_iff x).mp ((S.stageOuterEquiv hg hdisj).injective hxy')
    rw [hxy', (Stot.inducedArc_eq_self_iff x').mpr
      ((S.hasInner_stageTwo_mk_iff hg hdisj x.1).mp hinner12)]
  · exact hy'
/-- **Second two-stage gluing contraction identity**: `stageOuterEquiv` preserves `inducedDots`. -/
@[simp] theorem inducedDots_stageTwo (hg : Function.Involutive g)
    (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) (x : (S.stageTwo hg hdisj).Outer) :
    (S.stageTwo hg hdisj).inducedDots x =
      (S.totalGluing hg hdisj).inducedDots (S.stageOuterEquiv hg hdisj x) :=
  S.compDots_stageTwo_mk hg hdisj x.1
private lemma compSetoid_iff_totalGluing_of_not_hasOuter (hg : Function.Involutive g)
    (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) {u v : V}
    (hu : ¬ S.hasOuter (Quotient.mk S.compSetoid u)) :
    (S.totalGluing hg hdisj).compSetoid u v ↔ S.compSetoid u v := by
  refine ⟨fun h ↦ ?_, S.compSetoid_le_totalGluing hg hdisj⟩
  replace h := (S.totalGluing hg hdisj).compSetoid_rel_iff_reflTransGen.mp h
  induction h with
  | refl => exact S.compSetoid.refl u
  | @tail a b _ hab ih =>
    rcases S.totalGluing_adj_cases hg hdisj hab with hab₁ | ⟨w, rfl, _⟩
    · exact S.compSetoid.trans ih (S.compSetoid_rel_iff_reflTransGen.mpr (.single hab₁))
    · exact False.elim (hu ⟨w.1, S.mem_compFinset.mpr (Quotient.sound ih.symm), w.2⟩)
private lemma compFinset_totalGluing_of_not_hasOuter (hg : Function.Involutive g)
    (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) {u : V}
    (hu : ¬ S.hasOuter (Quotient.mk S.compSetoid u)) :
    (S.totalGluing hg hdisj).compFinset (Quotient.mk (S.totalGluing hg hdisj).compSetoid u) =
      S.compFinset (Quotient.mk S.compSetoid u) := by
  ext v; simp only [mem_compFinset]
  exact ⟨fun hv ↦ Quotient.sound ((S.compSetoid_iff_totalGluing_of_not_hasOuter hg hdisj hu).mp
      (Quotient.exact hv).symm).symm,
    fun hv ↦ Quotient.sound (S.compSetoid_le_totalGluing hg hdisj (Quotient.exact hv))⟩
private lemma count_closed_add_stageTwo (hg : Function.Involutive g)
    (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) (b : Bool) (d : ℕ) :
    #{c : S.Comp | (¬ S.hasOuter c ∧ (S.hasInner c ↔ b = true)) ∧ S.compDots c = d} +
      #{c : (S.stageTwo hg hdisj).Comp |
        (¬ (S.stageTwo hg hdisj).hasOuter c ∧ ((S.stageTwo hg hdisj).hasInner c ↔ b = true)) ∧
          (S.stageTwo hg hdisj).compDots c = d} =
      #{c : (S.totalGluing hg hdisj).Comp |
        (¬ (S.totalGluing hg hdisj).hasOuter c ∧
          ((S.totalGluing hg hdisj).hasInner c ↔ b = true)) ∧
          (S.totalGluing hg hdisj).compDots c = d} := by
  let Stot := S.totalGluing hg hdisj
  let hasS1 : Stot.Comp → Prop := fun C ↦ ∃ v ∈ Stot.compFinset C, S.glue v = v
  rw [Nat.add_comm, ← Finset.card_filter_add_card_filter_not hasS1, Finset.filter_filter,
    Finset.filter_filter]; congr 1
  · refine Finset.card_bij
      (fun c₂ _ ↦ Quotient.liftOn c₂ (fun x : S.Outer ↦ Quotient.mk Stot.compSetoid x.1)
        fun _ _ h ↦ Quotient.sound ((S.stageTwo_compSetoid_iff_totalGluing hg hdisj).mp h))
      ?_ ?_ ?_
    · intro c₂ hc₂; induction c₂ using Quotient.inductionOn with | h x =>
      rw [Finset.mem_filter] at hc₂ ⊢; dsimp only [Quotient.liftOn_mk]
      refine ⟨Finset.mem_univ _, ?_, x.1, Stot.mem_compFinset_mk x.1, x.2⟩
      rw [← S.hasOuter_stageTwo_mk_iff hg hdisj x, ← S.hasInner_stageTwo_mk_iff hg hdisj x,
        ← S.compDots_stageTwo_mk hg hdisj x]; exact hc₂.2
    · intro c₁ _ c₂ _ h
      induction c₁ using Quotient.inductionOn with | h x₁ =>
      induction c₂ using Quotient.inductionOn with | h x₂ =>
      exact Quotient.sound ((S.stageTwo_compSetoid_iff_totalGluing hg hdisj).mpr (Quotient.exact h))
    · intro C hC; rw [Finset.mem_filter] at hC; obtain ⟨_, hP, v, hvC, hvg⟩ := hC
      let x : S.Outer := ⟨v, hvg⟩
      have hxC : Quotient.mk Stot.compSetoid x.1 = C := Stot.mem_compFinset.mp hvC
      refine ⟨Quotient.mk (S.stageTwo hg hdisj).compSetoid x,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hxC⟩
      rw [← hxC, ← S.hasOuter_stageTwo_mk_iff hg hdisj x,
        ← S.hasInner_stageTwo_mk_iff hg hdisj x, ← S.compDots_stageTwo_mk hg hdisj x] at hP
      exact hP
  · refine Finset.card_bij
      (fun c _ ↦ Quotient.liftOn c (Quotient.mk Stot.compSetoid)
        fun _ _ h ↦ Quotient.sound (S.compSetoid_le_totalGluing hg hdisj h)) ?_ ?_ ?_
    · intro c hc; induction c using Quotient.inductionOn with | h u =>
      rw [Finset.mem_filter] at hc ⊢; dsimp only [Quotient.liftOn_mk]
      obtain ⟨_, ⟨hout, hin⟩, hd⟩ := hc
      have hcf := S.compFinset_totalGluing_of_not_hasOuter hg hdisj hout
      have htot_out : ¬ Stot.hasOuter (Quotient.mk Stot.compSetoid u) := fun ⟨v, hv, hvg⟩ ↦
        hout ⟨v, hcf ▸ hv,
          ((mul_apply_eq_self_iff_of_disjoint_support S.glue_involutive hg hdisj v).mp hvg).1⟩
      have htot_in : Stot.hasInner (Quotient.mk Stot.compSetoid u) ↔ b = true := by
        simpa only [hasInner_def, hcf, Stot, totalGluing_arc] using hin
      have htot_d : Stot.compDots (Quotient.mk Stot.compSetoid u) = d := by
        rw [compDots, hcf]; exact hd
      exact ⟨Finset.mem_univ _, ⟨⟨htot_out, htot_in⟩, htot_d⟩, fun ⟨v, hv, hvg⟩ ↦
        hout ⟨v, hcf ▸ hv, hvg⟩⟩
    · intro c₁ hc₁ c₂ _ h
      induction c₁ using Quotient.inductionOn with | h u₁ =>
      induction c₂ using Quotient.inductionOn with | h u₂ =>
      exact Quotient.sound ((S.compSetoid_iff_totalGluing_of_not_hasOuter hg hdisj
        (Finset.mem_filter.mp hc₁).2.1.1).mp (Quotient.exact h))
    · intro C hC; induction C using Quotient.inductionOn with | h u =>
      rw [Finset.mem_filter] at hC; obtain ⟨_, ⟨⟨_, hin⟩, hd⟩, hnotS1⟩ := hC
      have hout : ¬ S.hasOuter (Quotient.mk S.compSetoid u) := fun ⟨v, hvu, hvg⟩ ↦
        hnotS1 ⟨v, Stot.mem_compFinset.mpr (Quotient.sound
          (S.compSetoid_le_totalGluing hg hdisj (Quotient.exact (S.mem_compFinset.mp hvu)))), hvg⟩
      have hcf := S.compFinset_totalGluing_of_not_hasOuter hg hdisj hout
      refine ⟨Quotient.mk S.compSetoid u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨hout, ?_⟩, ?_⟩, rfl⟩
      · simpa only [hasInner_def, hcf, Stot, totalGluing_arc] using hin
      · rw [compDots, ← hcf]; exact hd
/-- **Third two-stage gluing contraction identity**: `newIntervals` adds across two stages. -/
theorem newIntervals_add_stageTwo (hg : Function.Involutive g)
    (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) :
    S.newIntervals + (S.stageTwo hg hdisj).newIntervals =
      (S.totalGluing hg hdisj).newIntervals := by
  ext d; simp only [Finsupp.add_apply, newIntervals_apply]
  simpa only [iff_true, ← isClosedInterval_def] using S.count_closed_add_stageTwo hg hdisj true d
/-- **Fourth two-stage gluing contraction identity**: `newCircles` adds across two stages. -/
theorem newCircles_add_stageTwo (hg : Function.Involutive g)
    (hdisj : ∀ v : V, S.glue v = v ∨ g v = v) :
    S.newCircles + (S.stageTwo hg hdisj).newCircles =
      (S.totalGluing hg hdisj).newCircles := by
  ext d; simp only [Finsupp.add_apply, newCircles_apply]
  simpa only [Bool.false_eq_true, iff_false, ← isClosedCircle_def] using
    S.count_closed_add_stageTwo hg hdisj false d
end TwoStageContraction

/-! ### 5. Concrete closed-interval and closed-circle gluing witnesses -/

section Examples
/-- Gluing two dotted 1-arcs on `Bool` (weights `d₁`, `d₂`) along `false ↔ true`. -/
@[expose] def gluedOneArcs (d₁ d₂ : ℕ) : TwoInvGluing Bool where
  arc := 1; arc_involutive _ := rfl
  glue := Equiv.swap false true; glue_involutive b := by cases b <;> rfl
  dots b := if b then d₂ else d₁; dots_arc _ := rfl
/-- Gluing two dotted 1-arcs produces a single closed interval with `d₁ + d₂` dots. -/
@[simp] theorem newIntervals_gluedOneArcs (d₁ d₂ : ℕ) :
    (gluedOneArcs d₁ d₂).newIntervals = Finsupp.single (d₁ + d₂) 1 := by
  let S := gluedOneArcs d₁ d₂; change S.newIntervals = Finsupp.single (d₁ + d₂) 1
  let c₀ : S.Comp := Quotient.mk S.compSetoid false
  have hconn : Quotient.mk S.compSetoid true = c₀ := S.mk_compSetoid_glue false
  have huniv : (Finset.univ : Finset S.Comp) = {c₀} := by
    ext c; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    induction c using Quotient.inductionOn with | h b => cases b; exacts [rfl, hconn]
  have hcf : S.compFinset c₀ = {false, true} := by ext b; cases b <;> simp [c₀, hconn]
  have hci : S.isClosedInterval c₀ := by
    refine ⟨?_, false, by simp [c₀], rfl⟩; rintro ⟨b, _, hb⟩; cases b <;> cases hb
  have hdots : S.compDots c₀ = d₁ + d₂ := by
    rw [compDots, hcf, arcDotSum]; simp [S, gluedOneArcs, halfWeight]; omega
  ext d; rw [newIntervals_apply, Finsupp.single_apply, huniv]
  by_cases hd : d₁ + d₂ = d <;> simp [Finset.filter_singleton, hci, hdots, hd]
/-- Gluing two dotted 1-arcs produces zero closed circles. -/
@[simp] theorem newCircles_gluedOneArcs (d₁ d₂ : ℕ) : (gluedOneArcs d₁ d₂).newCircles = 0 := by
  let S := gluedOneArcs d₁ d₂
  ext d; rw [newCircles_apply, Finsupp.coe_zero, Pi.zero_apply, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  rintro c _ ⟨⟨_, hin⟩, _⟩
  exact hin (Quotient.inductionOn c fun b ↦ ⟨b, S.mem_compFinset_mk b, rfl⟩)
/-- Gluing two dotted 2-arcs on `Bool ⊕ Bool` (weights `d₁`, `d₂`) along both endpoint pairs. -/
@[expose] def gluedTwoArcs (d₁ d₂ : ℕ) : TwoInvGluing (Bool ⊕ Bool) where
  arc := Equiv.Perm.sumCongr (Equiv.swap false true) (Equiv.swap false true)
  arc_involutive := by rintro (b | b) <;> cases b <;> rfl
  glue := Equiv.swap (Sum.inl false) (Sum.inr false) * Equiv.swap (Sum.inl true) (Sum.inr true)
  glue_involutive := involutive_mul_of_disjoint_support
    (by rintro (b | b) <;> cases b <;> rfl) (by rintro (b | b) <;> cases b <;> rfl)
    (by rintro (b | b) <;> cases b; exacts [Or.inr rfl, Or.inl rfl, Or.inr rfl, Or.inl rfl])
  dots := Sum.elim (fun _ ↦ d₁) (fun _ ↦ d₂); dots_arc := by rintro (b | b) <;> rfl
/-- Gluing two dotted 2-arcs along both endpoints produces zero closed intervals. -/
@[simp] theorem newIntervals_gluedTwoArcs (d₁ d₂ : ℕ) : (gluedTwoArcs d₁ d₂).newIntervals = 0 := by
  ext d; rw [newIntervals_apply, Finsupp.coe_zero, Pi.zero_apply, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  rintro _ _ ⟨⟨_, ⟨v, _, hv⟩⟩, _⟩; rcases v with b | b <;> cases b <;> cases hv
/-- Gluing two dotted 2-arcs produces a single closed circle with `d₁ + d₂` dots. -/
@[simp] theorem newCircles_gluedTwoArcs (d₁ d₂ : ℕ) :
    (gluedTwoArcs d₁ d₂).newCircles = Finsupp.single (d₁ + d₂) 1 := by
  let S := gluedTwoArcs d₁ d₂; change S.newCircles = Finsupp.single (d₁ + d₂) 1
  let c₀ : S.Comp := Quotient.mk S.compSetoid (Sum.inl false)
  have h1 : Quotient.mk S.compSetoid (Sum.inl true) = c₀ := S.mk_compSetoid_arc (Sum.inl false)
  have h2 : Quotient.mk S.compSetoid (Sum.inr false) = c₀ := S.mk_compSetoid_glue (Sum.inl false)
  have h3 : Quotient.mk S.compSetoid (Sum.inr true) = c₀ :=
    (S.mk_compSetoid_arc (Sum.inr false)).trans h2
  have huniv : (Finset.univ : Finset S.Comp) = {c₀} := by
    ext c; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    induction c using Quotient.inductionOn with | h v =>
    rcases v with b | b <;> cases b; exacts [rfl, h1, h2, h3]
  have hcf : S.compFinset c₀ =
      ({Sum.inl false, Sum.inl true} : Finset (Bool ⊕ Bool)) ∪ {Sum.inr false, Sum.inr true} := by
    ext v; rcases v with b | b <;> cases b <;> simp [h1, h2, h3, c₀]
  have hdisj : Disjoint ({Sum.inl false, Sum.inl true} : Finset (Bool ⊕ Bool))
      {Sum.inr false, Sum.inr true} := by decide
  have hinvL : ∀ v ∈ ({Sum.inl false, Sum.inl true} : Finset (Bool ⊕ Bool)),
      S.arc v ∈ ({Sum.inl false, Sum.inl true} : Finset (Bool ⊕ Bool)) := by
    rintro (b | b) hb <;> cases b <;> simp [S, gluedTwoArcs] at hb ⊢
  have hinvR : ∀ v ∈ ({Sum.inr false, Sum.inr true} : Finset (Bool ⊕ Bool)),
      S.arc v ∈ ({Sum.inr false, Sum.inr true} : Finset (Bool ⊕ Bool)) := by
    rintro (b | b) hb <;> cases b <;> simp [S, gluedTwoArcs] at hb ⊢
  have hcc : S.isClosedCircle c₀ := by
    refine ⟨?_, ?_⟩ <;> (rintro ⟨v, _, hv⟩; rcases v with b | b <;> cases b <;> cases hv)
  have hdots : S.compDots c₀ = d₁ + d₂ := by
    have hpL : ({Sum.inl false, Sum.inl true} : Finset (Bool ⊕ Bool)) =
        {Sum.inl false, S.arc (Sum.inl false)} := rfl
    have hpR : ({Sum.inr false, Sum.inr true} : Finset (Bool ⊕ Bool)) =
        {Sum.inr false, S.arc (Sum.inr false)} := rfl
    rw [compDots, hcf, S.arcDotSum_union hdisj hinvL hinvR, hpL, hpR,
      S.arcDotSum_pair, S.arcDotSum_pair]; rfl
  ext d; rw [newCircles_apply, Finsupp.single_apply, huniv]
  by_cases hd : d₁ + d₂ = d <;> simp [Finset.filter_singleton, hcc, hdots, hd]
end Examples
end TwoInvGluing
end PaperLib.DottedCobordism
