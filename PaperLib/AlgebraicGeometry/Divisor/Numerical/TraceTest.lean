/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs

import Mathlib.Algebra.Ring.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subset Traces, Affine-Linear Trace Submodules, and the Algebraic Trace Test

In numerical algebraic geometry, the affine-linear trace test of Sommese, Verschelde, and Wampler
characterizes unions of irreducible witness components inside a finite witness set slice
$W = \bigsqcup_{i \in I} W_i$ by tracking how the sum/centroid $\sum_{w \in S} w(t)$ varies along
a one-parameter pencil $t \in R$. For algebraic subvarieties over $\mathbb{C}$ under a generic
parallel linear slice, algebraic geometry ensures that each irreducible component's trace is
affine-linear while proper nonempty subsets and non-component unions fail affine-linearity.

That geometric genericity theorem for algebraic varieties is not formalized in this module; instead,
this module develops unconditionally under standard Lean axioms the underlying module-theoretic and
combinatorial trace-test mechanism:

1. **Subset traces and affine-linear trace submodules**: basic identities for `subsetTrace`, the
   predicate `IsAffineLinearTrace`, its $R$-submodule `affineLinearTraceSubmodule R E`, uniqueness
   of slope/intercept coefficients, the finite-difference characterization
   $f(t) = t \cdot (f(1) - f(0)) + f(0)$, and equivalence with bundled $R$-affine maps
   `R →ᵃ[R] E`.
2. **Quotient linear-independence trace test**: for a pairwise disjoint family $\{W_i\}_{i \in I}$
   whose component traces belong to `affineLinearTraceSubmodule R E`, the predicate
   `IsGenericTraceFamily` requires that deleting one representative per nonempty component leaves a
   $\mathbb{Z}$-linearly independent family in the quotient module
   `(R → E) ⧸ affineLinearTraceSubmodule R E`. We prove equivalence with the choice-free kernel
   criterion (`isGenericTraceFamily_iff_forall_zsmul_eq_on_component`), deduce component-union
   characterizations (`IsGenericTraceFamily.isAffineLinearTrace_subsetTrace_iff`,
   `IsGenericTraceFamily.subset_and_isAffineLinearTrace_iff`,
   `IsGenericTraceFamily.existsUnique_subset_biUnion`), and characterize individual components as
   minimal nonempty affine-linear trace subsets
   (`IsGenericTraceFamily.minimal_nonempty_isAffineLinearTrace_iff`).

## Main definitions

- `PaperLib.AlgebraicGeometry.subsetTrace`: trace path $t \mapsto \sum_{w \in S} w_t(w, t)$ of a
  finite subset $S \subseteq \alpha$ along a tracked family $w_t : \alpha \to R \to E$.
- `PaperLib.AlgebraicGeometry.IsAffineLinearTrace`: predicate asserting $f(t) = t \cdot a + b$
  for some $a, b \in E$.
- `PaperLib.AlgebraicGeometry.affineLinearTraceSubmodule`: the $R$-submodule of `R → E` consisting
  of affine-linear trace paths over a commutative semiring $R$.
- `PaperLib.AlgebraicGeometry.IsGenericTraceFamily`: quotient-independence generic trace-test
  predicate on a pairwise disjoint family of witness components $\{W_i\}_{i \in I}$.

## Main results

- `PaperLib.AlgebraicGeometry.subsetTrace_empty`,
  `PaperLib.AlgebraicGeometry.subsetTrace_singleton`,
  `PaperLib.AlgebraicGeometry.subsetTrace_union_disjoint`,
  `PaperLib.AlgebraicGeometry.subsetTrace_sdiff`: empty, singleton, disjoint-union, and
  set-difference identities for subset traces.
- `PaperLib.AlgebraicGeometry.isAffineLinearTrace_zero`,
  `PaperLib.AlgebraicGeometry.isAffineLinearTrace_const`,
  `PaperLib.AlgebraicGeometry.IsAffineLinearTrace.add`,
  `PaperLib.AlgebraicGeometry.IsAffineLinearTrace.neg`,
  `PaperLib.AlgebraicGeometry.IsAffineLinearTrace.sub`,
  `PaperLib.AlgebraicGeometry.IsAffineLinearTrace.smul`,
  `PaperLib.AlgebraicGeometry.isAffineLinearTrace_sum`: closure of affine-linear traces under
  module operations and arbitrary finite sums.
- `PaperLib.AlgebraicGeometry.eq_and_eq_of_forall_smul_add_eq`,
  `PaperLib.AlgebraicGeometry.isAffineLinearTrace_iff_eq_sub_smul_add`: uniqueness of slope and
  intercept coefficients and finite-difference characterization
  $f(t) = t \cdot (f(1) - f(0)) + f(0)$.
- `PaperLib.AlgebraicGeometry.isAffineLinearTrace_coe_affineMap`,
  `PaperLib.AlgebraicGeometry.isAffineLinearTrace_iff_exists_affineMap`: equivalence between
  `PaperLib.AlgebraicGeometry.IsAffineLinearTrace` and bundled affine maps `R →ᵃ[R] E`.
- `PaperLib.AlgebraicGeometry.isGenericTraceFamily_of_linearIndependent_mkQ`,
  `PaperLib.AlgebraicGeometry.isGenericTraceFamily_of_linearIndependent_mkQ_ring`,
  `PaperLib.AlgebraicGeometry.IsGenericTraceFamily.eq_on_component_of_sum_zsmul_mkQ_eq_zero`,
  `PaperLib.AlgebraicGeometry.isGenericTraceFamily_iff_forall_zsmul_eq_on_component`:
  single-representative and characteristic-zero ring criteria and choice-free kernel equivalence
  for `PaperLib.AlgebraicGeometry.IsGenericTraceFamily`.
- `PaperLib.AlgebraicGeometry.IsGenericTraceFamily.subset_of_mem_of_isAffineLinearTrace`,
  `PaperLib.AlgebraicGeometry.IsGenericTraceFamily.subset_and_isAffineLinearTrace_iff`,
  `PaperLib.AlgebraicGeometry.IsGenericTraceFamily.isAffineLinearTrace_subsetTrace_iff`,
  `PaperLib.AlgebraicGeometry.IsGenericTraceFamily.existsUnique_subset_biUnion`,
  `PaperLib.AlgebraicGeometry.IsGenericTraceFamily.minimal_nonempty_isAffineLinearTrace_iff`:
  component-union characterizations, unique index-set recovery, and minimal nonempty component
  recovery.

## References

* A. J. Sommese, J. Verschelde, and C. W. Wampler, *Symmetric functions applied to decomposing
  solution sets of polynomial systems*, SIAM Journal on Numerical Analysis (2002).
* A. J. Sommese and C. W. Wampler, *The Numerical Solution of Systems of Polynomials Arising in
  Engineering and Science*, World Scientific (2005), doi:10.1142/5763, ISBN 978-981-256-184-8.
* [D. A. Cox, J. Little, and D. O'Shea, *Ideals, varieties, and algorithms - an introduction to
  computational algebraic geometry and commutative algebra*][coxlittleoshea1997] (1997),
  Undergraduate Texts in Mathematics, ISBN 978-0-387-94680-1.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

numerical algebraic geometry, witness set, trace test, affine map, quotient module
-/

public section

namespace PaperLib.AlgebraicGeometry

section SubsetTraceMonoid

variable {α R E : Type*} [AddCommMonoid E]

/-- Subset trace $\sum_{w \in S} w_t(w, t)$ of a finite subset $S \subseteq \alpha$ along a
tracked family $w_t : \alpha \to R \to E$. -/
def subsetTrace (wt : α → R → E) (S : Finset α) (t : R) : E :=
  ∑ w ∈ S, wt w t

/-- Pointwise evaluation of `PaperLib.AlgebraicGeometry.subsetTrace` at $t \in R$. -/
@[grind =]
lemma subsetTrace_apply (wt : α → R → E) (S : Finset α) (t : R) :
    subsetTrace wt S t = ∑ w ∈ S, wt w t := by
  rfl

/-- The subset trace of the empty set is identically zero. -/
@[simp, grind =]
lemma subsetTrace_empty (wt : α → R → E) : subsetTrace wt (∅ : Finset α) = 0 := by
  ext t
  simp only [subsetTrace_apply, Finset.sum_empty, Pi.zero_apply]

/-- The subset trace of a singleton $\{w\}$ equals the tracked path $w_t(w, \cdot)$. -/
@[simp, grind =]
lemma subsetTrace_singleton (wt : α → R → E) (w : α) : subsetTrace wt {w} = wt w := by
  ext t
  simp only [subsetTrace_apply, Finset.sum_singleton]

/-- Additivity of `PaperLib.AlgebraicGeometry.subsetTrace` across disjoint finite subsets. -/
theorem subsetTrace_union_disjoint [DecidableEq α] (wt : α → R → E) {S T : Finset α}
    (hST : Disjoint S T) :
    subsetTrace wt (S ∪ T) = subsetTrace wt S + subsetTrace wt T := by
  ext t
  simp only [subsetTrace_apply, Finset.sum_union hST, Pi.add_apply]

end SubsetTraceMonoid

section SubsetTraceGroup

variable {α R E : Type*} [DecidableEq α] [AddCommGroup E]

/-- For a finite subset $S \subseteq W$, the trace of the complement $W \setminus S$ equals the
difference between the trace of $W$ and the trace of $S$. -/
theorem subsetTrace_sdiff (wt : α → R → E) {S W : Finset α} (hSW : S ⊆ W) :
    subsetTrace wt (W \ S) = subsetTrace wt W - subsetTrace wt S := by
  ext t
  rw [Pi.sub_apply, subsetTrace_apply, subsetTrace_apply, subsetTrace_apply, eq_sub_iff_add_eq]
  exact Finset.sum_sdiff hSW

end SubsetTraceGroup

section AffineLinearSemiringMonoid

variable {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E]

/-- A path $f : R \to E$ has affine-linear trace if there exist $a, b \in E$ such that
$f(t) = t \cdot a + b$ for every $t \in R$. -/
def IsAffineLinearTrace (f : R → E) : Prop :=
  ∃ a b : E, ∀ t : R, f t = t • a + b

/-- Logical characterization of `PaperLib.AlgebraicGeometry.IsAffineLinearTrace`. -/
@[grind =]
lemma isAffineLinearTrace_iff (f : R → E) :
    IsAffineLinearTrace f ↔ ∃ a b : E, ∀ t : R, f t = t • a + b :=
  Iff.rfl

/-- The identically zero path $0 : R \to E$ has affine-linear trace. -/
theorem isAffineLinearTrace_zero : IsAffineLinearTrace (0 : R → E) :=
  ⟨0, 0, fun _ ↦ by simp only [Pi.zero_apply, smul_zero, add_zero]⟩

/-- Every constant path $t \mapsto b$ has affine-linear trace with zero slope. -/
theorem isAffineLinearTrace_const (b : E) : IsAffineLinearTrace (fun _ : R ↦ b) :=
  ⟨0, b, fun _ ↦ by simp only [smul_zero, zero_add]⟩

/-- Closure of `PaperLib.AlgebraicGeometry.IsAffineLinearTrace` under pointwise addition. -/
theorem IsAffineLinearTrace.add {f g : R → E} (hf : IsAffineLinearTrace f)
    (hg : IsAffineLinearTrace g) : IsAffineLinearTrace (f + g) := by
  rcases hf with ⟨a₁, b₁, h₁⟩
  rcases hg with ⟨a₂, b₂, h₂⟩
  refine ⟨a₁ + a₂, b₁ + b₂, fun t ↦ ?_⟩
  rw [Pi.add_apply, h₁ t, h₂ t, smul_add, add_add_add_comm]

/-- Closure of `PaperLib.AlgebraicGeometry.IsAffineLinearTrace` under arbitrary finite sums of
paths. -/
theorem isAffineLinearTrace_sum {ι : Type*} (s : Finset ι) {f : ι → R → E}
    (hf : ∀ j ∈ s, IsAffineLinearTrace (f j)) :
    IsAffineLinearTrace (∑ j ∈ s, f j) := by
  choose a b hab using fun j : s ↦ hf j.1 j.2
  refine ⟨∑ j ∈ s.attach, a j, ∑ j ∈ s.attach, b j, fun t ↦ ?_⟩
  rw [Finset.sum_apply, ← Finset.sum_attach s, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ hab j t

end AffineLinearSemiringMonoid

section AffineLinearCommSemiringMonoid

section Implicit

variable {R E : Type*} [CommSemiring R] [AddCommMonoid E] [Module R E]

/-- Closure of `PaperLib.AlgebraicGeometry.IsAffineLinearTrace` under scalar multiplication over a
commutative semiring $R$. -/
theorem IsAffineLinearTrace.smul {f : R → E} (hf : IsAffineLinearTrace f) (c : R) :
    IsAffineLinearTrace (c • f) := by
  rcases hf with ⟨a, b, h⟩
  refine ⟨c • a, c • b, fun t ↦ ?_⟩
  rw [Pi.smul_apply, h t, smul_add, ← mul_smul, mul_comm, mul_smul]

end Implicit

section Submodule

variable (R E : Type*) [CommSemiring R] [AddCommMonoid E] [Module R E]

/-- The $R$-submodule of `R → E` consisting of paths with affine-linear trace over a commutative
semiring $R$. -/
def affineLinearTraceSubmodule : Submodule R (R → E) where
  carrier := {f : R → E | IsAffineLinearTrace f}
  zero_mem' := isAffineLinearTrace_zero
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

variable {R E} in
/-- Membership in `PaperLib.AlgebraicGeometry.affineLinearTraceSubmodule` is equivalent to
`PaperLib.AlgebraicGeometry.IsAffineLinearTrace`. -/
@[simp, grind =]
lemma mem_affineLinearTraceSubmodule_iff {f : R → E} :
    f ∈ affineLinearTraceSubmodule R E ↔ IsAffineLinearTrace f :=
  Iff.rfl

end Submodule

end AffineLinearCommSemiringMonoid

section AffineLinearSemiringGroup

variable {R E : Type*} [Semiring R] [AddCommGroup E] [Module R E]

/-- Closure of `PaperLib.AlgebraicGeometry.IsAffineLinearTrace` under pointwise negation. -/
theorem IsAffineLinearTrace.neg {f : R → E} (hf : IsAffineLinearTrace f) :
    IsAffineLinearTrace (-f) := by
  rcases hf with ⟨a, b, h⟩
  refine ⟨-a, -b, fun t ↦ ?_⟩
  rw [Pi.neg_apply, h t, smul_neg, neg_add]

/-- Closure of `PaperLib.AlgebraicGeometry.IsAffineLinearTrace` under pointwise subtraction. -/
theorem IsAffineLinearTrace.sub {f g : R → E} (hf : IsAffineLinearTrace f)
    (hg : IsAffineLinearTrace g) : IsAffineLinearTrace (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Uniqueness of slope and intercept coefficients: if $t \cdot a_1 + b_1 = t \cdot a_2 + b_2$
holds for all $t \in R$, then $a_1 = a_2$ and $b_1 = b_2$. -/
theorem eq_and_eq_of_forall_smul_add_eq {a₁ b₁ a₂ b₂ : E}
    (h : ∀ t : R, t • a₁ + b₁ = t • a₂ + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hb : b₁ = b₂ := by
    simpa only [zero_smul, zero_add] using h 0
  have ha : a₁ = a₂ := by
    have h1 := h 1
    rw [one_smul, one_smul, hb] at h1
    exact add_right_cancel h1
  exact ⟨ha, hb⟩

/-- Difference characterization of affine-linear traces: a path $f : R \to E$ into an $R$-module
with additive inverses is affine-linear if and only if $f(t) = t \cdot (f(1) - f(0)) + f(0)$ for
all $t \in R$. -/
theorem isAffineLinearTrace_iff_eq_sub_smul_add {f : R → E} :
    IsAffineLinearTrace f ↔ ∀ t : R, f t = t • (f 1 - f 0) + f 0 := by
  refine ⟨fun ⟨a, b, hab⟩ t ↦ ?_, fun h ↦ ⟨f 1 - f 0, f 0, h⟩⟩
  have h0 : f 0 = b := by
    simpa only [zero_smul, zero_add] using hab 0
  have h1 : f 1 - f 0 = a := by
    rw [hab 1, one_smul, h0, add_sub_cancel_right]
  rw [h1, h0, hab t]

/-- Complement closure of affine-linear subset traces: if $S \subseteq W$ and both $W$ and $S$
have affine-linear subset traces, then $W \setminus S$ also has an affine-linear subset trace. -/
theorem IsAffineLinearTrace.subsetTrace_sdiff {α : Type*} [DecidableEq α] {wt : α → R → E}
    {S W : Finset α} (hSW : S ⊆ W) (hW : IsAffineLinearTrace (subsetTrace wt W))
    (hS : IsAffineLinearTrace (subsetTrace wt S)) :
    IsAffineLinearTrace (subsetTrace wt (W \ S)) := by
  rw [PaperLib.AlgebraicGeometry.subsetTrace_sdiff wt hSW]
  exact hW.sub hS

end AffineLinearSemiringGroup

section AffineLinearRingGroup

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- Every bundled $R$-affine map $\varphi : R \to^{\mathrm{a}}_R E$ has an affine-linear underlying
trace path. -/
theorem isAffineLinearTrace_coe_affineMap (φ : R →ᵃ[R] E) : IsAffineLinearTrace (⇑φ) := by
  refine ⟨φ.linear 1, φ 0, fun t ↦ ?_⟩
  have ht : φ t = (φ.linear + fun _ : R ↦ φ 0) t := congrFun φ.decomp t
  rw [ht, Pi.add_apply]
  congr 1
  simpa only [smul_eq_mul, mul_one] using φ.linear.map_smul t (1 : R)

/-- Over a ring $R$ and an $R$-module $E$ with additive inverses, a map $f : R \to E$ has
affine-linear trace if and only if it is the underlying function of an $R$-affine map
`R →ᵃ[R] E`. -/
theorem isAffineLinearTrace_iff_exists_affineMap {f : R → E} :
    IsAffineLinearTrace f ↔ ∃ φ : R →ᵃ[R] E, ⇑φ = f := by
  refine ⟨fun ⟨a, b, hab⟩ ↦ ?_, ?_⟩
  · refine ⟨((LinearMap.id : R →ₗ[R] R).smulRight a).toAffineMap + AffineMap.const R R b, ?_⟩
    ext t
    simp only [add_apply, LinearMap.coe_toAffineMap, LinearMap.coe_smulRight, LinearMap.id_coe,
      id_eq, AffineMap.const_apply, hab t]
  · rintro ⟨φ, rfl⟩
    exact isAffineLinearTrace_coe_affineMap φ

end AffineLinearRingGroup

section BiUnionTraces

variable {α ι R E : Type*} [DecidableEq α] [Semiring R] [AddCommMonoid E] [Module R E]

/-- Explicit formula for the subset trace of a pairwise disjoint union of affine-linear witness
components. -/
theorem subsetTrace_biUnion_eq (wt : α → R → E) {J : Finset ι} (Wcomp : ι → Finset α)
    (hdisj : (J : Set ι).PairwiseDisjoint Wcomp) {a b : ι → E}
    (hcomp : ∀ i ∈ J, ∀ t : R, subsetTrace wt (Wcomp i) t = t • a i + b i) (t : R) :
    subsetTrace wt (J.biUnion Wcomp) t = t • (∑ i ∈ J, a i) + ∑ i ∈ J, b i := by
  rw [subsetTrace_apply, Finset.sum_biUnion hdisj]
  exact (Finset.sum_congr rfl fun i hi ↦ hcomp i hi t).trans
    (by rw [Finset.sum_add_distrib, ← Finset.smul_sum])

/-- Any pairwise disjoint union of component witness sets with affine-linear traces also has an
affine-linear trace. -/
theorem isAffineLinearTrace_subsetTrace_biUnion {wt : α → R → E} {J : Finset ι}
    {Wcomp : ι → Finset α} (hdisj : (J : Set ι).PairwiseDisjoint Wcomp)
    (hcomp : ∀ i ∈ J, IsAffineLinearTrace (subsetTrace wt (Wcomp i))) :
    IsAffineLinearTrace (subsetTrace wt (J.biUnion Wcomp)) := by
  have heq : subsetTrace wt (J.biUnion Wcomp) = ∑ i ∈ J, subsetTrace wt (Wcomp i) := by
    ext t
    simp only [subsetTrace_apply, Finset.sum_biUnion hdisj, Finset.sum_apply]
  rw [heq]
  exact isAffineLinearTrace_sum J hcomp

end BiUnionTraces

section GenericTraceFamily

variable {α ι R E : Type*} [DecidableEq α] [CommRing R] [AddCommGroup E] [Module R E]

/-- Algebraic generic trace-test predicate on a finite family of subsets $\{W_i\}_{i \in I}$:
1. the components $\{W_i\}_{i \in I}$ are pairwise disjoint;
2. each component trace $\mathrm{Tr}(W_i, \cdot)$ belongs to `affineLinearTraceSubmodule R E`;
3. for every representative choice $r : \iota \to \alpha$ with $r(i) \in W_i$ whenever
   $W_i \neq \emptyset$, the punctured family
   $\{q(w_t(w)) \mid w \in \bigsqcup_{i \in I} (W_i \setminus \{r(i)\})\}$ is
   $\mathbb{Z}$-linearly independent in `(R → E) ⧸ affineLinearTraceSubmodule R E`. -/
def IsGenericTraceFamily (wt : α → R → E) (I : Finset ι) (Wcomp : ι → Finset α) : Prop :=
  (I : Set ι).PairwiseDisjoint Wcomp ∧
    (∀ i ∈ I, subsetTrace wt (Wcomp i) ∈ affineLinearTraceSubmodule R E) ∧
    ∀ rep : ι → α, (∀ i ∈ I, (Wcomp i).Nonempty → rep i ∈ Wcomp i) →
      LinearIndependent ℤ
        (fun w : (I.biUnion fun i ↦ (Wcomp i).erase (rep i)) ↦
          (affineLinearTraceSubmodule R E).mkQ (wt w.1))

/-- Logical characterization of `PaperLib.AlgebraicGeometry.IsGenericTraceFamily`. -/
@[grind =]
lemma isGenericTraceFamily_iff (wt : α → R → E) (I : Finset ι) (Wcomp : ι → Finset α) :
    IsGenericTraceFamily wt I Wcomp ↔
      (I : Set ι).PairwiseDisjoint Wcomp ∧
        (∀ i ∈ I, subsetTrace wt (Wcomp i) ∈ affineLinearTraceSubmodule R E) ∧
        ∀ rep : ι → α, (∀ i ∈ I, (Wcomp i).Nonempty → rep i ∈ Wcomp i) →
          LinearIndependent ℤ
            (fun w : (I.biUnion fun i ↦ (Wcomp i).erase (rep i)) ↦
              (affineLinearTraceSubmodule R E).mkQ (wt w.1)) :=
  Iff.rfl

omit [DecidableEq α] [CommRing R] [Module R E] in
private lemma subsetTrace_eq_sum (wt : α → R → E) (S : Finset α) :
    subsetTrace wt S = ∑ w ∈ S, wt w := by
  ext t
  simp only [subsetTrace_apply, Finset.sum_apply]

private lemma sum_component_zsmul_mkQ_eq_erase {wt : α → R → E} {W : Finset α}
    (hW : subsetTrace wt W ∈ affineLinearTraceSubmodule R E) {r : α}
    (hr : W.Nonempty → r ∈ W) (c : α → ℤ) :
    (∑ w ∈ W, c w • (affineLinearTraceSubmodule R E).mkQ (wt w)) =
      ∑ w ∈ W.erase r, (c w - c r) • (affineLinearTraceSubmodule R E).mkQ (wt w) := by
  by_cases hne : W.Nonempty
  · have hmem : r ∈ W := hr hne
    have hzero :
        (∑ w ∈ W, (affineLinearTraceSubmodule R E).mkQ (wt w)) = 0 := by
      rw [← map_sum, ← subsetTrace_eq_sum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hW
    have hsplit :
        (∑ w ∈ W, (c w - c r) • (affineLinearTraceSubmodule R E).mkQ (wt w)) =
          (∑ w ∈ W, c w • (affineLinearTraceSubmodule R E).mkQ (wt w)) -
            c r • (∑ w ∈ W, (affineLinearTraceSubmodule R E).mkQ (wt w)) := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      exact sub_smul (c w) (c r) _
    rw [hzero, smul_zero, sub_zero] at hsplit
    rw [← hsplit, ← Finset.add_sum_erase W
      (fun w ↦ (c w - c r) • (affineLinearTraceSubmodule R E).mkQ (wt w)) hmem,
      sub_self, zero_smul, zero_add]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.erase_empty]
    simp only [Finset.sum_empty]

private lemma sum_biUnion_zsmul_mkQ_eq_erase {wt : α → R → E} {I : Finset ι}
    {Wcomp : ι → Finset α} (hdisj : (I : Set ι).PairwiseDisjoint Wcomp)
    (hcomp : ∀ i ∈ I, subsetTrace wt (Wcomp i) ∈ affineLinearTraceSubmodule R E)
    {rep : ι → α} (hrep : ∀ i ∈ I, (Wcomp i).Nonempty → rep i ∈ Wcomp i) (c : α → ℤ) :
    (∑ w ∈ I.biUnion Wcomp, c w • (affineLinearTraceSubmodule R E).mkQ (wt w)) =
      ∑ i ∈ I, ∑ w ∈ (Wcomp i).erase (rep i),
        (c w - c (rep i)) • (affineLinearTraceSubmodule R E).mkQ (wt w) := by
  rw [Finset.sum_biUnion hdisj]
  exact Finset.sum_congr rfl fun i hi ↦
    sum_component_zsmul_mkQ_eq_erase (hcomp i hi) (hrep i hi) c

private lemma eq_on_component_of_single_linearIndependent {wt : α → R → E} {I : Finset ι}
    {Wcomp : ι → Finset α} (hdisj : (I : Set ι).PairwiseDisjoint Wcomp)
    (hcomp : ∀ i ∈ I, subsetTrace wt (Wcomp i) ∈ affineLinearTraceSubmodule R E)
    {rep : ι → α} (hrep : ∀ i ∈ I, (Wcomp i).Nonempty → rep i ∈ Wcomp i)
    (hli : LinearIndependent ℤ
      (fun w : (I.biUnion fun i ↦ (Wcomp i).erase (rep i)) ↦
        (affineLinearTraceSubmodule R E).mkQ (wt w.1)))
    {c : α → ℤ}
    (hc : (∑ w ∈ I.biUnion Wcomp, c w • (affineLinearTraceSubmodule R E).mkQ (wt w)) = 0) :
    ∀ i ∈ I, ∀ u ∈ Wcomp i, ∀ v ∈ Wcomp i, c u = c v := by
  classical
  let W₀ : Finset α := I.biUnion fun i ↦ (Wcomp i).erase (rep i)
  let g : W₀ → ℤ := fun x ↦
    ∑ i ∈ I, if x.1 ∈ (Wcomp i).erase (rep i) then c x.1 - c (rep i) else 0
  have hsum_g :
      (∑ x ∈ (Finset.univ : Finset W₀),
          g x • (affineLinearTraceSubmodule R E).mkQ (wt x.1)) = 0 := by
    calc
      (∑ x ∈ (Finset.univ : Finset W₀),
          g x • (affineLinearTraceSubmodule R E).mkQ (wt x.1))
          = ∑ w ∈ W₀,
              (∑ i ∈ I, if w ∈ (Wcomp i).erase (rep i) then c w - c (rep i) else 0) •
                (affineLinearTraceSubmodule R E).mkQ (wt w) := by
            simpa [g] using
              (Finset.sum_coe_sort W₀ fun w ↦
                (∑ i ∈ I, if w ∈ (Wcomp i).erase (rep i) then c w - c (rep i) else 0) •
                  (affineLinearTraceSubmodule R E).mkQ (wt w))
      _ = ∑ w ∈ W₀, ∑ i ∈ I,
            if w ∈ (Wcomp i).erase (rep i) then
              (c w - c (rep i)) • (affineLinearTraceSubmodule R E).mkQ (wt w)
            else 0 := by
          have hsum_smul (s : Finset ι) (f : ι → ℤ)
              (z : (R → E) ⧸ affineLinearTraceSubmodule R E) :
              (∑ i ∈ s, f i) • z = ∑ i ∈ s, f i • z := by
            induction s using Finset.induction_on with
            | empty => simp only [Finset.sum_empty, zero_smul]
            | @insert i s his ih => simp only [Finset.sum_insert his, add_smul, ih]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [hsum_smul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> simp only [zero_smul]
      _ = ∑ i ∈ I, ∑ w ∈ W₀,
            if w ∈ (Wcomp i).erase (rep i) then
              (c w - c (rep i)) • (affineLinearTraceSubmodule R E).mkQ (wt w)
            else 0 := Finset.sum_comm
      _ = ∑ i ∈ I, ∑ w ∈ (Wcomp i).erase (rep i),
            (c w - c (rep i)) • (affineLinearTraceSubmodule R E).mkQ (wt w) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext w
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          intro hw
          exact Finset.mem_biUnion.mpr ⟨i, hi, hw⟩
      _ = 0 := by
          rw [← sum_biUnion_zsmul_mkQ_eq_erase hdisj hcomp hrep c]
          exact hc
  have hg_zero : ∀ x : W₀, g x = 0 := fun x ↦
    (linearIndependent_iff'.mp hli) Finset.univ g hsum_g x (Finset.mem_univ x)
  have hconst_rep : ∀ i ∈ I, ∀ w ∈ Wcomp i, c w = c (rep i) := by
    intro i hi w hw
    by_cases hwr : w = rep i
    · rw [hwr]
    · have hwe : w ∈ (Wcomp i).erase (rep i) := Finset.mem_erase.mpr ⟨hwr, hw⟩
      have hw₀ : w ∈ W₀ := Finset.mem_biUnion.mpr ⟨i, hi, hwe⟩
      have hx : g ⟨w, hw₀⟩ = c w - c (rep i) := by
        dsimp only [g]
        rw [Finset.sum_eq_single i]
        · simp only [hwe, ↓reduceIte]
        · intro j hj hji
          have hdj : Disjoint (Wcomp j) (Wcomp i) := hdisj hj hi hji
          have hnj : w ∉ (Wcomp j).erase (rep j) := fun hmem ↦
            Finset.disjoint_left.mp hdj (Finset.mem_erase.mp hmem).2 hw
          simp only [hnj, ↓reduceIte]
        · intro hi_abs
          exact False.elim (hi_abs hi)
      have hsub : c w - c (rep i) = 0 := hx.symm.trans (hg_zero ⟨w, hw₀⟩)
      exact sub_eq_zero.mp hsub
  intro i hi u hu v hv
  exact (hconst_rep i hi u hu).trans (hconst_rep i hi v hv).symm

private lemma linearIndependent_of_forall_zsmul_eq_on_component {wt : α → R → E} {I : Finset ι}
    {Wcomp : ι → Finset α} (hdisj : (I : Set ι).PairwiseDisjoint Wcomp)
    (hker : ∀ c : α → ℤ,
      (∑ w ∈ I.biUnion Wcomp, c w • (affineLinearTraceSubmodule R E).mkQ (wt w)) = 0 →
      ∀ i ∈ I, ∀ u ∈ Wcomp i, ∀ v ∈ Wcomp i, c u = c v)
    (rep : ι → α) (hrep : ∀ i ∈ I, (Wcomp i).Nonempty → rep i ∈ Wcomp i) :
    LinearIndependent ℤ
      (fun w : (I.biUnion fun i ↦ (Wcomp i).erase (rep i)) ↦
        (affineLinearTraceSubmodule R E).mkQ (wt w.1)) := by
  let W₀ : Finset α := I.biUnion fun i ↦ (Wcomp i).erase (rep i)
  rw [linearIndependent_iff']
  intro s g hg x hxs
  let c : α → ℤ := fun w ↦
    if hw : w ∈ W₀ then if (⟨w, hw⟩ : W₀) ∈ s then g ⟨w, hw⟩ else 0 else 0
  have hc_sum :
      (∑ w ∈ I.biUnion Wcomp, c w • (affineLinearTraceSubmodule R E).mkQ (wt w)) = 0 := by
    have hsub : W₀ ⊆ I.biUnion Wcomp := Finset.biUnion_mono fun i _ ↦ Finset.erase_subset _ _
    have hfilter :
        (∑ w ∈ I.biUnion Wcomp, c w • (affineLinearTraceSubmodule R E).mkQ (wt w)) =
          ∑ w ∈ W₀, c w • (affineLinearTraceSubmodule R E).mkQ (wt w) := by
      rw [← Finset.sum_subset hsub]
      intro w _ hnw
      simp only [c, hnw, ↓reduceDIte, zero_smul]
    rw [hfilter, ← Finset.sum_coe_sort W₀
      (fun w ↦ c w • (affineLinearTraceSubmodule R E).mkQ (wt w))]
    have hs_sum :
        (∑ y : W₀, c y.1 • (affineLinearTraceSubmodule R E).mkQ (wt y.1)) =
          ∑ y ∈ s, g y • (affineLinearTraceSubmodule R E).mkQ (wt y.1) := by
      rw [← Finset.sum_subset (Finset.subset_univ s)]
      · refine Finset.sum_congr rfl fun y hy ↦ ?_
        dsimp only [c]
        split_ifs <;> simp_all
      · intro y _ hny
        dsimp only [c]
        split_ifs <;> simp_all
    exact hs_sum.trans hg
  rcases Finset.mem_biUnion.mp x.2 with ⟨i, hiI, hxi⟩
  have hxW : x.1 ∈ Wcomp i := (Finset.mem_erase.mp hxi).2
  have hriW : rep i ∈ Wcomp i := hrep i hiI ⟨x.1, hxW⟩
  have hri_not : rep i ∉ W₀ := by
    intro hmem
    rcases Finset.mem_biUnion.mp hmem with ⟨j, hjI, hrj⟩
    by_cases hji : j = i
    · subst hji
      exact (Finset.mem_erase.mp hrj).1 rfl
    · exact Finset.disjoint_left.mp (hdisj hjI hiI hji) (Finset.mem_erase.mp hrj).2 hriW
  have hc_rep : c (rep i) = 0 := by
    simp only [c, hri_not, ↓reduceDIte]
  have hc_x : c x.1 = g x := by
    have hxW₀ : x.1 ∈ W₀ := x.2
    dsimp only [c]
    split_ifs
    simp_all
  rw [← hc_x, hker c hc_sum i hiI x.1 hxW (rep i) hriW, hc_rep]

/-- Single-representative criterion for `PaperLib.AlgebraicGeometry.IsGenericTraceFamily`:
if `{Wcomp i}_{i ∈ I}` are pairwise disjoint with component traces in
`affineLinearTraceSubmodule R E`, and deleting a single chosen representative `rep i` from each
nonempty component yields a `ℤ`-linearly independent family in the quotient module
`(R → E) ⧸ affineLinearTraceSubmodule R E`, then `IsGenericTraceFamily wt I Wcomp` holds. -/
theorem isGenericTraceFamily_of_linearIndependent_mkQ {wt : α → R → E} {I : Finset ι}
    {Wcomp : ι → Finset α} (hdisj : (I : Set ι).PairwiseDisjoint Wcomp)
    (hcomp : ∀ i ∈ I, subsetTrace wt (Wcomp i) ∈ affineLinearTraceSubmodule R E)
    (rep : ι → α) (hrep : ∀ i ∈ I, (Wcomp i).Nonempty → rep i ∈ Wcomp i)
    (hli : LinearIndependent ℤ
      (fun w : (I.biUnion fun i ↦ (Wcomp i).erase (rep i)) ↦
        (affineLinearTraceSubmodule R E).mkQ (wt w.1))) :
    IsGenericTraceFamily wt I Wcomp := by
  refine ⟨hdisj, hcomp, fun rep' hrep' ↦ ?_⟩
  exact linearIndependent_of_forall_zsmul_eq_on_component hdisj
    (fun _ hc ↦ eq_on_component_of_single_linearIndependent hdisj hcomp hrep hli hc) rep' hrep'

/-- Over a characteristic-zero commutative ring `R`, `R`-linear independence of a single
representative-punctured family in `(R → E) ⧸ affineLinearTraceSubmodule R E` implies
`PaperLib.AlgebraicGeometry.IsGenericTraceFamily`. -/
theorem isGenericTraceFamily_of_linearIndependent_mkQ_ring [CharZero R] {wt : α → R → E}
    {I : Finset ι} {Wcomp : ι → Finset α} (hdisj : (I : Set ι).PairwiseDisjoint Wcomp)
    (hcomp : ∀ i ∈ I, subsetTrace wt (Wcomp i) ∈ affineLinearTraceSubmodule R E)
    (rep : ι → α) (hrep : ∀ i ∈ I, (Wcomp i).Nonempty → rep i ∈ Wcomp i)
    (hli : LinearIndependent R
      (fun w : (I.biUnion fun i ↦ (Wcomp i).erase (rep i)) ↦
        (affineLinearTraceSubmodule R E).mkQ (wt w.1))) :
    IsGenericTraceFamily wt I Wcomp := by
  refine isGenericTraceFamily_of_linearIndependent_mkQ hdisj hcomp rep hrep ?_
  rw [linearIndependent_iff']
  intro s g hg x hxs
  have hgR :
      (∑ y ∈ s, ((g y : ℤ) : R) • (affineLinearTraceSubmodule R E).mkQ (wt y.1)) = 0 := by
    simpa only [Int.cast_smul_eq_zsmul] using hg
  have hcast : ((g x : ℤ) : R) = 0 := (linearIndependent_iff'.mp hli) s _ hgR x hxs
  exact Int.cast_injective (by simpa only [Int.cast_zero] using hcast)

/-- Choice-free kernel property of `PaperLib.AlgebraicGeometry.IsGenericTraceFamily`: any
`ℤ`-linear relation among the quotient classes `{mkQ (wt w) | w ∈ I.biUnion Wcomp}` in
`(R → E) ⧸ affineLinearTraceSubmodule R E` must have constant coefficients on every component
`Wcomp i` (`i ∈ I`). -/
theorem IsGenericTraceFamily.eq_on_component_of_sum_zsmul_mkQ_eq_zero {wt : α → R → E}
    {I : Finset ι} {Wcomp : ι → Finset α} (hgen : IsGenericTraceFamily wt I Wcomp)
    {c : α → ℤ}
    (hc : (∑ w ∈ I.biUnion Wcomp, c w • (affineLinearTraceSubmodule R E).mkQ (wt w)) = 0) :
    ∀ i ∈ I, ∀ u ∈ Wcomp i, ∀ v ∈ Wcomp i, c u = c v := by
  by_cases hnonempty : ∃ i ∈ I, (Wcomp i).Nonempty
  · rcases hnonempty with ⟨i₀, _, x₀, _⟩
    classical
    let rep : ι → α := fun i ↦ if h : (Wcomp i).Nonempty then h.choose else x₀
    have hrep : ∀ i ∈ I, (Wcomp i).Nonempty → rep i ∈ Wcomp i := by
      intro i _ hne
      dsimp only [rep]
      split_ifs
      exact hne.choose_spec
    exact eq_on_component_of_single_linearIndependent hgen.1 hgen.2.1 hrep (hgen.2.2 rep hrep) hc
  · intro i hi u hu
    exact False.elim (hnonempty ⟨i, hi, u, hu⟩)

/-- Equivalence between `PaperLib.AlgebraicGeometry.IsGenericTraceFamily` and the choice-free
component-constant kernel criterion in `(R → E) ⧸ affineLinearTraceSubmodule R E`. -/
theorem isGenericTraceFamily_iff_forall_zsmul_eq_on_component (wt : α → R → E) (I : Finset ι)
    (Wcomp : ι → Finset α) :
    IsGenericTraceFamily wt I Wcomp ↔
      (I : Set ι).PairwiseDisjoint Wcomp ∧
        (∀ i ∈ I, subsetTrace wt (Wcomp i) ∈ affineLinearTraceSubmodule R E) ∧
        ∀ c : α → ℤ,
          (∑ w ∈ I.biUnion Wcomp, c w • (affineLinearTraceSubmodule R E).mkQ (wt w)) = 0 →
          ∀ i ∈ I, ∀ u ∈ Wcomp i, ∀ v ∈ Wcomp i, c u = c v := by
  refine ⟨fun hgen ↦ ⟨hgen.1, hgen.2.1, fun _ hc ↦
    hgen.eq_on_component_of_sum_zsmul_mkQ_eq_zero hc⟩, ?_⟩
  rintro ⟨hdisj, hcomp, hker⟩
  exact ⟨hdisj, hcomp, linearIndependent_of_forall_zsmul_eq_on_component hdisj hker⟩

/-- Component-saturation property derived from `PaperLib.AlgebraicGeometry.IsGenericTraceFamily`:
if $S \subseteq \bigsqcup_{i \in I} W_i$ has affine-linear trace and contains some $w \in W_i$,
then $W_i \subseteq S$. -/
theorem IsGenericTraceFamily.subset_of_mem_of_isAffineLinearTrace {wt : α → R → E} {I : Finset ι}
    {Wcomp : ι → Finset α} (hgen : IsGenericTraceFamily wt I Wcomp) {S : Finset α}
    (hSW : S ⊆ I.biUnion Wcomp) (htr : IsAffineLinearTrace (subsetTrace wt S)) {i : ι}
    (hiI : i ∈ I) {w : α} (hwi : w ∈ Wcomp i) (hwS : w ∈ S) : Wcomp i ⊆ S := by
  classical
  let c : α → ℤ := fun x ↦ if x ∈ S then 1 else 0
  have hsum :
      (∑ x ∈ I.biUnion Wcomp, c x • (affineLinearTraceSubmodule R E).mkQ (wt x)) = 0 := by
    have hsplit :
        (∑ x ∈ I.biUnion Wcomp, c x • (affineLinearTraceSubmodule R E).mkQ (wt x)) =
          ∑ x ∈ S, (affineLinearTraceSubmodule R E).mkQ (wt x) := by
      rw [← Finset.sum_subset hSW]
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp only [c, hx, ↓reduceIte, one_smul]
      · intro x _ hxS
        simp only [c, hxS, ↓reduceIte, zero_smul]
    rw [hsplit, ← map_sum, ← subsetTrace_eq_sum, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact htr
  intro x hx
  have hcx : c x = c w := hgen.eq_on_component_of_sum_zsmul_mkQ_eq_zero hsum i hiI x hx w hwi
  dsimp only [c] at hcx
  by_contra hxS
  split_ifs at hcx <;> contradiction

/-- Affine-linear trace test characterization for subsets of $\bigsqcup_{i \in I} W_i$: given a
generic trace family on $\{W_i\}_{i \in I}$, a subset $S \subseteq \bigsqcup_{i \in I} W_i$ has
affine-linear trace if and only if $S = \bigsqcup_{i \in J} W_i$ for some $J \subseteq I$. -/
theorem IsGenericTraceFamily.isAffineLinearTrace_subsetTrace_iff {wt : α → R → E} {I : Finset ι}
    {Wcomp : ι → Finset α} (hgen : IsGenericTraceFamily wt I Wcomp) {S : Finset α}
    (hSW : S ⊆ I.biUnion Wcomp) :
    IsAffineLinearTrace (subsetTrace wt S) ↔ ∃ J ⊆ I, S = J.biUnion Wcomp := by
  classical
  refine ⟨fun htr ↦ ⟨{i ∈ I | (S ∩ Wcomp i).Nonempty}, Finset.filter_subset _ I, ?_⟩, ?_⟩
  · ext w
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.Nonempty, Finset.mem_inter]
    refine ⟨fun hwS ↦ ?_, fun ⟨i, ⟨hiI, w₀, hw₀S, hw₀i⟩, hwi⟩ ↦
      hgen.subset_of_mem_of_isAffineLinearTrace hSW htr hiI hw₀i hw₀S hwi⟩
    rcases Finset.mem_biUnion.mp (hSW hwS) with ⟨i, hiI, hwi⟩
    exact ⟨i, ⟨hiI, w, hwS, hwi⟩, hwi⟩
  · rintro ⟨J, hJI, rfl⟩
    exact isAffineLinearTrace_subsetTrace_biUnion (hgen.1.subset hJI)
      fun i hi ↦ hgen.2.1 i (hJI hi)

/-- Combined subset and affine-linear trace characterization: for a generic trace family on
$\{W_i\}_{i \in I}$, a finite set $S$ satisfies both $S \subseteq \bigsqcup_{i \in I} W_i$ and
`IsAffineLinearTrace (subsetTrace wt S)` if and only if $S = \bigsqcup_{i \in J} W_i$ for some
$J \subseteq I$. -/
theorem IsGenericTraceFamily.subset_and_isAffineLinearTrace_iff {wt : α → R → E} {I : Finset ι}
    {Wcomp : ι → Finset α} (hgen : IsGenericTraceFamily wt I Wcomp) {S : Finset α} :
    (S ⊆ I.biUnion Wcomp ∧ IsAffineLinearTrace (subsetTrace wt S)) ↔
      ∃ J ⊆ I, S = J.biUnion Wcomp := by
  refine ⟨fun ⟨hSW, htr⟩ ↦ (hgen.isAffineLinearTrace_subsetTrace_iff hSW).mp htr, ?_⟩
  rintro ⟨J, hJI, rfl⟩
  exact ⟨Finset.biUnion_subset_biUnion_of_subset_left Wcomp hJI,
    isAffineLinearTrace_subsetTrace_biUnion (hgen.1.subset hJI) fun i hi ↦ hgen.2.1 i (hJI hi)⟩

/-- Unique component-index recovery: if every witness component $W_i$ ($i \in I$) is nonempty, then
each subset $S \subseteq \bigsqcup_{i \in I} W_i$ with affine-linear trace is the union
$\bigsqcup_{i \in J} W_i$ for a unique index subset $J \subseteq I$. -/
theorem IsGenericTraceFamily.existsUnique_subset_biUnion {wt : α → R → E} {I : Finset ι}
    {Wcomp : ι → Finset α} (hgen : IsGenericTraceFamily wt I Wcomp)
    (hne : ∀ i ∈ I, (Wcomp i).Nonempty) {S : Finset α} (hSW : S ⊆ I.biUnion Wcomp)
    (htr : IsAffineLinearTrace (subsetTrace wt S)) :
    ∃! J : Finset ι, J ⊆ I ∧ S = J.biUnion Wcomp := by
  rcases (hgen.isAffineLinearTrace_subsetTrace_iff hSW).mp htr with ⟨J, hJI, hSJ⟩
  refine ⟨J, ⟨hJI, hSJ⟩, fun K ⟨hKI, hSK⟩ ↦ ?_⟩
  have hJK : J.biUnion Wcomp = K.biUnion Wcomp := hSJ.symm.trans hSK
  have hsub {A B : Finset ι} (hAB : A.biUnion Wcomp = B.biUnion Wcomp)
      (hAI : A ⊆ I) (hBI : B ⊆ I) : A ⊆ B := by
    intro i hiA
    rcases hne i (hAI hiA) with ⟨w, hwi⟩
    have hwB : w ∈ B.biUnion Wcomp := hAB ▸ Finset.mem_biUnion.mpr ⟨i, hiA, hwi⟩
    rcases Finset.mem_biUnion.mp hwB with ⟨j, hjB, hwj⟩
    by_contra hiB
    exact Finset.disjoint_left.mp
      (hgen.1 (hAI hiA) (hBI hjB) fun h ↦ hiB (h ▸ hjB)) hwi hwj
  exact Finset.Subset.antisymm (hsub hJK.symm hKI hJI) (hsub hJK hJI hKI)

/-- Irreducible component recovery via minimal nonempty affine-linear trace subsets: given a
generic trace family on pairwise disjoint nonempty witness components $\{W_i\}_{i \in I}$, a finite
subset $S$ is an inclusion-minimal nonempty subset of $\bigsqcup_{i \in I} W_i$ with affine-linear
trace if and only if $S = W_i$ for some $i \in I$. -/
theorem IsGenericTraceFamily.minimal_nonempty_isAffineLinearTrace_iff {wt : α → R → E}
    {I : Finset ι} {Wcomp : ι → Finset α} (hgen : IsGenericTraceFamily wt I Wcomp)
    (hne : ∀ i ∈ I, (Wcomp i).Nonempty) {S : Finset α} :
    (S ⊆ I.biUnion Wcomp ∧ S.Nonempty ∧ IsAffineLinearTrace (subsetTrace wt S) ∧
        ∀ S' ⊆ S, S'.Nonempty → IsAffineLinearTrace (subsetTrace wt S') → S' = S) ↔
      ∃ i ∈ I, S = Wcomp i := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hSW, hSne, htr, hmin⟩
    rcases hSne with ⟨w, hwS⟩
    rcases Finset.mem_biUnion.mp (hSW hwS) with ⟨i, hiI, hwi⟩
    have hiS : Wcomp i ⊆ S := hgen.subset_of_mem_of_isAffineLinearTrace hSW htr hiI hwi hwS
    exact ⟨i, hiI, (hmin (Wcomp i) hiS (hne i hiI) (hgen.2.1 i hiI)).symm⟩
  · rintro ⟨i, hiI, rfl⟩
    refine ⟨Finset.subset_biUnion_of_mem Wcomp hiI, hne i hiI, hgen.2.1 i hiI,
      fun S' hS'i hS'ne htr' ↦ ?_⟩
    rcases hS'ne with ⟨w, hwS'⟩
    have hS'W : S' ⊆ I.biUnion Wcomp :=
      hS'i.trans (Finset.subset_biUnion_of_mem Wcomp hiI)
    exact Finset.Subset.antisymm hS'i
      (hgen.subset_of_mem_of_isAffineLinearTrace hS'W htr' hiI (hS'i hwS') hwS')

end GenericTraceFamily

end PaperLib.AlgebraicGeometry

end

section Examples

open PaperLib.AlgebraicGeometry

-- Non-vacuity and non-tautology checks for `IsAffineLinearTrace` over `ℚ`.
example : IsAffineLinearTrace (fun t : ℚ ↦ 2 * t + 3) :=
  ⟨2, 3, fun _ ↦ by simp only [smul_eq_mul]; ring⟩

example : ¬ IsAffineLinearTrace (fun t : ℚ ↦ t ^ 2) := by
  rintro ⟨a, b, h⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [smul_eq_mul] at h0 h1 h2
  linarith

-- Nontrivial multi-point, multi-component witness on `Fin 5` over `ℚ` with components
-- `W₀ = {0, 1}` (degree 2) and `W₁ = {2, 3, 4}` (degree 3): neither individual point path is
-- affine-linear, both component traces are affine-linear, and deleting `{1, 4}` leaves
-- `{t², t³, t⁴}` linearly independent modulo affine-linear paths.
private def multiPointWt (w : Fin 5) (t : ℚ) : ℚ :=
  match w with
  | 0 => t ^ 2 + t + 1
  | 1 => -t ^ 2 + 2 * t - 1
  | 2 => t ^ 3 + 1
  | 3 => t ^ 4 - t + 2
  | 4 => -t ^ 3 - t ^ 4 + 3 * t - 3

private def multiPointComp (i : Fin 2) : Finset (Fin 5) :=
  if i = 0 then {0, 1} else {2, 3, 4}

example :
    IsGenericTraceFamily multiPointWt (Finset.univ : Finset (Fin 2)) multiPointComp := by
  refine isGenericTraceFamily_of_linearIndependent_mkQ ?_ ?_
    (fun i : Fin 2 ↦ if i = 0 then 1 else 4) ?_ ?_
  · intro i _ j _ hij
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact False.elim (hij rfl)
    · decide
    · decide
    · exact False.elim (hij rfl)
  · intro i _
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · refine ⟨3, 0, fun t ↦ ?_⟩
      simp only [subsetTrace_apply, multiPointComp, ↓reduceIte,
        Finset.sum_pair (by decide : (0 : Fin 5) ≠ 1), multiPointWt, smul_eq_mul]
      ring
    · refine ⟨2, 0, fun t ↦ ?_⟩
      have h1 : (1 : Fin 2) ≠ 0 := by decide
      simp only [subsetTrace_apply, multiPointComp, h1, ↓reduceIte]
      rw [Finset.sum_insert (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
        Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4)]
      simp only [multiPointWt, smul_eq_mul]
      ring
  · intro i _ _
    fin_cases i <;> simp [multiPointComp]
  · rw [linearIndependent_iff']
    intro s g hg x hxs
    let W₀ := (Finset.univ : Finset (Fin 2)).biUnion fun i ↦
      (multiPointComp i).erase (if i = 0 then (1 : Fin 5) else 4)
    let coeff : Fin 5 → ℤ := fun w ↦ if hw : w ∈ W₀ then if ⟨w, hw⟩ ∈ s then g ⟨w, hw⟩ else 0 else 0
    have hsum0 :
        (∑ w ∈ W₀, coeff w • (affineLinearTraceSubmodule ℚ ℚ).mkQ (multiPointWt w)) = 0 := by
      rw [← Finset.sum_coe_sort W₀
        (fun w ↦ coeff w • (affineLinearTraceSubmodule ℚ ℚ).mkQ (multiPointWt w))]
      have hs :
          (∑ y : W₀, coeff y.1 • (affineLinearTraceSubmodule ℚ ℚ).mkQ (multiPointWt y.1)) =
            ∑ y ∈ s, g y • (affineLinearTraceSubmodule ℚ ℚ).mkQ (multiPointWt y.1) := by
        rw [← Finset.sum_subset (Finset.subset_univ s)]
        · refine Finset.sum_congr rfl fun y hy ↦ ?_
          dsimp only [coeff]
          split_ifs <;> simp_all
        · intro y _ hny
          dsimp only [coeff]
          split_ifs <;> simp_all
      exact hs.trans hg
    have hW₀ : W₀ = ({0, 2, 3} : Finset (Fin 5)) := by decide
    have hmem :
        (∑ w ∈ W₀, coeff w • multiPointWt w) ∈ affineLinearTraceSubmodule ℚ ℚ := by
      rw [← Submodule.Quotient.mk_eq_zero (p := affineLinearTraceSubmodule ℚ ℚ),
        ← Submodule.mkQ_apply, map_sum]
      simpa only [map_zsmul] using hsum0
    rcases hmem with ⟨a, b, hab⟩
    have hev (t : ℚ) :
        (coeff 0 : ℚ) * (t ^ 2 + t + 1) + (coeff 2 : ℚ) * (t ^ 3 + 1) +
            (coeff 3 : ℚ) * (t ^ 4 - t + 2) =
          t * a + b := by
      have ht := hab t
      rw [Finset.sum_apply, hW₀,
        Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({2, 3} : Finset (Fin 5))),
        Finset.sum_pair (by decide : (2 : Fin 5) ≠ 3)] at ht
      simp only [Pi.smul_apply, multiPointWt, zsmul_eq_mul, smul_eq_mul] at ht
      linarith
    have hm2 := hev (-2)
    have hm1 := hev (-1)
    have hz := hev 0
    have hp1 := hev 1
    have hp2 := hev 2
    have hq0 : coeff 0 = 0 := by
      have : (coeff 0 : ℚ) = 0 := by linarith
      exact_mod_cast this
    have hq2 : coeff 2 = 0 := by
      have : (coeff 2 : ℚ) = 0 := by linarith
      exact_mod_cast this
    have hq3 : coeff 3 = 0 := by
      have : (coeff 3 : ℚ) = 0 := by linarith
      exact_mod_cast this
    have hx_cases : x.1 = 0 ∨ x.1 = 2 ∨ x.1 = 3 := by
      have hxm : x.1 ∈ ({0, 2, 3} : Finset (Fin 5)) := hW₀ ▸ x.2
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hxm
    have hcx : coeff x.1 = g x := by
      dsimp only [coeff]
      split_ifs <;> simp_all
    rw [← hcx]
    rcases hx_cases with h | h | h <;> rw [h]
    · exact hq0
    · exact hq2
    · exact hq3

example : ¬ IsAffineLinearTrace (subsetTrace multiPointWt {0, 2}) := by
  rintro ⟨a, b, h⟩
  have hev (t : ℚ) : (t ^ 2 + t + 1) + (t ^ 3 + 1) = t * a + b := by
    have ht := h t
    rw [subsetTrace_apply, Finset.sum_pair (by decide : (0 : Fin 5) ≠ 2)] at ht
    simpa [multiPointWt, smul_eq_mul] using ht
  have hm1 := hev (-1)
  have h0 := hev 0
  have h1 := hev 1
  have h2 := hev 2
  linarith

-- Non-tautology witness on `Fin 4` over `ℚ`: two pairwise disjoint degree-2 components
-- `{0, 1}` (paths `t², -t²`) and `{2, 3}` (paths `t², -t²`) whose individual traces are zero
-- (hence affine-linear) and whose proper singletons are nonlinear, yet cross-component cancellation
-- `{0, 3}` violates `IsGenericTraceFamily`.
private def cancellationWt (w : Fin 4) (t : ℚ) : ℚ :=
  if w = 0 ∨ w = 2 then t ^ 2 else -t ^ 2

private def cancellationComp (i : Fin 2) : Finset (Fin 4) :=
  if i = 0 then {0, 1} else {2, 3}

example :
    ¬ IsGenericTraceFamily cancellationWt (Finset.univ : Finset (Fin 2)) cancellationComp := by
  intro hgen
  let c : Fin 4 → ℤ := fun w ↦ if w = 0 then 1 else if w = 2 then -1 else 0
  have hc :
      (∑ w ∈ (Finset.univ : Finset (Fin 2)).biUnion cancellationComp,
          c w • (affineLinearTraceSubmodule ℚ ℚ).mkQ (cancellationWt w)) = 0 := by
    have huniv :
        (Finset.univ : Finset (Fin 2)).biUnion cancellationComp = {0, 1, 2, 3} := by decide
    rw [huniv, Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
    have h02 : cancellationWt 0 = cancellationWt 2 := by
      ext t
      simp only [cancellationWt, ↓reduceIte, Fin.isValue, true_or, or_true]
    simp only [c, Fin.isValue, ↓reduceIte, one_smul, Fin.reduceEq, neg_smul, zero_smul,
      zero_add, add_zero, h02, add_neg_cancel]
  have hconst := hgen.eq_on_component_of_sum_zsmul_mkQ_eq_zero hc 0 (Finset.mem_univ 0) 0
    (by simp [cancellationComp]) 1 (by simp [cancellationComp])
  norm_num [c] at hconst

end Examples
