/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Sets.CechClosure
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Topology.Algebra.Group.Defs

import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Finite-Cover and Countable-Cover Intermediate Closure Operators

Given arbitrary set operators $c, d : \mathcal{P}(X) \to \mathcal{P}(X)$, this module defines the
finite-cover intermediate closure `PaperLib.Topology.Sets.finiteCoverClosure`
($\gamma_{\mathrm{fin}}$) and the countable-cover intermediate closure
`PaperLib.Topology.Sets.countableCoverClosure` ($\gamma_{\mathrm{cnt}}$) by intersecting
$c(\bigcup_i d(B_i))$ over all finite or countable covers $A \subseteq \bigcup_i B_i$. We establish
equivalent `Finset`-cover, exact-decomposition, and monotone-cover formulas; prove Čech and
Kuratowski closure properties, sandwich comparisons, outer simplification, and greatest Čech
closure minorant minimality; prove idempotence of countable-cover closures with outer topological
`closure` in topological additive groups under neighborhood splitting or symmetric
zero-neighborhood bases; establish `GroupWithZero` scalar homogeneity, group action equivariance,
and commutative pointwise subadditivity; and exhibit `[Nontrivial]` separation witnesses on
$\mathbb{Z}$ and $\mathbb{R}$.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Topology.Sets.finiteCoverClosure`, `PaperLib.Topology.Sets.countableCoverClosure`:
  finite-cover and countable-cover intermediate closure operators on `Set X`.

## Main results

* `PaperLib.Topology.Sets.finiteCoverClosure_eq_iInter_finset`,
  `PaperLib.Topology.Sets.finiteCoverClosure_eq_iInter_subset`,
  `PaperLib.Topology.Sets.finiteCoverClosure_eq_iInter_finset_subset`,
  `PaperLib.Topology.Sets.countableCoverClosure_eq_iInter_subset`,
  `PaperLib.Topology.Sets.countableCoverClosure_eq_iInter_monotone_of_partialUnion`,
  `PaperLib.Topology.Sets.countableCoverClosure_eq_iInter_monotone`: equivalent `Finset`,
  exact-subset, and increasing countable decomposition characterizations.
* `PaperLib.Topology.Sets.isCechClosureOp_finiteCoverClosure`,
  `PaperLib.Topology.Sets.isCechClosureOp_countableCoverClosure`,
  `PaperLib.Topology.Sets.finiteCoverClosure_idempotent`,
  `PaperLib.Topology.Sets.isKuratowskiClosureOp_finiteCoverClosure`: Čech and Kuratowski closure
  operator theorems and comparison inclusions between $c$, $\gamma_{\mathrm{cnt}}(c, d)$,
  $\gamma_{\mathrm{fin}}(c, d)$, and $d$.
* `PaperLib.Topology.Sets.finiteCoverClosure_eq_of_apply_eq`,
  `PaperLib.Topology.Sets.finiteCoverClosure_eq_of_idempotent`,
  `PaperLib.Topology.Sets.le_finiteCoverClosure_id`,
  `PaperLib.Topology.Sets.le_finiteCoverClosure`: outer simplification and greatest Čech closure
  minorant property of `finiteCoverClosure`.
* `PaperLib.Topology.Sets.countableCoverClosure_closure_idempotent`,
  `PaperLib.Topology.Sets.isKuratowskiClosureOp_countableCoverClosure_closure`,
  `PaperLib.Topology.Sets.countableCoverClosure_closure_idempotent_of_hasBasis`,
  `PaperLib.Topology.Sets.isKuratowskiClosureOp_countableCoverClosure_closure_of_hasBasis`:
  idempotence and Kuratowski property of `countableCoverClosure closure d` in topological additive
  groups.
* `PaperLib.Topology.Sets.finiteCoverClosure_smul_set_of_ne_zero`,
  `PaperLib.Topology.Sets.countableCoverClosure_smul_set_of_ne_zero`,
  `PaperLib.Topology.Sets.finiteCoverClosure_smul_set`,
  `PaperLib.Topology.Sets.countableCoverClosure_smul_set`,
  `PaperLib.Topology.Sets.finiteCoverClosure_vadd_set`,
  `PaperLib.Topology.Sets.countableCoverClosure_vadd_set`,
  `PaperLib.Topology.Sets.finiteCoverClosure_add_subset`,
  `PaperLib.Topology.Sets.countableCoverClosure_add_subset`: scalar homogeneity, action
  equivariance, and pointwise translation subadditivity.
* `PaperLib.Topology.Sets.exists_nontrivial_finiteCoverClosure_strict_between`,
  `PaperLib.Topology.Sets.exists_nontrivial_finiteCoverClosure_cech_not_kuratowski`,
  `PaperLib.Topology.Sets.exists_nontrivial_countableCoverClosure_closure_kuratowski`:
  `[Nontrivial]` positive and negative separation witnesses on $\mathbb{Z}$ and $\mathbb{R}$.

## References

* E. Čech, *Topological Spaces*, rev. ed. by Z. Frolík and M. Katětov, Publishing House of the
  Czechoslovak Academy of Sciences / Interscience, Prague–London, 1966, Ch. 3.
* [R. Engelking, *General Topology*][engelking1989] (1989), 2nd ed., Sigma Series in Pure
  Mathematics 6, Heldermann Verlag, Berlin, Ch. 1 (§1.1), ISBN 3-88538-006-4, MR1039321.
* [N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*][bourbaki1966] (1966),
  Hermann, Paris / Addison-Wesley, Ch. I & Ch. III, MR205210.

## Tags

Čech closure operator, Kuratowski closure operator, cover closure, topological group
-/

public section

open Set TopologicalSpace
open scoped Pointwise Topology

namespace PaperLib.Topology.Sets

/-! ### Definitions and equivalent cover decompositions -/

section DefsAndAlt

variable {X : Type*}

/-- For set operators $c, d : \mathcal{P}(X) \to \mathcal{P}(X)$ and $A \subseteq X$, the
**finite-cover intermediate closure** `finiteCoverClosure c d A` is the intersection of
$c\bigl(\bigcup_{k < n} d(B_k)\bigr)$ over all $n \in \mathbb{N}$ and finite indexed covers
$B : \mathrm{Fin}\, n \to \mathcal{P}(X)$ satisfying $A \subseteq \bigcup_{k < n} B_k$. -/
def finiteCoverClosure (c d : Set X → Set X) (A : Set X) : Set X :=
  ⋂ (n : ℕ) (B : Fin n → Set X) (_ : A ⊆ ⋃ k, B k), c (⋃ k, d (B k))

/-- Definitional unfolding of `PaperLib.Topology.Sets.finiteCoverClosure`. -/
lemma finiteCoverClosure_def (c d : Set X → Set X) (A : Set X) :
    finiteCoverClosure c d A =
      ⋂ (n : ℕ) (B : Fin n → Set X) (_ : A ⊆ ⋃ k, B k), c (⋃ k, d (B k)) := by rfl

/-- Membership characterization of `PaperLib.Topology.Sets.finiteCoverClosure`. -/
@[grind =]
lemma mem_finiteCoverClosure_iff {c d : Set X → Set X} {A : Set X} {x : X} :
    x ∈ finiteCoverClosure c d A ↔
      ∀ (n : ℕ) (B : Fin n → Set X), A ⊆ ⋃ k, B k → x ∈ c (⋃ k, d (B k)) := by
  simp [finiteCoverClosure]

/-- For set operators $c, d : \mathcal{P}(X) \to \mathcal{P}(X)$ and $A \subseteq X$, the
**countable-cover intermediate closure** `countableCoverClosure c d A` is the intersection of
$c\bigl(\bigcup_{n \in \mathbb{N}} d(B_n)\bigr)$ over all countable covers
$B : \mathbb{N} \to \mathcal{P}(X)$ satisfying $A \subseteq \bigcup_{n \in \mathbb{N}} B_n$. -/
def countableCoverClosure (c d : Set X → Set X) (A : Set X) : Set X :=
  ⋂ (B : ℕ → Set X) (_ : A ⊆ ⋃ n, B n), c (⋃ n, d (B n))

/-- Definitional unfolding of `PaperLib.Topology.Sets.countableCoverClosure`. -/
lemma countableCoverClosure_def (c d : Set X → Set X) (A : Set X) :
    countableCoverClosure c d A =
      ⋂ (B : ℕ → Set X) (_ : A ⊆ ⋃ n, B n), c (⋃ n, d (B n)) := by rfl

/-- Membership characterization of `PaperLib.Topology.Sets.countableCoverClosure`. -/
@[grind =]
lemma mem_countableCoverClosure_iff {c d : Set X → Set X} {A : Set X} {x : X} :
    x ∈ countableCoverClosure c d A ↔
      ∀ B : ℕ → Set X, A ⊆ ⋃ n, B n → x ∈ c (⋃ n, d (B n)) := by
  simp [countableCoverClosure]

/-- For arbitrary set operators $c, d : \mathcal{P}(X) \to \mathcal{P}(X)$, `finiteCoverClosure`
coincides with the intersection of $c\bigl(\bigcup_{S \in \mathcal{F}} d(S)\bigr)$ over all finite
families $\mathcal{F} \in \mathrm{Finset}\,\mathcal{P}(X)$ covering $A$. -/
lemma finiteCoverClosure_eq_iInter_finset (c d : Set X → Set X) (A : Set X) :
    finiteCoverClosure c d A =
      ⋂ (ℱ : Finset (Set X)) (_ : A ⊆ ⋃ S ∈ ℱ, S), c (⋃ S ∈ ℱ, d S) := by
  classical
  ext x
  simp only [mem_finiteCoverClosure_iff, mem_iInter]
  refine ⟨fun h ℱ hℱ ↦ ?_, fun h n B hB ↦ ?_⟩
  · let e : Fin ℱ.card ≃ ℱ := ℱ.equivFin.symm
    have hcov : A ⊆ ⋃ k : Fin ℱ.card, (e k : Set X) := by
      refine hℱ.trans fun y hy ↦ ?_
      rcases mem_iUnion₂.mp hy with ⟨S, hS, hyS⟩
      exact mem_iUnion.mpr ⟨e.symm ⟨S, hS⟩, by simpa using hyS⟩
    have hunion : (⋃ k : Fin ℱ.card, d (e k : Set X)) = ⋃ S ∈ ℱ, d S := by
      ext y
      simp only [mem_iUnion, exists_prop]
      exact ⟨fun ⟨k, hy⟩ ↦ ⟨(e k).1, (e k).2, hy⟩,
        fun ⟨S, hS, hy⟩ ↦ ⟨e.symm ⟨S, hS⟩, by simpa using hy⟩⟩
    simpa only [hunion] using h ℱ.card (fun k ↦ (e k : Set X)) hcov
  · let ℱ : Finset (Set X) := Finset.univ.image B
    have hcov : A ⊆ ⋃ S ∈ ℱ, S := by simpa [ℱ] using hB
    have hunion : (⋃ S ∈ ℱ, d S) = ⋃ k, d (B k) := by simp [ℱ]
    simpa only [hunion] using h ℱ hcov

/-- When both $c$ and $d$ are monotone, `finiteCoverClosure c d A` equals the intersection over
exact finite decompositions $A = \bigcup_{k < n} B_k$. -/
lemma finiteCoverClosure_eq_iInter_subset {c d : Set X → Set X} (hc : Monotone c) (hd : Monotone d)
    (A : Set X) :
    finiteCoverClosure c d A =
      ⋂ (n : ℕ) (B : Fin n → Set X) (_ : A = ⋃ k, B k), c (⋃ k, d (B k)) := by
  ext x
  simp only [mem_finiteCoverClosure_iff, mem_iInter]
  refine ⟨fun h n B hB ↦ h n B hB.le, fun h n B hB ↦ ?_⟩
  have hcov : A = ⋃ k, A ∩ B k := by
    rw [← inter_iUnion, inter_eq_self_of_subset_left hB]
  exact hc (iUnion_mono fun k ↦ hd inter_subset_right) (h n (fun k ↦ A ∩ B k) hcov)

/-- Membership characterization of `finiteCoverClosure c d A` via exact finite decompositions when
$c$ and $d$ are monotone. -/
lemma mem_finiteCoverClosure_iff_subset {c d : Set X → Set X} (hc : Monotone c) (hd : Monotone d)
    {A : Set X} {x : X} :
    x ∈ finiteCoverClosure c d A ↔
      ∀ (n : ℕ) (B : Fin n → Set X), A = ⋃ k, B k → x ∈ c (⋃ k, d (B k)) := by
  rw [finiteCoverClosure_eq_iInter_subset hc hd]
  simp

/-- When both $c$ and $d$ are monotone, `finiteCoverClosure c d A` equals the intersection over
finite families $\mathcal{F} \in \mathrm{Finset}\,\mathcal{P}(X)$ satisfying
$A = \bigcup_{S \in \mathcal{F}} S$. -/
lemma finiteCoverClosure_eq_iInter_finset_subset {c d : Set X → Set X} (hc : Monotone c)
    (hd : Monotone d) (A : Set X) :
    finiteCoverClosure c d A =
      ⋂ (ℱ : Finset (Set X)) (_ : A = ⋃ S ∈ ℱ, S), c (⋃ S ∈ ℱ, d S) := by
  classical
  rw [finiteCoverClosure_eq_iInter_finset]
  ext x
  simp only [mem_iInter]
  refine ⟨fun h ℱ hℱ ↦ h ℱ hℱ.le, fun h ℱ hℱ ↦ ?_⟩
  let ℱ' : Finset (Set X) := ℱ.image (fun S ↦ A ∩ S)
  have hcov : A = ⋃ S ∈ ℱ', S := by
    ext y
    simp only [ℱ', Finset.mem_image, mem_iUnion, exists_prop, exists_exists_and_eq_and,
      mem_inter_iff]
    exact ⟨fun hy ↦ by
      rcases mem_iUnion₂.mp (hℱ hy) with ⟨S, hS, hyS⟩
      exact ⟨S, hS, hy, hyS⟩, fun ⟨_, _, hy, _⟩ ↦ hy⟩
  have hsub : (⋃ S ∈ ℱ', d S) ⊆ ⋃ S ∈ ℱ, d S := by
    simp only [ℱ', Finset.mem_image, iUnion_exists, biUnion_and', iUnion_iUnion_eq_right]
    exact iUnion₂_mono fun S _ ↦ hd inter_subset_right
  exact hc hsub (h ℱ' hcov)

/-- When both $c$ and $d$ are monotone, `countableCoverClosure c d A` equals the intersection over
exact countable decompositions $A = \bigcup_{n \in \mathbb{N}} B_n$. -/
lemma countableCoverClosure_eq_iInter_subset {c d : Set X → Set X} (hc : Monotone c)
    (hd : Monotone d) (A : Set X) :
    countableCoverClosure c d A =
      ⋂ (B : ℕ → Set X) (_ : A = ⋃ n, B n), c (⋃ n, d (B n)) := by
  ext x
  simp only [mem_countableCoverClosure_iff, mem_iInter]
  refine ⟨fun h B hB ↦ h B hB.le, fun h B hB ↦ ?_⟩
  have hcov : A = ⋃ n, A ∩ B n := by
    rw [← inter_iUnion, inter_eq_self_of_subset_left hB]
  exact hc (iUnion_mono fun n ↦ hd inter_subset_right) (h (fun n ↦ A ∩ B n) hcov)

/-- Membership characterization of `countableCoverClosure c d A` via exact countable decompositions
when $c$ and $d$ are monotone. -/
lemma mem_countableCoverClosure_iff_subset {c d : Set X → Set X} (hc : Monotone c) (hd : Monotone d)
    {A : Set X} {x : X} :
    x ∈ countableCoverClosure c d A ↔
      ∀ B : ℕ → Set X, A = ⋃ n, B n → x ∈ c (⋃ n, d (B n)) := by
  rw [countableCoverClosure_eq_iInter_subset hc hd]
  simp

/-- If $c$ and $d$ are monotone and satisfy cumulative-union absorption
$c\bigl(\bigcup_n d(\bigcup_{k \le n} B_k)\bigr) \subseteq c\bigl(\bigcup_n d(B_n)\bigr)$ for every
sequence $(B_n)_{n \in \mathbb{N}}$, then `countableCoverClosure c d A` equals the intersection over
increasing decompositions $B_0 \subseteq B_1 \subseteq \cdots$ with
$A = \bigcup_{n \in \mathbb{N}} B_n$. -/
lemma countableCoverClosure_eq_iInter_monotone_of_partialUnion {c d : Set X → Set X}
    (hc : Monotone c) (hd : Monotone d)
    (hpart : ∀ B : ℕ → Set X, c (⋃ n, d (⋃ k ≤ n, B k)) ⊆ c (⋃ n, d (B n)))
    (A : Set X) :
    countableCoverClosure c d A =
      ⋂ (B : ℕ → Set X) (_ : Monotone B) (_ : A = ⋃ n, B n), c (⋃ n, d (B n)) := by
  rw [countableCoverClosure_eq_iInter_subset hc hd]
  ext x
  simp only [mem_iInter]
  refine ⟨fun h B _ hB ↦ h B hB, fun h B hB ↦ ?_⟩
  let B' : ℕ → Set X := fun n ↦ ⋃ k ≤ n, B k
  have hmono : Monotone B' := fun m n hmn ↦
    iUnion₂_subset fun k hk ↦ subset_iUnion₂_of_subset k (hk.trans hmn) Subset.rfl
  have hcov : A = ⋃ n, B' n := by
    refine hB.trans ?_
    ext y
    simp only [B', mem_iUnion]
    exact ⟨fun ⟨n, hy⟩ ↦ ⟨n, n, le_rfl, hy⟩, fun ⟨_, k, _, hy⟩ ↦ ⟨k, hy⟩⟩
  exact hpart B (h B' hmono hcov)

/-- `Finset.range` variant of `countableCoverClosure_eq_iInter_monotone_of_partialUnion`. -/
lemma countableCoverClosure_eq_iInter_monotone_of_finsetRange {c d : Set X → Set X}
    (hc : Monotone c) (hd : Monotone d)
    (hpart : ∀ B : ℕ → Set X, c (⋃ n, d (⋃ k ∈ Finset.range (n + 1), B k)) ⊆ c (⋃ n, d (B n)))
    (A : Set X) :
    countableCoverClosure c d A =
      ⋂ (B : ℕ → Set X) (_ : Monotone B) (_ : A = ⋃ n, B n), c (⋃ n, d (B n)) := by
  refine countableCoverClosure_eq_iInter_monotone_of_partialUnion hc hd (fun B ↦ ?_) A
  have heq : ∀ n : ℕ, (⋃ k ≤ n, B k) = ⋃ k ∈ Finset.range (n + 1), B k := fun n ↦ by
    ext y
    simp
  simpa only [heq] using hpart B

/-- When $c$ is monotone and $d$ is a Čech closure operator, `countableCoverClosure c d A` equals
the intersection over increasing decompositions $B_0 \subseteq B_1 \subseteq \cdots$ with
$A = \bigcup_{n \in \mathbb{N}} B_n$. -/
lemma countableCoverClosure_eq_iInter_monotone {c d : Set X → Set X} (hc : Monotone c)
    (hd : IsCechClosureOp d) (A : Set X) :
    countableCoverClosure c d A =
      ⋂ (B : ℕ → Set X) (_ : Monotone B) (_ : A = ⋃ n, B n), c (⋃ n, d (B n)) := by
  refine countableCoverClosure_eq_iInter_monotone_of_finsetRange hc hd.mono (fun B ↦ hc ?_) A
  refine iUnion_subset fun n ↦ ?_
  rw [hd.biUnion_finset]
  exact iUnion₂_subset fun k _ ↦ subset_iUnion (fun m ↦ d (B m)) k

end DefsAndAlt

/-! ### Closure axioms, comparisons, and idempotence -/

section AbstractProperties

variable {X : Type*}

/-- Monotonicity of `finiteCoverClosure c d` with respect to subset inclusion. -/
lemma finiteCoverClosure_mono (c d : Set X → Set X) : Monotone (finiteCoverClosure c d) :=
  fun _ _ hAA' _ hx ↦ mem_finiteCoverClosure_iff.mpr fun n B hB ↦
    mem_finiteCoverClosure_iff.mp hx n B (hAA'.trans hB)

/-- Monotonicity of `countableCoverClosure c d` with respect to subset inclusion. -/
lemma countableCoverClosure_mono (c d : Set X → Set X) : Monotone (countableCoverClosure c d) :=
  fun _ _ hAA' _ hx ↦ mem_countableCoverClosure_iff.mpr fun B hB ↦
    mem_countableCoverClosure_iff.mp hx B (hAA'.trans hB)

/-- Groundedness of `finiteCoverClosure c d` when $c(\emptyset) = \emptyset$. -/
lemma finiteCoverClosure_empty {c d : Set X → Set X} (hc : c ∅ = ∅) :
    finiteCoverClosure c d ∅ = ∅ :=
  subset_empty_iff.mp fun _ hx ↦ by
    have h0 := mem_finiteCoverClosure_iff.mp hx 0 Fin.elim0 (empty_subset _)
    simp [hc] at h0

/-- Groundedness of `countableCoverClosure c d` when $c(\emptyset) = \emptyset$ and
$d(\emptyset) = \emptyset$. -/
lemma countableCoverClosure_empty {c d : Set X → Set X} (hc : c ∅ = ∅) (hd : d ∅ = ∅) :
    countableCoverClosure c d ∅ = ∅ :=
  subset_empty_iff.mp fun _ hx ↦ by
    have h0 := mem_countableCoverClosure_iff.mp hx (fun _ ↦ ∅) (empty_subset _)
    simp [hd, hc] at h0

/-- Extensivity of `finiteCoverClosure c d` when both $c$ and $d$ are extensive. -/
lemma subset_finiteCoverClosure {c d : Set X → Set X} (hc : ∀ S : Set X, S ⊆ c S)
    (hd : ∀ S : Set X, S ⊆ d S) (A : Set X) : A ⊆ finiteCoverClosure c d A :=
  fun _ hx ↦ mem_finiteCoverClosure_iff.mpr fun _ B hB ↦
    hc _ ((iUnion_mono fun k ↦ hd (B k)) (hB hx))

/-- Extensivity of `countableCoverClosure c d` when both $c$ and $d$ are extensive. -/
lemma subset_countableCoverClosure {c d : Set X → Set X} (hc : ∀ S : Set X, S ⊆ c S)
    (hd : ∀ S : Set X, S ⊆ d S) (A : Set X) : A ⊆ countableCoverClosure c d A :=
  fun _ hx ↦ mem_countableCoverClosure_iff.mpr fun B hB ↦
    hc _ ((iUnion_mono fun n ↦ hd (B n)) (hB hx))

/-- If $c$ is a Čech closure operator and $d$ is extensive, then `finiteCoverClosure c d` is a
Čech closure operator. -/
theorem isCechClosureOp_finiteCoverClosure {c d : Set X → Set X} (hc : IsCechClosureOp c)
    (hd : ∀ S : Set X, S ⊆ d S) : IsCechClosureOp (finiteCoverClosure c d) := by
  refine isCechClosureOp_iff.mpr ⟨finiteCoverClosure_empty hc.empty,
    subset_finiteCoverClosure hc.subset hd, fun A B ↦ ?_⟩
  refine Subset.antisymm (fun x hx ↦ ?_)
    (union_subset (finiteCoverClosure_mono c d subset_union_left)
      (finiteCoverClosure_mono c d subset_union_right))
  by_contra hnot
  rw [mem_union, not_or] at hnot
  rcases hnot with ⟨hxA, hxB⟩
  rw [mem_finiteCoverClosure_iff] at hxA hxB
  push Not at hxA hxB
  rcases hxA with ⟨n, F, hF, hxF⟩
  rcases hxB with ⟨m, G, hG, hxG⟩
  let H : Fin (n + m) → Set X := Fin.append F G
  have hcov : A ∪ B ⊆ ⋃ k, H k := by
    refine union_subset (hF.trans (iUnion_subset fun i ↦ ?_))
      (hG.trans (iUnion_subset fun j ↦ ?_))
    · exact subset_iUnion_of_subset (Fin.castAdd m i) (by simp [H])
    · exact subset_iUnion_of_subset (Fin.natAdd n j) (by simp [H])
  have hunion : (⋃ k, d (H k)) ⊆ (⋃ i, d (F i)) ∪ ⋃ j, d (G j) := by
    refine iUnion_subset fun k ↦ ?_
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · exact subset_union_of_subset_left (subset_iUnion_of_subset i (by simp [H])) _
    · exact subset_union_of_subset_right (subset_iUnion_of_subset j (by simp [H])) _
  have hmem := hc.mono hunion (mem_finiteCoverClosure_iff.mp hx (n + m) H hcov)
  rw [hc.union, mem_union] at hmem
  exact hmem.elim hxF hxG

/-- If $c$ is a Čech closure operator, $d(\emptyset) = \emptyset$, and $d$ is extensive, then
`countableCoverClosure c d` is a Čech closure operator. -/
theorem isCechClosureOp_countableCoverClosure {c d : Set X → Set X} (hc : IsCechClosureOp c)
    (hd0 : d ∅ = ∅) (hd : ∀ S : Set X, S ⊆ d S) :
    IsCechClosureOp (countableCoverClosure c d) := by
  refine isCechClosureOp_iff.mpr ⟨countableCoverClosure_empty hc.empty hd0,
    subset_countableCoverClosure hc.subset hd, fun A B ↦ ?_⟩
  refine Subset.antisymm (fun x hx ↦ ?_)
    (union_subset (countableCoverClosure_mono c d subset_union_left)
      (countableCoverClosure_mono c d subset_union_right))
  by_contra hnot
  rw [mem_union, not_or] at hnot
  rcases hnot with ⟨hxA, hxB⟩
  rw [mem_countableCoverClosure_iff] at hxA hxB
  push Not at hxA hxB
  rcases hxA with ⟨F, hF, hxF⟩
  rcases hxB with ⟨G, hG, hxG⟩
  let H : ℕ → Set X := fun n ↦ if n % 2 = 0 then F (n / 2) else G (n / 2)
  have hHeven : ∀ m : ℕ, H (2 * m) = F m := fun m ↦ by simp [H]
  have hHodd : ∀ m : ℕ, H (2 * m + 1) = G m := fun m ↦ by
    simp [H, show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]
  have hcov : A ∪ B ⊆ ⋃ n, H n := by
    refine union_subset (hF.trans (iUnion_subset fun m ↦ ?_))
      (hG.trans (iUnion_subset fun m ↦ ?_))
    · exact subset_iUnion_of_subset (2 * m) (hHeven m).ge
    · exact subset_iUnion_of_subset (2 * m + 1) (hHodd m).ge
  have hunion : (⋃ n, d (H n)) ⊆ (⋃ m, d (F m)) ∪ ⋃ m, d (G m) := by
    refine iUnion_subset fun n ↦ ?_
    by_cases hpar : n % 2 = 0
    · exact subset_union_of_subset_left
        (subset_iUnion_of_subset (n / 2) (by simp [H, hpar])) _
    · exact subset_union_of_subset_right
        (subset_iUnion_of_subset (n / 2) (by simp [H, hpar])) _
  have hmem := hc.mono hunion (mem_countableCoverClosure_iff.mp hx H hcov)
  rw [hc.union, mem_union] at hmem
  exact hmem.elim hxF hxG

/-- For arbitrary set operators $c, d$ and $A \subseteq X$, the one-set cover yields
$\gamma_{\mathrm{fin}}(c, d)(A) \subseteq c(d(A))$. -/
lemma finiteCoverClosure_subset_comp (c d : Set X → Set X) (A : Set X) :
    finiteCoverClosure c d A ⊆ c (d A) :=
  fun _ hx ↦ by
    simpa only [iUnion_const] using
      mem_finiteCoverClosure_iff.mp hx 1 (fun _ ↦ A) (subset_iUnion (fun _ : Fin 1 ↦ A) 0)

/-- For arbitrary set operators $c, d$ and $A \subseteq X$, the constant countable cover yields
$\gamma_{\mathrm{cnt}}(c, d)(A) \subseteq c(d(A))$. -/
lemma countableCoverClosure_subset_comp (c d : Set X → Set X) (A : Set X) :
    countableCoverClosure c d A ⊆ c (d A) :=
  fun _ hx ↦ by
    simpa only [iUnion_const] using
      mem_countableCoverClosure_iff.mp hx (fun _ ↦ A) (subset_iUnion (fun _ : ℕ ↦ A) 0)

/-- If $c$ is monotone and $d$ is extensive, then $c(A) \subseteq \gamma_{\mathrm{cnt}}(c, d)(A)$
for every $A \subseteq X$. -/
lemma apply_subset_countableCoverClosure {c d : Set X → Set X} (hc : Monotone c)
    (hd : ∀ S : Set X, S ⊆ d S) (A : Set X) : c A ⊆ countableCoverClosure c d A :=
  fun _ hx ↦ mem_countableCoverClosure_iff.mpr fun B hB ↦
    hc (hB.trans (iUnion_mono fun n ↦ hd (B n))) hx

/-- If $c$ is monotone and $d$ is extensive, then $c(A) \subseteq \gamma_{\mathrm{fin}}(c, d)(A)$
for every $A \subseteq X$. -/
lemma apply_subset_finiteCoverClosure {c d : Set X → Set X} (hc : Monotone c)
    (hd : ∀ S : Set X, S ⊆ d S) (A : Set X) : c A ⊆ finiteCoverClosure c d A :=
  fun _ hx ↦ mem_finiteCoverClosure_iff.mpr fun _ B hB ↦
    hc (hB.trans (iUnion_mono fun k ↦ hd (B k))) hx

/-- If $c$ is monotone and $d(\emptyset) = \emptyset$, then
$\gamma_{\mathrm{cnt}}(c, d)(A) \subseteq \gamma_{\mathrm{fin}}(c, d)(A)$ for all
$A \subseteq X$. -/
lemma countableCoverClosure_subset_finiteCoverClosure {c d : Set X → Set X} (hc : Monotone c)
    (hd0 : d ∅ = ∅) (A : Set X) :
    countableCoverClosure c d A ⊆ finiteCoverClosure c d A := by
  intro x hx
  rw [mem_finiteCoverClosure_iff]
  intro n B hB
  let B' : ℕ → Set X := fun m ↦ if h : m < n then B ⟨m, h⟩ else ∅
  have hcov : A ⊆ ⋃ m, B' m :=
    hB.trans (iUnion_subset fun k ↦ subset_iUnion_of_subset k.1 (by simp [B', k.2]))
  have hsub : (⋃ m, d (B' m)) ⊆ ⋃ k, d (B k) := by
    refine iUnion_subset fun m ↦ ?_
    by_cases hm : m < n
    · exact subset_iUnion_of_subset ⟨m, hm⟩ (by simp [B', hm])
    · simp [B', hm, hd0]
  exact hc hsub (mem_countableCoverClosure_iff.mp hx B' hcov)

/-- If $c(S) \subseteq d(S)$ for all $S \subseteq X$, then
$\gamma_{\mathrm{fin}}(c, d)(A) \subseteq d(d(A))$ for every $A \subseteq X$. -/
lemma finiteCoverClosure_subset_self_comp {c d : Set X → Set X} (hcd : ∀ S : Set X, c S ⊆ d S)
    (A : Set X) : finiteCoverClosure c d A ⊆ d (d A) :=
  (finiteCoverClosure_subset_comp c d A).trans (hcd (d A))

/-- If $c(S) \subseteq d(S)$ for all $S \subseteq X$, then
$\gamma_{\mathrm{cnt}}(c, d)(A) \subseteq d(d(A))$ for every $A \subseteq X$. -/
lemma countableCoverClosure_subset_self_comp {c d : Set X → Set X} (hcd : ∀ S : Set X, c S ⊆ d S)
    (A : Set X) : countableCoverClosure c d A ⊆ d (d A) :=
  (countableCoverClosure_subset_comp c d A).trans (hcd (d A))

/-- If $c(S) \subseteq d(S)$ and $d(d(S)) = d(S)$ for all $S \subseteq X$, then
$\gamma_{\mathrm{fin}}(c, d)(A) \subseteq d(A)$ for every $A \subseteq X$. -/
lemma finiteCoverClosure_subset_of_idempotent {c d : Set X → Set X}
    (hcd : ∀ S : Set X, c S ⊆ d S) (hd_idem : ∀ S : Set X, d (d S) = d S) (A : Set X) :
    finiteCoverClosure c d A ⊆ d A :=
  (finiteCoverClosure_subset_self_comp hcd A).trans (hd_idem A).le

/-- If $c(S) \subseteq d(S)$ and $d(d(S)) = d(S)$ for all $S \subseteq X$, then
$\gamma_{\mathrm{cnt}}(c, d)(A) \subseteq d(A)$ for every $A \subseteq X$. -/
lemma countableCoverClosure_subset_of_idempotent {c d : Set X → Set X}
    (hcd : ∀ S : Set X, c S ⊆ d S) (hd_idem : ∀ S : Set X, d (d S) = d S) (A : Set X) :
    countableCoverClosure c d A ⊆ d A :=
  (countableCoverClosure_subset_self_comp hcd A).trans (hd_idem A).le

/-- If $c$ is a Čech closure operator, $c(S) \subseteq d(S)$ for all $S \subseteq X$, and $d$ is
idempotent, then `finiteCoverClosure c d` is idempotent. -/
theorem finiteCoverClosure_idempotent {c d : Set X → Set X} (hc : IsCechClosureOp c)
    (hcd : ∀ S : Set X, c S ⊆ d S) (hd_idem : ∀ S : Set X, d (d S) = d S)
    (A : Set X) :
    finiteCoverClosure c d (finiteCoverClosure c d A) = finiteCoverClosure c d A := by
  have hd_sub : ∀ S : Set X, S ⊆ d S := fun S ↦ (hc.subset S).trans (hcd S)
  refine Subset.antisymm (fun x hx ↦ ?_) (subset_finiteCoverClosure hc.subset hd_sub _)
  rw [mem_finiteCoverClosure_iff]
  intro n B hB
  have hinner : finiteCoverClosure c d A ⊆ ⋃ k, d (B k) := by
    calc
      finiteCoverClosure c d A ⊆ c (⋃ k, d (B k)) :=
        fun y hy ↦ mem_finiteCoverClosure_iff.mp hy n B hB
      _ = ⋃ k, c (d (B k)) := hc.iUnion_fin _
      _ ⊆ ⋃ k, d (d (B k)) := iUnion_mono fun k ↦ hcd (d (B k))
      _ = ⋃ k, d (B k) := by simp only [hd_idem]
  have hout := mem_finiteCoverClosure_iff.mp hx n (fun k ↦ d (B k)) hinner
  simpa only [hd_idem] using hout

/-- If $c$ is a Čech closure operator, $c(S) \subseteq d(S)$ for all $S \subseteq X$, and $d$ is
idempotent, then `finiteCoverClosure c d` is a Kuratowski closure operator. -/
theorem isKuratowskiClosureOp_finiteCoverClosure {c d : Set X → Set X} (hc : IsCechClosureOp c)
    (hcd : ∀ S : Set X, c S ⊆ d S) (hd_idem : ∀ S : Set X, d (d S) = d S) :
    IsKuratowskiClosureOp (finiteCoverClosure c d) :=
  isKuratowskiClosureOp_iff.mpr
    ⟨isCechClosureOp_finiteCoverClosure hc (fun S ↦ (hc.subset S).trans (hcd S)),
      finiteCoverClosure_idempotent hc hcd hd_idem⟩

end AbstractProperties

/-! ### Outer simplification and greatest Čech closure minorant -/

section Minimality

variable {X : Type*}

/-- If $c$ is a Čech closure operator and $c(d(S)) = d(S)$ for every $S \subseteq X$, then
`finiteCoverClosure c d A` simplifies to the intersection of $\bigcup_{k < n} d(B_k)$ over all
finite covers $A \subseteq \bigcup_{k < n} B_k$. -/
lemma finiteCoverClosure_eq_iInter_of_apply_eq {c d : Set X → Set X} (hc : IsCechClosureOp c)
    (hcd : ∀ S : Set X, c (d S) = d S) (A : Set X) :
    finiteCoverClosure c d A =
      ⋂ (n : ℕ) (B : Fin n → Set X) (_ : A ⊆ ⋃ k, B k), ⋃ k, d (B k) := by
  ext x
  simp only [mem_finiteCoverClosure_iff, mem_iInter, hc.iUnion_fin, hcd]

/-- If $c$ is a Čech closure operator and $c(d(S)) = d(S)$ for every $S \subseteq X$, then
$\gamma_{\mathrm{fin}}(c, d)(A) = \gamma_{\mathrm{fin}}(\mathrm{id}, d)(A)$. -/
theorem finiteCoverClosure_eq_of_apply_eq {c d : Set X → Set X} (hc : IsCechClosureOp c)
    (hcd : ∀ S : Set X, c (d S) = d S) (A : Set X) :
    finiteCoverClosure c d A = finiteCoverClosure id d A :=
  finiteCoverClosure_eq_iInter_of_apply_eq hc hcd A

/-- If $c$ is a Čech closure operator, $c(S) \subseteq d(S)$ for all $S \subseteq X$, and $d$ is
idempotent, then $\gamma_{\mathrm{fin}}(c, d)(A) = \gamma_{\mathrm{fin}}(\mathrm{id}, d)(A)$. -/
theorem finiteCoverClosure_eq_of_idempotent {c d : Set X → Set X} (hc : IsCechClosureOp c)
    (hcd : ∀ S : Set X, c S ⊆ d S) (hd_idem : ∀ S : Set X, d (d S) = d S) (A : Set X) :
    finiteCoverClosure c d A = finiteCoverClosure id d A :=
  finiteCoverClosure_eq_of_apply_eq hc
    (fun S ↦ Subset.antisymm ((hcd (d S)).trans (hd_idem S).le) (hc.subset (d S))) A

/-- **Greatest Čech closure minorant (`id` form)**: if $\gamma$ is any Čech closure operator on $X$
satisfying $\gamma(S) \subseteq d(S)$ for every $S \subseteq X$, then
$\gamma(A) \subseteq \gamma_{\mathrm{fin}}(\mathrm{id}, d)(A)$ for every $A \subseteq X$. -/
theorem le_finiteCoverClosure_id {γ d : Set X → Set X} (hγ : IsCechClosureOp γ)
    (hγd : ∀ S : Set X, γ S ⊆ d S) (A : Set X) : γ A ⊆ finiteCoverClosure id d A :=
  fun _ hx ↦ mem_finiteCoverClosure_iff.mpr fun _ B hB ↦
    ((hγ.mono hB).trans ((hγ.iUnion_fin B).le.trans (iUnion_mono fun k ↦ hγd (B k)))) hx

/-- **Greatest Čech closure minorant**: if $\gamma$ is any Čech closure operator on $X$ satisfying
$\gamma(S) \subseteq d(S)$ for every $S \subseteq X$ and $c$ is extensive, then
$\gamma(A) \subseteq \gamma_{\mathrm{fin}}(c, d)(A)$ for every $A \subseteq X$. -/
theorem le_finiteCoverClosure {γ c d : Set X → Set X} (hγ : IsCechClosureOp γ)
    (hc : ∀ S : Set X, S ⊆ c S) (hγd : ∀ S : Set X, γ S ⊆ d S) (A : Set X) :
    γ A ⊆ finiteCoverClosure c d A :=
  fun _ hx ↦ mem_finiteCoverClosure_iff.mpr fun n B hB ↦
    hc _ (mem_finiteCoverClosure_iff.mp (le_finiteCoverClosure_id hγ hγd A hx) n B hB)

end Minimality

/-! ### Idempotence of countable-cover closures in topological additive groups -/

section TopologicalClosureComparison

variable {X : Type*} [TopologicalSpace X]

/-- In any topological space $X$, if $\overline{S} \subseteq d(S)$ and $d(d(S)) = d(S)$ for all
$S \subseteq X$, then $\gamma_{\mathrm{cnt}}(\overline{\,\cdot\,}, d)(A) \subseteq d(A)$ for every
$A \subseteq X$. -/
lemma countableCoverClosure_closure_subset {d : Set X → Set X}
    (hd : ∀ S : Set X, closure S ⊆ d S) (hd_idem : ∀ S : Set X, d (d S) = d S) (A : Set X) :
    countableCoverClosure closure d A ⊆ d A :=
  countableCoverClosure_subset_of_idempotent hd hd_idem A

end TopologicalClosureComparison

section TopologicalGroupIdempotence

open Filter

variable {G : Type*} [TopologicalSpace G] [AddGroup G] [IsTopologicalAddGroup G]

/-- In a topological additive group $G$, if $\overline{S} \subseteq d(S)$ for every $S \subseteq G$
and every neighborhood $U$ of $0$ admits a neighborhood $V$ of $0$ such that $V - V \subseteq U$
and $d(d(S) + V) \subseteq \overline{d(S) + V}$ for every $S \subseteq G$, then
`countableCoverClosure closure d` is idempotent. -/
theorem countableCoverClosure_closure_idempotent {d : Set G → Set G}
    (hd : ∀ S : Set G, closure S ⊆ d S)
    (habs : ∀ U ∈ 𝓝 (0 : G), ∃ V ∈ 𝓝 (0 : G), V - V ⊆ U ∧
      ∀ S : Set G, d (d S + V) ⊆ closure (d S + V))
    (A : Set G) :
    countableCoverClosure closure d (countableCoverClosure closure d A) =
      countableCoverClosure closure d A := by
  have hd_sub : ∀ S : Set G, S ⊆ d S := fun S ↦ subset_closure.trans (hd S)
  refine Subset.antisymm (fun x hx ↦ ?_)
    (subset_countableCoverClosure (fun _ ↦ subset_closure) hd_sub _)
  -- Step 1: Witness `x ∉ γ(A)` by a countable cover `B` and pull `(⋃ n, d (B n))ᶜ` back to `0`.
  by_contra hxnot
  rw [mem_countableCoverClosure_iff] at hxnot
  push Not at hxnot
  rcases hxnot with ⟨B, hB, hxB⟩
  have hcompl : (⋃ n, d (B n))ᶜ ∈ 𝓝 x :=
    mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hxB)
      (compl_subset_compl.mpr subset_closure)
  have h0 : (fun u : G ↦ x + u) ⁻¹' (⋃ n, d (B n))ᶜ ∈ 𝓝 (0 : G) :=
    (continuous_const_add x).continuousAt.preimage_mem_nhds (by simpa using hcompl)
  rcases habs _ h0 with ⟨V, hV0, hVV, hVd⟩
  -- Step 2: Cover `γ(A)` by `{d (B n) + V}` and absorb `d` into `closure`.
  have hcov2 : countableCoverClosure closure d A ⊆ ⋃ n, (d (B n) + V) := by
    calc
      countableCoverClosure closure d A ⊆ closure (⋃ n, d (B n)) :=
        fun y hy ↦ mem_countableCoverClosure_iff.mp hy B hB
      _ ⊆ (⋃ n, d (B n)) + V := closure_subset_add_right_of_mem_nhds_zero _ hV0
      _ = ⋃ n, (d (B n) + V) := Set.iUnion_add _ _
  have hxcl : x ∈ closure (⋃ n, (d (B n) + V)) := by
    have hstep := mem_countableCoverClosure_iff.mp hx (fun n ↦ d (B n) + V) hcov2
    refine isClosed_closure.closure_subset_iff.mpr
      (iUnion_subset fun n ↦ closure_mono (subset_iUnion (fun m ↦ d (B m) + V) n)) ?_
    exact closure_mono (iUnion_mono fun n ↦ hVd (B n)) hstep
  -- Step 3: Intersect `{x} + V` with `⋃ n, d (B n) + V` and contradict `V - V ⊆ U`.
  have hnhdsx : {x} + V ∈ 𝓝 x := singleton_add_mem_nhds_of_nhds_zero x hV0
  rcases mem_closure_iff_nhds.mp hxcl ({x} + V) hnhdsx with ⟨y, hyxV, hyU⟩
  rcases Set.mem_add.mp hyxV with ⟨x', hx', w, hwV, hyx'⟩
  rw [mem_singleton_iff] at hx'
  subst hx'
  rcases mem_iUnion.mp hyU with ⟨n, hyU'⟩
  rcases Set.mem_add.mp hyU' with ⟨z, hz, v, hvV, hzv⟩
  have hwv : x' + (w - v) ∉ ⋃ m, d (B m) := hVV (sub_mem_sub hwV hvV)
  have hzeq : x' + (w - v) = z := by
    rw [sub_eq_add_neg, ← add_assoc, hyx', ← hzv, add_neg_cancel_right]
  exact hwv (mem_iUnion.mpr ⟨n, hzeq.symm ▸ hz⟩)

/-- In a topological additive group $G$, if $d(\emptyset) = \emptyset$,
$\overline{S} \subseteq d(S)$
for all $S \subseteq G$, and every neighborhood $U$ of $0$ admits a neighborhood $V$ of $0$ with
$V - V \subseteq U$ and $d(d(S) + V) \subseteq \overline{d(S) + V}$ for all $S \subseteq G$, then
`countableCoverClosure closure d` is a Kuratowski closure operator. -/
theorem isKuratowskiClosureOp_countableCoverClosure_closure {d : Set G → Set G}
    (hd0 : d ∅ = ∅) (hd : ∀ S : Set G, closure S ⊆ d S)
    (habs : ∀ U ∈ 𝓝 (0 : G), ∃ V ∈ 𝓝 (0 : G), V - V ⊆ U ∧
      ∀ S : Set G, d (d S + V) ⊆ closure (d S + V)) :
    IsKuratowskiClosureOp (countableCoverClosure closure d) :=
  isKuratowskiClosureOp_iff.mpr
    ⟨isCechClosureOp_countableCoverClosure isCechClosureOp_closure hd0
        (fun S ↦ subset_closure.trans (hd S)),
      countableCoverClosure_closure_idempotent hd habs⟩

/-- **Basis-of-zero form**: in a topological additive group $G$, if $(U_i)_{p(i)}$ is a symmetric
neighborhood basis of $0$ ($-U_i = U_i$), $\overline{S} \subseteq d(S)$ for all $S \subseteq G$,
and $d(d(S) + U_i) \subseteq \overline{d(S) + U_i}$ whenever $p(i)$, then
`countableCoverClosure closure d` is idempotent. -/
theorem countableCoverClosure_closure_idempotent_of_hasBasis {ι : Type*} {p : ι → Prop}
    {U : ι → Set G} (hbasis : (𝓝 (0 : G)).HasBasis p U)
    (hsym : ∀ i, p i → -U i = U i) {d : Set G → Set G}
    (hd : ∀ S : Set G, closure S ⊆ d S)
    (habs : ∀ i, p i → ∀ S : Set G, d (d S + U i) ⊆ closure (d S + U i))
    (A : Set G) :
    countableCoverClosure closure d (countableCoverClosure closure d A) =
      countableCoverClosure closure d A := by
  refine countableCoverClosure_closure_idempotent hd (fun W hW ↦ ?_) A
  rcases exists_closed_nhds_zero_neg_eq_add_subset hW with ⟨W', hW'0, -, -, hW'W⟩
  rcases hbasis.mem_iff.mp hW'0 with ⟨i, hpi, hiW'⟩
  refine ⟨U i, hbasis.mem_of_mem hpi, ?_, habs i hpi⟩
  calc
    U i - U i = U i + -U i := sub_eq_add_neg _ _
    _ = U i + U i := by rw [hsym i hpi]
    _ ⊆ W' + W' := add_subset_add hiW' hiW'
    _ ⊆ W := hW'W

/-- **Basis-of-zero Kuratowski form**: in a topological additive group $G$, if $(U_i)_{p(i)}$ is a
symmetric neighborhood basis of $0$, $d(\emptyset) = \emptyset$, $\overline{S} \subseteq d(S)$, and
$d(d(S) + U_i) \subseteq \overline{d(S) + U_i}$ whenever $p(i)$, then
`countableCoverClosure closure d` is a Kuratowski closure operator. -/
theorem isKuratowskiClosureOp_countableCoverClosure_closure_of_hasBasis {ι : Type*} {p : ι → Prop}
    {U : ι → Set G} (hbasis : (𝓝 (0 : G)).HasBasis p U)
    (hsym : ∀ i, p i → -U i = U i) {d : Set G → Set G}
    (hd0 : d ∅ = ∅) (hd : ∀ S : Set G, closure S ⊆ d S)
    (habs : ∀ i, p i → ∀ S : Set G, d (d S + U i) ⊆ closure (d S + U i)) :
    IsKuratowskiClosureOp (countableCoverClosure closure d) :=
  isKuratowskiClosureOp_iff.mpr
    ⟨isCechClosureOp_countableCoverClosure isCechClosureOp_closure hd0
        (fun S ↦ subset_closure.trans (hd S)),
      countableCoverClosure_closure_idempotent_of_hasBasis hbasis hsym hd habs⟩

end TopologicalGroupIdempotence

/-! ### Scalar homogeneity, action equivariance, and pointwise subadditivity -/

section ScalarHomogeneity

@[to_additive]
private lemma finiteCoverClosure_smul_set_of_group_subset {G X : Type*} [Group G] [MulAction G X]
    {c d : Set X → Set X} (g : G)
    (hc : ∀ S : Set X, c (g • S) = g • c S) (hd : ∀ S : Set X, d (g • S) = g • d S)
    (A : Set X) :
    finiteCoverClosure c d (g • A) ⊆ g • finiteCoverClosure c d A := by
  intro y hy
  refine ⟨g⁻¹ • y, mem_finiteCoverClosure_iff.mpr fun n B hB ↦ ?_, smul_inv_smul g y⟩
  have hcov : g • A ⊆ ⋃ k, g • B k := (smul_set_mono hB).trans (smul_set_iUnion g B).le
  have hmem := mem_finiteCoverClosure_iff.mp hy n (fun k ↦ g • B k) hcov
  simp only [hd, ← smul_set_iUnion, hc] at hmem
  rcases mem_smul_set.mp hmem with ⟨z, hz, rfl⟩
  rwa [inv_smul_smul]

@[to_additive]
private lemma countableCoverClosure_smul_set_of_group_subset {G X : Type*} [Group G] [MulAction G X]
    {c d : Set X → Set X} (g : G)
    (hc : ∀ S : Set X, c (g • S) = g • c S) (hd : ∀ S : Set X, d (g • S) = g • d S)
    (A : Set X) :
    countableCoverClosure c d (g • A) ⊆ g • countableCoverClosure c d A := by
  intro y hy
  refine ⟨g⁻¹ • y, mem_countableCoverClosure_iff.mpr fun B hB ↦ ?_, smul_inv_smul g y⟩
  have hcov : g • A ⊆ ⋃ n, g • B n := (smul_set_mono hB).trans (smul_set_iUnion g B).le
  have hmem := mem_countableCoverClosure_iff.mp hy (fun n ↦ g • B n) hcov
  simp only [hd, ← smul_set_iUnion, hc] at hmem
  rcases mem_smul_set.mp hmem with ⟨z, hz, rfl⟩
  rwa [inv_smul_smul]

/-- For a group $G$ acting on $X$ and $g \in G$, if $c$ and $d$ commute with the actions of $g$ and
$g^{-1}$, then `finiteCoverClosure c d` commutes with $g \cdot (-)$. -/
@[to_additive finiteCoverClosure_vadd_set
/-- For an additive group $G$ acting on $X$ and $g \in G$, if $c$ and $d$ commute with translations
by $g$ and $-g$, then `finiteCoverClosure c d` commutes with $g +ᵥ (-)$. -/]
theorem finiteCoverClosure_smul_set_of_group {G X : Type*} [Group G] [MulAction G X]
    {c d : Set X → Set X} (g : G)
    (hc : ∀ S : Set X, c (g • S) = g • c S) (hc_inv : ∀ S : Set X, c (g⁻¹ • S) = g⁻¹ • c S)
    (hd : ∀ S : Set X, d (g • S) = g • d S) (hd_inv : ∀ S : Set X, d (g⁻¹ • S) = g⁻¹ • d S)
    (A : Set X) :
    finiteCoverClosure c d (g • A) = g • finiteCoverClosure c d A := by
  refine Subset.antisymm (finiteCoverClosure_smul_set_of_group_subset g hc hd A) ?_
  have hinv := finiteCoverClosure_smul_set_of_group_subset g⁻¹ hc_inv hd_inv (g • A)
  rw [inv_smul_smul] at hinv
  exact (smul_set_mono hinv).trans (by rw [smul_inv_smul])

/-- For a group $G$ acting on $X$ and $g \in G$, if $c$ and $d$ commute with the actions of $g$ and
$g^{-1}$, then `countableCoverClosure c d` commutes with $g \cdot (-)$. -/
@[to_additive countableCoverClosure_vadd_set
/-- For an additive group $G$ acting on $X$ and $g \in G$, if $c$ and $d$ commute with translations
by $g$ and $-g$, then `countableCoverClosure c d` commutes with $g +ᵥ (-)$. -/]
theorem countableCoverClosure_smul_set_of_group {G X : Type*} [Group G] [MulAction G X]
    {c d : Set X → Set X} (g : G)
    (hc : ∀ S : Set X, c (g • S) = g • c S) (hc_inv : ∀ S : Set X, c (g⁻¹ • S) = g⁻¹ • c S)
    (hd : ∀ S : Set X, d (g • S) = g • d S) (hd_inv : ∀ S : Set X, d (g⁻¹ • S) = g⁻¹ • d S)
    (A : Set X) :
    countableCoverClosure c d (g • A) = g • countableCoverClosure c d A := by
  refine Subset.antisymm (countableCoverClosure_smul_set_of_group_subset g hc hd A) ?_
  have hinv := countableCoverClosure_smul_set_of_group_subset g⁻¹ hc_inv hd_inv (g • A)
  rw [inv_smul_smul] at hinv
  exact (smul_set_mono hinv).trans (by rw [smul_inv_smul])

private lemma zero_singleton_eq_of_smul {R M : Type*} [GroupWithZero R] [Zero M]
    [MulActionWithZero R M] {f : Set M → Set M} (hf_sub : ∀ S : Set M, S ⊆ f S)
    (hf : ∀ S : Set M, f ((0 : R) • S) = (0 : R) • f S) :
    f ({0} : Set M) = {0} := by
  have h := hf {0}
  have h00 : (0 : R) • ({0} : Set M) = {0} := by simp
  rw [h00, zero_smul_set ⟨0, hf_sub {0} rfl⟩, ← singleton_zero] at h
  exact h

/-- For a group with zero $R$ acting on $X$ and $a \in R$ with $a \ne 0$, if $c$ and $d$ commute
with the action of $a$ and $a^{-1}$, then `finiteCoverClosure c d` commutes with $a \cdot (-)$. -/
theorem finiteCoverClosure_smul_set_of_ne_zero {R X : Type*} [GroupWithZero R] [MulAction R X]
    {c d : Set X → Set X} {a : R} (ha : a ≠ 0)
    (hc : ∀ S : Set X, c (a • S) = a • c S) (hc_inv : ∀ S : Set X, c (a⁻¹ • S) = a⁻¹ • c S)
    (hd : ∀ S : Set X, d (a • S) = a • d S) (hd_inv : ∀ S : Set X, d (a⁻¹ • S) = a⁻¹ • d S)
    (A : Set X) :
    finiteCoverClosure c d (a • A) = a • finiteCoverClosure c d A :=
  finiteCoverClosure_smul_set_of_group (Units.mk0 a ha) hc hc_inv hd hd_inv A

/-- For a group with zero $R$ acting on $X$ and $a \in R$ with $a \ne 0$, if $c$ and $d$ commute
with the action of $a$ and $a^{-1}$, then `countableCoverClosure c d` commutes with
$a \cdot (-)$. -/
theorem countableCoverClosure_smul_set_of_ne_zero {R X : Type*} [GroupWithZero R] [MulAction R X]
    {c d : Set X → Set X} {a : R} (ha : a ≠ 0)
    (hc : ∀ S : Set X, c (a • S) = a • c S) (hc_inv : ∀ S : Set X, c (a⁻¹ • S) = a⁻¹ • c S)
    (hd : ∀ S : Set X, d (a • S) = a • d S) (hd_inv : ∀ S : Set X, d (a⁻¹ • S) = a⁻¹ • d S)
    (A : Set X) :
    countableCoverClosure c d (a • A) = a • countableCoverClosure c d A :=
  countableCoverClosure_smul_set_of_group (Units.mk0 a ha) hc hc_inv hd hd_inv A

/-- For a group with zero $R$ acting with zero on a pointed type $M$, if $c(\emptyset) = \emptyset$,
$c$ and $d$ are extensive, and $c, d$ commute with $r \cdot (-)$ for all $r \in R$, then
`finiteCoverClosure c d` commutes with $a \cdot (-)$ for all $a \in R$ (including $a = 0$). -/
theorem finiteCoverClosure_smul_set {R M : Type*} [GroupWithZero R] [Zero M]
    [MulActionWithZero R M] {c d : Set M → Set M} (hc0 : c ∅ = ∅)
    (hc_sub : ∀ S : Set M, S ⊆ c S) (hd_sub : ∀ S : Set M, S ⊆ d S)
    (hc : ∀ (a : R) (S : Set M), c (a • S) = a • c S)
    (hd : ∀ (a : R) (S : Set M), d (a • S) = a • d S) (a : R) (A : Set M) :
    finiteCoverClosure c d (a • A) = a • finiteCoverClosure c d A := by
  by_cases ha : a = 0
  · subst ha
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp [finiteCoverClosure_empty hc0]
    · rw [zero_smul_set hA,
        zero_smul_set (hA.mono (subset_finiteCoverClosure hc_sub hd_sub A)),
        ← singleton_zero]
      refine Subset.antisymm ?_ (subset_finiteCoverClosure hc_sub hd_sub {0})
      refine (finiteCoverClosure_subset_comp c d {0}).trans ?_
      rw [zero_singleton_eq_of_smul hd_sub (hd 0), zero_singleton_eq_of_smul hc_sub (hc 0)]
  · exact finiteCoverClosure_smul_set_of_ne_zero ha (hc a) (hc a⁻¹) (hd a) (hd a⁻¹) A

/-- For a group with zero $R$ acting with zero on a pointed type $M$, if
$c(\emptyset) = \emptyset$, $d(\emptyset) = \emptyset$, $c$ and $d$ are extensive, and $c, d$
commute with $r \cdot (-)$ for all $r \in R$, then `countableCoverClosure c d` commutes with
$a \cdot (-)$ for all $a \in R$ (including $a = 0$). -/
theorem countableCoverClosure_smul_set {R M : Type*} [GroupWithZero R] [Zero M]
    [MulActionWithZero R M] {c d : Set M → Set M} (hc0 : c ∅ = ∅) (hd0 : d ∅ = ∅)
    (hc_sub : ∀ S : Set M, S ⊆ c S) (hd_sub : ∀ S : Set M, S ⊆ d S)
    (hc : ∀ (a : R) (S : Set M), c (a • S) = a • c S)
    (hd : ∀ (a : R) (S : Set M), d (a • S) = a • d S) (a : R) (A : Set M) :
    countableCoverClosure c d (a • A) = a • countableCoverClosure c d A := by
  by_cases ha : a = 0
  · subst ha
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp [countableCoverClosure_empty hc0 hd0]
    · rw [zero_smul_set hA,
        zero_smul_set (hA.mono (subset_countableCoverClosure hc_sub hd_sub A)),
        ← singleton_zero]
      refine Subset.antisymm ?_ (subset_countableCoverClosure hc_sub hd_sub {0})
      refine (countableCoverClosure_subset_comp c d {0}).trans ?_
      rw [zero_singleton_eq_of_smul hd_sub (hd 0), zero_singleton_eq_of_smul hc_sub (hc 0)]
  · exact countableCoverClosure_smul_set_of_ne_zero ha (hc a) (hc a⁻¹) (hd a) (hd a⁻¹) A

end ScalarHomogeneity

section TranslationAndSubadditivity

/-- On a commutative group $G$, if $c$ is a translation-invariant Čech closure operator and $d$ is
a translation-invariant extensive operator on $\mathcal{P}(G)$, then
$\gamma_{\mathrm{fin}}(c, d)(A) \cdot \gamma_{\mathrm{fin}}(c, d)(B) \subseteq
\gamma_{\mathrm{fin}}(c, d)(\gamma_{\mathrm{fin}}(c, d)(A \cdot B))$ for all $A, B \subseteq G$. -/
@[to_additive
/-- On a commutative additive group $G$, if $c$ is a translation-invariant Čech closure operator
and $d$ is a translation-invariant extensive operator on $\mathcal{P}(G)$, then
$\gamma_{\mathrm{fin}}(c, d)(A) + \gamma_{\mathrm{fin}}(c, d)(B) \subseteq
\gamma_{\mathrm{fin}}(c, d)(\gamma_{\mathrm{fin}}(c, d)(A + B))$ for all $A, B \subseteq G$. -/]
theorem finiteCoverClosure_mul_subset {G : Type*} [CommGroup G] {c d : Set G → Set G}
    (hc : IsCechClosureOp c) (hd : ∀ S : Set G, S ⊆ d S)
    (hc_tr : ∀ (g : G) (S : Set G), c (g • S) = g • c S)
    (hd_tr : ∀ (g : G) (S : Set G), d (g • S) = g • d S)
    (A B : Set G) :
    finiteCoverClosure c d A * finiteCoverClosure c d B ⊆
      finiteCoverClosure c d (finiteCoverClosure c d (A * B)) := by
  have hγ := isCechClosureOp_finiteCoverClosure hc hd
  refine hγ.mul_subset_comp_of_comm (fun g S ↦ ?_) (fun g S ↦ ?_) A B
  · exact finiteCoverClosure_smul_set_of_group g (hc_tr g) (hc_tr g⁻¹) (hd_tr g) (hd_tr g⁻¹) S
  · simp_rw [mul_comm _ g]
    exact finiteCoverClosure_smul_set_of_group g (hc_tr g) (hc_tr g⁻¹) (hd_tr g) (hd_tr g⁻¹) S

/-- On a commutative group $G$, if $c$ is a translation-invariant Čech closure operator and $d$ is
a translation-invariant extensive operator with $d(\emptyset) = \emptyset$, then
$\gamma_{\mathrm{cnt}}(c, d)(A) \cdot \gamma_{\mathrm{cnt}}(c, d)(B) \subseteq
\gamma_{\mathrm{cnt}}(c, d)(\gamma_{\mathrm{cnt}}(c, d)(A \cdot B))$ for all $A, B \subseteq G$. -/
@[to_additive
/-- On a commutative additive group $G$, if $c$ is a translation-invariant Čech closure operator
and $d$ is a translation-invariant extensive operator with $d(\emptyset) = \emptyset$, then
$\gamma_{\mathrm{cnt}}(c, d)(A) + \gamma_{\mathrm{cnt}}(c, d)(B) \subseteq
\gamma_{\mathrm{cnt}}(c, d)(\gamma_{\mathrm{cnt}}(c, d)(A + B))$ for all $A, B \subseteq G$. -/]
theorem countableCoverClosure_mul_subset {G : Type*} [CommGroup G] {c d : Set G → Set G}
    (hc : IsCechClosureOp c) (hd0 : d ∅ = ∅) (hd : ∀ S : Set G, S ⊆ d S)
    (hc_tr : ∀ (g : G) (S : Set G), c (g • S) = g • c S)
    (hd_tr : ∀ (g : G) (S : Set G), d (g • S) = g • d S)
    (A B : Set G) :
    countableCoverClosure c d A * countableCoverClosure c d B ⊆
      countableCoverClosure c d (countableCoverClosure c d (A * B)) := by
  have hγ := isCechClosureOp_countableCoverClosure hc hd0 hd
  refine hγ.mul_subset_comp_of_comm (fun g S ↦ ?_) (fun g S ↦ ?_) A B
  · exact countableCoverClosure_smul_set_of_group g (hc_tr g) (hc_tr g⁻¹) (hd_tr g) (hd_tr g⁻¹) S
  · simp_rw [mul_comm _ g]
    exact countableCoverClosure_smul_set_of_group g (hc_tr g) (hc_tr g⁻¹) (hd_tr g) (hd_tr g⁻¹) S

end TranslationAndSubadditivity

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

private def intTwoPtHull (S : Set ℤ) : Set ℤ :=
  {x : ℤ | x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a ≠ b}

private lemma intTwoPtHull_subset (S : Set ℤ) : S ⊆ intTwoPtHull S :=
  fun _ hx ↦ Or.inl hx

private lemma intTwoPtHull_idempotent (S : Set ℤ) :
    intTwoPtHull (intTwoPtHull S) = intTwoPtHull S := by
  refine Subset.antisymm (fun x hx ↦ ?_) (intTwoPtHull_subset _)
  rcases hx with hxS | ⟨a, ha, b, hb, hab⟩
  · exact hxS
  · rcases ha with haS | ⟨u, hu, v, hv, huv⟩
    · rcases hb with hbS | ⟨u, hu, v, hv, huv⟩
      · exact Or.inr ⟨a, haS, b, hbS, hab⟩
      · exact Or.inr ⟨u, hu, v, hv, huv⟩
    · exact Or.inr ⟨u, hu, v, hv, huv⟩

private lemma not_isCechClosureOp_intTwoPtHull : ¬ IsCechClosureOp intTwoPtHull := fun h ↦ by
  have hmem : (2 : ℤ) ∈ intTwoPtHull (({0} : Set ℤ) ∪ {1}) :=
    Or.inr ⟨0, Or.inl rfl, 1, Or.inr rfl, by decide⟩
  rw [h.union] at hmem
  simp [intTwoPtHull] at hmem

/-- There exists a nontrivial carrier $X$ and an extensive idempotent operator $d$ on $X$ that is
not a Čech closure operator such that `finiteCoverClosure id d` is a Kuratowski closure operator
strictly between `id` and $d$. -/
theorem exists_nontrivial_finiteCoverClosure_strict_between :
    ∃ (X : Type) (_ : Nontrivial X) (d : Set X → Set X),
      ¬ IsCechClosureOp d ∧
      IsKuratowskiClosureOp (finiteCoverClosure id d) ∧
      finiteCoverClosure id d ≠ id ∧
      finiteCoverClosure id d ≠ d := by
  refine ⟨ℤ, inferInstance, intTwoPtHull, not_isCechClosureOp_intTwoPtHull,
    isKuratowskiClosureOp_finiteCoverClosure isCechClosureOp_id intTwoPtHull_subset
      intTwoPtHull_idempotent, ?_, ?_⟩
  · intro heq
    let A : Set ℤ := {z : ℤ | 0 ≤ z}
    have hneg : (-1 : ℤ) ∈ finiteCoverClosure id intTwoPtHull A := by
      rw [mem_finiteCoverClosure_iff]
      intro n B hB
      have hex : ∀ m : Fin (n + 1), ∃ k : Fin n, ((m : ℕ) : ℤ) ∈ B k := fun m ↦
        mem_iUnion.mp (hB (show (0 : ℤ) ≤ (m : ℕ) from Nat.cast_nonneg (m : ℕ)))
      let f : Fin (n + 1) → Fin n := fun m ↦ Classical.choose (hex m)
      have hf : ∀ m : Fin (n + 1), ((m : ℕ) : ℤ) ∈ B (f m) :=
        fun m ↦ Classical.choose_spec (hex m)
      obtain ⟨m₁, m₂, hm, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
      refine mem_iUnion.mpr ⟨f m₁, Or.inr ⟨m₁, hf m₁, m₂, hfeq ▸ hf m₂, fun hcast ↦ hm ?_⟩⟩
      exact Fin.ext (Nat.cast_injective hcast)
    rw [heq] at hneg
    have hle : (0 : ℤ) ≤ -1 := hneg
    omega
  · intro heq
    have h2 : (2 : ℤ) ∈ intTwoPtHull (({0} : Set ℤ) ∪ {1}) :=
      Or.inr ⟨0, Or.inl rfl, 1, Or.inr rfl, by decide⟩
    rw [← heq, mem_finiteCoverClosure_iff] at h2
    let B : Fin 2 → Set ℤ := fun i ↦ if i = 0 then {0} else {1}
    have hcov : ({0} : Set ℤ) ∪ {1} ⊆ ⋃ k, B k := by
      intro z hz
      rcases hz with rfl | rfl
      · exact mem_iUnion.mpr ⟨0, by simp [B]⟩
      · exact mem_iUnion.mpr ⟨1, by simp [B]⟩
    rcases mem_iUnion.mp (h2 2 B hcov) with ⟨⟨_ | _ | k, hk⟩, hk2⟩
    · simp [B, intTwoPtHull] at hk2
    · simp [B, intTwoPtHull] at hk2
    · omega

/-- There exists a nontrivial carrier $X$ and set operators $c, d$ on $X$ such that
`finiteCoverClosure c d` is a Čech closure operator but not a Kuratowski closure operator. -/
theorem exists_nontrivial_finiteCoverClosure_cech_not_kuratowski :
    ∃ (X : Type) (_ : Nontrivial X) (c d : Set X → Set X),
      IsCechClosureOp (finiteCoverClosure c d) ∧
      ¬ IsKuratowskiClosureOp (finiteCoverClosure c d) := by
  obtain ⟨X, hNontriv, d, hd_cech, hd_not_kur⟩ :=
    exists_nontrivial_isCechClosureOp_and_not_isKuratowskiClosureOp
  refine ⟨X, hNontriv, id, d,
    isCechClosureOp_finiteCoverClosure isCechClosureOp_id hd_cech.subset, ?_⟩
  have heq : finiteCoverClosure id d = d := by
    ext A x
    exact ⟨fun hx ↦ finiteCoverClosure_subset_comp id d A hx,
      fun hx ↦ le_finiteCoverClosure_id hd_cech (fun _ ↦ Subset.rfl) A hx⟩
  rwa [heq]

/-- There exists a nontrivial topological additive group $G$ on which
`countableCoverClosure closure closure` satisfies the neighborhood-splitting absorption hypothesis
of `isKuratowskiClosureOp_countableCoverClosure_closure`, coincides with topological `closure`, and
is distinct from `id`. -/
theorem exists_nontrivial_countableCoverClosure_closure_kuratowski :
    ∃ (G : Type) (_ : TopologicalSpace G) (_ : AddCommGroup G) (_ : IsTopologicalAddGroup G)
      (_ : Nontrivial G),
      (∀ U ∈ 𝓝 (0 : G), ∃ V ∈ 𝓝 (0 : G), V - V ⊆ U ∧
        ∀ S : Set G, closure (closure S + V) ⊆ closure (closure S + V)) ∧
      countableCoverClosure (closure : Set G → Set G) closure = closure ∧
      IsKuratowskiClosureOp (countableCoverClosure (closure : Set G → Set G) closure) ∧
      countableCoverClosure (closure : Set G → Set G) closure ≠ id := by
  have habs : ∀ U ∈ 𝓝 (0 : ℝ), ∃ V ∈ 𝓝 (0 : ℝ), V - V ⊆ U ∧
      ∀ S : Set ℝ, closure (closure S + V) ⊆ closure (closure S + V) := fun U hU ↦ by
    rcases exists_closed_nhds_zero_neg_eq_add_subset hU with ⟨V, hV0, -, hVsym, hVV⟩
    refine ⟨V, hV0, ?_, fun _ ↦ Subset.rfl⟩
    simpa only [sub_eq_add_neg, hVsym] using hVV
  have heq : countableCoverClosure (closure : Set ℝ → Set ℝ) closure = closure := by
    ext A x
    exact ⟨fun hx ↦ countableCoverClosure_closure_subset (fun _ ↦ Subset.rfl)
        (fun _ ↦ closure_closure) A hx,
      fun hx ↦ apply_subset_countableCoverClosure (fun _ _ h ↦ closure_mono h)
        (fun _ ↦ subset_closure) A hx⟩
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, habs, heq,
    isKuratowskiClosureOp_countableCoverClosure_closure closure_empty (fun _ ↦ Subset.rfl) habs,
    fun hid ↦ ?_⟩
  have hmem : (0 : ℝ) ∈ countableCoverClosure (closure : Set ℝ → Set ℝ) closure (Ioo 0 1) := by
    rw [heq, closure_Ioo zero_ne_one]
    exact left_mem_Icc.mpr zero_le_one
  rw [hid] at hmem
  exact (lt_irrefl (0 : ℝ)) hmem.1

end Witnesses

end PaperLib.Topology.Sets
