/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicTopology.SteenrodAlgebra.DualSteenrod
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs

import Mathlib.Data.ZMod.Basic

/-!
# Cohen–Lada–May Additive Cartan–Steenrod Algebras and Polynomial Realizations

This module formalizes the Cohen–Lada–May additive Cartan–Steenrod relation
$Q^s(1) \cdot x = Q^s(x) + \sum_{0 < i < d} Q^{s+i}(P_i x)$ on associative unital $R$-algebras
equipped with downward dual Steenrod homology operations (`AlgebraicTopology.DualSteenrodOps`),
proves the strong-induction decomposition of $Q^s(x)$ and its vanishing modulo squares $I^2$ under
any multiplicative $R$-linear projection, and constructs positive-degree and degree-zero
realizations on `Polynomial R` and $\mathbb{N} \to_0 R$:

1. Additive Dyer–Lashof operator and homogeneous submodule families
   (`PaperLib.AlgebraicTopology.SteenrodAlgebra.AdditiveCartanSteenrodOps`) together with the
   `Prop`-valued mixin class
   `PaperLib.AlgebraicTopology.SteenrodAlgebra.IsAdditiveCartanSteenrodAlgebra` encoding downward
   Steenrod grading and the Cohen–Lada–May relation in positive degrees.
2. Triangular double-sum reindexing
   (`PaperLib.AlgebraicTopology.SteenrodAlgebra.sum_Ioo_sub_reindex`), the inductive
   Cohen–Lada–May decomposition
   (`PaperLib.AlgebraicTopology.SteenrodAlgebra.exists_addQ_eq_mul_sum`), and vanishing modulo
   $I^2$ both along multiplicative $R$-linear projections
   (`PaperLib.AlgebraicTopology.SteenrodAlgebra.indecProj_addQ_mem_sq`,
   `PaperLib.AlgebraicTopology.SteenrodAlgebra.quotient_indecProj_addQ_eq_zero`) and intrinsically
   on commutative $R$-algebras
   (`PaperLib.AlgebraicTopology.SteenrodAlgebra.addQ_mem_sq_of_mem_cartanHomogeneous`,
   `PaperLib.AlgebraicTopology.SteenrodAlgebra.quotient_addQ_eq_zero_of_mem_cartanHomogeneous`).
3. Canonical recursive Dyer–Lashof operations on `Polynomial R`
   (`PaperLib.AlgebraicTopology.SteenrodAlgebra.polyCLMBasisQ`,
   `PaperLib.AlgebraicTopology.SteenrodAlgebra.polyCLMAddQ`,
   `PaperLib.AlgebraicTopology.SteenrodAlgebra.instIsAdditiveCartanSteenrodAlgebraPolynomial`) and
   $\mathbb{N} \to_0 R$ (`PaperLib.AlgebraicTopology.SteenrodAlgebra.finsuppCMul`,
   `PaperLib.AlgebraicTopology.SteenrodAlgebra.finsuppCLMBasisQ`,
   `PaperLib.AlgebraicTopology.SteenrodAlgebra.finsuppCLMAddQ`) intertwined by
   `AlgebraicTopology.finsuppToPoly`, together with positive-degree non-vacuity on
   $(X) \subseteq R[X]$ and $(\mathbb{Z}/2\mathbb{Z})[X]$, the degree-zero model
   (`PaperLib.AlgebraicTopology.SteenrodAlgebra.degreeZeroAdditiveCartanSteenrodOps`), and
   non-tautology witnesses
   (`PaperLib.AlgebraicTopology.SteenrodAlgebra.invalidPolyAdditiveCartanSteenrodOps`,
   `PaperLib.AlgebraicTopology.SteenrodAlgebra.exists_isAdditiveCartanSteenrodAlgebra`,
   `PaperLib.AlgebraicTopology.SteenrodAlgebra.exists_not_isAdditiveCartanSteenrodAlgebra`).

All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.AlgebraicTopology.SteenrodAlgebra.AdditiveCartanSteenrodOps`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.IsAdditiveCartanSteenrodAlgebra`: additive
  Dyer–Lashof operations $Q^s : A \to A$, homogeneous $R$-submodules $A_d \subseteq A$, and the
  `Prop`-valued mixin class encoding downward Steenrod grading and the Cohen–Lada–May relation.
- `PaperLib.AlgebraicTopology.SteenrodAlgebra.finsuppCMul`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.finsuppCLMBasisQ`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.finsuppCLMAddQ`: divided-basis convolution product
  and recursive Dyer–Lashof operations on $\mathbb{N} \to_0 R$.
- `PaperLib.AlgebraicTopology.SteenrodAlgebra.polyCLMBasisQ`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.polyCLMAddQ`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.instAdditiveCartanSteenrodOpsPolynomial`: canonical
  positive-degree polynomial Cartan–Steenrod operations on `Polynomial R`.
- `PaperLib.AlgebraicTopology.SteenrodAlgebra.degreeZeroAdditiveCartanSteenrodOps`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.invalidPolyAdditiveCartanSteenrodOps`: degree-zero
  and invalid polynomial additive Cartan–Steenrod operation families.

## Main results

- `PaperLib.AlgebraicTopology.SteenrodAlgebra.sum_Ioo_sub_reindex`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.exists_addQ_eq_mul_sum`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.indecProj_addQ_mem_sq`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.quotient_indecProj_addQ_eq_zero`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.addQ_mem_sq_of_mem_cartanHomogeneous`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.quotient_addQ_eq_zero_of_mem_cartanHomogeneous`:
  inductive decomposition of $Q^s(x)$ and vanishing modulo $I^2$ in indecomposable quotients.
- `PaperLib.AlgebraicTopology.SteenrodAlgebra.instIsAdditiveCartanSteenrodAlgebraPolynomial`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.finsuppToPoly_finsuppCMul`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.finsuppToPoly_finsuppCLMAddQ`: verification of the
  polynomial Cartan–Steenrod algebra and basis intertwining via `AlgebraicTopology.finsuppToPoly`.
- `PaperLib.AlgebraicTopology.SteenrodAlgebra.isAdditiveCartanSteenrodAlgebra_degreeZero`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.not_isAdditiveCartanSteenrodAlgebra_invalidPoly`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.exists_isAdditiveCartanSteenrodAlgebra`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.exists_not_isAdditiveCartanSteenrodAlgebra`:
  degree-zero model properties and positive and negative witnesses for
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.IsAdditiveCartanSteenrodAlgebra`.

## References

* F. R. Cohen, T. J. Lada, and J. P. May, *The Homology of Iterated Loop Spaces*, Lecture Notes in
  Mathematics 533, Springer-Verlag, 1976, Part I, Theorem 1.1; Part IV.
* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Mathematics Studies 50,
  Princeton University Press, 1962, Chapters I and VIII.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Section 4.L, ISBN 0-521-79540-0, Zbl 1044.55001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, 3rd ed., Ch. II, Section
  1; Ch. IV, Sections 1–2, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

Steenrod algebra, Dyer–Lashof operations, Cohen–Lada–May relation, indecomposables,
polynomial algebra
-/

public section

open AlgebraicTopology
open scoped AlgebraicTopology

namespace PaperLib.AlgebraicTopology.SteenrodAlgebra

/-! ### Part 1: Additive Cartan–Steenrod Algebras and Indecomposability Modulo Squares -/

section AdditiveCartanSteenrodAlgebra

/-- An $R$-algebra $A$ equipped with $R$-linear additive Dyer–Lashof operations $Q^s : A \to A$
($s \in \mathbb{N}$) and a family of homogeneous $R$-submodules $A_d \subseteq A$
($d \in \mathbb{N}$). -/
class AdditiveCartanSteenrodOps (R : Type*) (A : Type*)
    [CommRing R] [Ring A] [Algebra R A] where
  /-- The $s$-th $R$-linear additive Dyer–Lashof operation $Q^s : A \to A$. -/
  addQ : ℕ → A →ₗ[R] A
  /-- The $R$-submodule of homogeneous elements of degree $d \in \mathbb{N}$ in $A$. -/
  cartanHomogeneous : ℕ → Submodule R A

export AdditiveCartanSteenrodOps (addQ cartanHomogeneous)

/-- Mixin typeclass asserting that an $R$-algebra $A$ equipped with
`AlgebraicTopology.DualSteenrodOps` and
`PaperLib.AlgebraicTopology.SteenrodAlgebra.AdditiveCartanSteenrodOps` satisfies downward Steenrod
grading on homogeneous submodules and the Cohen–Lada–May identity
$Q^s(1) \cdot x = Q^s(x) + \sum_{0 < i < d} Q^{s+i}(P_i x)$ in positive degrees $d > 0$. -/
class IsAdditiveCartanSteenrodAlgebra (R : Type*) (A : Type*)
    [CommRing R] [Ring A] [Algebra R A] [DualSteenrodOps R A]
    [AdditiveCartanSteenrodOps R A] : Prop where
  /-- Downward grading: for $x \in A_d$ and $0 < i < d$, $P_i(x) \in A_{d-i}$. -/
  steenrodP_mem_homogeneous : ∀ {d i : ℕ} {x : A},
    x ∈ cartanHomogeneous (R := R) d → i ∈ Finset.Ioo 0 d →
      steenrodP (R := R) i x ∈ cartanHomogeneous (R := R) (d - i)
  /-- Cohen–Lada–May relation $Q^s(1) \cdot x = Q^s(x) + \sum_{0 < i < d} Q^{s+i}(P_i x)$ for
  $d > 0$ and $x \in A_d$. -/
  addQ_one_mul : ∀ {d : ℕ} {x : A},
    0 < d → x ∈ cartanHomogeneous (R := R) d → ∀ s : ℕ,
      addQ (R := R) s (1 : A) * x =
        addQ (R := R) s x + ∑ i ∈ Finset.Ioo 0 d, addQ (R := R) (s + i) (steenrodP (R := R) i x)

/-- Characterization of `PaperLib.AlgebraicTopology.SteenrodAlgebra.IsAdditiveCartanSteenrodAlgebra`
as the conjunction of downward Steenrod grading and the positive-degree Cohen–Lada–May relation. -/
@[grind =]
theorem isAdditiveCartanSteenrodAlgebra_iff (R : Type*) (A : Type*)
    [CommRing R] [Ring A] [Algebra R A] [DualSteenrodOps R A]
    [AdditiveCartanSteenrodOps R A] :
    IsAdditiveCartanSteenrodAlgebra R A ↔
      (∀ {d i : ℕ} {x : A},
        x ∈ cartanHomogeneous (R := R) d → i ∈ Finset.Ioo 0 d →
          steenrodP (R := R) i x ∈ cartanHomogeneous (R := R) (d - i)) ∧
      (∀ {d : ℕ} {x : A},
        0 < d → x ∈ cartanHomogeneous (R := R) d → ∀ s : ℕ,
          addQ (R := R) s (1 : A) * x =
            addQ (R := R) s x +
              ∑ i ∈ Finset.Ioo 0 d, addQ (R := R) (s + i) (steenrodP (R := R) i x)) :=
  ⟨fun h ↦ ⟨h.steenrodP_mem_homogeneous, h.addQ_one_mul⟩,
   fun ⟨hp, hq⟩ ↦ ⟨hp, hq⟩⟩

/-- Reindexing a triangular double sum over $i \in (0, d)$ and $j \in (0, d - i)$ by
$k = i + j \in (0, d)$. -/
theorem sum_Ioo_sub_reindex {M : Type*} [AddCommMonoid M] (d : ℕ)
    (f : ℕ → ℕ → ℕ → M) :
    (∑ i ∈ Finset.Ioo 0 d, ∑ j ∈ Finset.Ioo 0 (d - i), f (i + j) i j) =
      ∑ k ∈ Finset.Ioo 0 d,
        ∑ i ∈ (Finset.Ioo 0 k).filter (fun i ↦ k - i ∈ Finset.Ioo 0 (d - i)),
          f k i (k - i) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun q ↦ ⟨q.1 + q.2, q.1⟩) (fun p ↦ ⟨p.2, p.1 - p.2⟩)
    (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q _ ↦ ?_) (fun p hp ↦ ?_) (fun q _ ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ioo] at hq ⊢
    refine ⟨⟨by omega, by omega⟩, ⟨⟨hq.1.1, by omega⟩, ?_⟩⟩
    rw [Nat.add_sub_cancel_left]
    exact hq.2
  · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ioo] at hp ⊢
    exact ⟨⟨hp.2.1.1, by omega⟩, hp.2.2⟩
  · exact Sigma.ext rfl (heq_of_eq (Nat.add_sub_cancel_left q.1 q.2))
  · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ioo] at hp
    exact Sigma.ext (by dsimp; omega) HEq.rfl
  · dsimp
    rw [Nat.add_sub_cancel_left]

variable {R : Type*} {A : Type*} [CommRing R] [Ring A] [Algebra R A]
  [DualSteenrodOps R A] [AdditiveCartanSteenrodOps R A] [IsAdditiveCartanSteenrodAlgebra R A]

/-- In any `PaperLib.AlgebraicTopology.SteenrodAlgebra.IsAdditiveCartanSteenrodAlgebra`, every
homogeneous element $x \in A_d$ of positive degree $d > 0$ and operation index $s \in \mathbb{N}$
satisfies $Q^s(x) = Q^s(1) \cdot x - \sum_{0 < i < d} Q^{s+i}(P_i x)$. -/
theorem addQ_eq_mul_sub_sum_Ioo {d : ℕ} {x : A}
    (hd : 0 < d) (hx : x ∈ cartanHomogeneous (R := R) d) (s : ℕ) :
    addQ (R := R) s x =
      addQ (R := R) s (1 : A) * x -
        ∑ i ∈ Finset.Ioo 0 d, addQ (R := R) (s + i) (steenrodP (R := R) i x) := by
  rw [IsAdditiveCartanSteenrodAlgebra.addQ_one_mul (R := R) hd hx s, add_sub_cancel_right]

/-- Let $A$ be a `PaperLib.AlgebraicTopology.SteenrodAlgebra.IsAdditiveCartanSteenrodAlgebra`
over $R$, let $Q$ be a commutative $R$-algebra, and let $\pi : A \to Q$ be an $R$-linear map
preserving multiplication. If $I \subseteq Q$ is an ideal containing $\pi(y)$ for every homogeneous
element $y \in A_{d'}$ of degree $d' > 0$, then for every $d > 0$, every $x \in A_d$, and every
$s \in \mathbb{N}$, there exist elements $z_i \in I$ for $0 < i < d$ such that
$\pi(Q^s(x)) = \pi(Q^s(1)) \cdot \pi(x) + \sum_{0 < i < d} \pi(Q^{s+i}(1)) \cdot z_i$. -/
theorem exists_addQ_eq_mul_sum
    {Q : Type*} [CommRing Q] [Algebra R Q]
    (indecProj : A →ₗ[R] Q)
    (hindec_mul : ∀ u v : A, indecProj (u * v) = indecProj u * indecProj v)
    (I : Ideal Q)
    (hI_pos : ∀ {d : ℕ} {y : A},
      0 < d → y ∈ cartanHomogeneous (R := R) d → indecProj y ∈ I)
    (d : ℕ) {x : A} (hd : 0 < d) (hx : x ∈ cartanHomogeneous (R := R) d) (s : ℕ) :
    ∃ z : ℕ → Q, (∀ i ∈ Finset.Ioo 0 d, z i ∈ I) ∧
      indecProj (addQ (R := R) s x) =
        indecProj (addQ (R := R) s (1 : A)) * indecProj x +
          ∑ i ∈ Finset.Ioo 0 d, indecProj (addQ (R := R) (s + i) (1 : A)) * z i := by
  revert x hd hx s
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro x hd hx s
    -- Step 1: Isolate `π (Q^s x)` via the Cohen–Lada–May relation.
    rw [addQ_eq_mul_sub_sum_Ioo (R := R) hd hx s, map_sub, hindec_mul, map_sum,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    -- Step 2: Apply the strong induction hypothesis to each lower-degree term `P_i x`.
    have hstep : ∀ i : ℕ, ∃ w : ℕ → Q,
        (i ∈ Finset.Ioo 0 d → (∀ j ∈ Finset.Ioo 0 (d - i), w j ∈ I) ∧
          indecProj (addQ (R := R) (s + i) (steenrodP (R := R) i x)) =
            indecProj (addQ (R := R) (s + i) (1 : A)) *
              indecProj (steenrodP (R := R) i x) +
              ∑ j ∈ Finset.Ioo 0 (d - i),
                indecProj (addQ (R := R) (s + i + j) (1 : A)) * w j) := fun i ↦ by
      by_cases hi : i ∈ Finset.Ioo 0 d
      · obtain ⟨hi0, hid⟩ := Finset.mem_Ioo.mp hi
        obtain ⟨w, hwI, hweq⟩ := ih (d - i) (by omega) (by omega)
          (IsAdditiveCartanSteenrodAlgebra.steenrodP_mem_homogeneous hx hi) (s + i)
        exact ⟨w, fun _ ↦ ⟨hwI, hweq⟩⟩
      · exact ⟨fun _ ↦ 0, fun h ↦ absurd h hi⟩
    choose w hw using hstep
    -- Step 3: Collect coefficients `z k ∈ I` by triangular double-sum reindexing `k = i + j`.
    refine ⟨fun k ↦ -indecProj (steenrodP (R := R) k x) +
        ∑ i ∈ (Finset.Ioo 0 k).filter (fun i ↦ k - i ∈ Finset.Ioo 0 (d - i)),
          (-w i (k - i)), ⟨fun k hk ↦ ?_, ?_⟩⟩
    · obtain ⟨hk0, hkd⟩ := Finset.mem_Ioo.mp hk
      refine I.add_mem (I.neg_mem (hI_pos (by omega)
        (IsAdditiveCartanSteenrodAlgebra.steenrodP_mem_homogeneous hx hk)))
        (Submodule.sum_mem I fun i hi ↦ I.neg_mem ?_)
      rw [Finset.mem_filter, Finset.mem_Ioo] at hi
      exact ((hw i (Finset.mem_Ioo.mpr ⟨hi.1.1, by omega⟩)).1) (k - i) hi.2
    · congr 1
      have h1 : ∀ i ∈ Finset.Ioo 0 d,
          -indecProj (addQ (R := R) (s + i) (steenrodP (R := R) i x)) =
            indecProj (addQ (R := R) (s + i) (1 : A)) *
              (-indecProj (steenrodP (R := R) i x)) +
            ∑ j ∈ Finset.Ioo 0 (d - i),
              indecProj (addQ (R := R) (s + (i + j)) (1 : A)) * (-w i j) := fun i hi ↦ by
        rw [(hw i hi).2, neg_add, mul_neg, ← Finset.sum_neg_distrib]
        exact congr_arg _ (Finset.sum_congr rfl fun j _ ↦ by rw [add_assoc, mul_neg])
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      exact congr_arg _ (sum_Ioo_sub_reindex d
        (fun k i j ↦ indecProj (addQ (R := R) (s + k) (1 : A)) * (-w i j)))

/-- Under a multiplicative $R$-linear projection $\pi : A \to Q$ sending positive-degree homogeneous
elements and positive-index unit operations $Q^k(1)$ ($k > 0$) into an ideal $I \subseteq Q$, every
$Q^s(x)$ ($d > 0$, $x \in A_d$, $s > 0$) projects into $I^2$. -/
theorem indecProj_addQ_mem_sq
    {Q : Type*} [CommRing Q] [Algebra R Q]
    (indecProj : A →ₗ[R] Q)
    (hindec_mul : ∀ u v : A, indecProj (u * v) = indecProj u * indecProj v)
    (I : Ideal Q)
    (hI_pos : ∀ {d : ℕ} {y : A},
      0 < d → y ∈ cartanHomogeneous (R := R) d → indecProj y ∈ I)
    (hI_one : ∀ {k : ℕ}, 0 < k → indecProj (addQ (R := R) k (1 : A)) ∈ I)
    (d : ℕ) {x : A} (hd : 0 < d) (hx : x ∈ cartanHomogeneous (R := R) d)
    {s : ℕ} (hs : 0 < s) :
    indecProj (addQ (R := R) s x) ∈ I ^ 2 := by
  obtain ⟨z, hzI, hzeq⟩ :=
    exists_addQ_eq_mul_sum (R := R) indecProj hindec_mul I hI_pos d hd hx s
  rw [hzeq, sq]
  refine Ideal.add_mem _ (Ideal.mul_mem_mul (hI_one hs) (hI_pos hd hx)) ?_
  refine Submodule.sum_mem _ fun i hi ↦
    Ideal.mul_mem_mul (hI_one (Nat.add_pos_left hs i)) (hzI i hi)

/-- Under the hypotheses of `PaperLib.AlgebraicTopology.SteenrodAlgebra.indecProj_addQ_mem_sq`,
the residue class of $\pi(Q^s(x))$ in the indecomposable quotient $Q / I^2$ vanishes. -/
theorem quotient_indecProj_addQ_eq_zero
    {Q : Type*} [CommRing Q] [Algebra R Q]
    (indecProj : A →ₗ[R] Q)
    (hindec_mul : ∀ u v : A, indecProj (u * v) = indecProj u * indecProj v)
    (I : Ideal Q)
    (hI_pos : ∀ {d : ℕ} {y : A},
      0 < d → y ∈ cartanHomogeneous (R := R) d → indecProj y ∈ I)
    (hI_one : ∀ {k : ℕ}, 0 < k → indecProj (addQ (R := R) k (1 : A)) ∈ I)
    {d s : ℕ} {x : A} (hd : 0 < d) (hx : x ∈ cartanHomogeneous (R := R) d) (hs : 0 < s) :
    Ideal.Quotient.mk (I ^ 2) (indecProj (addQ (R := R) s x)) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr
    (indecProj_addQ_mem_sq (R := R) indecProj hindec_mul I hI_pos hI_one d hd hx hs)

end AdditiveCartanSteenrodAlgebra

section CommutativeIntrinsicSpecialization

variable {R : Type*} {A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [DualSteenrodOps R A] [AdditiveCartanSteenrodOps R A] [IsAdditiveCartanSteenrodAlgebra R A]

/-- Intrinsic specialization on a commutative $R$-algebra $A$: if $I \subseteq A$ is an ideal
containing all positive-degree homogeneous submodules $A_d$ ($d > 0$) and all $Q^k(1)$ ($k > 0$),
then $Q^s(x) \in I^2$ for every $d > 0$, $x \in A_d$, and $s > 0$. -/
theorem addQ_mem_sq_of_mem_cartanHomogeneous
    (I : Ideal A)
    (hI_pos : ∀ {d : ℕ} {y : A}, 0 < d → y ∈ cartanHomogeneous (R := R) d → y ∈ I)
    (hI_one : ∀ {k : ℕ}, 0 < k → addQ (R := R) k (1 : A) ∈ I)
    {d s : ℕ} {x : A} (hd : 0 < d) (hx : x ∈ cartanHomogeneous (R := R) d) (hs : 0 < s) :
    addQ (R := R) s x ∈ I ^ 2 :=
  indecProj_addQ_mem_sq (R := R) LinearMap.id (fun _ _ ↦ rfl) I hI_pos hI_one d hd hx hs

/-- Intrinsic quotient vanishing on a commutative $R$-algebra $A$: under the hypotheses of
`PaperLib.AlgebraicTopology.SteenrodAlgebra.addQ_mem_sq_of_mem_cartanHomogeneous`, the class of
$Q^s(x)$ in $A / I^2$ is zero. -/
theorem quotient_addQ_eq_zero_of_mem_cartanHomogeneous
    (I : Ideal A)
    (hI_pos : ∀ {d : ℕ} {y : A}, 0 < d → y ∈ cartanHomogeneous (R := R) d → y ∈ I)
    (hI_one : ∀ {k : ℕ}, 0 < k → addQ (R := R) k (1 : A) ∈ I)
    {d s : ℕ} {x : A} (hd : 0 < d) (hx : x ∈ cartanHomogeneous (R := R) d) (hs : 0 < s) :
    Ideal.Quotient.mk (I ^ 2) (addQ (R := R) s x) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr
    (addQ_mem_sq_of_mem_cartanHomogeneous (R := R) I hI_pos hI_one hd hx hs)

end CommutativeIntrinsicSpecialization

/-! ### Part 2: Polynomial and Divided-Polynomial Cartan–Steenrod Realizations -/

section PolynomialAndFinsuppModels

variable (R : Type*) [CommRing R]

/-- The $R$-bilinear divided-basis convolution product
$\circ : (\mathbb{N} \to_0 R) \times (\mathbb{N} \to_0 R) \to (\mathbb{N} \to_0 R)$ sending
$\beta_m$ and $\beta_n$ to $\beta_{m + n}$. -/
noncomputable def finsuppCMul :
    (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  Finsupp.lsum R fun m ↦
    LinearMap.toSpanSingleton R ((ℕ →₀ R) →ₗ[R] (ℕ →₀ R))
      (Finsupp.lsum R fun n ↦
        LinearMap.toSpanSingleton R (ℕ →₀ R) (Finsupp.single (m + n) 1))

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.SteenrodAlgebra.finsuppCMul`. -/
lemma finsuppCMul_def :
    finsuppCMul R =
      Finsupp.lsum R fun m ↦
        LinearMap.toSpanSingleton R ((ℕ →₀ R) →ₗ[R] (ℕ →₀ R))
          (Finsupp.lsum R fun n ↦
            LinearMap.toSpanSingleton R (ℕ →₀ R) (Finsupp.single (m + n) 1)) := by
  rfl

/-- On standard basis elements, `PaperLib.AlgebraicTopology.SteenrodAlgebra.finsuppCMul` over $R$
multiplies scalars and adds degrees. -/
@[simp, grind =]
theorem finsuppCMul_single (m n : ℕ) (a b : R) :
    finsuppCMul R (Finsupp.single m a) (Finsupp.single n b) =
      Finsupp.single (m + n) (a * b) := by
  simp [finsuppCMul, Finsupp.smul_single, smul_eq_mul]

/-- The linear map `AlgebraicTopology.finsuppToPoly` over $R$ converts
`PaperLib.AlgebraicTopology.SteenrodAlgebra.finsuppCMul` into multiplication in $R[X]$. -/
@[simp, grind =]
theorem finsuppToPoly_finsuppCMul (u v : ℕ →₀ R) :
    finsuppToPoly R (finsuppCMul R u v) = finsuppToPoly R u * finsuppToPoly R v := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ hu₁ hu₂ => simp [map_add, add_mul, hu₁, hu₂]
  | single m a =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v₁ v₂ hv₁ hv₂ => simp [map_add, mul_add, hv₁, hv₂]
    | single n b =>
      rw [finsuppCMul_single, finsuppToPoly_single, finsuppToPoly_single, finsuppToPoly_single,
        Polynomial.monomial_mul_monomial]

/-- The basis values $Q^s(\beta_d) \in (\mathbb{N} \to_0 R)$ uniquely determined from the unit
values $Q^s(\beta_0) = \beta_{2s}$ by the Cohen–Lada–May triangular recursion
$Q^s(\beta_d) = \beta_{2s + d} - \sum_{0 < i < d} \binom{d - i}{i} Q^{s + i}(\beta_{d - i})$ for
$d > 0$. -/
noncomputable def finsuppCLMBasisQ (d : ℕ) : ℕ → ℕ →₀ R :=
  WellFounded.fix (C := fun _ ↦ ℕ → ℕ →₀ R) Nat.lt_wfRel.wf (fun n ih s ↦
    if n = 0 then
      Finsupp.single (2 * s) 1
    else
      Finsupp.single (2 * s + n) 1 -
        ∑ i : {i // i ∈ Finset.Ioo 0 n},
          ((n - i.1).choose i.1 : R) •
            ih (n - i.1) (by
              have hi := Finset.mem_Ioo.mp i.2
              exact Nat.sub_lt (by omega) hi.1) (s + i.1)) d

/-- At degree $0$, `PaperLib.AlgebraicTopology.SteenrodAlgebra.finsuppCLMBasisQ` sends $(0, s)$ to
$\beta_{2s}$. -/
@[simp, grind =]
theorem finsuppCLMBasisQ_zero (s : ℕ) :
    finsuppCLMBasisQ R 0 s = Finsupp.single (2 * s) 1 := by
  rw [finsuppCLMBasisQ, WellFounded.fix_eq]
  simp

/-- At positive degree $d + 1$, `PaperLib.AlgebraicTopology.SteenrodAlgebra.finsuppCLMBasisQ`
satisfies the Cohen–Lada–May recursive equation subtracting lower-degree dual Steenrod terms from
$\beta_{2s + d + 1}$. -/
theorem finsuppCLMBasisQ_succ (d s : ℕ) :
    finsuppCLMBasisQ R (d + 1) s =
      Finsupp.single (2 * s + (d + 1)) 1 -
        ∑ i ∈ Finset.Ioo 0 (d + 1),
          ((d + 1 - i).choose i : R) • finsuppCLMBasisQ R (d + 1 - i) (s + i) := by
  conv_lhs => rw [finsuppCLMBasisQ, WellFounded.fix_eq]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  congr 1
  exact Finset.sum_attach (Finset.Ioo 0 (d + 1)) fun i ↦
    ((d + 1 - i).choose i : R) • finsuppCLMBasisQ R (d + 1 - i) (s + i)

/-- At degree $1$, `PaperLib.AlgebraicTopology.SteenrodAlgebra.finsuppCLMBasisQ` at $(1, s)$
equals $\beta_{2s + 1}$. -/
theorem finsuppCLMBasisQ_one (s : ℕ) :
    finsuppCLMBasisQ R 1 s = Finsupp.single (2 * s + 1) 1 := by
  rw [finsuppCLMBasisQ_succ R 0 s]
  have hempty : Finset.Ioo 0 1 = ∅ := by decide
  rw [hempty, Finset.sum_empty, sub_zero]

/-- At degree $2$, `PaperLib.AlgebraicTopology.SteenrodAlgebra.finsuppCLMBasisQ` at $(2, s)$
equals $\beta_{2s + 2} - \beta_{2s + 3}$. -/
theorem finsuppCLMBasisQ_two (s : ℕ) :
    finsuppCLMBasisQ R 2 s =
      Finsupp.single (2 * s + 2) 1 - Finsupp.single (2 * s + 3) 1 := by
  rw [finsuppCLMBasisQ_succ R 1 s]
  have hIoo : Finset.Ioo 0 2 = {1} := by decide
  have hidx : 2 * (s + 1) + 1 = 2 * s + 3 := by omega
  rw [hIoo, Finset.sum_singleton]
  simp [finsuppCLMBasisQ_one, hidx]

/-- The $s$-th $R$-linear additive Dyer–Lashof operator
$Q^s : (\mathbb{N} \to_0 R) \to (\mathbb{N} \to_0 R)$ extending
`PaperLib.AlgebraicTopology.SteenrodAlgebra.finsuppCLMBasisQ` $R$-linearly from the standard
basis. -/
noncomputable def finsuppCLMAddQ (s : ℕ) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  Finsupp.lsum R fun d ↦ LinearMap.toSpanSingleton R (ℕ →₀ R) (finsuppCLMBasisQ R d s)

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.SteenrodAlgebra.finsuppCLMAddQ`. -/
lemma finsuppCLMAddQ_def (s : ℕ) :
    finsuppCLMAddQ R s =
      Finsupp.lsum R
        fun d ↦ LinearMap.toSpanSingleton R (ℕ →₀ R) (finsuppCLMBasisQ R d s) := by
  rfl

/-- Evaluation of `PaperLib.AlgebraicTopology.SteenrodAlgebra.finsuppCLMAddQ` on a basis multiple
$r \beta_d$. -/
@[simp, grind =]
theorem finsuppCLMAddQ_single (s d : ℕ) (r : R) :
    finsuppCLMAddQ R s (Finsupp.single d r) = r • finsuppCLMBasisQ R d s := by
  simp [finsuppCLMAddQ]

/-- On the $d$-th basis element $\beta_d$,
`PaperLib.AlgebraicTopology.SteenrodAlgebra.finsuppCLMAddQ` at index $s$ evaluates to
`PaperLib.AlgebraicTopology.SteenrodAlgebra.finsuppCLMBasisQ` at $(d, s)$. -/
@[grind =]
theorem finsuppCLMAddQ_single_one (s d : ℕ) :
    finsuppCLMAddQ R s (Finsupp.single d 1) = finsuppCLMBasisQ R d s := by
  simp

/-- Basis polynomials $Q^s(X^d) \in R[X]$ uniquely determined from the unit values $Q^s(1) = X^{2s}$
by the Cohen–Lada–May triangular recursion
$Q^s(X^d) = X^{2s + d} - \sum_{0 < i < d} \binom{d - i}{i} Q^{s + i}(X^{d - i})$ for $d > 0$,
defined as the `AlgebraicTopology.finsuppToPoly` image of
`PaperLib.AlgebraicTopology.SteenrodAlgebra.finsuppCLMBasisQ`. -/
@[expose]
noncomputable def polyCLMBasisQ (d : ℕ) : ℕ → Polynomial R :=
  fun s ↦ finsuppToPoly R (finsuppCLMBasisQ R d s)

/-- `AlgebraicTopology.finsuppToPoly` maps
`PaperLib.AlgebraicTopology.SteenrodAlgebra.finsuppCLMBasisQ` identically to
`PaperLib.AlgebraicTopology.SteenrodAlgebra.polyCLMBasisQ`. -/
@[simp, grind =]
theorem finsuppToPoly_finsuppCLMBasisQ (d s : ℕ) :
    finsuppToPoly R (finsuppCLMBasisQ R d s) = polyCLMBasisQ R d s :=
  rfl

/-- At degree $0$, `PaperLib.AlgebraicTopology.SteenrodAlgebra.polyCLMBasisQ` sends $(0, s)$ to
$X^{2s}$. -/
@[simp, grind =]
theorem polyCLMBasisQ_zero (s : ℕ) :
    polyCLMBasisQ R 0 s = Polynomial.monomial (2 * s) 1 := by
  rw [← finsuppToPoly_finsuppCLMBasisQ, finsuppCLMBasisQ_zero, finsuppToPoly_single]

/-- At positive degree $d + 1$, `PaperLib.AlgebraicTopology.SteenrodAlgebra.polyCLMBasisQ`
satisfies the Cohen–Lada–May recursive equation subtracting lower-degree dual Steenrod terms from
$X^{2s + d + 1}$. -/
theorem polyCLMBasisQ_succ (d s : ℕ) :
    polyCLMBasisQ R (d + 1) s =
      Polynomial.monomial (2 * s + (d + 1)) 1 -
        ∑ i ∈ Finset.Ioo 0 (d + 1),
          ((d + 1 - i).choose i : R) • polyCLMBasisQ R (d + 1 - i) (s + i) := by
  rw [← finsuppToPoly_finsuppCLMBasisQ, finsuppCLMBasisQ_succ, map_sub, finsuppToPoly_single,
    map_sum]
  simp only [map_smul, finsuppToPoly_finsuppCLMBasisQ]

/-- At degree $1$, `PaperLib.AlgebraicTopology.SteenrodAlgebra.polyCLMBasisQ` at $(1, s)$ equals
$X^{2s + 1}$. -/
theorem polyCLMBasisQ_one (s : ℕ) :
    polyCLMBasisQ R 1 s = Polynomial.monomial (2 * s + 1) 1 := by
  rw [← finsuppToPoly_finsuppCLMBasisQ, finsuppCLMBasisQ_one, finsuppToPoly_single]

/-- At degree $2$, `PaperLib.AlgebraicTopology.SteenrodAlgebra.polyCLMBasisQ` at $(2, s)$ equals
$X^{2s + 2} - X^{2s + 3}$. -/
theorem polyCLMBasisQ_two (s : ℕ) :
    polyCLMBasisQ R 2 s =
      Polynomial.monomial (2 * s + 2) 1 - Polynomial.monomial (2 * s + 3) 1 := by
  rw [← finsuppToPoly_finsuppCLMBasisQ, finsuppCLMBasisQ_two, map_sub, finsuppToPoly_single,
    finsuppToPoly_single]

/-- The $s$-th $R$-linear additive Dyer–Lashof operator $Q^s : R[X] \to R[X]$ extending
`PaperLib.AlgebraicTopology.SteenrodAlgebra.polyCLMBasisQ` $R$-linearly from monomials. -/
noncomputable def polyCLMAddQ (s : ℕ) : Polynomial R →ₗ[R] Polynomial R :=
  Polynomial.lsum fun d ↦ LinearMap.toSpanSingleton R (Polynomial R) (polyCLMBasisQ R d s)

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.SteenrodAlgebra.polyCLMAddQ`. -/
lemma polyCLMAddQ_def (s : ℕ) :
    polyCLMAddQ R s =
      Polynomial.lsum fun d ↦ LinearMap.toSpanSingleton R (Polynomial R) (polyCLMBasisQ R d s) := by
  rfl

/-- Evaluation of `PaperLib.AlgebraicTopology.SteenrodAlgebra.polyCLMAddQ` on a monomial
$r X^d$. -/
@[simp, grind =]
theorem polyCLMAddQ_monomial (s d : ℕ) (r : R) :
    polyCLMAddQ R s (Polynomial.monomial d r) = r • polyCLMBasisQ R d s := by
  simp [polyCLMAddQ]

/-- On $X^d$, `PaperLib.AlgebraicTopology.SteenrodAlgebra.polyCLMAddQ` at index $s$ evaluates to
`PaperLib.AlgebraicTopology.SteenrodAlgebra.polyCLMBasisQ` at $(d, s)$. -/
@[grind =]
theorem polyCLMAddQ_monomial_one (s d : ℕ) :
    polyCLMAddQ R s (Polynomial.monomial d 1) = polyCLMBasisQ R d s := by
  simp

/-- Canonical positive-degree
`PaperLib.AlgebraicTopology.SteenrodAlgebra.AdditiveCartanSteenrodOps` structure on
`Polynomial R`, with degree-$d$ homogeneous submodule $R \cdot X^d$ and additive Dyer–Lashof
operations `PaperLib.AlgebraicTopology.SteenrodAlgebra.polyCLMAddQ`. -/
noncomputable scoped instance instAdditiveCartanSteenrodOpsPolynomial :
    AdditiveCartanSteenrodOps R (Polynomial R) where
  addQ := polyCLMAddQ R
  cartanHomogeneous d := Submodule.span R {Polynomial.monomial d 1}

/-- On `Polynomial R`, `PaperLib.AlgebraicTopology.SteenrodAlgebra.addQ` equals
`PaperLib.AlgebraicTopology.SteenrodAlgebra.polyCLMAddQ`. -/
@[simp, grind =]
theorem addQ_polynomial_eq (s : ℕ) :
    addQ (R := R) (A := Polynomial R) s = polyCLMAddQ R s := rfl

/-- On `Polynomial R`, the degree-$d$ homogeneous submodule is $R \cdot X^d$. -/
@[simp, grind =]
theorem cartanHomogeneous_polynomial (d : ℕ) :
    cartanHomogeneous (R := R) (A := Polynomial R) d =
      Submodule.span R {Polynomial.monomial d 1} := rfl

/-- `Polynomial R` equipped with `AlgebraicTopology.instDualSteenrodOpsPolynomial` and
`PaperLib.AlgebraicTopology.SteenrodAlgebra.instAdditiveCartanSteenrodOpsPolynomial` is a genuine
`PaperLib.AlgebraicTopology.SteenrodAlgebra.IsAdditiveCartanSteenrodAlgebra`. -/
scoped instance instIsAdditiveCartanSteenrodAlgebraPolynomial :
    IsAdditiveCartanSteenrodAlgebra R (Polynomial R) where
  steenrodP_mem_homogeneous {d i x} hx hi := by
    rw [cartanHomogeneous_polynomial, Submodule.mem_span_singleton] at hx ⊢
    obtain ⟨r, rfl⟩ := hx
    have hle : i ≤ d := (Finset.mem_Ioo.mp hi).2.le
    refine ⟨r * (d - i).choose i, ?_⟩
    rw [map_smul, steenrodP_polynomial_monomial_one]
    simp only [hle, ↓reduceIte, Polynomial.smul_monomial, smul_eq_mul, mul_one]
  addQ_one_mul {d x} hd hx s := by
    rw [cartanHomogeneous_polynomial, Submodule.mem_span_singleton] at hx
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
    simp only [addQ_polynomial_eq]
    have hone : (1 : Polynomial R) = Polynomial.monomial 0 1 := Polynomial.monomial_zero_one.symm
    rw [hone, polyCLMAddQ_monomial_one, polyCLMBasisQ_zero, mul_smul_comm,
      Polynomial.monomial_mul_monomial, one_mul, map_smul, polyCLMAddQ_monomial_one]
    have hsum : (∑ i ∈ Finset.Ioo 0 (d' + 1),
        polyCLMAddQ R (s + i) (steenrodP (R := R) i (r • Polynomial.monomial (d' + 1) 1))) =
        r • ∑ i ∈ Finset.Ioo 0 (d' + 1),
          ((d' + 1 - i).choose i : R) • polyCLMBasisQ R (d' + 1 - i) (s + i) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hle : i ≤ d' + 1 := (Finset.mem_Ioo.mp hi).2.le
      rw [map_smul, map_smul, steenrodP_polynomial_monomial_one]
      simp only [hle, ↓reduceIte, polyCLMAddQ_monomial]
    rw [hsum, ← smul_add, polyCLMBasisQ_succ R d' s, sub_add_cancel]

/-- `AlgebraicTopology.finsuppToPoly` intertwines
`PaperLib.AlgebraicTopology.SteenrodAlgebra.finsuppCLMAddQ` on $\mathbb{N} \to_0 R$ with
`PaperLib.AlgebraicTopology.SteenrodAlgebra.addQ` on `Polynomial R`. -/
@[simp, grind =]
theorem finsuppToPoly_finsuppCLMAddQ (s : ℕ) (x : ℕ →₀ R) :
    finsuppToPoly R (finsuppCLMAddQ R s x) =
      addQ (R := R) s (finsuppToPoly R x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | single d r => simp

/-- Every positive-degree homogeneous polynomial in `Polynomial R` lies in the augmentation ideal
$(X) \subseteq R[X]$. -/
theorem mem_span_X_of_mem_cartanHomogeneous_polynomial {d : ℕ} {y : Polynomial R}
    (hd : 0 < d) (hy : y ∈ cartanHomogeneous (R := R) d) :
    y ∈ Ideal.span {Polynomial.X} := by
  rw [cartanHomogeneous_polynomial, Submodule.mem_span_singleton] at hy
  obtain ⟨r, rfl⟩ := hy
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Polynomial.smul_monomial, smul_eq_mul, mul_one, Ideal.mem_span_singleton]
  refine ⟨Polynomial.monomial d' r, ?_⟩
  rw [← Polynomial.monomial_one_one_eq_X, Polynomial.monomial_mul_monomial, one_mul,
    add_comm 1 d']

/-- For every $k > 0$, $Q^k(1) = X^{2k}$ in `Polynomial R` belongs to the augmentation ideal
$(X) \subseteq R[X]$. -/
theorem addQ_one_mem_span_X_polynomial {k : ℕ} (hk : 0 < k) :
    addQ (R := R) k (1 : Polynomial R) ∈ Ideal.span {Polynomial.X} := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hone : (1 : Polynomial R) = Polynomial.monomial 0 1 := Polynomial.monomial_zero_one.symm
  rw [hone, addQ_polynomial_eq, polyCLMAddQ_monomial_one, polyCLMBasisQ_zero,
    Ideal.mem_span_singleton]
  refine ⟨Polynomial.monomial (2 * k' + 1) 1, ?_⟩
  rw [← Polynomial.monomial_one_one_eq_X, Polynomial.monomial_mul_monomial, one_mul]
  have hk1 : 1 + (2 * k' + 1) = 2 * (k' + 1) := by omega
  rw [hk1]

end PolynomialAndFinsuppModels

/-! ### Part 3: Positive-Degree Non-Vacuity, Degree-Zero Model, and Non-Tautology Witnesses -/

section PolynomialWitnesses

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Over a nontrivial commutative ring $R$, $1 \in R[X]$ does not belong to the augmentation ideal
$(X) \subseteq R[X]$. -/
theorem one_notMem_span_X_polynomial :
    (1 : Polynomial R) ∉ Ideal.span {Polynomial.X} :=
  mt (Ideal.span_singleton_eq_top.mp ∘ (Ideal.eq_top_iff_one _).mpr) Polynomial.not_isUnit_X

/-- Over any nontrivial commutative ring $R$, `Polynomial R` possesses a nonzero homogeneous
element in positive degree. -/
theorem exists_pos_cartanHomogeneous_polynomial_ne_zero :
    ∃ d > 0, ∃ x ∈ cartanHomogeneous (R := R) (A := Polynomial R) d, x ≠ 0 := by
  refine ⟨2, by omega, Polynomial.monomial 2 1, ?_, ?_⟩
  · rw [cartanHomogeneous_polynomial]
    exact Submodule.subset_span (Set.mem_singleton _)
  · intro h
    have h2 := congr_arg (fun p : Polynomial R ↦ p.coeff 2) h
    simp at h2

/-- Over any nontrivial commutative ring $R$, `Polynomial R` possesses a nonzero additive
Dyer–Lashof operation $Q^s$ at positive index $s > 0$. -/
theorem exists_pos_addQ_polynomial_ne_zero :
    ∃ s > 0, addQ (R := R) (A := Polynomial R) s ≠ 0 := by
  refine ⟨1, by omega, fun h ↦ ?_⟩
  have hval := congr_arg (fun f : Polynomial R →ₗ[R] Polynomial R ↦
    (f (Polynomial.monomial 0 1)).coeff 2) h
  simp only [addQ_polynomial_eq, polyCLMAddQ_monomial_one, polyCLMBasisQ_zero, mul_one,
    LinearMap.zero_apply, Polynomial.coeff_zero, Polynomial.coeff_monomial_same] at hval
  exact one_ne_zero hval

/-- Existential non-vacuity witness: over any nontrivial commutative ring $R$, `Polynomial R` is
nontrivial and carries a
`PaperLib.AlgebraicTopology.SteenrodAlgebra.AdditiveCartanSteenrodOps` structure satisfying
`PaperLib.AlgebraicTopology.SteenrodAlgebra.IsAdditiveCartanSteenrodAlgebra`. -/
theorem exists_isAdditiveCartanSteenrodAlgebra :
    Nontrivial (Polynomial R) ∧
      ∃ ops : AdditiveCartanSteenrodOps R (Polynomial R),
        @IsAdditiveCartanSteenrodAlgebra R (Polynomial R) _ _ _ _ ops :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end PolynomialWitnesses

section PolynomialZModTwoWitnesses

/-- Over $\mathbb{Z}/2\mathbb{Z}$, on the positive-degree homogeneous element $X^2$ ($d = 2 > 0$)
and operation index $s = 1 > 0$, $Q^1(X^2) = X^4 - X^5 \neq 0$ in
$(\mathbb{Z}/2\mathbb{Z})[X]$. -/
theorem addQ_one_X_sq_ne_zero_zmod_two :
    addQ (R := ZMod 2) 1 (Polynomial.monomial 2 (1 : ZMod 2)) ≠ 0 := by
  simp only [addQ_polynomial_eq, polyCLMAddQ_monomial_one, polyCLMBasisQ_two]
  intro h
  have h4 := congr_arg (fun p : Polynomial (ZMod 2) ↦ p.coeff 4) h
  simp [Polynomial.coeff_monomial] at h4

/-- Over $\mathbb{Z}/2\mathbb{Z}$, $Q^1(X^2)$ lies in the square $(X)^2$ of the augmentation ideal
in $(\mathbb{Z}/2\mathbb{Z})[X]$. -/
theorem addQ_one_X_sq_mem_sq_zmod_two :
    addQ (R := ZMod 2) 1 (Polynomial.monomial 2 (1 : ZMod 2)) ∈
      Ideal.span ({Polynomial.X} : Set (Polynomial (ZMod 2))) ^ 2 := by
  refine addQ_mem_sq_of_mem_cartanHomogeneous (R := ZMod 2)
    (Ideal.span {Polynomial.X})
    (fun hd hy ↦ mem_span_X_of_mem_cartanHomogeneous_polynomial (ZMod 2) hd hy)
    (fun hk ↦ addQ_one_mem_span_X_polynomial (ZMod 2) hk)
    (d := 2) (by omega) ?_ (by omega)
  rw [cartanHomogeneous_polynomial]
  exact Submodule.subset_span (Set.mem_singleton _)

/-- Over $\mathbb{Z}/2\mathbb{Z}$, for every homogeneous polynomial $x \in A_d$ of degree $d > 0$
and every $s > 0$, $Q^s(x)$ vanishes in the indecomposable quotient
$(\mathbb{Z}/2\mathbb{Z})[X] / (X)^2$. -/
theorem quotient_addQ_polynomial_eq_zero_zmod_two
    {d s : ℕ} {x : Polynomial (ZMod 2)} (hd : 0 < d)
    (hx : x ∈ cartanHomogeneous (R := ZMod 2) d) (hs : 0 < s) :
    Ideal.Quotient.mk (Ideal.span ({Polynomial.X} : Set (Polynomial (ZMod 2))) ^ 2)
      (addQ (R := ZMod 2) s x) = 0 :=
  quotient_addQ_eq_zero_of_mem_cartanHomogeneous (R := ZMod 2)
    (Ideal.span {Polynomial.X})
    (fun hd' hy ↦ mem_span_X_of_mem_cartanHomogeneous_polynomial (ZMod 2) hd' hy)
    (fun hk ↦ addQ_one_mem_span_X_polynomial (ZMod 2) hk)
    hd hx hs

end PolynomialZModTwoWitnesses

section DegreeZeroAndInvalidModels

/-- Degree-zero (trivial positive-degree)
`PaperLib.AlgebraicTopology.SteenrodAlgebra.AdditiveCartanSteenrodOps` model on any $R$-algebra
$A$, where $Q^0 = \mathrm{id}_A$, $Q^{s+1} = 0$, $A_0 = \top$, and $A_{d+1} = \bot$. -/
@[expose, instance_reducible]
def degreeZeroAdditiveCartanSteenrodOps (R : Type*) (A : Type*)
    [CommRing R] [Ring A] [Algebra R A] :
    AdditiveCartanSteenrodOps R A where
  addQ s := if s = 0 then LinearMap.id else 0
  cartanHomogeneous d := if d = 0 then ⊤ else ⊥

/-- Definitional unfolding of
`PaperLib.AlgebraicTopology.SteenrodAlgebra.degreeZeroAdditiveCartanSteenrodOps`. -/
lemma degreeZeroAdditiveCartanSteenrodOps_def (R : Type*) (A : Type*)
    [CommRing R] [Ring A] [Algebra R A] :
    degreeZeroAdditiveCartanSteenrodOps R A =
      { addQ := fun s ↦ if s = 0 then LinearMap.id else 0
        cartanHomogeneous := fun d ↦ if d = 0 then ⊤ else ⊥ } := rfl

/-- Non-tautology `PaperLib.AlgebraicTopology.SteenrodAlgebra.AdditiveCartanSteenrodOps`
assignment on `Polynomial R` setting $Q^s = \mathrm{id}_{R[X]}$ and $A_d = \top$, which violates
the Cohen–Lada–May relation on $X^2 \in R[X]$ whenever $R$ is nontrivial. -/
@[expose, instance_reducible]
noncomputable def invalidPolyAdditiveCartanSteenrodOps (R : Type*) [CommRing R] :
    AdditiveCartanSteenrodOps R (Polynomial R) where
  addQ _ := LinearMap.id
  cartanHomogeneous _ := ⊤

/-- Definitional unfolding of
`PaperLib.AlgebraicTopology.SteenrodAlgebra.invalidPolyAdditiveCartanSteenrodOps`. -/
lemma invalidPolyAdditiveCartanSteenrodOps_def (R : Type*) [CommRing R] :
    invalidPolyAdditiveCartanSteenrodOps R =
      { addQ := fun _ ↦ LinearMap.id, cartanHomogeneous := fun _ ↦ ⊤ } := rfl

end DegreeZeroAndInvalidModels

section DegreeZeroModelProperties

attribute [local instance] trivialDualSteenrodOps
attribute [local instance] degreeZeroAdditiveCartanSteenrodOps

variable {R : Type*} {A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Under `degreeZeroAdditiveCartanSteenrodOps`, $Q^0$ acts as the identity on $A$. -/
@[simp, grind =]
theorem degreeZeroAdditiveCartanSteenrodOps_addQ_zero_apply (x : A) :
    addQ (R := R) 0 x = x := rfl

/-- Under `degreeZeroAdditiveCartanSteenrodOps`, $Q^{s+1} = 0$. -/
@[simp, grind =]
theorem degreeZeroAdditiveCartanSteenrodOps_addQ_succ (s : ℕ) :
    addQ (R := R) (A := A) (s + 1) = 0 := rfl

/-- Under `degreeZeroAdditiveCartanSteenrodOps`, the degree-$0$ submodule is $\top$. -/
@[simp, grind =]
theorem degreeZeroAdditiveCartanSteenrodOps_homogeneous_zero :
    cartanHomogeneous (R := R) (A := A) 0 = ⊤ := rfl

/-- Under `degreeZeroAdditiveCartanSteenrodOps`, every positive-degree submodule $A_{d+1}$ is
$\bot$. -/
@[simp, grind =]
theorem degreeZeroAdditiveCartanSteenrodOps_homogeneous_succ (d : ℕ) :
    cartanHomogeneous (R := R) (A := A) (d + 1) = ⊥ := rfl

variable (R A) in
/-- On any $R$-algebra $A$ equipped with `AlgebraicTopology.trivialDualSteenrodOps`,
`PaperLib.AlgebraicTopology.SteenrodAlgebra.degreeZeroAdditiveCartanSteenrodOps` satisfies
`PaperLib.AlgebraicTopology.SteenrodAlgebra.IsAdditiveCartanSteenrodAlgebra`. -/
theorem isAdditiveCartanSteenrodAlgebra_degreeZero :
    IsAdditiveCartanSteenrodAlgebra R A where
  steenrodP_mem_homogeneous {d i x} hx hi := by
    have hd : 0 < d := (Finset.mem_Ioo.mp hi).1.trans (Finset.mem_Ioo.mp hi).2
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
    rw [degreeZeroAdditiveCartanSteenrodOps_homogeneous_succ, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact zero_mem _
  addQ_one_mul {d x} hd hx _ := by
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
    rw [degreeZeroAdditiveCartanSteenrodOps_homogeneous_succ, Submodule.mem_bot] at hx
    subst hx
    simp

/-- On any nontrivial $R$-algebra $A$, the degree-$0$ and degree-$1$ submodules of
`PaperLib.AlgebraicTopology.SteenrodAlgebra.degreeZeroAdditiveCartanSteenrodOps` are distinct
($\top \neq \bot$). -/
theorem degreeZero_cartanHomogeneous_zero_ne_one [Nontrivial A] :
    cartanHomogeneous (R := R) (A := A) 0 ≠ cartanHomogeneous (R := R) (A := A) 1 :=
  top_ne_bot

/-- Under `PaperLib.AlgebraicTopology.SteenrodAlgebra.degreeZeroAdditiveCartanSteenrodOps`, every
positive-degree homogeneous element maps into any ideal $I \subseteq Q$ under any $R$-linear map
$\pi : A \to Q$. -/
theorem degreeZero_indecProj_mem_of_pos
    {Q : Type*} [CommRing Q] [Algebra R Q] (indecProj : A →ₗ[R] Q) (I : Ideal Q)
    {d : ℕ} {y : A} (hd : 0 < d) (hy : y ∈ cartanHomogeneous (R := R) (A := A) d) :
    indecProj y ∈ I := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [degreeZeroAdditiveCartanSteenrodOps_homogeneous_succ, Submodule.mem_bot] at hy
  rw [hy, map_zero]
  exact I.zero_mem

end DegreeZeroModelProperties

section InvalidPolyWitness

attribute [local instance] invalidPolyAdditiveCartanSteenrodOps

/-- Under `invalidPolyAdditiveCartanSteenrodOps`, every $Q^s$ equals `LinearMap.id`. -/
@[simp, grind =]
theorem invalidPolyAdditiveCartanSteenrodOps_addQ {R : Type*} [CommRing R] (s : ℕ) :
    addQ (R := R) (A := Polynomial R) s = LinearMap.id := rfl

/-- Under `invalidPolyAdditiveCartanSteenrodOps`, every homogeneous submodule equals $\top$. -/
@[simp, grind =]
theorem invalidPolyAdditiveCartanSteenrodOps_homogeneous {R : Type*} [CommRing R] (d : ℕ) :
    cartanHomogeneous (R := R) (A := Polynomial R) d = ⊤ := rfl

/-- Non-tautology witness on `Polynomial R`: over any nontrivial commutative ring $R$,
`PaperLib.AlgebraicTopology.SteenrodAlgebra.invalidPolyAdditiveCartanSteenrodOps` violates
`PaperLib.AlgebraicTopology.SteenrodAlgebra.IsAdditiveCartanSteenrodAlgebra` because at $d = 2$
and $x = X^2$, $Q^0(1) \cdot X^2 = X^2 \neq X^2 + X = Q^0(X^2) + Q^1(P_1(X^2))$. -/
theorem not_isAdditiveCartanSteenrodAlgebra_invalidPoly (R : Type*) [CommRing R]
    [Nontrivial R] :
    ¬ IsAdditiveCartanSteenrodAlgebra R (Polynomial R) := by
  intro h
  have hclm := h.addQ_one_mul (d := 2) (x := Polynomial.monomial 2 (1 : R))
    (by omega) Submodule.mem_top 0
  have hIoo : Finset.Ioo 0 2 = {1} := by decide
  rw [hIoo, Finset.sum_singleton] at hclm
  simp only [invalidPolyAdditiveCartanSteenrodOps_addQ, LinearMap.id_apply, one_mul,
    steenrodP_polynomial_monomial_one, Nat.reduceLeDiff, ↓reduceIte, Nat.add_one_sub_one,
    Nat.choose_self, Nat.cast_one] at hclm
  have h0 : Polynomial.monomial 1 (1 : R) = 0 := by
    have hsub := sub_eq_zero.mpr hclm
    simp only [sub_add_cancel_left, neg_eq_zero] at hsub
    exact hsub
  have h1 := congr_arg (fun p : Polynomial R ↦ p.coeff 1) h0
  simp at h1

/-- Existential non-tautology witness on `Polynomial R` over any nontrivial commutative ring $R$. -/
theorem exists_not_isAdditiveCartanSteenrodAlgebra (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (Polynomial R) ∧
      ∃ ops : AdditiveCartanSteenrodOps R (Polynomial R),
        ¬ @IsAdditiveCartanSteenrodAlgebra R (Polynomial R) _ _ _ _ ops :=
  ⟨inferInstance, invalidPolyAdditiveCartanSteenrodOps R,
    not_isAdditiveCartanSteenrodAlgebra_invalidPoly R⟩

end InvalidPolyWitness

end PaperLib.AlgebraicTopology.SteenrodAlgebra
