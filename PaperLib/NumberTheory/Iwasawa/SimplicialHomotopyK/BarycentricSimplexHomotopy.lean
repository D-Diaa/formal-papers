/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Barycentric Simplex Coordinate Rings and Karoubi--Villamayor Prism Homotopies

Under standard Lean axioms, this module develops the algebraic simplicial homotopy theory of
polynomial simplex coordinate rings $\Delta^k(R) = R[X_0, \dots, X_{k-1}]$ underlying
Karoubi--Villamayor and Quillen algebraic $K$-theory. We construct the barycentric partition of
unity $(t_0, \dots, t_k)$ on $\Delta^k(R)$, prove its universal lifting property for commutative
$R$-algebras, build the simplicial face and degeneracy algebra homomorphisms together with affine
prism homotopy operators $h_j : \Delta^{k+1}(R) \to \Delta^k(R)[T]$ connecting evaluation at
$T = 0$ and $T = 1$, establish $\pi_0 \cong F(R)$ and trivial higher simplicial homotopy for
$\mathbb{A}^1$-invariant functors, and prove exactness, naturality, and acyclic suspension
compatibility for the Karoubi--Villamayor connecting homomorphism.

## Main definitions

- `barycentricCoord`, `liftBarycentric`: barycentric coordinates on $\Delta^k(R)$ and universal
  $R$-algebra lifting of unit-sum weight tuples.
- `insertZeroWeight`, `mergeAdjacentWeight`, `prismSplitWeight`, `faceAlgHom`, `degeneracyAlgHom`,
  `vertexEvalAlgHom`, `prismHomotopy`: simplicial face/degeneracy $R$-algebra homomorphisms and
  affine prism homotopy operators $h_j : \Delta^{k+1}(R) \to \Delta^k(R)[T]$.
- `SimplicialFaceComplex`, `IsSimplicialAbelian`, `mooreDiffPos`, `cycleSubgroup`,
  `boundarySubgroup`, `SimplicialHomotopyGroup`: alternating Moore differential $d_{k+1}$ and
  simplicial homotopy groups $\pi_n$.
- `AlgAbMap`, `IsCovariantAlgFunctor`, `IsAffineInvariant`, `inducedSimplicialComplex`: covariant
  functors from commutative $R$-algebras to abelian groups and $\mathbb{A}^1$-invariance.
- `SimplicialShortExactSeq`, `IsSimplicialShortExact`, `mapHomotopyGroup`, `connectingHom`,
  `kvPathSubgroup`, `kvLoopSubgroup`, `kvPathEvalOneHom`, `kvPathScaleHom`: Karoubi--Villamayor
  connecting homomorphism and algebraic path-loop fibration $0 \to \Omega(R) \to P(R) \to R \to 0$.

## Main results

- `sum_barycentricCoord`, `liftBarycentric_barycentricCoord`, `algHom_ext_of_barycentricCoord`:
  partition-of-unity universal property of $\Delta^k(R)$.
- `faceAlgHom_comp_faceAlgHom`, `faceAlgHom_comp_degeneracyAlgHom`, `polyEval_comp_prismHomotopy`:
  simplicial identities and prism endpoint laws $\mathrm{ev}_{T=0} \circ h_j = \partial_{j+1}$,
  $\mathrm{ev}_{T=1} \circ h_j = \partial_j$.
- `mooreDiffPos_comp_eq_zero`, `affineInvariantPiZeroEquiv`,
  `affineInvariant_higher_homotopy_eq_zero`: chain complex law $d^2 = 0$,
  $\pi_0(F(\Delta^\bullet(R))) \cong F(R)$, and $\pi_{n+1}(F(\Delta^\bullet(R))) = 0$.
- `connectingHom_exact_sequence`, `connectingHom_naturality`,
  `connectingHomEquivOfAcyclicMiddle`, `kvPathLoop_shortExact_and_contractible`: exactness,
  naturality, acyclic suspension isomorphism, and Karoubi--Villamayor path-loop contractibility.

## References

* [M. Karoubi and O. Villamayor, *K-théorie algébrique et K-théorie topologique. I*], Math. Z.
  **121** (1971), 248--258.
* [D. Quillen, *Higher algebraic K-theory: I*], Lecture Notes in Mathematics, vol. 341, Springer,
  Berlin, 1973, pp. 85--147.
-/

public section

noncomputable section

open scoped BigOperators
open Polynomial

universe u v

namespace PaperLib.NumberTheory.Iwasawa.SimplicialHomotopyK.BarycentricSimplexHomotopy

/-! ### 1. Algebraic Simplex Coordinate Rings and Barycentric Universal Property -/

/-- The $i$-th barycentric coordinate $t_i \in \Delta^k(R) = R[X_0, \dots, X_{k-1}]$ for
$i \in \mathrm{Fin}(k + 1)$, defined by $t_0 = 1 - \sum_{m < k} X_m$ and $t_{m+1} = X_m$
(`\label{def:shk-bsh-simplex-ring}`). -/
def barycentricCoord (R : Type u) [CommRing R] (k : ℕ) (i : Fin (k + 1)) :
    MvPolynomial (Fin k) R :=
  Fin.cases (1 - ∑ m : Fin k, MvPolynomial.X m) (fun m ↦ MvPolynomial.X m) i
/-- Evaluation of `barycentricCoord` at index `0` (`\label{def:shk-bsh-simplex-ring}`). -/
@[simp]
theorem barycentricCoord_zero (R : Type u) [CommRing R] (k : ℕ) :
    barycentricCoord R k 0 = 1 - ∑ m : Fin k, MvPolynomial.X m := by
  rfl
/-- Evaluation of `barycentricCoord` at `m.succ` (`\label{def:shk-bsh-simplex-ring}`). -/
@[simp]
theorem barycentricCoord_succ (R : Type u) [CommRing R] (k : ℕ) (m : Fin k) :
    barycentricCoord R k m.succ = MvPolynomial.X m := by
  rfl
/-- Partition of unity $\sum_{i = 0}^k t_i = 1$ in $\Delta^k(R)$
(`\label{thm:shk-bsh-barycentric-universal}`). -/
theorem sum_barycentricCoord (R : Type u) [CommRing R] (k : ℕ) :
    (∑ i : Fin (k + 1), barycentricCoord R k i) = 1 := by
  rw [Fin.sum_univ_succ, barycentricCoord_zero]
  simp only [barycentricCoord_succ]
  exact sub_add_cancel 1 (∑ m : Fin k, MvPolynomial.X m)
/-- Universal $R$-algebra lift $\Delta^k(R) \to_{\mathrm{Alg}[R]} A$ associated to a weight tuple
$w : \mathrm{Fin}(k + 1) \to A$ sending $X_m \mapsto w_{m + 1}$
(`\label{def:shk-bsh-simplex-ring}`). -/
def liftBarycentric {R : Type u} {A : Type*} [CommRing R] [CommRing A] [Algebra R A] {k : ℕ}
    (w : Fin (k + 1) → A) : MvPolynomial (Fin k) R →ₐ[R] A :=
  MvPolynomial.aeval (fun m : Fin k ↦ w m.succ)
/-- **Universal Property of Barycentric Coordinates**: if $\sum_{i = 0}^k w_i = 1$ in $A$, then
`liftBarycentric w` sends every barycentric coordinate $t_i$ to $w_i$
(`\label{thm:shk-bsh-barycentric-universal}`). -/
theorem liftBarycentric_barycentricCoord {R : Type u} {A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {k : ℕ} {w : Fin (k + 1) → A} (hw : (∑ i : Fin (k + 1), w i) = 1)
    (i : Fin (k + 1)) :
    liftBarycentric (R := R) w (barycentricCoord R k i) = w i := by
  refine Fin.cases ?_ (fun m ↦ MvPolynomial.aeval_X (fun x : Fin k ↦ w x.succ) m) i
  change MvPolynomial.aeval (fun m : Fin k ↦ w m.succ) (1 - ∑ m : Fin k, MvPolynomial.X m) = w 0
  rw [map_sub, map_one, map_sum]
  simp only [MvPolynomial.aeval_X]
  rw [Fin.sum_univ_succ] at hw
  calc
    1 - ∑ x : Fin k, w x.succ = (w 0 + ∑ x : Fin k, w x.succ) - ∑ x : Fin k, w x.succ := by
      rw [hw]
    _ = w 0 := add_sub_cancel_right (w 0) _
/-- Uniqueness half of the barycentric universal property: two $R$-algebra homomorphisms out of
$\Delta^k(R)$ agreeing on all barycentric coordinates are equal
(`\label{thm:shk-bsh-barycentric-universal}`). -/
theorem algHom_ext_of_barycentricCoord {R : Type u} {A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {k : ℕ} {φ ψ : MvPolynomial (Fin k) R →ₐ[R] A}
    (h : ∀ i : Fin (k + 1), φ (barycentricCoord R k i) = ψ (barycentricCoord R k i)) :
    φ = ψ :=
  MvPolynomial.algHom_ext fun m ↦ h m.succ

/-! ### 2. Simplicial Face/Degeneracy Maps and Affine Prism Homotopy Operators -/
/-- Inserts `0` at index `i` of a weight tuple `w : Fin n → A`
(`\label{def:shk-bsh-prism-operators}`). -/
def insertZeroWeight {A : Type*} [Zero A] :
    ∀ {n : ℕ}, Fin (n + 1) → (Fin n → A) → Fin (n + 1) → A
  | 0, _, w => Fin.cases 0 w
  | _ + 1, i, w =>
    Fin.cases (Fin.cases 0 w)
      (fun i' ↦ Fin.cases (w 0) (insertZeroWeight i' (fun x ↦ w x.succ))) i
@[simp]
private theorem insertZeroWeight_zero {A : Type*} [Zero A] {n : ℕ} (w : Fin n → A) :
    insertZeroWeight 0 w = Fin.cases 0 w := by
  cases n <;> rfl
@[simp]
private theorem insertZeroWeight_succ {A : Type*} [Zero A] {m : ℕ} (i' : Fin (m + 1))
    (w : Fin (m + 1) → A) :
    insertZeroWeight i'.succ w = Fin.cases (w 0) (insertZeroWeight i' (fun x ↦ w x.succ)) :=
  rfl
/-- Merging adjacent coordinates $u_j + u_{j+1}$ at index $j$ for simplicial degeneracies
(`\label{def:shk-bsh-prism-operators}`). -/
def mergeAdjacentWeight {A : Type*} [Add A] :
    ∀ {n : ℕ}, Fin (n + 1) → (Fin (n + 2) → A) → Fin (n + 1) → A
  | 0, _, u => fun _ ↦ u 0 + u 1
  | _ + 1, j, u =>
    Fin.cases (Fin.cases (u 0 + u 1) (fun x ↦ u x.succ.succ))
      (fun j' ↦ Fin.cases (u 0) (mergeAdjacentWeight j' (fun x ↦ u x.succ))) j
/-- Affine prism splitting of $w_j$ into $((1 - t) w_j, t w_j)$ at index $j$
(`\label{def:shk-bsh-prism-operators}`). -/
def prismSplitWeight {A : Type*} [CommRing A] :
    ∀ {n : ℕ}, Fin (n + 1) → A → (Fin (n + 1) → A) → Fin (n + 2) → A
  | 0, _, t, w => Fin.cases ((1 - t) * w 0) (fun _ ↦ t * w 0)
  | _ + 1, j, t, w =>
    Fin.cases
      (Fin.cases ((1 - t) * w 0) (Fin.cases (t * w 0) (fun x ↦ w x.succ)))
      (fun j' ↦ Fin.cases (w 0) (prismSplitWeight j' t (fun x ↦ w x.succ))) j
private theorem sum_insertZeroWeight {A : Type*} [AddCommMonoid A] :
    ∀ {n : ℕ} (i : Fin (n + 1)) (w : Fin n → A),
      (∑ r : Fin (n + 1), insertZeroWeight i w r) = ∑ s : Fin n, w s
  | 0, i, w => by
    rw [Fin.eq_zero i, insertZeroWeight_zero, Fin.sum_univ_one, Fin.cases_zero, Fin.sum_univ_zero]
  | m + 1, i, w => by
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · rw [insertZeroWeight_zero, Fin.sum_univ_succ, Fin.cases_zero]
      simp only [Fin.cases_succ]; exact zero_add _
    · rw [insertZeroWeight_succ, Fin.sum_univ_succ, Fin.cases_zero]
      simp only [Fin.cases_succ]
      rw [sum_insertZeroWeight i' (fun x ↦ w x.succ), ← Fin.sum_univ_succ]
private theorem insertZeroWeight_comm {A : Type*} [Zero A] :
    ∀ {n : ℕ} (i j : Fin (n + 1)), i ≤ j → ∀ w : Fin n → A,
      insertZeroWeight j.succ (insertZeroWeight i w) =
        insertZeroWeight i.castSucc (insertZeroWeight j w)
  | 0, i, j, _, w => by
    rw [Fin.eq_zero i, Fin.eq_zero j]; ext r; fin_cases r <;> rfl
  | m + 1, i, j, hij, w => by
    revert hij
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases ?_ (fun _ _ ↦ rfl) j
      intro _; ext r; exact Fin.cases rfl (fun r' ↦ Fin.cases rfl (fun _ ↦ rfl) r') r
    · refine Fin.cases (fun hbad ↦ False.elim (Nat.not_succ_le_zero i'.1 hbad)) (fun j' hij ↦ ?_) j
      have hij' : i' ≤ j' := Fin.succ_le_succ_iff.mp hij
      have hcast : (i'.succ).castSucc = (i'.castSucc).succ := rfl
      rw [hcast, insertZeroWeight_succ, insertZeroWeight_succ, insertZeroWeight_succ,
        insertZeroWeight_succ]
      ext r
      refine Fin.cases rfl (fun r' ↦ ?_) r
      simp only [Fin.cases_succ]
      exact congrFun (insertZeroWeight_comm i' j' hij' (fun x ↦ w x.succ)) r'
private theorem sum_mergeAdjacentWeight {A : Type*} [AddCommMonoid A] :
    ∀ {n : ℕ} (j : Fin (n + 1)) (u : Fin (n + 2) → A),
      (∑ r : Fin (n + 1), mergeAdjacentWeight j u r) = ∑ q : Fin (n + 2), u q
  | 0, _, u => by rw [Fin.sum_univ_one, Fin.sum_univ_two]; rfl
  | m + 1, j, u => by
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · dsimp only [mergeAdjacentWeight, Fin.cases_zero]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := u), Fin.sum_univ_succ (f := fun x ↦ u x.succ)]
      simp only [Fin.cases_zero, Fin.cases_succ]; exact add_assoc (u 0) (u 1) _
    · dsimp only [mergeAdjacentWeight, Fin.cases_succ]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := u)]
      simp only [Fin.cases_zero, Fin.cases_succ]
      rw [sum_mergeAdjacentWeight j' (fun x ↦ u x.succ)]
private theorem mergeAdjacent_insertZero_castSucc {A : Type*} [AddCommMonoid A] :
    ∀ {n : ℕ} (j : Fin (n + 1)) (w : Fin (n + 1) → A),
      mergeAdjacentWeight j (insertZeroWeight j.castSucc w) = w
  | 0, j, w => by rw [Fin.eq_zero j]; ext r; rw [Fin.eq_zero r]; exact zero_add (w 0)
  | m + 1, j, w => by
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · ext r; exact Fin.cases (zero_add (w 0)) (fun _ ↦ rfl) r
    · ext r
      exact Fin.cases rfl
        (fun r' ↦ congrFun (mergeAdjacent_insertZero_castSucc j' (fun x ↦ w x.succ)) r') r
private theorem mergeAdjacent_insertZero_succ {A : Type*} [AddCommMonoid A] :
    ∀ {n : ℕ} (j : Fin (n + 1)) (w : Fin (n + 1) → A),
      mergeAdjacentWeight j (insertZeroWeight j.succ w) = w
  | 0, j, w => by rw [Fin.eq_zero j]; ext r; rw [Fin.eq_zero r]; exact add_zero (w 0)
  | m + 1, j, w => by
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · ext r; exact Fin.cases (add_zero (w 0)) (fun _ ↦ rfl) r
    · ext r
      exact Fin.cases rfl
        (fun r' ↦ congrFun (mergeAdjacent_insertZero_succ j' (fun x ↦ w x.succ)) r') r
private theorem sum_prismSplitWeight {A : Type*} [CommRing A] :
    ∀ {n : ℕ} (j : Fin (n + 1)) (t : A) (w : Fin (n + 1) → A),
      (∑ q : Fin (n + 2), prismSplitWeight j t w q) = ∑ r : Fin (n + 1), w r
  | 0, _, t, w => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_one, Fin.sum_univ_one]
    dsimp only [prismSplitWeight, Fin.cases_zero, Fin.cases_succ]; ring
  | m + 1, j, t, w => by
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · dsimp only [prismSplitWeight, Fin.cases_zero]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ (f := w)]
      simp only [Fin.cases_zero, Fin.cases_succ]; ring
    · dsimp only [prismSplitWeight, Fin.cases_succ]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := w)]
      simp only [Fin.cases_zero, Fin.cases_succ]
      rw [sum_prismSplitWeight j' t (fun x ↦ w x.succ)]
private theorem map_prismSplitWeight {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    ∀ {n : ℕ} (j : Fin (n + 1)) (t : A) (w : Fin (n + 1) → A) (q : Fin (n + 2)),
      f (prismSplitWeight j t w q) = prismSplitWeight j (f t) (fun r ↦ f (w r)) q
  | 0, _, t, w, q => by
    refine Fin.cases ?_ (fun _ ↦ ?_) q
    · dsimp only [prismSplitWeight, Fin.cases_zero]; rw [map_mul, map_sub, map_one]
    · dsimp only [prismSplitWeight, Fin.cases_succ]; rw [map_mul]
  | m + 1, j, t, w, q => by
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · refine Fin.cases ?_ (fun q' ↦ ?_) q
      · dsimp only [prismSplitWeight, Fin.cases_zero]; rw [map_mul, map_sub, map_one]
      · refine Fin.cases ?_ (fun _ ↦ rfl) q'
        dsimp only [prismSplitWeight, Fin.cases_zero, Fin.cases_succ]; rw [map_mul]
    · refine Fin.cases rfl (fun q' ↦ ?_) q
      dsimp only [prismSplitWeight, Fin.cases_succ]
      exact map_prismSplitWeight f j' t (fun x ↦ w x.succ) q'
private theorem prismSplitWeight_at_zero {A : Type*} [CommRing A] :
    ∀ {n : ℕ} (j : Fin (n + 1)) (w : Fin (n + 1) → A),
      prismSplitWeight j 0 w = insertZeroWeight j.succ w
  | 0, j, w => by
    rw [Fin.eq_zero j]; ext q
    refine Fin.cases (by change (1 - 0) * w 0 = w 0; ring) (fun q' ↦ ?_) q
    rw [Fin.eq_zero q']; change 0 * w 0 = 0; ring
  | m + 1, j, w => by
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · ext q
      refine Fin.cases (by change (1 - 0) * w 0 = w 0; ring) (fun q' ↦ ?_) q
      exact Fin.cases (by change 0 * w 0 = 0; ring) (fun _ ↦ rfl) q'
    · ext q
      exact Fin.cases rfl (fun q' ↦ congrFun (prismSplitWeight_at_zero j' (fun x ↦ w x.succ)) q') q
private theorem prismSplitWeight_at_one {A : Type*} [CommRing A] :
    ∀ {n : ℕ} (j : Fin (n + 1)) (w : Fin (n + 1) → A),
      prismSplitWeight j 1 w = insertZeroWeight j.castSucc w
  | 0, j, w => by
    rw [Fin.eq_zero j]; ext q
    refine Fin.cases (by change (1 - 1) * w 0 = 0; ring) (fun q' ↦ ?_) q
    rw [Fin.eq_zero q']; change 1 * w 0 = w 0; ring
  | m + 1, j, w => by
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · ext q
      refine Fin.cases (by change (1 - 1) * w 0 = 0; ring) (fun q' ↦ ?_) q
      exact Fin.cases (by change 1 * w 0 = w 0; ring) (fun _ ↦ rfl) q'
    · ext q
      exact Fin.cases rfl (fun q' ↦ congrFun (prismSplitWeight_at_one j' (fun x ↦ w x.succ)) q') q
/-- Simplicial face $R$-algebra homomorphism $\partial_i : \Delta^{k+1}(R) \to_{\mathrm{Alg}[R]}
\Delta^k(R)$ setting the $i$-th barycentric coordinate to $0$
(`\label{def:shk-bsh-prism-operators}`). -/
def faceAlgHom (R : Type u) [CommRing R] (k : ℕ) (i : Fin (k + 2)) :
    MvPolynomial (Fin (k + 1)) R →ₐ[R] MvPolynomial (Fin k) R :=
  liftBarycentric (insertZeroWeight i (barycentricCoord R k))
/-- Simplicial degeneracy $R$-algebra homomorphism $s_j : \Delta^k(R) \to_{\mathrm{Alg}[R]}
\Delta^{k+1}(R)$ merging adjacent coordinates $u_j + u_{j+1}$
(`\label{def:shk-bsh-prism-operators}`). -/
def degeneracyAlgHom (R : Type u) [CommRing R] (k : ℕ) (j : Fin (k + 1)) :
    MvPolynomial (Fin k) R →ₐ[R] MvPolynomial (Fin (k + 1)) R :=
  liftBarycentric (mergeAdjacentWeight j (barycentricCoord R (k + 1)))
/-- Vertex evaluation $R$-algebra homomorphism $\mathrm{ev}_v : \Delta^k(R) \to_{\mathrm{Alg}[R]} R$
at the $v$-th vertex of $\Delta^k$ (`\label{def:shk-bsh-prism-operators}`). -/
def vertexEvalAlgHom (R : Type u) [CommRing R] (k : ℕ) (v : Fin (k + 1)) :
    MvPolynomial (Fin k) R →ₐ[R] R :=
  liftBarycentric (fun i : Fin (k + 1) ↦ if i = v then 1 else 0)
/-- Constant polynomial inclusion $A \to_{\mathrm{Alg}[R]} A[T]$
(`\label{def:shk-bsh-prism-operators}`). -/
def polyConstAlgHom (R : Type u) (A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    A →ₐ[R] Polynomial A where
  toRingHom := Polynomial.C
  commutes' _ := rfl
/-- Evaluation at $T = 0$ as an $R$-algebra homomorphism $A[T] \to_{\mathrm{Alg}[R]} A$
(`\label{def:shk-bsh-prism-operators}`). -/
def polyEvalZeroAlgHom (R : Type u) (A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    Polynomial A →ₐ[R] A where
  toRingHom := Polynomial.evalRingHom 0
  commutes' r := by
    change (Polynomial.C (algebraMap R A r)).eval 0 = algebraMap R A r
    exact Polynomial.eval_C
/-- Evaluation at $T = 1$ as an $R$-algebra homomorphism $A[T] \to_{\mathrm{Alg}[R]} A$
(`\label{def:shk-bsh-prism-operators}`). -/
def polyEvalOneAlgHom (R : Type u) (A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    Polynomial A →ₐ[R] A where
  toRingHom := Polynomial.evalRingHom 1
  commutes' r := by
    change (Polynomial.C (algebraMap R A r)).eval 1 = algebraMap R A r
    exact Polynomial.eval_C
/-- Affine simplicial prism homotopy operator $h_j : \Delta^{k+1}(R) \to_{\mathrm{Alg}[R]}
\Delta^k(R)[T]$ splitting $t_j$ into $((1 - T) t_j, T t_j)$
(`\label{def:shk-bsh-prism-operators}`). -/
def prismHomotopy (R : Type u) [CommRing R] (k : ℕ) (j : Fin (k + 1)) :
    MvPolynomial (Fin (k + 1)) R →ₐ[R] Polynomial (MvPolynomial (Fin k) R) :=
  liftBarycentric
    (prismSplitWeight j Polynomial.X (fun i ↦ Polynomial.C (barycentricCoord R k i)))
/-- Action of `faceAlgHom`, `degeneracyAlgHom`, and `prismHomotopy` on barycentric coordinates
(`\label{thm:shk-bsh-prism-identities}`). -/
theorem apply_barycentricCoord_simplicial (R : Type u) [CommRing R] (k : ℕ) :
    (∀ (i : Fin (k + 2)) (q : Fin (k + 2)),
      faceAlgHom R k i (barycentricCoord R (k + 1) q) =
        insertZeroWeight i (barycentricCoord R k) q) ∧
    (∀ (j : Fin (k + 1)) (r : Fin (k + 1)),
      degeneracyAlgHom R k j (barycentricCoord R k r) =
        mergeAdjacentWeight j (barycentricCoord R (k + 1)) r) ∧
    (∀ (j : Fin (k + 1)) (q : Fin (k + 2)),
      prismHomotopy R k j (barycentricCoord R (k + 1) q) =
        prismSplitWeight j Polynomial.X (fun i ↦ Polynomial.C (barycentricCoord R k i)) q) := by
  have hsum_k := sum_barycentricCoord R k
  have hsum_k1 := sum_barycentricCoord R (k + 1)
  refine ⟨fun i q ↦ ?_, fun j r ↦ ?_, fun j q ↦ ?_⟩
  · apply liftBarycentric_barycentricCoord; rw [sum_insertZeroWeight, hsum_k]
  · apply liftBarycentric_barycentricCoord; rw [sum_mergeAdjacentWeight, hsum_k1]
  · apply liftBarycentric_barycentricCoord; rw [sum_prismSplitWeight, ← map_sum, hsum_k, map_one]
/-- **Simplicial Face Commutation Law**: for $0 \le i \le j \le k + 1$,
$\partial_i \circ \partial_{j + 1} = \partial_j \circ \partial_i$ on $\Delta^{k + 2}(R)$
(`\label{thm:shk-bsh-prism-identities}`). -/
theorem faceAlgHom_comp_faceAlgHom (R : Type u) [CommRing R] (k : ℕ) (i j : Fin (k + 2))
    (hij : i ≤ j) :
    (faceAlgHom R k i).comp (faceAlgHom R (k + 1) j.succ) =
      (faceAlgHom R k j).comp (faceAlgHom R (k + 1) i.castSucc) := by
  have hmap_ins : ∀ {n : ℕ} (φ : MvPolynomial (Fin (k + 1)) R →ₐ[R] MvPolynomial (Fin k) R)
      (p : Fin (n + 1)) (w : Fin n → MvPolynomial (Fin (k + 1)) R) (q : Fin (n + 1)),
      φ (insertZeroWeight p w q) = insertZeroWeight p (fun s ↦ φ (w s)) q := by
    intro n φ p w q
    induction n with
    | zero => rw [Fin.eq_zero p, Fin.eq_zero q]; exact map_zero φ
    | succ _ ih =>
      refine Fin.cases (Fin.cases (map_zero φ) (fun _ ↦ rfl) q) (fun p' ↦ ?_) p
      exact Fin.cases rfl (fun q' ↦ ih p' (fun x ↦ w x.succ) q') q
  apply algHom_ext_of_barycentricCoord
  intro q
  simp only [AlgHom.comp_apply, (apply_barycentricCoord_simplicial R (k + 1)).1,
    hmap_ins, (apply_barycentricCoord_simplicial R k).1]
  exact congrFun (insertZeroWeight_comm i j hij (barycentricCoord R k)) q
/-- **Simplicial Degeneracy Section Laws**: $\partial_j \circ s_j = \mathrm{id}$ and
$\partial_{j+1} \circ s_j = \mathrm{id}$ on $\Delta^k(R)$
(`\label{thm:shk-bsh-prism-identities}`). -/
theorem faceAlgHom_comp_degeneracyAlgHom (R : Type u) [CommRing R] (k : ℕ) (j : Fin (k + 1)) :
    (faceAlgHom R k j.castSucc).comp (degeneracyAlgHom R k j) = AlgHom.id R _ ∧
      (faceAlgHom R k j.succ).comp (degeneracyAlgHom R k j) = AlgHom.id R _ := by
  have hmap_merge : ∀ {n : ℕ} (φ : MvPolynomial (Fin (k + 1)) R →ₐ[R] MvPolynomial (Fin k) R)
      (p : Fin (n + 1)) (u : Fin (n + 2) → MvPolynomial (Fin (k + 1)) R) (r : Fin (n + 1)),
      φ (mergeAdjacentWeight p u r) = mergeAdjacentWeight p (fun q ↦ φ (u q)) r := by
    intro n φ p u r
    induction n with
    | zero => rw [Fin.eq_zero r]; exact map_add φ (u 0) (u 1)
    | succ _ ih =>
      refine Fin.cases (Fin.cases (map_add φ (u 0) (u 1)) (fun _ ↦ rfl) r) (fun p' ↦ ?_) p
      exact Fin.cases rfl (fun r' ↦ ih p' (fun x ↦ u x.succ) r') r
  refine ⟨algHom_ext_of_barycentricCoord fun r ↦ ?_, algHom_ext_of_barycentricCoord fun r ↦ ?_⟩
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, (apply_barycentricCoord_simplicial R k).2.1,
      hmap_merge, (apply_barycentricCoord_simplicial R k).1]
    exact congrFun (mergeAdjacent_insertZero_castSucc j (barycentricCoord R k)) r
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, (apply_barycentricCoord_simplicial R k).2.1,
      hmap_merge, (apply_barycentricCoord_simplicial R k).1]
    exact congrFun (mergeAdjacent_insertZero_succ j (barycentricCoord R k)) r
/-- **Affine Prism Homotopy Endpoint Theorem**: on $\Delta^{k+1}(R)$, evaluating $h_j$ at $T = 0$
yields $\partial_{j+1}$, evaluating $h_j$ at $T = 1$ yields $\partial_j$, and both evaluations
retract `polyConstAlgHom` (`\label{thm:shk-bsh-prism-identities}`). -/
theorem polyEval_comp_prismHomotopy (R : Type u) [CommRing R] (k : ℕ) (j : Fin (k + 1)) :
    (polyEvalZeroAlgHom R (MvPolynomial (Fin k) R)).comp (prismHomotopy R k j) =
        faceAlgHom R k j.succ ∧
      (polyEvalOneAlgHom R (MvPolynomial (Fin k) R)).comp (prismHomotopy R k j) =
        faceAlgHom R k j.castSucc ∧
      (∀ (A : Type u) [CommRing A] [Algebra R A],
        (polyEvalZeroAlgHom R A).comp (polyConstAlgHom R A) = AlgHom.id R A ∧
          (polyEvalOneAlgHom R A).comp (polyConstAlgHom R A) = AlgHom.id R A) := by
  refine ⟨algHom_ext_of_barycentricCoord fun q ↦ ?_, algHom_ext_of_barycentricCoord fun q ↦ ?_,
    fun A _ _ ↦ ⟨AlgHom.ext fun _ ↦ Polynomial.eval_C, AlgHom.ext fun _ ↦ Polynomial.eval_C⟩⟩
  · rw [AlgHom.comp_apply, (apply_barycentricCoord_simplicial R k).2.2,
      (apply_barycentricCoord_simplicial R k).1]
    have hmap := map_prismSplitWeight
      (polyEvalZeroAlgHom R (MvPolynomial (Fin k) R)).toRingHom j Polynomial.X
      (fun i ↦ Polynomial.C (barycentricCoord R k i)) q
    have hx : (polyEvalZeroAlgHom R (MvPolynomial (Fin k) R)) Polynomial.X = 0 := Polynomial.eval_X
    have hc : (fun r ↦ (polyEvalZeroAlgHom R (MvPolynomial (Fin k) R))
        (Polynomial.C (barycentricCoord R k r))) = barycentricCoord R k :=
      funext fun _ ↦ Polynomial.eval_C
    change (polyEvalZeroAlgHom R (MvPolynomial (Fin k) R)).toRingHom _ = _
    rw [hmap]
    change prismSplitWeight j ((polyEvalZeroAlgHom R (MvPolynomial (Fin k) R)) Polynomial.X)
      (fun r ↦ (polyEvalZeroAlgHom R (MvPolynomial (Fin k) R))
        (Polynomial.C (barycentricCoord R k r))) q = _
    rw [hx, hc, prismSplitWeight_at_zero]
  · rw [AlgHom.comp_apply, (apply_barycentricCoord_simplicial R k).2.2,
      (apply_barycentricCoord_simplicial R k).1]
    have hmap := map_prismSplitWeight
      (polyEvalOneAlgHom R (MvPolynomial (Fin k) R)).toRingHom j Polynomial.X
      (fun i ↦ Polynomial.C (barycentricCoord R k i)) q
    have hx : (polyEvalOneAlgHom R (MvPolynomial (Fin k) R)) Polynomial.X = 1 := Polynomial.eval_X
    have hc : (fun r ↦ (polyEvalOneAlgHom R (MvPolynomial (Fin k) R))
        (Polynomial.C (barycentricCoord R k r))) = barycentricCoord R k :=
      funext fun _ ↦ Polynomial.eval_C
    change (polyEvalOneAlgHom R (MvPolynomial (Fin k) R)).toRingHom _ = _
    rw [hmap]
    change prismSplitWeight j ((polyEvalOneAlgHom R (MvPolynomial (Fin k) R)) Polynomial.X)
      (fun r ↦ (polyEvalOneAlgHom R (MvPolynomial (Fin k) R))
        (Polynomial.C (barycentricCoord R k r))) q = _
    rw [hx, hc, prismSplitWeight_at_one]
/-- Canonical $R$-algebra isomorphism step $\Delta^{k+1}(R) \to_{\mathrm{Alg}[R]} \Delta^k(R)[T]$
peeling off $X_0$ as $T$ (`\label{def:shk-bsh-prism-operators}`). -/
def succSimplexToPoly (R : Type u) [CommRing R] (k : ℕ) :
    MvPolynomial (Fin (k + 1)) R →ₐ[R] Polynomial (MvPolynomial (Fin k) R) :=
  MvPolynomial.aeval (Fin.cases Polynomial.X (fun m ↦ Polynomial.C (MvPolynomial.X m)))
/-- Inverse $R$-algebra homomorphism $\Delta^k(R)[T] \to_{\mathrm{Alg}[R]} \Delta^{k+1}(R)$ sending
$T \mapsto X_0$ and $X_m \mapsto X_{m+1}$ (`\label{def:shk-bsh-prism-operators}`). -/
def polyToSuccSimplex (R : Type u) [CommRing R] (k : ℕ) :
    Polynomial (MvPolynomial (Fin k) R) →ₐ[R] MvPolynomial (Fin (k + 1)) R where
  toRingHom :=
    Polynomial.eval₂RingHom (MvPolynomial.rename Fin.succ).toRingHom (MvPolynomial.X 0)
  commutes' r := by
    change Polynomial.eval₂ (MvPolynomial.rename Fin.succ).toRingHom (MvPolynomial.X 0)
      (Polynomial.C (MvPolynomial.C r)) = MvPolynomial.C r
    rw [Polynomial.eval₂_C]
    exact MvPolynomial.rename_C Fin.succ r
/-- `succSimplexToPoly` and `polyToSuccSimplex` are mutually inverse $R$-algebra isomorphisms, and
$\Delta^0(R) \cong_{\mathrm{Alg}[R]} R$ via `vertexEvalAlgHom R 0 0`
(`\label{thm:shk-bsh-prism-identities}`). -/
theorem succSimplex_poly_comp_id (R : Type u) [CommRing R] (k : ℕ) :
    (polyToSuccSimplex R k).comp (succSimplexToPoly R k) = AlgHom.id R _ ∧
      (succSimplexToPoly R k).comp (polyToSuccSimplex R k) = AlgHom.id R _ ∧
      (vertexEvalAlgHom R 0 0).comp (Algebra.ofId R (MvPolynomial (Fin 0) R)) = AlgHom.id R R ∧
      (Algebra.ofId R (MvPolynomial (Fin 0) R)).comp (vertexEvalAlgHom R 0 0) =
        AlgHom.id R (MvPolynomial (Fin 0) R) := by
  refine ⟨MvPolynomial.algHom_ext fun i ↦ ?_, ?_,
    AlgHom.ext fun r ↦ (vertexEvalAlgHom R 0 0).commutes r,
    MvPolynomial.algHom_ext fun m ↦ Fin.elim0 m⟩
  · refine Fin.cases ?_ (fun m ↦ ?_) i
    · change Polynomial.eval₂ (MvPolynomial.rename Fin.succ).toRingHom (MvPolynomial.X 0)
        (succSimplexToPoly R k (MvPolynomial.X 0)) = MvPolynomial.X 0
      dsimp only [succSimplexToPoly]
      rw [MvPolynomial.aeval_X, Fin.cases_zero, Polynomial.eval₂_X]
    · change Polynomial.eval₂ (MvPolynomial.rename Fin.succ).toRingHom (MvPolynomial.X 0)
        (succSimplexToPoly R k (MvPolynomial.X m.succ)) = MvPolynomial.X m.succ
      dsimp only [succSimplexToPoly]
      rw [MvPolynomial.aeval_X, Fin.cases_succ, Polynomial.eval₂_C]
      exact MvPolynomial.rename_X Fin.succ m
  · apply AlgHom.toRingHom_injective
    apply Polynomial.ringHom_ext'
    · apply MvPolynomial.ringHom_ext'
      · refine RingHom.ext fun r ↦ ?_
        change succSimplexToPoly R k (polyToSuccSimplex R k (Polynomial.C (MvPolynomial.C r))) =
          Polynomial.C (MvPolynomial.C r)
        have hc : polyToSuccSimplex R k (Polynomial.C (MvPolynomial.C r)) = MvPolynomial.C r :=
          (polyToSuccSimplex R k).commutes r
        rw [hc]
        exact (succSimplexToPoly R k).commutes r
      · intro m
        change succSimplexToPoly R k (polyToSuccSimplex R k (Polynomial.C (MvPolynomial.X m))) =
          Polynomial.C (MvPolynomial.X m)
        have hx : polyToSuccSimplex R k (Polynomial.C (MvPolynomial.X m)) =
            MvPolynomial.X m.succ := by
          change Polynomial.eval₂ (MvPolynomial.rename Fin.succ).toRingHom (MvPolynomial.X 0)
            (Polynomial.C (MvPolynomial.X m)) = MvPolynomial.X m.succ
          rw [Polynomial.eval₂_C]
          exact MvPolynomial.rename_X Fin.succ m
        rw [hx]
        dsimp only [succSimplexToPoly]
        rw [MvPolynomial.aeval_X, Fin.cases_succ]
    · change succSimplexToPoly R k (polyToSuccSimplex R k Polynomial.X) = Polynomial.X
      have hx0 : polyToSuccSimplex R k Polynomial.X = MvPolynomial.X 0 := Polynomial.eval₂_X _ _
      rw [hx0]
      dsimp only [succSimplexToPoly]
      rw [MvPolynomial.aeval_X, Fin.cases_zero]

/-! ### 3. Moore Complex and Simplicial Homotopy Invariance of Affine-Invariant Functors -/
/-- Face and degeneracy operators on a graded family of abelian groups
$X : \mathbb{N} \to \mathrm{Type}^*$ (`\label{def:shk-bsh-moore-homotopy}`). -/
structure SimplicialFaceComplex (X : ℕ → Type*) [∀ k, AddCommGroup (X k)] where
  /-- Simplicial face homomorphisms $\partial_i : X_{k+1} \to+ X_k$ for $0 \le i \le k + 1$. -/
  face : ∀ k : ℕ, Fin (k + 2) → (X (k + 1) →+ X k)
  /-- Simplicial degeneracy homomorphisms $s_j : X_k \to+ X_{k+1}$ for $0 \le j \le k$. -/
  degen : ∀ k : ℕ, Fin (k + 1) → (X k →+ X (k + 1))
/-- Simplicial face commutation and degeneracy section laws for a `SimplicialFaceComplex`
(`\label{def:shk-bsh-moore-homotopy}`). -/
def IsSimplicialAbelian {X : ℕ → Type*} [∀ k, AddCommGroup (X k)]
    (S : SimplicialFaceComplex X) : Prop :=
  (∀ (k : ℕ) (i j : Fin (k + 2)), i ≤ j →
    (S.face k i).comp (S.face (k + 1) j.succ) =
      (S.face k j).comp (S.face (k + 1) i.castSucc)) ∧
  (∀ (k : ℕ) (j : Fin (k + 1)),
    (S.face k j.castSucc).comp (S.degen k j) = AddMonoidHom.id (X k) ∧
      (S.face k j.succ).comp (S.degen k j) = AddMonoidHom.id (X k))
/-- Equivalence characterization of `IsSimplicialAbelian`
(`\label{def:shk-bsh-moore-homotopy}`). -/
theorem isSimplicialAbelian_iff {X : ℕ → Type*} [∀ k, AddCommGroup (X k)]
    (S : SimplicialFaceComplex X) :
    IsSimplicialAbelian S ↔
      (∀ (k : ℕ) (i j : Fin (k + 2)), i ≤ j →
        (S.face k i).comp (S.face (k + 1) j.succ) =
          (S.face k j).comp (S.face (k + 1) i.castSucc)) ∧
      (∀ (k : ℕ) (j : Fin (k + 1)),
        (S.face k j.castSucc).comp (S.degen k j) = AddMonoidHom.id (X k) ∧
          (S.face k j.succ).comp (S.degen k j) = AddMonoidHom.id (X k)) := by
  rfl
/-- Alternating face differential
$d_{k+1} = \sum_{i = 0}^{k+1} (-1)^i \partial_i : X_{k+1} \to+ X_k$
(`\label{def:shk-bsh-moore-homotopy}`). -/
def mooreDiffPos {X : ℕ → Type*} [∀ k, AddCommGroup (X k)]
    (S : SimplicialFaceComplex X) (k : ℕ) : X (k + 1) →+ X k where
  toFun x := ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • S.face k i x
  map_zero' := by simp only [map_zero, smul_zero, Finset.sum_const_zero]
  map_add' x y := by simp only [map_add, smul_add, Finset.sum_add_distrib]
/-- Pointwise formula for `mooreDiffPos` (`\label{def:shk-bsh-moore-homotopy}`). -/
@[simp]
theorem mooreDiffPos_apply {X : ℕ → Type*} [∀ k, AddCommGroup (X k)]
    (S : SimplicialFaceComplex X) (k : ℕ) (x : X (k + 1)) :
    mooreDiffPos S k x = ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • S.face k i x := by
  rfl
/-- **Chain Complex Law ($d_k \circ d_{k+1} = 0$)**: for every simplicial abelian system $S$,
composing two consecutive alternating face differentials vanishes identically
(`\label{thm:shk-bsh-a1-invariance}`). -/
theorem mooreDiffPos_comp_eq_zero {X : ℕ → Type*} [∀ k, AddCommGroup (X k)]
    {S : SimplicialFaceComplex X} (hS : IsSimplicialAbelian S) (k : ℕ) :
    (mooreDiffPos S k).comp (mooreDiffPos S (k + 1)) = 0 := by
  obtain ⟨hS_face, _⟩ := (isSimplicialAbelian_iff S).mp hS
  ext x
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, mooreDiffPos_apply,
    map_sum, map_zsmul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, ← Finset.sum_product', Finset.univ_product_univ]
  set term : Fin (k + 2) × Fin (k + 3) → X k :=
    fun u ↦ ((-1 : ℤ) ^ (u.2 : ℕ) * (-1 : ℤ) ^ (u.1 : ℕ)) • S.face k u.1 (S.face (k + 1) u.2 x)
  change (∑ u ∈ (Finset.univ : Finset (Fin (k + 2) × Fin (k + 3))), term u) = 0
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin (k + 2) × Fin (k + 3))) (fun u ↦ (u.1 : ℕ) < (u.2 : ℕ)) term]
  set Slt := (Finset.univ : Finset (Fin (k + 2) × Fin (k + 3))).filter
    (fun u ↦ (u.1 : ℕ) < (u.2 : ℕ))
  set Sge := (Finset.univ : Finset (Fin (k + 2) × Fin (k + 3))).filter
    (fun u ↦ ¬ (u.1 : ℕ) < (u.2 : ℕ))
  let swapLt : ∀ u ∈ Slt, Fin (k + 2) × Fin (k + 3) := fun u hu ↦
    have hlt : (u.1 : ℕ) < (u.2 : ℕ) := (Finset.mem_filter.mp hu).2
    (⟨(u.2 : ℕ) - 1, by omega⟩, ⟨(u.1 : ℕ), by omega⟩)
  have hbij : (∑ v ∈ Sge, term v) = ∑ u ∈ Slt, -term u := by
    symm
    refine Finset.sum_bij swapLt ?_ ?_ ?_ ?_
    · intro u hu
      have hlt : (u.1 : ℕ) < (u.2 : ℕ) := (Finset.mem_filter.mp hu).2
      simp only [Sge, Finset.mem_filter, Finset.mem_univ, true_and, swapLt]
      omega
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 : (u₁.1 : ℕ) < (u₁.2 : ℕ) := (Finset.mem_filter.mp hu₁).2
      have h2 : (u₂.1 : ℕ) < (u₂.2 : ℕ) := (Finset.mem_filter.mp hu₂).2
      simp only [swapLt, Prod.mk.injEq, Fin.mk.injEq] at heq
      have hf1 : (u₁.1 : ℕ) = (u₂.1 : ℕ) := heq.2
      have hf2 : (u₁.2 : ℕ) = (u₂.2 : ℕ) := by omega
      exact Prod.ext (Fin.ext hf1) (Fin.ext hf2)
    · intro v hv
      have hge : ¬ (v.1 : ℕ) < (v.2 : ℕ) := (Finset.mem_filter.mp hv).2
      let u : Fin (k + 2) × Fin (k + 3) := (⟨(v.2 : ℕ), by omega⟩, ⟨(v.1 : ℕ) + 1, by omega⟩)
      have hu_lt : (u.1 : ℕ) < (u.2 : ℕ) := by change (v.2 : ℕ) < (v.1 : ℕ) + 1; omega
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_lt⟩, ?_⟩
      simp only [swapLt, u]; ext <;> simp
    · intro u hu
      have hlt : (u.1 : ℕ) < (u.2 : ℕ) := (Finset.mem_filter.mp hu).2
      let j : Fin (k + 2) := ⟨(u.2 : ℕ) - 1, by omega⟩
      have hij : u.1 ≤ j := by change (u.1 : ℕ) ≤ (u.2 : ℕ) - 1; omega
      have hu2 : u.2 = j.succ := by ext; change (u.2 : ℕ) = (u.2 : ℕ) - 1 + 1; omega
      have hface : S.face k u.1 (S.face (k + 1) j.succ x) =
          S.face k j (S.face (k + 1) u.1.castSucc x) :=
        DFunLike.congr_fun (hS_face k u.1 j hij) x
      have hsign : (-1 : ℤ) ^ (j.succ : ℕ) * (-1 : ℤ) ^ (u.1 : ℕ) =
          -((-1 : ℤ) ^ (u.1.castSucc : ℕ) * (-1 : ℤ) ^ (j : ℕ)) := by
        change (-1 : ℤ) ^ ((j : ℕ) + 1) * (-1 : ℤ) ^ (u.1 : ℕ) =
          -((-1 : ℤ) ^ (u.1 : ℕ) * (-1 : ℤ) ^ (j : ℕ))
        rw [pow_succ]; ring
      dsimp only [term, swapLt]
      change -(((-1 : ℤ) ^ (u.2 : ℕ) * (-1 : ℤ) ^ (u.1 : ℕ)) •
          S.face k u.1 (S.face (k + 1) u.2 x)) =
        ((-1 : ℤ) ^ (u.1.castSucc : ℕ) * (-1 : ℤ) ^ (j : ℕ)) •
          S.face k j (S.face (k + 1) u.1.castSucc x)
      rw [hu2, hface, hsign, neg_smul, neg_neg]
  rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]
/-- Degree-$n$ Moore cycle subgroup $Z_n(S) \le X_n$: $X_0$ for $n = 0$ and $\ker(d_n)$ for
$n \ge 1$ (`\label{def:shk-bsh-moore-homotopy}`). -/
def cycleSubgroup {X : ℕ → Type*} [∀ k, AddCommGroup (X k)]
    (S : SimplicialFaceComplex X) : ∀ n : ℕ, AddSubgroup (X n)
  | 0 => ⊤
  | m + 1 => (mooreDiffPos S m).ker
/-- Degree-$n$ Moore boundary subgroup $B_n(S) \le Z_n(S)$ pulled back from $\mathrm{im}(d_{n+1})$
(`\label{def:shk-bsh-moore-homotopy}`). -/
def boundarySubgroup {X : ℕ → Type*} [∀ k, AddCommGroup (X k)]
    (S : SimplicialFaceComplex X) (n : ℕ) : AddSubgroup (cycleSubgroup S n) :=
  (mooreDiffPos S n).range.comap (cycleSubgroup S n).subtype
/-- Every boundary in $\mathrm{im}(d_{n+1})$ lies inside `cycleSubgroup S n`
(`\label{thm:shk-bsh-a1-invariance}`). -/
theorem range_mooreDiffPos_le_cycleSubgroup {X : ℕ → Type*} [∀ k, AddCommGroup (X k)]
    {S : SimplicialFaceComplex X} (hS : IsSimplicialAbelian S) (n : ℕ) :
    (mooreDiffPos S n).range ≤ cycleSubgroup S n := by
  cases n with
  | zero => exact le_top
  | succ m =>
    rintro _ ⟨y, rfl⟩
    change (mooreDiffPos S m).comp (mooreDiffPos S (m + 1)) y = 0
    rw [mooreDiffPos_comp_eq_zero hS m]; rfl
/-- Simplicial homotopy / Moore homology group $\pi_n(S) = Z_n(S) / B_n(S)$
(`\label{def:shk-bsh-moore-homotopy}`). -/
abbrev SimplicialHomotopyGroup {X : ℕ → Type*} [∀ k, AddCommGroup (X k)]
    (S : SimplicialFaceComplex X) (n : ℕ) : Type _ :=
  ↥(cycleSubgroup S n) ⧸ boundarySubgroup S n
/-- Action of morphisms of commutative $R$-algebras on a family of abelian groups $F(A)$
(`\label{def:shk-bsh-moore-homotopy}`). -/
structure AlgAbMap (R : Type u) [CommRing R]
    (F : ∀ (A : Type u) [CommRing A] [Algebra R A], Type v)
    [∀ (A : Type u) [CommRing A] [Algebra R A], AddCommGroup (F A)] where
  /-- Induced additive group homomorphism $F(\varphi) : F(A) \to+ F(B)$ for
  $\varphi : A \to_{\mathrm{Alg}[R]} B$. -/
  map : ∀ {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B],
    (A →ₐ[R] B) → (F A →+ F B)
/-- Covariant functoriality axioms (`id` and `comp`) for `AlgAbMap`
(`\label{def:shk-bsh-moore-homotopy}`). -/
def IsCovariantAlgFunctor {R : Type u} [CommRing R]
    {F : ∀ (A : Type u) [CommRing A] [Algebra R A], Type v}
    [∀ (A : Type u) [CommRing A] [Algebra R A], AddCommGroup (F A)]
    (Φ : AlgAbMap R F) : Prop :=
  (∀ (A : Type u) [CommRing A] [Algebra R A],
    Φ.map (AlgHom.id R A) = AddMonoidHom.id (F A)) ∧
  (∀ {A B C : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
      [CommRing C] [Algebra R C] (ψ : B →ₐ[R] C) (φ : A →ₐ[R] B),
    Φ.map (ψ.comp φ) = (Φ.map ψ).comp (Φ.map φ))
/-- Equivalence characterization of `IsCovariantAlgFunctor`
(`\label{def:shk-bsh-moore-homotopy}`). -/
theorem isCovariantAlgFunctor_iff {R : Type u} [CommRing R]
    {F : ∀ (A : Type u) [CommRing A] [Algebra R A], Type v}
    [∀ (A : Type u) [CommRing A] [Algebra R A], AddCommGroup (F A)]
    (Φ : AlgAbMap R F) :
    IsCovariantAlgFunctor Φ ↔
      (∀ (A : Type u) [CommRing A] [Algebra R A],
        Φ.map (AlgHom.id R A) = AddMonoidHom.id (F A)) ∧
      (∀ {A B C : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
          [CommRing C] [Algebra R C] (ψ : B →ₐ[R] C) (φ : A →ₐ[R] B),
        Φ.map (ψ.comp φ) = (Φ.map ψ).comp (Φ.map φ)) := by
  rfl
/-- $\mathbb{A}^1$-homotopy invariance of $F$: for every commutative $R$-algebra $A$, the constant
inclusion $A \to A[T]$ induces a bijection $F(A) \xrightarrow{\sim} F(A[T])$
(`\label{def:shk-bsh-moore-homotopy}`). -/
def IsAffineInvariant {R : Type u} [CommRing R]
    {F : ∀ (A : Type u) [CommRing A] [Algebra R A], Type v}
    [∀ (A : Type u) [CommRing A] [Algebra R A], AddCommGroup (F A)]
    (Φ : AlgAbMap R F) : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra R A],
    Function.Bijective (Φ.map (polyConstAlgHom R A))
/-- Equivalence characterization of `IsAffineInvariant`
(`\label{def:shk-bsh-moore-homotopy}`). -/
theorem isAffineInvariant_iff {R : Type u} [CommRing R]
    {F : ∀ (A : Type u) [CommRing A] [Algebra R A], Type v}
    [∀ (A : Type u) [CommRing A] [Algebra R A], AddCommGroup (F A)]
    (Φ : AlgAbMap R F) :
    IsAffineInvariant Φ ↔
      ∀ (A : Type u) [CommRing A] [Algebra R A],
        Function.Bijective (Φ.map (polyConstAlgHom R A)) := by
  rfl
/-- Simplicial abelian system $k \mapsto F(\Delta^k(R))$ induced by evaluating `Φ` on the algebraic
simplex coordinate rings (`\label{def:shk-bsh-moore-homotopy}`). -/
def inducedSimplicialComplex {R : Type u} [CommRing R]
    {F : ∀ (A : Type u) [CommRing A] [Algebra R A], Type v}
    [∀ (A : Type u) [CommRing A] [Algebra R A], AddCommGroup (F A)]
    (Φ : AlgAbMap R F) :
    SimplicialFaceComplex (fun k ↦ F (MvPolynomial (Fin k) R)) where
  face k i := Φ.map (faceAlgHom R k i)
  degen k j := Φ.map (degeneracyAlgHom R k j)
/-- `inducedSimplicialComplex Φ` satisfies `IsSimplicialAbelian` for every covariant functor `Φ`
(`\label{thm:shk-bsh-a1-invariance}`). -/
theorem isSimplicialAbelian_induced {R : Type u} [CommRing R]
    {F : ∀ (A : Type u) [CommRing A] [Algebra R A], Type v}
    [∀ (A : Type u) [CommRing A] [Algebra R A], AddCommGroup (F A)]
    {Φ : AlgAbMap R F} (hCov : IsCovariantAlgFunctor Φ) :
    IsSimplicialAbelian (inducedSimplicialComplex Φ) := by
  obtain ⟨hId, hComp⟩ := (isCovariantAlgFunctor_iff Φ).mp hCov
  refine (isSimplicialAbelian_iff _).mpr ⟨fun k i j hij ↦ ?_, fun k j ↦ ⟨?_, ?_⟩⟩
  · dsimp only [inducedSimplicialComplex]
    rw [← hComp, ← hComp, faceAlgHom_comp_faceAlgHom R k i j hij]
  · dsimp only [inducedSimplicialComplex]
    rw [← hComp, (faceAlgHom_comp_degeneracyAlgHom R k j).1, hId]
  · dsimp only [inducedSimplicialComplex]
    rw [← hComp, (faceAlgHom_comp_degeneracyAlgHom R k j).2, hId]
/-- **Prism Face Collapse on $\mathbb{A}^1$-Invariant Functors**: under `IsCovariantAlgFunctor Φ`
and `IsAffineInvariant Φ`, evaluation at $T = 0$ and $T = 1$ agree on $F(A[T])$, all simplicial face
maps $F(\partial_i)$ coincide with $F(\partial_0)$, and $F(R) \to F(\Delta^k(R))$ is bijective for
every $k \in \mathbb{N}$ (`\label{thm:shk-bsh-a1-invariance}`). -/
theorem affineInvariant_prism_face_collapse {R : Type u} [CommRing R]
    {F : ∀ (A : Type u) [CommRing A] [Algebra R A], Type v}
    [∀ (A : Type u) [CommRing A] [Algebra R A], AddCommGroup (F A)]
    {Φ : AlgAbMap R F} (hCov : IsCovariantAlgFunctor Φ) (hAff : IsAffineInvariant Φ) :
    (∀ (A : Type u) [CommRing A] [Algebra R A],
      Φ.map (polyEvalZeroAlgHom R A) = Φ.map (polyEvalOneAlgHom R A)) ∧
    (∀ (k : ℕ) (i : Fin (k + 2)),
      Φ.map (faceAlgHom R k i) = Φ.map (faceAlgHom R k 0)) ∧
    (∀ k : ℕ, Function.Bijective (Φ.map (Algebra.ofId R (MvPolynomial (Fin k) R)))) := by
  obtain ⟨hId, hComp⟩ := (isCovariantAlgFunctor_iff Φ).mp hCov
  have hAff' := (isAffineInvariant_iff Φ).mp hAff
  have heval : ∀ (A : Type u) [CommRing A] [Algebra R A],
      Φ.map (polyEvalZeroAlgHom R A) = Φ.map (polyEvalOneAlgHom R A) := by
    intro A _ _
    obtain ⟨_, hsurj⟩ := hAff' A
    have h0 : (polyEvalZeroAlgHom R A).comp (polyConstAlgHom R A) = AlgHom.id R A :=
      AlgHom.ext fun _ ↦ Polynomial.eval_C
    have h1 : (polyEvalOneAlgHom R A).comp (polyConstAlgHom R A) = AlgHom.id R A :=
      AlgHom.ext fun _ ↦ Polynomial.eval_C
    have hc0 : (Φ.map (polyEvalZeroAlgHom R A)).comp (Φ.map (polyConstAlgHom R A)) =
        AddMonoidHom.id (F A) := by rw [← hComp, h0, hId]
    have hc1 : (Φ.map (polyEvalOneAlgHom R A)).comp (Φ.map (polyConstAlgHom R A)) =
        AddMonoidHom.id (F A) := by rw [← hComp, h1, hId]
    ext y; obtain ⟨x, rfl⟩ := hsurj y
    exact (DFunLike.congr_fun hc0 x).trans (DFunLike.congr_fun hc1 x).symm
  have hstep : ∀ (k : ℕ) (j : Fin (k + 1)),
      Φ.map (faceAlgHom R k j.castSucc) = Φ.map (faceAlgHom R k j.succ) := by
    intro k j
    obtain ⟨hp0, hp1, _⟩ := polyEval_comp_prismHomotopy R k j
    rw [← hp1, ← hp0, hComp, hComp, heval (MvPolynomial (Fin k) R)]
  have hface_all : ∀ (k : ℕ) (i : Fin (k + 2)),
      Φ.map (faceAlgHom R k i) = Φ.map (faceAlgHom R k 0) := by
    intro k i
    obtain ⟨m, hm, rfl⟩ : ∃ (m : ℕ) (hm : m < k + 2), i = ⟨m, hm⟩ := ⟨i.1, i.2, rfl⟩
    induction m with
    | zero => rfl
    | succ n ih =>
      let j : Fin (k + 1) := ⟨n, by omega⟩
      have hsucc : (⟨n + 1, hm⟩ : Fin (k + 2)) = j.succ := rfl
      have hcast : (⟨n, by omega⟩ : Fin (k + 2)) = j.castSucc := rfl
      rw [hsucc, ← hstep k j, ← hcast]
      exact ih (by omega)
  have hbij_all : ∀ k : ℕ,
      Function.Bijective (Φ.map (Algebra.ofId R (MvPolynomial (Fin k) R))) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨_, _, hl, hr⟩ := succSimplex_poly_comp_id R 0
      have hgl : (Φ.map (vertexEvalAlgHom R 0 0)).comp
          (Φ.map (Algebra.ofId R (MvPolynomial (Fin 0) R))) = AddMonoidHom.id (F R) := by
        rw [← hComp, hl, hId]
      have hgr : (Φ.map (Algebra.ofId R (MvPolynomial (Fin 0) R))).comp
          (Φ.map (vertexEvalAlgHom R 0 0)) = AddMonoidHom.id _ := by
        rw [← hComp, hr, hId]
      exact ⟨Function.HasLeftInverse.injective ⟨Φ.map (vertexEvalAlgHom R 0 0),
          fun x ↦ DFunLike.congr_fun hgl x⟩,
        Function.HasRightInverse.surjective ⟨Φ.map (vertexEvalAlgHom R 0 0),
          fun y ↦ DFunLike.congr_fun hgr y⟩⟩
    | succ k ih =>
      obtain ⟨hsp1, hsp2, _, _⟩ := succSimplex_poly_comp_id R k
      have hbij_succ : Function.Bijective (Φ.map (polyToSuccSimplex R k)) := by
        have hl : (Φ.map (succSimplexToPoly R k)).comp (Φ.map (polyToSuccSimplex R k)) =
            AddMonoidHom.id _ := by rw [← hComp, hsp2, hId]
        have hr : (Φ.map (polyToSuccSimplex R k)).comp (Φ.map (succSimplexToPoly R k)) =
            AddMonoidHom.id _ := by rw [← hComp, hsp1, hId]
        exact ⟨Function.HasLeftInverse.injective ⟨Φ.map (succSimplexToPoly R k),
            fun x ↦ DFunLike.congr_fun hl x⟩,
          Function.HasRightInverse.surjective ⟨Φ.map (succSimplexToPoly R k),
            fun y ↦ DFunLike.congr_fun hr y⟩⟩
      have halg_eq : Algebra.ofId R (MvPolynomial (Fin (k + 1)) R) =
          (polyToSuccSimplex R k).comp
            ((polyConstAlgHom R (MvPolynomial (Fin k) R)).comp
              (Algebra.ofId R (MvPolynomial (Fin k) R))) :=
        AlgHom.ext fun r ↦ ((polyToSuccSimplex R k).commutes r).symm
      rw [halg_eq, hComp, hComp]
      exact hbij_succ.comp ((hAff' (MvPolynomial (Fin k) R)).comp ih)
  exact ⟨heval, hface_all, hbij_all⟩
private theorem sum_alt_fin :
    ∀ m : ℕ, (∑ i : Fin m, (-1 : ℤ) ^ (i : ℕ)) = if Even m then 0 else 1
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_alt_fin m]
    have hev : Even (m + 2) ↔ Even m :=
      ⟨fun ⟨r, hr⟩ ↦ ⟨r - 1, by omega⟩, fun ⟨r, hr⟩ ↦ ⟨r + 1, by omega⟩⟩
    by_cases hm : Even m
    · rw [ite_eq_left hm, ite_eq_left (hev.mpr hm), zero_add]
      obtain ⟨r, rfl⟩ := hm
      have hexp : r + r + 1 = 2 * r + 1 := by omega
      have hexp0 : r + r = 2 * r := by omega
      rw [hexp, hexp0, pow_add, pow_mul]; norm_num
    · rw [ite_eq_right hm, ite_eq_right (fun h ↦ hm (hev.mp h))]
      obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hm
      have h1 : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
      rw [pow_add, pow_mul, h1, pow_mul]; norm_num
/-- **$\pi_0$ Identification for $\mathbb{A}^1$-Invariant Functors**: if $F$ is covariant and
$\mathbb{A}^1$-invariant, then $\pi_0(F(\Delta^\bullet(R))) \cong_+ F(R)$
(`\label{thm:shk-bsh-a1-invariance}`). -/
def affineInvariantPiZeroEquiv {R : Type u} [CommRing R]
    {F : ∀ (A : Type u) [CommRing A] [Algebra R A], Type v}
    [∀ (A : Type u) [CommRing A] [Algebra R A], AddCommGroup (F A)]
    {Φ : AlgAbMap R F} (hCov : IsCovariantAlgFunctor Φ) (hAff : IsAffineInvariant Φ) :
    SimplicialHomotopyGroup (inducedSimplicialComplex Φ) 0 ≃+ F R := by
  obtain ⟨hId, hComp⟩ := (isCovariantAlgFunctor_iff Φ).mp hCov
  let S := inducedSimplicialComplex Φ
  have hcollapse := affineInvariant_prism_face_collapse hCov hAff
  have hd0 : mooreDiffPos S 0 = 0 := by
    ext x
    rw [mooreDiffPos_apply, Fin.sum_univ_two]
    dsimp only [S, inducedSimplicialComplex]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
      AddMonoidHom.zero_apply]
    rw [hcollapse.2.1 0 1, add_neg_cancel]
  let projR : ↥(cycleSubgroup S 0) →+ F R :=
    (Φ.map (vertexEvalAlgHom R 0 0)).comp (cycleSubgroup S 0).subtype
  have hbij_proj : Function.Bijective projR := by
    obtain ⟨_, _, hl, hr⟩ := succSimplex_poly_comp_id R 0
    have hgl : (Φ.map (vertexEvalAlgHom R 0 0)).comp
        (Φ.map (Algebra.ofId R (MvPolynomial (Fin 0) R))) = AddMonoidHom.id (F R) := by
      rw [← hComp, hl, hId]
    have hgr : (Φ.map (Algebra.ofId R (MvPolynomial (Fin 0) R))).comp
        (Φ.map (vertexEvalAlgHom R 0 0)) = AddMonoidHom.id _ := by
      rw [← hComp, hr, hId]
    have hbij_v : Function.Bijective (Φ.map (vertexEvalAlgHom R 0 0)) :=
      ⟨Function.HasLeftInverse.injective ⟨Φ.map (Algebra.ofId R _),
          fun y ↦ DFunLike.congr_fun hgr y⟩,
        Function.HasRightInverse.surjective ⟨Φ.map (Algebra.ofId R _),
          fun x ↦ DFunLike.congr_fun hgl x⟩⟩
    exact hbij_v.comp ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, trivial⟩, rfl⟩⟩
  have hker : boundarySubgroup S 0 = projR.ker := by
    ext z
    rw [boundarySubgroup, hd0, AddMonoidHom.range_zero, AddSubgroup.mem_comap,
      AddSubgroup.mem_bot, AddMonoidHom.mem_ker]
    exact ⟨fun hz ↦ by rw [show z = 0 from Subtype.ext hz, map_zero],
      fun hz ↦ congrArg Subtype.val (hbij_proj.1 (hz.trans (map_zero projR).symm))⟩
  exact QuotientAddGroup.liftEquiv (boundarySubgroup S 0) hbij_proj.2 hker
/-- **Higher Homotopy Vanishing for $\mathbb{A}^1$-Invariant Functors**: if $F$ is covariant and
$\mathbb{A}^1$-invariant, then $\pi_{n+1}(F(\Delta^\bullet(R))) = 0$ for every $n \in \mathbb{N}$
(`\label{thm:shk-bsh-a1-invariance}`). -/
theorem affineInvariant_higher_homotopy_eq_zero {R : Type u} [CommRing R]
    {F : ∀ (A : Type u) [CommRing A] [Algebra R A], Type v}
    [∀ (A : Type u) [CommRing A] [Algebra R A], AddCommGroup (F A)]
    {Φ : AlgAbMap R F} (hCov : IsCovariantAlgFunctor Φ) (hAff : IsAffineInvariant Φ)
    (n : ℕ) (z : SimplicialHomotopyGroup (inducedSimplicialComplex Φ) (n + 1)) :
    z = 0 := by
  obtain ⟨_, hComp⟩ := (isCovariantAlgFunctor_iff Φ).mp hCov
  let S := inducedSimplicialComplex Φ
  obtain ⟨_, hface_all, hbij_all⟩ := affineInvariant_prism_face_collapse hCov hAff
  have hdiff_formula : ∀ k : ℕ,
      mooreDiffPos S k =
        (if Even k then (0 : F (MvPolynomial (Fin (k + 1)) R) →+ F (MvPolynomial (Fin k) R))
         else Φ.map (faceAlgHom R k 0)) := by
    intro k; ext x; rw [mooreDiffPos_apply]
    have hcongr : (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • S.face k i x) =
        ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Φ.map (faceAlgHom R k 0) x :=
      Finset.sum_congr rfl fun i _ ↦ by
        change (-1 : ℤ) ^ (i : ℕ) • Φ.map (faceAlgHom R k i) x = _; rw [hface_all k i]
    rw [hcongr, ← Finset.sum_smul, sum_alt_fin (k + 2)]
    have hev : Even (k + 2) ↔ Even k :=
      ⟨fun ⟨r, hr⟩ ↦ ⟨r - 1, by omega⟩, fun ⟨r, hr⟩ ↦ ⟨r + 1, by omega⟩⟩
    by_cases hk : Even k
    · rw [ite_eq_left (hev.mpr hk), ite_eq_left hk, zero_smul, AddMonoidHom.zero_apply]
    · rw [ite_eq_right (fun h ↦ hk (hev.mp h)), ite_eq_right hk, one_smul]
  have hbij_face0 : ∀ k : ℕ, Function.Bijective (Φ.map (faceAlgHom R k 0)) := by
    intro k
    have hcomp_id : (faceAlgHom R k 0).comp (Algebra.ofId R (MvPolynomial (Fin (k + 1)) R)) =
        Algebra.ofId R (MvPolynomial (Fin k) R) :=
      AlgHom.ext fun r ↦ (faceAlgHom R k 0).commutes r
    have hfcomp : (Φ.map (faceAlgHom R k 0)).comp
        (Φ.map (Algebra.ofId R (MvPolynomial (Fin (k + 1)) R))) =
        Φ.map (Algebra.ofId R (MvPolynomial (Fin k) R)) := by rw [← hComp, hcomp_id]
    have hb_k := hbij_all k
    have hb_k1 := hbij_all (k + 1)
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨r₁, rfl⟩ := hb_k1.2 x₁
      obtain ⟨r₂, rfl⟩ := hb_k1.2 x₂
      have hrr : Φ.map (Algebra.ofId R (MvPolynomial (Fin k) R)) r₁ =
          Φ.map (Algebra.ofId R (MvPolynomial (Fin k) R)) r₂ := by
        calc
          Φ.map (Algebra.ofId R _) r₁ =
              ((Φ.map (faceAlgHom R k 0)).comp (Φ.map (Algebra.ofId R _))) r₁ :=
            (DFunLike.congr_fun hfcomp r₁).symm
          _ = ((Φ.map (faceAlgHom R k 0)).comp (Φ.map (Algebra.ofId R _))) r₂ := hx
          _ = Φ.map (Algebra.ofId R _) r₂ := DFunLike.congr_fun hfcomp r₂
      rw [hb_k.1 hrr]
    · obtain ⟨r, rfl⟩ := hb_k.2 y
      exact ⟨Φ.map (Algebra.ofId R _) r, DFunLike.congr_fun hfcomp r⟩
  refine QuotientAddGroup.induction_on z fun c ↦ ?_
  rw [QuotientAddGroup.eq_zero_iff]
  rcases Nat.even_or_odd n with hev | hodd
  · have hn1_not_ev : ¬ Even (n + 1) := by obtain ⟨r, rfl⟩ := hev; rintro ⟨s, hs⟩; omega
    have hd_succ : mooreDiffPos S (n + 1) = Φ.map (faceAlgHom R (n + 1) 0) := by
      rw [hdiff_formula (n + 1), ite_eq_right hn1_not_ev]
    change c.1 ∈ (mooreDiffPos S (n + 1)).range
    rw [hd_succ]; exact (hbij_face0 (n + 1)).2 c.1
  · have hn_not_ev : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
    have hd_n : mooreDiffPos S n = Φ.map (faceAlgHom R n 0) := by
      rw [hdiff_formula n, ite_eq_right hn_not_ev]
    have hc_zero : mooreDiffPos S n c.1 = 0 := c.2
    rw [hd_n] at hc_zero
    have hc_val : c.1 = 0 := (hbij_face0 n).1 (hc_zero.trans (map_zero _).symm)
    change c.1 ∈ (mooreDiffPos S (n + 1)).range
    rw [hc_val]; exact zero_mem _

/-! ### 4. Karoubi--Villamayor Simplicial Connecting Homomorphism and Exact Compatibility -/
/-- Predicate that a graded family of additive homomorphisms commutes with simplicial face maps
(`\label{def:shk-bsh-connecting}`). -/
def IsSimplicialChainMap {A B : ℕ → Type*} [∀ k, AddCommGroup (A k)] [∀ k, AddCommGroup (B k)]
    (SA : SimplicialFaceComplex A) (SB : SimplicialFaceComplex B)
    (f : ∀ k : ℕ, A k →+ B k) : Prop :=
  ∀ (k : ℕ) (i : Fin (k + 2)), (f k).comp (SA.face k i) = (SB.face k i).comp (f (k + 1))
private theorem mooreDiffPos_comm {A B : ℕ → Type*} [∀ k, AddCommGroup (A k)]
    [∀ k, AddCommGroup (B k)] {SA : SimplicialFaceComplex A} {SB : SimplicialFaceComplex B}
    {f : ∀ k : ℕ, A k →+ B k} (hf : IsSimplicialChainMap SA SB f) (k : ℕ) :
    (f k).comp (mooreDiffPos SA k) = (mooreDiffPos SB k).comp (f (k + 1)) := by
  ext x; simp only [AddMonoidHom.comp_apply, mooreDiffPos_apply, map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (DFunLike.congr_fun (hf k i) x)
private theorem map_cycle_mem {A B : ℕ → Type*} [∀ k, AddCommGroup (A k)] [∀ k, AddCommGroup (B k)]
    {SA : SimplicialFaceComplex A} {SB : SimplicialFaceComplex B}
    {f : ∀ k : ℕ, A k →+ B k} (hf : IsSimplicialChainMap SA SB f) (n : ℕ)
    (x : cycleSubgroup SA n) : f n x.1 ∈ cycleSubgroup SB n := by
  cases n with
  | zero => trivial
  | succ m =>
    change mooreDiffPos SB m (f (m + 1) x.1) = 0
    have hcomm := DFunLike.congr_fun (mooreDiffPos_comm hf m) x.1
    change f m (mooreDiffPos SA m x.1) = mooreDiffPos SB m (f (m + 1) x.1) at hcomm
    rw [← hcomm, show mooreDiffPos SA m x.1 = 0 from x.2, map_zero]
/-- Functorial pushforward $f_* : \pi_n(S_A) \to+ \pi_n(S_B)$ induced by a simplicial chain map
(`\label{def:shk-bsh-connecting}`). -/
def mapHomotopyGroup {A B : ℕ → Type*} [∀ k, AddCommGroup (A k)] [∀ k, AddCommGroup (B k)]
    {SA : SimplicialFaceComplex A} {SB : SimplicialFaceComplex B}
    (f : ∀ k : ℕ, A k →+ B k) (hf : IsSimplicialChainMap SA SB f) (n : ℕ) :
    SimplicialHomotopyGroup SA n →+ SimplicialHomotopyGroup SB n :=
  QuotientAddGroup.map (boundarySubgroup SA n) (boundarySubgroup SB n)
    (AddMonoidHom.codRestrict ((f n).comp (cycleSubgroup SA n).subtype) (cycleSubgroup SB n)
      (map_cycle_mem hf n))
    (by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      refine ⟨f (n + 1) y, ?_⟩
      have hcomm := DFunLike.congr_fun (mooreDiffPos_comm hf n) y
      change f n (mooreDiffPos SA n y) = mooreDiffPos SB n (f (n + 1) y) at hcomm
      rw [← hcomm, hy]; rfl)
private theorem mapHomotopyGroup_mk {A B : ℕ → Type*} [∀ k, AddCommGroup (A k)]
    [∀ k, AddCommGroup (B k)] {SA : SimplicialFaceComplex A} {SB : SimplicialFaceComplex B}
    (f : ∀ k : ℕ, A k →+ B k) (hf : IsSimplicialChainMap SA SB f) (n : ℕ)
    (x : cycleSubgroup SA n) :
    mapHomotopyGroup f hf n (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk ⟨f n x.1, map_cycle_mem hf n x⟩ := by
  rfl
/-- Degreewise short exact sequence $0 \to A_\bullet \xrightarrow{\mathrm{inc}} B_\bullet
\xrightarrow{\mathrm{proj}} C_\bullet \to 0$ of simplicial abelian systems
(`\label{def:shk-bsh-connecting}`). -/
structure SimplicialShortExactSeq
    (A B C : ℕ → Type*) [∀ k, AddCommGroup (A k)] [∀ k, AddCommGroup (B k)]
    [∀ k, AddCommGroup (C k)] where
  /-- Simplicial structure on $A_\bullet$. -/
  sysA : SimplicialFaceComplex A
  /-- Simplicial structure on $B_\bullet$. -/
  sysB : SimplicialFaceComplex B
  /-- Simplicial structure on $C_\bullet$. -/
  sysC : SimplicialFaceComplex C
  /-- Degreewise inclusion $f_k : A_k \to+ B_k$. -/
  inc : ∀ k : ℕ, A k →+ B k
  /-- Degreewise projection $g_k : B_k \to+ C_k$. -/
  proj : ∀ k : ℕ, B k →+ C k
/-- Coherence and degreewise short-exactness predicate for `SimplicialShortExactSeq`
(`\label{def:shk-bsh-connecting}`). -/
def IsSimplicialShortExact {A B C : ℕ → Type*} [∀ k, AddCommGroup (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, AddCommGroup (C k)]
    (E : SimplicialShortExactSeq A B C) : Prop :=
  (IsSimplicialAbelian E.sysA ∧ IsSimplicialAbelian E.sysB ∧ IsSimplicialAbelian E.sysC) ∧
    (IsSimplicialChainMap E.sysA E.sysB E.inc ∧ IsSimplicialChainMap E.sysB E.sysC E.proj) ∧
    ∀ k : ℕ, Function.Injective (E.inc k) ∧ Function.Surjective (E.proj k) ∧
      Function.Exact (E.inc k) (E.proj k)
/-- Equivalence characterization of `IsSimplicialShortExact`
(`\label{def:shk-bsh-connecting}`). -/
theorem isSimplicialShortExact_iff {A B C : ℕ → Type*} [∀ k, AddCommGroup (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, AddCommGroup (C k)]
    (E : SimplicialShortExactSeq A B C) :
    IsSimplicialShortExact E ↔
      (IsSimplicialAbelian E.sysA ∧ IsSimplicialAbelian E.sysB ∧ IsSimplicialAbelian E.sysC) ∧
        (IsSimplicialChainMap E.sysA E.sysB E.inc ∧ IsSimplicialChainMap E.sysB E.sysC E.proj) ∧
        ∀ k : ℕ, Function.Injective (E.inc k) ∧ Function.Surjective (E.proj k) ∧
          Function.Exact (E.inc k) (E.proj k) := by
  rfl
/-- Inclusion chain-map projection from `IsSimplicialShortExact`
(`\label{def:shk-bsh-connecting}`). -/
theorem IsSimplicialShortExact.chainInc {A B C : ℕ → Type*} [∀ k, AddCommGroup (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, AddCommGroup (C k)]
    {E : SimplicialShortExactSeq A B C} (hE : IsSimplicialShortExact E) :
    IsSimplicialChainMap E.sysA E.sysB E.inc :=
  ((isSimplicialShortExact_iff E).mp hE).2.1.1
/-- Projection chain-map projection from `IsSimplicialShortExact`
(`\label{def:shk-bsh-connecting}`). -/
theorem IsSimplicialShortExact.chainProj {A B C : ℕ → Type*} [∀ k, AddCommGroup (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, AddCommGroup (C k)]
    {E : SimplicialShortExactSeq A B C} (hE : IsSimplicialShortExact E) :
    IsSimplicialChainMap E.sysB E.sysC E.proj :=
  ((isSimplicialShortExact_iff E).mp hE).2.1.2
private theorem snake_lift_exists {A B C : ℕ → Type*} [∀ k, AddCommGroup (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, AddCommGroup (C k)]
    {E : SimplicialShortExactSeq A B C} (hE : IsSimplicialShortExact E)
    (n : ℕ) (c : cycleSubgroup E.sysC (n + 1)) :
    ∃ a : cycleSubgroup E.sysA n, ∃ b : B (n + 1),
      E.proj (n + 1) b = c.1 ∧ E.inc n a.1 = mooreDiffPos E.sysB n b := by
  obtain ⟨⟨_, hSB, _⟩, ⟨hInc, hProj⟩, hEx⟩ := (isSimplicialShortExact_iff E).mp hE
  obtain ⟨b, hb⟩ := (hEx (n + 1)).2.1 c.1
  have hproj_db : E.proj n (mooreDiffPos E.sysB n b) = 0 := by
    have hcomm := DFunLike.congr_fun (mooreDiffPos_comm hProj n) b
    change E.proj n (mooreDiffPos E.sysB n b) = mooreDiffPos E.sysC n (E.proj (n + 1) b) at hcomm
    rw [hcomm, hb]; exact c.2
  obtain ⟨a, ha⟩ := ((hEx n).2.2 (mooreDiffPos E.sysB n b)).mp hproj_db
  have ha_cyc : a ∈ cycleSubgroup E.sysA n := by
    cases n with
    | zero => trivial
    | succ m =>
      change mooreDiffPos E.sysA m a = 0
      apply (hEx m).1; rw [map_zero]
      have hcomm := DFunLike.congr_fun (mooreDiffPos_comm hInc m) a
      change E.inc m (mooreDiffPos E.sysA m a) = mooreDiffPos E.sysB m (E.inc (m + 1) a) at hcomm
      rw [hcomm, ha]; exact DFunLike.congr_fun (mooreDiffPos_comp_eq_zero hSB m) b
  exact ⟨⟨a, ha_cyc⟩, b, hb, ha⟩
private theorem snake_lift_well_defined {A B C : ℕ → Type*} [∀ k, AddCommGroup (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, AddCommGroup (C k)]
    {E : SimplicialShortExactSeq A B C} (hE : IsSimplicialShortExact E) (n : ℕ)
    {a₁ a₂ : cycleSubgroup E.sysA n} {b₁ b₂ : B (n + 1)}
    (hc : E.proj (n + 1) b₁ - E.proj (n + 1) b₂ ∈ (mooreDiffPos E.sysC (n + 1)).range)
    (ha₁ : E.inc n a₁.1 = mooreDiffPos E.sysB n b₁)
    (ha₂ : E.inc n a₂.1 = mooreDiffPos E.sysB n b₂) :
    (QuotientAddGroup.mk a₁ : SimplicialHomotopyGroup E.sysA n) = QuotientAddGroup.mk a₂ := by
  obtain ⟨⟨_, hSB, _⟩, ⟨hInc, hProj⟩, hEx⟩ := (isSimplicialShortExact_iff E).mp hE
  rw [QuotientAddGroup.eq_iff_sub_mem]
  obtain ⟨c', hc'⟩ := hc
  obtain ⟨b', hb'⟩ := (hEx (n + 2)).2.1 c'
  have hker : E.proj (n + 1) (b₁ - b₂ - mooreDiffPos E.sysB (n + 1) b') = 0 := by
    rw [map_sub, map_sub]
    have hcomm := DFunLike.congr_fun (mooreDiffPos_comm hProj (n + 1)) b'
    change E.proj (n + 1) (mooreDiffPos E.sysB (n + 1) b') =
      mooreDiffPos E.sysC (n + 1) (E.proj (n + 2) b') at hcomm
    rw [hcomm, hb', hc', sub_self]
  obtain ⟨a', ha'⟩ := ((hEx (n + 1)).2.2 _).mp hker
  change a₁.1 - a₂.1 ∈ (mooreDiffPos E.sysA n).range
  refine ⟨a', (hEx n).1 ?_⟩
  have hcommA := DFunLike.congr_fun (mooreDiffPos_comm hInc n) a'
  change E.inc n (mooreDiffPos E.sysA n a') = mooreDiffPos E.sysB n (E.inc (n + 1) a') at hcommA
  have hdd : mooreDiffPos E.sysB n (mooreDiffPos E.sysB (n + 1) b') = 0 :=
    DFunLike.congr_fun (mooreDiffPos_comp_eq_zero hSB n) b'
  rw [hcommA, ha', map_sub, map_sub, hdd, sub_zero]
  change mooreDiffPos E.sysB n b₁ - mooreDiffPos E.sysB n b₂ = E.inc n (a₁.1 - a₂.1)
  rw [map_sub, ha₁, ha₂]
/-- **Karoubi--Villamayor Connecting Homomorphism**
$\partial_n : \pi_{n+1}(C_\bullet) \to+ \pi_n(A_\bullet)$ attached to a short exact sequence of
simplicial abelian systems (`\label{def:shk-bsh-connecting}`). -/
def connectingHom {A B C : ℕ → Type*} [∀ k, AddCommGroup (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, AddCommGroup (C k)]
    {E : SimplicialShortExactSeq A B C} (hE : IsSimplicialShortExact E) (n : ℕ) :
    SimplicialHomotopyGroup E.sysC (n + 1) →+ SimplicialHomotopyGroup E.sysA n := by
  let cycleMap : cycleSubgroup E.sysC (n + 1) →+ SimplicialHomotopyGroup E.sysA n :=
    { toFun := fun c ↦ QuotientAddGroup.mk (Classical.choose (snake_lift_exists hE n c))
      map_zero' := by
        obtain ⟨b, hb, ha⟩ := Classical.choose_spec (snake_lift_exists hE n 0)
        have hcz : (0 : cycleSubgroup E.sysC (n + 1)).1 = 0 := rfl
        have ha0 : E.inc n (0 : cycleSubgroup E.sysA n).1 = mooreDiffPos E.sysB n 0 := by
          change E.inc n 0 = mooreDiffPos E.sysB n 0; rw [map_zero, map_zero]
        exact snake_lift_well_defined hE n (a₂ := 0) (b₂ := 0)
          (by rw [hb, map_zero, hcz, sub_zero]; exact zero_mem _) ha ha0
      map_add' := fun c₁ c₂ ↦ by
        obtain ⟨b₁, hb₁, ha₁⟩ := Classical.choose_spec (snake_lift_exists hE n c₁)
        obtain ⟨b₂, hb₂, ha₂⟩ := Classical.choose_spec (snake_lift_exists hE n c₂)
        obtain ⟨b₁₂, hb₁₂, ha₁₂⟩ := Classical.choose_spec (snake_lift_exists hE n (c₁ + c₂))
        rw [← QuotientAddGroup.mk_add]
        have hsub : E.proj (n + 1) b₁₂ - E.proj (n + 1) (b₁ + b₂) ∈
            (mooreDiffPos E.sysC (n + 1)).range := by
          rw [hb₁₂, map_add, hb₁, hb₂]
          change (c₁.1 + c₂.1) - (c₁.1 + c₂.1) ∈ _
          rw [sub_self]; exact zero_mem _
        exact snake_lift_well_defined hE n (b₁ := b₁₂) (b₂ := b₁ + b₂) hsub ha₁₂
          (by change E.inc n ((Classical.choose (snake_lift_exists hE n c₁)).1 +
              (Classical.choose (snake_lift_exists hE n c₂)).1) = _
              rw [map_add, ha₁, ha₂, map_add]) }
  refine QuotientAddGroup.lift (boundarySubgroup E.sysC (n + 1)) cycleMap ?_
  intro c hc
  obtain ⟨b, hb, ha⟩ := Classical.choose_spec (snake_lift_exists hE n c)
  have ha0 : E.inc n (0 : cycleSubgroup E.sysA n).1 = mooreDiffPos E.sysB n 0 := by
    change E.inc n 0 = mooreDiffPos E.sysB n 0; rw [map_zero, map_zero]
  exact snake_lift_well_defined hE n (a₂ := 0) (b₂ := 0)
    (by rw [hb, map_zero, sub_zero]; exact hc) ha ha0
private theorem connectingHom_mk {A B C : ℕ → Type*} [∀ k, AddCommGroup (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, AddCommGroup (C k)]
    {E : SimplicialShortExactSeq A B C} (hE : IsSimplicialShortExact E) (n : ℕ)
    (c : cycleSubgroup E.sysC (n + 1)) :
    connectingHom hE n (QuotientAddGroup.mk c) =
      QuotientAddGroup.mk (Classical.choose (snake_lift_exists hE n c)) := by
  rfl
/-- **Karoubi--Villamayor Exact Homology Sequence**: for every short exact sequence
$0 \to A_\bullet \to B_\bullet \to C_\bullet \to 0$ of simplicial abelian systems and every
$n \in \mathbb{N}$, the sequence
$\pi_{n+1}(B_\bullet) \to \pi_{n+1}(C_\bullet) \xrightarrow{\partial_n} \pi_n(A_\bullet) \to
\pi_n(B_\bullet) \to \pi_n(C_\bullet)$ is exact (`\label{thm:shk-bsh-connecting-exact}`). -/
theorem connectingHom_exact_sequence {A B C : ℕ → Type*} [∀ k, AddCommGroup (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, AddCommGroup (C k)]
    {E : SimplicialShortExactSeq A B C} (hE : IsSimplicialShortExact E) (n : ℕ) :
    Function.Exact (mapHomotopyGroup E.proj hE.chainProj (n + 1)) (connectingHom hE n) ∧
      Function.Exact (connectingHom hE n) (mapHomotopyGroup E.inc hE.chainInc n) ∧
      Function.Exact (mapHomotopyGroup E.inc hE.chainInc n)
        (mapHomotopyGroup E.proj hE.chainProj n) := by
  obtain ⟨⟨_, hSB, _⟩, ⟨hInc, hProj⟩, hEx⟩ := (isSimplicialShortExact_iff E).mp hE
  refine ⟨?_, ?_, ?_⟩
  · intro x
    refine QuotientAddGroup.induction_on x fun c ↦ ⟨fun h0 ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · obtain ⟨b, hb, ha⟩ := Classical.choose_spec (snake_lift_exists hE n c)
      rw [connectingHom_mk, QuotientAddGroup.eq_zero_iff] at h0
      obtain ⟨a', ha'⟩ := h0
      have hdb_cyc : b - E.inc (n + 1) a' ∈ cycleSubgroup E.sysB (n + 1) := by
        change mooreDiffPos E.sysB n (b - E.inc (n + 1) a') = 0
        rw [map_sub, ← ha]
        have hcomm := DFunLike.congr_fun (mooreDiffPos_comm hInc n) a'
        change E.inc n (mooreDiffPos E.sysA n a') =
          mooreDiffPos E.sysB n (E.inc (n + 1) a') at hcomm
        rw [← hcomm, ha']; exact sub_self _
      refine ⟨QuotientAddGroup.mk ⟨b - E.inc (n + 1) a', hdb_cyc⟩, ?_⟩
      rw [mapHomotopyGroup_mk, QuotientAddGroup.eq_iff_sub_mem]
      have hproj_inc : E.proj (n + 1) (E.inc (n + 1) a') = 0 := ((hEx (n + 1)).2.2 _).mpr ⟨a', rfl⟩
      change E.proj (n + 1) (b - E.inc (n + 1) a') - c.1 ∈ (mooreDiffPos E.sysC (n + 1)).range
      rw [map_sub, hb, hproj_inc, sub_zero, sub_self]; exact zero_mem _
    · refine QuotientAddGroup.induction_on y (fun bcyc hby ↦ ?_) hy
      obtain ⟨b, hb, ha⟩ := Classical.choose_spec (snake_lift_exists hE n c)
      rw [mapHomotopyGroup_mk, QuotientAddGroup.eq_iff_sub_mem] at hby
      have hb0 : E.inc n (0 : cycleSubgroup E.sysA n).1 = mooreDiffPos E.sysB n bcyc.1 := by
        change E.inc n 0 = mooreDiffPos E.sysB n bcyc.1; rw [map_zero]; exact bcyc.2.symm
      rw [connectingHom_mk, ← QuotientAddGroup.mk_zero]; symm
      exact snake_lift_well_defined hE n (a₁ := 0) (b₁ := bcyc.1) (b₂ := b)
        (by rw [hb]; exact hby) hb0 ha
  · intro x
    refine QuotientAddGroup.induction_on x fun a ↦ ⟨fun h0 ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · rw [mapHomotopyGroup_mk, QuotientAddGroup.eq_zero_iff] at h0
      obtain ⟨b, hb⟩ := h0
      have hc_cyc : E.proj (n + 1) b ∈ cycleSubgroup E.sysC (n + 1) := by
        change mooreDiffPos E.sysC n (E.proj (n + 1) b) = 0
        have hcomm := DFunLike.congr_fun (mooreDiffPos_comm hProj n) b
        change E.proj n (mooreDiffPos E.sysB n b) =
          mooreDiffPos E.sysC n (E.proj (n + 1) b) at hcomm
        rw [← hcomm, hb]; exact ((hEx n).2.2 _).mpr ⟨a.1, rfl⟩
      let c : cycleSubgroup E.sysC (n + 1) := ⟨E.proj (n + 1) b, hc_cyc⟩
      refine ⟨QuotientAddGroup.mk c, ?_⟩
      rw [connectingHom_mk]
      obtain ⟨b₀, hb₀, ha₀⟩ := Classical.choose_spec (snake_lift_exists hE n c)
      exact snake_lift_well_defined hE n (b₁ := b₀) (b₂ := b)
        (by rw [hb₀]; change c.1 - c.1 ∈ _; rw [sub_self]; exact zero_mem _) ha₀ hb.symm
    · refine QuotientAddGroup.induction_on y (fun c hc ↦ ?_) hy
      rw [← hc, connectingHom_mk, mapHomotopyGroup_mk, QuotientAddGroup.eq_zero_iff]
      obtain ⟨b, _, ha⟩ := Classical.choose_spec (snake_lift_exists hE n c)
      exact ⟨b, ha.symm⟩
  · intro x
    refine QuotientAddGroup.induction_on x fun b ↦ ⟨fun h0 ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · rw [mapHomotopyGroup_mk, QuotientAddGroup.eq_zero_iff] at h0
      obtain ⟨c', hc'⟩ := h0
      obtain ⟨b', hb'⟩ := (hEx (n + 1)).2.1 c'
      have hker : E.proj n (b.1 - mooreDiffPos E.sysB n b') = 0 := by
        rw [map_sub]
        have hcomm := DFunLike.congr_fun (mooreDiffPos_comm hProj n) b'
        change E.proj n (mooreDiffPos E.sysB n b') =
          mooreDiffPos E.sysC n (E.proj (n + 1) b') at hcomm
        have hc'_val : mooreDiffPos E.sysC n c' = E.proj n b.1 := hc'
        rw [hcomm, hb', hc'_val, sub_self]
      obtain ⟨a, ha⟩ := ((hEx n).2.2 _).mp hker
      have ha_cyc : a ∈ cycleSubgroup E.sysA n := by
        cases n with
        | zero => trivial
        | succ m =>
          change mooreDiffPos E.sysA m a = 0
          apply (hEx m).1; rw [map_zero]
          have hcomm := DFunLike.congr_fun (mooreDiffPos_comm hInc m) a
          change E.inc m (mooreDiffPos E.sysA m a) =
            mooreDiffPos E.sysB m (E.inc (m + 1) a) at hcomm
          have hdd : mooreDiffPos E.sysB m (mooreDiffPos E.sysB (m + 1) b') = 0 :=
            DFunLike.congr_fun (mooreDiffPos_comp_eq_zero hSB m) b'
          have hb_cyc : mooreDiffPos E.sysB m b.1 = 0 := b.2
          rw [hcomm, ha, map_sub, hb_cyc, hdd, sub_zero]
      refine ⟨QuotientAddGroup.mk ⟨a, ha_cyc⟩, ?_⟩
      rw [mapHomotopyGroup_mk, QuotientAddGroup.eq_iff_sub_mem]
      change E.inc n a - b.1 ∈ (mooreDiffPos E.sysB n).range
      rw [ha]; refine ⟨-b', ?_⟩; rw [map_neg]; abel
    · refine QuotientAddGroup.induction_on y (fun a ha ↦ ?_) hy
      rw [← ha, mapHomotopyGroup_mk, mapHomotopyGroup_mk, QuotientAddGroup.eq_zero_iff]
      have hzero : E.proj n (E.inc n a.1) = 0 := ((hEx n).2.2 _).mpr ⟨a.1, rfl⟩
      change E.proj n (E.inc n a.1) ∈ (mooreDiffPos E.sysC n).range
      rw [hzero]; exact zero_mem _
/-- **Naturality of the Karoubi--Villamayor Connecting Homomorphism**: any morphism
$(\alpha, \beta, \gamma)$ between simplicial short exact sequences satisfies
$\alpha_* \circ \partial_n = \partial'_n \circ \gamma_*$
(`\label{thm:shk-bsh-connecting-exact}`). -/
theorem connectingHom_naturality
    {A B C A' B' C' : ℕ → Type*}
    [∀ k, AddCommGroup (A k)] [∀ k, AddCommGroup (B k)] [∀ k, AddCommGroup (C k)]
    [∀ k, AddCommGroup (A' k)] [∀ k, AddCommGroup (B' k)] [∀ k, AddCommGroup (C' k)]
    {E : SimplicialShortExactSeq A B C} {E' : SimplicialShortExactSeq A' B' C'}
    (hE : IsSimplicialShortExact E) (hE' : IsSimplicialShortExact E')
    (α : ∀ k : ℕ, A k →+ A' k) (β : ∀ k : ℕ, B k →+ B' k) (γ : ∀ k : ℕ, C k →+ C' k)
    (hα : IsSimplicialChainMap E.sysA E'.sysA α)
    (hβ : IsSimplicialChainMap E.sysB E'.sysB β)
    (hγ : IsSimplicialChainMap E.sysC E'.sysC γ)
    (hcommL : ∀ k : ℕ, (β k).comp (E.inc k) = (E'.inc k).comp (α k))
    (hcommR : ∀ k : ℕ, (γ k).comp (E.proj k) = (E'.proj k).comp (β k)) (n : ℕ) :
    (mapHomotopyGroup α hα n).comp (connectingHom hE n) =
      (connectingHom hE' n).comp (mapHomotopyGroup γ hγ (n + 1)) := by
  ext c
  change mapHomotopyGroup α hα n (connectingHom hE n (QuotientAddGroup.mk c)) =
    connectingHom hE' n (mapHomotopyGroup γ hγ (n + 1) (QuotientAddGroup.mk c))
  rw [connectingHom_mk, mapHomotopyGroup_mk, mapHomotopyGroup_mk, connectingHom_mk]
  obtain ⟨b, hb, ha⟩ := Classical.choose_spec (snake_lift_exists hE n c)
  let c' : cycleSubgroup E'.sysC (n + 1) := ⟨γ (n + 1) c.1, map_cycle_mem hγ (n + 1) c⟩
  obtain ⟨b', hb', ha'⟩ := Classical.choose_spec (snake_lift_exists hE' n c')
  have hproj_βb : E'.proj (n + 1) (β (n + 1) b) = c'.1 := by
    have hr := DFunLike.congr_fun (hcommR (n + 1)) b
    change γ (n + 1) (E.proj (n + 1) b) = E'.proj (n + 1) (β (n + 1) b) at hr
    rw [← hr, hb]
  have hinc_αa : E'.inc n (α n (Classical.choose (snake_lift_exists hE n c)).1) =
      mooreDiffPos E'.sysB n (β (n + 1) b) := by
    have hl := DFunLike.congr_fun (hcommL n) (Classical.choose (snake_lift_exists hE n c)).1
    change β n (E.inc n (Classical.choose (snake_lift_exists hE n c)).1) =
      E'.inc n (α n (Classical.choose (snake_lift_exists hE n c)).1) at hl
    have hdb := DFunLike.congr_fun (mooreDiffPos_comm hβ n) b
    change β n (mooreDiffPos E.sysB n b) = mooreDiffPos E'.sysB n (β (n + 1) b) at hdb
    rw [← hl, ha, hdb]
  exact snake_lift_well_defined hE' n (b₁ := β (n + 1) b) (b₂ := b')
    (by rw [hproj_βb, hb', sub_self]; exact zero_mem _) hinc_αa ha'
/-- **Karoubi--Villamayor Acyclic Suspension Isomorphism**: if $\pi_{n+1}(B_\bullet) = 0$ and
$\pi_n(B_\bullet) = 0$ (for instance when $B_\bullet = F(\Delta^\bullet(R))$ for an
$\mathbb{A}^1$-invariant functor $F$ and $n \ge 1$), then $\partial_n : \pi_{n+1}(C_\bullet)
\xrightarrow{\sim} \pi_n(A_\bullet)$ is an additive group isomorphism
(`\label{thm:shk-bsh-connecting-exact}`). -/
def connectingHomEquivOfAcyclicMiddle {A B C : ℕ → Type*} [∀ k, AddCommGroup (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, AddCommGroup (C k)]
    {E : SimplicialShortExactSeq A B C} (hE : IsSimplicialShortExact E) (n : ℕ)
    (hB_succ : ∀ z : SimplicialHomotopyGroup E.sysB (n + 1), z = 0)
    (hB_n : ∀ z : SimplicialHomotopyGroup E.sysB n, z = 0) :
    SimplicialHomotopyGroup E.sysC (n + 1) ≃+ SimplicialHomotopyGroup E.sysA n := by
  obtain ⟨hex1, hex2, _⟩ := connectingHom_exact_sequence hE n
  refine AddEquiv.ofBijective (connectingHom hE n) ⟨?_, fun a ↦ (hex2 a).mp (hB_n _)⟩
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := (hex1 x).mp hx
  rw [hB_succ y, map_zero]
  exact AddSubgroup.zero_mem ⊥

/-! ### 5. Karoubi--Villamayor Path-Loop Fibration and Concrete Ground Realizations -/
/-- Karoubi--Villamayor path group $P(R) = \ker(\mathrm{ev}_{T=0} : R[T] \to R)$
(`\label{def:shk-bsh-path-loop}`). -/
def kvPathSubgroup (R : Type u) [CommRing R] : AddSubgroup (Polynomial R) :=
  (polyEvalZeroAlgHom R R).toAddMonoidHom.ker
/-- Karoubi--Villamayor loop group $\Omega(R) = \{p \in P(R) \mid p(1) = 0\}$
(`\label{def:shk-bsh-path-loop}`). -/
def kvLoopSubgroup (R : Type u) [CommRing R] : AddSubgroup (kvPathSubgroup R) :=
  ((polyEvalOneAlgHom R R).toAddMonoidHom.comp (kvPathSubgroup R).subtype).ker
/-- Endpoint projection $\mathrm{ev}_{T=1} : P(R) \to+ R$
(`\label{def:shk-bsh-path-loop}`). -/
def kvPathEvalOneHom (R : Type u) [CommRing R] : kvPathSubgroup R →+ R :=
  (polyEvalOneAlgHom R R).toAddMonoidHom.comp (kvPathSubgroup R).subtype
/-- Affine scaling contraction $p(T) \mapsto p(S \cdot T)$ on $R[T]$
(`\label{def:shk-bsh-path-loop}`). -/
def kvPathScaleHom (R : Type u) [CommRing R] :
    Polynomial R →ₐ[R] Polynomial (Polynomial R) where
  toRingHom := Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C)
    (Polynomial.X * Polynomial.C Polynomial.X)
  commutes' r := by
    change Polynomial.eval₂ (Polynomial.C.comp Polynomial.C)
      (Polynomial.X * Polynomial.C Polynomial.X) (Polynomial.C r) = Polynomial.C (Polynomial.C r)
    exact Polynomial.eval₂_C _ _
/-- **Karoubi--Villamayor Path-Loop Short Exactness and $\mathbb{A}^1$-Contractibility**:
$0 \to \Omega(R) \to P(R) \xrightarrow{\mathrm{ev}_1} R \to 0$ is short exact, and `kvPathScaleHom`
contracts every path $p \in P(R)$ to $0$ at $S = 0$ and to $p$ at $S = 1$
(`\label{thm:shk-bsh-path-loop-exact}`). -/
theorem kvPathLoop_shortExact_and_contractible (R : Type u) [CommRing R] :
    Function.Injective (kvLoopSubgroup R).subtype ∧
      Function.Surjective (kvPathEvalOneHom R) ∧
      Function.Exact (kvLoopSubgroup R).subtype (kvPathEvalOneHom R) ∧
      (∀ p : kvPathSubgroup R,
        polyEvalZeroAlgHom R (Polynomial R) (kvPathScaleHom R p.1) = 0 ∧
          polyEvalOneAlgHom R (Polynomial R) (kvPathScaleHom R p.1) = p.1) := by
  refine ⟨Subtype.val_injective, ?_, fun p ↦ ⟨fun hp ↦ ⟨⟨p, hp⟩, rfl⟩, fun ⟨q, hq⟩ ↦ hq ▸ q.2⟩,
    fun p ↦ ⟨?_, ?_⟩⟩
  · intro r
    have hmem : Polynomial.C r * Polynomial.X ∈ kvPathSubgroup R := by
      change (Polynomial.C r * Polynomial.X).eval 0 = 0
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero]
    refine ⟨⟨Polynomial.C r * Polynomial.X, hmem⟩, ?_⟩
    change (Polynomial.C r * Polynomial.X).eval 1 = r
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one]
  · have hcomp : (polyEvalZeroAlgHom R (Polynomial R)).comp (kvPathScaleHom R) =
        (polyConstAlgHom R R).comp (polyEvalZeroAlgHom R R) := by
      apply AlgHom.toRingHom_injective; apply Polynomial.ringHom_ext'
      · refine RingHom.ext fun r ↦ ?_
        change (polyEvalZeroAlgHom R (Polynomial R)) (kvPathScaleHom R (Polynomial.C r)) =
          Polynomial.C ((Polynomial.C r).eval 0)
        rw [Polynomial.eval_C]
        exact ((polyEvalZeroAlgHom R (Polynomial R)).comp (kvPathScaleHom R)).commutes r
      · change (polyEvalZeroAlgHom R (Polynomial R)) (kvPathScaleHom R Polynomial.X) =
          Polynomial.C (Polynomial.X.eval 0)
        have hkx : kvPathScaleHom R Polynomial.X = Polynomial.X * Polynomial.C Polynomial.X :=
          Polynomial.eval₂_X _ _
        have he0 : polyEvalZeroAlgHom R (Polynomial R) Polynomial.X = 0 := Polynomial.eval_X
        rw [hkx, Polynomial.eval_X, map_zero, map_mul, he0, zero_mul]
    have hp0 : polyEvalZeroAlgHom R R p.1 = 0 := p.2
    calc
      polyEvalZeroAlgHom R (Polynomial R) (kvPathScaleHom R p.1) =
          ((polyConstAlgHom R R).comp (polyEvalZeroAlgHom R R)) p.1 :=
        DFunLike.congr_fun hcomp p.1
      _ = polyConstAlgHom R R (polyEvalZeroAlgHom R R p.1) := rfl
      _ = 0 := by rw [hp0, map_zero]
  · have hcomp : (polyEvalOneAlgHom R (Polynomial R)).comp (kvPathScaleHom R) =
        AlgHom.id R (Polynomial R) := by
      apply AlgHom.toRingHom_injective; apply Polynomial.ringHom_ext'
      · exact RingHom.ext fun r ↦
          ((polyEvalOneAlgHom R (Polynomial R)).comp (kvPathScaleHom R)).commutes r
      · change (polyEvalOneAlgHom R (Polynomial R)) (kvPathScaleHom R Polynomial.X) = Polynomial.X
        have hkx : kvPathScaleHom R Polynomial.X = Polynomial.X * Polynomial.C Polynomial.X :=
          Polynomial.eval₂_X _ _
        have he1 : polyEvalOneAlgHom R (Polynomial R) Polynomial.X = 1 := Polynomial.eval_X
        have hc1 : polyEvalOneAlgHom R (Polynomial R) (Polynomial.C Polynomial.X) =
            Polynomial.X := Polynomial.eval_C
        rw [hkx, map_mul, he1, hc1, one_mul]
    exact DFunLike.congr_fun hcomp p.1
/-- Constant integer $\mathbb{A}^1$-invariant functor sending every $\mathbb{Z}$-algebra to
$\mathbb{Z}$ (`\label{prop:shk-bsh-ground}`). -/
def constIntAlgMap : AlgAbMap ℤ (fun _ _ _ ↦ ℤ) where
  map _ := AddMonoidHom.id ℤ
/-- Concrete short exact sequence $0 \to \mathbb{Z} \xrightarrow{\times 2} \mathbb{Z} \to
\mathbb{Z}/2\mathbb{Z} \to 0$ of constant simplicial abelian systems
(`\label{prop:shk-bsh-ground}`). -/
def evenQuotientSimplicialSeq :
    SimplicialShortExactSeq (fun _ ↦ ℤ) (fun _ ↦ ℤ)
      (fun _ ↦ ℤ ⧸ (AddMonoidHom.mulLeft (2 : ℤ)).range) where
  sysA := inducedSimplicialComplex constIntAlgMap
  sysB := inducedSimplicialComplex constIntAlgMap
  sysC :=
    { face := fun _ _ ↦ AddMonoidHom.id _
      degen := fun _ _ ↦ AddMonoidHom.id _ }
  inc _ := AddMonoidHom.mulLeft (2 : ℤ)
  proj _ := QuotientAddGroup.mk' (AddMonoidHom.mulLeft (2 : ℤ)).range
/-- Middle system identification for `evenQuotientSimplicialSeq`
(`\label{prop:shk-bsh-ground}`). -/
@[simp]
theorem evenQuotientSimplicialSeq_sysB :
    evenQuotientSimplicialSeq.sysB = inducedSimplicialComplex constIntAlgMap := by
  rfl
/-- Ground verification of `constIntAlgMap`, `prismHomotopy` on $\Delta^1(\mathbb{Z})$,
$\pi_0(\mathbb{Z}) \cong \mathbb{Z}$, $\pi_1 = 0$, Karoubi--Villamayor loop element
$T(1 - T) \in \Omega(\mathbb{Z})$, and `evenQuotientSimplicialSeq` acyclic suspension
(`\label{prop:shk-bsh-ground}`). -/
theorem ground_simplicial_homotopy_realized :
    ∃ (hCov : IsCovariantAlgFunctor constIntAlgMap)
      (hAff : IsAffineInvariant constIntAlgMap)
      (hShort : IsSimplicialShortExact evenQuotientSimplicialSeq)
      (hB2 : ∀ z : SimplicialHomotopyGroup evenQuotientSimplicialSeq.sysB 2, z = 0)
      (hB1 : ∀ z : SimplicialHomotopyGroup evenQuotientSimplicialSeq.sysB 1, z = 0),
      prismHomotopy ℤ 0 0 (MvPolynomial.X 0) = Polynomial.X ∧
        (∃ c₀ : cycleSubgroup (inducedSimplicialComplex constIntAlgMap) 0,
          c₀.1 = 7 ∧ affineInvariantPiZeroEquiv hCov hAff (QuotientAddGroup.mk c₀) = 7) ∧
        (∀ z : SimplicialHomotopyGroup (inducedSimplicialComplex constIntAlgMap) 1, z = 0) ∧
        (∃ p : kvPathSubgroup ℤ, p.1 = Polynomial.X * (1 - Polynomial.X) ∧ p ∈ kvLoopSubgroup ℤ) ∧
        connectingHomEquivOfAcyclicMiddle hShort 1 hB2 hB1 0 = 0 := by
  have hcov : IsCovariantAlgFunctor constIntAlgMap :=
    (isCovariantAlgFunctor_iff constIntAlgMap).mpr ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have haff : IsAffineInvariant constIntAlgMap :=
    (isAffineInvariant_iff constIntAlgMap).mpr fun _ _ _ ↦ ⟨fun _ _ h ↦ h, fun y ↦ ⟨y, rfl⟩⟩
  have hshort : IsSimplicialShortExact evenQuotientSimplicialSeq := by
    refine (isSimplicialShortExact_iff evenQuotientSimplicialSeq).mpr
      ⟨⟨isSimplicialAbelian_induced hcov, isSimplicialAbelian_induced hcov,
        (isSimplicialAbelian_iff _).mpr ⟨fun _ _ _ _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩⟩,
      ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, fun _ ↦ ⟨?_, QuotientAddGroup.mk'_surjective _, ?_⟩⟩
    · intro a b hab; change (2 : ℤ) * a = 2 * b at hab; omega
    · intro b
      dsimp only [evenQuotientSimplicialSeq]
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]; rfl
  have hb2 : ∀ z : SimplicialHomotopyGroup evenQuotientSimplicialSeq.sysB 2, z = 0 :=
    affineInvariant_higher_homotopy_eq_zero hcov haff 1
  have hb1 : ∀ z : SimplicialHomotopyGroup evenQuotientSimplicialSeq.sysB 1, z = 0 :=
    affineInvariant_higher_homotopy_eq_zero hcov haff 0
  have hprism : prismHomotopy ℤ 0 0 (MvPolynomial.X 0) = Polynomial.X := by
    have hb := (apply_barycentricCoord_simplicial ℤ 0).2.2 0 1
    have hx0 : barycentricCoord ℤ 1 1 = MvPolynomial.X 0 := rfl
    have hc0 : barycentricCoord ℤ 0 0 = 1 := by
      rw [barycentricCoord_zero, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
    rw [← hx0, hb, h1]
    dsimp only [prismSplitWeight, Fin.cases_succ]
    rw [hc0, map_one, mul_one]
  have hpath : Polynomial.X * (1 - Polynomial.X) ∈ kvPathSubgroup ℤ := by
    change (Polynomial.X * (1 - Polynomial.X) : Polynomial ℤ).eval 0 = 0
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      zero_mul]
  have hloop : (⟨Polynomial.X * (1 - Polynomial.X), hpath⟩ : kvPathSubgroup ℤ) ∈
      kvLoopSubgroup ℤ := by
    change (Polynomial.X * (1 - Polynomial.X) : Polynomial ℤ).eval 1 = 0
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      sub_self, mul_zero]
  exact ⟨hcov, haff, hshort, hb2, hb1, hprism, ⟨⟨7, trivial⟩, rfl, rfl⟩,
    affineInvariant_higher_homotopy_eq_zero hcov haff 0,
    ⟨⟨_, hpath⟩, rfl, hloop⟩, map_zero _⟩
end PaperLib.NumberTheory.Iwasawa.SimplicialHomotopyK.BarycentricSimplexHomotopy
