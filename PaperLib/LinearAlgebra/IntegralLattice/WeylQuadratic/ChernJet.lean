module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Formal Equivariant Chern Jets and Homogeneous Polynomial Evaluation

This module develops two foundational algebraic ingredients shared across Weyl-invariant degree-`2`
symmetric polynomial calculations on character lattices of split semisimple groups:

1. **Formal equivariant Chern jets (`ChernJet`)**: a commutative-ring carrier `(rank, c1, c2)`
   modeling the rank and first two Chern classes of a virtual bundle or torus representation, with
   direct sum `ChernJet.directSum` and tensor product `ChernJet.tensor` governed by the exact
   splitting-principle formulas
   `c₁(V ⊗ W) = s · c₁(V) + r · c₁(W)` and
   `c₂(V ⊗ W) = C(s, 2) · c₁(V)² + C(r, 2) · c₁(W)² + (r · s - 1) · c₁(V) · c₁(W) + s · c₂(V)`
   `+ r · c₂(W)`.
   Specializing to line bundles (`lineChernJet`), opposite-weight pairs (`pairChernJet`), and
   `n`-fold tensor products (`tensorPairChernJet`) yields
   `c₂(⨂ᵢ (e^{xᵢ} + e^{-xᵢ})) = -2^{n-1} ∑ᵢ xᵢ²` for `n ≥ 1`.
2. **Homogeneous integer polynomial evaluation lemmas**: composition of `MvPolynomial.eval` with
   `MvPolynomial.aeval` (`eval_aeval_apply`), scaling homogeneity
   `eval (c • v) q = c ^ d * eval v q` (`isHomogeneous_eval_smul`), and parity congruence
   `2 ∣ eval u q - eval v q` whenever `u ≡ v (mod 2)` (`eval_sub_eval_even_of_mod_two_eq`).

## Main declarations

* `LinearAlgebra.WeylQuadratic.eval_aeval_apply`,
  `LinearAlgebra.WeylQuadratic.isHomogeneous_eval_smul`,
  `LinearAlgebra.WeylQuadratic.eval_sub_eval_even_of_mod_two_eq`,
  `LinearAlgebra.WeylQuadratic.sum_fin_eq_of_support_pair`,
  `LinearAlgebra.WeylQuadratic.sum_fin_eq_of_support_triple`.
* `LinearAlgebra.WeylQuadratic.ChernJet`, `LinearAlgebra.WeylQuadratic.ChernJet.zero`,
  `LinearAlgebra.WeylQuadratic.ChernJet.one`, `LinearAlgebra.WeylQuadratic.ChernJet.directSum`,
  `LinearAlgebra.WeylQuadratic.ChernJet.tensor`,
  `LinearAlgebra.WeylQuadratic.ChernJet.tensor_c2_of_c1_eq_zero`,
  `LinearAlgebra.WeylQuadratic.ChernJet.directSum_comm`,
  `LinearAlgebra.WeylQuadratic.ChernJet.directSum_assoc`,
  `LinearAlgebra.WeylQuadratic.ChernJet.tensor_comm`.
* `LinearAlgebra.WeylQuadratic.lineChernJet`, `LinearAlgebra.WeylQuadratic.pairChernJet`,
  `LinearAlgebra.WeylQuadratic.tensorPairChernJet`,
  `LinearAlgebra.WeylQuadratic.tensorPairChernJet_rank`,
  `LinearAlgebra.WeylQuadratic.tensorPairChernJet_c1`,
  `LinearAlgebra.WeylQuadratic.tensorPairChernJet_c2`.
-/

@[expose] public section

namespace LinearAlgebra.WeylQuadratic

open MvPolynomial

/-! ## Homogeneous integer polynomial evaluation helpers -/

section EvalHelpers

/-- Evaluation of an `MvPolynomial.aeval` image factors through pointwise evaluation of the
substitution map. -/
theorem eval_aeval_apply {σ τ : Type*} (f : σ → MvPolynomial τ ℤ)
    (v : τ → ℤ) (q : MvPolynomial σ ℤ) :
    eval v (aeval f q) = eval (fun i ↦ eval v (f i)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X _ _ ih => simp [ih]

/-- Evaluating a homogeneous degree-`d` integer polynomial at `c • v` scales the value by
`c ^ d`. -/
theorem isHomogeneous_eval_smul {σ : Type*} {d : ℕ} {q : MvPolynomial σ ℤ}
    (hq : q.IsHomogeneous d) (c : ℤ) (v : σ → ℤ) :
    eval (fun i ↦ c * v i) q = c ^ d * eval v q := by
  rw [q.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : ∑ i ∈ m.support, m i = d := by
    simpa [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum] using
      hq (mem_support_iff.mp hm)
  simp only [eval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]; ring

/-- Integer polynomials evaluated at coordinatewise mod-`2` congruent integer tuples differ by an
even integer. -/
theorem eval_sub_eval_even_of_mod_two_eq {σ : Type*} (u v : σ → ℤ)
    (huv : ∀ i, u i % 2 = v i % 2) (q : MvPolynomial σ ℤ) :
    2 ∣ eval u q - eval v q := by
  have hcast : ((eval u q : ℤ) : ZMod 2) = ((eval v q : ℤ) : ZMod 2) := by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | mul_X _ i ih =>
      have hi : ((u i : ℤ) : ZMod 2) = ((v i : ℤ) : ZMod 2) := by
        rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
        have := huv i; omega
      simp [ih, hi]
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at hcast
  exact hcast

/-- A finite sum over `Fin n` supported on `{a, b}` (`a ≠ b`) equals `f a + f b`. -/
theorem sum_fin_eq_of_support_pair {n : ℕ} {a b : Fin n} (hab : a ≠ b) (f : Fin n → ℤ)
    (hf : ∀ i, i ≠ a → i ≠ b → f i = 0) : ∑ i : Fin n, f i = f a + f b := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin n)))
    (fun i _ hi ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
                     exact hf i hi.1 hi.2)]
  simp [hab]

/-- A finite sum over `Fin n` supported on `{a, b, c}` (pairwise distinct) equals
`f a + f b + f c`. -/
theorem sum_fin_eq_of_support_triple {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : Fin n → ℤ)
    (hf : ∀ i, i ≠ a → i ≠ b → i ≠ c → f i = 0) : ∑ i : Fin n, f i = f a + f b + f c := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b, c} : Finset (Fin n)))
    (fun i _ hi ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
                     exact hf i hi.1 hi.2.1 hi.2.2)]
  simp [hab, hac, hbc, add_assoc]

end EvalHelpers

/-! ## Formal equivariant Chern jets -/

section ChernJet

/-- A formal equivariant Chern jet `(rank, c1, c2)` over a commutative ring `R`, recording the
rank and the first two Chern classes of a virtual bundle or torus representation. -/
@[ext]
structure ChernJet (R : Type*) [CommRing R] where
  /-- The rank of the bundle or representation. -/
  rank : ℕ
  /-- The first Chern class. -/
  c1 : R
  /-- The second Chern class. -/
  c2 : R

variable {R : Type*} [CommRing R]

namespace ChernJet

/-- The trivial rank-`0` Chern jet. -/
def zero : ChernJet R := ⟨0, 0, 0⟩

/-- The trivial rank-`1` Chern jet (corresponding to the trivial line bundle). -/
def one : ChernJet R := ⟨1, 0, 0⟩

/-- Direct sum of two Chern jets, following the Whitney sum formula truncated at degree `2`. -/
def directSum (v w : ChernJet R) : ChernJet R :=
  ⟨v.rank + w.rank, v.c1 + w.c1, v.c2 + v.c1 * w.c1 + w.c2⟩

/-- Tensor product of two Chern jets, following the exact splitting-principle formulas
`c₁(V ⊗ W) = s c₁(V) + r c₁(W)` and
`c₂(V ⊗ W) = C(s, 2) c₁(V)² + C(r, 2) c₁(W)² + (r s - 1) c₁(V) c₁(W) + s c₂(V) + r c₂(W)`. -/
def tensor (v w : ChernJet R) : ChernJet R :=
  ⟨v.rank * w.rank,
   (w.rank : R) * v.c1 + (v.rank : R) * w.c1,
   ((w.rank.choose 2 : ℕ) : R) * v.c1 ^ 2 + ((v.rank.choose 2 : ℕ) : R) * w.c1 ^ 2
     + (((v.rank * w.rank : ℕ) : R) - 1) * v.c1 * w.c1
     + (w.rank : R) * v.c2 + (v.rank : R) * w.c2⟩

@[simp] theorem zero_rank : (zero (R := R)).rank = 0 := rfl

@[simp] theorem zero_c1 : (zero (R := R)).c1 = 0 := rfl

@[simp] theorem zero_c2 : (zero (R := R)).c2 = 0 := rfl

@[simp] theorem one_rank : (one (R := R)).rank = 1 := rfl

@[simp] theorem one_c1 : (one (R := R)).c1 = 0 := rfl

@[simp] theorem one_c2 : (one (R := R)).c2 = 0 := rfl

@[simp] theorem directSum_rank (v w : ChernJet R) : (v.directSum w).rank = v.rank + w.rank := rfl

@[simp] theorem directSum_c1 (v w : ChernJet R) : (v.directSum w).c1 = v.c1 + w.c1 := rfl

@[simp] theorem directSum_c2 (v w : ChernJet R) :
    (v.directSum w).c2 = v.c2 + v.c1 * w.c1 + w.c2 := rfl

@[simp] theorem tensor_rank (v w : ChernJet R) : (v.tensor w).rank = v.rank * w.rank := rfl

@[simp] theorem tensor_c1 (v w : ChernJet R) :
    (v.tensor w).c1 = (w.rank : R) * v.c1 + (v.rank : R) * w.c1 := rfl

@[simp] theorem tensor_c2 (v w : ChernJet R) :
    (v.tensor w).c2 =
      ((w.rank.choose 2 : ℕ) : R) * v.c1 ^ 2 + ((v.rank.choose 2 : ℕ) : R) * w.c1 ^ 2
      + (((v.rank * w.rank : ℕ) : R) - 1) * v.c1 * w.c1
      + (w.rank : R) * v.c2 + (v.rank : R) * w.c2 := rfl

/-- When both Chern jets have vanishing first Chern class, the second Chern class of their tensor
product simplifies to `w.rank * v.c2 + v.rank * w.c2`. -/
theorem tensor_c2_of_c1_eq_zero {v w : ChernJet R} (hv : v.c1 = 0) (hw : w.c1 = 0) :
    (v.tensor w).c2 = (w.rank : R) * v.c2 + (v.rank : R) * w.c2 := by
  simp [hv, hw]

/-- Direct sum of Chern jets is commutative. -/
theorem directSum_comm (v w : ChernJet R) : v.directSum w = w.directSum v := by
  ext <;> simp [add_comm, add_left_comm, mul_comm]

/-- Direct sum of Chern jets is associative. -/
theorem directSum_assoc (u v w : ChernJet R) :
    (u.directSum v).directSum w = u.directSum (v.directSum w) := by
  ext
  · exact Nat.add_assoc ..
  · exact add_assoc ..
  · simp only [directSum_c2, directSum_c1]; ring

/-- Tensor product of Chern jets is commutative. -/
theorem tensor_comm (v w : ChernJet R) : v.tensor w = w.tensor v := by
  ext
  · exact Nat.mul_comm ..
  · exact add_comm ..
  · simp only [tensor_c2, Nat.mul_comm]; ring

@[simp] theorem one_tensor (v : ChernJet R) : (one (R := R)).tensor v = v := by ext <;> simp

@[simp] theorem tensor_one (v : ChernJet R) : v.tensor (one (R := R)) = v := by ext <;> simp

end ChernJet

/-- The rank-`1` Chern jet of a line bundle with first Chern class `w`. -/
def lineChernJet (w : R) : ChernJet R := ⟨1, w, 0⟩

@[simp] theorem lineChernJet_rank (w : R) : (lineChernJet w).rank = 1 := rfl

@[simp] theorem lineChernJet_c1 (w : R) : (lineChernJet w).c1 = w := rfl

@[simp] theorem lineChernJet_c2 (w : R) : (lineChernJet w).c2 = 0 := rfl

/-- The rank-`2` Chern jet of an opposite-weight pair `e^w + e^{-w}`. -/
def pairChernJet (w : R) : ChernJet R := (lineChernJet w).directSum (lineChernJet (-w))

@[simp] theorem pairChernJet_rank (w : R) : (pairChernJet w).rank = 2 := rfl

@[simp] theorem pairChernJet_c1 (w : R) : (pairChernJet w).c1 = 0 := by simp [pairChernJet]

@[simp] theorem pairChernJet_c2 (w : R) : (pairChernJet w).c2 = -(w ^ 2) := by
  simp only [pairChernJet, ChernJet.directSum_c2, lineChernJet_c2, lineChernJet_c1]; ring

/-- The rank-`2ⁿ` Chern jet of the tensor product `⨂_{i : Fin n} (e^{x i} + e^{-x i})`. -/
def tensorPairChernJet : ∀ {n : ℕ}, (Fin n → R) → ChernJet R
  | 0, _ => ChernJet.one
  | _ + 1, x => (tensorPairChernJet (fun i ↦ x i.castSucc)).tensor (pairChernJet (x (Fin.last _)))

@[simp] theorem tensorPairChernJet_zero (x : Fin 0 → R) : tensorPairChernJet x = ChernJet.one := rfl

@[simp] theorem tensorPairChernJet_succ {n : ℕ} (x : Fin (n + 1) → R) :
    tensorPairChernJet x =
      (tensorPairChernJet (fun i ↦ x i.castSucc)).tensor (pairChernJet (x (Fin.last n))) := rfl

/-- The rank of `tensorPairChernJet x` is `2ⁿ`. -/
@[simp]
theorem tensorPairChernJet_rank : ∀ {n : ℕ} (x : Fin n → R), (tensorPairChernJet x).rank = 2 ^ n
  | 0, _ => rfl
  | n + 1, x => by
    rw [tensorPairChernJet_succ, ChernJet.tensor_rank, pairChernJet_rank,
      tensorPairChernJet_rank, pow_succ]

/-- The first Chern class of `tensorPairChernJet x` vanishes. -/
@[simp]
theorem tensorPairChernJet_c1 : ∀ {n : ℕ} (x : Fin n → R), (tensorPairChernJet x).c1 = 0
  | 0, _ => rfl
  | n + 1, x => by
    rw [tensorPairChernJet_succ, ChernJet.tensor_c1, tensorPairChernJet_c1, pairChernJet_c1]
    simp

/-- For `n ≥ 1`, the second Chern class of the tensor product of `n` opposite-weight pairs
`⨂ᵢ (e^{xᵢ} + e^{-xᵢ})` equals `-2^{n-1} ∑ᵢ xᵢ²`. -/
theorem tensorPairChernJet_c2 {n : ℕ} (hn : 1 ≤ n) (x : Fin n → R) :
    (tensorPairChernJet x).c2 = -((2 ^ (n - 1) : ℕ) : R) * ∑ i : Fin n, x i ^ 2 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [tensorPairChernJet_succ, tensorPairChernJet_zero, ChernJet.one_tensor, pairChernJet_c2,
        Fin.sum_univ_one]; simp
    | succ k =>
      rw [tensorPairChernJet_succ,
        ChernJet.tensor_c2_of_c1_eq_zero (tensorPairChernJet_c1 _) (pairChernJet_c1 _),
        pairChernJet_rank, pairChernJet_c2, tensorPairChernJet_rank,
        ih (Nat.succ_le_succ (Nat.zero_le k)) (fun i ↦ x i.castSucc),
        Fin.sum_univ_castSucc (n := k + 1)]
      simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_mul, Nat.cast_ofNat]; ring

/-- Concrete non-vacuity witness on `ℤ`: `pairChernJet (2 : ℤ)` has nonvanishing second Chern
class `-4`, while `lineChernJet (2 : ℤ)` has vanishing second Chern class `0`. -/
theorem pairChernJet_two_int_c2_ne_zero : (pairChernJet (2 : ℤ)).c2 ≠ 0 := by
  rw [pairChernJet_c2]; decide

end ChernJet

end LinearAlgebra.WeylQuadratic
