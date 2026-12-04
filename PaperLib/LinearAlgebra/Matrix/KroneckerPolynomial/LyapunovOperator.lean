module

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.Matrix.KroneckerPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Kronecker Lyapunov Operators, Leibniz Trajectory Derivatives, and Hurwitz Invertibility

This module develops the $k$-way Kronecker Lyapunov matrix operator $\mathcal{L}_k(A)$ and the
recursive Kronecker sum operator $\mathcal{S}_k(A)$ on top of
`PaperLib.LinearAlgebra.Matrix.KroneckerPolynomial.Basic`, `PaperLib.Analysis.ODE.Observability`,
and `PaperLib.Analysis.ODE.RouthHurwitz`:

1. **Multi-index insertion and mode equivalence (`PaperLib.Matrix.succAboveFin`,
   `PaperLib.Matrix.insertNthFin`, `PaperLib.Matrix.kronLyapunovModeEquiv`)**:
   order-preserving mode deletion/insertion on `Fin k` and the bijection
   `(Fin (k - 1) → Fin p) × Fin q ≃ Fin (p ^ (k - 1) * q)`.
2. **The $k$-way Kronecker Lyapunov operator (`PaperLib.Matrix.kronLyapunovTerm`,
   `PaperLib.Matrix.kronLyapunovOp`, `PaperLib.Matrix.kronLyapunovOpSquare`)**:
   explicit matrix representations of the $i$-th directional Kronecker action and their sum
   $\mathcal{L}_k(A) = \sum_{i=0}^{k-1} \mathcal{L}_{k,i}(A) \in R^{p^k \times p^{k-1} q}$,
   linearity in $A$, vanishing at degree $0$, and square specialization
   $\mathcal{L}_k^{\mathrm{sq}}(A) \in R^{n^k \times n^k}$ for $1 \le k$.
3. **Action on Kronecker powers, Leibniz directional derivative, and trajectory differentiation**:
   $\mathcal{L}_{k,i}(A)\,(x^{\otimes (k-1)} \otimes y) = \bigotimes_{j=0}^{k-1} a^{(i)}_j$,
   symmetric coefficient simplification
   $\langle v, \mathcal{L}_k^{\mathrm{sq}}(A) x^{\otimes k} \rangle =
   k \langle v, (A x) \otimes x^{\otimes (k-1)} \rangle$ for symmetric $v$, and real `HasDerivAt`
   differentiation $\frac{\mathrm{d}}{\mathrm{d}t}\langle v, x(t)^{\otimes k} \rangle$.
4. **Kronecker-vec transpose reshaping and mode-permutation equivalence**:
   explicit vectorization formulas for $\mathcal{L}_{i,0}(F)^{\mathsf{T}} v$ in terms of
   $\mathrm{vec}(V^{\mathsf{T}} F)$, mode permutation reduction for general modes
   $m \in \mathrm{Fin}\, i$, and $i$-fold collapse for symmetric coefficient vectors $v$.
5. **Recursive Kronecker-sum decomposition, similarity, triangularization, and Hurwitz stability**:
   the recursive Kronecker sum $\mathcal{S}_k(A) = \sum_{i=0}^{k-1} I_{n^i} \otimes A \otimes
   I_{n^{k-1-i}}$, agreement with $\mathcal{L}_k^{\mathrm{sq}}(A)$ on $x^{\otimes k}$, similarity
   $(P^{\otimes k})^{-1} \mathcal{S}_k(A) P^{\otimes k} = \mathcal{S}_k(P^{-1} A P)$, preservation
   of upper triangularity, preservation of `Matrix.IsHurwitzStable` under Kronecker sums and
   $\mathcal{S}_k(A)$ for $1 \le k$, and consequent invertibility (`IsUnit`) and `mulVec`
   bijectivity over `ℝ`.

## Main declarations

* `PaperLib.Matrix.succAboveFin`, `PaperLib.Matrix.insertNthFin`,
  `PaperLib.Matrix.kronLyapunovModeEquiv`, `PaperLib.Matrix.kronLyapunovTerm`,
  `PaperLib.Matrix.kronLyapunovOp`, `PaperLib.Matrix.kronLyapunovOpSquare`.
* `PaperLib.Matrix.kronLyapunovOp_zero_deg`, `PaperLib.Matrix.kronLyapunovOp_zero_mat`,
  `PaperLib.Matrix.kronLyapunovOp_add`, `PaperLib.Matrix.kronLyapunovOp_sub`,
  `PaperLib.Matrix.kronLyapunovOp_smul`, `PaperLib.Matrix.kronLyapunovOp_neg`,
  `PaperLib.Matrix.kronLyapunovTerm_last_one_eq_one`,
  `PaperLib.Matrix.kronLyapunovOpSquare_one_mulVec_kronPowVec`.
* `PaperLib.Matrix.kronLyapunovTerm_mulVec_kronVecProd`,
  `PaperLib.Matrix.kronLyapunovOp_mulVec_kronVecProd`,
  `PaperLib.Matrix.kronLyapunovOpSquare_mulVec_kronPowVec`,
  `PaperLib.Matrix.dotProduct_kronLyapunovOp_mulVec_kronPowVec`,
  `PaperLib.Matrix.dotProduct_kronLyapunovOp_mulVec_kronPowVec_of_isSymmKronVec`,
  `PaperLib.Matrix.hasDerivAt_kronPowVec`, `PaperLib.Matrix.hasDerivAt_dotProduct_kronPowVec`,
  `PaperLib.Matrix.hasDerivAt_dotProduct_kronPowVec_of_isSymmKronVec`.
* `PaperLib.Matrix.transpose_kronLyapunovTerm_zero_mulVec`,
  `PaperLib.Matrix.transpose_kronLyapunovTerm_zero_mulVec_of_isSymmKronVec`,
  `PaperLib.Matrix.cycleToZeroPerm`, `PaperLib.Matrix.transpose_kronLyapunovTerm_mulVec_eq_perm`,
  `PaperLib.Matrix.transpose_kronLyapunovTerm_mulVec_of_isSymmKronVec`,
  `PaperLib.Matrix.transpose_kronLyapunovOp_mulVec_of_isSymmKronVec`.
* `PaperLib.Matrix.kronSumOp`, `PaperLib.Matrix.kronSumOp_succ`,
  `PaperLib.Matrix.kronSumOp_mulVec_kronPowVec`,
  `PaperLib.Matrix.kronSumOp_mulVec_kronPowVec_eq_kronLyapunovOpSquare`,
  `PaperLib.Matrix.kronSumOp_conj`, `PaperLib.Matrix.kronSumOp_isUpperTriangular`,
  `PaperLib.Matrix.isHurwitzStable_kronReindex_one_add_one_kronReindex`,
  `PaperLib.Matrix.IsHurwitzStable.kronSumOp`, `PaperLib.Matrix.IsHurwitzStable.isUnit_kronSumOp`,
  `PaperLib.Matrix.IsHurwitzStable.mulVec_bijective_kronSumOp`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix
open scoped Kronecker BigOperators

/-! ### 1. Multi-Index Insertion, Mode Equivalence, and Kronecker Lyapunov Operator -/

section KroneckerLyapunovDefs

/-- Order-preserving embedding `Fin (k - 1) → Fin k` omitting `i : Fin k`. -/
def succAboveFin {k : ℕ} (i : Fin k) (j : Fin (k - 1)) : Fin k :=
  Fin.cast (Nat.sub_add_cancel i.pos)
    ((Fin.cast (Nat.sub_add_cancel i.pos).symm i).succAbove j)

theorem succAboveFin_ne {k : ℕ} (i : Fin k) (j : Fin (k - 1)) :
    succAboveFin i j ≠ i := by
  intro h
  have h' := congr_arg (Fin.cast (Nat.sub_add_cancel i.pos).symm) h
  simp only [succAboveFin, Fin.cast_cast, Fin.cast_eq_self] at h'
  exact Fin.succAbove_ne _ j h'

theorem succAboveFin_injective {k : ℕ} (i : Fin k) :
    Function.Injective (succAboveFin i) := by
  intro j₁ j₂ h
  have h' := congr_arg (Fin.cast (Nat.sub_add_cancel i.pos).symm) h
  simp only [succAboveFin, Fin.cast_cast, Fin.cast_eq_self] at h'
  exact Fin.succAbove_right_injective h'

theorem exists_succAboveFin_of_ne {k : ℕ} {i t : Fin k} (ht : t ≠ i) :
    ∃ j : Fin (k - 1), succAboveFin i j = t := by
  let i' : Fin ((k - 1) + 1) := Fin.cast (Nat.sub_add_cancel i.pos).symm i
  let t' : Fin ((k - 1) + 1) := Fin.cast (Nat.sub_add_cancel i.pos).symm t
  have ht' : t' ≠ i' := fun h ↦
    ht (Fin.ext (congr_arg (Fin.val : Fin ((k - 1) + 1) → ℕ) h))
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq ht'
  exact ⟨j, Fin.ext (congr_arg (Fin.val : Fin ((k - 1) + 1) → ℕ) hj)⟩

/-- Insert `v : α` at mode `i : Fin k` into a `(k - 1)`-tuple `u : Fin (k - 1) → α`. -/
def insertNthFin {k : ℕ} {α : Type*} (i : Fin k) (v : α) (u : Fin (k - 1) → α) : Fin k → α :=
  fun t ↦
    (Fin.insertNth (α := fun _ ↦ α) (Fin.cast (Nat.sub_add_cancel i.pos).symm i) v u)
      (Fin.cast (Nat.sub_add_cancel i.pos).symm t)

@[simp, grind =]
theorem insertNthFin_apply_same {k : ℕ} {α : Type*} (i : Fin k) (v : α) (u : Fin (k - 1) → α) :
    insertNthFin i v u i = v := by
  simp [insertNthFin]

@[simp, grind =]
theorem insertNthFin_apply_succAboveFin {k : ℕ} {α : Type*} (i : Fin k) (v : α)
    (u : Fin (k - 1) → α) (j : Fin (k - 1)) :
    insertNthFin i v u (succAboveFin i j) = u j := by
  simp [insertNthFin, succAboveFin]

theorem insertNthFin_succ_eq {m : ℕ} {α : Type*} (i : Fin (m + 1)) (v : α) (u : Fin m → α) :
    insertNthFin i v u = i.insertNth v u := by
  ext t
  simp [insertNthFin]

theorem insertNthFin_zero_succ_eq {m : ℕ} {α : Type*} (v : α) (u : Fin m → α) :
    insertNthFin (0 : Fin (m + 1)) v u = Fin.cons v u := by
  ext t
  refine Fin.cases ?_ (fun j ↦ ?_) t <;> simp [insertNthFin]

/-- Canonical equivalence `(Fin (k - 1) → Fin p) × Fin q ≃ Fin (p ^ (k - 1) * q)` pairing a
`(k - 1)`-multi-index in `Fin p` with an input mode index in `Fin q`. -/
def kronLyapunovModeEquiv (p q k : ℕ) :
    (Fin (k - 1) → Fin p) × Fin q ≃ Fin (p ^ (k - 1) * q) :=
  ((powFinEquiv p (k - 1)).prodCongr (Equiv.refl (Fin q))).trans finProdFinEquiv

theorem kronLyapunovModeEquiv_def (p q k : ℕ) :
    kronLyapunovModeEquiv p q k =
      ((powFinEquiv p (k - 1)).prodCongr (Equiv.refl (Fin q))).trans finProdFinEquiv := by rfl

@[simp, grind =]
theorem kronLyapunovModeEquiv_apply (p q k : ℕ) (β : Fin (k - 1) → Fin p) (c : Fin q) :
    kronLyapunovModeEquiv p q k (β, c) = finProdFinEquiv (powFinEquiv p (k - 1) β, c) := by rfl

@[simp, grind =]
theorem kronLyapunovModeEquiv_symm_apply (p q k : ℕ) (s : Fin (p ^ (k - 1) * q)) :
    (kronLyapunovModeEquiv p q k).symm s =
      ((powFinEquiv p (k - 1)).symm (finProdFinEquiv.symm s).1,
        (finProdFinEquiv.symm s).2) := by rfl

/-- The `i`-th directional Kronecker term `kronLyapunovTerm A k i` of size
`p ^ k × (p ^ (k - 1) * q)` acting by `A` on mode `i : Fin k` and the identity on all other
`k - 1` modes. -/
def kronLyapunovTerm {p q : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin p) (Fin q) R) (k : ℕ) (i : Fin k) :
    Matrix (Fin (p ^ k)) (Fin (p ^ (k - 1) * q)) R :=
  Matrix.of fun r s ↦
    let α := (powFinEquiv p k).symm r
    let bc := (kronLyapunovModeEquiv p q k).symm s
    (if ∀ j : Fin (k - 1), α (succAboveFin i j) = bc.1 j then (1 : R) else 0) * A (α i) bc.2

theorem kronLyapunovTerm_def {p q : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin p) (Fin q) R) (k : ℕ) (i : Fin k) :
    kronLyapunovTerm A k i =
      Matrix.of fun r s ↦
        let α := (powFinEquiv p k).symm r
        let bc := (kronLyapunovModeEquiv p q k).symm s
        (if ∀ j : Fin (k - 1), α (succAboveFin i j) = bc.1 j then (1 : R) else 0) *
          A (α i) bc.2 := by rfl

@[grind =]
theorem kronLyapunovTerm_apply {p q : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin p) (Fin q) R) (k : ℕ) (i : Fin k)
    (r : Fin (p ^ k)) (s : Fin (p ^ (k - 1) * q)) :
    kronLyapunovTerm A k i r s =
      (if ∀ j : Fin (k - 1),
          (powFinEquiv p k).symm r (succAboveFin i j) = ((kronLyapunovModeEquiv p q k).symm s).1 j
        then (1 : R) else 0) *
        A ((powFinEquiv p k).symm r i) ((kronLyapunovModeEquiv p q k).symm s).2 := by rfl

theorem kronLyapunovTerm_powFinEquiv {p q : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin p) (Fin q) R) (k : ℕ) (i : Fin k)
    (α : Fin k → Fin p) (β : Fin (k - 1) → Fin p) (c : Fin q) :
    kronLyapunovTerm A k i (powFinEquiv p k α) (kronLyapunovModeEquiv p q k (β, c)) =
      (if ∀ j : Fin (k - 1), α (succAboveFin i j) = β j then (1 : R) else 0) * A (α i) c := by
  simp [kronLyapunovTerm_apply]

/-- The `$k$-way Kronecker Lyapunov matrix operator`
`kronLyapunovOp A k = ∑ i : Fin k, kronLyapunovTerm A k i` of size `p ^ k × (p ^ (k - 1) * q)`. -/
def kronLyapunovOp {p q : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin p) (Fin q) R) (k : ℕ) :
    Matrix (Fin (p ^ k)) (Fin (p ^ (k - 1) * q)) R :=
  ∑ i : Fin k, kronLyapunovTerm A k i

theorem kronLyapunovOp_def {p q : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin p) (Fin q) R) (k : ℕ) :
    kronLyapunovOp A k = ∑ i : Fin k, kronLyapunovTerm A k i := by rfl

/-- Dimension identity `n ^ (k - 1) * n = n ^ k` for `1 ≤ k`. -/
theorem kronSquareColEq (n k : ℕ) (hk : 1 ≤ k) : n ^ (k - 1) * n = n ^ k :=
  (Nat.pow_succ n (k - 1)).symm.trans (congrArg (n ^ ·) (Nat.sub_add_cancel hk))

/-- Square `n ^ k × n ^ k` specialization of `kronLyapunovOp A k` for `A : Matrix (Fin n) (Fin n) R`
and `hk : 1 ≤ k`. -/
def kronLyapunovOpSquare {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (k : ℕ) (hk : 1 ≤ k) :
    Matrix (Fin (n ^ k)) (Fin (n ^ k)) R :=
  Matrix.reindex (Equiv.refl (Fin (n ^ k))) (finCongr (kronSquareColEq n k hk))
    (kronLyapunovOp A k)

theorem kronLyapunovOpSquare_def {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (k : ℕ) (hk : 1 ≤ k) :
    kronLyapunovOpSquare A k hk =
      Matrix.reindex (Equiv.refl (Fin (n ^ k))) (finCongr (kronSquareColEq n k hk))
        (kronLyapunovOp A k) := by rfl

@[simp, grind =]
theorem kronLyapunovOp_zero_deg {p q : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin p) (Fin q) R) :
    kronLyapunovOp A 0 = 0 := by
  ext r s
  simp [kronLyapunovOp_def]

@[simp, grind =]
theorem kronLyapunovOp_zero_mat {p q : ℕ} {R : Type*} [Semiring R] (k : ℕ) :
    kronLyapunovOp (0 : Matrix (Fin p) (Fin q) R) k = 0 := by
  ext r s
  simp [kronLyapunovOp_def, Matrix.sum_apply, kronLyapunovTerm_apply]

theorem kronLyapunovOp_add {p q : ℕ} {R : Type*} [Semiring R]
    (A B : Matrix (Fin p) (Fin q) R) (k : ℕ) :
    kronLyapunovOp (A + B) k = kronLyapunovOp A k + kronLyapunovOp B k := by
  ext r s
  simp only [kronLyapunovOp_def, Matrix.sum_apply, kronLyapunovTerm_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

theorem kronLyapunovOp_sub {p q : ℕ} {R : Type*} [Ring R]
    (A B : Matrix (Fin p) (Fin q) R) (k : ℕ) :
    kronLyapunovOp (A - B) k = kronLyapunovOp A k - kronLyapunovOp B k := by
  ext r s
  simp only [kronLyapunovOp_def, Matrix.sum_apply, kronLyapunovTerm_apply, Matrix.sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

theorem kronLyapunovOp_smul {p q : ℕ} {R : Type*} [CommSemiring R]
    (c : R) (A : Matrix (Fin p) (Fin q) R) (k : ℕ) :
    kronLyapunovOp (c • A) k = c • kronLyapunovOp A k := by
  ext r s
  simp only [kronLyapunovOp_def, Matrix.sum_apply, kronLyapunovTerm_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem kronLyapunovOp_neg {p q : ℕ} {R : Type*} [Ring R]
    (A : Matrix (Fin p) (Fin q) R) (k : ℕ) :
    kronLyapunovOp (-A) k = -kronLyapunovOp A k := by
  ext r s
  simp [kronLyapunovOp_def, Matrix.sum_apply, kronLyapunovTerm_apply]

/-- Reindexing the last-mode identity term `kronLyapunovTerm 1 k ⟨k - 1, _⟩` to `n ^ k × n ^ k`
yields the identity matrix `1`. -/
theorem kronLyapunovTerm_last_one_eq_one {n k : ℕ} {R : Type*} [Semiring R] (hk : 1 ≤ k) :
    Matrix.reindex (Equiv.refl (Fin (n ^ k))) (finCongr (kronSquareColEq n k hk))
      (kronLyapunovTerm (1 : Matrix (Fin n) (Fin n) R) k ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) =
      1 := by
  ext r s
  obtain ⟨α, rfl⟩ := (powFinEquiv n k).surjective r
  obtain ⟨γ, rfl⟩ := (powFinEquiv n k).surjective s
  let ilast : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  have hcol : (finCongr (kronSquareColEq n k hk)).symm (powFinEquiv n k γ) =
      kronLyapunovModeEquiv n n k
        (fun j : Fin (k - 1) ↦ γ (succAboveFin ilast j), γ ilast) := by
    ext
    simp only [kronLyapunovModeEquiv_apply, finCongr_symm, finCongr_apply, Fin.val_cast,
      finProdFinEquiv_apply_val]
    have hγ : powFinEquiv n k γ =
        Fin.cast (congrArg (n ^ ·) (Nat.sub_add_cancel hk))
          (powFinEquiv n ((k - 1) + 1) (γ ∘ Fin.cast (Nat.sub_add_cancel hk))) := by
      ext
      simp only [Fin.val_cast]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
      rfl
    rw [hγ, Fin.val_cast, powFinEquiv_succ_apply, Fin.val_cast, finProdFinEquiv_apply_val]
    have h1 : (fun j : Fin (k - 1) ↦ (γ ∘ Fin.cast (Nat.sub_add_cancel hk)) j.castSucc) =
        fun j : Fin (k - 1) ↦ γ (succAboveFin ilast j) := by
      funext j
      simp only [Function.comp_apply, succAboveFin, ilast]
      congr 1
      ext
      simp only [Fin.val_cast, Fin.val_castSucc]
      rw [Fin.succAbove_of_castSucc_lt _ _ j.isLt]
      rfl
    have h2 : (γ ∘ Fin.cast (Nat.sub_add_cancel hk)) (Fin.last (k - 1)) = γ ilast := rfl
    rw [h1, h2]
  dsimp only [ilast] at hcol
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, hcol,
    kronLyapunovTerm_powFinEquiv, Matrix.one_apply]
  by_cases hαγ : α = γ
  · subst hαγ
    simp
  · have hnot : ¬ ((∀ j : Fin (k - 1),
        α (succAboveFin ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ j) =
          γ (succAboveFin ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ j)) ∧
        α ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = γ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) := by
      rintro ⟨hall, hlast⟩
      apply hαγ
      funext t
      by_cases ht : t = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
      · subst ht; exact hlast
      · obtain ⟨j, rfl⟩ := exists_succAboveFin_of_ne ht
        exact hall j
    change _ = (1 : Matrix (Fin (n ^ k)) (Fin (n ^ k)) R) _ _
    rw [Matrix.one_apply_ne ((powFinEquiv n k).injective.ne hαγ)]
    by_cases hlast :
        α ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = γ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
    · have hnot_all : ¬ ∀ j : Fin (k - 1),
          α (succAboveFin ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ j) =
            γ (succAboveFin ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ j) :=
        fun hall ↦ hnot ⟨hall, hlast⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_all), zero_mul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlast), mul_zero]

end KroneckerLyapunovDefs

/-! ### 2. Action on Kronecker Powers, Leibniz Formula, and Trajectory Derivatives -/

section KroneckerLyapunovLeibniz

/-- **Directional Kronecker action**: `kronLyapunovTerm A k i` maps
`kronVecProd (kronPowVec x (k - 1)) y` to
`iteratedKron k (insertNthFin i (A *ᵥ y) (fun _ ↦ x))`. -/
theorem kronLyapunovTerm_mulVec_kronVecProd {p q : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin p) (Fin q) R) (k : ℕ) (i : Fin k) (x : Fin p → R) (y : Fin q → R) :
    kronLyapunovTerm A k i *ᵥ kronVecProd (kronPowVec x (k - 1)) y =
      iteratedKron k (insertNthFin i (A *ᵥ y) (fun _ ↦ x)) := by
  ext r
  obtain ⟨α, rfl⟩ := (powFinEquiv p k).surjective r
  rw [mulVec, dotProduct, ← (kronLyapunovModeEquiv p q k).sum_comp, Fintype.sum_prod_type]
  simp only [kronLyapunovModeEquiv_apply, kronVecProd_pair, kronPowVec_powFinEquiv,
    iteratedKron_powFinEquiv]
  let β₀ : Fin (k - 1) → Fin p := fun j ↦ α (succAboveFin i j)
  rw [Finset.sum_eq_single β₀]
  · have hprod : (∏ j : Fin (k - 1), x (α (succAboveFin i j))) * (A *ᵥ y) (α i) =
        ∏ t : Fin k, insertNthFin i (A *ᵥ y) (fun _ ↦ x) t (α t) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), insertNthFin_apply_same,
        mul_comm]
      congr 1
      refine Finset.prod_bij (fun j _ ↦ succAboveFin i j)
        (fun j _ ↦ Finset.mem_erase.mpr ⟨succAboveFin_ne i j, Finset.mem_univ _⟩)
        (fun j₁ _ j₂ _ h ↦ succAboveFin_injective i h)
        (fun t ht ↦ ?_)
        (fun j _ ↦ by rw [insertNthFin_apply_succAboveFin])
      obtain ⟨j, rfl⟩ := exists_succAboveFin_of_ne (Finset.mem_erase.mp ht).1
      exact ⟨j, Finset.mem_univ j, rfl⟩
    rw [← hprod, mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hterm : kronLyapunovTerm A k i (powFinEquiv p k α)
        (finProdFinEquiv (powFinEquiv p (k - 1) β₀, c)) = A (α i) c := by
      rw [← kronLyapunovModeEquiv_apply, kronLyapunovTerm_powFinEquiv]
      simp [β₀]
    rw [hterm]
    dsimp only [β₀]
    ring
  · intro β _ hβ
    have hnot : ¬ ∀ j : Fin (k - 1), α (succAboveFin i j) = β j := fun hall ↦
      hβ (funext fun j ↦ (hall j).symm)
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hterm : kronLyapunovTerm A k i (powFinEquiv p k α)
        (finProdFinEquiv (powFinEquiv p (k - 1) β, c)) = 0 := by
      rw [← kronLyapunovModeEquiv_apply, kronLyapunovTerm_powFinEquiv]
      simp [hnot]
    rw [hterm, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ β₀) hmem

/-- **Leibniz Kronecker expansion**: `kronLyapunovOp A k *ᵥ kronVecProd (kronPowVec x (k - 1)) y`
equals the sum over all modes `i : Fin k` of
`iteratedKron k (insertNthFin i (A *ᵥ y) (fun _ ↦ x))`. -/
theorem kronLyapunovOp_mulVec_kronVecProd {p q : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin p) (Fin q) R) (k : ℕ) (x : Fin p → R) (y : Fin q → R) :
    kronLyapunovOp A k *ᵥ kronVecProd (kronPowVec x (k - 1)) y =
      ∑ i : Fin k, iteratedKron k (insertNthFin i (A *ᵥ y) (fun _ ↦ x)) := by
  rw [kronLyapunovOp_def, sum_mulVec]
  exact Finset.sum_congr rfl fun i _ ↦ kronLyapunovTerm_mulVec_kronVecProd A k i x y

/-- Square specialization of `kronLyapunovOp_mulVec_kronVecProd` acting directly on
`kronPowVec x k`. -/
theorem kronLyapunovOpSquare_mulVec_kronPowVec {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (k : ℕ) (hk : 1 ≤ k) (x : Fin n → R) :
    kronLyapunovOpSquare A k hk *ᵥ kronPowVec x k =
      ∑ i : Fin k, iteratedKron k (insertNthFin i (A *ᵥ x) (fun _ ↦ x)) := by
  rw [kronLyapunovOpSquare_def, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv,
    Equiv.refl_symm, Equiv.symm_symm, Equiv.coe_refl, Function.comp_id]
  have hvec : kronPowVec x k ∘ finCongr (kronSquareColEq n k hk) =
      kronVecProd (kronPowVec x (k - 1)) x := by
    ext s
    obtain ⟨⟨β, c⟩, rfl⟩ := (kronLyapunovModeEquiv n n k).surjective s
    rw [Function.comp_apply, kronLyapunovModeEquiv_apply, kronVecProd_pair, kronPowVec_powFinEquiv]
    have hcast : finCongr (kronSquareColEq n k hk) (finProdFinEquiv (powFinEquiv n (k - 1) β, c)) =
        powFinEquiv n k (insertNthFin ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ c β) := by
      ext
      simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
      have hsucc : powFinEquiv n k (insertNthFin ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ c β) =
          Fin.cast (congrArg (n ^ ·) (Nat.sub_add_cancel hk))
            (powFinEquiv n ((k - 1) + 1)
              (insertNthFin ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ c β ∘
                Fin.cast (Nat.sub_add_cancel hk))) := by
        ext
        simp only [Fin.val_cast]
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
        rfl
      rw [hsucc, Fin.val_cast, powFinEquiv_succ_apply, Fin.val_cast, finProdFinEquiv_apply_val]
      have h1 : (fun j : Fin (k - 1) ↦
          (insertNthFin ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ c β ∘
            Fin.cast (Nat.sub_add_cancel hk)) j.castSucc) = β := by
        funext j
        simp only [Function.comp_apply]
        have hsub : succAboveFin (⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : Fin k) j =
            Fin.cast (Nat.sub_add_cancel hk) j.castSucc := by
          ext
          simp only [succAboveFin, Fin.val_cast, Fin.val_castSucc]
          rw [Fin.succAbove_of_castSucc_lt _ _ j.isLt]
          rfl
        rw [← hsub, insertNthFin_apply_succAboveFin]
      have h2 : (insertNthFin ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ c β ∘
          Fin.cast (Nat.sub_add_cancel hk)) (Fin.last (k - 1)) = c := by
        simp only [Function.comp_apply]
        have hlast : (⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : Fin k) =
            Fin.cast (Nat.sub_add_cancel hk) (Fin.last (k - 1)) := by ext; simp
        rw [← hlast, insertNthFin_apply_same]
      rw [h1, h2]
    rw [hcast, kronPowVec_powFinEquiv]
    symm
    let ilast : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ilast),
      insertNthFin_apply_same, mul_comm]
    congr 1
    refine Finset.prod_bij
      (fun j _ ↦ succAboveFin ilast j)
      (fun j _ ↦ Finset.mem_erase.mpr ⟨succAboveFin_ne ilast j, Finset.mem_univ _⟩)
      (fun j₁ _ j₂ _ h ↦ succAboveFin_injective ilast h)
      (fun t ht ↦ ?_)
      (fun j _ ↦ by rw [insertNthFin_apply_succAboveFin])
    obtain ⟨j, rfl⟩ := exists_succAboveFin_of_ne (Finset.mem_erase.mp ht).1
    exact ⟨j, Finset.mem_univ j, rfl⟩
  rw [hvec]
  exact kronLyapunovOp_mulVec_kronVecProd A k x x

/-- For `A = 1` and `1 ≤ k`,
`kronLyapunovOpSquare 1 k hk *ᵥ kronPowVec x k = (k : R) • kronPowVec x k`. -/
theorem kronLyapunovOpSquare_one_mulVec_kronPowVec {n : ℕ} {R : Type*} [CommSemiring R]
    (k : ℕ) (hk : 1 ≤ k) (x : Fin n → R) :
    kronLyapunovOpSquare (1 : Matrix (Fin n) (Fin n) R) k hk *ᵥ kronPowVec x k =
      (k : R) • kronPowVec x k := by
  rw [kronLyapunovOpSquare_mulVec_kronPowVec, Matrix.one_mulVec]
  have hterm : ∀ i : Fin k, iteratedKron k (insertNthFin i x (fun _ ↦ x)) = kronPowVec x k := by
    intro i
    have hins : insertNthFin i x (fun _ ↦ x) = fun _ : Fin k ↦ x := by
      ext t
      by_cases ht : t = i
      · subst ht; simp
      · obtain ⟨j, rfl⟩ := exists_succAboveFin_of_ne ht
        simp
    rw [hins, iteratedKron_const]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ext p
  simp [smul_eq_mul]

/-- Pairing `kronLyapunovOpSquare A k hk *ᵥ kronPowVec x k` with `v : Fin (n ^ k) → R`. -/
theorem dotProduct_kronLyapunovOp_mulVec_kronPowVec {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (k : ℕ) (hk : 1 ≤ k)
    (v : Fin (n ^ k) → R) (x : Fin n → R) :
    v ⬝ᵥ (kronLyapunovOpSquare A k hk *ᵥ kronPowVec x k) =
      ∑ i : Fin k, v ⬝ᵥ iteratedKron k (insertNthFin i (A *ᵥ x) (fun _ ↦ x)) := by
  rw [kronLyapunovOpSquare_mulVec_kronPowVec, dotProduct_sum]

/-- Transposition swapping mode `0` and mode `i` on `Fin k`. -/
def modeZeroPerm {k : ℕ} (i : Fin k) : Equiv.Perm (Fin k) :=
  Equiv.swap ⟨0, i.pos⟩ i

theorem insertNthFin_eq_insertNthFin_zero_comp {k : ℕ} {α : Type*}
    (i : Fin k) (w x : α) :
    insertNthFin i w (fun _ ↦ x) =
      (insertNthFin ⟨0, i.pos⟩ w (fun _ ↦ x)) ∘ ⇑(modeZeroPerm i) := by
  ext t
  simp only [Function.comp_apply, modeZeroPerm]
  by_cases ht0 : t = ⟨0, i.pos⟩
  · subst ht0
    conv_rhs => rw [Equiv.swap_apply_left]
    by_cases hi0 : (⟨0, i.pos⟩ : Fin k) = i
    · rw [hi0, insertNthFin_apply_same]
    · obtain ⟨j₁, hj₁⟩ := exists_succAboveFin_of_ne hi0
      obtain ⟨j₂, hj₂⟩ := exists_succAboveFin_of_ne (Ne.symm hi0)
      conv_lhs => rw [← hj₁, insertNthFin_apply_succAboveFin]
      conv_rhs => rw [← hj₂, insertNthFin_apply_succAboveFin]
  · by_cases hti : t = i
    · subst hti
      rw [Equiv.swap_apply_right, insertNthFin_apply_same, insertNthFin_apply_same]
    · rw [Equiv.swap_apply_of_ne_of_ne ht0 hti]
      obtain ⟨j₁, hj₁⟩ := exists_succAboveFin_of_ne hti
      obtain ⟨j₂, hj₂⟩ := exists_succAboveFin_of_ne ht0
      conv_lhs => rw [← hj₁, insertNthFin_apply_succAboveFin]
      conv_rhs => rw [← hj₂, insertNthFin_apply_succAboveFin]

/-- **Symmetric Kronecker simplification**: when `IsSymmKronVec n k v` and `1 ≤ k`, every term in
the $k$-way Leibniz expansion collapses to
`v ⬝ᵥ iteratedKron k (insertNthFin ⟨0, hk⟩ (A *ᵥ x) (fun _ ↦ x))`, giving a factor of `k`. -/
theorem dotProduct_kronLyapunovOp_mulVec_kronPowVec_of_isSymmKronVec {n : ℕ} {R : Type*}
    [CommSemiring R] {k : ℕ} (hk : 1 ≤ k) {v : Fin (n ^ k) → R} (hv : IsSymmKronVec n k v)
    (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    v ⬝ᵥ (kronLyapunovOpSquare A k hk *ᵥ kronPowVec x k) =
      (k : R) * (v ⬝ᵥ iteratedKron k (insertNthFin ⟨0, hk⟩ (A *ᵥ x) (fun _ ↦ x))) := by
  rw [dotProduct_kronLyapunovOp_mulVec_kronPowVec]
  have hterm : ∀ i : Fin k,
      v ⬝ᵥ iteratedKron k (insertNthFin i (A *ᵥ x) (fun _ ↦ x)) =
        v ⬝ᵥ iteratedKron k (insertNthFin ⟨0, hk⟩ (A *ᵥ x) (fun _ ↦ x)) := fun i ↦ by
    rw [insertNthFin_eq_insertNthFin_zero_comp]
    exact (hv (modeZeroPerm i) (insertNthFin ⟨0, hk⟩ (A *ᵥ x) (fun _ ↦ x))).symm
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma hasDerivAt_kronVecProd {p q : ℕ} {u : ℝ → Fin p → ℝ} {du : Fin p → ℝ}
    {v : ℝ → Fin q → ℝ} {dv : Fin q → ℝ} {t : ℝ}
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun τ ↦ kronVecProd (u τ) (v τ))
      (kronVecProd du (v t) + kronVecProd (u t) dv) t := by
  rw [hasDerivAt_pi]
  intro r
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective r
  have hua : HasDerivAt (fun τ ↦ u τ a) (du a) t := hasDerivAt_pi.mp hu a
  have hvb : HasDerivAt (fun τ ↦ v τ b) (dv b) t := hasDerivAt_pi.mp hv b
  have hfn : (fun τ ↦ kronVecProd (u τ) (v τ) (finProdFinEquiv (a, b))) =
      fun τ ↦ u τ a * v τ b := funext fun τ ↦ kronVecProd_pair (u τ) (v τ) a b
  rw [hfn, Pi.add_apply, kronVecProd_pair, kronVecProd_pair]
  exact hua.mul hvb

/-- **Real trajectory derivative of `kronPowVec (x τ) k`**: if `HasDerivAt x dx t`, then
`τ ↦ kronPowVec (x τ) k` has derivative
`∑ i : Fin k, iteratedKron k (insertNthFin i dx (fun _ ↦ x t))` at `t`. -/
theorem hasDerivAt_kronPowVec {n : ℕ} {x : ℝ → Fin n → ℝ} {dx : Fin n → ℝ} {t : ℝ}
    (hx : HasDerivAt x dx t) :
    ∀ k : ℕ, HasDerivAt (fun τ ↦ kronPowVec (x τ) k)
      (∑ i : Fin k, iteratedKron k (insertNthFin i dx (fun _ ↦ x t))) t
  | 0 => by
      have hconst :
          (fun τ ↦ kronPowVec (x τ) 0) = fun _ ↦ (fun _ : Fin (n ^ 0) ↦ (1 : ℝ)) := by
        ext τ p; rw [kronPowVec_zero]
      rw [hconst, Finset.univ_eq_empty, Finset.sum_empty]
      exact hasDerivAt_const t _
  | k + 1 => by
      have ih := hasDerivAt_kronPowVec hx k
      have hkron := hasDerivAt_kronVecProd ih hx
      rw [hasDerivAt_pi] at hkron ⊢
      intro r
      have hcast := hkron (Fin.cast (Nat.pow_succ n k) r)
      have hfn :
          (fun τ ↦ kronPowVec (x τ) (k + 1) r) =
            fun τ ↦
              kronVecProd (kronPowVec (x τ) k) (x τ) (Fin.cast (Nat.pow_succ n k) r) := by
        ext τ
        rw [kronPowVec_succ_eq_comp, Function.comp_apply]
      rw [hfn]
      refine hcast.congr_deriv ?_
      simp only [Pi.add_apply, Finset.sum_apply, Fin.sum_univ_castSucc]
      obtain ⟨q, hr_cast⟩ := finProdFinEquiv.surjective (Fin.cast (Nat.pow_succ n k) r)
      have hr_eq : r = Fin.cast (Nat.pow_succ n k).symm (finProdFinEquiv q) := by
        rw [hr_cast, Fin.cast_cast, Fin.cast_eq_self]
      have hlast : iteratedKron (k + 1) (insertNthFin (Fin.last k) dx (fun _ ↦ x t)) r =
          kronVecProd (kronPowVec (x t) k) dx (Fin.cast (Nat.pow_succ n k) r) := by
        conv_lhs => rw [hr_eq, iteratedKron_succ_pair]
        rw [← hr_cast, kronVecProd_pair]
        have hinit : (fun j : Fin k ↦ insertNthFin (Fin.last k) dx (fun _ ↦ x t) j.castSucc) =
            fun _ : Fin k ↦ x t := by
          ext j
          have hj : j.castSucc = succAboveFin (Fin.last k) j := by
            ext; simp [succAboveFin, Fin.succAbove_of_castSucc_lt]
          rw [hj, insertNthFin_apply_succAboveFin]
        rw [hinit, iteratedKron_const, insertNthFin_apply_same]
      have hinit_sum :
          (∑ i : Fin k, iteratedKron (k + 1) (insertNthFin i.castSucc dx (fun _ ↦ x t)) r) =
            kronVecProd (∑ i : Fin k, iteratedKron k (insertNthFin i dx (fun _ ↦ x t))) (x t)
              (Fin.cast (Nat.pow_succ n k) r) := by
        rw [← hr_cast, kronVecProd_pair, Finset.sum_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_lhs => rw [hr_eq, iteratedKron_succ_pair]
        have hj : (fun j : Fin k ↦ insertNthFin i.castSucc dx (fun _ ↦ x t) j.castSucc) =
            insertNthFin i dx (fun _ ↦ x t) := by
          ext j
          by_cases hji : j = i
          · subst hji; simp
          · obtain ⟨m, rfl⟩ := exists_succAboveFin_of_ne hji
            let m' : Fin k := Fin.cast (Nat.sub_add_cancel i.pos) m.castSucc
            have hm' : m'.val = m.val := rfl
            have hsub : (succAboveFin i m).castSucc = succAboveFin i.castSucc m' := by
              ext
              simp only [succAboveFin, Fin.val_cast, Fin.val_castSucc, Fin.succAbove,
                Fin.lt_def, hm']
              split_ifs <;> simp [hm']
            rw [hsub, insertNthFin_apply_succAboveFin, insertNthFin_apply_succAboveFin]
        have hfl : insertNthFin i.castSucc dx (fun _ ↦ x t) (Fin.last k) = x t := by
          rw [insertNthFin_succ_eq]
          cases k with
          | zero => exact Fin.elim0 i
          | succ m =>
            have hlast_eq' : Fin.last (m + 1) = i.castSucc.succAbove (Fin.last m) := by
              ext; simp
            rw [hlast_eq', Fin.insertNth_apply_succAbove]
        rw [hj, hfl]
      rw [hinit_sum, hlast]

/-- **Real trajectory derivative of a homogeneous polynomial form
`v ⬝ᵥ kronPowVec (x τ) k`**. -/
theorem hasDerivAt_dotProduct_kronPowVec {n : ℕ} {x : ℝ → Fin n → ℝ} {dx : Fin n → ℝ} {t : ℝ}
    (hx : HasDerivAt x dx t) (k : ℕ) (v : Fin (n ^ k) → ℝ) :
    HasDerivAt (fun τ ↦ v ⬝ᵥ kronPowVec (x τ) k)
      (∑ i : Fin k, v ⬝ᵥ iteratedKron k (insertNthFin i dx (fun _ ↦ x t))) t := by
  have hk := hasDerivAt_pi.mp (hasDerivAt_kronPowVec hx k)
  have hsum : HasDerivAt (fun τ ↦ ∑ r : Fin (n ^ k), v r * kronPowVec (x τ) k r)
      (∑ r : Fin (n ^ k), v r *
        (∑ i : Fin k, iteratedKron k (insertNthFin i dx (fun _ ↦ x t))) r) t :=
    HasDerivAt.fun_sum fun r _ ↦ (hk r).const_mul (v r)
  refine hsum.congr_deriv ?_
  simp only [Finset.sum_apply, Finset.mul_sum, dotProduct]
  rw [Finset.sum_comm]

/-- **Symmetric trajectory derivative simplification**: when `IsSymmKronVec n k v` and `1 ≤ k`,
the derivative of `τ ↦ v ⬝ᵥ kronPowVec (x τ) k` at `t` simplifies to
`k * (v ⬝ᵥ iteratedKron k (insertNthFin ⟨0, hk⟩ dx (fun _ ↦ x t)))`. -/
theorem hasDerivAt_dotProduct_kronPowVec_of_isSymmKronVec {n : ℕ} {x : ℝ → Fin n → ℝ}
    {dx : Fin n → ℝ} {t : ℝ} (hx : HasDerivAt x dx t) {k : ℕ} (hk : 1 ≤ k)
    {v : Fin (n ^ k) → ℝ} (hv : IsSymmKronVec n k v) :
    HasDerivAt (fun τ ↦ v ⬝ᵥ kronPowVec (x τ) k)
      ((k : ℝ) * (v ⬝ᵥ iteratedKron k (insertNthFin ⟨0, hk⟩ dx (fun _ ↦ x t)))) t := by
  refine (hasDerivAt_dotProduct_kronPowVec hx k v).congr_deriv ?_
  have hterm : ∀ i : Fin k,
      v ⬝ᵥ iteratedKron k (insertNthFin i dx (fun _ ↦ x t)) =
        v ⬝ᵥ iteratedKron k (insertNthFin ⟨0, hk⟩ dx (fun _ ↦ x t)) := fun i ↦ by
    rw [insertNthFin_eq_insertNthFin_zero_comp]
    exact (hv (modeZeroPerm i) (insertNthFin ⟨0, hk⟩ dx (fun _ ↦ x t))).symm
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end KroneckerLyapunovLeibniz

/-! ### 3. Kronecker-Vec Transpose Reshaping and Mode-Permutation Reduction -/

section KroneckerLyapunovTransposeVec

private lemma powFinEquiv_cons_val' {n m : ℕ} (a : Fin n) (β : Fin m → Fin n) :
    (powFinEquiv n (m + 1) (Fin.cons a β)).val =
      a.val * n ^ m + (powFinEquiv n m β).val := by
  induction m with
  | zero =>
    have h0 : (powFinEquiv n 0 β).val = 0 := by
      have := (powFinEquiv n 0 β).isLt; simp only [pow_zero] at this; omega
    have hcons : (Fin.cons a β : Fin 1 → Fin n) =
        @Fin.snoc 0 (fun _ ↦ Fin n) (Fin.elim0 : Fin 0 → Fin n) a := by
      ext t; fin_cases t; rfl
    rw [hcons, powFinEquiv_succ_apply, Fin.val_cast, finProdFinEquiv_apply_val]
    have hsnoc0 : (fun i : Fin 0 ↦
        (@Fin.snoc 0 (fun _ ↦ Fin n) (Fin.elim0 : Fin 0 → Fin n) a) i.castSucc) = Fin.elim0 :=
      funext fun i ↦ Fin.elim0 i
    have h0' : (powFinEquiv n 0 (Fin.elim0 : Fin 0 → Fin n)).val = 0 := by
      have := (powFinEquiv n 0 (Fin.elim0 : Fin 0 → Fin n)).isLt
      simp only [pow_zero] at this
      omega
    rw [hsnoc0, h0', h0, Fin.snoc_last]
    simp
  | succ m ih =>
    have hinit : (fun t : Fin (m + 1) ↦ @Fin.cons (m + 1) (fun _ ↦ Fin n) a β t.castSucc) =
        @Fin.cons m (fun _ ↦ Fin n) a (fun t : Fin m ↦ β t.castSucc) := by
      funext t; rcases t with ⟨_ | d, hd⟩ <;> rfl
    rw [powFinEquiv_succ_apply, Fin.val_cast, finProdFinEquiv_apply_val, hinit, ih, Fin.cons_last]
    have hval : (powFinEquiv n (m + 1) β).val =
        (powFinEquiv n m (fun t ↦ β t.castSucc)).val * n + (β (Fin.last m)).val := by
      rw [powFinEquiv_succ_apply, Fin.val_cast, finProdFinEquiv_apply_val]; ring
    rw [hval]
    change _ = a.val * (n ^ m * n) + _
    ring

private lemma powFinEquiv_insert_zero_eq_cast {n i : ℕ} (hi : 1 ≤ i)
    (a : Fin n) (β : Fin (i - 1) → Fin n) :
    powFinEquiv n i (insertNthFin ⟨0, hi⟩ a β) =
      Fin.cast ((mul_comm n (n ^ (i - 1))).trans (kronSquareColEq n i hi))
        (finProdFinEquiv (a, powFinEquiv n (i - 1) β)) := by
  ext
  simp only [Fin.val_cast, finProdFinEquiv_apply_val]
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, (Nat.sub_add_cancel hi).symm⟩
  have hzero : (⟨0, hi⟩ : Fin (m + 1)) = (0 : Fin (m + 1)) := rfl
  rw [hzero, insertNthFin_zero_succ_eq, powFinEquiv_cons_val']
  change a.val * n ^ m + (powFinEquiv n m β).val = (powFinEquiv n m β).val + n ^ m * a.val
  ring

/-- **Mode-0 transpose Kronecker-vec formula**: for `F : Matrix (Fin n) (Fin (n ^ p)) R`,
`hi : 1 ≤ i`, and `v : Fin (n ^ i) → R`, `(kronLyapunovTerm F i ⟨0, hi⟩)ᵀ *ᵥ v` at
`finProdFinEquiv (b, c)` equals `vecFlat (W * F) (finProdFinEquiv (c, b))` where `W` is the
`n ^ (i - 1) × n` matricization of `v`. -/
theorem transpose_kronLyapunovTerm_zero_mulVec {n p i : ℕ} {R : Type*} [CommSemiring R]
    (F : Matrix (Fin n) (Fin (n ^ p)) R) (hi : 1 ≤ i) (v : Fin (n ^ i) → R)
    (b : Fin (n ^ (i - 1))) (c : Fin (n ^ p)) :
    ((kronLyapunovTerm F i ⟨0, hi⟩)ᵀ *ᵥ v) (finProdFinEquiv (b, c)) =
      vecFlat
        (unvecFlat (n ^ (i - 1)) n
            (v ∘ Fin.cast ((mul_comm n (n ^ (i - 1))).trans (kronSquareColEq n i hi))) * F)
        (finProdFinEquiv (c, b)) := by
  obtain ⟨β, rfl⟩ := (powFinEquiv n (i - 1)).surjective b
  rw [vecFlat_pair, Matrix.mul_apply, mulVec, dotProduct, ← (powFinEquiv n i).sum_comp]
  have hs : finProdFinEquiv (powFinEquiv n (i - 1) β, c) =
      kronLyapunovModeEquiv n (n ^ p) i (β, c) := rfl
  rw [hs]
  simp only [transpose_apply, kronLyapunovTerm_powFinEquiv]
  let f : Fin n → Fin i → Fin n := fun a ↦ insertNthFin ⟨0, hi⟩ a β
  have hf_inj : Function.Injective f := fun a₁ a₂ h ↦ by
    have := congr_fun h ⟨0, hi⟩
    simpa [f] using this
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image (fun a₁ _ a₂ _ h ↦ hf_inj h)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hall_true : (∀ j : Fin (i - 1), f a (succAboveFin ⟨0, hi⟩ j) = β j) := fun j ↦ by
      simp [f]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hall_true h, one_mul]
    simp only [f, insertNthFin_apply_same, unvecFlat_apply, Function.comp_apply,
      powFinEquiv_insert_zero_eq_cast hi a β]
    ring
  · intro α _ hmem
    have hnot : ¬ ∀ j : Fin (i - 1), α (succAboveFin ⟨0, hi⟩ j) = β j := by
      intro hall
      apply hmem
      rw [Finset.mem_image]
      refine ⟨α ⟨0, hi⟩, Finset.mem_univ _, ?_⟩
      ext t
      by_cases ht : t = ⟨0, hi⟩
      · subst ht; simp [f]
      · obtain ⟨j, rfl⟩ := exists_succAboveFin_of_ne ht
        simp [f, hall j]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul, zero_mul]

/-- **Symmetric mode-0 transpose Kronecker-vec formula**: when `IsSymmKronVec n i v`,
`((kronLyapunovTerm F i ⟨0, hi⟩)ᵀ *ᵥ v) (finProdFinEquiv (b, c))` equals
`vecFlat (Vᵀ * F) (finProdFinEquiv (c, b))` where
`V = unvecFlat n (n ^ (i - 1)) (v ∘ Fin.cast (kronSquareColEq n i hi))`. -/
theorem transpose_kronLyapunovTerm_zero_mulVec_of_isSymmKronVec {n p i : ℕ} {R : Type*}
    [CommSemiring R] (F : Matrix (Fin n) (Fin (n ^ p)) R) (hi : 1 ≤ i)
    {v : Fin (n ^ i) → R} (hv : IsSymmKronVec n i v)
    (b : Fin (n ^ (i - 1))) (c : Fin (n ^ p)) :
    ((kronLyapunovTerm F i ⟨0, hi⟩)ᵀ *ᵥ v) (finProdFinEquiv (b, c)) =
      vecFlat
        ((unvecFlat n (n ^ (i - 1)) (v ∘ Fin.cast (kronSquareColEq n i hi)))ᵀ * F)
        (finProdFinEquiv (c, b)) := by
  rw [transpose_kronLyapunovTerm_zero_mulVec]
  congr 3
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, (Nat.sub_add_cancel hi).symm⟩
  have hcyc := vecFlat_transpose_unvecFlat_eq_of_isSymmKronVec hv
  have hunvec := congr_arg (unvecFlat (n ^ m) n) hcyc
  simpa [unvecFlat_vecFlat] using hunvec.symm

/-- Cyclic permutation on `Fin i` sending mode `m` to mode `0` and preserving the relative order
of the remaining `i - 1` modes. -/
def cycleToZeroPerm {i : ℕ} (m : Fin i) : Equiv.Perm (Fin i) where
  toFun t :=
    if t = m then ⟨0, m.pos⟩
    else if hlt : t < m then ⟨t.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) m.isLt⟩
    else t
  invFun t :=
    if t = ⟨0, m.pos⟩ then m
    else if t ≤ m then ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
    else t
  left_inv t := by
    ext
    simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff]
    split_ifs <;> simp_all; omega
  right_inv t := by
    ext
    simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff]
    split_ifs <;> simp_all <;> omega

private lemma cycleToZeroPerm_symm_zero {i : ℕ} (m : Fin i) :
    (cycleToZeroPerm m)⁻¹ ⟨0, m.pos⟩ = m := by
  change (cycleToZeroPerm m).symm ⟨0, m.pos⟩ = m
  simp [cycleToZeroPerm]

private lemma cycleToZeroPerm_symm_succAbove {i : ℕ} (m : Fin i) (j : Fin (i - 1)) :
    (cycleToZeroPerm m)⁻¹ (succAboveFin ⟨0, m.pos⟩ j) = succAboveFin m j := by
  change (cycleToZeroPerm m).symm (succAboveFin ⟨0, m.pos⟩ j) = succAboveFin m j
  ext
  simp only [cycleToZeroPerm, Equiv.coe_fn_symm_mk, succAboveFin, Fin.val_cast, Fin.succAbove,
    Fin.lt_def, Fin.le_def, Fin.ext_iff]
  split_ifs <;> simp_all <;> omega

/-- **Mode-permutation reduction for general modes `m : Fin i`**:
`(kronLyapunovTerm F i m)ᵀ *ᵥ v` equals
`(kronLyapunovTerm F i ⟨0, m.pos⟩)ᵀ *ᵥ (kronPermMatrix R n (cycleToZeroPerm m) *ᵥ v)`. -/
theorem transpose_kronLyapunovTerm_mulVec_eq_perm {n p i : ℕ} {R : Type*} [CommSemiring R]
    (F : Matrix (Fin n) (Fin (n ^ p)) R) (m : Fin i) (v : Fin (n ^ i) → R) :
    (kronLyapunovTerm F i m)ᵀ *ᵥ v =
      (kronLyapunovTerm F i ⟨0, m.pos⟩)ᵀ *ᵥ
        (kronPermMatrix R n (cycleToZeroPerm m) *ᵥ v) := by
  ext s
  obtain ⟨⟨β, c⟩, rfl⟩ := (kronLyapunovModeEquiv n (n ^ p) i).surjective s
  rw [mulVec, dotProduct, mulVec, dotProduct, ← (powFinEquiv n i).sum_comp,
    ← (powFinEquiv n i).sum_comp]
  let f : (Fin i → Fin n) → (Fin i → Fin n) := fun α ↦ α ∘ ⇑((cycleToZeroPerm m)⁻¹)
  let e : (Fin i → Fin n) ≃ (Fin i → Fin n) :=
    { toFun := f
      invFun := fun α ↦ α ∘ ⇑(cycleToZeroPerm m)
      left_inv := fun α ↦ funext fun t ↦ by simp [f]
      right_inv := fun α ↦ funext fun t ↦ by simp [f] }
  have he_apply : ∀ α : Fin i → Fin n, e α = α ∘ ⇑((cycleToZeroPerm m)⁻¹) := fun _ ↦ rfl
  refine Fintype.sum_equiv e _ _ fun α ↦ ?_
  rw [he_apply]
  simp only [transpose_apply, kronLyapunovTerm_powFinEquiv, mulVec_kronPermMatrix,
    Function.comp_apply, kronPerm_apply]
  have hm : α ((cycleToZeroPerm m)⁻¹ ⟨0, m.pos⟩) = α m :=
    congr_arg α (cycleToZeroPerm_symm_zero m)
  rw [hm]
  congr 1
  · congr 2
    have hiff : (∀ j : Fin (i - 1), α (succAboveFin m j) = β j) ↔
        ∀ j : Fin (i - 1), α ((cycleToZeroPerm m)⁻¹ (succAboveFin ⟨0, m.pos⟩ j)) = β j :=
      forall_congr' fun j ↦ by rw [cycleToZeroPerm_symm_succAbove m j]
    by_cases hlhs : ∀ j : Fin (i - 1), α (succAboveFin m j) = β j
    · simp only [hlhs, hiff.mp hlhs]
    · have hrhs : ¬ ∀ j : Fin (i - 1),
          α ((cycleToZeroPerm m)⁻¹ (succAboveFin ⟨0, m.pos⟩ j)) = β j :=
        fun h ↦ hlhs (hiff.mpr h)
      simp only [hlhs, hrhs]
  · congr 2; funext t; simp

/-- For symmetric `v`, every mode `m : Fin i` gives the same transposed product as mode `0`. -/
theorem transpose_kronLyapunovTerm_mulVec_of_isSymmKronVec {n p i : ℕ} {R : Type*}
    [CommSemiring R] (F : Matrix (Fin n) (Fin (n ^ p)) R) (m : Fin i)
    {v : Fin (n ^ i) → R} (hv : IsSymmKronVec n i v) :
    (kronLyapunovTerm F i m)ᵀ *ᵥ v = (kronLyapunovTerm F i ⟨0, m.pos⟩)ᵀ *ᵥ v := by
  rw [transpose_kronLyapunovTerm_mulVec_eq_perm, isSymmKronVec_iff.mp hv]

/-- For symmetric `v` and `1 ≤ i`, `(kronLyapunovOp F i)ᵀ *ᵥ v` collapses to
`(i : R) • ((kronLyapunovTerm F i ⟨0, hi⟩)ᵀ *ᵥ v)`. -/
theorem transpose_kronLyapunovOp_mulVec_of_isSymmKronVec {n p i : ℕ} {R : Type*}
    [CommSemiring R] (F : Matrix (Fin n) (Fin (n ^ p)) R) (hi : 1 ≤ i)
    {v : Fin (n ^ i) → R} (hv : IsSymmKronVec n i v) :
    (kronLyapunovOp F i)ᵀ *ᵥ v = (i : R) • ((kronLyapunovTerm F i ⟨0, hi⟩)ᵀ *ᵥ v) := by
  rw [kronLyapunovOp_def, Matrix.transpose_sum, sum_mulVec]
  have hterm : ∀ m : Fin i,
      (kronLyapunovTerm F i m)ᵀ *ᵥ v = (kronLyapunovTerm F i ⟨0, hi⟩)ᵀ *ᵥ v := fun m ↦
    transpose_kronLyapunovTerm_mulVec_of_isSymmKronVec F m hv
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

end KroneckerLyapunovTransposeVec

/-! ### 4. Recursive Kronecker-Sum Decomposition, Triangularization, and Hurwitz Stability -/

section KroneckerSumHurwitz

/-- Recursive $k$-fold Kronecker sum operator
$\mathcal{S}_k(A) = \sum_{i=0}^{k-1} I_{n^i} \otimes A \otimes I_{n^{k-1-i}} \in R^{n^k \times n^k}$
defined by $\mathcal{S}_0(A) = 0$ and $\mathcal{S}_{k+1}(A) =
\mathcal{S}_k(A) \otimes_{\mathrm{fin}} I_n + I_{n^k} \otimes_{\mathrm{fin}} A$. -/
def kronSumOp {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) : (k : ℕ) → Matrix (Fin (n ^ k)) (Fin (n ^ k)) R
  | 0 => 0
  | k + 1 =>
      Matrix.reindex (finCongr (Nat.pow_succ n k).symm) (finCongr (Nat.pow_succ n k).symm)
        (kronReindex (kronSumOp A k) (1 : Matrix (Fin n) (Fin n) R) +
          kronReindex (1 : Matrix (Fin (n ^ k)) (Fin (n ^ k)) R) A)

@[simp, grind =]
theorem kronSumOp_zero {n : ℕ} {R : Type*} [Semiring R] (A : Matrix (Fin n) (Fin n) R) :
    kronSumOp A 0 = 0 := by rfl

theorem kronSumOp_succ {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    kronSumOp A (k + 1) =
      Matrix.reindex (finCongr (Nat.pow_succ n k).symm) (finCongr (Nat.pow_succ n k).symm)
        (kronReindex (kronSumOp A k) (1 : Matrix (Fin n) (Fin n) R) +
          kronReindex (1 : Matrix (Fin (n ^ k)) (Fin (n ^ k)) R) A) := by rfl

theorem kronSumOp_reindex_succ {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    Matrix.reindex (finCongr (Nat.pow_succ n k)) (finCongr (Nat.pow_succ n k))
      (kronSumOp A (k + 1)) =
      kronReindex (kronSumOp A k) (1 : Matrix (Fin n) (Fin n) R) +
        kronReindex (1 : Matrix (Fin (n ^ k)) (Fin (n ^ k)) R) A := by
  rw [kronSumOp_succ, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_submatrix]
  ext i j
  simp

/-- `kronSumOp A k` acts on `kronPowVec x k` by the exact same Leibniz sum as
`kronLyapunovOpSquare A k hk`. -/
theorem kronSumOp_mulVec_kronPowVec {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    ∀ k : ℕ, kronSumOp A k *ᵥ kronPowVec x k =
      ∑ i : Fin k, iteratedKron k (insertNthFin i (A *ᵥ x) (fun _ ↦ x))
  | 0 => by
      ext r
      rw [kronSumOp_zero, Matrix.zero_mulVec]
      simp
  | k + 1 => by
      rw [kronSumOp_succ, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm]
      have hcast : kronPowVec x (k + 1) ∘ (finCongr (Nat.pow_succ n k)).symm =
          kronVecProd (kronPowVec x k) x := by
        ext q
        rw [Function.comp_apply, kronPowVec_succ_eq_comp, Function.comp_apply, finCongr_symm,
          finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
      ext r
      change ((kronReindex (kronSumOp A k) 1 + kronReindex 1 A) *ᵥ
          (kronPowVec x (k + 1) ∘ (finCongr (Nat.pow_succ n k)).symm))
          (Fin.cast (Nat.pow_succ n k) r) = _
      rw [hcast, add_mulVec, kronReindex_mulVec_kronVecProd, kronReindex_mulVec_kronVecProd,
        Matrix.one_mulVec, Matrix.one_mulVec, kronSumOp_mulVec_kronPowVec A x k]
      rw [Pi.add_apply, Finset.sum_apply, Fin.sum_univ_castSucc]
      obtain ⟨q, hr_cast⟩ := finProdFinEquiv.surjective (Fin.cast (Nat.pow_succ n k) r)
      have hr_eq : r = Fin.cast (Nat.pow_succ n k).symm (finProdFinEquiv q) := by
        rw [hr_cast, Fin.cast_cast, Fin.cast_eq_self]
      have h1 :
          kronVecProd (∑ i : Fin k, iteratedKron k (insertNthFin i (A *ᵥ x) (fun _ ↦ x))) x
              (Fin.cast (Nat.pow_succ n k) r) =
            ∑ i : Fin k,
              iteratedKron (k + 1) (insertNthFin i.castSucc (A *ᵥ x) (fun _ ↦ x)) r := by
        rw [← hr_cast, kronVecProd_pair, Finset.sum_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_rhs => rw [hr_eq, iteratedKron_succ_pair]
        have hj : (fun j : Fin k ↦ insertNthFin i.castSucc (A *ᵥ x) (fun _ ↦ x) j.castSucc) =
            insertNthFin i (A *ᵥ x) (fun _ ↦ x) := by
          ext j
          by_cases hji : j = i
          · subst hji; simp
          · obtain ⟨m, rfl⟩ := exists_succAboveFin_of_ne hji
            let m' : Fin k := Fin.cast (Nat.sub_add_cancel i.pos) m.castSucc
            have hm' : m'.val = m.val := rfl
            have hsub : (succAboveFin i m).castSucc = succAboveFin i.castSucc m' := by
              ext
              simp only [succAboveFin, Fin.val_cast, Fin.val_castSucc, Fin.succAbove,
                Fin.lt_def, hm']
              split_ifs <;> simp [hm']
            rw [hsub, insertNthFin_apply_succAboveFin, insertNthFin_apply_succAboveFin]
        have hfl : insertNthFin i.castSucc (A *ᵥ x) (fun _ ↦ x) (Fin.last k) = x := by
          rw [insertNthFin_succ_eq]
          cases k with
          | zero => exact Fin.elim0 i
          | succ m =>
            have hlast_eq' : Fin.last (m + 1) = i.castSucc.succAbove (Fin.last m) := by
              ext; simp
            rw [hlast_eq', Fin.insertNth_apply_succAbove]
        rw [hj, hfl]
      have h2 : kronVecProd (kronPowVec x k) (A *ᵥ x) (Fin.cast (Nat.pow_succ n k) r) =
          iteratedKron (k + 1) (insertNthFin (Fin.last k) (A *ᵥ x) (fun _ ↦ x)) r := by
        rw [← hr_cast, kronVecProd_pair]
        conv_rhs => rw [hr_eq, iteratedKron_succ_pair]
        have hinit :
            (fun j : Fin k ↦ insertNthFin (Fin.last k) (A *ᵥ x) (fun _ ↦ x) j.castSucc) =
              fun _ : Fin k ↦ x := by
          ext j
          have hj : j.castSucc = succAboveFin (Fin.last k) j := by
            ext; simp [succAboveFin, Fin.succAbove_of_castSucc_lt]
          rw [hj, insertNthFin_apply_succAboveFin]
        rw [hinit, iteratedKron_const, insertNthFin_apply_same]
      rw [h1, h2]

/-- On `kronPowVec x k` for `1 ≤ k`, `kronSumOp A k` and `kronLyapunovOpSquare A k hk` act
identically. -/
theorem kronSumOp_mulVec_kronPowVec_eq_kronLyapunovOpSquare {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (k : ℕ) (hk : 1 ≤ k) (x : Fin n → R) :
    kronSumOp A k *ᵥ kronPowVec x k = kronLyapunovOpSquare A k hk *ᵥ kronPowVec x k := by
  rw [kronSumOp_mulVec_kronPowVec, kronLyapunovOpSquare_mulVec_kronPowVec]

/-- **Similarity invariance of `kronSumOp`**: for an invertible matrix
`P : Matrix (Fin n) (Fin n) R`,
`(kronPowMat P k)⁻¹ * kronSumOp A k * kronPowMat P k = kronSumOp (P⁻¹ * A * P) k`. -/
theorem kronSumOp_conj {n : ℕ} {R : Type*} [CommRing R]
    (A P : Matrix (Fin n) (Fin n) R) (hP : IsUnit P) :
    ∀ k : ℕ, (kronPowMat P k)⁻¹ * kronSumOp A k * kronPowMat P k = kronSumOp (P⁻¹ * A * P) k
  | 0 => by rw [kronSumOp_zero, kronSumOp_zero, Matrix.mul_zero, Matrix.zero_mul]
  | k + 1 => by
      have hPk : IsUnit (kronPowMat P k) := by
        obtain ⟨u, rfl⟩ := hP
        refine ⟨⟨kronPowMat (u : Matrix (Fin n) (Fin n) R) k,
          kronPowMat (↑(u⁻¹) : Matrix (Fin n) (Fin n) R) k, ?_, ?_⟩, rfl⟩
        · rw [← kronPowMat_mul_kronPowMat, Units.mul_inv, kronPowMat_one]
        · rw [← kronPowMat_mul_kronPowMat, Units.inv_mul, kronPowMat_one]
      have hPk_inv : (kronPowMat P k)⁻¹ = kronPowMat P⁻¹ k := by
        apply Matrix.inv_eq_right_inv
        rw [← kronPowMat_mul_kronPowMat,
          Matrix.mul_nonsing_inv P (Matrix.isUnit_iff_isUnit_det P |>.mp hP), kronPowMat_one]
      rw [kronSumOp_succ, kronSumOp_succ, kronPowMat_succ]
      have hinv_succ :
          (Matrix.reindex (finCongr (Nat.pow_succ n k).symm) (finCongr (Nat.pow_succ n k).symm)
            (kronReindex (kronPowMat P k) P))⁻¹ =
          Matrix.reindex (finCongr (Nat.pow_succ n k).symm) (finCongr (Nat.pow_succ n k).symm)
            (kronReindex (kronPowMat P⁻¹ k) P⁻¹) := by
        apply Matrix.inv_eq_right_inv
        simp only [Matrix.reindex_apply]
        rw [Matrix.submatrix_mul_equiv, ← kronReindex_mul, ← hPk_inv,
          Matrix.mul_nonsing_inv P (Matrix.isUnit_iff_isUnit_det P |>.mp hP),
          Matrix.mul_nonsing_inv (kronPowMat P k) (Matrix.isUnit_iff_isUnit_det _ |>.mp hPk),
          kronReindex_one_one, Matrix.submatrix_one_equiv]
      rw [hinv_succ]
      simp only [Matrix.reindex_apply]
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      congr 1
      rw [Matrix.mul_add, Matrix.add_mul, ← kronReindex_mul, ← kronReindex_mul,
        ← kronReindex_mul, ← kronReindex_mul, ← hPk_inv]
      simp only [Matrix.mul_one]
      rw [Matrix.nonsing_inv_mul P (Matrix.isUnit_iff_isUnit_det P |>.mp hP),
        Matrix.nonsing_inv_mul (kronPowMat P k) (Matrix.isUnit_iff_isUnit_det _ |>.mp hPk),
        kronSumOp_conj A P hP k]

private lemma kronReindex_isUpperTriangular {m n : ℕ} {R : Type*} [Semiring R]
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) :
    (kronReindex A B).IsUpperTriangular := by
  intro r s hsr
  obtain ⟨⟨r₁, r₂⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨s₁, s₂⟩, rfl⟩ := finProdFinEquiv.surjective s
  rw [kronReindex_apply_pair]
  have hval : (finProdFinEquiv (s₁, s₂)).val < (finProdFinEquiv (r₁, r₂)).val := hsr
  simp only [finProdFinEquiv_apply_val] at hval
  have hr₂ : r₂.val < n := r₂.isLt
  have hsplit : s₁.val < r₁.val ∨ (s₁.val = r₁.val ∧ s₂.val < r₂.val) := by
    by_cases h1 : s₁.val < r₁.val
    · exact Or.inl h1
    · right
      have heq : s₁.val = r₁.val := by
        by_contra hne
        have hgt : r₁.val + 1 ≤ s₁.val := by omega
        have hmul' : n * (r₁.val + 1) ≤ n * s₁.val := Nat.mul_le_mul_left n hgt
        nlinarith
      exact ⟨heq, by nlinarith⟩
  rcases hsplit with h1 | ⟨_, h2⟩
  · rw [hA h1, zero_mul]
  · rw [hB h2, mul_zero]

private lemma one_isUpperTriangular {m : ℕ} {R : Type*} [Semiring R] :
    (1 : Matrix (Fin m) (Fin m) R).IsUpperTriangular := by
  intro i j hij
  exact Matrix.one_apply_ne (ne_of_gt hij)

/-- **Upper triangularity preservation**: if `T : Matrix (Fin n) (Fin n) R` is upper triangular,
then `kronSumOp T k` is upper triangular for every `k : ℕ`. -/
theorem kronSumOp_isUpperTriangular {n : ℕ} {R : Type*} [Semiring R]
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsUpperTriangular) :
    ∀ k : ℕ, (kronSumOp T k).IsUpperTriangular
  | 0 => Matrix.blockTriangular_zero
  | k + 1 => by
      dsimp only [IsUpperTriangular]
      rw [kronSumOp_succ, Matrix.blockTriangular_reindex_iff]
      intro r s hsr
      have hsum : (kronReindex (kronSumOp T k) (1 : Matrix (Fin n) (Fin n) R) +
          kronReindex (1 : Matrix (Fin (n ^ k)) (Fin (n ^ k)) R) T).IsUpperTriangular :=
        (kronReindex_isUpperTriangular (kronSumOp_isUpperTriangular hT k) one_isUpperTriangular).add
          (kronReindex_isUpperTriangular one_isUpperTriangular hT)
      exact hsum hsr

/-- **Kronecker-sum Hurwitz preservation**: if `M : Matrix (Fin p) (Fin p) ℝ` and
`N : Matrix (Fin q) (Fin q) ℝ` are both Hurwitz stable, then their Kronecker sum
`kronReindex M 1 + kronReindex 1 N` is Hurwitz stable. -/
theorem isHurwitzStable_kronReindex_one_add_one_kronReindex {p q : ℕ}
    {M : Matrix (Fin p) (Fin p) ℝ} {N : Matrix (Fin q) (Fin q) ℝ}
    (hM : M.IsHurwitzStable) (hN : N.IsHurwitzStable) :
    (kronReindex M (1 : Matrix (Fin q) (Fin q) ℝ) +
      kronReindex (1 : Matrix (Fin p) (Fin p) ℝ) N).IsHurwitzStable := by
  rw [isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv
  let MC : Matrix (Fin p) (Fin p) ℂ := M.map (algebraMap ℝ ℂ)
  let NC : Matrix (Fin q) (Fin q) ℂ := N.map (algebraMap ℝ ℂ)
  let X : Matrix (Fin q) (Fin p) ℂ := unvecFlat q p v
  have hX_ne : X ≠ 0 := by
    intro h0
    apply hv
    rw [← vecFlat_unvecFlat v, show unvecFlat q p v = X from rfl, h0, vecFlat_zero]
  have hmap_sum :
      (kronReindex M (1 : Matrix (Fin q) (Fin q) ℝ) +
          kronReindex (1 : Matrix (Fin p) (Fin p) ℝ) N).map (algebraMap ℝ ℂ) =
        kronReindex MC (1 : Matrix (Fin q) (Fin q) ℂ) +
          kronReindex (1 : Matrix (Fin p) (Fin p) ℂ) NC := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, kronReindex_apply, Matrix.one_apply, map_add,
      map_mul, apply_ite, map_one, map_zero, MC, NC]
  have hsylv : NC * X + X * MCᵀ = z • X := by
    apply vecFlat_injective
    rw [vecFlat_add, vecFlat_smul, vecFlat_unvecFlat, ← kronReindex_one_right_mulVec_vecFlat MC X,
      ← one_kronReindex_mulVec_vecFlat NC X, vecFlat_unvecFlat, add_comm, ← add_mulVec, ← hmap_sum]
    exact hmv
  let T : (Fin p → ℂ) →ₗ[ℂ] (Fin q → ℂ) := Matrix.mulVecLin X
  let K : Submodule ℂ (Fin p → ℂ) := LinearMap.ker T
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    apply hX_ne
    ext i j
    have hmem : Pi.single j (1 : ℂ) ∈ K := by rw [htop]; exact Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    have hi := congr_fun hmem i
    simpa [T, Matrix.mulVecLin_apply, Matrix.mulVec_single] using hi
  let φ : Module.End ℂ (Fin p → ℂ) := Matrix.mulVecLin MCᵀ
  have hK_inv : ∀ u ∈ K, φ u ∈ K := by
    intro u hu
    rw [LinearMap.mem_ker] at hu ⊢
    have hmul := congr_arg (· *ᵥ u) hsylv
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.smul_mulVec] at hmul
    change NC *ᵥ (T u) + T (φ u) = z • (T u) at hmul
    rw [hu, Matrix.mulVec_zero, zero_add, smul_zero] at hmul
    exact hmul
  let Q := (Fin p → ℂ) ⧸ K
  have instNontrivQ : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr hK_ne_top
  let φQ : Module.End ℂ Q := Submodule.mapQ K K φ hK_inv
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue φQ
  obtain ⟨wBar, hwBar⟩ := hμ.exists_hasEigenvector
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective K wBar
  have hw_eig : φQ (K.mkQ u) = μ • K.mkQ u := hwBar.apply_eq_smul
  have hw_ne0 : K.mkQ u ≠ 0 := hwBar.2
  have hu_not_K : u ∉ K := by
    intro huK
    exact hw_ne0 ((Submodule.mkQ_apply K u).symm.trans ((Submodule.Quotient.mk_eq_zero K).mpr huK))
  have hy_ne : X *ᵥ u ≠ 0 := by
    intro hy0
    exact hu_not_K (LinearMap.mem_ker.mpr hy0)
  have hφu_sub : φ u - μ • u ∈ K := by
    rw [← Submodule.Quotient.mk_eq_zero K, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
      ← Submodule.mkQ_apply, ← Submodule.mkQ_apply]
    have hmapQ : K.mkQ (φ u) = φQ (K.mkQ u) := rfl
    rw [hmapQ, hw_eig, sub_self]
  have hXφu : X *ᵥ (MCᵀ *ᵥ u) = μ • (X *ᵥ u) := by
    rw [LinearMap.mem_ker] at hφu_sub
    change X *ᵥ (MCᵀ *ᵥ u - μ • u) = 0 at hφu_sub
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_eq_zero] at hφu_sub
    exact hφu_sub
  have hNy : NC *ᵥ (X *ᵥ u) = (z - μ) • (X *ᵥ u) := by
    have hmul := congr_arg (· *ᵥ u) hsylv
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.smul_mulVec] at hmul
    rw [hXφu] at hmul
    rw [sub_smul]
    exact eq_sub_of_add_eq hmul
  have hzμ_re : (z - μ).re < 0 :=
    (isHurwitzStable_iff_forall_eigenvector N).mp hN (z - μ) (X *ᵥ u) hy_ne hNy
  let ψQ : Q →ₗ[ℂ] Q := φQ - μ • LinearMap.id
  let ψ : (Fin p → ℂ) →ₗ[ℂ] (Fin p → ℂ) := φ - μ • LinearMap.id
  have hnot_injQ : ¬ Function.Injective ψQ := by
    intro hinj
    apply hw_ne0
    apply hinj
    simp only [ψQ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_zero,
      hw_eig, sub_self]
  have hnot_surjQ : ¬ Function.Surjective ψQ :=
    fun hsurj ↦ hnot_injQ (LinearMap.injective_iff_surjective.mpr hsurj)
  have hnot_surj : ¬ Function.Surjective ψ := by
    intro hsurj
    apply hnot_surjQ
    intro q
    obtain ⟨a, ha⟩ := Submodule.mkQ_surjective K q
    subst ha
    obtain ⟨b, hb⟩ := hsurj a
    refine ⟨K.mkQ b, ?_⟩
    have hcomm : ψQ (K.mkQ b) = K.mkQ (ψ b) := rfl
    rw [hcomm, hb]
  have hnot_inj : ¬ Function.Injective ψ :=
    fun hinj ↦ hnot_surj (LinearMap.injective_iff_surjective.mp hinj)
  have hker_ne : LinearMap.ker ψ ≠ ⊥ := by
    intro hbot
    exact hnot_inj ((LinearMap.ker_eq_bot).mp hbot)
  obtain ⟨w, hw_mem, hw_vec_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  rw [LinearMap.mem_ker] at hw_mem
  have hφw : MCᵀ *ᵥ w = μ • w := sub_eq_zero.mp hw_mem
  have hMT : Mᵀ.IsHurwitzStable := (isHurwitzStable_transpose_iff M).mpr hM
  have hμ_re : μ.re < 0 := by
    have hMCT : Mᵀ.map (algebraMap ℝ ℂ) = MCᵀ := by
      ext i j; rfl
    rw [← hMCT] at hφw
    exact (isHurwitzStable_iff_forall_eigenvector Mᵀ).mp hMT μ w hw_vec_ne hφw
  rw [Complex.sub_re] at hzμ_re
  linarith

/-- **Hurwitz stability of the $k$-fold Kronecker sum operator**: if `A : Matrix (Fin n) (Fin n) ℝ`
is Hurwitz stable and `1 ≤ k`, then `kronSumOp A k` is Hurwitz stable. -/
theorem IsHurwitzStable.kronSumOp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) :
    ∀ {k : ℕ}, 1 ≤ k → (PaperLib.Matrix.kronSumOp A k).IsHurwitzStable
  | 0, hk => absurd hk (Nat.not_succ_le_zero 0)
  | 1, _ => by
      rw [kronSumOp_succ, kronSumOp_zero, kronReindex_zero_left, zero_add]
      have h1 :
          Matrix.reindex (finCongr (Nat.pow_succ n 0).symm) (finCongr (Nat.pow_succ n 0).symm)
            (kronReindex (1 : Matrix (Fin (n ^ 0)) (Fin (n ^ 0)) ℝ) A) =
          Matrix.reindex (finCongr (Nat.pow_one n).symm) (finCongr (Nat.pow_one n).symm) A := by
        ext i j
        have hi_lt : i.val < n := i.isLt.trans_eq (Nat.pow_one n)
        have hj_lt : j.val < n := j.isLt.trans_eq (Nat.pow_one n)
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
          kronReindex_apply, Matrix.one_apply]
        have hi_div : (Fin.cast (Nat.pow_succ n 0) i).divNat = 0 :=
          Fin.ext (Nat.div_eq_of_lt hi_lt)
        have hj_div : (Fin.cast (Nat.pow_succ n 0) j).divNat = 0 :=
          Fin.ext (Nat.div_eq_of_lt hj_lt)
        rw [hi_div, hj_div, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
        congr 1
        · ext; exact Nat.mod_eq_of_lt hi_lt
        · ext; exact Nat.mod_eq_of_lt hj_lt
      rw [h1, isHurwitzStable_reindex_iff]
      exact hA
  | k + 2, _ => by
      rw [kronSumOp_succ, isHurwitzStable_reindex_iff]
      exact isHurwitzStable_kronReindex_one_add_one_kronReindex
        (IsHurwitzStable.kronSumOp hA (Nat.succ_pos k)) hA

/-- Every Hurwitz-stable real matrix `A` induces an invertible (`IsUnit`) Kronecker sum
`kronSumOp A k` for all `1 ≤ k`. -/
theorem IsHurwitzStable.isUnit_kronSumOp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) {k : ℕ} (hk : 1 ≤ k) :
    IsUnit (PaperLib.Matrix.kronSumOp A k) :=
  (IsHurwitzStable.kronSumOp hA hk).isUnit

/-- Every Hurwitz-stable real matrix `A` induces a bijective linear map
`(kronSumOp A k).mulVec` for all `1 ≤ k`. -/
theorem IsHurwitzStable.mulVec_bijective_kronSumOp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) {k : ℕ} (hk : 1 ≤ k) :
    Function.Bijective (PaperLib.Matrix.kronSumOp A k).mulVec :=
  (IsHurwitzStable.kronSumOp hA hk).mulVec_bijective

end KroneckerSumHurwitz

/-! ### 5. Concrete `Fin 2` Witness -/

section Witnesses

/-- Concrete `Fin 2` witness for `kronLyapunovOpSquare` and `kronSumOp`:
for the coupled Hurwitz-stable `2 × 2` matrix `A = [[-1, 1], [-1, -2]]` (`trace = -3`, `det = 3`),
1. `kronSumOp A 2` is Hurwitz stable and invertible (`IsUnit`),
2. `kronLyapunovOpSquare A 2` and `kronSumOp A 2` act identically on `kronPowVec x 2`, and
3. for every right-hand side `b : Fin (2 ^ 2) → ℝ`, the linear system `kronSumOp A 2 *ᵥ w = b`
   has a unique solution `w`. -/
private theorem exists_kronLyapunovOp_fin_two_witness :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsHurwitzStable ∧
      (kronSumOp A 2).IsHurwitzStable ∧
      IsUnit (kronSumOp A 2) ∧
      (∀ x : Fin 2 → ℝ,
        kronLyapunovOpSquare A 2 (by decide) *ᵥ kronPowVec x 2 =
          kronSumOp A 2 *ᵥ kronPowVec x 2) ∧
      (∀ b : Fin (2 ^ 2) → ℝ, ∃! w : Fin (2 ^ 2) → ℝ, kronSumOp A 2 *ᵥ w = b) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => -1 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => -2
  have htr : A.trace = -3 := by rw [Matrix.trace_fin_two]; norm_num [A]
  have hdet : A.det = 3 := by rw [Matrix.det_fin_two]; norm_num [A]
  have hA : A.IsHurwitzStable := by
    rw [isHurwitzStable_fin_two_iff, htr, hdet]; norm_num
  have hS : (kronSumOp A 2).IsHurwitzStable := IsHurwitzStable.kronSumOp hA (by decide)
  refine ⟨A, hA, hS, hS.isUnit, ?_, ?_⟩
  · intro x
    exact (kronSumOp_mulVec_kronPowVec_eq_kronLyapunovOpSquare A 2 (by decide) x).symm
  · intro b
    obtain ⟨w, hw⟩ := hS.mulVec_bijective.surjective b
    exact ⟨w, hw, fun w' hw' ↦ hS.mulVec_bijective.injective (hw'.trans hw.symm)⟩

end Witnesses

end PaperLib.Matrix

end
