module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.MonomialPower
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.Algebra.Order.Star.Real

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Symmetric Monomial Kronecker Lifting and Schur Stability

This module develops the recursive Kronecker–monomial transition, Moore–Penrose compression,
symmetric Kronecker matrix lifting, and Schur stability preservation on canonical `Matrix`
carriers:

1. **Iterative Kronecker–monomial transition and pseudoinverse**
   (`Matrix.monomialTransitionMat`, `Matrix.monomialTransitionPinv`): block lower-triangular
   recursive transition matrix $M_t(n, p)$ satisfying $M_t(n, p) x^{[p]} = x^{[p-1]} \otimes x$
   (`monomialTransitionMat_mulVec`), full column rank over any ring
   (`injective_mulVec_monomialTransitionMat`), and Moore–Penrose left inverse
   $L_t(n, p) M_t(n, p) = I$ (`monomialTransitionPinv_mul_self`).
2. **Iterative expansion and compression** (`Matrix.monomialExpansionMat`,
   `Matrix.monomialCompressionMat`): recursive matrices $M_e(n, p)$ and $M_c(n, p)$ satisfying
   $M_c(n, p) M_e(n, p) = I$ (`monomialCompressionMat_mul_expansionMat`),
   $M_e(n, p) x^{[p]} = x^{\otimes p}$ (`monomialExpansionMat_mulVec`), and
   $M_c(n, p) x^{\otimes p} = x^{[p]}$ (`monomialCompressionMat_mulVec`).
3. **Symmetric Kronecker matrix lifting and Schur stability** (`Matrix.symmetricLiftMat`): the
   degree-$j$ lifted matrix $\Phi^{[j]} = M_c(n, j) (\otimes^j \Phi) M_e(n, j)$, intertwining
   identity $M_e(n, j) \Phi^{[j]} = (\otimes^j \Phi) M_e(n, j)$
   (`monomialExpansionMat_mul_symmetricLiftMat`), power compatibility
   $(\Phi^{[j]})^k = M_c(n, j) (\otimes^j \Phi^k) M_e(n, j)$ (`symmetricLiftMat_pow`), trajectory
   lifting `(Φ ^ k *ᵥ x)^[j] = (Φ^[j] ^ k) *ᵥ x^[j]` (`monomialVec_pow_mulVec`), preservation of
   Schur stability for $j \ge 1$ (`IsSchurStable.symmetricLiftMat`), concrete `Fin 2` evaluations,
   and sharpness at $j = 0$ (`not_isSchurStable_symmetricLiftMat_zero`).

## Main declarations

- `Matrix.monomialTransitionMat`, `Matrix.monomialTransitionMat_mulVec`,
  `Matrix.injective_mulVec_monomialTransitionMat`, `Matrix.monomialTransitionPinv`,
  `Matrix.monomialTransitionPinv_mul_self`.
- `Matrix.monomialExpansionMat`, `Matrix.monomialCompressionMat`,
  `Matrix.monomialCompressionMat_mul_expansionMat`, `Matrix.monomialExpansionMat_mulVec`,
  `Matrix.monomialCompressionMat_mulVec`.
- `Matrix.symmetricLiftMat`, `Matrix.monomialExpansionMat_mul_symmetricLiftMat`,
  `Matrix.symmetricLiftMat_pow`, `Matrix.monomialVec_pow_mulVec`,
  `Matrix.IsSchurStable.symmetricLiftMat`, `Matrix.not_isSchurStable_symmetricLiftMat_zero`.
-/

public section

open Filter Topology
open scoped Kronecker Matrix

namespace Matrix

/-! ### 1. Iterative Kronecker–monomial transition, pseudoinverse, compression, and expansion -/

section TransitionAndCompression

/-- Lower-left block $M_z(n, p)$ of the recursive monomial transition matrix $M_t(n, p)$,
routing the $x_0$-prefixed tail monomials $x_0 \tilde{x}^{[p-1]}$ into the $0$-th entry of each
$n$-element Kronecker block of $\tilde{x}^{[p-1]} \otimes x$. -/
def monomialTransitionLowerLeft (R : Type*) [Semiring R] :
    ∀ (n p : ℕ), Matrix (Fin (monomialDim (n - 1) p.pred * n)) (Fin (monomialDim n p.pred)) R
  | _ + 2, _ + 2 =>
    Matrix.of fun r c ↦
      let p := finProdFinEquiv.symm r
      if p.2 = 0 ∧ finSumFinEquiv.symm c = Sum.inr p.1 then 1 else 0
  | _, _ => 0

private lemma monomialTransitionLowerLeft_mulVec {R : Type*} [CommSemiring R]
    (n q : ℕ) (x : Fin (n + 2) → R)
    (k : Fin (monomialDim (n + 1) (q + 1))) (i : Fin (n + 2)) :
    (monomialTransitionLowerLeft R (n + 2) (q + 2) *ᵥ
        (fun c ↦ x 0 * monomialVec x (q + 1) c)) (finProdFinEquiv (k, i)) =
      if i = 0 then monomialVec (Fin.tail x) (q + 1) k * x 0 else 0 := by
  rw [mulVec, dotProduct]
  change (∑ c : Fin (monomialDim (n + 2) (q + 1)),
      monomialTransitionLowerLeft R (n + 2) (q + 2) (finProdFinEquiv (k, i)) c *
        (x 0 * monomialVec x (q + 1) c)) =
    if i = 0 then monomialVec (Fin.tail x) (q + 1) k * x 0 else 0
  rw [← Equiv.sum_comp (finSumFinEquiv.trans (finCongr (monomialDim_succ_succ (n + 1) q).symm))
      (fun c ↦ monomialTransitionLowerLeft R (n + 2) (q + 2) (finProdFinEquiv (k, i)) c *
        (x 0 * monomialVec x (q + 1) c)),
    Fintype.sum_sum_type]
  let eCol := finSumFinEquiv.trans (finCongr (monomialDim_succ_succ (n + 1) q).symm)
  have hSymmInl : ∀ c₁ : Fin (monomialDim (n + 2) q),
      finSumFinEquiv.symm (eCol (Sum.inl c₁)) = Sum.inl c₁ :=
    fun _ ↦ (Equiv.symm_apply_eq finSumFinEquiv).mpr (Fin.ext rfl)
  have hSymmInr : ∀ k' : Fin (monomialDim (n + 1) (q + 1)),
      finSumFinEquiv.symm (eCol (Sum.inr k')) = Sum.inr k' :=
    fun _ ↦ (Equiv.symm_apply_eq finSumFinEquiv).mpr (Fin.ext rfl)
  have hleft :
      (∑ c₁ : Fin (monomialDim (n + 2) q),
        monomialTransitionLowerLeft R (n + 2) (q + 2) (finProdFinEquiv (k, i))
          (eCol (Sum.inl c₁)) *
          (x 0 * monomialVec x (q + 1) (eCol (Sum.inl c₁)))) = 0 :=
    Finset.sum_eq_zero fun c₁ _ ↦ by
      rw [monomialTransitionLowerLeft.eq_1]
      simp only [Matrix.of_apply, hSymmInl, reduceCtorEq, and_false, ↓reduceIte, zero_mul]
  rw [hleft, zero_add]
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte]
    have hsum :
        (∑ x_1 : Fin (monomialDim (n + 1) (q + 1)),
          monomialTransitionLowerLeft R (n + 2) (q + 2) (finProdFinEquiv (k, 0))
            (eCol (Sum.inr x_1)) *
            (x 0 * monomialVec x (q + 1) (eCol (Sum.inr x_1)))) =
        ∑ x_1 : Fin (monomialDim (n + 1) (q + 1)),
          (if x_1 = k then x 0 * monomialVec x (q + 1) (eCol (Sum.inr x_1)) else 0) := by
      refine Finset.sum_congr rfl fun x_1 _ ↦ ?_
      rw [monomialTransitionLowerLeft.eq_1]
      simp only [Matrix.of_apply, Equiv.symm_apply_apply, hSymmInr, true_and, Sum.inr.injEq,
        ite_mul, one_mul, zero_mul]
    rw [hsum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsub : (finCongr (monomialDim_succ_succ (n + 1) q)) (eCol (Sum.inr k)) =
        Fin.natAdd _ k := Fin.ext rfl
    rw [monomialVec_succ_succ, Function.comp_apply, hsub, Fin.append_right, mul_comm]
  · simp only [hi, ↓reduceIte]
    exact Finset.sum_eq_zero fun k' _ ↦ by
      rw [monomialTransitionLowerLeft.eq_1]
      simp only [Matrix.of_apply, Equiv.symm_apply_apply, hi, false_and, ↓reduceIte, zero_mul]

/-- Embeds a smaller transition matrix `M : Matrix (Fin (kDim * n')) (Fin cDim) R` into the
lower-right block $M_{t0}$ by inserting a zero row at the top of each `(n' + 1)`-row block. -/
private def embedLowerRight {R : Type*} [Zero R] (kDim n' cDim : ℕ)
    (M : Matrix (Fin (kDim * n')) (Fin cDim) R) :
    Matrix (Fin (kDim * (n' + 1))) (Fin cDim) R :=
  Matrix.of fun r c ↦
    let p := finProdFinEquiv.symm r
    Fin.cases 0 (fun i' ↦ M (finProdFinEquiv (p.1, i')) c) p.2

private lemma embedLowerRight_mulVec {R : Type*} [Semiring R] (kDim n' cDim : ℕ)
    (M : Matrix (Fin (kDim * n')) (Fin cDim) R) (w : Fin cDim → R)
    (k : Fin kDim) (i : Fin (n' + 1)) :
    (embedLowerRight kDim n' cDim M *ᵥ w) (finProdFinEquiv (k, i)) =
      Fin.cases 0 (fun i' ↦ (M *ᵥ w) (finProdFinEquiv (k, i'))) i := by
  rw [mulVec, dotProduct]
  change (∑ x, Fin.cases 0
      (fun i' ↦ M (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv (k, i))).1, i')) x)
      (finProdFinEquiv.symm (finProdFinEquiv (k, i))).2 * w x) =
    Fin.cases 0 (fun i' ↦ (M *ᵥ w) (finProdFinEquiv (k, i'))) i
  rw [Equiv.symm_apply_apply]
  rcases i with ⟨_ | i', hi⟩
  · simp only [Fin.zero_eta, Fin.cases_zero, zero_mul, Finset.sum_const_zero]
  · rfl

private lemma embedLowerRight_mulVec_injective {R : Type*} [Ring R] (kDim n' cDim : ℕ)
    {M : Matrix (Fin (kDim * n')) (Fin cDim) R} (hM : Function.Injective M.mulVec) :
    Function.Injective (embedLowerRight kDim n' cDim M).mulVec := by
  intro v w hvw
  have hMv : M *ᵥ v = M *ᵥ w := by
    ext r
    obtain ⟨⟨k, i'⟩, rfl⟩ := finProdFinEquiv.surjective r
    have hi := congrFun hvw (finProdFinEquiv (k, i'.succ))
    simpa [embedLowerRight_mulVec] using hi
  exact hM hMv

/-- Recursive Kronecker–monomial transition matrix $M_t(n, p)$ mapping $x^{[p]}$ to
$x^{[p-1]} \otimes x$ for `n ≥ 1, p ≥ 1`, initialized by $M_t(1, p) = 1$ and $M_t(n, 1) = 1$
and satisfying the block lower-triangular recurrence
$M_t(n, p) = \begin{bmatrix} M_t(n, p-1) & O \\ M_z(n, p) & M_{t0}(n, p) \end{bmatrix}$. -/
def monomialTransitionMat (R : Type*) [Semiring R] :
    ∀ (n p : ℕ), Matrix (Fin (monomialDim n p.pred * n)) (Fin (monomialDim n p)) R
  | 0, _ => 0
  | _ + 1, 0 => 0
  | 1, _ + 1 =>
    Matrix.reindex
      (finCongr (by rw [Nat.pred_succ, monomialDim_one, Nat.one_mul]))
      (finCongr (monomialDim_one _).symm)
      (1 : Matrix (Fin 1) (Fin 1) R)
  | n + 2, 1 =>
    Matrix.reindex
      (finCongr (by rw [Nat.pred_succ, monomialDim_zero_right, Nat.one_mul]))
      (finCongr (monomialDim_one_right (n + 2)).symm)
      (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
  | n + 2, p + 2 =>
    Matrix.reindex
      (finSumFinEquiv.trans (finCongr (Nat.add_mul _ _ _).symm))
      finSumFinEquiv
      (Matrix.fromBlocks
        (monomialTransitionMat R (n + 2) (p + 1))
        0
        (monomialTransitionLowerLeft R (n + 2) (p + 2))
        (embedLowerRight (monomialDim (n + 1) (p + 1)) (n + 1) (monomialDim (n + 1) (p + 2))
          (monomialTransitionMat R (n + 1) (p + 2))))

/-- Lower-right block $M_{t0}(n, p)$ of the recursive monomial transition matrix $M_t(n, p)$. -/
def monomialTransitionLowerRight (R : Type*) [Semiring R] (n p : ℕ) :
    Matrix (Fin (monomialDim (n - 1) p.pred * n)) (Fin (monomialDim (n - 1) p)) R :=
  match n with
  | 0 => 0
  | n' + 1 =>
    embedLowerRight (monomialDim n' p.pred) n' (monomialDim n' p)
      (monomialTransitionMat R n' p)

/-- Single-variable transition matrix `monomialTransitionMat R 1 (p + 1)` is the reindexed `1 × 1`
identity matrix. -/
theorem monomialTransitionMat_one_succ (R : Type*) [Semiring R] (p : ℕ) :
    monomialTransitionMat R 1 (p + 1) =
      Matrix.reindex
        (finCongr (by rw [Nat.pred_succ, monomialDim_one, Nat.one_mul]))
        (finCongr (monomialDim_one (p + 1)).symm)
        (1 : Matrix (Fin 1) (Fin 1) R) := by
  rw [monomialTransitionMat.eq_3]

/-- Degree-one transition matrix `monomialTransitionMat R n 1` is the reindexed identity matrix. -/
theorem monomialTransitionMat_one_right (R : Type*) [Semiring R] (n : ℕ) :
    monomialTransitionMat R n 1 =
      Matrix.reindex
        (finCongr (by rw [Nat.pred_succ, monomialDim_zero_right, Nat.one_mul]))
        (finCongr (monomialDim_one_right n).symm)
        (1 : Matrix (Fin n) (Fin n) R) := by
  rcases n with _ | _ | n
  · ext i; exact Fin.elim0 i
  · rw [monomialTransitionMat_one_succ]
  · rw [monomialTransitionMat.eq_4]

/-- Recursive block decomposition of `monomialTransitionMat R (n + 2) (p + 2)`. -/
theorem monomialTransitionMat_succ_succ (R : Type*) [Semiring R] (n p : ℕ) :
    monomialTransitionMat R (n + 2) (p + 2) =
      Matrix.reindex
        (finSumFinEquiv.trans (finCongr (Nat.add_mul _ _ _).symm))
        finSumFinEquiv
        (Matrix.fromBlocks
          (monomialTransitionMat R (n + 2) (p + 1))
          0
          (monomialTransitionLowerLeft R (n + 2) (p + 2))
          (monomialTransitionLowerRight R (n + 2) (p + 2))) := by
  rw [monomialTransitionMat.eq_5]; rfl

private lemma reindex_mulVec {R m₁ m₂ n₁ n₂ : Type*} [Semiring R] [Fintype n₁] [Fintype n₂]
    (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) (A : Matrix m₁ n₁ R) (v : n₂ → R) :
    Matrix.reindex e₁ e₂ A *ᵥ v = (A *ᵥ (v ∘ e₂)) ∘ e₁.symm := by
  ext i
  simp only [mulVec, dotProduct, Function.comp_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  simpa only [Equiv.symm_apply_apply] using
    (Equiv.sum_comp e₂ (fun b ↦ A (e₁.symm i) (e₂.symm b) * v b)).symm

private lemma vecKron_monomialVec_succ {R : Type*} [MulOneClass R] (n p : ℕ)
    (x : Fin (n + 2) → R)
    (s : Fin (monomialDim (n + 2) p * (n + 2)) ⊕ Fin (monomialDim (n + 1) (p + 1) * (n + 2))) :
    vecKron (monomialVec x (p + 1)) x
        ((finSumFinEquiv.trans (finCongr (Nat.add_mul
          (monomialDim (n + 2) p) (monomialDim (n + 1) (p + 1)) (n + 2)).symm)) s) =
      Sum.elim
        (vecKron (fun k ↦ x 0 * monomialVec x p k) x)
        (vecKron (monomialVec (Fin.tail x) (p + 1)) x) s := by
  rcases s with r | r <;> obtain ⟨⟨k, i⟩, rfl⟩ := finProdFinEquiv.surjective r
  · have hEq :
        ((finSumFinEquiv.trans (finCongr (Nat.add_mul
            (monomialDim (n + 2) p) (monomialDim (n + 1) (p + 1)) (n + 2)).symm))
            (Sum.inl (finProdFinEquiv (k, i))) :
          Fin (monomialDim (n + 2) (p + 1) * (n + 2))) =
        finProdFinEquiv
          ((finCongr (monomialDim_succ_succ (n + 1) p)).symm (Fin.castAdd _ k), i) := by
      ext; simp
    rw [hEq, vecKron_apply_finProdFinEquiv, monomialVec_succ_succ, Function.comp_apply,
      Equiv.apply_symm_apply, Fin.append_left, Sum.elim_inl, vecKron_apply_finProdFinEquiv]
  · have hEq :
        ((finSumFinEquiv.trans (finCongr (Nat.add_mul
            (monomialDim (n + 2) p) (monomialDim (n + 1) (p + 1)) (n + 2)).symm))
            (Sum.inr (finProdFinEquiv (k, i))) :
          Fin (monomialDim (n + 2) (p + 1) * (n + 2))) =
        finProdFinEquiv
          ((finCongr (monomialDim_succ_succ (n + 1) p)).symm (Fin.natAdd _ k), i) := by
      ext; simp; ring
    rw [hEq, vecKron_apply_finProdFinEquiv, monomialVec_succ_succ, Function.comp_apply,
      Equiv.apply_symm_apply, Fin.append_right, Sum.elim_inr, vecKron_apply_finProdFinEquiv]

private def transitionMatSucc (R : Type*) [Semiring R] (n p : ℕ) :
    Matrix (Fin (monomialDim n p * n)) (Fin (monomialDim n (p + 1))) R :=
  monomialTransitionMat R n (p + 1)

private lemma transitionMatSucc_succ_succ (R : Type*) [Semiring R] (n p : ℕ) :
    transitionMatSucc R (n + 2) (p + 1) =
      Matrix.reindex
        (finSumFinEquiv.trans (finCongr (Nat.add_mul
          (monomialDim (n + 2) p) (monomialDim (n + 1) (p + 1)) (n + 2)).symm))
        finSumFinEquiv
        (Matrix.fromBlocks
          (transitionMatSucc R (n + 2) p)
          0
          (monomialTransitionLowerLeft R (n + 2) (p + 2))
          (embedLowerRight (monomialDim (n + 1) (p + 1)) (n + 1) (monomialDim (n + 1) (p + 2))
            (transitionMatSucc R (n + 1) (p + 1)))) := by
  ext r c
  exact congrFun (congrFun (monomialTransitionMat.eq_5 R n p) r) c

/-- Fundamental transition identity $M_t(n, p) *ᵥ x^{[p]} = \mathrm{vecKron}(x^{[p-1]}, x)$
for `n ≥ 1` and `p ≥ 1`. -/
theorem monomialTransitionMat_mulVec {R : Type*} [CommSemiring R] :
    ∀ {n p : ℕ}, 1 ≤ n → 1 ≤ p → ∀ (x : Fin n → R),
      monomialTransitionMat R n p *ᵥ monomialVec x p =
        vecKron (monomialVec x p.pred) x
  | 0, _, hn, _, _ => absurd hn (by omega)
  | _ + 1, 0, _, hp, _ => absurd hp (by omega)
  | 1, p + 1, _, _, x => by
    rw [monomialTransitionMat_one_succ, reindex_mulVec]
    ext k
    have hk : k.val = 0 := by
      have hdim : monomialDim 1 (p + 1).pred * 1 = 1 := by
        rw [Nat.pred_succ, monomialDim_one, Nat.one_mul]
      have := k.isLt; omega
    let k0 : Fin (monomialDim 1 (p + 1).pred * 1) :=
      ⟨0, by rw [Nat.pred_succ, monomialDim_one, Nat.one_mul]; exact Nat.zero_lt_one⟩
    obtain rfl : k = k0 := Fin.ext hk
    let z1p : Fin (monomialDim 1 p) := ⟨0, monomialDim_pos (le_refl 1)⟩
    have hArg :
        (finCongr (monomialDim_succ_succ 0 p))
          ((finCongr (monomialDim_one (p + 1)).symm)
            ((finCongr (by rw [Nat.pred_succ, monomialDim_one, Nat.one_mul] :
              1 = monomialDim 1 (p + 1).pred * 1)).symm k0)) =
        Fin.castAdd (monomialDim 0 (p + 1)) z1p := Fin.ext rfl
    have hpair : finProdFinEquiv.symm k0 =
        (⟨0, by rw [Nat.pred_succ, monomialDim_one]; exact Nat.zero_lt_one⟩, 0) :=
      (Equiv.symm_apply_eq finProdFinEquiv).mpr (Fin.ext rfl)
    simp only [Function.comp_apply, Matrix.one_mulVec, monomialVec_succ_succ,
      vecKron_apply, hpair, Nat.pred_succ]
    rw [hArg, Fin.append_left, mul_comm]
  | n + 2, 1, _, _, x => by
    have hdim1 : monomialDim (n + 2) (1 : ℕ).pred * (n + 2) = n + 2 := by
      rw [Nat.pred_succ, monomialDim_zero_right, Nat.one_mul]
    ext k
    obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective k
    have hlt : i₁.val < monomialDim (n + 2) 0 := i₁.isLt
    rw [monomialDim_zero_right] at hlt
    have hi₁ : i₁.val = 0 := by omega
    have hi₁_eq : i₁ = ⟨0, by rw [Nat.pred_succ, monomialDim_zero_right]; exact Nat.zero_lt_one⟩ :=
      Fin.ext hi₁
    rw [monomialTransitionMat_one_right, reindex_mulVec, Function.comp_apply, Matrix.one_mulVec,
      Function.comp_apply, monomialVec_one, vecKron_apply_finProdFinEquiv]
    change x ((finCongr (monomialDim_one_right (n + 2)))
        ((finCongr (monomialDim_one_right (n + 2)).symm)
          ((finCongr hdim1) (finProdFinEquiv (i₁, i₂))))) =
      monomialVec x 0 i₁ * x i₂
    rw [monomialVec_zero_right, one_mul, hi₁_eq]
    congr 1
  | n + 2, p + 2, _, _, x => by
    let eRow := finSumFinEquiv.trans (finCongr (Nat.add_mul
      (monomialDim (n + 2) p) (monomialDim (n + 1) (p + 1)) (n + 2)).symm)
    let eCol := finSumFinEquiv.trans
      (finCongr (monomialDim_succ_succ (n + 1) (p + 1)).symm)
    have hcol :
        monomialVec x (p + 2) ∘ eCol =
          Sum.elim (fun k ↦ x 0 * monomialVec x (p + 1) k)
            (monomialVec (Fin.tail x) (p + 2)) := by
      ext s
      rcases s with k | k
      · simp only [eCol, Equiv.coe_trans, Function.comp_apply, monomialVec_succ_succ]
        have hCast : finCongr (monomialDim_succ_succ (n + 1) (p + 1))
            ((finCongr (monomialDim_succ_succ (n + 1) (p + 1)).symm)
              (finSumFinEquiv (Sum.inl k))) = Fin.castAdd _ k := Fin.ext rfl
        rw [hCast, Fin.append_left]; rfl
      · simp only [eCol, Equiv.coe_trans, Function.comp_apply, monomialVec_succ_succ]
        have hNat : finCongr (monomialDim_succ_succ (n + 1) (p + 1))
            ((finCongr (monomialDim_succ_succ (n + 1) (p + 1)).symm)
              (finSumFinEquiv (Sum.inr k))) = Fin.natAdd _ k := Fin.ext rfl
        rw [hNat, Fin.append_right]; rfl
    have hstep :
        transitionMatSucc R (n + 2) (p + 1) *ᵥ monomialVec x (p + 2) =
          (Matrix.fromBlocks
              (transitionMatSucc R (n + 2) p)
              0
              (monomialTransitionLowerLeft R (n + 2) (p + 2))
              (embedLowerRight (monomialDim (n + 1) (p + 1)) (n + 1) (monomialDim (n + 1) (p + 2))
                (transitionMatSucc R (n + 1) (p + 1))) *ᵥ
            Sum.elim (fun k ↦ x 0 * monomialVec x (p + 1) k)
              (monomialVec (Fin.tail x) (p + 2))) ∘ eRow.symm := by
      ext r
      simp only [mulVec, dotProduct]
      rw [← Equiv.sum_comp eCol]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hMat : transitionMatSucc R (n + 2) (p + 1) r (eCol s) =
          Matrix.fromBlocks
            (transitionMatSucc R (n + 2) p)
            0
            (monomialTransitionLowerLeft R (n + 2) (p + 2))
            (embedLowerRight (monomialDim (n + 1) (p + 1)) (n + 1) (monomialDim (n + 1) (p + 2))
              (transitionMatSucc R (n + 1) (p + 1))) (eRow.symm r) s := by
        rw [transitionMatSucc_succ_succ]
        change (Matrix.fromBlocks
            (transitionMatSucc R (n + 2) p)
            0
            (monomialTransitionLowerLeft R (n + 2) (p + 2))
            (embedLowerRight (monomialDim (n + 1) (p + 1)) (n + 1) (monomialDim (n + 1) (p + 2))
              (transitionMatSucc R (n + 1) (p + 1))))
          (((finSumFinEquiv.trans (finCongr _)).symm) r) (finSumFinEquiv.symm (eCol s)) = _
        have hs : finSumFinEquiv.symm (eCol s) = s :=
          (Equiv.symm_apply_eq finSumFinEquiv).mpr (Fin.ext rfl)
        exact congrArg (Matrix.fromBlocks _ _ _ _ _) hs
      have hVec : monomialVec x (p + 2) (eCol s) =
          Sum.elim (fun k ↦ x 0 * monomialVec x (p + 1) k)
            (monomialVec (Fin.tail x) (p + 2)) s := congrFun hcol s
      rw [hMat, hVec]
    change transitionMatSucc R (n + 2) (p + 1) *ᵥ monomialVec x (p + 2) =
      vecKron (monomialVec x (p + 1)) x
    rw [hstep, fromBlocks_mulVec]
    ext r
    obtain ⟨s, rfl⟩ := eRow.surjective r
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [vecKron_monomialVec_succ n p x s]
    rcases s with r₁ | r₂ <;> obtain ⟨⟨k, i⟩, rfl⟩ := finProdFinEquiv.surjective (by assumption)
    · simp only [Sum.elim_comp_inl, Sum.elim_inl, Matrix.zero_mulVec, add_zero,
        vecKron_apply_finProdFinEquiv]
      have hsmul : (fun c ↦ x 0 * monomialVec x (p + 1) c) = x 0 • monomialVec x (p + 1) := rfl
      rw [hsmul, mulVec_smul, Pi.smul_apply, smul_eq_mul]
      change x 0 * (monomialTransitionMat R (n + 2) (p + 1) *ᵥ monomialVec x (p + 1))
          (finProdFinEquiv (k, i)) = _
      rw [monomialTransitionMat_mulVec (by omega) (by omega) x]
      simp only [Nat.pred_succ, vecKron_apply_finProdFinEquiv, mul_assoc]
    · simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr, Pi.add_apply,
        vecKron_apply_finProdFinEquiv]
      have hll := monomialTransitionLowerLeft_mulVec n p x k i
      change (monomialTransitionLowerLeft R (n + 2) (p + 2) *ᵥ
          (fun c ↦ x 0 * monomialVec x (p + 1) c)) (finProdFinEquiv (k, i)) +
        (embedLowerRight (monomialDim (n + 1) (p + 1)) (n + 1) (monomialDim (n + 1) (p + 2))
          (transitionMatSucc R (n + 1) (p + 1)) *ᵥ
          monomialVec (Fin.tail x) (p + 2)) (finProdFinEquiv (k, i)) = _
      rw [hll, embedLowerRight_mulVec]
      rcases i with ⟨_ | i', hi⟩
      · change (if (0 : Fin (n + 2)) = 0 then monomialVec (Fin.tail x) (p + 1) k * x 0 else 0) +
          0 = monomialVec (Fin.tail x) (p + 1) k * x 0
        simp
      · rw [ite_eq_right (fun h ↦ by simp [Fin.ext_iff] at h), zero_add]
        change (monomialTransitionMat R (n + 1) (p + 2) *ᵥ monomialVec (Fin.tail x) (p + 2))
          (finProdFinEquiv (k, ⟨i', Nat.succ_lt_succ_iff.mp hi⟩)) = _
        rw [monomialTransitionMat_mulVec (by omega) (by omega) (Fin.tail x)]
        simp only [Nat.pred_succ, vecKron_apply_finProdFinEquiv]; rfl

private lemma reindex_mulVec_injective {R m₁ m₂ n₁ n₂ : Type*} [Semiring R]
    [Fintype n₁] [Fintype n₂] (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) {A : Matrix m₁ n₁ R}
    (hA : Function.Injective A.mulVec) :
    Function.Injective (Matrix.reindex e₁ e₂ A).mulVec := by
  intro v w hvw
  have h1 : A *ᵥ (v ∘ e₂) = A *ᵥ (w ∘ e₂) := by
    ext i
    have hvi := congrFun hvw (e₁ i)
    rw [reindex_mulVec, Function.comp_apply, Equiv.symm_apply_apply,
      reindex_mulVec, Function.comp_apply, Equiv.symm_apply_apply] at hvi
    exact hvi
  have h3 := hA h1
  ext j
  have hj := congrFun h3 (e₂.symm j)
  simpa using hj

private lemma fromBlocks_mulVec_injective_of_zero₁₂ {R m₁ m₂ n₁ n₂ : Type*} [Ring R]
    [Fintype n₁] [Fintype n₂] {A : Matrix m₁ n₁ R} {C : Matrix m₂ n₁ R} {D : Matrix m₂ n₂ R}
    (hA : Function.Injective A.mulVec) (hD : Function.Injective D.mulVec) :
    Function.Injective (Matrix.fromBlocks A 0 C D).mulVec := by
  intro x y hxy; rw [fromBlocks_mulVec, fromBlocks_mulVec] at hxy
  have hAx : A *ᵥ (x ∘ Sum.inl) = A *ᵥ (y ∘ Sum.inl) := by
    ext i
    have hi := congrFun hxy (Sum.inl i)
    simpa using hi
  have hinl : x ∘ Sum.inl = y ∘ Sum.inl := hA hAx
  have h2' : C *ᵥ (x ∘ Sum.inl) + D *ᵥ (x ∘ Sum.inr) =
      C *ᵥ (y ∘ Sum.inl) + D *ᵥ (y ∘ Sum.inr) := by
    ext i
    have hi := congrFun hxy (Sum.inr i)
    simpa using hi
  rw [hinl] at h2'
  have hinr : x ∘ Sum.inr = y ∘ Sum.inr := hD (add_left_cancel h2')
  ext s; rcases s with s | s <;> [exact congrFun hinl s; exact congrFun hinr s]

/-- Full column rank of $M_t(n, p)$: `Function.Injective (monomialTransitionMat R n p).mulVec`
over any ring `R` (in particular, any integral domain) for `n ≥ 1` and `p ≥ 1`. -/
theorem injective_mulVec_monomialTransitionMat (R : Type*) [Ring R] :
    ∀ {n p : ℕ}, 1 ≤ n → 1 ≤ p → Function.Injective (monomialTransitionMat R n p).mulVec
  | 0, _, hn, _ => absurd hn (by omega)
  | _ + 1, 0, _, hp => absurd hp (by omega)
  | 1, p + 1, _, _ => by
    rw [monomialTransitionMat_one_succ]
    exact reindex_mulVec_injective _ _ (by simp [Function.Injective])
  | n + 2, 1, _, _ => by
    rw [monomialTransitionMat_one_right]
    exact reindex_mulVec_injective _ _ (by simp [Function.Injective])
  | n + 2, p + 2, _, _ => by
    rw [monomialTransitionMat_succ_succ]
    exact reindex_mulVec_injective _ _
      (fromBlocks_mulVec_injective_of_zero₁₂
        (injective_mulVec_monomialTransitionMat R (by omega) (by omega))
        (embedLowerRight_mulVec_injective _ _ _
          (injective_mulVec_monomialTransitionMat R (by omega) (by omega))))

/-- Moore–Penrose pseudoinverse $L_t(n, p) = M_t(n, p)^+$ of the monomial transition matrix over
any star-ordered field `R` (including `ℝ`). -/
@[expose] noncomputable def monomialTransitionPinv (R : Type*) [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] (n p : ℕ) :
    Matrix (Fin (monomialDim n p)) (Fin (monomialDim n p.pred * n)) R :=
  (monomialTransitionMat R n p).pinv

/-- Definitional unfolding of `Matrix.monomialTransitionPinv`. -/
theorem monomialTransitionPinv_def (R : Type*) [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] (n p : ℕ) :
    monomialTransitionPinv R n p = (monomialTransitionMat R n p).pinv := rfl

private lemma pinv_mul_self_of_mulVec_injective {R m n : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n R} (hA : Function.Injective A.mulVec) :
    A.pinv * A = 1 := by
  have hdet : IsUnit (Aᴴ * A).det :=
    (isUnit_iff_isUnit_det _).mp ((isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hA)
  rw [pinv_eq_of_mulVec_injective hA, Matrix.mul_assoc, (Aᴴ * A).nonsing_inv_mul hdet]

/-- Left-inverse property $L_t(n, p) * M_t(n, p) = 1$ over any star-ordered field `R`
(including `ℝ`) for `n ≥ 1` and `p ≥ 1`. -/
theorem monomialTransitionPinv_mul_self (R : Type*) [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    monomialTransitionPinv R n p * monomialTransitionMat R n p = 1 :=
  pinv_mul_self_of_mulVec_injective (injective_mulVec_monomialTransitionMat R hn hp)

/-- Iterative monomial expansion matrix $M_e(n, p) : \mathrm{Matrix}(\mathrm{Fin}(n^p),
\mathrm{Fin}(\sigma(n, p)), R)$ satisfying $M_e(n, 0) = 1$, $M_e(n, 1) = 1$, and
$M_e(n, p + 1) = (M_e(n, p) \otimes I_n) M_t(n, p + 1)$. -/
@[expose] def monomialExpansionMat (R : Type*) [Semiring R] (n : ℕ) :
    ∀ p : ℕ, Matrix (Fin (n ^ p)) (Fin (monomialDim n p)) R
  | 0 =>
    Matrix.reindex (finCongr rfl) (finCongr (monomialDim_zero_right n).symm)
      (1 : Matrix (Fin 1) (Fin 1) R)
  | p + 1 => kronMat (monomialExpansionMat R n p) 1 * monomialTransitionMat R n (p + 1)

/-- Zeroth expansion matrix `monomialExpansionMat R n 0` is the reindexed `1 × 1` identity. -/
theorem monomialExpansionMat_zero (R : Type*) [Semiring R] (n : ℕ) :
    monomialExpansionMat R n 0 =
      Matrix.reindex (finCongr rfl) (finCongr (monomialDim_zero_right n).symm)
        (1 : Matrix (Fin 1) (Fin 1) R) := rfl

/-- Recursive step
`monomialExpansionMat R n (p + 1) = kronMat (monomialExpansionMat R n p) 1 *`
`monomialTransitionMat R n (p + 1)`. -/
theorem monomialExpansionMat_succ (R : Type*) [Semiring R] (n p : ℕ) :
    monomialExpansionMat R n (p + 1) =
      kronMat (monomialExpansionMat R n p) 1 * monomialTransitionMat R n (p + 1) := rfl

private lemma reindex_mul_reindex_eq {R m₁ m₂ m₃ n₁ n₂ n₃ : Type*} [Semiring R]
    [Fintype m₂] [Fintype n₂] (e₁ : m₁ ≃ n₁) (e₂ : m₂ ≃ n₂) (e₃ : m₃ ≃ n₃)
    (A : Matrix m₁ m₂ R) (B : Matrix m₂ m₃ R) :
    Matrix.reindex e₁ e₂ A * Matrix.reindex e₂ e₃ B = Matrix.reindex e₁ e₃ (A * B) :=
  submatrix_mul_equiv A B e₁.symm e₂.symm e₃.symm

private lemma kronMat_one_left {R : Type*} [CommSemiring R] {a b n : ℕ}
    (ha : 1 = a) (hb : 1 = b) (hna : a * n = n) (hnb : b * n = n)
    (A : Matrix (Fin a) (Fin b) R) (hA : A (finCongr ha 0) (finCongr hb 0) = 1)
    (B : Matrix (Fin n) (Fin n) R) :
    kronMat A B = Matrix.reindex (finCongr hna).symm (finCongr hnb).symm B := by
  subst ha hb
  simp only [finCongr_refl, Equiv.refl_apply] at hA
  ext i j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  have hi₁ : i₁ = 0 := Fin.eq_zero i₁; have hj₁ : j₁ = 0 := Fin.eq_zero j₁
  subst hi₁ hj₁
  have ha0 : ∀ x : Fin n, (finCongr hna) (finProdFinEquiv ((0 : Fin 1), x)) = x :=
    fun x ↦ Fin.ext (by simp)
  have hb0 : ∀ x : Fin n, (finCongr hnb) (finProdFinEquiv ((0 : Fin 1), x)) = x :=
    fun x ↦ Fin.ext (by simp)
  rw [kronMat_apply_finProdFinEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, ha0, hb0, hA, one_mul]

/-- First expansion matrix `monomialExpansionMat R n 1` is the reindexed `n × n` identity. -/
theorem monomialExpansionMat_one (R : Type*) [CommSemiring R] (n : ℕ) :
    monomialExpansionMat R n 1 =
      Matrix.reindex (finCongr (Nat.one_mul n).symm) (finCongr (monomialDim_one_right n).symm)
        (1 : Matrix (Fin n) (Fin n) R) := by
  rcases n with _ | n
  · ext i; exact Fin.elim0 i
  · have hdim0 : monomialDim (n + 1) 0 * (n + 1) = n + 1 := by
      rw [monomialDim_zero_right, Nat.one_mul]
    have h00 : monomialExpansionMat R (n + 1) 0
        (finCongr rfl 0) (finCongr (monomialDim_zero_right (n + 1)).symm 0) = 1 := by
      rw [monomialExpansionMat_zero]
      exact Matrix.one_apply_eq 0
    have hk := kronMat_one_left rfl (monomialDim_zero_right (n + 1)).symm
      (Nat.one_mul (n + 1)) hdim0 (monomialExpansionMat R (n + 1) 0) h00
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    have hk_entry : ∀ (r : Fin ((n + 1) ^ 0 * (n + 1)))
        (c : Fin (monomialDim (n + 1) 0 * (n + 1))),
        kronMat (monomialExpansionMat R (n + 1) 0)
            (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) r c =
          if (finCongr (Nat.one_mul (n + 1))) r = (finCongr hdim0) c then 1 else 0 := by
      intro r c
      have h1 := congrFun (congrFun hk r) c
      refine h1.trans ?_
      rw [Matrix.reindex_apply]
      exact Matrix.one_apply
    have ht_entry : ∀ (c : Fin (monomialDim (n + 1) 0 * (n + 1)))
        (s : Fin (monomialDim (n + 1) (0 + 1))),
        transitionMatSucc R (n + 1) 0 c s =
          if (finCongr hdim0) c = (finCongr (monomialDim_one_right (n + 1))) s then 1 else 0 := by
      intro c s
      change monomialTransitionMat R (n + 1) 1 c s = _
      rw [monomialTransitionMat_one_right, Matrix.reindex_apply]
      exact Matrix.one_apply
    rw [monomialExpansionMat_succ]
    ext i j
    change (kronMat (monomialExpansionMat R (n + 1) 0)
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
      transitionMatSucc R (n + 1) 0) ((finCongr (pow_succ (n + 1) 0)) i) j =
      Matrix.reindex (finCongr (Nat.one_mul (n + 1)).symm)
        (finCongr (monomialDim_one_right (n + 1)).symm)
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j
    have hmul : (kronMat (monomialExpansionMat R (n + 1) 0)
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
      transitionMatSucc R (n + 1) 0) ((finCongr (pow_succ (n + 1) 0)) i) j =
      ∑ c : Fin (monomialDim (n + 1) 0 * (n + 1)),
        kronMat (monomialExpansionMat R (n + 1) 0)
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) ((finCongr (pow_succ (n + 1) 0)) i) c *
        transitionMatSucc R (n + 1) 0 c j :=
      Matrix.mul_apply
    rw [hmul, Matrix.reindex_apply]
    change (∑ c, kronMat (monomialExpansionMat R (n + 1) 0)
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) ((finCongr (pow_succ (n + 1) 0)) i) c *
      transitionMatSucc R (n + 1) 0 c j) =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
        ((finCongr (Nat.one_mul (n + 1)).symm).symm i)
        ((finCongr (monomialDim_one_right (n + 1)).symm).symm j)
    rw [Matrix.one_apply]
    simp_rw [hk_entry, ht_entry, ite_mul, one_mul, zero_mul]
    rw [← Equiv.sum_comp (finCongr hdim0).symm]
    simp only [Equiv.apply_symm_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    congr 1

/-- Iterative monomial compression matrix $M_c(n, p) : \mathrm{Matrix}(\mathrm{Fin}(\sigma(n, p)),
\mathrm{Fin}(n^p), R)$ over a star-ordered field `R` (including `ℝ`), satisfying $M_c(n, 0) = 1$,
$M_c(n, 1) = 1$, and $M_c(n, p + 1) = L_t(n, p + 1) (M_c(n, p) \otimes I_n)$. -/
@[expose] noncomputable def monomialCompressionMat (R : Type*) [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] (n : ℕ) :
    ∀ p : ℕ, Matrix (Fin (monomialDim n p)) (Fin (n ^ p)) R
  | 0 =>
    Matrix.reindex (finCongr (monomialDim_zero_right n).symm) (finCongr rfl)
      (1 : Matrix (Fin 1) (Fin 1) R)
  | p + 1 => monomialTransitionPinv R n (p + 1) * kronMat (monomialCompressionMat R n p) 1

/-- Zeroth compression matrix `monomialCompressionMat R n 0` is the reindexed `1 × 1` identity. -/
theorem monomialCompressionMat_zero (R : Type*) [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] (n : ℕ) :
    monomialCompressionMat R n 0 =
      Matrix.reindex (finCongr (monomialDim_zero_right n).symm) (finCongr rfl)
        (1 : Matrix (Fin 1) (Fin 1) R) := rfl

/-- Recursive step
`monomialCompressionMat R n (p + 1) = L_t(n, p + 1) * kronMat (monomialCompressionMat R n p) 1`. -/
theorem monomialCompressionMat_succ (R : Type*) [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] (n p : ℕ) :
    monomialCompressionMat R n (p + 1) =
      monomialTransitionPinv R n (p + 1) * kronMat (monomialCompressionMat R n p) 1 := rfl

private lemma reindex_isMoorePenroseInverse {R m m' n n' : Type*} [Field R] [StarRing R]
    [Fintype m] [Fintype m'] [Fintype n] [Fintype n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') {M : Matrix m n R} {G : Matrix n m R}
    (h : IsMoorePenroseInverse M G) :
    IsMoorePenroseInverse (Matrix.reindex e₁ e₂ M) (Matrix.reindex e₂ e₁ G) := by
  classical
  rw [isMoorePenroseInverse_iff] at h ⊢
  refine ⟨by rw [reindex_mul_reindex_eq, reindex_mul_reindex_eq, h.1],
    by rw [reindex_mul_reindex_eq, reindex_mul_reindex_eq, h.2.1], ?_, ?_⟩
  · rw [reindex_mul_reindex_eq]; refine IsHermitian.ext fun i j ↦ ?_
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using h.2.2.1.apply (e₁.symm i) (e₁.symm j)
  · rw [reindex_mul_reindex_eq]; refine IsHermitian.ext fun i j ↦ ?_
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using h.2.2.2.apply (e₂.symm i) (e₂.symm j)

private noncomputable def transitionPinvSucc (R : Type*) [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] (n p : ℕ) :
    Matrix (Fin (monomialDim n (p + 1))) (Fin (monomialDim n p * n)) R :=
  monomialTransitionPinv R n (p + 1)

/-- First compression matrix `monomialCompressionMat R n 1` is the reindexed `n × n` identity. -/
theorem monomialCompressionMat_one (R : Type*) [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] (n : ℕ) :
    monomialCompressionMat R n 1 =
      Matrix.reindex (finCongr (monomialDim_one_right n).symm) (finCongr (Nat.one_mul n).symm)
        (1 : Matrix (Fin n) (Fin n) R) := by
  rcases n with _ | n
  · ext i; exact Fin.elim0 i
  · have hdim0 : monomialDim (n + 1) 0 * (n + 1) = n + 1 := by
      rw [monomialDim_zero_right, Nat.one_mul]
    let e₁ : Fin (n + 1) ≃ Fin (monomialDim (n + 1) 0 * (n + 1)) := finCongr hdim0.symm
    let e₂ : Fin (n + 1) ≃ Fin (monomialDim (n + 1) 1) :=
      finCongr (monomialDim_one_right (n + 1)).symm
    let e₃ : Fin (n + 1) ≃ Fin ((n + 1) ^ 0 * (n + 1)) := finCongr (Nat.one_mul (n + 1)).symm
    have hMP0 : IsMoorePenroseInverse (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) 1 := by
      rw [isMoorePenroseInverse_iff]
      exact ⟨by simp, by simp, by simp [isHermitian_one], by simp [isHermitian_one]⟩
    have hpinv : transitionPinvSucc R (n + 1) 0 =
        Matrix.reindex e₂ e₁ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
      change (monomialTransitionMat R (n + 1) 1).pinv = Matrix.reindex e₂ e₁ 1
      rw [pinv_eq_iff_isMoorePenroseInverse, monomialTransitionMat_one_right]
      exact reindex_isMoorePenroseInverse e₁ e₂ hMP0
    have hc0 : monomialCompressionMat R (n + 1) 0
        (finCongr (monomialDim_zero_right (n + 1)).symm 0) (finCongr rfl 0) = 1 := by
      rw [monomialCompressionMat_zero]
      exact Matrix.one_apply_eq 0
    have hk : kronMat (monomialCompressionMat R (n + 1) 0)
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) =
        Matrix.reindex e₁ e₃ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :=
      kronMat_one_left (monomialDim_zero_right (n + 1)).symm rfl
        hdim0 (Nat.one_mul (n + 1)) (monomialCompressionMat R (n + 1) 0) hc0
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    have hmul : transitionPinvSucc R (n + 1) 0 *
        kronMat (monomialCompressionMat R (n + 1) 0)
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) =
        Matrix.reindex e₂ e₃ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
      rw [hpinv, hk, reindex_mul_reindex_eq, Matrix.one_mul]
    exact hmul

private lemma compression_succ_eq (R : Type*) [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] (n p : ℕ) :
    monomialCompressionMat R (n + 1) (p + 1) =
      transitionPinvSucc R (n + 1) p *
        kronMat (monomialCompressionMat R (n + 1) p)
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := rfl

private lemma expansion_succ_eq (R : Type*) [Semiring R] (n p : ℕ) :
    monomialExpansionMat R (n + 1) (p + 1) =
      kronMat (monomialExpansionMat R (n + 1) p)
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
        transitionMatSucc R (n + 1) p := rfl

private lemma transition_pinv_mul_self_succ (R : Type*) [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] (n p : ℕ) :
    transitionPinvSucc R (n + 1) p * transitionMatSucc R (n + 1) p = 1 :=
  monomialTransitionPinv_mul_self R (Nat.succ_pos n) (Nat.succ_pos p)

/-- Left-inverse identity $M_c(n, p) * M_e(n, p) = 1$ over any star-ordered field `R`
(including `ℝ`). -/
theorem monomialCompressionMat_mul_expansionMat (R : Type*) [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] (n : ℕ) :
    ∀ p : ℕ, monomialCompressionMat R n p * monomialExpansionMat R n p = 1
  | 0 => by
    ext i j
    have hdim : monomialDim n 0 = 1 := monomialDim_zero_right n
    obtain rfl : i = ⟨0, hdim ▸ Nat.zero_lt_one⟩ := Fin.ext (by have := i.isLt; omega)
    obtain rfl : j = ⟨0, hdim ▸ Nat.zero_lt_one⟩ := Fin.ext (by have := j.isLt; omega)
    rw [Matrix.mul_apply, ← Equiv.sum_comp (finCongr (Nat.pow_zero n).symm), Fintype.sum_unique]
    simp [monomialCompressionMat_zero, monomialExpansionMat_zero, Matrix.one_apply, Fin.eq_zero]
  | p + 1 => by
    rcases n with _ | n
    · ext i; exact absurd i.isLt (by simp)
    · change (transitionPinvSucc R (n + 1) p *
          kronMat (monomialCompressionMat R (n + 1) p)
            (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R)) *
        (kronMat (monomialExpansionMat R (n + 1) p)
            (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
          transitionMatSucc R (n + 1) p) = 1
      rw [Matrix.mul_assoc,
        ← Matrix.mul_assoc (kronMat (monomialCompressionMat R (n + 1) p)
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R)),
        kronMat_mul, monomialCompressionMat_mul_expansionMat R (n + 1) p, Matrix.one_mul,
        kronMat_one_one, Matrix.one_mul, transition_pinv_mul_self_succ]

/-- Expansion identity $M_e(n, p) *ᵥ x^{[p]} = \mathrm{kroneckerPowerVec}(x, p)$ over any
commutative semiring `R`. -/
theorem monomialExpansionMat_mulVec {R : Type*} [CommSemiring R] {n : ℕ} (x : Fin n → R) :
    ∀ p : ℕ, monomialExpansionMat R n p *ᵥ monomialVec x p = kroneckerPowerVec x p
  | 0 => by
    ext i; fin_cases i
    rw [mulVec, dotProduct, ← Equiv.sum_comp (finCongr (monomialDim_zero_right n).symm),
      Fintype.sum_unique]
    simp [monomialExpansionMat_zero, Matrix.one_apply, Fin.eq_zero]
  | p + 1 => by
    rcases n with _ | n
    · ext i; exact Fin.elim0 i
    · have ht : transitionMatSucc R (n + 1) p *ᵥ monomialVec x (p + 1) =
          vecKron (monomialVec x p) x :=
        monomialTransitionMat_mulVec (Nat.succ_pos n) (Nat.succ_pos p) x
      change (kronMat (monomialExpansionMat R (n + 1) p)
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
        transitionMatSucc R (n + 1) p) *ᵥ monomialVec x (p + 1) =
        vecKron (kroneckerPowerVec x p) x
      rw [← mulVec_mulVec, ht, vecKron_mulVec,
        monomialExpansionMat_mulVec x p, Matrix.one_mulVec]

/-- Compression identity $M_c(n, p) *ᵥ \mathrm{kroneckerPowerVec}(x, p) = x^{[p]}$ over any
star-ordered field `R` (including `ℝ`). -/
theorem monomialCompressionMat_mulVec {R : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] {n : ℕ} (x : Fin n → R) (p : ℕ) :
    monomialCompressionMat R n p *ᵥ kroneckerPowerVec x p = monomialVec x p := by
  rw [← monomialExpansionMat_mulVec x p, mulVec_mulVec,
    monomialCompressionMat_mul_expansionMat R n p, Matrix.one_mulVec]

end TransitionAndCompression

/-! ### 2. Symmetric Kronecker matrix lifting and Schur stability -/

section SymmetricLifting

/-- Symmetric Kronecker lift $\Phi^{[j]} = M_c(n, j) (\otimes^j \Phi) M_e(n, j)$ of a square
matrix $\Phi \in M_n(R)$ to homogeneous degree `j`. -/
@[expose] noncomputable def symmetricLiftMat {R : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] {n : ℕ} (Φ : Matrix (Fin n) (Fin n) R) (j : ℕ) :
    Matrix (Fin (monomialDim n j)) (Fin (monomialDim n j)) R :=
  monomialCompressionMat R n j * kroneckerPowerMat Φ j * monomialExpansionMat R n j

/-- Definitional unfolding of `Matrix.symmetricLiftMat`. -/
theorem symmetricLiftMat_def {R : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] {n : ℕ} (Φ : Matrix (Fin n) (Fin n) R) (j : ℕ) :
    symmetricLiftMat Φ j =
      monomialCompressionMat R n j * kroneckerPowerMat Φ j * monomialExpansionMat R n j := rfl

/-- Zeroth symmetric Kronecker lift `symmetricLiftMat Φ 0 = 1`. -/
@[simp]
theorem symmetricLiftMat_zero {R : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] {n : ℕ} (Φ : Matrix (Fin n) (Fin n) R) :
    symmetricLiftMat Φ 0 = 1 := by
  rw [symmetricLiftMat_def, kroneckerPowerMat_zero]
  ext i j
  have hdim : monomialDim n 0 = 1 := monomialDim_zero_right n
  obtain rfl : i = ⟨0, hdim ▸ Nat.zero_lt_one⟩ := Fin.ext (by have := i.isLt; omega)
  obtain rfl : j = ⟨0, hdim ▸ Nat.zero_lt_one⟩ := Fin.ext (by have := j.isLt; omega)
  change (monomialCompressionMat R n 0 *
      (1 : Matrix (Fin (n ^ 0)) (Fin (n ^ 0)) R) *
      monomialExpansionMat R n 0) ⟨0, hdim ▸ Nat.zero_lt_one⟩ ⟨0, hdim ▸ Nat.zero_lt_one⟩ =
    (1 : Matrix (Fin (monomialDim n 0)) (Fin (monomialDim n 0)) R)
      ⟨0, hdim ▸ Nat.zero_lt_one⟩ ⟨0, hdim ▸ Nat.zero_lt_one⟩
  rw [Matrix.mul_one, monomialCompressionMat_mul_expansionMat]

/-- First symmetric Kronecker lift `symmetricLiftMat Φ 1` is `Φ` reindexed to
`Fin (monomialDim n 1)`. -/
theorem symmetricLiftMat_one {R : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] {n : ℕ} (Φ : Matrix (Fin n) (Fin n) R) :
    symmetricLiftMat Φ 1 =
      Matrix.reindex (finCongr (monomialDim_one_right n).symm)
        (finCongr (monomialDim_one_right n).symm) Φ := by
  rcases n with _ | n
  · ext i; exact absurd i.isLt (by simp)
  · let e₁ : Fin (n + 1) ≃ Fin (monomialDim (n + 1) 1) :=
      finCongr (monomialDim_one_right (n + 1)).symm
    let e₂ : Fin (n + 1) ≃ Fin ((n + 1) ^ 1) := finCongr (pow_one (n + 1)).symm
    have hc : monomialCompressionMat R (n + 1) 1 =
        Matrix.reindex e₁ e₂ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
      ext i j; rw [monomialCompressionMat_one]; rfl
    have he : monomialExpansionMat R (n + 1) 1 =
        Matrix.reindex e₂ e₁ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
      ext i j; rw [monomialExpansionMat_one]; rfl
    let e₃ : Fin (n + 1) ≃ Fin ((n + 1) ^ 0 * (n + 1)) := finCongr (Nat.one_mul (n + 1)).symm
    have hk0 : kronMat (kroneckerPowerMat Φ 0) Φ = Matrix.reindex e₃ e₃ Φ :=
      kronMat_one_left rfl rfl (Nat.one_mul (n + 1)) (Nat.one_mul (n + 1))
        (kroneckerPowerMat Φ 0) rfl Φ
    have hk : kroneckerPowerMat Φ 1 = Matrix.reindex e₂ e₂ Φ := by
      ext i j
      exact congrFun (congrFun hk0 (e₃ (e₂.symm i))) (e₃ (e₂.symm j))
    rw [symmetricLiftMat_def, hc, hk, he, reindex_mul_reindex_eq, reindex_mul_reindex_eq,
      Matrix.one_mul, Matrix.mul_one]

/-- Action of `symmetricLiftMat Φ j` on `monomialVec x j`:
`symmetricLiftMat Φ j *ᵥ monomialVec x j = monomialVec (Φ *ᵥ x) j`. -/
theorem symmetricLiftMat_mulVec {R : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] {n : ℕ} (Φ : Matrix (Fin n) (Fin n) R) (j : ℕ)
    (x : Fin n → R) :
    symmetricLiftMat Φ j *ᵥ monomialVec x j = monomialVec (Φ *ᵥ x) j := by
  rw [symmetricLiftMat_def, ← mulVec_mulVec, ← mulVec_mulVec,
    monomialExpansionMat_mulVec, kroneckerPowerMat_mulVec, monomialCompressionMat_mulVec]

private lemma infinite_of_starOrderedField (R : Type*) [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] : Infinite R := by
  have hnonneg : (0 : R) ≤ 1 := by
    have h := star_mul_self_nonneg (1 : R)
    simp only [star_one, mul_one] at h
    exact h
  have h01 : (0 : R) < 1 := lt_of_le_of_ne hnonneg zero_ne_one
  exact Infinite.of_injective Nat.cast (strictMono_nat_of_lt_succ fun n ↦ by simp [h01]).injective

/-- Matrix extensionality on degree-`j` monomial vectors over an infinite integral domain `R`:
if `A *ᵥ monomialVec x j = B *ᵥ monomialVec x j` for all `x : Fin n → R`, then `A = B`. -/
theorem eq_of_mulVec_monomialVec_eq {R m : Type*} [CommRing R] [IsDomain R] [Infinite R]
    {n j : ℕ} {A B : Matrix m (Fin (monomialDim n j)) R}
    (h : ∀ x : Fin n → R, A *ᵥ monomialVec x j = B *ᵥ monomialVec x j) :
    A = B := by
  ext r c
  let α : Fin (monomialDim n j) → (Fin n →₀ ℕ) :=
    fun k ↦ Finsupp.onFinset Finset.univ (monomialExponents n j k) (fun _ _ ↦ Finset.mem_univ _)
  have hα : Function.Injective α := fun k₁ k₂ hk ↦
    monomialExponents_injective n j (funext fun i ↦ DFunLike.congr_fun hk i)
  let P : MvPolynomial (Fin n) R :=
    ∑ k : Fin (monomialDim n j), MvPolynomial.monomial (α k) (A r k - B r k)
  have hP0 : P = 0 := by
    refine MvPolynomial.funext fun x ↦ ?_
    simp only [P, map_sum, MvPolynomial.eval_monomial, map_zero]
    have hprod : ∀ k : Fin (monomialDim n j),
        (α k).prod (fun i e ↦ x i ^ e) = monomialVec x j k := fun k ↦ by
      rw [monomialVec_eq_prod_pow]
      refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      simp [α, show monomialExponents n j k i = 0 from
        by simpa [α] using Finsupp.notMem_support_iff.mp hi]
    have hsum :
        (∑ k : Fin (monomialDim n j), (A r k - B r k) * monomialVec x j k) =
          (A *ᵥ monomialVec x j) r - (B *ᵥ monomialVec x j) r := by
      simp only [mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [hprod k], hsum, congrFun (h x) r, sub_self]
  have hcoeff := congrArg (fun Q : MvPolynomial (Fin n) R ↦ Q.coeff (α c)) hP0
  rw [MvPolynomial.coeff_sum] at hcoeff
  simp only [MvPolynomial.coeff_monomial, hα.eq_iff, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hcoeff
  rw [show (0 : MvPolynomial (Fin n) R).coeff (α c) = 0 by simp] at hcoeff
  exact sub_eq_zero.mp hcoeff

/-- Intertwining identity $M_e(n, j) \Phi^{[j]} = (\otimes^j \Phi) M_e(n, j)$ over any
star-ordered field `R` (including `ℝ`). -/
theorem monomialExpansionMat_mul_symmetricLiftMat {R : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] {n : ℕ} (Φ : Matrix (Fin n) (Fin n) R) (j : ℕ) :
    monomialExpansionMat R n j * symmetricLiftMat Φ j =
      kroneckerPowerMat Φ j * monomialExpansionMat R n j := by
  have hInf : Infinite R := infinite_of_starOrderedField R
  refine eq_of_mulVec_monomialVec_eq fun x ↦ ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, symmetricLiftMat_mulVec,
    monomialExpansionMat_mulVec, monomialExpansionMat_mulVec, kroneckerPowerMat_mulVec]

/-- Power compatibility
$(\Phi^{[j]})^k = M_c(n, j) (\otimes^j \Phi^k) M_e(n, j)$ for all `k : ℕ`. -/
theorem symmetricLiftMat_pow {R : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] {n : ℕ} (Φ : Matrix (Fin n) (Fin n) R) (j k : ℕ) :
    symmetricLiftMat Φ j ^ k =
      monomialCompressionMat R n j * kroneckerPowerMat (Φ ^ k) j * monomialExpansionMat R n j := by
  induction k with
  | zero => simp [monomialCompressionMat_mul_expansionMat]
  | succ k ih =>
    rw [pow_succ, ih, Matrix.mul_assoc, Matrix.mul_assoc,
      monomialExpansionMat_mul_symmetricLiftMat, ← Matrix.mul_assoc (kroneckerPowerMat (Φ ^ k) j),
      ← kroneckerPowerMat_mul, ← pow_succ, Matrix.mul_assoc]

/-- Trajectory lifting identity
`monomialVec ((Φ ^ k) *ᵥ x) j = (symmetricLiftMat Φ j ^ k) *ᵥ monomialVec x j`. -/
theorem monomialVec_pow_mulVec {R : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] {n : ℕ} (Φ : Matrix (Fin n) (Fin n) R) (j k : ℕ)
    (x : Fin n → R) :
    monomialVec ((Φ ^ k) *ᵥ x) j = (symmetricLiftMat Φ j ^ k) *ᵥ monomialVec x j := by
  rw [symmetricLiftMat_pow, ← mulVec_mulVec, ← mulVec_mulVec,
    monomialExpansionMat_mulVec, kroneckerPowerMat_mulVec, monomialCompressionMat_mulVec]

/-- **Schur stability of symmetric Kronecker lifts**: if `Φ : Matrix (Fin n) (Fin n) ℝ` is Schur
stable and `1 ≤ j`, then `symmetricLiftMat Φ j` is Schur stable. -/
theorem IsSchurStable.symmetricLiftMat {n : ℕ} {Φ : Matrix (Fin n) (Fin n) ℝ}
    (hΦ : Φ.IsSchurStable) {j : ℕ} (hj : 1 ≤ j) :
    (symmetricLiftMat Φ j).IsSchurStable := by
  rw [isSchurStable_iff] at hΦ ⊢
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hentry : ∀ a b : Fin n, Tendsto (fun k : ℕ ↦ (Φ ^ k) a b) atTop (𝓝 0) := fun a b ↦
    by simpa using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hΦ a) b)
  have hprod : ∀ (m : ℕ) (v' u' : Fin (m + 1) → Fin n),
      Tendsto (fun k : ℕ ↦ ∏ i : Fin (m + 1), (Φ ^ k) (v' i) (u' i)) atTop (𝓝 0) := by
    intro m; induction m with
    | zero => intro v' u'; simpa using hentry (v' 0) (u' 0)
    | succ m ih =>
      intro v' u'
      have hstep : (fun k : ℕ ↦ ∏ i : Fin (m + 1 + 1), (Φ ^ k) (v' i) (u' i)) =
          fun k ↦ (∏ i : Fin (m + 1), (Φ ^ k) (v' i.castSucc) (u' i.castSucc)) *
            (Φ ^ k) (v' (Fin.last (m + 1))) (u' (Fin.last (m + 1))) :=
        funext fun k ↦ Fin.prod_univ_castSucc (fun i ↦ (Φ ^ k) (v' i) (u' i))
      rw [hstep]
      simpa using (ih (fun i ↦ v' i.castSucc) (fun i ↦ u' i.castSucc)).mul
        (hentry (v' (Fin.last (m + 1))) (u' (Fin.last (m + 1))))
  have hK : Tendsto (fun k : ℕ ↦ kroneckerPowerMat (Φ ^ k) (j' + 1)) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun c ↦ ?_
    obtain ⟨v, rfl⟩ := (finTupleProdEquiv n (j' + 1)).surjective r
    obtain ⟨u, rfl⟩ := (finTupleProdEquiv n (j' + 1)).surjective c
    simp_rw [kroneckerPowerMat_eq_reindex, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.kroneckerPower_apply]
    exact hprod j' v u
  have hCont :
      Continuous (fun B : Matrix (Fin (n ^ (j' + 1))) (Fin (n ^ (j' + 1))) ℝ ↦
        monomialCompressionMat ℝ n (j' + 1) * B * monomialExpansionMat ℝ n (j' + 1)) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hlim := (hCont.tendsto 0).comp hK
  simp only [Function.comp_def, Matrix.mul_zero, Matrix.zero_mul] at hlim
  exact hlim.congr fun k ↦ (symmetricLiftMat_pow Φ (j' + 1) k).symm

/-! ### 3. Concrete `Fin 2` evaluations and sharpness witnesses -/

private lemma kronMat_fin_two_eq {R : Type*} [CommSemiring R]
    (A B : Matrix (Fin 2) (Fin 2) R) :
    kronMat A B =
      Matrix.of
        ![![A 0 0 * B 0 0, A 0 0 * B 0 1, A 0 1 * B 0 0, A 0 1 * B 0 1],
          ![A 0 0 * B 1 0, A 0 0 * B 1 1, A 0 1 * B 1 0, A 0 1 * B 1 1],
          ![A 1 0 * B 0 0, A 1 0 * B 0 1, A 1 1 * B 0 0, A 1 1 * B 0 1],
          ![A 1 0 * B 1 0, A 1 0 * B 1 1, A 1 1 * B 1 0, A 1 1 * B 1 1]] := by
  ext i j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [kronMat_apply_finProdFinEquiv]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> rfl

/-- Explicit degree-2 lexicographic monomial vector
`monomialVec x 2 = ![x 0 ^ 2, x 0 * x 1, x 1 ^ 2]` on `Fin 2`. -/
theorem monomialVec_fin_two {R : Type*} [CommMonoid R] (x : Fin 2 → R) :
    monomialVec x 2 ∘ (finCongr (monomialDim_two 2)).symm =
      ![x 0 ^ 2, x 0 * x 1, x 1 ^ 2] := by
  let z20 : Fin (monomialDim 2 0) := ⟨0, by rw [monomialDim_zero_right]; exact Nat.zero_lt_one⟩
  let z11 : Fin (monomialDim 1 1) := ⟨0, by rw [monomialDim_one]; exact Nat.zero_lt_one⟩
  let z10 : Fin (monomialDim 1 0) := ⟨0, by rw [monomialDim_zero_right]; exact Nat.zero_lt_one⟩
  have h0 : (finCongr (monomialDim_two 2)).symm ⟨0, by decide⟩ =
      (finCongr (monomialDim_succ_succ 1 1)).symm
        (Fin.castAdd (monomialDim 1 2)
          ((finCongr (monomialDim_succ_succ 1 0)).symm
            (Fin.castAdd (monomialDim 1 1) z20))) := Fin.ext rfl
  have h1 : (finCongr (monomialDim_two 2)).symm ⟨1, by decide⟩ =
      (finCongr (monomialDim_succ_succ 1 1)).symm
        (Fin.castAdd (monomialDim 1 2)
          ((finCongr (monomialDim_succ_succ 1 0)).symm
            (Fin.natAdd (monomialDim 2 0) z11))) := Fin.ext rfl
  have h2 : (finCongr (monomialDim_two 2)).symm ⟨2, by decide⟩ =
      (finCongr (monomialDim_succ_succ 1 1)).symm
        (Fin.natAdd (monomialDim 2 1)
          ((finCongr (monomialDim_succ_succ 0 1)).symm
            (Fin.castAdd (monomialDim 0 2)
              ((finCongr (monomialDim_succ_succ 0 0)).symm
                (Fin.castAdd (monomialDim 0 1) z10))))) := Fin.ext rfl
  ext i; fin_cases i <;> dsimp only
  · rw [Function.comp_apply, h0, monomialVec_succ_succ, Function.comp_apply,
      Equiv.apply_symm_apply, Fin.append_left, monomialVec_succ_succ, Function.comp_apply,
      Equiv.apply_symm_apply, Fin.append_left, monomialVec_succ_zero, mul_one, sq]; rfl
  · have hz11 : (finCongr (monomialDim_succ_succ 0 0)) z11 =
        Fin.castAdd (monomialDim 0 1) z10 := Fin.ext rfl
    rw [Function.comp_apply, h1, monomialVec_succ_succ, Function.comp_apply,
      Equiv.apply_symm_apply, Fin.append_left, monomialVec_succ_succ, Function.comp_apply,
      Equiv.apply_symm_apply, Fin.append_right, monomialVec_succ_succ, Function.comp_apply,
      hz11, Fin.append_left, monomialVec_succ_zero, mul_one]; rfl
  · rw [Function.comp_apply, h2, monomialVec_succ_succ, Function.comp_apply,
      Equiv.apply_symm_apply, Fin.append_right, monomialVec_succ_succ, Function.comp_apply,
      Equiv.apply_symm_apply, Fin.append_left, monomialVec_succ_succ, Function.comp_apply,
      Equiv.apply_symm_apply, Fin.append_left, monomialVec_succ_zero, mul_one, sq, ← sq]; rfl

/-- Explicit degree-2 Kronecker vector power
`kroneckerPowerVec x 2 = ![x 0 ^ 2, x 0 * x 1, x 1 * x 0, x 1 ^ 2]` on `Fin 2`. -/
theorem kroneckerPowerVec_fin_two {R : Type*} [CommMonoid R] (x : Fin 2 → R) :
    kroneckerPowerVec x 2 = ![x 0 ^ 2, x 0 * x 1, x 1 * x 0, x 1 ^ 2] := by
  ext i; fin_cases i <;>
    simp [finProdFinEquiv, Fin.divNat, Fin.modNat, sq]

/-- Explicit transition matrix `monomialTransitionMat R 2 2` on `Fin 2`. -/
theorem monomialTransitionMat_fin_two (R : Type*) [Semiring R] :
    Matrix.reindex
        (finCongr (by rw [Nat.pred_succ, monomialDim_one_right] :
          monomialDim 2 (2 : ℕ).pred * 2 = 4))
        (finCongr (monomialDim_two 2))
        (monomialTransitionMat R 2 2) =
      Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 1, 0], ![0, 0, 1]] := by
  have h1lt2 : 1 < monomialDim (0 + 2) (0 + 1) := by
    rw [monomialDim_one_right]; exact Nat.one_lt_two
  let z20 : Fin (monomialDim 2 0) := ⟨0, by rw [monomialDim_zero_right]; exact Nat.zero_lt_one⟩
  let z11 : Fin (monomialDim 1 1) := ⟨0, by rw [monomialDim_one]; exact Nat.zero_lt_one⟩
  let z21 : Fin (monomialDim (0 + 2) (0 + 1)) := ⟨0, monomialDim_pos (by decide)⟩
  let eRow :=
    finSumFinEquiv.trans (finCongr (Nat.add_mul (monomialDim 2 0) (monomialDim 1 1) 2).symm)
  have hr0 : (finCongr (by rw [Nat.pred_succ, monomialDim_one_right] :
      monomialDim 2 (2 : ℕ).pred * 2 = 4)).symm ⟨0, by decide⟩ =
      eRow (Sum.inl (finProdFinEquiv (z20, 0))) := Fin.ext rfl
  have hr1 : (finCongr (by rw [Nat.pred_succ, monomialDim_one_right] :
      monomialDim 2 (2 : ℕ).pred * 2 = 4)).symm ⟨1, by decide⟩ =
      eRow (Sum.inl (finProdFinEquiv (z20, 1))) := Fin.ext rfl
  have hr2 : (finCongr (by rw [Nat.pred_succ, monomialDim_one_right] :
      monomialDim 2 (2 : ℕ).pred * 2 = 4)).symm ⟨2, by decide⟩ =
      eRow (Sum.inr (finProdFinEquiv (z11, 0))) := Fin.ext rfl
  have hr3 : (finCongr (by rw [Nat.pred_succ, monomialDim_one_right] :
      monomialDim 2 (2 : ℕ).pred * 2 = 4)).symm ⟨3, by decide⟩ =
      eRow (Sum.inr (finProdFinEquiv (z11, 1))) := Fin.ext rfl
  have hc0 : (finCongr (monomialDim_two 2)).symm ⟨0, by decide⟩ =
      finSumFinEquiv (Sum.inl z21) := Fin.ext rfl
  have hc1 : (finCongr (monomialDim_two 2)).symm ⟨1, by decide⟩ =
      finSumFinEquiv (Sum.inl ⟨1, h1lt2⟩) := Fin.ext rfl
  have hc2 : (finCongr (monomialDim_two 2)).symm ⟨2, by decide⟩ =
      finSumFinEquiv (Sum.inr (⟨0, monomialDim_pos (le_refl 1)⟩ :
        Fin (monomialDim (0 + 1) (0 + 2)))) := Fin.ext rfl
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, monomialTransitionMat_succ_succ]
  rcases i with ⟨_ | _ | _ | _ | i, hi⟩
  · rcases j with ⟨_ | _ | _ | j, hj⟩
    · rw [hr0, hc0]
      change monomialTransitionMat R 2 1 (finProdFinEquiv (z20, 0)) z21 = 1
      rw [monomialTransitionMat_one_right, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Matrix.one_apply_eq _
    · rw [hr0, hc1]
      change monomialTransitionMat R 2 1 (finProdFinEquiv (z20, 0)) ⟨1, h1lt2⟩ = 0
      rw [monomialTransitionMat_one_right, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Matrix.one_apply_ne (fun h ↦ by
        have hval := congrArg Fin.val h; change (0 : ℕ) = 1 at hval; omega)
    · rw [hr0, hc2]; rfl
    · omega
  · rcases j with ⟨_ | _ | _ | j, hj⟩
    · rw [hr1, hc0]
      change monomialTransitionMat R 2 1 (finProdFinEquiv (z20, 1)) z21 = 0
      rw [monomialTransitionMat_one_right, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Matrix.one_apply_ne (fun h ↦ by
        have hval := congrArg Fin.val h; change (1 : ℕ) = 0 at hval; omega)
    · rw [hr1, hc1]
      change monomialTransitionMat R 2 1 (finProdFinEquiv (z20, 1)) ⟨1, h1lt2⟩ = 1
      rw [monomialTransitionMat_one_right, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Matrix.one_apply_eq _
    · rw [hr1, hc2]; rfl
    · omega
  · rcases j with ⟨_ | _ | _ | j, hj⟩
    · rw [hr2, hc0]
      change monomialTransitionLowerLeft R (0 + 2) (0 + 2) (finProdFinEquiv (z11, 0)) z21 = 0
      have hz21 : finSumFinEquiv.symm z21 = Sum.inl z20 :=
        (Equiv.symm_apply_eq finSumFinEquiv).mpr (Fin.ext rfl)
      rw [monomialTransitionLowerLeft.eq_1]
      simp only [Matrix.of_apply, Equiv.symm_apply_apply, hz21, reduceCtorEq, and_false, ↓reduceIte]
    · rw [hr2, hc1]
      change monomialTransitionLowerLeft R (0 + 2) (0 + 2)
        (finProdFinEquiv (z11, 0)) ⟨1, h1lt2⟩ = 1
      have h1eq : finSumFinEquiv.symm (⟨1, h1lt2⟩ : Fin (monomialDim (0 + 2) (0 + 1))) =
          Sum.inr z11 :=
        (Equiv.symm_apply_eq finSumFinEquiv).mpr (Fin.ext rfl)
      rw [monomialTransitionLowerLeft.eq_1]
      simp only [Matrix.of_apply, Equiv.symm_apply_apply, h1eq, Fin.ext_iff,
        z11, true_and, ↓reduceIte]
    · rw [hr2, hc2]
      change monomialTransitionLowerRight R (0 + 2) (0 + 2)
        (finProdFinEquiv (z11, 0)) ⟨0, monomialDim_pos (le_refl 1)⟩ = 0
      simp only [monomialTransitionLowerRight, embedLowerRight, Matrix.of_apply,
        Equiv.symm_apply_apply, Fin.cases_zero]
    · omega
  · rcases j with ⟨_ | _ | _ | j, hj⟩
    · rw [hr3, hc0]
      change monomialTransitionLowerLeft R (0 + 2) (0 + 2) (finProdFinEquiv (z11, 1)) z21 = 0
      have hz21 : finSumFinEquiv.symm z21 = Sum.inl z20 :=
        (Equiv.symm_apply_eq finSumFinEquiv).mpr (Fin.ext rfl)
      rw [monomialTransitionLowerLeft.eq_1]
      simp only [Matrix.of_apply, Equiv.symm_apply_apply, hz21, reduceCtorEq, and_false, ↓reduceIte]
    · rw [hr3, hc1]
      change monomialTransitionLowerLeft R (0 + 2) (0 + 2)
        (finProdFinEquiv (z11, 1)) ⟨1, h1lt2⟩ = 0
      simp only [monomialTransitionLowerLeft.eq_1, Matrix.of_apply, Equiv.symm_apply_apply,
        Fin.zero_ne_one.symm, false_and, ↓reduceIte]
    · rw [hr3, hc2]
      change monomialTransitionLowerRight R (0 + 2) (0 + 2)
        (finProdFinEquiv (z11, 1)) ⟨0, monomialDim_pos (le_refl 1)⟩ = 1
      simp only [monomialTransitionLowerRight, embedLowerRight, Matrix.of_apply,
        Equiv.symm_apply_apply]
      change Fin.cases (motive := fun _ ↦ R) 0 _ (Fin.succ (0 : Fin 1)) = 1
      rw [Fin.cases_succ]
      simp only [monomialTransitionMat_one_succ, Matrix.reindex_apply, Matrix.submatrix_apply]
      refine Eq.trans ?_ (Matrix.one_apply_eq (0 : Fin 1))
      exact congrArg _ (Subsingleton.elim _ _)
    · omega
  · omega

private lemma kronMat_reindex_one_two {R : Type*} [CommSemiring R] {a b : ℕ}
    (ha : 2 = a) (hb : 2 = b) (ha2 : a * 2 = 4) (hb2 : b * 2 = 4) :
    kronMat (Matrix.reindex (finCongr ha) (finCongr hb) (1 : Matrix (Fin 2) (Fin 2) R))
        (1 : Matrix (Fin 2) (Fin 2) R) =
      Matrix.reindex (finCongr ha2).symm (finCongr hb2).symm (1 : Matrix (Fin 4) (Fin 4) R) := by
  subst ha hb; ext i j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [kronMat_apply_finProdFinEquiv]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp

/-- Explicit expansion matrix `monomialExpansionMat R 2 2` on `Fin 2`. -/
theorem monomialExpansionMat_fin_two (R : Type*) [CommSemiring R] :
    Matrix.reindex (Equiv.refl (Fin (2 ^ 2))) (finCongr (monomialDim_two 2))
        (monomialExpansionMat R 2 2) =
      Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 1, 0], ![0, 0, 1]] := by
  have h4 : monomialDim 2 (2 : ℕ).pred * 2 = 4 := by
    rw [Nat.pred_succ, monomialDim_one_right]
  let eL : Fin 4 ≃ Fin (2 ^ 2) := finCongr (by norm_num)
  let eR : Fin 4 ≃ Fin (monomialDim 2 1 * 2) := finCongr h4.symm
  let eC : Fin 3 ≃ Fin (monomialDim 2 2) := finCongr (monomialDim_two 2).symm
  have hk : kronMat (monomialExpansionMat R 2 1) (1 : Matrix (Fin 2) (Fin 2) R) =
      Matrix.reindex eL eR (1 : Matrix (Fin 4) (Fin 4) R) := by
    rw [monomialExpansionMat_one]
    exact kronMat_reindex_one_two (Nat.one_mul 2).symm (monomialDim_one_right 2).symm
      (by norm_num) h4
  have hM : transitionMatSucc R 2 1 =
      Matrix.reindex eR eC (Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 1, 0], ![0, 0, 1]]) := by
    change monomialTransitionMat R 2 2 = _
    rw [← monomialTransitionMat_fin_two R]; ext i j; rfl
  have hsucc : monomialExpansionMat R 2 2 =
      kronMat (monomialExpansionMat R 2 1) (1 : Matrix (Fin 2) (Fin 2) R) *
        transitionMatSucc R 2 1 := rfl
  rw [hsucc, hk, hM, reindex_mul_reindex_eq, Matrix.one_mul]
  ext i j; rfl

/-- Explicit Moore–Penrose pseudoinverse `monomialTransitionPinv ℝ 2 2` on `Fin 2`. -/
theorem monomialTransitionPinv_fin_two :
    Matrix.reindex
        (finCongr (monomialDim_two 2))
        (finCongr (by rw [Nat.pred_succ, monomialDim_one_right] :
          monomialDim 2 (2 : ℕ).pred * 2 = 4))
        (monomialTransitionPinv ℝ 2 2) =
      Matrix.of ![![1, 0, 0, 0], ![0, 1 / 2, 1 / 2, 0], ![0, 0, 0, 1]] := by
  have h4 : monomialDim 2 (2 : ℕ).pred * 2 = 4 := by
    rw [Nat.pred_succ, monomialDim_one_right]
  let M0 : Matrix (Fin 4) (Fin 3) ℝ :=
    Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 1, 0], ![0, 0, 1]]
  let G0 : Matrix (Fin 3) (Fin 4) ℝ :=
    Matrix.of ![![1, 0, 0, 0], ![0, 1 / 2, 1 / 2, 0], ![0, 0, 0, 1]]
  have hMP0 : IsMoorePenroseInverse M0 G0 := by
    rw [isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M0, G0, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M0, G0, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
    · refine IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [M0, G0, Matrix.mul_apply, Fin.sum_univ_succ]
    · refine IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [M0, G0, Matrix.mul_apply, Fin.sum_univ_succ]
  let eR : Fin 4 ≃ Fin (monomialDim 2 (2 : ℕ).pred * 2) := finCongr h4.symm
  let eC : Fin 3 ≃ Fin (monomialDim 2 2) := finCongr (monomialDim_two 2).symm
  have hM : monomialTransitionMat ℝ 2 2 = Matrix.reindex eR eC M0 := by
    dsimp only [M0]; rw [← monomialTransitionMat_fin_two ℝ]; ext i j; rfl
  have hpinv : monomialTransitionPinv ℝ 2 2 = Matrix.reindex eC eR G0 := by
    rw [monomialTransitionPinv_def, pinv_eq_iff_isMoorePenroseInverse, hM]
    exact reindex_isMoorePenroseInverse eR eC hMP0
  rw [hpinv]; ext i j; rfl

/-- Explicit compression matrix `monomialCompressionMat ℝ 2 2` on `Fin 2`. -/
theorem monomialCompressionMat_fin_two :
    Matrix.reindex (finCongr (monomialDim_two 2)) (Equiv.refl (Fin (2 ^ 2)))
        (monomialCompressionMat ℝ 2 2) =
      Matrix.of ![![1, 0, 0, 0], ![0, 1 / 2, 1 / 2, 0], ![0, 0, 0, 1]] := by
  have h4 : monomialDim 2 (2 : ℕ).pred * 2 = 4 := by
    rw [Nat.pred_succ, monomialDim_one_right]
  let eL : Fin 4 ≃ Fin (2 ^ 2) := finCongr (by norm_num)
  let eR : Fin 4 ≃ Fin (monomialDim 2 1 * 2) := finCongr h4.symm
  let eC : Fin 3 ≃ Fin (monomialDim 2 2) := finCongr (monomialDim_two 2).symm
  have hk : kronMat (monomialCompressionMat ℝ 2 1) (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.reindex eR eL (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [monomialCompressionMat_one]
    exact kronMat_reindex_one_two (monomialDim_one_right 2).symm (Nat.one_mul 2).symm
      h4 (by norm_num)
  have hpinv : transitionPinvSucc ℝ 2 1 =
      Matrix.reindex eC eR (Matrix.of ![![1, 0, 0, 0], ![0, 1 / 2, 1 / 2, 0], ![0, 0, 0, 1]]) := by
    change monomialTransitionPinv ℝ 2 2 = _
    rw [← monomialTransitionPinv_fin_two]; ext i j; rfl
  have hsucc : monomialCompressionMat ℝ 2 2 =
      transitionPinvSucc ℝ 2 1 *
        kronMat (monomialCompressionMat ℝ 2 1) (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl
  rw [hsucc, hpinv, hk, reindex_mul_reindex_eq, Matrix.mul_one]
  ext i j; rfl

private lemma kronMat_reindex_self_two {R : Type*} [CommSemiring R] {a : ℕ}
    (ha : 2 = a) (ha2 : a * 2 = 4) (Φ : Matrix (Fin 2) (Fin 2) R) :
    kronMat (Matrix.reindex (finCongr ha) (finCongr ha) Φ) Φ =
      Matrix.reindex (finCongr ha2).symm (finCongr ha2).symm (kronMat Φ Φ) := by
  subst ha; ext i j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp

/-- Explicit degree-2 symmetric Kronecker lift of `Φ : Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem symmetricLiftMat_fin_two (Φ : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.reindex
        (finCongr (monomialDim_two 2))
        (finCongr (monomialDim_two 2))
        (symmetricLiftMat Φ 2) =
      Matrix.of
        ![![Φ 0 0 ^ 2, 2 * Φ 0 0 * Φ 0 1, Φ 0 1 ^ 2],
          ![Φ 0 0 * Φ 1 0, Φ 0 0 * Φ 1 1 + Φ 0 1 * Φ 1 0, Φ 0 1 * Φ 1 1],
          ![Φ 1 0 ^ 2, 2 * Φ 1 0 * Φ 1 1, Φ 1 1 ^ 2]] := by
  let eL : Fin 4 ≃ Fin (2 ^ 2) := finCongr (by norm_num)
  let eC : Fin 3 ≃ Fin (monomialDim 2 2) := finCongr (monomialDim_two 2).symm
  let G0 : Matrix (Fin 3) (Fin 4) ℝ :=
    Matrix.of ![![1, 0, 0, 0], ![0, 1 / 2, 1 / 2, 0], ![0, 0, 0, 1]]
  let M0 : Matrix (Fin 4) (Fin 3) ℝ :=
    Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 1, 0], ![0, 0, 1]]
  have hc : monomialCompressionMat ℝ 2 2 = Matrix.reindex eC eL G0 := by
    dsimp only [G0]; rw [← monomialCompressionMat_fin_two]; ext i j
    simp [eL, eC, Matrix.reindex_apply, Matrix.submatrix_apply]
  have he : monomialExpansionMat ℝ 2 2 = Matrix.reindex eL eC M0 := by
    dsimp only [M0]; rw [← monomialExpansionMat_fin_two]; ext i j
    simp [eL, eC, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hk1 : kroneckerPowerMat Φ 1 =
      Matrix.reindex (finCongr (Nat.one_mul 2).symm) (finCongr (Nat.one_mul 2).symm) Φ :=
    kronMat_one_left rfl rfl (Nat.one_mul 2) (Nat.one_mul 2) (kroneckerPowerMat Φ 0) rfl Φ
  have hk2 : kroneckerPowerMat Φ 2 = Matrix.reindex eL eL (kronMat Φ Φ) := by
    rw [kroneckerPowerMat_succ, hk1]
    exact kronMat_reindex_self_two (Nat.one_mul 2).symm (by norm_num) Φ
  rw [symmetricLiftMat_def, hc, hk2, he, reindex_mul_reindex_eq, reindex_mul_reindex_eq]
  have hprod : G0 * kronMat Φ Φ * M0 =
      Matrix.of
        ![![Φ 0 0 ^ 2, 2 * Φ 0 0 * Φ 0 1, Φ 0 1 ^ 2],
          ![Φ 0 0 * Φ 1 0, Φ 0 0 * Φ 1 1 + Φ 0 1 * Φ 1 0, Φ 0 1 * Φ 1 1],
          ![Φ 1 0 ^ 2, 2 * Φ 1 0 * Φ 1 1, Φ 1 1 ^ 2]] := by
    rw [kronMat_fin_two_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [G0, M0, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  rw [hprod]; ext i j; simp [eC, Matrix.reindex_apply, Matrix.submatrix_apply]

/-- Positive `Fin 2` witness: for `Φ = (1 / 2 : ℝ) • 1`, both `Φ` and `symmetricLiftMat Φ 2` are
Schur stable. -/
theorem isSchurStable_symmetricLiftMat_fin_two :
    let Φ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    Φ.IsSchurStable ∧ (symmetricLiftMat Φ 2).IsSchurStable := by
  intro Φ
  have hΦ : Φ.IsSchurStable := isSchurStable_smul_one (by norm_num)
  exact ⟨hΦ, hΦ.symmetricLiftMat (by decide)⟩

/-- Sharpness at `j = 0`: for every `n : ℕ` and every `Φ : Matrix (Fin n) (Fin n) ℝ`, the zeroth
symmetric lift `symmetricLiftMat Φ 0 = 1` is never Schur stable. -/
theorem not_isSchurStable_symmetricLiftMat_zero {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ) :
    ¬ (symmetricLiftMat Φ 0).IsSchurStable := by
  rw [symmetricLiftMat_zero, isSchurStable_iff]
  intro h
  let z : Fin (monomialDim n 0) := ⟨0, by rw [monomialDim_zero_right]; exact Nat.zero_lt_one⟩
  have h00 : Tendsto (fun k : ℕ ↦ ((1 : Matrix (Fin (monomialDim n 0))
      (Fin (monomialDim n 0)) ℝ) ^ k) z z) atTop (𝓝 0) := by
    simpa using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h z) z)
  exact zero_ne_one (tendsto_nhds_unique (h00.congr fun k ↦ by simp)
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)))

/-- Concrete `Fin 2` witness showing that `1 ≤ j` is sharp: `Φ = (1 / 2 : ℝ) • 1` is Schur
stable, yet `symmetricLiftMat Φ 0 = 1` is not Schur stable. -/
theorem exists_isSchurStable_not_isSchurStable_symmetricLiftMat_zero_fin_two :
    ∃ Φ : Matrix (Fin 2) (Fin 2) ℝ,
      Φ.IsSchurStable ∧ symmetricLiftMat Φ 0 = 1 ∧ ¬ (symmetricLiftMat Φ 0).IsSchurStable :=
  ⟨(1 / 2 : ℝ) • 1, isSchurStable_smul_one (by norm_num),
    symmetricLiftMat_zero _, not_isSchurStable_symmetricLiftMat_zero _⟩

end SymmetricLifting

end Matrix
