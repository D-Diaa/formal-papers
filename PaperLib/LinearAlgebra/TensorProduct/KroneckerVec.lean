/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Vec
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct

/-!
# Multi-Mode Tensor Vectorization and Iterated Kronecker Products

This module develops column-major tensor vectorization (`Matrix.tensorVec`), arbitrary-order
iterated Kronecker matrix products (`Matrix.iterKron`), the multi-mode Kolda–Bader vectorization
identity linking `(iterKron J) *ᵥ tensorVec X` to `Matrix.multilinearContract` and
`Matrix.seqModeProd`, and Kronecker-sum matrix families (`Matrix.kronSummand`, `Matrix.kronSum`)
with Galerkin congruence identities inside `namespace Matrix`. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `Matrix.tensorVec`: reverse-colexicographic (column-major, mode `0` fastest) vectorization of a
  `d`-mode tensor `X : ((k : Fin d) → Fin (n k)) → R` along `Matrix.colMajorEquiv n`.
* `Matrix.iterKron`: recursive reverse-order iterated Kronecker product `J (d - 1) ⊗ₖ ⋯ ⊗ₖ J 0`.
* `Matrix.kronSummand`: single-mode Kronecker summand `iterKron (Function.update M l (K l))`.
* `Matrix.kronSum`: multi-mode Kronecker sum `∑ l : Fin d, kronSummand K M l`.

## Main results

* `Matrix.tensorVec_eq_colMajorVecEquiv`, `Matrix.tensorVec_inj`, `Matrix.tensorVec_two`:
  equivalence with `Matrix.colMajorVecEquiv`, injectivity, and two-mode identification with
  `Matrix.vec`.
* `Matrix.iterKron_one`, `Matrix.iterKron_mul_iterKron`, `Matrix.iterKron_transpose`,
  `Matrix.iterKron_conjTranspose`: identity, mixed-product multiplicativity, and transpose /
  conjugate-transpose laws.
* `Matrix.iterKron_mulVec_tensorVec`, `Matrix.iterKron_mulVec_tensorVec_seqModeProd`,
  `Matrix.iterKron_mulVec_iteratedKroneckerVec`: multi-mode Kolda–Bader vectorization identity,
  sequential-folding form via `Matrix.seqModeProd`, and rank-one action on
  `Matrix.iteratedKroneckerVec`.
* `Matrix.iterKron_transpose_mul_kronSummand_mul_iterKron`,
  `Matrix.iterKron_transpose_mul_kronSum_mul_iterKron`,
  `Matrix.iterKron_conjTranspose_mul_kronSummand_mul_iterKron`,
  `Matrix.iterKron_conjTranspose_mul_kronSum_mul_iterKron`: Galerkin projection congruence
  identities for Kronecker summands and Kronecker sums.
* `Matrix.exists_iterKron_mulVec_tensorVec_witness`, `Matrix.exists_kronSum_galerkin_witness`,
  `Matrix.exists_iterKron_not_injective_witness`: concrete `2 × 2` non-vacuity and sharpness
  witnesses.

## References

* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  `doi:10.1017/cbo9780511840371`.
* T. G. Kolda and B. W. Bader, *Tensor Decompositions and Applications*, SIAM Rev. **51** (2009),
  455–500, `doi:10.1137/07070111x`.
* W. Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, Springer Series in Computational
  Mathematics, Vol. 42, Springer, Berlin, 2012, `doi:10.1007/978-3-642-28027-6`.

## Tags

Kronecker product, Kronecker sum, tensor vectorization, multilinear contraction, Galerkin
congruence
-/

public section

namespace Matrix

open scoped Kronecker

/-! ### 1. Reverse-colexicographic tensor vectorization (`Matrix.tensorVec`) -/

section TensorVec

/-- Reverse-colexicographic (column-major, mode `0` fastest) vectorization of a `d`-mode tensor
`X : ((k : Fin d) → Fin (n k)) → R` along `Matrix.colMajorEquiv n`. -/
def tensorVec {d : ℕ} {n : Fin d → ℕ} {R : Type*} (X : ((k : Fin d) → Fin (n k)) → R) :
    Fin (∏ k : Fin d, n k) → R :=
  fun p ↦ X ((colMajorEquiv n).symm p)

/-- Definitional expansion of `Matrix.tensorVec`. -/
theorem tensorVec_def {d : ℕ} {n : Fin d → ℕ} {R : Type*} (X : ((k : Fin d) → Fin (n k)) → R) :
    tensorVec X = fun p ↦ X ((colMajorEquiv n).symm p) := by rfl

/-- Coordinate evaluation of `Matrix.tensorVec X` at a linear index `p : Fin (∏ k, n k)`. -/
@[simp, grind =] theorem tensorVec_apply {d : ℕ} {n : Fin d → ℕ} {R : Type*}
    (X : ((k : Fin d) → Fin (n k)) → R) (p : Fin (∏ k : Fin d, n k)) :
    tensorVec X p = X ((colMajorEquiv n).symm p) := by rfl

/-- Evaluating `Matrix.tensorVec X` at `Matrix.colMajorEquiv n i` recovers `X i`. -/
@[grind =] theorem tensorVec_colMajorEquiv {d : ℕ} {n : Fin d → ℕ} {R : Type*}
    (X : ((k : Fin d) → Fin (n k)) → R) (i : (k : Fin d) → Fin (n k)) :
    tensorVec X (colMajorEquiv n i) = X i := by simp

/-- Over any semiring `R`, `Matrix.tensorVec X` coincides with `Matrix.colMajorVecEquiv R n X`. -/
theorem tensorVec_eq_colMajorVecEquiv {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Semiring R]
    (X : ((k : Fin d) → Fin (n k)) → R) :
    tensorVec X = colMajorVecEquiv R n X := by
  ext p; rw [tensorVec_apply, colMajorVecEquiv_apply]

/-- `Matrix.tensorVec` maps the zero tensor `0` to `0`. -/
@[simp, grind =] theorem tensorVec_zero {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Zero R] :
    tensorVec (0 : ((k : Fin d) → Fin (n k)) → R) = 0 := by rfl

/-- `Matrix.tensorVec` preserves entrywise addition of tensors. -/
theorem tensorVec_add {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Add R]
    (X Y : ((k : Fin d) → Fin (n k)) → R) :
    tensorVec (X + Y) = tensorVec X + tensorVec Y := by rfl

/-- `Matrix.tensorVec` commutes with entrywise scalar multiplication. -/
theorem tensorVec_smul {d : ℕ} {n : Fin d → ℕ} {R S : Type*} [SMul S R]
    (c : S) (X : ((k : Fin d) → Fin (n k)) → R) :
    tensorVec (c • X) = c • tensorVec X := by rfl

/-- `Matrix.tensorVec` is injective on `d`-mode tensors. -/
theorem tensorVec_inj {d : ℕ} {n : Fin d → ℕ} {R : Type*}
    {X Y : ((k : Fin d) → Fin (n k)) → R} (h : tensorVec X = tensorVec Y) : X = Y := by
  ext i; simpa only [tensorVec_colMajorEquiv] using congr_fun h (colMajorEquiv n i)

/-- Two-mode bridge identifying `Matrix.tensorVec` for `d = 2` with column-stacking `Matrix.vec`
along `finProdFinEquiv`. -/
theorem tensorVec_two {R : Type*} (n : Fin 2 → ℕ)
    (X : Matrix (Fin (n 0)) (Fin (n 1)) R) (c : Fin (n 1)) (r : Fin (n 0)) :
    tensorVec (n := n) (fun i ↦ X (i 0) (i 1))
      (Fin.cast ((mul_comm (n 1) (n 0)).trans (Fin.prod_univ_two n).symm)
        (finProdFinEquiv (c, r))) =
      X.vec (c, r) := by
  let i : (k : Fin 2) → Fin (n k) := Fin.cons r (Fin.cons c finZeroElim)
  have hi : colMajorEquiv n i =
      Fin.cast ((mul_comm (n 1) (n 0)).trans (Fin.prod_univ_two n).symm)
        (finProdFinEquiv (c, r)) := by
    ext
    simp only [val_colMajorEquiv, Fin.sum_univ_two, Fin.val_zero, Fintype.prod_empty, mul_one,
      Fin.val_one, Fin.prod_univ_one, Fin.castLE_zero, i, Fin.cons_zero, Fin.cons_one,
      Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk]
    ring
  rw [← hi, tensorVec_colMajorEquiv]; simp [i]

end TensorVec

/-! ### 2. Iterated Kronecker product (`Matrix.iterKron`) and vectorization identity -/

section IterKron

private def prodCastSuccEquiv {d : ℕ} (n : Fin (d + 1) → ℕ) :
    Fin (n (Fin.last d)) × Fin (∏ k : Fin d, n k.castSucc) ≃ Fin (∏ k : Fin (d + 1), n k) :=
  finProdFinEquiv.trans (finCongr ((mul_comm _ _).trans (Fin.prod_univ_castSucc n).symm))

private lemma prodCastSuccEquiv_symm_colMajorEquiv {d : ℕ} (n : Fin (d + 1) → ℕ)
    (i : (k : Fin (d + 1)) → Fin (n k)) :
    (prodCastSuccEquiv n).symm (colMajorEquiv n i) =
      (i (Fin.last d),
        colMajorEquiv (fun k : Fin d ↦ n k.castSucc) (fun k : Fin d ↦ i k.castSucc)) := by
  apply (prodCastSuccEquiv n).injective
  rw [Equiv.apply_symm_apply]
  ext
  simp only [prodCastSuccEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    finProdFinEquiv, Equiv.coe_fn_mk, val_colMajorEquiv, Fin.sum_univ_castSucc]
  have hcast : ∀ k : Fin d,
      (∏ j : Fin k.castSucc, n (Fin.castLE k.castSucc.is_lt.le j)) =
        ∏ j : Fin k, n (Fin.castSucc (Fin.castLE k.is_lt.le j)) := fun _ ↦ rfl
  have hlast :
      (∏ j : Fin (Fin.last d), n (Fin.castLE (Fin.last d).is_lt.le j)) =
        ∏ j : Fin d, n j.castSucc :=
    Fintype.prod_equiv (finCongr (Fin.val_last d)) _ _ fun _ ↦ rfl
  simp_rw [hcast, hlast]; ring

/-- Recursive reverse-order iterated Kronecker matrix product `J (d - 1) ⊗ₖ ⋯ ⊗ₖ J 0` over
`d : ℕ` (taking value `Matrix.of fun _ _ ↦ 1`, equal to `1`, at `d = 0`), indexed so mode `0`
varies fastest. -/
def iterKron :
    {d : ℕ} → {m n : Fin d → ℕ} → {R : Type*} → [CommMonoid R] →
      ((k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) R) →
      Matrix (Fin (∏ k : Fin d, m k)) (Fin (∏ k : Fin d, n k)) R
  | 0, _, _, _, _, _ => Matrix.of fun _ _ ↦ 1
  | _ + 1, m, n, _, _, J =>
      (J (Fin.last _) ⊗ₖ iterKron (fun k : Fin _ ↦ J k.castSucc)).submatrix
        (prodCastSuccEquiv m).symm (prodCastSuccEquiv n).symm

/-- Base case `d = 0` of `Matrix.iterKron` on arbitrary `Fin 0 → ℕ` profiles, identically `1`. -/
@[simp, grind =] theorem iterKron_zero_apply {m n : Fin 0 → ℕ} {R : Type*} [CommMonoid R]
    (J : (k : Fin 0) → Matrix (Fin (m k)) (Fin (n k)) R)
    (p : Fin (∏ k : Fin 0, m k)) (q : Fin (∏ k : Fin 0, n k)) :
    iterKron J p q = 1 := by rfl

/-- Base case `d = 0` of `Matrix.iterKron` on square profiles, equal to the `1 × 1` identity `1`. -/
@[simp, grind =] theorem iterKron_zero {n : Fin 0 → ℕ} {R : Type*} [CommSemiring R]
    (J : (k : Fin 0) → Matrix (Fin (n k)) (Fin (n k)) R) :
    iterKron J = 1 := by
  ext p q
  have hprod : (∏ k : Fin 0, n k) = 1 := Finset.prod_empty
  have hp : p.1 = 0 := Nat.lt_one_iff.mp (hprod ▸ p.2)
  have hq : q.1 = 0 := Nat.lt_one_iff.mp (hprod ▸ q.2)
  simp [Matrix.one_apply, Fin.ext_iff, hp, hq]

/-- Recursive step `d + 1` of `Matrix.iterKron`, peeling off mode `Fin.last d` on the left via
`Matrix.kronecker` (`⊗ₖ`). -/
theorem iterKron_succ {d : ℕ} {m n : Fin (d + 1) → ℕ} {R : Type*} [CommMonoid R]
    (J : (k : Fin (d + 1)) → Matrix (Fin (m k)) (Fin (n k)) R)
    (p : Fin (∏ k : Fin (d + 1), m k)) (q : Fin (∏ k : Fin (d + 1), n k)) :
    iterKron J p q =
      (J (Fin.last d) ⊗ₖ iterKron (fun k : Fin d ↦ J k.castSucc))
        (finProdFinEquiv.symm (Fin.cast ((Fin.prod_univ_castSucc m).trans (mul_comm _ _)) p))
        (finProdFinEquiv.symm (Fin.cast ((Fin.prod_univ_castSucc n).trans (mul_comm _ _)) q)) := by
  rfl

/-- Entrywise multi-index formula for `Matrix.iterKron J` along `Matrix.colMajorEquiv`:
`(iterKron J) (colMajorEquiv m i) (colMajorEquiv n j) = ∏ k, J k (i k) (j k)`. -/
@[simp, grind =] theorem iterKron_colMajorEquiv {d : ℕ} {m n : Fin d → ℕ} {R : Type*}
    [CommMonoid R] (J : (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) R)
    (i : (k : Fin d) → Fin (m k)) (j : (k : Fin d) → Fin (n k)) :
    iterKron J (colMajorEquiv m i) (colMajorEquiv n j) = ∏ k : Fin d, J k (i k) (j k) := by
  induction d with
  | zero => simp
  | succ d ih =>
    change (J (Fin.last d) ⊗ₖ iterKron (fun k : Fin d ↦ J k.castSucc))
      ((prodCastSuccEquiv m).symm (colMajorEquiv m i))
      ((prodCastSuccEquiv n).symm (colMajorEquiv n j)) = _
    rw [prodCastSuccEquiv_symm_colMajorEquiv, prodCastSuccEquiv_symm_colMajorEquiv,
      kronecker_apply, ih, Fin.prod_univ_castSucc, mul_comm]

/-- The iterated Kronecker product of identity matrices in every mode is the identity matrix `1`. -/
@[simp, grind =] theorem iterKron_one {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R] :
    iterKron (fun k : Fin d ↦ (1 : Matrix (Fin (n k)) (Fin (n k)) R)) = 1 := by
  ext p q
  obtain ⟨i, rfl⟩ := (colMajorEquiv n).surjective p
  obtain ⟨j, rfl⟩ := (colMajorEquiv n).surjective q
  rw [iterKron_colMajorEquiv]
  by_cases hij : i = j
  · subst hij; simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp hij
    rw [Matrix.one_apply_ne ((colMajorEquiv n).injective.ne hij)]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)

/-- Mixed-product property of `Matrix.iterKron` over a commutative semiring:
`(iterKron A) * (iterKron B) = iterKron (fun k ↦ A k * B k)`. -/
theorem iterKron_mul_iterKron {d : ℕ} {m n p : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (A : (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) R)
    (B : (k : Fin d) → Matrix (Fin (n k)) (Fin (p k)) R) :
    iterKron A * iterKron B = iterKron (fun k : Fin d ↦ A k * B k) := by
  induction d with
  | zero =>
    ext r c
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, by simp⟩]
    · simp
    · intro x _ hx; exfalso; apply hx; ext
      exact Nat.lt_one_iff.mp (by simpa using x.2)
    · intro h; exact False.elim (h (Finset.mem_univ _))
  | succ d ih =>
    have hstep : ∀ {r s : Fin (d + 1) → ℕ}
        (M : (k : Fin (d + 1)) → Matrix (Fin (r k)) (Fin (s k)) R),
        iterKron M =
          (M (Fin.last d) ⊗ₖ iterKron (fun k : Fin d ↦ M k.castSucc)).submatrix
            (prodCastSuccEquiv r).symm (prodCastSuccEquiv s).symm := fun _ ↦ rfl
    rw [hstep A, hstep B, hstep (fun k ↦ A k * B k), Matrix.submatrix_mul_equiv,
      ← Matrix.mul_kronecker_mul, ih]

/-- Transposing `Matrix.iterKron J` transposes each mode factor `J k`. -/
@[simp, grind =] theorem iterKron_transpose {d : ℕ} {m n : Fin d → ℕ} {R : Type*} [CommMonoid R]
    (J : (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) R) :
    (iterKron J)ᵀ = iterKron (fun k : Fin d ↦ (J k)ᵀ) := by
  ext p q
  obtain ⟨i, rfl⟩ := (colMajorEquiv n).surjective p
  obtain ⟨j, rfl⟩ := (colMajorEquiv m).surjective q
  simp

/-- Conjugate-transposing `Matrix.iterKron J` over a commutative star semiring conjugate-transposes
each mode factor `J k`. -/
@[simp, grind =] theorem iterKron_conjTranspose {d : ℕ} {m n : Fin d → ℕ} {R : Type*}
    [CommSemiring R] [StarRing R] (J : (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) R) :
    (iterKron J)ᴴ = iterKron (fun k : Fin d ↦ (J k)ᴴ) := by
  ext p q
  obtain ⟨i, rfl⟩ := (colMajorEquiv n).surjective p
  obtain ⟨j, rfl⟩ := (colMajorEquiv m).surjective q
  simp [star_prod]

/-- **Multi-mode vectorization identity (Kolda–Bader).** Over any commutative semiring `R`,
multiplying `tensorVec X` on the left by `iterKron J` equals `tensorVec (multilinearContract J X)`.
-/
theorem iterKron_mulVec_tensorVec {d : ℕ} {m n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (J : (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) R) (X : ((k : Fin d) → Fin (n k)) → R) :
    iterKron J *ᵥ tensorVec X = tensorVec (multilinearContract J X) := by
  ext p
  obtain ⟨i, rfl⟩ := (colMajorEquiv m).surjective p
  rw [mulVec, dotProduct, ← (colMajorEquiv n).sum_comp, tensorVec_colMajorEquiv,
    multilinearContract_apply]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [iterKron_colMajorEquiv, tensorVec_colMajorEquiv]

/-- Sequential-mode-product form of `Matrix.iterKron_mulVec_tensorVec`:
`(iterKron J) *ᵥ tensorVec X` equals
`tensorVec (castDimTensor (seqModeProdDim_self n m) (seqModeProd J X d le_rfl))`. -/
theorem iterKron_mulVec_tensorVec_seqModeProd {d : ℕ} {m n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (J : (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) R) (X : ((k : Fin d) → Fin (n k)) → R) :
    iterKron J *ᵥ tensorVec X =
      tensorVec (castDimTensor (seqModeProdDim_self n m) (seqModeProd J X d le_rfl)) := by
  rw [iterKron_mulVec_tensorVec, seqModeProd_eq_multilinearContract]

/-- Action of `Matrix.iterKron J` on a rank-one `Matrix.iteratedKroneckerVec u`:
`(iterKron J) *ᵥ iteratedKroneckerVec u = iteratedKroneckerVec (fun k ↦ J k *ᵥ u k)`. -/
theorem iterKron_mulVec_iteratedKroneckerVec {d : ℕ} {m n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (J : (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) R) (u : (k : Fin d) → Fin (n k) → R) :
    iterKron J *ᵥ iteratedKroneckerVec u = iteratedKroneckerVec (fun k : Fin d ↦ J k *ᵥ u k) := by
  rw [← colMajorVecEquiv_outerProd_eq_iteratedKroneckerVec, ← tensorVec_eq_colMajorVecEquiv,
    iterKron_mulVec_tensorVec, multilinearContract_outerProd, tensorVec_eq_colMajorVecEquiv,
    colMajorVecEquiv_outerProd_eq_iteratedKroneckerVec]

end IterKron

/-! ### 3. Kronecker summands (`Matrix.kronSummand`), Kronecker sums (`Matrix.kronSum`),
and Galerkin congruence identities -/

section KronSum

/-- Single-mode Kronecker summand `iterKron (Function.update M l (K l))`, replacing factor `l`
in `M` by `K l` and forming the iterated Kronecker product across `Fin d`. -/
def kronSummand {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommMonoid R]
    (K M : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) R) (l : Fin d) :
    Matrix (Fin (∏ k : Fin d, n k)) (Fin (∏ k : Fin d, n k)) R :=
  iterKron (Function.update M l (K l))

/-- Definitional expansion of `Matrix.kronSummand`. -/
theorem kronSummand_def {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommMonoid R]
    (K M : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) R) (l : Fin d) :
    kronSummand K M l = iterKron (Function.update M l (K l)) := by rfl

/-- Entrywise multi-index formula for `Matrix.kronSummand K M l` along `Matrix.colMajorEquiv`. -/
theorem kronSummand_apply_colMajorEquiv {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommMonoid R]
    (K M : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) R) (l : Fin d)
    (i j : (k : Fin d) → Fin (n k)) :
    kronSummand K M l (colMajorEquiv n i) (colMajorEquiv n j) =
      ∏ k : Fin d, Function.update M l (K l) k (i k) (j k) :=
  iterKron_colMajorEquiv (Function.update M l (K l)) i j

private lemma fun_update_eq_of_eq {d : ℕ} {α : Fin d → Type*}
    (f g : (k : Fin d) → α k) (l : Fin d) (a : α l)
    (h0 : f l = a) (h1 : ∀ k ≠ l, f k = g k) :
    f = Function.update g l a := by
  funext k
  by_cases hkl : k = l
  · subst hkl; simp [h0]
  · simp [Function.update_of_ne hkl, h1 k hkl]

/-- Transposing `Matrix.kronSummand K M l` transposes both matrix families `K` and `M`. -/
@[simp, grind =] theorem kronSummand_transpose {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommMonoid R]
    (K M : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) R) (l : Fin d) :
    (kronSummand K M l)ᵀ = kronSummand (fun k ↦ (K k)ᵀ) (fun k ↦ (M k)ᵀ) l := by
  rw [kronSummand_def, kronSummand_def, iterKron_transpose]
  exact congr_arg iterKron <| fun_update_eq_of_eq _ _ l _ (by simp) fun k hk ↦ by
    simp [Function.update_of_ne hk]

/-- Conjugate-transposing `Matrix.kronSummand K M l` conjugate-transposes both `K` and `M`. -/
@[simp, grind =] theorem kronSummand_conjTranspose {d : ℕ} {n : Fin d → ℕ} {R : Type*}
    [CommSemiring R] [StarRing R]
    (K M : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) R) (l : Fin d) :
    (kronSummand K M l)ᴴ = kronSummand (fun k ↦ (K k)ᴴ) (fun k ↦ (M k)ᴴ) l := by
  rw [kronSummand_def, kronSummand_def, iterKron_conjTranspose]
  exact congr_arg iterKron <| fun_update_eq_of_eq _ _ l _ (by simp) fun k hk ↦ by
    simp [Function.update_of_ne hk]

/-- Multi-mode Kronecker sum `∑ l : Fin d, kronSummand K M l` of square matrix families `K` and `M`
over a commutative semiring `R`. -/
def kronSum {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (K M : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) R) :
    Matrix (Fin (∏ k : Fin d, n k)) (Fin (∏ k : Fin d, n k)) R :=
  ∑ l : Fin d, kronSummand K M l

/-- Definitional expansion of `Matrix.kronSum`. -/
theorem kronSum_def {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (K M : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) R) :
    kronSum K M = ∑ l : Fin d, kronSummand K M l := by rfl

/-- Transposing `Matrix.kronSum K M` transposes both matrix families `K` and `M`. -/
@[simp, grind =] theorem kronSum_transpose {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (K M : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) R) :
    (kronSum K M)ᵀ = kronSum (fun k ↦ (K k)ᵀ) (fun k ↦ (M k)ᵀ) := by
  simp [kronSum_def, transpose_sum]

/-- Conjugate-transposing `Matrix.kronSum K M` conjugate-transposes both `K` and `M`. -/
@[simp, grind =] theorem kronSum_conjTranspose {d : ℕ} {n : Fin d → ℕ} {R : Type*}
    [CommSemiring R] [StarRing R] (K M : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) R) :
    (kronSum K M)ᴴ = kronSum (fun k ↦ (K k)ᴴ) (fun k ↦ (M k)ᴴ) := by
  simp [kronSum_def, conjTranspose_sum]

/-- Galerkin congruence transformation of a single Kronecker summand: if `(U k)ᵀ * M k * U k = 1`
and `(U k)ᵀ * K k * U k = D k` for all `k : Fin d`, then
`(iterKron U)ᵀ * kronSummand K M l * iterKron U = kronSummand D (fun _ ↦ 1) l`. -/
theorem iterKron_transpose_mul_kronSummand_mul_iterKron {d : ℕ} {m n : Fin d → ℕ} {R : Type*}
    [CommSemiring R] (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (m k)) R)
    (K M : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) R)
    (D : (k : Fin d) → Matrix (Fin (m k)) (Fin (m k)) R)
    (hM : ∀ k : Fin d, (U k)ᵀ * M k * U k = 1)
    (hK : ∀ k : Fin d, (U k)ᵀ * K k * U k = D k) (l : Fin d) :
    (iterKron U)ᵀ * kronSummand K M l * iterKron U = kronSummand D (fun _ ↦ 1) l := by
  rw [kronSummand_def, kronSummand_def, iterKron_transpose, iterKron_mul_iterKron,
    iterKron_mul_iterKron]
  exact congr_arg iterKron <| fun_update_eq_of_eq _ _ l _ (by simp [hK]) fun k hk ↦ by
    simp [Function.update_of_ne hk, hM]

/-- Galerkin congruence transformation of a multi-mode Kronecker sum: if `(U k)ᵀ * M k * U k = 1`
and `(U k)ᵀ * K k * U k = D k` for all `k : Fin d`, then
`(iterKron U)ᵀ * kronSum K M * iterKron U = kronSum D (fun _ ↦ 1)`. -/
theorem iterKron_transpose_mul_kronSum_mul_iterKron {d : ℕ} {m n : Fin d → ℕ} {R : Type*}
    [CommSemiring R] (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (m k)) R)
    (K M : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) R)
    (D : (k : Fin d) → Matrix (Fin (m k)) (Fin (m k)) R)
    (hM : ∀ k : Fin d, (U k)ᵀ * M k * U k = 1)
    (hK : ∀ k : Fin d, (U k)ᵀ * K k * U k = D k) :
    (iterKron U)ᵀ * kronSum K M * iterKron U = kronSum D (fun _ ↦ 1) := by
  rw [kronSum_def, kronSum_def, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦
    iterKron_transpose_mul_kronSummand_mul_iterKron U K M D hM hK l

/-- Unitary/conjugate-transpose Galerkin congruence for a single Kronecker summand: if
`(U k)ᴴ * M k * U k = 1` and `(U k)ᴴ * K k * U k = D k` for all `k : Fin d`, then
`(iterKron U)ᴴ * kronSummand K M l * iterKron U = kronSummand D (fun _ ↦ 1) l`. -/
theorem iterKron_conjTranspose_mul_kronSummand_mul_iterKron {d : ℕ} {m n : Fin d → ℕ} {R : Type*}
    [CommSemiring R] [StarRing R] (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (m k)) R)
    (K M : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) R)
    (D : (k : Fin d) → Matrix (Fin (m k)) (Fin (m k)) R)
    (hM : ∀ k : Fin d, (U k)ᴴ * M k * U k = 1)
    (hK : ∀ k : Fin d, (U k)ᴴ * K k * U k = D k) (l : Fin d) :
    (iterKron U)ᴴ * kronSummand K M l * iterKron U = kronSummand D (fun _ ↦ 1) l := by
  rw [kronSummand_def, kronSummand_def, iterKron_conjTranspose, iterKron_mul_iterKron,
    iterKron_mul_iterKron]
  exact congr_arg iterKron <| fun_update_eq_of_eq _ _ l _ (by simp [hK]) fun k hk ↦ by
    simp [Function.update_of_ne hk, hM]

/-- Unitary/conjugate-transpose Galerkin congruence for a multi-mode Kronecker sum: if
`(U k)ᴴ * M k * U k = 1` and `(U k)ᴴ * K k * U k = D k` for all `k : Fin d`, then
`(iterKron U)ᴴ * kronSum K M * iterKron U = kronSum D (fun _ ↦ 1)`. -/
theorem iterKron_conjTranspose_mul_kronSum_mul_iterKron {d : ℕ} {m n : Fin d → ℕ} {R : Type*}
    [CommSemiring R] [StarRing R] (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (m k)) R)
    (K M : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) R)
    (D : (k : Fin d) → Matrix (Fin (m k)) (Fin (m k)) R)
    (hM : ∀ k : Fin d, (U k)ᴴ * M k * U k = 1)
    (hK : ∀ k : Fin d, (U k)ᴴ * K k * U k = D k) :
    (iterKron U)ᴴ * kronSum K M * iterKron U = kronSum D (fun _ ↦ 1) := by
  rw [kronSum_def, kronSum_def, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦
    iterKron_conjTranspose_mul_kronSummand_mul_iterKron U K M D hM hK l

end KronSum

/-! ### 4. Concrete `d = 2` non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive non-vacuity witness for `Matrix.iterKron_mulVec_tensorVec` at `d = 2` over `ℝ`
with non-diagonal mode matrices `J 0`, `J 1` (`J k 0 1 ≠ 0`), full-rank `2 × 2` tensor `X`, and
nonzero vectorized output. -/
theorem exists_iterKron_mulVec_tensorVec_witness :
    ∃ (J : (k : Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (X : ((k : Fin 2) → Fin 2) → ℝ),
      (∀ k, J k 0 1 ≠ 0) ∧
      (iterKron J) *ᵥ tensorVec X = tensorVec (multilinearContract J X) ∧
      tensorVec X ≠ 0 ∧ (iterKron J) *ᵥ tensorVec X ≠ 0 := by
  let J : (k : Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := ![givensFinTwo, givensFinTwo]
  let X : ((k : Fin 2) → Fin 2) → ℝ :=
    fun i ↦ if i 0 = 0 then (if i 1 = 0 then (1 : ℝ) else 2) else (if i 1 = 0 then 3 else 5)
  refine ⟨J, X, ?_, iterKron_mulVec_tensorVec J X, ?_, ?_⟩
  · intro k; fin_cases k <;> exact givensFinTwo_offDiag_ne_zero
  · intro hX
    have h0 := congr_fun hX (colMajorEquiv (fun _ : Fin 2 ↦ 2) fun _ ↦ 0)
    simp [X] at h0
  · rw [iterKron_mulVec_tensorVec]
    intro hY
    have h0 := congr_fun hY (colMajorEquiv (fun _ : Fin 2 ↦ 2) fun _ ↦ 0)
    simp only [tensorVec_colMajorEquiv, Pi.zero_apply, multilinearContract_apply,
      Fin.prod_univ_two] at h0
    rw [← (piFinTwoEquiv fun _ : Fin 2 ↦ Fin 2).symm.sum_comp, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at h0
    simp only [piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one, J,
      Matrix.cons_val_zero, Matrix.cons_val_one, givensFinTwo_def, Matrix.of_apply, X,
      one_ne_zero, ↓reduceIte] at h0
    norm_num at h0

/-- Positive non-vacuity witness for `Matrix.iterKron_transpose_mul_kronSum_mul_iterKron` at
`d = 2` over `ℝ` using `Matrix.givensFinTwo` (`U k 0 1 ≠ 0`) and nontrivial symmetric stiffness
matrices `K k`. -/
theorem exists_kronSum_galerkin_witness :
    ∃ (U K M D : (k : Fin 2) → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ k, U k 0 1 ≠ 0) ∧
      (∀ k, (U k)ᵀ * M k * U k = 1) ∧
      (∀ k, (U k)ᵀ * K k * U k = D k) ∧
      (iterKron U)ᵀ * kronSum K M * iterKron U = kronSum D (fun _ ↦ 1) ∧
      kronSum K M ≠ 0 := by
  let U : (k : Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := ![givensFinTwo, givensFinTwo]
  let M : (k : Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let K : (k : Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := ![diagonal ![2, 3], diagonal ![2, 3]]
  let D : (k : Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ (U k)ᵀ * K k * U k
  have hM : ∀ k : Fin 2, (U k)ᵀ * M k * U k = 1 := by
    intro k; fin_cases k <;>
      simpa [U, M] using isOrthonormalCols_iff.mp isOrthonormalCols_givensFinTwo
  have hK : ∀ k : Fin 2, (U k)ᵀ * K k * U k = D k := fun _ ↦ rfl
  refine ⟨U, K, M, D, ?_, hM, hK,
    iterKron_transpose_mul_kronSum_mul_iterKron U K M D hM hK, ?_⟩
  · intro k; fin_cases k <;> exact givensFinTwo_offDiag_ne_zero
  · intro hsum
    have h00 := congr_fun
      (congr_fun hsum (colMajorEquiv (fun _ : Fin 2 ↦ 2) fun _ ↦ 0))
      (colMajorEquiv (fun _ : Fin 2 ↦ 2) fun _ ↦ 0)
    simp only [kronSum_def, Matrix.sum_apply, Fin.sum_univ_two, kronSummand_apply_colMajorEquiv,
      Fin.prod_univ_two, Matrix.zero_apply] at h00
    simp [K, M] at h00

/-- Sharpness witness at `d = 2`: if one mode matrix is singular (`J 0 = 0`), then
`Matrix.iterKron J` has nontrivial kernel even when the remaining mode factor `J 1 = 1` is the
identity. -/
theorem exists_iterKron_not_injective_witness :
    ∃ (J : (k : Fin 2) → Matrix (Fin 2) (Fin 2) ℝ),
      J 1 = 1 ∧ ¬ Function.Injective (iterKron J).mulVec := by
  let J : (k : Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := ![(0 : Matrix (Fin 2) (Fin 2) ℝ), 1]
  refine ⟨J, rfl, fun hinj ↦ ?_⟩
  have h0 : iterKron J = 0 := by
    ext p q
    obtain ⟨i, rfl⟩ := (colMajorEquiv (fun _ : Fin 2 ↦ 2)).surjective p
    obtain ⟨j, rfl⟩ := (colMajorEquiv (fun _ : Fin 2 ↦ 2)).surjective q
    rw [iterKron_colMajorEquiv, Matrix.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2)) (by simp [J])
  have heq : (iterKron J).mulVec 0 = (iterKron J).mulVec 1 := by simp [h0]
  have h01 := congr_fun (hinj heq) ⟨0, by simp⟩
  simp at h01

end Witnesses

end Matrix
