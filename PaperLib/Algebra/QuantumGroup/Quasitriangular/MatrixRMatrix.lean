module

public import PaperLib.Algebra.QuantumGroup.Quasitriangular.OrientedQuantum
public import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.MatrixAlgebra

/-!
# Jimbo Matrix Oriented Quantum Algebras

Over an arbitrary commutative ring `K`, a unit `a : Kˣ`, and any matrix size `n : ℕ`, we
formalize the Kauffman--Radford Jimbo-type oriented quantum algebra `(M_n(K), p_{a,n}, f, f)`:

1. `Matrix.jimboDiagUnit`, `Matrix.jimboAut`: the diagonal unit
   `diag(1, a, ..., a^{n-1})` and the conjugation automorphism
   `f(E_{ij}) = a^{i - j} E_{ij}`.
2. `Matrix.jimboRElem`, `Matrix.jimboRUnit`: the Jimbo $R$-matrix element `p_{a,n}` in
   `M_n(K) ⊗[K] M_n(K)` and its bundled unit with inverse `p_{a⁻¹,n}`.
3. Diagonal invariance `(f ⊗ f)(p_{a,n}) = p_{a,n}`, opposite-right inversion
   `E((f ⊗ id)(p_{a⁻¹,n})) E((id ⊗ f)(p_{a,n})) = 1` via telescoping diagonal blocks, and the
   quantum Yang--Baxter equation via Kronecker matrix identification.
4. `Matrix.jimboOrientedQuantum`: the `Algebra.OrientedQuantum K (Matrix (Fin n) (Fin n) K)`
   structure together with non-degenerate witnesses on `Matrix (Fin 2) (Fin 2) ℚ` at `a = 2`.

All constructions and proofs are formalized under standard Lean axioms.

## Main declarations

- `Matrix.jimboDiagUnit`, `Matrix.jimboAut`: diagonal conjugation unit and automorphism on
  `Matrix (Fin n) (Fin n) K`.
- `Matrix.jimboRElem`, `Matrix.jimboRUnit`: Jimbo $R$-element and its multiplicative unit.
- `Matrix.map_jimboAut_jimboRElem`, `Matrix.jimbo_mul_opRight_eq_one`,
  `Matrix.jimbo_opRight_mul_eq_one`, `Matrix.jimbo_yang_baxter_elem`: oriented quantum algebra
  axioms for the Jimbo matrix family.
- `Matrix.jimboOrientedQuantum`: bundled `Algebra.OrientedQuantum` instance on matrix algebras.
- `Matrix.jimboAut_two_ne_refl`, `Matrix.jimboRElem_two_ne_one`,
  `Matrix.exists_jimboOrientedQuantum_nontrivial`: concrete non-degenerate witnesses on `2 × 2`
  rational matrices.
-/

public section

open scoped TensorProduct Kronecker
open PaperLib.Algebra.TensorProduct
  (include12 include13 include23 include12_tmul include13_tmul include23_tmul)

namespace Matrix

section DiagonalAutomorphism

variable {K : Type*} [CommRing K]

/-- Diagonal unit `diag(1, a, ..., a^{n-1})` in `(Matrix (Fin n) (Fin n) K)ˣ`. -/
def jimboDiagUnit (n : ℕ) (a : Kˣ) : (Matrix (Fin n) (Fin n) K)ˣ where
  val := Matrix.diagonal (fun i : Fin n ↦ ((a ^ (i : ℕ) : Kˣ) : K))
  inv := Matrix.diagonal (fun i : Fin n ↦ (((a ^ (i : ℕ))⁻¹ : Kˣ) : K))
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]; ext
    simp only [Matrix.diagonal_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_apply]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]; ext
    simp only [Matrix.diagonal_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_apply]

/-- Equational definition of `Matrix.jimboDiagUnit`. -/
theorem jimboDiagUnit_def (n : ℕ) (a : Kˣ) :
    jimboDiagUnit n a =
      { val := Matrix.diagonal (fun i : Fin n ↦ ((a ^ (i : ℕ) : Kˣ) : K))
        inv := Matrix.diagonal (fun i : Fin n ↦ (((a ^ (i : ℕ))⁻¹ : Kˣ) : K))
        val_inv := by
          rw [Matrix.diagonal_mul_diagonal]; ext; simp only [Matrix.diagonal_apply,
            ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply]
        inv_val := by
          rw [Matrix.diagonal_mul_diagonal]; ext; simp only [Matrix.diagonal_apply,
            ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply] } := by rfl

@[simp, grind =] theorem coe_jimboDiagUnit (n : ℕ) (a : Kˣ) :
    (jimboDiagUnit n a : Matrix (Fin n) (Fin n) K) =
      Matrix.diagonal (fun i : Fin n ↦ ((a ^ (i : ℕ) : Kˣ) : K)) := by rfl

@[simp, grind =] theorem coe_inv_jimboDiagUnit (n : ℕ) (a : Kˣ) :
    (((jimboDiagUnit n a)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) =
      Matrix.diagonal (fun i : Fin n ↦ (((a ^ (i : ℕ))⁻¹ : Kˣ) : K)) := by rfl

/-- Inverting the parameter `a` inverts `Matrix.jimboDiagUnit`. -/
theorem jimboDiagUnit_inv (n : ℕ) (a : Kˣ) :
    jimboDiagUnit (K := K) n a⁻¹ = (jimboDiagUnit n a)⁻¹ := by
  ext i j; simp only [coe_jimboDiagUnit, coe_inv_jimboDiagUnit, Matrix.diagonal_apply, inv_pow]

/-- Inner conjugation `M ↦ D_a M D_a⁻¹` as an automorphism of `Matrix (Fin n) (Fin n) K`,
sending `E_{ij}` to `a^{i - j} E_{ij}`. -/
def jimboAut (n : ℕ) (a : Kˣ) : Matrix (Fin n) (Fin n) K ≃ₐ[K] Matrix (Fin n) (Fin n) K where
  toFun M := (jimboDiagUnit n a : Matrix (Fin n) (Fin n) K) * M *
    (((jimboDiagUnit n a)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K)
  invFun M := (((jimboDiagUnit n a)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) :
      Matrix (Fin n) (Fin n) K) * M * (jimboDiagUnit n a : Matrix (Fin n) (Fin n) K)
  left_inv M := by
    dsimp only; simp only [mul_assoc]; rw [Units.inv_mul, mul_one, ← mul_assoc, Units.inv_mul,
      one_mul]
  right_inv M := by
    dsimp only; simp only [mul_assoc]; rw [Units.mul_inv, mul_one, ← mul_assoc, Units.mul_inv,
      one_mul]
  map_mul' M N := by
    simp only [mul_assoc]
    rw [← mul_assoc (((jimboDiagUnit n a)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) :
        Matrix (Fin n) (Fin n) K) (jimboDiagUnit n a : Matrix (Fin n) (Fin n) K),
      Units.inv_mul, one_mul]
  map_add' M N := by simp only [mul_add, add_mul]
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
      Units.mul_inv]

/-- Equational definition of `Matrix.jimboAut`. -/
theorem jimboAut_def (n : ℕ) (a : Kˣ) :
    jimboAut (K := K) n a =
      { toFun := fun M ↦ (jimboDiagUnit n a : Matrix (Fin n) (Fin n) K) * M *
          (((jimboDiagUnit n a)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K)
        invFun := fun M ↦ (((jimboDiagUnit n a)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) :
            Matrix (Fin n) (Fin n) K) * M * (jimboDiagUnit n a : Matrix (Fin n) (Fin n) K)
        left_inv := fun _ ↦ by dsimp only; simp only [mul_assoc]; rw [Units.inv_mul, mul_one,
          ← mul_assoc, Units.inv_mul, one_mul]
        right_inv := fun _ ↦ by dsimp only; simp only [mul_assoc]; rw [Units.mul_inv, mul_one,
          ← mul_assoc, Units.mul_inv, one_mul]
        map_mul' := fun _ _ ↦ by
          simp only [mul_assoc]; rw [← mul_assoc (((jimboDiagUnit n a)⁻¹ :
            (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) (jimboDiagUnit n a : _),
            Units.inv_mul, one_mul]
        map_add' := fun _ _ ↦ by simp only [mul_add, add_mul]
        commutes' := fun _ ↦ by simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm,
          smul_mul_assoc, mul_one, Units.mul_inv] } := by rfl

@[simp, grind =] theorem jimboAut_apply (n : ℕ) (a : Kˣ) (M : Matrix (Fin n) (Fin n) K) :
    jimboAut n a M = (jimboDiagUnit n a : Matrix (Fin n) (Fin n) K) * M *
      (((jimboDiagUnit n a)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) :
        Matrix (Fin n) (Fin n) K) := by rfl

@[simp, grind =] theorem jimboAut_symm_apply (n : ℕ) (a : Kˣ) (M : Matrix (Fin n) (Fin n) K) :
    (jimboAut n a).symm M =
      (((jimboDiagUnit n a)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) * M *
        (jimboDiagUnit n a : Matrix (Fin n) (Fin n) K) := by rfl

@[simp, grind =] theorem jimboAut_inv (n : ℕ) (a : Kˣ) :
    jimboAut (K := K) n a⁻¹ = (jimboAut n a).symm := by
  ext M
  simp only [jimboAut_apply, jimboAut_symm_apply, jimboDiagUnit_inv, inv_inv]

/-- At `a = 1`, `Matrix.jimboAut` is the identity automorphism. -/
@[simp, grind =] theorem jimboAut_one (n : ℕ) :
    jimboAut (K := K) n 1 = AlgEquiv.refl := by
  ext M
  simp only [jimboAut_apply, coe_jimboDiagUnit, coe_inv_jimboDiagUnit, one_pow, inv_one,
    Units.val_one, Matrix.diagonal_one, one_mul, mul_one, AlgEquiv.coe_refl, id_eq]

@[simp high, grind =] theorem jimboAut_single (n : ℕ) (a : Kˣ) (i j : Fin n) (c : K) :
    jimboAut n a (Matrix.single i j c) =
      (((a ^ ((i : ℤ) - (j : ℤ)) : Kˣ) : K) * c) • Matrix.single i j 1 := by
  ext r s
  rw [jimboAut_apply, coe_jimboDiagUnit, coe_inv_jimboDiagUnit, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, Matrix.single_apply]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    have hz : (a ^ (i : ℕ) : Kˣ) * (a ^ (j : ℕ))⁻¹ = a ^ ((i : ℤ) - (j : ℤ)) := by
      rw [zpow_sub, zpow_natCast, zpow_natCast]
    calc ((a ^ (i : ℕ) : Kˣ) : K) * c * (((a ^ (j : ℕ))⁻¹ : Kˣ) : K)
        = (((a ^ (i : ℕ) * (a ^ (j : ℕ))⁻¹ : Kˣ) : K) * c) := by rw [Units.val_mul]; ring
      _ = (((a ^ ((i : ℤ) - (j : ℤ)) : Kˣ) : K) * c) * 1 := by rw [hz, mul_one]
  · simp only [mul_zero, zero_mul]

end DiagonalAutomorphism

section JimboRElement

variable {K : Type*} [CommRing K]

/-- Jimbo $R$-matrix element `p_{a,n} ∈ M_n(K) ⊗[K] M_n(K)`. -/
def jimboRElem (n : ℕ) (a : Kˣ) : Matrix (Fin n) (Fin n) K ⊗[K] Matrix (Fin n) (Fin n) K :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i < j then
      ((a : K) - ((a⁻¹ : Kˣ) : K)) • (Matrix.single i j (1 : K) ⊗ₜ[K] Matrix.single j i (1 : K)) +
        (Matrix.single i i (1 : K) ⊗ₜ[K] Matrix.single j j (1 : K))
    else if i = j then
      (a : K) • (Matrix.single i i (1 : K) ⊗ₜ[K] Matrix.single i i (1 : K))
    else Matrix.single i i (1 : K) ⊗ₜ[K] Matrix.single j j (1 : K)

/-- Equational definition of `Matrix.jimboRElem`. -/
theorem jimboRElem_def (n : ℕ) (a : Kˣ) :
    jimboRElem (K := K) n a =
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j then
          ((a : K) - ((a⁻¹ : Kˣ) : K)) •
            (Matrix.single i j (1 : K) ⊗ₜ[K] Matrix.single j i (1 : K)) +
            (Matrix.single i i (1 : K) ⊗ₜ[K] Matrix.single j j (1 : K))
        else if i = j then
          (a : K) • (Matrix.single i i (1 : K) ⊗ₜ[K] Matrix.single i i (1 : K))
        else Matrix.single i i (1 : K) ⊗ₜ[K] Matrix.single j j (1 : K) := by rfl

/-- Decomposition of `Matrix.jimboRElem` into its strictly upper-triangular cross terms, diagonal
terms, and off-diagonal idempotent terms. -/
theorem jimboRElem_eq_sum (n : ℕ) (a : Kˣ) :
    jimboRElem (K := K) n a =
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        ((a : K) - ((a⁻¹ : Kˣ) : K)) •
          (Matrix.single i j (1 : K) ⊗ₜ[K] Matrix.single j i (1 : K))) +
      (∑ i : Fin n, (a : K) • (Matrix.single i i (1 : K) ⊗ₜ[K] Matrix.single i i (1 : K))) +
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j),
        Matrix.single i i (1 : K) ⊗ₜ[K] Matrix.single j j (1 : K)) := by
  rw [jimboRElem_def]; simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsplit : ∀ j : Fin n,
      (if i < j then ((a : K) - ((a⁻¹ : Kˣ) : K)) •
            (Matrix.single i j (1 : K) ⊗ₜ[K] Matrix.single j i (1 : K)) +
            Matrix.single i i (1 : K) ⊗ₜ[K] Matrix.single j j (1 : K)
        else if i = j then (a : K) • (Matrix.single i i (1 : K) ⊗ₜ[K] Matrix.single i i 1)
        else Matrix.single i i (1 : K) ⊗ₜ[K] Matrix.single j j (1 : K)) =
        (if i < j then ((a : K) - ((a⁻¹ : Kˣ) : K)) •
            (Matrix.single i j (1 : K) ⊗ₜ[K] Matrix.single j i (1 : K)) else 0) +
          ((if i = j then (a : K) • (Matrix.single i i (1 : K) ⊗ₜ[K] Matrix.single i i 1)
            else 0) +
          (if i ≠ j then Matrix.single i i (1 : K) ⊗ₜ[K] Matrix.single j j (1 : K) else 0)) := by
    intro j; rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt, hlt.ne]
    · simp
    · simp [not_lt_of_gt hgt, hgt.ne.symm]
  simp_rw [hsplit, Finset.sum_add_distrib, add_assoc]
  congr 2; rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj.symm]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- At `a = 1`, `Matrix.jimboRElem` equals `1`. -/
@[simp, grind =] theorem jimboRElem_one (n : ℕ) :
    jimboRElem (K := K) n 1 = 1 := by
  rw [jimboRElem_def]
  simp only [Units.val_one, inv_one, sub_self, zero_smul, zero_add, one_smul]
  have hsum : ∑ i : Fin n, ∑ j : Fin n,
      (if i < j then Matrix.single i i (1 : K) ⊗ₜ[K] Matrix.single j j (1 : K)
        else if i = j then Matrix.single i i (1 : K) ⊗ₜ[K] Matrix.single i i (1 : K)
        else Matrix.single i i (1 : K) ⊗ₜ[K] Matrix.single j j (1 : K)) =
      ∑ i : Fin n, ∑ j : Fin n,
        Matrix.single i i (1 : K) ⊗ₜ[K] Matrix.single j j (1 : K) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with _ heq <;> [rfl; (subst heq; rfl); rfl]
  rw [hsum]
  simp_rw [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, Matrix.sum_single_one,
    Algebra.TensorProduct.one_def]

private def jimboMatrix (n : ℕ) (a : Kˣ) : Matrix (Fin n × Fin n) (Fin n × Fin n) K :=
  Matrix.of fun r c ↦
    (if c = r then (if r.1 = r.2 then (a : K) else 1) else 0) +
      (if r.1 < r.2 then if c = (r.2, r.1) then (a : K) - ((a⁻¹ : Kˣ) : K) else 0 else 0)

private lemma kroneckerAlgEquiv_single_tmul_single (n : ℕ) (i j k l : Fin n) :
    Matrix.kroneckerAlgEquiv (Fin n) (Fin n) K
        (Matrix.single i j (1 : K) ⊗ₜ[K] Matrix.single k l (1 : K)) =
      Matrix.single (i, k) (j, l) 1 := by
  change Matrix.single i j (1 : K) ⊗ₖ Matrix.single k l 1 = Matrix.single (i, k) (j, l) 1
  rw [Matrix.single_kronecker_single, mul_one]

private lemma kroneckerAlgEquiv_jimboRElem (n : ℕ) (a : Kˣ) :
    Matrix.kroneckerAlgEquiv (Fin n) (Fin n) K (jimboRElem n a) = jimboMatrix n a := by
  rw [jimboRElem_def]; ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
  simp only [map_sum, jimboMatrix, Matrix.of_apply, Matrix.sum_apply]
  have hzero : ∀ x y : Fin n, x ≠ r₁ ∨ y ≠ r₂ →
      (Matrix.kroneckerAlgEquiv (Fin n) (Fin n) K
        (if x < y then ((a : K) - ((a⁻¹ : Kˣ) : K)) •
            (Matrix.single x y (1 : K) ⊗ₜ[K] Matrix.single y x (1 : K)) +
            (Matrix.single x x (1 : K) ⊗ₜ[K] Matrix.single y y (1 : K))
          else if x = y then (a : K) •
            (Matrix.single x x (1 : K) ⊗ₜ[K] Matrix.single x x (1 : K))
          else Matrix.single x x (1 : K) ⊗ₜ[K] Matrix.single y y (1 : K)))
        (r₁, r₂) (c₁, c₂) = 0 := by
    intro x y hxy; split_ifs with _ heq
    · simp only [map_add, map_smul, kroneckerAlgEquiv_single_tmul_single, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, Prod.mk.injEq]
      rcases hxy with hx | hy <;> [simp [hx]; simp [hy]]
    · subst heq; simp only [map_smul, kroneckerAlgEquiv_single_tmul_single, Matrix.smul_apply,
        smul_eq_mul, Matrix.single_apply, Prod.mk.injEq]
      rcases hxy with hx | hy <;> [simp [hx]; simp [hy]]
    · simp only [kroneckerAlgEquiv_single_tmul_single, Matrix.single_apply, Prod.mk.injEq]
      rcases hxy with hx | hy <;> [simp [hx]; simp [hy]]
  rw [Finset.sum_eq_single r₁, Finset.sum_eq_single r₂]
  · rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · simp only [hlt, ↓reduceIte, map_add, map_smul, kroneckerAlgEquiv_single_tmul_single,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, Prod.mk.injEq,
        true_and, hlt.ne, mul_ite, mul_one, mul_zero, @eq_comm _ r₂ c₁, @eq_comm _ r₁ c₂,
        @eq_comm _ r₁ c₁, @eq_comm _ r₂ c₂]
      exact add_comm _ _
    · simp only [lt_irrefl, ↓reduceIte, map_smul, kroneckerAlgEquiv_single_tmul_single,
        Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, Prod.mk.injEq, true_and, add_zero,
        mul_ite, mul_one, mul_zero, @eq_comm _ r₁]
    · simp only [not_lt_of_gt hgt, hgt.ne.symm, ↓reduceIte, kroneckerAlgEquiv_single_tmul_single,
        Matrix.single_apply, Prod.mk.injEq, true_and, add_zero, @eq_comm _ r₁, @eq_comm _ r₂]
  · intro y _ hy; exact hzero r₁ y (Or.inr hy)
  · exact fun h ↦ absurd (Finset.mem_univ r₂) h
  · exact fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ hzero x y (Or.inl hx)
  · exact fun h ↦ absurd (Finset.mem_univ r₁) h

private lemma sum_two_delta {α : Type*} [Fintype α] [DecidableEq α]
    (u v : α) (p : Prop) [Decidable p] (w₁ w₂ : K) (g : α → K) :
    ∑ k : α, ((if k = u then w₁ else 0) + (if p then if k = v then w₂ else 0 else 0)) * g k =
      w₁ * g u + (if p then w₂ * g v else 0) := by
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1 <;> [simp [ite_mul]; (split_ifs <;> simp [ite_mul])]

/-- Right inverse identity `p_{a,n} * p_{a⁻¹,n} = 1` in `M_n(K) ⊗[K] M_n(K)`. -/
theorem jimboRElem_mul_inv (n : ℕ) (a : Kˣ) :
    jimboRElem (K := K) n a * jimboRElem n a⁻¹ = 1 := by
  apply (Matrix.kroneckerAlgEquiv (Fin n) (Fin n) K).injective
  rw [map_mul, map_one, kroneckerAlgEquiv_jimboRElem, kroneckerAlgEquiv_jimboRElem]
  ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩; rw [Matrix.mul_apply, Matrix.one_apply]
  have hL : ∀ k, jimboMatrix n a (r₁, r₂) k =
      (if k = (r₁, r₂) then (if r₁ = r₂ then (a : K) else 1) else 0) +
        (if r₁ < r₂ then if k = (r₂, r₁) then (a : K) - ((a⁻¹ : Kˣ) : K) else 0 else 0) :=
    fun _ ↦ rfl
  simp_rw [hL, sum_two_delta]; simp only [jimboMatrix, Matrix.of_apply, inv_inv]
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · by_cases hc1 : (c₁, c₂) = (r₁, r₂)
    · rw [hc1]; simp [hlt, hlt.ne, lt_asymm hlt, Prod.mk.injEq, hlt.ne.symm]
    · by_cases hc2 : (c₁, c₂) = (r₂, r₁)
      · rw [hc2]; simp [hlt, hlt.ne, lt_asymm hlt, Prod.mk.injEq, hlt.ne.symm]
      · have hne1 : ¬ (r₁ = c₁ ∧ r₂ = c₂) := fun ⟨h1, h2⟩ ↦ hc1 (Prod.ext h1.symm h2.symm)
        have hne1' : ¬ (c₁ = r₁ ∧ c₂ = r₂) := fun ⟨h1, h2⟩ ↦ hc1 (Prod.ext h1 h2)
        simp [hlt, hlt.ne, lt_asymm hlt, hne1, hne1', hc2]
  · by_cases hc : (c₁, c₂) = (r₁, r₁)
    · rw [hc]; simp [← Units.val_mul]
    · simp [hc, Ne.symm hc]
  · by_cases hc : (c₁, c₂) = (r₁, r₂)
    · rw [hc]; simp [hgt.ne.symm, not_lt_of_gt hgt]
    · simp [hc, Ne.symm hc, hgt.ne.symm, not_lt_of_gt hgt]

/-- Left inverse identity `p_{a⁻¹,n} * p_{a,n} = 1` in `M_n(K) ⊗[K] M_n(K)`. -/
theorem jimboRElem_inv_mul (n : ℕ) (a : Kˣ) :
    jimboRElem (K := K) n a⁻¹ * jimboRElem n a = 1 := by
  simpa only [inv_inv] using jimboRElem_mul_inv (K := K) n a⁻¹

/-- The Jimbo $R$-matrix element `p_{a,n}` bundled as a unit in `(M_n(K) ⊗[K] M_n(K))ˣ`. -/
def jimboRUnit (n : ℕ) (a : Kˣ) :
    (Matrix (Fin n) (Fin n) K ⊗[K] Matrix (Fin n) (Fin n) K)ˣ where
  val := jimboRElem n a
  inv := jimboRElem n a⁻¹
  val_inv := jimboRElem_mul_inv n a
  inv_val := jimboRElem_inv_mul n a

/-- Equational definition of `Matrix.jimboRUnit`. -/
theorem jimboRUnit_def (n : ℕ) (a : Kˣ) :
    jimboRUnit (K := K) n a =
      { val := jimboRElem n a
        inv := jimboRElem n a⁻¹
        val_inv := jimboRElem_mul_inv n a
        inv_val := jimboRElem_inv_mul n a } := by rfl

@[simp, grind =] theorem coe_jimboRUnit (n : ℕ) (a : Kˣ) :
    (jimboRUnit (K := K) n a : Matrix (Fin n) (Fin n) K ⊗[K] Matrix (Fin n) (Fin n) K) =
      jimboRElem n a := by rfl

@[simp, grind =] theorem coe_inv_jimboRUnit (n : ℕ) (a : Kˣ) :
    (((jimboRUnit (K := K) n a)⁻¹ :
        (Matrix (Fin n) (Fin n) K ⊗[K] Matrix (Fin n) (Fin n) K)ˣ) :
        Matrix (Fin n) (Fin n) K ⊗[K] Matrix (Fin n) (Fin n) K) =
      jimboRElem n a⁻¹ := by rfl

/-- Inverting the parameter `a` inverts `Matrix.jimboRUnit`. -/
theorem jimboRUnit_inv (n : ℕ) (a : Kˣ) :
    jimboRUnit (K := K) n a⁻¹ = (jimboRUnit n a)⁻¹ := by
  ext1; simp only [coe_jimboRUnit, coe_inv_jimboRUnit]

end JimboRElement

section OrientedAxioms

variable {K : Type*} [CommRing K]

/-- Diagonal invariance `(f_a ⊗ f_a)(p_{a,n}) = p_{a,n}`. -/
theorem map_jimboAut_jimboRElem (n : ℕ) (a : Kˣ) :
    Algebra.TensorProduct.map (jimboAut n a).toAlgHom (jimboAut n a).toAlgHom
        (jimboRElem (K := K) n a) =
      jimboRElem n a := by
  rw [jimboRElem_def]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hdiag (k : Fin n) : jimboAut n a (Matrix.single k k (1 : K)) = Matrix.single k k 1 := by
    rw [jimboAut_single]; simp
  split_ifs with hlt heq
  · have hswap : ((a ^ ((j : ℤ) - (i : ℤ)) : Kˣ) : K) *
        ((a ^ ((i : ℤ) - (j : ℤ)) : Kˣ) : K) = 1 := by
      rw [← Units.val_mul, ← zpow_add]
      have hz : ((j : ℤ) - (i : ℤ)) + ((i : ℤ) - (j : ℤ)) = 0 := by ring
      rw [hz, zpow_zero, Units.val_one]
    simp only [map_add, map_smul, Algebra.TensorProduct.map_tmul, AlgEquiv.toAlgHom_apply,
      jimboAut_single, mul_one, hdiag, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
      smul_smul, hswap]
  · simp only [map_smul, Algebra.TensorProduct.map_tmul, AlgEquiv.toAlgHom_apply, hdiag]
  · simp only [Algebra.TensorProduct.map_tmul, AlgEquiv.toAlgHom_apply, hdiag]

private noncomputable def opMatrixEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) K ⊗[K] (Matrix (Fin n) (Fin n) K)ᵐᵒᵖ ≃ₐ[K]
      Matrix (Fin n × Fin n) (Fin n × Fin n) K :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : Matrix (Fin n) (Fin n) K ≃ₐ[K] _)
      (Matrix.transposeAlgEquiv (R := K) (m := Fin n) (α := K)).symm).trans
    (Matrix.kroneckerAlgEquiv (Fin n) (Fin n) K)

private lemma opMatrixEquiv_opRight_single (n : ℕ) (i j k l : Fin n) :
    opMatrixEquiv n (Algebra.TensorProduct.opRightLinearEquiv K (Matrix (Fin n) (Fin n) K)
        (Matrix (Fin n) (Fin n) K)
        (Matrix.single i j (1 : K) ⊗ₜ[K] Matrix.single k l (1 : K))) =
      Matrix.single (i, l) (j, k) 1 := by
  simp only [opMatrixEquiv, AlgEquiv.trans_apply, Algebra.TensorProduct.opRightLinearEquiv_tmul]
  change Matrix.kroneckerAlgEquiv (Fin n) (Fin n) K
      (Matrix.single i j (1 : K) ⊗ₜ[K]
        (Matrix.transposeAlgEquiv (R := K) (m := Fin n) (α := K)).symm
          (MulOpposite.op (Matrix.single k l (1 : K)))) =
    Matrix.single (i, l) (j, k) 1
  have htr : (Matrix.transposeAlgEquiv (R := K) (m := Fin n) (α := K)).symm
      (MulOpposite.op (Matrix.single k l (1 : K))) = Matrix.single l k 1 := by
    apply (Matrix.transposeAlgEquiv (R := K) (m := Fin n) (α := K)).injective
    simp [Matrix.transpose_single]
  rw [htr, kroneckerAlgEquiv_single_tmul_single]

private def jimboOpR0 (n : ℕ) (a : Kˣ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦
    if i = j then (a : K)
    else if i < j then
      ((a : K) - ((a⁻¹ : Kˣ) : K)) * ((a ^ ((j : ℤ) - (i : ℤ)) : Kˣ) : K)
    else 0

private def jimboOpBlockMat {n : ℕ} (M₀ : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) K :=
  Matrix.of fun r c ↦
    if r.1 = r.2 then
      if c.1 = c.2 then M₀ r.1 c.1 else 0
    else if c = r then 1 else 0

private lemma opMatrixEquiv_opRight_sum_collapse (n : ℕ) (i₁ i₂ j₁ j₂ : Fin n)
    (M₀ : Matrix (Fin n) (Fin n) K) (g : Fin n → Fin n → K)
    (hg : ∀ x y, g x y =
      if i₁ = i₂ then if j₁ = j₂ then if x = i₁ ∧ y = j₁ then M₀ x y else 0 else 0
      else if x = i₁ ∧ y = i₂ ∧ j₁ = i₁ ∧ j₂ = i₂ then 1 else 0) :
    ∑ x : Fin n, ∑ y : Fin n, g x y = jimboOpBlockMat M₀ (i₁, i₂) (j₁, j₂) := by
  simp_rw [hg]; simp only [jimboOpBlockMat, Matrix.of_apply]
  by_cases hi : i₁ = i₂
  · subst hi; by_cases hj : j₁ = j₂
    · subst hj; simp only [↓reduceIte]
      rw [Finset.sum_eq_single i₁, Finset.sum_eq_single j₁] <;>
        [simp; (intro _ _ hy; simp [hy]); (exact fun h ↦ absurd (Finset.mem_univ j₁) h);
          (exact fun _ _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx]);
          (exact fun h ↦ absurd (Finset.mem_univ i₁) h)]
    · simp [hj]
  · simp only [hi, ↓reduceIte]
    by_cases hj : (j₁, j₂) = (i₁, i₂)
    · rcases Prod.mk.injEq j₁ j₂ i₁ i₂ |>.mp hj with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single j₁, Finset.sum_eq_single j₂] <;>
        [simp; (intro _ _ hy; simp [hy]); (exact fun h ↦ absurd (Finset.mem_univ j₂) h);
          (exact fun _ _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx]);
          (exact fun h ↦ absurd (Finset.mem_univ j₁) h)]
    · have hj' : ¬ (j₁ = i₁ ∧ j₂ = i₂) := fun ⟨h1, h2⟩ ↦ hj (Prod.ext h1 h2)
      simp [hj, hj']

private lemma opRight_summand_eval {n : ℕ} (M₀ : Matrix (Fin n) (Fin n) K)
    (i₁ i₂ j₁ j₂ x y : Fin n) (w d : K)
    (hw : x < y → w = M₀ x y) (hd : x = y → d = M₀ x x) (hz : y < x → M₀ x y = 0) :
    ((if x < y then w • Matrix.single (x, x) (y, y) (1 : K) + Matrix.single (x, y) (x, y) 1
      else if x = y then d • Matrix.single (x, x) (x, x) 1
      else Matrix.single (x, y) (x, y) 1) (i₁, i₂) (j₁, j₂)) =
      if i₁ = i₂ then if j₁ = j₂ then if x = i₁ ∧ y = j₁ then M₀ x y else 0 else 0
      else if x = i₁ ∧ y = i₂ ∧ j₁ = i₁ ∧ j₂ = i₂ then 1 else 0 := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hxy := hw hlt
    simp only [hlt, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.single_apply, Prod.mk.injEq]
    split_ifs <;> first | (simp_all; done) | (simp_all; grind)
  · have hxx := hd rfl
    simp only [lt_irrefl, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
      Prod.mk.injEq]
    split_ifs <;> first | (simp_all; done) | (simp_all; grind)
  · have hzx := hz hgt
    simp only [not_lt_of_gt hgt, hgt.ne.symm, ↓reduceIte, Matrix.single_apply, Prod.mk.injEq]
    split_ifs <;> first | (simp_all; done) | (simp_all; grind)

private lemma opMatrixEquiv_opRight_map_jimboRElem (n : ℕ) (b : Kˣ)
    (φ ψ : Matrix (Fin n) (Fin n) K →ₐ[K] Matrix (Fin n) (Fin n) K)
    (hdiag : ∀ k : Fin n, φ (Matrix.single k k 1) = Matrix.single k k 1 ∧
      ψ (Matrix.single k k 1) = Matrix.single k k 1)
    (hcross : ∀ x y : Fin n, x < y →
      φ (Matrix.single x y 1) ⊗ₜ[K] ψ (Matrix.single y x 1) =
        ((b ^ ((y : ℤ) - (x : ℤ)) : Kˣ) : K) •
          (Matrix.single x y (1 : K) ⊗ₜ[K] Matrix.single y x (1 : K))) :
    opMatrixEquiv n (Algebra.TensorProduct.opRightLinearEquiv K (Matrix (Fin n) (Fin n) K)
        (Matrix (Fin n) (Fin n) K) (Algebra.TensorProduct.map φ ψ (jimboRElem n b))) =
      jimboOpBlockMat (jimboOpR0 n b) := by
  rw [jimboRElem_def]; simp only [map_sum]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp only [Matrix.sum_apply]
  refine opMatrixEquiv_opRight_sum_collapse n i₁ i₂ j₁ j₂ (jimboOpR0 n b) _ fun x y ↦ ?_
  have hterm :
      opMatrixEquiv n (Algebra.TensorProduct.opRightLinearEquiv K _ _
        (Algebra.TensorProduct.map φ ψ
          (if x < y then ((b : K) - ((b⁻¹ : Kˣ) : K)) •
              (Matrix.single x y (1 : K) ⊗ₜ[K] Matrix.single y x (1 : K)) +
              (Matrix.single x x (1 : K) ⊗ₜ[K] Matrix.single y y (1 : K))
            else if x = y then (b : K) • (Matrix.single x x (1 : K) ⊗ₜ[K] Matrix.single x x 1)
            else Matrix.single x x (1 : K) ⊗ₜ[K] Matrix.single y y (1 : K)))) =
      if x < y then
        (((b : K) - ((b⁻¹ : Kˣ) : K)) * ((b ^ ((y : ℤ) - (x : ℤ)) : Kˣ) : K)) •
          Matrix.single (x, x) (y, y) (1 : K) + Matrix.single (x, y) (x, y) 1
      else if x = y then (b : K) • Matrix.single (x, x) (x, x) 1
      else Matrix.single (x, y) (x, y) 1 := by
    split_ifs with hlt
    · simp only [map_add, map_smul, Algebra.TensorProduct.map_tmul, hcross x y hlt,
        (hdiag x).1, (hdiag y).2, smul_smul, opMatrixEquiv_opRight_single]
    · simp only [map_smul, Algebra.TensorProduct.map_tmul, (hdiag x).1, (hdiag x).2,
        opMatrixEquiv_opRight_single]
    · simp only [Algebra.TensorProduct.map_tmul, (hdiag x).1, (hdiag y).2,
        opMatrixEquiv_opRight_single]
  rw [hterm]
  refine opRight_summand_eval (jimboOpR0 n b) i₁ i₂ j₁ j₂ x y _ _
    (fun hlt ↦ by simp [jimboOpR0, hlt.ne, hlt]) (fun _ ↦ by simp [jimboOpR0])
    (fun hgt ↦ by simp [jimboOpR0, hgt.ne.symm, not_lt_of_gt hgt])

private lemma opMatrixEquiv_opRight_left (n : ℕ) (a : Kˣ) :
    opMatrixEquiv n (Algebra.TensorProduct.opRightLinearEquiv K (Matrix (Fin n) (Fin n) K)
        (Matrix (Fin n) (Fin n) K) (Algebra.TensorProduct.map (jimboAut n a).toAlgHom
          (AlgHom.id K (Matrix (Fin n) (Fin n) K)) (jimboRElem n a⁻¹))) =
      jimboOpBlockMat (jimboOpR0 n a⁻¹) := by
  refine opMatrixEquiv_opRight_map_jimboRElem n a⁻¹ _ _ (fun k ↦ ⟨?_, rfl⟩) fun x y _ ↦ ?_
  · rw [AlgEquiv.toAlgHom_apply, jimboAut_single]; simp
  · simp only [AlgEquiv.toAlgHom_apply, AlgHom.id_apply, jimboAut_single, mul_one,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, inv_zpow, ← zpow_neg, neg_sub]

private lemma opMatrixEquiv_opRight_right (n : ℕ) (a : Kˣ) :
    opMatrixEquiv n (Algebra.TensorProduct.opRightLinearEquiv K (Matrix (Fin n) (Fin n) K)
        (Matrix (Fin n) (Fin n) K) (Algebra.TensorProduct.map
          (AlgHom.id K (Matrix (Fin n) (Fin n) K)) (jimboAut n a).toAlgHom (jimboRElem n a))) =
      jimboOpBlockMat (jimboOpR0 n a) := by
  refine opMatrixEquiv_opRight_map_jimboRElem n a _ _ (fun k ↦ ⟨rfl, ?_⟩) fun x y _ ↦ ?_
  · rw [AlgEquiv.toAlgHom_apply, jimboAut_single]; simp
  · simp only [AlgEquiv.toAlgHom_apply, AlgHom.id_apply, jimboAut_single, mul_one,
      TensorProduct.tmul_smul]

private lemma jimboOp_telescoping {n : ℕ} (i l : Fin n) (hil : i < l) (G φ : ℕ → K)
    (hzero : ∀ k : ℕ, k < (i : ℕ) ∨ (l : ℕ) < k → G k = 0)
    (hdiff : ∀ t : ℕ, t < (l : ℕ) - ((i : ℕ) + 1) → G ((i : ℕ) + 1 + t) = φ (t + 1) - φ t)
    (hend : G (i : ℕ) + (φ ((l : ℕ) - ((i : ℕ) + 1)) - φ 0) + G (l : ℕ) = 0) :
    ∑ k : Fin n, G k = 0 := by
  have hil' : (i : ℕ) < (l : ℕ) := hil
  have hIcc : Finset.Icc (i : ℕ) (l : ℕ) ⊆ Finset.range n := fun k hk ↦
    Finset.mem_range.mpr (lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 l.isLt)
  rw [Fin.sum_univ_eq_sum_range, show ∑ k ∈ Finset.range n, G k =
      ∑ k ∈ Finset.Icc (i : ℕ) (l : ℕ), G k from (Finset.sum_subset hIcc fun k _ hk ↦
        hzero k (by rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk; exact hk)).symm,
    ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hil'.le,
    Finset.sum_eq_sum_Ico_succ_bot hil', Finset.sum_Ico_eq_sum_range,
    Finset.sum_congr rfl fun t ht ↦ hdiff t (Finset.mem_range.mp ht), Finset.sum_range_sub φ]
  exact hend

private lemma jimboOp_upper_mul_eq_one {n : ℕ} (A B : Matrix (Fin n) (Fin n) K)
    (hA : ∀ i j, j < i → A i j = 0) (hB : ∀ i j, j < i → B i j = 0)
    (hdiag : ∀ i, A i i * B i i = 1)
    (hstrict : ∀ i l : Fin n, i < l → ∑ k : Fin n, A i k * B k l = 0) : A * B = 1 := by
  ext i l; rw [Matrix.mul_apply, Matrix.one_apply]
  rcases lt_trichotomy l i with hlt | rfl | hil
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne.symm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases lt_or_ge k i with hki | hik
    · rw [hA i k hki, zero_mul]
    · rw [hB k l (lt_of_lt_of_le hlt hik), mul_zero]
  · simp only [↓reduceIte]; rw [Finset.sum_eq_single l]
    · exact hdiag l
    · intro k _ hkl; rcases lt_or_gt_of_ne hkl with hkl' | hlk'
      · rw [hA l k hkl', zero_mul]
      · rw [hB k l hlk', mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ l) h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hil.ne]; exact hstrict i l hil

private lemma jimboOpR0_mul_inv (n : ℕ) (a : Kˣ) :
    jimboOpR0 (K := K) n a * jimboOpR0 n a⁻¹ = 1 := by
  refine jimboOp_upper_mul_eq_one (jimboOpR0 n a) (jimboOpR0 n a⁻¹)
    (fun i j hji ↦ by simp [jimboOpR0, hji.ne.symm, not_lt_of_gt hji])
    (fun i j hji ↦ by simp [jimboOpR0, hji.ne.symm, not_lt_of_gt hji])
    (fun i ↦ by simp [jimboOpR0, ← Units.val_mul]) fun i l hil ↦ ?_
  let G : ℕ → K := fun k ↦
    if hk : k < n then jimboOpR0 n a i ⟨k, hk⟩ * jimboOpR0 n a⁻¹ ⟨k, hk⟩ l else 0
  let φ : ℕ → K := fun t ↦
    (((a⁻¹ : Kˣ) : K) - (a : K)) * ((a ^ ((i : ℤ) - (l : ℤ) + 1 + 2 * (t : ℤ)) : Kˣ) : K)
  rw [show ∑ k : Fin n, jimboOpR0 n a i k * jimboOpR0 n a⁻¹ k l = ∑ k : Fin n, G k from
    Finset.sum_congr rfl fun k _ ↦ by simp [G, k.isLt]]
  refine jimboOp_telescoping i l hil G φ ?_ ?_ ?_
  · intro k hk; by_cases hkn : k < n
    · simp only [G, hkn, ↓reduceDIte, jimboOpR0, Matrix.of_apply]
      rcases hk with hki | hlk
      · simp [show i ≠ ⟨k, hkn⟩ from fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_gt hki),
          show ¬ (i < ⟨k, hkn⟩) from fun h ↦ absurd (Fin.lt_def.mp h) (Nat.not_lt_of_ge hki.le)]
      · simp [show ⟨k, hkn⟩ ≠ l from fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_gt hlk),
          show ¬ (⟨k, hkn⟩ < l) from fun h ↦ absurd (Fin.lt_def.mp h) (Nat.not_lt_of_ge hlk.le)]
    · simp [G, hkn]
  · intro t ht
    have hk_lt : (i : ℕ) + 1 + t < n := by omega
    have hik : i < ⟨(i : ℕ) + 1 + t, hk_lt⟩ := by simp [Fin.lt_def]; omega
    have hkl : ⟨(i : ℕ) + 1 + t, hk_lt⟩ < l := by simp [Fin.lt_def]; omega
    simp only [G, hk_lt, ↓reduceDIte, jimboOpR0, Matrix.of_apply, hik.ne, hkl.ne, hik, hkl,
      ↓reduceIte, inv_inv]
    have hexp1 : ((a ^ ((((i : ℕ) + 1 + t : ℕ) : ℤ) - (i : ℤ)) : Kˣ) : K) *
        (((a⁻¹ ^ ((l : ℤ) - (((i : ℕ) + 1 + t : ℕ) : ℤ))) : Kˣ) : K) =
        ((a ^ ((i : ℤ) - (l : ℤ) + 2 + 2 * (t : ℤ)) : Kˣ) : K) := by
      rw [inv_zpow, ← zpow_neg, ← Units.val_mul, ← zpow_add]; congr 2; omega
    have hexp2 : (a : K) * ((a ^ ((i : ℤ) - (l : ℤ) + 2 + 2 * (t : ℤ)) : Kˣ) : K) =
        ((a ^ ((i : ℤ) - (l : ℤ) + 1 + 2 * ((t + 1 : ℕ) : ℤ)) : Kˣ) : K) := by
      rw [← Units.val_mul, ← zpow_one_add]; congr 2; omega
    have hexp3 : ((a⁻¹ : Kˣ) : K) * ((a ^ ((i : ℤ) - (l : ℤ) + 2 + 2 * (t : ℤ)) : Kˣ) : K) =
        ((a ^ ((i : ℤ) - (l : ℤ) + 1 + 2 * (t : ℤ)) : Kˣ) : K) := by
      rw [← Units.val_mul, ← zpow_neg_one, ← zpow_add]; congr 2; omega
    dsimp only [φ]
    have hmul :
        (((a : K) - ((a⁻¹ : Kˣ) : K)) *
          ((a ^ ((((i : ℕ) + 1 + t : ℕ) : ℤ) - (i : ℤ)) : Kˣ) : K)) *
          ((((a⁻¹ : Kˣ) : K) - (a : K)) *
          (((a⁻¹ ^ ((l : ℤ) - (((i : ℕ) + 1 + t : ℕ) : ℤ))) : Kˣ) : K)) =
        ((a : K) - ((a⁻¹ : Kˣ) : K)) *
          (((a⁻¹ : Kˣ) : K) * ((a ^ ((i : ℤ) - (l : ℤ) + 2 + 2 * (t : ℤ)) : Kˣ) : K) -
            (a : K) * ((a ^ ((i : ℤ) - (l : ℤ) + 2 + 2 * (t : ℤ)) : Kˣ) : K)) := by
      rw [mul_mul_mul_comm, hexp1]; ring
    rw [hmul, hexp2, hexp3]; ring
  · simp only [G, i.isLt, l.isLt, ↓reduceDIte, jimboOpR0, Matrix.of_apply, Fin.eta, hil.ne, hil,
      ↓reduceIte, inv_inv]
    have h0 : (a : K) * (((a⁻¹ ^ ((l : ℤ) - (i : ℤ)) : Kˣ) : K)) =
        ((a ^ ((i : ℤ) - (l : ℤ) + 1 + 2 * ((0 : ℕ) : ℤ)) : Kˣ) : K) := by
      rw [inv_zpow, ← zpow_neg, ← Units.val_mul, ← zpow_one_add]; congr 2; omega
    have hm : ((a⁻¹ : Kˣ) : K) * ((a ^ ((l : ℤ) - (i : ℤ)) : Kˣ) : K) =
        ((a ^ ((i : ℤ) - (l : ℤ) + 1 + 2 * (((l : ℕ) - ((i : ℕ) + 1) : ℕ) : ℤ)) : Kˣ) : K) := by
      rw [← Units.val_mul, ← zpow_neg_one, ← zpow_add]; congr 2
      have : (i : ℕ) + 1 ≤ (l : ℕ) := hil; omega
    dsimp only [φ]
    rw [← mul_assoc (a : K), mul_comm (a : K) (((a⁻¹ : Kˣ) : K) - (a : K)),
      mul_assoc (((a⁻¹ : Kˣ) : K) - (a : K)), h0,
      mul_assoc (((a : K) - ((a⁻¹ : Kˣ) : K))), mul_comm _ ((a⁻¹ : Kˣ) : K), hm]; ring

private lemma jimboOpBlockMat_mul_eq_one {n : ℕ} {A B : Matrix (Fin n) (Fin n) K}
    (hAB : A * B = 1) : jimboOpBlockMat A * jimboOpBlockMat B = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : i₁ = i₂
  · subst hi; simp only [jimboOpBlockMat, Matrix.of_apply, ↓reduceIte]
    have hdiag : ∑ k : Fin n × Fin n, (if k.1 = k.2 then A i₁ k.1 else 0) *
          (if k.1 = k.2 then if j₁ = j₂ then B k.1 j₁ else 0
            else if (j₁, j₂) = k then 1 else 0) =
        ∑ k : Fin n, A i₁ k * (if j₁ = j₂ then B k j₁ else 0) := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.sum_eq_single k₁] <;> [simp; (intro _ _ hk2; simp [hk2.symm]);
        (exact fun h ↦ absurd (Finset.mem_univ k₁) h)]
    rw [hdiag]; by_cases hj : j₁ = j₂
    · subst hj; simpa [Matrix.mul_apply, Matrix.one_apply, Prod.mk.injEq] using
        congrArg (fun M : Matrix (Fin n) (Fin n) K ↦ M i₁ j₁) hAB
    · simp only [Prod.mk.injEq, hj, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      exact (ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) hj).symm
  · rw [Finset.sum_eq_single (i₁, i₂)] <;>
      [simp [jimboOpBlockMat, hi, eq_comm]; (intro _ _ hk; simp [jimboOpBlockMat, hi, hk]);
        (exact fun h ↦ absurd (Finset.mem_univ (i₁, i₂)) h)]

/-- First opposite-right inverse axiom `E((f_a ⊗ id)(p_{a⁻¹,n})) * E((id ⊗ f_a)(p_{a,n})) = 1`. -/
theorem jimbo_mul_opRight_eq_one (n : ℕ) (a : Kˣ) :
    Algebra.TensorProduct.opRightLinearEquiv K (Matrix (Fin n) (Fin n) K)
        (Matrix (Fin n) (Fin n) K)
        (Algebra.TensorProduct.map (jimboAut n a).toAlgHom
          (AlgHom.id K (Matrix (Fin n) (Fin n) K)) (jimboRElem n a⁻¹)) *
      Algebra.TensorProduct.opRightLinearEquiv K (Matrix (Fin n) (Fin n) K)
        (Matrix (Fin n) (Fin n) K)
        (Algebra.TensorProduct.map (AlgHom.id K (Matrix (Fin n) (Fin n) K))
          (jimboAut n a).toAlgHom (jimboRElem n a)) = 1 := by
  apply (opMatrixEquiv (K := K) n).injective
  rw [map_mul, map_one, opMatrixEquiv_opRight_left, opMatrixEquiv_opRight_right]
  exact jimboOpBlockMat_mul_eq_one (by simpa only [inv_inv] using jimboOpR0_mul_inv n a⁻¹)

/-- Second opposite-right axiom `E((id ⊗ f_a)(p_{a,n})) * E((f_a ⊗ id)(p_{a⁻¹,n})) = 1`. -/
theorem jimbo_opRight_mul_eq_one (n : ℕ) (a : Kˣ) :
    Algebra.TensorProduct.opRightLinearEquiv K (Matrix (Fin n) (Fin n) K)
        (Matrix (Fin n) (Fin n) K)
        (Algebra.TensorProduct.map (AlgHom.id K (Matrix (Fin n) (Fin n) K))
          (jimboAut n a).toAlgHom (jimboRElem n a)) *
      Algebra.TensorProduct.opRightLinearEquiv K (Matrix (Fin n) (Fin n) K)
        (Matrix (Fin n) (Fin n) K)
        (Algebra.TensorProduct.map (jimboAut n a).toAlgHom
          (AlgHom.id K (Matrix (Fin n) (Fin n) K)) (jimboRElem n a⁻¹)) = 1 := by
  apply (opMatrixEquiv (K := K) n).injective
  rw [map_mul, map_one, opMatrixEquiv_opRight_right, opMatrixEquiv_opRight_left]
  exact jimboOpBlockMat_mul_eq_one (jimboOpR0_mul_inv n a)

private noncomputable def tripleEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) K ⊗[K] (Matrix (Fin n) (Fin n) K ⊗[K] Matrix (Fin n) (Fin n) K) ≃ₐ[K]
      Matrix ((Fin n × Fin n) × Fin n) ((Fin n × Fin n) × Fin n) K :=
  ((Algebra.TensorProduct.assoc K K K (Matrix (Fin n) (Fin n) K)
      (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)).symm.trans
    (Algebra.TensorProduct.congr (Matrix.kroneckerAlgEquiv (Fin n) (Fin n) K)
      AlgEquiv.refl)).trans (Matrix.kroneckerAlgEquiv (Fin n × Fin n) (Fin n) K)

private lemma tripleEquiv_include12 (n : ℕ)
    (z : Matrix (Fin n) (Fin n) K ⊗[K] Matrix (Fin n) (Fin n) K) (r₁ r₂ r₃ c₁ c₂ c₃ : Fin n) :
    tripleEquiv n (include12 (Matrix (Fin n) (Fin n) K) z)
        ((r₁, r₂), r₃) ((c₁, c₂), c₃) =
      if r₃ = c₃ then Matrix.kroneckerAlgEquiv (Fin n) (Fin n) K z (r₁, r₂) (c₁, c₂) else 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul A B =>
    simp only [tripleEquiv, AlgEquiv.trans_apply, include12_tmul]
    change (((A ⊗ₖ B) ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)) ((r₁, r₂), r₃) ((c₁, c₂), c₃)) = _
    simp [Matrix.one_apply]
  | add x y hx hy => simp only [map_add, Matrix.add_apply, hx, hy]; split_ifs <;> simp

private lemma tripleEquiv_include23 (n : ℕ)
    (z : Matrix (Fin n) (Fin n) K ⊗[K] Matrix (Fin n) (Fin n) K) (r₁ r₂ r₃ c₁ c₂ c₃ : Fin n) :
    tripleEquiv n (include23 (Matrix (Fin n) (Fin n) K) z)
        ((r₁, r₂), r₃) ((c₁, c₂), c₃) =
      if r₁ = c₁ then Matrix.kroneckerAlgEquiv (Fin n) (Fin n) K z (r₂, r₃) (c₂, c₃) else 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul A B =>
    simp only [tripleEquiv, AlgEquiv.trans_apply, include23_tmul]
    change ((((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ A) ⊗ₖ B) ((r₁, r₂), r₃) ((c₁, c₂), c₃)) = _
    simp [Matrix.one_apply]
  | add x y hx hy => simp only [map_add, Matrix.add_apply, hx, hy]; split_ifs <;> simp

private lemma tripleEquiv_include13 (n : ℕ)
    (z : Matrix (Fin n) (Fin n) K ⊗[K] Matrix (Fin n) (Fin n) K) (r₁ r₂ r₃ c₁ c₂ c₃ : Fin n) :
    tripleEquiv n (include13 (Matrix (Fin n) (Fin n) K) z)
        ((r₁, r₂), r₃) ((c₁, c₂), c₃) =
      if r₂ = c₂ then Matrix.kroneckerAlgEquiv (Fin n) (Fin n) K z (r₁, r₃) (c₁, c₃) else 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul A B =>
    simp only [tripleEquiv, AlgEquiv.trans_apply, include13_tmul]
    change (((A ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)) ⊗ₖ B) ((r₁, r₂), r₃) ((c₁, c₂), c₃)) =
      if r₂ = c₂ then (A ⊗ₖ B) (r₁, r₃) (c₁, c₃) else 0
    simp only [Matrix.kronecker_apply, Matrix.one_apply]; split_ifs <;> ring
  | add x y hx hy => simp only [map_add, Matrix.add_apply, hx, hy]; split_ifs <;> simp

private def ybeDiag (x : K) {n : ℕ} (u v : Fin n) : K := if u = v then x else 1

private def ybeR12 (n : ℕ) (x c : K) :
    Matrix ((Fin n × Fin n) × Fin n) ((Fin n × Fin n) × Fin n) K :=
  Matrix.of fun r k ↦ (if k = r then ybeDiag x r.1.1 r.1.2 else 0) +
    (if r.1.1 < r.1.2 then if k = ((r.1.2, r.1.1), r.2) then c else 0 else 0)

private def ybeR13 (n : ℕ) (x c : K) :
    Matrix ((Fin n × Fin n) × Fin n) ((Fin n × Fin n) × Fin n) K :=
  Matrix.of fun r k ↦ (if k = r then ybeDiag x r.1.1 r.2 else 0) +
    (if r.1.1 < r.2 then if k = ((r.2, r.1.2), r.1.1) then c else 0 else 0)

private def ybeR23 (n : ℕ) (x c : K) :
    Matrix ((Fin n × Fin n) × Fin n) ((Fin n × Fin n) × Fin n) K :=
  Matrix.of fun r k ↦ (if k = r then ybeDiag x r.1.2 r.2 else 0) +
    (if r.1.2 < r.2 then if k = ((r.1.1, r.2), r.1.2) then c else 0 else 0)

private lemma ybeR12_eq (n : ℕ) (a : Kˣ) :
    tripleEquiv n (include12 (Matrix (Fin n) (Fin n) K) (jimboRElem n a)) =
      ybeR12 n (a : K) ((a : K) - ((a⁻¹ : Kˣ) : K)) := by
  ext ⟨⟨r₁, r₂⟩, r₃⟩ ⟨⟨c₁, c₂⟩, c₃⟩
  rw [tripleEquiv_include12, kroneckerAlgEquiv_jimboRElem]
  simp only [jimboMatrix, ybeR12, Matrix.of_apply, ybeDiag, Prod.mk.injEq]
  by_cases h3 : r₃ = c₃
  · subst h3; by_cases h12 : r₁ < r₂ <;> simp [h12, eq_comm]
  · simp [h3, Ne.symm h3]

private lemma ybeR23_eq (n : ℕ) (a : Kˣ) :
    tripleEquiv n (include23 (Matrix (Fin n) (Fin n) K) (jimboRElem n a)) =
      ybeR23 n (a : K) ((a : K) - ((a⁻¹ : Kˣ) : K)) := by
  ext ⟨⟨r₁, r₂⟩, r₃⟩ ⟨⟨c₁, c₂⟩, c₃⟩
  rw [tripleEquiv_include23, kroneckerAlgEquiv_jimboRElem]
  simp only [jimboMatrix, ybeR23, Matrix.of_apply, ybeDiag, Prod.mk.injEq]
  by_cases h1 : r₁ = c₁
  · subst h1; by_cases h23 : r₂ < r₃ <;> simp [h23, eq_comm]
  · simp [h1, Ne.symm h1]

private lemma ybeR13_eq (n : ℕ) (a : Kˣ) :
    tripleEquiv n (include13 (Matrix (Fin n) (Fin n) K) (jimboRElem n a)) =
      ybeR13 n (a : K) ((a : K) - ((a⁻¹ : Kˣ) : K)) := by
  ext ⟨⟨r₁, r₂⟩, r₃⟩ ⟨⟨c₁, c₂⟩, c₃⟩
  rw [tripleEquiv_include13, kroneckerAlgEquiv_jimboRElem]
  simp only [jimboMatrix, ybeR13, Matrix.of_apply, ybeDiag, Prod.mk.injEq]
  by_cases h2 : r₂ = c₂
  · subst h2; by_cases h13 : r₁ < r₃ <;> simp [h13, eq_comm]
  · simp [h2, Ne.symm h2]

private lemma ybeR12_mul (n : ℕ) (x c : K)
    (M : Matrix ((Fin n × Fin n) × Fin n) ((Fin n × Fin n) × Fin n) K)
    (r₁ r₂ r₃ : Fin n) (q : (Fin n × Fin n) × Fin n) :
    (ybeR12 n x c * M) ((r₁, r₂), r₃) q = ybeDiag x r₁ r₂ * M ((r₁, r₂), r₃) q +
      (if r₁ < r₂ then c * M ((r₂, r₁), r₃) q else 0) := by
  rw [Matrix.mul_apply]; exact sum_two_delta _ ((r₂, r₁), r₃) (r₁ < r₂) _ c fun k ↦ M k q

private lemma ybeR13_mul (n : ℕ) (x c : K)
    (M : Matrix ((Fin n × Fin n) × Fin n) ((Fin n × Fin n) × Fin n) K)
    (r₁ r₂ r₃ : Fin n) (q : (Fin n × Fin n) × Fin n) :
    (ybeR13 n x c * M) ((r₁, r₂), r₃) q = ybeDiag x r₁ r₃ * M ((r₁, r₂), r₃) q +
      (if r₁ < r₃ then c * M ((r₃, r₂), r₁) q else 0) := by
  rw [Matrix.mul_apply]; exact sum_two_delta _ ((r₃, r₂), r₁) (r₁ < r₃) _ c fun k ↦ M k q

private lemma ybeR23_mul (n : ℕ) (x c : K)
    (M : Matrix ((Fin n × Fin n) × Fin n) ((Fin n × Fin n) × Fin n) K)
    (r₁ r₂ r₃ : Fin n) (q : (Fin n × Fin n) × Fin n) :
    (ybeR23 n x c * M) ((r₁, r₂), r₃) q = ybeDiag x r₂ r₃ * M ((r₁, r₂), r₃) q +
      (if r₂ < r₃ then c * M ((r₁, r₃), r₂) q else 0) := by
  rw [Matrix.mul_apply]; exact sum_two_delta _ ((r₁, r₃), r₂) (r₂ < r₃) _ c fun k ↦ M k q

private lemma ybeR_triple_eq (n : ℕ) (x c : K) (hyb : c + c * x * c = x * c * x) :
    ybeR12 n x c * ybeR13 n x c * ybeR23 n x c =
      ybeR23 n x c * ybeR13 n x c * ybeR12 n x c := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  ext ⟨⟨i, j⟩, k⟩ q
  rw [ybeR12_mul, ybeR13_mul, ybeR13_mul, ybeR23_mul, ybeR13_mul, ybeR13_mul]
  simp only [ybeR23, ybeR12, Matrix.of_apply, ybeDiag]
  have hyb_r : c * (x * c) = x * (c * x) - c := by
    rw [← mul_assoc, ← mul_assoc]; exact eq_sub_of_add_eq' hyb
  have hord : ∀ {u v : Fin n}, u < v → (v < u) = False ∧ (u = v) = False ∧ (v = u) = False :=
    fun h ↦ ⟨eq_false (lt_asymm h), eq_false h.ne, eq_false h.ne.symm⟩
  by_cases hq : q = ((i, j), k) ∨ q = ((i, k), j) ∨ q = ((j, i), k) ∨
      q = ((k, i), j) ∨ q = ((j, k), i) ∨ q = ((k, j), i)
  · rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rcases lt_trichotomy i j with hij | heij | hji <;>
        [obtain ⟨_, _, _⟩ := hord hij; skip; obtain ⟨_, _, _⟩ := hord hji]
    all_goals
      rcases lt_trichotomy i k with hik | heik | hki <;>
        [obtain ⟨_, _, _⟩ := hord hik; skip; obtain ⟨_, _, _⟩ := hord hki]
    all_goals
      rcases lt_trichotomy j k with hjk | hejk | hkj <;>
        [obtain ⟨_, _, _⟩ := hord hjk; skip; obtain ⟨_, _, _⟩ := hord hkj]
    all_goals try (exfalso; simp only [Fin.lt_def, Fin.ext_iff] at *; omega)
    all_goals
      simp only [*, Prod.mk.injEq, and_self, and_true, and_false, ↓reduceIte, lt_irrefl,
        mul_zero, add_zero, zero_add, mul_one, one_mul]
    all_goals ring
  · simp only [not_or] at hq
    simp [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2]

/-- Quantum Yang--Baxter equation `p₁₂ p₁₃ p₂₃ = p₂₃ p₁₃ p₁₂` in
`M_n(K) ⊗[K] (M_n(K) ⊗[K] M_n(K))`. -/
theorem jimbo_yang_baxter_elem (n : ℕ) (a : Kˣ) :
    include12 (Matrix (Fin n) (Fin n) K) (jimboRElem n a) *
        include13 (Matrix (Fin n) (Fin n) K) (jimboRElem n a) *
        include23 (Matrix (Fin n) (Fin n) K) (jimboRElem n a) =
      include23 (Matrix (Fin n) (Fin n) K) (jimboRElem n a) *
        include13 (Matrix (Fin n) (Fin n) K) (jimboRElem n a) *
        include12 (Matrix (Fin n) (Fin n) K) (jimboRElem n a) := by
  apply (tripleEquiv (K := K) n).injective
  simp only [map_mul, ybeR12_eq, ybeR13_eq, ybeR23_eq]
  refine ybeR_triple_eq n (a : K) ((a : K) - ((a⁻¹ : Kˣ) : K)) ?_
  have h1 : ((a⁻¹ : Kˣ) : K) * (a : K) = 1 := by simp [← Units.val_mul]
  calc ((a : K) - ((a⁻¹ : Kˣ) : K)) +
        ((a : K) - ((a⁻¹ : Kˣ) : K)) * (a : K) * ((a : K) - ((a⁻¹ : Kˣ) : K))
      = ((a : K) - ((a⁻¹ : Kˣ) : K)) +
          ((a : K) * (a : K) - 1) * ((a : K) - ((a⁻¹ : Kˣ) : K)) := by rw [← h1]; ring
    _ = (a : K) * ((a : K) - ((a⁻¹ : Kˣ) : K)) * (a : K) := by ring

end OrientedAxioms

section BundledOQA

variable {K : Type*} [CommRing K]

/-- The Kauffman--Radford Jimbo oriented quantum algebra `(M_n(K), p_{a,n}, f_a, f_a)` for any
commutative ring `K`, matrix size `n : ℕ`, and unit `a : Kˣ`. -/
def jimboOrientedQuantum (n : ℕ) (a : Kˣ) :
    Algebra.OrientedQuantum K (Matrix (Fin n) (Fin n) K) where
  rUnit := jimboRUnit n a
  autD := jimboAut n a
  autU := jimboAut n a
  commute_aut := rfl
  mul_opRight_eq_one := by
    simpa only [coe_jimboRUnit, coe_inv_jimboRUnit] using jimbo_mul_opRight_eq_one n a
  opRight_mul_eq_one := by
    simpa only [coe_jimboRUnit, coe_inv_jimboRUnit] using jimbo_opRight_mul_eq_one n a
  map_autD_rElem := map_jimboAut_jimboRElem n a
  map_autU_rElem := map_jimboAut_jimboRElem n a
  yang_baxter_elem := jimbo_yang_baxter_elem n a

@[simp, grind =] theorem jimboOrientedQuantum_rUnit (n : ℕ) (a : Kˣ) :
    (jimboOrientedQuantum (K := K) n a).rUnit = jimboRUnit n a := by rfl

@[simp, grind =] theorem jimboOrientedQuantum_rElem (n : ℕ) (a : Kˣ) :
    (jimboOrientedQuantum (K := K) n a).rElem = jimboRElem n a := by
  rw [Algebra.OrientedQuantum.rElem_def, jimboOrientedQuantum_rUnit, coe_jimboRUnit]

@[simp, grind =] theorem jimboOrientedQuantum_invElem (n : ℕ) (a : Kˣ) :
    (jimboOrientedQuantum (K := K) n a).invElem = jimboRElem n a⁻¹ := by
  rw [Algebra.OrientedQuantum.invElem_def, jimboOrientedQuantum_rUnit, coe_inv_jimboRUnit]

@[simp, grind =] theorem jimboOrientedQuantum_autD (n : ℕ) (a : Kˣ) :
    (jimboOrientedQuantum (K := K) n a).autD = jimboAut n a := by rfl

@[simp, grind =] theorem jimboOrientedQuantum_autU (n : ℕ) (a : Kˣ) :
    (jimboOrientedQuantum (K := K) n a).autU = jimboAut n a := by rfl

end BundledOQA

section Witnesses

/-- On `Matrix (Fin 2) (Fin 2) ℚ` at `a = 2`, the Jimbo diagonal automorphism is nontrivial. -/
theorem jimboAut_two_ne_refl :
    jimboAut (K := ℚ) 2 (Units.mk0 2 two_ne_zero) ≠ AlgEquiv.refl := by
  intro h
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 1 0)
    (AlgEquiv.congr_fun h (Matrix.single (1 : Fin 2) 0 (1 : ℚ)))
  rw [jimboAut_single] at hentry; norm_num [Matrix.single_apply] at hentry

/-- On `Matrix (Fin 2) (Fin 2) ℚ` at `a = 2`, the Jimbo $R$-matrix element is nontrivial. -/
theorem jimboRElem_two_ne_one :
    jimboRElem (K := ℚ) 2 (Units.mk0 2 two_ne_zero) ≠ 1 := by
  intro h
  have hmat := congrArg (Matrix.kroneckerAlgEquiv (Fin 2) (Fin 2) ℚ) h
  rw [kroneckerAlgEquiv_jimboRElem, map_one] at hmat
  have hentry := congrArg
    (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ ↦ M (0, 0) (0, 0)) hmat
  simp [jimboMatrix] at hentry

/-- Concrete non-degenerate witness for `Matrix.jimboOrientedQuantum` on `2 × 2` rational
matrices with nontrivial $R$-matrix and nontrivial commuting automorphisms `autD = autU`. -/
theorem exists_jimboOrientedQuantum_nontrivial :
    ∃ 𝒪 : Algebra.OrientedQuantum ℚ (Matrix (Fin 2) (Fin 2) ℚ),
      𝒪.rUnit ≠ 1 ∧ 𝒪.rElem ≠ 1 ∧ 𝒪.autD ≠ AlgEquiv.refl ∧ 𝒪.autU ≠ AlgEquiv.refl :=
  ⟨jimboOrientedQuantum 2 (Units.mk0 2 two_ne_zero),
    fun h ↦ jimboRElem_two_ne_one (congrArg Units.val h),
    by simpa only [jimboOrientedQuantum_rElem] using jimboRElem_two_ne_one,
    jimboAut_two_ne_refl, jimboAut_two_ne_refl⟩

end Witnesses

end Matrix
