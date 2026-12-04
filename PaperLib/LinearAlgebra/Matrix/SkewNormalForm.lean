module

public import PaperLib.Algebra.Field.Centralizer
public import PaperLib.LinearAlgebra.Matrix.RingDiagonalizable

import PaperLib.Algebra.Polynomial.RightDivision
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.End.JordanChain.Basic

/-!
# Canonical Normal Forms of Matrices over Division Rings

This module establishes three foundational similarity normal-form theorems for finite square
matrices over an arbitrary (possibly noncommutative) division ring `D`, under standard Lean axioms:

1. **Polynomial Matrix Diagonalization and Companion Block Decomposition**:
   every `n × n` polynomial matrix `M : Matrix (Fin n) (Fin n) K[X]` over a division ring `K` is
   equivalent via invertible matrices `P, Q : (Matrix (Fin n) (Fin n) K[X])ˣ` to a diagonal matrix
   (`Matrix.exists_units_mul_eq_diagonal_polynomial`), deduced by strong induction on the minimal
   nonzero degree using both left and right monic Euclidean division. Passing to `K = Dᵐᵒᵖ` and
   analyzing the `K[X]`-equivariant presentation of `Fin n → Dᵐᵒᵖ` determined by
   `X • 1 - Aᵀ.map (C ∘ op)` yields a **companion block-diagonal (cyclic) decomposition**
   (`Matrix.exists_sigmaBlockDiag_subdiagCompanion_isSimilar`): every
   `A : Matrix (Fin n) (Fin n) D` is similar to a flattened block-diagonal sum of positive-size
   companion blocks `Matrix.subdiagCompanion (c i)` (without asserting invariant-factor
   divisibility).
2. **Nilpotent Jordan Normal Form over a Division Ring**:
   extending Halmos's invariant-complement Jordan-chain construction to left vector spaces over an
   arbitrary division ring `K` and reversing chain order gives
   `Matrix.exists_sigmaBlockDiag_upperJordanBlock_zero_isSimilar_of_isNilpotent`: every nilpotent
   matrix `N : Matrix (Fin n) (Fin n) D` is similar to a flattened block-diagonal sum of
   positive-size nilpotent upper Jordan blocks `Matrix.upperJordanBlock (r i) 0`.
3. **Involution Normal Forms in Characteristic `≠ 2` and Characteristic `2`**:
   - when `(2 : D) ≠ 0`, every involution `A : Matrix m m D` (`A ^ 2 = 1`) decomposes `Fin n → Dᵐᵒᵖ`
     into complementary `±1`-eigenspaces and is therefore ring-diagonalizable
     (`Matrix.IsRingDiagonalizable.of_sq_eq_one_of_two_ne_zero`);
   - when `[CharP D 2]`, `A - 1` satisfies `(A - 1) ^ 2 = 0`, so nilpotent Jordan reduction implies
     that every involution `A` is similar to the image of a matrix over the commutative center
     `Subfield.center D` (`Matrix.exists_isSimilar_mem_center_of_sq_eq_one_of_charP_two` and
     `Matrix.exists_isSimilar_map_center_of_sq_eq_one_of_charP_two`).
4. **Non-central Quaternion Witnesses**:
   over `ℍ[ℚ]`, the non-central nilpotent matrix `E₀₁(i)` is similar to `upperJordanBlock 2 0`, and
   the non-central skew-Hermitian involution `[[0, i], [-i, 0]]` is ring-diagonalizable.

## Main declarations

* `Matrix.exists_units_mul_eq_diagonal_polynomial`,
  `Matrix.exists_sigmaBlockDiag_subdiagCompanion_isSimilar`.
* `Matrix.exists_sigmaBlockDiag_upperJordanBlock_zero_isSimilar_of_isNilpotent`.
* `Matrix.IsRingDiagonalizable.of_sq_eq_one_of_two_ne_zero`,
  `Matrix.exists_isSimilar_mem_center_of_sq_eq_one_of_charP_two`,
  `Matrix.exists_isSimilar_map_center_of_sq_eq_one_of_charP_two`.
* `Matrix.exists_isSimilar_upperJordanBlock_fin2_quaternion`,
  `Matrix.isRingDiagonalizable_quaternion_involution_fin2`.
-/

public section

open scoped Matrix Polynomial Quaternion

namespace Matrix

/-! ### 1. Opposite-scalar endomorphism bridge for division-ring matrices -/

section RightMulBridge

private lemma unop_sum {R ι : Type*} [AddCommMonoid R] (s : Finset ι) (f : ι → Rᵐᵒᵖ) :
    MulOpposite.unop (∑ x ∈ s, f x) = ∑ x ∈ s, MulOpposite.unop (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private def rightMulVec {D : Type*} [Ring D] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) D) (v : Fin n → Dᵐᵒᵖ) : Fin n → Dᵐᵒᵖ :=
  fun i ↦ MulOpposite.op (∑ j : Fin n, A i j * MulOpposite.unop (v j))

private def rightMulVecLin {D : Type*} [Ring D] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) D) : (Fin n → Dᵐᵒᵖ) →ₗ[Dᵐᵒᵖ] (Fin n → Dᵐᵒᵖ) where
  toFun := rightMulVec A
  map_add' u v := by funext i; simp [rightMulVec, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply, rightMulVec, smul_eq_mul, MulOpposite.unop_mul]
    calc
      MulOpposite.op (∑ j : Fin n, A i j * (MulOpposite.unop (v j) * MulOpposite.unop c)) =
          MulOpposite.op ((∑ j : Fin n, A i j * MulOpposite.unop (v j)) * MulOpposite.unop c) := by
        simp_rw [← mul_assoc]; rw [← Finset.sum_mul]
      _ = c * MulOpposite.op (∑ j : Fin n, A i j * MulOpposite.unop (v j)) := by
        rw [MulOpposite.op_mul, MulOpposite.op_unop]

private def rightMulVecRingHom (D : Type*) [Ring D] (n : ℕ) :
    Matrix (Fin n) (Fin n) D →+* Module.End Dᵐᵒᵖ (Fin n → Dᵐᵒᵖ) where
  toFun := rightMulVecLin
  map_one' := by
    apply LinearMap.ext; intro v; funext i
    change MulOpposite.op (∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) D) i j *
      MulOpposite.unop (v j)) = v i
    simp [Matrix.one_apply]
  map_mul' A B := by
    apply LinearMap.ext; intro v; funext i
    change MulOpposite.op (∑ j : Fin n, (A * B) i j * MulOpposite.unop (v j)) =
      MulOpposite.op (∑ k : Fin n, A i k *
        MulOpposite.unop (MulOpposite.op (∑ j : Fin n, B k j * MulOpposite.unop (v j))))
    congr 1; simp only [Matrix.mul_apply, MulOpposite.unop_op]
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
  map_zero' := by
    apply LinearMap.ext; intro v; funext i
    change MulOpposite.op (∑ j : Fin n, (0 : D) * MulOpposite.unop (v j)) = 0; simp
  map_add' A B := by
    apply LinearMap.ext; intro v; funext i
    change MulOpposite.op (∑ j : Fin n, (A i j + B i j) * MulOpposite.unop (v j)) =
      rightMulVec A v i + rightMulVec B v i
    simp [rightMulVec, add_mul, Finset.sum_add_distrib]

private lemma isUnit_basis_matrix {D : Type*} [DivisionRing D] {n : ℕ}
    (b : Module.Basis (Fin n) Dᵐᵒᵖ (Fin n → Dᵐᵒᵖ)) :
    IsUnit (Matrix.of fun i j : Fin n ↦ MulOpposite.unop (b j i)) := by
  let std : Module.Basis (Fin n) Dᵐᵒᵖ (Fin n → Dᵐᵒᵖ) := Pi.basisFun Dᵐᵒᵖ (Fin n)
  let P : Matrix (Fin n) (Fin n) D := Matrix.of fun i j ↦ MulOpposite.unop (b j i)
  let Q : Matrix (Fin n) (Fin n) D := Matrix.of fun r s ↦ MulOpposite.unop (b.equivFun (std s) r)
  have hPQ : P * Q = 1 := by
    refine Matrix.ext fun i s ↦ ?_; rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : std s = ∑ r : Fin n, (b.equivFun (std s) r) • b r := by
      rw [← b.equivFun_symm_apply, b.equivFun.symm_apply_apply]
    have hi := congrArg MulOpposite.unop (congrFun hsum i)
    rw [Finset.sum_apply, unop_sum] at hi
    have hL : MulOpposite.unop (std s i) = if i = s then (1 : D) else 0 := by
      simp only [std, Pi.basisFun_apply, Pi.single_apply]; split_ifs <;> simp
    have hR : (∑ r : Fin n, MulOpposite.unop ((b.equivFun (std s) r • b r) i)) =
        ∑ r : Fin n, P i r * Q r s :=
      Finset.sum_congr rfl fun r _ ↦ by simp [P, Q, smul_eq_mul]
    rw [hL, hR] at hi; exact hi.symm
  have hQP : Q * P = 1 := by
    refine Matrix.ext fun r j ↦ ?_; rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : b j = ∑ s : Fin n, (b j s) • std s := by
      funext i; simp [std, Pi.basisFun_apply, Pi.single_apply]
    have hmap := congrArg (fun v ↦ MulOpposite.unop (b.equivFun v r)) hsum
    rw [map_sum, Finset.sum_apply, unop_sum] at hmap
    have hL : MulOpposite.unop (b.equivFun (b j) r) = if r = j then (1 : D) else 0 := by
      by_cases hrj : r = j
      · subst hrj; simp [b.equivFun_self]
      · simp [b.equivFun_self, hrj, Ne.symm hrj]
    have hR : (∑ s : Fin n, MulOpposite.unop (b.equivFun (b j s • std s) r)) =
        ∑ s : Fin n, Q r s * P s j :=
      Finset.sum_congr rfl fun s _ ↦ by rw [map_smul]; simp [P, Q, smul_eq_mul]
    rw [hL, hR] at hmap; exact hmap.symm
  exact ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩

private lemma isSimilar_of_basis_rightMulVecLin {D : Type*} [DivisionRing D] {n : ℕ}
    (A M : Matrix (Fin n) (Fin n) D) (b : Module.Basis (Fin n) Dᵐᵒᵖ (Fin n → Dᵐᵒᵖ))
    (hb : ∀ s : Fin n, rightMulVecLin A (b s) = ∑ r : Fin n, MulOpposite.op (M r s) • b r) :
    IsSimilar A M := by
  let P : Matrix (Fin n) (Fin n) D := Matrix.of fun i j ↦ MulOpposite.unop (b j i)
  have hAP : A * P = P * M := by
    refine Matrix.ext fun i s ↦ ?_
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hi := congrArg MulOpposite.unop (congrFun (hb s) i)
    rw [Finset.sum_apply, unop_sum] at hi
    have hL : MulOpposite.unop (rightMulVecLin A (b s) i) = ∑ j : Fin n, A i j * P j s := by
      simp [rightMulVecLin, rightMulVec, P]
    have hR : (∑ r : Fin n, MulOpposite.unop ((MulOpposite.op (M r s) • b r) i)) =
        ∑ r : Fin n, P i r * M r s :=
      Finset.sum_congr rfl fun r _ ↦ by simp [P, smul_eq_mul]
    rwa [hL, hR] at hi
  obtain ⟨u, hu⟩ := isUnit_basis_matrix b
  refine ⟨u⁻¹, ?_⟩
  have hu' : (u : Matrix (Fin n) (Fin n) D) = P := hu
  change u.inv * A * u.val = M
  rw [hu', Matrix.mul_assoc, hAP, ← Matrix.mul_assoc, ← hu', u.inv_val, Matrix.one_mul]

private lemma isSimilar_sigmaBlockDiag_of_basis {D : Type*} [DivisionRing D] {p n : ℕ}
    (r : Fin p → ℕ) (hsum : ∑ i, r i = n) (A : Matrix (Fin n) (Fin n) D)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) D)
    (b : Module.Basis (Σ i : Fin p, Fin (r i)) Dᵐᵒᵖ (Fin n → Dᵐᵒᵖ))
    (hb : ∀ (i : Fin p) (j : Fin (r i)),
      rightMulVecLin A (b ⟨i, j⟩) = ∑ k : Fin (r i), MulOpposite.op (B i k j) • b ⟨i, k⟩) :
    IsSimilar A (Matrix.sigmaBlockDiag r hsum B) := by
  let e : (Σ i : Fin p, Fin (r i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  have he (x : Σ i : Fin p, Fin (r i)) : e x = Fin.cast hsum (finSigmaFinEquiv x) := rfl
  refine isSimilar_of_basis_rightMulVecLin A (Matrix.sigmaBlockDiag r hsum B) (b.reindex e) ?_
  intro s
  obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective s
  have hbs : (b.reindex e) (e ⟨i, j⟩) = b ⟨i, j⟩ := by simp
  rw [hbs, hb i j, ← e.sum_comp]
  simp only [Module.Basis.reindex_apply, Equiv.symm_apply_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [he ⟨i, k⟩, he ⟨i, j⟩, Matrix.sigmaBlockDiag_apply_same r hsum B i k j]
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [he ⟨i', k⟩, he ⟨i, j⟩, Matrix.sigmaBlockDiag_apply_ne r hsum B hi' k j,
      MulOpposite.op_zero, zero_smul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

end RightMulBridge

/-! ### 2. Polynomial matrix diagonalization and companion block decomposition -/

section RationalCanonicalForm

private def permUnit {R : Type*} [Ring R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Matrix (Fin n) (Fin n) R)ˣ where
  val := Matrix.of fun i j ↦ if σ i = j then 1 else 0
  inv := Matrix.of fun i j ↦ if σ.symm i = j then 1 else 0
  val_inv := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (σ i)]
    · simp [Equiv.symm_apply_apply]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  inv_val := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (σ.symm i)]
    · simp [Equiv.apply_symm_apply]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma permUnit_mul_apply {R : Type*} [Ring R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (((permUnit σ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) * M) i j =
      M (σ i) j := by
  change (∑ k : Fin n, (if σ i = k then (1 : R) else 0) * M k j) = M (σ i) j
  rw [Finset.sum_eq_single (σ i)]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma mul_permUnit_apply {R : Type*} [Ring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (M * ((permUnit σ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R)) i j =
      M i (σ.symm j) := by
  change (∑ k : Fin n, M i k * (if σ k = j then (1 : R) else 0)) = M i (σ.symm j)
  rw [Finset.sum_eq_single (σ.symm j)]
  · simp
  · intro k _ hk
    have hne : σ k ≠ j := fun h ↦ hk (by rw [← h, σ.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private def transvUnit {R : Type*} [Ring R] {n : ℕ} {i j : Fin n} (hij : i ≠ j) (q : R) :
    (Matrix (Fin n) (Fin n) R)ˣ where
  val := 1 + Matrix.single i j q
  inv := 1 + Matrix.single i j (-q)
  val_inv := by
    rw [add_mul, one_mul, mul_add, mul_one, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
      add_zero, add_assoc, ← Matrix.single_add, neg_add_cancel, Matrix.single_zero, add_zero]
  inv_val := by
    rw [add_mul, one_mul, mul_add, mul_one, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
      add_zero, add_assoc, ← Matrix.single_add, add_neg_cancel, Matrix.single_zero, add_zero]

private def scaleZeroUnit {R : Type*} [Ring R] {m : ℕ} (u : Rˣ) :
    (Matrix (Fin (m + 1)) (Fin (m + 1)) R)ˣ where
  val := Matrix.diagonal (Fin.cases u.val (fun _ ↦ 1))
  inv := Matrix.diagonal (Fin.cases u.inv (fun _ ↦ 1))
  val_inv := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      rcases i.eq_zero_or_eq_succ with rfl | ⟨k, rfl⟩ <;> simp
    · simp [hij]
  inv_val := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      rcases i.eq_zero_or_eq_succ with rfl | ⟨k, rfl⟩ <;> simp
    · simp [hij]

/-- Every square polynomial matrix `M : Matrix (Fin n) (Fin n) K[X]` over a division ring `K`
is equivalent via invertible matrices `P, Q : (Matrix (Fin n) (Fin n) K[X])ˣ` to a diagonal
matrix `Matrix.diagonal f`. -/
theorem exists_units_mul_eq_diagonal_polynomial {K : Type*} [DivisionRing K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K[X]) :
    ∃ (P Q : (Matrix (Fin n) (Fin n) K[X])ˣ) (f : Fin n → K[X]),
      (P : Matrix (Fin n) (Fin n) K[X]) * M * (Q : Matrix (Fin n) (Fin n) K[X]) =
        Matrix.diagonal f := by
  classical
  induction n with
  | zero => exact ⟨1, 1, 0, Matrix.ext fun i ↦ Fin.elim0 i⟩
  | succ m ih_n =>
    suffices ∀ d : ℕ, ∀ N : Matrix (Fin (m + 1)) (Fin (m + 1)) K[X],
        ∀ i₀ j₀ : Fin (m + 1), N i₀ j₀ ≠ 0 → (N i₀ j₀).natDegree = d →
          ∃ (P Q : (Matrix (Fin (m + 1)) (Fin (m + 1)) K[X])ˣ) (f : Fin (m + 1) → K[X]),
            (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K[X]) * N *
              (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) K[X]) = Matrix.diagonal f by
      by_cases hM : ∃ i₀ j₀ : Fin (m + 1), M i₀ j₀ ≠ 0
      · obtain ⟨i₀, j₀, hij⟩ := hM
        exact this (M i₀ j₀).natDegree M i₀ j₀ hij rfl
      · push Not at hM
        have hM0 : M = 0 := Matrix.ext hM
        exact ⟨1, 1, 0, by simp [hM0]⟩
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih_d =>
      intro N i₀ j₀ hij_nz hij_deg
      let L₀ := permUnit (R := K[X]) (Equiv.swap 0 i₀)
      let R₀ := permUnit (R := K[X]) (Equiv.swap 0 j₀)
      let N₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) K[X] := L₀.val * N * R₀.val
      have hN₀00 : N₀ 0 0 = N i₀ j₀ := by
        have h1 := mul_permUnit_apply (L₀.val * N) (Equiv.swap 0 j₀) 0 0
        have h2 := permUnit_mul_apply (Equiv.swap 0 i₀) N 0 j₀
        simpa [N₀, L₀, R₀, Equiv.swap_apply_left] using h1.trans h2
      let lc : K := (N₀ 0 0).leadingCoeff
      have hlc : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hN₀00 ▸ hij_nz)
      let u_lc : K[X]ˣ :=
        ⟨Polynomial.C lc⁻¹, Polynomial.C lc,
          by rw [← Polynomial.C_mul, inv_mul_cancel₀ hlc, Polynomial.C_1],
          by rw [← Polynomial.C_mul, mul_inv_cancel₀ hlc, Polynomial.C_1]⟩
      let S₀ := scaleZeroUnit (m := m) u_lc
      let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) K[X] := S₀.val * N₀
      have hM₁00 : M₁ 0 0 = Polynomial.C lc⁻¹ * N₀ 0 0 := by
        simp [M₁, S₀, scaleZeroUnit, u_lc, Matrix.diagonal_mul]
      have hMonic : (M₁ 0 0).Monic := by
        rw [hM₁00, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        exact inv_mul_cancel₀ hlc
      have hdeg00 : (M₁ 0 0).natDegree = d := by
        rw [hM₁00, Polynomial.natDegree_C_mul (inv_ne_zero hlc), hN₀00, hij_deg]
      -- Case 1: nonzero right remainder in column `0`
      by_cases hcol : ∃ i : Fin m, PaperLib.Polynomial.modByMonicRight (M₁ i.succ 0) (M₁ 0 0) ≠ 0
      · obtain ⟨i, hi_rem⟩ := hcol
        let q := PaperLib.Polynomial.divByMonicRight (M₁ i.succ 0) (M₁ 0 0)
        let Erow : Matrix (Fin (m + 1)) (Fin (m + 1)) K[X] :=
          Matrix.single i.succ (0 : Fin (m + 1)) (-q)
        let T_row := transvUnit (Fin.succ_ne_zero i) (-q)
        let M₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) K[X] := T_row.val * M₁
        have hM₂_entry :
            M₂ i.succ 0 = PaperLib.Polynomial.modByMonicRight (M₁ i.succ 0) (M₁ 0 0) := by
          have hmul : (Erow * M₁) i.succ 0 = -q * M₁ 0 0 := by
            rw [Matrix.mul_apply, Finset.sum_eq_single 0]
            · simp [Erow]
            · intro k _ hk
              dsimp only [Erow]
              rw [Matrix.single_apply_of_col_ne _ _ hk.symm, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          calc
            M₂ i.succ 0 = M₁ i.succ 0 + (Erow * M₁) i.succ 0 := by
              change ((1 + Erow) * M₁) i.succ 0 = _; rw [add_mul, one_mul, Matrix.add_apply]
            _ = M₁ i.succ 0 - q * M₁ 0 0 := by rw [hmul, neg_mul, sub_eq_add_neg]
            _ = PaperLib.Polynomial.modByMonicRight (M₁ i.succ 0) (M₁ 0 0) :=
              (PaperLib.Polynomial.modByMonicRight_eq_sub_divByMonicRight_mul _ _).symm
        have hlt_deg : (M₂ i.succ 0).natDegree < d := by
          have hd_lt : (M₂ i.succ 0).degree < (M₁ 0 0).degree := by
            rw [hM₂_entry]; exact PaperLib.Polynomial.degree_modByMonicRight_lt _ hMonic
          have hnd := Polynomial.natDegree_lt_natDegree (hM₂_entry ▸ hi_rem) hd_lt
          rwa [hdeg00] at hnd
        obtain ⟨P', Q', f, hPQ'⟩ :=
          ih_d (M₂ i.succ 0).natDegree hlt_deg M₂ i.succ 0 (hM₂_entry ▸ hi_rem) rfl
        refine ⟨P' * T_row * S₀ * L₀, R₀ * Q', f, ?_⟩
        simpa [M₂, M₁, N₀, Matrix.mul_assoc] using hPQ'
      -- Case 2: nonzero left remainder in row `0`
      · by_cases hrow : ∃ j : Fin m, M₁ 0 j.succ %ₘ M₁ 0 0 ≠ 0
        · obtain ⟨j, hj_rem⟩ := hrow
          let q := M₁ 0 j.succ /ₘ M₁ 0 0
          let Ecol : Matrix (Fin (m + 1)) (Fin (m + 1)) K[X] :=
            Matrix.single (0 : Fin (m + 1)) j.succ (-q)
          let T_col := transvUnit (Fin.succ_ne_zero j).symm (-q)
          let M₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) K[X] := M₁ * T_col.val
          have hM₂_entry : M₂ 0 j.succ = M₁ 0 j.succ %ₘ M₁ 0 0 := by
            have hmul : (M₁ * Ecol) 0 j.succ = -(M₁ 0 0 * q) := by
              rw [Matrix.mul_apply, Finset.sum_eq_single 0]
              · simp [Ecol]
              · intro k _ hk
                dsimp only [Ecol]
                rw [Matrix.single_apply_of_row_ne hk.symm, mul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hdiv : M₁ 0 0 * q + M₁ 0 j.succ %ₘ M₁ 0 0 = M₁ 0 j.succ := by
              rw [add_comm]; exact Polynomial.modByMonic_add_div (M₁ 0 j.succ) (M₁ 0 0)
            calc
              M₂ 0 j.succ = M₁ 0 j.succ + (M₁ * Ecol) 0 j.succ := by
                change (M₁ * (1 + Ecol)) 0 j.succ = _; rw [mul_add, mul_one, Matrix.add_apply]
              _ = M₁ 0 j.succ - M₁ 0 0 * q := by rw [hmul, sub_eq_add_neg]
              _ = M₁ 0 j.succ %ₘ M₁ 0 0 := (eq_sub_of_add_eq' hdiv).symm
          have hlt_deg : (M₂ 0 j.succ).natDegree < d := by
            have hd_lt : (M₂ 0 j.succ).degree < (M₁ 0 0).degree := by
              rw [hM₂_entry]; exact Polynomial.degree_modByMonic_lt _ hMonic
            have hnd := Polynomial.natDegree_lt_natDegree (hM₂_entry ▸ hj_rem) hd_lt
            rwa [hdeg00] at hnd
          obtain ⟨P', Q', f, hPQ'⟩ :=
            ih_d (M₂ 0 j.succ).natDegree hlt_deg M₂ 0 j.succ (hM₂_entry ▸ hj_rem) rfl
          refine ⟨P' * S₀ * L₀, R₀ * T_col * Q', f, ?_⟩
          simpa [M₂, M₁, N₀, Matrix.mul_assoc] using hPQ'
        -- Case 3: block elimination of row `0` and column `0`
        · push Not at hcol hrow
          let eSum : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
            finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))
          have heSum_inl : eSum (Sum.inl 0) = 0 := by ext; simp [eSum]
          have heSum_inr (k : Fin m) : eSum (Sum.inr k) = k.succ := by ext; simp [eSum]
          let p₀ : K[X] := M₁ 0 0
          let A₀₀ : Matrix (Fin 1) (Fin 1) K[X] := Matrix.scalar (Fin 1) p₀
          let Qcol : Matrix (Fin m) (Fin 1) K[X] :=
            Matrix.of fun i _ ↦ PaperLib.Polynomial.divByMonicRight (M₁ i.succ 0) p₀
          let Srow : Matrix (Fin 1) (Fin m) K[X] := Matrix.of fun _ j ↦ M₁ 0 j.succ /ₘ p₀
          let Bsub : Matrix (Fin m) (Fin m) K[X] := Matrix.of fun i j ↦ M₁ i.succ j.succ
          have hM₁_blocks : Matrix.reindex eSum.symm eSum.symm M₁ =
              Matrix.fromBlocks A₀₀ (A₀₀ * Srow) (Qcol * A₀₀) Bsub := by
            refine Matrix.ext fun r c ↦ ?_
            rcases r with r0 | i <;> rcases c with c0 | j
            · rw [Fin.eq_zero r0, Fin.eq_zero c0]
              simp [Matrix.reindex_apply, heSum_inl, A₀₀, p₀]
            · rw [Fin.eq_zero r0]
              simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
                heSum_inl, heSum_inr, Matrix.fromBlocks_apply₁₂, Matrix.mul_apply,
                Fintype.sum_unique, A₀₀, Srow, Matrix.scalar_apply, Matrix.of_apply]
              have hdiv := Polynomial.modByMonic_add_div (M₁ 0 j.succ) p₀
              rw [hrow j, zero_add] at hdiv; simpa using hdiv.symm
            · rw [Fin.eq_zero c0]
              simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
                heSum_inl, heSum_inr, Matrix.fromBlocks_apply₂₁, Matrix.mul_apply,
                Fintype.sum_unique, A₀₀, Qcol, Matrix.scalar_apply, Matrix.of_apply]
              have hdiv :=
                PaperLib.Polynomial.divByMonicRight_mul_add_modByMonicRight (M₁ i.succ 0) p₀
              rw [hcol i, add_zero] at hdiv; simpa using hdiv.symm
            · simp [Matrix.reindex_apply, heSum_inr, Bsub]
          let B' : Matrix (Fin m) (Fin m) K[X] := Bsub - Qcol * A₀₀ * Srow
          obtain ⟨Pm, Qm, fm, hB'⟩ := ih_n B'
          let L_blk : (Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) K[X])ˣ :=
            ⟨Matrix.fromBlocks 1 0 0 Pm.val * Matrix.fromBlocks 1 0 (-Qcol) 1,
              Matrix.fromBlocks 1 0 Qcol 1 * Matrix.fromBlocks 1 0 0 Pm.inv,
              by simp only [Matrix.mul_assoc]
                 rw [← Matrix.mul_assoc (Matrix.fromBlocks 1 0 (-Qcol) 1)]
                 simp [Matrix.fromBlocks_multiply],
              by simp only [Matrix.mul_assoc]
                 rw [← Matrix.mul_assoc (Matrix.fromBlocks 1 0 0 Pm.inv)]
                 simp [Matrix.fromBlocks_multiply]⟩
          let R_blk : (Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) K[X])ˣ :=
            ⟨Matrix.fromBlocks 1 (-Srow) 0 1 * Matrix.fromBlocks 1 0 0 Qm.val,
              Matrix.fromBlocks 1 0 0 Qm.inv * Matrix.fromBlocks 1 Srow 0 1,
              by simp only [Matrix.mul_assoc]
                 rw [← Matrix.mul_assoc (Matrix.fromBlocks 1 0 0 Qm.val)]
                 simp [Matrix.fromBlocks_multiply],
              by simp only [Matrix.mul_assoc]
                 rw [← Matrix.mul_assoc (Matrix.fromBlocks 1 Srow 0 1)]
                 simp [Matrix.fromBlocks_multiply]⟩
          have hblk_eq : L_blk.val * Matrix.reindex eSum.symm eSum.symm M₁ * R_blk.val =
              Matrix.diagonal (Sum.elim (fun _ ↦ p₀) fm) := by
            rw [hM₁_blocks]
            have hmid : Matrix.fromBlocks 1 0 (-Qcol) 1 *
                  Matrix.fromBlocks A₀₀ (A₀₀ * Srow) (Qcol * A₀₀) Bsub *
                  Matrix.fromBlocks 1 (-Srow) 0 1 = Matrix.fromBlocks A₀₀ 0 0 B' := by
              rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
              simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
                add_zero, Matrix.neg_mul, Matrix.mul_neg]
              refine Matrix.fromBlocks_inj.mpr ⟨rfl, by abel, by abel, ?_⟩
              simp only [B', Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc]; abel
            change (Matrix.fromBlocks 1 0 0 Pm.val * Matrix.fromBlocks 1 0 (-Qcol) 1) *
                Matrix.fromBlocks A₀₀ (A₀₀ * Srow) (Qcol * A₀₀) Bsub *
                (Matrix.fromBlocks 1 (-Srow) 0 1 * Matrix.fromBlocks 1 0 0 Qm.val) = _
            have hstep : (Matrix.fromBlocks 1 0 0 Pm.val * Matrix.fromBlocks 1 0 (-Qcol) 1) *
                  Matrix.fromBlocks A₀₀ (A₀₀ * Srow) (Qcol * A₀₀) Bsub *
                  (Matrix.fromBlocks 1 (-Srow) 0 1 * Matrix.fromBlocks 1 0 0 Qm.val) =
                Matrix.fromBlocks 1 0 0 Pm.val * Matrix.fromBlocks A₀₀ 0 0 B' *
                  Matrix.fromBlocks 1 0 0 Qm.val := by
              rw [← hmid]; simp only [Matrix.mul_assoc]
            rw [hstep, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
            simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
              add_zero, zero_add, hB']
            have hA₀₀ : A₀₀ = Matrix.diagonal (fun _ : Fin 1 ↦ p₀) := rfl
            rw [hA₀₀, Matrix.fromBlocks_diagonal]
          let reRing := Matrix.reindexRingEquiv K[X] eSum
          let L_fin : (Matrix (Fin (m + 1)) (Fin (m + 1)) K[X])ˣ :=
            Units.map reRing.toMonoidHom L_blk
          let R_fin : (Matrix (Fin (m + 1)) (Fin (m + 1)) K[X])ˣ :=
            Units.map reRing.toMonoidHom R_blk
          have hM₁_diag : L_fin.val * M₁ * R_fin.val =
              Matrix.diagonal (Sum.elim (fun _ ↦ p₀) fm ∘ eSum.symm) := by
            have h1 := congrArg reRing hblk_eq; rw [map_mul, map_mul] at h1
            have hreM₁ : reRing (Matrix.reindex eSum.symm eSum.symm M₁) = M₁ := by
              change Matrix.reindex eSum eSum (Matrix.reindex eSum.symm eSum.symm M₁) = M₁; simp
            rw [hreM₁] at h1
            refine h1.trans (Matrix.ext fun i j ↦ ?_)
            change Matrix.reindex eSum eSum
              (Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ p₀) fm)) i j =
              Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ p₀) fm ∘ eSum.symm) i j
            simp [Matrix.reindex_apply, Matrix.diagonal_apply, eSum.symm.apply_eq_iff_eq]
          refine ⟨L_fin * S₀ * L₀, R₀ * R_fin, Sum.elim (fun _ ↦ p₀) fm ∘ eSum.symm, ?_⟩
          calc
            (L_fin * S₀ * L₀).val * N * (R₀ * R_fin).val =
                L_fin.val * (S₀.val * (L₀.val * N * R₀.val)) * R_fin.val := by
              simp only [Units.val_mul, Matrix.mul_assoc]
            _ = L_fin.val * M₁ * R_fin.val := rfl
            _ = Matrix.diagonal (Sum.elim (fun _ ↦ p₀) fm ∘ eSum.symm) := hM₁_diag

private lemma coeff_sum_C_mul_X_pow_fin {R : Type*} [Semiring R] {d : ℕ}
    (c : Fin d → R) (N : ℕ) :
    (∑ k : Fin d, Polynomial.C (c k) * Polynomial.X ^ k.1).coeff N =
      if hN : N < d then c ⟨N, hN⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]; split_ifs with hN
  · rw [Finset.sum_eq_single ⟨N, hN⟩]
    · simp
    · intro k _ hk; have hne : N ≠ k.1 := fun h ↦ hk (Fin.ext h.symm); simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : N ≠ k.1 := by omega
    simp [hne]

private lemma eq_sum_fin_of_natDegree_lt {R : Type*} [Semiring R] {d : ℕ} {p : R[X]}
    (hp : p.natDegree < d) :
    p = ∑ k : Fin d, Polynomial.C (p.coeff k.1) * Polynomial.X ^ k.1 := by
  ext N; rw [coeff_sum_C_mul_X_pow_fin]; split_ifs with hN
  · rfl
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private def leftSmulRingHom (K V : Type*) [Ring K] [AddCommGroup V] [Module K V] :
    K →+* Module.End ℤ V where
  toFun c :=
    { toFun v := c • v
      map_add' := smul_add c
      map_smul' n v := by simp only [RingHom.id_apply]; exact smul_comm c n v }
  map_one' := LinearMap.ext (one_smul K)
  map_mul' a b := LinearMap.ext (mul_smul a b)
  map_zero' := LinearMap.ext (zero_smul K)
  map_add' a b := LinearMap.ext (add_smul a b)

private lemma commute_leftSmulRingHom {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (c : K) : Commute (leftSmulRingHom K V c) (T.restrictScalars ℤ) :=
  LinearMap.ext fun v ↦ (T.map_smul c v).symm

private noncomputable def polyAct {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) : K[X] →+* Module.End ℤ V :=
  Polynomial.eval₂RingHom' (leftSmulRingHom K V) (T.restrictScalars ℤ) (commute_leftSmulRingHom T)

private lemma polyAct_C {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (c : K) (v : V) : polyAct T (Polynomial.C c) v = c • v := by
  unfold polyAct; rw [Polynomial.eval₂RingHom'_apply, Polynomial.eval₂_C]; rfl

private lemma polyAct_X {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (v : V) : polyAct T Polynomial.X v = T v := by
  unfold polyAct; rw [Polynomial.eval₂RingHom'_apply, Polynomial.eval₂_X]; rfl

private lemma polyAct_mul {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (p q : K[X]) (v : V) :
    polyAct T (p * q) v = polyAct T p (polyAct T q v) := by
  rw [map_mul, mul_apply_eq_comp]

private noncomputable def charPolyMatrix {D : Type*} [Ring D] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) D) : Matrix (Fin n) (Fin n) Dᵐᵒᵖ[X] :=
  Matrix.of fun j i ↦
    (if j = i then Polynomial.X else 0) - Polynomial.C (MulOpposite.op (A i j))

private noncomputable def polyVecEval {D : Type*} [Ring D] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) D) : (Fin n → Dᵐᵒᵖ[X]) →+ (Fin n → Dᵐᵒᵖ) where
  toFun g := ∑ j : Fin n, polyAct (rightMulVecLin A) (g j) (Pi.single j 1)
  map_zero' := by simp
  map_add' g₁ g₂ := by
    simp only [Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]

private lemma polyVecEval_smul {D : Type*} [Ring D] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) D) (p : Dᵐᵒᵖ[X]) (g : Fin n → Dᵐᵒᵖ[X]) :
    polyVecEval A (p • g) = polyAct (rightMulVecLin A) p (polyVecEval A g) := by
  simp only [polyVecEval, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul,
    polyAct_mul, map_sum]

private lemma polyVecEval_charPolyMatrix_row {D : Type*} [Ring D] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) D) (j : Fin n) :
    polyVecEval A (charPolyMatrix A j) = 0 := by
  simp only [polyVecEval, AddMonoidHom.coe_mk, ZeroHom.coe_mk, charPolyMatrix, Matrix.of_apply,
    map_sub, LinearMap.sub_apply, Finset.sum_sub_distrib]
  have hL : (∑ i : Fin n,
      polyAct (rightMulVecLin A) (if j = i then Polynomial.X else 0) (Pi.single i 1)) =
      rightMulVecLin A (Pi.single j 1) := by
    rw [Finset.sum_eq_single j]
    · simp [polyAct_X]
    · intro i _ hij; simp [hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hR : (∑ i : Fin n,
      polyAct (rightMulVecLin A) (Polynomial.C (MulOpposite.op (A i j))) (Pi.single i 1)) =
      rightMulVecLin A (Pi.single j 1) := by
    funext k
    simp only [polyAct_C, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      rightMulVecLin, LinearMap.coe_mk, AddHom.coe_mk, rightMulVec]
    rw [Finset.sum_eq_single k, Finset.sum_eq_single j]
    · simp
    · intro m _ hmj; simp [hmj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro m _ hmk; simp [hmk.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hL, hR, sub_self]

private lemma polyVecEval_vecMul_charPolyMatrix {D : Type*} [Ring D] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) D) (h : Fin n → Dᵐᵒᵖ[X]) :
    polyVecEval A (h ᵥ* charPolyMatrix A) = 0 := by
  have hexp : h ᵥ* charPolyMatrix A = ∑ j : Fin n, h j • charPolyMatrix A j := by
    funext i
    simp [Matrix.vecMul, dotProduct]
  rw [hexp, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [polyVecEval_smul, polyVecEval_charPolyMatrix_row, map_zero]

private lemma polyVecEval_eq_zero_iff {D : Type*} [Ring D] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) D) (g : Fin n → Dᵐᵒᵖ[X]) :
    polyVecEval A g = 0 ↔ ∃ h : Fin n → Dᵐᵒᵖ[X], h ᵥ* charPolyMatrix A = g := by
  refine ⟨?_, fun ⟨h, hh⟩ ↦ hh ▸ polyVecEval_vecMul_charPolyMatrix A h⟩
  let maxDeg (w : Fin n → Dᵐᵒᵖ[X]) : ℕ := Finset.univ.sup fun i ↦ (w i).natDegree
  suffices ∀ d : ℕ, ∀ w : Fin n → Dᵐᵒᵖ[X], maxDeg w ≤ d → polyVecEval A w = 0 →
      ∃ h : Fin n → Dᵐᵒᵖ[X], h ᵥ* charPolyMatrix A = w from
    fun hg ↦ this (maxDeg g) g le_rfl hg
  intro d
  induction d with
  | zero =>
    intro w hw hw0
    have hwC : ∀ j : Fin n, w j = Polynomial.C ((w j).coeff 0) := by
      intro j
      have hj : (w j).natDegree ≤ 0 :=
        le_trans (Finset.le_sup (f := fun i : Fin n ↦ (w i).natDegree) (Finset.mem_univ j)) hw
      exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hj)
    have hcoeff0 : ∀ j : Fin n, (w j).coeff 0 = 0 := by
      intro j
      have hj := congrFun hw0 j
      simp only [polyVecEval, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_apply,
        Pi.zero_apply] at hj
      rw [Finset.sum_eq_single j] at hj
      · rw [hwC j, polyAct_C] at hj
        simpa using hj
      · intro k _ hkj
        rw [hwC k, polyAct_C]
        simp [hkj.symm]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    refine ⟨0, ?_⟩
    funext j
    rw [Matrix.zero_vecMul, Pi.zero_apply, hwC j, hcoeff0 j, Polynomial.C_0]
  | succ d ih =>
    intro w hw hw0
    let h₁ : Fin n → Dᵐᵒᵖ[X] :=
      fun j ↦ Polynomial.C ((w j).coeff (d + 1)) * Polynomial.X ^ d
    let w' : Fin n → Dᵐᵒᵖ[X] := w - h₁ ᵥ* charPolyMatrix A
    have hw'0 : polyVecEval A w' = 0 := by
      rw [map_sub, hw0, polyVecEval_vecMul_charPolyMatrix, sub_zero]
    have hw'_deg : maxDeg w' ≤ d := by
      refine Finset.sup_le fun i _ ↦ ?_
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
      have hvec : (h₁ ᵥ* charPolyMatrix A) i =
          Polynomial.C ((w i).coeff (d + 1)) * Polynomial.X ^ (d + 1) -
            ∑ j : Fin n, Polynomial.C ((w j).coeff (d + 1) * MulOpposite.op (A i j)) *
              Polynomial.X ^ d := by
        simp only [Matrix.vecMul, dotProduct, charPolyMatrix, Matrix.of_apply, mul_sub,
          Finset.sum_sub_distrib, h₁]
        congr 1
        · rw [Finset.sum_eq_single i]
          · simp [mul_assoc, ← pow_succ]
          · intro j _ hji; simp [hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_assoc, Polynomial.X_pow_mul, ← mul_assoc, ← Polynomial.C_mul]
      simp only [w', Pi.sub_apply, hvec, Polynomial.coeff_sub, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne_d : ¬(N = d) := by omega
      simp only [hne_d, ↓reduceIte, mul_zero, Finset.sum_const_zero, sub_zero]
      by_cases hNd : N = d + 1
      · subst hNd; simp
      · have hwi_le : (w i).natDegree ≤ d + 1 :=
          le_trans (Finset.le_sup (f := fun j : Fin n ↦ (w j).natDegree) (Finset.mem_univ i)) hw
        have hwi0 : (w i).coeff N = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hNd, hwi0]
    obtain ⟨h₂, hh₂⟩ := ih w' hw'_deg hw'0
    refine ⟨h₁ + h₂, ?_⟩
    rw [Matrix.add_vecMul, hh₂, add_sub_cancel]

/-- **Companion Block-Diagonal (Cyclic) Decomposition over a Division Ring**: every matrix
`A : Matrix (Fin n) (Fin n) D` over a division ring `D` is similar to a flattened block-diagonal
matrix `Matrix.sigmaBlockDiag r hsum (fun i ↦ Matrix.subdiagCompanion (c i))` with positive
companion block sizes `0 < r i` (without asserting invariant-factor divisibility). -/
theorem exists_sigmaBlockDiag_subdiagCompanion_isSimilar {D : Type*} [DivisionRing D]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) D) :
    ∃ (p : ℕ) (r : Fin p → ℕ) (hsum : ∑ i, r i = n) (_ : ∀ i, 0 < r i)
      (c : ∀ i, Fin (r i) → D),
      IsSimilar A (Matrix.sigmaBlockDiag r hsum (fun i ↦ Matrix.subdiagCompanion (c i))) := by
  classical
  obtain ⟨P, Q, f, hPQ⟩ := exists_units_mul_eq_diagonal_polynomial (charPolyMatrix A)
  let V := Fin n → Dᵐᵒᵖ
  let T : V →ₗ[Dᵐᵒᵖ] V := rightMulVecLin A
  let π' : (Fin n → Dᵐᵒᵖ[X]) →ₗ[Dᵐᵒᵖ] V :=
    { toFun w := polyVecEval A (w ᵥ* Q.inv)
      map_add' w₁ w₂ := by rw [Matrix.add_vecMul, map_add]
      map_smul' c w := by
        have hsmul : (c • w) ᵥ* Q.inv = Polynomial.C c • (w ᵥ* Q.inv) := by
          funext j
          simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, ← Polynomial.C_mul',
            smul_eq_mul, Finset.mul_sum, mul_assoc]
        simp only [RingHom.id_apply]
        rw [hsmul, polyVecEval_smul, polyAct_C] }
  have hπ'_poly (p : Dᵐᵒᵖ[X]) (w : Fin n → Dᵐᵒᵖ[X]) :
      π' (p • w) = polyAct T p (π' w) := by
    have hsmul : (p • w) ᵥ* Q.inv = p • (w ᵥ* Q.inv) := by
      funext j
      simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        mul_assoc]
    change polyVecEval A ((p • w) ᵥ* Q.inv) = polyAct T p (polyVecEval A (w ᵥ* Q.inv))
    rw [hsmul, polyVecEval_smul]
  have hπ'_surj : Function.Surjective π' := by
    intro v
    let g₀ : Fin n → Dᵐᵒᵖ[X] := fun j ↦ Polynomial.C (v j)
    refine ⟨g₀ ᵥ* Q.val, ?_⟩
    change polyVecEval A ((g₀ ᵥ* Q.val) ᵥ* Q.inv) = v
    rw [Matrix.vecMul_vecMul, Q.val_inv, Matrix.vecMul_one]
    funext k
    simp only [polyVecEval, AddMonoidHom.coe_mk, ZeroHom.coe_mk, g₀, polyAct_C,
      Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hπ'_ker (w : Fin n → Dᵐᵒᵖ[X]) :
      π' w = 0 ↔ ∀ i : Fin n, ∃ q : Dᵐᵒᵖ[X], q * f i = w i := by
    change polyVecEval A (w ᵥ* Q.inv) = 0 ↔ _
    rw [polyVecEval_eq_zero_iff]
    constructor
    · rintro ⟨h, hh⟩ i
      let h' : Fin n → Dᵐᵒᵖ[X] := h ᵥ* P.inv
      have hdiag : h' ᵥ* Matrix.diagonal f = w := by
        calc
          h' ᵥ* Matrix.diagonal f = (h ᵥ* P.inv) ᵥ* (P.val * charPolyMatrix A * Q.val) := by
            rw [hPQ]
          _ = ((h ᵥ* (P.inv * P.val)) ᵥ* charPolyMatrix A) ᵥ* Q.val := by
            simp only [Matrix.vecMul_vecMul, Matrix.mul_assoc]
          _ = (w ᵥ* Q.inv) ᵥ* Q.val := by rw [P.inv_val, Matrix.vecMul_one, hh]
          _ = w := by rw [Matrix.vecMul_vecMul, Q.inv_val, Matrix.vecMul_one]
      refine ⟨h' i, ?_⟩
      have hi := congrFun hdiag i
      simpa [Matrix.vecMul_diagonal] using hi
    · intro hdiv
      choose q hq using hdiv
      have hdiag : q ᵥ* Matrix.diagonal f = w := by
        funext i
        simpa [Matrix.vecMul_diagonal] using hq i
      refine ⟨q ᵥ* P.val, ?_⟩
      calc
        (q ᵥ* P.val) ᵥ* charPolyMatrix A =
            ((q ᵥ* P.val) ᵥ* charPolyMatrix A) ᵥ* (Q.val * Q.inv) := by
          rw [Q.val_inv, Matrix.vecMul_one]
        _ = (q ᵥ* (P.val * charPolyMatrix A * Q.val)) ᵥ* Q.inv := by
          simp only [Matrix.vecMul_vecMul, Matrix.mul_assoc]
        _ = w ᵥ* Q.inv := by rw [hPQ, hdiag]
  have hsingle_sum {d : ℕ} (i : Fin n) (c : Fin d → Dᵐᵒᵖ) :
      (Pi.single i (∑ m : Fin d, Polynomial.C (c m) * Polynomial.X ^ m.1) : Fin n → Dᵐᵒᵖ[X]) =
        ∑ m : Fin d, c m • (Pi.single i (Polynomial.X ^ m.1) : Fin n → Dᵐᵒᵖ[X]) := by
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same, Finset.sum_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [Polynomial.C_mul']
    · simp [hj]
  -- Every diagonal polynomial `f i` is nonzero because `dim_{Dᵐᵒᵖ} V = n` is finite
  have hf_ne_zero : ∀ i : Fin n, f i ≠ 0 := fun i₀ hfi₀ ↦ by
    have hli : LinearIndependent Dᵐᵒᵖ
        (fun m : Fin (n + 1) ↦ π' (Pi.single i₀ (Polynomial.X ^ m.1))) := by
      rw [Fintype.linearIndependent_iff]; intro coeff hsum m
      have hker0 : π' (Pi.single i₀
          (∑ k : Fin (n + 1), Polynomial.C (coeff k) * Polynomial.X ^ k.1)) = 0 := by
        rw [hsingle_sum, map_sum]; simpa [map_smul] using hsum
      obtain ⟨q, hq⟩ := (hπ'_ker _).mp hker0 i₀
      rw [hfi₀, mul_zero, Pi.single_eq_same] at hq
      have hm := congrArg (fun p ↦ p.coeff m.1) hq.symm
      rw [coeff_sum_C_mul_X_pow_fin] at hm
      simpa only [m.2, ↓reduceDIte, Polynomial.coeff_zero] using hm
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun] at hcard; omega
  -- Normalize each `f i` to a monic polynomial `g i`
  let g : Fin n → Dᵐᵒᵖ[X] := fun i ↦ Polynomial.C (f i).leadingCoeff⁻¹ * f i
  have hg_monic : ∀ i : Fin n, (g i).Monic := fun i ↦ by
    have hlc : (f i).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hf_ne_zero i)
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ hlc
  have hπ'_ker_g (w : Fin n → Dᵐᵒᵖ[X]) :
      π' w = 0 ↔ ∀ i : Fin n, ∃ q : Dᵐᵒᵖ[X], q * g i = w i := by
    rw [hπ'_ker]; refine forall_congr' fun i ↦ ?_
    have hlc : (f i).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hf_ne_zero i)
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q * Polynomial.C (f i).leadingCoeff, ?_⟩
      dsimp only [g]
      rw [mul_assoc, ← mul_assoc (Polynomial.C (f i).leadingCoeff), ← Polynomial.C_mul,
        mul_inv_cancel₀ hlc, Polynomial.C_1, one_mul, hq]
    · rintro ⟨q, hq⟩
      exact ⟨q * Polynomial.C (f i).leadingCoeff⁻¹, by simpa [g, mul_assoc] using hq⟩
  -- Index positive-degree diagonal factors
  let Spos := {i : Fin n // 0 < (g i).natDegree}
  let p := Fintype.card Spos
  let eS : Spos ≃ Fin p := Fintype.equivFin Spos
  let r : Fin p → ℕ := fun idx ↦ (g (eS.symm idx).1).natDegree
  have hr : ∀ idx : Fin p, 0 < r idx := fun idx ↦ (eS.symm idx).2
  let vecFam : (Σ idx : Fin p, Fin (r idx)) → V :=
    fun ik ↦ π' (Pi.single (eS.symm ik.1).1 (Polynomial.X ^ ik.2.1))
  have hli_fam : LinearIndependent Dᵐᵒᵖ vecFam := by
    rw [Fintype.linearIndependent_iff]; intro coeff hsum ⟨idx, k⟩
    let rem : Fin n → Dᵐᵒᵖ[X] := fun i ↦
      if hi : 0 < (g i).natDegree then
        ∑ m : Fin (r (eS ⟨i, hi⟩)), Polynomial.C (coeff ⟨eS ⟨i, hi⟩, m⟩) * Polynomial.X ^ m.1
      else 0
    have hrem_eq : ∑ ik : Σ idx : Fin p, Fin (r idx), coeff ik • vecFam ik = π' rem := by
      have hsplit : rem = ∑ ik : Σ idx : Fin p, Fin (r idx),
          coeff ik • (Pi.single (eS.symm ik.1).1 (Polynomial.X ^ ik.2.1) : Fin n → Dᵐᵒᵖ[X]) := by
        funext i; rw [Finset.sum_apply, Fintype.sum_sigma]
        by_cases hi : 0 < (g i).natDegree
        · simp only [rem, hi, ↓reduceDIte]; rw [Finset.sum_eq_single (eS ⟨i, hi⟩)]
          · exact Finset.sum_congr rfl fun m _ ↦ by simp [Polynomial.C_mul']
          · intro idx' _ hne; refine Finset.sum_eq_zero fun m _ ↦ ?_
            have hne_i : i ≠ (eS.symm idx').1 := fun heq ↦
              hne (by rw [← eS.apply_symm_apply idx']; congr 1; exact Subtype.ext heq.symm)
            simp [hne_i]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp only [rem, hi, ↓reduceDIte]; symm
          refine Finset.sum_eq_zero fun idx' _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
          have hne_i : i ≠ (eS.symm idx').1 := fun heq ↦ hi (heq ▸ (eS.symm idx').2)
          simp [hne_i]
      rw [hsplit, map_sum]; exact Finset.sum_congr rfl fun ik _ ↦ (map_smul _ _ _).symm
    rw [hrem_eq] at hsum
    let i₀ := (eS.symm idx).1
    have hi₀ : 0 < (g i₀).natDegree := (eS.symm idx).2
    have heS_id : (⟨i₀, hi₀⟩ : Spos) = eS.symm idx := Subtype.ext rfl
    have hidx : eS ⟨i₀, hi₀⟩ = idx := by rw [heS_id, eS.apply_symm_apply]
    have hr_i₀ : r (eS ⟨i₀, hi₀⟩) = (g i₀).natDegree := by rw [hidx]
    obtain ⟨q, hq⟩ := (hπ'_ker_g rem).mp hsum i₀
    have hdeg_lt : (rem i₀).degree < (g i₀).degree := by
      rw [Polynomial.degree_eq_natDegree (hg_monic i₀).ne_zero]
      refine (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun N hN ↦ ?_
      simp only [rem, hi₀, ↓reduceDIte, coeff_sum_C_mul_X_pow_fin]
      have hnot : ¬(N < r (eS ⟨i₀, hi₀⟩)) := by omega
      exact dite_eq_right_iff.mpr fun h ↦ absurd h hnot
    have hq0 : q = 0 :=
      PaperLib.Polynomial.Monic.eq_zero_of_mul_left_degree_lt (hg_monic i₀) (hq ▸ hdeg_lt)
    rw [hq0, zero_mul] at hq
    have hk'_lt : k.1 < r (eS ⟨i₀, hi₀⟩) := by rw [hr_i₀]; exact k.2
    have hcoeff_k := congrArg (fun p ↦ p.coeff k.1) hq.symm
    simp only [Polynomial.coeff_zero, rem, hi₀, ↓reduceDIte, coeff_sum_C_mul_X_pow_fin,
      hk'_lt] at hcoeff_k
    have hpair : (⟨eS ⟨i₀, hi₀⟩, ⟨k.1, hk'_lt⟩⟩ : Σ j, Fin (r j)) = ⟨idx, k⟩ :=
      Sigma.ext hidx ((Fin.heq_ext_iff (congrArg r hidx)).mpr rfl)
    rwa [hpair] at hcoeff_k
  have hspan_fam : Submodule.span Dᵐᵒᵖ (Set.range vecFam) = ⊤ := by
    rw [eq_top_iff]; intro v _; obtain ⟨w, rfl⟩ := hπ'_surj v
    let rem : Fin n → Dᵐᵒᵖ[X] := fun i ↦ PaperLib.Polynomial.modByMonicRight (w i) (g i)
    have hker_diff : π' (w - rem) = 0 := by
      rw [hπ'_ker_g]; intro i; refine ⟨PaperLib.Polynomial.divByMonicRight (w i) (g i), ?_⟩
      simp only [Pi.sub_apply, rem]
      rw [PaperLib.Polynomial.modByMonicRight_eq_sub_divByMonicRight_mul, sub_sub_cancel]
    have hπ'_eq : π' w = π' rem := sub_eq_zero.mp (by rw [← map_sub, hker_diff])
    rw [hπ'_eq]
    have hrem_sum : rem = ∑ i : Fin n, Pi.single i (rem i) := by funext j; simp
    rw [hrem_sum, map_sum]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : 0 < (g i).natDegree
    · have hg1 : g i ≠ 1 := fun h1 ↦ by simp [h1] at hi
      have hlt : (rem i).natDegree < (g i).natDegree :=
        PaperLib.Polynomial.natDegree_modByMonicRight_lt (w i) (hg_monic i) hg1
      let idx := eS ⟨i, hi⟩
      have hr_eq : r idx = (g i).natDegree := by simp [r, idx]
      have hlt' : (rem i).natDegree < r idx := hr_eq.symm ▸ hlt
      have hpoly := eq_sum_fin_of_natDegree_lt hlt'
      rw [hpoly, hsingle_sum, map_sum]
      refine Submodule.sum_mem _ fun m _ ↦ ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨idx, m⟩, ?_⟩)
      have hi_eq : (eS.symm idx).1 = i := by simp [idx]
      simp [vecFam, hi_eq]
    · have hd0 : (g i).natDegree = 0 := Nat.eq_zero_of_not_pos hi
      have hg1 : g i = 1 := Polynomial.eq_one_of_monic_natDegree_zero (hg_monic i) hd0
      have hrem0 : rem i = 0 := by simp [rem, hg1]
      simp [hrem0]
  let b : Module.Basis (Σ idx : Fin p, Fin (r idx)) Dᵐᵒᵖ V :=
    Module.Basis.mk hli_fam hspan_fam.ge
  have hb_apply (idx : Fin p) (k : Fin (r idx)) :
      b ⟨idx, k⟩ = π' (Pi.single (eS.symm idx).1 (Polynomial.X ^ k.1)) :=
    Module.Basis.mk_apply hli_fam hspan_fam.ge ⟨idx, k⟩
  have hsum : ∑ idx : Fin p, r idx = n := by
    have hcard := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun, Fintype.card_sigma] at hcard
    simpa using hcard.symm
  let c : ∀ idx : Fin p, Fin (r idx) → D :=
    fun idx m ↦ -MulOpposite.unop ((g (eS.symm idx).1).coeff m.1)
  refine ⟨p, r, hsum, hr, c, ?_⟩
  refine isSimilar_sigmaBlockDiag_of_basis r hsum A
    (fun idx ↦ Matrix.subdiagCompanion (c idx)) b ?_
  intro idx j
  let i₀ := (eS.symm idx).1
  have hT_act : T (b ⟨idx, j⟩) = π' (Pi.single i₀ (Polynomial.X ^ (j.1 + 1))) := by
    rw [hb_apply, ← polyAct_X T, ← hπ'_poly]; congr 1; funext i
    by_cases hi : i = i₀
    · subst hi; simp [i₀, smul_eq_mul, pow_succ']
    · simp [i₀, hi]
  rw [hT_act]
  by_cases hj : j.1 + 1 < r idx
  · rw [Finset.sum_eq_single ⟨j.1 + 1, hj⟩]
    · rw [Matrix.subdiagCompanion_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
      simp [hb_apply, i₀]
    · intro k _ hk
      have hne : k.1 ≠ j.1 + 1 := fun h ↦ hk (Fin.ext h)
      rw [Matrix.subdiagCompanion_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne), MulOpposite.op_zero, zero_smul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · have hjd : j.1 + 1 = r idx := by omega
    have hgi_ker : π' (Pi.single i₀ (g i₀)) = 0 := by
      rw [hπ'_ker_g]; intro i
      by_cases hi : i = i₀
      · subst hi; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [hi]⟩
    have hgi_decomp : g i₀ = Polynomial.X ^ (r idx) +
        ∑ k : Fin (r idx), Polynomial.C ((g i₀).coeff k.1) * Polynomial.X ^ k.1 := by
      ext N
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_sum_C_mul_X_pow_fin]
      have hr_deg : r idx = (g i₀).natDegree := rfl
      by_cases hN_lt : N < r idx
      · have hne : ¬(N = r idx) := by omega
        simp [hN_lt, hne]
      · by_cases hN_eq : N = r idx
        · subst hN_eq
          simp only [↓reduceIte, lt_irrefl, ↓reduceDIte, add_zero]
          rw [hr_deg, Polynomial.coeff_natDegree]; exact hg_monic i₀
        · simp only [hN_eq, ↓reduceIte, hN_lt, ↓reduceDIte, add_zero]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hXd_eq : π' (Pi.single i₀ (Polynomial.X ^ (r idx))) =
        ∑ k : Fin (r idx), (-(g i₀).coeff k.1) • b ⟨idx, k⟩ := by
      have hdiff : (Pi.single i₀ (Polynomial.X ^ (r idx)) : Fin n → Dᵐᵒᵖ[X]) =
          Pi.single i₀ (g i₀) -
            ∑ k : Fin (r idx),
              (g i₀).coeff k.1 • (Pi.single i₀ (Polynomial.X ^ k.1) : Fin n → Dᵐᵒᵖ[X]) := by
        rw [← hsingle_sum]; funext i
        by_cases hi : i = i₀
        · subst hi; simp only [Pi.sub_apply, Pi.single_eq_same]
          exact eq_sub_of_add_eq hgi_decomp.symm
        · simp [hi]
      rw [hdiff, map_sub, hgi_ker, zero_sub, map_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, neg_smul, hb_apply]
    rw [hjd, hXd_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.subdiagCompanion_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
    simp [c, i₀]

end RationalCanonicalForm

/-! ### 3. Nilpotent Jordan Normal Form over a division ring -/

section NilpotentJNF

section DivisionRingJordanChains

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

private theorem linearIndependent_dual_pow_apply_divRing {f : Module.End K V} {m : ℕ} {v : V}
    (φ : Module.Dual K V) (hv : (f ^ m) v = 0) (hφ : φ ((f ^ (m - 1)) v) ≠ 0) :
    LinearIndependent K fun i : Fin m ↦ fun j : Fin m ↦ φ ((f ^ (j : ℕ)) ((f ^ (i : ℕ)) v)) := by
  rw [Fintype.linearIndependent_iff]; intro a ha
  suffices ∀ n, ∀ i : Fin m, (i : ℕ) = n → a i = 0 from fun i ↦ this i i rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro i rfl
    have hsum := congrFun ha ⟨m - 1 - i, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum
    rw [Finset.sum_eq_single i] at hsum
    · rw [← mul_apply_eq_comp, ← pow_add, show m - 1 - i + i = m - 1 by omega] at hsum
      exact (mul_eq_zero.mp hsum).resolve_right hφ
    · intro i' _ hi'
      rcases lt_or_gt_of_ne (Fin.val_injective.ne hi') with h | h
      · rw [ih i' h i' rfl, zero_mul]
      · rw [← mul_apply_eq_comp, ← pow_add, Module.End.pow_map_zero_of_le (by omega) hv,
          map_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi

private structure DivRingJordanChains (f : Module.End K V) (Z : Submodule K V) (ι : Type) where
  len : ι → ℕ
  head : ι → V
  len_pos (i : ι) : 0 < len i
  pow_len_apply_head (i : ι) : (f ^ len i) (head i) = 0
  linearIndependent :
    LinearIndependent K fun p : Σ i, Fin (len i) ↦ (f ^ (p.2 : ℕ)) (head p.1)
  span_eq : Submodule.span K (Set.range fun p : Σ i, Fin (len i) ↦ (f ^ (p.2 : ℕ)) (head p.1)) = Z

private theorem exists_divRingJordanChains_sup {f : Module.End K V} {m : ℕ} {v : V}
    (hm : 0 < m) (hv : (f ^ m) v = 0)
    (hu : LinearIndependent K fun i : Fin m ↦ (f ^ (i : ℕ)) v) {Z : Submodule K V} {ι : Type}
    [Finite ι] (c : DivRingJordanChains f Z ι)
    (hdisj : Disjoint (Submodule.span K (Set.range fun i : Fin m ↦ (f ^ (i : ℕ)) v)) Z) :
    ∃ (ι' : Type) (_ : Finite ι'),
      Nonempty (DivRingJordanChains f
        (Submodule.span K (Set.range fun i : Fin m ↦ (f ^ (i : ℕ)) v) ⊔ Z) ι') := by
  rw [← c.span_eq] at hdisj ⊢
  let len₁ : Unit ⊕ ι → ℕ := Sum.elim (fun _ ↦ m) c.len
  let head₁ : Unit ⊕ ι → V := Sum.elim (fun _ ↦ v) c.head
  let F₁ (p : Σ i : Unit, Fin (len₁ (.inl i))) : V := (f ^ (p.2 : ℕ)) v
  let F₂ (p : Σ i : ι, Fin (len₁ (.inr i))) : V := (f ^ (p.2 : ℕ)) (c.head p.1)
  have hF : (fun p : Σ s, Fin (len₁ s) ↦ (f ^ (p.2 : ℕ)) (head₁ p.1)) =
      Sum.elim F₁ F₂ ∘ Equiv.sumSigmaDistrib fun s ↦ Fin (len₁ s) := by
    funext p; rcases p with ⟨s | i, j⟩ <;> simp [F₁, F₂, head₁]
  let e := (Equiv.uniqueSigma fun i : Unit ↦ Fin (len₁ (.inl i))).symm
  have h₁ : LinearIndependent K F₁ := (linearIndependent_equiv e).mp hu
  have hr₁ : Set.range F₁ = Set.range fun i : Fin m ↦ (f ^ (i : ℕ)) v :=
    (EquivLike.range_comp F₁ e).symm
  refine ⟨Unit ⊕ ι, inferInstance, ⟨⟨len₁, head₁, ?_, ?_, ?_, ?_⟩⟩⟩
  · rintro (_ | i); exacts [hm, c.len_pos i]
  · rintro (_ | i); exacts [hv, c.pow_len_apply_head i]
  · rw [hF, linearIndependent_equiv]; refine h₁.sum_type c.linearIndependent ?_; rwa [hr₁]
  · rw [hF, EquivLike.range_comp, Set.Sum.elim_range, Submodule.span_union, hr₁]; rfl

private theorem invariant_complement_divRing [FiniteDimensional K V] {f : Module.End K V}
    {m : ℕ} {Z : Submodule K V} (hZ : ∀ x ∈ Z, f x ∈ Z) (hfm : ∀ x ∈ Z, (f ^ m) x = 0)
    {v : V} (hvZ : v ∈ Z) (φ : Module.Dual K V) (hφ : φ ((f ^ (m - 1)) v) ≠ 0) :
    LinearIndependent K (fun i : Fin m ↦ (f ^ (i : ℕ)) v) ∧
    ∃ Z' : Submodule K V, (∀ x ∈ Z', f x ∈ Z') ∧
      Disjoint (Submodule.span K (Set.range fun i : Fin m ↦ (f ^ (i : ℕ)) v)) Z' ∧
      Submodule.span K (Set.range fun i : Fin m ↦ (f ^ (i : ℕ)) v) ⊔ Z' = Z ∧
      Module.finrank K Z' + m = Module.finrank K Z := by
  set u : Fin m → V := fun i ↦ (f ^ (i : ℕ)) v
  set Φ : V →ₗ[K] Fin m → K := LinearMap.pi fun j ↦ φ ∘ₗ f ^ (j : ℕ) with hΦ
  have hΦu : LinearIndependent K (Φ ∘ u) :=
    linearIndependent_dual_pow_apply_divRing φ (hfm v hvZ) hφ
  have hu : LinearIndependent K u := hΦu.of_comp Φ
  have hdisj : Disjoint (Submodule.span K (Set.range u)) (LinearMap.ker Φ) :=
    Submodule.range_ker_disjoint hΦu
  have hC : Module.finrank K (Submodule.span K (Set.range u)) = m := by
    rw [finrank_span_eq_card hu, Fintype.card_fin]
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span K (Set.range u)) (Z ⊓ LinearMap.ker Φ)
  rw [(hdisj.mono_right inf_le_right).eq_bot, finrank_bot] at h4
  have hsup : Submodule.span K (Set.range u) ⊔ Z ⊓ LinearMap.ker Φ = Z := by
    have hCZ : Submodule.span K (Set.range u) ≤ Z := by
      refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_)
      simp only [u, SetLike.mem_coe, pow_apply_eq_iterate]
      exact Set.MapsTo.iterate hZ i hvZ
    have hrange : Module.finrank K (LinearMap.range Φ) ≤ m :=
      (Submodule.finrank_le _).trans (by simp)
    have h1 := Φ.finrank_range_add_finrank_ker
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq Z (LinearMap.ker Φ)
    have h3 := Submodule.finrank_le (Z ⊔ LinearMap.ker Φ)
    exact Submodule.eq_of_le_of_finrank_le (sup_le hCZ inf_le_left) (by omega)
  refine ⟨hu, Z ⊓ LinearMap.ker Φ, ?_, hdisj.mono_right inf_le_right, hsup, by
    rw [hsup] at h4; omega⟩
  intro x hx; rw [Submodule.mem_inf, LinearMap.mem_ker] at hx ⊢
  refine ⟨hZ x hx.1, funext fun j ↦ ?_⟩
  simp only [hΦ, LinearMap.pi_apply, LinearMap.comp_apply, Pi.zero_apply]
  rw [← mul_apply_eq_comp, ← pow_succ]
  by_cases hj : (j : ℕ) + 1 < m
  · exact congrFun hx.2 ⟨j + 1, hj⟩
  · rw [show (j : ℕ) + 1 = m by omega, hfm x hx.1, map_zero]

private theorem exists_jordanChainBasis_divRing [FiniteDimensional K V] {f : Module.End K V}
    (hf : IsNilpotent f) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (f.JordanChainBasis ι) := by
  classical
  suffices ∀ (Z : Submodule K V), (∀ x ∈ Z, f x ∈ Z) →
      ∃ (ι : Type) (_ : Finite ι), Nonempty (DivRingJordanChains f Z ι) by
    obtain ⟨ι, _, ⟨c⟩⟩ := this ⊤ fun _ _ ↦ Submodule.mem_top
    exact ⟨ι, .ofFinite ι, ⟨⟨c.len, c.head, c.len_pos, c.pow_len_apply_head,
      c.linearIndependent, c.span_eq⟩⟩⟩
  intro Z hZ
  induction hd : Module.finrank K Z using Nat.strong_induction_on generalizing Z with
  | _ d ih =>
    have hex : ∃ k, Z ≤ LinearMap.ker (f ^ k) := by
      obtain ⟨n, hn⟩ := hf; exact ⟨n, by simp [hn]⟩
    set m := Nat.find hex
    have hfm (x : V) (hx : x ∈ Z) : (f ^ m) x = 0 := Nat.find_spec hex hx
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · refine ⟨Empty, inferInstance, ⟨⟨Empty.elim, Empty.elim, fun i ↦ i.elim, fun i ↦ i.elim,
        linearIndependent_empty_type, ?_⟩⟩⟩
      rw [Set.range_eq_empty, Submodule.span_empty, eq_comm, Submodule.eq_bot_iff]
      intro x hx; simpa [h0] using hfm x hx
    obtain ⟨v, hvZ, hv⟩ : ∃ v ∈ Z, (f ^ (m - 1)) v ≠ 0 := by
      by_contra! hall
      exact Nat.find_min hex (show m - 1 < m by omega) fun x hx ↦ LinearMap.mem_ker.mpr (hall x hx)
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K V, φ ((f ^ (m - 1)) v) ≠ 0 := by
      simpa using (Module.forall_dual_apply_eq_zero_iff K _).not.mpr hv
    obtain ⟨hu, Z', hZ', hdisj, hsup, hdim⟩ := invariant_complement_divRing hZ hfm hvZ φ hφ
    obtain ⟨ι, _, ⟨c⟩⟩ := ih _ (by omega) Z' hZ' rfl
    obtain ⟨ι', _, ⟨c'⟩⟩ := exists_divRingJordanChains_sup hpos (hfm v hvZ) hu c hdisj
    exact ⟨ι', inferInstance, ⟨{ c' with span_eq := c'.span_eq.trans hsup }⟩⟩

end DivisionRingJordanChains

/-- **Nilpotent Jordan Normal Form over a Division Ring**: every nilpotent matrix
`N : Matrix (Fin n) (Fin n) D` over a division ring `D` is similar to a flattened block-diagonal
matrix `Matrix.sigmaBlockDiag r hsum (fun i ↦ Matrix.upperJordanBlock (r i) 0)` with positive
block sizes `0 < r i`. -/
theorem exists_sigmaBlockDiag_upperJordanBlock_zero_isSimilar_of_isNilpotent
    {D : Type*} [DivisionRing D] {n : ℕ} {N : Matrix (Fin n) (Fin n) D} (hN : IsNilpotent N) :
    ∃ (p : ℕ) (r : Fin p → ℕ) (hsum : ∑ i, r i = n) (_ : ∀ i, 0 < r i),
      IsSimilar N (Matrix.sigmaBlockDiag r hsum (fun i ↦ Matrix.upperJordanBlock (r i) 0)) := by
  classical
  let f : Module.End Dᵐᵒᵖ (Fin n → Dᵐᵒᵖ) := rightMulVecRingHom D n N
  have hf : IsNilpotent f := by obtain ⟨k, hk⟩ := hN; exact ⟨k, by rw [← map_pow, hk, map_zero]⟩
  obtain ⟨ι, _, ⟨c⟩⟩ := exists_jordanChainBasis_divRing hf
  let p := Fintype.card ι
  let eι : ι ≃ Fin p := Fintype.equivFin ι
  let r : Fin p → ℕ := fun i ↦ c.len (eι.symm i)
  have hr : ∀ i : Fin p, 0 < r i := fun i ↦ c.len_pos (eι.symm i)
  have hsum : ∑ i : Fin p, r i = n := by
    have hfin := c.finrank_eq_sum_len
    rw [Module.finrank_fin_fun] at hfin; rw [← eι.sum_comp]; simpa [r] using hfin.symm
  let σ : (Σ idx : ι, Fin (c.len idx)) ≃ (Σ i : Fin p, Fin (r i)) :=
    { toFun q := ⟨eι q.1, Fin.cast (by simp [r]) q.2.rev⟩
      invFun q := ⟨eι.symm q.1, q.2.rev⟩
      left_inv := fun ⟨idx, t⟩ ↦ by
        refine Sigma.ext (eι.symm_apply_apply idx)
          ((Fin.heq_ext_iff (congrArg c.len (eι.symm_apply_apply idx))).mpr ?_)
        simp only [Fin.val_rev, Fin.val_cast]
        have ht := t.2
        have hlen : r (eι idx) = c.len idx := by simp [r]
        have hlen₂ : c.len (eι.symm (eι idx)) = c.len idx :=
          congrArg c.len (eι.symm_apply_apply idx)
        omega
      right_inv := fun ⟨i, j⟩ ↦ by
        refine Sigma.ext (eι.apply_symm_apply i)
          ((Fin.heq_ext_iff (congrArg r (eι.apply_symm_apply i))).mpr ?_)
        simp only [Fin.val_cast, Fin.val_rev]
        have hj := j.2; have hlen : c.len (eι.symm i) = r i := rfl; omega }
  let b : Module.Basis (Σ i : Fin p, Fin (r i)) Dᵐᵒᵖ (Fin n → Dᵐᵒᵖ) := c.basis.reindex σ
  have hb_eq (i : Fin p) (j : Fin (r i)) :
      b ⟨i, j⟩ = c.basis ⟨eι.symm i, j.rev⟩ := by simp [b, σ]
  refine ⟨p, r, hsum, hr, ?_⟩
  refine isSimilar_sigmaBlockDiag_of_basis r hsum N
    (fun i ↦ Matrix.upperJordanBlock (r i) 0) b ?_
  intro i j
  have hf_act : rightMulVecLin N (b ⟨i, j⟩) = f (c.basis ⟨eι.symm i, j.rev⟩) :=
    congrArg f (hb_eq i j)
  rw [hf_act, c.apply_basis]
  by_cases hj0 : j.1 = 0
  · have hnot : ¬((j.rev : ℕ) + 1 < c.len (eι.symm i)) := by
      have hrev := Fin.val_rev j; have hr_eq : c.len (eι.symm i) = r i := rfl; omega
    rw [dite_eq_right_iff.mpr fun h ↦ absurd h hnot]; symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have h0 : Matrix.upperJordanBlock (r i) (0 : D) k j = 0 := by
      rw [Matrix.upperJordanBlock_apply]; split_ifs with hkj hsucc
      · rfl
      · omega
      · rfl
    rw [h0, MulOpposite.op_zero, zero_smul]
  · have hlt : (j.rev : ℕ) + 1 < c.len (eι.symm i) := by
      have hrev := Fin.val_rev j; have hj_lt := j.2
      have hr_eq : c.len (eι.symm i) = r i := rfl; omega
    split_ifs with hlt'
    · let k₀ : Fin (r i) := ⟨j.1 - 1, by omega⟩
      rw [Finset.sum_eq_single k₀]
      · have hentry : Matrix.upperJordanBlock (r i) (0 : D) k₀ j = 1 := by
          rw [Matrix.upperJordanBlock_apply]
          have hne : k₀ ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [k₀] at this; omega
          have hsucc : j.1 = k₀.1 + 1 := by dsimp [k₀]; omega
          simp [hne, hsucc]
        rw [hentry, MulOpposite.op_one, one_smul, hb_eq]
        refine congrArg (fun t ↦ c.basis ⟨eι.symm i, t⟩) (Fin.ext ?_)
        have hrev_j := Fin.val_rev j; have hrev_k := Fin.val_rev k₀
        dsimp [k₀] at hrev_k ⊢; omega
      · intro k _ hk
        have hentry : Matrix.upperJordanBlock (r i) (0 : D) k j = 0 := by
          rw [Matrix.upperJordanBlock_apply]; split_ifs with hkj hsucc
          · rfl
          · exfalso; exact hk (Fin.ext (by dsimp [k₀]; omega))
          · rfl
        rw [hentry, MulOpposite.op_zero, zero_smul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · exact absurd hlt hlt'

end NilpotentJNF

/-! ### 4. Involution normal forms over division rings -/

section Involutions

/-- **Involution Diagonalizability over a Division Ring (`char ≠ 2`)**: if `(2 : D) ≠ 0` in a
division ring `D`, then every involution `A : Matrix m m D` satisfying `A ^ 2 = 1` is
ring-diagonalizable. -/
theorem IsRingDiagonalizable.of_sq_eq_one_of_two_ne_zero {D : Type*} [DivisionRing D]
    (h2 : (2 : D) ≠ 0) {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m D}
    (hA : A ^ 2 = 1) : A.IsRingDiagonalizable := by
  let n := Fintype.card m
  let em : m ≃ Fin n := Fintype.equivFin m
  rw [← Matrix.isRingDiagonalizable_reindex_iff em]
  set A₀ : Matrix (Fin n) (Fin n) D := Matrix.reindex em em A
  have hA₀ : A₀ ^ 2 = 1 := by
    change (Matrix.reindexRingEquiv D em A) ^ 2 = 1; rw [← map_pow, hA, map_one]
  let K := Dᵐᵒᵖ
  let V := Fin n → K
  let T : V →ₗ[K] V := rightMulVecLin A₀
  have hT_sq : ∀ v : V, T (T v) = v := fun v ↦ by
    have hpow : (rightMulVecRingHom D n A₀) ^ 2 = 1 := by rw [← map_pow, hA₀, map_one]
    exact LinearMap.congr_fun hpow v
  have h2K : (2 : K) ≠ 0 := fun h ↦ h2 (by simpa using congrArg MulOpposite.unop h)
  let half : K := (2 : K)⁻¹
  let Vpos : Submodule K V := LinearMap.ker (T - LinearMap.id)
  let Vneg : Submodule K V := LinearMap.ker (T + LinearMap.id)
  have hCompl : IsCompl Vpos Vneg := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff_inf_le]; intro v ⟨hpos, hneg⟩
      change v ∈ LinearMap.ker (T - LinearMap.id) at hpos
      change v ∈ LinearMap.ker (T + LinearMap.id) at hneg
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hpos
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply] at hneg
      rw [hpos, ← two_smul K v] at hneg
      have hv0 := congrArg (half • ·) hneg
      rw [smul_zero, smul_smul, inv_mul_cancel₀ h2K, one_smul] at hv0
      rw [Submodule.mem_bot]; exact hv0
    · rw [codisjoint_iff_le_sup]; intro v _
      let vPos : V := half • (v + T v)
      let vNeg : V := half • (v - T v)
      have hvPos : vPos ∈ Vpos := by
        change vPos ∈ LinearMap.ker (T - LinearMap.id)
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
        simp only [vPos, map_smul, map_add, hT_sq, add_comm]
      have hvNeg : vNeg ∈ Vneg := by
        change vNeg ∈ LinearMap.ker (T + LinearMap.id)
        rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
        simp only [vNeg, map_smul, map_sub, hT_sq, ← smul_add, sub_add_sub_cancel', sub_self,
          smul_zero]
      have hsum : vPos + vNeg = v := by
        dsimp only [vPos, vNeg]
        rw [← smul_add, add_add_sub_cancel, ← two_smul K v, smul_smul, inv_mul_cancel₀ h2K,
          one_smul]
      rw [← hsum]; exact Submodule.add_mem_sup hvPos hvNeg
  let dPos := Module.finrank K Vpos
  let dNeg := Module.finrank K Vneg
  let bPos : Module.Basis (Fin dPos) K Vpos := Module.finBasis K Vpos
  let bNeg : Module.Basis (Fin dNeg) K Vneg := Module.finBasis K Vneg
  let eCompl : (Vpos × Vneg) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl Vpos Vneg hCompl
  let bSum : Module.Basis (Fin dPos ⊕ Fin dNeg) K V := (bPos.prod bNeg).map eCompl
  have hd_sum : dPos + dNeg = n := by
    have hcard := Module.finrank_eq_card_basis bSum
    rw [Module.finrank_fin_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hcard
    exact hcard.symm
  let eIdx : Fin dPos ⊕ Fin dNeg ≃ Fin n := finSumFinEquiv.trans (finCongr hd_sum)
  let b : Module.Basis (Fin n) K V := bSum.reindex eIdx
  let d : Fin n → D := fun j ↦ match eIdx.symm j with | Sum.inl _ => 1 | Sum.inr _ => -1
  refine Matrix.isRingDiagonalizable_iff_exists_isSimilar_diagonal.mpr ⟨d, ?_⟩
  refine isSimilar_of_basis_rightMulVecLin A₀ (Matrix.diagonal d) b ?_
  intro s
  have hTs : T (b s) = MulOpposite.op (d s) • b s := by
    simp only [b, Module.Basis.reindex_apply, d]
    rcases eIdx.symm s with i | j
    · have hmem : bSum (Sum.inl i) ∈ LinearMap.ker (T - LinearMap.id) := by
        change bSum (Sum.inl i) ∈ Vpos; simp [bSum, eCompl]
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hmem
      rw [hmem, MulOpposite.op_one, one_smul]
    · have hmem : bSum (Sum.inr j) ∈ LinearMap.ker (T + LinearMap.id) := by
        change bSum (Sum.inr j) ∈ Vneg; simp [bSum, eCompl]
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]
        at hmem
      rw [hmem, MulOpposite.op_neg, MulOpposite.op_one, neg_one_smul]
  rw [hTs, Finset.sum_eq_single s]
  · simp
  · intro r _ hrs; simp [hrs]
  · intro hs; exact absurd (Finset.mem_univ s) hs

/-- **Characteristic-`2` Involution Central Normal Form (`Fin n`)**: over any division ring `D` of
characteristic `2`, every involution `A : Matrix (Fin n) (Fin n) D` satisfying `A ^ 2 = 1` is
similar to `B.map (Subfield.center D).subtype` for a matrix `B` over the center
`Subfield.center D`. -/
theorem exists_isSimilar_mem_center_of_sq_eq_one_of_charP_two {D : Type*} [DivisionRing D]
    [CharP D 2] {n : ℕ} {A : Matrix (Fin n) (Fin n) D} (hA : A ^ 2 = 1) :
    ∃ B : Matrix (Fin n) (Fin n) (Subfield.center D),
      IsSimilar A (B.map (Subfield.center D).subtype) := by
  have hchar : ∀ x : D, x + x = 0 := fun x ↦ by
    have h2 : (2 : D) = 0 := by exact_mod_cast CharP.cast_eq_zero D 2
    calc
      x + x = x * (1 + 1) := by rw [mul_add, mul_one]
      _ = x * (2 : D) := by norm_num
      _ = 0 := by rw [h2, mul_zero]
  have hmat2 : ∀ M : Matrix (Fin n) (Fin n) D, M + M = 0 := fun M ↦
    Matrix.ext fun i j ↦ hchar (M i j)
  have hnil : IsNilpotent (A - 1) := by
    refine ⟨2, ?_⟩
    calc
      (A - 1) ^ 2 = (A - 1) * (A - 1) := sq (A - 1)
      _ = A ^ 2 - (A + A) + 1 := by
        rw [sub_mul, mul_sub, mul_one, one_mul, sub_sub, ← sq]; abel
      _ = 0 := by rw [hA, hmat2 A, sub_zero, hmat2 1]
  obtain ⟨p, r, hsum, _, ⟨P, hP⟩⟩ :=
    exists_sigmaBlockDiag_upperJordanBlock_zero_isSimilar_of_isNilpotent hnil
  let B : Matrix (Fin n) (Fin n) (Subfield.center D) :=
    Matrix.sigmaBlockDiag r hsum (fun i ↦ Matrix.upperJordanBlock (r i) 1)
  refine ⟨B, P, ?_⟩
  have hP_add : P.val * A * P.inv =
      Matrix.sigmaBlockDiag r hsum (fun i ↦ Matrix.upperJordanBlock (r i) (0 : D)) + 1 := by
    calc
      P.val * A * P.inv = P.val * ((A - 1) + 1) * P.inv := by rw [sub_add_cancel]
      _ = P.val * (A - 1) * P.inv + P.val * P.inv := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
      _ = Matrix.sigmaBlockDiag r hsum (fun i ↦ Matrix.upperJordanBlock (r i) (0 : D)) + 1 := by
        rw [hP, P.val_inv]
  rw [hP_add]
  let e : (Σ i : Fin p, Fin (r i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  have he (x : Σ i : Fin p, Fin (r i)) : e x = Fin.cast hsum (finSigmaFinEquiv x) := rfl
  refine Matrix.ext fun a b ↦ ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨i', j'⟩, rfl⟩ := e.surjective b
  dsimp only [B]
  rw [Matrix.add_apply, Matrix.map_apply, Matrix.one_apply, he ⟨i, j⟩, he ⟨i', j'⟩]
  by_cases hi : i = i'
  · subst hi
    rw [Matrix.sigmaBlockDiag_apply_same, Matrix.sigmaBlockDiag_apply_same]
    have heq_iff : (Fin.cast hsum (finSigmaFinEquiv ⟨i, j⟩) =
        Fin.cast hsum (finSigmaFinEquiv ⟨i, j'⟩)) ↔ j = j' := by
      simp [← he, e.apply_eq_iff_eq]
    rw [Matrix.upperJordanBlock_apply, Matrix.upperJordanBlock_apply]
    by_cases hjj : j = j'
    · subst hjj; simp
    · simp only [heq_iff, hjj, ↓reduceIte, add_zero]; split_ifs <;> simp
  · have hne_ab : Fin.cast hsum (finSigmaFinEquiv ⟨i, j⟩) ≠
        Fin.cast hsum (finSigmaFinEquiv ⟨i', j'⟩) := by
      rw [← he, ← he]; exact fun h ↦ hi (congrArg Sigma.fst (e.injective h))
    rw [Matrix.sigmaBlockDiag_apply_ne _ _ _ hi, Matrix.sigmaBlockDiag_apply_ne _ _ _ hi]
    simp [hne_ab]

/-- **Characteristic-`2` Involution Central Normal Form (Arbitrary Finite Index Type)**: over any
division ring `D` of characteristic `2` and finite index type `m`, every involution
`A : Matrix m m D` satisfying `A ^ 2 = 1` is similar to `B.map (Subfield.center D).subtype` for a
matrix `B : Matrix m m (Subfield.center D)`. -/
theorem exists_isSimilar_map_center_of_sq_eq_one_of_charP_two {D : Type*} [DivisionRing D]
    [CharP D 2] {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m D} (hA : A ^ 2 = 1) :
    ∃ B : Matrix m m (Subfield.center D),
      IsSimilar A (B.map (Subfield.center D).subtype) := by
  let e : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  have hAe : (Matrix.reindex e e A) ^ 2 = 1 := by
    change (Matrix.reindexRingEquiv D e A) ^ 2 = 1; rw [← map_pow, hA, map_one]
  obtain ⟨B₀, P₀, hP₀⟩ := exists_isSimilar_mem_center_of_sq_eq_one_of_charP_two hAe
  let re := Matrix.reindexRingEquiv D e.symm
  let P : (Matrix m m D)ˣ := Units.map re.toMonoidHom P₀
  refine ⟨Matrix.reindex e.symm e.symm B₀, P, ?_⟩
  have h1 := congrArg re hP₀
  rw [map_mul, map_mul] at h1
  refine Eq.trans ?_ (h1.trans ?_)
  · congr 2; change A = Matrix.reindex e.symm e.symm (Matrix.reindex e e A); simp
  · refine Matrix.ext fun i j ↦ ?_; simp [re]

end Involutions

/-! ### 5. Concrete non-central quaternion normal-form witnesses -/

section Witnesses

/-- Over `ℍ[ℚ]`, the non-central nilpotent matrix `Matrix.single (0 : Fin 2) 1 ⟨0, 1, 0, 0⟩` is
similar to `Matrix.upperJordanBlock 2 0`. -/
theorem exists_isSimilar_upperJordanBlock_fin2_quaternion :
    IsSimilar (Matrix.single (0 : Fin 2) 1 (⟨0, 1, 0, 0⟩ : ℍ[ℚ]))
      (Matrix.upperJordanBlock 2 (0 : ℍ[ℚ])) := by
  let qi : ℍ[ℚ] := ⟨0, 1, 0, 0⟩
  have hqi_sq : qi * qi = -1 := by ext <;> simp [qi]
  let Pval : Matrix (Fin 2) (Fin 2) ℍ[ℚ] := Matrix.diagonal (fun k ↦ if k = 0 then 1 else qi)
  let Pinv : Matrix (Fin 2) (Fin 2) ℍ[ℚ] := Matrix.diagonal (fun k ↦ if k = 0 then 1 else -qi)
  have hvi : Pval * Pinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun k : Fin 2 ↦
        (if k = 0 then (1 : ℍ[ℚ]) else qi) * (if k = 0 then 1 else -qi)) = 1 := by
      funext k; fin_cases k <;> simp [hqi_sq]
    rw [h1]; exact Matrix.diagonal_one
  have hiv : Pinv * Pval = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun k : Fin 2 ↦
        (if k = 0 then (1 : ℍ[ℚ]) else -qi) * (if k = 0 then 1 else qi)) = 1 := by
      funext k; fin_cases k <;> simp [hqi_sq]
    rw [h1]; exact Matrix.diagonal_one
  refine ⟨⟨Pval, Pinv, hvi, hiv⟩, ?_⟩
  change Pval * Matrix.single 0 1 qi * Pinv = Matrix.upperJordanBlock 2 0
  refine Matrix.ext fun r c ↦ ?_
  fin_cases r <;> fin_cases c <;>
    simp [Pval, Pinv, Matrix.mul_apply, Fin.sum_univ_two, hqi_sq, Matrix.upperJordanBlock_apply]

/-- Over `ℍ[ℚ]`, the non-central skew-Hermitian involution `[[0, i], [-i, 0]]` satisfies `A ^ 2 = 1`
and is ring-diagonalizable. -/
theorem isRingDiagonalizable_quaternion_involution_fin2 :
    (Matrix.of fun r c : Fin 2 ↦
      if r = c then (0 : ℍ[ℚ])
      else if r = 0 then ⟨0, 1, 0, 0⟩ else -⟨0, 1, 0, 0⟩).IsRingDiagonalizable := by
  let qi : ℍ[ℚ] := ⟨0, 1, 0, 0⟩
  have hqi_sq : qi * qi = -1 := by ext <;> simp [qi]
  have h2 : (2 : ℍ[ℚ]) ≠ 0 := by
    intro h
    rw [← one_add_one_eq_two] at h
    have hre := congrArg QuaternionAlgebra.re h
    simp at hre
  refine IsRingDiagonalizable.of_sq_eq_one_of_two_ne_zero h2 ?_
  refine Matrix.ext fun r c ↦ ?_
  fin_cases r <;> fin_cases c <;>
    (ext <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two, qi, hqi_sq])

end Witnesses

end Matrix
