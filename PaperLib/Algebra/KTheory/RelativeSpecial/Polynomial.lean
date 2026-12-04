/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.Determinant.LocalEuclidean

import PaperLib.RingTheory.UnimodularRow.BassStableRange

/-!
# Algebraic `K₁` and `SK₁` of Univariate Polynomial Rings over Principal Ideal Domains

For an associative unital ring `R`, a principal ideal domain `D`, and a Euclidean domain `E`, this
module establishes Higman linearization, nilpotent upper-triangularization over `D`, the
Bass–Heller–Swan / Grothendieck invariance theorem `K₁(D) ≃* K₁(D[X])` and `SK₁(D) ≃* SK₁(D[X])`,
vanishing `SK₁(ℤ[X]) = 1`, and sharpness over the non-reduced ring `ZMod 4`:

1. **Higman linearization and nilpotency over arbitrary associative rings `R`**:
   * Every class in `K₁(R[X])` is represented by a linear matrix pencil `L₀ + L₁ X`
     (`TauCeti.AlgebraicK1.exists_linear_polynomial_eq_mk`), and hence decomposes as
     `K₁(C)([u₀]) * [1 + A X]` (`TauCeti.AlgebraicK1.higman_linearization`).
   * Invertibility of `1 + A X` in `Mₙ(R[X])` forces `A` to be nilpotent
     (`TauCeti.isNilpotent_of_gl_one_add_map_C_mul_X`).
2. **Strictly upper-triangular unipotents and nilpotent conjugation over PIDs**:
   * Over any associative ring `S`, every matrix `1 + T` with `T` strictly upper triangular lies in
     `elementarySubgroup (Fin N) S` (`TauCeti.mem_elementarySubgroup_of_one_add_strictUpper`).
   * Over any principal ideal domain `D`, every nilpotent matrix `A : Matrix (Fin N) (Fin N) D` is
     `GL (Fin N) D`-conjugate to a strictly upper-triangular matrix
     (`TauCeti.exists_gl_conj_strictUpper_of_isNilpotent`), so `[1 + A X] = 1` in `K₁(D[X])`
     (`TauCeti.AlgebraicK1.mk_one_add_map_C_mul_X_eq_one_of_isPID`).
3. **`K₁`-invariance for PID polynomial rings, `SK₁(ℤ[X]) = 1`, and non-reduced sharpness**:
   * Canonical group isomorphisms `TauCeti.AlgebraicK1.polynomialEquivOfPID : K₁(D) ≃* K₁(D[X])`
     and `TauCeti.SpecialK1.polynomialEquivOfPID : SK₁(D) ≃* SK₁(D[X])`.
   * Vanishing `SK₁(E[X]) = 1` for Euclidean domains `E`, `SK₁(ℤ[X]) = 1`
     (`TauCeti.subsingleton_specialK1_polynomial_int`), and `K₁(ℤ[X]) ≃* ℤˣ`
     (`TauCeti.AlgebraicK1.detEquivPolynomialInt`).
   * Non-reduced sharpness over `ZMod 4`: the unit `1 + 2 X ∈ (ZMod 4)[X]ˣ` witnesses that
     `AlgebraicK1.map Polynomial.C` fails surjectivity
     (`TauCeti.not_surjective_algebraicK1_map_polynomialC_zmodFour`).

## Main declarations

* `TauCeti.AlgebraicK1.exists_linear_polynomial_eq_mk`,
  `TauCeti.AlgebraicK1.higman_linearization`,
  `TauCeti.isNilpotent_of_gl_one_add_map_C_mul_X`.
* `TauCeti.mem_elementarySubgroup_of_one_add_strictUpper`,
  `TauCeti.exists_gl_conj_strictUpper_of_isNilpotent`,
  `TauCeti.AlgebraicK1.mk_one_add_map_C_mul_X_eq_one_of_isPID`.
* `TauCeti.AlgebraicK1.polynomialEquivOfPID`, `TauCeti.AlgebraicK1.map_polynomialC_bijective`,
  `TauCeti.SpecialK1.polynomialEquivOfPID`,
  `TauCeti.instSubsingletonSpecialK1PolynomialOfEuclideanDomain`,
  `TauCeti.subsingleton_specialK1_polynomial_int`, `TauCeti.AlgebraicK1.detEquivPolynomialInt`,
  `TauCeti.zmodFourPolynomialUnit`,
  `TauCeti.not_surjective_algebraicK1_map_polynomialC_zmodFour`.
-/

public section

noncomputable section

open Matrix
open PaperLib.Algebra.KTheory (SpecialK1 mem_specialK1_iff)

namespace TauCeti

/-! ## 1. Higman linearization and nilpotency over associative rings -/

section HigmanLinearization

private lemma matrix_map_C_mul_map_C_mul_X {k m n : ℕ} {R : Type*} [Ring R]
    (A : Matrix (Fin k) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) :
    A.map Polynomial.C * B.map (fun a ↦ Polynomial.C a * Polynomial.X) =
      (A * B).map (fun a ↦ Polynomial.C a * Polynomial.X) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, mul_assoc]

private lemma matrix_map_C_mul_map_C_mul_X_mul_map_C {n : ℕ} {R : Type*} [Ring R]
    (P A Q : Matrix (Fin n) (Fin n) R) :
    P.map Polynomial.C * A.map (fun a ↦ Polynomial.C a * Polynomial.X) * Q.map Polynomial.C =
      (P * A * Q).map (fun a ↦ Polynomial.C a * Polynomial.X) := by
  rw [matrix_map_C_mul_map_C_mul_X]
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  calc (Polynomial.C ((P * A) i l) * Polynomial.X) * Polynomial.C (Q l j)
      = Polynomial.C ((P * A) i l) * (Polynomial.X * Polynomial.C (Q l j)) := mul_assoc _ _ _
    _ = Polynomial.C ((P * A) i l) * (Polynomial.C (Q l j) * Polynomial.X) := by
        rw [Polynomial.X_mul_C]
    _ = Polynomial.C ((P * A) i l * Q l j) * Polynomial.X := by
        rw [← mul_assoc, ← map_mul]

private lemma higman_deg_step {R : Type*} [Ring R] {n m : ℕ}
    (u : GL (Fin n) (Polynomial R))
    (hu : ∀ i j, ((u : Matrix (Fin n) (Fin n) (Polynomial R)) i j).natDegree ≤ m + 2) :
    ∃ u' : GL (Fin (n + n)) (Polynomial R),
      AlgebraicK1.mk (Polynomial R) (n + n) u' = AlgebraicK1.mk (Polynomial R) n u ∧
        ∀ i j, ((u' : Matrix (Fin (n + n)) (Fin (n + n)) (Polynomial R)) i j).natDegree ≤
          m + 1 := by
  let U : Matrix (Fin n) (Fin n) (Polynomial R) := u
  let Md : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ (U i j).coeff (m + 2)
  let Y : Matrix (Fin n) (Fin n) (Polynomial R) :=
    Md.map fun a ↦ Polynomial.C a * Polynomial.X ^ (m + 1)
  let Z : Matrix (Fin n) (Fin n) (Polynomial R) :=
    -((Polynomial.X : Polynomial R) • (1 : Matrix (Fin n) (Fin n) (Polynomial R)))
  let G : GL (Fin n ⊕ Fin n) (Polynomial R) :=
    Matrix.upperBlockGL Y * fromBlocksGL (u, (1 : GL (Fin n) (Polynomial R))) *
      Matrix.lowerBlockGL Z
  let u' : GL (Fin (n + n)) (Polynomial R) := finSumFinEquiv.reindexGL (Polynomial R) G
  refine ⟨u', ?_, ?_⟩
  · have hY : finSumFinEquiv.reindexGL (Polynomial R) (Matrix.upperBlockGL Y) ∈
        elementarySubgroup (Fin (n + n)) (Polynomial R) := by
      rw [← Equiv.map_reindexGL_elementarySubgroup (A := Polynomial R) finSumFinEquiv]
      exact ⟨_, Matrix.upperBlockGL_mem_elementarySubgroup Y, rfl⟩
    have hZ : finSumFinEquiv.reindexGL (Polynomial R) (Matrix.lowerBlockGL Z) ∈
        elementarySubgroup (Fin (n + n)) (Polynomial R) := by
      rw [← Equiv.map_reindexGL_elementarySubgroup (A := Polynomial R) finSumFinEquiv]
      exact ⟨_, Matrix.lowerBlockGL_mem_elementarySubgroup Z, rfl⟩
    have hMid :
        finSumFinEquiv.reindexGL (Polynomial R)
            (fromBlocksGL (u, (1 : GL (Fin n) (Polynomial R)))) =
          stabilizeGL (Polynomial R) (Nat.le_add_right n n) u :=
      (stabilizeGL_eq_reindexGL_fromBlocksGL n n u).symm
    change AlgebraicK1.mk (Polynomial R) (n + n) (finSumFinEquiv.reindexGL (Polynomial R) G) =
      AlgebraicK1.mk (Polynomial R) n u
    rw [show G = Matrix.upperBlockGL Y * fromBlocksGL (u, (1 : GL (Fin n) (Polynomial R))) *
        Matrix.lowerBlockGL Z from rfl,
      map_mul, map_mul, map_mul, map_mul, hMid,
      AlgebraicK1.mk_eq_one_of_mem_elementarySubgroup hY,
      AlgebraicK1.mk_eq_one_of_mem_elementarySubgroup hZ,
      AlgebraicK1.mk_stabilizeGL, one_mul, mul_one]
  · have hG : (G : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Polynomial R)) =
        fromBlocks (U + Y * Z) Y Z 1 := by
      simp only [G, Units.val_mul, Matrix.coe_upperBlockGL, coe_fromBlocksGL,
        Matrix.coe_lowerBlockGL, Units.val_one, Matrix.fromBlocks_multiply]
      simp [U]
    have hYZ : ∀ i j : Fin n,
        (U + Y * Z) i j = U i j - Polynomial.C (Md i j) * Polynomial.X ^ (m + 2) := by
      intro i j
      rw [Matrix.add_apply, Matrix.mul_apply]
      have hsum : ∑ k : Fin n, Y i k * Z k j =
          -(Polynomial.C (Md i j) * Polynomial.X ^ (m + 2)) := by
        have hterm : ∀ k : Fin n, Y i k * Z k j =
            if k = j then -(Polynomial.C (Md i j) * Polynomial.X ^ (m + 2)) else 0 := by
          intro k
          by_cases hkj : k = j
          · subst hkj
            simp [Y, Z, Md, pow_succ, mul_assoc]
          · simp [Z, hkj]
        simp [hterm]
      rw [hsum, sub_eq_add_neg]
    have hdeg_tl : ∀ i j : Fin n, ((U + Y * Z) i j).natDegree ≤ m + 1 := by
      intro i j
      rw [hYZ i j, Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow]
      by_cases hNm : N = m + 2
      · subst hNm
        simp [Md]
      · have hgt : m + 2 < N := by omega
        have hU0 : (U i j).coeff N = 0 :=
          (Polynomial.natDegree_le_iff_coeff_eq_zero.mp (hu i j)) N hgt
        simp [hU0, hNm]
    have hdeg_Y : ∀ i j : Fin n, (Y i j).natDegree ≤ m + 1 := by
      intro i j
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      simp [Y, show N ≠ m + 1 by omega]
    have hdeg_Z : ∀ i j : Fin n, (Z i j).natDegree ≤ m + 1 := by
      intro i j
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      by_cases hij : i = j
      · subst hij
        simp [Z, Polynomial.coeff_X, show (1 : ℕ) ≠ N by omega]
      · simp [Z, hij]
    have hdeg_one : ∀ i j : Fin n, ((1 : Matrix (Fin n) (Fin n) (Polynomial R)) i j).natDegree ≤
        m + 1 := by
      intro i j
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      by_cases hij : i = j
      · subst hij
        simp [Polynomial.coeff_one, show N ≠ 0 by omega]
      · simp [hij]
    intro a b
    dsimp only [u']
    rw [Equiv.coe_reindexGL, Matrix.submatrix_apply, hG]
    rcases finSumFinEquiv.symm a with i | i <;> rcases finSumFinEquiv.symm b with j | j
    · exact hdeg_tl i j
    · exact hdeg_Y i j
    · exact hdeg_Z i j
    · exact hdeg_one i j

private lemma higman_deg_reduce {R : Type*} [Ring R] :
    ∀ (d n : ℕ) (u : GL (Fin n) (Polynomial R)),
      (∀ i j, ((u : Matrix (Fin n) (Fin n) (Polynomial R)) i j).natDegree ≤ d) →
      ∃ (N : ℕ) (v : GL (Fin N) (Polynomial R)),
        AlgebraicK1.mk (Polynomial R) N v = AlgebraicK1.mk (Polynomial R) n u ∧
          ∀ i j, ((v : Matrix (Fin N) (Fin N) (Polynomial R)) i j).natDegree ≤ 1
  | 0, n, u, hu => ⟨n, u, rfl, fun i j ↦ (hu i j).trans (Nat.zero_le 1)⟩
  | 1, n, u, hu => ⟨n, u, rfl, hu⟩
  | m + 2, n, u, hu => by
    obtain ⟨u', hu'k, hu'd⟩ := higman_deg_step u hu
    obtain ⟨N, v, hvk, hvd⟩ := higman_deg_reduce (m + 1) (n + n) u' hu'd
    exact ⟨N, v, hvk.trans hu'k, hvd⟩

private lemma eq_C_add_C_mul_X_of_natDegree_le_one {R : Type*} [Ring R] {p : Polynomial R}
    (hp : p.natDegree ≤ 1) :
    p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
  ext k
  rcases k with _ | _ | k
  · simp
  · simp
  · rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    have h0 : p.coeff (k + 2) = 0 :=
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mp hp) (k + 2) (by omega)
    simp [h0]

/-- **Higman linearization (matrix pencil form)**: over any associative unital ring `R`, every
class in `K₁(R[X])` is represented by an invertible linear matrix pencil `L₀ + L₁ X`. -/
theorem AlgebraicK1.exists_linear_polynomial_eq_mk (R : Type*) [Ring R] (n : ℕ)
    (u : GL (Fin n) (Polynomial R)) :
    ∃ (N : ℕ) (v : GL (Fin N) (Polynomial R)) (L₀ L₁ : Matrix (Fin N) (Fin N) R),
      (v : Matrix (Fin N) (Fin N) (Polynomial R)) =
        L₀.map Polynomial.C + L₁.map (fun a ↦ Polynomial.C a * Polynomial.X) ∧
      AlgebraicK1.mk (Polynomial R) n u = AlgebraicK1.mk (Polynomial R) N v := by
  classical
  let d : ℕ :=
    Finset.univ.sup fun p : Fin n × Fin n ↦
      ((u : Matrix (Fin n) (Fin n) (Polynomial R)) p.1 p.2).natDegree
  have hd : ∀ i j, ((u : Matrix (Fin n) (Fin n) (Polynomial R)) i j).natDegree ≤ d := fun i j ↦
    Finset.le_sup (f := fun p : Fin n × Fin n ↦
      ((u : Matrix (Fin n) (Fin n) (Polynomial R)) p.1 p.2).natDegree) (Finset.mem_univ (i, j))
  obtain ⟨N, v, hvk, hvd⟩ := higman_deg_reduce d n u hd
  let L₀ : Matrix (Fin N) (Fin N) R :=
    Matrix.of fun i j ↦ ((v : Matrix (Fin N) (Fin N) (Polynomial R)) i j).coeff 0
  let L₁ : Matrix (Fin N) (Fin N) R :=
    Matrix.of fun i j ↦ ((v : Matrix (Fin N) (Fin N) (Polynomial R)) i j).coeff 1
  refine ⟨N, v, L₀, L₁, ?_, hvk.symm⟩
  refine Matrix.ext fun i j ↦ ?_
  exact eq_C_add_C_mul_X_of_natDegree_le_one (hvd i j)

/-- **Higman linearization (normalized unipotent form)**: over any associative unital ring `R`,
every class `[u] ∈ K₁(R[X])` factors as `K₁(C)([u₀]) * [1 + A X]` for some `N : ℕ`,
`u₀ ∈ GLₙ(R)`, and `A ∈ Mₙ(R)` with `1 + A X ∈ GLₙ(R[X])`. -/
theorem AlgebraicK1.higman_linearization (R : Type*) [Ring R] (n : ℕ)
    (u : GL (Fin n) (Polynomial R)) :
    ∃ (N : ℕ) (u₀ : GL (Fin N) R) (A : Matrix (Fin N) (Fin N) R)
        (w : GL (Fin N) (Polynomial R)),
      (w : Matrix (Fin N) (Fin N) (Polynomial R)) =
        1 + A.map (fun a ↦ Polynomial.C a * Polynomial.X) ∧
      AlgebraicK1.mk (Polynomial R) n u =
        AlgebraicK1.map Polynomial.C (AlgebraicK1.mk R N u₀) *
          AlgebraicK1.mk (Polynomial R) N w := by
  obtain ⟨N, v, L₀, L₁, hv, hmk⟩ := AlgebraicK1.exists_linear_polynomial_eq_mk R n u
  let u₀ : GL (Fin N) R :=
    Units.map ((Polynomial.constantCoeff : Polynomial R →+* R).mapMatrix (m := Fin N)).toMonoidHom
      v
  let u₀C : GL (Fin N) (Polynomial R) :=
    Units.map ((Polynomial.C : R →+* Polynomial R).mapMatrix (m := Fin N)).toMonoidHom u₀
  let A : Matrix (Fin N) (Fin N) R := (↑u₀⁻¹ : Matrix (Fin N) (Fin N) R) * L₁
  let w : GL (Fin N) (Polynomial R) := u₀C⁻¹ * v
  have hu₀_val : (u₀ : Matrix (Fin N) (Fin N) R) = L₀ := by
    refine Matrix.ext fun i j ↦ ?_
    have hij := congrFun (congrFun hv i) j
    simp only [Matrix.add_apply, Matrix.map_apply] at hij
    change Polynomial.constantCoeff ((v : Matrix (Fin N) (Fin N) (Polynomial R)) i j) = L₀ i j
    rw [hij]
    simp [Polynomial.constantCoeff_apply]
  have hu₀C_val : (u₀C : Matrix (Fin N) (Fin N) (Polynomial R)) = L₀.map Polynomial.C := by
    refine Matrix.ext fun i j ↦ ?_
    change Polynomial.C ((u₀ : Matrix (Fin N) (Fin N) R) i j) = Polynomial.C (L₀ i j)
    rw [hu₀_val]
  have hu₀C_inv_val :
      ((↑u₀C⁻¹ : GL (Fin N) (Polynomial R)) : Matrix (Fin N) (Fin N) (Polynomial R)) =
        (↑u₀⁻¹ : Matrix (Fin N) (Fin N) R).map Polynomial.C := by
    refine Matrix.ext fun i j ↦ ?_
    rfl
  refine ⟨N, u₀, A, w, ?_, ?_⟩
  · change ((u₀C⁻¹ : GL (Fin N) (Polynomial R)) : Matrix (Fin N) (Fin N) (Polynomial R)) *
        (v : Matrix (Fin N) (Fin N) (Polynomial R)) =
      1 + A.map (fun a ↦ Polynomial.C a * Polynomial.X)
    rw [hv, Matrix.mul_add, hu₀C_inv_val]
    have hleft : (↑u₀⁻¹ : Matrix (Fin N) (Fin N) R).map Polynomial.C * L₀.map Polynomial.C = 1 := by
      rw [← hu₀_val]
      have hid : (↑u₀⁻¹ : Matrix (Fin N) (Fin N) R) * (u₀ : Matrix (Fin N) (Fin N) R) = 1 :=
        u₀.inv_mul
      have hmap := congrArg ((Polynomial.C : R →+* Polynomial R).mapMatrix (m := Fin N)) hid
      simpa only [RingHom.mapMatrix_apply, map_mul, map_one] using hmap
    rw [hleft, matrix_map_C_mul_map_C_mul_X]
  · rw [hmk, AlgebraicK1.map_mk, RingHom.toMonoidHom_eq_coe, ← map_mul]
    congr 1
    simp [w, u₀C]

/-- **Nilpotency of linear unipotent denominators**: over any associative unital ring `R`, if
`1 + A X` is invertible in `M_N(R[X])` (presented as `w : GL (Fin N) (Polynomial R)`), then `A`
is nilpotent (`IsNilpotent A`). -/
theorem isNilpotent_of_gl_one_add_map_C_mul_X (R : Type*) [Ring R] (N : ℕ)
    (A : Matrix (Fin N) (Fin N) R) (w : GL (Fin N) (Polynomial R))
    (hw : (w : Matrix (Fin N) (Fin N) (Polynomial R)) =
      1 + A.map (fun a ↦ Polynomial.C a * Polynomial.X)) :
    IsNilpotent A := by
  classical
  let B : Matrix (Fin N) (Fin N) (Polynomial R) := (↑w⁻¹ : Matrix (Fin N) (Fin N) (Polynomial R))
  let Bcoeff : ℕ → Matrix (Fin N) (Fin N) R := fun r ↦ Matrix.of fun i j ↦ (B i j).coeff r
  have hmul : B + A.map (fun a ↦ Polynomial.C a * Polynomial.X) * B = 1 := by
    have h1 : (w : Matrix (Fin N) (Fin N) (Polynomial R)) * B = 1 := w.mul_inv
    rwa [hw, Matrix.add_mul, Matrix.one_mul] at h1
  have h0 : Bcoeff 0 = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    have hij := congrArg (fun p : Polynomial R ↦ p.coeff 0) (congrFun (congrFun hmul i) j)
    let AXB : Matrix (Fin N) (Fin N) (Polynomial R) :=
      A.map (fun a ↦ Polynomial.C a * Polynomial.X) * B
    have hzero : (AXB i j).coeff 0 = 0 := by
      dsimp only [AXB]
      rw [Matrix.mul_apply, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [mul_assoc]
    have h1 : ((1 : Matrix (Fin N) (Fin N) (Polynomial R)) i j).coeff 0 =
        (1 : Matrix (Fin N) (Fin N) R) i j := by
      by_cases hij' : i = j <;> simp [Matrix.one_apply, hij']
    simp only [Matrix.add_apply, Polynomial.coeff_add] at hij
    change (B i j).coeff 0 + (AXB i j).coeff 0 =
      ((1 : Matrix (Fin N) (Fin N) (Polynomial R)) i j).coeff 0 at hij
    rw [hzero, add_zero, h1] at hij
    exact hij
  have hsucc : ∀ r : ℕ, Bcoeff (r + 1) = (-A) * Bcoeff r := by
    intro r
    refine Matrix.ext fun i j ↦ ?_
    have hij := congrArg (fun p : Polynomial R ↦ p.coeff (r + 1)) (congrFun (congrFun hmul i) j)
    let AXB : Matrix (Fin N) (Fin N) (Polynomial R) :=
      A.map (fun a ↦ Polynomial.C a * Polynomial.X) * B
    have hprod : (AXB i j).coeff (r + 1) = (A * Bcoeff r) i j := by
      dsimp only [AXB]
      rw [Matrix.mul_apply, Matrix.mul_apply, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.map_apply, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      rfl
    have h1 : ((1 : Matrix (Fin N) (Fin N) (Polynomial R)) i j).coeff (r + 1) = 0 := by
      by_cases hij' : i = j <;> simp [Matrix.one_apply, hij', Polynomial.coeff_one]
    simp only [Matrix.add_apply, Polynomial.coeff_add] at hij
    change (B i j).coeff (r + 1) + (AXB i j).coeff (r + 1) =
      ((1 : Matrix (Fin N) (Fin N) (Polynomial R)) i j).coeff (r + 1) at hij
    rw [hprod, h1] at hij
    have hneg : Bcoeff (r + 1) i j = -(A * Bcoeff r) i j := eq_neg_of_add_eq_zero_left hij
    simpa [Matrix.neg_mul] using hneg
  have hpow : ∀ r : ℕ, Bcoeff r = (-A) ^ r := by
    intro r
    induction r with
    | zero => simpa using h0
    | succ r ih => rw [hsucc r, ih, pow_succ']
  let m : ℕ := Finset.univ.sup fun p : Fin N × Fin N ↦ (B p.1 p.2).natDegree
  have hm : Bcoeff (m + 1) = 0 := by
    ext i j
    have hle : (B i j).natDegree ≤ m :=
      Finset.le_sup (f := fun p : Fin N × Fin N ↦ (B p.1 p.2).natDegree) (Finset.mem_univ (i, j))
    exact (Polynomial.natDegree_le_iff_coeff_eq_zero.mp hle) (m + 1) (by omega)
  have hnegpow : (-A) ^ (m + 1) = 0 := by
    rw [← hpow (m + 1), hm]
  refine ⟨m + 1, ?_⟩
  rw [neg_pow] at hnegpow
  rcases neg_one_pow_eq_or (Matrix (Fin N) (Fin N) R) (m + 1) with hpos | hneg
  · simpa [hpos] using hnegpow
  · simpa [hneg] using hnegpow

end HigmanLinearization

/-! ## 2. Strictly upper-triangular unipotents and nilpotent conjugation over PIDs -/

section StrictlyUpperAndNilpotentPID

private lemma strictUpper_column_elim {S : Type*} [Ring S] {N : ℕ} :
    ∀ (k : ℕ) (c : ℕ), c < N → N - c = k →
      ∀ (T : Matrix (Fin N) (Fin N) S),
        (∀ i j : Fin N, j ≤ i → T i j = 0) →
        (∀ i j : Fin N, (j : ℕ) < c → T i j = 0) →
        ∃ E ∈ elementarySubgroup (Fin N) S, (E : Matrix (Fin N) (Fin N) S) = 1 + T
  | 0, c, hc, hk, _, _, _ => by omega
  | k + 1, c, hc, hk, T, hT, hcols => by
    let j₀ : Fin N := ⟨c, hc⟩
    have hinner : ∀ (r : ℕ) (hr : r ≤ c) (T' : Matrix (Fin N) (Fin N) S),
        (∀ i j : Fin N, j ≤ i → T' i j = 0) →
        (∀ i j : Fin N, (j : ℕ) < c → T' i j = 0) →
        (∀ i : Fin N, (i : ℕ) < r → T' i j₀ = 0) →
        ∃ E ∈ elementarySubgroup (Fin N) S, (E : Matrix (Fin N) (Fin N) S) = 1 + T' := by
      intro r hr T' hT' hcols' hcolc'
      have hrec : ∀ (d : ℕ) (r : ℕ) (hr : r ≤ c) (hd : c - r = d)
          (T' : Matrix (Fin N) (Fin N) S),
          (∀ i j : Fin N, j ≤ i → T' i j = 0) →
          (∀ i j : Fin N, (j : ℕ) < c → T' i j = 0) →
          (∀ i : Fin N, (i : ℕ) < r → T' i j₀ = 0) →
          ∃ E ∈ elementarySubgroup (Fin N) S, (E : Matrix (Fin N) (Fin N) S) = 1 + T' := by
        intro d
        induction d with
        | zero =>
          intro r hr hd T' hT' hcols' hcolc'
          have hrc : r = c := by omega
          subst hrc
          have hcols_succ : ∀ i j : Fin N, (j : ℕ) < r + 1 → T' i j = 0 := by
            intro i j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
            · exact hcols' i j hlt
            · have hjj₀ : j = j₀ := Fin.ext heq
              subst hjj₀
              by_cases hir : (i : ℕ) < r
              · exact hcolc' i hir
              · exact hT' i j₀ (Fin.mk_le_mk.mpr (by omega))
          by_cases hnext : r + 1 < N
          · exact strictUpper_column_elim k (r + 1) hnext (by omega) T' hT' hcols_succ
          · have hT0 : T' = 0 := by
              ext i j
              exact hcols_succ i j (by omega)
            refine ⟨1, one_mem _, ?_⟩
            simp [hT0]
        | succ d ih =>
          intro r hr hd T' hT' hcols' hcolc'
          have hrlt : r < c := by omega
          let i₀ : Fin N := ⟨r, hrlt.trans hc⟩
          have hi₀j₀ : i₀ ≠ j₀ := Fin.ne_of_val_ne (by simp [i₀, j₀]; omega)
          let T'' : Matrix (Fin N) (Fin N) S := T' + Matrix.single i₀ j₀ (-T' i₀ j₀)
          have hT'' : ∀ i j : Fin N, j ≤ i → T'' i j = 0 := by
            intro i j hij
            dsimp only [T'']
            rw [Matrix.add_apply]
            have h1 : T' i j = 0 := hT' i j hij
            have h2 : Matrix.single i₀ j₀ (-T' i₀ j₀) i j = 0 := by
              by_cases h : i₀ = i ∧ j₀ = j
              · exfalso
                rcases h with ⟨rfl, rfl⟩
                have hcr : c ≤ r := hij
                omega
              · simp [h]
            rw [h1, h2, add_zero]
          have hcols'' : ∀ i j : Fin N, (j : ℕ) < c → T'' i j = 0 := by
            intro i j hj
            dsimp only [T'']
            rw [Matrix.add_apply, hcols' i j hj, zero_add]
            have hnj : j₀ ≠ j := Fin.ne_of_val_ne (by simp [j₀]; omega)
            rw [Matrix.single_apply_of_col_ne _ _ hnj]
          have hcolc'' : ∀ i : Fin N, (i : ℕ) < r + 1 → T'' i j₀ = 0 := by
            intro i hi
            dsimp only [T'']
            rw [Matrix.add_apply]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
            · have hni : i ≠ i₀ := Fin.ne_of_val_ne (by simp [i₀]; omega)
              rw [hcolc' i hlt, Matrix.single_apply_of_row_ne hni.symm, add_zero]
            · have hii₀ : i = i₀ := Fin.ext heq
              subst hii₀
              simp
          obtain ⟨E'', hE'', hE''_eq⟩ :=
            ih (r + 1) (by omega) (by omega) T'' hT'' hcols'' hcolc''
          refine ⟨E'' * transvectionUnit hi₀j₀ (T' i₀ j₀),
            mul_mem hE'' (transvectionUnit_mem_elementarySubgroup hi₀j₀ (T' i₀ j₀)), ?_⟩
          rw [Units.val_mul, hE''_eq, coe_transvectionUnit_eq_one_add_single, Matrix.mul_add,
            Matrix.mul_one, Matrix.add_mul, Matrix.one_mul]
          have hzero : T'' * Matrix.single i₀ j₀ (T' i₀ j₀) = 0 := by
            ext p q
            rw [Matrix.mul_apply, Matrix.zero_apply]
            refine Finset.sum_eq_zero fun t _ ↦ ?_
            by_cases hti₀ : t = i₀
            · subst hti₀
              rw [hcols'' p i₀ (by simp [i₀, hrlt]), zero_mul]
            · rw [Matrix.single_apply_of_row_ne (Ne.symm hti₀), mul_zero]
          rw [hzero, add_zero]
          dsimp only [T'']
          rw [add_assoc (1 : Matrix (Fin N) (Fin N) S), add_assoc T', ← Matrix.single_add,
            neg_add_cancel, Matrix.single_zero, add_zero]
      exact hrec (c - r) r hr rfl T' hT' hcols' hcolc'
    exact hinner 0 (Nat.zero_le c) T hT hcols (fun i hi ↦ absurd hi (Nat.not_lt_zero _))

/-- Over any associative unital ring `S`, every invertible matrix of the form `1 + T` with `T`
strictly upper triangular belongs to `elementarySubgroup (Fin N) S`. -/
theorem mem_elementarySubgroup_of_one_add_strictUpper (S : Type*) [Ring S] {N : ℕ}
    {T : Matrix (Fin N) (Fin N) S} (hT : ∀ i j : Fin N, j ≤ i → T i j = 0)
    {u : GL (Fin N) S} (hu : (u : Matrix (Fin N) (Fin N) S) = 1 + T) :
    u ∈ elementarySubgroup (Fin N) S := by
  by_cases hN : 0 < N
  · obtain ⟨E, hE, hEeq⟩ :=
      strictUpper_column_elim N 0 hN (Nat.sub_zero N) T hT
        (fun _ _ h ↦ absurd h (Nat.not_lt_zero _))
    have huE : u = E := Units.ext (hu.trans hEeq.symm)
    rwa [huE]
  · have hN0 : N = 0 := Nat.eq_zero_of_not_pos hN
    subst hN0
    have hu1 : u = 1 := Units.ext (Matrix.ext fun i ↦ Fin.elim0 i)
    rw [hu1]
    exact one_mem _

private lemma exists_unimodular_annihilated_of_isNilpotent {D : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) D}
    (hA : IsNilpotent A) :
    ∃ u : Fin (m + 1) → D, Module.IsUnimodular D u ∧ A *ᵥ u = 0 := by
  classical
  have hk_ex : ∃ k : ℕ, A ^ k = 0 := hA
  let k : ℕ := Nat.find hk_ex
  have hk0 : A ^ k = 0 := Nat.find_spec hk_ex
  have hk_pos : 0 < k := by
    refine Nat.pos_of_ne_zero fun h ↦ ?_
    have hk0' := hk0
    simp [h] at hk0'
  obtain ⟨l, hl⟩ : ∃ l, k = l + 1 := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  have hl_ne : A ^ l ≠ 0 := Nat.find_min hk_ex (by omega)
  have hex_nz : ∃ i₀ j₀ : Fin (m + 1), (A ^ l) i₀ j₀ ≠ 0 := by
    by_contra! h
    exact hl_ne (Matrix.ext h)
  obtain ⟨i₀, j₀, hij₀⟩ := hex_nz
  let v : Fin (m + 1) → D := fun i ↦ (A ^ l) i j₀
  have hAv : A *ᵥ v = 0 := by
    ext i
    have hl1 : A * A ^ l = 0 := by
      rw [← pow_succ', ← hl]
      exact hk0
    simpa [Matrix.mulVec, dotProduct, v, Matrix.mul_apply] using congrFun (congrFun hl1 i) j₀
  let I : Ideal D := Ideal.span (Set.range v)
  let g : D := Submodule.IsPrincipal.generator I
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hbot : I = ⊥ := (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero I).mpr hg0
    have hmem : v i₀ ∈ (⊥ : Ideal D) := hbot ▸ Ideal.subset_span ⟨i₀, rfl⟩
    exact hij₀ (Ideal.mem_bot.mp hmem)
  have hdiv : ∀ i : Fin (m + 1), ∃ uᵢ : D, v i = uᵢ * g := fun i ↦ by
    obtain ⟨uᵢ, huᵢ⟩ :=
      (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp (Ideal.subset_span ⟨i, rfl⟩)
    exact ⟨uᵢ, huᵢ⟩
  choose u hu using hdiv
  obtain ⟨w, hw⟩ := Ideal.mem_span_range_iff_exists_fun.mp (Submodule.IsPrincipal.generator_mem I)
  have huw : u ⬝ᵥ w = 1 := by
    apply mul_right_cancel₀ hg_ne
    calc (u ⬝ᵥ w) * g = ∑ i : Fin (m + 1), w i * (u i * g) := by
          simp only [dotProduct, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = ∑ i : Fin (m + 1), w i * v i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← hu i]
      _ = 1 * g := by rw [hw, one_mul]
  refine ⟨u, Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mpr ⟨w, huw⟩, ?_⟩
  ext i
  apply mul_right_cancel₀ hg_ne
  calc (A *ᵥ u) i * g = ∑ k : Fin (m + 1), A i k * (u k * g) := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (A *ᵥ v) i := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [← hu k]
    _ = 0 * g := by rw [hAv, Pi.zero_apply, zero_mul]

private lemma submatrix_succ_pow_of_col0_zero {D : Type*} [Ring D] {m : ℕ}
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) D) (hcol : ∀ i : Fin (m + 1), B i 0 = 0) :
    ∀ r : ℕ, ∀ i j : Fin m,
      ((B ^ r) i.succ j.succ : D) =
        (((Matrix.of fun a b : Fin m ↦ B a.succ b.succ) ^ r) i j : D)
  | 0, i, j => by simp [Matrix.one_apply, Fin.ext_iff]
  | r + 1, i, j => by
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ]
    rw [hcol i.succ, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [submatrix_succ_pow_of_col0_zero B hcol r t j, Matrix.of_apply]

/-- Over any principal ideal domain `D`, every nilpotent matrix `A : Matrix (Fin N) (Fin N) D` is
`GL (Fin N) D`-conjugate to a strictly upper-triangular matrix. -/
theorem exists_gl_conj_strictUpper_of_isNilpotent (D : Type*) [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] :
    ∀ {N : ℕ} {A : Matrix (Fin N) (Fin N) D}, IsNilpotent A →
      ∃ P : GL (Fin N) D,
        ∀ i j : Fin N, j ≤ i →
          ((↑P⁻¹ : Matrix (Fin N) (Fin N) D) * A * (P : Matrix (Fin N) (Fin N) D)) i j = 0
  | 0, _, _ => ⟨1, fun i ↦ Fin.elim0 i⟩
  | m + 1, A, hA => by
    obtain ⟨u, hu_unimod, hu_ker⟩ := exists_unimodular_annihilated_of_isNilpotent hA
    have hHerm : Ring.IsHermiteRing D := Ring.isHermiteRing_of_isPrincipalIdealRing_isDomain D
    have hcomp : Matrix.IsCompletableRow u :=
      (Ring.isHermiteRing_iff_forall_isCompletableRow.mp hHerm) (m + 1) u hu_unimod
    obtain ⟨Q₀, hQ₀⟩ := Matrix.isCompletableRow_iff.mp hcomp
    let Q : GL (Fin (m + 1)) D :=
      (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin (m + 1)) Q₀).unop
    have hQ_col0 : ∀ i : Fin (m + 1), (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) D) i 0 = u i := by
      intro i
      change (Q₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) D) 0 i = u i
      rw [hQ₀]
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) D :=
      (↑Q⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) D) * A * (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) D)
    have hB_col0 : ∀ i : Fin (m + 1), B i 0 = 0 := by
      intro i
      dsimp only [B]
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      have hsum :
          (∑ k : Fin (m + 1),
              (↑Q⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) D) i k *
                ((A * (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) D)) k 0)) =
            ((↑Q⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) D) *ᵥ (A *ᵥ u)) i := by
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hQ_col0 s]
      rw [hsum, hu_ker, Matrix.mulVec_zero, Pi.zero_apply]
    let A' : Matrix (Fin m) (Fin m) D := Matrix.of fun i j ↦ B i.succ j.succ
    have hA' : IsNilpotent A' := by
      obtain ⟨k, hk⟩ := hA
      refine ⟨k, Matrix.ext fun i j ↦ ?_⟩
      have hconj : ∀ t : ℕ, B ^ t =
          (↑Q⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) D) * A ^ t *
            (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) D) := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          rw [pow_succ', ih, pow_succ']
          calc ((↑Q⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) D) * A *
                  (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) D)) *
                ((↑Q⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) D) * A ^ t *
                  (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) D))
              = (↑Q⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) D) * A *
                  ((Q : Matrix (Fin (m + 1)) (Fin (m + 1)) D) *
                    (↑Q⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) D)) * A ^ t *
                  (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) D) := by simp [Matrix.mul_assoc]
            _ = (↑Q⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) D) * (A * A ^ t) *
                  (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) D) := by simp [Matrix.mul_assoc]
      have hBk : B ^ k = 0 := by rw [hconj k, hk, Matrix.mul_zero, Matrix.zero_mul]
      change (A' ^ k) i j = 0
      rw [← submatrix_succ_pow_of_col0_zero B hB_col0 k i j, hBk, Matrix.zero_apply]
    obtain ⟨R', hR'⟩ := exists_gl_conj_strictUpper_of_isNilpotent D hA'
    let e : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
      finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))
    let R : GL (Fin (m + 1)) D := e.reindexGL D (fromBlocksGL ((1 : GL (Fin 1) D), R'))
    have he0 : e.symm (0 : Fin (m + 1)) = Sum.inl 0 := by
      apply e.injective; ext; simp [e]
    have hes : ∀ k : Fin m, e.symm k.succ = Sum.inr k := fun k ↦ by
      apply e.injective; ext; simp [e]
    have hR0s : ∀ j : Fin m, (R : Matrix (Fin (m + 1)) (Fin (m + 1)) D) 0 j.succ = 0 := fun j ↦ by
      simp [R, Equiv.coe_reindexGL, he0, hes]
    have hRs0 : ∀ i : Fin m, (R : Matrix (Fin (m + 1)) (Fin (m + 1)) D) i.succ 0 = 0 := fun i ↦ by
      simp [R, Equiv.coe_reindexGL, he0, hes]
    have hRss : ∀ i j : Fin m,
        (R : Matrix (Fin (m + 1)) (Fin (m + 1)) D) i.succ j.succ =
          (R' : Matrix (Fin m) (Fin m) D) i j := fun i j ↦ by
      simp [R, Equiv.coe_reindexGL, hes]
    have hRinv : R⁻¹ = e.reindexGL D (fromBlocksGL ((1 : GL (Fin 1) D), R'⁻¹)) := by
      apply Units.ext
      rw [← map_inv (e.reindexGL D), ← map_inv fromBlocksGL]
      rfl
    have hRinv_col0 : ∀ i : Fin m, (↑R⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) D) i.succ 0 = 0 := by
      intro i
      rw [hRinv, Equiv.coe_reindexGL, Matrix.submatrix_apply, coe_fromBlocksGL, hes, he0,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    have hRinv_ss : ∀ i j : Fin m,
        (↑R⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) D) i.succ j.succ =
          (↑R'⁻¹ : Matrix (Fin m) (Fin m) D) i j := by
      intro i j
      rw [hRinv, Equiv.coe_reindexGL, Matrix.submatrix_apply, coe_fromBlocksGL, hes, hes,
        Matrix.fromBlocks_apply₂₂]
    refine ⟨Q * R, fun a b hab ↦ ?_⟩
    have hmul_eq : (↑(Q * R)⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) D) * A *
        ((Q * R : GL (Fin (m + 1)) D) : Matrix (Fin (m + 1)) (Fin (m + 1)) D) =
        (↑R⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) D) * B *
          (R : Matrix (Fin (m + 1)) (Fin (m + 1)) D) := by
      simp [B, _root_.mul_inv_rev, Matrix.mul_assoc]
    rw [hmul_eq]
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
    · have hBR0 : ∀ c : Fin (m + 1), (B * (R : Matrix (Fin (m + 1)) (Fin (m + 1)) D)) c 0 = 0 := by
        intro c
        rw [Matrix.mul_apply, Fin.sum_univ_succ, hB_col0 c, zero_mul, zero_add]
        exact Finset.sum_eq_zero fun t _ ↦ by rw [hRs0 t, mul_zero]
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun c _ ↦ by rw [hBR0 c, mul_zero]
    · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
      · exfalso
        exact absurd hab (Fin.not_le.mpr (Fin.succ_pos j))
      · have hji : j ≤ i := Fin.succ_le_succ_iff.mp hab
        have hBRj : ∀ c : Fin (m + 1),
            (B * (R : Matrix (Fin (m + 1)) (Fin (m + 1)) D)) c j.succ =
              ∑ t : Fin m, B c t.succ * (R' : Matrix (Fin m) (Fin m) D) t j := by
          intro c
          rw [Matrix.mul_apply, Fin.sum_univ_succ, hR0s j, mul_zero, zero_add]
          refine Finset.sum_congr rfl fun t _ ↦ by rw [hRss t j]
        rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_succ, hRinv_col0 i, zero_mul,
          zero_add]
        have hsum :
            ∑ s : Fin m, (↑R⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) D) i.succ s.succ *
                (B * (R : Matrix (Fin (m + 1)) (Fin (m + 1)) D)) s.succ j.succ =
              ((↑R'⁻¹ : Matrix (Fin m) (Fin m) D) * A' *
                (R' : Matrix (Fin m) (Fin m) D)) i j := by
          rw [Matrix.mul_apply]
          simp_rw [hRinv_ss, hBRj, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [mul_assoc]
          rfl
        rw [hsum]
        exact hR' i j hji

/-- Over any principal ideal domain `D`, every invertible polynomial matrix of the form `1 + A X`
(with `A : Matrix (Fin N) (Fin N) D`) has trivial class in `AlgebraicK1 (Polynomial D)`. -/
theorem AlgebraicK1.mk_one_add_map_C_mul_X_eq_one_of_isPID (D : Type*) [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] (N : ℕ) (A : Matrix (Fin N) (Fin N) D)
    (w : GL (Fin N) (Polynomial D))
    (hw : (w : Matrix (Fin N) (Fin N) (Polynomial D)) =
      1 + A.map (fun a ↦ Polynomial.C a * Polynomial.X)) :
    AlgebraicK1.mk (Polynomial D) N w = 1 := by
  have hnil : IsNilpotent A := isNilpotent_of_gl_one_add_map_C_mul_X D N A w hw
  obtain ⟨P, hP⟩ := exists_gl_conj_strictUpper_of_isNilpotent D hnil
  let Ppoly : GL (Fin N) (Polynomial D) :=
    Units.map ((Polynomial.C : D →+* Polynomial D).mapMatrix (m := Fin N)).toMonoidHom P
  let T : Matrix (Fin N) (Fin N) (Polynomial D) :=
    ((↑P⁻¹ : Matrix (Fin N) (Fin N) D) * A * (P : Matrix (Fin N) (Fin N) D)).map
      fun a ↦ Polynomial.C a * Polynomial.X
  have hconj : ((Ppoly⁻¹ * w * Ppoly : GL (Fin N) (Polynomial D)) :
      Matrix (Fin N) (Fin N) (Polynomial D)) = 1 + T := by
    rw [Units.val_mul, Units.val_mul, hw, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
    have h1 : (↑Ppoly⁻¹ : Matrix (Fin N) (Fin N) (Polynomial D)) *
        (Ppoly : Matrix (Fin N) (Fin N) (Polynomial D)) = 1 := Ppoly.inv_mul
    rw [h1]
    congr 1
    exact matrix_map_C_mul_map_C_mul_X_mul_map_C
      (↑P⁻¹ : Matrix (Fin N) (Fin N) D) A (P : Matrix (Fin N) (Fin N) D)
  have hT : ∀ i j : Fin N, j ≤ i → T i j = 0 := by
    intro i j hij
    simp only [T, Matrix.map_apply, hP i j hij, map_zero, zero_mul]
  have hel : Ppoly⁻¹ * w * Ppoly ∈ elementarySubgroup (Fin N) (Polynomial D) :=
    mem_elementarySubgroup_of_one_add_strictUpper (Polynomial D) hT hconj
  have hmk1 : AlgebraicK1.mk (Polynomial D) N (Ppoly⁻¹ * w * Ppoly) = 1 :=
    AlgebraicK1.mk_eq_one_of_mem_elementarySubgroup hel
  simpa [map_mul, map_inv, mul_comm, mul_left_comm, mul_assoc] using hmk1

end StrictlyUpperAndNilpotentPID

/-! ## 3. Polynomial `K₁`-invariance over PIDs, `SK₁(ℤ[X]) = 1`, and sharpness -/

section PolynomialInvariance

/-- **Bass–Heller–Swan / Grothendieck `K₁`-invariance for polynomial rings over a PID**:
for any principal ideal domain `D`, the canonical inclusion `C : D →+* Polynomial D` induces a
group isomorphism `K₁(D) ≃* K₁(D[X])`, with inverse induced by evaluation at `0`. -/
noncomputable def AlgebraicK1.polynomialEquivOfPID (D : Type*) [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] :
    AlgebraicK1 D ≃* AlgebraicK1 (Polynomial D) := by
  let fwd : AlgebraicK1 D →* AlgebraicK1 (Polynomial D) :=
    AlgebraicK1.map (Polynomial.C : D →+* Polynomial D)
  let inv : AlgebraicK1 (Polynomial D) →* AlgebraicK1 D :=
    AlgebraicK1.map (Polynomial.evalRingHom (0 : D))
  have hleft : ∀ x : AlgebraicK1 D, inv (fwd x) = x := by
    intro x
    change AlgebraicK1.map (Polynomial.evalRingHom (0 : D)) (AlgebraicK1.map Polynomial.C x) = x
    rw [AlgebraicK1.map_map]
    have hcomp : (Polynomial.evalRingHom (0 : D)).comp Polynomial.C = RingHom.id D := by
      ext r
      simp
    rw [hcomp, AlgebraicK1.map_id, MonoidHom.id_apply]
  have hsurj : Function.Surjective fwd := by
    intro y
    obtain ⟨n, u, rfl⟩ := AlgebraicK1.exists_mk y
    obtain ⟨N, u₀, A, w, hw, hmk⟩ := AlgebraicK1.higman_linearization D n u
    refine ⟨AlgebraicK1.mk D N u₀, ?_⟩
    rw [hmk, AlgebraicK1.mk_one_add_map_C_mul_X_eq_one_of_isPID D N A w hw, mul_one]
  refine MulEquiv.mk' (Equiv.mk fwd inv hleft ?_) (map_mul fwd)
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  rw [hleft]

/-- Forward formula for `TauCeti.AlgebraicK1.polynomialEquivOfPID`. -/
@[simp, grind =]
theorem AlgebraicK1.polynomialEquivOfPID_apply (D : Type*) [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] (x : AlgebraicK1 D) :
    AlgebraicK1.polynomialEquivOfPID D x = AlgebraicK1.map Polynomial.C x := by
  rfl

/-- Inverse formula for `TauCeti.AlgebraicK1.polynomialEquivOfPID`. -/
@[simp, grind =]
theorem AlgebraicK1.polynomialEquivOfPID_symm_apply (D : Type*) [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] (x : AlgebraicK1 (Polynomial D)) :
    (AlgebraicK1.polynomialEquivOfPID D).symm x =
      AlgebraicK1.map (Polynomial.evalRingHom 0) x := by
  rfl

/-- Over any principal ideal domain `D`, the ring inclusion `Polynomial.C : D →+* Polynomial D`
induces a bijection on `AlgebraicK1`. -/
theorem AlgebraicK1.map_polynomialC_bijective (D : Type*) [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] :
    Function.Bijective (AlgebraicK1.map (Polynomial.C : D →+* Polynomial D)) :=
  (AlgebraicK1.polynomialEquivOfPID D).bijective

/-- **Polynomial invariance of `SK₁` over a PID**: for any principal ideal domain `D`,
`AlgebraicK1.polynomialEquivOfPID D` restricts to a canonical group isomorphism
`SK₁(D) ≃* SK₁(D[X])`. -/
noncomputable def SpecialK1.polynomialEquivOfPID (D : Type*) [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] :
    SpecialK1 D ≃* SpecialK1 (Polynomial D) where
  toFun x :=
    ⟨AlgebraicK1.polynomialEquivOfPID D x.1, by
      rw [mem_specialK1_iff, AlgebraicK1.polynomialEquivOfPID_apply,
        PaperLib.Algebra.KTheory.AlgebraicK1.det_map, mem_specialK1_iff.mp x.2, map_one]⟩
  invFun y :=
    ⟨(AlgebraicK1.polynomialEquivOfPID D).symm y.1, by
      rw [mem_specialK1_iff, AlgebraicK1.polynomialEquivOfPID_symm_apply,
        PaperLib.Algebra.KTheory.AlgebraicK1.det_map, mem_specialK1_iff.mp y.2, map_one]⟩
  left_inv x := Subtype.ext ((AlgebraicK1.polynomialEquivOfPID D).left_inv x.1)
  right_inv y := Subtype.ext ((AlgebraicK1.polynomialEquivOfPID D).right_inv y.1)
  map_mul' x y := Subtype.ext (map_mul (AlgebraicK1.polynomialEquivOfPID D) x.1 y.1)

/-- Coercion of `TauCeti.SpecialK1.polynomialEquivOfPID D x` into `K₁(D[X])`. -/
@[simp, grind =]
theorem SpecialK1.coe_polynomialEquivOfPID_apply (D : Type*) [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] (x : SpecialK1 D) :
    (SpecialK1.polynomialEquivOfPID D x : AlgebraicK1 (Polynomial D)) =
      AlgebraicK1.map Polynomial.C x.1 := by
  rfl

/-- Coercion of `(TauCeti.SpecialK1.polynomialEquivOfPID D).symm y` into `K₁(D)`. -/
@[simp, grind =]
theorem SpecialK1.coe_polynomialEquivOfPID_symm_apply (D : Type*) [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] (y : SpecialK1 (Polynomial D)) :
    ((SpecialK1.polynomialEquivOfPID D).symm y : AlgebraicK1 D) =
      AlgebraicK1.map (Polynomial.evalRingHom 0) y.1 := by
  rfl

/-- Over any Euclidean domain `E`, the special `K₁`-group of the polynomial ring `E[X]` vanishes:
`SK₁(E[X]) = 1`. -/
instance instSubsingletonSpecialK1PolynomialOfEuclideanDomain (E : Type*) [EuclideanDomain E] :
    Subsingleton (SpecialK1 (Polynomial E)) :=
  (SpecialK1.polynomialEquivOfPID E).symm.toEquiv.subsingleton

/-- Vanishing of `SK₁(ℤ[X])`: the special `K₁`-group of the integer polynomial ring is trivial. -/
theorem subsingleton_specialK1_polynomial_int : Subsingleton (SpecialK1 (Polynomial ℤ)) :=
  inferInstance

/-- Canonical group isomorphism `K₁(ℤ[X]) ≃* ℤˣ`, given by composing evaluation at `0` with the
stabilized determinant on `K₁(ℤ)`. -/
noncomputable def AlgebraicK1.detEquivPolynomialInt : AlgebraicK1 (Polynomial ℤ) ≃* ℤˣ :=
  (AlgebraicK1.polynomialEquivOfPID ℤ).symm.trans AlgebraicK1.detEquivInt

/-- Forward evaluation of `TauCeti.AlgebraicK1.detEquivPolynomialInt`. -/
@[simp, grind =]
theorem AlgebraicK1.detEquivPolynomialInt_apply (x : AlgebraicK1 (Polynomial ℤ)) :
    AlgebraicK1.detEquivPolynomialInt x =
      PaperLib.Algebra.KTheory.AlgebraicK1.det ℤ
        (AlgebraicK1.map (Polynomial.evalRingHom 0) x) := by
  simp [detEquivPolynomialInt]

/-- Inverse evaluation of `TauCeti.AlgebraicK1.detEquivPolynomialInt`. -/
@[simp, grind =]
theorem AlgebraicK1.detEquivPolynomialInt_symm_apply (u : ℤˣ) :
    AlgebraicK1.detEquivPolynomialInt.symm u =
      AlgebraicK1.ofUnits (Polynomial ℤ) (Units.map Polynomial.C.toMonoidHom u) := by
  simp [detEquivPolynomialInt]

private lemma zmodFourPolynomial_sq :
    (1 + Polynomial.C (2 : ZMod 4) * Polynomial.X) *
      (1 + Polynomial.C (2 : ZMod 4) * Polynomial.X) = 1 := by
  have h22 : (2 : ZMod 4) * 2 = 0 := by decide
  have hadd : (2 : ZMod 4) + 2 = 0 := by decide
  calc (1 + Polynomial.C (2 : ZMod 4) * Polynomial.X) *
        (1 + Polynomial.C (2 : ZMod 4) * Polynomial.X)
      = 1 + Polynomial.C ((2 : ZMod 4) + 2) * Polynomial.X +
          Polynomial.C ((2 : ZMod 4) * 2) * Polynomial.X ^ 2 := by
        simp only [map_add, map_mul]
        ring
    _ = 1 := by simp [h22, hadd]

/-- The unipotent polynomial unit `1 + 2 X ∈ (ZMod 4)[X]ˣ`, whose square is `1` because
`2 * 2 = 0` and `2 + 2 = 0` in `ZMod 4`. -/
def zmodFourPolynomialUnit : (Polynomial (ZMod 4))ˣ where
  val := 1 + Polynomial.C 2 * Polynomial.X
  inv := 1 + Polynomial.C 2 * Polynomial.X
  val_inv := zmodFourPolynomial_sq
  inv_val := zmodFourPolynomial_sq

/-- Underlying polynomial of `TauCeti.zmodFourPolynomialUnit`. -/
@[simp, grind =]
theorem coe_zmodFourPolynomialUnit :
    (zmodFourPolynomialUnit : Polynomial (ZMod 4)) = 1 + Polynomial.C 2 * Polynomial.X := by
  rfl

/-- **Sharpness over non-reduced rings**: over `ZMod 4` (a local principal ideal ring that is not
reduced), `AlgebraicK1.map Polynomial.C : K₁(ZMod 4) →* K₁((ZMod 4)[X])` fails to be surjective,
witnessed by `1 + 2 X`. -/
theorem not_surjective_algebraicK1_map_polynomialC_zmodFour :
    ¬ Function.Surjective
      (AlgebraicK1.map (Polynomial.C : ZMod 4 →+* Polynomial (ZMod 4))) := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (AlgebraicK1.ofUnits (Polynomial (ZMod 4)) zmodFourPolynomialUnit)
  have hdet := congrArg (PaperLib.Algebra.KTheory.AlgebraicK1.det (Polynomial (ZMod 4))) hx
  rw [PaperLib.Algebra.KTheory.AlgebraicK1.det_map,
    PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits] at hdet
  have hcoeff := congrArg (fun u : (Polynomial (ZMod 4))ˣ ↦ (u : Polynomial (ZMod 4)).coeff 1)
    hdet
  have hlhs :
      ((Units.map (Polynomial.C : ZMod 4 →+* Polynomial (ZMod 4)).toMonoidHom
        (PaperLib.Algebra.KTheory.AlgebraicK1.det (ZMod 4) x) : (Polynomial (ZMod 4))ˣ) :
        Polynomial (ZMod 4)).coeff 1 = 0 := by
    change
      (Polynomial.C ((PaperLib.Algebra.KTheory.AlgebraicK1.det (ZMod 4) x : ZMod 4))).coeff 1 = 0
    simp
  have hrhs : (zmodFourPolynomialUnit : Polynomial (ZMod 4)).coeff 1 = 2 := by
    rw [coe_zmodFourPolynomialUnit, Polynomial.coeff_add, Polynomial.coeff_one,
      ite_eq_right (by decide), zero_add, Polynomial.coeff_C_mul_X, ite_eq_left rfl]
  rw [hlhs, hrhs] at hcoeff
  exact absurd hcoeff (by decide)

end PolynomialInvariance

end TauCeti

end
