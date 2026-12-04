module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos

/-!
# Coupled Orthogonal Hessenberg Reductions

This module develops the foundational coupled orthogonal Hessenberg reduction theory for rectangular
matrix pairs $(A, B)$ with $A \in \mathbb{K}^{I \times J}$ and $B \in \mathbb{K}^{J \times I}$:

1. **Predicates & bridges (`Matrix.IsCoupledHessenberg`, `Matrix.IsRectCoupledHessenberg`)**:
   coupled Arnoldi-type recurrences $A U = V H + h_{\mathrm{next}} v_{\mathrm{next}} e_{k-1}^*$ and
   $B V = U F + f_{\mathrm{next}} u_{\mathrm{next}} e_{k-1}^*$, rectangular $(k + 1) \times k$ form
   $A U_k = V_{k+1} H_{k+1,k}$ and $B V_k = U_{k+1} F_{k+1,k}$, Galerkin projections
   $V^* A U = H$ and $U^* B V = F$, and two-way bridges between square and rectangular forms.
2. **Prefix restriction & adjoint tridiagonalization**: leading-$j$ prefix restrictions
   (`IsCoupledHessenberg.prefix`, `IsRectCoupledHessenberg.prefix`) and the Saunders–Simon–Yip
   adjoint specialization $B = A^* \implies F = H^*$ with tridiagonal $H$ and $F$.
3. **Constructive `RCLike` existence**: constructive inductive existence from arbitrary prescribed
   unit starting vectors (`exists_isCoupledHessenberg_of_unit`,
   `exists_isRectCoupledHessenberg_of_unit`, `exists_coupled_hessenberg`), handling arbitrary
   breakdowns, together with active non-adjoint and adjoint `[Nontrivial]` witnesses.

## Main declarations

- `Matrix.IsCoupledHessenberg`, `Matrix.isCoupledHessenberg_def`, `Matrix.isCoupledHessenberg_iff`,
  `Matrix.IsRectCoupledHessenberg`, `Matrix.isRectCoupledHessenberg_def`,
  `Matrix.isRectCoupledHessenberg_iff`.
- `Matrix.IsCoupledHessenberg.conjTranspose_V_mul_A_mul_U`,
  `Matrix.IsCoupledHessenberg.conjTranspose_U_mul_B_mul_V`,
  `Matrix.IsCoupledHessenberg.mul_U_eq_of_eq_zero`,
  `Matrix.IsCoupledHessenberg.mul_V_eq_of_eq_zero`,
  `Matrix.IsRectCoupledHessenberg.conjTranspose_V_mul_A_mul_U`,
  `Matrix.IsRectCoupledHessenberg.conjTranspose_U_mul_B_mul_V`,
  `Matrix.IsRectCoupledHessenberg.conjTranspose_firstCols_V_mul_A_mul_U`,
  `Matrix.IsRectCoupledHessenberg.conjTranspose_firstCols_U_mul_B_mul_V`.
- `Matrix.IsRectCoupledHessenberg.isCoupledHessenberg`,
  `Matrix.IsCoupledHessenberg.exists_isRectCoupledHessenberg`,
  `Matrix.IsCoupledHessenberg.prefix`, `Matrix.IsRectCoupledHessenberg.prefix`,
  `Matrix.IsCoupledHessenberg.eq_conjTranspose_and_isTridiagonal_of_eq_conjTranspose`,
  `Matrix.IsRectCoupledHessenberg.topSquare_eq_conjTranspose_and_isTridiagonal`.
- `Matrix.exists_isCoupledHessenberg_of_unit`, `Matrix.exists_coupled_hessenberg`,
  `Matrix.exists_isRectCoupledHessenberg_of_unit`.
- `Matrix.exists_isCoupledHessenberg_and_not_fin_three`,
  `Matrix.exists_isRectCoupledHessenberg_and_not_fin_two`,
  `Matrix.exists_isCoupledHessenberg_conjTranspose_tridiagonal_fin_three`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Matrix

section CoupledHessenbergDefs

variable {I J R : Type*} [Fintype I] [Fintype J] [Semiring R] [StarRing R]

/-- A $k$-step coupled orthogonal Hessenberg decomposition of `(A, B)`:
orthonormal columns `V` and `U`, upper Hessenberg matrices `H` and `F`, orthogonal continuation
vectors `v_next` and `u_next`, and coupled Hessenberg relations
`A * U = V * H + h_next • vecMulVec v_next e_{k-1}` and
`B * V = U * F + f_next • vecMulVec u_next e_{k-1}`. -/
def IsCoupledHessenberg {k : ℕ} (A : Matrix I J R) (B : Matrix J I R)
    (V : Matrix I (Fin k) R) (U : Matrix J (Fin k) R)
    (H F : Matrix (Fin k) (Fin k) R)
    (h_next : R) (v_next : I → R) (f_next : R) (u_next : J → R) : Prop :=
  V.IsUnitaryCols ∧ U.IsUnitaryCols ∧ H.IsUpperHessenberg ∧ F.IsUpperHessenberg ∧
    Vᴴ *ᵥ v_next = 0 ∧ Uᴴ *ᵥ u_next = 0 ∧
    A * U = V * H +
      (if hk : 0 < k then
        h_next • vecMulVec v_next (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1) else 0) ∧
    B * V = U * F +
      (if hk : 0 < k then
        f_next • vecMulVec u_next (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1) else 0)

/-- Definitional expansion of `Matrix.IsCoupledHessenberg`. -/
theorem isCoupledHessenberg_def {k : ℕ} (A : Matrix I J R) (B : Matrix J I R)
    (V : Matrix I (Fin k) R) (U : Matrix J (Fin k) R) (H F : Matrix (Fin k) (Fin k) R)
    (h_next : R) (v_next : I → R) (f_next : R) (u_next : J → R) :
    IsCoupledHessenberg A B V U H F h_next v_next f_next u_next ↔
      V.IsUnitaryCols ∧ U.IsUnitaryCols ∧ H.IsUpperHessenberg ∧ F.IsUpperHessenberg ∧
        Vᴴ *ᵥ v_next = 0 ∧ Uᴴ *ᵥ u_next = 0 ∧
        A * U = V * H +
          (if hk : 0 < k then
            h_next • vecMulVec v_next (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1) else 0) ∧
        B * V = U * F +
          (if hk : 0 < k then
            f_next • vecMulVec u_next (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1) else 0) :=
  Iff.rfl

/-- Simplification characterization of `Matrix.IsCoupledHessenberg`. -/
@[simp, grind =]
theorem isCoupledHessenberg_iff {k : ℕ} {A : Matrix I J R} {B : Matrix J I R}
    {V : Matrix I (Fin k) R} {U : Matrix J (Fin k) R} {H F : Matrix (Fin k) (Fin k) R}
    {h_next : R} {v_next : I → R} {f_next : R} {u_next : J → R} :
    IsCoupledHessenberg A B V U H F h_next v_next f_next u_next ↔
      V.IsUnitaryCols ∧ U.IsUnitaryCols ∧ H.IsUpperHessenberg ∧ F.IsUpperHessenberg ∧
        Vᴴ *ᵥ v_next = 0 ∧ Uᴴ *ᵥ u_next = 0 ∧
        A * U = V * H +
          (if hk : 0 < k then
            h_next • vecMulVec v_next (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1) else 0) ∧
        B * V = U * F +
          (if hk : 0 < k then
            f_next • vecMulVec u_next (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1) else 0) :=
  Iff.rfl

/-- Rectangular `(k + 1) × k` coupled orthogonal Hessenberg decomposition of `(A, B)`:
unitary columns `V` and `U` of width `k + 1`, rectangular upper Hessenberg `H` and `F` of shape
`(k + 1) × k`, and `A * U.firstCols = V * H`, `B * V.firstCols = U * F`. -/
def IsRectCoupledHessenberg {k : ℕ} (A : Matrix I J R) (B : Matrix J I R)
    (V : Matrix I (Fin (k + 1)) R) (U : Matrix J (Fin (k + 1)) R)
    (H F : Matrix (Fin (k + 1)) (Fin k) R) : Prop :=
  V.IsUnitaryCols ∧ U.IsUnitaryCols ∧ H.IsRectUpperHessenberg ∧ F.IsRectUpperHessenberg ∧
    A * U.firstCols = V * H ∧ B * V.firstCols = U * F

/-- Definitional expansion of `Matrix.IsRectCoupledHessenberg`. -/
theorem isRectCoupledHessenberg_def {k : ℕ} (A : Matrix I J R) (B : Matrix J I R)
    (V : Matrix I (Fin (k + 1)) R) (U : Matrix J (Fin (k + 1)) R)
    (H F : Matrix (Fin (k + 1)) (Fin k) R) :
    IsRectCoupledHessenberg A B V U H F ↔
      V.IsUnitaryCols ∧ U.IsUnitaryCols ∧ H.IsRectUpperHessenberg ∧ F.IsRectUpperHessenberg ∧
        A * U.firstCols = V * H ∧ B * V.firstCols = U * F :=
  Iff.rfl

/-- Simplification characterization of `Matrix.IsRectCoupledHessenberg`. -/
@[simp, grind =]
theorem isRectCoupledHessenberg_iff {k : ℕ} {A : Matrix I J R} {B : Matrix J I R}
    {V : Matrix I (Fin (k + 1)) R} {U : Matrix J (Fin (k + 1)) R}
    {H F : Matrix (Fin (k + 1)) (Fin k) R} :
    IsRectCoupledHessenberg A B V U H F ↔
      V.IsUnitaryCols ∧ U.IsUnitaryCols ∧ H.IsRectUpperHessenberg ∧ F.IsRectUpperHessenberg ∧
        A * U.firstCols = V * H ∧ B * V.firstCols = U * F :=
  Iff.rfl

end CoupledHessenbergDefs

section CoupledHessenbergAlgebra

private lemma conjTranspose_mul_smul_vecMulVec_eq_zero {I R : Type*} {k : ℕ} [Fintype I]
    [CommSemiring R] [StarRing R] {V : Matrix I (Fin k) R} {v : I → R}
    (hv : Vᴴ *ᵥ v = 0) (c : R) (w : Fin k → R) :
    Vᴴ * (c • vecMulVec v w) = 0 := by
  ext r j
  have hr := congr_fun hv r
  simp only [mulVec, dotProduct, Pi.zero_apply] at hr
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Matrix.zero_apply]
  calc ∑ l : I, Vᴴ r l * (c * (v l * w j))
      = (c * w j) * ∑ l : I, Vᴴ r l * v l := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = 0 := by rw [hr, mul_zero]

private lemma conjTranspose_firstCols_mul_eq_topSquare' {I R : Type*} {k : ℕ} [Fintype I]
    [Semiring R] [StarRing R] {V : Matrix I (Fin (k + 1)) R} (hV : V.IsUnitaryCols)
    (H : Matrix (Fin (k + 1)) (Fin k) R) : V.firstColsᴴ * V * H = H.topSquare := by
  have hVV := isUnitaryCols_iff.mp hV
  have hsub : ∀ (i : Fin k) (l : Fin (k + 1)),
      (V.firstColsᴴ * V) i l = (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R) i.castSucc l :=
    fun i l ↦ by simpa [Matrix.mul_apply] using congr_fun (congr_fun hVV i.castSucc) l
  ext i j
  rw [Matrix.mul_apply, topSquare_apply]
  trans ∑ l : Fin (k + 1), (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R) i.castSucc l * H l j
  · exact Finset.sum_congr rfl fun l _ ↦ by rw [hsub i l]
  · simp [Matrix.one_apply]

/-- Galerkin compression `Vᴴ * A * U = H` for a coupled orthogonal Hessenberg decomposition. -/
theorem IsCoupledHessenberg.conjTranspose_V_mul_A_mul_U {I J R : Type*} {k : ℕ}
    [Fintype I] [Fintype J] [CommSemiring R] [StarRing R]
    {A : Matrix I J R} {B : Matrix J I R} {V : Matrix I (Fin k) R} {U : Matrix J (Fin k) R}
    {H F : Matrix (Fin k) (Fin k) R} {h_next : R} {v_next : I → R} {f_next : R} {u_next : J → R}
    (h : IsCoupledHessenberg A B V U H F h_next v_next f_next u_next) :
    Vᴴ * A * U = H := by
  rcases h with ⟨hV, -, -, -, hv, -, hAU, -⟩
  rw [Matrix.mul_assoc, hAU, Matrix.mul_add, ← Matrix.mul_assoc, isUnitaryCols_iff.mp hV,
    Matrix.one_mul]
  split_ifs
  · rw [conjTranspose_mul_smul_vecMulVec_eq_zero hv, add_zero]
  · rw [Matrix.mul_zero, add_zero]

/-- Galerkin compression `Uᴴ * B * V = F` for a coupled orthogonal Hessenberg decomposition. -/
theorem IsCoupledHessenberg.conjTranspose_U_mul_B_mul_V {I J R : Type*} {k : ℕ}
    [Fintype I] [Fintype J] [CommSemiring R] [StarRing R]
    {A : Matrix I J R} {B : Matrix J I R} {V : Matrix I (Fin k) R} {U : Matrix J (Fin k) R}
    {H F : Matrix (Fin k) (Fin k) R} {h_next : R} {v_next : I → R} {f_next : R} {u_next : J → R}
    (h : IsCoupledHessenberg A B V U H F h_next v_next f_next u_next) :
    Uᴴ * B * V = F := by
  rcases h with ⟨-, hU, -, -, -, hu, -, hBV⟩
  rw [Matrix.mul_assoc, hBV, Matrix.mul_add, ← Matrix.mul_assoc, isUnitaryCols_iff.mp hU,
    Matrix.one_mul]
  split_ifs
  · rw [conjTranspose_mul_smul_vecMulVec_eq_zero hu, add_zero]
  · rw [Matrix.mul_zero, add_zero]

/-- Breakdown invariance for `A`: when `h_next = 0`, `A * U = V * H`. -/
theorem IsCoupledHessenberg.mul_U_eq_of_eq_zero {I J R : Type*} {k : ℕ}
    [Fintype I] [Fintype J] [Semiring R] [StarRing R]
    {A : Matrix I J R} {B : Matrix J I R} {V : Matrix I (Fin k) R} {U : Matrix J (Fin k) R}
    {H F : Matrix (Fin k) (Fin k) R} {h_next : R} {v_next : I → R} {f_next : R} {u_next : J → R}
    (h : IsCoupledHessenberg A B V U H F h_next v_next f_next u_next) (hh : h_next = 0) :
    A * U = V * H := by
  rw [h.2.2.2.2.2.2.1, hh]; split_ifs <;> simp

/-- Breakdown invariance for `B`: when `f_next = 0`, `B * V = U * F`. -/
theorem IsCoupledHessenberg.mul_V_eq_of_eq_zero {I J R : Type*} {k : ℕ}
    [Fintype I] [Fintype J] [Semiring R] [StarRing R]
    {A : Matrix I J R} {B : Matrix J I R} {V : Matrix I (Fin k) R} {U : Matrix J (Fin k) R}
    {H F : Matrix (Fin k) (Fin k) R} {h_next : R} {v_next : I → R} {f_next : R} {u_next : J → R}
    (h : IsCoupledHessenberg A B V U H F h_next v_next f_next u_next) (hf : f_next = 0) :
    B * V = U * F := by
  rw [h.2.2.2.2.2.2.2, hf]; split_ifs <;> simp

/-- Rectangular Galerkin projection `Vᴴ * A * U.firstCols = H`. -/
theorem IsRectCoupledHessenberg.conjTranspose_V_mul_A_mul_U {I J R : Type*} {k : ℕ}
    [Fintype I] [Fintype J] [Semiring R] [StarRing R]
    {A : Matrix I J R} {B : Matrix J I R}
    {V : Matrix I (Fin (k + 1)) R} {U : Matrix J (Fin (k + 1)) R}
    {H F : Matrix (Fin (k + 1)) (Fin k) R}
    (h : IsRectCoupledHessenberg A B V U H F) : Vᴴ * A * U.firstCols = H := by
  rw [Matrix.mul_assoc, h.2.2.2.2.1, ← Matrix.mul_assoc, isUnitaryCols_iff.mp h.1,
    Matrix.one_mul]

/-- Rectangular Galerkin projection `Uᴴ * B * V.firstCols = F`. -/
theorem IsRectCoupledHessenberg.conjTranspose_U_mul_B_mul_V {I J R : Type*} {k : ℕ}
    [Fintype I] [Fintype J] [Semiring R] [StarRing R]
    {A : Matrix I J R} {B : Matrix J I R}
    {V : Matrix I (Fin (k + 1)) R} {U : Matrix J (Fin (k + 1)) R}
    {H F : Matrix (Fin (k + 1)) (Fin k) R}
    (h : IsRectCoupledHessenberg A B V U H F) : Uᴴ * B * V.firstCols = F := by
  rw [Matrix.mul_assoc, h.2.2.2.2.2, ← Matrix.mul_assoc, isUnitaryCols_iff.mp h.2.1,
    Matrix.one_mul]

/-- Leading square Galerkin projection `V.firstColsᴴ * A * U.firstCols = H.topSquare`. -/
theorem IsRectCoupledHessenberg.conjTranspose_firstCols_V_mul_A_mul_U {I J R : Type*} {k : ℕ}
    [Fintype I] [Fintype J] [Semiring R] [StarRing R]
    {A : Matrix I J R} {B : Matrix J I R}
    {V : Matrix I (Fin (k + 1)) R} {U : Matrix J (Fin (k + 1)) R}
    {H F : Matrix (Fin (k + 1)) (Fin k) R}
    (h : IsRectCoupledHessenberg A B V U H F) : V.firstColsᴴ * A * U.firstCols = H.topSquare := by
  rw [Matrix.mul_assoc, h.2.2.2.2.1, ← Matrix.mul_assoc]
  exact conjTranspose_firstCols_mul_eq_topSquare' h.1 H

/-- Leading square Galerkin projection `U.firstColsᴴ * B * V.firstCols = F.topSquare`. -/
theorem IsRectCoupledHessenberg.conjTranspose_firstCols_U_mul_B_mul_V {I J R : Type*} {k : ℕ}
    [Fintype I] [Fintype J] [Semiring R] [StarRing R]
    {A : Matrix I J R} {B : Matrix J I R}
    {V : Matrix I (Fin (k + 1)) R} {U : Matrix J (Fin (k + 1)) R}
    {H F : Matrix (Fin (k + 1)) (Fin k) R}
    (h : IsRectCoupledHessenberg A B V U H F) : U.firstColsᴴ * B * V.firstCols = F.topSquare := by
  rw [Matrix.mul_assoc, h.2.2.2.2.2, ← Matrix.mul_assoc]
  exact conjTranspose_firstCols_mul_eq_topSquare' h.2.1 F

private lemma firstCols_isUnitaryCols_and_orth_last {I R : Type*} {k : ℕ} [Fintype I]
    [Semiring R] [StarRing R] {V : Matrix I (Fin (k + 1)) R} (hV : V.IsUnitaryCols) :
    V.firstCols.IsUnitaryCols ∧ V.firstColsᴴ *ᵥ V.col (Fin.last k) = 0 := by
  have hVV := isUnitaryCols_iff.mp hV
  refine ⟨?_, ?_⟩
  · rw [isUnitaryCols_iff]; ext r s
    simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hVV r.castSucc) s.castSucc
  · ext r
    have hne : r.castSucc ≠ Fin.last k := Fin.ne_of_lt r.castSucc_lt_last
    simpa [mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, hne] using
      congr_fun (congr_fun hVV r.castSucc) (Fin.last k)

private lemma mul_firstCols_split_last {I J R : Type*} {k : ℕ} [Fintype J]
    [CommSemiring R] {A : Matrix I J R} {U : Matrix J (Fin k) R} {V : Matrix I (Fin (k + 1)) R}
    {H : Matrix (Fin (k + 1)) (Fin k) R} (hH : H.IsRectUpperHessenberg)
    (hAU : A * U = V * H) :
    A * U = V.firstCols * H.topSquare +
      (if hk : 0 < k then H (Fin.last k) ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ •
        vecMulVec (V.col (Fin.last k)) (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1) else 0) := by
  rw [hAU]; ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  split_ifs with hk
  · rw [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
    simp only [firstCols_apply, topSquare_apply]
    congr 1
    by_cases hj : j = ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩
    · subst hj; simp [mul_comm]
    · have hjlt : (j : ℕ) + 1 < (Fin.last k : ℕ) := by
        have hne : (j : ℕ) ≠ k - 1 := fun h ↦ hj (Fin.ext h)
        simp; omega
      rw [(isRectUpperHessenberg_iff.mp hH) (Fin.last k) j hjlt,
        Pi.single_eq_of_ne hj, mul_zero, mul_zero, mul_zero]
  · obtain rfl : k = 0 := Nat.eq_zero_of_not_pos hk
    exact Fin.elim0 j

/-- Forward bridge: every rectangular `(k + 1) × k` coupled orthogonal Hessenberg decomposition
restricts to a square `k`-step `Matrix.IsCoupledHessenberg` decomposition. -/
theorem IsRectCoupledHessenberg.isCoupledHessenberg {I J R : Type*} {k : ℕ}
    [Fintype I] [Fintype J] [CommSemiring R] [StarRing R]
    {A : Matrix I J R} {B : Matrix J I R}
    {V : Matrix I (Fin (k + 1)) R} {U : Matrix J (Fin (k + 1)) R}
    {H F : Matrix (Fin (k + 1)) (Fin k) R} (h : IsRectCoupledHessenberg A B V U H F) :
    IsCoupledHessenberg A B V.firstCols U.firstCols H.topSquare F.topSquare
      (if hk : 0 < k then H (Fin.last k) ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ else 0)
      (V.col (Fin.last k))
      (if hk : 0 < k then F (Fin.last k) ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ else 0)
      (U.col (Fin.last k)) := by
  rcases h with ⟨hV, hU, hH, hF, hAU, hBV⟩
  have hV' := firstCols_isUnitaryCols_and_orth_last hV
  have hU' := firstCols_isUnitaryCols_and_orth_last hU
  refine ⟨hV'.1, hU'.1, hH.topSquare_isUpperHessenberg, hF.topSquare_isUpperHessenberg,
    hV'.2, hU'.2, ?_, ?_⟩
  · convert mul_firstCols_split_last hH hAU using 2; split_ifs <;> simp
  · convert mul_firstCols_split_last hF hBV using 2; split_ifs <;> simp

private lemma appendCol_isUnitaryCols {I R : Type*} {k : ℕ} [Fintype I]
    [Semiring R] [StarRing R] {V : Matrix I (Fin k) R} (hV : V.IsUnitaryCols)
    {v : I → R} (hv_orth : Vᴴ *ᵥ v = 0) (hv_norm : dotProduct (star v) v = 1) :
    (Matrix.of fun i (l : Fin (k + 1)) ↦
      if h : (l : ℕ) < k then V i ⟨l, h⟩ else v i).IsUnitaryCols := by
  rw [isUnitaryCols_iff]; ext r s
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, Matrix.of_apply]
  have hVV := isUnitaryCols_iff.mp hV
  have hv_mul : ∀ t : Fin k, ∑ i : I, star (V i t) * v i = 0 := fun t ↦ by
    simpa [mulVec, dotProduct] using congr_fun hv_orth t
  by_cases hr : (r : ℕ) < k
  · by_cases hs : (s : ℕ) < k
    · have hrs : r = s ↔ (⟨r, hr⟩ : Fin k) = ⟨s, hs⟩ := by
        simp [Fin.ext_iff]
      simp only [hr, hs, ↓reduceDIte, Matrix.one_apply, hrs]
      simpa [Matrix.mul_apply, Matrix.one_apply] using
        congr_fun (congr_fun hVV ⟨r, hr⟩) ⟨s, hs⟩
    · have hne : r ≠ s := fun e ↦ hs (e ▸ hr)
      simp only [hr, hs, ↓reduceDIte, Matrix.one_apply, hne, ↓reduceIte]
      exact hv_mul ⟨r, hr⟩
  · by_cases hs : (s : ℕ) < k
    · have hne : r ≠ s := fun e ↦ hr (e ▸ hs)
      simp only [hr, hs, ↓reduceDIte, Matrix.one_apply, hne, ↓reduceIte]
      have hc := congr_arg star (hv_mul ⟨s, hs⟩)
      simp only [star_sum, star_mul, star_star, star_zero] at hc
      exact hc
    · have heq : r = s := Fin.ext (by omega)
      simp only [hs, ↓reduceDIte, Matrix.one_apply, heq, ↓reduceIte]
      simpa [dotProduct] using hv_norm

private lemma appendCol_cross_mul {M N R : Type*} {k : ℕ} [Fintype N] [CommSemiring R]
    (C : Matrix M N R) (X : Matrix M (Fin k) R) (Y : Matrix N (Fin k) R)
    (K : Matrix (Fin k) (Fin k) R) (x_next : R) (vx : M → R) (y_next : N → R)
    (hCY : C * Y = X * K + (if hk : 0 < k then
      x_next • vecMulVec vx (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1) else 0)) :
    C * (Matrix.of fun i (l : Fin (k + 1)) ↦
        if h : (l : ℕ) < k then Y i ⟨l, h⟩ else y_next i).firstCols =
      (Matrix.of fun i (l : Fin (k + 1)) ↦ if h : (l : ℕ) < k then X i ⟨l, h⟩ else vx i) *
        (Matrix.of fun (l : Fin (k + 1)) j ↦
          if h : (l : ℕ) < k then K ⟨l, h⟩ j else if (j : ℕ) + 1 = k then x_next else 0) := by
  have hfirst : (Matrix.of fun i (l : Fin (k + 1)) ↦
      if h : (l : ℕ) < k then Y i ⟨l, h⟩ else y_next i).firstCols = Y := by
    ext i j; simp
  rw [hfirst, hCY]; ext i j
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Fin.elim0 j
  · rw [dite_eq_left_of_eq_true (eq_true hk), Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [Matrix.of_apply, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last,
      lt_self_iff_false, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      vecMulVec_apply]
    congr 1; by_cases hj : (j : ℕ) + 1 = k
    · have hj' : j = ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ := Fin.ext (by dsimp; omega)
      have hk1 : k - 1 + 1 = k := by omega
      simp [hj', hk1, mul_comm]
    · have hj' : j ≠ ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ := fun e ↦ hj (by rw [e]; dsimp; omega)
      simp [hj, hj']

/-- Reverse bridge: appending unit continuation vectors `v_next`, `u_next` and subdiagonal scalars
`h_next`, `f_next` turns a `k`-step `Matrix.IsCoupledHessenberg` decomposition into a rectangular
`(k + 1) × k` `Matrix.IsRectCoupledHessenberg` decomposition. -/
theorem IsCoupledHessenberg.exists_isRectCoupledHessenberg {I J R : Type*} {k : ℕ}
    [Fintype I] [Fintype J] [CommSemiring R] [StarRing R]
    {A : Matrix I J R} {B : Matrix J I R}
    {V : Matrix I (Fin k) R} {U : Matrix J (Fin k) R} {H F : Matrix (Fin k) (Fin k) R}
    {h_next : R} {v_next : I → R} {f_next : R} {u_next : J → R}
    (h : IsCoupledHessenberg A B V U H F h_next v_next f_next u_next)
    (hv_norm : dotProduct (star v_next) v_next = 1)
    (hu_norm : dotProduct (star u_next) u_next = 1) :
    ∃ (V_ext : Matrix I (Fin (k + 1)) R) (U_ext : Matrix J (Fin (k + 1)) R)
      (H_ext F_ext : Matrix (Fin (k + 1)) (Fin k) R),
      V_ext.firstCols = V ∧ U_ext.firstCols = U ∧
      V_ext.col (Fin.last k) = v_next ∧ U_ext.col (Fin.last k) = u_next ∧
      H_ext.topSquare = H ∧ F_ext.topSquare = F ∧
      (∀ j : Fin k, H_ext (Fin.last k) j = if (j : ℕ) + 1 = k then h_next else 0) ∧
      (∀ j : Fin k, F_ext (Fin.last k) j = if (j : ℕ) + 1 = k then f_next else 0) ∧
      IsRectCoupledHessenberg A B V_ext U_ext H_ext F_ext := by
  rcases h with ⟨hV, hU, hH, hF, hv_orth, hu_orth, hAU, hBV⟩
  let V_ext : Matrix I (Fin (k + 1)) R :=
    Matrix.of fun i l ↦ if h : (l : ℕ) < k then V i ⟨l, h⟩ else v_next i
  let U_ext : Matrix J (Fin (k + 1)) R :=
    Matrix.of fun i l ↦ if h : (l : ℕ) < k then U i ⟨l, h⟩ else u_next i
  let H_ext : Matrix (Fin (k + 1)) (Fin k) R :=
    Matrix.of fun l j ↦ if h : (l : ℕ) < k then H ⟨l, h⟩ j else
      if (j : ℕ) + 1 = k then h_next else 0
  let F_ext : Matrix (Fin (k + 1)) (Fin k) R :=
    Matrix.of fun l j ↦ if h : (l : ℕ) < k then F ⟨l, h⟩ j else
      if (j : ℕ) + 1 = k then f_next else 0
  have hrect : ∀ (K : Matrix (Fin k) (Fin k) R) (x : R), K.IsUpperHessenberg →
      (Matrix.of fun (l : Fin (k + 1)) (j : Fin k) ↦
        if h : (l : ℕ) < k then K ⟨l, h⟩ j else
          if (j : ℕ) + 1 = k then x else 0).IsRectUpperHessenberg := fun K x hK ↦
    isRectUpperHessenberg_iff.mpr fun i j hij ↦ by
      simp only [Matrix.of_apply]
      split_ifs with hi hj
      · exact (isUpperHessenberg_fin_iff.mp hK) ⟨i, hi⟩ j (by dsimp at hij ⊢; omega)
      · exfalso; omega
      · rfl
  refine ⟨V_ext, U_ext, H_ext, F_ext, by ext i j; simp [V_ext], by ext i j; simp [U_ext],
    by ext i; simp [V_ext, col_apply], by ext j; simp [U_ext, col_apply],
    by ext i j; simp [H_ext], by ext i j; simp [F_ext],
    fun j ↦ by simp [H_ext], fun j ↦ by simp [F_ext],
    appendCol_isUnitaryCols hV hv_orth hv_norm, appendCol_isUnitaryCols hU hu_orth hu_norm,
    hrect H h_next hH, hrect F f_next hF,
    appendCol_cross_mul A V U H h_next v_next u_next hAU,
    appendCol_cross_mul B U V F f_next u_next v_next hBV⟩

private lemma prefix_submatrix_isUnitaryCols {M R : Type*} {j k : ℕ} [Fintype M]
    [Semiring R] [StarRing R] (hjk : j ≤ k) {X : Matrix M (Fin k) R} (hX : X.IsUnitaryCols) :
    (X.submatrix id (Fin.castLE hjk)).IsUnitaryCols := by
  rw [isUnitaryCols_iff]; ext r s
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using
    congr_fun (congr_fun (isUnitaryCols_iff.mp hX) (Fin.castLE hjk r)) (Fin.castLE hjk s)

private lemma prefix_cross_mul {M N R : Type*} {j k : ℕ} [Fintype N] [CommSemiring R]
    (hjk : j ≤ k) (C : Matrix M N R) (X : Matrix M (Fin k) R) (Y : Matrix N (Fin k) R)
    (K : Matrix (Fin k) (Fin k) R) (c_next : R) (x_next : M → R) (hK : K.IsUpperHessenberg)
    (hCY : C * Y = X * K + (if hk : 0 < k then
      c_next • vecMulVec x_next (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1) else 0)) :
    C * (Y.submatrix id (Fin.castLE hjk)) =
      (X.submatrix id (Fin.castLE hjk)) * (K.submatrix (Fin.castLE hjk) (Fin.castLE hjk)) +
        (if hj0 : 0 < j then
          (if hj : 0 < j ∧ j < k then K ⟨j, hj.2⟩ ⟨j - 1, by omega⟩ else c_next) •
            vecMulVec (if hj : 0 < j ∧ j < k then X.col ⟨j, hj.2⟩ else x_next)
              (Pi.single ⟨j - 1, Nat.sub_one_lt_of_lt hj0⟩ 1) else 0) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · ext p c; exact Fin.elim0 c
  · have hk0 : 0 < k := by omega
    rw [dite_eq_left_of_eq_true (eq_true hj0)]
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · have hnot : ¬ (0 < j ∧ j < j) := by omega
      rw [dite_eq_right_of_eq_false (eq_false hnot), dite_eq_right_of_eq_false (eq_false hnot)]
      simpa [Fin.castLE_refl, hj0] using hCY
    · have hj : 0 < j ∧ j < k := ⟨hj0, hlt⟩
      rw [dite_eq_left_of_eq_true (eq_true hj), dite_eq_left_of_eq_true (eq_true hj)]
      ext p c
      have hlhs : (C * (Y.submatrix id (Fin.castLE hjk))) p c = (C * Y) p (Fin.castLE hjk c) := by
        simp [Matrix.mul_apply]
      have hrem0 : (c_next • vecMulVec x_next
          (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk0⟩ 1)) p (Fin.castLE hjk c) = 0 := by
        have hcne : Fin.castLE hjk c ≠ ⟨k - 1, Nat.sub_one_lt_of_lt hk0⟩ := fun e ↦ by
          have := congrArg Fin.val e; dsimp at this; omega
        simp [vecMulVec_apply, Pi.single_eq_of_ne hcne]
      have hCY_pc := congr_fun (congr_fun hCY p) (Fin.castLE hjk c)
      rw [dite_eq_left_of_eq_true (eq_true hk0), Matrix.add_apply, hrem0, add_zero] at hCY_pc
      rw [hlhs, hCY_pc, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
      have hfilter : (Finset.univ : Finset (Fin k)).filter (fun r : Fin k ↦ (r : ℕ) ≤ j) =
          Finset.univ.image (Fin.castLE hjk) ∪ {⟨j, hlt⟩} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Finset.mem_singleton]
        exact ⟨fun hr ↦ (eq_or_lt_of_le hr).elim (fun e ↦ Or.inr (Fin.ext e))
            (fun h' ↦ Or.inl ⟨⟨r, h'⟩, rfl⟩),
          fun h' ↦ by rcases h' with ⟨x, rfl⟩ | rfl <;> dsimp <;> omega⟩
      rw [← Finset.sum_filter_of_ne (p := fun r : Fin k ↦ (r : ℕ) ≤ j) (fun r _ hr ↦ by
        by_contra hle; exact hr (by
          rw [(isUpperHessenberg_fin_iff.mp hK) r (Fin.castLE hjk c) (by dsimp; omega),
            mul_zero])),
        hfilter, Finset.sum_union (by
          simp only [Finset.disjoint_singleton_right, Finset.mem_image, Finset.mem_univ,
            true_and, not_exists]
          intro x e; have := congrArg Fin.val e; dsimp at this; omega),
        Finset.sum_image (fun _ _ _ _ e ↦ Fin.castLE_inj.mp e), Finset.sum_singleton]
      refine congrArg₂ (· + ·) rfl ?_
      by_cases hcj : (c : ℕ) = j - 1
      · obtain rfl : c = ⟨j - 1, Nat.sub_one_lt_of_lt hj0⟩ := Fin.ext hcj
        have hc' : Fin.castLE hjk ⟨j - 1, Nat.sub_one_lt_of_lt hj0⟩ = ⟨j - 1, by omega⟩ := rfl
        rw [hc']; simp [vecMulVec_apply, col_apply, mul_comm]
      · have hcne : c ≠ ⟨j - 1, Nat.sub_one_lt_of_lt hj0⟩ := fun e ↦ hcj (congrArg Fin.val e)
        rw [(isUpperHessenberg_fin_iff.mp hK) ⟨j, hlt⟩ (Fin.castLE hjk c) (by dsimp; omega),
          mul_zero]
        simp [vecMulVec_apply, Pi.single_eq_of_ne hcne]

/-- Prefix restriction for `Matrix.IsCoupledHessenberg`: for `j ≤ k`, restricting `V, U, H, F` to
their leading `j` columns and rows yields a `j`-step coupled orthogonal Hessenberg decomposition. -/
theorem IsCoupledHessenberg.prefix {I J R : Type*} {j k : ℕ}
    [Fintype I] [Fintype J] [CommSemiring R] [StarRing R]
    {A : Matrix I J R} {B : Matrix J I R}
    {V : Matrix I (Fin k) R} {U : Matrix J (Fin k) R} {H F : Matrix (Fin k) (Fin k) R}
    {h_next : R} {v_next : I → R} {f_next : R} {u_next : J → R}
    (h : IsCoupledHessenberg A B V U H F h_next v_next f_next u_next) (hjk : j ≤ k) :
    IsCoupledHessenberg A B
      (V.submatrix id (Fin.castLE hjk)) (U.submatrix id (Fin.castLE hjk))
      (H.submatrix (Fin.castLE hjk) (Fin.castLE hjk))
      (F.submatrix (Fin.castLE hjk) (Fin.castLE hjk))
      (if hj : 0 < j ∧ j < k then H ⟨j, hj.2⟩ ⟨j - 1, by omega⟩ else h_next)
      (if hj : 0 < j ∧ j < k then V.col ⟨j, hj.2⟩ else v_next)
      (if hj : 0 < j ∧ j < k then F ⟨j, hj.2⟩ ⟨j - 1, by omega⟩ else f_next)
      (if hj : 0 < j ∧ j < k then U.col ⟨j, hj.2⟩ else u_next) := by
  rcases h with ⟨hV, hU, hH, hF, hv_orth, hu_orth, hAU, hBV⟩
  have hsub_hess : ∀ X : Matrix (Fin k) (Fin k) R, X.IsUpperHessenberg →
      (X.submatrix (Fin.castLE hjk) (Fin.castLE hjk)).IsUpperHessenberg := fun X hX ↦ by
    rw [isUpperHessenberg_fin_iff]; intro r s hrs
    exact (isUpperHessenberg_fin_iff.mp hX) _ _ (by simpa using hrs)
  exact ⟨prefix_submatrix_isUnitaryCols hjk hV, prefix_submatrix_isUnitaryCols hjk hU,
    hsub_hess H hH, hsub_hess F hF,
    by split_ifs with hj
       · ext r
         have hne : Fin.castLE hjk r ≠ ⟨j, hj.2⟩ := fun e ↦ by
           have := congrArg Fin.val e; dsimp at this; omega
         simpa [mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, hne] using
           congr_fun (congr_fun (isUnitaryCols_iff.mp hV) (Fin.castLE hjk r)) ⟨j, hj.2⟩
       · ext r; simpa [mulVec, dotProduct] using congr_fun hv_orth (Fin.castLE hjk r),
    by split_ifs with hj
       · ext r
         have hne : Fin.castLE hjk r ≠ ⟨j, hj.2⟩ := fun e ↦ by
           have := congrArg Fin.val e; dsimp at this; omega
         simpa [mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, hne] using
           congr_fun (congr_fun (isUnitaryCols_iff.mp hU) (Fin.castLE hjk r)) ⟨j, hj.2⟩
       · ext r; simpa [mulVec, dotProduct] using congr_fun hu_orth (Fin.castLE hjk r),
    prefix_cross_mul hjk A V U H h_next v_next hH hAU,
    prefix_cross_mul hjk B U V F f_next u_next hF hBV⟩

private lemma prefix_rect_cross_mul {M N R : Type*} {j k : ℕ} [Fintype N] [Semiring R]
    (hjk : j ≤ k) (C : Matrix M N R) (X : Matrix M (Fin (k + 1)) R)
    (Y : Matrix N (Fin (k + 1)) R) (K : Matrix (Fin (k + 1)) (Fin k) R)
    (hK : K.IsRectUpperHessenberg) (hCY : C * Y.firstCols = X * K) :
    C * (Y.submatrix id (Fin.castLE (Nat.succ_le_succ hjk))).firstCols =
      (X.submatrix id (Fin.castLE (Nat.succ_le_succ hjk))) *
        (K.submatrix (Fin.castLE (Nat.succ_le_succ hjk)) (Fin.castLE hjk)) := by
  ext i r
  have hir := congr_fun (congr_fun hCY i) (Fin.castLE hjk r)
  have hlhs : (C * (Y.submatrix id (Fin.castLE (Nat.succ_le_succ hjk))).firstCols) i r =
      (C * Y.firstCols) i (Fin.castLE hjk r) := by
    simp [Matrix.mul_apply, firstCols_apply]
  rw [hlhs, hir, Matrix.mul_apply, Matrix.mul_apply]
  symm
  refine Finset.sum_of_injOn (Fin.castLE (Nat.succ_le_succ hjk))
    (fun a _ b _ hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab))
    (fun _ _ ↦ Finset.mem_univ _) (fun l _ hl ↦ ?_) (fun _ _ ↦ rfl)
  have hlt : j + 1 ≤ (l : ℕ) := by
    by_contra hnot; push Not at hnot
    exact hl ⟨⟨l.1, hnot⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [(isRectUpperHessenberg_iff.mp hK) l (Fin.castLE hjk r) (by dsimp; omega), mul_zero]

/-- Prefix restriction for `Matrix.IsRectCoupledHessenberg`: for `j ≤ k`, restricting `(V, U, H, F)`
to the leading `j + 1` basis columns and `(j + 1) × j` Hessenberg blocks preserves
`Matrix.IsRectCoupledHessenberg`. -/
theorem IsRectCoupledHessenberg.prefix {I J R : Type*} {j k : ℕ}
    [Fintype I] [Fintype J] [Semiring R] [StarRing R]
    {A : Matrix I J R} {B : Matrix J I R}
    {V : Matrix I (Fin (k + 1)) R} {U : Matrix J (Fin (k + 1)) R}
    {H F : Matrix (Fin (k + 1)) (Fin k) R}
    (h : IsRectCoupledHessenberg A B V U H F) (hjk : j ≤ k) :
    IsRectCoupledHessenberg A B
      (V.submatrix id (Fin.castLE (Nat.succ_le_succ hjk)))
      (U.submatrix id (Fin.castLE (Nat.succ_le_succ hjk)))
      (H.submatrix (Fin.castLE (Nat.succ_le_succ hjk)) (Fin.castLE hjk))
      (F.submatrix (Fin.castLE (Nat.succ_le_succ hjk)) (Fin.castLE hjk)) := by
  rcases h with ⟨hV, hU, hH, hF, hAU, hBV⟩
  have hsub_hess : ∀ X : Matrix (Fin (k + 1)) (Fin k) R, X.IsRectUpperHessenberg →
      (X.submatrix (Fin.castLE (Nat.succ_le_succ hjk)) (Fin.castLE hjk)).IsRectUpperHessenberg :=
    fun X hX ↦ isRectUpperHessenberg_iff.mpr fun i' j' hij ↦
      (isRectUpperHessenberg_iff.mp hX) _ _ (by simpa using hij)
  exact ⟨prefix_submatrix_isUnitaryCols (Nat.succ_le_succ hjk) hV,
    prefix_submatrix_isUnitaryCols (Nat.succ_le_succ hjk) hU,
    hsub_hess H hH, hsub_hess F hF,
    prefix_rect_cross_mul hjk A V U H hH hAU, prefix_rect_cross_mul hjk B U V F hF hBV⟩

private lemma isTridiagonal_of_isUpperHessenberg_of_conjTranspose {k : ℕ} {R : Type*}
    [Semiring R] [StarRing R] {H F : Matrix (Fin k) (Fin k) R}
    (hH : H.IsUpperHessenberg) (hF : F.IsUpperHessenberg) (hFH : F = Hᴴ) :
    H.IsTridiagonal ∧ F.IsTridiagonal := by
  have hHF : H = Fᴴ := by rw [hFH, conjTranspose_conjTranspose]
  have htri : ∀ {X Y : Matrix (Fin k) (Fin k) R},
      X.IsUpperHessenberg → Y.IsUpperHessenberg → X = Yᴴ → X.IsTridiagonal := by
    intro X Y hX hY hXY
    rw [isTridiagonal_iff_natAbs]
    intro i j hij
    rcases lt_or_gt_of_ne (by omega : (i : ℕ) ≠ (j : ℕ)) with hilt | hjlt
    · have hij' : (i : ℕ) + 1 < (j : ℕ) := by omega
      rw [hXY, conjTranspose_apply, (isUpperHessenberg_fin_iff.mp hY) j i hij', star_zero]
    · have hji' : (j : ℕ) + 1 < (i : ℕ) := by omega
      exact (isUpperHessenberg_fin_iff.mp hX) i j hji'
  exact ⟨htri hH hF hHF, htri hF hH hFH⟩

/-- **Saunders–Simon–Yip adjoint specialization**: when `B = Aᴴ` in a coupled orthogonal Hessenberg
decomposition, `F = Hᴴ` and both `H` and `F` are tridiagonal. -/
theorem IsCoupledHessenberg.eq_conjTranspose_and_isTridiagonal_of_eq_conjTranspose
    {I J R : Type*} {k : ℕ} [Fintype I] [Fintype J] [CommSemiring R] [StarRing R]
    {A : Matrix I J R} {V : Matrix I (Fin k) R} {U : Matrix J (Fin k) R}
    {H F : Matrix (Fin k) (Fin k) R} {h_next : R} {v_next : I → R} {f_next : R} {u_next : J → R}
    (h : IsCoupledHessenberg A Aᴴ V U H F h_next v_next f_next u_next) :
    F = Hᴴ ∧ H.IsTridiagonal ∧ F.IsTridiagonal := by
  have hFH : F = Hᴴ := by
    rw [← h.conjTranspose_U_mul_B_mul_V, ← h.conjTranspose_V_mul_A_mul_U,
      conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  exact ⟨hFH, isTridiagonal_of_isUpperHessenberg_of_conjTranspose h.2.2.1 h.2.2.2.1 hFH⟩

/-- Rectangular adjoint specialization: when `B = Aᴴ` in `Matrix.IsRectCoupledHessenberg`,
`F.topSquare = H.topSquareᴴ` and both `H.topSquare` and `F.topSquare` are tridiagonal. -/
theorem IsRectCoupledHessenberg.topSquare_eq_conjTranspose_and_isTridiagonal
    {I J R : Type*} {k : ℕ} [Fintype I] [Fintype J] [CommSemiring R] [StarRing R]
    {A : Matrix I J R} {V : Matrix I (Fin (k + 1)) R} {U : Matrix J (Fin (k + 1)) R}
    {H F : Matrix (Fin (k + 1)) (Fin k) R}
    (h : IsRectCoupledHessenberg A Aᴴ V U H F) :
    F.topSquare = H.topSquareᴴ ∧ H.topSquare.IsTridiagonal ∧ F.topSquare.IsTridiagonal := by
  have hFH : F.topSquare = H.topSquareᴴ := by
    rw [← h.conjTranspose_firstCols_U_mul_B_mul_V, ← h.conjTranspose_firstCols_V_mul_A_mul_U,
      conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  exact ⟨hFH, isTridiagonal_of_isUpperHessenberg_of_conjTranspose
    h.2.2.1.topSquare_isUpperHessenberg h.2.2.2.1.topSquare_isUpperHessenberg hFH⟩

end CoupledHessenbergAlgebra

section CoupledHessenbergExistence

private lemma exists_unit_orthogonal_of_lt_card {I 𝕜 : Type*} [Fintype I] [RCLike 𝕜]
    {k : ℕ} (hk : k < Fintype.card I) (V : Matrix I (Fin k) 𝕜) :
    ∃ w : EuclideanSpace 𝕜 I, ‖w‖ = 1 ∧ Vᴴ *ᵥ w.ofLp = 0 := by
  let S : Fin k → EuclideanSpace 𝕜 I := fun j ↦ WithLp.toLp 2 fun i ↦ V i j
  let U : Submodule 𝕜 (EuclideanSpace 𝕜 I) := Submodule.span 𝕜 (Set.range S)
  have hfin_U : Module.finrank 𝕜 U ≤ k :=
    (finrank_span_le_card (R := 𝕜) (Set.range S)).trans
      (by simpa using Finset.card_image_le (f := S) (s := Finset.univ))
  have hU_ne_top : U ≠ ⊤ := fun htop ↦ by
    have h1 : Module.finrank 𝕜 U = Module.finrank 𝕜 (EuclideanSpace 𝕜 I) := by
      rw [htop, finrank_top]
    rw [finrank_euclideanSpace] at h1; omega
  have hU_orth_ne : Uᗮ ≠ ⊥ := fun hbot ↦
    hU_ne_top (by simpa [hbot] using U.orthogonal_orthogonal.symm)
  obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_orth_ne
  let w : EuclideanSpace 𝕜 I := ((‖z‖ : 𝕜)⁻¹) • z
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.mpr hz_ne),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne)]
  refine ⟨w, hw_norm, ?_⟩; ext j
  have hw_orth : @inner 𝕜 _ _ (S j) w = 0 := by
    have hz_orth : @inner 𝕜 _ _ (S j) z = 0 :=
      (Submodule.mem_orthogonal U z).mp hz_mem (S j) (Submodule.subset_span ⟨j, rfl⟩)
    rw [inner_smul_right, hz_orth, mul_zero]
  simpa [S, mulVec, dotProduct, PiLp.inner_apply, mul_comm] using hw_orth

private lemma mulVec_eq_zero_of_conjTranspose_mul_eq_one_and_card_le {I 𝕜 : Type*} {k : ℕ}
    [Fintype I] [RCLike 𝕜] {V : Matrix I (Fin k) 𝕜} (hV : V.IsUnitaryCols)
    (hcard : Fintype.card I ≤ k) {q : I → 𝕜} (hq : Vᴴ *ᵥ q = 0) : q = 0 := by
  classical
  have hsurj : Function.Surjective Vᴴ.mulVecLin := fun y ↦
    ⟨V.mulVecLin y, by simp [mulVec_mulVec, isUnitaryCols_iff.mp hV]⟩
  have heq : Module.finrank 𝕜 (I → 𝕜) = Module.finrank 𝕜 (Fin k → 𝕜) := by
    have hle : k ≤ Fintype.card I := by
      calc k = Module.finrank 𝕜 (Fin k → 𝕜) := by simp
        _ ≤ Module.finrank 𝕜 (I → 𝕜) := LinearMap.finrank_le_finrank_of_surjective hsurj
        _ = Fintype.card I := by simp
    have hcard_eq : Fintype.card I = k := by omega
    simp [hcard_eq]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mpr hsurj
    (by simpa [mulVecLin_apply] using hq)

private lemma normalize_orthogonal_rem {I 𝕜 : Type*} {k : ℕ} [Fintype I] [RCLike 𝕜]
    (hk : k ≤ Fintype.card I) (V : Matrix I (Fin k) 𝕜) (hV : V.IsUnitaryCols) (q : I → 𝕜)
    (hq : Vᴴ *ᵥ q = 0) :
    ∃ (c : 𝕜) (w : I → 𝕜),
      (0 ≤ RCLike.re c ∧ RCLike.im c = 0) ∧
      Vᴴ *ᵥ w = 0 ∧ c • w = q ∧
      ‖WithLp.toLp 2 w‖ = (if k < Fintype.card I then 1 else 0) := by
  by_cases hq0 : q = 0
  · subst hq0
    by_cases hlt : k < Fintype.card I
    · obtain ⟨w, hw1, hw_orth⟩ := exists_unit_orthogonal_of_lt_card hlt V
      exact ⟨0, w.ofLp, by simp, hw_orth, zero_smul _ _, by simp [hlt, hw1]⟩
    · exact ⟨0, 0, by simp, mulVec_zero _, zero_smul _ _, by simp [hlt]⟩
  · have hlt : k < Fintype.card I := by
      by_contra hnot
      exact hq0 (mulVec_eq_zero_of_conjTranspose_mul_eq_one_and_card_le hV (by omega) hq)
    let qL : EuclideanSpace 𝕜 I := WithLp.toLp 2 q
    have hqL_pos : 0 < ‖qL‖ := norm_pos_iff.mpr (fun h0 ↦ hq0 (congr_arg WithLp.ofLp h0))
    let r : ℝ := ‖qL‖
    let w : I → 𝕜 := (r⁻¹ : 𝕜) • q
    have hw_norm : ‖WithLp.toLp 2 w‖ = 1 := by
      change ‖(r⁻¹ : 𝕜) • qL‖ = 1
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hqL_pos, inv_mul_cancel₀ hqL_pos.ne']
    exact ⟨(r : 𝕜), w, ⟨by rw [RCLike.ofReal_re]; exact norm_nonneg _, by simp⟩,
      by rw [mulVec_smul, hq, smul_zero],
      by rw [smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hqL_pos.ne'), one_smul],
      by simp [hlt, hw_norm]⟩

private lemma dotProduct_star_self_eq_one {I 𝕜 : Type*} [Fintype I] [RCLike 𝕜]
    {v : I → 𝕜} (hv : ‖WithLp.toLp 2 v‖ = 1) : dotProduct (star v) v = 1 := by
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = 1 := by rw [hv, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simpa [dotProduct, RCLike.star_def, RCLike.conj_mul] using
    (by exact_mod_cast hsq : ((∑ i : I, ‖v i‖ ^ 2 : ℝ) : 𝕜) = 1)

private lemma coupledHessenberg_halfStep {M N 𝕜 : Type*} {k : ℕ} [Fintype M] [Fintype N] [RCLike 𝕜]
    (hkI : k + 1 ≤ Fintype.card M) (C : Matrix M N 𝕜)
    {X : Matrix M (Fin k) 𝕜} {Y : Matrix N (Fin k) 𝕜} {K : Matrix (Fin k) (Fin k) 𝕜}
    (hX : X.IsUnitaryCols) (hK : K.IsUpperHessenberg)
    (hK_sub : ∀ i j : Fin k, (i : ℕ) = (j : ℕ) + 1 →
      0 ≤ RCLike.re (K i j) ∧ RCLike.im (K i j) = 0)
    {x_next : 𝕜} {vx : M → 𝕜} {y_next : N → 𝕜}
    (hx_orth : Xᴴ *ᵥ vx = 0) (hx_re : 0 ≤ RCLike.re x_next ∧ RCLike.im x_next = 0)
    (hvx_norm : ‖WithLp.toLp 2 vx‖ = 1)
    (hCY : C * Y = X * K + (if hk : 0 < k then
      x_next • vecMulVec vx (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1) else 0)) :
    let X' : Matrix M (Fin (k + 1)) 𝕜 :=
      Matrix.of fun i l ↦ if h : (l : ℕ) < k then X i ⟨l, h⟩ else vx i
    let Y' : Matrix N (Fin (k + 1)) 𝕜 :=
      Matrix.of fun i l ↦ if h : (l : ℕ) < k then Y i ⟨l, h⟩ else y_next i
    ∃ (K' : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜) (x_next' : 𝕜) (vx' : M → 𝕜),
      X'.IsUnitaryCols ∧ K'.IsUpperHessenberg ∧ X'ᴴ *ᵥ vx' = 0 ∧
      (∀ i j : Fin (k + 1), (i : ℕ) = (j : ℕ) + 1 →
        0 ≤ RCLike.re (K' i j) ∧ RCLike.im (K' i j) = 0) ∧
      (0 ≤ RCLike.re x_next' ∧ RCLike.im x_next' = 0) ∧
      ‖WithLp.toLp 2 vx'‖ = (if k + 1 < Fintype.card M then 1 else 0) ∧
      C * Y' = X' * K' + x_next' • vecMulVec vx' (Pi.single (Fin.last k) 1) := by
  intro X' Y'
  have hX' : X'.IsUnitaryCols :=
    appendCol_isUnitaryCols hX hx_orth (dotProduct_star_self_eq_one hvx_norm)
  let col : Fin (k + 1) → 𝕜 := X'ᴴ *ᵥ (C *ᵥ y_next)
  let K' : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜 :=
    Matrix.of fun r c ↦ if hc : (c : ℕ) < k then
      (if hr : (r : ℕ) < k then K ⟨r, hr⟩ ⟨c, hc⟩ else if (c : ℕ) + 1 = k then x_next else 0)
      else col r
  let q : M → 𝕜 := C *ᵥ y_next - X' *ᵥ col
  have hq : X'ᴴ *ᵥ q = 0 := by
    have hproj : X'ᴴ *ᵥ (X' *ᵥ col) = col := by
      rw [mulVec_mulVec, isUnitaryCols_iff.mp hX', one_mulVec]
    rw [mulVec_sub, hproj, sub_self]
  obtain ⟨x_next', vx', hx_re', hvx_orth', hxv', hvx_norm'⟩ :=
    normalize_orthogonal_rem hkI X' hX' q hq
  refine ⟨K', x_next', vx', hX', ?_, hvx_orth', ?_, hx_re', hvx_norm', ?_⟩
  · rw [isUpperHessenberg_fin_iff]; intro i j hij
    simp only [K', Matrix.of_apply]
    split_ifs with hj hi hjk
    · exact (isUpperHessenberg_fin_iff.mp hK) ⟨i, hi⟩ ⟨j, hj⟩ (by dsimp at hij ⊢; omega)
    · exfalso; omega
    · rfl
    · exfalso; have := i.isLt; omega
  · intro i j hij
    simp only [K', Matrix.of_apply]
    split_ifs with hj hi hjk
    · exact hK_sub ⟨i, hi⟩ ⟨j, hj⟩ (by dsimp at hij ⊢; omega)
    · exact hx_re
    · exfalso; have := i.isLt; omega
    · exfalso; have := i.isLt; omega
  · ext i j; by_cases hj : (j : ℕ) < k
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact (Nat.not_lt_zero _ hj).elim
      · have hne : j ≠ Fin.last k := fun e ↦ by rw [e] at hj; simp at hj
        rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
          Pi.single_eq_of_ne hne, mul_zero, mul_zero, add_zero]
        have hCY_ij := congr_fun (congr_fun hCY i) ⟨j, hj⟩
        rw [dite_eq_left_of_eq_true (eq_true hk)] at hCY_ij
        have hC_cast : (C * Y') i j = (C * Y) i ⟨j, hj⟩ := by
          simp [Y', Matrix.mul_apply, hj]
        rw [hC_cast, hCY_ij, Matrix.mul_apply, Fin.sum_univ_castSucc]
        simp only [X', K', Matrix.of_apply, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, hj,
          Fin.val_last, lt_self_iff_false, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
          smul_eq_mul, vecMulVec_apply]
        congr 1; by_cases hjk : (j : ℕ) + 1 = k
        · have hj' : (⟨j, hj⟩ : Fin k) = ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ :=
            Fin.ext (by dsimp; omega)
          simp [hjk, hj', mul_comm]
        · have hj' : (⟨j, hj⟩ : Fin k) ≠ ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ :=
            fun e ↦ hjk (by have := congrArg Fin.val e; dsimp at this; omega)
          simp [hjk, hj']
    · have hj_last : j = Fin.last k := by
        have := j.isLt; simp [Fin.ext_iff]; omega
      subst hj_last
      have hq_i := congr_fun hxv' i
      simp only [Pi.smul_apply, smul_eq_mul, q, Pi.sub_apply] at hq_i
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
        Pi.single_eq_same, mul_one, hq_i]
      have hC_last : (C * Y') i (Fin.last k) = (C *ᵥ y_next) i := by
        simp [Y', Matrix.mul_apply, mulVec, dotProduct]
      have hX_last : (X' * K') i (Fin.last k) = (X' *ᵥ col) i := by
        simp [K', Matrix.mul_apply, mulVec, dotProduct]
      rw [hC_last, hX_last]; ring

/-- **Constructive `k`-step coupled orthogonal Hessenberg existence from prescribed unit vectors**:
for every `1 ≤ k ≤ min |I| |J|` and arbitrary unit vectors `v₀` and `u₀`, there exists a `k`-step
`Matrix.IsCoupledHessenberg` decomposition starting with `v₀` and `u₀`, with nonnegative real
subdiagonal entries and nonnegative real continuation scalars `h_next, f_next`. -/
theorem exists_isCoupledHessenberg_of_unit {I J 𝕜 : Type*} [Fintype I] [Fintype J] [RCLike 𝕜]
    (A : Matrix I J 𝕜) (B : Matrix J I 𝕜) {k : ℕ} (hk : 1 ≤ k)
    (hle : k ≤ min (Fintype.card I) (Fintype.card J))
    (v₀ : EuclideanSpace 𝕜 I) (u₀ : EuclideanSpace 𝕜 J) (hv₀ : ‖v₀‖ = 1) (hu₀ : ‖u₀‖ = 1) :
    ∃ (V : Matrix I (Fin k) 𝕜) (U : Matrix J (Fin k) 𝕜) (H F : Matrix (Fin k) (Fin k) 𝕜)
      (h_next : 𝕜) (v_next : I → 𝕜) (f_next : 𝕜) (u_next : J → 𝕜),
      IsCoupledHessenberg A B V U H F h_next v_next f_next u_next ∧
      V.col ⟨0, hk⟩ = v₀.ofLp ∧ U.col ⟨0, hk⟩ = u₀.ofLp ∧
      (∀ i j : Fin k, (i : ℕ) = (j : ℕ) + 1 → 0 ≤ RCLike.re (H i j) ∧ RCLike.im (H i j) = 0) ∧
      (∀ i j : Fin k, (i : ℕ) = (j : ℕ) + 1 → 0 ≤ RCLike.re (F i j) ∧ RCLike.im (F i j) = 0) ∧
      (0 ≤ RCLike.re h_next ∧ RCLike.im h_next = 0) ∧
      (0 ≤ RCLike.re f_next ∧ RCLike.im f_next = 0) ∧
      ‖WithLp.toLp 2 v_next‖ = (if k < Fintype.card I then 1 else 0) ∧
      ‖WithLp.toLp 2 u_next‖ = (if k < Fintype.card J then 1 else 0) := by
  have hex : ∀ m : ℕ, m ≤ min (Fintype.card I) (Fintype.card J) →
      ∃ (V : Matrix I (Fin m) 𝕜) (U : Matrix J (Fin m) 𝕜) (H F : Matrix (Fin m) (Fin m) 𝕜)
        (h_next : 𝕜) (v_next : I → 𝕜) (f_next : 𝕜) (u_next : J → 𝕜),
        IsCoupledHessenberg A B V U H F h_next v_next f_next u_next ∧
        (∀ hm : 0 < m, V.col ⟨0, hm⟩ = v₀.ofLp ∧ U.col ⟨0, hm⟩ = u₀.ofLp) ∧
        (m = 0 → v_next = v₀.ofLp ∧ u_next = u₀.ofLp) ∧
        (∀ i j : Fin m, (i : ℕ) = (j : ℕ) + 1 → 0 ≤ RCLike.re (H i j) ∧ RCLike.im (H i j) = 0) ∧
        (∀ i j : Fin m, (i : ℕ) = (j : ℕ) + 1 → 0 ≤ RCLike.re (F i j) ∧ RCLike.im (F i j) = 0) ∧
        (0 ≤ RCLike.re h_next ∧ RCLike.im h_next = 0) ∧
        (0 ≤ RCLike.re f_next ∧ RCLike.im f_next = 0) ∧
        ‖WithLp.toLp 2 v_next‖ = (if m < Fintype.card I then 1 else 0) ∧
        ‖WithLp.toLp 2 u_next‖ = (if m < Fintype.card J then 1 else 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0I : 0 < Fintype.card I := Nat.pos_of_ne_zero fun h0 ↦ by
        have hvz : v₀ = 0 := by ext i; exact (Fintype.card_eq_zero_iff.mp h0).elim i
        rw [hvz, norm_zero] at hv₀; exact zero_ne_one hv₀
      have h0J : 0 < Fintype.card J := Nat.pos_of_ne_zero fun h0 ↦ by
        have huz : u₀ = 0 := by ext j; exact (Fintype.card_eq_zero_iff.mp h0).elim j
        rw [huz, norm_zero] at hu₀; exact zero_ne_one hu₀
      refine ⟨Matrix.of fun _ j ↦ Fin.elim0 j, Matrix.of fun _ j ↦ Fin.elim0 j,
        Matrix.of fun i _ ↦ Fin.elim0 i, Matrix.of fun i _ ↦ Fin.elim0 i,
        0, v₀.ofLp, 0, u₀.ofLp, ?_, fun h0 ↦ absurd h0 (Nat.not_lt_zero 0), fun _ ↦ ⟨rfl, rfl⟩,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp, by simp,
        by simp [h0I, hv₀], by simp [h0J, hu₀]⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [isUnitaryCols_iff]; ext i; exact Fin.elim0 i
      · rw [isUnitaryCols_iff]; ext i; exact Fin.elim0 i
      · rw [isUpperHessenberg_fin_iff]; intro i; exact Fin.elim0 i
      · rw [isUpperHessenberg_fin_iff]; intro i; exact Fin.elim0 i
      · ext i; exact Fin.elim0 i
      · ext i; exact Fin.elim0 i
      · ext i j; exact Fin.elim0 j
      · ext i j; exact Fin.elim0 j
    | succ m ih =>
      intro hm
      have hmI : m < Fintype.card I := lt_of_lt_of_le (Nat.lt_succ_self m)
        (hm.trans (min_le_left _ _))
      have hmJ : m < Fintype.card J := lt_of_lt_of_le (Nat.lt_succ_self m)
        (hm.trans (min_le_right _ _))
      obtain ⟨V, U, H, F, h_next, v_next, f_next, u_next, hCH, h0pos, h0eq, hH_sub, hF_sub,
          hh_re, hf_re, hv_norm, hu_norm⟩ := ih (Nat.le_of_succ_le hm)
      simp only [hmI, ↓reduceIte] at hv_norm
      simp only [hmJ, ↓reduceIte] at hu_norm
      obtain ⟨H', h_next', v_next', hV', hH', hv_orth', hH_sub', hh_re', hv_norm', hAU'⟩ :=
        coupledHessenberg_halfStep (hm.trans (min_le_left _ _)) A hCH.1 hCH.2.2.1 hH_sub
          hCH.2.2.2.2.1 hh_re hv_norm hCH.2.2.2.2.2.2.1
      obtain ⟨F', f_next', u_next', hU', hF', hu_orth', hF_sub', hf_re', hu_norm', hBV'⟩ :=
        coupledHessenberg_halfStep (hm.trans (min_le_right _ _)) B hCH.2.1 hCH.2.2.2.1 hF_sub
          hCH.2.2.2.2.2.1 hf_re hu_norm hCH.2.2.2.2.2.2.2
      have hlast_eq : (Fin.last m : Fin (m + 1)) =
          ⟨m + 1 - 1, Nat.sub_one_lt_of_lt (Nat.succ_pos m)⟩ := rfl
      refine ⟨_, _, H', F', h_next', v_next', f_next', u_next',
        ⟨hV', hU', hH', hF', hv_orth', hu_orth', ?_, ?_⟩,
        fun _ ↦ ?_, fun h0 ↦ absurd h0 (Nat.succ_ne_zero m), hH_sub', hF_sub', hh_re', hf_re',
        hv_norm', hu_norm'⟩
      · rw [dite_eq_left_of_eq_true (eq_true (Nat.succ_pos m)), ← hlast_eq]; exact hAU'
      · rw [dite_eq_left_of_eq_true (eq_true (Nat.succ_pos m)), ← hlast_eq]; exact hBV'
      · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · obtain ⟨hv0, hu0⟩ := h0eq rfl
          exact ⟨by ext i; simp [col_apply, hv0], by ext j; simp [col_apply, hu0]⟩
        · obtain ⟨hv0, hu0⟩ := h0pos hm_pos
          exact ⟨by ext i; have h := congr_fun hv0 i; simp [col_apply, hm_pos, ← h],
            by ext j; have h := congr_fun hu0 j; simp [col_apply, hm_pos, ← h]⟩
  obtain ⟨V, U, H, F, h_next, v_next, f_next, u_next, hCH, h0pos, -, hH_sub, hF_sub, hh_re,
      hf_re, hv_norm, hu_norm⟩ := hex k hle
  obtain ⟨hV0, hU0⟩ := h0pos hk
  exact ⟨V, U, H, F, h_next, v_next, f_next, u_next, hCH, hV0, hU0, hH_sub, hF_sub, hh_re,
    hf_re, hv_norm, hu_norm⟩

/-- **Coupled orthogonal Hessenberg reduction theorem** (`RCLike` generalization of
Montoison–Orban): for any `A : Matrix I J 𝕜` and `B : Matrix J I 𝕜` with `p = min |I| |J|`,
there exist `V : Matrix I (Fin p) 𝕜` and `U : Matrix J (Fin p) 𝕜` with unitary columns and upper
Hessenberg `H, F : Matrix (Fin p) (Fin p) 𝕜` with nonnegative real subdiagonal entries such that
`Vᴴ * A * U = H` and `Uᴴ * B * V = F`. -/
theorem exists_coupled_hessenberg {I J 𝕜 : Type*} [Fintype I] [Fintype J] [RCLike 𝕜]
    (A : Matrix I J 𝕜) (B : Matrix J I 𝕜) :
    let p := min (Fintype.card I) (Fintype.card J)
    ∃ (V : Matrix I (Fin p) 𝕜) (U : Matrix J (Fin p) 𝕜) (H F : Matrix (Fin p) (Fin p) 𝕜),
      V.IsUnitaryCols ∧ U.IsUnitaryCols ∧ H.IsUpperHessenberg ∧ F.IsUpperHessenberg ∧
      (∀ i j : Fin p, (i : ℕ) = (j : ℕ) + 1 → 0 ≤ RCLike.re (H i j) ∧ RCLike.im (H i j) = 0) ∧
      (∀ i j : Fin p, (i : ℕ) = (j : ℕ) + 1 → 0 ≤ RCLike.re (F i j) ∧ RCLike.im (F i j) = 0) ∧
      Vᴴ * A * U = H ∧ Uᴴ * B * V = F := by
  classical
  intro p
  rcases Nat.eq_zero_or_pos p with hp0 | hp_pos
  · refine ⟨Matrix.of fun _ j ↦ Fin.elim0 (hp0 ▸ j), Matrix.of fun _ j ↦ Fin.elim0 (hp0 ▸ j),
      Matrix.of fun i _ ↦ Fin.elim0 (hp0 ▸ i), Matrix.of fun i _ ↦ Fin.elim0 (hp0 ▸ i),
      ?_, ?_, ?_, ?_, fun i ↦ Fin.elim0 (hp0 ▸ i), fun i ↦ Fin.elim0 (hp0 ▸ i), ?_, ?_⟩
    · rw [isUnitaryCols_iff]; ext i; exact Fin.elim0 (hp0 ▸ i)
    · rw [isUnitaryCols_iff]; ext i; exact Fin.elim0 (hp0 ▸ i)
    · rw [isUpperHessenberg_fin_iff]; intro i; exact Fin.elim0 (hp0 ▸ i)
    · rw [isUpperHessenberg_fin_iff]; intro i; exact Fin.elim0 (hp0 ▸ i)
    · ext i; exact Fin.elim0 (hp0 ▸ i)
    · ext i; exact Fin.elim0 (hp0 ▸ i)
  · have hI : 0 < Fintype.card I := lt_of_lt_of_le hp_pos (min_le_left _ _)
    have hJ : 0 < Fintype.card J := lt_of_lt_of_le hp_pos (min_le_right _ _)
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hI
    obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hJ
    let v₀ : EuclideanSpace 𝕜 I := EuclideanSpace.single i₀ 1
    let u₀ : EuclideanSpace 𝕜 J := EuclideanSpace.single j₀ 1
    obtain ⟨V, U, H, F, h_next, v_next, f_next, u_next, hCH, -, -, hH_sub, hF_sub, -⟩ :=
      exists_isCoupledHessenberg_of_unit A B hp_pos le_rfl v₀ u₀ (by simp [v₀]) (by simp [u₀])
    exact ⟨V, U, H, F, hCH.1, hCH.2.1, hCH.2.2.1, hCH.2.2.2.1, hH_sub, hF_sub,
      hCH.conjTranspose_V_mul_A_mul_U, hCH.conjTranspose_U_mul_B_mul_V⟩

/-- **Constructive `(k + 1) × k` rectangular coupled orthogonal Hessenberg reduction**: for
`k + 1 ≤ min |I| |J|` and arbitrary unit starting vectors `v₀, u₀`, there exist `V, U` of width
`k + 1` and rectangular upper Hessenberg `H, F` satisfying `Matrix.IsRectCoupledHessenberg` with
nonnegative real subdiagonal entries and first columns `v₀, u₀`. -/
theorem exists_isRectCoupledHessenberg_of_unit {I J 𝕜 : Type*} [Fintype I] [Fintype J] [RCLike 𝕜]
    (A : Matrix I J 𝕜) (B : Matrix J I 𝕜) {k : ℕ} (hk : 0 < k)
    (hle : k + 1 ≤ min (Fintype.card I) (Fintype.card J))
    (v₀ : EuclideanSpace 𝕜 I) (u₀ : EuclideanSpace 𝕜 J) (hv₀ : ‖v₀‖ = 1) (hu₀ : ‖u₀‖ = 1) :
    ∃ (V : Matrix I (Fin (k + 1)) 𝕜) (U : Matrix J (Fin (k + 1)) 𝕜)
      (H F : Matrix (Fin (k + 1)) (Fin k) 𝕜),
      IsRectCoupledHessenberg A B V U H F ∧
      V.col 0 = v₀.ofLp ∧ U.col 0 = u₀.ofLp ∧
      (∀ (i : Fin (k + 1)) (j : Fin k), (i : ℕ) = (j : ℕ) + 1 →
        0 ≤ RCLike.re (H i j) ∧ RCLike.im (H i j) = 0) ∧
      (∀ (i : Fin (k + 1)) (j : Fin k), (i : ℕ) = (j : ℕ) + 1 →
        0 ≤ RCLike.re (F i j) ∧ RCLike.im (F i j) = 0) := by
  have hkI : k < Fintype.card I :=
    lt_of_lt_of_le (Nat.lt_succ_self k) (hle.trans (min_le_left _ _))
  have hkJ : k < Fintype.card J :=
    lt_of_lt_of_le (Nat.lt_succ_self k) (hle.trans (min_le_right _ _))
  obtain ⟨V, U, H, F, h_next, v_next, f_next, u_next, hCH, hV0, hU0, hH_sub, hF_sub, hh_re,
      hf_re, hv_norm, hu_norm⟩ :=
    exists_isCoupledHessenberg_of_unit A B hk (le_trans (Nat.le_succ k) hle) v₀ u₀ hv₀ hu₀
  simp only [hkI, ↓reduceIte] at hv_norm
  simp only [hkJ, ↓reduceIte] at hu_norm
  obtain ⟨V_ext, U_ext, H_ext, F_ext, hVf, hUf, -, -, hHt, hFt, hH_last, hF_last, hRCH⟩ :=
    hCH.exists_isRectCoupledHessenberg (dotProduct_star_self_eq_one hv_norm)
      (dotProduct_star_self_eq_one hu_norm)
  refine ⟨V_ext, U_ext, H_ext, F_ext, hRCH, ?_, ?_, ?_, ?_⟩
  · ext i; have h0 := congr_fun hV0 i; simpa [← hVf, firstCols_apply, col_apply] using h0
  · ext j; have h0 := congr_fun hU0 j; simpa [← hUf, firstCols_apply, col_apply] using h0
  · intro i j hij; induction i using Fin.lastCases with
    | last => rw [hH_last j]; simp [show (j : ℕ) + 1 = k by simp at hij; omega]; exact hh_re
    | cast i' =>
      have hsub := congr_fun (congr_fun hHt i') j
      rw [topSquare_apply] at hsub; rw [hsub]; exact hH_sub i' j (by simpa using hij)
  · intro i j hij; induction i using Fin.lastCases with
    | last => rw [hF_last j]; simp [show (j : ℕ) + 1 = k by simp at hij; omega]; exact hf_re
    | cast i' =>
      have hsub := congr_fun (congr_fun hFt i') j
      rw [topSquare_apply] at hsub; rw [hsub]; exact hF_sub i' j (by simpa using hij)

end CoupledHessenbergExistence

section CoupledHessenbergWitnesses

/-- Concrete active non-adjoint witness (`k = 2` on `Fin 3`, `B ≠ Aᴴ`) and negative witness for
`Matrix.IsCoupledHessenberg`. -/
theorem exists_isCoupledHessenberg_and_not_fin_three :
    (∃ (A B : Matrix (Fin 3) (Fin 3) ℝ) (V U : Matrix (Fin 3) (Fin 2) ℝ)
        (H F : Matrix (Fin 2) (Fin 2) ℝ) (h_next : ℝ) (v_next : Fin 3 → ℝ)
        (f_next : ℝ) (u_next : Fin 3 → ℝ),
      B ≠ Aᴴ ∧ H ≠ 0 ∧ F ≠ 0 ∧ h_next ≠ 0 ∧ f_next ≠ 0 ∧
      IsCoupledHessenberg A B V U H F h_next v_next f_next u_next) ∧
    (∃ (A B : Matrix (Fin 3) (Fin 3) ℝ) (V U : Matrix (Fin 3) (Fin 2) ℝ)
        (H F : Matrix (Fin 2) (Fin 2) ℝ) (h_next : ℝ) (v_next : Fin 3 → ℝ)
        (f_next : ℝ) (u_next : Fin 3 → ℝ),
      ¬ IsCoupledHessenberg A B V U H F h_next v_next f_next u_next) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 1, 0], ![1, 3, 1], ![0, 1, 0]]
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![4, 2, 0], ![0, 5, 0], ![0, 1, 0]]
  let V : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 3]]
  let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 2], ![0, 5]]
  let e₂ : Fin 3 → ℝ := Pi.single 2 1
  have hBne : B ≠ Aᴴ := fun h ↦ by
    have h10 := congr_fun (congr_fun h 1) 0
    simp [A, B] at h10
  have hHne : H ≠ 0 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0; simp [H] at h00
  have hFne : F ≠ 0 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0; simp [F] at h00
  have hpos : IsCoupledHessenberg A B V V H F 1 e₂ 1 e₂ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [isUnitaryCols_iff]; ext i j
      fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [isUnitaryCols_iff]; ext i j
      fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [isUpperHessenberg_fin_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · rw [isUpperHessenberg_fin_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · ext i; fin_cases i <;> simp [V, e₂, mulVec, dotProduct, Fin.sum_univ_three]
    · ext i; fin_cases i <;> simp [V, e₂, mulVec, dotProduct, Fin.sum_univ_three]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, V, H, e₂, Matrix.mul_apply, vecMulVec_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [B, V, F, e₂, Matrix.mul_apply, vecMulVec_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  have hneg : ¬ IsCoupledHessenberg A B V V H F 0 e₂ 1 e₂ := fun h ↦ by
    have h21 := congr_fun (congr_fun h.2.2.2.2.2.2.1 2) 1
    simp [A, V, H, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] at h21
  exact ⟨⟨A, B, V, V, H, F, 1, e₂, 1, e₂, hBne, hHne, hFne, one_ne_zero, one_ne_zero, hpos⟩,
    ⟨A, B, V, V, H, F, 0, e₂, 1, e₂, hneg⟩⟩

/-- Concrete active positive and negative witnesses for `Matrix.IsRectCoupledHessenberg` on
`Fin 2`. -/
theorem exists_isRectCoupledHessenberg_and_not_fin_two :
    (∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (V U : Matrix (Fin 2) (Fin 2) ℝ)
        (H F : Matrix (Fin 2) (Fin 1) ℝ),
      A ≠ 0 ∧ B ≠ 0 ∧ H ≠ 0 ∧ F ≠ 0 ∧ IsRectCoupledHessenberg A B V U H F) ∧
    (∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (V U : Matrix (Fin 2) (Fin 2) ℝ)
        (H F : Matrix (Fin 2) (Fin 1) ℝ),
      ¬ IsRectCoupledHessenberg A B V U H F) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![3, 4]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5, 6], ![7, 8]]
  let H : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![3]]
  let F : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![5], ![7]]
  have hpos : IsRectCoupledHessenberg A B 1 1 H F := by
    refine ⟨isUnitaryCols_one, isUnitaryCols_one, ?_, ?_, ?_, ?_⟩
    · rw [isRectUpperHessenberg_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · rw [isRectUpperHessenberg_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · have hcs : (Fin.castSucc (0 : Fin 1) : Fin 2) = 0 := rfl
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, H, Matrix.mul_apply, firstCols_apply, Matrix.one_apply, hcs]
    · have hcs : (Fin.castSucc (0 : Fin 1) : Fin 2) = 0 := rfl
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [B, F, Matrix.mul_apply, firstCols_apply, Matrix.one_apply, hcs]
  have hneg : ¬ IsRectCoupledHessenberg A B 0 1 H F := fun h ↦ not_isUnitaryCols_zero h.1
  exact ⟨⟨A, B, 1, 1, H, F,
    fun h ↦ by have h0 := congr_fun (congr_fun h 0) 0; simp [A] at h0,
    fun h ↦ by have h0 := congr_fun (congr_fun h 0) 0; simp [B] at h0,
    fun h ↦ by have h0 := congr_fun (congr_fun h 0) 0; simp [H] at h0,
    fun h ↦ by have h0 := congr_fun (congr_fun h 0) 0; simp [F] at h0, hpos⟩,
    ⟨A, B, 0, 1, H, F, hneg⟩⟩

/-- Concrete active adjoint tridiagonalization witness on `Fin 3` over both `ℝ` and `ℂ` for
`IsCoupledHessenberg.eq_conjTranspose_and_isTridiagonal_of_eq_conjTranspose`. -/
theorem exists_isCoupledHessenberg_conjTranspose_tridiagonal_fin_three :
    (∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (V U : Matrix (Fin 3) (Fin 2) ℝ)
        (H F : Matrix (Fin 2) (Fin 2) ℝ) (h_next : ℝ) (v_next : Fin 3 → ℝ)
        (f_next : ℝ) (u_next : Fin 3 → ℝ),
      A ≠ Aᴴ ∧ H ≠ 0 ∧ F = Hᴴ ∧ H.IsTridiagonal ∧ F.IsTridiagonal ∧
      IsCoupledHessenberg A Aᴴ V U H F h_next v_next f_next u_next) ∧
    (∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (V U : Matrix (Fin 3) (Fin 2) ℂ)
        (H F : Matrix (Fin 2) (Fin 2) ℂ) (h_next : ℂ) (v_next : Fin 3 → ℂ)
        (f_next : ℂ) (u_next : Fin 3 → ℂ),
      A ≠ Aᴴ ∧ H ≠ 0 ∧ F = Hᴴ ∧ H.IsTridiagonal ∧ F.IsTridiagonal ∧
      IsCoupledHessenberg A Aᴴ V U H F h_next v_next f_next u_next) := by
  have hwit : ∀ {𝕜 : Type} [CommRing 𝕜] [StarRing 𝕜] [CharZero 𝕜] (c : 𝕜) (hc0 : c ≠ 0),
      ∃ (A : Matrix (Fin 3) (Fin 3) 𝕜) (V U : Matrix (Fin 3) (Fin 2) 𝕜)
        (H F : Matrix (Fin 2) (Fin 2) 𝕜) (h_next : 𝕜) (v_next : Fin 3 → 𝕜)
        (f_next : 𝕜) (u_next : Fin 3 → 𝕜),
        A ≠ Aᴴ ∧ H ≠ 0 ∧ F = Hᴴ ∧ H.IsTridiagonal ∧ F.IsTridiagonal ∧
        IsCoupledHessenberg A Aᴴ V U H F h_next v_next f_next u_next := by
    intro 𝕜 _ _ _ c hc0
    let A : Matrix (Fin 3) (Fin 3) 𝕜 := Matrix.of ![![2, c, 0], ![3, 4, 1], ![0, 5, 6]]
    let V : Matrix (Fin 3) (Fin 2) 𝕜 := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
    let H : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![2, c], ![3, 4]]
    let e₂ : Fin 3 → 𝕜 := Pi.single 2 1
    have hCH : IsCoupledHessenberg A Aᴴ V V H Hᴴ 5 e₂ 1 e₂ := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [isUnitaryCols_iff]; ext i j
        fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_three]
      · rw [isUnitaryCols_iff]; ext i j
        fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_three]
      · rw [isUpperHessenberg_fin_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
      · rw [isUpperHessenberg_fin_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
      · ext i; fin_cases i <;> simp [V, e₂, mulVec, dotProduct, Fin.sum_univ_three]
      · ext i; fin_cases i <;> simp [V, e₂, mulVec, dotProduct, Fin.sum_univ_three]
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [A, V, H, e₂, Matrix.mul_apply, vecMulVec_apply,
            Fin.sum_univ_three, Fin.sum_univ_two]
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [A, V, H, e₂, Matrix.mul_apply, vecMulVec_apply,
            Fin.sum_univ_three, Fin.sum_univ_two]
    obtain ⟨hFH, hHt, hFt⟩ := hCH.eq_conjTranspose_and_isTridiagonal_of_eq_conjTranspose
    refine ⟨A, V, V, H, Hᴴ, 5, e₂, 1, e₂, fun h ↦ ?_, fun h ↦ ?_, hFH, hHt, hFt, hCH⟩
    · have h21 := congr_fun (congr_fun h 2) 1
      simp [A] at h21
    · exact hc0 (by simpa [H] using congr_fun (congr_fun h 0) 1)
  exact ⟨hwit (1 : ℝ) one_ne_zero, hwit Complex.I Complex.I_ne_zero⟩

end CoupledHessenbergWitnesses

end Matrix
