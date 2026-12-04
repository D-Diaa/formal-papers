module

public import PaperLib.LinearAlgebra.Matrix.BinomialTransform.Pascal
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Binomial Transforms and the Global Anti-Diagonal Eigenvalue Property

Reusable theory of the binomial transform `H^λ = B(n) * Diag(λ) * B(n)⁻¹`
(`Matrix.binomialTransform`), eigenspace diagonalizability (`Matrix.IsEigenspaceDiagonalizable`),
the anti-diagonal eigenvalue property (`Matrix.IsAntiDiagEigenvalue`), and its global hereditary
strengthening on leading principal submatrices (`Matrix.IsGlobalAntiDiagEigenvalue`).

## Main declarations

* `Matrix.binomialTransform`, `Matrix.binomialTransform_apply_of_le`,
  `Matrix.binomialTransform_isLowerTriangular`, `Matrix.binomialTransform_diag`,
  `Matrix.binomialTransform_submatrix_castLE`, `Matrix.binomialTransform_mulVec_binomialCol`,
  `Matrix.binomialTransform_mul`, `Matrix.binomialTransform_one`,
  `Matrix.eq_binomialTransform_of_mulVec_binomialCol`, `Matrix.eq_binomialTransform_of_apply_of_le`,
  `Matrix.binomialTransform_tfae`.
* `Matrix.IsEigenspaceDiagonalizable`, `Matrix.isEigenspaceDiagonalizable_iff_exists_conj_diagonal`,
  `Matrix.isEigenspaceDiagonalizable_binomialTransform`.
* `Matrix.IsAntiDiagEigenvalue`, `Matrix.IsGlobalAntiDiagEigenvalue`,
  `Matrix.IsGlobalAntiDiagEigenvalue.isAntiDiagEigenvalue`.
* `Matrix.conj_binomialTransform_mul_exchangeMatrix_apply`,
  `Matrix.conj_binomialTransform_mul_exchangeMatrix_isUpperTriangular`,
  `Matrix.conj_binomialTransform_mul_exchangeMatrix_diag`,
  `Matrix.binomialTransform_mul_exchange_binomialCol_mem_span`,
  `Matrix.binomialTransform_mul_exchange_binomialCol_mem`,
  `Matrix.binomialTransform_mul_exchange_not_mem_polyEval_zero`,
  `Matrix.exists_binomialTransform_mul_exchange_not_mem_polyEval_zero`,
  `Matrix.binomialTransform_mul_exchange_mapsTo_polyEvalSubspace`,
  `Matrix.binomialTransform_mul_exchange_sub_smul_mem_polyEval`,
  `Matrix.binomialTransform_mul_exchange_mapQ_polyEvalSubspace`,
  `Matrix.isAntiDiagEigenvalue_binomialTransform`,
  `Matrix.isGlobalAntiDiagEigenvalue_binomialTransform`.
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial

namespace Matrix

/-! ### 1. Binomial transform and four-way characterization -/

section BinomialTransform

/-- The binomial transform `H^λ = B(n) * Diag(λ) * B(n)⁻¹` associated to `lam : Fin n → R`. -/
def binomialTransform (n : ℕ) {R : Type*} [CommRing R] (lam : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  pascalMatrix n R * Matrix.diagonal lam * pascalMatrixInv n R

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Definitional unfolding of `Matrix.binomialTransform`. -/
theorem binomialTransform_def (n : ℕ) (lam : Fin n → R) :
    binomialTransform n lam = pascalMatrix n R * Matrix.diagonal lam * pascalMatrixInv n R := rfl

@[simp, grind =] theorem binomialTransform_apply (lam : Fin n → R) (x y : Fin n) :
    binomialTransform n lam x y = ∑ w : Fin n,
      (x.1.choose w.1 : R) * lam w * ((-1 : R) ^ (w.1 + y.1) * (w.1.choose y.1 : R)) := by
  rw [binomialTransform_def, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [Matrix.mul_diagonal, pascalMatrix_apply, pascalMatrixInv_apply]

/-- Lower-triangular entry formula for `Matrix.binomialTransform` when `y.1 ≤ x.1`. -/
theorem binomialTransform_apply_of_le (lam : Fin n → R) {x y : Fin n} (hyx : y.1 ≤ x.1) :
    binomialTransform n lam x y = (x.1.choose y.1 : R) *
      ∑ e ∈ Finset.range (x.1 - y.1 + 1), (-1 : R) ^ e * ((x.1 - y.1).choose e : R) *
        (if h : y.1 + e < n then lam ⟨y.1 + e, h⟩ else 0) := by
  rw [binomialTransform_apply]
  let f : ℕ → R := fun w ↦ if hw : w < n then (-1 : R) ^ (w + y.1) * lam ⟨w, hw⟩ else 0
  have hrew : (∑ w : Fin n, (x.1.choose w.1 : R) * lam w *
      ((-1 : R) ^ (w.1 + y.1) * (w.1.choose y.1 : R))) =
      ∑ w : Fin n, (x.1.choose w.1 : R) * (w.1.choose y.1 : R) * f w.1 :=
    Finset.sum_congr rfl fun w _ ↦ by simp only [f, w.2, ↓reduceDIte]; ring
  rw [hrew, show (∑ w : Fin n, (x.1.choose w.1 : R) * (w.1.choose y.1 : R) * f w.1) =
      (x.1.choose y.1 : R) * ∑ e ∈ Finset.range (x.1 - y.1 + 1),
        ((x.1 - y.1).choose e : R) * (if y.1 + e < n then f (y.1 + e) else 0) from by
    have hxlt : x.1 < n := x.2
    have hsum : (∑ w : Fin n, (x.1.choose w.1 : R) * (w.1.choose y.1 : R) * f w.1) =
        ∑ w ∈ Finset.Icc y.1 x.1, (x.1.choose w : R) * (w.choose y.1 : R) * f w := by
      rw [Fin.sum_univ_eq_sum_range (fun w ↦ (x.1.choose w : R) * (w.choose y.1 : R) * f w) n]
      symm
      refine Finset.sum_subset (fun w hw ↦ Finset.mem_range.mpr (by
        rw [Finset.mem_Icc] at hw; omega)) (fun w _ hw ↦ ?_)
      rw [Finset.mem_Icc, not_and_or, not_le] at hw
      rcases hw with hwy | hxw
      · simp [Nat.choose_eq_zero_of_lt hwy]
      · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hxw)]
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_bij (fun w _ ↦ w - y.1)
      (fun w hw ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hw; omega))
      (fun w₁ hw₁ w₂ hw₂ h ↦ by rw [Finset.mem_Icc] at hw₁ hw₂; omega)
      (fun e he ↦ ⟨y.1 + e, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at he; omega), by omega⟩)
      (fun w hw ↦ ?_)
    rw [Finset.mem_Icc] at hw
    have hwn : w < n := by omega
    have hcm := congrArg (Nat.cast (R := R)) (Nat.choose_mul hw.1 (n := x.1))
    push_cast at hcm
    simp only [Nat.add_sub_cancel' hw.1, hwn, ↓reduceIte, hcm, mul_assoc]]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have he' := Finset.mem_range.mp he; have := x.2; have hlt : y.1 + e < n := by omega
  have hpow : (-1 : R) ^ (y.1 + e + y.1) = (-1 : R) ^ e := by
    rw [show y.1 + e + y.1 = e + 2 * y.1 by omega, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  simp only [f, hlt, ↓reduceIte, ↓reduceDIte, hpow]; ring

/-- Every binomial transform `Matrix.binomialTransform n lam` is lower-triangular. -/
theorem binomialTransform_isLowerTriangular (lam : Fin n → R) :
    (binomialTransform n lam).IsLowerTriangular :=
  ((pascalMatrix_isLowerTriangular n R).mul (blockTriangular_diagonal lam)).mul
    (pascalMatrixInv_isLowerTriangular n R)

/-- The diagonal entries of `Matrix.binomialTransform n lam` are `lam x`. -/
theorem binomialTransform_diag (lam : Fin n → R) (x : Fin n) :
    binomialTransform n lam x x = lam x := by rw [binomialTransform_apply_of_le lam le_rfl]; simp

/-- Leading principal submatrix restriction preserves binomial transforms. -/
theorem binomialTransform_submatrix_castLE {m : ℕ} (hm : m ≤ n) (lam : Fin n → R) :
    (binomialTransform n lam).submatrix (Fin.castLE hm) (Fin.castLE hm) =
      binomialTransform m (lam ∘ Fin.castLE hm) := by
  ext x y
  by_cases hyx : y.1 ≤ x.1
  · simp only [Matrix.submatrix_apply]
    rw [binomialTransform_apply_of_le lam (by simpa using hyx),
      binomialTransform_apply_of_le (lam ∘ Fin.castLE hm) hyx]
    congr 1; refine Finset.sum_congr rfl fun e he ↦ ?_
    have he' := Finset.mem_range.mp he; have := x.2
    simp only [show y.1 + e < m by omega, show (Fin.castLE hm y).1 + e < n by
      simp only [Fin.val_castLE]; omega, ↓reduceDIte]; rfl
  · have hlt : OrderDual.toDual y < OrderDual.toDual x :=
      OrderDual.toDual_lt_toDual.mpr (Fin.lt_def.mpr (Nat.lt_of_not_ge hyx))
    rw [Matrix.submatrix_apply, binomialTransform_isLowerTriangular lam hlt,
      binomialTransform_isLowerTriangular (lam ∘ Fin.castLE hm) hlt]

/-- Each Pascal column `v(d)` is an eigenvector of `Matrix.binomialTransform n lam` with
eigenvalue `lam d`. -/
theorem binomialTransform_mulVec_binomialCol (lam : Fin n → R) (d : Fin n) :
    binomialTransform n lam *ᵥ binomialCol n R d.1 = lam d • binomialCol n R d.1 := by
  rw [← pascalMatrix_mulVec_single, binomialTransform_def, Matrix.mulVec_mulVec,
    Matrix.mul_assoc (pascalMatrix n R * diagonal lam), pascalMatrixInv_mul_pascalMatrix,
    Matrix.mul_one, ← Matrix.mulVec_mulVec]
  have hdiag : diagonal lam *ᵥ Pi.single d 1 = lam d • Pi.single d 1 := by
    ext i; simp [Matrix.mulVec_diagonal, Pi.single_apply]; split_ifs with h <;> simp [h]
  rw [hdiag, Matrix.mulVec_smul]

/-- Multiplying two binomial transforms multiplies their eigenvalue vectors pointwise. -/
theorem binomialTransform_mul (lam₁ lam₂ : Fin n → R) :
    binomialTransform n lam₁ * binomialTransform n lam₂ = binomialTransform n (lam₁ * lam₂) := by
  simp only [binomialTransform_def]
  calc pascalMatrix n R * diagonal lam₁ * pascalMatrixInv n R *
        (pascalMatrix n R * diagonal lam₂ * pascalMatrixInv n R)
      = pascalMatrix n R * diagonal lam₁ *
          ((pascalMatrixInv n R * pascalMatrix n R) * diagonal lam₂) * pascalMatrixInv n R := by
            simp only [Matrix.mul_assoc]
    _ = pascalMatrix n R * (diagonal lam₁ * diagonal lam₂) * pascalMatrixInv n R := by
          rw [pascalMatrixInv_mul_pascalMatrix, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = pascalMatrix n R * diagonal (lam₁ * lam₂) * pascalMatrixInv n R := by
          rw [diagonal_mul_diagonal]; rfl

/-- The binomial transform of the constant-`1` vector is the identity matrix. -/
theorem binomialTransform_one : binomialTransform n (1 : Fin n → R) = 1 := by
  simp [binomialTransform_def, pascalMatrix_mul_pascalMatrixInv]

/-- Any matrix satisfying `L *ᵥ v(d) = lam d • v(d)` for all `d : Fin n` equals
`Matrix.binomialTransform n lam`. -/
theorem eq_binomialTransform_of_mulVec_binomialCol {L : Matrix (Fin n) (Fin n) R}
    {lam : Fin n → R} (h : ∀ d : Fin n, L *ᵥ binomialCol n R d.1 = lam d • binomialCol n R d.1) :
    L = binomialTransform n lam := by
  have hLB : L * pascalMatrix n R = pascalMatrix n R * Matrix.diagonal lam := by
    ext x d
    have hd := congrFun (h d) x
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simpa only [Matrix.mulVec, dotProduct, pascalMatrix_apply, binomialCol_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm (lam d)] using hd
  calc L = (L * pascalMatrix n R) * pascalMatrixInv n R := by
            rw [Matrix.mul_assoc, pascalMatrix_mul_pascalMatrixInv, Matrix.mul_one]
    _ = pascalMatrix n R * Matrix.diagonal lam * pascalMatrixInv n R := by rw [hLB]

/-- Any lower-triangular matrix matching the alternating-sum entry formula on `y ≤ x` equals
`Matrix.binomialTransform n lam`. -/
theorem eq_binomialTransform_of_apply_of_le {L : Matrix (Fin n) (Fin n) R}
    (hL : L.IsLowerTriangular) {lam : Fin n → R}
    (h : ∀ x y : Fin n, y.1 ≤ x.1 → L x y = (x.1.choose y.1 : R) *
      ∑ e ∈ Finset.range (x.1 - y.1 + 1), (-1 : R) ^ e * ((x.1 - y.1).choose e : R) *
        (if h : y.1 + e < n then lam ⟨y.1 + e, h⟩ else 0)) :
    L = binomialTransform n lam := by
  ext x y
  by_cases hyx : y.1 ≤ x.1
  · rw [h x y hyx, binomialTransform_apply_of_le lam hyx]
  · have hlt : OrderDual.toDual y < OrderDual.toDual x :=
      OrderDual.toDual_lt_toDual.mpr (Fin.lt_def.mpr (Nat.lt_of_not_ge hyx))
    rw [hL hlt, binomialTransform_isLowerTriangular lam hlt]

/-- Four-way equivalence characterizing when a lower-triangular matrix is a binomial transform. -/
theorem binomialTransform_tfae (L : Matrix (Fin n) (Fin n) R) (hL : L.IsLowerTriangular)
    (lam : Fin n → R) :
    List.TFAE [
      L = binomialTransform n lam,
      L = pascalMatrix n R * Matrix.diagonal lam * pascalMatrixInv n R,
      ∀ d : Fin n, L *ᵥ binomialCol n R d.1 = lam d • binomialCol n R d.1,
      ∀ x y : Fin n, y.1 ≤ x.1 → L x y = (x.1.choose y.1 : R) *
        ∑ e ∈ Finset.range (x.1 - y.1 + 1), (-1 : R) ^ e * ((x.1 - y.1).choose e : R) *
          (if h : y.1 + e < n then lam ⟨y.1 + e, h⟩ else 0)
    ] := by
  tfae_have 1 ↔ 2 := Iff.rfl
  tfae_have 1 → 3 := fun h d ↦ by rw [h]; exact binomialTransform_mulVec_binomialCol lam d
  tfae_have 3 → 1 := eq_binomialTransform_of_mulVec_binomialCol
  tfae_have 1 → 4 := fun h x y hyx ↦ by rw [h]; exact binomialTransform_apply_of_le lam hyx
  tfae_have 4 → 1 := eq_binomialTransform_of_apply_of_le hL
  tfae_finish

end BinomialTransform

/-! ### 2. Diagonalizability and anti-diagonal eigenvalue properties -/

section DiagonalizableAndADEP

/-- A square matrix `L : Matrix ι ι F` over a field `F` is **eigenspace-diagonalizable** if the
eigenspaces of `Matrix.toLin' L` span `ι → F`. -/
def IsEigenspaceDiagonalizable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (L : Matrix ι ι F) : Prop :=
  ⨆ μ : F, Module.End.eigenspace (Matrix.toLin' L) μ = ⊤

/-- Definitional unfolding of `Matrix.IsEigenspaceDiagonalizable`. -/
theorem isEigenspaceDiagonalizable_def {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (L : Matrix ι ι F) :
    L.IsEigenspaceDiagonalizable ↔ ⨆ μ : F, Module.End.eigenspace (Matrix.toLin' L) μ = ⊤ :=
  Iff.rfl

@[simp, grind =] theorem isEigenspaceDiagonalizable_iff {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] (L : Matrix ι ι F) :
    L.IsEigenspaceDiagonalizable ↔ ⨆ μ : F, Module.End.eigenspace (Matrix.toLin' L) μ = ⊤ :=
  Iff.rfl

private lemma exists_conj_diagonal_of_basis {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (L : Matrix ι ι F) (b' : Module.Basis ι F (ι → F)) (d : ι → F)
    (hb : ∀ j, b' j ∈ Module.End.eigenspace (Matrix.toLin' L) (d j)) :
    ∃ P : (Matrix ι ι F)ˣ, (P : Matrix ι ι F)⁻¹ * L * P = Matrix.diagonal d := by
  let P : (Matrix ι ι F)ˣ :=
    { val := (Pi.basisFun F ι).toMatrix b'
      inv := b'.toMatrix (Pi.basisFun F ι)
      val_inv := (Module.Basis.toMatrix_mul_toMatrix _ b' _).trans (Module.Basis.toMatrix_self _)
      inv_val :=
        (Module.Basis.toMatrix_mul_toMatrix b' _ b').trans (Module.Basis.toMatrix_self _) }
  have hLP : L * (P : Matrix ι ι F) = (P : Matrix ι ι F) * Matrix.diagonal d := by
    ext i j
    have heig : L *ᵥ (b' j) = d j • (b' j) := by
      simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] using hb j
    have hcol : (P : Matrix ι ι F).col j = b' j := by
      ext k; simp [P, Module.Basis.toMatrix_apply]
    calc (L * (P : Matrix ι ι F)) i j = (L *ᵥ (P : Matrix ι ι F).col j) i := by
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      _ = (L *ᵥ b' j) i := by rw [hcol]
      _ = d j * b' j i := by rw [heig, Pi.smul_apply, smul_eq_mul]
      _ = (P : Matrix ι ι F) i j * d j := by rw [← hcol, mul_comm]; rfl
      _ = ((P : Matrix ι ι F) * Matrix.diagonal d) i j := by simp [Matrix.mul_diagonal]
  refine ⟨P, ?_⟩
  have hPi : (P : Matrix ι ι F)⁻¹ = ↑(P⁻¹) := Matrix.inv_eq_left_inv P.inv_val
  rw [hPi, Matrix.mul_assoc, hLP, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.one_mul]

/-- A matrix `L` over a field `F` is eigenspace-diagonalizable iff
`P⁻¹ * L * P = Matrix.diagonal d` for some unit `P` and diagonal `d`. -/
theorem isEigenspaceDiagonalizable_iff_exists_conj_diagonal {ι F : Type*} [Fintype ι]
    [DecidableEq ι] [Field F] (L : Matrix ι ι F) :
    L.IsEigenspaceDiagonalizable ↔ ∃ (P : (Matrix ι ι F)ˣ) (d : ι → F),
      (P : Matrix ι ι F)⁻¹ * L * P = Matrix.diagonal d := by
  classical
  constructor
  · intro hL
    have hInt : DirectSum.IsInternal (Module.End.eigenspace (Matrix.toLin' L)) :=
      DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
        (Module.End.eigenspaces_iSupIndep (Matrix.toLin' L)) hL
    let b := hInt.collectedBasis fun μ : F ↦
      Module.Basis.ofVectorSpace F (Module.End.eigenspace (Matrix.toLin' L) μ)
    let ι₀ := Σ μ : F,
      Module.Basis.ofVectorSpaceIndex F (Module.End.eigenspace (Matrix.toLin' L) μ)
    have hfin_set : Finite ι₀ := Module.Finite.finite_basis b
    have hcard : Nat.card ι₀ = Fintype.card ι := by
      have hfin := Module.finrank_eq_nat_card_basis b
      rwa [Module.finrank_fintype_fun_eq_card, eq_comm] at hfin
    let e : ι ≃ ι₀ :=
      (Fintype.equivFin ι).trans ((Finite.equivFin ι₀).trans (finCongr hcard)).symm
    let b' : Module.Basis ι F (ι → F) := b.reindex e.symm
    let d : ι → F := fun j ↦ (e j).1
    have hb : ∀ j, b' j ∈ Module.End.eigenspace (Matrix.toLin' L) (d j) := fun j ↦ by
      rw [Module.Basis.reindex_apply, Equiv.symm_symm]
      exact hInt.collectedBasis_mem _ (e j)
    obtain ⟨P, hP⟩ := exists_conj_diagonal_of_basis L b' d hb
    exact ⟨P, d, hP⟩
  · rintro ⟨P, d, hP⟩
    rw [isEigenspaceDiagonalizable_iff, eq_top_iff]; intro x _
    have hPi : (P : Matrix ι ι F)⁻¹ = ↑(P⁻¹) := Matrix.inv_eq_left_inv P.inv_val
    have hLP : L * (P : Matrix ι ι F) = (P : Matrix ι ι F) * Matrix.diagonal d := by
      calc L * (P : Matrix ι ι F) = (P : Matrix ι ι F) * (↑(P⁻¹) * L * P) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
              Units.val_one, Matrix.one_mul]
        _ = (P : Matrix ι ι F) * Matrix.diagonal d := by rw [← hPi, hP]
    have hx : x = ∑ j : ι, (↑(P⁻¹) *ᵥ x) j • (P : Matrix ι ι F).col j := by
      have h1 : x = (P : Matrix ι ι F) *ᵥ (↑(P⁻¹) *ᵥ x) := by
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.one_mulVec]
      conv_lhs => rw [h1]
      ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hx]; refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    refine Submodule.mem_iSup_of_mem (d j) ?_
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    have hcol : (P : Matrix ι ι F).col j = (P : Matrix ι ι F) *ᵥ Pi.single j 1 := by
      rw [Matrix.mulVec_single_one]
    have hdiag : diagonal d *ᵥ Pi.single j 1 = d j • Pi.single j 1 := by
      ext k; simp [Matrix.mulVec_diagonal, Pi.single_apply]; split_ifs with h <;> simp [h]
    rw [hcol, Matrix.mulVec_mulVec, hLP, ← Matrix.mulVec_mulVec, hdiag, Matrix.mulVec_smul]

/-- Every binomial transform `Matrix.binomialTransform n lam` over a field `F` is
eigenspace-diagonalizable. -/
theorem isEigenspaceDiagonalizable_binomialTransform {n : ℕ} {F : Type*} [Field F]
    (lam : Fin n → F) : (binomialTransform n lam).IsEigenspaceDiagonalizable := by
  rw [isEigenspaceDiagonalizable_iff_exists_conj_diagonal]
  refine ⟨pascalMatrixUnit n F, lam, ?_⟩
  have hinv : (pascalMatrix n F)⁻¹ = pascalMatrixInv n F :=
    Matrix.inv_eq_left_inv (pascalMatrixInv_mul_pascalMatrix n F)
  simp only [coe_pascalMatrixUnit, hinv, binomialTransform_def]
  calc pascalMatrixInv n F * (pascalMatrix n F * diagonal lam * pascalMatrixInv n F) *
        pascalMatrix n F
      = (pascalMatrixInv n F * pascalMatrix n F) * diagonal lam *
          (pascalMatrixInv n F * pascalMatrix n F) := by simp only [Matrix.mul_assoc]
    _ = diagonal lam := by rw [pascalMatrixInv_mul_pascalMatrix, Matrix.one_mul, Matrix.mul_one]

/-- A lower-triangular matrix `L : Matrix (Fin n) (Fin n) F` has the anti-diagonal eigenvalue
property if `L` is eigenspace-diagonalizable and `(L * J(n)).charpoly` equals
`∏ d : Fin n, (Polynomial.X - Polynomial.C ((-1 : F) ^ d.1 * L d d))`. -/
def IsAntiDiagEigenvalue {n : ℕ} {F : Type*} [Field F] (L : Matrix (Fin n) (Fin n) F) : Prop :=
  L.IsLowerTriangular ∧ L.IsEigenspaceDiagonalizable ∧
    (L * exchangeMatrix n F).charpoly =
      ∏ d : Fin n, (Polynomial.X - Polynomial.C ((-1 : F) ^ d.1 * L d d))

/-- Definitional unfolding of `Matrix.IsAntiDiagEigenvalue`. -/
theorem isAntiDiagEigenvalue_def {n : ℕ} {F : Type*} [Field F] (L : Matrix (Fin n) (Fin n) F) :
    L.IsAntiDiagEigenvalue ↔ L.IsLowerTriangular ∧ L.IsEigenspaceDiagonalizable ∧
      (L * exchangeMatrix n F).charpoly =
        ∏ d : Fin n, (Polynomial.X - Polynomial.C ((-1 : F) ^ d.1 * L d d)) := Iff.rfl

@[simp, grind =] theorem isAntiDiagEigenvalue_iff {n : ℕ} {F : Type*} [Field F]
    (L : Matrix (Fin n) (Fin n) F) :
    L.IsAntiDiagEigenvalue ↔ L.IsLowerTriangular ∧ L.IsEigenspaceDiagonalizable ∧
      (L * exchangeMatrix n F).charpoly =
        ∏ d : Fin n, (Polynomial.X - Polynomial.C ((-1 : F) ^ d.1 * L d d)) := Iff.rfl

/-- A matrix `L : Matrix (Fin n) (Fin n) F` has the global anti-diagonal eigenvalue property if
every leading principal submatrix `L[0..m-1, 0..m-1]` (`m ≤ n`) has `IsAntiDiagEigenvalue`. -/
def IsGlobalAntiDiagEigenvalue {n : ℕ} {F : Type*} [Field F]
    (L : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ (m : ℕ) (hm : m ≤ n), (L.submatrix (Fin.castLE hm) (Fin.castLE hm)).IsAntiDiagEigenvalue

/-- Definitional unfolding of `Matrix.IsGlobalAntiDiagEigenvalue`. -/
theorem isGlobalAntiDiagEigenvalue_def {n : ℕ} {F : Type*} [Field F]
    (L : Matrix (Fin n) (Fin n) F) :
    L.IsGlobalAntiDiagEigenvalue ↔
      ∀ (m : ℕ) (hm : m ≤ n),
        (L.submatrix (Fin.castLE hm) (Fin.castLE hm)).IsAntiDiagEigenvalue := Iff.rfl

@[simp, grind =] theorem isGlobalAntiDiagEigenvalue_iff {n : ℕ} {F : Type*} [Field F]
    (L : Matrix (Fin n) (Fin n) F) :
    L.IsGlobalAntiDiagEigenvalue ↔
      ∀ (m : ℕ) (hm : m ≤ n),
        (L.submatrix (Fin.castLE hm) (Fin.castLE hm)).IsAntiDiagEigenvalue := Iff.rfl

/-- `Matrix.IsGlobalAntiDiagEigenvalue` implies `Matrix.IsAntiDiagEigenvalue`. -/
theorem IsGlobalAntiDiagEigenvalue.isAntiDiagEigenvalue {n : ℕ} {F : Type*} [Field F]
    {L : Matrix (Fin n) (Fin n) F} (hL : L.IsGlobalAntiDiagEigenvalue) :
    L.IsAntiDiagEigenvalue := by
  simpa [Matrix.submatrix_id_id] using hL n le_rfl

end DiagonalizableAndADEP

/-! ### 3. Action on `V_d`, upper-triangular conjugation, and global ADEP -/

section AntiDiagAction

/-- Entrywise formula for `B(n)⁻¹ * (H^λ * J(n)) * B(n)`. -/
theorem conj_binomialTransform_mul_exchangeMatrix_apply {n : ℕ} {R : Type*} [CommRing R]
    (lam : Fin n → R) (x y : Fin n) :
    (pascalMatrixInv n R * (binomialTransform n lam * exchangeMatrix n R) *
      pascalMatrix n R) x y =
      lam x * ((-1 : R) ^ x.1 * (x.rev.1.choose y.rev.1 : R)) := by
  have hconj : pascalMatrixInv n R * (binomialTransform n lam * exchangeMatrix n R) *
      pascalMatrix n R =
      Matrix.diagonal lam * (pascalMatrixInv n R * exchangeMatrix n R * pascalMatrix n R) := by
    simp only [binomialTransform_def, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (pascalMatrixInv n R) (pascalMatrix n R),
      pascalMatrixInv_mul_pascalMatrix, Matrix.one_mul, ← Matrix.mul_assoc]
  rw [hconj, Matrix.diagonal_mul, pascalMatrixInv_mul_exchangeMatrix_mul_pascalMatrix]

/-- `B(n)⁻¹ * (H^λ * J(n)) * B(n)` is upper-triangular. -/
theorem conj_binomialTransform_mul_exchangeMatrix_isUpperTriangular {n : ℕ} {R : Type*}
    [CommRing R] (lam : Fin n → R) :
    (pascalMatrixInv n R * (binomialTransform n lam * exchangeMatrix n R) *
      pascalMatrix n R).IsUpperTriangular := fun x y hyx ↦ by
  rw [conj_binomialTransform_mul_exchangeMatrix_apply]
  have hxy : y.1 < x.1 := Fin.lt_def.mp hyx
  have hx : x.1 < n := x.2
  have hrev : x.rev.1 < y.rev.1 := by simp only [Fin.val_rev]; omega
  rw [Nat.choose_eq_zero_of_lt hrev, Nat.cast_zero, mul_zero, mul_zero]

/-- Diagonal entries of `B(n)⁻¹ * (H^λ * J(n)) * B(n)` are `(-1)^d * λ_d`. -/
theorem conj_binomialTransform_mul_exchangeMatrix_diag {n : ℕ} {R : Type*} [CommRing R]
    (lam : Fin n → R) (d : Fin n) :
    (pascalMatrixInv n R * (binomialTransform n lam * exchangeMatrix n R) *
      pascalMatrix n R) d d = (-1 : R) ^ d.1 * lam d := by
  rw [conj_binomialTransform_mul_exchangeMatrix_apply, Nat.choose_self, Nat.cast_one, mul_one,
    mul_comm]

/-- `(H^λ * J(n)) *ᵥ v(d) - ((-1)^d * λ_d) • v(d) ∈ span {v(0), …, v(d - 1)}` over `R`. -/
theorem binomialTransform_mul_exchange_binomialCol_mem_span {n : ℕ} {R : Type*} [CommRing R]
    (lam : Fin n → R) (d : Fin n) :
    (binomialTransform n lam * exchangeMatrix n R) *ᵥ binomialCol n R d.1 -
        ((-1 : R) ^ d.1 * lam d) • binomialCol n R d.1 ∈
      Submodule.span R (binomialCol n R '' Set.Iio d.1) := by
  have hspan : Submodule.map (binomialTransform n lam).mulVecLin
      (Submodule.span R (binomialCol n R '' Set.Iio d.1)) ≤
      Submodule.span R (binomialCol n R '' Set.Iio d.1) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    change binomialTransform n lam *ᵥ binomialCol n R k ∈ _
    rw [binomialTransform_mulVec_binomialCol lam ⟨k, lt_trans hk d.2⟩]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
  have hdiff := hspan (Submodule.mem_map_of_mem (exchangeMatrix_mulVec_binomialCol_mem_span d))
  have hlin : (binomialTransform n lam).mulVecLin
      (exchangeMatrix n R *ᵥ binomialCol n R d.1 - (-1 : R) ^ d.1 • binomialCol n R d.1) =
      (binomialTransform n lam * exchangeMatrix n R) *ᵥ binomialCol n R d.1 -
        ((-1 : R) ^ d.1 * lam d) • binomialCol n R d.1 := by
    change binomialTransform n lam *ᵥ
      (exchangeMatrix n R *ᵥ binomialCol n R d.1 - (-1 : R) ^ d.1 • binomialCol n R d.1) = _
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_smul,
      binomialTransform_mulVec_binomialCol, smul_smul, mul_comm ((-1 : R) ^ d.1) (lam d)]
  rwa [hlin] at hdiff

/-- Over a characteristic-zero field `F`, `(H^λ * J(n)) *ᵥ v(d) - ((-1)^d * λ_d) • v(d) ∈ V_d`. -/
theorem binomialTransform_mul_exchange_binomialCol_mem {n : ℕ} {F : Type*} [Field F] [CharZero F]
    (lam : Fin n → F) (d : Fin n) :
    (binomialTransform n lam * exchangeMatrix n F) *ᵥ binomialCol n F d.1 -
        ((-1 : F) ^ d.1 * lam d) • binomialCol n F d.1 ∈ polyEvalSubspace n F d.1 := by
  rw [← span_binomialCol_eq_polyEvalSubspace]
  exact binomialTransform_mul_exchange_binomialCol_mem_span lam d

/-- Sharpness witness for the `V_d` filtration index at `n = 2, d = 1`: whenever `lam 0 ≠ 0`,
the residual does not lie in `V_0 = ⊥`. -/
theorem binomialTransform_mul_exchange_not_mem_polyEval_zero {lam : Fin 2 → ℝ} (h0 : lam 0 ≠ 0) :
    (binomialTransform 2 lam * exchangeMatrix 2 ℝ) *ᵥ binomialCol 2 ℝ 1 -
        ((-1 : ℝ) ^ 1 * lam 1) • binomialCol 2 ℝ 1 ∉ polyEvalSubspace 2 ℝ 0 := by
  rw [polyEvalSubspace_zero, Submodule.mem_bot]
  intro hzero
  have heval := congrFun hzero 0
  have hlhs : ((binomialTransform 2 lam * exchangeMatrix 2 ℝ) *ᵥ binomialCol 2 ℝ 1 -
      ((-1 : ℝ) ^ 1 * lam 1) • binomialCol 2 ℝ 1) 0 = lam 0 := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.mul_apply, exchangeMatrix_apply, binomialTransform_apply,
      binomialCol_apply]
    norm_num [Fin.rev]
  rw [hlhs, Pi.zero_apply] at heval; exact h0 heval

/-- Explicit `λ₀ = 1` sharpness witness showing `H^λ J(2) v(1) - (-λ₁) v(1) ∉ V_0` at
`n = 2, d = 1`. -/
theorem exists_binomialTransform_mul_exchange_not_mem_polyEval_zero :
    ∃ lam : Fin 2 → ℝ, lam 0 = 1 ∧
      (binomialTransform 2 lam * exchangeMatrix 2 ℝ) *ᵥ binomialCol 2 ℝ 1 -
          ((-1 : ℝ) ^ 1 * lam 1) • binomialCol 2 ℝ 1 ∉ polyEvalSubspace 2 ℝ 0 :=
  ⟨fun _ ↦ 1, rfl, binomialTransform_mul_exchange_not_mem_polyEval_zero one_ne_zero⟩

/-- `H^λ * J(n)` preserves every polynomial evaluation subspace `V_e`. -/
theorem binomialTransform_mul_exchange_mapsTo_polyEvalSubspace {n : ℕ} {F : Type*} [Field F]
    [CharZero F] (lam : Fin n → F) (e : ℕ) {v : Fin n → F} (hv : v ∈ polyEvalSubspace n F e) :
    (binomialTransform n lam * exchangeMatrix n F) *ᵥ v ∈ polyEvalSubspace n F e := by
  rw [← span_binomialCol_eq_polyEvalSubspace] at hv ⊢
  induction hv using Submodule.span_induction with
  | mem u hu =>
      obtain ⟨k, hk, rfl⟩ := hu
      by_cases hkn : k < n
      · have hsub := Submodule.span_mono (R := F) (Set.image_mono (Set.Iio_subset_Iio hk.le) :
            binomialCol n F '' Set.Iio k ⊆ binomialCol n F '' Set.Iio e)
        have h1 := hsub (binomialTransform_mul_exchange_binomialCol_mem_span lam ⟨k, hkn⟩)
        have h2 := Submodule.smul_mem (Submodule.span F (binomialCol n F '' Set.Iio e))
          ((-1 : F) ^ k * lam ⟨k, hkn⟩) (Submodule.subset_span ⟨k, hk, rfl⟩)
        simpa using Submodule.add_mem _ h1 h2
      · have hzero : binomialCol n F k = 0 := by
          ext x; have := x.2; exact Nat.cast_eq_zero.mpr (Nat.choose_eq_zero_of_lt (by omega))
        simp [hzero]
  | zero => simp
  | add _ _ _ _ hx hy => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
  | smul c _ _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hx

/-- On `V_{d+1}`, `(H^λ * J(n)) *ᵥ v - ((-1)^d * λ_d) • v` belongs to `V_d`. -/
theorem binomialTransform_mul_exchange_sub_smul_mem_polyEval {n : ℕ} {F : Type*} [Field F]
    [CharZero F] (lam : Fin n → F) (d : Fin n) {v : Fin n → F}
    (hv : v ∈ polyEvalSubspace n F (d.1 + 1)) :
    (binomialTransform n lam * exchangeMatrix n F) *ᵥ v - ((-1 : F) ^ d.1 * lam d) • v ∈
      polyEvalSubspace n F d.1 := by
  rw [← span_binomialCol_eq_polyEvalSubspace] at hv ⊢
  induction hv using Submodule.span_induction with
  | mem u hu =>
      obtain ⟨k, hk, rfl⟩ := hu
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Set.mem_Iio.mp hk) with hkd | rfl
      · have hk_mem : binomialCol n F k ∈ Submodule.span F (binomialCol n F '' Set.Iio d.1) :=
          Submodule.subset_span ⟨k, hkd, rfl⟩
        have h1 : (binomialTransform n lam * exchangeMatrix n F) *ᵥ binomialCol n F k ∈
            Submodule.span F (binomialCol n F '' Set.Iio d.1) := by
          rw [span_binomialCol_eq_polyEvalSubspace] at hk_mem ⊢
          exact binomialTransform_mul_exchange_mapsTo_polyEvalSubspace lam d.1 hk_mem
        exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ hk_mem)
      · exact binomialTransform_mul_exchange_binomialCol_mem_span lam d
  | zero => simp
  | add _ _ _ _ hx hy =>
      rw [Matrix.mulVec_add, smul_add, add_sub_add_comm]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
      rw [Matrix.mulVec_smul, smul_comm ((-1 : F) ^ d.1 * lam d) c x, ← smul_sub]
      exact Submodule.smul_mem _ c hx

/-- On `V_{d+1} / V_d`, `H^λ * J(n)` induces scalar multiplication by `(-1)^d * λ_d`. -/
theorem binomialTransform_mul_exchange_mapQ_polyEvalSubspace {n : ℕ} {F : Type*} [Field F]
    [CharZero F] (lam : Fin n → F) (d : Fin n) :
    let V1 := polyEvalSubspace n F (d.1 + 1)
    let V0 := (polyEvalSubspace n F d.1).comap V1.subtype
    let T : V1 →ₗ[F] V1 := (Matrix.toLin' (binomialTransform n lam * exchangeMatrix n F)).restrict
      fun v hv ↦ binomialTransform_mul_exchange_mapsTo_polyEvalSubspace lam (d.1 + 1) hv
    V0.mapQ V0 T (fun x hx ↦ by
        rw [Submodule.mem_comap]
        exact binomialTransform_mul_exchange_mapsTo_polyEvalSubspace lam d.1
          (Submodule.mem_comap.mp hx)) =
      ((-1 : F) ^ d.1 * lam d) • LinearMap.id := by
  intro V1 V0 T; ext ⟨v, hv⟩
  simp only [LinearMap.coe_comp, Submodule.mkQ_apply, Function.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply]
  rw [Submodule.mapQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
    Submodule.mem_comap]
  exact binomialTransform_mul_exchange_sub_smul_mem_polyEval lam d hv

/-- Every binomial transform `Matrix.binomialTransform n lam` over a field `F` has the
anti-diagonal eigenvalue property. -/
theorem isAntiDiagEigenvalue_binomialTransform {n : ℕ} {F : Type*} [Field F]
    (lam : Fin n → F) : (binomialTransform n lam).IsAntiDiagEigenvalue := by
  refine ⟨binomialTransform_isLowerTriangular lam,
    isEigenspaceDiagonalizable_binomialTransform lam, ?_⟩
  have hconj := Matrix.charpoly_units_conj' (pascalMatrixUnit n F)
    (binomialTransform n lam * exchangeMatrix n F)
  have hinv : (pascalMatrix n F)⁻¹ = pascalMatrixInv n F :=
    Matrix.inv_eq_left_inv (pascalMatrixInv_mul_pascalMatrix n F)
  rw [← hconj, coe_pascalMatrixUnit, hinv,
    Matrix.charpoly_of_isUpperTriangular _
      (conj_binomialTransform_mul_exchangeMatrix_isUpperTriangular lam)]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  rw [conj_binomialTransform_mul_exchangeMatrix_diag, binomialTransform_diag]

/-- Every binomial transform `Matrix.binomialTransform n lam` over a field `F` has the global
anti-diagonal eigenvalue property. -/
theorem isGlobalAntiDiagEigenvalue_binomialTransform {n : ℕ} {F : Type*} [Field F]
    (lam : Fin n → F) : (binomialTransform n lam).IsGlobalAntiDiagEigenvalue := fun m hm ↦ by
  rw [binomialTransform_submatrix_castLE hm]
  exact isAntiDiagEigenvalue_binomialTransform _

end AntiDiagAction

end Matrix
