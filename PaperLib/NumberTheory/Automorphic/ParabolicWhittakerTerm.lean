module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximal Parabolic Whittaker Unfolding and Shahidi's Generic Eisenstein Factorization

This module develops the algebraic, Bruhat-orbital, local Casselman-Shalika, and finite-cutoff
global factorization model for Shahidi's generic Eisenstein Fourier coefficient method on maximal
`(n, 1)` parabolic subgroups of `GL_{n+1}`:

1. **Maximal parabolic `(n, 1)` Levi and unipotent radical structure**:
   explicit `(n + 1) × (n + 1)` matrix embeddings of the abelian unipotent radical `u_{n,1}(v)`
   via the nilpotent shear `LinearMap` `parabolicShearLin`, proving square-zero nilpotency,
   `u_{n,1}(v + w) = u_{n,1}(v) * u_{n,1}(w)`, unit determinant, `GL_{n+1}(R)` lifting,
   block-diagonal Levi matrices `m(A, d)` with `det m(A, d) = det A * d`, and Levi conjugation
   `m(A, d) * u_{n,1}(v) * m(A, d)⁻¹ = u_{n,1}(d⁻¹ • (A *ᵥ v))`.
2. **Parabolic Bruhat double-coset support and generic open-cell isolation**:
   the superdiagonal trace `LinearMap` `superdiagLin`, generic Whittaker character evaluation
   `whittakerCharVal` via `AddChar`, Weyl representatives `bruhatPerm` and `bruhatRepGL` for the
   `n + 1` double cosets in `P_{n,1} \ GL_{n+1} / U_{n+1}`, non-open root subgroups inside
   `w_k⁻¹ N_{n,1} w_k ∩ U_{n+1}`, bottom-row left-`N_{n,1}`-invariant kernels, character
   orthogonality annihilation `nonOpenOrbitalSum_eq_zero`, trivial open-cell unipotent
   intersection `openCell_unip_inter_unitri`, and full `(n + 1)`-cell Bruhat sum collapse
   `bruhatCellSum_eq_openCell`.
3. **Unramified local Casselman-Shalika parabolic Whittaker evaluation**:
   the contragredient Euler polynomial `dualEulerPoly` in `Polynomial ℂ`, exact degree `n`,
   reciprocal local Euler factor `invLocalLFactor` with tempered nonvanishing on `0 ≤ Re(s)`
   (`2 ≤ q_v`), finite-group conductor-zero shell sums, and `casselmanShalika_eval`.
4. **Controllable bad-place Kirillov test sections and global Shahidi factorization**:
   canonical Dedekind residue cardinalities `2 ≤ placeResCard v` over `[Field E] [NumberField E]`,
   the `ℂ`-linear functional `kirillovWhittakerLin` with non-identity-supported calibrated test
   sections, finite-cutoff global Euler products, cleared-denominator and punctured-quotient
   factorizations, enlargement `S ⊆ S'`, and vertical-edge nonvanishing.
5. **Concrete examples and sharpness counterexamples**:
   `ParabolicEulerSpec` with rank-`2` (`q_v = 3`) and rank-`3` (`q_v = 5`) examples,
   together with sharpness counterexamples.

## References

* F. Shahidi, *On certain L-functions*, Amer. J. Math. **103** (1981), 297-355, Theorems 3.2, 5.1.
* S. Gelbart and F. Shahidi, *Analytic Properties of Automorphic L-Functions*, Perspectives in
  Mathematics **6**, Academic Press, 1988, Chapter I, Section 3, Theorem 3.3.
* W. Casselman and J. A. Shalika, *The unramified principal series of p-adic groups II: The
  Whittaker function*, Compositio Math. **41** (1980), 207-231.
-/

@[expose] public section
noncomputable section

namespace NumberTheory.Automorphic.ParabolicWhittakerTerm

open Finset IsDedekindDomain Matrix NumberField Polynomial

/-! ### 1. Maximal parabolic `(n, 1)` Levi and unipotent radical on `GL_{n+1}` -/

section ParabolicMatrix

/-- Nilpotent `(n, 1)` column-`n` shear as an `R`-linear map into `Mat_{n+1}(R)`. -/
def parabolicShearLin (R : Type*) [CommRing R] (n : ℕ) :
    (Fin n → R) →ₗ[R] Matrix (Fin (n + 1)) (Fin (n + 1)) R where
  toFun v := Matrix.of fun i j ↦
    if hi : (i : ℕ) < n then (if (j : ℕ) = n then v ⟨i, hi⟩ else 0) else 0
  map_add' _ _ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
    split_ifs
    · rfl
    · simp only [add_zero]
    · simp only [add_zero]
  map_smul' _ _ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · rfl
    · simp only [smul_zero]
    · simp only [smul_zero]

private theorem parabolicShearLin_apply {R : Type*} [CommRing R] {n : ℕ}
    (v : Fin n → R) (i j : Fin (n + 1)) :
    parabolicShearLin R n v i j =
      if hi : (i : ℕ) < n then (if (j : ℕ) = n then v ⟨i, hi⟩ else 0) else 0 := rfl

private theorem parabolicShearLin_of_col_lt {R : Type*} [CommRing R] {n : ℕ}
    (v : Fin n → R) (i j : Fin (n + 1)) (hj : (j : ℕ) < n) :
    parabolicShearLin R n v i j = 0 := by
  rw [parabolicShearLin_apply]
  split_ifs with hi heq
  · exact absurd heq (Nat.ne_of_lt hj)
  · rfl
  · rfl

private theorem parabolicShearLin_last_row {R : Type*} [CommRing R] {n : ℕ}
    (v : Fin n → R) (j : Fin (n + 1)) :
    parabolicShearLin R n v (Fin.last n) j = 0 := by simp [parabolicShearLin_apply]

private theorem parabolicShearLin_castSucc_last {R : Type*} [CommRing R] {n : ℕ}
    (v : Fin n → R) (i : Fin n) :
    parabolicShearLin R n v i.castSucc (Fin.last n) = v i := by
  simp [parabolicShearLin_apply, i.isLt]

/-- Square-zero nilpotency of two `(n, 1)` parabolic shear matrices. -/
@[scoped simp]
theorem parabolicShearLin_mul_zero {R : Type*} [CommRing R] {n : ℕ} (v w : Fin n → R) :
    parabolicShearLin R n v * parabolicShearLin R n w = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : (k : ℕ) < n
  · rw [parabolicShearLin_of_col_lt v i k hk, zero_mul]
  · have hlast : k = Fin.last n := Fin.ext (by
      rw [Fin.val_last]
      omega)
    rw [hlast, parabolicShearLin_last_row w j, mul_zero]

/-- Upper unipotent radical matrix `u_{n,1}(v) = 1 + parabolicShearLin R n v` in `Mat_{n+1}(R)`. -/
def parabolicUnip {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  1 + parabolicShearLin R n v

/-- Unit diagonal entries of the `(n, 1)` unipotent radical matrix `parabolicUnip`. -/
@[scoped simp]
theorem parabolicUnip_diag {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) (i : Fin (n + 1)) :
    parabolicUnip v i i = 1 := by
  rw [parabolicUnip, Matrix.add_apply, Matrix.one_apply_eq]
  by_cases hi : (i : ℕ) < n
  · rw [parabolicShearLin_of_col_lt v i i hi, add_zero]
  · have hlast : i = Fin.last n := Fin.ext (by
      rw [Fin.val_last]
      omega)
    rw [hlast, parabolicShearLin_last_row v (Fin.last n), add_zero]

/-- Last-column radical coordinate recovery for `parabolicUnip`. -/
@[scoped simp]
theorem parabolicUnip_castSucc_last {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) (i : Fin n) :
    parabolicUnip v i.castSucc (Fin.last n) = v i := by
  have hne : i.castSucc ≠ Fin.last n := fun h ↦ Nat.ne_of_lt i.isLt (congrArg Fin.val h)
  rw [parabolicUnip, Matrix.add_apply, Matrix.one_apply_ne hne, zero_add,
    parabolicShearLin_castSucc_last]

private theorem isUpperTri_parabolicUnip {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    (parabolicUnip v).IsUpperTriangular := by
  intro i j hij
  have hij_val : (j : ℕ) < (i : ℕ) := hij
  have hne : i ≠ j := fun h ↦ Nat.ne_of_gt hij_val (congrArg Fin.val h)
  have hjn : (j : ℕ) < n := Nat.lt_of_lt_of_le hij_val (Nat.le_of_lt_succ i.isLt)
  rw [parabolicUnip, Matrix.add_apply, Matrix.one_apply_ne hne,
    parabolicShearLin_of_col_lt v i j hjn, add_zero]

/-- Identity normalization `u_{n,1}(0) = 1` of the unipotent radical embedding. -/
@[scoped simp]
theorem parabolicUnip_zero {R : Type*} [CommRing R] {n : ℕ} :
    parabolicUnip (0 : Fin n → R) = 1 := by rw [parabolicUnip, map_zero, add_zero]

/-- Abelian unipotent group law `u_{n,1}(v + w) = u_{n,1}(v) * u_{n,1}(w)`. -/
theorem parabolicUnip_add {R : Type*} [CommRing R] {n : ℕ} (v w : Fin n → R) :
    parabolicUnip (v + w) = parabolicUnip v * parabolicUnip w := by
  rw [parabolicUnip, parabolicUnip, parabolicUnip, map_add, mul_add, mul_one, add_mul,
    one_mul, parabolicShearLin_mul_zero, add_zero, add_assoc]

/-- Unit determinant `det u_{n,1}(v) = 1` for every `(n, 1)` unipotent radical element. -/
@[scoped simp]
theorem det_parabolicUnip {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    (parabolicUnip v).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTri_parabolicUnip v)]
  exact Finset.prod_eq_one fun i _ ↦ parabolicUnip_diag v i

/-- Lift of the `(n, 1)` unipotent radical element `u_{n,1}(v)` to `GL_{n+1}(R)`. -/
def parabolicUnipGL {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    Matrix.GeneralLinearGroup (Fin (n + 1)) R where
  val := parabolicUnip v
  inv := parabolicUnip (-v)
  val_inv := by rw [← parabolicUnip_add, add_neg_cancel, parabolicUnip_zero]
  inv_val := by rw [← parabolicUnip_add, neg_add_cancel, parabolicUnip_zero]

/-- Group homomorphism law `u_{n,1}(v + w) = u_{n,1}(v) * u_{n,1}(w)` inside `GL_{n+1}(R)`. -/
theorem parabolicUnipGL_add {R : Type*} [CommRing R] {n : ℕ} (v w : Fin n → R) :
    parabolicUnipGL (v + w) = parabolicUnipGL v * parabolicUnipGL w :=
  Units.ext (parabolicUnip_add v w)

/-- Group inverse formula `u_{n,1}(v)⁻¹ = u_{n,1}(-v)` inside `GL_{n+1}(R)`. -/
@[scoped simp]
theorem parabolicUnipGL_inv {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    (parabolicUnipGL v)⁻¹ = parabolicUnipGL (-v) := Units.ext rfl

/-- Block-diagonal `(n, 1)` Levi matrix `m(A, d)` in `Mat_{n+1}(R)`. -/
def parabolicLeviMat {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (d : R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦
    if hi : (i : ℕ) < n then (if hj : (j : ℕ) < n then A ⟨i, hi⟩ ⟨j, hj⟩ else 0)
    else (if (j : ℕ) < n then 0 else d)

private theorem parabolicLeviMat_castSucc_castSucc {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (d : R) (i j : Fin n) :
    parabolicLeviMat A d i.castSucc j.castSucc = A i j := by simp [parabolicLeviMat, i.isLt, j.isLt]

private theorem parabolicLeviMat_castSucc_last {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (d : R) (i : Fin n) :
    parabolicLeviMat A d i.castSucc (Fin.last n) = 0 := by simp [parabolicLeviMat, i.isLt]

private theorem parabolicLeviMat_last_castSucc {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (d : R) (j : Fin n) :
    parabolicLeviMat A d (Fin.last n) j.castSucc = 0 := by simp [parabolicLeviMat, j.isLt]

private theorem parabolicLeviMat_last_last {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (d : R) :
    parabolicLeviMat A d (Fin.last n) (Fin.last n) = d := by simp [parabolicLeviMat]

private theorem parabolicLeviMat_one {R : Type*} [CommRing R] {n : ℕ} :
    parabolicLeviMat (1 : Matrix (Fin n) (Fin n) R) (1 : R) = 1 := by
  refine Matrix.ext fun i j ↦ Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · rw [parabolicLeviMat_last_last, Matrix.one_apply_eq]
    · have hne : Fin.last n ≠ j₀.castSucc := fun h ↦ Nat.ne_of_gt j₀.isLt (congrArg Fin.val h)
      rw [parabolicLeviMat_last_castSucc, Matrix.one_apply_ne hne]
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · have hne : i₀.castSucc ≠ Fin.last n := fun h ↦ Nat.ne_of_lt i₀.isLt (congrArg Fin.val h)
      rw [parabolicLeviMat_castSucc_last, Matrix.one_apply_ne hne]
    · rw [parabolicLeviMat_castSucc_castSucc]
      by_cases hij : i₀ = j₀
      · subst hij
        rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
      · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne fun h ↦ hij (Fin.castSucc_inj.mp h)]

/-- Multiplicativity `m(A * B, d₁ * d₂) = m(A, d₁) * m(B, d₂)` of `(n, 1)` Levi matrices. -/
theorem parabolicLeviMat_mul {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (d₁ d₂ : R) :
    parabolicLeviMat (A * B) (d₁ * d₂) = parabolicLeviMat A d₁ * parabolicLeviMat B d₂ := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · rw [parabolicLeviMat_last_last, parabolicLeviMat_last_last, parabolicLeviMat_last_last]
      have hzero : ∑ k : Fin n, parabolicLeviMat A d₁ (Fin.last n) k.castSucc *
          parabolicLeviMat B d₂ k.castSucc (Fin.last n) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [parabolicLeviMat_last_castSucc, zero_mul]
      rw [hzero, zero_add]
    · rw [parabolicLeviMat_last_castSucc, parabolicLeviMat_last_castSucc, mul_zero, add_zero]
      exact Eq.symm (Finset.sum_eq_zero fun k _ ↦ by rw [parabolicLeviMat_last_castSucc, zero_mul])
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · rw [parabolicLeviMat_castSucc_last, parabolicLeviMat_castSucc_last, zero_mul, add_zero]
      exact Eq.symm (Finset.sum_eq_zero fun k _ ↦ by rw [parabolicLeviMat_castSucc_last, mul_zero])
    · rw [parabolicLeviMat_castSucc_castSucc, parabolicLeviMat_castSucc_last, zero_mul, add_zero,
        Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [parabolicLeviMat_castSucc_castSucc, parabolicLeviMat_castSucc_castSucc]

/-- Block determinant identity `det m(A, d) = det A * d` for `(n, 1)` Levi matrices. -/
theorem det_parabolicLeviMat {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (d : R) :
    (parabolicLeviMat A d).det = A.det * d := by
  let p : Fin (n + 1) → Prop := fun i ↦ (i : ℕ) < n
  have htri : ∀ i : Fin (n + 1), ¬ p i → ∀ j : Fin (n + 1), p j →
      parabolicLeviMat A d i j = 0 := by
    intro i hi j hj
    have hlast : i = Fin.last n := Fin.ext (by
      rw [Fin.val_last]
      exact Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.not_lt.mp hi))
    rw [hlast, show j = (⟨j, hj⟩ : Fin n).castSucc from rfl, parabolicLeviMat_last_castSucc]
  rw [Matrix.twoBlockTriangular_det (parabolicLeviMat A d) p htri]
  let e₁ : Fin n ≃ {i : Fin (n + 1) // p i} :=
    { toFun := fun i ↦ ⟨i.castSucc, i.isLt⟩
      invFun := fun i ↦ ⟨i.1, i.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hdet₁ : (toSquareBlockProp (parabolicLeviMat A d) p).det = A.det := by
    rw [← Matrix.det_reindex_self e₁.symm]
    exact congrArg Matrix.det (Matrix.ext fun i j ↦ parabolicLeviMat_castSucc_castSucc A d i j)
  let uLast : {i : Fin (n + 1) // ¬ p i} := ⟨Fin.last n, Nat.lt_irrefl n⟩
  have hU : ∀ x : {i : Fin (n + 1) // ¬ p i}, x.1 = Fin.last n := fun x ↦ Fin.ext (by
    rw [Fin.val_last]
    exact Nat.le_antisymm (Nat.le_of_lt_succ x.1.isLt) (Nat.not_lt.mp x.2))
  have huniq : Unique {i : Fin (n + 1) // ¬ p i} :=
    { default := uLast, uniq := fun x ↦ Subtype.ext ((hU x).trans (hU uLast).symm) }
  have hdet₂ : (toSquareBlockProp (parabolicLeviMat A d) fun i ↦ ¬ p i).det = d := by
    rw [@Matrix.det_unique _ _ _ huniq]
    change parabolicLeviMat A d huniq.default.1 huniq.default.1 = d
    rw [hU huniq.default, parabolicLeviMat_last_last]
  rw [hdet₁, hdet₂]

/-- Embedding of `GL_n(R) × Rˣ` as the `(n, 1)` Levi subgroup inside `GL_{n+1}(R)`. -/
def parabolicLeviGL {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) R) (d : Rˣ) :
    Matrix.GeneralLinearGroup (Fin (n + 1)) R where
  val := parabolicLeviMat (A : Matrix (Fin n) (Fin n) R) (d : R)
  inv := parabolicLeviMat (↑A⁻¹ : Matrix (Fin n) (Fin n) R) (↑d⁻¹ : R)
  val_inv := by rw [← parabolicLeviMat_mul, Units.mul_inv A, Units.mul_inv d, parabolicLeviMat_one]
  inv_val := by rw [← parabolicLeviMat_mul, Units.inv_mul A, Units.inv_mul d, parabolicLeviMat_one]

private theorem parabolicLeviMat_mul_shear_mul {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (d₁ d₂ : R) (v : Fin n → R) :
    parabolicLeviMat A d₁ * parabolicShearLin R n v * parabolicLeviMat B d₂ =
      parabolicShearLin R n (d₂ • A.mulVec v) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  have hleft_zero : ∑ k : Fin n,
      (parabolicLeviMat A d₁ * parabolicShearLin R n v) i k.castSucc *
        parabolicLeviMat B d₂ k.castSucc j = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk0 : (parabolicLeviMat A d₁ * parabolicShearLin R n v) i k.castSucc = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun r _ ↦ by
        rw [parabolicShearLin_of_col_lt v r k.castSucc k.isLt, mul_zero]
    rw [hk0, zero_mul]
  rw [hleft_zero, zero_add]
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · rw [parabolicShearLin_last_row]
    have hrow :
        (parabolicLeviMat A d₁ * parabolicShearLin R n v) (Fin.last n) (Fin.last n) = 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc, parabolicShearLin_last_row, mul_zero, add_zero]
      exact Finset.sum_eq_zero fun r _ ↦ by rw [parabolicLeviMat_last_castSucc, zero_mul]
    rw [hrow, zero_mul]
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · rw [parabolicLeviMat_last_last, parabolicShearLin_castSucc_last, Pi.smul_apply,
        smul_eq_mul, mul_comm]
      congr 1
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc, parabolicShearLin_last_row, mul_zero, add_zero,
        Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [parabolicLeviMat_castSucc_castSucc, parabolicShearLin_castSucc_last]
    · rw [parabolicLeviMat_last_castSucc, mul_zero,
        parabolicShearLin_of_col_lt _ i₀.castSucc j₀.castSucc j₀.isLt]

/-- Matrix-level Levi conjugation `m(A, d) u_{n,1}(v) m(A⁻¹, d⁻¹) = u_{n,1}(d⁻¹ A v)`. -/
theorem parabolicLeviMat_conj_unip {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) R) (d : Rˣ) (v : Fin n → R) :
    parabolicLeviMat (A : Matrix (Fin n) (Fin n) R) (d : R) * parabolicUnip v *
        parabolicLeviMat (↑A⁻¹ : Matrix (Fin n) (Fin n) R) (↑d⁻¹ : R) =
      parabolicUnip ((↑d⁻¹ : R) • (A : Matrix (Fin n) (Fin n) R).mulVec v) := by
  rw [parabolicUnip, mul_add, add_mul, mul_one, ← parabolicLeviMat_mul,
    Units.mul_inv A, Units.mul_inv d, parabolicLeviMat_one,
    parabolicLeviMat_mul_shear_mul, parabolicUnip]

/-- Group-level Levi conjugation `m(A, d) u_{n,1}(v) m(A, d)⁻¹ = u_{n,1}(d⁻¹ A v)`. -/
theorem parabolicLeviGL_conj_unip {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) R) (d : Rˣ) (v : Fin n → R) :
    parabolicLeviGL A d * parabolicUnipGL v * (parabolicLeviGL A d)⁻¹ =
      parabolicUnipGL ((↑d⁻¹ : R) • (A : Matrix (Fin n) (Fin n) R).mulVec v) :=
  Units.ext (parabolicLeviMat_conj_unip A d v)

end ParabolicMatrix

/-! ### 2. Bruhat double-coset support and generic open-cell isolation -/

section BruhatWhittaker

/-- Upper unitriangular predicate on `Mat_{n+1}(R)`: unit diagonal and zero below diagonal. -/
def IsUpperUnitri {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Prop :=
  (∀ i : Fin (n + 1), M i i = 1) ∧ ∀ i j : Fin (n + 1), j < i → M i j = 0

/-- Every `(n, 1)` unipotent radical matrix `parabolicUnip v` satisfies `IsUpperUnitri`. -/
theorem isUpperUnitri_parabolicUnip {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    IsUpperUnitri (parabolicUnip v) :=
  ⟨parabolicUnip_diag v, isUpperTri_parabolicUnip v⟩

/-- Superdiagonal linear functional `M ↦ ∑_{i < n} M_{i, i+1}` on `Mat_{n+1}(R)`. -/
def superdiagLin (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R →ₗ[R] R where
  toFun M := ∑ i : Fin n, M i.castSucc i.succ
  map_add' _ _ := by simp only [Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]

/-- Vanishing of the superdiagonal linear functional on the identity matrix. -/
@[scoped simp]
theorem superdiagLin_one (R : Type*) [CommRing R] (n : ℕ) :
    superdiagLin R n 1 = 0 := by
  change (∑ i : Fin n, (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc i.succ) = 0
  refine Finset.sum_eq_zero fun i _ ↦ Matrix.one_apply_ne fun h ↦ ?_
  have hv : (i : ℕ) = (i : ℕ) + 1 := congrArg Fin.val h
  omega

/-- Additivity of `superdiagLin` under multiplication of upper unitriangular matrices. -/
theorem superdiagLin_mul_unitri {R : Type*} [CommRing R] {n : ℕ}
    {U₁ U₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hU₁ : IsUpperUnitri U₁) (hU₂ : IsUpperUnitri U₂) :
    superdiagLin R n (U₁ * U₂) = superdiagLin R n U₁ + superdiagLin R n U₂ := by
  change (∑ i : Fin n, (U₁ * U₂) i.castSucc i.succ) =
    (∑ i : Fin n, U₁ i.castSucc i.succ) + ∑ i : Fin n, U₂ i.castSucc i.succ
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply]
  have hne : i.castSucc ≠ i.succ := fun h ↦ by
    have hv : (i : ℕ) = (i : ℕ) + 1 := congrArg Fin.val h
    omega
  have hsub : ∑ k : Fin (n + 1), U₁ i.castSucc k * U₂ k i.succ =
      ∑ k ∈ ({i.castSucc, i.succ} : Finset (Fin (n + 1))),
        U₁ i.castSucc k * U₂ k i.succ := by
    refine Eq.symm (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_)
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rcases lt_trichotomy (k : ℕ) (i : ℕ) with hlt | heq | hgt
    · rw [hU₁.2 i.castSucc k hlt, zero_mul]
    · exact absurd (Fin.ext heq) hk.1
    · have hne_succ : (k : ℕ) ≠ (i : ℕ) + 1 := fun hv ↦ hk.2 (Fin.ext hv)
      have hkgt : i.succ < k := by
        rw [Fin.lt_def, Fin.val_succ]
        omega
      rw [hU₂.2 k i.succ hkgt, mul_zero]
  rw [hsub, Finset.sum_pair hne, hU₁.1 i.castSucc, hU₂.1 i.succ, one_mul, mul_one, add_comm]

/-- Generic Whittaker character evaluation `ψ_U(M) = ψ(∑_{i < n} M_{i, i+1})` built from an
additive character `ψ : AddChar R K`. -/
def whittakerCharVal {R K : Type*} [CommRing R] [CommRing K] {n : ℕ}
    (ψ : AddChar R K) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : K :=
  ψ (superdiagLin R n M)

/-- Multiplicativity of `whittakerCharVal` on upper unitriangular matrices. -/
theorem whittakerCharVal_mul {R K : Type*} [CommRing R] [CommRing K] {n : ℕ}
    (ψ : AddChar R K) {U₁ U₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hU₁ : IsUpperUnitri U₁) (hU₂ : IsUpperUnitri U₂) :
    whittakerCharVal ψ (U₁ * U₂) = whittakerCharVal ψ U₁ * whittakerCharVal ψ U₂ := by
  rw [whittakerCharVal, superdiagLin_mul_unitri hU₁ hU₂, AddChar.map_add_eq_mul]
  rfl

/-- Minimal Weyl permutation representative `σ_k` (`k : Fin (n + 1)`) for the `n + 1` double cosets
in `P_{n,1} \ GL_{n+1} / U_{n+1}`, placing index `n` at column `n - k` and preserving relative
order on `{0, ..., n - 1}`. -/
def bruhatPerm {n : ℕ} (k : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) where
  toFun j := ⟨if (j : ℕ) < n - (k : ℕ) then (j : ℕ)
    else if (j : ℕ) = n - (k : ℕ) then n else (j : ℕ) - 1, by
    have hj := j.isLt
    split_ifs
    all_goals omega⟩
  invFun r := ⟨if (r : ℕ) < n - (k : ℕ) then (r : ℕ)
    else if (r : ℕ) = n then n - (k : ℕ) else (r : ℕ) + 1, by
    have hr := r.isLt
    split_ifs
    all_goals omega⟩
  left_inv j := by
    have hj : (j : ℕ) < n + 1 := j.isLt
    have hk : (k : ℕ) < n + 1 := k.isLt
    ext
    dsimp only
    split_ifs
    all_goals omega
  right_inv r := by
    have hr : (r : ℕ) < n + 1 := r.isLt
    have hk : (k : ℕ) < n + 1 := k.isLt
    ext
    dsimp only
    split_ifs
    all_goals omega

/-- At the open-cell index `Fin.last n`, `bruhatPerm` sends `0` to `Fin.last n`. -/
@[scoped simp]
theorem bruhatPerm_open_zero {n : ℕ} :
    bruhatPerm (Fin.last n) 0 = Fin.last n := by
  ext
  simp only [bruhatPerm, Equiv.coe_fn_mk, Fin.val_last, Fin.val_zero, Nat.sub_self,
    lt_self_iff_false, ↓reduceIte]

/-- Permutation matrix representative `w_k` in `GL_{n+1}(R)` associated to `bruhatPerm k`. -/
def bruhatRepGL (R : Type*) [CommRing R] {n : ℕ} (k : Fin (n + 1)) :
    Matrix.GeneralLinearGroup (Fin (n + 1)) R where
  val := Matrix.of fun i j ↦ if i = bruhatPerm k j then 1 else 0
  inv := Matrix.of fun i j ↦ if bruhatPerm k i = j then 1 else 0
  val_inv := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    rw [Finset.sum_eq_single ((bruhatPerm k).symm i)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
    · intro b _ hb
      have hne : i ≠ bruhatPerm k b := fun h ↦ hb (by rw [h, Equiv.symm_apply_apply])
      simp only [hne, ↓reduceIte, zero_mul]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  inv_val := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    rw [Finset.sum_eq_single (bruhatPerm k i)]
    · simp only [↓reduceIte, one_mul, (bruhatPerm k).injective.eq_iff]
    · intro b _ hb
      simp only [Ne.symm hb, ↓reduceIte, zero_mul]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs

private theorem bruhatRepGL_conj_apply {R : Type*} [CommRing R] {n : ℕ}
    (k : Fin (n + 1)) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin (n + 1)) :
    ((↑(bruhatRepGL R k)⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) * M *
      (bruhatRepGL R k : Matrix (Fin (n + 1)) (Fin (n + 1)) R)) i j =
      M (bruhatPerm k i) (bruhatPerm k j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (bruhatPerm k j)]
  · have hcol : (bruhatRepGL R k : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
        (bruhatPerm k j) j = 1 := by simp [bruhatRepGL]
    rw [hcol, mul_one, Matrix.mul_apply, Finset.sum_eq_single (bruhatPerm k i)]
    · have hrow : (↑(bruhatRepGL R k)⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
          i (bruhatPerm k i) = 1 := by simp [bruhatRepGL]
      rw [hrow, one_mul]
    · intro a _ ha
      have hrow0 : (↑(bruhatRepGL R k)⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i a = 0 := by
        simp [bruhatRepGL, Ne.symm ha]
      rw [hrow0, zero_mul]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  · intro b _ hb
    have hcol0 : (bruhatRepGL R k : Matrix (Fin (n + 1)) (Fin (n + 1)) R) b j = 0 := by
      simp [bruhatRepGL, hb]
    rw [hcol0, mul_zero]
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

/-- Simple superdiagonal root element inside `w_k⁻¹ N_{n,1} w_k ∩ U_{n+1}` for any non-open
Bruhat index `k` satisfying `(k : ℕ) + 1 ≤ n`. -/
def nonOpenRootMat (R : Type*) [CommRing R] {n : ℕ}
    (k : Fin (n + 1)) (hk : (k : ℕ) + 1 ≤ n) (t : R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  (↑(bruhatRepGL R k)⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
    parabolicUnip (Pi.single (⟨n - ((k : ℕ) + 1), by omega⟩ : Fin n) t) *
    (bruhatRepGL R k : Matrix (Fin (n + 1)) (Fin (n + 1)) R)

private theorem bruhatPerm_sub_one {n : ℕ} (k : Fin (n + 1)) (hk : (k : ℕ) + 1 ≤ n) :
    bruhatPerm k ⟨n - ((k : ℕ) + 1), by omega⟩ = ⟨n - ((k : ℕ) + 1), by omega⟩ := by
  ext
  dsimp only [bruhatPerm, Equiv.coe_fn_mk]
  split_ifs
  all_goals omega

private theorem bruhatPerm_pivot {n : ℕ} (k : Fin (n + 1)) :
    bruhatPerm k ⟨n - (k : ℕ), by omega⟩ = Fin.last n := by
  ext
  dsimp only [bruhatPerm, Equiv.coe_fn_mk, Fin.val_last]
  split_ifs
  all_goals omega

/-- For `(k : ℕ) + 1 ≤ n`, `nonOpenRootMat R k hk t` lies in `U_{n+1}(R)` and conjugates by `w_k`
into `N_{n,1}(R)`. -/
theorem isUpperUnitri_nonOpenRoot {R : Type*} [CommRing R] {n : ℕ}
    (k : Fin (n + 1)) (hk : (k : ℕ) + 1 ≤ n) (t : R) :
    IsUpperUnitri (nonOpenRootMat R k hk t) ∧
      (bruhatRepGL R k : Matrix (Fin (n + 1)) (Fin (n + 1)) R) * nonOpenRootMat R k hk t =
        parabolicUnip (Pi.single (⟨n - ((k : ℕ) + 1), by omega⟩ : Fin n) t) *
          (bruhatRepGL R k : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
  refine ⟨⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, ?_⟩
  · rw [nonOpenRootMat, bruhatRepGL_conj_apply, parabolicUnip_diag]
  · rw [nonOpenRootMat, bruhatRepGL_conj_apply]
    have hij_val : (j : ℕ) < (i : ℕ) := hij
    have hne : bruhatPerm k i ≠ bruhatPerm k j := fun h ↦
      Nat.ne_of_gt hij_val (congrArg Fin.val ((bruhatPerm k).injective h))
    rw [parabolicUnip, Matrix.add_apply, Matrix.one_apply_ne hne, zero_add,
      parabolicShearLin_apply]
    split_ifs with hpi hpj
    · have hpj_eq : j = ⟨n - (k : ℕ), by omega⟩ := by
        apply (bruhatPerm k).injective
        rw [bruhatPerm_pivot]
        exact Fin.ext hpj
      have hjb : (j : ℕ) = n - (k : ℕ) := congrArg Fin.val hpj_eq
      have hpi_val : (bruhatPerm k i : ℕ) = (i : ℕ) - 1 := by
        dsimp only [bruhatPerm, Equiv.coe_fn_mk]
        split_ifs
        all_goals omega
      have hsingle : (⟨(bruhatPerm k i : ℕ), hpi⟩ : Fin n) ≠
          ⟨n - ((k : ℕ) + 1), by omega⟩ := fun heq ↦ by
        have hv : (bruhatPerm k i : ℕ) = n - ((k : ℕ) + 1) := congrArg Fin.val heq
        omega
      simp only [Pi.single_apply, hsingle, ↓reduceIte]
    · rfl
    · rfl
  · rw [nonOpenRootMat, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Units.mul_inv (bruhatRepGL R k), Matrix.one_mul]

/-- Exact superdiagonal evaluation `superdiagLin (nonOpenRootMat R k hk t) = t` for every non-open
Bruhat cell `(k : ℕ) + 1 ≤ n`. -/
@[scoped simp]
theorem superdiag_nonOpenRootMat {R : Type*} [CommRing R] {n : ℕ}
    (k : Fin (n + 1)) (hk : (k : ℕ) + 1 ≤ n) (t : R) :
    superdiagLin R n (nonOpenRootMat R k hk t) = t := by
  change (∑ i : Fin n, nonOpenRootMat R k hk t i.castSucc i.succ) = t
  let r₀ : Fin n := ⟨n - ((k : ℕ) + 1), by omega⟩
  rw [Finset.sum_eq_single r₀]
  · rw [nonOpenRootMat, bruhatRepGL_conj_apply]
    have hcast : r₀.castSucc = ⟨n - ((k : ℕ) + 1), by omega⟩ := rfl
    have hsucc : r₀.succ = ⟨n - (k : ℕ), by omega⟩ := Fin.ext (by
      change (n - ((k : ℕ) + 1)) + 1 = n - (k : ℕ)
      omega)
    rw [hcast, hsucc, bruhatPerm_sub_one k hk, bruhatPerm_pivot k]
    exact (parabolicUnip_castSucc_last _ r₀).trans (Pi.single_eq_same _ _)
  · intro i _ hi
    rw [nonOpenRootMat, bruhatRepGL_conj_apply]
    have hne : bruhatPerm k i.castSucc ≠ bruhatPerm k i.succ := fun h ↦ by
      have hv : (i : ℕ) = (i : ℕ) + 1 := congrArg Fin.val ((bruhatPerm k).injective h)
      omega
    rw [parabolicUnip, Matrix.add_apply, Matrix.one_apply_ne hne, zero_add,
      parabolicShearLin_apply]
    split_ifs with hpi hpj
    · have hpj_eq : i.succ = ⟨n - (k : ℕ), by omega⟩ := by
        apply (bruhatPerm k).injective
        rw [bruhatPerm_pivot]
        exact Fin.ext hpj
      have hival : (i : ℕ) + 1 = n - (k : ℕ) := congrArg Fin.val hpj_eq
      exact absurd (Fin.ext (by omega : (i : ℕ) = n - ((k : ℕ) + 1))) hi
    · rfl
    · rfl
  · exact fun habs ↦ absurd (Finset.mem_univ r₀) habs

/-- Left-`N_{n,1}`-invariance predicate on functions `Mat_{n+1}(R) → K`. -/
def IsLeftRadInvariant {R K : Type*} [CommRing R] {n : ℕ}
    (Φ : Matrix (Fin (n + 1)) (Fin (n + 1)) R → K) : Prop :=
  ∀ (v : Fin n → R) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R),
    Φ (parabolicUnip v * M) = Φ M

/-- Mirabolic bottom-row kernel `M ↦ f (M (Fin.last n))` factoring through `N_{n,1} \ Mat_{n+1}`. -/
def bottomRowMap {R K : Type*} {n : ℕ}
    (f : (Fin (n + 1) → R) → K) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : K :=
  f (M (Fin.last n))

/-- Every bottom-row kernel `bottomRowMap f` satisfies `IsLeftRadInvariant`. -/
theorem isLeftRadInvariant_bottomRow {R K : Type*} [CommRing R] {n : ℕ}
    (f : (Fin (n + 1) → R) → K) :
    IsLeftRadInvariant (bottomRowMap f) := by
  intro v M
  change f ((parabolicUnip v * M) (Fin.last n)) = f (M (Fin.last n))
  refine congrArg f (funext fun j ↦ ?_)
  rw [parabolicUnip, add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
  have hz : ∑ k : Fin (n + 1), parabolicShearLin R n v (Fin.last n) k * M k j = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [parabolicShearLin_last_row, zero_mul]
  rw [hz, add_zero]

/-- Concrete example verifying `IsLeftRadInvariant` on `Mat_3(ℤ)`. -/
theorem isLeftRadInvariant_ground :
    IsLeftRadInvariant (bottomRowMap (fun row : Fin 3 → ℤ ↦ row 0)) :=
  isLeftRadInvariant_bottomRow _

private theorem addChar_sum_eq_zero {A K : Type*} [AddCommGroup A] [Fintype A]
    [CommRing K] [IsDomain K] (ψ : AddChar A K) (hψ : ∃ a : A, ψ a ≠ 1) :
    ∑ x : A, ψ x = 0 := by
  rcases hψ with ⟨a, ha⟩
  have hshift : ψ a * ∑ x : A, ψ x = ∑ x : A, ψ x := by
    rw [Finset.mul_sum]
    simp_rw [← AddChar.map_add_eq_mul]
    exact Fintype.sum_equiv (Equiv.addLeft a)
      (fun x ↦ ψ (a + x)) (fun y ↦ ψ y) (fun _ ↦ rfl)
  have hsub : (ψ a - 1) * ∑ x : A, ψ x = 0 := by rw [sub_mul, one_mul, hshift, sub_self]
  rcases mul_eq_zero.mp hsub with h₁ | h₂
  · exact absurd (sub_eq_zero.mp h₁) ha
  · exact h₂

/-- Character-orthogonality annihilation of the twisted root-subgroup orbital sum on every
non-open Bruhat cell `(k : ℕ) + 1 ≤ n` for left-`N_{n,1}`-invariant `Φ`. -/
theorem nonOpenOrbitalSum_eq_zero {R K : Type*} [CommRing R] [Fintype R]
    [CommRing K] [IsDomain K] {n : ℕ}
    (k : Fin (n + 1)) (hk : (k : ℕ) + 1 ≤ n)
    (ψ : AddChar R K) (hψ : ∃ r : R, ψ r ≠ 1)
    {Φ : Matrix (Fin (n + 1)) (Fin (n + 1)) R → K} (hΦ : IsLeftRadInvariant Φ)
    (g : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    ∑ t : R, Φ ((bruhatRepGL R k : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
        nonOpenRootMat R k hk t * g) *
      whittakerCharVal ψ (nonOpenRootMat R k hk t) = 0 := by
  have hconst : ∀ t : R,
      Φ ((bruhatRepGL R k : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
        nonOpenRootMat R k hk t * g) =
      Φ ((bruhatRepGL R k : Matrix (Fin (n + 1)) (Fin (n + 1)) R) * g) := fun t ↦ by
    rw [(isUpperUnitri_nonOpenRoot k hk t).2, Matrix.mul_assoc, hΦ]
  have hchar : ∀ t : R, whittakerCharVal ψ (nonOpenRootMat R k hk t) = ψ t := fun t ↦ by
    rw [whittakerCharVal, superdiag_nonOpenRootMat]
  simp_rw [hconst, hchar, ← Finset.mul_sum]
  rw [addChar_sum_eq_zero ψ hψ, mul_zero]

/-- Trivial intersection `w_0⁻¹ N_{n,1} w_0 ∩ U_{n+1} = {1}` at the unique longest/open Bruhat
representative `bruhatRepGL R (Fin.last n)`. -/
theorem openCell_unip_inter_unitri {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    IsUpperUnitri ((↑(bruhatRepGL R (Fin.last n))⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
      parabolicUnip v *
      (bruhatRepGL R (Fin.last n) : Matrix (Fin (n + 1)) (Fin (n + 1)) R)) ↔ v = 0 := by
  constructor
  · intro hU
    ext r
    rw [Pi.zero_apply]
    have hzero := hU.2 r.succ 0 (Fin.succ_pos r)
    rw [bruhatRepGL_conj_apply] at hzero
    have hp_succ : bruhatPerm (Fin.last n) r.succ = r.castSucc := by
      ext
      dsimp only [bruhatPerm, Equiv.coe_fn_mk, Fin.val_last, Fin.val_succ, Fin.val_castSucc]
      split_ifs
      all_goals omega
    rw [hp_succ, bruhatPerm_open_zero, parabolicUnip_castSucc_last] at hzero
    exact hzero
  · intro hv
    subst hv
    rw [parabolicUnip_zero, mul_one, Units.inv_mul (bruhatRepGL R (Fin.last n))]
    exact ⟨fun _ ↦ Matrix.one_apply_eq _, fun i j hij ↦
      Matrix.one_apply_ne (fun h ↦ Nat.ne_of_gt hij (congrArg Fin.val h))⟩

/-- Full `(n + 1)`-cell parabolic Bruhat Whittaker collapse: summing the root-intersection orbital
contributions across all `k : Fin (n + 1)` annihilates every non-open cell `(k : ℕ) + 1 ≤ n` and
isolates the open-cell term `Φ (w_n * g)`. -/
theorem bruhatCellSum_eq_openCell {R K : Type*} [CommRing R] [Fintype R]
    [CommRing K] [IsDomain K] {n : ℕ}
    (ψ : AddChar R K) (hψ : ∃ r : R, ψ r ≠ 1)
    {Φ : Matrix (Fin (n + 1)) (Fin (n + 1)) R → K} (hΦ : IsLeftRadInvariant Φ)
    (g : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (∑ k : Fin (n + 1),
      if hk : (k : ℕ) + 1 ≤ n then
        ∑ t : R, Φ ((bruhatRepGL R k : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
            nonOpenRootMat R k hk t * g) *
          whittakerCharVal ψ (nonOpenRootMat R k hk t)
      else
        Φ ((bruhatRepGL R k : Matrix (Fin (n + 1)) (Fin (n + 1)) R) * g) *
          whittakerCharVal (n := n) ψ 1) =
      Φ ((bruhatRepGL R (Fin.last n) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) * g) := by
  rw [Fin.sum_univ_castSucc]
  have hpre : (∑ i : Fin n,
      if hk : (i.castSucc : ℕ) + 1 ≤ n then
        ∑ t : R, Φ ((bruhatRepGL R i.castSucc : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
            nonOpenRootMat R i.castSucc hk t * g) *
          whittakerCharVal ψ (nonOpenRootMat R i.castSucc hk t)
      else
        Φ ((bruhatRepGL R i.castSucc : Matrix (Fin (n + 1)) (Fin (n + 1)) R) * g) *
          whittakerCharVal (n := n) ψ 1) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : (i.castSucc : ℕ) + 1 ≤ n := i.isLt
    simp only [hi, ↓reduceDIte]
    exact nonOpenOrbitalSum_eq_zero i.castSucc hi ψ hψ hΦ g
  have hnot : ¬ ((Fin.last n : ℕ) + 1 ≤ n) := by
    rw [Fin.val_last]
    omega
  rw [hpre, zero_add]
  simp only [hnot, ↓reduceDIte, whittakerCharVal, superdiagLin_one, AddChar.map_zero_eq_one,
    mul_one]

end BruhatWhittaker

/-! ### 3. Unramified local Casselman-Shalika parabolic Whittaker evaluation -/

section CasselmanShalika

/-- Contragredient local Euler polynomial `P_v^∨(T) = ∏_{i : Fin n} (1 - α_v(i)⁻¹ T)` over `ℂ`. -/
def dualEulerPoly {n : ℕ} (α : Fin n → ℂ) : Polynomial ℂ :=
  ∏ i : Fin n, (1 - Polynomial.C (α i)⁻¹ * Polynomial.X)

/-- Constant-term normalization `P_v^∨(0) = 1` of the contragredient local Euler polynomial. -/
@[scoped simp]
theorem eval_zero_dualEulerPoly {n : ℕ} (α : Fin n → ℂ) : (dualEulerPoly α).eval 0 = 1 := by
  rw [dualEulerPoly, Polynomial.eval_prod]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, mul_zero, sub_zero]

/-- Degree upper bound `natDegree (dualEulerPoly α) ≤ n` for any Satake tuple `α`. -/
theorem natDegree_dualEulerPoly_le {n : ℕ} (α : Fin n → ℂ) : (dualEulerPoly α).natDegree ≤ n := by
  rw [dualEulerPoly]
  refine (Polynomial.natDegree_prod_le Finset.univ
    (fun i : Fin n ↦ 1 - Polynomial.C (α i)⁻¹ * Polynomial.X)).trans ?_
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (1 - Polynomial.C (α i)⁻¹ * Polynomial.X).natDegree ≤ 1 := fun i _ ↦ by
    refine (Polynomial.natDegree_sub_le 1 (Polynomial.C (α i)⁻¹ * Polynomial.X)).trans ?_
    rw [Polynomial.natDegree_one, zero_max]
    exact Polynomial.natDegree_mul_le.trans
      (by simp [Polynomial.natDegree_C, Polynomial.natDegree_X])
  refine (Finset.sum_le_sum hle).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, le_refl]

/-- Exact degree `natDegree (dualEulerPoly α) = n` when all Satake parameters `α i` are nonzero. -/
theorem natDegree_dualEulerPoly_eq {n : ℕ} {α : Fin n → ℂ} (hα : ∀ i : Fin n, α i ≠ 0) :
    (dualEulerPoly α).natDegree = n := by
  rw [dualEulerPoly]
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (1 - Polynomial.C (α i)⁻¹ * Polynomial.X) ≠ 0 := fun i _ hzero ↦ by
    have hev := congrArg (Polynomial.eval 0) hzero
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_zero, sub_zero, Polynomial.eval_zero, one_ne_zero] at hev
  rw [Polynomial.natDegree_prod Finset.univ _ hne]
  have hdeg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (1 - Polynomial.C (α i)⁻¹ * Polynomial.X).natDegree = 1 := fun i _ ↦ by
    have hneg_ne : -(α i)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (hα i))
    rw [sub_eq_add_neg, add_comm, ← neg_mul, ← Polynomial.C_neg]
    have hdeg_lt : (1 : Polynomial ℂ).natDegree <
        (Polynomial.C (-(α i)⁻¹) * Polynomial.X).natDegree := by
      rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul_X _ hneg_ne]
      exact Nat.zero_lt_one
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg_lt,
      Polynomial.natDegree_C_mul_X _ hneg_ne]
  rw [Finset.sum_congr rfl hdeg]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- Reciprocal local Euler factor `L_v(1 + s, π_v^∨)⁻¹ = P_v^∨(q_v^{-(1 + s)})`. -/
def invLocalLFactor {n : ℕ} (qv : ℕ) (α : Fin n → ℂ) (s : ℂ) : ℂ :=
  (dualEulerPoly α).eval ((qv : ℂ) ^ (-(1 + s)))

/-- Product expansion of `invLocalLFactor` over `Fin n`. -/
theorem invLocalLFactor_eq_prod {n : ℕ} (qv : ℕ) {α : Fin n → ℂ} (hα : ∀ i : Fin n, α i ≠ 0)
    (s : ℂ) : invLocalLFactor qv α s = ∏ i : Fin n, (1 - (α i)⁻¹ * (qv : ℂ) ^ (-(1 + s))) := by
  rw [invLocalLFactor, dualEulerPoly, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ mul_left_cancel₀ (hα i) ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]

private theorem pow_half_le_prod {n : ℕ} (f : Fin n → ℝ) (hf : ∀ i : Fin n, (2⁻¹ : ℝ) ≤ f i) :
    (2⁻¹ : ℝ) ^ n ≤ ∏ i : Fin n, f i := by
  induction n with
  | zero => simp only [pow_zero, Finset.univ_eq_empty, Finset.prod_empty, le_refl]
  | succ _ ih =>
    rw [pow_succ', Fin.prod_univ_succ]
    refine mul_le_mul (hf 0) (ih (fun j ↦ f j.succ) (fun j ↦ hf j.succ)) (by positivity) ?_
    exact (by positivity : (0 : ℝ) ≤ 2⁻¹).trans (hf 0)

/-- Quantitative lower bound `(1 : ℝ) ≤ 2 ^ n * ‖invLocalLFactor qv α s‖` on `0 ≤ s.re` for
unitary Satake parameters `‖α i‖ = 1` and residue cardinality `2 ≤ qv`. -/
theorem norm_invLocalLFactor_lower {n : ℕ} {qv : ℕ} (hq : 2 ≤ qv)
    {α : Fin n → ℂ} (hα : ∀ i : Fin n, ‖α i‖ = 1) {s : ℂ} (hs : 0 ≤ s.re) :
    (1 : ℝ) ≤ (2 : ℝ) ^ n * ‖invLocalLFactor qv α s‖ := by
  have hα_ne : ∀ i : Fin n, α i ≠ 0 := fun i h0 ↦ by simpa [h0] using hα i
  rw [invLocalLFactor_eq_prod qv hα_ne s, norm_prod]
  have hfac : ∀ i : Fin n, (2⁻¹ : ℝ) ≤ ‖1 - (α i)⁻¹ * (qv : ℂ) ^ (-(1 + s))‖ := fun i ↦ by
    have hexp : (-(1 + s)).re ≤ (-1 : ℂ).re := by
      simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
      linarith
    have hcpow_le : ‖(qv : ℂ) ^ (-(1 + s))‖ ≤ ‖(qv : ℂ) ^ (-1 : ℂ)‖ :=
      Complex.norm_natCast_cpow_le_norm_natCast_cpow_of_pos (by omega) hexp
    have hcpow_neg_one : ‖(qv : ℂ) ^ (-1 : ℂ)‖ ≤ (2⁻¹ : ℝ) := by
      rw [Complex.cpow_neg_one, norm_inv, Complex.norm_natCast]
      exact inv_anti₀ (by positivity) (Nat.ofNat_le_cast.mpr hq)
    have hprod_norm : ‖(α i)⁻¹ * (qv : ℂ) ^ (-(1 + s))‖ ≤ (2⁻¹ : ℝ) := by
      rw [norm_mul, norm_inv, hα i, inv_one, one_mul]
      exact hcpow_le.trans hcpow_neg_one
    have htri := norm_sub_norm_le (1 : ℂ) ((α i)⁻¹ * (qv : ℂ) ^ (-(1 + s)))
    rw [norm_one] at htri
    linarith
  have hmul := mul_le_mul_of_nonneg_left (pow_half_le_prod _ hfac)
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
  have hcancel : (2 : ℝ) ^ n * (2⁻¹ : ℝ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  linarith

/-- Ramanujan-tempered local Euler nonvanishing in the right half-plane `0 < s.re` (`2 ≤ qv`). -/
theorem invLocalLFactor_ne_zero_re_pos {n : ℕ} {qv : ℕ} (hq : 2 ≤ qv)
    {α : Fin n → ℂ} (hα : ∀ i : Fin n, ‖α i‖ = 1) {s : ℂ} (hs : 0 < s.re) :
    invLocalLFactor qv α s ≠ 0 := fun hzero ↦ by
  have hlow := norm_invLocalLFactor_lower hq hα hs.le
  rw [hzero, norm_zero, mul_zero] at hlow
  linarith

/-- Tempered local Euler nonvanishing on the vertical edge `s = I * t` (`2 ≤ qv`). -/
theorem invLocalLFactor_ne_zero_edge {n : ℕ} {qv : ℕ} (hq : 2 ≤ qv)
    {α : Fin n → ℂ} (hα : ∀ i : Fin n, ‖α i‖ = 1) (t : ℝ) :
    invLocalLFactor qv α (Complex.I * (t : ℂ)) ≠ 0 := fun hzero ↦ by
  have hs : 0 ≤ (Complex.I * (t : ℂ)).re := by
    simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul,
      Complex.ofReal_re, Complex.ofReal_im, sub_self, le_refl]
  have hlow := norm_invLocalLFactor_lower hq hα hs
  rw [hzero, norm_zero, mul_zero] at hlow
  linarith

/-- Finite-group conductor-zero shell identity: if `ψ` is trivial on an additive subgroup `H ≤ A`
and nontrivial on `A`, then summing `ψ` over the first ramified shell `A \ H` gives `- #H`. -/
theorem conductorZeroShell_sum {A : Type*} [AddCommGroup A] [Fintype A]
    (H : AddSubgroup A) [DecidablePred (· ∈ H)] (ψ : AddChar A ℂ)
    (htriv : ∀ h : A, h ∈ H → ψ h = 1) (hnontriv : ∃ a : A, ψ a ≠ 1) :
    (∑ x ∈ Finset.univ.filter (fun x : A ↦ x ∉ H), ψ x) =
      -((Fintype.card H : ℕ) : ℂ) := by
  have htot : ∑ x : A, ψ x = 0 := addChar_sum_eq_zero ψ hnontriv
  have hsplit : (∑ x ∈ Finset.univ.filter (fun x : A ↦ x ∈ H), ψ x) +
      (∑ x ∈ Finset.univ.filter (fun x : A ↦ x ∉ H), ψ x) = ∑ x : A, ψ x :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : A ↦ x ∈ H) (fun x ↦ ψ x)
  have hH_sum : (∑ x ∈ Finset.univ.filter (fun x : A ↦ x ∈ H), ψ x) =
      ((Fintype.card H : ℕ) : ℂ) := by
    have hconst : ∀ x ∈ Finset.univ.filter (fun x : A ↦ x ∈ H), ψ x = (1 : ℂ) :=
      fun x hx ↦ htriv x (Finset.mem_filter.mp hx).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_one]
    exact congrArg Nat.cast (Fintype.card_subtype (· ∈ H)).symm
  rw [htot, hH_sum] at hsplit
  exact eq_neg_of_add_eq_zero_right hsplit

/-- Local `p`-adic valuation-shell character weight: `1` at `0`, `-1` at `1`, `0` for `m ≥ 2`. -/
def shellCharWeight (m : ℕ) : ℂ := if m = 0 then 1 else if m = 1 then -1 else 0

/-- Cancellation `shellCharWeight 0 + shellCharWeight 1 = 0` across the first two shells. -/
@[scoped simp]
theorem shellCharWeight_sum_zero : shellCharWeight 0 + shellCharWeight 1 = 0 := by
  simp [shellCharWeight]

/-- Single-root local Iwasawa valuation-shell summand at depth `m : ℕ`. -/
def rootShellTerm (qv : ℕ) (αi s : ℂ) (m : ℕ) : ℂ :=
  shellCharWeight m * ((αi⁻¹ * (qv : ℂ) ^ (-(1 + s))) ^ m)

/-- Unconditional summability of the local `p`-adic valuation-shell series `rootShellTerm`. -/
theorem summable_rootShellTerm (qv : ℕ) (αi s : ℂ) : Summable (rootShellTerm qv αi s) := by
  refine summable_of_ne_finset_zero (s := {0, 1}) fun m hm ↦ ?_
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  simp only [rootShellTerm, shellCharWeight, hm.1, hm.2, ↓reduceIte, zero_mul]

/-- Unramified spherical Whittaker value `W_v^0(e, f_{v, s}^0)` as an `n`-root shell product. -/
def sphericalWhittakerVal {n : ℕ} (qv : ℕ) (α : Fin n → ℂ) (s : ℂ) : ℂ :=
  ∏ i : Fin n, ∑' m : ℕ, rootShellTerm qv (α i) s m

/-- Casselman-Shalika spherical evaluation `W_v^0(e, f_{v, s}^0) = L_v(1 + s, π_v^∨)⁻¹`. -/
theorem casselmanShalika_eval {n : ℕ} (qv : ℕ) {α : Fin n → ℂ} (hα : ∀ i : Fin n, α i ≠ 0)
    (s : ℂ) : sphericalWhittakerVal qv α s = invLocalLFactor qv α s := by
  rw [sphericalWhittakerVal, invLocalLFactor_eq_prod qv hα s]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsupp : ∀ m : ℕ, m ∉ ({0, 1} : Finset ℕ) → rootShellTerm qv (α i) s m = 0 := by
    intro m hm
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp only [rootShellTerm, shellCharWeight, hm.1, hm.2, ↓reduceIte, zero_mul]
  rw [tsum_eq_sum hsupp, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  simp only [rootShellTerm, shellCharWeight, ↓reduceIte, pow_zero, mul_one,
    one_ne_zero, pow_one, neg_one_mul]
  ring

end CasselmanShalika

/-! ### 4. Controllable bad-place Kirillov test sections and global Shahidi factorization -/

section GlobalShahidi

/-- Canonical residue cardinality `q_v = absNorm(p_v)` of a finite place `v` of `E`. -/
def placeResCard {E : Type*} [Field E] [NumberField E]
    (v : HeightOneSpectrum (RingOfIntegers E)) : ℕ := Ideal.absNorm v.asIdeal

/-- Strict prime-power residue bound `2 ≤ placeResCard v` for every finite place `v` of `E`. -/
theorem two_le_placeResCard {E : Type*} [Field E] [NumberField E]
    (v : HeightOneSpectrum (RingOfIntegers E)) : 2 ≤ placeResCard v := by
  have h0 : placeResCard v ≠ 0 := by
    rw [placeResCard, ne_eq, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  have h1 : placeResCard v ≠ 1 := by
    rw [placeResCard, ne_eq, Ideal.absNorm_eq_one_iff]
    exact v.isPrime.ne_top
  omega

/-- Local `ℂ`-linear Kirillov-Whittaker functional on `(Fin n → E) →₀ ℂ`. -/
def kirillovWhittakerLin (E : Type*) [Field E] (n : ℕ) (ψv : AddChar E ℂ) :
    ((Fin n → E) →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.lsum ℂ fun x ↦
    { toFun := fun c ↦ c * ψv (-(∑ i : Fin n, x i))
      map_add' := fun c₁ c₂ ↦ add_mul c₁ c₂ _
      map_smul' := fun _ _ ↦ by simp only [smul_eq_mul, RingHom.id_apply, mul_assoc] }

/-- Compactly-supported Kirillov test section on `Pi.single ⟨0, hn⟩ 1` calibrated to `cv`. -/
def kirillovShiftSec (E : Type*) [Field E] {n : ℕ} (hn : 1 ≤ n)
    (ψv : AddChar E ℂ) (cv : ℂ) : (Fin n → E) →₀ ℂ :=
  Finsupp.single (Pi.single (⟨0, hn⟩ : Fin n) (1 : E)) (cv * ψv 1)

/-- The unipotent anchor of `kirillovShiftSec` is non-identity in `GL_{n+1}(E)` for `1 ≤ n`. -/
theorem parabolicUnip_anchor_ne_one (E : Type*) [Field E] {n : ℕ} (hn : 1 ≤ n) :
    parabolicUnip (Pi.single (⟨0, hn⟩ : Fin n) (1 : E)) ≠ 1 := by
  intro heq
  let i₀ : Fin n := ⟨0, hn⟩
  have hent := congrFun (congrFun heq i₀.castSucc) (Fin.last n)
  have hne : i₀.castSucc ≠ Fin.last n := fun h ↦ Nat.ne_of_lt i₀.isLt (congrArg Fin.val h)
  rw [parabolicUnip_castSucc_last, Pi.single_eq_same, Matrix.one_apply_ne hne] at hent
  exact one_ne_zero hent

/-- Exact Kirillov evaluation `kirillovWhittakerLin E n ψv (kirillovShiftSec ...) = cv`. -/
@[scoped simp]
theorem kirillovShiftSec_eval (E : Type*) [Field E] {n : ℕ} (hn : 1 ≤ n)
    (ψv : AddChar E ℂ) (cv : ℂ) :
    kirillovWhittakerLin E n ψv (kirillovShiftSec E hn ψv cv) = cv := by
  rw [kirillovShiftSec, kirillovWhittakerLin, Finsupp.lsum_single]
  change (cv * ψv 1) * ψv (-(∑ i : Fin n, Pi.single (⟨0, hn⟩ : Fin n) (1 : E) i)) = cv
  have hsum : (∑ i : Fin n, Pi.single (⟨0, hn⟩ : Fin n) (1 : E) i) = 1 := by
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · exact Pi.single_eq_same _ _
    · intro b _ hb
      simp only [Pi.single_apply, hb, ↓reduceIte]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  rw [hsum, mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel,
    AddChar.map_zero_eq_one, mul_one]

/-- Cleared-denominator global Shahidi relation `L^S(1 + s, π^∨) E_ψ(s) = ∏_{v ∈ S} W_v(s)`. -/
def IsShahidiClearedRel {E : Type*} [Field E]
    (S : Finset (HeightOneSpectrum (RingOfIntegers E))) (Lpartial Ewhitt : ℂ → ℂ)
    (Wloc : HeightOneSpectrum (RingOfIntegers E) → ℂ → ℂ) (s : ℂ) : Prop :=
  Lpartial s * Ewhitt s = ∏ v ∈ S, Wloc v s

/-- Finite-cutoff partial contragredient Euler product over `T \ S`. -/
def cutoffPartialL (E : Type*) [Field E] [NumberField E]
    [DecidableEq (HeightOneSpectrum (RingOfIntegers E))] {n : ℕ}
    (S T : Finset (HeightOneSpectrum (RingOfIntegers E)))
    (α : HeightOneSpectrum (RingOfIntegers E) → Fin n → ℂ) (s : ℂ) : ℂ :=
  ∏ v ∈ T \ S, (invLocalLFactor (placeResCard v) (α v) s)⁻¹

/-- Finite-cutoff global open-cell Whittaker Euler product over `S` and `T \ S`. -/
def cutoffWhittaker (E : Type*) [Field E] [NumberField E]
    [DecidableEq (HeightOneSpectrum (RingOfIntegers E))] {n : ℕ}
    (S T : Finset (HeightOneSpectrum (RingOfIntegers E)))
    (Wbad : HeightOneSpectrum (RingOfIntegers E) → ℂ → ℂ)
    (α : HeightOneSpectrum (RingOfIntegers E) → Fin n → ℂ) (s : ℂ) : ℂ :=
  (∏ v ∈ S, Wbad v s) * ∏ v ∈ T \ S, sphericalWhittakerVal (placeResCard v) (α v) s

/-- Finite-cutoff Casselman-Shalika realization of `IsShahidiClearedRel` on `0 ≤ s.re`. -/
theorem isShahidiClearedRel_cutoff (E : Type*) [Field E] [NumberField E]
    [DecidableEq (HeightOneSpectrum (RingOfIntegers E))] {n : ℕ}
    (S T : Finset (HeightOneSpectrum (RingOfIntegers E)))
    (Wbad : HeightOneSpectrum (RingOfIntegers E) → ℂ → ℂ)
    {α : HeightOneSpectrum (RingOfIntegers E) → Fin n → ℂ}
    (htemp : ∀ v ∈ T \ S, ∀ i : Fin n, ‖α v i‖ = 1) {s : ℂ} (hs : 0 ≤ s.re) :
    IsShahidiClearedRel S (cutoffPartialL E S T α) (cutoffWhittaker E S T Wbad α) Wbad s := by
  rw [IsShahidiClearedRel, cutoffPartialL, cutoffWhittaker]
  have hcancel : (∏ v ∈ T \ S, (invLocalLFactor (placeResCard v) (α v) s)⁻¹) *
      (∏ v ∈ T \ S, sphericalWhittakerVal (placeResCard v) (α v) s) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun v hv ↦ ?_
    have hα_ne : ∀ i : Fin n, α v i ≠ 0 := fun i h0 ↦ by simpa [h0] using htemp v hv i
    rw [casselmanShalika_eval (placeResCard v) hα_ne s]
    have hne : invLocalLFactor (placeResCard v) (α v) s ≠ 0 := fun hzero ↦ by
      have hlow := norm_invLocalLFactor_lower (two_le_placeResCard v) (htemp v hv) hs
      rw [hzero, norm_zero, mul_zero] at hlow
      linarith
    exact inv_mul_cancel₀ hne
  calc
    (∏ v ∈ T \ S, (invLocalLFactor (placeResCard v) (α v) s)⁻¹) *
        ((∏ v ∈ S, Wbad v s) * ∏ v ∈ T \ S, sphericalWhittakerVal (placeResCard v) (α v) s)
        = (∏ v ∈ S, Wbad v s) * ((∏ v ∈ T \ S, (invLocalLFactor (placeResCard v) (α v) s)⁻¹) *
            ∏ v ∈ T \ S, sphericalWhittakerVal (placeResCard v) (α v) s) := by ring
    _ = ∏ v ∈ S, Wbad v s := by rw [hcancel, mul_one]

/-- Trivial empty-set verification of `IsShahidiClearedRel` over `ℚ`. -/
theorem isShahidiClearedRel_ratEmpty :
    IsShahidiClearedRel (∅ : Finset (HeightOneSpectrum (RingOfIntegers ℚ)))
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ 1) 0 := by simp [IsShahidiClearedRel]

/-- Punctured-quotient global Shahidi Whittaker factorization when `Lpartial s ≠ 0`. -/
theorem shahidi_punctured_quotient {E : Type*} [Field E]
    {S : Finset (HeightOneSpectrum (RingOfIntegers E))} {Lpartial Ewhitt : ℂ → ℂ}
    {Wloc : HeightOneSpectrum (RingOfIntegers E) → ℂ → ℂ} {s : ℂ}
    (hrel : IsShahidiClearedRel S Lpartial Ewhitt Wloc s) (hL : Lpartial s ≠ 0) :
    Ewhitt s = (Lpartial s)⁻¹ * ∏ v ∈ S, Wloc v s := by
  rw [← hrel, ← mul_assoc, inv_mul_cancel₀ hL, one_mul]

/-- Enlargement compatibility `S ⊆ S'` for Shahidi's cleared-denominator factorization. -/
theorem shahidi_enlargement_cleared (E : Type*) [Field E] [NumberField E]
    [DecidableEq (HeightOneSpectrum (RingOfIntegers E))] {n : ℕ}
    {S S' : Finset (HeightOneSpectrum (RingOfIntegers E))} (hsub : S ⊆ S')
    {Lpartial Lpartial' Ewhitt : ℂ → ℂ} {Wloc : HeightOneSpectrum (RingOfIntegers E) → ℂ → ℂ}
    {α : HeightOneSpectrum (RingOfIntegers E) → Fin n → ℂ} {s : ℂ}
    (hα : ∀ v ∈ S' \ S, ∀ i : Fin n, α v i ≠ 0)
    (hsph : ∀ v ∈ S' \ S, Wloc v s = sphericalWhittakerVal (placeResCard v) (α v) s)
    (hLstrip : Lpartial' s =
      Lpartial s * ∏ v ∈ S' \ S, invLocalLFactor (placeResCard v) (α v) s)
    (hrel : IsShahidiClearedRel S Lpartial Ewhitt Wloc s) :
    IsShahidiClearedRel S' Lpartial' Ewhitt Wloc s := by
  rw [IsShahidiClearedRel, hLstrip]
  let Pdiff := ∏ v ∈ S' \ S, invLocalLFactor (placeResCard v) (α v) s
  have hcomm : (Lpartial s * Pdiff) * Ewhitt s = (Lpartial s * Ewhitt s) * Pdiff := by ring
  rw [hcomm, hrel]
  have hmatch : Pdiff = ∏ v ∈ S' \ S, Wloc v s := Finset.prod_congr rfl fun v hv ↦ by
    rw [hsph v hv, casselmanShalika_eval (placeResCard v) (hα v hv) s]
  rw [hmatch, mul_comm, Finset.prod_sdiff hsub]

/-- Enlargement compatibility `S ⊆ S'` in punctured-quotient form on `0 ≤ s.re`. -/
theorem shahidi_enlargement_quotient (E : Type*) [Field E] [NumberField E]
    [DecidableEq (HeightOneSpectrum (RingOfIntegers E))] {n : ℕ}
    {S S' : Finset (HeightOneSpectrum (RingOfIntegers E))} (hsub : S ⊆ S')
    {Lpartial Lpartial' Ewhitt : ℂ → ℂ} {Wloc : HeightOneSpectrum (RingOfIntegers E) → ℂ → ℂ}
    {α : HeightOneSpectrum (RingOfIntegers E) → Fin n → ℂ} {s : ℂ}
    (htemp : ∀ v ∈ S' \ S, ∀ i : Fin n, ‖α v i‖ = 1) (hs : 0 ≤ s.re)
    (hsph : ∀ v ∈ S' \ S, Wloc v s = sphericalWhittakerVal (placeResCard v) (α v) s)
    (hLstrip : Lpartial' s =
      Lpartial s * ∏ v ∈ S' \ S, invLocalLFactor (placeResCard v) (α v) s)
    (hrel : IsShahidiClearedRel S Lpartial Ewhitt Wloc s) (hL : Lpartial s ≠ 0) :
    Lpartial' s ≠ 0 ∧ Ewhitt s = (Lpartial' s)⁻¹ * ∏ v ∈ S', Wloc v s := by
  have hα_ne : ∀ v ∈ S' \ S, ∀ i : Fin n, α v i ≠ 0 :=
    fun v hv i h0 ↦ by simpa [h0] using htemp v hv i
  have hclear' := shahidi_enlargement_cleared E hsub hα_ne hsph hLstrip hrel
  have hprod_ne : (∏ v ∈ S' \ S, invLocalLFactor (placeResCard v) (α v) s) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro v hv hzero
    have hlow := norm_invLocalLFactor_lower (two_le_placeResCard v) (htemp v hv) hs
    rw [hzero, norm_zero, mul_zero] at hlow
    linarith
  have hL' : Lpartial' s ≠ 0 := by
    rw [hLstrip]
    exact mul_ne_zero hL hprod_ne
  exact ⟨hL', shahidi_punctured_quotient hclear' hL'⟩

/-- Shahidi's vertical-edge nonvanishing transfer principle: calibrated Kirillov test sections at
each `v ∈ S` force both `L^S(1 + it, π^∨) ≠ 0` and `E_ψ(e, f, it) ≠ 0`. -/
theorem shahidi_edge_nonvanishing {E : Type*} [Field E] {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (HeightOneSpectrum (RingOfIntegers E)))
    (ψ : HeightOneSpectrum (RingOfIntegers E) → AddChar E ℂ)
    (c : HeightOneSpectrum (RingOfIntegers E) → ℂ) (hc : ∀ v ∈ S, c v ≠ 0)
    {Lpartial Ewhitt : ℂ → ℂ} (t : ℝ)
    (hrel : IsShahidiClearedRel S Lpartial Ewhitt
      (fun v _ ↦ kirillovWhittakerLin E n (ψ v) (kirillovShiftSec E hn (ψ v) (c v)))
      (Complex.I * (t : ℂ))) :
    Lpartial (Complex.I * (t : ℂ)) ≠ 0 ∧ Ewhitt (Complex.I * (t : ℂ)) ≠ 0 := by
  have hrhs_ne : (∏ v ∈ S, kirillovWhittakerLin E n (ψ v)
      (kirillovShiftSec E hn (ψ v) (c v))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro v hv
    rw [kirillovShiftSec_eval]
    exact hc v hv
  rw [IsShahidiClearedRel] at hrel
  exact ⟨fun hL0 ↦ hrhs_ne (by rw [← hrel, hL0, zero_mul]),
    fun hE0 ↦ hrhs_ne (by rw [← hrel, hE0, mul_zero])⟩

end GlobalShahidi

/-! ### 5. Closed `0`-binder concrete ground producers and sharpness counterexamples -/

section ProducersAndSharpness

/-- Pure-data local parabolic Satake and bad-place Kirillov target specification. -/
structure ParabolicEulerSpec where
  /-- Levi rank `n` of the `(n, 1)` maximal parabolic subgroup inside `GL_{n+1}`. -/
  leviRank : ℕ
  /-- Nonarchimedean local residue cardinality `q_v`. -/
  resCard : ℕ
  /-- Local unramified Satake tuple `α_v : Fin leviRank → ℂ`. -/
  satake : Fin leviRank → ℂ
  /-- Prescribed bad-place Kirillov-Whittaker normalization target `c_v`. -/
  badTarget : ℂ

/-- Spherical Casselman-Shalika Whittaker value attached to `P : ParabolicEulerSpec` at `s`. -/
def specSphericalVal (P : ParabolicEulerSpec) (s : ℂ) : ℂ :=
  sphericalWhittakerVal P.resCard P.satake s

/-- Coupled bad-place times unramified spherical Whittaker product attached to `P`. -/
def specGlobalRHS (P : ParabolicEulerSpec) (s : ℂ) : ℂ :=
  P.badTarget * specSphericalVal P s

/-- Tempered admissibility predicate on `ParabolicEulerSpec` (`2 ≤ n`, `2 ≤ q_v`, unitary `α`). -/
def IsTemperedEulerSpec (P : ParabolicEulerSpec) : Prop :=
  2 ≤ P.leviRank ∧ 2 ≤ P.resCard ∧ (∀ i : Fin P.leviRank, ‖P.satake i‖ = 1) ∧ P.badTarget ≠ 0

/-- First closed `0`-binder ground producer: `n = 2`, `q_v = 3`, `α = (i, -i)`, `c_v = 2`. -/
def rankTwoQThreeSpec : ParabolicEulerSpec where
  leviRank := 2
  resCard := 3
  satake i := if (i : ℕ) = 0 then Complex.I else -Complex.I
  badTarget := 2

/-- Second closed `0`-binder ground producer: `n = 3`, `q_v = 5`, `α = (1, i, -i)`, `c_v = 3`. -/
def rankThreeQFiveSpec : ParabolicEulerSpec where
  leviRank := 3
  resCard := 5
  satake i := if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then Complex.I else -Complex.I
  badTarget := 3

/-- Predicate theorem verifying `IsTemperedEulerSpec` on `rankTwoQThreeSpec`. -/
theorem isTempered_rankTwoSpec : IsTemperedEulerSpec rankTwoQThreeSpec := by
  refine ⟨by decide, by decide, fun i ↦ ?_, by norm_num [rankTwoQThreeSpec]⟩
  change ‖if (i : ℕ) = 0 then Complex.I else -Complex.I‖ = 1
  split_ifs
  · exact Complex.norm_I
  · rw [norm_neg, Complex.norm_I]

/-- Predicate theorem verifying `IsTemperedEulerSpec` on `rankThreeQFiveSpec`. -/
theorem isTempered_rankThreeSpec : IsTemperedEulerSpec rankThreeQFiveSpec := by
  refine ⟨by decide, by decide, fun i ↦ ?_, by norm_num [rankThreeQFiveSpec]⟩
  change ‖if (i : ℕ) = 0 then (1 : ℂ) else if (i : ℕ) = 1 then Complex.I else -Complex.I‖ = 1
  split_ifs
  · exact norm_one
  · exact Complex.norm_I
  · rw [norm_neg, Complex.norm_I]

/-- Distinctness of the two closed ground producers `rankTwoQThreeSpec` and `rankThreeQFiveSpec`. -/
theorem rankTwoSpec_ne_rankThree : rankTwoQThreeSpec ≠ rankThreeQFiveSpec := fun heq ↦ by
  have hr : (2 : ℕ) = 3 := congrArg ParabolicEulerSpec.leviRank heq
  omega

/-- Direct `0`-binder component evaluation of `satake` and `badTarget` on `rankTwoQThreeSpec`. -/
theorem rankTwoSpec_satake_bad :
    rankTwoQThreeSpec.satake ⟨0, by decide⟩ = Complex.I ∧
      rankTwoQThreeSpec.satake ⟨1, by decide⟩ = -Complex.I ∧ rankTwoQThreeSpec.badTarget = 2 :=
  ⟨rfl, rfl, rfl⟩

/-- Closed `0`-binder ground evaluation exercising all fields of `rankTwoQThreeSpec`. -/
theorem rankTwoSpec_ground_eval :
    rankTwoQThreeSpec.leviRank = 2 ∧ rankTwoQThreeSpec.resCard = 3 ∧
      9 * specSphericalVal rankTwoQThreeSpec 0 = 10 ∧
      9 * specGlobalRHS rankTwoQThreeSpec 0 = 20 := by
  have hα_ne : ∀ i : Fin rankTwoQThreeSpec.leviRank, rankTwoQThreeSpec.satake i ≠ 0 :=
    fun i h0 ↦ by simpa [h0] using isTempered_rankTwoSpec.2.2.1 i
  have hsph : 9 * specSphericalVal rankTwoQThreeSpec 0 = 10 := by
    rw [specSphericalVal, casselmanShalika_eval _ hα_ne 0, invLocalLFactor_eq_prod _ hα_ne 0]
    change 9 * ∏ i : Fin 2, (1 - (if (i : ℕ) = 0 then Complex.I else -Complex.I)⁻¹ *
      ((3 : ℕ) : ℂ) ^ (-(1 + (0 : ℂ)))) = 10
    rw [Fin.prod_univ_two]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, add_zero,
      Complex.cpow_neg_one, Nat.cast_ofNat, Complex.inv_I, inv_neg, neg_neg]
    calc 9 * ((1 - -Complex.I * (3 : ℂ)⁻¹) * (1 - Complex.I * (3 : ℂ)⁻¹))
        = 9 - 9 * (Complex.I ^ 2 * ((3 : ℂ)⁻¹ ^ 2)) := by ring
      _ = 9 - 9 * ((-1 : ℂ) * ((3 : ℂ)⁻¹ ^ 2)) := by rw [Complex.I_sq]
      _ = 10 := by norm_num
  refine ⟨rfl, rfl, hsph, ?_⟩
  rw [specGlobalRHS, show rankTwoQThreeSpec.badTarget = 2 from rfl]
  calc 9 * ((2 : ℂ) * specSphericalVal rankTwoQThreeSpec 0)
      = 2 * (9 * specSphericalVal rankTwoQThreeSpec 0) := by ring
    _ = 2 * 10 := by rw [hsph]
    _ = 20 := by norm_num

/-- Direct `0`-binder component evaluation of `satake` and `badTarget` on `rankThreeQFiveSpec`. -/
theorem rankThreeSpec_satake_bad :
    rankThreeQFiveSpec.satake ⟨0, by decide⟩ = 1 ∧
      rankThreeQFiveSpec.satake ⟨1, by decide⟩ = Complex.I ∧ rankThreeQFiveSpec.badTarget = 3 :=
  ⟨rfl, rfl, rfl⟩

/-- Closed `0`-binder ground evaluation exercising all fields of `rankThreeQFiveSpec`. -/
theorem rankThreeSpec_ground_eval :
    rankThreeQFiveSpec.leviRank = 3 ∧ rankThreeQFiveSpec.resCard = 5 ∧
      125 * specSphericalVal rankThreeQFiveSpec 0 = 104 ∧
      125 * specGlobalRHS rankThreeQFiveSpec 0 = 312 := by
  have hα_ne : ∀ i : Fin rankThreeQFiveSpec.leviRank, rankThreeQFiveSpec.satake i ≠ 0 :=
    fun i h0 ↦ by simpa [h0] using isTempered_rankThreeSpec.2.2.1 i
  have hsph : 125 * specSphericalVal rankThreeQFiveSpec 0 = 104 := by
    rw [specSphericalVal, casselmanShalika_eval _ hα_ne 0, invLocalLFactor_eq_prod _ hα_ne 0]
    change 125 * ∏ i : Fin 3, (1 - (if (i : ℕ) = 0 then (1 : ℂ)
      else if (i : ℕ) = 1 then Complex.I else -Complex.I)⁻¹ *
      ((5 : ℕ) : ℂ) ^ (-(1 + (0 : ℂ)))) = 104
    rw [Fin.prod_univ_three]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, Fin.val_two,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, add_zero, Complex.cpow_neg_one,
      Nat.cast_ofNat, inv_one, Complex.inv_I, inv_neg, neg_neg]
    calc 125 * ((1 - 1 * (5 : ℂ)⁻¹) * (1 - -Complex.I * (5 : ℂ)⁻¹) * (1 - Complex.I * (5 : ℂ)⁻¹))
        = (25 - 25 * (5 : ℂ)⁻¹) * (5 - 5 * (Complex.I ^ 2 * ((5 : ℂ)⁻¹ ^ 2))) := by ring
      _ = (25 - 25 * (5 : ℂ)⁻¹) * (5 - 5 * ((-1 : ℂ) * ((5 : ℂ)⁻¹ ^ 2))) := by rw [Complex.I_sq]
      _ = 104 := by norm_num
  refine ⟨rfl, rfl, hsph, ?_⟩
  rw [specGlobalRHS, show rankThreeQFiveSpec.badTarget = 3 from rfl]
  calc 125 * ((3 : ℂ) * specSphericalVal rankThreeQFiveSpec 0)
      = 3 * (125 * specSphericalVal rankThreeQFiveSpec 0) := by ring
    _ = 3 * 104 := by rw [hsph]
    _ = 312 := by norm_num

private theorem omegaThree_pow_three :
    (-(2 : ℂ)⁻¹ + ((Real.sqrt 3 : ℝ) : ℂ) * (2 : ℂ)⁻¹ * Complex.I) ^ 3 = 1 := by
  have hsq : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  calc (-(2 : ℂ)⁻¹ + ((Real.sqrt 3 : ℝ) : ℂ) * (2 : ℂ)⁻¹ * Complex.I) ^ 3
      = 1 + (-(3 : ℂ) * (8 : ℂ)⁻¹ * (((Real.sqrt 3 : ℝ) : ℂ) ^ 2) +
          (8 : ℂ)⁻¹ * (((Real.sqrt 3 : ℝ) : ℂ) ^ 2) * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) *
            (Complex.I ^ 2 + 1) +
        ((3 : ℂ) * (8 : ℂ)⁻¹ - (8 : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) *
          ((((Real.sqrt 3 : ℝ) : ℂ) ^ 2) - 3) := by ring
    _ = 1 := by
      rw [Complex.I_sq, hsq]
      ring

/-- Concrete nontrivial cubic additive character on `ZMod 3` valued in `ℂ`. -/
def cubicCharZModThree : AddChar (ZMod 3) ℂ where
  toFun x :=
    (-(2 : ℂ)⁻¹ + ((Real.sqrt 3 : ℝ) : ℂ) * (2 : ℂ)⁻¹ * Complex.I) ^ (x.val : ℕ)
  map_zero_eq_one' := by simp only [ZMod.val_zero, pow_zero]
  map_add_eq_mul' x y := by
    let ω : ℂ := -(2 : ℂ)⁻¹ + ((Real.sqrt 3 : ℝ) : ℂ) * (2 : ℂ)⁻¹ * Complex.I
    change ω ^ (x + y).val = ω ^ x.val * ω ^ y.val
    rw [ZMod.val_add x y]
    have hdiv := Nat.div_add_mod (x.val + y.val) 3
    calc
      ω ^ ((x.val + y.val) % 3)
          = (ω ^ 3) ^ ((x.val + y.val) / 3) * ω ^ ((x.val + y.val) % 3) := by
            rw [omegaThree_pow_three, one_pow, one_mul]
      _ = ω ^ (3 * ((x.val + y.val) / 3) + (x.val + y.val) % 3) := by
            rw [← pow_mul, ← pow_add]
      _ = ω ^ (x.val + y.val) := by rw [hdiv]
      _ = ω ^ x.val * ω ^ y.val := pow_add _ _ _

/-- Sharpness 1a (concrete `GL_3(ZMod 3)` non-open Bruhat cancellation): for `n = 2` at the
nontrivial Weyl representative `k = 1 < 2`, the `cubicCharZModThree`-twisted root-subgroup sum
vanishes identically. -/
theorem sharp_zmodThree_bruhatZero :
    ∑ t : ZMod 3,
      whittakerCharVal cubicCharZModThree
        (nonOpenRootMat (ZMod 3) (⟨1, by decide⟩ : Fin 3) (by decide) t) = 0 := by
  have hnontriv : ∃ r : ZMod 3, cubicCharZModThree r ≠ 1 := by
    refine ⟨1, fun h1 ↦ ?_⟩
    have hval : cubicCharZModThree 1 =
        -(2 : ℂ)⁻¹ + ((Real.sqrt 3 : ℝ) : ℂ) * (2 : ℂ)⁻¹ * Complex.I := by
      change (-(2 : ℂ)⁻¹ + ((Real.sqrt 3 : ℝ) : ℂ) * (2 : ℂ)⁻¹ * Complex.I) ^
        ((1 : ZMod 3).val) = _
      have hv1 : (1 : ZMod 3).val = 1 := rfl
      rw [hv1, pow_one]
    rw [hval] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.add_re, Complex.neg_re, Complex.inv_re, Complex.re_ofNat,
      Complex.normSq_ofNat, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub,
      Complex.one_re] at hre
    norm_num at hre
  have hconst_inv : IsLeftRadInvariant
      (fun _ : Matrix (Fin 3) (Fin 3) (ZMod 3) ↦ (1 : ℂ)) := fun _ _ ↦ rfl
  have hsum := nonOpenOrbitalSum_eq_zero (R := ZMod 3) (K := ℂ)
    (⟨1, by decide⟩ : Fin 3) (by decide) cubicCharZModThree hnontriv hconst_inv 1
  simpa only [one_mul] using hsum

/-- Sharpness 1b (degenerate trivial-character non-annihilation): when the Whittaker character is
replaced by the trivial character `1 : AddChar (ZMod 3) ℂ` on `GL_3(ZMod 3)` (`k = 1 < 2`), the
non-open Bruhat root-subgroup sum equals `3 ≠ 0` and fails to vanish. -/
theorem sharp_trivialChar_bruhatSum :
    (∑ t : ZMod 3,
      whittakerCharVal (1 : AddChar (ZMod 3) ℂ)
        (nonOpenRootMat (ZMod 3) (⟨1, by decide⟩ : Fin 3) (by decide) t)) = 3 ∧
    (∑ t : ZMod 3,
      whittakerCharVal (1 : AddChar (ZMod 3) ℂ)
        (nonOpenRootMat (ZMod 3) (⟨1, by decide⟩ : Fin 3) (by decide) t)) ≠ 0 := by
  have heval : (∑ t : ZMod 3,
      whittakerCharVal (1 : AddChar (ZMod 3) ℂ)
        (nonOpenRootMat (ZMod 3) (⟨1, by decide⟩ : Fin 3) (by decide) t)) = 3 := by
    have h1 : ∀ t : ZMod 3,
        whittakerCharVal (1 : AddChar (ZMod 3) ℂ)
          (nonOpenRootMat (ZMod 3) (⟨1, by decide⟩ : Fin 3) (by decide) t) = 1 := fun _ ↦ rfl
    simp_rw [h1]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_one, Nat.cast_ofNat]
  refine ⟨heval, ?_⟩
  rw [heval]
  norm_num

/-- Sharpness 2 (bad-place Kirillov zero forcing global Whittaker vanishing): over `[Field E]`
(`1 ≤ n`), if a bad place `v₀ ∈ S` carries `c v₀ = 0`, then `E_ψ(e, f, s) = 0` even when
`L^S(1 + s, π^∨) ≠ 0`. -/
theorem sharp_badSection_zero_forces {E : Type*} [Field E] {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (HeightOneSpectrum (RingOfIntegers E))}
    {v₀ : HeightOneSpectrum (RingOfIntegers E)} (hv₀ : v₀ ∈ S)
    (ψ : HeightOneSpectrum (RingOfIntegers E) → AddChar E ℂ)
    (c : HeightOneSpectrum (RingOfIntegers E) → ℂ) (hc₀ : c v₀ = 0)
    {Lpartial Ewhitt : ℂ → ℂ} {s : ℂ} (hL : Lpartial s ≠ 0)
    (hrel : IsShahidiClearedRel S Lpartial Ewhitt
      (fun v _ ↦ kirillovWhittakerLin E n (ψ v) (kirillovShiftSec E hn (ψ v) (c v))) s) :
    Ewhitt s = 0 := by
  rw [shahidi_punctured_quotient hrel hL]
  have hprod0 : (∏ v ∈ S, kirillovWhittakerLin E n (ψ v)
      (kirillovShiftSec E hn (ψ v) (c v))) = 0 := by
    refine Finset.prod_eq_zero hv₀ ?_
    rw [kirillovShiftSec_eval, hc₀]
  rw [hprod0, mul_zero]

/-- Sharpness 3 (`L^S`-zero pole-transfer obstruction): over `[Field E]` (`1 ≤ n`), if
`L^S(1 + s₀, π^∨) = 0` while `c v ≠ 0` on `S`, no finite `E₀ : ℂ` can satisfy Shahidi's
cleared-denominator relation at `s₀`. -/
theorem sharp_LZero_pole_obstruction {E : Type*} [Field E] {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (HeightOneSpectrum (RingOfIntegers E)))
    (ψ : HeightOneSpectrum (RingOfIntegers E) → AddChar E ℂ)
    (c : HeightOneSpectrum (RingOfIntegers E) → ℂ) (hc : ∀ v ∈ S, c v ≠ 0)
    {Lpartial : ℂ → ℂ} {s₀ : ℂ} (hL0 : Lpartial s₀ = 0) :
    ¬ ∃ E₀ : ℂ, IsShahidiClearedRel S Lpartial (fun _ ↦ E₀)
      (fun v _ ↦ kirillovWhittakerLin E n (ψ v) (kirillovShiftSec E hn (ψ v) (c v))) s₀ := by
  rintro ⟨E₀, hrel⟩
  rw [IsShahidiClearedRel, hL0, zero_mul] at hrel
  have hrhs_ne : (∏ v ∈ S, kirillovWhittakerLin E n (ψ v)
      (kirillovShiftSec E hn (ψ v) (c v))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro v hv
    rw [kirillovShiftSec_eval]
    exact hc v hv
  exact hrhs_ne hrel.symm

/-- Sharpness 4 (untempered Satake zero strictly inside `Re(s) > 0`): dropping unitarity
`‖α_v(i)‖ = 1` allows `invLocalLFactor` to vanish at `s = 1` (`Re(1) = 1 > 0`) for `n = 2` and
`q_v = 2` when `α = (1/4, 1)`. -/
theorem sharp_untempered_euler_zero :
    invLocalLFactor 2
      (fun i : Fin 2 ↦ if (i : ℕ) = 0 then (4 : ℂ)⁻¹ else 1) 1 = 0 := by
  have hα_ne : ∀ i : Fin 2, (if (i : ℕ) = 0 then (4 : ℂ)⁻¹ else (1 : ℂ)) ≠ 0 := by
    intro i
    split_ifs
    · norm_num
    · exact one_ne_zero
  rw [invLocalLFactor_eq_prod 2 hα_ne 1, Fin.prod_univ_two]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, inv_inv, inv_one]
  have h11 : -((1 : ℂ) + 1) = -(2 : ℂ) := by ring
  rw [h11, Complex.cpow_neg, Complex.cpow_two]
  norm_num

end ProducersAndSharpness

end NumberTheory.Automorphic.ParabolicWhittakerTerm
