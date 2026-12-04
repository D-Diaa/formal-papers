module

public import PaperLib.LinearAlgebra.SemiTensorProduct.Basic
public import PaperLib.LinearAlgebra.SemiTensorProduct.HyperContract
public import PaperLib.LinearAlgebra.SemiTensorProduct.LexUnfolding

/-!
# Multilinear Semi-Tensor Product Realizations and Mixed Tensors

Iterated column-vector and row-vector left semi-tensor products, structure hypermatrices and
structure matrices for scalar-valued, vector-valued, and mixed `(r, s)`-type multilinear maps,
together with their semi-tensor product matrix realizations inside `namespace Matrix`.

## Main declarations

* `Matrix.stpColVecDim`, `Matrix.stpColVecColDim`, `Matrix.iteratedSemiTensorColVec`: iterated
  column-vector left semi-tensor product `x₀ ⋉ x₁ ⋉ ⋯ ⋉ x_{d-1}`, equated to
  `Matrix.stpColMat (Matrix.iteratedSemiTensorVec x)`.
* `Matrix.stpRowVecRowDim`, `Matrix.stpRowVecColDim`, `Matrix.iteratedSemiTensorRowVec`: iterated
  row-vector left semi-tensor product `ω_{d-1} ⋉ ⋯ ⋉ ω_0`, equated to
  `Matrix.stpRowMat (Matrix.iteratedSemiTensorVec ω)`.
* `Matrix.multilinearTensor`, `Matrix.multilinear_eq_dotProduct_iteratedSemiTensorVec`,
  `Matrix.multilinear_eq_lexRowStackEquiv_semiTensor`,
  `Matrix.multilinear_eq_lexRowStackEquiv_semiTensor_colVec`: structure hypermatrix and STP
  realization of scalar-valued multilinear maps.
* `Matrix.multilinearVecTensor`, `Matrix.lexRowSingleEquiv_multilinearVecTensor_mulVec`,
  `Matrix.multilinearVec_eq_lexRowSingleEquiv_semiTensor`: order-`(d + 1)` structure hypermatrix
  and matrix-1 STP realization of vector-valued multilinear maps.
* `Matrix.mixedTensorStruct`, `Matrix.mixedTensor_eq_dotProduct_mulVec`,
  `Matrix.mixedTensor_eq_semiTensor`: structure matrix `M_Ω` and two-sided STP realization
  `(iteratedSemiTensorRowVec s ω ⋉ mixedTensorStruct T) ⋉ iteratedSemiTensorColVec r x` for
  mixed `(r, s)`-tensors.
* `Matrix.iteratedSemiTensorColVec_zero_dim_sharp`: `0`-dimension sharpness witness for
  `Matrix.stpColVecColDim_eq_one`.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Iterated column-vector and row-vector left semi-tensor products -/

section ReindexHelpers
private lemma reindex_finCongr_comp_multilinear {R : Type*} {a a' a'' b b' b'' : ℕ}
    (ha1 : a = a') (ha2 : a' = a'') (hb1 : b = b') (hb2 : b' = b'')
    (M : Matrix (Fin a) (Fin b) R) :
    reindex (finCongr ha2) (finCongr hb2) (reindex (finCongr ha1) (finCongr hb1) M) =
      reindex (finCongr (ha1.trans ha2)) (finCongr (hb1.trans hb2)) M := by
  subst ha1 ha2 hb1 hb2; rfl
end ReindexHelpers

section MultilinearSTP
variable {R : Type*} [CommSemiring R]

private lemma semiTensor_reindex_right_aux {m n p p' q q' : ℕ}
    (hp : p = p') (hq : q = q') (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    semiTensor A (reindex (finCongr hp) (finCongr hq) B) =
      reindex (finCongr (by rw [hp])) (finCongr (by rw [hp, hq])) (semiTensor A B) := by
  subst hp hq; rfl

private lemma semiTensor_reindex_left_aux {m m' n n' p q : ℕ}
    (hm : m = m') (hn : n = n') (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    semiTensor (reindex (finCongr hm) (finCongr hn) A) B =
      reindex (finCongr (by rw [hm, hn])) (finCongr (by rw [hn])) (semiTensor A B) := by
  subst hm hn; rfl

/-- Row-dimension recursion for `Matrix.iteratedSemiTensorColVec`. -/
def stpColVecDim : {d : ℕ} → (Fin d → ℕ) → ℕ
  | 0, _ => 1
  | d + 1, n => n 0 * (Nat.lcm 1 (stpColVecDim (fun s : Fin d ↦ n s.succ)) / 1)

/-- Definitional expansion of `Matrix.stpColVecDim` at `0`. -/
theorem stpColVecDim_zero (n : Fin 0 → ℕ) : stpColVecDim n = 1 := by rfl

/-- Definitional expansion of `Matrix.stpColVecDim` at `d + 1`. -/
theorem stpColVecDim_succ {d : ℕ} (n : Fin (d + 1) → ℕ) :
    stpColVecDim n = n 0 * (Nat.lcm 1 (stpColVecDim (fun s : Fin d ↦ n s.succ)) / 1) := by rfl

/-- Column-dimension recursion for `Matrix.iteratedSemiTensorColVec`. -/
def stpColVecColDim : {d : ℕ} → (Fin d → ℕ) → ℕ
  | 0, _ => 1
  | d + 1, n =>
      let C := stpColVecColDim (fun s : Fin d ↦ n s.succ)
      let R' := stpColVecDim (fun s : Fin d ↦ n s.succ)
      C * (Nat.lcm 1 R' / R')

/-- Definitional expansion of `Matrix.stpColVecColDim` at `0`. -/
theorem stpColVecColDim_zero (n : Fin 0 → ℕ) : stpColVecColDim n = 1 := by rfl

/-- Definitional expansion of `Matrix.stpColVecColDim` at `d + 1`. -/
theorem stpColVecColDim_succ {d : ℕ} (n : Fin (d + 1) → ℕ) :
    stpColVecColDim n =
      stpColVecColDim (fun s : Fin d ↦ n s.succ) *
        (Nat.lcm 1 (stpColVecDim (fun s : Fin d ↦ n s.succ)) /
          stpColVecDim (fun s : Fin d ↦ n s.succ)) := by rfl

/-- Iterated left semi-tensor product `x₀ ⋉ x₁ ⋉ ⋯ ⋉ x_{d-1}` of `stpColMat (x s)`. -/
def iteratedSemiTensorColVec : (d : ℕ) → {n : Fin d → ℕ} → ((s : Fin d) → Fin (n s) → R) →
    Matrix (Fin (stpColVecDim n)) (Fin (stpColVecColDim n)) R
  | 0, _, _ => (1 : Matrix (Fin 1) (Fin 1) R)
  | d + 1, _, x =>
      semiTensor (stpColMat (x 0)) (iteratedSemiTensorColVec d (fun s : Fin d ↦ x s.succ))

@[simp, grind =] theorem iteratedSemiTensorColVec_zero {n : Fin 0 → ℕ}
    (x : (s : Fin 0) → Fin (n s) → R) :
    iteratedSemiTensorColVec 0 x = (1 : Matrix (Fin 1) (Fin 1) R) := by rfl

@[simp, grind =] theorem iteratedSemiTensorColVec_succ {d : ℕ} {n : Fin (d + 1) → ℕ}
    (x : (s : Fin (d + 1)) → Fin (n s) → R) :
    iteratedSemiTensorColVec (d + 1) x =
      semiTensor (stpColMat (x 0)) (iteratedSemiTensorColVec d (fun s : Fin d ↦ x s.succ)) := by rfl

/-- Exact row dimension of `Matrix.iteratedSemiTensorColVec` when `∀ s, n s ≠ 0`. -/
theorem stpColVecDim_eq_prod {d : ℕ} {n : Fin d → ℕ} (hn : ∀ s, n s ≠ 0) :
    stpColVecDim n = ∏ s : Fin d, n s := by
  induction d with
  | zero => simp [stpColVecDim]
  | succ d ih =>
    rw [stpColVecDim, ih (fun s ↦ hn s.succ), Fin.prod_univ_succ, Nat.lcm_one_left, Nat.div_one]

/-- Exact column dimension (`1`) of `Matrix.iteratedSemiTensorColVec` when `∀ s, n s ≠ 0`. -/
theorem stpColVecColDim_eq_one {d : ℕ} {n : Fin d → ℕ} (hn : ∀ s, n s ≠ 0) :
    stpColVecColDim n = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp only [stpColVecColDim]
    have hR : stpColVecDim (fun s : Fin d ↦ n s.succ) ≠ 0 := by
      rw [stpColVecDim_eq_prod (fun s ↦ hn s.succ)]
      exact Finset.prod_ne_zero_iff.mpr fun s _ ↦ hn s.succ
    rw [ih (fun s ↦ hn s.succ), Nat.lcm_one_left, Nat.div_self (Nat.pos_of_ne_zero hR), one_mul]

/-- When `∀ s, n s ≠ 0`, `Matrix.iteratedSemiTensorColVec d x` coincides with
`stpColMat (iteratedSemiTensorVec x)` up to canonical `finCongr` casts. -/
theorem iteratedSemiTensorColVec_eq_stpColMat_iteratedSemiTensorVec {d : ℕ} {n : Fin d → ℕ}
    (hn : ∀ s, n s ≠ 0) (x : (s : Fin d) → Fin (n s) → R) :
    reindex (finCongr (stpColVecDim_eq_prod hn)) (finCongr (stpColVecColDim_eq_one hn))
      (iteratedSemiTensorColVec d x) = stpColMat (iteratedSemiTensorVec x) := by
  induction d with
  | zero =>
    ext i j
    have hi : i.val = 0 := by
      have hlt := i.isLt
      have hprod : (∏ s : Fin 0, n s) = 1 := Fin.prod_univ_zero n
      omega
    have hj : j.val = 0 := by have := j.isLt; omega
    have hi' : (finCongr (stpColVecDim_eq_prod hn)).symm i = (0 : Fin 1) := by ext; simp [hi]
    have hj' : (finCongr (stpColVecColDim_eq_one hn)).symm j = (0 : Fin 1) := by ext; simp
    have hrhs : stpColMat (iteratedSemiTensorVec x) i j = 1 := by
      have hi0 : i = finCongr (Fin.prod_univ_zero n).symm 0 := by ext; simp [hi]
      rw [stpColMat_apply, hi0, iteratedSemiTensorVec_zero_dim (R := R)]
    rw [reindex_apply, submatrix_apply, iteratedSemiTensorColVec_zero, hi', hj', hrhs]
    exact Matrix.one_apply_eq 0
  | succ d ih =>
    have hn' : ∀ s : Fin d, n s.succ ≠ 0 := fun s ↦ hn s.succ
    have hprod_ne : (∏ s : Fin d, n s.succ) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ hn s.succ
    have hcol1 : stpColVecColDim (fun s : Fin d ↦ n s.succ) = 1 := stpColVecColDim_eq_one hn'
    have hrow_eq : stpColVecDim (fun s : Fin d ↦ n s.succ) = ∏ s : Fin d, n s.succ :=
      stpColVecDim_eq_prod hn'
    have hstep := semiTensor_reindex_right_aux hrow_eq hcol1 (stpColMat (x 0))
      (iteratedSemiTensorColVec d (fun s : Fin d ↦ x s.succ))
    rw [ih hn'] at hstep
    have h2 := semiTensor_colVec_colVec hprod_ne (x 0)
      (iteratedSemiTensorVec (fun s : Fin d ↦ x s.succ))
    have hh1 : stpColVecDim n = ∏ s : Fin (d + 1), n s := stpColVecDim_eq_prod hn
    have hh2 : stpColVecColDim n = 1 := stpColVecColDim_eq_one hn
    have hh1a : n 0 * (Nat.lcm 1 (stpColVecDim fun s : Fin d ↦ n s.succ) / 1) =
        n 0 * (Nat.lcm 1 (∏ s : Fin d, n s.succ) / 1) := by rw [hrow_eq]
    have hh2a : stpColVecColDim (fun s : Fin d ↦ n s.succ) *
        (Nat.lcm 1 (stpColVecDim fun s : Fin d ↦ n s.succ) /
          stpColVecDim (fun s : Fin d ↦ n s.succ)) =
        1 * (Nat.lcm 1 (∏ s : Fin d, n s.succ) / (∏ s : Fin d, n s.succ)) := by rw [hcol1, hrow_eq]
    have hh1b : n 0 * (Nat.lcm 1 (∏ s : Fin d, n s.succ) / 1) = n 0 * ∏ s : Fin d, n s.succ := by
      simp
    have hh2b : 1 * (Nat.lcm 1 (∏ s : Fin d, n s.succ) / (∏ s : Fin d, n s.succ)) = 1 := by
      rw [Nat.lcm_one_left, Nat.div_self (Nat.pos_of_ne_zero hprod_ne), mul_one]
    ext k j; rw [Subsingleton.elim j 0]
    obtain ⟨idx, rfl⟩ := (lexMultiIndexEquiv n).surjective k
    let r₀ : Fin (n 0 * (Nat.lcm 1 (stpColVecDim fun s : Fin d ↦ n s.succ) / 1)) :=
      (finCongr hh1).symm (lexMultiIndexEquiv n idx)
    let c₀ : Fin (stpColVecColDim (fun s : Fin d ↦ n s.succ) *
        (Nat.lcm 1 (stpColVecDim fun s : Fin d ↦ n s.succ) /
          stpColVecDim (fun s : Fin d ↦ n s.succ))) := (finCongr hh2).symm 0
    have h01 := congrFun (congrFun hstep (finCongr hh1a r₀)) (finCongr hh2a c₀)
    rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h01
    have h02 := congrFun (congrFun h2 (finCongr hh1b (finCongr hh1a r₀)))
      (finCongr hh2b (finCongr hh2a c₀))
    rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h02
    have hcast_row : finCongr hh1b (finCongr hh1a r₀) =
        finProdFinEquiv (idx 0, lexMultiIndexEquiv (fun s ↦ n s.succ) (fun s ↦ idx s.succ)) := by
      ext
      change ((finCongr hh1a) r₀).val =
        (finProdFinEquiv (idx 0, lexMultiIndexEquiv (fun s ↦ n s.succ) (fun s ↦ idx s.succ))).val
      rw [finCongr_apply, Fin.val_cast]
      simp only [r₀, finCongr_symm, finCongr_apply, Fin.val_cast, lexMultiIndexEquiv_succ,
        finProdFinEquiv_apply_val]
    have hcast_col : finCongr hh2b (finCongr hh2a c₀) = 0 := Subsingleton.elim _ _
    change (iteratedSemiTensorColVec (d + 1) x) r₀ c₀ =
      stpColMat (iteratedSemiTensorVec x) (lexMultiIndexEquiv n idx) 0
    rw [iteratedSemiTensorColVec_succ, ← h01, h02, hcast_row, hcast_col, stpColMat_apply,
      stpColMat_apply, vecKronecker_finProdFinEquiv, iteratedSemiTensorVec_lexMultiIndexEquiv,
      iteratedSemiTensorVec_lexMultiIndexEquiv, Fin.prod_univ_succ]

/-- Row-dimension recursion for `Matrix.iteratedSemiTensorRowVec`. -/
def stpRowVecRowDim : {d : ℕ} → (Fin d → ℕ) → ℕ
  | 0, _ => 1
  | d + 1, n =>
      1 * (Nat.lcm (n (Fin.last d)) (stpRowVecRowDim (fun s : Fin d ↦ n s.castSucc)) /
        n (Fin.last d))

/-- Definitional expansion of `Matrix.stpRowVecRowDim` at `0`. -/
theorem stpRowVecRowDim_zero (n : Fin 0 → ℕ) : stpRowVecRowDim n = 1 := by rfl

/-- Definitional expansion of `Matrix.stpRowVecRowDim` at `d + 1`. -/
theorem stpRowVecRowDim_succ {d : ℕ} (n : Fin (d + 1) → ℕ) :
    stpRowVecRowDim n =
      1 * (Nat.lcm (n (Fin.last d)) (stpRowVecRowDim (fun s : Fin d ↦ n s.castSucc)) /
        n (Fin.last d)) := by rfl

/-- Column-dimension recursion for `Matrix.iteratedSemiTensorRowVec`. -/
def stpRowVecColDim : {d : ℕ} → (Fin d → ℕ) → ℕ
  | 0, _ => 1
  | d + 1, n =>
      let R' := stpRowVecRowDim (fun s : Fin d ↦ n s.castSucc)
      let C := stpRowVecColDim (fun s : Fin d ↦ n s.castSucc)
      C * (Nat.lcm (n (Fin.last d)) R' / R')

/-- Definitional expansion of `Matrix.stpRowVecColDim` at `0`. -/
theorem stpRowVecColDim_zero (n : Fin 0 → ℕ) : stpRowVecColDim n = 1 := by rfl

/-- Definitional expansion of `Matrix.stpRowVecColDim` at `d + 1`. -/
theorem stpRowVecColDim_succ {d : ℕ} (n : Fin (d + 1) → ℕ) :
    stpRowVecColDim n =
      stpRowVecColDim (fun s : Fin d ↦ n s.castSucc) *
        (Nat.lcm (n (Fin.last d)) (stpRowVecRowDim (fun s : Fin d ↦ n s.castSucc)) /
          stpRowVecRowDim (fun s : Fin d ↦ n s.castSucc)) := by rfl

/-- Iterated left semi-tensor product `ω_{d-1} ⋉ ⋯ ⋉ ω_0` of `stpRowMat (ω (Fin.rev s))`. -/
def iteratedSemiTensorRowVec : (d : ℕ) → {n : Fin d → ℕ} → ((s : Fin d) → Fin (n s) → R) →
    Matrix (Fin (stpRowVecRowDim n)) (Fin (stpRowVecColDim n)) R
  | 0, _, _ => (1 : Matrix (Fin 1) (Fin 1) R)
  | d + 1, _, ω =>
      semiTensor (stpRowMat (ω (Fin.last d)))
        (iteratedSemiTensorRowVec d (fun s : Fin d ↦ ω s.castSucc))

@[simp, grind =] theorem iteratedSemiTensorRowVec_zero {n : Fin 0 → ℕ}
    (ω : (s : Fin 0) → Fin (n s) → R) :
    iteratedSemiTensorRowVec 0 ω = (1 : Matrix (Fin 1) (Fin 1) R) := by rfl

@[simp, grind =] theorem iteratedSemiTensorRowVec_succ {d : ℕ} {n : Fin (d + 1) → ℕ}
    (ω : (s : Fin (d + 1)) → Fin (n s) → R) :
    iteratedSemiTensorRowVec (d + 1) ω =
      semiTensor (stpRowMat (ω (Fin.last d)))
        (iteratedSemiTensorRowVec d (fun s : Fin d ↦ ω s.castSucc)) := by rfl

/-- Exact row dimension (`1`) of `Matrix.iteratedSemiTensorRowVec` when `∀ s, n s ≠ 0`. -/
theorem stpRowVecRowDim_eq_one {d : ℕ} {n : Fin d → ℕ} (hn : ∀ s, n s ≠ 0) :
    stpRowVecRowDim n = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [stpRowVecRowDim, ih (fun s ↦ hn s.castSucc), Nat.lcm_one_right,
      Nat.div_self (Nat.pos_of_ne_zero (hn (Fin.last d))), mul_one]

/-- Exact column dimension (`∏ s, n s`) of `Matrix.iteratedSemiTensorRowVec` when `∀ s, n s ≠ 0`. -/
theorem stpRowVecColDim_eq_prod {d : ℕ} {n : Fin d → ℕ} (hn : ∀ s, n s ≠ 0) :
    stpRowVecColDim n = ∏ s : Fin d, n s := by
  induction d with
  | zero => simp [stpRowVecColDim]
  | succ d ih =>
    rw [stpRowVecColDim, stpRowVecRowDim_eq_one (fun s ↦ hn s.castSucc),
      ih (fun s ↦ hn s.castSucc), Fin.prod_univ_castSucc, Nat.lcm_one_right, Nat.div_one]

/-- When `∀ s, n s ≠ 0`, `Matrix.iteratedSemiTensorRowVec d ω` coincides with
`stpRowMat (iteratedSemiTensorVec ω)` up to canonical `finCongr` casts. -/
theorem iteratedSemiTensorRowVec_eq_stpRowMat_iteratedSemiTensorVec {d : ℕ} {n : Fin d → ℕ}
    (hn : ∀ s, n s ≠ 0) (ω : (s : Fin d) → Fin (n s) → R) :
    reindex (finCongr (stpRowVecRowDim_eq_one hn)) (finCongr (stpRowVecColDim_eq_prod hn))
      (iteratedSemiTensorRowVec d ω) = stpRowMat (iteratedSemiTensorVec ω) := by
  induction d with
  | zero =>
    ext i j
    have hj : j.val = 0 := by
      have hlt := j.isLt
      have hprod : (∏ s : Fin 0, n s) = 1 := Fin.prod_univ_zero n
      omega
    have hi' : (finCongr (stpRowVecRowDim_eq_one hn)).symm i = (0 : Fin 1) := by ext; simp
    have hj' : (finCongr (stpRowVecColDim_eq_prod hn)).symm j = (0 : Fin 1) := by ext; simp [hj]
    have hrhs : stpRowMat (iteratedSemiTensorVec ω) i j = 1 := by
      have hj0 : j = finCongr (Fin.prod_univ_zero n).symm 0 := by ext; simp [hj]
      rw [stpRowMat_apply, hj0, iteratedSemiTensorVec_zero_dim (R := R)]
    rw [reindex_apply, submatrix_apply, iteratedSemiTensorRowVec_zero, hi', hj', hrhs]
    exact Matrix.one_apply_eq 0
  | succ d ih =>
    have hn' : ∀ s : Fin d, n s.castSucc ≠ 0 := fun s ↦ hn s.castSucc
    have hrow1 : stpRowVecRowDim (fun s : Fin d ↦ n s.castSucc) = 1 := stpRowVecRowDim_eq_one hn'
    have hcol_eq : stpRowVecColDim (fun s : Fin d ↦ n s.castSucc) = ∏ s : Fin d, n s.castSucc :=
      stpRowVecColDim_eq_prod hn'
    have hstep := semiTensor_reindex_right_aux hrow1 hcol_eq (stpRowMat (ω (Fin.last d)))
      (iteratedSemiTensorRowVec d (fun s : Fin d ↦ ω s.castSucc))
    rw [ih hn'] at hstep
    have h2 := semiTensor_rowVec_rowVec (hn (Fin.last d)) (ω (Fin.last d))
      (iteratedSemiTensorVec (fun s : Fin d ↦ ω s.castSucc))
    have hh1 : stpRowVecRowDim n = 1 := stpRowVecRowDim_eq_one hn
    have hh2 : stpRowVecColDim n = ∏ s : Fin (d + 1), n s := stpRowVecColDim_eq_prod hn
    have hh1a : 1 * (Nat.lcm (n (Fin.last d)) (stpRowVecRowDim fun s : Fin d ↦ n s.castSucc) /
        n (Fin.last d)) = 1 * (Nat.lcm (n (Fin.last d)) 1 / n (Fin.last d)) := by rw [hrow1]
    have hh2a : (stpRowVecColDim fun s : Fin d ↦ n s.castSucc) *
        (Nat.lcm (n (Fin.last d)) (stpRowVecRowDim fun s : Fin d ↦ n s.castSucc) /
          stpRowVecRowDim fun s : Fin d ↦ n s.castSucc) =
        (∏ s : Fin d, n s.castSucc) * (Nat.lcm (n (Fin.last d)) 1 / 1) := by rw [hrow1, hcol_eq]
    have hh1b : 1 * (Nat.lcm (n (Fin.last d)) 1 / n (Fin.last d)) = 1 := by
      rw [Nat.lcm_one_right, Nat.div_self (Nat.pos_of_ne_zero (hn (Fin.last d))), mul_one]
    have hh2b : (∏ s : Fin d, n s.castSucc) * (Nat.lcm (n (Fin.last d)) 1 / 1) =
        (∏ s : Fin d, n s.castSucc) * n (Fin.last d) := by simp
    ext i k; rw [Subsingleton.elim i 0]
    obtain ⟨idx, rfl⟩ := (lexMultiIndexEquiv n).surjective k
    let r₀ : Fin (1 * (Nat.lcm (n (Fin.last d))
        (stpRowVecRowDim fun s : Fin d ↦ n s.castSucc) / n (Fin.last d))) := (finCongr hh1).symm 0
    let c₀ : Fin ((stpRowVecColDim fun s : Fin d ↦ n s.castSucc) *
        (Nat.lcm (n (Fin.last d)) (stpRowVecRowDim fun s : Fin d ↦ n s.castSucc) /
          stpRowVecRowDim fun s : Fin d ↦ n s.castSucc)) :=
      (finCongr hh2).symm (lexMultiIndexEquiv n idx)
    have h01 := congrFun (congrFun hstep (finCongr hh1a r₀)) (finCongr hh2a c₀)
    rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h01
    have h02 := congrFun (congrFun h2 (finCongr hh1b (finCongr hh1a r₀)))
      (finCongr hh2b (finCongr hh2a c₀))
    rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h02
    have hcast_row : finCongr hh1b (finCongr hh1a r₀) = 0 := Subsingleton.elim _ _
    have hcast_col : finCongr hh2b (finCongr hh2a c₀) =
        finProdFinEquiv
          (lexMultiIndexEquiv (fun s ↦ n s.castSucc) (fun s ↦ idx s.castSucc),
           idx (Fin.last d)) := by
      ext
      change ((finCongr hh2a) c₀).val =
        (finProdFinEquiv
          (lexMultiIndexEquiv (fun s ↦ n s.castSucc) (fun s ↦ idx s.castSucc),
           idx (Fin.last d))).val
      rw [finCongr_apply, Fin.val_cast]
      simp only [c₀, finCongr_symm, finCongr_apply, Fin.val_cast, lexMultiIndexEquiv_castSucc,
        finProdFinEquiv_apply_val]
    change (iteratedSemiTensorRowVec (d + 1) ω) r₀ c₀ =
      stpRowMat (iteratedSemiTensorVec ω) 0 (lexMultiIndexEquiv n idx)
    rw [iteratedSemiTensorRowVec_succ, ← h01, h02, hcast_row, hcast_col, stpRowMat_apply,
      stpRowMat_apply, vecKronecker_finProdFinEquiv, iteratedSemiTensorVec_lexMultiIndexEquiv,
      iteratedSemiTensorVec_lexMultiIndexEquiv, Fin.prod_univ_castSucc]

/-! ### 2. Scalar-valued, vector-valued, and mixed `(r, s)` multilinear STP realizations -/

private lemma pi_eq_sum_single {m : ℕ} (v : Fin m → R) :
    v = ∑ j : Fin m, v j • Pi.single j (1 : R) := by ext j; simp [Pi.single_apply]

/-- Structure hypermatrix `Π_f i = f (fun s ↦ Pi.single (i s) 1)` of a scalar-valued multilinear
map `f : MultilinearMap R (fun s : Fin d ↦ Fin (n s) → R) R`. -/
def multilinearTensor {d : ℕ} {n : Fin d → ℕ}
    (f : MultilinearMap (RingHom.id R) (fun s : Fin d ↦ Fin (n s) → R) R) :
    ((s : Fin d) → Fin (n s)) → R :=
  fun i ↦ f (fun s ↦ Pi.single (i s) 1)

/-- Definitional expansion of `Matrix.multilinearTensor`. -/
theorem multilinearTensor_def {d : ℕ} {n : Fin d → ℕ}
    (f : MultilinearMap (RingHom.id R) (fun s : Fin d ↦ Fin (n s) → R) R) :
    multilinearTensor f = fun i ↦ f (fun s ↦ Pi.single (i s) 1) := by rfl

@[simp, grind =] theorem multilinearTensor_apply {d : ℕ} {n : Fin d → ℕ}
    (f : MultilinearMap (RingHom.id R) (fun s : Fin d ↦ Fin (n s) → R) R)
    (i : (s : Fin d) → Fin (n s)) :
    multilinearTensor f i = f (fun s ↦ Pi.single (i s) 1) := by rfl

/-- Coordinate expansion of `f x` via `lexVecEquiv n R (multilinearTensor f)`. -/
theorem multilinear_eq_dotProduct_iteratedSemiTensorVec {d : ℕ} {n : Fin d → ℕ}
    (f : MultilinearMap (RingHom.id R) (fun s : Fin d ↦ Fin (n s) → R) R)
    (x : (s : Fin d) → Fin (n s) → R) :
    f x = lexVecEquiv n R (multilinearTensor f) ⬝ᵥ iteratedSemiTensorVec x := by
  have hx : x = fun s ↦ ∑ j : Fin (n s), x s j • Pi.single j (1 : R) :=
    funext fun s ↦ pi_eq_sum_single (x s)
  conv_lhs => rw [hx]
  rw [MultilinearMap.map_sum, dotProduct, ← (lexMultiIndexEquiv n).sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul, mul_comm, lexVecEquiv_lexMultiIndexEquiv,
    multilinearTensor_apply, iteratedSemiTensorVec_lexMultiIndexEquiv]
  simp only [RingHom.id_apply]

/-- Dimension equality `1 * (lcm (∏ n) (∏ n) / ∏ n) = 1` when `∀ s, n s ≠ 0`. -/
theorem scalar_stp_row_eq {d : ℕ} {n : Fin d → ℕ} (hn : ∀ s, n s ≠ 0) :
    1 * (Nat.lcm (∏ s : Fin d, n s) (∏ s : Fin d, n s) / (∏ s : Fin d, n s)) = 1 := by
  rw [Nat.lcm_self,
    Nat.div_self (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun s _ ↦ hn s)), mul_one]

/-- Row-dimension equality for scalar multilinear `iteratedSemiTensorColVec` contraction. -/
theorem scalar_stp_colVec_row_eq {d : ℕ} {n : Fin d → ℕ} (hn : ∀ s, n s ≠ 0) :
    1 * (Nat.lcm (∏ s : Fin d, n s) (stpColVecDim n) / (∏ s : Fin d, n s)) = 1 := by
  rw [stpColVecDim_eq_prod hn]; exact scalar_stp_row_eq hn

/-- Column-dimension equality for scalar multilinear `iteratedSemiTensorColVec` contraction. -/
theorem scalar_stp_colVec_col_eq {d : ℕ} {n : Fin d → ℕ} (hn : ∀ s, n s ≠ 0) :
    stpColVecColDim n * (Nat.lcm (∏ s : Fin d, n s) (stpColVecDim n) / stpColVecDim n) = 1 := by
  rw [stpColVecColDim_eq_one hn, stpColVecDim_eq_prod hn]; exact scalar_stp_row_eq hn

/-- **Scalar Multilinear STP Representation**: when `∀ s, n s ≠ 0`, `f x` equals the `(0, 0)`
entry of
`semiTensor (lexRowStackEquiv n R (multilinearTensor f)) (stpColMat (iteratedSemiTensorVec x))`. -/
theorem multilinear_eq_lexRowStackEquiv_semiTensor {d : ℕ} {n : Fin d → ℕ}
    (hn : ∀ s, n s ≠ 0) (f : MultilinearMap (RingHom.id R) (fun s : Fin d ↦ Fin (n s) → R) R)
    (x : (s : Fin d) → Fin (n s) → R) :
    f x = (semiTensor (lexRowStackEquiv n R (multilinearTensor f))
      (stpColMat (iteratedSemiTensorVec x)))
      (finCongr (scalar_stp_row_eq hn).symm 0) (finCongr (scalar_stp_row_eq hn).symm 0) := by
  have hprod : (∏ s : Fin d, n s) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ hn s
  have hmul := congrFun (congrFun (semiTensor_eq_mul hprod
    (lexRowStackEquiv n R (multilinearTensor f)) (stpColMat (iteratedSemiTensorVec x))) 0) 0
  rw [reindex_apply, submatrix_apply, Matrix.mul_apply] at hmul
  refine (multilinear_eq_dotProduct_iteratedSemiTensorVec f x).trans ?_
  refine Eq.trans ?_ hmul.symm
  simp only [dotProduct, lexRowStackEquiv_apply, stpColMat_apply]

/-- Variant of `multilinear_eq_lexRowStackEquiv_semiTensor` directly in terms of
`iteratedSemiTensorColVec d x`. -/
theorem multilinear_eq_lexRowStackEquiv_semiTensor_colVec {d : ℕ} {n : Fin d → ℕ}
    (hn : ∀ s, n s ≠ 0) (f : MultilinearMap (RingHom.id R) (fun s : Fin d ↦ Fin (n s) → R) R)
    (x : (s : Fin d) → Fin (n s) → R) :
    f x = (semiTensor (lexRowStackEquiv n R (multilinearTensor f)) (iteratedSemiTensorColVec d x))
      (finCongr (scalar_stp_colVec_row_eq hn).symm 0)
      (finCongr (scalar_stp_colVec_col_eq hn).symm 0) := by
  have hstep := semiTensor_reindex_right_aux (stpColVecDim_eq_prod hn)
    (stpColVecColDim_eq_one hn) (lexRowStackEquiv n R (multilinearTensor f))
    (iteratedSemiTensorColVec d x)
  rw [iteratedSemiTensorColVec_eq_stpColMat_iteratedSemiTensorVec hn x] at hstep
  have h00 := congrFun (congrFun hstep (finCongr (scalar_stp_row_eq hn).symm 0))
    (finCongr (scalar_stp_row_eq hn).symm 0)
  rw [reindex_apply, submatrix_apply] at h00
  exact (multilinear_eq_lexRowStackEquiv_semiTensor hn f x).trans
    (h00.trans (congrArg₂ _ (Fin.ext (by simp)) (Fin.ext (by simp))))

/-- Order-`(d + 1)` structure hypermatrix of a vector-valued multilinear map
`f : MultilinearMap R (fun s : Fin d ↦ Fin (n s) → R) (Fin n₀ → R)`. -/
def multilinearVecTensor {d n₀ : ℕ} {n : Fin d → ℕ}
    (f : MultilinearMap (RingHom.id R) (fun s : Fin d ↦ Fin (n s) → R) (Fin n₀ → R)) :
    ((u : Fin (d + 1)) → Fin ((Fin.cons n₀ n : Fin (d + 1) → ℕ) u)) → R :=
  fun idx ↦ f (fun s ↦ Pi.single (idx s.succ) 1) (idx 0)

/-- Definitional expansion of `Matrix.multilinearVecTensor`. -/
theorem multilinearVecTensor_def {d n₀ : ℕ} {n : Fin d → ℕ}
    (f : MultilinearMap (RingHom.id R) (fun s : Fin d ↦ Fin (n s) → R) (Fin n₀ → R)) :
    multilinearVecTensor f = fun idx ↦ f (fun s ↦ Pi.single (idx s.succ) 1) (idx 0) := by rfl

@[simp, grind =] theorem multilinearVecTensor_apply {d n₀ : ℕ} {n : Fin d → ℕ}
    (f : MultilinearMap (RingHom.id R) (fun s : Fin d ↦ Fin (n s) → R) (Fin n₀ → R))
    (idx : (u : Fin (d + 1)) → Fin ((Fin.cons n₀ n : Fin (d + 1) → ℕ) u)) :
    multilinearVecTensor f idx = f (fun s ↦ Pi.single (idx s.succ) 1) (idx 0) := by rfl

/-- Unconditional matrix-vector realization `M_Π *ᵥ iteratedSemiTensorVec x = f x`. -/
theorem lexRowSingleEquiv_multilinearVecTensor_mulVec {d n₀ : ℕ} {n : Fin d → ℕ}
    (f : MultilinearMap (RingHom.id R) (fun s : Fin d ↦ Fin (n s) → R) (Fin n₀ → R))
    (x : (s : Fin d) → Fin (n s) → R) :
    (lexRowSingleEquiv (Fin.cons n₀ n : Fin (d + 1) → ℕ) R (multilinearVecTensor f) :
        Matrix (Fin n₀) (Fin (∏ s : Fin d, n s)) R) *ᵥ iteratedSemiTensorVec x = f x := by
  ext r
  let fr : MultilinearMap (RingHom.id R) (fun s : Fin d ↦ Fin (n s) → R) R :=
    (LinearMap.proj r).compMultilinearMap f
  have hfr := multilinear_eq_dotProduct_iteratedSemiTensorVec fr x
  change _ = fr x
  rw [hfr, mulVec, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun c _ ↦ congrArg (· * _) ?_
  obtain ⟨i, rfl⟩ := (lexMultiIndexEquiv n).surjective c
  change lexRowSingleEquiv (Fin.cons n₀ n : Fin (d + 1) → ℕ) R (multilinearVecTensor f) r
      (lexMultiIndexEquiv (fun s : Fin d ↦ (Fin.cons n₀ n : Fin (d + 1) → ℕ) s.succ) i) =
    lexVecEquiv n R (multilinearTensor fr) (lexMultiIndexEquiv n i)
  rw [lexRowSingleEquiv_apply, Equiv.symm_apply_apply
      (lexMultiIndexEquiv (fun s : Fin d ↦ (Fin.cons n₀ n : Fin (d + 1) → ℕ) s.succ)) i,
    multilinearVecTensor_apply, lexVecEquiv_lexMultiIndexEquiv, multilinearTensor_apply]
  rfl

/-- Row-dimension equality for vector-valued multilinear `semiTensor` realization. -/
theorem vec_stp_row_eq {d n₀ : ℕ} {n : Fin d → ℕ} (hn : ∀ s, n s ≠ 0) :
    ((Fin.cons n₀ n : Fin (d + 1) → ℕ) 0) *
      (Nat.lcm (∏ s : Fin d, (Fin.cons n₀ n : Fin (d + 1) → ℕ) s.succ) (∏ s : Fin d, n s) /
        (∏ s : Fin d, (Fin.cons n₀ n : Fin (d + 1) → ℕ) s.succ)) = n₀ := by
  have hp : (∏ s : Fin d, n s) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ hn s
  change n₀ * (Nat.lcm (∏ s : Fin d, n s) (∏ s : Fin d, n s) / (∏ s : Fin d, n s)) = n₀
  rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hp), mul_one]

/-- Column-dimension equality for vector-valued multilinear `semiTensor` realization. -/
theorem vec_stp_col_eq {d n₀ : ℕ} {n : Fin d → ℕ} (hn : ∀ s, n s ≠ 0) :
    1 * (Nat.lcm (∏ s : Fin d, (Fin.cons n₀ n : Fin (d + 1) → ℕ) s.succ) (∏ s : Fin d, n s) /
      (∏ s : Fin d, n s)) = 1 := by
  have hp : (∏ s : Fin d, n s) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ hn s
  change 1 * (Nat.lcm (∏ s : Fin d, n s) (∏ s : Fin d, n s) / (∏ s : Fin d, n s)) = 1
  rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hp), mul_one]

/-- **Vector-Valued Multilinear STP Representation**: when `∀ s, n s ≠ 0`,
`semiTensor (lexRowSingleEquiv (Fin.cons n₀ n) R (multilinearVecTensor f))` applied to
`stpColMat (iteratedSemiTensorVec x)` equals `stpColMat (f x)` up to canonical `finCongr` casts. -/
theorem multilinearVec_eq_lexRowSingleEquiv_semiTensor {d n₀ : ℕ} {n : Fin d → ℕ}
    (hn : ∀ s, n s ≠ 0)
    (f : MultilinearMap (RingHom.id R) (fun s : Fin d ↦ Fin (n s) → R) (Fin n₀ → R))
    (x : (s : Fin d) → Fin (n s) → R) :
    reindex (finCongr (vec_stp_row_eq (n₀ := n₀) hn)) (finCongr (vec_stp_col_eq (n₀ := n₀) hn))
      (semiTensor (lexRowSingleEquiv (Fin.cons n₀ n : Fin (d + 1) → ℕ) R (multilinearVecTensor f))
        (stpColMat (iteratedSemiTensorVec x))) = stpColMat (f x) := by
  have hp : (∏ s : Fin d, n s) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ hn s
  let M : Matrix (Fin n₀) (Fin (∏ s : Fin d, n s)) R :=
    lexRowSingleEquiv (Fin.cons n₀ n : Fin (d + 1) → ℕ) R (multilinearVecTensor f)
  have hm := semiTensor_eq_mul hp M (stpColMat (iteratedSemiTensorVec x))
  ext r j; rw [Subsingleton.elim j 0]
  have hr := congrFun (congrFun hm r) 0
  rw [reindex_apply, submatrix_apply] at hr ⊢
  refine hr.trans ?_
  rw [Matrix.mul_apply, stpColMat_apply]
  have hmul : M r ⬝ᵥ iteratedSemiTensorVec x = f x r :=
    congrFun (lexRowSingleEquiv_multilinearVecTensor_mulVec f x) r
  exact (Finset.sum_congr rfl fun k _ ↦ by rw [stpColMat_apply]).trans hmul

/-- Structure matrix `M_Ω ∈ Matrix (Fin (∏ _ : Fin s, n)) (Fin (∏ _ : Fin r, n)) R` of a
type-`(r, s)` mixed tensor `T : MultilinearMap R (fun _ : Fin (r + s) ↦ Fin n → R) R`. -/
def mixedTensorStruct {r s n : ℕ}
    (T : MultilinearMap (RingHom.id R) (fun _ : Fin (r + s) ↦ Fin n → R) R) :
    Matrix (Fin (∏ _ : Fin s, n)) (Fin (∏ _ : Fin r, n)) R :=
  lexMatricizeEquiv (fun _ : Fin (s + r) ↦ n) finSumFinEquiv R fun idx ↦
    T (Fin.append (fun u : Fin r ↦ Pi.single (idx (Fin.natAdd s u)) 1)
      (fun v : Fin s ↦ Pi.single (idx (Fin.castAdd r v)) 1))

/-- Definitional expansion of `Matrix.mixedTensorStruct`. -/
theorem mixedTensorStruct_def {r s n : ℕ}
    (T : MultilinearMap (RingHom.id R) (fun _ : Fin (r + s) ↦ Fin n → R) R) :
    mixedTensorStruct T =
      lexMatricizeEquiv (fun _ : Fin (s + r) ↦ n) finSumFinEquiv R fun idx ↦
        T (Fin.append (fun u : Fin r ↦ Pi.single (idx (Fin.natAdd s u)) 1)
          (fun v : Fin s ↦ Pi.single (idx (Fin.castAdd r v)) 1)) := by rfl

/-- Bilinear-form identity for a mixed `(r, s)`-tensor `T`. -/
theorem mixedTensor_eq_dotProduct_mulVec {r s n : ℕ}
    (T : MultilinearMap (RingHom.id R) (fun _ : Fin (r + s) ↦ Fin n → R) R)
    (x : Fin r → Fin n → R) (ω : Fin s → Fin n → R) :
    T (Fin.append x ω) =
      iteratedSemiTensorVec ω ⬝ᵥ (mixedTensorStruct T *ᵥ iteratedSemiTensorVec x) := by
  have happ : Fin.append x ω = fun u ↦ ∑ j : Fin n,
      (Fin.append x ω u j) • Pi.single j (1 : R) :=
    funext fun u ↦ pi_eq_sum_single (Fin.append x ω u)
  conv_lhs => rw [happ]
  rw [MultilinearMap.map_sum]
  let eSplit : ((Fin s → Fin n) × (Fin r → Fin n)) ≃ (Fin (r + s) → Fin n) :=
    ((Equiv.prodComm _ _).trans (Equiv.sumPiEquivProdPi fun _ ↦ Fin n).symm).trans
      (Equiv.piCongrLeft (fun _ ↦ Fin n) finSumFinEquiv)
  have heSplit_inl : ∀ (jω : Fin s → Fin n) (ix : Fin r → Fin n) (u : Fin r),
      eSplit (jω, ix) (finSumFinEquiv (.inl u)) = ix u := fun jω ix u ↦
    Equiv.piCongrLeft_sumInl (fun _ ↦ Fin n) finSumFinEquiv ix jω u
  have heSplit_inr : ∀ (jω : Fin s → Fin n) (ix : Fin r → Fin n) (v : Fin s),
      eSplit (jω, ix) (finSumFinEquiv (.inr v)) = jω v := fun jω ix v ↦
    Equiv.piCongrLeft_sumInr (fun _ ↦ Fin n) finSumFinEquiv ix jω v
  rw [← eSplit.sum_comp, Fintype.sum_prod_type]
  simp only [dotProduct, mulVec]
  rw [← (lexMultiIndexEquiv (fun _ : Fin s ↦ n)).sum_comp]
  refine Finset.sum_congr rfl fun jω _ ↦ ?_
  rw [Finset.mul_sum, ← (lexMultiIndexEquiv (fun _ : Fin r ↦ n)).sum_comp]
  refine Finset.sum_congr rfl fun ix _ ↦ ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul, iteratedSemiTensorVec_lexMultiIndexEquiv,
    iteratedSemiTensorVec_lexMultiIndexEquiv]
  simp only [RingHom.id_apply]
  have hprod_c : (∏ u : Fin (r + s), Fin.append x ω u (eSplit (jω, ix) u)) =
      (∏ v : Fin s, ω v (jω v)) * (∏ u : Fin r, x u (ix u)) := by
    rw [← finSumFinEquiv.prod_comp, Fintype.prod_sum_type, mul_comm]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun v _ ↦ ?_)
      (Finset.prod_congr rfl fun u _ ↦ ?_)
    · rw [heSplit_inr]; exact congrFun (Fin.append_right x ω v) (jω v)
    · rw [heSplit_inl]; exact congrFun (Fin.append_left x ω u) (ix u)
  let idxSR : Fin (s + r) → Fin n :=
    Equiv.piCongrLeft (fun _ ↦ Fin n) finSumFinEquiv
      ((Equiv.sumPiEquivProdPi fun _ ↦ Fin n).symm (jω, ix))
  have hSR_inl : ∀ v : Fin s, idxSR (finSumFinEquiv (.inl v)) = jω v := fun v ↦
    Equiv.piCongrLeft_sumInl (fun _ ↦ Fin n) finSumFinEquiv jω ix v
  have hSR_inr : ∀ u : Fin r, idxSR (finSumFinEquiv (.inr u)) = ix u := fun u ↦
    Equiv.piCongrLeft_sumInr (fun _ ↦ Fin n) finSumFinEquiv jω ix u
  have hM := lexMatricizeEquiv_apply_split (fun _ : Fin (s + r) ↦ n) finSumFinEquiv
    (fun idx ↦ T (Fin.append (fun u : Fin r ↦ Pi.single (idx (Fin.natAdd s u)) 1)
      (fun v : Fin s ↦ Pi.single (idx (Fin.castAdd r v)) 1))) idxSR
  rw [funext hSR_inl, funext hSR_inr] at hM
  have hT_eq : (T fun u ↦ Pi.single (eSplit (jω, ix) u) (1 : R)) =
      mixedTensorStruct T (lexMultiIndexEquiv _ jω) (lexMultiIndexEquiv _ ix) := by
    rw [mixedTensorStruct_def, hM]; congr 1; funext u
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) u
    · rw [Fin.append_left]
      exact congrArg (fun z ↦ Pi.single z 1) ((heSplit_inl jω ix a).trans (hSR_inr a).symm)
    · rw [Fin.append_right]
      exact congrArg (fun z ↦ Pi.single z 1) ((heSplit_inr jω ix b).trans (hSR_inl b).symm)
  rw [hprod_c, hT_eq]; ring

/-- Row-dimension equality (`1`) for mixed `(r, s)`-tensor semi-tensor contraction. -/
theorem mixed_stp_row_eq {r s n : ℕ} (hn : n ≠ 0) :
    stpRowVecRowDim (fun _ : Fin s ↦ n) *
      (Nat.lcm (stpRowVecColDim (fun _ : Fin s ↦ n)) (∏ _ : Fin s, n) /
        stpRowVecColDim (fun _ : Fin s ↦ n)) *
      (Nat.lcm
        ((∏ _ : Fin r, n) *
          (Nat.lcm (stpRowVecColDim (fun _ : Fin s ↦ n)) (∏ _ : Fin s, n) / (∏ _ : Fin s, n)))
        (stpColVecDim (fun _ : Fin r ↦ n)) /
        ((∏ _ : Fin r, n) *
          (Nat.lcm (stpRowVecColDim (fun _ : Fin s ↦ n)) (∏ _ : Fin s, n) / (∏ _ : Fin s, n)))) =
      1 := by
  have hns : ∀ _ : Fin s, n ≠ 0 := fun _ ↦ hn
  have hnr : ∀ _ : Fin r, n ≠ 0 := fun _ ↦ hn
  have hPs : (∏ _ : Fin s, n) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hn
  have hPr : (∏ _ : Fin r, n) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hn
  rw [stpRowVecRowDim_eq_one hns, stpRowVecColDim_eq_prod hns, stpColVecDim_eq_prod hnr,
    Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hPs), mul_one, mul_one,
    Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hPr), one_mul]

/-- Column-dimension equality (`1`) for mixed `(r, s)`-tensor semi-tensor contraction. -/
theorem mixed_stp_col_eq {r s n : ℕ} (hn : n ≠ 0) :
    stpColVecColDim (fun _ : Fin r ↦ n) *
      (Nat.lcm
        ((∏ _ : Fin r, n) *
          (Nat.lcm (stpRowVecColDim (fun _ : Fin s ↦ n)) (∏ _ : Fin s, n) / (∏ _ : Fin s, n)))
        (stpColVecDim (fun _ : Fin r ↦ n)) /
        stpColVecDim (fun _ : Fin r ↦ n)) = 1 := by
  have hns : ∀ _ : Fin s, n ≠ 0 := fun _ ↦ hn
  have hnr : ∀ _ : Fin r, n ≠ 0 := fun _ ↦ hn
  have hPs : (∏ _ : Fin s, n) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hn
  have hPr : (∏ _ : Fin r, n) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hn
  rw [stpRowVecColDim_eq_prod hns, stpColVecDim_eq_prod hnr, stpColVecColDim_eq_one hnr,
    Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hPs), mul_one,
    Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hPr), mul_one]

/-- **Mixed `(r, s)`-Tensor Semi-Tensor Realization**: for `n ≠ 0`, `T (Fin.append x ω)` equals
the `(0, 0)` entry of
`(iteratedSemiTensorRowVec s ω ⋉ mixedTensorStruct T) ⋉ iteratedSemiTensorColVec r x`. -/
theorem mixedTensor_eq_semiTensor {r s n : ℕ} (hn : n ≠ 0)
    (T : MultilinearMap (RingHom.id R) (fun _ : Fin (r + s) ↦ Fin n → R) R)
    (x : Fin r → Fin n → R) (ω : Fin s → Fin n → R) :
    T (Fin.append x ω) =
      (semiTensor (semiTensor (iteratedSemiTensorRowVec s ω) (mixedTensorStruct T))
        (iteratedSemiTensorColVec r x))
        (finCongr (mixed_stp_row_eq hn).symm 0) (finCongr (mixed_stp_col_eq hn).symm 0) := by
  have hns : ∀ _ : Fin s, n ≠ 0 := fun _ ↦ hn
  have hnr : ∀ _ : Fin r, n ≠ 0 := fun _ ↦ hn
  have hPs : (∏ _ : Fin s, n) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hn
  have hPr : (∏ _ : Fin r, n) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hn
  have hL1 := semiTensor_reindex_left_aux (stpRowVecRowDim_eq_one hns)
    (stpRowVecColDim_eq_prod hns) (iteratedSemiTensorRowVec s ω) (mixedTensorStruct T)
  rw [iteratedSemiTensorRowVec_eq_stpRowMat_iteratedSemiTensorVec hns ω] at hL1
  have hL2 := semiTensor_eq_mul hPs (stpRowMat (iteratedSemiTensorVec ω)) (mixedTensorStruct T)
  have hL_comb : reindex
      (finCongr (by rw [stpRowVecRowDim_eq_one hns, stpRowVecColDim_eq_prod hns, Nat.lcm_self,
        Nat.div_self (Nat.pos_of_ne_zero hPs), mul_one]))
      (finCongr (by rw [stpRowVecColDim_eq_prod hns, Nat.lcm_self,
        Nat.div_self (Nat.pos_of_ne_zero hPs), mul_one]))
      (semiTensor (iteratedSemiTensorRowVec s ω) (mixedTensorStruct T)) =
      stpRowMat (iteratedSemiTensorVec ω) * mixedTensorStruct T := by
    calc reindex _ _ (semiTensor (iteratedSemiTensorRowVec s ω) (mixedTensorStruct T))
        = reindex (finCongr (by rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hPs), mul_one]))
            (finCongr (by rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hPs), mul_one]))
            (semiTensor (stpRowMat (iteratedSemiTensorVec ω)) (mixedTensorStruct T)) := by
          rw [hL1, reindex_finCongr_comp_multilinear]
      _ = _ := hL2
  have hR1 := semiTensor_reindex_left_aux
      (by rw [stpRowVecRowDim_eq_one hns, stpRowVecColDim_eq_prod hns, Nat.lcm_self,
            Nat.div_self (Nat.pos_of_ne_zero hPs), mul_one])
      (by rw [stpRowVecColDim_eq_prod hns, Nat.lcm_self,
            Nat.div_self (Nat.pos_of_ne_zero hPs), mul_one])
      (semiTensor (iteratedSemiTensorRowVec s ω) (mixedTensorStruct T))
      (iteratedSemiTensorColVec r x)
  rw [hL_comb] at hR1
  have hR2 := semiTensor_reindex_right_aux (stpColVecDim_eq_prod hnr) (stpColVecColDim_eq_one hnr)
      (stpRowMat (iteratedSemiTensorVec ω) * mixedTensorStruct T) (iteratedSemiTensorColVec r x)
  rw [iteratedSemiTensorColVec_eq_stpColMat_iteratedSemiTensorVec hnr x] at hR2
  have hR3 := semiTensor_eq_mul hPr
      (stpRowMat (iteratedSemiTensorVec ω) * mixedTensorStruct T)
      (stpColMat (iteratedSemiTensorVec x))
  have hfull : reindex (finCongr (mixed_stp_row_eq hn)) (finCongr (mixed_stp_col_eq hn))
      (semiTensor (semiTensor (iteratedSemiTensorRowVec s ω) (mixedTensorStruct T))
        (iteratedSemiTensorColVec r x)) =
      (stpRowMat (iteratedSemiTensorVec ω) * mixedTensorStruct T) *
        stpColMat (iteratedSemiTensorVec x) := by
    calc reindex (finCongr (mixed_stp_row_eq hn)) (finCongr (mixed_stp_col_eq hn)) _
        = reindex (finCongr (by rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hPr), mul_one]))
            (finCongr (by rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hPr), mul_one]))
            (semiTensor (stpRowMat (iteratedSemiTensorVec ω) * mixedTensorStruct T)
              (stpColMat (iteratedSemiTensorVec x))) := by
          rw [hR2, hR1, reindex_finCongr_comp_multilinear, reindex_finCongr_comp_multilinear]
      _ = _ := hR3
  have h00 := congrFun (congrFun hfull 0) 0
  rw [reindex_apply, submatrix_apply, Matrix.mul_assoc] at h00
  rw [mixedTensor_eq_dotProduct_mulVec]
  refine Eq.trans ?_ h00.symm
  simp only [Matrix.mul_apply, mulVec, dotProduct, stpRowMat_apply, stpColMat_apply]

end MultilinearSTP

/-! ### 3. Concrete sharpness witness -/

section Witnesses

/-- Sharpness witness for `∀ s, n s ≠ 0` in `stpColVecColDim_eq_one`: when `d = 2` and
`n = ![2, 0]`, `stpColVecColDim n = 0 ≠ 1` (since `Nat.lcm 1 0 / 0 = 0`), whereas `stpColMat`
always has `1` column. -/
theorem iteratedSemiTensorColVec_zero_dim_sharp :
    stpColVecColDim (![2, 0] : Fin 2 → ℕ) = 0 ∧ stpColVecColDim (![2, 0] : Fin 2 → ℕ) ≠ 1 := by
  decide

end Witnesses

end Matrix
