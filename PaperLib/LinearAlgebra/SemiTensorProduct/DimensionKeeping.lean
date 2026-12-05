module

public import PaperLib.LinearAlgebra.SemiTensorProduct.Basic
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# Dimension-Keeping Semi-Tensor Product and Cross-Dimensional Projections

This module develops Cheng's dimension-keeping semi-tensor product (DK-STP) on fixed-size matrix
spaces `Matrix (Fin m) (Fin n) R` and cross-dimensional projection matrices `\Pi^n_m` inside
`namespace Matrix`.

## Main declarations

* `Matrix.dkOnesCol`, `Matrix.dkOnesRow`, `Matrix.transpose_dkOnesCol`,
  `Matrix.transpose_dkOnesRow`: all-ones column and row matrices `1_k` and `1_kᵀ`.
* `Matrix.dkBridge`, `Matrix.dkBridge_apply`, `Matrix.dkBridge_self`, `Matrix.transpose_dkBridge`,
  `Matrix.dkBridge_div_left`, `Matrix.dkBridge_div_right`,
  `Matrix.dkBridge_mulVec_kroneckerReindex_onesCol`: canonical `n × p` bridge matrix and identities.
* `Matrix.crossDimProj`, `Matrix.crossDimProj_eq_dkBridge`, `Matrix.crossDimProj_self`,
  `Matrix.crossDimProj_mulVec_vecKronecker_ones`: cross-dimensional projection `\Pi^n_m`.
* `Matrix.dkSemiTensor`, `Matrix.dkSemiTensor_eq_kroneckerReindex`, `Matrix.dkSemiTensor_eq_mul`,
  `Matrix.dkSemiTensor_assoc`: dimension-keeping semi-tensor product `A ⋉ B`.
* `Matrix.DKMat`, `Matrix.instNonUnitalRingDKMat`, `Matrix.instRingDKMat`,
  `Matrix.not_exists_dkSemiTensor_one_of_ne`: non-unital and unital matrix ring structures.
* `Matrix.crossDimProj_mulVec_injective_of_le`, `Matrix.posDef_transpose_crossDimProj_mul_self`,
  `Matrix.posDef_crossDimProj_mul_transpose_self`: full rank and positive definiteness of real
  Gram matrices `(Π^n_m)ᵀ * Π^n_m` (`1 ≤ n ≤ m`) and `Π^n_m * (Π^n_m)ᵀ` (`1 ≤ m ≤ n`).
-/

public section

namespace Matrix

open PaperLib.Matrix (kroneckerReindex kroneckerReindex_def)

open scoped Kronecker

/-! ### 1. All-ones matrices and the dimension-keeping bridge matrix -/

section OnesMatrices
/-- The `k × 1` all-ones column matrix `1_k` over `R`. -/
def dkOnesCol (k : ℕ) (R : Type*) [One R] : Matrix (Fin k) (Fin 1) R := Matrix.of fun _ _ ↦ 1

/-- Definitional expansion of `Matrix.dkOnesCol`. -/
theorem dkOnesCol_def (k : ℕ) (R : Type*) [One R] : dkOnesCol k R = Matrix.of fun _ _ ↦ 1 := by rfl

/-- Entrywise evaluation of `Matrix.dkOnesCol`. -/
@[simp, grind =] theorem dkOnesCol_apply (k : ℕ) (R : Type*) [One R] (i : Fin k) (j : Fin 1) :
    dkOnesCol k R i j = 1 := by rfl

/-- The `1 × k` all-ones row matrix `1_kᵀ` over `R`. -/
def dkOnesRow (k : ℕ) (R : Type*) [One R] : Matrix (Fin 1) (Fin k) R := Matrix.of fun _ _ ↦ 1

/-- Definitional expansion of `Matrix.dkOnesRow`. -/
theorem dkOnesRow_def (k : ℕ) (R : Type*) [One R] :
    dkOnesRow k R = Matrix.of fun _ _ ↦ 1 := by rfl

/-- Entrywise evaluation of `Matrix.dkOnesRow`. -/
@[simp, grind =] theorem dkOnesRow_apply (k : ℕ) (R : Type*) [One R] (i : Fin 1) (j : Fin k) :
    dkOnesRow k R i j = 1 := by rfl

/-- Transposing `Matrix.dkOnesCol k R` yields `Matrix.dkOnesRow k R`. -/
@[simp, grind =] theorem transpose_dkOnesCol (k : ℕ) (R : Type*) [One R] :
    (dkOnesCol k R)ᵀ = dkOnesRow k R := by rfl

/-- Transposing `Matrix.dkOnesRow k R` yields `Matrix.dkOnesCol k R`. -/
@[simp, grind =] theorem transpose_dkOnesRow (k : ℕ) (R : Type*) [One R] :
    (dkOnesRow k R)ᵀ = dkOnesCol k R := by rfl
end OnesMatrices

section BridgeHelpers
private lemma finProdFinEquiv_symm_fst_val {m n : ℕ} (x : Fin (m * n)) :
    (finProdFinEquiv.symm x).1.1 = x.1 / n := by
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
  rw [Equiv.symm_apply_apply]
  by_cases hn : n = 0
  · subst hn; exact Fin.elim0 j
  · change i.1 = (j.1 + n * i.1) / n
    rw [add_comm, Nat.mul_add_div (Nat.pos_of_ne_zero hn), Nat.div_eq_of_lt j.2, add_zero]

private lemma finProdFinEquiv_symm_mul_one {n : ℕ} (i : Fin n) :
    finProdFinEquiv.symm ((finCongr (mul_one n)).symm i) = (i, 0) := by
  rw [Equiv.symm_apply_eq]; ext; simp [finProdFinEquiv]

private lemma kroneckerReindex_one_row_apply {n k : ℕ} {R : Type*} [Semiring R]
    (i : Fin n) (r : Fin (n * k)) :
    kroneckerReindex (1 : Matrix (Fin n) (Fin n) R) (dkOnesRow k R)
      ((finCongr (mul_one n)).symm i) r = if r.1 / k = i.1 then 1 else 0 := by
  rw [kroneckerReindex_def, Matrix.reindex_apply, submatrix_apply, finProdFinEquiv_symm_mul_one]
  simp only [kroneckerMap_apply, Matrix.one_apply, dkOnesRow_apply, mul_one, Fin.ext_iff,
    finProdFinEquiv_symm_fst_val, eq_comm]

private lemma kroneckerReindex_one_col_apply {p k : ℕ} {R : Type*} [Semiring R]
    (r : Fin (p * k)) (j : Fin p) :
    kroneckerReindex (1 : Matrix (Fin p) (Fin p) R) (dkOnesCol k R)
      r ((finCongr (mul_one p)).symm j) = if r.1 / k = j.1 then 1 else 0 := by
  rw [kroneckerReindex_def, Matrix.reindex_apply, submatrix_apply, finProdFinEquiv_symm_mul_one]
  simp only [kroneckerMap_apply, Matrix.one_apply, dkOnesCol_apply, mul_one, Fin.ext_iff,
    finProdFinEquiv_symm_fst_val]

private lemma reindex_kroneckerReindex_one_row_apply {n t : ℕ} {R : Type*} [Semiring R]
    (h : n * (t / n) = t) (j : Fin n) (r : Fin t) :
    reindex (finCongr (mul_one n)) (finCongr h)
      (kroneckerReindex (1 : Matrix (Fin n) (Fin n) R) (dkOnesRow (t / n) R)) j r =
      if r.1 / (t / n) = j.1 then 1 else 0 := kroneckerReindex_one_row_apply j ((finCongr h).symm r)

private lemma reindex_kroneckerReindex_one_col_apply {p t : ℕ} {R : Type*} [Semiring R]
    (h : p * (t / p) = t) (r : Fin t) (j : Fin p) :
    reindex (finCongr h) (finCongr (mul_one p))
      (kroneckerReindex (1 : Matrix (Fin p) (Fin p) R) (dkOnesCol (t / p) R)) r j =
      if r.1 / (t / p) = j.1 then 1 else 0 :=
  kroneckerReindex_one_col_apply ((finCongr h).symm r) j

private lemma card_filter_cast {n m : ℕ} (h : n = m) (a b i j : ℕ) :
    (Finset.univ.filter fun r : Fin n ↦ r.1 / a = i ∧ r.1 / b = j).card =
      (Finset.univ.filter fun r : Fin m ↦ r.1 / a = i ∧ r.1 / b = j).card := by subst h; rfl

private lemma card_filter_div_eq_one_div_k {m k : ℕ} (i : Fin m) (j : Fin (k * m)) :
    (Finset.univ.filter fun r : Fin (k * m) ↦ r.1 / k = i.1 ∧ r.1 / 1 = j.1).card =
      if j.1 / k = i.1 then 1 else 0 := by
  by_cases hji : j.1 / k = i.1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hji h),
      show (Finset.univ.filter fun r : Fin (k * m) ↦ r.1 / k = i.1 ∧ r.1 / 1 = j.1) = {j} by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Nat.div_one, Fin.ext_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hji, h⟩⟩,
      Finset.card_singleton]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hji),
      show (Finset.univ.filter fun r : Fin (k * m) ↦ r.1 / k = i.1 ∧ r.1 / 1 = j.1) = ∅ by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, Nat.div_one]; rintro ⟨h1, h2⟩; exact hji (h2 ▸ h1),
      Finset.card_empty]
end BridgeHelpers

section Bridge
/-- The canonical `n × p` dimension-keeping bridge matrix
`((n : R) / (t : R)) • ((I_n ⊗ₗ 1_{t/n}ᵀ) * (I_p ⊗ₗ 1_{t/p}))`, where `t = Nat.lcm n p`. -/
def dkBridge (n p : ℕ) (R : Type*) [DivisionSemiring R] : Matrix (Fin n) (Fin p) R :=
  ((n : R) / (Nat.lcm n p : R)) •
    (reindex (finCongr (mul_one n)) (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_left n p)))
        (kroneckerReindex (1 : Matrix (Fin n) (Fin n) R) (dkOnesRow (Nat.lcm n p / n) R)) *
      reindex (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_right n p))) (finCongr (mul_one p))
        (kroneckerReindex (1 : Matrix (Fin p) (Fin p) R) (dkOnesCol (Nat.lcm n p / p) R)))

/-- Definitional expansion of `Matrix.dkBridge`. -/
theorem dkBridge_def (n p : ℕ) (R : Type*) [DivisionSemiring R] :
    dkBridge n p R = ((n : R) / (Nat.lcm n p : R)) •
      (reindex (finCongr (mul_one n)) (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_left n p)))
          (kroneckerReindex (1 : Matrix (Fin n) (Fin n) R) (dkOnesRow (Nat.lcm n p / n) R)) *
        reindex (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_right n p))) (finCongr (mul_one p))
          (kroneckerReindex (1 : Matrix (Fin p) (Fin p) R)
            (dkOnesCol (Nat.lcm n p / p) R))) := by rfl

/-- Entrywise overlap formula for `Matrix.dkBridge n p R`: the `(i, j)` entry is `(n / t)` times
the number of indices `r < t = Nat.lcm n p` lying in both block `i` of size `t / n` and block `j`
of size `t / p`. -/
theorem dkBridge_apply {n p : ℕ} {R : Type*} [DivisionSemiring R] (i : Fin n) (j : Fin p) :
    dkBridge n p R i j =
      ((n : R) / (Nat.lcm n p : R)) *
        ((Finset.univ.filter fun r : Fin (Nat.lcm n p) ↦
          r.1 / (Nat.lcm n p / n) = i.1 ∧ r.1 / (Nat.lcm n p / p) = j.1).card : R) := by
  set t := Nat.lcm n p
  rw [dkBridge_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  congr 1; rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [reindex_kroneckerReindex_one_row_apply, reindex_kroneckerReindex_one_col_apply]
  split_ifs <;> simp_all [t]

/-- When `n ≠ 0` over a characteristic-zero division semiring, `dkBridge n n R = 1`. -/
@[simp, grind =] theorem dkBridge_self {n : ℕ} {R : Type*} [DivisionSemiring R] [CharZero R]
    (hn : n ≠ 0) : dkBridge n n R = 1 := by
  ext i j; rw [dkBridge_apply, Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hn),
    div_self (Nat.cast_ne_zero.mpr hn), one_mul]
  have hcard : (Finset.univ.filter fun r : Fin n ↦ r.1 / 1 = i.1 ∧ r.1 / 1 = j.1).card =
      if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        show (Finset.univ.filter fun r : Fin n ↦ r.1 / 1 = i.1 ∧ r.1 / 1 = i.1) = {i} by
          ext r; simp [Fin.ext_iff], Finset.card_singleton]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
        show (Finset.univ.filter fun r : Fin n ↦ r.1 / 1 = i.1 ∧ r.1 / 1 = j.1) = ∅ by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, Nat.div_one, ← Fin.ext_iff]; rintro ⟨rfl, rfl⟩; exact hij rfl,
        Finset.card_empty]
  rw [hcard, Matrix.one_apply]; split_ifs <;> simp

/-- Transpose scaling law `(dkBridge n p R)ᵀ = ((n : R) / (p : R)) • dkBridge p n R`. -/
theorem transpose_dkBridge {n p : ℕ} {R : Type*} [DivisionRing R] [CharZero R]
    (hn : n ≠ 0) (hp : p ≠ 0) :
    (dkBridge n p R)ᵀ = ((n : R) / (p : R)) • dkBridge p n R := by
  ext j i; rw [transpose_apply, Matrix.smul_apply, smul_eq_mul, dkBridge_apply, dkBridge_apply]
  have hcomm : Nat.lcm n p = Nat.lcm p n := Nat.lcm_comm n p
  rw [show (Finset.univ.filter fun r : Fin (Nat.lcm n p) ↦
      r.1 / (Nat.lcm n p / n) = i.1 ∧ r.1 / (Nat.lcm n p / p) = j.1).card =
    (Finset.univ.filter fun r : Fin (Nat.lcm p n) ↦
      r.1 / (Nat.lcm p n / p) = j.1 ∧ r.1 / (Nat.lcm p n / n) = i.1).card by
      rw [card_filter_cast hcomm]; simp only [hcomm]; congr 1; ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm,
    ← mul_assoc, hcomm]; congr 1
  apply mul_left_cancel₀ (div_ne_zero (Nat.cast_ne_zero.mpr hp) (Nat.cast_ne_zero.mpr hn))
  rw [div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hn), ← mul_assoc,
    div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hn), div_self (Nat.cast_ne_zero.mpr hp), one_mul]

/-- Divisibility reduction `dkBridge n (k * n) R = (k : R)⁻¹ • (I_n ⊗ₗ 1_kᵀ)`. -/
theorem dkBridge_div_left {n k : ℕ} {R : Type*} [DivisionSemiring R] [CharZero R]
    (hn : n ≠ 0) (hk : k ≠ 0) :
    dkBridge n (k * n) R =
      (k : R)⁻¹ • reindex (finCongr (mul_one n)) (finCongr (mul_comm n k))
        (kroneckerReindex (1 : Matrix (Fin n) (Fin n) R) (dkOnesRow k R)) := by
  have hlcm : Nat.lcm n (k * n) = k * n := Nat.lcm_eq_right (dvd_mul_left n k)
  ext i j
  rw [dkBridge_apply, Matrix.smul_apply, smul_eq_mul, Matrix.reindex_apply, submatrix_apply,
    kroneckerReindex_one_row_apply, card_filter_cast hlcm, hlcm,
    Nat.mul_div_cancel k (Nat.pos_of_ne_zero hn),
    Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hk hn)), card_filter_div_eq_one_div_k i j]
  have h1 : (k : R) * ((n : R) * ((n : R) * (k : R))⁻¹) = 1 := by
    rw [← mul_assoc, (Nat.cast_commute k (n : R)).eq,
      mul_inv_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hn) (Nat.cast_ne_zero.mpr hk))]
  have hscal : (n : R) / ((k * n : ℕ) : R) = (k : R)⁻¹ := by
    rw [Nat.cast_mul, (Nat.cast_commute k (n : R)).eq, div_eq_mul_inv,
      inv_eq_of_mul_eq_one_right h1]
  rw [hscal]; change _ = (k : R)⁻¹ * if j.1 / k = i.1 then 1 else 0; split_ifs <;> simp

/-- Divisibility reduction `dkBridge (k * n) n R = I_n ⊗ₗ 1_k`. -/
theorem dkBridge_div_right {n k : ℕ} {R : Type*} [DivisionSemiring R] [CharZero R]
    (hn : n ≠ 0) (hk : k ≠ 0) :
    dkBridge (k * n) n R =
      reindex (finCongr (mul_comm n k)) (finCongr (mul_one n))
        (kroneckerReindex (1 : Matrix (Fin n) (Fin n) R) (dkOnesCol k R)) := by
  have hlcm : Nat.lcm (k * n) n = k * n := Nat.lcm_eq_left (dvd_mul_left n k)
  ext i j
  rw [dkBridge_apply, Matrix.reindex_apply, submatrix_apply, kroneckerReindex_one_col_apply,
    card_filter_cast hlcm, hlcm, div_self (Nat.cast_ne_zero.mpr (mul_ne_zero hk hn)), one_mul,
    Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hk hn)),
    Nat.mul_div_cancel k (Nat.pos_of_ne_zero hn)]
  have hswap : (Finset.univ.filter fun r : Fin (k * n) ↦ r.1 / 1 = i.1 ∧ r.1 / k = j.1).card =
      (Finset.univ.filter fun r : Fin (k * n) ↦ r.1 / k = j.1 ∧ r.1 / 1 = i.1).card := by
    congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
  rw [hswap, card_filter_div_eq_one_div_k j i]
  change _ = if i.1 / k = j.1 then 1 else 0; split_ifs <;> simp

/-- Kronecker ones-absorption property: `dkBridge t (k * m) R *ᵥ (x ⊗ₗ 1_k) = dkBridge t m R *ᵥ x`
for `m, k, t ≠ 0`. -/
theorem dkBridge_mulVec_kroneckerReindex_onesCol {m k t : ℕ} {R : Type*}
    [DivisionSemiring R] [CharZero R] (hm : m ≠ 0) (hk : k ≠ 0) (ht : t ≠ 0) (x : Fin m → R) :
    dkBridge t (k * m) R *ᵥ
        (vecKronecker x (fun _ : Fin k ↦ (1 : R)) ∘ finCongr (mul_comm k m)) =
      dkBridge t m R *ᵥ x := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
  have ht_pos : 0 < t := Nat.pos_of_ne_zero ht
  set L₁ := Nat.lcm t (k * m); set L₂ := Nat.lcm t m
  have hm_dvd_L₁ : m ∣ L₁ := dvd_trans (dvd_mul_left m k) (Nat.dvd_lcm_right t (k * m))
  set d := L₁ / L₂
  have hL₂d : L₂ * d = L₁ :=
    Nat.mul_div_cancel' (Nat.lcm_dvd (Nat.dvd_lcm_left t (k * m)) hm_dvd_L₁)
  have hd_ne : d ≠ 0 := by
    intro hd0; rw [hd0, mul_zero] at hL₂d; exact Nat.lcm_ne_zero ht (mul_ne_zero hk hm) hL₂d.symm
  have hL₁_t : L₁ / t = (L₂ / t) * d := Nat.eq_of_mul_eq_mul_left ht_pos <| by
    rw [Nat.mul_div_cancel' (Nat.dvd_lcm_left t (k * m)), ← mul_assoc,
      Nat.mul_div_cancel' (Nat.dvd_lcm_left t m), hL₂d]
  have hL₁_m : L₁ / m = (L₂ / m) * d := Nat.eq_of_mul_eq_mul_left hm_pos <| by
    rw [Nat.mul_div_cancel' hm_dvd_L₁, ← mul_assoc,
      Nat.mul_div_cancel' (Nat.dvd_lcm_right t m), hL₂d]
  have hL₁_km : (L₁ / (k * m)) * k = L₁ / m := Nat.eq_of_mul_eq_mul_left hm_pos <| by
    rw [mul_left_comm, mul_comm m k, Nat.div_mul_cancel (Nat.dvd_lcm_right t (k * m)),
      Nat.mul_div_cancel' hm_dvd_L₁]
  ext i; simp only [mulVec, dotProduct]
  rw [← (finProdFinEquiv.trans (finCongr (mul_comm m k))).sum_comp, Fintype.sum_prod_type]
  have hterm (u : Fin m) :
      (∑ v : Fin k,
        dkBridge t (k * m) R i (finCongr (mul_comm m k) (finProdFinEquiv (u, v))) *
          (vecKronecker x (fun _ : Fin k ↦ (1 : R)) ∘ finCongr (mul_comm k m))
            (finCongr (mul_comm m k) (finProdFinEquiv (u, v)))) =
      ((t : R) / (L₂ : R)) *
        (((Finset.univ.filter fun s : Fin L₂ ↦
          s.1 / (L₂ / t) = i.1 ∧ s.1 / (L₂ / m) = u.1).card : R) * x u) := by
    have hcomp (v : Fin k) :
        (vecKronecker x (fun _ : Fin k ↦ (1 : R)) ∘ finCongr (mul_comm k m))
          (finCongr (mul_comm m k) (finProdFinEquiv (u, v))) = x u :=
      (vecKronecker_finProdFinEquiv x _ u v).trans (mul_one _)
    have hfib :
        (∑ v : Fin k,
          (Finset.univ.filter fun r : Fin L₁ ↦ r.1 / (L₁ / t) = i.1 ∧
            r.1 / (L₁ / (k * m)) = (finCongr (mul_comm m k) (finProdFinEquiv (u, v))).1).card) =
          (Finset.univ.filter fun r : Fin L₁ ↦
            r.1 / (L₁ / t) = i.1 ∧ r.1 / (L₁ / m) = u.1).card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun r : Fin L₁ ↦ (⟨(r.1 / (L₁ / (k * m))) % k, Nat.mod_lt _ hk_pos⟩ : Fin k))
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v _ ↦ congrArg Finset.card ?_
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, finCongr_apply,
        Fin.val_cast]
      have hdivk : (r.1 / (L₁ / (k * m))) / k = r.1 / (L₁ / m) := by
        rw [Nat.div_div_eq_div_mul, hL₁_km]
      change r.1 / (L₁ / t) = i.1 ∧ r.1 / (L₁ / (k * m)) = v.1 + k * u.1 ↔ _
      refine ⟨fun ⟨ht_e, hkm_e⟩ ↦ ⟨⟨ht_e, by rw [← hdivk, hkm_e, add_comm,
        Nat.mul_add_div hk_pos, Nat.div_eq_of_lt v.2, add_zero]⟩,
        by rw [hkm_e, add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.2]⟩, ?_⟩
      rintro ⟨⟨ht_e, hm_e⟩, hmod⟩
      have hdm := Nat.div_add_mod (r.1 / (L₁ / (k * m))) k
      rw [hdivk, hm_e, hmod, add_comm] at hdm; exact ⟨ht_e, hdm.symm⟩
    have hprod :
        (Finset.univ.filter fun r : Fin L₁ ↦
          r.1 / (L₁ / t) = i.1 ∧ r.1 / (L₁ / m) = u.1).card =
        (Finset.univ.filter fun s : Fin L₂ ↦
          s.1 / (L₂ / t) = i.1 ∧ s.1 / (L₂ / m) = u.1).card * d := by
      rw [← Fintype.card_fin d, ← Finset.card_univ (α := Fin d), ← Finset.card_product]
      refine Finset.card_bij (fun r _ ↦ finProdFinEquiv.symm ((finCongr hL₂d).symm r))
        (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ (finCongr hL₂d).symm.injective
          (finProdFinEquiv.symm.injective h)) (fun ⟨s, w⟩ hsw ↦ ⟨finCongr hL₂d
            (finProdFinEquiv (s, w)), ?_, by simp⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true,
          show (finProdFinEquiv.symm ((finCongr hL₂d).symm r)).1.1 = r.1 / d from
            finProdFinEquiv_symm_fst_val _] at hr ⊢
        exact ⟨by rw [Nat.div_div_eq_div_mul, mul_comm d, ← hL₁_t]; exact hr.1,
          by rw [Nat.div_div_eq_div_mul, mul_comm d, ← hL₁_m]; exact hr.2⟩
      · have hrval : (finCongr hL₂d (finProdFinEquiv (s, w))).1 / d = s.1 := by
          simpa using (finProdFinEquiv_symm_fst_val (finProdFinEquiv (s, w))).symm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true,
          hL₁_t, hL₁_m, mul_comm _ d, ← Nat.div_div_eq_div_mul, hrval] at hsw ⊢; exact hsw
    have hd_cast : (d : R) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne
    have hscal : ((t : R) / (L₁ : R)) * (d : R) = (t : R) / (L₂ : R) := by
      rw [← hL₂d, Nat.cast_mul, div_eq_mul_inv, inv_eq_of_mul_eq_one_right (by rw [mul_assoc,
        ← mul_assoc (d : R), mul_inv_cancel₀ hd_cast, one_mul, mul_inv_cancel₀
        (Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero ht hm))]), mul_assoc, mul_assoc (d : R)⁻¹,
        (Nat.cast_commute d (L₂ : R)⁻¹).symm.eq, ← mul_assoc (d : R)⁻¹,
        inv_mul_cancel₀ hd_cast, one_mul, ← div_eq_mul_inv]
    simp_rw [hcomp, dkBridge_apply, ← Finset.sum_mul, ← Finset.mul_sum, ← Nat.cast_sum]
    change ((t : R) / (L₁ : R)) * _ * x u = _
    rw [hfib, hprod, Nat.cast_mul, ← mul_assoc, ← mul_assoc, mul_assoc ((t : R) / (L₁ : R)),
      (Nat.cast_commute d _).symm.eq, ← mul_assoc, hscal]
  simp only [Equiv.trans_apply]; simp_rw [hterm]; dsimp only [L₂]
  simp only [← Finset.mul_sum, dkBridge_apply, mul_assoc]
end Bridge

/-! ### 2. Cross-dimensional projections -/

section CrossDimProj
/-- Cross-dimensional projection matrix `\Pi^n_m = dkBridge m n R : Matrix (Fin m) (Fin n) R`. -/
def crossDimProj (n m : ℕ) (R : Type*) [DivisionSemiring R] : Matrix (Fin m) (Fin n) R :=
  dkBridge m n R

/-- Definitional expansion of `Matrix.crossDimProj`. -/
theorem crossDimProj_def (n m : ℕ) (R : Type*) [DivisionSemiring R] :
    crossDimProj n m R = dkBridge m n R := by rfl

/-- Bridge from `Matrix.crossDimProj n m R` to `Matrix.dkBridge m n R`. -/
@[simp, grind =] theorem crossDimProj_eq_dkBridge (n m : ℕ) (R : Type*) [DivisionSemiring R] :
    crossDimProj n m R = dkBridge m n R := by rfl

/-- When `n ≠ 0` over a characteristic-zero division semiring, `crossDimProj n n R = 1`. -/
theorem crossDimProj_self {n : ℕ} {R : Type*} [DivisionSemiring R] [CharZero R]
    (hn : n ≠ 0) : crossDimProj n n R = 1 := dkBridge_self hn

/-- Kronecker ones-absorption for `Matrix.crossDimProj`:
`\Pi^{km}_t *ᵥ (x ⊗ₗ 1_k) = \Pi^m_t *ᵥ x`. -/
theorem crossDimProj_mulVec_vecKronecker_ones {m k t : ℕ} {R : Type*}
    [DivisionSemiring R] [CharZero R] (hm : m ≠ 0) (hk : k ≠ 0) (ht : t ≠ 0) (x : Fin m → R) :
    crossDimProj (k * m) t R *ᵥ
        (vecKronecker x (fun _ : Fin k ↦ (1 : R)) ∘ finCongr (mul_comm k m)) =
      crossDimProj m t R *ᵥ x :=
  dkBridge_mulVec_kroneckerReindex_onesCol hm hk ht x
end CrossDimProj

/-! ### 3. Dimension-keeping semi-tensor product and matrix ring structure -/

section DKSemiTensor
variable {m n p q r s : ℕ} {S R : Type*}

/-- Dimension-keeping semi-tensor product `A ⋉ B := A * dkBridge n p R * B` of an `m × n` matrix
`A` and a `p × q` matrix `B`, yielding an `m × q` matrix. -/
def dkSemiTensor [DivisionSemiring R] (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin p) (Fin q) R) : Matrix (Fin m) (Fin q) R := A * dkBridge n p R * B

/-- Definitional expansion of `Matrix.dkSemiTensor`. -/
theorem dkSemiTensor_def [DivisionSemiring R] (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin p) (Fin q) R) : dkSemiTensor A B = A * dkBridge n p R * B := by rfl

/-- Kronecker-product expansion `dkSemiTensor A B = (n / t) • ((A ⊗ₗ 1_{t/n}ᵀ) * (B ⊗ₗ 1_{t/p}))`
where `t = Nat.lcm n p`. -/
theorem dkSemiTensor_eq_kroneckerReindex [DivisionSemiring R]
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    dkSemiTensor A B = ((n : R) / (Nat.lcm n p : R)) •
      (reindex (finCongr (mul_one m)) (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_left n p)))
          (kroneckerReindex A (dkOnesRow (Nat.lcm n p / n) R)) *
        reindex (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_right n p))) (finCongr (mul_one q))
          (kroneckerReindex B (dkOnesCol (Nat.lcm n p / p) R))) := by
  have hsmul : ∀ M : Matrix (Fin n) (Fin p) R,
      A * (((n : R) / (Nat.lcm n p : R)) • M) = ((n : R) / (Nat.lcm n p : R)) • (A * M) := by
    intro M; ext i j; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦
      (((Nat.cast_commute n (A i k)).div_left (Nat.cast_commute _ _)).left_comm _).symm
  have hL :
      A * reindex (finCongr (mul_one n)) (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_left n p)))
        (kroneckerReindex (1 : Matrix (Fin n) (Fin n) R) (dkOnesRow (Nat.lcm n p / n) R)) =
      reindex (finCongr (mul_one m)) (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_left n p)))
        (kroneckerReindex A (dkOnesRow (Nat.lcm n p / n) R)) := by
    refine Matrix.ext fun i r ↦ ?_; rw [Matrix.mul_apply]
    simp only [reindex_kroneckerReindex_one_row_apply, mul_ite, mul_one, mul_zero]
    have hrn : r.1 / (n.lcm p / n) < n := Nat.div_lt_of_lt_mul
      (by rw [mul_comm, Nat.mul_div_cancel' (Nat.dvd_lcm_left n p)]; exact r.2)
    rw [Finset.sum_eq_single ⟨r.1 / (n.lcm p / n), hrn⟩
      (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hj)
      (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      Matrix.reindex_apply, submatrix_apply, kroneckerReindex_def, Matrix.reindex_apply,
      submatrix_apply, finProdFinEquiv_symm_mul_one, kroneckerMap_apply, dkOnesRow_apply, mul_one]
    congr 1
  have hR :
      reindex (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_right n p))) (finCongr (mul_one p))
        (kroneckerReindex (1 : Matrix (Fin p) (Fin p) R) (dkOnesCol (Nat.lcm n p / p) R)) * B =
      reindex (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_right n p))) (finCongr (mul_one q))
        (kroneckerReindex B (dkOnesCol (Nat.lcm n p / p) R)) := by
    refine Matrix.ext fun r j ↦ ?_; rw [Matrix.mul_apply]
    simp only [reindex_kroneckerReindex_one_col_apply, ite_mul, one_mul, zero_mul]
    have hrp : r.1 / (n.lcm p / p) < p := Nat.div_lt_of_lt_mul
      (by rw [mul_comm, Nat.mul_div_cancel' (Nat.dvd_lcm_right n p)]; exact r.2)
    rw [Finset.sum_eq_single ⟨r.1 / (n.lcm p / p), hrp⟩
      (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hk)
      (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      Matrix.reindex_apply, submatrix_apply, kroneckerReindex_def, Matrix.reindex_apply,
      submatrix_apply, finProdFinEquiv_symm_mul_one, kroneckerMap_apply, dkOnesCol_apply, mul_one]
    congr 1
  rw [dkSemiTensor_def, dkBridge_def, hsmul, Matrix.smul_mul]
  congr 1; rw [← Matrix.mul_assoc, hL, Matrix.mul_assoc, hR]

/-- Reduction of `Matrix.dkSemiTensor` to classical matrix multiplication when `n = p ≠ 0`. -/
theorem dkSemiTensor_eq_mul [DivisionSemiring R] [CharZero R] (hn : n ≠ 0)
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin q) R) :
    dkSemiTensor A B = A * B := by rw [dkSemiTensor_def, dkBridge_self hn, Matrix.mul_one]

/-- Left zero absorption for `Matrix.dkSemiTensor`. -/
@[simp, grind =] theorem dkSemiTensor_zero_left [DivisionSemiring R]
    (B : Matrix (Fin p) (Fin q) R) :
    dkSemiTensor (0 : Matrix (Fin m) (Fin n) R) B = 0 := by simp [dkSemiTensor_def]

/-- Right zero absorption for `Matrix.dkSemiTensor`. -/
@[simp, grind =] theorem dkSemiTensor_zero_right [DivisionSemiring R]
    (A : Matrix (Fin m) (Fin n) R) :
    dkSemiTensor A (0 : Matrix (Fin p) (Fin q) R) = 0 := by simp [dkSemiTensor_def]

/-- Left additivity of `Matrix.dkSemiTensor`. -/
theorem dkSemiTensor_add_left [DivisionSemiring R] (A₁ A₂ : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin p) (Fin q) R) :
    dkSemiTensor (A₁ + A₂) B = dkSemiTensor A₁ B + dkSemiTensor A₂ B := by
  simp [dkSemiTensor_def, Matrix.add_mul]

/-- Right additivity of `Matrix.dkSemiTensor`. -/
theorem dkSemiTensor_add_right [DivisionSemiring R] (A : Matrix (Fin m) (Fin n) R)
    (B₁ B₂ : Matrix (Fin p) (Fin q) R) :
    dkSemiTensor A (B₁ + B₂) = dkSemiTensor A B₁ + dkSemiTensor A B₂ := by
  simp [dkSemiTensor_def, Matrix.mul_add]

/-- Left scalar homogeneity of `Matrix.dkSemiTensor`. -/
theorem smul_dkSemiTensor [DivisionSemiring R] [Monoid S] [DistribMulAction S R]
    [IsScalarTower S R R] (c : S) (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin p) (Fin q) R) :
    dkSemiTensor (c • A) B = c • dkSemiTensor A B := by simp [dkSemiTensor_def, Matrix.smul_mul]

/-- Right scalar homogeneity of `Matrix.dkSemiTensor`. -/
theorem dkSemiTensor_smul [DivisionSemiring R] [Monoid S] [DistribMulAction S R]
    [SMulCommClass S R R] (c : S) (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin p) (Fin q) R) :
    dkSemiTensor A (c • B) = c • dkSemiTensor A B := by simp [dkSemiTensor_def, Matrix.mul_smul]

/-- Unconditional associativity `(A ⋉ B) ⋉ C = A ⋉ (B ⋉ C)` of `Matrix.dkSemiTensor`. -/
theorem dkSemiTensor_assoc [DivisionSemiring R] (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin p) (Fin q) R) (C : Matrix (Fin r) (Fin s) R) :
    dkSemiTensor (dkSemiTensor A B) C = dkSemiTensor A (dkSemiTensor B C) := by
  simp only [dkSemiTensor_def, Matrix.mul_assoc]
end DKSemiTensor

section DKMatRing
/-- Wrapper around `Matrix (Fin m) (Fin n) R` endowed with the dimension-keeping semi-tensor
product `A ⋉ B = A * dkBridge n m R * B` as multiplication. -/
@[ext] structure DKMat (m n : ℕ) (R : Type*) where
  /-- The underlying `m × n` matrix. -/
  toMatrix : Matrix (Fin m) (Fin n) R

namespace DKMat
variable {m n : ℕ} {S R : Type*}
instance instZero [Zero R] : Zero (DKMat m n R) := ⟨⟨0⟩⟩

instance instAdd [Add R] : Add (DKMat m n R) := ⟨fun A B ↦ ⟨A.toMatrix + B.toMatrix⟩⟩

instance instNeg [Neg R] : Neg (DKMat m n R) := ⟨fun A ↦ ⟨-A.toMatrix⟩⟩

instance instSub [Sub R] : Sub (DKMat m n R) := ⟨fun A B ↦ ⟨A.toMatrix - B.toMatrix⟩⟩

instance instSMul [SMul S R] : SMul S (DKMat m n R) := ⟨fun c A ↦ ⟨c • A.toMatrix⟩⟩

instance instMul [DivisionSemiring R] : Mul (DKMat m n R) :=
  ⟨fun A B ↦ ⟨dkSemiTensor A.toMatrix B.toMatrix⟩⟩

instance instOne [Zero R] [One R] : One (DKMat n n R) := ⟨⟨1⟩⟩

/-- Unwrapping `0 : DKMat m n R` gives the zero matrix. -/
@[simp, grind =] theorem toMatrix_zero [Zero R] : (0 : DKMat m n R).toMatrix = 0 := rfl

/-- Unwrapping `A + B` in `DKMat m n R` gives `A.toMatrix + B.toMatrix`. -/
@[simp, grind =] theorem toMatrix_add [Add R] (A B : DKMat m n R) :
    (A + B).toMatrix = A.toMatrix + B.toMatrix := rfl

/-- Unwrapping `-A` in `DKMat m n R` gives `-A.toMatrix`. -/
@[simp, grind =] theorem toMatrix_neg [Neg R] (A : DKMat m n R) : (-A).toMatrix = -A.toMatrix := rfl

/-- Unwrapping `A - B` in `DKMat m n R` gives `A.toMatrix - B.toMatrix`. -/
@[simp, grind =] theorem toMatrix_sub [Sub R] (A B : DKMat m n R) :
    (A - B).toMatrix = A.toMatrix - B.toMatrix := rfl

/-- Unwrapping `c • A` in `DKMat m n R` gives `c • A.toMatrix`. -/
@[simp, grind =] theorem toMatrix_smul [SMul S R] (c : S) (A : DKMat m n R) :
    (c • A).toMatrix = c • A.toMatrix := rfl

/-- Unwrapping `A * B` in `DKMat m n R` gives `dkSemiTensor A.toMatrix B.toMatrix`. -/
@[simp, grind =] theorem toMatrix_mul [DivisionSemiring R] (A B : DKMat m n R) :
    (A * B).toMatrix = dkSemiTensor A.toMatrix B.toMatrix := rfl

/-- Unwrapping `1 : DKMat n n R` gives the identity matrix `1`. -/
@[simp, grind =] theorem toMatrix_one [Zero R] [One R] : (1 : DKMat n n R).toMatrix = 1 := rfl
end DKMat

/-- `DKMat m n R` is a non-unital ring under addition and the dimension-keeping semi-tensor
product `dkSemiTensor`. -/
instance instNonUnitalRingDKMat {m n : ℕ} {R : Type*} [DivisionRing R] :
    NonUnitalRing (DKMat m n R) where
  add_assoc _ _ _ := DKMat.ext (add_assoc _ _ _); zero_add _ := DKMat.ext (zero_add _)
  add_zero _ := DKMat.ext (add_zero _); nsmul := nsmulRec
  neg_add_cancel _ := DKMat.ext (neg_add_cancel _); add_comm _ _ := DKMat.ext (add_comm _ _)
  sub_eq_add_neg _ _ := DKMat.ext (sub_eq_add_neg _ _); zsmul := zsmulRec
  left_distrib _ _ _ := DKMat.ext (dkSemiTensor_add_right _ _ _)
  right_distrib _ _ _ := DKMat.ext (dkSemiTensor_add_left _ _ _)
  zero_mul _ := DKMat.ext (dkSemiTensor_zero_left _)
  mul_zero _ := DKMat.ext (dkSemiTensor_zero_right _)
  mul_assoc _ _ _ := DKMat.ext (dkSemiTensor_assoc _ _ _)

/-- When `n ≠ 0` (`[NeZero n]`) over a characteristic-zero division ring `R`, `DKMat n n R` is a
unital ring with identity `⟨1⟩`. -/
instance instRingDKMat {n : ℕ} {R : Type*} [DivisionRing R] [CharZero R] [NeZero n] :
    Ring (DKMat n n R) where
  one_mul _ := DKMat.ext ((dkSemiTensor_eq_mul (NeZero.ne n) _ _).trans (Matrix.one_mul _))
  mul_one _ := DKMat.ext ((dkSemiTensor_eq_mul (NeZero.ne n) _ _).trans (Matrix.mul_one _))
  natCast k := ⟨(k : Matrix (Fin n) (Fin n) R)⟩; natCast_zero := DKMat.ext Nat.cast_zero
  natCast_succ k := DKMat.ext (Nat.cast_succ k); intCast z := ⟨(z : Matrix (Fin n) (Fin n) R)⟩
  intCast_ofNat k := DKMat.ext (Int.cast_natCast k)
  intCast_negSucc k := DKMat.ext (Int.cast_negSucc k)

/-- When `1 ≤ m`, `1 ≤ n`, and `m ≠ n`, no `m × n` matrix `E` serves as a two-sided identity for
`Matrix.dkSemiTensor` on `Matrix (Fin m) (Fin n) R`. -/
theorem not_exists_dkSemiTensor_one_of_ne {m n : ℕ} {R : Type*} [Field R]
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hne : m ≠ n) :
    ¬ ∃ E : Matrix (Fin m) (Fin n) R,
      ∀ A : Matrix (Fin m) (Fin n) R, dkSemiTensor E A = A ∧ dkSemiTensor A E = A := by
  have hnotinj {a b : ℕ} (hab : a < b) (M : Matrix (Fin a) (Fin b) R) :
      ¬ Function.Injective M.mulVecLin := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_fin] at hle; omega
  rintro ⟨E, hE⟩; rcases lt_or_gt_of_ne hne with hmn | hnm
  · have h0 := hnotinj hmn (dkBridge n m R)ᵀ; rw [injective_iff_map_eq_zero] at h0; push Not at h0
    obtain ⟨w, hw, hw0⟩ := h0; rw [mulVecLin_apply, mulVec_transpose] at hw
    let A : Matrix (Fin m) (Fin n) R := Matrix.of fun _ j ↦ w j
    have hAB : A * dkBridge n m R = 0 := by ext _ j; exact congr_fun hw j
    exact hw0 (funext fun j ↦ congr_fun (congr_fun
      ((dkSemiTensor_def A E ▸ (hE A).2).symm.trans (by rw [hAB, Matrix.zero_mul])) ⟨0, hm⟩) j)
  · have h0 := hnotinj hnm (dkBridge n m R); rw [injective_iff_map_eq_zero] at h0; push Not at h0
    obtain ⟨v, hv, hv0⟩ := h0; rw [mulVecLin_apply] at hv
    let A : Matrix (Fin m) (Fin n) R := Matrix.of fun i _ ↦ v i
    have hBA : dkBridge n m R * A = 0 := by ext i _; exact congr_fun hv i
    exact hv0 (funext fun i ↦ congr_fun (congr_fun
      ((dkSemiTensor_def E A ▸ (hE A).1).symm.trans
        (by rw [Matrix.mul_assoc, hBA, Matrix.mul_zero])) i) ⟨0, hn⟩)
end DKMatRing

/-! ### 4. Full rank and Gram positive definiteness over `ℝ` -/

section RealGramPosDef
/-- When `1 ≤ n ≤ m`, multiplication by the real cross-dimensional projection
`crossDimProj n m ℝ : Matrix (Fin m) (Fin n) ℝ` is injective (`\Pi^n_m` has full column rank `n`).
-/
theorem crossDimProj_mulVec_injective_of_le {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    Function.Injective (crossDimProj n m ℝ).mulVec := by
  have hm : 1 ≤ m := le_trans hn hnm
  set t := Nat.lcm m n; set a := t / m; set b := t / n
  have ht_pos : 0 < t := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hma : m * a = t := Nat.mul_div_cancel' (Nat.dvd_lcm_left m n)
  have hnb : n * b = t := Nat.mul_div_cancel' (Nat.dvd_lcm_right m n)
  have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd ht_pos (Nat.dvd_lcm_left m n)) (by omega)
  have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd ht_pos (Nat.dvd_lcm_right m n)) (by omega)
  have hab : a ≤ b := Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right a hnm).trans (hma.trans hnb.symm).le) hn
  have hr_div_b (r : Fin t) : r.1 / b < n := Nat.div_lt_of_lt_mul (by rw [mul_comm, hnb]; exact r.2)
  rw [← coe_mulVecLin, injective_iff_map_eq_zero]; intro x hx; rw [mulVecLin_apply] at hx
  have hrow (i : Fin m) :
      ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ r.1 / a = i.1), x ⟨r.1 / b, hr_div_b r⟩ = 0 := by
    have hxi := congr_fun hx i
    simp only [mulVec, dotProduct, crossDimProj_eq_dkBridge, dkBridge_apply, Pi.zero_apply,
      mul_assoc, ← Finset.mul_sum] at hxi
    have hsum0 := (mul_eq_zero.mp hxi).resolve_left
      (div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr ht_pos.ne'))
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun r : Fin t ↦ (⟨r.1 / b, hr_div_b r⟩ : Fin n))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), ← hsum0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (Finset.univ.filter (fun r : Fin t ↦ r.1 / a = i.1)).filter
        (fun r : Fin t ↦ (⟨r.1 / b, hr_div_b r⟩ : Fin n) = j) =
        Finset.univ.filter (fun r : Fin t ↦ r.1 / a = i.1 ∧ r.1 / b = j.1) by
          ext r; simp [Fin.ext_iff],
      Finset.sum_congr rfl fun r hr ↦ congrArg x (Fin.ext (Finset.mem_filter.mp hr).2.2),
      Finset.sum_const, nsmul_eq_mul]
  suffices ∀ k (hk : k < n), x ⟨k, hk⟩ = 0 from funext fun j ↦ this j.1 j.2
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk; let j : Fin n := ⟨k, hk⟩
    have hi0 : (k * b) / a < m := Nat.div_lt_of_lt_mul
      (by rw [mul_comm a m, hma, ← hnb]; exact Nat.mul_lt_mul_of_pos_right hk hb_pos)
    let i : Fin m := ⟨(k * b) / a, hi0⟩
    let S := Finset.univ.filter fun r : Fin t ↦ r.1 / a = i.1
    have hsum_eq : (∑ r ∈ S, x ⟨r.1 / b, hr_div_b r⟩) =
        ((S.filter fun r : Fin t ↦ r.1 / b = k).card : ℝ) * x j := by
      have hsplit : (∑ r ∈ S, x ⟨r.1 / b, hr_div_b r⟩) =
          ∑ r ∈ S.filter (fun r : Fin t ↦ r.1 / b = k), x ⟨r.1 / b, hr_div_b r⟩ := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun r hrS hrn ↦ ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hrS hrn
        have hr_lt_jb : r.1 < (k + 1) * b := by
          have h1 : r.1 < (i.1 + 1) * a := (Nat.div_lt_iff_lt_mul ha_pos).mp (by omega)
          have h2 : i.1 * a ≤ k * b := Nat.div_mul_le_self (k * b) a; nlinarith
        exact ih (r.1 / b) (lt_of_le_of_ne (Nat.lt_succ_iff.mp
          ((Nat.div_lt_iff_lt_mul hb_pos).mpr hr_lt_jb)) fun h ↦ hrn ⟨hrS, h⟩) _
      have hconst : ∑ r ∈ S.filter (fun r : Fin t ↦ r.1 / b = k), x ⟨r.1 / b, hr_div_b r⟩ =
          ∑ _ ∈ S.filter (fun r : Fin t ↦ r.1 / b = k), x j :=
        Finset.sum_congr rfl fun r hr ↦ congrArg x (Fin.ext (Finset.mem_filter.mp hr).2)
      rw [hsplit, hconst, Finset.sum_const, nsmul_eq_mul]
    let r₀ : Fin t := ⟨k * b, by rw [← hnb]; exact Nat.mul_lt_mul_of_pos_right hk hb_pos⟩
    have hr₀ : r₀ ∈ S.filter (fun r : Fin t ↦ r.1 / b = k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
        Nat.mul_div_cancel k hb_pos⟩
    have h0 := hrow i; rw [hsum_eq, mul_eq_zero] at h0
    exact h0.resolve_left (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨r₀, hr₀⟩).ne')

/-- When `1 ≤ n ≤ m`, the `n × n` real Gram matrix `(Π^n_m)ᵀ * Π^n_m` is positive definite. -/
theorem posDef_transpose_crossDimProj_mul_self {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    ((crossDimProj n m ℝ)ᵀ * crossDimProj n m ℝ).PosDef := by
  rw [show (crossDimProj n m ℝ)ᵀ = (crossDimProj n m ℝ)ᴴ by ext; simp]
  exact Matrix.PosDef.conjTranspose_mul_self _ (crossDimProj_mulVec_injective_of_le hn hnm)

/-- When `1 ≤ m ≤ n`, the `m × m` real Gram matrix `Π^n_m * (Π^n_m)ᵀ` is positive definite. -/
theorem posDef_crossDimProj_mul_transpose_self {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (crossDimProj n m ℝ * (crossDimProj n m ℝ)ᵀ).PosDef := by
  have hn : 1 ≤ n := le_trans hm hmn
  rw [show (crossDimProj n m ℝ)ᵀ = (crossDimProj n m ℝ)ᴴ by ext; simp]
  refine Matrix.PosDef.mul_conjTranspose_self _ ?_
  rw [show (crossDimProj n m ℝ).vecMul = (crossDimProj n m ℝ)ᵀ.mulVec from
      funext fun v ↦ (mulVec_transpose _ _).symm,
    crossDimProj_eq_dkBridge, transpose_dkBridge (by omega) (by omega), ← crossDimProj_eq_dkBridge]
  intro x y hxy; simp only [smul_mulVec] at hxy
  exact crossDimProj_mulVec_injective_of_le hm hmn (smul_right_injective _
    (div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))) hxy)
end RealGramPosDef

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses
/-- Non-vacuity witness: exact entries of `Matrix.dkBridge 2 3 ℚ`. -/
theorem dkBridge_two_three_witness :
    dkBridge 2 3 ℚ 0 0 = 2 / 3 ∧ dkBridge 2 3 ℚ 0 1 = 1 / 3 ∧ dkBridge 2 3 ℚ 1 2 = 2 / 3 := by
  have hc : ∀ (i : Fin 2) (j : Fin 3), (Finset.univ.filter fun r : Fin (Nat.lcm 2 3) ↦
      r.1 / (Nat.lcm 2 3 / 2) = i.1 ∧ r.1 / (Nat.lcm 2 3 / 3) = j.1).card =
    if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 2) then 2
    else if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 1) then 1 else 0 := by decide
  simp only [dkBridge_apply, hc]; norm_num

/-- Non-vacuity witness: `Matrix.dkSemiTensor` of a `2 × 3` matrix and a `2 × 2` matrix over `ℚ`
produces a nontrivial `2 × 2` matrix. -/
theorem dkSemiTensor_two_three_witness :
    let A : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of fun i j ↦ (i.1 + 1 : ℚ) + (j.1 : ℚ)
    let B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = j then 3 else 0
    dkSemiTensor A B 0 0 = 6 ∧ dkSemiTensor A B 1 1 = 33 / 2 ∧ dkSemiTensor A B ≠ 0 := by
  intro A B
  have hc : ∀ (i : Fin 3) (j : Fin 2), (Finset.univ.filter fun r : Fin (Nat.lcm 3 2) ↦
      r.1 / (Nat.lcm 3 2 / 3) = i.1 ∧ r.1 / (Nat.lcm 3 2 / 2) = j.1).card =
    if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 2 ∧ j.1 = 1) then 2
    else if (i.1 = 1 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 1) then 1 else 0 := by decide
  have h00 : dkSemiTensor A B 0 0 = 6 := by
    simp only [dkSemiTensor_def, Matrix.mul_apply, dkBridge_apply, Fin.sum_univ_two,
      Fin.sum_univ_three, hc]; norm_num [A, B]
  exact ⟨h00, by simp only [dkSemiTensor_def, Matrix.mul_apply, dkBridge_apply, Fin.sum_univ_two,
      Fin.sum_univ_three, hc]; norm_num [A, B], fun h0 ↦ by rw [h0] at h00; simp at h00⟩

/-- Non-vacuity witness: real Gram matrices of `Matrix.crossDimProj 2 3 ℝ` and
`Matrix.crossDimProj 3 2 ℝ` are positive definite. -/
theorem crossDimProj_gram_two_three_witness :
    ((crossDimProj 2 3 ℝ)ᵀ * crossDimProj 2 3 ℝ).PosDef ∧
      (crossDimProj 3 2 ℝ * (crossDimProj 3 2 ℝ)ᵀ).PosDef :=
  ⟨posDef_transpose_crossDimProj_mul_self (by decide) (by decide),
    posDef_crossDimProj_mul_transpose_self (by decide) (by decide)⟩
end Witnesses

end Matrix
