module

public import PaperLib.NumberTheory.ArithmeticFunction.Mertens.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Redheffer and Divisor-Weighted Matrices

This file defines the Redheffer matrix `Matrix.redheffer`, the upper-triangular divisor matrix
`Matrix.divisorMatrix`, its explicit Möbius inverse `Matrix.divisorMatrixInv`, and the generalized
Redheffer matrix `Matrix.genRedheffer` on `Fin n`.

We establish the upper-triangularity and mutual inverse identities for `Matrix.divisorMatrix` and
`Matrix.divisorMatrixInv`, evaluate `(Matrix.divisorMatrix n a).det = ∏ j ∈ Finset.Icc 1 n, a j`,
and apply a rank-one first-column update formula to compute `(Matrix.genRedheffer n a).det` and
`(Matrix.redheffer R n).det`, identifying the latter over `ℤ` and `ℝ` with the Mertens functions
`PaperLib.ArithmeticFunction.mertensNat` and `PaperLib.ArithmeticFunction.mertens`.
-/

public section

namespace Matrix

open scoped BigOperators

/-- The `n × n` Redheffer matrix over `R`, with `(i, j)`-entry `1` when `(i + 1) ∣ (j + 1)` or
`j = 0` (in `0`-based indexing) and `0` otherwise. -/
@[expose] def redheffer (R : Type*) [Zero R] [One R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if (i.1 + 1) ∣ (j.1 + 1) ∨ j.1 = 0 then 1 else 0

theorem redheffer_def (R : Type*) [Zero R] [One R] (n : ℕ) :
    redheffer R n = Matrix.of fun i j ↦ if (i.1 + 1) ∣ (j.1 + 1) ∨ j.1 = 0 then 1 else 0 :=
  rfl

@[simp, grind =]
theorem redheffer_apply (R : Type*) [Zero R] [One R] (n : ℕ) (i j : Fin n) :
    redheffer R n i j = if (i.1 + 1) ∣ (j.1 + 1) ∨ j.1 = 0 then 1 else 0 :=
  rfl

theorem map_redheffer {R S : Type*} [Zero R] [One R] [Zero S] [One S]
    (f : R → S) (hf0 : f 0 = 0) (hf1 : f 1 = 1) (n : ℕ) :
    (redheffer R n).map f = redheffer S n := by
  ext i j
  simp only [map_apply, redheffer_apply]
  split_ifs <;> simp [hf0, hf1]

/-- The `n × n` upper-triangular divisor matrix weighted by `a`, with `(i, j)`-entry `a (i + 1)`
when `(i + 1) ∣ (j + 1)` and `0` otherwise. -/
@[expose] def divisorMatrix {R : Type*} [Zero R] (n : ℕ) (a : ℕ → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if (i.1 + 1) ∣ (j.1 + 1) then a (i.1 + 1) else 0

theorem divisorMatrix_def {R : Type*} [Zero R] (n : ℕ) (a : ℕ → R) :
    divisorMatrix n a = Matrix.of fun i j ↦ if (i.1 + 1) ∣ (j.1 + 1) then a (i.1 + 1) else 0 :=
  rfl

@[simp, grind =]
theorem divisorMatrix_apply {R : Type*} [Zero R] (n : ℕ) (a : ℕ → R) (i j : Fin n) :
    divisorMatrix n a i j = if (i.1 + 1) ∣ (j.1 + 1) then a (i.1 + 1) else 0 :=
  rfl

theorem map_divisorMatrix {R S : Type*} [Zero R] [Zero S]
    (f : R → S) (hf0 : f 0 = 0) (n : ℕ) (a : ℕ → R) :
    (divisorMatrix n a).map f = divisorMatrix n (fun k ↦ f (a k)) := by
  ext i j
  simp only [map_apply, divisorMatrix_apply]
  split_ifs <;> simp [hf0]

/-- The explicit Möbius inverse matrix of `Matrix.divisorMatrix n a` over a field `R`, with
`(i, j)`-entry `μ ((j + 1) / (i + 1)) / a (j + 1)` when `(i + 1) ∣ (j + 1)` and `0` otherwise. -/
@[expose] def divisorMatrixInv {R : Type*} [Field R] (n : ℕ) (a : ℕ → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if (i.1 + 1) ∣ (j.1 + 1) then
      (ArithmeticFunction.moebius ((j.1 + 1) / (i.1 + 1)) : R) / a (j.1 + 1)
    else 0

theorem divisorMatrixInv_def {R : Type*} [Field R] (n : ℕ) (a : ℕ → R) :
    divisorMatrixInv n a = Matrix.of fun i j ↦
      if (i.1 + 1) ∣ (j.1 + 1) then
        (ArithmeticFunction.moebius ((j.1 + 1) / (i.1 + 1)) : R) / a (j.1 + 1)
      else 0 :=
  rfl

@[simp, grind =]
theorem divisorMatrixInv_apply {R : Type*} [Field R] (n : ℕ) (a : ℕ → R) (i j : Fin n) :
    divisorMatrixInv n a i j =
      if (i.1 + 1) ∣ (j.1 + 1) then
        (ArithmeticFunction.moebius ((j.1 + 1) / (i.1 + 1)) : R) / a (j.1 + 1)
      else 0 :=
  rfl

theorem map_divisorMatrixInv {R S : Type*} [Field R] [Field S]
    (f : R →+* S) (n : ℕ) (a : ℕ → R) :
    (divisorMatrixInv n a).map f = divisorMatrixInv n (fun k ↦ f (a k)) := by
  ext i j
  simp only [map_apply, divisorMatrixInv_apply]
  split_ifs <;> simp

/-- The `n × n` generalized Redheffer matrix weighted by `a`, obtained from `Matrix.divisorMatrix`
by replacing subdiagonal entries in the first column (`j = 0`, `i ≠ 0`) with `1`. -/
@[expose] def genRedheffer {R : Type*} [Zero R] [One R] (n : ℕ) (a : ℕ → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if j.1 = 0 ∧ i.1 ≠ 0 then 1 else if (i.1 + 1) ∣ (j.1 + 1) then a (i.1 + 1) else 0

theorem genRedheffer_def {R : Type*} [Zero R] [One R] (n : ℕ) (a : ℕ → R) :
    genRedheffer n a = Matrix.of fun i j ↦
      if j.1 = 0 ∧ i.1 ≠ 0 then 1 else if (i.1 + 1) ∣ (j.1 + 1) then a (i.1 + 1) else 0 :=
  rfl

@[simp, grind =]
theorem genRedheffer_apply {R : Type*} [Zero R] [One R] (n : ℕ) (a : ℕ → R) (i j : Fin n) :
    genRedheffer n a i j =
      if j.1 = 0 ∧ i.1 ≠ 0 then 1 else if (i.1 + 1) ∣ (j.1 + 1) then a (i.1 + 1) else 0 :=
  rfl

theorem map_genRedheffer {R S : Type*} [Zero R] [One R] [Zero S] [One S]
    (f : R → S) (hf0 : f 0 = 0) (hf1 : f 1 = 1) (n : ℕ) (a : ℕ → R) :
    (genRedheffer n a).map f = genRedheffer n (fun k ↦ f (a k)) := by
  ext i j
  simp only [map_apply, genRedheffer_apply]
  split_ifs <;> simp [hf0, hf1]

theorem divisorMatrix_isUpperTriangular {R : Type*} [Zero R] (n : ℕ) (a : ℕ → R) :
    (divisorMatrix n a).IsUpperTriangular := by
  intro i j hij
  have hlt : j.1 < i.1 := hij
  simp only [divisorMatrix_apply, ite_eq_right_iff]
  exact fun hd ↦ absurd (Nat.le_of_dvd (Nat.succ_pos _) hd) (by omega)

theorem divisorMatrixInv_isUpperTriangular {R : Type*} [Field R] (n : ℕ) (a : ℕ → R) :
    (divisorMatrixInv n a).IsUpperTriangular := by
  intro i j hij
  have hlt : j.1 < i.1 := hij
  simp only [divisorMatrixInv_apply, ite_eq_right_iff]
  exact fun hd ↦ absurd (Nat.le_of_dvd (Nat.succ_pos _) hd) (by omega)

private lemma sum_moebius_div_eq_ite {R : Type*} [Ring R] (m : ℕ) :
    (∑ d ∈ m.divisors, (ArithmeticFunction.moebius (m / d) : R)) = if m = 1 then 1 else 0 := by
  have h := congrFun (congrArg DFunLike.coe
    (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := R))) m
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y ↦
    (ArithmeticFunction.zeta : ArithmeticFunction R) x *
      (ArithmeticFunction.moebius : ArithmeticFunction R) y),
    ArithmeticFunction.one_apply] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  simp [ArithmeticFunction.zeta_apply, (Nat.pos_of_mem_divisors hd).ne']

private lemma sum_fin_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∑ k : Fin n, f (k.1 + 1)) = ∑ w ∈ Finset.Icc 1 n, f w := by
  refine Finset.sum_bij (fun k _ ↦ k.1 + 1) ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, k.2⟩
  · intro k₁ _ k₂ _ h
    exact Fin.ext (Nat.succ.inj h)
  · intro w hw
    rcases Finset.mem_Icc.mp hw with ⟨hw1, hwn⟩
    exact ⟨⟨w - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hw1⟩
  · intro _ _
    rfl

private lemma divisorMatrix_mul_divisorMatrixInv_entry {R : Type*} [Field R] {n : ℕ}
    {a : ℕ → R} (ha : ∀ k ∈ Finset.Icc 1 n, a k ≠ 0) (i j : Fin n) :
    (divisorMatrix n a * divisorMatrixInv n a) i j = (1 : Matrix (Fin n) (Fin n) R) i j := by
  rw [Matrix.mul_apply]
  simp only [divisorMatrix_apply, divisorMatrixInv_apply]
  rw [sum_fin_succ n (fun w ↦
    (if (i.1 + 1) ∣ w then a (i.1 + 1) else 0) *
      (if w ∣ (j.1 + 1) then
        (ArithmeticFunction.moebius ((j.1 + 1) / w) : R) / a (j.1 + 1) else 0))]
  have hu1 : 1 ≤ i.1 + 1 := Nat.succ_pos _
  have hv1 : 1 ≤ j.1 + 1 := Nat.succ_pos _
  have hvn : j.1 + 1 ≤ n := j.2
  by_cases huv : (i.1 + 1) ∣ (j.1 + 1)
  · have hq_pos : 0 < (j.1 + 1) / (i.1 + 1) := Nat.div_pos (Nat.le_of_dvd hv1 huv) hu1
    have hsub : (∑ w ∈ Finset.Icc 1 n,
        (if (i.1 + 1) ∣ w then a (i.1 + 1) else 0) *
          (if w ∣ (j.1 + 1) then
            (ArithmeticFunction.moebius ((j.1 + 1) / w) : R) / a (j.1 + 1) else 0)) =
        ∑ w ∈ (j.1 + 1).divisors,
          if (i.1 + 1) ∣ w then
            a (i.1 + 1) *
              ((ArithmeticFunction.moebius ((j.1 + 1) / w) : R) / a (j.1 + 1)) else 0 := by
      refine (Finset.sum_subset (s₁ := (j.1 + 1).divisors) (fun w hw ↦ ?_)
        (fun w _ hnw ↦ ?_)).symm.trans ?_
      · rw [Nat.mem_divisors] at hw
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hw.1 hv1,
          (Nat.le_of_dvd hv1 hw.1).trans hvn⟩
      · have hndvd : ¬(w ∣ (j.1 + 1)) :=
        fun hd ↦ hnw (Nat.mem_divisors.mpr ⟨hd, Nat.succ_ne_zero j.1⟩)
        simp only [hndvd, ↓reduceIte, mul_zero]
      · refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hwv : w ∣ (j.1 + 1) := Nat.dvd_of_mem_divisors hw
        simp only [hwv, ↓reduceIte, ite_mul, zero_mul]
    rw [hsub]
    have hbij : (∑ w ∈ (j.1 + 1).divisors,
        if (i.1 + 1) ∣ w then
          a (i.1 + 1) *
            ((ArithmeticFunction.moebius ((j.1 + 1) / w) : R) / a (j.1 + 1)) else 0) =
        ∑ d ∈ ((j.1 + 1) / (i.1 + 1)).divisors,
          a (i.1 + 1) *
            ((ArithmeticFunction.moebius (((j.1 + 1) / (i.1 + 1)) / d) : R) / a (j.1 + 1)) := by
      refine Finset.sum_bij_ne_zero (fun w _ _ ↦ w / (i.1 + 1)) ?_ ?_ ?_ ?_
      · intro w hw hne
        split_ifs at hne with huw
        · rw [Nat.mem_divisors] at hw ⊢
          refine ⟨?_, hq_pos.ne'⟩
          rcases huw with ⟨d, rfl⟩
          rcases hw.1 with ⟨c, hvc⟩
          rw [Nat.mul_div_cancel_left _ hu1]
          refine ⟨c, Nat.eq_of_mul_eq_mul_left hu1 ?_⟩
          rw [← mul_assoc, ← hvc, Nat.mul_div_cancel' huv]
        · exact False.elim (hne rfl)
      · intro w₁ _ hne₁ w₂ _ hne₂ heq
        split_ifs at hne₁ with huw₁
        · split_ifs at hne₂ with huw₂
          · calc
              w₁ = (i.1 + 1) * (w₁ / (i.1 + 1)) := (Nat.mul_div_cancel' huw₁).symm
              _ = (i.1 + 1) * (w₂ / (i.1 + 1)) := by rw [heq]
              _ = w₂ := Nat.mul_div_cancel' huw₂
          · exact False.elim (hne₂ rfl)
        · exact False.elim (hne₁ rfl)
      · intro d hd hne
        have hud_dvd : (i.1 + 1) * d ∣ (j.1 + 1) := by
          rcases Nat.dvd_of_mem_divisors hd with ⟨c, hc⟩
          refine ⟨c, ?_⟩
          calc
            j.1 + 1 = (i.1 + 1) * ((j.1 + 1) / (i.1 + 1)) := (Nat.mul_div_cancel' huv).symm
            _ = (i.1 + 1) * (d * c) := by rw [hc]
            _ = (i.1 + 1) * d * c := (mul_assoc _ _ _).symm
        refine ⟨(i.1 + 1) * d, Nat.mem_divisors.mpr ⟨hud_dvd, Nat.succ_ne_zero j.1⟩, ?_,
          Nat.mul_div_cancel_left _ hu1⟩
        simp only [dvd_mul_right, ↓reduceIte, ← Nat.div_div_eq_div_mul]
        exact hne
      · intro w _ hne
        split_ifs at hne with huw
        · simp only [huw, ↓reduceIte, Nat.div_div_eq_div_mul, Nat.mul_div_cancel' huw]
        · exact False.elim (hne rfl)
    rw [hbij]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.mul_sum, ← Finset.sum_mul, sum_moebius_div_eq_ite]
    by_cases hij : i = j
    · subst hij
      have ha_ne : a (i.1 + 1) ≠ 0 := ha (i.1 + 1) (Finset.mem_Icc.mpr ⟨hu1, hvn⟩)
      simp [Nat.div_self hu1, mul_inv_cancel₀ ha_ne]
    · have hne_uv : i.1 + 1 ≠ j.1 + 1 := fun h ↦ hij (Fin.ext (by omega))
      have hq_ne : (j.1 + 1) / (i.1 + 1) ≠ 1 := fun h1 ↦ hne_uv <| by
        calc
          i.1 + 1 = (i.1 + 1) * ((j.1 + 1) / (i.1 + 1)) := by rw [h1, mul_one]
          _ = j.1 + 1 := Nat.mul_div_cancel' huv
      simp [hq_ne, hij]
  · have hij : i ≠ j := fun h ↦ huv (by subst h; exact dvd_refl _)
    rw [one_apply_ne hij]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    simp only [ite_mul, zero_mul, mul_ite, mul_zero]
    split_ifs with hwv huw
    · exact False.elim (huv (dvd_trans huw hwv))
    · rfl
    · rfl

theorem divisorMatrix_mul_divisorMatrixInv {R : Type*} [Field R] {n : ℕ} {a : ℕ → R}
    (ha : ∀ k ∈ Finset.Icc 1 n, a k ≠ 0) :
    divisorMatrix n a * divisorMatrixInv n a = 1 := by
  ext i j
  exact divisorMatrix_mul_divisorMatrixInv_entry ha i j

theorem divisorMatrixInv_mul_divisorMatrix {R : Type*} [Field R] {n : ℕ} {a : ℕ → R}
    (ha : ∀ k ∈ Finset.Icc 1 n, a k ≠ 0) :
    divisorMatrixInv n a * divisorMatrix n a = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (divisorMatrix_mul_divisorMatrixInv ha)

theorem divisorMatrix_inv_eq {R : Type*} [Field R] {n : ℕ} {a : ℕ → R}
    (ha : ∀ k ∈ Finset.Icc 1 n, a k ≠ 0) :
    (divisorMatrix n a)⁻¹ = divisorMatrixInv n a :=
  Matrix.inv_eq_right_inv (divisorMatrix_mul_divisorMatrixInv ha)

theorem det_divisorMatrix {R : Type*} [CommRing R] (n : ℕ) (a : ℕ → R) :
    (divisorMatrix n a).det = ∏ j ∈ Finset.Icc 1 n, a j := by
  rw [Matrix.det_of_isUpperTriangular (divisorMatrix_isUpperTriangular n a)]
  refine Finset.prod_bij (fun i _ ↦ i.1 + 1) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.2⟩
  · intro i₁ _ i₂ _ h
    exact Fin.ext (Nat.succ.inj h)
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
    exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hj1⟩
  · intro i _
    simp

theorem det_divisorMatrix_add_vecMulVec_firstCol {R : Type*} [Field R] {n : ℕ} (hn : 1 ≤ n)
    {a : ℕ → R} (ha : ∀ k ∈ Finset.Icc 1 n, a k ≠ 0) (u : Fin n → R) :
    (divisorMatrix n a + vecMulVec u (fun j : Fin n ↦ if j.1 = 0 then 1 else 0)).det =
      (divisorMatrix n a).det * (1 + (divisorMatrixInv n a *ᵥ u) ⟨0, hn⟩) := by
  set D := divisorMatrix n a
  set Dinv := divisorMatrixInv n a
  set v : Fin n → R := fun j : Fin n ↦ if j.1 = 0 then 1 else 0
  have hDDinv : D * Dinv = 1 := divisorMatrix_mul_divisorMatrixInv ha
  have hfac : D + vecMulVec u v = D * (1 - vecMulVec (-(Dinv *ᵥ u)) v) := by
    rw [mul_sub, mul_one, mul_vecMulVec, mulVec_neg, mulVec_mulVec, hDDinv, one_mulVec,
      neg_vecMulVec, sub_neg_eq_add]
  rw [hfac, det_mul, TauCeti.det_one_sub_vecMulVec]
  congr 1
  rw [dotProduct_neg, sub_neg_eq_add]
  congr 1
  simp only [v, dotProduct, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro k _ hk
    have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
    simp [hk0]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

private lemma genRedheffer_eq_divisorMatrix_add_vecMulVec {R : Type*} [CommRing R]
    (n : ℕ) (a : ℕ → R) :
    genRedheffer n a =
      divisorMatrix n a +
        vecMulVec (fun i : Fin n ↦ if i.1 = 0 then 0 else 1)
          (fun j : Fin n ↦ if j.1 = 0 then 1 else 0) := by
  ext i j
  by_cases hj : j.1 = 0
  · by_cases hi : i.1 = 0
    · simp [genRedheffer_apply, divisorMatrix_apply, vecMulVec, hj, hi]
    · have hndvd : ¬((i.1 + 1) ∣ (j.1 + 1)) := by
        rw [hj]
        intro hd
        have hle := Nat.le_of_dvd Nat.one_pos hd
        omega
      simp [genRedheffer_apply, divisorMatrix_apply, vecMulVec, hj, hi]
  · simp [genRedheffer_apply, divisorMatrix_apply, vecMulVec, hj]

theorem det_genRedheffer {R : Type*} [Field R] {n : ℕ} (hn : 1 ≤ n) {a : ℕ → R}
    (ha : ∀ k ∈ Finset.Icc 1 n, a k ≠ 0) :
    (genRedheffer n a).det =
      (∏ j ∈ Finset.Icc 1 n, a j) *
        (1 + ∑ k ∈ Finset.Icc 2 n, (ArithmeticFunction.moebius k : R) / a k) := by
  rw [genRedheffer_eq_divisorMatrix_add_vecMulVec,
    det_divisorMatrix_add_vecMulVec_firstCol hn ha, det_divisorMatrix]
  congr 2
  rw [mulVec]
  simp only [dotProduct, divisorMatrixInv_apply, zero_add, Nat.one_dvd, ↓reduceIte, Nat.div_one,
    mul_ite, mul_zero, mul_one]
  refine Finset.sum_bij_ne_zero (fun k _ _ ↦ k.1 + 1) ?_ ?_ ?_ ?_
  · intro k _ hne
    have hk0 : k.1 ≠ 0 := by
      intro h0
      simp [h0] at hne
    exact Finset.mem_Icc.mpr ⟨by omega, k.2⟩
  · intro k₁ _ _ k₂ _ _ h
    exact Fin.ext (Nat.succ.inj h)
  · intro m hm hne
    rcases Finset.mem_Icc.mp hm with ⟨hm2, hmn⟩
    have hm1 : m - 1 ≠ 0 := by omega
    refine ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, ?_, Nat.sub_add_cancel (by omega)⟩
    rw [Nat.sub_add_cancel (by omega)]
    simpa [hm1] using hne
  · intro k _ hne
    have hk0 : k.1 ≠ 0 := by
      intro h0
      simp [h0] at hne
    simp [hk0]

theorem det_genRedheffer_of_pos {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℝ}
    (ha : ∀ k ∈ Finset.Icc 1 n, 0 < a k) :
    (genRedheffer n a).det =
      (∏ j ∈ Finset.Icc 1 n, a j) *
        (1 + ∑ k ∈ Finset.Icc 2 n, (ArithmeticFunction.moebius k : ℝ) / a k) :=
  det_genRedheffer hn (fun k hk ↦ (ha k hk).ne')

private lemma redheffer_eq_genRedheffer_one {R : Type*} [Zero R] [One R] (n : ℕ) :
    redheffer R n = genRedheffer n (fun _ ↦ (1 : R)) := by
  ext i j
  simp only [redheffer_apply, genRedheffer_apply]
  by_cases hj : j.1 = 0 <;> by_cases hi : i.1 = 0 <;> simp [hj, hi]

theorem det_redheffer {R : Type*} [Field R] {n : ℕ} (hn : 1 ≤ n) :
    (redheffer R n).det = ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : R) := by
  rw [redheffer_eq_genRedheffer_one, det_genRedheffer hn (fun _ _ ↦ one_ne_zero)]
  simp only [Finset.prod_const_one, one_mul, div_one]
  have h1 : (1 : R) = (ArithmeticFunction.moebius 1 : R) := by simp
  rw [h1]
  have hmem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  rw [← Finset.add_sum_erase (Finset.Icc 1 n) (fun k ↦ (ArithmeticFunction.moebius k : R)) hmem]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext k
  simp only [Finset.mem_Icc, Finset.mem_erase]
  omega

theorem det_redheffer_int {n : ℕ} (hn : 1 ≤ n) :
    (redheffer ℤ n).det = ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_det, map_redheffer Int.cast Int.cast_zero Int.cast_one, det_redheffer hn,
    Int.cast_sum]

theorem det_redheffer_int_eq_mertensNat {n : ℕ} (hn : 1 ≤ n) :
    (redheffer ℤ n).det = PaperLib.ArithmeticFunction.mertensNat n := by
  rw [det_redheffer_int hn, PaperLib.ArithmeticFunction.mertensNat_def]

theorem det_redheffer_real_eq_mertens {n : ℕ} (hn : 1 ≤ n) :
    (redheffer ℝ n).det = PaperLib.ArithmeticFunction.mertens n := by
  rw [det_redheffer hn, PaperLib.ArithmeticFunction.mertens_natCast,
    PaperLib.ArithmeticFunction.mertensNat_def, Int.cast_sum]

end Matrix
