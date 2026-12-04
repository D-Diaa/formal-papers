module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.KnotTheory.Burau.Reduced.Basic

/-!
# Integral `SL_m(ℤ)` Specialization and Modulo-2 Orbit Classification of the Reduced Burau Action

This module develops the integral $t = -1$ specialization of the reduced Burau representation into
$\mathrm{SL}_m(\mathbb{Z})$, its conjugation to the Gauss–Manin Dehn half-twist holonomy matrices,
the canonical modulo-$2$ generating family $v_0, \dots, v_m \in \mathbb{F}_2^m$, the symmetric-group
isomorphism of the modulo-$2$ reduced Burau image for $m \ge 2$, and the complete orbit invariant
classifying the braid action on binary vectors in $\mathbb{F}_2^m$.

## Main declarations

- **Integral `t = -1` specialization and Dehn half-twists**:
  `TauCeti.KnotTheory.burauAltSignMatrix`, `TauCeti.KnotTheory.burauHalfTwistMatrix`,
  `TauCeti.KnotTheory.burauHalfTwistMatrix_mulVec`,
  `TauCeti.KnotTheory.burauAltSignMatrix_mul_burauHalfTwistMatrix_mul`,
  `TauCeti.KnotTheory.burauHalfTwistMatrix_eq_conj_reducedBurauColMatrix_transpose`,
  `TauCeti.KnotTheory.det_coe_reducedBurauCol_neg_one`, `TauCeti.KnotTheory.reducedBurauSL`.
- **Modulo-2 generating family and exact decomposition dichotomy**:
  `TauCeti.KnotTheory.burauModTwoGen`, `TauCeti.KnotTheory.burauModTwoSumMap`,
  `TauCeti.KnotTheory.burauModTwoPrefixVec`, `TauCeti.KnotTheory.burauModTwoCanonSupp`,
  `TauCeti.KnotTheory.sum_burauModTwoGen`, `TauCeti.KnotTheory.burauModTwoSumMap_prefixVec`,
  `TauCeti.KnotTheory.ker_burauModTwoSumMap_eq_span`,
  `TauCeti.KnotTheory.sum_burauModTwoGen_eq_iff`.
- **Symmetric-group isomorphism**:
  `TauCeti.KnotTheory.burauModTwoGen_vecMul_sigma`, `TauCeti.KnotTheory.burauModTwoGen_vecMul`,
  `TauCeti.KnotTheory.ker_reducedBurauCol_mod_two_eq_pureSubgroup`,
  `TauCeti.KnotTheory.burauModTwoSymEquiv`,
  `TauCeti.KnotTheory.card_range_reducedBurauCol_mod_two`,
  `TauCeti.KnotTheory.not_nonempty_range_reducedBurauCol_two_mulEquiv_perm`.
- **Complete modulo-2 orbit invariant and witnesses**:
  `TauCeti.KnotTheory.burauModTwoOrbitInvariant`,
  `TauCeti.KnotTheory.burauModTwoOrbitInvariant_eq_min_of_sum_eq`,
  `TauCeti.KnotTheory.burauModTwoOrbitInvariant_eq_sInf`,
  `TauCeti.KnotTheory.burauModTwoOrbitInvariant_le`,
  `TauCeti.KnotTheory.burauModTwoOrbitInvariant_eq_zero_iff`,
  `TauCeti.KnotTheory.burauModTwoOrbitInvariant_vecMul`,
  `TauCeti.KnotTheory.exists_vecMul_reducedBurauCol_mod_two_eq_iff`,
  `TauCeti.KnotTheory.burauModTwoOrbit_three_pos_witness`,
  `TauCeti.KnotTheory.burauModTwoOrbit_three_neg_witness`.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace TauCeti.KnotTheory

/-! ### 1. Integral `t = -1` Specialization and Gauss–Manin Half-Twist Conjugacy -/

section IntegralSL

/-- The alternating-sign diagonal matrix `diag(1, -1, 1, -1, ...)` of size `m × m` over `ℤ`. -/
def burauAltSignMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.diagonal fun i : Fin m ↦ (-1 : ℤ) ^ (i : ℕ)

/-- Defining equation for `burauAltSignMatrix`. -/
theorem burauAltSignMatrix_def (m : ℕ) :
    burauAltSignMatrix m = Matrix.diagonal fun i : Fin m ↦ (-1 : ℤ) ^ (i : ℕ) :=
  (rfl)

/-- Entrywise evaluation of `burauAltSignMatrix m`. -/
@[simp, grind =] theorem burauAltSignMatrix_apply (m : ℕ) (i j : Fin m) :
    burauAltSignMatrix m i j = if i = j then (-1 : ℤ) ^ (i : ℕ) else 0 := by
  rw [burauAltSignMatrix_def, Matrix.diagonal_apply]

/-- `burauAltSignMatrix m` is an involution (`D * D = 1`). -/
@[simp] theorem burauAltSignMatrix_mul_self (m : ℕ) :
    burauAltSignMatrix m * burauAltSignMatrix m = 1 := by
  rw [burauAltSignMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Fin m) (α := ℤ) with i
  rw [← mul_pow, show (-1 : ℤ) * (-1) = 1 by decide, one_pow]

/-- `burauAltSignMatrix m` is symmetric. -/
@[simp] theorem burauAltSignMatrix_transpose (m : ℕ) :
    (burauAltSignMatrix m)ᵀ = burauAltSignMatrix m := by
  rw [burauAltSignMatrix_def, Matrix.diagonal_transpose]

/-- The Gauss–Manin Dehn half-twist matrix of `σ_r` acting on homology cycles
`(C_0, ..., C_{m-1})` via `C_{r-1} ↦ C_{r-1} - C_r`, `C_r ↦ C_r`, `C_{r+1} ↦ C_{r+1} + C_r`. -/
def burauHalfTwistMatrix (m : ℕ) (r : Fin m) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun a b ↦
    (if a = b then 1 else 0) +
      if b = r then
        (if (r : ℕ) + 1 = (a : ℕ) then 1 else 0) -
          (if (a : ℕ) + 1 = (r : ℕ) then 1 else 0)
      else 0

/-- Defining equation for `burauHalfTwistMatrix`. -/
theorem burauHalfTwistMatrix_def (m : ℕ) (r : Fin m) :
    burauHalfTwistMatrix m r = Matrix.of fun a b ↦
      (if a = b then 1 else 0) +
        if b = r then
          (if (r : ℕ) + 1 = (a : ℕ) then 1 else 0) -
            (if (a : ℕ) + 1 = (r : ℕ) then 1 else 0)
        else 0 :=
  (rfl)

/-- Entrywise evaluation of `burauHalfTwistMatrix m r`. -/
@[simp, grind =] theorem burauHalfTwistMatrix_apply (m : ℕ) (r a b : Fin m) :
    burauHalfTwistMatrix m r a b =
      (if a = b then 1 else 0) +
        if b = r then
          (if (r : ℕ) + 1 = (a : ℕ) then 1 else 0) -
            (if (a : ℕ) + 1 = (r : ℕ) then 1 else 0)
        else 0 :=
  (rfl)

/-- Outside column `r`, `burauHalfTwistMatrix m r` coincides with the identity matrix. -/
theorem burauHalfTwistMatrix_apply_of_ne (m : ℕ) {r b : Fin m} (hb : b ≠ r) (a : Fin m) :
    burauHalfTwistMatrix m r a b = if a = b then 1 else 0 := by
  simp [hb]

/-- The diagonal entry `(r, r)` of `burauHalfTwistMatrix m r` is `1`. -/
theorem burauHalfTwistMatrix_apply_self (m : ℕ) (r : Fin m) :
    burauHalfTwistMatrix m r r r = 1 := by
  simp only [burauHalfTwistMatrix_apply, ↓reduceIte]
  split_ifs <;> omega

/-- Left multiplication by `burauHalfTwistMatrix m r` acts on a cycle tuple `C` by
`C_{r-1} ↦ C_{r-1} - C_r`, `C_r ↦ C_r`, `C_{r+1} ↦ C_{r+1} + C_r`. -/
theorem burauHalfTwistMatrix_mulVec (m : ℕ) (r : Fin m) (C : Fin m → ℤ) (a : Fin m) :
    (burauHalfTwistMatrix m r *ᵥ C) a =
      if (a : ℕ) + 1 = (r : ℕ) then C a - C r
      else if (r : ℕ) + 1 = (a : ℕ) then C a + C r
      else C a := by
  rw [Matrix.mulVec, dotProduct]
  have hid : ∑ b : Fin m, (if a = b then (1 : ℤ) else 0) * C b = C a := by
    simp [Finset.sum_ite_eq]
  have hcol : ∑ b : Fin m, (if b = r then
      ((if (r : ℕ) + 1 = (a : ℕ) then (1 : ℤ) else 0) -
        (if (a : ℕ) + 1 = (r : ℕ) then 1 else 0)) else 0) * C b =
      ((if (r : ℕ) + 1 = (a : ℕ) then (1 : ℤ) else 0) -
        (if (a : ℕ) + 1 = (r : ℕ) then 1 else 0)) * C r := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [burauHalfTwistMatrix_apply, add_mul, Finset.sum_add_distrib, hid, hcol]
  split_ifs <;> omega

/-- Alternating-sign conjugation identifies `burauHalfTwistMatrix m r` with
`(reducedBurauColMatrix (-1 : ℤ) r)ᵀ`. -/
theorem burauAltSignMatrix_mul_burauHalfTwistMatrix_mul (m : ℕ) (r : Fin m) :
    burauAltSignMatrix m * burauHalfTwistMatrix m r * burauAltSignMatrix m =
      ((reducedBurauColMatrix (n := m + 1) (-1 : ℤ) r)ᵀ : Matrix (Fin m) (Fin m) ℤ) := by
  ext a b
  rw [burauAltSignMatrix_def, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.transpose_apply, reducedBurauColMatrix_apply, burauHalfTwistMatrix_apply]
  have hsign (k : ℕ) : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
    rw [← mul_pow, show (-1 : ℤ) * (-1) = 1 by decide, one_pow]
  by_cases hbr : b = r
  · subst hbr
    rcases lt_trichotomy (a : ℕ) (b : ℕ) with hlt | heq | hgt
    · have hab : a ≠ b := Fin.ne_of_lt hlt
      have hab' : b ≠ a := hab.symm
      by_cases hadj : (a : ℕ) + 1 = (b : ℕ)
      · have hr : reducedBurauColRow (n := m + 1) (-1 : ℤ) b a = -1 :=
          reducedBurauColRow_of_succ_rev (-1 : ℤ) hadj
        have hexp : (-1 : ℤ) ^ (a : ℕ) * (-1 : ℤ) ^ (b : ℕ) = -1 := by
          rw [← hadj, pow_succ, ← mul_assoc, hsign, one_mul]
        simp [hab, hab', show ¬ (b : ℕ) + 1 = (a : ℕ) by omega, hadj, hr]
        linarith [hexp]
      · have hfar : (b : ℕ) + 2 ≤ (a : ℕ) ∨ (a : ℕ) + 2 ≤ (b : ℕ) := Or.inr (by omega)
        have hr : reducedBurauColRow (n := m + 1) (-1 : ℤ) b a = 0 :=
          reducedBurauColRow_of_not_adjacent (-1 : ℤ) hfar
        simp [hab, hab', show ¬ (b : ℕ) + 1 = (a : ℕ) by omega, hadj, hr]
    · have hab : a = b := Fin.ext heq
      subst hab
      simp [hsign]
    · have hab : a ≠ b := Fin.ne_of_gt hgt
      have hab' : b ≠ a := hab.symm
      by_cases hadj : (b : ℕ) + 1 = (a : ℕ)
      · have hr : reducedBurauColRow (n := m + 1) (-1 : ℤ) b a = -(-1 : ℤ) :=
          reducedBurauColRow_of_succ (-1 : ℤ) hadj
        have hexp : (-1 : ℤ) ^ (a : ℕ) * (-1 : ℤ) ^ (b : ℕ) = -1 := by
          rw [← hadj, pow_succ, mul_right_comm, hsign, one_mul]
        simp [hab, hab', hadj, show ¬ (a : ℕ) + 1 = (b : ℕ) by omega, hr]
        linarith [hexp]
      · have hfar : (b : ℕ) + 2 ≤ (a : ℕ) ∨ (a : ℕ) + 2 ≤ (b : ℕ) := Or.inl (by omega)
        have hr : reducedBurauColRow (n := m + 1) (-1 : ℤ) b a = 0 :=
          reducedBurauColRow_of_not_adjacent (-1 : ℤ) hfar
        simp [hab, hab', hadj, show ¬ (a : ℕ) + 1 = (b : ℕ) by omega, hr]
  · simp only [hbr, ↓reduceIte, add_zero]
    by_cases hab : a = b
    · subst hab; simp [hsign]
    · simp [hab, Ne.symm hab]

/-- Symmetric conjugation identity expressing `burauHalfTwistMatrix m r` in terms of
`(reducedBurauColMatrix (-1 : ℤ) r)ᵀ`. -/
theorem burauHalfTwistMatrix_eq_conj_reducedBurauColMatrix_transpose (m : ℕ) (r : Fin m) :
    burauHalfTwistMatrix m r =
      burauAltSignMatrix m *
        ((reducedBurauColMatrix (n := m + 1) (-1 : ℤ) r)ᵀ : Matrix (Fin m) (Fin m) ℤ) *
        burauAltSignMatrix m := by
  rw [← burauAltSignMatrix_mul_burauHalfTwistMatrix_mul m r]
  simp only [Matrix.mul_assoc, burauAltSignMatrix_mul_self, Matrix.mul_one]
  rw [← Matrix.mul_assoc, burauAltSignMatrix_mul_self, Matrix.one_mul]

/-- Every Gauss–Manin Dehn half-twist matrix has determinant `1`. -/
@[simp] theorem det_burauHalfTwistMatrix (m : ℕ) (r : Fin m) :
    (burauHalfTwistMatrix m r).det = 1 := by
  have hconj := congrArg Matrix.det
    (burauAltSignMatrix_mul_burauHalfTwistMatrix_mul m r)
  have hsq : (burauAltSignMatrix m).det * (burauAltSignMatrix m).det = 1 := by
    rw [← Matrix.det_mul, burauAltSignMatrix_mul_self, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_reducedBurauColMatrix] at hconj
  calc
    (burauHalfTwistMatrix m r).det
      = (burauAltSignMatrix m).det * (burauAltSignMatrix m).det *
          (burauHalfTwistMatrix m r).det := by rw [hsq, one_mul]
    _ = (burauAltSignMatrix m).det * (burauHalfTwistMatrix m r).det *
          (burauAltSignMatrix m).det := by ring
    _ = -(-1 : ℤ) := hconj
    _ = 1 := by decide

/-- At `t = -1 : ℤˣ`, every reduced Burau matrix has determinant `1`. -/
theorem det_coe_reducedBurauCol_neg_one (m : ℕ) (b : BraidGroup (m + 1)) :
    ((reducedBurauCol (m + 1) (-1 : ℤˣ) b).val : Matrix (Fin m) (Fin m) ℤ).det = 1 := by
  have hdet := congrArg (Units.val : ℤˣ → ℤ) (det_reducedBurauCol (-1 : ℤˣ) b)
  simpa using hdet

/-- The integral `t = -1` specialization of the reduced Burau representation into
`SL_m(ℤ)`. -/
def reducedBurauSL (m : ℕ) : BraidGroup (m + 1) →* Matrix.SpecialLinearGroup (Fin m) ℤ where
  toFun b := ⟨((reducedBurauCol (m + 1) (-1 : ℤˣ) b).val : Matrix (Fin m) (Fin m) ℤ),
    det_coe_reducedBurauCol_neg_one m b⟩
  map_one' := Subtype.ext (by
    change ((reducedBurauCol (m + 1) (-1 : ℤˣ) 1).val : Matrix (Fin m) (Fin m) ℤ) = 1
    rw [map_one]
    rfl)
  map_mul' b₁ b₂ := Subtype.ext (by
    change ((reducedBurauCol (m + 1) (-1 : ℤˣ) (b₁ * b₂)).val : Matrix (Fin m) (Fin m) ℤ) =
      ((reducedBurauCol (m + 1) (-1 : ℤˣ) b₁).val : Matrix (Fin m) (Fin m) ℤ) *
        ((reducedBurauCol (m + 1) (-1 : ℤˣ) b₂).val : Matrix (Fin m) (Fin m) ℤ)
    rw [map_mul]
    rfl)

/-- Defining equation for `reducedBurauSL`. -/
theorem reducedBurauSL_def (m : ℕ) (b : BraidGroup (m + 1)) :
    (reducedBurauSL m b : Matrix (Fin m) (Fin m) ℤ) =
      ((reducedBurauCol (m + 1) (-1 : ℤˣ) b).val : Matrix (Fin m) (Fin m) ℤ) :=
  (rfl)

/-- Coercion of `reducedBurauSL m b` to `Matrix (Fin m) (Fin m) ℤ`. -/
@[simp] theorem coe_reducedBurauSL (m : ℕ) (b : BraidGroup (m + 1)) :
    (reducedBurauSL m b : Matrix (Fin m) (Fin m) ℤ) =
      ((reducedBurauCol (m + 1) (-1 : ℤˣ) b).val : Matrix (Fin m) (Fin m) ℤ) :=
  (rfl)

/-- On an elementary crossing `sigma r`, `reducedBurauSL m` evaluates to
`reducedBurauColMatrix (-1 : ℤ) r`. -/
theorem coe_reducedBurauSL_sigma (m : ℕ) (r : Fin m) :
    (reducedBurauSL m (BraidGroup.sigma r) : Matrix (Fin m) (Fin m) ℤ) =
      (reducedBurauColMatrix (n := m + 1) (-1 : ℤ) r : Matrix (Fin m) (Fin m) ℤ) := by
  rw [coe_reducedBurauSL]
  exact coe_reducedBurauCol_sigma (n := m + 1) (-1 : ℤˣ) r

/-- On an elementary crossing `sigma r`, the transpose of `reducedBurauSL m (sigma r)` is
conjugate by `burauAltSignMatrix m` to `burauHalfTwistMatrix m r`. -/
theorem coe_reducedBurauSL_sigma_transpose (m : ℕ) (r : Fin m) :
    (reducedBurauSL m (BraidGroup.sigma r) : Matrix (Fin m) (Fin m) ℤ)ᵀ =
      burauAltSignMatrix m * burauHalfTwistMatrix m r * burauAltSignMatrix m := by
  rw [coe_reducedBurauSL_sigma, burauAltSignMatrix_mul_burauHalfTwistMatrix_mul]

/-- Reducing `reducedBurauSL m b` modulo `2` yields `reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ) b`. -/
theorem map_mod_two_coe_reducedBurauSL (m : ℕ) (b : BraidGroup (m + 1)) :
    (reducedBurauSL m b : Matrix (Fin m) (Fin m) ℤ).map (Int.castRingHom (ZMod 2)) =
      ((reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ) b).val : Matrix (Fin m) (Fin m) (ZMod 2)) := by
  rw [coe_reducedBurauSL]
  have hhom : (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 2))).comp
      (reducedBurauCol (m + 1) (-1 : ℤˣ)) = reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ) := by
    refine BraidGroup.hom_ext fun r ↦ Units.ext ?_
    change (reducedBurauCol (m + 1) (-1 : ℤˣ) (BraidGroup.sigma r)).val.map
        (Int.castRingHom (ZMod 2)) =
      (reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ) (BraidGroup.sigma r)).val
    rw [coe_reducedBurauCol_sigma, coe_reducedBurauCol_sigma]
    ext a c
    rw [Matrix.map_apply, reducedBurauColMatrix_apply, reducedBurauColMatrix_apply,
      map_sub, map_mul, Units.val_neg, Units.val_one]
    have hrow : Int.castRingHom (ZMod 2) (reducedBurauColRow (n := m + 1) (-1 : ℤ) r c) =
        reducedBurauColRow (n := m + 1) (1 : ZMod 2) r c := by
      rcases lt_trichotomy (r : ℕ) (c : ℕ) with hlt | heq | hgt
      · by_cases hadj : (r : ℕ) + 1 = (c : ℕ)
        · rw [reducedBurauColRow_of_succ (-1 : ℤ) hadj,
            reducedBurauColRow_of_succ (1 : ZMod 2) hadj]
          decide
        · have hfar : (r : ℕ) + 2 ≤ (c : ℕ) ∨ (c : ℕ) + 2 ≤ (r : ℕ) := Or.inl (by omega)
          rw [reducedBurauColRow_of_not_adjacent (-1 : ℤ) hfar,
            reducedBurauColRow_of_not_adjacent (1 : ZMod 2) hfar]
          decide
      · have hrc : r = c := Fin.ext heq
        subst hrc
        rw [reducedBurauColRow_self, reducedBurauColRow_self]
        decide
      · by_cases hadj : (c : ℕ) + 1 = (r : ℕ)
        · rw [reducedBurauColRow_of_succ_rev (-1 : ℤ) hadj,
            reducedBurauColRow_of_succ_rev (1 : ZMod 2) hadj]
          decide
        · have hfar : (r : ℕ) + 2 ≤ (c : ℕ) ∨ (c : ℕ) + 2 ≤ (r : ℕ) := Or.inr (by omega)
          rw [reducedBurauColRow_of_not_adjacent (-1 : ℤ) hfar,
            reducedBurauColRow_of_not_adjacent (1 : ZMod 2) hfar]
          decide
    rw [hrow]
    by_cases hac : a = c <;> by_cases har : a = r <;> simp [hac, har]
  exact congrArg (fun g : GL (Fin (m + 1 - 1)) (ZMod 2) ↦
      (g.val : Matrix (Fin m) (Fin m) (ZMod 2)))
    (DFunLike.congr_fun hhom b)

end IntegralSL

/-! ### 2. Modulo-2 Generating Family and Exact Decomposition Dichotomy -/

section ModTwoGenerators

/-- The `m + 1` canonical modulo-2 generating vectors `v_0, ..., v_m ∈ (Fin m → ZMod 2)`:
`v_0 = (1, 0, ..., 0)`, `v_r = e_{r-1} + e_r` (`1 ≤ r ≤ m - 1`), and `v_m = (0, ..., 0, 1)`. -/
def burauModTwoGen (m : ℕ) (r : Fin (m + 1)) : Fin m → ZMod 2 :=
  fun j ↦ (if (j : ℕ) = (r : ℕ) then 1 else 0) + (if (j : ℕ) + 1 = (r : ℕ) then 1 else 0)

/-- Defining equation for `burauModTwoGen`. -/
theorem burauModTwoGen_def (m : ℕ) (r : Fin (m + 1)) :
    burauModTwoGen m r =
      fun j : Fin m ↦ (if (j : ℕ) = (r : ℕ) then 1 else 0) +
        (if (j : ℕ) + 1 = (r : ℕ) then 1 else 0) :=
  (rfl)

/-- Coordinate evaluation of `burauModTwoGen m r`. -/
@[simp, grind =] theorem burauModTwoGen_apply (m : ℕ) (r : Fin (m + 1)) (j : Fin m) :
    burauModTwoGen m r j =
      (if (j : ℕ) = (r : ℕ) then 1 else 0) + (if (j : ℕ) + 1 = (r : ℕ) then 1 else 0) :=
  (rfl)

/-- The zeroth generator `v_0` has `1` in coordinate `0` and `0` elsewhere. -/
theorem burauModTwoGen_zero (m : ℕ) (j : Fin m) :
    burauModTwoGen m 0 j = if (j : ℕ) = 0 then 1 else 0 := by
  by_cases hj : (j : ℕ) = 0 <;> simp [burauModTwoGen_apply, hj]

/-- The last generator `v_m` has `1` in coordinate `m - 1` and `0` elsewhere. -/
theorem burauModTwoGen_last (m : ℕ) (j : Fin m) :
    burauModTwoGen m (Fin.last m) j = if (j : ℕ) + 1 = m then 1 else 0 := by
  simp [burauModTwoGen_apply, Nat.ne_of_lt j.isLt]

private lemma burauModTwoGen_ne_of_lt {m : ℕ} (hm : 2 ≤ m) {r₁ r₂ : Fin (m + 1)}
    (hlt : r₁ < r₂) : burauModTwoGen m r₁ ≠ burauModTwoGen m r₂ := by
  intro hr
  have hval : (r₁ : ℕ) < (r₂ : ℕ) := hlt
  by_cases hr₁ : (r₁ : ℕ) = 0
  · by_cases hr₂ : (r₂ : ℕ) = 1
    · have hc := congrFun hr ⟨1, hm⟩
      simp only [burauModTwoGen_apply] at hc
      rw [hr₁, hr₂] at hc
      norm_num at hc
    · have hc := congrFun hr ⟨0, by omega⟩
      simp only [burauModTwoGen_apply] at hc
      rw [hr₁] at hc
      have h0a : (0 : ℕ) ≠ (r₂ : ℕ) := by omega
      have h0b : (0 : ℕ) + 1 ≠ (r₂ : ℕ) := by omega
      simp [h0a, h0b] at hc
  · have hc := congrFun hr ⟨(r₁ : ℕ) - 1, by omega⟩
    simp only [burauModTwoGen_apply] at hc
    have h1a : (r₁ : ℕ) - 1 ≠ (r₁ : ℕ) := by omega
    have h1b : (r₁ : ℕ) - 1 + 1 = (r₁ : ℕ) := by omega
    have h2a : (r₁ : ℕ) - 1 ≠ (r₂ : ℕ) := by omega
    simp [h1a, h1b, h2a] at hc
    omega

/-- When `2 ≤ m`, the `m + 1` generators `v_0, ..., v_m` are pairwise distinct. -/
theorem burauModTwoGen_injective {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective (burauModTwoGen m) := by
  intro r₁ r₂ hr
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact absurd hr (burauModTwoGen_ne_of_lt hm hlt)
  · rfl
  · exact absurd hr.symm (burauModTwoGen_ne_of_lt hm hgt)

/-- The linear combination map `c ↦ ∑ r, c r • v_r` from `Fin (m + 1) → ZMod 2` to
`Fin m → ZMod 2`. -/
def burauModTwoSumMap (m : ℕ) : (Fin (m + 1) → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun c := ∑ r : Fin (m + 1), c r • burauModTwoGen m r
  map_add' c₁ c₂ := by
    simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

/-- Defining equation for `burauModTwoSumMap`. -/
theorem burauModTwoSumMap_def (m : ℕ) (c : Fin (m + 1) → ZMod 2) :
    burauModTwoSumMap m c = ∑ r : Fin (m + 1), c r • burauModTwoGen m r :=
  (rfl)

/-- Evaluation of `burauModTwoSumMap m` on `c`. -/
@[simp] theorem burauModTwoSumMap_apply (m : ℕ) (c : Fin (m + 1) → ZMod 2) :
    burauModTwoSumMap m c = ∑ r : Fin (m + 1), c r • burauModTwoGen m r :=
  (rfl)

/-- Coordinatewise, `burauModTwoSumMap m c` evaluates to `c j.castSucc + c j.succ`. -/
theorem burauModTwoSumMap_apply_coord (m : ℕ) (c : Fin (m + 1) → ZMod 2) (j : Fin m) :
    burauModTwoSumMap m c j = c j.castSucc + c j.succ := by
  rw [burauModTwoSumMap_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, burauModTwoGen_apply, mul_add, mul_ite, mul_one,
    mul_zero, Finset.sum_add_distrib]
  have h1 : (∑ r : Fin (m + 1), if (j : ℕ) = (r : ℕ) then c r else 0) = c j.castSucc := by
    have heq (r : Fin (m + 1)) : ((j : ℕ) = (r : ℕ)) ↔ r = j.castSucc := by
      rw [Fin.ext_iff, Fin.val_castSucc, eq_comm]
    simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : (∑ r : Fin (m + 1), if (j : ℕ) + 1 = (r : ℕ) then c r else 0) = c j.succ := by
    have heq (r : Fin (m + 1)) : ((j : ℕ) + 1 = (r : ℕ)) ↔ r = j.succ := by
      rw [Fin.ext_iff, Fin.val_succ, eq_comm]
    simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [h1, h2]

/-- Applying `burauModTwoSumMap m` to the indicator of a finset `S` yields `∑ r ∈ S, v_r`. -/
theorem burauModTwoSumMap_indicator (m : ℕ) (S : Finset (Fin (m + 1))) :
    burauModTwoSumMap m (fun r ↦ if r ∈ S then 1 else 0) = ∑ r ∈ S, burauModTwoGen m r := by
  simp only [burauModTwoSumMap_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_mem,
    Finset.univ_inter]

/-- The sum of all `m + 1` generators `v_0, ..., v_m` vanishes in `Fin m → ZMod 2`. -/
@[simp] theorem sum_burauModTwoGen (m : ℕ) :
    ∑ r : Fin (m + 1), burauModTwoGen m r = 0 := by
  funext j
  rw [Finset.sum_apply, Pi.zero_apply]
  have h := burauModTwoSumMap_apply_coord m (fun _ ↦ 1) j
  simp only [burauModTwoSumMap_apply, one_smul, Finset.sum_apply] at h
  rw [h]
  decide

/-- Explicit prefix-sum right inverse to `burauModTwoSumMap m`: entry `r` is
`∑ j < r, v j` in `ZMod 2`. -/
def burauModTwoPrefixVec (m : ℕ) (v : Fin m → ZMod 2) : Fin (m + 1) → ZMod 2 :=
  fun r ↦ ∑ j : Fin m, if (j : ℕ) < (r : ℕ) then v j else 0

/-- Defining equation for `burauModTwoPrefixVec`. -/
theorem burauModTwoPrefixVec_def (m : ℕ) (v : Fin m → ZMod 2) :
    burauModTwoPrefixVec m v =
      fun r : Fin (m + 1) ↦ ∑ j : Fin m, if (j : ℕ) < (r : ℕ) then v j else 0 :=
  (rfl)

/-- Entrywise evaluation of `burauModTwoPrefixVec`. -/
@[simp, grind =] theorem burauModTwoPrefixVec_apply (m : ℕ) (v : Fin m → ZMod 2)
    (r : Fin (m + 1)) :
    burauModTwoPrefixVec m v r = ∑ j : Fin m, if (j : ℕ) < (r : ℕ) then v j else 0 :=
  (rfl)

/-- At `r = 0`, the prefix sum `burauModTwoPrefixVec m v 0` is `0`. -/
theorem burauModTwoPrefixVec_zero (m : ℕ) (v : Fin m → ZMod 2) :
    burauModTwoPrefixVec m v 0 = 0 := by
  simp [burauModTwoPrefixVec_apply]

/-- Recurrence step for the prefix sum: `p(j + 1) = p(j) + v(j)` in `ZMod 2`. -/
theorem burauModTwoPrefixVec_succ (m : ℕ) (v : Fin m → ZMod 2) (j : Fin m) :
    burauModTwoPrefixVec m v j.succ = burauModTwoPrefixVec m v j.castSucc + v j := by
  simp only [burauModTwoPrefixVec_apply, Fin.val_succ, Fin.val_castSucc]
  have hsplit (k : Fin m) :
      (if (k : ℕ) < (j : ℕ) + 1 then v k else 0) =
        (if (k : ℕ) < (j : ℕ) then v k else 0) + (if k = j then v k else 0) := by
    by_cases hk1 : (k : ℕ) < (j : ℕ)
    · have hne : k ≠ j := Fin.ne_of_lt hk1
      simp [hk1, Nat.lt_succ_of_lt hk1, hne]
    · by_cases hk2 : k = j
      · subst hk2; simp
      · have hnot : ¬ (k : ℕ) < (j : ℕ) + 1 := fun hlt ↦ hk2 (Fin.ext (by omega))
        simp [hk1, hk2, hnot]
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp

/-- `burauModTwoPrefixVec m` is a right inverse to `burauModTwoSumMap m`. -/
theorem burauModTwoSumMap_prefixVec (m : ℕ) (v : Fin m → ZMod 2) :
    burauModTwoSumMap m (burauModTwoPrefixVec m v) = v := by
  funext j
  rw [burauModTwoSumMap_apply_coord, burauModTwoPrefixVec_succ, ← add_assoc,
    CharTwo.add_self_eq_zero, zero_add]

/-- `burauModTwoSumMap m` is surjective for every `m : ℕ`. -/
theorem burauModTwoSumMap_surjective (m : ℕ) :
    Function.Surjective (burauModTwoSumMap m) :=
  fun v ↦ ⟨burauModTwoPrefixVec m v, burauModTwoSumMap_prefixVec m v⟩

/-- The canonical support `S_0(v) ⊆ Fin (m + 1)` of `v` defined as the support of the prefix-sum
vector `burauModTwoPrefixVec m v`. -/
def burauModTwoCanonSupp {m : ℕ} (v : Fin m → ZMod 2) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun r ↦ burauModTwoPrefixVec m v r = 1

/-- Defining equation for `burauModTwoCanonSupp`. -/
theorem burauModTwoCanonSupp_def {m : ℕ} (v : Fin m → ZMod 2) :
    burauModTwoCanonSupp v = Finset.univ.filter fun r ↦ burauModTwoPrefixVec m v r = 1 :=
  (rfl)

/-- Membership criterion for `burauModTwoCanonSupp`. -/
@[simp] theorem mem_burauModTwoCanonSupp_iff {m : ℕ} (v : Fin m → ZMod 2) (r : Fin (m + 1)) :
    r ∈ burauModTwoCanonSupp v ↔ burauModTwoPrefixVec m v r = 1 := by
  simp [burauModTwoCanonSupp_def]

/-- The canonical support of `0` is `∅`. -/
@[simp] theorem burauModTwoCanonSupp_zero (m : ℕ) :
    burauModTwoCanonSupp (0 : Fin m → ZMod 2) = ∅ := by
  ext r
  simp [burauModTwoPrefixVec_apply]

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Summing `v_r` over `burauModTwoCanonSupp v` reconstructs `v`. -/
@[simp] theorem sum_burauModTwoCanonSupp {m : ℕ} (v : Fin m → ZMod 2) :
    ∑ r ∈ burauModTwoCanonSupp v, burauModTwoGen m r = v := by
  rw [← burauModTwoSumMap_indicator]
  refine (congrArg (burauModTwoSumMap m) ?_).trans (burauModTwoSumMap_prefixVec m v)
  funext r
  by_cases hr : burauModTwoPrefixVec m v r = 1
  · simp only [mem_burauModTwoCanonSupp_iff, hr, ite_true]
  · have hr0 : burauModTwoPrefixVec m v r = 0 :=
      (zmod_two_eq_zero_or_one _).resolve_right hr
    simp only [mem_burauModTwoCanonSupp_iff, hr0, zero_ne_one, ite_false]

/-- Summing `v_r` over `(burauModTwoCanonSupp v)ᶜ` also reconstructs `v`. -/
theorem sum_compl_burauModTwoCanonSupp {m : ℕ} (v : Fin m → ZMod 2) :
    ∑ r ∈ (burauModTwoCanonSupp v)ᶜ, burauModTwoGen m r = v := by
  have hsum := Finset.sum_add_sum_compl (burauModTwoCanonSupp v) (burauModTwoGen m)
  rw [sum_burauModTwoCanonSupp, sum_burauModTwoGen] at hsum
  funext j
  have hj := congrFun hsum j
  rw [Pi.add_apply, Pi.zero_apply] at hj
  exact CharTwo.add_eq_zero.mp ((add_comm _ _).trans hj)

/-- The kernel of `burauModTwoSumMap m` consists solely of the zero vector and the all-ones
vector `fun _ ↦ 1`. -/
theorem mem_ker_burauModTwoSumMap_iff (m : ℕ) (c : Fin (m + 1) → ZMod 2) :
    c ∈ LinearMap.ker (burauModTwoSumMap m) ↔ c = 0 ∨ c = fun _ ↦ 1 := by
  rw [LinearMap.mem_ker]
  refine ⟨fun hc ↦ ?_, ?_⟩
  · have hconst : ∀ k : ℕ, ∀ hk : k < m + 1, c ⟨k, hk⟩ = c 0 := by
      intro k
      induction k with
      | zero => intro hk; rfl
      | succ k ih =>
        intro hk
        have hj := congrFun hc ⟨k, by omega⟩
        rw [burauModTwoSumMap_apply_coord, Pi.zero_apply] at hj
        have hstep : c ⟨k + 1, hk⟩ = c ⟨k, by omega⟩ :=
          CharTwo.add_eq_zero.mp ((add_comm _ _).trans hj)
        exact hstep.trans (ih (by omega))
    rcases zmod_two_eq_zero_or_one (c 0) with h0 | h1
    · left; funext r; exact (hconst r.1 r.2).trans h0
    · right; funext r; exact (hconst r.1 r.2).trans h1
  · rintro (rfl | rfl)
    · simp
    · funext j
      rw [burauModTwoSumMap_apply_coord, Pi.zero_apply]
      exact show (1 + 1 : ZMod 2) = 0 by decide

/-- `LinearMap.ker (burauModTwoSumMap m) = Submodule.span (ZMod 2) {fun _ ↦ 1}`. -/
theorem ker_burauModTwoSumMap_eq_span (m : ℕ) :
    LinearMap.ker (burauModTwoSumMap m) = Submodule.span (ZMod 2) {fun _ ↦ 1} := by
  ext c
  rw [mem_ker_burauModTwoSumMap_iff, Submodule.mem_span_singleton]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  · rintro ⟨a, rfl⟩
    rcases zmod_two_eq_zero_or_one a with rfl | rfl
    · left; simp
    · right; simp

/-- **Exact Decomposition Dichotomy**: a subset `S ⊆ Fin (m + 1)` sums to `v` if and only if
`S = burauModTwoCanonSupp v` or `S = (burauModTwoCanonSupp v)ᶜ`. -/
theorem sum_burauModTwoGen_eq_iff {m : ℕ} (S : Finset (Fin (m + 1))) (v : Fin m → ZMod 2) :
    ∑ r ∈ S, burauModTwoGen m r = v ↔
      S = burauModTwoCanonSupp v ∨ S = (burauModTwoCanonSupp v)ᶜ := by
  let χ : Fin (m + 1) → ZMod 2 := fun r ↦ if r ∈ S then 1 else 0
  have hker : χ - burauModTwoPrefixVec m v ∈ LinearMap.ker (burauModTwoSumMap m) ↔
      ∑ r ∈ S, burauModTwoGen m r = v := by
    rw [LinearMap.mem_ker, map_sub, burauModTwoSumMap_indicator, burauModTwoSumMap_prefixVec,
      sub_eq_zero]
  rw [← hker, mem_ker_burauModTwoSumMap_iff]
  constructor
  · rintro (h0 | h1)
    · left; ext r
      have hr := congrFun h0 r
      simp only [χ, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hr
      rw [mem_burauModTwoCanonSupp_iff, ← hr]
      by_cases hrS : r ∈ S <;> simp [hrS]
    · right; ext r
      have hr := congrFun h1 r
      simp only [χ, Pi.sub_apply] at hr
      rw [Finset.mem_compl, mem_burauModTwoCanonSupp_iff]
      rcases zmod_two_eq_zero_or_one (burauModTwoPrefixVec m v r) with hp | hp <;>
        by_cases hrS : r ∈ S <;> simp_all
  · rintro (rfl | rfl)
    · left; funext r
      simp only [χ, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
      by_cases hr : r ∈ burauModTwoCanonSupp v
      · simp only [hr, ite_true]
        exact (mem_burauModTwoCanonSupp_iff v r).mp hr |>.symm
      · simp only [hr, ite_false]
        exact (zmod_two_eq_zero_or_one _).resolve_right
          (mt (mem_burauModTwoCanonSupp_iff v r).mpr hr) |>.symm
    · right; funext r
      simp only [χ, Pi.sub_apply, Finset.mem_compl]
      by_cases hr : r ∈ burauModTwoCanonSupp v
      · simp only [hr, not_true_eq_false, ite_false,
          (mem_burauModTwoCanonSupp_iff v r).mp hr, zero_sub]
        decide
      · simp only [hr, not_false_eq_true, ite_true]
        have hr0 : burauModTwoPrefixVec m v r = 0 :=
          (zmod_two_eq_zero_or_one _).resolve_right
            (mt (mem_burauModTwoCanonSupp_iff v r).mpr hr)
        rw [hr0, sub_zero]

/-- `burauModTwoCanonSupp v` and its complement are always distinct (since `m + 1 ≥ 1`). -/
theorem burauModTwoCanonSupp_ne_compl {m : ℕ} (v : Fin m → ZMod 2) :
    burauModTwoCanonSupp v ≠ (burauModTwoCanonSupp v)ᶜ := by
  intro h
  have h0 : (0 : Fin (m + 1)) ∈ burauModTwoCanonSupp v ↔
      (0 : Fin (m + 1)) ∈ (burauModTwoCanonSupp v)ᶜ := by
    conv_lhs => rw [h]
  simp at h0

end ModTwoGenerators

/-! ### 3. Braid Action on `v_r` and Symmetric-Group Isomorphism (Remark 6.5) -/

section ModTwoAction

/-- On an elementary crossing `σ_r`, right multiplication by the mod-2 reduced Burau matrix
acts on the generating family `burauModTwoGen m` as the adjacent transposition
`Equiv.swap r.castSucc r.succ`. -/
theorem burauModTwoGen_vecMul_sigma (m : ℕ) (r : Fin m) (j : Fin (m + 1)) :
    burauModTwoGen m j ᵥ*
        ((reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ) (BraidGroup.sigma r)).val :
          Matrix (Fin m) (Fin m) (ZMod 2)) =
      burauModTwoGen m (Equiv.swap r.castSucc r.succ j) := by
  rw [coe_reducedBurauCol_sigma, reducedBurauColMatrix_def, Units.val_one, Matrix.vecMul_sub,
    Matrix.vecMul_one, vecMul_vecMulVec, dotProduct_single_one]
  funext b
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, CharTwo.sub_eq_add]
  have hrow : reducedBurauColRow (n := m + 1) (1 : ZMod 2) r b =
      if (r : ℕ) + 1 = (b : ℕ) ∨ (b : ℕ) + 1 = (r : ℕ) then 1 else 0 := by
    rcases lt_trichotomy (r : ℕ) (b : ℕ) with hlt | heq | hgt
    · by_cases hadj : (r : ℕ) + 1 = (b : ℕ)
      · rw [reducedBurauColRow_of_succ (1 : ZMod 2) hadj]
        simp [hadj]
      · have hfar : (r : ℕ) + 2 ≤ (b : ℕ) ∨ (b : ℕ) + 2 ≤ (r : ℕ) := Or.inl (by omega)
        rw [reducedBurauColRow_of_not_adjacent (1 : ZMod 2) hfar]
        split_ifs with h
        · rcases h with h | h <;> omega
        · rfl
    · have hrb : r = b := Fin.ext heq
      subst hrb
      rw [reducedBurauColRow_self]
      split_ifs with h
      · rcases h with h | h <;> omega
      · decide
    · by_cases hadj : (b : ℕ) + 1 = (r : ℕ)
      · rw [reducedBurauColRow_of_succ_rev (1 : ZMod 2) hadj]
        simp [hadj]
      · have hfar : (r : ℕ) + 2 ≤ (b : ℕ) ∨ (b : ℕ) + 2 ≤ (r : ℕ) := Or.inr (by omega)
        rw [reducedBurauColRow_of_not_adjacent (1 : ZMod 2) hfar]
        split_ifs with h
        · rcases h with h | h <;> omega
        · rfl
  rw [hrow]
  by_cases hj1 : j = r.castSucc
  · subst hj1
    rw [Equiv.swap_apply_left]
    simp only [burauModTwoGen_apply, Fin.val_castSucc, Fin.val_succ,
      show ¬ (r : ℕ) + 1 = (r : ℕ) by omega, ↓reduceIte, add_zero, one_mul]
    by_cases h1 : (r : ℕ) + 1 = (b : ℕ)
    · have h2 : (b : ℕ) ≠ (r : ℕ) := by omega
      have h3 : (b : ℕ) + 1 ≠ (r : ℕ) := by omega
      simp [h1, h2, h3]
    · by_cases h2 : (b : ℕ) + 1 = (r : ℕ)
      · simp [h1, h2, show (b : ℕ) ≠ (r : ℕ) by omega, show (b : ℕ) ≠ (r : ℕ) + 1 by omega,
          CharTwo.add_self_eq_zero]
      · by_cases h3 : (b : ℕ) = (r : ℕ)
        · simp [h3]
        · simp [h1, h2, h3, show (b : ℕ) ≠ (r : ℕ) + 1 by omega]
  · by_cases hj2 : j = r.succ
    · subst hj2
      rw [Equiv.swap_apply_right]
      simp only [burauModTwoGen_apply, Fin.val_succ, Fin.val_castSucc,
        show ¬ (r : ℕ) = (r : ℕ) + 1 by omega, ↓reduceIte, zero_add, one_mul]
      by_cases h1 : (r : ℕ) + 1 = (b : ℕ)
      · simp [h1, show (b : ℕ) ≠ (r : ℕ) by omega, show (b : ℕ) + 1 ≠ (r : ℕ) by omega,
          CharTwo.add_self_eq_zero]
      · by_cases h2 : (b : ℕ) + 1 = (r : ℕ)
        · simp [h1, h2, show (b : ℕ) ≠ (r : ℕ) by omega, show (b : ℕ) ≠ (r : ℕ) + 1 by omega]
        · by_cases h3 : (b : ℕ) = (r : ℕ)
          · simp [h3]
          · simp [h1, h2, h3, show (b : ℕ) ≠ (r : ℕ) + 1 by omega]
    · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
      have hne1 : (r : ℕ) ≠ (j : ℕ) := fun h ↦ hj1 (Fin.ext (by simpa using h.symm))
      have hne2 : (r : ℕ) + 1 ≠ (j : ℕ) := fun h ↦ hj2 (Fin.ext (by simpa using h.symm))
      simp [burauModTwoGen_apply, hne1, hne2]

/-- For every braid `b : BraidGroup (m + 1)` and index `j : Fin (m + 1)`, the modulo-2 reduced
Burau matrix permutes the generators `burauModTwoGen m` via `(BraidGroup.permHom (m + 1) b)⁻¹`. -/
theorem burauModTwoGen_vecMul (m : ℕ) (b : BraidGroup (m + 1)) (j : Fin (m + 1)) :
    burauModTwoGen m j ᵥ*
        ((reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ) b).val : Matrix (Fin m) (Fin m) (ZMod 2)) =
      burauModTwoGen m ((BraidGroup.permHom (m + 1) b)⁻¹ j) := by
  revert j
  induction b using BraidGroup.sigma_induction_on with
  | sigma r =>
    intro j
    rw [BraidGroup.permHom_sigma, BraidGroup.transposition_eq_swap_castSucc_succ, Equiv.swap_inv]
    exact burauModTwoGen_vecMul_sigma m r j
  | one =>
    intro j
    simp only [map_one, Units.val_one, Matrix.vecMul_one, inv_one, Equiv.Perm.one_apply]
  | mul x y ihx ihy =>
    intro j
    rw [map_mul, Units.val_mul, ← Matrix.vecMul_vecMul, ihx j, ihy, map_mul, _root_.mul_inv_rev,
      Equiv.Perm.mul_apply]
  | inv x ihx =>
    intro j
    have hinv_mat : ((reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ) x).val :
          Matrix (Fin m) (Fin m) (ZMod 2)) *
        ((reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ) x⁻¹).val :
          Matrix (Fin m) (Fin m) (ZMod 2)) = 1 := by
      have hx : reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ) x *
          reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ) x⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel, map_one]
      exact congrArg (fun g : GL (Fin (m + 1 - 1)) (ZMod 2) ↦
        (g.val : Matrix (Fin m) (Fin m) (ZMod 2))) hx
    have hmul : (burauModTwoGen m (BraidGroup.permHom (m + 1) x j) ᵥ*
        ((reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ) x).val : Matrix (Fin m) (Fin m) (ZMod 2))) ᵥ*
        ((reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ) x⁻¹).val : Matrix (Fin m) (Fin m) (ZMod 2)) =
        burauModTwoGen m (BraidGroup.permHom (m + 1) x j) := by
      rw [Matrix.vecMul_vecMul, hinv_mat, Matrix.vecMul_one]
    have hx := ihx (BraidGroup.permHom (m + 1) x j)
    rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at hx
    rw [hx] at hmul
    simpa [map_inv] using hmul

/-- Action of a braid on a sum `∑ r ∈ S, v_r` of modulo-2 generators. -/
theorem sum_burauModTwoGen_vecMul (m : ℕ) (S : Finset (Fin (m + 1))) (b : BraidGroup (m + 1)) :
    (∑ r ∈ S, burauModTwoGen m r) ᵥ*
        ((reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ) b).val : Matrix (Fin m) (Fin m) (ZMod 2)) =
      ∑ r ∈ S.image ((BraidGroup.permHom (m + 1) b)⁻¹ : Equiv.Perm (Fin (m + 1))),
        burauModTwoGen m r := by
  rw [Matrix.sum_vecMul]
  simp_rw [burauModTwoGen_vecMul]
  rw [Finset.sum_image (fun x _ y _ h ↦ Equiv.injective _ h)]

/-- Every pure braid acts trivially on the modulo-2 reduced Burau module. -/
theorem pureSubgroup_le_ker_reducedBurauCol_mod_two (m : ℕ) :
    BraidGroup.pureSubgroup (m + 1) ≤ (reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ)).ker := by
  intro b hb
  rw [BraidGroup.mem_pureSubgroup] at hb
  rw [MonoidHom.mem_ker]
  apply Units.ext
  rw [Units.val_one]
  have hgen : ∀ j : Fin (m + 1),
      burauModTwoGen m j ᵥ*
          ((reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ) b).val : Matrix (Fin m) (Fin m) (ZMod 2)) =
        burauModTwoGen m j := fun j ↦ by
    rw [burauModTwoGen_vecMul, hb, inv_one, Equiv.Perm.one_apply]
  have hvec : ∀ v : Fin m → ZMod 2,
      v ᵥ* ((reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ) b).val :
          Matrix (Fin m) (Fin m) (ZMod 2)) = v := by
    intro v
    obtain ⟨c, rfl⟩ := burauModTwoSumMap_surjective m v
    rw [burauModTwoSumMap_apply, Matrix.sum_vecMul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_vecMul, hgen j]
  ext i j
  have hv := congrFun (hvec (Pi.single i 1)) j
  rw [Matrix.vecMul, dotProduct] at hv
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hv
  simpa [Matrix.one_apply, eq_comm] using hv

/-- For `2 ≤ m`, the kernel of `reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ)` is precisely the pure
braid subgroup `BraidGroup.pureSubgroup (m + 1)`. -/
theorem ker_reducedBurauCol_mod_two_eq_pureSubgroup {m : ℕ} (hm : 2 ≤ m) :
    (reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ)).ker = BraidGroup.pureSubgroup (m + 1) := by
  refine le_antisymm ?_ (pureSubgroup_le_ker_reducedBurauCol_mod_two m)
  intro b hb
  rw [MonoidHom.mem_ker] at hb
  rw [BraidGroup.mem_pureSubgroup]
  have hinv : (BraidGroup.permHom (m + 1) b)⁻¹ = 1 := by
    refine Equiv.ext fun j ↦ ?_
    have hj := burauModTwoGen_vecMul m b j
    rw [hb, Units.val_one, Matrix.vecMul_one] at hj
    exact (burauModTwoGen_injective hm hj.symm).trans (Equiv.Perm.one_apply j).symm
  exact inv_eq_one.mp hinv

/-- **Symmetric-group isomorphism**: for `2 ≤ m`, the image of the modulo-2 reduced Burau
representation `(reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ)).range` in `GL (Fin m) (ZMod 2)` is
isomorphic to the symmetric group `Equiv.Perm (Fin (m + 1))`. -/
noncomputable def burauModTwoSymEquiv (m : ℕ) (hm : 2 ≤ m) :
    (reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ)).range ≃* Equiv.Perm (Fin (m + 1)) :=
  ((QuotientGroup.quotientKerEquivRange
      (reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ))).symm.trans
    (QuotientGroup.quotientMulEquivOfEq
      ((ker_reducedBurauCol_mod_two_eq_pureSubgroup hm).trans
        (Subgroup.ext fun _ ↦ BraidGroup.mem_pureSubgroup)))).trans
    (QuotientGroup.quotientKerEquivOfSurjective (BraidGroup.permHom (m + 1))
      (BraidGroup.permHom_surjective (m + 1)))

/-- Forward evaluation of `burauModTwoSymEquiv` on a reduced Burau image element. -/
theorem burauModTwoSymEquiv_apply_reducedBurauCol (m : ℕ) (hm : 2 ≤ m)
    (b : BraidGroup (m + 1)) :
    burauModTwoSymEquiv m hm
        ⟨reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ) b, ⟨b, rfl⟩⟩ =
      BraidGroup.permHom (m + 1) b := by
  let ρ := reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ)
  have h1 : (QuotientGroup.quotientKerEquivRange ρ).symm
      ⟨ρ b, ⟨b, rfl⟩⟩ = QuotientGroup.mk b := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  simp only [burauModTwoSymEquiv, MulEquiv.trans_apply]
  rw [h1]
  rfl

/-- Inverse evaluation of `burauModTwoSymEquiv` on a braid strand permutation. -/
theorem burauModTwoSymEquiv_symm_permHom (m : ℕ) (hm : 2 ≤ m)
    (b : BraidGroup (m + 1)) :
    (burauModTwoSymEquiv m hm).symm (BraidGroup.permHom (m + 1) b) =
      ⟨reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ) b, ⟨b, rfl⟩⟩ := by
  rw [MulEquiv.symm_apply_eq, burauModTwoSymEquiv_apply_reducedBurauCol]

/-- Characterization of `burauModTwoSymEquiv` via its permutation action on `burauModTwoGen m`. -/
theorem burauModTwoGen_vecMul_burauModTwoSymEquiv (m : ℕ) (hm : 2 ≤ m)
    (g : (reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ)).range) (j : Fin (m + 1)) :
    burauModTwoGen m j ᵥ* (g.1.val : Matrix (Fin m) (Fin m) (ZMod 2)) =
      burauModTwoGen m ((burauModTwoSymEquiv m hm g)⁻¹ j) := by
  rcases g with ⟨A, b, rfl⟩
  rw [burauModTwoSymEquiv_apply_reducedBurauCol]
  exact burauModTwoGen_vecMul m b j

/-- Every modulo-2 reduced Burau matrix has determinant `1` (so the image lies in `SL_m(ℤ/2ℤ)`). -/
theorem det_coe_reducedBurauCol_mod_two (m : ℕ) (b : BraidGroup (m + 1)) :
    ((reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ) b).val :
      Matrix (Fin m) (Fin m) (ZMod 2)).det = 1 := by
  have hdet := congrArg (Units.val : (ZMod 2)ˣ → ZMod 2)
    (det_reducedBurauCol (1 : (ZMod 2)ˣ) b)
  have hunit : (-1 : (ZMod 2)ˣ) = 1 := Subsingleton.elim _ _
  simpa [hunit] using hdet

/-- For `2 ≤ m`, the image of `reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ)` has cardinality
`(m + 1)!`. -/
theorem card_range_reducedBurauCol_mod_two {m : ℕ} (hm : 2 ≤ m) :
    Nat.card (reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ)).range = (m + 1).factorial := by
  rw [Nat.card_congr (burauModTwoSymEquiv m hm).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

/-- Sharpness witness for `m = 1`: `GL (Fin 1) (ZMod 2)` is trivial, so the `m = 1` modulo-2
reduced Burau image is not isomorphic to `Equiv.Perm (Fin 2)`. -/
theorem not_nonempty_range_reducedBurauCol_two_mulEquiv_perm :
    ¬ Nonempty ((reducedBurauCol 2 (1 : (ZMod 2)ˣ)).range ≃* Equiv.Perm (Fin 2)) := by
  rintro ⟨e⟩
  have hsub : Subsingleton (GL (Fin 1) (ZMod 2)) := ⟨fun A B ↦ by
    apply Units.ext; ext i j
    fin_cases i; fin_cases j
    have hA : (A : Matrix (Fin 1) (Fin 1) (ZMod 2)).det = 1 :=
      congrArg (Units.val : (ZMod 2)ˣ → ZMod 2)
        (Subsingleton.elim (Matrix.GeneralLinearGroup.det A) 1)
    have hB : (B : Matrix (Fin 1) (Fin 1) (ZMod 2)).det = 1 :=
      congrArg (Units.val : (ZMod 2)ˣ → ZMod 2)
        (Subsingleton.elim (Matrix.GeneralLinearGroup.det B) 1)
    simp only [Matrix.det_fin_one] at hA hB
    exact hA.trans hB.symm⟩
  have hswap : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by
    intro h
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h
    simp at h0
  exact hswap (by
    have hsubR : Subsingleton (reducedBurauCol 2 (1 : (ZMod 2)ˣ)).range := ⟨fun a b ↦
      Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    have h1 : e.symm (Equiv.swap 0 1) = e.symm 1 := Subsingleton.elim _ _
    exact e.symm.injective h1)

end ModTwoAction

/-! ### 4. Complete Modulo-2 Orbit Invariant -/

section OrbitInvariant

/-- The complete braid-orbit invariant of `v : Fin m → ZMod 2`: the minimum of `|S|` and
`m + 1 - |S|` for `S = burauModTwoCanonSupp v`, i.e., the shortest decomposition length of `v` into
the generating set `{v_0, ..., v_m}`. -/
def burauModTwoOrbitInvariant {m : ℕ} (v : Fin m → ZMod 2) : ℕ :=
  min (burauModTwoCanonSupp v).card (m + 1 - (burauModTwoCanonSupp v).card)

/-- Defining equation for `burauModTwoOrbitInvariant`. -/
theorem burauModTwoOrbitInvariant_def {m : ℕ} (v : Fin m → ZMod 2) :
    burauModTwoOrbitInvariant v =
      min (burauModTwoCanonSupp v).card (m + 1 - (burauModTwoCanonSupp v).card) :=
  (rfl)

/-- For any subset `S` with `∑ r ∈ S, v_r = v`, `burauModTwoOrbitInvariant v` equals
`min S.card (m + 1 - S.card)`. -/
theorem burauModTwoOrbitInvariant_eq_min_of_sum_eq {m : ℕ} {S : Finset (Fin (m + 1))}
    {v : Fin m → ZMod 2} (hS : ∑ r ∈ S, burauModTwoGen m r = v) :
    burauModTwoOrbitInvariant v = min S.card (m + 1 - S.card) := by
  rw [burauModTwoOrbitInvariant_def]
  rcases (sum_burauModTwoGen_eq_iff S v).mp hS with rfl | rfl
  · rfl
  · rw [Finset.card_compl, Fintype.card_fin]
    have hle : (burauModTwoCanonSupp v).card ≤ m + 1 := by
      simpa using Finset.card_le_univ (burauModTwoCanonSupp v)
    rw [Nat.sub_sub_self hle, min_comm]

/-- `burauModTwoOrbitInvariant v` is the minimum cardinality of a subset `S ⊆ Fin (m + 1)`
summing to `v`. -/
theorem burauModTwoOrbitInvariant_eq_sInf {m : ℕ} (v : Fin m → ZMod 2) :
    burauModTwoOrbitInvariant v =
      sInf {k : ℕ | ∃ S : Finset (Fin (m + 1)), ∑ r ∈ S, burauModTwoGen m r = v ∧ S.card = k} := by
  let K : Set ℕ :=
    {k : ℕ | ∃ S : Finset (Fin (m + 1)), ∑ r ∈ S, burauModTwoGen m r = v ∧ S.card = k}
  have hmem₁ : (burauModTwoCanonSupp v).card ∈ K :=
    ⟨burauModTwoCanonSupp v, sum_burauModTwoCanonSupp v, rfl⟩
  have hmem₂ : m + 1 - (burauModTwoCanonSupp v).card ∈ K :=
    ⟨(burauModTwoCanonSupp v)ᶜ, sum_compl_burauModTwoCanonSupp v,
      by rw [Finset.card_compl, Fintype.card_fin]⟩
  have hle : burauModTwoOrbitInvariant v ≤ sInf K := by
    refine le_csInf ⟨_, hmem₁⟩ ?_
    rintro k ⟨S, hS, rfl⟩
    rw [burauModTwoOrbitInvariant_eq_min_of_sum_eq hS]
    exact min_le_left _ _
  have hge : sInf K ≤ burauModTwoOrbitInvariant v := by
    rw [burauModTwoOrbitInvariant_def]
    exact le_min (Nat.sInf_le hmem₁) (Nat.sInf_le hmem₂)
  exact le_antisymm hle hge

/-- Upper bound `burauModTwoOrbitInvariant v ≤ (m + 1) / 2`. -/
theorem burauModTwoOrbitInvariant_le (m : ℕ) (v : Fin m → ZMod 2) :
    burauModTwoOrbitInvariant v ≤ (m + 1) / 2 := by
  rw [burauModTwoOrbitInvariant_def]
  have hcard : (burauModTwoCanonSupp v).card ≤ m + 1 := by
    simpa using Finset.card_le_univ (burauModTwoCanonSupp v)
  omega

/-- The invariant of `0` is `0`. -/
@[simp] theorem burauModTwoOrbitInvariant_zero (m : ℕ) :
    burauModTwoOrbitInvariant (0 : Fin m → ZMod 2) = 0 := by
  simp [burauModTwoOrbitInvariant_def]

/-- `burauModTwoOrbitInvariant v = 0` if and only if `v = 0`. -/
@[simp] theorem burauModTwoOrbitInvariant_eq_zero_iff {m : ℕ} (v : Fin m → ZMod 2) :
    burauModTwoOrbitInvariant v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  rw [burauModTwoOrbitInvariant_def, min_eq_iff] at h
  rcases h with ⟨hc, _⟩ | ⟨hc, _⟩
  · rw [Finset.card_eq_zero] at hc
    rw [← sum_burauModTwoCanonSupp v, hc, Finset.sum_empty]
  · have hle : (burauModTwoCanonSupp v).card ≤ m + 1 := by
      simpa using Finset.card_le_univ (burauModTwoCanonSupp v)
    have hfull : (burauModTwoCanonSupp v).card = Fintype.card (Fin (m + 1)) := by
      rw [Fintype.card_fin]; omega
    rw [Finset.card_eq_iff_eq_univ] at hfull
    rw [← sum_burauModTwoCanonSupp v, hfull, sum_burauModTwoGen]

/-- **Braid invariance**: the modulo-2 reduced Burau action preserves
`burauModTwoOrbitInvariant`. -/
theorem burauModTwoOrbitInvariant_vecMul (m : ℕ) (b : BraidGroup (m + 1))
    (v : Fin m → ZMod 2) :
    burauModTwoOrbitInvariant
        (v ᵥ* ((reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ) b).val :
          Matrix (Fin m) (Fin m) (ZMod 2))) =
      burauModTwoOrbitInvariant v := by
  set S := burauModTwoCanonSupp v
  set σ : Equiv.Perm (Fin (m + 1)) := (BraidGroup.permHom (m + 1) b)⁻¹
  have hsum : ∑ r ∈ S.image σ, burauModTwoGen m r =
      v ᵥ* ((reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ) b).val :
        Matrix (Fin m) (Fin m) (ZMod 2)) := by
    rw [← sum_burauModTwoCanonSupp v, sum_burauModTwoGen_vecMul]
  rw [burauModTwoOrbitInvariant_eq_min_of_sum_eq hsum,
    Finset.card_image_of_injective S σ.injective, burauModTwoOrbitInvariant_def]

/-- **Completeness of the modulo-2 orbit invariant**: two binary vectors `v, w : Fin m → ZMod 2`
lie in the same modulo-2 reduced Burau braid orbit if and only if they have the same
`burauModTwoOrbitInvariant`. -/
theorem exists_vecMul_reducedBurauCol_mod_two_eq_iff {m : ℕ} (v w : Fin m → ZMod 2) :
    (∃ b : BraidGroup (m + 1),
        v ᵥ* ((reducedBurauCol (m + 1) (1 : (ZMod 2)ˣ) b).val :
          Matrix (Fin m) (Fin m) (ZMod 2)) = w) ↔
      burauModTwoOrbitInvariant v = burauModTwoOrbitInvariant w := by
  refine ⟨?_, ?_⟩
  · rintro ⟨b, rfl⟩
    exact (burauModTwoOrbitInvariant_vecMul m b v).symm
  · intro hinv
    let S := burauModTwoCanonSupp v
    have hS : ∑ r ∈ S, burauModTwoGen m r = v := sum_burauModTwoCanonSupp v
    have hS_le : S.card ≤ m + 1 := by simpa using Finset.card_le_univ S
    have hW_le : (burauModTwoCanonSupp w).card ≤ m + 1 := by
      simpa using Finset.card_le_univ (burauModTwoCanonSupp w)
    have hT : ∃ T : Finset (Fin (m + 1)),
        ∑ r ∈ T, burauModTwoGen m r = w ∧ S.card = T.card := by
      simp only [burauModTwoOrbitInvariant_def] at hinv
      by_cases h1 : S.card ≤ m + 1 - S.card <;>
        by_cases h2 : (burauModTwoCanonSupp w).card ≤ m + 1 - (burauModTwoCanonSupp w).card
      · rw [min_eq_left h1, min_eq_left h2] at hinv
        exact ⟨burauModTwoCanonSupp w, sum_burauModTwoCanonSupp w, hinv⟩
      · rw [min_eq_left h1, min_eq_right (le_of_not_ge h2)] at hinv
        exact ⟨(burauModTwoCanonSupp w)ᶜ, sum_compl_burauModTwoCanonSupp w,
          by rw [Finset.card_compl, Fintype.card_fin]; exact hinv⟩
      · rw [min_eq_right (le_of_not_ge h1), min_eq_left h2] at hinv
        exact ⟨(burauModTwoCanonSupp w)ᶜ, sum_compl_burauModTwoCanonSupp w,
          by rw [Finset.card_compl, Fintype.card_fin]; omega⟩
      · rw [min_eq_right (le_of_not_ge h1), min_eq_right (le_of_not_ge h2)] at hinv
        exact ⟨burauModTwoCanonSupp w, sum_burauModTwoCanonSupp w, by omega⟩
    rcases hT with ⟨T, hTsum, hcard⟩
    let e₁ : S ≃ T := Fintype.equivOfCardEq (by simpa using hcard)
    let e₂ : (Sᶜ : Finset (Fin (m + 1))) ≃ (Tᶜ : Finset (Fin (m + 1))) :=
      Fintype.equivOfCardEq (by simp [hcard])
    classical
    let τ : Equiv.Perm (Fin (m + 1)) :=
      { toFun := fun x ↦ if hx : x ∈ S then (e₁ ⟨x, hx⟩ : Fin (m + 1))
          else (e₂ ⟨x, Finset.mem_compl.mpr hx⟩ : Fin (m + 1))
        invFun := fun y ↦ if hy : y ∈ T then (e₁.symm ⟨y, hy⟩ : Fin (m + 1))
          else (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩ : Fin (m + 1))
        left_inv := fun x ↦ by
          by_cases hx : x ∈ S
          · have hmem : (e₁ ⟨x, hx⟩ : Fin (m + 1)) ∈ T := (e₁ ⟨x, hx⟩).2
            simp [hx, hmem]
          · have hmem : (e₂ ⟨x, Finset.mem_compl.mpr hx⟩ : Fin (m + 1)) ∉ T :=
              Finset.mem_compl.mp (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).2
            simp [hx, hmem]
        right_inv := fun y ↦ by
          by_cases hy : y ∈ T
          · have hmem : (e₁.symm ⟨y, hy⟩ : Fin (m + 1)) ∈ S := (e₁.symm ⟨y, hy⟩).2
            simp [hy, hmem]
          · have hmem : (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩ : Fin (m + 1)) ∉ S :=
              Finset.mem_compl.mp (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
            simp [hy, hmem] }
    have himg : S.image τ = T := by
      ext y
      rw [Finset.mem_image]
      refine ⟨?_, fun hy ↦ ⟨e₁.symm ⟨y, hy⟩, (e₁.symm ⟨y, hy⟩).2, ?_⟩⟩
      · rintro ⟨x, hx, rfl⟩
        simp only [τ, Equiv.coe_fn_mk]
        split_ifs
        exact (e₁ ⟨x, hx⟩).2
      · simp only [τ, Equiv.coe_fn_mk]
        split_ifs with hmem
        · simp
        · exact absurd (e₁.symm ⟨y, hy⟩).2 hmem
    obtain ⟨b, hb⟩ := BraidGroup.permHom_surjective (m + 1) τ⁻¹
    refine ⟨b, ?_⟩
    rw [← hS, sum_burauModTwoGen_vecMul, hb, inv_inv, himg, hTsum]

/-- Positive non-vacuity orbit witness in genus `g = 1` (`m = 3`, `BraidGroup 4`):
`![0, 1, 0]` and `![1, 0, 1]` both have `burauModTwoOrbitInvariant = 2` and lie in the same
orbit. -/
theorem burauModTwoOrbit_three_pos_witness :
    ∃ b : BraidGroup 4,
      (![0, 1, 0] : Fin 3 → ZMod 2) ᵥ*
          (reducedBurauCol 4 (1 : (ZMod 2)ˣ) b).val =
        ![1, 0, 1] := by
  rw [exists_vecMul_reducedBurauCol_mod_two_eq_iff]
  decide

/-- Negative non-vacuity orbit witness in genus `g = 1` (`m = 3`, `BraidGroup 4`):
`![1, 0, 0]` (`burauModTwoOrbitInvariant = 1`) and `![0, 1, 0]`
(`burauModTwoOrbitInvariant = 2`) lie in distinct orbits. -/
theorem burauModTwoOrbit_three_neg_witness :
    ¬ ∃ b : BraidGroup 4,
      (![1, 0, 0] : Fin 3 → ZMod 2) ᵥ*
          (reducedBurauCol 4 (1 : (ZMod 2)ˣ) b).val =
        ![0, 1, 0] := by
  rw [exists_vecMul_reducedBurauCol_mod_two_eq_iff]
  decide

/-- Non-vacuity witness on `BraidGroup 4` (`g = 1`, `m = 3`): the modulo-2 reduced Burau image
is nontrivial of cardinality `24`. -/
theorem burauModTwoSymEquiv_three_nontrivial :
    Nontrivial (reducedBurauCol 4 (1 : (ZMod 2)ˣ)).range := by
  refine Finite.one_lt_card_iff_nontrivial.mp ?_
  rw [card_range_reducedBurauCol_mod_two (by decide)]
  decide

end OrbitInvariant

end TauCeti.KnotTheory
