/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddClifford

/-!
# Block-0/1 Spinor Pair Algebra and the Rank-Lift Homomorphism

This file establishes:
1. Ordered interior Block-0/1 spinor operators `spinorB0F`, `spinorB1F` and their commutation
   relations with $E_0, F_0, K_0$.
2. The pair-01 predicate `IsPair01Op`, diagonal vanishing and swap relations for
   `spinorB0F a * spinorB1F b`, and exact telescoping monomial weights `spinorTeleWt`.
3. The rank-lift algebra homomorphism `spinorLiftMat` / `spinorLift` embedding rank-$r$ spinor
   operators into rank-$(r + 1)$, together with its compatibility with Chevalley/root operators
   and automatic commutation of twice-lifted operators with Block-0 generators.
-/

@[expose] public section

namespace CategoryTheory

/-! ### 1. Ordered Block-0/1 Spinor Operators and $E_0, F_0, K_0$ Relations -/

section Block01Spinor

/-- Ordered interior Block-0 spinor lowering operator indexed by `t : Fin (2 * r - 3)` (for
$r \ge 2$): `Fm(0, 2), ..., Fm(0, r-1), Fs(0), FpHat(0, r-1), ..., FpHat(0, 2)`. -/
def spinorB0F (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (t : Fin (2 * r - 3)) :
    Matrix (Fin r → Bool) (Fin r → Bool) R :=
  if t.1 < r - 2 then spinorFm r R s 0 (t.1 + 2)
  else if t.1 = r - 2 then spinorFs r R s 0
  else spinorFpHat r R s 0 (2 * r - 2 - t.1)

/-- Corresponding interior Block-1 spinor lowering operator for `t : Fin (2 * r - 3)`. -/
def spinorB1F (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (t : Fin (2 * r - 3)) :
    Matrix (Fin r → Bool) (Fin r → Bool) R :=
  if t.1 < r - 2 then spinorFm r R s 1 (t.1 + 2)
  else if t.1 = r - 2 then spinorFs r R s 1
  else spinorFpHat r R s 1 (2 * r - 2 - t.1)

variable {R : Type*} [CommRing R]

@[simp] lemma spinorB0F_of_lt {r : ℕ} (s : Rˣ) {t : Fin (2 * r - 3)} (ht : t.1 < r - 2) :
    spinorB0F r R s t = spinorFm r R s 0 (t.1 + 2) := by
  simp [spinorB0F, ht]

@[simp] lemma spinorB0F_mid {r : ℕ} (s : Rˣ) {t : Fin (2 * r - 3)} (ht : t.1 = r - 2) :
    spinorB0F r R s t = spinorFs r R s 0 := by
  simp [spinorB0F, ht]

@[simp] lemma spinorB0F_of_gt {r : ℕ} (s : Rˣ) {t : Fin (2 * r - 3)} (ht : r - 2 < t.1) :
    spinorB0F r R s t = spinorFpHat r R s 0 (2 * r - 2 - t.1) := by
  simp [spinorB0F, show ¬(t.1 < r - 2) by omega, show t.1 ≠ r - 2 by omega]

@[simp] lemma spinorB1F_of_lt {r : ℕ} (s : Rˣ) {t : Fin (2 * r - 3)} (ht : t.1 < r - 2) :
    spinorB1F r R s t = spinorFm r R s 1 (t.1 + 2) := by
  simp [spinorB1F, ht]

@[simp] lemma spinorB1F_mid {r : ℕ} (s : Rˣ) {t : Fin (2 * r - 3)} (ht : t.1 = r - 2) :
    spinorB1F r R s t = spinorFs r R s 1 := by
  simp [spinorB1F, ht]

@[simp] lemma spinorB1F_of_gt {r : ℕ} (s : Rˣ) {t : Fin (2 * r - 3)} (ht : r - 2 < t.1) :
    spinorB1F r R s t = spinorFpHat r R s 1 (2 * r - 2 - t.1) := by
  simp [spinorB1F, show ¬(t.1 < r - 2) by omega, show t.1 ≠ r - 2 by omega]

lemma spinorB0F_map {R' : Type*} [CommRing R'] (φ : R →+* R') (r : ℕ) (s : Rˣ)
    (t : Fin (2 * r - 3)) :
    (spinorB0F r R s t).map φ = spinorB0F r R' (Units.map φ s) t := by
  unfold spinorB0F
  split_ifs
  · exact spinorFm_map φ r s 0 (t.1 + 2)
  · exact spinorFs_map φ r s 0
  · exact spinorFpHat_map φ r s 0 (2 * r - 2 - t.1)

lemma spinorB1F_map {R' : Type*} [CommRing R'] (φ : R →+* R') (r : ℕ) (s : Rˣ)
    (t : Fin (2 * r - 3)) :
    (spinorB1F r R s t).map φ = spinorB1F r R' (Units.map φ s) t := by
  unfold spinorB1F
  split_ifs
  · exact spinorFm_map φ r s 1 (t.1 + 2)
  · exact spinorFs_map φ r s 1
  · exact spinorFpHat_map φ r s 1 (2 * r - 2 - t.1)

lemma isBlockIOp_spinorB0F (r : ℕ) (s : Rˣ) (t : Fin (2 * r - 3)) :
    IsBlockIOp r 0 (spinorB0F r R s t) := by
  unfold spinorB0F
  split_ifs
  · exact isBlockIOp_spinorFm r 0 (t.1 + 2) s
  · exact isBlockIOp_spinorFs r 0 s
  · exact isBlockIOp_spinorFpHat r 0 (2 * r - 2 - t.1) s

lemma isBlockIOp_spinorB1F (r : ℕ) (s : Rˣ) (t : Fin (2 * r - 3)) :
    IsBlockIOp r 1 (spinorB1F r R s t) := by
  unfold spinorB1F
  split_ifs
  · exact isBlockIOp_spinorFm r 1 (t.1 + 2) s
  · exact isBlockIOp_spinorFs r 1 s
  · exact isBlockIOp_spinorFpHat r 1 (2 * r - 2 - t.1) s

private lemma spinorB0F_comm_e0_core {r : ℕ} (s : Rˣ) (hr : 2 ≤ r)
    (pRest : (Fin r → Bool) → Prop) [DecidablePred pRest]
    (fRest : (Fin r → Bool) → (Fin r → Bool))
    (hi : ℕ) (hhi : 2 ≤ hi) (cAdd : ℕ)
    (hpRest_set01 : ∀ x v0 v1, pRest (spinorSet2 r 0 1 v0 v1 x) ↔ pRest x)
    (hfRest_0 : ∀ x, fRest x ⟨0, by omega⟩ = x ⟨0, by omega⟩)
    (hfRest_1 : ∀ x, fRest x ⟨1, by omega⟩ = x ⟨1, by omega⟩)
    (hfRest_comm : ∀ x v0 v1,
      fRest (spinorSet2 r 0 1 v0 v1 x) = spinorSet2 r 0 1 v0 v1 (fRest x)) :
    let Y0 : Matrix (Fin r → Bool) (Fin r → Bool) R :=
      monomialMat (fun x ↦ x ⟨0, by omega⟩ = true ∧ pRest x)
        (fun x ↦ spinorSet r 0 false (fRest x))
        (fun x ↦ spinorJW s (spinorCount r x 1 hi + cAdd))
    let Y1 : Matrix (Fin r → Bool) (Fin r → Bool) R :=
      monomialMat (fun x ↦ x ⟨1, by omega⟩ = true ∧ pRest x)
        (fun x ↦ spinorSet r 1 false (fRest x))
        (fun x ↦ spinorJW s (spinorCount r x 2 hi + cAdd))
    qComm (1 : R) Y0 (soOddE (SoOddQMod.spinor r R s) 0) =
      soOddK (SoOddQMod.spinor r R s) 0 * Y1 := by
  dsimp only
  rw [qComm_def, one_smul, soOddE_spinor_lt s hr, soOddK_spinor_lt s hr,
    monomialMat_mul, monomialMat_mul, diagonal_mul_monomialMat]
  refine monomialMat_sub_of_disjoint ?_ ?_ ?_ ?_
  · intro x ⟨⟨⟨hx0a, _⟩, _⟩, ⟨⟨hx0b, _⟩, _⟩⟩; exact Bool.noConfusion (hx0a.symm.trans hx0b)
  · intro x
    simp only [spinorSet_apply, spinorSet2_apply, hpRest_set01, hfRest_1,
      show ¬(1 = 0) by omega, ↓reduceIte]
    cases hx0 : x ⟨0, by omega⟩ <;> cases hx1 : x ⟨1, by omega⟩ <;>
      by_cases hpr : pRest x <;> simp [hpr]
  · intro x ⟨⟨hx0, hx1⟩, _, _⟩
    refine ⟨?_, ?_⟩
    · funext a
      rw [hfRest_comm x true false, spinorSet_apply, spinorSet_apply, spinorSet2_apply]
      by_cases h0 : a.1 = 0
      · simp only [h0, show ¬(0 = 1) by omega, ↓reduceIte]
        rw [show fRest x a = x ⟨0, by omega⟩ from (congrArg (fRest x) (Fin.ext h0)).trans
          (hfRest_0 x), hx0]
      · by_cases h1 : a.1 = 1
        · simp [h1]
        · simp [h0, h1]
    · rw [spinorCount_succ_left _ (by omega) (by omega),
        spinorCount_set2_outside x true false (Or.inl (by omega)) (Or.inl (by omega))]
      simp only [spinorSet2_apply, spinorSet_apply, hfRest_0, hx0, show ¬(0 = 1) by omega,
        show ¬(1 = 0) by omega, ↓reduceIte, reduceCtorEq, zero_add, mul_one, one_mul]
  · intro x ⟨⟨hx0, _⟩, _, hx1⟩
    simp only [spinorSet_apply, show ¬(1 = 0) by omega, ↓reduceIte, hfRest_1] at hx1
    refine ⟨?_, ?_⟩
    · funext a
      simp only [spinorSet_apply, spinorSet2_apply]
      by_cases h0 : a.1 = 0
      · simp only [h0, show ¬(0 = 1) by omega, ↓reduceIte]
        rw [show fRest x a = x ⟨0, by omega⟩ from (congrArg (fRest x) (Fin.ext h0)).trans
          (hfRest_0 x), hx0]
      · by_cases h1 : a.1 = 1
        · simp [h1]
        · simp [h0, h1]
    · rw [spinorCount_succ_left x (by omega) (by omega), hx1]
      simp only [spinorSet_apply, hfRest_0, hx0, show ¬(0 = 1) by omega, ↓reduceIte,
        reduceCtorEq, one_mul]
      rw [show 1 + spinorCount r x 2 hi + cAdd = (spinorCount r x 2 hi + cAdd) + 1 by omega,
        spinorJW_succ]
      ring

private lemma spinorB1F_qComm_f0_core {r : ℕ} (s : Rˣ) (hr : 2 ≤ r)
    (pRest : (Fin r → Bool) → Prop) [DecidablePred pRest]
    (fRest : (Fin r → Bool) → (Fin r → Bool))
    (hi : ℕ) (hhi : 2 ≤ hi) (cAdd : ℕ)
    (hpRest_set01 : ∀ x v0 v1, pRest (spinorSet2 r 0 1 v0 v1 x) ↔ pRest x)
    (hfRest_0 : ∀ x, fRest x ⟨0, by omega⟩ = x ⟨0, by omega⟩)
    (hfRest_1 : ∀ x, fRest x ⟨1, by omega⟩ = x ⟨1, by omega⟩)
    (hfRest_comm : ∀ x v0 v1,
      fRest (spinorSet2 r 0 1 v0 v1 x) = spinorSet2 r 0 1 v0 v1 (fRest x)) :
    let Y0 : Matrix (Fin r → Bool) (Fin r → Bool) R :=
      monomialMat (fun x ↦ x ⟨0, by omega⟩ = true ∧ pRest x)
        (fun x ↦ spinorSet r 0 false (fRest x))
        (fun x ↦ spinorJW s (spinorCount r x 1 hi + cAdd))
    let Y1 : Matrix (Fin r → Bool) (Fin r → Bool) R :=
      monomialMat (fun x ↦ x ⟨1, by omega⟩ = true ∧ pRest x)
        (fun x ↦ spinorSet r 1 false (fRest x))
        (fun x ↦ spinorJW s (spinorCount r x 2 hi + cAdd))
    qComm ((s ^ 4 : Rˣ) : R) Y1 (soOddF (SoOddQMod.spinor r R s) 0) = Y0 := by
  dsimp only
  rw [qComm_def, soOddF_spinor_lt s hr, monomialMat_mul, monomialMat_mul, smul_monomialMat]
  refine monomialMat_sub_of_disjoint ?_ ?_ ?_ ?_
  · intro x ⟨⟨⟨_, hx1a⟩, _⟩, ⟨⟨hx1b, _⟩, _⟩⟩; exact Bool.noConfusion (hx1a.symm.trans hx1b)
  · intro x
    simp only [spinorSet_apply, spinorSet2_apply, hpRest_set01, hfRest_0,
      show ¬(0 = 1) by omega, ↓reduceIte]
    cases hx0 : x ⟨0, by omega⟩ <;> cases hx1 : x ⟨1, by omega⟩ <;>
      by_cases hpr : pRest x <;> simp [hpr]
  · intro x ⟨⟨hx0, hx1⟩, _, _⟩
    refine ⟨?_, ?_⟩
    · funext a
      rw [hfRest_comm x false true, spinorSet_apply, spinorSet_apply, spinorSet2_apply]
      by_cases h0 : a.1 = 0
      · simp [h0]
      · by_cases h1 : a.1 = 1
        · simp only [h1, show ¬(1 = 0) by omega, ↓reduceIte]
          rw [show fRest x a = x ⟨1, by omega⟩ from (congrArg (fRest x) (Fin.ext h1)).trans
            (hfRest_1 x), hx1]
        · simp [h0, h1]
    · rw [spinorCount_set2_outside x false true (Or.inl (by omega)) (Or.inl (by omega)),
        spinorCount_succ_left (lo := 1) x (by omega) (by omega), hx1]
      simp
  · intro x ⟨⟨hx1, _⟩, hx0, _⟩
    simp only [spinorSet_apply, show ¬(0 = 1) by omega, ↓reduceIte, hfRest_0] at hx0
    refine ⟨?_, ?_⟩
    · funext a
      simp only [spinorSet_apply, spinorSet2_apply]
      by_cases h0 : a.1 = 0
      · simp [h0]
      · by_cases h1 : a.1 = 1
        · simp only [h1, show ¬(1 = 0) by omega, ↓reduceIte]
          rw [show fRest x a = x ⟨1, by omega⟩ from (congrArg (fRest x) (Fin.ext h1)).trans
            (hfRest_1 x), hx1]
        · simp [h0, h1]
    · rw [spinorCount_succ_left (lo := 1) x (by omega) (by omega), hx1]
      simp only [↓reduceIte, one_mul]
      rw [show 1 + spinorCount r x 2 hi + cAdd = (spinorCount r x 2 hi + cAdd) + 1 by omega,
        spinorJW_succ]
      ring

private lemma spinorSet2_eq_spinorSet {r i j : ℕ} (vi vj : Bool) (x : Fin r → Bool) :
    spinorSet2 r i j vi vj x = spinorSet r i vi (spinorSet r j vj x) := by
  funext a; simp only [spinorSet2_apply, spinorSet_apply]

lemma spinorB0F_comm_e0 {r : ℕ} (s : Rˣ) (hr : 2 ≤ r) (t : Fin (2 * r - 3)) :
    qComm (1 : R) (spinorB0F r R s t) (soOddE (SoOddQMod.spinor r R s) 0) =
      soOddK (SoOddQMod.spinor r R s) 0 * spinorB1F r R s t := by
  by_cases h1 : t.1 < r - 2
  · rw [spinorB0F_of_lt s h1, spinorB1F_of_lt s h1, spinorFm_of_lt s (by omega) (by omega),
      spinorFm_of_lt s (by omega) (by omega)]
    have hcore := spinorB0F_comm_e0_core (r := r) s hr
      (fun x ↦ x ⟨t.1 + 2, by omega⟩ = false) (spinorSet r (t.1 + 2) true) (t.1 + 2)
      (by omega) 0
      (fun x v0 v1 ↦ by simp [spinorSet2_apply, show ¬(t.1 + 2 = 1) by omega])
      (fun x ↦ by simp [spinorSet_apply])
      (fun x ↦ by simp [spinorSet_apply])
      (fun x v0 v1 ↦ by
        funext a; simp only [spinorSet_apply, spinorSet2_apply]
        by_cases ha : a.1 = t.1 + 2 <;> by_cases h0 : a.1 = 0 <;>
          by_cases h1' : a.1 = 1 <;> simp_all)
    convert hcore using 2
    · exact monomialMat_congr (fun _ ↦ Iff.rfl)
        (fun x _ ↦ spinorSet2_eq_spinorSet false true x) (fun x _ ↦ by simp)
    · exact monomialMat_congr (fun _ ↦ Iff.rfl)
        (fun x _ ↦ spinorSet2_eq_spinorSet false true x) (fun x _ ↦ by simp)
  · by_cases h2 : t.1 = r - 2
    · rw [spinorB0F_mid s h2, spinorB1F_mid s h2, spinorFs_of_lt s (by omega),
        spinorFs_of_lt s (by omega)]
      have hcore := spinorB0F_comm_e0_core (r := r) s hr (fun _ ↦ True) id r hr 0
        (fun _ _ _ ↦ Iff.rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      convert hcore using 2
      · exact monomialMat_congr (fun _ ↦ by simp) (fun _ _ ↦ rfl) (fun _ _ ↦ by simp)
      · exact monomialMat_congr (fun _ ↦ by simp) (fun _ _ ↦ rfl) (fun _ _ ↦ by simp)
    · have hgt : r - 2 < t.1 := by omega
      rw [spinorB0F_of_gt s hgt, spinorB1F_of_gt s hgt,
        spinorFpHat_of_lt s (by omega) (by omega), spinorFpHat_of_lt s (by omega) (by omega)]
      let j := 2 * r - 2 - t.1
      have hj2 : 2 ≤ j := by simp [j]; omega
      have hjr : j < r := by simp [j]; omega
      have hcore := spinorB0F_comm_e0_core (r := r) s hr
        (fun x ↦ x ⟨j, hjr⟩ = true) (spinorSet r j false) j hj2 (r - 1 - j)
        (fun x v0 v1 ↦ by
          simp [spinorSet2_apply, show ¬(j = 0) by omega, show ¬(j = 1) by omega])
        (fun x ↦ by simp [spinorSet_apply, show ¬(0 = j) by omega])
        (fun x ↦ by simp [spinorSet_apply, show ¬(1 = j) by omega])
        (fun x v0 v1 ↦ by
          funext a; simp only [spinorSet_apply, spinorSet2_apply]
          by_cases ha : a.1 = j <;> by_cases h0 : a.1 = 0 <;>
            by_cases h1' : a.1 = 1 <;> simp_all <;> omega)
      convert hcore using 2
      · exact monomialMat_congr (fun _ ↦ Iff.rfl)
          (fun x _ ↦ spinorSet2_eq_spinorSet false false x) (fun _ _ ↦ rfl)
      · exact monomialMat_congr (fun _ ↦ Iff.rfl)
          (fun x _ ↦ spinorSet2_eq_spinorSet false false x) (fun _ _ ↦ rfl)

lemma spinorB1F_qComm_f0 {r : ℕ} (s : Rˣ) (hr : 2 ≤ r) (t : Fin (2 * r - 3)) :
    qComm ((s ^ 4 : Rˣ) : R) (spinorB1F r R s t) (soOddF (SoOddQMod.spinor r R s) 0) =
      spinorB0F r R s t := by
  by_cases h1 : t.1 < r - 2
  · rw [spinorB0F_of_lt s h1, spinorB1F_of_lt s h1, spinorFm_of_lt s (by omega) (by omega),
      spinorFm_of_lt s (by omega) (by omega)]
    have hcore := spinorB1F_qComm_f0_core (r := r) s hr
      (fun x ↦ x ⟨t.1 + 2, by omega⟩ = false) (spinorSet r (t.1 + 2) true) (t.1 + 2)
      (by omega) 0
      (fun x v0 v1 ↦ by simp [spinorSet2_apply, show ¬(t.1 + 2 = 1) by omega])
      (fun x ↦ by simp [spinorSet_apply])
      (fun x ↦ by simp [spinorSet_apply])
      (fun x v0 v1 ↦ by
        funext a; simp only [spinorSet_apply, spinorSet2_apply]
        by_cases ha : a.1 = t.1 + 2 <;> by_cases h0 : a.1 = 0 <;>
          by_cases h1' : a.1 = 1 <;> simp_all)
    have hY0 : monomialMat (fun x : Fin r → Bool ↦
          x ⟨0, by omega⟩ = true ∧ x ⟨t.1 + 2, by omega⟩ = false)
        (spinorSet2 r 0 (t.1 + 2) false true)
        (fun x ↦ spinorJW s (spinorCount r x (0 + 1) (t.1 + 2))) =
        monomialMat (fun x : Fin r → Bool ↦
          x ⟨0, by omega⟩ = true ∧ x ⟨t.1 + 2, by omega⟩ = false)
        (fun x ↦ spinorSet r 0 false (spinorSet r (t.1 + 2) true x))
        (fun x ↦ spinorJW s (spinorCount r x 1 (t.1 + 2) + 0)) :=
      monomialMat_congr (fun _ ↦ Iff.rfl)
        (fun x _ ↦ spinorSet2_eq_spinorSet false true x) (fun x _ ↦ by simp)
    have hY1 : monomialMat (fun x : Fin r → Bool ↦
          x ⟨1, by omega⟩ = true ∧ x ⟨t.1 + 2, by omega⟩ = false)
        (spinorSet2 r 1 (t.1 + 2) false true)
        (fun x ↦ spinorJW s (spinorCount r x (1 + 1) (t.1 + 2))) =
        monomialMat (fun x : Fin r → Bool ↦
          x ⟨1, by omega⟩ = true ∧ x ⟨t.1 + 2, by omega⟩ = false)
        (fun x ↦ spinorSet r 1 false (spinorSet r (t.1 + 2) true x))
        (fun x ↦ spinorJW s (spinorCount r x 2 (t.1 + 2) + 0)) :=
      monomialMat_congr (fun _ ↦ Iff.rfl)
        (fun x _ ↦ spinorSet2_eq_spinorSet false true x) (fun x _ ↦ by simp)
    rw [hY0, hY1]; exact hcore
  · by_cases h2 : t.1 = r - 2
    · rw [spinorB0F_mid s h2, spinorB1F_mid s h2, spinorFs_of_lt s (by omega),
        spinorFs_of_lt s (by omega)]
      have hcore := spinorB1F_qComm_f0_core (r := r) s hr (fun _ ↦ True) id r hr 0
        (fun _ _ _ ↦ Iff.rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      have hY0 : monomialMat (fun x : Fin r → Bool ↦ x ⟨0, by omega⟩ = true)
          (spinorSet r 0 false) (fun x ↦ spinorJW s (spinorCount r x (0 + 1) r)) =
          monomialMat (fun x : Fin r → Bool ↦ x ⟨0, by omega⟩ = true ∧ True)
          (fun x ↦ spinorSet r 0 false (id x))
          (fun x ↦ spinorJW s (spinorCount r x 1 r + 0)) :=
        monomialMat_congr (fun _ ↦ by simp) (fun _ _ ↦ rfl) (fun _ _ ↦ by simp)
      have hY1 : monomialMat (fun x : Fin r → Bool ↦ x ⟨1, by omega⟩ = true)
          (spinorSet r 1 false) (fun x ↦ spinorJW s (spinorCount r x (1 + 1) r)) =
          monomialMat (fun x : Fin r → Bool ↦ x ⟨1, by omega⟩ = true ∧ True)
          (fun x ↦ spinorSet r 1 false (id x))
          (fun x ↦ spinorJW s (spinorCount r x 2 r + 0)) :=
        monomialMat_congr (fun _ ↦ by simp) (fun _ _ ↦ rfl) (fun _ _ ↦ by simp)
      rw [hY0, hY1]; exact hcore
    · have hgt : r - 2 < t.1 := by omega
      rw [spinorB0F_of_gt s hgt, spinorB1F_of_gt s hgt,
        spinorFpHat_of_lt s (by omega) (by omega), spinorFpHat_of_lt s (by omega) (by omega)]
      let j := 2 * r - 2 - t.1
      have hj2 : 2 ≤ j := by simp [j]; omega
      have hjr : j < r := by simp [j]; omega
      have hcore := spinorB1F_qComm_f0_core (r := r) s hr
        (fun x ↦ x ⟨j, hjr⟩ = true) (spinorSet r j false) j hj2 (r - 1 - j)
        (fun x v0 v1 ↦ by
          simp [spinorSet2_apply, show ¬(j = 0) by omega, show ¬(j = 1) by omega])
        (fun x ↦ by simp [spinorSet_apply, show ¬(0 = j) by omega])
        (fun x ↦ by simp [spinorSet_apply, show ¬(1 = j) by omega])
        (fun x v0 v1 ↦ by
          funext a; simp only [spinorSet_apply, spinorSet2_apply]
          by_cases ha : a.1 = j <;> by_cases h0 : a.1 = 0 <;>
            by_cases h1' : a.1 = 1 <;> simp_all <;> omega)
      have hY0 : monomialMat
          (fun x : Fin r → Bool ↦ x ⟨0, by omega⟩ = true ∧ x ⟨j, hjr⟩ = true)
          (spinorSet2 r 0 j false false)
          (fun x ↦ spinorJW s (spinorCount r x (0 + 1) j + (r - 1 - j))) =
          monomialMat
          (fun x : Fin r → Bool ↦ x ⟨0, by omega⟩ = true ∧ x ⟨j, hjr⟩ = true)
          (fun x ↦ spinorSet r 0 false (spinorSet r j false x))
          (fun x ↦ spinorJW s (spinorCount r x 1 j + (r - 1 - j))) :=
        monomialMat_congr (fun _ ↦ Iff.rfl)
          (fun x _ ↦ spinorSet2_eq_spinorSet false false x) (fun _ _ ↦ rfl)
      have hY1 : monomialMat
          (fun x : Fin r → Bool ↦ x ⟨1, by omega⟩ = true ∧ x ⟨j, hjr⟩ = true)
          (spinorSet2 r 1 j false false)
          (fun x ↦ spinorJW s (spinorCount r x (1 + 1) j + (r - 1 - j))) =
          monomialMat
          (fun x : Fin r → Bool ↦ x ⟨1, by omega⟩ = true ∧ x ⟨j, hjr⟩ = true)
          (fun x ↦ spinorSet r 1 false (spinorSet r j false x))
          (fun x ↦ spinorJW s (spinorCount r x 2 j + (r - 1 - j))) :=
        monomialMat_congr (fun _ ↦ Iff.rfl)
          (fun x _ ↦ spinorSet2_eq_spinorSet false false x) (fun _ _ ↦ rfl)
      rw [hY0, hY1]; exact hcore

lemma isBlockIOp_mul_e0_eq_zero {r : ℕ} (s : Rˣ) (hr : 2 ≤ r)
    {A : Matrix (Fin r → Bool) (Fin r → Bool) R} (hA : IsBlockIOp r 1 A) :
    A * soOddE (SoOddQMod.spinor r R s) 0 = 0 := by
  rw [soOddE_spinor_lt s hr]
  ext y x; simp only [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero; intro z _
  by_contra hnz
  obtain ⟨_, hz1, _⟩ := hA y z (left_ne_zero_of_mul hnz)
  have hz0 : z = spinorSet2 r 0 1 true false x :=
    (monomialMat_apply_ne_zero (right_ne_zero_of_mul hnz)).2
  rw [hz0, spinorSet2_apply] at hz1
  simp only [show ¬(1 = 0) by omega, ↓reduceIte] at hz1
  exact Bool.noConfusion hz1

lemma e0_mul_isBlockIOp_eq_zero {r : ℕ} (s : Rˣ) (hr : 2 ≤ r)
    {A : Matrix (Fin r → Bool) (Fin r → Bool) R} (hA : IsBlockIOp r 1 A) :
    soOddE (SoOddQMod.spinor r R s) 0 * A = 0 := by
  rw [soOddE_spinor_lt s hr]
  ext y x; simp only [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero; intro z _
  by_contra hnz
  have hz1 : z ⟨1, hr⟩ = true := (monomialMat_apply_ne_zero (left_ne_zero_of_mul hnz)).1.2
  obtain ⟨_, _, hz0⟩ := hA z x (right_ne_zero_of_mul hnz)
  exact Bool.noConfusion (hz1.symm.trans hz0)

lemma isBlockIOp_mul_f0_eq_zero {r : ℕ} (s : Rˣ) (hr : 2 ≤ r)
    {A : Matrix (Fin r → Bool) (Fin r → Bool) R} (hA : IsBlockIOp r 0 A) :
    A * soOddF (SoOddQMod.spinor r R s) 0 = 0 := by
  rw [soOddF_spinor_lt s hr]
  ext y x; simp only [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero; intro z _
  by_contra hnz
  obtain ⟨_, hz1, _⟩ := hA y z (left_ne_zero_of_mul hnz)
  have hz0 : z = spinorSet2 r 0 1 false true x :=
    (monomialMat_apply_ne_zero (right_ne_zero_of_mul hnz)).2
  rw [hz0, spinorSet2_apply] at hz1
  simp only [↓reduceIte] at hz1
  exact Bool.noConfusion hz1

lemma f0_mul_isBlockIOp_eq_zero {r : ℕ} (s : Rˣ) (hr : 2 ≤ r)
    {A : Matrix (Fin r → Bool) (Fin r → Bool) R} (hA : IsBlockIOp r 0 A) :
    soOddF (SoOddQMod.spinor r R s) 0 * A = 0 := by
  rw [soOddF_spinor_lt s hr]
  ext y x; simp only [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero; intro z _
  by_contra hnz
  have hz1 : z ⟨0, by omega⟩ = true := (monomialMat_apply_ne_zero (left_ne_zero_of_mul hnz)).1.1
  obtain ⟨_, _, hz0⟩ := hA z x (right_ne_zero_of_mul hnz)
  exact Bool.noConfusion (hz1.symm.trans hz0)

lemma spinorB1F_mul_e0 {r : ℕ} (s : Rˣ) (hr : 2 ≤ r) (t : Fin (2 * r - 3)) :
    spinorB1F r R s t * soOddE (SoOddQMod.spinor r R s) 0 = 0 :=
  isBlockIOp_mul_e0_eq_zero s hr (isBlockIOp_spinorB1F r s t)

lemma e0_mul_spinorB1F {r : ℕ} (s : Rˣ) (hr : 2 ≤ r) (t : Fin (2 * r - 3)) :
    soOddE (SoOddQMod.spinor r R s) 0 * spinorB1F r R s t = 0 :=
  e0_mul_isBlockIOp_eq_zero s hr (isBlockIOp_spinorB1F r s t)

lemma spinorB0F_mul_f0 {r : ℕ} (s : Rˣ) (hr : 2 ≤ r) (t : Fin (2 * r - 3)) :
    spinorB0F r R s t * soOddF (SoOddQMod.spinor r R s) 0 = 0 :=
  isBlockIOp_mul_f0_eq_zero s hr (isBlockIOp_spinorB0F r s t)

lemma f0_mul_spinorB0F {r : ℕ} (s : Rˣ) (hr : 2 ≤ r) (t : Fin (2 * r - 3)) :
    soOddF (SoOddQMod.spinor r R s) 0 * spinorB0F r R s t = 0 :=
  f0_mul_isBlockIOp_eq_zero s hr (isBlockIOp_spinorB0F r s t)

lemma f0_mul_spinorFpHat01 {r : ℕ} (s : Rˣ) (hr : 2 ≤ r) :
    soOddF (SoOddQMod.spinor r R s) 0 * spinorFpHat r R s 0 1 = 0 :=
  f0_mul_isBlockIOp_eq_zero s hr (isBlockIOp_spinorFpHat r 0 1 s)

lemma spinorFpHat01_mul_spinorB1F {r : ℕ} (s : Rˣ) (hr : 2 ≤ r) (t : Fin (2 * r - 3)) :
    spinorFpHat r R s 0 1 * spinorB1F r R s t = 0 := by
  rw [spinorFpHat_of_lt s (by omega) hr]
  ext y x; simp only [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero; intro z _
  by_contra hnz
  have hz1 : z ⟨1, hr⟩ = true := (monomialMat_apply_ne_zero (left_ne_zero_of_mul hnz)).1.2
  obtain ⟨_, _, hz0⟩ := isBlockIOp_spinorB1F r s t z x (right_ne_zero_of_mul hnz)
  exact Bool.noConfusion (hz1.symm.trans hz0)

lemma spinorB0F_mul_k0 {r : ℕ} (s : Rˣ) (hr : 2 ≤ r) (t : Fin (2 * r - 3)) :
    spinorB0F r R s t * soOddK (SoOddQMod.spinor r R s) 0 =
      ((s ^ 4 : Rˣ) : R) • (soOddK (SoOddQMod.spinor r R s) 0 * spinorB0F r R s t) := by
  have hwt : ShiftsWt (SoOddQMod.spinor r R s)
      (if t.1 < r - 2 then -soOddRootM r 0 (t.1 + 2)
       else if t.1 = r - 2 then -soOddRootS r 0
       else -soOddRootP r 0 (2 * r - 2 - t.1)) (spinorB0F r R s t) := by
    by_cases h1 : t.1 < r - 2
    · simp only [h1, ↓reduceIte, spinorB0F_of_lt]
      exact shiftsWt_spinorFm s (by omega) (by omega)
    · by_cases h2 : t.1 = r - 2
      · simp only [h1, ↓reduceIte]
        simp only [h2, ↓reduceIte, spinorB0F_mid s h2]
        exact shiftsWt_spinorFs s (by omega)
      · have hgt : r - 2 < t.1 := by omega
        simp only [h1, h2, ↓reduceIte, spinorB0F_of_gt s hgt]
        exact shiftsWt_spinorFpHat s (by omega) (by omega)
  have hk := kOp_mul_of_shiftsWt hwt ⟨0, by omega⟩
  have h01 : 0 + 1 < r := by omega
  have hexp : soOddKExp r ⟨0, by omega⟩
      (if t.1 < r - 2 then -soOddRootM r 0 (t.1 + 2)
       else if t.1 = r - 2 then -soOddRootS r 0
       else -soOddRootP r 0 (2 * r - 2 - t.1)) = -2 := by
    split_ifs with h1 h2
    · simp [soOddKExp_apply, soOddRootM_apply, h01]
    · simp [soOddKExp_apply, soOddRootS_apply, h01]
    · simp [soOddKExp_apply, soOddRootP_apply, h01, show ¬(0 = 2 * r - 2 - t.1) by omega,
        show ¬(1 = 2 * r - 2 - t.1) by omega]
  have hq : (((s ^ 2) ^ (-2 : ℤ) : Rˣ) : R) = ((s⁻¹ ^ 4 : Rˣ) : R) := by
    congr 1; rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, ← pow_mul, inv_pow]
  have hu : ((s ^ 4 : Rˣ) : R) * ((s⁻¹ ^ 4 : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← Units.val_one]; congr 1; rw [inv_pow, mul_inv_cancel]
  rw [hexp, hq] at hk
  rw [soOddK_of_lt _ (by omega), hk, smul_smul, hu, one_smul]

lemma spinorB1F_mul_k0 {r : ℕ} (s : Rˣ) (hr : 2 ≤ r) (t : Fin (2 * r - 3)) :
    spinorB1F r R s t * soOddK (SoOddQMod.spinor r R s) 0 =
      ((s⁻¹ ^ 4 : Rˣ) : R) • (soOddK (SoOddQMod.spinor r R s) 0 * spinorB1F r R s t) := by
  have hwt : ShiftsWt (SoOddQMod.spinor r R s)
      (if t.1 < r - 2 then -soOddRootM r 1 (t.1 + 2)
       else if t.1 = r - 2 then -soOddRootS r 1
       else -soOddRootP r 1 (2 * r - 2 - t.1)) (spinorB1F r R s t) := by
    by_cases h1 : t.1 < r - 2
    · simp only [h1, ↓reduceIte, spinorB1F_of_lt]
      exact shiftsWt_spinorFm s (by omega) (by omega)
    · by_cases h2 : t.1 = r - 2
      · simp only [h1, ↓reduceIte]
        simp only [h2, ↓reduceIte, spinorB1F_mid s h2]
        exact shiftsWt_spinorFs s (by omega)
      · have hgt : r - 2 < t.1 := by omega
        simp only [h1, h2, ↓reduceIte, spinorB1F_of_gt s hgt]
        exact shiftsWt_spinorFpHat s (by omega) (by omega)
  have hk := kOp_mul_of_shiftsWt hwt ⟨0, by omega⟩
  have h01 : 0 + 1 < r := by omega
  have hexp : soOddKExp r ⟨0, by omega⟩
      (if t.1 < r - 2 then -soOddRootM r 1 (t.1 + 2)
       else if t.1 = r - 2 then -soOddRootS r 1
       else -soOddRootP r 1 (2 * r - 2 - t.1)) = 2 := by
    split_ifs with h1 h2
    · simp [soOddKExp_apply, soOddRootM_apply, h01]
    · simp [soOddKExp_apply, soOddRootS_apply, h01]
    · simp [soOddKExp_apply, soOddRootP_apply, h01, show ¬(0 = 2 * r - 2 - t.1) by omega,
        show ¬(1 = 2 * r - 2 - t.1) by omega]
  have hq : (((s ^ 2) ^ (2 : ℤ) : Rˣ) : R) = ((s ^ 4 : Rˣ) : R) := by
    congr 1; change (s ^ 2) ^ (2 : ℕ) = s ^ 4; rw [← pow_mul]
  have hu : ((s⁻¹ ^ 4 : Rˣ) : R) * ((s ^ 4 : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← Units.val_one]; congr 1; rw [inv_pow, inv_mul_cancel]
  rw [hexp, hq] at hk
  rw [soOddK_of_lt _ (by omega), hk, smul_smul, hu, one_smul]

end Block01Spinor

/-! ### 2. Pair-01 Spinor Predicate, Product Swap, and Telescoping Weights -/

section Pair01AndTele

variable {R : Type*} [CommRing R]

/-- Predicate asserting that a spinor matrix maps both bit 0 and bit 1 strictly from `true` to
`false`. -/
def IsPair01Op (r : ℕ) (A : Matrix (Fin r → Bool) (Fin r → Bool) R) : Prop :=
  ∀ y x, A y x ≠ 0 → ∃ hr : 2 ≤ r,
    x ⟨0, by omega⟩ = true ∧ x ⟨1, by omega⟩ = true ∧
    y ⟨0, by omega⟩ = false ∧ y ⟨1, by omega⟩ = false

lemma isPair01Op_to_block0 {r : ℕ} {A : Matrix (Fin r → Bool) (Fin r → Bool) R}
    (hA : IsPair01Op r A) : IsBlockIOp r 0 A := fun y x h ↦ by
  obtain ⟨hr, hx0, _, hy0, _⟩ := hA y x h
  exact ⟨by omega, hx0, hy0⟩

lemma isPair01Op_to_block1 {r : ℕ} {A : Matrix (Fin r → Bool) (Fin r → Bool) R}
    (hA : IsPair01Op r A) : IsBlockIOp r 1 A := fun y x h ↦ by
  obtain ⟨hr, _, hx1, _, hy1⟩ := hA y x h
  exact ⟨hr, hx1, hy1⟩

lemma isPair01Op_mul_e0 {r : ℕ} (s : Rˣ) (hr : 2 ≤ r)
    {A : Matrix (Fin r → Bool) (Fin r → Bool) R} (hA : IsPair01Op r A) :
    A * soOddE (SoOddQMod.spinor r R s) 0 = 0 :=
  isBlockIOp_mul_e0_eq_zero s hr (isPair01Op_to_block1 hA)

lemma e0_mul_isPair01Op {r : ℕ} (s : Rˣ) (hr : 2 ≤ r)
    {A : Matrix (Fin r → Bool) (Fin r → Bool) R} (hA : IsPair01Op r A) :
    soOddE (SoOddQMod.spinor r R s) 0 * A = 0 :=
  e0_mul_isBlockIOp_eq_zero s hr (isPair01Op_to_block1 hA)

lemma isPair01Op_mul_f0 {r : ℕ} (s : Rˣ) (hr : 2 ≤ r)
    {A : Matrix (Fin r → Bool) (Fin r → Bool) R} (hA : IsPair01Op r A) :
    A * soOddF (SoOddQMod.spinor r R s) 0 = 0 :=
  isBlockIOp_mul_f0_eq_zero s hr (isPair01Op_to_block0 hA)

lemma f0_mul_isPair01Op {r : ℕ} (s : Rˣ) (hr : 2 ≤ r)
    {A : Matrix (Fin r → Bool) (Fin r → Bool) R} (hA : IsPair01Op r A) :
    soOddF (SoOddQMod.spinor r R s) 0 * A = 0 :=
  f0_mul_isBlockIOp_eq_zero s hr (isPair01Op_to_block0 hA)

lemma isPair01Op_mul_k0 {r : ℕ} (s : Rˣ) (hr : 2 ≤ r)
    {A : Matrix (Fin r → Bool) (Fin r → Bool) R} (hA : IsPair01Op r A) :
    A * soOddK (SoOddQMod.spinor r R s) 0 = A := by
  rw [soOddK_spinor_lt s hr]
  ext y x
  simp only [Matrix.mul_diagonal]
  by_cases hnz : A y x = 0
  · simp [hnz]
  · obtain ⟨_, hx0, hx1, _, _⟩ := hA y x hnz
    simp [hx0, hx1]

lemma k0_mul_isPair01Op {r : ℕ} (s : Rˣ) (hr : 2 ≤ r)
    {A : Matrix (Fin r → Bool) (Fin r → Bool) R} (hA : IsPair01Op r A) :
    soOddK (SoOddQMod.spinor r R s) 0 * A = A := by
  rw [soOddK_spinor_lt s hr]
  ext y x
  simp only [Matrix.diagonal_mul]
  by_cases hnz : A y x = 0
  · simp [hnz]
  · obtain ⟨_, _, _, hy0, hy1⟩ := hA y x hnz
    simp [hy0, hy1]

lemma isPair01Op_spinorFpHat01 {r : ℕ} (s : Rˣ) (hr : 2 ≤ r) :
    IsPair01Op r (spinorFpHat r R s 0 1) := by
  intro y x hne
  rw [spinorFpHat_of_lt s (by omega) hr] at hne
  rcases monomialMat_apply_ne_zero hne with ⟨⟨hx0, hx1⟩, rfl⟩
  exact ⟨hr, hx0, hx1, by simp, by simp⟩

lemma isPair01Op_spinorB0F_mul_spinorB1F {r : ℕ} (s : Rˣ) (hr : 2 ≤ r)
    (a b : Fin (2 * r - 3)) :
    IsPair01Op r (spinorB0F r R s a * spinorB1F r R s b) := by
  have hb0_pres1 : ∀ y z, spinorB0F r R s a y z ≠ 0 → y ⟨1, hr⟩ = z ⟨1, hr⟩ := by
    intro y z hne
    by_cases h1 : a.1 < r - 2
    · rw [spinorB0F_of_lt s h1, spinorFm_of_lt s (by omega) (by omega)] at hne
      rcases monomialMat_apply_ne_zero hne with ⟨_, rfl⟩
      simp [spinorSet2_apply]
    · by_cases h2 : a.1 = r - 2
      · rw [spinorB0F_mid s h2, spinorFs_of_lt s (by omega)] at hne
        rcases monomialMat_apply_ne_zero hne with ⟨_, rfl⟩
        simp [spinorSet_apply]
      · rw [spinorB0F_of_gt s (by omega), spinorFpHat_of_lt s (by omega) (by omega)] at hne
        rcases monomialMat_apply_ne_zero hne with ⟨_, rfl⟩
        simp [spinorSet2_apply, show ¬(1 = 2 * r - 2 - a.1) by omega]
  have hb1_pres0 :
      ∀ z x, spinorB1F r R s b z x ≠ 0 → z ⟨0, by omega⟩ = x ⟨0, by omega⟩ := by
    intro z x hne
    by_cases h1 : b.1 < r - 2
    · rw [spinorB1F_of_lt s h1, spinorFm_of_lt s (by omega) (by omega)] at hne
      rcases monomialMat_apply_ne_zero hne with ⟨_, rfl⟩
      simp [spinorSet2_apply]
    · by_cases h2 : b.1 = r - 2
      · rw [spinorB1F_mid s h2, spinorFs_of_lt s (by omega)] at hne
        rcases monomialMat_apply_ne_zero hne with ⟨_, rfl⟩
        simp [spinorSet_apply]
      · rw [spinorB1F_of_gt s (by omega), spinorFpHat_of_lt s (by omega) (by omega)] at hne
        rcases monomialMat_apply_ne_zero hne with ⟨_, rfl⟩
        simp [spinorSet2_apply, show ¬(0 = 2 * r - 2 - b.1) by omega]
  intro y x hne
  rw [Matrix.mul_apply] at hne
  obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have ha := left_ne_zero_of_mul hz
  have hb := right_ne_zero_of_mul hz
  obtain ⟨_, hz0, hy0⟩ := isBlockIOp_spinorB0F r s a y z ha
  obtain ⟨_, hx1, hz1⟩ := isBlockIOp_spinorB1F r s b z x hb
  exact ⟨hr, (hb1_pres0 z x hb).symm.trans hz0, hx1, hy0, (hb0_pres1 y z ha).trans hz1⟩

lemma spinorB0F_mul_spinorB1F_diag {r : ℕ} (s : Rˣ) (hr : 2 ≤ r) {a : Fin (2 * r - 3)}
    (ha : a.1 ≠ r - 2) :
    spinorB0F r R s a * spinorB1F r R s a = 0 := by
  by_cases hlt : a.1 < r - 2
  · rw [spinorB0F_of_lt s hlt, spinorB1F_of_lt s hlt,
      spinorFm_of_lt s (by omega) (by omega), spinorFm_of_lt s (by omega) (by omega),
      monomialMat_mul]
    exact monomialMat_eq_zero_of_false _ _ _ fun x h ↦ by
      have h1 := h.2.2; simp [spinorSet2_apply, show ¬(a.1 + 2 = 1) by omega] at h1
  · have hgt : r - 2 < a.1 := by omega
    rw [spinorB0F_of_gt s hgt, spinorB1F_of_gt s hgt,
      spinorFpHat_of_lt s (by omega) (by omega), spinorFpHat_of_lt s (by omega) (by omega),
      monomialMat_mul]
    exact monomialMat_eq_zero_of_false _ _ _ fun x h ↦ by
      have h1 := h.2.2; simp [spinorSet2_apply, show ¬(2 * r - 2 - a.1 = 1) by omega] at h1

private lemma spinorPair01_swap_core {r j1 j2 : ℕ} (s : Rˣ)
    (hj1 : 2 ≤ j1) (hj1r : j1 < r) (hj2 : 2 ≤ j2) (hj2r : j2 < r) (hne : j1 ≠ j2)
    (u1 v1 u2 v2 : Bool) (w02 w11 w01 w12 : (Fin r → Bool) → R)
    (hw : ∀ x : Fin r → Bool,
      x ⟨0, by omega⟩ = true → x ⟨1, by omega⟩ = true →
      x ⟨j1, hj1r⟩ = u1 → x ⟨j2, hj2r⟩ = u2 →
      w02 (spinorSet2 r 1 j1 false v1 x) * w11 x =
        -((s ^ 4 : Rˣ) : R) * (w01 (spinorSet2 r 1 j2 false v2 x) * w12 x)) :
    monomialMat (fun x : Fin r → Bool ↦ x ⟨0, by omega⟩ = true ∧ x ⟨j2, hj2r⟩ = u2)
        (spinorSet2 r 0 j2 false v2) w02 *
      monomialMat (fun x : Fin r → Bool ↦ x ⟨1, by omega⟩ = true ∧ x ⟨j1, hj1r⟩ = u1)
        (spinorSet2 r 1 j1 false v1) w11 =
      -((s ^ 4 : Rˣ) : R) •
        (monomialMat (fun x : Fin r → Bool ↦ x ⟨0, by omega⟩ = true ∧ x ⟨j1, hj1r⟩ = u1)
            (spinorSet2 r 0 j1 false v1) w01 *
          monomialMat (fun x : Fin r → Bool ↦ x ⟨1, by omega⟩ = true ∧ x ⟨j2, hj2r⟩ = u2)
            (spinorSet2 r 1 j2 false v2) w12) := by
  rw [monomialMat_mul, monomialMat_mul, smul_monomialMat]
  refine monomialMat_congr ?_ ?_ ?_
  · intro x
    simp only [spinorSet2_apply, show ¬(0 = 1) by omega, show ¬(0 = j1) by omega,
      show ¬(0 = j2) by omega, show ¬(j2 = 1) by omega, show ¬(j2 = j1) by omega,
      show ¬(j1 = 1) by omega, show ¬(j1 = j2) by omega, ↓reduceIte]
    tauto
  · intro x _; funext a; simp only [spinorSet2_apply]
    by_cases h0 : a.1 = 0 <;> by_cases h1 : a.1 = 1 <;>
      by_cases hj1' : a.1 = j1 <;> by_cases hj2' : a.1 = j2 <;> simp_all <;> omega
  · intro x hx
    simp only [spinorSet2_apply, show ¬(0 = 1) by omega, show ¬(0 = j1) by omega,
      show ¬(j2 = 1) by omega, show ¬(j2 = j1) by omega, ↓reduceIte] at hx
    exact hw x hx.2.1 hx.1.1 hx.1.2 hx.2.2

private lemma spinorFm0_mul_spinorFm1_swap {r j1 j2 : ℕ} (s : Rˣ)
    (hj1 : 2 ≤ j1) (hj12 : j1 < j2) (hj2 : j2 < r) :
    spinorFm r R s 0 j2 * spinorFm r R s 1 j1 =
      -((s ^ 4 : Rˣ) : R) • (spinorFm r R s 0 j1 * spinorFm r R s 1 j2) := by
  rw [spinorFm_of_lt s (by omega) hj2, spinorFm_of_lt s (by omega) (by omega),
    spinorFm_of_lt s (by omega) (by omega), spinorFm_of_lt s (by omega) hj2]
  refine spinorPair01_swap_core s hj1 (by omega) (by omega) hj2 (by omega)
    false true false true _ _ _ _ fun x _ _ hxj1 _ ↦ ?_
  have hc1 : spinorCount r (spinorSet2 r 1 j1 false true x) 1 j2 =
      spinorCount r x 2 j2 + 1 := by
    rw [spinorCount_succ_left _ (by omega) (by omega), spinorSet2_apply]
    simp only [↓reduceIte, reduceCtorEq, zero_add]
    have hs := spinorCount_set_inside x true (lo := 2) (hi := j2) (k := j1)
      hj1 hj12 (by omega)
    have heq : spinorCount r (spinorSet2 r 1 j1 false true x) 2 j2 =
        spinorCount r (spinorSet r j1 true x) 2 j2 :=
      spinorCount_congr fun a ha1 _ ↦ by
        simp [spinorSet2_apply, spinorSet_apply, show ¬(a.1 = 1) by omega]
    rw [heq]; simp only [hxj1, reduceCtorEq, ↓reduceIte, add_zero] at hs; omega
  have hc2 : spinorCount r (spinorSet2 r 1 j2 false true x) 1 j1 = spinorCount r x 2 j1 := by
    rw [spinorCount_succ_left _ (by omega) (by omega), spinorSet2_apply,
      spinorCount_set2_outside x false true (Or.inl (by omega)) (Or.inr (by omega))]
    simp
  rw [hc1, hc2, spinorJW_succ]; ring

private lemma spinorFs0_mul_spinorFm1_swap {r j1 : ℕ} (s : Rˣ) (hj1 : 2 ≤ j1) (hj1r : j1 < r) :
    spinorFs r R s 0 * spinorFm r R s 1 j1 =
      -((s ^ 4 : Rˣ) : R) • (spinorFm r R s 0 j1 * spinorFs r R s 1) := by
  rw [spinorFs_of_lt s (by omega), spinorFm_of_lt s (by omega) hj1r,
    spinorFm_of_lt s (by omega) hj1r, spinorFs_of_lt s (by omega),
    monomialMat_mul, monomialMat_mul, smul_monomialMat]
  refine monomialMat_congr ?_ ?_ ?_
  · intro x
    simp only [spinorSet_apply, spinorSet2_apply, show ¬(0 = 1) by omega,
      show ¬(0 = j1) by omega, show ¬(j1 = 1) by omega, ↓reduceIte]
    tauto
  · intro x _; funext a; simp only [spinorSet_apply, spinorSet2_apply]
    by_cases h0 : a.1 = 0 <;> by_cases h1 : a.1 = 1 <;>
      by_cases hj1' : a.1 = j1 <;> simp_all
  · intro x hx
    have hc1 : spinorCount r (spinorSet2 r 1 j1 false true x) 1 r =
        spinorCount r x 2 r + 1 := by
      rw [spinorCount_succ_left _ (by omega) (by omega), spinorSet2_apply]
      simp only [↓reduceIte, reduceCtorEq, zero_add]
      have hs := spinorCount_set_inside x true (lo := 2) (hi := r) (k := j1) hj1 hj1r hj1r
      have heq : spinorCount r (spinorSet2 r 1 j1 false true x) 2 r =
          spinorCount r (spinorSet r j1 true x) 2 r :=
        spinorCount_congr fun a ha1 _ ↦ by
          simp [spinorSet2_apply, spinorSet_apply, show ¬(a.1 = 1) by omega]
      rw [heq]; simp only [hx.1.2, reduceCtorEq, ↓reduceIte, add_zero] at hs; omega
    have hc2 : spinorCount r (spinorSet r 1 false x) 1 j1 = spinorCount r x 2 j1 := by
      rw [spinorCount_succ_left _ (by omega) (by omega), spinorSet_apply,
        spinorCount_set_outside x false (Or.inl (by omega))]
      simp
    rw [hc1, hc2, spinorJW_succ]; ring

private lemma spinorFpHat0_mul_spinorFm1_swap {r j1 j2 : ℕ} (s : Rˣ)
    (hj1 : 2 ≤ j1) (hj1r : j1 < r) (hj2 : 2 ≤ j2) (hj2r : j2 < r) (hne : j1 ≠ j2) :
    spinorFpHat r R s 0 j2 * spinorFm r R s 1 j1 =
      -((s ^ 4 : Rˣ) : R) • (spinorFm r R s 0 j1 * spinorFpHat r R s 1 j2) := by
  rw [spinorFpHat_of_lt s (by omega) hj2r, spinorFm_of_lt s (by omega) hj1r,
    spinorFm_of_lt s (by omega) hj1r, spinorFpHat_of_lt s (by omega) hj2r]
  refine spinorPair01_swap_core s hj1 hj1r hj2 hj2r hne
    false true true false _ _ _ _ fun x _ _ hxj1 hxj2 ↦ ?_
  by_cases hlt : j1 < j2
  · have hc1 : spinorCount r (spinorSet2 r 1 j1 false true x) 1 j2 =
        spinorCount r x 2 j2 + 1 := by
      rw [spinorCount_succ_left _ (by omega) (by omega), spinorSet2_apply]
      simp only [↓reduceIte, reduceCtorEq, zero_add]
      have hs := spinorCount_set_inside x true (lo := 2) (hi := j2) (k := j1) hj1 hlt hj1r
      have heq : spinorCount r (spinorSet2 r 1 j1 false true x) 2 j2 =
          spinorCount r (spinorSet r j1 true x) 2 j2 :=
        spinorCount_congr fun a ha1 _ ↦ by
          simp [spinorSet2_apply, spinorSet_apply, show ¬(a.1 = 1) by omega]
      rw [heq]; simp only [hxj1, reduceCtorEq, ↓reduceIte, add_zero] at hs; omega
    have hc2 : spinorCount r (spinorSet2 r 1 j2 false false x) 1 j1 = spinorCount r x 2 j1 := by
      rw [spinorCount_succ_left _ (by omega) (by omega), spinorSet2_apply,
        spinorCount_set2_outside x false false (Or.inl (by omega)) (Or.inr (by omega))]
      simp
    rw [hc1, hc2, show spinorCount r x 2 j2 + 1 + (r - 1 - j2) =
      (spinorCount r x 2 j2 + (r - 1 - j2)) + 1 by omega, spinorJW_succ]
    ring
  · have hgt : j2 < j1 := by omega
    have hc1 : spinorCount r (spinorSet2 r 1 j1 false true x) 1 j2 = spinorCount r x 2 j2 := by
      rw [spinorCount_succ_left _ (by omega) (by omega), spinorSet2_apply,
        spinorCount_set2_outside x false true (Or.inl (by omega)) (Or.inr (by omega))]
      simp
    have hc2 : spinorCount r (spinorSet2 r 1 j2 false false x) 1 j1 + 1 =
        spinorCount r x 2 j1 := by
      rw [spinorCount_succ_left _ (by omega) (by omega), spinorSet2_apply]
      simp only [↓reduceIte, reduceCtorEq, zero_add]
      have hs := spinorCount_set_inside x false (lo := 2) (hi := j1) (k := j2) hj2 hgt hj2r
      have heq : spinorCount r (spinorSet2 r 1 j2 false false x) 2 j1 =
          spinorCount r (spinorSet r j2 false x) 2 j1 :=
        spinorCount_congr fun a ha1 _ ↦ by
          simp [spinorSet2_apply, spinorSet_apply, show ¬(a.1 = 1) by omega]
      rw [heq]; simp only [hxj2, reduceCtorEq, ↓reduceIte, add_zero] at hs; omega
    rw [hc1, ← hc2, spinorJW_succ]; ring

private lemma spinorFpHat0_mul_spinorFs1_swap {r j2 : ℕ} (s : Rˣ)
    (hj2 : 2 ≤ j2) (hj2r : j2 < r) :
    spinorFpHat r R s 0 j2 * spinorFs r R s 1 =
      -((s ^ 4 : Rˣ) : R) • (spinorFs r R s 0 * spinorFpHat r R s 1 j2) := by
  rw [spinorFpHat_of_lt s (by omega) hj2r, spinorFs_of_lt s (by omega),
    spinorFs_of_lt s (by omega), spinorFpHat_of_lt s (by omega) hj2r,
    monomialMat_mul, monomialMat_mul, smul_monomialMat]
  refine monomialMat_congr ?_ ?_ ?_
  · intro x
    simp only [spinorSet_apply, spinorSet2_apply, show ¬(0 = 1) by omega,
      show ¬(0 = j2) by omega, show ¬(j2 = 1) by omega, ↓reduceIte]
    tauto
  · intro x _; funext a; simp only [spinorSet_apply, spinorSet2_apply]
    by_cases h0 : a.1 = 0 <;> by_cases h1 : a.1 = 1 <;>
      by_cases hj2' : a.1 = j2 <;> simp_all
  · intro x hx
    simp only [spinorSet_apply, show ¬(0 = 1) by omega, show ¬(j2 = 1) by omega,
      ↓reduceIte] at hx
    have hc1 : spinorCount r (spinorSet r 1 false x) 1 j2 = spinorCount r x 2 j2 := by
      rw [spinorCount_succ_left _ (by omega) (by omega), spinorSet_apply,
        spinorCount_set_outside x false (Or.inl (by omega))]
      simp
    have hc2 : spinorCount r (spinorSet2 r 1 j2 false false x) 1 r + 1 =
        spinorCount r x 2 r := by
      rw [spinorCount_succ_left _ (by omega) (by omega), spinorSet2_apply]
      simp only [↓reduceIte, reduceCtorEq, zero_add]
      have hs := spinorCount_set_inside x false (lo := 2) (hi := r) (k := j2) hj2 hj2r hj2r
      have heq : spinorCount r (spinorSet2 r 1 j2 false false x) 2 r =
          spinorCount r (spinorSet r j2 false x) 2 r :=
        spinorCount_congr fun a ha1 _ ↦ by
          simp [spinorSet2_apply, spinorSet_apply, show ¬(a.1 = 1) by omega]
      rw [heq]; simp only [hx.2.2, reduceCtorEq, ↓reduceIte, add_zero] at hs; omega
    rw [hc1, ← hc2, spinorJW_succ]; ring

private lemma spinorFpHat0_mul_spinorFpHat1_swap {r j1 j2 : ℕ} (s : Rˣ)
    (hj2 : 2 ≤ j2) (hj21 : j2 < j1) (hj1r : j1 < r) :
    spinorFpHat r R s 0 j2 * spinorFpHat r R s 1 j1 =
      -((s ^ 4 : Rˣ) : R) • (spinorFpHat r R s 0 j1 * spinorFpHat r R s 1 j2) := by
  rw [spinorFpHat_of_lt s (by omega) (by omega), spinorFpHat_of_lt s (by omega) hj1r,
    spinorFpHat_of_lt s (by omega) hj1r, spinorFpHat_of_lt s (by omega) (by omega)]
  refine spinorPair01_swap_core s (by omega) hj1r hj2 (by omega) (by omega)
    true false true false _ _ _ _ fun x _ _ _ hxj2 ↦ ?_
  have hc1 : spinorCount r (spinorSet2 r 1 j1 false false x) 1 j2 = spinorCount r x 2 j2 := by
    rw [spinorCount_succ_left _ (by omega) (by omega), spinorSet2_apply,
      spinorCount_set2_outside x false false (Or.inl (by omega)) (Or.inr (by omega))]
    simp
  have hc2 : spinorCount r (spinorSet2 r 1 j2 false false x) 1 j1 + 1 =
      spinorCount r x 2 j1 := by
    rw [spinorCount_succ_left _ (by omega) (by omega), spinorSet2_apply]
    simp only [↓reduceIte, reduceCtorEq, zero_add]
    have hs := spinorCount_set_inside x false (lo := 2) (hi := j1) (k := j2)
      hj2 hj21 (by omega)
    have heq : spinorCount r (spinorSet2 r 1 j2 false false x) 2 j1 =
        spinorCount r (spinorSet r j2 false x) 2 j1 :=
      spinorCount_congr fun a ha1 _ ↦ by
        simp [spinorSet2_apply, spinorSet_apply, show ¬(a.1 = 1) by omega]
    rw [heq]; simp only [hxj2, reduceCtorEq, ↓reduceIte, add_zero] at hs; omega
  rw [hc1, ← hc2, show spinorCount r (spinorSet2 r 1 j2 false false x) 1 j1 + 1 + (r - 1 - j1) =
    (spinorCount r (spinorSet2 r 1 j2 false false x) 1 j1 + (r - 1 - j1)) + 1 by omega,
    spinorJW_succ]
  ring

/-- Swap relation for non-complementary pairs $a < b$ ($a + b \neq 2r - 4$):
$Y_b^{(0)} Y_a^{(1)} = -q^2 Y_a^{(0)} Y_b^{(1)}$. -/
theorem spinorB0F_mul_spinorB1F_swap {r : ℕ} (s : Rˣ) (hr : 2 ≤ r)
    {a b : Fin (2 * r - 3)} (hab : a.1 < b.1) (hnc : a.1 + b.1 ≠ 2 * r - 4) :
    spinorB0F r R s b * spinorB1F r R s a =
      -((s ^ 4 : Rˣ) : R) • (spinorB0F r R s a * spinorB1F r R s b) := by
  by_cases ha1 : a.1 < r - 2
  · by_cases hb1 : b.1 < r - 2
    · rw [spinorB0F_of_lt s hb1, spinorB1F_of_lt s ha1, spinorB0F_of_lt s ha1,
        spinorB1F_of_lt s hb1]
      exact spinorFm0_mul_spinorFm1_swap s (by omega) (by omega) (by omega)
    · by_cases hb2 : b.1 = r - 2
      · rw [spinorB0F_mid s hb2, spinorB1F_of_lt s ha1, spinorB0F_of_lt s ha1,
          spinorB1F_mid s hb2]
        exact spinorFs0_mul_spinorFm1_swap s (by omega) (by omega)
      · have hbgt : r - 2 < b.1 := by omega
        rw [spinorB0F_of_gt s hbgt, spinorB1F_of_lt s ha1, spinorB0F_of_lt s ha1,
          spinorB1F_of_gt s hbgt]
        exact spinorFpHat0_mul_spinorFm1_swap s (by omega) (by omega) (by omega) (by omega)
          (by omega)
  · by_cases ha2 : a.1 = r - 2
    · have hbgt : r - 2 < b.1 := by omega
      rw [spinorB0F_of_gt s hbgt, spinorB1F_mid s ha2, spinorB0F_mid s ha2,
        spinorB1F_of_gt s hbgt]
      exact spinorFpHat0_mul_spinorFs1_swap s (by omega) (by omega)
    · have hagt : r - 2 < a.1 := by omega
      have hbgt : r - 2 < b.1 := by omega
      rw [spinorB0F_of_gt s hbgt, spinorB1F_of_gt s hagt, spinorB0F_of_gt s hagt,
        spinorB1F_of_gt s hbgt]
      exact spinorFpHat0_mul_spinorFpHat1_swap s (by omega) (by omega) (by omega)

/-- Telescoping Jordan--Wigner weight at step $m \in [2, r]$:
$(-s^4)^{2 \cdot \mathrm{count}(2, m) + (r - m)}$. -/
def spinorTeleWt (r : ℕ) (s : Rˣ) (x : Fin r → Bool) (m : ℕ) : R :=
  spinorJW s (2 * spinorCount r x 2 m + (r - m))

/-- Pair Jordan--Wigner weight at index $j \in [2, r - 1]$:
$(-s^4)^{2 \cdot \mathrm{count}(2, j) + (r - 1 - j)}$. -/
def spinorTelePairWt (r : ℕ) (s : Rˣ) (x : Fin r → Bool) (j : ℕ) : R :=
  spinorJW s (2 * spinorCount r x 2 j + (r - 1 - j))

lemma spinorTeleWt_eq_neg_s4_mul_pair {r j : ℕ} (s : Rˣ) (x : Fin r → Bool) (hjr : j < r) :
    spinorTeleWt r s x j = -((s ^ 4 : Rˣ) : R) * spinorTelePairWt r s x j := by
  unfold spinorTeleWt spinorTelePairWt
  rw [show 2 * spinorCount r x 2 j + (r - j) = (2 * spinorCount r x 2 j + (r - 1 - j)) + 1
    by omega, spinorJW_succ]

lemma spinorTeleWt_succ_false {r j : ℕ} (s : Rˣ) (x : Fin r → Bool)
    (hj2 : 2 ≤ j) (hjr : j < r) (hxj : x ⟨j, hjr⟩ = false) :
    spinorTeleWt r s x (j + 1) = spinorTelePairWt r s x j := by
  unfold spinorTeleWt spinorTelePairWt
  rw [spinorCount_succ_right x hj2 hjr, hxj]
  simp only [reduceCtorEq, ↓reduceIte, add_zero]
  congr 1; omega

lemma spinorTeleWt_succ_true {r j : ℕ} (s : Rˣ) (x : Fin r → Bool)
    (hj2 : 2 ≤ j) (hjr : j < r) (hxj : x ⟨j, hjr⟩ = true) :
    spinorTeleWt r s x (j + 1) =
      ((s ^ 4 : Rˣ) : R) * ((s ^ 4 : Rˣ) : R) * spinorTelePairWt r s x j := by
  unfold spinorTeleWt spinorTelePairWt
  rw [spinorCount_succ_right x hj2 hjr, hxj]
  simp only [↓reduceIte]
  rw [show 2 * (spinorCount r x 2 j + 1) + (r - (j + 1)) =
    ((2 * spinorCount r x 2 j + (r - 1 - j)) + 1) + 1 by omega, spinorJW_succ, spinorJW_succ]
  ring

lemma spinorFpHat01_eq_monomial {r : ℕ} (s : Rˣ) (hr : 2 ≤ r) :
    spinorFpHat r R s 0 1 =
      monomialMat (fun x : Fin r → Bool ↦ x ⟨0, by omega⟩ = true ∧ x ⟨1, hr⟩ = true)
        (spinorSet2 r 0 1 false false) (fun x ↦ spinorTeleWt r s x 2) := by
  rw [spinorFpHat_of_lt s (by omega) hr]
  refine monomialMat_congr (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl) fun x _ ↦ ?_
  unfold spinorTeleWt
  simp only [spinorCount_self, mul_zero, zero_add]
  congr 1

lemma spinorFs0_mul_spinorFs1 {r : ℕ} (s : Rˣ) (hr : 2 ≤ r) :
    spinorFs r R s 0 * spinorFs r R s 1 =
      monomialMat (fun x : Fin r → Bool ↦ x ⟨0, by omega⟩ = true ∧ x ⟨1, hr⟩ = true)
        (spinorSet2 r 0 1 false false) (fun x ↦ spinorTeleWt r s x r) := by
  rw [spinorFs_of_lt s (by omega), spinorFs_of_lt s hr, monomialMat_mul]
  refine monomialMat_congr ?_ ?_ ?_
  · intro x; simp only [spinorSet_apply, show ¬(0 = 1) by omega, ↓reduceIte]; tauto
  · intro x _; funext a; simp only [spinorSet_apply, spinorSet2_apply]
  · intro x _
    unfold spinorTeleWt
    rw [spinorCount_succ_left _ (by omega) hr, spinorSet_apply,
      spinorCount_set_outside x false (Or.inl (by omega))]
    simp only [↓reduceIte, reduceCtorEq, zero_add, Nat.sub_self, add_zero, two_mul, spinorJW_add]

lemma spinorFm0_mul_spinorFpHat1 {r j : ℕ} (s : Rˣ) (hj2 : 2 ≤ j) (hjr : j < r) :
    spinorFm r R s 0 j * spinorFpHat r R s 1 j =
      monomialMat
        (fun x : Fin r → Bool ↦ x ⟨0, by omega⟩ = true ∧ x ⟨1, by omega⟩ = true ∧
          x ⟨j, hjr⟩ = true)
        (spinorSet2 r 0 1 false false) (fun x ↦ spinorTelePairWt r s x j) := by
  rw [spinorFm_of_lt s (by omega) hjr, spinorFpHat_of_lt s (by omega) hjr, monomialMat_mul]
  refine monomialMat_congr ?_ ?_ ?_
  · intro x
    simp only [spinorSet2_apply, show ¬(0 = 1) by omega, show ¬(0 = j) by omega,
      show ¬(j = 1) by omega, ↓reduceIte]
    tauto
  · intro x hx
    funext a; simp only [spinorSet2_apply]
    by_cases h0 : a.1 = 0
    · simp [h0]
    · by_cases h1 : a.1 = 1
      · simp [h1, show ¬(1 = j) by omega]
      · by_cases hj' : a.1 = j
        · simp only [hj', show ¬(j = 0) by omega, show ¬(j = 1) by omega, ↓reduceIte]
          exact ((congrArg x (Fin.ext hj')).trans hx.1.2).symm
        · simp [h0, h1, hj']
  · intro x _
    unfold spinorTelePairWt
    rw [spinorCount_succ_left _ (by omega) (by omega), spinorSet2_apply,
      spinorCount_set2_outside x false false (Or.inl (by omega)) (Or.inr le_rfl)]
    simp only [↓reduceIte, reduceCtorEq, zero_add, ← spinorJW_add,
      show (1 : ℕ) + 1 = 2 from rfl]
    congr 1; omega

lemma spinorFpHat0_mul_spinorFm1 {r j : ℕ} (s : Rˣ) (hj2 : 2 ≤ j) (hjr : j < r) :
    spinorFpHat r R s 0 j * spinorFm r R s 1 j =
      monomialMat
        (fun x : Fin r → Bool ↦ x ⟨0, by omega⟩ = true ∧ x ⟨1, by omega⟩ = true ∧
          x ⟨j, hjr⟩ = false)
        (spinorSet2 r 0 1 false false) (fun x ↦ spinorTelePairWt r s x j) := by
  rw [spinorFpHat_of_lt s (by omega) hjr, spinorFm_of_lt s (by omega) hjr, monomialMat_mul]
  refine monomialMat_congr ?_ ?_ ?_
  · intro x
    simp only [spinorSet2_apply, show ¬(0 = 1) by omega, show ¬(0 = j) by omega,
      show ¬(j = 1) by omega, ↓reduceIte]
    tauto
  · intro x hx
    funext a; simp only [spinorSet2_apply]
    by_cases h0 : a.1 = 0
    · simp [h0]
    · by_cases h1 : a.1 = 1
      · simp [h1, show ¬(1 = j) by omega]
      · by_cases hj' : a.1 = j
        · simp only [hj', show ¬(j = 0) by omega, show ¬(j = 1) by omega, ↓reduceIte]
          exact ((congrArg x (Fin.ext hj')).trans hx.1.2).symm
        · simp [h0, h1, hj']
  · intro x _
    unfold spinorTelePairWt
    rw [spinorCount_succ_left _ (by omega) (by omega), spinorSet2_apply,
      spinorCount_set2_outside x false true (Or.inl (by omega)) (Or.inr le_rfl)]
    simp only [↓reduceIte, reduceCtorEq, zero_add, ← spinorJW_add,
      show (1 : ℕ) + 1 = 2 from rfl]
    congr 1; omega

end Pair01AndTele

/-! ### 3. Rank-Lift Homomorphism `spinorLiftMat` / `spinorLift` -/

section RankLift

variable {R : Type*} [CommRing R]

/-- Equivalence splitting the leading bit `0` from `Fin (r + 1) → Bool`. -/
def spinorConsEquiv (r : ℕ) : Bool × (Fin r → Bool) ≃ (Fin (r + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun b := (b 0, fun a ↦ b a.succ)
  left_inv p := by ext <;> simp
  right_inv b := by funext a; refine Fin.cases ?_ ?_ a <;> simp

/-- Rank-lift embedding a rank-$r$ spinor matrix into rank-$(r + 1)$ as identity on bit `0`. -/
def spinorLiftMat (r : ℕ) (A : Matrix (Fin r → Bool) (Fin r → Bool) R) :
    Matrix (Fin (r + 1) → Bool) (Fin (r + 1) → Bool) R :=
  Matrix.of fun y x ↦ if y 0 = x 0 then A (fun a ↦ y a.succ) (fun a ↦ x a.succ) else 0

/-- Rank-lift embedding a matrix on `ι × (Fin r → Bool)` into `ι × (Fin (r + 1) → Bool)` as
identity on bit `0`. -/
def spinorLift (r : ℕ) {ι : Type}
    (X : Matrix (ι × (Fin r → Bool)) (ι × (Fin r → Bool)) R) :
    Matrix (ι × (Fin (r + 1) → Bool)) (ι × (Fin (r + 1) → Bool)) R :=
  Matrix.of fun y x ↦
    if y.2 0 = x.2 0 then X (y.1, fun a ↦ y.2 a.succ) (x.1, fun a ↦ x.2 a.succ) else 0

@[simp] lemma spinorLiftMat_apply (r : ℕ) (A : Matrix (Fin r → Bool) (Fin r → Bool) R)
    (y x : Fin (r + 1) → Bool) :
    spinorLiftMat r A y x = if y 0 = x 0 then A (fun a ↦ y a.succ) (fun a ↦ x a.succ) else 0 :=
  rfl

@[simp] lemma spinorLift_apply (r : ℕ) {ι : Type}
    (X : Matrix (ι × (Fin r → Bool)) (ι × (Fin r → Bool)) R)
    (y x : ι × (Fin (r + 1) → Bool)) :
    spinorLift r X y x =
      if y.2 0 = x.2 0 then X (y.1, fun a ↦ y.2 a.succ) (x.1, fun a ↦ x.2 a.succ) else 0 :=
  rfl

lemma spinorLiftMat_zero (r : ℕ) :
    spinorLiftMat r (0 : Matrix (Fin r → Bool) (Fin r → Bool) R) = 0 := by
  ext y x; simp

lemma spinorLiftMat_add (r : ℕ) (A B : Matrix (Fin r → Bool) (Fin r → Bool) R) :
    spinorLiftMat r (A + B) = spinorLiftMat r A + spinorLiftMat r B := by
  ext y x; simp only [spinorLiftMat_apply, Matrix.add_apply]; split_ifs <;> simp

lemma spinorLiftMat_smul (r : ℕ) (c : R) (A : Matrix (Fin r → Bool) (Fin r → Bool) R) :
    spinorLiftMat r (c • A) = c • spinorLiftMat r A := by
  ext y x; simp only [spinorLiftMat_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma spinorLiftMat_one (r : ℕ) :
    spinorLiftMat r (1 : Matrix (Fin r → Bool) (Fin r → Bool) R) = 1 := by
  ext y x
  simp only [spinorLiftMat_apply, Matrix.one_apply]
  by_cases h0 : y 0 = x 0
  · have hiff : (fun a : Fin r ↦ y a.succ) = (fun a ↦ x a.succ) ↔ y = x := by
      constructor
      · intro h; funext a; refine Fin.cases h0 (fun b ↦ congrFun h b) a
      · intro h; subst h; rfl
    simp [h0, hiff]
  · have hne : y ≠ x := fun h ↦ h0 (congrFun h 0)
    simp [h0, hne]

lemma spinorLiftMat_mul (r : ℕ) (A B : Matrix (Fin r → Bool) (Fin r → Bool) R) :
    spinorLiftMat r (A * B) = spinorLiftMat r A * spinorLiftMat r B := by
  ext y x
  simp only [spinorLiftMat_apply, Matrix.mul_apply]
  rw [← (spinorConsEquiv r).sum_comp]
  simp only [Fintype.sum_prod_type, spinorConsEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
  by_cases h0 : y 0 = x 0
  · simp only [h0, ↓reduceIte]
    rw [Finset.sum_eq_single (x 0)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [h0, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hy : y 0 = b
    · have hbx : b ≠ x 0 := fun h ↦ h0 (hy.trans h)
      simp [hy, hbx]
    · simp [hy]

lemma spinorLiftMat_map {R' : Type*} [CommRing R'] (φ : R →+* R') (r : ℕ)
    (A : Matrix (Fin r → Bool) (Fin r → Bool) R) :
    (spinorLiftMat r A).map φ = spinorLiftMat r (A.map φ) := by
  ext y x; simp only [Matrix.map_apply, spinorLiftMat_apply]; split_ifs <;> simp

lemma spinorLift_zero (r : ℕ) {ι : Type} :
    spinorLift r (0 : Matrix (ι × (Fin r → Bool)) (ι × (Fin r → Bool)) R) = 0 := by
  ext y x; simp

lemma spinorLift_add (r : ℕ) {ι : Type}
    (X Y : Matrix (ι × (Fin r → Bool)) (ι × (Fin r → Bool)) R) :
    spinorLift r (X + Y) = spinorLift r X + spinorLift r Y := by
  ext y x; simp only [spinorLift_apply, Matrix.add_apply]; split_ifs <;> simp

lemma spinorLift_sub (r : ℕ) {ι : Type}
    (X Y : Matrix (ι × (Fin r → Bool)) (ι × (Fin r → Bool)) R) :
    spinorLift r (X - Y) = spinorLift r X - spinorLift r Y := by
  ext y x; simp only [spinorLift_apply, Matrix.sub_apply]; split_ifs <;> simp

lemma spinorLift_smul (r : ℕ) {ι : Type} (c : R)
    (X : Matrix (ι × (Fin r → Bool)) (ι × (Fin r → Bool)) R) :
    spinorLift r (c • X) = c • spinorLift r X := by
  ext y x; simp only [spinorLift_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma spinorLift_one (r : ℕ) {ι : Type} [DecidableEq ι] :
    spinorLift r (1 : Matrix (ι × (Fin r → Bool)) (ι × (Fin r → Bool)) R) = 1 := by
  ext y x
  simp only [spinorLift_apply, Matrix.one_apply]
  by_cases h0 : y.2 0 = x.2 0
  · have hiff : ((y.1, fun a : Fin r ↦ y.2 a.succ) = (x.1, fun a ↦ x.2 a.succ)) ↔ y = x := by
      constructor
      · intro h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext h1 (funext fun a ↦ Fin.cases h0 (fun b ↦ congrFun h2 b) a)
      · intro h; subst h; rfl
    simp [h0, hiff]
  · have hne : y ≠ x := fun h ↦
      h0 (congrFun (congrArg (fun p : ι × (Fin (r + 1) → Bool) ↦ p.2) h) 0)
    simp [h0, hne]

lemma spinorLift_mul (r : ℕ) {ι : Type} [Fintype ι]
    (X Y : Matrix (ι × (Fin r → Bool)) (ι × (Fin r → Bool)) R) :
    spinorLift r (X * Y) = spinorLift r X * spinorLift r Y := by
  ext y x
  simp only [spinorLift_apply, Matrix.mul_apply]
  rw [← (Equiv.prodCongr (Equiv.refl ι) (spinorConsEquiv r)).sum_comp]
  simp only [Fintype.sum_prod_type, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
    spinorConsEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
  by_cases h0 : y.2 0 = x.2 0
  · simp only [h0, ↓reduceIte]
    refine Finset.sum_congr rfl fun z1 _ ↦ ?_
    rw [Finset.sum_eq_single (x.2 0)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [h0, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun z1 _ ↦ Finset.sum_eq_zero fun b _ ↦
      Finset.sum_eq_zero fun z2 _ ↦ ?_
    by_cases hy : y.2 0 = b
    · have hbx : b ≠ x.2 0 := fun h ↦ h0 (hy.trans h)
      simp [hy, hbx]
    · simp [hy]

lemma spinorLift_sum (r : ℕ) {ι : Type} {α : Type*} (s : Finset α)
    (f : α → Matrix (ι × (Fin r → Bool)) (ι × (Fin r → Bool)) R) :
    spinorLift r (∑ a ∈ s, f a) = ∑ a ∈ s, spinorLift r (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [spinorLift_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, spinorLift_add, ih, Finset.sum_insert ha]

lemma spinorLift_listProd (r : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : List (Matrix (ι × (Fin r → Bool)) (ι × (Fin r → Bool)) R)) :
    spinorLift r L.prod = (L.map (spinorLift r)).prod := by
  induction L with
  | nil => simpa using spinorLift_one (R := R) r (ι := ι)
  | cons a l ih => rw [List.prod_cons, spinorLift_mul, ih, List.map_cons, List.prod_cons]

lemma spinorLift_kronecker (r : ℕ) {ι : Type}
    (A : Matrix ι ι R) (B : Matrix (Fin r → Bool) (Fin r → Bool) R) :
    spinorLift r (Matrix.kroneckerMap (· * ·) A B) =
      Matrix.kroneckerMap (· * ·) A (spinorLiftMat r B) := by
  ext y x
  simp only [spinorLift_apply, Matrix.kroneckerMap_apply, spinorLiftMat_apply]
  split_ifs <;> simp

lemma spinorLift_map {R' : Type*} [CommRing R'] (φ : R →+* R') (r : ℕ) {ι : Type}
    (X : Matrix (ι × (Fin r → Bool)) (ι × (Fin r → Bool)) R) :
    (spinorLift r X).map φ = spinorLift r (X.map φ) := by
  ext y x; simp only [Matrix.map_apply, spinorLift_apply]; split_ifs <;> simp

lemma spinorLiftMat_diagonal {r : ℕ} (d : (Fin r → Bool) → R) :
    spinorLiftMat r (Matrix.diagonal d) = Matrix.diagonal (fun x ↦ d (fun a ↦ x a.succ)) := by
  ext y x
  simp only [spinorLiftMat_apply, Matrix.diagonal_apply]
  by_cases h0 : y 0 = x 0
  · have hiff : (fun a : Fin r ↦ y a.succ) = (fun a ↦ x a.succ) ↔ y = x := by
      constructor
      · intro h; funext a; refine Fin.cases h0 (fun b ↦ congrFun h b) a
      · intro h; subst h; rfl
    simp [h0, hiff]
  · have hne : y ≠ x := fun h ↦ h0 (congrFun h 0)
    simp [h0, hne]

lemma spinorLiftMat_monomialMat {r : ℕ}
    (p : (Fin r → Bool) → Prop) [DecidablePred p]
    (f : (Fin r → Bool) → (Fin r → Bool)) (c : (Fin r → Bool) → R)
    (p' : (Fin (r + 1) → Bool) → Prop) [DecidablePred p']
    (f' : (Fin (r + 1) → Bool) → (Fin (r + 1) → Bool)) (c' : (Fin (r + 1) → Bool) → R)
    (hp : ∀ x, p' x ↔ p (fun a ↦ x a.succ))
    (hf0 : ∀ x, p' x → f' x 0 = x 0)
    (hf : ∀ x, p' x → (fun a ↦ f' x a.succ) = f (fun a ↦ x a.succ))
    (hc : ∀ x, p' x → c' x = c (fun a ↦ x a.succ)) :
    spinorLiftMat r (monomialMat p f c) = monomialMat p' f' c' := by
  ext y x
  simp only [spinorLiftMat_apply, monomialMat_apply]
  by_cases hpx : p' x
  · have hp0 : p (fun a ↦ x a.succ) := (hp x).mp hpx
    have hfx0 : f' x 0 = x 0 := hf0 x hpx
    have hfx : (fun a ↦ f' x a.succ) = f (fun a ↦ x a.succ) := hf x hpx
    have hcx : c' x = c (fun a ↦ x a.succ) := hc x hpx
    by_cases h0 : y 0 = x 0
    · have hiff : (fun a : Fin r ↦ y a.succ) = f (fun a ↦ x a.succ) ↔ y = f' x := by
        rw [← hfx]
        constructor
        · intro h; funext a; exact Fin.cases (h0.trans hfx0.symm) (fun b ↦ congrFun h b) a
        · intro h; subst h; rfl
      simp [h0, hpx, hp0, hiff, hcx]
    · have hne : y ≠ f' x := fun h ↦ h0 ((congrFun h 0).trans hfx0)
      simp [h0, hne]
  · have hp0 : ¬p (fun a ↦ x a.succ) := fun h ↦ hpx ((hp x).mpr h)
    simp [hpx, hp0]

lemma spinorCount_tail {r : ℕ} (b : Fin (r + 1) → Bool) {lo hi : ℕ} (hhi : hi ≤ r) :
    spinorCount r (fun a ↦ b a.succ) lo hi = spinorCount (r + 1) b (lo + 1) (hi + 1) := by
  have hstep : ∀ d, lo + d ≤ r →
      spinorCount r (fun a ↦ b a.succ) lo (lo + d) =
        spinorCount (r + 1) b (lo + 1) (lo + d + 1) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      rw [show lo + (d + 1) = (lo + d) + 1 by omega,
        spinorCount_succ_right _ (by omega) (by omega),
        spinorCount_succ_right b (by omega) (by omega), ih (by omega)]
      rfl
  by_cases hle : hi ≤ lo
  · rw [spinorCount_empty _ hle, spinorCount_empty _ (by omega)]
  · obtain ⟨d, rfl⟩ : ∃ d, hi = lo + d := ⟨hi - lo, by omega⟩
    exact hstep d hhi

lemma spinorLiftMat_soOddE {r k : ℕ} (s : Rˣ) (hk : k < r) :
    spinorLiftMat r (soOddE (SoOddQMod.spinor r R s) k) =
      soOddE (SoOddQMod.spinor (r + 1) R s) (k + 1) := by
  by_cases hkl : k + 1 < r
  · rw [soOddE_spinor_lt s hkl, soOddE_spinor_lt s (by omega : k + 1 + 1 < r + 1)]
    refine spinorLiftMat_monomialMat _ _ _ _ _ _ (fun _ ↦ Iff.rfl)
      (fun x _ ↦ by simp [spinorSet2_apply])
      (fun x _ ↦ by funext a; simp [spinorSet2_apply, Fin.val_succ])
      (fun _ _ ↦ rfl)
  · have hke : k = r - 1 := by omega
    subst hke
    rw [soOddE_spinor_last s (by omega), show r - 1 + 1 = (r + 1) - 1 by omega,
      soOddE_spinor_last s (by omega)]
    refine spinorLiftMat_monomialMat _ _ _ _ _ _
      (fun x ↦ by
        have hidx : (⟨(r + 1) - 1, by omega⟩ : Fin (r + 1)) =
            (⟨r - 1, by omega⟩ : Fin r).succ := Fin.ext (by simp; omega)
        rw [hidx])
      (fun x _ ↦ by simp [spinorSet_apply, show ¬(0 = r) by omega])
      (fun x _ ↦ by
        funext a; simp only [spinorSet_apply, Fin.val_succ, Nat.add_sub_cancel]
        have hiff : a.1 + 1 = r ↔ a.1 = r - 1 := by omega
        simp [hiff])
      (fun _ _ ↦ rfl)

lemma spinorLiftMat_soOddF {r k : ℕ} (s : Rˣ) (hk : k < r) :
    spinorLiftMat r (soOddF (SoOddQMod.spinor r R s) k) =
      soOddF (SoOddQMod.spinor (r + 1) R s) (k + 1) := by
  by_cases hkl : k + 1 < r
  · rw [soOddF_spinor_lt s hkl, soOddF_spinor_lt s (by omega : k + 1 + 1 < r + 1)]
    refine spinorLiftMat_monomialMat _ _ _ _ _ _ (fun _ ↦ Iff.rfl)
      (fun x _ ↦ by simp [spinorSet2_apply])
      (fun x _ ↦ by funext a; simp [spinorSet2_apply, Fin.val_succ])
      (fun _ _ ↦ rfl)
  · have hke : k = r - 1 := by omega
    subst hke
    rw [soOddF_spinor_last s (by omega), show r - 1 + 1 = (r + 1) - 1 by omega,
      soOddF_spinor_last s (by omega)]
    refine spinorLiftMat_monomialMat _ _ _ _ _ _
      (fun x ↦ by
        have hidx : (⟨(r + 1) - 1, by omega⟩ : Fin (r + 1)) =
            (⟨r - 1, by omega⟩ : Fin r).succ := Fin.ext (by simp; omega)
        rw [hidx])
      (fun x _ ↦ by simp [spinorSet_apply, show ¬(0 = r) by omega])
      (fun x _ ↦ by
        funext a; simp only [spinorSet_apply, Fin.val_succ, Nat.add_sub_cancel]
        have hiff : a.1 + 1 = r ↔ a.1 = r - 1 := by omega
        simp [hiff])
      (fun _ _ ↦ rfl)

lemma spinorLiftMat_soOddK {r k : ℕ} (s : Rˣ) (hk : k < r) :
    spinorLiftMat r (soOddK (SoOddQMod.spinor r R s) k) =
      soOddK (SoOddQMod.spinor (r + 1) R s) (k + 1) := by
  by_cases hkl : k + 1 < r
  · rw [soOddK_spinor_lt s hkl, soOddK_spinor_lt s (by omega : k + 1 + 1 < r + 1),
      spinorLiftMat_diagonal]
    rfl
  · have hke : k = r - 1 := by omega
    subst hke
    rw [soOddK_spinor_last s (by omega), show r - 1 + 1 = (r + 1) - 1 by omega,
      soOddK_spinor_last s (by omega), spinorLiftMat_diagonal]
    congr 1; funext x
    have hidx : (⟨(r + 1) - 1, by omega⟩ : Fin (r + 1)) =
        (⟨r - 1, by omega⟩ : Fin r).succ := Fin.ext (by simp; omega)
    rw [hidx]

lemma spinorLiftMat_soOddKInv {r k : ℕ} (s : Rˣ) (hk : k < r) :
    spinorLiftMat r (soOddKInv (SoOddQMod.spinor r R s) k) =
      soOddKInv (SoOddQMod.spinor (r + 1) R s) (k + 1) := by
  by_cases hkl : k + 1 < r
  · rw [soOddKInv_spinor_lt s hkl, soOddKInv_spinor_lt s (by omega : k + 1 + 1 < r + 1),
      spinorLiftMat_diagonal]
    rfl
  · have hke : k = r - 1 := by omega
    subst hke
    rw [soOddKInv_spinor_last s (by omega), show r - 1 + 1 = (r + 1) - 1 by omega,
      soOddKInv_spinor_last s (by omega), spinorLiftMat_diagonal]
    congr 1; funext x
    have hidx : (⟨(r + 1) - 1, by omega⟩ : Fin (r + 1)) =
        (⟨r - 1, by omega⟩ : Fin r).succ := Fin.ext (by simp; omega)
    rw [hidx]

lemma spinorLiftMat_spinorFm {r i j : ℕ} (s : Rˣ) (hij : i < j) (hjr : j < r) :
    spinorLiftMat r (spinorFm r R s i j) = spinorFm (r + 1) R s (i + 1) (j + 1) := by
  rw [spinorFm_of_lt s hij hjr, spinorFm_of_lt s (by omega) (by omega)]
  refine spinorLiftMat_monomialMat _ _ _ _ _ _ (fun _ ↦ Iff.rfl)
    (fun x _ ↦ by simp [spinorSet2_apply])
    (fun x _ ↦ by funext a; simp [spinorSet2_apply, Fin.val_succ])
    (fun x _ ↦ by rw [spinorCount_tail x (by omega)])

lemma spinorLiftMat_spinorFs {r i : ℕ} (s : Rˣ) (hi : i < r) :
    spinorLiftMat r (spinorFs r R s i) = spinorFs (r + 1) R s (i + 1) := by
  rw [spinorFs_of_lt s hi, spinorFs_of_lt s (by omega)]
  refine spinorLiftMat_monomialMat _ _ _ _ _ _ (fun _ ↦ Iff.rfl)
    (fun x _ ↦ by simp [spinorSet_apply])
    (fun x _ ↦ by funext a; simp [spinorSet_apply, Fin.val_succ])
    (fun x _ ↦ by rw [spinorCount_tail x le_rfl])

lemma spinorLiftMat_spinorFpHat {r i j : ℕ} (s : Rˣ) (hij : i < j) (hjr : j < r) :
    spinorLiftMat r (spinorFpHat r R s i j) = spinorFpHat (r + 1) R s (i + 1) (j + 1) := by
  rw [spinorFpHat_of_lt s hij hjr, spinorFpHat_of_lt s (by omega) (by omega)]
  refine spinorLiftMat_monomialMat _ _ _ _ _ _ (fun _ ↦ Iff.rfl)
    (fun x _ ↦ by simp [spinorSet2_apply])
    (fun x _ ↦ by funext a; simp [spinorSet2_apply, Fin.val_succ])
    (fun x _ ↦ by
      rw [spinorCount_tail x (by omega)]
      congr 2; omega)

private lemma spinorLiftMat_twice_comm_swap01 {r : ℕ} (u v : Bool)
    (B : Matrix (Fin r → Bool) (Fin r → Bool) R) :
    let M : Matrix (Fin (r + 2) → Bool) (Fin (r + 2) → Bool) R :=
      monomialMat
        (fun x : Fin (r + 2) → Bool ↦ x ⟨0, by omega⟩ = u ∧ x ⟨1, by omega⟩ = v)
        (spinorSet2 (r + 2) 0 1 v u) (fun _ ↦ (1 : R))
    spinorLiftMat (r + 1) (spinorLiftMat r B) * M =
      M * spinorLiftMat (r + 1) (spinorLiftMat r B) := by
  dsimp only
  ext y x
  simp only [Matrix.mul_apply, spinorLiftMat_apply, monomialMat_apply, Fin.succ_zero_eq_one]
  have h0_eq : (⟨0, by omega⟩ : Fin (r + 2)) = 0 := rfl
  have h1_eq : (⟨1, by omega⟩ : Fin (r + 2)) = 1 := rfl
  simp only [h0_eq, h1_eq]
  rw [Finset.sum_eq_single (spinorSet2 (r + 2) 0 1 v u x),
    Finset.sum_eq_single (spinorSet2 (r + 2) 0 1 u v y)]
  · have htail_x : (fun a : Fin r ↦ spinorSet2 (r + 2) 0 1 v u x a.succ.succ) =
        fun a ↦ x a.succ.succ := by
      funext a; simp [spinorSet2_apply, Fin.val_succ]
    have htail_y : (fun a : Fin r ↦ spinorSet2 (r + 2) 0 1 u v y a.succ.succ) =
        fun a ↦ y a.succ.succ := by
      funext a; simp [spinorSet2_apply, Fin.val_succ]
    have hy_iff :
        y = spinorSet2 (r + 2) 0 1 v u (spinorSet2 (r + 2) 0 1 u v y) ↔
          y 0 = v ∧ y 1 = u := by
      constructor
      · intro h
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp only [spinorSet2_apply, Fin.val_zero, Fin.val_one, show ¬(1 = 0) by omega,
          ↓reduceIte] at h0 h1
        exact ⟨h0, h1⟩
      · rintro ⟨hy0, hy1⟩; symm; funext a; simp only [spinorSet2_apply]
        by_cases h0 : a.1 = 0
        · simp only [h0, ↓reduceIte]; exact ((congrArg y (Fin.ext h0)).trans hy0).symm
        · by_cases h1 : a.1 = 1
          · simp only [h1, show ¬(1 = 0) by omega, ↓reduceIte]
            exact ((congrArg y (Fin.ext h1)).trans hy1).symm
          · simp [h0, h1]
    rw [htail_x, htail_y]
    simp only [spinorSet2_apply, show (0 : Fin (r + 2)).1 = 0 from rfl,
      show (1 : Fin (r + 2)).1 = 1 from rfl, show ¬(1 = 0) by omega, ↓reduceIte, hy_iff]
    simp only [eq_comm (a := u) (b := x 0), eq_comm (a := v) (b := x 1)]
    by_cases h0 : x 0 = u <;> by_cases h1 : x 1 = v <;>
      by_cases h2 : y 0 = v <;> by_cases h3 : y 1 = u <;>
      simp [h0, h1, h2, h3]
  · intro z _ hz
    have hne : ¬((z 0 = u ∧ z 1 = v) ∧ y = spinorSet2 (r + 2) 0 1 v u z) := by
      rintro ⟨⟨hz0, hz1⟩, rfl⟩; apply hz
      funext a; simp only [spinorSet2_apply]
      by_cases h0 : a.1 = 0
      · simp only [h0, ↓reduceIte]; exact (congrArg z (Fin.ext h0)).trans hz0
      · by_cases h1 : a.1 = 1
        · simp only [h1, show ¬(1 = 0) by omega, ↓reduceIte]
          exact (congrArg z (Fin.ext h1)).trans hz1
        · simp [h0, h1]
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro z _ hz
    have hne : ¬((x 0 = u ∧ x 1 = v) ∧ z = spinorSet2 (r + 2) 0 1 v u x) := fun h ↦ hz h.2
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma spinorLiftMat_twice_comm_e0 {r : ℕ} (s : Rˣ)
    (B : Matrix (Fin r → Bool) (Fin r → Bool) R) :
    spinorLiftMat (r + 1) (spinorLiftMat r B) * soOddE (SoOddQMod.spinor (r + 2) R s) 0 =
      soOddE (SoOddQMod.spinor (r + 2) R s) 0 * spinorLiftMat (r + 1) (spinorLiftMat r B) := by
  rw [soOddE_spinor_lt s (by omega : 0 + 1 < r + 2)]
  exact spinorLiftMat_twice_comm_swap01 false true B

lemma spinorLiftMat_twice_comm_f0 {r : ℕ} (s : Rˣ)
    (B : Matrix (Fin r → Bool) (Fin r → Bool) R) :
    spinorLiftMat (r + 1) (spinorLiftMat r B) * soOddF (SoOddQMod.spinor (r + 2) R s) 0 =
      soOddF (SoOddQMod.spinor (r + 2) R s) 0 * spinorLiftMat (r + 1) (spinorLiftMat r B) := by
  rw [soOddF_spinor_lt s (by omega : 0 + 1 < r + 2)]
  exact spinorLiftMat_twice_comm_swap01 true false B

lemma spinorLiftMat_twice_comm_k0 {r : ℕ} (s : Rˣ)
    (B : Matrix (Fin r → Bool) (Fin r → Bool) R) :
    spinorLiftMat (r + 1) (spinorLiftMat r B) * soOddK (SoOddQMod.spinor (r + 2) R s) 0 =
      soOddK (SoOddQMod.spinor (r + 2) R s) 0 * spinorLiftMat (r + 1) (spinorLiftMat r B) := by
  rw [soOddK_spinor_lt s (by omega : 0 + 1 < r + 2)]
  ext y x
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, spinorLiftMat_apply, Fin.succ_zero_eq_one]
  have h0_eq : (⟨0, by omega⟩ : Fin (r + 2)) = 0 := rfl
  have h1_eq : (⟨1, by omega⟩ : Fin (r + 2)) = 1 := rfl
  simp only [h0_eq, h1_eq]
  by_cases h0 : y 0 = x 0
  · by_cases h1 : y 1 = x 1
    · simp only [h0, h1, ↓reduceIte]; ring
    · simp [h0, h1]
  · simp [h0]

end RankLift

end CategoryTheory
