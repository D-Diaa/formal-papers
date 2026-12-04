/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddLagrange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Explicit Vector-Representation Witness and Invariant Form on $S^{\otimes 2}$

This file constructs explicit highest- and lowest-weight vectors `soOddVecHw` and `soOddVecLw`
in the $V(\Lambda^1)$ summand of $S^{\otimes 2}$ over any commutative ring `(R, s)`, together with
the nondegenerate $U_q(\mathfrak{so}_{2r+1})$-invariant bilinear form `spinorPow2Form` induced by
`spinorPowEps`, and proves that their pairing is nonzero at every WZW root of unity
$s_0 = \exp(\pi i / (4(k + 2r - 1)))$ ($r \ge 2, k \ge 1$).
-/

@[expose] public section

namespace CategoryTheory

open scoped Matrix Kronecker

section VectorWitness

/-- Flip coordinate 0 of a spinor bitstring `b : Fin r → Bool`. -/
def flip0 (r : ℕ) (b : Fin r → Bool) : Fin r → Bool :=
  fun a ↦ if a.1 = 0 then !(b a) else b a

lemma flip0_involutive (r : ℕ) (b : Fin r → Bool) : flip0 r (flip0 r b) = b := by
  ext a; simp only [flip0]; split_ifs <;> simp

lemma flip0_zero {r : ℕ} (hr : 1 ≤ r) (b : Fin r → Bool) :
    flip0 r b ⟨0, hr⟩ = !(b ⟨0, hr⟩) := by
  simp [flip0]

lemma flip0_ne_zero {r : ℕ} (b : Fin r → Bool) {a : Fin r} (ha : a.1 ≠ 0) :
    flip0 r b a = b a := by
  simp [flip0, ha]

private lemma spinorE_preserves_zero {r : ℕ} (hr : 1 ≤ r) {R : Type*} [CommRing R]
    {i : Fin r} (hi : i.1 ≠ 0) {y x : Fin r → Bool}
    (h : spinorE r R i y x ≠ 0) : y ⟨0, hr⟩ = x ⟨0, hr⟩ := by
  by_cases hlt : i.1 + 1 < r
  · rw [spinorE_apply_lt r R i hlt] at h
    have hy : y = spinorSwap r i hlt x := by
      by_contra hne; exact h (by simp [hne])
    rw [hy, spinorSwap_apply]
    have h0 : (0 : ℕ) ≠ i.1 := hi.symm
    simp [h0]
  · rw [spinorE_apply_last r R i hlt] at h
    have hy : y = spinorFlip r i x := by
      by_contra hne; exact h (by simp [hne])
    rw [hy, spinorFlip_apply]
    have h0 : (⟨0, hr⟩ : Fin r) ≠ i := fun hEq ↦ hi (congrArg Fin.val hEq).symm
    simp [h0]

private lemma spinorF_preserves_zero {r : ℕ} (hr : 1 ≤ r) {R : Type*} [CommRing R]
    {i : Fin r} (hi : i.1 ≠ 0) {y x : Fin r → Bool}
    (h : spinorF r R i y x ≠ 0) : y ⟨0, hr⟩ = x ⟨0, hr⟩ := by
  by_cases hlt : i.1 + 1 < r
  · rw [spinorF_apply_lt r R i hlt] at h
    have hy : y = spinorSwap r i hlt x := by
      by_contra hne; exact h (by simp [hne])
    rw [hy, spinorSwap_apply]
    have h0 : (0 : ℕ) ≠ i.1 := hi.symm
    simp [h0]
  · rw [spinorF_apply_last r R i hlt] at h
    have hy : y = spinorFlip r i x := by
      by_contra hne; exact h (by simp [hne])
    rw [hy, spinorFlip_apply]
    have h0 : (⟨0, hr⟩ : Fin r) ≠ i := fun hEq ↦ hi (congrArg Fin.val hEq).symm
    simp [h0]

private lemma spinorE_flip0 {r : ℕ} {R : Type*} [CommRing R] {i : Fin r} (hi : i.1 ≠ 0)
    (y x : Fin r → Bool) :
    spinorE r R i (flip0 r y) (flip0 r x) = spinorE r R i y x := by
  by_cases hlt : i.1 + 1 < r
  · rw [spinorE_apply_lt r R i hlt, spinorE_apply_lt r R i hlt]
    have hi1 : (⟨i.1 + 1, hlt⟩ : Fin r).1 ≠ 0 := by dsimp; omega
    have hsw : flip0 r (spinorSwap r i hlt x) = spinorSwap r i hlt (flip0 r x) := by
      ext a; simp only [flip0, spinorSwap_apply]
      by_cases ha0 : a.1 = 0
      · have h0 : (0 : ℕ) ≠ i.1 := hi.symm
        simp [ha0, h0]
      · simp [ha0]
    have heq : flip0 r y = spinorSwap r i hlt (flip0 r x) ↔ y = spinorSwap r i hlt x := by
      rw [← hsw]
      exact ⟨fun h ↦ by simpa [flip0_involutive] using congrArg (flip0 r) h,
        fun h ↦ congrArg (flip0 r) h⟩
    simp [flip0_ne_zero _ hi, flip0_ne_zero _ hi1, heq]
  · rw [spinorE_apply_last r R i hlt, spinorE_apply_last r R i hlt]
    have hfl : flip0 r (spinorFlip r i x) = spinorFlip r i (flip0 r x) := by
      ext a; simp only [flip0, spinorFlip_apply]
      by_cases ha0 : a.1 = 0
      · have hne : a ≠ i := fun h ↦ hi (h ▸ ha0)
        simp [ha0, hne]
      · simp [ha0]
    have heq : flip0 r y = spinorFlip r i (flip0 r x) ↔ y = spinorFlip r i x := by
      rw [← hfl]
      exact ⟨fun h ↦ by simpa [flip0_involutive] using congrArg (flip0 r) h,
        fun h ↦ congrArg (flip0 r) h⟩
    simp [flip0_ne_zero _ hi, heq]

private lemma spinorF_flip0 {r : ℕ} {R : Type*} [CommRing R] {i : Fin r} (hi : i.1 ≠ 0)
    (y x : Fin r → Bool) :
    spinorF r R i (flip0 r y) (flip0 r x) = spinorF r R i y x := by
  by_cases hlt : i.1 + 1 < r
  · rw [spinorF_apply_lt r R i hlt, spinorF_apply_lt r R i hlt]
    have hi1 : (⟨i.1 + 1, hlt⟩ : Fin r).1 ≠ 0 := by dsimp; omega
    have hsw : flip0 r (spinorSwap r i hlt x) = spinorSwap r i hlt (flip0 r x) := by
      ext a; simp only [flip0, spinorSwap_apply]
      by_cases ha0 : a.1 = 0
      · have h0 : (0 : ℕ) ≠ i.1 := hi.symm
        simp [ha0, h0]
      · simp [ha0]
    have heq : flip0 r y = spinorSwap r i hlt (flip0 r x) ↔ y = spinorSwap r i hlt x := by
      rw [← hsw]
      exact ⟨fun h ↦ by simpa [flip0_involutive] using congrArg (flip0 r) h,
        fun h ↦ congrArg (flip0 r) h⟩
    simp [flip0_ne_zero _ hi, flip0_ne_zero _ hi1, heq]
  · rw [spinorF_apply_last r R i hlt, spinorF_apply_last r R i hlt]
    have hfl : flip0 r (spinorFlip r i x) = spinorFlip r i (flip0 r x) := by
      ext a; simp only [flip0, spinorFlip_apply]
      by_cases ha0 : a.1 = 0
      · have hne : a ≠ i := fun h ↦ hi (h ▸ ha0)
        simp [ha0, hne]
      · simp [ha0]
    have heq : flip0 r y = spinorFlip r i (flip0 r x) ↔ y = spinorFlip r i x := by
      rw [← hfl]
      exact ⟨fun h ↦ by simpa [flip0_involutive] using congrArg (flip0 r) h,
        fun h ↦ congrArg (flip0 r) h⟩
    simp [flip0_ne_zero _ hi, heq]

/-- Explicit highest-weight vector of $V(\Lambda^1)$ inside $S^{\otimes 2}$ over any `(R, s)`. -/
def soOddVecHw (r : ℕ) (hr : 1 ≤ r) {R : Type*} [CommRing R] (s : Rˣ) :
    (Fin 2 → Fin r → Bool) → R :=
  fun x ↦
    if x 0 = flip0 r (spinorNotEquiv r (x 1)) ∧ x 1 ⟨0, hr⟩ = true then
      (((spinorDualCoeff r s (x 1))⁻¹ : Rˣ) : R)
    else 0

/-- Explicit lowest-weight vector of $V(\Lambda^1)$ inside $S^{\otimes 2}$ over any `(R, s)`. -/
def soOddVecLw (r : ℕ) (hr : 1 ≤ r) {R : Type*} [CommRing R] (s : Rˣ) :
    (Fin 2 → Fin r → Bool) → R :=
  fun x ↦
    if x 0 = flip0 r (spinorNotEquiv r (x 1)) ∧ x 1 ⟨0, hr⟩ = false then
      (((spinorDualCoeff r s (x 1))⁻¹ : Rˣ) : R)
    else 0

lemma soOddVecHw_map {r : ℕ} (hr : 1 ≤ r) {R R' : Type*} [CommRing R] [CommRing R']
    (φ : R →+* R') {s : Rˣ} {s' : R'ˣ} (hs : Units.map φ.toMonoidHom s = s')
    (x : Fin 2 → Fin r → Bool) :
    φ (soOddVecHw r hr s x) = soOddVecHw r hr s' x := by
  subst hs
  simp only [soOddVecHw]
  split_ifs
  · rw [← spinorDualCoeff_map r φ s (x 1), ← map_inv]; rfl
  · exact map_zero φ

lemma soOddVecLw_map {r : ℕ} (hr : 1 ≤ r) {R R' : Type*} [CommRing R] [CommRing R']
    (φ : R →+* R') {s : Rˣ} {s' : R'ˣ} (hs : Units.map φ.toMonoidHom s = s')
    (x : Fin 2 → Fin r → Bool) :
    φ (soOddVecLw r hr s x) = soOddVecLw r hr s' x := by
  subst hs
  simp only [soOddVecLw]
  split_ifs
  · rw [← spinorDualCoeff_map r φ s (x 1), ← map_inv]; rfl
  · exact map_zero φ

lemma soOddVecHw_ne_zero {r : ℕ} (hr : 1 ≤ r) {R : Type*} [CommRing R] [Nontrivial R]
    (s : Rˣ) : soOddVecHw r hr s ≠ 0 := by
  intro h0
  let x : Fin 2 → Fin r → Bool :=
    Fin.cons (flip0 r (spinorNotEquiv r (fun _ ↦ true))) (Fin.cons (fun _ ↦ true) finZeroElim)
  have hx := congrFun h0 x
  simp only [soOddVecHw, x, Fin.cons_zero, Fin.cons_one, and_self, ↓reduceIte,
    Pi.zero_apply] at hx
  exact Units.ne_zero _ hx

private lemma spinorPow2_eOp_apply {r : ℕ} {R : Type*} [CommRing R] (s : Rˣ) (i : Fin r)
    (y x : Fin 2 → Fin r → Bool) :
    (SoOddQMod.spinorPow r R s 2).eOp i y x =
      spinorE r R i (y 0) (x 0) * (SoOddQMod.spinor r R s).kOp i (y 1) (x 1) +
        (if y 0 = x 0 then 1 else 0) * spinorE r R i (y 1) (x 1) := by
  have h2 := SoOddQMod.spinorPow_succ_eOp r R s 1 i y x
  have h1 := SoOddQMod.spinorPow_succ_eOp r R s 0 i
    (fun j ↦ y j.castSucc) (fun j ↦ x j.castSucc)
  have h0 : (SoOddQMod.spinorPow r R s 0).eOp i = 0 := SoOddQMod.spinorPow_zero_eOp r R s i
  have heq : (fun j : Fin 0 ↦ y j.castSucc.castSucc) =
      (fun j : Fin 0 ↦ x j.castSucc.castSucc) := Subsingleton.elim _ _
  have h1' : (SoOddQMod.spinorPow r R s 1).eOp i (fun j ↦ y j.castSucc) (fun j ↦ x j.castSucc) =
      spinorE r R i (y 0) (x 0) := by
    simpa [h0, heq] using h1
  have h0eq : ((fun j : Fin 1 ↦ y j.castSucc) = (fun j : Fin 1 ↦ x j.castSucc)) ↔ y 0 = x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun j ↦ by rw [Subsingleton.elim j 0]; exact h⟩
  simpa [h1', h0eq] using h2

private lemma spinorPow2_fOp_apply {r : ℕ} {R : Type*} [CommRing R] (s : Rˣ) (i : Fin r)
    (y x : Fin 2 → Fin r → Bool) :
    (SoOddQMod.spinorPow r R s 2).fOp i y x =
      spinorF r R i (y 0) (x 0) * (if y 1 = x 1 then 1 else 0) +
        (SoOddQMod.spinor r R s).kInvOp i (y 0) (x 0) * spinorF r R i (y 1) (x 1) := by
  have h2 := SoOddQMod.spinorPow_succ_fOp r R s 1 i y x
  have h1 := SoOddQMod.spinorPow_succ_fOp r R s 0 i
    (fun j ↦ y j.castSucc) (fun j ↦ x j.castSucc)
  have h0 : (SoOddQMod.spinorPow r R s 0).fOp i = 0 := SoOddQMod.spinorPow_zero_fOp r R s i
  have hk0 : (SoOddQMod.spinorPow r R s 0).kInvOp i
      (fun j : Fin 0 ↦ y j.castSucc.castSucc) (fun j : Fin 0 ↦ x j.castSucc.castSucc) = 1 := by
    have heq : (fun j : Fin 0 ↦ y j.castSucc.castSucc) =
        (fun j : Fin 0 ↦ x j.castSucc.castSucc) := Subsingleton.elim _ _
    rw [heq, SoOddQMod.kInvOp_apply]
    simp only [↓reduceIte, SoOddQMod.spinorPow_wt, Finset.univ_eq_empty, Finset.sum_empty,
      soOddKExp_zero, neg_zero, zpow_zero, Units.val_one]
  have h1' : (SoOddQMod.spinorPow r R s 1).fOp i (fun j ↦ y j.castSucc) (fun j ↦ x j.castSucc) =
      spinorF r R i (y 0) (x 0) := by
    simpa [h0, hk0] using h1
  have hk1 : (SoOddQMod.spinorPow r R s 1).kInvOp i
      (fun j ↦ y j.castSucc) (fun j ↦ x j.castSucc) =
      (SoOddQMod.spinor r R s).kInvOp i (y 0) (x 0) := by
    simp only [SoOddQMod.kInvOp_apply, SoOddQMod.spinorPow_wt, Fin.sum_univ_one,
      SoOddQMod.spinor_wt]
    have h0eq :
        ((fun j : Fin 1 ↦ y j.castSucc) = (fun j : Fin 1 ↦ x j.castSucc)) ↔ y 0 = x 0 :=
      ⟨fun h ↦ congrFun h 0,
        fun h ↦ funext fun j ↦ by rw [Subsingleton.elim j 0]; exact h⟩
    simp [h0eq]
  simpa [h1', hk1] using h2

private lemma spinorEta_e_identity {r : ℕ} {R : Type*} [CommRing R] (s : Rˣ) (i : Fin r)
    (b c : Fin r → Bool) :
    spinorE r R i b (spinorNotEquiv r c) *
        ((((s ^ 2) ^ soOddKExp r i (spinorWt r c) : Rˣ) : R) *
          (((spinorDualCoeff r s c)⁻¹ : Rˣ) : R)) +
      spinorE r R i c (spinorNotEquiv r b) *
        (((spinorDualCoeff r s (spinorNotEquiv r b))⁻¹ : Rˣ) : R) = 0 := by
  have hcomm := congrArg (fun M : Matrix _ _ R ↦ M (b, c) PUnit.unit) ((spinorEta r R s).comm_e i)
  have hL :
      ((spinorEta r R s).toMatrix * (SoOddQMod.trivial r R s).eOp i) (b, c) PUnit.unit = 0 := by
    have h0 : (SoOddQMod.trivial r R s).eOp i = 0 := rfl
    rw [h0, Matrix.mul_zero]; rfl
  rw [hL] at hcomm
  symm at hcomm
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at hcomm
  have hterm : ∀ x₁ x₂ : Fin r → Bool,
      ((SoOddQMod.spinor r R s).tensor (SoOddQMod.spinor r R s)).eOp i (b, c) (x₁, x₂) *
        (spinorEta r R s).toMatrix (x₁, x₂) PUnit.unit =
      (if x₂ = c ∧ x₁ = spinorNotEquiv r c then
        spinorE r R i b (spinorNotEquiv r c) *
          ((((s ^ 2) ^ soOddKExp r i (spinorWt r c) : Rˣ) : R) *
            (((spinorDualCoeff r s c)⁻¹ : Rˣ) : R))
      else 0) +
      (if x₁ = b ∧ x₂ = spinorNotEquiv r b then
        spinorE r R i c (spinorNotEquiv r b) *
          (((spinorDualCoeff r s (spinorNotEquiv r b))⁻¹ : Rˣ) : R)
      else 0) := fun x₁ x₂ ↦ by
    rw [SoOddQMod.tensor_eOp_apply, SoOddQMod.spinor_eOp, SoOddQMod.kOp_apply,
      SoOddQMod.spinor_wt, spinorEta_toMatrix]
    by_cases hx1 : x₁ = spinorNotEquiv r x₂
    · have hiff2 : x₂ = spinorNotEquiv r x₁ := by
        rw [hx1]; exact ((spinorNotEquiv r).left_inv x₂).symm
      by_cases h1 : x₁ = b <;> by_cases h2 : x₂ = c
      · subst h1; subst h2
        simp only [eq_true hx1, eq_true hiff2, and_self, ↓reduceIte]
        rw [← hx1, ← hiff2]
        ring
      · subst h1
        have hne_c : c ≠ x₂ := Ne.symm h2
        have h1f : ¬(x₂ = c ∧ x₁ = spinorNotEquiv r c) := fun h ↦ h2 h.1
        simp only [eq_false hne_c, eq_true hx1, eq_false h1f, eq_true hiff2, and_self, ↓reduceIte]
        rw [← hiff2]
        ring
      · subst h2
        have hne_b : b ≠ x₁ := Ne.symm h1
        have h2f : ¬(x₁ = b ∧ x₂ = spinorNotEquiv r b) := fun h ↦ h1 h.1
        simp only [eq_false hne_b, eq_true hx1, eq_false h2f, and_self, ↓reduceIte]
        rw [← hx1]
        ring
      · have hne_b : b ≠ x₁ := Ne.symm h1
        have hne_c : c ≠ x₂ := Ne.symm h2
        have h1f : ¬(x₂ = c ∧ x₁ = spinorNotEquiv r c) := fun h ↦ h2 h.1
        have h2f : ¬(x₁ = b ∧ x₂ = spinorNotEquiv r b) := fun h ↦ h1 h.1
        simp only [eq_false hne_c, eq_false hne_b, eq_true hx1, eq_false h1f, eq_false h2f,
          ↓reduceIte]
        ring
    · have hne2 : ¬(x₁ = b ∧ x₂ = spinorNotEquiv r b) := fun ⟨ha, hb⟩ ↦ by
        apply hx1; rw [ha, hb]; exact ((spinorNotEquiv r).left_inv b).symm
      have hne1 : ¬(x₂ = c ∧ x₁ = spinorNotEquiv r c) := fun ⟨ha, hb⟩ ↦ hx1 (ha ▸ hb)
      simp [hx1, hne1, hne2]
  simp_rw [hterm, Finset.sum_add_distrib] at hcomm
  rw [Finset.sum_comm
    (f := fun x₁ x₂ ↦ if x₂ = c ∧ x₁ = spinorNotEquiv r c then _ else 0)] at hcomm
  have hs1 : ∑ x₂ : Fin r → Bool, ∑ x₁ : Fin r → Bool,
      (if x₂ = c ∧ x₁ = spinorNotEquiv r c then
        spinorE r R i b (spinorNotEquiv r c) *
          ((((s ^ 2) ^ soOddKExp r i (spinorWt r c) : Rˣ) : R) *
            (((spinorDualCoeff r s c)⁻¹ : Rˣ) : R))
      else 0) =
      spinorE r R i b (spinorNotEquiv r c) *
        ((((s ^ 2) ^ soOddKExp r i (spinorWt r c) : Rˣ) : R) *
          (((spinorDualCoeff r s c)⁻¹ : Rˣ) : R)) := by
    rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single (spinorNotEquiv r c)]
      · simp
      · intro x₁ _ hx₁; simp [hx₁]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x₂ _ hx₂; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hx₂]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hs2 : ∑ x₁ : Fin r → Bool, ∑ x₂ : Fin r → Bool,
      (if x₁ = b ∧ x₂ = spinorNotEquiv r b then
        spinorE r R i c (spinorNotEquiv r b) *
          (((spinorDualCoeff r s (spinorNotEquiv r b))⁻¹ : Rˣ) : R)
      else 0) =
      spinorE r R i c (spinorNotEquiv r b) *
        (((spinorDualCoeff r s (spinorNotEquiv r b))⁻¹ : Rˣ) : R) := by
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single (spinorNotEquiv r b)]
      · simp
      · intro x₂ _ hx₂; simp [hx₂]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x₁ _ hx₁; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hx₁]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rwa [hs1, hs2] at hcomm

private lemma spinorEta_f_identity {r : ℕ} {R : Type*} [CommRing R] (s : Rˣ) (i : Fin r)
    (b c : Fin r → Bool) :
    spinorF r R i b (spinorNotEquiv r c) * (((spinorDualCoeff r s c)⁻¹ : Rˣ) : R) +
      (((s ^ 2) ^ (-soOddKExp r i (spinorWt r b)) : Rˣ) : R) *
        spinorF r R i c (spinorNotEquiv r b) *
        (((spinorDualCoeff r s (spinorNotEquiv r b))⁻¹ : Rˣ) : R) = 0 := by
  have hcomm := congrArg (fun M : Matrix _ _ R ↦ M (b, c) PUnit.unit) ((spinorEta r R s).comm_f i)
  have hL :
      ((spinorEta r R s).toMatrix * (SoOddQMod.trivial r R s).fOp i) (b, c) PUnit.unit = 0 := by
    have h0 : (SoOddQMod.trivial r R s).fOp i = 0 := rfl
    rw [h0, Matrix.mul_zero]; rfl
  rw [hL] at hcomm
  symm at hcomm
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at hcomm
  have hterm : ∀ x₁ x₂ : Fin r → Bool,
      ((SoOddQMod.spinor r R s).tensor (SoOddQMod.spinor r R s)).fOp i (b, c) (x₁, x₂) *
        (spinorEta r R s).toMatrix (x₁, x₂) PUnit.unit =
      (if x₂ = c ∧ x₁ = spinorNotEquiv r c then
        spinorF r R i b (spinorNotEquiv r c) * (((spinorDualCoeff r s c)⁻¹ : Rˣ) : R)
      else 0) +
      (if x₁ = b ∧ x₂ = spinorNotEquiv r b then
        (((s ^ 2) ^ (-soOddKExp r i (spinorWt r b)) : Rˣ) : R) *
          spinorF r R i c (spinorNotEquiv r b) *
          (((spinorDualCoeff r s (spinorNotEquiv r b))⁻¹ : Rˣ) : R)
      else 0) := fun x₁ x₂ ↦ by
    rw [SoOddQMod.tensor_fOp_apply, SoOddQMod.spinor_fOp, SoOddQMod.kInvOp_apply,
      SoOddQMod.spinor_wt, spinorEta_toMatrix]
    by_cases hx1 : x₁ = spinorNotEquiv r x₂
    · have hiff2 : x₂ = spinorNotEquiv r x₁ := by
        rw [hx1]; exact ((spinorNotEquiv r).left_inv x₂).symm
      by_cases h1 : x₁ = b <;> by_cases h2 : x₂ = c
      · subst h1; subst h2
        simp only [eq_true hx1, eq_true hiff2, and_self, ↓reduceIte]
        rw [← hx1, ← hiff2]
        ring
      · subst h1
        have hne_c : c ≠ x₂ := Ne.symm h2
        have h1f : ¬(x₂ = c ∧ x₁ = spinorNotEquiv r c) := fun h ↦ h2 h.1
        simp only [eq_false hne_c, eq_true hx1, eq_false h1f, eq_true hiff2, and_self, ↓reduceIte]
        rw [← hiff2]
        ring
      · subst h2
        have hne_b : b ≠ x₁ := Ne.symm h1
        have h2f : ¬(x₁ = b ∧ x₂ = spinorNotEquiv r b) := fun h ↦ h1 h.1
        simp only [eq_false hne_b, eq_true hx1, eq_false h2f, and_self, ↓reduceIte]
        rw [← hx1]
        ring
      · have hne_b : b ≠ x₁ := Ne.symm h1
        have hne_c : c ≠ x₂ := Ne.symm h2
        have h1f : ¬(x₂ = c ∧ x₁ = spinorNotEquiv r c) := fun h ↦ h2 h.1
        have h2f : ¬(x₁ = b ∧ x₂ = spinorNotEquiv r b) := fun h ↦ h1 h.1
        simp only [eq_false hne_c, eq_false hne_b, eq_true hx1, eq_false h1f, eq_false h2f,
          ↓reduceIte]
        ring
    · have hne2 : ¬(x₁ = b ∧ x₂ = spinorNotEquiv r b) := fun ⟨ha, hb⟩ ↦ by
        apply hx1; rw [ha, hb]; exact ((spinorNotEquiv r).left_inv b).symm
      have hne1 : ¬(x₂ = c ∧ x₁ = spinorNotEquiv r c) := fun ⟨ha, hb⟩ ↦ hx1 (ha ▸ hb)
      simp [hx1, hne1, hne2]
  simp_rw [hterm, Finset.sum_add_distrib] at hcomm
  rw [Finset.sum_comm
    (f := fun x₁ x₂ ↦ if x₂ = c ∧ x₁ = spinorNotEquiv r c then _ else 0)] at hcomm
  have hs1 : ∑ x₂ : Fin r → Bool, ∑ x₁ : Fin r → Bool,
      (if x₂ = c ∧ x₁ = spinorNotEquiv r c then
        spinorF r R i b (spinorNotEquiv r c) * (((spinorDualCoeff r s c)⁻¹ : Rˣ) : R)
      else 0) =
      spinorF r R i b (spinorNotEquiv r c) * (((spinorDualCoeff r s c)⁻¹ : Rˣ) : R) := by
    rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single (spinorNotEquiv r c)]
      · simp
      · intro x₁ _ hx₁; simp [hx₁]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x₂ _ hx₂; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hx₂]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hs2 : ∑ x₁ : Fin r → Bool, ∑ x₂ : Fin r → Bool,
      (if x₁ = b ∧ x₂ = spinorNotEquiv r b then
        (((s ^ 2) ^ (-soOddKExp r i (spinorWt r b)) : Rˣ) : R) *
          spinorF r R i c (spinorNotEquiv r b) *
          (((spinorDualCoeff r s (spinorNotEquiv r b))⁻¹ : Rˣ) : R)
      else 0) =
      (((s ^ 2) ^ (-soOddKExp r i (spinorWt r b)) : Rˣ) : R) *
        spinorF r R i c (spinorNotEquiv r b) *
        (((spinorDualCoeff r s (spinorNotEquiv r b))⁻¹ : Rˣ) : R) := by
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single (spinorNotEquiv r b)]
      · simp
      · intro x₂ _ hx₂; simp [hx₂]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x₁ _ hx₁; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hx₁]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rwa [hs1, hs2] at hcomm

private lemma spinorNot_involutive {r : ℕ} (x : Fin r → Bool) :
    spinorNotEquiv r (spinorNotEquiv r x) = x :=
  (spinorNotEquiv r).left_inv x

private lemma fin2_sum {α M : Type*} [Fintype α] [AddCommMonoid M] (f : (Fin 2 → α) → M) :
    ∑ x : Fin 2 → α, f x =
      ∑ a : α, ∑ b : α, f (Fin.cons a (Fin.cons b finZeroElim)) := by
  let e : (α × α) ≃ (Fin 2 → α) :=
    { toFun := fun p ↦ Fin.cons p.1 (Fin.cons p.2 finZeroElim)
      invFun := fun x ↦ (x 0, x 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun x ↦ by ext j; fin_cases j <;> rfl }
  rw [← Fintype.sum_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl), Fintype.sum_prod_type]
  rfl

lemma soOddVecHw_isHW {r : ℕ} (hr : 1 ≤ r) {R : Type*} [CommRing R] (s : Rˣ) :
    IsSoOddHW (SoOddQMod.spinorPow r R s 2) (soOddExtWt r ⟨1, by omega⟩)
      (soOddVecHw r hr s) := by
  refine ⟨fun x hx ↦ ?_, fun i ↦ ?_⟩
  · have hcond : x 0 = flip0 r (spinorNotEquiv r (x 1)) ∧ x 1 ⟨0, hr⟩ = true := by
      by_contra h; exact hx (by simp [soOddVecHw, h])
    ext a
    simp only [SoOddQMod.spinorPow_wt, Fin.sum_univ_two, Pi.add_apply, spinorWt_apply,
      soOddExtWt_apply, hcond.1, flip0, spinorNotEquiv_apply]
    by_cases ha : a.1 = 0
    · have ha' : a = ⟨0, hr⟩ := Fin.ext ha
      subst ha'
      simp [hcond.2]
    · have hnot : ¬(a.1 < 1) := by omega
      simp only [ha, ↓reduceIte, hnot]
      cases x 1 a <;> simp
  · ext y
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct, fin2_sum]
    by_cases hi0 : i.1 = 0
    · have hi' : i = ⟨0, hr⟩ := Fin.ext hi0
      subst hi'
      refine Finset.sum_eq_zero fun x0 _ ↦ Finset.sum_eq_zero fun x1 _ ↦ ?_
      simp only [spinorPow2_eOp_apply, soOddVecHw, Fin.cons_zero, Fin.cons_one]
      by_cases hcond : x0 = flip0 r (spinorNotEquiv r x1) ∧ x1 ⟨0, hr⟩ = true
      · have hx1_t : x1 ⟨0, hr⟩ = true := hcond.2
        have hx0_t : x0 ⟨0, hr⟩ = true := by
          rw [hcond.1, flip0_zero hr, spinorNotEquiv_apply, hx1_t]; rfl
        have he0 : ∀ z, spinorE r R ⟨0, hr⟩ z x0 = 0 := fun z ↦ by
          by_cases hlt : (0 : ℕ) + 1 < r
          · simp [spinorE_apply_lt r R ⟨0, hr⟩ hlt, hx0_t]
          · simp [spinorE_apply_last r R ⟨0, hr⟩ hlt, hx0_t]
        have he1 : ∀ z, spinorE r R ⟨0, hr⟩ z x1 = 0 := fun z ↦ by
          by_cases hlt : (0 : ℕ) + 1 < r
          · simp [spinorE_apply_lt r R ⟨0, hr⟩ hlt, hx1_t]
          · simp [spinorE_apply_last r R ⟨0, hr⟩ hlt, hx1_t]
        simp [he0, he1]
      · simp [hcond]
    · simp only [spinorPow2_eOp_apply, soOddVecHw, Fin.cons_zero, Fin.cons_one,
        SoOddQMod.kOp_apply, SoOddQMod.spinor_wt, add_mul]
      simp_rw [Finset.sum_add_distrib]
      have hT1 : ∑ x0 : Fin r → Bool, ∑ x1 : Fin r → Bool,
          spinorE r R i (y 0) x0 *
            (if y 1 = x1 then (((s ^ 2) ^ soOddKExp r i (spinorWt r (y 1)) : Rˣ) : R) else 0) *
            (if x0 = flip0 r (spinorNotEquiv r x1) ∧ x1 ⟨0, hr⟩ = true then
              (((spinorDualCoeff r s x1)⁻¹ : Rˣ) : R) else 0) =
          if y 1 ⟨0, hr⟩ = true then
            spinorE r R i (flip0 r (y 0)) (spinorNotEquiv r (y 1)) *
              ((((s ^ 2) ^ soOddKExp r i (spinorWt r (y 1)) : Rˣ) : R) *
                (((spinorDualCoeff r s (y 1))⁻¹ : Rˣ) : R))
          else 0 := by
        rw [Finset.sum_comm, Finset.sum_eq_single (y 1)]
        · rw [Finset.sum_eq_single (flip0 r (spinorNotEquiv r (y 1)))]
          · simp only [↓reduceIte, true_and]
            split_ifs
            · have hf : spinorE r R i (y 0) (flip0 r (spinorNotEquiv r (y 1))) =
                  spinorE r R i (flip0 r (y 0)) (spinorNotEquiv r (y 1)) := by
                rw [← spinorE_flip0 hi0, flip0_involutive]
              rw [hf]; ring
            · simp
          · intro x0 _ hx0; simp [hx0]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x1 _ hx1; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hx1]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hT2 : ∑ x0 : Fin r → Bool, ∑ x1 : Fin r → Bool,
          (if y 0 = x0 then 1 else 0) * spinorE r R i (y 1) x1 *
            (if x0 = flip0 r (spinorNotEquiv r x1) ∧ x1 ⟨0, hr⟩ = true then
              (((spinorDualCoeff r s x1)⁻¹ : Rˣ) : R) else 0) =
          if y 0 ⟨0, hr⟩ = true then
            spinorE r R i (y 1) (spinorNotEquiv r (flip0 r (y 0))) *
              (((spinorDualCoeff r s (spinorNotEquiv r (flip0 r (y 0))))⁻¹ : Rˣ) : R)
          else 0 := by
        rw [Finset.sum_eq_single (y 0)]
        · rw [Finset.sum_eq_single (spinorNotEquiv r (flip0 r (y 0)))]
          · have hz : spinorNotEquiv r (flip0 r (y 0)) ⟨0, hr⟩ = y 0 ⟨0, hr⟩ := by
              rw [spinorNotEquiv_apply, flip0_zero hr, Bool.not_not]
            have hcond_iff :
                (y 0 = flip0 r (spinorNotEquiv r (spinorNotEquiv r (flip0 r (y 0)))) ∧
                  spinorNotEquiv r (flip0 r (y 0)) ⟨0, hr⟩ = true) ↔
                y 0 ⟨0, hr⟩ = true := by
              rw [spinorNot_involutive, flip0_involutive, hz]; simp
            simp only [↓reduceIte, one_mul, hcond_iff]
            split_ifs <;> simp
          · intro x1 _ hx1
            have hne : y 0 ≠ flip0 r (spinorNotEquiv r x1) := fun h ↦ hx1 (by
              have h1 := congrArg (fun b ↦ spinorNotEquiv r (flip0 r b)) h
              rw [flip0_involutive, spinorNot_involutive] at h1
              exact h1.symm)
            simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x0 _ hx0; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hx0]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hT1, hT2]
      by_cases hy1 : y 1 ⟨0, hr⟩ = true <;> by_cases hy0 : y 0 ⟨0, hr⟩ = true
      · simp only [hy1, hy0, ↓reduceIte]
        exact spinorEta_e_identity s i (flip0 r (y 0)) (y 1)
      · simp only [hy1, hy0, ↓reduceIte]
        have hze : spinorE r R i (flip0 r (y 0)) (spinorNotEquiv r (y 1)) = 0 := by
          by_contra hne
          have hp := spinorE_preserves_zero hr hi0 hne
          rw [flip0_zero hr, spinorNotEquiv_apply, hy1] at hp
          have hy0f : y 0 ⟨0, hr⟩ = false := Bool.eq_false_iff.mpr hy0
          simp [hy0f] at hp
        simp [hze]
      · simp only [hy1, hy0, ↓reduceIte]
        have hze : spinorE r R i (y 1) (spinorNotEquiv r (flip0 r (y 0))) = 0 := by
          by_contra hne
          have hp := spinorE_preserves_zero hr hi0 hne
          rw [spinorNotEquiv_apply, flip0_zero hr, Bool.not_not, hy0] at hp
          exact hy1 hp
        simp [hze]
      · simp [hy1, hy0]

lemma soOddVecLw_wt {r : ℕ} (hr : 1 ≤ r) {R : Type*} [CommRing R] (s : Rˣ)
    (x : Fin 2 → Fin r → Bool) (hx : soOddVecLw r hr s x ≠ 0) :
    (SoOddQMod.spinorPow r R s 2).wt x = -(soOddExtWt r ⟨1, by omega⟩) := by
  have hcond : x 0 = flip0 r (spinorNotEquiv r (x 1)) ∧ x 1 ⟨0, hr⟩ = false := by
    by_contra h; exact hx (by simp [soOddVecLw, h])
  ext a
  simp only [SoOddQMod.spinorPow_wt, Fin.sum_univ_two, Pi.add_apply, Pi.neg_apply,
    spinorWt_apply, soOddExtWt_apply, hcond.1, flip0, spinorNotEquiv_apply]
  by_cases ha : a.1 = 0
  · have ha' : a = ⟨0, hr⟩ := Fin.ext ha
    subst ha'
    simp [hcond.2]
  · have hnot : ¬(a.1 < 1) := by omega
    simp only [ha, ↓reduceIte, hnot]
    cases x 1 a <;> simp

lemma soOddVecLw_fOp_zero {r : ℕ} (hr : 1 ≤ r) {R : Type*} [CommRing R] (s : Rˣ)
    (i : Fin r) :
    (SoOddQMod.spinorPow r R s 2).fOp i *ᵥ soOddVecLw r hr s = 0 := by
  ext y
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct, fin2_sum]
  by_cases hi0 : i.1 = 0
  · have hi' : i = ⟨0, hr⟩ := Fin.ext hi0
    subst hi'
    refine Finset.sum_eq_zero fun x0 _ ↦ Finset.sum_eq_zero fun x1 _ ↦ ?_
    simp only [spinorPow2_fOp_apply, soOddVecLw, Fin.cons_zero, Fin.cons_one]
    by_cases hcond : x0 = flip0 r (spinorNotEquiv r x1) ∧ x1 ⟨0, hr⟩ = false
    · have hx1_f : x1 ⟨0, hr⟩ = false := hcond.2
      have hx0_f : x0 ⟨0, hr⟩ = false := by
        rw [hcond.1, flip0_zero hr, spinorNotEquiv_apply, hx1_f]; rfl
      have hf0 : ∀ z, spinorF r R ⟨0, hr⟩ z x0 = 0 := fun z ↦ by
        by_cases hlt : (0 : ℕ) + 1 < r
        · simp [spinorF_apply_lt r R ⟨0, hr⟩ hlt, hx0_f]
        · simp [spinorF_apply_last r R ⟨0, hr⟩ hlt, hx0_f]
      have hf1 : ∀ z, spinorF r R ⟨0, hr⟩ z x1 = 0 := fun z ↦ by
        by_cases hlt : (0 : ℕ) + 1 < r
        · simp [spinorF_apply_lt r R ⟨0, hr⟩ hlt, hx1_f]
        · simp [spinorF_apply_last r R ⟨0, hr⟩ hlt, hx1_f]
      simp [hf0, hf1]
    · simp [hcond]
  · simp only [spinorPow2_fOp_apply, soOddVecLw, Fin.cons_zero, Fin.cons_one,
      SoOddQMod.kInvOp_apply, SoOddQMod.spinor_wt, add_mul]
    simp_rw [Finset.sum_add_distrib]
    have hT1 : ∑ x0 : Fin r → Bool, ∑ x1 : Fin r → Bool,
        spinorF r R i (y 0) x0 * (if y 1 = x1 then 1 else 0) *
          (if x0 = flip0 r (spinorNotEquiv r x1) ∧ x1 ⟨0, hr⟩ = false then
            (((spinorDualCoeff r s x1)⁻¹ : Rˣ) : R) else 0) =
        if y 1 ⟨0, hr⟩ = false then
          spinorF r R i (flip0 r (y 0)) (spinorNotEquiv r (y 1)) *
            (((spinorDualCoeff r s (y 1))⁻¹ : Rˣ) : R)
        else 0 := by
      rw [Finset.sum_comm, Finset.sum_eq_single (y 1)]
      · rw [Finset.sum_eq_single (flip0 r (spinorNotEquiv r (y 1)))]
        · simp only [↓reduceIte, mul_one, true_and]
          split_ifs
          · have hf : spinorF r R i (y 0) (flip0 r (spinorNotEquiv r (y 1))) =
                spinorF r R i (flip0 r (y 0)) (spinorNotEquiv r (y 1)) := by
              rw [← spinorF_flip0 hi0, flip0_involutive]
            rw [hf]
          · simp
        · intro x0 _ hx0; simp [hx0]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro x1 _ hx1; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hx1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hT2 : ∑ x0 : Fin r → Bool, ∑ x1 : Fin r → Bool,
        (if y 0 = x0 then (((s ^ 2) ^ (-soOddKExp r i (spinorWt r (y 0))) : Rˣ) : R) else 0) *
          spinorF r R i (y 1) x1 *
          (if x0 = flip0 r (spinorNotEquiv r x1) ∧ x1 ⟨0, hr⟩ = false then
            (((spinorDualCoeff r s x1)⁻¹ : Rˣ) : R) else 0) =
        if y 0 ⟨0, hr⟩ = false then
          (((s ^ 2) ^ (-soOddKExp r i (spinorWt r (flip0 r (y 0)))) : Rˣ) : R) *
            spinorF r R i (y 1) (spinorNotEquiv r (flip0 r (y 0))) *
            (((spinorDualCoeff r s (spinorNotEquiv r (flip0 r (y 0))))⁻¹ : Rˣ) : R)
        else 0 := by
      have hk_flip : soOddKExp r i (spinorWt r (flip0 r (y 0))) =
          soOddKExp r i (spinorWt r (y 0)) := by
        simp only [soOddKExp_apply]
        split_ifs with hlt
        · have hi1 : (⟨i.1 + 1, hlt⟩ : Fin r).1 ≠ 0 := by dsimp; omega
          simp [spinorWt_apply, flip0_ne_zero _ hi0, flip0_ne_zero _ hi1]
        · simp [spinorWt_apply, flip0_ne_zero _ hi0]
      rw [Finset.sum_eq_single (y 0)]
      · rw [Finset.sum_eq_single (spinorNotEquiv r (flip0 r (y 0)))]
        · have hz : spinorNotEquiv r (flip0 r (y 0)) ⟨0, hr⟩ = y 0 ⟨0, hr⟩ := by
            rw [spinorNotEquiv_apply, flip0_zero hr, Bool.not_not]
          have hcond_iff :
              (y 0 = flip0 r (spinorNotEquiv r (spinorNotEquiv r (flip0 r (y 0)))) ∧
                spinorNotEquiv r (flip0 r (y 0)) ⟨0, hr⟩ = false) ↔
              y 0 ⟨0, hr⟩ = false := by
            rw [spinorNot_involutive, flip0_involutive, hz]; simp
          simp only [↓reduceIte, hcond_iff, hk_flip]
          split_ifs <;> simp
        · intro x1 _ hx1
          have hne : y 0 ≠ flip0 r (spinorNotEquiv r x1) := fun h ↦ hx1 (by
            have h1 := congrArg (fun b ↦ spinorNotEquiv r (flip0 r b)) h
            rw [flip0_involutive, spinorNot_involutive] at h1
            exact h1.symm)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro x0 _ hx0; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hx0]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hT1, hT2]
    by_cases hy1 : y 1 ⟨0, hr⟩ = false <;> by_cases hy0 : y 0 ⟨0, hr⟩ = false
    · simp only [hy1, hy0, ↓reduceIte]
      exact spinorEta_f_identity s i (flip0 r (y 0)) (y 1)
    · simp only [hy1, hy0, ↓reduceIte]
      have hzf : spinorF r R i (flip0 r (y 0)) (spinorNotEquiv r (y 1)) = 0 := by
        by_contra hne
        have hp := spinorF_preserves_zero hr hi0 hne
        rw [flip0_zero hr, spinorNotEquiv_apply, hy1] at hp
        have hy0t : y 0 ⟨0, hr⟩ = true := Bool.eq_true_of_not_eq_false hy0
        simp [hy0t] at hp
      simp [hzf]
    · simp only [hy1, hy0, ↓reduceIte]
      have hzf : spinorF r R i (y 1) (spinorNotEquiv r (flip0 r (y 0))) = 0 := by
        by_contra hne
        have hp := spinorF_preserves_zero hr hi0 hne
        rw [spinorNotEquiv_apply, flip0_zero hr, Bool.not_not, hy0] at hp
        exact hy1 hp
      simp [hzf]
    · simp [hy1, hy0]

/-- Nondegenerate $U_q(\mathfrak{so}_{2r+1})$-invariant bilinear form on $S^{\otimes 2}$ induced
by `spinorPowEps r R s 2`. -/
def spinorPow2Form {r : ℕ} {R : Type*} [CommRing R] (s : Rˣ)
    (u v : (Fin 2 → Fin r → Bool) → R) : R :=
  ∑ x : Fin 2 → Fin r → Bool,
    (spinorPowDualCoeff r s 2 x : R) * u x * v (spinorPowRevNot 2 r x)

lemma spinorPow2Form_def {r : ℕ} {R : Type*} [CommRing R] (s : Rˣ)
    (u v : (Fin 2 → Fin r → Bool) → R) :
    spinorPow2Form s u v = ∑ x : Fin 2 → Fin r → Bool,
      (spinorPowDualCoeff r s 2 x : R) * u x * v (spinorPowRevNot 2 r x) := rfl

lemma spinorPow2Form_add_left {r : ℕ} {R : Type*} [CommRing R] (s : Rˣ)
    (u₁ u₂ v : (Fin 2 → Fin r → Bool) → R) :
    spinorPow2Form s (u₁ + u₂) v = spinorPow2Form s u₁ v + spinorPow2Form s u₂ v := by
  simp only [spinorPow2Form, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

lemma spinorPow2Form_smul_left {r : ℕ} {R : Type*} [CommRing R] (s : Rˣ)
    (c : R) (u v : (Fin 2 → Fin r → Bool) → R) :
    spinorPow2Form s (c • u) v = c * spinorPow2Form s u v := by
  simp only [spinorPow2Form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

@[simp]
lemma spinorPow2Form_zero_left {r : ℕ} {R : Type*} [CommRing R] (s : Rˣ)
    (v : (Fin 2 → Fin r → Bool) → R) : spinorPow2Form s 0 v = 0 := by
  simp [spinorPow2Form]

@[simp]
lemma spinorPow2Form_zero_right {r : ℕ} {R : Type*} [CommRing R] (s : Rˣ)
    (u : (Fin 2 → Fin r → Bool) → R) : spinorPow2Form s u 0 = 0 := by
  simp [spinorPow2Form]

lemma spinorPow2Form_nondeg {r : ℕ} {R : Type*} [CommRing R] (s : Rˣ)
    {v : (Fin 2 → Fin r → Bool) → R} (hv : ∀ u, spinorPow2Form s u v = 0) : v = 0 := by
  ext x
  have h := hv (Pi.single (spinorPowRevNot 2 r x) 1)
  simp only [spinorPow2Form] at h
  rw [Finset.sum_eq_single (spinorPowRevNot 2 r x)] at h
  · simp only [Pi.single_eq_same, mul_one, show spinorPowRevNot 2 r (spinorPowRevNot 2 r x) = x
      from (spinorPowRevNot 2 r).left_inv x] at h
    have hmul := congrArg
      ((((spinorPowDualCoeff r s 2 (spinorPowRevNot 2 r x))⁻¹ : Rˣ) : R) * ·) h
    have hinv : (((spinorPowDualCoeff r s 2 (spinorPowRevNot 2 r x))⁻¹ : Rˣ) : R) *
        (spinorPowDualCoeff r s 2 (spinorPowRevNot 2 r x) : R) = 1 := by
      simp
    rw [← mul_assoc, hinv, one_mul, mul_zero] at hmul
    exact hmul
  · intro y _ hy; simp [Pi.single_eq_of_ne hy]
  · intro h0; exact (h0 (Finset.mem_univ _)).elim

lemma spinorPow2Form_mate {r : ℕ} {R : Type*} [CommRing R] (s : Rˣ)
    (f : SoOddQHom (SoOddQMod.spinorPow r R s 2) (SoOddQMod.spinorPow r R s 2))
    (u v : (Fin 2 → Fin r → Bool) → R) :
    spinorPow2Form s u (f.toMatrix *ᵥ v) =
      spinorPow2Form s ((spinorPowMate f).toMatrix *ᵥ u) v := by
  simp only [spinorPow2Form, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (Fintype.sum_equiv (spinorPowRevNot 2 r) _ _ fun z ↦ ?_).symm
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [spinorPowMate_toMatrix]
  have hinv : (spinorPowDualCoeff r s 2 z : R) *
      (((spinorPowDualCoeff r s 2 z)⁻¹ : Rˣ) : R) = 1 := by
    simp
  calc (spinorPowDualCoeff r s 2 z : R) *
        ((spinorPowDualCoeff r s 2 x : R) * (((spinorPowDualCoeff r s 2 z)⁻¹ : Rˣ) : R) *
          f.toMatrix (spinorPowRevNot 2 r x) (spinorPowRevNot 2 r z) * u x) *
        v (spinorPowRevNot 2 r z)
      = ((spinorPowDualCoeff r s 2 z : R) * (((spinorPowDualCoeff r s 2 z)⁻¹ : Rˣ) : R)) *
          ((spinorPowDualCoeff r s 2 x : R) * u x *
            (f.toMatrix (spinorPowRevNot 2 r x) (spinorPowRevNot 2 r z) *
              v (spinorPowRevNot 2 r z))) := by ring
    _ = _ := by rw [hinv, one_mul]

lemma spinorPow2Form_fOp_left {r : ℕ} {R : Type*} [CommRing R] (s : Rˣ) (i : Fin r)
    (u v : (Fin 2 → Fin r → Bool) → R)
    (hv : (SoOddQMod.spinorPow r R s 2).fOp i *ᵥ v = 0) :
    spinorPow2Form s ((SoOddQMod.spinorPow r R s 2).fOp i *ᵥ u) v = 0 := by
  let M_2 := SoOddQMod.spinorPow r R s 2
  have heps := (spinorPowEps r R s 2).comm_f i
  let w : (Fin 2 → Fin r → Bool) × (Fin 2 → Fin r → Bool) → R := fun p ↦ u p.1 * v p.2
  have h0 :
      (((spinorPowEps r R s 2).toMatrix * (M_2.tensor M_2).fOp i) *ᵥ w) PUnit.unit = 0 := by
    rw [heps]
    have htriv : (SoOddQMod.trivial r R s).fOp i = 0 := rfl
    rw [htriv, Matrix.zero_mul, Matrix.zero_mulVec, Pi.zero_apply]
  have hf_w : ((M_2.tensor M_2).fOp i *ᵥ w) =
      fun p ↦ (M_2.fOp i *ᵥ u) p.1 * v p.2 +
        (M_2.kInvOp i *ᵥ u) p.1 * (M_2.fOp i *ᵥ v) p.2 := by
    ext ⟨y1, y2⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [SoOddQMod.tensor_fOp_apply, w, add_mul, Finset.sum_add_distrib]
    congr 1
    · simp_rw [mul_assoc]
      calc ∑ x1, ∑ x2, M_2.fOp i y1 x1 * ((if y2 = x2 then 1 else 0) * (u x1 * v x2))
          = ∑ x1, M_2.fOp i y1 x1 * u x1 * v y2 := by
            refine Finset.sum_congr rfl fun x1 _ ↦ ?_
            rw [Finset.sum_eq_single y2]
            · simp; ring
            · intro x2 _ hx2; simp [Ne.symm hx2]
            · intro h; exact (h (Finset.mem_univ _)).elim
        _ = (M_2.fOp i *ᵥ u) y1 * v y2 := by
            rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    · calc ∑ x1, ∑ x2, M_2.kInvOp i y1 x1 * M_2.fOp i y2 x2 * (u x1 * v x2)
          = ∑ x1, (M_2.kInvOp i y1 x1 * u x1) * (∑ x2, M_2.fOp i y2 x2 * v x2) := by
            refine Finset.sum_congr rfl fun x1 _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x2 _ ↦ by ring
        _ = (M_2.kInvOp i *ᵥ u) y1 * (M_2.fOp i *ᵥ v) y2 := by
            rw [← Finset.sum_mul]; rfl
  rw [← Matrix.mulVec_mulVec, hf_w] at h0
  have h1 : ((spinorPowEps r R s 2).toMatrix *ᵥ
      fun p ↦ (M_2.fOp i *ᵥ u) p.1 * v p.2 + (M_2.kInvOp i *ᵥ u) p.1 * (M_2.fOp i *ᵥ v) p.2)
      PUnit.unit = spinorPow2Form s (M_2.fOp i *ᵥ u) v := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single (spinorPowRevNot 2 r x)]
    · have hv' : M_2.fOp i *ᵥ v = 0 := hv
      simp only [spinorPowEps_toMatrix, ↓reduceIte, hv', Pi.zero_apply, mul_zero, add_zero]
      ring
    · intro y _ hy; simp [spinorPowEps_toMatrix, hy]
    · intro h; exact (h (Finset.mem_univ _)).elim
  exact h1.symm.trans h0

private lemma spinorPowDualCoeff_two (r : ℕ) {R : Type*} [CommRing R] (s : Rˣ)
    (a b : Fin r → Bool) :
    spinorPowDualCoeff r s 2 (Fin.cons a (Fin.cons b finZeroElim)) =
      spinorDualCoeff r s a * spinorDualCoeff r s b := by
  let f : Fin 2 → Fin r → Bool := Fin.cons a (Fin.cons b finZeroElim)
  have h : ∏ j : Fin 2, spinorDualCoeff r s (f j) =
      spinorDualCoeff r s a * spinorDualCoeff r s b := by
    rw [Fin.prod_univ_two]
    simp only [f, Fin.cons_zero, Fin.cons_one]
  exact h

theorem spinorPow2Form_hw_lw_root_ne_zero {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    spinorPow2Form (soOddRootUnit r k) (soOddVecHw r (by omega) (soOddRootUnit r k))
      (soOddVecLw r (by omega) (soOddRootUnit r k)) ≠ 0 := by
  let s₀ := soOddRootUnit r k
  let hr1 : 1 ≤ r := by omega
  have hsum_d :
      spinorPow2Form s₀ (soOddVecHw r hr1 s₀) (soOddVecLw r hr1 s₀) =
      ∑ d ∈ Finset.univ.filter (fun b : Fin r → Bool ↦ b ⟨0, hr1⟩ = false),
        (((spinorDualCoeff r s₀ (spinorNotEquiv r d) *
          (spinorDualCoeff r s₀ d)⁻¹ : ℂˣ) : ℂ)) := by
    rw [spinorPow2Form, fin2_sum]
    have hcollapse : ∀ x0 : Fin r → Bool,
        ∑ x1 : Fin r → Bool,
          (spinorPowDualCoeff r s₀ 2 (Fin.cons x0 (Fin.cons x1 finZeroElim)) : ℂ) *
            soOddVecHw r hr1 s₀ (Fin.cons x0 (Fin.cons x1 finZeroElim)) *
            soOddVecLw r hr1 s₀
              (spinorPowRevNot 2 r (Fin.cons x0 (Fin.cons x1 finZeroElim))) =
        if x0 ⟨0, hr1⟩ = true then
          (((spinorDualCoeff r s₀ (spinorNotEquiv r (spinorNotEquiv r x0)) *
            (spinorDualCoeff r s₀ (spinorNotEquiv r x0))⁻¹ : ℂˣ) : ℂ))
        else 0 := fun x0 ↦ by
      rw [Finset.sum_eq_single (spinorNotEquiv r (flip0 r x0))]
      · have hx0_eq : x0 = flip0 r (spinorNotEquiv r (spinorNotEquiv r (flip0 r x0))) := by
          rw [spinorNot_involutive, flip0_involutive]
        have hx1_0 : spinorNotEquiv r (flip0 r x0) ⟨0, hr1⟩ = x0 ⟨0, hr1⟩ := by
          rw [spinorNotEquiv_apply, flip0_zero hr1, Bool.not_not]
        have hrev0 : spinorPowRevNot 2 r
            (Fin.cons x0 (Fin.cons (spinorNotEquiv r (flip0 r x0)) finZeroElim)) 0 =
            flip0 r x0 := by
          ext a; simp [spinorPowRevNot_apply, flip0]
        have hrev1 : spinorPowRevNot 2 r
            (Fin.cons x0 (Fin.cons (spinorNotEquiv r (flip0 r x0)) finZeroElim)) 1 =
            spinorNotEquiv r x0 := by
          ext a; simp [spinorPowRevNot_apply]
        have hrev_eq : flip0 r x0 = flip0 r (spinorNotEquiv r (spinorNotEquiv r x0)) := by
          rw [spinorNot_involutive]
        have hrev1_0 : spinorNotEquiv r x0 ⟨0, hr1⟩ = !(x0 ⟨0, hr1⟩) := rfl
        by_cases hx0t : x0 ⟨0, hr1⟩ = true
        · have hhw : soOddVecHw r hr1 s₀
              (Fin.cons x0 (Fin.cons (spinorNotEquiv r (flip0 r x0)) finZeroElim)) =
              (((spinorDualCoeff r s₀ (spinorNotEquiv r (flip0 r x0)))⁻¹ : ℂˣ) : ℂ) := by
            rw [soOddVecHw]
            simp only [Fin.cons_zero, Fin.cons_one,
              eq_true (And.intro hx0_eq (hx1_0.trans hx0t)), ↓reduceIte]
          have hlw : soOddVecLw r hr1 s₀
              (spinorPowRevNot 2 r
                (Fin.cons x0 (Fin.cons (spinorNotEquiv r (flip0 r x0)) finZeroElim))) =
              (((spinorDualCoeff r s₀ (spinorNotEquiv r x0))⁻¹ : ℂˣ) : ℂ) := by
            rw [soOddVecLw, hrev0, hrev1]
            have hcond_lw : flip0 r x0 = flip0 r (spinorNotEquiv r (spinorNotEquiv r x0)) ∧
                spinorNotEquiv r x0 ⟨0, hr1⟩ = false := ⟨hrev_eq, by rw [hrev1_0, hx0t]; rfl⟩
            simp only [eq_true hcond_lw, ↓reduceIte]
          rw [hhw, hlw]
          simp only [hx0t, ↓reduceIte]
          have hpow : (spinorPowDualCoeff r s₀ 2
              (Fin.cons x0 (Fin.cons (spinorNotEquiv r (flip0 r x0)) finZeroElim)) : ℂ) =
              (spinorDualCoeff r s₀ x0 : ℂ) *
                (spinorDualCoeff r s₀ (spinorNotEquiv r (flip0 r x0)) : ℂ) := by
            rw [spinorPowDualCoeff_two, Units.val_mul]
          rw [hpow]
          have hcan : (spinorDualCoeff r s₀ (spinorNotEquiv r (flip0 r x0)) : ℂ) *
              (((spinorDualCoeff r s₀
                (spinorNotEquiv r (flip0 r x0)))⁻¹ : ℂˣ) : ℂ) = 1 := by
            simp
          have hnn : spinorNotEquiv r (spinorNotEquiv r x0) = x0 := (spinorNotEquiv r).left_inv x0
          rw [hnn, Units.val_mul]
          calc (spinorDualCoeff r s₀ x0 : ℂ) *
                (spinorDualCoeff r s₀ (spinorNotEquiv r (flip0 r x0)) : ℂ) *
                (((spinorDualCoeff r s₀ (spinorNotEquiv r (flip0 r x0)))⁻¹ : ℂˣ) : ℂ) *
                (((spinorDualCoeff r s₀ (spinorNotEquiv r x0))⁻¹ : ℂˣ) : ℂ)
              = (spinorDualCoeff r s₀ x0 : ℂ) *
                ((spinorDualCoeff r s₀ (spinorNotEquiv r (flip0 r x0)) : ℂ) *
                  (((spinorDualCoeff r s₀ (spinorNotEquiv r (flip0 r x0)))⁻¹ : ℂˣ) : ℂ)) *
                (((spinorDualCoeff r s₀ (spinorNotEquiv r x0))⁻¹ : ℂˣ) : ℂ) := by ring
            _ = _ := by rw [hcan, mul_one]
        · simp [soOddVecHw, hx1_0, hx0t]
      · intro x1 _ hx1
        have hne : x0 ≠ flip0 r (spinorNotEquiv r x1) := fun h ↦ hx1 (by
          have h1 := congrArg (fun b ↦ spinorNotEquiv r (flip0 r b)) h
          rw [flip0_involutive, spinorNot_involutive] at h1
          exact h1.symm)
        simp [soOddVecHw, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hcollapse]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun x0 _ ↦ spinorNotEquiv r x0) ?_ ?_ ?_ ?_
    · intro x0 hx0
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx0 ⊢
      simp [spinorNotEquiv_apply, hx0]
    · intro a _ b _ h; exact (spinorNotEquiv r).injective h
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      refine ⟨spinorNotEquiv r d, ?_, (spinorNotEquiv r).right_inv d⟩
      simp [spinorNotEquiv_apply, hd]
    · intro _ _; rfl
  rw [hsum_d]
  have hterm : ∀ d : Fin r → Bool, d ⟨0, hr1⟩ = false →
      (((spinorDualCoeff r s₀ (spinorNotEquiv r d) *
        (spinorDualCoeff r s₀ d)⁻¹ : ℂˣ) : ℂ)) =
      ((((-1 : ℂˣ) ^ (r * (r + 1) / 2)) *
        (s₀ ^ 2) ^ (soOddTwoRho r ⟨0, hr1⟩) : ℂˣ) : ℂ) *
        ∏ a ∈ Finset.univ.erase ⟨0, hr1⟩,
          (((s₀ ^ 2) ^ (soOddTwoRho r a * spinorWt r (spinorNotEquiv r d) a) : ℂˣ) : ℂ) := by
    intro d hd0
    have hmul := spinorDualCoeff_mul_inv_not r s₀ (spinorNotEquiv r d)
    rw [show spinorNotEquiv r (spinorNotEquiv r d) = d from (spinorNotEquiv r).left_inv d] at hmul
    rw [hmul, Units.val_mul, Units.val_mul, mul_assoc]
    congr 1
    rw [soOddWeightDot_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hr1⟩ : Fin r))]
    have h0 : soOddTwoRho r ⟨0, hr1⟩ * spinorWt r (spinorNotEquiv r d) ⟨0, hr1⟩ =
        soOddTwoRho r ⟨0, hr1⟩ := by
      simp [spinorWt_apply, spinorNotEquiv_apply, hd0]
    rw [h0, zpow_add, Units.val_mul]
    congr 1
    have hprod : ∀ s : Finset (Fin r),
        (((s₀ ^ 2) ^
          (∑ a ∈ s, soOddTwoRho r a * spinorWt r (spinorNotEquiv r d) a) : ℂˣ) : ℂ) =
        ∏ a ∈ s,
          (((s₀ ^ 2) ^ (soOddTwoRho r a * spinorWt r (spinorNotEquiv r d) a) : ℂˣ) : ℂ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, Units.val_mul, ih]
    exact hprod (Finset.univ.erase ⟨0, hr1⟩)
  rw [Finset.sum_congr rfl fun d hd ↦ hterm d (Finset.mem_filter.mp hd).2, ← Finset.mul_sum]
  apply mul_ne_zero (Units.ne_zero _)
  let S_er : Finset (Fin r) := Finset.univ.erase ⟨0, hr1⟩
  have hprod_sum :
      ∑ d ∈ Finset.univ.filter (fun b : Fin r → Bool ↦ b ⟨0, hr1⟩ = false),
        ∏ a ∈ S_er,
          (((s₀ ^ 2) ^ (soOddTwoRho r a * spinorWt r (spinorNotEquiv r d) a) : ℂˣ) : ℂ) =
      ∏ a ∈ S_er, ((((s₀ ^ 2) ^ (soOddTwoRho r a) : ℂˣ) : ℂ) +
        (((s₀ ^ 2) ^ (-soOddTwoRho r a) : ℂˣ) : ℂ)) := by
    let F : S_er → Bool → ℂ := fun a b ↦
      if b then (((s₀ ^ 2) ^ (-soOddTwoRho r a.1) : ℂˣ) : ℂ)
      else (((s₀ ^ 2) ^ (soOddTwoRho r a.1) : ℂˣ) : ℂ)
    have hL : ∑ d ∈ Finset.univ.filter (fun b : Fin r → Bool ↦ b ⟨0, hr1⟩ = false),
          ∏ a ∈ S_er,
            (((s₀ ^ 2) ^ (soOddTwoRho r a * spinorWt r (spinorNotEquiv r d) a) : ℂˣ) : ℂ) =
        ∑ g : S_er → Bool, ∏ a : S_er, F a (g a) := by
      refine Finset.sum_bij (fun d _ (a : S_er) ↦ d a.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro d₁ hd₁ d₂ hd₂ hEq
        have hd1 := (Finset.mem_filter.mp hd₁).2
        have hd2 := (Finset.mem_filter.mp hd₂).2
        ext a
        by_cases ha : a ∈ S_er
        · exact congrFun hEq ⟨a, ha⟩
        · have ha0 : a = ⟨0, hr1⟩ := by
            by_contra hne; exact ha (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩)
          rw [ha0, hd1, hd2]
      · intro g _
        refine ⟨fun a ↦ if h : a ∈ S_er then g ⟨a, h⟩ else false, ?_, ?_⟩
        · have hnot : (⟨0, hr1⟩ : Fin r) ∉ S_er := Finset.notMem_erase _ _
          simp [hnot]
        · ext ⟨a, ha⟩; simp [ha]
      · intro d _
        rw [← Finset.prod_attach S_er]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        simp only [F, spinorWt_apply, spinorNotEquiv_apply]
        by_cases hd : d a.1 = true
        · simp [hd]
        · have hdf : d a.1 = false := Bool.eq_false_iff.mpr hd
          simp [hdf]
    rw [hL, ← Fintype.prod_sum F, ← Finset.prod_attach S_er]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp [F, add_comm]
  rw [hprod_sum, Finset.prod_ne_zero_iff]
  intro a ha
  have hm_pos : 0 < soOddLevelM r k := soOddLevelM_pos hr hk
  have hmR_pos : (0 : ℝ) < (soOddLevelM r k : ℝ) := Nat.cast_pos.mpr hm_pos
  have hcos : (((s₀ ^ 2) ^ (soOddTwoRho r a) : ℂˣ) : ℂ) +
      (((s₀ ^ 2) ^ (-soOddTwoRho r a) : ℂˣ) : ℂ) =
      ((2 * Real.cos
        (Real.pi * (soOddTwoRho r a : ℝ) / (2 * (soOddLevelM r k : ℝ))) : ℝ) : ℂ) := by
    have hpow : ∀ n : ℤ, (((s₀ ^ 2) ^ n : ℂˣ) : ℂ) =
        Complex.exp ((n : ℂ) * (Real.pi * Complex.I / (2 * (soOddLevelM r k : ℂ)))) :=
        fun n ↦ by
      have hsq : (s₀ ^ 2) ^ n = s₀ ^ (2 * n) := by
        rw [← zpow_natCast s₀ 2, ← zpow_mul]; simp
      rw [hsq, soOddRootUnit_zpow]
      congr 1; push_cast; ring
    rw [hpow, hpow, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
    have h1 : (soOddTwoRho r a : ℂ) * (Real.pi * Complex.I / (2 * (soOddLevelM r k : ℂ))) =
        ((Real.pi * (soOddTwoRho r a : ℝ) / (2 * (soOddLevelM r k : ℝ)) : ℝ) : ℂ) *
          Complex.I := by
      push_cast; ring
    have h2 : ((-(soOddTwoRho r a) : ℤ) : ℂ) *
          (Real.pi * Complex.I / (2 * (soOddLevelM r k : ℂ))) =
        -((Real.pi * (soOddTwoRho r a : ℝ) / (2 * (soOddLevelM r k : ℝ)) : ℝ) : ℂ) *
          Complex.I := by
      push_cast; ring
    rw [h1, h2]; ring
  rw [hcos, Complex.ofReal_ne_zero]
  have hrho_pos : (0 : ℤ) < soOddTwoRho r a := by rw [soOddTwoRho_def]; omega
  have hrho_lt : soOddTwoRho r a < (soOddLevelM r k : ℤ) := by
    rw [soOddTwoRho_def, soOddLevelM_cast_int hr]; omega
  have harg_pos : 0 < Real.pi * (soOddTwoRho r a : ℝ) / (2 * (soOddLevelM r k : ℝ)) :=
    div_pos (mul_pos Real.pi_pos (by exact_mod_cast hrho_pos)) (by positivity)
  have harg_lt :
      Real.pi * (soOddTwoRho r a : ℝ) / (2 * (soOddLevelM r k : ℝ)) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : (soOddTwoRho r a : ℝ) < (soOddLevelM r k : ℝ) := by exact_mod_cast hrho_lt
    nlinarith [Real.pi_pos]
  have hpos :
      0 < Real.cos (Real.pi * (soOddTwoRho r a : ℝ) / (2 * (soOddLevelM r k : ℝ))) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, harg_lt⟩
  linarith

end VectorWitness

end CategoryTheory
