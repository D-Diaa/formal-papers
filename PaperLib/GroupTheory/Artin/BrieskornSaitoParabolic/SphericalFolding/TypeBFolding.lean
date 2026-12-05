/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import PaperLib.GroupTheory.Artin.BrieskornSaitoParabolic.SphericalFolding.OrbitFolding
public import TauCeti.GroupTheory.Perm.Coxeter

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import PaperLib.Combinatorics.SignedPermutation.Coxeter
import PaperLib.GroupTheory.Braid.BrieskornSaito

/-!
# Crisp's Symmetrical Subgroup Theorem for `A(Bₙ) → A(A_{2n-1})`

This module specializes Crisp's orbit-folding theorem (`OrbitFolding`) to the order-reversing
diagram involution `reversalInvolution n` on `CoxeterMatrix.A (2 * n - 1)`, establishing Crisp's
symmetrical subgroup isomorphism `ArtinGroup (CoxeterMatrix.B n) ≃* typeAFixedSubgroup n`
(`typeBFoldingGroupEquiv`) together with low-rank, fraction-uniqueness, and parabolic sharpness
witnesses, over standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* J. Crisp, *Symmetrical subgroups of Artin groups*, Adv. Math. **152** (2000), no. 1,
  159--177, Theorem 4.
* P. Dehornoy, F. Digne, E. Godelle, D. Krammer, and J. Michel, *Foundations of Garside Theory*,
  EMS Tracts in Mathematics **22**, European Mathematical Society (2015), doi:10.4171/139.

## Tags

Artin group, Coxeter matrix type B, diagram involution, Crisp folding, symmetrical subgroup
-/

public section

namespace PaperLib.SphericalFolding

open TauCeti GroupTheory.BrieskornSanovSpecker

section PrivateAux

private lemma alternatingProd_four {M : Type*} [Monoid M] (a b : M) :
    Monoid.alternatingProd a b 4 = a * b * a * b := by
  simp only [Monoid.alternatingProd_succ, Monoid.alternatingProd_zero, mul_one, mul_assoc]

private lemma isRightLcm_of_eq_two {B : Type*} {M : CoxeterMatrix B} {i j : B}
    (hij : M i j = 2) :
    Monoid.IsRightLcm (ArtinMonoid.gen M i) (ArtinMonoid.gen M j)
      (ArtinMonoid.gen M i * ArtinMonoid.gen M j) := by
  have h := ArtinMonoid.isRightLcm_gen_alternatingProd (M := M) (i := i) (j := j) (by omega)
  rwa [hij, Monoid.alternatingProd_two] at h

private lemma isRightLcm_of_eq_three {B : Type*} {M : CoxeterMatrix B} {i j : B}
    (hij : M i j = 3) :
    Monoid.IsRightLcm (ArtinMonoid.gen M i) (ArtinMonoid.gen M j)
      (ArtinMonoid.gen M i * ArtinMonoid.gen M j * ArtinMonoid.gen M i) := by
  have h := ArtinMonoid.isRightLcm_gen_alternatingProd (M := M) (i := i) (j := j) (by omega)
  rwa [hij, Monoid.alternatingProd_three] at h

private lemma isRightLcm_mul_left_comm {M : Type*} [Monoid M] [IsLeftCancelMul M]
    {u v w : M} (hu : Monoid.IsRightLcm u w (u * w))
    (hv : Monoid.IsRightLcm v w (v * w)) :
    Monoid.IsRightLcm (u * v) w (u * v * w) := by
  simpa only [mul_assoc] using Monoid.IsRightLcm.mul_left hu rfl hv


end PrivateAux

/-! ### Part 3: Crisp's symmetrical subgroup theorem for $A(B_n) \to A(A_{2n-1})$ -/

section TypeBFolding

private lemma coxeterMatrix_A_apply (m : ℕ) (a b : Fin m) :
    CoxeterMatrix.A m a b =
      if a = b then 1 else if (b : ℕ) + 1 = a ∨ (a : ℕ) + 1 = b then 3 else 2 := rfl

private lemma coxeterMatrix_B_apply (n : ℕ) (a b : Fin n) :
    CoxeterMatrix.B n a b =
      if a = b then 1
      else if ((a : ℕ) = n - 1 ∧ (b : ℕ) = n - 2) ∨
          ((b : ℕ) = n - 1 ∧ (a : ℕ) = n - 2) then 4
      else if (b : ℕ) + 1 = a ∨ (a : ℕ) + 1 = b then 3 else 2 := rfl

/-- The order-reversing diagram involution `τₙ : Equiv.Perm (Fin (2 * n - 1))` sending
`j ↦ 2 * n - 2 - j`. -/
def reversalInvolution (n : ℕ) : Equiv.Perm (Fin (2 * n - 1)) :=
  Fin.revPerm

/-- Value formula for `reversalInvolution n`. -/
@[simp]
theorem reversalInvolution_apply (n : ℕ) (j : Fin (2 * n - 1)) :
    (reversalInvolution n j : ℕ) = (2 * n - 1) - 1 - (j : ℕ) := by
  simp only [reversalInvolution, Fin.revPerm_apply, Fin.val_rev]
  omega

/-- `reversalInvolution n` is an involution. -/
@[simp]
theorem reversalInvolution_apply_apply (n : ℕ) (j : Fin (2 * n - 1)) :
    reversalInvolution n (reversalInvolution n j) = j := by
  simp [reversalInvolution]

/-- `reversalInvolution n` preserves the Coxeter matrix `CoxeterMatrix.A (2 * n - 1)`. -/
theorem coxeterMatrix_A_reversalInvolution (n : ℕ) (a b : Fin (2 * n - 1)) :
    CoxeterMatrix.A (2 * n - 1) (reversalInvolution n a) (reversalInvolution n b) =
      CoxeterMatrix.A (2 * n - 1) a b := by
  simp only [coxeterMatrix_A_apply, reversalInvolution, Fin.revPerm_apply, Fin.ext_iff,
    Fin.val_rev]
  by_cases hab : (a : ℕ) = (b : ℕ)
  · simp [hab]
  · have ha : (a : ℕ) < 2 * n - 1 := a.isLt
    have hb : (b : ℕ) < 2 * n - 1 := b.isLt
    have hrev_ne : 2 * n - 1 - ((a : ℕ) + 1) ≠ 2 * n - 1 - ((b : ℕ) + 1) := by omega
    have hadj : (2 * n - 1 - ((b : ℕ) + 1) + 1 = 2 * n - 1 - ((a : ℕ) + 1) ∨
        2 * n - 1 - ((a : ℕ) + 1) + 1 = 2 * n - 1 - ((b : ℕ) + 1)) ↔
        ((b : ℕ) + 1 = (a : ℕ) ∨ (a : ℕ) + 1 = (b : ℕ)) := by omega
    simp only [hab, hrev_ne, hadj, ↓reduceIte]

/-- Involutive monoid automorphism `σₙ⁺ : MulAut (ArtinMonoid (CoxeterMatrix.A (2 * n - 1)))`
reversing the generators `t_j⁺ ↦ t_{τₙ(j)}⁺`. -/
def typeAFlipAutMonoid (n : ℕ) : MulAut (ArtinMonoid (CoxeterMatrix.A (2 * n - 1))) :=
  ArtinMonoid.reindexEquiv (reversalInvolution n) (coxeterMatrix_A_reversalInvolution n)

/-- Involutive group automorphism `σₙ : MulAut (ArtinGroup (CoxeterMatrix.A (2 * n - 1)))`
reversing the generators `t_j ↦ t_{τₙ(j)}`. -/
def typeAFlipAutGroup (n : ℕ) : MulAut (ArtinGroup (CoxeterMatrix.A (2 * n - 1))) :=
  artinGroupReindexEquiv (reversalInvolution n) (coxeterMatrix_A_reversalInvolution n)

/-- Evaluating `typeAFlipAutMonoid n` on a standard generator. -/
@[simp]
theorem typeAFlipAutMonoid_gen (n : ℕ) (j : Fin (2 * n - 1)) :
    typeAFlipAutMonoid n (ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) j) =
      ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) (reversalInvolution n j) :=
  ArtinMonoid.reindexEquiv_gen (reversalInvolution n) (coxeterMatrix_A_reversalInvolution n) j

/-- Evaluating `typeAFlipAutGroup n` on a standard generator. -/
@[simp]
theorem typeAFlipAutGroup_gen (n : ℕ) (j : Fin (2 * n - 1)) :
    typeAFlipAutGroup n (ArtinGroup.gen (CoxeterMatrix.A (2 * n - 1)) j) =
      ArtinGroup.gen (CoxeterMatrix.A (2 * n - 1)) (reversalInvolution n j) :=
  artinGroupReindexEquiv_gen (reversalInvolution n) (coxeterMatrix_A_reversalInvolution n) j

/-- `typeAFlipAutMonoid n` is an involution. -/
@[simp]
theorem typeAFlipAutMonoid_sq (n : ℕ) (x : ArtinMonoid (CoxeterMatrix.A (2 * n - 1))) :
    typeAFlipAutMonoid n (typeAFlipAutMonoid n x) = x := by
  induction x using ArtinMonoid.gen_induction_on with
  | gen j => simp [reversalInvolution]
  | one => simp
  | mul a b ha hb => simp [map_mul, ha, hb]

/-- `typeAFlipAutGroup n` is an involution. -/
@[simp]
theorem typeAFlipAutGroup_sq (n : ℕ) (h : ArtinGroup (CoxeterMatrix.A (2 * n - 1))) :
    typeAFlipAutGroup n (typeAFlipAutGroup n h) = h := by
  have heq : (typeAFlipAutGroup n).toMonoidHom.comp (typeAFlipAutGroup n).toMonoidHom =
      MonoidHom.id _ :=
    ArtinGroup.hom_ext (CoxeterMatrix.A (2 * n - 1)) fun j ↦ by simp [reversalInvolution]
  exact DFunLike.congr_fun heq h

/-- Fixed-point submonoid `A⁺(A_{2n-1})^{σₙ⁺}`. -/
def typeAFixedSubmonoid (n : ℕ) : Submonoid (ArtinMonoid (CoxeterMatrix.A (2 * n - 1))) where
  carrier := { x | typeAFlipAutMonoid n x = x }
  one_mem' := map_one _
  mul_mem' {a b} ha hb := by change typeAFlipAutMonoid n (a * b) = a * b; rw [map_mul, ha, hb]

/-- Membership criterion for `typeAFixedSubmonoid n`. -/
@[simp]
theorem mem_typeAFixedSubmonoid_iff (n : ℕ) (x : ArtinMonoid (CoxeterMatrix.A (2 * n - 1))) :
    x ∈ typeAFixedSubmonoid n ↔ typeAFlipAutMonoid n x = x := Iff.rfl

/-- Fixed-point subgroup `A(A_{2n-1})^{σₙ}`. -/
def typeAFixedSubgroup (n : ℕ) : Subgroup (ArtinGroup (CoxeterMatrix.A (2 * n - 1))) where
  carrier := { h | typeAFlipAutGroup n h = h }
  one_mem' := map_one _
  mul_mem' {a b} ha hb := by change typeAFlipAutGroup n (a * b) = a * b; rw [map_mul, ha, hb]
  inv_mem' {a} ha := by change typeAFlipAutGroup n a⁻¹ = a⁻¹; rw [map_inv, ha]

/-- Membership criterion for `typeAFixedSubgroup n`. -/
@[simp]
theorem mem_typeAFixedSubgroup_iff (n : ℕ) (h : ArtinGroup (CoxeterMatrix.A (2 * n - 1))) :
    h ∈ typeAFixedSubgroup n ↔ typeAFlipAutGroup n h = h := Iff.rfl

/-- The folded positive generator images `bᵢ⁺ ∈ A⁺(A_{2n-1})`: `tᵢ⁺ * t_{2n-2-i}⁺` for
`i < n - 1`, and `t_{n-1}⁺` for `i = n - 1`. -/
def typeBFoldGenMonoid (n : ℕ) (i : Fin n) : ArtinMonoid (CoxeterMatrix.A (2 * n - 1)) :=
  if h : (i : ℕ) < n - 1 then
    ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) ⟨i.val, by omega⟩ *
      ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) (reversalInvolution n ⟨i.val, by omega⟩)
  else
    ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) ⟨n - 1, by omega⟩

/-- Explicit formula for `typeBFoldGenMonoid n i`. -/
theorem typeBFoldGenMonoid_eq (n : ℕ) (i : Fin n) :
    typeBFoldGenMonoid n i =
      if h : (i : ℕ) < n - 1 then
        ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) ⟨i.val, by omega⟩ *
          ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) ⟨2 * n - 2 - i.val, by omega⟩
      else
        ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) ⟨n - 1, by omega⟩ := by
  by_cases h : (i : ℕ) < n - 1
  · unfold typeBFoldGenMonoid
    simp only [h, ↓reduceDIte]
    have hidx : reversalInvolution n ⟨i.val, by omega⟩ = ⟨2 * n - 2 - i.val, by omega⟩ :=
      Fin.ext (by rw [reversalInvolution_apply]; dsimp only; omega)
    rw [hidx]
  · unfold typeBFoldGenMonoid
    simp only [h, ↓reduceDIte]

/-- The folded group generator images `bᵢ = ι(bᵢ⁺) ∈ A(A_{2n-1})`. -/
def typeBFoldGen (n : ℕ) (i : Fin n) : ArtinGroup (CoxeterMatrix.A (2 * n - 1)) :=
  ArtinMonoid.toArtinGroup (CoxeterMatrix.A (2 * n - 1)) (typeBFoldGenMonoid n i)

/-- Explicit formula for `typeBFoldGen n i`. -/
theorem typeBFoldGen_eq (n : ℕ) (i : Fin n) :
    typeBFoldGen n i =
      if h : (i : ℕ) < n - 1 then
        ArtinGroup.gen (CoxeterMatrix.A (2 * n - 1)) ⟨i.val, by omega⟩ *
          ArtinGroup.gen (CoxeterMatrix.A (2 * n - 1)) ⟨2 * n - 2 - i.val, by omega⟩
      else
        ArtinGroup.gen (CoxeterMatrix.A (2 * n - 1)) ⟨n - 1, by omega⟩ := by
  by_cases h : (i : ℕ) < n - 1 <;>
    simp [typeBFoldGen, typeBFoldGenMonoid_eq, h]

private lemma typeA_comm_of_two_le {m : ℕ} {a b : Fin m}
    (h : (a : ℕ) + 2 ≤ (b : ℕ) ∨ (b : ℕ) + 2 ≤ (a : ℕ)) :
    ArtinMonoid.gen (CoxeterMatrix.A m) a * ArtinMonoid.gen (CoxeterMatrix.A m) b =
      ArtinMonoid.gen (CoxeterMatrix.A m) b * ArtinMonoid.gen (CoxeterMatrix.A m) a := by
  apply ArtinMonoid.gen_mul_gen_comm
  rw [coxeterMatrix_A_apply]
  split_ifs with h1 h2 <;> [omega; omega; rfl]

private lemma typeA_braid_of_adj {m : ℕ} {a b : Fin m}
    (h : (a : ℕ) + 1 = (b : ℕ) ∨ (b : ℕ) + 1 = (a : ℕ)) :
    ArtinMonoid.gen (CoxeterMatrix.A m) a * ArtinMonoid.gen (CoxeterMatrix.A m) b *
        ArtinMonoid.gen (CoxeterMatrix.A m) a =
      ArtinMonoid.gen (CoxeterMatrix.A m) b * ArtinMonoid.gen (CoxeterMatrix.A m) a *
        ArtinMonoid.gen (CoxeterMatrix.A m) b := by
  apply ArtinMonoid.gen_braid
  rw [coxeterMatrix_A_apply]
  split_ifs with h1 h2 <;> [omega; rfl; omega]

private lemma isRightLcm_typeA_of_two_le {m : ℕ} {a b : Fin m}
    (h : (a : ℕ) + 2 ≤ (b : ℕ) ∨ (b : ℕ) + 2 ≤ (a : ℕ)) :
    Monoid.IsRightLcm (ArtinMonoid.gen (CoxeterMatrix.A m) a)
      (ArtinMonoid.gen (CoxeterMatrix.A m) b)
      (ArtinMonoid.gen (CoxeterMatrix.A m) a * ArtinMonoid.gen (CoxeterMatrix.A m) b) := by
  apply isRightLcm_of_eq_two
  rw [coxeterMatrix_A_apply]
  split_ifs with h1 h2 <;> [omega; omega; rfl]

private lemma isRightLcm_typeA_of_adj {m : ℕ} {a b : Fin m}
    (h : (a : ℕ) + 1 = (b : ℕ) ∨ (b : ℕ) + 1 = (a : ℕ)) :
    Monoid.IsRightLcm (ArtinMonoid.gen (CoxeterMatrix.A m) a)
      (ArtinMonoid.gen (CoxeterMatrix.A m) b)
      (ArtinMonoid.gen (CoxeterMatrix.A m) a * ArtinMonoid.gen (CoxeterMatrix.A m) b *
        ArtinMonoid.gen (CoxeterMatrix.A m) a) := by
  apply isRightLcm_of_eq_three
  rw [coxeterMatrix_A_apply]
  split_ifs with h1 h2 <;> [omega; rfl; omega]

private lemma typeBFoldGenMonoid_braid_and_lcm_of_lt {n : ℕ} {i j : Fin n}
    (hij : (i : ℕ) < (j : ℕ)) :
    (CoxeterMatrix.B n i j = 2 ∨ CoxeterMatrix.B n i j = 3 ∨ CoxeterMatrix.B n i j = 4) ∧
      Monoid.alternatingProd (typeBFoldGenMonoid n i) (typeBFoldGenMonoid n j)
          (CoxeterMatrix.B n i j) =
        Monoid.alternatingProd (typeBFoldGenMonoid n j) (typeBFoldGenMonoid n i)
          (CoxeterMatrix.B n i j) ∧
      Monoid.IsRightLcm (typeBFoldGenMonoid n i) (typeBFoldGenMonoid n j)
        (Monoid.alternatingProd (typeBFoldGenMonoid n i) (typeBFoldGenMonoid n j)
          (CoxeterMatrix.B n i j)) := by
  have hn2 : 2 ≤ n := by omega
  have hi_lt : (i : ℕ) < n - 1 := by omega
  let ti : Fin (2 * n - 1) := ⟨i.val, by omega⟩
  let tibar : Fin (2 * n - 1) := reversalInvolution n ti
  have hbi : typeBFoldGenMonoid n i =
      ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) ti *
        ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) tibar := by
    simp [typeBFoldGenMonoid, hi_lt, ti, tibar]
  by_cases hj_last : (j : ℕ) = n - 1
  · have hbj : typeBFoldGenMonoid n j =
        ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) ⟨n - 1, by omega⟩ := by
      simp [typeBFoldGenMonoid, hj_last]
    let mid : Fin (2 * n - 1) := ⟨n - 1, by omega⟩
    by_cases hi_pen : (i : ℕ) = n - 2
    · -- Case 3: m = 4, i = n - 2, j = n - 1
      have hm4 : CoxeterMatrix.B n i j = 4 := by
        rw [coxeterMatrix_B_apply]
        split_ifs with h1 h2 h3 <;> [omega; rfl; omega; omega]
      refine ⟨Or.inr (Or.inr hm4), ?_⟩
      let a := ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) ti
      let b := ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) mid
      let c := ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) tibar
      have hti_val : (ti : ℕ) = n - 2 := hi_pen
      have hmid_val : (mid : ℕ) = n - 1 := rfl
      have htibar_val : (tibar : ℕ) = n := by
        simp only [tibar, reversalInvolution_apply, ti]
        omega
      have hac : a * c = c * a := typeA_comm_of_two_le (by left; omega)
      have haba : a * b * a = b * a * b := typeA_braid_of_adj (by left; omega)
      have hbcb : b * c * b = c * b * c := typeA_braid_of_adj (by left; omega)
      have hca_lcm : Monoid.IsRightLcm c a (c * a) := isRightLcm_typeA_of_two_le (by right; omega)
      have hba_lcm : Monoid.IsRightLcm b a (b * a * b) := isRightLcm_typeA_of_adj (by right; omega)
      have hbc_lcm : Monoid.IsRightLcm b c (b * c * b) := isRightLcm_typeA_of_adj (by left; omega)
      have hab_lcm : Monoid.IsRightLcm a b (a * b * a) := isRightLcm_typeA_of_adj (by left; omega)
      have hbi' : typeBFoldGenMonoid n i = a * c := hbi
      have hbj' : typeBFoldGenMonoid n j = b := hbj
      have hbraid4 : a * c * b * (a * c) * b = b * (a * c) * b * (a * c) := by
        calc
          a * c * b * (a * c) * b
              = a * c * b * (c * a) * b := by rw [hac]
          _ = a * (c * b * c) * a * b := by simp only [mul_assoc]
          _ = a * (b * c * b) * a * b := by rw [← hbcb]
          _ = a * b * c * (b * a * b) := by simp only [mul_assoc]
          _ = a * b * c * (a * b * a) := by rw [← haba]
          _ = a * b * (c * a) * b * a := by simp only [mul_assoc]
          _ = (a * b * a) * c * b * a := by rw [← hac]; simp only [mul_assoc]
          _ = (b * a * b) * c * b * a := by rw [haba]
          _ = b * a * (b * c * b) * a := by simp only [mul_assoc]
          _ = b * a * (c * b * c) * a := by rw [hbcb]
          _ = b * (a * c) * b * (c * a) := by simp only [mul_assoc]
          _ = b * (a * c) * b * (a * c) := by rw [← hac]
      have hlcm_a_cb : Monoid.IsRightLcm a (c * b) (c * b * a * b) := by
        have hstep := Monoid.IsRightLcm.mul_left hca_lcm rfl hba_lcm
        simpa only [mul_assoc] using hstep.symm
      have hlcm_c_ba : Monoid.IsRightLcm c (b * a) (b * c * b * a * b) := by
        have hstep := Monoid.IsRightLcm.mul_left hbc_lcm (mul_assoc b c b) hlcm_a_cb
        simpa only [mul_assoc] using hstep.symm
      have hlcm_ac_b : Monoid.IsRightLcm (a * c) b (a * (b * c * b * a * b)) :=
        Monoid.IsRightLcm.mul_left hab_lcm (mul_assoc a b a) hlcm_c_ba
      have hprod_eq : a * (b * c * b * a * b) = a * c * b * (a * c) * b := by
        calc
          a * (b * c * b * a * b) = a * (c * b * c * a * b) := by rw [hbcb]
          _ = a * c * b * (c * a) * b := by simp only [mul_assoc]
          _ = a * c * b * (a * c) * b := by rw [← hac]
      rw [hm4, hbi', hbj', alternatingProd_four, alternatingProd_four]
      exact ⟨hbraid4, hprod_eq ▸ hlcm_ac_b⟩
    · -- Case 1a: m = 2, i ≤ n - 3, j = n - 1
      have hm2 : CoxeterMatrix.B n i j = 2 := by
        rw [coxeterMatrix_B_apply]
        split_ifs with h1 h2 h3 <;> [omega; omega; omega; rfl]
      refine ⟨Or.inl hm2, ?_⟩
      let a := ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) ti
      let b := ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) tibar
      let c := ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) mid
      have hac : a * c = c * a := typeA_comm_of_two_le (by left; simp [ti, mid]; omega)
      have hbc : b * c = c * b := typeA_comm_of_two_le (by
        right; simp [tibar, mid, reversalInvolution_apply, ti]; omega)
      have hac_lcm : Monoid.IsRightLcm a c (a * c) :=
        isRightLcm_typeA_of_two_le (by left; simp [ti, mid]; omega)
      have hbc_lcm : Monoid.IsRightLcm b c (b * c) :=
        isRightLcm_typeA_of_two_le (by
          right; simp [tibar, mid, reversalInvolution_apply, ti]; omega)
      rw [hm2, hbi, hbj, Monoid.alternatingProd_two, Monoid.alternatingProd_two]
      refine ⟨?_, isRightLcm_mul_left_comm hac_lcm hbc_lcm⟩
      calc
        (a * b) * c = a * (b * c) := mul_assoc _ _ _
        _ = a * (c * b) := by rw [hbc]
        _ = (a * c) * b := (mul_assoc _ _ _).symm
        _ = (c * a) * b := by rw [hac]
        _ = c * (a * b) := mul_assoc _ _ _
  · -- j < n - 1
    have hj_lt : (j : ℕ) < n - 1 := by omega
    let tj : Fin (2 * n - 1) := ⟨j.val, by omega⟩
    let tjbar : Fin (2 * n - 1) := reversalInvolution n tj
    have hbj : typeBFoldGenMonoid n j =
        ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) tj *
          ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) tjbar := by
      simp [typeBFoldGenMonoid, hj_lt, tj, tjbar]
    let a1 := ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) ti
    let c1 := ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) tibar
    let a2 := ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) tj
    let c2 := ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) tjbar
    have ha1c1 : a1 * c1 = c1 * a1 := typeA_comm_of_two_le (by
      left; simp [ti, tibar, reversalInvolution_apply]; omega)
    have ha2c2 : a2 * c2 = c2 * a2 := typeA_comm_of_two_le (by
      left; simp [tj, tjbar, reversalInvolution_apply]; omega)
    have ha1c2 : a1 * c2 = c2 * a1 := typeA_comm_of_two_le (by
      left; simp [ti, tjbar, tj, reversalInvolution_apply]; omega)
    have ha2c1 : a2 * c1 = c1 * a2 := typeA_comm_of_two_le (by
      left; simp [tj, tibar, ti, reversalInvolution_apply]; omega)
    have ha1c2_lcm : Monoid.IsRightLcm a1 c2 (a1 * c2) :=
      isRightLcm_typeA_of_two_le (by left; simp [ti, tjbar, tj, reversalInvolution_apply]; omega)
    by_cases hj_adj : (i : ℕ) + 1 = (j : ℕ)
    · -- Case 2: m = 3, j = i + 1 < n - 1
      have hm3 : CoxeterMatrix.B n i j = 3 := by
        rw [coxeterMatrix_B_apply]
        split_ifs with h1 h2 h3 <;> [omega; omega; rfl; omega]
      refine ⟨Or.inr (Or.inl hm3), ?_⟩
      have ha1a2 : a1 * a2 * a1 = a2 * a1 * a2 :=
        typeA_braid_of_adj (by left; simp [ti, tj, hj_adj])
      have hc1c2 : c1 * c2 * c1 = c2 * c1 * c2 :=
        typeA_braid_of_adj (by
          right; simp [tibar, tjbar, ti, tj, reversalInvolution_apply]; omega)
      have ha1a2_lcm : Monoid.IsRightLcm a1 a2 (a1 * a2 * a1) :=
        isRightLcm_typeA_of_adj (by left; simp [ti, tj, hj_adj])
      have hc1c2_lcm : Monoid.IsRightLcm c1 c2 (c1 * c2 * c1) :=
        isRightLcm_typeA_of_adj (by
          right; simp [tibar, tjbar, ti, tj, reversalInvolution_apply]; omega)
      have ha1c1_lcm : Monoid.IsRightLcm a1 c1 (a1 * c1) :=
        isRightLcm_typeA_of_two_le (by left; simp [ti, tibar, reversalInvolution_apply]; omega)
      have ha2c1_lcm : Monoid.IsRightLcm a2 c1 (a2 * c1) :=
        isRightLcm_typeA_of_two_le (by left; simp [tj, tibar, ti, reversalInvolution_apply]; omega)
      have ha2c2_lcm : Monoid.IsRightLcm a2 c2 (a2 * c2) :=
        isRightLcm_typeA_of_two_le (by left; simp [tj, tjbar, reversalInvolution_apply]; omega)
      have hma_c1_lcm : Monoid.IsRightLcm (a1 * a2 * a1) c1 (a1 * a2 * a1 * c1) :=
        isRightLcm_mul_left_comm (isRightLcm_mul_left_comm ha1c1_lcm ha2c1_lcm) ha1c1_lcm
      have hma_c2_lcm : Monoid.IsRightLcm (a1 * a2 * a1) c2 (a1 * a2 * a1 * c2) :=
        isRightLcm_mul_left_comm (isRightLcm_mul_left_comm ha1c2_lcm ha2c2_lcm) ha1c2_lcm
      have hbraid3 : (a1 * c1) * (a2 * c2) * (a1 * c1) =
          (a2 * c2) * (a1 * c1) * (a2 * c2) := by
        calc
          (a1 * c1) * (a2 * c2) * (a1 * c1)
              = a1 * (c1 * a2) * (c2 * a1) * c1 := by simp only [mul_assoc]
          _ = a1 * (a2 * c1) * (a1 * c2) * c1 := by rw [ha2c1, ha1c2]
          _ = a1 * a2 * (c1 * a1) * c2 * c1 := by simp only [mul_assoc]
          _ = a1 * a2 * (a1 * c1) * c2 * c1 := by rw [ha1c1]
          _ = (a1 * a2 * a1) * (c1 * c2 * c1) := by simp only [mul_assoc]
          _ = (a2 * a1 * a2) * (c2 * c1 * c2) := by rw [ha1a2, hc1c2]
          _ = a2 * a1 * (a2 * c2) * c1 * c2 := by simp only [mul_assoc]
          _ = a2 * a1 * (c2 * a2) * c1 * c2 := by rw [ha2c2]
          _ = a2 * (a1 * c2) * (a2 * c1) * c2 := by simp only [mul_assoc]
          _ = a2 * (c2 * a1) * (c1 * a2) * c2 := by rw [← ha1c2, ← ha2c1]
          _ = (a2 * c2) * (a1 * c1) * (a2 * c2) := by simp only [mul_assoc]
      have hlcm3 : Monoid.IsRightLcm (a1 * c1) (a2 * c2) ((a1 * c1) * (a2 * c2) * (a1 * c1)) := by
        refine ⟨⟨(a2 * c2) * (a1 * c1), mul_assoc _ _ _⟩, ?_, fun z hz1 hz2 ↦ ?_⟩
        · rw [hbraid3]; exact ⟨(a1 * c1) * (a2 * c2), mul_assoc _ _ _⟩
        · have hza1 : Monoid.LeftDvd a1 z :=
            Monoid.leftDvd_trans (Monoid.leftDvd_mul_right a1 c1) hz1
          have hza2 : Monoid.LeftDvd a2 z :=
            Monoid.leftDvd_trans (Monoid.leftDvd_mul_right a2 c2) hz2
          have hzma : Monoid.LeftDvd (a1 * a2 * a1) z := ha1a2_lcm.right.right z hza1 hza2
          rcases hzma with ⟨z', hz'⟩
          have hzma' : Monoid.LeftDvd (a1 * a2 * a1) z := ⟨z', hz'⟩
          have hzc1 : Monoid.LeftDvd c1 z := by
            have hd : Monoid.LeftDvd c1 (c1 * a1) := Monoid.leftDvd_mul_right c1 a1
            rw [← ha1c1] at hd
            exact Monoid.leftDvd_trans hd hz1
          have hzc2 : Monoid.LeftDvd c2 z := by
            have hd : Monoid.LeftDvd c2 (c2 * a2) := Monoid.leftDvd_mul_right c2 a2
            rw [← ha2c2] at hd
            exact Monoid.leftDvd_trans hd hz2
          have hzc1' : Monoid.LeftDvd c1 z' := by
            have h := hma_c1_lcm.right.right z hzma' hzc1
            rw [hz'] at h
            exact (Monoid.leftDvd_mul_left_iff (a1 * a2 * a1) c1 z').mp h
          have hzc2' : Monoid.LeftDvd c2 z' := by
            have h := hma_c2_lcm.right.right z hzma' hzc2
            rw [hz'] at h
            exact (Monoid.leftDvd_mul_left_iff (a1 * a2 * a1) c2 z').mp h
          have hzmc' : Monoid.LeftDvd (c1 * c2 * c1) z' := hc1c2_lcm.right.right z' hzc1' hzc2'
          have hprod3 : (a1 * c1) * (a2 * c2) * (a1 * c1) =
              (a1 * a2 * a1) * (c1 * c2 * c1) := by
            calc
              (a1 * c1) * (a2 * c2) * (a1 * c1)
                  = a1 * (c1 * a2) * (c2 * a1) * c1 := by simp only [mul_assoc]
              _ = a1 * (a2 * c1) * (a1 * c2) * c1 := by rw [ha2c1, ha1c2]
              _ = a1 * a2 * (c1 * a1) * c2 * c1 := by simp only [mul_assoc]
              _ = a1 * a2 * (a1 * c1) * c2 * c1 := by rw [ha1c1]
              _ = (a1 * a2 * a1) * (c1 * c2 * c1) := by simp only [mul_assoc]
          rw [hprod3, hz']
          exact hzmc'.mul_left (a1 * a2 * a1)
      rw [hm3, hbi, hbj, Monoid.alternatingProd_three, Monoid.alternatingProd_three]
      exact ⟨hbraid3, hlcm3⟩
    · -- Case 1b: m = 2, i + 2 ≤ j < n - 1
      have hm2 : CoxeterMatrix.B n i j = 2 := by
        rw [coxeterMatrix_B_apply]
        split_ifs with h1 h2 h3 <;> [omega; omega; omega; rfl]
      refine ⟨Or.inl hm2, ?_⟩
      have ha1a2 : a1 * a2 = a2 * a1 :=
        typeA_comm_of_two_le (by left; simp [ti, tj]; omega)
      have hc1c2 : c1 * c2 = c2 * c1 :=
        typeA_comm_of_two_le (by
          right; simp [tibar, tjbar, ti, tj, reversalInvolution_apply]; omega)
      have ha1a2_lcm : Monoid.IsRightLcm a1 a2 (a1 * a2) :=
        isRightLcm_typeA_of_two_le (by left; simp [ti, tj]; omega)
      have hc1a2_lcm : Monoid.IsRightLcm c1 a2 (c1 * a2) :=
        isRightLcm_typeA_of_two_le (by
          right; simp [tibar, tj, ti, reversalInvolution_apply]; omega)
      have hc1c2_lcm : Monoid.IsRightLcm c1 c2 (c1 * c2) :=
        isRightLcm_typeA_of_two_le (by
          right; simp [tibar, tjbar, ti, tj, reversalInvolution_apply]; omega)
      have hbi_a2_lcm : Monoid.IsRightLcm (a1 * c1) a2 (a1 * c1 * a2) :=
        isRightLcm_mul_left_comm ha1a2_lcm hc1a2_lcm
      have hbi_c2_lcm : Monoid.IsRightLcm (a1 * c1) c2 (a1 * c1 * c2) :=
        isRightLcm_mul_left_comm ha1c2_lcm hc1c2_lcm
      have ha2_bi_lcm : Monoid.IsRightLcm a2 (a1 * c1) (a2 * (a1 * c1)) := by
        rw [show a2 * (a1 * c1) = a1 * c1 * a2 by
          calc
            a2 * (a1 * c1) = (a2 * a1) * c1 := (mul_assoc _ _ _).symm
            _ = (a1 * a2) * c1 := by rw [← ha1a2]
            _ = a1 * (a2 * c1) := mul_assoc _ _ _
            _ = a1 * (c1 * a2) := by rw [ha2c1]
            _ = a1 * c1 * a2 := (mul_assoc _ _ _).symm]
        exact hbi_a2_lcm.symm
      have hc2_bi_lcm : Monoid.IsRightLcm c2 (a1 * c1) (c2 * (a1 * c1)) := by
        rw [show c2 * (a1 * c1) = a1 * c1 * c2 by
          calc
            c2 * (a1 * c1) = (c2 * a1) * c1 := (mul_assoc _ _ _).symm
            _ = (a1 * c2) * c1 := by rw [← ha1c2]
            _ = a1 * (c2 * c1) := mul_assoc _ _ _
            _ = a1 * (c1 * c2) := by rw [← hc1c2]
            _ = a1 * c1 * c2 := (mul_assoc _ _ _).symm]
        exact hbi_c2_lcm.symm
      have hbraid2 : (a1 * c1) * (a2 * c2) = (a2 * c2) * (a1 * c1) := by
        calc
          (a1 * c1) * (a2 * c2) = a1 * (c1 * a2) * c2 := by simp only [mul_assoc]
          _ = a1 * (a2 * c1) * c2 := by rw [ha2c1]
          _ = (a1 * a2) * (c1 * c2) := by simp only [mul_assoc]
          _ = (a2 * a1) * (c2 * c1) := by rw [ha1a2, hc1c2]
          _ = a2 * (a1 * c2) * c1 := by simp only [mul_assoc]
          _ = a2 * (c2 * a1) * c1 := by rw [ha1c2]
          _ = (a2 * c2) * (a1 * c1) := by simp only [mul_assoc]
      have hlcm2 : Monoid.IsRightLcm (a1 * c1) (a2 * c2) ((a1 * c1) * (a2 * c2)) := by
        rw [hbraid2]
        exact (isRightLcm_mul_left_comm ha2_bi_lcm hc2_bi_lcm).symm
      rw [hm2, hbi, hbj, Monoid.alternatingProd_two, Monoid.alternatingProd_two]
      exact ⟨hbraid2, hlcm2⟩

/-- Braid relations and pairwise right LCMs for the folded `Bₙ` generators `typeBFoldGenMonoid n`
in `ArtinMonoid (CoxeterMatrix.A (2 * n - 1))`. -/
theorem typeBFoldGenMonoid_braid_and_lcm (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    (CoxeterMatrix.B n i j = 2 ∨ CoxeterMatrix.B n i j = 3 ∨ CoxeterMatrix.B n i j = 4) ∧
      Monoid.alternatingProd (typeBFoldGenMonoid n i) (typeBFoldGenMonoid n j)
          (CoxeterMatrix.B n i j) =
        Monoid.alternatingProd (typeBFoldGenMonoid n j) (typeBFoldGenMonoid n i)
          (CoxeterMatrix.B n i j) ∧
      Monoid.IsRightLcm (typeBFoldGenMonoid n i) (typeBFoldGenMonoid n j)
        (Monoid.alternatingProd (typeBFoldGenMonoid n i) (typeBFoldGenMonoid n j)
          (CoxeterMatrix.B n i j)) := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact typeBFoldGenMonoid_braid_and_lcm_of_lt hlt
  · obtain ⟨hm, hbraid, hlcm⟩ := typeBFoldGenMonoid_braid_and_lcm_of_lt hgt
    have hsymm : CoxeterMatrix.B n i j = CoxeterMatrix.B n j i := (CoxeterMatrix.B n).symmetric i j
    refine ⟨hsymm ▸ hm, ?_, ?_⟩
    · rw [hsymm]; exact hbraid.symm
    · rw [hsymm, ← hbraid]; exact hlcm.symm

/-- Canonical positive folding homomorphism `Φₙ⁺ : ArtinMonoid (CoxeterMatrix.B n) →*
ArtinMonoid (CoxeterMatrix.A (2 * n - 1))`. -/
def typeBFoldingMonoidHom (n : ℕ) :
    ArtinMonoid (CoxeterMatrix.B n) →* ArtinMonoid (CoxeterMatrix.A (2 * n - 1)) :=
  foldingMonoidHom (CoxeterMatrix.A (2 * n - 1)) (CoxeterMatrix.B n) (typeBFoldGenMonoid n)
    fun _ _ hij ↦ (typeBFoldGenMonoid_braid_and_lcm n hij).right.left

/-- Evaluating `typeBFoldingMonoidHom n` on `ArtinMonoid.gen (CoxeterMatrix.B n) i`. -/
@[simp]
theorem typeBFoldingMonoidHom_gen (n : ℕ) (i : Fin n) :
    typeBFoldingMonoidHom n (ArtinMonoid.gen (CoxeterMatrix.B n) i) = typeBFoldGenMonoid n i :=
  foldingMonoidHom_gen _ _ _ _ i

/-- Canonical group folding homomorphism `Φₙ : ArtinGroup (CoxeterMatrix.B n) →*
ArtinGroup (CoxeterMatrix.A (2 * n - 1))`. -/
def typeBFoldingGroupHom (n : ℕ) :
    ArtinGroup (CoxeterMatrix.B n) →* ArtinGroup (CoxeterMatrix.A (2 * n - 1)) :=
  foldingGroupHom (CoxeterMatrix.A (2 * n - 1)) (CoxeterMatrix.B n) (typeBFoldGenMonoid n)
    fun _ _ hij ↦ (typeBFoldGenMonoid_braid_and_lcm n hij).right.left

/-- Evaluating `typeBFoldingGroupHom n` on `ArtinGroup.gen (CoxeterMatrix.B n) i`. -/
@[simp]
theorem typeBFoldingGroupHom_gen (n : ℕ) (i : Fin n) :
    typeBFoldingGroupHom n (ArtinGroup.gen (CoxeterMatrix.B n) i) = typeBFoldGen n i :=
  foldingGroupHom_gen _ _ _ _ i

/-- Compatibility of `typeBFoldingGroupHom n` and `typeBFoldingMonoidHom n` with
`ArtinMonoid.toArtinGroup`. -/
theorem typeBFoldingGroupHom_comp_toArtinGroup (n : ℕ) :
    (typeBFoldingGroupHom n).comp (ArtinMonoid.toArtinGroup (CoxeterMatrix.B n)) =
      (ArtinMonoid.toArtinGroup (CoxeterMatrix.A (2 * n - 1))).comp
        (typeBFoldingMonoidHom n) :=
  foldingGroupHom_comp_toArtinGroup _ _ _ _

/-- The `ZMod 2`-action on `Fin (2 * n - 1)` generated by `reversalInvolution n`. -/
def typeAFlipAction (n : ℕ) :
    Multiplicative (ZMod 2) →* Equiv.Perm (Fin (2 * n - 1)) where
  toFun g := if g.toAdd = 0 then 1 else reversalInvolution n
  map_one' := by simp
  map_mul' g₁ g₂ := by
    have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have hmul : reversalInvolution n * reversalInvolution n = 1 := by
      ext j
      simp [reversalInvolution]
    rcases hz g₁.toAdd with h1 | h1 <;> rcases hz g₂.toAdd with h2 | h2
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · have hzero : (g₁ * g₂).toAdd = 0 := by rw [toAdd_mul, h1, h2]; decide
      simp [h1, h2, hzero, hmul]

/-- Explicit formula for `typeAFlipAction n g`. -/
theorem typeAFlipAction_apply (n : ℕ) (g : Multiplicative (ZMod 2)) :
    typeAFlipAction n g = if g.toAdd = 0 then 1 else reversalInvolution n := by
  unfold typeAFlipAction
  rfl

/-- `typeAFlipAction n` preserves `CoxeterMatrix.A (2 * n - 1)`. -/
theorem coxeterMatrix_A_typeAFlipAction (n : ℕ) (g : Multiplicative (ZMod 2))
    (a b : Fin (2 * n - 1)) :
    CoxeterMatrix.A (2 * n - 1) (typeAFlipAction n g a) (typeAFlipAction n g b) =
      CoxeterMatrix.A (2 * n - 1) a b := by
  change CoxeterMatrix.A (2 * n - 1)
      ((if g.toAdd = 0 then 1 else reversalInvolution n) a)
      ((if g.toAdd = 0 then 1 else reversalInvolution n) b) =
    CoxeterMatrix.A (2 * n - 1) a b
  split_ifs
  · rfl
  · exact coxeterMatrix_A_reversalInvolution n a b

/-- The orbit projection `πₙ : Fin (2 * n - 1) → Fin n` folding `j` and `2n - 2 - j` onto
`min j (2n - 2 - j)`. -/
def typeBFoldingProj (n : ℕ) (j : Fin (2 * n - 1)) : Fin n :=
  if h : (j : ℕ) < n then ⟨j.val, h⟩
  else ⟨(2 * n - 1) - 1 - j.val, by omega⟩

/-- Explicit formula for `typeBFoldingProj n j`. -/
theorem typeBFoldingProj_eq (n : ℕ) (j : Fin (2 * n - 1)) :
    typeBFoldingProj n j =
      if h : (j : ℕ) < n then ⟨j.val, h⟩
      else ⟨(2 * n - 1) - 1 - j.val, by omega⟩ := by
  unfold typeBFoldingProj
  rfl

/-- Surjectivity, `ZMod 2`-orbit fibers, fixed-point equivalence, and generator matching for
`typeBFoldingProj n`. -/
theorem typeBFoldingProj_orbit_match (n : ℕ) :
    Function.Surjective (typeBFoldingProj n) ∧
      (∀ a b : Fin (2 * n - 1), typeBFoldingProj n a = typeBFoldingProj n b ↔
        ∃ g : Multiplicative (ZMod 2), typeAFlipAction n g a = b) ∧
      monoidFixedSubmonoid (CoxeterMatrix.A (2 * n - 1)) (typeAFlipAction n)
        (coxeterMatrix_A_typeAFlipAction n) = typeAFixedSubmonoid n ∧
      groupFixedSubgroup (CoxeterMatrix.A (2 * n - 1)) (typeAFlipAction n)
        (coxeterMatrix_A_typeAFlipAction n) = typeAFixedSubgroup n ∧
      ∀ i : Fin n,
        orbitDeltaMonoid (TauCeti.permCoxeterSystem (2 * n)) (typeBFoldingProj n) i =
          typeBFoldGenMonoid n i := by
  have hsurj : Function.Surjective (typeBFoldingProj n) := by
    intro i
    refine ⟨⟨i.val, by omega⟩, ?_⟩
    simp [typeBFoldingProj, i.isLt]
  have horbit : ∀ a b : Fin (2 * n - 1), typeBFoldingProj n a = typeBFoldingProj n b ↔
      ∃ g : Multiplicative (ZMod 2), typeAFlipAction n g a = b := by
    intro a b
    have hn : 1 ≤ n := by have := a.isLt; omega
    have hproj_eq : typeBFoldingProj n a = typeBFoldingProj n b ↔
        a = b ∨ reversalInvolution n a = b := by
      simp only [typeBFoldingProj, reversalInvolution, Fin.revPerm_apply, Fin.ext_iff, Fin.val_rev]
      split_ifs with ha hb <;> dsimp only <;> omega
    rw [hproj_eq]
    constructor
    · rintro (rfl | h)
      · exact ⟨1, by simp⟩
      · refine ⟨Multiplicative.ofAdd (1 : ZMod 2), ?_⟩
        simp [typeAFlipAction, h]
    · rintro ⟨g, rfl⟩
      change a = (if g.toAdd = 0 then 1 else reversalInvolution n) a ∨
        reversalInvolution n a = (if g.toAdd = 0 then 1 else reversalInvolution n) a
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hgen_one : typeAFlipAction n (Multiplicative.ofAdd (1 : ZMod 2)) =
      reversalInvolution n := by
    simp [typeAFlipAction]
  have hzmod : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hact_mon : monoidPermAct (CoxeterMatrix.A (2 * n - 1)) (typeAFlipAction n)
      (coxeterMatrix_A_typeAFlipAction n) (Multiplicative.ofAdd (1 : ZMod 2)) =
      typeAFlipAutMonoid n := by
    ext x
    exact DFunLike.congr_fun
      (ArtinMonoid.hom_ext
        (φ := (monoidPermAct (CoxeterMatrix.A (2 * n - 1)) (typeAFlipAction n)
          (coxeterMatrix_A_typeAFlipAction n) (Multiplicative.ofAdd (1 : ZMod 2))).toMonoidHom)
        (ψ := (typeAFlipAutMonoid n).toMonoidHom)
        fun j ↦ by simp [hgen_one]) x
  have hact_grp : groupPermAct (CoxeterMatrix.A (2 * n - 1)) (typeAFlipAction n)
      (coxeterMatrix_A_typeAFlipAction n) (Multiplicative.ofAdd (1 : ZMod 2)) =
      typeAFlipAutGroup n := by
    ext h
    exact DFunLike.congr_fun
      (ArtinGroup.hom_ext (CoxeterMatrix.A (2 * n - 1))
        (f := (groupPermAct (CoxeterMatrix.A (2 * n - 1)) (typeAFlipAction n)
          (coxeterMatrix_A_typeAFlipAction n) (Multiplicative.ofAdd (1 : ZMod 2))).toMonoidHom)
        (g := (typeAFlipAutGroup n).toMonoidHom)
        fun j ↦ by simp [hgen_one]) h
  have hfixed_mon : monoidFixedSubmonoid (CoxeterMatrix.A (2 * n - 1)) (typeAFlipAction n)
      (coxeterMatrix_A_typeAFlipAction n) = typeAFixedSubmonoid n := by
    ext x
    simp only [mem_monoidFixedSubmonoid_iff, mem_typeAFixedSubmonoid_iff]
    constructor
    · intro hx
      rw [← hact_mon]
      exact hx (Multiplicative.ofAdd (1 : ZMod 2))
    · intro hx g
      rcases hzmod g.toAdd with h0 | h1
      · have hg1 : g = 1 := Multiplicative.toAdd.injective h0
        rw [hg1, map_one, MulAut.one_apply]
      · have hgε : g = Multiplicative.ofAdd (1 : ZMod 2) := Multiplicative.toAdd.injective h1
        rw [hgε, hact_mon, hx]
  have hfixed_grp : groupFixedSubgroup (CoxeterMatrix.A (2 * n - 1)) (typeAFlipAction n)
      (coxeterMatrix_A_typeAFlipAction n) = typeAFixedSubgroup n := by
    ext h
    simp only [mem_groupFixedSubgroup_iff, mem_typeAFixedSubgroup_iff]
    constructor
    · intro hh
      rw [← hact_grp]
      exact hh (Multiplicative.ofAdd (1 : ZMod 2))
    · intro hh g
      rcases hzmod g.toAdd with h0 | h1
      · have hg1 : g = 1 := Multiplicative.toAdd.injective h0
        rw [hg1, map_one, MulAut.one_apply]
      · have hgε : g = Multiplicative.ofAdd (1 : ZMod 2) := Multiplicative.toAdd.injective h1
        rw [hgε, hact_grp, hh]
  have hmatch : ∀ i : Fin n,
      orbitDeltaMonoid (TauCeti.permCoxeterSystem (2 * n)) (typeBFoldingProj n) i =
        typeBFoldGenMonoid n i := by
    intro i
    have hn : 1 ≤ n := by have := i.isLt; omega
    have hdelta := (orbitDeltaMonoid_isRightLcmSet_and_isLeftLcmSet
      (TauCeti.permCoxeterSystem (2 * n)) (typeBFoldingProj n) i).left
    have hbi : Monoid.IsRightLcmSet
        (ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) '' (typeBFoldingProj n ⁻¹' {i}))
        (typeBFoldGenMonoid n i) := by
      by_cases hi : (i : ℕ) < n - 1
      · have hfiber : typeBFoldingProj n ⁻¹' {i} =
            ({⟨i.val, by omega⟩, reversalInvolution n ⟨i.val, by omega⟩} :
              Set (Fin (2 * n - 1))) := by
          ext j
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff,
            typeBFoldingProj, reversalInvolution, Fin.revPerm_apply, Fin.ext_iff, Fin.val_rev]
          split_ifs with hj <;> dsimp only <;> omega
        have himg : ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) '' (typeBFoldingProj n ⁻¹' {i}) =
            {ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) ⟨i.val, by omega⟩,
             ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1))
               (reversalInvolution n ⟨i.val, by omega⟩)} := by
          rw [hfiber, Set.image_pair]
        rw [himg, Monoid.isRightLcmSet_pair_iff]
        have hlt : typeBFoldGenMonoid n i =
            ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) ⟨i.val, by omega⟩ *
              ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1))
                (reversalInvolution n ⟨i.val, by omega⟩) := by
          simp [typeBFoldGenMonoid, hi]
        rw [hlt]
        exact isRightLcm_typeA_of_two_le (by left; simp [reversalInvolution]; omega)
      · have hi_last : (i : ℕ) = n - 1 := by omega
        have hfiber : typeBFoldingProj n ⁻¹' {i} =
            ({⟨n - 1, by omega⟩} : Set (Fin (2 * n - 1))) := by
          ext j
          simp only [Set.mem_preimage, Set.mem_singleton_iff, typeBFoldingProj, Fin.ext_iff]
          split_ifs with hj <;> dsimp only <;> omega
        have himg : ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) '' (typeBFoldingProj n ⁻¹' {i}) =
            {ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) ⟨n - 1, by omega⟩} := by
          rw [hfiber, Set.image_singleton]
        have hlast : typeBFoldGenMonoid n i =
            ArtinMonoid.gen (CoxeterMatrix.A (2 * n - 1)) ⟨n - 1, by omega⟩ := by
          simp [typeBFoldGenMonoid, hi]
        rw [himg, hlast]
        exact ⟨fun _ hx ↦ (Set.mem_singleton_iff.mp hx).symm ▸ Monoid.leftDvd_refl _,
          fun z hz ↦ hz _ rfl⟩
    exact hdelta.unique (ArtinMonoid.hasNoNontrivialUnit _) hbi
  exact ⟨hsurj, horbit, hfixed_mon, hfixed_grp, hmatch⟩

/-- **Crisp's symmetrical subgroup theorem for positive monoids**: for every `n : ℕ`,
`typeBFoldingMonoidHom n : ArtinMonoid (CoxeterMatrix.B n) →*
ArtinMonoid (CoxeterMatrix.A (2 * n - 1))` is injective and has range `typeAFixedSubmonoid n`. -/
theorem typeBFoldingMonoidHom_injective_and_range (n : ℕ) :
    Function.Injective (typeBFoldingMonoidHom n) ∧
      MonoidHom.mrange (typeBFoldingMonoidHom n) = typeAFixedSubmonoid n := by
  obtain ⟨hsurj, horbit, hfixed_mon, _, hmatch⟩ := typeBFoldingProj_orbit_match n
  have hbraid : ∀ i j : Fin n, i ≠ j →
      Monoid.alternatingProd
          (orbitDeltaMonoid (TauCeti.permCoxeterSystem (2 * n)) (typeBFoldingProj n) i)
          (orbitDeltaMonoid (TauCeti.permCoxeterSystem (2 * n)) (typeBFoldingProj n) j)
          (CoxeterMatrix.B n i j) =
        Monoid.alternatingProd
          (orbitDeltaMonoid (TauCeti.permCoxeterSystem (2 * n)) (typeBFoldingProj n) j)
          (orbitDeltaMonoid (TauCeti.permCoxeterSystem (2 * n)) (typeBFoldingProj n) i)
          (CoxeterMatrix.B n i j) := by
    intro i j hij
    rw [hmatch i, hmatch j]
    exact (typeBFoldGenMonoid_braid_and_lcm n hij).right.left
  have hlcm : ∀ i j : Fin n, i ≠ j →
      Monoid.IsRightLcm
        (orbitDeltaMonoid (TauCeti.permCoxeterSystem (2 * n)) (typeBFoldingProj n) i)
        (orbitDeltaMonoid (TauCeti.permCoxeterSystem (2 * n)) (typeBFoldingProj n) j)
        (Monoid.alternatingProd
          (orbitDeltaMonoid (TauCeti.permCoxeterSystem (2 * n)) (typeBFoldingProj n) i)
          (orbitDeltaMonoid (TauCeti.permCoxeterSystem (2 * n)) (typeBFoldingProj n) j)
          (CoxeterMatrix.B n i j)) := by
    intro i j hij
    rw [hmatch i, hmatch j]
    exact (typeBFoldGenMonoid_braid_and_lcm n hij).right.right
  have hm_ne : ∀ i j : Fin n, i ≠ j → CoxeterMatrix.B n i j ≠ 0 := by
    intro i j hij
    rcases (typeBFoldGenMonoid_braid_and_lcm n hij).left with h | h | h <;> omega
  have hcrisp := orbitFoldingMonoidHom_injective_and_range
    (TauCeti.permCoxeterSystem (2 * n)) (typeAFlipAction n) (coxeterMatrix_A_typeAFlipAction n)
    hsurj horbit (CoxeterMatrix.B n) hm_ne hbraid hlcm
  have hhom : typeBFoldingMonoidHom n =
      orbitFoldingMonoidHom (TauCeti.permCoxeterSystem (2 * n)) (typeBFoldingProj n)
        (CoxeterMatrix.B n) hbraid := by
    apply ArtinMonoid.hom_ext
    intro i
    simp [orbitFoldingMonoidHom_gen, hmatch i]
  rw [hhom, ← hfixed_mon]
  exact hcrisp

/-- **Crisp's symmetrical subgroup theorem for Artin--Tits groups**: for every `n : ℕ`,
`typeBFoldingGroupHom n : ArtinGroup (CoxeterMatrix.B n) →*
ArtinGroup (CoxeterMatrix.A (2 * n - 1))` is injective and has range `typeAFixedSubgroup n`. -/
theorem typeBFoldingGroupHom_injective_and_range (n : ℕ) :
    Function.Injective (typeBFoldingGroupHom n) ∧
      (typeBFoldingGroupHom n).range = typeAFixedSubgroup n := by
  obtain ⟨hsurj, horbit, _, hfixed_grp, hmatch⟩ := typeBFoldingProj_orbit_match n
  have hbraid : ∀ i j : Fin n, i ≠ j →
      Monoid.alternatingProd
          (orbitDeltaMonoid (TauCeti.permCoxeterSystem (2 * n)) (typeBFoldingProj n) i)
          (orbitDeltaMonoid (TauCeti.permCoxeterSystem (2 * n)) (typeBFoldingProj n) j)
          (CoxeterMatrix.B n i j) =
        Monoid.alternatingProd
          (orbitDeltaMonoid (TauCeti.permCoxeterSystem (2 * n)) (typeBFoldingProj n) j)
          (orbitDeltaMonoid (TauCeti.permCoxeterSystem (2 * n)) (typeBFoldingProj n) i)
          (CoxeterMatrix.B n i j) := by
    intro i j hij
    rw [hmatch i, hmatch j]
    exact (typeBFoldGenMonoid_braid_and_lcm n hij).right.left
  have hlcm : ∀ i j : Fin n, i ≠ j →
      Monoid.IsRightLcm
        (orbitDeltaMonoid (TauCeti.permCoxeterSystem (2 * n)) (typeBFoldingProj n) i)
        (orbitDeltaMonoid (TauCeti.permCoxeterSystem (2 * n)) (typeBFoldingProj n) j)
        (Monoid.alternatingProd
          (orbitDeltaMonoid (TauCeti.permCoxeterSystem (2 * n)) (typeBFoldingProj n) i)
          (orbitDeltaMonoid (TauCeti.permCoxeterSystem (2 * n)) (typeBFoldingProj n) j)
          (CoxeterMatrix.B n i j)) := by
    intro i j hij
    rw [hmatch i, hmatch j]
    exact (typeBFoldGenMonoid_braid_and_lcm n hij).right.right
  have hm_ne : ∀ i j : Fin n, i ≠ j → CoxeterMatrix.B n i j ≠ 0 := by
    intro i j hij
    rcases (typeBFoldGenMonoid_braid_and_lcm n hij).left with h | h | h <;> omega
  have hinj := orbitFoldingGroupHom_injective (TauCeti.permCoxeterSystem (2 * n))
    (typeAFlipAction n) (coxeterMatrix_A_typeAFlipAction n)
    hsurj horbit (CoxeterMatrix.B n) (SignedPerm.coxeterSystem n) hm_ne hbraid hlcm
  have hrng := orbitFoldingGroupHom_range (TauCeti.permCoxeterSystem (2 * n))
    (typeAFlipAction n) (coxeterMatrix_A_typeAFlipAction n)
    hsurj horbit (CoxeterMatrix.B n) hm_ne hbraid hlcm
  have hhom : typeBFoldingGroupHom n =
      orbitFoldingGroupHom (TauCeti.permCoxeterSystem (2 * n)) (typeBFoldingProj n)
        (CoxeterMatrix.B n) hbraid := by
    apply ArtinGroup.hom_ext
    intro i
    simp [orbitFoldingGroupHom_gen, orbitDelta_def, typeBFoldGen, hmatch i]
  rw [hhom, ← hfixed_grp]
  exact ⟨hinj, hrng⟩

/-- Canonical group isomorphism `ArtinGroup (CoxeterMatrix.B n) ≃* typeAFixedSubgroup n`
identifying the type-`Bₙ` Artin group with the `σₙ`-fixed subgroup of `A(A_{2n-1})`. -/
noncomputable def typeBFoldingGroupEquiv (n : ℕ) :
    ArtinGroup (CoxeterMatrix.B n) ≃* typeAFixedSubgroup n :=
  (MulEquiv.ofBijective (typeBFoldingGroupHom n).rangeRestrict
    ⟨fun _ _ h ↦ (typeBFoldingGroupHom_injective_and_range n).left (congrArg Subtype.val h),
      (typeBFoldingGroupHom n).rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr (typeBFoldingGroupHom_injective_and_range n).right)

/-- Underlying element of `typeBFoldingGroupEquiv n` in `ArtinGroup (CoxeterMatrix.A (2 * n - 1))`
equals `typeBFoldingGroupHom n`. -/
@[simp]
theorem coe_typeBFoldingGroupEquiv (n : ℕ) (g : ArtinGroup (CoxeterMatrix.B n)) :
    (typeBFoldingGroupEquiv n g : ArtinGroup (CoxeterMatrix.A (2 * n - 1))) =
      typeBFoldingGroupHom n g := by
  unfold typeBFoldingGroupEquiv
  rfl

end TypeBFolding

/-! ### Part 4: Low-rank, fraction-uniqueness, and parabolic sharpness checks -/

section ConcreteChecks

/-- Rank-1 folding: `typeAFlipAutGroup 1 = 1` and `typeBFoldingGroupEquiv 1` maps `s₀` to `t₀`. -/
theorem typeBFolding_rank_one :
    typeAFlipAutGroup 1 = 1 ∧
      (typeBFoldingGroupEquiv 1 (ArtinGroup.gen (CoxeterMatrix.B 1) 0) :
        ArtinGroup (CoxeterMatrix.A 1)) = ArtinGroup.gen (CoxeterMatrix.A 1) 0 := by
  refine ⟨?_, ?_⟩
  · ext h
    exact DFunLike.congr_fun
      (ArtinGroup.hom_ext (CoxeterMatrix.A 1)
        (f := (typeAFlipAutGroup 1).toMonoidHom)
        (g := MonoidHom.id (ArtinGroup (CoxeterMatrix.A 1)))
        fun j ↦ by
          have hj : reversalInvolution 1 j = j := Fin.ext (by
            have hlt := j.isLt
            rw [reversalInvolution_apply]
            omega)
          change typeAFlipAutGroup 1 (ArtinGroup.gen (CoxeterMatrix.A (2 * 1 - 1)) j) =
            ArtinGroup.gen (CoxeterMatrix.A (2 * 1 - 1)) j
          rw [typeAFlipAutGroup_gen, hj]) h
  · rw [coe_typeBFoldingGroupEquiv, typeBFoldingGroupHom_gen, typeBFoldGen_eq]
    simp

/-- Type `B₂ ↪ A₃` folding: `σ₂` swaps `t₀ ↔ t₂` and fixes `t₁`, `t₀ * t₂ * t₁⁻¹ ∈ A(A₃)^{σ₂}`
has reduced right Charney fraction `(t₀⁺ * t₂⁺, t₁⁺)`, whereas `t₀ * t₁⁻¹ ∉ A(A₃)^{σ₂}`. -/
theorem typeBFolding_B2_A3_sym_and_asym :
    typeAFlipAutGroup 2 (ArtinGroup.gen (CoxeterMatrix.A 3) 0) =
        ArtinGroup.gen (CoxeterMatrix.A 3) 2 ∧
      typeAFlipAutGroup 2 (ArtinGroup.gen (CoxeterMatrix.A 3) 1) =
        ArtinGroup.gen (CoxeterMatrix.A 3) 1 ∧
      typeAFlipAutGroup 2 (ArtinGroup.gen (CoxeterMatrix.A 3) 2) =
        ArtinGroup.gen (CoxeterMatrix.A 3) 0 ∧
      (typeBFoldingGroupEquiv 2 (ArtinGroup.gen (CoxeterMatrix.B 2) 0) :
        ArtinGroup (CoxeterMatrix.A 3)) =
        ArtinGroup.gen (CoxeterMatrix.A 3) 0 * ArtinGroup.gen (CoxeterMatrix.A 3) 2 ∧
      (typeBFoldingGroupEquiv 2 (ArtinGroup.gen (CoxeterMatrix.B 2) 1) :
        ArtinGroup (CoxeterMatrix.A 3)) = ArtinGroup.gen (CoxeterMatrix.A 3) 1 ∧
      ArtinGroup.gen (CoxeterMatrix.A 3) 0 * ArtinGroup.gen (CoxeterMatrix.A 3) 2 *
        (ArtinGroup.gen (CoxeterMatrix.A 3) 1)⁻¹ ∈ typeAFixedSubgroup 2 ∧
      charneyRightNum (TauCeti.permCoxeterSystem 4)
          (ArtinGroup.gen (CoxeterMatrix.A 3) 0 * ArtinGroup.gen (CoxeterMatrix.A 3) 2 *
            (ArtinGroup.gen (CoxeterMatrix.A 3) 1)⁻¹) =
        ArtinMonoid.gen (CoxeterMatrix.A 3) 0 * ArtinMonoid.gen (CoxeterMatrix.A 3) 2 ∧
      charneyRightDen (TauCeti.permCoxeterSystem 4)
          (ArtinGroup.gen (CoxeterMatrix.A 3) 0 * ArtinGroup.gen (CoxeterMatrix.A 3) 2 *
            (ArtinGroup.gen (CoxeterMatrix.A 3) 1)⁻¹) =
        ArtinMonoid.gen (CoxeterMatrix.A 3) 1 ∧
      ArtinGroup.gen (CoxeterMatrix.A 3) 0 * (ArtinGroup.gen (CoxeterMatrix.A 3) 1)⁻¹ ∉
        typeAFixedSubgroup 2 := by
  let t0 := ArtinGroup.gen (CoxeterMatrix.A 3) 0
  let t1 := ArtinGroup.gen (CoxeterMatrix.A 3) 1
  let t2 := ArtinGroup.gen (CoxeterMatrix.A 3) 2
  let t0m := ArtinMonoid.gen (CoxeterMatrix.A 3) 0
  let t1m := ArtinMonoid.gen (CoxeterMatrix.A 3) 1
  let t2m := ArtinMonoid.gen (CoxeterMatrix.A 3) 2
  let cs3 := TauCeti.permCoxeterSystem 4
  have hs0 : typeAFlipAutGroup 2 t0 = t2 := by
    change typeAFlipAutGroup 2 (ArtinGroup.gen (CoxeterMatrix.A 3) 0) = _
    rw [typeAFlipAutGroup_gen]
    exact congrArg (ArtinGroup.gen (CoxeterMatrix.A 3)) (by decide)
  have hs1 : typeAFlipAutGroup 2 t1 = t1 := by
    change typeAFlipAutGroup 2 (ArtinGroup.gen (CoxeterMatrix.A 3) 1) = _
    rw [typeAFlipAutGroup_gen]
    exact congrArg (ArtinGroup.gen (CoxeterMatrix.A 3)) (by decide)
  have hs2 : typeAFlipAutGroup 2 t2 = t0 := by
    change typeAFlipAutGroup 2 (ArtinGroup.gen (CoxeterMatrix.A 3) 2) = _
    rw [typeAFlipAutGroup_gen]
    exact congrArg (ArtinGroup.gen (CoxeterMatrix.A 3)) (by decide)
  have hcomm : t0 * t2 = t2 * t0 := by
    apply ArtinGroup.gen_mul_gen_comm
    rw [coxeterMatrix_A_apply]
    decide
  have hsym_mem : t0 * t2 * t1⁻¹ ∈ typeAFixedSubgroup 2 := by
    rw [mem_typeAFixedSubgroup_iff, map_mul, map_mul, map_inv, hs0, hs2, hs1, ← hcomm]
  have hgcd_sym : Monoid.IsRightGcd (t0m * t2m) t1m 1 := by
    refine ⟨Monoid.rightDvd_one _, Monoid.rightDvd_one _, fun z hz1 hz2 ↦ ?_⟩
    have hlen : ArtinMonoid.wordLen (CoxeterMatrix.A 3) z ≤ 1 := by
      simpa [t1m] using ArtinMonoid.wordLen_le_of_rightDvd hz2
    have h0 : ArtinMonoid.wordLen (CoxeterMatrix.A 3) z = 0 := by
      by_contra hne
      have hzlen1 : ArtinMonoid.wordLen (CoxeterMatrix.A 3) z = 1 := by omega
      obtain ⟨k, rfl⟩ := (ArtinMonoid.wordLen_eq_one_iff).mp hzlen1
      rcases hz2 with ⟨u, hu⟩
      have hu0 : ArtinMonoid.wordLen (CoxeterMatrix.A 3) u = 0 := by
        have := congrArg (ArtinMonoid.wordLen (CoxeterMatrix.A 3)) hu
        simp only [ArtinMonoid.wordLen_mul, ArtinMonoid.wordLen_gen, t1m] at this
        omega
      have hu1 : u = 1 := ArtinMonoid.wordLen_eq_zero_iff.mp hu0
      rw [hu1, one_mul] at hu
      have hk1 : k = 1 := ArtinMonoid.gen_injective _ hu.symm
      subst hk1
      have hmem : ArtinMonoid.gen (CoxeterMatrix.A 3) 1 ∈
          Set.range (parabolicMonoidHom (CoxeterMatrix.A 3) ({0, 2} : Set (Fin 3))) := by
        apply mem_range_parabolicMonoidHom_of_rightDvd _ hz1
        refine ⟨ArtinMonoid.gen ((CoxeterMatrix.A 3).restrict ({0, 2} : Set (Fin 3)))
            ⟨0, by simp⟩ *
          ArtinMonoid.gen ((CoxeterMatrix.A 3).restrict ({0, 2} : Set (Fin 3)))
            ⟨2, by simp⟩, ?_⟩
        rw [map_mul, parabolicMonoidHom_gen, parabolicMonoidHom_gen]
      rw [gen_mem_range_parabolicMonoidHom_iff] at hmem
      simp at hmem
    have hz1_eq : z = 1 := ArtinMonoid.wordLen_eq_zero_iff.mp h0
    rw [hz1_eq]
    exact Monoid.rightDvd_one 1
  have hrep_sym : t0 * t2 * t1⁻¹ =
      ArtinMonoid.toArtinGroup (CoxeterMatrix.A 3) (t0m * t2m) *
        (ArtinMonoid.toArtinGroup (CoxeterMatrix.A 3) t1m)⁻¹ := by
    simp [t0, t1, t2, t0m, t1m, t2m]
  have hchar_sym := charneyRightFraction_eq_of cs3 hrep_sym hgcd_sym
  have hasym : t0 * t1⁻¹ ∉ typeAFixedSubgroup 2 := by
    intro hmem
    rw [mem_typeAFixedSubgroup_iff, map_mul, map_inv, hs0, hs1] at hmem
    have h20 : t2 = t0 := mul_right_cancel hmem
    let φ : ArtinGroup (CoxeterMatrix.A 3) →* Equiv.Perm (Fin 4) :=
      ArtinGroup.lift (CoxeterMatrix.A 3) (fun k ↦ Equiv.swap k.castSucc k.succ) fun i j ↦ by
        rw [prod_map_braidWord_eq_iff_alternatingProd]
        fin_cases i <;> fin_cases j <;> decide
    have hperm := congrArg (fun g ↦ φ g 0) h20
    have h2 : φ t2 0 = 0 := by
      dsimp only [φ, t2]; rw [ArtinGroup.lift_gen]; decide
    have h0 : φ t0 0 = 1 := by
      simp [φ, t0, ArtinGroup.lift_gen]
    rw [h2, h0] at hperm
    exact (by decide : (0 : Fin 4) ≠ 1) hperm
  refine ⟨hs0, hs1, hs2, ?_, ?_, hsym_mem, hchar_sym.left, hchar_sym.right, hasym⟩
  · rw [coe_typeBFoldingGroupEquiv, typeBFoldingGroupHom_gen, typeBFoldGen_eq]
    simp only [Fin.val_zero, show (0 : ℕ) < 2 - 1 by omega, ↓reduceDIte]
    exact congrArg (fun k ↦ ArtinGroup.gen (CoxeterMatrix.A 3) 0 *
      ArtinGroup.gen (CoxeterMatrix.A 3) k) (by decide)
  · rw [coe_typeBFoldingGroupEquiv, typeBFoldingGroupHom_gen, typeBFoldGen_eq]
    simp

/-- GCD-freeness, fraction non-uniqueness without GCD-freeness, and parabolic non-containment in
`ArtinGroup (CoxeterMatrix.A 2)`. -/
theorem charneyRight_A2_parabolic_sharpness :
    Monoid.IsRightGcd
        (ArtinMonoid.gen (CoxeterMatrix.A 2) 0) (ArtinMonoid.gen (CoxeterMatrix.A 2) 1) 1 ∧
      charneyRightNum (TauCeti.permCoxeterSystem 3)
          (ArtinGroup.gen (CoxeterMatrix.A 2) 0 * (ArtinGroup.gen (CoxeterMatrix.A 2) 1)⁻¹) =
        ArtinMonoid.gen (CoxeterMatrix.A 2) 0 ∧
      charneyRightDen (TauCeti.permCoxeterSystem 3)
          (ArtinGroup.gen (CoxeterMatrix.A 2) 0 * (ArtinGroup.gen (CoxeterMatrix.A 2) 1)⁻¹) =
        ArtinMonoid.gen (CoxeterMatrix.A 2) 1 ∧
      ArtinMonoid.toArtinGroup (CoxeterMatrix.A 2)
            (ArtinMonoid.gen (CoxeterMatrix.A 2) 0 * ArtinMonoid.gen (CoxeterMatrix.A 2) 1) *
          (ArtinMonoid.toArtinGroup (CoxeterMatrix.A 2)
            (ArtinMonoid.gen (CoxeterMatrix.A 2) 1 ^ 2))⁻¹ =
        ArtinGroup.gen (CoxeterMatrix.A 2) 0 * (ArtinGroup.gen (CoxeterMatrix.A 2) 1)⁻¹ ∧
      Monoid.RightDvd
        (ArtinMonoid.gen (CoxeterMatrix.A 2) 0 * ArtinMonoid.gen (CoxeterMatrix.A 2) 1)
        (ArtinMonoid.gen (CoxeterMatrix.A 2) 1) ∧
      Monoid.RightDvd
        (ArtinMonoid.gen (CoxeterMatrix.A 2) 1 ^ 2)
        (ArtinMonoid.gen (CoxeterMatrix.A 2) 1) ∧
      ArtinGroup.gen (CoxeterMatrix.A 2) 0 * (ArtinGroup.gen (CoxeterMatrix.A 2) 1)⁻¹ ∉
        Subgroup.closure (ArtinGroup.gen (CoxeterMatrix.A 2) '' ({0} : Set (Fin 2))) := by
  let t0 := ArtinGroup.gen (CoxeterMatrix.A 2) 0
  let t1 := ArtinGroup.gen (CoxeterMatrix.A 2) 1
  let t0m := ArtinMonoid.gen (CoxeterMatrix.A 2) 0
  let t1m := ArtinMonoid.gen (CoxeterMatrix.A 2) 1
  let cs2 := TauCeti.permCoxeterSystem 3
  have hgcd : Monoid.IsRightGcd t0m t1m 1 := by
    refine ⟨Monoid.rightDvd_one _, Monoid.rightDvd_one _, fun z hz1 hz2 ↦ ?_⟩
    have hlen : ArtinMonoid.wordLen (CoxeterMatrix.A 2) z ≤ 1 := by
      simpa [t1m] using ArtinMonoid.wordLen_le_of_rightDvd hz2
    have h0 : ArtinMonoid.wordLen (CoxeterMatrix.A 2) z = 0 := by
      by_contra hne
      have hzlen1 : ArtinMonoid.wordLen (CoxeterMatrix.A 2) z = 1 := by omega
      obtain ⟨k, rfl⟩ := (ArtinMonoid.wordLen_eq_one_iff).mp hzlen1
      rcases hz1 with ⟨u1, hu1⟩
      rcases hz2 with ⟨u2, hu2⟩
      have hu1_0 : ArtinMonoid.wordLen (CoxeterMatrix.A 2) u1 = 0 := by
        have := congrArg (ArtinMonoid.wordLen (CoxeterMatrix.A 2)) hu1
        simp only [ArtinMonoid.wordLen_mul, ArtinMonoid.wordLen_gen, t0m] at this
        omega
      have hu2_0 : ArtinMonoid.wordLen (CoxeterMatrix.A 2) u2 = 0 := by
        have := congrArg (ArtinMonoid.wordLen (CoxeterMatrix.A 2)) hu2
        simp only [ArtinMonoid.wordLen_mul, ArtinMonoid.wordLen_gen, t1m] at this
        omega
      rw [ArtinMonoid.wordLen_eq_zero_iff.mp hu1_0, one_mul] at hu1
      rw [ArtinMonoid.wordLen_eq_zero_iff.mp hu2_0, one_mul] at hu2
      have h01 : t0m = t1m := hu1.trans hu2.symm
      have hfin : (0 : Fin 2) = 1 := ArtinMonoid.gen_injective _ h01
      simp at hfin
    rw [ArtinMonoid.wordLen_eq_zero_iff.mp h0]
    exact Monoid.rightDvd_one 1
  have hchar := charneyRightFraction_eq_of cs2 (h := t0 * t1⁻¹) (h₁ := t0m) (h₂ := t1m)
    (by simp [t0, t1, t0m, t1m]) hgcd
  have hnonred : ArtinMonoid.toArtinGroup (CoxeterMatrix.A 2) (t0m * t1m) *
      (ArtinMonoid.toArtinGroup (CoxeterMatrix.A 2) (t1m ^ 2))⁻¹ = t0 * t1⁻¹ := by
    simp only [map_mul, pow_two, mul_inv_rev, ArtinMonoid.toArtinGroup_gen,
      t0, t1, t0m, t1m]
    group
  have hnotmem :
      t0 * t1⁻¹ ∉ Subgroup.closure (ArtinGroup.gen (CoxeterMatrix.A 2) '' ({0} : Set (Fin 2))) := by
    intro hmem
    have hpar := (mem_parabolicSubgroup_iff_charneyRight cs2 ({0} : Set (Fin 2)) (t0 * t1⁻¹))
    have hden_mem : charneyRightDen cs2 (t0 * t1⁻¹) ∈
        Set.range (parabolicMonoidHom (CoxeterMatrix.A 2) ({0} : Set (Fin 2))) :=
      (hpar.right.mp (hpar.left.mp hmem)).right
    rw [hchar.right, gen_mem_range_parabolicMonoidHom_iff] at hden_mem
    simp at hden_mem
  exact ⟨hgcd, hchar.left, hchar.right, hnonred, Monoid.rightDvd_mul_left t0m t1m,
    ⟨t1m, pow_two t1m⟩, hnotmem⟩

end ConcreteChecks

end PaperLib.SphericalFolding
