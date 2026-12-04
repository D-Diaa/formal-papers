/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlWreathKunneth
public import PaperLib.RepresentationTheory.Homological.CupProduct.Ring

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.Algebra.Homology.Monoidal.Cup
import TauCeti.Algebra.Homology.Monoidal.Summand

/-!
# Coordinatewise Diagonal on `P_B` and Base Restriction of `P_0(v)`

Constructs the Koszul-signed tensor-power Alexander–Whitney diagonal `normBarPowDiag : P_B ⟶
P_B ⊗ P_B` on `P_B = normBarPowResolution` and proves that for every prime `ℓ` and degree-`d`
normalized bar cocycle `v`, the base restriction of `wreathPowerClass G ℓ 0 d v` satisfies
`res_B^W(P_0(v)) = ∏_{i < ℓ} pr_i^*([v])` in `CohomologyRing (ZMod ℓ) (ZMod ℓ → G)`.

## References

* K. S. Brown, *Cohomology of Groups*, Grad. Texts in Math. **87**, Springer, 1982, Ch. V.
* M. Nakaoka, *Homology of the infinite symmetric group*, Ann. of Math. (2) **73** (1961),
  229–257.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open scoped BigOperators TensorProduct DirectSum

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

section BasePowCup

variable (k : Type) [CommRing k]

/-- Koszul shuffle exponent `∑_{i < j} q_i * p_j` for the coordinatewise AW diagonal on `P_B`. -/
def powDiagExp {ℓ : ℕ} [NeZero ℓ] (p q : ZMod ℓ → ℕ) : ℕ :=
  ∑ i : ZMod ℓ, ∑ j : ZMod ℓ, if i.val < j.val then q i * p j else 0

/-- Definitional unfolding of `powDiagExp`. -/
theorem powDiagExp_def {ℓ : ℕ} [NeZero ℓ] (p q : ZMod ℓ → ℕ) :
    powDiagExp p q = ∑ i : ZMod ℓ, ∑ j : ZMod ℓ, if i.val < j.val then q i * p j else 0 := by rfl

/-- Front tuple of `x : PowCell (NonDegTuple G) ℓ n` along `p : ∀ i, Fin ((x.val i).1 + 1)`. -/
@[expose] def frontPowTuple {G : Type} {ℓ n : ℕ} [NeZero ℓ]
    (x : PowCell (NonDegTuple G) ℓ n) (p : ∀ i : ZMod ℓ, Fin ((x.val i).1 + 1)) :
    PowCell (NonDegTuple G) ℓ (∑ i : ZMod ℓ, (p i).val) :=
  ⟨fun i ↦ ⟨(p i).val, frontNonDeg (p i) (x.val i).2⟩, rfl⟩

@[simp]
theorem frontPowTuple_val {G : Type} {ℓ n : ℕ} [NeZero ℓ]
    (x : PowCell (NonDegTuple G) ℓ n) (p : ∀ i : ZMod ℓ, Fin ((x.val i).1 + 1)) (i : ZMod ℓ) :
    (frontPowTuple x p).val i = ⟨(p i).val, frontNonDeg (p i) (x.val i).2⟩ := rfl

/-- Back tuple of `x : PowCell (NonDegTuple G) ℓ n` along `p : ∀ i, Fin ((x.val i).1 + 1)`. -/
@[expose] def backPowTuple {G : Type} {ℓ n : ℕ} [NeZero ℓ]
    (x : PowCell (NonDegTuple G) ℓ n) (p : ∀ i : ZMod ℓ, Fin ((x.val i).1 + 1)) :
    PowCell (NonDegTuple G) ℓ (∑ i : ZMod ℓ, ((x.val i).1 - (p i).val)) :=
  ⟨fun i ↦ ⟨(x.val i).1 - (p i).val, backNonDeg (p i) (x.val i).2⟩, rfl⟩

/-- Front and back degrees of a split tuple sum to the original total degree. -/
theorem front_add_back_sum {G : Type} {ℓ n : ℕ} [NeZero ℓ]
    (x : PowCell (NonDegTuple G) ℓ n) (p : ∀ i : ZMod ℓ, Fin ((x.val i).1 + 1)) :
    (∑ i : ZMod ℓ, (p i).val) + (∑ i : ZMod ℓ, ((x.val i).1 - (p i).val)) = n := by
  rw [← Finset.sum_add_distrib]
  have h1 : ∀ i : ZMod ℓ, (p i).val + ((x.val i).1 - (p i).val) = (x.val i).1 := fun i ↦
    Nat.add_sub_of_le (Nat.le_of_lt_succ (p i).isLt)
  simp_rw [h1]
  exact x.sum_deg

/-- Image of a basis tuple `x ∈ (P_B)_n` under the equivariant tensor-power Alexander–Whitney
diagonal `normBarPowDiag : P_B ⟶ P_B ⊗ P_B`. -/
def normBarPowDiagTerm (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (x : PowCell (NonDegTuple G) ℓ n) :
    (HomologicalComplex.tensorObj (normBarPowResolution k G ℓ).complex
      (normBarPowResolution k G ℓ).complex).X n :=
  let P := (normBarPowResolution k G ℓ).complex
  ∑ p : ∀ i : ZMod ℓ, Fin ((x.val i).1 + 1),
    ((-1 : ℤ) ^ powDiagExp (fun i ↦ (p i).val) (fun i ↦ (x.val i).1 - (p i).val)) •
      (ιTensorObj P P (∑ i, (p i).val) (∑ i, ((x.val i).1 - (p i).val)) n
        (front_add_back_sum x p)).hom
        (Finsupp.single (frontPowTuple x p) (1 : k) ⊗ₜ[k]
          Finsupp.single (backPowTuple x p) (1 : k))

private lemma normBarPowDiagTerm_equivariant (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (b : ZMod ℓ → G) (x : PowCell (NonDegTuple G) ℓ n) :
    normBarPowDiagTerm k G ℓ n (x.mulBase b) =
      ((HomologicalComplex.tensorObj (normBarPowResolution k G ℓ).complex
        (normBarPowResolution k G ℓ).complex).X n).ρ b (normBarPowDiagTerm k G ℓ n x) := by
  let P := (normBarPowResolution k G ℓ).complex
  unfold normBarPowDiagTerm
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_zsmul]; congr 1
  have hcomm := Rep.hom_comm_apply
    (ιTensorObj P P (∑ i, (p i).val) (∑ i, ((x.val i).1 - (p i).val)) n (front_add_back_sum x p)) b
    (Finsupp.single (frontPowTuple x p) (1 : k) ⊗ₜ[k] Finsupp.single (backPowTuple x p) (1 : k))
  rw [← hcomm]; congr 1
  change _ = (P.X _).ρ b (Finsupp.single (frontPowTuple x p) 1) ⊗ₜ[k]
    (P.X _).ρ b (Finsupp.single (backPowTuple x p) 1)
  have hact : ∀ (m : ℕ) (z : PowCell (NonDegTuple G) ℓ m),
      (P.X m).ρ b (Finsupp.single z (1 : k)) = Finsupp.single (z.mulBase b) 1 := fun m z ↦ by
    change powMulBaseLin k G ℓ b m (Finsupp.single z 1) = _; rw [powMulBaseLin_single]
  rw [hact, hact]; rfl

private lemma powDiagExp_update_left {ℓ : ℕ} [NeZero ℓ] (p q : ZMod ℓ → ℕ) (r : ZMod ℓ)
    (hr : 0 < p r) :
    powDiagExp p q = powDiagExp (Function.update p r (p r - 1)) q + prefixDegSum q r := by
  unfold powDiagExp; simp_rw [prefixDegSum_eq]
  have hsum : ∀ i : ZMod ℓ,
      (∑ j : ZMod ℓ, if i.val < j.val then q i * p j else 0) =
      (∑ j : ZMod ℓ, if i.val < j.val then q i * Function.update p r (p r - 1) j else 0) +
      (if i.val < r.val then q i else 0) := fun i ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have hrest : ∑ j ∈ Finset.univ.erase r, (if i.val < j.val then q i * p j else 0) =
        ∑ j ∈ Finset.univ.erase r,
          (if i.val < j.val then q i * Function.update p r (p r - 1) j else 0) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, Function.update_self]
    split_ifs
    · cases hpr : p r with | zero => omega | succ k => simp [Nat.mul_succ]; ring
    · omega
  simp_rw [hsum, Finset.sum_add_distrib]

private lemma powDiagExp_update_right {ℓ : ℕ} [NeZero ℓ] (p q : ZMod ℓ → ℕ) (r : ZMod ℓ)
    (hr : 0 < q r) :
    powDiagExp p q = powDiagExp p (Function.update q r (q r - 1)) +
      ∑ j : ZMod ℓ, if r.val < j.val then p j else 0 := by
  unfold powDiagExp
  conv_lhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  conv_rhs => arg 1; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  have hrest : ∑ i ∈ Finset.univ.erase r, (∑ j : ZMod ℓ, if i.val < j.val then q i * p j else 0) =
      ∑ i ∈ Finset.univ.erase r,
        (∑ j : ZMod ℓ, if i.val < j.val then Function.update q r (q r - 1) i * p j else 0) :=
    Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest, Function.update_self]
  have hr_split : (∑ j : ZMod ℓ, if r.val < j.val then q r * p j else 0) =
      (∑ j : ZMod ℓ, if r.val < j.val then (q r - 1) * p j else 0) +
      (∑ j : ZMod ℓ, if r.val < j.val then p j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · cases hqr : q r with | zero => omega | succ k => simp [Nat.succ_mul]
    · simp
  rw [hr_split]; ring

private lemma sum_update_val_sub_one {G : Type} {ℓ n : ℕ} [NeZero ℓ]
    (u : PowCell (NonDegTuple G) ℓ n) (r : ZMod ℓ) (hr : 0 < (u.val r).1)
    (y : NonDegTuple G ((u.val r).1 - 1)) :
    ∑ j : ZMod ℓ, (Function.update u.val r ⟨(u.val r).1 - 1, y⟩ j).1 = n - 1 := by
  have hpos : 0 < n := by
    rw [← u.sum_deg]
    exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)).trans_lt' hr
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), Function.update_self]
  have hrest : ∑ j ∈ Finset.univ.erase r, (Function.update u.val r ⟨(u.val r).1 - 1, y⟩ j).1 =
      ∑ j ∈ Finset.univ.erase r, (u.val j).1 :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hu := u.sum_deg
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at hu
  rw [hrest]; change ((u.val r).1 - 1) + _ = n - 1; omega

/-- Canonical inclusion of a basis tensor `e_u ⊗ e_v` into `(P_B ⊗ P_B)_n`. -/
@[expose] def ιPowSingle (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (a b n : ℕ) (h : a + b = n)
    (u : PowCell (NonDegTuple G) ℓ a) (v : PowCell (NonDegTuple G) ℓ b) :
    (HomologicalComplex.tensorObj (normBarPowResolution k G ℓ).complex
      (normBarPowResolution k G ℓ).complex).X n :=
  (ιTensorObj (normBarPowResolution k G ℓ).complex (normBarPowResolution k G ℓ).complex
    a b n h).hom (Finsupp.single u (1 : k) ⊗ₜ[k] Finsupp.single v (1 : k))

private lemma ιPowSingle_congr {G : Type} [Group G] {ℓ n : ℕ} [NeZero ℓ]
    {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂) (h1 : a₁ + b₁ = n) (h2 : a₂ + b₂ = n)
    (u₁ : PowCell (NonDegTuple G) ℓ a₁) (u₂ : PowCell (NonDegTuple G) ℓ a₂)
    (v₁ : PowCell (NonDegTuple G) ℓ b₁) (v₂ : PowCell (NonDegTuple G) ℓ b₂)
    (hu : ∀ i, u₁.val i = u₂.val i) (hv : ∀ i, v₁.val i = v₂.val i) :
    ιPowSingle (k := k) G ℓ a₁ b₁ n h1 u₁ v₁ = ιPowSingle (k := k) G ℓ a₂ b₂ n h2 u₂ v₂ := by
  subst ha; subst hb
  rw [PowCell.ext (funext hu), PowCell.ext (funext hv)]

private lemma normBarPow_tensorObj_d_single (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (x : PowCell (NonDegTuple G) ℓ (n + 1)) (p : ∀ i : ZMod ℓ, Fin ((x.val i).1 + 1)) :
    let A := ∑ i : ZMod ℓ, (p i).val
    let B := ∑ i : ZMod ℓ, ((x.val i).1 - (p i).val)
    ((HomologicalComplex.tensorObj (normBarPowResolution k G ℓ).complex
        (normBarPowResolution k G ℓ).complex).d (n + 1) n).hom
      (ιPowSingle (k := k) G ℓ A B (n + 1) (front_add_back_sum x p)
        (frontPowTuple x p) (backPowTuple x p)) =
    ∑ r : ZMod ℓ,
      ((if hr : 0 < (p r).val then
        ((-1 : ℤ) ^ prefixDegSum (fun i ↦ (p i).val) r) •
          ((NormBar k G).diff ((p r).val - 1)
            ((Nat.sub_add_cancel hr).symm ▸ frontNonDeg (p r) (x.val r).2)).sum fun y c ↦
            c • ιPowSingle (k := k) G ℓ (A - 1) B n (by
              have hpos : 0 < A := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_univ r) |>.trans_lt' hr
              have hab := front_add_back_sum x p; omega)
              ((frontPowTuple x p).update r ⟨(p r).val - 1, y⟩
                (sum_update_val_sub_one (frontPowTuple x p) r hr y))
              (backPowTuple x p)
      else 0) +
      (if hr : 0 < (x.val r).1 - (p r).val then
        ((-1 : ℤ) ^ (A + prefixDegSum (fun i ↦ (x.val i).1 - (p i).val) r)) •
          ((NormBar k G).diff ((x.val r).1 - (p r).val - 1)
            ((Nat.sub_add_cancel hr).symm ▸ backNonDeg (p r) (x.val r).2)).sum fun z c ↦
            c • ιPowSingle (k := k) G ℓ A (B - 1) n (by
              have hpos : 0 < B := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_univ r) |>.trans_lt' hr
              have hab := front_add_back_sum x p; omega)
              (frontPowTuple x p)
              ((backPowTuple x p).update r ⟨(x.val r).1 - (p r).val - 1, z⟩
                (sum_update_val_sub_one (backPowTuple x p) r hr z))
      else 0)) := by
  intro A B
  let P := (normBarPowResolution k G ℓ).complex
  let T := HomologicalComplex.tensorObj P P
  have hab := front_add_back_sum x p
  have hPd_hom : ∀ (m : ℕ) (w : ((NormBar k G).pow ℓ).B (m + 1) →₀ k),
      (P.d (m + 1) m).hom w = ((NormBar k G).pow ℓ).diffLin m w := fun m w ↦ by
    dsimp only [P]; rw [normBarPowResolution_d]; rfl
  have hPd_L_gen : ∀ (a b m : ℕ) (u : PowCell (NonDegTuple G) ℓ a)
      (v : PowCell (NonDegTuple G) ℓ b) (hm : a = m + 1) (hsum : m + b = n),
      (ιTensorObj P P m b n hsum).hom
        ((P.d (m + 1) m).hom (hm ▸ (Finsupp.single u (1 : k) : P.X a)) ⊗ₜ[k]
          (Finsupp.single v (1 : k) : P.X b)) =
      ∑ r : ZMod ℓ,
        if hr : 0 < (u.val r).1 then
          ((-1 : ℤ) ^ prefixDegSum u.deg r) •
            ((NormBar k G).diff ((u.val r).1 - 1)
              ((Nat.sub_add_cancel hr).symm ▸ (u.val r).2)).sum fun y c ↦
              c • ιPowSingle (k := k) G ℓ (a - 1) b n (by omega)
                (u.update r ⟨(u.val r).1 - 1, y⟩ (sum_update_val_sub_one u r hr y)) v
        else 0 := by
    rintro _ b m u v rfl hsum
    dsimp only
    rw [hPd_hom m (Finsupp.single u (1 : k)), BasisComplex.diffLin_single, one_smul]
    let L : (PowCell (NormBar k G).B ℓ m →₀ k) →ₗ[k] T.X n :=
      ((ιTensorObj P P m b n hsum).hom.toLinearMap.comp
        ((TensorProduct.mk k (P.X m) (P.X b)).flip (Finsupp.single v (1 : k)))).comp
        (LinearMap.id : (PowCell (NormBar k G).B ℓ m →₀ k) →ₗ[k] P.X m)
    change L (BasisComplex.powDiff (NormBar k G) ℓ m u) = _
    simp_rw [BasisComplex.powDiff_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hr : 0 < (u.val r).1
    · rw [dite_eq_left hr, dite_eq_left hr, map_zsmul]
      congr 1
      simp_rw [powReplace_eq]
      rw [Finsupp.sum, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finsupp.smul_single_one, map_smul]; rfl
    · rw [dite_eq_right hr, dite_eq_right hr, map_zero]
  have hPd_R_gen : ∀ (a b m : ℕ) (u : PowCell (NonDegTuple G) ℓ a)
      (v : PowCell (NonDegTuple G) ℓ b) (hm : b = m + 1) (hsum : a + m = n),
      ((-1 : ℤ) ^ a) • (ιTensorObj P P a m n hsum).hom
        ((Finsupp.single u (1 : k) : P.X a) ⊗ₜ[k]
          (P.d (m + 1) m).hom (hm ▸ (Finsupp.single v (1 : k) : P.X b))) =
      ∑ r : ZMod ℓ,
        if hr : 0 < (v.val r).1 then
          ((-1 : ℤ) ^ (a + prefixDegSum v.deg r)) •
            ((NormBar k G).diff ((v.val r).1 - 1)
              ((Nat.sub_add_cancel hr).symm ▸ (v.val r).2)).sum fun z c ↦
              c • ιPowSingle (k := k) G ℓ a (b - 1) n (by omega) u
                (v.update r ⟨(v.val r).1 - 1, z⟩ (sum_update_val_sub_one v r hr z))
        else 0 := by
    rintro a _ m u v rfl hsum
    dsimp only
    rw [hPd_hom m (Finsupp.single v (1 : k)), BasisComplex.diffLin_single, one_smul]
    let R : (PowCell (NormBar k G).B ℓ m →₀ k) →ₗ[k] T.X n :=
      ((ιTensorObj P P a m n hsum).hom.toLinearMap.comp
        (TensorProduct.mk k (P.X a) (P.X m) (Finsupp.single u (1 : k)))).comp
        (LinearMap.id : (PowCell (NormBar k G).B ℓ m →₀ k) →ₗ[k] P.X m)
    change ((-1 : ℤ) ^ a) • R (BasisComplex.powDiff (NormBar k G) ℓ m v) = _
    simp_rw [BasisComplex.powDiff_eq]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hr : 0 < (v.val r).1
    · rw [dite_eq_left hr, dite_eq_left hr, map_zsmul, ← mul_zsmul, ← pow_add]
      congr 1
      simp_rw [powReplace_eq]
      rw [Finsupp.sum, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← Finsupp.smul_single_one, map_smul]; rfl
    · rw [dite_eq_right hr, dite_eq_right hr, map_zero, smul_zero]
  have hPd_L : ∀ (m : ℕ) (hm : A = m + 1) (hsum : m + B = n),
      (ιTensorObj P P m B n hsum).hom
        ((P.d (m + 1) m).hom (hm ▸ (Finsupp.single (frontPowTuple x p) (1 : k) : P.X A)) ⊗ₜ[k]
          (Finsupp.single (backPowTuple x p) (1 : k) : P.X B)) = _ := fun m hm hsum ↦
    hPd_L_gen A B m (frontPowTuple x p) (backPowTuple x p) hm hsum
  have hPd_R : ∀ (m : ℕ) (hm : B = m + 1) (hsum : A + m = n),
      ((-1 : ℤ) ^ A) • (ιTensorObj P P A m n hsum).hom
        ((Finsupp.single (frontPowTuple x p) (1 : k) : P.X A) ⊗ₜ[k]
          (P.d (m + 1) m).hom (hm ▸ (Finsupp.single (backPowTuple x p) (1 : k) : P.X B))) = _ :=
    fun m hm hsum ↦ hPd_R_gen A B m (frontPowTuple x p) (backPowTuple x p) hm hsum
  rw [Finset.sum_add_distrib]
  rcases Nat.eq_zero_or_pos A with hA0 | hApos
  · have hp0 : ∀ r : ZMod ℓ, (p r).val = 0 := fun r ↦
      Finset.sum_eq_zero_iff.mp hA0 r (Finset.mem_univ r)
    have hL0 : ∀ f : ∀ r : ZMod ℓ, 0 < (p r).val → T.X n,
        ∑ r : ZMod ℓ, (if hr : 0 < (p r).val then f r hr else 0) = 0 := fun f ↦
      Finset.sum_eq_zero fun r _ ↦ dite_eq_right (by rw [hp0 r]; exact lt_irrefl 0)
    rw [hL0, zero_add]
    have hB : B = n + 1 := by omega
    have hc : ∀ (k1 k2 : ℕ) (hk1 : k1 = 0) (hk2 : k2 = n + 1) (hsum : k1 + k2 = n + 1)
        (z1 : P.X k1) (z2 : P.X k2),
        (T.d (n + 1) n).hom ((ιTensorObj P P k1 k2 (n + 1) hsum).hom (z1 ⊗ₜ[k] z2)) =
        ((-1 : ℤ) ^ k1) • (ιTensorObj P P k1 n n (by omega)).hom
          (z1 ⊗ₜ[k] (P.d (n + 1) n).hom (hk2 ▸ z2)) := by
      rintro _ _ rfl rfl _ z1 z2
      rw [pow_zero, one_zsmul]; exact tensorObj_d_ι_tmul_zero_left P n z1 z2
    exact (hc A B hA0 hB _ (Finsupp.single (frontPowTuple x p) 1)
      (Finsupp.single (backPowTuple x p) 1)).trans (hPd_R n hB (by omega))
  · rcases Nat.eq_zero_or_pos B with hB0 | hBpos
    · have hq0 : ∀ r : ZMod ℓ, (x.val r).1 - (p r).val = 0 := fun r ↦
        Finset.sum_eq_zero_iff.mp hB0 r (Finset.mem_univ r)
      have hR0 : ∀ f : ∀ r : ZMod ℓ, 0 < (x.val r).1 - (p r).val → T.X n,
          ∑ r : ZMod ℓ, (if hr : 0 < (x.val r).1 - (p r).val then f r hr else 0) = 0 := fun f ↦
        Finset.sum_eq_zero fun r _ ↦ dite_eq_right (by rw [hq0 r]; exact lt_irrefl 0)
      rw [hR0, add_zero]
      have hA : A = n + 1 := by omega
      have hc : ∀ (k1 k2 : ℕ) (hk1 : k1 = n + 1) (hk2 : k2 = 0) (hsum : k1 + k2 = n + 1)
          (z1 : P.X k1) (z2 : P.X k2),
          (T.d (n + 1) n).hom ((ιTensorObj P P k1 k2 (n + 1) hsum).hom (z1 ⊗ₜ[k] z2)) =
          (ιTensorObj P P n k2 n (by omega)).hom
            ((P.d (n + 1) n).hom (hk1 ▸ z1) ⊗ₜ[k] z2) := by
        rintro _ _ rfl rfl _ z1 z2; exact tensorObj_d_ι_tmul_succ_zero P n z1 z2
      exact (hc A B hA hB0 _ (Finsupp.single (frontPowTuple x p) 1)
        (Finsupp.single (backPowTuple x p) 1)).trans (hPd_L n hA (by omega))
    · obtain ⟨a', ha'⟩ : ∃ a', A = a' + 1 := ⟨A - 1, by omega⟩
      obtain ⟨b', hb'⟩ : ∃ b', B = b' + 1 := ⟨B - 1, by omega⟩
      have hc : ∀ (k1 k2 : ℕ) (hk1 : k1 = a' + 1) (hk2 : k2 = b' + 1) (hsum : k1 + k2 = n + 1)
          (z1 : P.X k1) (z2 : P.X k2),
          (T.d (n + 1) n).hom ((ιTensorObj P P k1 k2 (n + 1) hsum).hom (z1 ⊗ₜ[k] z2)) =
          (ιTensorObj P P a' k2 n (by omega)).hom
            ((P.d (a' + 1) a').hom (hk1 ▸ z1) ⊗ₜ[k] z2) +
          ((-1 : ℤ) ^ k1) • (ιTensorObj P P k1 b' n (by omega)).hom
            (z1 ⊗ₜ[k] (P.d (b' + 1) b').hom (hk2 ▸ z2)) := by
        rintro _ _ rfl rfl hsum z1 z2
        exact tensorObj_d_ι_tmul_succ_succ P a' b' n hsum z1 z2
      exact (hc A B ha' hb' _ (Finsupp.single (frontPowTuple x p) 1)
        (Finsupp.single (backPowTuple x p) 1)).trans
        (by rw [hPd_L a' ha' (by omega), hPd_R b' hb' (by omega)]; rfl)

private def powDiagPBase {G : Type} {ℓ n : ℕ} [NeZero ℓ]
    (x : PowCell (NonDegTuple G) ℓ (n + 1)) (r : ZMod ℓ)
    (p_rest : ∀ j : {j : ZMod ℓ // j ≠ r}, Fin ((x.val j.1).1 + 1)) (u : ℕ) (i : ZMod ℓ) : ℕ :=
  if h : i = r then u else (p_rest ⟨i, h⟩).val

private def powDiagQBase {G : Type} {ℓ n : ℕ} [NeZero ℓ]
    (x : PowCell (NonDegTuple G) ℓ (n + 1)) (r : ZMod ℓ)
    (p_rest : ∀ j : {j : ZMod ℓ // j ≠ r}, Fin ((x.val j.1).1 + 1)) (v : ℕ) (i : ZMod ℓ) : ℕ :=
  if h : i = r then v else (x.val i).1 - (p_rest ⟨i, h⟩).val

private def powDiagBmap (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (x : PowCell (NonDegTuple G) ℓ (n + 1)) (r : ZMod ℓ) (hr : 0 < (x.val r).1)
    (p_rest : ∀ j : {j : ZMod ℓ // j ≠ r}, Fin ((x.val j.1).1 + 1))
    (u v : ℕ) (huv : u + v = (x.val r).1 - 1) (y : NonDegTuple G u) (z : NonDegTuple G v) :
    (HomologicalComplex.tensorObj (normBarPowResolution k G ℓ).complex
      (normBarPowResolution k G ℓ).complex).X n :=
  let degL := powDiagPBase x r p_rest u
  let degR := powDiagQBase x r p_rest v
  let hsum_LR : (∑ i, degL i) + (∑ i, degR i) = n := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ i : ZMod ℓ, degL i + degR i = if i = r then (x.val r).1 - 1 else (x.val i).1 :=
      fun i ↦ by
        dsimp only [degL, degR, powDiagPBase, powDiagQBase]
        by_cases hi : i = r
        · rw [dite_eq_left hi, dite_eq_left hi, ite_eq_left hi]; exact huv
        · rw [dite_eq_right hi, dite_eq_right hi, ite_eq_right hi]
          exact Nat.add_sub_of_le (Nat.le_of_lt_succ (p_rest ⟨i, hi⟩).isLt)
    simp_rw [h1]
    have hsum_x := x.sum_deg
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at hsum_x ⊢
    have hrest : ∑ i ∈ Finset.univ.erase r, (if i = r then (x.val r).1 - 1 else (x.val i).1) =
        ∑ i ∈ Finset.univ.erase r, (x.val i).1 :=
      Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.ne_of_mem_erase hi)
    rw [ite_eq_left rfl, hrest]; omega
  let tL : PowCell (NonDegTuple G) ℓ (∑ i, degL i) :=
    ⟨fun i ↦ if hi : i = r then ⟨u, y⟩
      else ⟨(p_rest ⟨i, hi⟩).val, frontNonDeg (p_rest ⟨i, hi⟩) (x.val i).2⟩, by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [degL, powDiagPBase]; by_cases hi : i = r <;> simp [hi]⟩
  let tR : PowCell (NonDegTuple G) ℓ (∑ i, degR i) :=
    ⟨fun i ↦ if hi : i = r then ⟨v, z⟩
      else ⟨(x.val i).1 - (p_rest ⟨i, hi⟩).val, backNonDeg (p_rest ⟨i, hi⟩) (x.val i).2⟩, by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [degR, powDiagQBase]; by_cases hi : i = r <;> simp [hi]⟩
  ((-1 : ℤ) ^ powDiagExp degL degR) •
    ιPowSingle (k := k) G ℓ (∑ i, degL i) (∑ i, degR i) n hsum_LR tL tR

private lemma normBarPowDiagTerm_comm_coord_left (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (x : PowCell (NonDegTuple G) ℓ (n + 1)) (r : ZMod ℓ) (hr : 0 < (x.val r).1)
    (p_rest : ∀ j : {j : ZMod ℓ // j ≠ r}, Fin ((x.val j.1).1 + 1))
    (pr : Fin ((x.val r).1 + 1)) :
    let eSplit := Equiv.piSplitAt r (fun i ↦ Fin ((x.val i).1 + 1))
    let p := eSplit.symm (pr, p_rest)
    ((-1 : ℤ) ^ powDiagExp (fun i ↦ (p i).val) (fun i ↦ (x.val i).1 - (p i).val)) •
      (if hpr : 0 < (p r).val then
        ((-1 : ℤ) ^ prefixDegSum (fun i ↦ (p i).val) r) •
          ((NormBar k G).diff ((p r).val - 1)
            ((Nat.sub_add_cancel hpr).symm ▸ frontNonDeg (p r) (x.val r).2)).sum fun y c ↦
            c • ιPowSingle (k := k) G ℓ ((∑ i, (p i).val) - 1)
              (∑ i, ((x.val i).1 - (p i).val)) n (by
                have hpos : 0 < ∑ i, (p i).val :=
                  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                    (Finset.mem_univ r) |>.trans_lt' hpr
                have hab := front_add_back_sum x p; omega)
              ((frontPowTuple x p).update r ⟨(p r).val - 1, y⟩
                (sum_update_val_sub_one (frontPowTuple x p) r hpr y))
              (backPowTuple x p)
      else 0) =
    ((-1 : ℤ) ^ prefixDegSum x.deg r) •
      (if hp : 0 < pr.val then
        ((NormBar k G).diff (pr.val - 1)
          ((Nat.sub_add_cancel hp).symm ▸
            frontNonDeg (⟨pr.val, by have := pr.isLt; omega⟩ : Fin ((x.val r).1 - 1 + 2))
              ((Nat.sub_add_cancel hr).symm ▸ (x.val r).2))).sum fun y c ↦
          c • powDiagBmap k G ℓ n x r hr p_rest (pr.val - 1) ((x.val r).1 - 1 + 1 - pr.val)
            (by have := pr.isLt; omega) y
            (backNonDeg (⟨pr.val, by have := pr.isLt; omega⟩ : Fin ((x.val r).1 - 1 + 2))
              ((Nat.sub_add_cancel hr).symm ▸ (x.val r).2))
      else 0) := by
  intro eSplit p
  let T := HomologicalComplex.tensorObj (normBarPowResolution k G ℓ).complex
    (normBarPowResolution k G ℓ).complex
  have hpr_eq : (p r).val = pr.val := by simp [p, eSplit]
  have hpj_eq : ∀ j : ZMod ℓ, (h : j ≠ r) → (p j).val = (p_rest ⟨j, h⟩).val := fun j hj ↦ by
    simp [p, eSplit, hj]
  have hp_fun : (fun i : ZMod ℓ ↦ (p i).val) = powDiagPBase x r p_rest pr.val := by
    funext i; dsimp only [powDiagPBase]; by_cases hi : i = r
    · subst hi; simp [hpr_eq]
    · simp [hi, hpj_eq i hi]
  have hq_fun : (fun i : ZMod ℓ ↦ (x.val i).1 - (p i).val) =
      powDiagQBase x r p_rest ((x.val r).1 - pr.val) := by
    funext i; dsimp only [powDiagQBase]; by_cases hi : i = r
    · subst hi; simp [hpr_eq]
    · simp [hi, hpj_eq i hi]
  have hpre_add : prefixDegSum (powDiagPBase x r p_rest pr.val) r +
      prefixDegSum (powDiagQBase x r p_rest ((x.val r).1 - pr.val)) r = prefixDegSum x.deg r := by
    simp_rw [prefixDegSum_eq]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hlt
    · have hne : i ≠ r := fun h ↦ by subst h; omega
      dsimp only [powDiagPBase, powDiagQBase, PowCell.deg_apply]
      rw [dite_eq_right hne, dite_eq_right hne]
      exact Nat.add_sub_of_le (Nat.le_of_lt_succ (p_rest ⟨i, hne⟩).isLt)
    · simp
  have hsum_c : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (u : NonDegTuple G d₂ →₀ k)
      (f : NonDegTuple G d₁ → T.X n),
      (hd.symm ▸ u : NonDegTuple G d₁ →₀ k).sum (fun y c ↦ c • f y) =
        u.sum (fun y c ↦ c • f (hd.symm ▸ y)) := by rintro _ _ rfl _ _; rfl
  by_cases hpr : 0 < pr.val
  · have hpr' : 0 < (p r).val := by rw [hpr_eq]; exact hpr
    rw [dite_eq_left hpr', dite_eq_left hpr, ← mul_zsmul, ← pow_add]
    have hexp : powDiagExp (powDiagPBase x r p_rest pr.val)
          (powDiagQBase x r p_rest ((x.val r).1 - pr.val)) +
          prefixDegSum (powDiagPBase x r p_rest pr.val) r =
        prefixDegSum x.deg r +
          powDiagExp (powDiagPBase x r p_rest (pr.val - 1))
            (powDiagQBase x r p_rest ((x.val r).1 - pr.val)) := by
      have hup := powDiagExp_update_left (powDiagPBase x r p_rest pr.val)
        (powDiagQBase x r p_rest ((x.val r).1 - pr.val)) r (by simp [powDiagPBase, hpr])
      have hupd_eq : Function.update (powDiagPBase x r p_rest pr.val) r
          (powDiagPBase x r p_rest pr.val r - 1) = powDiagPBase x r p_rest (pr.val - 1) := by
        funext i; by_cases hi : i = r
        · subst hi; simp [powDiagPBase]
        · rw [Function.update_of_ne hi]; simp [powDiagPBase, hi]
      rw [hupd_eq] at hup; omega
    have hstep_f : ∀ (u : NonDegTuple G (pr.val - 1) →₀ k),
        ((-1 : ℤ) ^ (powDiagExp (fun i ↦ (p i).val) (fun i ↦ (x.val i).1 - (p i).val) +
          prefixDegSum (fun i ↦ (p i).val) r)) •
          u.sum (fun y c ↦ c • ιPowSingle (k := k) G ℓ ((∑ i, (p i).val) - 1)
            (∑ i, ((x.val i).1 - (p i).val)) n (by
              have hposA : 0 < ∑ i, (p i).val :=
                Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_univ r) |>.trans_lt' hpr'
              have := front_add_back_sum x p; omega)
            ((frontPowTuple x p).update r ⟨(p r).val - 1, (by rw [hpr_eq] : (p r).val - 1 =
              pr.val - 1).symm ▸ y⟩
              (sum_update_val_sub_one (frontPowTuple x p) r hpr' _))
            (backPowTuple x p)) =
        ((-1 : ℤ) ^ prefixDegSum x.deg r) • u.sum fun y c ↦ c •
          powDiagBmap k G ℓ n x r hr p_rest (pr.val - 1) ((x.val r).1 - 1 + 1 - pr.val)
            (by have := pr.isLt; omega) y
            (backNonDeg (⟨pr.val, by have := pr.isLt; omega⟩ : Fin ((x.val r).1 - 1 + 2))
              ((Nat.sub_add_cancel hr).symm ▸ (x.val r).2)) := fun u ↦ by
      rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only [powDiagBmap]
      have hqB : powDiagQBase x r p_rest ((x.val r).1 - 1 + 1 - pr.val) =
          powDiagQBase x r p_rest ((x.val r).1 - pr.val) := by congr 1; omega
      have hsign : (-1 : ℤ) ^ (powDiagExp (fun i ↦ (p i).val)
            (fun i ↦ (x.val i).1 - (p i).val) + prefixDegSum (fun i ↦ (p i).val) r) =
          (-1 : ℤ) ^ (prefixDegSum x.deg r +
            powDiagExp (powDiagPBase x r p_rest (pr.val - 1))
              (powDiagQBase x r p_rest ((x.val r).1 - 1 + 1 - pr.val))) := by
        rw [hp_fun, hq_fun, hqB, hexp]
      rw [smul_comm (u y) ((-1 : ℤ) ^ _), ← mul_zsmul, ← pow_add, hsign]
      congr 2
      refine ιPowSingle_congr k (by
          rw [hp_fun, ← Finset.add_sum_erase _ _ (Finset.mem_univ r),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
          have hrest : ∑ i ∈ Finset.univ.erase r, powDiagPBase x r p_rest pr.val i =
              ∑ i ∈ Finset.univ.erase r, powDiagPBase x r p_rest (pr.val - 1) i :=
            Finset.sum_congr rfl fun i hi ↦ by
              dsimp only [powDiagPBase]; rw [dite_eq_right (Finset.ne_of_mem_erase hi),
                dite_eq_right (Finset.ne_of_mem_erase hi)]
          rw [hrest]; dsimp only [powDiagPBase]; rw [dite_eq_left rfl, dite_eq_left rfl]; omega)
        (congrArg (Finset.sum Finset.univ) (hq_fun.trans hqB.symm))
        _ _ _ _ _ _ (fun i ↦ ?_) (fun i ↦ ?_)
      · by_cases hi : i = r
        · subst hi
          have h1 : ∀ (d₁ d₂ : ℕ) (h12 : d₁ = d₂) (w : NonDegTuple G d₂),
              (⟨d₁, h12.symm ▸ w⟩ : (m : ℕ) × NonDegTuple G m) = ⟨d₂, w⟩ := by
            rintro _ _ rfl _; rfl
          change Function.update (frontPowTuple x p).val i _ i =
            if hi : i = i then ⟨pr.val - 1, y⟩ else _
          rw [Function.update_self, dite_eq_left rfl]
          exact h1 ((p i).val - 1) (pr.val - 1) (by rw [hpr_eq]) y
        · have hpi : p i = p_rest ⟨i, hi⟩ := by simp [p, eSplit, hi]
          change Function.update (frontPowTuple x p).val r _ i =
            if hi' : i = r then _ else _
          rw [Function.update_of_ne hi, dite_eq_right hi]
          dsimp only [frontPowTuple]; rw [hpi]
      · by_cases hi : i = r
        · subst hi
          have hpi : p i = pr := by simp [p, eSplit]
          have hb_eq : ∀ (a m : ℕ) (w : NonDegTuple G a) (hm : a = m + 1)
              (pr' pr'' : Fin (a + 1)) (hpr_eq' : pr' = pr''),
              (⟨a - pr'.val, backNonDeg pr' w⟩ : (d : ℕ) × NonDegTuple G d) =
              ⟨m + 1 - pr''.val,
                backNonDeg ⟨pr''.val, by have := pr''.isLt; omega⟩ (hm ▸ w)⟩ := by
            rintro _ m w rfl _ _ rfl; rfl
          simpa [backPowTuple] using hb_eq (x.val i).1 ((x.val i).1 - 1) (x.val i).2
            (Nat.sub_add_cancel hr).symm (p i) pr hpi
        · have hpi : p i = p_rest ⟨i, hi⟩ := by simp [p, eSplit, hi]
          dsimp only [backPowTuple]; rw [dite_eq_right hi, hpi]
    let u0 := (NormBar k G).diff (pr.val - 1) ((Nat.sub_add_cancel hpr).symm ▸
      frontNonDeg (⟨pr.val, by have := pr.isLt; omega⟩ : Fin ((x.val r).1 - 1 + 2))
        ((Nat.sub_add_cancel hr).symm ▸ (x.val r).2))
    have hdiff_eq : (NormBar k G).diff ((p r).val - 1)
        ((Nat.sub_add_cancel hpr').symm ▸ frontNonDeg (p r) (x.val r).2) =
        (by rw [hpr_eq] : (p r).val - 1 = pr.val - 1).symm ▸ u0 := by
      have hpi : p r = pr := by simp [p, eSplit]
      have hstep : ∀ (a d : ℕ) (w : NonDegTuple G a) (hd : a = d + 1)
          (pr' pr'' : Fin (a + 1)) (hpr1 : pr' = pr'') (hp1 : 0 < pr'.val) (hp2 : 0 < pr''.val),
          (NormBar k G).diff (pr'.val - 1) ((Nat.sub_add_cancel hp1).symm ▸ frontNonDeg pr' w) =
          (by rw [hpr1] : pr'.val - 1 = pr''.val - 1).symm ▸
            (NormBar k G).diff (pr''.val - 1)
              ((Nat.sub_add_cancel hp2).symm ▸
                frontNonDeg (⟨pr''.val, by have := pr''.isLt; omega⟩ : Fin (d + 2)) (hd ▸ w)) := by
        rintro _ d w rfl _ _ rfl _ _; rfl
      exact hstep (x.val r).1 ((x.val r).1 - 1) (x.val r).2 (Nat.sub_add_cancel hr).symm
        (p r) pr hpi hpr' hpr
    rw [hdiff_eq]
    have hsum_h : (∑ i, (p i).val) - 1 + ∑ i, ((x.val i).1 - (p i).val) = n := by
      have hposA : 0 < ∑ i, (p i).val :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r) |>.trans_lt' hpr'
      have := front_add_back_sum x p; omega
    have hsc := hsum_c ((p r).val - 1) (pr.val - 1) (by rw [hpr_eq]) u0 (fun y ↦
      ιPowSingle (k := k) G ℓ ((∑ i, (p i).val) - 1) (∑ i, ((x.val i).1 - (p i).val)) n hsum_h
        ((frontPowTuple x p).update r ⟨(p r).val - 1, y⟩
          (sum_update_val_sub_one (frontPowTuple x p) r hpr' y))
        (backPowTuple x p))
    rw [hsc]; exact hstep_f u0
  · have hpr' : ¬ 0 < (p r).val := by rw [hpr_eq]; exact hpr
    rw [dite_eq_right hpr', dite_eq_right hpr, smul_zero, smul_zero]

private lemma normBarPowDiagTerm_comm_coord_right (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (x : PowCell (NonDegTuple G) ℓ (n + 1)) (r : ZMod ℓ) (hr : 0 < (x.val r).1)
    (p_rest : ∀ j : {j : ZMod ℓ // j ≠ r}, Fin ((x.val j.1).1 + 1))
    (pr : Fin ((x.val r).1 + 1)) :
    let eSplit := Equiv.piSplitAt r (fun i ↦ Fin ((x.val i).1 + 1))
    let p := eSplit.symm (pr, p_rest)
    ((-1 : ℤ) ^ powDiagExp (fun i ↦ (p i).val) (fun i ↦ (x.val i).1 - (p i).val)) •
      (if hqr : 0 < (x.val r).1 - (p r).val then
        ((-1 : ℤ) ^ ((∑ i, (p i).val) + prefixDegSum (fun i ↦ (x.val i).1 - (p i).val) r)) •
          ((NormBar k G).diff ((x.val r).1 - (p r).val - 1)
            ((Nat.sub_add_cancel hqr).symm ▸ backNonDeg (p r) (x.val r).2)).sum fun z c ↦
            c • ιPowSingle (k := k) G ℓ (∑ i, (p i).val)
              ((∑ i, ((x.val i).1 - (p i).val)) - 1) n (by
                have hpos : 0 < ∑ i, ((x.val i).1 - (p i).val) :=
                  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                    (Finset.mem_univ r) |>.trans_lt' hqr
                have hab := front_add_back_sum x p; omega)
              (frontPowTuple x p)
              ((backPowTuple x p).update r ⟨(x.val r).1 - (p r).val - 1, z⟩
                (sum_update_val_sub_one (backPowTuple x p) r hqr z))
      else 0) =
    ((-1 : ℤ) ^ prefixDegSum x.deg r) •
      (if hq : 0 < (x.val r).1 - 1 + 1 - pr.val then
        ((-1 : ℤ) ^ pr.val) •
          ((NormBar k G).diff ((x.val r).1 - 1 + 1 - pr.val - 1)
            ((Nat.sub_add_cancel hq).symm ▸
              backNonDeg (⟨pr.val, by have := pr.isLt; omega⟩ : Fin ((x.val r).1 - 1 + 2))
                ((Nat.sub_add_cancel hr).symm ▸ (x.val r).2))).sum fun z c ↦
            c • powDiagBmap k G ℓ n x r hr p_rest pr.val ((x.val r).1 - 1 + 1 - pr.val - 1)
              (by have := pr.isLt; omega)
              (frontNonDeg (⟨pr.val, by have := pr.isLt; omega⟩ : Fin ((x.val r).1 - 1 + 2))
                ((Nat.sub_add_cancel hr).symm ▸ (x.val r).2)) z
      else 0) := by
  intro eSplit p
  let T := HomologicalComplex.tensorObj (normBarPowResolution k G ℓ).complex
    (normBarPowResolution k G ℓ).complex
  have hpr_eq : (p r).val = pr.val := by simp [p, eSplit]
  have hpj_eq : ∀ j : ZMod ℓ, (h : j ≠ r) → (p j).val = (p_rest ⟨j, h⟩).val := fun j hj ↦ by
    simp [p, eSplit, hj]
  have hp_fun : (fun i : ZMod ℓ ↦ (p i).val) = powDiagPBase x r p_rest pr.val := by
    funext i; dsimp only [powDiagPBase]; by_cases hi : i = r
    · subst hi; simp [hpr_eq]
    · simp [hi, hpj_eq i hi]
  have hq_fun : (fun i : ZMod ℓ ↦ (x.val i).1 - (p i).val) =
      powDiagQBase x r p_rest ((x.val r).1 - pr.val) := by
    funext i; dsimp only [powDiagQBase]; by_cases hi : i = r
    · subst hi; simp [hpr_eq]
    · simp [hi, hpj_eq i hi]
  have hpre_add : prefixDegSum (powDiagPBase x r p_rest pr.val) r +
      prefixDegSum (powDiagQBase x r p_rest ((x.val r).1 - pr.val)) r = prefixDegSum x.deg r := by
    simp_rw [prefixDegSum_eq]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hlt
    · have hne : i ≠ r := fun h ↦ by subst h; omega
      dsimp only [powDiagPBase, powDiagQBase, PowCell.deg_apply]
      rw [dite_eq_right hne, dite_eq_right hne]
      exact Nat.add_sub_of_le (Nat.le_of_lt_succ (p_rest ⟨i, hne⟩).isLt)
    · simp
  have hsum_c : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (u : NonDegTuple G d₂ →₀ k)
      (f : NonDegTuple G d₁ → T.X n),
      (hd.symm ▸ u : NonDegTuple G d₁ →₀ k).sum (fun y c ↦ c • f y) =
        u.sum (fun y c ↦ c • f (hd.symm ▸ y)) := by rintro _ _ rfl _ _; rfl
  have hq_iff : 0 < (x.val r).1 - (p r).val ↔ 0 < (x.val r).1 - 1 + 1 - pr.val := by
    rw [hpr_eq]; omega
  by_cases hqr : 0 < (x.val r).1 - (p r).val
  · rw [dite_eq_left hqr, dite_eq_left (hq_iff.mp hqr), ← mul_zsmul, ← mul_zsmul,
      ← pow_add, ← pow_add]
    have hexp : ((-1 : ℤ) ^ (powDiagExp (powDiagPBase x r p_rest pr.val)
          (powDiagQBase x r p_rest ((x.val r).1 - pr.val)) +
          ((∑ i, powDiagPBase x r p_rest pr.val i) +
            prefixDegSum (powDiagQBase x r p_rest ((x.val r).1 - pr.val)) r))) =
        ((-1 : ℤ) ^ (prefixDegSum x.deg r + pr.val +
          powDiagExp (powDiagPBase x r p_rest pr.val)
            (powDiagQBase x r p_rest ((x.val r).1 - pr.val - 1)))) := by
      have hup := powDiagExp_update_right (powDiagPBase x r p_rest pr.val)
        (powDiagQBase x r p_rest ((x.val r).1 - pr.val)) r
        (by dsimp only [powDiagQBase]; rw [dite_eq_left rfl]; omega)
      have hupd_eq : Function.update (powDiagQBase x r p_rest ((x.val r).1 - pr.val)) r
          (powDiagQBase x r p_rest ((x.val r).1 - pr.val) r - 1) =
          powDiagQBase x r p_rest ((x.val r).1 - pr.val - 1) := by
        funext i; by_cases hi : i = r
        · subst hi; simp [powDiagQBase]
        · rw [Function.update_of_ne hi]; simp [powDiagQBase, hi]
      rw [hupd_eq] at hup
      have hsum_p : (∑ i : ZMod ℓ, powDiagPBase x r p_rest pr.val i) =
          prefixDegSum (powDiagPBase x r p_rest pr.val) r + pr.val +
            ∑ j : ZMod ℓ, if r.val < j.val then powDiagPBase x r p_rest pr.val j else 0 := by
        simp_rw [prefixDegSum_eq]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
        have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ.erase r)
          (fun j : ZMod ℓ ↦ j.val < r.val) (powDiagPBase x r p_rest pr.val)).symm
        have h1 : ∑ j ∈ (Finset.univ.erase r).filter (fun j : ZMod ℓ ↦ j.val < r.val),
            powDiagPBase x r p_rest pr.val j =
            ∑ j : ZMod ℓ, if j.val < r.val then powDiagPBase x r p_rest pr.val j else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by
            ext j
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ by subst heq; omega, h⟩⟩) fun _ _ ↦ rfl
        have h2 : ∑ j ∈ (Finset.univ.erase r).filter (fun j : ZMod ℓ ↦ ¬ j.val < r.val),
            powDiagPBase x r p_rest pr.val j =
            ∑ j : ZMod ℓ, if r.val < j.val then powDiagPBase x r p_rest pr.val j else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by
            ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
              true_and]
            exact ⟨fun ⟨hne, _hge⟩ ↦ by
                have : j.val ≠ r.val := fun h ↦ hne (ZMod.val_injective ℓ h); omega,
              fun hlt ↦ ⟨fun h ↦ by subst h; omega, by omega⟩⟩) fun _ _ ↦ rfl
        rw [hpart, h1, h2]; dsimp only [powDiagPBase]; rw [dite_eq_left rfl]; ring
      rw [hup, hsum_p]
      set S := ∑ j : ZMod ℓ, if r.val < j.val then powDiagPBase x r p_rest pr.val j else 0
      have heq_exp : powDiagExp (powDiagPBase x r p_rest pr.val)
            (powDiagQBase x r p_rest ((x.val r).1 - pr.val - 1)) + S +
          (prefixDegSum (powDiagPBase x r p_rest pr.val) r + pr.val + S +
            prefixDegSum (powDiagQBase x r p_rest ((x.val r).1 - pr.val)) r) =
          (prefixDegSum x.deg r + pr.val +
            powDiagExp (powDiagPBase x r p_rest pr.val)
              (powDiagQBase x r p_rest ((x.val r).1 - pr.val - 1))) + 2 * S := by omega
      rw [heq_exp, pow_add, pow_mul]; simp
    have hstep_b : ∀ (u : NonDegTuple G ((x.val r).1 - pr.val - 1) →₀ k),
        ((-1 : ℤ) ^ (powDiagExp (fun i ↦ (p i).val) (fun i ↦ (x.val i).1 - (p i).val) +
          ((∑ i, (p i).val) + prefixDegSum (fun i ↦ (x.val i).1 - (p i).val) r))) •
          u.sum (fun z c ↦ c • ιPowSingle (k := k) G ℓ (∑ i, (p i).val)
            ((∑ i, ((x.val i).1 - (p i).val)) - 1) n (by
              have hposB : 0 < ∑ i, ((x.val i).1 - (p i).val) :=
                Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_univ r) |>.trans_lt' hqr
              have := front_add_back_sum x p; omega)
            (frontPowTuple x p)
            ((backPowTuple x p).update r
              ⟨(x.val r).1 - (p r).val - 1, (by rw [hpr_eq] : (x.val r).1 - (p r).val - 1 =
                (x.val r).1 - pr.val - 1).symm ▸ z⟩
              (sum_update_val_sub_one (backPowTuple x p) r hqr _))) =
        ((-1 : ℤ) ^ (prefixDegSum x.deg r + pr.val)) • u.sum fun z c ↦ c •
          powDiagBmap k G ℓ n x r hr p_rest pr.val ((x.val r).1 - 1 + 1 - pr.val - 1)
            (by have := pr.isLt; omega)
            (frontNonDeg (⟨pr.val, by have := pr.isLt; omega⟩ : Fin ((x.val r).1 - 1 + 2))
              ((Nat.sub_add_cancel hr).symm ▸ (x.val r).2))
            ((by omega : (x.val r).1 - pr.val - 1 = (x.val r).1 - 1 + 1 - pr.val - 1) ▸ z) :=
      fun u ↦ by
      rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      dsimp only [powDiagBmap]
      have hqB : powDiagQBase x r p_rest ((x.val r).1 - 1 + 1 - pr.val - 1) =
          powDiagQBase x r p_rest ((x.val r).1 - pr.val - 1) := by congr 1; omega
      have hsign : (-1 : ℤ) ^ (powDiagExp (fun i ↦ (p i).val)
            (fun i ↦ (x.val i).1 - (p i).val) +
            ((∑ i, (p i).val) + prefixDegSum (fun i ↦ (x.val i).1 - (p i).val) r)) =
          (-1 : ℤ) ^ (prefixDegSum x.deg r + pr.val +
            powDiagExp (powDiagPBase x r p_rest pr.val)
              (powDiagQBase x r p_rest ((x.val r).1 - 1 + 1 - pr.val - 1))) := by
        rw [hp_fun, hq_fun, hqB, hexp]
      rw [smul_comm (u z) ((-1 : ℤ) ^ _), ← mul_zsmul, ← pow_add, hsign]
      congr 2
      refine ιPowSingle_congr k (congrArg (Finset.sum Finset.univ) hp_fun) (by
          rw [hq_fun, hqB, ← Finset.add_sum_erase _ _ (Finset.mem_univ r),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
          have hrest : ∑ i ∈ Finset.univ.erase r,
                powDiagQBase x r p_rest ((x.val r).1 - pr.val) i =
              ∑ i ∈ Finset.univ.erase r,
                powDiagQBase x r p_rest ((x.val r).1 - pr.val - 1) i :=
            Finset.sum_congr rfl fun i hi ↦ by
              dsimp only [powDiagQBase]; rw [dite_eq_right (Finset.ne_of_mem_erase hi),
                dite_eq_right (Finset.ne_of_mem_erase hi)]
          rw [hrest]; dsimp only [powDiagQBase]; rw [dite_eq_left rfl, dite_eq_left rfl]; omega)
        _ _ _ _ _ _ (fun i ↦ ?_) (fun i ↦ ?_)
      · by_cases hi : i = r
        · subst hi
          have hpi : p i = pr := by simp [p, eSplit]
          have hf_eq : ∀ (a m : ℕ) (w : NonDegTuple G a) (hm : a = m + 1)
              (pr' pr'' : Fin (a + 1)) (hpr_eq' : pr' = pr''),
              (⟨pr'.val, frontNonDeg pr' w⟩ : (d : ℕ) × NonDegTuple G d) =
              ⟨pr''.val, frontNonDeg (⟨pr''.val, by have := pr''.isLt; omega⟩ : Fin (m + 2))
                (hm ▸ w)⟩ := by
            rintro _ m w rfl _ _ rfl; rfl
          simpa [frontPowTuple] using hf_eq (x.val i).1 ((x.val i).1 - 1) (x.val i).2
            (Nat.sub_add_cancel hr).symm (p i) pr hpi
        · have hpi : p i = p_rest ⟨i, hi⟩ := by simp [p, eSplit, hi]
          dsimp only [frontPowTuple]; rw [dite_eq_right hi, hpi]
      · by_cases hi : i = r
        · subst hi
          have h1 : ∀ (d₁ d₂ d₃ : ℕ) (h12 : d₁ = d₂) (h23 : d₂ = d₃) (w : NonDegTuple G d₂),
              (⟨d₁, h12.symm ▸ w⟩ : (m : ℕ) × NonDegTuple G m) = ⟨d₃, h23 ▸ w⟩ := by
            rintro _ _ _ rfl rfl _; rfl
          change Function.update (backPowTuple x p).val i _ i =
            if hi : i = i then _ else _
          rw [Function.update_self, dite_eq_left rfl]
          exact h1 ((x.val i).1 - (p i).val - 1)
            ((x.val i).1 - pr.val - 1) ((x.val i).1 - 1 + 1 - pr.val - 1)
            (by omega) (by omega) z
        · have hpi : p i = p_rest ⟨i, hi⟩ := by simp [p, eSplit, hi]
          change Function.update (backPowTuple x p).val r _ i =
            if hi' : i = r then _ else _
          rw [Function.update_of_ne hi, dite_eq_right hi]
          dsimp only [backPowTuple]; rw [hpi]
    let u0 := (by omega : (x.val r).1 - 1 + 1 - pr.val - 1 = (x.val r).1 - pr.val - 1) ▸
      (NormBar k G).diff ((x.val r).1 - 1 + 1 - pr.val - 1)
        ((Nat.sub_add_cancel (hq_iff.mp hqr)).symm ▸
          backNonDeg (⟨pr.val, by have := pr.isLt; omega⟩ : Fin ((x.val r).1 - 1 + 2))
            ((Nat.sub_add_cancel hr).symm ▸ (x.val r).2))
    have hdiff_eq : (NormBar k G).diff ((x.val r).1 - (p r).val - 1)
        ((Nat.sub_add_cancel hqr).symm ▸ backNonDeg (p r) (x.val r).2) =
        (by rw [hpr_eq] : (x.val r).1 - (p r).val - 1 = (x.val r).1 - pr.val - 1).symm ▸ u0 := by
      have hpi : p r = pr := by simp [p, eSplit]
      have hstep : ∀ (a d : ℕ) (w : NonDegTuple G a) (hd : a = d + 1)
          (pr' pr'' : Fin (a + 1)) (hpr1 : pr' = pr'')
          (hq1 : 0 < a - pr'.val) (hq2 : 0 < d + 1 - pr''.val),
          (NormBar k G).diff (a - pr'.val - 1)
            ((Nat.sub_add_cancel hq1).symm ▸ backNonDeg pr' w) =
          (by rw [hpr1] : a - pr'.val - 1 = a - pr''.val - 1).symm ▸
            ((by omega : d + 1 - pr''.val - 1 = a - pr''.val - 1) ▸
              (NormBar k G).diff (d + 1 - pr''.val - 1)
                ((Nat.sub_add_cancel hq2).symm ▸
                  backNonDeg (⟨pr''.val, by have := pr''.isLt; omega⟩ : Fin (d + 2))
                    (hd ▸ w))) := by
        rintro _ d w rfl _ _ rfl _ _; rfl
      exact hstep (x.val r).1 ((x.val r).1 - 1) (x.val r).2 (Nat.sub_add_cancel hr).symm
        (p r) pr hpi hqr (hq_iff.mp hqr)
    rw [hdiff_eq]
    have hsum_h : (∑ i, (p i).val) + ((∑ i, ((x.val i).1 - (p i).val)) - 1) = n := by
      have hposB : 0 < ∑ i, ((x.val i).1 - (p i).val) :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r) |>.trans_lt' hqr
      have := front_add_back_sum x p; omega
    have hsc := hsum_c _ _ (by rw [hpr_eq]) u0 (fun z ↦
      ιPowSingle (k := k) G ℓ (∑ i, (p i).val) ((∑ i, ((x.val i).1 - (p i).val)) - 1) n hsum_h
        (frontPowTuple x p)
        ((backPowTuple x p).update r ⟨(x.val r).1 - (p r).val - 1, z⟩
          (sum_update_val_sub_one (backPowTuple x p) r hqr z)))
    rw [hsc]
    refine (hstep_b u0).trans (congrArg _ ?_)
    have hsum_c2 : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (u : NonDegTuple G d₁ →₀ k)
        (f : NonDegTuple G d₁ → T.X n),
        (hd ▸ u : NonDegTuple G d₂ →₀ k).sum (fun y c ↦ c • f (hd.symm ▸ y)) =
          u.sum (fun y c ↦ c • f y) := by rintro _ _ rfl _ _; rfl
    exact hsum_c2 _ _ (by omega) _ _
  · rw [dite_eq_right hqr, dite_eq_right (mt hq_iff.mpr hqr), smul_zero, smul_zero]

private lemma normBarPowDiagTerm_comm_coord (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (x : PowCell (NonDegTuple G) ℓ (n + 1)) (r : ZMod ℓ) (hr : 0 < (x.val r).1)
    (p_rest : ∀ j : {j : ZMod ℓ // j ≠ r}, Fin ((x.val j.1).1 + 1)) :
    let eSplit := Equiv.piSplitAt r (fun i ↦ Fin ((x.val i).1 + 1))
    (∑ pr : Fin ((x.val r).1 + 1),
      let p := eSplit.symm (pr, p_rest)
      ((-1 : ℤ) ^ powDiagExp (fun i ↦ (p i).val) (fun i ↦ (x.val i).1 - (p i).val)) •
        ((if hpr : 0 < (p r).val then
          ((-1 : ℤ) ^ prefixDegSum (fun i ↦ (p i).val) r) •
            ((NormBar k G).diff ((p r).val - 1)
              ((Nat.sub_add_cancel hpr).symm ▸ frontNonDeg (p r) (x.val r).2)).sum fun y c ↦
              c • ιPowSingle (k := k) G ℓ ((∑ i, (p i).val) - 1)
                (∑ i, ((x.val i).1 - (p i).val)) n (by
                  have hpos : 0 < ∑ i, (p i).val :=
                    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                      (Finset.mem_univ r) |>.trans_lt' hpr
                  have hab := front_add_back_sum x p; omega)
                ((frontPowTuple x p).update r ⟨(p r).val - 1, y⟩
                  (sum_update_val_sub_one (frontPowTuple x p) r hpr y))
                (backPowTuple x p)
        else 0) +
        (if hqr : 0 < (x.val r).1 - (p r).val then
          ((-1 : ℤ) ^ ((∑ i, (p i).val) + prefixDegSum (fun i ↦ (x.val i).1 - (p i).val) r)) •
            ((NormBar k G).diff ((x.val r).1 - (p r).val - 1)
              ((Nat.sub_add_cancel hqr).symm ▸ backNonDeg (p r) (x.val r).2)).sum fun z c ↦
              c • ιPowSingle (k := k) G ℓ (∑ i, (p i).val)
                ((∑ i, ((x.val i).1 - (p i).val)) - 1) n (by
                  have hpos : 0 < ∑ i, ((x.val i).1 - (p i).val) :=
                    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                      (Finset.mem_univ r) |>.trans_lt' hqr
                  have hab := front_add_back_sum x p; omega)
                (frontPowTuple x p)
                ((backPowTuple x p).update r ⟨(x.val r).1 - (p r).val - 1, z⟩
                  (sum_update_val_sub_one (backPowTuple x p) r hqr z))
        else 0))) =
    ((-1 : ℤ) ^ prefixDegSum x.deg r) •
      ((NormBar k G).diff ((x.val r).1 - 1) ((Nat.sub_add_cancel hr).symm ▸ (x.val r).2)).sum
        fun y c ↦ c • ∑ pr : Fin ((x.val r).1 - 1 + 1),
          let x' := x.update r ⟨(x.val r).1 - 1, y⟩ (sum_update_val_sub_one x r hr y)
          let p' : ∀ i : ZMod ℓ, Fin ((x'.val i).1 + 1) :=
            fun i ↦ if hi : i = r then
              (by dsimp only [x', PowCell.update_val]; rw [hi, Function.update_self] :
                (x'.val i).1 + 1 = (x.val r).1 - 1 + 1).symm ▸ pr
            else
              (by dsimp only [x', PowCell.update_val]; rw [Function.update_of_ne hi] :
                (x'.val i).1 + 1 = (x.val i).1 + 1).symm ▸ p_rest ⟨i, hi⟩
          ((-1 : ℤ) ^ powDiagExp (fun i ↦ (p' i).val) (fun i ↦ (x'.val i).1 - (p' i).val)) •
            ιPowSingle (k := k) G ℓ (∑ i, (p' i).val) (∑ i, ((x'.val i).1 - (p' i).val)) n
              (front_add_back_sum x' p') (frontPowTuple x' p') (backPowTuple x' p') := by
  intro eSplit
  have haw := normBarAW_comm (k := k) ((x.val r).1 - 1) ((Nat.sub_add_cancel hr).symm ▸
    (x.val r).2) (powDiagBmap k G ℓ n x r hr p_rest)
  trans (((-1 : ℤ) ^ prefixDegSum x.deg r) •
      ((NormBar k G).diff ((x.val r).1 - 1) ((Nat.sub_add_cancel hr).symm ▸ (x.val r).2)).sum
        fun y c ↦ c • ∑ pr : Fin ((x.val r).1 - 1 + 1),
          powDiagBmap k G ℓ n x r hr p_rest pr.val ((x.val r).1 - 1 - pr.val)
            (by have := pr.isLt; omega) (frontNonDeg pr y) (backNonDeg pr y))
  swap
  · symm; congr 1; refine Finsupp.sum_congr fun y c ↦ ?_; congr 1
    refine Finset.sum_congr rfl fun pr _ ↦ ?_
    dsimp only [powDiagBmap]
    let x' := x.update r ⟨(x.val r).1 - 1, y⟩ (sum_update_val_sub_one x r hr y)
    have hfv : ∀ {a b : ℕ} (h : a = b) (u : Fin b), (h.symm ▸ u : Fin a).val = u.val := by
      rintro _ _ rfl _; rfl
    have hp_eq : (fun i : ZMod ℓ ↦ ((if hi : i = r then
        (by dsimp only [x', PowCell.update_val]; rw [hi, Function.update_self] :
          (x'.val i).1 + 1 = (x.val r).1 - 1 + 1).symm ▸ pr
        else (by dsimp only [x', PowCell.update_val]; rw [Function.update_of_ne hi] :
          (x'.val i).1 + 1 = (x.val i).1 + 1).symm ▸ p_rest ⟨i, hi⟩) : Fin _).val) =
        powDiagPBase x r p_rest pr.val := by
      funext i; dsimp only [powDiagPBase]
      by_cases hi : i = r
      · subst hi; rw [dite_eq_left rfl, dite_eq_left rfl]
        exact hfv (by dsimp only [x', PowCell.update_val]; rw [Function.update_self]) pr
      · rw [dite_eq_right hi, dite_eq_right hi]
        exact hfv (by dsimp only [x', PowCell.update_val]; rw [Function.update_of_ne hi])
          (p_rest ⟨i, hi⟩)
    have hq_eq : (fun i : ZMod ℓ ↦ (x'.val i).1 -
        ((if hi : i = r then
          (by dsimp only [x', PowCell.update_val]; rw [hi, Function.update_self] :
            (x'.val i).1 + 1 = (x.val r).1 - 1 + 1).symm ▸ pr
          else (by dsimp only [x', PowCell.update_val]; rw [Function.update_of_ne hi] :
            (x'.val i).1 + 1 = (x.val i).1 + 1).symm ▸ p_rest ⟨i, hi⟩) : Fin _).val) =
        powDiagQBase x r p_rest ((x.val r).1 - 1 - pr.val) := by
      funext i; have hp_i := congrFun hp_eq i
      dsimp only [powDiagPBase, powDiagQBase, x', PowCell.update_val] at hp_i ⊢
      by_cases hi : i = r
      · subst hi; rw [hp_i, Function.update_self, dite_eq_left rfl, dite_eq_left rfl]
      · rw [hp_i, Function.update_of_ne hi, dite_eq_right hi, dite_eq_right hi]
    have hL_sum : (∑ i : ZMod ℓ, _) = ∑ i : ZMod ℓ, powDiagPBase x r p_rest pr.val i :=
      congrArg (Finset.sum Finset.univ) hp_eq
    have hR_sum : (∑ i : ZMod ℓ, _) =
        ∑ i : ZMod ℓ, powDiagQBase x r p_rest ((x.val r).1 - 1 - pr.val) i :=
      congrArg (Finset.sum Finset.univ) hq_eq
    congr 1
    · rw [hp_eq, hq_eq]
    · refine ιPowSingle_congr k hL_sum hR_sum _ _ _ _ _ _ (fun i ↦ ?_) (fun i ↦ ?_)
      · by_cases hi : i = r
        · subst hi
          have h1 : ∀ (q : (m : ℕ) × NonDegTuple G m) (_hq : q = ⟨(x.val i).1 - 1, y⟩)
              (hd1 : q.1 + 1 = (x.val i).1 - 1 + 1),
              (⟨((hd1.symm ▸ pr : Fin (q.1 + 1))).val, frontNonDeg (hd1.symm ▸ pr) q.2⟩ :
                (m : ℕ) × NonDegTuple G m) = ⟨pr.val, frontNonDeg pr y⟩ := by rintro _ rfl _; rfl
          dsimp only [frontPowTuple]; rw [dite_eq_left rfl, dite_eq_left rfl]
          exact h1 (x'.val i) (by simp [x', PowCell.update_val]) (by simp [x', PowCell.update_val])
        · have h1 : ∀ (q : (m : ℕ) × NonDegTuple G m) (_hq : q = x.val i)
              (hd1 : q.1 + 1 = (x.val i).1 + 1),
              (⟨((hd1.symm ▸ p_rest ⟨i, hi⟩ : Fin (q.1 + 1))).val,
                frontNonDeg (hd1.symm ▸ p_rest ⟨i, hi⟩) q.2⟩ : (m : ℕ) × NonDegTuple G m) =
              ⟨(p_rest ⟨i, hi⟩).val, frontNonDeg (p_rest ⟨i, hi⟩) (x.val i).2⟩ := by
            rintro _ rfl _; rfl
          dsimp only [frontPowTuple]; rw [dite_eq_right hi, dite_eq_right hi]
          exact h1 (x'.val i) (by simp [x', PowCell.update_val, hi])
            (by simp [x', PowCell.update_val, hi])
      · by_cases hi : i = r
        · subst hi
          have h1 : ∀ (q : (m : ℕ) × NonDegTuple G m) (_hq : q = ⟨(x.val i).1 - 1, y⟩)
              (hd1 : q.1 + 1 = (x.val i).1 - 1 + 1),
              (⟨q.1 - ((hd1.symm ▸ pr : Fin (q.1 + 1))).val, backNonDeg (hd1.symm ▸ pr) q.2⟩ :
                (m : ℕ) × NonDegTuple G m) = ⟨(x.val i).1 - 1 - pr.val, backNonDeg pr y⟩ := by
            rintro _ rfl _; rfl
          dsimp only [backPowTuple]; rw [dite_eq_left rfl, dite_eq_left rfl]
          exact h1 (x'.val i) (by simp [x', PowCell.update_val]) (by simp [x', PowCell.update_val])
        · have h1 : ∀ (q : (m : ℕ) × NonDegTuple G m) (_hq : q = x.val i)
              (hd1 : q.1 + 1 = (x.val i).1 + 1),
              (⟨q.1 - ((hd1.symm ▸ p_rest ⟨i, hi⟩ : Fin (q.1 + 1))).val,
                backNonDeg (hd1.symm ▸ p_rest ⟨i, hi⟩) q.2⟩ : (m : ℕ) × NonDegTuple G m) =
              ⟨(x.val i).1 - (p_rest ⟨i, hi⟩).val, backNonDeg (p_rest ⟨i, hi⟩) (x.val i).2⟩ := by
            rintro _ rfl _; rfl
          dsimp only [backPowTuple]; rw [dite_eq_right hi, dite_eq_right hi]
          exact h1 (x'.val i) (by simp [x', PowCell.update_val, hi])
            (by simp [x', PowCell.update_val, hi])
  rw [haw, Finset.smul_sum]
  refine Finset.sum_nbij'
    (fun pr : Fin ((x.val r).1 + 1) ↦ (⟨pr.val, by have := pr.isLt; omega⟩ : Fin
      ((x.val r).1 - 1 + 2)))
    (fun pr : Fin ((x.val r).1 - 1 + 2) ↦ (⟨pr.val, by have := pr.isLt; omega⟩ : Fin
      ((x.val r).1 + 1)))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun pr _ ↦ ?_
  rw [smul_add, smul_add]
  exact congrArg₂ (· + ·)
    (normBarPowDiagTerm_comm_coord_left k G ℓ n x r hr p_rest pr)
    (normBarPowDiagTerm_comm_coord_right k G ℓ n x r hr p_rest pr)

private lemma normBarPowDiagTerm_comm (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (x : PowCell (NonDegTuple G) ℓ (n + 1)) :
    ((HomologicalComplex.tensorObj (normBarPowResolution k G ℓ).complex
        (normBarPowResolution k G ℓ).complex).d (n + 1) n).hom
      (normBarPowDiagTerm k G ℓ (n + 1) x) =
    (Finsupp.linearCombination k (normBarPowDiagTerm k G ℓ n))
      (((NormBar k G).pow ℓ).diff n x) := by
  let P := (normBarPowResolution k G ℓ).complex
  let T := HomologicalComplex.tensorObj P P
  unfold normBarPowDiagTerm
  rw [map_sum]
  have hpush : ∀ p : ∀ i : ZMod ℓ, Fin ((x.val i).1 + 1),
      (T.d (n + 1) n).hom (((-1 : ℤ) ^
        powDiagExp (fun i ↦ (p i).val) (fun i ↦ (x.val i).1 - (p i).val)) •
        ιPowSingle (k := k) G ℓ (∑ i : ZMod ℓ, (p i).val)
          (∑ i : ZMod ℓ, ((x.val i).1 - (p i).val)) (n + 1)
          (front_add_back_sum x p) (frontPowTuple x p) (backPowTuple x p)) = _ := fun p ↦ by
    rw [map_zsmul, normBarPow_tensorObj_d_single (k := k) G ℓ n x p, Finset.smul_sum]
  refine (Finset.sum_congr rfl fun p _ ↦ hpush p).trans ?_
  rw [Finset.sum_comm]
  change _ = (Finsupp.linearCombination k (normBarPowDiagTerm k G ℓ n))
    (BasisComplex.powDiff (NormBar k G) ℓ n x)
  simp_rw [BasisComplex.powDiff_eq]
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hr : 0 < (x.val r).1
  · rw [dite_eq_left hr, map_zsmul, linearCombination_powReplace]
    let eSplit : (∀ i : ZMod ℓ, Fin ((x.val i).1 + 1)) ≃
        Fin ((x.val r).1 + 1) × (∀ j : {j : ZMod ℓ // j ≠ r}, Fin ((x.val j.1).1 + 1)) :=
      Equiv.piSplitAt r (fun i ↦ Fin ((x.val i).1 + 1))
    rw [← eSplit.symm.sum_comp, Fintype.sum_prod_type_right]
    have hRHS_r : ((-1 : ℤ) ^ prefixDegSum x.deg r) •
        ((NormBar k G).diff ((x.val r).1 - 1) ((Nat.sub_add_cancel hr).symm ▸ (x.val r).2)).sum
          (fun y c ↦ c • normBarPowDiagTerm k G ℓ n
            (x.update r ⟨(x.val r).1 - 1, y⟩ (sum_update_val_sub_one x r hr y))) =
        ∑ p_rest : ∀ j : {j : ZMod ℓ // j ≠ r}, Fin ((x.val j.1).1 + 1),
          ((-1 : ℤ) ^ prefixDegSum x.deg r) •
            ((NormBar k G).diff ((x.val r).1 - 1) ((Nat.sub_add_cancel hr).symm ▸ (x.val r).2)).sum
              fun y c ↦ c • ∑ pr : Fin ((x.val r).1 - 1 + 1),
                let x' := x.update r ⟨(x.val r).1 - 1, y⟩ (sum_update_val_sub_one x r hr y)
                let p' : ∀ i : ZMod ℓ, Fin ((x'.val i).1 + 1) :=
                  fun i ↦ if hi : i = r then
                    (by dsimp only [x', PowCell.update_val]; rw [hi, Function.update_self] :
                      (x'.val i).1 + 1 = (x.val r).1 - 1 + 1).symm ▸ pr
                  else
                    (by dsimp only [x', PowCell.update_val]; rw [Function.update_of_ne hi] :
                      (x'.val i).1 + 1 = (x.val i).1 + 1).symm ▸ p_rest ⟨i, hi⟩
                ((-1 : ℤ) ^ powDiagExp (fun i ↦ (p' i).val)
                  (fun i ↦ (x'.val i).1 - (p' i).val)) •
                  ιPowSingle (k := k) G ℓ (∑ i, (p' i).val) (∑ i, ((x'.val i).1 - (p' i).val)) n
                    (front_add_back_sum x' p') (frontPowTuple x' p') (backPowTuple x' p') := by
      rw [← Finset.smul_sum]; congr 1
      simp_rw [Finsupp.sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.smul_sum]; congr 1
      unfold normBarPowDiagTerm
      let x' := x.update r ⟨(x.val r).1 - 1, y⟩ (sum_update_val_sub_one x r hr y)
      let eSplit' := Equiv.piSplitAt r (fun i ↦ Fin ((x'.val i).1 + 1))
      have hx'_ne : ∀ i : ZMod ℓ, i ≠ r → (x'.val i).1 + 1 = (x.val i).1 + 1 := fun i hi ↦ by
        dsimp only [x', PowCell.update_val]; rw [Function.update_of_ne hi]
      have hx'_r : (x'.val r).1 + 1 = (x.val r).1 - 1 + 1 := by
        dsimp only [x', PowCell.update_val]; rw [Function.update_self]
      have heqL : ∀ {a b : ℕ} (h : a = b) (u : Fin a), h.symm ▸ (h ▸ u) = u := by
        rintro _ _ rfl _; rfl
      have heqR : ∀ {a b : ℕ} (h : a = b) (u : Fin b), h ▸ (h.symm ▸ u) = u := by
        rintro _ _ rfl _; rfl
      rw [← eSplit'.symm.sum_comp, Fintype.sum_prod_type_right]
      refine Finset.sum_nbij' (fun f j ↦ hx'_ne j.1 j.2 ▸ f j)
        (fun f j ↦ (hx'_ne j.1 j.2).symm ▸ f j) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ funext fun _ ↦ heqL _ _)
        (fun _ _ ↦ funext fun _ ↦ heqR _ _) fun f _ ↦
        Finset.sum_nbij' (fun pr ↦ hx'_r ▸ pr) (fun pr ↦ hx'_r.symm ▸ pr)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ ↦ heqL _ _) (fun _ _ ↦ heqR _ _) fun pr _ ↦ ?_
      have hx'_eq : ∀ i, i = r → (x'.val i).1 + 1 = (x.val r).1 - 1 + 1 := fun i hi ↦ hi ▸ hx'_r
      have hp_eq : eSplit'.symm (pr, f) = fun i ↦ if hi : i = r then
          (hx'_eq i hi).symm ▸ (hx'_r ▸ pr)
          else (hx'_ne i hi).symm ▸ (hx'_ne i hi ▸ f ⟨i, hi⟩) := funext fun i ↦ by
        by_cases hi : i = r
        · subst hi; simp [eSplit', heqL]
        · simp [eSplit', hi, heqL]
      rw [hp_eq]; rfl
    rw [hRHS_r]
    exact Finset.sum_congr rfl fun p_rest _ ↦
      normBarPowDiagTerm_comm_coord (k := k) G ℓ n x r hr p_rest
  · rw [dite_eq_right hr, map_zero]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have h0 : (x.val r).1 = 0 := by omega
    have hp0 : (p r).val = 0 := by have := (p r).isLt; omega
    simp [h0, hp0]

/-- **Equivariant Diagonal on `P_B`**: augmentation-preserving chain map `P_B ⟶ P_B ⊗ P_B`. -/
def normBarPowDiag (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] :
    (normBarPowResolution k G ℓ).complex ⟶
      HomologicalComplex.tensorObj (normBarPowResolution k G ℓ).complex
        (normBarPowResolution k G ℓ).complex where
  f n := Rep.ofHom
    ⟨Finsupp.linearCombination k (normBarPowDiagTerm k G ℓ n),
      fun b ↦ Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring <| by
        change (Finsupp.linearCombination k (normBarPowDiagTerm k G ℓ n))
            (powMulBaseLin k G ℓ b n (Finsupp.single x 1)) =
          ((HomologicalComplex.tensorObj (normBarPowResolution k G ℓ).complex
            (normBarPowResolution k G ℓ).complex).X n).ρ b
            ((Finsupp.linearCombination k (normBarPowDiagTerm k G ℓ n)) (Finsupp.single x 1))
        rw [powMulBaseLin_single, Finsupp.linearCombination_single,
          Finsupp.linearCombination_single, one_smul, one_smul]
        exact normBarPowDiagTerm_equivariant k G ℓ n b x⟩
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
    have hd : ((normBarPowResolution k G ℓ).complex.d (j + 1) j).hom (Finsupp.single x (1 : k)) =
        ((NormBar k G).pow ℓ).diffLin j (Finsupp.single x 1) := by
      rw [normBarPowResolution_d]; rfl
    change ((HomologicalComplex.tensorObj (normBarPowResolution k G ℓ).complex
        (normBarPowResolution k G ℓ).complex).d (j + 1) j).hom
        ((Finsupp.linearCombination k (normBarPowDiagTerm k G ℓ (j + 1))) (Finsupp.single x 1)) =
      (Finsupp.linearCombination k (normBarPowDiagTerm k G ℓ j))
        (((normBarPowResolution k G ℓ).complex.d (j + 1) j).hom (Finsupp.single x 1))
    rw [hd, Finsupp.linearCombination_single, one_smul, BasisComplex.diffLin_single, one_smul]
    exact normBarPowDiagTerm_comm k G ℓ j x

/-- Evaluation of `normBarPowDiag` on a basis generator `Finsupp.single x 1`. -/
theorem normBarPowDiag_f_single (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (x : PowCell (NonDegTuple G) ℓ n) :
    ((normBarPowDiag k G ℓ).f n).hom (Finsupp.single x (1 : k)) =
      ∑ p : ∀ i : ZMod ℓ, Fin ((x.val i).1 + 1),
        ((-1 : ℤ) ^ powDiagExp (fun i ↦ (p i).val) (fun i ↦ (x.val i).1 - (p i).val)) •
          ιPowSingle (k := k) G ℓ (∑ i, (p i).val) (∑ i, ((x.val i).1 - (p i).val)) n
            (front_add_back_sum x p) (frontPowTuple x p) (backPowTuple x p) := by
  change (Finsupp.linearCombination k (normBarPowDiagTerm k G ℓ n)) (Finsupp.single x 1) = _
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

/-- `normBarPowDiag` preserves the augmentation `P_B → k`. -/
theorem normBarPowDiag_aug (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] :
    (normBarPowDiag k G ℓ).f 0 ≫ HomologicalComplex.mapBifunctorDesc (fun p q h ↦
        have hp : p = 0 := by have hpq : p + q = 0 := h; omega
        have hq : q = 0 := by have hpq : p + q = 0 := h; omega
        (((normBarPowResolution k G ℓ).complex.XIsoOfEq hp).hom ⊗ₘ
          ((normBarPowResolution k G ℓ).complex.XIsoOfEq hq).hom) ≫
          (((normBarPowResolution k G ℓ).π.f 0 : _ ⟶ Rep.trivial k (ZMod ℓ → G) k) ⊗ₘ
            ((normBarPowResolution k G ℓ).π.f 0 : _ ⟶ Rep.trivial k (ZMod ℓ → G) k)) ≫
          trivialPairing k (ZMod ℓ → G)) =
      ((normBarPowResolution k G ℓ).π.f 0 : _ ⟶ Rep.trivial k (ZMod ℓ → G) k) := by
  let P := (normBarPowResolution k G ℓ).complex
  let T := Rep.trivial k (ZMod ℓ → G) k
  let π0 : P.X 0 ⟶ T := (normBarPowResolution k G ℓ).π.f 0
  let desc : (HomologicalComplex.tensorObj P P).X 0 ⟶ T :=
    HomologicalComplex.mapBifunctorDesc fun p q h ↦
      have hp : p = 0 := by have hpq : p + q = 0 := h; omega
      have hq : q = 0 := by have hpq : p + q = 0 := h; omega
      ((P.XIsoOfEq hp).hom ⊗ₘ (P.XIsoOfEq hq).hom) ≫ (π0 ⊗ₘ π0) ≫
        trivialPairing k (ZMod ℓ → G)
  have hcomp : ιTensorObj P P 0 0 0 rfl ≫ desc = (π0 ⊗ₘ π0) ≫ trivialPairing k (ZMod ℓ → G) := by
    dsimp only [desc]
    rw [HomologicalComplex.ι_mapBifunctorDesc, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
      tensorHom_id, id_whiskerRight]
    exact Category.id_comp _
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
  have h0 : ∀ i : ZMod ℓ, (x.val i).1 = 0 := fun i ↦
    Finset.sum_eq_zero_iff.mp x.sum_deg i (Finset.mem_univ i)
  change desc.hom
      ((Finsupp.linearCombination k (normBarPowDiagTerm k G ℓ 0)) (Finsupp.single x 1)) =
    π0.hom (Finsupp.single x 1)
  rw [Finsupp.linearCombination_single, one_smul]
  unfold normBarPowDiagTerm
  let p0 : ∀ i : ZMod ℓ, Fin ((x.val i).1 + 1) := fun i ↦ ⟨0, Nat.zero_lt_succ _⟩
  have hsing : Finset.univ = ({p0} : Finset (∀ i : ZMod ℓ, Fin ((x.val i).1 + 1))) := by
    ext p; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext i; exact Fin.ext (by have := (p i).isLt; have := h0 i; omega)
  rw [hsing, Finset.sum_singleton]
  have hexp0 : powDiagExp (fun i ↦ (p0 i).val) (fun i ↦ (x.val i).1 - (p0 i).val) = 0 := by
    unfold powDiagExp; exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp [p0]
  rw [hexp0, pow_zero, one_zsmul]
  have hsumL : (∑ i : ZMod ℓ, (p0 i).val) = 0 := by simp [p0]
  have hsumR : (∑ i : ZMod ℓ, ((x.val i).1 - (p0 i).val)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ by simp [p0, h0 i]
  have hstep : ∀ (a b : ℕ) (ha : a = 0) (hb : b = 0) (hab : a + b = 0)
      (u : PowCell (NonDegTuple G) ℓ a) (v : PowCell (NonDegTuple G) ℓ b),
      desc.hom ((ιTensorObj P P a b 0 hab).hom
        (Finsupp.single u (1 : k) ⊗ₜ[k] Finsupp.single v 1)) =
      ((normBarContraction k G).pow ℓ).augLin (Finsupp.single (ha ▸ u) 1) *
        ((normBarContraction k G).pow ℓ).augLin (Finsupp.single (hb ▸ v) 1) := by
    rintro _ _ rfl rfl _ u v
    have hd := congrArg (fun φ ↦ φ.hom (Finsupp.single u (1 : k) ⊗ₜ[k] Finsupp.single v 1)) hcomp
    rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
    rw [hd]
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.hom_tensorHom]; rfl
  rw [hstep _ _ hsumL hsumR _ _ _]
  change ((normBarContraction k G).pow ℓ).augLin (Finsupp.single _ 1) *
      ((normBarContraction k G).pow ℓ).augLin (Finsupp.single _ 1) =
    ((normBarContraction k G).pow ℓ).augLin (Finsupp.single x 1)
  rw [BasisContraction.augLin_single, BasisContraction.augLin_single,
    BasisContraction.augLin_single, one_mul, one_mul, one_mul]
  simp


end BasePowCup

end PaperLib.Algebra.KTheory.QuillenFiniteField
