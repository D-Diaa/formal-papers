/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlWreathPow

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tensor-Power Differential and Functoriality on `BasisComplex.pow`

Building on `GlWreathPow`, this module proves functoriality and contractibility of the `ℓ`-fold
tensor power `C.pow ℓ` of any `BasisComplex k`:

1. **Differential & Functoriality (`powDiff_powTensor`, `BasisHom.pow`)**:
   Computes `(D.pow ℓ).diffLin` on `powTensor`, constructs the `ℓ`-fold tensor power
   `BasisHom.pow f ℓ : BasisHom (C.pow ℓ) (D.pow ℓ)`, and proves compatibility with
   `powShiftLin` (`BasisHom.pow_shift`), composition (`BasisHom.pow_comp`), and identity
   (`BasisHom.pow_id`).
2. **Closed-Form Telescoping Contraction (`BasisContraction.pow`, `BasisHom.pow_contraction`)**:
   Lifts any `BasisContraction C` to an explicit telescoping contracting homotopy on `C.pow ℓ`
   and proves naturality under contraction-preserving `BasisHom`s.

## References

* M. Nakaoka, *Homology of the infinite symmetric group*, Ann. of Math. (2) **73** (1961),
  229–257.
* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Math. Studies **50**,
  Princeton Univ. Press, 1962, Ch. VII.
-/

public noncomputable section

open scoped BigOperators

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 1. Multilinear Helpers and `powDiff_powTensor` -/

section TensorPowerMaps

variable {k : Type} [CommRing k]

private lemma sum_piFinset_ite_eq_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*}
    (s : ∀ i, Finset (α i)) (i₀ : ι) (rest : ∀ r, r ≠ i₀ → α r)
    (F : (∀ i, α i) → k) :
    ∑ g ∈ Fintype.piFinset s,
        (@ite _ (∀ r (hr : r ≠ i₀), g r = rest r hr) (Classical.propDecidable _) (F g) 0) =
      @ite _ (∀ r (hr : r ≠ i₀), rest r hr ∈ s r) (Classical.propDecidable _)
        (∑ b ∈ s i₀, F (fun r ↦ if hr : r = i₀ then hr ▸ b else rest r hr)) 0 := by
  classical
  have h1 : ∀ g : ∀ i, α i,
      @ite _ (∀ r (hr : r ≠ i₀), g r = rest r hr) (Classical.propDecidable _) (F g) 0 =
        if ∀ r (hr : r ≠ i₀), g r = rest r hr then F g else 0 := fun g ↦ by
    by_cases h : ∀ r (hr : r ≠ i₀), g r = rest r hr
    · rw [@ite_eq_left _ (Classical.propDecidable _) h, ite_eq_left h]
    · rw [@ite_eq_right _ (Classical.propDecidable _) h, ite_eq_right h]
  simp_rw [h1]
  rw [← Finset.sum_filter]
  by_cases hmem : ∀ r (hr : r ≠ i₀), rest r hr ∈ s r
  · rw [@ite_eq_left _ (Classical.propDecidable _) hmem]
    refine Finset.sum_nbij' (fun g ↦ g i₀)
      (fun b r ↦ if hr : r = i₀ then hr ▸ b else rest r hr) ?_ ?_ ?_ ?_ ?_
    · intro g hg; exact (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hg).1) i₀
    · intro b hb
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun r ↦ ?_, fun r hr ↦ by simp [hr]⟩
      by_cases hr : r = i₀
      · subst hr; simpa using hb
      · simp [hr, hmem r hr]
    · intro g hg
      have hrest := (Finset.mem_filter.mp hg).2
      funext r
      by_cases hr : r = i₀
      · subst hr; simp
      · simp [hr, hrest r hr]
    · intro b _; simp
    · intro g hg
      have hrest := (Finset.mem_filter.mp hg).2
      congr 1; funext r
      by_cases hr : r = i₀
      · subst hr; simp
      · simp [hr, hrest r hr]
  · rw [@ite_eq_right _ (Classical.propDecidable _) hmem]
    refine Finset.sum_eq_zero fun g hg ↦ ?_
    exfalso; apply hmem; intro r hr
    have h1 := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hg).1) r
    have h2 := (Finset.mem_filter.mp hg).2 r hr
    rwa [← h2]

theorem sum_update_nat_sub_one {ℓ n : ℕ} [NeZero ℓ] (deg : ZMod ℓ → ℕ)
    (hsum : ∑ j : ZMod ℓ, deg j = n + 1) (i : ZMod ℓ) (hi : 0 < deg i) :
    ∑ j : ZMod ℓ, Function.update deg i (deg i - 1) j = n := by
  have h1 : ∑ j : ZMod ℓ, Function.update deg i (deg i - 1) j + 1 = ∑ j : ZMod ℓ, deg j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    have he : ∑ j ∈ Finset.univ.erase i, Function.update deg i (deg i - 1) j =
        ∑ j ∈ Finset.univ.erase i, deg j :=
      Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
    rw [he]; omega
  omega

theorem sum_update_nat_add_one {ℓ n : ℕ} [NeZero ℓ] (deg : ZMod ℓ → ℕ)
    (hsum : ∑ j : ZMod ℓ, deg j = n) (i : ZMod ℓ) :
    ∑ j : ZMod ℓ, Function.update deg i (deg i + 1) j = n + 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← hsum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  have he : ∑ j ∈ Finset.univ.erase i, Function.update deg i (deg i + 1) j =
      ∑ j ∈ Finset.univ.erase i, deg j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  rw [he]; omega

theorem cast_single {B : ℕ → Type} {a b : ℕ} (h : a = b) (x : B a) (c : k) :
    (h ▸ Finsupp.single x c : B b →₀ k) = Finsupp.single (h ▸ x) c := by
  subst h; rfl

/-- Single-coordinate linearity of `powTensor` with respect to `Finsupp.linearCombination`. -/
theorem powTensor_update_linearCombination {B : ℕ → Type} {ℓ n : ℕ} [NeZero ℓ]
    (deg : ZMod ℓ → ℕ) (hsum : ∑ i, deg i = n)
    (u : ∀ i : ZMod ℓ, B (deg i) →₀ k) (i₀ : ZMod ℓ)
    {α : Type} (F : α → B (deg i₀) →₀ k) (v : α →₀ k) :
    powTensor deg hsum (Function.update u i₀ (Finsupp.linearCombination k F v)) =
      v.sum fun a c ↦ c • powTensor deg hsum (Function.update u i₀ (F a)) := by
  induction v using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, Finsupp.sum_zero_index]
    exact powTensor_update_zero deg hsum _ i₀ (by simp)
  | add v₁ v₂ hv₁ hv₂ =>
    rw [map_add, powTensor_update_add, hv₁, hv₂,
      Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by simp [add_smul])]
  | single a c =>
    rw [Finsupp.linearCombination_single, powTensor_update_smul,
      Finsupp.sum_single_index (by simp)]

theorem powTensor_update_sub {B : ℕ → Type} {ℓ n : ℕ} [NeZero ℓ]
    (deg : ZMod ℓ → ℕ) (hsum : ∑ i, deg i = n)
    (u : ∀ i : ZMod ℓ, B (deg i) →₀ k) (i₀ : ZMod ℓ) (v₁ v₂ : B (deg i₀) →₀ k) :
    powTensor deg hsum (Function.update u i₀ (v₁ - v₂)) =
      powTensor deg hsum (Function.update u i₀ v₁) -
        powTensor deg hsum (Function.update u i₀ v₂) := by
  rw [sub_eq_add_neg, powTensor_update_add, ← neg_one_smul k v₂, powTensor_update_smul,
    neg_one_smul, ← sub_eq_add_neg]

theorem powTensor_congr_deg {B : ℕ → Type} {ℓ n : ℕ} [NeZero ℓ]
    {deg₁ deg₂ : ZMod ℓ → ℕ} (hdeg : deg₁ = deg₂)
    (hsum₁ : ∑ i, deg₁ i = n) (hsum₂ : ∑ i, deg₂ i = n)
    (u₁ : ∀ i, B (deg₁ i) →₀ k) (u₂ : ∀ i, B (deg₂ i) →₀ k)
    (hu : ∀ i, (congrFun hdeg i) ▸ u₁ i = u₂ i) :
    powTensor deg₁ hsum₁ u₁ = powTensor deg₂ hsum₂ u₂ := by
  subst hdeg
  congr 1
  funext i
  exact hu i

theorem cast_heq {B : ℕ → Type} {a b : ℕ} (h : a = b) (x : B a) :
    HEq (h ▸ x : B b) x := by
  subst h; rfl

theorem cast_heq_symm {B : ℕ → Type} {a b : ℕ} (h : a = b) (x : B b) :
    HEq (h ▸ x : B a) x := by
  subst h; rfl

theorem cast_finsupp_heq {B : ℕ → Type} {a b : ℕ} (h : a = b) (u : B a →₀ k) :
    HEq (h ▸ u : B b →₀ k) u := by
  subst h; rfl

theorem cast_finsupp_heq_symm {B : ℕ → Type} {a b : ℕ} (h : a = b) (u : B b →₀ k) :
    HEq (h ▸ u : B a →₀ k) u := by
  subst h; rfl

theorem cast_finsupp_apply {B : ℕ → Type} {a b c : ℕ} (h1 : b = a) (h2 : c = b)
    (h3 : c = a) (u : B a →₀ k) (v : B c) :
    (h1.symm ▸ u : B b →₀ k) (h2 ▸ v) = u (h3 ▸ v) := by
  subst h1; subst h2; rfl

theorem powDiff_powTensor (D : BasisComplex k) (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (deg : ZMod ℓ → ℕ) (hsum : ∑ i, deg i = n + 1) (u : ∀ i, D.B (deg i) →₀ k) :
    (D.pow ℓ).diffLin n (powTensor deg hsum u) =
      ∑ i : ZMod ℓ, if hi : 0 < deg i then
        ((-1 : ℤ) ^ prefixDegSum deg i) •
          powTensor (Function.update deg i (deg i - 1))
            (sum_update_nat_sub_one deg hsum i hi)
            (fun j ↦ if hj : j = i then
                (by rw [hj, Function.update_self] :
                  Function.update deg i (deg i - 1) j = deg i - 1).symm ▸
                  D.diffLin (deg i - 1) ((Nat.sub_add_cancel hi).symm ▸ u i)
              else (by simp [hj] : Function.update deg i (deg i - 1) j = deg j).symm ▸ u j)
      else 0 := by
  classical
  ext y
  rw [finsupp_sum_eval]
  conv_lhs => rw [powTensor_eq]
  rw [map_sum, finsupp_sum_eval]
  have hsingle_lhs : ∀ g : ∀ i : ZMod ℓ, D.B (deg i),
      ((D.pow ℓ).diffLin n (Finsupp.single ⟨fun i ↦ ⟨deg i, g i⟩, hsum⟩ (∏ i, u i (g i)))) y =
        (∏ i, u i (g i)) * (D.powDiff ℓ n ⟨fun i ↦ ⟨deg i, g i⟩, hsum⟩ y) := fun g ↦ by
    rw [BasisComplex.diffLin_single, Finsupp.smul_apply, smul_eq_mul]
  simp_rw [hsingle_lhs, BasisComplex.powDiff_eq]
  simp_rw [finsupp_sum_eval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : 0 < deg i
  · simp only [hi, ↓reduceDIte, Finsupp.smul_apply, zsmul_eq_mul]
    have hdeg_eq : ∀ g : ∀ r : ZMod ℓ, D.B (deg r),
        prefixDegSum (⟨fun r ↦ ⟨deg r, g r⟩, hsum⟩ : PowCell D.B ℓ (n + 1)).deg i =
          prefixDegSum deg i := fun _ ↦ rfl
    simp_rw [hdeg_eq, mul_left_comm (∏ r, u r _), ← Finset.mul_sum]
    congr 1
    rw [powTensor_apply]
    by_cases hy : ∀ j : ZMod ℓ, (y.val j).1 = Function.update deg i (deg i - 1) j
    · rw [dite_eq_left hy]
      let rest : ∀ r : ZMod ℓ, r ≠ i → D.B (deg r) := fun r hr ↦
        (by have h := hy r; rwa [Function.update_of_ne hr] at h) ▸ (y.val r).2
      have hterm : ∀ g : ∀ r, D.B (deg r),
          (∏ r, u r (g r)) *
            powReplace (⟨fun r ↦ ⟨deg r, g r⟩, hsum⟩ : PowCell D.B ℓ (n + 1)) i
              (D.diff (deg i - 1) ((Nat.sub_add_cancel hi).symm ▸ g i))
              (sum_update_nat_sub_one deg hsum i hi) y =
          @ite _ (∀ r (hr : r ≠ i), g r = rest r hr) (Classical.propDecidable _)
            ((∏ r, u r (g r)) *
              (D.diff (deg i - 1) ((Nat.sub_add_cancel hi).symm ▸ g i))
                ((by have h := hy i; simpa using h) ▸ (y.val i).2))
            0 := fun g ↦ by
        rw [powReplace_eq_powTensor, powTensor_apply, dite_eq_left hy]
        by_cases hrest : ∀ r (hr : r ≠ i), g r = rest r hr
        · rw [@ite_eq_left _ (Classical.propDecidable _) hrest]
          congr 1
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          have h1 : ∏ r ∈ Finset.univ.erase i,
              (if hr : r = i then
                (by rw [hr, Function.update_self] :
                  Function.update deg i (deg i - 1) r = deg i - 1).symm ▸
                    D.diff (deg i - 1) ((Nat.sub_add_cancel hi).symm ▸ g i)
              else (by simp [hr] : Function.update deg i (deg i - 1) r = deg r).symm ▸
                Finsupp.single (g r) (1 : k)) ((hy r) ▸ (y.val r).2) = 1 := by
            refine Finset.prod_eq_one fun r hr ↦ ?_
            have hne : r ≠ i := Finset.ne_of_mem_erase hr
            simp only [hne, ↓reduceDIte]
            rw [cast_finsupp_apply (h1 := Function.update_of_ne hne _ _)
              (h3 := by have := hy r; rwa [Function.update_of_ne hne] at this)]
            have hgr : g r = rest r hne := hrest r hne
            dsimp only [rest] at hgr
            rw [← hgr, Finsupp.single_eq_same]
          rw [h1, mul_one]; simp only [↓reduceDIte]
          exact cast_finsupp_apply (by simp) (hy i) (by have h := hy i; simpa using h) _ _
        · rw [@ite_eq_right _ (Classical.propDecidable _) hrest]
          push Not at hrest
          obtain ⟨r₀, hr₀, hne⟩ := hrest
          conv_lhs =>
            arg 2
            rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (by
              simp only [hr₀, ↓reduceDIte]
              rw [cast_finsupp_apply (h1 := Function.update_of_ne hr₀ _ _)
                (h3 := by have := hy r₀; rwa [Function.update_of_ne hr₀] at this)]
              exact Finsupp.single_eq_of_ne (Ne.symm hne))]
          rw [mul_zero]
      simp_rw [hterm]
      rw [sum_piFinset_ite_eq_erase, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      rcases Classical.em (∀ r (hr : r ≠ i), rest r hr ∈ (u r).support) with hmem | hmem
      · rw [@ite_eq_left _ (Classical.propDecidable _) hmem]
        have h_erase : ∀ b : D.B (deg i),
            (∏ r : ZMod ℓ, u r (if hr : r = i then hr ▸ b else rest r hr)) =
              u i b * ∏ r ∈ Finset.univ.erase i,
                u r (if hr : r = i then hr ▸ b else rest r hr) := fun b ↦ by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]; simp
        simp_rw [h_erase, dite_true]
        have h_const : ∀ b : D.B (deg i),
            ∏ r ∈ Finset.univ.erase i, u r (if hr : r = i then hr ▸ b else rest r hr) =
              ∏ j ∈ Finset.univ.erase i,
                (if hj : j = i then
                  (by rw [hj, Function.update_self] :
                    Function.update deg i (deg i - 1) j = deg i - 1).symm ▸
                      D.diffLin (deg i - 1) ((Nat.sub_add_cancel hi).symm ▸ u i)
                else (by simp [hj] : Function.update deg i (deg i - 1) j = deg j).symm ▸ u j)
                  ((hy j) ▸ (y.val j).2) := fun b ↦ by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hne : j ≠ i := Finset.ne_of_mem_erase hj
          simp only [hne, ↓reduceDIte, rest]
          exact (cast_finsupp_apply (Function.update_of_ne hne _ _) (hy j)
            (by have := hy j; rwa [Function.update_of_ne hne] at this) _ _).symm
        simp_rw [h_const, mul_assoc, mul_left_comm (u i _), ← Finset.mul_sum]
        rw [mul_comm]; congr 1
        have hdiff_eval :
            ((by simp : Function.update deg i (deg i - 1) i = deg i - 1) ▸
              D.diffLin (deg i - 1) ((Nat.sub_add_cancel hi).symm ▸ u i))
              ((hy i) ▸ (y.val i).2) =
            ∑ b ∈ (u i).support, u i b *
              (D.diff (deg i - 1) ((Nat.sub_add_cancel hi).symm ▸ b))
                ((by have h := hy i; simpa using h) ▸ (y.val i).2) := by
          have hd_eq : deg i = (deg i - 1) + 1 := (Nat.sub_add_cancel hi).symm
          set m := deg i - 1
          have hstep : ∀ (a b c : ℕ) (h1 : b = a) (h2 : c = b) (h3 : c = a)
              (v : D.B a →₀ k) (w : D.B c),
              (h1 ▸ v : D.B b →₀ k) (h2 ▸ w) = v (h3 ▸ w) := by
            rintro _ _ _ rfl rfl _ _ _; rfl
          rw [hstep m (Function.update deg i m i) (y.val i).1 (by simp) (hy i)
            (by have h := hy i; simpa [m] using h)]
          have hstep2 : ∀ (d : ℕ) (hd : d = m + 1) (v : D.B d →₀ k) (z : D.B m),
              (D.diffLin m (hd ▸ v)) z =
                ∑ b ∈ v.support, v b * (D.diff m (hd ▸ b)) z := by
            rintro _ rfl v z
            rw [BasisComplex.diffLin_eq, Finsupp.linearCombination_apply, Finsupp.sum,
              finsupp_sum_eval]
            refine Finset.sum_congr rfl fun b _ ↦ by rw [Finsupp.smul_apply, smul_eq_mul]
          exact hstep2 (deg i) hd_eq (u i) _
        exact hdiff_eval.symm
      · rw [@ite_eq_right _ (Classical.propDecidable _) hmem]
        push Not at hmem; obtain ⟨r₀, hr₀, hnotmem⟩ := hmem
        rw [Finsupp.notMem_support_iff] at hnotmem
        conv_rhs =>
          arg 2
          rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hr₀, Finset.mem_univ r₀⟩) (by
            simp only [hr₀, ↓reduceDIte]
            rw [cast_finsupp_apply (h1 := Function.update_of_ne hr₀ _ _)
              (h3 := by have := hy r₀; rwa [Function.update_of_ne hr₀] at this)]
            exact hnotmem)]
        rw [mul_zero]
    · rw [dite_eq_right hy]
      refine Finset.sum_eq_zero fun g _ ↦ ?_
      rw [powReplace_eq_powTensor, powTensor_apply]; simp [hy]
  · simp [hi]

theorem linearCombination_powReplace {B : ℕ → Type} {M : Type} [AddCommGroup M] [Module k M]
    {ℓ n m n' : ℕ} [NeZero ℓ] (F : PowCell B ℓ n' → M)
    (x : PowCell B ℓ n) (i₀ : ZMod ℓ) (u : B m →₀ k)
    (hsum : ∑ i : ZMod ℓ, Function.update x.deg i₀ m i = n') :
    Finsupp.linearCombination k F (powReplace x i₀ u hsum) =
      u.sum fun b c ↦ c • F (x.update i₀ ⟨m, b⟩ (by
        refine Eq.trans ?_ hsum
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j = i₀
        · subst hj; simp
        · simp [hj, PowCell.deg_apply])) := by
  induction u using Finsupp.induction_linear with
  | zero => simp [powReplace_eq]
  | add v₁ v₂ hv₁ hv₂ =>
    simp_rw [powReplace_eq] at hv₁ hv₂ ⊢
    rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by simp [Finsupp.single_add]),
      map_add, hv₁, hv₂,
      Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by simp [add_smul])]
  | single b c =>
    simp_rw [powReplace_eq]
    rw [Finsupp.sum_single_index (by simp), Finsupp.linearCombination_single,
      Finsupp.sum_single_index (by simp)]

/-! ### 2. `BasisHom.pow` and Compatibility with Shifts and Composition -/

/-- `ℓ`-fold tensor power of a `BasisHom`. -/
@[expose] def BasisHom.pow {C D : BasisComplex k} (f : BasisHom C D) (ℓ : ℕ) [NeZero ℓ] :
    BasisHom (C.pow ℓ) (D.pow ℓ) where
  map _ x := powTensor x.deg x.sum_deg (fun i ↦ f.map (x.val i).1 (x.val i).2)
  comm n x := by
    classical
    change (D.pow ℓ).diffLin n (powTensor x.deg x.sum_deg (fun i ↦ f.map (x.val i).1 (x.val i).2)) =
      (Finsupp.linearCombination k fun y : PowCell C.B ℓ n ↦
        powTensor y.deg y.sum_deg (fun i ↦ f.map (y.val i).1 (y.val i).2)) (C.powDiff ℓ n x)
    rw [powDiff_powTensor]
    simp_rw [BasisComplex.powDiff_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : 0 < (x.val i).1
    · simp only [hi, ↓reduceDIte, map_zsmul]
      congr 1
      rw [linearCombination_powReplace]
      have hcomm_i : D.diffLin ((x.val i).1 - 1) ((Nat.sub_add_cancel hi).symm ▸
            f.map (x.val i).1 (x.val i).2) =
          f.toLin ((x.val i).1 - 1)
            (C.diff ((x.val i).1 - 1) ((Nat.sub_add_cancel hi).symm ▸ (x.val i).2)) := by
        have hstep : ∀ (d : ℕ) (hd : 0 < d) (v : C.B d),
            D.diffLin (d - 1) ((Nat.sub_add_cancel hd).symm ▸ f.map d v) =
              f.toLin (d - 1) (C.diff (d - 1) ((Nat.sub_add_cancel hd).symm ▸ v)) := by
          intro d hd v
          obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
          exact f.comm m v
        exact hstep (x.val i).1 hi (x.val i).2
      let deg' := Function.update x.deg i ((x.val i).1 - 1)
      let base : ∀ j : ZMod ℓ, D.B (deg' j) →₀ k := fun j ↦
        if hj : j = i then 0
        else (by simp [deg', hj] : deg' j = x.deg j).symm ▸ f.map (x.val j).1 (x.val j).2
      have hEq1 : (fun j ↦ if hj : j = i then
            (by rw [hj]; simp [deg'] : deg' j = x.deg i - 1).symm ▸
              D.diffLin (x.deg i - 1)
                ((Nat.sub_add_cancel hi).symm ▸ f.map (x.val i).1 (x.val i).2)
          else (by simp [deg', hj] : deg' j = x.deg j).symm ▸
            f.map (x.val j).1 (x.val j).2) =
          Function.update base i (Finsupp.linearCombination k
            (fun b : C.B ((x.val i).1 - 1) ↦
              (by simp [deg'] : deg' i = (x.val i).1 - 1).symm ▸ f.map ((x.val i).1 - 1) b)
            (C.diff ((x.val i).1 - 1) ((Nat.sub_add_cancel hi).symm ▸ (x.val i).2))) := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [↓reduceDIte, Function.update_self]
          change (by simp [deg'] : deg' j = (x.val j).1 - 1).symm ▸
            D.diffLin ((x.val j).1 - 1)
              ((Nat.sub_add_cancel hi).symm ▸ f.map (x.val j).1 (x.val j).2) = _
          rw [hcomm_i]
          have hlin_c : ∀ (a b : ℕ) (h : a = b) (u : C.B a →₀ k),
              (h ▸ f.toLin a u : D.B b →₀ k) =
                Finsupp.linearCombination k (fun c : C.B a ↦ (h ▸ f.map a c : D.B b →₀ k)) u := by
            rintro _ _ rfl u; rfl
          exact hlin_c _ _ (by simp [deg'] : deg' j = (x.val j).1 - 1).symm _
        · simp [base, hj]
      change powTensor deg' _ _ = _
      rw [hEq1, powTensor_update_linearCombination]
      refine Finsupp.sum_congr fun b _ ↦ ?_
      congr 1
      let updX : PowCell C.B ℓ n := x.update i ⟨(x.val i).1 - 1, b⟩ (by
        refine Eq.trans ?_ (sum_update_deg_sub_one x i hi)
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, PowCell.deg_apply])
      have hdeg_upd : deg' = updX.deg := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [deg', updX, PowCell.deg_apply, PowCell.update_val]
        · simp [deg', updX, PowCell.deg_apply, PowCell.update_val, hj]
      refine powTensor_congr_deg hdeg_upd _ _ _ _ fun j ↦ ?_
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self, updX, PowCell.update_val]
        have hu : Function.update x.val j ⟨(x.val j).1 - 1, b⟩ j = ⟨(x.val j).1 - 1, b⟩ :=
          Function.update_self j _ x.val
        have hstep : ∀ s : (d : ℕ) × C.B d, s = ⟨(x.val j).1 - 1, b⟩ →
            HEq (f.map ((x.val j).1 - 1) b) (f.map s.1 s.2) := by
          rintro _ rfl; rfl
        exact eq_of_heq ((cast_finsupp_heq _ _).trans ((cast_finsupp_heq _ _).trans (hstep _ hu)))
      · simp only [Function.update_of_ne hj, base, hj, ↓reduceDIte, updX, PowCell.update_val]
        have hu : Function.update x.val i ⟨(x.val i).1 - 1, b⟩ j = x.val j :=
          Function.update_of_ne hj _ _
        have hstep : ∀ s : (d : ℕ) × C.B d, s = x.val j →
            HEq (f.map (x.val j).1 (x.val j).2) (f.map s.1 s.2) := by
          rintro _ rfl; rfl
        exact eq_of_heq ((cast_finsupp_heq _ _).trans ((cast_finsupp_heq _ _).trans (hstep _ hu)))
    · simp [hi]

theorem powShiftLin_apply (D : BasisComplex k) (ℓ : ℕ) [NeZero ℓ]
    (σ : Equiv.Perm (ZMod ℓ)) (n : ℕ) (z : (D.pow ℓ).B n →₀ k) (y : PowCell D.B ℓ n) :
    (D.powShiftLin ℓ σ n z) y = koszulSign σ (y.shift σ⁻¹).deg • z (y.shift σ⁻¹) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv, smul_add]
  | single x c =>
    rw [BasisComplex.powShiftLin_single, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases h : x = y.shift σ⁻¹
    · subst h
      have hsh : (y.shift σ⁻¹).shift σ = y := by
        rw [← PowCell.shift_mul, mul_inv_cancel, PowCell.shift_one]
      rw [hsh, Finsupp.single_eq_same, Finsupp.single_eq_same, zsmul_eq_mul, zsmul_eq_mul,
        mul_one, mul_comm]
    · have hne : x.shift σ ≠ y := fun heq ↦ h (by
        rw [← heq, ← PowCell.shift_mul, inv_mul_cancel, PowCell.shift_one])
      rw [Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_of_ne (Ne.symm h), smul_zero,
        mul_zero, smul_zero]

theorem BasisHom.pow_shift {C D : BasisComplex k} (f : BasisHom C D) (ℓ : ℕ) [NeZero ℓ]
    (σ : Equiv.Perm (ZMod ℓ)) (n : ℕ) (z : (C.pow ℓ).B n →₀ k) :
    (f.pow ℓ).toLin n (C.powShiftLin ℓ σ n z) = D.powShiftLin ℓ σ n ((f.pow ℓ).toLin n z) := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single x c =>
    rw [BasisComplex.powShiftLin_single, map_smul, map_zsmul, BasisHom.toLin_single, one_smul,
      BasisHom.toLin_single, map_smul]
    congr 1
    change koszulSign σ x.deg •
        powTensor (x.shift σ).deg (x.shift σ).sum_deg
          (fun i ↦ f.map ((x.shift σ).val i).1 ((x.shift σ).val i).2) =
      D.powShiftLin ℓ σ n (powTensor x.deg x.sum_deg (fun i ↦ f.map (x.val i).1 (x.val i).2))
    ext y
    rw [Finsupp.smul_apply, powShiftLin_apply, powTensor_apply, powTensor_apply]
    have hiff : (∀ i : ZMod ℓ, (y.val i).1 = (x.shift σ).deg i) ↔
        (∀ i : ZMod ℓ, ((y.shift σ⁻¹).val i).1 = x.deg i) :=
      ⟨fun h i ↦ by simpa [PowCell.shift_val, PowCell.deg_apply] using h (σ i),
       fun h i ↦ by simpa [PowCell.shift_val, PowCell.deg_apply] using h (σ⁻¹ i)⟩
    by_cases hy : ∀ i : ZMod ℓ, ((y.shift σ⁻¹).val i).1 = x.deg i
    · rw [dite_eq_left (hiff.mpr hy), dite_eq_left hy]
      have hdeg : (y.shift σ⁻¹).deg = x.deg := funext hy
      rw [hdeg]; congr 1
      refine (Equiv.prod_comp σ _).symm.trans (Finset.prod_congr rfl fun i _ ↦ ?_)
      have hstep : ∀ (a : ZMod ℓ) (_ha : σ⁻¹ (σ a) = a)
          (h1 : (y.val (σ a)).1 = (x.val (σ⁻¹ (σ a))).1) (h2 : (y.val (σ a)).1 = (x.val a).1),
          f.map (x.val (σ⁻¹ (σ a))).1 (x.val (σ⁻¹ (σ a))).2 (h1 ▸ (y.val (σ a)).2) =
            f.map (x.val a).1 (x.val a).2 (h2 ▸ (y.val (σ a)).2) := by
        intro a ha h1 h2; revert h1; rw [ha]; intro _; rfl
      have h1 : (y.val (σ i)).1 = (x.val (σ⁻¹ (σ i))).1 := by
        simpa [PowCell.shift_val, PowCell.deg_apply] using hiff.mpr hy (σ i)
      have h2 : (y.val (σ i)).1 = (x.val i).1 := by
        simpa [PowCell.shift_val, PowCell.deg_apply, Equiv.Perm.inv_def] using hy i
      dsimp only [PowCell.shift_val, PowCell.deg_apply, Equiv.Perm.inv_def, Equiv.symm_symm]
      exact hstep i (σ.symm_apply_apply i) h1 h2
    · rw [dite_eq_right (mt hiff.mp hy), dite_eq_right hy, smul_zero, smul_zero]

theorem BasisHom.pow_comp {C D E : BasisComplex k} (g : BasisHom D E) (f : BasisHom C D)
    (ℓ : ℕ) [NeZero ℓ] (n : ℕ) (z : (C.pow ℓ).B n →₀ k) :
    ((g.comp f).pow ℓ).toLin n z = (g.pow ℓ).toLin n ((f.pow ℓ).toLin n z) := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single x c =>
    rw [BasisHom.toLin_single, BasisHom.toLin_single, map_smul]; congr 1
    change powTensor x.deg x.sum_deg (fun i ↦ g.toLin (x.val i).1 (f.map (x.val i).1 (x.val i).2)) =
      (g.pow ℓ).toLin n (powTensor x.deg x.sum_deg (fun i ↦ f.map (x.val i).1 (x.val i).2))
    ext y
    rw [powTensor_apply]
    conv_rhs => rw [powTensor_eq]
    rw [map_sum, finsupp_sum_eval]
    have hsingle_rhs : ∀ h : ∀ i : ZMod ℓ, D.B (x.deg i),
        ((g.pow ℓ).toLin n (Finsupp.single ⟨fun i ↦ ⟨x.deg i, h i⟩, x.sum_deg⟩
          (∏ i, f.map (x.val i).1 (x.val i).2 (h i)))) y =
        (∏ i, f.map (x.val i).1 (x.val i).2 (h i)) *
          powTensor x.deg x.sum_deg (fun i ↦ g.map (x.val i).1 (h i)) y := fun h ↦ by
      rw [BasisHom.toLin_single, Finsupp.smul_apply, smul_eq_mul]; rfl
    simp_rw [hsingle_rhs]
    by_cases hy : ∀ i : ZMod ℓ, (y.val i).1 = x.deg i
    · rw [dite_eq_left hy]
      have hpow : ∀ h : ∀ i : ZMod ℓ, D.B (x.deg i),
          powTensor x.deg x.sum_deg (fun i ↦ g.map (x.val i).1 (h i)) y =
            ∏ i : ZMod ℓ, g.map (x.val i).1 (h i)
              ((show (y.val i).1 = (x.val i).1 from hy i) ▸ (y.val i).2) := fun h ↦ by
        rw [powTensor_apply, dite_eq_left hy]
      simp_rw [hpow, ← Finset.prod_mul_distrib]
      rw [← Finset.prod_univ_sum (t := fun i : ZMod ℓ ↦ (f.map (x.val i).1 (x.val i).2).support)
        (f := fun i b ↦ f.map (x.val i).1 (x.val i).2 b *
          g.map (x.val i).1 b ((show (y.val i).1 = (x.val i).1 from hy i) ▸ (y.val i).2))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [BasisHom.toLin_eq, Finsupp.linearCombination_apply, Finsupp.sum, finsupp_sum_eval]
      refine Finset.sum_congr rfl fun b _ ↦ by rw [Finsupp.smul_apply, smul_eq_mul]
    · rw [dite_eq_right hy]; symm
      refine Finset.sum_eq_zero fun h _ ↦ by rw [powTensor_apply, dite_eq_right hy, mul_zero]

theorem BasisHom.pow_id (C : BasisComplex k) (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (z : (C.pow ℓ).B n →₀ k) :
    ((BasisHom.id C).pow ℓ).toLin n z = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single x c =>
    rw [BasisHom.toLin_single]
    change c • powTensor x.deg x.sum_deg (fun i ↦ Finsupp.single (x.val i).2 (1 : k)) = _
    rw [powTensor_single, Finset.prod_const_one, Finsupp.smul_single, smul_eq_mul, mul_one]

end TensorPowerMaps

end PaperLib.Algebra.KTheory.QuillenFiniteField
