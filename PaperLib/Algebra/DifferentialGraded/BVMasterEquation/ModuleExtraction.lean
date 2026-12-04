/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.DifferentialGraded.BVMasterEquation.ModuleAction

import PaperLib.Algebra.DifferentialGraded.LInfinityModule.Shuffles
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign

/-!
# Coefficient Extraction and Antisymmetrization for $L_\infty$-Module BV Actions

Establishes ghost-matter monomial coefficient extraction in `BVAlgebra R ν₀ (ι₁ ⊕ ν₁)`,
permutation antisymmetrization matching `linfChevalleyTerm` and `linfUnshuffleTerm`, and
multilinear vanishing from basis tuples for the $L_\infty$-module Classical Master Equation.

## Main declarations

- `DifferentialGraded.extract_ghost_matter_coeff`,
  `DifferentialGraded.sum_ghost_matter_eq_zero_of_alt_eq_zero`:
  characterization of vanishing ghost-matter BV polynomials via ghost antisymmetrization.
- `DifferentialGraded.alt_sum_chevalley`, `DifferentialGraded.alt_sum_unshuffle`:
  exact permutation-antisymmetrization identities recovering `linfChevalleyTerm` and
  `linfUnshuffleTerm`.
- `DifferentialGraded.linfChevalleyTerm_update_add`,
  `DifferentialGraded.linfChevalleyTerm_update_smul`,
  `DifferentialGraded.linfUnshuffleTerm_update_add`,
  `DifferentialGraded.linfUnshuffleTerm_update_smul`,
  `DifferentialGraded.multilinear_zero_of_basis`:
  multilinearity of the $L_\infty$-module structure terms and extension from basis tuples.
-/

@[expose] public section

open scoped BigOperators DirectSum

namespace DifferentialGraded

open TauCeti Superalgebra

section LInfinityModuleExtraction

variable {R L M : Type*} [Field R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M]

/-! ### 1. Ghost-matter coefficient extraction -/

private lemma koszulPermSign_const_one {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    koszulPermSign σ (fun _ ↦ 1) = Equiv.Perm.sign σ := by
  let f : Equiv.Perm (Fin n) →* ℤˣ :=
    { toFun := fun π ↦ koszulPermSign π (fun _ ↦ 1)
      map_one' := koszulPermSign_refl _
      map_mul' := fun π₁ π₂ ↦ koszulPermSign_mul π₁ π₂ _ }
  change f σ = Equiv.Perm.sign σ
  refine Equiv.Perm.swap_induction_on σ (by simp) fun {π} a b hab ih ↦ ?_
  rw [map_mul, map_mul, ih, Equiv.Perm.sign_swap hab]
  congr 1
  have hlt : 0 + 1 < n := by
    have ha := a.isLt
    have hb := b.isLt
    have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
    omega
  let a0 : Fin n := ⟨0, by omega⟩
  let a1 : Fin n := ⟨1, hlt⟩
  have h01 : a0 ≠ a1 := by simp [a0, a1, Fin.ext_iff]
  obtain ⟨g, hg⟩ := Equiv.Perm.isConj_swap h01 hab
  have hconj : Equiv.swap a b = (g : Equiv.Perm (Fin n)) * Equiv.swap a0 a1 *
      (g : Equiv.Perm (Fin n))⁻¹ := by
    rw [SemiconjBy.eq hg, mul_inv_cancel_right]
  rw [hconj, map_mul, map_mul, map_inv, mul_comm (f g), mul_assoc, mul_inv_cancel, mul_one]
  exact koszulPermSign_adjSwap (fun _ ↦ 1) 0 hlt

private lemma bvDerivCoord_matter_ghostMonomial {ι₁ ν₀ ν₁ : Type*} (j₀ : ν₀ ⊕ ν₁) :
    ∀ {m : ℕ} (a : Fin m → ι₁),
      bvDerivCoord (R := R) (matterCoord (ι₁ := ι₁) j₀)
        (bvCoordMonomial (fun k ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a k))) = 0
  | 0, _ => by
    rw [bvCoordMonomial_zero]
    exact (isSuperderivation_bvDerivCoord _).map_one
  | _ + 1, a => by
    rw [bvCoordMonomial_succ,
      (isSuperderivation_bvDerivCoord (R := R) (matterCoord (ι₁ := ι₁) j₀)).leibniz
        (bvCoord_mem (R := R) (ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a 0))),
      bvDerivCoord_bvCoord_of_ne (matterCoord_ne_ghostCoord j₀ (a 0)).symm, zero_mul, zero_add,
      show (Fin.tail fun k ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a k)) =
        fun k ↦ ghostCoord (Fin.tail a k) from rfl,
      bvDerivCoord_matter_ghostMonomial j₀ (Fin.tail a), mul_zero, smul_zero]

private lemma sum_ghostMonomial_smul_factorial {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁]
    (m : ℕ) (F : (Fin m → ι₁) → R) :
    (m.factorial : R) • ∑ a : Fin m → ι₁,
        F a • bvCoordMonomial (R := R) (fun k ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a k)) =
      ∑ a : Fin m → ι₁,
        (∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • F (a ∘ σ)) •
          bvCoordMonomial (R := R) (fun k ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a k)) := by
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      (∑ a : Fin m → ι₁,
        (Equiv.Perm.sign σ • F (a ∘ σ)) •
          bvCoordMonomial (R := R) (fun k ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a k))) =
      ∑ a : Fin m → ι₁,
        F a • bvCoordMonomial (R := R) (fun k ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a k)) :=
    fun σ ↦ by
      have h1 : ∀ a : Fin m → ι₁,
          (Equiv.Perm.sign σ • F (a ∘ σ)) •
              bvCoordMonomial (R := R) (fun k ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a k)) =
            F (a ∘ σ) •
              bvCoordMonomial (R := R)
                (fun k ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) ((a ∘ σ) k)) := fun a ↦ by
        have hcomp : (fun k ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) ((a ∘ σ) k)) =
            (fun k ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a k)) ∘ σ := rfl
        rw [hcomp, bvCoordMonomial_comp_perm σ,
          show bvCoordParity ∘ (fun k ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a k)) =
            fun _ ↦ 1 from funext fun _ ↦ rfl, koszulPermSign_const_one]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      simp_rw [h1]
      let e : (Fin m → ι₁) ≃ (Fin m → ι₁) :=
        { toFun := fun a ↦ a ∘ σ
          invFun := fun a ↦ a ∘ σ.symm
          left_inv := fun a ↦ by ext k; simp
          right_inv := fun a ↦ by ext k; simp }
      exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Nat.cast_smul_eq_nsmul]

/-- If a finite sum of ghost-matter monomials vanishes in `BVAlgebra R ν₀ (ι₁ ⊕ ν₁)` over a
characteristic-zero field `R`, then the ghost-antisymmetrized coefficient vanishes for every
degree `m < M₀`, ghost tuple `a`, and matter indices `i, j`. -/
theorem extract_ghost_matter_coeff [CharZero R] {ι₁ ν₀ ν₁ : Type*}
    [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    {M₀ : ℕ} (C : ∀ m : ℕ, (Fin m → ι₁) → (ν₀ ⊕ ν₁) → (ν₀ ⊕ ν₁) → R)
    (h : ∑ m ∈ Finset.range M₀, ∑ a : Fin m → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
        C m a i j • (bvCoordMonomial (R := R) (fun k ↦ ghostCoord (a k)) * bvGradedAnti i *
          bvGradedField j) = 0)
    {m : ℕ} (hm : m < M₀) (a : Fin m → ι₁) (i₀ j₀ : ν₀ ⊕ ν₁) :
    ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • C m (a ∘ σ) i₀ j₀ = 0 := by
  classical
  have h1 := congrArg (bvDerivAnti (R := R) (matterCoord (ι₁ := ι₁) i₀) ∘ₗ
    bvDerivCoord (R := R) (matterCoord (ι₁ := ι₁) j₀)) h
  rw [map_zero, LinearMap.comp_apply, map_sum, map_sum] at h1
  have hstep : ∀ n : ℕ,
      bvDerivAnti (R := R) (matterCoord (ι₁ := ι₁) i₀)
        (bvDerivCoord (R := R) (matterCoord (ι₁ := ι₁) j₀)
          (∑ a' : Fin n → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
            C n a' i j • (bvCoordMonomial (fun k ↦ ghostCoord (a' k)) * bvGradedAnti i *
              bvGradedField j))) =
      ∑ a' : Fin n → ι₁,
        (koszulSign (bvCoordParity (matterCoord (ι₁ := ι₁) i₀) + 1) (n : ZMod 2) •
          koszulSign (bvCoordParity (matterCoord (ι₁ := ι₁) j₀))
            ((n : ZMod 2) + (bvCoordParity (matterCoord (ι₁ := ι₁) i₀) + 1)) •
          C n a' i₀ j₀) •
          bvCoordMonomial (fun k ↦ ghostCoord (a' k)) := fun n ↦ by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [map_sum, map_sum]
    refine (Finset.sum_eq_single i₀ (fun i _ hii₀ ↦ ?_)
      (fun hi ↦ absurd (Finset.mem_univ i₀) hi)).trans ?_
    · rw [map_sum, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hsd1 := isSuperderivation_bvDerivCoord (R := R) (matterCoord (ι₁ := ι₁) j₀)
      have hsd2 := isSuperderivation_bvDerivAnti (R := R) (matterCoord (ι₁ := ι₁) i₀)
      have hm1 := SetLike.mul_mem_graded (bvGhostMonomial_mem (R := R) (ν₀ := ν₀) (ν₁ := ν₁) a')
        (bvAnti_mem (matterCoord i))
      have hkill1 : bvDerivCoord (R := R) (matterCoord j₀)
          (bvCoordMonomial (fun k ↦ ghostCoord (a' k)) * bvAnti (matterCoord i)) = 0 := by
        rw [hsd1.leibniz (bvGhostMonomial_mem a'),
          bvDerivCoord_matter_ghostMonomial, zero_mul, zero_add, bvDerivCoord_bvAnti, mul_zero,
          smul_zero]
      rw [map_smul, map_smul, bvGradedField_def, bvGradedAnti_def, hsd1.leibniz hm1, hkill1,
        zero_mul, zero_add]
      by_cases hjj : j = j₀
      · subst hjj
        rw [bvDerivCoord_bvCoord_self, mul_one, Units.smul_def, map_zsmul,
          hsd2.leibniz (bvGhostMonomial_mem a'), bvDerivAnti_bvCoordMonomial, zero_mul, zero_add,
          bvDerivAnti_bvAnti_of_ne (mt (fun h ↦ matterCoord_injective h) hii₀), mul_zero,
          smul_zero, smul_zero, smul_zero]
      · rw [bvDerivCoord_bvCoord_of_ne (mt (fun h ↦ matterCoord_injective h) hjj), mul_zero,
          smul_zero, map_zero, smul_zero]
    · rw [map_sum, map_sum]
      refine (Finset.sum_eq_single j₀ (fun j _ hjj₀ ↦ ?_)
        (fun hj ↦ absurd (Finset.mem_univ j₀) hj)).trans ?_
      · have hsd1 := isSuperderivation_bvDerivCoord (R := R) (matterCoord (ι₁ := ι₁) j₀)
        have hm1 := SetLike.mul_mem_graded (bvGhostMonomial_mem (R := R) (ν₀ := ν₀) (ν₁ := ν₁) a')
          (bvAnti_mem (matterCoord i₀))
        have hkill1 : bvDerivCoord (R := R) (matterCoord j₀)
            (bvCoordMonomial (fun k ↦ ghostCoord (a' k)) * bvAnti (matterCoord i₀)) = 0 := by
          rw [hsd1.leibniz (bvGhostMonomial_mem a'),
            bvDerivCoord_matter_ghostMonomial, zero_mul, zero_add, bvDerivCoord_bvAnti, mul_zero,
            smul_zero]
        rw [map_smul, map_smul, bvGradedField_def, bvGradedAnti_def, hsd1.leibniz hm1, hkill1,
          zero_mul, zero_add,
          bvDerivCoord_bvCoord_of_ne (mt (fun h ↦ matterCoord_injective h) hjj₀), mul_zero,
          smul_zero, map_zero, smul_zero]
      · have hsd1 := isSuperderivation_bvDerivCoord (R := R) (matterCoord (ι₁ := ι₁) j₀)
        have hsd2 := isSuperderivation_bvDerivAnti (R := R) (matterCoord (ι₁ := ι₁) i₀)
        have hm1 := SetLike.mul_mem_graded (bvGhostMonomial_mem (R := R) (ν₀ := ν₀) (ν₁ := ν₁) a')
          (bvAnti_mem (matterCoord i₀))
        have hkill1 : bvDerivCoord (R := R) (matterCoord j₀)
            (bvCoordMonomial (fun k ↦ ghostCoord (a' k)) * bvAnti (matterCoord i₀)) = 0 := by
          rw [hsd1.leibniz (bvGhostMonomial_mem a'),
            bvDerivCoord_matter_ghostMonomial, zero_mul, zero_add, bvDerivCoord_bvAnti, mul_zero,
            smul_zero]
        rw [map_smul, map_smul, bvGradedField_def, bvGradedAnti_def, hsd1.leibniz hm1, hkill1,
          zero_mul, zero_add, bvDerivCoord_bvCoord_self, mul_one, Units.smul_def, map_zsmul,
          hsd2.leibniz (bvGhostMonomial_mem a'), bvDerivAnti_bvCoordMonomial, zero_mul, zero_add,
          bvDerivAnti_bvAnti_self, mul_one]
        rcases Int.units_eq_one_or
            (koszulSign (bvCoordParity (matterCoord (ι₁ := ι₁) i₀) + 1) (n : ZMod 2)) with
          hi | hi <;>
        rcases Int.units_eq_one_or
            (koszulSign (bvCoordParity (matterCoord (ι₁ := ι₁) j₀))
              ((n : ZMod 2) + (bvCoordParity (matterCoord (ι₁ := ι₁) i₀) + 1))) with
          hj | hj <;>
        simp [hi, hj]
  simp_rw [hstep] at h1
  let sgn (n : ℕ) : ℤˣ :=
    koszulSign (bvCoordParity (matterCoord (ι₁ := ι₁) i₀) + 1) (n : ZMod 2) *
      koszulSign (bvCoordParity (matterCoord (ι₁ := ι₁) j₀))
        ((n : ZMod 2) + (bvCoordParity (matterCoord (ι₁ := ι₁) i₀) + 1))
  let F : ∀ n : ℕ, (Fin n → ν₀ ⊕ (ι₁ ⊕ ν₁)) → R := fun n x ↦
    if hx : ∀ k : Fin n, ∃ b : ι₁, x k = ghostCoord b then
      sgn n • C n (fun k ↦ Classical.choose (hx k)) i₀ j₀
    else 0
  have hF_ghost : ∀ (n : ℕ) (a' : Fin n → ι₁),
      F n (fun k ↦ ghostCoord (a' k)) = sgn n • C n a' i₀ j₀ := fun n a' ↦ by
    have hx : ∀ k : Fin n, ∃ b : ι₁, ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a' k) = ghostCoord b :=
      fun k ↦ ⟨a' k, rfl⟩
    dsimp only [F]
    split_ifs
    have hch : (fun k ↦ Classical.choose (hx k)) = a' :=
      funext fun k ↦ ghostCoord_injective (Classical.choose_spec (hx k)).symm
    rw [hch]
  have hF_sum : ∑ n ∈ Finset.range M₀, ∑ x : Fin n → ν₀ ⊕ (ι₁ ⊕ ν₁),
      F n x • bvCoordMonomial (R := R) x = 0 := by
    rw [← h1]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    let S := Finset.univ.filter fun x : Fin n → ν₀ ⊕ (ι₁ ⊕ ν₁) ↦
      ∀ k, ∃ b : ι₁, x k = ghostCoord b
    rw [← Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      dsimp only [F]
      split_ifs
      exact zero_smul R _]
    refine (Finset.sum_bij (fun a' (_ : a' ∈ Finset.univ) ↦ fun k ↦ ghostCoord (a' k))
      (fun a' _ ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun k ↦ ⟨a' k, rfl⟩)
      (fun a₁ _ a₂ _ h ↦ funext fun k ↦ ghostCoord_injective (congrFun h k))
      (fun x hx ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨fun k ↦ Classical.choose (hx k), Finset.mem_univ _,
          funext fun k ↦ (Classical.choose_spec (hx k)).symm⟩)
      (fun a' _ ↦ by rw [hF_ghost]; simp only [sgn, mul_smul])).symm
  have hext := extract_coeff_sum_bvCoordMonomial F hF_sum hm (fun k ↦ ghostCoord (a k))
  have hrew : (∑ σ : Equiv.Perm (Fin m),
      koszulPermSign σ (bvCoordParity ∘ fun k ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a k)) •
        F m ((fun k ↦ ghostCoord (a k)) ∘ σ)) =
      sgn m • ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • C m (a ∘ σ) i₀ j₀ := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hcomp : (fun k ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a k)) ∘ σ =
        fun k ↦ ghostCoord ((a ∘ σ) k) := rfl
    rw [hcomp, hF_ghost, show bvCoordParity ∘ (fun k ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a k)) =
      fun _ ↦ 1 from funext fun _ ↦ rfl, koszulPermSign_const_one, smul_comm]
  rw [hrew] at hext
  rcases Int.units_eq_one_or (sgn m) with hs | hs
  · simpa [hs] using hext
  · simpa [hs] using hext

/-- Conversely, if all ghost-antisymmetrized coefficients vanish over a characteristic-zero
field `R`, then the corresponding ghost-matter sum vanishes in `BVAlgebra R ν₀ (ι₁ ⊕ ν₁)`. -/
theorem sum_ghost_matter_eq_zero_of_alt_eq_zero [CharZero R] {ι₁ ν₀ ν₁ : Type*}
    [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    {M₀ : ℕ} (C : ∀ m : ℕ, (Fin m → ι₁) → (ν₀ ⊕ ν₁) → (ν₀ ⊕ ν₁) → R)
    (halt : ∀ m < M₀, ∀ (a : Fin m → ι₁) (i j : ν₀ ⊕ ν₁),
      ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • C m (a ∘ σ) i j = 0) :
    ∑ m ∈ Finset.range M₀, ∑ a : Fin m → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
      C m a i j • (bvCoordMonomial (R := R) (fun k ↦ ghostCoord (a k)) * bvGradedAnti i *
        bvGradedField j) = 0 := by
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm' := Finset.mem_range.mp hm
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hfac : (m.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  apply smul_right_injective (BVAlgebra R ν₀ (ι₁ ⊕ ν₁)) hfac
  dsimp only
  rw [smul_zero]
  have hpull : (∑ a : Fin m → ι₁, C m a i j •
      (bvCoordMonomial (R := R) (fun k ↦ ghostCoord (a k)) * bvGradedAnti i * bvGradedField j)) =
      (∑ a : Fin m → ι₁, C m a i j • bvCoordMonomial (R := R) (fun k ↦ ghostCoord (a k))) *
        (bvGradedAnti i * bvGradedField j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_mul_assoc, mul_assoc]
  rw [hpull, ← smul_mul_assoc, sum_ghostMonomial_smul_factorial]
  have hz : ∑ a : Fin m → ι₁,
      (∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • C m (a ∘ σ) i j) •
        bvCoordMonomial (R := R) (fun k ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a k)) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by rw [halt m hm' a i j, zero_smul]
  rw [hz, zero_mul]


/-! ### 2. Antisymmetrization to `linfChevalleyTerm` and `linfUnshuffleTerm` -/

private lemma succAbove_pred_comm {n : ℕ} {a b : Fin (n + 2)} (hab : a < b) (m : Fin n) :
    a.succAbove ((⟨b.val - 1, by omega⟩ : Fin (n + 1)).succAbove m) =
      b.succAbove ((⟨a.val, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩ :
        Fin (n + 1)).succAbove m) := by
  let a' : Fin (n + 1) := ⟨a.val, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩
  let b' : Fin (n + 1) := ⟨b.val - 1, by omega⟩
  change a.succAbove (b'.succAbove m) = b.succAbove (a'.succAbove m)
  by_cases hm : m.castSucc < a'
  · have hm1 : m.castSucc < b' := lt_of_lt_of_le hm (by simp [a', b', Fin.le_def]; omega)
    have hma : m.castSucc.castSucc < a := by simpa [Fin.lt_def, a'] using hm
    have hmb : m.castSucc.castSucc < b := lt_trans hma hab
    rw [Fin.succAbove_of_castSucc_lt _ _ hm1, Fin.succAbove_of_castSucc_lt _ _ hma,
      Fin.succAbove_of_castSucc_lt _ _ hm, Fin.succAbove_of_castSucc_lt _ _ hmb]
  · rw [not_lt] at hm
    rw [Fin.succAbove_of_le_castSucc _ _ hm]
    by_cases hmb : m.castSucc < b'
    · rw [Fin.succAbove_of_castSucc_lt _ _ hmb]
      have hlb : (m.succ).castSucc < b := by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, b'] at hmb ⊢; omega
      rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def] at hm ⊢; omega),
        Fin.succAbove_of_castSucc_lt _ _ hlb]
      rfl
    · rw [not_lt] at hmb
      rw [Fin.succAbove_of_le_castSucc _ _ hmb]
      have hla : a ≤ (m.succ).castSucc := by
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, a'] at hm ⊢; omega
      have hlb : b ≤ (m.succ).castSucc := by
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, b'] at hmb ⊢; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hla, Fin.succAbove_of_le_castSucc _ _ hlb]

private lemma insertAtEquiv_double_snd {n : ℕ} (σ : Equiv.Perm (Fin (n + 2)))
    (hlt : σ 0 < σ 1) (k : Fin n) :
    (σ 0).succAbove ((⟨(σ 1).val - 1, by have := (σ 1).isLt; omega⟩ : Fin (n + 1)).succAbove
      ((insertAtEquiv (insertAtEquiv σ).2).2 k)) = σ ⟨2 + k.val, by omega⟩ := by
  have hfst1 : (insertAtEquiv σ).1 = σ 0 := insertAtEquiv_fst σ
  have hfst2 : (insertAtEquiv (insertAtEquiv σ).2).1 =
      ⟨(σ 1).val - 1, by have := (σ 1).isLt; omega⟩ := by
    have hs1 : (σ 0).succAbove ((insertAtEquiv σ).2 0) = σ 1 := by
      have heq := insertAtEquiv_succAbove_snd σ (0 : Fin (n + 1))
      rwa [hfst1, Fin.succ_zero_eq_one] at heq
    rw [insertAtEquiv_fst]
    apply (σ 0).succAbove_right_injective
    rw [hs1, Fin.succAbove_of_le_castSucc _ _ (by
      simp only [Fin.le_def, Fin.val_castSucc]
      have := Fin.lt_def.mp hlt; omega)]
    ext; simp only [Fin.val_succ]; have := Fin.lt_def.mp hlt; omega
  have hstep2 := insertAtEquiv_succAbove_snd (insertAtEquiv σ).2 k
  rw [hfst2] at hstep2
  have hstep1 := insertAtEquiv_succAbove_snd σ k.succ
  rw [hfst1] at hstep1
  rw [hstep2, hstep1]
  congr 1
  ext; simp; omega

private noncomputable def pairFrontEquiv (n : ℕ) :
    ((_ : { ab : Fin (n + 2) × Fin (n + 2) // ab.1 < ab.2 }) × Equiv.Perm (Fin n)) ≃
      { σ : Equiv.Perm (Fin (n + 2)) // σ 0 < σ 1 } where
  toFun p := ⟨pairFrontPerm p.1.1.1 p.1.1.2 p.1.2 p.2, by simp [p.1.2]⟩
  invFun s := ⟨⟨(s.1 0, s.1 1), s.2⟩, (insertAtEquiv (insertAtEquiv s.1).2).2⟩
  left_inv p := by
    rcases p with ⟨⟨⟨u, v⟩, huv⟩, τ'⟩
    have h01 : (pairFrontPerm u v huv τ' 0, pairFrontPerm u v huv τ' 1) = (u, v) := by simp
    refine Sigma.ext (Subtype.ext h01) ?_
    rw [heq_iff_eq]
    apply Equiv.ext
    intro k
    let σ := pairFrontPerm u v huv τ'
    have hlt : σ 0 < σ 1 := by simp [σ, huv]
    have hdbl := insertAtEquiv_double_snd σ hlt k
    have h0 : σ 0 = u := pairFrontPerm_zero huv τ'
    have h1 : σ 1 = v := pairFrontPerm_one huv τ'
    have htail : σ ⟨2 + k.val, by omega⟩ =
        u.succAbove ((⟨v.val - 1, by omega⟩ : Fin (n + 1)).succAbove (τ' k)) := by
      rw [pairFrontPerm_tail huv τ' k, ← succAbove_pred_comm huv (τ' k)]
    rw [htail] at hdbl
    simp only [h0, h1] at hdbl
    exact (⟨v.val - 1, by omega⟩ : Fin (n + 1)).succAbove_right_injective
      (u.succAbove_right_injective hdbl)
  right_inv s := by
    rcases s with ⟨σ, hlt⟩
    apply Subtype.ext
    dsimp only
    apply Equiv.ext
    intro x
    cases x using Fin.cases with
    | zero => exact pairFrontPerm_zero hlt _
    | succ x' =>
      cases x' using Fin.cases with
      | zero => exact pairFrontPerm_one hlt _
      | succ k =>
        have hx : k.succ.succ = (⟨2 + k.val, by omega⟩ : Fin (n + 2)) := by
          ext; simp; omega
        rw [hx, pairFrontPerm_tail hlt _ k, ← succAbove_pred_comm hlt,
          insertAtEquiv_double_snd σ hlt k]

private lemma sum_subtype_eq_sum_dite {α β : Type*} [Fintype α] [AddCommMonoid β]
    (p : α → Prop) [DecidablePred p] (f : { a : α // p a } → β) :
    ∑ x : { a : α // p a }, f x = ∑ a : α, if h : p a then f ⟨a, h⟩ else 0 := by
  let g : α → β := fun a ↦ if h : p a then f ⟨a, h⟩ else 0
  have he : ∑ x : { a : α // p a }, f x = ∑ x : ↥(Finset.univ.filter p), g x.1 := by
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun a ↦ by simp) _ _ fun x ↦ ?_
    simp only [Equiv.subtypeEquivRight_apply, g, x.2, ↓reduceDIte]
  rw [he, Finset.sum_coe_sort (Finset.univ.filter p) g, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : p a <;> simp [g, ha]

/-- Antisymmetrizing `T n (⁅x (σ 0), x (σ 1)⁆, x (σ 2), …, x (σ (n + 1)))` over all
permutations `σ : Perm (Fin (n + 2))` equals `2 * n! • linfChevalleyTerm T n x`. -/
theorem alt_sum_chevalley
    (T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1)))
    (n : ℕ) (x : Fin (n + 2) → L) :
    (∑ σ : Equiv.Perm (Fin (n + 2)),
        Equiv.Perm.sign σ •
          T n (Fin.cons ⁅x (σ 0), x (σ 1)⁆ (fun r ↦ x (σ r.succ.succ)))) =
      (2 * n.factorial : ℤ) • linfChevalleyTerm T n x := by
  let S := Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 2)) ↦ σ 0 < σ 1
  let s : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 1
  have hs01 : (0 : Fin (n + 2)) ≠ 1 := Fin.zero_ne_one
  have hdisj : Disjoint S (S.map (Equiv.mulRight s)) := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    obtain ⟨σ', hσ', rfl⟩ := Finset.mem_map.mp h2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1 hσ'
    have h1' : σ' 1 < σ' 0 := by
      simpa only [Equiv.coe_toEmbedding, Equiv.coe_mulRight, Equiv.Perm.mul_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right, s] using h1
    exact lt_asymm h1' hσ'
  have hunion : S ∪ S.map (Equiv.mulRight s) = Finset.univ := by
    ext σ
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      S, iff_true]
    rcases lt_trichotomy (σ 0) (σ 1) with h | h | h
    · exact Or.inl h
    · exact False.elim (hs01 (σ.injective h))
    · refine Or.inr ⟨σ * s, ?_, ?_⟩
      · simpa [Equiv.Perm.mul_apply, s] using h
      · ext k; simp [s]
  have hsplit : (∑ σ : Equiv.Perm (Fin (n + 2)),
      Equiv.Perm.sign σ • T n (Fin.cons ⁅x (σ 0), x (σ 1)⁆ (fun r ↦ x (σ r.succ.succ)))) =
      (2 : ℤ) • ∑ σ ∈ S,
        Equiv.Perm.sign σ • T n (Fin.cons ⁅x (σ 0), x (σ 1)⁆ (fun r ↦ x (σ r.succ.succ))) := by
    conv_lhs => rw [← hunion, Finset.sum_union hdisj, Finset.sum_map]
    have hsec : (∑ σ ∈ S, Equiv.Perm.sign (σ * s) •
        T n (Fin.cons ⁅x ((σ * s) 0), x ((σ * s) 1)⁆ (fun r ↦ x ((σ * s) r.succ.succ)))) =
        ∑ σ ∈ S, Equiv.Perm.sign σ •
          T n (Fin.cons ⁅x (σ 0), x (σ 1)⁆ (fun r ↦ x (σ r.succ.succ))) := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have h0 : (σ * s) 0 = σ 1 := by simp [s]
      have h1 : (σ * s) 1 = σ 0 := by simp [s]
      have htl : (fun r : Fin n ↦ x ((σ * s) r.succ.succ)) = fun r ↦ x (σ r.succ.succ) := by
        ext r
        have hne0 : r.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
        have hne1 : r.succ.succ ≠ (1 : Fin (n + 2)) :=
          fun h ↦ Fin.succ_ne_zero r (Fin.succ_injective _ h)
        simp [s, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      have hneg : T n (Fin.cons ⁅x (σ 1), x (σ 0)⁆ (fun r ↦ x (σ r.succ.succ))) =
          - T n (Fin.cons ⁅x (σ 0), x (σ 1)⁆ (fun r ↦ x (σ r.succ.succ))) := by
        have hupd : Fin.cons (α := fun _ : Fin (n + 1) ↦ L) ⁅x (σ 1), x (σ 0)⁆
              (fun r ↦ x (σ r.succ.succ)) =
            Function.update
              (Fin.cons (α := fun _ : Fin (n + 1) ↦ L) ⁅x (σ 0), x (σ 1)⁆
                (fun r ↦ x (σ r.succ.succ))) 0 (-⁅x (σ 0), x (σ 1)⁆) := by
          ext k
          cases k using Fin.cases with
          | zero => simp [lie_skew]
          | succ r => simp
        rw [hupd, AlternatingMap.map_update_neg]
        congr 2
        ext k; cases k using Fin.cases <;> simp
      rw [h0, h1, htl, hneg, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hs01, mul_neg_one,
        Units.neg_smul, smul_neg, neg_neg]
    dsimp only [Equiv.coe_toEmbedding, Equiv.coe_mulRight]
    rw [hsec, two_zsmul]
  rw [hsplit, mul_zsmul]
  congr 1
  have hsub : (∑ σ ∈ S, Equiv.Perm.sign σ •
        T n (Fin.cons ⁅x (σ 0), x (σ 1)⁆ (fun r ↦ x (σ r.succ.succ)))) =
      ∑ p : { σ : Equiv.Perm (Fin (n + 2)) // σ 0 < σ 1 },
        Equiv.Perm.sign p.1 •
          T n (Fin.cons ⁅x (p.1 0), x (p.1 1)⁆ (fun r ↦ x (p.1 r.succ.succ))) := by
    rw [sum_subtype_eq_sum_dite]
    simp [S, Finset.sum_filter]
  rw [hsub, ← (pairFrontEquiv n).sum_comp, Fintype.sum_sigma, sum_subtype_eq_sum_dite,
    Fintype.sum_prod_type, linfChevalleyTerm_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs with huv
  · have hterm : ∀ τ' : Equiv.Perm (Fin n),
        Equiv.Perm.sign (pairFrontPerm u v huv τ') •
          T n (Fin.cons ⁅x (pairFrontPerm u v huv τ' 0), x (pairFrontPerm u v huv τ' 1)⁆
            (fun r ↦ x (pairFrontPerm u v huv τ' r.succ.succ))) =
        (-1 : ℤ) ^ ((u : ℕ) + (v : ℕ) - 1) • T n (linfPairTuple x u v huv) := fun τ' ↦ by
      let τ₁ : Equiv.Perm (Fin (n + 1)) := insertAtPerm (0 : Fin (n + 1)) τ'
      have htup : Fin.cons ⁅x (pairFrontPerm u v huv τ' 0), x (pairFrontPerm u v huv τ' 1)⁆
          (fun r ↦ x (pairFrontPerm u v huv τ' r.succ.succ)) =
          linfPairTuple x u v huv ∘ τ₁ := by
        ext k
        cases k using Fin.cases with
        | zero =>
          simp [τ₁, pairFrontPerm_zero, pairFrontPerm_one, linfPairTuple_zero]
        | succ r =>
          have hr : (r.succ.succ : Fin (n + 2)) = ⟨2 + r.val, by omega⟩ :=
            Fin.ext (by simp; omega)
          simp only [Fin.cons_succ, Function.comp_apply, τ₁, insertAtPerm_succ,
            Fin.succAbove_zero, linfPairTuple_def, Fin.removeNth]
          rw [hr, pairFrontPerm_tail huv τ' r]
      rw [htup, AlternatingMap.map_perm, sign_pairFrontPerm huv τ',
        show Equiv.Perm.sign τ₁ = Equiv.Perm.sign τ' by simp [τ₁],
        smul_smul, mul_assoc, Int.units_mul_self, mul_one, Units.smul_def,
        Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    simp_rw [pairFrontEquiv, Equiv.coe_fn_mk, hterm, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, natCast_zsmul]
  · rw [smul_zero]

private lemma orderEmbOfFin_val_congr {n m₁ m₂ : ℕ} (S : Finset (Fin n))
    (hm : m₁ = m₂) (h1 : S.card = m₁) (h2 : S.card = m₂) (i₁ : Fin m₁) (i₂ : Fin m₂)
    (hi : i₁.val = i₂.val) : S.orderEmbOfFin h1 i₁ = S.orderEmbOfFin h2 i₂ := by
  subst hm
  congr 1
  exact Fin.ext hi

/-- Antisymmetrizing the composition `T r (x ∘ σ |_{< r+1}) ∘ₗ T (n - r) (x ∘ σ |_{≥ r+1})`
over `σ : Perm (Fin (n + 2))` equals `(r + 1)! * (n - r + 1)! •` the `(r + 1, n - r + 1)`
unshuffle sum. -/
theorem alt_sum_unshuffle
    (T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1)))
    (n : ℕ) (r : Fin (n + 1)) (x : Fin (n + 2) → L) :
    (∑ σ : Equiv.Perm (Fin (n + 2)),
        Equiv.Perm.sign σ •
          (T r.val (fun k : Fin (r.val + 1) ↦ x (σ (Fin.castLE (by omega) k))) ∘ₗ
            T (n - r.val) (fun k : Fin (n - r.val + 1) ↦ x (σ ⟨r.val + 1 + k.val, by omega⟩)))) =
      (((r.val + 1).factorial * (n - r.val + 1).factorial : ℕ) : ℤ) •
        ∑ I : Finset (Fin (n + 2)),
          if hI : I.card = r.val + 1 then
            have hIc : Iᶜ.card = n - r.val + 1 := by
              rw [Finset.card_compl, Fintype.card_fin, hI]; omega
            unshuffleSign I hI •
              (T r.val (fun k ↦ x (I.orderEmbOfFin hI k)) ∘ₗ
                T (n - r.val) (fun k ↦ x (Iᶜ.orderEmbOfFin hIc k)))
          else 0 := by
  rw [← (unshuffleDecompEquiv r).sum_comp, Fintype.sum_sigma, sum_subtype_eq_sum_dite,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  split_ifs with hI
  · have hIc : Iᶜ.card = n - r.val + 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hI]; omega
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (σ₁ : Equiv.Perm (Fin (r.val + 1))) (σ₂ : Equiv.Perm (Fin (n - r.val + 1))),
        Equiv.Perm.sign (unshuffleDecompEquiv r ⟨⟨I, hI⟩, σ₁, σ₂⟩) •
          (T r.val (fun k ↦ x (unshuffleDecompEquiv r ⟨⟨I, hI⟩, σ₁, σ₂⟩
              (Fin.castLE (by omega) k))) ∘ₗ
            T (n - r.val) (fun k ↦ x (unshuffleDecompEquiv r ⟨⟨I, hI⟩, σ₁, σ₂⟩
              ⟨r.val + 1 + k.val, by omega⟩))) =
        unshuffleSign I hI •
          (T r.val (fun k ↦ x (I.orderEmbOfFin hI k)) ∘ₗ
            T (n - r.val) (fun k ↦ x (Iᶜ.orderEmbOfFin hIc k))) := fun σ₁ σ₂ ↦ by
      have hle : (fun k : Fin (r.val + 1) ↦
          x (unshuffleDecompEquiv r ⟨⟨I, hI⟩, σ₁, σ₂⟩ (Fin.castLE (by omega) k))) =
          (fun k ↦ x (I.orderEmbOfFin hI k)) ∘ σ₁ := by
        ext k
        simp [unshuffleDecompEquiv_apply, Equiv.Perm.mul_apply, blockPerm_castLE,
          unshufflePerm_castLE]
      have hre : (fun k : Fin (n - r.val + 1) ↦
          x (unshuffleDecompEquiv r ⟨⟨I, hI⟩, σ₁, σ₂⟩ ⟨r.val + 1 + k.val, by omega⟩)) =
          (fun k ↦ x (Iᶜ.orderEmbOfFin hIc k)) ∘ σ₂ := by
        ext k
        rw [unshuffleDecompEquiv_apply, Equiv.Perm.mul_apply, blockPerm_add_right]
        let k' : Fin (n + 2 - (r.val + 1)) := ⟨(σ₂ k).val, by omega⟩
        have hk' : (⟨r.val + 1 + (σ₂ k).val, by omega⟩ : Fin (n + 2)) =
            ⟨r.val + 1 + k'.val, by omega⟩ := rfl
        rw [hk', unshufflePerm_add_right]
        exact congrArg x (orderEmbOfFin_val_congr Iᶜ (by omega) _ hIc k' (σ₂ k) rfl)
      rw [hle, hre, AlternatingMap.map_perm, AlternatingMap.map_perm,
        unshuffleDecompEquiv_apply, Equiv.Perm.sign_mul, sign_blockPerm, unshuffleSign_def,
        LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, smul_smul]
      congr 1
      dsimp only
      have hsq1 : Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₁ = 1 := Int.units_mul_self _
      have hsq2 : Equiv.Perm.sign σ₂ * Equiv.Perm.sign σ₂ = 1 := Int.units_mul_self _
      calc
        Equiv.Perm.sign (unshufflePerm I hI) * (Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂) *
            Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂
          = Equiv.Perm.sign (unshufflePerm I hI) *
              (Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₁) *
              (Equiv.Perm.sign σ₂ * Equiv.Perm.sign σ₂) := by ac_rfl
        _ = Equiv.Perm.sign (unshufflePerm I hI) := by rw [hsq1, hsq2, mul_one, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      natCast_zsmul, mul_comm ((r.val + 1).factorial), mul_nsmul]
  · rw [smul_zero]

/-! ### 3. Multilinear extension from basis tuples -/

/-- Additivity of `linfChevalleyTerm T n` in each Lie-algebra slot. -/
theorem linfChevalleyTerm_update_add
    (T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1)))
    (n : ℕ) (x : Fin (n + 2) → L) (k : Fin (n + 2)) (u v : L) :
    linfChevalleyTerm T n (Function.update x k (u + v)) =
      linfChevalleyTerm T n (Function.update x k u) +
        linfChevalleyTerm T n (Function.update x k v) := by
  simp only [linfChevalleyTerm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hij
  · rw [← smul_add]
    congr 1
    let i' : Fin (n + 1) := ⟨i.val, Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)⟩
    have hcase : ∀ (y : Fin (n + 2) → L),
        linfPairTuple y i j hij = Fin.cons ⁅y i, y j⁆ (i'.removeNth (j.removeNth y)) :=
      fun _ ↦ rfl
    rw [hcase, hcase, hcase]
    by_cases hki : k = i
    · subst hki
      have hne : k ≠ j := ne_of_lt hij
      have hrem : ∀ w : L, i'.removeNth (j.removeNth (Function.update x k w)) =
          i'.removeNth (j.removeNth x) := fun w ↦ by
        ext r
        simp only [Fin.removeNth]
        have h1 : j.succAbove (i'.succAbove r) ≠ k := by
          intro heq
          have hj_gt : i'.castSucc < j := Fin.lt_def.mpr (Fin.lt_def.mp hij)
          have hjk : j.succAbove i' = k := by
            rw [Fin.succAbove_of_castSucc_lt j i' hj_gt]; rfl
          rw [← hjk] at heq
          exact Fin.succAbove_ne i' r (Fin.succAbove_right_injective heq)
        exact Function.update_of_ne h1 w x
      have hupd : ∀ w : L,
          Fin.cons (α := fun _ : Fin (n + 1) ↦ L)
              ⁅Function.update x k w k, Function.update x k w j⁆
              (i'.removeNth (j.removeNth (Function.update x k w))) =
            Function.update
              (Fin.cons (α := fun _ : Fin (n + 1) ↦ L) 0 (i'.removeNth (j.removeNth x)))
              0 ⁅w, x j⁆ := fun w ↦ by
        ext r; cases r using Fin.cases with
        | zero => simp [hne.symm]
        | succ r' =>
          rw [Fin.cons_succ, Function.update_of_ne (Fin.succ_ne_zero r'), Fin.cons_succ, hrem w]
      rw [hupd (u + v), hupd u, hupd v, add_lie, AlternatingMap.map_update_add]
    · by_cases hkj : k = j
      · subst hkj
        have hne : i ≠ k := ne_of_lt hij
        have hrem : ∀ w : L, i'.removeNth (k.removeNth (Function.update x k w)) =
            i'.removeNth (k.removeNth x) := fun w ↦ by
          ext r
          simp only [Fin.removeNth]
          exact Function.update_of_ne (Fin.succAbove_ne k _) w x
        have hupd : ∀ w : L,
            Fin.cons (α := fun _ : Fin (n + 1) ↦ L)
                ⁅Function.update x k w i, Function.update x k w k⁆
                (i'.removeNth (k.removeNth (Function.update x k w))) =
              Function.update
                (Fin.cons (α := fun _ : Fin (n + 1) ↦ L) 0 (i'.removeNth (k.removeNth x)))
                0 ⁅x i, w⁆ := fun w ↦ by
          ext r; cases r using Fin.cases with
          | zero => simp [hne]
          | succ r' =>
            rw [Fin.cons_succ, Function.update_of_ne (Fin.succ_ne_zero r'), Fin.cons_succ, hrem w]
        rw [hupd (u + v), hupd u, hupd v, lie_add, AlternatingMap.map_update_add]
      · obtain ⟨k1, hk1⟩ := Fin.exists_succAbove_eq hkj
        have hk1_ne : k1 ≠ i' := by
          intro heq; apply hki
          rw [← hk1, heq,
            Fin.succAbove_of_castSucc_lt j i' (Fin.lt_def.mpr (Fin.lt_def.mp hij))]
          rfl
        obtain ⟨k2, hk2⟩ := Fin.exists_succAbove_eq hk1_ne
        have hupd : ∀ w : L,
            Fin.cons (α := fun _ : Fin (n + 1) ↦ L)
                ⁅Function.update x k w i, Function.update x k w j⁆
                (i'.removeNth (j.removeNth (Function.update x k w))) =
              Function.update
                (Fin.cons (α := fun _ : Fin (n + 1) ↦ L) ⁅x i, x j⁆
                  (i'.removeNth (j.removeNth x))) k2.succ w :=
          fun w ↦ by
            ext r; cases r using Fin.cases with
            | zero =>
              rw [Fin.cons_zero, Function.update_of_ne (Fin.succ_ne_zero k2).symm, Fin.cons_zero,
                Function.update_of_ne (Ne.symm hki), Function.update_of_ne (Ne.symm hkj)]
            | succ r' =>
              simp only [Fin.cons_succ, Fin.removeNth]
              by_cases hr : r' = k2
              · subst hr; rw [hk2, hk1, Function.update_self, Function.update_self]
              · have hne : j.succAbove (i'.succAbove r') ≠ k := by
                  rw [← hk1, ← hk2]
                  exact fun h ↦ hr (Fin.succAbove_right_injective (Fin.succAbove_right_injective h))
                rw [Function.update_of_ne hne, Function.update_of_ne (by simp [hr]), Fin.cons_succ]
                rfl
        rw [hupd (u + v), hupd u, hupd v, AlternatingMap.map_update_add]
  · simp

/-- Scalar homogeneity of `linfChevalleyTerm T n` in each Lie-algebra slot. -/
theorem linfChevalleyTerm_update_smul
    (T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1)))
    (n : ℕ) (x : Fin (n + 2) → L) (k : Fin (n + 2)) (c : R) (u : L) :
    linfChevalleyTerm T n (Function.update x k (c • u)) =
      c • linfChevalleyTerm T n (Function.update x k u) := by
  simp only [linfChevalleyTerm_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hij
  · rw [smul_comm c]
    congr 1
    let i' : Fin (n + 1) := ⟨i.val, Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)⟩
    have hcase : ∀ (y : Fin (n + 2) → L),
        linfPairTuple y i j hij = Fin.cons ⁅y i, y j⁆ (i'.removeNth (j.removeNth y)) :=
      fun _ ↦ rfl
    rw [hcase, hcase]
    by_cases hki : k = i
    · subst hki
      have hne : k ≠ j := ne_of_lt hij
      have hrem : ∀ w : L, i'.removeNth (j.removeNth (Function.update x k w)) =
          i'.removeNth (j.removeNth x) := fun w ↦ by
        ext r
        simp only [Fin.removeNth]
        have h1 : j.succAbove (i'.succAbove r) ≠ k := by
          intro heq
          have hj_gt : i'.castSucc < j := Fin.lt_def.mpr (Fin.lt_def.mp hij)
          have hjk : j.succAbove i' = k := by
            rw [Fin.succAbove_of_castSucc_lt j i' hj_gt]; rfl
          rw [← hjk] at heq
          exact Fin.succAbove_ne i' r (Fin.succAbove_right_injective heq)
        exact Function.update_of_ne h1 w x
      have hupd : ∀ w : L,
          Fin.cons (α := fun _ : Fin (n + 1) ↦ L)
              ⁅Function.update x k w k, Function.update x k w j⁆
              (i'.removeNth (j.removeNth (Function.update x k w))) =
            Function.update
              (Fin.cons (α := fun _ : Fin (n + 1) ↦ L) 0 (i'.removeNth (j.removeNth x)))
              0 ⁅w, x j⁆ := fun w ↦ by
        ext r; cases r using Fin.cases with
        | zero => simp [hne.symm]
        | succ r' =>
          rw [Fin.cons_succ, Function.update_of_ne (Fin.succ_ne_zero r'), Fin.cons_succ, hrem w]
      rw [hupd (c • u), hupd u, smul_lie, AlternatingMap.map_update_smul]
    · by_cases hkj : k = j
      · subst hkj
        have hne : i ≠ k := ne_of_lt hij
        have hrem : ∀ w : L, i'.removeNth (k.removeNth (Function.update x k w)) =
            i'.removeNth (k.removeNth x) := fun w ↦ by
          ext r
          simp only [Fin.removeNth]
          exact Function.update_of_ne (Fin.succAbove_ne k _) w x
        have hupd : ∀ w : L,
            Fin.cons (α := fun _ : Fin (n + 1) ↦ L)
                ⁅Function.update x k w i, Function.update x k w k⁆
                (i'.removeNth (k.removeNth (Function.update x k w))) =
              Function.update
                (Fin.cons (α := fun _ : Fin (n + 1) ↦ L) 0 (i'.removeNth (k.removeNth x)))
                0 ⁅x i, w⁆ := fun w ↦ by
          ext r; cases r using Fin.cases with
          | zero => simp [hne]
          | succ r' =>
            rw [Fin.cons_succ, Function.update_of_ne (Fin.succ_ne_zero r'), Fin.cons_succ, hrem w]
        rw [hupd (c • u), hupd u, lie_smul, AlternatingMap.map_update_smul]
      · obtain ⟨k1, hk1⟩ := Fin.exists_succAbove_eq hkj
        have hk1_ne : k1 ≠ i' := by
          intro heq; apply hki
          rw [← hk1, heq,
            Fin.succAbove_of_castSucc_lt j i' (Fin.lt_def.mpr (Fin.lt_def.mp hij))]
          rfl
        obtain ⟨k2, hk2⟩ := Fin.exists_succAbove_eq hk1_ne
        have hupd : ∀ w : L,
            Fin.cons (α := fun _ : Fin (n + 1) ↦ L)
                ⁅Function.update x k w i, Function.update x k w j⁆
                (i'.removeNth (j.removeNth (Function.update x k w))) =
              Function.update
                (Fin.cons (α := fun _ : Fin (n + 1) ↦ L) ⁅x i, x j⁆
                  (i'.removeNth (j.removeNth x))) k2.succ w :=
          fun w ↦ by
            ext r; cases r using Fin.cases with
            | zero =>
              rw [Fin.cons_zero, Function.update_of_ne (Fin.succ_ne_zero k2).symm, Fin.cons_zero,
                Function.update_of_ne (Ne.symm hki), Function.update_of_ne (Ne.symm hkj)]
            | succ r' =>
              simp only [Fin.cons_succ, Fin.removeNth]
              by_cases hr : r' = k2
              · subst hr; rw [hk2, hk1, Function.update_self, Function.update_self]
              · have hne : j.succAbove (i'.succAbove r') ≠ k := by
                  rw [← hk1, ← hk2]
                  exact fun h ↦ hr (Fin.succAbove_right_injective (Fin.succAbove_right_injective h))
                rw [Function.update_of_ne hne, Function.update_of_ne (by simp [hr]), Fin.cons_succ]
                rfl
        rw [hupd (c • u), hupd u, AlternatingMap.map_update_smul]
  · simp

/-- Additivity of `linfUnshuffleTerm T n` in each Lie-algebra slot. -/
theorem linfUnshuffleTerm_update_add
    (T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1)))
    (n : ℕ) (x : Fin (n + 2) → L) (k : Fin (n + 2)) (u v : L) :
    linfUnshuffleTerm T n (Function.update x k (u + v)) =
      linfUnshuffleTerm T n (Function.update x k u) +
        linfUnshuffleTerm T n (Function.update x k v) := by
  simp only [linfUnshuffleTerm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  split_ifs with hI
  · have hIc : Iᶜ.card = n - r.val + 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hI]; omega
    rw [← smul_add]
    congr 1
    by_cases hkI : k ∈ I
    · have hk_range : k ∈ Set.range (I.orderEmbOfFin hI) := by
        rw [Finset.range_orderEmbOfFin]; exact hkI
      obtain ⟨j, hj⟩ := hk_range
      have hl : ∀ w : L, (fun m ↦ Function.update x k w (I.orderEmbOfFin hI m)) =
          Function.update (fun m ↦ x (I.orderEmbOfFin hI m)) j w := fun w ↦ by
        ext m
        by_cases hm : m = j
        · subst hm; rw [hj, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (fun h ↦ hm ((I.orderEmbOfFin hI).injective (h.trans hj.symm))),
            Function.update_of_ne hm]
      have hr : ∀ w : L, (fun m ↦ Function.update x k w (Iᶜ.orderEmbOfFin hIc m)) =
          fun m ↦ x (Iᶜ.orderEmbOfFin hIc m) := fun w ↦ by
        ext m
        have hne : Iᶜ.orderEmbOfFin hIc m ≠ k := fun h ↦
          (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Iᶜ hIc m)) (h ▸ hkI)
        exact Function.update_of_ne hne w x
      rw [hl (u + v), hl u, hl v, hr (u + v), hr u, hr v, AlternatingMap.map_update_add,
        LinearMap.add_comp]
    · have hkIc : k ∈ Iᶜ := Finset.mem_compl.mpr hkI
      have hk_range : k ∈ Set.range (Iᶜ.orderEmbOfFin hIc) := by
        rw [Finset.range_orderEmbOfFin]; exact hkIc
      obtain ⟨j, hj⟩ := hk_range
      have hl : ∀ w : L, (fun m ↦ Function.update x k w (I.orderEmbOfFin hI m)) =
          fun m ↦ x (I.orderEmbOfFin hI m) := fun w ↦ by
        ext m
        have hne : I.orderEmbOfFin hI m ≠ k := fun h ↦
          hkI (h ▸ Finset.orderEmbOfFin_mem I hI m)
        exact Function.update_of_ne hne w x
      have hr : ∀ w : L, (fun m ↦ Function.update x k w (Iᶜ.orderEmbOfFin hIc m)) =
          Function.update (fun m ↦ x (Iᶜ.orderEmbOfFin hIc m)) j w := fun w ↦ by
        ext m
        by_cases hm : m = j
        · subst hm; rw [hj, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne
              (fun h ↦ hm ((Iᶜ.orderEmbOfFin hIc).injective (h.trans hj.symm))),
            Function.update_of_ne hm]
      rw [hl (u + v), hl u, hl v, hr (u + v), hr u, hr v, AlternatingMap.map_update_add,
        LinearMap.comp_add]
  · simp

/-- Scalar homogeneity of `linfUnshuffleTerm T n` in each Lie-algebra slot. -/
theorem linfUnshuffleTerm_update_smul
    (T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1)))
    (n : ℕ) (x : Fin (n + 2) → L) (k : Fin (n + 2)) (c : R) (u : L) :
    linfUnshuffleTerm T n (Function.update x k (c • u)) =
      c • linfUnshuffleTerm T n (Function.update x k u) := by
  simp only [linfUnshuffleTerm_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun I _ ↦ ?_
  rw [smul_comm c]
  congr 1
  split_ifs with hI
  · have hIc : Iᶜ.card = n - r.val + 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hI]; omega
    rw [smul_comm c]
    congr 1
    by_cases hkI : k ∈ I
    · have hk_range : k ∈ Set.range (I.orderEmbOfFin hI) := by
        rw [Finset.range_orderEmbOfFin]; exact hkI
      obtain ⟨j, hj⟩ := hk_range
      have hl : ∀ w : L, (fun m ↦ Function.update x k w (I.orderEmbOfFin hI m)) =
          Function.update (fun m ↦ x (I.orderEmbOfFin hI m)) j w := fun w ↦ by
        ext m
        by_cases hm : m = j
        · subst hm; rw [hj, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (fun h ↦ hm ((I.orderEmbOfFin hI).injective (h.trans hj.symm))),
            Function.update_of_ne hm]
      have hr : ∀ w : L, (fun m ↦ Function.update x k w (Iᶜ.orderEmbOfFin hIc m)) =
          fun m ↦ x (Iᶜ.orderEmbOfFin hIc m) := fun w ↦ by
        ext m
        have hne : Iᶜ.orderEmbOfFin hIc m ≠ k := fun h ↦
          (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Iᶜ hIc m)) (h ▸ hkI)
        exact Function.update_of_ne hne w x
      rw [hl (c • u), hl u, hr (c • u), hr u, AlternatingMap.map_update_smul, LinearMap.smul_comp]
    · have hkIc : k ∈ Iᶜ := Finset.mem_compl.mpr hkI
      have hk_range : k ∈ Set.range (Iᶜ.orderEmbOfFin hIc) := by
        rw [Finset.range_orderEmbOfFin]; exact hkIc
      obtain ⟨j, hj⟩ := hk_range
      have hl : ∀ w : L, (fun m ↦ Function.update x k w (I.orderEmbOfFin hI m)) =
          fun m ↦ x (I.orderEmbOfFin hI m) := fun w ↦ by
        ext m
        have hne : I.orderEmbOfFin hI m ≠ k := fun h ↦
          hkI (h ▸ Finset.orderEmbOfFin_mem I hI m)
        exact Function.update_of_ne hne w x
      have hr : ∀ w : L, (fun m ↦ Function.update x k w (Iᶜ.orderEmbOfFin hIc m)) =
          Function.update (fun m ↦ x (Iᶜ.orderEmbOfFin hIc m)) j w := fun w ↦ by
        ext m
        by_cases hm : m = j
        · subst hm; rw [hj, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne
              (fun h ↦ hm ((Iᶜ.orderEmbOfFin hIc).injective (h.trans hj.symm))),
            Function.update_of_ne hm]
      rw [hl (c • u), hl u, hr (c • u), hr u, AlternatingMap.map_update_smul, LinearMap.comp_smul]
  · simp

/-- A multilinear map `D : (Fin m → L) → R` vanishes everywhere if it vanishes on all
tuples of elements from a finite basis `bL`. -/
theorem multilinear_zero_of_basis {ι₁ : Type*} [Finite ι₁]
    (bL : Module.Basis ι₁ R L) {m : ℕ} (F : (Fin m → L) → Module.End R M)
    (hadd : ∀ x k u v, F (Function.update x k (u + v)) =
      F (Function.update x k u) + F (Function.update x k v))
    (hsmul : ∀ x k (c : R) u, F (Function.update x k (c • u)) = c • F (Function.update x k u))
    (hbasis : ∀ a : Fin m → ι₁, F (fun k ↦ bL (a k)) = 0) :
    ∀ x : Fin m → L, F x = 0 := by
  cases nonempty_fintype ι₁
  have hzero : ∀ x k, F (Function.update x k 0) = 0 := fun x k ↦ by
    have h := hsmul x k 0 0
    simp only [zero_smul] at h
    exact h
  have hsum : ∀ (x : Fin m → L) (k : Fin m) (s : Finset ι₁) (g : ι₁ → L),
      F (Function.update x k (∑ i ∈ s, g i)) = ∑ i ∈ s, F (Function.update x k (g i)) := by
    classical
    intro x k s g
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  have hrec : ∀ (r : ℕ), r ≤ m → ∀ x : Fin m → L,
      (∀ k : Fin m, r ≤ k.val → ∃ a : ι₁, x k = bL a) → F x = 0 := by
    intro r
    induction r with
    | zero =>
      intro _ x hx
      let a : Fin m → ι₁ := fun k ↦ Classical.choose (hx k (Nat.zero_le _))
      have heq : x = fun k ↦ bL (a k) := funext fun k ↦ Classical.choose_spec (hx k (Nat.zero_le _))
      rw [heq]; exact hbasis a
    | succ r ih =>
      intro hr x hx
      let k₀ : Fin m := ⟨r, by omega⟩
      have hrepr : x k₀ = ∑ a : ι₁, bL.repr (x k₀) a • bL a := (bL.sum_repr (x k₀)).symm
      have hupd : x = Function.update x k₀ (∑ a : ι₁, bL.repr (x k₀) a • bL a) := by
        rw [← hrepr, Function.update_eq_self]
      rw [hupd, hsum]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [hsmul, ih (by omega) (Function.update x k₀ (bL a)) fun k hk ↦ ?_, smul_zero]
      by_cases hkk : k = k₀
      · subst hkk; exact ⟨a, by simp⟩
      · have hgt : r + 1 ≤ k.val := by
          have : k.val ≠ r := fun h ↦ hkk (Fin.ext h)
          omega
        simpa [Function.update_of_ne hkk] using hx k hgt
  intro x
  exact hrec m le_rfl x fun k hk ↦ absurd k.isLt (not_lt_of_ge hk)


end LInfinityModuleExtraction

end DifferentialGraded
