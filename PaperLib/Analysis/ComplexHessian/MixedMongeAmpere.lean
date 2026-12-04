/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ComplexHessian.BedfordTaylor
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Complex.LeviForm
import TauCeti.Analysis.Complex.QuadraticLeviForm
import TauCeti.Analysis.Complex.Wirtinger.LeviForm

/-!
# Polarized Complex Monge–Ampère Forms and Wirtinger Piola Integration by Parts

Multilinear and differential identities for the Bedford–Taylor complex Monge–Ampère operator on
`EuclideanSpace ℂ (Fin n)`:

1. **Polarized matrix determinants and cofactors**: `Complex.polarizedDet` and
   `Complex.polarizedCofactor`, permutation symmetry, self-evaluation (`n! det A`), determinant
   multiplication `polarizedDet (fun r ↦ A * M r * B) = det A * det B * polarizedDet M`,
   Hermitian reality, positive semidefinite nonnegativity (`polarizedDet_re_nonneg_of_posSemidef`),
   and Loewner monotonicity.
2. **Coordinate Wirtinger calculus and Piola integration by parts**: `Complex.coordWderiv` and
   `Complex.coordConjWderiv`, divergence-free cofactor identities, and the two-step integration by
   parts formula `Complex.integral_polarizedDet_leviMatrix_eq_swap` exchanging a compactly
   supported `C²` test function `χ` with any `C²` slot of a mixed complex Hessian.

## Main declarations

* `Complex.polarizedDet`, `Complex.polarizedDet_def`, `Complex.polarizedDet_perm`,
  `Complex.polarizedDet_self`, `Complex.polarizedDet_mul`,
  `Complex.polarizedDet_im_eq_zero_of_isHermitian`, `Complex.polarizedDet_re_nonneg_of_posSemidef`,
  `Complex.polarizedDet_re_le_of_sub_posSemidef`, `Complex.abs_polarizedDet_re_update_le`,
  `Complex.polarizedCofactor`, `Complex.polarizedCofactor_def`,
  `Complex.polarizedDet_eq_sum_polarizedCofactor`.
* `Complex.coordWderiv`, `Complex.coordConjWderiv`, `Complex.coordWderiv_coordConjWderiv_ofReal`,
  `Complex.coordConjWderiv_coordWderiv_ofReal`, `Complex.integral_polarizedDet_leviMatrix_eq_swap`.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Filter Function Matrix MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ComplexOrder ContDiff Convolution ENNReal InnerProductSpace Topology

namespace Complex

/-! ### Polarized Determinants and Cofactors -/

section PolarizedDeterminant

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Polarized determinant (mixed permanent-determinant pairing) of an indexed family
`M : ι → Matrix ι ι ℂ` of complex `ι × ι` matrices, generalizing `(|ι|)! * det A`. -/
def polarizedDet (M : ι → Matrix ι ι ℂ) : ℂ :=
  ∑ σ : Equiv.Perm ι, ∑ π : Equiv.Perm ι,
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) *
      ∏ r : ι, M r (σ r) (π r)

/-- Explicit unfolding of `Complex.polarizedDet`. -/
theorem polarizedDet_def (M : ι → Matrix ι ι ℂ) :
    polarizedDet M = ∑ σ : Equiv.Perm ι, ∑ π : Equiv.Perm ι,
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) *
        ∏ r : ι, M r (σ r) (π r) := rfl

/-- The polarized determinant of the zero family vanishes when `ι` is nonempty. -/
@[simp]
theorem polarizedDet_zero [Nonempty ι] : polarizedDet (0 : ι → Matrix ι ι ℂ) = 0 := by
  simp [polarizedDet_def]

/-- Updating any slot of `polarizedDet` with the zero matrix gives `0`. -/
@[simp]
theorem polarizedDet_update_zero (M : ι → Matrix ι ι ℂ) (r₀ : ι) :
    polarizedDet (Function.update M r₀ 0) = 0 := by
  simp only [polarizedDet_def]
  refine Finset.sum_eq_zero fun σ _ ↦ Finset.sum_eq_zero fun π _ ↦ ?_
  have h0 : (∏ r : ι, Function.update M r₀ 0 r (σ r) (π r)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp)
  rw [h0, mul_zero]

/-- Polarized determinant is symmetric under permuting matrix slots. -/
theorem polarizedDet_perm (M : ι → Matrix ι ι ℂ) (τ : Equiv.Perm ι) :
    polarizedDet (M ∘ τ) = polarizedDet M := by
  simp only [polarizedDet_def, Function.comp_apply]
  refine (Equiv.sum_comp (Equiv.mulRight τ) _).symm.trans ?_
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  refine (Equiv.sum_comp (Equiv.mulRight τ) _).symm.trans ?_
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp only [Equiv.coe_mulRight]
  have hprod : (∏ r : ι, M (τ r) ((σ * τ) r) ((π * τ) r)) = ∏ r : ι, M r (σ r) (π r) := by
    simpa [Equiv.Perm.mul_apply] using Equiv.prod_comp τ (fun r ↦ M r (σ r) (π r))
  have hsq : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  have hs : ((Equiv.Perm.sign (σ * τ) : ℤ) : ℂ) * ((Equiv.Perm.sign (π * τ) : ℤ) : ℂ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) := by
    simp only [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
    calc ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ))
        = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) *
            (((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) := by ring
      _ = _ := by rw [hsq, mul_one]
  rw [hprod, hs]

/-- On identical matrix slots `(fun _ ↦ A)`, `polarizedDet` equals `(|ι|)! * A.det`. -/
theorem polarizedDet_self (A : Matrix ι ι ℂ) :
    polarizedDet (fun _ : ι ↦ A) = (Nat.factorial (Fintype.card ι) : ℂ) * A.det := by
  simp only [polarizedDet_def]
  have hinner : ∀ σ : Equiv.Perm ι, (∑ π : Equiv.Perm ι,
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) *
        ∏ r : ι, A (σ r) (π r)) = A.det := fun σ ↦ by
    refine (Equiv.sum_comp (Equiv.mulRight σ) _).symm.trans ?_
    have hrew : ∀ ρ : Equiv.Perm ι,
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign ((Equiv.mulRight σ) ρ) : ℤ) : ℂ) *
          ∏ r : ι, A (σ r) (((Equiv.mulRight σ) ρ) r) =
          ((Equiv.Perm.sign ρ : ℤ) : ℂ) * ∏ r : ι, A r (ρ r) := fun ρ ↦ by
      simp only [Equiv.coe_mulRight]
      have hprod : (∏ r : ι, A (σ r) ((ρ * σ) r)) = ∏ r : ι, A r (ρ r) := by
        simpa [Equiv.Perm.mul_apply] using Equiv.prod_comp σ (fun r ↦ A r (ρ r))
      have hsq : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hprod, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
      calc ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            (((Equiv.Perm.sign ρ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
              ∏ r : ι, A r (ρ r)
          = (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
              ((Equiv.Perm.sign ρ : ℤ) : ℂ) * ∏ r : ι, A r (ρ r) := by ring
        _ = _ := by rw [hsq, one_mul]
    simp_rw [hrew]
    rw [← Matrix.det_transpose A, Matrix.det_apply']
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    simp [Matrix.transpose_apply]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- The polarized determinant of the constant family `(fun _ ↦ 1)` is `(|ι|)!`. -/
@[simp]
theorem polarizedDet_one :
    polarizedDet (fun _ : ι ↦ (1 : Matrix ι ι ℂ)) = (Nat.factorial (Fintype.card ι) : ℂ) := by
  rw [polarizedDet_self, Matrix.det_one, mul_one]

private lemma sum_fun_eq_sum_perm (F : (ι → ι) → ℂ)
    (hF : ∀ f : ι → ι, ¬ Function.Injective f → F f = 0) :
    (∑ f : ι → ι, F f) = ∑ α : Equiv.Perm ι, F α := by
  classical
  have hinj : Function.Injective (fun α : Equiv.Perm ι ↦ (α : ι → ι)) :=
    fun _ _ h ↦ DFunLike.coe_injective h
  rw [← Finset.sum_image (f := F) (s := (Finset.univ : Finset (Equiv.Perm ι)))
    (g := fun α : Equiv.Perm ι ↦ (α : ι → ι)) (fun _ _ _ _ h ↦ hinj h)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun f _ hf ↦ hF f fun hfinj ↦ hf ?_).symm
  refine Finset.mem_image.mpr ⟨Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩), Finset.mem_univ _, ?_⟩
  ext x; rfl

/-- Left-right matrix multiplication law:
`polarizedDet (fun r ↦ A * M r * B) = A.det * B.det * polarizedDet M`. -/
theorem polarizedDet_mul (A B : Matrix ι ι ℂ) (M : ι → Matrix ι ι ℂ) :
    polarizedDet (fun r ↦ A * M r * B) = A.det * B.det * polarizedDet M := by
  classical
  have hentry : ∀ (σ π : Equiv.Perm ι),
      (∏ r : ι, (A * M r * B) (σ r) (π r)) =
        ∑ f : ι → ι, ∑ g : ι → ι, ∏ r : ι,
          A (σ r) (f r) * M r (f r) (g r) * B (g r) (π r) := fun σ π ↦ by
    have hmul : ∀ r : ι, (A * M r * B) (σ r) (π r) =
        ∑ p : ι, ∑ q : ι, A (σ r) p * M r p q * B q (π r) := fun r ↦ by
      simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    simp_rw [hmul, Fintype.prod_sum]
  simp only [polarizedDet_def, hentry]
  have houter : ∀ σ π : Equiv.Perm ι,
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) *
        ∑ f : ι → ι, ∑ g : ι → ι, ∏ r : ι, A (σ r) (f r) * M r (f r) (g r) * B (g r) (π r) =
      ∑ f : ι → ι, ∑ g : ι → ι,
        ((∏ r : ι, M r (f r) (g r)) *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : ι, A (σ r) (f r)) *
          (((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ r : ι, B (g r) (π r))) := fun σ π ↦ by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
    simp only [Finset.prod_mul_distrib]; ring
  simp_rw [houter]
  have hswap0 : (∑ σ : Equiv.Perm ι, ∑ π : Equiv.Perm ι, ∑ f : ι → ι, ∑ g : ι → ι,
      (∏ r : ι, M r (f r) (g r)) *
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : ι, A (σ r) (f r)) *
        (((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ r : ι, B (g r) (π r))) =
      ∑ σ : Equiv.Perm ι, ∑ f : ι → ι, ∑ π : Equiv.Perm ι, ∑ g : ι → ι,
        (∏ r : ι, M r (f r) (g r)) *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : ι, A (σ r) (f r)) *
          (((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ r : ι, B (g r) (π r)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap0]
  have hcol : ∀ f : ι → ι, ¬ Function.Injective f →
      (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : ι, A (σ r) (f r)) = 0 := by
    intro f hni
    obtain ⟨r₁, r₂, hfeq, hne⟩ := Function.not_injective_iff.mp hni
    let C : Matrix ι ι ℂ := Matrix.of fun i j ↦ A i (f j)
    have hdet : C.det = ∑ σ : Equiv.Perm ι,
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : ι, A (σ r) (f r) := by
      simpa [C] using Matrix.det_apply' C
    rw [← hdet]
    exact Matrix.det_zero_of_column_eq hne fun k ↦ by simp [C, hfeq]
  have hrow : ∀ g : ι → ι, ¬ Function.Injective g →
      (∑ π : Equiv.Perm ι, ((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ r : ι, B (g r) (π r)) = 0 := by
    intro g hni
    obtain ⟨r₁, r₂, hgeq, hne⟩ := Function.not_injective_iff.mp hni
    let R : Matrix ι ι ℂ := Matrix.of fun i j ↦ B (g j) i
    have hdet : R.det = ∑ π : Equiv.Perm ι,
        ((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ r : ι, B (g r) (π r) := by
      simpa [R] using Matrix.det_apply' R
    rw [← hdet]
    exact Matrix.det_zero_of_column_eq hne fun k ↦ by simp [R, hgeq]
  have hfact : ∀ f g : ι → ι,
      (∑ σ : Equiv.Perm ι, ∑ π : Equiv.Perm ι,
        (∏ r : ι, M r (f r) (g r)) *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : ι, A (σ r) (f r)) *
          (((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ r : ι, B (g r) (π r))) =
      (∏ r : ι, M r (f r) (g r)) *
        (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : ι, A (σ r) (f r)) *
        (∑ π : Equiv.Perm ι, ((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ r : ι, B (g r) (π r)) := by
    intro f g
    calc ∑ σ : Equiv.Perm ι, ∑ π : Equiv.Perm ι,
          (∏ r : ι, M r (f r) (g r)) *
            (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : ι, A (σ r) (f r)) *
            (((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ r : ι, B (g r) (π r))
        = ∑ σ : Equiv.Perm ι, ((∏ r : ι, M r (f r) (g r)) *
            (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : ι, A (σ r) (f r))) *
            (∑ π : Equiv.Perm ι, ((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ r : ι, B (g r) (π r)) :=
          Finset.sum_congr rfl fun σ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (∑ σ : Equiv.Perm ι, (∏ r : ι, M r (f r) (g r)) *
            (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : ι, A (σ r) (f r))) *
            (∑ π : Equiv.Perm ι, ((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ r : ι, B (g r) (π r)) :=
          (Finset.sum_mul _ _ _).symm
      _ = _ := by rw [← Finset.mul_sum]
  have hswap1 : (∑ σ : Equiv.Perm ι, ∑ f : ι → ι, ∑ π : Equiv.Perm ι, ∑ g : ι → ι,
      (∏ r : ι, M r (f r) (g r)) *
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : ι, A (σ r) (f r)) *
        (((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ r : ι, B (g r) (π r))) =
      ∑ f : ι → ι, ∑ g : ι → ι, ∑ σ : Equiv.Perm ι, ∑ π : Equiv.Perm ι,
        (∏ r : ι, M r (f r) (g r)) *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : ι, A (σ r) (f r)) *
          (((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ r : ι, B (g r) (π r)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hinner : ∀ σ : Equiv.Perm ι, (∑ π : Equiv.Perm ι, ∑ g : ι → ι,
        (∏ r : ι, M r (f r) (g r)) *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : ι, A (σ r) (f r)) *
          (((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ r : ι, B (g r) (π r))) =
        ∑ g : ι → ι, ∑ π : Equiv.Perm ι,
          (∏ r : ι, M r (f r) (g r)) *
            (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : ι, A (σ r) (f r)) *
            (((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ r : ι, B (g r) (π r)) := fun _ ↦ Finset.sum_comm
    simp_rw [hinner]
    exact Finset.sum_comm
  rw [hswap1]
  simp_rw [hfact]
  rw [sum_fun_eq_sum_perm _ fun f hf ↦ by simp [hcol f hf]]
  have hpermA : ∀ α : Equiv.Perm ι,
      (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : ι, A (σ r) (α r)) =
        ((Equiv.Perm.sign α : ℤ) : ℂ) * A.det := fun α ↦ by
    have hprod : ∀ σ : Equiv.Perm ι,
        (∏ r : ι, A (σ r) (α r)) = ∏ r : ι, A (σ (α.symm r)) r := fun σ ↦ by
      simpa using (Equiv.prod_comp α.symm (fun r ↦ A (σ r) (α r))).symm
    simp_rw [hprod]
    refine (Equiv.sum_comp (Equiv.mulRight α) _).symm.trans ?_
    simp only [Equiv.coe_mulRight]
    simp_rw [Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Equiv.Perm.sign_mul,
      Units.val_mul, Int.cast_mul]
    rw [Matrix.det_apply', Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by ring
  have hpermB : ∀ β : Equiv.Perm ι,
      (∑ π : Equiv.Perm ι, ((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ r : ι, B (β r) (π r)) =
        ((Equiv.Perm.sign β : ℤ) : ℂ) * B.det := fun β ↦ by
    have hprod : ∀ π : Equiv.Perm ι,
        (∏ r : ι, B (β r) (π r)) = ∏ r : ι, B r (π (β.symm r)) := fun π ↦ by
      simpa using (Equiv.prod_comp β.symm (fun r ↦ B (β r) (π r))).symm
    simp_rw [hprod]
    refine (Equiv.sum_comp (Equiv.mulRight β) _).symm.trans ?_
    simp only [Equiv.coe_mulRight]
    simp_rw [Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Equiv.Perm.sign_mul,
      Units.val_mul, Int.cast_mul]
    rw [← Matrix.det_transpose B, Matrix.det_apply']
    simp only [Matrix.transpose_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ ↦ by ring
  have hL : (∑ α : Equiv.Perm ι, ∑ g : ι → ι, (∏ r : ι, M r (α r) (g r)) *
      (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : ι, A (σ r) (α r)) *
      (∑ π : Equiv.Perm ι, ((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ r : ι, B (g r) (π r))) =
      ∑ α : Equiv.Perm ι, ∑ β : Equiv.Perm ι,
        (∏ r : ι, M r (α r) (β r)) *
          (((Equiv.Perm.sign α : ℤ) : ℂ) * A.det) *
          (((Equiv.Perm.sign β : ℤ) : ℂ) * B.det) := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [sum_fun_eq_sum_perm _ fun g hg ↦ by simp [hrow g hg]]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [hpermA α, hpermB β]
  rw [hL]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring

/-- The `(r₀, i, j)` polarized cofactor matrix of `M : ι → Matrix ι ι ℂ`. -/
def polarizedCofactor (M : ι → Matrix ι ι ℂ) (r₀ : ι) (i j : ι) : ℂ :=
  ∑ σ : Equiv.Perm ι, ∑ π : Equiv.Perm ι,
    if σ r₀ = i ∧ π r₀ = j then
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) *
        ∏ r ∈ Finset.univ.erase r₀, M r (σ r) (π r)
    else 0

/-- Explicit unfolding of `Complex.polarizedCofactor`. -/
theorem polarizedCofactor_def (M : ι → Matrix ι ι ℂ) (r₀ : ι) (i j : ι) :
    polarizedCofactor M r₀ i j = ∑ σ : Equiv.Perm ι, ∑ π : Equiv.Perm ι,
      if σ r₀ = i ∧ π r₀ = j then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) *
          ∏ r ∈ Finset.univ.erase r₀, M r (σ r) (π r)
      else 0 := rfl

/-- `polarizedCofactor M r₀` is invariant under replacing slot `r₀`. -/
@[simp]
theorem polarizedCofactor_update (M : ι → Matrix ι ι ℂ) (r₀ : ι) (A : Matrix ι ι ℂ) (i j : ι) :
    polarizedCofactor (Function.update M r₀ A) r₀ i j = polarizedCofactor M r₀ i j := by
  simp only [polarizedCofactor_def]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun π _ ↦ ?_
  split_ifs with h
  · congr 1
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  · rfl

/-- Cofactor expansion of `polarizedDet M` along matrix slot `r₀`. -/
theorem polarizedDet_eq_sum_polarizedCofactor (M : ι → Matrix ι ι ℂ) (r₀ : ι) :
    polarizedDet M = ∑ i : ι, ∑ j : ι, M r₀ i j * polarizedCofactor M r₀ i j := by
  simp only [polarizedDet_def, polarizedCofactor_def, Finset.mul_sum]
  have h1 : ∀ σ : Equiv.Perm ι,
      (∑ π : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) *
        ∏ r : ι, M r (σ r) (π r)) =
      ∑ π : Equiv.Perm ι, ∑ i : ι, ∑ j : ι, M r₀ i j *
        if σ r₀ = i ∧ π r₀ = j then
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) *
            ∏ r ∈ Finset.univ.erase r₀, M r (σ r) (π r)
        else 0 := fun σ ↦ by
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hcol : (∑ i : ι, ∑ j : ι, M r₀ i j *
        if σ r₀ = i ∧ π r₀ = j then
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) *
            ∏ r ∈ Finset.univ.erase r₀, M r (σ r) (π r)
        else 0) =
        M r₀ (σ r₀) (π r₀) * (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) *
          ∏ r ∈ Finset.univ.erase r₀, M r (σ r) (π r)) := by
      have hi1 : ∀ i : ι, (∑ j : ι, M r₀ i j *
          if σ r₀ = i ∧ π r₀ = j then
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) *
              ∏ r ∈ Finset.univ.erase r₀, M r (σ r) (π r)
          else 0) =
          if σ r₀ = i then M r₀ i (π r₀) * (((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ((Equiv.Perm.sign π : ℤ) : ℂ) *
            ∏ r ∈ Finset.univ.erase r₀, M r (σ r) (π r)) else 0 := fun i ↦ by
        by_cases hi : σ r₀ = i <;> simp [hi]
      simp_rw [hi1]
      simp
    rw [hcol, ← Finset.mul_prod_erase Finset.univ (fun r ↦ M r (σ r) (π r)) (Finset.mem_univ r₀)]
    ring
  simp_rw [h1]
  have h2 : ∀ σ : Equiv.Perm ι, (∑ π : Equiv.Perm ι, ∑ i : ι, ∑ j : ι, M r₀ i j *
      if σ r₀ = i ∧ π r₀ = j then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) *
          ∏ r ∈ Finset.univ.erase r₀, M r (σ r) (π r)
      else 0) =
      ∑ i : ι, ∑ j : ι, ∑ π : Equiv.Perm ι, M r₀ i j *
        if σ r₀ = i ∧ π r₀ = j then
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) *
            ∏ r ∈ Finset.univ.erase r₀, M r (σ r) (π r)
        else 0 := fun σ ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Finset.sum_comm

/-- Additivity of `polarizedDet` in slot `r₀`. -/
theorem polarizedDet_update_add (M : ι → Matrix ι ι ℂ) (r₀ : ι) (A B : Matrix ι ι ℂ) :
    polarizedDet (Function.update M r₀ (A + B)) =
      polarizedDet (Function.update M r₀ A) + polarizedDet (Function.update M r₀ B) := by
  simp only [polarizedDet_eq_sum_polarizedCofactor _ r₀, Function.update_self,
    polarizedCofactor_update, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Subtraction of `polarizedDet` in slot `r₀`. -/
theorem polarizedDet_update_sub (M : ι → Matrix ι ι ℂ) (r₀ : ι) (A B : Matrix ι ι ℂ) :
    polarizedDet (Function.update M r₀ A) - polarizedDet (Function.update M r₀ B) =
      polarizedDet (Function.update M r₀ (A - B)) := by
  have h := polarizedDet_update_add M r₀ (A - B) B
  rw [sub_add_cancel] at h
  exact (eq_sub_of_add_eq h.symm).symm

/-- Scalar homogeneity of `polarizedDet` in slot `r₀`. -/
theorem polarizedDet_update_smul (M : ι → Matrix ι ι ℂ) (r₀ : ι) (c : ℂ) (A : Matrix ι ι ℂ) :
    polarizedDet (Function.update M r₀ (c • A)) =
      c * polarizedDet (Function.update M r₀ A) := by
  simp only [polarizedDet_eq_sum_polarizedCofactor _ r₀, Function.update_self,
    polarizedCofactor_update, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma fin_sum_sub_succ : ∀ {n : ℕ} (f : Fin (n + 1) → ℂ),
    ∑ r : Fin n, (f r.succ - f r.castSucc) = f (Fin.last n) - f 0
  | 0, f => by simp
  | n + 1, f => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.succ_castSucc]
      rw [fin_sum_sub_succ (fun k : Fin (n + 1) ↦ f k.castSucc),
        Fin.succ_last, Fin.castSucc_zero]
      ring

/-- Telescoping difference identity for `polarizedDet (fun _ ↦ A) - polarizedDet (fun _ ↦ B)`. -/
theorem polarizedDet_self_sub_self {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    polarizedDet (fun _ : Fin n ↦ A) - polarizedDet (fun _ : Fin n ↦ B) =
      ∑ r₀ : Fin n, polarizedDet (fun r : Fin n ↦
        if r.val < r₀.val then A else if r = r₀ then A - B else B) := by
  let step (k : Fin (n + 1)) (r : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
    if r.val < k.val then A else B
  have htele : ∑ r₀ : Fin n,
      (polarizedDet (step r₀.succ) - polarizedDet (step r₀.castSucc)) =
      polarizedDet (step (Fin.last n)) - polarizedDet (step 0) :=
    fin_sum_sub_succ (fun k ↦ polarizedDet (step k))
  have h0 : step 0 = fun _ ↦ B := by ext r i j; simp [step]
  have hlast : step (Fin.last n) = fun _ ↦ A := by
    ext r i j; simp [step, r.isLt]
  rw [h0, hlast] at htele
  rw [← htele]
  refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
  let base : Fin n → Matrix (Fin n) (Fin n) ℂ :=
    fun r ↦ if r.val < r₀.val then A else B
  have hsucc : step r₀.succ = Function.update base r₀ A := by
    ext r i j
    by_cases hr : r = r₀
    · subst hr; simp [step]
    · rw [Function.update_of_ne hr]
      have hiff : r.val < r₀.succ.val ↔ r.val < r₀.val := by
        rw [Fin.val_succ]; omega
      simp only [step, base, hiff]
  have hcast : step r₀.castSucc = Function.update base r₀ B := by
    ext r i j
    by_cases hr : r = r₀
    · subst hr; simp [step]
    · simp [step, base, hr]
  rw [hsucc, hcast, polarizedDet_update_sub]
  congr 1
  ext r i j
  by_cases hr : r = r₀
  · subst hr; simp
  · rw [Function.update_of_ne hr]
    dsimp only [base]
    split_ifs <;> rfl

/-- Reality of `polarizedDet M` when all slots `M r` are Hermitian. -/
theorem polarizedDet_im_eq_zero_of_isHermitian {M : ι → Matrix ι ι ℂ}
    (hM : ∀ r, (M r).IsHermitian) : (polarizedDet M).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  simp only [polarizedDet_def, map_sum, map_mul, map_prod, map_intCast]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  have hent : ∀ r : ι, (starRingEnd ℂ) (M r (σ r) (π r)) = M r (π r) (σ r) := fun r ↦
    (hM r).apply (π r) (σ r)
  simp_rw [hent]
  ring

/-- Nonnegativity of `(polarizedDet M).re` on `Fin n` when all matrices `M r` are positive
semidefinite. -/
theorem polarizedDet_re_nonneg_of_posSemidef_fin : ∀ {n : ℕ}
    {M : Fin n → Matrix (Fin n) (Fin n) ℂ},
    (∀ r, (M r).PosSemidef) → 0 ≤ (polarizedDet M).re
  | 0, M, _ => by
      have : polarizedDet M = 1 := by simp [polarizedDet_def]
      simp [this]
  | n + 1, M, hM => by
      have h0 : (M 0).IsHermitian := (hM 0).isHermitian
      let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := h0.eigenvectorUnitary
      have hU_mem := h0.eigenvectorUnitary.2
      have hU_mul : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
      let M' : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
        fun r ↦ star U * M r * U
      have hdet_eq : polarizedDet M' = polarizedDet M := by
        rw [polarizedDet_mul]
        have hdetU : (star U).det * U.det = 1 := by
          rw [← Matrix.det_mul, hU_mul, Matrix.det_one]
        rw [hdetU, one_mul]
      have hM'0 : M' 0 = Matrix.diagonal fun k ↦ (h0.eigenvalues k : ℂ) := by
        have hspec : M 0 = U * Matrix.diagonal (fun k ↦
            (h0.eigenvalues k : ℂ)) * star U := by
          simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using
            h0.spectral_theorem
        calc M' 0 = star U * M 0 * U := rfl
          _ = star U * (U * Matrix.diagonal (fun k ↦
              (h0.eigenvalues k : ℂ)) * star U) * U := by
              conv_lhs => rw [hspec]
          _ = (star U * U) * Matrix.diagonal (fun k ↦
                (h0.eigenvalues k : ℂ)) * (star U * U) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal fun k ↦ (h0.eigenvalues k : ℂ) := by
              rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
      have hM'_psd : ∀ r, (M' r).PosSemidef := fun r ↦ by
        simpa [M', Matrix.star_eq_conjTranspose] using (hM r).conjTranspose_mul_mul_same U
      rw [← hdet_eq]
      simp only [polarizedDet_def]
      have hrew : (∑ σ : Equiv.Perm (Fin (n + 1)), ∑ π : Equiv.Perm (Fin (n + 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) *
            ∏ r : Fin (n + 1), M' r (σ r) (π r)) =
          ∑ k : Fin (n + 1), (h0.eigenvalues k : ℂ) *
            polarizedDet (fun r : Fin n ↦
              (M' r.succ).submatrix (fun i : Fin n ↦ Equiv.swap 0 k i.succ)
                (fun i : Fin n ↦ Equiv.swap 0 k i.succ)) := by
        refine (Equiv.sum_comp Equiv.Perm.decomposeFin.symm _).symm.trans ?_
        rw [Fintype.sum_prod_type]
        have hinner : (∑ x : Fin (n + 1), ∑ y : Equiv.Perm (Fin n),
            ∑ π : Equiv.Perm (Fin (n + 1)),
              ((Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (x, y)) : ℤ) : ℂ) *
              ((Equiv.Perm.sign π : ℤ) : ℂ) *
              ∏ r : Fin (n + 1), M' r (Equiv.Perm.decomposeFin.symm (x, y) r) (π r)) =
            ∑ x : Fin (n + 1), ∑ y : Equiv.Perm (Fin n),
            ∑ q : Fin (n + 1), ∑ f : Equiv.Perm (Fin n),
              ((Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (x, y)) : ℤ) : ℂ) *
              ((Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (q, f)) : ℤ) : ℂ) *
              ∏ r : Fin (n + 1), M' r (Equiv.Perm.decomposeFin.symm (x, y) r)
                (Equiv.Perm.decomposeFin.symm (q, f) r) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            (Equiv.sum_comp Equiv.Perm.decomposeFin.symm _).symm.trans (Fintype.sum_prod_type _)
        rw [hinner]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hdiag_q : (∑ e : Equiv.Perm (Fin n), ∑ q : Fin (n + 1), ∑ f : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (k, e)) : ℤ) : ℂ) *
            ((Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (q, f)) : ℤ) : ℂ) *
            ∏ r : Fin (n + 1), M' r (Equiv.Perm.decomposeFin.symm (k, e) r)
              (Equiv.Perm.decomposeFin.symm (q, f) r)) =
            ∑ e : Equiv.Perm (Fin n), ∑ f : Equiv.Perm (Fin n),
              ((Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (k, e)) : ℤ) : ℂ) *
              ((Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (k, f)) : ℤ) : ℂ) *
              ∏ r : Fin (n + 1), M' r (Equiv.Perm.decomposeFin.symm (k, e) r)
                (Equiv.Perm.decomposeFin.symm (k, f) r) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          refine Finset.sum_eq_single k (fun q _ hqk ↦ ?_) (by simp)
          refine Finset.sum_eq_zero fun f _ ↦ ?_
          rw [Fin.prod_univ_succ]
          simp [hM'0, hqk.symm]
        rw [hdiag_q]
        simp only [polarizedDet_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
        rw [Fin.prod_univ_succ]
        simp only [Equiv.Perm.decomposeFin_symm_apply_zero,
          Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.Perm.decomposeFin.symm_sign,
          hM'0, Matrix.diagonal_apply_eq, Matrix.submatrix_apply]
        set u : ℤˣ := if k = 0 then 1 else -1
        have hsq : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
          rcases Int.units_eq_one_or u with h | h <;> simp [h]
        simp only [Units.val_mul, Int.cast_mul]
        calc ((u : ℤ) : ℂ) * ((Equiv.Perm.sign e : ℤ) : ℂ) *
              (((u : ℤ) : ℂ) * ((Equiv.Perm.sign f : ℤ) : ℂ)) *
              ((h0.eigenvalues k : ℂ) *
                ∏ i : Fin n, M' i.succ (Equiv.swap 0 k (e i).succ) (Equiv.swap 0 k (f i).succ))
            = (((u : ℤ) : ℂ) * ((u : ℤ) : ℂ)) * (h0.eigenvalues k : ℂ) *
                (((Equiv.Perm.sign e : ℤ) : ℂ) * ((Equiv.Perm.sign f : ℤ) : ℂ) *
                  ∏ i : Fin n, M' i.succ (Equiv.swap 0 k (e i).succ)
                    (Equiv.swap 0 k (f i).succ)) := by ring
          _ = _ := by rw [hsq, one_mul]
      rw [hrew, Complex.re_sum]
      refine Finset.sum_nonneg fun k _ ↦ ?_
      rw [Complex.re_ofReal_mul]
      refine mul_nonneg ((hM 0).eigenvalues_nonneg k) ?_
      exact polarizedDet_re_nonneg_of_posSemidef_fin fun r ↦
        (hM'_psd r.succ).submatrix (fun i : Fin n ↦ Equiv.swap 0 k i.succ)

/-- Nonnegativity of `(polarizedDet M).re` when all matrices `M r` are positive semidefinite. -/
theorem polarizedDet_re_nonneg_of_posSemidef {M : ι → Matrix ι ι ℂ}
    (hM : ∀ r, (M r).PosSemidef) : 0 ≤ (polarizedDet M).re := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let M_fin : Fin (Fintype.card ι) → Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ :=
    fun r ↦ (M (e r)).submatrix e e
  have hM_fin : ∀ r, (M_fin r).PosSemidef := fun r ↦ (hM (e r)).submatrix e
  have heq : polarizedDet M = polarizedDet M_fin := by
    simp only [polarizedDet_def, M_fin]
    let pEquiv : Equiv.Perm (Fin (Fintype.card ι)) ≃ Equiv.Perm ι := Equiv.permCongr e
    refine (Equiv.sum_comp pEquiv _).symm.trans ?_
    refine Finset.sum_congr rfl fun σ _ ↦ (Equiv.sum_comp pEquiv _).symm.trans ?_
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hprod : (∏ r : ι, M r (pEquiv σ r) (pEquiv π r)) =
        ∏ r : Fin (Fintype.card ι), (M (e r)).submatrix e e (σ r) (π r) := by
      refine (Equiv.prod_comp e (fun r ↦ M r (pEquiv σ r) (pEquiv π r))).symm.trans ?_
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp [pEquiv, Equiv.permCongr_apply]
    have hsig : ((Equiv.Perm.sign (pEquiv σ) : ℤ) : ℂ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
      simp [pEquiv]
    have hpi : ((Equiv.Perm.sign (pEquiv π) : ℤ) : ℂ) = ((Equiv.Perm.sign π : ℤ) : ℂ) := by
      simp [pEquiv]
    rw [hprod, hsig, hpi]
  rw [heq]
  exact polarizedDet_re_nonneg_of_posSemidef_fin hM_fin

/-- Loewner monotonicity of `(polarizedDet ·).re` in slot `r₀` when the remaining slots are
positive semidefinite. -/
theorem polarizedDet_re_le_of_sub_posSemidef {M : ι → Matrix ι ι ℂ} (r₀ : ι)
    (hM : ∀ r ∈ Finset.univ.erase r₀, (M r).PosSemidef) {A B : Matrix ι ι ℂ}
    (hAB : (B - A).PosSemidef) :
    (polarizedDet (Function.update M r₀ A)).re ≤
      (polarizedDet (Function.update M r₀ B)).re := by
  have hdiff : 0 ≤ (polarizedDet (Function.update M r₀ (B - A))).re := by
    refine polarizedDet_re_nonneg_of_posSemidef fun r ↦ ?_
    by_cases hr : r = r₀
    · subst hr; simpa using hAB
    · rw [Function.update_of_ne hr]
      exact hM r (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
  have hsub := congrArg Complex.re (polarizedDet_update_sub M r₀ B A)
  rw [Complex.sub_re] at hsub
  linarith

/-- Symmetric Loewner comparison for `polarizedDet`: if `± L ≤ C • 1` in the Loewner order and all
remaining matrix slots `r ≠ r₀` are positive semidefinite, then
`|(polarizedDet (Function.update M r₀ L)).re| ≤ C * (polarizedDet (Function.update M r₀ 1)).re`. -/
theorem abs_polarizedDet_re_update_le {M : ι → Matrix ι ι ℂ} (r₀ : ι)
    (hM : ∀ r ∈ Finset.univ.erase r₀, (M r).PosSemidef) {L : Matrix ι ι ℂ}
    {C : ℝ} (_hC : 0 ≤ C) (hL_le : ((C : ℂ) • (1 : Matrix ι ι ℂ) - L).PosSemidef)
    (hL_ge : ((C : ℂ) • (1 : Matrix ι ι ℂ) + L).PosSemidef) :
    |(polarizedDet (Function.update M r₀ L)).re| ≤
      C * (polarizedDet (Function.update M r₀ 1)).re := by
  have hsmul : (polarizedDet (Function.update M r₀ ((C : ℂ) • (1 : Matrix ι ι ℂ)))).re =
      C * (polarizedDet (Function.update M r₀ 1)).re := by
    rw [polarizedDet_update_smul, Complex.re_ofReal_mul]
  have hneg : (polarizedDet (Function.update M r₀ (-((C : ℂ) • (1 : Matrix ι ι ℂ))))).re =
      -(C * (polarizedDet (Function.update M r₀ 1)).re) := by
    rw [show -((C : ℂ) • (1 : Matrix ι ι ℂ)) = ((-C : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) by
        simp, polarizedDet_update_smul, Complex.re_ofReal_mul]
    ring
  have hupper := polarizedDet_re_le_of_sub_posSemidef r₀ hM hL_le
  have hlower : (polarizedDet (Function.update M r₀ (-((C : ℂ) • (1 : Matrix ι ι ℂ))))).re ≤
      (polarizedDet (Function.update M r₀ L)).re := by
    refine polarizedDet_re_le_of_sub_posSemidef r₀ hM ?_
    simpa [sub_neg_eq_add, add_comm] using hL_ge
  rw [hsmul] at hupper
  rw [hneg] at hlower
  exact abs_le.mpr ⟨hlower, hupper⟩

end PolarizedDeterminant

/-! ### Coordinate Wirtinger Derivatives and Two-Step Piola IBP -/

section WirtingerPiola

variable {n : ℕ}

/-- Coordinate complex Wirtinger derivative `∂f / ∂z_j` on `EuclideanSpace ℂ (Fin n)`. -/
def coordWderiv (f : EuclideanSpace ℂ (Fin n) → ℂ) (j : Fin n)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  TauCeti.wirtingerDeriv f z (EuclideanSpace.single j 1)

/-- Explicit unfolding of `Complex.coordWderiv`. -/
theorem coordWderiv_def (f : EuclideanSpace ℂ (Fin n) → ℂ) (j : Fin n)
    (z : EuclideanSpace ℂ (Fin n)) :
    coordWderiv f j z = TauCeti.wirtingerDeriv f z (EuclideanSpace.single j 1) := rfl

/-- Coordinate conjugate Wirtinger derivative `∂f / ∂(conj z_i)` on
`EuclideanSpace ℂ (Fin n)`. -/
def coordConjWderiv (f : EuclideanSpace ℂ (Fin n) → ℂ) (i : Fin n)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  TauCeti.conjWirtingerDeriv f z (EuclideanSpace.single i 1)

/-- Explicit unfolding of `Complex.coordConjWderiv`. -/
theorem coordConjWderiv_def (f : EuclideanSpace ℂ (Fin n) → ℂ) (i : Fin n)
    (z : EuclideanSpace ℂ (Fin n)) :
    coordConjWderiv f i z = TauCeti.conjWirtingerDeriv f z (EuclideanSpace.single i 1) := rfl

@[simp]
theorem coordWderiv_const (c : ℂ) (j : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    coordWderiv (fun _ ↦ c) j z = 0 := by
  simp [coordWderiv_def]

@[simp]
theorem coordWderiv_zero (j : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    coordWderiv (0 : EuclideanSpace ℂ (Fin n) → ℂ) j z = 0 := coordWderiv_const 0 j z

@[simp]
theorem coordConjWderiv_const (c : ℂ) (i : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    coordConjWderiv (fun _ ↦ c) i z = 0 := by
  simp [coordConjWderiv_def]

@[simp]
theorem coordConjWderiv_zero (i : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    coordConjWderiv (0 : EuclideanSpace ℂ (Fin n) → ℂ) i z = 0 := coordConjWderiv_const 0 i z

theorem coordWderiv_congr_of_eventuallyEq {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    {z : EuclideanSpace ℂ (Fin n)} (h : f =ᶠ[𝓝 z] g) (j : Fin n) :
    coordWderiv f j z = coordWderiv g j z := by
  simp only [coordWderiv_def, h.wirtingerDeriv_eq]

theorem coordConjWderiv_congr_of_eventuallyEq {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    {z : EuclideanSpace ℂ (Fin n)} (h : f =ᶠ[𝓝 z] g) (i : Fin n) :
    coordConjWderiv f i z = coordConjWderiv g i z := by
  simp only [coordConjWderiv_def, h.conjWirtingerDeriv_eq]

theorem coordWderiv_add {f g : EuclideanSpace ℂ (Fin n) → ℂ} {z : EuclideanSpace ℂ (Fin n)}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin n) :
    coordWderiv (f + g) j z = coordWderiv f j z + coordWderiv g j z := by
  simp [coordWderiv_def, TauCeti.wirtingerDeriv_add hf hg]

theorem coordConjWderiv_add {f g : EuclideanSpace ℂ (Fin n) → ℂ} {z : EuclideanSpace ℂ (Fin n)}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (i : Fin n) :
    coordConjWderiv (f + g) i z = coordConjWderiv f i z + coordConjWderiv g i z := by
  simp [coordConjWderiv_def, TauCeti.conjWirtingerDeriv_add hf hg]

theorem coordWderiv_const_smul (c : ℂ) (f : EuclideanSpace ℂ (Fin n) → ℂ) (j : Fin n)
    (z : EuclideanSpace ℂ (Fin n)) :
    coordWderiv (c • f) j z = c * coordWderiv f j z := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul, zero_mul]
    exact coordWderiv_zero j z
  · by_cases hf : DifferentiableAt ℝ f z
    · simp only [coordWderiv_def, TauCeti.wirtingerDeriv_apply, fderiv_const_smul hf c,
        smul_apply, smul_eq_mul]
      ring
    · have hcf : ¬ DifferentiableAt ℝ (c • f) z := fun h ↦
        hf (by simpa [inv_smul_smul₀ hc] using h.const_smul c⁻¹)
      simp only [coordWderiv_def, TauCeti.wirtingerDeriv_apply,
        fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hcf,
        zero_apply, smul_zero, sub_zero, mul_zero]

theorem coordConjWderiv_const_smul (c : ℂ) (f : EuclideanSpace ℂ (Fin n) → ℂ) (i : Fin n)
    (z : EuclideanSpace ℂ (Fin n)) :
    coordConjWderiv (c • f) i z = c * coordConjWderiv f i z := by
  simp [coordConjWderiv_def, TauCeti.conjWirtingerDeriv_const_smul]

theorem coordWderiv_mul {f g : EuclideanSpace ℂ (Fin n) → ℂ} {z : EuclideanSpace ℂ (Fin n)}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin n) :
    coordWderiv (fun y ↦ f y * g y) j z =
      f z * coordWderiv g j z + g z * coordWderiv f j z := by
  simp only [coordWderiv_def, TauCeti.wirtingerDeriv_apply, fderiv_fun_mul hf hg,
    add_apply, smul_apply, smul_eq_mul]
  ring

theorem coordConjWderiv_mul {f g : EuclideanSpace ℂ (Fin n) → ℂ} {z : EuclideanSpace ℂ (Fin n)}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (i : Fin n) :
    coordConjWderiv (fun y ↦ f y * g y) i z =
      f z * coordConjWderiv g i z + g z * coordConjWderiv f i z := by
  simpa [coordConjWderiv_def, smul_eq_mul] using
    congrArg (fun L : EuclideanSpace ℂ (Fin n) →L⋆[ℂ] ℂ ↦ L (EuclideanSpace.single i 1))
      (TauCeti.conjWirtingerDeriv_fun_mul hf hg)

theorem coordWderiv_sum {κ : Type*} (s : Finset κ) {g : κ → EuclideanSpace ℂ (Fin n) → ℂ}
    {z : EuclideanSpace ℂ (Fin n)} (hg : ∀ a ∈ s, DifferentiableAt ℝ (g a) z) (j : Fin n) :
    coordWderiv (fun y ↦ ∑ a ∈ s, g a y) j z = ∑ a ∈ s, coordWderiv (g a) j z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : DifferentiableAt ℝ (fun y ↦ ∑ b ∈ s, g b y) z :=
      DifferentiableAt.fun_sum fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
    simp only [Finset.sum_insert ha]
    rw [show (fun y ↦ g a y + ∑ b ∈ s, g b y) = g a + fun y ↦ ∑ b ∈ s, g b y from rfl,
      coordWderiv_add (hg a (Finset.mem_insert_self a s)) hs j,
      ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)]

theorem coordConjWderiv_sum {κ : Type*} (s : Finset κ) {g : κ → EuclideanSpace ℂ (Fin n) → ℂ}
    {z : EuclideanSpace ℂ (Fin n)} (hg : ∀ a ∈ s, DifferentiableAt ℝ (g a) z) (i : Fin n) :
    coordConjWderiv (fun y ↦ ∑ a ∈ s, g a y) i z = ∑ a ∈ s, coordConjWderiv (g a) i z := by
  simpa [coordConjWderiv_def] using
    congrArg (fun L : EuclideanSpace ℂ (Fin n) →L⋆[ℂ] ℂ ↦ L (EuclideanSpace.single i 1))
      (TauCeti.conjWirtingerDeriv_fun_sum hg)

theorem coordWderiv_finset_prod {κ : Type*} [DecidableEq κ] (s : Finset κ)
    {g : κ → EuclideanSpace ℂ (Fin n) → ℂ} {z : EuclideanSpace ℂ (Fin n)}
    (hg : ∀ a ∈ s, DifferentiableAt ℝ (g a) z) (j : Fin n) :
    coordWderiv (fun y ↦ ∏ a ∈ s, g a y) j z =
      ∑ a ∈ s, (∏ b ∈ s.erase a, g b z) * coordWderiv (g a) j z := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : DifferentiableAt ℝ (fun y ↦ ∏ b ∈ s, g b y) z :=
      (HasFDerivAt.finsetProd fun b hb ↦
        (hg b (Finset.mem_insert_of_mem hb)).hasFDerivAt).differentiableAt
    simp only [Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
    rw [coordWderiv_mul (hg a (Finset.mem_insert_self a s)) hs j,
      ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb), Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hba : b ≠ a := fun h ↦ ha (h ▸ hb)
    rw [Finset.erase_insert_of_ne hba.symm, Finset.prod_insert (by simp [ha])]; ring

theorem coordConjWderiv_finset_prod {κ : Type*} [DecidableEq κ] (s : Finset κ)
    {g : κ → EuclideanSpace ℂ (Fin n) → ℂ} {z : EuclideanSpace ℂ (Fin n)}
    (hg : ∀ a ∈ s, DifferentiableAt ℝ (g a) z) (i : Fin n) :
    coordConjWderiv (fun y ↦ ∏ a ∈ s, g a y) i z =
      ∑ a ∈ s, (∏ b ∈ s.erase a, g b z) * coordConjWderiv (g a) i z := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : DifferentiableAt ℝ (fun y ↦ ∏ b ∈ s, g b y) z :=
      (HasFDerivAt.finsetProd fun b hb ↦
        (hg b (Finset.mem_insert_of_mem hb)).hasFDerivAt).differentiableAt
    simp only [Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
    rw [coordConjWderiv_mul (hg a (Finset.mem_insert_self a s)) hs i,
      ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb), Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hba : b ≠ a := fun h ↦ ha (h ▸ hb)
    rw [Finset.erase_insert_of_ne hba.symm, Finset.prod_insert (by simp [ha])]; ring

theorem contDiffAt_coordWderiv {g : EuclideanSpace ℂ (Fin n) → ℂ}
    {z : EuclideanSpace ℂ (Fin n)} {m k : WithTop ℕ∞}
    (hg : ContDiffAt ℝ k g z) (hmk : m + 1 ≤ k) (j : Fin n) :
    ContDiffAt ℝ m (coordWderiv g j) z := by
  have h (w : EuclideanSpace ℂ (Fin n)) : ContDiffAt ℝ m (fun y ↦ fderiv ℝ g y w) z :=
    (hg.fderiv_right hmk).clm_apply contDiffAt_const
  have heq : coordWderiv g j = fun y ↦ (2 : ℂ)⁻¹ •
      (fderiv ℝ g y (EuclideanSpace.single j 1) -
        I • fderiv ℝ g y (I • EuclideanSpace.single j 1)) := funext fun y ↦ by
    rw [coordWderiv_def, TauCeti.wirtingerDeriv_apply]
  rw [heq]
  exact ((h _).sub ((h _).const_smul I)).const_smul _

theorem contDiffOn_coordWderiv {g : EuclideanSpace ℂ (Fin n) → ℂ}
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U) {m k : WithTop ℕ∞}
    (hg : ContDiffOn ℝ k g U) (hmk : m + 1 ≤ k) (j : Fin n) :
    ContDiffOn ℝ m (coordWderiv g j) U := fun _ hz ↦
  (contDiffAt_coordWderiv (hg.contDiffAt (hU.mem_nhds hz)) hmk j).contDiffWithinAt

theorem contDiffAt_coordConjWderiv {g : EuclideanSpace ℂ (Fin n) → ℂ}
    {z : EuclideanSpace ℂ (Fin n)} {m k : WithTop ℕ∞}
    (hg : ContDiffAt ℝ k g z) (hmk : m + 1 ≤ k) (i : Fin n) :
    ContDiffAt ℝ m (coordConjWderiv g i) z :=
  hg.conjWirtingerDeriv_apply hmk (EuclideanSpace.single i 1)

theorem contDiffOn_coordConjWderiv {g : EuclideanSpace ℂ (Fin n) → ℂ}
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U) {m k : WithTop ℕ∞}
    (hg : ContDiffOn ℝ k g U) (hmk : m + 1 ≤ k) (i : Fin n) :
    ContDiffOn ℝ m (coordConjWderiv g i) U :=
  hg.conjWirtingerDeriv_apply_of_isOpen hU hmk (EuclideanSpace.single i 1)

theorem coordWderiv_comm {g : EuclideanSpace ℂ (Fin n) → ℂ}
    {z : EuclideanSpace ℂ (Fin n)} (hg : ContDiffAt ℝ 2 g z) (j k : Fin n) :
    coordWderiv (coordWderiv g j) k z = coordWderiv (coordWderiv g k) j z := by
  have hsymm := hg.isSymmSndFDerivAt (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd (u : EuclideanSpace ℂ (Fin n)) : HasFDerivAt (fun y ↦ TauCeti.wirtingerDeriv g y u)
      ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ g) z).flip u -
        I • (fderiv ℝ (fderiv ℝ g) z).flip (I • u))) z := by
    refine (((hD.hasFDerivAt.clm_apply (hasFDerivAt_const u z)).sub
      ((hD.hasFDerivAt.clm_apply (hasFDerivAt_const (I • u) z)).const_smul I)).const_smul
        (2 : ℂ)⁻¹).congr_of_eventuallyEq
          (.of_forall fun y ↦ TauCeti.wirtingerDeriv_apply _ y u) |>.congr_fderiv ?_
    ext a; simp
  have h1 : coordWderiv g j = fun y ↦ TauCeti.wirtingerDeriv g y (EuclideanSpace.single j 1) :=
    rfl
  have h2 : coordWderiv g k = fun y ↦ TauCeti.wirtingerDeriv g y (EuclideanSpace.single k 1) :=
    rfl
  rw [coordWderiv_def, coordWderiv_def, TauCeti.wirtingerDeriv_apply,
    TauCeti.wirtingerDeriv_apply, h1, h2, (hd (EuclideanSpace.single j 1)).fderiv,
    (hd (EuclideanSpace.single k 1)).fderiv]
  simp only [smul_apply, sub_apply, ContinuousLinearMap.flip_apply,
    hsymm (EuclideanSpace.single k 1) (EuclideanSpace.single j 1),
    hsymm (I • EuclideanSpace.single k 1) (EuclideanSpace.single j 1),
    hsymm (EuclideanSpace.single k 1) (I • EuclideanSpace.single j 1),
    hsymm (I • EuclideanSpace.single k 1) (I • EuclideanSpace.single j 1)]
  module

theorem coordConjWderiv_comm {g : EuclideanSpace ℂ (Fin n) → ℂ}
    {z : EuclideanSpace ℂ (Fin n)} (hg : ContDiffAt ℝ 2 g z) (i k : Fin n) :
    coordConjWderiv (coordConjWderiv g i) k z = coordConjWderiv (coordConjWderiv g k) i z :=
  TauCeti.conjWirtingerDeriv_conjWirtingerDeriv_comm hg
    (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)

/-- Mixed second Wirtinger derivative `∂_j ∂_{conj z_i} φ` equals `(leviMatrix φ z) i j` for any
real `C²` function `φ` at `z`. -/
theorem coordWderiv_coordConjWderiv_ofReal {φ : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hφ : ContDiffAt ℝ 2 φ z) (i j : Fin n) :
    coordWderiv (coordConjWderiv (fun w ↦ (φ w : ℂ)) i) j z = leviMatrix φ z i j := by
  have heq : coordConjWderiv (fun w ↦ (φ w : ℂ)) i =
      fun y ↦ TauCeti.conjWirtingerDeriv (fun w ↦ (φ w : ℂ)) y (EuclideanSpace.single i 1) := rfl
  rw [coordWderiv_def, heq]
  simpa [leviMatrix_apply] using
    TauCeti.wirtingerDeriv_conjWirtingerDeriv_eq_leviForm hφ
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Mixed second Wirtinger derivative `∂_{conj z_i} ∂_j φ` equals `(leviMatrix φ z) i j` for any
real `C²` function `φ` at `z`. -/
theorem coordConjWderiv_coordWderiv_ofReal {φ : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hφ : ContDiffAt ℝ 2 φ z) (i j : Fin n) :
    coordConjWderiv (coordWderiv (fun w ↦ (φ w : ℂ)) j) i z = leviMatrix φ z i j := by
  have heq : coordWderiv (fun w ↦ (φ w : ℂ)) j =
      fun y ↦ TauCeti.wirtingerDeriv (fun w ↦ (φ w : ℂ)) y (EuclideanSpace.single j 1) := rfl
  rw [coordConjWderiv_def, heq]
  simpa [leviMatrix_apply] using
    TauCeti.conjWirtingerDeriv_wirtingerDeriv_eq_leviForm hφ
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

private lemma contDiffAt_leviMatrix_apply {φ : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} {m k : WithTop ℕ∞} (hφ : ContDiffAt ℝ k φ z)
    (hmk : m + 2 ≤ k) (i j : Fin n) :
    ContDiffAt ℝ m (fun y ↦ leviMatrix φ y i j) z := by
  have h1 : ContDiffAt ℝ (m + 1) (fderiv ℝ φ) z :=
    hφ.fderiv_right (by simpa [add_assoc, one_add_one_eq_two] using hmk)
  have h2 : ContDiffAt ℝ m (fderiv ℝ (fderiv ℝ φ)) z := h1.fderiv_right le_rfl
  have hterm : ∀ v w : EuclideanSpace ℂ (Fin n),
      ContDiffAt ℝ m (fun y ↦ fderiv ℝ (fderiv ℝ φ) y v w) z := fun v w ↦
    (h2.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have heq : (fun y ↦ leviMatrix φ y i j) = fun y ↦
      (((fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ (fderiv ℝ φ) y (I • EuclideanSpace.single i 1)
          (I • EuclideanSpace.single j 1)) / 4 : ℝ) : ℂ) +
      (((fderiv ℝ (fderiv ℝ φ) y (I • EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single i 1)
          (I • EuclideanSpace.single j 1)) / 4 : ℝ) : ℂ) * I := by
    ext y
    apply Complex.ext <;>
      simp [leviMatrix_apply, TauCeti.re_leviForm_apply, TauCeti.im_leviForm_apply]
  rw [heq]
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (((hterm _ _).add (hterm _ _)).div_const 4)).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (((hterm _ _).sub (hterm _ _)).div_const 4)).mul contDiffAt_const))

private lemma contDiffOn_leviMatrix_apply {φ : EuclideanSpace ℂ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U) {m k : WithTop ℕ∞}
    (hφ : ContDiffOn ℝ k φ U) (hmk : m + 2 ≤ k) (i j : Fin n) :
    ContDiffOn ℝ m (fun y ↦ leviMatrix φ y i j) U := fun _ hz ↦
  (contDiffAt_leviMatrix_apply (hφ.contDiffAt (hU.mem_nhds hz)) hmk i j).contDiffWithinAt

private lemma contDiffAt_polarizedCofactor {u : Fin n → EuclideanSpace ℂ (Fin n) → ℝ}
    (r₀ : Fin n) {z : EuclideanSpace ℂ (Fin n)} {m k : WithTop ℕ∞}
    (hu : ∀ r ∈ Finset.univ.erase r₀, ContDiffAt ℝ k (u r) z) (hmk : m + 2 ≤ k)
    (i j : Fin n) :
    ContDiffAt ℝ m (fun y ↦ polarizedCofactor (fun r ↦ leviMatrix (u r) y) r₀ i j) z := by
  simp only [polarizedCofactor_def]
  refine ContDiffAt.sum fun σ _ ↦ ContDiffAt.sum fun π _ ↦ ?_
  split_ifs
  · refine (contDiffAt_const.mul ?_)
    exact contDiffAt_prod fun r hr ↦ contDiffAt_leviMatrix_apply (hu r hr) hmk _ _
  · exact contDiffAt_const

private lemma contDiffOn_polarizedCofactor {u : Fin n → EuclideanSpace ℂ (Fin n) → ℝ}
    (r₀ : Fin n) {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U) {m k : WithTop ℕ∞}
    (hu : ∀ r ∈ Finset.univ.erase r₀, ContDiffOn ℝ k (u r) U) (hmk : m + 2 ≤ k)
    (i j : Fin n) :
    ContDiffOn ℝ m (fun y ↦ polarizedCofactor (fun r ↦ leviMatrix (u r) y) r₀ i j) U :=
  fun _ hz ↦ (contDiffAt_polarizedCofactor r₀
    (fun r hr ↦ (hu r hr).contDiffAt (hU.mem_nhds hz)) hmk i j).contDiffWithinAt

private lemma sum_coordWderiv_polarizedCofactor_eq_zero
    {u : Fin n → EuclideanSpace ℂ (Fin n) → ℝ} (r₀ : Fin n) {z : EuclideanSpace ℂ (Fin n)}
    (hu : ∀ r ∈ Finset.univ.erase r₀, ContDiffAt ℝ 3 (u r) z) (i : Fin n) :
    ∑ j : Fin n,
      coordWderiv (fun y ↦ polarizedCofactor (fun r ↦ leviMatrix (u r) y) r₀ i j) j z = 0 := by
  have hdiff : ∀ (r : Fin n), r ∈ Finset.univ.erase r₀ → ∀ a b : Fin n,
      DifferentiableAt ℝ (fun y ↦ leviMatrix (u r) y a b) z := fun r hr a b ↦
    (contDiffAt_leviMatrix_apply (hu r hr) (m := 1) le_rfl a b).differentiableAt one_ne_zero
  have hdiff_ite (σ π : Equiv.Perm (Fin n)) (j : Fin n) : DifferentiableAt ℝ (fun y ↦
      if σ r₀ = i ∧ π r₀ = j then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) *
          ∏ r ∈ Finset.univ.erase r₀, leviMatrix (u r) y (σ r) (π r)
      else 0) z := by
    split_ifs
    · exact differentiableAt_const _ |>.mul
        (HasFDerivAt.finsetProd fun r hr ↦ (hdiff r hr _ _).hasFDerivAt).differentiableAt
    · exact differentiableAt_const 0
  let term (σ π : Equiv.Perm (Fin n)) (j : Fin n) : ℂ :=
    if σ r₀ = i ∧ π r₀ = j then
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) *
        ∑ a ∈ Finset.univ.erase r₀,
          (∏ r ∈ (Finset.univ.erase r₀).erase a, leviMatrix (u r) z (σ r) (π r)) *
            coordWderiv (fun y ↦ leviMatrix (u a) y (σ a) (π a)) j z
    else 0
  have hterm (j : Fin n) :
      coordWderiv (fun y ↦ polarizedCofactor (fun r ↦ leviMatrix (u r) y) r₀ i j) j z =
        ∑ σ : Equiv.Perm (Fin n), ∑ π : Equiv.Perm (Fin n), term σ π j := by
    simp only [polarizedCofactor_def]
    rw [coordWderiv_sum Finset.univ fun σ _ ↦ DifferentiableAt.fun_sum fun π _ ↦
      hdiff_ite σ π j]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [coordWderiv_sum Finset.univ fun π _ ↦ hdiff_ite σ π j]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    dsimp only [term]
    split_ifs with h
    · rw [show (fun y ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) *
          ∏ r ∈ Finset.univ.erase r₀, leviMatrix (u r) y (σ r) (π r)) =
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ)) •
          (fun y ↦ ∏ r ∈ Finset.univ.erase r₀, leviMatrix (u r) y (σ r) (π r)) from rfl,
        coordWderiv_const_smul,
        coordWderiv_finset_prod (Finset.univ.erase r₀) (fun r hr ↦ hdiff r hr _ _)]
    · simp
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Equiv.Perm (Fin n))))]
  have hcol (σ π : Equiv.Perm (Fin n)) : (∑ j : Fin n, term σ π j) =
      if σ r₀ = i then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) *
          ∑ a ∈ Finset.univ.erase r₀,
            (∏ r ∈ (Finset.univ.erase r₀).erase a, leviMatrix (u r) z (σ r) (π r)) *
              coordWderiv (fun y ↦ leviMatrix (u a) y (σ a) (π a)) (π r₀) z
      else 0 := by
    dsimp only [term]; by_cases hσ : σ r₀ = i <;> simp [hσ]
  simp_rw [hcol]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  by_cases hσ : σ r₀ = i
  · simp only [hσ, ↓reduceIte, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have har : a ≠ r₀ := Finset.ne_of_mem_erase ha
    have hcomm (p q : Fin n) : coordWderiv (fun y ↦ leviMatrix (u a) y (σ a) p) q z =
        coordWderiv (fun y ↦ leviMatrix (u a) y (σ a) q) p z := by
      obtain ⟨t, ht_nhds, hcont⟩ := (hu a ha).contDiffOn (m := 3) le_rfl (by simp)
      obtain ⟨s, hts, hs_open, hzs⟩ := _root_.mem_nhds_iff.mp ht_nhds
      have hcont_s : ContDiffOn ℝ 3 (u a) s := hcont.mono hts
      have heq_fun (r_idx : Fin n) : (fun y ↦ leviMatrix (u a) y (σ a) r_idx) =ᶠ[𝓝 z]
          coordWderiv (coordConjWderiv (fun t ↦ (u a t : ℂ)) (σ a)) r_idx := by
        filter_upwards [hs_open.mem_nhds hzs] with y hy
        exact (coordWderiv_coordConjWderiv_ofReal
          ((hcont_s.contDiffAt (hs_open.mem_nhds hy)).of_le (by norm_num))
          (σ a) r_idx).symm
      rw [coordWderiv_congr_of_eventuallyEq (heq_fun p),
        coordWderiv_congr_of_eventuallyEq (heq_fun q)]
      exact coordWderiv_comm (contDiffAt_coordConjWderiv
        (Complex.ofRealCLM.contDiff.contDiffAt.comp z (hu a ha)) le_rfl (σ a)) p q
    let τ : Equiv.Perm (Fin n) := Equiv.swap r₀ a
    let S : ℂ := ∑ π : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) *
        ((∏ r ∈ (Finset.univ.erase r₀).erase a, leviMatrix (u r) z (σ r) (π r)) *
          coordWderiv (fun y ↦ leviMatrix (u a) y (σ a) (π a)) (π r₀) z)
    change S = 0
    have hneg : S = -S := by
      have hre : S = ∑ π : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign (π * τ) : ℤ) : ℂ) *
            ((∏ r ∈ (Finset.univ.erase r₀).erase a,
                leviMatrix (u r) z (σ r) ((π * τ) r)) *
              coordWderiv (fun y ↦ leviMatrix (u a) y (σ a) ((π * τ) a))
                ((π * τ) r₀) z) :=
        (Equiv.sum_comp (Equiv.mulRight τ) _).symm
      conv_lhs => rw [hre]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      have hτ_sig : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap har.symm
      have hprod : (∏ r ∈ (Finset.univ.erase r₀).erase a,
            leviMatrix (u r) z (σ r) ((π * τ) r)) =
          ∏ r ∈ (Finset.univ.erase r₀).erase a, leviMatrix (u r) z (σ r) (π r) := by
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        have hr1 : r ≠ a := Finset.ne_of_mem_erase hr
        have hr2 : r ≠ r₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
        simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hr2 hr1]
      have hpa : (π * τ) a = π r₀ := by simp [τ, Equiv.Perm.mul_apply]
      have hpr : (π * τ) r₀ = π a := by simp [τ, Equiv.Perm.mul_apply]
      rw [hprod, hpa, hpr, hcomm (π r₀) (π a), Equiv.Perm.sign_mul, hτ_sig]
      simp only [Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg,
        Int.cast_one]
      ring
    have h2 : (2 : ℂ) * S = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · simp [hσ]

private lemma sum_coordConjWderiv_polarizedCofactor_eq_zero
    {u : Fin n → EuclideanSpace ℂ (Fin n) → ℝ} (r₀ : Fin n) {z : EuclideanSpace ℂ (Fin n)}
    (hu : ∀ r ∈ Finset.univ.erase r₀, ContDiffAt ℝ 3 (u r) z) (j : Fin n) :
    ∑ i : Fin n,
      coordConjWderiv (fun y ↦ polarizedCofactor (fun r ↦ leviMatrix (u r) y) r₀ i j) i z =
        0 := by
  have hdiff : ∀ (r : Fin n), r ∈ Finset.univ.erase r₀ → ∀ a b : Fin n,
      DifferentiableAt ℝ (fun y ↦ leviMatrix (u r) y a b) z := fun r hr a b ↦
    (contDiffAt_leviMatrix_apply (hu r hr) (m := 1) le_rfl a b).differentiableAt one_ne_zero
  have hdiff_ite (σ π : Equiv.Perm (Fin n)) (i : Fin n) : DifferentiableAt ℝ (fun y ↦
      if σ r₀ = i ∧ π r₀ = j then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) *
          ∏ r ∈ Finset.univ.erase r₀, leviMatrix (u r) y (σ r) (π r)
      else 0) z := by
    split_ifs
    · exact differentiableAt_const _ |>.mul
        (HasFDerivAt.finsetProd fun r hr ↦ (hdiff r hr _ _).hasFDerivAt).differentiableAt
    · exact differentiableAt_const 0
  let term (σ π : Equiv.Perm (Fin n)) (i : Fin n) : ℂ :=
    if σ r₀ = i ∧ π r₀ = j then
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) *
        ∑ a ∈ Finset.univ.erase r₀,
          (∏ r ∈ (Finset.univ.erase r₀).erase a, leviMatrix (u r) z (σ r) (π r)) *
            coordConjWderiv (fun y ↦ leviMatrix (u a) y (σ a) (π a)) i z
    else 0
  have hterm (i : Fin n) :
      coordConjWderiv (fun y ↦ polarizedCofactor (fun r ↦ leviMatrix (u r) y) r₀ i j) i z =
        ∑ σ : Equiv.Perm (Fin n), ∑ π : Equiv.Perm (Fin n), term σ π i := by
    simp only [polarizedCofactor_def]
    rw [coordConjWderiv_sum Finset.univ fun σ _ ↦ DifferentiableAt.fun_sum fun π _ ↦
      hdiff_ite σ π i]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [coordConjWderiv_sum Finset.univ fun π _ ↦ hdiff_ite σ π i]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    dsimp only [term]
    split_ifs with h
    · rw [show (fun y ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) *
          ∏ r ∈ Finset.univ.erase r₀, leviMatrix (u r) y (σ r) (π r)) =
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ)) •
          (fun y ↦ ∏ r ∈ Finset.univ.erase r₀, leviMatrix (u r) y (σ r) (π r)) from rfl,
        coordConjWderiv_const_smul,
        coordConjWderiv_finset_prod (Finset.univ.erase r₀) (fun r hr ↦ hdiff r hr _ _)]
    · simp
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Equiv.Perm (Fin n))))]
  have hcol (σ π : Equiv.Perm (Fin n)) : (∑ i : Fin n, term σ π i) =
      if π r₀ = j then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) *
          ∑ a ∈ Finset.univ.erase r₀,
            (∏ r ∈ (Finset.univ.erase r₀).erase a, leviMatrix (u r) z (σ r) (π r)) *
              coordConjWderiv (fun y ↦ leviMatrix (u a) y (σ a) (π a)) (σ r₀) z
      else 0 := by
    dsimp only [term]; by_cases hπ : π r₀ = j <;> simp [hπ]
  simp_rw [hcol]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun π _ ↦ ?_
  by_cases hπ : π r₀ = j
  · simp only [hπ, ↓reduceIte, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have har : a ≠ r₀ := Finset.ne_of_mem_erase ha
    have hcomm (p q : Fin n) : coordConjWderiv (fun y ↦ leviMatrix (u a) y p (π a)) q z =
        coordConjWderiv (fun y ↦ leviMatrix (u a) y q (π a)) p z := by
      obtain ⟨t, ht_nhds, hcont⟩ := (hu a ha).contDiffOn (m := 3) le_rfl (by simp)
      obtain ⟨s, hts, hs_open, hzs⟩ := _root_.mem_nhds_iff.mp ht_nhds
      have hcont_s : ContDiffOn ℝ 3 (u a) s := hcont.mono hts
      have heq_fun (r_idx : Fin n) : (fun y ↦ leviMatrix (u a) y r_idx (π a)) =ᶠ[𝓝 z]
          coordConjWderiv (coordWderiv (fun t ↦ (u a t : ℂ)) (π a)) r_idx := by
        filter_upwards [hs_open.mem_nhds hzs] with y hy
        exact (coordConjWderiv_coordWderiv_ofReal
          ((hcont_s.contDiffAt (hs_open.mem_nhds hy)).of_le (by norm_num))
          r_idx (π a)).symm
      rw [coordConjWderiv_congr_of_eventuallyEq (heq_fun p),
        coordConjWderiv_congr_of_eventuallyEq (heq_fun q)]
      exact coordConjWderiv_comm (contDiffAt_coordWderiv
        (Complex.ofRealCLM.contDiff.contDiffAt.comp z (hu a ha)) le_rfl (π a)) p q
    let τ : Equiv.Perm (Fin n) := Equiv.swap r₀ a
    let S : ℂ := ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) *
        ((∏ r ∈ (Finset.univ.erase r₀).erase a, leviMatrix (u r) z (σ r) (π r)) *
          coordConjWderiv (fun y ↦ leviMatrix (u a) y (σ a) (π a)) (σ r₀) z)
    change S = 0
    have hneg : S = -S := by
      have hre : S = ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign (σ * τ) : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) *
            ((∏ r ∈ (Finset.univ.erase r₀).erase a,
                leviMatrix (u r) z ((σ * τ) r) (π r)) *
              coordConjWderiv (fun y ↦ leviMatrix (u a) y ((σ * τ) a) (π a))
                ((σ * τ) r₀) z) :=
        (Equiv.sum_comp (Equiv.mulRight τ) _).symm
      conv_lhs => rw [hre]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hτ_sig : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap har.symm
      have hprod : (∏ r ∈ (Finset.univ.erase r₀).erase a,
            leviMatrix (u r) z ((σ * τ) r) (π r)) =
          ∏ r ∈ (Finset.univ.erase r₀).erase a, leviMatrix (u r) z (σ r) (π r) := by
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        have hr1 : r ≠ a := Finset.ne_of_mem_erase hr
        have hr2 : r ≠ r₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
        simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hr2 hr1]
      have hsa : (σ * τ) a = σ r₀ := by simp [τ, Equiv.Perm.mul_apply]
      have hsr : (σ * τ) r₀ = σ a := by simp [τ, Equiv.Perm.mul_apply]
      rw [hprod, hsa, hsr, hcomm (σ r₀) (σ a), Equiv.Perm.sign_mul, hτ_sig]
      simp only [Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg,
        Int.cast_one]
      ring
    have h2 : (2 : ℂ) * S = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · simp [hπ]

private lemma tsupport_coordWderiv_subset {F : EuclideanSpace ℂ (Fin n) → ℂ} (j : Fin n) :
    tsupport (coordWderiv F j) ⊆ tsupport F :=
  closure_minimal (fun y hy ↦ by
    by_contra hnot
    exact hy (by
      rw [coordWderiv_congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hnot),
        coordWderiv_zero])) (isClosed_tsupport F)

private lemma tsupport_coordConjWderiv_subset {F : EuclideanSpace ℂ (Fin n) → ℂ} (i : Fin n) :
    tsupport (coordConjWderiv F i) ⊆ tsupport F :=
  closure_minimal (fun y hy ↦ by
    by_contra hnot
    exact hy (by
      rw [coordConjWderiv_congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hnot),
        coordConjWderiv_zero])) (isClosed_tsupport F)

private lemma hasCompactSupport_coordWderiv {F : EuclideanSpace ℂ (Fin n) → ℂ}
    (hF : HasCompactSupport F) (j : Fin n) : HasCompactSupport (coordWderiv F j) :=
  IsCompact.of_isClosed_subset hF (isClosed_tsupport _) (tsupport_coordWderiv_subset j)

private lemma integral_coordWderiv_eq_zero_of_hasCompactSupport
    {F : EuclideanSpace ℂ (Fin n) → ℂ} (hF : ContDiff ℝ 1 F) (hF_supp : HasCompactSupport F)
    (j : Fin n) :
    ∫ z : EuclideanSpace ℂ (Fin n), coordWderiv F j z = 0 := by
  have hint1 : Integrable (fun z ↦ fderiv ℝ F z (EuclideanSpace.single j 1)) volume :=
    TauCeti.integrable_fderiv_apply_of_hasCompactSupport hF hF_supp _
  have hint2 : Integrable (fun z ↦ fderiv ℝ F z (I • EuclideanSpace.single j 1)) volume :=
    TauCeti.integrable_fderiv_apply_of_hasCompactSupport hF hF_supp _
  have h1 : (∫ z, fderiv ℝ F z (EuclideanSpace.single j 1)) = 0 :=
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hF hF_supp _
  have h2 : (∫ z, fderiv ℝ F z (I • EuclideanSpace.single j 1)) = 0 :=
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hF hF_supp _
  simp_rw [coordWderiv_def, TauCeti.wirtingerDeriv_apply, smul_eq_mul]
  rw [integral_const_mul, integral_sub hint1 (hint2.const_mul I), integral_const_mul, h1, h2,
    mul_zero, sub_zero, mul_zero]

private lemma integral_coordConjWderiv_eq_zero_of_hasCompactSupport
    {F : EuclideanSpace ℂ (Fin n) → ℂ} (hF : ContDiff ℝ 1 F) (hF_supp : HasCompactSupport F)
    (i : Fin n) :
    ∫ z : EuclideanSpace ℂ (Fin n), coordConjWderiv F i z = 0 := by
  have hint1 : Integrable (fun z ↦ fderiv ℝ F z (EuclideanSpace.single i 1)) volume :=
    TauCeti.integrable_fderiv_apply_of_hasCompactSupport hF hF_supp _
  have hint2 : Integrable (fun z ↦ fderiv ℝ F z (I • EuclideanSpace.single i 1)) volume :=
    TauCeti.integrable_fderiv_apply_of_hasCompactSupport hF hF_supp _
  have h1 : (∫ z, fderiv ℝ F z (EuclideanSpace.single i 1)) = 0 :=
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hF hF_supp _
  have h2 : (∫ z, fderiv ℝ F z (I • EuclideanSpace.single i 1)) = 0 :=
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hF hF_supp _
  simp_rw [coordConjWderiv_def, TauCeti.conjWirtingerDeriv_apply, smul_eq_mul]
  rw [integral_const_mul, integral_add hint1 (hint2.const_mul I), integral_const_mul, h1, h2,
    mul_zero, add_zero, mul_zero]

private lemma integrableOn_of_continuousOn_support_subset {F : Type*} [NormedAddCommGroup F]
    {U K : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {g : EuclideanSpace ℂ (Fin n) → F} (hg : ContinuousOn g U)
    (hsupp : ∀ z ∉ K, g z = 0) :
    IntegrableOn g U volume := by
  have hind : Integrable (Set.indicator K g) volume :=
    ((hg.mono hKU).integrableOn_compact hK).integrable_indicator hK.measurableSet
  refine hind.integrableOn.congr_fun (fun z _ ↦ ?_) hU.measurableSet
  by_cases hz : z ∈ K
  · exact Set.indicator_of_mem hz g
  · rw [Set.indicator_of_notMem hz, hsupp z hz]

/-- **Two-step Wirtinger Piola integration by parts**: for open `U ⊆ ℂⁿ`, `r₀ : Fin n`,
`u r₀ ∈ C²(U)`, `u r ∈ C³(U)` for `r ≠ r₀`, and `χ ∈ C²(ℂⁿ, ℝ)` compactly supported inside `U`,
`∫_U χ * polarizedDet (leviMatrix u) =
  ∫_U u_{r₀} * polarizedDet (update (leviMatrix u) r₀ (leviMatrix χ))`. -/
theorem integral_polarizedDet_leviMatrix_eq_swap
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    {u : Fin n → EuclideanSpace ℂ (Fin n) → ℝ} (r₀ : Fin n)
    (hu₀ : ContDiffOn ℝ 2 (u r₀) U)
    (hu_rest : ∀ r ∈ Finset.univ.erase r₀, ContDiffOn ℝ 3 (u r) U)
    {χ : EuclideanSpace ℂ (Fin n) → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hχ_supp : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U) :
    ∫ z in U, (χ z : ℂ) * polarizedDet (fun r ↦ leviMatrix (u r) z) =
      ∫ z in U, (u r₀ z : ℂ) *
        polarizedDet (Function.update (fun r ↦ leviMatrix (u r) z) r₀ (leviMatrix χ z)) := by
  let K : Set (EuclideanSpace ℂ (Fin n)) := tsupport χ
  have hK : IsCompact K := hχ_supp
  have hKU : K ⊆ U := hχ_sub
  let u₀C : EuclideanSpace ℂ (Fin n) → ℂ := fun y ↦ (u r₀ y : ℂ)
  have hu₀C_c2 : ContDiffOn ℝ 2 u₀C U := Complex.ofRealCLM.contDiff.comp_contDiffOn hu₀
  have hu₀C_c1 : ContDiffOn ℝ 1 u₀C U := hu₀C_c2.of_le (by norm_num)
  let Cmat : Fin n → Fin n → EuclideanSpace ℂ (Fin n) → ℂ :=
    fun i j y ↦ polarizedCofactor (fun r ↦ leviMatrix (u r) y) r₀ i j
  have hCmat_c1 : ∀ i j : Fin n, ContDiffOn ℝ 1 (Cmat i j) U := fun i j ↦
    contDiffOn_polarizedCofactor r₀ hU hu_rest le_rfl i j
  have hχ_c2C : ContDiff ℝ 2 (fun y ↦ (χ y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ
  have hχ_zero : ∀ z ∉ K, (χ z : ℂ) = 0 := fun z hz ↦ by
    simp [image_eq_zero_of_notMem_tsupport hz]
  have hsupp_eq : Function.support (fun y ↦ (χ y : ℂ)) = Function.support χ := by
    ext y; simp
  have hdχ_supp : ∀ j : Fin n, tsupport (coordWderiv (fun y ↦ (χ y : ℂ)) j) ⊆ K := fun j ↦ by
    calc tsupport (coordWderiv (fun y ↦ (χ y : ℂ)) j)
        ⊆ tsupport (fun y ↦ (χ y : ℂ)) := tsupport_coordWderiv_subset j
      _ = K := by simp [tsupport, hsupp_eq, K]
  have hdχ_zero : ∀ j : Fin n, ∀ z ∉ K, coordWderiv (fun y ↦ (χ y : ℂ)) j z = 0 := fun j z hz ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hz (hdχ_supp j h)
  have hLχ_zero : ∀ i j : Fin n, ∀ z ∉ K, leviMatrix χ z i j = 0 := fun i j z hz ↦ by
    have h0 : χ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
    rw [leviMatrix_apply, TauCeti.leviForm_congr_of_eventuallyEq h0]
    apply Complex.ext <;> simp [TauCeti.re_leviForm_apply, TauCeti.im_leviForm_apply]
  have h_ibp1 : ∀ i j : Fin n,
      (∫ z in U,
        coordWderiv (fun y ↦ (χ y : ℂ)) j z * (coordConjWderiv u₀C i z * Cmat i j z) +
        (χ z : ℂ) * (leviMatrix (u r₀) z i j * Cmat i j z) +
        (χ z : ℂ) * (coordConjWderiv u₀C i z * coordWderiv (Cmat i j) j z)) = 0 := by
    intro i j
    let G₁ : EuclideanSpace ℂ (Fin n) → ℂ := fun y ↦ coordConjWderiv u₀C i y * Cmat i j y
    have hG₁_c1 : ContDiffOn ℝ 1 G₁ U :=
      (contDiffOn_coordConjWderiv hU hu₀C_c2 le_rfl i).mul (hCmat_c1 i j)
    let F₁ : EuclideanSpace ℂ (Fin n) → ℂ := fun y ↦ (χ y : ℂ) * G₁ y
    have hF₁_c1 : ContDiff ℝ 1 F₁ := by
      simpa only [F₁, Complex.real_smul] using
        hG₁_c1.contDiff_smul_of_tsupport_subset hU (hχ.of_le (by norm_num)).contDiffOn hKU
    have hF₁_tsupp_K : tsupport F₁ ⊆ K := closure_minimal (fun z hz ↦ by
      by_contra hnot; exact hz (by simp [F₁, hχ_zero z hnot])) (isClosed_tsupport χ)
    have hF₁_supp : HasCompactSupport F₁ :=
      IsCompact.of_isClosed_subset hχ_supp (isClosed_tsupport F₁) hF₁_tsupp_K
    have hF₁_tsupp : tsupport F₁ ⊆ U := hF₁_tsupp_K.trans hKU
    have h0 : (∫ z in U, coordWderiv F₁ j z) = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ hz ((tsupport_coordWderiv_subset j).trans
          hF₁_tsupp h)]
      exact integral_coordWderiv_eq_zero_of_hasCompactSupport hF₁_c1 hF₁_supp j
    rw [← h0]
    refine setIntegral_congr_fun hU.measurableSet fun z hz ↦ ?_
    have hzU := hU.mem_nhds hz
    have hχd : DifferentiableAt ℝ (fun y ↦ (χ y : ℂ)) z :=
      (hχ_c2C.differentiable (by norm_num)).differentiableAt
    have hdu₀ : DifferentiableAt ℝ (coordConjWderiv u₀C i) z :=
      ((contDiffOn_coordConjWderiv hU hu₀C_c2 le_rfl i).contDiffAt hzU).differentiableAt
        one_ne_zero
    have hdC : DifferentiableAt ℝ (Cmat i j) z :=
      ((hCmat_c1 i j).contDiffAt hzU).differentiableAt one_ne_zero
    have hG₁_diff : DifferentiableAt ℝ G₁ z := hdu₀.mul hdC
    have hlev : coordWderiv (coordConjWderiv u₀C i) j z = leviMatrix (u r₀) z i j :=
      coordWderiv_coordConjWderiv_ofReal (hu₀.contDiffAt hzU) i j
    change _ = coordWderiv (fun y ↦ (χ y : ℂ) * G₁ y) j z
    rw [coordWderiv_mul hχd hG₁_diff j]
    dsimp only [G₁]
    rw [coordWderiv_mul hdu₀ hdC j, hlev]
    ring
  have h_ibp2 : ∀ i j : Fin n,
      (∫ z in U,
        leviMatrix χ z i j * (u₀C z * Cmat i j z) +
        coordWderiv (fun y ↦ (χ y : ℂ)) j z * (coordConjWderiv u₀C i z * Cmat i j z) +
        coordWderiv (fun y ↦ (χ y : ℂ)) j z * (u₀C z * coordConjWderiv (Cmat i j) i z)) = 0 := by
    intro i j
    let dχ : EuclideanSpace ℂ (Fin n) → ℂ := coordWderiv (fun y ↦ (χ y : ℂ)) j
    let G₂ : EuclideanSpace ℂ (Fin n) → ℂ := fun y ↦ u₀C y * Cmat i j y
    have hdχ_c1 : ContDiff ℝ 1 dχ :=
      contDiffOn_univ.mp (contDiffOn_coordWderiv isOpen_univ hχ_c2C.contDiffOn le_rfl j)
    have hG₂_c1 : ContDiffOn ℝ 1 G₂ U := hu₀C_c1.mul (hCmat_c1 i j)
    let F₂ : EuclideanSpace ℂ (Fin n) → ℂ := fun y ↦ G₂ y * dχ y
    have hF₂_c1 : ContDiff ℝ 1 F₂ :=
      (ContinuousLinearMap.mul ℝ ℂ).contDiff_of_tsupport_subset_right hG₂_c1 hdχ_c1.contDiffOn
        hU ((hdχ_supp j).trans hKU)
    have hF₂_tsupp_K : tsupport F₂ ⊆ K := closure_minimal (fun z hz ↦ by
      by_contra hnot; exact hz (by simp [F₂, dχ, hdχ_zero j z hnot])) (isClosed_tsupport χ)
    have hF₂_supp : HasCompactSupport F₂ :=
      IsCompact.of_isClosed_subset hχ_supp (isClosed_tsupport F₂) hF₂_tsupp_K
    have hF₂_tsupp : tsupport F₂ ⊆ U := hF₂_tsupp_K.trans hKU
    have h0 : (∫ z in U, coordConjWderiv F₂ i z) = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ hz ((tsupport_coordConjWderiv_subset i).trans
          hF₂_tsupp h)]
      exact integral_coordConjWderiv_eq_zero_of_hasCompactSupport hF₂_c1 hF₂_supp i
    rw [← h0]
    refine setIntegral_congr_fun hU.measurableSet fun z hz ↦ ?_
    have hzU := hU.mem_nhds hz
    have hdχ_diff : DifferentiableAt ℝ dχ z :=
      (hdχ_c1.differentiable one_ne_zero).differentiableAt
    have hu₀_diff : DifferentiableAt ℝ u₀C z :=
      (hu₀C_c1.contDiffAt hzU).differentiableAt one_ne_zero
    have hdC : DifferentiableAt ℝ (Cmat i j) z :=
      ((hCmat_c1 i j).contDiffAt hzU).differentiableAt one_ne_zero
    have hG₂_diff : DifferentiableAt ℝ G₂ z := hu₀_diff.mul hdC
    have hlev : coordConjWderiv dχ i z = leviMatrix χ z i j :=
      coordConjWderiv_coordWderiv_ofReal hχ.contDiffAt i j
    change _ = coordConjWderiv (fun y ↦ G₂ y * dχ y) i z
    rw [coordConjWderiv_mul hG₂_diff hdχ_diff i, hlev]
    dsimp only [G₂]
    rw [coordConjWderiv_mul hu₀_diff hdC i]
    ring
  have hint_a1 : ∀ i j : Fin n,
      IntegrableOn (fun z ↦ coordWderiv (fun y ↦ (χ y : ℂ)) j z *
        (coordConjWderiv u₀C i z * Cmat i j z)) U volume := fun i j ↦ by
    refine integrableOn_of_continuousOn_support_subset hU hK hKU ?_ (fun z hz ↦ by
      simp [hdχ_zero j z hz])
    exact ((contDiffOn_coordWderiv isOpen_univ hχ_c2C.contDiffOn
        (m := 1) le_rfl j).continuousOn.mono
      (subset_univ _)).mul
      ((contDiffOn_coordConjWderiv hU hu₀C_c2 (m := 1) le_rfl i).continuousOn.mul
        (hCmat_c1 i j).continuousOn)
  have hint_a2 : ∀ i j : Fin n,
      IntegrableOn (fun z ↦ (χ z : ℂ) * (leviMatrix (u r₀) z i j * Cmat i j z)) U volume :=
      fun i j ↦ by
    refine integrableOn_of_continuousOn_support_subset hU hK hKU ?_ (fun z hz ↦ by
      rw [hχ_zero z hz, zero_mul])
    exact hχ_c2C.continuous.continuousOn.mul
      ((contDiffOn_leviMatrix_apply hU hu₀ (m := 0) (by simp) i j).continuousOn.mul
        (hCmat_c1 i j).continuousOn)
  have hint_a3 : ∀ i j : Fin n,
      IntegrableOn (fun z ↦ (χ z : ℂ) * (coordConjWderiv u₀C i z *
        coordWderiv (Cmat i j) j z)) U volume := fun i j ↦ by
    refine integrableOn_of_continuousOn_support_subset hU hK hKU ?_ (fun z hz ↦ by
      rw [hχ_zero z hz, zero_mul])
    exact hχ_c2C.continuous.continuousOn.mul
      ((contDiffOn_coordConjWderiv hU hu₀C_c2 (m := 1) le_rfl i).continuousOn.mul
        (contDiffOn_coordWderiv hU (hCmat_c1 i j) (m := 0) (by simp) j).continuousOn)
  have hint_b1 : ∀ i j : Fin n,
      IntegrableOn (fun z ↦ leviMatrix χ z i j * (u₀C z * Cmat i j z)) U volume :=
      fun i j ↦ by
    refine integrableOn_of_continuousOn_support_subset hU hK hKU ?_ (fun z hz ↦ by
      rw [hLχ_zero i j z hz, zero_mul])
    exact ((contDiffOn_leviMatrix_apply isOpen_univ hχ.contDiffOn (m := 0)
        (by simp) i j).continuousOn.mono
      (subset_univ _)).mul (hu₀C_c1.continuousOn.mul (hCmat_c1 i j).continuousOn)
  have hint_b3 : ∀ i j : Fin n,
      IntegrableOn (fun z ↦ coordWderiv (fun y ↦ (χ y : ℂ)) j z *
        (u₀C z * coordConjWderiv (Cmat i j) i z)) U volume := fun i j ↦ by
    refine integrableOn_of_continuousOn_support_subset hU hK hKU ?_ (fun z hz ↦ by
      simp [hdχ_zero j z hz])
    exact ((contDiffOn_coordWderiv isOpen_univ hχ_c2C.contDiffOn
        (m := 1) le_rfl j).continuousOn.mono
      (subset_univ _)).mul
      (hu₀C_c1.continuousOn.mul
        (contDiffOn_coordConjWderiv hU (hCmat_c1 i j) (m := 0) (by simp) i).continuousOn)
  have heq_ij (i j : Fin n) :
      (∫ z in U, (χ z : ℂ) * (leviMatrix (u r₀) z i j * Cmat i j z)) -
        (∫ z in U, leviMatrix χ z i j * (u₀C z * Cmat i j z)) =
      (∫ z in U, coordWderiv (fun y ↦ (χ y : ℂ)) j z * (u₀C z * coordConjWderiv (Cmat i j) i z)) -
        (∫ z in U, (χ z : ℂ) * (coordConjWderiv u₀C i z * coordWderiv (Cmat i j) j z)) := by
    have h1 := h_ibp1 i j
    have h2 := h_ibp2 i j
    have ha12 : IntegrableOn (fun z ↦
        coordWderiv (fun y ↦ (χ y : ℂ)) j z * (coordConjWderiv u₀C i z * Cmat i j z) +
        (χ z : ℂ) * (leviMatrix (u r₀) z i j * Cmat i j z)) U volume :=
      (hint_a1 i j).add (hint_a2 i j)
    have hb1a1 : IntegrableOn (fun z ↦
        leviMatrix χ z i j * (u₀C z * Cmat i j z) +
        coordWderiv (fun y ↦ (χ y : ℂ)) j z * (coordConjWderiv u₀C i z * Cmat i j z)) U volume :=
      (hint_b1 i j).add (hint_a1 i j)
    rw [integral_add ha12 (hint_a3 i j), integral_add (hint_a1 i j) (hint_a2 i j)] at h1
    rw [integral_add hb1a1 (hint_b3 i j), integral_add (hint_b1 i j) (hint_a1 i j)] at h2
    linear_combination h1 - h2
  have hLHS : ∫ z in U, (χ z : ℂ) * polarizedDet (fun r ↦ leviMatrix (u r) z) =
      ∑ i : Fin n, ∑ j : Fin n,
        ∫ z in U, (χ z : ℂ) * (leviMatrix (u r₀) z i j * Cmat i j z) := by
    simp_rw [polarizedDet_eq_sum_polarizedCofactor _ r₀, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_a2 i j]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint_a2 i j
  have hRHS : ∫ z in U, u₀C z *
        polarizedDet (Function.update (fun r ↦ leviMatrix (u r) z) r₀ (leviMatrix χ z)) =
      ∑ i : Fin n, ∑ j : Fin n,
        ∫ z in U, leviMatrix χ z i j * (u₀C z * Cmat i j z) := by
    have hpt (z) : u₀C z *
        polarizedDet (Function.update (fun r ↦ leviMatrix (u r) z) r₀ (leviMatrix χ z)) =
        ∑ i : Fin n, ∑ j : Fin n, leviMatrix χ z i j * (u₀C z * Cmat i j z) := by
      rw [polarizedDet_eq_sum_polarizedCofactor _ r₀, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [Cmat]; ring
    simp_rw [hpt]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_b1 i j]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint_b1 i j
  have hdiv_w : ∑ i : Fin n, ∑ j : Fin n,
      ∫ z in U, (χ z : ℂ) * (coordConjWderiv u₀C i z * coordWderiv (Cmat i j) j z) = 0 := by
    simp_rw [← integral_finsetSum _ fun j _ ↦ hint_a3 _ j]
    rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_a3 i j]
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    simp_rw [← mul_assoc]
    rw [← Finset.mul_sum, sum_coordWderiv_polarizedCofactor_eq_zero r₀
      (fun r hr ↦ (hu_rest r hr).contDiffAt (hU.mem_nhds hz)) i, mul_zero]
  have hdiv_conj : ∑ i : Fin n, ∑ j : Fin n,
      ∫ z in U, coordWderiv (fun y ↦ (χ y : ℂ)) j z *
        (u₀C z * coordConjWderiv (Cmat i j) i z) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← integral_finsetSum _ fun i _ ↦ hint_b3 i _]
    rw [← integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ hint_b3 i j]
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    simp_rw [← mul_assoc]
    rw [← Finset.mul_sum, sum_coordConjWderiv_polarizedCofactor_eq_zero r₀
      (fun r hr ↦ (hu_rest r hr).contDiffAt (hU.mem_nhds hz)) j, mul_zero]
  apply sub_eq_zero.mp
  rw [hLHS, hRHS, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, heq_ij, Finset.sum_sub_distrib, hdiv_conj, hdiv_w, sub_self]

end WirtingerPiola

end Complex
