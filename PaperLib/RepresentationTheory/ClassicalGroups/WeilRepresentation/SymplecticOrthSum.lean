/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import PaperLib.RepresentationTheory.ClassicalGroups.UnitaryDualPairMetaplecticWeil.RaoPerrinCocycle
public import PaperLib.RepresentationTheory.ClassicalGroups.UnitaryDualPairMetaplecticWeil.UnitaryDualPair

import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Symplectic Orthogonal Sums and Polarized Schrödinger–Weil Factorization

Orthogonal-sum bilinear forms, block-diagonal symplectic embeddings characterized by the `(-1, 1)`
sign involution, polarized Heisenberg central products, and tensor-product factorization of the
finite-field polarized Schrödinger representation and Weil operators under standard Lean axioms.

## Main definitions

* `PaperLib.WeilRepresentation.orthSumBilin`: orthogonal direct sum `ω₁ ⊕ ω₂` of bilinear forms.
* `PaperLib.WeilRepresentation.sympIsometrySubgroupCongr`: conjugation isomorphism
  `Sp(M₁, ω₁) ≃* Sp(M₂, ω₂)` induced by a form-preserving linear equivalence.
* `PaperLib.WeilRepresentation.sympProdEmbed`: block-diagonal embedding
  `Sp(M₁, ω₁) × Sp(M₂, ω₂) →* Sp(M₁ × M₂, ω₁ ⊕ ω₂)`.
* `PaperLib.WeilRepresentation.sympSignInvolution`: canonical block-sign involution
  `(x, y) ↦ (-x, y)` inside `Sp(M₁ × M₂, ω₁ ⊕ ω₂)`.
* `PaperLib.WeilRepresentation.prodBilin`, `PaperLib.WeilRepresentation.polarizedProdLinearEquiv`,
  `PaperLib.WeilRepresentation.heisenbergProdToSum`,
  `PaperLib.WeilRepresentation.heisenbergPolarizedProd`: direct-sum pairings and central-product
  homomorphisms for Heisenberg groups.
* `PaperLib.WeilRepresentation.schrodingerTensorEquiv`: canonical `ℂ`-linear equivalence
  `(X₁ → ℂ) ⊗_ℂ (X₂ → ℂ) ≃ₗ[ℂ] (X₁ × X₂ → ℂ)` on finite Schrödinger spaces.

## Main results

* `PaperLib.WeilRepresentation.nondegenerate_orthSumBilin`: orthogonal sums preserve
  nondegeneracy and alternating symmetry.
* `PaperLib.WeilRepresentation.mem_range_sympProdEmbed_iff_commute_involution`: when `2` is
  invertible, a symplectic isometry of `ω₁ ⊕ ω₂` is block-diagonal if and only if it commutes
  with `sympSignInvolution`.
* `PaperLib.WeilRepresentation.schrodingerTensorEquiv_intertwines_heisenberg`,
  `PaperLib.WeilRepresentation.schrodingerTensorEquiv_intertwines_weilSiegelLevi`,
  `PaperLib.WeilRepresentation.schrodingerTensorEquiv_intertwines_weilSiegelUnipotent`,
  `PaperLib.WeilRepresentation.schrodingerTensorEquiv_intertwines_weilWeylInversion`:
  tensor-product factorization of Heisenberg, Levi, unipotent, and Weyl inversion operators.

## References

* R. Howe, *Transcending Classical Invariant Theory*, J. Amer. Math. Soc. 2 (1989), 535–552.
* S. S. Kudla, *Splitting metaplectic covers of dual reductive pairs*, Israel J. Math. 87 (1994),
  361–401.
* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211.
-/

public section

namespace PaperLib

namespace WeilRepresentation

open PaperLib PaperLib.UnitaryDualPairWeil
open scoped TensorProduct

section SymplecticOrthSum

variable {F M₁ M₂ : Type*} [CommRing F]
  [AddCommGroup M₁] [Module F M₁] [AddCommGroup M₂] [Module F M₂]

/-- Orthogonal direct sum `ω₁ ⊕ ω₂` of two bilinear forms on `M₁ × M₂`. -/
def orthSumBilin (ω₁ : LinearMap.BilinForm F M₁) (ω₂ : LinearMap.BilinForm F M₂) :
    LinearMap.BilinForm F (M₁ × M₂) :=
  LinearMap.compl₁₂ ω₁ (LinearMap.fst F M₁ M₂) (LinearMap.fst F M₁ M₂) +
    LinearMap.compl₁₂ ω₂ (LinearMap.snd F M₁ M₂) (LinearMap.snd F M₁ M₂)

@[simp]
theorem orthSumBilin_apply (ω₁ : LinearMap.BilinForm F M₁) (ω₂ : LinearMap.BilinForm F M₂)
    (x y : M₁ × M₂) : orthSumBilin ω₁ ω₂ x y = ω₁ x.1 y.1 + ω₂ x.2 y.2 := by rfl

theorem isAlt_orthSumBilin {ω₁ : LinearMap.BilinForm F M₁} {ω₂ : LinearMap.BilinForm F M₂}
    (h₁ : ω₁.IsAlt) (h₂ : ω₂.IsAlt) : (orthSumBilin ω₁ ω₂).IsAlt := fun x ↦ by
  rw [orthSumBilin_apply, h₁ x.1, h₂ x.2, add_zero]

theorem separatingLeft_orthSumBilin {ω₁ : LinearMap.BilinForm F M₁}
    {ω₂ : LinearMap.BilinForm F M₂} (h₁ : ω₁.SeparatingLeft) (h₂ : ω₂.SeparatingLeft) :
    (orthSumBilin ω₁ ω₂).SeparatingLeft := by
  intro x hx
  ext
  · exact h₁ x.1 fun y₁ ↦ by simpa [orthSumBilin_apply] using hx (y₁, 0)
  · exact h₂ x.2 fun y₂ ↦ by simpa [orthSumBilin_apply] using hx (0, y₂)

theorem separatingRight_orthSumBilin {ω₁ : LinearMap.BilinForm F M₁}
    {ω₂ : LinearMap.BilinForm F M₂} (h₁ : ω₁.SeparatingRight) (h₂ : ω₂.SeparatingRight) :
    (orthSumBilin ω₁ ω₂).SeparatingRight := by
  intro y hy
  ext
  · exact h₁ y.1 fun x₁ ↦ by simpa [orthSumBilin_apply] using hy (x₁, 0)
  · exact h₂ y.2 fun x₂ ↦ by simpa [orthSumBilin_apply] using hy (0, x₂)

theorem nondegenerate_orthSumBilin {ω₁ : LinearMap.BilinForm F M₁}
    {ω₂ : LinearMap.BilinForm F M₂} (h₁ : ω₁.Nondegenerate) (h₂ : ω₂.Nondegenerate) :
    (orthSumBilin ω₁ ω₂).Nondegenerate :=
  ⟨separatingLeft_orthSumBilin h₁.1 h₂.1, separatingRight_orthSumBilin h₁.2 h₂.2⟩

/-- Conjugation isomorphism `Sp(M₁, ω₁) ≃* Sp(M₂, ω₂)` induced by a form-preserving linear
equivalence `e : M₁ ≃ₗ[F] M₂`. -/
def sympIsometrySubgroupCongr (ω₁ : LinearMap.BilinForm F M₁) (ω₂ : LinearMap.BilinForm F M₂)
    (e : M₁ ≃ₗ[F] M₂) (he : ∀ x y : M₁, ω₂ (e x) (e y) = ω₁ x y) :
    sympIsometrySubgroup ω₁ ≃* sympIsometrySubgroup ω₂ where
  toFun g := ⟨e.symm.trans (g.1.trans e), fun x y ↦ by
    have he' : ∀ u v : M₂, ω₁ (e.symm u) (e.symm v) = ω₂ u v := fun u v ↦ by
      simpa [e.apply_symm_apply] using (he (e.symm u) (e.symm v)).symm
    change ω₂ (e (g.1 (e.symm x))) (e (g.1 (e.symm y))) = ω₂ x y
    rw [he, g.2, he']⟩
  invFun h := ⟨e.trans (h.1.trans e.symm), fun x y ↦ by
    have he' : ∀ u v : M₂, ω₁ (e.symm u) (e.symm v) = ω₂ u v := fun u v ↦ by
      simpa [e.apply_symm_apply] using (he (e.symm u) (e.symm v)).symm
    change ω₁ (e.symm (h.1 (e x))) (e.symm (h.1 (e y))) = ω₁ x y
    rw [he', h.2, he]⟩
  left_inv g := Subtype.ext <| LinearEquiv.ext fun x ↦ by simp
  right_inv h := Subtype.ext <| LinearEquiv.ext fun x ↦ by simp
  map_mul' g₁ g₂ := Subtype.ext <| LinearEquiv.ext fun x ↦ by simp

@[simp]
theorem sympIsometrySubgroupCongr_apply_coe (ω₁ : LinearMap.BilinForm F M₁)
    (ω₂ : LinearMap.BilinForm F M₂) (e : M₁ ≃ₗ[F] M₂)
    (he : ∀ x y : M₁, ω₂ (e x) (e y) = ω₁ x y) (g : sympIsometrySubgroup ω₁) :
    ((sympIsometrySubgroupCongr ω₁ ω₂ e he g : sympIsometrySubgroup ω₂) : M₂ ≃ₗ[F] M₂) =
      e.symm.trans (g.1.trans e) := by rfl

@[simp]
theorem sympIsometrySubgroupCongr_symm_apply_coe (ω₁ : LinearMap.BilinForm F M₁)
    (ω₂ : LinearMap.BilinForm F M₂) (e : M₁ ≃ₗ[F] M₂)
    (he : ∀ x y : M₁, ω₂ (e x) (e y) = ω₁ x y) (h : sympIsometrySubgroup ω₂) :
    (((sympIsometrySubgroupCongr ω₁ ω₂ e he).symm h : sympIsometrySubgroup ω₁) :
        M₁ ≃ₗ[F] M₁) =
      e.trans (h.1.trans e.symm) := by rfl

/-- Block-diagonal embedding `Sp(M₁, ω₁) × Sp(M₂, ω₂) →* Sp(M₁ × M₂, ω₁ ⊕ ω₂)`. -/
def sympProdEmbed (ω₁ : LinearMap.BilinForm F M₁) (ω₂ : LinearMap.BilinForm F M₂) :
    sympIsometrySubgroup ω₁ × sympIsometrySubgroup ω₂ →*
      sympIsometrySubgroup (orthSumBilin ω₁ ω₂) where
  toFun p := ⟨p.1.1.prodCongr p.2.1, fun x y ↦ by
    simp only [orthSumBilin_apply, LinearEquiv.prodCongr_apply]
    rw [p.1.2 x.1 y.1, p.2.2 x.2 y.2]⟩
  map_one' := Subtype.ext <| LinearEquiv.ext fun ⟨_, _⟩ ↦ rfl
  map_mul' _ _ := Subtype.ext <| LinearEquiv.ext fun ⟨_, _⟩ ↦ rfl

@[simp]
theorem sympProdEmbed_apply (ω₁ : LinearMap.BilinForm F M₁) (ω₂ : LinearMap.BilinForm F M₂)
    (p : sympIsometrySubgroup ω₁ × sympIsometrySubgroup ω₂) (x : M₁ × M₂) :
    (sympProdEmbed ω₁ ω₂ p).1 x = (p.1.1 x.1, p.2.1 x.2) := by rfl

theorem sympProdEmbed_injective (ω₁ : LinearMap.BilinForm F M₁) (ω₂ : LinearMap.BilinForm F M₂) :
    Function.Injective (sympProdEmbed ω₁ ω₂) := by
  rintro ⟨g₁, g₂⟩ ⟨g₁', g₂'⟩ h
  ext x
  · exact congrArg (fun k : sympIsometrySubgroup (orthSumBilin ω₁ ω₂) ↦ (k.1 (x, 0)).1) h
  · exact congrArg (fun k : sympIsometrySubgroup (orthSumBilin ω₁ ω₂) ↦ (k.1 (0, x)).2) h

/-- The canonical block-sign involution `(x, y) ↦ (-x, y)` in `Sp(M₁ × M₂, ω₁ ⊕ ω₂)`. -/
def sympSignInvolution (ω₁ : LinearMap.BilinForm F M₁) (ω₂ : LinearMap.BilinForm F M₂) :
    sympIsometrySubgroup (orthSumBilin ω₁ ω₂) :=
  ⟨(LinearEquiv.neg F).prodCongr (LinearEquiv.refl F M₂), fun x y ↦ by
    simp only [orthSumBilin_apply, LinearEquiv.prodCongr_apply,
      LinearEquiv.neg_apply, LinearEquiv.refl_apply, map_neg, LinearMap.neg_apply, neg_neg]⟩

@[simp]
theorem sympSignInvolution_apply (ω₁ : LinearMap.BilinForm F M₁) (ω₂ : LinearMap.BilinForm F M₂)
    (x : M₁ × M₂) : (sympSignInvolution ω₁ ω₂).1 x = (-x.1, x.2) := by rfl

private theorem eq_zero_of_eq_neg {M : Type*} [Invertible (2 : F)]
    [AddCommGroup M] [Module F M] (z : M) (hz : z = -z) : z = 0 := by
  have hsum : (2 : F) • z = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hz
  have hscaled := congrArg (fun t : M ↦ (⅟(2 : F)) • t) hsum
  rwa [smul_smul, invOf_mul_self, one_smul, smul_zero] at hscaled

/-- When `2` is invertible in `F`, an element of `Sp(M₁ × M₂, ω₁ ⊕ ω₂)` is block-diagonal if and
only if it commutes with the `(-1, 1)` sign involution. -/
theorem mem_range_sympProdEmbed_iff_commute_involution [Invertible (2 : F)]
    (ω₁ : LinearMap.BilinForm F M₁) (ω₂ : LinearMap.BilinForm F M₂)
    (g : sympIsometrySubgroup (orthSumBilin ω₁ ω₂)) :
    g ∈ Set.range (sympProdEmbed ω₁ ω₂) ↔ Commute g (sympSignInvolution ω₁ ω₂) := by
  constructor
  · rintro ⟨⟨g₁, g₂⟩, rfl⟩
    apply Subtype.ext
    apply LinearEquiv.ext
    intro ⟨x, y⟩
    simp [sympProdEmbed_apply, sympSignInvolution_apply]
  · intro hc
    have hpres : ∀ (k : sympIsometrySubgroup (orthSumBilin ω₁ ω₂)),
        Commute k (sympSignInvolution ω₁ ω₂) →
          (∀ x : M₁, (k.1 (x, 0)).2 = 0) ∧ (∀ y : M₂, (k.1 (0, y)).1 = 0) := by
      intro k hk
      refine ⟨fun x ↦ eq_zero_of_eq_neg (F := F) _ ?_, fun y ↦ eq_zero_of_eq_neg (F := F) _ ?_⟩
      · have hpt := congrArg
          (fun s : sympIsometrySubgroup (orthSumBilin ω₁ ω₂) ↦ (s.1 (x, 0)).2) hk.eq
        have hL : ((k * sympSignInvolution ω₁ ω₂).1 (x, 0)).2 = -(k.1 (x, 0)).2 := by
          have hneg : (-x, (0 : M₂)) = -(x, (0 : M₂)) := Prod.ext rfl neg_zero.symm
          calc ((k * sympSignInvolution ω₁ ω₂).1 (x, 0)).2
              = (k.1 (-x, 0)).2 := by simp [sympSignInvolution_apply]
            _ = (k.1 (-(x, 0))).2 := by rw [hneg]
            _ = -(k.1 (x, 0)).2 := by rw [map_neg, Prod.snd_neg]
        have hR : ((sympSignInvolution ω₁ ω₂ * k).1 (x, 0)).2 = (k.1 (x, 0)).2 := by
          simp [sympSignInvolution_apply]
        rw [hL, hR] at hpt
        exact hpt.symm
      · have hpt := congrArg
          (fun s : sympIsometrySubgroup (orthSumBilin ω₁ ω₂) ↦ (s.1 (0, y)).1) hk.eq
        have hL : ((k * sympSignInvolution ω₁ ω₂).1 (0, y)).1 = (k.1 (0, y)).1 := by
          have hneg : (-(0 : M₁), y) = ((0 : M₁), y) := Prod.ext neg_zero rfl
          change (k.1 ((sympSignInvolution ω₁ ω₂).1 (0, y))).1 = (k.1 (0, y)).1
          rw [sympSignInvolution_apply, hneg]
        have hR : ((sympSignInvolution ω₁ ω₂ * k).1 (0, y)).1 = -(k.1 (0, y)).1 := by
          simp [sympSignInvolution_apply]
        rw [hL, hR] at hpt
        exact hpt
    obtain ⟨hgL, hgR⟩ := hpres g hc
    obtain ⟨hginvL, hginvR⟩ := hpres g⁻¹ hc.inv_left
    have hsplit1 : ∀ x : M₁, g.1 (x, 0) = ((g.1 (x, 0)).1, 0) :=
      fun x ↦ Prod.ext rfl (hgL x)
    have hsplit2 : ∀ y : M₂, g.1 (0, y) = (0, (g.1 (0, y)).2) :=
      fun y ↦ Prod.ext (hgR y) rfl
    have hinv1 : ∀ x : M₁, g.1.symm (x, 0) = ((g.1.symm (x, 0)).1, 0) :=
      fun x ↦ Prod.ext rfl (hginvL x)
    have hinv2 : ∀ y : M₂, g.1.symm (0, y) = (0, (g.1.symm (0, y)).2) :=
      fun y ↦ Prod.ext (hginvR y) rfl
    let e₁ : M₁ ≃ₗ[F] M₁ :=
      { toFun := fun x ↦ (g.1 (x, 0)).1
        invFun := fun x ↦ (g.1.symm (x, 0)).1
        map_add' := fun a b ↦ by
          have hmk : (a + b, (0 : M₂)) = (a, 0) + (b, 0) := Prod.ext rfl (add_zero 0).symm
          change (g.1 (a + b, 0)).1 = (g.1 (a, 0)).1 + (g.1 (b, 0)).1
          rw [hmk, map_add, Prod.fst_add]
        map_smul' := fun r a ↦ by
          have hmk : (r • a, (0 : M₂)) = r • (a, (0 : M₂)) := Prod.ext rfl (smul_zero r).symm
          change (g.1 (r • a, 0)).1 = r • (g.1 (a, 0)).1
          rw [hmk, map_smul]; rfl
        left_inv := fun x ↦ by
          have := congrArg (fun p : M₁ × M₂ ↦ (g.1.symm p).1) (hsplit1 x)
          simpa using this.symm
        right_inv := fun x ↦ by
          have := congrArg (fun p : M₁ × M₂ ↦ (g.1 p).1) (hinv1 x)
          simpa using this.symm }
    let e₂ : M₂ ≃ₗ[F] M₂ :=
      { toFun := fun y ↦ (g.1 (0, y)).2
        invFun := fun y ↦ (g.1.symm (0, y)).2
        map_add' := fun a b ↦ by
          have hmk : ((0 : M₁), a + b) = (0, a) + (0, b) := Prod.ext (add_zero 0).symm rfl
          change (g.1 (0, a + b)).2 = (g.1 (0, a)).2 + (g.1 (0, b)).2
          rw [hmk, map_add, Prod.snd_add]
        map_smul' := fun r a ↦ by
          have hmk : ((0 : M₁), r • a) = r • ((0 : M₁), a) := Prod.ext (smul_zero r).symm rfl
          change (g.1 (0, r • a)).2 = r • (g.1 (0, a)).2
          rw [hmk, map_smul]; rfl
        left_inv := fun y ↦ by
          have := congrArg (fun p : M₁ × M₂ ↦ (g.1.symm p).2) (hsplit2 y)
          simpa using this.symm
        right_inv := fun y ↦ by
          have := congrArg (fun p : M₁ × M₂ ↦ (g.1 p).2) (hinv2 y)
          simpa using this.symm }
    have he₁ : e₁ ∈ sympIsometrySubgroup ω₁ := fun x y ↦ by
      have hp := g.2 (x, 0) (y, 0)
      rw [hsplit1 x, hsplit1 y] at hp
      simpa [orthSumBilin_apply, e₁] using hp
    have he₂ : e₂ ∈ sympIsometrySubgroup ω₂ := fun x y ↦ by
      have hp := g.2 (0, x) (0, y)
      rw [hsplit2 x, hsplit2 y] at hp
      simpa [orthSumBilin_apply, e₂] using hp
    refine ⟨(⟨e₁, he₁⟩, ⟨e₂, he₂⟩), Subtype.ext <| LinearEquiv.ext fun ⟨x, y⟩ ↦ ?_⟩
    have hxy : (x, y) = (x, 0) + (0, y) := by ext <;> simp
    rw [sympProdEmbed_apply]
    conv_rhs => rw [hxy, map_add, hsplit1 x, hsplit2 y]
    ext <;> simp [e₁, e₂]

end SymplecticOrthSum

/-- Rearrangement equivalence `(X₁ × Y₁) × (X₂ × Y₂) ≃ₗ[F] (X₁ × X₂) × (Y₁ × Y₂)` linking
orthogonal sums of polarized symplectic spaces to product pairings. -/
def polarizedProdLinearEquiv (F X₁ X₂ Y₁ Y₂ : Type*) [CommSemiring F]
    [AddCommMonoid X₁] [Module F X₁] [AddCommMonoid X₂] [Module F X₂]
    [AddCommMonoid Y₁] [Module F Y₁] [AddCommMonoid Y₂] [Module F Y₂] :
    ((X₁ × Y₁) × (X₂ × Y₂)) ≃ₗ[F] ((X₁ × X₂) × (Y₁ × Y₂)) where
  toFun u := ((u.1.1, u.2.1), (u.1.2, u.2.2))
  invFun v := ((v.1.1, v.2.1), (v.1.2, v.2.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem polarizedProdLinearEquiv_apply {F X₁ X₂ Y₁ Y₂ : Type*} [CommSemiring F]
    [AddCommMonoid X₁] [Module F X₁] [AddCommMonoid X₂] [Module F X₂]
    [AddCommMonoid Y₁] [Module F Y₁] [AddCommMonoid Y₂] [Module F Y₂]
    (u : (X₁ × Y₁) × (X₂ × Y₂)) :
    polarizedProdLinearEquiv F X₁ X₂ Y₁ Y₂ u = ((u.1.1, u.2.1), (u.1.2, u.2.2)) := by rfl

@[simp]
theorem polarizedProdLinearEquiv_symm_apply {F X₁ X₂ Y₁ Y₂ : Type*} [CommSemiring F]
    [AddCommMonoid X₁] [Module F X₁] [AddCommMonoid X₂] [Module F X₂]
    [AddCommMonoid Y₁] [Module F Y₁] [AddCommMonoid Y₂] [Module F Y₂]
    (v : (X₁ × X₂) × (Y₁ × Y₂)) :
    (polarizedProdLinearEquiv F X₁ X₂ Y₁ Y₂).symm v = ((v.1.1, v.2.1), (v.1.2, v.2.2)) := by rfl

section PolarizedSchrodingerTensor

variable {F X₁ X₂ Y₁ Y₂ M₁ M₂ : Type*} [CommRing F]
  [AddCommGroup X₁] [Module F X₁] [AddCommGroup X₂] [Module F X₂]
  [AddCommGroup Y₁] [Module F Y₁] [AddCommGroup Y₂] [Module F Y₂]
  [AddCommGroup M₁] [Module F M₁] [AddCommGroup M₂] [Module F M₂]

/-- Direct-sum pairing `(β₁ ⊕ β₂) (x₁, x₂) (y₁, y₂) = β₁ x₁ y₁ + β₂ x₂ y₂` for two bilinear
pairings. -/
def prodBilin (β₁ : X₁ →ₗ[F] Y₁ →ₗ[F] F) (β₂ : X₂ →ₗ[F] Y₂ →ₗ[F] F) :
    (X₁ × X₂) →ₗ[F] (Y₁ × Y₂) →ₗ[F] F :=
  (β₁.comp (LinearMap.fst F X₁ X₂)).compl₂ (LinearMap.fst F Y₁ Y₂) +
    (β₂.comp (LinearMap.snd F X₁ X₂)).compl₂ (LinearMap.snd F Y₁ Y₂)

@[simp]
theorem prodBilin_apply (β₁ : X₁ →ₗ[F] Y₁ →ₗ[F] F) (β₂ : X₂ →ₗ[F] Y₂ →ₗ[F] F)
    (x : X₁ × X₂) (y : Y₁ × Y₂) :
    prodBilin β₁ β₂ x y = β₁ x.1 y.1 + β₂ x.2 y.2 := by rfl

theorem polarizedSympForm_prodBilin_equiv (β₁ : X₁ →ₗ[F] Y₁ →ₗ[F] F) (β₂ : X₂ →ₗ[F] Y₂ →ₗ[F] F)
    (u v : (X₁ × Y₁) × (X₂ × Y₂)) :
    polarizedSympForm (prodBilin β₁ β₂)
        (polarizedProdLinearEquiv F X₁ X₂ Y₁ Y₂ u)
        (polarizedProdLinearEquiv F X₁ X₂ Y₁ Y₂ v) =
      orthSumBilin (polarizedSympForm β₁) (polarizedSympForm β₂) u v := by
  simp only [polarizedSympForm_apply, polarizedProdLinearEquiv_apply, prodBilin_apply,
    orthSumBilin_apply]
  ring

section HeisenbergProd

variable [Invertible (2 : F)]

/-- Isomorphism `HeisenbergGroup ω₁ ≃* HeisenbergGroup ω₂` induced by a form-preserving linear
equivalence `e : M₁ ≃ₗ[F] M₂`. -/
def heisenbergCongr (ω₁ : LinearMap.BilinForm F M₁) (ω₂ : LinearMap.BilinForm F M₂)
    (e : M₁ ≃ₗ[F] M₂) (he : ∀ x y : M₁, ω₂ (e x) (e y) = ω₁ x y) :
    HeisenbergGroup ω₁ ≃* HeisenbergGroup ω₂ where
  toFun h := ⟨e h.vec, h.center⟩
  invFun h := ⟨e.symm h.vec, h.center⟩
  left_inv h := by ext <;> simp
  right_inv h := by ext <;> simp
  map_mul' h₁ h₂ := by
    ext
    · simp [heisenbergGroup_mul_vec]
    · simp [heisenbergGroup_mul_center, he]

@[simp]
theorem heisenbergCongr_vec (ω₁ : LinearMap.BilinForm F M₁) (ω₂ : LinearMap.BilinForm F M₂)
    (e : M₁ ≃ₗ[F] M₂) (he : ∀ x y : M₁, ω₂ (e x) (e y) = ω₁ x y) (h : HeisenbergGroup ω₁) :
    (heisenbergCongr ω₁ ω₂ e he h).vec = e h.vec := by rfl

@[simp]
theorem heisenbergCongr_center (ω₁ : LinearMap.BilinForm F M₁) (ω₂ : LinearMap.BilinForm F M₂)
    (e : M₁ ≃ₗ[F] M₂) (he : ∀ x y : M₁, ω₂ (e x) (e y) = ω₁ x y) (h : HeisenbergGroup ω₁) :
    (heisenbergCongr ω₁ ω₂ e he h).center = h.center := by rfl

/-- Left factor inclusion `H(M₁, ω₁) →* H(M₁ × M₂, ω₁ ⊕ ω₂)`. -/
def heisenbergInl (ω₁ : LinearMap.BilinForm F M₁) (ω₂ : LinearMap.BilinForm F M₂) :
    HeisenbergGroup ω₁ →* HeisenbergGroup (orthSumBilin ω₁ ω₂) where
  toFun h := ⟨(h.vec, 0), h.center⟩
  map_one' := by
    refine HeisenbergGroup.ext ?_ ?_ <;> simp
  map_mul' h₁ h₂ := by
    refine HeisenbergGroup.ext ?_ ?_
    · simp
    · simp

@[simp]
theorem heisenbergInl_vec (ω₁ : LinearMap.BilinForm F M₁) (ω₂ : LinearMap.BilinForm F M₂)
    (h : HeisenbergGroup ω₁) : (heisenbergInl ω₁ ω₂ h).vec = (h.vec, 0) := by rfl

@[simp]
theorem heisenbergInl_center (ω₁ : LinearMap.BilinForm F M₁) (ω₂ : LinearMap.BilinForm F M₂)
    (h : HeisenbergGroup ω₁) : (heisenbergInl ω₁ ω₂ h).center = h.center := by rfl

/-- Right factor inclusion `H(M₂, ω₂) →* H(M₁ × M₂, ω₁ ⊕ ω₂)`. -/
def heisenbergInr (ω₁ : LinearMap.BilinForm F M₁) (ω₂ : LinearMap.BilinForm F M₂) :
    HeisenbergGroup ω₂ →* HeisenbergGroup (orthSumBilin ω₁ ω₂) where
  toFun h := ⟨(0, h.vec), h.center⟩
  map_one' := by
    refine HeisenbergGroup.ext ?_ ?_ <;> simp
  map_mul' h₁ h₂ := by
    refine HeisenbergGroup.ext ?_ ?_
    · simp
    · simp

@[simp]
theorem heisenbergInr_vec (ω₁ : LinearMap.BilinForm F M₁) (ω₂ : LinearMap.BilinForm F M₂)
    (h : HeisenbergGroup ω₂) : (heisenbergInr ω₁ ω₂ h).vec = (0, h.vec) := by rfl

@[simp]
theorem heisenbergInr_center (ω₁ : LinearMap.BilinForm F M₁) (ω₂ : LinearMap.BilinForm F M₂)
    (h : HeisenbergGroup ω₂) : (heisenbergInr ω₁ ω₂ h).center = h.center := by rfl

theorem commute_heisenbergInl_heisenbergInr (ω₁ : LinearMap.BilinForm F M₁)
    (ω₂ : LinearMap.BilinForm F M₂) (h₁ : HeisenbergGroup ω₁) (h₂ : HeisenbergGroup ω₂) :
    Commute (heisenbergInl ω₁ ω₂ h₁) (heisenbergInr ω₁ ω₂ h₂) := by
  refine HeisenbergGroup.ext ?_ ?_
  · simp [add_comm]
  · simp [add_comm]

/-- Central-product homomorphism `H(ω₁) × H(ω₂) →* H(ω₁ ⊕ ω₂)` amalgamating centers. -/
def heisenbergProdToSum (ω₁ : LinearMap.BilinForm F M₁) (ω₂ : LinearMap.BilinForm F M₂) :
    HeisenbergGroup ω₁ × HeisenbergGroup ω₂ →* HeisenbergGroup (orthSumBilin ω₁ ω₂) where
  toFun p := heisenbergInl ω₁ ω₂ p.1 * heisenbergInr ω₁ ω₂ p.2
  map_one' := by simp
  map_mul' p q := by
    calc heisenbergInl ω₁ ω₂ (p.1 * q.1) * heisenbergInr ω₁ ω₂ (p.2 * q.2)
        = (heisenbergInl ω₁ ω₂ p.1 * heisenbergInl ω₁ ω₂ q.1) *
            (heisenbergInr ω₁ ω₂ p.2 * heisenbergInr ω₁ ω₂ q.2) := by
          simp only [map_mul]
      _ = heisenbergInl ω₁ ω₂ p.1 *
            ((heisenbergInl ω₁ ω₂ q.1 * heisenbergInr ω₁ ω₂ p.2) *
              heisenbergInr ω₁ ω₂ q.2) := by
          simp only [mul_assoc]
      _ = heisenbergInl ω₁ ω₂ p.1 *
            ((heisenbergInr ω₁ ω₂ p.2 * heisenbergInl ω₁ ω₂ q.1) *
              heisenbergInr ω₁ ω₂ q.2) := by
          rw [(commute_heisenbergInl_heisenbergInr ω₁ ω₂ q.1 p.2).eq]
      _ = (heisenbergInl ω₁ ω₂ p.1 * heisenbergInr ω₁ ω₂ p.2) *
            (heisenbergInl ω₁ ω₂ q.1 * heisenbergInr ω₁ ω₂ q.2) := by
          simp only [mul_assoc]

@[simp]
theorem heisenbergProdToSum_vec (ω₁ : LinearMap.BilinForm F M₁) (ω₂ : LinearMap.BilinForm F M₂)
    (h₁ : HeisenbergGroup ω₁) (h₂ : HeisenbergGroup ω₂) :
    (heisenbergProdToSum ω₁ ω₂ (h₁, h₂)).vec = (h₁.vec, h₂.vec) := by
  simp [heisenbergProdToSum]

@[simp]
theorem heisenbergProdToSum_center (ω₁ : LinearMap.BilinForm F M₁)
    (ω₂ : LinearMap.BilinForm F M₂) (h₁ : HeisenbergGroup ω₁) (h₂ : HeisenbergGroup ω₂) :
    (heisenbergProdToSum ω₁ ω₂ (h₁, h₂)).center = h₁.center + h₂.center := by
  simp [heisenbergProdToSum]

theorem mem_ker_heisenbergProdToSum_iff (ω₁ : LinearMap.BilinForm F M₁)
    (ω₂ : LinearMap.BilinForm F M₂) (p : HeisenbergGroup ω₁ × HeisenbergGroup ω₂) :
    p ∈ (heisenbergProdToSum ω₁ ω₂).ker ↔
      p.1.vec = 0 ∧ p.2.vec = 0 ∧ p.1.center + p.2.center = 0 := by
  rcases p with ⟨h₁, h₂⟩
  rw [MonoidHom.mem_ker, HeisenbergGroup.ext_iff]
  simp [Prod.ext_iff, and_assoc]

/-- Polarized Heisenberg product homomorphism `H(ω_β₁) × H(ω_β₂) →* H(ω_{β₁ ⊕ β₂})`. -/
def heisenbergPolarizedProd (β₁ : X₁ →ₗ[F] Y₁ →ₗ[F] F) (β₂ : X₂ →ₗ[F] Y₂ →ₗ[F] F) :
    HeisenbergGroup (polarizedSympForm β₁) × HeisenbergGroup (polarizedSympForm β₂) →*
      HeisenbergGroup (polarizedSympForm (prodBilin β₁ β₂)) :=
  (heisenbergCongr (orthSumBilin (polarizedSympForm β₁) (polarizedSympForm β₂))
      (polarizedSympForm (prodBilin β₁ β₂))
      (polarizedProdLinearEquiv F X₁ X₂ Y₁ Y₂)
      (fun u v ↦ polarizedSympForm_prodBilin_equiv β₁ β₂ u v)).toMonoidHom.comp
    (heisenbergProdToSum (polarizedSympForm β₁) (polarizedSympForm β₂))

@[simp]
theorem heisenbergPolarizedProd_vec (β₁ : X₁ →ₗ[F] Y₁ →ₗ[F] F) (β₂ : X₂ →ₗ[F] Y₂ →ₗ[F] F)
    (h₁ : HeisenbergGroup (polarizedSympForm β₁))
    (h₂ : HeisenbergGroup (polarizedSympForm β₂)) :
    (heisenbergPolarizedProd β₁ β₂ (h₁, h₂)).vec =
      ((h₁.vec.1, h₂.vec.1), (h₁.vec.2, h₂.vec.2)) := by
  simp [heisenbergPolarizedProd]

@[simp]
theorem heisenbergPolarizedProd_center (β₁ : X₁ →ₗ[F] Y₁ →ₗ[F] F) (β₂ : X₂ →ₗ[F] Y₂ →ₗ[F] F)
    (h₁ : HeisenbergGroup (polarizedSympForm β₁))
    (h₂ : HeisenbergGroup (polarizedSympForm β₂)) :
    (heisenbergPolarizedProd β₁ β₂ (h₁, h₂)).center = h₁.center + h₂.center := by
  simp [heisenbergPolarizedProd]

end HeisenbergProd

section SchrodingerTensor

/-- Canonical `ℂ`-linear isomorphism `(X₁ → ℂ) ⊗_ℂ (X₂ → ℂ) ≃ (X₁ × X₂ → ℂ)` for finite
Schrödinger configuration spaces. -/
noncomputable def schrodingerTensorEquiv (X₁ X₂ : Type*) [Fintype X₁] [Fintype X₂]
    [DecidableEq X₁] [DecidableEq X₂] :
    (X₁ → ℂ) ⊗[ℂ] (X₂ → ℂ) ≃ₗ[ℂ] (X₁ × X₂ → ℂ) := by
  let toFun : (X₁ → ℂ) ⊗[ℂ] (X₂ → ℂ) →ₗ[ℂ] (X₁ × X₂ → ℂ) :=
    TensorProduct.lift
      { toFun := fun f₁ ↦
          { toFun := fun f₂ x ↦ f₁ x.1 * f₂ x.2
            map_add' := fun f₂ g₂ ↦ by ext x; simp [mul_add]
            map_smul' := fun c f₂ ↦ by ext x; simp [mul_left_comm] }
        map_add' := fun f₁ g₁ ↦ by ext f₂ x; simp [add_mul]
        map_smul' := fun c f₁ ↦ by ext f₂ x; simp [mul_assoc] }
  let invFun : (X₁ × X₂ → ℂ) →ₗ[ℂ] (X₁ → ℂ) ⊗[ℂ] (X₂ → ℂ) :=
    { toFun := fun G ↦
        ∑ x₁ : X₁, ∑ x₂ : X₂, G (x₁, x₂) •
          ((Pi.single x₁ (1 : ℂ) : X₁ → ℂ) ⊗ₜ[ℂ] (Pi.single x₂ (1 : ℂ) : X₂ → ℂ))
      map_add' := fun G₁ G₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c G ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← smul_smul,
          ← Finset.smul_sum] }
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · apply LinearMap.ext
    intro G
    ext ⟨y₁, y₂⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply, toFun, invFun, LinearMap.coe_mk,
      AddHom.coe_mk, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      TensorProduct.lift.tmul]
    simp [Pi.single_apply]
  · apply TensorProduct.ext'
    intro f₁ f₂
    simp only [LinearMap.comp_apply, LinearMap.id_apply, toFun, invFun, LinearMap.coe_mk,
      AddHom.coe_mk, TensorProduct.lift.tmul]
    have h₁ : f₁ = ∑ x₁ : X₁, f₁ x₁ • (Pi.single x₁ (1 : ℂ) : X₁ → ℂ) := by
      ext y₁; simp [Pi.single_apply]
    have h₂ : f₂ = ∑ x₂ : X₂, f₂ x₂ • (Pi.single x₂ (1 : ℂ) : X₂ → ℂ) := by
      ext y₂; simp [Pi.single_apply]
    conv_rhs => rw [h₁, h₂, TensorProduct.sum_tmul]
    simp only [TensorProduct.tmul_sum, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      smul_smul, mul_comm]

@[simp]
theorem schrodingerTensorEquiv_apply_tmul (X₁ X₂ : Type*) [Fintype X₁] [Fintype X₂]
    [DecidableEq X₁] [DecidableEq X₂] (f₁ : X₁ → ℂ) (f₂ : X₂ → ℂ) (x : X₁ × X₂) :
    schrodingerTensorEquiv X₁ X₂ (f₁ ⊗ₜ[ℂ] f₂) x = f₁ x.1 * f₂ x.2 := by
  simp [schrodingerTensorEquiv]

/-- The polarized Schrödinger representation factors across orthogonal sums as a tensor product. -/
theorem schrodingerTensorEquiv_intertwines_heisenberg [Invertible (2 : F)]
    [Fintype X₁] [Fintype X₂] [DecidableEq X₁] [DecidableEq X₂]
    (β₁ : X₁ →ₗ[F] Y₁ →ₗ[F] F) (β₂ : X₂ →ₗ[F] Y₂ →ₗ[F] F) (ψ : AddChar F ℂ)
    (h₁ : HeisenbergGroup (polarizedSympForm β₁))
    (h₂ : HeisenbergGroup (polarizedSympForm β₂)) :
    (schrodingerTensorEquiv X₁ X₂).toLinearMap.comp
        (TensorProduct.map (schrodingerRep β₁ ψ h₁) (schrodingerRep β₂ ψ h₂)) =
      (schrodingerRep (prodBilin β₁ β₂) ψ (heisenbergPolarizedProd β₁ β₂ (h₁, h₂))).comp
        (schrodingerTensorEquiv X₁ X₂).toLinearMap := by
  apply TensorProduct.ext'
  intro f₁ f₂
  ext ⟨x₁, x₂⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    schrodingerTensorEquiv_apply_tmul, schrodingerRep_apply, heisenbergPolarizedProd_center,
    heisenbergPolarizedProd_vec, prodBilin_apply, Prod.fst_add, Prod.snd_add]
  have hadd : (h₁.center + β₁ x₁ h₁.vec.2 + ⅟2 * β₁ h₁.vec.1 h₁.vec.2) +
      (h₂.center + β₂ x₂ h₂.vec.2 + ⅟2 * β₂ h₂.vec.1 h₂.vec.2) =
      h₁.center + h₂.center + (β₁ x₁ h₁.vec.2 + β₂ x₂ h₂.vec.2) +
        ⅟2 * (β₁ h₁.vec.1 h₁.vec.2 + β₂ h₂.vec.1 h₂.vec.2) := by ring
  rw [← mul_assoc, mul_assoc (ψ _), mul_comm (f₁ _), ← mul_assoc (ψ _), ← AddChar.map_add_eq_mul,
    hadd]
  ring

/-- The Weil Siegel Levi action factors across orthogonal sums as a tensor product. -/
theorem schrodingerTensorEquiv_intertwines_weilSiegelLevi
    [Fintype X₁] [Fintype X₂] [DecidableEq X₁] [DecidableEq X₂]
    (a₁ : X₁ ≃ₗ[F] X₁) (a₂ : X₂ ≃ₗ[F] X₂) (s₁ s₂ : ℂ) :
    (schrodingerTensorEquiv X₁ X₂).toLinearMap.comp
        (TensorProduct.map (weilSiegelLevi a₁ s₁) (weilSiegelLevi a₂ s₂)) =
      (weilSiegelLevi (a₁.prodCongr a₂) (s₁ * s₂)).comp
        (schrodingerTensorEquiv X₁ X₂).toLinearMap := by
  apply TensorProduct.ext'
  intro f₁ f₂
  ext ⟨x₁, x₂⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    schrodingerTensorEquiv_apply_tmul, weilSiegelLevi_apply, LinearEquiv.prodCongr_symm,
    LinearEquiv.prodCongr_apply]
  ring

/-- The Weil Siegel unipotent action factors across orthogonal sums as a tensor product. -/
theorem schrodingerTensorEquiv_intertwines_weilSiegelUnipotent [Invertible (2 : F)]
    [Fintype X₁] [Fintype X₂] [DecidableEq X₁] [DecidableEq X₂]
    (β₁ : X₁ →ₗ[F] Y₁ →ₗ[F] F) (β₂ : X₂ →ₗ[F] Y₂ →ₗ[F] F) (ψ : AddChar F ℂ)
    (b₁ : X₁ →ₗ[F] Y₁) (b₂ : X₂ →ₗ[F] Y₂) :
    (schrodingerTensorEquiv X₁ X₂).toLinearMap.comp
        (TensorProduct.map (weilSiegelUnipotent β₁ ψ b₁) (weilSiegelUnipotent β₂ ψ b₂)) =
      (weilSiegelUnipotent (prodBilin β₁ β₂) ψ (b₁.prodMap b₂)).comp
        (schrodingerTensorEquiv X₁ X₂).toLinearMap := by
  apply TensorProduct.ext'
  intro f₁ f₂
  ext ⟨x₁, x₂⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    schrodingerTensorEquiv_apply_tmul, weilSiegelUnipotent_apply, LinearMap.prodMap_apply,
    prodBilin_apply]
  rw [mul_assoc, ← mul_assoc (f₁ x₁), mul_comm (f₁ x₁), mul_assoc (ψ _), ← mul_assoc,
    ← AddChar.map_add_eq_mul, mul_add]

/-- The Weil Weyl inversion operator factors across orthogonal sums as a tensor product. -/
theorem schrodingerTensorEquiv_intertwines_weilWeylInversion
    [Fintype X₁] [Fintype X₂] [DecidableEq X₁] [DecidableEq X₂]
    (β₁ : X₁ →ₗ[F] Y₁ →ₗ[F] F) (β₂ : X₂ →ₗ[F] Y₂ →ₗ[F] F) (ψ : AddChar F ℂ)
    (J₁ : X₁ ≃ₗ[F] Y₁) (J₂ : X₂ ≃ₗ[F] Y₂) (γ₁ γ₂ : ℂ) :
    (schrodingerTensorEquiv X₁ X₂).toLinearMap.comp
        (TensorProduct.map (weilWeylInversion β₁ ψ J₁ γ₁) (weilWeylInversion β₂ ψ J₂ γ₂)) =
      (weilWeylInversion (prodBilin β₁ β₂) ψ (J₁.prodCongr J₂) (γ₁ * γ₂)).comp
        (schrodingerTensorEquiv X₁ X₂).toLinearMap := by
  apply TensorProduct.ext'
  intro f₁ f₂
  ext ⟨x₁, x₂⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    schrodingerTensorEquiv_apply_tmul, weilWeylInversion_apply, Fintype.card_prod, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul, mul_inv, Fintype.sum_prod_type,
    LinearEquiv.prodCongr_apply, prodBilin_apply, neg_add, AddChar.map_add_eq_mul]
  rw [show (∑ x₁' : X₁, ∑ x₂' : X₂, ψ (-β₁ x₁ (J₁ x₁')) * ψ (-β₂ x₂ (J₂ x₂')) *
        (f₁ x₁' * f₂ x₂')) =
      (∑ x₁' : X₁, ψ (-β₁ x₁ (J₁ x₁')) * f₁ x₁') *
        (∑ x₂' : X₂, ψ (-β₂ x₂ (J₂ x₂')) * f₂ x₂') by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

end SchrodingerTensor

end PolarizedSchrodingerTensor

end WeilRepresentation

end PaperLib
