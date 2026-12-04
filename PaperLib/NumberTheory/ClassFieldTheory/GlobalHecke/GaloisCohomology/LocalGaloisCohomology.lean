/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib

/-!
# Continuous Local Galois Cohomology, Cartier Pairings, and Shapiro Surjectivity

Continuous Galois cohomology `H^n(Γ, M)` in all degrees `n : ℕ` with its long exact sequence,
normalized local absolute values and Euler-Poincare characteristics, perfect `ℚ/ℤ`-pairings,
Cartier biduality and cup-product pairings (`localTatePairing`), Kummer identification in
degree `2`, and Shapiro surjectivity in degrees `1` and `2`.

References: Tate (ICM Stockholm, 1962); Milne, *Arithmetic Duality Theorems* (2006), Ch. I;
Neukirch-Schmidt-Wingberg, *Cohomology of Number Fields* (2008), Ch. VII.
-/

public section
noncomputable section
namespace PaperLib

open Function Submodule AddSubgroup QuotientAddGroup Ideal

/-! ## Section 1: Continuous Galois cohomology in all degrees -/

section ContinuousCohomology
variable {R Γ : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ]


end ContinuousCohomology

/-! ## Section 2: Normalized local absolute value, Euler characteristic, and pairings -/

section PairingAndEulerAPI


/-- An injective homomorphism `f : X →+ Y` has `|im f| = |X|`. -/
theorem card_range_of_injective {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {f : X →+ Y} (hf : Injective f) : Nat.card f.range = Nat.card X :=
  (Nat.card_congr (Equiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩)).symm

end PairingAndEulerAPI

/-! ## Section 3: Cartier biduality, cup pairings, Kummer H², and Shapiro surjectivity -/


/-! ## Section 4: Ground evaluations and sharpness -/


/-! ## Section 5: Equivariant homomorphism counts for Higman-projective modules -/

section HigmanExact
open Representation (IntertwiningMap)

private abbrev lMul (l : ℕ) (Y : Type) [AddCommGroup Y] : Y →ₗ[ℤ] Y := l • LinearMap.id
private abbrev IHom {Δ X Y : Type} [Group Δ] [AddCommGroup X] [AddCommGroup Y]
    (σ : Representation ℤ Δ X) (ρ : Representation ℤ Δ Y) := σ.IntertwiningMap ρ

variable {Δ B : Type} [Group Δ] [AddCommGroup B]

/-- Restriction of a `ℤ`-linear representation `ρ` of `Δ` to a `Δ`-stable `ℤ`-submodule `S`. -/
@[expose] def subRep {Y : Type} [AddCommGroup Y] (ρ : Representation ℤ Δ Y) (S : Submodule ℤ Y)
    (hS : ∀ δ, S ≤ S.comap (ρ δ)) : Representation ℤ Δ S where
  toFun δ := { toFun := fun y ↦ ⟨ρ δ y.1, hS δ y.2⟩
               map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
               map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  map_one' := LinearMap.ext fun _ ↦ Subtype.ext (by simp)
  map_mul' _ _ := LinearMap.ext fun _ ↦ Subtype.ext (by simp)

/-- Induced `ℤ`-linear representation of `Δ` on the quotient `Y ⧸ S` by a `Δ`-stable submodule. -/
@[expose] def mkQuotRep {Y : Type} [AddCommGroup Y] (ρ : Representation ℤ Δ Y) (S : Submodule ℤ Y)
    (hS : ∀ δ, S ≤ S.comap (ρ δ)) : Representation ℤ Δ (Y ⧸ S) where
  toFun δ := Submodule.mapQ _ _ (ρ δ) (hS δ)
  map_one' := Submodule.linearMap_qext _ (LinearMap.ext fun _ ↦ by simp)
  map_mul' _ _ := Submodule.linearMap_qext _ (LinearMap.ext fun _ ↦ by simp)

/-- The `l`-torsion subrepresentation `Y[l]` of a `ℤ`-linear representation `ρ` of `Δ`. -/
@[expose] def kerRep (l : ℕ) {Y : Type} [AddCommGroup Y] (ρ : Representation ℤ Δ Y) :
    Representation ℤ Δ (l • LinearMap.id (R := ℤ) (M := Y)).ker :=
  subRep ρ _ fun δ y hy ↦ by
    change l • ρ δ y = 0; rw [← map_nsmul, show l • y = 0 from hy, map_zero]

/-- The `l`-cotorsion quotient representation `Y / lY` of a `ℤ`-linear representation `ρ` of `Δ`. -/
@[expose] def quotRep (l : ℕ) {Y : Type} [AddCommGroup Y] (ρ : Representation ℤ Δ Y) :
    Representation ℤ Δ (Y ⧸ (l • LinearMap.id (R := ℤ) (M := Y)).range) :=
  mkQuotRep ρ _ fun δ _ ⟨y, hy⟩ ↦
    ⟨ρ δ y, by rw [← hy]; change l • ρ δ y = ρ δ (l • y); rw [map_nsmul]⟩

private def postCompHom {σ : Representation ℤ Δ B} {Y₁ Y₂ : Type} [AddCommGroup Y₁]
    [AddCommGroup Y₂] {ρ₁ : Representation ℤ Δ Y₁} {ρ₂ : Representation ℤ Δ Y₂}
    (f : IHom ρ₁ ρ₂) : IHom σ ρ₁ →+ IHom σ ρ₂ :=
  AddMonoidHom.mk' (fun u ↦ f.comp u) fun _ _ ↦
    IntertwiningMap.ext (LinearMap.ext fun _ ↦ f.toLinearMap.map_add _ _)

/-- Equivalent representations have the same number of intertwining maps from `σB`. -/
theorem card_intertwiningMap_equiv {σB : Representation ℤ Δ B} {Y₁ Y₂ : Type}
    [AddCommGroup Y₁] [AddCommGroup Y₂] {ρ₁ : Representation ℤ Δ Y₁} {ρ₂ : Representation ℤ Δ Y₂}
    (e : ρ₁.Equiv ρ₂) : Nat.card (σB.IntertwiningMap ρ₁) = Nat.card (σB.IntertwiningMap ρ₂) :=
  Nat.card_congr
    { toFun := fun f ↦ e.toIntertwiningMap.comp f
      invFun := fun f ↦ e.symm.toIntertwiningMap.comp f
      left_inv := fun _ ↦ IntertwiningMap.ext (LinearMap.ext fun _ ↦ e.symm_apply_apply _)
      right_inv := fun _ ↦ IntertwiningMap.ext (LinearMap.ext fun _ ↦ e.apply_symm_apply _) }

/-- Intertwining maps into a subsingleton representation form a subsingleton. -/
theorem subsingleton_intertwiningMap {Y : Type} [AddCommGroup Y] [Subsingleton Y]
    {σB : Representation ℤ Δ B} {ρ : Representation ℤ Δ Y} :
    Subsingleton (σB.IntertwiningMap ρ) :=
  subsingleton_iff.mpr fun _ _ ↦ IntertwiningMap.ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)

private lemma finite_of_exact {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Finite X] [Finite Z] {f : X →+ Y} {g : Y →+ Z} (h : Exact f g) : Finite Y := by
  have : Finite g.ker := Finite.of_surjective
    (fun x : X ↦ (⟨f x, h.apply_apply_eq_zero x⟩ : g.ker))
    fun ⟨y, hy⟩ ↦ let ⟨x, hx⟩ := (h y).mp hy; ⟨x, Subtype.ext hx⟩
  refine Finite.of_injective (fun y : Y ↦
    (g.rangeRestrict y, (⟨y - surjInv g.rangeRestrict_surjective (g.rangeRestrict y), by
      change g (y - _) = 0; rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val
        (surjInv_eq g.rangeRestrict_surjective (g.rangeRestrict y))).symm⟩ : g.ker)))
    fun y₁ y₂ heq ↦ by
      have h1 : g.rangeRestrict y₁ = g.rangeRestrict y₂ := congrArg Prod.fst heq
      have h2 := congrArg (Subtype.val ∘ Prod.snd) heq
      dsimp only [Function.comp_apply] at h2; rw [h1] at h2; exact sub_left_inj.mp h2


/-- Cardinality of `Hom_ℤ(X, Y)` when `X` is a finite `𝔽_l`-vector space and `l • Y = 0`. -/
theorem card_addMonoidHom_zmod {l : ℕ} [Fact l.Prime] {X Y : Type} [AddCommGroup X]
    [AddCommGroup Y] [Finite X] [Module (ZMod l) X] (hY : ∀ y : Y, l • y = 0) :
    Nat.card (X →+ Y) = Nat.card Y ^ Module.finrank (ZMod l) X := by
  have : Module (ZMod l) Y := AddCommGroup.zmodModule hY
  have : Module.Finite (ZMod l) X := Module.Finite.of_finite; let e := Module.finBasis (ZMod l) X
  have hev : (X →+ Y) ≃ (Fin (Module.finrank (ZMod l) X) → Y) :=
    { toFun := fun g i ↦ g (e i), invFun := fun v ↦ (e.constr (ZMod l) v).toAddMonoidHom
      left_inv := fun g ↦ AddMonoidHom.ext fun x ↦
        (((Submodule.eq_top_iff_forall_basis_mem e).mpr fun i ↦
          (e.constr_basis (ZMod l) (fun j ↦ g (e j)) i).symm :
          (AddMonoidHom.eqLocus g
            (e.constr (ZMod l) fun j ↦ g (e j)).toAddMonoidHom).toZModSubmodule l = ⊤).ge
          Submodule.mem_top).symm
      right_inv := fun v ↦ funext fun i ↦ e.constr_basis (ZMod l) v i }
  rw [Nat.card_congr hev, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin]


/-- All `l`-torsion of `X` lies in the kernel of any homomorphism `ord0 : X →+ ℤ`. -/
theorem card_intertwiningMap_ker_subRep_of_ord {X : Type} [AddCommGroup X] {l : ℕ} [Fact l.Prime]
    {σB : Representation ℤ Δ B} (ρX : Representation ℤ Δ X) (ord0 : X →+ ℤ)
    (hUstab : ∀ δ : Δ, ord0.toIntLinearMap.ker ≤ ord0.toIntLinearMap.ker.comap (ρX δ)) :
    Nat.card (σB.IntertwiningMap (kerRep l (subRep ρX ord0.toIntLinearMap.ker hUstab))) =
      Nat.card (σB.IntertwiningMap (kerRep l ρX)) :=
  card_intertwiningMap_equiv
    { toLinearEquiv :=
        { toFun := fun a ↦ ⟨a.1.1, congrArg Subtype.val a.2⟩
          invFun := fun a ↦ ⟨⟨a.1, (mul_eq_zero.mp <| by
            change (l : ℤ) * ord0 a.1 = 0; rw [← nsmul_eq_mul, ← map_nsmul,
              show l • a.1 = 0 from a.2, map_zero]).resolve_left
            (Int.natCast_ne_zero.mpr (Fact.out : l.Prime).ne_zero)⟩, Subtype.ext a.2⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }
end HigmanExact
end PaperLib
end
end
