module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import PaperLib.RingTheory.Homological.InjectiveGeneration.Defs

import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.StupidTrunc
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Homology.HomologicalComplex.QuasiIso
import TauCeti.Algebra.Homology.Homotopy
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Module.Injective.DivisionRing
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Finsupp

/-!
# Projective Duals, Periodic Cosyzygies, and Nilpotent-Ideal Generation

This module establishes three reduction principles for injective generation of unbounded derived
categories under standard Lean axioms (Rickard 2019, Proposition 2.1(h), Lemma 6.1, and
Proposition 7.2): injectivity of contragredient vector-space duals of projective modules, closure
under periodic cosyzygies and countable-coproduct periodic short exact sequences, and derived
generation modulo a nilpotent ideal.

## Main definitions

* `PaperLib.Module.Dual.instModuleOp`: contragredient `Rᵐᵒᵖ`-module structure on the `k`-linear
  dual `Module.Dual k P` of an `(R, k)`-bimodule `P`.

## Main results

* `PaperLib.Module.Dual.op_smul_apply`, `PaperLib.Module.injective_dual_of_projective`:
  evaluation formula and injectivity of the contragredient `Rᵐᵒᵖ`-dual of a left `R`-projective
  `(R, k)`-bimodule over a division ring `k`.
* `PaperLib.DerivedCategory.mem_of_periodic_injective_shortExact`,
  `PaperLib.DerivedCategory.mem_of_injective_shortExact_right`,
  `PaperLib.DerivedCategory.mem_of_acyclic_bounded_ge_zero`,
  `PaperLib.DerivedCategory.mem_left_of_shortExact_iso`,
  `PaperLib.DerivedCategory.mem_left_of_shortExact_periodic_coproduct`: periodic cosyzygy and
  countable-coproduct periodic short exact sequence closure principles.
* `PaperLib.DerivedCategory.forall_single_of_nilpotent_ideal`,
  `PaperLib.DerivedCategory.forall_single_of_nilpotent_ideal_quotient`,
  `PaperLib.DerivedCategory.forall_of_nilpotent_ideal`: derived-category generation modulo a
  nilpotent ideal.

## References

* Jeremy Rickard, *Unbounded derived categories and the finitistic dimension conjecture*,
  Adv. Math. **354** (2019), 106735, DOI `10.1016/j.aim.2019.106735`.
* Charles A. Weibel, *The K-book: an introduction to algebraic K-theory*, AMS, 2013,
  ISBN `978-0-8218-9132-2`.
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
  CategoryTheory.Pretriangulated MulOpposite ZeroObject

universe w u

namespace PaperLib

namespace Module.Dual

/-- Contragredient `Rᵐᵒᵖ`-module structure on `Module.Dual k P = P →ₗ[k] k` for an
`(R, k)`-bimodule `P`, given by `(op r • φ) p = φ (r • p)`. Scoped to `PaperLib.Module.Dual` to
avoid overlap when `R = k`. -/
scoped instance instModuleOp {k R P : Type*} [Semiring k] [Semiring R]
    [AddCommMonoid P] [Module R P] [Module k P] [SMulCommClass R k P] :
    Module Rᵐᵒᵖ (_root_.Module.Dual k P) where
  smul r φ :=
    { toFun := fun p ↦ φ (r.unop • p)
      map_add' := fun p₁ p₂ ↦ by rw [smul_add, map_add]
      map_smul' := fun c p ↦ by rw [smul_comm r.unop c p, φ.map_smul]; rfl }
  one_smul φ := LinearMap.ext fun p ↦ congrArg φ (one_smul R p)
  mul_smul r₁ r₂ φ := LinearMap.ext fun p ↦ congrArg φ (mul_smul r₂.unop r₁.unop p)
  smul_zero _ := LinearMap.ext fun _ ↦ rfl
  smul_add _ _ _ := LinearMap.ext fun _ ↦ rfl
  add_smul r₁ r₂ φ := LinearMap.ext fun p ↦
    (congrArg φ (add_smul r₁.unop r₂.unop p)).trans (map_add φ _ _)
  zero_smul φ := LinearMap.ext fun p ↦ (congrArg φ (zero_smul R p)).trans (map_zero φ)

open scoped PaperLib.Module.Dual in
/-- Pointwise evaluation of the contragredient `Rᵐᵒᵖ`-action on `Module.Dual k P`. -/
@[simp, grind =]
theorem op_smul_apply {k R P : Type*} [Semiring k] [Semiring R]
    [AddCommMonoid P] [Module R P] [Module k P] [SMulCommClass R k P]
    (r : R) (φ : _root_.Module.Dual k P) (p : P) :
    (op r • φ) p = φ (r • p) := rfl

end Module.Dual

namespace Module

open scoped PaperLib.Module.Dual in
attribute [local instance 100] TauCeti.BalancedTensorProduct.rightModule in
/-- If `k` is a division ring and `P` is a left `R`-projective `(R, k)`-bimodule, then
`Module.Dual k P` is an injective `Rᵐᵒᵖ`-module. -/
theorem injective_dual_of_projective {k : Type*} [DivisionRing k] {R : Type*} [Ring R]
    {P : Type*} [AddCommGroup P] [Module R P] [Module k P] [SMulCommClass R k P]
    [_root_.Module.Projective R P] : _root_.Module.Injective Rᵐᵒᵖ (_root_.Module.Dual k P) where
  out {X Y} _ _ _ _ f hf g := by
    obtain ⟨s, hs⟩ := _root_.Module.projective_def.mp ‹_root_.Module.Projective R P›
    let π : (P →₀ R) →ₗ[R] P := Finsupp.linearCombination R id
    let fℤ : X →ₗ[ℤ] Y := f.toAddMonoidHom.toIntLinearMap
    let sℤ : P →ₗ[ℤ] (P →₀ R) := s.toAddMonoidHom.toIntLinearMap
    let πℤ : (P →₀ R) →ₗ[ℤ] P := π.toAddMonoidHom.toIntLinearMap
    have hf_bal : ∀ (a : R) (x : X), fℤ (op a • x) = op a • fℤ x := fun a x ↦ f.map_smul (op a) x
    have hs_bal : ∀ (a : R) (p : P), sℤ (a • p) = a • sℤ p := s.map_smul
    have hπ_bal : ∀ (a : R) (v : P →₀ R), πℤ (a • v) = a • πℤ v := π.map_smul
    let Fℤ := TauCeti.BalancedTensorProduct.map fℤ (LinearMap.id (M := P)) hf_bal fun _ _ ↦ rfl
    let iX := TauCeti.BalancedTensorProduct.map (LinearMap.id (M := X)) sℤ (fun _ _ ↦ rfl) hs_bal
    let pX := TauCeti.BalancedTensorProduct.map (LinearMap.id (M := X)) πℤ (fun _ _ ↦ rfl) hπ_bal
    let iY := TauCeti.BalancedTensorProduct.map (LinearMap.id (M := Y)) sℤ (fun _ _ ↦ rfl) hs_bal
    have hpXiX : ∀ z, pX (iX z) = z := fun z ↦ by
      induction z using TauCeti.BalancedTensorProduct.induction_on with
      | ht x p =>
        dsimp only [pX, iX]
        rw [TauCeti.BalancedTensorProduct.map_tmul, TauCeti.BalancedTensorProduct.map_tmul]
        exact congrArg (TauCeti.BalancedTensorProduct.tmul ℤ R x) (hs p)
      | ha u v hu hv => rw [map_add, map_add, hu, hv]
    let eX := TauCeti.BalancedTensorProduct.finsuppScalarRight ℤ R X P
    let eY := TauCeti.BalancedTensorProduct.finsuppScalarRight ℤ R Y P
    have hcomm : ∀ z q, eY (iY (Fℤ z)) q = f (eX (iX z) q) := fun z q ↦ by
      induction z using TauCeti.BalancedTensorProduct.induction_on with
      | ht x p =>
        dsimp only [Fℤ, iX, iY, eX, eY]
        rw [TauCeti.BalancedTensorProduct.map_tmul, TauCeti.BalancedTensorProduct.map_tmul,
          TauCeti.BalancedTensorProduct.map_tmul,
          TauCeti.BalancedTensorProduct.finsuppScalarRight_tmul_apply,
          TauCeti.BalancedTensorProduct.finsuppScalarRight_tmul_apply]
        exact (f.map_smul (op (s p q)) x).symm
      | ha u v hu hv =>
        rw [map_add, map_add, map_add, Finsupp.add_apply, map_add, map_add, Finsupp.add_apply,
          map_add, hu, hv]
    have hF_inj : Function.Injective Fℤ := (injective_iff_map_eq_zero Fℤ).mpr fun z hz ↦ by
      have h2 : eX (iX z) = 0 := Finsupp.ext fun q ↦ hf <| (hcomm z q).symm.trans (by simp [hz])
      rw [← hpXiX z, eX.injective (h2.trans (map_zero eX).symm), map_zero]
    let Fk : TauCeti.BalancedTensorProduct ℤ R X P →ₗ[k] TauCeti.BalancedTensorProduct ℤ R Y P :=
      { toAddHom := Fℤ.toAddHom
        map_smul' := fun c z ↦ TauCeti.BalancedTensorProduct.map_smul_right k
          fℤ LinearMap.id hf_bal (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) c z }
    let B₀ : X →ₗ[ℤ] P →ₗ[ℤ] k :=
      { toFun := fun x ↦ (g x).toAddMonoidHom.toIntLinearMap
        map_add' := fun x₁ x₂ ↦ LinearMap.ext fun p ↦ DFunLike.congr_fun (map_add g x₁ x₂) p
        map_smul' := fun n x ↦ LinearMap.ext fun p ↦ DFunLike.congr_fun (map_zsmul g n x) p }
    have hB₀_bal : ∀ (r : R) (x : X) (p : P), B₀ (op r • x) p = B₀ x (r • p) := fun r x p ↦ by
      change (g (op r • x)) p = (g x) (r • p); rw [g.map_smul]; rfl
    let ψ : TauCeti.BalancedTensorProduct ℤ R X P →ₗ[k] k :=
      { toAddHom := (TauCeti.BalancedTensorProduct.lift B₀ hB₀_bal).toAddHom
        map_smul' := fun c z ↦ TauCeti.BalancedTensorProduct.lift_smul_right k B₀ hB₀_bal
          (fun c' x p ↦ (g x).map_smul c' p) c z }
    obtain ⟨ψ', hψ'⟩ := _root_.Module.Injective.extension_property k k _ _ Fk hF_inj ψ
    refine ⟨{
      toFun := fun y ↦
        { toFun := fun p ↦ ψ' (TauCeti.BalancedTensorProduct.tmul ℤ R y p)
          map_add' := fun p₁ p₂ ↦ by rw [TauCeti.BalancedTensorProduct.tmul_add, map_add]
          map_smul' := fun c p ↦ by
            rw [← TauCeti.BalancedTensorProduct.smul_tmul_right, ψ'.map_smul]; rfl }
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun p ↦ by
        change ψ' (TauCeti.BalancedTensorProduct.tmul ℤ R (y₁ + y₂) p) = _
        rw [TauCeti.BalancedTensorProduct.add_tmul, map_add]; rfl
      map_smul' := fun r y ↦ LinearMap.ext fun p ↦ by
        change ψ' (TauCeti.BalancedTensorProduct.tmul ℤ R (op r.unop • y) p) =
          ψ' (TauCeti.BalancedTensorProduct.tmul ℤ R y (r.unop • p))
        rw [TauCeti.BalancedTensorProduct.balance] }, fun x ↦ LinearMap.ext fun p ↦ ?_⟩
    have hext := congrArg (fun φ : TauCeti.BalancedTensorProduct ℤ R X P →ₗ[k] k ↦
      φ (TauCeti.BalancedTensorProduct.tmul ℤ R x p)) hψ'
    change ψ' (Fℤ (TauCeti.BalancedTensorProduct.tmul ℤ R x p)) =
      (TauCeti.BalancedTensorProduct.lift B₀ hB₀_bal)
        (TauCeti.BalancedTensorProduct.tmul ℤ R x p) at hext
    dsimp only [Fℤ] at hext
    rwa [TauCeti.BalancedTensorProduct.map_tmul, TauCeti.BalancedTensorProduct.lift_tmul] at hext

end Module

namespace DerivedCategory

open _root_.DerivedCategory

section PrivateCoproducts

private lemma quotient_map_cofan_ext_nat {A : Type*} [Category* A] [Preadditive A]
    [HasCoproductsOfShape ℕ A] {X : ℕ → CochainComplex A ℤ} {g_inj : ∀ j : ℕ, X j ⟶ ∐ X}
    (hc : IsColimit (Cofan.mk (∐ X) g_inj)) {N : CochainComplex A ℤ} {f g : ∐ X ⟶ N}
    (hfg : ∀ j : ℕ, (HomotopyCategory.quotient A (.up ℤ)).map (g_inj j ≫ f) =
      (HomotopyCategory.quotient A (.up ℤ)).map (g_inj j ≫ g)) :
    (HomotopyCategory.quotient A (.up ℤ)).map f = (HomotopyCategory.quotient A (.up ℤ)).map g := by
  let H (j : ℕ) : Homotopy (g_inj j ≫ (f - g)) 0 := HomotopyCategory.homotopyOfEq _ _
    (by rw [Preadditive.comp_sub, Functor.map_sub, Functor.map_zero, hfg j, sub_self])
  have evalIsColim (n : ℤ) : IsColimit (Cofan.mk ((∐ X).X n) fun j ↦ (g_inj j).f n) :=
    isColimitCofanMkObjOfIsColimit (HomologicalComplex.eval A (.up ℤ) n) X g_inj hc
  let h (n : ℤ) : (∐ X).X (n + 1) ⟶ N.X n :=
    Cofan.IsColimit.desc (evalIsColim (n + 1)) fun j ↦ (H j).hom (n + 1) n
  have hfac (j : ℕ) (n : ℤ) : (g_inj j).f (n + 1) ≫ h n = (H j).hom (n + 1) n :=
    Cofan.IsColimit.fac (evalIsColim (n + 1)) _ j
  have htot : Homotopy (f - g) 0 := Homotopy.mkCochainComplexInt (f - g) h fun n ↦
    Cofan.IsColimit.hom_ext (evalIsColim (n + 1)) _ _ fun j ↦ by
      have hc_j := (H j).comm (n + 1)
      rw [dNext_eq _ (ComplexShape.up_mk (n + 1) (n + 1 + 1) rfl),
        prevD_eq _ (ComplexShape.up_mk n (n + 1) rfl), HomologicalComplex.zero_f, add_zero,
        HomologicalComplex.comp_f] at hc_j
      dsimp [cofan_mk_inj]
      rw [Preadditive.comp_add, ← assoc, (g_inj j).comm (n + 1) (n + 1 + 1), assoc,
        hfac j (n + 1), ← assoc, hfac j n]
      exact hc_j
  rw [← sub_eq_zero, ← Functor.map_sub, HomotopyCategory.eq_of_homotopy _ _ htot, Functor.map_zero]

private theorem preservesColimitsOfShape_quotient_nat {A : Type*} [Category* A] [Preadditive A]
    [HasCoproductsOfShape ℕ A] :
    PreservesColimitsOfShape (Discrete ℕ) (HomotopyCategory.quotient A (.up ℤ)) := by
  let Q₀ := HomotopyCategory.quotient A (.up ℤ)
  have hX (X : ℕ → CochainComplex A ℤ) : PreservesColimit (Discrete.functor X) Q₀ := by
    have hc : IsColimit (Cofan.mk (∐ X) (Sigma.ι X)) := coproductIsCoproduct X
    refine preservesColimit_of_preserves_colimit_cocone hc
      ((isColimitMapCoconeCofanMkEquiv Q₀ X (Sigma.ι X)).symm ?_)
    refine Cofan.IsColimit.mk _
      (fun s ↦ Q₀.map (Sigma.desc fun j ↦
        (Q₀.map_surjective (s.inj j ≫ eqToHom (by cases s.pt; rfl : s.pt = Q₀.obj s.pt.as))).choose)
        ≫ eqToHom (by cases s.pt; rfl))
      (fun s j ↦ ?_) (fun s m hm ↦ ?_)
    · have hspt : Q₀.obj s.pt.as = s.pt := by cases s.pt; rfl
      rw [cofan_mk_inj, ← assoc, ← Q₀.map_comp, Sigma.ι_comp_desc,
        (Q₀.map_surjective (s.inj j ≫ eqToHom hspt.symm)).choose_spec,
        assoc, eqToHom_trans, eqToHom_refl, comp_id]
    · have hspt : Q₀.obj s.pt.as = s.pt := by cases s.pt; rfl
      obtain ⟨m₀, hm₀⟩ := Q₀.map_surjective (m ≫ eqToHom hspt.symm)
      rw [← cancel_mono (eqToHom hspt.symm), ← hm₀, assoc, eqToHom_trans, eqToHom_refl, comp_id]
      refine quotient_map_cofan_ext_nat hc fun j ↦ ?_
      have hmj := hm j; rw [cofan_mk_inj] at hmj
      rw [Q₀.map_comp, hm₀, ← assoc, hmj, Sigma.ι_comp_desc,
        (Q₀.map_surjective (s.inj j ≫ eqToHom hspt.symm)).choose_spec]
  exact preservesColimitsOfShape_of_discrete Q₀

private theorem hasCoproductsOfShape_homotopyCategory_nat {A : Type*} [Category* A] [Preadditive A]
    [HasCoproductsOfShape ℕ A] : HasCoproductsOfShape ℕ (HomotopyCategory A (.up ℤ)) where
  has_colimit F := by
    have := preservesColimitsOfShape_quotient_nat (A := A)
    choose X hX using fun j : ℕ ↦ HomotopyCategory.quotient_obj_surjective (F.obj ⟨j⟩)
    have : HasColimitsOfShape (Discrete ℕ) (CochainComplex A ℤ) := inferInstance
    have eF : F ≅ Discrete.functor X ⋙ HomotopyCategory.quotient A (.up ℤ) :=
      Discrete.natIso fun ⟨j⟩ ↦ eqToIso (hX j).symm
    exact hasColimit_of_iso eF

private lemma sigma_map_mem_nat {C : Type*} [Category* C] (W : MorphismProperty C)
    [W.IsStableUnderCoproductsOfShape ℕ] {X₁ X₂ : ℕ → C} [HasCoproduct X₁] [HasCoproduct X₂]
    (f : ∀ j : ℕ, X₁ j ⟶ X₂ j) (hf : ∀ j : ℕ, W (f j)) : W (Limits.Sigma.map f) :=
  MorphismProperty.IsStableUnderColimitsOfShape.condition (W := W) (Discrete.functor X₁)
    (Discrete.functor X₂) _ _ (coproductIsCoproduct X₁) (coproductIsCoproduct X₂)
    (Discrete.natTrans fun ⟨j⟩ ↦ f j) (fun ⟨j⟩ ↦ hf j) (Limits.Sigma.map f) (fun ⟨_⟩ ↦ by simp)

private theorem preservesCoproductsOfShape_of_rightFractions_nat {C D : Type*} [Category* C]
    [Category* D] (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    [W.HasRightCalculusOfFractions] [HasCoproductsOfShape ℕ C]
    [W.IsStableUnderCoproductsOfShape ℕ] : PreservesColimitsOfShape (Discrete ℕ) L := by
  have hX (X : ℕ → C) : PreservesColimit (Discrete.functor X) L := by
    refine preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct X)
      ((isColimitMapCoconeCofanMkEquiv L X (Sigma.ι X)).symm ?_)
    have : L.EssSurj := Localization.essSurj L W
    let φ_of (s : Cofan fun j ↦ L.obj (X j)) (j : ℕ) : W.RightFraction (X j) (L.objPreimage s.pt) :=
      (Localization.exists_rightFraction L W (s.inj j ≫ (L.objObjPreimageIso s.pt).inv)).choose
    have hφ_of (s : Cofan fun j ↦ L.obj (X j)) (j : ℕ) :
        s.inj j ≫ (L.objObjPreimageIso s.pt).inv = (φ_of s j).map L (Localization.inverts L W) :=
      (Localization.exists_rightFraction L W (s.inj j ≫ (L.objObjPreimageIso s.pt).inv)).choose_spec
    have hIsoS (s : Cofan fun j ↦ L.obj (X j)) :
        IsIso (L.map (Limits.Sigma.map fun j ↦ (φ_of s j).s)) :=
      Localization.inverts L W _ (sigma_map_mem_nat W _ fun j ↦ (φ_of s j).hs)
    refine Cofan.IsColimit.mk _
      (fun s ↦ @inv _ _ _ _ _ (hIsoS s) ≫
        L.map (Sigma.desc fun j ↦ (φ_of s j).f) ≫ (L.objObjPreimageIso s.pt).hom)
      (fun s j ↦ ?_) (fun s m hm ↦ ?_)
    · dsimp only [cofan_mk_inj]
      have := hIsoS s
      have : IsIso (L.map (φ_of s j).s) := Localization.inverts L W _ (φ_of s j).hs
      rw [← cancel_mono (L.objObjPreimageIso s.pt).inv]
      simp only [assoc, Iso.hom_inv_id, comp_id]
      rw [hφ_of s j, ← cancel_epi (L.map (φ_of s j).s),
        MorphismProperty.RightFraction.map_s_comp_map]
      have hcomm : (φ_of s j).s ≫ Sigma.ι X j =
          Sigma.ι (fun k ↦ (φ_of s k).X') j ≫ Limits.Sigma.map (fun k ↦ (φ_of s k).s) := by simp
      rw [← L.map_comp_assoc, hcomm, L.map_comp_assoc, IsIso.hom_inv_id_assoc,
        ← L.map_comp, Sigma.ι_comp_desc]
    · let eY : L.obj (L.objPreimage s.pt) ≅ s.pt := L.objObjPreimageIso s.pt
      have := hIsoS s
      obtain ⟨ψ, hψ⟩ := Localization.exists_rightFraction L W (m ≫ eY.inv)
      have : IsIso (L.map ψ.s) := Localization.inverts L W _ ψ.hs
      have hpull (k : ℕ) : ∃ (Z : C) (a : Z ⟶ (φ_of s k).X') (b : Z ⟶ ψ.X'),
          W (a ≫ (φ_of s k).s) ∧ (a ≫ (φ_of s k).s) ≫ Sigma.ι X k = b ≫ ψ.s ∧
            a ≫ (φ_of s k).f = b ≫ ψ.f := by
        obtain ⟨rf, hrf⟩ := MorphismProperty.LeftFraction.exists_rightFraction
          (W := W) (MorphismProperty.LeftFraction.mk ((φ_of s k).s ≫ Sigma.ι X k) ψ.s ψ.hs)
        dsimp at hrf
        have heq_map : L.map (rf.s ≫ (φ_of s k).f) = L.map (rf.f ≫ ψ.f) := by
          have : IsIso (L.map rf.s) := Localization.inverts L W _ rf.hs
          have : IsIso (L.map (φ_of s k).s) := Localization.inverts L W _ (φ_of s k).hs
          have hmk' : L.map (Sigma.ι X k) ≫ (m ≫ eY.inv) = s.inj k ≫ eY.inv := by
            have hmk := hm k; rw [cofan_mk_inj] at hmk; rw [← assoc, hmk]
          rw [hψ, hφ_of s k] at hmk'
          calc L.map (rf.s ≫ (φ_of s k).f)
              = L.map rf.s ≫ L.map (φ_of s k).s ≫ (φ_of s k).map L (Localization.inverts L W) := by
                  rw [MorphismProperty.RightFraction.map_s_comp_map, ← L.map_comp]
            _ = L.map (rf.s ≫ (φ_of s k).s ≫ Sigma.ι X k) ≫ ψ.map L (Localization.inverts L W) := by
                  rw [← hmk', L.map_comp, L.map_comp, assoc, assoc]
            _ = L.map (rf.f ≫ ψ.f) := by
                  rw [hrf, L.map_comp, assoc, MorphismProperty.RightFraction.map_s_comp_map,
                    ← L.map_comp]
        obtain ⟨Z, t, ht, htfac⟩ := (MorphismProperty.map_eq_iff_precomp L W _ _).mp heq_map
        exact ⟨Z, t ≫ rf.s, t ≫ rf.f,
          by rw [assoc]; exact W.comp_mem _ _ ht (W.comp_mem _ _ rf.hs (φ_of s k).hs),
          by simpa only [assoc] using t ≫= hrf, by simpa only [assoc] using htfac⟩
      choose Z a b hWab hcomm_s hcomm_f using hpull
      have : IsIso (L.map (Limits.Sigma.map fun k ↦ a k ≫ (φ_of s k).s)) :=
        Localization.inverts L W _ (sigma_map_mem_nat W _ hWab)
      have eq_s : Limits.Sigma.map (fun k ↦ a k ≫ (φ_of s k).s) =
          Limits.Sigma.map a ≫ Limits.Sigma.map (fun k ↦ (φ_of s k).s) := by ext k; simp
      have eq_ψ : Limits.Sigma.map (fun k ↦ a k ≫ (φ_of s k).s) = Sigma.desc b ≫ ψ.s := by
        ext k; simp [hcomm_s k]
      have eq_f : Limits.Sigma.map a ≫ Sigma.desc (fun k ↦ (φ_of s k).f) = Sigma.desc b ≫ ψ.f := by
        ext k; simp [hcomm_f k]
      rw [← cancel_mono eY.inv, assoc, assoc, Iso.hom_inv_id, comp_id, hψ,
        ← cancel_epi (L.map (Limits.Sigma.map fun k ↦ a k ≫ (φ_of s k).s)),
        eq_ψ, L.map_comp_assoc, MorphismProperty.RightFraction.map_s_comp_map, ← L.map_comp,
        ← eq_f, L.map_comp, ← eq_ψ, eq_s, L.map_comp_assoc, IsIso.hom_inv_id_assoc]
  exact preservesColimitsOfShape_of_discrete L

private lemma homotopyQuasiIso_isStableUnderCoproducts_nat {C : Type*} [Category* C] [Abelian C]
    [HasCoproductsOfShape ℕ C] [HasExactColimitsOfShape (Discrete ℕ) C] :
    (HomotopyCategory.quasiIso C (.up ℤ)).IsStableUnderCoproductsOfShape ℕ := by
  let Q₀ := HomotopyCategory.quotient C (.up ℤ)
  have : PreservesColimitsOfShape (Discrete ℕ) Q₀ := preservesColimitsOfShape_quotient_nat
  have := hasCoproductsOfShape_homotopyCategory_nat (A := C)
  refine MorphismProperty.IsStableUnderCoproductsOfShape.mk _ ℕ fun X₁ X₂ _ _ f hf ↦ ?_
  choose K₁ hK₁ using fun j : ℕ ↦ HomotopyCategory.quotient_obj_surjective (X₁ j)
  choose K₂ hK₂ using fun j : ℕ ↦ HomotopyCategory.quotient_obj_surjective (X₂ j)
  let g (j : ℕ) : K₁ j ⟶ K₂ j :=
    (Q₀.map_surjective (eqToHom (hK₁ j) ≫ f j ≫ eqToHom (hK₂ j).symm)).choose
  have hg (j : ℕ) : Q₀.map (g j) = eqToHom (hK₁ j) ≫ f j ≫ eqToHom (hK₂ j).symm :=
    (Q₀.map_surjective (eqToHom (hK₁ j) ≫ f j ≫ eqToHom (hK₂ j).symm)).choose_spec
  have hg_qiso (j : ℕ) : HomologicalComplex.quasiIso C (.up ℤ) (g j) := by
    rw [← HomotopyCategory.quotient_map_mem_quasiIso_iff, hg j]
    exact (HomotopyCategory.quasiIso C (.up ℤ)).comp_mem _ _ (MorphismProperty.of_isIso _ _)
      ((HomotopyCategory.quasiIso C (.up ℤ)).comp_mem _ _ (hf j) (MorphismProperty.of_isIso _ _))
  have hQ0Sg : HomotopyCategory.quasiIso C (.up ℤ) (Q₀.map (Limits.Sigma.map g)) :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr <|
      MorphismProperty.IsStableUnderColimitsOfShape.condition
        (W := HomologicalComplex.quasiIso C (.up ℤ)) (Discrete.functor K₁) (Discrete.functor K₂) _ _
        (coproductIsCoproduct K₁) (coproductIsCoproduct K₂) (Discrete.natTrans fun ⟨j⟩ ↦ g j)
        (fun ⟨j⟩ ↦ hg_qiso j) (Limits.Sigma.map g) (fun ⟨_⟩ ↦ by simp)
  let e₁ : Q₀.obj (∐ K₁) ≅ ∐ X₁ :=
    PreservesCoproduct.iso Q₀ K₁ ≪≫ Sigma.mapIso fun j ↦ eqToIso (hK₁ j)
  let e₂ : Q₀.obj (∐ K₂) ≅ ∐ X₂ :=
    PreservesCoproduct.iso Q₀ K₂ ≪≫ Sigma.mapIso fun j ↦ eqToIso (hK₂ j)
  have hfac : Limits.Sigma.map f = e₁.inv ≫ Q₀.map (Limits.Sigma.map g) ≫ e₂.hom :=
    Sigma.hom_ext _ _ fun j ↦ by
      have h1 : Sigma.ι X₁ j ≫ e₁.inv = eqToHom (hK₁ j).symm ≫ Q₀.map (Sigma.ι K₁ j) := by
        simp [e₁, PreservesCoproduct.inv_hom]
      have h2 : Q₀.map (Sigma.ι K₂ j) ≫ e₂.hom = eqToHom (hK₂ j) ≫ Sigma.ι X₂ j := by
        rw [← cancel_mono e₂.inv, assoc, e₂.hom_inv_id, comp_id]
        simp [e₂, PreservesCoproduct.inv_hom]
      rw [Limits.Sigma.ι_map, reassoc_of% h1, ← Q₀.map_comp_assoc, Limits.Sigma.ι_map,
        Q₀.map_comp_assoc, hg j, assoc, assoc, h2]; simp
  rw [hfac]
  exact (HomotopyCategory.quasiIso C (.up ℤ)).comp_mem _ _ (MorphismProperty.of_isIso _ _)
    ((HomotopyCategory.quasiIso C (.up ℤ)).comp_mem _ _ hQ0Sg (MorphismProperty.of_isIso _ _))

private theorem preservesColimitsOfShape_nat_Q {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory.{w} C] [HasCoproductsOfShape ℕ C]
    [HasExactColimitsOfShape (Discrete ℕ) C] :
    PreservesColimitsOfShape (Discrete ℕ) (Q : CochainComplex C ℤ ⥤ DerivedCategory C) := by
  have := preservesColimitsOfShape_quotient_nat (A := C)
  have := hasCoproductsOfShape_homotopyCategory_nat (A := C)
  have : (HomotopyCategory.subcategoryAcyclic C).trW.IsStableUnderCoproductsOfShape ℕ := by
    rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
    exact homotopyQuasiIso_isStableUnderCoproducts_nat
  have : PreservesColimitsOfShape (Discrete ℕ)
      (Qh : HomotopyCategory C (.up ℤ) ⥤ DerivedCategory C) :=
    preservesCoproductsOfShape_of_rightFractions_nat Qh (HomotopyCategory.subcategoryAcyclic C).trW
  exact preservesColimitsOfShape_of_natIso (quotientCompQhIso C)

private theorem hasCoproductsOfShape_derivedCategory_nat {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory.{w} C] [HasCoproductsOfShape ℕ C]
    [HasExactColimitsOfShape (Discrete ℕ) C] : HasCoproductsOfShape ℕ (DerivedCategory C) where
  has_colimit F := by
    have : PreservesColimitsOfShape (Discrete ℕ) (Q : CochainComplex C ℤ ⥤ DerivedCategory C) :=
      preservesColimitsOfShape_nat_Q
    let X : ℕ → CochainComplex C ℤ := fun j ↦ Q.objPreimage (F.obj ⟨j⟩)
    have eF : F ≅ Discrete.functor X ⋙ Q :=
      Discrete.natIso fun ⟨j⟩ ↦ (Q.objObjPreimageIso (F.obj ⟨j⟩)).symm
    exact hasColimit_of_iso eF

private theorem preservesColimitsOfShape_nat_single {C : Type*} [Category* C] [Abelian C]
    [HasCoproductsOfShape ℕ C] :
    PreservesColimitsOfShape (Discrete ℕ) (HomologicalComplex.single C (.up ℤ) 0) := by
  refine HomologicalComplex.preservesColimitsOfShape_of_eval _ fun i ↦ ?_
  by_cases hi : i = 0
  · subst hi
    exact preservesColimitsOfShape_of_natIso
      (HomologicalComplex.singleCompEvalIsoSelf C (.up ℤ) (0 : ℤ)).symm
  · have hX (M : ℕ → C) : PreservesColimit (Discrete.functor M)
        (HomologicalComplex.single C (.up ℤ) 0 ⋙ HomologicalComplex.eval C (.up ℤ) i) :=
      preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct M)
        ((isColimitMapCoconeCofanMkEquiv _ M (Sigma.ι M)).symm <| Cofan.IsColimit.mk _ (fun _ ↦ 0)
          (fun _ j ↦ (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (M j) i hi).eq_of_src _ _)
          (fun _ _ _ ↦ (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (∐ M) i hi).eq_of_src _ _))
    exact preservesColimitsOfShape_of_discrete _

end PrivateCoproducts

section Reductions

variable {R : Type u} [Ring R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- **Periodic cosyzygy closure** (Rickard 2019, Proposition 7.2): if `0 ⟶ Y ⟶ I ⟶ Y ⟶ 0` is short
exact in `ModuleCat.{u} R` with `I` injective, then `Y[0]` lies in
`PaperLib.CategoryTheory.ObjectProperty.localizingClosureOfSize.{u} (isInjectiveSingle R)`. -/
theorem mem_of_periodic_injective_shortExact
    {Y I : ModuleCat.{u} R} [Injective I] {j : Y ⟶ I} {p : I ⟶ Y} {hjp : j ≫ p = 0}
    (hSES : (ShortComplex.mk j p hjp).ShortExact) :
    CategoryTheory.ObjectProperty.localizingClosureOfSize.{u} (isInjectiveSingle R)
      ((singleFunctor (ModuleCat.{u} R) 0).obj Y) :=
  mem_of_periodic_shortExact
    (CategoryTheory.ObjectProperty.localizingClosureOfSize.{u} (isInjectiveSingle R)) hSES
    (CategoryTheory.ObjectProperty.le_localizingClosureOfSize.{u} _ _
      (isInjectiveSingle_single I))

/-- **One-step cosyzygy descent**: if `0 ⟶ M ⟶ I ⟶ N ⟶ 0` is short exact in `ModuleCat.{u} R` with
`I` injective and `N[0]` in `localizingClosureOfSize.{u} (isInjectiveSingle R)`, then `M[0]` lies
in `localizingClosureOfSize.{u} (isInjectiveSingle R)`. -/
theorem mem_of_injective_shortExact_right
    {M I N : ModuleCat.{u} R} [Injective I] {j : M ⟶ I} {p : I ⟶ N} {hjp : j ≫ p = 0}
    (hSES : (ShortComplex.mk j p hjp).ShortExact)
    (hN : CategoryTheory.ObjectProperty.localizingClosureOfSize.{u} (isInjectiveSingle R)
      ((singleFunctor (ModuleCat.{u} R) 0).obj N)) :
    CategoryTheory.ObjectProperty.localizingClosureOfSize.{u} (isInjectiveSingle R)
      ((singleFunctor (ModuleCat.{u} R) 0).obj M) :=
  (CategoryTheory.ObjectProperty.localizingClosureOfSize.{u}
      (isInjectiveSingle R)).ext_of_isTriangulatedClosed₁
    hSES.singleTriangle hSES.singleTriangle_distinguished
    (CategoryTheory.ObjectProperty.le_localizingClosureOfSize.{u} _ _
      (isInjectiveSingle_single I)) hN

/-- **Finite cosyzygy descent** (Rickard 2019, Proposition 7.2): if `C` is an acyclic cochain
complex in `ModuleCat.{u} R` supported in `[0, b]` with `(C.X i)[0]` satisfying `P` for all `i > 0`,
then `(C.X 0)[0]` satisfies `P`. -/
theorem mem_of_acyclic_bounded_ge_zero
    (P : ObjectProperty (DerivedCategory (ModuleCat.{u} R)))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (C : CochainComplex (ModuleCat.{u} R) ℤ) (hacyc : ∀ i : ℤ, C.ExactAt i)
    (hbdd : ∃ b : ℤ, ∀ i : ℤ, (i < 0 ∨ b < i) → IsZero (C.X i))
    (hpos : ∀ i : ℤ, 0 < i → P ((singleFunctor (ModuleCat.{u} R) 0).obj (C.X i))) :
    P ((singleFunctor (ModuleCat.{u} R) 0).obj (C.X 0)) := by
  obtain ⟨b, hsupp⟩ := hbdd
  have hQuasi0 : QuasiIso (0 : (0 : CochainComplex (ModuleCat.{u} R) ℤ) ⟶ C) :=
    (quasiIso_iff _).mpr fun i ↦ (quasiIsoAt_iff_exactAt _ i (ShortComplex.exact_of_isZero_X₂ _
      ((HomologicalComplex.eval (ModuleCat.{u} R) (.up ℤ) i).map_isZero (isZero_zero _)))).mpr
      (hacyc i)
  have : IsIso (Q.map (0 : (0 : CochainComplex (ModuleCat.{u} R) ℤ) ⟶ C)) :=
    (isIso_Q_map_iff_quasiIso (ModuleCat.{u} R) _).mpr hQuasi0
  have hPC : P (Q.obj C) :=
    P.prop_of_isZero ((Q.map_isZero (isZero_zero _)).of_iso (asIso (Q.map (0 : 0 ⟶ C))).symm)
  let emb := ComplexShape.embeddingUpIntGE 1
  let G := C.stupidTrunc emb
  let S := ShortComplex.cokernelSequence (C.ιStupidTrunc emb)
  have hS : S.ShortExact := TauCeti.cokernelSequence_shortExact (C.ιStupidTrunc emb)
  have hG_supp (i : ℤ) (hi : i < 1 ∨ max 1 b < i) : IsZero (G.X i) := by
    rcases hi with hlt | hgt
    · exact C.isZero_stupidTrunc_X emb i fun m hm ↦ by
        simp only [emb, ComplexShape.embeddingUpIntGE_f] at hm; omega
    · by_cases hex : ∃ m : ℕ, emb.f m = i
      · obtain ⟨m, hm⟩ := hex; exact (hsupp i (Or.inr (by omega))).of_iso (C.stupidTruncXIso emb hm)
      · exact C.isZero_stupidTrunc_X emb i fun m hm ↦ hex ⟨m, hm⟩
  have hPG : P (Q.obj G) := mem_of_bounded P G ⟨1, max 1 b, hG_supp⟩ fun i ↦ by
    by_cases hex : ∃ m : ℕ, emb.f m = i
    · obtain ⟨m, hm⟩ := hex
      exact P.prop_of_iso ((singleFunctor _ 0).mapIso (C.stupidTruncXIso emb hm).symm)
        (hpos i (by simp only [emb, ComplexShape.embeddingUpIntGE_f] at hm; omega))
    · exact P.prop_of_isZero ((singleFunctor _ 0).map_isZero
        (C.isZero_stupidTrunc_X emb i fun m hm ↦ hex ⟨m, hm⟩))
  have hPS3 : P (Q.obj S.X₃) :=
    P.ext_of_isTriangulatedClosed₃ (triangleOfSES hS) (triangleOfSES_distinguished hS) hPG hPC
  have hCokNeg (i : ℤ) (hi : i < 0) : IsZero (S.X₃.X i) := by
    have : Epi (S.g.f i) :=
      (hS.map_of_exact (HomologicalComplex.eval (ModuleCat.{u} R) (.up ℤ) i)).epi_g
    exact (hsupp i (Or.inl hi)).of_epi (S.g.f i)
  have hCokPos (i : ℤ) (hi : 0 < i) : IsZero (S.X₃.X i) := by
    let T := S.map (HomologicalComplex.eval (ModuleCat.{u} R) (.up ℤ) i)
    have : IsIso T.f := C.isIso_ιStupidTrunc_f emb (i := (i - 1).natAbs) (by
      simp only [emb, ComplexShape.embeddingUpIntGE_f]; rw [Int.natAbs_of_nonneg (by omega)]; omega)
    have : Epi T.g := (hS.map_of_exact (HomologicalComplex.eval (ModuleCat.{u} R) (.up ℤ) i)).epi_g
    have hg0 : T.g = 0 := (cancel_epi T.f).mp (by simp [T.zero])
    exact (IsZero.iff_id_eq_zero _).mpr ((cancel_epi T.g).mp (by simp [hg0]))
  let eSingle : S.X₃ ≅ (HomologicalComplex.single (ModuleCat.{u} R) (.up ℤ) 0).obj (S.X₃.X 0) :=
    { hom := HomologicalComplex.mkHomToSingle (𝟙 _) fun i (hi : i + 1 = 0) ↦
        (hCokNeg i (by omega)).eq_of_src _ _
      inv := HomologicalComplex.mkHomFromSingle (𝟙 _) fun i (hi : 0 + 1 = i) ↦
        (hCokPos i (by omega)).eq_of_tgt _ _
      hom_inv_id := HomologicalComplex.hom_ext _ _ fun i ↦ by
        rcases lt_trichotomy i 0 with hi | rfl | hi
        · exact (hCokNeg i hi).eq_of_src _ _
        · dsimp [HomologicalComplex.mkHomToSingle, HomologicalComplex.mkHomFromSingle]; simp
        · exact (hCokPos i hi).eq_of_tgt _ _
      inv_hom_id := HomologicalComplex.from_single_hom_ext <| by
        dsimp [HomologicalComplex.mkHomToSingle, HomologicalComplex.mkHomFromSingle]; simp }
  have : IsIso (S.g.f 0) :=
    (hS.map_of_exact (HomologicalComplex.eval (ModuleCat.{u} R) (.up ℤ) 0)).isIso_g_iff.mpr
      (hG_supp 0 (Or.inl (by omega)))
  exact P.prop_of_iso (Q.mapIso eSingle ≪≫ eqToIso (Q_obj_single_obj (ModuleCat.{u} R) 0 _) ≪≫
    (singleFunctor (ModuleCat.{u} R) 0).mapIso (asIso (S.g.f 0)).symm) hPS3

/-- **Short exact sequence with isomorphic ends** (Rickard 2019, Proposition 2.1(h)). -/
theorem mem_left_of_shortExact_iso (P : ObjectProperty (DerivedCategory (ModuleCat.{u} R)))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderColimitsOfShape (Discrete ℕ)]
    {S₁ E S₂ : ModuleCat.{u} R} {j : S₁ ⟶ E} {p : E ⟶ S₂} {hjp : j ≫ p = 0}
    (hSES : (ShortComplex.mk j p hjp).ShortExact) (e : S₁ ≅ S₂)
    (hE : P ((singleFunctor (ModuleCat.{u} R) 0).obj E)) :
    P ((singleFunctor (ModuleCat.{u} R) 0).obj S₁) :=
  mem_of_periodic_shortExact P (ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (.refl S₁) (.refl E) e.symm (by simp) (by simp)) hSES :
    (ShortComplex.mk j (p ≫ e.inv) (by rw [← assoc, hjp, zero_comp])).ShortExact) hE

/-- **Countable-coproduct periodic short exact sequence closure** (Rickard 2019, Proposition
2.1(h)): if `0 ⟶ S₁ ⟶ E ⟶ S₂ ⟶ 0` is short exact in `ModuleCat.{u} R` and
`∐ (fun _ : ℕ ↦ S₁) ≅ ∐ (fun _ : ℕ ↦ S₂)`, then `P (E[0])` implies `P (S₁[0])`. -/
theorem mem_left_of_shortExact_periodic_coproduct
    (P : ObjectProperty (DerivedCategory (ModuleCat.{u} R)))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderColimitsOfShape (Discrete ℕ)]
    {S₁ E S₂ : ModuleCat.{u} R} {j : S₁ ⟶ E} {p : E ⟶ S₂} {hjp : j ≫ p = 0}
    (hSES : (ShortComplex.mk j p hjp).ShortExact) (e : (∐ fun _ : ℕ ↦ S₁) ≅ (∐ fun _ : ℕ ↦ S₂))
    (hE : P ((singleFunctor (ModuleCat.{u} R) 0).obj E)) :
    P ((singleFunctor (ModuleCat.{u} R) 0).obj S₁) := by
  have : HasCoproductsOfShape ℕ (ModuleCat.{u} R) := hasCoproductsOfShape_of_small _ _
  have : AB4OfSize.{0} (ModuleCat.{u} R) := AB4OfSize_shrink.{0, u} _
  have : HasExactColimitsOfShape (Discrete ℕ) (ModuleCat.{u} R) := inferInstance
  have : PreservesColimitsOfShape (Discrete ℕ)
      (Q : CochainComplex (ModuleCat.{u} R) ℤ ⥤ DerivedCategory (ModuleCat.{u} R)) :=
    preservesColimitsOfShape_nat_Q
  have : HasCoproductsOfShape ℕ (DerivedCategory (ModuleCat.{u} R)) :=
    hasCoproductsOfShape_derivedCategory_nat
  have : PreservesColimitsOfShape (Discrete ℕ)
      (HomologicalComplex.single (ModuleCat.{u} R) (.up ℤ) 0) := preservesColimitsOfShape_nat_single
  have : PreservesColimitsOfShape (Discrete ℕ) (singleFunctor (ModuleCat.{u} R) 0) :=
    preservesColimitsOfShape_of_natIso (singleFunctorIsoCompQ (ModuleCat.{u} R) 0).symm
  have : P.IsStableUnderRetracts := P.isStableUnderRetracts_of_isClosedUnderCoproducts_nat
  let S_diag : ShortComplex (Discrete ℕ ⥤ ModuleCat.{u} R) :=
    ShortComplex.mk (X₁ := Discrete.functor fun _ : ℕ ↦ S₁)
      (X₂ := Discrete.functor fun _ : ℕ ↦ E) (X₃ := Discrete.functor fun _ : ℕ ↦ S₂)
      (Discrete.natTrans fun _ ↦ j) (Discrete.natTrans fun _ ↦ p)
      (NatTrans.ext (funext fun _ ↦ hjp))
  have hCopSES : (S_diag.map colim).ShortExact :=
    (ShortComplex.shortExact_of_forall_evaluation _ fun ⟨_⟩ ↦ hSES).map_of_exact colim
  have hCopE : P ((singleFunctor (ModuleCat.{u} R) 0).obj (∐ fun _ : ℕ ↦ E)) :=
    P.prop_of_iso (PreservesCoproduct.iso (singleFunctor (ModuleCat.{u} R) 0) _).symm
      (P.prop_colimit (Discrete.functor fun _ : ℕ ↦ (singleFunctor _ 0).obj E) fun _ ↦ hE)
  let ret : Retract S₁ (∐ fun _ : ℕ ↦ S₁) :=
    ⟨Sigma.ι (fun _ : ℕ ↦ S₁) 0, Sigma.desc (fun _ : ℕ ↦ 𝟙 S₁), Sigma.ι_comp_desc _ 0⟩
  exact P.prop_of_retract (ret.map (singleFunctor (ModuleCat.{u} R) 0))
    (mem_left_of_shortExact_iso P hCopSES e hCopE)

private theorem mem_single_of_pow_smul_top_eq_bot
    (P : ObjectProperty (DerivedCategory (ModuleCat.{u} R)))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] (J : Ideal R)
    (hann : ∀ M : ModuleCat.{u} R, (∀ r ∈ J, ∀ m : M, r • m = 0) →
      P ((singleFunctor (ModuleCat.{u} R) 0).obj M)) :
    ∀ (n : ℕ) (M : ModuleCat.{u} R), (J ^ n) • (⊤ : Submodule R M) = ⊥ →
      P ((singleFunctor (ModuleCat.{u} R) 0).obj M)
  | 0, M, h0 => by
      have htop : (⊤ : Submodule R M) = ⊥ := by
        simpa [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul] using h0
      refine P.prop_of_isZero ((singleFunctor (ModuleCat.{u} R) 0).map_isZero
        ((IsZero.iff_id_eq_zero M).mpr ?_))
      ext x
      simpa using (Submodule.mem_bot R).mp (htop ▸ Submodule.mem_top : x ∈ (⊥ : Submodule R M))
  | n + 1, M, hsucc => by
      let K_sub : Submodule R M := J • (⊤ : Submodule R M)
      let K : ModuleCat.{u} R := ModuleCat.of R K_sub
      let Q_mod : ModuleCat.{u} R := ModuleCat.of R (M ⧸ K_sub)
      let f : K ⟶ M := ModuleCat.ofHom K_sub.subtype
      let g : M ⟶ Q_mod := ModuleCat.ofHom K_sub.mkQ
      have hfg : f ≫ g = 0 := by ext x; exact (Submodule.Quotient.mk_eq_zero K_sub).mpr x.2
      have hSES : (ShortComplex.mk f g hfg).ShortExact :=
        { exact := (ShortComplex.moduleCat_exact_iff _).mpr fun m hm ↦
            ⟨⟨m, (Submodule.Quotient.mk_eq_zero K_sub).mp hm⟩, rfl⟩
          mono_f := (ModuleCat.mono_iff_injective f).mpr Subtype.val_injective
          epi_g := (ModuleCat.epi_iff_surjective g).mpr (Submodule.Quotient.mk_surjective K_sub) }
      have hK_bot : (J ^ n) • (⊤ : Submodule R K) = ⊥ := eq_bot_iff.mpr fun z hz ↦ by
        rw [Submodule.mem_bot]; apply Subtype.ext
        have hzM : (z : M) ∈ (J ^ n) • K_sub := (Submodule.mem_smul_top_iff (J ^ n) K_sub z).mp hz
        dsimp only [K_sub] at hzM
        rw [← Submodule.mul_smul, ← Submodule.pow_succ, hsucc, Submodule.mem_bot] at hzM
        exact hzM
      have hPQ : P ((singleFunctor (ModuleCat.{u} R) 0).obj Q_mod) := hann Q_mod fun r hr q ↦ by
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective K_sub q
        exact (Submodule.Quotient.mk_eq_zero K_sub).mpr
          (Submodule.smul_mem_smul hr Submodule.mem_top)
      exact P.ext_of_isTriangulatedClosed₂ hSES.singleTriangle hSES.singleTriangle_distinguished
        (mem_single_of_pow_smul_top_eq_bot P J hann n K hK_bot) hPQ

/-- **Nilpotent-ideal stalk generation** (Rickard 2019, Lemma 6.1): if `J : Ideal R` is nilpotent
and `P` contains `M[0]` for every `J`-annihilated left `R`-module `M`, then `P` contains `M[0]` for
every `M : ModuleCat.{u} R`. -/
theorem forall_single_of_nilpotent_ideal (P : ObjectProperty (DerivedCategory (ModuleCat.{u} R)))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] (J : Ideal R) (hnil : ∃ n : ℕ, J ^ n = ⊥)
    (hann : ∀ M : ModuleCat.{u} R, (∀ r ∈ J, ∀ m : M, r • m = 0) →
      P ((singleFunctor (ModuleCat.{u} R) 0).obj M))
    (M : ModuleCat.{u} R) : P ((singleFunctor (ModuleCat.{u} R) 0).obj M) := by
  obtain ⟨n, hn⟩ := hnil
  exact mem_single_of_pow_smul_top_eq_bot P J hann n M (by rw [hn, Submodule.bot_smul])

/-- **Two-sided nilpotent-ideal stalk generation via `R ⧸ J`-modules** (Rickard 2019, Lemma 6.1). -/
theorem forall_single_of_nilpotent_ideal_quotient
    (P : ObjectProperty (DerivedCategory (ModuleCat.{u} R)))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] (J : Ideal R) [J.IsTwoSided]
    (hnil : ∃ n : ℕ, J ^ n = ⊥) (hquot : ∀ N : ModuleCat.{u} (R ⧸ J),
      P ((singleFunctor (ModuleCat.{u} R) 0).obj
        ((ModuleCat.restrictScalars.{u} (Ideal.Quotient.mk J)).obj N)))
    (M : ModuleCat.{u} R) : P ((singleFunctor (ModuleCat.{u} R) 0).obj M) := by
  refine forall_single_of_nilpotent_ideal P J hnil (fun X hX ↦ ?_) M
  let ρ : R →+* _root_.Module.End ℤ X :=
    { toFun := fun r ↦ (DistribSMul.toAddMonoidHom X r).toIntLinearMap
      map_one' := LinearMap.ext (one_smul R)
      map_mul' := fun r₁ r₂ ↦ LinearMap.ext (mul_smul r₁ r₂)
      map_zero' := LinearMap.ext (zero_smul R)
      map_add' := fun r₁ r₂ ↦ LinearMap.ext (add_smul r₁ r₂) }
  let instMod : Module (R ⧸ J) X :=
    _root_.Module.compHom X (Ideal.Quotient.lift J ρ fun r hr ↦ LinearMap.ext (hX r hr))
  let N : ModuleCat.{u} (R ⧸ J) := @ModuleCat.of (R ⧸ J) _ X _ instMod
  let e : ((ModuleCat.restrictScalars.{u} (Ideal.Quotient.mk J)).obj N) ≅ X :=
    { hom := ModuleCat.ofHom (X := (ModuleCat.restrictScalars.{u} (Ideal.Quotient.mk J)).obj N)
        { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      inv := ModuleCat.ofHom (Y := (ModuleCat.restrictScalars.{u} (Ideal.Quotient.mk J)).obj N)
        { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      hom_inv_id := by ext x : 2; rfl
      inv_hom_id := by ext x; rfl }
  exact P.prop_of_iso ((singleFunctor (ModuleCat.{u} R) 0).mapIso e) (hquot N)

/-- **Full derived-category generation modulo a nilpotent ideal**. -/
theorem forall_of_nilpotent_ideal (P : ObjectProperty (DerivedCategory (ModuleCat.{u} R)))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderColimitsOfShape (Discrete ℕ)]
    (J : Ideal R) (hnil : ∃ n : ℕ, J ^ n = ⊥)
    (hann : ∀ M : ModuleCat.{u} R, (∀ r ∈ J, ∀ m : M, r • m = 0) →
      P ((singleFunctor (ModuleCat.{u} R) 0).obj M))
    (Y : DerivedCategory (ModuleCat.{u} R)) : P Y :=
  forall_of_forall_single P (forall_single_of_nilpotent_ideal P J hnil hann) Y

end Reductions

end DerivedCategory

end PaperLib
