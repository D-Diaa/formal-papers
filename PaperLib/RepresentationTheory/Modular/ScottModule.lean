module

public import PaperLib.RepresentationTheory.Modular.VertexSource
public import PaperLib.RepresentationTheory.Induction.Duality
public import TauCeti.RepresentationTheory.Rep.Dual
public import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Sylow

import PaperLib.RepresentationTheory.Modular.GreenCorrespondence
import PaperLib.RepresentationTheory.Modular.PPermutation.Basic
import PaperLib.RepresentationTheory.Modular.PPermutation.Induced
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.Transitivity
import TauCeti.RepresentationTheory.Induction.Mackey.Decomposition
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.FiniteIndex
import TauCeti.RepresentationTheory.Rep.OfMulAction
import TauCeti.CategoryTheory.Preadditive.Indecomposable
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.SumProd
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# Trivial-Source Modules and Burry–Scott Modules

This module develops the theory of trivial-source (`p`-permutation) modules and Burry–Scott
modules in modular representation theory of finite groups inside `namespace ModularRep`, built on
canonical `Rep k G` carriers under standard Lean axioms:

1. **Trivial-source / `p`-permutation modules (`ModularRep.IsTrivialSourceModule`)**: defined as
   direct summands (retracts) of finite permutation modules `Rep.ofMulAction k G X`, together with
   finiteness over `k`, orbit-decomposition equivalence with direct summands of finite direct sums
   of induced trivial modules `Ind_H^G k`, closure under direct sums, tensor products, restriction,
   induction along finite-index subgroups, and contragredient duality, and the characterization of
   indecomposable trivial-source modules as precisely those admitting the trivial module as a Green
   source (`ModularRep.isTrivialSourceModule_iff_exists_trivial_source`).
2. **Burry–Scott modules (`ModularRep.IsScottModule`)**: defined as indecomposable direct summands
   of `Ind_H^G k` admitting a nonzero homomorphism to the trivial module `k`, together with
   head and socle multiplicity-one theorems for `Ind_H^G k`, existence and uniqueness up to
   isomorphism, Sylow reduction (`Scott(G, H) ≅ Scott(G, P)`), the vertex theorem identifying the
   vertices of `Scott(G, H)` with the Sylow `p`-subgroups of `H`, the head–socle equivalence
   (`ModularRep.isScottModule_iff_socle`), and self-duality (`ModularRep.IsScottModule.isSelfDual`).
3. **Concrete non-vacuity and sharpness witnesses**: explicit characteristic-`2` separation on
   `C₂ = Multiplicative (ZMod 2)` over `ZMod 2`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct Pointwise

public section

namespace ModularRep

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

universe u

/-! ## Section 1: Trivial-Source / `p`-Permutation Modules -/

section TrivialSourceDefs

variable (k G : Type u) [CommRing k] [Group G]

/-- A representation `M : Rep.{u} k G` is a **trivial-source module** (also called a
**`p`-permutation module** in modular representation theory) if it is a direct summand (retract)
of the permutation module `Rep.ofMulAction k G X` on some finite `G`-set `X`. -/
def IsTrivialSourceModule (M : Rep.{u} k G) : Prop :=
  ∃ (n : ℕ) (act : MulAction G (ULift.{u} (Fin n))),
    Nonempty (Retract M (@Rep.ofMulAction k G _ _ (ULift.{u} (Fin n)) act))

/-- Definitional equation for `ModularRep.IsTrivialSourceModule`. -/
theorem isTrivialSourceModule_def (M : Rep.{u} k G) :
    IsTrivialSourceModule k G M =
      ∃ (n : ℕ) (act : MulAction G (ULift.{u} (Fin n))),
        Nonempty (Retract M (@Rep.ofMulAction k G _ _ (ULift.{u} (Fin n)) act)) := by
  exact rfl

end TrivialSourceDefs

section TrivialSourceBasic

variable {k G : Type u} [CommRing k] [Group G]

/-- Unfolding equivalence for `ModularRep.IsTrivialSourceModule`. -/
@[simp, grind =]
theorem isTrivialSourceModule_iff {M : Rep.{u} k G} :
    IsTrivialSourceModule k G M ↔
      ∃ (n : ℕ) (act : MulAction G (ULift.{u} (Fin n))),
        Nonempty (Retract M (@Rep.ofMulAction k G _ _ (ULift.{u} (Fin n)) act)) := by
  exact Iff.rfl

/-- Any direct summand (retract) of a trivial-source module is a trivial-source module. -/
theorem IsTrivialSourceModule.of_retract {M N : Rep.{u} k G}
    (hN : IsTrivialSourceModule k G N) (r : Retract M N) : IsTrivialSourceModule k G M := by
  obtain ⟨n, act, ⟨rN⟩⟩ := hN; exact ⟨n, act, ⟨r.trans rN⟩⟩

/-- Isomorphic representations preserve the trivial-source property. -/
theorem IsTrivialSourceModule.of_iso {M N : Rep.{u} k G}
    (hM : IsTrivialSourceModule k G M) (e : M ≅ N) : IsTrivialSourceModule k G N :=
  hM.of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩

/-- Being a trivial-source module is invariant under isomorphism in `Rep k G`. -/
theorem isTrivialSourceModule_congr {M N : Rep.{u} k G} (e : M ≅ N) :
    IsTrivialSourceModule k G M ↔ IsTrivialSourceModule k G N :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Every trivial-source module is finitely generated as a `k`-module. -/
theorem IsTrivialSourceModule.module_finite {M : Rep.{u} k G}
    (hM : IsTrivialSourceModule k G M) : Module.Finite k M := by
  obtain ⟨n, act, ⟨r⟩⟩ := hM
  let _ : MulAction G (ULift.{u} (Fin n)) := act
  have _ : Module.Finite k (@Rep.ofMulAction k G _ _ (ULift.{u} (Fin n)) act) :=
    Module.Finite.equiv (MonoidAlgebra.coeffLinearEquiv k).symm
  exact Rep.module_finite_of_retract r

@[instance_reducible]
private def transportMulAction {X Y : Type*} [MulAction G X] (e : X ≃ Y) : MulAction G Y where
  smul g y := e (g • e.symm y)
  one_smul y := by change e ((1 : G) • e.symm y) = y; simp
  mul_smul g₁ g₂ y := by
    change e ((g₁ * g₂) • e.symm y) = e (g₁ • e.symm (e (g₂ • e.symm y))); simp [mul_smul]

private theorem transportMulAction_equiv {X Y : Type*} [MulAction G X] (e : X ≃ Y)
    (g : G) (x : X) : let _ : MulAction G Y := transportMulAction e; e (g • x) = g • e x := by
  change e (g • x) = e (g • e.symm (e x)); simp

/-- The permutation module `Rep.ofMulAction k G X` on any finite `G`-set `X : Type u` is a
trivial-source module. -/
theorem isTrivialSourceModule_ofMulAction (X : Type u) [Finite X] [MulAction G X] :
    IsTrivialSourceModule k G (Rep.ofMulAction k G X) := by
  obtain ⟨n, ⟨e0⟩⟩ := Finite.exists_equiv_fin X
  let e : X ≃ ULift.{u} (Fin n) := e0.trans Equiv.ulift.symm
  let act : MulAction G (ULift.{u} (Fin n)) := transportMulAction e
  let _ : MulAction G (ULift.{u} (Fin n)) := act
  have iso : Rep.ofMulAction k G X ≅ @Rep.ofMulAction k G _ _ (ULift.{u} (Fin n)) act :=
    TauCeti.ofMulActionIsoCongr k e (transportMulAction_equiv e)
  exact ⟨n, act, ⟨⟨iso.hom, iso.inv, iso.hom_inv_id⟩⟩⟩

/-- For any finite-index subgroup `H ≤ G`, the induced trivial module `Ind_H^G k` is a
trivial-source module. -/
theorem isTrivialSourceModule_ind_trivial (H : Subgroup G) [H.FiniteIndex] :
    IsTrivialSourceModule k G (Rep.ind H.subtype (Rep.trivial k H k)) :=
  (isTrivialSourceModule_ofMulAction (G ⧸ H)).of_iso (TauCeti.indTrivialIso k H).symm

/-- The trivial representation `Rep.trivial k G k` is a trivial-source module. -/
theorem isTrivialSourceModule_trivial : IsTrivialSourceModule k G (Rep.trivial k G k) :=
  (isTrivialSourceModule_ofMulAction (G ⧸ (⊤ : Subgroup G))).of_iso
    (TauCeti.quotientTopIsoTrivial k)

/-- For a finite group `G`, the left regular representation `Rep.leftRegular k G` is a
trivial-source module. -/
theorem isTrivialSourceModule_leftRegular [Finite G] :
    IsTrivialSourceModule k G (Rep.leftRegular k G) :=
  (isTrivialSourceModule_ofMulAction (G ⧸ (⊥ : Subgroup G))).of_iso
    (TauCeti.quotientBotIsoLeftRegular k)

/-! ### Permutation Module Decomposition and Closure Operations -/

private noncomputable def ofMulActionSumIsoBiprod (X Y : Type u) [MulAction G X] [MulAction G Y] :
    Rep.ofMulAction k G (X ⊕ Y) ≅ Rep.ofMulAction k G X ⊞ Rep.ofMulAction k G Y := by
  let inlH : X →ₑ[MonoidHom.id G] X ⊕ Y := { toFun := Sum.inl, map_smul' := fun _ _ ↦ rfl }
  let inrH : Y →ₑ[MonoidHom.id G] X ⊕ Y := { toFun := Sum.inr, map_smul' := fun _ _ ↦ rfl }
  let i₁ := inlH.toRepRes (k := k)
  let i₂ := inrH.toRepRes (k := k)
  let eSum := TauCeti.ofMulActionSumEquiv k (G := G) (X := X) (Y := Y)
  let r₁ : Rep.ofMulAction k G (X ⊕ Y) ⟶ Rep.ofMulAction k G X := Rep.ofHom
    { toLinearMap := (LinearMap.fst k _ _).comp eSum.toLinearMap
      isIntertwining' := fun g ↦ MonoidAlgebra.lhom_ext' fun z ↦ LinearMap.ext_ring <|
        congrArg Prod.fst <|
          LinearMap.congr_fun (eSum.isIntertwining' g) (MonoidAlgebra.single z 1) }
  let r₂ : Rep.ofMulAction k G (X ⊕ Y) ⟶ Rep.ofMulAction k G Y := Rep.ofHom
    { toLinearMap := (LinearMap.snd k _ _).comp eSum.toLinearMap
      isIntertwining' := fun g ↦ MonoidAlgebra.lhom_ext' fun z ↦ LinearMap.ext_ring <|
        congrArg Prod.snd <|
          LinearMap.congr_fun (eSum.isIntertwining' g) (MonoidAlgebra.single z 1) }
  refine TauCeti.isoBiprodOfRetracts i₁ r₁ i₂ r₂ ?_ ?_ ?_
  · exact Rep.ofMulAction_hom_ext fun x ↦ by
      change (eSum (i₁.hom (MonoidAlgebra.single x 1))).1 = MonoidAlgebra.single x 1
      rw [inlH.toRepRes_hom_single x 1, TauCeti.ofMulActionSumEquiv_apply_single_inl]
  · exact Rep.ofMulAction_hom_ext fun y ↦ by
      change (eSum (i₂.hom (MonoidAlgebra.single y 1))).2 = MonoidAlgebra.single y 1
      rw [inrH.toRepRes_hom_single y 1, TauCeti.ofMulActionSumEquiv_apply_single_inr]
  · refine Rep.ofMulAction_hom_ext fun z ↦ ?_
    cases z with
    | inl x =>
      change i₁.hom (eSum (MonoidAlgebra.single (.inl x) 1)).1 +
        i₂.hom (eSum (MonoidAlgebra.single (.inl x) 1)).2 = MonoidAlgebra.single (.inl x) 1
      rw [TauCeti.ofMulActionSumEquiv_apply_single_inl, map_zero, add_zero]
      exact inlH.toRepRes_hom_single x 1
    | inr y =>
      change i₁.hom (eSum (MonoidAlgebra.single (.inr y) 1)).1 +
        i₂.hom (eSum (MonoidAlgebra.single (.inr y) 1)).2 = MonoidAlgebra.single (.inr y) 1
      rw [TauCeti.ofMulActionSumEquiv_apply_single_inr, map_zero, zero_add]
      exact inrH.toRepRes_hom_single y 1

/-- The direct sum (binary biproduct) of two trivial-source modules is a trivial-source module. -/
theorem IsTrivialSourceModule.biprod {M N : Rep.{u} k G}
    (hM : IsTrivialSourceModule k G M) (hN : IsTrivialSourceModule k G N) :
    IsTrivialSourceModule k G (M ⊞ N) := by
  obtain ⟨m, actM, ⟨rM⟩⟩ := hM; obtain ⟨n, actN, ⟨rN⟩⟩ := hN
  let _ : MulAction G (ULift.{u} (Fin m)) := actM
  let _ : MulAction G (ULift.{u} (Fin n)) := actN
  let eSum := ofMulActionSumIsoBiprod (k := k) (G := G) (ULift.{u} (Fin m)) (ULift.{u} (Fin n))
  have rMN : Retract (M ⊞ N)
      (Rep.ofMulAction k G (ULift.{u} (Fin m)) ⊞ Rep.ofMulAction k G (ULift.{u} (Fin n))) :=
    ⟨Limits.biprod.map rM.i rN.i, Limits.biprod.map rM.r rN.r, by
      apply Limits.biprod.hom_ext' <;> simp⟩
  exact (isTrivialSourceModule_ofMulAction (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin n))).of_retract
    (rMN.trans (Retract.ofIso eSum.symm))

private noncomputable def ofMulActionSigmaIsoBiproduct {ι : Type u} [Fintype ι]
    (X : ι → Type u) [∀ i, MulAction G (X i)] :
    Rep.ofMulAction k G (Σ i, X i) ≅ ⨁ (fun i ↦ Rep.ofMulAction k G (X i)) := by
  classical
  let eLin : MonoidAlgebra k (Σ i, X i) ≃ₗ[k] DirectSum ι (fun i ↦ MonoidAlgebra k (X i)) :=
    (MonoidAlgebra.coeffLinearEquiv k).trans <|
      (Finsupp.sigmaFinsuppLEquivPiFinsupp (R := k) (M := k)).trans <|
        (LinearEquiv.piCongrRight fun i ↦ (MonoidAlgebra.coeffLinearEquiv k).symm).trans <|
          (DirectSum.linearEquivFunOnFintype k ι (fun i ↦ MonoidAlgebra k (X i))).symm
  let eDS : Representation.Equiv (Representation.ofMulAction k G (Σ i, X i))
      (Representation.directSum fun i ↦ Representation.ofMulAction k G (X i)) :=
    { toLinearEquiv := eLin
      isIntertwining' := fun g ↦ MonoidAlgebra.lhom_ext' fun ⟨i, x⟩ ↦ LinearMap.ext_ring <| by
        have hfun (f : ∀ j, MonoidAlgebra k (X j)) (j : ι) :
            ((DirectSum.linearEquivFunOnFintype k ι (fun i ↦ MonoidAlgebra k (X i))).symm f) j =
              f j :=
          congrFun ((DirectSum.linearEquivFunOnFintype k ι _).apply_symm_apply f) j
        have hcs (z : Σ j, X j) :
            MonoidAlgebra.coeffLinearEquiv k (MonoidAlgebra.single z (1 : k)) =
              Finsupp.single z 1 := by
          ext w; simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
        ext j y
        change (eLin (Representation.ofMulAction k G (Σ j, X j) g
            (MonoidAlgebra.single ⟨i, x⟩ 1)) j).coeff y =
          (Representation.directSum (fun j ↦ Representation.ofMulAction k G (X j)) g
            (eLin (MonoidAlgebra.single ⟨i, x⟩ 1)) j).coeff y
        simp only [eLin, LinearEquiv.trans_apply, Representation.ofMulAction_single,
          Representation.directSum_apply, DirectSum.lmap_apply, hfun,
          LinearEquiv.piCongrRight_apply, hcs]
        change (Finsupp.sigmaFinsuppLEquivPiFinsupp k (Finsupp.single ⟨i, g • x⟩ (1 : k)) j) y =
          (Representation.ofMulAction k G (X j) g ((MonoidAlgebra.coeffLinearEquiv k).symm
            (Finsupp.sigmaFinsuppLEquivPiFinsupp k (Finsupp.single ⟨i, x⟩ (1 : k)) j))).coeff y
        by_cases hj : i = j
        · subst hj
          have h1 : ∀ w : X i, Finsupp.sigmaFinsuppLEquivPiFinsupp k
              (Finsupp.single (⟨i, w⟩ : Σ j, X j) (1 : k)) i = Finsupp.single w 1 := fun w ↦ by
            ext z; simp [Finsupp.sigmaFinsuppLEquivPiFinsupp_apply, Finsupp.single_apply]
          have h3 : (MonoidAlgebra.coeffLinearEquiv k).symm (Finsupp.single x (1 : k)) =
              MonoidAlgebra.single x 1 :=
            (MonoidAlgebra.coeffLinearEquiv k).injective <| by
              ext z; simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
          rw [h1 (g • x), h1 x, h3, Representation.ofMulAction_single, MonoidAlgebra.coeff_single]
        · have h0 : ∀ w : X i, Finsupp.sigmaFinsuppLEquivPiFinsupp k
              (Finsupp.single (⟨i, w⟩ : Σ j, X j) (1 : k)) j = 0 := fun w ↦ by
            ext z; simp [Finsupp.sigmaFinsuppLEquivPiFinsupp_apply, hj]
          rw [h0 (g • x), h0 x, map_zero, map_zero]; simp }
  exact (Rep.mkIso eDS) ≪≫ Rep.directSumIsoBiproduct (fun i ↦ Rep.ofMulAction k G (X i))

/-- Any finite direct sum (biproduct) of trivial-source modules is a trivial-source module. -/
theorem IsTrivialSourceModule.biproduct {ι : Type*} [Finite ι]
    (M : ι → Rep.{u} k G) [HasBiproduct M]
    (hM : ∀ i, IsTrivialSourceModule k G (M i)) :
    IsTrivialSourceModule k G (⨁ M) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨m, ⟨eι⟩⟩ := Finite.exists_equiv_fin ι
  let ι' := ULift.{u} (Fin m)
  let e : ι ≃ ι' := eι.trans Equiv.ulift.symm
  choose n act r using fun i : ι' ↦ hM (e.symm i)
  let _ : ∀ i : ι', MulAction G (ULift.{u} (Fin (n i))) := act
  let eIdx : (⨁ M) ≅ ⨁ fun i : ι' ↦ M (e.symm i) :=
    { hom := Limits.biproduct.lift fun i ↦ Limits.biproduct.π M (e.symm i)
      inv := Limits.biproduct.lift fun j ↦
        Limits.biproduct.π (fun i ↦ M (e.symm i)) (e j) ≫ eqToHom (by simp)
      hom_inv_id := Limits.biproduct.hom_ext _ _ fun j ↦ by simp
      inv_hom_id := Limits.biproduct.hom_ext _ _ fun i ↦ by simp }
  let rBip : Retract (⨁ fun i : ι' ↦ M (e.symm i))
      (⨁ fun i : ι' ↦ Rep.ofMulAction k G (ULift.{u} (Fin (n i)))) :=
    { i := Limits.biproduct.map fun i ↦ (r i).some.i
      r := Limits.biproduct.map fun i ↦ (r i).some.r
      retract := Limits.biproduct.hom_ext' _ _ fun i ↦ by simp }
  let eSig := ofMulActionSigmaIsoBiproduct (k := k) (G := G) (fun i : ι' ↦ ULift.{u} (Fin (n i)))
  exact (isTrivialSourceModule_ofMulAction (Σ i : ι', ULift.{u} (Fin (n i)))).of_retract
    (((Retract.ofIso eIdx).trans rBip).trans (Retract.ofIso eSig.symm))

/-- Over a finite group `G`, a representation `M : Rep.{u} k G` is a trivial-source module if and
only if it is a retract of a finite biproduct of induced trivial modules `Ind_{H_i}^G k`. -/
theorem isTrivialSourceModule_iff_exists_biproduct_ind_trivial [Finite G] {M : Rep.{u} k G} :
    IsTrivialSourceModule k G M ↔
      ∃ (n : ℕ) (H : Fin n → Subgroup G),
        Nonempty (Retract M (⨁ fun i : Fin n ↦ Rep.ind (H i).subtype (Rep.trivial k (H i) k))) := by
  classical
  constructor
  · rintro ⟨m, act, ⟨r⟩⟩
    let _ : MulAction G (ULift.{u} (Fin m)) := act
    let Q := MulAction.orbitRel.Quotient G (ULift.{u} (Fin m))
    let _ : Fintype Q := Fintype.ofFinite Q
    obtain ⟨n, ⟨eQ⟩⟩ := Finite.exists_equiv_fin Q
    let H : Fin n → Subgroup G := fun i ↦ MulAction.stabilizer G (eQ.symm i).out
    let eOrb : ULift.{u} (Fin m) ≃ Σ q : Q, G ⧸ MulAction.stabilizer G q.out :=
      (MulAction.selfEquivSigmaOrbits G (ULift.{u} (Fin m))).trans
        (Equiv.sigmaCongrRight fun q ↦ MulAction.orbitEquivQuotientStabilizer G q.out)
    have hOrbSymm : ∀ (g : G) (z : Σ q : Q, G ⧸ MulAction.stabilizer G q.out),
        eOrb.symm (g • z) = g • eOrb.symm z := fun g ⟨q, c⟩ ↦
      QuotientGroup.induction_on c fun a ↦ by
        change ((MulAction.orbitEquivQuotientStabilizer G q.out).symm ((g * a : G) : G ⧸ _) :
            ULift.{u} (Fin m)) =
          g • ((MulAction.orbitEquivQuotientStabilizer G q.out).symm (a : G ⧸ _) :
            ULift.{u} (Fin m))
        rw [MulAction.orbitEquivQuotientStabilizer_symm_apply,
          MulAction.orbitEquivQuotientStabilizer_symm_apply, mul_smul]
    have hOrb (g : G) (x : ULift.{u} (Fin m)) : eOrb (g • x) = g • eOrb x :=
      eOrb.symm.injective (by rw [eOrb.symm_apply_apply, hOrbSymm, eOrb.symm_apply_apply])
    let eSig : (Σ q : Q, G ⧸ MulAction.stabilizer G q.out) ≃ Σ i : Fin n, G ⧸ H i :=
      Equiv.sigmaCongr eQ fun q ↦ Subgroup.quotientEquivOfEq (by simp [H])
    let eFull := eOrb.trans eSig
    have hEquiv (g : G) (x : ULift.{u} (Fin m)) : eFull (g • x) = g • eFull x := by
      change eSig (eOrb (g • x)) = g • eSig (eOrb x); rw [hOrb]
      rcases eOrb x with ⟨q, c⟩; exact QuotientGroup.induction_on c fun _ ↦ rfl
    let ePerm := TauCeti.ofMulActionIsoCongr k eFull hEquiv
    let ePermULift : Rep.ofMulAction k G (Σ i : Fin n, G ⧸ H i) ≅
        Rep.ofMulAction k G (Σ i : ULift.{u} (Fin n), G ⧸ H i.down) :=
      TauCeti.ofMulActionIsoCongr k
        (Equiv.sigmaCongrLeft' (β := fun i : ULift.{u} (Fin n) ↦ G ⧸ H i.down) Equiv.ulift).symm
        (fun _ ⟨_, _⟩ ↦ rfl)
    let eBip1 := ofMulActionSigmaIsoBiproduct (k := k) (G := G)
      (fun i : ULift.{u} (Fin n) ↦ G ⧸ H i.down)
    let eBip2 : (⨁ fun i : ULift.{u} (Fin n) ↦ Rep.ofMulAction k G (G ⧸ H i.down)) ≅
        ⨁ fun i : Fin n ↦ Rep.ofMulAction k G (G ⧸ H i) :=
      { hom := Limits.biproduct.lift fun i ↦ Limits.biproduct.π _ (ULift.up i)
        inv := Limits.biproduct.lift fun j ↦ Limits.biproduct.π _ j.down
        hom_inv_id := Limits.biproduct.hom_ext _ _ fun j ↦ by simp
        inv_hom_id := Limits.biproduct.hom_ext _ _ fun i ↦ by simp }
    let eInd := Limits.biproduct.mapIso fun i : Fin n ↦ (TauCeti.indTrivialIso k (H i)).symm
    exact ⟨n, H, ⟨r.trans (Retract.ofIso (ePerm ≪≫ ePermULift ≪≫ eBip1 ≪≫ eBip2 ≪≫ eInd))⟩⟩
  · rintro ⟨n, H, ⟨r⟩⟩
    exact (IsTrivialSourceModule.biproduct
      (fun i : Fin n ↦ Rep.ind (H i).subtype (Rep.trivial k (H i) k))
      (fun i ↦ isTrivialSourceModule_ind_trivial (H i))).of_retract r

private noncomputable def ofMulActionProdIsoTensor (X Y : Type u) [MulAction G X] [MulAction G Y] :
    Rep.ofMulAction k G (X × Y) ≅ Rep.ofMulAction k G X ⊗ Rep.ofMulAction k G Y := by
  let eLin : MonoidAlgebra k (X × Y) ≃ₗ[k] MonoidAlgebra k X ⊗[k] MonoidAlgebra k Y :=
    (MonoidAlgebra.coeffLinearEquiv k).trans <|
      (finsuppTensorFinsupp' k X Y).symm.trans <|
        TensorProduct.congr (MonoidAlgebra.coeffLinearEquiv k).symm
          (MonoidAlgebra.coeffLinearEquiv k).symm
  let eRep : Representation.Equiv (Representation.ofMulAction k G (X × Y))
      (Representation.tprod (Representation.ofMulAction k G X)
        (Representation.ofMulAction k G Y)) :=
    { toLinearEquiv := eLin
      isIntertwining' := fun g ↦ MonoidAlgebra.lhom_ext' fun ⟨x, y⟩ ↦ LinearMap.ext_ring <| by
        change eLin (Representation.ofMulAction k G (X × Y) g
            (MonoidAlgebra.single (x, y) 1)) =
          Representation.tprod (Representation.ofMulAction k G X)
            (Representation.ofMulAction k G Y) g (eLin (MonoidAlgebra.single (x, y) 1))
        simp [eLin, Representation.ofMulAction_single, Representation.tprod_apply,
          finsuppTensorFinsupp'_symm_single_eq_single_one_tmul] }
  exact Rep.mkIso eRep

/-- The tensor product of two trivial-source modules is a trivial-source module. -/
theorem IsTrivialSourceModule.tensor {M N : Rep.{u} k G}
    (hM : IsTrivialSourceModule k G M) (hN : IsTrivialSourceModule k G N) :
    IsTrivialSourceModule k G (M ⊗ N) := by
  obtain ⟨m, actM, ⟨rM⟩⟩ := hM
  obtain ⟨n, actN, ⟨rN⟩⟩ := hN
  let _ : MulAction G (ULift.{u} (Fin m)) := actM
  let _ : MulAction G (ULift.{u} (Fin n)) := actN
  let eProd := ofMulActionProdIsoTensor (k := k) (G := G)
    (ULift.{u} (Fin m)) (ULift.{u} (Fin n))
  have rMN : Retract (M ⊗ N)
      (Rep.ofMulAction k G (ULift.{u} (Fin m)) ⊗ Rep.ofMulAction k G (ULift.{u} (Fin n))) :=
    ⟨rM.i ⊗ₘ rN.i, rM.r ⊗ₘ rN.r, by
      simp [tensorHom_comp_tensorHom, rM.retract, rN.retract]⟩
  exact (isTrivialSourceModule_ofMulAction (ULift.{u} (Fin m) × ULift.{u} (Fin n))).of_retract
    (rMN.trans ⟨eProd.inv, eProd.hom, eProd.inv_hom_id⟩)

/-- Restricting a trivial-source `k[G]`-module to any subgroup `H ≤ G` yields a trivial-source
`k[H]`-module. -/
theorem IsTrivialSourceModule.res (H : Subgroup G) {M : Rep.{u} k G}
    (hM : IsTrivialSourceModule k G M) :
    IsTrivialSourceModule k H (Rep.res H.subtype M) := by
  obtain ⟨n, act, ⟨r⟩⟩ := hM
  let _ : MulAction G (ULift.{u} (Fin n)) := act
  let actH : MulAction H (ULift.{u} (Fin n)) := MulAction.compHom (ULift.{u} (Fin n)) H.subtype
  let _ : MulAction H (ULift.{u} (Fin n)) := actH
  refine ⟨n, actH, ⟨?_⟩⟩
  let rRes : Retract (Rep.res H.subtype M)
      (Rep.res H.subtype (@Rep.ofMulAction k G _ _ (ULift.{u} (Fin n)) act)) :=
    r.map (Rep.resFunctor H.subtype)
  let eRes : Rep.res H.subtype (@Rep.ofMulAction k G _ _ (ULift.{u} (Fin n)) act) ≅
      @Rep.ofMulAction k H _ _ (ULift.{u} (Fin n)) actH :=
    Rep.mkIso
      { toLinearEquiv := LinearEquiv.refl k _
        isIntertwining' := fun h ↦ MonoidAlgebra.lhom_ext' fun x ↦ LinearMap.ext_ring <| by
          change Representation.ofMulAction k G (ULift.{u} (Fin n)) (h : G)
              (MonoidAlgebra.single x 1) =
            Representation.ofMulAction k H (ULift.{u} (Fin n)) h (MonoidAlgebra.single x 1)
          simp [Representation.ofMulAction_single, actH, MulAction.compHom_smul_def] }
  exact rRes.trans ⟨eRes.hom, eRes.inv, eRes.hom_inv_id⟩

private noncomputable def indOfMulActionIso (H : Subgroup G) (Y : Type u) [MulAction H Y] :
    Rep.ind H.subtype (Rep.ofMulAction k H Y) ≅
      @Rep.ofMulAction k G _ _ (Quotient (MulAction.orbitRel H (G × Y)))
        (MulAction.inducedBalancedMulAction H Y) := by
  let _ : DistribMulAction H (Y →₀ k) := MulAction.instDistribMulActionPermFinsupp k H Y
  let _ : SMulCommClass H k (Y →₀ k) := MulAction.instSMulCommClassPermFinsupp k H Y
  let _ : MulAction G (Quotient (MulAction.orbitRel H (G × Y))) :=
    MulAction.inducedBalancedMulAction H Y
  let eY : Representation.Equiv (Representation.ofMulAction k H Y)
      (DistribMulAction.toModuleEnd k (Y →₀ k)) :=
    { toLinearEquiv := MonoidAlgebra.coeffLinearEquiv k
      isIntertwining' := fun h ↦ MonoidAlgebra.lhom_ext' fun y ↦ LinearMap.ext_ring <| by
        change MonoidAlgebra.coeffLinearEquiv k
            (Representation.ofMulAction k H Y h (MonoidAlgebra.single y 1)) =
          MulAction.permutationAction k H Y h
            (MonoidAlgebra.coeffLinearEquiv k (MonoidAlgebra.single y 1))
        simp [Representation.ofMulAction_single, MulAction.permutationAction_single] }
  let e0 : Rep.ind H.subtype (Rep.ofMulAction k H Y) ≅
      Rep.ind H.subtype (Rep.of (DistribMulAction.toModuleEnd k (Y →₀ k))) :=
    (Rep.indFunctor k H.subtype).mapIso (Rep.mkIso eY)
  let e1 : Representation.Equiv
      (Representation.ind H.subtype (DistribMulAction.toModuleEnd k (Y →₀ k)))
      (Representation.ofMulAction k G (Quotient (MulAction.orbitRel H (G × Y)))) :=
    { toLinearEquiv := (MulAction.indVBalancedFinsuppLinearEquiv k H Y).trans
        (MonoidAlgebra.coeffLinearEquiv k).symm
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ by
        have h := MulAction.indVBalancedFinsuppLinearEquiv_smul (R := k) H Y g x
        change MulAction.indVBalancedFinsuppLinearEquiv k H Y
            (Representation.ind H.subtype (DistribMulAction.toModuleEnd k (Y →₀ k)) g x) = _ at h
        change (MonoidAlgebra.coeffLinearEquiv k).symm
            (MulAction.indVBalancedFinsuppLinearEquiv k H Y
              (Representation.ind H.subtype (DistribMulAction.toModuleEnd k (Y →₀ k)) g x)) = _
        rw [h]
        let f₁ := (MonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap.comp
          (MulAction.permutationAction k G (Quotient (MulAction.orbitRel H (G × Y))) g)
        let f₂ := (Representation.ofMulAction k G (Quotient (MulAction.orbitRel H (G × Y))) g).comp
          (MonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap
        refine LinearMap.congr_fun (f := f₁) (g := f₂)
          (Finsupp.lhom_ext' fun q ↦ LinearMap.ext_ring <| by
            simp [f₁, f₂, MulAction.permutationAction_single,
              Representation.ofMulAction_single]) _ }
  exact e0 ≪≫ Rep.mkIso e1

/-- Inducing a trivial-source `k[H]`-module from a finite-index subgroup `H ≤ G` yields a
trivial-source `k[G]`-module. -/
theorem IsTrivialSourceModule.ind (H : Subgroup G) [H.FiniteIndex] {N : Rep.{u} k H}
    (hN : IsTrivialSourceModule k H N) :
    IsTrivialSourceModule k G (Rep.ind H.subtype N) := by
  obtain ⟨n, act, ⟨r⟩⟩ := hN
  let _ : MulAction H (ULift.{u} (Fin n)) := act
  let _ : MulAction G (Quotient (MulAction.orbitRel H (G × ULift.{u} (Fin n)))) :=
    MulAction.inducedBalancedMulAction H (ULift.{u} (Fin n))
  have _ : Finite (Quotient (MulAction.orbitRel H (G × ULift.{u} (Fin n)))) :=
    MulAction.finite_inducedBalancedQuotient H (ULift.{u} (Fin n))
  let eInd := indOfMulActionIso (k := k) H (ULift.{u} (Fin n))
  exact (isTrivialSourceModule_ofMulAction
    (Quotient (MulAction.orbitRel H (G × ULift.{u} (Fin n))))).of_retract
    ((r.map (Rep.indFunctor k H.subtype)).trans (Retract.ofIso eInd))

private noncomputable def ofMulActionDualIso (X : Type u) [Finite X] [MulAction G X] :
    (Rep.ofMulAction k G X).dual ≅ Rep.ofMulAction k G X := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let toFun : Module.Dual k (MonoidAlgebra k X) →ₗ[k] MonoidAlgebra k X :=
    { toFun := fun φ ↦ ∑ x : X, MonoidAlgebra.single x (φ (MonoidAlgebra.single x 1))
      map_add' := fun _ _ ↦ by
        simp only [LinearMap.add_apply, MonoidAlgebra.single_add, Finset.sum_add_distrib]
      map_smul' := fun r φ ↦ by
        simp only [LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [MonoidAlgebra.smul_single', mul_comm] }
  let coeffDual (x : X) : Module.Dual k (MonoidAlgebra k X) :=
    { toFun := fun v ↦ v.coeff x, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  let invFun : MonoidAlgebra k X →ₗ[k] Module.Dual k (MonoidAlgebra k X) :=
    (Finsupp.lift (Module.Dual k (MonoidAlgebra k X)) k X coeffDual).comp
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
  have hInvSingle (x y : X) (r : k) :
      invFun (MonoidAlgebra.single x r) (MonoidAlgebra.single y 1) = if x = y then r else 0 := by
    have hcoeff : MonoidAlgebra.coeffLinearEquiv k (MonoidAlgebra.single x r) =
        Finsupp.single x r :=
      Finsupp.ext fun z ↦ by simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    change (Finsupp.lift _ k X coeffDual (MonoidAlgebra.coeffLinearEquiv k
      (MonoidAlgebra.single x r))) (MonoidAlgebra.single y 1) = _
    rw [hcoeff, Finsupp.lift_apply, Finsupp.sum_single_index (by simp)]
    change r * (MonoidAlgebra.single y (1 : k)).coeff x = _
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]; by_cases h : x = y <;> simp [h, Ne.symm]
  have hRight : toFun.comp invFun = LinearMap.id :=
    MonoidAlgebra.lhom_ext' fun x ↦ LinearMap.ext_ring <| by
      change ∑ y : X, MonoidAlgebra.single y
        (invFun (MonoidAlgebra.single x 1) (MonoidAlgebra.single y 1)) = MonoidAlgebra.single x 1
      simp_rw [hInvSingle]
      rw [Finset.sum_eq_single x (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]; simp
  have hLeft : invFun.comp toFun = LinearMap.id :=
    LinearMap.ext fun φ ↦ MonoidAlgebra.lhom_ext' fun x ↦ LinearMap.ext_ring <| by
      change invFun (∑ y : X, MonoidAlgebra.single y (φ (MonoidAlgebra.single y 1)))
        (MonoidAlgebra.single x 1) = φ (MonoidAlgebra.single x 1)
      rw [map_sum, LinearMap.sum_apply]; simp_rw [hInvSingle]
      rw [Finset.sum_eq_single x (fun _ _ h ↦ by simp [h]) (by simp)]; simp
  refine Rep.mkIso (Representation.Equiv.mk (LinearEquiv.ofLinearMap toFun invFun hRight hLeft)
    fun g ↦ LinearMap.ext fun φ ↦ ?_)
  change ∑ x : X, MonoidAlgebra.single x
      (φ (Representation.ofMulAction k G X g⁻¹ (MonoidAlgebra.single x 1))) =
    Representation.ofMulAction k G X g
      (∑ x : X, MonoidAlgebra.single x (φ (MonoidAlgebra.single x 1)))
  rw [map_sum]; refine Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun x ↦ ?_
  change MonoidAlgebra.single x
      (φ (Representation.ofMulAction k G X g⁻¹ (MonoidAlgebra.single x 1))) =
    Representation.ofMulAction k G X g
      (MonoidAlgebra.single (g⁻¹ • x) (φ (MonoidAlgebra.single (g⁻¹ • x) 1)))
  rw [Representation.ofMulAction_single, Representation.ofMulAction_single, smul_inv_smul]

/-- The contragredient dual of a trivial-source module is a trivial-source module. -/
theorem IsTrivialSourceModule.dual {M : Rep.{u} k G}
    (hM : IsTrivialSourceModule k G M) : IsTrivialSourceModule k G M.dual := by
  obtain ⟨n, act, ⟨r⟩⟩ := hM; let _ : MulAction G (ULift.{u} (Fin n)) := act
  have rDual : Retract M.dual (@Rep.ofMulAction k G _ _ (ULift.{u} (Fin n)) act).dual :=
    ⟨Rep.dualMap r.r, Rep.dualMap r.i, by rw [← Rep.dualMap_comp, r.retract, Rep.dualMap_id]⟩
  exact (isTrivialSourceModule_ofMulAction (ULift.{u} (Fin n))).of_retract
    (rDual.trans (Retract.ofIso (ofMulActionDualIso (k := k) (G := G) (ULift.{u} (Fin n)))))

end TrivialSourceBasic

section TrivialSourceCharacterization

variable {k G : Type u} [Field k] [Group G] [Finite G]

/-- **Characterization of indecomposable trivial-source modules**: over a field `k` for a finite
group `G`, an indecomposable representation `M` is a trivial-source module if and only if there
exists a subgroup `P ≤ G` such that the trivial `k[P]`-module is a Green source of `M` (with
vertex `P`). -/
theorem isTrivialSourceModule_iff_exists_trivial_source {M : Rep.{u} k G} (hM : Indecomposable M) :
    IsTrivialSourceModule k G M ↔
      ∃ P : Subgroup G, IsSourceOf k G P M (Rep.trivial k P k) := by
  constructor
  · intro hTS
    have _ : Module.Finite k M := hTS.module_finite
    have _ : IsLocalRing (End M) := (Rep.indecomposable_iff_isLocalRing_end_of_field M).mp hM
    obtain ⟨n, H, ⟨rBip⟩⟩ := isTrivialSourceModule_iff_exists_biproduct_ind_trivial.mp hTS
    obtain ⟨i, ⟨rH⟩⟩ := Rep.exists_retract_of_retract_biproduct rBip
    obtain ⟨P, hP⟩ := exists_isVertexOf hM
    obtain ⟨V, hV_fin, ⟨rVres⟩, hV_src⟩ := exists_isSourceOf hP
    have _ : Module.Finite k V := hV_fin
    have _ : IsLocalRing (End V) :=
      (Rep.indecomposable_iff_isLocalRing_end_of_field V).mp hV_src.indecomposable
    let rResInd := rVres.trans (rH.map (Rep.resFunctor P.subtype))
    let eMackey := Rep.mackeyDecomposition (H := H i) (K := P) (Rep.trivial k (H i) k) ≪≫
      Rep.directSumIsoBiproduct
        (fun D : DoubleCoset.Quotient (P : Set G) ((H i : Subgroup G) : Set G) ↦
          Rep.mackeySummand (H i) P D.out (Rep.trivial k (H i) k))
    obtain ⟨D, ⟨rMack⟩⟩ := Rep.exists_retract_of_retract_biproduct
      (rResInd.trans (Retract.ofIso eMackey))
    let Q : Subgroup P := (TauCeti.mackeySubgroup D.out (H i) P).subgroupOf P
    have hMackIso : Rep.mackeySummand (H i) P D.out (Rep.trivial k (H i) k) ≅
        Rep.ind Q.subtype (Rep.trivial k Q k) := by
      rw [Rep.mackeySummand_eq_ind_res_conjRep]
      exact (Rep.indFunctor k Q.subtype).mapIso
        (Rep.mkIso (Representation.Equiv.mk (LinearEquiv.refl k k) fun _ ↦ rfl))
    have rVQ : Retract V (Rep.ind Q.subtype (Rep.trivial k Q k)) :=
      rMack.trans (Retract.ofIso hMackIso)
    have hV_relQ : IsRelativelyProjective k P Q V :=
      (isRelativelyProjective_ind Q (Rep.trivial k Q k)).of_retract rVQ
    have hM_relQ : IsRelativelyProjective k G (Q.map P.subtype) M := by
      obtain ⟨rMind⟩ := hV_src.nonempty_retract_ind
      exact hV_relQ.ind_map_subtype.of_retract rMind
    have hQmap_eq : Q.map P.subtype = P := hP.minimal.eq_of_le hM_relQ (Subgroup.map_subtype_le Q)
    have hQ_top : Q = ⊤ := by
      ext x; simp only [Subgroup.mem_top, iff_true]
      have hx : (x : G) ∈ Q.map P.subtype := hQmap_eq.symm ▸ x.2
      obtain ⟨y, hyQ, hyx⟩ := Subgroup.mem_map.mp hx
      exact (Subtype.ext hyx) ▸ hyQ
    have hIndTopIso : Rep.ind Q.subtype (Rep.trivial k Q k) ≅ Rep.trivial k P k :=
      TauCeti.indTrivialIso k Q ≪≫ TauCeti.quotientIsoCongr k hQ_top ≪≫
        TauCeti.quotientTopIsoTrivial k
    obtain ⟨eV⟩ := Rep.nonempty_iso_of_retract_indecomposable hV_src.indecomposable
      Rep.indecomposable_trivial (rVQ.trans (Retract.ofIso hIndTopIso))
    exact ⟨P, hV_src.of_iso (Iso.refl M) eV⟩
  · rintro ⟨P, hsrc⟩
    obtain ⟨r⟩ := hsrc.nonempty_retract_ind
    exact (isTrivialSourceModule_ind_trivial P).of_retract r

end TrivialSourceCharacterization

/-! ### Section 2: Burry–Scott Modules -/

section ScottModuleDefs

variable (k G : Type u) [CommRing k] [Group G]

/-- A representation `M : Rep.{u} k G` is a **Burry–Scott module** for a subgroup `H ≤ G` if `M`
is indecomposable, occurs as a direct summand (retract) of `Ind_H^G k`, and admits a nonzero
`k[G]`-module homomorphism to the trivial representation `Rep.trivial k G k`. -/
def IsScottModule (H : Subgroup G) (M : Rep.{u} k G) : Prop :=
  Indecomposable M ∧
    Nonempty (Retract M (Rep.ind H.subtype (Rep.trivial k H k))) ∧
    ∃ f : M ⟶ Rep.trivial k G k, f ≠ 0

/-- Definitional unfolding of `ModularRep.IsScottModule`. -/
theorem isScottModule_def (H : Subgroup G) (M : Rep.{u} k G) :
    IsScottModule k G H M =
      (Indecomposable M ∧ Nonempty (Retract M (Rep.ind H.subtype (Rep.trivial k H k))) ∧
        ∃ f : M ⟶ Rep.trivial k G k, f ≠ 0) := by exact rfl

end ScottModuleDefs

section ScottModuleBasic

variable {k G : Type u} [CommRing k] [Group G]

/-- Characterization of `ModularRep.IsScottModule`. -/
@[simp, grind =]
theorem isScottModule_iff {H : Subgroup G} {M : Rep.{u} k G} :
    IsScottModule k G H M ↔
      Indecomposable M ∧ Nonempty (Retract M (Rep.ind H.subtype (Rep.trivial k H k))) ∧
        ∃ f : M ⟶ Rep.trivial k G k, f ≠ 0 := by exact Iff.rfl

/-- Every Burry–Scott module is indecomposable. -/
theorem IsScottModule.indecomposable {H : Subgroup G} {M : Rep.{u} k G}
    (hM : IsScottModule k G H M) : Indecomposable M := hM.1

/-- Every Burry–Scott module for `H` is a direct summand of `Ind_H^G k`. -/
theorem IsScottModule.nonempty_retract_ind_trivial {H : Subgroup G} {M : Rep.{u} k G}
    (hM : IsScottModule k G H M) :
    Nonempty (Retract M (Rep.ind H.subtype (Rep.trivial k H k))) := hM.2.1

/-- Every Burry–Scott module admits a nonzero homomorphism to the trivial module. -/
theorem IsScottModule.exists_hom_trivial_ne_zero {H : Subgroup G} {M : Rep.{u} k G}
    (hM : IsScottModule k G H M) : ∃ f : M ⟶ Rep.trivial k G k, f ≠ 0 := hM.2.2

/-- Being a Burry–Scott module for `H` is preserved under isomorphism. -/
theorem IsScottModule.of_iso {H : Subgroup G} {M N : Rep.{u} k G}
    (hM : IsScottModule k G H M) (e : M ≅ N) : IsScottModule k G H N := by
  obtain ⟨r⟩ := hM.2.1; obtain ⟨f, hf⟩ := hM.2.2
  exact ⟨hM.1.of_iso e, ⟨⟨e.inv ≫ r.i, r.r ≫ e.hom, by simp⟩⟩,
    e.inv ≫ f, fun h0 ↦ hf (by simpa using congrArg (e.hom ≫ ·) h0)⟩

/-- Isomorphic representations satisfy `IsScottModule k G H` identically. -/
theorem isScottModule_congr {H : Subgroup G} {M N : Rep.{u} k G} (e : M ≅ N) :
    IsScottModule k G H M ↔ IsScottModule k G H N :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Every Burry–Scott module for a finite-index subgroup `H ≤ G` is a trivial-source module. -/
theorem IsScottModule.isTrivialSourceModule {H : Subgroup G} [H.FiniteIndex] {M : Rep.{u} k G}
    (hM : IsScottModule k G H M) : IsTrivialSourceModule k G M :=
  let ⟨r⟩ := hM.2.1; (isTrivialSourceModule_ind_trivial H).of_retract r

/-- Every Burry–Scott module for a finite-index subgroup `H ≤ G` is finitely generated over `k`. -/
theorem IsScottModule.module_finite {H : Subgroup G} [H.FiniteIndex] {M : Rep.{u} k G}
    (hM : IsScottModule k G H M) : Module.Finite k M := hM.isTrivialSourceModule.module_finite

end ScottModuleBasic

section ScottModuleMultiplicity

variable {k G : Type u} [Field k] [Group G] [Finite G]

private noncomputable def homBiprodLeftEquiv (X Y Z : Rep.{u} k G) :
    (X ⊞ Y ⟶ Z) ≃ₗ[k] (X ⟶ Z) × (Y ⟶ Z) where
  toFun f := (biprod.inl ≫ f, biprod.inr ≫ f)
  invFun p := biprod.desc p.1 p.2
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  left_inv f := biprod.hom_ext' _ _ (by simp) (by simp)
  right_inv p := by ext <;> simp

private noncomputable def homBiprodRightEquiv (Z X Y : Rep.{u} k G) :
    (Z ⟶ X ⊞ Y) ≃ₗ[k] (Z ⟶ X) × (Z ⟶ Y) where
  toFun f := (f ≫ biprod.fst, f ≫ biprod.snd)
  invFun p := biprod.lift p.1 p.2
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  left_inv f := biprod.hom_ext _ _ (by simp) (by simp)
  right_inv p := by ext <;> simp

private noncomputable def homBiproductLeftEquiv {n : ℕ} (X : Fin n → Rep.{u} k G)
    (Z : Rep.{u} k G) : (biproduct X ⟶ Z) ≃ₗ[k] (∀ i : Fin n, X i ⟶ Z) where
  toFun f i := biproduct.ι X i ≫ f
  invFun g := biproduct.desc g
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv f := biproduct.hom_ext' _ _ fun i ↦ by simp
  right_inv g := by ext i; simp

omit [Finite G] in
/-- **Head multiplicity one**: `dim_k Hom_{k[G]}(Ind_H^G k, k) = 1`. -/
theorem finrank_hom_ind_trivial_trivial (H : Subgroup G) :
    Module.finrank k (Rep.ind H.subtype (Rep.trivial k H k) ⟶ Rep.trivial k G k) = 1 := by
  let e1 := CategoryTheory.Linear.homCongr k (TauCeti.indTrivialIso k H)
    (Iso.refl (Rep.trivial k G k))
  let e2 := TauCeti.quotientHomEquivInvariants k H (Rep.trivial k G k)
  have htop : (Rep.res H.subtype (Rep.trivial k G k)).ρ.invariants = ⊤ := by
    ext x; simp [Representation.mem_invariants]
  let e3 : (Rep.res H.subtype (Rep.trivial k G k)).ρ.invariants ≃ₗ[k] k :=
    (LinearEquiv.ofEq _ ⊤ htop).trans Submodule.topEquiv
  rw [(e1.trans (e2.trans e3)).finrank_eq, Module.finrank_self]

private lemma coeff_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → MonoidAlgebra k α) (a : α) :
    (∑ i ∈ s, f i).coeff a = ∑ i ∈ s, (f i).coeff a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi]

/-- **Socle multiplicity one**: `dim_k Hom_{k[G]}(k, Ind_H^G k) = 1`. -/
theorem finrank_hom_trivial_ind_trivial (H : Subgroup G) :
    Module.finrank k (Rep.trivial k G k ⟶ Rep.ind H.subtype (Rep.trivial k H k)) = 1 := by
  classical
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let e1 := CategoryTheory.Linear.homCongr k (Iso.refl (Rep.trivial k G k))
    (TauCeti.indTrivialIso k H)
  let e2 := Rep.trivialHomEquivInvariants (Rep.ofMulAction k G (G ⧸ H))
  let s : MonoidAlgebra k (G ⧸ H) := ∑ q : G ⧸ H, MonoidAlgebra.single q (1 : k)
  have hs_coeff (x : G ⧸ H) : s.coeff x = 1 := by
    rw [coeff_finset_sum, Finset.sum_eq_single x
      (fun _ _ h ↦ by simp [MonoidAlgebra.coeff_single, h]) (by simp)]
    simp [MonoidAlgebra.coeff_single]
  have hs_inv : s ∈ (Rep.ofMulAction k G (G ⧸ H)).ρ.invariants := fun g ↦ by
    change Representation.ofMulAction k G (G ⧸ H) g s = s
    simp only [s, map_sum, Representation.ofMulAction_single]
    exact Fintype.sum_equiv (MulAction.toPerm g) _ _ fun _ ↦ rfl
  let q0 : G ⧸ H := QuotientGroup.mk 1
  have hvg (g : G) (w : MonoidAlgebra k (G ⧸ H)) :
      (Representation.ofMulAction k G (G ⧸ H) g w).coeff (QuotientGroup.mk g) = w.coeff q0 := by
    induction w using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single x r =>
      rw [Representation.ofMulAction_single, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single]
      have hgq0 : g • q0 = QuotientGroup.mk g := by
        change QuotientGroup.mk (g * 1) = QuotientGroup.mk g; rw [mul_one]
      have hiff : g • x = QuotientGroup.mk g ↔ x = q0 :=
        ⟨fun h ↦ by simpa using congrArg (g⁻¹ • ·) (h.trans hgq0.symm), fun h ↦ h ▸ hgq0⟩
      by_cases hx : x = q0
      · simp [hx, hgq0]
      · simp [hx, mt hiff.mp hx]
  have hcoeff (v : MonoidAlgebra k (G ⧸ H))
      (hv : v ∈ (Rep.ofMulAction k G (G ⧸ H)).ρ.invariants) : v = v.coeff q0 • s := by
    apply MonoidAlgebra.ext; ext q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hq : v.coeff (QuotientGroup.mk g) = v.coeff q0 := by
      rw [← congrArg (fun w ↦ w.coeff (QuotientGroup.mk g)) (hv g), hvg g v]
    rw [hq, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, hs_coeff, smul_eq_mul, mul_one]
  let e3 : (Rep.ofMulAction k G (G ⧸ H)).ρ.invariants ≃ₗ[k] k :=
    { toFun := fun v ↦ v.1.coeff q0
      invFun := fun r ↦ ⟨r • s, Submodule.smul_mem _ r hs_inv⟩
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp
      left_inv := fun v ↦ Subtype.ext (hcoeff v.1 v.2).symm
      right_inv := fun r ↦ by
        change (r • s).coeff q0 = r
        rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, hs_coeff, smul_eq_mul, mul_one] }
  rw [(e1.trans (e2.trans e3)).finrank_eq, Module.finrank_self]

omit [Finite G] in
private lemma module_finite_hom (X Y : Rep.{u} k G) [Module.Finite k X] [Module.Finite k Y] :
    Module.Finite k (X ⟶ Y) := by
  let incl : (X ⟶ Y) →ₗ[k] (X.V →ₗ[k] Y.V) :=
    { toFun := fun f ↦ f.hom.toLinearMap, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.of_injective incl fun _ _ h ↦ by ext x; exact LinearMap.congr_fun h x

private lemma hom_trivial_eq_zero_of_biprod_ind_trivial {H : Subgroup G} {M R : Rep.{u} k G}
    (e : Rep.ind H.subtype (Rep.trivial k H k) ≅ M ⊞ R)
    (hM : ∃ f : M ⟶ Rep.trivial k G k, f ≠ 0) :
    ∀ g : R ⟶ Rep.trivial k G k, g = 0 := by
  have _ := TauCeti.instFiniteIndTrivial k H
  have _ : Module.Finite k M :=
    Rep.module_finite_of_retract ⟨biprod.inl ≫ e.inv, e.hom ≫ biprod.fst, by simp⟩
  have _ : Module.Finite k R :=
    Rep.module_finite_of_retract ⟨biprod.inr ≫ e.inv, e.hom ≫ biprod.snd, by simp⟩
  have _ := module_finite_hom M (Rep.trivial k G k)
  have _ := module_finite_hom R (Rep.trivial k G k)
  let eHom := (CategoryTheory.Linear.homCongr k e (Iso.refl (Rep.trivial k G k))).trans
    (homBiprodLeftEquiv M R (Rep.trivial k G k))
  have hsum : Module.finrank k (M ⟶ Rep.trivial k G k) +
      Module.finrank k (R ⟶ Rep.trivial k G k) = 1 := by
    rw [← Module.finrank_prod, ← eHom.finrank_eq, finrank_hom_ind_trivial_trivial H]
  obtain ⟨f, hf⟩ := hM
  have hpos : 0 < Module.finrank k (M ⟶ Rep.trivial k G k) :=
    let _ : Nontrivial (M ⟶ Rep.trivial k G k) := ⟨⟨f, 0, hf⟩⟩; Module.finrank_pos
  have _ : Subsingleton (R ⟶ Rep.trivial k G k) := Module.finrank_zero_iff (R := k).mp (by omega)
  exact fun g ↦ Subsingleton.elim g 0

private lemma trivial_hom_eq_zero_of_biprod_ind_trivial {H : Subgroup G} {M R : Rep.{u} k G}
    (e : Rep.ind H.subtype (Rep.trivial k H k) ≅ M ⊞ R)
    (hM : ∃ f : Rep.trivial k G k ⟶ M, f ≠ 0) :
    ∀ g : Rep.trivial k G k ⟶ R, g = 0 := by
  have _ := TauCeti.instFiniteIndTrivial k H
  have _ : Module.Finite k M :=
    Rep.module_finite_of_retract ⟨biprod.inl ≫ e.inv, e.hom ≫ biprod.fst, by simp⟩
  have _ : Module.Finite k R :=
    Rep.module_finite_of_retract ⟨biprod.inr ≫ e.inv, e.hom ≫ biprod.snd, by simp⟩
  have _ := module_finite_hom (Rep.trivial k G k) M
  have _ := module_finite_hom (Rep.trivial k G k) R
  let eHom := (CategoryTheory.Linear.homCongr k (Iso.refl (Rep.trivial k G k)) e).trans
    (homBiprodRightEquiv (Rep.trivial k G k) M R)
  have hsum : Module.finrank k (Rep.trivial k G k ⟶ M) +
      Module.finrank k (Rep.trivial k G k ⟶ R) = 1 := by
    rw [← Module.finrank_prod, ← eHom.finrank_eq, finrank_hom_trivial_ind_trivial H]
  obtain ⟨f, hf⟩ := hM
  have hpos : 0 < Module.finrank k (Rep.trivial k G k ⟶ M) :=
    let _ : Nontrivial (Rep.trivial k G k ⟶ M) := ⟨⟨f, 0, hf⟩⟩; Module.finrank_pos
  have _ : Subsingleton (Rep.trivial k G k ⟶ R) := Module.finrank_zero_iff (R := k).mp (by omega)
  exact fun g ↦ Subsingleton.elim g 0

private noncomputable def isoBiprodCokernel {M X : Rep.{u} k G} (r : Retract M X) :
    X ≅ M ⊞ cokernel r.i :=
  let _ := r.instIsSplitMonoI
  biprod.uniqueUpToIso _ _
    (isBilimitBinaryBiconeOfIsSplitMonoOfCokernel (cokernelIsCokernel r.i))

omit [Finite G] in
private lemma iso_or_retract_right_of_biprod {X M₁ M₂ R : Rep.{u} k G}
    (h₁ : Indecomposable M₁) (h₂ : Indecomposable M₂) (e : X ≅ M₂ ⊞ R)
    (r₁ : Retract M₁ X) [Module.Finite k M₁] :
    Nonempty (M₁ ≅ M₂) ∨ Nonempty (Retract M₁ R) := by
  have _ : IsLocalRing (End M₁) := (Rep.indecomposable_iff_isLocalRing_end_of_field M₁).mp h₁
  let r := r₁.trans (Retract.ofIso e)
  let e₁ : End M₁ := End.of (r.i ≫ biprod.fst ≫ biprod.inl ≫ r.r)
  let e₂ : End M₁ := End.of (r.i ≫ biprod.snd ≫ biprod.inr ≫ r.r)
  have hsum : e₁ + e₂ = 1 := by
    apply End.ext
    change r.i ≫ biprod.fst ≫ biprod.inl ≫ r.r + r.i ≫ biprod.snd ≫ biprod.inr ≫ r.r = 𝟙 M₁
    have h1 : biprod.fst ≫ biprod.inl ≫ r.r + biprod.snd ≫ biprod.inr ≫ r.r = r.r := by
      simp only [← Category.assoc, ← Preadditive.add_comp, biprod.total, Category.id_comp]
    rw [← Preadditive.comp_add, h1, r.retract]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with hu₁ | hu₂
  · have _ : IsIso (r.i ≫ biprod.fst ≫ biprod.inl ≫ r.r) := (isUnit_iff_isIso _).mp hu₁
    refine Or.inl (Rep.nonempty_iso_of_retract_indecomposable h₁ h₂
      ⟨r.i ≫ biprod.fst, biprod.inl ≫ r.r ≫ inv (r.i ≫ biprod.fst ≫ biprod.inl ≫ r.r), ?_⟩)
    simpa only [Category.assoc] using IsIso.hom_inv_id (r.i ≫ biprod.fst ≫ biprod.inl ≫ r.r)
  · have _ : IsIso (r.i ≫ biprod.snd ≫ biprod.inr ≫ r.r) := (isUnit_iff_isIso _).mp hu₂
    refine Or.inr ⟨⟨r.i ≫ biprod.snd, biprod.inr ≫ r.r ≫ inv (r.i ≫ biprod.snd ≫ biprod.inr ≫ r.r),
      ?_⟩⟩
    simpa only [Category.assoc] using IsIso.hom_inv_id (r.i ≫ biprod.snd ≫ biprod.inr ≫ r.r)

/-- **Existence of Burry–Scott modules**: for every subgroup `H ≤ G`, there exists a
finite-dimensional Burry–Scott module `M : Rep.{u} k G` for `H`. -/
theorem exists_isScottModule (H : Subgroup G) :
    ∃ M : Rep.{u} k G, Module.Finite k M ∧ IsScottModule k G H M := by
  have _ := TauCeti.instFiniteIndTrivial k H
  obtain ⟨n, P, hP_ind, hP_fin, _, ⟨e⟩⟩ :=
    krullSchmidt_rep_existence (Rep.ind H.subtype (Rep.trivial k H k))
  let eHom := (CategoryTheory.Linear.homCongr k e (Iso.refl (Rep.trivial k G k))).trans
    (homBiproductLeftEquiv P (Rep.trivial k G k))
  have _ : ∀ i, Module.Finite k (P i ⟶ Rep.trivial k G k) := fun i ↦ by
    have _ := hP_fin i; exact module_finite_hom (P i) _
  have hsum : ∑ i : Fin n, Module.finrank k (P i ⟶ Rep.trivial k G k) = 1 := by
    rw [← Module.finrank_pi_fintype, ← eHom.finrank_eq, finrank_hom_ind_trivial_trivial H]
  have hex : ∃ i : Fin n, 0 < Module.finrank k (P i ⟶ Rep.trivial k G k) := by
    by_contra hall; push Not at hall
    have h0 : ∑ i : Fin n, Module.finrank k (P i ⟶ Rep.trivial k G k) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
    omega
  obtain ⟨i, hi⟩ := hex
  have _ : Nontrivial (P i ⟶ Rep.trivial k G k) := Module.nontrivial_of_finrank_pos hi
  obtain ⟨f, hf⟩ := exists_ne (0 : P i ⟶ Rep.trivial k G k)
  exact ⟨P i, hP_fin i, hP_ind i, ⟨⟨biproduct.ι P i ≫ e.inv, e.hom ≫ biproduct.π P i, by simp⟩⟩,
    f, hf⟩

/-- **Uniqueness of Burry–Scott modules**: any two Burry–Scott modules for the same subgroup
`H ≤ G` are isomorphic. -/
theorem IsScottModule.nonempty_iso {H : Subgroup G} {M₁ M₂ : Rep.{u} k G}
    (h₁ : IsScottModule k G H M₁) (h₂ : IsScottModule k G H M₂) : Nonempty (M₁ ≅ M₂) := by
  obtain ⟨r₁⟩ := h₁.nonempty_retract_ind_trivial; obtain ⟨r₂⟩ := h₂.nonempty_retract_ind_trivial
  have _ := h₁.module_finite; have _ := TauCeti.instFiniteIndTrivial k H
  let R : Rep.{u} k G := cokernel r₂.i
  let e₂ : Rep.ind H.subtype (Rep.trivial k H k) ≅ M₂ ⊞ R := isoBiprodCokernel r₂
  have _ : Module.Finite k R :=
    Rep.module_finite_of_retract ⟨biprod.inr ≫ e₂.inv, e₂.hom ≫ biprod.snd, by simp⟩
  rcases iso_or_retract_right_of_biprod h₁.indecomposable h₂.indecomposable e₂ r₁ with h | hR
  · exact h
  · obtain ⟨rR⟩ := hR; obtain ⟨f, hf⟩ := h₁.exists_hom_trivial_ne_zero
    have h0 := hom_trivial_eq_zero_of_biprod_ind_trivial e₂ h₂.exists_hom_trivial_ne_zero (rR.r ≫ f)
    exact absurd (by simpa [rR.retract] using congrArg (rR.i ≫ ·) h0) hf

private lemma nonempty_iso_of_socle_retract_ind_trivial {H : Subgroup G} {M₁ M₂ : Rep.{u} k G}
    (h₁_ind : Indecomposable M₁)
    (h₁_ret : Nonempty (Retract M₁ (Rep.ind H.subtype (Rep.trivial k H k))))
    (h₁_hom : ∃ g : Rep.trivial k G k ⟶ M₁, g ≠ 0) (h₂_ind : Indecomposable M₂)
    (h₂_ret : Nonempty (Retract M₂ (Rep.ind H.subtype (Rep.trivial k H k))))
    (h₂_hom : ∃ g : Rep.trivial k G k ⟶ M₂, g ≠ 0) : Nonempty (M₁ ≅ M₂) := by
  obtain ⟨r₁⟩ := h₁_ret; obtain ⟨r₂⟩ := h₂_ret
  have _ := TauCeti.instFiniteIndTrivial k H
  have _ : Module.Finite k M₁ := Rep.module_finite_of_retract r₁
  let R : Rep.{u} k G := cokernel r₂.i
  let e₂ : Rep.ind H.subtype (Rep.trivial k H k) ≅ M₂ ⊞ R := isoBiprodCokernel r₂
  have _ : Module.Finite k R :=
    Rep.module_finite_of_retract ⟨biprod.inr ≫ e₂.inv, e₂.hom ≫ biprod.snd, by simp⟩
  rcases iso_or_retract_right_of_biprod h₁_ind h₂_ind e₂ r₁ with h | hR
  · exact h
  · obtain ⟨rR⟩ := hR; obtain ⟨g, hg⟩ := h₁_hom
    have h0 := trivial_hom_eq_zero_of_biprod_ind_trivial e₂ h₂_hom (g ≫ rR.i)
    exact absurd (by simpa [rR.retract] using congrArg (· ≫ rR.r) h0) hg

end ScottModuleMultiplicity

section ScottModuleSylowAndVertex

variable {k G : Type u} [Field k] [Group G] [Finite G]

omit [Finite G] in
private noncomputable def resTrivialIso {H : Subgroup G} :
    Rep.res H.subtype (Rep.trivial k G k) ≅ Rep.trivial k H k :=
  Rep.mkIso (Representation.Equiv.mk (LinearEquiv.refl k k) fun _ ↦ rfl)

omit [Finite G] in
private noncomputable def indSubgroupOfTrivialIso {P H : Subgroup G} (hPH : P ≤ H) :
    Rep.ind H.subtype (Rep.ind (P.subgroupOf H).subtype (Rep.trivial k (P.subgroupOf H) k)) ≅
      Rep.ind P.subtype (Rep.trivial k P k) :=
  (TauCeti.Rep.indFunctorSubgroupOfIso (k := k) hPH).app (Rep.trivial k (P.subgroupOf H) k) ≪≫
    (Rep.indFunctor k P.subtype).mapIso
      (Rep.mkIso (Representation.Equiv.mk (LinearEquiv.refl k k) fun _ ↦ rfl))

private lemma nonempty_retract_ind_trivial_of_le_of_isUnit {P H : Subgroup G} (hPH : P ≤ H)
    (hu : IsUnit ((P.relIndex H : ℕ) : k)) :
    Nonempty (Retract (Rep.ind H.subtype (Rep.trivial k H k))
      (Rep.ind P.subtype (Rep.trivial k P k))) := by
  classical
  have hrel : Rep.IsRelProjective (P.subgroupOf H) (Rep.trivial k H k) :=
    isRelativelyProjective_iff.mp
      (isRelativelyProjective_of_isUnit_index (P.subgroupOf H) hu (Rep.trivial k H k))
  obtain ⟨σ, hσ⟩ :=
    (Rep.isRelProjective_iff (H := P.subgroupOf H) (M := Rep.trivial k H k)).mp hrel
  let rH : Retract (Rep.trivial k H k)
      (Rep.ind (P.subgroupOf H).subtype (Rep.trivial k (P.subgroupOf H) k)) :=
    (⟨σ, (Rep.indResAdjunction k (P.subgroupOf H).subtype).counit.app _, hσ⟩ :
      Retract (Rep.trivial k H k) _).trans
      (Retract.ofIso ((Rep.indFunctor k (P.subgroupOf H).subtype).mapIso
        (resTrivialIso (H := P.subgroupOf H))))
  exact ⟨(rH.map (Rep.indFunctor k H.subtype)).trans (Retract.ofIso (indSubgroupOfTrivialIso hPH))⟩

/-- **Sylow-type reduction for Burry–Scott modules**: if `P ≤ H` and `p ∤ [H : P]` over a field
of characteristic `p`, then `M` is a Burry–Scott module for `H` if and only if it is a
Burry–Scott module for `P`. -/
theorem isScottModule_iff_of_le_not_dvd_relIndex {p : ℕ} [CharP k p] {P H : Subgroup G}
    (hPH : P ≤ H) (hndvd : ¬ p ∣ P.relIndex H) {M : Rep.{u} k G} :
    IsScottModule k G H M ↔ IsScottModule k G P M := by
  have hu : IsUnit ((P.relIndex H : ℕ) : k) :=
    IsUnit.mk0 _ fun h0 ↦ hndvd ((CharP.cast_eq_zero_iff k p (P.relIndex H)).mp h0)
  obtain ⟨rInd⟩ := nonempty_retract_ind_trivial_of_le_of_isUnit (k := k) hPH hu
  have hfwd : ∀ {N : Rep.{u} k G}, IsScottModule k G H N → IsScottModule k G P N := by
    intro N hN; obtain ⟨rN⟩ := hN.nonempty_retract_ind_trivial
    exact ⟨hN.indecomposable, ⟨rN.trans rInd⟩, hN.exists_hom_trivial_ne_zero⟩
  refine ⟨hfwd, fun hMP ↦ ?_⟩
  obtain ⟨M₀, _, hM₀H⟩ := exists_isScottModule (k := k) H
  obtain ⟨e⟩ := (hfwd hM₀H).nonempty_iso hMP
  exact hM₀H.of_iso e

/-- **Sylow reduction**: `Scott(G, H) ≅ Scott(G, P)` for every Sylow `p`-subgroup `P` of `H`. -/
theorem isScottModule_iff_sylow {p : ℕ} [Fact p.Prime] [CharP k p] (H : Subgroup G)
    (S : Sylow p H) {M : Rep.{u} k G} :
    IsScottModule k G H M ↔ IsScottModule k G (S.toSubgroup.map H.subtype) M := by
  have hle : S.toSubgroup.map H.subtype ≤ H := Subgroup.map_subtype_le S.toSubgroup
  have hsub : (S.toSubgroup.map H.subtype).subgroupOf H = S.toSubgroup := by
    ext x; simp [Subgroup.mem_subgroupOf]
  have hndvd : ¬ p ∣ (S.toSubgroup.map H.subtype).relIndex H := by
    change ¬ p ∣ ((S.toSubgroup.map H.subtype).subgroupOf H).index; rw [hsub]; exact S.not_dvd_index
  exact isScottModule_iff_of_le_not_dvd_relIndex hle hndvd

/-- If `M` is a Burry–Scott module for `H`, then the trivial `k[H]`-module `Rep.trivial k H k`
is a retract of `Rep.res H.subtype M`. -/
theorem IsScottModule.nonempty_retract_res_trivial {H : Subgroup G} {M : Rep.{u} k G}
    (hM : IsScottModule k G H M) :
    Nonempty (Retract (Rep.trivial k H k) (Rep.res H.subtype M)) := by
  obtain ⟨rM⟩ := hM.nonempty_retract_ind_trivial
  let R : Rep.{u} k G := cokernel rM.i
  let eSplit : Rep.ind H.subtype (Rep.trivial k H k) ≅ M ⊞ R := isoBiprodCokernel rM
  have hR0 : ∀ g : R ⟶ Rep.trivial k G k, g = 0 :=
    hom_trivial_eq_zero_of_biprod_ind_trivial eSplit hM.exists_hom_trivial_ne_zero
  let eTrivRes : Rep.res H.subtype (Rep.trivial k G k) ≅ Rep.trivial k H k := resTrivialIso
  let adj := Rep.indResAdjunction k H.subtype
  let ε : Rep.ind H.subtype (Rep.trivial k H k) ⟶ Rep.trivial k G k :=
    (adj.homEquiv (Rep.trivial k H k) (Rep.trivial k G k)).symm eTrivRes.inv
  have hε_unit : adj.unit.app (Rep.trivial k H k) ≫ (Rep.resFunctor H.subtype).map ε =
      eTrivRes.inv := by
    have h1 := (adj.homEquiv (Rep.trivial k H k) (Rep.trivial k G k)).apply_symm_apply eTrivRes.inv
    rwa [adj.homEquiv_unit] at h1
  have hε_factor : ε = (eSplit.hom ≫ biprod.fst) ≫ (biprod.inl ≫ eSplit.inv ≫ ε) := by
    have hcomp : eSplit.inv ≫ ε = biprod.fst ≫ (biprod.inl ≫ eSplit.inv ≫ ε) :=
      biprod.hom_ext' _ _ (by simp) (by simp [hR0 (biprod.inr ≫ eSplit.inv ≫ ε)])
    calc
      ε = eSplit.hom ≫ (eSplit.inv ≫ ε) := by simp
      _ = eSplit.hom ≫ (biprod.fst ≫ biprod.inl ≫ eSplit.inv ≫ ε) := congrArg (eSplit.hom ≫ ·) hcomp
      _ = (eSplit.hom ≫ biprod.fst) ≫ (biprod.inl ≫ eSplit.inv ≫ ε) := by simp [Category.assoc]
  refine ⟨⟨adj.unit.app (Rep.trivial k H k) ≫
      (Rep.resFunctor H.subtype).map (eSplit.hom ≫ biprod.fst),
    (Rep.resFunctor H.subtype).map (biprod.inl ≫ eSplit.inv ≫ ε) ≫ eTrivRes.hom, ?_⟩⟩
  rw [Category.assoc, ← Category.assoc ((Rep.resFunctor H.subtype).map _),
    ← (Rep.resFunctor H.subtype).map_comp, ← hε_factor, ← Category.assoc, hε_unit,
    eTrivRes.inv_hom_id]

/-- **Vertex theorem for `p`-subgroups**: if `P ≤ G` is a `p`-subgroup in characteristic `p`, then
`P` is a vertex of the Burry–Scott module `Scott(G, P)`. -/
theorem IsScottModule.isVertexOf_of_isPGroup {p : ℕ} [Fact p.Prime] [CharP k p] {P : Subgroup G}
    (hP : IsPGroup p P) {M : Rep.{u} k G} (hM : IsScottModule k G P M) :
    IsVertexOf k G P M := by
  have _ : Module.Finite k M := hM.module_finite
  obtain ⟨rM⟩ := hM.nonempty_retract_ind_trivial
  have hM_relP : IsRelativelyProjective k G P M :=
    (isRelativelyProjective_ind P (Rep.trivial k P k)).of_retract rM
  obtain ⟨Q, hQP, hQvtx⟩ := exists_isVertexOf_le P hM.indecomposable hM_relP
  obtain ⟨rTrivRes⟩ := hM.nonempty_retract_res_trivial
  have _ : IsLocalRing (End (Rep.trivial k P k)) :=
    (Rep.indecomposable_iff_isLocalRing_end_of_field _).mp Rep.indecomposable_trivial
  obtain ⟨g, hTriv_rel⟩ :=
    hQvtx.isRelativelyProjective.exists_isRelativelyProjective_inf_conj_of_retract_res rTrivRes
  let Qg : Subgroup G := MulAut.conj g • Q
  let R : Subgroup P := (P ⊓ Qg).subgroupOf P
  have hndvd : ¬ p ∣ R.index := fun hdvd ↦ by
    have h1 := Rep.dvd_finrank_of_isRelProjective_of_dvd_index p
      (M := Rep.trivial k P k) (isRelativelyProjective_iff.mp hTriv_rel) hdvd
    rw [Module.finrank_self] at h1; exact (Fact.out : p.Prime).not_dvd_one h1
  have hR_index_one : R.index = 1 := by
    obtain ⟨n, hn⟩ := hP.exists_card_eq
    have hR_dvd : R.index ∣ p ^ n := hn ▸ Subgroup.index_dvd_card R
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hR_dvd
    cases m with
    | zero => simpa using hm
    | succ m' => exact absurd (hm ▸ dvd_pow_self p (Nat.succ_ne_zero m')) hndvd
  have hR_top : R = ⊤ := Subgroup.index_eq_one.mp hR_index_one
  have hP_le_conj : P ≤ Qg := fun x hxP ↦ by
    have hxR : (⟨x, hxP⟩ : P) ∈ R := hR_top.symm ▸ Subgroup.mem_top _
    exact (Subgroup.mem_subgroupOf.mp hxR).2
  have hcard_le : Nat.card P ≤ Nat.card Q := by
    have h1 : Nat.card P ≤ Nat.card Qg := Subgroup.card_le_of_le hP_le_conj
    have h2 : Nat.card Qg = Nat.card Q :=
      (Nat.card_congr (Subgroup.equivMapOfInjective Q (MulAut.conj g).toMonoidHom
        (MulAut.conj g).injective).toEquiv).symm
    omega
  exact (Subgroup.eq_of_le_of_card_ge hQP hcard_le) ▸ hQvtx

/-- **Vertex theorem for general subgroups**: for any `H ≤ G` and any Sylow `p`-subgroup `S` of
`H`, `S` (viewed as a subgroup of `G`) is a vertex of `Scott(G, H)`. -/
theorem IsScottModule.isVertexOf_sylow {p : ℕ} [Fact p.Prime] [CharP k p] {H : Subgroup G}
    (S : Sylow p H) {M : Rep.{u} k G} (hM : IsScottModule k G H M) :
    IsVertexOf k G (S.toSubgroup.map H.subtype) M :=
  ((isScottModule_iff_sylow H S).mp hM).isVertexOf_of_isPGroup (S.isPGroup.map H.subtype)

/-- The vertices of `Scott(G, H)` are precisely the `G`-conjugates of a Sylow `p`-subgroup of
`H`. -/
theorem IsScottModule.isVertexOf_iff_isConjugate_sylow {p : ℕ} [Fact p.Prime] [CharP k p]
    {H Q : Subgroup G} (S : Sylow p H) {M : Rep.{u} k G} (hM : IsScottModule k G H M) :
    IsVertexOf k G Q M ↔ Subgroup.IsConjugate (S.toSubgroup.map H.subtype) Q := by
  have _ : Module.Finite k M := hM.module_finite
  exact (hM.isVertexOf_sylow S).iff_isConjugate_of_field

end ScottModuleSylowAndVertex

section ScottModuleHeadSocleSelfDual

variable {k G : Type u} [Field k] [Group G] [Finite G]

private noncomputable def dualIndTrivialIso (H : Subgroup G) :
    (Rep.ind H.subtype (Rep.trivial k H k)).dual ≅ Rep.ind H.subtype (Rep.trivial k H k) :=
  Rep.dualIndIsoIndDual H (Rep.trivial k H k) ≪≫
    (Rep.indFunctor k H.subtype).mapIso (Rep.isSelfDual_trivial k H).some

omit [Finite G] in
private lemma dualMap_ne_zero {X Y : Rep.{u} k G} {f : X ⟶ Y} (hf : f ≠ 0) :
    Rep.dualMap f ≠ 0 := by
  intro h0; apply hf; ext x; by_contra hx
  let b := Module.Basis.ofVectorSpace k Y.V
  have hrepr : b.repr (f.hom x) ≠ 0 := fun h ↦ hx (b.repr.injective (by simpa using h))
  obtain ⟨i, hi⟩ : ∃ i, b.repr (f.hom x) i ≠ 0 := by
    by_contra h; push Not at h; exact hrepr (Finsupp.ext h)
  let φ : Module.Dual k Y.V := (Finsupp.lapply i).comp b.repr.toLinearMap
  have h1 : (Rep.dualMap f).hom φ x = 0 := by rw [h0]; rfl
  rw [Rep.dualMap_hom_apply] at h1
  exact hi h1

private lemma exists_hom_trivial_left_ne_zero_of_normal {N : Type u} [Group N] [Finite N]
    {P : Subgroup N} [P.Normal] {W : Rep.{u} k N} (hW : IsScottModule k N P W) :
    ∃ g : Rep.trivial k N k ⟶ W, g ≠ 0 := by
  classical
  let _ : Fintype (N ⧸ P) := Fintype.ofFinite (N ⧸ P)
  obtain ⟨rW⟩ := hW.nonempty_retract_ind_trivial
  let R : Rep.{u} k N := cokernel rW.i
  let eSplit : Rep.ind P.subtype (Rep.trivial k P k) ≅ W ⊞ R := isoBiprodCokernel rW
  have hR0 : ∀ g : R ⟶ Rep.trivial k N k, g = 0 :=
    hom_trivial_eq_zero_of_biprod_ind_trivial eSplit hW.exists_hom_trivial_ne_zero
  let X := Rep.ofMulAction k N (N ⧸ P)
  let ePerm : Rep.ind P.subtype (Rep.trivial k P k) ≅ X := TauCeti.indTrivialIso k P
  let πW : X ⟶ W := ePerm.inv ≫ eSplit.hom ≫ biprod.fst
  let ιW : W ⟶ X := biprod.inl ≫ eSplit.inv ≫ ePerm.hom
  let e : X ⟶ X := πW ≫ ιW
  let ε : X ⟶ Rep.trivial k N k :=
    (TauCeti.quotientHomEquivInvariants k P (Rep.trivial k N k)).symm ⟨(1 : k), fun _ ↦ rfl⟩
  have hε_single (q : N ⧸ P) (r : k) : ε.hom (MonoidAlgebra.single q r) = r := by
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
    simpa [ε] using TauCeti.quotientHomEquivInvariants_symm_apply_single k P (Rep.trivial k N k)
      ⟨(1 : k), fun _ ↦ rfl⟩ n r
  have heε : e ≫ ε = ε := by
    have hcomp : eSplit.inv ≫ ePerm.hom ≫ ε =
        biprod.fst ≫ biprod.inl ≫ eSplit.inv ≫ ePerm.hom ≫ ε :=
      biprod.hom_ext' _ _ (by simp) (by simp [hR0 (biprod.inr ≫ eSplit.inv ≫ ePerm.hom ≫ ε)])
    calc
      e ≫ ε = ePerm.inv ≫ eSplit.hom ≫ (biprod.fst ≫ biprod.inl ≫ eSplit.inv ≫ ePerm.hom ≫ ε) := by
        simp [e, πW, ιW, Category.assoc]
      _ = ePerm.inv ≫ eSplit.hom ≫ (eSplit.inv ≫ ePerm.hom ≫ ε) := by rw [← hcomp]
      _ = ε := by simp
  let c : N ⧸ P → k := fun q ↦ (e.hom (MonoidAlgebra.single (1 : N ⧸ P) 1)).coeff q
  have he1 : e.hom (MonoidAlgebra.single (1 : N ⧸ P) 1) =
      ∑ q : N ⧸ P, c q • MonoidAlgebra.single q (1 : k) := by
    apply MonoidAlgebra.ext; ext x
    rw [coeff_finset_sum, Finset.sum_eq_single x
      (fun _ _ h ↦ by simp [MonoidAlgebra.coeff_single, h]) (by simp)]
    simp [c, MonoidAlgebra.coeff_single]
  have hsum_c : ∑ q : N ⧸ P, c q = 1 := by
    have h1 : ε.hom (e.hom (MonoidAlgebra.single (1 : N ⧸ P) 1)) = 1 := by
      have := congrArg (fun u : X ⟶ Rep.trivial k N k ↦ u.hom (MonoidAlgebra.single (1 : N ⧸ P) 1))
        heε
      simpa [hε_single] using this
    rw [he1, map_sum] at h1; simpa [map_smul, hε_single] using h1
  let s : MonoidAlgebra k (N ⧸ P) := ∑ x : N ⧸ P, MonoidAlgebra.single x (1 : k)
  have hs_inv : s ∈ X.ρ.invariants := fun g ↦ by
    change Representation.ofMulAction k N (N ⧸ P) g s = s
    simp only [s, map_sum, Representation.ofMulAction_single]
    exact Fintype.sum_equiv (MulAction.toPerm g) _ _ fun _ ↦ rfl
  have hes : e.hom s = s := by
    have hterm (x : N ⧸ P) : e.hom (MonoidAlgebra.single x (1 : k)) =
        ∑ q : N ⧸ P, c q • MonoidAlgebra.single (x * q) (1 : k) := by
      obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective x
      have hact : X.ρ n (MonoidAlgebra.single (1 : N ⧸ P) 1) =
          MonoidAlgebra.single (QuotientGroup.mk n) 1 := by
        change Representation.ofMulAction k N (N ⧸ P) n (MonoidAlgebra.single (1 : N ⧸ P) 1) = _
        rw [Representation.ofMulAction_single]
        congr 1; change QuotientGroup.mk (n * 1) = QuotientGroup.mk n; rw [mul_one]
      have hint :=
        LinearMap.congr_fun (e.hom.isIntertwining' n) (MonoidAlgebra.single (1 : N ⧸ P) 1)
      change e.hom (X.ρ n (MonoidAlgebra.single (1 : N ⧸ P) 1)) =
        X.ρ n (e.hom (MonoidAlgebra.single (1 : N ⧸ P) 1)) at hint
      rw [← hact, hint, he1, map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_smul]
      change c q • Representation.ofMulAction k N (N ⧸ P) n (MonoidAlgebra.single q 1) = _
      rw [Representation.ofMulAction_single]; obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective q; rfl
    calc
      e.hom s = ∑ x : N ⧸ P, ∑ q : N ⧸ P, c q • MonoidAlgebra.single (x * q) (1 : k) := by
        simp only [s, map_sum]; exact Finset.sum_congr rfl fun x _ ↦ hterm x
      _ = ∑ q : N ⧸ P, c q • ∑ x : N ⧸ P, MonoidAlgebra.single (x * q) (1 : k) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ ↦ (Finset.smul_sum).symm
      _ = ∑ q : N ⧸ P, c q • s := Finset.sum_congr rfl fun q _ ↦ congrArg (c q • ·)
        (Fintype.sum_equiv (Equiv.mulRight q) _ _ fun _ ↦ rfl)
      _ = s := by rw [← Finset.sum_smul, hsum_c, one_smul]
  have hs_ne : s ≠ 0 := fun hs0 ↦ by
    have h1 : s.coeff (1 : N ⧸ P) = 1 := by
      rw [coeff_finset_sum, Finset.sum_eq_single (1 : N ⧸ P)
        (fun _ _ h ↦ by simp [MonoidAlgebra.coeff_single, h]) (by simp)]
      simp [MonoidAlgebra.coeff_single]
    rw [hs0] at h1; simp at h1
  refine ⟨(Rep.trivialHomEquivInvariants X).symm ⟨s, hs_inv⟩ ≫ πW, fun hg0 ↦ hs_ne ?_⟩
  have h1 : πW.hom s = 0 := by
    have := congrArg (fun u : Rep.trivial k N k ⟶ W ↦ u.hom (1 : k)) hg0
    change πW.hom (((Rep.trivialHomEquivInvariants X).symm ⟨s, hs_inv⟩).hom (1 : k)) = 0 at this
    rwa [Rep.trivialHomEquivInvariants_symm_apply_hom, one_smul] at this
  calc s = e.hom s := hes.symm
    _ = ιW.hom (πW.hom s) := rfl
    _ = 0 := by rw [h1, map_zero]

private lemma exists_hom_trivial_left_ne_zero_of_isPGroup {p : ℕ} [Fact p.Prime] [CharP k p]
    {P : Subgroup G} (hP : IsPGroup p P) {M : Rep.{u} k G} (hM : IsScottModule k G P M) :
    ∃ g : Rep.trivial k G k ⟶ M, g ≠ 0 := by
  classical
  let N : Subgroup G := Subgroup.normalizer (P : Set G)
  let PN : Subgroup N := P.subgroupOf N
  have _ : PN.Normal :=
    { conj_mem := fun x hx n ↦ by
        have := (Subgroup.mem_normalizer_iff.mp n.2 (x : G)).mp hx
        simpa [PN, Subgroup.mem_subgroupOf, mul_assoc] using this }
  have hPN_p : IsPGroup p PN :=
    hP.of_equiv (Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer).symm
  obtain ⟨W₀, hW₀_fin, hW₀⟩ := exists_isScottModule (k := k) PN
  have _ : Module.Finite k W₀ := hW₀_fin
  have hW₀_vtx : W₀.IsGreenVertex PN := isVertexOf_iff.mp (hW₀.isVertexOf_of_isPGroup hPN_p)
  obtain ⟨U₀, X₀, hU₀_fin, hX₀_fin, ⟨eIndW⟩, hCorr₀, hX₀_vtx⟩ :=
    Rep.exists_greenCorrespondent_ind (le_refl N) hW₀_vtx
  have _ : Module.Finite k U₀ := hU₀_fin; have _ : Module.Finite k X₀ := hX₀_fin
  obtain ⟨rW₀⟩ := hW₀.nonempty_retract_ind_trivial
  let rInd : Retract (Rep.ind N.subtype W₀) (Rep.ind P.subtype (Rep.trivial k P k)) :=
    (rW₀.map (Rep.indFunctor k N.subtype)).trans
      (Retract.ofIso (indSubgroupOfTrivialIso Subgroup.le_normalizer))
  have rU₀_ind : Retract U₀ (Rep.ind P.subtype (Rep.trivial k P k)) :=
    (⟨biprod.inl ≫ eIndW.inv, eIndW.hom ≫ biprod.fst, by simp⟩ : Retract U₀ _).trans rInd
  have rX₀_ind : Retract X₀ (Rep.ind P.subtype (Rep.trivial k P k)) :=
    (⟨biprod.inr ≫ eIndW.inv, eIndW.hom ≫ biprod.snd, by simp⟩ : Retract X₀ _).trans rInd
  have hX₀_head : ∀ f : X₀ ⟶ Rep.trivial k G k, f = 0 := by
    obtain ⟨n, L, hL_ind, hL_fin, _, ⟨eL⟩⟩ := krullSchmidt_rep_existence X₀
    intro f
    suffices h0 : ∀ i, biproduct.ι L i ≫ eL.inv ≫ f = 0 by
      have heq : eL.inv ≫ f = 0 := biproduct.hom_ext' _ _ fun i ↦ by simpa using h0 i
      simpa using congrArg (eL.hom ≫ ·) heq
    intro i; by_contra hfi
    have rLi_X₀ : Retract (L i) X₀ := ⟨biproduct.ι L i ≫ eL.inv, eL.hom ≫ biproduct.π L i, by simp⟩
    have hLi_scott : IsScottModule k G P (L i) :=
      ⟨hL_ind i, ⟨rLi_X₀.trans rX₀_ind⟩, biproduct.ι L i ≫ eL.inv ≫ f, hfi⟩
    have _ : Module.Finite k (L i) := hL_fin i
    obtain ⟨PL, hPL_vtx, _, hPL_lt⟩ := hX₀_vtx (L i) (hL_ind i) ⟨rLi_X₀⟩
    exact hPL_lt.ne ((hLi_scott.isVertexOf_of_isPGroup hP).isConjugate_of_field
      (isVertexOf_iff.mpr hPL_vtx)).card_eq.symm
  have hX₀_soc : ∀ g : Rep.trivial k G k ⟶ X₀, g = 0 := by
    obtain ⟨n, L, hL_ind, hL_fin, _, ⟨eL⟩⟩ := krullSchmidt_rep_existence X₀
    intro g
    suffices h0 : ∀ i, g ≫ eL.hom ≫ biproduct.π L i = 0 by
      have heq : g ≫ eL.hom = 0 := biproduct.hom_ext _ _ fun i ↦ by simpa using h0 i
      simpa using congrArg (· ≫ eL.inv) heq
    intro i; by_contra hgi
    have _ : Module.Finite k (L i) := hL_fin i
    have rLi_X₀ : Retract (L i) X₀ := ⟨biproduct.ι L i ≫ eL.inv, eL.hom ≫ biproduct.π L i, by simp⟩
    have rLi_ind : Retract (L i) (Rep.ind P.subtype (Rep.trivial k P k)) := rLi_X₀.trans rX₀_ind
    have rDual_ind : Retract (L i).dual (Rep.ind P.subtype (Rep.trivial k P k)) :=
      (⟨Rep.dualMap rLi_ind.r, Rep.dualMap rLi_ind.i,
        by rw [← Rep.dualMap_comp, rLi_ind.retract, Rep.dualMap_id]⟩ :
        Retract (L i).dual _).trans (Retract.ofIso (dualIndTrivialIso P))
    let eTrivDual := (Rep.isSelfDual_trivial k G).some
    have hDual_scott : IsScottModule k G P (L i).dual :=
      ⟨(indecomposable_dual_iff (L i)).mpr (hL_ind i), ⟨rDual_ind⟩,
        Rep.dualMap (g ≫ eL.hom ≫ biproduct.π L i) ≫ eTrivDual.hom, fun h0 ↦
          dualMap_ne_zero hgi (by simpa using congrArg (· ≫ eTrivDual.inv) h0)⟩
    have hLi_vtx : IsVertexOf k G P (L i) :=
      (isVertexOf_dual_iff (P := P) (M := L i)).mp (hDual_scott.isVertexOf_of_isPGroup hP)
    obtain ⟨PL, hPL_vtx, _, hPL_lt⟩ := hX₀_vtx (L i) (hL_ind i) ⟨rLi_X₀⟩
    exact hPL_lt.ne (hLi_vtx.isConjugate_of_field (isVertexOf_iff.mpr hPL_vtx)).card_eq.symm
  let eTrivRes : Rep.res N.subtype (Rep.trivial k G k) ≅ Rep.trivial k N k := resTrivialIso
  have hU₀_scott : IsScottModule k G P U₀ := by
    obtain ⟨f₀, hf₀⟩ := hW₀.exists_hom_trivial_ne_zero
    let adj := Rep.indResAdjunction k N.subtype
    let fInd : Rep.ind N.subtype W₀ ⟶ Rep.trivial k G k :=
      (adj.homEquiv W₀ (Rep.trivial k G k)).symm (f₀ ≫ eTrivRes.inv)
    have hfInd : fInd ≠ 0 := fun h0 ↦ hf₀ <| by
      have h1 := (adj.homEquiv W₀ (Rep.trivial k G k)).apply_symm_apply (f₀ ≫ eTrivRes.inv)
      change adj.homEquiv W₀ (Rep.trivial k G k) fInd = f₀ ≫ eTrivRes.inv at h1
      rw [h0, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero] at h1
      simpa using congrArg (· ≫ eTrivRes.hom) h1.symm
    refine ⟨hCorr₀.isGreenVertex_left.indecomposable, ⟨rU₀_ind⟩, biprod.inl ≫ eIndW.inv ≫ fInd,
      fun h0 ↦ hfInd ?_⟩
    have hbot : eIndW.inv ≫ fInd = 0 :=
      biprod.hom_ext' _ _ (by simpa using h0)
        (by simpa using hX₀_head (biprod.inr ≫ eIndW.inv ≫ fInd))
    simpa using congrArg (eIndW.hom ≫ ·) hbot
  obtain ⟨g₀, hg₀⟩ := exists_hom_trivial_left_ne_zero_of_normal hW₀
  let adjC := Rep.resCoindAdjunction k N.subtype
  let gCoind : Rep.trivial k G k ⟶ Rep.coind N.subtype W₀ :=
    adjC.homEquiv (Rep.trivial k G k) W₀ (eTrivRes.hom ≫ g₀)
  let gInd : Rep.trivial k G k ⟶ Rep.ind N.subtype W₀ := gCoind ≫ (Rep.indCoindIso W₀).inv
  have hgInd : gInd ≠ 0 := fun h0 ↦ hg₀ <| by
    have hgC : gCoind = 0 := by
      have h := congrArg (· ≫ (Rep.indCoindIso W₀).hom) h0
      simp only [gInd, Category.assoc, Iso.inv_hom_id, Category.comp_id, zero_comp] at h
      exact h
    have h1 := (adjC.homEquiv (Rep.trivial k G k) W₀).symm_apply_apply (eTrivRes.hom ≫ g₀)
    change (adjC.homEquiv (Rep.trivial k G k) W₀).symm gCoind = eTrivRes.hom ≫ g₀ at h1
    rw [hgC, Adjunction.homEquiv_counit, Functor.map_zero, zero_comp] at h1
    simpa using congrArg (eTrivRes.inv ≫ ·) h1.symm
  have hgU₀ : gInd ≫ eIndW.hom ≫ biprod.fst ≠ 0 := fun h0 ↦ hgInd <| by
    have htop : gInd ≫ eIndW.hom = 0 :=
      biprod.hom_ext _ _ (by simpa using h0)
        (by simpa using hX₀_soc (gInd ≫ eIndW.hom ≫ biprod.snd))
    simpa using congrArg (· ≫ eIndW.inv) htop
  obtain ⟨eU₀M⟩ := hU₀_scott.nonempty_iso hM
  exact ⟨gInd ≫ eIndW.hom ≫ biprod.fst ≫ eU₀M.hom, fun h0 ↦
    hgU₀ (by simpa [Category.assoc] using congrArg (· ≫ eU₀M.inv) h0)⟩

/-- **Head–socle characterization of Burry–Scott modules**: over a field `k` of prime
characteristic `p`, `M` is a Burry–Scott module for `H ≤ G` if and only if `M` is an
indecomposable retract of `Ind_H^G k` admitting a nonzero homomorphism from `Rep.trivial k G k`. -/
theorem isScottModule_iff_socle {p : ℕ} [Fact p.Prime] [CharP k p] {H : Subgroup G}
    {M : Rep.{u} k G} :
    IsScottModule k G H M ↔
      Indecomposable M ∧ Nonempty (Retract M (Rep.ind H.subtype (Rep.trivial k H k))) ∧
        ∃ g : Rep.trivial k G k ⟶ M, g ≠ 0 := by
  constructor
  · intro hM; obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow p H))
    exact ⟨hM.indecomposable, hM.nonempty_retract_ind_trivial,
      exists_hom_trivial_left_ne_zero_of_isPGroup (S.isPGroup.map H.subtype)
        ((isScottModule_iff_sylow H S).mp hM)⟩
  · rintro ⟨hM_ind, hM_ret, hM_soc⟩
    obtain ⟨M₀, _, hM₀⟩ := exists_isScottModule (k := k) H
    obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow p H))
    have hM₀_soc := exists_hom_trivial_left_ne_zero_of_isPGroup (S.isPGroup.map H.subtype)
      ((isScottModule_iff_sylow H S).mp hM₀)
    obtain ⟨e⟩ := nonempty_iso_of_socle_retract_ind_trivial hM_ind hM_ret hM_soc
      hM₀.indecomposable hM₀.nonempty_retract_ind_trivial hM₀_soc
    exact hM₀.of_iso e.symm

/-- Every Burry–Scott module over a field of prime characteristic is isomorphic to its dual. -/
theorem IsScottModule.nonempty_dual_iso {p : ℕ} [Fact p.Prime] [CharP k p] {H : Subgroup G}
    {M : Rep.{u} k G} (hM : IsScottModule k G H M) : Nonempty (M.dual ≅ M) := by
  have _ := hM.module_finite; obtain ⟨rM⟩ := hM.nonempty_retract_ind_trivial
  obtain ⟨f, hf⟩ := hM.exists_hom_trivial_ne_zero
  let eTrivDual := (Rep.isSelfDual_trivial k G).some
  have rDual : Retract M.dual (Rep.ind H.subtype (Rep.trivial k H k)) :=
    (⟨Rep.dualMap rM.r, Rep.dualMap rM.i,
      by rw [← Rep.dualMap_comp, rM.retract, Rep.dualMap_id]⟩ :
      Retract M.dual _).trans (Retract.ofIso (dualIndTrivialIso H))
  have hfDual : eTrivDual.inv ≫ Rep.dualMap f ≠ 0 := fun h0 ↦
    dualMap_ne_zero hf (by simpa using congrArg (eTrivDual.hom ≫ ·) h0)
  have hDual : IsScottModule k G H M.dual :=
    (isScottModule_iff_socle (p := p)).mpr
      ⟨(indecomposable_dual_iff M).mpr hM.indecomposable, ⟨rDual⟩, _, hfDual⟩
  exact hDual.nonempty_iso hM

/-- **Self-duality of Burry–Scott modules**: every Burry–Scott module is self-dual. -/
theorem IsScottModule.isSelfDual {p : ℕ} [Fact p.Prime] [CharP k p] {H : Subgroup G}
    {M : Rep.{u} k G} (hM : IsScottModule k G H M) : M.IsSelfDual :=
  (Rep.isSelfDual_iff M).mpr (hM.nonempty_dual_iso (p := p))

/-- Dualizing preserves and reflects the Burry–Scott module property for finite-dimensional
representations over a field of prime characteristic. -/
theorem isScottModule_dual_iff {p : ℕ} [Fact p.Prime] [CharP k p] {H : Subgroup G}
    {M : Rep.{u} k G} [Module.Finite k M] :
    IsScottModule k G H M.dual ↔ IsScottModule k G H M :=
  ⟨fun hD ↦ let ⟨e⟩ := hD.nonempty_dual_iso (p := p)
      hD.of_iso (e.symm ≪≫ (Rep.doubleDualIso M).symm),
   fun hM ↦ let ⟨e⟩ := hM.nonempty_dual_iso (p := p); hM.of_iso e.symm⟩

omit [Finite G] in
/-- The trivial representation is a Burry–Scott module for the whole group `⊤`. -/
theorem isScottModule_top : IsScottModule k G ⊤ (Rep.trivial k G k) := by
  refine ⟨Rep.indecomposable_trivial, ?_, 𝟙 _, fun h0 ↦ ?_⟩
  · exact ⟨Retract.ofIso ((TauCeti.indTrivialIso k (⊤ : Subgroup G) ≪≫
      TauCeti.quotientTopIsoTrivial k).symm)⟩
  · have := congrArg (fun u : Rep.trivial k G k ⟶ Rep.trivial k G k ↦ u.hom (1 : k)) h0
    simp at this

/-- If `p ∤ [G : H]`, then the trivial representation `Rep.trivial k G k` is the Burry–Scott
module for `H`. -/
theorem isScottModule_trivial_of_not_dvd_index {p : ℕ} [CharP k p] {H : Subgroup G}
    (hndvd : ¬ p ∣ H.index) : IsScottModule k G H (Rep.trivial k G k) :=
  (isScottModule_iff_of_le_not_dvd_relIndex (p := p) (P := H) (H := ⊤) le_top
    (by rwa [Subgroup.relIndex_top_right])).mp isScottModule_top

end ScottModuleHeadSocleSelfDual

/-! ### Section 3: Concrete Non-Vacuity and Sharpness Witnesses -/

section ScottModuleWitnesses

/-- Over `ZMod 2`, the 2-dimensional left regular representation of `C₂ = Multiplicative (ZMod 2)`
is the Burry–Scott module for the trivial subgroup `⊥`. -/
theorem isScottModule_bot_leftRegular_zmod_two :
    IsScottModule (ZMod 2) (Multiplicative (ZMod 2)) ⊥
      (Rep.leftRegular (ZMod 2) (Multiplicative (ZMod 2))) := by
  let C2 := Multiplicative (ZMod 2)
  let e : Rep.ind (⊥ : Subgroup C2).subtype (Rep.trivial (ZMod 2) (⊥ : Subgroup C2) (ZMod 2)) ≅
      Rep.leftRegular (ZMod 2) C2 :=
    TauCeti.indTrivialIso (ZMod 2) (⊥ : Subgroup C2) ≪≫ TauCeti.quotientBotIsoLeftRegular (ZMod 2)
  have hpos : 0 < Module.finrank (ZMod 2) (Rep.ind (⊥ : Subgroup C2).subtype
      (Rep.trivial (ZMod 2) (⊥ : Subgroup C2) (ZMod 2)) ⟶ Rep.trivial (ZMod 2) C2 (ZMod 2)) := by
    rw [finrank_hom_ind_trivial_trivial]; exact Nat.one_pos
  have _ : Nontrivial _ := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨f, hf⟩ := exists_ne (0 : Rep.ind (⊥ : Subgroup C2).subtype
    (Rep.trivial (ZMod 2) (⊥ : Subgroup C2) (ZMod 2)) ⟶ Rep.trivial (ZMod 2) C2 (ZMod 2))
  exact ⟨isVertexOf_bot_leftRegular_zmod_two.indecomposable, ⟨Retract.ofIso e.symm⟩,
    e.inv ≫ f, fun h0 ↦ hf (by simpa using congrArg (e.hom ≫ ·) h0)⟩

/-- Over `ZMod 2`, the trivial representation of `C₂` is **not** a Burry–Scott module for `⊥`. -/
theorem not_isScottModule_bot_trivial_zmod_two :
    ¬ IsScottModule (ZMod 2) (Multiplicative (ZMod 2)) ⊥
      (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)) := fun h ↦
  not_isVertexOf_bot_trivial_zmod_two (h.isVertexOf_of_isPGroup (p := 2) IsPGroup.of_bot)

/-- Over `ZMod 2`, the trivial representation of `C₂` is a Burry–Scott module for `⊤`. -/
theorem isScottModule_top_trivial_zmod_two :
    IsScottModule (ZMod 2) (Multiplicative (ZMod 2)) ⊤
      (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)) :=
  isScottModule_top

private lemma finrank_leftRegular_zmod_two :
    Module.finrank (ZMod 2) (Rep.leftRegular (ZMod 2) (Multiplicative (ZMod 2))) = 2 := by
  change Module.finrank (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) = 2
  rw [(MonoidAlgebra.coeffLinearEquiv (ZMod 2)).finrank_eq, Module.finrank_finsupp_self]
  decide

/-- Existence of a nontrivial (2-dimensional) Burry–Scott module over `ZMod 2`. -/
theorem exists_nontrivial_isScottModule :
    ∃ (H : Subgroup (Multiplicative (ZMod 2)))
      (M : Rep.{0} (ZMod 2) (Multiplicative (ZMod 2))),
      Module.finrank (ZMod 2) M = 2 ∧ IsScottModule (ZMod 2) (Multiplicative (ZMod 2)) H M :=
  ⟨⊥, Rep.leftRegular (ZMod 2) (Multiplicative (ZMod 2)),
    finrank_leftRegular_zmod_two, isScottModule_bot_leftRegular_zmod_two⟩

/-- Existence of a nontrivial (2-dimensional) trivial-source module over `ZMod 2`. -/
theorem exists_nontrivial_isTrivialSourceModule :
    ∃ M : Rep.{0} (ZMod 2) (Multiplicative (ZMod 2)),
      Module.finrank (ZMod 2) M = 2 ∧
        IsTrivialSourceModule (ZMod 2) (Multiplicative (ZMod 2)) M :=
  ⟨Rep.leftRegular (ZMod 2) (Multiplicative (ZMod 2)),
    finrank_leftRegular_zmod_two, isTrivialSourceModule_leftRegular⟩

end ScottModuleWitnesses

end ModularRep

end
