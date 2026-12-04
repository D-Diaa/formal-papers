module

public import PaperLib.CategoryTheory.Monoidal.ConnectedAlgebra
public import PaperLib.CategoryTheory.Monoidal.EndomorphismAlgebra
public import PaperLib.CategoryTheory.Monoidal.EtaleAlgebra.Basic
public import Mathlib.CategoryTheory.Monoidal.Center

import TauCeti.CategoryTheory.Monoidal.Center.Basic

/-!
# Separation Witnesses for Étale Algebras and Dyslectic Modules

Concrete `[Nontrivial]` separation witnesses illustrating the sharp distinctions between étale,
commutative, separable, and Frobenius algebra objects, as well as between dyslectic (local) and
non-dyslectic left modules in non-symmetric braided monoidal categories:

- **Finite-dimensional algebras over `ℚ` (`FGModuleCat ℚ`)**: `ℚ × ℚ` is étale
  (`PaperLib.FGModuleCat.isEtaleMonObj_prod`), `DualNumber ℚ` is commutative and Frobenius
  (`PaperLib.FGModuleCat.isFrobeniusMonObj_dualNumber`) but not étale
  (`PaperLib.FGModuleCat.not_isEtaleMonObj_dualNumber`), and the internal endomorphism algebra
  `(ℚ × ℚ) ⊗ (ℚ × ℚ)ᘁ` (`PaperLib.CategoryTheory.ExactPairing.endMonObj`) is separable and
  Frobenius but not commutative (`PaperLib.FGModuleCat.not_isCommMonObj_pivotalEnd_ratProd`) and
  hence not étale (`PaperLib.FGModuleCat.not_isEtaleMonObj_pivotalEnd_ratProd`).
- **Drinfeld center of `ℤ/2ℤ`-representations (`Center (FDRep ℚ (Multiplicative (ZMod 2)))`)**:
  lifting the commutative separable swap algebra `PaperLib.FDRep.swapAlgFDRep` via
  `Center.ofBraided` gives a nontrivial étale algebra `PaperLib.CategoryTheory.Center.swapCenterAlg`
  whose regular module is dyslectic
  (`PaperLib.CategoryTheory.Center.isLocalModObj_regular_swapCenterAlg`), while twisting the
  half-braiding by `Multiplicative.ofAdd 1` produces a nontrivial non-dyslectic left module
  (`PaperLib.CategoryTheory.Center.twistedSwapCenterMod`,
  `PaperLib.CategoryTheory.Center.not_isLocalModObj_twistedSwapCenterMod`).

## Main definitions

- `PaperLib.FGModuleCat.instIsCommMonObjOfCommAlgebra`,
  `PaperLib.FGModuleCat.dualNumberCounitLinear`, `PaperLib.FGModuleCat.dualNumberComulLinear`,
  `PaperLib.FGModuleCat.dualNumberComonObj`: commutative algebra and dual-number Frobenius
  comonoid structures in `FGModuleCat`.
- `PaperLib.FDRep.instIsCommMonObjSwapAlgFDRep`: commutativity of `PaperLib.FDRep.swapAlgFDRep`.
- `PaperLib.CategoryTheory.Center.instBraidedOfBraided`,
  `PaperLib.CategoryTheory.Center.actionRhoIso`, `PaperLib.CategoryTheory.Center.centralTwistObj`,
  `PaperLib.CategoryTheory.Center.centralTwistRegModObj`,
  `PaperLib.CategoryTheory.Center.swapCenterAlg`,
  `PaperLib.CategoryTheory.Center.twistedSwapCenterMod`: braided lift and central-twist module
  constructions in the Drinfeld center of `Action V H`.

## Main results

- `PaperLib.FGModuleCat.isEtaleMonObj_prod`, `PaperLib.FGModuleCat.isFrobeniusMonObj_dualNumber`,
  `PaperLib.FGModuleCat.not_isEtaleMonObj_dualNumber`,
  `PaperLib.FGModuleCat.not_isCommMonObj_pivotalEnd_ratProd`,
  `PaperLib.FGModuleCat.not_isEtaleMonObj_pivotalEnd_ratProd`: étale, Frobenius, and
  non-commutativity separation witnesses in `FGModuleCat ℚ`.
- `PaperLib.FDRep.isEtaleMonObj_swapAlgFDRep`: étaleness of `PaperLib.FDRep.swapAlgFDRep`.
- `PaperLib.CategoryTheory.Center.double_braiding_smul_centralTwistRegModObj_f`,
  `PaperLib.CategoryTheory.Center.isEtaleMonObj_swapCenterAlg`,
  `PaperLib.CategoryTheory.Center.isLocalModObj_regular_swapCenterAlg`,
  `PaperLib.CategoryTheory.Center.not_isLocalModObj_twistedSwapCenterMod`: dyslectic vs.
  non-dyslectic module separation witnesses in `Center (FDRep ℚ (Multiplicative (ZMod 2)))`.

## References

- P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, AMS (2015),
  ISBN 978-1-4704-3441-0.
- A. Davydov, M. Müger, D. Nikshych, V. Ostrik, *The Witt group of non-degenerate braided fusion
  categories*, J. Reine Angew. Math. (2012), DOI 10.1515/crelle.2012.014.
- B. Pareigis, *On Braiding and Dyslexia*, J. Algebra (1995), DOI 10.1006/jabr.1995.1019.
-/

public section

universe v u

section SeparationWitnesses

open _root_.CategoryTheory MonoidalCategory BraidedCategory Limits MonObj
open PaperLib.CategoryTheory (IsEtaleMonObj IsLocalModObj IsSeparableMonObj IsFrobeniusMonObj
  isFrobeniusMonObj_iff FrobeniusMonObj.left_def FrobeniusMonObj.right_def ExactPairing.endMonObj)
open scoped MonObj ComonObj ModObj TensorProduct Obj
open scoped PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction
open scoped PaperLib.CategoryTheory.Mod

namespace PaperLib.FGModuleCat

attribute [local instance] PaperLib.FGModuleCat.monObjOfAlgebra PaperLib.ModuleCat.monObjOfAlgebra

/-- Any commutative finite `R`-algebra `A` defines a commutative internal monoid object
`FGModuleCat.of R A` in `FGModuleCat R`. -/
scoped instance instIsCommMonObjOfCommAlgebra {R : Type u} [CommRing R] (A : Type u)
    [CommRing A] [Algebra R A] [Module.Finite R A] :
    IsCommMonObj (_root_.FGModuleCat.of R A) where
  mul_comm := by
    apply _root_.FGModuleCat.hom_ext; apply TensorProduct.ext
    apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
    exact _root_.mul_comm b a

/-- For any commutative ring `R`, `R × R` is an étale algebra object in `FGModuleCat R`. -/
theorem isEtaleMonObj_prod (R : Type u) [CommRing R] :
    IsEtaleMonObj (_root_.FGModuleCat.of R (R × R)) where
  toIsCommMonObj := inferInstance
  toIsSeparableMonObj := isSeparableMonObj_prod R

/-- Frobenius counit `a + bε ↦ b` on `DualNumber R`. -/
@[expose]
def dualNumberCounitLinear (R : Type u) [CommRing R] : DualNumber R →ₗ[R] R where
  toFun u := u.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating `dualNumberCounitLinear R` on `u` extracts its dual coordinate `u.snd`. -/
@[simp, grind =]
theorem dualNumberCounitLinear_apply {R : Type u} [CommRing R] (u : DualNumber R) :
    dualNumberCounitLinear R u = u.snd := rfl

/-- Frobenius comultiplication `1 ↦ 1 ⊗ ε + ε ⊗ 1`, `ε ↦ ε ⊗ ε` on `DualNumber R`. -/
@[expose]
def dualNumberComulLinear (R : Type u) [CommRing R] :
    DualNumber R →ₗ[R] DualNumber R ⊗[R] DualNumber R where
  toFun u :=
    u.fst • ((1 : DualNumber R) ⊗ₜ[R] DualNumber.eps + DualNumber.eps ⊗ₜ[R] (1 : DualNumber R)) +
      u.snd • (DualNumber.eps ⊗ₜ[R] DualNumber.eps)
  map_add' _ _ := by simp [add_smul]; abel
  map_smul' _ _ := by simp [mul_smul, smul_add]

/-- Value of `dualNumberComulLinear R` on `1 : DualNumber R`. -/
@[simp, grind =]
theorem dualNumberComulLinear_one (R : Type u) [CommRing R] :
    dualNumberComulLinear R 1 =
      (1 : DualNumber R) ⊗ₜ[R] DualNumber.eps + DualNumber.eps ⊗ₜ[R] (1 : DualNumber R) := by
  dsimp [dualNumberComulLinear]; simp

/-- Value of `dualNumberComulLinear R` on `DualNumber.eps`. -/
@[simp, grind =]
theorem dualNumberComulLinear_eps (R : Type u) [CommRing R] :
    dualNumberComulLinear R DualNumber.eps = DualNumber.eps ⊗ₜ[R] DualNumber.eps := by
  dsimp [dualNumberComulLinear]; simp

private lemma dualNumber_linearMap_ext {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    {f g : DualNumber R →ₗ[R] M} (h1 : f 1 = g 1) (he : f DualNumber.eps = g DualNumber.eps) :
    f = g := by
  ext u
  have hu : u = u.fst • (1 : DualNumber R) + u.snd • DualNumber.eps :=
    TrivSqZeroExt.ext (by simp) (by simp)
  rw [hu, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h1, he]

/-- Frobenius comonoid structure on `FGModuleCat.of R (DualNumber R)`. -/
@[expose, instance_reducible]
def dualNumberComonObj (R : Type u) [CommRing R] :
    ComonObj (_root_.FGModuleCat.of R (DualNumber R)) where
  counit := _root_.FGModuleCat.ofHom (dualNumberCounitLinear R)
  comul := _root_.FGModuleCat.ofHom (dualNumberComulLinear R)
  counit_comul := by
    apply _root_.FGModuleCat.hom_ext; apply dualNumber_linearMap_ext
    · change ((dualNumberCounitLinear R).rTensor _) (dualNumberComulLinear R 1) =
        (1 : R) ⊗ₜ[R] (1 : DualNumber R)
      rw [dualNumberComulLinear_one, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
      change (0 : R) ⊗ₜ[R] DualNumber.eps + (1 : R) ⊗ₜ[R] (1 : DualNumber R) = _
      rw [TensorProduct.zero_tmul, zero_add]
    · change ((dualNumberCounitLinear R).rTensor _) (dualNumberComulLinear R DualNumber.eps) =
        (1 : R) ⊗ₜ[R] DualNumber.eps
      rw [dualNumberComulLinear_eps, LinearMap.rTensor_tmul]; rfl
  comul_counit := by
    apply _root_.FGModuleCat.hom_ext; apply dualNumber_linearMap_ext
    · change ((dualNumberCounitLinear R).lTensor _) (dualNumberComulLinear R 1) =
        (1 : DualNumber R) ⊗ₜ[R] (1 : R)
      rw [dualNumberComulLinear_one, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
      change (1 : DualNumber R) ⊗ₜ[R] (1 : R) + DualNumber.eps ⊗ₜ[R] (0 : R) = _
      rw [TensorProduct.tmul_zero, add_zero]
    · change ((dualNumberCounitLinear R).lTensor _) (dualNumberComulLinear R DualNumber.eps) =
        DualNumber.eps ⊗ₜ[R] (1 : R)
      rw [dualNumberComulLinear_eps, LinearMap.lTensor_tmul]; rfl
  comul_assoc := by
    apply _root_.FGModuleCat.hom_ext; apply dualNumber_linearMap_ext
    · change ((dualNumberComulLinear R).lTensor _) (dualNumberComulLinear R 1) =
        (TensorProduct.assoc R _ _ _)
          (((dualNumberComulLinear R).rTensor _) (dualNumberComulLinear R 1))
      simp only [dualNumberComulLinear_one, dualNumberComulLinear_eps, map_add,
        LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.tmul_add,
        TensorProduct.add_tmul, TensorProduct.assoc_tmul]; abel
    · change ((dualNumberComulLinear R).lTensor _) (dualNumberComulLinear R DualNumber.eps) =
        (TensorProduct.assoc R _ _ _)
          (((dualNumberComulLinear R).rTensor _) (dualNumberComulLinear R DualNumber.eps))
      simp only [dualNumberComulLinear_eps, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
        TensorProduct.assoc_tmul]

/-- For any commutative ring `R`, `FGModuleCat.of R (DualNumber R)` is a Frobenius monoid object. -/
theorem isFrobeniusMonObj_dualNumber (R : Type u) [CommRing R] :
    @IsFrobeniusMonObj _ _ _ (_root_.FGModuleCat.of R (DualNumber R)) _
      (dualNumberComonObj R) := by
  let _ : ComonObj (_root_.FGModuleCat.of R (DualNumber R)) := dualNumberComonObj R
  rw [isFrobeniusMonObj_iff, FrobeniusMonObj.left_def, FrobeniusMonObj.right_def]
  let m : DualNumber R ⊗[R] DualNumber R →ₗ[R] DualNumber R :=
    (μ[_root_.FGModuleCat.of R (DualNumber R)]).hom.hom
  have hm (x y : DualNumber R) : m (x ⊗ₜ[R] y) = x * y := rfl
  have h11 : m ((1 : DualNumber R) ⊗ₜ[R] 1) = 1 := (hm _ _).trans (_root_.one_mul 1)
  have h1e : m ((1 : DualNumber R) ⊗ₜ[R] DualNumber.eps) = DualNumber.eps :=
    (hm _ _).trans (_root_.one_mul _)
  have he1 : m (DualNumber.eps ⊗ₜ[R] 1) = DualNumber.eps := (hm _ _).trans (_root_.mul_one _)
  have hee : m (DualNumber.eps ⊗ₜ[R] DualNumber.eps) = 0 := (hm _ _).trans DualNumber.eps_mul_eps
  apply _root_.FGModuleCat.hom_ext; apply TensorProduct.ext
  refine dualNumber_linearMap_ext (dualNumber_linearMap_ext ?_ ?_) (dualNumber_linearMap_ext ?_ ?_)
  · change (m.lTensor _) ((TensorProduct.assoc R _ _ _) (dualNumberComulLinear R 1 ⊗ₜ[R] 1)) =
      (m.rTensor _) ((TensorProduct.assoc R _ _ _).symm (1 ⊗ₜ[R] dualNumberComulLinear R 1))
    simp only [dualNumberComulLinear_one, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
      TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul, LinearMap.lTensor_tmul,
      LinearMap.rTensor_tmul, h11, h1e, he1, add_comm]
  · change (m.lTensor _)
        ((TensorProduct.assoc R _ _ _) (dualNumberComulLinear R 1 ⊗ₜ[R] DualNumber.eps)) =
      (m.rTensor _)
        ((TensorProduct.assoc R _ _ _).symm (1 ⊗ₜ[R] dualNumberComulLinear R DualNumber.eps))
    simp only [dualNumberComulLinear_one, dualNumberComulLinear_eps, TensorProduct.add_tmul,
      map_add, TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul, LinearMap.lTensor_tmul,
      LinearMap.rTensor_tmul, h1e, hee, TensorProduct.tmul_zero, zero_add]
  · change (m.lTensor _)
        ((TensorProduct.assoc R _ _ _) (dualNumberComulLinear R DualNumber.eps ⊗ₜ[R] 1)) =
      (m.rTensor _)
        ((TensorProduct.assoc R _ _ _).symm (DualNumber.eps ⊗ₜ[R] dualNumberComulLinear R 1))
    simp only [dualNumberComulLinear_one, dualNumberComulLinear_eps, TensorProduct.tmul_add,
      map_add, TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul, LinearMap.lTensor_tmul,
      LinearMap.rTensor_tmul, he1, hee, TensorProduct.zero_tmul, add_zero]
  · change (m.lTensor _) ((TensorProduct.assoc R _ _ _)
        (dualNumberComulLinear R DualNumber.eps ⊗ₜ[R] DualNumber.eps)) =
      (m.rTensor _) ((TensorProduct.assoc R _ _ _).symm
        (DualNumber.eps ⊗ₜ[R] dualNumberComulLinear R DualNumber.eps))
    simp only [dualNumberComulLinear_eps, TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul,
      LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, hee, TensorProduct.tmul_zero,
      TensorProduct.zero_tmul]

/-- Over any nontrivial commutative ring `R`, `FGModuleCat.of R (DualNumber R)` is commutative and
Frobenius, but not étale. -/
theorem not_isEtaleMonObj_dualNumber (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsEtaleMonObj (_root_.FGModuleCat.of R (DualNumber R)) :=
  fun h ↦ not_isSeparableMonObj_dualNumber R h.toIsSeparableMonObj

/-- In `FGModuleCat ℚ`, the separable Frobenius internal endomorphism algebra
`FGModuleCat.of ℚ (ℚ × ℚ) ⊗ (FGModuleCat.of ℚ (ℚ × ℚ))ᘁ`
(`PaperLib.CategoryTheory.ExactPairing.endMonObj`) is not commutative (`E₁₂ * E₂₁ = E₁₁ ≠ E₂₂`). -/
theorem not_isCommMonObj_pivotalEnd_ratProd :
    ¬ @IsCommMonObj (_root_.FGModuleCat ℚ) _ _ _
      (_root_.FGModuleCat.of ℚ (ℚ × ℚ) ⊗ (_root_.FGModuleCat.of ℚ (ℚ × ℚ))ᘁ)
      (ExactPairing.endMonObj (_root_.FGModuleCat.of ℚ (ℚ × ℚ))
        ((_root_.FGModuleCat.of ℚ (ℚ × ℚ))ᘁ)) := by
  intro hcomm
  let V : _root_.FGModuleCat ℚ := _root_.FGModuleCat.of ℚ (ℚ × ℚ)
  let e₁ : ℚ × ℚ := (1, 0)
  let e₂ : ℚ × ℚ := (0, 1)
  let f₁ : Module.Dual ℚ (ℚ × ℚ) := LinearMap.fst ℚ ℚ ℚ
  let f₂ : Module.Dual ℚ (ℚ × ℚ) := LinearMap.snd ℚ ℚ ℚ
  let E₁₂ : ↥(V ⊗ Vᘁ).obj := e₁ ⊗ₜ[ℚ] f₂
  let E₂₁ : ↥(V ⊗ Vᘁ).obj := e₂ ⊗ₜ[ℚ] f₁
  have heq := congrArg (fun k : (V ⊗ Vᘁ) ⊗ (V ⊗ Vᘁ) ⟶ V ⊗ Vᘁ ↦
      (LinearMap.rTensor (Module.Dual ℚ (ℚ × ℚ)) f₁) (k.hom.hom (E₁₂ ⊗ₜ[ℚ] E₂₁)))
    (@IsCommMonObj.mul_comm _ _ _ _ (V ⊗ Vᘁ) (ExactPairing.endMonObj V (Vᘁ)) hcomm)
  have hRHS : (ExactPairing.endMonObj V (Vᘁ)).mul.hom.hom (E₁₂ ⊗ₜ[ℚ] E₂₁) = e₁ ⊗ₜ[ℚ] f₁ := by
    change (TensorProduct.rid ℚ (ℚ × ℚ)).rTensor (Module.Dual ℚ (ℚ × ℚ))
      ((((contractLeft ℚ (ℚ × ℚ)).lTensor (ℚ × ℚ)).rTensor (Module.Dual ℚ (ℚ × ℚ)))
        (((TensorProduct.assoc ℚ (ℚ × ℚ) (Module.Dual ℚ (ℚ × ℚ)) (ℚ × ℚ)).rTensor
            (Module.Dual ℚ (ℚ × ℚ)))
          ((TensorProduct.assoc ℚ ((ℚ × ℚ) ⊗[ℚ] Module.Dual ℚ (ℚ × ℚ)) (ℚ × ℚ)
              (Module.Dual ℚ (ℚ × ℚ))).symm ((e₁ ⊗ₜ[ℚ] f₂) ⊗ₜ[ℚ] (e₂ ⊗ₜ[ℚ] f₁))))) = e₁ ⊗ₜ[ℚ] f₁
    simp [e₁, e₂, f₁, f₂]
  have hLHS :
      ((β_ (V ⊗ Vᘁ) (V ⊗ Vᘁ)).hom ≫ (ExactPairing.endMonObj V (Vᘁ)).mul).hom.hom
        (E₁₂ ⊗ₜ[ℚ] E₂₁) = e₂ ⊗ₜ[ℚ] f₂ := by
    have hβ : (β_ (V ⊗ Vᘁ) (V ⊗ Vᘁ)).hom.hom.hom (E₁₂ ⊗ₜ[ℚ] E₂₁) = E₂₁ ⊗ₜ[ℚ] E₁₂ := rfl
    rw [_root_.FGModuleCat.hom_hom_comp, LinearMap.comp_apply, hβ]
    change (TensorProduct.rid ℚ (ℚ × ℚ)).rTensor (Module.Dual ℚ (ℚ × ℚ))
      ((((contractLeft ℚ (ℚ × ℚ)).lTensor (ℚ × ℚ)).rTensor (Module.Dual ℚ (ℚ × ℚ)))
        (((TensorProduct.assoc ℚ (ℚ × ℚ) (Module.Dual ℚ (ℚ × ℚ)) (ℚ × ℚ)).rTensor
            (Module.Dual ℚ (ℚ × ℚ)))
          ((TensorProduct.assoc ℚ ((ℚ × ℚ) ⊗[ℚ] Module.Dual ℚ (ℚ × ℚ)) (ℚ × ℚ)
              (Module.Dual ℚ (ℚ × ℚ))).symm ((e₂ ⊗ₜ[ℚ] f₁) ⊗ₜ[ℚ] (e₁ ⊗ₜ[ℚ] f₂))))) = e₂ ⊗ₜ[ℚ] f₂
    simp [e₁, e₂, f₁, f₂]
  rw [hLHS, hRHS] at heq
  have heval := congrArg (fun w : ℚ ⊗[ℚ] Module.Dual ℚ (ℚ × ℚ) ↦
      (TensorProduct.lid ℚ (Module.Dual ℚ (ℚ × ℚ)) w) (1, 0)) heq
  simp only [LinearMap.rTensor_tmul, LinearMap.fst_apply, TensorProduct.lid_tmul, zero_smul,
    one_smul, LinearMap.zero_apply, e₁, e₂, f₁] at heval
  exact zero_ne_one heval

/-- In `FGModuleCat ℚ`, `FGModuleCat.of ℚ (ℚ × ℚ) ⊗ (FGModuleCat.of ℚ (ℚ × ℚ))ᘁ`
(`PaperLib.CategoryTheory.ExactPairing.endMonObj`) is separable and Frobenius
(`PaperLib.CategoryTheory.isSeparableMonObj_pivotalEnd_ratProd_fgModuleCat`,
`PaperLib.CategoryTheory.isFrobeniusMonObj_pivotalEnd_ratProd_fgModuleCat`), but not étale. -/
theorem not_isEtaleMonObj_pivotalEnd_ratProd :
    ¬ @IsEtaleMonObj (_root_.FGModuleCat ℚ) _ _ _
      (_root_.FGModuleCat.of ℚ (ℚ × ℚ) ⊗ (_root_.FGModuleCat.of ℚ (ℚ × ℚ))ᘁ)
      (ExactPairing.endMonObj (_root_.FGModuleCat.of ℚ (ℚ × ℚ))
        ((_root_.FGModuleCat.of ℚ (ℚ × ℚ))ᘁ)) :=
  fun h ↦ not_isCommMonObj_pivotalEnd_ratProd h.toIsCommMonObj

end PaperLib.FGModuleCat

namespace PaperLib.FDRep

/-- The coordinate-swap algebra `PaperLib.FDRep.swapAlgFDRep` is commutative in
`FDRep ℚ (Multiplicative (ZMod 2))`. -/
instance instIsCommMonObjSwapAlgFDRep : IsCommMonObj swapAlgFDRep where
  mul_comm := by
    apply Action.hom_ext; apply _root_.FGModuleCat.hom_ext; apply TensorProduct.ext
    apply LinearMap.ext; rintro ⟨a₁, b₁⟩; apply LinearMap.ext; rintro ⟨a₂, b₂⟩
    change (a₂ * a₁, b₂ * b₁) = (a₁ * a₂, b₁ * b₂)
    simp [_root_.mul_comm]

/-- `PaperLib.FDRep.swapAlgFDRep` is an étale algebra object in
`FDRep ℚ (Multiplicative (ZMod 2))`. -/
theorem isEtaleMonObj_swapAlgFDRep : IsEtaleMonObj swapAlgFDRep where
  toIsCommMonObj := inferInstance
  toIsSeparableMonObj := isSeparableMonObj_swapAlgFDRep

end PaperLib.FDRep

namespace PaperLib.CategoryTheory.Center

section CentralTwist

/-- The canonical lift `Center.ofBraided C : C ⥤ Center C` is braided strong monoidal. -/
noncomputable scoped instance instBraidedOfBraided {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] : (_root_.CategoryTheory.Center.ofBraided C).Braided where
  braided X Y := by
    apply _root_.CategoryTheory.Center.ext
    change (𝟙 _ ≫ (β_ X Y).hom) = (β_ X Y).hom ≫ 𝟙 _; simp

/-- Equivariant automorphism of `W : Action V H` given by a central element `g : H`. -/
@[expose]
def actionRhoIso {V : Type*} [Category* V] {H : Type*} [Group H] (W : Action V H) (g : H)
    (hg : ∀ h : H, g * h = h * g) : W ≅ W :=
  Action.mkIso
    { hom := (Action.ρ W g).asHom
      inv := (Action.ρ W g⁻¹).asHom
      hom_inv_id := by
        rw [← End.mul_asHom, ← (Action.ρ W).map_mul, inv_mul_cancel, (Action.ρ W).map_one,
          End.one_asHom]
      inv_hom_id := by
        rw [← End.mul_asHom, ← (Action.ρ W).map_mul, mul_inv_cancel, (Action.ρ W).map_one,
          End.one_asHom] }
    (fun h ↦ by
      dsimp
      rw [← End.mul_asHom, ← End.mul_asHom, ← (Action.ρ W).map_mul, ← (Action.ρ W).map_mul, hg h])

/-- Underlying morphism of `actionRhoIso`. -/
@[simp, grind =]
theorem actionRhoIso_hom_hom {V : Type*} [Category* V] {H : Type*} [Group H] (W : Action V H)
    (g : H) (hg : ∀ h : H, g * h = h * g) :
    (actionRhoIso W g hg).hom.hom = (Action.ρ W g).asHom := rfl

/-- Underlying inverse morphism of `actionRhoIso`. -/
@[simp, grind =]
theorem actionRhoIso_inv_hom {V : Type*} [Category* V] {H : Type*} [Group H] (W : Action V H)
    (g : H) (hg : ∀ h : H, g * h = h * g) :
    (actionRhoIso W g hg).inv.hom = (Action.ρ W g⁻¹).asHom := rfl

/-- Given `X : Action V H` in a braided category `V` and a central element `g : H`, twisting the
braiding by the `g`-action on the second factor defines an object of `Center (Action V H)`. -/
@[expose]
def centralTwistObj {V : Type*} [Category* V] [MonoidalCategory V] [BraidedCategory V]
    {H : Type*} [Group H] (X : Action V H) (g : H) (hg : ∀ h : H, g * h = h * g) :
    _root_.CategoryTheory.Center (Action V H) :=
  ⟨X,
    { β W := whiskerLeftIso X (actionRhoIso W g hg) ≪≫ β_ X W
      monoidal U U' := by
        apply Action.Hom.ext
        simp only [Iso.trans_hom, whiskerLeftIso_hom, Action.comp_hom, Action.whiskerLeft_hom,
          Action.whiskerRight_hom, Action.associator_hom_hom, Action.associator_inv_hom,
          Action.β_hom_hom, actionRhoIso_hom_hom]
        have hρ : (Action.ρ (U ⊗ U') g).asHom = (Action.ρ U g).asHom ⊗ₘ (Action.ρ U' g).asHom := rfl
        rw [hρ, MonoidalCategory.tensorHom_def, whiskerLeft_comp_assoc]
        change (X.V ◁ (Action.ρ U g).asHom ▷ U'.V) ≫ X.V ◁ U.V ◁ (Action.ρ U' g).asHom ≫
            (β_ X.V (U.V ⊗ U'.V)).hom = _
        rw [braiding_tensor_right_hom, comp_whiskerRight_assoc, whiskerLeft_comp_assoc,
          associator_inv_naturality_right_assoc, whisker_exchange_assoc,
          associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
          braiding_naturality_right, whiskerLeft_comp_assoc,
          associator_inv_naturality_middle_assoc]
      naturality {U U'} f := by
        apply Action.Hom.ext
        simp only [Iso.trans_hom, whiskerLeftIso_hom, Action.comp_hom, Action.whiskerLeft_hom,
          Action.whiskerRight_hom, Action.β_hom_hom, actionRhoIso_hom_hom]
        rw [← whiskerLeft_comp_assoc, ← f.comm g, whiskerLeft_comp_assoc,
          Category.assoc, braiding_naturality_right] }⟩

/-- Multiplication `μ[X]` endows `centralTwistObj X g hg` with a left module structure over
`(Center.ofBraided (Action V H)).obj X` in `Center (Action V H)`. -/
@[expose, instance_reducible]
noncomputable def centralTwistRegModObj {V : Type*} [Category* V] [MonoidalCategory V]
    [BraidedCategory V] {H : Type*} [Group H] (X : Action V H) [MonObj X]
    (g : H) (hg : ∀ h : H, g * h = h * g) :
    ModObj ((_root_.CategoryTheory.Center.ofBraided (Action V H)).obj X)
      (centralTwistObj X g hg) where
  smul :=
    { f := (show (((_root_.CategoryTheory.Center.ofBraided (Action V H)).obj X) ⊗
            centralTwistObj X g hg).1 ⟶ (centralTwistObj X g hg).1 from μ[X])
      comm U := by
        change μ[X] ▷ U ≫ (X ◁ (actionRhoIso U g hg).hom ≫ (β_ X U).hom) =
          ((α_ X X U).hom ≫ X ◁ (X ◁ (actionRhoIso U g hg).hom ≫ (β_ X U).hom) ≫
            (α_ X U X).inv ≫ (β_ X U).hom ▷ X ≫ (α_ U X X).hom) ≫ U ◁ μ[X]
        rw [whiskerLeft_comp]
        simp only [Category.assoc]
        rw [← whisker_exchange_assoc, ← associator_naturality_right_assoc,
          ← braiding_tensor_left_hom_assoc, braiding_naturality_left] }
  one_smul := by
    apply _root_.CategoryTheory.Center.ext; change (𝟙 _ ≫ η[X]) ▷ X ≫ μ[X] = (λ_ X).hom
    rw [Category.id_comp, MonObj.one_mul]
  mul_smul := by
    apply _root_.CategoryTheory.Center.ext
    change (𝟙 _ ≫ μ[X]) ▷ X ≫ μ[X] = (α_ X X X).hom ≫ X ◁ μ[X] ≫ μ[X]
    rw [Category.id_comp, MonObj.mul_assoc]

/-- When `V` is symmetric, the double braiding of `(Center.ofBraided (Action V H)).obj X` with
`centralTwistObj X g hg` followed by scalar multiplication acts on the first factor by `g`. -/
theorem double_braiding_smul_centralTwistRegModObj_f {V : Type*} [Category* V]
    [MonoidalCategory V] [SymmetricCategory V]
    {H : Type*} [Group H] (X : Action V H) [MonObj X] (g : H) (hg : ∀ h : H, g * h = h * g) :
    ((β_ ((_root_.CategoryTheory.Center.ofBraided (Action V H)).obj X)
        (centralTwistObj X g hg)).hom ≫
      (β_ (centralTwistObj X g hg)
        ((_root_.CategoryTheory.Center.ofBraided (Action V H)).obj X)).hom ≫
      (centralTwistRegModObj X g hg).smul).f =
      (show (((_root_.CategoryTheory.Center.ofBraided (Action V H)).obj X) ⊗
          centralTwistObj X g hg).1 ⟶ (centralTwistObj X g hg).1 from
        (actionRhoIso X g hg).hom ▷ X ≫ μ[X]) := by
  rw [_root_.CategoryTheory.Center.comp_f, _root_.CategoryTheory.Center.comp_f,
    _root_.CategoryTheory.Center.braiding_hom_f', _root_.CategoryTheory.Center.braiding_hom_f']
  change (β_ X X).hom ≫ (X ◁ (actionRhoIso X g hg).hom ≫ (β_ X X).hom) ≫ μ[X] =
    (actionRhoIso X g hg).hom ▷ X ≫ μ[X]
  have hnat := braiding_naturality_right X (actionRhoIso X g hg).hom
  rw [← Category.assoc, ← Category.assoc, Category.assoc _ (X ◁ _), hnat,
    ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

end CentralTwist

section ZModTwoCenterWitness

open scoped PaperLib.CategoryTheory.Center

/-- Swap algebra `PaperLib.FDRep.swapAlgFDRep` lifted to
`Center (FDRep ℚ (Multiplicative (ZMod 2)))` via `Center.ofBraided`. -/
noncomputable abbrev swapCenterAlg :
    _root_.CategoryTheory.Center (_root_.FDRep ℚ (Multiplicative (ZMod 2))) :=
  (_root_.CategoryTheory.Center.ofBraided
    (_root_.FDRep ℚ (Multiplicative (ZMod 2)))).obj PaperLib.FDRep.swapAlgFDRep

/-- `swapCenterAlg` has a nontrivial underlying `ℚ`-vector space. -/
instance nontrivial_swapCenterAlg :
    Nontrivial ↥((_root_.CategoryTheory.Center.forget _).obj swapCenterAlg) :=
  inferInstanceAs (Nontrivial (ℚ × ℚ))

/-- `swapCenterAlg` is an étale algebra object in `Center (FDRep ℚ (Multiplicative (ZMod 2)))`. -/
theorem isEtaleMonObj_swapCenterAlg : IsEtaleMonObj swapCenterAlg :=
  have : IsEtaleMonObj PaperLib.FDRep.swapAlgFDRep := PaperLib.FDRep.isEtaleMonObj_swapAlgFDRep
  IsEtaleMonObj.map
    (_root_.CategoryTheory.Center.ofBraided (_root_.FDRep ℚ (Multiplicative (ZMod 2))))
    PaperLib.FDRep.swapAlgFDRep

/-- Positive dyslectic witness in `Center (FDRep ℚ (Multiplicative (ZMod 2)))`: the regular module
over `swapCenterAlg` is dyslectic. -/
theorem isLocalModObj_regular_swapCenterAlg :
    IsLocalModObj swapCenterAlg (_root_.CategoryTheory.Mod.regular swapCenterAlg).X :=
  ⟨by
    change (β_ swapCenterAlg swapCenterAlg).hom ≫
      (β_ swapCenterAlg swapCenterAlg).hom ≫ μ[swapCenterAlg] = μ[swapCenterAlg]
    rw [IsCommMonObj.mul_comm, IsCommMonObj.mul_comm]⟩

/-- The left `swapCenterAlg`-module in `Center (FDRep ℚ (Multiplicative (ZMod 2)))` obtained by
twisting the half-braiding of `PaperLib.FDRep.swapAlgFDRep` by `Multiplicative.ofAdd 1`. -/
@[expose]
noncomputable def twistedSwapCenterMod :
    _root_.CategoryTheory.Mod
      (_root_.CategoryTheory.Center (_root_.FDRep ℚ (Multiplicative (ZMod 2)))) swapCenterAlg where
  X := centralTwistObj PaperLib.FDRep.swapAlgFDRep (Multiplicative.ofAdd 1)
    (fun h ↦ CommMonoid.mul_comm _ h)
  mod := centralTwistRegModObj PaperLib.FDRep.swapAlgFDRep (Multiplicative.ofAdd 1)
    (fun h ↦ CommMonoid.mul_comm _ h)

/-- `twistedSwapCenterMod` has a nontrivial underlying `ℚ`-vector space. -/
instance nontrivial_twistedSwapCenterMod :
    Nontrivial ↥((_root_.CategoryTheory.Center.forget _).obj twistedSwapCenterMod.X) :=
  inferInstanceAs (Nontrivial (ℚ × ℚ))

/-- Negative dyslectic witness in `Center (FDRep ℚ (Multiplicative (ZMod 2)))`:
`twistedSwapCenterMod` is a nontrivial left `swapCenterAlg`-module that is not dyslectic. -/
theorem not_isLocalModObj_twistedSwapCenterMod :
    ¬ IsLocalModObj swapCenterAlg twistedSwapCenterMod.X := by
  intro hloc
  let hcomm : ∀ h : Multiplicative (ZMod 2),
      Multiplicative.ofAdd 1 * h = h * Multiplicative.ofAdd 1 := fun h ↦ CommMonoid.mul_comm _ h
  let M : _root_.CategoryTheory.Center (_root_.FDRep ℚ (Multiplicative (ZMod 2))) :=
    centralTwistObj PaperLib.FDRep.swapAlgFDRep (Multiplicative.ofAdd 1) hcomm
  let _ : ModObj swapCenterAlg M :=
    centralTwistRegModObj PaperLib.FDRep.swapAlgFDRep (Multiplicative.ofAdd 1) hcomm
  have hlocM : IsLocalModObj swapCenterAlg M := hloc
  have hdbl := congrArg (fun k : swapCenterAlg ⊗ M ⟶ M ↦
      k.f.hom.hom.hom (((1 : ℚ), (0 : ℚ)) ⊗ₜ[ℚ] ((1 : ℚ), (0 : ℚ))))
    hlocM.double_braiding_smul
  have hLHS_hom := double_braiding_smul_centralTwistRegModObj_f PaperLib.FDRep.swapAlgFDRep
    (Multiplicative.ofAdd 1) hcomm
  have hL :
      ((β_ swapCenterAlg M).hom ≫ (β_ M swapCenterAlg).hom ≫ γ[swapCenterAlg, M]).f.hom.hom.hom
        (((1 : ℚ), (0 : ℚ)) ⊗ₜ[ℚ] ((1 : ℚ), (0 : ℚ))) = ((0 : ℚ), (0 : ℚ)) := by
    have hf : ((β_ swapCenterAlg M).hom ≫ (β_ M swapCenterAlg).hom ≫ γ[swapCenterAlg, M]).f =
        (show (swapCenterAlg ⊗ M).1 ⟶ M.1 from
          (actionRhoIso PaperLib.FDRep.swapAlgFDRep (Multiplicative.ofAdd 1) hcomm).hom ▷
            PaperLib.FDRep.swapAlgFDRep ≫ μ[PaperLib.FDRep.swapAlgFDRep]) := hLHS_hom
    rw [hf]
    change PaperLib.FDRep.swapRep (Multiplicative.ofAdd (1 : ZMod 2)) (1, 0) * (1, 0) = (0, 0)
    change ((0 : ℚ), (1 : ℚ)) * ((1 : ℚ), (0 : ℚ)) = ((0 : ℚ), (0 : ℚ))
    ext <;> simp
  have hR :
      (γ[swapCenterAlg, M]).f.hom.hom.hom
        (((1 : ℚ), (0 : ℚ)) ⊗ₜ[ℚ] ((1 : ℚ), (0 : ℚ))) = ((1 : ℚ), (0 : ℚ)) := by
    change ((1 : ℚ), (0 : ℚ)) * ((1 : ℚ), (0 : ℚ)) = ((1 : ℚ), (0 : ℚ))
    ext <;> simp
  rw [hL, hR] at hdbl
  exact zero_ne_one (congrArg _root_.Prod.fst hdbl)

end ZModTwoCenterWitness

end PaperLib.CategoryTheory.Center

end SeparationWitnesses
