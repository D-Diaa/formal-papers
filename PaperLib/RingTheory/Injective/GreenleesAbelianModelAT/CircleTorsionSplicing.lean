module

public import PaperLib.RingTheory.Injective.GreenleesAbelianModelAT.CircleTorsionInjectives
public import PaperLib.RingTheory.Injective.GreenleesAbelianModelAT.EulerSplicedCategory
public import PaperLib.CategoryTheory.Abelian.GlobalDimension
import PaperLib.RingTheory.Injective.GreenleesAbelianModelAT.CircleTorsionResolutions
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.Injective.Dimension
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.Module
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Rank-`1` Circle Torsion-Splicing Sphere `Ext¹` Calculation and Global Dimension `1`

This module proves the general sphere `Ext⁰` and `Ext¹` identifications for
`EulerSplicedModule R S`, constructs length-`1` injective resolutions in `CircleGreenleesModule`
using componentwise injective envelopes over `ℚ[c_n]`, and proves
`globalHomologicalDim CircleGreenleesModule = 1` with `Ext⁰(S⁰, S⁰) ≃+ ℚ`,
`Ext¹(S⁰, S⁰) ≃+ t_ℱ / 𝒪_ℱ` (nontrivial), and `Ext^s = 0` for `s ≥ 2`.

Both `EulerSplicedModule` and `CircleGreenleesModule` model the ungraded algebraic categories
(so `Ext¹(S⁰, S⁰) ≃+ t_ℱ / 𝒪_ℱ` realizes the total graded `Ext¹`). All results are proved
unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.eulerSplicedSphereEndEquiv`: canonical additive
  equivalence `(S⁰ ⟶ S⁰) ≃+ ℚ` whenever `R → S⁻¹ R` is injective.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.eulerSplicedSphereExt1Equiv`: canonical
  additive
  equivalence `Ext¹(S⁰, S⁰) ≃+ S⁻¹ R / R` whenever `R → S⁻¹ R` is injective.

## Main results

- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.greenleesRankOne_circleTorsionSplicing_ext1`:
  in `CircleGreenleesModule`, `globalHomologicalDim = 1`, `inj.dim(S⁰) = 1`,
  `Ext⁰(S⁰, S⁰) ≃+ ℚ`, `Ext¹(S⁰, S⁰) ≃+ t_ℱ / 𝒪_ℱ` (nontrivial, realizing the total graded
  `Ext¹`), and `Ext^s = 0` for `s ≥ 2`.

## References

- J. P. C. Greenlees, *Rational `S¹`-equivariant stable homotopy theory*, Mem. Amer. Math. Soc.
  138 (1999), no. 661.
-/

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory

namespace PaperLib.AlgebraicTopology.GreenleesRationalTorus

open scoped TensorProduct

universe u

public section

/-! ### Section 1: Sphere `Ext⁰` and `Ext¹` Equivalences for Euler-Spliced Categories -/

/-- Canonical additive equivalence `(S⁰ ⟶ S⁰) ≃+ ℚ` for the sphere unit object `S⁰` of
`EulerSplicedModule R S` whenever `R → S⁻¹ R` is injective. -/
noncomputable def eulerSplicedSphereEndEquiv (R : Type u) [CommRing R] [Algebra ℚ R]
    (S : Submonoid R) (hinj : Function.Injective (algebraMap R (Localization S))) :
    (eulerSplicedSphere R S ⟶ eulerSplicedSphere R S) ≃+ ℚ where
  toFun f := (f.geomHom (ULift.up (1 : ℚ))).down
  invFun q :=
    { borelHom := LinearMap.mulLeft R (algebraMap ℚ R q)
      geomHom := q • LinearMap.id
      comm := fun (r : R) ↦ by
        change algebraMap R (Localization S) (algebraMap ℚ R q * r) ⊗ₜ[ℚ] ULift.up (1 : ℚ) =
          LinearMap.lTensor (Localization S) (q • (LinearMap.id : ULift.{u} ℚ →ₗ[ℚ] ULift.{u} ℚ))
            (algebraMap R (Localization S) r ⊗ₜ[ℚ] ULift.up (1 : ℚ))
        rw [LinearMap.lTensor_tmul, LinearMap.smul_apply, LinearMap.id_apply,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, map_mul,
          ← IsScalarTower.algebraMap_apply ℚ R (Localization S)] }
  left_inv f := by
    let fb : R →ₗ[R] R := f.borelHom
    let fg : ULift.{u} ℚ →ₗ[ℚ] ULift.{u} ℚ := f.geomHom
    refine eulerSplicedHom_ext (LinearMap.ext fun (r : R) ↦ ?_)
      (LinearMap.ext fun (x : ULift.{u} ℚ) ↦ ?_)
    · have hcomm := f.comm r
      change algebraMap R (Localization S) (fb r) ⊗ₜ[ℚ] ULift.up (1 : ℚ) =
        LinearMap.lTensor (Localization S) fg
          (algebraMap R (Localization S) r ⊗ₜ[ℚ] ULift.up (1 : ℚ)) at hcomm
      have hrid := congrArg (sphereRidEquiv R S) hcomm
      simp only [LinearMap.lTensor_tmul, sphereRidEquiv_tmul, one_smul] at hrid
      apply hinj
      change algebraMap R (Localization S) (algebraMap ℚ R (fg (ULift.up 1)).down * r) =
        algebraMap R (Localization S) (fb r)
      rw [hrid, map_mul, ← IsScalarTower.algebraMap_apply ℚ R (Localization S),
        ← Algebra.smul_def]
    · have hx : x = x.down • ULift.up (1 : ℚ) := by
        apply ULift.ext; change x.down = x.down * 1; exact (mul_one _).symm
      change (fg (ULift.up (1 : ℚ))).down • x = fg x
      conv_rhs => rw [hx, map_smul]
      apply ULift.ext
      change (fg (ULift.up (1 : ℚ))).down * x.down = x.down * (fg (ULift.up (1 : ℚ))).down
      exact mul_comm _ _
  right_inv q := by change q * 1 = q; exact mul_one q
  map_add' _ _ := rfl

@[simp] theorem eulerSplicedSphereEndEquiv_apply (R : Type u) [CommRing R] [Algebra ℚ R]
    (S : Submonoid R) (hinj : Function.Injective (algebraMap R (Localization S)))
    (f : eulerSplicedSphere R S ⟶ eulerSplicedSphere R S) :
    eulerSplicedSphereEndEquiv R S hinj f = (f.geomHom (ULift.up (1 : ℚ))).down := by rfl

@[simp] theorem eulerSplicedSphereEndEquiv_symm_geomHom (R : Type u) [CommRing R] [Algebra ℚ R]
    (S : Submonoid R) (hinj : Function.Injective (algebraMap R (Localization S)))
    (q : ℚ) (x : ULift.{u} ℚ) :
    ((eulerSplicedSphereEndEquiv R S hinj).symm q).geomHom x = q • x := by rfl

@[simp] theorem eulerSplicedSphereEndEquiv_symm_borelHom (R : Type u) [CommRing R] [Algebra ℚ R]
    (S : Submonoid R) (hinj : Function.Injective (algebraMap R (Localization S)))
    (q : ℚ) (r : R) :
    ((eulerSplicedSphereEndEquiv R S hinj).symm q).borelHom r = algebraMap ℚ R q * r := by rfl

/-- Canonical additive equivalence `Ext¹(S⁰, S⁰) ≃+ S⁻¹ R / R` for the sphere unit object `S⁰` of
`EulerSplicedModule R S` whenever `R → S⁻¹ R` is injective. -/
noncomputable def eulerSplicedSphereExt1Equiv (R : Type u) [CommRing R] [Algebra ℚ R]
    (S : Submonoid R) (hinj : Function.Injective (algebraMap R (Localization S))) :
    let Q := Localization S ⧸ LinearMap.range (Algebra.linearMap R (Localization S))
    Abelian.Ext.{u + 1} (eulerSplicedSphere R S) (eulerSplicedSphere R S) 1 ≃+ Q := by
  intro Q
  have hQ_tor : ∀ q : Q, ∃ s ∈ S, s • q = 0 := fun q ↦ by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    induction y using Localization.induction_on with
    | H a =>
      rcases a with ⟨r, s⟩
      refine ⟨s.1, s.2, ?_⟩
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨r, ?_⟩
      change algebraMap R (Localization S) r = s.1 • Localization.mk r s
      rw [← algebraMap_smul (Localization S) s.1, smul_eq_mul, Localization.mk_eq_mk'_apply,
        IsLocalization.mk'_spec']
  let S0 := eulerSplicedSphere R S
  let fQ := eulerSplicedFreeInj R S (ULift.{u} ℚ)
  let tQ := eulerSplicedTorsion R S Q hQ_tor
  let ridR : (Localization S ⊗[ℚ] ULift.{u} ℚ) →ₗ[R] Localization S :=
    { toFun := sphereRidEquiv R S
      map_add' := map_add (sphereRidEquiv R S)
      map_smul' := fun r x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul t q =>
          change sphereRidEquiv R S ((r • t) ⊗ₜ[ℚ] q) = r • sphereRidEquiv R S (t ⊗ₜ[ℚ] q)
          rw [sphereRidEquiv_tmul, sphereRidEquiv_tmul, smul_comm]
        | add a b ha hb => rw [smul_add, map_add, map_add, smul_add, ha, hb] }
  let SC : ShortComplex (EulerSplicedModule R S) :=
    ShortComplex.mk (X₁ := S0) (X₂ := fQ) (X₃ := tQ)
      { borelHom := sphereSplicingMap R S, geomHom := LinearMap.id
        comm := fun _ ↦ by
          change sphereSplicingMap R S _ =
            LinearMap.lTensor (Localization S) LinearMap.id (sphereSplicingMap R S _)
          simp }
      { borelHom := (Submodule.mkQ _).comp ridR
        geomHom := 0
        comm := fun y ↦ by
          change (0 : Localization S ⊗[ℚ] PUnit.{u + 1}) =
            LinearMap.lTensor (Localization S) (0 : ULift.{u} ℚ →ₗ[ℚ] PUnit.{u + 1}) y
          induction y using TensorProduct.inductionOn with
          | tmul _ _ => simp
          | add _ _ _ _ => simp }
      (eulerSplicedHom_ext
        (LinearMap.ext fun (r : R) ↦ by
          change Submodule.mkQ _ (sphereRidEquiv R S
            (algebraMap R (Localization S) r ⊗ₜ[ℚ] ULift.up (1 : ℚ))) = 0
          rw [sphereRidEquiv_tmul, one_smul, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          exact ⟨r, rfl⟩)
        (LinearMap.ext fun _ ↦ rfl))
  have hSC : SC.ShortExact := by
    refine eulerSpliced_shortExact SC ?_ Function.injective_id ?_
      (fun _ ↦ ⟨0, Subsingleton.elim (α := PUnit.{u + 1}) _ _⟩) ?_ (fun v _ ↦ ⟨v, rfl⟩)
    · intro (r₁ : R) (r₂ : R) h
      change sphereSplicingMap R S r₁ = sphereSplicingMap R S r₂ at h
      have := congrArg (sphereRidEquiv R S) h
      simp only [sphereSplicingMap_apply, sphereRidEquiv_tmul, one_smul] at this
      exact hinj this
    · exact (Submodule.mkQ_surjective _).comp (sphereRidEquiv R S).surjective
    · intro y hy
      have hmem : sphereRidEquiv R S y ∈
          LinearMap.range (Algebra.linearMap R (Localization S)) :=
        (Submodule.Quotient.mk_eq_zero _).mp hy
      obtain ⟨r, hr⟩ := hmem
      refine ⟨r, (sphereRidEquiv R S).injective ?_⟩
      change sphereRidEquiv R S (sphereSplicingMap R S r) = sphereRidEquiv R S y
      simpa [sphereSplicingMap_apply, sphereRidEquiv_tmul] using hr
  have hfQ_inj : Injective fQ := eulerSplicedFreeInj_injective R S (ULift.{u} ℚ)
  let eHomQ : (S0 ⟶ tQ) ≃+ Q :=
    { toFun := fun f ↦ f.borelHom (1 : R)
      invFun := fun q ↦
        { borelHom := LinearMap.toSpanSingleton R Q q
          geomHom := 0
          comm := fun (r : R) ↦ by
            change (0 : Localization S ⊗[ℚ] PUnit.{u + 1}) =
              LinearMap.lTensor (Localization S) (0 : ULift.{u} ℚ →ₗ[ℚ] PUnit.{u + 1})
                (sphereSplicingMap R S r)
            rw [sphereSplicingMap_apply, LinearMap.lTensor_tmul, LinearMap.zero_apply,
              TensorProduct.tmul_zero] }
      left_inv := fun f ↦ by
        let fb : R →ₗ[R] Q := f.borelHom
        refine eulerSplicedHom_ext (LinearMap.ext fun (r : R) ↦ ?_)
          (LinearMap.ext fun _ ↦ Subsingleton.elim (α := PUnit.{u + 1}) _ _)
        change r • fb 1 = fb r
        rw [← map_smul, smul_eq_mul, mul_one]
      right_inv := fun q ↦ one_smul R q
      map_add' := fun _ _ ↦ rfl }
  have hg_zero : ∀ u : S0 ⟶ fQ, u ≫ SC.g = 0 := by
    intro u
    let ub : R →ₗ[R] (Localization S ⊗[ℚ] ULift.{u} ℚ) := u.borelHom
    let ug : ULift.{u} ℚ →ₗ[ℚ] ULift.{u} ℚ := u.geomHom
    refine eulerSplicedHom_ext (LinearMap.ext fun (r : R) ↦ ?_)
      (LinearMap.ext fun _ ↦ Subsingleton.elim (α := PUnit.{u + 1}) _ _)
    have hcomm := u.comm r
    change ub r = LinearMap.lTensor (Localization S) ug
      (algebraMap R (Localization S) r ⊗ₜ[ℚ] ULift.up (1 : ℚ)) at hcomm
    change Submodule.mkQ _ (sphereRidEquiv R S (ub r)) = 0
    rw [hcomm, LinearMap.lTensor_tmul, sphereRidEquiv_tmul, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    refine ⟨(ug (ULift.up 1)).down • r, ?_⟩
    change algebraMap R (Localization S) ((ug (ULift.up 1)).down • r) =
      (ug (ULift.up 1)).down • algebraMap R (Localization S) r
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply ℚ R (Localization S),
      ← Algebra.smul_def]
  let δ : Abelian.Ext.{u + 1} S0 tQ 0 →+ Abelian.Ext.{u + 1} S0 S0 1 :=
    Abelian.Ext.postcomp hSC.extClass S0 (zero_add 1)
  have _ : Subsingleton (Abelian.Ext.{u + 1} S0 SC.X₂ 1) :=
    HasInjectiveDimensionLT.subsingleton (X := fQ) (n := 1) 1 le_rfl S0
  have hδ_bij : Function.Bijective δ := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      have h0 : δ (a - b) = 0 := by rw [map_sub, hab, sub_self]
      obtain ⟨c, hc⟩ := (TauCeti.exact_postcomp₃ hSC S0 0 1 (zero_add 1) (a - b)).mp h0
      have hc0 : (Abelian.Ext.postcomp (Abelian.Ext.mk₀ SC.g) S0 (add_zero 0)) c = 0 := by
        apply (Abelian.Ext.addEquiv₀ (X := S0) (Y := tQ)).injective
        rw [map_zero]
        change Abelian.Ext.addEquiv₀ (c.comp (Abelian.Ext.mk₀ SC.g) (add_zero 0)) = 0
        rw [TauCeti.ext_addEquiv₀_comp_mk₀, hg_zero]
      exact sub_eq_zero.mp (hc.symm.trans hc0)
    · intro y
      have hy0 : (Abelian.Ext.postcomp (Abelian.Ext.mk₀ SC.f) S0 (add_zero 1)) y = 0 :=
        Subsingleton.elim _ 0
      exact (TauCeti.exact_postcomp₁ hSC S0 0 1 (zero_add 1) y).mp hy0
  exact ((AddEquiv.ofBijective δ hδ_bij).symm.trans Abelian.Ext.addEquiv₀).trans eHomQ

/-! ### Section 2: Injective Resolutions and Global Dimension `1` -/

private theorem circleGreenlees_hasInjectiveDimensionLE_one (X : CircleGreenleesModule) :
    HasInjectiveDimensionLE X 1 := by
  obtain ⟨I0, I₁, f, g, hfg, hI0, hI₁, hSC⟩ := circleGreenlees_exists_shortExact_injective X
  have _ : Injective I0 := hI0
  have _ : Injective I₁ := hI₁
  have hQ_lt : HasInjectiveDimensionLT (ShortComplex.mk f g hfg).X₃ 1 := inferInstance
  have hI0_lt : HasInjectiveDimensionLT (ShortComplex.mk f g hfg).X₂ 2 :=
    hasInjectiveDimensionLT_of_ge (X := (ShortComplex.mk f g hfg).X₂) (n := 1) 2 (by omega)
  exact hSC.hasInjectiveDimensionLT_X₁ 1 hQ_lt hI0_lt

/-- **Rank-`1` circle torsion-splicing theorem**:
In Greenlees's ungraded rank-`1` circle category `CircleGreenleesModule` over `(𝒪_ℱ, ℰ_1)`:
1. `globalHomologicalDim = 1` and `injectiveDimension S⁰ = 1`;
2. `Ext⁰(S⁰, S⁰) ≃+ ℚ` and `Ext¹(S⁰, S⁰) ≃+ t_ℱ / 𝒪_ℱ` (which is nontrivial and realizes the
   total graded `Ext¹`);
3. all higher `Ext^s(X, Y)` vanish for `s ≥ 2`. -/
theorem greenleesRankOne_circleTorsionSplicing_ext1 :
    HasGlobalHomologicalDimLE CircleGreenleesModule 1 ∧
    globalHomologicalDim CircleGreenleesModule = 1 ∧
    injectiveDimension circleGreenleesSphere = 1 ∧
    Nonempty (Abelian.Ext.{1} circleGreenleesSphere circleGreenleesSphere 0 ≃+ ℚ) ∧
    Nonempty (Abelian.Ext.{1} circleGreenleesSphere circleGreenleesSphere 1 ≃+
      CircleTateQuotient) ∧
    Nontrivial (Abelian.Ext.{1} circleGreenleesSphere circleGreenleesSphere 1) ∧
    (∀ (s : ℕ), 2 ≤ s → ∀ (X Y : CircleGreenleesModule),
      Subsingleton (Abelian.Ext.{1} X Y s)) := by
  have hglLE : HasGlobalHomologicalDimLE CircleGreenleesModule 1 :=
    (hasGlobalHomologicalDimLE_iff_forall_hasInjectiveDimensionLE).mpr
      circleGreenlees_hasInjectiveDimensionLE_one
  have hinj : Function.Injective (algebraMap CircleBorelProduct CircleTateRing) := by
    intro a b h
    exact circleBorelToTate_injective (by simpa [circleBorelToTate_apply] using h)
  have e0 : Abelian.Ext.{1} circleGreenleesSphere circleGreenleesSphere 0 ≃+ ℚ :=
    Abelian.Ext.addEquiv₀.trans
      (eulerSplicedSphereEndEquiv CircleBorelProduct circleEulerSubmonoid hinj)
  have hrange :
      (LinearMap.range (Algebra.linearMap CircleBorelProduct CircleTateRing)).toAddSubgroup =
        (LinearMap.range circleBorelToTate.toLinearMap).toAddSubgroup := by
    ext x
    simp [LinearMap.mem_range, circleBorelToTate_apply]
  have e1 : Abelian.Ext.{1} circleGreenleesSphere circleGreenleesSphere 1 ≃+ CircleTateQuotient :=
    (eulerSplicedSphereExt1Equiv CircleBorelProduct circleEulerSubmonoid hinj).trans
      (QuotientAddGroup.quotientAddEquivOfEq hrange)
  have _ : Nontrivial CircleTateQuotient := nontrivial_circleTateQuotient
  have hnt1 : Nontrivial (Abelian.Ext.{1} circleGreenleesSphere circleGreenleesSphere 1) :=
    e1.symm.injective.nontrivial
  have hnotLT : ¬ HasInjectiveDimensionLT circleGreenleesSphere 1 := fun h ↦
    not_subsingleton_iff_nontrivial.mpr hnt1
      (HasInjectiveDimensionLT.subsingleton (X := circleGreenleesSphere) (n := 1) 1 le_rfl
        circleGreenleesSphere)
  have hnotGlLT : ¬ HasGlobalHomologicalDimLT CircleGreenleesModule 1 := fun h ↦
    hnotLT ((hasGlobalHomologicalDimLT_iff_forall_hasInjectiveDimensionLT).mp h
      circleGreenleesSphere)
  have hglEq : globalHomologicalDim CircleGreenleesModule = 1 :=
    (globalHomologicalDim_eq_natCast_iff (C := CircleGreenleesModule)).mpr ⟨hglLE, hnotGlLT⟩
  have hS0Eq : injectiveDimension circleGreenleesSphere = 1 :=
    le_antisymm
      ((injectiveDimension_le_iff _ 1).mpr (circleGreenlees_hasInjectiveDimensionLE_one _))
      ((injectiveDimension_ge_iff circleGreenleesSphere 1).mpr hnotLT)
  refine ⟨hglLE, hglEq, hS0Eq, ⟨e0⟩, ⟨e1⟩, hnt1, fun s hs X Y ↦ ?_⟩
  exact (hasGlobalHomologicalDimLT_iff_subsingleton_ext (C := CircleGreenleesModule)).mp hglLE s hs
    X Y

end

end PaperLib.AlgebraicTopology.GreenleesRationalTorus
