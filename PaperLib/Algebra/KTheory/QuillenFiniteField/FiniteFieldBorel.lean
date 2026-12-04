/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.RepresentationTheory.Homological.Resolution
import Mathlib.RepresentationTheory.Rep.Res
import PaperLib.Algebra.KTheory.QuillenFiniteField.AdditiveGroupAlgebra
import PaperLib.Algebra.KTheory.QuillenFiniteField.AdditiveTorusHomology
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Homology.Linear
import TauCeti.RepresentationTheory.Homological.GroupHomology.ChangeOfGroups
import TauCeti.RepresentationTheory.Homological.GroupHomology.Shapiro
import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Basic
import TauCeti.RepresentationTheory.Rep.CoinvariantsTensor

/-!
# Unstable Mod-`p` Homology Vanishing for Borel and General Linear Groups over Finite Fields

This module proves Quillen's unstable characteristic-`p` homology vanishing theorem for Borel and
general linear groups over a finite field `K` of prime characteristic `p = ringChar K` and
cardinality `p ^ m`:

* `isZero_groupHomology_upperTriangularGroup`: `H_k(B_n(K); K) = 0` for `1 ≤ k < (p - 1) * m`.
* `isZero_groupHomology_gl_of_lt`: `H_k(GL_n(K); K) = 0` for `1 ≤ k < (p - 1) * m`.
* `isZero_groupHomology_gl_modChar_of_lt`: `H_k(GL_n(K); ZMod p) = 0` for `1 ≤ k < (p - 1) * m`.

It also records the reusable normal-subgroup homological tools used both here and in the stable
elementary group analysis:

* `isZero_groupHomology_of_normal_coprime_quotient_isIso_conj_sub_id`: if `N ⊴ G` has finite
  quotient of order invertible in `k` and some `g ∈ G` acts on `H_n(N; k)` with `conj_g - id`
  invertible, then `H_n(G; k) = 0`.
* `isZero_groupHomology_normal_of_trivial_quotient_action`: if `N ⊴ G` has finite quotient of
  order invertible in `k` acting trivially on `H_n(N; k)` and `H_n(G; k) = 0`, then
  `H_n(N; k) = 0`.
* `isZero_groupHomology_of_normal_isZero_le`: if `N ⊴ G`, `H_b(N; k) = 0` for `1 ≤ b ≤ n`, and
  `H_n(G ⧸ N; k) = 0`, then `H_n(G; k) = 0`.
* `natCard_upperUnitriangularGroup` and `coprime_index_upperTriangularGroup_ringChar`:
  `|U_n(K)| = q^{n(n-1)/2}` and `p` is coprime to `[GL_n(K) : U_n(K)]` and `[GL_n(K) : B_n(K)]`.

## References

* D. Quillen, *On the cohomology and K-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) 96 (1972), 552–586, Section 11 (Lemma 11 & Theorem 6).
-/

public section

noncomputable section

open CategoryTheory Limits Representation
open PaperLib.Algebra.KTheory.QuillenFiniteField.AdditiveGroupAlgebra
open PaperLib.Algebra.KTheory.QuillenFiniteField.AdditiveTorusHomology

namespace PaperLib.Algebra.KTheory.QuillenFiniteField.FiniteFieldBorel

/-! ## 1. Homological Algebra for Normal Subgroups -/

section NormalSubgroupHomology

/-- Conjugation automorphism `x ↦ g * x * g⁻¹` of a normal subgroup `N ⊴ G`. -/
def conjNormalHom {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (g : G) : N →* N where
  toFun x := ⟨g * x.1 * g⁻¹, Subgroup.Normal.conj_mem x.1 x.2 g⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp [mul_assoc])

@[simp]
theorem conjNormalHom_coe {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (g : G) (x : N) :
    (conjNormalHom N g x : G) = g * x.1 * g⁻¹ := by
  rfl

private instance {k G : Type} [CommRing k] [Group G] (N : Subgroup G) [N.Normal] :
    (Rep.quotientToCoinvariantsFunctor k N).PreservesZeroMorphisms where
  map_zero _ _ := by
    ext x
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective _ x
    rfl

private def coinvariantsTensorTrivialNatIso (k G : Type) [CommRing k] [Group G] :
    (Rep.coinvariantsTensor k G).obj (Rep.trivial k G k) ≅ Rep.coinvariantsFunctor k G :=
  NatIso.ofComponents
    (fun X ↦
      { hom := ModuleCat.ofHom <| Coinvariants.lift _
          (TensorProduct.lift
            { toFun := fun r ↦ (Coinvariants.mk X.ρ).comp (LinearMap.lsmul k X r)
              map_add' := fun r₁ r₂ ↦ LinearMap.ext fun x ↦ by simp
              map_smul' := fun c r ↦ LinearMap.ext fun x ↦ by simp [mul_smul] })
          fun g ↦ TensorProduct.ext' fun r x ↦ by
            change Coinvariants.mk X.ρ (r • X.ρ g x) = Coinvariants.mk X.ρ (r • x)
            rw [← map_smul, Coinvariants.mk_self_apply]
        inv := ModuleCat.ofHom <| Coinvariants.lift _
          ((Rep.coinvariantsTensorMk (Rep.trivial k G k) X) (1 : k))
          fun g ↦ LinearMap.ext fun x ↦ by
            change Coinvariants.mk _ ((1 : k) ⊗ₜ[k] X.ρ g x) = Coinvariants.mk _ ((1 : k) ⊗ₜ[k] x)
            exact Coinvariants.mk_self_apply _ g ((1 : k) ⊗ₜ[k] x)
        hom_inv_id := by
          refine Rep.coinvariantsTensor_hom_ext (LinearMap.ext₂ fun r x ↦ ?_)
          change Coinvariants.mk _ ((1 : k) ⊗ₜ[k] (r • x)) = Coinvariants.mk _ (r ⊗ₜ[k] x)
          rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
        inv_hom_id := by
          refine Rep.coinvariantsFunctor_hom_ext (ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_)
          change Coinvariants.mk X.ρ ((1 : k) • x) = Coinvariants.mk X.ρ x
          rw [one_smul] })
    fun f ↦ by
      refine Rep.coinvariantsTensor_hom_ext (LinearMap.ext₂ fun r x ↦ ?_)
      change Coinvariants.mk _ (r • f.hom x) = Coinvariants.mk _ (f.hom (r • x))
      exact congrArg (Coinvariants.mk _) (map_smul f.hom r x).symm

private def quotientCoinvariantsCompNatIso (k : Type) [CommRing k] {G : Type} [Group G]
    (N : Subgroup G) [N.Normal] :
    Rep.quotientToCoinvariantsFunctor k N ⋙ Rep.coinvariantsFunctor k (G ⧸ N) ≅
      Rep.coinvariantsFunctor k G :=
  NatIso.ofComponents
    (fun X ↦
      { hom := ModuleCat.ofHom <| Coinvariants.lift _
          (Coinvariants.lift _ (Coinvariants.mk X.ρ) fun n ↦ LinearMap.ext fun x ↦
            Coinvariants.mk_self_apply X.ρ n.1 x)
          fun q ↦ QuotientGroup.induction_on q fun g ↦ Coinvariants.hom_ext <| LinearMap.ext fun x ↦
            Coinvariants.mk_self_apply X.ρ g x
        inv := ModuleCat.ofHom <| Coinvariants.lift _
          ((Coinvariants.mk _).comp (Coinvariants.mk _))
          fun g ↦ LinearMap.ext fun x ↦ by
            change Coinvariants.mk _ (Coinvariants.mk _ (X.ρ g x)) =
              Coinvariants.mk _ (Coinvariants.mk _ x)
            exact Coinvariants.mk_self_apply _ (QuotientGroup.mk g) (Coinvariants.mk _ x)
        hom_inv_id := by
          refine Rep.coinvariantsFunctor_hom_ext <| ModuleCat.hom_ext <| Coinvariants.hom_ext <|
            LinearMap.ext fun x ↦ rfl
        inv_hom_id := by
          refine Rep.coinvariantsFunctor_hom_ext <| ModuleCat.hom_ext <|
            LinearMap.ext fun x ↦ rfl })
    fun f ↦ by
      refine Rep.coinvariantsFunctor_hom_ext <| ModuleCat.hom_ext <| Coinvariants.hom_ext <|
        LinearMap.ext fun x ↦ rfl

private def groupHomologyIsoCoinvariantsBar (k G : Type) [CommRing k] [Group G] (n : ℕ) :
    groupHomology (Rep.trivial k G k) n ≅
      (((Rep.coinvariantsFunctor k G).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (Rep.barComplex k G)).homology n :=
  HomologicalComplex.homologyMapIso
    ((groupHomology.inhomogeneousChainsIso (Rep.trivial k G k)) ≪≫
      ((NatIso.mapHomologicalComplex (coinvariantsTensorTrivialNatIso k G) _).app
        (Rep.barComplex k G))) n

private def actChainMap {k Q : Type} [CommRing k] [Group Q]
    (C : ChainComplex (Rep k Q) ℕ) (q : Q) :
    ((forget₂ (Rep k Q) (ModuleCat k)).mapHomologicalComplex (ComplexShape.down ℕ)).obj C ⟶
      ((forget₂ (Rep k Q) (ModuleCat k)).mapHomologicalComplex (ComplexShape.down ℕ)).obj C where
  f i := ModuleCat.ofHom ((C.X i).ρ q)
  comm' i j _ := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Rep.hom_comm_apply (C.d i j) q x

private lemma actChainMap_one {k Q : Type} [CommRing k] [Group Q]
    (C : ChainComplex (Rep k Q) ℕ) : actChainMap C 1 = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
  change (C.X i).ρ 1 x = x
  simp

private lemma actChainMap_mul {k Q : Type} [CommRing k] [Group Q]
    (C : ChainComplex (Rep k Q) ℕ) (q₁ q₂ : Q) :
    actChainMap C (q₁ * q₂) = actChainMap C q₂ ≫ actChainMap C q₁ := by
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
  change (C.X i).ρ (q₁ * q₂) x = (C.X i).ρ q₁ ((C.X i).ρ q₂ x)
  rw [map_mul, mul_apply_eq_comp]

private def barConjChainMap {k G : Type} [CommRing k] [Group G] (N : Subgroup G) [N.Normal]
    (g : G) :
    ((Rep.resFunctor N.subtype).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (Rep.barComplex k G) ⟶
      ((Rep.resFunctor (conjNormalHom N g)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (((Rep.resFunctor N.subtype).mapHomologicalComplex (ComplexShape.down ℕ)).obj
          (Rep.barComplex k G)) where
  f i := Rep.ofHom
    { toLinearMap := ((Rep.barComplex k G).X i).ρ g
      isIntertwining' := fun x ↦ LinearMap.ext fun v ↦ by
        simp only [LinearMap.comp_apply, MonoidHom.comp_apply]
        change ((Rep.barComplex k G).X i).ρ g (((Rep.barComplex k G).X i).ρ x.1 v) =
          ((Rep.barComplex k G).X i).ρ (g * x.1 * g⁻¹) (((Rep.barComplex k G).X i).ρ g v)
        rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul,
          inv_mul_cancel_right] }
  comm' i j _ := by
    ext v
    exact Rep.hom_comm_apply ((Rep.barComplex k G).d i j) g v

private def groupHomologyNormalBarIso {k G : Type} [CommRing k] [Group G]
    (N : Subgroup G) [N.Normal] (n : ℕ) :
    groupHomology (Rep.trivial k N k) n ≅
      (((forget₂ (Rep k (G ⧸ N)) (ModuleCat k)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (((Rep.quotientToCoinvariantsFunctor k N).mapHomologicalComplex (ComplexShape.down ℕ)).obj
          (Rep.barComplex k G))).homology n :=
  let P_N : ProjectiveResolution (Rep.trivial k N k) :=
    (Rep.resFunctor N.subtype).mapProjectiveResolution (Rep.barResolution k G)
  (groupHomologyIso (Rep.trivial k N k) n P_N) ≪≫
    HomologicalComplex.homologyMapIso
      ((NatIso.mapHomologicalComplex (coinvariantsTensorTrivialNatIso k N) _).app P_N.complex) n

private lemma groupHomologyNormalBarIso_conj {k G : Type} [CommRing k] [Group G]
    (N : Subgroup G) [N.Normal] (g : G) (n : ℕ) :
    groupHomology.map (conjNormalHom N g)
        (A := Rep.trivial k N k) (B := Rep.trivial k N k) (𝟙 (Rep.trivial k N k)) n ≫
      (groupHomologyNormalBarIso (k := k) N n).hom =
      (groupHomologyNormalBarIso (k := k) N n).hom ≫
        HomologicalComplex.homologyMap
          (actChainMap (((Rep.quotientToCoinvariantsFunctor k N).mapHomologicalComplex
            (ComplexShape.down ℕ)).obj (Rep.barComplex k G)) (QuotientGroup.mk g)) n := by
  let P_N : ProjectiveResolution (Rep.trivial k N k) :=
    (Rep.resFunctor N.subtype).mapProjectiveResolution (Rep.barResolution k G)
  let A := Rep.trivial k N k
  let φId : A ⟶ Rep.res (conjNormalHom N g) A := 𝟙 (Rep.trivial k N k)
  let α := barConjChainMap (k := k) N g
  have hα0 : α.f 0 ≫ (Rep.resFunctor (conjNormalHom N g)).map (P_N.π.f 0) = P_N.π.f 0 := by
    ext v
    exact Rep.hom_comm_apply ((Rep.barResolution k G).π.f 0) g v
  have hnat := (conjNormalHom N g).groupHomologyIso_hom_naturality φId P_N P_N α hα0 n
  let actC : ((Rep.coinvariantsFunctor k N).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        P_N.complex ⟶
      ((Rep.coinvariantsFunctor k N).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        P_N.complex :=
    actChainMap (((Rep.quotientToCoinvariantsFunctor k N).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (Rep.barComplex k G)) (QuotientGroup.mk g)
  have hchain : (conjNormalHom N g).coinvariantsTensorChainMap φId α ≫
      ((NatIso.mapHomologicalComplex (coinvariantsTensorTrivialNatIso k N) _).app
        P_N.complex).hom =
      ((NatIso.mapHomologicalComplex (coinvariantsTensorTrivialNatIso k N) _).app
        P_N.complex).hom ≫ actC := by
    refine HomologicalComplex.hom_ext _ _ fun i ↦
      Rep.coinvariantsTensor_hom_ext (LinearMap.ext₂ fun r v ↦ ?_)
    let Q_N : ChainComplex (Rep k N) ℕ :=
      ((Rep.resFunctor N.subtype).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (Rep.barComplex k G)
    change (((NatIso.mapHomologicalComplex (coinvariantsTensorTrivialNatIso k N) _).app
        Q_N).hom.f i).hom
        ((((conjNormalHom N g).coinvariantsTensorChainMap φId α).f i).hom
          (Rep.coinvariantsTensorMk A (Q_N.X i) r v)) =
      (actC.f i).hom
        ((((NatIso.mapHomologicalComplex (coinvariantsTensorTrivialNatIso k N) _).app
          Q_N).hom.f i).hom
          (Rep.coinvariantsTensorMk A (Q_N.X i) r v))
    rw [MonoidHom.coinvariantsTensorChainMap_f_mk]
    have hsmul : ((Rep.barComplex k G).X i).ρ g (r • v) =
        r • ((Rep.barComplex k G).X i).ρ g v :=
      map_smul (((Rep.barComplex k G).X i).ρ g) r v
    exact congrArg (Coinvariants.mk (Q_N.X i).ρ) hsmul.symm
  let ψ := ((NatIso.mapHomologicalComplex (coinvariantsTensorTrivialNatIso k N) _).app
    P_N.complex).hom
  calc groupHomology.map (conjNormalHom N g) φId n ≫
        ((groupHomologyIso A n P_N).hom ≫ HomologicalComplex.homologyMap ψ n)
      = (groupHomology.map (conjNormalHom N g) φId n ≫ (groupHomologyIso A n P_N).hom) ≫
          HomologicalComplex.homologyMap ψ n := (Category.assoc _ _ _).symm
    _ = ((groupHomologyIso A n P_N).hom ≫
          HomologicalComplex.homologyMap ((conjNormalHom N g).coinvariantsTensorChainMap φId α) n) ≫
          HomologicalComplex.homologyMap ψ n :=
          congrArg (· ≫ HomologicalComplex.homologyMap ψ n) hnat
    _ = (groupHomologyIso A n P_N).hom ≫
          HomologicalComplex.homologyMap
            ((conjNormalHom N g).coinvariantsTensorChainMap φId α ≫ ψ) n :=
          (Category.assoc _ _ _).trans (congrArg ((groupHomologyIso A n P_N).hom ≫ ·)
            (HomologicalComplex.homologyMap_comp _ _ n).symm)
    _ = (groupHomologyIso A n P_N).hom ≫ HomologicalComplex.homologyMap (ψ ≫ actC) n :=
          congrArg (fun u ↦ (groupHomologyIso A n P_N).hom ≫ HomologicalComplex.homologyMap u n)
            hchain
    _ = ((groupHomologyIso A n P_N).hom ≫ HomologicalComplex.homologyMap ψ n) ≫
          HomologicalComplex.homologyMap actC n :=
          (congrArg ((groupHomologyIso A n P_N).hom ≫ ·)
            (HomologicalComplex.homologyMap_comp ψ actC n)).trans (Category.assoc _ _ _).symm

private def quotientCoinvariantsProj {k Q : Type} [CommRing k] [Group Q]
    (C : ChainComplex (Rep k Q) ℕ) :
    ((forget₂ (Rep k Q) (ModuleCat k)).mapHomologicalComplex (ComplexShape.down ℕ)).obj C ⟶
      ((Rep.coinvariantsFunctor k Q).mapHomologicalComplex (ComplexShape.down ℕ)).obj C :=
  ((Rep.coinvariantsMk k Q).mapHomologicalComplex (ComplexShape.down ℕ)).app C

private def quotientAvgChainMap {k Q : Type} [CommRing k] [Group Q] [Finite Q]
    (hu : IsUnit (Nat.card Q : k)) (C : ChainComplex (Rep k Q) ℕ) :
    ((forget₂ (Rep k Q) (ModuleCat k)).mapHomologicalComplex (ComplexShape.down ℕ)).obj C ⟶
      ((forget₂ (Rep k Q) (ModuleCat k)).mapHomologicalComplex (ComplexShape.down ℕ)).obj C :=
  let _ := Fintype.ofFinite Q
  ((hu.unit⁻¹ : kˣ) : k) • ∑ q : Q, actChainMap C q

private lemma quotientAvgChainMap_apply {k Q : Type} [CommRing k] [Group Q] [Finite Q]
    (hu : IsUnit (Nat.card Q : k)) (C : ChainComplex (Rep k Q) ℕ) (i : ℕ) (x : C.X i) :
    let _ := Fintype.ofFinite Q
    ((quotientAvgChainMap hu C).f i).hom x =
      ((hu.unit⁻¹ : kˣ) : k) • ∑ q : Q, (C.X i).ρ q x := by
  classical
  let _ := Fintype.ofFinite Q
  have hsum : ∀ s : Finset Q,
      ((∑ q ∈ s, actChainMap C q).f i).hom x = ∑ q ∈ s, (C.X i).ρ q x := fun s ↦ by
    refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
    rw [Finset.sum_insert ha, Finset.sum_insert ha, HomologicalComplex.add_f_apply,
      ModuleCat.hom_add, LinearMap.add_apply, ih]
    rfl
  change ((hu.unit⁻¹ : kˣ) : k) • ((∑ q : Q, actChainMap C q).f i).hom x = _
  rw [hsum Finset.univ]

private def quotientAvgLift {k Q : Type} [CommRing k] [Group Q] [Finite Q]
    (hu : IsUnit (Nat.card Q : k)) (C : ChainComplex (Rep k Q) ℕ) :
    ((Rep.coinvariantsFunctor k Q).mapHomologicalComplex (ComplexShape.down ℕ)).obj C ⟶
      ((forget₂ (Rep k Q) (ModuleCat k)).mapHomologicalComplex (ComplexShape.down ℕ)).obj C :=
  let _ := Fintype.ofFinite Q
  { f := fun i ↦ ModuleCat.ofHom <| Coinvariants.lift (C.X i).ρ
      ((quotientAvgChainMap hu C).f i).hom
      fun q₀ ↦ LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, quotientAvgChainMap_apply hu C i]
        congr 1
        refine Fintype.sum_equiv (Equiv.mulRight q₀) _ _ fun q ↦ ?_
        change (C.X i).ρ q ((C.X i).ρ q₀ x) = (C.X i).ρ (q * q₀) x
        rw [map_mul, mul_apply_eq_comp]
    comm' := fun i j _ ↦ by
      refine Rep.coinvariantsFunctor_hom_ext ?_
      change (quotientCoinvariantsProj C).f i ≫ _ = _
      have hcomm := (quotientAvgChainMap hu C).comm i j
      exact hcomm }

private lemma quotientCoinvariantsProj_comp_avgLift {k Q : Type} [CommRing k] [Group Q] [Finite Q]
    (hu : IsUnit (Nat.card Q : k)) (C : ChainComplex (Rep k Q) ℕ) :
    quotientCoinvariantsProj C ≫ quotientAvgLift hu C = quotientAvgChainMap hu C := by
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ rfl

private lemma quotientAvgLift_comp_proj {k Q : Type} [CommRing k] [Group Q] [Finite Q]
    (hu : IsUnit (Nat.card Q : k)) (C : ChainComplex (Rep k Q) ℕ) :
    quotientAvgLift hu C ≫ quotientCoinvariantsProj C = 𝟙 _ := by
  classical
  let _ := Fintype.ofFinite Q
  have hinv : ((hu.unit⁻¹ : kˣ) : k) * (Nat.card Q : k) = 1 :=
    calc ((hu.unit⁻¹ : kˣ) : k) * (Nat.card Q : k)
        = ((hu.unit⁻¹ : kˣ) : k) * (hu.unit : k) := by rw [hu.unit_spec]
      _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  refine HomologicalComplex.hom_ext _ _ fun i ↦
    Rep.coinvariantsFunctor_hom_ext <| ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
  change Coinvariants.mk (C.X i).ρ (((quotientAvgChainMap hu C).f i).hom x) =
    Coinvariants.mk (C.X i).ρ x
  rw [quotientAvgChainMap_apply hu C i x, map_smul, map_sum]
  have hterm : ∀ q : Q, Coinvariants.mk (C.X i).ρ ((C.X i).ρ q x) = Coinvariants.mk (C.X i).ρ x :=
    fun q ↦ Coinvariants.mk_self_apply (C.X i).ρ q x
  simp_rw [hterm, Finset.sum_const, Finset.card_univ]
  rw [← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul k, smul_smul, hinv, one_smul]

private lemma quotientAvgLift_comp_actChainMap {k Q : Type} [CommRing k] [Group Q] [Finite Q]
    (hu : IsUnit (Nat.card Q : k)) (C : ChainComplex (Rep k Q) ℕ) (q₀ : Q) :
    quotientAvgLift hu C ≫ actChainMap C q₀ = quotientAvgLift hu C := by
  let _ := Fintype.ofFinite Q
  refine HomologicalComplex.hom_ext _ _ fun i ↦
    Rep.coinvariantsFunctor_hom_ext <| ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
  change (C.X i).ρ q₀ (((quotientAvgChainMap hu C).f i).hom x) =
    ((quotientAvgChainMap hu C).f i).hom x
  rw [quotientAvgChainMap_apply hu C i x, map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft q₀) _ _ fun q ↦ ?_
  change (C.X i).ρ q₀ ((C.X i).ρ q x) = (C.X i).ρ (q₀ * q) x
  rw [map_mul, mul_apply_eq_comp]

/-- **Coprime-quotient vanishing from an invertible `g_* - id` action**: if `N ⊴ G` has finite
quotient `G ⧸ N` of order invertible in `k`, and some `g ∈ G` acts on `H_n(N; k)` by conjugation
with `g_* - id` an isomorphism, then `H_n(G; k) = 0`. -/
theorem isZero_groupHomology_of_normal_coprime_quotient_isIso_conj_sub_id {k G : Type} [CommRing k]
    [Group G] (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)] (hu : IsUnit (Nat.card (G ⧸ N) : k))
    (n : ℕ) (g : G)
    (hIso : IsIso (groupHomology.map (conjNormalHom N g)
        (A := Rep.trivial k N k) (B := Rep.trivial k N k) (𝟙 (Rep.trivial k N k)) n -
      𝟙 (groupHomology (Rep.trivial k N k) n))) :
    IsZero (groupHomology (Rep.trivial k G k) n) := by
  let C := ((Rep.quotientToCoinvariantsFunctor k N).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (Rep.barComplex k G)
  let eG : groupHomology (Rep.trivial k G k) n ≅
      (((Rep.coinvariantsFunctor k (G ⧸ N)).mapHomologicalComplex _).obj C).homology n :=
    (groupHomologyIsoCoinvariantsBar k G n) ≪≫
      (HomologicalComplex.homologyMapIso
        ((NatIso.mapHomologicalComplex (quotientCoinvariantsCompNatIso k N) _).app
          (Rep.barComplex k G)) n).symm
  rw [Iso.isZero_iff eG, ModuleCat.isZero_iff_subsingleton]
  have hactIso : IsIso (HomologicalComplex.homologyMap (actChainMap C (QuotientGroup.mk g)) n -
      𝟙 _) := by
    have hconj := groupHomologyNormalBarIso_conj (k := k) N g n
    have hcomm : (groupHomology.map (conjNormalHom N g) (𝟙 (Rep.trivial k N k)) n - 𝟙 _) ≫
        (groupHomologyNormalBarIso (k := k) N n).hom =
        (groupHomologyNormalBarIso (k := k) N n).hom ≫
          (HomologicalComplex.homologyMap (actChainMap C (QuotientGroup.mk g)) n - 𝟙 _) := by
      rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id, hconj]
    have hcomp : IsIso ((groupHomologyNormalBarIso (k := k) N n).hom ≫
        (HomologicalComplex.homologyMap (actChainMap C (QuotientGroup.mk g)) n - 𝟙 _)) := by
      rw [← hcomm]
      infer_instance
    exact IsIso.of_isIso_comp_left (groupHomologyNormalBarIso (k := k) N n).hom _
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have hfix : HomologicalComplex.homologyMap (quotientAvgLift hu C) n ≫
      (HomologicalComplex.homologyMap (actChainMap C (QuotientGroup.mk g)) n - 𝟙 _) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, ← HomologicalComplex.homologyMap_comp,
      quotientAvgLift_comp_actChainMap, sub_self]
  have hy0 : HomologicalComplex.homologyMap (quotientAvgLift hu C) n = 0 := by
    rw [← cancel_mono (HomologicalComplex.homologyMap (actChainMap C (QuotientGroup.mk g)) n - 𝟙 _),
      Limits.zero_comp]
    exact hfix
  have hid : HomologicalComplex.homologyMap (quotientAvgLift hu C) n ≫
      HomologicalComplex.homologyMap (quotientCoinvariantsProj C) n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, quotientAvgLift_comp_proj,
      HomologicalComplex.homologyMap_id]
  have h1 :
      (𝟙 _ : (((Rep.coinvariantsFunctor k (G ⧸ N)).mapHomologicalComplex _).obj C).homology n ⟶
        _) x = 0 := by
    rw [← hid, hy0, Limits.zero_comp]
    rfl
  exact h1

/-- **Descent of homology vanishing to a normal subgroup of coprime finite index with trivial
quotient action**: if `N ⊴ G` has finite quotient `G ⧸ N` of order invertible in `k`, every
`g ∈ G` acts trivially by conjugation on `H_n(N; k)`, and `H_n(G; k) = 0`, then `H_n(N; k) = 0`. -/
theorem isZero_groupHomology_normal_of_trivial_quotient_action {k G : Type} [CommRing k] [Group G]
    (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)] (hu : IsUnit (Nat.card (G ⧸ N) : k)) (n : ℕ)
    (htriv : ∀ g : G, groupHomology.map (conjNormalHom N g)
        (A := Rep.trivial k N k) (B := Rep.trivial k N k) (𝟙 (Rep.trivial k N k)) n =
      𝟙 (groupHomology (Rep.trivial k N k) n))
    (hG : IsZero (groupHomology (Rep.trivial k G k) n)) :
    IsZero (groupHomology (Rep.trivial k N k) n) := by
  classical
  let _ := Fintype.ofFinite (G ⧸ N)
  let C := ((Rep.quotientToCoinvariantsFunctor k N).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (Rep.barComplex k G)
  let eG : groupHomology (Rep.trivial k G k) n ≅
      (((Rep.coinvariantsFunctor k (G ⧸ N)).mapHomologicalComplex _).obj C).homology n :=
    (groupHomologyIsoCoinvariantsBar k G n) ≪≫
      (HomologicalComplex.homologyMapIso
        ((NatIso.mapHomologicalComplex (quotientCoinvariantsCompNatIso k N) _).app
          (Rep.barComplex k G)) n).symm
  have hCQ : IsZero ((((Rep.coinvariantsFunctor k (G ⧸ N)).mapHomologicalComplex _).obj
      C).homology n) := hG.of_iso eG.symm
  rw [Iso.isZero_iff (groupHomologyNormalBarIso (k := k) N n)]
  have hact_id : ∀ q : G ⧸ N, HomologicalComplex.homologyMap (actChainMap C q) n = 𝟙 _ := fun q ↦
    QuotientGroup.induction_on q fun g ↦ by
      have hconj := groupHomologyNormalBarIso_conj (k := k) N g n
      rw [htriv g, Category.id_comp] at hconj
      exact (cancel_epi (groupHomologyNormalBarIso (k := k) N n).hom).1
        (hconj.symm.trans (Category.comp_id _).symm)
  have heQ_id : HomologicalComplex.homologyMap (quotientAvgChainMap hu C) n = 𝟙 _ := by
    have hsmul : HomologicalComplex.homologyMap (quotientAvgChainMap hu C) n =
        ((hu.unit⁻¹ : kˣ) : k) •
          ∑ q : G ⧸ N, HomologicalComplex.homologyMap (actChainMap C q) n := by
      change HomologicalComplex.homologyMap
        (((hu.unit⁻¹ : kˣ) : k) • ∑ q : G ⧸ N, actChainMap C q) n = _
      rw [HomologicalComplex.homologyMap_smul]
      congr 1
      let F := HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.down ℕ) n
      exact F.map_sum (actChainMap C) Finset.univ
    have hinv : ((hu.unit⁻¹ : kˣ) : k) * (Nat.card (G ⧸ N) : k) = 1 :=
      calc ((hu.unit⁻¹ : kˣ) : k) * (Nat.card (G ⧸ N) : k)
          = ((hu.unit⁻¹ : kˣ) : k) * (hu.unit : k) := by rw [hu.unit_spec]
        _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [hsmul]
    simp_rw [hact_id, Finset.sum_const, Finset.card_univ]
    rw [← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul k, smul_smul, hinv, one_smul]
  rw [IsZero.iff_id_eq_zero, ← heQ_id, ← quotientCoinvariantsProj_comp_avgLift hu C,
    HomologicalComplex.homologyMap_comp, hCQ.eq_of_tgt (HomologicalComplex.homologyMap _ n) 0,
    Limits.zero_comp]

private lemma projective_quotientToCoinvariants {k G : Type} [CommRing k] [Group G]
    (N : Subgroup G) [N.Normal] (X : Rep k G) [Projective X] :
    Projective ((Rep.quotientToCoinvariantsFunctor k N).obj X) where
  factors {E Z} f e he := by
    let π := QuotientGroup.mk' N
    have he_res : Epi ((Rep.resFunctor π).map e) := by
      rw [Rep.epi_iff_surjective] at he ⊢
      exact he
    let f' : X ⟶ Rep.res π Z := Rep.toCoinvariantsMkQ X N ≫ (Rep.resFunctor π).map f
    let hG : X ⟶ Rep.res π E := Projective.factorThru f' ((Rep.resFunctor π).map e)
    have hhG : hG ≫ (Rep.resFunctor π).map e = f' := Projective.factorThru_comp _ _
    let hQ : (Rep.quotientToCoinvariantsFunctor k N).obj X ⟶ E :=
      Rep.ofHom
        { toLinearMap := Coinvariants.lift (X.ρ.comp N.subtype) hG.hom.toLinearMap fun n ↦
            LinearMap.ext fun x ↦ by
              have hcomm := Rep.hom_comm_apply hG n.1 x
              have htriv : (Rep.res π E).ρ n.1 (hG.hom x) = hG.hom x := by
                change E.ρ (QuotientGroup.mk n.1) (hG.hom x) = hG.hom x
                rw [(QuotientGroup.eq_one_iff n.1).2 n.2, map_one, one_apply_eq_self]
              exact hcomm.trans htriv
          isIntertwining' := fun q ↦ QuotientGroup.induction_on q fun g ↦
            Coinvariants.hom_ext <| LinearMap.ext fun x ↦ Rep.hom_comm_apply hG g x }
    refine ⟨hQ, ?_⟩
    ext y
    obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective _ y
    exact congrArg (fun φ : X ⟶ Rep.res π Z ↦ φ.hom x) hhG

private lemma projective_lift_of_exact {C : Type 1} [LargeCategory C] [Abelian C]
    {P A B D : C} [Projective P] {u : A ⟶ B} {v : B ⟶ D} (huv : u ≫ v = 0)
    (hex : (ShortComplex.mk u v huv).Exact) (φ : P ⟶ B) (hφ : φ ≫ v = 0) :
    ∃ ψ : P ⟶ A, ψ ≫ u = φ := by
  let S := ShortComplex.mk u v huv
  have : Epi S.toCycles := hex.epi_toCycles
  refine ⟨Projective.factorThru (S.liftCycles φ hφ) S.toCycles, ?_⟩
  change Projective.factorThru (S.liftCycles φ hφ) S.toCycles ≫ S.f = φ
  rw [← S.toCycles_i, ← Category.assoc, Projective.factorThru_comp, S.liftCycles_i]

private lemma exists_truncated_chain_map {C : Type 1} [LargeCategory C] [Abelian C]
    (E R : ChainComplex C ℕ) (M : C) (εE : E.X 0 ⟶ M) (εR : R.X 0 ⟶ M)
    [Epi εR] (hεE_d : E.d 1 0 ≫ εE = 0) (hεR_d : R.d 1 0 ≫ εR = 0)
    (hExact_εR : (ShortComplex.mk (R.d 1 0) εR hεR_d).Exact)
    (n : ℕ) (hProjE : ∀ j ≤ n, Projective (E.X j))
    (hExactR : ∀ m : ℕ, m + 1 < n →
      (ShortComplex.mk (R.d (m + 2) (m + 1)) (R.d (m + 1) m) (R.d_comp_d _ _ _)).Exact) :
    ∃ f : ∀ j ≤ n, E.X j ⟶ R.X j,
      (f 0 (Nat.zero_le _) ≫ εR = εE) ∧
      (∀ (j : ℕ) (hj : j + 1 ≤ n),
        f (j + 1) hj ≫ R.d (j + 1) j = E.d (j + 1) j ≫ f j (by omega)) := by
  suffices ∀ i ≤ n, ∃ f : ∀ j ≤ i, E.X j ⟶ R.X j,
      (f 0 (Nat.zero_le _) ≫ εR = εE) ∧
      (∀ (j : ℕ) (hj : j + 1 ≤ i),
        f (j + 1) hj ≫ R.d (j + 1) j = E.d (j + 1) j ≫ f j (by omega)) from this n le_rfl
  intro i hi
  induction i with
  | zero =>
    have := hProjE 0 (Nat.zero_le _)
    refine ⟨fun j hj ↦ eqToHom (by rw [Nat.le_zero.1 hj]) ≫ Projective.factorThru εE εR ≫
        eqToHom (by rw [Nat.le_zero.1 hj]), ?_, fun j hj ↦ by omega⟩
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Projective.factorThru_comp]
  | succ k ih =>
    obtain ⟨fPrev, hf0, hfd⟩ := ih (by omega)
    have := hProjE (k + 1) hi
    obtain ⟨ψ, hψ⟩ : ∃ ψ : E.X (k + 1) ⟶ R.X (k + 1),
        ψ ≫ R.d (k + 1) k = E.d (k + 1) k ≫ fPrev k le_rfl := by
      cases k with
      | zero =>
        have hcomp0 : (E.d 1 0 ≫ fPrev 0 le_rfl) ≫ εR = 0 := by
          rw [Category.assoc, hf0, hεE_d]
        exact projective_lift_of_exact hεR_d hExact_εR _ hcomp0
      | succ m =>
        have hcomp0 : (E.d (m + 2) (m + 1) ≫ fPrev (m + 1) le_rfl) ≫ R.d (m + 1) m = 0 := by
          rw [Category.assoc, hfd m le_rfl, ← Category.assoc, E.d_comp_d, Limits.zero_comp]
        exact projective_lift_of_exact (R.d_comp_d (m + 2) (m + 1) m)
          (hExactR m (by omega)) _ hcomp0
    refine ⟨fun j hj ↦ if h : j ≤ k then fPrev j h else
        eqToHom (congrArg E.X (by omega)) ≫ ψ ≫ eqToHom (congrArg R.X (by omega)),
      ?_, fun j hj ↦ ?_⟩
    · simp [hf0]
    · by_cases hjk : j + 1 ≤ k
      · simp only [dite_eq_left hjk, dite_eq_left (show j ≤ k by omega)]
        exact hfd j hjk
      · have heq : j = k := by omega
        subst heq
        simp only [dite_eq_right (show ¬ (j + 1 ≤ j) by omega), dite_eq_left le_rfl,
          eqToHom_refl, Category.id_comp, Category.comp_id]
        exact hψ

private lemma exists_truncated_chain_homotopy {C : Type 1} [LargeCategory C] [Abelian C]
    (E R : ChainComplex C ℕ) (M : C) (εE : E.X 0 ⟶ M) (εR : R.X 0 ⟶ M)
    (hεE_d : E.d 1 0 ≫ εE = 0)
    (hExact_εE : (ShortComplex.mk (E.d 1 0) εE hεE_d).Exact)
    (n : ℕ) (hProjE : ∀ j ≤ n, Projective (E.X j))
    (hExactE : ∀ m : ℕ, m + 1 ≤ n →
      (ShortComplex.mk (E.d (m + 2) (m + 1)) (E.d (m + 1) m) (E.d_comp_d _ _ _)).Exact)
    (f : ∀ j ≤ n, E.X j ⟶ R.X j) (hf0 : f 0 (Nat.zero_le _) ≫ εR = εE)
    (hfd : ∀ (j : ℕ) (hj : j + 1 ≤ n),
      f (j + 1) hj ≫ R.d (j + 1) j = E.d (j + 1) j ≫ f j (by omega))
    (g : ∀ j ≤ n + 1, R.X j ⟶ E.X j) (hg0 : g 0 (Nat.zero_le _) ≫ εE = εR)
    (hgd : ∀ (j : ℕ) (hj : j + 1 ≤ n + 1),
      g (j + 1) hj ≫ E.d (j + 1) j = R.d (j + 1) j ≫ g j (by omega)) :
    ∃ h : ∀ j ≤ n, E.X j ⟶ E.X (j + 1),
      (h 0 (Nat.zero_le _) ≫ E.d 1 0 = f 0 (Nat.zero_le _) ≫ g 0 (Nat.zero_le _) - 𝟙 (E.X 0)) ∧
      (∀ (j : ℕ) (hj : j + 1 ≤ n),
        h (j + 1) hj ≫ E.d (j + 2) (j + 1) + E.d (j + 1) j ≫ h j (by omega) =
          f (j + 1) hj ≫ g (j + 1) (by omega) - 𝟙 (E.X (j + 1))) := by
  suffices ∀ (i : ℕ) (hi : i ≤ n), ∃ h : ∀ j ≤ i, E.X j ⟶ E.X (j + 1),
      (h 0 (Nat.zero_le _) ≫ E.d 1 0 = f 0 (Nat.zero_le _) ≫ g 0 (Nat.zero_le _) - 𝟙 (E.X 0)) ∧
      (∀ (j : ℕ) (hj : j + 1 ≤ i),
        h (j + 1) hj ≫ E.d (j + 2) (j + 1) + E.d (j + 1) j ≫ h j (by omega) =
          f (j + 1) (by omega) ≫ g (j + 1) (by omega) - 𝟙 (E.X (j + 1))) from this n le_rfl
  intro i hi
  induction i with
  | zero =>
    have := hProjE 0 (Nat.zero_le _)
    have hcomp0 : (f 0 (Nat.zero_le _) ≫ g 0 (Nat.zero_le _) - 𝟙 (E.X 0)) ≫ εE = 0 := by
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hg0, hf0, sub_self]
    obtain ⟨ψ, hψ⟩ := projective_lift_of_exact hεE_d hExact_εE _ hcomp0
    refine ⟨fun j hj ↦ eqToHom (by rw [Nat.le_zero.1 hj]) ≫ ψ ≫
        eqToHom (by rw [Nat.le_zero.1 hj]), ?_, fun j hj ↦ by omega⟩
    simpa using hψ
  | succ k ih =>
    obtain ⟨hPrev, hh0, hhd⟩ := ih (by omega)
    have := hProjE (k + 1) hi
    have hcomp0 : (f (k + 1) hi ≫ g (k + 1) (by omega) - 𝟙 (E.X (k + 1)) -
        E.d (k + 1) k ≫ hPrev k le_rfl) ≫ E.d (k + 1) k = 0 := by
      rw [Preadditive.sub_comp, Preadditive.sub_comp, Category.id_comp, Category.assoc,
        hgd k (by omega), ← Category.assoc, hfd k hi, Category.assoc, Category.assoc]
      cases k with
      | zero =>
        rw [hh0, Preadditive.comp_sub, Category.comp_id]
        abel
      | succ m =>
        have hstep := hhd m le_rfl
        have hsub : hPrev (m + 1) le_rfl ≫ E.d (m + 2) (m + 1) =
            f (m + 1) (by omega) ≫ g (m + 1) (by omega) - 𝟙 (E.X (m + 1)) -
              E.d (m + 1) m ≫ hPrev m (by omega) := eq_sub_of_add_eq hstep
        rw [hsub, Preadditive.comp_sub, Preadditive.comp_sub, Category.comp_id]
        have hd0 : E.d (m + 2) (m + 1) ≫ E.d (m + 1) m ≫ hPrev m (by omega) = 0 := by
          rw [← Category.assoc, E.d_comp_d, Limits.zero_comp]
        rw [hd0, sub_zero]
        abel
    obtain ⟨ψ, hψ⟩ := projective_lift_of_exact (E.d_comp_d (k + 2) (k + 1) k)
      (hExactE k hi) _ hcomp0
    refine ⟨fun j hj ↦ if h : j ≤ k then hPrev j h else
        eqToHom (congrArg E.X (by omega)) ≫ ψ ≫
          eqToHom (congrArg (fun t ↦ E.X (t + 1)) (by omega)),
      ?_, fun j hj ↦ ?_⟩
    · simp [hh0]
    · by_cases hjk : j + 1 ≤ k
      · simp only [dite_eq_left hjk, dite_eq_left (show j ≤ k by omega)]
        exact hhd j hjk
      · have heq : j = k := by omega
        subst heq
        simp only [dite_eq_right (show ¬ (j + 1 ≤ j) by omega), dite_eq_left le_rfl,
          eqToHom_refl, Category.id_comp, Category.comp_id]
        rw [hψ, sub_add_cancel]

private lemma isZero_homology_of_truncated_homotopy {k : Type} [CommRing k]
    {C : Type*} [Category C] [Preadditive C] (F : C ⥤ ModuleCat k) [F.Additive]
    (E R : ChainComplex C ℕ) (m : ℕ)
    (f : ∀ j ≤ m + 1, E.X j ⟶ R.X j)
    (hfd : ∀ (j : ℕ) (hj : j + 1 ≤ m + 1),
      f (j + 1) hj ≫ R.d (j + 1) j = E.d (j + 1) j ≫ f j (by omega))
    (g : ∀ j ≤ m + 2, R.X j ⟶ E.X j)
    (hgd : ∀ (j : ℕ) (hj : j + 1 ≤ m + 2),
      g (j + 1) hj ≫ E.d (j + 1) j = R.d (j + 1) j ≫ g j (by omega))
    (h : ∀ j ≤ m + 1, E.X j ⟶ E.X (j + 1))
    (hhd : h (m + 1) le_rfl ≫ E.d (m + 2) (m + 1) + E.d (m + 1) m ≫ h m (by omega) =
      f (m + 1) le_rfl ≫ g (m + 1) (by omega) - 𝟙 (E.X (m + 1)))
    (hR : IsZero (((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj R).homology (m + 1))) :
    IsZero (((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj E).homology (m + 1)) := by
  change IsZero ((((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj E).sc (m + 1)).homology)
  rw [← ShortComplex.exact_iff_isZero_homology,
    ShortComplex.exact_iff_of_iso
      (((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj E).isoSc' (m + 2) (m + 1) m
        (by simp) (by simp)),
    ShortComplex.moduleCat_exact_iff]
  intro c hc
  have hQ' : (((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj R).sc'
      (m + 2) (m + 1) m).Exact := by
    refine ShortComplex.exact_of_iso
      (((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj R).isoSc' (m + 2) (m + 1) m
        (by simp) (by simp)) ?_
    rw [ShortComplex.exact_iff_isZero_homology]
    exact hR
  rw [ShortComplex.moduleCat_exact_iff] at hQ'
  have hc' :
      (((F.mapHomologicalComplex _).obj R).sc' (m + 2) (m + 1) m).g
        ((F.map (f (m + 1) le_rfl)) c) = 0 := by
    change (F.map (R.d (m + 1) m)) ((F.map (f (m + 1) le_rfl)) c) = 0
    rw [← ModuleCat.comp_apply, ← F.map_comp, hfd m le_rfl, F.map_comp, ModuleCat.comp_apply]
    change (F.map (f m (by omega)))
      ((((F.mapHomologicalComplex _).obj E).sc' (m + 2) (m + 1) m).g c) = 0
    rw [hc, map_zero]
  obtain ⟨w, hw⟩ := hQ' ((F.map (f (m + 1) le_rfl)) c) hc'
  refine ⟨(F.map (g (m + 2) le_rfl)) w - (F.map (h (m + 1) le_rfl)) c, ?_⟩
  change (F.map (E.d (m + 2) (m + 1)))
    ((F.map (g (m + 2) le_rfl)) w - (F.map (h (m + 1) le_rfl)) c) = c
  rw [map_sub, ← ModuleCat.comp_apply, ← F.map_comp, hgd (m + 1) le_rfl, F.map_comp,
    ModuleCat.comp_apply]
  change (F.map (g (m + 1) (by omega)))
      ((((F.mapHomologicalComplex _).obj R).sc' (m + 2) (m + 1) m).f w) -
    (F.map (E.d (m + 2) (m + 1))) ((F.map (h (m + 1) le_rfl)) c) = c
  rw [hw, ← ModuleCat.comp_apply, ← F.map_comp, ← ModuleCat.comp_apply, ← F.map_comp]
  have hsub : h (m + 1) le_rfl ≫ E.d (m + 2) (m + 1) =
      f (m + 1) le_rfl ≫ g (m + 1) (by omega) - 𝟙 (E.X (m + 1)) -
        E.d (m + 1) m ≫ h m (by omega) :=
    eq_sub_of_add_eq hhd
  rw [hsub, F.map_sub, F.map_sub, F.map_id]
  simp only [ModuleCat.hom_sub, LinearMap.sub_apply, ModuleCat.hom_id, LinearMap.id_apply]
  have hdh : (F.map (E.d (m + 1) m ≫ h m (by omega))) c = 0 := by
    rw [F.map_comp, ModuleCat.comp_apply]
    change (F.map (h m (by omega)))
      ((((F.mapHomologicalComplex _).obj E).sc' (m + 2) (m + 1) m).g c) = 0
    rw [hc, map_zero]
  have hfg : (F.map (f (m + 1) le_rfl ≫ g (m + 1) (by omega))) c =
      (F.map (g (m + 1) (by omega))) ((F.map (f (m + 1) le_rfl)) c) := by
    rw [F.map_comp, ModuleCat.comp_apply]
  rw [hdh, hfg, sub_zero, sub_sub_cancel]

/-- **Truncated resolution comparison for a normal subgroup**: if `N ⊴ G`, `n ≥ 1`,
`H_b(N; k) = 0` for all `1 ≤ b ≤ n`, and `H_n(G ⧸ N; k) = 0`, then `H_n(G; k) = 0`. -/
theorem isZero_groupHomology_of_normal_isZero_le {k G : Type} [CommRing k] [Group G]
    (N : Subgroup G) [N.Normal] {n : ℕ} (hn1 : 1 ≤ n)
    (hN : ∀ b : ℕ, 1 ≤ b → b ≤ n → IsZero (groupHomology (Rep.trivial k N k) b))
    (hQ : IsZero (groupHomology (Rep.trivial k (G ⧸ N) k) n)) :
    IsZero (groupHomology (Rep.trivial k G k) n) := by
  let Q := G ⧸ N
  let E : ChainComplex (Rep k Q) ℕ :=
    ((Rep.quotientToCoinvariantsFunctor k N).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (Rep.barComplex k G)
  let R := Rep.barResolution k Q
  have hProjE : ∀ i : ℕ, Projective (E.X i) := fun i ↦
    projective_quotientToCoinvariants N ((Rep.barComplex k G).X i)
  have hProjR : ∀ i : ℕ, Projective (R.complex.X i) := fun i ↦ R.projective i
  let εE : E.X 0 ⟶ Rep.trivial k Q k :=
    Rep.ofHom
      { toLinearMap := Coinvariants.lift _ ((Rep.barResolution k G).π.f 0).hom.toLinearMap
          fun x ↦ LinearMap.ext fun v ↦
            Rep.hom_comm_apply ((Rep.barResolution k G).π.f 0) x.1 v
        isIntertwining' := fun q ↦ QuotientGroup.induction_on q fun g ↦
          Coinvariants.hom_ext <| LinearMap.ext fun v ↦
            Rep.hom_comm_apply ((Rep.barResolution k G).π.f 0) g v }
  have hεE_d : E.d 1 0 ≫ εE = 0 := by
    ext y
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective _ y
    have h0 : ((Rep.barComplex k G).d 1 0 ≫ (Rep.barResolution k G).π.f 0) = 0 :=
      (Rep.barResolution k G).complex_d_comp_π_f_zero
    exact congrArg (fun φ : (Rep.barComplex k G).X 1 ⟶ Rep.trivial k G k ↦ φ.hom v) h0
  have : Epi εE := by
    rw [Rep.epi_iff_surjective]
    intro r
    have hsurj : Function.Surjective ((Rep.barResolution k G).π.f 0).hom :=
      (Rep.epi_iff_surjective _).1 inferInstance
    obtain ⟨v, hv⟩ := hsurj r
    exact ⟨Coinvariants.mk _ v, hv⟩
  have hExact_εE : (ShortComplex.mk (E.d 1 0) εE hεE_d).Exact := by
    rw [← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep k Q) (ModuleCat k)),
      ShortComplex.moduleCat_exact_iff]
    intro y hy
    have hbar0 : (ShortComplex.mk ((Rep.barComplex k G).d 1 0) ((Rep.barResolution k G).π.f 0)
        (Rep.barResolution k G).complex_d_comp_π_f_zero).Exact :=
      (Rep.barResolution k G).exact₀
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective _ y
    have hker : ((Rep.barResolution k G).π.f 0).hom v = 0 := hy
    have hex_mod := ((ShortComplex.exact_map_iff_of_faithful _
      (forget₂ (Rep k G) (ModuleCat k))).2 hbar0)
    rw [ShortComplex.moduleCat_exact_iff] at hex_mod
    obtain ⟨w, hw⟩ := hex_mod v hker
    exact ⟨Coinvariants.mk _ w, congrArg (Coinvariants.mk _) hw⟩
  have hExactE : ∀ m : ℕ, m + 1 ≤ n →
      (ShortComplex.mk (E.d (m + 2) (m + 1)) (E.d (m + 1) m) (E.d_comp_d _ _ _)).Exact := by
    intro m hm
    have hsc : (E.sc (m + 1)).Exact := by
      rw [← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep k Q) (ModuleCat k)),
        ShortComplex.exact_iff_isZero_homology]
      have h0 := hN (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hm
      rw [Iso.isZero_iff (groupHomologyNormalBarIso (k := k) N (m + 1))] at h0
      exact h0
    exact ShortComplex.exact_of_iso (E.isoSc' (m + 2) (m + 1) m (by simp) (by simp)) hsc
  let εR : R.complex.X 0 ⟶ Rep.trivial k Q k := R.π.f 0
  have hεR_d : R.complex.d 1 0 ≫ εR = 0 := R.complex_d_comp_π_f_zero
  have : Epi εR := inferInstanceAs (Epi (R.π.f 0))
  obtain ⟨f, hf0, hfd⟩ := exists_truncated_chain_map E R.complex (Rep.trivial k Q k) εE εR
    hεE_d hεR_d R.exact₀ n (fun j _ ↦ hProjE j) (fun m _ ↦ R.exact_succ m)
  obtain ⟨g, hg0, hgd⟩ := exists_truncated_chain_map R.complex E (Rep.trivial k Q k) εR εE
    hεR_d hεE_d hExact_εE (n + 1) (fun j _ ↦ hProjR j) (fun m hm ↦ hExactE m (by omega))
  obtain ⟨h, -, hhd⟩ := exists_truncated_chain_homotopy E R.complex (Rep.trivial k Q k) εE εR
    hεE_d hExact_εE n (fun j _ ↦ hProjE j) hExactE f hf0 hfd g hg0 hgd
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let F := Rep.coinvariantsFunctor k Q
  let eG : groupHomology (Rep.trivial k G k) (m + 1) ≅
      ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj E).homology (m + 1) :=
    (groupHomologyIsoCoinvariantsBar k G (m + 1)) ≪≫
      (HomologicalComplex.homologyMapIso
        ((NatIso.mapHomologicalComplex (quotientCoinvariantsCompNatIso k N) _).app
          (Rep.barComplex k G)) (m + 1)).symm
  rw [Iso.isZero_iff eG]
  exact isZero_homology_of_truncated_homotopy F E R.complex m f hfd g hgd h (hhd m le_rfl)
    (hQ.of_iso (groupHomologyIsoCoinvariantsBar k Q (m + 1)).symm)

end NormalSubgroupHomology

/-! ## 2. Borel Group Decomposition and Induction -/

section BorelVanishing

private def blockUpperMat {K : Type} [Zero K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K) (a : K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases a (fun _ ↦ 0) j)
      (fun i' ↦ Fin.lastCases (v i') (fun j' ↦ A i' j') j)
      i

@[simp]
private lemma blockUpperMat_castSucc_castSucc {K : Type} [Zero K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K) (a : K) (i j : Fin n) :
    blockUpperMat A v a i.castSucc j.castSucc = A i j := by
  simp [blockUpperMat]

@[simp]
private lemma blockUpperMat_castSucc_last {K : Type} [Zero K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K) (a : K) (i : Fin n) :
    blockUpperMat A v a i.castSucc (Fin.last n) = v i := by
  simp [blockUpperMat]

@[simp]
private lemma blockUpperMat_last_castSucc {K : Type} [Zero K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K) (a : K) (j : Fin n) :
    blockUpperMat A v a (Fin.last n) j.castSucc = 0 := by
  simp [blockUpperMat]

@[simp]
private lemma blockUpperMat_last_last {K : Type} [Zero K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K) (a : K) :
    blockUpperMat A v a (Fin.last n) (Fin.last n) = a := by
  simp [blockUpperMat]

private lemma blockUpperMat_one {K : Type} [CommRing K] (n : ℕ) :
    blockUpperMat (1 : Matrix (Fin n) (Fin n) K) 0 1 = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp
    · simp [Matrix.one_apply_ne (Fin.castSucc_lt_last j').ne']
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [Matrix.one_apply_ne (Fin.castSucc_lt_last i').ne]
    · simp [Matrix.one_apply]

private lemma blockUpperMat_mul {K : Type} [CommRing K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) (v w : Fin n → K) (a b : K) :
    blockUpperMat A v a * blockUpperMat B w b =
      blockUpperMat (A * B) (A.mulVec w + b • v) (a * b) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
    · simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.mulVec, dotProduct, mul_comm]
    · simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

private lemma blockUpperMat_isUpperTriangular {K : Type} [Zero K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsUpperTriangular) (v : Fin n → K) (a : K) :
    (blockUpperMat A v a).IsUpperTriangular := by
  intro i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · intro hij
      exact absurd hij (lt_irrefl _)
    · intro _
      simp
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · intro hij
      exact absurd hij (not_lt.2 (Fin.le_last _))
    · intro hij
      simp only [blockUpperMat_castSucc_castSucc]
      exact hA (Fin.castSucc_lt_castSucc_iff.1 hij)

private lemma upperTriangular_topLeft_mul {K : Type} [CommRing K] {n : ℕ}
    (g h : TauCeti.upperTriangularGroup (Fin (n + 1)) K) :
    ((g.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K).submatrix Fin.castSucc Fin.castSucc) *
        ((h.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K).submatrix Fin.castSucc Fin.castSucc) =
      (((g * h).1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K).submatrix Fin.castSucc Fin.castSucc) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Subgroup.coe_mul, Units.val_mul,
    Fin.sum_univ_castSucc]
  have hzero : (h.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (Fin.last n) j.castSucc = 0 :=
    TauCeti.UpperTriangularGroup.isUpperTriangular h (Fin.castSucc_lt_last j)
  rw [hzero, mul_zero, add_zero]

private def topLeftHom {K : Type} [CommRing K] (n : ℕ) :
    TauCeti.upperTriangularGroup (Fin (n + 1)) K →* TauCeti.upperTriangularGroup (Fin n) K where
  toFun g :=
    ⟨{ val := (g.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K).submatrix Fin.castSucc Fin.castSucc
       inv := ((g⁻¹).1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K).submatrix Fin.castSucc Fin.castSucc
       val_inv := by
         rw [upperTriangular_topLeft_mul, mul_inv_cancel]
         ext i j
         simp [Matrix.one_apply]
       inv_val := by
         rw [upperTriangular_topLeft_mul, inv_mul_cancel]
         ext i j
         simp [Matrix.one_apply] },
     TauCeti.UpperTriangularGroup.mem_iff.2 fun i j hij ↦
       TauCeti.UpperTriangularGroup.isUpperTriangular g (Fin.castSucc_lt_castSucc_iff.2 hij)⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    simp [Matrix.one_apply]
  map_mul' g h := by
    apply Subtype.ext
    apply Units.ext
    exact (upperTriangular_topLeft_mul g h).symm

private def embedTopLeft {K : Type} [CommRing K] (n : ℕ) :
    TauCeti.upperTriangularGroup (Fin n) K →* TauCeti.upperTriangularGroup (Fin (n + 1)) K where
  toFun g :=
    ⟨{ val := blockUpperMat (g.1 : Matrix (Fin n) (Fin n) K) 0 1
       inv := blockUpperMat ((g⁻¹).1 : Matrix (Fin n) (Fin n) K) 0 1
       val_inv := by
         rw [blockUpperMat_mul]
         simp [blockUpperMat_one]
       inv_val := by
         rw [blockUpperMat_mul]
         simp [blockUpperMat_one] },
     TauCeti.UpperTriangularGroup.mem_iff.2
       (blockUpperMat_isUpperTriangular (TauCeti.UpperTriangularGroup.isUpperTriangular g) 0 1)⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    exact blockUpperMat_one n
  map_mul' g h := by
    apply Subtype.ext
    apply Units.ext
    change blockUpperMat ((g * h).1 : Matrix (Fin n) (Fin n) K) 0 1 =
      blockUpperMat (g.1 : Matrix (Fin n) (Fin n) K) 0 1 *
        blockUpperMat (h.1 : Matrix (Fin n) (Fin n) K) 0 1
    rw [blockUpperMat_mul]
    simp

private lemma topLeftHom_surjective {K : Type} [CommRing K] (n : ℕ) :
    Function.Surjective (topLeftHom (K := K) n) := fun g ↦
  ⟨embedTopLeft n g, by
    apply Subtype.ext
    apply Units.ext
    ext i j
    simp [topLeftHom, embedTopLeft]⟩

private def botRightHom {K : Type} [CommRing K] (n : ℕ) :
    (topLeftHom (K := K) n).ker →* Kˣ :=
  (Pi.evalMonoidHom (fun _ : Fin (n + 1) ↦ Kˣ) (Fin.last n)).comp <|
    (TauCeti.UpperTriangularGroup.diag (m := Fin (n + 1)) (R := K)).comp (topLeftHom n).ker.subtype

private def scaleDiagInKer {K : Type} [CommRing K] (n : ℕ) (u : Kˣ) :
    (topLeftHom (K := K) n).ker :=
  ⟨⟨{ val := blockUpperMat (1 : Matrix (Fin n) (Fin n) K) 0 (u : K)
      inv := blockUpperMat (1 : Matrix (Fin n) (Fin n) K) 0 ((u⁻¹ : Kˣ) : K)
      val_inv := by
        rw [blockUpperMat_mul]
        simp [blockUpperMat_one]
      inv_val := by
        rw [blockUpperMat_mul]
        simp [blockUpperMat_one] },
    TauCeti.UpperTriangularGroup.mem_iff.2
      (blockUpperMat_isUpperTriangular Matrix.blockTriangular_one 0 (u : K))⟩,
   by
     rw [MonoidHom.mem_ker]
     apply Subtype.ext
     apply Units.ext
     ext i j
     simp [topLeftHom, Matrix.one_apply]⟩

private lemma botRightHom_surjective {K : Type} [CommRing K] (n : ℕ) :
    Function.Surjective (botRightHom (K := K) n) := fun u ↦
  ⟨scaleDiagInKer n u, Units.ext (by simp [botRightHom, scaleDiagInKer])⟩

private def vecToUnipKer {K : Type} [CommRing K] (n : ℕ) :
    Multiplicative (Fin n → K) ≃* (botRightHom (K := K) n).ker where
  toFun v :=
    ⟨⟨⟨{ val := blockUpperMat (1 : Matrix (Fin n) (Fin n) K) (Multiplicative.toAdd v) 1
         inv := blockUpperMat (1 : Matrix (Fin n) (Fin n) K) (-Multiplicative.toAdd v) 1
         val_inv := by
           rw [blockUpperMat_mul]
           simp [blockUpperMat_one]
         inv_val := by
           rw [blockUpperMat_mul]
           simp [blockUpperMat_one] },
       TauCeti.UpperTriangularGroup.mem_iff.2
         (blockUpperMat_isUpperTriangular Matrix.blockTriangular_one _ 1)⟩,
      by
        rw [MonoidHom.mem_ker]
        apply Subtype.ext
        apply Units.ext
        ext i j
        simp [topLeftHom, Matrix.one_apply]⟩,
     by
       rw [MonoidHom.mem_ker]
       exact Units.ext (by simp [botRightHom])⟩
  invFun g := Multiplicative.ofAdd fun i ↦
    ((g.1.1.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i.castSucc (Fin.last n))
  left_inv v := by
    apply Multiplicative.toAdd.injective
    ext i
    simp
  right_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    ext i j
    have htl : topLeftHom n g.1.1 = 1 := g.1.2
    have hbr : botRightHom n g.1 = 1 := g.2
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · have h1 := congrArg Units.val hbr
        simpa [botRightHom] using h1.symm
      · have hz := (TauCeti.UpperTriangularGroup.isUpperTriangular g.1.1) (Fin.castSucc_lt_last j')
        change blockUpperMat (1 : Matrix (Fin n) (Fin n) K) _ 1 (Fin.last n) j'.castSucc = _
        rw [blockUpperMat_last_castSucc]
        exact hz.symm
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp
      · have h1 := congrArg (fun M : TauCeti.upperTriangularGroup (Fin n) K ↦ M.1.1 i' j') htl
        simpa [topLeftHom] using h1.symm
  map_mul' v w := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    change blockUpperMat (1 : Matrix (Fin n) (Fin n) K) (Multiplicative.toAdd (v * w)) 1 =
      blockUpperMat (1 : Matrix (Fin n) (Fin n) K) (Multiplicative.toAdd v) 1 *
        blockUpperMat (1 : Matrix (Fin n) (Fin n) K) (Multiplicative.toAdd w) 1
    rw [blockUpperMat_mul, one_mul, Matrix.one_mulVec, one_smul, one_mul, toAdd_mul,
      add_comm (Multiplicative.toAdd v)]

private lemma vecToUnipKer_conj {K : Type} [Field K] (n : ℕ) (t : Kˣ)
    (v : Multiplicative (Fin n → K)) :
    conjNormalHom (botRightHom (K := K) n).ker (scaleDiagInKer n t⁻¹) (vecToUnipKer n v) =
      vecToUnipKer n (mulAddHom n t v) := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  change (scaleDiagInKer n t⁻¹).1.1.1 * (vecToUnipKer n v).1.1.1.1 *
      ((scaleDiagInKer n t⁻¹)⁻¹).1.1.1 = (vecToUnipKer n (mulAddHom n t v)).1.1.1.1
  have hinv : (((scaleDiagInKer n t⁻¹)⁻¹).1.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
      blockUpperMat 1 0 (t : K) := by
    change blockUpperMat 1 0 (((t⁻¹)⁻¹ : Kˣ) : K) = blockUpperMat 1 0 (t : K)
    rw [inv_inv]
  have hL : ((scaleDiagInKer n t⁻¹).1.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
      blockUpperMat 1 0 ((t⁻¹ : Kˣ) : K) := rfl
  have hM : ((vecToUnipKer n v).1.1.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
      blockUpperMat 1 (Multiplicative.toAdd v) 1 := rfl
  have hR : ((vecToUnipKer n (mulAddHom n t v)).1.1.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
      blockUpperMat 1 (Multiplicative.toAdd (mulAddHom n t v)) 1 := rfl
  rw [hL, hM, hinv, hR, ← ofAdd_toAdd v, mulAddHom_apply, toAdd_ofAdd, blockUpperMat_mul,
    blockUpperMat_mul]
  simp [Matrix.one_mulVec]

private lemma isZero_groupHomology_succ_of_subsingleton {k G : Type} [CommRing k] [Group G]
    [Subsingleton G] (m : ℕ) :
    IsZero (groupHomology (Rep.trivial k G k) (m + 1)) := by
  have hProj : Projective (Rep.trivial k G k) :=
    { factors := fun {E Z} f e he ↦ by
        obtain ⟨x, hx⟩ := (Rep.epi_iff_surjective e).1 he (f.hom (1 : k))
        refine ⟨Rep.ofHom
          { toLinearMap := LinearMap.toSpanSingleton k E x
            isIntertwining' := fun g ↦ LinearMap.ext fun r ↦ by
              simp [Subsingleton.elim g 1] },
          ?_⟩
        refine Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun r ↦ ?_
        change e.hom (r • x) = f.hom r
        rw [map_smul, hx, ← map_smul, smul_eq_mul, mul_one] }
  let P := ProjectiveResolution.self (Rep.trivial k G k)
  rw [Iso.isZero_iff (groupHomologyIso (Rep.trivial k G k) (m + 1) P)]
  have hX0 : IsZero ((((Rep.coinvariantsTensor k G).obj (Rep.trivial k G k)).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj P.complex |>.X (m + 1)) :=
    ((Rep.coinvariantsTensor k G).obj (Rep.trivial k G k)).map_isZero
      (HomologicalComplex.isZero_single_obj_X _ _ _ _ (Nat.succ_ne_zero m))
  change IsZero (((P.complex.coinvariantsTensorObj (Rep.trivial k G k)).sc (m + 1)).homology)
  rw [← ShortComplex.exact_iff_isZero_homology, ShortComplex.moduleCat_exact_iff]
  intro c _
  exact ⟨0, (ModuleCat.isZero_iff_subsingleton.1 hX0).elim _ _⟩

/-- **Unstable characteristic-`p` homology vanishing for the Borel subgroup `B_n(K)`**: for any
finite field `K` of cardinality `p ^ m` (`p = ringChar K`), every `n : ℕ`, and every degree
`1 ≤ k < (p - 1) * m`, we have `H_k(B_n(K); K) = 0`. -/
theorem isZero_groupHomology_upperTriangularGroup {K : Type} [Field K] [Fintype K] {m : ℕ}
    (hm : Fintype.card K = ringChar K ^ m) (n : ℕ) :
    ∀ k : ℕ, 1 ≤ k → k < (ringChar K - 1) * m →
      IsZero (groupHomology (Rep.trivial K (TauCeti.upperTriangularGroup (Fin n) K) K) k) := by
  classical
  have hp : (ringChar K).Prime := ringChar_prime_of_finiteField K
  have hm0 : m ≠ 0 := fun h ↦ (Fintype.one_lt_card (α := K)).ne' (by simpa [h] using hm)
  induction n with
  | zero =>
    intro k hk1 _
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have : Subsingleton (TauCeti.upperTriangularGroup (Fin 0) K) :=
      ⟨fun a b ↦ Subtype.ext <| Units.ext <| Matrix.ext fun i _ ↦ Fin.elim0 i⟩
    exact isZero_groupHomology_succ_of_subsingleton
      (k := K) (G := TauCeti.upperTriangularGroup (Fin 0) K) k'
  | succ n ih =>
    intro k hk1 hkm
    let R := (topLeftHom (K := K) n).ker
    let eQ : TauCeti.upperTriangularGroup (Fin (n + 1)) K ⧸ R ≃*
        TauCeti.upperTriangularGroup (Fin n) K :=
      QuotientGroup.quotientKerEquivOfSurjective (topLeftHom n) (topLeftHom_surjective n)
    have hQ0 : IsZero (groupHomology
        (Rep.trivial K (TauCeti.upperTriangularGroup (Fin (n + 1)) K ⧸ R) K) k) :=
      (ih k hk1 hkm).of_iso (groupHomology.mapIso eQ (LinearEquiv.refl K K) (fun _ ↦ rfl) k)
    refine isZero_groupHomology_of_normal_isZero_le R hk1 (fun b hb1 hbk ↦ ?_) hQ0
    let V := (botRightHom (K := K) n).ker
    let eRV : R ⧸ V ≃* Kˣ :=
      QuotientGroup.quotientKerEquivOfSurjective (botRightHom n) (botRightHom_surjective n)
    have hcardRV : Nat.card (R ⧸ V) = ringChar K ^ m - 1 := by
      rw [Nat.card_congr eRV.toEquiv, Nat.card_eq_fintype_card, Fintype.card_units, hm]
    have hu : IsUnit (Nat.card (R ⧸ V) : K) := by
      rw [hcardRV, Nat.cast_sub (Nat.one_le_pow m _ hp.pos), Nat.cast_pow, CharP.cast_eq_zero,
        zero_pow hm0, Nat.cast_one, zero_sub]
      exact isUnit_one.neg
    obtain ⟨t, ht⟩ := isIso_mulAddHom_sub_id_groupHomology (K := K) hm n
    have hIsoAdd := ht b hb1 (lt_of_le_of_lt hbk hkm)
    let eV : Multiplicative (Fin n → K) ≃* V := vecToUnipKer n
    let A := Rep.trivial K (Multiplicative (Fin n → K)) K
    let B := Rep.trivial K V K
    let φMul : A ⟶ Rep.res (mulAddHom n t) A := 𝟙 A
    let φConj : B ⟶ Rep.res (conjNormalHom V (scaleDiagInKer n t⁻¹)) B := 𝟙 B
    let φeV : A ⟶ Rep.res eV.toMonoidHom B := 𝟙 A
    let φeVInv : B ⟶ Rep.res eV.symm.toMonoidHom A := 𝟙 B
    let isoV : groupHomology A b ≅ groupHomology B b :=
      { hom := groupHomology.map eV.toMonoidHom φeV b
        inv := groupHomology.map eV.symm.toMonoidHom φeVInv b
        hom_inv_id := by
          rw [← groupHomology.map_comp]
          have h1 : eV.symm.toMonoidHom.comp eV.toMonoidHom = MonoidHom.id _ :=
            MonoidHom.ext fun x ↦ eV.symm_apply_apply x
          refine (groupHomology.map_congr h1 ?_ b).trans (groupHomology.map_id b)
          exact LinearMap.ext fun _ ↦ rfl
        inv_hom_id := by
          rw [← groupHomology.map_comp]
          have h1 : eV.toMonoidHom.comp eV.symm.toMonoidHom = MonoidHom.id _ :=
            MonoidHom.ext fun x ↦ eV.apply_symm_apply x
          refine (groupHomology.map_congr h1 ?_ b).trans (groupHomology.map_id b)
          exact LinearMap.ext fun _ ↦ rfl }
    have hcommV : groupHomology.map (mulAddHom n t) φMul b ≫ isoV.hom =
        isoV.hom ≫ groupHomology.map (conjNormalHom V (scaleDiagInKer n t⁻¹)) φConj b := by
      dsimp only [isoV]
      rw [← groupHomology.map_comp, ← groupHomology.map_comp]
      refine groupHomology.map_congr ?_ ?_ b
      · exact MonoidHom.ext fun v ↦ (vecToUnipKer_conj n t v).symm
      · exact LinearMap.ext fun _ ↦ rfl
    have hIsoV : IsIso (groupHomology.map (conjNormalHom V (scaleDiagInKer n t⁻¹)) φConj b -
        𝟙 (groupHomology B b)) := by
      have hsub : (groupHomology.map (mulAddHom n t) φMul b - 𝟙 _) ≫ isoV.hom =
          isoV.hom ≫ (groupHomology.map
            (conjNormalHom V (scaleDiagInKer n t⁻¹)) φConj b - 𝟙 _) := by
        rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id, hcommV]
      have : IsIso isoV.hom := Iso.isIso_hom isoV
      have hcomp : IsIso (isoV.hom ≫
          (groupHomology.map (conjNormalHom V (scaleDiagInKer n t⁻¹)) φConj b - 𝟙 _)) := by
        rw [← hsub]
        have : IsIso (groupHomology.map (mulAddHom n t) φMul b - 𝟙 _) := hIsoAdd
        infer_instance
      exact IsIso.of_isIso_comp_left isoV.hom _
    exact isZero_groupHomology_of_normal_coprime_quotient_isIso_conj_sub_id V hu b
      (scaleDiagInKer n t⁻¹) hIsoV

end BorelVanishing

/-! ## 3. Sylow Index, Transfer to `GL_n(K)`, and Coefficient Drop `K → ZMod p` -/

section TransferAndCoeffDrop

private lemma card_strictUpperPairs (n : ℕ) :
    Fintype.card { p : Fin n × Fin n // p.1 < p.2 } = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e : { p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2 } ≃
        { p : Fin n × Fin n // p.1 < p.2 } ⊕ Fin n :=
      { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦
          if h : j.1 < n then
            Sum.inl ⟨⟨⟨i.1, lt_trans hij h⟩, ⟨j.1, h⟩⟩, hij⟩
          else
            Sum.inr ⟨i.1, lt_of_lt_of_le (show i.1 < j.1 from hij) (Nat.le_of_lt_succ j.2)⟩
        invFun := fun s ↦ match s with
          | Sum.inl ⟨⟨i, j⟩, hij⟩ => ⟨⟨i.castSucc, j.castSucc⟩, Fin.castSucc_lt_castSucc_iff.2 hij⟩
          | Sum.inr i => ⟨⟨i.castSucc, Fin.last n⟩, Fin.castSucc_lt_last i⟩
        left_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by
          by_cases h : j.1 < n
          · simp [dite_eq_left h]
          · simp only [dite_eq_right h]
            apply Subtype.ext
            apply Prod.ext
            · exact Fin.ext rfl
            · have hjn : (Fin.last n).1 = j.1 := by
                have := j.2
                simp only [Fin.val_last]
                omega
              exact Fin.ext hjn
        right_inv := fun s ↦ by
          cases s with
          | inl p => simp [p.1.2.2]
          | inr i => simp }
    rw [Fintype.card_congr e, Fintype.card_sum, ih, Fintype.card_fin]
    have hmul : (n + 1) * n = n * (n - 1) + 2 * n := by
      cases n with
      | zero => rfl
      | succ k =>
        simp only [Nat.add_sub_cancel]
        ring
    simp only [Nat.add_sub_cancel]
    rw [hmul, Nat.add_mul_div_left _ _ (by norm_num)]

/-- The upper-unitriangular subgroup `U_n(K)` of `GL_n(K)` has cardinality `q^{n(n-1)/2}`, where
`q = Fintype.card K`. -/
theorem natCard_upperUnitriangularGroup {K : Type} [Field K] [Fintype K] (n : ℕ) :
    Nat.card (TauCeti.upperUnitriangularGroup (Fin n) K) = Fintype.card K ^ (n * (n - 1) / 2) := by
  classical
  let e : TauCeti.upperUnitriangularGroup (Fin n) K ≃
      ({ p : Fin n × Fin n // p.1 < p.2 } → K) :=
    { toFun := fun g p ↦ (g.1 : Matrix (Fin n) (Fin n) K) p.1.1 p.1.2
      invFun := fun f ↦
        let M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦
          if h : i < j then f ⟨(i, j), h⟩ else if i = j then 1 else 0
        have hM : M.IsUpperUnitriangular := by
          rw [Matrix.isUpperUnitriangular_def]
          refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
          · dsimp only [id_eq] at hij
            simp [M, not_lt.2 hij.le, hij.ne']
          · simp [M]
        ⟨hM.toGL, TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hM⟩
      left_inv := fun g ↦ by
        apply TauCeti.UpperUnitriangularGroup.ext
        intro i j hij
        simp only [Matrix.IsUpperUnitriangular.coe_toGL, Matrix.of_apply, dite_eq_left hij]
      right_inv := fun f ↦ by
        funext ⟨⟨i, j⟩, hij⟩
        simp only [Matrix.IsUpperUnitriangular.coe_toGL, Matrix.of_apply, dite_eq_left hij] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, card_strictUpperPairs]

/-- The index `[GL_n(K) : U_n(K)]` is coprime to `ringChar K` (so `U_n(K)` is a Sylow
`p`-subgroup of `GL_n(K)`). -/
theorem coprime_index_upperUnitriangularGroup_ringChar {K : Type} [Field K] [Finite K] (n : ℕ) :
    Nat.Coprime (TauCeti.upperUnitriangularGroup (Fin n) K).index (ringChar K) := by
  let _ := Fintype.ofFinite K
  have hp : (ringChar K).Prime := ringChar_prime_of_finiteField K
  obtain ⟨m, -, hm⟩ := FiniteField.card K (ringChar K)
  have hq : Fintype.card K = ringChar K ^ (m : ℕ) := by simpa [Nat.card_eq_fintype_card] using hm
  have hcardGL : Nat.card (GL (Fin n) K) =
      ∏ i : Fin n, (Fintype.card K ^ n - Fintype.card K ^ i.1) := Matrix.card_GL_field n
  have hfactor : ∏ i : Fin n, (Fintype.card K ^ n - Fintype.card K ^ i.1) =
      Fintype.card K ^ (∑ i : Fin n, i.1) *
        ∏ i : Fin n, (Fintype.card K ^ (n - i.1) - 1) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le i.2.le]
  have hsum : ∑ i : Fin n, i.1 = n * (n - 1) / 2 := by
    simpa [Finset.sum_range_id] using (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) n)
  have hmul := Subgroup.card_mul_index (TauCeti.upperUnitriangularGroup (Fin n) K)
  rw [natCard_upperUnitriangularGroup, hcardGL, hfactor, hsum] at hmul
  have hidx : (TauCeti.upperUnitriangularGroup (Fin n) K).index =
      ∏ i : Fin n, (Fintype.card K ^ (n - i.1) - 1) :=
    Nat.eq_of_mul_eq_mul_left (pow_pos Fintype.card_pos _) hmul
  rw [hidx]
  refine Nat.coprime_prod_left_iff.2 fun i _ ↦ ?_
  have hdvd : ringChar K ∣ Fintype.card K ^ (n - i.1) := by
    rw [hq, ← pow_mul]
    exact dvd_pow_self _ (Nat.mul_ne_zero m.pos.ne' (by omega))
  have hpos : 1 ≤ Fintype.card K ^ (n - i.1) := Nat.one_le_pow _ _ Fintype.card_pos
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdiv
  have h1 : ringChar K ∣ 1 := by
    have := Nat.dvd_sub hdvd hdiv
    simpa [Nat.sub_sub_self hpos] using this
  exact hp.not_dvd_one h1

/-- The index `[GL_n(K) : B_n(K)]` of the Borel subgroup is coprime to `ringChar K`. -/
theorem coprime_index_upperTriangularGroup_ringChar {K : Type} [Field K] [Finite K] (n : ℕ) :
    Nat.Coprime (TauCeti.upperTriangularGroup (Fin n) K).index (ringChar K) :=
  Nat.Coprime.coprime_dvd_left
    (Subgroup.index_dvd_of_le
      (TauCeti.UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup
        (m := Fin n) (R := K)))
    (coprime_index_upperUnitriangularGroup_ringChar n)

/-- **Unstable characteristic-`p` homology vanishing for `GL_n(K)` with `K`-coefficients**:
for any finite field `K` of cardinality `p ^ m` (`p = ringChar K`), every `n : ℕ`, and every
`1 ≤ k < (p - 1) * m`, we have `H_k(GL_n(K); K) = 0`. -/
theorem isZero_groupHomology_gl_of_lt {K : Type} [Field K] [Fintype K] {m : ℕ}
    (hm : Fintype.card K = ringChar K ^ m) (n : ℕ) {k : ℕ} (hk1 : 1 ≤ k)
    (hkm : k < (ringChar K - 1) * m) :
    IsZero (groupHomology (Rep.trivial K (GL (Fin n) K) K) k) := by
  let B := TauCeti.upperTriangularGroup (Fin n) K
  have hB0 : IsZero (groupHomology (Rep.res B.subtype (Rep.trivial K (GL (Fin n) K) K)) k) :=
    isZero_groupHomology_upperTriangularGroup hm n k hk1 hkm
  have hcop : Nat.Coprime B.index (ringChar K) :=
    coprime_index_upperTriangularGroup_ringChar n
  have hne : (B.index : K) ≠ 0 := by
    intro h0
    have hdvd : ringChar K ∣ B.index := (CharP.cast_eq_zero_iff K (ringChar K) B.index).1 h0
    exact (ringChar_prime_of_finiteField K).not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl)
  rw [ModuleCat.isZero_iff_subsingleton]
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have htr0 : TauCeti.groupHomology.transfer (Rep.trivial K (GL (Fin n) K) K) B k x = 0 :=
    (ModuleCat.isZero_iff_subsingleton.1 hB0).elim _ _
  have hkill := TauCeti.groupHomology.index_nsmul_eq_zero_of_transfer_eq_zero htr0
  rw [← Nat.cast_smul_eq_nsmul K] at hkill
  exact (smul_eq_zero.1 hkill).resolve_left hne

private lemma isZero_groupHomology_restrictScalars_of_isZero {R S G : Type} [CommRing R]
    [CommRing S] [Algebra R S] [Group G] (k : ℕ)
    (hS : IsZero (groupHomology (Rep.trivial S G S) k)) :
    IsZero (groupHomology (Rep.trivial R G S) k) := by
  change IsZero (((groupHomology.inhomogeneousChains (Rep.trivial S G S)).sc k).homology) at hS
  change IsZero (((groupHomology.inhomogeneousChains (Rep.trivial R G S)).sc k).homology)
  rw [← ShortComplex.exact_iff_isZero_homology, ShortComplex.moduleCat_exact_iff] at hS ⊢
  have hdeq : ∀ (i j : ℕ) (y : (Fin i → G) →₀ S),
      ((groupHomology.inhomogeneousChains (Rep.trivial R G S)).d i j).hom y =
        ((groupHomology.inhomogeneousChains (Rep.trivial S G S)).d i j).hom y := by
    intro i j y
    by_cases hij : j + 1 = i
    · subst hij
      refine Finsupp.induction_linear y (by simp) (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb])
        fun g a ↦ ?_
      simp only [groupHomology.inhomogeneousChains, ChainComplex.of_d]
      change (groupHomology.inhomogeneousChains.d (Rep.trivial R G S) j) (Finsupp.single g a) =
        (groupHomology.inhomogeneousChains.d (Rep.trivial S G S) j) (Finsupp.single g a)
      rw [groupHomology.inhomogeneousChains.d_single, groupHomology.inhomogeneousChains.d_single]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finsupp.smul_single, Finsupp.smul_single]
      congr 1
      change ((-1 : R) ^ ((l : ℕ) + 1)) • a = ((-1 : S) ^ ((l : ℕ) + 1)) * a
      rw [Algebra.smul_def, map_pow, map_neg, map_one]
    · have hrel : ¬ (ComplexShape.down ℕ).Rel i j := by simpa [ComplexShape.down] using hij
      rw [HomologicalComplex.shape _ _ _ hrel, HomologicalComplex.shape _ _ _ hrel]
      rfl
  intro x hx
  have hx' : ((groupHomology.inhomogeneousChains (Rep.trivial S G S)).sc k).g x = 0 := by
    simpa only [HomologicalComplex.shortComplexFunctor_obj_g, hdeq] using hx
  obtain ⟨y, hy⟩ := hS x hx'
  exact ⟨y, by simpa only [HomologicalComplex.shortComplexFunctor_obj_f, hdeq] using hy⟩

/-- **Unstable characteristic-`p` homology vanishing for `GL_n(K)` with `ZMod p`-coefficients**:
for any finite field `K` of cardinality `p ^ m` (`p = ringChar K`), every `n : ℕ`, and every
`1 ≤ k < (p - 1) * m`, we have `H_k(GL_n(K); ℤ/p) = 0`. -/
theorem isZero_groupHomology_gl_modChar_of_lt {K : Type} [Field K] [Fintype K] {m : ℕ}
    (hm : Fintype.card K = ringChar K ^ m) (n : ℕ) {k : ℕ} (hk1 : 1 ≤ k)
    (hkm : k < (ringChar K - 1) * m) :
    IsZero (groupHomology (Rep.trivial (ZMod (ringChar K)) (GL (Fin n) K)
      (ZMod (ringChar K))) k) := by
  have hp : (ringChar K).Prime := ringChar_prime_of_finiteField K
  have : Fact (ringChar K).Prime := ⟨hp⟩
  let := ZMod.algebra K (ringChar K)
  have hK0 : IsZero (groupHomology (Rep.trivial (ZMod (ringChar K)) (GL (Fin n) K) K) k) :=
    isZero_groupHomology_restrictScalars_of_isZero k (isZero_groupHomology_gl_of_lt hm n hk1 hkm)
  have hinj : Function.Injective (Algebra.linearMap (ZMod (ringChar K)) K) :=
    (algebraMap (ZMod (ringChar K)) K).injective
  obtain ⟨r, hr⟩ := (Algebra.linearMap (ZMod (ringChar K)) K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  let ι : Rep.trivial (ZMod (ringChar K)) (GL (Fin n) K) (ZMod (ringChar K)) ⟶
      Rep.trivial (ZMod (ringChar K)) (GL (Fin n) K) K :=
    Rep.ofHom ⟨Algebra.linearMap (ZMod (ringChar K)) K, fun _ ↦ rfl⟩
  let ρ : Rep.trivial (ZMod (ringChar K)) (GL (Fin n) K) K ⟶
      Rep.trivial (ZMod (ringChar K)) (GL (Fin n) K) (ZMod (ringChar K)) :=
    Rep.ofHom ⟨r, fun _ ↦ rfl⟩
  have hcomp : ι ≫ ρ = 𝟙 _ :=
    Rep.hom_ext <| Representation.IntertwiningMap.ext hr
  rw [IsZero.iff_id_eq_zero]
  let F := groupHomology.functor (k := ZMod (ringChar K)) (G := GL (Fin n) K) k
  have hid : F.map ι ≫ F.map ρ = 𝟙 _ := by
    rw [← F.map_comp, hcomp, F.map_id]
  change 𝟙 (F.obj _) = 0
  rw [← hid, hK0.eq_of_tgt (F.map ι) 0, Limits.zero_comp]

end TransferAndCoeffDrop

end PaperLib.Algebra.KTheory.QuillenFiniteField.FiniteFieldBorel
