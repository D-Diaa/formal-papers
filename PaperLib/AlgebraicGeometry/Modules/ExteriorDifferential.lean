/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rational
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Restriction
public import TauCeti.AlgebraicGeometry.Modules.RationalFunctions

import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import TauCeti.Algebra.Category.ModuleCat.ExteriorPower.RestrictScalars
import TauCeti.AlgebraicGeometry.Modules.Differentials.Restriction
import TauCeti.AlgebraicGeometry.Modules.Differentials.Spec
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Affine

/-!
# Exterior Powers of Kähler Differentials, Nonvanishing Loci, and Rational Determinant Maps

For an arbitrary scheme `X : Scheme.{u}` and an `𝒪_X`-module `M : X.Modules`, this module develops
general tools for sheafified exterior powers `(SheafOfModules.exteriorPower X.sheaf n).obj M`,
nonvanishing loci of wedge sections of relative Kähler differentials on affine open charts, global
trivializations of invertible sheaves, and rational determinant maps into the sheaf of rational
functions on integral smooth schemes. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.AlgebraicGeometry.extPower`: `n`-th sheafified exterior power `⋀^n M` in `X.Modules`.
* `PaperLib.AlgebraicGeometry.ext2`: second sheafified exterior power `⋀² M` in `X.Modules`.
* `PaperLib.AlgebraicGeometry.sheafWedge`: the sheafified wedge section `m 0 ∧ ... ∧ m (n - 1)` in
  `Γ(extPower n M, U)`.
* `PaperLib.AlgebraicGeometry.isoUnitOfLeNonvanishingLocus`: isomorphism `𝟙_ X.Modules ≅ M` from
  a global section of an invertible sheaf `M` whose nonvanishing locus is `⊤`.
* `PaperLib.AlgebraicGeometry.rationalDetHom`: morphism
  `⋀^n Ω¹_{S/k} ⟶ Scheme.rationalFunctions S` induced by an alternating `n`-form on `Ω[k(S)⁄k]`.

## Main results

* `PaperLib.AlgebraicGeometry.exteriorPower_map_sheafWedge`,
  `PaperLib.AlgebraicGeometry.restrictExteriorPowerIso_hom_sheafWedge`,
  `PaperLib.AlgebraicGeometry.sheafWedge_map`: functoriality and restriction laws for `sheafWedge`.
* `PaperLib.AlgebraicGeometry.span_D_of_isLocalization` and
  `PaperLib.AlgebraicGeometry.kaehler_mvPolynomial_aeval`: Kähler differential spanning under
  localization and polynomial chain rule.
* `PaperLib.AlgebraicGeometry.le_nonvanishingLocus_of_openImmersion_chart` and
  `PaperLib.AlgebraicGeometry.le_nonvanishingLocus_of_openImmersion_chart_pair`: local
  nonvanishing criteria on open immersions from affine charts.
* `PaperLib.AlgebraicGeometry.exists_detForm`,
  `PaperLib.AlgebraicGeometry.rationalDetHom_app_sheafWedge`, and
  `PaperLib.AlgebraicGeometry.rationalDetHom_app_injective`: existence of nonzero alternating
  `n`-forms on integral smooth schemes of relative dimension `n` and injectivity of
  `rationalDetHom`.
* `PaperLib.AlgebraicGeometry.alt2_add_left`, `PaperLib.AlgebraicGeometry.alt2_add_right`,
  `PaperLib.AlgebraicGeometry.alt2_smul_left`, `PaperLib.AlgebraicGeometry.alt2_smul_right`,
  `PaperLib.AlgebraicGeometry.alt2_self`, `PaperLib.AlgebraicGeometry.alt2_swap`: multilinearity
  and alternating identities for alternating `2`-forms.

## References

* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer-Verlag, 1977,
  Ch. II, §8.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002, Ch. 6.

## Tags

Kähler differentials, exterior power, nonvanishing locus, invertible sheaf, rational functions
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace PaperLib.AlgebraicGeometry

section SheafWedge

universe u

/-- Convenience abbreviation for the `n`-th sheafified exterior power `⋀^n M` as an object of
`X.Modules`. -/
noncomputable abbrev extPower {X : Scheme.{u}} (n : ℕ) (M : X.Modules) : X.Modules :=
  (SheafOfModules.exteriorPower X.sheaf n).obj M

/-- Convenience abbreviation for the second exterior power `⋀² M` as an object of `X.Modules`. -/
noncomputable abbrev ext2 {X : Scheme.{u}} (M : X.Modules) : X.Modules :=
  extPower 2 M

/-- The sheafified wedge section `m 0 ∧ ... ∧ m (n - 1)` in `Γ(extPower n M, U)` for
`m : Fin n → Γ(M, U)`. -/
noncomputable def sheafWedge {X : Scheme.{u}} (n : ℕ) (M : X.Modules) (U : X.Opens)
    (m : Fin n → Γ(M, U)) : Γ(extPower n M, U) :=
  (SheafOfModules.exteriorPowerIso n M).inv.val.app (op U)
    (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
      ((PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) n).obj M.val)).app (op U)
      (ModuleCat.exteriorPower.mk
        (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)) m))

/-- Functoriality of `SheafOfModules.exteriorPower` on `sheafWedge`. -/
theorem exteriorPower_map_sheafWedge {X : Scheme.{u}} (n : ℕ) {M N : X.Modules}
    (φ : M ⟶ N) (U : X.Opens) (m : Fin n → Γ(M, U)) :
    ((SheafOfModules.exteriorPower X.sheaf n).map φ).val.app (op U) (sheafWedge n M U m) =
      sheafWedge n N U (fun i ↦ φ.val.app (op U) (m i)) :=
  SheafOfModules.exteriorPower_map_val_app_mk (R := X.sheaf) n φ (op U) m

/-- Compatibility of `restrictExteriorPowerIso` with `sheafWedge` along an open immersion. -/
theorem restrictExteriorPowerIso_hom_sheafWedge {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (n : ℕ) (M : Y.Modules) (U : X.Opens) (m : Fin n → Γ(M, f ''ᵁ U)) :
    ((restrictExteriorPowerIso f n).hom.app M).val.app (op U)
        (sheafWedge n (M.restrict f) U m) =
      sheafWedge n M (f ''ᵁ U) m := by
  rw [restrictExteriorPowerIso_hom_app]
  exact SheafOfModules.pushforwardExteriorPowerComparison_app_val_app_mk
    (Scheme.Modules.restrictRingCatSheafHom f) n M (op U) m

/-- Restriction of a `sheafWedge` section along an inclusion of open subsets acts componentwise. -/
@[simp] theorem sheafWedge_map {X : Scheme.{u}} (n : ℕ) (M : X.Modules) {U V : X.Opens}
    (i : V ⟶ U) (m : Fin n → Γ(M, U)) :
    (extPower n M).presheaf.map i.op (sheafWedge n M U m) =
      sheafWedge n M V (fun j ↦ M.presheaf.map i.op (m j)) := by
  let P : PresheafOfModules X.ringCatSheaf.obj :=
    (PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) n).obj M.val
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let mkU := ModuleCat.exteriorPower.mk
    (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)) m
  have h1 := ConcreteCategory.congr_hom
    ((SheafOfModules.exteriorPowerIso n M).inv.val.naturality i.op).symm
    ((adj.unit.app P).app (op U) mkU)
  have h2 := congrArg ((SheafOfModules.exteriorPowerIso n M).inv.val.app (op V))
    (ConcreteCategory.congr_hom ((adj.unit.app P).naturality i.op).symm mkU)
  have h3 := congrArg
    (fun z ↦ (SheafOfModules.exteriorPowerIso n M).inv.val.app (op V)
      ((adj.unit.app P).app (op V) z))
    (PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk (R := X.presheaf) n M.val i.op m)
  exact h1.trans (h2.trans h3)

end SheafWedge

section KaehlerHelpers

/-- A generating set for `Ω[A⁄k]` maps to a generating set for `Ω[B⁄k]` under localization. -/
theorem span_D_of_isLocalization {k : Type*} {A : Type*} {B : Type*}
    [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    (M : Submonoid A) [IsLocalization M B] {s : Set A}
    (hs : Submodule.span A (KaehlerDifferential.D k A '' s) = ⊤) :
    Submodule.span B (KaehlerDifferential.D k B '' (algebraMap A B '' s)) = ⊤ := by
  have instLoc : IsLocalizedModule M (KaehlerDifferential.map k k A B) :=
    KaehlerDifferential.isLocalizedModule_map (R := k) (S := A) (T := B) M
  have hmem : ∀ η : Ω[A⁄k], KaehlerDifferential.map k k A B η ∈
      Submodule.span B (KaehlerDifferential.D k B '' (algebraMap A B '' s)) := fun η ↦ by
    have hη_top : η ∈ Submodule.span A (KaehlerDifferential.D k A '' s) := by rw [hs]; trivial
    induction hη_top using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨a, ha, rfl⟩
      rw [KaehlerDifferential.map_D]
      exact Submodule.subset_span ⟨algebraMap A B a, ⟨a, ha, rfl⟩, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [map_smul, ← algebraMap_smul B a]
      exact Submodule.smul_mem _ _ hx
  rw [eq_top_iff]
  intro ω _
  obtain ⟨⟨η, m⟩, hη⟩ := IsLocalizedModule.surj M (KaehlerDifferential.map k k A B) ω
  obtain ⟨u, hu_eq⟩ := IsLocalization.map_units B m
  have hω : ω = (↑u⁻¹ : B) • KaehlerDifferential.map k k A B η := by
    have h1 : algebraMap A B m.val • ω = KaehlerDifferential.map k k A B η := by
      rw [algebraMap_smul B m.val]; exact hη
    rw [← h1, ← hu_eq, smul_smul, Units.inv_mul, one_smul]
  rw [hω]
  exact Submodule.smul_mem _ _ (hmem η)

/-- Polynomial chain rule for Kähler differentials along an `R`-algebra map
`φ : MvPolynomial σ R →ₐ[R] B`. -/
theorem kaehler_mvPolynomial_aeval {R B σ : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [Fintype σ] (φ : MvPolynomial σ R →ₐ[R] B) (P : MvPolynomial σ R) :
    KaehlerDifferential.D R B (φ P) =
      ∑ i : σ, φ (MvPolynomial.pderiv i P) • KaehlerDifferential.D R B (φ (MvPolynomial.X i)) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hC : φ (MvPolynomial.C c) = algebraMap R B c := φ.commutes c
    rw [hC, Derivation.map_algebraMap]
    simp only [MvPolynomial.pderiv_C, map_zero, zero_smul, Finset.sum_const_zero]
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, Finset.smul_sum]
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul,
      add_smul, Finset.sum_add_distrib]
    have h1 : (∑ i : σ, (φ (MvPolynomial.pderiv i p) * φ (MvPolynomial.X j)) •
        KaehlerDifferential.D R B (φ (MvPolynomial.X i))) =
        ∑ i : σ, φ (MvPolynomial.X j) •
          (φ (MvPolynomial.pderiv i p) • KaehlerDifferential.D R B (φ (MvPolynomial.X i))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, mul_smul]
    have h2 : (∑ i : σ, (φ p * φ (if j = i then (1 : MvPolynomial σ R) else 0)) •
        KaehlerDifferential.D R B (φ (MvPolynomial.X i))) =
        φ p • KaehlerDifferential.D R B (φ (MvPolynomial.X j)) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [hij.symm]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    rw [h1, h2, add_comm]

end KaehlerHelpers

section NonvanishingCharts

universe u

private lemma span_exteriorPower_mk_eq_top {B : Type*} [CommRing B] {M : Type*} [AddCommGroup M]
    [Module B M] (n : ℕ) (v : Fin n → M) (hspan : Submodule.span B (Set.range v) = ⊤) :
    Submodule.span B
      ({ModuleCat.exteriorPower.mk (M := ModuleCat.of B M) v} :
        Set ((ModuleCat.of B M).exteriorPower n)) = ⊤ := by
  let ι := exteriorPower.ιMulti B n (M := M)
  let S₀ : Submodule B (⋀[B]^n M) := Submodule.span B ({ι v} : Set (⋀[B]^n M))
  change S₀ = ⊤
  rw [eq_top_iff]
  refine le_trans (le_of_eq (exteriorPower.ιMulti_span B n (M := M)).symm)
    (Submodule.span_le.mpr ?_)
  rintro _ ⟨w, rfl⟩
  have hmem (j : Fin n) : ∃ c : Fin n → B, ∑ i : Fin n, c i • v i = w j := by
    have hj : w j ∈ Submodule.span B (Set.range v) := by rw [hspan]; trivial
    exact (Submodule.mem_span_range_iff_exists_fun B).mp hj
  choose c hc using hmem
  have hw : w = fun j ↦ ∑ i : Fin n, c j i • v i := funext fun j ↦ (hc j).symm
  have hsum : ι w = ∑ r : Fin n → Fin n, ι (fun j ↦ c j (r j) • v (r j)) := by
    rw [hw]
    exact ι.toMultilinearMap.map_sum (fun j i ↦ c j i • v i)
  rw [hsum]
  refine Submodule.sum_mem S₀ fun r _ ↦ ?_
  have hsmul : ι (fun j ↦ c j (r j) • v (r j)) = (∏ j : Fin n, c j (r j)) • ι (v ∘ r) := by
    simpa using ι.toMultilinearMap.map_smul_univ (fun j ↦ c j (r j)) (v ∘ r)
  rw [hsmul]
  by_cases hinj : Function.Injective r
  · let σ : Equiv.Perm (Fin n) :=
      Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr ⟨hinj, rfl⟩)
    change (∏ j : Fin n, c j (r j)) • ι (v ∘ ⇑σ) ∈ S₀
    rw [ι.map_perm v σ]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
    · rw [hσ, one_smul]
      exact Submodule.smul_mem S₀ _ (Submodule.subset_span rfl)
    · rw [hσ, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul, smul_neg]
      exact S₀.neg_mem (Submodule.smul_mem S₀ _ (Submodule.subset_span rfl))
  · have hne_pair : ∃ i j : Fin n, r i = r j ∧ i ≠ j := by
      simpa [Function.Injective, not_forall, exists_prop] using hinj
    obtain ⟨i, j, hr, hij⟩ := hne_pair
    have hzero : ι (v ∘ r) = 0 := ι.map_eq_zero_of_eq (v ∘ r) (by simp [hr]) hij
    rw [hzero, smul_zero]
    exact S₀.zero_mem

/-- Local nonvanishing criterion: if `j : W.toScheme ⟶ S` is an open immersion over `Spec k` from
an open `W` of `Spec B`, `{D (v i) | i : Fin n}` spans `Ω[B⁄k]`, and `u ∈ Bˣ`, then
`u_sec • (d (v_sec 0) ∧ ... ∧ d (v_sec (n - 1)))` is nowhere vanishing on `j ''ᵁ ⊤`. -/
theorem le_nonvanishingLocus_of_openImmersion_chart
    {k : Type u} [CommRing k] {S : Scheme.{u}} [S.Over (Spec (.of k))] (n : ℕ)
    [SheafOfModules.isInvertible S (extPower n (S.relativeDifferentials k))]
    {B : Type u} [CommRing B] [Algebra k B]
    (W : (Spec (.of B)).Opens)
    (j : W.toScheme ⟶ S) [IsOpenImmersion j]
    (hj_over : j ≫ (S ↘ Spec (.of k)) =
      W.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k B)))
    (v : Fin n → B) (u : Bˣ)
    (hspan : Submodule.span B (Set.range (fun i ↦ KaehlerDifferential.D k B (v i))) = ⊤) :
    let toSec : B →+* Γ(S, j ''ᵁ ⊤) :=
      ((j.appIso ⊤).inv.hom.comp (W.ι.appIso ⊤).hom.hom).comp
        (((Spec (.of B)).presheaf.map (homOfLE le_top).op).hom.comp
          (Scheme.ΓSpecIso (.of B)).inv.hom)
    j ''ᵁ ⊤ ≤ (extPower n (S.relativeDifferentials k)).nonvanishingLocus
      (toSec u • sheafWedge n (S.relativeDifferentials k) (j ''ᵁ ⊤)
        (fun i ↦ (S.universalDerivation k).d (toSec (v i)))) := by
  intro toSec
  let instOverB : (Spec (.of B)).Over (Spec (.of k)) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap k B))⟩
  let instOverW : W.toScheme.Over (Spec (.of k)) :=
    ⟨W.ι ≫ (Spec (.of B) ↘ Spec (.of k))⟩
  have instJOver : j.IsOver (Spec (.of k)) := ⟨hj_over⟩
  have instWOver : W.ι.IsOver (Spec (.of k)) := ⟨rfl⟩
  let Ωn : S.Modules := extPower n (S.relativeDifferentials k)
  let M_B : ModuleCat.{u} (CommRingCat.of B) := ModuleCat.of B Ω[B⁄k]
  let e : Ωn.restrict j ≅ (tilde (M_B.exteriorPower n)).restrict W.ι :=
    ((restrictExteriorPowerIso j n).symm.app (S.relativeDifferentials k)) ≪≫
    ((SheafOfModules.exteriorPower W.toScheme.sheaf n).mapIso
      (relativeDifferentialsRestrictIso k j)) ≪≫
    ((SheafOfModules.exteriorPower W.toScheme.sheaf n).mapIso
      (relativeDifferentialsRestrictIso k W.ι).symm) ≪≫
    ((restrictExteriorPowerIso W.ι n).app ((Spec (.of B)).relativeDifferentials k)) ≪≫
    ((Scheme.Modules.restrictFunctor W.ι).mapIso
      ((SheafOfModules.exteriorPower (Spec (.of B)).sheaf n).mapIso
        (relativeDifferentialsSpecIso k (.of B)))) ≪≫
    ((Scheme.Modules.restrictFunctor W.ι).mapIso (tildeExteriorPowerIso n M_B).symm)
  let s₀ : Γ(Ωn, j ''ᵁ ⊤) :=
    sheafWedge n (S.relativeDifferentials k) (j ''ᵁ ⊤)
      (fun i ↦ (S.universalDerivation k).d (toSec (v i)))
  have hsec_eq : e.hom.app ⊤ s₀ =
      tilde.toOpen (M_B.exteriorPower n) (W.ι ''ᵁ ⊤)
        (ModuleCat.exteriorPower.mk (M := M_B)
          (fun i ↦ KaehlerDifferential.D k B (v i))) := by
    have hmap_e1 :
        ((restrictExteriorPowerIso j n).inv.app (S.relativeDifferentials k)).val.app (op ⊤) s₀ =
        sheafWedge n ((S.relativeDifferentials k).restrict j) ⊤
          (fun i ↦ (S.universalDerivation k).d (toSec (v i))) := by
      have h1 : s₀ = ((restrictExteriorPowerIso j n).hom.app (S.relativeDifferentials k)).val.app
          (op ⊤) (sheafWedge n ((S.relativeDifferentials k).restrict j) ⊤
            (fun i ↦ (S.universalDerivation k).d (toSec (v i)))) :=
        (restrictExteriorPowerIso_hom_sheafWedge j n (S.relativeDifferentials k) ⊤
          (fun i ↦ (S.universalDerivation k).d (toSec (v i)))).symm
      refine (congrArg (((restrictExteriorPowerIso j n).inv.app
        (S.relativeDifferentials k)).val.app (op ⊤)) h1).trans ?_
      exact ConcreteCategory.congr_hom
        (congrArg (fun α ↦ α.val.app (op ⊤))
          ((restrictExteriorPowerIso j n).hom_inv_id_app (S.relativeDifferentials k))) _
    have h123 : ∀ c : B,
        (relativeDifferentialsSpecIso k (.of B)).hom.val.app (op (W.ι ''ᵁ ⊤))
          ((relativeDifferentialsRestrictIso k W.ι).inv.app ⊤
            ((relativeDifferentialsRestrictIso k j).hom.app ⊤
              ((S.universalDerivation k).d (toSec c)))) =
          tilde.toOpen M_B (W.ι ''ᵁ ⊤) (KaehlerDifferential.D k B c) := fun c ↦ by
      rw [relativeDifferentialsRestrictIso_hom_app_d, relativeDifferentialsRestrictIso_inv_app_d]
      have hc : (W.ι.appIso ⊤).inv ((j.appIso ⊤).hom (toSec c)) =
          ((Spec (.of B)).presheaf.map (homOfLE le_top).op).hom
            ((Scheme.ΓSpecIso (.of B)).inv.hom c) := by
        change (W.ι.appIso ⊤).inv ((j.appIso ⊤).hom
          ((j.appIso ⊤).inv ((W.ι.appIso ⊤).hom _))) = _
        rw [← ConcreteCategory.comp_apply (j.appIso ⊤).inv, Iso.inv_hom_id,
          ConcreteCategory.id_apply, ← ConcreteCategory.comp_apply (W.ι.appIso ⊤).hom,
          Iso.hom_inv_id, ConcreteCategory.id_apply]; rfl
      rw [hc]
      exact relativeDifferentialsSpecIso_hom_app_d k (.of B) (W.ι ''ᵁ ⊤) c
    have hstep2 := exteriorPower_map_sheafWedge n (relativeDifferentialsRestrictIso k j).hom ⊤
      (fun i ↦ (S.universalDerivation k).d (toSec (v i)))
    have hstep3 := exteriorPower_map_sheafWedge n (relativeDifferentialsRestrictIso k W.ι).inv ⊤
      (fun i ↦ (relativeDifferentialsRestrictIso k j).hom.val.app (op ⊤)
        ((S.universalDerivation k).d (toSec (v i))))
    have hstep4 := restrictExteriorPowerIso_hom_sheafWedge W.ι n
      ((Spec (.of B)).relativeDifferentials k) ⊤
      (fun i ↦ (relativeDifferentialsRestrictIso k W.ι).inv.val.app (op ⊤)
        ((relativeDifferentialsRestrictIso k j).hom.val.app (op ⊤)
          ((S.universalDerivation k).d (toSec (v i)))))
    have hstep5 := exteriorPower_map_sheafWedge n (relativeDifferentialsSpecIso k (.of B)).hom
      (W.ι ''ᵁ ⊤)
      (fun i ↦ (relativeDifferentialsRestrictIso k W.ι).inv.val.app (op ⊤)
        ((relativeDifferentialsRestrictIso k j).hom.val.app (op ⊤)
          ((S.universalDerivation k).d (toSec (v i)))))
    have hfun : (fun i : Fin n ↦
        (relativeDifferentialsSpecIso k (.of B)).hom.val.app (op (W.ι ''ᵁ ⊤))
          ((relativeDifferentialsRestrictIso k W.ι).inv.val.app (op ⊤)
            ((relativeDifferentialsRestrictIso k j).hom.val.app (op ⊤)
              ((S.universalDerivation k).d (toSec (v i)))))) =
        fun i : Fin n ↦ tilde.toOpen M_B (W.ι ''ᵁ ⊤) (KaehlerDifferential.D k B (v i)) :=
      funext fun i ↦ h123 (v i)
    have hstep6 : (tildeExteriorPowerIso n M_B).inv.val.app (op (W.ι ''ᵁ ⊤))
        (sheafWedge n (tilde M_B) (W.ι ''ᵁ ⊤)
          (fun i ↦ tilde.toOpen M_B (W.ι ''ᵁ ⊤) (KaehlerDifferential.D k B (v i)))) =
        tilde.toOpen (M_B.exteriorPower n) (W.ι ''ᵁ ⊤)
          (ModuleCat.exteriorPower.mk (M := M_B)
            (fun i ↦ KaehlerDifferential.D k B (v i))) :=
      tildeExteriorPowerIso_inv_toOpen_mk n M_B (W.ι ''ᵁ ⊤)
        (fun i ↦ KaehlerDifferential.D k B (v i))
    have h54321 :=
      (congrArg _ (congrArg _ (congrArg _ (congrArg _ hmap_e1)))).trans
      ((congrArg _ (congrArg _ (congrArg _ hstep2))).trans
      ((congrArg _ (congrArg _ hstep3)).trans
      ((congrArg _ hstep4).trans hstep5)))
    exact (congrArg ((tildeExteriorPowerIso n M_B).inv.val.app (op (W.ι ''ᵁ ⊤)))
      (h54321.trans (congrArg (sheafWedge n (tilde M_B) (W.ι ''ᵁ ⊤)) hfun))).trans hstep6
  have hbase : j ''ᵁ ⊤ ≤ Ωn.nonvanishingLocus s₀ := by
    rintro _ ⟨q, -, rfl⟩
    have hq_mem : j q ∈ j ''ᵁ ⊤ := ⟨q, trivial, rfl⟩
    change j q ∈ Ωn.nonvanishingLocus s₀
    rw [Scheme.Modules.mem_nonvanishingLocus_iff_of_mem hq_mem,
      Submodule.span_singleton_eq_top_iff]
    intro m
    obtain ⟨U_m, hqUm, m₀, rfl⟩ := Ωn.presheaf.exists_germ_eq m
    let N : ModuleCat.{u} (CommRingCat.of B) := M_B.exteriorPower n
    let w : N := ModuleCat.exteriorPower.mk (M := M_B)
      (fun i ↦ KaehlerDifferential.D k B (v i))
    let V : W.toScheme.Opens := j ⁻¹ᵁ U_m
    have hqV : q ∈ V := hqUm
    have hV_le : j ''ᵁ V ≤ U_m := by rintro _ ⟨r, hr, rfl⟩; exact hr
    let m₁ : Γ(Ωn, j ''ᵁ V) := Ωn.presheaf.map (homOfLE hV_le).op m₀
    let n₁ : Γ(tilde N, W.ι ''ᵁ V) :=
      ((tilde N).restrictAppIso W.ι V).hom (e.hom.app V ((Ωn.restrictAppIso j V).inv m₁))
    have hqV1 : q.val ∈ W.ι ''ᵁ V := ⟨q, hqV, rfl⟩
    let qB : PrimeSpectrum.Top B := q.val
    obtain ⟨⟨ω, ⟨f, hf⟩⟩, hω⟩ := IsLocalizedModule.surj qB.asIdeal.primeCompl
      (StructureSheaf.toStalkₗ B N qB) ((tilde N).presheaf.germ (W.ι ''ᵁ V) q.val hqV1 n₁)
    have hω_span : ω ∈ Submodule.span B ({w} : Set N) := by
      rw [span_exteriorPower_mk_eq_top n _ hspan]; trivial
    obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp hω_span
    let toSpec (U : (Spec (.of B)).Opens) (r : B) : Γ(Spec (.of B), U) :=
      (Spec (.of B)).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso (.of B)).inv r)
    let toBStalk (z : (tilde N).presheaf.stalk q.val) :
        ↑(TopCat.Presheaf.stalk (moduleStructurePresheaf B N).presheaf qB) := z
    have hsmul_toSpec (r : B) (z : (tilde N).presheaf.stalk q.val) :
        ((Spec (.of B)).presheaf.germ (W.ι ''ᵁ V) q.val hqV1 (toSpec (W.ι ''ᵁ V) r) • z :
          ↑(TopCat.Presheaf.stalk (moduleStructurePresheaf B N).presheaf qB)) =
          r • toBStalk z := by
      have h1 : (Spec (.of B)).presheaf.germ (W.ι ''ᵁ V) q.val hqV1 (toSpec (W.ι ''ᵁ V) r) =
          (Spec (.of B)).presheaf.germ ⊤ q.val trivial ((Scheme.ΓSpecIso (.of B)).inv r) :=
        TopCat.Presheaf.germ_res_apply (Spec (.of B)).presheaf (homOfLE le_top) q.val hqV1 _
      rw [h1]; rfl
    have htoSpec_res {U₁ U₂ : (Spec (.of B)).Opens} (i : U₁ ⟶ U₂) (r : B) :
        (Spec (.of B)).presheaf.map i.op (toSpec U₂ r) = toSpec U₁ r := by
      dsimp only [toSpec]
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      exact congrArg (fun α ↦ (Spec (.of B)).presheaf.map α _) (Subsingleton.elim _ _)
    let s₀T : Γ(tilde N, W.ι ''ᵁ ⊤) :=
      ((tilde N).restrictAppIso W.ι ⊤).hom (e.hom.app ⊤ ((Ωn.restrictAppIso j ⊤).inv s₀))
    let s₀V : Γ(tilde N, W.ι ''ᵁ V) :=
      (tilde N).presheaf.map (W.ι.opensFunctor.map (homOfLE le_top)).op s₀T
    have hgerm_eq :
        (tilde N).presheaf.germ (W.ι ''ᵁ V) q.val hqV1 (toSpec (W.ι ''ᵁ V) f • n₁) =
        (tilde N).presheaf.germ (W.ι ''ᵁ V) q.val hqV1 (toSpec (W.ι ''ᵁ V) c₀ • s₀V) := by
      rw [Scheme.Modules.germ_smul, Scheme.Modules.germ_smul, hsmul_toSpec, hsmul_toSpec,
        TopCat.Presheaf.germ_res_apply]
      have hL : f • toBStalk ((tilde N).presheaf.germ (W.ι ''ᵁ V) q.val hqV1 n₁) =
          StructureSheaf.toStalkₗ B N qB ω := hω
      have hR : toBStalk
          ((tilde N).presheaf.germ (W.ι ''ᵁ ⊤) q.val ⟨q, trivial, rfl⟩ s₀T) =
          StructureSheaf.toStalkₗ B N qB w :=
        (congrArg ((tilde N).presheaf.germ (W.ι ''ᵁ ⊤) q.val ⟨q, trivial, rfl⟩)
          (hsec_eq : s₀T = (tilde N).presheaf.map (homOfLE (le_top : W.ι ''ᵁ ⊤ ≤ ⊤)).op
            (tilde.toOpen N ⊤ w))).trans
          (TopCat.Presheaf.germ_res_apply (tilde N).presheaf
            (homOfLE (le_top : W.ι ''ᵁ ⊤ ≤ ⊤)) q.val ⟨q, trivial, rfl⟩
            (tilde.toOpen N ⊤ w))
      rw [hL, hR, ← (StructureSheaf.toStalkₗ B N qB).map_smul c₀ w, hc₀]
    obtain ⟨U', hqU', i₁, i₂, hi⟩ :=
      TopCat.Presheaf.germ_eq (tilde N).presheaf q.val hqV1 hqV1 _ _ hgerm_eq
    rw [Subsingleton.elim i₂ i₁] at hi
    let V' : W.toScheme.Opens := W.ι ⁻¹ᵁ U'
    have hqV' : q ∈ V' := hqU'
    have hV'V : V' ≤ V := fun r hr ↦ by
      obtain ⟨r', hr', hrr'⟩ := i₁.le hr; rwa [← W.ι.isOpenEmbedding.injective hrr']
    have hV'_leU' : W.ι ''ᵁ V' ≤ U' := by rintro _ ⟨r, hr, rfl⟩; exact hr
    let kV' : W.ι ''ᵁ V' ⟶ W.ι ''ᵁ V := homOfLE hV'_leU' ≫ i₁
    have hi' := congrArg ((tilde N).presheaf.map (homOfLE hV'_leU').op) hi
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp] at hi'
    have hmap_k : ((tilde N).presheaf.map kV'.op) (toSpec (W.ι ''ᵁ V) f • n₁) =
        ((tilde N).presheaf.map kV'.op) (toSpec (W.ι ''ᵁ V) c₀ • s₀V) := hi'
    rw [(tilde N).map_smul, (tilde N).map_smul, htoSpec_res, htoSpec_res] at hmap_k
    have hres_nat {U₁ : W.toScheme.Opens} (hU₁ : V' ≤ U₁) (m : Γ(Ωn, j ''ᵁ U₁)) :
        (tilde N).presheaf.map (homOfLE (Scheme.Hom.image_mono W.ι hU₁)).op
            (((tilde N).restrictAppIso W.ι U₁).hom
              (e.hom.app U₁ ((Ωn.restrictAppIso j U₁).inv m))) =
          ((tilde N).restrictAppIso W.ι V').hom (e.hom.app V' ((Ωn.restrictAppIso j V').inv
            (Ωn.presheaf.map (homOfLE (Scheme.Hom.image_mono j hU₁)).op m))) :=
      (Scheme.Modules.map_restrictAppIso_hom_apply W.ι (tilde N) (homOfLE hU₁).op _).symm.trans
        (congrArg ((tilde N).restrictAppIso W.ι V').hom
          ((ConcreteCategory.congr_hom (e.hom.val.naturality (homOfLE hU₁).op).symm _).trans
            (congrArg (e.hom.app V')
              (Scheme.Modules.restrictAppIso_inv_map_apply j Ωn (homOfLE hU₁).op m).symm)))
    have hn1_res : (tilde N).presheaf.map kV'.op n₁ =
        ((tilde N).restrictAppIso W.ι V').hom (e.hom.app V' ((Ωn.restrictAppIso j V').inv
          (Ωn.presheaf.map (homOfLE (Scheme.Hom.image_mono j hV'V)).op m₁))) := by
      rw [Subsingleton.elim kV' (homOfLE (Scheme.Hom.image_mono W.ι hV'V))]
      exact hres_nat hV'V m₁
    have hs0_res : (tilde N).presheaf.map kV'.op s₀V =
        ((tilde N).restrictAppIso W.ι V').hom (e.hom.app V' ((Ωn.restrictAppIso j V').inv
          (Ωn.presheaf.map
            (homOfLE (Scheme.Hom.image_mono j (le_top : V' ≤ ⊤))).op s₀))) := by
      dsimp only [s₀V]; rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rw [Subsingleton.elim ((W.ι.opensFunctor.map (homOfLE (le_top : V ≤ ⊤))).op ≫ kV'.op)
        (homOfLE (Scheme.Hom.image_mono W.ι (le_top : V' ≤ ⊤))).op]
      exact hres_nat le_top s₀
    rw [hn1_res, hs0_res] at hmap_k
    let rW (r : B) : Γ(W.toScheme, V') := (W.ι.appIso V').hom (toSpec (W.ι ''ᵁ V') r)
    let rS (r : B) : Γ(S, j ''ᵁ V') := (j.appIso V').inv (rW r)
    have hinv_step := congrArg (fun z ↦ (Ωn.restrictAppIso j V').hom
      (e.inv.app V' (((tilde N).restrictAppIso W.ι V').inv z))) hmap_k
    simp only [Scheme.Modules.smul_restrictAppIso_inv_apply, Iso.hom_inv_id_apply,
      Scheme.Modules.Hom.app_smul, Scheme.Modules.smul_restrictAppIso_hom_apply] at hinv_step
    have heinv_id (z : Γ(Ωn.restrict j, V')) : e.inv.app V' (e.hom.app V' z) = z :=
      ConcreteCategory.congr_hom (congrArg (fun α ↦ α.app V') e.hom_inv_id) z
    rw [heinv_id, heinv_id, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply] at hinv_step
    have hqV'j : j q ∈ j ''ᵁ V' := ⟨q, hqV', rfl⟩
    have hgerm_S := congrArg (Ωn.presheaf.germ (j ''ᵁ V') (j q) hqV'j) hinv_step
    rw [Scheme.Modules.germ_smul, Scheme.Modules.germ_smul, TopCat.Presheaf.germ_res_apply,
      TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at hgerm_S
    have hgerm_appIso {Y : Scheme.{u}} (g : W.toScheme ⟶ Y) [IsOpenImmersion g]
        (s : Γ(Y, g ''ᵁ V')) :
        W.toScheme.presheaf.germ V' q hqV' ((g.appIso V').hom s) =
          g.stalkMap q (Y.presheaf.germ (g ''ᵁ V') (g q) ⟨q, hqV', rfl⟩ s) := by
      rw [g.appIso_hom V', ConcreteCategory.comp_apply,
        TopCat.Presheaf.germ_res_apply W.toScheme.presheaf (eqToHom (g.preimage_image_eq V').symm)
          q hqV' (g.app (g ''ᵁ V') s)]
      exact (ConcreteCategory.congr_hom
        (Scheme.Hom.germ_stalkMap g (g ''ᵁ V') q ⟨q, hqV', rfl⟩) s).symm
    have hf_unit : IsUnit (S.presheaf.germ (j ''ᵁ V') (j q) hqV'j (rS f)) := by
      have hj_germ : j.stalkMap q (S.presheaf.germ (j ''ᵁ V') (j q) hqV'j (rS f)) =
          W.toScheme.presheaf.germ V' q hqV' (rW f) := by
        rw [← hgerm_appIso j (rS f)]
        dsimp only [rS]; congr 1
        rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
      have hf_spec : IsUnit ((Spec (.of B)).presheaf.germ (W.ι ''ᵁ V') (W.ι q)
          ⟨q, hqV', rfl⟩ (toSpec (W.ι ''ᵁ V') f)) := by
        have hmem : W.ι q ∈ (Spec (.of B)).basicOpen ((Scheme.ΓSpecIso (.of B)).inv f) := by
          rw [basicOpen_eq_of_affine]; exact hf
        have hu : IsUnit ((Spec (.of B)).presheaf.germ ⊤ (W.ι q) trivial
            ((Scheme.ΓSpecIso (.of B)).inv f)) :=
          ((Spec (.of B)).mem_basicOpen _ (W.ι q) trivial).mp hmem
        rwa [← TopCat.Presheaf.germ_res_apply (Spec (.of B)).presheaf
          (homOfLE (le_top : W.ι ''ᵁ V' ≤ ⊤)) (W.ι q) ⟨q, hqV', rfl⟩
          ((Scheme.ΓSpecIso (.of B)).inv f)] at hu
      have huW : IsUnit (j.stalkMap q (S.presheaf.germ (j ''ᵁ V') (j q) hqV'j (rS f))) := by
        rw [hj_germ, hgerm_appIso W.ι]; exact hf_spec.map (W.ι.stalkMap q).hom
      have hu := huW.map (inv (j.stalkMap q)).hom
      rwa [← RingHom.comp_apply, ← CommRingCat.hom_comp, IsIso.hom_inv_id, CommRingCat.hom_id,
        RingHom.id_apply] at hu
    obtain ⟨uf, huf⟩ := hf_unit
    refine ⟨(↑uf⁻¹ : S.presheaf.stalk (j q)) *
      S.presheaf.germ (j ''ᵁ V') (j q) hqV'j (rS c₀), ?_⟩
    rw [mul_smul, ← hgerm_S, ← huf, smul_smul, Units.inv_mul, one_smul]
  change j ''ᵁ ⊤ ≤ Ωn.nonvanishingLocus (toSec u • s₀)
  rw [Scheme.Modules.nonvanishingLocus_smul]
  refine le_inf ?_ hbase
  have hu_unit : IsUnit (toSec u) := u.isUnit.map toSec
  rw [S.basicOpen_of_isUnit hu_unit]

/-- Pair specialization of `le_nonvanishingLocus_of_openImmersion_chart` for `n = 2` and a pair
`(a, b)` whose Kähler differentials span `Ω[B⁄k]`. -/
theorem le_nonvanishingLocus_of_openImmersion_chart_pair
    {k : Type u} [CommRing k] {S : Scheme.{u}} [S.Over (Spec (.of k))]
    [SheafOfModules.isInvertible S (ext2 (S.relativeDifferentials k))]
    {B : Type u} [CommRing B] [Algebra k B]
    (W : (Spec (.of B)).Opens)
    (j : W.toScheme ⟶ S) [IsOpenImmersion j]
    (hj_over : j ≫ (S ↘ Spec (.of k)) =
      W.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k B)))
    (a b : B) (u : Bˣ)
    (hspan : Submodule.span B
      ({KaehlerDifferential.D k B a, KaehlerDifferential.D k B b} : Set Ω[B⁄k]) = ⊤) :
    let toSec : B →+* Γ(S, j ''ᵁ ⊤) :=
      ((j.appIso ⊤).inv.hom.comp (W.ι.appIso ⊤).hom.hom).comp
        (((Spec (.of B)).presheaf.map (homOfLE le_top).op).hom.comp
          (Scheme.ΓSpecIso (.of B)).inv.hom)
    j ''ᵁ ⊤ ≤ (ext2 (S.relativeDifferentials k)).nonvanishingLocus
      (toSec u • sheafWedge 2 (S.relativeDifferentials k) (j ''ᵁ ⊤)
        ![(S.universalDerivation k).d (toSec a), (S.universalDerivation k).d (toSec b)]) := by
  intro toSec
  have hrange : Set.range (fun i : Fin 2 ↦ KaehlerDifferential.D k B (![a, b] i)) =
      {KaehlerDifferential.D k B a, KaehlerDifferential.D k B b} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  have hspan' : Submodule.span B
      (Set.range (fun i : Fin 2 ↦ KaehlerDifferential.D k B (![a, b] i))) = ⊤ := by
    rw [hrange]; exact hspan
  have h := le_nonvanishingLocus_of_openImmersion_chart (k := k) (S := S) 2 W j hj_over ![a, b] u
    hspan'
  change j ''ᵁ ⊤ ≤ (ext2 (S.relativeDifferentials k)).nonvanishingLocus
    (toSec u • sheafWedge 2 (S.relativeDifferentials k) (j ''ᵁ ⊤)
      (fun i ↦ (S.universalDerivation k).d (toSec (![a, b] i)))) at h
  have hfun : (fun i : Fin 2 ↦ (S.universalDerivation k).d (toSec (![a, b] i))) =
      ![(S.universalDerivation k).d (toSec a), (S.universalDerivation k).d (toSec b)] := by
    ext i; fin_cases i <;> rfl
  rwa [hfun] at h

/-- A global section of an invertible sheaf `M` whose nonvanishing locus is `⊤` yields an
isomorphism `𝟙_ X.Modules ≅ M`. -/
noncomputable def isoUnitOfLeNonvanishingLocus {X : Scheme.{u}} (M : X.Modules)
    [SheafOfModules.isInvertible X M] (s : Γ(M, ⊤)) (hs : ⊤ ≤ M.nonvanishingLocus s) :
    𝟙_ X.Modules ≅ M := by
  let eU (U : X.Opensᵒᵖ) : (𝟙_ X.Modules).val.obj U ≅ M.val.obj U :=
    (LinearEquiv.ofBijective
      (LinearMap.toSpanSingleton Γ(X, U.unop) Γ(M, U.unop)
        (M.presheaf.map (homOfLE le_top).op s))
      ((Scheme.Modules.le_nonvanishingLocus_iff s (𝟙 ⊤)).mp hs U.unop
        (homOfLE le_top))).toModuleIso
  let eVal : (𝟙_ X.Modules).val ≅ M.val :=
    PresheafOfModules.isoMk eU fun {U V} i ↦ by
      cases U with | op U =>
      cases V with | op V =>
      apply ConcreteCategory.hom_ext
      intro r
      let r' : Γ(X, U) := r
      have hsmul : M.presheaf.map i (r' • M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s) =
          X.presheaf.map i r' •
            M.presheaf.map i (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s) :=
        (M.val.map i).hom.map_smul r' _
      have hmap : M.presheaf.map i (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s) =
          M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s := by
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        exact congrArg (fun f ↦ M.presheaf.map f s) (Subsingleton.elim _ _)
      exact (congrArg (X.presheaf.map i r' • ·) hmap.symm).trans hsmul.symm
  exact
    { hom := ⟨eVal.hom⟩
      inv := ⟨eVal.inv⟩
      hom_inv_id := SheafOfModules.hom_ext eVal.hom_inv_id
      inv_hom_id := SheafOfModules.hom_ext eVal.inv_hom_id }

end NonvanishingCharts

section RationalDeterminant

universe u

/-- On an integral smooth scheme `S / k` of relative dimension `n`, there exists an alternating
`n`-form `detForm : AlternatingMap K Ω[K⁄k] K (Fin n)` on the function-field differentials
`Ω[K⁄k]` taking value `1` on a basis tuple. -/
theorem exists_detForm {k : Type u} [CommRing k] (n : ℕ) (S : Scheme.{u})
    [S.Over (Spec (.of k))] [IsIntegral S]
    [SmoothOfRelativeDimension n (S ↘ Spec (.of k))] :
    ∃ detForm : AlternatingMap S.functionField Ω[S.functionField⁄k] S.functionField (Fin n),
      ∃ v : Fin n → Ω[S.functionField⁄k], detForm v = 1 := by
  obtain ⟨W, hgen, hW⟩ :=
    exists_isStandardSmoothOfRelativeDimension k n (genericPoint S)
  let instAlg : Algebra k Γ(S, W) :=
    ((S.baseRingToStructurePresheaf k).app (op W.1)).hom.toAlgebra
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension n k Γ(S, W) := hW.toAlgebra
  have instSmooth : Algebra.IsStandardSmooth k Γ(S, W) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  have instNe : Nonempty W.1 := ⟨⟨genericPoint S, hgen⟩⟩
  have instDom : IsDomain Γ(S, W) := Function.Injective.isDomain
    (S.germToFunctionField W.1).hom (S.germToFunctionField_injective W.1)
  have instNontriv : Nontrivial Γ(S, W) := inferInstance
  let bA := Module.Free.chooseBasis Γ(S, W) Ω[Γ(S, W)⁄k]
  have hcard : Cardinal.mk (Module.Free.ChooseBasisIndex Γ(S, W) Ω[Γ(S, W)⁄k]) = n :=
    bA.mk_eq_rank''.trans
      (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n)
  have instFin : Finite (Module.Free.ChooseBasisIndex Γ(S, W) Ω[Γ(S, W)⁄k]) :=
    Cardinal.lt_aleph0_iff_finite.mp (hcard ▸ Cardinal.natCast_lt_aleph0)
  have hncard : Nat.card (Module.Free.ChooseBasisIndex Γ(S, W) Ω[Γ(S, W)⁄k]) = n := by
    rw [Nat.card, hcard, Cardinal.toNat_natCast]
  let eIdx : Module.Free.ChooseBasisIndex Γ(S, W) Ω[Γ(S, W)⁄k] ≃ Fin n :=
    Finite.equivFinOfCardEq hncard
  have instTower : IsScalarTower k Γ(S, W) S.functionField :=
    IsScalarTower.of_algebraMap_eq' <| by
      rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
        Scheme.baseRingToFunctionField_eq_comp_appLE k S W.1]
      change _ = (S.germToFunctionField W.1).hom.comp
        ((S.baseRingToStructurePresheaf k).app (op W.1)).hom
      rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
  have instFrac : IsFractionRing Γ(S, W) S.functionField :=
    functionField_isFractionRing_of_isAffineOpen S W.1 W.property
  have instLoc : IsLocalizedModule (nonZeroDivisors Γ(S, W))
      (KaehlerDifferential.map k k Γ(S, W) S.functionField) :=
    KaehlerDifferential.isLocalizedModule_map (R := k) (S := Γ(S, W)) (T := S.functionField)
      (nonZeroDivisors Γ(S, W))
  let b : Module.Basis (Fin n) S.functionField Ω[S.functionField⁄k] :=
    ((IsLocalizedModule.isBaseChange (nonZeroDivisors Γ(S, W)) S.functionField
      (KaehlerDifferential.map k k Γ(S, W) S.functionField)).basis bA).reindex eIdx
  exact ⟨b.det, b, b.det_self⟩

private noncomputable def rationalDetPresheafHom {k : Type u} [CommRing k] (n : ℕ)
    (S : Scheme.{u}) [S.Over (Spec (.of k))] [IsIntegral S]
    (detForm : AlternatingMap S.functionField Ω[S.functionField⁄k] S.functionField (Fin n)) :
    ((PresheafOfModulesOfCommRing.exteriorPower (R := S.presheaf) n).obj
        (S.relativeDifferentials k).val) ⟶ (Scheme.rationalFunctions S).val where
  app := fun ⟨U⟩ ↦
    let _ := Classical.propDecidable (Nonempty U)
    if hU : Nonempty U then
      let instNeU : Nonempty U := hU
      let ΩU := PresheafOfModulesOfCommRing.obj (R := S.presheaf)
        (S.relativeDifferentials k).val (op U)
      let rd : ΩU → Ω[S.functionField⁄k] := rationalDifferential k U
      have hupd [DecidableEq (Fin n)] (m : Fin n → ΩU) (j : Fin n) (z : ΩU) :
          (fun i ↦ rd (Function.update m j z i)) =
          Function.update (fun i ↦ rd (m i)) j (rd z) := by
        ext i; by_cases hi : i = j <;> simp [hi]
      ModuleCat.exteriorPower.desc
        { toFun := fun m ↦ (Scheme.rationalFunctionsEquiv U).symm (detForm (fun j ↦ rd (m j)))
          map_update_add' := fun m j x y ↦ by
            have hadd : rd (x + y) = rd x + rd y := (rationalDifferential k U).map_add x y
            have hd : detForm (fun i ↦ rd (Function.update m j (x + y) i)) =
                detForm (fun i ↦ rd (Function.update m j x i)) +
                detForm (fun i ↦ rd (Function.update m j y i)) :=
              ((congrArg detForm (hupd m j (x + y))).trans
                ((congrArg (fun z ↦ detForm (Function.update (fun i ↦ rd (m i)) j z))
                  hadd).trans
                  (detForm.map_update_add (fun i ↦ rd (m i)) j (rd x) (rd y)))).trans
                (congrArg₂ (· + ·) (congrArg detForm (hupd m j x)).symm
                  (congrArg detForm (hupd m j y)).symm)
            exact (congrArg (Scheme.rationalFunctionsEquiv U).symm hd).trans (map_add _ _ _)
          map_update_smul' := fun m j r x ↦ by
            have hsmul : rd (r • x) = S.germToFunctionField U r • rd x :=
              (rationalDifferential k U).map_smul r x
            have hd : detForm (fun i ↦ rd (Function.update m j (r • x) i)) =
                S.germToFunctionField U r • detForm (fun i ↦ rd (Function.update m j x i)) :=
              ((congrArg detForm (hupd m j (r • x))).trans
                ((congrArg (fun z ↦ detForm (Function.update (fun i ↦ rd (m i)) j z))
                  hsmul).trans
                  (detForm.map_update_smul (fun i ↦ rd (m i)) j
                    (S.germToFunctionField U r) (rd x)))).trans
                (congrArg (S.germToFunctionField U r • ·) (congrArg detForm (hupd m j x)).symm)
            exact (congrArg (Scheme.rationalFunctionsEquiv U).symm hd).trans
              ((Scheme.rationalFunctionsEquiv U).symm.map_smul r _)
          map_eq_zero_of_eq' := fun m i j hij hne ↦ by
            rw [detForm.map_eq_zero_of_eq _ (congrArg rd hij) hne, map_zero]; rfl }
    else 0
  naturality {U V} i := by
    cases U with | op U =>
    cases V with | op V =>
    let _ := Classical.propDecidable (Nonempty U)
    let _ := Classical.propDecidable (Nonempty V)
    by_cases hV : Nonempty V
    · let instNeV : Nonempty V := hV
      have hU : Nonempty U :=
        ⟨⟨(Classical.choice hV).val, i.unop.le (Classical.choice hV).property⟩⟩
      let instNeU : Nonempty U := hU
      simp only [hU, hV, ↓reduceDIte]
      apply ModuleCat.exteriorPower.hom_ext
      ext m
      have hmap : (((PresheafOfModulesOfCommRing.exteriorPower (R := S.presheaf) n).obj
            (S.relativeDifferentials k).val).map i)
          (ModuleCat.exteriorPower.mk
            (M := PresheafOfModulesOfCommRing.obj (R := S.presheaf)
              (S.relativeDifferentials k).val (op U)) m) =
          ModuleCat.exteriorPower.mk
            (M := PresheafOfModulesOfCommRing.obj (R := S.presheaf)
              (S.relativeDifferentials k).val (op V))
            (fun j ↦ (S.relativeDifferentials k).presheaf.map i (m j)) :=
        PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk (R := S.presheaf)
          n (S.relativeDifferentials k).val i m
      refine (ModuleCat.AlternatingMap.postcomp_apply _ _ m).trans ?_
      refine Eq.trans ?_ (ModuleCat.AlternatingMap.postcomp_apply _ _ m).symm
      refine (ModuleCat.comp_apply _ _ _).trans (Eq.trans ?_ (ModuleCat.comp_apply _ _ _).symm)
      refine (congrArg _ hmap).trans ?_
      refine (ModuleCat.exteriorPower.desc_mk (R := S.presheaf.obj (op V)) _ _).trans ?_
      refine Eq.trans ?_ (congrArg ((Scheme.rationalFunctions S).presheaf.map i)
        (ModuleCat.exteriorPower.desc_mk (R := S.presheaf.obj (op U)) _ m)).symm
      apply (Scheme.rationalFunctionsEquiv V).injective
      refine (LinearEquiv.apply_symm_apply (Scheme.rationalFunctionsEquiv V) _).trans ?_
      refine (congrArg detForm (funext fun j ↦ rationalDifferential_map k i.unop (m j))).trans ?_
      exact ((Scheme.rationalFunctionsEquiv_map i.unop _).trans
        (LinearEquiv.apply_symm_apply (Scheme.rationalFunctionsEquiv U) _)).symm
    · apply ConcreteCategory.hom_ext
      intro x
      exact TopCat.Presheaf.section_ext
        ⟨(Scheme.rationalFunctions S).presheaf, (Scheme.rationalFunctions S).isSheaf⟩
        V _ _ fun y hy ↦ (hV ⟨⟨y, hy⟩⟩).elim

/-- Morphism `⋀^n Ω¹_{S/k} ⟶ 𝒦_S` induced by an alternating `n`-form `detForm` on
`Ω[k(S)⁄k]`. -/
noncomputable def rationalDetHom {k : Type u} [CommRing k] (n : ℕ) (S : Scheme.{u})
    [S.Over (Spec (.of k))] [IsIntegral S]
    (detForm : AlternatingMap S.functionField Ω[S.functionField⁄k] S.functionField (Fin n)) :
    extPower n (S.relativeDifferentials k) ⟶ Scheme.rationalFunctions S :=
  (SheafOfModules.exteriorPowerIso n (S.relativeDifferentials k)).hom ≫
    ((PresheafOfModules.sheafificationAdjunction (𝟙 S.ringCatSheaf.obj)).homEquiv
      ((PresheafOfModulesOfCommRing.exteriorPower (R := S.presheaf) n).obj
        (S.relativeDifferentials k).val)
      (Scheme.rationalFunctions S)).symm (rationalDetPresheafHom n S detForm)

/-- Evaluation of `rationalDetHom` on a `sheafWedge` section over a nonempty open `U`. -/
theorem rationalDetHom_app_sheafWedge {k : Type u} [CommRing k] (n : ℕ) (S : Scheme.{u})
    [S.Over (Spec (.of k))] [IsIntegral S]
    (detForm : AlternatingMap S.functionField Ω[S.functionField⁄k] S.functionField (Fin n))
    (U : S.Opens) [hU : Nonempty U] (m : Fin n → Γ(S.relativeDifferentials k, U)) :
    Scheme.rationalFunctionsEquiv U
        ((rationalDetHom n S detForm).app U (sheafWedge n (S.relativeDifferentials k) U m)) =
      detForm (fun j ↦ rationalDifferential k U (m j)) := by
  let Ω1 := S.relativeDifferentials k
  let P : PresheafOfModules S.ringCatSheaf.obj :=
    (PresheafOfModulesOfCommRing.exteriorPower (R := S.presheaf) n).obj Ω1.val
  let Ksheaf : SheafOfModules S.ringCatSheaf := Scheme.rationalFunctions S
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 S.ringCatSheaf.obj)
  let pHom : P ⟶ Ksheaf.val := rationalDetPresheafHom n S detForm
  have heval : (rationalDetHom n S detForm).app U (sheafWedge n Ω1 U m) =
      (Scheme.rationalFunctionsEquiv U).symm
        (detForm (fun j ↦ rationalDifferential k U (m j))) := by
    have hiso : (SheafOfModules.exteriorPowerIso n Ω1).hom.val.app (op U)
        ((SheafOfModules.exteriorPowerIso n Ω1).inv.val.app (op U)
          ((adj.unit.app P).app (op U)
            (ModuleCat.exteriorPower.mk
              (M := PresheafOfModulesOfCommRing.obj (R := S.presheaf) Ω1.val (op U)) m))) =
        (adj.unit.app P).app (op U)
          (ModuleCat.exteriorPower.mk
            (M := PresheafOfModulesOfCommRing.obj (R := S.presheaf) Ω1.val (op U)) m) :=
      ConcreteCategory.congr_hom
        (congrArg (fun α ↦ α.val.app (op U))
          (SheafOfModules.exteriorPowerIso n Ω1).inv_hom_id) _
    have hcomp : (rationalDetHom n S detForm).app U (sheafWedge n Ω1 U m) =
        ((adj.homEquiv P Ksheaf).symm pHom).val.app (op U)
          ((adj.unit.app P).app (op U)
            (ModuleCat.exteriorPower.mk
              (M := PresheafOfModulesOfCommRing.obj (R := S.presheaf) Ω1.val (op U)) m)) :=
      congrArg (((adj.homEquiv P Ksheaf).symm pHom).val.app (op U)) hiso
    have hunit : adj.unit.app P ≫
        ((SheafOfModules.forget S.ringCatSheaf ⋙
          PresheafOfModules.restrictScalars (𝟙 S.ringCatSheaf.obj)).map
          ((adj.homEquiv P Ksheaf).symm pHom)) = pHom :=
      Equiv.apply_symm_apply (adj.homEquiv P Ksheaf) pHom
    have hunitU := ConcreteCategory.congr_hom (congrArg (fun α ↦ α.app (op U)) hunit)
      (ModuleCat.exteriorPower.mk
        (M := PresheafOfModulesOfCommRing.obj (R := S.presheaf) Ω1.val (op U)) m)
    have hpapp : pHom.app (op U) (ModuleCat.exteriorPower.mk
        (M := PresheafOfModulesOfCommRing.obj (R := S.presheaf) Ω1.val (op U)) m) =
        (Scheme.rationalFunctionsEquiv U).symm
          (detForm (fun j ↦ rationalDifferential k U (m j))) := by
      dsimp only [pHom, rationalDetPresheafHom]
      simp only [hU, ↓reduceDIte]
      exact ModuleCat.exteriorPower.desc_mk (R := S.presheaf.obj (op U)) _ m
    exact hcomp.trans (hunitU.trans hpapp)
  rw [heval, LinearEquiv.apply_symm_apply]

/-- If `detForm` is nonzero on some open section, then `rationalDetHom n S detForm` is injective
on every open subset `U` when `⋀^n Ω¹_{S/k}` is invertible on an integral scheme `S`. -/
theorem rationalDetHom_app_injective {k : Type u} [CommRing k] (n : ℕ) (S : Scheme.{u})
    [S.Over (Spec (.of k))] [IsIntegral S]
    (detForm : AlternatingMap S.functionField Ω[S.functionField⁄k] S.functionField (Fin n))
    [SheafOfModules.isInvertible S (extPower n (S.relativeDifferentials k))]
    (W₀ : S.Opens) [Nonempty W₀]
    (w₀ : Γ(extPower n (S.relativeDifferentials k), W₀))
    (hw₀ : (rationalDetHom n S detForm).app W₀ w₀ ≠ 0) (U : S.Opens) :
    Function.Injective ((rationalDetHom n S detForm).app U) := by
  let Ωn : S.Modules := extPower n (S.relativeDifferentials k)
  let φ := rationalDetHom n S detForm
  intro s₁ s₂ hEq
  have hsub : φ.app U (s₁ - s₂) = 0 := by rw [map_sub, hEq, sub_self]
  suffices h0 : s₁ - s₂ = 0 from sub_eq_zero.mp h0
  refine TopCat.Presheaf.section_ext ⟨Ωn.presheaf, Ωn.isSheaf⟩ U _ 0 fun x hx ↦ ?_
  obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization Ωn x
  let UV : S.Opens := U ⊓ V
  have hxUV : x ∈ UV := ⟨hx, hxV⟩
  let instNeUV : Nonempty UV := ⟨⟨x, hxUV⟩⟩
  let g : Γ(Ωn, UV) :=
    Ωn.presheaf.map (homOfLE inf_le_right).op (Scheme.Modules.trivializationGenerator Ωn t)
  have hg_nv : UV ≤ Ωn.nonvanishingLocus g := by
    rw [Scheme.Modules.nonvanishingLocus_map,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    exact le_inf le_rfl inf_le_right
  obtain ⟨r, hr⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hg_nv
    (Ωn.presheaf.map (homOfLE inf_le_left).op (s₁ - s₂))
  dsimp only at hr
  have hUV_W0 : Nonempty (UV ⊓ W₀ : S.Opens) := by
    have hW0_ne : (Set.univ ∩ (W₀ : Set S)).Nonempty := by
      obtain ⟨y, hy⟩ := Classical.arbitrary W₀; exact ⟨y, trivial, hy⟩
    rcases PreirreducibleSpace.isPreirreducible_univ _ _ UV.isOpen W₀.isOpen
        ⟨x, trivial, hxUV⟩ hW0_ne with ⟨y, -, hy⟩
    exact ⟨⟨y, hy⟩⟩
  let instNeUVW0 : Nonempty (UV ⊓ W₀ : S.Opens) := hUV_W0
  let iL : UV ⊓ W₀ ≤ UV := inf_le_left
  let iR : UV ⊓ W₀ ≤ W₀ := inf_le_right
  have hg_nv' : UV ⊓ W₀ ≤ Ωn.nonvanishingLocus (Ωn.presheaf.map (homOfLE iL).op g) := by
    rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl (iL.trans hg_nv)
  obtain ⟨r₀, hr₀⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hg_nv'
    (Ωn.presheaf.map (homOfLE iR).op w₀)
  dsimp only at hr₀
  have hnat {U₁ U₂ : S.Opens} (h : U₁ ≤ U₂) (s : Γ(Ωn, U₂)) :
      φ.app U₁ (Ωn.presheaf.map (homOfLE h).op s) =
        (Scheme.rationalFunctions S).presheaf.map (homOfLE h).op (φ.app U₂ s) :=
    ConcreteCategory.congr_hom (φ.val.naturality (homOfLE h).op) s
  have hφg_ne : Scheme.rationalFunctionsEquiv UV (φ.app UV g) ≠ 0 := by
    intro hzero
    have h1 : Scheme.rationalFunctionsEquiv (UV ⊓ W₀)
        (φ.app (UV ⊓ W₀) (Ωn.presheaf.map (homOfLE iR).op w₀)) = 0 := by
      rw [← hr₀, Scheme.Modules.Hom.app_smul, LinearEquiv.map_smul]
      change r₀ • Scheme.rationalFunctionsEquiv (UV ⊓ W₀)
        (φ.app (UV ⊓ W₀) (Ωn.presheaf.map (homOfLE iL).op g)) = 0
      rw [hnat iL g, Scheme.rationalFunctionsEquiv_map, hzero, smul_zero]
    rw [hnat iR w₀, Scheme.rationalFunctionsEquiv_map] at h1
    exact hw₀ ((Scheme.rationalFunctionsEquiv W₀).injective (h1.trans (map_zero _).symm))
  have hφ_rg : Scheme.rationalFunctionsEquiv UV (φ.app UV (r • g)) = 0 := by
    rw [hr, hnat inf_le_left (s₁ - s₂), hsub, map_zero, map_zero]
  rw [Scheme.Modules.Hom.app_smul, LinearEquiv.map_smul] at hφ_rg
  have hr_germ : S.germToFunctionField UV r = 0 :=
    (mul_eq_zero.mp (show S.germToFunctionField UV r *
      Scheme.rationalFunctionsEquiv UV (φ.app UV g) = 0 from hφ_rg)).resolve_right hφg_ne
  have hr_zero : r = 0 := S.germToFunctionField_injective UV (hr_germ.trans (map_zero _).symm)
  rw [← TopCat.Presheaf.germ_res_apply Ωn.presheaf (homOfLE inf_le_left) x hxUV (s₁ - s₂),
    ← hr, hr_zero, zero_smul, map_zero, map_zero]

end RationalDeterminant

section AlternatingTwoForms

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- Left additivity for an alternating `2`-form evaluated on `![u + v, w]`. -/
theorem alt2_add_left (α : AlternatingMap K V K (Fin 2)) (u v w : V) :
    α ![u + v, w] = α ![u, w] + α ![v, w] := by
  convert α.map_update_add ![u, w] 0 u v <;> (ext j; fin_cases j <;> rfl)

/-- Right additivity for an alternating `2`-form evaluated on `![u, v + w]`. -/
theorem alt2_add_right (α : AlternatingMap K V K (Fin 2)) (u v w : V) :
    α ![u, v + w] = α ![u, v] + α ![u, w] := by
  convert α.map_update_add ![u, v] 1 v w <;> (ext j; fin_cases j <;> rfl)

/-- Left scalar homogeneity for an alternating `2`-form evaluated on `![c • u, w]`. -/
theorem alt2_smul_left (α : AlternatingMap K V K (Fin 2)) (c : K) (u w : V) :
    α ![c • u, w] = c * α ![u, w] := by
  rw [← smul_eq_mul]
  convert α.map_update_smul ![u, w] 0 c u <;> (ext j; fin_cases j <;> rfl)

/-- Right scalar homogeneity for an alternating `2`-form evaluated on `![u, c • w]`. -/
theorem alt2_smul_right (α : AlternatingMap K V K (Fin 2)) (c : K) (u w : V) :
    α ![u, c • w] = c * α ![u, w] := by
  rw [← smul_eq_mul]
  convert α.map_update_smul ![u, w] 1 c w <;> (ext j; fin_cases j <;> rfl)

/-- Self-annihilation of an alternating `2`-form on equal arguments `![u, u]`. -/
@[simp] theorem alt2_self (α : AlternatingMap K V K (Fin 2)) (u : V) :
    α ![u, u] = 0 :=
  α.map_eq_zero_of_eq _ (by simp) (by decide : (0 : Fin 2) ≠ 1)

/-- Skew-symmetry of an alternating `2`-form under swapping arguments. -/
theorem alt2_swap (α : AlternatingMap K V K (Fin 2)) (u v : V) :
    α ![v, u] = -α ![u, v] := by
  convert α.map_swap ![u, v] (by decide : (0 : Fin 2) ≠ 1)
  ext j; fin_cases j <;> rfl

end AlternatingTwoForms

section NonVacuity

-- Unconditional non-vacuity witness for alternating 2-forms and polynomial Kähler chain rule.
example :
    let α : AlternatingMap ℤ (Fin 2 → ℤ) ℤ (Fin 2) := (Pi.basisFun ℤ (Fin 2)).det
    α ![fun _ ↦ (1 : ℤ), fun _ ↦ (1 : ℤ)] = 0 ∧
      α ![Pi.single 1 1, Pi.single 0 1] = -α ![Pi.single 0 1, Pi.single 1 1] := by
  intro α
  exact ⟨alt2_self α _, alt2_swap α _ _⟩

end NonVacuity

end PaperLib.AlgebraicGeometry
