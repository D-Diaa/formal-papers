/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Basic
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Charts
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Kaehler.Polynomial
import PaperLib.AlgebraicGeometry.Cohomology.ProjectiveSetup
import PaperLib.AlgebraicGeometry.ModuliCurveK3.BundleExactness
import PaperLib.AlgebraicGeometry.ProjectiveSpace.PuncturedCone
import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
import TauCeti.AlgebraicGeometry.Modules.Differentials.Restriction
import TauCeti.AlgebraicGeometry.Modules.Differentials.Spec
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent

/-!
# The Euler Sequence and Three-Variable Koszul Resolution on Projective Space

This module constructs the Euler exact sequence on coordinate projective space
`ℙ^d_K = coordProjectiveSpace K (Fin (d + 1))` over an arbitrary field `K` (for all `d : ℕ`), the
`3`-variable Koszul resolution of `Ω¹_{ℙ²_K/K}`, and chart linear-independence criteria for the
Euler evaluation and Koszul inclusion maps, all proved under standard Lean axioms.

## Main definitions

* `coordProjTwistingSheaf`, `coordProjEulerBeta`, `coordProjEulerAlpha`
* `coordProjTwoKoszulCross`, `coordProjTwoKoszulGamma`, `coordProjTwoKoszulToDiff`

## Main results

* `coordProjEulerAlpha_comp_beta`, `shortExact_coordProjEuler`
* `coordProjTwoKoszulGamma_comp_toDiff`, `shortExact_coordProjTwoKoszul`
* `coordProjEulerBeta_linearIndependent_coeff`, `coordProjTwoKoszulGamma_linearIndependent_coeff`

## References

* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977,
  Ch. II, Theorem 8.13 (DOI: `10.1007/978-1-4757-3849-0`).
* C. Okonek, M. Schneider, and H. Spindler, *Vector Bundles on Complex Projective Spaces*,
  Progress in Mathematics 3, Birkhäuser, 1980, Ch. I, §1.1 (DOI: `10.1007/978-1-4757-1460-9`).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace HomogeneousLocalization MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped ZeroObject

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

universe u

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Biproduct Section and Quasi-Coherence Helpers -/

section Helpers

private lemma hom_map_app {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    {U V : X.Opens} (f : V ⟶ U) (x : Γ(M, U)) :
    N.presheaf.map f.op (φ.app U x) = φ.app V (M.presheaf.map f.op x) :=
  (ConcreteCategory.congr_hom (φ.val.naturality f.op) x).symm

private lemma sum_hom_app {X : Scheme.{u}} {M N : X.Modules} {J : Type} [Fintype J]
    (g : J → (M ⟶ N)) (U : X.Opens) (x : Γ(M, U)) :
    (∑ a : J, g a).app U x = ∑ a : J, (g a).app U x := by
  classical
  have : ∀ S : Finset J, (∑ a ∈ S, g a).app U x = ∑ a ∈ S, (g a).app U x := fun S ↦
    Finset.induction_on S rfl fun a S ha ih ↦ by
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  exact this Finset.univ

private lemma zero_hom_app {X : Scheme.{u}} {M N : X.Modules} (U : X.Opens) (x : Γ(M, U)) :
    (0 : M ⟶ N).app U x = 0 := rfl

private lemma biproduct_app_sum {X : Scheme.{u}} {J : Type} [Fintype J]
    {F : J → X.Modules} (U : X.Opens) (s : Γ(⨁ F, U)) :
    ∑ a : J, (biproduct.ι F a).app U ((biproduct.π F a).app U s) = s := by
  have h := congrArg (fun φ : ⨁ F ⟶ ⨁ F ↦ φ.app U s) (biproduct.total (f := F))
  rwa [sum_hom_app] at h

private lemma biproduct_app_ι_π_same {X : Scheme.{u}} {J : Type} [Finite J]
    {F : J → X.Modules} (U : X.Opens) (a : J) (s : Γ(F a, U)) :
    (biproduct.π F a).app U ((biproduct.ι F a).app U s) = s := by
  classical
  change Scheme.Modules.Hom.app (biproduct.ι F a ≫ biproduct.π F a) U s = _
  rw [biproduct.ι_π_self]; rfl

private lemma biproduct_app_ι_π_ne {X : Scheme.{u}} {J : Type} [Finite J]
    {F : J → X.Modules} (U : X.Opens) {a b : J} (hab : a ≠ b) (s : Γ(F a, U)) :
    (biproduct.π F b).app U ((biproduct.ι F a).app U s) = 0 := by
  classical
  change Scheme.Modules.Hom.app (biproduct.ι F a ≫ biproduct.π F b) U s = _
  rw [biproduct.ι_π_ne _ hab]; rfl

private def biproductSectionsEquiv {X : Scheme.{u}} {J : Type} [Fintype J]
    (F : J → X.Modules) (U : X.Opens) :
    Γ(⨁ F, U) ≃ₗ[Γ(X, U)] (∀ a : J, Γ(F a, U)) where
  toFun s a := (biproduct.π F a).app U s
  invFun v := ∑ a : J, (biproduct.ι F a).app U (v a)
  left_inv s := biproduct_app_sum U s
  right_inv v := by
    funext b; dsimp only
    rw [map_sum, Finset.sum_eq_single b]
    · exact biproduct_app_ι_π_same U b (v b)
    · intro a _ hab; exact biproduct_app_ι_π_ne U hab (v a)
    · intro hb; exact absurd (Finset.mem_univ b) hb
  map_add' s t := by funext a; exact map_add ((biproduct.π F a).app U).hom s t
  map_smul' r s := by funext a; exact (biproduct.π F a).app_smul r s

private def biproductFinSuccIso {X : Scheme.{u}} (n : ℕ) (M : X.Modules) :
    (⨁ fun _ : Fin (n + 1) ↦ M) ≅ (⨁ fun _ : Fin n ↦ M) ⊞ M where
  hom := biprod.lift
    (biproduct.lift fun i : Fin n ↦ biproduct.π (fun _ : Fin (n + 1) ↦ M) i.castSucc)
    (biproduct.π (fun _ : Fin (n + 1) ↦ M) (Fin.last n))
  inv := biprod.desc
    (biproduct.desc fun i : Fin n ↦ biproduct.ι (fun _ : Fin (n + 1) ↦ M) i.castSucc)
    (biproduct.ι (fun _ : Fin (n + 1) ↦ M) (Fin.last n))
  hom_inv_id := by
    apply biproduct.hom_ext'; intro a
    refine Fin.lastCases ?_ (fun i ↦ ?_) a <;>
      simp only [biprod.lift_desc, Preadditive.comp_add, Category.comp_id]
    · have h1 : biproduct.ι (fun _ : Fin (n + 1) ↦ M) (Fin.last n) ≫
          (biproduct.lift fun i : Fin n ↦ biproduct.π (fun _ ↦ M) i.castSucc) = 0 :=
        biproduct.hom_ext _ _ fun j ↦ by simp [(Fin.castSucc_ne_last j).symm]
      rw [← Category.assoc, h1, Limits.zero_comp, zero_add, ← Category.assoc,
        biproduct.ι_π_self, Category.id_comp]
    · have h1 : biproduct.ι (fun _ : Fin (n + 1) ↦ M) i.castSucc ≫
          (biproduct.lift fun k : Fin n ↦ biproduct.π (fun _ ↦ M) k.castSucc) =
          biproduct.ι (fun _ : Fin n ↦ M) i := by
        apply biproduct.hom_ext; intro j; by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [← Category.assoc, h1, biproduct.ι_desc, ← Category.assoc,
        biproduct.ι_π_ne _ (Fin.castSucc_ne_last i), Limits.zero_comp, add_zero]
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biproduct.hom_ext'; intro i; apply biprod.hom_ext
      · apply biproduct.hom_ext; intro j; by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      · simp [Fin.castSucc_ne_last]
    · apply biprod.hom_ext
      · apply biproduct.hom_ext; intro j; simp [(Fin.castSucc_ne_last j).symm]
      · simp

private lemma isQuasicoherent_biproduct_fin {X : Scheme.{u}} (n : ℕ) (M : X.Modules)
    [M.IsQuasicoherent] : (⨁ fun _ : Fin n ↦ M).IsQuasicoherent := by
  induction n with
  | zero =>
    have hz : IsZero (⨁ fun _ : Fin 0 ↦ M) :=
      ⟨fun Y ↦ ⟨⟨⟨0⟩, fun f ↦ biproduct.hom_ext' _ _ fun i ↦ i.elim0⟩⟩,
       fun Y ↦ ⟨⟨⟨0⟩, fun f ↦ biproduct.hom_ext _ _ fun i ↦ i.elim0⟩⟩⟩
    exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (Limits.IsZero.iso (Limits.isZero_zero _) hz)
      (inferInstance : (0 : X.Modules).IsQuasicoherent)
  | succ n ih =>
    have : (⨁ fun _ : Fin n ↦ M).IsQuasicoherent := ih
    exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (biproductFinSuccIso n M).symm
      (inferInstance : ((⨁ fun _ : Fin n ↦ M) ⊞ M).IsQuasicoherent)

end Helpers

/-! ### 2. Coordinate Projective Space Euler Exact Sequence -/

section CoordEuler

variable (K : Type u) [Field K] (d : ℕ)

private abbrev 𝒜mv := MvPolynomial.homogeneousSubmodule (Fin (d + 1)) K

private abbrev Pmv := coordProjectiveSpace K (Fin (d + 1))

private abbrev Umv (i : Fin (d + 1)) : (Pmv K d).Opens := coordBasicOpen K (Fin (d + 1)) i

private abbrev Ωmv : (Pmv K d).Modules := (Pmv K d).relativeDifferentials K

/-- The `m`-th twisting sheaf `𝒪_P(m)` on `P = coordProjectiveSpace K (Fin (d + 1))`. -/
@[expose] def coordProjTwistingSheaf (m : ℤ) : (coordProjectiveSpace K (Fin (d + 1))).Modules :=
  Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) K) m

private abbrev Omv (m : ℤ) : (Pmv K d).Modules := coordProjTwistingSheaf K d m

private lemma iSup_Umv : ⨆ i : Fin (d + 1), Umv K d i = ⊤ :=
  iSup_coordBasicOpen K (Fin (d + 1))

private def coordAway (i a : Fin (d + 1)) : Away (𝒜mv K d) (MvPolynomial.X i) :=
  Away.mk (𝒜mv K d) (X_mem_homogeneousSubmodule_one K (Fin (d + 1)) i) 1 (MvPolynomial.X a)
    (by rw [one_smul]; exact X_mem_homogeneousSubmodule_one K (Fin (d + 1)) a)

private def coordSec (i a : Fin (d + 1)) : Γ(Pmv K d, Umv K d i) :=
  Proj.awayToSection (𝒜mv K d) (MvPolynomial.X i) (coordAway K d i a)

private lemma coordSec_val (i a : Fin (d + 1)) (x : ProjectiveSpectrum.top (𝒜mv K d))
    (hx : x ∈ Umv K d i) :
    ((coordSec K d i a).1 ⟨x, hx⟩).val =
      Localization.mk (MvPolynomial.X a) ⟨MvPolynomial.X i, hx⟩ :=
  (Proj.val_awayToSection_mk_apply (𝒜 := 𝒜mv K d)
    (X_mem_homogeneousSubmodule_one K (Fin (d + 1)) i) 1 (MvPolynomial.X a)
    (by rw [one_smul]; exact X_mem_homogeneousSubmodule_one K (Fin (d + 1)) a) ⟨x, hx⟩).trans
    (Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp)))

private lemma coordSec_self (i : Fin (d + 1)) : coordSec K d i i = 1 := by
  refine Subtype.ext (funext fun x ↦ HomogeneousLocalization.val_injective _ ?_)
  erw [HomogeneousLocalization.val_one]
  refine (coordSec_val K d i i x.1 x.2).trans ?_
  rw [← Localization.mk_one]
  exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp))

private lemma coordSec_overlap_eq' (i j a : Fin (d + 1)) :
    (Pmv K d).presheaf.map (homOfLE (inf_le_right : Umv K d i ⊓ Umv K d j ≤ Umv K d j)).op
        (coordSec K d j a) =
      (Pmv K d).presheaf.map (homOfLE (inf_le_right : Umv K d i ⊓ Umv K d j ≤ Umv K d j)).op
          (coordSec K d j i) *
        (Pmv K d).presheaf.map (homOfLE (inf_le_left : Umv K d i ⊓ Umv K d j ≤ Umv K d i)).op
          (coordSec K d i a) := by
  refine Subtype.ext (funext fun x ↦ HomogeneousLocalization.val_injective _ ?_)
  erw [HomogeneousLocalization.val_mul]
  refine (coordSec_val K d j a x.1 x.2.2).trans
    (Eq.trans ?_ (congrArg₂ (· * ·) (coordSec_val K d j i x.1 x.2.2)
      (coordSec_val K d i a x.1 x.2.1)).symm)
  rw [Localization.mk_mul]
  exact Localization.mk_eq_mk_iff.mpr
    (Localization.r_of_eq (by simp only [Submonoid.coe_mul]; ring))

private def chartGen (m : ℤ) (i : Fin (d + 1)) (V : (Pmv K d).Opens) (hV : V ≤ Umv K d i) :
    Γ(Omv K d m, V) :=
  Proj.twistingSheaf.chartGenerator (𝒜 := 𝒜mv K d) m (MvPolynomial.X i)
    (X_mem_homogeneousSubmodule_one K (Fin (d + 1)) i) V hV

private def chartEquiv (m : ℤ) (i : Fin (d + 1)) (V : (Pmv K d).Opens) (hV : V ≤ Umv K d i) :
    Γ(Pmv K d, V) ≃ₗ[Γ(Pmv K d, V)] Γ(Omv K d m, V) :=
  Proj.twistingSheaf.chartSectionsLinearEquiv (𝒜 := 𝒜mv K d) m (MvPolynomial.X i)
    (X_mem_homogeneousSubmodule_one K (Fin (d + 1)) i) V hV

private lemma chartGen_res (m : ℤ) (i : Fin (d + 1)) {U V : (Pmv K d).Opens} (f : V ⟶ U)
    (hU : U ≤ Umv K d i) :
    (Omv K d m).presheaf.map f.op (chartGen K d m i U hU) =
      chartGen K d m i V (f.le.trans hU) :=
  Proj.twistingSheaf.res_chartGenerator (𝒜 := 𝒜mv K d) m (MvPolynomial.X i)
    (X_mem_homogeneousSubmodule_one K (Fin (d + 1)) i) U hU f

private lemma chartEquiv_apply (m : ℤ) (i : Fin (d + 1)) (V : (Pmv K d).Opens) (hV : V ≤ Umv K d i)
    (a : Γ(Pmv K d, V)) :
    chartEquiv K d m i V hV a = a • chartGen K d m i V hV :=
  Proj.twistingSheaf.chartSectionsLinearEquiv_apply (𝒜 := 𝒜mv K d) m (MvPolynomial.X i)
    (X_mem_homogeneousSubmodule_one K (Fin (d + 1)) i) V hV a

private lemma chartGen_bij (m : ℤ) (i : Fin (d + 1)) (V : (Pmv K d).Opens) (hV : V ≤ Umv K d i) :
    Function.Bijective (fun a : Γ(Pmv K d, V) ↦
      a • (Omv K d m).presheaf.map (homOfLE hV).op (chartGen K d m i (Umv K d i) le_rfl)) := by
  have heq : (fun a : Γ(Pmv K d, V) ↦
      a • (Omv K d m).presheaf.map (homOfLE hV).op (chartGen K d m i (Umv K d i) le_rfl)) =
      ⇑(chartEquiv K d m i V hV) := by
    funext a; rw [chartGen_res, chartEquiv_apply]
  rw [heq]; exact (chartEquiv K d m i V hV).bijective

private lemma chartGen_neg_overlap (n : ℕ) (i j : Fin (d + 1)) :
    (Omv K d (-(n : ℤ))).presheaf.map
        (homOfLE (inf_le_right : Umv K d i ⊓ Umv K d j ≤ Umv K d j)).op
        (chartGen K d (-(n : ℤ)) j (Umv K d j) le_rfl) =
      ((Pmv K d).presheaf.map (homOfLE (inf_le_right : Umv K d i ⊓ Umv K d j ≤ Umv K d j)).op
          (coordSec K d j i)) ^ n •
        (Omv K d (-(n : ℤ))).presheaf.map
          (homOfLE (inf_le_left : Umv K d i ⊓ Umv K d j ≤ Umv K d i)).op
          (chartGen K d (-(n : ℤ)) i (Umv K d i) le_rfl) := by
  rw [chartGen_res, chartGen_res]
  refine Proj.twistingSheaf.ext fun x ↦ ?_
  have h1 := Proj.twistingSheaf.chartGenerator_apply (𝒜 := 𝒜mv K d) (-(n : ℤ))
    (MvPolynomial.X j) (X_mem_homogeneousSubmodule_one K (Fin (d + 1)) j)
    (Umv K d i ⊓ Umv K d j) inf_le_right x
  have h2 := Proj.twistingSheaf.chartGenerator_apply (𝒜 := 𝒜mv K d) (-(n : ℤ))
    (MvPolynomial.X i) (X_mem_homogeneousSubmodule_one K (Fin (d + 1)) i)
    (Umv K d i ⊓ Umv K d j) inf_le_left x
  have hc : (((coordSec K d j i).1 ⟨x.1, x.2.2⟩) ^ n).val =
      Localization.mk (MvPolynomial.X i) ⟨MvPolynomial.X j, x.2.2⟩ ^ n :=
    (HomogeneousLocalization.val_pow _ n).trans
      (congrArg (· ^ n) (coordSec_val K d j i x.1 x.2.2))
  refine h1.trans (Eq.trans ?_ (congrArg₂ (· * ·) hc h2).symm)
  rw [Localization.mk_pow, Localization.mk_mul]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
  have hn : (-(-(n : ℤ))).toNat = n := by omega
  have h0 : (-(n : ℤ)).toNat = 0 := by omega
  simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, hn, h0, pow_zero]; ring

private def eulerBetaComp (a : Fin (d + 1)) :
    { φ : Omv K d (-1) ⟶ 𝟙_ (Pmv K d).Modules //
      ∀ i : Fin (d + 1), φ.app (Umv K d i) (chartGen K d (-1) i (Umv K d i) le_rfl) =
        coordSec K d i a } :=
  SerreDualityProof.homFromLineBundle (Omv K d (-1)) (𝟙_ (Pmv K d).Modules) (Umv K d)
    (iSup_Umv K d) (fun i ↦ chartGen K d (-1) i (Umv K d i) le_rfl) (fun i ↦ coordSec K d i a)
    (fun i j ↦ (Pmv K d).presheaf.map
      (homOfLE (inf_le_right : Umv K d i ⊓ Umv K d j ≤ Umv K d j)).op (coordSec K d j i))
    (chartGen_bij K d (-1)) (fun i j ↦ by simpa [pow_one] using chartGen_neg_overlap K d 1 i j)
    (fun i j ↦ coordSec_overlap_eq' K d i j a)

private lemma eulerBetaComp_val (a : Fin (d + 1)) (U : (Pmv K d).Opens)
    (s : Γ(Omv K d (-1), U)) (x : U) :
    ((((eulerBetaComp K d a).1.app U s : Γ(Pmv K d, U)).1 x).val) =
      Localization.mk (MvPolynomial.X a) 1 * s.1 x := by
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (by rw [iSup_Umv]; exact trivial : x.1 ∈ ⨆ i, Umv K d i)
  obtain ⟨c, hc⟩ := (chartGen_bij K d (-1) i (U ⊓ Umv K d i) inf_le_right).2
    ((Omv K d (-1)).presheaf.map (homOfLE inf_le_left).op s)
  have hnat := hom_map_app (eulerBetaComp K d a).1 (homOfLE (inf_le_left : U ⊓ Umv K d i ≤ U)) s
  have heval : (eulerBetaComp K d a).1.app (U ⊓ Umv K d i)
      ((Omv K d (-1)).presheaf.map (homOfLE inf_le_left).op s) =
      c * (Pmv K d).presheaf.map (homOfLE inf_le_right).op (coordSec K d i a) := by
    rw [← hc, Scheme.Modules.Hom.app_smul, ← hom_map_app, (eulerBetaComp K d a).2 i]; rfl
  change (((𝟙_ (Pmv K d).Modules).presheaf.map (homOfLE inf_le_left).op
    ((eulerBetaComp K d a).1.app U s)).1 ⟨x.1, x.2, hxi⟩).val = _
  rw [hnat, heval]; erw [HomogeneousLocalization.val_mul]
  have hcx : s.1 x = (c.1 ⟨x.1, x.2, hxi⟩).val * Localization.mk 1 ⟨MvPolynomial.X i, hxi⟩ := by
    refine (congrArg (fun t : Γ(Omv K d (-1), U ⊓ Umv K d i) ↦ t.1 ⟨x.1, x.2, hxi⟩)
      hc.symm).trans ?_
    have hcg := Proj.twistingSheaf.chartGenerator_apply (𝒜 := 𝒜mv K d) (-1)
      (MvPolynomial.X i) (X_mem_homogeneousSubmodule_one K (Fin (d + 1)) i)
      (U ⊓ Umv K d i) inf_le_right ⟨x.1, x.2, hxi⟩
    rw [chartGen_res]
    exact congrArg ((c.1 ⟨x.1, x.2, hxi⟩).val * ·)
      (hcg.trans (Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp))))
  change (c.1 ⟨x.1, x.2, hxi⟩).val * ((coordSec K d i a).1 ⟨x.1, hxi⟩).val = _
  rw [hcx, coordSec_val K d i a x.1 hxi, ← mul_assoc,
    mul_comm (Localization.mk (MvPolynomial.X a) 1), mul_assoc, Localization.mk_mul]
  exact congrArg _ (Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp [mul_comm])))

/-- The Euler evaluation morphism
`β : ⨁_{a : Fin (d + 1)} 𝒪_P(-1) ⟶ 𝒪_P` on `P = coordProjectiveSpace K (Fin (d + 1))`, sending
the `a`-th chart generator `e_i^{(a)}` on `D₊(X_i)` to the coordinate function `X_a / X_i`. -/
def coordProjEulerBeta :
    (⨁ fun _ : Fin (d + 1) ↦ coordProjTwistingSheaf K d (-1)) ⟶
      𝟙_ (coordProjectiveSpace K (Fin (d + 1))).Modules :=
  biproduct.desc fun a ↦ (eulerBetaComp K d a).1

private lemma coordProjEulerBeta_app_ι (i a : Fin (d + 1)) :
    (coordProjEulerBeta K d).app (Umv K d i)
        ((biproduct.ι (fun _ : Fin (d + 1) ↦ Omv K d (-1)) a).app (Umv K d i)
          (chartGen K d (-1) i (Umv K d i) le_rfl)) =
      coordSec K d i a := by
  have h1 : (biproduct.ι (fun _ : Fin (d + 1) ↦ Omv K d (-1)) a ≫
      coordProjEulerBeta K d).app (Umv K d i) (chartGen K d (-1) i (Umv K d i) le_rfl) =
      (coordProjEulerBeta K d).app (Umv K d i)
        ((biproduct.ι (fun _ : Fin (d + 1) ↦ Omv K d (-1)) a).app (Umv K d i)
          (chartGen K d (-1) i (Umv K d i) le_rfl)) := rfl
  have hdesc : biproduct.ι (fun _ : Fin (d + 1) ↦ Omv K d (-1)) a ≫
      coordProjEulerBeta K d = (eulerBetaComp K d a).1 :=
    biproduct.ι_desc (fun b ↦ (eulerBetaComp K d b).1) a
  rw [← h1, hdesc]
  exact (eulerBetaComp K d a).2 i

private lemma pderiv_mem_homogeneous_zero (a : Fin (d + 1)) {p : MvPolynomial (Fin (d + 1)) K}
    (hp : p ∈ 𝒜mv K d 0) : MvPolynomial.pderiv a p = 0 := by
  have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin (d + 1))).mpr
      ((MvPolynomial.mem_homogeneousSubmodule 0 p).mp hp))
  rw [hC, MvPolynomial.pderiv_C]

private lemma pderiv_mem_homogeneous_succ (a : Fin (d + 1)) {m : ℕ}
    {p : MvPolynomial (Fin (d + 1)) K} (hp : p ∈ 𝒜mv K d (m + 1)) :
    MvPolynomial.pderiv a p ∈ 𝒜mv K d m := by
  rw [MvPolynomial.mem_homogeneousSubmodule] at hp ⊢
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hdeg : s.sum (fun _ n ↦ n) = m + 1 := by
    simpa [Finsupp.weight_apply] using hp (MvPolynomial.mem_support_iff.mp hs)
  rw [MvPolynomial.pderiv_monomial]
  by_cases hsa : s a = 0
  · simp only [hsa, Nat.cast_zero, mul_zero, map_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
  · refine MvPolynomial.isHomogeneous_monomial _ ?_
    have h1 : (s - Finsupp.single a 1) + Finsupp.single a 1 = s := by
      ext b; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hba : a = b <;> [subst hba; simp [hba]]
      simp only [↓reduceIte]; omega
    have hsum : ((s - Finsupp.single a 1) + Finsupp.single a 1).sum (fun _ n ↦ n) =
        (s - Finsupp.single a 1).sum (fun _ n ↦ n) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    rw [h1, hdeg] at hsum
    change (s - Finsupp.single a 1).sum (fun _ n ↦ n) = m; omega

private lemma euler_homogeneous_identity {m : ℕ} {p : MvPolynomial (Fin (d + 1)) K}
    (hp : p ∈ 𝒜mv K d m) :
    ∑ a : Fin (d + 1), MvPolynomial.X a * MvPolynomial.pderiv a p =
      (m : MvPolynomial (Fin (d + 1)) K) * p := by
  rw [MvPolynomial.mem_homogeneousSubmodule] at hp
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp_rw [map_sum, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : s.sum (fun _ n ↦ n) = m := by
    simpa [Finsupp.weight_apply] using hp (MvPolynomial.mem_support_iff.mp hs)
  have hterm : ∀ a : Fin (d + 1),
      MvPolynomial.X a * MvPolynomial.pderiv a (MvPolynomial.monomial s (p.coeff s)) =
        MvPolynomial.monomial s (p.coeff s * (s a : K)) := fun a ↦ by
    rw [MvPolynomial.pderiv_monomial]
    by_cases hsa : s a = 0
    · simp only [hsa, Nat.cast_zero, mul_zero, map_zero]
    · rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      refine congrArg (MvPolynomial.monomial · (p.coeff s * (s a : K))) (Finsupp.ext fun b ↦ ?_)
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hba : a = b <;> [subst hba; simp [hba]]
      simp only [↓reduceIte]; omega
  simp_rw [hterm, ← map_sum, ← Finset.mul_sum]
  have hsum : ∑ a : Fin (d + 1), (s a : K) = (m : K) := by
    rw [← Nat.cast_sum, ← hdeg, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  rw [hsum, show (m : MvPolynomial (Fin (d + 1)) K) = MvPolynomial.C (m : K) from
      (map_natCast (MvPolynomial.C : K →+* _) m).symm,
    MvPolynomial.C_mul_monomial, mul_comm]

private lemma pderivAtPrime_wellDef (a : Fin (d + 1)) (x : ProjectiveSpectrum (𝒜mv K d))
    {p₁ p₂ : MvPolynomial (Fin (d + 1)) K} {q₁ q₂ : x.asHomogeneousIdeal.toIdeal.primeCompl}
    (h : Localization.r x.asHomogeneousIdeal.toIdeal.primeCompl (p₁, q₁) (p₂, q₂)) :
    Localization.mk (q₁.1 * MvPolynomial.pderiv a p₁ - p₁ * MvPolynomial.pderiv a q₁.1) (q₁ * q₁) =
      Localization.mk (q₂.1 * MvPolynomial.pderiv a p₂ - p₂ * MvPolynomial.pderiv a q₂.1)
        (q₂ * q₂) := by
  rw [Localization.r_iff_exists] at h; obtain ⟨t, ht⟩ := h
  have ht0 : (t : MvPolynomial (Fin (d + 1)) K) ≠ 0 :=
    fun h0 ↦ t.2 (h0 ▸ x.asHomogeneousIdeal.toIdeal.zero_mem)
  have heq : q₂.1 * p₁ = q₁.1 * p₂ :=
    (by simpa [mul_sub] using ht : q₂.1 * p₁ = q₁.1 * p₂ ∨ t.1 = 0).resolve_right ht0
  have hder := congrArg (MvPolynomial.pderiv a) heq
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul] at hder
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
  simp only [Submonoid.coe_mul]
  linear_combination q₁.1 * q₂.1 * hder - (q₂.1 * MvPolynomial.pderiv a q₁.1 +
    q₁.1 * MvPolynomial.pderiv a q₂.1) * heq

private def pderivAtPrime (a : Fin (d + 1)) (x : ProjectiveSpectrum (𝒜mv K d)) :
    Localization.AtPrime x.asHomogeneousIdeal.toIdeal →+
      Localization.AtPrime x.asHomogeneousIdeal.toIdeal where
  toFun z := Localization.liftOn z
    (fun p q ↦ Localization.mk (q.1 * MvPolynomial.pderiv a p - p * MvPolynomial.pderiv a q.1)
      (q * q))
    (fun h ↦ pderivAtPrime_wellDef K d a x h)
  map_zero' := by
    rw [← Localization.mk_zero (1 : x.asHomogeneousIdeal.toIdeal.primeCompl),
      Localization.liftOn_mk]
    simp only [map_zero, mul_zero, zero_mul, sub_self, Localization.mk_zero]
  map_add' z₁ z₂ := by
    refine Localization.induction_on₂ z₁ z₂ fun ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ ↦ ?_
    rw [Localization.add_mk, Localization.liftOn_mk, Localization.liftOn_mk,
      Localization.liftOn_mk, Localization.add_mk]
    refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
    have hmul1 := MvPolynomial.pderiv_mul (i := a) (f := q₂.1) (g := p₁)
    have hmul2 := MvPolynomial.pderiv_mul (i := a) (f := q₁.1) (g := p₂)
    have hmul3 := MvPolynomial.pderiv_mul (i := a) (f := q₁.1) (g := q₂.1)
    simp only [Submonoid.coe_mul, map_add, hmul1, hmul2, hmul3]; ring

private lemma pderivAtPrime_mk (a : Fin (d + 1)) (x : ProjectiveSpectrum (𝒜mv K d))
    (p : MvPolynomial (Fin (d + 1)) K) (q : x.asHomogeneousIdeal.toIdeal.primeCompl) :
    pderivAtPrime K d a x (Localization.mk p q) =
      Localization.mk (q.1 * MvPolynomial.pderiv a p - p * MvPolynomial.pderiv a q.1) (q * q) :=
  Localization.liftOn_mk
    (fun p q ↦ Localization.mk (q.1 * MvPolynomial.pderiv a p - p * MvPolynomial.pderiv a q.1)
      (q * q))
    (fun h ↦ pderivAtPrime_wellDef K d a x h) p q

private lemma pderivAtPrime_mul (a : Fin (d + 1)) (x : ProjectiveSpectrum (𝒜mv K d))
    (z₁ z₂ : Localization.AtPrime x.asHomogeneousIdeal.toIdeal) :
    pderivAtPrime K d a x (z₁ * z₂) =
      z₁ * pderivAtPrime K d a x z₂ + z₂ * pderivAtPrime K d a x z₁ := by
  refine Localization.induction_on₂ z₁ z₂ fun ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ ↦ ?_
  rw [Localization.mk_mul, pderivAtPrime_mk, pderivAtPrime_mk, pderivAtPrime_mk,
    Localization.mk_mul, Localization.mk_mul, Localization.add_mk]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
  have hmul1 := MvPolynomial.pderiv_mul (i := a) (f := p₁) (g := p₂)
  have hmul2 := MvPolynomial.pderiv_mul (i := a) (f := q₁.1) (g := q₂.1)
  simp only [Submonoid.coe_mul, hmul1, hmul2]; ring

private def eulerDerivComp (a : Fin (d + 1)) (U : (Pmv K d).Opens) :
    Γ(Pmv K d, U) →+ Γ(Omv K d (-1), U) where
  toFun f := ⟨fun x ↦ pderivAtPrime K d a x.1 (f.1 x).val, by
    intro x
    obtain ⟨W, hxW, hWU, m, p, q, hq_nin, hrep⟩ := f.2 x
    let W' : (Pmv K d).Opens := W
    cases m with
    | zero =>
      have hxtop : x.1 ∈ ⨆ k : Fin (d + 1), Umv K d k := by rw [iSup_Umv]; trivial
      obtain ⟨k, hxk⟩ := Opens.mem_iSup.mp hxtop
      refine ⟨W' ⊓ Umv K d k, ⟨hxW, hxk⟩, homOfLE (inf_le_left.trans hWU.le), 1, 0, by omega,
        ⟨0, (𝒜mv K d 0).zero_mem⟩, ⟨MvPolynomial.X k, X_mem_homogeneousSubmodule_one K _ k⟩,
        fun y ↦ y.2.2, fun y ↦ ?_⟩
      have hy : (f.1 ⟨y.1, hWU.le y.2.1⟩).val = Localization.mk p.1 ⟨q.1, hq_nin ⟨y.1, y.2.1⟩⟩ :=
        congrArg HomogeneousLocalization.val (hrep ⟨y.1, y.2.1⟩)
      change pderivAtPrime K d a y.1 (f.1 ⟨y.1, hWU.le y.2.1⟩).val = _
      rw [hy, pderivAtPrime_mk, pderiv_mem_homogeneous_zero K d a p.2,
        pderiv_mem_homogeneous_zero K d a q.2]
      simp [Localization.mk_zero]
    | succ m =>
      have hp' : MvPolynomial.pderiv a p.1 ∈ 𝒜mv K d m := pderiv_mem_homogeneous_succ K d a p.2
      have hq' : MvPolynomial.pderiv a q.1 ∈ 𝒜mv K d m := pderiv_mem_homogeneous_succ K d a q.2
      have hnum : q.1 * MvPolynomial.pderiv a p.1 - p.1 * MvPolynomial.pderiv a q.1 ∈
          𝒜mv K d (m + 1 + m) :=
        (𝒜mv K d _).sub_mem (SetLike.mul_mem_graded q.2 hp') (SetLike.mul_mem_graded p.2 hq')
      have hden : q.1 * q.1 ∈ 𝒜mv K d (m + 1 + (m + 1)) := SetLike.mul_mem_graded q.2 q.2
      refine ⟨W', hxW, hWU, m + 1 + (m + 1), m + 1 + m, by omega, ⟨_, hnum⟩, ⟨_, hden⟩,
        fun y ↦ y.1.isPrime.mul_notMem (hq_nin y) (hq_nin y), fun y ↦ ?_⟩
      have hy : (f.1 ⟨y.1, hWU.le y.2⟩).val = Localization.mk p.1 ⟨q.1, hq_nin y⟩ :=
        congrArg HomogeneousLocalization.val (hrep y)
      change pderivAtPrime K d a y.1 (f.1 ⟨y.1, hWU.le y.2⟩).val = _
      rw [hy, pderivAtPrime_mk]; rfl⟩
  map_zero' := Proj.twistingSheaf.ext fun x ↦ by
    change pderivAtPrime K d a x.1 ((0 : Γ(Pmv K d, U)).1 x).val = 0
    erw [HomogeneousLocalization.val_zero]
    exact map_zero _
  map_add' f g := Proj.twistingSheaf.ext fun x ↦ by
    change pderivAtPrime K d a x.1 (((f + g : Γ(Pmv K d, U)).1 x).val) =
      pderivAtPrime K d a x.1 (f.1 x).val + pderivAtPrime K d a x.1 (g.1 x).val
    rw [show (((f + g : Γ(Pmv K d, U)).1 x).val) = (f.1 x).val + (g.1 x).val from
      HomogeneousLocalization.val_add _ _]
    exact map_add _ _ _

private lemma away_appLE_eq_inv (k : Fin (d + 1)) :
    let fA := coordAwayι K (Fin (d + 1)) k
    let hpreA : ⊤ ≤ fA ⁻¹ᵁ Umv K d k := by
      dsimp only [Umv]; rw [← opensRange_coordAwayι]; exact (Scheme.Hom.preimage_opensRange _).ge
    Proj.awayToSection (𝒜mv K d) (MvPolynomial.X k) ≫ fA.appLE (Umv K d k) ⊤ hpreA =
      (Scheme.ΓSpecIso _).inv := by
  intro fA hpreA
  let fA' : Spec (.of (Away (𝒜mv K d) (MvPolynomial.X k))) ⟶ Proj (𝒜mv K d) := fA
  let UA := Proj.basicOpen (𝒜mv K d) (MvPolynomial.X k)
  let eA := Proj.basicOpenIsoSpec (𝒜mv K d) (MvPolynomial.X k)
    (X_mem_homogeneousSubmodule_one K (Fin (d + 1)) k) Nat.one_pos
  have hcompι : eA.hom ≫ Proj.awayι (𝒜mv K d) (MvPolynomial.X k)
      (X_mem_homogeneousSubmodule_one K (Fin (d + 1)) k) Nat.one_pos = UA.ι := by
    dsimp only [eA, UA]; rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]
  have htopU : ⊤ ≤ UA.ι ⁻¹ᵁ UA := by simp
  have htopE : ⊤ ≤ eA.hom ⁻¹ᵁ ⊤ := by simp
  have h1 : UA.topIso.inv = fA'.appLE UA ⊤ hpreA ≫ (Scheme.ΓSpecIso _).hom ≫
      Proj.awayToSection (𝒜mv K d) (MvPolynomial.X k) ≫ UA.topIso.inv := by
    have h2 := Scheme.Hom.appLE_comp_appLE eA.hom
      (Proj.awayι (𝒜mv K d) (MvPolynomial.X k)
        (X_mem_homogeneousSubmodule_one K (Fin (d + 1)) k) Nat.one_pos) UA ⊤ ⊤ hpreA htopE
    have hcongr : ∀ {g₁ g₂ : UA.toScheme ⟶ Proj (𝒜mv K d)} (_ : g₁ = g₂)
        (he₁ : ⊤ ≤ g₁ ⁻¹ᵁ UA) (he₂ : ⊤ ≤ g₂ ⁻¹ᵁ UA), g₁.appLE UA ⊤ he₁ = g₂.appLE UA ⊤ he₂ := by
      rintro g _ rfl _ _; rfl
    have h3 : eA.hom.appLE ⊤ ⊤ htopE = (Scheme.ΓSpecIso _).hom ≫
        Proj.awayToSection (𝒜mv K d) (MvPolynomial.X k) ≫ UA.topIso.inv := by
      change eA.hom.appLE ⊤ (eA.hom ⁻¹ᵁ ⊤) le_rfl = _
      rw [Scheme.Hom.appLE_eq_app, Proj.basicOpenIsoSpec_hom, Proj.basicOpenToSpec_app_top]
    exact (hcongr hcompι.symm htopU _).trans (h2.symm.trans (by rw [h3]; rfl))
  have _ : IsIso (Proj.awayToSection (𝒜mv K d) (MvPolynomial.X k)) := by
    have h := (Proj.basicOpenIsoAway (𝒜mv K d) (MvPolynomial.X k)
      (X_mem_homogeneousSubmodule_one K (Fin (d + 1)) k) Nat.one_pos).isIso_hom
    rwa [Proj.basicOpenIsoAway_hom] at h
  have h4 : (Proj.awayToSection (𝒜mv K d) (MvPolynomial.X k) ≫
      fA'.appLE UA ⊤ hpreA ≫ (Scheme.ΓSpecIso _).hom) ≫
      Proj.awayToSection (𝒜mv K d) (MvPolynomial.X k) =
      𝟙 _ ≫ Proj.awayToSection (𝒜mv K d) (MvPolynomial.X k) := by
    rw [← cancel_mono UA.topIso.inv]
    have h1' := congrArg (Proj.awayToSection (𝒜mv K d) (MvPolynomial.X k) ≫ ·) h1
    simpa only [Category.assoc, Category.id_comp] using h1'.symm
  rw [cancel_mono] at h4
  have h4' : (Proj.awayToSection (𝒜mv K d) (MvPolynomial.X k) ≫ fA'.appLE UA ⊤ hpreA) ≫
      (Scheme.ΓSpecIso _).hom = 𝟙 _ := by rw [Category.assoc]; exact h4
  exact (Iso.eq_comp_inv _).mpr (by simpa only [Category.id_comp] using h4')

private lemma baseRing_val (U : (Pmv K d).Opens) (c : K) (x : U) :
    ((((Pmv K d).baseRingToStructurePresheaf K).app (op U) c).1 x).val =
      Localization.mk (MvPolynomial.C c) 1 := by
  obtain ⟨k, hxk⟩ := Opens.mem_iSup.mp (by rw [iSup_Umv]; exact trivial : x.1 ∈ ⨆ k, Umv K d k)
  let fA := coordAwayι K (Fin (d + 1)) k
  have hpreA : ⊤ ≤ fA ⁻¹ᵁ Umv K d k := by
    dsimp only [Umv]; rw [← opensRange_coordAwayι]; exact (Scheme.Hom.preimage_opensRange _).ge
  have haway := away_appLE_eq_inv K d k
  let cAway : Away (𝒜mv K d) (MvPolynomial.X k) :=
    Away.mk (𝒜mv K d) (X_mem_homogeneousSubmodule_one K (Fin (d + 1)) k) 0 (MvPolynomial.C c)
      (by rw [zero_smul, MvPolynomial.mem_homogeneousSubmodule]
          exact MvPolynomial.isHomogeneous_C _ c)
  have _ : IsIso (Proj.awayToSection (𝒜mv K d) (MvPolynomial.X k)) := by
    have h := (Proj.basicOpenIsoAway (𝒜mv K d) (MvPolynomial.X k)
      (X_mem_homogeneousSubmodule_one K (Fin (d + 1)) k) Nat.one_pos).isIso_hom
    rwa [Proj.basicOpenIsoAway_hom] at h
  have _ : IsIso (Proj.awayToSection (𝒜mv K d) (MvPolynomial.X k) ≫
      fA.appLE (Umv K d k) ⊤ hpreA) := by rw [haway]; infer_instance
  have _ : IsIso (fA.appLE (Umv K d k) ⊤ hpreA) :=
    IsIso.of_isIso_comp_left (Proj.awayToSection (𝒜mv K d) (MvPolynomial.X k)) _
  have hcEq : ((Pmv K d).baseRingToStructurePresheaf K).app (op (Umv K d k)) c =
      Proj.awayToSection (𝒜mv K d) (MvPolynomial.X k) cAway := by
    apply (ConcreteCategory.bijective_of_isIso (fA.appLE (Umv K d k) ⊤ hpreA)).1
    have hR : fA.appLE (Umv K d k) ⊤ hpreA (Proj.awayToSection (𝒜mv K d) (MvPolynomial.X k) cAway) =
        (Scheme.ΓSpecIso _).inv cAway :=
      (ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom haway cAway)
    rw [hR, Scheme.baseRingToStructurePresheaf_app]
    have hL : fA.appLE (Umv K d k) ⊤ hpreA
        ((Pmv K d).presheaf.map (Opens.leTop (Umv K d k)).op
          (Scheme.Modules.baseRingToGlobalSections K (Pmv K d) c)) =
        (fA ≫ (Pmv K d ↘ Spec (.of K))).appTop ((Scheme.ΓSpecIso (.of K)).inv c) := by
      have h1 : (Pmv K d).presheaf.map (Opens.leTop (Umv K d k)).op ≫
          fA.appLE (Umv K d k) ⊤ hpreA = fA.appTop :=
        (Scheme.Hom.map_appLE fA hpreA (Opens.leTop (Umv K d k)).op).trans
          (Scheme.Hom.appLE_eq_app fA)
      rw [← ConcreteCategory.comp_apply, h1, Scheme.Modules.baseRingToGlobalSections_apply,
        ← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop]
    change fA.appLE (Umv K d k) ⊤ hpreA
        ((Pmv K d).presheaf.map (Opens.leTop (Umv K d k)).op
          (Scheme.Modules.baseRingToGlobalSections K (Pmv K d) c)) = _
    rw [hL, over_coordProjectiveSpace, coordAwayι_toSpec, ← CommRingCat.comp_apply,
      ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    exact congrArg (Scheme.ΓSpecIso _).inv (HomogeneousLocalization.val_injective _ (by
      change Localization.mk (MvPolynomial.C c) 1 = Localization.mk (MvPolynomial.C c) ⟨_, _⟩
      exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp))))
  have hres1 : ((((Pmv K d).baseRingToStructurePresheaf K).app (op U) c).1 x).val =
      ((((Pmv K d).baseRingToStructurePresheaf K).app (op (Umv K d k)) c).1 ⟨x.1, hxk⟩).val := by
    rw [Scheme.baseRingToStructurePresheaf_app, Scheme.baseRingToStructurePresheaf_app]; rfl
  rw [hres1, hcEq]
  exact (Proj.val_awayToSection_mk_apply (𝒜 := 𝒜mv K d)
    (X_mem_homogeneousSubmodule_one K (Fin (d + 1)) k) 0 (MvPolynomial.C c) _ ⟨x.1, hxk⟩).trans
    (Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp)))

private def eulerDerivation :
    Scheme.Modules.Derivation K (⨁ fun _ : Fin (d + 1) ↦ Omv K d (-1)) where
  d {U} :=
    { toFun := fun f ↦ ∑ a : Fin (d + 1),
        (biproduct.ι (fun _ : Fin (d + 1) ↦ Omv K d (-1)) a).app U.unop
          (eulerDerivComp K d a U.unop f)
      map_zero' := by simp only [map_zero]; exact Finset.sum_const_zero
      map_add' := fun f g ↦ by simp only [map_add]; exact Finset.sum_add_distrib }
  d_mul {U} f g := by
    let F := ⨁ fun _ : Fin (d + 1) ↦ Omv K d (-1)
    let f' : Γ(Pmv K d, U.unop) := f
    let g' : Γ(Pmv K d, U.unop) := g
    change ∑ a : Fin (d + 1), _ = (f' • (∑ a : Fin (d + 1), _ : Γ(F, U.unop))) +
      (g' • (∑ a : Fin (d + 1), _ : Γ(F, U.unop)))
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Scheme.Modules.Hom.app_smul, ← Scheme.Modules.Hom.app_smul, ← map_add]
    refine congrArg _ (Proj.twistingSheaf.ext fun x ↦ ?_)
    change pderivAtPrime K d a x.1 (((f * g : Γ(Pmv K d, U.unop)).1 x).val) =
      (f.1 x).val * pderivAtPrime K d a x.1 (g.1 x).val +
        (g.1 x).val * pderivAtPrime K d a x.1 (f.1 x).val
    rw [show (((f * g : Γ(Pmv K d, U.unop)).1 x).val) = (f.1 x).val * (g.1 x).val from
      HomogeneousLocalization.val_mul _ _]
    exact pderivAtPrime_mul K d a x.1 (f.1 x).val (g.1 x).val
  d_map {U V} i f := by
    change ∑ a : Fin (d + 1), _ = (⨁ fun _ : Fin (d + 1) ↦ Omv K d (-1)).presheaf.map i
      (∑ a : Fin (d + 1), _)
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show i = i.unop.op from rfl,
      hom_map_app (biproduct.ι (fun _ : Fin (d + 1) ↦ Omv K d (-1)) a) i.unop]
    congr 1
  d_app {U} c := by
    change ∑ a : Fin (d + 1), (biproduct.ι (fun _ : Fin (d + 1) ↦ Omv K d (-1)) a).app U.unop
        (eulerDerivComp K d a U.unop (((Pmv K d).baseRingToStructurePresheaf K).app U c)) = 0
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have h0 : eulerDerivComp K d a U.unop
        (((Pmv K d).baseRingToStructurePresheaf K).app U c) = 0 :=
      Proj.twistingSheaf.ext fun x ↦ by
        have hbv := baseRing_val K d U.unop c x
        change pderivAtPrime K d a x.1
          ((((Pmv K d).baseRingToStructurePresheaf K).app (op U.unop) c).1 x).val = 0
        rw [show ((((Pmv K d).baseRingToStructurePresheaf K).app (op U.unop) c).1 x).val =
            Localization.mk (MvPolynomial.C c) 1 from hbv,
          pderivAtPrime_mk K d a x.1 (MvPolynomial.C c) 1, MvPolynomial.pderiv_C]
        simp only [OneMemClass.coe_one, MvPolynomial.pderiv_one, mul_zero, sub_zero,
          Localization.mk_zero]
    rw [h0, map_zero]

/-- The Euler differential morphism
`α : Ω¹_{P/K} ⟶ ⨁_{a : Fin (d + 1)} 𝒪_P(-1)` on `P = coordProjectiveSpace K (Fin (d + 1))`,
induced by the universal derivation from the global homogeneous-quotient Euler derivation. -/
def coordProjEulerAlpha :
    (coordProjectiveSpace K (Fin (d + 1))).relativeDifferentials K ⟶
      (⨁ fun _ : Fin (d + 1) ↦ coordProjTwistingSheaf K d (-1)) :=
  (Scheme.relativeDifferentialsHomEquiv K (Pmv K d) _).symm (eulerDerivation K d)

private lemma coordProjEulerAlpha_app_d (U : (Pmv K d).Opens) (f : Γ(Pmv K d, U)) :
    (coordProjEulerAlpha K d).app U (((Pmv K d).universalDerivation K).d f) =
      ∑ a : Fin (d + 1), (biproduct.ι (fun _ : Fin (d + 1) ↦ Omv K d (-1)) a).app U
        (eulerDerivComp K d a U f) := by
  have h := (Scheme.relativeDifferentialsHomEquiv K (Pmv K d)
    (⨁ fun _ : Fin (d + 1) ↦ Omv K d (-1))).apply_symm_apply (eulerDerivation K d)
  rw [Scheme.relativeDifferentialsHomEquiv_apply] at h
  exact congrArg (fun D ↦ D.d (X := op U) f) h

/-- The composition `α ≫ β` in the Euler sequence vanishes by Euler's homogeneous polynomial
identity `∑_a X_a ∂_a p = m · p`. -/
@[simp]
theorem coordProjEulerAlpha_comp_beta :
    coordProjEulerAlpha K d ≫ coordProjEulerBeta K d = 0 := by
  refine Scheme.relativeDifferentials_hom_ext K (Pmv K d) fun U f ↦ ?_
  change (coordProjEulerBeta K d).app U.unop
      ((coordProjEulerAlpha K d).app U.unop (((Pmv K d).universalDerivation K).d f)) = 0
  rw [coordProjEulerAlpha_app_d]
  change ((coordProjEulerBeta K d).app U.unop).hom (∑ a : Fin (d + 1), _) = 0
  rw [map_sum]
  refine Subtype.ext (funext fun x ↦ HomogeneousLocalization.val_injective _ ?_)
  erw [HomogeneousLocalization.val_zero]
  let g : Fin (d + 1) → Γ(Pmv K d, U.unop) := fun a ↦ (coordProjEulerBeta K d).app U.unop
    ((biproduct.ι (fun _ : Fin (d + 1) ↦ Omv K d (-1)) a).app U.unop
      (eulerDerivComp K d a U.unop f))
  have hsum_val : ∀ S : Finset (Fin (d + 1)),
      ((∑ a ∈ S, g a).1 x).val = ∑ a ∈ S, ((g a).1 x).val := fun S ↦ by
    classical
    refine Finset.induction_on S
      (by erw [Finset.sum_empty, Finset.sum_empty, HomogeneousLocalization.val_zero])
      fun a S ha ih ↦ by
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (HomogeneousLocalization.val_add _ _).trans (congrArg (_ + ·) ih)
  have hterm_val : ∀ a : Fin (d + 1), ((g a).1 x).val =
      Localization.mk (MvPolynomial.X a) 1 * pderivAtPrime K d a x.1 (f.1 x).val := fun a ↦ by
    change (((biproduct.ι (fun _ : Fin (d + 1) ↦ Omv K d (-1)) a ≫
        coordProjEulerBeta K d).app U.unop (eulerDerivComp K d a U.unop f)).1 x).val = _
    dsimp only [coordProjEulerBeta]; rw [biproduct.ι_desc]
    exact eulerBetaComp_val K d a U.unop (eulerDerivComp K d a U.unop f) x
  change ((∑ a ∈ Finset.univ, g a).1 x).val = 0
  rw [hsum_val Finset.univ]; simp_rw [hterm_val]
  obtain ⟨W, hxW, hWU, m, p, q, hq_nin, hrep⟩ := f.2 x
  have hfx : (f.1 x).val = Localization.mk p.1 ⟨q.1, hq_nin ⟨x.1, hxW⟩⟩ :=
    congrArg HomogeneousLocalization.val (hrep ⟨x.1, hxW⟩)
  rw [hfx]
  have hterm : ∀ a : Fin (d + 1),
      Localization.mk (MvPolynomial.X a) (1 : x.1.asHomogeneousIdeal.toIdeal.primeCompl) *
        pderivAtPrime K d a x.1 (Localization.mk p.1 ⟨q.1, hq_nin ⟨x.1, hxW⟩⟩) =
      Localization.mk (q.1 * (MvPolynomial.X a * MvPolynomial.pderiv a p.1) -
        p.1 * (MvPolynomial.X a * MvPolynomial.pderiv a q.1))
        (⟨q.1, hq_nin ⟨x.1, hxW⟩⟩ * ⟨q.1, hq_nin ⟨x.1, hxW⟩⟩) := by
    intro a; rw [pderivAtPrime_mk, Localization.mk_mul]
    refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
    simp only [Submonoid.coe_mul, OneMemClass.coe_one]; ring
  simp_rw [hterm]
  have hmk_sum : ∀ (S : Finset (Fin (d + 1))) (g : Fin (d + 1) → MvPolynomial (Fin (d + 1)) K)
      (den : x.1.asHomogeneousIdeal.toIdeal.primeCompl),
      ∑ a ∈ S, Localization.mk (g a) den = Localization.mk (∑ a ∈ S, g a) den := by
    intro S g den; classical
    refine Finset.induction_on S (by simp [Localization.mk_zero]) fun a S ha ih ↦ ?_
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Localization.add_mk_self]
  rw [hmk_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    euler_homogeneous_identity K d p.2, euler_homogeneous_identity K d q.2]
  have h0 : q.1 * ((m : MvPolynomial (Fin (d + 1)) K) * p.1) -
      p.1 * ((m : MvPolynomial (Fin (d + 1)) K) * q.1) = 0 := by ring
  rw [h0, Localization.mk_zero]

private lemma eulerDerivComp_coordSec (i a b : Fin (d + 1)) :
    eulerDerivComp K d a (Umv K d i) (coordSec K d i b) =
      (if a = b then (1 : Γ(Pmv K d, Umv K d i)) else 0) •
        chartGen K d (-1) i (Umv K d i) le_rfl -
      (if a = i then coordSec K d i b else 0) •
        chartGen K d (-1) i (Umv K d i) le_rfl := by
  refine Proj.twistingSheaf.ext fun x ↦ ?_
  have hcg := Proj.twistingSheaf.chartGenerator_apply (𝒜 := 𝒜mv K d) (-1) (MvPolynomial.X i)
    (X_mem_homogeneousSubmodule_one K (Fin (d + 1)) i) (Umv K d i) le_rfl x
  have hcg' : (chartGen K d (-1) i (Umv K d i) le_rfl).1 x =
      Localization.mk 1 ⟨MvPolynomial.X i, x.2⟩ :=
    hcg.trans (Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp)))
  have hcv : ((coordSec K d i b).1 x).val =
      Localization.mk (MvPolynomial.X b) ⟨MvPolynomial.X i, x.2⟩ :=
    coordSec_val K d i b x.1 x.2
  dsimp only [Umv] at x hcg hcg' hcv ⊢
  simp only [coordBasicOpen_def] at x hcg hcg' hcv ⊢
  change pderivAtPrime K d a x.1 ((coordSec K d i b).1 x).val =
    ((if a = b then (1 : Γ(Pmv K d, Proj.basicOpen (𝒜mv K d) (MvPolynomial.X i))) else 0).1
        x).val *
      (chartGen K d (-1) i (Proj.basicOpen (𝒜mv K d) (MvPolynomial.X i)) le_rfl).1 x -
    ((if a = i then coordSec K d i b else 0).1 x).val *
      (chartGen K d (-1) i (Proj.basicOpen (𝒜mv K d) (MvPolynomial.X i)) le_rfl).1 x
  rw [hcv, show pderivAtPrime K d a x.1
      (Localization.mk (MvPolynomial.X b) ⟨MvPolynomial.X i, x.2⟩) = _ from
      pderivAtPrime_mk K d a x.1 (MvPolynomial.X b) ⟨MvPolynomial.X i, x.2⟩,
    hcg', MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
  by_cases hab : a = b <;> by_cases hai : a = i
  · subst hab; subst hai
    simp only [↓reduceIte, Pi.single_eq_same, mul_one, sub_self, Localization.mk_zero,
      coordSec_self]
    exact (sub_self _).symm
  · subst hab
    simp only [↓reduceIte, hai, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hai), mul_one,
      mul_zero, sub_zero]
    erw [HomogeneousLocalization.val_one, HomogeneousLocalization.val_zero]
    rw [one_mul, zero_mul, sub_zero]
    exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp [Submonoid.coe_mul]))
  · subst hai
    simp only [hab, ↓reduceIte, Pi.single_eq_of_ne (Ne.symm hab), Pi.single_eq_same, mul_zero,
      mul_one, zero_sub]
    erw [HomogeneousLocalization.val_zero]
    rw [zero_mul, zero_sub, hcv, Localization.mk_mul, Localization.neg_mk, mul_one]
  · simp only [hab, hai, ↓reduceIte, Pi.single_eq_of_ne (Ne.symm hab),
      Pi.single_eq_of_ne (Ne.symm hai), mul_zero, sub_self, Localization.mk_zero]
    exact (sub_self _).symm

private lemma isQuasicoherent_coordProjDiff : (Ωmv K d).IsQuasicoherent := by
  have hsm : SmoothOfRelativeDimension d (Pmv K d ↘ Spec (.of K)) := by
    rw [← comp_over (coordProjectiveSpaceFinIsoProjectiveSpace K d).hom (Spec (.of K))]
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + d)
      ((coordProjectiveSpaceFinIsoProjectiveSpace K d).hom ≫
        (projectiveSpace K d ↘ Spec (.of K))))
  have _ : Smooth (Pmv K d ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth d _
  have hflf : (FiniteLocallyFreeSheaf.relativeDifferentials K (Pmv K d)).obj.IsQuasicoherent :=
    inferInstance
  simpa [FiniteLocallyFreeSheaf.relativeDifferentials_obj] using hflf

private def chartEulerOEquiv (i : Fin (d + 1)) :
    (Fin (d + 1) → Γ(Pmv K d, Umv K d i)) ≃
      Γ(⨁ fun _ : Fin (d + 1) ↦ Omv K d (-1), Umv K d i) :=
  (Equiv.piCongrRight fun _ ↦ (chartEquiv K d (-1) i (Umv K d i) le_rfl).toEquiv).trans
    (biproductSectionsEquiv (fun _ : Fin (d + 1) ↦ Omv K d (-1)) (Umv K d i)).symm.toEquiv

private local instance instAlgebraCoordChart (i : Fin (d + 1)) :
    Algebra K Γ(Pmv K d, Umv K d i) :=
  (((Pmv K d).baseRingToStructurePresheaf K).app (op (Umv K d i))).hom.toAlgebra

private def chartRingAlgEquiv (i : Fin (d + 1)) :
    MvPolynomial (Fin d) K ≃ₐ[K] Γ(Pmv K d, Umv K d i) := by
  let eAway : Away (𝒜mv K d) (MvPolynomial.X i) ≃+* Γ(Pmv K d, Umv K d i) :=
    (Proj.basicOpenIsoAway (𝒜mv K d) (MvPolynomial.X i)
      (X_mem_homogeneousSubmodule_one K (Fin (d + 1)) i) Nat.one_pos).commRingCatIsoToRingEquiv
  let eRing : MvPolynomial (Fin d) K ≃+* Γ(Pmv K d, Umv K d i) :=
    (coordChartAwayAlgEquiv K d i).symm.toRingEquiv.trans eAway
  refine AlgEquiv.ofRingEquiv (f := eRing) fun c ↦ ?_
  refine Subtype.ext (funext fun x ↦ HomogeneousLocalization.val_injective _ ?_)
  change ((Proj.awayToSection (𝒜mv K d) (MvPolynomial.X i)
      ((coordChartAwayAlgEquiv K d i).symm (MvPolynomial.C c))).1 x).val =
    ((((Pmv K d).baseRingToStructurePresheaf K).app (op (Umv K d i)) c).1 x).val
  rw [baseRing_val K d (Umv K d i) c x,
    show (coordChartAwayAlgEquiv K d i).symm (MvPolynomial.C c) =
      Away.mk (𝒜mv K d) (X_mem_homogeneousSubmodule_one K (Fin (d + 1)) i) 0 (MvPolynomial.C c)
        (by rw [zero_smul, MvPolynomial.mem_homogeneousSubmodule]
            exact MvPolynomial.isHomogeneous_C _ c) from by
      exact (coordChartAwayAlgEquiv K d i).symm.commutes c]
  exact (Proj.val_awayToSection_mk_apply (𝒜 := 𝒜mv K d)
    (X_mem_homogeneousSubmodule_one K (Fin (d + 1)) i) 0 (MvPolynomial.C c) _ x).trans
    (Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp)))

private lemma chartRingAlgEquiv_X (i : Fin (d + 1)) (r : Fin d) :
    chartRingAlgEquiv K d i (MvPolynomial.X r) = coordSec K d i (i.succAbove r) := by
  change Proj.awayToSection (𝒜mv K d) (MvPolynomial.X i)
      ((coordChartAwayAlgEquiv K d i).symm (MvPolynomial.X r)) =
    coordSec K d i (i.succAbove r)
  rw [coordChartAwayAlgEquiv_symm_X]; rfl

private def kaehlerMapOfAlgHom {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) : Ω[A⁄R] →+ Ω[B⁄R] :=
  let _ : Algebra A B := f.toRingHom.toAlgebra
  have _ : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
  (KaehlerDifferential.map R R A B).toAddMonoidHom

private lemma kaehlerMapOfAlgHom_D {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (a : A) :
    kaehlerMapOfAlgHom f (KaehlerDifferential.D R A a) = KaehlerDifferential.D R B (f a) :=
  let _ : Algebra A B := f.toRingHom.toAlgebra
  have _ : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
  KaehlerDifferential.map_D R R A B a

private lemma kaehlerMapOfAlgHom_smul {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (a : A) (x : Ω[A⁄R]) :
    kaehlerMapOfAlgHom f (a • x) = f a • kaehlerMapOfAlgHom f x :=
  let _ : Algebra A B := f.toRingHom.toAlgebra
  have _ : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
  (KaehlerDifferential.map R R A B).map_smul a x

private lemma kaehlerMapOfAlgHom_comp_id {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (x : Ω[A⁄R]) :
    kaehlerMapOfAlgHom e.symm.toAlgHom (kaehlerMapOfAlgHom e.toAlgHom x) = x := by
  let S : Submodule A Ω[A⁄R] :=
    { carrier := { y | kaehlerMapOfAlgHom e.symm.toAlgHom (kaehlerMapOfAlgHom e.toAlgHom y) = y }
      add_mem' := fun hy₁ hy₂ ↦ by change _ = _; rw [map_add, map_add, hy₁, hy₂]
      zero_mem' := by change _ = _; rw [map_zero, map_zero]
      smul_mem' := fun a {y} hy ↦ by
        change _ = _; rw [kaehlerMapOfAlgHom_smul, kaehlerMapOfAlgHom_smul]
        exact (congrArg (· • _) (e.symm_apply_apply a)).trans (congrArg (a • ·) hy) }
  have htop : ⊤ ≤ S := by
    rw [← KaehlerDifferential.span_range_derivation R A, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    change _ = _
    rw [kaehlerMapOfAlgHom_D, kaehlerMapOfAlgHom_D]
    exact congrArg (KaehlerDifferential.D R A) (e.symm_apply_apply a)
  exact htop Submodule.mem_top

private def kaehlerEquivOfAlgEquiv {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) : Ω[A⁄R] ≃ Ω[B⁄R] where
  toFun := kaehlerMapOfAlgHom e.toAlgHom
  invFun := kaehlerMapOfAlgHom e.symm.toAlgHom
  left_inv := kaehlerMapOfAlgHom_comp_id e
  right_inv := kaehlerMapOfAlgHom_comp_id e.symm

private lemma chartDiff_top_bij (i : Fin (d + 1)) :
    Function.Bijective (fun v : Fin d → Γ(Pmv K d, Umv K d i) ↦
      ∑ r : Fin d, v r •
        ((Pmv K d).universalDerivation K).d (coordSec K d i (i.succAbove r))) := by
  let hUaff : IsAffineOpen (Umv K d i) :=
    Proj.isAffineOpen_basicOpen (𝒜mv K d) (MvPolynomial.X i)
      (X_mem_homogeneousSubmodule_one K (Fin (d + 1)) i) Nat.one_pos
  let eAlg := chartRingAlgEquiv K d i
  let eSec := relativeDifferentialsSectionsEquiv K (Pmv K d) ⟨Umv K d i, hUaff⟩
  let eKaeh : Ω[MvPolynomial (Fin d) K⁄K] ≃ Ω[Γ(Pmv K d, Umv K d i)⁄K] :=
    kaehlerEquivOfAlgEquiv eAlg
  let b := KaehlerDifferential.mvPolynomialBasis K (Fin d)
  let e1 : (Fin d → Γ(Pmv K d, Umv K d i)) ≃ (Fin d → MvPolynomial (Fin d) K) :=
    Equiv.piCongrRight fun _ ↦ eAlg.symm.toEquiv
  let e2 : (Fin d → MvPolynomial (Fin d) K) ≃ Ω[MvPolynomial (Fin d) K⁄K] := b.equivFun.symm.toEquiv
  let e3 : Ω[MvPolynomial (Fin d) K⁄K] ≃ Γ(Ωmv K d, Umv K d i) :=
    eKaeh.trans eSec.toEquiv
  have hcomp : (fun v : Fin d → Γ(Pmv K d, Umv K d i) ↦
      ∑ r : Fin d, v r • ((Pmv K d).universalDerivation K).d (coordSec K d i (i.succAbove r))) =
      e3 ∘ e2 ∘ e1 := by
    funext v
    change _ = eSec (kaehlerMapOfAlgHom eAlg.toAlgHom (b.equivFun.symm fun r ↦ eAlg.symm (v r)))
    rw [Module.Basis.equivFun_symm_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [kaehlerMapOfAlgHom_smul, LinearEquiv.map_smul]
    change v r • ((Pmv K d).universalDerivation K).d (coordSec K d i (i.succAbove r)) =
      eAlg (eAlg.symm (v r)) • eSec (kaehlerMapOfAlgHom eAlg.toAlgHom (b r))
    rw [eAlg.apply_symm_apply]
    congr 1
    simp only [b, KaehlerDifferential.mvPolynomialBasis_apply]
    rw [kaehlerMapOfAlgHom_D]
    change _ = eSec (KaehlerDifferential.D K _ (eAlg (MvPolynomial.X r)))
    rw [chartRingAlgEquiv_X, relativeDifferentialsSectionsEquiv_D]
  rw [hcomp]
  exact e3.bijective.comp (e2.bijective.comp e1.bijective)

private def chartEulerDiffEquiv (i : Fin (d + 1)) :
    (Fin d → Γ(Pmv K d, Umv K d i)) ≃ Γ(Ωmv K d, Umv K d i) :=
  Equiv.ofBijective _ (chartDiff_top_bij K d i)

private lemma chartEulerOEquiv_pi (i a : Fin (d + 1)) (w : Fin (d + 1) → Γ(Pmv K d, Umv K d i)) :
    (biproduct.π (fun _ : Fin (d + 1) ↦ Omv K d (-1)) a).app (Umv K d i)
        (chartEulerOEquiv K d i w) =
      w a • chartGen K d (-1) i (Umv K d i) le_rfl :=
  (congrFun ((biproductSectionsEquiv (fun _ : Fin (d + 1) ↦ Omv K d (-1))
    (Umv K d i)).apply_symm_apply _) a).trans (chartEquiv_apply K d (-1) i (Umv K d i) le_rfl (w a))

private lemma chartEuler_alpha_eval (i : Fin (d + 1)) (v : Fin d → Γ(Pmv K d, Umv K d i)) :
    (coordProjEulerAlpha K d).app (Umv K d i) (chartEulerDiffEquiv K d i v) =
      chartEulerOEquiv K d i (fun a ↦
        if h : a = i then -(∑ r : Fin d, coordSec K d i (i.succAbove r) * v r)
        else v (Fin.exists_succAbove_eq h).choose) := by
  have hdiff : chartEulerDiffEquiv K d i v =
      ∑ r : Fin d, v r • ((Pmv K d).universalDerivation K).d (coordSec K d i (i.succAbove r)) :=
    rfl
  rw [hdiff]
  refine (map_sum (((coordProjEulerAlpha K d).app (Umv K d i)).hom)
    (fun r : Fin d ↦ v r • ((Pmv K d).universalDerivation K).d (coordSec K d i (i.succAbove r)))
    Finset.univ).trans ?_
  apply (biproductSectionsEquiv (fun _ : Fin (d + 1) ↦ Omv K d (-1)) (Umv K d i)).injective
  funext a
  refine (map_sum (((biproduct.π (fun _ : Fin (d + 1) ↦ Omv K d (-1)) a).app (Umv K d i)).hom)
    (fun r : Fin d ↦ (coordProjEulerAlpha K d).app (Umv K d i)
      (v r • ((Pmv K d).universalDerivation K).d (coordSec K d i (i.succAbove r))))
    Finset.univ).trans ?_
  refine Eq.trans ?_ (chartEulerOEquiv_pi K d i a _).symm
  have hterm : ∀ r : Fin d,
      (biproduct.π (fun _ : Fin (d + 1) ↦ Omv K d (-1)) a).app (Umv K d i)
        ((coordProjEulerAlpha K d).app (Umv K d i)
          (v r • ((Pmv K d).universalDerivation K).d (coordSec K d i (i.succAbove r)))) =
      v r • ((if a = i.succAbove r then (1 : Γ(Pmv K d, Umv K d i)) else 0) •
          chartGen K d (-1) i (Umv K d i) le_rfl -
        (if a = i then coordSec K d i (i.succAbove r) else 0) •
          chartGen K d (-1) i (Umv K d i) le_rfl) := fun r ↦ by
    have hsmul1 := (coordProjEulerAlpha K d).app_smul (v r)
      (((Pmv K d).universalDerivation K).d (coordSec K d i (i.succAbove r)))
    have hsmul2 := (biproduct.π (fun _ : Fin (d + 1) ↦ Omv K d (-1)) a).app_smul (v r)
      ((coordProjEulerAlpha K d).app (Umv K d i)
        (((Pmv K d).universalDerivation K).d (coordSec K d i (i.succAbove r))))
    rw [show (biproduct.π (fun _ : Fin (d + 1) ↦ Omv K d (-1)) a).app (Umv K d i)
        ((coordProjEulerAlpha K d).app (Umv K d i)
          (v r • ((Pmv K d).universalDerivation K).d (coordSec K d i (i.succAbove r)))) =
        v r • (biproduct.π (fun _ : Fin (d + 1) ↦ Omv K d (-1)) a).app (Umv K d i)
          ((coordProjEulerAlpha K d).app (Umv K d i)
            (((Pmv K d).universalDerivation K).d (coordSec K d i (i.succAbove r)))) from
      (congrArg ((biproduct.π (fun _ : Fin (d + 1) ↦ Omv K d (-1)) a).app (Umv K d i))
        hsmul1).trans hsmul2, coordProjEulerAlpha_app_d]
    congr 1
    refine (map_sum (((biproduct.π (fun _ : Fin (d + 1) ↦ Omv K d (-1)) a).app (Umv K d i)).hom)
      (fun b : Fin (d + 1) ↦ (biproduct.ι (fun _ : Fin (d + 1) ↦ Omv K d (-1)) b).app (Umv K d i)
        (eulerDerivComp K d b (Umv K d i) (coordSec K d i (i.succAbove r)))) Finset.univ).trans ?_
    rw [Finset.sum_eq_single a]
    · exact (biproduct_app_ι_π_same (Umv K d i) a _).trans
        (eulerDerivComp_coordSec K d i a (i.succAbove r))
    · intro b _ hba; exact biproduct_app_ι_π_ne (Umv K d i) hba _
    · intro ha; exact absurd (Finset.mem_univ a) ha
  refine (Finset.sum_congr rfl fun r _ ↦ hterm r).trans ?_
  by_cases ha : a = i
  · subst a; rw [dite_eq_left rfl]
    have hne : ∀ r : Fin d, i ≠ i.succAbove r := fun r ↦ (Fin.succAbove_ne i r).symm
    simp only [hne, ↓reduceIte, zero_smul, zero_sub, smul_neg, smul_smul,
      Finset.sum_neg_distrib, ← Finset.sum_smul, neg_smul]
    congr 2; exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  · rw [dite_eq_right ha]; simp only [ha, ↓reduceIte, zero_smul, sub_zero]
    let r₀ : Fin d := (Fin.exists_succAbove_eq ha).choose
    have hr₀ : i.succAbove r₀ = a := (Fin.exists_succAbove_eq ha).choose_spec
    rw [Finset.sum_eq_single r₀]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr₀.symm h), one_smul]
    · intro r _ hrr₀
      have hne : a ≠ i.succAbove r :=
        fun h ↦ hrr₀ (Fin.succAbove_right_injective (h.symm.trans hr₀.symm))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_smul, smul_zero]
    · intro hmem; exact absurd (Finset.mem_univ r₀) hmem

private lemma chartEuler_beta_eval (i : Fin (d + 1)) (w : Fin (d + 1) → Γ(Pmv K d, Umv K d i)) :
    (coordProjEulerBeta K d).app (Umv K d i) (chartEulerOEquiv K d i w) =
      ∑ a : Fin (d + 1), w a * coordSec K d i a := by
  change ((coordProjEulerBeta K d).app (Umv K d i)).hom
      (∑ a : Fin (d + 1), (biproduct.ι (fun _ : Fin (d + 1) ↦ Omv K d (-1)) a).app (Umv K d i)
        (chartEquiv K d (-1) i (Umv K d i) le_rfl (w a))) = _
  rw [map_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  change (coordProjEulerBeta K d).app (Umv K d i) _ = _
  rw [chartEquiv_apply, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul,
    coordProjEulerBeta_app_ι]; rfl

/-- **Euler exact sequence on coordinate projective space** (Hartshorne 1977, Ch. II, Thm. 8.13):
for every field `K` and `d : ℕ`, the sequence
`0 ⟶ Ω¹_{P/K} ⟶^{α} ⨁_{Fin (d + 1)} 𝒪_P(-1) ⟶^{β} 𝒪_P ⟶ 0` is short exact on
`P = coordProjectiveSpace K (Fin (d + 1))`. -/
theorem shortExact_coordProjEuler :
    (ShortComplex.mk (coordProjEulerAlpha K d) (coordProjEulerBeta K d)
      (coordProjEulerAlpha_comp_beta K d)).ShortExact := by
  have _ : (Ωmv K d).IsQuasicoherent := isQuasicoherent_coordProjDiff K d
  have _ : (Omv K d (-1)).IsQuasicoherent := Proj.isQuasicoherent_twistingSheaf (𝒜mv K d) (-1)
  have _ : (⨁ fun _ : Fin (d + 1) ↦ Omv K d (-1)).IsQuasicoherent :=
    isQuasicoherent_biproduct_fin (d + 1) (Omv K d (-1))
  have _ : (𝟙_ (Pmv K d).Modules).IsQuasicoherent := inferInstance
  refine shortExact_of_forall_sectionsFunctor fun x ↦ ?_
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (by rw [iSup_Umv]; exact trivial : x ∈ ⨆ i, Umv K d i)
  refine ⟨Umv K d i, hxi, Proj.isAffineOpen_basicOpen (𝒜mv K d) (MvPolynomial.X i)
    (X_mem_homogeneousSubmodule_one K (Fin (d + 1)) i) Nat.one_pos, ?_⟩
  let eΩ := chartEulerDiffEquiv K d i
  let eO := chartEulerOEquiv K d i
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]; intro y hy
    let w := eO.symm y
    have hyw : y = eO w := (eO.apply_symm_apply y).symm
    have hsum0 : ∑ a : Fin (d + 1), w a * coordSec K d i a = 0 := by
      rw [← chartEuler_beta_eval K d i w, ← hyw]; exact hy
    refine ⟨eΩ (fun r ↦ w (i.succAbove r)), ?_⟩
    change (coordProjEulerAlpha K d).app (Umv K d i) (eΩ (fun r ↦ w (i.succAbove r))) = y
    rw [chartEuler_alpha_eval, hyw]; congr 1; funext a
    by_cases ha : a = i
    · subst a; rw [dite_eq_left rfl]
      have hsplit : w i * coordSec K d i i +
          ∑ r : Fin d, w (i.succAbove r) * coordSec K d i (i.succAbove r) = 0 := by
        rw [← Fin.sum_univ_succAbove (fun a ↦ w a * coordSec K d i a) i]; exact hsum0
      rw [coordSec_self, mul_one] at hsplit
      rw [Finset.sum_congr rfl fun r _ ↦ mul_comm _ _]
      exact (eq_neg_of_add_eq_zero_left hsplit).symm
    · rw [dite_eq_right ha, (Fin.exists_succAbove_eq ha).choose_spec]
  · rw [ModuleCat.mono_iff_injective]; intro x₁ x₂ h
    apply eΩ.symm.injective; funext r
    have h1 := chartEuler_alpha_eval K d i (eΩ.symm x₁)
    have h2 := chartEuler_alpha_eval K d i (eΩ.symm x₂)
    rw [show eΩ (eΩ.symm x₁) = x₁ from eΩ.apply_symm_apply x₁] at h1
    rw [show eΩ (eΩ.symm x₂) = x₂ from eΩ.apply_symm_apply x₂] at h2
    have hfun := congrFun (eO.injective ((h1.symm.trans h).trans h2)) (i.succAbove r)
    have hne : i.succAbove r ≠ i := Fin.succAbove_ne i r
    rw [dite_eq_right hne, dite_eq_right hne] at hfun
    rwa [Fin.succAbove_right_injective (Fin.exists_succAbove_eq hne).choose_spec] at hfun
  · rw [ModuleCat.epi_iff_surjective]; intro c
    refine ⟨eO (fun a ↦ if a = i then c else 0), ?_⟩
    change (coordProjEulerBeta K d).app (Umv K d i) (eO (fun a ↦ if a = i then c else 0)) = c
    rw [chartEuler_beta_eval, Finset.sum_eq_single i]
    · let c' : Γ(Pmv K d, Umv K d i) := c
      simp only [↓reduceIte, coordSec_self]; exact mul_one c'
    · intro a _ hai; simp only [hai, ↓reduceIte, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi

end CoordEuler

/-! ### 3. Three-Variable Koszul Resolution of `Ω¹_{ℙ²_K/K}` -/

section CoordTwoKoszul

variable (K : Type u) [Field K]

private lemma lineBundle_hom_eq_zero_of_chartGen {F : (Pmv K 2).Modules} (m : ℤ)
    (φ : Omv K 2 m ⟶ F)
    (h : ∀ i : Fin 3, φ.app (Umv K 2 i) (chartGen K 2 m i (Umv K 2 i) le_rfl) = 0) :
    φ = 0 := by
  refine SheafOfModules.Hom.ext (PresheafOfModules.Hom.ext (funext fun U ↦ ?_))
  rcases U with ⟨U⟩
  refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)
  let s' : Γ(Omv K 2 m, U) := s
  change φ.app U s' = (0 : Omv K 2 m ⟶ F).app U s'
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨F.presheaf, F.isSheaf⟩ (fun i ↦ U ⊓ Umv K 2 i) U
    (fun _ ↦ homOfLE inf_le_left)
    (le_of_eq (by rw [← inf_iSup_eq, iSup_Umv, inf_top_eq])) _ _ fun i ↦ ?_
  obtain ⟨c, hc⟩ := (chartGen_bij K 2 m i (U ⊓ Umv K 2 i) inf_le_right).2
    ((Omv K 2 m).presheaf.map (homOfLE inf_le_left).op s')
  dsimp only at hc
  change F.presheaf.map (homOfLE inf_le_left).op (φ.app U s') =
    F.presheaf.map (homOfLE inf_le_left).op ((0 : Omv K 2 m ⟶ F).app U s')
  rw [hom_map_app, ← hc, Scheme.Modules.Hom.app_smul, ← hom_map_app, h i, map_zero, smul_zero,
    zero_hom_app, map_zero]

private def koszulEntry (i b a : Fin 3) : Γ(Pmv K 2, Umv K 2 i) :=
  match b, a with
  | 0, 1 => -coordSec K 2 i 2
  | 0, 2 => coordSec K 2 i 1
  | 1, 0 => coordSec K 2 i 2
  | 1, 2 => -coordSec K 2 i 0
  | 2, 0 => -coordSec K 2 i 1
  | 2, 1 => coordSec K 2 i 0
  | _, _ => 0

private lemma biproductSectionsEquiv_apply {X : Scheme.{u}} {J : Type} [Fintype J]
    (F : J → X.Modules) (U : X.Opens) (s : Γ(⨁ F, U)) (a : J) :
    biproductSectionsEquiv F U s a = (biproduct.π F a).app U s := rfl

private lemma koszulEntry_overlap (i j b a : Fin 3) :
    (Pmv K 2).presheaf.map (homOfLE (inf_le_right : Umv K 2 i ⊓ Umv K 2 j ≤ Umv K 2 j)).op
        (koszulEntry K j b a) =
      (Pmv K 2).presheaf.map (homOfLE (inf_le_right : Umv K 2 i ⊓ Umv K 2 j ≤ Umv K 2 j)).op
          (coordSec K 2 j i) *
        (Pmv K 2).presheaf.map (homOfLE (inf_le_left : Umv K 2 i ⊓ Umv K 2 j ≤ Umv K 2 i)).op
          (koszulEntry K i b a) := by
  rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
    simp only [koszulEntry, map_zero, mul_zero, map_neg, mul_neg, ← coordSec_overlap_eq']

private def koszulCrossComp (a b : Fin 3) :
    { φ : Omv K 2 (-2) ⟶ Omv K 2 (-1) //
      ∀ i : Fin 3, φ.app (Umv K 2 i) (chartGen K 2 (-2) i (Umv K 2 i) le_rfl) =
        koszulEntry K i b a • chartGen K 2 (-1) i (Umv K 2 i) le_rfl } :=
  SerreDualityProof.homFromLineBundle (Omv K 2 (-2)) (Omv K 2 (-1)) (Umv K 2)
    (iSup_Umv K 2) (fun i ↦ chartGen K 2 (-2) i (Umv K 2 i) le_rfl)
    (fun i ↦ koszulEntry K i b a • chartGen K 2 (-1) i (Umv K 2 i) le_rfl)
    (fun i j ↦ ((Pmv K 2).presheaf.map
      (homOfLE (inf_le_right : Umv K 2 i ⊓ Umv K 2 j ≤ Umv K 2 j)).op (coordSec K 2 j i)) ^ 2)
    (chartGen_bij K 2 (-2)) (fun i j ↦ chartGen_neg_overlap K 2 2 i j) fun i j ↦ by
      rw [Scheme.Modules.map_smul, koszulEntry_overlap, chartGen_res]
      have h1 := chartGen_neg_overlap K 2 1 i j
      rw [chartGen_res, chartGen_res, pow_one] at h1
      change _ = _ • (Omv K 2 (-1)).presheaf.map (homOfLE _).op _
      rw [Scheme.Modules.map_smul, show (-1 : ℤ) = -(1 : ℕ) from rfl, h1, chartGen_res,
        smul_smul, smul_smul]
      exact congrArg (· • chartGen K 2 (-↑1) i (Umv K 2 i ⊓ Umv K 2 j) inf_le_left) (by ring)

/-- The skew-symmetric cross-product morphism
`Φ : ⨁_{a : Fin 3} 𝒪_P(-2) ⟶ ⨁_{b : Fin 3} 𝒪_P(-1)` on `P = coordProjectiveSpace K (Fin 3)`. -/
def coordProjTwoKoszulCross :
    (⨁ fun _ : Fin 3 ↦ coordProjTwistingSheaf K 2 (-2)) ⟶
      (⨁ fun _ : Fin 3 ↦ coordProjTwistingSheaf K 2 (-1)) :=
  biproduct.matrix fun a b ↦ (koszulCrossComp K a b).1

private def koszulGammaComp (a : Fin 3) :
    { φ : Omv K 2 (-3) ⟶ Omv K 2 (-2) //
      ∀ i : Fin 3, φ.app (Umv K 2 i) (chartGen K 2 (-3) i (Umv K 2 i) le_rfl) =
        coordSec K 2 i a • chartGen K 2 (-2) i (Umv K 2 i) le_rfl } :=
  SerreDualityProof.homFromLineBundle (Omv K 2 (-3)) (Omv K 2 (-2)) (Umv K 2)
    (iSup_Umv K 2) (fun i ↦ chartGen K 2 (-3) i (Umv K 2 i) le_rfl)
    (fun i ↦ coordSec K 2 i a • chartGen K 2 (-2) i (Umv K 2 i) le_rfl)
    (fun i j ↦ ((Pmv K 2).presheaf.map
      (homOfLE (inf_le_right : Umv K 2 i ⊓ Umv K 2 j ≤ Umv K 2 j)).op (coordSec K 2 j i)) ^ 3)
    (chartGen_bij K 2 (-3)) (fun i j ↦ chartGen_neg_overlap K 2 3 i j) fun i j ↦ by
      rw [Scheme.Modules.map_smul, coordSec_overlap_eq', chartGen_res]
      have h2 := chartGen_neg_overlap K 2 2 i j
      rw [chartGen_res, chartGen_res] at h2
      change _ = _ • (Omv K 2 (-2)).presheaf.map (homOfLE _).op _
      rw [Scheme.Modules.map_smul, show (-2 : ℤ) = -(2 : ℕ) from rfl, h2, chartGen_res,
        smul_smul, smul_smul]
      exact congrArg (· • chartGen K 2 (-↑2) i (Umv K 2 i ⊓ Umv K 2 j) inf_le_left) (by ring)

/-- The Koszul inclusion `γ : 𝒪_P(-3) ⟶ ⨁_{a : Fin 3} 𝒪_P(-2)` on
`P = coordProjectiveSpace K (Fin 3)`. -/
def coordProjTwoKoszulGamma :
    coordProjTwistingSheaf K 2 (-3) ⟶
      (⨁ fun _ : Fin 3 ↦ coordProjTwistingSheaf K 2 (-2)) :=
  biproduct.lift fun a ↦ (koszulGammaComp K a).1

private def chartEulerO2Equiv (i : Fin 3) :
    (Fin 3 → Γ(Pmv K 2, Umv K 2 i)) ≃
      Γ(⨁ fun _ : Fin 3 ↦ Omv K 2 (-2), Umv K 2 i) :=
  (Equiv.piCongrRight fun _ ↦ (chartEquiv K 2 (-2) i (Umv K 2 i) le_rfl).toEquiv).trans
    (biproductSectionsEquiv (fun _ : Fin 3 ↦ Omv K 2 (-2)) (Umv K 2 i)).symm.toEquiv

private lemma chartEulerO2Equiv_pi (i a : Fin 3) (w : Fin 3 → Γ(Pmv K 2, Umv K 2 i)) :
    (biproduct.π (fun _ : Fin 3 ↦ Omv K 2 (-2)) a).app (Umv K 2 i) (chartEulerO2Equiv K i w) =
      w a • chartGen K 2 (-2) i (Umv K 2 i) le_rfl :=
  (congrFun ((biproductSectionsEquiv (fun _ : Fin 3 ↦ Omv K 2 (-2))
    (Umv K 2 i)).apply_symm_apply _) a).trans (chartEquiv_apply K 2 (-2) i (Umv K 2 i) le_rfl (w a))

private lemma chartEulerO2Equiv_ι_chartGen (i a : Fin 3) :
    (biproduct.ι (fun _ : Fin 3 ↦ Omv K 2 (-2)) a).app (Umv K 2 i)
        (chartGen K 2 (-2) i (Umv K 2 i) le_rfl) =
      chartEulerO2Equiv K i (fun c ↦ if c = a then 1 else 0) := by
  apply (biproductSectionsEquiv (fun _ : Fin 3 ↦ Omv K 2 (-2)) (Umv K 2 i)).injective
  funext c; rw [biproductSectionsEquiv_apply, biproductSectionsEquiv_apply, chartEulerO2Equiv_pi]
  by_cases hca : c = a
  · subst hca; simp only [↓reduceIte, one_smul]
    exact biproduct_app_ι_π_same (F := fun _ : Fin 3 ↦ Omv K 2 (-2)) (Umv K 2 i) c _
  · simp only [hca, ↓reduceIte, zero_smul]
    exact biproduct_app_ι_π_ne (F := fun _ : Fin 3 ↦ Omv K 2 (-2)) (Umv K 2 i) (Ne.symm hca) _

private lemma chartEuler_cross_eval (i : Fin 3) (w : Fin 3 → Γ(Pmv K 2, Umv K 2 i)) :
    (coordProjTwoKoszulCross K).app (Umv K 2 i) (chartEulerO2Equiv K i w) =
      chartEulerOEquiv K 2 i (fun b ↦ ∑ a : Fin 3, w a * koszulEntry K i b a) := by
  apply (biproductSectionsEquiv (fun _ : Fin 3 ↦ Omv K 2 (-1)) (Umv K 2 i)).injective
  funext b; rw [biproductSectionsEquiv_apply, biproductSectionsEquiv_apply, chartEulerOEquiv_pi]
  change (coordProjTwoKoszulCross K ≫ biproduct.π (fun _ ↦ Omv K 2 (-1)) b).app (Umv K 2 i)
      (chartEulerO2Equiv K i w) = _
  rw [coordProjTwoKoszulCross, biproduct.matrix_π]
  change (biproduct.desc fun a ↦ (koszulCrossComp K a b).1).app (Umv K 2 i)
      (∑ a : Fin 3, (biproduct.ι (fun _ : Fin 3 ↦ Omv K 2 (-2)) a).app (Umv K 2 i)
        (chartEquiv K 2 (-2) i (Umv K 2 i) le_rfl (w a))) = _
  refine (map_sum ((biproduct.desc fun a ↦ (koszulCrossComp K a b).1).app (Umv K 2 i)).hom
    _ Finset.univ).trans ?_
  rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  change (biproduct.ι (fun _ : Fin 3 ↦ Omv K 2 (-2)) a ≫
      biproduct.desc fun c ↦ (koszulCrossComp K c b).1).app (Umv K 2 i) _ = _
  rw [biproduct.ι_desc, chartEquiv_apply, Scheme.Modules.Hom.app_smul,
    (koszulCrossComp K a b).2 i, smul_smul]

private lemma chartEuler_gamma_eval (i : Fin 3) (t : Γ(Pmv K 2, Umv K 2 i)) :
    (coordProjTwoKoszulGamma K).app (Umv K 2 i) (chartEquiv K 2 (-3) i (Umv K 2 i) le_rfl t) =
      chartEulerO2Equiv K i (fun a ↦ t * coordSec K 2 i a) := by
  apply (biproductSectionsEquiv (fun _ : Fin 3 ↦ Omv K 2 (-2)) (Umv K 2 i)).injective
  funext a; rw [biproductSectionsEquiv_apply, biproductSectionsEquiv_apply, chartEulerO2Equiv_pi]
  change (coordProjTwoKoszulGamma K ≫ biproduct.π (fun _ ↦ Omv K 2 (-2)) a).app (Umv K 2 i)
      (chartEquiv K 2 (-3) i (Umv K 2 i) le_rfl t) = _
  rw [coordProjTwoKoszulGamma, biproduct.lift_π, chartEquiv_apply,
    Scheme.Modules.Hom.app_smul, (koszulGammaComp K a).2 i, smul_smul]

private lemma coordProjTwoKoszulCross_comp_beta :
    coordProjTwoKoszulCross K ≫ coordProjEulerBeta K 2 = 0 := by
  apply biproduct.hom_ext'; intro a
  refine lineBundle_hom_eq_zero_of_chartGen K (-2) _ fun i ↦ ?_
  change (coordProjEulerBeta K 2).app (Umv K 2 i) ((coordProjTwoKoszulCross K).app (Umv K 2 i)
    ((biproduct.ι (fun _ : Fin 3 ↦ Omv K 2 (-2)) a).app (Umv K 2 i)
      (chartGen K 2 (-2) i (Umv K 2 i) le_rfl))) = 0
  rw [chartEulerO2Equiv_ι_chartGen, chartEuler_cross_eval, chartEuler_beta_eval]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change (∑ x : Fin 3, koszulEntry K i x a * coordSec K 2 i x : Γ(Pmv K 2, Umv K 2 i)) = 0
  rw [Fin.sum_univ_three]
  rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
    (dsimp only [koszulEntry]; simp only [neg_mul]; rw [mul_comm (coordSec K 2 i _)]; simp)

/-- The Koszul factorization morphism
`Φ̃ : ⨁_{a : Fin 3} 𝒪_P(-2) ⟶ Ω¹_{P/K}` on `P = coordProjectiveSpace K (Fin 3)`, uniquely
determined by `Φ̃ ≫ α = Φ` from the kernel property of `α = ker(β)`. -/
def coordProjTwoKoszulToDiff :
    (⨁ fun _ : Fin 3 ↦ coordProjTwistingSheaf K 2 (-2)) ⟶
      (coordProjectiveSpace K (Fin 3)).relativeDifferentials K :=
  (KernelFork.IsLimit.lift' (shortExact_coordProjEuler K 2).fIsKernel
    (coordProjTwoKoszulCross K) (coordProjTwoKoszulCross_comp_beta K)).1

private lemma coordProjTwoKoszulToDiff_comp_alpha :
    coordProjTwoKoszulToDiff K ≫ coordProjEulerAlpha K 2 = coordProjTwoKoszulCross K :=
  (KernelFork.IsLimit.lift' (shortExact_coordProjEuler K 2).fIsKernel
    (coordProjTwoKoszulCross K) (coordProjTwoKoszulCross_comp_beta K)).2

private lemma coordProjTwoKoszulGamma_comp_cross :
    coordProjTwoKoszulGamma K ≫ coordProjTwoKoszulCross K = 0 := by
  refine lineBundle_hom_eq_zero_of_chartGen K (-3) _ fun i ↦ ?_
  change (coordProjTwoKoszulCross K).app (Umv K 2 i) ((coordProjTwoKoszulGamma K).app (Umv K 2 i)
    (chartGen K 2 (-3) i (Umv K 2 i) le_rfl)) = 0
  have hg := chartEuler_gamma_eval K i 1
  rw [chartEquiv_apply, one_smul] at hg
  rw [hg, chartEuler_cross_eval]
  have h0 : (fun b : Fin 3 ↦ ∑ a : Fin 3, (1 * coordSec K 2 i a) * koszulEntry K i b a) = 0 := by
    funext b; rw [Fin.sum_univ_three]
    rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;>
      (dsimp only [koszulEntry]; simp only [one_mul, mul_zero, add_zero, zero_add, mul_neg];
        rw [mul_comm (coordSec K 2 i _)]; simp)
  rw [h0]; apply (biproductSectionsEquiv (fun _ : Fin 3 ↦ Omv K 2 (-1)) (Umv K 2 i)).injective
  funext b; rw [biproductSectionsEquiv_apply, biproductSectionsEquiv_apply, chartEulerOEquiv_pi,
    Pi.zero_apply, zero_smul, map_zero]

/-- The composition `γ ≫ Φ̃` in the `3`-variable Koszul resolution vanishes. -/
@[simp]
theorem coordProjTwoKoszulGamma_comp_toDiff :
    coordProjTwoKoszulGamma K ≫ coordProjTwoKoszulToDiff K = 0 := by
  have _ : Mono (coordProjEulerAlpha K 2) := (shortExact_coordProjEuler K 2).mono_f
  rw [← cancel_mono (coordProjEulerAlpha K 2), Category.assoc,
    coordProjTwoKoszulToDiff_comp_alpha, zero_comp]
  exact coordProjTwoKoszulGamma_comp_cross K

private lemma koszul_surj_witness (i : Fin 3) (z : Fin 3 → Γ(Pmv K 2, Umv K 2 i))
    (hz : ∑ a : Fin 3, z a * coordSec K 2 i a = 0) :
    ∃ w : Fin 3 → Γ(Pmv K 2, Umv K 2 i),
      ∀ b : Fin 3, ∑ a : Fin 3, w a * koszulEntry K i b a = z b := by
  rw [Fin.sum_univ_three] at hz
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    [refine ⟨fun | 0 => 0 | 1 => z 2 | 2 => -z 1, ?_⟩;
     refine ⟨fun | 0 => -z 2 | 1 => 0 | 2 => z 0, ?_⟩;
     refine ⟨fun | 0 => z 1 | 1 => -z 0 | 2 => 0, ?_⟩]
  all_goals
    intro b; rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;>
      (dsimp only [koszulEntry]; simp only [Fin.sum_univ_three, coordSec_self, zero_mul,
        mul_zero, add_zero, zero_add, mul_one, mul_neg, neg_mul, neg_neg, neg_zero] at hz ⊢)
    exact eq_of_sub_eq_zero (by linear_combination -hz)

private lemma koszul_exact_witness (i : Fin 3) (w : Fin 3 → Γ(Pmv K 2, Umv K 2 i))
    (hrow : ∀ b : Fin 3, ∑ a : Fin 3, w a * koszulEntry K i b a = 0) :
    ∀ a : Fin 3, w i * coordSec K 2 i a = w a := by
  have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2
  simp only [Fin.sum_univ_three, koszulEntry, mul_zero, mul_neg] at h0 h1 h2
  intro a
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
    simp only [coordSec_self, mul_one] at h0 h1 h2 ⊢
  all_goals
    rw [mul_comm]; exact eq_of_sub_eq_zero (by first
      | linear_combination -h0
      | linear_combination -h1
      | linear_combination -h2
      | linear_combination h0
      | linear_combination h1
      | linear_combination h2)

/-- **Three-variable Koszul resolution of `Ω¹_{ℙ²_K/K}`**:
`0 ⟶ 𝒪_P(-3) ⟶^{γ} ⨁_{Fin 3} 𝒪_P(-2) ⟶^{Φ̃} Ω¹_{P/K} ⟶ 0` is short exact on
`P = coordProjectiveSpace K (Fin 3)`. -/
theorem shortExact_coordProjTwoKoszul :
    (ShortComplex.mk (coordProjTwoKoszulGamma K) (coordProjTwoKoszulToDiff K)
      (coordProjTwoKoszulGamma_comp_toDiff K)).ShortExact := by
  have _ : (Omv K 2 (-3)).IsQuasicoherent := Proj.isQuasicoherent_twistingSheaf (𝒜mv K 2) (-3)
  have _ : (Omv K 2 (-2)).IsQuasicoherent := Proj.isQuasicoherent_twistingSheaf (𝒜mv K 2) (-2)
  have _ : (Omv K 2 (-1)).IsQuasicoherent := Proj.isQuasicoherent_twistingSheaf (𝒜mv K 2) (-1)
  have _ : (⨁ fun _ : Fin 3 ↦ Omv K 2 (-2)).IsQuasicoherent :=
    isQuasicoherent_biproduct_fin 3 (Omv K 2 (-2))
  have _ : (⨁ fun _ : Fin 3 ↦ Omv K 2 (-1)).IsQuasicoherent :=
    isQuasicoherent_biproduct_fin 3 (Omv K 2 (-1))
  have _ : (Ωmv K 2).IsQuasicoherent := isQuasicoherent_coordProjDiff K 2
  refine shortExact_of_forall_sectionsFunctor fun x ↦ ?_
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (by rw [iSup_Umv]; exact trivial : x ∈ ⨆ i, Umv K 2 i)
  have hUaff : IsAffineOpen (Umv K 2 i) := Proj.isAffineOpen_basicOpen (𝒜mv K 2)
    (MvPolynomial.X i) (X_mem_homogeneousSubmodule_one K (Fin 3) i) Nat.one_pos
  refine ⟨Umv K 2 i, hxi, hUaff, ?_⟩
  let e₃ := chartEquiv K 2 (-3) i (Umv K 2 i) le_rfl
  let e₂ := chartEulerO2Equiv K i
  let e₁ := chartEulerOEquiv K 2 i
  have _ : Mono (coordProjEulerAlpha K 2) := (shortExact_coordProjEuler K 2).mono_f
  have hα_inj : Function.Injective ((coordProjEulerAlpha K 2).app (Umv K 2 i)) :=
    (ModuleCat.mono_iff_injective _).mp
      (mono_sectionsFunctor_of_mono hUaff (coordProjEulerAlpha K 2))
  have hcomp_app : ∀ s : Γ(⨁ fun _ : Fin 3 ↦ Omv K 2 (-2), Umv K 2 i),
      (coordProjEulerAlpha K 2).app (Umv K 2 i) ((coordProjTwoKoszulToDiff K).app (Umv K 2 i) s) =
        (coordProjTwoKoszulCross K).app (Umv K 2 i) s := fun s ↦ by
    change (coordProjTwoKoszulToDiff K ≫ coordProjEulerAlpha K 2).app (Umv K 2 i) s = _
    rw [coordProjTwoKoszulToDiff_comp_alpha]
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]; intro y hy
    let w := e₂.symm y
    have hyw : y = e₂ w := (e₂.apply_symm_apply y).symm
    have hcross0 : (coordProjTwoKoszulCross K).app (Umv K 2 i) (e₂ w) = 0 := by
      rw [← hcomp_app, ← hyw]; change (coordProjEulerAlpha K 2).app (Umv K 2 i) _ = 0
      rw [show (coordProjTwoKoszulToDiff K).app (Umv K 2 i) y = 0 from hy, map_zero]
    rw [chartEuler_cross_eval] at hcross0
    have hrow : ∀ b : Fin 3, ∑ a : Fin 3, w a * koszulEntry K i b a = 0 := fun b ↦ by
      have hpi := congrArg ((biproduct.π (fun _ : Fin 3 ↦ Omv K 2 (-1)) b).app (Umv K 2 i)) hcross0
      rw [chartEulerOEquiv_pi, map_zero] at hpi
      exact (chartEquiv K 2 (-1) i (Umv K 2 i) le_rfl).injective
        (by rw [chartEquiv_apply, hpi, map_zero])
    refine ⟨e₃ (w i), ?_⟩
    change (coordProjTwoKoszulGamma K).app (Umv K 2 i) (e₃ (w i)) = y
    rw [chartEuler_gamma_eval, hyw]; exact congrArg e₂ (funext (koszul_exact_witness K i w hrow))
  · rw [ModuleCat.mono_iff_injective]; intro t₁ t₂ h
    apply e₃.symm.injective
    have h1 := chartEuler_gamma_eval K i (e₃.symm t₁)
    have h2 := chartEuler_gamma_eval K i (e₃.symm t₂)
    rw [show e₃ (e₃.symm t₁) = t₁ from e₃.apply_symm_apply t₁] at h1
    rw [show e₃ (e₃.symm t₂) = t₂ from e₃.apply_symm_apply t₂] at h2
    have hfun := congrFun (e₂.injective ((h1.symm.trans h).trans h2)) i
    simpa only [coordSec_self, mul_one] using hfun
  · rw [ModuleCat.epi_iff_surjective]; intro ξ
    let y := (coordProjEulerAlpha K 2).app (Umv K 2 i) ξ
    let z := e₁.symm y
    have hyz : y = e₁ z := (e₁.apply_symm_apply y).symm
    have hbeta0 : ∑ a : Fin 3, z a * coordSec K 2 i a = 0 := by
      rw [← chartEuler_beta_eval, ← hyz]
      have h0 : (coordProjEulerAlpha K 2 ≫ coordProjEulerBeta K 2).app (Umv K 2 i) ξ = 0 := by
        rw [coordProjEulerAlpha_comp_beta]; rfl
      exact h0
    obtain ⟨w, hw⟩ := koszul_surj_witness K i z hbeta0
    refine ⟨e₂ w, hα_inj ?_⟩
    change (coordProjEulerAlpha K 2).app (Umv K 2 i)
      ((coordProjTwoKoszulToDiff K).app (Umv K 2 i) (e₂ w)) = y
    rw [hcomp_app, chartEuler_cross_eval, hyz]; exact congrArg e₁ (funext hw)

private lemma coeff_eq_zero_of_sum_coordSec_eq_zero (c : Fin 3 → K)
    (h : ∑ a : Fin 3,
      (((Pmv K 2).baseRingToStructurePresheaf K).app (op (Umv K 2 0)) (c a)) *
        coordSec K 2 0 a = 0) : c = 0 := by
  let _ := instAlgebraCoordChart K 2 0
  let e := (chartRingAlgEquiv K 2 0).symm
  have hpoly := congrArg e h
  rw [map_sum, map_zero, Fin.sum_univ_three] at hpoly
  have hC : ∀ a : Fin 3,
      e (((Pmv K 2).baseRingToStructurePresheaf K).app (op (Umv K 2 0)) (c a)) =
        MvPolynomial.C (c a) := fun a ↦ e.commutes (c a)
  have h0 : e (coordSec K 2 0 0) = 1 := by rw [coordSec_self, map_one]
  have h1 : e (coordSec K 2 0 1) = MvPolynomial.X 0 := by
    rw [show (1 : Fin 3) = (0 : Fin 3).succAbove 0 from rfl, ← chartRingAlgEquiv_X]
    exact e.apply_symm_apply _
  have h2 : e (coordSec K 2 0 2) = MvPolynomial.X 1 := by
    rw [show (2 : Fin 3) = (0 : Fin 3).succAbove 1 from rfl, ← chartRingAlgEquiv_X]
    exact e.apply_symm_apply _
  simp only [map_mul, hC, h0, h1, h2, mul_one] at hpoly
  have hev : ∀ x y : K, c 0 + c 1 * x + c 2 * y = 0 := fun x y ↦ by
    have hv := congrArg (MvPolynomial.eval (fun | (0 : Fin 2) => x | 1 => y)) hpoly
    simpa only [map_add, map_mul, map_zero, MvPolynomial.eval_C, MvPolynomial.eval_X] using hv
  have hc0 : c 0 = 0 := by simpa only [mul_zero, add_zero] using hev 0 0
  have hc1 : c 1 = 0 := by have h' := hev 1 0; linear_combination h' - hc0
  have hc2 : c 2 = 0 := by have h' := hev 0 1; linear_combination h' - hc0
  funext a; fin_cases a <;> assumption

/-- Linear independence of the three Euler evaluation components on
`coordProjectiveSpace K (Fin 3)`: if a `biproduct.lift` of `K`-scalar endomorphisms of
`𝒪(-1)` vanishes upon composition with `coordProjEulerBeta K 2`, all three scalars are zero. -/
theorem coordProjEulerBeta_linearIndependent_coeff (c : Fin 3 → K)
    (f : Fin 3 → (coordProjTwistingSheaf K 2 (-1) ⟶ coordProjTwistingSheaf K 2 (-1)))
    (hf : ∀ a s, (f a).app (coordBasicOpen K (Fin 3) 0) s =
      (((coordProjectiveSpace K (Fin 3)).baseRingToStructurePresheaf K).app
        (op (coordBasicOpen K (Fin 3) 0)) (c a)) • s)
    (h0 : biproduct.lift f ≫ coordProjEulerBeta K 2 = 0) : c = 0 := by
  let g := chartGen K 2 (-1) 0 (Umv K 2 0) le_rfl
  have hsum : (biproduct.lift f ≫ coordProjEulerBeta K 2).app (Umv K 2 0) g = 0 := by rw [h0]; rfl
  have hl : (biproduct.lift f).app (Umv K 2 0) g =
      chartEulerOEquiv K 2 0
        (fun a ↦ ((Pmv K 2).baseRingToStructurePresheaf K).app (op (Umv K 2 0)) (c a)) := by
    apply (biproductSectionsEquiv (fun _ : Fin 3 ↦ Omv K 2 (-1)) (Umv K 2 0)).injective
    funext a; rw [biproductSectionsEquiv_apply, biproductSectionsEquiv_apply, chartEulerOEquiv_pi]
    change (biproduct.lift f ≫ biproduct.π (fun _ : Fin 3 ↦ Omv K 2 (-1)) a).app
        (Umv K 2 0) g = _
    rw [biproduct.lift_π]; exact hf a g
  change (coordProjEulerBeta K 2).app (Umv K 2 0) ((biproduct.lift f).app (Umv K 2 0) g) = 0
    at hsum
  rw [hl, chartEuler_beta_eval] at hsum
  exact coeff_eq_zero_of_sum_coordSec_eq_zero K c hsum

/-- Linear independence of the three Koszul inclusion components on
`coordProjectiveSpace K (Fin 3)`: if `coordProjTwoKoszulGamma K` followed by a
`biproduct.desc` of `K`-scalar endomorphisms of `𝒪(-2)` vanishes, all three scalars are zero. -/
theorem coordProjTwoKoszulGamma_linearIndependent_coeff (c : Fin 3 → K)
    (f : Fin 3 → (coordProjTwistingSheaf K 2 (-2) ⟶ coordProjTwistingSheaf K 2 (-2)))
    (hf : ∀ a s, (f a).app (coordBasicOpen K (Fin 3) 0) s =
      (((coordProjectiveSpace K (Fin 3)).baseRingToStructurePresheaf K).app
        (op (coordBasicOpen K (Fin 3) 0)) (c a)) • s)
    (h0 : coordProjTwoKoszulGamma K ≫ biproduct.desc f = 0) : c = 0 := by
  let g := chartGen K 2 (-3) 0 (Umv K 2 0) le_rfl
  have hsum : (coordProjTwoKoszulGamma K ≫ biproduct.desc f).app (Umv K 2 0) g = 0 := by
    rw [h0]; rfl
  have hg : (coordProjTwoKoszulGamma K).app (Umv K 2 0) g =
      chartEulerO2Equiv K 0 (fun a ↦ coordSec K 2 0 a) := by
    have h := chartEuler_gamma_eval K 0 1
    rw [chartEquiv_apply, one_smul] at h; simpa only [one_mul] using h
  change (biproduct.desc f).app (Umv K 2 0)
      ((coordProjTwoKoszulGamma K).app (Umv K 2 0) g) = 0 at hsum
  rw [hg] at hsum
  change ((biproduct.desc f).app (Umv K 2 0)).hom
      (∑ a : Fin 3, (biproduct.ι (fun _ : Fin 3 ↦ Omv K 2 (-2)) a).app (Umv K 2 0)
        (chartEquiv K 2 (-2) 0 (Umv K 2 0) le_rfl (coordSec K 2 0 a))) = 0 at hsum
  rw [map_sum] at hsum
  have hterm : ∀ a : Fin 3, ((biproduct.desc f).app (Umv K 2 0))
      ((biproduct.ι (fun _ : Fin 3 ↦ Omv K 2 (-2)) a).app (Umv K 2 0)
        (chartEquiv K 2 (-2) 0 (Umv K 2 0) le_rfl (coordSec K 2 0 a))) =
      ((((Pmv K 2).baseRingToStructurePresheaf K).app (op (Umv K 2 0)) (c a)) *
        coordSec K 2 0 a) • chartGen K 2 (-2) 0 (Umv K 2 0) le_rfl := fun a ↦ by
    change (biproduct.ι (fun _ : Fin 3 ↦ Omv K 2 (-2)) a ≫ biproduct.desc f).app (Umv K 2 0) _ = _
    rw [biproduct.ι_desc, chartEquiv_apply, Scheme.Modules.Hom.app_smul, hf, smul_smul, mul_comm]
  simp only [hterm, ← Finset.sum_smul] at hsum
  have hsum' : (∑ a : Fin 3,
      (((Pmv K 2).baseRingToStructurePresheaf K).app (op (Umv K 2 0)) (c a)) *
        coordSec K 2 0 a) = 0 :=
    (chartEquiv K 2 (-2) 0 (Umv K 2 0) le_rfl).injective
      (by rw [chartEquiv_apply, hsum, map_zero])
  exact coeff_eq_zero_of_sum_coordSec_eq_zero K c hsum'

end CoordTwoKoszul

end PaperLib.AlgebraicGeometry
