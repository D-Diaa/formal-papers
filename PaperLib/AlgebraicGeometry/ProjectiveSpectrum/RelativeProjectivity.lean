/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Morphisms.ProjectiveBundle
public import PaperLib.AlgebraicGeometry.RelativeProj.Veronese.Algebra

import PaperLib.AlgebraicGeometry.RelativeProj.DegreeZero.Emptiness
import PaperLib.AlgebraicGeometry.RelativeProj.Veronese.Iso
import PaperLib.AlgebraicGeometry.RelativeProj.Veronese.Sections
import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.AffineRestriction
import TauCeti.AlgebraicGeometry.RelativeProj.ClosedImmersion

/-!
# Grothendieck's Relative Projectivity Theorem

For a scheme `X` and an `ℕ`-graded commutative quasi-coherent `𝒪_X`-algebra `A`, this module
establishes Grothendieck's relative projectivity theorem for `p_A : Proj_X(A) ⟶ X` and exhibits a
non-degree-one-generated projective witness over any nontrivial affine base (and in particular over
`Spec ℚ`):

* When `A` is generated in degree one, the canonical graded algebra morphism
  `Sym_{𝒪_X}(A_1) ⟶ A` induces a closed immersion
  `relativeProjToProjectiveBundle A hgen : Proj_X(A) ⟶ ℙ_X(A_1)` over `X`. Consequently, if `A_1`
  is of finite type, then `A.relativeProjToBase` is projective
  (`isProjective_relativeProjToBase_of_isGeneratedInDegreeOne`).
* Over a quasi-compact base scheme `[CompactSpace X]`, if `A(U)` is a finite-type
  `Γ(X, U)`-algebra and `Γ(A.X 0, U)` is a finite `Γ(X, U)`-module on every affine open `U ⊆ X`,
  affine communication and Veronese degree-one generation produce a positive integer `d > 0` such
  that `A.veronese d` is generated in degree one and `A.X d` is of finite type
  (`exists_veronese_isGeneratedInDegreeOne_and_isFiniteType`). Composing with the canonical Veronese
  isomorphism `A.relativeProjVeroneseIso d` yields projectivity of `A.relativeProjToBase`
  (`isProjective_relativeProjToBase_of_finiteType`).
* Over any nontrivial affine base `X = Spec (.of R)` (and in particular over `X = Spec (.of ℚ)`),
  the even-degree unit graded algebra `evenUnitAlgebra X` (with `𝒪_X` in even degrees and `0` in
  odd degrees) has `B_0 ≅ 𝒪_X` and `B_1 = 0`, is finitely generated on affine opens, is not
  generated in degree one, has `B^{(2)}` generated in degree one, and has nonempty projective
  relative `Proj`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.relativeProjToProjectiveBundle`: canonical closed
  immersion `Proj_X(A) ⟶ ℙ_X(A_1)` over `X` when `A` is generated in degree one.
* `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.evenUnitAlgebra`: the even-degree unit graded
  quasi-coherent `𝒪_X`-algebra having `𝒪_X` in even degrees and `0` in odd degrees.
* `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.evenUnitAlgebraZeroIso`: canonical isomorphism
  `(evenUnitAlgebra X).obj.X 0 ≅ 𝟙_ X.Modules`.

## Main results

* `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.isClosedImmersion_relativeProjToProjectiveBundle`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.relativeProjToProjectiveBundle_toBase`, and
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum`
  `.isProjective_relativeProjToBase_of_isGeneratedInDegreeOne`:
  degree-one generated relative projectivity over an arbitrary scheme.
* `PaperLib.AlgebraicGeometry.ProjectiveSpectrum`
  `.exists_veronese_isGeneratedInDegreeOne_and_isFiniteType` and
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.isProjective_relativeProjToBase_of_finiteType`:
  Grothendieck's relative projectivity theorem over a quasi-compact base.
* `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.isZero_evenUnitAlgebra_obj_X_one`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.finiteType_gradedSections_evenUnitAlgebra`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.finite_gradedSections_zero_evenUnitAlgebra`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum`
  `.isGeneratedInDegreeOne_veronese_two_evenUnitAlgebra`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.isProjective_relativeProjToBase_evenUnitAlgebra`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.not_isGeneratedInDegreeOne_evenUnitAlgebra_spec`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.nonempty_relativeProj_evenUnitAlgebra_spec`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum`
  `.exists_not_isGeneratedInDegreeOne_isProjective_spec`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum`
  `.not_isGeneratedInDegreeOne_evenUnitAlgebra_specRat`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.nonempty_relativeProj_evenUnitAlgebra_specRat`,
  and `PaperLib.AlgebraicGeometry.ProjectiveSpectrum`
  `.exists_not_isGeneratedInDegreeOne_isProjective_specRat`:
  properties of the even-degree unit algebra and non-degree-one-generated projective witnesses.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique : II. Étude globale
  élémentaire de quelques classes de morphismes*, Publ. Math. IHÉS **8** (1961), 5–222,
  §3.1–§5.5 (`doi:10.1007/bf02699291`).
* U. Görtz and T. Wedhorn, *Algebraic Geometry I: Schemes with Examples and Exercises*,
  Vieweg+Teubner, 2010 (`doi:10.1007/978-3-8348-9722-0`).
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer, 1977
  (`doi:10.1007/978-1-4757-3849-0`).
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford Graduate Texts in Mathematics **6**,
  Oxford University Press, 2002 (`doi:10.1093/oso/9780198502845.001.0001`).
* D. Eisenbud and J. Harris, *The Geometry of Schemes*, Graduate Texts in Mathematics **197**,
  Springer, 2000 (`doi:10.1007/b97680`).

## Tags

relative proj, projective morphism, projective bundle, Veronese subalgebra, quasi-coherent algebra
-/

public section

open CategoryTheory Limits MonoidalCategory MonObj Opposite DirectSum
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped ZeroObject

namespace PaperLib.AlgebraicGeometry.ProjectiveSpectrum

universe u

/-! ### 1. Grothendieck's relative projectivity theorem -/

noncomputable section RelativeProjectivity

variable {X : Scheme.{u}}

private def degreeOneIso (A : CommMon (GradedObject ℕ X.Modules))
    [∀ n, (A.X n).IsQuasicoherent] :
    GradedQuasicoherentAlgebra.degreeOne.obj
        (⟨A, (isGradedQuasicoherentAlgebra_iff A).mpr inferInstance⟩ :
          GradedQuasicoherentAlgebra X) ≅
      (⟨A.X 1, inferInstance⟩ : QuasicoherentSheaf X) :=
  ObjectProperty.isoMk _ (eqToIso (GradedQuasicoherentAlgebra.degree_obj_obj _ 1))

/-- For `A` generated in degree one, the canonical closed immersion
`Proj_X(A) ⟶ ℙ_X(A_1)` over `X` induced by `Sym_{𝒪_X}(A_1) ⟶ A`. -/
def relativeProjToProjectiveBundle (A : CommMon (GradedObject ℕ X.Modules))
    [∀ n, (A.X n).IsQuasicoherent] (hgen : A.IsGeneratedInDegreeOne) :
    A.relativeProj ⟶ X.projectiveBundle ⟨A.X 1, inferInstance⟩ :=
  let A' : GradedQuasicoherentAlgebra X :=
    ⟨A, (isGradedQuasicoherentAlgebra_iff A).mpr inferInstance⟩
  CommMon.relativeProjMap
    (gradedSymmetricAlgebraLift (𝟙 (GradedQuasicoherentAlgebra.degreeOne.obj A'))).hom
    (fun U hU ↦ HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _
      (GradedQuasicoherentAlgebra.grade_subset_range_gradedSymmetricAlgebraLift A' U hU
        (CommMon.isGeneratedInDegreeOne_iff_adjoin_zero_union_one_eq_top.mp hgen U hU))) ≫
    (Scheme.projectiveBundleCongr (degreeOneIso A).symm).hom

/-- `relativeProjToProjectiveBundle A hgen : Proj_X(A) ⟶ ℙ_X(A_1)` is a closed immersion. -/
instance isClosedImmersion_relativeProjToProjectiveBundle (A : CommMon (GradedObject ℕ X.Modules))
    [∀ n, (A.X n).IsQuasicoherent] (hgen : A.IsGeneratedInDegreeOne) :
    IsClosedImmersion (relativeProjToProjectiveBundle A hgen) :=
  let A' : GradedQuasicoherentAlgebra X :=
    ⟨A, (isGradedQuasicoherentAlgebra_iff A).mpr inferInstance⟩
  @IsClosedImmersion.comp _ _ _ _ _
    (GradedQuasicoherentAlgebra.isClosedImmersion_relativeProjMap_gradedSymmetricAlgebraLift
      A' hgen)
    (Scheme.isClosedImmersion_projectiveBundleCongr_hom _)

/-- `relativeProjToProjectiveBundle A hgen` commutes with the structure morphisms to `X`. -/
@[reassoc (attr := simp)]
theorem relativeProjToProjectiveBundle_toBase (A : CommMon (GradedObject ℕ X.Modules))
    [∀ n, (A.X n).IsQuasicoherent] (hgen : A.IsGeneratedInDegreeOne) :
    relativeProjToProjectiveBundle A hgen ≫ X.projectiveBundleToBase ⟨A.X 1, inferInstance⟩ =
      A.relativeProjToBase :=
  (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) (Scheme.projectiveBundleCongr_hom_toBase (degreeOneIso A).symm)).trans
      (CommMon.relativeProjMap_relativeProjToBase _ _)

/-- **Grothendieck's relative projectivity theorem (degree-one case)**: if `A` is generated in
degree one and `A.X 1` is of finite type, then `A.relativeProjToBase` is projective. -/
theorem isProjective_relativeProjToBase_of_isGeneratedInDegreeOne
    (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]
    (hgen : A.IsGeneratedInDegreeOne) [(A.X 1).IsFiniteType] :
    IsProjective A.relativeProjToBase :=
  ⟨⟨⟨A.X 1, inferInstance⟩, inferInstance, relativeProjToProjectiveBundle A hgen,
    inferInstance, relativeProjToProjectiveBundle_toBase A hgen⟩⟩

private lemma adjoin_eq_top_of_span_eq_top_of_isLocalizationAway
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ]
    {I : Type*} [Finite I] (g : I → R) (hspan : Ideal.span (Set.range g) = ⊤)
    (hloc : ∀ i : I, ∀ (k : ℕ) (x : B), x ∈ ℬ k →
      ∃ n : ℕ, (g i ^ n) • x ∈ Algebra.adjoin R ((ℬ 0 : Set B) ∪ ℬ 1)) :
    Algebra.adjoin R ((ℬ 0 : Set B) ∪ ℬ 1) = ⊤ := by
  have : Fintype I := Fintype.ofFinite I
  refine top_unique fun x _ ↦ ?_; classical
  rw [← DirectSum.sum_support_decompose ℬ x]
  refine sum_mem fun k _ ↦ ?_
  choose n hn using fun i : I ↦ hloc i k (DirectSum.decompose ℬ x k : B)
    (DirectSum.decompose ℬ x k).2
  have hpow_span : Ideal.span (Set.range fun i : I ↦ g i ^ n i) = ⊤ := by
    rw [← Ideal.radical_eq_top, eq_top_iff, ← hspan, Ideal.span_le]
    rintro _ ⟨i, rfl⟩; exact ⟨n i, Ideal.subset_span ⟨i, rfl⟩⟩
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun] at hpow_span
  obtain ⟨c, hc⟩ := hpow_span
  have hdecomp : (DirectSum.decompose ℬ x k : B) =
      ∑ i : I, c i • ((g i ^ n i) • (DirectSum.decompose ℬ x k : B)) := by
    calc (DirectSum.decompose ℬ x k : B)
        = (1 : R) • (DirectSum.decompose ℬ x k : B) := (one_smul R _).symm
      _ = (∑ i : I, c i * g i ^ n i) • (DirectSum.decompose ℬ x k : B) := by rw [← hc]
      _ = ∑ i : I, (c i * g i ^ n i) • (DirectSum.decompose ℬ x k : B) := Finset.sum_smul ..
      _ = ∑ i : I, c i • ((g i ^ n i) • (DirectSum.decompose ℬ x k : B)) :=
            Finset.sum_congr rfl fun i _ ↦ mul_smul ..
  rw [hdecomp]; exact sum_mem fun i _ ↦ Subalgebra.smul_mem _ (hn i) (c i)

private lemma exists_pow_smul_mem_subalgebra_of_isLocalization
    {R Rf AW Af : Type*} [CommRing R] [CommRing Rf] [CommRing AW] [CommRing Af]
    [Algebra R Rf] [Algebra R AW] [Algebra Rf Af]
    (ρ : AW →+* Af) (f : R) (S₀ : Subalgebra R AW)
    (hlocR : IsLocalization (Submonoid.powers f) Rf)
    (hlocA : @IsLocalization AW _ (Submonoid.powers (algebraMap R AW f)) Af _ ρ.toAlgebra)
    (hcomp : ∀ r : R, ρ (algebraMap R AW r) = algebraMap Rf Af (algebraMap R Rf r))
    {s : Set Af} (hs_top : Algebra.adjoin Rf s = ⊤)
    (hs_clear : ∀ z ∈ s, ∃ n : ℕ, ∃ y ∈ S₀, ρ y = ρ (algebraMap R AW (f ^ n)) * z)
    (x : AW) :
    ∃ n : ℕ, (f ^ n) • x ∈ S₀ := by
  let _ : Algebra AW Af := ρ.toAlgebra
  let T : Subalgebra Rf Af :=
    { carrier := {z | ∃ n : ℕ, ∃ y ∈ S₀, ρ y = ρ (algebraMap R AW (f ^ n)) * z}
      mul_mem' := by
        rintro _ _ ⟨n₁, y₁, hy₁, h₁⟩ ⟨n₂, y₂, hy₂, h₂⟩
        refine ⟨n₁ + n₂, y₁ * y₂, mul_mem hy₁ hy₂, ?_⟩
        rw [map_mul, h₁, h₂, pow_add, map_mul, map_mul]; ring
      one_mem' := ⟨0, 1, one_mem _, by simp⟩
      add_mem' := by
        rintro _ _ ⟨n₁, y₁, hy₁, h₁⟩ ⟨n₂, y₂, hy₂, h₂⟩
        refine ⟨n₁ + n₂, (f ^ n₂) • y₁ + (f ^ n₁) • y₂,
          add_mem (Subalgebra.smul_mem S₀ hy₁ _) (Subalgebra.smul_mem S₀ hy₂ _), ?_⟩
        rw [map_add, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, h₁, h₂,
          pow_add, map_mul, map_mul]; ring
      zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
      algebraMap_mem' := fun r' ↦ by
        have := hlocR
        obtain ⟨⟨r, ⟨_, m, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers f) r'
        refine ⟨m, algebraMap R AW r, Subalgebra.algebraMap_mem S₀ r, ?_⟩
        rw [hcomp r, hcomp (f ^ m),
          show algebraMap R Rf r = algebraMap R Rf (f ^ m) * r' by
            simpa only [_root_.mul_comm] using hr.symm, map_mul] }
  have hT_top : T = ⊤ := top_unique <| hs_top.ge.trans <| Algebra.adjoin_le hs_clear
  obtain ⟨n₁, y, hy, hEq⟩ := (hT_top ▸ Algebra.mem_top : ρ x ∈ T)
  have hEq' : algebraMap AW Af y = algebraMap AW Af ((f ^ n₁) • x) := by
    change ρ y = ρ ((f ^ n₁) • x)
    rw [Algebra.smul_def, map_mul]; exact hEq
  obtain ⟨⟨_, n₂, rfl⟩, hkill⟩ :=
    IsLocalization.exists_of_eq (M := Submonoid.powers (algebraMap R AW f)) hEq'
  refine ⟨n₂ + n₁, ?_⟩
  have hkill' : (algebraMap R AW f ^ n₂) * y = (algebraMap R AW f ^ n₂) * ((f ^ n₁) • x) := hkill
  have hEq'' : (f ^ (n₂ + n₁)) • x = (f ^ n₂) • y := by
    rw [pow_add, mul_smul, Algebra.smul_def (f ^ n₂), Algebra.smul_def (f ^ n₂), map_pow]
    exact hkill'.symm
  rw [hEq'']
  exact Subalgebra.smul_mem S₀ hy (f ^ n₂)

private lemma exists_pow_smul_mem_adjoin_of_basicOpen
    (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]
    (W : X.affineOpens) (f : Γ(X, W.1))
    (hloc : Algebra.adjoin Γ(X, X.basicOpen f)
      ((A.gradedSectionsGrading (X.basicOpen f) 0 : Set (⨁ n, Γ(A.X n, X.basicOpen f))) ∪
        A.gradedSectionsGrading (X.basicOpen f) 1) = ⊤)
    (x : ⨁ n, Γ(A.X n, W.1)) :
    ∃ n : ℕ, (f ^ n) • x ∈ Algebra.adjoin Γ(X, W.1)
      ((A.gradedSectionsGrading W.1 0 : Set (⨁ n, Γ(A.X n, W.1))) ∪
        A.gradedSectionsGrading W.1 1) := by
  let S₀ : Subalgebra Γ(X, W.1) (⨁ n, Γ(A.X n, W.1)) :=
    Algebra.adjoin Γ(X, W.1)
      ((A.gradedSectionsGrading W.1 0 : Set (⨁ n, Γ(A.X n, W.1))) ∪
        A.gradedSectionsGrading W.1 1)
  have hpiece : ∀ (j : ℕ) (z : ⨁ n, Γ(A.X n, X.basicOpen f)),
      (∀ s : Γ(A.X j, W.1), DirectSum.of (fun n ↦ Γ(A.X n, W.1)) j s ∈ S₀) →
      z ∈ A.gradedSectionsGrading (X.basicOpen f) j →
      ∃ m : ℕ, ∃ y ∈ S₀,
        A.restrictGradedSections (homOfLE (X.basicOpen_le f)) y =
          A.restrictGradedSections (homOfLE (X.basicOpen_le f))
            (algebraMap Γ(X, W.1) (⨁ n, Γ(A.X n, W.1)) (f ^ m)) * z := by
    intro j z hS hz; obtain ⟨s', rfl⟩ := DirectSum.mem_summand.mp hz
    have := (A.X j).isLocalizedModule_basicOpenRestrict W.2 f
    obtain ⟨⟨s₀, ⟨_, m, rfl⟩⟩, hm'⟩ :=
      IsLocalizedModule.surj (Submonoid.powers f) ((A.X j).basicOpenRestrict f) s'
    have hm'' : (f ^ m) • s' = (A.X j).basicOpenRestrict f s₀ := hm'
    refine ⟨m, DirectSum.of (fun n ↦ Γ(A.X n, W.1)) j s₀, hS s₀, ?_⟩
    rw [CommMon.restrictGradedSections_algebraMap, ← Algebra.smul_def,
      A.restrictGradedSections_of, ← DirectSum.of_smul]
    congr 1
    rw [← Scheme.Modules.basicOpenRestrict_apply (A.X j) f s₀, ← hm'',
      ← algebraMap_smul Γ(X, X.basicOpen f) (f ^ m) s']
    rfl
  exact exists_pow_smul_mem_subalgebra_of_isLocalization
    (A.restrictGradedSections (homOfLE (X.basicOpen_le f))) f S₀
    (W.2.isLocalization_basicOpen f)
    (A.isLocalization_gradedSections_basicOpen W.2 f)
    (fun r ↦ A.restrictGradedSections_algebraMap (homOfLE (X.basicOpen_le f)) r)
    hloc
    (fun z hz ↦ hz.elim
      (hpiece 0 z fun s ↦ Algebra.subset_adjoin (Or.inl (A.of_mem_gradedSectionsGrading 0 s)))
      (hpiece 1 z fun s ↦ Algebra.subset_adjoin (Or.inr (A.of_mem_gradedSectionsGrading 1 s))))
    x

private theorem isGeneratedInDegreeOne_of_affine_open_cover
    (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]
    {I : Type*} (U : I → X.affineOpens) (hU : (⨆ i, (U i : X.Opens)) = ⊤)
    (hgen : ∀ i, Algebra.adjoin (A.gradedSectionsGrading (U i).1 0)
      (A.gradedSectionsGrading (U i).1 1 : Set (⨁ n, Γ(A.X n, (U i).1))) = ⊤) :
    A.IsGeneratedInDegreeOne := by
  rw [CommMon.isGeneratedInDegreeOne_iff_adjoin_zero_union_one_eq_top]; intro V hV
  let P : X.affineOpens → Prop := fun W ↦
    Algebra.adjoin Γ(X, W.1)
      ((A.gradedSectionsGrading W.1 0 : Set (⨁ n, Γ(A.X n, W.1))) ∪
        A.gradedSectionsGrading W.1 1) = ⊤
  change P ⟨V, hV⟩
  refine of_affine_open_cover U hU ⟨V, hV⟩
    (fun W f hW ↦ A.adjoin_gradedSectionsGrading_zero_union_one_eq_top_of_le
      W.2 (X.affineBasicOpen f).2 (X.basicOpen_le f) hW)
    (fun W s hs hloc ↦ ?_)
    (fun i ↦ (TauCeti.GradedAlgebra.adjoin_grade_zero_union_grade_one_eq_top_iff
      (A.gradedSectionsGrading (U i).1)).mpr (hgen i))
  classical
  let g : s → Γ(X, W.1) := fun f ↦ f.1
  have hspan : Ideal.span (Set.range g) = ⊤ := by
    have hr : Set.range g = (s : Set Γ(X, W.1)) := Subtype.range_coe; rwa [hr]
  exact adjoin_eq_top_of_span_eq_top_of_isLocalizationAway (A.gradedSectionsGrading W.1) g hspan
    fun f _ x _ ↦ exists_pow_smul_mem_adjoin_of_basicOpen A W (g f) (hloc f) x

private lemma mem_adjoin_veroneseSubmodule_of_mem_pow
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ] (d : ℕ)
    (hpow : ∀ ⦃m : ℕ⦄, m ≠ 0 → ℬ (m * d) = (ℬ d) ^ m) :
    ∀ {m : ℕ}, 0 < m → ∀ (a : B), a ∈ (ℬ d) ^ m →
      ∀ (ha : a ∈ GradedAlgebra.veroneseSubalgebra ℬ d),
        (⟨a, ha⟩ : GradedAlgebra.veroneseSubalgebra ℬ d) ∈
          Algebra.adjoin (GradedAlgebra.veroneseSubmodule ℬ d 0)
            (GradedAlgebra.veroneseSubmodule ℬ d 1 :
              Set (GradedAlgebra.veroneseSubalgebra ℬ d)) := by
  intro m hm
  induction m with
  | zero => exact absurd hm (lt_irrefl 0)
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · intro a ha _
      rw [pow_one] at ha
      exact Algebra.subset_adjoin
        ((GradedAlgebra.mem_veroneseSubmodule_iff ℬ).mpr (by simpa only [Nat.one_mul] using ha))
    · intro a ha _
      rw [pow_succ'] at ha
      suffices h : ∀ b ∈ ℬ d * (ℬ d) ^ m,
          ∃ (hb : b ∈ GradedAlgebra.veroneseSubalgebra ℬ d),
            (⟨b, hb⟩ : GradedAlgebra.veroneseSubalgebra ℬ d) ∈
              Algebra.adjoin (GradedAlgebra.veroneseSubmodule ℬ d 0)
                (GradedAlgebra.veroneseSubmodule ℬ d 1 :
                  Set (GradedAlgebra.veroneseSubalgebra ℬ d)) by
        obtain ⟨_, hmem⟩ := h a ha; exact hmem
      intro b hb
      refine Submodule.mul_induction_on hb (fun u hu v hv ↦ ?_) fun _ _ h₁ h₂ ↦ ?_
      · have huV : u ∈ GradedAlgebra.veroneseSubalgebra ℬ d :=
          GradedAlgebra.mem_veroneseSubalgebra_of_mem_mul ℬ (n := 1)
            (by simpa only [Nat.one_mul] using hu)
        have hvV : v ∈ GradedAlgebra.veroneseSubalgebra ℬ d :=
          GradedAlgebra.mem_veroneseSubalgebra_of_mem_mul ℬ
            (by rwa [hpow hm0])
        have hu1 : (⟨u, huV⟩ : GradedAlgebra.veroneseSubalgebra ℬ d) ∈
            GradedAlgebra.veroneseSubmodule ℬ d 1 :=
          (GradedAlgebra.mem_veroneseSubmodule_iff ℬ).mpr (by simpa only [Nat.one_mul] using hu)
        exact ⟨mul_mem huV hvV, mul_mem (Algebra.subset_adjoin hu1)
          (ih (Nat.pos_of_ne_zero hm0) v hv hvV)⟩
      · obtain ⟨hb₁, h₁⟩ := h₁; obtain ⟨hb₂, h₂⟩ := h₂
        exact ⟨add_mem hb₁ hb₂, add_mem h₁ h₂⟩

private lemma veronese_adjoin_eq_top_of_grade_mul_eq_pow
    (A : CommMon (GradedObject ℕ X.Modules)) (d : ℕ) [NeZero d] (W : X.Opens)
    (hW : ∀ ⦃m : ℕ⦄, m ≠ 0 →
      A.gradedSectionsGrading W (m * d) = (A.gradedSectionsGrading W d) ^ m) :
    Algebra.adjoin ((A.veronese d).gradedSectionsGrading W 0)
      ((A.veronese d).gradedSectionsGrading W 1 : Set (⨁ n, Γ((A.veronese d).X n, W))) = ⊤ := by
  let e := A.veroneseSectionsAlgEquiv d W
  let S : Subalgebra ((A.veronese d).gradedSectionsGrading W 0) (⨁ n, Γ((A.veronese d).X n, W)) :=
    Algebra.adjoin ((A.veronese d).gradedSectionsGrading W 0)
      ((A.veronese d).gradedSectionsGrading W 1 : Set (⨁ n, Γ((A.veronese d).X n, W)))
  have hpush : ∀ w ∈ Algebra.adjoin
      (GradedAlgebra.veroneseSubmodule (A.gradedSectionsGrading W) d 0)
      (GradedAlgebra.veroneseSubmodule (A.gradedSectionsGrading W) d 1 :
        Set (GradedAlgebra.veroneseSubalgebra (A.gradedSectionsGrading W) d)),
      e.symm w ∈ S := by
    intro w hw
    induction hw using Algebra.adjoin_induction with
    | mem u hu =>
      have hu' : e.symm u ∈ (A.veronese d).gradedSectionsGrading W 1 := by
        rw [← A.veroneseSectionsSubmoduleGradedHomInv_apply d W u]
        exact (A.veroneseSectionsSubmoduleGradedHomInv d W).map_mem hu
      exact Algebra.subset_adjoin hu'
    | algebraMap c =>
      have hc0 : e.symm c.1 ∈ (A.veronese d).gradedSectionsGrading W 0 := by
        rw [← A.veroneseSectionsSubmoduleGradedHomInv_apply d W c.1]
        exact (A.veroneseSectionsSubmoduleGradedHomInv d W).map_mem c.2
      exact Subalgebra.algebraMap_mem S ⟨e.symm c.1, hc0⟩
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | mul _ _ _ _ h₁ h₂ => rw [map_mul]; exact mul_mem h₁ h₂
  refine top_unique fun z hz ↦ ?_; clear hz
  induction z using DirectSum.induction_on with
  | zero => exact zero_mem _
  | of m x =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 : DirectSum.of (fun n ↦ Γ((A.veronese d).X n, W)) 0 x ∈
          (A.veronese d).gradedSectionsGrading W 0 :=
        (A.veronese d).of_mem_gradedSectionsGrading 0 x
      exact Subalgebra.algebraMap_mem S ⟨DirectSum.of (fun n ↦ Γ((A.veronese d).X n, W)) 0 x, h0⟩
    · have ha : ((e (DirectSum.of _ m x) : _) : ⨁ n, Γ(A.X n, W)) ∈
          (A.gradedSectionsGrading W d) ^ m := by
        rw [CommMon.veroneseSectionsAlgEquiv_apply, CommMon.coe_veroneseSectionsToSubalgebra_of,
          ← hW hm.ne']
        exact A.of_mem_gradedSectionsGrading (m * d) (CommMon.veroneseSectionCast A d W m x)
      have hmem := hpush (e (DirectSum.of _ m x))
        (mem_adjoin_veroneseSubmodule_of_mem_pow (A.gradedSectionsGrading W) d hW hm _ ha _)
      rwa [e.symm_apply_apply] at hmem
  | add _ _ hz₁ hz₂ => exact add_mem hz₁ hz₂

private def gradedSectionsSummandLinearEquiv (A : CommMon (GradedObject ℕ X.Modules))
    (U : X.Opens) (d : ℕ) : Γ(A.X d, U) ≃ₗ[Γ(X, U)] A.gradedSectionsGrading U d where
  toFun s := ⟨DirectSum.of (fun n ↦ Γ(A.X n, U)) d s, A.of_mem_gradedSectionsGrading d s⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' r s := Subtype.ext (DirectSum.of_smul (R := (Γ(X, U) : Type u))
    (M := fun n ↦ Γ(A.X n, U)) d r s)
  invFun y := y.1 d
  left_inv s := DirectSum.of_eq_same (β := fun n ↦ Γ(A.X n, U)) d s
  right_inv y := Subtype.ext <| by
    obtain ⟨s, hs⟩ := DirectSum.mem_summand.mp y.2
    change DirectSum.of (fun n ↦ Γ(A.X n, U)) d (y.1 d) = y.1
    rw [← hs, DirectSum.of_eq_same (β := fun n ↦ Γ(A.X n, U))]

/-- **Veronese degree-one generation and finite type over a quasi-compact base**:
over `[CompactSpace X]`, if `A(U)` is a finite-type `Γ(X, U)`-algebra and `Γ(A.X 0, U)` is a finite
`Γ(X, U)`-module on every affine open `U`, then there exists `d > 0` with `A.veronese d` generated
in degree one and `A.X d` of finite type. -/
theorem exists_veronese_isGeneratedInDegreeOne_and_isFiniteType
    [CompactSpace X] (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]
    (hft : ∀ U : X.Opens, IsAffineOpen U → Algebra.FiniteType Γ(X, U) (⨁ n, Γ(A.X n, U)))
    (h0 : ∀ U : X.Opens, IsAffineOpen U → Module.Finite Γ(X, U) Γ(A.X 0, U)) :
    ∃ d : ℕ, 0 < d ∧ (A.veronese d).IsGeneratedInDegreeOne ∧ (A.X d).IsFiniteType := by
  classical
  -- Step 1: Extract a finite affine open cover of the quasi-compact base scheme `X`.
  have hcov : (Set.univ : Set X) ⊆ ⋃ U : X.affineOpens, (U.1 : Set X) := fun x _ ↦ by
    obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp
      ((iSup_affineOpens_eq_top X).ge (Set.mem_univ x))
    exact Set.mem_iUnion.mpr ⟨U, hU⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun U : X.affineOpens ↦ (U.1 : Set X))
    (fun U ↦ U.1.isOpen) hcov
  -- Step 2: Choose a common Veronese degree `d` generating every affine chart in degree one.
  have he_ex : ∀ U : s, ∃ e : ℕ, 0 < e ∧ ∀ ⦃e'⦄, e ∣ e' → ∀ ⦃m⦄, m ≠ 0 →
      A.gradedSectionsGrading U.1.1 (m * e') = (A.gradedSectionsGrading U.1.1 e') ^ m := fun U ↦ by
    have := hft U.1.1 U.1.2
    have : Algebra.FiniteType (A.gradedSectionsGrading U.1.1 0) (⨁ n, Γ(A.X n, U.1.1)) :=
      Algebra.FiniteType.of_restrictScalars_finiteType Γ(X, U.1.1) _ _
    exact TauCeti.GradedAlgebra.exists_grade_mul_eq_pow (A.gradedSectionsGrading U.1.1)
  choose e he_pos he_pow using he_ex
  let d : ℕ := ∏ U : s, e U
  have hd : 0 < d := Finset.prod_pos fun U _ ↦ he_pos U
  have : NeZero d := ⟨hd.ne'⟩
  have hcov_s : (⨆ U : s, (U.1 : X.Opens)) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨U, hUs, hxU⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U, hUs⟩, hxU⟩
  have hgen_d : (A.veronese d).IsGeneratedInDegreeOne :=
    isGeneratedInDegreeOne_of_affine_open_cover (A.veronese d) (fun U : s ↦ U.1) hcov_s
      fun U ↦ veronese_adjoin_eq_top_of_grade_mul_eq_pow A d U.1.1
        (he_pow U (Finset.dvd_prod_of_mem e (Finset.mem_univ U)))
  -- Step 3: Deduce finite type of `A.X d` from finite generation of `A(U)` and finiteness of `A_0`.
  have hft_d : (A.X d).IsFiniteType :=
    Scheme.Modules.isFiniteType_of_finite_sections (A.X d) fun U hU ↦ by
      have := hft U hU
      have : Algebra.FiniteType (A.gradedSectionsGrading U 0) (⨁ n, Γ(A.X n, U)) :=
        Algebra.FiniteType.of_restrictScalars_finiteType Γ(X, U) _ _
      have := Proj.finite_grade_of_finiteType (A.gradedSectionsGrading U) d
      have : Module.Finite Γ(X, U) Γ(A.degreeZeroAlgebra.X, U) := h0 U hU
      have : Module.Finite Γ(X, U) (A.gradedSectionsGrading U 0) :=
        Module.Finite.equiv (A.degreeZeroSectionsAlgEquiv U).toLinearEquiv
      have : Module.Finite Γ(X, U) (A.gradedSectionsGrading U d) :=
        Module.Finite.trans (A.gradedSectionsGrading U 0) (A.gradedSectionsGrading U d)
      exact Module.Finite.equiv (gradedSectionsSummandLinearEquiv A U d).symm
  exact ⟨d, hd, hgen_d, hft_d⟩

/-- **Grothendieck's relative projectivity theorem (finite-type case over a quasi-compact base)**:
if `[CompactSpace X]`, `A(U)` is a finite-type `Γ(X, U)`-algebra and `Γ(A.X 0, U)` is a finite
`Γ(X, U)`-module on every affine open `U`, then `A.relativeProjToBase` is projective. -/
theorem isProjective_relativeProjToBase_of_finiteType
    [CompactSpace X] (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]
    (hft : ∀ U : X.Opens, IsAffineOpen U → Algebra.FiniteType Γ(X, U) (⨁ n, Γ(A.X n, U)))
    (h0 : ∀ U : X.Opens, IsAffineOpen U → Module.Finite Γ(X, U) Γ(A.X 0, U)) :
    IsProjective A.relativeProjToBase := by
  obtain ⟨d, hd, hgen, hftd⟩ :=
    exists_veronese_isGeneratedInDegreeOne_and_isFiniteType A hft h0
  have : NeZero d := ⟨hd.ne'⟩
  have : ((A.veronese d).X 1).IsFiniteType := by rw [CommMon.veronese_X, Nat.one_mul]; exact hftd
  have hproj := isProjective_relativeProjToBase_of_isGeneratedInDegreeOne (A.veronese d) hgen
  obtain ⟨E, hE, i, _, hfac⟩ := hproj.exists_isClosedImmersion
  refine ⟨⟨E, hE, (CommMon.relativeProjVeroneseIso A d).inv ≫ i, inferInstance, ?_⟩⟩
  rw [Category.assoc, hfac, CommMon.relativeProjVeroneseIso_inv_relativeProjToBase]

end RelativeProjectivity

/-! ### 2. Non-degree-one-generated projective witnesses over affine bases -/

noncomputable section EvenUnitWitness

open GradedQuasicoherentAlgebra

private def unitSection (X : Scheme.{u}) (U : X.Opens) (r : Γ(X, U)) : Γ(𝟙_ X.Modules, U) := r

private theorem unit_leftUnitor_app_μ (X : Scheme.{u}) (U : X.Opens)
    (x y : Γ(𝟙_ X.Modules, U)) :
    (λ_ (𝟙_ X.Modules)).hom.app U
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U)
          (𝟙_ X.Modules) (𝟙_ X.Modules) (x ⊗ₜ y)) =
      unitSection X U ((show Γ(X, U) from x) * (show Γ(X, U) from y)) := by
  let F := Scheme.Modules.sectionsFunctor U
  have h2 := congrArg (fun f : (𝟙_ (ModuleCat.{u} Γ(X, U)) ⊗ F.obj (𝟙_ X.Modules)) ⟶
      F.obj (𝟙_ X.Modules) ↦ f ((show Γ(X, U) from x) ⊗ₜ[Γ(X, U)] y))
    (Functor.LaxMonoidal.left_unitality F (𝟙_ X.Modules))
  have hεx : (Functor.LaxMonoidal.ε F) (show Γ(X, U) from x) = x := by
    rw [Scheme.Modules.sectionsFunctor_ε U]; rfl
  have hlhs : ((Functor.LaxMonoidal.ε F ▷ F.obj (𝟙_ X.Modules)) ≫
      Functor.LaxMonoidal.μ F (𝟙_ X.Modules) (𝟙_ X.Modules) ≫ F.map (λ_ (𝟙_ X.Modules)).hom)
      ((show Γ(X, U) from x) ⊗ₜ[Γ(X, U)] y) =
      (λ_ (𝟙_ X.Modules)).hom.app U
        (Functor.LaxMonoidal.μ F (𝟙_ X.Modules) (𝟙_ X.Modules) (x ⊗ₜ y)) := by
    change (λ_ (𝟙_ X.Modules)).hom.app U
      (Functor.LaxMonoidal.μ F (𝟙_ X.Modules) (𝟙_ X.Modules)
        ((Functor.LaxMonoidal.ε F (show Γ(X, U) from x)) ⊗ₜ[Γ(X, U)] y)) = _
    rw [hεx]
  exact hlhs.symm.trans (h2.symm.trans (Scheme.Modules.unit_smul_eq_mul X U
    (show Γ(X, U) from x) y))

private def evenUnitObj (X : Scheme.{u}) (n : ℕ) : X.Modules :=
  if n % 2 = 0 then 𝟙_ X.Modules else 0

private instance isQuasicoherent_evenUnitObj (X : Scheme.{u}) (n : ℕ) :
    (evenUnitObj X n).IsQuasicoherent := by
  dsimp only [evenUnitObj]; split_ifs
  · exact inferInstanceAs (𝟙_ X.Modules).IsQuasicoherent
  · exact TauCeti.AlgebraicGeometry.isQuasicoherent_of_isColimit
      (fun ⟨j⟩ ↦ j.elim) (isZero_zero X.Modules).isInitial

private lemma isZero_evenUnitObj_odd (X : Scheme.{u}) {n : ℕ} (hn : n % 2 ≠ 0) :
    Limits.IsZero (evenUnitObj X n) := by
  dsimp only [evenUnitObj]; simp only [hn, ↓reduceIte]; exact isZero_zero X.Modules

private lemma evenUnitObj_even (X : Scheme.{u}) {n : ℕ} (hn : n % 2 = 0) :
    evenUnitObj X n = 𝟙_ X.Modules := by
  dsimp only [evenUnitObj]; simp only [hn, ↓reduceIte]

private def evenUnitMul (X : Scheme.{u}) (i j : ℕ) :
    evenUnitObj X i ⊗ evenUnitObj X j ⟶ evenUnitObj X (i + j) :=
  if h : i % 2 = 0 ∧ j % 2 = 0 then
    (eqToHom (evenUnitObj_even X h.1) ⊗ₘ eqToHom (evenUnitObj_even X h.2)) ≫
      (λ_ (𝟙_ X.Modules)).hom ≫ eqToHom (evenUnitObj_even X (by omega : (i + j) % 2 = 0)).symm
  else 0

private lemma evenUnitMul_of_even (X : Scheme.{u}) {i j : ℕ} (hi : i % 2 = 0) (hj : j % 2 = 0) :
    evenUnitMul X i j =
      (eqToHom (evenUnitObj_even X hi) ⊗ₘ eqToHom (evenUnitObj_even X hj)) ≫
        (λ_ (𝟙_ X.Modules)).hom ≫
        eqToHom (evenUnitObj_even X (by omega : (i + j) % 2 = 0)).symm := by
  dsimp only [evenUnitMul]; split_ifs with h
  · rfl
  · exact absurd ⟨hi, hj⟩ h

private lemma isZero_tensor_left {X : Scheme.{u}} {M N : X.Modules} (hM : Limits.IsZero M) :
    Limits.IsZero (M ⊗ N) := by
  let _ : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  exact (IsZero.iff_id_eq_zero _).mpr <| by
    rw [← id_whiskerRight, hM.eq_of_src (𝟙 M) 0, MonoidalPreadditive.zero_whiskerRight]

private lemma isZero_tensor_right {X : Scheme.{u}} {M N : X.Modules} (hN : Limits.IsZero N) :
    Limits.IsZero (M ⊗ N) := by
  let _ : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  exact (IsZero.iff_id_eq_zero _).mpr <| by
    rw [← whiskerLeft_id, hN.eq_of_src (𝟙 N) 0, MonoidalPreadditive.whiskerLeft_zero]

private lemma unit_one_mul_aux {X : Scheme.{u}} {A B C : X.Modules}
    (hA : A = 𝟙_ X.Modules) (hB : B = 𝟙_ X.Modules) (hC : C = 𝟙_ X.Modules) (hBC : B = C) :
    (eqToHom hA.symm ▷ B) ≫
        (eqToHom hA ⊗ₘ eqToHom hB) ≫ (λ_ (𝟙_ X.Modules)).hom ≫ eqToHom hC.symm =
      (λ_ B).hom ≫ eqToHom hBC := by subst hA hB hC; simp

private lemma unit_mul_one_aux {X : Scheme.{u}} {A B C : X.Modules}
    (hA : A = 𝟙_ X.Modules) (hB : B = 𝟙_ X.Modules) (hC : C = 𝟙_ X.Modules) (hAC : A = C) :
    (A ◁ eqToHom hB.symm) ≫
        (eqToHom hA ⊗ₘ eqToHom hB) ≫ (λ_ (𝟙_ X.Modules)).hom ≫ eqToHom hC.symm =
      (ρ_ A).hom ≫ eqToHom hAC := by subst hA hB hC; simp [unitors_equal]

private lemma unit_mul_assoc_aux {X : Scheme.{u}} {A B C AB BC ABC₁ ABC₂ : X.Modules}
    (hA : A = 𝟙_ X.Modules) (hB : B = 𝟙_ X.Modules) (hC : C = 𝟙_ X.Modules)
    (hAB : AB = 𝟙_ X.Modules) (hBC : BC = 𝟙_ X.Modules)
    (h1 : ABC₁ = 𝟙_ X.Modules) (h2 : ABC₂ = 𝟙_ X.Modules) (h12 : ABC₂ = ABC₁) :
    (((eqToHom hA ⊗ₘ eqToHom hB) ≫ (λ_ (𝟙_ X.Modules)).hom ≫ eqToHom hAB.symm) ▷ C) ≫
        (eqToHom hAB ⊗ₘ eqToHom hC) ≫ (λ_ (𝟙_ X.Modules)).hom ≫ eqToHom h1.symm =
      (α_ A B C).hom ≫
        (A ◁ ((eqToHom hB ⊗ₘ eqToHom hC) ≫ (λ_ (𝟙_ X.Modules)).hom ≫ eqToHom hBC.symm)) ≫
        ((eqToHom hA ⊗ₘ eqToHom hBC) ≫ (λ_ (𝟙_ X.Modules)).hom ≫ eqToHom h2.symm) ≫
        eqToHom h12 := by
  subst hA hB hC hAB hBC h1 h2
  simp only [eqToHom_refl, id_tensorHom_id, Category.id_comp, Category.comp_id]
  rw [← Category.assoc]; congr 1
  rw [show (λ_ (𝟙_ X.Modules)).hom ▷ 𝟙_ X.Modules = (ρ_ (𝟙_ X.Modules)).hom ▷ 𝟙_ X.Modules by
    rw [unitors_equal], ← triangle_assoc_comp_right, Iso.hom_inv_id_assoc]

private lemma unit_mul_comm_aux {X : Scheme.{u}} {A B AB BA : X.Modules}
    (hA : A = 𝟙_ X.Modules) (hB : B = 𝟙_ X.Modules)
    (hAB : AB = 𝟙_ X.Modules) (hBA : BA = 𝟙_ X.Modules) (h : AB = BA) :
    (β_ A B).hom ≫ (eqToHom hB ⊗ₘ eqToHom hA) ≫ (λ_ (𝟙_ X.Modules)).hom ≫ eqToHom hBA.symm =
      ((eqToHom hA ⊗ₘ eqToHom hB) ≫ (λ_ (𝟙_ X.Modules)).hom ≫ eqToHom hAB.symm) ≫ eqToHom h := by
  subst hA hB hAB hBA
  simp only [eqToHom_refl, id_tensorHom_id, Category.id_comp, Category.comp_id]
  rw [_root_.CategoryTheory.braiding_leftUnitor, unitors_equal]

private lemma evenUnitMul_one_mul (X : Scheme.{u}) (n : ℕ) :
    (𝟙 (𝟙_ X.Modules) ▷ evenUnitObj X n) ≫ evenUnitMul X 0 n =
      (λ_ (evenUnitObj X n)).hom ≫ eqToHom (congrArg (evenUnitObj X) (Nat.zero_add n).symm) := by
  by_cases hn : n % 2 = 0
  · rw [evenUnitMul_of_even X (by omega : 0 % 2 = 0) hn]
    exact unit_one_mul_aux (evenUnitObj_even X (by omega : 0 % 2 = 0))
      (evenUnitObj_even X hn) (evenUnitObj_even X (by omega : (0 + n) % 2 = 0)) _
  · exact (isZero_evenUnitObj_odd X (by omega : (0 + n) % 2 ≠ 0)).eq_of_tgt _ _

private lemma evenUnitMul_mul_one (X : Scheme.{u}) (n : ℕ) :
    (evenUnitObj X n ◁ 𝟙 (𝟙_ X.Modules)) ≫ evenUnitMul X n 0 =
      (ρ_ (evenUnitObj X n)).hom ≫ eqToHom (congrArg (evenUnitObj X) (Nat.add_zero n).symm) := by
  by_cases hn : n % 2 = 0
  · rw [evenUnitMul_of_even X hn (by omega : 0 % 2 = 0)]
    exact unit_mul_one_aux (evenUnitObj_even X hn) (evenUnitObj_even X (by omega : 0 % 2 = 0))
      (evenUnitObj_even X (by omega : (n + 0) % 2 = 0)) _
  · exact (isZero_evenUnitObj_odd X (by omega : (n + 0) % 2 ≠ 0)).eq_of_tgt _ _

private lemma evenUnitMul_assoc (X : Scheme.{u}) (i j k : ℕ) :
    (evenUnitMul X i j ▷ evenUnitObj X k) ≫ evenUnitMul X (i + j) k =
      (α_ _ _ _).hom ≫ (evenUnitObj X i ◁ evenUnitMul X j k) ≫ evenUnitMul X i (j + k) ≫
        eqToHom (congrArg (evenUnitObj X) (Nat.add_assoc i j k).symm) := by
  by_cases hi : i % 2 = 0
  · by_cases hj : j % 2 = 0
    · by_cases hk : k % 2 = 0
      · rw [evenUnitMul_of_even X hi hj, evenUnitMul_of_even X (by omega : (i + j) % 2 = 0) hk,
          evenUnitMul_of_even X hj hk, evenUnitMul_of_even X hi (by omega : (j + k) % 2 = 0)]
        exact unit_mul_assoc_aux (evenUnitObj_even X hi) (evenUnitObj_even X hj)
          (evenUnitObj_even X hk) (evenUnitObj_even X (by omega : (i + j) % 2 = 0))
          (evenUnitObj_even X (by omega : (j + k) % 2 = 0))
          (evenUnitObj_even X (by omega : (i + j + k) % 2 = 0))
          (evenUnitObj_even X (by omega : (i + (j + k)) % 2 = 0)) _
      · exact (isZero_tensor_right (isZero_evenUnitObj_odd X hk)).eq_of_src _ _
    · exact (isZero_tensor_left (isZero_tensor_right (isZero_evenUnitObj_odd X hj))).eq_of_src _ _
  · exact (isZero_tensor_left (isZero_tensor_left (isZero_evenUnitObj_odd X hi))).eq_of_src _ _

private lemma evenUnitMul_comm (X : Scheme.{u}) (i j : ℕ) :
    (β_ (evenUnitObj X i) (evenUnitObj X j)).hom ≫ evenUnitMul X j i =
      evenUnitMul X i j ≫ eqToHom (congrArg (evenUnitObj X) (Nat.add_comm i j)) := by
  by_cases hi : i % 2 = 0
  · by_cases hj : j % 2 = 0
    · rw [evenUnitMul_of_even X hj hi, evenUnitMul_of_even X hi hj]
      exact unit_mul_comm_aux (evenUnitObj_even X hi) (evenUnitObj_even X hj)
        (evenUnitObj_even X (by omega : (i + j) % 2 = 0))
        (evenUnitObj_even X (by omega : (j + i) % 2 = 0)) _
    · exact (isZero_tensor_right (isZero_evenUnitObj_odd X hj)).eq_of_src _ _
  · exact (isZero_tensor_left (isZero_evenUnitObj_odd X hi)).eq_of_src _ _

/-- The **even-degree unit graded quasi-coherent algebra** on `X`, having `𝒪_X` in every even
degree `2m` and `0` in every odd degree `2m + 1`. -/
def evenUnitAlgebra (X : Scheme.{u}) : GradedQuasicoherentAlgebra X :=
  ofHomogeneous (evenUnitObj X) (𝟙 (𝟙_ X.Modules)) (evenUnitMul X)
    (evenUnitMul_one_mul X) (evenUnitMul_mul_one X)
    (evenUnitMul_assoc X) (evenUnitMul_comm X)

private lemma evenUnitAlgebra_obj_X (X : Scheme.{u}) :
    (evenUnitAlgebra X).obj.X = evenUnitObj X := ofHomogeneous_obj_X _ _ _ _ _ _ _

private lemma evenUnitAlgebra_obj_X_even (X : Scheme.{u}) {n : ℕ} (hn : n % 2 = 0) :
    (evenUnitAlgebra X).obj.X n = 𝟙_ X.Modules :=
  (congrFun (evenUnitAlgebra_obj_X X) n).trans (evenUnitObj_even X hn)

/-- The degree-`0` component of `evenUnitAlgebra X` is canonically isomorphic to `𝟙_ X.Modules`. -/
def evenUnitAlgebraZeroIso (X : Scheme.{u}) :
    (evenUnitAlgebra X).obj.X 0 ≅ 𝟙_ X.Modules :=
  eqToIso (evenUnitAlgebra_obj_X_even X (by omega : 0 % 2 = 0))

/-- The degree-`1` component of `evenUnitAlgebra X` is a zero `𝒪_X`-module. -/
theorem isZero_evenUnitAlgebra_obj_X_one (X : Scheme.{u}) :
    Limits.IsZero ((evenUnitAlgebra X).obj.X 1) :=
  (isZero_evenUnitObj_odd X (by omega : 1 % 2 ≠ 0)).of_iso
    (eqToIso (congrFun (evenUnitAlgebra_obj_X X) 1))

private lemma eqToHom_app_comp' {X : Scheme.{u}} {M N P : X.Modules}
    (h1 : M = N) (h2 : N = P) (U : X.Opens) (x : Γ(M, U)) :
    (eqToHom h2).app U ((eqToHom h1).app U x) = (eqToHom (h1.trans h2)).app U x := by
  subst h1 h2; simp

private lemma unit_mul_app_aux {X : Scheme.{u}} {M₁ M₂ M₃ N₁ N₂ N₃ : X.Modules}
    (h₁ : M₁ = N₁) (h₂ : M₂ = N₂) (h₃ : M₃ = N₃)
    (e₁ : N₁ = 𝟙_ X.Modules) (e₂ : N₂ = 𝟙_ X.Modules) (e₃ : N₃ = 𝟙_ X.Modules)
    (h12 : M₁ ⊗ M₂ = N₁ ⊗ N₂) (U : X.Opens) (r s : Γ(X, U)) :
    (eqToHom h12 ≫ ((eqToHom e₁ ⊗ₘ eqToHom e₂) ≫ (λ_ (𝟙_ X.Modules)).hom ≫ eqToHom e₃.symm) ≫
        eqToHom h₃.symm).app U
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M₁ M₂
        ((eqToHom (h₁.trans e₁).symm).app U (unitSection X U r) ⊗ₜ
          (eqToHom (h₂.trans e₂).symm).app U (unitSection X U s))) =
      (eqToHom (h₃.trans e₃).symm).app U (unitSection X U (r * s)) := by
  subst h₁ h₂ h₃ e₁ e₂ e₃
  simp only [eqToHom_refl, id_tensorHom_id, Category.id_comp, Category.comp_id,
    Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  exact unit_leftUnitor_app_μ X U (unitSection X U r) (unitSection X U s)

private def evenUnitSection (X : Scheme.{u}) (U : X.Opens) {n : ℕ} (hn : n % 2 = 0)
    (r : Γ(X, U)) : Γ((evenUnitAlgebra X).obj.X n, U) :=
  (eqToHom (evenUnitAlgebra_obj_X_even X hn).symm).app U (unitSection X U r)

private lemma evenUnitAlgebra_sections_mul_even (X : Scheme.{u}) (U : X.Opens)
    {i j : ℕ} (hi : i % 2 = 0) (hj : j % 2 = 0) (r s : Γ(X, U)) :
    GradedMonoid.GMul.mul (A := fun n ↦ Γ((evenUnitAlgebra X).obj.X n, U))
      (evenUnitSection X U hi r) (evenUnitSection X U hj s) =
      evenUnitSection X U (by omega : (i + j) % 2 = 0) (r * s) := by
  rw [CommMon.sections_gMul_def]
  have hm : (evenUnitAlgebra X).obj.toMon.mul i j =
      eqToHom (by rw [CommMon.toMon_X, evenUnitAlgebra_obj_X X]) ≫
        ((eqToHom (evenUnitObj_even X hi) ⊗ₘ eqToHom (evenUnitObj_even X hj)) ≫
          (λ_ (𝟙_ X.Modules)).hom ≫
          eqToHom (evenUnitObj_even X (by omega : (i + j) % 2 = 0)).symm) ≫
        eqToHom (congrFun (evenUnitAlgebra_obj_X X) (i + j)).symm := by
    have h0 := mul_ofHomogeneous (evenUnitObj X) (𝟙 (𝟙_ X.Modules)) (evenUnitMul X)
      (evenUnitMul_one_mul X) (evenUnitMul_mul_one X)
      (evenUnitMul_assoc X) (evenUnitMul_comm X) i j
    rw [evenUnitMul_of_even X hi hj] at h0; exact h0
  rw [hm]
  exact unit_mul_app_aux (congrFun (evenUnitAlgebra_obj_X X) i)
    (congrFun (evenUnitAlgebra_obj_X X) j) (congrFun (evenUnitAlgebra_obj_X X) (i + j))
    (evenUnitObj_even X hi) (evenUnitObj_even X hj)
    (evenUnitObj_even X (by omega : (i + j) % 2 = 0)) _ U r s

private def evenUnitTwoGen (X : Scheme.{u}) (U : X.Opens) :
    ⨁ n, Γ((evenUnitAlgebra X).obj.X n, U) :=
  DirectSum.of (fun n ↦ Γ((evenUnitAlgebra X).obj.X n, U)) 2
    (evenUnitSection X U (by omega : 2 % 2 = 0) 1)

private lemma directSum_of_evenUnit_congr (X : Scheme.{u}) (U : X.Opens) {a b : ℕ}
    (hab : a = b) (ha : a % 2 = 0) (hb : b % 2 = 0) (r : Γ(X, U)) :
    DirectSum.of (fun n ↦ Γ((evenUnitAlgebra X).obj.X n, U)) a (evenUnitSection X U ha r) =
      DirectSum.of (fun n ↦ Γ((evenUnitAlgebra X).obj.X n, U)) b (evenUnitSection X U hb r) := by
  subst hab; rfl

private lemma evenUnitTwoGen_pow (X : Scheme.{u}) (U : X.Opens) (m : ℕ) :
    (evenUnitTwoGen X U) ^ m =
      DirectSum.of (fun n ↦ Γ((evenUnitAlgebra X).obj.X n, U)) (2 * m)
        (evenUnitSection X U (by omega : (2 * m) % 2 = 0) 1) := by
  induction m with
  | zero =>
    rw [pow_zero]
    change DirectSum.of (fun n ↦ Γ((evenUnitAlgebra X).obj.X n, U)) 0
      (GradedMonoid.GOne.one (A := fun n ↦ Γ((evenUnitAlgebra X).obj.X n, U))) = _
    rw [CommMon.sections_gOne_def]
    have ho : (evenUnitAlgebra X).obj.toMon.one =
        eqToHom (evenUnitAlgebra_obj_X_even X (by omega : 0 % 2 = 0)).symm :=
      (one_ofHomogeneous (evenUnitObj X) (𝟙 (𝟙_ X.Modules)) (evenUnitMul X)
        (evenUnitMul_one_mul X) (evenUnitMul_mul_one X)
        (evenUnitMul_assoc X) (evenUnitMul_comm X)).trans (Category.id_comp _)
    rw [ho, show (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U)) (1 : Γ(X, U)) =
      unitSection X U 1 from by rw [Scheme.Modules.sectionsFunctor_ε U]; rfl]
    exact directSum_of_evenUnit_congr X U rfl
      (by omega : 0 % 2 = 0) (by omega : (2 * 0) % 2 = 0) 1
  | succ m ih =>
    rw [pow_succ, ih, evenUnitTwoGen, DirectSum.of_mul_of,
      evenUnitAlgebra_sections_mul_even X U (by omega : (2 * m) % 2 = 0)
        (by omega : 2 % 2 = 0) 1 1, _root_.mul_one]
    exact directSum_of_evenUnit_congr X U rfl
      (by omega : (2 * m + 2) % 2 = 0) (by omega : (2 * (m + 1)) % 2 = 0) 1

private def evenUnitToBase (X : Scheme.{u}) (U : X.Opens) {n : ℕ} (hn : n % 2 = 0)
    (s : Γ((evenUnitAlgebra X).obj.X n, U)) : Γ(X, U) :=
  show Γ(X, U) from (eqToHom (evenUnitAlgebra_obj_X_even X hn)).app U s

private lemma evenUnitToBase_unit (X : Scheme.{u}) (U : X.Opens) {n : ℕ} (hn : n % 2 = 0)
    (r : Γ(X, U)) :
    evenUnitToBase X U hn (evenUnitSection X U hn r) = r :=
  (eqToHom_app_comp' (evenUnitAlgebra_obj_X_even X hn).symm
    (evenUnitAlgebra_obj_X_even X hn) U (unitSection X U r)).trans <| by simp; rfl

private lemma evenUnitToBase_zero (X : Scheme.{u}) (U : X.Opens) {n : ℕ} (hn : n % 2 = 0) :
    evenUnitToBase X U hn 0 = 0 := map_zero _

private lemma evenUnitSection_eq_smul_one (X : Scheme.{u}) (U : X.Opens)
    {n : ℕ} (hn : n % 2 = 0) (s : Γ((evenUnitAlgebra X).obj.X n, U)) :
    s = evenUnitToBase X U hn s • evenUnitSection X U hn 1 := by
  have h1 : (eqToHom (evenUnitAlgebra_obj_X_even X hn).symm).app U
      (evenUnitToBase X U hn s • unitSection X U 1) = s := by
    have hsm : evenUnitToBase X U hn s • unitSection X U 1 =
        unitSection X U (evenUnitToBase X U hn s) := by
      have h := Scheme.Modules.unit_smul_eq_mul X U (evenUnitToBase X U hn s) (unitSection X U 1)
      exact h.trans (_root_.mul_one (evenUnitToBase X U hn s))
    rw [hsm]
    exact (eqToHom_app_comp' (evenUnitAlgebra_obj_X_even X hn)
      (evenUnitAlgebra_obj_X_even X hn).symm U s).trans <| by simp
  exact h1.symm.trans
    ((eqToHom (evenUnitAlgebra_obj_X_even X hn).symm).app_smul
      (evenUnitToBase X U hn s) (unitSection X U 1))

private lemma eq_zero_of_isZero_app {X : Scheme.{u}} {M : X.Modules} (hM : Limits.IsZero M)
    (U : X.Opens) (s : Γ(M, U)) : s = 0 := by
  have happ := congrArg (fun f : M ⟶ M ↦ (f.app U).hom s) (hM.eq_of_src (𝟙 M) 0)
  simpa only [Scheme.Modules.Hom.id_app, AddCommGrpCat.hom_id, AddMonoidHom.id_apply,
    Scheme.Modules.Hom.zero_app, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply] using happ

/-- Over every open `U ⊆ X`, `⨁ n, Γ((evenUnitAlgebra X).obj.X n, U)` is a finitely generated
`Γ(X, U)`-algebra. -/
theorem finiteType_gradedSections_evenUnitAlgebra (X : Scheme.{u}) (U : X.Opens) :
    Algebra.FiniteType Γ(X, U) (⨁ n, Γ((evenUnitAlgebra X).obj.X n, U)) := by
  refine ⟨⟨{evenUnitTwoGen X U}, top_unique fun z hz ↦ ?_⟩⟩; clear hz
  induction z using DirectSum.induction_on with
  | zero => exact zero_mem _
  | of n s =>
    by_cases hn : n % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      rw [evenUnitSection_eq_smul_one X U hn s, DirectSum.of_smul, ← evenUnitTwoGen_pow X U m]
      exact Subalgebra.smul_mem _
        (pow_mem (Algebra.subset_adjoin (Finset.mem_singleton_self _)) m) _
    · have hs : s = 0 := eq_zero_of_isZero_app
        ((isZero_evenUnitObj_odd X hn).of_iso (eqToIso (congrFun (evenUnitAlgebra_obj_X X) n))) U s
      rw [hs, map_zero]; exact zero_mem _
  | add _ _ hz₁ hz₂ => exact add_mem hz₁ hz₂

/-- Over every open `U ⊆ X`, `Γ((evenUnitAlgebra X).obj.X 0, U)` is a finite `Γ(X, U)`-module. -/
theorem finite_gradedSections_zero_evenUnitAlgebra (X : Scheme.{u}) (U : X.Opens) :
    Module.Finite Γ(X, U) Γ((evenUnitAlgebra X).obj.X 0, U) :=
  have h0 : 0 % 2 = 0 := by omega
  Module.Finite.equiv
    { toFun := fun r ↦ evenUnitSection X U h0 r
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun r s ↦
        (congrArg ((eqToHom (evenUnitAlgebra_obj_X_even X h0).symm).app U)
          (Scheme.Modules.unit_smul_eq_mul X U r (unitSection X U s)).symm).trans
          ((eqToHom (evenUnitAlgebra_obj_X_even X h0).symm).app_smul r _)
      invFun := fun s ↦ evenUnitToBase X U h0 s
      left_inv := fun r ↦ evenUnitToBase_unit X U h0 r
      right_inv := fun s ↦ (eqToHom_app_comp' (evenUnitAlgebra_obj_X_even X h0)
        (evenUnitAlgebra_obj_X_even X h0).symm U s).trans <| by simp }

/-- The `2`-nd Veronese algebra `(evenUnitAlgebra X).obj.veronese 2` is generated in degree one. -/
theorem isGeneratedInDegreeOne_veronese_two_evenUnitAlgebra (X : Scheme.{u}) :
    ((evenUnitAlgebra X).obj.veronese 2).IsGeneratedInDegreeOne := by
  refine CommMon.isGeneratedInDegreeOne_of_adjoin_eq_top fun U _ ↦ top_unique fun z hz ↦ ?_
  clear hz
  let B := (evenUnitAlgebra X).obj
  let g (m : ℕ) : Γ((B.veronese 2).X m, U) :=
    (CommMon.veroneseSectionCast B 2 U m).symm
      (evenUnitSection X U (by omega : (m * 2) % 2 = 0) 1)
  let t : ⨁ n, Γ((B.veronese 2).X n, U) := DirectSum.of (fun n ↦ Γ((B.veronese 2).X n, U)) 1 (g 1)
  -- Step 1: Identify powers of the degree-`1` generator `t` with the basis sections `g m`.
  have ht_pow : ∀ m : ℕ, t ^ m = DirectSum.of (fun n ↦ Γ((B.veronese 2).X n, U)) m (g m) :=
    fun m ↦ (B.veroneseSectionsAlgEquiv 2 U).injective <| Subtype.ext <| by
      rw [map_pow, Subalgebra.coe_pow, CommMon.veroneseSectionsAlgEquiv_apply,
        CommMon.veroneseSectionsAlgEquiv_apply, CommMon.coe_veroneseSectionsToSubalgebra_of,
        CommMon.coe_veroneseSectionsToSubalgebra_of, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
      have h12 : DirectSum.of (fun m ↦ Γ(B.X m, U)) (1 * 2)
          (evenUnitSection X U (by omega : (1 * 2) % 2 = 0) 1) = evenUnitTwoGen X U :=
        directSum_of_evenUnit_congr X U (Nat.one_mul 2)
          (by omega : (1 * 2) % 2 = 0) (by omega : 2 % 2 = 0) 1
      rw [h12, evenUnitTwoGen_pow X U m]
      exact directSum_of_evenUnit_congr X U (Nat.mul_comm 2 m)
        (by omega : (2 * m) % 2 = 0) (by omega : (m * 2) % 2 = 0) 1
  -- Step 2: Decompose any section into homogeneous summands generated by powers of `t`.
  induction z using DirectSum.induction_on with
  | zero => exact zero_mem _
  | of m s =>
    have hs : s = evenUnitToBase X U (by omega : (m * 2) % 2 = 0)
        (CommMon.veroneseSectionCast B 2 U m s) • g m :=
      (CommMon.veroneseSectionCast B 2 U m).injective <| by
        rw [map_smul, LinearEquiv.apply_symm_apply]
        exact evenUnitSection_eq_smul_one X U (by omega : (m * 2) % 2 = 0) _
    rw [hs, DirectSum.of_smul, ← ht_pow m]
    exact Subalgebra.smul_mem _
      (pow_mem (Algebra.subset_adjoin ((B.veronese 2).of_mem_gradedSectionsGrading 1 (g 1))) m) _
  | add _ _ hz₁ hz₂ => exact add_mem hz₁ hz₂

/-- Over any quasi-compact base `[CompactSpace X]`, `Proj_X(evenUnitAlgebra X)` is projective over
`X`. -/
theorem isProjective_relativeProjToBase_evenUnitAlgebra (X : Scheme.{u}) [CompactSpace X] :
    IsProjective (evenUnitAlgebra X).obj.relativeProjToBase :=
  isProjective_relativeProjToBase_of_finiteType (evenUnitAlgebra X).obj
    (fun U _ ↦ finiteType_gradedSections_evenUnitAlgebra X U)
    (fun U _ ↦ finite_gradedSections_zero_evenUnitAlgebra X U)

private lemma one_ne_zero_spec_top (R : Type u) [CommRing R] [Nontrivial R] :
    (1 : Γ(Spec (.of R), ⊤)) ≠ 0 := fun h ↦
  one_ne_zero (by
    have h1 := congrArg (fun x : Γ(Spec (.of R), ⊤) ↦ (Scheme.ΓSpecIso (.of R)).hom x) h
    simpa only [map_one, map_zero] using h1)

private lemma evenUnitSection_one_ne_zero_spec (R : Type u) [CommRing R] [Nontrivial R]
    {n : ℕ} (hn : n % 2 = 0) :
    evenUnitSection (Spec (.of R)) ⊤ hn 1 ≠ 0 := fun hzero ↦
  one_ne_zero_spec_top R
    ((evenUnitToBase_unit (Spec (.of R)) ⊤ hn 1).symm.trans
      ((congrArg (evenUnitToBase (Spec (.of R)) ⊤ hn) hzero).trans
        (evenUnitToBase_zero (Spec (.of R)) ⊤ hn)))

/-- Over `X = Spec (.of R)` for any nontrivial commutative ring `R`, `evenUnitAlgebra X` is not
generated in degree one. -/
theorem not_isGeneratedInDegreeOne_evenUnitAlgebra_spec (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ (evenUnitAlgebra (Spec (.of R))).obj.IsGeneratedInDegreeOne := by
  intro hgen
  let X := Spec (.of R); let B := (evenUnitAlgebra X).obj
  have hmem : evenUnitTwoGen X ⊤ ∈ Algebra.adjoin (B.gradedSectionsGrading ⊤ 0)
      (B.gradedSectionsGrading ⊤ 1 : Set (⨁ n, Γ(B.X n, ⊤))) :=
    (CommMon.isGeneratedInDegreeOne_iff.mp hgen ⊤ (isAffineOpen_top X)) ▸ Algebra.mem_top
  have hle : ∀ z ∈ Algebra.adjoin (B.gradedSectionsGrading ⊤ 0)
      (B.gradedSectionsGrading ⊤ 1 : Set (⨁ n, Γ(B.X n, ⊤))), z ∈ B.gradedSectionsGrading ⊤ 0 := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem _ hy =>
      obtain ⟨s, rfl⟩ := DirectSum.mem_summand.mp hy
      rw [eq_zero_of_isZero_app (isZero_evenUnitAlgebra_obj_X_one X) ⊤ s, map_zero]
      exact zero_mem _
    | algebraMap c => exact c.2
    | add _ _ _ _ hu hv => exact add_mem hu hv
    | mul _ _ _ _ hu hv => exact SetLike.mul_mem_graded hu hv
  obtain ⟨s₀, hs₀⟩ := DirectSum.mem_summand.mp (hle _ hmem)
  have h2 : (0 : Γ(B.X 2, ⊤)) = evenUnitSection X ⊤ (by omega : 2 % 2 = 0) 1 :=
    (DirectSum.of_eq_of_ne (β := fun n ↦ Γ(B.X n, ⊤)) 0 2 s₀ (by omega)).symm.trans <|
      (congrArg (fun z : ⨁ n, Γ(B.X n, ⊤) ↦ z 2) hs₀).trans
        (DirectSum.of_eq_same (β := fun n ↦ Γ(B.X n, ⊤)) 2 _)
  exact evenUnitSection_one_ne_zero_spec R (by omega : 2 % 2 = 0) h2.symm

/-- Over `X = Spec (.of R)` for any nontrivial commutative ring `R`, `Proj_X(evenUnitAlgebra X)` is
nonempty. -/
theorem nonempty_relativeProj_evenUnitAlgebra_spec (R : Type u) [CommRing R] [Nontrivial R] :
    Nonempty (evenUnitAlgebra (Spec (.of R))).obj.relativeProj := by
  by_contra h; rw [not_nonempty_iff] at h
  let X := Spec (.of R); let B := (evenUnitAlgebra X).obj
  obtain ⟨m, hm⟩ := (CommMon.isEmpty_relativeProj_iff_forall_isNilpotent B).mp h ⊤
    (isAffineOpen_top X) 2 (by omega) (evenUnitTwoGen X ⊤) (B.of_mem_gradedSectionsGrading 2 _)
  rw [evenUnitTwoGen_pow X ⊤ m] at hm
  have hcomp : evenUnitSection X ⊤ (by omega : (2 * m) % 2 = 0) 1 = 0 :=
    (DirectSum.of_eq_same (β := fun n ↦ Γ(B.X n, ⊤)) (2 * m) _).symm.trans
      (congrArg (fun z : ⨁ n, Γ(B.X n, ⊤) ↦ z (2 * m)) hm)
  exact evenUnitSection_one_ne_zero_spec R (by omega : (2 * m) % 2 = 0) hcomp

/-- **Non-degree-one-generated projective witness over any nontrivial affine base**: for every
nontrivial commutative ring `R`, there exists a graded quasi-coherent algebra `B` over
`X = Spec (.of R)` with `B_0 ≅ 𝒪_X` and `B_1 = 0` that is finitely generated on affine opens, not
generated in degree one, has `B^{(2)}` generated in degree one, and has nonempty projective
relative `Proj`. -/
theorem exists_not_isGeneratedInDegreeOne_isProjective_spec (R : Type u) [CommRing R]
    [Nontrivial R] :
    ∃ B : GradedQuasicoherentAlgebra (Spec (.of R)),
      Nonempty (B.obj.X 0 ≅ 𝟙_ (Spec (.of R)).Modules) ∧
        Limits.IsZero (B.obj.X 1) ∧
        (∀ U : (Spec (.of R)).Opens, IsAffineOpen U →
          Algebra.FiniteType Γ(Spec (.of R), U) (⨁ n, Γ(B.obj.X n, U))) ∧
        ¬ B.obj.IsGeneratedInDegreeOne ∧
        (B.obj.veronese 2).IsGeneratedInDegreeOne ∧
        Nonempty B.obj.relativeProj ∧
        IsProjective B.obj.relativeProjToBase :=
  ⟨evenUnitAlgebra (Spec (.of R)),
    ⟨evenUnitAlgebraZeroIso (Spec (.of R))⟩,
    isZero_evenUnitAlgebra_obj_X_one (Spec (.of R)),
    fun U _ ↦ finiteType_gradedSections_evenUnitAlgebra (Spec (.of R)) U,
    not_isGeneratedInDegreeOne_evenUnitAlgebra_spec R,
    isGeneratedInDegreeOne_veronese_two_evenUnitAlgebra (Spec (.of R)),
    nonempty_relativeProj_evenUnitAlgebra_spec R,
    isProjective_relativeProjToBase_evenUnitAlgebra (Spec (.of R))⟩

/-- Over `X = Spec (.of ℚ)`, `evenUnitAlgebra X` is not generated in degree one. -/
theorem not_isGeneratedInDegreeOne_evenUnitAlgebra_specRat :
    ¬ (evenUnitAlgebra (Spec (.of ℚ))).obj.IsGeneratedInDegreeOne :=
  not_isGeneratedInDegreeOne_evenUnitAlgebra_spec ℚ

/-- Over `X = Spec (.of ℚ)`, `Proj_X(evenUnitAlgebra X)` is nonempty. -/
theorem nonempty_relativeProj_evenUnitAlgebra_specRat :
    Nonempty (evenUnitAlgebra (Spec (.of ℚ))).obj.relativeProj :=
  nonempty_relativeProj_evenUnitAlgebra_spec ℚ

/-- **Non-degree-one-generated projective witness over `Spec ℚ`**: there exists a graded
quasi-coherent algebra `B` over `X = Spec (.of ℚ)` with `B_0 ≅ 𝒪_X` and `B_1 = 0` that is finitely
generated on affine opens, not generated in degree one, has `B^{(2)}` generated in degree one, and
has nonempty projective relative `Proj`. -/
theorem exists_not_isGeneratedInDegreeOne_isProjective_specRat :
    ∃ B : GradedQuasicoherentAlgebra (Spec (.of ℚ)),
      Nonempty (B.obj.X 0 ≅ 𝟙_ (Spec (.of ℚ)).Modules) ∧
        Limits.IsZero (B.obj.X 1) ∧
        (∀ U : (Spec (.of ℚ)).Opens, IsAffineOpen U →
          Algebra.FiniteType Γ(Spec (.of ℚ), U) (⨁ n, Γ(B.obj.X n, U))) ∧
        ¬ B.obj.IsGeneratedInDegreeOne ∧
        (B.obj.veronese 2).IsGeneratedInDegreeOne ∧
        Nonempty B.obj.relativeProj ∧
        IsProjective B.obj.relativeProjToBase :=
  exists_not_isGeneratedInDegreeOne_isProjective_spec ℚ

end EvenUnitWitness

end PaperLib.AlgebraicGeometry.ProjectiveSpectrum
