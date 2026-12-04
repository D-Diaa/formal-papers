module

public import PaperLib.AlgebraicGeometry.Cohomology.SegreBaseChange

import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
import PaperLib.AlgebraicGeometry.Analytification.Projective
import PaperLib.AlgebraicGeometry.Cohomology.AlgebraSpreading
import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Permanence
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.Identity
import TauCeti.RingTheory.MvPolynomial.Homogenization

/-!
# Spreading Out Projective Schemes and Ample Line Bundles

This module proves the projective spreading-out theorems over finitely generated `ℤ`-subalgebras
of a field `k`:

1. **Standard-chart base change for `Proj I.quotientGrading`**: explicit affine-chart
   compatibility and tensor-product identifications for base changes of projective quotients.
2. **Spreading out open covers, line-bundle triviality, and ample pairs**: spreads any projective
   scheme `X` over a field `k` together with an ample invertible sheaf `L` to a projective quotient
   `Proj I.quotientGrading` over a finitely generated `ℤ`-subalgebra `A ⊆ k` equipped with an
   invertible sheaf `L_A` whose positive power is very ample over `A` and whose base change to `k`
   matches `(X, L)`.

## Main declarations

* `AlgebraicGeometry.projQuotientBaseChange_comp`,
  `AlgebraicGeometry.projQuotientBaseChange_preimage_basicOpen`,
  `AlgebraicGeometry.projQuotientChartRingMap`,
  `AlgebraicGeometry.projQuotientChartRingMap_mk`,
  `AlgebraicGeometry.projQuotientBaseChange_resLE_chartIso`,
  `AlgebraicGeometry.chartRingBaseChangeEquiv`,
  `AlgebraicGeometry.chartRingBaseChangeEquiv_one_tmul`,
  `AlgebraicGeometry.eqToIso_over_projQuotient`: standard-chart base-change compatibility and
  tensor-product identifications for `Proj I.quotientGrading`.
* `AlgebraicGeometry.lineBundleClass_pullback_pow`,
  `AlgebraicGeometry.exists_preimage_open_eq_top_of_field`,
  `AlgebraicGeometry.exists_trivial_lineBundle_subalgebra`,
  `AlgebraicGeometry.exists_projectiveLineBundleSpread`: spreading out open covers, line-bundle
  triviality, and projective schemes with ample invertible sheaves over finitely generated
  `ℤ`-subalgebras of a field.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace HomogeneousLocalization
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

section ProjChartBaseChange

private theorem eqToIso_projQuotientGradingι {R : Type u} [CommRing R] {n : ℕ}
    {I J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)} (h : I = J) :
    (eqToIso (congrArg (fun K : HomogeneousIdeal _ ↦ Proj K.quotientGrading) h)).hom ≫
      projQuotientGradingι J = projQuotientGradingι I := by
  subst h; simp

/-- Composition of `projQuotientBaseChange` along a scalar tower `R → S → T`. -/
theorem projQuotientBaseChange_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    projQuotientBaseChange S T (homogeneousIdealBaseChange R S I) ≫
      projQuotientBaseChange R S I =
      (eqToIso (congrArg (fun J : HomogeneousIdeal _ ↦ Proj J.quotientGrading)
        (homogeneousIdealBaseChange_comp (R := R) (S := S) (T := T) I))).hom ≫
        projQuotientBaseChange R T I := by
  rw [← cancel_mono (projQuotientGradingι I), Category.assoc,
    projQuotientBaseChange_comp_projQuotientGradingι,
    projQuotientBaseChange_comp_projQuotientGradingι_assoc, Category.assoc,
    projQuotientBaseChange_comp_projQuotientGradingι]
  have hP : projectiveSpaceBaseChange S T n ≫ projectiveSpaceBaseChange R S n =
      projectiveSpaceBaseChange R T n := by
    refine Scheme.hom_ext_of_forall _ _ fun x ↦ ?_
    obtain ⟨i, hix⟩ := Opens.mem_iSup.mp
      ((iSup_projectiveSpaceBasicOpen T n).symm ▸ Opens.mem_top x)
    refine ⟨projectiveSpaceBasicOpen T n i, hix, ?_⟩
    have hpre1 : projectiveSpaceBasicOpen T n i ≤
        projectiveSpaceBaseChange S T n ⁻¹ᵁ projectiveSpaceBasicOpen S n i :=
      (projectiveSpaceBaseChange_preimage_basicOpen S T n i).ge
    have hpre2 : projectiveSpaceBasicOpen S n i ≤
        projectiveSpaceBaseChange R S n ⁻¹ᵁ projectiveSpaceBasicOpen R n i :=
      (projectiveSpaceBaseChange_preimage_basicOpen R S n i).ge
    have hpre3 : projectiveSpaceBasicOpen T n i ≤
        projectiveSpaceBaseChange R T n ⁻¹ᵁ projectiveSpaceBasicOpen R n i :=
      (projectiveSpaceBaseChange_preimage_basicOpen R T n i).ge
    have hcomp :
        (projectiveSpaceBaseChange S T n).resLE (projectiveSpaceBasicOpen S n i)
            (projectiveSpaceBasicOpen T n i) hpre1 ≫
          (projectiveSpaceBaseChange R S n).resLE (projectiveSpaceBasicOpen R n i)
            (projectiveSpaceBasicOpen S n i) hpre2 =
        (projectiveSpaceBaseChange R T n).resLE (projectiveSpaceBasicOpen R n i)
            (projectiveSpaceBasicOpen T n i) hpre3 := by
      rw [← cancel_mono (projectiveSpaceChartIsoSpec R n i).hom, Category.assoc,
        projectiveSpaceBaseChange_resLE_chartIso, ← Category.assoc,
        projectiveSpaceBaseChange_resLE_chartIso, Category.assoc,
        projectiveSpaceBaseChange_resLE_chartIso, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      apply CommRingCat.hom_ext
      rw [CommRingCat.hom_ofHom, CommRingCat.hom_ofHom]
      refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_
      · simp [IsScalarTower.algebraMap_apply R S T]
      · simp
    calc
      (projectiveSpaceBasicOpen T n i).ι ≫
          (projectiveSpaceBaseChange S T n ≫ projectiveSpaceBaseChange R S n)
          = ((projectiveSpaceBaseChange S T n).resLE (projectiveSpaceBasicOpen S n i)
                (projectiveSpaceBasicOpen T n i) hpre1 ≫
              (projectiveSpaceBaseChange R S n).resLE (projectiveSpaceBasicOpen R n i)
                (projectiveSpaceBasicOpen S n i) hpre2) ≫
            (projectiveSpaceBasicOpen R n i).ι := by
            rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
              Scheme.Hom.resLE_comp_ι_assoc, Category.assoc]
      _ = (projectiveSpaceBaseChange R T n).resLE (projectiveSpaceBasicOpen R n i)
            (projectiveSpaceBasicOpen T n i) hpre3 ≫ (projectiveSpaceBasicOpen R n i).ι := by
            rw [hcomp]
      _ = (projectiveSpaceBasicOpen T n i).ι ≫ projectiveSpaceBaseChange R T n :=
            Scheme.Hom.resLE_comp_ι _ _
  rw [hP, ← Category.assoc,
    eqToIso_projQuotientGradingι (homogeneousIdealBaseChange_comp (R := R) (S := S) (T := T) I)]

/-- Preimage of the `i`-th standard affine chart under `projQuotientBaseChange`. -/
@[simp]
theorem projQuotientBaseChange_preimage_basicOpen (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) (i : Fin (n + 1)) :
    projQuotientBaseChange R S I ⁻¹ᵁ
        Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)) =
      Proj.basicOpen (homogeneousIdealBaseChange R S I).quotientGrading
        (Ideal.Quotient.mk (homogeneousIdealBaseChange R S I).toIdeal (MvPolynomial.X i)) := by
  rw [← projQuotientGradingι_preimage_projectiveSpaceBasicOpen I i,
    ← Scheme.Hom.comp_preimage, projQuotientBaseChange_comp_projQuotientGradingι,
    Scheme.Hom.comp_preimage, projectiveSpaceBaseChange_preimage_basicOpen,
    projQuotientGradingι_preimage_projectiveSpaceBasicOpen]

private theorem map_dehomogenize_homogeneousIdealBaseChange (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) (i : Fin (n + 1)) :
    (homogeneousIdealBaseChange R S I).toIdeal.map (TauCeti.dehomogenize i) =
      (I.toIdeal.map (TauCeti.dehomogenize i)).map (MvPolynomial.map (algebraMap R S)) := by
  rw [toIdeal_homogeneousIdealBaseChange]
  change (I.toIdeal.map (MvPolynomial.map (algebraMap R S))).map
        (TauCeti.dehomogenize i).toRingHom =
      (I.toIdeal.map (TauCeti.dehomogenize i).toRingHom).map (MvPolynomial.map (algebraMap R S))
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.map_C,
      MvPolynomial.algHom_C]
    simp [MvPolynomial.algebraMap_eq]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.map_X,
      TauCeti.dehomogenize_X]
    refine Fin.succAboveCases i ?_ (fun a ↦ ?_) j
    · simp
    · simp

/-- The canonical ring map on the `i`-th affine chart of `Proj I.quotientGrading` induced by
`algebraMap R S`. -/
noncomputable def projQuotientChartRingMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
    (i : Fin (n + 1)) :
    MvPolynomial (Fin n) R ⧸ I.toIdeal.map (TauCeti.dehomogenize i) →+*
      MvPolynomial (Fin n) S ⧸
        (homogeneousIdealBaseChange R S I).toIdeal.map (TauCeti.dehomogenize i) :=
  Ideal.Quotient.lift (I.toIdeal.map (TauCeti.dehomogenize i))
    ((Ideal.Quotient.mk _).comp (MvPolynomial.map (algebraMap R S))) fun p hp ↦ by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
        map_dehomogenize_homogeneousIdealBaseChange]
      exact Ideal.mem_map_of_mem _ hp

/-- Evaluation of `projQuotientChartRingMap` on a quotient class `Ideal.Quotient.mk _ p`. -/
theorem projQuotientChartRingMap_mk (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) (i : Fin (n + 1))
    (p : MvPolynomial (Fin n) R) :
    projQuotientChartRingMap R S I i (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap R S) p) :=
  Ideal.Quotient.lift_mk _ _ _

/-- Standard-chart compatibility for `projQuotientBaseChange`. -/
theorem projQuotientBaseChange_resLE_chartIso (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) (i : Fin (n + 1)) :
    (projQuotientBaseChange R S I).resLE
        (Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)))
        (Proj.basicOpen (homogeneousIdealBaseChange R S I).quotientGrading
          (Ideal.Quotient.mk (homogeneousIdealBaseChange R S I).toIdeal (MvPolynomial.X i)))
        (projQuotientBaseChange_preimage_basicOpen R S I i).ge ≫
      (projQuotientGradingChartIsoSpec R I i).hom =
      (projQuotientGradingChartIsoSpec S (homogeneousIdealBaseChange R S I) i).hom ≫
        Spec.map (CommRingCat.ofHom (projQuotientChartRingMap R S I i)) := by
  have hcl : IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (I.toIdeal.map (TauCeti.dehomogenize i))))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  rw [← cancel_mono (Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.mk (I.toIdeal.map (TauCeti.dehomogenize i)))))]
  rw [Category.assoc, ← projQuotientGrading_resLE_chartIso R I i, Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  have hring : (projQuotientChartRingMap R S I i).comp
      (Ideal.Quotient.mk (I.toIdeal.map (TauCeti.dehomogenize i))) =
      (Ideal.Quotient.mk
        ((homogeneousIdealBaseChange R S I).toIdeal.map (TauCeti.dehomogenize i))).comp
        (MvPolynomial.map (algebraMap R S)) :=
    RingHom.ext fun p ↦ projQuotientChartRingMap_mk R S I i p
  rw [hring, CommRingCat.ofHom_comp, Spec.map_comp,
    ← Category.assoc (projQuotientGradingChartIsoSpec S (homogeneousIdealBaseChange R S I) i).hom,
    ← projQuotientGrading_resLE_chartIso S (homogeneousIdealBaseChange R S I) i, Category.assoc,
    ← projectiveSpaceBaseChange_resLE_chartIso R S n i]
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono (projectiveSpaceBasicOpen R n i).ι, Category.assoc, Category.assoc,
    Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι_assoc, Scheme.Hom.resLE_comp_ι,
    Scheme.Hom.resLE_comp_ι_assoc, projQuotientBaseChange_comp_projQuotientGradingι]

/-- Base change identifies `S ⊗[R] (R[Y] ⧸ I|_{Xᵢ = 1})` with `S[Y] ⧸ I_S|_{Xᵢ = 1}`. -/
noncomputable def chartRingBaseChangeEquiv (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
    (i : Fin (n + 1)) :
    S ⊗[R] (MvPolynomial (Fin n) R ⧸ I.toIdeal.map (TauCeti.dehomogenize i)) ≃ₐ[S]
      MvPolynomial (Fin n) S ⧸
        (homogeneousIdealBaseChange R S I).toIdeal.map (TauCeti.dehomogenize i) := by
  let J := I.toIdeal.map (TauCeti.dehomogenize i)
  let e₁ := Algebra.TensorProduct.tensorQuotientEquiv (R := R) S (MvPolynomial (Fin n) R) S J
  let e₂ := MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) R S
  have hmap : (homogeneousIdealBaseChange R S I).toIdeal.map (TauCeti.dehomogenize i) =
      Ideal.map e₂.toRingHom
        (Ideal.map (Algebra.TensorProduct.includeRight (R := R) (A := S)
          (B := MvPolynomial (Fin n) R)).toRingHom J) := by
    rw [map_dehomogenize_homogeneousIdealBaseChange, Ideal.map_map]
    congr 1
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_
    · change MvPolynomial.map (algebraMap R S) (MvPolynomial.C r) =
        e₂ ((1 : S) ⊗ₜ[R] MvPolynomial.C r)
      rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
    · change MvPolynomial.map (algebraMap R S) (MvPolynomial.X j) =
        e₂ ((1 : S) ⊗ₜ[R] MvPolynomial.X j)
      rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
  exact e₁.trans (Ideal.quotientEquivAlg (R₁ := S) _ _ e₂ hmap)

/-- Evaluating `chartRingBaseChangeEquiv` on `(1 : S) ⊗ₜ[R] x` recovers
`projQuotientChartRingMap`. -/
theorem chartRingBaseChangeEquiv_one_tmul (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
    (i : Fin (n + 1)) (x : MvPolynomial (Fin n) R ⧸ I.toIdeal.map (TauCeti.dehomogenize i)) :
    chartRingBaseChangeEquiv R S I i ((1 : S) ⊗ₜ[R] x) = projQuotientChartRingMap R S I i x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk _
      (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) R S ((1 : S) ⊗ₜ[R] p)) = _
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
  rfl

end ProjChartBaseChange

section SpreadingOpenAndLineBundles

variable {k : Type u} [Field k]

private theorem exists_subalgebra_span_eq_top_of_baseChange (A : Subalgebra ℤ k) (hA : A.FG)
    {B : Type u} [CommRing B] [Algebra A B] {m : ℕ} (f : Fin m → B)
    (htop : Ideal.span (Set.range fun j : Fin m ↦ (1 : k) ⊗ₜ[A] f j) = ⊤) :
    ∃ (A' : Subalgebra ℤ k) (_ : Algebra A A') (_ : IsScalarTower ℤ A A')
      (_ : IsScalarTower A A' k),
      A'.FG ∧ Ideal.span (Set.range fun j : Fin m ↦ (1 : A') ⊗ₜ[A] f j) = ⊤ := by
  classical
  have hmem2 : (1 : k ⊗[A] B) ∈
      Ideal.span (Set.range fun j : Fin m ↦ (1 : k) ⊗ₜ[A] f j) := by
    rw [htop]; trivial
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem2
  obtain ⟨A₁, _, _, _, w, hfg₁, hw⟩ :=
    exists_subalgebra_lift_fin_tmul A hA m c
  let z : A₁ ⊗[A] B := (∑ j : Fin m, w j * ((1 : A₁) ⊗ₜ[A] f j)) - 1
  have hz0 : Algebra.TensorProduct.map (Algebra.ofId A₁ k) (AlgHom.id A B) z = 0 := by
    simp only [z, map_sub, map_sum, map_mul, map_one, hw, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply]
    change (∑ j : Fin m, c j * ((1 : k) ⊗ₜ[A] f j)) - 1 = 0
    have hc' : ∑ j : Fin m, c j * ((1 : k) ⊗ₜ[A] f j) = 1 := by
      simpa only [smul_eq_mul] using hc
    rw [hc', sub_self]
  obtain ⟨u, hu_ne, hu_kill⟩ := exists_smul_eq_zero_of_baseChange_eq_zero hz0
  obtain ⟨A₂, _, _, _, _, _, _, hfg₂, hunit⟩ := exists_adjoinInv_over A A₁ hfg₁ hu_ne
  let inc : A₁ ⊗[A] B →ₐ[A] A₂ ⊗[A] B :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ A₂) (AlgHom.id A B)
  have hinc_z : inc z = 0 := by
    have hsmul0 : algebraMap A₁ A₂ u • inc z = 0 := by
      rw [← tensorMap_smul_eq u z, hu_kill, map_zero]
    exact hunit.smul_eq_zero.mp hsmul0
  refine ⟨A₂, inferInstance, inferInstance, inferInstance, hfg₂, ?_⟩
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun]
  refine ⟨fun j ↦ inc (w j), ?_⟩
  have hinc_eq : (∑ j : Fin m, inc (w j) * ((1 : A₂) ⊗ₜ[A] f j)) - 1 = 0 := by
    simpa only [z, map_sub, map_sum, map_mul, map_one, inc, Algebra.TensorProduct.map_tmul,
      IsScalarTower.coe_toAlgHom', AlgHom.id_apply] using hinc_z
  simpa only [smul_eq_mul] using sub_eq_zero.mp hinc_eq

private lemma scheme_iso_hom_inv_apply {X Y : Scheme.{u}} (e : X ≅ Y) (y : Y) :
    e.hom (e.inv y) = y := by
  simp

private lemma scheme_iso_inv_hom_apply {X Y : Scheme.{u}} (e : X ≅ Y) (x : X) :
    e.inv (e.hom x) = x := by
  simp

/-- Pulling back a line-bundle class commutes with natural-number powers. -/
theorem lineBundleClass_pullback_pow {X Y : Scheme.{u}} (f : Y ⟶ X) (a : LineBundleClass X)
    (n : ℕ) : LineBundleClass.pullback f (a ^ n) = LineBundleClass.pullback f a ^ n := by
  simpa only [LineBundleClass.pullbackHom_apply] using map_pow (LineBundleClass.pullbackHom f) a n

private theorem exists_fin_basicOpen_span_eq_top_of_baseChange {R S : Type u}
    [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
    (U : (Proj I.quotientGrading).Opens)
    (hUS : projQuotientBaseChange R S I ⁻¹ᵁ U = ⊤) (i : Fin (n + 1)) :
    let VR := Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i))
    let BR := MvPolynomial (Fin n) R ⧸ I.toIdeal.map (TauCeti.dehomogenize i)
    let WR : Set (PrimeSpectrum BR) :=
      ((projQuotientGradingChartIsoSpec R I i).inv ⁻¹ᵁ (VR.ι ⁻¹ᵁ U)).1
    ∃ (m : ℕ) (f : Fin m → BR),
      (∀ j : Fin m, (PrimeSpectrum.basicOpen (f j) : Set (PrimeSpectrum BR)) ⊆ WR) ∧
      Ideal.span (Set.range fun j : Fin m ↦ (1 : S) ⊗ₜ[R] f j) = ⊤ := by
  classical
  let BR := MvPolynomial (Fin n) R ⧸ I.toIdeal.map (TauCeti.dehomogenize i)
  let BS := MvPolynomial (Fin n) S ⧸
    (homogeneousIdealBaseChange R S I).toIdeal.map (TauCeti.dehomogenize i)
  let VR := Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i))
  let VS := Proj.basicOpen (homogeneousIdealBaseChange R S I).quotientGrading
    (Ideal.Quotient.mk (homogeneousIdealBaseChange R S I).toIdeal (MvPolynomial.X i))
  let eR : (VR : Scheme.{u}) ≅ Spec (.of BR) := projQuotientGradingChartIsoSpec R I i
  let eS : (VS : Scheme.{u}) ≅ Spec (.of BS) :=
    projQuotientGradingChartIsoSpec S (homogeneousIdealBaseChange R S I) i
  let WR : (Spec (.of BR)).Opens := eR.inv ⁻¹ᵁ (VR.ι ⁻¹ᵁ U)
  let WRset : Set (PrimeSpectrum BR) := WR.1
  have hWR_open : IsOpen WRset := WR.isOpen
  let Tset : Set BR := {b : BR | (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum BR)) ⊆ WRset}
  have hT_cov : (⋃ b ∈ Tset, (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum BR))) = WRset := by
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun b hb ↦ hb) fun x hx ↦ ?_
    obtain ⟨_, ⟨b, rfl⟩, hxb, hb_sub⟩ :=
      (PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hWR_open) x hx
    exact Set.mem_iUnion₂.mpr ⟨b, hb_sub, hxb⟩
  let φS : BR →+* BS := projQuotientChartRingMap R S I i
  have hpre_S : (Spec.map (CommRingCat.ofHom φS)) ⁻¹ᵁ WR = ⊤ := by
    have hsq := projQuotientBaseChange_resLE_chartIso R S I i
    refine top_unique fun x _ ↦ ?_
    have hx_in : ((projQuotientBaseChange R S I).resLE VR VS
        (projQuotientBaseChange_preimage_basicOpen R S I i).ge ≫ eR.hom) (eS.inv x) ∈
        WRset := by
      change eR.inv (eR.hom (((projQuotientBaseChange R S I).resLE VR VS _ (eS.inv x)))) ∈
        (VR.ι ⁻¹ᵁ U : Set VR)
      rw [scheme_iso_inv_hom_apply]
      change VR.ι (((projQuotientBaseChange R S I).resLE VR VS _) (eS.inv x)) ∈ U
      rw [← Scheme.Hom.comp_apply, Scheme.Hom.resLE_comp_ι, Scheme.Hom.comp_apply]
      have : VS.ι (eS.inv x) ∈ (projQuotientBaseChange R S I ⁻¹ᵁ U : Set _) := by
        rw [hUS]; trivial
      exact this
    have hsq_x := congrArg
      (fun g : (VS : Scheme.{u}) ⟶ Spec (.of BR) ↦ g (eS.inv x)) hsq
    change ((projQuotientBaseChange R S I).resLE VR VS
        (projQuotientBaseChange_preimage_basicOpen R S I i).ge ≫ eR.hom) (eS.inv x) =
      (Spec.map (CommRingCat.ofHom φS)) (eS.hom (eS.inv x)) at hsq_x
    rw [scheme_iso_hom_inv_apply] at hsq_x
    change (Spec.map (CommRingCat.ofHom φS)) x ∈ WRset
    rwa [← hsq_x]
  have hcov_S :
      (⋃ b ∈ Tset, (PrimeSpectrum.basicOpen (φS b) : Set (PrimeSpectrum BS))) = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
    have hxWR : PrimeSpectrum.comap φS x ∈ WRset := by
      have hx1 : x ∈ ((Spec.map (CommRingCat.ofHom φS)) ⁻¹ᵁ WR).1 := by
        rw [hpre_S]; trivial
      exact hx1
    rw [← hT_cov, Set.mem_iUnion] at hxWR
    obtain ⟨b, hb⟩ := hxWR
    rw [Set.mem_iUnion] at hb
    obtain ⟨hbT, hxb⟩ := hb
    exact ⟨b, hbT, hxb⟩
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ :=
    (isCompact_univ (X := PrimeSpectrum BS)).elim_finite_subcover_image
    (fun b _ ↦ (PrimeSpectrum.basicOpen (φS b)).isOpen) (by rw [hcov_S])
  let Ffin : Finset BR := hF_fin.toFinset
  let m := Ffin.card
  let f : Fin m → BR := fun j ↦ (Ffin.equivFin.symm j).1
  have hf_T : ∀ j : Fin m, f j ∈ Tset :=
    fun j ↦ hF_sub (hF_fin.mem_toFinset.mp (Ffin.equivFin.symm j).2)
  have hspan_S : Ideal.span (Set.range fun j : Fin m ↦ φS (f j)) = ⊤ := by
    rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff]
    refine top_unique fun x _ ↦ ?_
    have hx := hF_cov (Set.mem_univ x)
    rw [Set.mem_iUnion] at hx
    obtain ⟨b, hb⟩ := hx
    rw [Set.mem_iUnion] at hb
    obtain ⟨hbF, hxb⟩ := hb
    refine Opens.mem_iSup.mpr ⟨Ffin.equivFin ⟨b, hF_fin.mem_toFinset.mpr hbF⟩, ?_⟩
    simpa [f] using hxb
  refine ⟨m, f, hf_T, ?_⟩
  let eSB := chartRingBaseChangeEquiv R S I i
  have hmap : Ideal.map eSB.toRingHom
      (Ideal.span (Set.range fun j : Fin m ↦ (1 : S) ⊗ₜ[R] f j)) = ⊤ := by
    rw [Ideal.map_span, ← Set.range_comp]
    have hcomp : (fun j : Fin m ↦ eSB ((1 : S) ⊗ₜ[R] f j)) = fun j ↦ φS (f j) :=
      funext fun j ↦ chartRingBaseChangeEquiv_one_tmul R S I i (f j)
    change Ideal.span (Set.range fun j : Fin m ↦ eSB ((1 : S) ⊗ₜ[R] f j)) = ⊤
    rw [hcomp]
    exact hspan_S
  rw [Ideal.eq_top_iff_one]
  have h1 : (1 : BS) ∈ Ideal.map eSB.toRingHom
      (Ideal.span (Set.range fun j : Fin m ↦ (1 : S) ⊗ₜ[R] f j)) := by
    rw [hmap]; trivial
  have h2 := Ideal.mem_map_of_mem eSB.symm.toRingHom h1
  rw [Ideal.map_map] at h2
  have hid : eSB.symm.toRingHom.comp eSB.toRingHom = RingHom.id _ :=
    RingHom.ext fun z ↦ eSB.symm_apply_apply z
  rw [hid, Ideal.map_id, map_one] at h2
  exact h2

private lemma resLE_ι_apply {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (V : X.Opens)
    (h : V ≤ f ⁻¹ᵁ U) (x : (V : Scheme.{u})) : U.ι (f.resLE U V h x) = f x.1 := by
  have h1 := congrArg (fun g : (V : Scheme.{u}) ⟶ Y ↦ g x) (Scheme.Hom.resLE_comp_ι f h)
  exact (Scheme.Hom.comp_apply _ _ x).symm.trans
    (h1.trans ((Scheme.Hom.comp_apply _ _ x).trans (congrArg f (Scheme.Opens.ι_apply (U := V) x))))

private theorem basicOpen_le_preimage_of_chartSpan_eq_top {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
    (U : (Proj I.quotientGrading).Opens) (i : Fin (n + 1)) {m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) R ⧸ I.toIdeal.map (TauCeti.dehomogenize i))
    (hf_S :
      let VR := Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i))
      let BR := MvPolynomial (Fin n) R ⧸ I.toIdeal.map (TauCeti.dehomogenize i)
      let WR : Set (PrimeSpectrum BR) :=
        ((projQuotientGradingChartIsoSpec R I i).inv ⁻¹ᵁ (VR.ι ⁻¹ᵁ U)).1
      ∀ j : Fin m, (PrimeSpectrum.basicOpen (f j) : Set (PrimeSpectrum BR)) ⊆ WR)
    (hspan : Ideal.span (Set.range fun j : Fin m ↦ (1 : S) ⊗ₜ[R] f j) = ⊤) :
    Proj.basicOpen (homogeneousIdealBaseChange R S I).quotientGrading
      (Ideal.Quotient.mk (homogeneousIdealBaseChange R S I).toIdeal (MvPolynomial.X i)) ≤
      projQuotientBaseChange R S I ⁻¹ᵁ U := by
  let BR := MvPolynomial (Fin n) R ⧸ I.toIdeal.map (TauCeti.dehomogenize i)
  let VR := Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i))
  let eR : (VR : Scheme.{u}) ≅ Spec (.of BR) := projQuotientGradingChartIsoSpec R I i
  let φ : BR →+* MvPolynomial (Fin n) S ⧸
      (homogeneousIdealBaseChange R S I).toIdeal.map (TauCeti.dehomogenize i) :=
    projQuotientChartRingMap R S I i
  have hspan_S : Ideal.span (Set.range fun j : Fin m ↦ φ (f j)) = ⊤ := by
    let eB := chartRingBaseChangeEquiv R S I i
    have hcomp : (fun j : Fin m ↦ eB ((1 : S) ⊗ₜ[R] f j)) = fun j ↦ φ (f j) :=
      funext fun j ↦ chartRingBaseChangeEquiv_one_tmul R S I i (f j)
    have h1 : Ideal.map eB.toRingHom
        (Ideal.span (Set.range fun j : Fin m ↦ (1 : S) ⊗ₜ[R] f j)) = ⊤ := by
      rw [hspan, Ideal.map_top]
    rw [Ideal.map_span, ← Set.range_comp] at h1
    change Ideal.span (Set.range fun j : Fin m ↦ eB ((1 : S) ⊗ₜ[R] f j)) = ⊤ at h1
    rwa [hcomp] at h1
  have hcov : ⨆ j : Fin m, PrimeSpectrum.basicOpen (φ (f j)) = ⊤ :=
    PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr hspan_S
  let VS := Proj.basicOpen (homogeneousIdealBaseChange R S I).quotientGrading
    (Ideal.Quotient.mk (homogeneousIdealBaseChange R S I).toIdeal (MvPolynomial.X i))
  let eS := projQuotientGradingChartIsoSpec S (homogeneousIdealBaseChange R S I) i
  intro x hx
  let xS : (VS : Scheme.{u}) := ⟨x, hx⟩
  let y : PrimeSpectrum _ := eS.hom xS
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hcov.symm ▸ Opens.mem_top y)
  have hcomap_WR : PrimeSpectrum.comap φ y ∈ (eR.inv ⁻¹ᵁ (VR.ι ⁻¹ᵁ U)).1 := hf_S j hj
  have hsq := projQuotientBaseChange_resLE_chartIso R S I i
  have hsq_x := congrArg (fun g : (VS : Scheme.{u}) ⟶ Spec (.of BR) ↦ g xS) hsq
  change ((projQuotientBaseChange R S I).resLE VR VS
      (projQuotientBaseChange_preimage_basicOpen R S I i).ge ≫ eR.hom) xS =
    (Spec.map (CommRingCat.ofHom φ)) y at hsq_x
  have hmem : ((projQuotientBaseChange R S I).resLE VR VS
      (projQuotientBaseChange_preimage_basicOpen R S I i).ge ≫ eR.hom) xS ∈
      (eR.inv ⁻¹ᵁ (VR.ι ⁻¹ᵁ U)).1 := by
    rw [hsq_x]; exact hcomap_WR
  change eR.inv (eR.hom (((projQuotientBaseChange R S I).resLE VR VS _) xS)) ∈
    (VR.ι ⁻¹ᵁ U : Set VR) at hmem
  rw [scheme_iso_inv_hom_apply] at hmem
  change VR.ι (((projQuotientBaseChange R S I).resLE VR VS _) xS) ∈ U at hmem
  rw [resLE_ι_apply] at hmem
  exact hmem

private theorem exists_basicOpen_le_preimage_of_field (A : Subalgebra ℤ k) (hA : A.FG) {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A))
    (U : (Proj I.quotientGrading).Opens)
    (hUk : projQuotientBaseChange A k I ⁻¹ᵁ U = ⊤) (i : Fin (n + 1)) :
    ∃ (A' : Subalgebra ℤ k) (_ : Algebra A A') (_ : IsScalarTower ℤ A A')
      (_ : IsScalarTower A A' k),
      A'.FG ∧
        Proj.basicOpen (homogeneousIdealBaseChange A A' I).quotientGrading
          (Ideal.Quotient.mk (homogeneousIdealBaseChange A A' I).toIdeal (MvPolynomial.X i)) ≤
        projQuotientBaseChange A A' I ⁻¹ᵁ U := by
  obtain ⟨m, f, hf_S, hspan_ten⟩ := exists_fin_basicOpen_span_eq_top_of_baseChange I U hUk i
  obtain ⟨A', _, _, _, hfg', hspan'⟩ :=
    exists_subalgebra_span_eq_top_of_baseChange A hA f hspan_ten
  exact ⟨A', inferInstance, inferInstance, inferInstance, hfg',
    basicOpen_le_preimage_of_chartSpan_eq_top I U i f hf_S hspan'⟩

private theorem basicOpen_le_preimage_of_eq {R : Type u} [CommRing R] {n : ℕ}
    {I J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)} (h : I = J)
    {X : Scheme.{u}} {f : Proj J.quotientGrading ⟶ X} {U : X.Opens} {i : Fin (n + 1)}
    (hle : Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)) ≤
      (eqToIso (congrArg (fun K : HomogeneousIdeal _ ↦ Proj K.quotientGrading) h)).hom ⁻¹ᵁ
        (f ⁻¹ᵁ U)) :
    Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X i)) ≤
      f ⁻¹ᵁ U := by
  subst h
  simpa only [eqToIso_refl, Iso.refl_hom, Scheme.Hom.id_preimage] using hle

private theorem basicOpen_le_preimage_of_tower {R S T : Type u}
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
    (U : (Proj I.quotientGrading).Opens) (i : Fin (n + 1))
    (hS : Proj.basicOpen (homogeneousIdealBaseChange R S I).quotientGrading
      (Ideal.Quotient.mk (homogeneousIdealBaseChange R S I).toIdeal (MvPolynomial.X i)) ≤
      projQuotientBaseChange R S I ⁻¹ᵁ U) :
    Proj.basicOpen (homogeneousIdealBaseChange R T I).quotientGrading
      (Ideal.Quotient.mk (homogeneousIdealBaseChange R T I).toIdeal (MvPolynomial.X i)) ≤
      projQuotientBaseChange R T I ⁻¹ᵁ U := by
  have hcomp := projQuotientBaseChange_comp (R := R) (S := S) (T := T) I
  have h1 := Scheme.Hom.preimage_mono
    (projQuotientBaseChange S T (homogeneousIdealBaseChange R S I)) hS
  rw [projQuotientBaseChange_preimage_basicOpen S T (homogeneousIdealBaseChange R S I) i,
    ← Scheme.Hom.comp_preimage, hcomp, Scheme.Hom.comp_preimage] at h1
  exact basicOpen_le_preimage_of_eq
    (homogeneousIdealBaseChange_comp (R := R) (S := S) (T := T) I) h1

private theorem exists_subalgebra_sup_basicOpen_le (A B D : Subalgebra ℤ k)
    [Algebra A B] [IsScalarTower A B k] [Algebra A D] [IsScalarTower A D k]
    (hB_fg : B.FG) (hD_fg : D.FG) {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A))
    (U : (Proj I.quotientGrading).Opens) (r : ℕ) (hr : r < n + 1)
    (hB_le : ∀ i : Fin (n + 1), i.1 < r →
      Proj.basicOpen (homogeneousIdealBaseChange A B I).quotientGrading
        (Ideal.Quotient.mk (homogeneousIdealBaseChange A B I).toIdeal (MvPolynomial.X i)) ≤
      projQuotientBaseChange A B I ⁻¹ᵁ U)
    (hD_le :
      Proj.basicOpen (homogeneousIdealBaseChange A D I).quotientGrading
        (Ideal.Quotient.mk (homogeneousIdealBaseChange A D I).toIdeal
          (MvPolynomial.X ⟨r, hr⟩)) ≤
      projQuotientBaseChange A D I ⁻¹ᵁ U) :
    ∃ (C : Subalgebra ℤ k) (_ : Algebra A C) (_ : IsScalarTower ℤ A C) (_ : IsScalarTower A C k),
      C.FG ∧ ∀ i : Fin (n + 1), i.1 < r + 1 →
        Proj.basicOpen (homogeneousIdealBaseChange A C I).quotientGrading
          (Ideal.Quotient.mk (homogeneousIdealBaseChange A C I).toIdeal (MvPolynomial.X i)) ≤
        projQuotientBaseChange A C I ⁻¹ᵁ U := by
  let C : Subalgebra ℤ k := B ⊔ D
  have hBC : B ≤ C := le_sup_left
  have hDC : D ≤ C := le_sup_right
  have hAB : A ≤ B := fun a ha ↦ by
    have h1 : ((algebraMap A B ⟨a, ha⟩ : B) : k) = a := subalgebra_coe_algebraMap ⟨a, ha⟩
    exact h1 ▸ (algebraMap A B ⟨a, ha⟩).2
  have hAC : A ≤ C := hAB.trans hBC
  let _ : Algebra B C := (Subalgebra.inclusion hBC).toRingHom.toAlgebra
  let _ : Algebra D C := (Subalgebra.inclusion hDC).toRingHom.toAlgebra
  let _ : Algebra A C := (Subalgebra.inclusion hAC).toRingHom.toAlgebra
  have _ : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun a ↦ Subtype.ext <| by
    change (a : k) = ((algebraMap A B a : B) : k)
    exact (subalgebra_coe_algebraMap a).symm
  have _ : IsScalarTower A D C := IsScalarTower.of_algebraMap_eq fun a ↦ Subtype.ext <| by
    change (a : k) = ((algebraMap A D a : D) : k)
    exact (subalgebra_coe_algebraMap a).symm
  have _ : IsScalarTower ℤ A C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower A C k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine ⟨C, inferInstance, inferInstance, inferInstance, hB_fg.sup hD_fg, fun i hi ↦ ?_⟩
  by_cases hir : i.1 < r
  · exact basicOpen_le_preimage_of_tower (R := A) (S := B) (T := C) I U i (hB_le i hir)
  · have hi_val : i.1 = r := by omega
    have hi_eq : i = ⟨r, hr⟩ := Fin.ext hi_val
    subst hi_eq
    exact basicOpen_le_preimage_of_tower (R := A) (S := D) (T := C) I U ⟨r, hr⟩ hD_le

/-- If an open subset `U` of `Proj I.quotientGrading` over a finitely generated `ℤ`-subalgebra
`A ⊆ k` pulls back to `⊤` over `k`, then it already pulls back to `⊤` over some finitely generated
subalgebra `A' ⊇ A` inside `k`. -/
theorem exists_preimage_open_eq_top_of_field (A : Subalgebra ℤ k) (hA : A.FG) {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A))
    (U : (Proj I.quotientGrading).Opens)
    (hUk : projQuotientBaseChange A k I ⁻¹ᵁ U = ⊤) :
    ∃ (A' : Subalgebra ℤ k) (_ : Algebra A A') (_ : IsScalarTower ℤ A A')
      (_ : IsScalarTower A A' k),
      A'.FG ∧ projQuotientBaseChange A A' I ⁻¹ᵁ U = ⊤ := by
  classical
  choose Af hAlg hZ hK hfg hle using exists_basicOpen_le_preimage_of_field A hA I U hUk
  have hsup : ∀ r : ℕ, r ≤ n + 1 →
      ∃ (B : Subalgebra ℤ k) (_ : Algebra A B) (_ : IsScalarTower ℤ A B) (_ : IsScalarTower A B k),
        B.FG ∧ ∀ i : Fin (n + 1), i.1 < r →
          Proj.basicOpen (homogeneousIdealBaseChange A B I).quotientGrading
            (Ideal.Quotient.mk (homogeneousIdealBaseChange A B I).toIdeal (MvPolynomial.X i)) ≤
          projQuotientBaseChange A B I ⁻¹ᵁ U := by
    intro r hr
    induction r with
    | zero =>
      exact ⟨A, inferInstance, inferInstance, inferInstance, hA, fun i hi ↦ by omega⟩
    | succ r ih =>
      obtain ⟨B, _, _, _, hB_fg, hB_le⟩ := ih (by omega)
      let ir : Fin (n + 1) := ⟨r, hr⟩
      let _ : Algebra A (Af ir) := hAlg ir
      have _ : IsScalarTower A (Af ir) k := hK ir
      exact exists_subalgebra_sup_basicOpen_le A B (Af ir) hB_fg (hfg ir) I U r hr hB_le (hle ir)
  obtain ⟨A', _, _, _, hfg', hall⟩ := hsup (n + 1) le_rfl
  refine ⟨A', inferInstance, inferInstance, inferInstance, hfg', top_unique ?_⟩
  rw [← (homogeneousIdealBaseChange A A' I).iSup_basicOpen_eq_top]
  exact iSup_le fun i ↦ hall i i.2

private theorem exists_fin_sum_pullbackSectionsLE_of_flat {R S : Type u}
    [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
    [CompactSpace X] [QuasiSeparatedSpace X] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (M : X.Modules) [M.IsQuasicoherent] (sy : Γ((Scheme.Modules.pullback g).obj M, ⊤)) :
    ∃ (m : ℕ) (c : Fin m → S) (s : Fin m → Γ(M, ⊤)),
      let _ : Module S Γ((Scheme.Modules.pullback g).obj M, ⊤) :=
        Module.compHom _ ((Y.baseRingToStructurePresheaf S).app (op ⊤)).hom
      sy = ∑ j : Fin m, c j • g.pullbackSectionsLE M ⊤ ⊤ g.preimage_top.ge (s j) := by
  classical
  let : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  let : Algebra S Γ(Y, g ⁻¹ᵁ ⊤) :=
    ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ ⊤))).hom.toAlgebra
  let : Module R Γ(M, ⊤) := Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom
  let : Module S Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ ⊤) :=
    Module.compHom _ ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ ⊤))).hom
  let : Module R Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ ⊤) :=
    Module.compHom _ (algebraMap R S)
  have : IsScalarTower R Γ(X, ⊤) Γ(M, ⊤) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower S Γ(Y, g ⁻¹ᵁ ⊤) Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ ⊤) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R S Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ ⊤) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hσ : IsBaseChange S (g.pullbackSectionsBaseLinear M ⊤ H.toCommSq) :=
    g.isBaseChange_pullbackSections_of_isQuasiSeparated M H (U := ⊤)
      (by simpa using isCompact_univ (X := X)) (by simpa using isQuasiSeparated_univ (α := X))
  let sy' : Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ ⊤) :=
    ((Scheme.Modules.pullback g).obj M).presheaf.map (eqToIso g.preimage_top).op.hom sy
  obtain ⟨z, hz⟩ := hσ.equiv.surjective sy'
  have hsum (w : S ⊗[R] Γ(M, ⊤)) : ∃ (m : ℕ) (c : Fin m → S) (s : Fin m → Γ(M, ⊤)),
      w = ∑ j : Fin m, c j ⊗ₜ[R] s j := by
    induction w using TensorProduct.inductionOn with
    | tmul r x => exact ⟨1, fun _ ↦ r, fun _ ↦ x, by simp⟩
    | add x y hx hy =>
      obtain ⟨m₁, c₁, s₁, rfl⟩ := hx
      obtain ⟨m₂, c₂, s₂, rfl⟩ := hy
      refine ⟨m₁ + m₂, Fin.append c₁ c₂, Fin.append s₁ s₂, ?_⟩
      rw [Fin.sum_univ_add]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by simp
  obtain ⟨m, c, s, rfl⟩ := hsum z
  refine ⟨m, c, s, ?_⟩
  have hsy_back :
      ((Scheme.Modules.pullback g).obj M).presheaf.map (homOfLE g.preimage_top.ge).op sy' = sy := by
    dsimp only [sy']
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    have hid : (eqToIso g.preimage_top).op.hom ≫ (homOfLE g.preimage_top.ge).op =
        𝟙 (Opposite.op (⊤ : Y.Opens)) := Subsingleton.elim _ _
    rw [hid]
    simp
  rw [← hsy_back, ← hz, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hσ.equiv_tmul, Scheme.Hom.pullbackSectionsBaseLinear_apply]
  change ((Scheme.Modules.pullback g).obj M).presheaf.map (homOfLE g.preimage_top.ge).op
      (((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ ⊤)) (c j)) •
        g.pullbackSections M ⊤ (s j)) =
    ((Y.baseRingToStructurePresheaf S).app (op ⊤) (c j)) •
      g.pullbackSectionsLE M ⊤ ⊤ g.preimage_top.ge (s j)
  rw [Scheme.Modules.map_smul, ← Scheme.Hom.pullbackSectionsLE_apply]
  congr 1
  have hnat := ConcreteCategory.congr_hom
    ((Y.baseRingToStructurePresheaf S).naturality (homOfLE g.preimage_top.ge).op) (c j)
  simp only [Functor.const_obj_map, ConcreteCategory.comp_apply] at hnat
  exact hnat.symm

private theorem exists_subalgebra_lift_baseChange_section (A : Subalgebra ℤ k) (hA : A.FG)
    {X : Scheme.{u}} [X.Over (Spec (.of A))] [CompactSpace X] [QuasiSeparatedSpace X]
    {Xk : Scheme.{u}} [Xk.Over (Spec (.of k))] {gk : Xk ⟶ X}
    (Hk : IsPullback gk (Xk ↘ Spec (.of k)) (X ↘ Spec (.of A))
      (Spec.map (CommRingCat.ofHom (algebraMap A k))))
    (M : X.Modules) [M.IsQuasicoherent] (sk : Γ((Scheme.Modules.pullback gk).obj M, ⊤)) :
    ∃ (A₁ : Subalgebra ℤ k) (_ : Algebra A A₁) (_ : IsScalarTower ℤ A A₁)
      (_ : IsScalarTower A A₁ k) (m : ℕ) (c : Fin m → A₁) (s : Fin m → Γ(M, ⊤)),
      A₁.FG ∧
        let _ : Module k Γ((Scheme.Modules.pullback gk).obj M, ⊤) :=
          Module.compHom _ ((Xk.baseRingToStructurePresheaf k).app (op ⊤)).hom
        sk = ∑ j : Fin m, (c j : k) • gk.pullbackSectionsLE M ⊤ ⊤ gk.preimage_top.ge (s j) := by
  classical
  have _ : Module.Flat A k := flat_field_of_subalgebra A
  obtain ⟨m, c, s, hsk⟩ := exists_fin_sum_pullbackSectionsLE_of_flat Hk M sk
  obtain ⟨A₁, _, _, _, hfg₁, hc₁⟩ := exists_adjoin_finset A hA (Finset.univ.image c)
  exact ⟨A₁, inferInstance, inferInstance, inferInstance, m,
    fun j ↦ ⟨c j, hc₁ _ (Finset.mem_image_of_mem c (Finset.mem_univ j))⟩, s, hfg₁, hsk⟩

private theorem pullbackSectionsLE_eqToIso_app {X Y : Scheme.{u}} {f g : Y ⟶ X} (h : f = g)
    (M : X.Modules) (s : Γ(M, ⊤)) :
    (eqToIso (congrArg (fun k : Y ⟶ X ↦ (Scheme.Modules.pullback k).obj M) h)).hom.app ⊤
        (f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge s) =
      g.pullbackSectionsLE M ⊤ ⊤ g.preimage_top.ge s := by
  subst h; simp

/-- Compatibility of the `eqToIso` between `Proj I.quotientGrading` and `Proj J.quotientGrading`
with the structure morphism to `Spec R`. -/
theorem eqToIso_over_projQuotient {R : Type u} [CommRing R] {n : ℕ}
    {I J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)} (h : I = J) :
    (eqToIso (congrArg (fun K : HomogeneousIdeal _ ↦ Proj K.quotientGrading) h)).hom ≫
      (Proj J.quotientGrading ↘ Spec (.of R)) =
    (Proj I.quotientGrading ↘ Spec (.of R)) := by
  subst h; simp

private theorem preimage_nonvanishingLocus_sum_eq_top {S T : Type u}
    [CommRing S] [CommRing T] [Algebra S T]
    {X X₁ XT X₂ : Scheme.{u}} [X₁.Over (Spec (.of S))]
    [XT.Over (Spec (.of T))]
    (g₁ : X₁ ⟶ X) (g₂ : X₂ ⟶ X₁) (gT : XT ⟶ X) (e : X₂ ≅ XT)
    (hgcomp : g₂ ≫ g₁ = e.hom ≫ gT)
    (hsq₂ : g₂ ≫ (X₁ ↘ Spec (.of S)) =
      (e.hom ≫ (XT ↘ Spec (.of T))) ≫ Spec.map (CommRingCat.ofHom (algebraMap S T)))
    (M : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    {m : ℕ} (c : Fin m → S) (s : Fin m → Γ(M, ⊤))
    (sk : Γ((Scheme.Modules.pullback gT).obj M, ⊤))
    (hsk : ((Scheme.Modules.pullback gT).obj M).nonvanishingLocus sk = ⊤)
    (hsk_eq :
      let _ : Module T Γ((Scheme.Modules.pullback gT).obj M, ⊤) :=
        Module.compHom _ ((XT.baseRingToStructurePresheaf T).app (op ⊤)).hom
      sk = ∑ j : Fin m, algebraMap S T (c j) •
        gT.pullbackSectionsLE M ⊤ ⊤ gT.preimage_top.ge (s j)) :
    let M₁ : X₁.Modules := (Scheme.Modules.pullback g₁).obj M
    let _ : Module S Γ(M₁, ⊤) :=
      Module.compHom _ ((X₁.baseRingToStructurePresheaf S).app (op ⊤)).hom
    let s₁ : Γ(M₁, ⊤) :=
      ∑ j : Fin m, c j • g₁.pullbackSectionsLE M ⊤ ⊤ g₁.preimage_top.ge (s j)
    g₂ ⁻¹ᵁ M₁.nonvanishingLocus s₁ = ⊤ := by
  let _ : X₂.Over (Spec (.of T)) := ⟨e.hom ≫ (XT ↘ Spec (.of T))⟩
  let M₁ : X₁.Modules := (Scheme.Modules.pullback g₁).obj M
  let _ : Module S Γ(M₁, ⊤) :=
    Module.compHom _ ((X₁.baseRingToStructurePresheaf S).app (op ⊤)).hom
  let s₁ : Γ(M₁, ⊤) :=
    ∑ j : Fin m, c j • g₁.pullbackSectionsLE M ⊤ ⊤ g₁.preimage_top.ge (s j)
  let φ₁ : (Scheme.Modules.pullback g₂).obj M₁ ≅
      (Scheme.Modules.pullback (g₂ ≫ g₁)).obj M :=
    (Scheme.Modules.pullbackComp g₂ g₁).app M
  let φ₂ : (Scheme.Modules.pullback (g₂ ≫ g₁)).obj M ≅
      (Scheme.Modules.pullback (e.hom ≫ gT)).obj M :=
    eqToIso (congrArg (fun f ↦ (Scheme.Modules.pullback f).obj M) hgcomp)
  let φ₃ : (Scheme.Modules.pullback (e.hom ≫ gT)).obj M ≅
      (Scheme.Modules.pullback e.hom).obj ((Scheme.Modules.pullback gT).obj M) :=
    ((Scheme.Modules.pullbackComp e.hom gT).app M).symm
  let φ : (Scheme.Modules.pullback g₂).obj M₁ ≅
      (Scheme.Modules.pullback e.hom).obj ((Scheme.Modules.pullback gT).obj M) :=
    φ₁ ≪≫ φ₂ ≪≫ φ₃
  have hpull_eq : φ.hom.app ⊤ (g₂.pullbackSectionsLE M₁ ⊤ ⊤ g₂.preimage_top.ge s₁) =
      e.hom.pullbackSectionsLE ((Scheme.Modules.pullback gT).obj M) ⊤ ⊤
        e.hom.preimage_top.ge sk := by
    have hsec (j : Fin m) :
        φ.hom.app ⊤ (g₂.pullbackSectionsLE M₁ ⊤ ⊤ g₂.preimage_top.ge
          (g₁.pullbackSectionsLE M ⊤ ⊤ g₁.preimage_top.ge (s j))) =
        e.hom.pullbackSectionsLE ((Scheme.Modules.pullback gT).obj M) ⊤ ⊤
          e.hom.preimage_top.ge (gT.pullbackSectionsLE M ⊤ ⊤ gT.preimage_top.ge (s j)) := by
      have hcomp1 :=
        g₁.pullbackSectionsLE_comp_hom M ⊤ g₂ ⊤ g₁.preimage_top.ge g₂.preimage_top.ge (s j)
      have hcomp3 :=
        gT.pullbackSectionsLE_comp_hom M ⊤ e.hom ⊤
          gT.preimage_top.ge e.hom.preimage_top.ge (s j)
      have hcomp2 := pullbackSectionsLE_eqToIso_app hgcomp M (s j)
      have h3eq : φ₃.hom.app ⊤
          ((e.hom ≫ gT).pullbackSectionsLE M ⊤ ⊤ (e.hom ≫ gT).preimage_top.ge (s j)) =
          e.hom.pullbackSectionsLE ((Scheme.Modules.pullback gT).obj M) ⊤ ⊤
            e.hom.preimage_top.ge
            (gT.pullbackSectionsLE M ⊤ ⊤ gT.preimage_top.ge (s j)) := by
        rw [← hcomp3]
        change (φ₃.inv ≫ φ₃.hom).app ⊤ _ = _
        rw [φ₃.inv_hom_id]
        rfl
      simp only [φ, Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
      dsimp only [φ₁, φ₂, Iso.app_hom]
      rw [hcomp1, hcomp2, h3eq]
    have hbase_g₂ (a : S) :
        (g₂.appLE ⊤ ⊤ g₂.preimage_top.ge) ((X₁.baseRingToStructurePresheaf S).app (op ⊤) a) =
        (X₂.baseRingToStructurePresheaf T).app (op ⊤) (algebraMap S T a) := by
      have heq : (X₁.baseRingToStructurePresheaf S).app (op ⊤) ≫
            g₂.appLE ⊤ ⊤ g₂.preimage_top.ge =
          CommRingCat.ofHom (algebraMap S T) ≫
            (X₂.baseRingToStructurePresheaf T).app (op ⊤) := by
        rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE S X₁,
          Scheme.baseRingToStructurePresheaf_app_eq_appLE T X₂, Category.assoc]
        have hw : ∀ e₁ e₂, (g₂ ≫ X₁ ↘ Spec (.of S)).appLE ⊤ ⊤ e₁ =
            (X₂ ↘ Spec (.of T) ≫ Spec.map (CommRingCat.ofHom (algebraMap S T))).appLE
              ⊤ ⊤ e₂ := by
          rw [show (X₂ ↘ Spec (.of T)) = e.hom ≫ (XT ↘ Spec (.of T)) from rfl, hsq₂]
          exact fun _ _ ↦ rfl
        refine (congrArg _ ((Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).trans ((hw _
          (le_top.trans_eq (Scheme.Hom.preimage_top _).symm)).trans
          (Scheme.Hom.comp_appLE _ _ _ _
            (le_top.trans_eq (Scheme.Hom.preimage_top _).symm))))).trans ?_
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap S T))).symm).trans
          (Category.assoc _ _ _))
      exact ConcreteCategory.congr_hom heq a
    have hbase_e (r : T) :
        (e.hom.appLE ⊤ ⊤ e.hom.preimage_top.ge)
          ((XT.baseRingToStructurePresheaf T).app (op ⊤) r) =
        (X₂.baseRingToStructurePresheaf T).app (op ⊤) r := by
      have heq : (XT.baseRingToStructurePresheaf T).app (op ⊤) ≫
            e.hom.appLE ⊤ ⊤ e.hom.preimage_top.ge =
          (X₂.baseRingToStructurePresheaf T).app (op ⊤) := by
        rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE T XT,
          Scheme.baseRingToStructurePresheaf_app_eq_appLE T X₂, Category.assoc]
        exact congrArg _ (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _)
      exact ConcreteCategory.congr_hom heq r
    dsimp only [s₁]
    rw [hsk_eq, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change φ.hom.app ⊤ (g₂.pullbackSectionsLE M₁ ⊤ ⊤ g₂.preimage_top.ge
        (((X₁.baseRingToStructurePresheaf S).app (op ⊤) (c j)) •
          g₁.pullbackSectionsLE M ⊤ ⊤ g₁.preimage_top.ge (s j))) =
      e.hom.pullbackSectionsLE ((Scheme.Modules.pullback gT).obj M) ⊤ ⊤
        e.hom.preimage_top.ge
        (((XT.baseRingToStructurePresheaf T).app (op ⊤) (algebraMap S T (c j))) •
          gT.pullbackSectionsLE M ⊤ ⊤ gT.preimage_top.ge (s j))
    rw [map_smulₛₗ, Scheme.Modules.Hom.app_smul, map_smulₛₗ,
      hbase_g₂ (c j), hbase_e (algebraMap S T (c j)), hsec j]
  have h1 := Scheme.Modules.nonvanishingLocus_pullbackSectionsLE g₂ M₁ ⊤ ⊤ g₂.preimage_top.ge s₁
  rw [top_inf_eq] at h1
  have h2 := Scheme.Modules.nonvanishingLocus_hom_app φ
    (g₂.pullbackSectionsLE M₁ ⊤ ⊤ g₂.preimage_top.ge s₁)
  rw [hpull_eq, Scheme.Modules.nonvanishingLocus_pullbackSectionsLE, hsk,
    Scheme.Hom.preimage_top, top_inf_eq] at h2
  exact h1.symm.trans h2.symm

private theorem exists_nonvanishingLocus_eq_top_of_pullback_mk_eq_one {X Y : Scheme.{u}}
    (f : Y ⟶ X) (M : InvertibleSheaf X)
    (h : LineBundleClass.pullback f (LineBundleClass.mk M) = 1) :
    ∃ s : Γ((Scheme.Modules.pullback f).obj M.obj, ⊤),
      ((Scheme.Modules.pullback f).obj M.obj).nonvanishingLocus s = ⊤ := by
  rw [LineBundleClass.pullback_mk,
    LineBundleClass.mk_eq_one_iff_exists_nonvanishingLocus_eq_top] at h
  have haux : ∀ (N : Y.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y N],
      N = ((InvertibleSheaf.pullback f).obj M).obj →
      ∃ s : Γ(N, ⊤), N.nonvanishingLocus s = ⊤ := by
    rintro N _ rfl; exact h
  exact haux _ (InvertibleSheaf.pullback_obj_obj f M).symm

private lemma pullback_eq_one_of_comp_eq {X Y Z W : Scheme.{u}} (g₁ : Y ⟶ X) (g₂ : Z ⟶ Y)
    (g₃ : W ⟶ X) (e : Z ≅ W) (hcomp : g₂ ≫ g₁ = e.hom ≫ g₃) (a : LineBundleClass X)
    (h : LineBundleClass.pullback g₂ (LineBundleClass.pullback g₁ a) = 1) :
    LineBundleClass.pullback g₃ a = 1 := by
  rw [LineBundleClass.pullback_comp, hcomp, ← LineBundleClass.pullback_comp] at h
  have h2 := congrArg (LineBundleClass.pullback e.inv) h
  simpa only [LineBundleClass.pullback_comp, ← Category.assoc, e.inv_hom_id,
    Category.id_comp, LineBundleClass.pullback_one] using h2

private theorem pullback_mk_eq_one_of_nonvanishingLocus_eq_top {X Y : Scheme.{u}} (f : Y ⟶ X)
    (M : InvertibleSheaf X) (s : Γ(M.obj, ⊤)) (hs : f ⁻¹ᵁ M.obj.nonvanishingLocus s = ⊤) :
    LineBundleClass.pullback f (LineBundleClass.mk M) = 1 := by
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff_exists_nonvanishingLocus_eq_top]
  exact ⟨f.pullbackSectionsLE M.obj ⊤ ⊤ f.preimage_top.ge s, by
    rw [InvertibleSheaf.nonvanishingLocus_pullbackSectionsLE, top_inf_eq]; exact hs⟩

/-- Spreading out triviality of a line bundle on `Proj I.quotientGrading`: if a line bundle over a
finitely generated `ℤ`-subalgebra `A ⊆ k` becomes trivial after base change to `k`, it already
becomes trivial after base change to some finitely generated subalgebra `A' ⊇ A` inside `k`. -/
theorem exists_trivial_lineBundle_subalgebra (A : Subalgebra ℤ k) (hA : A.FG) {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A))
    (M : InvertibleSheaf (Proj I.quotientGrading))
    (hMk : LineBundleClass.pullback (projQuotientBaseChange A k I) (LineBundleClass.mk M) = 1) :
    ∃ (A' : Subalgebra ℤ k) (_ : Algebra A A') (_ : IsScalarTower ℤ A A')
      (_ : IsScalarTower A A' k),
      A'.FG ∧
        LineBundleClass.pullback (projQuotientBaseChange A A' I) (LineBundleClass.mk M) = 1 := by
  let XA := Proj I.quotientGrading
  have _ : IsProper (XA ↘ Spec (.of A)) := by
    have h1 : IsClosedImmersion (projQuotientGradingι I) := inferInstance
    have h2 : IsProper (projectiveSpace A n ↘ Spec (.of A)) := inferInstance
    have h3 : projQuotientGradingι I ≫ (projectiveSpace A n ↘ Spec (.of A)) = XA ↘ Spec (.of A) :=
      comp_over (projQuotientGradingι I) (Spec (.of A))
    rw [← h3]
    infer_instance
  have _ : CompactSpace XA := by
    have : QuasiCompact (XA ↘ Spec (.of A)) := inferInstance
    exact (quasiCompact_iff_compactSpace _).mp this
  have _ : QuasiSeparatedSpace XA := by
    have : IsSeparated (XA ↘ Spec (.of A)) := inferInstance
    have : QuasiSeparated (XA ↘ Spec (.of A)) := inferInstance
    exact (quasiSeparated_iff_quasiSeparatedSpace _).mp this
  obtain ⟨sk, hsk⟩ :=
    exists_nonvanishingLocus_eq_top_of_pullback_mk_eq_one (projQuotientBaseChange A k I) M hMk
  obtain ⟨A₁, _, _, _, m, c, s, hfg₁, hsk_eq⟩ :=
    exists_subalgebra_lift_baseChange_section A hA (isPullback_projQuotientBaseChange A k I)
      M.obj sk
  let I₁ := homogeneousIdealBaseChange A A₁ I
  let X₁ := Proj I₁.quotientGrading
  let g₁ : X₁ ⟶ XA := projQuotientBaseChange A A₁ I
  let M₁ : InvertibleSheaf X₁ :=
    ⟨(Scheme.Modules.pullback g₁).obj M.obj,
      InvertibleSheaf.pullback_obj_obj g₁ M ▸ ((InvertibleSheaf.pullback g₁).obj M).property⟩
  let _ : Module A₁ Γ(M₁.obj, ⊤) :=
    Module.compHom _ ((X₁.baseRingToStructurePresheaf A₁).app (op ⊤)).hom
  let s₁ : Γ(M₁.obj, ⊤) :=
    ∑ j : Fin m, c j • g₁.pullbackSectionsLE M.obj ⊤ ⊤ g₁.preimage_top.ge (s j)
  let U₁ : X₁.Opens := M₁.obj.nonvanishingLocus s₁
  have hU₁k : projQuotientBaseChange A₁ k I₁ ⁻¹ᵁ U₁ = ⊤ :=
    preimage_nonvanishingLocus_sum_eq_top (S := A₁) (T := k)
      g₁ (projQuotientBaseChange A₁ k I₁) (projQuotientBaseChange A k I)
      (eqToIso (congrArg (fun J : HomogeneousIdeal _ ↦ Proj J.quotientGrading)
        (homogeneousIdealBaseChange_comp (R := A) (S := A₁) (T := k) I)))
      (projQuotientBaseChange_comp (R := A) (S := A₁) (T := k) I)
      ((isPullback_projQuotientBaseChange A₁ k I₁).w.trans (by
        rw [← eqToIso_over_projQuotient
          (homogeneousIdealBaseChange_comp (R := A) (S := A₁) (T := k) I)]))
      M.obj c s sk hsk hsk_eq
  obtain ⟨A₂, _, _, _, hfg₂, hU₁A₂⟩ := exists_preimage_open_eq_top_of_field A₁ hfg₁ I₁ U₁ hU₁k
  have hAA₁ : A ≤ A₁ := fun a ha ↦ by
    have h1 : ((algebraMap A A₁ ⟨a, ha⟩ : A₁) : k) = a := subalgebra_coe_algebraMap ⟨a, ha⟩
    exact h1 ▸ (algebraMap A A₁ ⟨a, ha⟩).2
  have hA₁A₂ : A₁ ≤ A₂ := fun a ha ↦ by
    have h1 : ((algebraMap A₁ A₂ ⟨a, ha⟩ : A₂) : k) = a := subalgebra_coe_algebraMap ⟨a, ha⟩
    exact h1 ▸ (algebraMap A₁ A₂ ⟨a, ha⟩).2
  have hAA₂ : A ≤ A₂ := hAA₁.trans hA₁A₂
  let _ : Algebra A A₂ := (Subalgebra.inclusion hAA₂).toRingHom.toAlgebra
  have _ : IsScalarTower A A₁ A₂ := IsScalarTower.of_algebraMap_eq fun a ↦ Subtype.ext <| by
    change (a : k) = ((algebraMap A₁ A₂ (algebraMap A A₁ a) : A₂) : k)
    rw [subalgebra_coe_algebraMap, subalgebra_coe_algebraMap]
  have _ : IsScalarTower ℤ A A₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower A A₂ k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine ⟨A₂, inferInstance, inferInstance, inferInstance, hfg₂, ?_⟩
  let g₁₂ := projQuotientBaseChange A₁ A₂ I₁
  have hM₂_triv : LineBundleClass.pullback g₁₂ (LineBundleClass.mk M₁) = 1 :=
    pullback_mk_eq_one_of_nonvanishingLocus_eq_top g₁₂ M₁ s₁ hU₁A₂
  have hM₁_eq : M₁ = (InvertibleSheaf.pullback g₁).obj M :=
    ObjectProperty.FullSubcategory.ext (InvertibleSheaf.pullback_obj_obj g₁ M).symm
  have hM₂_triv' : LineBundleClass.pullback g₁₂
      (LineBundleClass.pullback g₁ (LineBundleClass.mk M)) = 1 := by
    rw [LineBundleClass.pullback_mk, ← hM₁_eq]; exact hM₂_triv
  exact pullback_eq_one_of_comp_eq g₁ g₁₂ (projQuotientBaseChange A A₂ I)
    (eqToIso (congrArg (fun J : HomogeneousIdeal _ ↦ Proj J.quotientGrading)
      (homogeneousIdealBaseChange_comp (R := A) (S := A₁) (T := A₂) I)))
    (projQuotientBaseChange_comp (R := A) (S := A₁) (T := A₂) I) (LineBundleClass.mk M) hM₂_triv'

private theorem exists_homogeneous_fg_of_homogeneousIdeal {N : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)) :
    ∃ (G : Finset (MvPolynomial (Fin (N + 1)) k)),
      (∀ g ∈ G, ∃ d : ℕ, g.IsHomogeneous d) ∧ Ideal.span (G : Set _) = I.toIdeal := by
  classical
  obtain ⟨S, hS⟩ := Ideal.fg_of_isNoetherianRing I.toIdeal
  let compSet (g : MvPolynomial (Fin (N + 1)) k) : Finset (MvPolynomial (Fin (N + 1)) k) :=
    (Finset.range (g.totalDegree + 1)).image fun d ↦ MvPolynomial.homogeneousComponent d g
  let G := S.biUnion compSet
  refine ⟨G, fun g hg ↦ ?_, le_antisymm ?_ ?_⟩
  · obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp hg
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨d, MvPolynomial.homogeneousComponent_isHomogeneous d s⟩
  · rw [Ideal.span_le]
    intro g hg
    obtain ⟨s, hsS, hgs⟩ := Finset.mem_biUnion.mp hg
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hgs
    have hsI : s ∈ I.toIdeal := by rw [← hS]; exact Ideal.subset_span hsS
    exact (MvPolynomial.mem_iff_homogeneousComponent_mem I.isHomogeneous s).mp hsI d
  · rw [← hS, Ideal.span_le]
    intro s hsS
    have hsum := (MvPolynomial.sum_homogeneousComponent s).symm
    rw [hsum]
    refine Submodule.sum_mem _ fun d hd ↦ Ideal.subset_span ?_
    exact Finset.mem_biUnion.mpr ⟨s, hsS, Finset.mem_image_of_mem _ hd⟩

private theorem lift_homogeneous_poly {N : ℕ} (A : Subalgebra ℤ k)
    (g : MvPolynomial (Fin (N + 1)) k) {d : ℕ} (hg : g.IsHomogeneous d)
    (hcoeff : ∀ m ∈ g.support, g.coeff m ∈ A) :
    ∃ g₀ : MvPolynomial (Fin (N + 1)) A,
      g₀.IsHomogeneous d ∧ MvPolynomial.map (algebraMap A k) g₀ = g := by
  classical
  let g₀ : MvPolynomial (Fin (N + 1)) A :=
    ∑ m ∈ g.support.attach, MvPolynomial.monomial m.1 ⟨g.coeff m.1, hcoeff m.1 m.2⟩
  refine ⟨g₀, ?_, ?_⟩
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m _ ↦ ?_
    have hdeg := hg (MvPolynomial.mem_support_iff.mp m.2)
    intro x hx
    rw [MvPolynomial.coeff_monomial] at hx
    split_ifs at hx with hxm
    · subst hxm; exact hdeg
    · exact absurd rfl hx
  · simp only [g₀, map_sum, MvPolynomial.map_monomial]
    change ∑ m ∈ g.support.attach, MvPolynomial.monomial m.1 (g.coeff m.1) = g
    rw [Finset.sum_attach g.support (fun m ↦ MvPolynomial.monomial m (g.coeff m))]
    exact g.as_sum.symm

private theorem exists_initial_homogeneousIdeal_lift {n₁ n₂ : ℕ}
    (Ik : HomogeneousIdeal
      (MvPolynomial.homogeneousSubmodule (Fin (n₁ * n₂ + n₁ + n₂ + 1)) k))
    (hsegre_mem : ∀ u₁ u₂ v₁ v₂, segreMinor k n₁ n₂ u₁ u₂ v₁ v₂ ∈ Ik) :
    ∃ (A₀ : Subalgebra ℤ k) (_ : A₀.FG)
      (IA₀ : HomogeneousIdeal
        (MvPolynomial.homogeneousSubmodule (Fin (n₁ * n₂ + n₁ + n₂ + 1)) A₀)),
      homogeneousIdealBaseChange A₀ k IA₀ = Ik ∧
        ∀ u₁ u₂ v₁ v₂, segreMinor A₀ n₁ n₂ u₁ u₂ v₁ v₂ ∈ IA₀ := by
  classical
  let N := n₁ * n₂ + n₁ + n₂
  obtain ⟨G, hG_hom, hG_span⟩ := exists_homogeneous_fg_of_homogeneousIdeal Ik
  let coeffs : Finset k := G.biUnion fun g ↦ g.support.image g.coeff
  obtain ⟨A₀, _, _, _, hA₀_fg, hcoeffs⟩ :=
    exists_adjoin_finset (⊥ : Subalgebra ℤ k) Subalgebra.fg_bot coeffs
  have hlift : ∀ g : {x // x ∈ G}, ∃ g₀ : MvPolynomial (Fin (N + 1)) A₀,
      (∃ d : ℕ, g₀.IsHomogeneous d) ∧ MvPolynomial.map (algebraMap A₀ k) g₀ = g.1 := fun g ↦ by
    obtain ⟨d, hd⟩ := hG_hom g.1 g.2
    obtain ⟨g₀, hg₀d, hg₀map⟩ := lift_homogeneous_poly A₀ g.1 hd fun m hm ↦
      hcoeffs _ (Finset.mem_biUnion.mpr ⟨g.1, g.2, Finset.mem_image_of_mem _ hm⟩)
    exact ⟨g₀, ⟨d, hg₀d⟩, hg₀map⟩
  choose liftG hliftG_hom hliftG_map using hlift
  let genSet : Set (MvPolynomial (Fin (N + 1)) A₀) :=
    Set.range liftG ∪
      {segreMinor A₀ n₁ n₂ u₁ u₂ v₁ v₂ |
        (u₁ : Fin (n₁ + 1)) (u₂ : Fin (n₁ + 1)) (v₁ : Fin (n₂ + 1)) (v₂ : Fin (n₂ + 1))}
  have hgen_hom : (Ideal.span genSet).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A₀) := by
    refine Ideal.homogeneous_span _ _ fun p hp ↦ ?_
    rcases hp with ⟨g, rfl⟩ | ⟨u₁, u₂, v₁, v₂, rfl⟩
    · obtain ⟨d, hd⟩ := hliftG_hom g
      exact ⟨d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr hd⟩
    · exact ⟨2, (MvPolynomial.mem_homogeneousSubmodule 2 _).mpr
        (isHomogeneous_segreMinor A₀ n₁ n₂ u₁ u₂ v₁ v₂)⟩
  obtain ⟨IA₀, hIA₀_toIdeal⟩ :
      ∃ J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A₀),
        J.toIdeal = Ideal.span genSet :=
    ⟨⟨Ideal.span genSet, hgen_hom⟩, rfl⟩
  have hIA₀_bc : homogeneousIdealBaseChange A₀ k IA₀ = Ik := by
    apply HomogeneousIdeal.ext
    rw [toIdeal_homogeneousIdealBaseChange, hIA₀_toIdeal, Ideal.map_span]
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨p, hp, rfl⟩
      rcases hp with ⟨g, rfl⟩ | ⟨u₁, u₂, v₁, v₂, rfl⟩
      · rw [hliftG_map g, ← hG_span]
        exact Ideal.subset_span g.2
      · rw [map_segreMinor]
        exact hsegre_mem u₁ u₂ v₁ v₂
    · rw [← hG_span, Ideal.span_le]
      intro g hg
      refine Ideal.subset_span ⟨liftG ⟨g, hg⟩, Or.inl ⟨⟨g, hg⟩, rfl⟩, hliftG_map ⟨g, hg⟩⟩
  have hIA₀_segre : ∀ u₁ u₂ v₁ v₂, segreMinor A₀ n₁ n₂ u₁ u₂ v₁ v₂ ∈ IA₀ := fun u₁ u₂ v₁ v₂ ↦ by
    change segreMinor A₀ n₁ n₂ u₁ u₂ v₁ v₂ ∈ IA₀.toIdeal
    rw [hIA₀_toIdeal]
    exact Ideal.subset_span (Or.inr ⟨u₁, u₂, v₁, v₂, rfl⟩)
  exact ⟨A₀, hA₀_fg, IA₀, hIA₀_bc, hIA₀_segre⟩

private theorem isVeryAmple_npow_of_segreSpread {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] {n₁ n₂ : ℕ}
    (IR : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n₁ * n₂ + n₁ + n₂ + 1)) R))
    (hIR_segre : ∀ u₁ u₂ v₁ v₂, segreMinor R n₁ n₂ u₁ u₂ v₁ v₂ ∈ IR)
    (fR : Proj IR.quotientGrading ⟶
      pullback (projectiveSpace R n₁ ↘ Spec (.of R)) (projectiveSpace R n₂ ↘ Spec (.of R)))
    (hfR_fac : fR ≫ segreEmbedding R n₁ n₂ = projQuotientGradingι IR)
    (e₀ : ℕ)
    (hMS :
      let pr₁R := fR ≫ pullback.fst (projectiveSpace R n₁ ↘ Spec (.of R))
        (projectiveSpace R n₂ ↘ Spec (.of R))
      let pr₂R := fR ≫ pullback.snd (projectiveSpace R n₁ ↘ Spec (.of R))
        (projectiveSpace R n₂ ↘ Spec (.of R))
      let L₁R := (InvertibleSheaf.pullback pr₁R).obj (projectiveSpaceTwistingOne R n₁)
      let L₂R := (InvertibleSheaf.pullback pr₂R).obj (projectiveSpaceTwistingOne R n₂)
      let LR := L₂R.tensorProduct L₁R.dual
      LineBundleClass.pullback (projQuotientBaseChange R S IR)
        (LineBundleClass.mk ((LR.npow e₀).tensorProduct L₁R.dual)) = 1) :
    let pr₁R := fR ≫ pullback.fst (projectiveSpace R n₁ ↘ Spec (.of R))
      (projectiveSpace R n₂ ↘ Spec (.of R))
    let pr₂R := fR ≫ pullback.snd (projectiveSpace R n₁ ↘ Spec (.of R))
      (projectiveSpace R n₂ ↘ Spec (.of R))
    let L₁R := (InvertibleSheaf.pullback pr₁R).obj (projectiveSpaceTwistingOne R n₁)
    let L₂R := (InvertibleSheaf.pullback pr₂R).obj (projectiveSpaceTwistingOne R n₂)
    let LR := L₂R.tensorProduct L₁R.dual
    let LS := (InvertibleSheaf.pullback (projQuotientBaseChange R S IR)).obj LR
    (LS.npow (2 * e₀ + 1)).IsVeryAmple S := by
  let N := n₁ * n₂ + n₁ + n₂
  let p₁R := projectiveSpace R n₁ ↘ Spec (.of R)
  let p₂R := projectiveSpace R n₂ ↘ Spec (.of R)
  let pr₁R := fR ≫ pullback.fst p₁R p₂R
  let pr₂R := fR ≫ pullback.snd p₁R p₂R
  let L₁R := (InvertibleSheaf.pullback pr₁R).obj (projectiveSpaceTwistingOne R n₁)
  let L₂R := (InvertibleSheaf.pullback pr₂R).obj (projectiveSpaceTwistingOne R n₂)
  let LR := L₂R.tensorProduct L₁R.dual
  let IS := homogeneousIdealBaseChange R S IR
  let gS := projQuotientBaseChange R S IR
  let LS : InvertibleSheaf (Proj IS.quotientGrading) := (InvertibleSheaf.pullback gS).obj LR
  have hMeq : LineBundleClass.pullback gS (LineBundleClass.mk LR) ^ e₀ =
      LineBundleClass.pullback gS (LineBundleClass.mk L₁R) := by
    dsimp only at hMS
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mul,
      InvertibleSheaf.mk_npow, lineBundleClass_pullback_pow, ← LineBundleClass.inv_mk,
      LineBundleClass.pullback_inv, mul_inv_eq_one] at hMS
    exact hMS
  have hL₂_eq : LineBundleClass.pullback gS (LineBundleClass.mk L₂R) =
      LineBundleClass.pullback gS (LineBundleClass.mk LR) ^ (e₀ + 1) := by
    have h1 : LineBundleClass.pullback gS (LineBundleClass.mk LR) =
        LineBundleClass.pullback gS (LineBundleClass.mk L₂R) *
          (LineBundleClass.pullback gS (LineBundleClass.mk L₁R))⁻¹ := by
      dsimp only [LR]
      rw [LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mul,
        ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv]
    rw [pow_succ', hMeq, h1, inv_mul_cancel_right]
  have hIS_segre : ∀ u₁ u₂ v₁ v₂, segreMinor S n₁ n₂ u₁ u₂ v₁ v₂ ∈ IS := fun u₁ u₂ v₁ v₂ ↦ by
    change segreMinor S n₁ n₂ u₁ u₂ v₁ v₂ ∈ IS.toIdeal
    rw [toIdeal_homogeneousIdealBaseChange, ← map_segreMinor (algebraMap R S)]
    exact Ideal.mem_map_of_mem _ (hIR_segre u₁ u₂ v₁ v₂)
  obtain ⟨fS, hfS_fac, _, _⟩ := exists_segreFactor_of_segreMinor_mem IS hIS_segre
  have hbc_fS := segreFactor_baseChange IR fR hfR_fac fS hfS_fac
  have hpr₁S : gS ≫ pr₁R =
      (fS ≫ pullback.fst (projectiveSpace S n₁ ↘ Spec (.of S))
        (projectiveSpace S n₂ ↘ Spec (.of S))) ≫ projectiveSpaceBaseChange R S n₁ := by
    dsimp only [pr₁R, gS]
    rw [← Category.assoc, hbc_fS, Category.assoc, pullback.lift_fst, Category.assoc]
  have hpr₂S : gS ≫ pr₂R =
      (fS ≫ pullback.snd (projectiveSpace S n₁ ↘ Spec (.of S))
        (projectiveSpace S n₂ ↘ Spec (.of S))) ≫ projectiveSpaceBaseChange R S n₂ := by
    dsimp only [pr₂R, gS]
    rw [← Category.assoc, hbc_fS, Category.assoc, pullback.lift_snd, Category.assoc]
  have h1 : LineBundleClass.pullback gS (LineBundleClass.mk L₁R) =
      LineBundleClass.pullback (fS ≫ pullback.fst (projectiveSpace S n₁ ↘ Spec (.of S))
        (projectiveSpace S n₂ ↘ Spec (.of S)))
        (LineBundleClass.mk (projectiveSpaceTwistingOne S n₁)) := by
    change LineBundleClass.pullback gS
        (LineBundleClass.mk ((InvertibleSheaf.pullback pr₁R).obj
          (projectiveSpaceTwistingOne R n₁))) = _
    rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, hpr₁S,
      ← LineBundleClass.pullback_comp, pullback_projectiveSpaceBaseChange_twistingOne]
  have h2 : LineBundleClass.pullback gS (LineBundleClass.mk L₂R) =
      LineBundleClass.pullback (fS ≫ pullback.snd (projectiveSpace S n₁ ↘ Spec (.of S))
        (projectiveSpace S n₂ ↘ Spec (.of S)))
        (LineBundleClass.mk (projectiveSpaceTwistingOne S n₂)) := by
    change LineBundleClass.pullback gS
        (LineBundleClass.mk ((InvertibleSheaf.pullback pr₂R).obj
          (projectiveSpaceTwistingOne R n₂))) = _
    rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, hpr₂S,
      ← LineBundleClass.pullback_comp, pullback_projectiveSpaceBaseChange_twistingOne]
  have hLS_pow : LineBundleClass.mk (LS.npow (2 * e₀ + 1)) =
      LineBundleClass.pullback (projQuotientGradingι IS)
        (LineBundleClass.mk (projectiveSpaceTwistingOne S N)) := by
    have h2e : 2 * e₀ + 1 = e₀ + (e₀ + 1) := by omega
    rw [InvertibleSheaf.mk_npow, h2e, pow_add]
    dsimp only [LS]
    rw [← LineBundleClass.pullback_mk, hMeq, ← hL₂_eq, h1, h2,
      ← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_comp,
      ← LineBundleClass.pullback_mul, ← pullback_segreEmbedding_twistingOne,
      LineBundleClass.pullback_comp, hfS_fac]
  rw [← LineBundleClass.isVeryAmple_mk_iff, hLS_pow]
  exact ⟨N, projQuotientGradingι IS, inferInstance, inferInstance, rfl⟩

private theorem exists_segreClosedImmersion_ideal (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [X.IsProjectiveOver k] (L : InvertibleSheaf X) (hL : L.IsAmple) :
    ∃ (e₀ n₁ n₂ : ℕ)
      (i₁ : X ⟶ projectiveSpace k n₁) (i₂ : X ⟶ projectiveSpace k n₂)
      (_ : i₁.IsOver (Spec (.of k))) (_ : i₂.IsOver (Spec (.of k)))
      (Ik : HomogeneousIdeal
        (MvPolynomial.homogeneousSubmodule (Fin (n₁ * n₂ + n₁ + n₂ + 1)) k))
      (ek : Proj Ik.quotientGrading ≅ X)
      (_ : (L.npow e₀).obj ≅
        ((InvertibleSheaf.pullback i₁).obj (projectiveSpaceTwistingOne k n₁)).obj)
      (_ : (L.npow (e₀ + 1)).obj ≅
        ((InvertibleSheaf.pullback i₂).obj (projectiveSpaceTwistingOne k n₂)).obj),
      ek.hom ≫ pullback.lift i₁ i₂ (by
        rw [comp_over i₁ (Spec (.of k)), comp_over i₂ (Spec (.of k))]) ≫
        segreEmbedding k n₁ n₂ = projQuotientGradingι Ik ∧
      ek.hom.IsOver (Spec (.of k)) ∧
      ∀ u₁ u₂ v₁ v₂, segreMinor k n₁ n₂ u₁ u₂ v₁ v₂ ∈ Ik := by
  classical
  have _ : IsProper (X ↘ Spec (.of k)) := Scheme.IsProjectiveOver.isProper k
  have _ : LocallyOfFiniteType (X ↘ Spec (.of k)) := inferInstance
  obtain ⟨e₀, he₀, hpow⟩ := hL.exists_forall_ge_npow_isVeryAmple k
  obtain ⟨n₁, i₁, _, _, ⟨hiso₁⟩⟩ :=
    (InvertibleSheaf.isVeryAmple_iff_exists_isClosedImmersion k).mp (hpow e₀ le_rfl)
  obtain ⟨n₂, i₂, _, _, ⟨hiso₂⟩⟩ :=
    (InvertibleSheaf.isVeryAmple_iff_exists_isClosedImmersion k).mp (hpow (e₀ + 1) (by omega))
  let p₁k := projectiveSpace k n₁ ↘ Spec (.of k)
  let p₂k := projectiveSpace k n₂ ↘ Spec (.of k)
  let i₁₂ : X ⟶ pullback p₁k p₂k := pullback.lift i₁ i₂ (by
    rw [comp_over i₁ (Spec (.of k)), comp_over i₂ (Spec (.of k))])
  have hi₁₂_cl : IsClosedImmersion i₁₂ := by
    have h1 : IsClosedImmersion (i₁₂ ≫ pullback.fst p₁k p₂k) := by
      rw [pullback.lift_fst]; infer_instance
    have _ : IsProper p₂k := inferInstance
    have _ : IsSeparated p₂k := inferInstance
    have _ : IsSeparated (pullback.fst p₁k p₂k) := inferInstance
    exact IsClosedImmersion.of_comp i₁₂ (pullback.fst p₁k p₂k)
  let N := n₁ * n₂ + n₁ + n₂
  let ι : X ⟶ projectiveSpace k N := i₁₂ ≫ segreEmbedding k n₁ n₂
  have _ : IsClosedImmersion ι := inferInstance
  have _ : ι.IsOver (Spec (.of k)) := ⟨by
    dsimp only [ι]
    rw [Category.assoc, segreEmbedding_over k n₁ n₂]
    change i₁₂ ≫ (pullback.snd p₁k p₂k ≫ p₂k) = X ↘ Spec (.of k)
    rw [← Category.assoc, pullback.lift_snd, comp_over i₂ (Spec (.of k))]⟩
  obtain ⟨Ik, ek, hek_fac, hek_over, hIk_sat⟩ :=
    exists_homogeneousIdeal_iso_of_isClosedImmersion ι
  have hsegre_mem : ∀ u₁ u₂ v₁ v₂, segreMinor k n₁ n₂ u₁ u₂ v₁ v₂ ∈ Ik := fun u₁ u₂ v₁ v₂ ↦ by
    rw [hIk_sat 2 _ (isHomogeneous_segreMinor k n₁ n₂ u₁ u₂ v₁ v₂)]
    intro r
    have hker_le : (segreEmbedding k n₁ n₂).ker ≤ ι.ker :=
      i₁₂.le_ker_comp (segreEmbedding k n₁ n₂)
    have hmem : TauCeti.dehomogenize r (segreMinor k n₁ n₂ u₁ u₂ v₁ v₂) ∈
        ((segreEmbedding k n₁ n₂).ker.ideal
          ⟨projectiveSpaceBasicOpen k N r, isAffineOpen_projectiveSpaceBasicOpen k N r⟩).comap
          (projectiveSpaceChartCommRingIso k N r).hom.hom := by
      rw [segreEmbedding_ker_comap_chartIso]
      exact Ideal.subset_span ⟨u₁, u₂, v₁, v₂, rfl⟩
    exact Ideal.comap_mono (hker_le _) hmem
  exact ⟨e₀, n₁, n₂, i₁, i₂, inferInstance, inferInstance, Ik, ek, hiso₁, hiso₂, hek_fac, hek_over,
    hsegre_mem⟩

private lemma pullback_twistingOne_pow_eq {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y Z : Scheme.{u}} {n : ℕ} (g : Y ⟶ X) (pr : X ⟶ projectiveSpace R n) (e : Y ⟶ Z)
    (i : Z ⟶ projectiveSpace S n) (hsq : g ≫ pr = (e ≫ i) ≫ projectiveSpaceBaseChange R S n)
    (L : InvertibleSheaf Z) (d : ℕ)
    (hiso : (L.npow d).obj ≅
      ((InvertibleSheaf.pullback i).obj (projectiveSpaceTwistingOne S n)).obj) :
    LineBundleClass.pullback g
        (LineBundleClass.mk ((InvertibleSheaf.pullback pr).obj (projectiveSpaceTwistingOne R n))) =
      LineBundleClass.pullback e (LineBundleClass.mk L) ^ d := by
  rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, hsq,
    ← LineBundleClass.pullback_comp, pullback_projectiveSpaceBaseChange_twistingOne,
    ← LineBundleClass.pullback_comp, ← lineBundleClass_pullback_pow]
  congr 1
  rw [← InvertibleSheaf.mk_npow, LineBundleClass.pullback_mk]
  exact LineBundleClass.mk_eq_mk_iff.mpr ⟨hiso.symm⟩

private lemma pullback_tensor_dual_eq {X Y : Scheme.{u}} (f : Y ⟶ X)
    (L₁ L₂ : InvertibleSheaf X) (e₀ : ℕ) {a : LineBundleClass Y}
    (hL₁ : LineBundleClass.pullback f (LineBundleClass.mk L₁) = a ^ e₀)
    (hL₂ : LineBundleClass.pullback f (LineBundleClass.mk L₂) = a ^ (e₀ + 1)) :
    LineBundleClass.pullback f (LineBundleClass.mk (L₂.tensorProduct L₁.dual)) = a := by
  rw [LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mul,
    ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv, hL₁, hL₂,
    pow_succ', mul_inv_cancel_right]

private lemma pullback_npow_mul_dual_eq_one {X Y : Scheme.{u}} (f : Y ⟶ X)
    (LA L₁ : InvertibleSheaf X) (e₀ : ℕ) {a : LineBundleClass Y}
    (hLA : LineBundleClass.pullback f (LineBundleClass.mk LA) = a)
    (hL₁ : LineBundleClass.pullback f (LineBundleClass.mk L₁) = a ^ e₀) :
    LineBundleClass.pullback f (LineBundleClass.mk ((LA.npow e₀).tensorProduct L₁.dual)) = 1 := by
  rw [LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mul,
    InvertibleSheaf.mk_npow, lineBundleClass_pullback_pow, hLA,
    ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv, hL₁, mul_inv_cancel]

private lemma pullback_comp_trans_eq {X₀ X₁ Y₀ Y₁ Z : Scheme.{u}} (gA : X₁ ⟶ X₀) (g₁k : Y₁ ⟶ X₁)
    (g₀k : Y₀ ⟶ X₀) (e_comp : Y₁ ≅ Y₀) (e₀k : Y₀ ≅ Z)
    (hcomp : g₁k ≫ gA = e_comp.hom ≫ g₀k) (LA₀ : InvertibleSheaf X₀) (L : InvertibleSheaf Z)
    (hLA₀ : LineBundleClass.pullback g₀k (LineBundleClass.mk LA₀) =
      LineBundleClass.pullback e₀k.hom (LineBundleClass.mk L)) :
    LineBundleClass.pullback g₁k (LineBundleClass.mk ((InvertibleSheaf.pullback gA).obj LA₀)) =
      LineBundleClass.pullback (e_comp ≪≫ e₀k).hom (LineBundleClass.mk L) := by
  rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, hcomp,
    ← LineBundleClass.pullback_comp, hLA₀, LineBundleClass.pullback_comp]
  rfl

private theorem exists_initial_segreSpread (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [X.IsProjectiveOver k] (L : InvertibleSheaf X) (hL : L.IsAmple) :
    ∃ (A₀ : Subalgebra ℤ k) (_ : A₀.FG) (e₀ n₁ n₂ : ℕ)
      (IA₀ : HomogeneousIdeal
        (MvPolynomial.homogeneousSubmodule (Fin (n₁ * n₂ + n₁ + n₂ + 1)) A₀))
      (_ : ∀ u₁ u₂ v₁ v₂, segreMinor A₀ n₁ n₂ u₁ u₂ v₁ v₂ ∈ IA₀)
      (fA₀ : Proj IA₀.quotientGrading ⟶
        pullback (projectiveSpace A₀ n₁ ↘ Spec (.of A₀))
          (projectiveSpace A₀ n₂ ↘ Spec (.of A₀)))
      (_ : fA₀ ≫ segreEmbedding A₀ n₁ n₂ = projQuotientGradingι IA₀)
      (e₀k : Proj (homogeneousIdealBaseChange A₀ k IA₀).quotientGrading ≅ X),
      let pr₁A₀ := fA₀ ≫ pullback.fst (projectiveSpace A₀ n₁ ↘ Spec (.of A₀))
        (projectiveSpace A₀ n₂ ↘ Spec (.of A₀))
      let pr₂A₀ := fA₀ ≫ pullback.snd (projectiveSpace A₀ n₁ ↘ Spec (.of A₀))
        (projectiveSpace A₀ n₂ ↘ Spec (.of A₀))
      let L₁A₀ := (InvertibleSheaf.pullback pr₁A₀).obj (projectiveSpaceTwistingOne A₀ n₁)
      let L₂A₀ := (InvertibleSheaf.pullback pr₂A₀).obj (projectiveSpaceTwistingOne A₀ n₂)
      let LA₀ := L₂A₀.tensorProduct L₁A₀.dual
      e₀k.hom.IsOver (Spec (.of k)) ∧
      LineBundleClass.pullback (projQuotientBaseChange A₀ k IA₀) (LineBundleClass.mk LA₀) =
        LineBundleClass.pullback e₀k.hom (LineBundleClass.mk L) ∧
      LineBundleClass.pullback (projQuotientBaseChange A₀ k IA₀)
        (LineBundleClass.mk ((LA₀.npow e₀).tensorProduct L₁A₀.dual)) = 1 := by
  classical
  obtain ⟨e₀, n₁, n₂, i₁, i₂, _, _, Ik, ek, hiso₁, hiso₂, hek_fac, hek_over, hsegre_mem⟩ :=
    exists_segreClosedImmersion_ideal (k := k) X L hL
  let p₁k := projectiveSpace k n₁ ↘ Spec (.of k)
  let p₂k := projectiveSpace k n₂ ↘ Spec (.of k)
  let i₁₂ : X ⟶ pullback p₁k p₂k := pullback.lift i₁ i₂ (by
    rw [comp_over i₁ (Spec (.of k)), comp_over i₂ (Spec (.of k))])
  let ι : X ⟶ projectiveSpace k (n₁ * n₂ + n₁ + n₂) := i₁₂ ≫ segreEmbedding k n₁ n₂
  obtain ⟨A₀, hA₀_fg, IA₀, hIA₀_bc, hIA₀_segre⟩ :=
    exists_initial_homogeneousIdeal_lift Ik hsegre_mem
  obtain ⟨fA₀, hfA₀_fac, _, _⟩ := exists_segreFactor_of_segreMinor_mem IA₀ hIA₀_segre
  let pr₁A₀ := fA₀ ≫ pullback.fst (projectiveSpace A₀ n₁ ↘ Spec (.of A₀))
    (projectiveSpace A₀ n₂ ↘ Spec (.of A₀))
  let pr₂A₀ := fA₀ ≫ pullback.snd (projectiveSpace A₀ n₁ ↘ Spec (.of A₀))
    (projectiveSpace A₀ n₂ ↘ Spec (.of A₀))
  let L₁A₀ := (InvertibleSheaf.pullback pr₁A₀).obj (projectiveSpaceTwistingOne A₀ n₁)
  let L₂A₀ := (InvertibleSheaf.pullback pr₂A₀).obj (projectiveSpaceTwistingOne A₀ n₂)
  let LA₀ : InvertibleSheaf (Proj IA₀.quotientGrading) := L₂A₀.tensorProduct L₁A₀.dual
  let eIk : Proj (homogeneousIdealBaseChange A₀ k IA₀).quotientGrading ≅ Proj Ik.quotientGrading :=
    eqToIso (congrArg (fun J : HomogeneousIdeal _ ↦ Proj J.quotientGrading) hIA₀_bc)
  let e₀k : Proj (homogeneousIdealBaseChange A₀ k IA₀).quotientGrading ≅ X := eIk ≪≫ ek
  have he₀k_over : e₀k.hom.IsOver (Spec (.of k)) := ⟨by
    change (eIk.hom ≫ ek.hom) ≫ (X ↘ Spec (.of k)) = _
    rw [Category.assoc, comp_over ek.hom (Spec (.of k)), eqToIso_over_projQuotient hIA₀_bc]⟩
  have he₀k_fac : e₀k.hom ≫ ι = projQuotientGradingι (homogeneousIdealBaseChange A₀ k IA₀) := by
    change (eIk.hom ≫ ek.hom) ≫ ι = _
    rw [Category.assoc, hek_fac, eqToIso_projQuotientGradingι hIA₀_bc]
  have hbc_fA₀ : projQuotientBaseChange A₀ k IA₀ ≫ fA₀ =
      (e₀k.hom ≫ i₁₂) ≫ pullback.lift
        (pullback.fst p₁k p₂k ≫ projectiveSpaceBaseChange A₀ k n₁)
        (pullback.snd p₁k p₂k ≫ projectiveSpaceBaseChange A₀ k n₂) (by
          rw [Category.assoc, (isPullback_projectiveSpaceBaseChange A₀ k n₁).w,
            Category.assoc, (isPullback_projectiveSpaceBaseChange A₀ k n₂).w,
            pullback.condition_assoc]) :=
    segreFactor_baseChange IA₀ fA₀ hfA₀_fac (e₀k.hom ≫ i₁₂)
      (by rw [Category.assoc]; exact he₀k_fac)
  have hbc_pr₁ : projQuotientBaseChange A₀ k IA₀ ≫ pr₁A₀ =
      (e₀k.hom ≫ i₁) ≫ projectiveSpaceBaseChange A₀ k n₁ := by
    dsimp only [pr₁A₀]
    rw [← Category.assoc, hbc_fA₀, Category.assoc, pullback.lift_fst, ← Category.assoc,
      Category.assoc e₀k.hom, pullback.lift_fst]
  have hbc_pr₂ : projQuotientBaseChange A₀ k IA₀ ≫ pr₂A₀ =
      (e₀k.hom ≫ i₂) ≫ projectiveSpaceBaseChange A₀ k n₂ := by
    dsimp only [pr₂A₀]
    rw [← Category.assoc, hbc_fA₀, Category.assoc, pullback.lift_snd, ← Category.assoc,
      Category.assoc e₀k.hom, pullback.lift_snd]
  have hL₁_bc : LineBundleClass.pullback (projQuotientBaseChange A₀ k IA₀)
      (LineBundleClass.mk L₁A₀) =
      LineBundleClass.pullback e₀k.hom (LineBundleClass.mk L) ^ e₀ :=
    pullback_twistingOne_pow_eq (projQuotientBaseChange A₀ k IA₀) pr₁A₀ e₀k.hom i₁
      hbc_pr₁ L e₀ hiso₁
  have hL₂_bc : LineBundleClass.pullback (projQuotientBaseChange A₀ k IA₀)
      (LineBundleClass.mk L₂A₀) =
      LineBundleClass.pullback e₀k.hom (LineBundleClass.mk L) ^ (e₀ + 1) :=
    pullback_twistingOne_pow_eq (projQuotientBaseChange A₀ k IA₀) pr₂A₀ e₀k.hom i₂
      hbc_pr₂ L (e₀ + 1) hiso₂
  have hLA₀_bc : LineBundleClass.pullback (projQuotientBaseChange A₀ k IA₀)
      (LineBundleClass.mk LA₀) =
      LineBundleClass.pullback e₀k.hom (LineBundleClass.mk L) :=
    pullback_tensor_dual_eq (projQuotientBaseChange A₀ k IA₀) L₁A₀ L₂A₀ e₀ hL₁_bc hL₂_bc
  have hMA₀_k : LineBundleClass.pullback (projQuotientBaseChange A₀ k IA₀)
      (LineBundleClass.mk ((LA₀.npow e₀).tensorProduct L₁A₀.dual)) = 1 :=
    pullback_npow_mul_dual_eq_one (projQuotientBaseChange A₀ k IA₀) LA₀ L₁A₀ e₀ hLA₀_bc hL₁_bc
  exact ⟨A₀, hA₀_fg, e₀, n₁, n₂, IA₀, hIA₀_segre, fA₀, hfA₀_fac, e₀k, he₀k_over, hLA₀_bc, hMA₀_k⟩

/-- Spreading out a projective scheme `X` over a field `k` together with an ample invertible sheaf
`L`: produces a finitely generated `ℤ`-subalgebra `A ⊆ k`, a homogeneous ideal `I` over `A`, an
invertible sheaf `L_A` on `Proj I.quotientGrading`, a positive integer `m ≥ 1` with
`(L_A.npow m).IsVeryAmple A`, and a `k`-scheme isomorphism `e : Proj I_k.quotientGrading ≅ X`
matching `L_A` with `L` in `Pic`. -/
theorem exists_projectiveLineBundleSpread (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [X.IsProjectiveOver k] (L : InvertibleSheaf X) (hL : L.IsAmple) :
    ∃ (A : Subalgebra ℤ k) (_ : A.FG) (N : ℕ)
      (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
      (LA : InvertibleSheaf (Proj I.quotientGrading)) (m : ℕ) (_ : 1 ≤ m)
      (_ : (LA.npow m).IsVeryAmple A)
      (e : Proj (homogeneousIdealBaseChange A k I).quotientGrading ≅ X),
      e.hom.IsOver (Spec (.of k)) ∧
        LineBundleClass.pullback (projQuotientBaseChange A k I) (LineBundleClass.mk LA) =
          LineBundleClass.pullback e.hom (LineBundleClass.mk L) := by
  obtain ⟨A₀, hA₀_fg, e₀, n₁, n₂, IA₀, hIA₀_segre, fA₀, hfA₀_fac, e₀k, he₀k_over,
      hLA₀_bc, hMA₀_k⟩ := exists_initial_segreSpread (k := k) X L hL
  let pr₁A₀ := fA₀ ≫ pullback.fst (projectiveSpace A₀ n₁ ↘ Spec (.of A₀))
    (projectiveSpace A₀ n₂ ↘ Spec (.of A₀))
  let pr₂A₀ := fA₀ ≫ pullback.snd (projectiveSpace A₀ n₁ ↘ Spec (.of A₀))
    (projectiveSpace A₀ n₂ ↘ Spec (.of A₀))
  let L₁A₀ := (InvertibleSheaf.pullback pr₁A₀).obj (projectiveSpaceTwistingOne A₀ n₁)
  let L₂A₀ := (InvertibleSheaf.pullback pr₂A₀).obj (projectiveSpaceTwistingOne A₀ n₂)
  let LA₀ : InvertibleSheaf (Proj IA₀.quotientGrading) := L₂A₀.tensorProduct L₁A₀.dual
  obtain ⟨A, _, _, _, hA_fg, hMA⟩ :=
    exists_trivial_lineBundle_subalgebra A₀ hA₀_fg IA₀ ((LA₀.npow e₀).tensorProduct L₁A₀.dual)
      hMA₀_k
  let IA := homogeneousIdealBaseChange A₀ A IA₀
  let gA := projQuotientBaseChange A₀ A IA₀
  let LA : InvertibleSheaf (Proj IA.quotientGrading) := (InvertibleSheaf.pullback gA).obj LA₀
  have hLA_va : (LA.npow (2 * e₀ + 1)).IsVeryAmple A :=
    isVeryAmple_npow_of_segreSpread IA₀ hIA₀_segre fA₀ hfA₀_fac e₀ hMA
  let e_comp : Proj (homogeneousIdealBaseChange A k IA).quotientGrading ≅
      Proj (homogeneousIdealBaseChange A₀ k IA₀).quotientGrading :=
    eqToIso (congrArg (fun J : HomogeneousIdeal _ ↦ Proj J.quotientGrading)
      (homogeneousIdealBaseChange_comp (R := A₀) (S := A) (T := k) IA₀))
  let e_final : Proj (homogeneousIdealBaseChange A k IA).quotientGrading ≅ X := e_comp ≪≫ e₀k
  have he_over : e_final.hom.IsOver (Spec (.of k)) := ⟨by
    change (e_comp.hom ≫ e₀k.hom) ≫ (X ↘ Spec (.of k)) = _
    rw [Category.assoc, comp_over e₀k.hom (Spec (.of k)),
      eqToIso_over_projQuotient (homogeneousIdealBaseChange_comp (R := A₀) (S := A) (T := k) IA₀)]⟩
  exact ⟨A, hA_fg, n₁ * n₂ + n₁ + n₂, IA, LA, 2 * e₀ + 1, by omega, hLA_va, e_final, he_over,
    pullback_comp_trans_eq gA (projQuotientBaseChange A k IA) (projQuotientBaseChange A₀ k IA₀)
      e_comp e₀k (projQuotientBaseChange_comp (R := A₀) (S := A) (T := k) IA₀) LA₀ L hLA₀_bc⟩

end SpreadingOpenAndLineBundles

end AlgebraicGeometry
