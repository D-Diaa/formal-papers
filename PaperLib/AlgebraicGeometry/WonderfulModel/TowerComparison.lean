module

public import PaperLib.AlgebraicGeometry.WonderfulModel.ProjCharts

import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-!
# Flat Base-Change Tower Comparison and Radial Homotopy Equivalence

This module proves that for `0 < n` and every truncation level `k : ℕ`, the complex analytification
`(wonderfulCoordModel ℂ n k).Analytification ℂ` of the affine De Concini–Procesi coordinate
wonderful model is homotopy equivalent to `(permutohedralBlowup ℂ n k).Analytification ℂ`:

1. **Flatness of radial projection (`originBlowupToProj`, `flat_originBlowupToProj`)**: constructs
   `originBlowupToProj R m : originBlowup R m ⟶ projectiveSpace R m` over `Spec (.of R)` and proves
   that it is flat by identifying it on standard charts with univariate polynomial extension.
2. **Fiber-product tower comparison and complex homotopy equivalence (`wonderfulStagePullbackIso`,
   `wonderfulCoordModel_homotopyEquiv_of_pos`)**: identifies `(wonderfulStage K (m + 1) (r + 1))`
   with `pullback (originBlowupToProj K m) (permutohedralStage K m r).toProj` over any field `K`,
   and deduces a fiberwise radial homotopy equivalence over `ℂ` for all `0 < n` and `k : ℕ`.

## Main declarations

* `AlgebraicGeometry.originBlowupToProj`, `AlgebraicGeometry.flat_originBlowupToProj`
* `AlgebraicGeometry.wonderfulStagePullbackIso`
* `AlgebraicGeometry.wonderfulCoordModel_homotopyEquiv_of_pos`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open HomogeneousLocalization TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

/-! ### 1. Flatness of `originBlowupToProj` and stage-1 ideal sheaf comparison -/

section OriginBlowupFlatProj

/-- Radial projection morphism `originBlowup R m ⟶ projectiveSpace R m`
(`\label{thm:wond-tower-homotopy-equiv}`) over `Spec (.of R)`. -/
@[no_expose]
noncomputable def originBlowupToProj (R : Type u) [CommRing R] (m : ℕ) :
    originBlowup R m ⟶ projectiveSpace R m :=
  originBlowupToProjSpace R m ≫ (mvProjIsoProjectiveSpace R m).hom

instance instIsOverOriginBlowupToProj (R : Type u) [CommRing R] (m : ℕ) :
    Scheme.Hom.IsOver (originBlowupToProj R m) (Spec (.of R)) where
  comp_over := by
    rw [originBlowupToProj, Category.assoc, mvProjIsoProjectiveSpace_hom_over,
      originBlowupToProjSpace_toSpecCoeff]
    rfl

private noncomputable def affineSetOneRingHom (R : Type u) [CommRing R] (m : ℕ)
    (i : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) R →+* MvPolynomial (Fin (m + 1)) R :=
  (MvPolynomial.aeval fun k ↦
    if k = i then (1 : MvPolynomial (Fin (m + 1)) R) else MvPolynomial.X k).toRingHom

private lemma affineSetOneRingHom_X_self (R : Type u) [CommRing R] (m : ℕ) (i : Fin (m + 1)) :
    affineSetOneRingHom R m i (MvPolynomial.X i) = 1 := by
  simp [affineSetOneRingHom]

private noncomputable def chartToMvAwayRingHom (R : Type u) [CommRing R] (m : ℕ)
    (i : Fin (m + 1)) :
    Away (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R) (MvPolynomial.X i) →+*
      MvPolynomial (Fin (m + 1)) R :=
  Away.lift (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)
    (affineSetOneRingHom R m i) (affineSetOneRingHom_X_self R m i ▸ isUnit_one)

private lemma chartToMvAwayRingHom_mk (R : Type u) [CommRing R] (m : ℕ) (i : Fin (m + 1))
    {d : ℕ} {p : MvPolynomial (Fin (m + 1)) R}
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R (d • 1)) :
    chartToMvAwayRingHom R m i
        (Away.mk _ (X_mem_homogeneousSubmodule_one R (Fin (m + 1)) i) d p hp) =
      affineSetOneRingHom R m i p := by
  have hu : (affineSetOneRingHom_X_self R m i ▸ isUnit_one :
      IsUnit (affineSetOneRingHom R m i (MvPolynomial.X i))).unit = 1 :=
    Units.ext (affineSetOneRingHom_X_self R m i)
  rw [chartToMvAwayRingHom, Away.lift_mk, hu, one_pow, inv_one, Units.val_one, mul_one]

private lemma awayι_comp_projMap_congr' {R' : CommRingCat.{u}}
    {A B σ τ : Type u} [CommRing A] [CommRing B]
    [SetLike σ A] [SetLike τ B] [AddSubgroupClass σ A] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ) (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    {s : A} (hs : s ∈ 𝒜 1) {t : B} (ht : t ∈ ℬ 1) (hst : f s = t)
    (g : CommRingCat.of (Away ℬ t) ⟶ R') :
    Spec.map g ≫ Proj.awayι ℬ t ht Nat.one_pos ≫ Proj.map f hf =
      Spec.map (CommRingCat.ofHom (Away.map f s) ≫
        eqToHom (congrArg (fun x ↦ CommRingCat.of (Away ℬ x)) hst) ≫ g) ≫
        Proj.awayι 𝒜 s hs Nat.one_pos := by
  subst hst
  simp only [eqToHom_refl, Category.id_comp, Spec.map_comp, Category.assoc]
  rw [Proj.awayι_comp_map f hf Nat.one_pos s hs]

private lemma comp_eqToHom_away_apply_one' {A B σ τ : Type u} [CommRing A] [CommRing B]
    [SetLike σ A] [SetLike τ B] [AddSubgroupClass σ A] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ) {s : A} (hs : s ∈ 𝒜 1) {t : B} (ht : t ∈ ℬ 1) (hst : f s = t)
    {R' : CommRingCat.{u}} (g : CommRingCat.of (Away ℬ t) ⟶ R')
    {d : ℕ} {p : A} (hp : p ∈ 𝒜 (d • 1)) :
    (CommRingCat.ofHom (Away.map f s) ≫
        eqToHom (congrArg (fun x ↦ CommRingCat.of (Away ℬ x)) hst) ≫ g).hom
        (Away.mk 𝒜 hs d p hp) =
      g.hom (Away.mk ℬ ht d (f p) (Graded.map_mem f hp)) := by
  subst hst
  rw [eqToHom_refl, Category.id_comp, CommRingCat.hom_comp, RingHom.comp_apply,
    CommRingCat.hom_ofHom, Away.map_mk]

private lemma originBlowupChartι_comp_originBlowupToProjSpace' (R : Type u) [CommRing R] (m : ℕ)
    (i : Fin (m + 1)) :
    originBlowupChartι R m i ≫ originBlowupToProjSpace R m =
      Spec.map (CommRingCat.ofHom (chartToMvAwayRingHom R m i)) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R) (MvPolynomial.X i)
          (X_mem_homogeneousSubmodule_one R (Fin (m + 1)) i) Nat.one_pos := by
  set A := MvPolynomial (Fin (m + 1)) R
  let S := Localization.Away (MvPolynomial.X (R := R) i)
  have ha : MvPolynomial.X (R := R) i ∈ originIdeal R m := X_mem_originIdeal R m i
  have hXdeg : originBlowupRadialHom R m (MvPolynomial.X i) = reesAlgebra.monomialDegreeOne ha :=
    originBlowupRadialHom_X R m i
  let g : CommRingCat.of (Away (reesAlgebra.grade (originIdeal R m))
      (reesAlgebra.monomialDegreeOne ha)) ⟶ CommRingCat.of A :=
    CommRingCat.ofHom (reesAlgebra.awayEquivAffineBlowup S ha).toRingEquiv.toRingHom ≫
      CommRingCat.ofHom (originBlowupChartAlgEquiv R m i).symm.toRingEquiv.toRingHom
  have hfac : originBlowupChartι R m i ≫ originBlowupToProjSpace R m =
      Spec.map g ≫ Proj.awayι (reesAlgebra.grade (originIdeal R m))
        (reesAlgebra.monomialDegreeOne ha) (reesAlgebra.monomialDegreeOne_mem_grade ha)
        Nat.one_pos ≫ Proj.map (originBlowupRadialHom R m)
        (irrelevant_le_map_originBlowupRadialHom R m) := by
    rw [originBlowupChartι_def, affineBlowupι_def, originBlowupToProjSpace_def,
      originBlowupChartIso_hom]
    dsimp only [g, S]
    rw [Spec.map_comp, Category.assoc]
    rfl
  rw [hfac, awayι_comp_projMap_congr' (originBlowupRadialHom R m)
    (irrelevant_le_map_originBlowupRadialHom R m)
    (X_mem_homogeneousSubmodule_one R (Fin (m + 1)) i)
    (reesAlgebra.monomialDegreeOne_mem_grade ha) hXdeg g]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  obtain ⟨d, p, hp, rfl⟩ :=
    Away.mk_surjective _ (X_mem_homogeneousSubmodule_one R (Fin (m + 1)) i) z
  rw [comp_eqToHom_away_apply_one' (originBlowupRadialHom R m)
    (X_mem_homogeneousSubmodule_one R (Fin (m + 1)) i)
    (reesAlgebra.monomialDegreeOne_mem_grade ha) hXdeg g hp, CommRingCat.hom_ofHom,
    chartToMvAwayRingHom_mk]
  change (originBlowupChartAlgEquiv R m i).symm (reesAlgebra.awayEquivAffineBlowup S ha
      (Away.mk (reesAlgebra.grade (originIdeal R m)) (reesAlgebra.monomialDegreeOne_mem_grade ha) d
        (originBlowupRadialHom R m p) (Graded.map_mem _ hp))) = affineSetOneRingHom R m i p
  apply (originBlowupChartAlgEquiv R m i).injective
  rw [AlgEquiv.apply_symm_apply]
  apply Subtype.ext
  have hunit : IsUnit (algebraMap A S (MvPolynomial.X i) ^ d) :=
    (IsLocalization.Away.algebraMap_isUnit (S := S) (MvPolynomial.X i)).pow d
  apply hunit.mul_left_cancel
  have hp_deg : p.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d p).mp
    (by simpa only [smul_eq_mul, mul_one] using hp)
  have hLHS : algebraMap A S (MvPolynomial.X i) ^ d *
      ((reesAlgebra.awayEquivAffineBlowup S ha
        (Away.mk (reesAlgebra.grade (originIdeal R m))
          (reesAlgebra.monomialDegreeOne_mem_grade ha) d
          (originBlowupRadialHom R m p) (Graded.map_mem _ hp))) : S) =
      algebraMap A S p := by
    rw [reesAlgebra.algebraMap_pow_mul_awayEquivAffineBlowup_mk S ha,
      coe_originBlowupRadialHom_of_isHomogeneous R m hp_deg, Polynomial.coeff_monomial_same]
  let v : Fin (m + 1) → S := fun k ↦
    if k = i then (1 : S)
    else TauCeti.Localization.divBy (MvPolynomial.X (R := R) k) (MvPolynomial.X (R := R) i)
  let φ : A →ₐ[R] S :=
    (((originIdeal R m).affineBlowup (MvPolynomial.X (R := R) i) S).val.restrictScalars R).comp
      (originBlowupChartAlgEquiv R m i).toAlgHom
  have hφ_comp : φ.comp (MvPolynomial.aeval fun k ↦
      if k = i then (1 : A) else MvPolynomial.X k) = MvPolynomial.aeval v := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    split_ifs with hki
    · subst hki
      simp [v]
    · rw [AlgHom.comp_apply, AlgHom.coe_restrictScalars']
      change ((originBlowupChartAlgEquiv R m i (MvPolynomial.X k)) : S) = _
      rw [originBlowupChartAlgEquiv_apply_X_of_ne R m hki]
      simp [v, hki]
  have hφ_eq : ((originBlowupChartAlgEquiv R m i (affineSetOneRingHom R m i p)) : S) =
      MvPolynomial.aeval v p :=
    AlgHom.congr_fun hφ_comp p
  have hv_smul : algebraMap A S (MvPolynomial.X i) • v =
      fun k ↦ algebraMap A S (MvPolynomial.X k) := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, v]
    split_ifs with hki
    · subst hki
      rw [mul_one]
    · exact TauCeti.Localization.algebraMap_mul_divBy _ _
  have hRHS : algebraMap A S (MvPolynomial.X i) ^ d * MvPolynomial.aeval v p =
      algebraMap A S p := by
    rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map,
      ← (hp_deg.map (algebraMap R S)).eval_smul, hv_smul, MvPolynomial.eval_map,
      ← MvPolynomial.aeval_def]
    exact AlgHom.congr_fun
      (MvPolynomial.algHom_ext fun k ↦ MvPolynomial.aeval_X _ k :
        MvPolynomial.aeval (fun k ↦ algebraMap A S (MvPolynomial.X k)) =
          IsScalarTower.toAlgHom R A S) p
  rw [hLHS, hφ_eq, hRHS]

private lemma originBlowupChartι_comp_originBlowupToProj (R : Type u) [CommRing R] (m : ℕ)
    (i : Fin (m + 1)) :
    originBlowupChartι R m i ≫ originBlowupToProj R m =
      Spec.map (CommRingCat.ofHom (MvPolynomial.rename i.succAbove).toRingHom) ≫
        projStandardChart R m i := by
  rw [originBlowupToProj, ← Category.assoc, originBlowupChartι_comp_originBlowupToProjSpace',
    Category.assoc, chartToMvAwayRingHom,
    specMap_awayLift_comp_mvProjIsoProjectiveSpace m i (affineSetOneRingHom R m i)
      (affineSetOneRingHom_X_self R m i)]
  congr 2
  apply CommRingCat.hom_ext
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_
  · simp [affineSetOneRingHom]
  · simp [affineSetOneRingHom, i.succAbove_ne j]

private noncomputable def optionFinEquiv {m : ℕ} (i : Fin (m + 1)) :
    Option (Fin m) ≃ Fin (m + 1) where
  toFun o := Option.elim o i i.succAbove
  invFun k := if h : k = i then none else some (Fin.exists_succAbove_eq h).choose
  left_inv o := by
    cases o with
    | none => simp
    | some j =>
      have hne : i.succAbove j ≠ i := i.succAbove_ne j
      simp only [Option.elim_some, hne, ↓reduceDIte, Option.some.injEq]
      exact i.succAbove_right_injective (Fin.exists_succAbove_eq hne).choose_spec
  right_inv k := by
    by_cases h : k = i
    · subst h
      simp
    · simp only [h, ↓reduceDIte, Option.elim_some]
      exact (Fin.exists_succAbove_eq h).choose_spec

private lemma flat_mvPolynomial_rename_succAbove (R : Type u) [CommRing R] (m : ℕ)
    (i : Fin (m + 1)) :
    ((MvPolynomial.rename i.succAbove :
      MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin (m + 1)) R).toRingHom).Flat := by
  let A := MvPolynomial (Fin m) R
  let e : Polynomial A ≃ₐ[R] MvPolynomial (Fin (m + 1)) R :=
    (MvPolynomial.optionEquivLeft R (Fin m)).symm.trans
      (MvPolynomial.renameEquiv R (optionFinEquiv i))
  have hcomp : e.toRingHom.comp (Polynomial.C : A →+* Polynomial A) =
      (MvPolynomial.rename i.succAbove).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_
    · change MvPolynomial.rename (optionFinEquiv i)
        ((MvPolynomial.optionEquivLeft R (Fin m)).symm (Polynomial.C (MvPolynomial.C r))) =
        MvPolynomial.rename i.succAbove (MvPolynomial.C r)
      rw [MvPolynomial.optionEquivLeft_symm_C_C, MvPolynomial.rename_C, MvPolynomial.rename_C]
    · change MvPolynomial.rename (optionFinEquiv i)
        ((MvPolynomial.optionEquivLeft R (Fin m)).symm (Polynomial.C (MvPolynomial.X j))) =
        MvPolynomial.rename i.succAbove (MvPolynomial.X j)
      rw [MvPolynomial.optionEquivLeft_symm_C_X, MvPolynomial.rename_X, MvPolynomial.rename_X]
      rfl
  have hC : (Polynomial.C : A →+* Polynomial A).Flat := by
    have hfree : Module.Flat A (Polynomial A) := Module.Flat.of_free
    rwa [← Polynomial.algebraMap_eq, RingHom.flat_algebraMap_iff]
  rw [← hcomp]
  exact RingHom.Flat.comp hC (RingHom.Flat.of_bijective e.bijective)

/-- **Flatness of `originBlowupToProj`** (`\label{thm:wond-tower-homotopy-equiv}`): for every
commutative ring `R` and integer `m : ℕ`, the radial projection
`originBlowupToProj R m : originBlowup R m ⟶ projectiveSpace R m` is flat. -/
@[instance]
theorem flat_originBlowupToProj (R : Type u) [CommRing R] (m : ℕ) :
    Flat (originBlowupToProj R m) := by
  refine Flat.of_stalkMap _ fun x ↦ ?_
  have hx : x ∈ (⊤ : (originBlowup R m).Opens) := trivial
  rw [← iSup_opensRange_originBlowupChartι R m, Opens.mem_iSup] at hx
  obtain ⟨i, y, rfl⟩ := hx
  have hchart_flat : Flat (originBlowupChartι R m i ≫ originBlowupToProj R m) := by
    rw [originBlowupChartι_comp_originBlowupToProj]
    have hspec : Flat (Spec.map (CommRingCat.ofHom
        (MvPolynomial.rename (R := R) i.succAbove).toRingHom)) :=
      Flat.SpecMap_iff.mpr (flat_mvPolynomial_rename_succAbove R m i)
    exact Flat.comp _ _
  have hstalk := Flat.stalkMap (originBlowupChartι R m i ≫ originBlowupToProj R m) y
  have hcomp_stalk : ((originBlowupChartι R m i ≫ originBlowupToProj R m).stalkMap y).hom =
      ((originBlowupChartι R m i).stalkMap y).hom.comp
        ((originBlowupToProj R m).stalkMap (originBlowupChartι R m i y)).hom := by
    rw [Scheme.Hom.stalkMap_comp]
    rfl
  rw [hcomp_stalk] at hstalk
  have hbij : Function.Bijective ((originBlowupChartι R m i).stalkMap y).hom :=
    ConcreteCategory.bijective_of_isIso ((originBlowupChartι R m i).stalkMap y)
  let eStalk := RingEquiv.ofBijective ((originBlowupChartι R m i).stalkMap y).hom hbij
  have hcancel : eStalk.symm.toRingHom.comp
      (eStalk.toRingHom.comp ((originBlowupToProj R m).stalkMap (originBlowupChartι R m i y)).hom) =
      ((originBlowupToProj R m).stalkMap (originBlowupChartι R m i y)).hom :=
    RingHom.ext fun z ↦ eStalk.symm_apply_apply _
  rw [← hcancel]
  exact RingHom.Flat.comp hstalk (RingHom.Flat.of_bijective eStalk.symm.bijective)

private lemma colon_span_X_affineCoordSubspaceIdeal {R : Type u} [CommRing R] {m : ℕ}
    {I : Finset (Fin (m + 1))} {i : Fin (m + 1)} (hi : i ∉ I) :
    (affineCoordSubspaceIdeal R I).colon
        (Ideal.span {MvPolynomial.X (R := R) i} : Set (MvPolynomial (Fin (m + 1)) R)) =
      affineCoordSubspaceIdeal R I := by
  refine le_antisymm (fun p hp ↦ ?_)
    (fun p hp ↦ Submodule.mem_colon.mpr fun q _ ↦ Ideal.mul_mem_right q _ hp)
  have hmul : p * MvPolynomial.X i ∈ affineCoordSubspaceIdeal R I :=
    Submodule.mem_colon.mp hp (MvPolynomial.X i) (Ideal.subset_span rfl)
  rw [mem_affineCoordSubspaceIdeal_iff] at hmul ⊢
  intro μ hμ
  classical
  have hμ' : Finsupp.single i 1 + μ ∈ (MvPolynomial.X i * p).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.X, MvPolynomial.coeff_monomial_mul, one_mul]
    exact MvPolynomial.mem_support_iff.mp hμ
  rw [mul_comm] at hmul
  obtain ⟨k, hkI, hne⟩ := hmul (Finsupp.single i 1 + μ) hμ'
  have hik : i ≠ k := fun h ↦ hi (h ▸ hkI)
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hik.symm, zero_add] at hne
  exact ⟨k, hkI, hne⟩

private noncomputable def wonderfulStageZeroIso (K : Type u) [CommRing K] (m : ℕ) :
    Spec (.of (MvPolynomial (Fin (m + 1)) K)) ≅ (wonderfulStage K (m + 1) 0).scheme :=
  Iso.refl _

private lemma comap_wonderfulStageZero_subspaceSheaf (K : Type u) [CommRing K] (m : ℕ)
    (I : Finset (Fin (m + 1))) :
    ((wonderfulStage K (m + 1) 0).subspaceSheaf I).comap (wonderfulStageZeroIso K m).hom =
      affineCoordSubspaceIdealSheaf K (m + 1) I :=
  Scheme.IdealSheafData.comap_id _

private lemma comap_wonderfulCenter_zero (K : Type u) [CommRing K] (m : ℕ) :
    (wonderfulCenter K (m + 1) 0 (wonderfulStage K (m + 1) 0)).comap
        (wonderfulStageZeroIso K m).hom =
      affineCoordSubspaceIdealSheaf K (m + 1) Finset.univ := by
  have hc : wonderfulCenter K (m + 1) 0 (wonderfulStage K (m + 1) 0) =
      (wonderfulStage K (m + 1) 0).subspaceSheaf Finset.univ := by
    rw [wonderfulCenter_of_lt K (Nat.succ_pos m)]
    have hfilt : (Finset.univ.filter fun J : Finset (Fin (m + 1)) ↦ J.card = (m + 1) - 0) =
        {Finset.univ} := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_zero, Finset.mem_singleton]
      exact ⟨fun h ↦ Finset.eq_univ_of_card J (h.trans (Fintype.card_fin (m + 1)).symm),
        fun h ↦ h ▸ Fintype.card_fin (m + 1)⟩
    rw [hfilt, Finset.inf_singleton]
  rw [hc]
  exact comap_wonderfulStageZero_subspaceSheaf K m Finset.univ

private noncomputable def originBlowupToStageZero (K : Type u) [CommRing K] (m : ℕ) :
    originBlowup K m ⟶ (wonderfulStage K (m + 1) 0).scheme :=
  originBlowupToAffineSpace K m ≫ (wonderfulStageZeroIso K m).hom

private lemma isBlowupAlong_originBlowupToStageZero (K : Type u) [CommRing K] (m : ℕ) :
    IsBlowupAlong (wonderfulCenter K (m + 1) 0 (wonderfulStage K (m + 1) 0))
      (originBlowupToStageZero K m) := by
  have hAff : IsBlowupAlong (affineCoordSubspaceIdealSheaf K (m + 1) Finset.univ)
      (originBlowupToAffineSpace K m) := by
    rw [affineCoordSubspaceIdealSheaf_univ, originBlowupToAffineSpace_def]
    exact instIsBlowupAlongToSpecCoeffReesAlgebra (originIdeal K m)
  refine IsBlowupAlong.of_iso_target
    (I₂ := affineCoordSubspaceIdealSheaf K (m + 1) Finset.univ)
    (π₁ := originBlowupToStageZero K m)
    (π₂ := originBlowupToAffineSpace K m) (wonderfulStageZeroIso K m).symm ?_ ?_
  · rw [originBlowupToStageZero, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [Iso.symm_hom, ← comap_wonderfulCenter_zero K m, ← Scheme.IdealSheafData.comap_comp,
      Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]

private noncomputable def originBlowupIsoStageOne (K : Type u) [CommRing K] (m : ℕ) :
    originBlowup K m ≅ (wonderfulStage K (m + 1) 1).scheme :=
  @IsBlowupAlong.isoBlowup _ _ _ (originBlowupToStageZero K m)
    (isBlowupAlong_originBlowupToStageZero K m)

private lemma originBlowupIsoStageOne_hom_comp (K : Type u) [CommRing K] (m : ℕ) :
    (originBlowupIsoStageOne K m).hom ≫
        (wonderfulCenter K (m + 1) 0 (wonderfulStage K (m + 1) 0)).blowupToBase =
      originBlowupToStageZero K m :=
  @IsBlowupAlong.isoBlowup_hom_blowupToBase _ _ _ (originBlowupToStageZero K m)
    (isBlowupAlong_originBlowupToStageZero K m)

private lemma originBlowupStageOne_subspaceSheaf_eq (K : Type u) [Field K] (m : ℕ)
    (I : Finset (Fin (m + 1))) :
    ((wonderfulStage K (m + 1) 1).subspaceSheaf I).comap (originBlowupIsoStageOne K m).hom =
      (projCoordSubspaceIdealSheaf K m I).comap (originBlowupToProj K m) := by
  let U : Fin (m + 1) → (originBlowup K m).affineOpens := fun i ↦
    ⟨(originBlowupChartι K m i).opensRange, isAffineOpen_opensRange (originBlowupChartι K m i)⟩
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top U
    (iSup_opensRange_originBlowupChartι K m) fun i ↦ ?_
  have hinj_iso (L₁ L₂ : (originBlowup K m).IdealSheafData)
      (h : L₁.comap (originBlowupChartι K m i) = L₂.comap (originBlowupChartι K m i)) :
      L₁.ideal (U i) = L₂.ideal (U i) := by
    have hAffU : IsAffine (U i).1.toScheme := (U i).2
    have hι : (U i).1.ι =
        (originBlowupChartι K m i).isoOpensRange.inv ≫ originBlowupChartι K m i :=
      (Iso.eq_inv_comp (originBlowupChartι K m i).isoOpensRange).mpr
        (originBlowupChartι K m i).isoOpensRange_hom_ι
    have h' : L₁.comap (U i).1.ι = L₂.comap (U i).1.ι := by
      rw [hι, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, h]
    rw [Scheme.IdealSheafData.comap_ι_eq_ofIdealTop,
      Scheme.IdealSheafData.comap_ι_eq_ofIdealTop] at h'
    have htop := congrArg (fun J : (U i).1.toScheme.IdealSheafData ↦
      J.ideal ⟨⊤, isAffineOpen_top (U i).1.toScheme⟩) h'
    simp only [Scheme.IdealSheafData.ofIdealTop_ideal, homOfLE_refl, op_id,
      (U i).1.toScheme.presheaf.map_id, CommRingCat.hom_id, Ideal.map_id] at htop
    have h'' := congrArg (Ideal.map (U i).1.topIso.hom.hom) htop
    simpa only [Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id,
      Ideal.map_id] using h''
  apply hinj_iso
  let C₀ := wonderfulCenter K (m + 1) 0 (wonderfulStage K (m + 1) 0)
  let eBlow : originBlowup K m ≅ C₀.blowup :=
    @IsBlowupAlong.isoBlowup _ _ C₀ (originBlowupToStageZero K m)
      (isBlowupAlong_originBlowupToStageZero K m)
  have heBlow_comp : eBlow.hom ≫ C₀.blowupToBase = originBlowupToStageZero K m :=
    @IsBlowupAlong.isoBlowup_hom_blowupToBase _ _ C₀ (originBlowupToStageZero K m)
      (isBlowupAlong_originBlowupToStageZero K m)
  let gChart : Spec (.of (MvPolynomial (Fin (m + 1)) K)) ⟶ C₀.blowup :=
    originBlowupChartι K m i ≫ eBlow.hom
  have hflat_chart : Flat gChart := by
    dsimp only [gChart]
    exact Flat.comp _ _
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
  change (((((wonderfulStage K (m + 1) 0).subspaceSheaf I).comap
        C₀.blowupToBase).saturation (C₀.comap C₀.blowupToBase)).comap gChart) =
    (projCoordSubspaceIdealSheaf K m I).comap (originBlowupChartι K m i ≫ originBlowupToProj K m)
  rw [@Scheme.IdealSheafData.comap_saturation_of_flat _ _ _ _
      C₀.isEffectiveCartier_comap_blowupToBase gChart hflat_chart,
    ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
  dsimp only [gChart]
  rw [Category.assoc, heBlow_comp, originBlowupToStageZero, ← Category.assoc,
    originBlowupChartι_toAffineSpace, originBlowupChartι_comp_originBlowupToProj]
  simp only [Scheme.IdealSheafData.comap_comp]
  rw [comap_wonderfulStageZero_subspaceSheaf, comap_wonderfulCenter_zero,
    comap_projCoordSubspaceIdealSheaf_projStandardChart,
    affineCoordSubspaceIdealSheaf_def, affineCoordSubspaceIdealSheaf_def,
    Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv,
    Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv,
    Scheme.IdealSheafData.ofIdealTop_saturation_map_ΓSpecIso_inv]
  let φSubst : MvPolynomial (Fin (m + 1)) K →+* MvPolynomial (Fin (m + 1)) K :=
    (MvPolynomial.aeval (R := K) fun k ↦
      if k = i then MvPolynomial.X i else MvPolynomial.X i * MvPolynomial.X k).toRingHom
  have hmap_univ : (affineCoordSubspaceIdeal K (Finset.univ : Finset (Fin (m + 1)))).map φSubst =
      Ideal.span {MvPolynomial.X i} := by
    refine le_antisymm ?_ ?_
    · rw [affineCoordSubspaceIdeal_def, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨k, -, rfl⟩, rfl⟩
      change φSubst (MvPolynomial.X k) ∈ Ideal.span {MvPolynomial.X i}
      simp only [φSubst, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
      split_ifs
      · exact Ideal.subset_span rfl
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · rw [Ideal.span_singleton_le_iff_mem]
      have hi_mem : φSubst (MvPolynomial.X i) ∈
          (affineCoordSubspaceIdeal K (Finset.univ : Finset (Fin (m + 1)))).map φSubst :=
        Ideal.mem_map_of_mem φSubst (X_mem_affineCoordSubspaceIdeal (Finset.mem_univ i))
      simpa [φSubst] using hi_mem
  change Scheme.IdealSheafData.ofIdealTop
      ((⨆ n : ℕ, ((affineCoordSubspaceIdeal K I).map φSubst).colon
        (((affineCoordSubspaceIdeal K Finset.univ).map φSubst ^ n : Ideal _) : Set _)).map _) =
    (if i ∈ I then ⊤ else affineCoordSubspaceIdealSheaf K m
      (Finset.univ.filter fun j : Fin m ↦ i.succAbove j ∈ I)).comap
      (Spec.map (CommRingCat.ofHom (MvPolynomial.rename i.succAbove).toRingHom))
  rw [hmap_univ]
  split_ifs with hi
  · have hmap_I : Ideal.span {MvPolynomial.X i} ≤ (affineCoordSubspaceIdeal K I).map φSubst := by
      rw [Ideal.span_singleton_le_iff_mem]
      have hmem : φSubst (MvPolynomial.X i) ∈ (affineCoordSubspaceIdeal K I).map φSubst :=
        Ideal.mem_map_of_mem φSubst (X_mem_affineCoordSubspaceIdeal hi)
      simpa [φSubst] using hmem
    have h1 : (⊤ : Ideal (MvPolynomial (Fin (m + 1)) K)) ≤
        ((affineCoordSubspaceIdeal K I).map φSubst).colon
          ((Ideal.span {MvPolynomial.X (R := K) i} ^ 1 : Ideal _) : Set _) := by
      rw [pow_one]
      intro p _
      exact Submodule.mem_colon.mpr fun q hq ↦ Ideal.mul_mem_left _ p (hmap_I hq)
    have htop_iSup : (⨆ n : ℕ, ((affineCoordSubspaceIdeal K I).map φSubst).colon
        ((Ideal.span {MvPolynomial.X (R := K) i} ^ n : Ideal _) : Set _)) = ⊤ :=
      eq_top_iff.mpr (h1.trans (le_iSup
        (fun n : ℕ ↦ ((affineCoordSubspaceIdeal K I).map φSubst).colon
          ((Ideal.span {MvPolynomial.X (R := K) i} ^ n : Ideal _) : Set _)) 1))
    rw [Scheme.IdealSheafData.comap_top, htop_iSup, Ideal.map_top]
    exact Scheme.IdealSheafData.ext_of_isAffine (by simp)
  · rw [affineCoordSubspaceIdealSheaf_def,
      Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv]
    congr 2
    have hmap_I : (affineCoordSubspaceIdeal K I).map φSubst =
        Ideal.span {MvPolynomial.X i} * affineCoordSubspaceIdeal K I := by
      refine le_antisymm ?_ ?_
      · rw [affineCoordSubspaceIdeal_def, Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨k, hkI, rfl⟩, rfl⟩
        have hki : k ≠ i := fun h ↦ hi (h ▸ hkI)
        change φSubst (MvPolynomial.X k) ∈ _
        simp only [φSubst, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
          hki, ↓reduceIte]
        exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (X_mem_affineCoordSubspaceIdeal hkI)
      · rw [Ideal.span_singleton_mul_le_iff]
        intro q hq
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb ↦ by
            rw [mul_add]
            exact Ideal.add_mem _ ha hb)
          (fun c a _ ha ↦ by
            rw [smul_eq_mul, mul_left_comm]
            exact Ideal.mul_mem_left _ c ha) hq
        rintro _ ⟨k, hkI, rfl⟩
        have hki : k ≠ i := fun h ↦ hi (h ▸ hkI)
        simpa [φSubst, hki] using Ideal.mem_map_of_mem φSubst (X_mem_affineCoordSubspaceIdeal hkI)
    have hmem_nzd : (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) K) ∈
        nonZeroDivisors (MvPolynomial (Fin (m + 1)) K) :=
      isRegular_iff_mem_nonZeroDivisors.mp isRegular_one.monomial
    have hreg : IsSMulRegular (MvPolynomial (Fin (m + 1)) K)
        (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) K) := fun a b hab ↦
      sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hmem_nzd).2 (a - b) (by
        rw [sub_mul]
        simpa [mul_comm] using sub_eq_zero.mpr hab))
    have hcolon_self (L : Ideal (MvPolynomial (Fin (m + 1)) K)) :
        (Ideal.span {MvPolynomial.X (R := K) i} * L).colon
          ((Ideal.span {MvPolynomial.X (R := K) i} : Ideal _) : Set _) = L := by
      refine le_antisymm (fun p hp ↦ ?_) (fun p hp ↦
        Submodule.mem_colon.mpr fun q hq ↦ by
          rw [smul_eq_mul, mul_comm p q]
          exact Ideal.mul_mem_mul hq hp)
      have hmul : MvPolynomial.X i * p ∈ Ideal.span {MvPolynomial.X i} * L := by
        have h1 := Submodule.mem_colon.mp hp (MvPolynomial.X i) (Ideal.subset_span rfl)
        rwa [smul_eq_mul, mul_comm p _] at h1
      obtain ⟨l, hl, hlp⟩ := Ideal.mem_span_singleton_mul.mp hmul
      exact hreg hlp ▸ hl
    have hpow_colon (n : ℕ) :
        (Ideal.span {MvPolynomial.X (R := K) i} * affineCoordSubspaceIdeal K I).colon
          ((Ideal.span {MvPolynomial.X (R := K) i} ^ n : Ideal _) : Set _) =
          if n = 0 then Ideal.span {MvPolynomial.X (R := K) i} * affineCoordSubspaceIdeal K I
          else affineCoordSubspaceIdeal K I := by
      induction n with
      | zero =>
        simp only [pow_zero, Ideal.one_eq_top, ↓reduceIte]
        ext p
        simp
      | succ n ih =>
        by_cases hn : n = 0
        · subst hn
          simp only [zero_add, pow_one, Nat.one_ne_zero, ↓reduceIte]
          exact hcolon_self _
        · have hstep : ∀ (A B C : Ideal (MvPolynomial (Fin (m + 1)) K)),
              A.colon ((B * C : Ideal _) : Set _) = (A.colon (B : Set _)).colon (C : Set _) := by
            intro A B C
            refine le_antisymm
              (fun p hp ↦ Submodule.mem_colon.mpr fun c hc ↦
                Submodule.mem_colon.mpr fun b hb ↦ ?_)
              (fun p hp ↦ Submodule.mem_colon.mpr fun x hx ↦ ?_)
            · have hbc : p • (b * c) ∈ A :=
                Submodule.mem_colon.mp hp (b * c) (Ideal.mul_mem_mul hb hc)
              have heq : (p • c) • b = p • (b * c) := by
                simp only [smul_eq_mul]
                ring
              exact heq ▸ hbc
            · have hle : B * C ≤ A.colon ({p} : Set _) :=
                Submodule.mul_le.mpr fun b hb c hc ↦ Submodule.mem_colon.mpr fun r hr ↦ by
                  have h1 : p • c ∈ A.colon (B : Set _) := Submodule.mem_colon.mp hp c hc
                  have h2 : (p • c) • b ∈ A := Submodule.mem_colon.mp h1 b hb
                  rw [Set.mem_singleton_iff.mp hr]
                  have heq : (b * c) • p = (p • c) • b := by
                    simp only [smul_eq_mul]
                    ring
                  exact heq ▸ h2
              have hx' : x • p ∈ A := Submodule.mem_colon.mp (hle hx) p rfl
              have heq : p • x = x • p := by
                simp only [smul_eq_mul]
                ring
              exact heq ▸ hx'
          rw [pow_succ, hstep, ih, ite_eq_right hn, colon_span_X_affineCoordSubspaceIdeal hi,
            ite_eq_right (Nat.succ_ne_zero n)]
    have hiSup : (⨆ n : ℕ, ((affineCoordSubspaceIdeal K I).map φSubst).colon
        ((Ideal.span {MvPolynomial.X (R := K) i} ^ n : Ideal _) : Set _)) =
        affineCoordSubspaceIdeal K I := by
      rw [hmap_I]
      refine le_antisymm (iSup_le fun n ↦ ?_) ?_
      · rw [hpow_colon n]
        split_ifs
        · exact Ideal.mul_le_right
        · exact le_rfl
      · have h1 := le_iSup
          (fun n : ℕ ↦
            (Ideal.span {MvPolynomial.X (R := K) i} * affineCoordSubspaceIdeal K I).colon
              ((Ideal.span {MvPolynomial.X (R := K) i} ^ n : Ideal _) : Set _)) 1
        rwa [hpow_colon 1, ite_eq_right Nat.one_ne_zero] at h1
    rw [hiSup, CommRingCat.hom_ofHom, affineCoordSubspaceIdeal_def, affineCoordSubspaceIdeal_def,
      Ideal.map_span]
    congr 1
    ext p
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hkI, rfl⟩
      have hki : k ≠ i := fun h ↦ hi (h ▸ hkI)
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
      exact ⟨MvPolynomial.X j, ⟨j, hkI, rfl⟩, MvPolynomial.rename_X i.succAbove j⟩
    · rintro ⟨_, ⟨j, hjI, rfl⟩, rfl⟩
      exact ⟨i.succAbove j, hjI, (MvPolynomial.rename_X i.succAbove j).symm⟩

end OriginBlowupFlatProj

/-! ### 2. Inductive fiber-product comparison and complex analytification homotopy equivalence -/

section TowerPullbackAndHomotopy

private theorem wonderfulStagePullbackExists (K : Type u) [Field K] (m : ℕ) :
    ∀ r : ℕ, ∃ iso : (wonderfulStage K (m + 1) (r + 1)).scheme ≅
        Limits.pullback (originBlowupToProj K m) (permutohedralStage K m r).toProj,
      iso.hom ≫ Limits.pullback.fst (originBlowupToProj K m) (permutohedralStage K m r).toProj ≫
          originBlowupToSpec K m =
        ((wonderfulStage K (m + 1) (r + 1)).scheme ↘ Spec (.of K)) ∧
      ∀ I : Finset (Fin (m + 1)),
        ((wonderfulStage K (m + 1) (r + 1)).subspaceSheaf I).comap iso.inv =
          ((permutohedralStage K m r).subspaceSheaf I).comap
            (Limits.pullback.snd (originBlowupToProj K m) (permutohedralStage K m r).toProj)
  | 0 => by
    let e₀ := originBlowupIsoStageOne K m
    have hfst_iso : IsIso
        (Limits.pullback.fst (originBlowupToProj K m) (permutohedralStage K m 0).toProj) := by
      rw [permutohedralStage_zero]
      infer_instance
    let iso₀ : (wonderfulStage K (m + 1) 1).scheme ≅
        Limits.pullback (originBlowupToProj K m) (permutohedralStage K m 0).toProj :=
      e₀.symm ≪≫ (@asIso _ _ _ _ _ hfst_iso).symm
    refine ⟨iso₀, ?_, fun I ↦ ?_⟩
    · simp only [iso₀, Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc,
        IsIso.inv_hom_id_assoc]
      apply (Iso.inv_comp_eq e₀).mpr
      symm
      let C₀ := wonderfulCenter K (m + 1) 0 (wonderfulStage K (m + 1) 0)
      let f₀ : originBlowup K m ⟶ C₀.blowup := e₀.hom
      have hf₀_comp : f₀ ≫ C₀.blowupToBase = originBlowupToStageZero K m :=
        originBlowupIsoStageOne_hom_comp K m
      have hover0 : (wonderfulStageZeroIso K m).hom ≫
          ((wonderfulStage K (m + 1) 0).scheme ↘ Spec (.of K)) =
          Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin (m + 1)) K))) := rfl
      change f₀ ≫ (C₀.blowupToBase ≫ ((wonderfulStage K (m + 1) 0).scheme ↘ Spec (.of K))) =
        originBlowupToSpec K m
      rw [← Category.assoc f₀, hf₀_comp, originBlowupToStageZero, Category.assoc, hover0,
        originBlowupToSpec_def]
    · have hinv : iso₀.inv =
          Limits.pullback.fst (originBlowupToProj K m) (permutohedralStage K m 0).toProj ≫
            e₀.hom := rfl
      have hcond : Limits.pullback.fst (originBlowupToProj K m)
            (permutohedralStage K m 0).toProj ≫ originBlowupToProj K m =
          Limits.pullback.snd (originBlowupToProj K m) (permutohedralStage K m 0).toProj := by
        have h := Limits.pullback.condition (f := originBlowupToProj K m)
          (g := (permutohedralStage K m 0).toProj)
        rw [permutohedralStage_zero, Category.comp_id] at h
        exact h
      rw [hinv, Scheme.IdealSheafData.comap_comp, originBlowupStageOne_subspaceSheaf_eq K m I,
        ← Scheme.IdealSheafData.comap_comp, hcond]
      rfl
  | r + 1 => by
    obtain ⟨iso_r, hover_r, hsheaf_r⟩ := wonderfulStagePullbackExists K m r
    let P_r := Limits.pullback (originBlowupToProj K m) (permutohedralStage K m r).toProj
    let P_next := Limits.pullback (originBlowupToProj K m) (permutohedralStage K m (r + 1)).toProj
    let snd_r := Limits.pullback.snd (originBlowupToProj K m) (permutohedralStage K m r).toProj
    let snd_next := Limits.pullback.snd (originBlowupToProj K m)
      (permutohedralStage K m (r + 1)).toProj
    let fst_r := Limits.pullback.fst (originBlowupToProj K m) (permutohedralStage K m r).toProj
    let fst_next := Limits.pullback.fst (originBlowupToProj K m)
      (permutohedralStage K m (r + 1)).toProj
    let CP_r := permutohedralCenter K m r (permutohedralStage K m r)
    let CW_r := wonderfulCenter K (m + 1) (r + 1) (wonderfulStage K (m + 1) (r + 1))
    have hcenter_eq : CW_r.comap iso_r.inv = CP_r.comap snd_r := by
      by_cases hr : r < m
      · have hr' : r + 1 < m + 1 := Nat.succ_lt_succ hr
        dsimp only [CW_r, CP_r]
        rw [wonderfulCenter_of_lt K hr', permutohedralCenter_of_lt K hr,
          Scheme.IdealSheafData.comap_finset_inf_of_flat,
          Scheme.IdealSheafData.comap_finset_inf_of_flat]
        have hsub : (m + 1) - (r + 1) = m - r := Nat.succ_sub_succ_eq_sub m r
        rw [hsub]
        exact Finset.inf_congr rfl fun I _ ↦ hsheaf_r I
      · have hr' : ¬ r + 1 < m + 1 := fun h ↦ hr (Nat.lt_of_succ_lt_succ h)
        dsimp only [CW_r, CP_r]
        rw [wonderfulCenter_of_not_lt K hr', permutohedralCenter_of_not_lt K hr,
          Scheme.IdealSheafData.comap_top, Scheme.IdealSheafData.comap_top]
    let p : P_next ⟶ P_r :=
      Limits.pullback.lift fst_next (snd_next ≫ CP_r.blowupToBase)
        (Limits.pullback.condition.trans (Category.assoc _ _ _).symm)
    have hp_fst : p ≫ fst_r = fst_next := Limits.pullback.lift_fst _ _ _
    have hp_snd : p ≫ snd_r = snd_next ≫ CP_r.blowupToBase := Limits.pullback.lift_snd _ _ _
    have hpb_step : IsPullback p snd_next snd_r CP_r.blowupToBase := by
      have hs : IsPullback (p ≫ fst_r) snd_next (originBlowupToProj K m)
          (CP_r.blowupToBase ≫ (permutohedralStage K m r).toProj) := by
        rw [hp_fst]
        exact IsPullback.of_hasPullback (originBlowupToProj K m)
          (permutohedralStage K m (r + 1)).toProj
      exact IsPullback.of_right hs hp_snd
        (IsPullback.of_hasPullback (originBlowupToProj K m) (permutohedralStage K m r).toProj)
    have hblow_p : IsBlowupAlong (CP_r.comap snd_r) p := by
      have hpb_std := IsPullback.of_hasPullback snd_r CP_r.blowupToBase
      have hblow_std : IsBlowupAlong (CP_r.comap snd_r)
          (Limits.pullback.fst snd_r CP_r.blowupToBase) :=
        IsBlowupAlong.pullback_fst_of_flat CP_r CP_r.blowupToBase snd_r
      exact IsBlowupAlong.of_iso_source (CP_r.comap snd_r)
        (hpb_step.isoIsPullback _ _ hpb_std)
        (hpb_step.isoIsPullback_hom_fst _ _ hpb_std)
    have hblow_tot : IsBlowupAlong CW_r (p ≫ iso_r.inv) := by
      have hcenter_hom : (CP_r.comap snd_r).comap iso_r.hom = CW_r := by
        rw [← hcenter_eq, ← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id,
          Scheme.IdealSheafData.comap_id]
      exact IsBlowupAlong.of_iso_target (π₁ := p ≫ iso_r.inv) (π₂ := p) iso_r
        (by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]) hcenter_hom
    let iso_next : CW_r.blowup ≅ P_next :=
      (@IsBlowupAlong.isoBlowup _ _ CW_r (p ≫ iso_r.inv) hblow_tot).symm
    have hiso_next_comp : iso_next.inv ≫ CW_r.blowupToBase = p ≫ iso_r.inv :=
      @IsBlowupAlong.isoBlowup_hom_blowupToBase _ _ CW_r (p ≫ iso_r.inv) hblow_tot
    have hflat_inv : Flat iso_next.inv := inferInstance
    have hflat_snd : Flat snd_next := by
      dsimp only [snd_next]
      infer_instance
    refine ⟨iso_next, ?_, fun I ↦ ?_⟩
    · have hp_step : iso_next.hom ≫ p = CW_r.blowupToBase ≫ iso_r.hom := by
        rw [← Iso.eq_inv_comp, ← Category.assoc, hiso_next_comp, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
      let f_next : CW_r.blowup ⟶ P_next := iso_next.hom
      change f_next ≫ fst_next ≫ originBlowupToSpec K m =
        CW_r.blowupToBase ≫ ((wonderfulStage K (m + 1) (r + 1)).scheme ↘ Spec (.of K))
      rw [← hp_fst, Category.assoc p fst_r, ← Category.assoc f_next p]
      change (iso_next.hom ≫ p) ≫ fst_r ≫ originBlowupToSpec K m = _
      rw [hp_step, Category.assoc]
      exact congrArg (CW_r.blowupToBase ≫ ·) hover_r
    · let snd_next' : P_next ⟶ CP_r.blowup := snd_next
      have hflat_snd' : Flat snd_next' := hflat_snd
      have hp_snd' : snd_next' ≫ CP_r.blowupToBase = p ≫ snd_r := hp_snd.symm
      rw [wonderfulStage_succ_subspaceSheaf, permutohedralStage_succ_subspaceSheaf,
        Scheme.IdealSheafData.strictTransformAlong_def,
        Scheme.IdealSheafData.strictTransformAlong_def]
      change (((((wonderfulStage K (m + 1) (r + 1)).subspaceSheaf I).comap
            CW_r.blowupToBase).saturation (CW_r.comap CW_r.blowupToBase)).comap iso_next.inv) =
        (((((permutohedralStage K m r).subspaceSheaf I).comap
            CP_r.blowupToBase).saturation (CP_r.comap CP_r.blowupToBase)).comap snd_next')
      rw [@Scheme.IdealSheafData.comap_saturation_of_flat _ _ _ _
          CW_r.isEffectiveCartier_comap_blowupToBase iso_next.inv hflat_inv,
        @Scheme.IdealSheafData.comap_saturation_of_flat _ _ _ _
          CP_r.isEffectiveCartier_comap_blowupToBase snd_next' hflat_snd',
        ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        hiso_next_comp, hp_snd']
      simp only [Scheme.IdealSheafData.comap_comp, hcenter_eq, hsheaf_r I]
      exact rfl

/-- **Scheme-theoretic fiber-product identification of the wonderful and permutohedral towers**
(`\label{thm:wond-tower-homotopy-equiv}`): over any field `K`, stage `r + 1` of the affine
wonderful tower on `𝔸^{m+1}_K` is canonically isomorphic over `Spec (.of K)` to the fiber product
`pullback (originBlowupToProj K m) (permutohedralStage K m r).toProj`. -/
@[no_expose]
noncomputable def wonderfulStagePullbackIso (K : Type u) [Field K] (m r : ℕ) :
    (wonderfulStage K (m + 1) (r + 1)).scheme ≅
      Limits.pullback (originBlowupToProj K m) (permutohedralStage K m r).toProj :=
  (wonderfulStagePullbackExists K m r).choose

instance instIsOverWonderfulStagePullbackIsoHom (K : Type u) [Field K] (m r : ℕ) :
    Scheme.Hom.IsOver (wonderfulStagePullbackIso K m r).hom (Spec (.of K)) where
  comp_over := by
    change (wonderfulStagePullbackIso K m r).hom ≫
        (Limits.pullback.snd (originBlowupToProj K m) (permutohedralStage K m r).toProj ≫
          ((permutohedralStage K m r).toProj ≫ (projectiveSpace K m ↘ Spec (.of K)))) = _
    rw [← Category.assoc (Limits.pullback.snd _ _), ← Limits.pullback.condition, Category.assoc,
      HomIsOver.comp_over (f := originBlowupToProj K m) (S := Spec (.of K))]
    exact (wonderfulStagePullbackExists K m r).choose_spec.1

private noncomputable def affineCoordsEquiv (m : ℕ) :
    (Spec (.of (MvPolynomial (Fin (m + 1)) ℂ))).Analytification ℂ ≃ (Fin (m + 1) → ℂ) where
  toFun p j := Spec.analytificationEquivAlgHom p (MvPolynomial.X j)
  invFun v := Spec.analytificationEquivAlgHom.symm (MvPolynomial.aeval v)
  left_inv p := Spec.analytificationEquivAlgHom.injective <| by
    rw [Equiv.apply_symm_apply]
    exact MvPolynomial.algHom_ext fun j ↦ MvPolynomial.aeval_X _ j
  right_inv v := funext fun j ↦ by
    change Spec.analytificationEquivAlgHom
      (Spec.analytificationEquivAlgHom.symm (MvPolynomial.aeval v)) (MvPolynomial.X j) = v j
    rw [Equiv.apply_symm_apply, MvPolynomial.aeval_X]

private noncomputable def affineCoordsHomeo (m : ℕ) :
    (Spec (.of (MvPolynomial (Fin (m + 1)) ℂ))).Analytification ℂ ≃ₜ (Fin (m + 1) → ℂ) where
  toEquiv := affineCoordsEquiv m
  continuous_toFun :=
    continuous_pi fun j ↦ (continuous_apply (MvPolynomial.X j)).comp
      (Spec.isEmbedding_analytificationEquivAlgHom
        (K := ℂ) (A := MvPolynomial (Fin (m + 1)) ℂ)).continuous
  continuous_invFun := by
    change Continuous fun v : Fin (m + 1) → ℂ ↦ (affineCoordsEquiv m).symm v
    rw [(Spec.isEmbedding_analytificationEquivAlgHom
      (K := ℂ) (A := MvPolynomial (Fin (m + 1)) ℂ)).continuous_iff, continuous_pi_iff]
    intro P
    have hcomp : ((fun p a ↦ Spec.analytificationEquivAlgHom p a) ∘
        fun v : Fin (m + 1) → ℂ ↦ (affineCoordsEquiv m).symm v) =
        fun v a ↦ MvPolynomial.aeval v a := by
      ext v a
      exact DFunLike.congr_fun
        (Spec.analytificationEquivAlgHom.apply_symm_apply (MvPolynomial.aeval v)) a
    rw [hcomp]
    induction P using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
      exact continuous_const
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | mul_X p j hp =>
      simp only [map_mul, MvPolynomial.aeval_X]
      exact hp.mul (continuous_apply j)

private noncomputable instance instIsOverOriginBlowupToAffineSpaceC (m : ℕ) :
    (originBlowupToAffineSpace ℂ m).IsOver (Spec (.of ℂ)) where
  comp_over := rfl

private noncomputable def originIncidenceToProjProd (m : ℕ) :
    originBlowup ℂ m ⟶
      Limits.pullback (Spec (.of (MvPolynomial (Fin (m + 1)) ℂ)) ↘ Spec (.of ℂ))
        (projectiveSpace ℂ m ↘ Spec (.of ℂ)) :=
  Limits.pullback.lift (originBlowupToAffineSpace ℂ m) (originBlowupToProj ℂ m)
    ((HomIsOver.comp_over (f := originBlowupToAffineSpace ℂ m) (S := Spec (.of ℂ))).trans
      (HomIsOver.comp_over (f := originBlowupToProj ℂ m) (S := Spec (.of ℂ))).symm)

private lemma isClosedImmersion_originIncidenceToProjProd (m : ℕ) :
    IsClosedImmersion (originIncidenceToProjProd m) := by
  let eMap := Limits.pullback.map
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin (m + 1)) ℂ))))
    (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℂ))
    (Spec (.of (MvPolynomial (Fin (m + 1)) ℂ)) ↘ Spec (.of ℂ))
    (projectiveSpace ℂ m ↘ Spec (.of ℂ))
    (𝟙 _) (mvProjIsoProjectiveSpace ℂ m).hom (𝟙 _) (by simp [specOverSpec_over])
    (by
      rw [Category.comp_id]
      exact (mvProjIsoProjectiveSpace_hom_over ℂ m).symm)
  have heq : originIncidenceToProjProd m = originBlowupIncidenceHom ℂ m ≫ eMap := by
    apply Limits.pullback.hom_ext
    · dsimp only [eMap, originIncidenceToProjProd]
      rw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst, Category.comp_id,
        originBlowupIncidenceHom_fst]
    · dsimp only [eMap, originIncidenceToProjProd]
      rw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd,
        originBlowupIncidenceHom_snd_assoc]
      rfl
  have : IsIso eMap := inferInstance
  rw [heq]
  exact IsClosedImmersion.comp (originBlowupIncidenceHom ℂ m) eMap

private noncomputable instance instIsOverOriginIncidenceToProjProd (m : ℕ) :
    (originIncidenceToProjProd m).IsOver (Spec (.of ℂ)) where
  comp_over := by
    change originIncidenceToProjProd m ≫ Limits.pullback.snd _ _ ≫
        (projectiveSpace ℂ m ↘ Spec (.of ℂ)) =
      originBlowup ℂ m ↘ Spec (.of ℂ)
    rw [← Category.assoc, originIncidenceToProjProd, Limits.pullback.lift_snd]
    exact HomIsOver.comp_over (f := originBlowupToProj ℂ m) (S := Spec (.of ℂ))

private noncomputable def originIncidenceEmbed (m : ℕ) :
    (originBlowup ℂ m).Analytification ℂ →
      (Fin (m + 1) → ℂ) × (projectiveSpace ℂ m).Analytification ℂ :=
  ((affineCoordsHomeo m).prodCongr (Homeomorph.refl _)) ∘
    (Scheme.Analytification.prodOverHomeomorph (K := ℂ)
      (X := Spec (.of (MvPolynomial (Fin (m + 1)) ℂ)))
      (Y := projectiveSpace ℂ m)) ∘
    (originIncidenceToProjProd m).analytificationMap

private lemma isClosedEmbedding_originIncidenceEmbed (m : ℕ) :
    Topology.IsClosedEmbedding (originIncidenceEmbed m) :=
  have := isClosedImmersion_originIncidenceToProjProd m
  ((affineCoordsHomeo m).prodCongr (Homeomorph.refl _)).isClosedEmbedding.comp
    ((Scheme.Analytification.prodOverHomeomorph (K := ℂ)
        (X := Spec (.of (MvPolynomial (Fin (m + 1)) ℂ)))
        (Y := projectiveSpace ℂ m)).isClosedEmbedding.comp
      (originIncidenceToProjProd m).isClosedEmbedding_analytificationMap)

private lemma originIncidenceEmbed_fst (m : ℕ) (p : (originBlowup ℂ m).Analytification ℂ) :
    (originIncidenceEmbed m p).1 =
      affineCoordsHomeo m ((originBlowupToAffineSpace ℂ m).analytificationMap p) := by
  change affineCoordsHomeo m (Scheme.Analytification.prodOverHomeomorph
    ((originIncidenceToProjProd m).analytificationMap p)).1 = _
  rw [Scheme.Analytification.prodOverHomeomorph_apply_fst]
  congr 1
  ext1
  simp only [Scheme.Hom.analytificationMap_hom, Category.assoc, originIncidenceToProjProd,
    Limits.pullback.lift_fst]

private lemma originIncidenceEmbed_snd (m : ℕ) (p : (originBlowup ℂ m).Analytification ℂ) :
    (originIncidenceEmbed m p).2 = (originBlowupToProj ℂ m).analytificationMap p := by
  change (Scheme.Analytification.prodOverHomeomorph
    ((originIncidenceToProjProd m).analytificationMap p)).2 = _
  rw [Scheme.Analytification.prodOverHomeomorph_apply_snd]
  ext1
  simp only [Scheme.Hom.analytificationMap_hom, Category.assoc, originIncidenceToProjProd,
    Limits.pullback.lift_snd]

private lemma eval_specMap_analytificationMap_C {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (φ : A →+* B)
    (hφ : (Spec.map (CommRingCat.ofHom φ)).IsOver (Spec (.of ℂ)))
    (v : (Spec (.of B)).Analytification ℂ) (a : A) :
    Spec.analytificationEquivAlgHom
        ((Spec.map (CommRingCat.ofHom φ)).analytificationMap v) a =
      Spec.analytificationEquivAlgHom v (φ a) := by
  rw [Spec.analytificationEquivAlgHom_apply, Scheme.Hom.evalTop_analytificationMap,
    Scheme.Analytification.evalTop_apply, Spec.analytificationEquivAlgHom_apply,
    Scheme.Analytification.evalTop_apply]
  have hnat := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)) a
  have hnat' := congrArg (v.hom.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom) hnat
  simp only [CategoryTheory.comp_apply, CommRingCat.hom_ofHom] at hnat'
  exact hnat'.symm

private lemma analytificationMap_congr_C {X Y : Scheme.{0}}
    [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Y (Spec (.of ℂ))]
    {f g : X ⟶ Y} [Scheme.Hom.IsOver f (Spec (.of ℂ))] [Scheme.Hom.IsOver g (Spec (.of ℂ))]
    (h : f = g) (p : X.Analytification ℂ) :
    f.analytificationMap p = g.analytificationMap p := by
  subst h
  rfl

private lemma zero_mem_range_originIncidenceEmbed (m : ℕ)
    (q : (projectiveSpace ℂ m).Analytification ℂ) :
    ((0 : Fin (m + 1) → ℂ), q) ∈ Set.range (originIncidenceEmbed m) := by
  have hmem : q.toScheme ∈ (⊤ : (projectiveSpace ℂ m).Opens) := trivial
  rw [← iSup_opensRange_projStandardChart ℂ m, Opens.mem_iSup] at hmem
  obtain ⟨i, hi⟩ := hmem
  have hq_range : q ∈ Set.range ((projStandardChart ℂ m i).analytificationMap (K := ℂ)) := by
    rw [(projStandardChart ℂ m i).range_analytificationMap_of_isOpenImmersion, Set.mem_ofPred_eq]
    exact hi
  obtain ⟨r, rfl⟩ := hq_range
  let zeroSecAlg : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
    MvPolynomial.aeval (Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin m) ℂ) i 0 MvPolynomial.X)
  let ψ : Spec (.of (MvPolynomial (Fin m) ℂ)) ⟶ Spec (.of (MvPolynomial (Fin (m + 1)) ℂ)) :=
    Spec.map (CommRingCat.ofHom zeroSecAlg.toRingHom)
  have hψ_over : ψ.IsOver (Spec (.of ℂ)) := ⟨by
    change Spec.map (CommRingCat.ofHom zeroSecAlg.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ _)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ _))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext zeroSecAlg.commutes))⟩
  have hchart_over : (originBlowupChartι ℂ m i).IsOver (Spec (.of ℂ)) :=
    ⟨originBlowupChartι_toSpec ℂ m i⟩
  let p₀ : (originBlowup ℂ m).Analytification ℂ :=
    (originBlowupChartι ℂ m i).analytificationMap (ψ.analytificationMap r)
  refine ⟨p₀, Prod.ext ?_ ?_⟩
  · ext j
    dsimp only
    rw [originIncidenceEmbed_fst, Pi.zero_apply]
    change Spec.analytificationEquivAlgHom
      ((originBlowupToAffineSpace ℂ m).analytificationMap p₀) (MvPolynomial.X j) = 0
    have hcomp_aff : (originBlowupToAffineSpace ℂ m).analytificationMap p₀ =
        (ψ ≫ originBlowupChartι ℂ m i ≫ originBlowupToAffineSpace ℂ m).analytificationMap r := by
      ext1
      simp [p₀]
    let φAff : MvPolynomial (Fin (m + 1)) ℂ →+* MvPolynomial (Fin m) ℂ :=
      zeroSecAlg.toRingHom.comp
        (MvPolynomial.aeval (R := ℂ) fun k ↦
          if k = i then MvPolynomial.X i else MvPolynomial.X i * MvPolynomial.X k).toRingHom
    have haff_eq : ψ ≫ originBlowupChartι ℂ m i ≫ originBlowupToAffineSpace ℂ m =
        Spec.map (CommRingCat.ofHom φAff) := by
      dsimp only [ψ, φAff]
      rw [originBlowupChartι_toAffineSpace, ← Spec.map_comp]
      rfl
    have haff_over : (Spec.map (CommRingCat.ofHom φAff)).IsOver (Spec (.of ℂ)) :=
      haff_eq ▸ inferInstance
    rw [hcomp_aff, analytificationMap_congr_C haff_eq r,
      eval_specMap_analytificationMap_C φAff haff_over r (MvPolynomial.X j)]
    have hzero : φAff (MvPolynomial.X j) = 0 := by
      simp only [φAff, zeroSecAlg, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X]
      split_ifs with hji
      · subst hji
        simp
      · simp
    rw [hzero, map_zero]
  · dsimp only
    rw [originIncidenceEmbed_snd]
    have hcomp_proj : (originBlowupToProj ℂ m).analytificationMap p₀ =
        (ψ ≫ originBlowupChartι ℂ m i ≫ originBlowupToProj ℂ m).analytificationMap r := by
      ext1
      simp [p₀]
    have hfac_proj : ψ ≫ originBlowupChartι ℂ m i ≫ originBlowupToProj ℂ m =
        projStandardChart ℂ m i := by
      dsimp only [ψ]
      rw [originBlowupChartι_comp_originBlowupToProj, ← Category.assoc, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      have hid : zeroSecAlg.toRingHom.comp (MvPolynomial.rename i.succAbove).toRingHom =
          RingHom.id _ := by
        refine MvPolynomial.ringHom_ext (fun c ↦ by simp [zeroSecAlg]) fun j ↦ ?_
        simp [zeroSecAlg]
      rw [hid, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
    rw [hcomp_proj, analytificationMap_congr_C hfac_proj r]

private lemma smul_mem_range_originIncidenceEmbed (m : ℕ) (t : ℂ)
    (p : (originBlowup ℂ m).Analytification ℂ) :
    (t • (originIncidenceEmbed m p).1, (originIncidenceEmbed m p).2) ∈
      Set.range (originIncidenceEmbed m) := by
  have hmem : p.toScheme ∈ (⊤ : (originBlowup ℂ m).Opens) := trivial
  rw [← iSup_opensRange_originBlowupChartι ℂ m, Opens.mem_iSup] at hmem
  obtain ⟨i, hi⟩ := hmem
  have hchart_over : (originBlowupChartι ℂ m i).IsOver (Spec (.of ℂ)) :=
    ⟨originBlowupChartι_toSpec ℂ m i⟩
  have hp_range : p ∈ Set.range ((originBlowupChartι ℂ m i).analytificationMap (K := ℂ)) := by
    rw [(originBlowupChartι ℂ m i).range_analytificationMap_of_isOpenImmersion, Set.mem_ofPred_eq]
    exact hi
  obtain ⟨u, rfl⟩ := hp_range
  let w : Fin (m + 1) → ℂ := affineCoordsHomeo m u
  let w' : Fin (m + 1) → ℂ := fun k ↦ if k = i then t * w i else w k
  let u' : (Spec (.of (MvPolynomial (Fin (m + 1)) ℂ))).Analytification ℂ :=
    (affineCoordsHomeo m).symm w'
  let p' : (originBlowup ℂ m).Analytification ℂ :=
    (originBlowupChartι ℂ m i).analytificationMap u'
  refine ⟨p', Prod.ext ?_ ?_⟩
  · ext j
    dsimp only
    rw [originIncidenceEmbed_fst, originIncidenceEmbed_fst, Pi.smul_apply, smul_eq_mul]
    change affineCoordsEquiv m ((originBlowupToAffineSpace ℂ m).analytificationMap p') j =
      t * affineCoordsEquiv m ((originBlowupToAffineSpace ℂ m).analytificationMap _) j
    have hev (v : (Spec (.of (MvPolynomial (Fin (m + 1)) ℂ))).Analytification ℂ) :
        affineCoordsEquiv m
          ((originBlowupToAffineSpace ℂ m).analytificationMap
            ((originBlowupChartι ℂ m i).analytificationMap v)) j =
        if j = i then affineCoordsHomeo m v i
        else affineCoordsHomeo m v i * affineCoordsHomeo m v j := by
      have hcomp_aff : (originBlowupToAffineSpace ℂ m).analytificationMap
          ((originBlowupChartι ℂ m i).analytificationMap v) =
          (originBlowupChartι ℂ m i ≫ originBlowupToAffineSpace ℂ m).analytificationMap v := by
        ext1
        simp
      let φSubst : MvPolynomial (Fin (m + 1)) ℂ →+* MvPolynomial (Fin (m + 1)) ℂ :=
        (MvPolynomial.aeval (R := ℂ) fun k ↦
          if k = i then MvPolynomial.X i else MvPolynomial.X i * MvPolynomial.X k).toRingHom
      change Spec.analytificationEquivAlgHom _ (MvPolynomial.X j) = _
      rw [hcomp_aff, analytificationMap_congr_C (originBlowupChartι_toAffineSpace ℂ m i) v,
        eval_specMap_analytificationMap_C φSubst inferInstance v (MvPolynomial.X j)]
      simp only [φSubst, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
      split_ifs
      · rfl
      · rw [map_mul]
        rfl
    rw [hev u', hev u]
    have hw'_i : affineCoordsHomeo m u' i = t * w i := by
      have h := congrFun ((affineCoordsHomeo m).apply_symm_apply w') i
      simp [u', w'] at h ⊢
    have hw'_j (hji : j ≠ i) : affineCoordsHomeo m u' j = w j := by
      have h := congrFun ((affineCoordsHomeo m).apply_symm_apply w') j
      simp [u', w', hji] at h ⊢
    split_ifs with hji
    · exact hw'_i
    · rw [hw'_i, hw'_j hji, mul_assoc]
  · dsimp only
    rw [originIncidenceEmbed_snd, originIncidenceEmbed_snd]
    have hcomp_proj (v : (Spec (.of (MvPolynomial (Fin (m + 1)) ℂ))).Analytification ℂ) :
        (originBlowupToProj ℂ m).analytificationMap
          ((originBlowupChartι ℂ m i).analytificationMap v) =
        (originBlowupChartι ℂ m i ≫ originBlowupToProj ℂ m).analytificationMap v := by
      ext1
      simp
    have hren_over : (Spec.map (CommRingCat.ofHom
        (MvPolynomial.rename (R := ℂ) i.succAbove).toRingHom)).IsOver (Spec (.of ℂ)) := ⟨by
      change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ _)) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ _))
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg Spec.map
        (CommRingCat.hom_ext (RingHom.ext (MvPolynomial.rename i.succAbove).commutes))⟩
    rw [hcomp_proj u', hcomp_proj u,
      analytificationMap_congr_C (originBlowupChartι_comp_originBlowupToProj ℂ m i) u',
      analytificationMap_congr_C (originBlowupChartι_comp_originBlowupToProj ℂ m i) u]
    have hspec : (Spec.map (CommRingCat.ofHom
        (MvPolynomial.rename (R := ℂ) i.succAbove).toRingHom)).analytificationMap u' =
        (Spec.map (CommRingCat.ofHom
          (MvPolynomial.rename (R := ℂ) i.succAbove).toRingHom)).analytificationMap u := by
      apply Spec.analytificationEquivAlgHom.injective
      refine MvPolynomial.algHom_ext fun j ↦ ?_
      rw [eval_specMap_analytificationMap_C _ hren_over u' (MvPolynomial.X j),
        eval_specMap_analytificationMap_C _ hren_over u (MvPolynomial.X j)]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
      change affineCoordsHomeo m u' (i.succAbove j) = w (i.succAbove j)
      have h := congrFun ((affineCoordsHomeo m).apply_symm_apply w') (i.succAbove j)
      simp [u', w', i.succAbove_ne j] at h ⊢
    change (projStandardChart ℂ m i).analytificationMap
        ((Spec.map (CommRingCat.ofHom
          (MvPolynomial.rename (R := ℂ) i.succAbove).toRingHom)).analytificationMap u') =
      (projStandardChart ℂ m i).analytificationMap
        ((Spec.map (CommRingCat.ofHom
          (MvPolynomial.rename (R := ℂ) i.succAbove).toRingHom)).analytificationMap u)
    rw [hspec]

private noncomputable def fiberProductHomotopyEquiv {E B X : Type}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X]
    (π : C(E, B)) (sec : C(B, E)) (f : C(X, B))
    (H : ContinuousMap.Homotopy (sec.comp π) (ContinuousMap.id E))
    (hsec : ∀ b : B, π (sec b) = b)
    (hH : ∀ (t : unitInterval) (e : E), π (H (t, e)) = π e) :
    ContinuousMap.HomotopyEquiv {ex : E × X // π ex.1 = f ex.2} X where
  toFun := ⟨fun ex ↦ ex.1.2, continuous_snd.comp continuous_subtype_val⟩
  invFun := ⟨fun x ↦ ⟨(sec (f x), x), hsec (f x)⟩,
    ((sec.continuous.comp f.continuous).prodMk continuous_id).subtype_mk _⟩
  left_inv := ⟨{
    toContinuousMap := ⟨fun tex ↦ ⟨(H (tex.1, tex.2.1.1), tex.2.1.2),
        (hH tex.1 tex.2.1.1).trans tex.2.2⟩,
      ((H.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp
          (continuous_subtype_val.comp continuous_snd)))).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
    map_zero_left := fun ex ↦ Subtype.ext <| Prod.ext
      ((H.map_zero_left ex.1.1).trans (congrArg sec ex.2)) rfl
    map_one_left := fun ex ↦ Subtype.ext <| Prod.ext (H.map_one_left ex.1.1) rfl }⟩
  right_inv := ⟨ContinuousMap.Homotopy.refl _⟩

/-- **Homotopy equivalence between the affine wonderful model and the projective permutohedral
blowup** (`\label{thm:wond-tower-homotopy-equiv}`): for every `0 < n` and truncation level `k : ℕ`,
`(wonderfulCoordModel ℂ n k).Analytification ℂ` is homotopy equivalent to
`(permutohedralBlowup ℂ n k).Analytification ℂ`. -/
theorem wonderfulCoordModel_homotopyEquiv_of_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Nonempty (ContinuousMap.HomotopyEquiv
      ((wonderfulCoordModel ℂ n k).Analytification ℂ)
      ((permutohedralBlowup ℂ n k).Analytification ℂ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let hemb : Topology.IsEmbedding (originIncidenceEmbed m) :=
    (isClosedEmbedding_originIncidenceEmbed m).toIsEmbedding
  let π : C((originBlowup ℂ m).Analytification ℂ, (projectiveSpace ℂ m).Analytification ℂ) :=
    (originBlowupToProj ℂ m).analytificationContinuousMap
  let secFun : (projectiveSpace ℂ m).Analytification ℂ → (originBlowup ℂ m).Analytification ℂ :=
    fun q ↦ hemb.toHomeomorph.symm
      ⟨((0 : Fin (m + 1) → ℂ), q), zero_mem_range_originIncidenceEmbed m q⟩
  let sec : C((projectiveSpace ℂ m).Analytification ℂ, (originBlowup ℂ m).Analytification ℂ) :=
    ⟨secFun, hemb.toHomeomorph.symm.continuous.comp
      ((continuous_const.prodMk continuous_id).subtype_mk _)⟩
  let HFun : unitInterval × (originBlowup ℂ m).Analytification ℂ →
      (originBlowup ℂ m).Analytification ℂ :=
    fun tp ↦ hemb.toHomeomorph.symm
      ⟨(((tp.1 : ℝ) : ℂ) • (originIncidenceEmbed m tp.2).1, (originIncidenceEmbed m tp.2).2),
        smul_mem_range_originIncidenceEmbed m ((tp.1 : ℝ) : ℂ) tp.2⟩
  have hHCont : Continuous HFun :=
    hemb.toHomeomorph.symm.continuous.comp (Continuous.subtype_mk (Continuous.prodMk
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_fst.comp ((isClosedEmbedding_originIncidenceEmbed m).continuous.comp
          continuous_snd)))
      (continuous_snd.comp ((isClosedEmbedding_originIncidenceEmbed m).continuous.comp
        continuous_snd))) _)
  have hsec_proj (q : (projectiveSpace ℂ m).Analytification ℂ) : π (sec q) = q := by
    change (originBlowupToProj ℂ m).analytificationMap (secFun q) = q
    rw [← originIncidenceEmbed_snd]
    have hs := congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply
      ⟨((0 : Fin (m + 1) → ℂ), q), zero_mem_range_originIncidenceEmbed m q⟩)
    exact congrArg Prod.snd hs
  have hH_proj (t : unitInterval) (p : (originBlowup ℂ m).Analytification ℂ) :
      π (HFun (t, p)) = π p := by
    change (originBlowupToProj ℂ m).analytificationMap (HFun (t, p)) =
      (originBlowupToProj ℂ m).analytificationMap p
    rw [← originIncidenceEmbed_snd, ← originIncidenceEmbed_snd]
    dsimp only [HFun]
    have hs := congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply
      ⟨(((t : ℝ) : ℂ) • (originIncidenceEmbed m p).1, (originIncidenceEmbed m p).2),
        smul_mem_range_originIncidenceEmbed m ((t : ℝ) : ℂ) p⟩)
    have hs2 := congrArg Prod.snd hs
    exact hs2
  let H : ContinuousMap.Homotopy (sec.comp π) (ContinuousMap.id _) :=
    { toContinuousMap := ⟨HFun, hHCont⟩
      map_zero_left := fun p ↦ hemb.injective <| by
        have h1 : originIncidenceEmbed m (HFun (0, p)) =
            ((0 : Fin (m + 1) → ℂ), (originIncidenceEmbed m p).2) := by
          have hs := congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply
            ⟨((((0 : unitInterval) : ℝ) : ℂ) • (originIncidenceEmbed m p).1,
              (originIncidenceEmbed m p).2),
              smul_mem_range_originIncidenceEmbed m _ p⟩)
          have hz : (((0 : unitInterval) : ℝ) : ℂ) • (originIncidenceEmbed m p).1 = 0 := by simp
          exact hs.trans (Prod.ext hz rfl)
        have h2 : originIncidenceEmbed m ((sec.comp π) p) =
            ((0 : Fin (m + 1) → ℂ), (originIncidenceEmbed m p).2) := by
          have hs := congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply
            ⟨((0 : Fin (m + 1) → ℂ), π p), zero_mem_range_originIncidenceEmbed m _⟩)
          exact hs.trans (Prod.ext rfl (originIncidenceEmbed_snd m p).symm)
        exact h1.trans h2.symm
      map_one_left := fun p ↦ hemb.injective <| by
        have hs := congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply
          ⟨((((1 : unitInterval) : ℝ) : ℂ) • (originIncidenceEmbed m p).1,
            (originIncidenceEmbed m p).2),
            smul_mem_range_originIncidenceEmbed m _ p⟩)
        have hone : (((1 : unitInterval) : ℝ) : ℂ) • (originIncidenceEmbed m p).1 =
            (originIncidenceEmbed m p).1 := by simp
        exact hs.trans (Prod.ext hone rfl) }
  have hf_over : ((permutohedralStage ℂ m k).toProj).IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  let hIsoHomeo := (Scheme.Iso.analytificationHomeomorph
      (wonderfulStagePullbackIso ℂ m k)).trans
    (Scheme.Analytification.pullbackHomeomorph (K := ℂ)
      (originBlowupToProj ℂ m) (permutohedralStage ℂ m k).toProj)
  let f : C(((permutohedralStage ℂ m k).scheme).Analytification ℂ,
      (projectiveSpace ℂ m).Analytification ℂ) :=
    ((permutohedralStage ℂ m k).toProj).analytificationContinuousMap
  exact ⟨hIsoHomeo.toHomotopyEquiv.trans (fiberProductHomotopyEquiv π sec f H hsec_proj hH_proj)⟩

end TowerPullbackAndHomotopy

end AlgebraicGeometry

end
