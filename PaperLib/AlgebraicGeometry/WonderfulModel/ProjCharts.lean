module

public import PaperLib.AlgebraicGeometry.WonderfulModel.IteratedBlowup

import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality

/-!
# Flat Base Change of Saturation and Standard Projective Charts

This module proves flat base-change formulas for effective Cartier colon, saturation, and finite
intersections of quasi-coherent ideal sheaves, and constructs the `m + 1` standard polynomial
dehomogenization charts of `projectiveSpace R m` together with homogeneous-coordinate overlap
criteria and the pullback formula for `projCoordSubspaceIdealSheaf K m I` over any field `K`:

1. **Flat base change (`comap_colon_of_flat`, `comap_saturation_of_flat`,
   `comap_finset_inf_of_flat`)**: along any flat morphism of schemes `f : X ⟶ Y`, inverse image of
   quasi-coherent ideal sheaves commutes with colon division and saturation by an effective Cartier
   divisor `D : Y.IdealSheafData`, as well as with finite infima.
2. **Standard polynomial charts of projective coordinate subspaces (`projStandardChart`,
   `projStandardChart_analytificationMap_eq_iff`,
   `comap_projCoordSubspaceIdealSheaf_projStandardChart`, `mvProjIsoProjectiveSpace`)**: constructs
   the `m + 1` explicit dehomogenization open immersions
   `Spec (.of (MvPolynomial (Fin m) R)) ⟶ projectiveSpace R m`, relates them to homogeneous
   localization lifts on `Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)`, proves the
   homogeneous-ratio equality criterion on `K`-analytifications, and computes the pullback of
   `projCoordSubspaceIdealSheaf K m I` over any field `K`.

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData.comap_colon_of_flat`,
  `AlgebraicGeometry.Scheme.IdealSheafData.comap_saturation_of_flat`,
  `AlgebraicGeometry.Scheme.IdealSheafData.comap_finset_inf_of_flat`
* `AlgebraicGeometry.projStandardChart`, `AlgebraicGeometry.opensRange_projStandardChart`,
  `AlgebraicGeometry.iSup_opensRange_projStandardChart`,
  `AlgebraicGeometry.projStandardChart_preimage_basicOpen_succAbove`,
  `AlgebraicGeometry.projStandardChart_analytificationMap_eq_iff`,
  `AlgebraicGeometry.comap_projCoordSubspaceIdealSheaf_projStandardChart`
* `AlgebraicGeometry.mvProjIsoProjectiveSpace`,
  `AlgebraicGeometry.mvProjIsoProjectiveSpace_hom_over`,
  `AlgebraicGeometry.specMap_awayLift_comp_mvProjIsoProjectiveSpace`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open HomogeneousLocalization TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

/-! ### 1. Flat base change of colon, saturation, and finite intersections -/

namespace Scheme.IdealSheafData

private lemma comap_iSup_idealSheafData {X Y : Scheme.{u}} {ι : Sort*}
    (K : ι → Y.IdealSheafData) (f : X ⟶ Y) :
    (⨆ i, K i).comap f = ⨆ i, (K i).comap f := by
  refine le_antisymm ?_ (iSup_le fun i ↦ comap_mono f (le_iSup K i))
  rw [← le_map_iff_comap_le]
  exact iSup_le fun i ↦ le_map_iff_comap_le.mpr (le_iSup (fun j ↦ (K j).comap f) i)

/-- **Flat base change of effective Cartier colon ideal sheaves**
(`\label{prop:wond-flat-saturation}`): along any flat morphism `f : X ⟶ Y`, colon division by an
effective Cartier divisor `D : Y.IdealSheafData` commutes with `comap f`. -/
theorem comap_colon_of_flat {X Y : Scheme.{u}} (K : Y.IdealSheafData)
    {D : Y.IdealSheafData} (hD : D.IsEffectiveCartier) (f : X ⟶ Y) [Flat f] :
    (K.colon D).comap f = (K.comap f).colon (D.comap f) := by
  have hDf : (D.comap f).IsEffectiveCartier := hD.comap f
  apply hDf.mul_left_cancel
  calc D.comap f * (K.colon D).comap f
    _ = (D * K.colon D).comap f := (comap_mul D (K.colon D) f).symm
    _ = (K ⊓ D).comap f := by rw [← hD.inf_eq_mul_colon K]
    _ = K.comap f ⊓ D.comap f := comap_inf_of_flat K D f
    _ = D.comap f * (K.comap f).colon (D.comap f) := hDf.inf_eq_mul_colon (K.comap f)

/-- **Flat base change of effective Cartier saturation ideal sheaves**
(`\label{prop:wond-flat-saturation}`): along any flat morphism `f : X ⟶ Y`, saturation with respect
to an effective Cartier divisor `D : Y.IdealSheafData` commutes with `comap f`. -/
theorem comap_saturation_of_flat {X Y : Scheme.{u}} (K : Y.IdealSheafData)
    {D : Y.IdealSheafData} (hD : D.IsEffectiveCartier) (f : X ⟶ Y) [Flat f] :
    (K.saturation D).comap f = (K.comap f).saturation (D.comap f) := by
  have hpow (n : ℕ) : (K.colon (D ^ n)).comap f = (K.comap f).colon (D.comap f ^ n) := by
    induction n with
    | zero => rw [pow_zero, pow_zero, one_eq_top, one_eq_top, colon_top, colon_top]
    | succ n ih =>
      rw [pow_succ, pow_succ, colon_mul, colon_mul, comap_colon_of_flat _ hD f, ih]
  rw [saturation_def, saturation_def, comap_iSup_idealSheafData]
  exact iSup_congr hpow

/-- **Flat base change of finite infima of ideal sheaves**
(`\label{prop:wond-flat-saturation}`): along any flat morphism `f : X ⟶ Y`, `comap f` commutes with
`Finset.inf`. -/
theorem comap_finset_inf_of_flat {X Y : Scheme.{u}} {α : Type*}
    (s : Finset α) (J : α → Y.IdealSheafData) (f : X ⟶ Y) [Flat f] :
    (s.inf J).comap f = s.inf fun a ↦ (J a).comap f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, comap_inf_of_flat, ih]

end Scheme.IdealSheafData

/-! ### 2. Standard polynomial charts of `projectiveSpace` and coordinate subspace pullbacks -/

section ProjStandardChart

local notation3 "botHomIdeal" R:arg m:arg =>
  (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R))

private noncomputable def projChartAlgEquiv (R : Type u) [CommRing R] (m : ℕ) (i : Fin (m + 1)) :
    Away (botHomIdeal R m).quotientGrading
      (Ideal.Quotient.mk (botHomIdeal R m).toIdeal (MvPolynomial.X i)) ≃ₐ[R]
      MvPolynomial (Fin m) R :=
  ((botHomIdeal R m).awayEquivDehomogenize i).trans
    ((Ideal.quotientEquivAlgOfEq R
      (show (botHomIdeal R m).toIdeal.map (TauCeti.dehomogenize i) = ⊥ from Ideal.map_bot)).trans
      (AlgEquiv.quotientBot R (MvPolynomial (Fin m) R)))

private lemma projChartAlgEquiv_mk (R : Type u) [CommRing R] (m : ℕ) (i : Fin (m + 1))
    {d : ℕ} {p : MvPolynomial (Fin (m + 1)) R}
    (hp : Ideal.Quotient.mk (botHomIdeal R m).toIdeal p ∈
      (botHomIdeal R m).quotientGrading (d • 1)) :
    projChartAlgEquiv R m i
        (Away.mk _ ((botHomIdeal R m).mk_X_mem_quotientGrading i) d _ hp) =
      TauCeti.dehomogenize i p := by
  simp only [projChartAlgEquiv, AlgEquiv.trans_apply, HomogeneousIdeal.awayEquivDehomogenize_mk]
  exact AlgEquiv.quotientBot_mk (TauCeti.dehomogenize i p)

private lemma projChartAlgEquiv_symm_X (R : Type u) [CommRing R] (m : ℕ) (i : Fin (m + 1))
    (j : Fin m) :
    (projChartAlgEquiv R m i).symm (MvPolynomial.X j) =
      Away.mk (botHomIdeal R m).quotientGrading ((botHomIdeal R m).mk_X_mem_quotientGrading i) 1
        (Ideal.Quotient.mk (botHomIdeal R m).toIdeal (MvPolynomial.X (i.succAbove j)))
        (by simpa using (botHomIdeal R m).mk_X_mem_quotientGrading (i.succAbove j)) := by
  apply (projChartAlgEquiv R m i).injective
  rw [AlgEquiv.apply_symm_apply, projChartAlgEquiv_mk]
  simp

private noncomputable def projStandardChartRaw (R : Type u) [CommRing R] (m : ℕ)
    (i : Fin (m + 1)) :
    Spec (.of (MvPolynomial (Fin m) R)) ⟶ Proj (botHomIdeal R m).quotientGrading :=
  (specRingEquivIso (projChartAlgEquiv R m i).toRingEquiv).hom ≫
    Proj.awayι (botHomIdeal R m).quotientGrading
      (Ideal.Quotient.mk (botHomIdeal R m).toIdeal (MvPolynomial.X i))
      ((botHomIdeal R m).mk_X_mem_quotientGrading i) Nat.one_pos

private instance instIsOpenImmersionProjStandardChartRaw (R : Type u) [CommRing R] (m : ℕ)
    (i : Fin (m + 1)) : IsOpenImmersion (projStandardChartRaw R m i) :=
  IsOpenImmersion.comp (specRingEquivIso (projChartAlgEquiv R m i).toRingEquiv).hom
    (Proj.awayι (botHomIdeal R m).quotientGrading
      (Ideal.Quotient.mk (botHomIdeal R m).toIdeal (MvPolynomial.X i))
      ((botHomIdeal R m).mk_X_mem_quotientGrading i) Nat.one_pos)

/-- Canonical `i`-th polynomial affine chart open immersion
`Spec (.of (MvPolynomial (Fin m) R)) ⟶ projectiveSpace R m`
(`\label{prop:wond-proj-standard-chart}`) obtained by dehomogenizing at `X_i = 1`. -/
@[no_expose]
noncomputable def projStandardChart (R : Type u) [CommRing R] (m : ℕ) (i : Fin (m + 1)) :
    Spec (.of (MvPolynomial (Fin m) R)) ⟶ projectiveSpace R m :=
  projStandardChartRaw R m i

instance instIsOpenImmersionProjStandardChart (R : Type u) [CommRing R] (m : ℕ)
    (i : Fin (m + 1)) : IsOpenImmersion (projStandardChart R m i) :=
  inferInstanceAs (IsOpenImmersion (projStandardChartRaw R m i))

instance instIsOverProjStandardChart (R : Type u) [CommRing R] (m : ℕ) (i : Fin (m + 1)) :
    Scheme.Hom.IsOver (projStandardChart R m i) (Spec (.of R)) where
  comp_over := by
    change projStandardChartRaw R m i ≫ Proj.toSpecCoeff (botHomIdeal R m).quotientGrading =
      Spec (.of (MvPolynomial (Fin m) R)) ↘ Spec (.of R)
    dsimp only [projStandardChartRaw]
    rw [Category.assoc, Proj.awayι_toSpecCoeff, specRingEquivIso_hom, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, specOverSpec_over]
    exact congrArg Spec.map
      (CommRingCat.hom_ext (RingHom.ext (projChartAlgEquiv R m i).commutes))

/-- The open range of `projStandardChart R m i` is `projectiveSpaceBasicOpen R m i`
(`\label{prop:wond-proj-standard-chart}`). -/
@[simp, grind =]
theorem opensRange_projStandardChart (R : Type u) [CommRing R] (m : ℕ) (i : Fin (m + 1)) :
    (projStandardChart R m i).opensRange = projectiveSpaceBasicOpen R m i := by
  change (projStandardChartRaw R m i).opensRange =
    Proj.basicOpen (botHomIdeal R m).quotientGrading
      (Ideal.Quotient.mk (botHomIdeal R m).toIdeal (MvPolynomial.X i))
  dsimp only [projStandardChartRaw]
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

/-- The `m + 1` standard polynomial charts `projStandardChart R m i` cover `projectiveSpace R m`
(`\label{prop:wond-proj-standard-chart}`). -/
theorem iSup_opensRange_projStandardChart (R : Type u) [CommRing R] (m : ℕ) :
    ⨆ i : Fin (m + 1), (projStandardChart R m i).opensRange = ⊤ := by
  simp_rw [opensRange_projStandardChart]
  exact iSup_projectiveSpaceBasicOpen R m

/-- Preimage of `projectiveSpaceBasicOpen R m (i.succAbove j)` under `projStandardChart R m i`
is `PrimeSpectrum.basicOpen (MvPolynomial.X j)` (`\label{prop:wond-proj-standard-chart}`). -/
theorem projStandardChart_preimage_basicOpen_succAbove (R : Type u) [CommRing R] (m : ℕ)
    (i : Fin (m + 1)) (j : Fin m) :
    projStandardChart R m i ⁻¹ᵁ projectiveSpaceBasicOpen R m (i.succAbove j) =
      PrimeSpectrum.basicOpen (MvPolynomial.X j) := by
  let I₀ := botHomIdeal R m
  change projStandardChartRaw R m i ⁻¹ᵁ
      Proj.basicOpen I₀.quotientGrading
        (Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.X (i.succAbove j))) =
    PrimeSpectrum.basicOpen (MvPolynomial.X j)
  dsimp only [projStandardChartRaw]
  rw [Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen _ (I₀.mk_X_mem_quotientGrading i) Nat.one_pos
      (I₀.mk_X_mem_quotientGrading (i.succAbove j)) Nat.one_pos,
    specRingEquivIso_hom, SpecMap_preimage_basicOpen]
  have hval : (projChartAlgEquiv R m i)
      (Away.isLocalizationElem (I₀.mk_X_mem_quotientGrading i)
        (I₀.mk_X_mem_quotientGrading (i.succAbove j))) = MvPolynomial.X j := by
    change projChartAlgEquiv R m i
      (Away.mk I₀.quotientGrading (I₀.mk_X_mem_quotientGrading i) 1
        (Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.X (i.succAbove j)) ^ 1) _) = _
    simp only [pow_one]
    rw [projChartAlgEquiv_mk]
    simp
  change (PrimeSpectrum.basicOpen ((projChartAlgEquiv R m i) _) :
    Opens (PrimeSpectrum (MvPolynomial (Fin m) R))) = _
  rw [hval]

private noncomputable def quotEvalRingHom (K : Type u) [CommRing K] (m : ℕ)
    (z : Fin (m + 1) → K) :
    (MvPolynomial (Fin (m + 1)) K ⧸ (botHomIdeal K m).toIdeal) →+* K :=
  (MvPolynomial.aeval z).toRingHom.comp
    (RingEquiv.quotientBot (MvPolynomial (Fin (m + 1)) K)).toRingHom

private lemma quotEvalRingHom_mk (K : Type u) [CommRing K] (m : ℕ) (z : Fin (m + 1) → K)
    (p : MvPolynomial (Fin (m + 1)) K) :
    quotEvalRingHom K m z (Ideal.Quotient.mk (botHomIdeal K m).toIdeal p) =
      MvPolynomial.aeval z p := by
  change MvPolynomial.aeval z (RingEquiv.quotientBot _ (Ideal.Quotient.mk ⊥ p)) = _
  rw [RingEquiv.quotientBot_mk]

private lemma isUnit_quotEvalRingHom_self (K : Type u) [CommRing K] (m : ℕ)
    (i : Fin (m + 1)) (w : Fin m → K) :
    IsUnit (quotEvalRingHom K m (Fin.insertNth (α := fun _ ↦ K) i 1 w)
      (Ideal.Quotient.mk (botHomIdeal K m).toIdeal (MvPolynomial.X i))) := by
  rw [quotEvalRingHom_mk, MvPolynomial.aeval_X, Fin.insertNth_apply_same]
  exact isUnit_one

private lemma projStandardChart_analytificationMap_hom (K : Type u) [CommRing K] (m : ℕ)
    (i : Fin (m + 1)) (w : Fin m → K) :
    ((projStandardChart K m i).analytificationMap
      (Spec.analytificationEquivAlgHom.symm (MvPolynomial.aeval w))).hom =
      Spec.map (CommRingCat.ofHom
        (Away.lift (botHomIdeal K m).quotientGrading
          (quotEvalRingHom K m (Fin.insertNth (α := fun _ ↦ K) i 1 w))
          (isUnit_quotEvalRingHom_self K m i w))) ≫
        Proj.awayι (botHomIdeal K m).quotientGrading
          (Ideal.Quotient.mk (botHomIdeal K m).toIdeal (MvPolynomial.X i))
          ((botHomIdeal K m).mk_X_mem_quotientGrading i) Nat.one_pos := by
  let I₀ := botHomIdeal K m
  rw [Scheme.Hom.analytificationMap_hom, Spec.analytificationEquivAlgHom_symm_hom]
  change Spec.map (CommRingCat.ofHom (MvPolynomial.aeval w).toRingHom) ≫
      projStandardChartRaw K m i = _
  dsimp only [projStandardChartRaw]
  rw [specRingEquivIso_hom, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply CommRingCat.hom_ext
  ext z
  obtain ⟨d, a, ha, rfl⟩ := Away.mk_surjective _ (I₀.mk_X_mem_quotientGrading i) z
  obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp ha
  have hu : (isUnit_quotEvalRingHom_self K m i w).unit = 1 :=
    Units.ext (by
      rw [IsUnit.unit_spec, quotEvalRingHom_mk, MvPolynomial.aeval_X,
        Fin.insertNth_apply_same, Units.val_one])
  change MvPolynomial.aeval w (projChartAlgEquiv K m i _) = Away.lift _ _ _ _
  rw [projChartAlgEquiv_mk, TauCeti.aeval_dehomogenize, Away.lift_mk,
    quotEvalRingHom_mk, hu, one_pow, inv_one, Units.val_one, mul_one]

/-- **Homogeneous-ratio equality criterion for `projStandardChart` on analytifications**
(`\label{prop:wond-proj-standard-chart}`): over a field `K`, two `K`-points coming from `w` on
`projStandardChart K m i` and `u` on `projStandardChart K m k` coincide in
`(projectiveSpace K m).Analytification K` if and only if their homogeneous coordinate tuples
`Fin.insertNth i 1 w` and `Fin.insertNth k 1 u` differ by a nonzero scalar `c : K`. -/
theorem projStandardChart_analytificationMap_eq_iff {K : Type u} [Field K] {m : ℕ}
    {i k : Fin (m + 1)} {w u : Fin m → K} :
    (projStandardChart K m i).analytificationMap
        (Spec.analytificationEquivAlgHom.symm (MvPolynomial.aeval w)) =
      (projStandardChart K m k).analytificationMap
        (Spec.analytificationEquivAlgHom.symm (MvPolynomial.aeval u)) ↔
      ∃ c : K, c ≠ 0 ∧
        Fin.insertNth (α := fun _ ↦ K) i 1 w = c • Fin.insertNth (α := fun _ ↦ K) k 1 u := by
  let I₀ := botHomIdeal K m
  let z_i : Fin (m + 1) → K := Fin.insertNth (α := fun _ ↦ K) i 1 w
  let z_k : Fin (m + 1) → K := Fin.insertNth (α := fun _ ↦ K) k 1 u
  constructor
  · intro h
    have hmem : ((projStandardChart K m k).analytificationMap
        (Spec.analytificationEquivAlgHom.symm (MvPolynomial.aeval u))) ∈
        Set.range ((projStandardChart K m i).analytificationMap (K := K)) :=
      ⟨_, h⟩
    rw [(projStandardChart K m i).range_analytificationMap_of_isOpenImmersion,
      opensRange_projStandardChart, Set.mem_ofPred_eq,
      ← Scheme.Analytification.preimage_eq_top_iff_toScheme_mem] at hmem
    let fProj : Spec (.of K) ⟶ Proj I₀.quotientGrading :=
      Spec.map (CommRingCat.ofHom
        (Away.lift I₀.quotientGrading (quotEvalRingHom K m z_k)
          (isUnit_quotEvalRingHom_self K m k u))) ≫
        Proj.awayι I₀.quotientGrading (Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.X k))
          (I₀.mk_X_mem_quotientGrading k) Nat.one_pos
    have hf : (((projStandardChart K m k).analytificationMap
          (Spec.analytificationEquivAlgHom.symm (MvPolynomial.aeval u))).hom ⁻¹ᵁ
            projectiveSpaceBasicOpen K m i) =
        fProj ⁻¹ᵁ Proj.basicOpen I₀.quotientGrading
          (Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.X i)) := by
      rw [projStandardChart_analytificationMap_hom]
      rfl
    rw [hf] at hmem
    dsimp only [fProj] at hmem
    rw [Scheme.Hom.comp_preimage,
      Proj.awayι_preimage_basicOpen _ (I₀.mk_X_mem_quotientGrading k) Nat.one_pos
        (I₀.mk_X_mem_quotientGrading i) Nat.one_pos, SpecMap_preimage_basicOpen] at hmem
    let ψk := Away.lift I₀.quotientGrading (quotEvalRingHom K m z_k)
      (isUnit_quotEvalRingHom_self K m k u)
    have hval : ψk (Away.isLocalizationElem (I₀.mk_X_mem_quotientGrading k)
        (I₀.mk_X_mem_quotientGrading i)) = z_k i := by
      have hu : (isUnit_quotEvalRingHom_self K m k u).unit = 1 :=
        Units.ext (by
          rw [IsUnit.unit_spec, quotEvalRingHom_mk, MvPolynomial.aeval_X,
            Fin.insertNth_apply_same, Units.val_one])
      change Away.lift I₀.quotientGrading _ _
        (Away.mk I₀.quotientGrading (I₀.mk_X_mem_quotientGrading k) 1
          (Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.X i) ^ 1) _) = _
      rw [Away.lift_mk, pow_one, quotEvalRingHom_mk, MvPolynomial.aeval_X, hu, one_pow,
        inv_one, Units.val_one, mul_one]
    have hpt : IsLocalRing.closedPoint K ∈ PrimeSpectrum.basicOpen (z_k i) := by
      rw [← hval]
      have htop : (PrimeSpectrum.basicOpen (ψk _) : Opens (PrimeSpectrum K)) = ⊤ := hmem
      rw [htop]
      trivial
    rw [PrimeSpectrum.mem_basicOpen] at hpt
    have hki : z_k i ≠ 0 := isUnit_iff_ne_zero.mp (IsLocalRing.notMem_maximalIdeal.mp hpt)
    have hu_ki : IsUnit (quotEvalRingHom K m z_k
        (Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.X i))) := by
      rw [quotEvalRingHom_mk, MvPolynomial.aeval_X]
      exact isUnit_iff_ne_zero.mpr hki
    have hhom := congrArg Scheme.Analytification.hom h
    rw [projStandardChart_analytificationMap_hom, projStandardChart_analytificationMap_hom,
      Proj.SpecMap_awayLift_awayι_eq (quotEvalRingHom K m z_k)
        (I₀.mk_X_mem_quotientGrading k) Nat.one_pos (I₀.mk_X_mem_quotientGrading i) Nat.one_pos
        (isUnit_quotEvalRingHom_self K m k u) hu_ki] at hhom
    obtain ⟨c, hc⟩ :=
      (Proj.SpecMap_awayLift_awayι_eq_iff (quotEvalRingHom K m z_k)
        (quotEvalRingHom K m z_i) (I₀.mk_X_mem_quotientGrading i)
        hu_ki (isUnit_quotEvalRingHom_self K m i w)).mp hhom.symm
    refine ⟨c, c.ne_zero, funext fun r ↦ ?_⟩
    have hr := hc 1 (Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.X r))
      (I₀.mk_X_mem_quotientGrading r)
    rw [quotEvalRingHom_mk K m z_i, quotEvalRingHom_mk K m z_k,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X, pow_one] at hr
    simpa only [Pi.smul_apply, smul_eq_mul, z_i, z_k] using hr
  · rintro ⟨c, hc0, hrel⟩
    have hrel' : z_i = c • z_k := hrel
    have hki : z_k i ≠ 0 := by
      intro h0
      have h1 := congrFun hrel' i
      simp [z_i, h0] at h1
    have hu_ki : IsUnit (quotEvalRingHom K m z_k
        (Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.X i))) := by
      rw [quotEvalRingHom_mk, MvPolynomial.aeval_X]
      exact isUnit_iff_ne_zero.mpr hki
    ext1
    rw [projStandardChart_analytificationMap_hom, projStandardChart_analytificationMap_hom,
      Proj.SpecMap_awayLift_awayι_eq (quotEvalRingHom K m z_k)
        (I₀.mk_X_mem_quotientGrading k) Nat.one_pos (I₀.mk_X_mem_quotientGrading i) Nat.one_pos
        (isUnit_quotEvalRingHom_self K m k u) hu_ki]
    symm
    refine (Proj.SpecMap_awayLift_awayι_eq_iff (quotEvalRingHom K m z_k)
      (quotEvalRingHom K m z_i) (I₀.mk_X_mem_quotientGrading i)
      hu_ki (isUnit_quotEvalRingHom_self K m i w)).mpr ⟨Units.mk0 c hc0, fun d a ha ↦ ?_⟩
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp ha
    have hhom := (MvPolynomial.mem_homogeneousSubmodule d p).mp hp
    rw [quotEvalRingHom_mk K m z_i, quotEvalRingHom_mk K m z_k, hrel', hhom.aeval_smul,
      smul_eq_mul]
    simp

private noncomputable def quotBotToMvHom (R : Type u) [CommRing R] (m : ℕ) :
    (botHomIdeal R m).quotientGrading →+*ᵍ MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R where
  toRingHom := (AlgEquiv.quotientBot R (MvPolynomial (Fin (m + 1)) R)).toRingHom
  map_mem {d x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    change ((AlgEquiv.quotientBot R (MvPolynomial (Fin (m + 1)) R))
      (Ideal.Quotient.mk ⊥ p)).IsHomogeneous d
    rw [AlgEquiv.quotientBot_mk]
    exact (MvPolynomial.mem_homogeneousSubmodule d p).mp hp

private noncomputable def mvToQuotBotHom (R : Type u) [CommRing R] (m : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R →+*ᵍ (botHomIdeal R m).quotientGrading where
  toRingHom := (AlgEquiv.quotientBot R (MvPolynomial (Fin (m + 1)) R)).symm.toRingHom
  map_mem {_ _} hx := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ ⊥ hx

/-- Canonical `Spec (.of R)`-isomorphism between `Proj` of the standard graded polynomial ring in
`m + 1` variables and `projectiveSpace R m` (`\label{prop:wond-proj-standard-chart}`). -/
@[no_expose]
noncomputable def mvProjIsoProjectiveSpace (R : Type u) [CommRing R] (m : ℕ) :
    Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R) ≅ projectiveSpace R m :=
  Proj.mapIso (quotBotToMvHom R m) (mvToQuotBotHom R m)
    (AlgEquiv.quotientBot R (MvPolynomial (Fin (m + 1)) R)).apply_symm_apply
    (AlgEquiv.quotientBot R (MvPolynomial (Fin (m + 1)) R)).symm_apply_apply

/-- Compatibility of `(mvProjIsoProjectiveSpace R m).hom` with the structure morphisms to
`Spec (.of R)` (`\label{prop:wond-proj-standard-chart}`). -/
theorem mvProjIsoProjectiveSpace_hom_over (R : Type u) [CommRing R] (m : ℕ) :
    (mvProjIsoProjectiveSpace R m).hom ≫ (projectiveSpace R m ↘ Spec (.of R)) =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R) := by
  have hr : Function.RightInverse (mvToQuotBotHom R m) (quotBotToMvHom R m) :=
    (AlgEquiv.quotientBot R (MvPolynomial (Fin (m + 1)) R)).apply_symm_apply
  have hl : Function.LeftInverse (mvToQuotBotHom R m) (quotBotToMvHom R m) :=
    (AlgEquiv.quotientBot R (MvPolynomial (Fin (m + 1)) R)).symm_apply_apply
  change (Proj.mapIso (quotBotToMvHom R m) (mvToQuotBotHom R m) hr hl).hom ≫
      Proj.toSpecCoeff (botHomIdeal R m).quotientGrading =
    Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)
  rw [Proj.mapIso_hom]
  exact Proj.map_toSpecCoeff _ (quotBotToMvHom R m) _
    fun r ↦ Subtype.ext ((AlgEquiv.quotientBot R (MvPolynomial (Fin (m + 1)) R)).commutes r)

private lemma awayι_comp_projMap_congr {R' : CommRingCat.{u}}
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

private lemma comp_eqToHom_away_apply_one {A B σ τ : Type u} [CommRing A] [CommRing B]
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

/-- Compatibility of `Proj.awayι` and `mvProjIsoProjectiveSpace` with `projStandardChart`
(`\label{prop:wond-proj-standard-chart}`): any ring homomorphism `φ` sending `X_i ↦ 1` factors
through `projStandardChart R m i` via `φ.comp (MvPolynomial.rename i.succAbove).toRingHom`. -/
theorem specMap_awayLift_comp_mvProjIsoProjectiveSpace {R B : Type u} [CommRing R] [CommRing B]
    (m : ℕ) (i : Fin (m + 1)) (φ : MvPolynomial (Fin (m + 1)) R →+* B)
    (hφ : φ (MvPolynomial.X i) = 1) :
    Spec.map (CommRingCat.ofHom
        (Away.lift (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R) φ
          (hφ ▸ isUnit_one))) ≫
      Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R) (MvPolynomial.X i)
        (X_mem_homogeneousSubmodule_one R (Fin (m + 1)) i) Nat.one_pos ≫
      (mvProjIsoProjectiveSpace R m).hom =
      Spec.map (CommRingCat.ofHom (φ.comp (MvPolynomial.rename i.succAbove).toRingHom)) ≫
        projStandardChart R m i := by
  let I₀ := botHomIdeal R m
  have hu : IsUnit (φ (MvPolynomial.X i)) := hφ ▸ isUnit_one
  have hu_one : hu.unit = 1 := Units.ext hφ
  have hXeq : quotBotToMvHom R m (Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.X i)) =
      MvPolynomial.X i :=
    AlgEquiv.quotientBot_mk (R := R) (MvPolynomial.X i)
  have hr : Function.RightInverse (mvToQuotBotHom R m) (quotBotToMvHom R m) :=
    (AlgEquiv.quotientBot R (MvPolynomial (Fin (m + 1)) R)).apply_symm_apply
  have hl : Function.LeftInverse (mvToQuotBotHom R m) (quotBotToMvHom R m) :=
    (AlgEquiv.quotientBot R (MvPolynomial (Fin (m + 1)) R)).symm_apply_apply
  change Spec.map (CommRingCat.ofHom (Away.lift _ φ hu)) ≫
      Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R) (MvPolynomial.X i)
        (X_mem_homogeneousSubmodule_one R (Fin (m + 1)) i) Nat.one_pos ≫
      (Proj.mapIso (quotBotToMvHom R m) (mvToQuotBotHom R m) hr hl).hom =
    Spec.map (CommRingCat.ofHom (φ.comp (MvPolynomial.rename i.succAbove).toRingHom)) ≫
      projStandardChartRaw R m i
  dsimp only [projStandardChartRaw]
  rw [Proj.mapIso_hom,
    awayι_comp_projMap_congr (quotBotToMvHom R m) _
      (I₀.mk_X_mem_quotientGrading i) (X_mem_homogeneousSubmodule_one R (Fin (m + 1)) i) hXeq
      (CommRingCat.ofHom (Away.lift _ φ hu)),
    specRingEquivIso_hom,
    ← Category.assoc
      (Spec.map (CommRingCat.ofHom (φ.comp (MvPolynomial.rename i.succAbove).toRingHom))),
    ← Spec.map_comp]
  congr 2
  let L := CommRingCat.ofHom (Away.map (quotBotToMvHom R m)
      (Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.X i))) ≫
    eqToHom (congrArg (fun x ↦ CommRingCat.of
      (Away (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R) x)) hXeq) ≫
    CommRingCat.ofHom (Away.lift _ φ hu)
  have hcomp : L.hom.comp (projChartAlgEquiv R m i).symm.toRingHom =
      φ.comp (MvPolynomial.rename i.succAbove).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, AlgEquiv.coe_toRingEquiv, MvPolynomial.rename_C]
      have hcomm : (projChartAlgEquiv R m i).symm (MvPolynomial.C r) = algebraMap R _ r := by
        rw [← MvPolynomial.algebraMap_eq]
        exact (projChartAlgEquiv R m i).symm.commutes r
      have hC0 : Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.C r) ∈
          I₀.quotientGrading ((0 : ℕ) • 1) := by
        have hm :=
          (MvPolynomial.mem_homogeneousSubmodule 0 (MvPolynomial.C (σ := Fin (m + 1)) r)).mpr
            (MvPolynomial.isHomogeneous_C (Fin (m + 1)) r)
        simp only [zero_smul]
        exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ ⊥ hm
      rw [hcomm]
      change L.hom (Away.mk I₀.quotientGrading (I₀.mk_X_mem_quotientGrading i) 0
          (Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.C r)) hC0) = φ (MvPolynomial.C r)
      dsimp only [L]
      rw [comp_eqToHom_away_apply_one (quotBotToMvHom R m) (I₀.mk_X_mem_quotientGrading i)
        (X_mem_homogeneousSubmodule_one R (Fin (m + 1)) i) hXeq, CommRingCat.hom_ofHom,
        Away.lift_mk, hu_one, one_pow, inv_one, Units.val_one, mul_one]
      have hq : quotBotToMvHom R m (Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.C r)) =
          MvPolynomial.C r :=
        AlgEquiv.quotientBot_mk (R := R) (MvPolynomial.C r)
      rw [hq]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, AlgEquiv.coe_toRingEquiv, MvPolynomial.rename_X, projChartAlgEquiv_symm_X]
      dsimp only [L]
      rw [comp_eqToHom_away_apply_one (quotBotToMvHom R m) (I₀.mk_X_mem_quotientGrading i)
        (X_mem_homogeneousSubmodule_one R (Fin (m + 1)) i) hXeq, CommRingCat.hom_ofHom,
        Away.lift_mk, hu_one, pow_one, inv_one, Units.val_one, mul_one]
      have hq : quotBotToMvHom R m
          (Ideal.Quotient.mk I₀.toIdeal (MvPolynomial.X (i.succAbove j))) =
          MvPolynomial.X (i.succAbove j) :=
        AlgEquiv.quotientBot_mk (R := R) (MvPolynomial.X (i.succAbove j))
      rw [hq]
  apply CommRingCat.hom_ext
  ext z
  obtain ⟨q, rfl⟩ := (projChartAlgEquiv R m i).symm.surjective z
  have hlhs : L.hom ((projChartAlgEquiv R m i).symm q) =
      (φ.comp (MvPolynomial.rename i.succAbove).toRingHom) q :=
    RingHom.congr_fun hcomp q
  change L.hom ((projChartAlgEquiv R m i).symm q) =
    (φ.comp (MvPolynomial.rename i.succAbove).toRingHom)
      ((projChartAlgEquiv R m i) ((projChartAlgEquiv R m i).symm q))
  rw [AlgEquiv.apply_symm_apply]
  exact hlhs

private lemma mvPolynomial_sub_rename_aeval_mem_coordIdeal {K : Type u} [CommRing K] {m : ℕ}
    (I' : Finset (Fin m)) (p : MvPolynomial (Fin m) K) :
    let ι := (MvPolynomial.rename (Subtype.val : {j : Fin m // j ∉ I'} → Fin m)).toRingHom
    let q := (MvPolynomial.aeval fun j : Fin m ↦
      if hj : j ∉ I' then MvPolynomial.X (R := K) ⟨j, hj⟩ else 0).toRingHom
    p - ι (q p) ∈ affineCoordSubspaceIdeal K I' := by
  intro ι q
  induction p using MvPolynomial.induction_on with
  | C r =>
    have hq : ι (q (MvPolynomial.C r)) = MvPolynomial.C r := by
      simp [ι, q]
    rw [hq, sub_self]
    exact Ideal.zero_mem _
  | add f g hf hg =>
    have heq : (f + g) - ι (q (f + g)) = (f - ι (q f)) + (g - ι (q g)) := by
      simp only [map_add]
      ring
    rw [heq]
    exact Ideal.add_mem _ hf hg
  | mul_X f j hf =>
    by_cases hj : j ∉ I'
    · have hjX : ι (q (MvPolynomial.X j)) = MvPolynomial.X j := by
        simp [ι, q, hj]
      have heq : f * MvPolynomial.X j - ι (q (f * MvPolynomial.X j)) =
          (f - ι (q f)) * MvPolynomial.X j := by
        rw [map_mul, map_mul, hjX, sub_mul]
      rw [heq]
      exact Ideal.mul_mem_right _ _ hf
    · rw [not_not] at hj
      have hj0 : ι (q (MvPolynomial.X j)) = 0 := by
        have hnot : ¬ j ∉ I' := not_not.mpr hj
        simp [ι, q, hnot]
      rw [map_mul, map_mul, hj0, mul_zero, sub_zero]
      exact Ideal.mul_mem_left _ f (X_mem_affineCoordSubspaceIdeal hj)

private lemma ker_eq_affineCoordSubspaceIdeal_of_surjective_domain {K : Type u} [Field K] {m : ℕ}
    (I' : Finset (Fin m))
    (ψ : MvPolynomial (Fin m) K →+* MvPolynomial {j : Fin m // j ∉ I'} K)
    (hsurj : Function.Surjective ψ)
    (hvan : ∀ j ∈ I', ψ (MvPolynomial.X j) = 0) :
    RingHom.ker ψ = affineCoordSubspaceIdeal K I' := by
  let D := MvPolynomial {j : Fin m // j ∉ I'} K
  let ι : D →+* MvPolynomial (Fin m) K :=
    (MvPolynomial.rename (Subtype.val : {j : Fin m // j ∉ I'} → Fin m)).toRingHom
  let q : MvPolynomial (Fin m) K →+* D :=
    (MvPolynomial.aeval fun j : Fin m ↦
      if hj : j ∉ I' then MvPolynomial.X (R := K) ⟨j, hj⟩ else 0).toRingHom
  have hle : affineCoordSubspaceIdeal K I' ≤ RingHom.ker ψ := by
    rw [affineCoordSubspaceIdeal_def, Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact hvan j hj
  have hfac (p : MvPolynomial (Fin m) K) : ψ p = (ψ.comp ι) (q p) := by
    have hmem : p - ι (q p) ∈ RingHom.ker ψ :=
      hle (mvPolynomial_sub_rename_aeval_mem_coordIdeal I' p)
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hmem
    exact hmem
  have hend_surj : Function.Surjective (ψ.comp ι) := fun y ↦ by
    obtain ⟨p, rfl⟩ := hsurj y
    exact ⟨q p, (hfac p).symm⟩
  have hend_inj : Function.Injective (ψ.comp ι) := by
    refine (injective_iff_map_eq_zero (ψ.comp ι)).mpr fun r hr ↦ ?_
    by_contra hr0
    have hr_reg : r ∈ nonZeroDivisors D := mem_nonZeroDivisors_of_ne_zero hr0
    have hdim_le :=
      ringKrullDim_succ_le_of_surjective (ψ.comp ι) hend_surj hr_reg (RingHom.mem_ker.mpr hr)
    have hdim_eq : ringKrullDim D = (Nat.card {j : Fin m // j ∉ I'} : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
        ringKrullDim_eq_zero_of_field K, zero_add]
    rw [hdim_eq] at hdim_le
    norm_cast at hdim_le
    omega
  refine le_antisymm (fun p hp ↦ ?_) hle
  rw [RingHom.mem_ker, hfac p] at hp
  have hqp : q p = 0 := hend_inj (hp.trans (map_zero _).symm)
  have hsub := mvPolynomial_sub_rename_aeval_mem_coordIdeal I' p
  change p - ι (q p) ∈ affineCoordSubspaceIdeal K I' at hsub
  rwa [hqp, map_zero, sub_zero] at hsub

private lemma dehomogenize_coordSubspaceHomogeneousIdeal (R : Type u) [CommRing R] {m : ℕ}
    {I : Finset (Fin (m + 1))} {i : Fin (m + 1)} (hi : i ∉ I) :
    (coordSubspaceHomogeneousIdeal R I).toIdeal.map (TauCeti.dehomogenize i).toRingHom =
      affineCoordSubspaceIdeal R (Finset.univ.filter fun j : Fin m ↦ i.succAbove j ∈ I) := by
  rw [coordSubspaceHomogeneousIdeal_def, affineCoordSubspaceIdeal_def, Ideal.map_span]
  congr 1
  ext p
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
  have hdehom (j : Fin m) :
      (TauCeti.dehomogenize (R := R) i).toRingHom (MvPolynomial.X (i.succAbove j)) =
        MvPolynomial.X j := by
    change TauCeti.dehomogenize (R := R) i (MvPolynomial.X (i.succAbove j)) = MvPolynomial.X j
    simp
  constructor
  · rintro ⟨_, ⟨k, hkI, rfl⟩, rfl⟩
    have hki : k ≠ i := fun h ↦ hi (h ▸ hkI)
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
    exact ⟨j, hkI, (hdehom j).symm⟩
  · rintro ⟨j, hjI, rfl⟩
    exact ⟨MvPolynomial.X (i.succAbove j), ⟨i.succAbove j, hjI, rfl⟩, hdehom j⟩

private noncomputable def quotientAffineCoordSubspaceEquiv {R : Type u} [CommRing R] {m : ℕ}
    (I' : Finset (Fin m)) :
    (MvPolynomial (Fin m) R ⧸ affineCoordSubspaceIdeal R I') ≃+*
      MvPolynomial {j : Fin m // j ∉ I'} R :=
  let q : MvPolynomial (Fin m) R →+* MvPolynomial {j : Fin m // j ∉ I'} R :=
    (MvPolynomial.aeval fun j : Fin m ↦
      if hj : j ∉ I' then MvPolynomial.X (R := R) ⟨j, hj⟩ else 0).toRingHom
  let ι : MvPolynomial {j : Fin m // j ∉ I'} R →+* MvPolynomial (Fin m) R :=
    (MvPolynomial.rename (Subtype.val : {j : Fin m // j ∉ I'} → Fin m)).toRingHom
  have hle : affineCoordSubspaceIdeal R I' ≤ RingHom.ker q := by
    rw [affineCoordSubspaceIdeal_def, Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hj' : ¬ j ∉ I' := not_not.mpr hj
    simp [q, hj']
  have hq_comp_ι : q.comp ι = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun r ↦ by simp [q, ι]) fun ⟨j, hj⟩ ↦ ?_
    simp [q, ι, hj]
  RingEquiv.ofRingHom
    (Ideal.Quotient.lift (affineCoordSubspaceIdeal R I') q hle)
    ((Ideal.Quotient.mk (affineCoordSubspaceIdeal R I')).comp ι)
    (RingHom.ext fun x ↦ DFunLike.congr_fun hq_comp_ι x)
    (Ideal.Quotient.ringHom_ext (RingHom.ext fun p ↦ by
      simp only [RingHom.comp_apply, RingHom.id_apply]
      exact (Ideal.Quotient.eq.mpr (mvPolynomial_sub_rename_aeval_mem_coordIdeal I' p)).symm))

/-- **Pullback of projective coordinate subspace ideal sheaves to standard polynomial charts**
(`\label{prop:wond-proj-standard-chart}`): over any field `K`, pulling back
`projCoordSubspaceIdealSheaf K m I` along `projStandardChart K m i` yields `⊤` if `i ∈ I`, and
`affineCoordSubspaceIdealSheaf K m (Finset.univ.filter fun j ↦ i.succAbove j ∈ I)` if `i ∉ I`. -/
theorem comap_projCoordSubspaceIdealSheaf_projStandardChart (K : Type u) [Field K] (m : ℕ)
    (I : Finset (Fin (m + 1))) (i : Fin (m + 1)) :
    (projCoordSubspaceIdealSheaf K m I).comap (projStandardChart K m i) =
      if i ∈ I then ⊤
      else affineCoordSubspaceIdealSheaf K m
        (Finset.univ.filter fun j : Fin m ↦ i.succAbove j ∈ I) := by
  split_ifs with hi
  · rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap, eq_bot_iff]
    intro q hq
    change projStandardChart K m i q ∈ (projCoordSubspaceIdealSheaf K m I).support at hq
    have hsupp : ((projCoordSubspaceIdealSheaf K m I).support : Set (projectiveSpace K m)) =
        Set.range (projCoordSubspaceι K m I) := by
      rw [projCoordSubspaceIdealSheaf_def, Scheme.Hom.support_ker,
        (projCoordSubspaceι K m I).isClosedEmbedding.isClosed_range.closure_eq]
    rw [← SetLike.mem_coe, hsupp] at hq
    obtain ⟨y, hy⟩ := hq
    have hq_mem : projStandardChart K m i q ∈ projectiveSpaceBasicOpen K m i := by
      rw [← opensRange_projStandardChart]
      exact ⟨q, rfl⟩
    have hy_mem : y ∈ projCoordSubspaceι K m I ⁻¹ᵁ projectiveSpaceBasicOpen K m i := by
      change projCoordSubspaceι K m I y ∈ projectiveSpaceBasicOpen K m i
      rw [hy]
      exact hq_mem
    rw [projCoordSubspaceι_preimage_projectiveSpaceBasicOpen] at hy_mem
    have hzero : Ideal.Quotient.mk (coordSubspaceHomogeneousIdeal K I).toIdeal (MvPolynomial.X i) =
        0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (X_mem_coordSubspaceHomogeneousIdeal hi)
    rw [hzero] at hy_mem
    change y ∈ Proj.basicOpen _ (0 : _) at hy_mem
    simp at hy_mem
  · let J := coordSubspaceHomogeneousIdeal K I
    let I' : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ i.succAbove j ∈ I
    let U : (projectiveSpace K m).Opens := projectiveSpaceBasicOpen K m i
    let f := projCoordSubspaceι K m I
    have hpbU : IsPullback (f ∣_ U) (f ⁻¹ᵁ U).ι U.ι f := isPullback_morphismRestrict f U
    let eChart : Spec (.of (MvPolynomial (Fin m) K)) ≅ U.toScheme :=
      (projStandardChart K m i).isoOpensRange ≪≫
        (projectiveSpace K m).isoOfEq (opensRange_projStandardChart K m i)
    have heChart : eChart.hom ≫ U.ι = projStandardChart K m i := by
      dsimp only [eChart]
      rw [Iso.trans_hom, Category.assoc, Scheme.isoOfEq_hom_ι, Scheme.Hom.isoOpensRange_hom_ι]
    have hker_comap : (projCoordSubspaceIdealSheaf K m I).comap (projStandardChart K m i) =
        ((f ∣_ U) ≫ eChart.inv).ker := by
      have hpb' : IsPullback ((f ∣_ U) ≫ eChart.inv) (f ⁻¹ᵁ U).ι
          (projStandardChart K m i) f := by
        refine hpbU.of_iso (Iso.refl _) eChart.symm (Iso.refl _) (Iso.refl _)
          (by simp) (by simp) ?_ (by simp)
        rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp]
        exact heChart
      rw [projCoordSubspaceIdealSheaf_def, ← hpb'.isoPullback_hom_fst,
        Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
    let V : (Proj J.quotientGrading).Opens :=
      Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X i))
    have hpre_eq : f ⁻¹ᵁ U = V := projCoordSubspaceι_preimage_projectiveSpaceBasicOpen K m I i
    let eDehom : Away J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X i)) ≃+*
        MvPolynomial {j : Fin m // j ∉ I'} K :=
      (J.awayEquivDehomogenize i).toRingEquiv.trans
        ((Ideal.quotientEquivAlgOfEq K
          (dehomogenize_coordSubspaceHomogeneousIdeal K hi)).toRingEquiv.trans
          (quotientAffineCoordSubspaceEquiv I'))
    let eSource : Spec (.of (MvPolynomial {j : Fin m // j ∉ I'} K)) ≅ (f ⁻¹ᵁ U).toScheme :=
      specRingEquivIso eDehom ≪≫
        (Proj.basicOpenIsoSpec J.quotientGrading
          (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X i))
          (J.mk_X_mem_quotientGrading i) Nat.one_pos).symm ≪≫
        (Proj J.quotientGrading).isoOfEq hpre_eq.symm
    let h : Spec (.of (MvPolynomial {j : Fin m // j ∉ I'} K)) ⟶
        Spec (.of (MvPolynomial (Fin m) K)) :=
      eSource.hom ≫ (f ∣_ U) ≫ eChart.inv
    have hh_closed : IsClosedImmersion h := by
      dsimp only [h]
      have : IsClosedImmersion (f ∣_ U) := MorphismProperty.of_isPullback hpbU.flip inferInstance
      have : IsClosedImmersion ((f ∣_ U) ≫ eChart.inv) :=
        IsClosedImmersion.comp (f ∣_ U) eChart.inv
      exact IsClosedImmersion.comp eSource.hom ((f ∣_ U) ≫ eChart.inv)
    have hker_h : h.ker = (projCoordSubspaceIdealSheaf K m I).comap (projStandardChart K m i) := by
      dsimp only [h]
      rw [Scheme.Hom.ker_comp_of_isIso, hker_comap]
    let A := MvPolynomial (Fin m) K
    let B := MvPolynomial {j : Fin m // j ∉ I'} K
    let φ : CommRingCat.of A ⟶ CommRingCat.of B := (Spec.fullyFaithful.preimage h).unop
    have hh_eq_spec : Spec.map φ = h := Spec.fullyFaithful.map_preimage h
    have hφ_eq : φ =
        (Scheme.ΓSpecIso (.of A)).inv ≫ (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso (.of B)).hom := by
      rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    have hφ_surj : Function.Surjective φ.hom := by
      rw [hφ_eq, hh_eq_spec]
      exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of B)).hom).2.comp
        (((IsClosedImmersion.isAffine_surjective_of_isAffine h).2).comp
          (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv).2)
    have hφ_van : ∀ j ∈ I', φ.hom (MvPolynomial.X j) = 0 := by
      intro j hj
      have hjI : i.succAbove j ∈ I := (Finset.mem_filter.mp hj).2
      have hcomm_proj : h ≫ projStandardChart K m i = eSource.hom ≫ (f ⁻¹ᵁ U).ι ≫ f := by
        dsimp only [h]
        rw [Category.assoc, Category.assoc, (Iso.inv_comp_eq eChart).mpr heChart.symm,
          morphismRestrict_ι]
      have hpre_bot : (h ≫ projStandardChart K m i) ⁻¹ᵁ
          projectiveSpaceBasicOpen K m (i.succAbove j) = ⊥ := by
        rw [hcomm_proj, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage]
        have hf_bot : f ⁻¹ᵁ projectiveSpaceBasicOpen K m (i.succAbove j) = ⊥ := by
          rw [projCoordSubspaceι_preimage_projectiveSpaceBasicOpen]
          have h0 : Ideal.Quotient.mk J.toIdeal (MvPolynomial.X (i.succAbove j)) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (X_mem_coordSubspaceHomogeneousIdeal hjI)
          rw [h0]
          simp
        rw [hf_bot]
        rfl
      rw [Scheme.Hom.comp_preimage, projStandardChart_preimage_basicOpen_succAbove,
        ← hh_eq_spec, SpecMap_preimage_basicOpen] at hpre_bot
      exact ((PrimeSpectrum.basicOpen_eq_bot_iff _).mp hpre_bot).eq_zero
    have hker_φ : RingHom.ker φ.hom = affineCoordSubspaceIdeal K I' :=
      ker_eq_affineCoordSubspaceIdeal_of_surjective_domain I' φ.hom hφ_surj hφ_van
    rw [← hker_h, ← hh_eq_spec, Scheme.Hom.ker_Spec_map, hker_φ, affineCoordSubspaceIdealSheaf_def]

end ProjStandardChart

end AlgebraicGeometry

end
