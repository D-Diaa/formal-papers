module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Charts
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.PuncturedAffineSpace

import TauCeti.AlgebraicGeometry.Morphisms.Proper

/-!
# The Punctured Affine Cone Bundle over Projective Space

For a commutative ring `R` and index type `ι`, this module glues the punctured affine cone
projection `puncturedConeProj R ι : 𝔸^ι_R \ {0} ⟶ ℙ(ι; R)` over `Spec R` from the standard
principal affine coordinate opens `D(Xᵢ) ⟶ D₊(Xᵢ)`. For `ι = Fin (n + 1)`, it establishes the
Laurent-polynomial local trivializations
`(R[Y₀, …, Yₙ₋₁] ⊗_R R[T, T⁻¹]) ≃ₐ[R] R[X₀, …, Xₙ][Xᵢ⁻¹]`, identifies each chart restriction of
`puncturedConeProj` with the fiber-product projection `𝔸ⁿ_R ×_{Spec R} 𝔾_{m, R} ⟶ 𝔸ⁿ_R`, proves
that `puncturedConeProj` is affine, surjective, smooth of relative dimension `1`, flat, and not an
isomorphism over nontrivial rings, proves non-properness of punctured affine space in dimension at
least `2`, and establishes universal unit-rescaling invariance on unimodular tuples.

## Main declarations

- `AlgebraicGeometry.puncturedConeOpen`, `AlgebraicGeometry.puncturedConeChartIsoSpec`,
  `AlgebraicGeometry.puncturedConeChartHom`, `AlgebraicGeometry.puncturedConeProj`,
  `AlgebraicGeometry.puncturedConeProj_preimage_coordBasicOpen`.
- `AlgebraicGeometry.coordChartAwayAlgEquiv`, `AlgebraicGeometry.coordBasicOpenIsoSpec`,
  `AlgebraicGeometry.puncturedConeLaurentAlgEquiv`,
  `AlgebraicGeometry.puncturedConeLaurentAlgEquiv_includeLeft`,
  `AlgebraicGeometry.puncturedConeProj_morphismRestrict_eq_pullback_fst`.
- `AlgebraicGeometry.instIsAffineHomPuncturedConeProj`,
  `AlgebraicGeometry.instSurjectivePuncturedConeProj`,
  `AlgebraicGeometry.instSmoothOfRelativeDimensionOnePuncturedConeProj`,
  `AlgebraicGeometry.instFlatPuncturedConeProj`,
  `AlgebraicGeometry.not_isIso_puncturedConeProj`,
  `AlgebraicGeometry.not_isProper_puncturedAffineSpace_of_nontrivial`,
  `AlgebraicGeometry.not_isProper_puncturedAffineSpace`.
- `AlgebraicGeometry.span_range_unit_smul_eq_top`,
  `AlgebraicGeometry.ofUnimodular_unit_smul_comp_puncturedConeProj`,
  `AlgebraicGeometry.nontrivial_coordProjectiveSpace_fin_two_witness`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite HomogeneousLocalization
open scoped TensorProduct Pointwise

attribute [local instance] MvPolynomial.gradedAlgebra

universe u v

namespace AlgebraicGeometry


section PuncturedConeGluing

private theorem specMap_away_range.{w} (A : Type w) [CommRing A] (f : A) :
    Set.range (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f)))) =
      ((Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv f) : Set (Spec (.of A))) := by
  rw [basicOpen_eq_of_affine]
  exact PrimeSpectrum.localization_away_comap_range (Localization.Away f) f

private theorem awayLift_comp_awayLift.{w} {A : Type w} [CommRing A]
    {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {B C : Type w} [CommRing B] [CommRing C] {f : A} {d : ℕ} (hf : f ∈ 𝒜 d)
    {φB : A →+* B} (hB : IsUnit (φB f)) {φC : A →+* C} (hC : IsUnit (φC f))
    (ψ : B →+* C) (hψ : ψ.comp φB = φC) :
    ψ.comp (Away.lift 𝒜 φB hB) = Away.lift 𝒜 φC hC := by
  ext z; obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hf z
  simp only [RingHom.comp_apply, Away.lift_mk, map_mul]
  rw [show ψ (φB a) = φC a from RingHom.congr_fun hψ a]
  congr 1; apply (hC.pow k).mul_left_inj.mp
  have hf' : ψ (φB f) = φC f := RingHom.congr_fun hψ f
  have huC : ((hC.unit ^ k : Cˣ) : C) = φC f ^ k := by
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  have huB : ψ ((hB.unit ^ k : Bˣ) : B) = φC f ^ k := by
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, map_pow, hf']
  exact (by rw [← huB, ← map_mul, Units.inv_mul, map_one] :
    ψ (((hB.unit ^ k)⁻¹ : Bˣ) : B) * φC f ^ k = 1).trans
    (by rw [← huC, Units.inv_mul] : (((hC.unit ^ k)⁻¹ : Cˣ) : C) * φC f ^ k = 1).symm

variable (R : Type (max u v)) [CommRing R] (ι : Type v)

/-- The `i`-th principal coordinate open `D(Xᵢ)` inside `TauCeti.puncturedAffineSpaceOpens R ι`. -/
noncomputable def puncturedConeOpen (i : ι) :
    (TauCeti.puncturedAffineSpaceOpens R ι : Scheme.{max u v}).Opens :=
  (TauCeti.puncturedAffineSpaceOpens R ι).ι ⁻¹ᵁ
    (Spec (.of (MvPolynomial ι R))).basicOpen
      ((Scheme.ΓSpecIso (.of (MvPolynomial ι R))).inv (MvPolynomial.X i))

/-- Unfolding equation for `puncturedConeOpen`. -/
theorem puncturedConeOpen_def (i : ι) :
    puncturedConeOpen R ι i =
      (TauCeti.puncturedAffineSpaceOpens R ι).ι ⁻¹ᵁ
        (Spec (.of (MvPolynomial ι R))).basicOpen
          ((Scheme.ΓSpecIso (.of (MvPolynomial ι R))).inv (MvPolynomial.X i)) := rfl

/-- The principal opens `puncturedConeOpen R ι i` (`i : ι`) cover the punctured affine cone. -/
theorem iSup_puncturedConeOpen : ⨆ i : ι, puncturedConeOpen R ι i = ⊤ := by
  apply le_antisymm le_top; intro p _; rw [TopologicalSpace.Opens.mem_iSup]
  let q : PrimeSpectrum (MvPolynomial ι R) := (TauCeti.puncturedAffineSpaceOpens R ι).ι p
  have hq : q ∉ PrimeSpectrum.zeroLocus (Set.range (MvPolynomial.X : ι → MvPolynomial ι R)) :=
    (TauCeti.mem_puncturedAffineSpaceOpens_iff R ι _).mp p.2
  rw [PrimeSpectrum.mem_zeroLocus, Set.not_subset] at hq
  obtain ⟨_, ⟨i, rfl⟩, hqi⟩ := hq
  exact ⟨i, by change p ∈ _ ⁻¹ᵁ _; rwa [Scheme.Hom.mem_preimage, basicOpen_eq_of_affine]⟩

private theorem range_puncturedConeOpen_ι (i : ι) :
    Set.range ((puncturedConeOpen R ι i).ι ≫ (TauCeti.puncturedAffineSpaceOpens R ι).ι) =
      Set.range (Spec.map (CommRingCat.ofHom
        (algebraMap (MvPolynomial ι R)
          (Localization.Away (MvPolynomial.X i : MvPolynomial ι R))))) := by
  rw [specMap_away_range, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Scheme.Opens.range_ι]
  ext p; simp only [Set.mem_image, SetLike.mem_coe]
  refine ⟨fun ⟨_, hq, hqp⟩ ↦ hqp ▸ hq, fun hp ↦ ⟨⟨p, ?_⟩, hp, rfl⟩⟩
  rw [TauCeti.mem_puncturedAffineSpaceOpens_iff]; intro hsub
  rw [basicOpen_eq_of_affine] at hp
  have hsub' : Set.range (MvPolynomial.X : ι → MvPolynomial ι R) ⊆
      (p : PrimeSpectrum (MvPolynomial ι R)).asIdeal := hsub
  exact hp (hsub' ⟨i, rfl⟩)

/-- Canonical isomorphism identifying `puncturedConeOpen R ι i` with
`Spec (.of (Localization.Away (MvPolynomial.X i)))`. -/
@[no_expose]
noncomputable def puncturedConeChartIsoSpec (i : ι) :
    (puncturedConeOpen R ι i : Scheme.{max u v}) ≅
      Spec (.of (Localization.Away (MvPolynomial.X i : MvPolynomial ι R))) :=
  IsOpenImmersion.isoOfRangeEq
    ((puncturedConeOpen R ι i).ι ≫ (TauCeti.puncturedAffineSpaceOpens R ι).ι)
    (Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial ι R)
        (Localization.Away (MvPolynomial.X i : MvPolynomial ι R)))))
    (range_puncturedConeOpen_ι R ι i)

@[simp, grind =]
theorem puncturedConeChartIsoSpec_hom_specMap (i : ι) :
    (puncturedConeChartIsoSpec R ι i).hom ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap (MvPolynomial ι R)
          (Localization.Away (MvPolynomial.X i : MvPolynomial ι R)))) =
      (puncturedConeOpen R ι i).ι ≫ (TauCeti.puncturedAffineSpaceOpens R ι).ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

@[simp, grind =]
theorem puncturedConeChartIsoSpec_inv_ι (i : ι) :
    (puncturedConeChartIsoSpec R ι i).inv ≫
      (puncturedConeOpen R ι i).ι ≫ (TauCeti.puncturedAffineSpaceOpens R ι).ι =
      Spec.map (CommRingCat.ofHom
        (algebraMap (MvPolynomial ι R)
          (Localization.Away (MvPolynomial.X i : MvPolynomial ι R)))) := by
  rw [Iso.inv_comp_eq, puncturedConeChartIsoSpec_hom_specMap]

/-- Local chart morphism `qᵢ : D(Xᵢ) ⟶ D₊(Xᵢ) ↪ coordProjectiveSpace R ι` induced by
`R[Xₖ]_{(Xᵢ)} ↪ R[Xₖ][Xᵢ⁻¹]`. -/
noncomputable def puncturedConeChartHom (i : ι) :
    (puncturedConeOpen R ι i : Scheme.{max u v}) ⟶ coordProjectiveSpace R ι :=
  (puncturedConeChartIsoSpec R ι i).hom ≫
    Spec.map (CommRingCat.ofHom (Away.lift (MvPolynomial.homogeneousSubmodule ι R)
      (algebraMap (MvPolynomial ι R)
        (Localization.Away (MvPolynomial.X i : MvPolynomial ι R)))
      (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X i : MvPolynomial ι R)))) ≫
    coordAwayι R ι i

/-- Unfolding equation for `puncturedConeChartHom`. -/
theorem puncturedConeChartHom_def (i : ι) :
    puncturedConeChartHom R ι i =
      (puncturedConeChartIsoSpec R ι i).hom ≫
        Spec.map (CommRingCat.ofHom (Away.lift (MvPolynomial.homogeneousSubmodule ι R)
          (algebraMap (MvPolynomial ι R)
            (Localization.Away (MvPolynomial.X i : MvPolynomial ι R)))
          (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X i : MvPolynomial ι R)))) ≫
        coordAwayι R ι i := rfl

private theorem factor_through_puncturedConeOpen {B : Type (max u v)} [CommRing B]
    {s : Spec (.of B) ⟶ (TauCeti.puncturedAffineSpaceOpens R ι : Scheme.{max u v})}
    {φ : MvPolynomial ι R →+* B}
    (hs : s ≫ (TauCeti.puncturedAffineSpaceOpens R ι).ι = Spec.map (CommRingCat.ofHom φ))
    (i : ι) (hu : IsUnit (φ (MvPolynomial.X i))) :
    ∃ t : Spec (.of B) ⟶ puncturedConeOpen R ι i,
      t ≫ (puncturedConeOpen R ι i).ι = s ∧
        t ≫ puncturedConeChartHom R ι i =
          Spec.map (CommRingCat.ofHom
            (Away.lift (MvPolynomial.homogeneousSubmodule ι R) φ hu)) ≫ coordAwayι R ι i := by
  let _ : Algebra (MvPolynomial ι R) B := φ.toAlgebra
  have hu' : IsUnit (algebraMap (MvPolynomial ι R) B (MvPolynomial.X i)) := hu
  let ψ : Localization.Away (MvPolynomial.X i : MvPolynomial ι R) →+* B :=
    IsLocalization.Away.lift (MvPolynomial.X i : MvPolynomial ι R) hu'
  have hψ : ψ.comp (algebraMap (MvPolynomial ι R) _) = φ :=
    IsLocalization.Away.lift_comp (MvPolynomial.X i : MvPolynomial ι R) hu'
  refine ⟨Spec.map (CommRingCat.ofHom ψ) ≫ (puncturedConeChartIsoSpec R ι i).inv, ?_, ?_⟩
  · rw [← cancel_mono (TauCeti.puncturedAffineSpaceOpens R ι).ι, Category.assoc, Category.assoc,
      puncturedConeChartIsoSpec_inv_ι, hs, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ]
  · rw [puncturedConeChartHom_def, Category.assoc,
      ← Category.assoc (puncturedConeChartIsoSpec R ι i).inv, Iso.inv_hom_id, Category.id_comp,
      ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
      awayLift_comp_awayLift (X_mem_homogeneousSubmodule_one R ι i)
        (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X i : MvPolynomial ι R)) hu ψ hψ]

private theorem range_pullback_puncturedConeOpen (i m : ι) :
    Set.range (pullback.fst (puncturedConeOpen R ι i).ι (puncturedConeOpen R ι m).ι ≫
      (puncturedConeOpen R ι i).ι ≫ (TauCeti.puncturedAffineSpaceOpens R ι).ι) =
      Set.range (Spec.map (CommRingCat.ofHom
        (algebraMap (MvPolynomial ι R)
          (Localization.Away (MvPolynomial.X i * MvPolynomial.X m : MvPolynomial ι R))))) := by
  rw [specMap_away_range, ← Category.assoc, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    IsOpenImmersion.range_pullback_to_base_of_left]
  simp only [Scheme.Opens.range_ι]
  ext p; simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe]
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨q, ⟨hqi, hqm⟩, rfl⟩
    have hqi' : (TauCeti.puncturedAffineSpaceOpens R ι).ι q ∈
        (Spec (.of (MvPolynomial ι R))).basicOpen
          ((Scheme.ΓSpecIso (.of (MvPolynomial ι R))).inv (MvPolynomial.X i)) := hqi
    have hqm' : (TauCeti.puncturedAffineSpaceOpens R ι).ι q ∈
        (Spec (.of (MvPolynomial ι R))).basicOpen
          ((Scheme.ΓSpecIso (.of (MvPolynomial ι R))).inv (MvPolynomial.X m)) := hqm
    rw [basicOpen_eq_of_affine] at hqi' hqm' ⊢
    exact fun hmul ↦ (((TauCeti.puncturedAffineSpaceOpens R ι).ι q :
      PrimeSpectrum (MvPolynomial ι R)).isPrime.mem_or_mem hmul).elim hqi' hqm'
  · rw [basicOpen_eq_of_affine] at hp
    have hpi : (MvPolynomial.X i : MvPolynomial ι R) ∉
        (p : PrimeSpectrum (MvPolynomial ι R)).asIdeal := fun hi ↦ hp (Ideal.mul_mem_right _ _ hi)
    have hpm : (MvPolynomial.X m : MvPolynomial ι R) ∉
        (p : PrimeSpectrum (MvPolynomial ι R)).asIdeal := fun hm ↦ hp (Ideal.mul_mem_left _ _ hm)
    have hpU : p ∈ TauCeti.puncturedAffineSpaceOpens R ι := by
      rw [TauCeti.mem_puncturedAffineSpaceOpens_iff]; intro hsub
      have hsub' : Set.range (MvPolynomial.X : ι → MvPolynomial ι R) ⊆
          (p : PrimeSpectrum (MvPolynomial ι R)).asIdeal := hsub
      exact hpi (hsub' ⟨i, rfl⟩)
    refine ⟨⟨p, hpU⟩, ⟨?_, ?_⟩, rfl⟩ <;>
      · change p ∈ (Spec (.of (MvPolynomial ι R))).basicOpen _; rwa [basicOpen_eq_of_affine]

private theorem puncturedConeChartHom_overlap (i m : ι) :
    pullback.fst (puncturedConeOpen R ι i).ι (puncturedConeOpen R ι m).ι ≫
      puncturedConeChartHom R ι i =
    pullback.snd (puncturedConeOpen R ι i).ι (puncturedConeOpen R ι m).ι ≫
      puncturedConeChartHom R ι m := by
  let L_im := Localization.Away (MvPolynomial.X i * MvPolynomial.X m : MvPolynomial ι R)
  let φ := algebraMap (MvPolynomial ι R) L_im
  let eOv : pullback (puncturedConeOpen R ι i).ι (puncturedConeOpen R ι m).ι ≅ Spec (.of L_im) :=
    IsOpenImmersion.isoOfRangeEq _ (Spec.map (CommRingCat.ofHom φ))
      (range_pullback_puncturedConeOpen R ι i m)
  let s := eOv.inv ≫ pullback.fst (puncturedConeOpen R ι i).ι (puncturedConeOpen R ι m).ι ≫
    (puncturedConeOpen R ι i).ι
  have hs : s ≫ (TauCeti.puncturedAffineSpaceOpens R ι).ι = Spec.map (CommRingCat.ofHom φ) := by
    simpa [s] using IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
  have hmul : IsUnit (φ (MvPolynomial.X i * MvPolynomial.X m)) :=
    IsLocalization.Away.algebraMap_isUnit (S := L_im) _
  rw [map_mul] at hmul
  have hui := isUnit_of_mul_isUnit_left hmul
  have hum := isUnit_of_mul_isUnit_right hmul
  obtain ⟨ti, hti1, hti2⟩ := factor_through_puncturedConeOpen R ι hs i hui
  obtain ⟨tm, htm1, htm2⟩ := factor_through_puncturedConeOpen R ι hs m hum
  have hti_eq : ti = eOv.inv ≫ pullback.fst _ _ := by
    rwa [← cancel_mono (puncturedConeOpen R ι i).ι]
  have htm_eq : tm = eOv.inv ≫ pullback.snd _ _ := by
    rw [← cancel_mono (puncturedConeOpen R ι m).ι, Category.assoc, ← pullback.condition]; exact htm1
  rw [← cancel_epi eOv.inv, ← Category.assoc, ← Category.assoc, ← hti_eq, ← htm_eq, hti2, htm2]
  exact Proj.SpecMap_awayLift_awayι_eq φ (X_mem_homogeneousSubmodule_one R ι i) Nat.one_pos
    (X_mem_homogeneousSubmodule_one R ι m) Nat.one_pos hui hum

private noncomputable abbrev puncturedConeOpenCover :
    (TauCeti.puncturedAffineSpaceOpens R ι : Scheme.{max u v}).OpenCover where
  I₀ := ι
  X i := puncturedConeOpen R ι i
  f i := (puncturedConeOpen R ι i).ι
  mem₀ := ((TauCeti.puncturedAffineSpaceOpens R ι : Scheme.{max u v}).openCoverOfIsOpenCover
    (puncturedConeOpen R ι) (iSup_puncturedConeOpen R ι)).mem₀

/-- The punctured affine cone projection
`q_{ι, R} : (TauCeti.puncturedAffineSpaceOpens R ι : Scheme) ⟶ coordProjectiveSpace R ι`
obtained by gluing `puncturedConeChartHom R ι i` across `i : ι`. -/
@[no_expose]
noncomputable def puncturedConeProj :
    (TauCeti.puncturedAffineSpaceOpens R ι : Scheme.{max u v}) ⟶ coordProjectiveSpace R ι :=
  (puncturedConeOpenCover R ι).glueMorphisms
    (puncturedConeChartHom R ι) (puncturedConeChartHom_overlap R ι)

@[simp, grind =]
theorem puncturedConeOpen_ι_puncturedConeProj (i : ι) :
    (puncturedConeOpen R ι i).ι ≫ puncturedConeProj R ι = puncturedConeChartHom R ι i :=
  (puncturedConeOpenCover R ι).ι_glueMorphisms _ _ i

private theorem comp_puncturedConeProj_of_isUnit {B : Type (max u v)} [CommRing B]
    {s : Spec (.of B) ⟶ (TauCeti.puncturedAffineSpaceOpens R ι : Scheme.{max u v})}
    {φ : MvPolynomial ι R →+* B}
    (hs : s ≫ (TauCeti.puncturedAffineSpaceOpens R ι).ι = Spec.map (CommRingCat.ofHom φ))
    (i : ι) (hu : IsUnit (φ (MvPolynomial.X i))) :
    s ≫ puncturedConeProj R ι =
      Spec.map (CommRingCat.ofHom
        (Away.lift (MvPolynomial.homogeneousSubmodule ι R) φ hu)) ≫ coordAwayι R ι i := by
  obtain ⟨t, ht1, ht2⟩ := factor_through_puncturedConeOpen R ι hs i hu
  rw [← ht1, Category.assoc, puncturedConeOpen_ι_puncturedConeProj, ht2]

/-- The punctured affine cone projection commutes with the structure morphisms to `Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem puncturedConeProj_toSpec :
    puncturedConeProj R ι ≫ coordProjectiveSpaceToSpec R ι =
      (TauCeti.puncturedAffineSpace R ι).hom := by
  refine (puncturedConeOpenCover R ι).hom_ext _ _ fun i ↦ ?_
  dsimp only [puncturedConeOpenCover, Precoverage.ZeroHypercover.toPreZeroHypercover]
  rw [reassoc_of% (puncturedConeOpen_ι_puncturedConeProj R ι i), puncturedConeChartHom_def,
    Category.assoc, Category.assoc, coordAwayι_toSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hscalar : (Away.lift (MvPolynomial.homogeneousSubmodule ι R)
      (algebraMap (MvPolynomial ι R) (Localization.Away (MvPolynomial.X i : MvPolynomial ι R)))
      (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X i : MvPolynomial ι R))).comp
      (algebraMap R _) =
      (algebraMap (MvPolynomial ι R) (Localization.Away (MvPolynomial.X i : MvPolynomial ι R))).comp
      (algebraMap R (MvPolynomial ι R)) := RingHom.ext fun r ↦
    (Away.lift_algebraMap _ _ (algebraMap R (MvPolynomial.homogeneousSubmodule ι R 0) r)).trans
      (congrArg _ (SetLike.GradeZero.coe_algebraMap _ r))
  rw [hscalar, CommRingCat.ofHom_comp, Spec.map_comp,
    reassoc_of% (puncturedConeChartIsoSpec_hom_specMap R ι i)]
  rfl

/-- Punctured affine space `TauCeti.puncturedAffineSpaceOpens R ι` is a scheme over `Spec (.of R)`
via `(TauCeti.puncturedAffineSpace R ι).hom`. -/
noncomputable instance instOverPuncturedAffineSpaceOpens :
    (TauCeti.puncturedAffineSpaceOpens R ι : Scheme.{max u v}).Over (Spec (.of R)) :=
  ⟨(TauCeti.puncturedAffineSpace R ι).hom⟩

/-- `puncturedConeProj R ι` is a morphism of `Spec (.of R)`-schemes. -/
instance instIsOverPuncturedConeProj :
    Scheme.Hom.IsOver (puncturedConeProj R ι) (Spec (.of R)) where
  comp_over := puncturedConeProj_toSpec R ι

/-- The preimage of `D₊(Xᵢ)` under `puncturedConeProj R ι` is `puncturedConeOpen R ι i`. -/
@[simp, grind =]
theorem puncturedConeProj_preimage_coordBasicOpen (i : ι) :
    puncturedConeProj R ι ⁻¹ᵁ coordBasicOpen R ι i = puncturedConeOpen R ι i := by
  ext p
  have hp_top : p ∈ (⨆ m : ι, puncturedConeOpen R ι m) := by rw [iSup_puncturedConeOpen]; trivial
  obtain ⟨m, hpm⟩ := TopologicalSpace.Opens.mem_iSup.mp hp_top
  let q : (puncturedConeOpen R ι m : Scheme.{max u v}) := ⟨p, hpm⟩
  have hqp : (puncturedConeOpen R ι m).ι q = p := rfl
  rw [← hqp]
  change q ∈ ((puncturedConeOpen R ι m).ι ⁻¹ᵁ
    (puncturedConeProj R ι ⁻¹ᵁ coordBasicOpen R ι i)) ↔
    (puncturedConeOpen R ι m).ι q ∈ puncturedConeOpen R ι i
  have haway_pre : coordAwayι R ι m ⁻¹ᵁ coordBasicOpen R ι i =
      PrimeSpectrum.basicOpen (Away.isLocalizationElem
        (X_mem_homogeneousSubmodule_one R ι m) (X_mem_homogeneousSubmodule_one R ι i)) :=
    Proj.awayι_preimage_basicOpen (MvPolynomial.homogeneousSubmodule ι R)
      (X_mem_homogeneousSubmodule_one R ι m) Nat.one_pos
      (X_mem_homogeneousSubmodule_one R ι i) Nat.one_pos
  rw [← Scheme.Hom.comp_preimage, puncturedConeOpen_ι_puncturedConeProj, puncturedConeChartHom_def,
    Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, haway_pre, Scheme.Hom.mem_preimage,
    SpecMap_preimage_basicOpen]
  let Lm := Localization.Away (MvPolynomial.X m : MvPolynomial ι R)
  let um : Lmˣ := (IsLocalization.Away.algebraMap_isUnit (S := Lm)
    (MvPolynomial.X m : MvPolynomial ι R)).unit
  have hval : Away.lift (MvPolynomial.homogeneousSubmodule ι R) (algebraMap (MvPolynomial ι R) Lm)
      (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X m : MvPolynomial ι R))
      (Away.isLocalizationElem
        (X_mem_homogeneousSubmodule_one R ι m) (X_mem_homogeneousSubmodule_one R ι i)) =
      algebraMap (MvPolynomial ι R) Lm (MvPolynomial.X i) * ((um⁻¹ : Lmˣ) : Lm) := by
    simp [Away.isLocalizationElem, um]
  let z := (puncturedConeChartIsoSpec R ι m).hom q
  have hunit_top : PrimeSpectrum.basicOpen ((um⁻¹ : Lmˣ) : Lm) = ⊤ :=
    top_unique fun r _ hmem ↦ r.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (Units.isUnit _))
  change (z : PrimeSpectrum Lm) ∈ PrimeSpectrum.basicOpen (CommRingCat.ofHom _ _) ↔ _
  rw [CommRingCat.ofHom_apply, hval, PrimeSpectrum.basicOpen_mul, hunit_top, inf_top_eq]
  have hz : Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial ι R) Lm)) z =
      (TauCeti.puncturedAffineSpaceOpens R ι).ι p := by
    change ((puncturedConeChartIsoSpec R ι m).hom ≫ Spec.map _) q = _
    rw [puncturedConeChartIsoSpec_hom_specMap]; rfl
  change _ ↔ (puncturedConeOpen R ι m).ι q ∈ (TauCeti.puncturedAffineSpaceOpens R ι).ι ⁻¹ᵁ _
  rw [hqp, Scheme.Hom.mem_preimage, basicOpen_eq_of_affine, ← hz]; rfl

end PuncturedConeGluing

section LaurentBundleStructure

variable (R : Type u) [CommRing R] (n : ℕ)

/-- Dehomogenization `R`-algebra isomorphism `R[X₀, …, Xₙ]_{(Xᵢ)} ≃ₐ[R] R[Y₀, …, Yₙ₋₁]` sending
`p / Xᵢᵐ ↦ p|_{Xᵢ = 1}` and inverse sending `Yⱼ ↦ X_{i.succAbove j} / Xᵢ`. -/
@[no_expose]
noncomputable def coordChartAwayAlgEquiv (i : Fin (n + 1)) :
    Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i) ≃ₐ[R]
      MvPolynomial (Fin n) R := by
  let hunit : IsUnit ((TauCeti.dehomogenize (R := R) i).toRingHom (MvPolynomial.X i)) := by
    change IsUnit (TauCeti.dehomogenize (R := R) i (MvPolynomial.X i))
    rw [TauCeti.dehomogenize_X, Fin.insertNth_apply_same]; exact isUnit_one
  let toMv : Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i) →ₐ[R]
      MvPolynomial (Fin n) R :=
    { toRingHom := Away.lift (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (TauCeti.dehomogenize (R := R) i).toRingHom hunit
      commutes' := fun r ↦ (Away.lift_algebraMap _ _
        (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 0) r)).trans <| by
          rw [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq]
          exact (TauCeti.dehomogenize (R := R) i).commutes r }
  let fromMv : MvPolynomial (Fin n) R →ₐ[R]
      Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i) :=
    MvPolynomial.aeval fun j : Fin n ↦
      Away.mk (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (X_mem_homogeneousSubmodule_one R (Fin (n + 1)) i) 1 (MvPolynomial.X (i.succAbove j))
        (by rw [one_smul]; exact X_mem_homogeneousSubmodule_one R (Fin (n + 1)) (i.succAbove j))
  have hu : hunit.unit = 1 := Units.ext <| (IsUnit.unit_spec _).trans <| by
    change TauCeti.dehomogenize (R := R) i (MvPolynomial.X i) = 1
    rw [TauCeti.dehomogenize_X, Fin.insertNth_apply_same]
  refine AlgEquiv.ofAlgHom toMv fromMv (MvPolynomial.algHom_ext fun j ↦ ?_) (AlgHom.ext fun z ↦ ?_)
  · change toMv (fromMv (MvPolynomial.X j)) = MvPolynomial.X j
    dsimp only [fromMv]; rw [MvPolynomial.aeval_X]; dsimp only [toMv, AlgHom.coe_mk]
    rw [Away.lift_mk, hu, one_pow, inv_one, Units.val_one, mul_one]
    exact (TauCeti.dehomogenize_X (R := R) i (i.succAbove j)).trans
      (Fin.insertNth_apply_succAbove i 1 _ j)
  · have hXi := X_mem_homogeneousSubmodule_one R (Fin (n + 1)) i
    obtain ⟨m, p, hp, rfl⟩ := Away.mk_surjective _ hXi z
    change fromMv (toMv (Away.mk _ hXi m p hp)) = Away.mk _ hXi m p hp
    have hdehom : toMv (Away.mk _ hXi m p hp) = TauCeti.dehomogenize i p := by
      dsimp only [toMv, AlgHom.coe_mk]
      rw [Away.lift_mk, hu, one_pow, inv_one, Units.val_one, mul_one]; rfl
    rw [hdehom]; dsimp only [fromMv]; rw [TauCeti.aeval_dehomogenize]
    let c : Fin (n + 1) →
        Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i) :=
      fun k ↦ Away.mk _ hXi 1 (MvPolynomial.X k)
        (by rw [one_smul]; exact X_mem_homogeneousSubmodule_one R (Fin (n + 1)) k)
    have hc_eq : i.insertNth 1 (fun j : Fin n ↦ c (i.succAbove j)) = c :=
      Fin.insertNth_eq_iff.mpr ⟨HomogeneousLocalization.val_injective
        (Submonoid.powers (MvPolynomial.X i)) <| by
          rw [HomogeneousLocalization.val_one]; dsimp only [c]
          rw [Away.val_mk, ← Localization.mk_one, Localization.mk_eq_mk_iff,
            Localization.r_iff_exists]
          exact ⟨1, by simp⟩, rfl⟩
    change MvPolynomial.aeval (i.insertNth 1 fun j ↦ c (i.succAbove j)) p = _; rw [hc_eq]
    apply HomogeneousLocalization.val_injective (Submonoid.powers (MvPolynomial.X i))
    let L := Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)
    let invXi : L := Localization.mk 1 ⟨MvPolynomial.X i, 1, pow_one _⟩
    have hcoord : (algebraMap _ L) ∘ c =
        fun k ↦ invXi * ((algebraMap (MvPolynomial (Fin (n + 1)) R) L) ∘ MvPolynomial.X) k := by
      ext k; rw [Function.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
        Function.comp_apply, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
      congr 1 <;> simp
    have hp' : p.IsHomogeneous m :=
      (MvPolynomial.mem_homogeneousSubmodule m p).mp (by simpa using hp)
    have hbase : (algebraMap (Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (MvPolynomial.X i)) L).comp (algebraMap R _) =
        (algebraMap (MvPolynomial (Fin (n + 1)) R) L).comp (algebraMap R _) :=
      (IsScalarTower.algebraMap_eq R _ L).symm.trans (IsScalarTower.algebraMap_eq R _ L)
    have hp_eval : MvPolynomial.eval₂ (algebraMap R (MvPolynomial (Fin (n + 1)) R))
        MvPolynomial.X p = p := MvPolynomial.eval₂_eta p
    rw [MvPolynomial.aeval_def, ← HomogeneousLocalization.algebraMap_apply,
      MvPolynomial.eval₂_comp_left, hbase, hcoord, hp'.eval₂_const_mul,
      ← MvPolynomial.eval₂_comp_left, hp_eval, Away.val_mk,
      ← Localization.mk_one_eq_algebraMap, Localization.mk_pow, Localization.mk_mul]
    exact congrArg₂ Localization.mk (by simp) (Subtype.ext (by simp))

@[simp, grind =]
theorem coordChartAwayAlgEquiv_symm_X (i : Fin (n + 1)) (j : Fin n) :
    (coordChartAwayAlgEquiv R n i).symm (MvPolynomial.X j) =
      Away.mk (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (X_mem_homogeneousSubmodule_one R (Fin (n + 1)) i) 1 (MvPolynomial.X (i.succAbove j))
        (by
          rw [one_smul]
          exact X_mem_homogeneousSubmodule_one R (Fin (n + 1)) (i.succAbove j)) := by
  dsimp [coordChartAwayAlgEquiv]; exact MvPolynomial.aeval_X _ j

/-- Scheme isomorphism identifying `coordBasicOpen R (Fin (n + 1)) i` with
`Spec (.of (MvPolynomial (Fin n) R))`. -/
@[no_expose]
noncomputable def coordBasicOpenIsoSpec (i : Fin (n + 1)) :
    (coordBasicOpen R (Fin (n + 1)) i : Scheme.{u}) ≅ Spec (.of (MvPolynomial (Fin n) R)) :=
  Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i)
    (X_mem_homogeneousSubmodule_one R (Fin (n + 1)) i) Nat.one_pos ≪≫
    (specRingEquivIso (coordChartAwayAlgEquiv R n i).toRingEquiv).symm

@[simp, grind =]
theorem coordBasicOpenIsoSpec_inv_ι (i : Fin (n + 1)) :
    (coordBasicOpenIsoSpec R n i).inv ≫ (coordBasicOpen R (Fin (n + 1)) i).ι =
      Spec.map (CommRingCat.ofHom (coordChartAwayAlgEquiv R n i).toRingHom) ≫
        coordAwayι R (Fin (n + 1)) i := by
  change ((specRingEquivIso (coordChartAwayAlgEquiv R n i).toRingEquiv).hom ≫
      (Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i)
        (X_mem_homogeneousSubmodule_one R (Fin (n + 1)) i) Nat.one_pos).inv) ≫
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i)).ι = _
  rw [specRingEquivIso_hom, Category.assoc]
  exact congrArg
    (Spec.map (CommRingCat.ofHom (coordChartAwayAlgEquiv R n i).toRingHom) ≫ ·)
    (Proj.basicOpenIsoSpec_inv_ι _ (MvPolynomial.X i)
      (X_mem_homogeneousSubmodule_one R (Fin (n + 1)) i) Nat.one_pos)

private theorem isUnit_tmul_T_one :
    IsUnit ((1 : MvPolynomial (Fin n) R) ⊗ₜ[R] (LaurentPolynomial.T 1 : LaurentPolynomial R)) :=
  ⟨{ val := 1 ⊗ₜ[R] LaurentPolynomial.T 1, inv := 1 ⊗ₜ[R] LaurentPolynomial.T (-1)
     val_inv := by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← LaurentPolynomial.T_add,
       add_neg_cancel, LaurentPolynomial.T_zero, Algebra.TensorProduct.one_def]
     inv_val := by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← LaurentPolynomial.T_add,
       neg_add_cancel, LaurentPolynomial.T_zero, Algebra.TensorProduct.one_def] }, rfl⟩

private noncomputable def laurentEvalAlgHom {A : Type u} [CommRing A] [Algebra R A] (u : Aˣ) :
    LaurentPolynomial R →ₐ[R] A where
  toRingHom := LaurentPolynomial.eval₂ (algebraMap R A) u
  commutes' r := by
    rw [← LaurentPolynomial.C_eq_algebraMap, RingHom.coe_mk]
    exact LaurentPolynomial.eval₂_C (algebraMap R A) u r

private theorem laurentEvalAlgHom_T_one {A : Type u} [CommRing A] [Algebra R A] (u : Aˣ) :
    laurentEvalAlgHom R u (LaurentPolynomial.T 1) = (u : A) := by
  change LaurentPolynomial.eval₂ (algebraMap R A) u (LaurentPolynomial.T 1) = (u : A)
  rw [LaurentPolynomial.eval₂_T, zpow_one]

private theorem isUnit_laurentInsert_X_self (i : Fin (n + 1)) :
    IsUnit ((MvPolynomial.aeval (R := R) (i.insertNth
      ((1 : MvPolynomial (Fin n) R) ⊗ₜ[R] (LaurentPolynomial.T 1 : LaurentPolynomial R))
      fun j : Fin n ↦ MvPolynomial.X j ⊗ₜ[R]
        (LaurentPolynomial.T 1 : LaurentPolynomial R))).toRingHom (MvPolynomial.X i)) := by
  change IsUnit (MvPolynomial.aeval (R := R) _ (MvPolynomial.X i))
  rw [MvPolynomial.aeval_X, Fin.insertNth_apply_same]; exact isUnit_tmul_T_one R n

private noncomputable def laurentChartToLoc (i : Fin (n + 1)) :
    (MvPolynomial (Fin n) R ⊗[R] LaurentPolynomial R) →ₐ[R]
      Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) :=
  Algebra.TensorProduct.lift
    (MvPolynomial.aeval fun j : Fin n ↦
      algebraMap (MvPolynomial (Fin (n + 1)) R) _ (MvPolynomial.X (i.succAbove j)) *
        IsLocalization.Away.invSelf (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R))
    (laurentEvalAlgHom R (IsLocalization.Away.algebraMap_isUnit
      (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)).unit)
    fun _ _ ↦ Commute.all _ _

private noncomputable def locToLaurentChart (i : Fin (n + 1)) :
    Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) →ₐ[R]
      (MvPolynomial (Fin n) R ⊗[R] LaurentPolynomial R) where
  toRingHom := IsLocalization.Away.lift (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)
    (isUnit_laurentInsert_X_self R n i)
  commutes' r := by
    change IsLocalization.Away.lift (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)
      (isUnit_laurentInsert_X_self R n i)
      (algebraMap (MvPolynomial (Fin (n + 1)) R) _ (MvPolynomial.C r)) = _
    rw [IsLocalization.Away.lift_eq]; exact MvPolynomial.aeval_C _ r

private theorem laurentChartToLoc_comp_locToLaurentChart (i : Fin (n + 1)) :
    (laurentChartToLoc R n i).comp (locToLaurentChart R n i) = AlgHom.id R _ := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext
    (Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R))
  change ((laurentChartToLoc R n i).toRingHom.comp
    (locToLaurentChart R n i).toRingHom).comp (algebraMap _ _) = (RingHom.id _).comp _
  rw [RingHom.comp_assoc, RingHom.id_comp,
    show (locToLaurentChart R n i).toRingHom.comp (algebraMap _ _) = _ from
      IsLocalization.Away.lift_comp (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)
        (isUnit_laurentInsert_X_self R n i)]
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (Fin.succAboveCases i ?_ fun j ↦ ?_)
  · change laurentChartToLoc R n i (MvPolynomial.aeval _ (MvPolynomial.C r)) =
      algebraMap (MvPolynomial (Fin (n + 1)) R) _ (MvPolynomial.C r)
    rw [MvPolynomial.aeval_C, AlgHom.commutes, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]
  · change laurentChartToLoc R n i (MvPolynomial.aeval _ (MvPolynomial.X i)) = _
    rw [MvPolynomial.aeval_X, Fin.insertNth_apply_same, laurentChartToLoc,
      Algebra.TensorProduct.lift_tmul, map_one, one_mul, laurentEvalAlgHom_T_one, IsUnit.unit_spec]
  · change laurentChartToLoc R n i (MvPolynomial.aeval _ (MvPolynomial.X (i.succAbove j))) = _
    rw [MvPolynomial.aeval_X, Fin.insertNth_apply_succAbove, laurentChartToLoc,
      Algebra.TensorProduct.lift_tmul, MvPolynomial.aeval_X, laurentEvalAlgHom_T_one,
      IsUnit.unit_spec, mul_assoc,
      mul_comm (IsLocalization.Away.invSelf (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)),
      IsLocalization.Away.mul_invSelf, mul_one]

private theorem locToLaurentChart_comp_laurentChartToLoc (i : Fin (n + 1)) :
    (locToLaurentChart R n i).comp (laurentChartToLoc R n i) = AlgHom.id R _ := by
  let L := Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)
  let huXi := IsLocalization.Away.algebraMap_isUnit (S := L)
    (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)
  have hX : locToLaurentChart R n i (algebraMap (MvPolynomial (Fin (n + 1)) R) L
      (MvPolynomial.X i)) = 1 ⊗ₜ[R] LaurentPolynomial.T 1 :=
    (IsLocalization.Away.lift_eq (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)
      (isUnit_laurentInsert_X_self R n i) (MvPolynomial.X i)).trans
      ((MvPolynomial.aeval_X _ i).trans (Fin.insertNth_apply_same _ _ _))
  have hinv : locToLaurentChart R n i
      (IsLocalization.Away.invSelf (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)) =
      1 ⊗ₜ[R] LaurentPolynomial.T (-1) := by
    apply (isUnit_tmul_T_one R n).mul_left_inj.mp
    rw [← hX, ← map_mul, show IsLocalization.Away.invSelf
        (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) *
          algebraMap (MvPolynomial (Fin (n + 1)) R) L (MvPolynomial.X i) = 1 by
        rw [mul_comm, IsLocalization.Away.mul_invSelf],
      map_one, hX, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← LaurentPolynomial.T_add,
      neg_add_cancel, LaurentPolynomial.T_zero, Algebra.TensorProduct.one_def]
  apply Algebra.TensorProduct.ext
  · apply MvPolynomial.algHom_ext; intro j
    change locToLaurentChart R n i (laurentChartToLoc R n i (MvPolynomial.X j ⊗ₜ[R] 1)) =
      MvPolynomial.X j ⊗ₜ[R] 1
    rw [laurentChartToLoc, Algebra.TensorProduct.lift_tmul, map_one, mul_one,
      MvPolynomial.aeval_X, map_mul, hinv]
    have hXj : locToLaurentChart R n i (algebraMap (MvPolynomial (Fin (n + 1)) R) L
        (MvPolynomial.X (i.succAbove j))) = MvPolynomial.X j ⊗ₜ[R] LaurentPolynomial.T 1 :=
      (IsLocalization.Away.lift_eq (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)
        (isUnit_laurentInsert_X_self R n i) (MvPolynomial.X (i.succAbove j))).trans
        ((MvPolynomial.aeval_X _ _).trans (Fin.insertNth_apply_succAbove i _ _ j))
    rw [hXj, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← LaurentPolynomial.T_add,
      add_neg_cancel, LaurentPolynomial.T_zero]
  · apply AddMonoidAlgebra.algHom_ext
    · intro z
      change locToLaurentChart R n i (laurentChartToLoc R n i (1 ⊗ₜ[R] LaurentPolynomial.T z)) =
        1 ⊗ₜ[R] LaurentPolynomial.T z
      let uXi : Lˣ := huXi.unit
      have hl : laurentChartToLoc R n i (1 ⊗ₜ[R] LaurentPolynomial.T z) = ((uXi ^ z : Lˣ) : L) := by
        rw [laurentChartToLoc, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        exact LaurentPolynomial.eval₂_T _ uXi z
      rw [hl]
      have hpow : ∀ (e : ℤ) (k : ℕ),
          ((1 : MvPolynomial (Fin n) R) ⊗ₜ[R] (LaurentPolynomial.T e : LaurentPolynomial R)) ^ k =
            1 ⊗ₜ[R] LaurentPolynomial.T ((k : ℤ) * e) := fun e k ↦ by
        let inclR : LaurentPolynomial R →ₐ[R] (MvPolynomial (Fin n) R ⊗[R] LaurentPolynomial R) :=
          Algebra.TensorProduct.includeRight
        change (inclR (LaurentPolynomial.T e)) ^ k = inclR (LaurentPolynomial.T ((k : ℤ) * e))
        rw [← map_pow, LaurentPolynomial.T_pow]
      rcases z with k | k
      · rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
          show (uXi : L) = algebraMap _ _ (MvPolynomial.X i) from IsUnit.unit_spec _,
          map_pow, hX, hpow 1 k, mul_one]
      · have hneg : ((uXi ^ Int.negSucc k : Lˣ) : L) = (((uXi⁻¹ : Lˣ) : L) ^ (k + 1)) := by
          rw [Int.negSucc_eq, ← Nat.cast_add_one, zpow_neg, zpow_natCast, ← inv_pow,
            Units.val_pow_eq_pow_val]
        have hu_inv : ((uXi⁻¹ : Lˣ) : L) =
            IsLocalization.Away.invSelf (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) :=
          huXi.mul_right_inj.mp
            ((IsUnit.mul_val_inv huXi).trans (IsLocalization.Away.mul_invSelf _).symm)
        rw [hneg, map_pow, hu_inv, hinv, hpow (-1) (k + 1), Int.negSucc_eq]
        congr 2; push_cast; ring
    · exact AlgHom.ext fun r ↦ (AlgHom.commutes _ r).trans (AlgHom.commutes _ r).symm

/-- Explicit `R`-algebra isomorphism
`Ψ_{n, i} : (R[Y₀, …, Yₙ₋₁] ⊗[R] R[T, T⁻¹]) ≃ₐ[R] R[X₀, …, Xₙ][Xᵢ⁻¹]` sending
`Yⱼ ⊗ 1 ↦ X_{i.succAbove j} Xᵢ⁻¹` and `1 ⊗ T ↦ Xᵢ`. -/
@[no_expose]
noncomputable def puncturedConeLaurentAlgEquiv (i : Fin (n + 1)) :
    (MvPolynomial (Fin n) R ⊗[R] LaurentPolynomial R) ≃ₐ[R]
      Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) :=
  AlgEquiv.ofAlgHom (laurentChartToLoc R n i) (locToLaurentChart R n i)
    (laurentChartToLoc_comp_locToLaurentChart R n i)
    (locToLaurentChart_comp_laurentChartToLoc R n i)

@[simp, grind =]
theorem puncturedConeLaurentAlgEquiv_tmul_X_one (i : Fin (n + 1)) (j : Fin n) :
    puncturedConeLaurentAlgEquiv R n i (MvPolynomial.X j ⊗ₜ[R] 1) =
      algebraMap (MvPolynomial (Fin (n + 1)) R) _ (MvPolynomial.X (i.succAbove j)) *
        IsLocalization.Away.invSelf (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) := by
  dsimp [puncturedConeLaurentAlgEquiv]
  change laurentChartToLoc R n i (MvPolynomial.X j ⊗ₜ[R] 1) = _
  rw [laurentChartToLoc, Algebra.TensorProduct.lift_tmul, map_one, mul_one, MvPolynomial.aeval_X]

@[simp, grind =]
theorem puncturedConeLaurentAlgEquiv_tmul_one_T (i : Fin (n + 1)) :
    puncturedConeLaurentAlgEquiv R n i (1 ⊗ₜ[R] LaurentPolynomial.T 1) =
      algebraMap (MvPolynomial (Fin (n + 1)) R) _ (MvPolynomial.X i) := by
  dsimp [puncturedConeLaurentAlgEquiv]
  change laurentChartToLoc R n i (1 ⊗ₜ[R] LaurentPolynomial.T 1) = _
  rw [laurentChartToLoc, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
    laurentEvalAlgHom_T_one, IsUnit.unit_spec]

@[simp, grind =]
theorem puncturedConeLaurentAlgEquiv_symm_X_self (i : Fin (n + 1)) :
    (puncturedConeLaurentAlgEquiv R n i).symm
        (algebraMap (MvPolynomial (Fin (n + 1)) R) _ (MvPolynomial.X i)) =
      1 ⊗ₜ[R] LaurentPolynomial.T 1 :=
  (IsLocalization.Away.lift_eq (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)
    (isUnit_laurentInsert_X_self R n i) (MvPolynomial.X i)).trans
    ((MvPolynomial.aeval_X _ i).trans (Fin.insertNth_apply_same _ _ _))

@[simp, grind =]
theorem puncturedConeLaurentAlgEquiv_symm_X_succAbove (i : Fin (n + 1)) (j : Fin n) :
    (puncturedConeLaurentAlgEquiv R n i).symm
        (algebraMap (MvPolynomial (Fin (n + 1)) R) _ (MvPolynomial.X (i.succAbove j))) =
      MvPolynomial.X j ⊗ₜ[R] LaurentPolynomial.T 1 :=
  (IsLocalization.Away.lift_eq (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)
    (isUnit_laurentInsert_X_self R n i) (MvPolynomial.X (i.succAbove j))).trans
    ((MvPolynomial.aeval_X _ _).trans (Fin.insertNth_apply_succAbove i _ _ j))

/-- `puncturedConeLaurentAlgEquiv` intertwines `Algebra.TensorProduct.includeLeft` with the
homogeneous-to-full localization map composed with `(coordChartAwayAlgEquiv R n i).symm`. -/
theorem puncturedConeLaurentAlgEquiv_includeLeft (i : Fin (n + 1)) (p : MvPolynomial (Fin n) R) :
    puncturedConeLaurentAlgEquiv R n i
        ((Algebra.TensorProduct.includeLeft :
          MvPolynomial (Fin n) R →ₐ[R]
            (MvPolynomial (Fin n) R ⊗[R] LaurentPolynomial R)) p) =
      Away.lift (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (algebraMap (MvPolynomial (Fin (n + 1)) R)
          (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)))
        (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R))
        ((coordChartAwayAlgEquiv R n i).symm p) := by
  let L := Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)
  let hu := IsLocalization.Away.algebraMap_isUnit (S := L)
    (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)
  let rhsAlg : MvPolynomial (Fin n) R →ₐ[R] L :=
    { toRingHom := (Away.lift (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (algebraMap (MvPolynomial (Fin (n + 1)) R) L) hu).comp
        (coordChartAwayAlgEquiv R n i).symm.toRingHom
      commutes' := fun r ↦ by
        change Away.lift _ _ _ ((coordChartAwayAlgEquiv R n i).symm (algebraMap R _ r)) = _
        rw [AlgEquiv.commutes]
        exact (Away.lift_algebraMap _ _
          (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 0) r)).trans
          (by rw [SetLike.GradeZero.coe_algebraMap]; rfl) }
  suffices (puncturedConeLaurentAlgEquiv R n i).toAlgHom.comp
      Algebra.TensorProduct.includeLeft = rhsAlg from AlgHom.congr_fun this p
  apply MvPolynomial.algHom_ext; intro j
  change puncturedConeLaurentAlgEquiv R n i (MvPolynomial.X j ⊗ₜ[R] 1) =
    Away.lift _ (algebraMap _ L) hu ((coordChartAwayAlgEquiv R n i).symm (MvPolynomial.X j))
  rw [puncturedConeLaurentAlgEquiv_tmul_X_one, coordChartAwayAlgEquiv_symm_X,
    Away.lift_mk, pow_one]
  congr 1
  apply hu.mul_right_inj.mp
  exact (IsLocalization.Away.mul_invSelf
    (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)).trans (IsUnit.mul_val_inv hu).symm

private theorem puncturedConeProj_morphismRestrict_eq_spec_includeLeft (i : Fin (n + 1)) :
    ((TauCeti.puncturedAffineSpaceOpens R (Fin (n + 1)) : Scheme.{u}).isoOfEq
        (puncturedConeProj_preimage_coordBasicOpen R (Fin (n + 1)) i)).inv ≫
      (puncturedConeProj R (Fin (n + 1)) ∣_ coordBasicOpen R (Fin (n + 1)) i) ≫
      (coordBasicOpenIsoSpec R n i).hom =
    (puncturedConeChartIsoSpec R (Fin (n + 1)) i).hom ≫
      Spec.map (CommRingCat.ofHom (puncturedConeLaurentAlgEquiv R n i).toRingHom) ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeft :
          MvPolynomial (Fin n) R →ₐ[R]
            (MvPolynomial (Fin n) R ⊗[R] LaurentPolynomial R)).toRingHom) := by
  rw [← cancel_mono (coordBasicOpenIsoSpec R n i).inv,
    ← cancel_mono (coordBasicOpen R (Fin (n + 1)) i).ι]
  simp only [Category.assoc]
  rw [← Category.assoc (coordBasicOpenIsoSpec R n i).hom, Iso.hom_inv_id, Category.id_comp,
    morphismRestrict_ι, Scheme.isoOfEq_inv_ι_assoc, puncturedConeOpen_ι_puncturedConeProj,
    puncturedConeChartHom_def, coordBasicOpenIsoSpec_inv_ι,
    ← Spec.map_comp_assoc, ← Spec.map_comp_assoc,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  refine congrArg ((puncturedConeChartIsoSpec R (Fin (n + 1)) i).hom ≫ ·)
    (congrArg (· ≫ coordAwayι R (Fin (n + 1)) i) (congrArg Spec.map (CommRingCat.hom_ext ?_)))
  refine RingHom.ext fun z ↦ ?_
  change Away.lift _ _ _ z = puncturedConeLaurentAlgEquiv R n i
    ((Algebra.TensorProduct.includeLeft : MvPolynomial (Fin n) R →ₐ[R] _)
      (coordChartAwayAlgEquiv R n i z))
  rw [puncturedConeLaurentAlgEquiv_includeLeft, AlgEquiv.symm_apply_apply]

/-- Over `D₊(Xᵢ) ≅ Spec R[Y₀, …, Yₙ₋₁]`, `puncturedConeProj R (Fin (n + 1)) ∣_ D₊(Xᵢ)` is
identified via `puncturedConeLaurentAlgEquiv` and `pullbackSpecIso` with the first projection
`Spec R[Y₀, …, Yₙ₋₁] ×_{Spec R} Spec R[T, T⁻¹] ⟶ Spec R[Y₀, …, Yₙ₋₁]`. -/
theorem puncturedConeProj_morphismRestrict_eq_pullback_fst (i : Fin (n + 1)) :
    (pullbackSpecIso R (MvPolynomial (Fin n) R) (LaurentPolynomial R)).hom ≫
      Spec.map (CommRingCat.ofHom (puncturedConeLaurentAlgEquiv R n i).symm.toRingHom) ≫
      (puncturedConeChartIsoSpec R (Fin (n + 1)) i).inv ≫
      ((TauCeti.puncturedAffineSpaceOpens R (Fin (n + 1)) : Scheme.{u}).isoOfEq
        (puncturedConeProj_preimage_coordBasicOpen R (Fin (n + 1)) i)).inv ≫
      (puncturedConeProj R (Fin (n + 1)) ∣_ coordBasicOpen R (Fin (n + 1)) i) ≫
      (coordBasicOpenIsoSpec R n i).hom =
    pullback.fst
      (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin n) R))))
      (Spec.map (CommRingCat.ofHom (algebraMap R (LaurentPolynomial R)))) := by
  rw [puncturedConeProj_morphismRestrict_eq_spec_includeLeft R n i, Iso.inv_hom_id_assoc]
  have heL : Spec.map (CommRingCat.ofHom (puncturedConeLaurentAlgEquiv R n i).symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (puncturedConeLaurentAlgEquiv R n i).toRingHom) = 𝟙 _ :=
    (specRingEquivIso (puncturedConeLaurentAlgEquiv R n i).toRingEquiv).inv_hom_id
  rw [reassoc_of% heL]
  exact pullbackSpecIso_hom_fst R (MvPolynomial (Fin n) R) (LaurentPolynomial R)

private theorem isStandardSmoothOfRelativeDimension_laurent :
    Algebra.IsStandardSmoothOfRelativeDimension 1 R (LaurentPolynomial R) := by
  let _ : Algebra (Polynomial R) (LaurentPolynomial R) := Polynomial.toLaurent.toAlgebra
  have : IsScalarTower R (Polynomial R) (LaurentPolynomial R) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      rw [RingHom.algebraMap_toAlgebra, Polynomial.algebraMap_eq,
        ← LaurentPolynomial.C_eq_algebraMap]
      exact (Polynomial.toLaurent_C r).symm
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 R (Polynomial R) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1)
      (MvPolynomial.finSuccEquiv R 0 |>.trans (Polynomial.mapAlgEquiv
        (MvPolynomial.isEmptyAlgEquiv R (Fin 0))))
  have : IsLocalization.Away (Polynomial.X : Polynomial R) (LaurentPolynomial R) := by
    change @IsLocalization.Away _ _ Polynomial.X (LaurentPolynomial R) _
      Polynomial.toLaurent.toAlgebra
    exact LaurentPolynomial.isLocalization
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (Polynomial R) (LaurentPolynomial R) :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away (Polynomial.X : Polynomial R)
  exact Algebra.IsStandardSmoothOfRelativeDimension.trans (n := 1) (m := 0)
    R (Polynomial R) (LaurentPolynomial R)

private theorem smoothOfRelativeDimension_spec_includeLeft :
    SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeft :
          MvPolynomial (Fin n) R →ₐ[R]
            (MvPolynomial (Fin n) R ⊗[R] LaurentPolynomial R)).toRingHom)) := by
  have := isStandardSmoothOfRelativeDimension_laurent R
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr inferInstance)

private theorem surjective_spec_includeLeft :
    Surjective (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft :
        MvPolynomial (Fin n) R →ₐ[R]
          (MvPolynomial (Fin n) R ⊗[R] LaurentPolynomial R)).toRingHom)) := by
  let sec : (MvPolynomial (Fin n) R ⊗[R] LaurentPolynomial R) →ₐ[R] MvPolynomial (Fin n) R :=
    Algebra.TensorProduct.lift (AlgHom.id R _) (laurentEvalAlgHom R 1) fun _ _ ↦ Commute.all _ _
  have hsec : sec.toRingHom.comp
      (Algebra.TensorProduct.includeLeft :
        MvPolynomial (Fin n) R →ₐ[R]
          (MvPolynomial (Fin n) R ⊗[R] LaurentPolynomial R)).toRingHom = RingHom.id _ :=
    RingHom.ext fun p ↦ by
      have h1 := Algebra.TensorProduct.lift_tmul (AlgHom.id R _) (laurentEvalAlgHom R 1)
        (fun _ _ ↦ Commute.all _ _) p 1
      rwa [AlgHom.id_apply, map_one, mul_one] at h1
  refine ⟨fun p ↦ ⟨Spec.map (CommRingCat.ofHom sec.toRingHom) p, ?_⟩⟩
  change (Spec.map (CommRingCat.ofHom sec.toRingHom) ≫ Spec.map _) p = p
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hsec, CommRingCat.ofHom_id, Spec.map_id]; rfl

private theorem not_isIso_spec_includeLeft [Nontrivial R] :
    ¬ IsIso (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft :
        MvPolynomial (Fin n) R →ₐ[R]
          (MvPolynomial (Fin n) R ⊗[R] LaurentPolynomial R)).toRingHom)) := by
  let φ : CommRingCat.of (MvPolynomial (Fin n) R) ⟶
      CommRingCat.of (MvPolynomial (Fin n) R ⊗[R] LaurentPolynomial R) :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeLeft :
      MvPolynomial (Fin n) R →ₐ[R] (MvPolynomial (Fin n) R ⊗[R] LaurentPolynomial R)).toRingHom
  intro hiso
  let ψ : CommRingCat.of (MvPolynomial (Fin n) R ⊗[R] LaurentPolynomial R) ⟶
      CommRingCat.of (MvPolynomial (Fin n) R) :=
    (Scheme.ΓSpecIso _).inv ≫ (inv (Spec.map φ)).appTop ≫ (Scheme.ΓSpecIso _).hom
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    rw [← cancel_epi (Scheme.ΓSpecIso
      (CommRingCat.of (MvPolynomial (Fin n) R ⊗[R] LaurentPolynomial R))).hom]
    dsimp [ψ]
    rw [← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp, Category.assoc,
      ← Scheme.ΓSpecIso_naturality φ, ← Category.assoc, ← Scheme.Hom.comp_appTop,
      IsIso.hom_inv_id, Scheme.Hom.id_appTop, Category.id_comp, Category.comp_id]
  obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (Fin n) R,
      (Algebra.TensorProduct.includeLeft : MvPolynomial (Fin n) R →ₐ[R] _) f =
        1 ⊗ₜ[R] LaurentPolynomial.T 1 :=
    ⟨ψ.hom _, RingHom.congr_fun (congrArg CommRingCat.Hom.hom hψφ) _⟩
  let ev0 : MvPolynomial (Fin n) R →ₐ[R] R := MvPolynomial.aeval 0
  let π : (MvPolynomial (Fin n) R ⊗[R] LaurentPolynomial R) →ₐ[R] LaurentPolynomial R :=
    Algebra.TensorProduct.lift ((Algebra.ofId R (LaurentPolynomial R)).comp ev0)
      (AlgHom.id R (LaurentPolynomial R)) fun _ _ ↦ Commute.all _ _
  have h1 : π (f ⊗ₜ[R] 1) = LaurentPolynomial.C (ev0 f) :=
    (Algebra.TensorProduct.lift_tmul ((Algebra.ofId R (LaurentPolynomial R)).comp ev0)
      (AlgHom.id R _) (fun _ _ ↦ Commute.all _ _) f 1).trans <| by
      rw [map_one, mul_one, AlgHom.comp_apply, Algebra.ofId_apply,
        LaurentPolynomial.C_eq_algebraMap]
  have h2 : π (1 ⊗ₜ[R] LaurentPolynomial.T 1) = LaurentPolynomial.T 1 :=
    (Algebra.TensorProduct.lift_tmul ((Algebra.ofId R (LaurentPolynomial R)).comp ev0)
      (AlgHom.id R _) (fun _ _ ↦ Commute.all _ _) 1 (LaurentPolynomial.T 1)).trans <| by
      rw [map_one, one_mul, AlgHom.id_apply]
  have hcoeff := congrArg (fun g : LaurentPolynomial R ↦ g.coeff 1)
    (h1.symm.trans ((congrArg π hf).trans h2))
  simp only [LaurentPolynomial.C_apply, LaurentPolynomial.T_apply,
    one_ne_zero, ↓reduceIte] at hcoeff
  exact zero_ne_one hcoeff

private theorem isIso_spec_laurentAlgEquiv (i : Fin (n + 1)) :
    IsIso (Spec.map (CommRingCat.ofHom (puncturedConeLaurentAlgEquiv R n i).toRingHom)) :=
  inferInstanceAs
    (IsIso (specRingEquivIso (puncturedConeLaurentAlgEquiv R n i).toRingEquiv).hom)

end LaurentBundleStructure

section MorphismProperties

private theorem chart_morphismProperty_of_includeLeft {R : Type u} [CommRing R] {n : ℕ}
    {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget P]
    (hP : P (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft :
        MvPolynomial (Fin n) R →ₐ[R]
          (MvPolynomial (Fin n) R ⊗[R] LaurentPolynomial R)).toRingHom))) :
    P (puncturedConeProj R (Fin (n + 1))) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top
    (coordBasicOpen R (Fin (n + 1))) (iSup_coordBasicOpen R (Fin (n + 1))) fun i ↦ ?_
  have key := puncturedConeProj_morphismRestrict_eq_spec_includeLeft R n i
  have := isIso_spec_laurentAlgEquiv R n i
  have hrhs : P ((puncturedConeChartIsoSpec R (Fin (n + 1)) i).hom ≫
      Spec.map (CommRingCat.ofHom (puncturedConeLaurentAlgEquiv R n i).toRingHom) ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeft :
          MvPolynomial (Fin n) R →ₐ[R]
            (MvPolynomial (Fin n) R ⊗[R] LaurentPolynomial R)).toRingHom)) := by
    rw [MorphismProperty.cancel_left_of_respectsIso (P := P),
      MorphismProperty.cancel_left_of_respectsIso (P := P)]
    exact hP
  rw [← key, MorphismProperty.cancel_left_of_respectsIso (P := P),
    MorphismProperty.cancel_right_of_respectsIso (P := P)] at hrhs
  exact hrhs

/-- `puncturedConeProj R (Fin (n + 1))` is an affine morphism. -/
instance instIsAffineHomPuncturedConeProj (R : Type u) [CommRing R] (n : ℕ) :
    IsAffineHom (puncturedConeProj R (Fin (n + 1))) := by
  have : IsZariskiLocalAtTarget @IsAffineHom.{u} :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ instHasAffinePropertyIsAffineHomIsAffine
  exact chart_morphismProperty_of_includeLeft (P := @IsAffineHom) inferInstance

/-- `puncturedConeProj R (Fin (n + 1))` is surjective. -/
instance instSurjectivePuncturedConeProj (R : Type u) [CommRing R] (n : ℕ) :
    Surjective (puncturedConeProj R (Fin (n + 1))) :=
  chart_morphismProperty_of_includeLeft (P := @Surjective) (surjective_spec_includeLeft R n)

/-- `puncturedConeProj R (Fin (n + 1))` is smooth of relative dimension `1`. -/
instance instSmoothOfRelativeDimensionOnePuncturedConeProj (R : Type u) [CommRing R] (n : ℕ) :
    SmoothOfRelativeDimension 1 (puncturedConeProj R (Fin (n + 1))) := by
  have := HasRingHomProperty.instIsZariskiLocalAtTarget (@SmoothOfRelativeDimension.{u} 1)
  exact chart_morphismProperty_of_includeLeft (P := @SmoothOfRelativeDimension 1)
    (smoothOfRelativeDimension_spec_includeLeft R n)

/-- `puncturedConeProj R (Fin (n + 1))` is flat. -/
instance instFlatPuncturedConeProj (R : Type u) [CommRing R] (n : ℕ) :
    Flat (puncturedConeProj R (Fin (n + 1))) := by
  have := SmoothOfRelativeDimension.smooth 1 (puncturedConeProj R (Fin (n + 1)))
  infer_instance

/-- Over any nontrivial commutative ring `R`, `puncturedConeProj R (Fin (n + 1))` is not an
isomorphism. -/
theorem not_isIso_puncturedConeProj (R : Type u) [CommRing R] [Nontrivial R] (n : ℕ) :
    ¬ IsIso (puncturedConeProj R (Fin (n + 1))) := by
  intro hiso
  have key := puncturedConeProj_morphismRestrict_eq_spec_includeLeft R n 0
  have : IsIso (puncturedConeProj R (Fin (n + 1)) ∣_ coordBasicOpen R (Fin (n + 1)) 0) :=
    inferInstance
  have := isIso_spec_laurentAlgEquiv R n 0
  have hlhs : IsIso (((TauCeti.puncturedAffineSpaceOpens R (Fin (n + 1)) : Scheme.{u}).isoOfEq
      (puncturedConeProj_preimage_coordBasicOpen R (Fin (n + 1)) 0)).inv ≫
    (puncturedConeProj R (Fin (n + 1)) ∣_ coordBasicOpen R (Fin (n + 1)) 0) ≫
    (coordBasicOpenIsoSpec R n 0).hom) := inferInstance
  rw [key] at hlhs
  have : IsIso (Spec.map (CommRingCat.ofHom (puncturedConeLaurentAlgEquiv R n 0).toRingHom) ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeft :
          MvPolynomial (Fin n) R →ₐ[R]
            (MvPolynomial (Fin n) R ⊗[R] LaurentPolynomial R)).toRingHom)) :=
    IsIso.of_isIso_comp_left (puncturedConeChartIsoSpec R (Fin (n + 1)) 0).hom _
  exact not_isIso_spec_includeLeft R n (IsIso.of_isIso_comp_left
    (Spec.map (CommRingCat.ofHom (puncturedConeLaurentAlgEquiv R n 0).toRingHom)) _)

private theorem not_isProper_openImmersion_of_line {R : Type u} [CommRing R] [Nontrivial R]
    {n : ℕ} {U : Scheme.{u}} (j : U ⟶ Spec (.of (MvPolynomial (Fin (n + 2)) R))) [IsOpenImmersion j]
    (hsub : Set.range (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := R)
      (Fin.cons Polynomial.X (Fin.cons (1 : Polynomial R) fun _ : Fin n ↦ 0))).toRingHom)) ⊆
      Set.range j) :
    ¬ IsProper (j ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin (n + 2)) R)))) := by
  intro hprop
  let v : Fin (n + 2) → Polynomial R :=
    Fin.cons Polynomial.X (Fin.cons (1 : Polynomial R) fun _ : Fin n ↦ 0)
  let s : Spec (.of (Polynomial R)) ⟶ U :=
    IsOpenImmersion.lift j
      (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := R) v).toRingHom)) hsub
  have hs_fac : s ≫ j = Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := R) v).toRingHom) :=
    IsOpenImmersion.lift_fac _ _ _
  let liftPoly : Polynomial R →ₐ[R] MvPolynomial (Fin (n + 2)) R :=
    Polynomial.aeval (MvPolynomial.X (0 : Fin (n + 2)))
  have hcomp_id : (MvPolynomial.aeval (R := R) v).comp liftPoly = AlgHom.id R (Polynomial R) :=
    Polynomial.algHom_ext <| by
      rw [AlgHom.comp_apply, AlgHom.id_apply]
      dsimp [liftPoly]
      rw [Polynomial.aeval_X, MvPolynomial.aeval_X]
      exact Fin.cons_zero _ _
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := R) v) := fun p ↦
    ⟨liftPoly p, AlgHom.congr_fun hcomp_id p⟩
  have : IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := R) v).toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ hsurj
  have : IsClosedImmersion s := by
    have : IsClosedImmersion (s ≫ j) := by rwa [hs_fac]
    exact IsClosedImmersion.of_comp s j
  have hprop_comp : IsProper (s ≫ j ≫ Spec.map (CommRingCat.ofHom
      (algebraMap R (MvPolynomial (Fin (n + 2)) R)))) :=
    MorphismProperty.comp_mem _ s _ inferInstance hprop
  have hcomp_eq : s ≫ j ≫ Spec.map (CommRingCat.ofHom
      (algebraMap R (MvPolynomial (Fin (n + 2)) R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) := by
    rw [← Category.assoc, hs_fac, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (MvPolynomial.aeval v).commutes))
  rw [hcomp_eq, IsProper.SpecMap_iff] at hprop_comp
  exact Polynomial.not_finite (RingHom.finite_algebraMap.mp hprop_comp)

/-- Over any nontrivial commutative ring `R`, `TauCeti.puncturedAffineSpace R (Fin (n + 2))` is
not proper over `Spec (.of R)`. -/
theorem not_isProper_puncturedAffineSpace_of_nontrivial (R : Type u) [CommRing R] [Nontrivial R]
    (n : ℕ) :
    ¬ IsProper ((TauCeti.puncturedAffineSpace R (Fin (n + 2))).hom) := by
  let v : Fin (n + 2) → CommAlgCat.of R (Polynomial R) :=
    Fin.cons Polynomial.X (Fin.cons (1 : Polynomial R) fun _ : Fin n ↦ 0)
  have hv : Ideal.span (Set.range v) = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨1, rfl⟩)
  have heq : (TauCeti.puncturedAffineSpace R (Fin (n + 2))).hom =
      (TauCeti.puncturedAffineSpaceOpens R (Fin (n + 2))).ι ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin (n + 2)) R))) := by
    rw [TauCeti.PuncturedAffineSpace.puncturedAffineSpace_hom]; rfl
  rw [heq]
  exact not_isProper_openImmersion_of_line
    (TauCeti.puncturedAffineSpaceOpens R (Fin (n + 2))).ι
    (TauCeti.PuncturedAffineSpace.range_specMap_aeval_subset v hv)

/-- Over any field `K` and any `n : ℕ`, `TauCeti.puncturedAffineSpace K (Fin (n + 2))` is not
proper over `Spec (.of K)` (whereas `coordProjectiveSpaceToSpec K (Fin (n + 2))` is proper). -/
theorem not_isProper_puncturedAffineSpace (K : Type u) [Field K] (n : ℕ) :
    ¬ IsProper ((TauCeti.puncturedAffineSpace K (Fin (n + 2))).hom) :=
  not_isProper_puncturedAffineSpace_of_nontrivial K n

end MorphismProperties

section ScalingInvariance

/-- Rescaling a unimodular tuple `v : ι → B` by a unit `u : Bˣ` preserves unimodularity. -/
theorem span_range_unit_smul_eq_top {B : Type*} [CommRing B] {ι : Type*} (v : ι → B)
    (hv : Ideal.span (Set.range v) = ⊤) (u : Bˣ) :
    Ideal.span (Set.range (u • v)) = ⊤ := by
  rw [Ideal.eq_top_iff_one] at hv ⊢
  have hmem : (u : B) * 1 ∈ Ideal.span (Set.range (u • v)) :=
    Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ hi ▸ Ideal.subset_span ⟨i, rfl⟩) (by simp)
      (fun x y _ _ hx hy ↦ mul_add (u : B) x y ▸ Ideal.add_mem _ hx hy)
      (fun a x _ hx ↦ by rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ a hx) hv
  rw [mul_one] at hmem; rw [← u.mul_inv]; exact Ideal.mul_mem_right _ _ hmem

private theorem iSup_specBasicOpen_of_span_eq_top {B : Type (max u v)} [CommRing B] {ι : Type v}
    (v : ι → B) (hv : Ideal.span (Set.range v) = ⊤) :
    ⨆ i : ι, (Spec (.of B)).basicOpen ((Scheme.ΓSpecIso (.of B)).inv (v i)) = ⊤ := by
  apply le_antisymm le_top; intro p _; rw [TopologicalSpace.Opens.mem_iSup]
  by_contra! hall
  have hmem : ∀ i, v i ∈ (p : PrimeSpectrum B).asIdeal := fun i ↦ by
    have h := hall i; rw [basicOpen_eq_of_affine] at h; exact not_not.mp h
  have h1 : (1 : B) ∈ (p : PrimeSpectrum B).asIdeal := by
    refine Ideal.span_le.mpr ?_ (hv ▸ Submodule.mem_top)
    rintro _ ⟨i, rfl⟩; exact hmem i
  exact (p : PrimeSpectrum B).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

/-- Universal unit-rescaling invariance: for any commutative `R`-algebra `A : CommAlgCat R`, any
unimodular tuple `v : ι → A` (`Ideal.span (Set.range v) = ⊤`), and any unit `u : Aˣ`, the
morphisms `Spec A ⟶ 𝔸^ι_R \ {0}` defined by `u • v` and `v` have equal postcompositions with
`puncturedConeProj R ι`. In particular this holds for `ι = Fin (n + 1)`. -/
theorem ofUnimodular_unit_smul_comp_puncturedConeProj (R : Type (max u v)) [CommRing R] (ι : Type v)
    {A : CommAlgCat.{max u v} R} (v : ι → A) (hv : Ideal.span (Set.range v) = ⊤) (u : Aˣ) :
    (TauCeti.PuncturedAffineSpace.ofUnimodular (u • v)
      (span_range_unit_smul_eq_top v hv u)).left ≫ puncturedConeProj R ι =
    (TauCeti.PuncturedAffineSpace.ofUnimodular v hv).left ≫ puncturedConeProj R ι := by
  let s_uv : Spec (.of A) ⟶ (TauCeti.puncturedAffineSpaceOpens R ι : Scheme.{max u v}) :=
    (TauCeti.PuncturedAffineSpace.ofUnimodular (u • v) (span_range_unit_smul_eq_top v hv u)).left
  let s_v : Spec (.of A) ⟶ (TauCeti.puncturedAffineSpaceOpens R ι : Scheme.{max u v}) :=
    (TauCeti.PuncturedAffineSpace.ofUnimodular v hv).left
  change s_uv ≫ puncturedConeProj R ι = s_v ≫ puncturedConeProj R ι
  have hs : ∀ (w : ι → A) (hw : Ideal.span (Set.range w) = ⊤),
      ((TauCeti.PuncturedAffineSpace.ofUnimodular w hw).left :
        Spec (.of A) ⟶ (TauCeti.puncturedAffineSpaceOpens R ι : Scheme.{max u v})) ≫
        (TauCeti.puncturedAffineSpaceOpens R ι).ι =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := R) w).toRingHom) := fun w hw ↦ by
    have h1 := congrArg Over.Hom.left
      (TauCeti.PuncturedAffineSpace.ofUnimodular_comp_toAffineSpace w hw)
    rwa [Over.comp_left, TauCeti.PuncturedAffineSpace.toAffineSpace_left] at h1
  have hs_v : s_v ≫ (TauCeti.puncturedAffineSpaceOpens R ι).ι =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := R) v).toRingHom) := hs v hv
  have hs_uv : s_uv ≫ (TauCeti.puncturedAffineSpaceOpens R ι).ι =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := R) (u • v)).toRingHom) := hs (u • v) _
  let Uopen (i : ι) : (Spec (.of A)).Opens :=
    (Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv (v i))
  let 𝒰 : (Spec (.of A)).OpenCover :=
    { I₀ := ι, X := fun i ↦ Uopen i, f := fun i ↦ (Uopen i).ι
      mem₀ := ((Spec (.of A)).openCoverOfIsOpenCover Uopen
        (iSup_specBasicOpen_of_span_eq_top v hv)).mem₀ }
  refine 𝒰.hom_ext _ _ fun i ↦ ?_
  dsimp only [𝒰, Precoverage.ZeroHypercover.toPreZeroHypercover]
  let Li := Localization.Away (v i)
  let isoA : (Uopen i : Scheme.{max u v}) ≅ Spec (.of Li) :=
    IsOpenImmersion.isoOfRangeEq (Uopen i).ι (Spec.map (CommRingCat.ofHom (algebraMap A Li)))
      ((Scheme.Opens.range_ι (Uopen i)).trans (specMap_away_range A (v i)).symm)
  have hisoA : isoA.inv ≫ (Uopen i).ι = Spec.map (CommRingCat.ofHom (algebraMap A Li)) :=
    IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
  rw [← cancel_epi isoA.inv, reassoc_of% hisoA, reassoc_of% hisoA]
  let φ_v : MvPolynomial ι R →+* Li :=
    (algebraMap A Li).comp (MvPolynomial.aeval (R := R) v).toRingHom
  let φ_uv : MvPolynomial ι R →+* Li :=
    (algebraMap A Li).comp (MvPolynomial.aeval (R := R) (u • v)).toRingHom
  have hfac_v : (Spec.map (CommRingCat.ofHom (algebraMap A Li)) ≫ s_v) ≫
      (TauCeti.puncturedAffineSpaceOpens R ι).ι = Spec.map (CommRingCat.ofHom φ_v) := by
    rw [Category.assoc, hs_v, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hfac_uv : (Spec.map (CommRingCat.ofHom (algebraMap A Li)) ≫ s_uv) ≫
      (TauCeti.puncturedAffineSpaceOpens R ι).ι = Spec.map (CommRingCat.ofHom φ_uv) := by
    rw [Category.assoc, hs_uv, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have huv_i : IsUnit (φ_uv (MvPolynomial.X i)) := by
    change IsUnit (algebraMap A Li (MvPolynomial.aeval (u • v) (MvPolynomial.X i)))
    rw [MvPolynomial.aeval_X, Pi.smul_apply, Units.smul_def, smul_eq_mul, map_mul]
    exact (u.isUnit.map _).mul (IsLocalization.Away.algebraMap_isUnit (v i))
  have hv_i : IsUnit (φ_v (MvPolynomial.X i)) := by
    change IsUnit (algebraMap A Li (MvPolynomial.aeval v (MvPolynomial.X i)))
    rw [MvPolynomial.aeval_X]; exact IsLocalization.Away.algebraMap_isUnit (v i)
  rw [← Category.assoc, ← Category.assoc,
    comp_puncturedConeProj_of_isUnit R ι hfac_uv i huv_i,
    comp_puncturedConeProj_of_isUnit R ι hfac_v i hv_i]
  refine congrArg (· ≫ coordAwayι R ι i) (congrArg Spec.map (CommRingCat.hom_ext ?_))
  refine Away.lift_eq_of_forall_mem φ_v φ_uv (Units.map (algebraMap A Li).toMonoidHom u)
    (fun d p hp ↦ ?_) (X_mem_homogeneousSubmodule_one R ι i) huv_i hv_i
  have hsmul : MvPolynomial.aeval (R := R) (u • v) p =
      (u ^ d : Aˣ) * MvPolynomial.aeval (R := R) v p := by
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, Units.val_pow_eq_pow_val,
      show (u • v) = fun k ↦ (u : A) * v k from funext fun k ↦ Units.smul_def u (v k)]
    exact ((MvPolynomial.mem_homogeneousSubmodule d p).mp hp).eval₂_const_mul (algebraMap R A) v u
  simp only [φ_uv, φ_v, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    hsmul, map_mul, Units.val_pow_eq_pow_val, map_pow]
  rfl

end ScalingInvariance

section Witnesses

/-- Over any nontrivial commutative ring `R`, `coordProjectiveSpace R (Fin 2)` (`ℙ¹_R`) is
nontrivial, its cone projection is smooth of relative dimension `1` and surjective yet not an
isomorphism, and the punctured plane `𝔸²_R \ {0}` is not proper over `Spec (.of R)`. -/
theorem nontrivial_coordProjectiveSpace_fin_two_witness (R : Type u) [CommRing R] [Nontrivial R] :
    Nontrivial (coordProjectiveSpace R (Fin 2)) ∧
      SmoothOfRelativeDimension 1 (puncturedConeProj R (Fin 2)) ∧
      Surjective (puncturedConeProj R (Fin 2)) ∧
      ¬ IsIso (puncturedConeProj R (Fin 2)) ∧
      IsProper (coordProjectiveSpaceToSpec R (Fin 2)) ∧
      ¬ IsProper ((TauCeti.puncturedAffineSpace R (Fin 2)).hom) := by
  refine ⟨?_, inferInstance, inferInstance, not_isIso_puncturedConeProj R 1,
    inferInstance, not_isProper_puncturedAffineSpace_of_nontrivial R 0⟩
  obtain ⟨pt⟩ := (nonempty_coordProjectiveSpace_iff R (Fin 1)).mpr ⟨inferInstance, inferInstance⟩
  let p₀ := coordHyperplaneι R 0 (1 : Fin 2) pt
  let p₁ := coordHyperplaneι R 0 (0 : Fin 2) pt
  refine ⟨⟨p₀, p₁, fun heq ↦ ?_⟩⟩
  have hp₀_in : p₀ ∈ Set.range (coordHyperplaneι R 0 (1 : Fin 2)) := ⟨pt, rfl⟩
  have hp₁_in : p₁ ∈ Set.range (coordHyperplaneι R 0 (0 : Fin 2)) := ⟨pt, rfl⟩
  rw [range_coordHyperplaneι_eq_compl_coordBasicOpen] at hp₀_in hp₁_in
  have hcov : p₀ ∈ (⨆ i : Fin 2, coordBasicOpen R (Fin 2) i) := by rw [iSup_coordBasicOpen]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hcov
  fin_cases i
  · exact hp₁_in (heq ▸ hi)
  · exact hp₀_in hi


end Witnesses

end AlgebraicGeometry
