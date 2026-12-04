module

public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.PartialMap
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic

/-!
# Relative Domain of Definition and Partial Morphisms for Relative `Proj`

An arbitrary morphism `φ : B ⟶ A` of `ℕ`-graded quasi-coherent `𝒪_X`-algebras need not satisfy the
unradicalized ideal condition `A(U)_+ ≤ φ_U(B(U)_+) A(U)` on affine opens `U ⊆ X`. This module
constructs the Zariski open **relative domain of definition** `relativeProjDomainOpen φ ⊆ Proj_X(A)`
and the **partial relative projective morphism**
`relativeProjPartialMap φ : (relativeProjDomainOpen φ).toScheme ⟶ Proj_X(B)` glued across affine
opens `U ⊆ X`, together with its chart preimage identity, uniqueness, base compatibility,
global-domain `iff` criterion, and bundled `GradedQuasicoherentAlgebra` API.

## Main declarations

- `CategoryTheory.CommMon.relativeProjDomainOpen`,
  `CategoryTheory.CommMon.relativeProjDomainOpen_def`,
  `CategoryTheory.CommMon.relativeProjCover_f_preimage_relativeProjDomainOpen`,
  `CategoryTheory.CommMon.relativeProjDomainOpen_eq_top_iff`: relative domain of definition, chart
  preimage identity, and global-domain `iff` criterion.
- `CategoryTheory.CommMon.relativeProjDomainChart`,
  `CategoryTheory.CommMon.relativeProjDomainChart_def`,
  `CategoryTheory.CommMon.relativeProjDomainChart_ι`,
  `CategoryTheory.CommMon.isOpenImmersion_relativeProjDomainChart`,
  `CategoryTheory.CommMon.relativeProjDomainOpenCover`,
  `CategoryTheory.CommMon.relativeProjPartialMap`,
  `CategoryTheory.CommMon.relativeProjDomainChart_relativeProjPartialMap`,
  `CategoryTheory.CommMon.relativeProjPartialMap_unique`,
  `CategoryTheory.CommMon.relativeProjPartialMap_relativeProjToBase`: affine domain charts, open
  cover, partial relative projective morphism, uniqueness, and base compatibility.
- `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.relativeProjDomainOpen`,
  `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.relativeProjPartialMap`:
  `GradedQuasicoherentAlgebra` API.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe u

/-! ### Private Pure Graded-Ring and Gluing Helpers -/

section Helpers

variable {A₁ A₂ B₁ B₂ σ₁ σ₂ τ₁ τ₂ : Type u}
  [CommRing A₁] [CommRing A₂] [CommRing B₁] [CommRing B₂]
  [SetLike σ₁ A₁] [AddSubgroupClass σ₁ A₁] [SetLike σ₂ A₂] [AddSubgroupClass σ₂ A₂]
  [SetLike τ₁ B₁] [AddSubgroupClass τ₁ B₁] [SetLike τ₂ B₂] [AddSubgroupClass τ₂ B₂]
  {𝒜₁ : ℕ → σ₁} {𝒜₂ : ℕ → σ₂} {ℬ₁ : ℕ → τ₁} {ℬ₂ : ℕ → τ₂}
  [GradedRing 𝒜₁] [GradedRing 𝒜₂] [GradedRing ℬ₁] [GradedRing ℬ₂]

private lemma proj_partialMap_congr {f g : 𝒜₁ →+*ᵍ ℬ₁} (h : f = g) :
    ((Proj ℬ₁).isoOfEq (congrArg Proj.domainOpen h)).hom ≫ Proj.partialMap g =
      Proj.partialMap f := by
  subst h; simp

private lemma proj_map_preimage_domainOpen_of_comm
    (f₁ : 𝒜₁ →+*ᵍ ℬ₁) (f₂ : 𝒜₂ →+*ᵍ ℬ₂) (rA : 𝒜₁ →+*ᵍ 𝒜₂) (rB : ℬ₁ →+*ᵍ ℬ₂)
    (hcomm : f₂.comp rA = rB.comp f₁)
    (hA : HomogeneousIdeal.irrelevant 𝒜₂ ≤ (HomogeneousIdeal.irrelevant 𝒜₁).map rA)
    (hB : HomogeneousIdeal.irrelevant ℬ₂ ≤ (HomogeneousIdeal.irrelevant ℬ₁).map rB) :
    Proj.map rB hB ⁻¹ᵁ Proj.domainOpen f₁ = Proj.domainOpen f₂ := by
  have hradB :
      HomogeneousIdeal.irrelevant ℬ₂ ≤ ((HomogeneousIdeal.irrelevant ℬ₁).map rB).radical :=
    hB.trans fun _ hx ↦ Ideal.le_radical hx
  have hB_eq : Proj.map rB hB = Proj.mapOfIrrelevantLERadical rB hradB :=
    (Proj.mapOfIrrelevantLERadical_eq_map rB hB).symm
  ext q
  change (Proj.map rB hB).base q ∈ Proj.domainOpen f₁ ↔ q ∈ Proj.domainOpen f₂
  rw [hB_eq, Proj.mem_domainOpen_iff, Proj.mem_domainOpen_iff,
    Proj.mapOfIrrelevantLERadical_asHomogeneousIdeal]
  change ¬ HomogeneousIdeal.irrelevant 𝒜₁ ≤ q.asHomogeneousIdeal.comap (rB.comp f₁) ↔ _
  rw [← hcomm]
  refine not_congr ⟨fun hle ↦ hA.trans ((HomogeneousIdeal.map_le_iff_le_comap rA).mpr hle),
    fun hle ↦ (HomogeneousIdeal.irrelevant_le 𝒜₁).mpr fun d hd a ha ↦
      hle (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜₂ hd (Graded.map_mem rA ha))⟩

private lemma proj_partialMap_comp_map_of_comm
    (f₁ : 𝒜₁ →+*ᵍ ℬ₁) (f₂ : 𝒜₂ →+*ᵍ ℬ₂) (rA : 𝒜₁ →+*ᵍ 𝒜₂) (rB : ℬ₁ →+*ᵍ ℬ₂)
    (hcomm : f₂.comp rA = rB.comp f₁)
    (hA : HomogeneousIdeal.irrelevant 𝒜₂ ≤ (HomogeneousIdeal.irrelevant 𝒜₁).map rA)
    (hB : HomogeneousIdeal.irrelevant ℬ₂ ≤ (HomogeneousIdeal.irrelevant ℬ₁).map rB) :
    (Proj.map rB hB).resLE (Proj.domainOpen f₁) (Proj.domainOpen f₂)
        (proj_map_preimage_domainOpen_of_comm f₁ f₂ rA rB hcomm hA hB).ge ≫
      Proj.partialMap f₁ =
      Proj.partialMap f₂ ≫ Proj.map rA hA := by
  have hradA :
      HomogeneousIdeal.irrelevant 𝒜₂ ≤ ((HomogeneousIdeal.irrelevant 𝒜₁).map rA).radical :=
    hA.trans fun _ hx ↦ Ideal.le_radical hx
  have hradB :
      HomogeneousIdeal.irrelevant ℬ₂ ≤ ((HomogeneousIdeal.irrelevant ℬ₁).map rB).radical :=
    hB.trans fun _ hx ↦ Ideal.le_radical hx
  have hB_eq : Proj.map rB hB = Proj.mapOfIrrelevantLERadical rB hradB :=
    (Proj.mapOfIrrelevantLERadical_eq_map rB hB).symm
  have hA_eq : Proj.map rA hA = Proj.mapOfIrrelevantLERadical rA hradA :=
    (Proj.mapOfIrrelevantLERadical_eq_map rA hA).symm
  have hdomB : Proj.domainOpen rB = ⊤ := (Proj.domainOpen_eq_top_iff rB).mpr hradB
  have hW1 := Proj.ι_image_partialMap_preimage_domainOpen_eq f₁ rB
  have hW2 := Proj.ι_image_partialMap_preimage_domainOpen_eq rA f₂
  have hdom_eq : Proj.domainOpen (rB.comp f₁) = Proj.domainOpen f₂ := by
    rw [← hW1]
    have hpre : Proj.partialMap rB ⁻¹ᵁ Proj.domainOpen f₁ =
        (Proj.domainOpen rB).ι ⁻¹ᵁ Proj.domainOpen f₂ := by
      rw [← Proj.ι_mapOfIrrelevantLERadical rB hradB, Scheme.Hom.comp_preimage, ← hB_eq,
        proj_map_preimage_domainOpen_of_comm f₁ f₂ rA rB hcomm hA hB]
    rw [hpre, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, hdomB,
      top_inf_eq]
  let e₁ := (Proj ℬ₂).isoOfEq (hW1.trans hdom_eq).symm
  let e₂ := (Proj ℬ₂).isoOfEq (hW2.trans ((congrArg Proj.domainOpen hcomm).trans hdom_eq)).symm
  have hLHS : e₁.hom ≫ ((Proj.domainOpen rB).ι.isoImage _).inv ≫
      (Proj.partialMap rB ∣_ Proj.domainOpen f₁) =
      (Proj.map rB hB).resLE (Proj.domainOpen f₁) (Proj.domainOpen f₂)
        (proj_map_preimage_domainOpen_of_comm f₁ f₂ rA rB hcomm hA hB).ge := by
    rw [← cancel_mono (Proj.domainOpen f₁).ι]
    simp only [Category.assoc, morphismRestrict_ι, Scheme.Hom.resLE_comp_ι]
    rw [hB_eq]
    calc e₁.hom ≫ ((Proj.domainOpen rB).ι.isoImage _).inv ≫
          (Proj.partialMap rB ⁻¹ᵁ Proj.domainOpen f₁).ι ≫ Proj.partialMap rB
      _ = e₁.hom ≫ ((Proj.domainOpen rB).ι.isoImage _).inv ≫
          (Proj.partialMap rB ⁻¹ᵁ Proj.domainOpen f₁).ι ≫
          (Proj.domainOpen rB).ι ≫ Proj.mapOfIrrelevantLERadical rB hradB := by
        rw [Proj.ι_mapOfIrrelevantLERadical rB hradB]
      _ = (e₁.hom ≫ (((Proj.domainOpen rB).ι.isoImage _).inv ≫
          (Proj.partialMap rB ⁻¹ᵁ Proj.domainOpen f₁).ι ≫ (Proj.domainOpen rB).ι)) ≫
          Proj.mapOfIrrelevantLERadical rB hradB := by
        simp only [Category.assoc]
      _ = (Proj.domainOpen f₂).ι ≫ Proj.mapOfIrrelevantLERadical rB hradB := by
        rw [Scheme.Hom.isoImage_inv_ι, Scheme.isoOfEq_hom_ι]
  have hRHS : e₂.hom ≫ ((Proj.domainOpen f₂).ι.isoImage _).inv ≫
      (Proj.partialMap f₂ ∣_ Proj.domainOpen rA) ≫ Proj.partialMap rA =
      Proj.partialMap f₂ ≫ Proj.map rA hA := by
    have hid : e₂.hom ≫ ((Proj.domainOpen f₂).ι.isoImage _).inv ≫
        (Proj.partialMap f₂ ⁻¹ᵁ Proj.domainOpen rA).ι = 𝟙 _ := by
      rw [← cancel_mono (Proj.domainOpen f₂).ι, Category.id_comp, Category.assoc,
        Category.assoc, Scheme.Hom.isoImage_inv_ι]
      exact Scheme.isoOfEq_hom_ι _ _
    rw [hA_eq, ← Proj.ι_mapOfIrrelevantLERadical rA hradA, morphismRestrict_ι_assoc,
      ← Category.assoc, ← Category.assoc, Category.assoc e₂.hom, hid, Category.id_comp]
  rw [← hLHS, ← hRHS, Category.assoc, Category.assoc, Proj.partialMap_comp f₁ rB,
    Proj.partialMap_comp rA f₂, ← proj_partialMap_congr hcomm]
  simp only [← Category.assoc]
  congr 1
  rw [← cancel_mono (Proj.domainOpen (rB.comp f₁)).ι]
  simp [e₁, e₂]

private lemma proj_partialMap_toSpecCoeff {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule R B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (f : 𝒜 →+*ᵍ ℬ)
    (hR : ∀ r : R, f (algebraMap R A r) = algebraMap R B r) :
    Proj.partialMap f ≫ Proj.toSpecCoeff 𝒜 = (Proj.domainOpen f).ι ≫ Proj.toSpecCoeff ℬ := by
  rw [Proj.toSpecCoeff_def, Proj.toSpecCoeff_def, ← Category.assoc, Proj.partialMap_toSpecZero,
    Category.assoc, Category.assoc, ← Spec.map_comp]
  congr 2
  exact congrArg Spec.map <| CommRingCat.hom_ext <| RingHom.ext fun r ↦ Subtype.ext (hR r)

private lemma resLE_isOpenImmersion {X : Scheme.{u}} {U : X.Opens} {V : Scheme.{u}}
    (f : V ⟶ X) [IsOpenImmersion f] {W : V.Opens} (hf : f ⁻¹ᵁ U = W) :
    IsOpenImmersion (f.resLE U W hf.ge) := by
  have : IsOpenImmersion (f.resLE U W hf.ge ≫ U.ι) := by
    rw [Scheme.Hom.resLE_comp_ι]; infer_instance
  exact IsOpenImmersion.of_comp _ U.ι

private lemma gluedDomainCover_cov {X : Scheme.{u}} {U : X.Opens} {J : Type u}
    {V : J → Scheme.{u}} (f : ∀ j, V j ⟶ X) (W : ∀ j, (V j).Opens)
    (hf : ∀ j, f j ⁻¹ᵁ U = W j)
    (hcov' : ∀ x : U.toScheme, ∃ j, ∃ y : (W j).toScheme, f j y.1 = x.1) :
    ∀ x : U.toScheme, ∃ j y, (f j).resLE U (W j) (hf j).ge y = x := fun x ↦ by
  obtain ⟨j, y, hy⟩ := hcov' x
  refine ⟨j, y, U.ι.isOpenEmbedding.injective ?_⟩
  have h1 := Scheme.Hom.comp_apply ((f j).resLE U (W j) (hf j).ge) U.ι y
  rw [Scheme.Hom.resLE_comp_ι, Scheme.Hom.comp_apply] at h1
  exact h1.symm.trans hy

private lemma gluedDomainCover_overlap {X Y : Scheme.{u}} {U : X.Opens} {J : Type u}
    {V : J → Scheme.{u}} (f : ∀ j, V j ⟶ X) (W : ∀ j, (V j).Opens)
    (hf : ∀ j, f j ⁻¹ᵁ U = W j) [∀ j, IsOpenImmersion (f j)]
    (g : ∀ j, (W j).toScheme ⟶ Y)
    (hdir : ∀ (i j : J) (xi : V i) (xj : V j), f i xi = f j xj →
      ∃ (k : J) (ti : V k ⟶ V i) (tj : V k ⟶ V j) (xk : V k),
        ti ≫ f i = f k ∧ tj ≫ f j = f k ∧ ti xk = xi ∧ tj xk = xj ∧
        ∃ (hti : ti ⁻¹ᵁ W i = W k) (htj : tj ⁻¹ᵁ W j = W k),
          ti.resLE (W i) (W k) hti.ge ≫ g i = g k ∧
          tj.resLE (W j) (W k) htj.ge ≫ g j = g k)
    (i j : J) :
    pullback.fst ((f i).resLE U (W i) (hf i).ge) ((f j).resLE U (W j) (hf j).ge) ≫ g i =
      pullback.snd ((f i).resLE U (W i) (hf i).ge) ((f j).resLE U (W j) (hf j).ge) ≫ g j := by
  let fI := (f i).resLE U (W i) (hf i).ge
  let fJ := (f j).resLE U (W j) (hf j).ge
  have : IsOpenImmersion fI := resLE_isOpenImmersion (f i) (hf i)
  have : IsOpenImmersion fJ := resLE_isOpenImmersion (f j) (hf j)
  let p1 := pullback.fst fI fJ
  let p2 := pullback.snd fI fJ
  apply Scheme.hom_ext_of_forall
  intro z
  have hcond : f i (p1 z).1 = f j (p2 z).1 := by
    have h1 := congrArg (fun h ↦ h z)
      ((Category.assoc p1 fI U.ι).symm.trans <|
        (congrArg (· ≫ U.ι) (pullback.condition (f := fI) (g := fJ))).trans
          (Category.assoc p2 fJ U.ι))
    rw [Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι] at h1
    exact h1
  obtain ⟨k, ti, tj, xk, hti_f, htj_f, hti_x, htj_x, hti_W, htj_W, hgi, hgj⟩ :=
    hdir i j (p1 z).1 (p2 z).1 hcond
  have : IsOpenImmersion ti := by
    have : IsOpenImmersion (ti ≫ f i) := by rw [hti_f]; infer_instance
    exact IsOpenImmersion.of_comp ti (f i)
  have hxk : xk ∈ W k := by rw [← hti_W]; change ti xk ∈ W i; rw [hti_x]; exact (p1 z).2
  let αI := ti.resLE (W i) (W k) hti_W.ge
  let αJ := tj.resLE (W j) (W k) htj_W.ge
  have : IsOpenImmersion αI := resLE_isOpenImmersion ti hti_W
  have hα_cond : αI ≫ fI = αJ ≫ fJ := by
    rw [← cancel_mono U.ι, Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι,
      Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, hti_f,
      ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, htj_f]
  let α := pullback.lift αI αJ hα_cond
  have : IsOpenImmersion α := by
    have : IsOpenImmersion (α ≫ p1) := by rw [pullback.lift_fst]; infer_instance
    exact IsOpenImmersion.of_comp α p1
  let yk : (W k).toScheme := ⟨xk, hxk⟩
  have hαz : α yk = z := by
    apply p1.isOpenEmbedding.injective
    have h1 := (Scheme.Hom.comp_apply α p1 yk).symm
    rw [pullback.lift_fst] at h1
    rw [h1]
    apply (W i).ι.isOpenEmbedding.injective
    have h2 := (Scheme.Hom.comp_apply αI (W i).ι yk).symm
    rw [Scheme.Hom.resLE_comp_ι, Scheme.Hom.comp_apply] at h2
    exact h2.trans hti_x
  refine ⟨α.opensRange, ⟨yk, hαz⟩, ?_⟩
  rw [← cancel_epi α.isoOpensRange.hom, Scheme.Hom.isoOpensRange_hom_ι_assoc,
    Scheme.Hom.isoOpensRange_hom_ι_assoc, pullback.lift_fst_assoc, pullback.lift_snd_assoc,
    hgi, hgj]

end Helpers

/-! ### 1. Relative Domain of Definition and Partial Relative Projective Morphism -/

namespace CategoryTheory.CommMon

noncomputable section PartialMap

variable {X : Scheme.{u}} {A B : CommMon (GradedObject ℕ X.Modules)}

/-- The **relative domain of definition** `G(φ) ⊆ Proj_X(A)` of a morphism `φ : B ⟶ A` of
`ℕ`-graded quasi-coherent `𝒪_X`-algebras, defined as the union over affine opens `U ⊆ X` of the
images of the affine domain opens `Proj.domainOpen (gradedSectionsGradedHom φ U)`. -/
@[expose]
def relativeProjDomainOpen [∀ n, (A.X n).IsQuasicoherent] (φ : B ⟶ A) : A.relativeProj.Opens :=
  ⨆ U : X.AffineZariskiSite,
    A.relativeProjCover.f U ''ᵁ Proj.domainOpen (CommMon.gradedSectionsGradedHom φ U.toOpens)

/-- Definitional expansion of `relativeProjDomainOpen`. -/
theorem relativeProjDomainOpen_def [∀ n, (A.X n).IsQuasicoherent] (φ : B ⟶ A) :
    relativeProjDomainOpen φ =
      ⨆ U : X.AffineZariskiSite,
        A.relativeProjCover.f U ''ᵁ Proj.domainOpen (CommMon.gradedSectionsGradedHom φ U.toOpens) :=
  rfl

variable [∀ n, (A.X n).IsQuasicoherent] [∀ n, (B.X n).IsQuasicoherent]

private theorem domainOpen_restrict_site (φ : B ⟶ A) {U V : X.AffineZariskiSite} (i : U ⟶ V) :
    A.relativeProjGluingData.functor.map i ⁻¹ᵁ
        Proj.domainOpen (CommMon.gradedSectionsGradedHom φ V.toOpens) =
      Proj.domainOpen (CommMon.gradedSectionsGradedHom φ U.toOpens) :=
  proj_map_preimage_domainOpen_of_comm
    (CommMon.gradedSectionsGradedHom φ V.toOpens)
    (CommMon.gradedSectionsGradedHom φ U.toOpens)
    (B.restrictGradedSectionsGradedHom ((Scheme.AffineZariskiSite.toOpensFunctor X).map i))
    (A.restrictGradedSectionsGradedHom ((Scheme.AffineZariskiSite.toOpensFunctor X).map i))
    (CommMon.gradedSectionsGradedHom_comp_restrictGradedSectionsGradedHom φ _)
    (B.irrelevant_le_map_restrictGradedSections_toOpensFunctor i)
    (A.irrelevant_le_map_restrictGradedSections_toOpensFunctor i)

private theorem partialMap_restrict_site (φ : B ⟶ A) {U V : X.AffineZariskiSite} (i : U ⟶ V) :
    (A.relativeProjGluingData.functor.map i).resLE
        (Proj.domainOpen (CommMon.gradedSectionsGradedHom φ V.toOpens))
        (Proj.domainOpen (CommMon.gradedSectionsGradedHom φ U.toOpens))
        (domainOpen_restrict_site φ i).ge ≫
      Proj.partialMap (CommMon.gradedSectionsGradedHom φ V.toOpens) =
      Proj.partialMap (CommMon.gradedSectionsGradedHom φ U.toOpens) ≫
        B.relativeProjGluingData.functor.map i :=
  proj_partialMap_comp_map_of_comm
    (CommMon.gradedSectionsGradedHom φ V.toOpens)
    (CommMon.gradedSectionsGradedHom φ U.toOpens)
    (B.restrictGradedSectionsGradedHom ((Scheme.AffineZariskiSite.toOpensFunctor X).map i))
    (A.restrictGradedSectionsGradedHom ((Scheme.AffineZariskiSite.toOpensFunctor X).map i))
    (CommMon.gradedSectionsGradedHom_comp_restrictGradedSectionsGradedHom φ _)
    (B.irrelevant_le_map_restrictGradedSections_toOpensFunctor i)
    (A.irrelevant_le_map_restrictGradedSections_toOpensFunctor i)

/-- **Chart preimage identity.** For every affine open `U` of `X`, the preimage of
`relativeProjDomainOpen φ` along the relative `Proj` chart `A.relativeProjCover.f U` is
`Proj.domainOpen (CommMon.gradedSectionsGradedHom φ U.toOpens)`. -/
@[simp, grind =]
theorem relativeProjCover_f_preimage_relativeProjDomainOpen (φ : B ⟶ A)
    (U : X.AffineZariskiSite) :
    A.relativeProjCover.f U ⁻¹ᵁ relativeProjDomainOpen φ =
      Proj.domainOpen (CommMon.gradedSectionsGradedHom φ U.toOpens) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨V, y, hy, hxy⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨W, iU, iV, z, hzU, hzV⟩ :=
      A.relativeProjGluingData.cover.exists_of_f_eq_f x y hxy.symm
    let W' : X.AffineZariskiSite := W
    let iU' : W' ⟶ U := iU
    let iV' : W' ⟶ V := iV
    have hpreV : z ∈ A.relativeProjGluingData.functor.map iV' ⁻¹ᵁ
        Proj.domainOpen (CommMon.gradedSectionsGradedHom φ V.toOpens) := by
      change (A.relativeProjGluingData.functor.map iV').base z ∈
        Proj.domainOpen (CommMon.gradedSectionsGradedHom φ V.toOpens)
      rwa [show (A.relativeProjGluingData.functor.map iV').base z = y from hzV]
    rw [domainOpen_restrict_site φ iV', ← domainOpen_restrict_site φ iU'] at hpreV
    have hpreU : (A.relativeProjGluingData.functor.map iU').base z ∈
        Proj.domainOpen (CommMon.gradedSectionsGradedHom φ U.toOpens) := hpreV
    rwa [show (A.relativeProjGluingData.functor.map iU').base z = x from hzU] at hpreU
  · intro x hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨U, x, hx, rfl⟩

/-- **Global-domain criterion.** `relativeProjDomainOpen φ = ⊤` if and only if for every affine
open `U ⊆ X`, `A(U)_+ ≤ ((B(U)_+).map φ_U).radical`. -/
theorem relativeProjDomainOpen_eq_top_iff (φ : B ⟶ A) :
    relativeProjDomainOpen φ = ⊤ ↔
      ∀ U : X.Opens, IsAffineOpen U →
        HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
          ((HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
            (CommMon.gradedSectionsGradedHom φ U)).radical := by
  constructor
  · intro h U hU
    rw [← Proj.domainOpen_eq_top_iff,
      ← relativeProjCover_f_preimage_relativeProjDomainOpen φ ⟨U, hU⟩, h, Scheme.Hom.preimage_top]
    rfl
  · intro h
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨U, y, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective
      A.relativeProjGluingData.functor x
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨U, y, ?_, rfl⟩
    rw [(Proj.domainOpen_eq_top_iff _).mpr (h U.toOpens U.2)]; trivial

/-- The open chart `(Proj.domainOpen φ_U).toScheme ⟶ (relativeProjDomainOpen φ).toScheme`
obtained by restricting `A.relativeProjCover.f U` to the relative domain of definition. -/
@[expose]
def relativeProjDomainChart (φ : B ⟶ A) (U : X.AffineZariskiSite) :
    (Proj.domainOpen (CommMon.gradedSectionsGradedHom φ U.toOpens)).toScheme ⟶
      (relativeProjDomainOpen φ).toScheme :=
  (A.relativeProjCover.f U).resLE
    (relativeProjDomainOpen φ)
    (Proj.domainOpen (CommMon.gradedSectionsGradedHom φ U.toOpens))
    (relativeProjCover_f_preimage_relativeProjDomainOpen φ U).ge

/-- Definitional expansion of `relativeProjDomainChart`. -/
theorem relativeProjDomainChart_def (φ : B ⟶ A) (U : X.AffineZariskiSite) :
    relativeProjDomainChart φ U =
      (A.relativeProjCover.f U).resLE
        (relativeProjDomainOpen φ)
        (Proj.domainOpen (CommMon.gradedSectionsGradedHom φ U.toOpens))
        (relativeProjCover_f_preimage_relativeProjDomainOpen φ U).ge := rfl

/-- Composing `relativeProjDomainChart φ U` with `(relativeProjDomainOpen φ).ι` recovers the
restriction of `A.relativeProjCover.f U` to `Proj.domainOpen φ_U`. -/
@[reassoc (attr := simp)]
theorem relativeProjDomainChart_ι (φ : B ⟶ A) (U : X.AffineZariskiSite) :
    relativeProjDomainChart φ U ≫ (relativeProjDomainOpen φ).ι =
      (Proj.domainOpen (CommMon.gradedSectionsGradedHom φ U.toOpens)).ι ≫
        A.relativeProjCover.f U :=
  Scheme.Hom.resLE_comp_ι _ _

/-- Each domain chart `relativeProjDomainChart φ U` is an open immersion. -/
instance isOpenImmersion_relativeProjDomainChart (φ : B ⟶ A) (U : X.AffineZariskiSite) :
    IsOpenImmersion (relativeProjDomainChart φ U) :=
  resLE_isOpenImmersion (A.relativeProjCover.f U)
    (relativeProjCover_f_preimage_relativeProjDomainOpen φ U)

/-- The open cover of `(relativeProjDomainOpen φ).toScheme` by the affine domain charts
`(Proj.domainOpen (gradedSectionsGradedHom φ U)).toScheme`. -/
def relativeProjDomainOpenCover (φ : B ⟶ A) : (relativeProjDomainOpen φ).toScheme.OpenCover :=
  Scheme.Cover.mkOfCovers X.AffineZariskiSite
    (fun U ↦ (Proj.domainOpen (CommMon.gradedSectionsGradedHom φ U.toOpens)).toScheme)
    (fun U ↦ relativeProjDomainChart φ U)
    (gluedDomainCover_cov (fun U : X.AffineZariskiSite ↦ A.relativeProjCover.f U)
      (fun U : X.AffineZariskiSite ↦
        Proj.domainOpen (CommMon.gradedSectionsGradedHom φ U.toOpens))
      (relativeProjCover_f_preimage_relativeProjDomainOpen φ)
      fun x ↦ by
        obtain ⟨U, y, hy, hxy⟩ := TopologicalSpace.Opens.mem_iSup.mp x.2
        exact ⟨U, ⟨y, hy⟩, hxy⟩)
    (fun U ↦ isOpenImmersion_relativeProjDomainChart φ U)

private theorem relativeProjDomainOpenCover_overlap (φ : B ⟶ A) (U V : X.AffineZariskiSite) :
    pullback.fst (relativeProjDomainChart φ U) (relativeProjDomainChart φ V) ≫
        (Proj.partialMap (CommMon.gradedSectionsGradedHom φ U.toOpens) ≫ B.relativeProjCover.f U) =
      pullback.snd (relativeProjDomainChart φ U) (relativeProjDomainChart φ V) ≫
        (Proj.partialMap (CommMon.gradedSectionsGradedHom φ V.toOpens) ≫ B.relativeProjCover.f V) :=
  gluedDomainCover_overlap
    (fun W : X.AffineZariskiSite ↦ A.relativeProjCover.f W)
    (fun W : X.AffineZariskiSite ↦
      Proj.domainOpen (CommMon.gradedSectionsGradedHom φ W.toOpens))
    (relativeProjCover_f_preimage_relativeProjDomainOpen φ)
    (fun W : X.AffineZariskiSite ↦
      Proj.partialMap (CommMon.gradedSectionsGradedHom φ W.toOpens) ≫ B.relativeProjCover.f W)
    (fun U' V' xU xV hxy ↦ by
      obtain ⟨W, iU, iV, z, hzU, hzV⟩ :=
        A.relativeProjGluingData.cover.exists_of_f_eq_f xU xV hxy
      let W' : X.AffineZariskiSite := W
      let iU' : W' ⟶ U' := iU
      let iV' : W' ⟶ V' := iV
      refine ⟨W', A.relativeProjGluingData.functor.map iU',
        A.relativeProjGluingData.functor.map iV', z,
        colimit.w A.relativeProjGluingData.functor iU',
        colimit.w A.relativeProjGluingData.functor iV',
        hzU, hzV, domainOpen_restrict_site φ iU', domainOpen_restrict_site φ iV', ?_, ?_⟩
      · exact (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ B.relativeProjCover.f U') (partialMap_restrict_site φ iU')).trans <|
            (Category.assoc _ _ _).trans <|
              congrArg (_ ≫ ·) (colimit.w B.relativeProjGluingData.functor iU')
      · exact (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ B.relativeProjCover.f V') (partialMap_restrict_site φ iV')).trans <|
            (Category.assoc _ _ _).trans <|
              congrArg (_ ≫ ·) (colimit.w B.relativeProjGluingData.functor iV'))
    U V

/-- The **partial relative projective morphism**
`Proj_X^{part}(φ) : (relativeProjDomainOpen φ).toScheme ⟶ B.relativeProj` glued across affine
opens `U ⊆ X` from the affine-chart partial morphisms
`Proj.partialMap (gradedSectionsGradedHom φ U) ≫ B.relativeProjCover.f U`. -/
def relativeProjPartialMap (φ : B ⟶ A) :
    (relativeProjDomainOpen φ).toScheme ⟶ B.relativeProj :=
  (relativeProjDomainOpenCover φ).glueMorphisms
    (fun U ↦ Proj.partialMap (CommMon.gradedSectionsGradedHom φ U.toOpens) ≫
      B.relativeProjCover.f U)
    (relativeProjDomainOpenCover_overlap φ)

/-- **Chart compatibility for `relativeProjPartialMap`.** On each affine domain chart,
`relativeProjPartialMap φ` coincides with `Proj.partialMap φ_U ≫ B.relativeProjCover.f U`. -/
@[reassoc (attr := simp)]
theorem relativeProjDomainChart_relativeProjPartialMap (φ : B ⟶ A) (U : X.AffineZariskiSite) :
    relativeProjDomainChart φ U ≫ relativeProjPartialMap φ =
      Proj.partialMap (CommMon.gradedSectionsGradedHom φ U.toOpens) ≫ B.relativeProjCover.f U :=
  (relativeProjDomainOpenCover φ).ι_glueMorphisms _ _ U

/-- **Uniqueness of `relativeProjPartialMap`.** Any morphism
`(relativeProjDomainOpen φ).toScheme ⟶ B.relativeProj` agreeing with
`Proj.partialMap φ_U ≫ B.relativeProjCover.f U` on every affine domain chart equals
`relativeProjPartialMap φ`. -/
theorem relativeProjPartialMap_unique (φ : B ⟶ A)
    (g : (relativeProjDomainOpen φ).toScheme ⟶ B.relativeProj)
    (hg : ∀ U : X.AffineZariskiSite,
      relativeProjDomainChart φ U ≫ g =
        Proj.partialMap (CommMon.gradedSectionsGradedHom φ U.toOpens) ≫ B.relativeProjCover.f U) :
    g = relativeProjPartialMap φ :=
  (relativeProjDomainOpenCover φ).hom_ext _ _ fun U ↦
    (hg U).trans (relativeProjDomainChart_relativeProjPartialMap φ U).symm

/-- **Base compatibility for `relativeProjPartialMap`.** The partial relative projective morphism
commutes with the structure morphisms to `X`. -/
@[reassoc (attr := simp)]
theorem relativeProjPartialMap_relativeProjToBase (φ : B ⟶ A) :
    relativeProjPartialMap φ ≫ B.relativeProjToBase =
      (relativeProjDomainOpen φ).ι ≫ A.relativeProjToBase := by
  refine (relativeProjDomainOpenCover φ).hom_ext _ _ fun (U : X.AffineZariskiSite) ↦ ?_
  have h1 : relativeProjDomainChart φ U ≫ (relativeProjPartialMap φ ≫ B.relativeProjToBase) =
      Proj.partialMap (CommMon.gradedSectionsGradedHom φ U.toOpens) ≫
        (B.relativeProjCover.f U ≫ B.relativeProjToBase) :=
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ B.relativeProjToBase)
        (relativeProjDomainChart_relativeProjPartialMap φ U)).trans (Category.assoc _ _ _)
  have h2 : Proj.partialMap (CommMon.gradedSectionsGradedHom φ U.toOpens) ≫
      Proj.toSpecCoeff (B.gradedSectionsGrading U.toOpens) =
      (Proj.domainOpen (CommMon.gradedSectionsGradedHom φ U.toOpens)).ι ≫
        Proj.toSpecCoeff (A.gradedSectionsGrading U.toOpens) :=
    proj_partialMap_toSpecCoeff (CommMon.gradedSectionsGradedHom φ U.toOpens) fun r ↦
      (CommMon.gradedSectionsGradedHom_apply φ U.toOpens _).trans
        ((CommMon.gradedSectionsMap φ U.toOpens).commutes r)
  have h3 : Proj.partialMap (CommMon.gradedSectionsGradedHom φ U.toOpens) ≫
      (B.relativeProjCover.f U ≫ B.relativeProjToBase) =
      (Proj.domainOpen (CommMon.gradedSectionsGradedHom φ U.toOpens)).ι ≫
        (A.relativeProjCover.f U ≫ A.relativeProjToBase) :=
    (congrArg (Proj.partialMap _ ≫ ·) (B.relativeProjCover_f_relativeProjToBase U)).trans <|
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ U.2.fromSpec) h2).trans <|
          (Category.assoc _ _ _).trans <|
            congrArg ((Proj.domainOpen _).ι ≫ ·) (A.relativeProjCover_f_relativeProjToBase U).symm
  have h4 : (Proj.domainOpen (CommMon.gradedSectionsGradedHom φ U.toOpens)).ι ≫
      (A.relativeProjCover.f U ≫ A.relativeProjToBase) =
      relativeProjDomainChart φ U ≫ ((relativeProjDomainOpen φ).ι ≫ A.relativeProjToBase) :=
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ A.relativeProjToBase) (relativeProjDomainChart_ι φ U).symm).trans
        (Category.assoc _ _ _)
  exact h1.trans (h3.trans h4)

end PartialMap

end CategoryTheory.CommMon

/-! ### 2. `GradedQuasicoherentAlgebra` API -/

namespace TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

noncomputable section PartialMap

variable {X : Scheme.{u}} {A B : GradedQuasicoherentAlgebra X}

/-- The relative domain open of a morphism `φ : B ⟶ A` in `GradedQuasicoherentAlgebra X`. -/
@[expose]
def relativeProjDomainOpen (φ : B ⟶ A) : A.obj.relativeProj.Opens :=
  CommMon.relativeProjDomainOpen φ.hom

/-- Definitional expansion of `GradedQuasicoherentAlgebra.relativeProjDomainOpen`. -/
theorem relativeProjDomainOpen_def (φ : B ⟶ A) :
    relativeProjDomainOpen φ = CommMon.relativeProjDomainOpen φ.hom := rfl

/-- Preimage of `GradedQuasicoherentAlgebra.relativeProjDomainOpen φ` along an affine chart. -/
@[simp, grind =]
theorem relativeProjCover_f_preimage_relativeProjDomainOpen (φ : B ⟶ A)
    (U : X.AffineZariskiSite) :
    A.obj.relativeProjCover.f U ⁻¹ᵁ relativeProjDomainOpen φ =
      Proj.domainOpen (CommMon.gradedSectionsGradedHom φ.hom U.toOpens) :=
  CommMon.relativeProjCover_f_preimage_relativeProjDomainOpen φ.hom U

/-- Global-domain criterion for `GradedQuasicoherentAlgebra.relativeProjDomainOpen`. -/
theorem relativeProjDomainOpen_eq_top_iff (φ : B ⟶ A) :
    relativeProjDomainOpen φ = ⊤ ↔
      ∀ U : X.Opens, IsAffineOpen U →
        HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading U) ≤
          ((HomogeneousIdeal.irrelevant (B.obj.gradedSectionsGrading U)).map
            (CommMon.gradedSectionsGradedHom φ.hom U)).radical :=
  CommMon.relativeProjDomainOpen_eq_top_iff φ.hom

/-- The partial relative projective morphism of a morphism `φ : B ⟶ A` in
`GradedQuasicoherentAlgebra X`. -/
@[expose]
def relativeProjPartialMap (φ : B ⟶ A) :
    (relativeProjDomainOpen φ).toScheme ⟶ B.obj.relativeProj :=
  CommMon.relativeProjPartialMap φ.hom

/-- Definitional expansion of `GradedQuasicoherentAlgebra.relativeProjPartialMap`. -/
theorem relativeProjPartialMap_def (φ : B ⟶ A) :
    relativeProjPartialMap φ = CommMon.relativeProjPartialMap φ.hom := rfl

/-- Base compatibility for `GradedQuasicoherentAlgebra.relativeProjPartialMap`. -/
@[reassoc (attr := simp)]
theorem relativeProjPartialMap_relativeProjToBase (φ : B ⟶ A) :
    relativeProjPartialMap φ ≫ B.obj.relativeProjToBase =
      (relativeProjDomainOpen φ).ι ≫ A.obj.relativeProjToBase :=
  CommMon.relativeProjPartialMap_relativeProjToBase φ.hom

end PartialMap

end TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
