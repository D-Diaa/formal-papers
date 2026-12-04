module

public import PaperLib.AlgebraicGeometry.RelativeProj.Twist.Sections

/-!
# Canonical Relative `Proj` Twist Isomorphism

Over any open subset $U \subseteq X$ trivializing an invertible $\mathcal{O}_X$-module
$\mathcal{L}$ via a nowhere-vanishing section $e \in \Gamma(U, \mathcal{L})$, the graded section
equivalence of `PaperLib.AlgebraicGeometry.RelativeProj.Twist.Sections` induces a local scheme
isomorphism
`projTwistSectionsIso : Proj ((A.twist L).obj.gradedSectionsGrading U) ≅`
`Proj (A.obj.gradedSectionsGrading U)`. Because any two nowhere-vanishing sections over $U$ differ
by a unique unit $u \in \Gamma(X, U)^\times$ and unit degree-scaling induces the identity on `Proj`,
this local isomorphism is independent of the choice of trivializing section
(`projTwistSectionsIso_congr`) and compatible with open restriction. Gluing across affine opens
trivializing $\mathcal{L}$ yields the canonical $X$-scheme isomorphism
`relativeProjTwistIso : (A.twist L).obj.relativeProj ≅ A.obj.relativeProj`.

## Main declarations

In `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra`:

* `projTwistSectionsIso`, `projTwistSectionsIso_def`, `projTwistSectionsIso_hom`,
  `existsUnique_units_smul_eq_of_nonvanishingLocus_eq`, `projTwistSectionsIso_congr`,
  `projTwistSectionsIso_hom_toSpecCoeff`: local trivialized `Proj` isomorphism, section
  independence, and compatibility with `Proj.toSpecCoeff`.
* `exists_affine_nonvanishing_mem`, `relativeProjTwistIso`,
  `relativeProjCover_f_relativeProjTwistIso_hom`, `relativeProjCover_f_relativeProjTwistIso_inv`,
  `relativeProjTwistIso_hom_unique`, `relativeProjTwistIso_hom_relativeProjToBase`,
  `relativeProjTwistIso_inv_relativeProjToBase`: canonical $X$-scheme isomorphism
  $\mathrm{Proj}_X(\mathcal{A}_{(\mathcal{L})}) \cong \mathrm{Proj}_X(\mathcal{A})$, chart
  restrictions, uniqueness, and compatibility with `relativeProjToBase`.
-/

public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

variable {X : Scheme.{u}}

/-! ### Local `Proj` isomorphism, section independence, and global twist invariance -/

/-- Local scheme isomorphism
`Proj ((A.twist L).obj.gradedSectionsGrading U) ≅ Proj (A.obj.gradedSectionsGrading U)`
induced by a nowhere-vanishing section `e ∈ Γ(L.obj, U)`. -/
def projTwistSectionsIso (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X)
    {U : X.Opens} (e : Γ(L.obj, U)) (he : L.obj.nonvanishingLocus e = U) :
    Proj ((A.twist L).obj.gradedSectionsGrading U) ≅ Proj (A.obj.gradedSectionsGrading U) :=
  Proj.mapIso (twistSectionsGradedHom A L U e) (twistSectionsGradedHomInv A L e he)
    (fun y ↦ by
      rw [twistSectionsGradedHomInv_apply, twistSectionsGradedHom_apply,
        ← twistSectionsAlgEquiv_def A L e he]
      exact (twistSectionsAlgEquiv A L e he).apply_symm_apply y)
    (fun x ↦ by
      rw [twistSectionsGradedHomInv_apply, twistSectionsGradedHom_apply,
        ← twistSectionsAlgEquiv_def A L e he]
      exact (twistSectionsAlgEquiv A L e he).symm_apply_apply x)

/-- Definitional expansion of `projTwistSectionsIso`. -/
lemma projTwistSectionsIso_def (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X)
    {U : X.Opens} (e : Γ(L.obj, U)) (he : L.obj.nonvanishingLocus e = U) :
    projTwistSectionsIso A L e he =
      Proj.mapIso (twistSectionsGradedHom A L U e) (twistSectionsGradedHomInv A L e he)
        (fun y ↦ by
          rw [twistSectionsGradedHomInv_apply, twistSectionsGradedHom_apply,
            ← twistSectionsAlgEquiv_def A L e he]
          exact (twistSectionsAlgEquiv A L e he).apply_symm_apply y)
        (fun x ↦ by
          rw [twistSectionsGradedHomInv_apply, twistSectionsGradedHom_apply,
            ← twistSectionsAlgEquiv_def A L e he]
          exact (twistSectionsAlgEquiv A L e he).symm_apply_apply x) := by rfl

/-- Forward morphism of `projTwistSectionsIso` as `Proj.map (twistSectionsGradedHom A L U e)`. -/
lemma projTwistSectionsIso_hom (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X)
    {U : X.Opens} (e : Γ(L.obj, U)) (he : L.obj.nonvanishingLocus e = U) :
    (projTwistSectionsIso A L e he).hom =
      Proj.map (twistSectionsGradedHom A L U e)
        (irrelevant_le_map_twistSectionsGradedHom A L e he) :=
  Proj.mapIso_hom _ _ _ _

/-- Any two nowhere-vanishing sections `e, e' ∈ Γ(L.obj, U)` differ by a unique unit in
`Γ(X, U)ˣ`. -/
lemma existsUnique_units_smul_eq_of_nonvanishingLocus_eq (L : InvertibleSheaf X) {U : X.Opens}
    {e e' : Γ(L.obj, U)} (he : L.obj.nonvanishingLocus e = U)
    (he' : L.obj.nonvanishingLocus e' = U) :
    ∃! u : Γ(X, U)ˣ, (u : Γ(X, U)) • e = e' := by
  have hbij : Function.Bijective fun r : Γ(X, U) ↦ r • e := by
    simpa only [Category.comp_id, op_id, L.obj.presheaf.map_id, ConcreteCategory.id_apply] using
      (Scheme.Modules.le_nonvanishingLocus_iff e (𝟙 U)).mp he.symm.le U (𝟙 U)
  have hbij' : Function.Bijective fun r : Γ(X, U) ↦ r • e' := by
    simpa only [Category.comp_id, op_id, L.obj.presheaf.map_id, ConcreteCategory.id_apply] using
      (Scheme.Modules.le_nonvanishingLocus_iff e' (𝟙 U)).mp he'.symm.le U (𝟙 U)
  obtain ⟨r, hr⟩ := hbij.2 e'; obtain ⟨s, hs⟩ := hbij'.2 e
  dsimp only at hr hs
  have hrs : r * s = 1 := hbij'.1 (by dsimp only; rw [one_smul, mul_smul, hs, hr])
  exact ⟨Units.mkOfMulEqOne r s hrs, hr, fun v hv ↦ Units.ext (hbij.1 (hv.trans hr.symm))⟩

/-- **Section-independence of `projTwistSectionsIso`**: any two nowhere-vanishing sections `e, e'`
of `L` over `U` induce the exact same scheme isomorphism on `Proj`. -/
theorem projTwistSectionsIso_congr (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X)
    {U : X.Opens} {e e' : Γ(L.obj, U)} (he : L.obj.nonvanishingLocus e = U)
    (he' : L.obj.nonvanishingLocus e' = U) :
    projTwistSectionsIso A L e' he' = projTwistSectionsIso A L e he := by
  ext1
  obtain ⟨u, rfl, -⟩ := existsUnique_units_smul_eq_of_nonvanishingLocus_eq L he he'
  rw [projTwistSectionsIso_hom, projTwistSectionsIso_hom,
    Proj.map_congr (twistSectionsGradedHom_units_smul A L U u e) _
      (twistSectionsGradedHom_units_smul A L U u e ▸
        irrelevant_le_map_twistSectionsGradedHom A L ((u : Γ(X, U)) • e) he'),
    Proj.map_comp (GradedAlgebra.unitScaleGradedHom (A.obj.gradedSectionsGrading U) u)
      (twistSectionsGradedHom A L U e)
      (GradedAlgebra.irrelevant_map_unitScaleGradedHom (A.obj.gradedSectionsGrading U) u).ge
      (irrelevant_le_map_twistSectionsGradedHom A L e he),
    Proj.map_unitScaleGradedHom (A.obj.gradedSectionsGrading U) u, Category.comp_id]

/-- `projTwistSectionsIso` commutes with `Proj.toSpecCoeff`. -/
@[reassoc (attr := simp)]
lemma projTwistSectionsIso_hom_toSpecCoeff (A : GradedQuasicoherentAlgebra X)
    (L : InvertibleSheaf X) {U : X.Opens} (e : Γ(L.obj, U))
    (he : L.obj.nonvanishingLocus e = U) :
    (projTwistSectionsIso A L e he).hom ≫ Proj.toSpecCoeff (A.obj.gradedSectionsGrading U) =
      Proj.toSpecCoeff ((A.twist L).obj.gradedSectionsGrading U) := by
  rw [projTwistSectionsIso_hom]
  exact Proj.map_toSpecCoeff (A.obj.gradedSectionsGrading U) (twistSectionsGradedHom A L U e)
    (irrelevant_le_map_twistSectionsGradedHom A L e he) fun r ↦ Subtype.ext <| by
      rw [GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap,
        SetLike.GradeZero.coe_algebraMap, twistSectionsGradedHom_apply, AlgHom.commutes]

private lemma map_restrict_comp_projTwistSectionsIso_hom (A : GradedQuasicoherentAlgebra X)
    (L : InvertibleSheaf X) {U V : X.Opens} (k : V ⟶ U) (e : Γ(L.obj, U))
    (he : L.obj.nonvanishingLocus e = U)
    (heV : L.obj.nonvanishingLocus (L.obj.presheaf.map k.op e) = V)
    (hkTwist : HomogeneousIdeal.irrelevant ((A.twist L).obj.gradedSectionsGrading V) ≤
      (HomogeneousIdeal.irrelevant ((A.twist L).obj.gradedSectionsGrading U)).map
        ((A.twist L).obj.restrictGradedSectionsGradedHom k))
    (hkA : HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading V) ≤
      (HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading U)).map
        (A.obj.restrictGradedSectionsGradedHom k)) :
    Proj.map ((A.twist L).obj.restrictGradedSectionsGradedHom k) hkTwist ≫
        (projTwistSectionsIso A L e he).hom =
      (projTwistSectionsIso A L (L.obj.presheaf.map k.op e) heV).hom ≫
        Proj.map (A.obj.restrictGradedSectionsGradedHom k) hkA := by
  rw [projTwistSectionsIso_hom, projTwistSectionsIso_hom, ← Proj.map_comp, ← Proj.map_comp]
  exact Proj.map_congr (restrictGradedSections_comp_twistSectionsGradedHom A L k e) _ _

private abbrev TrivializingAffineChart (L : InvertibleSheaf X) : Type u :=
  { p : Σ U : X.AffineZariskiSite, Γ(L.obj, U.toOpens) //
      L.obj.nonvanishingLocus p.2 = p.1.toOpens }

/-- Every point `x ∈ W` admits an affine open neighborhood `U ≤ W` together with a section
`e ∈ Γ(L.obj, U)` satisfying `L.obj.nonvanishingLocus e = U`. -/
lemma exists_affine_nonvanishing_mem (L : InvertibleSheaf X) {W : X.Opens} {x : X}
    (hxW : x ∈ W) :
    ∃ (U : X.AffineZariskiSite) (e : Γ(L.obj, U.toOpens)),
      L.obj.nonvanishingLocus e = U.toOpens ∧ x ∈ U.toOpens ∧ U.toOpens ≤ W := by
  obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (⟨hxW, hxV⟩ : x ∈ W ⊓ V) (W ⊓ V).isOpen
  have hUV' : U ≤ W ⊓ V := hUV
  let e : Γ(L.obj, U) := L.obj.presheaf.map (homOfLE (hUV'.trans inf_le_right)).op
    (Scheme.Modules.trivializationGenerator L.obj t)
  exact ⟨⟨U, hU⟩, e, by
    rw [Scheme.Modules.nonvanishingLocus_map,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator,
      inf_eq_left.mpr (hUV'.trans inf_le_right)], hxU, hUV'.trans inf_le_left⟩

private lemma exists_trivializingAffineChart_mem (L : InvertibleSheaf X) {W : X.Opens} {x : X}
    (hxW : x ∈ W) :
    ∃ p : TrivializingAffineChart L, x ∈ p.1.1.toOpens ∧ p.1.1.toOpens ≤ W := by
  obtain ⟨U, e, he, hxU, hUW⟩ := exists_affine_nonvanishing_mem L hxW
  exact ⟨⟨⟨U, e⟩, he⟩, hxU, hUW⟩

private def trivializingRelativeProjCover (B : CommMon (GradedObject ℕ X.Modules))
    [∀ n, (B.X n).IsQuasicoherent] (L : InvertibleSheaf X) : B.relativeProj.OpenCover :=
  Scheme.Cover.mkOfCovers (TrivializingAffineChart L)
    (fun p ↦ Proj (B.gradedSectionsGrading p.1.1.toOpens))
    (fun p ↦ B.relativeProjCover.f p.1.1)
    (fun z ↦ by
      obtain ⟨p, hxp, -⟩ := exists_trivializingAffineChart_mem L
        (Opens.mem_top (B.relativeProjToBase.base z))
      have hz : z ∈ B.relativeProjToBase ⁻¹ᵁ p.1.1.toOpens := hxp
      rw [B.relativeProjToBase_preimage p.1.1] at hz
      obtain ⟨y, hy⟩ := hz; exact ⟨p, y, hy⟩)
    (fun p ↦ B.isOpenImmersion_relativeProjCover_f p.1.1)

private lemma trivializingChart_compatibility {B C : CommMon (GradedObject ℕ X.Modules)}
    [∀ n, (B.X n).IsQuasicoherent] [∀ n, (C.X n).IsQuasicoherent] (L : InvertibleSheaf X)
    (φ : ∀ p : TrivializingAffineChart L,
      Proj (B.gradedSectionsGrading p.1.1.toOpens) ⟶ Proj (C.gradedSectionsGrading p.1.1.toOpens))
    (hnat : ∀ (p : TrivializingAffineChart L) {V : X.AffineZariskiSite} (i : V ⟶ p.1.1)
      (heV : L.obj.nonvanishingLocus
        (L.obj.presheaf.map ((Scheme.AffineZariskiSite.toOpensFunctor X).map i).op p.1.2) =
        V.toOpens),
      B.relativeProjGluingData.functor.map i ≫ φ p =
        φ ⟨⟨V, L.obj.presheaf.map ((Scheme.AffineZariskiSite.toOpensFunctor X).map i).op p.1.2⟩,
          heV⟩ ≫ C.relativeProjGluingData.functor.map i)
    (hcongr : ∀ {V : X.AffineZariskiSite} {e₁ e₂ : Γ(L.obj, V.toOpens)}
      (he₁ : L.obj.nonvanishingLocus e₁ = V.toOpens)
      (he₂ : L.obj.nonvanishingLocus e₂ = V.toOpens),
      φ ⟨⟨V, e₁⟩, he₁⟩ = φ ⟨⟨V, e₂⟩, he₂⟩)
    (p q : TrivializingAffineChart L) :
    Limits.pullback.fst (B.relativeProjCover.f p.1.1) (B.relativeProjCover.f q.1.1) ≫
      (φ p ≫ C.relativeProjCover.f p.1.1) =
    Limits.pullback.snd (B.relativeProjCover.f p.1.1) (B.relativeProjCover.f q.1.1) ≫
      (φ q ≫ C.relativeProjCover.f q.1.1) := by
  let F := B.relativeProjGluingData.functor
  refine Scheme.hom_ext_of_forall _ _ fun w ↦ ?_
  have hw_eq := congrArg (fun f ↦ f.base w)
    (Limits.pullback.condition (f := B.relativeProjCover.f p.1.1)
      (g := B.relativeProjCover.f q.1.1))
  obtain ⟨V, i₁, i₂, z, hz₁, -⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff F).mp hw_eq
  let fp : F.obj p.1.1 ⟶ B.relativeProj := B.relativeProjCover.f p.1.1
  let fq : F.obj q.1.1 ⟶ B.relativeProj := B.relativeProjCover.f q.1.1
  have : IsOpenImmersion fp := B.isOpenImmersion_relativeProjCover_f p.1.1
  have : IsOpenImmersion fq := B.isOpenImmersion_relativeProjCover_f q.1.1
  let fstP : Limits.pullback fp fq ⟶ F.obj p.1.1 := Limits.pullback.fst fp fq
  let lft : F.obj V ⟶ Limits.pullback fp fq :=
    Limits.pullback.lift (F.map i₁) (F.map i₂) ((colimit.w F i₁).trans (colimit.w F i₂).symm)
  have hlft_fst : lft ≫ fstP = F.map i₁ := Limits.pullback.lift_fst _ _ _
  have hFi₁ : IsOpenImmersion (F.map i₁) := by
    have : IsOpenImmersion (F.map i₁ ≫ fp) :=
      (colimit.w F i₁).symm ▸ B.isOpenImmersion_relativeProjCover_f V
    exact IsOpenImmersion.of_comp (F.map i₁) fp
  have : IsOpenImmersion lft := by
    have : IsOpenImmersion (lft ≫ fstP) := hlft_fst.symm ▸ hFi₁
    exact IsOpenImmersion.of_comp lft fstP
  have hzw : lft.base z = w :=
    fstP.isOpenEmbedding.injective
      ((congrArg (fun g : F.obj V ⟶ F.obj p.1.1 ↦ g.base z) hlft_fst).trans hz₁)
  refine ⟨lft.opensRange, ⟨z, hzw⟩, ?_⟩
  change lft.opensRange.ι ≫ (fstP ≫ φ p ≫ C.relativeProjCover.f p.1.1) =
    lft.opensRange.ι ≫ (Limits.pullback.snd fp fq ≫ φ q ≫ C.relativeProjCover.f q.1.1)
  rw [← cancel_epi lft.isoOpensRange.hom,
    lft.isoOpensRange_hom_ι_assoc, lft.isoOpensRange_hom_ι_assoc]
  let k₁ : V.toOpens ⟶ p.1.1.toOpens := (Scheme.AffineZariskiSite.toOpensFunctor X).map i₁
  let k₂ : V.toOpens ⟶ q.1.1.toOpens := (Scheme.AffineZariskiSite.toOpensFunctor X).map i₂
  have he₁ : L.obj.nonvanishingLocus (L.obj.presheaf.map k₁.op p.1.2) = V.toOpens :=
    (Scheme.Modules.nonvanishingLocus_map k₁ p.1.2).trans (p.2.symm ▸ inf_eq_left.mpr k₁.le)
  have he₂ : L.obj.nonvanishingLocus (L.obj.presheaf.map k₂.op q.1.2) = V.toOpens :=
    (Scheme.Modules.nonvanishingLocus_map k₂ q.1.2).trans (q.2.symm ▸ inf_eq_left.mpr k₂.le)
  have hL : lft ≫ Limits.pullback.fst (B.relativeProjCover.f p.1.1)
      (B.relativeProjCover.f q.1.1) ≫ φ p ≫ C.relativeProjCover.f p.1.1 =
      φ ⟨⟨V, _⟩, he₁⟩ ≫ C.relativeProjCover.f V :=
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ φ p ≫ C.relativeProjCover.f p.1.1) (Limits.pullback.lift_fst _ _ _)).trans <|
        (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ C.relativeProjCover.f p.1.1) (hnat p i₁ he₁)).trans <|
            (Category.assoc _ _ _).trans
              (congrArg (φ ⟨⟨V, _⟩, he₁⟩ ≫ ·) (colimit.w C.relativeProjGluingData.functor i₁))
  have hR : lft ≫ Limits.pullback.snd (B.relativeProjCover.f p.1.1)
      (B.relativeProjCover.f q.1.1) ≫ φ q ≫ C.relativeProjCover.f q.1.1 =
      φ ⟨⟨V, _⟩, he₂⟩ ≫ C.relativeProjCover.f V :=
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ φ q ≫ C.relativeProjCover.f q.1.1) (Limits.pullback.lift_snd _ _ _)).trans <|
        (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ C.relativeProjCover.f q.1.1) (hnat q i₂ he₂)).trans <|
            (Category.assoc _ _ _).trans
              (congrArg (φ ⟨⟨V, _⟩, he₂⟩ ≫ ·) (colimit.w C.relativeProjGluingData.functor i₂))
  exact hL.trans ((congrArg (· ≫ C.relativeProjCover.f V) (hcongr he₁ he₂)).trans hR.symm)

private def relativeProjTwistHom (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X) :
    (A.twist L).obj.relativeProj ⟶ A.obj.relativeProj :=
  (trivializingRelativeProjCover (A.twist L).obj L).glueMorphisms
    (fun p ↦ (projTwistSectionsIso A L p.1.2 p.2).hom ≫ A.obj.relativeProjCover.f p.1.1)
    (fun p q ↦ trivializingChart_compatibility L (fun r ↦ (projTwistSectionsIso A L r.1.2 r.2).hom)
      (fun r _ _ heV ↦ map_restrict_comp_projTwistSectionsIso_hom A L _ r.1.2 r.2 heV _ _)
      (fun he₁ he₂ ↦ congrArg Iso.hom (projTwistSectionsIso_congr A L he₂ he₁)) p q)

private def relativeProjTwistInv (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X) :
    A.obj.relativeProj ⟶ (A.twist L).obj.relativeProj :=
  (trivializingRelativeProjCover A.obj L).glueMorphisms
    (fun p ↦ (projTwistSectionsIso A L p.1.2 p.2).inv ≫ (A.twist L).obj.relativeProjCover.f p.1.1)
    (fun p q ↦ trivializingChart_compatibility L (fun r ↦ (projTwistSectionsIso A L r.1.2 r.2).inv)
      (fun r _ _ heV ↦ by
        change Proj.map _ _ ≫ (projTwistSectionsIso A L r.1.2 r.2).inv =
          (projTwistSectionsIso A L _ heV).inv ≫ Proj.map _ _
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact (map_restrict_comp_projTwistSectionsIso_hom A L _ r.1.2 r.2 heV _ _).symm)
      (fun he₁ he₂ ↦ congrArg Iso.inv (projTwistSectionsIso_congr A L he₂ he₁)) p q)

/-- The canonical $X$-scheme isomorphism
$\tau_{\mathcal{A}, \mathcal{L}} : \mathrm{Proj}_X(\mathcal{A}_{(\mathcal{L})}) \cong
\mathrm{Proj}_X(\mathcal{A})$ glued across affine opens trivializing $\mathcal{L}$. -/
def relativeProjTwistIso (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X) :
    (A.twist L).obj.relativeProj ≅ A.obj.relativeProj where
  hom := relativeProjTwistHom A L
  inv := relativeProjTwistInv A L
  hom_inv_id := (trivializingRelativeProjCover (A.twist L).obj L).hom_ext _ _ fun p ↦ by
    let p' : TrivializingAffineChart L := p
    exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ relativeProjTwistInv A L)
        ((trivializingRelativeProjCover (A.twist L).obj L).ι_glueMorphisms _ _ p')).trans <|
        (Category.assoc _ _ _).trans <|
          (congrArg ((projTwistSectionsIso A L p'.1.2 p'.2).hom ≫ ·)
            ((trivializingRelativeProjCover A.obj L).ι_glueMorphisms _ _ p')).trans <|
            (Iso.hom_inv_id_assoc _ _).trans (Category.comp_id _).symm
  inv_hom_id := (trivializingRelativeProjCover A.obj L).hom_ext _ _ fun p ↦ by
    let p' : TrivializingAffineChart L := p
    exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ relativeProjTwistHom A L)
        ((trivializingRelativeProjCover A.obj L).ι_glueMorphisms _ _ p')).trans <|
        (Category.assoc _ _ _).trans <|
          (congrArg ((projTwistSectionsIso A L p'.1.2 p'.2).inv ≫ ·)
            ((trivializingRelativeProjCover (A.twist L).obj L).ι_glueMorphisms _ _ p')).trans <|
            (Iso.inv_hom_id_assoc _ _).trans (Category.comp_id _).symm

private lemma relativeProjTwistIso_hom_eq (A : GradedQuasicoherentAlgebra X)
    (L : InvertibleSheaf X) : (relativeProjTwistIso A L).hom = relativeProjTwistHom A L := rfl

private lemma relativeProjTwistIso_inv_eq (A : GradedQuasicoherentAlgebra X)
    (L : InvertibleSheaf X) : (relativeProjTwistIso A L).inv = relativeProjTwistInv A L := rfl

/-- On every affine open `U` where `L` is trivialized by a nowhere-vanishing section `e`,
`(relativeProjTwistIso A L).hom` restricts to `(projTwistSectionsIso A L e he).hom`. -/
theorem relativeProjCover_f_relativeProjTwistIso_hom (A : GradedQuasicoherentAlgebra X)
    (L : InvertibleSheaf X) (U : X.AffineZariskiSite) (e : Γ(L.obj, U.toOpens))
    (he : L.obj.nonvanishingLocus e = U.toOpens) :
    (A.twist L).obj.relativeProjCover.f U ≫ (relativeProjTwistIso A L).hom =
      (projTwistSectionsIso A L e he).hom ≫ A.obj.relativeProjCover.f U := by
  rw [relativeProjTwistIso_hom_eq, relativeProjTwistHom]
  exact (trivializingRelativeProjCover (A.twist L).obj L).ι_glueMorphisms _ _ ⟨⟨U, e⟩, he⟩

/-- On every affine open `U` where `L` is trivialized by a nowhere-vanishing section `e`,
`(relativeProjTwistIso A L).inv` restricts to `(projTwistSectionsIso A L e he).inv`. -/
theorem relativeProjCover_f_relativeProjTwistIso_inv (A : GradedQuasicoherentAlgebra X)
    (L : InvertibleSheaf X) (U : X.AffineZariskiSite) (e : Γ(L.obj, U.toOpens))
    (he : L.obj.nonvanishingLocus e = U.toOpens) :
    A.obj.relativeProjCover.f U ≫ (relativeProjTwistIso A L).inv =
      (projTwistSectionsIso A L e he).inv ≫ (A.twist L).obj.relativeProjCover.f U := by
  rw [relativeProjTwistIso_inv_eq, relativeProjTwistInv]
  exact (trivializingRelativeProjCover A.obj L).ι_glueMorphisms _ _ ⟨⟨U, e⟩, he⟩

/-- Uniqueness of `(relativeProjTwistIso A L).hom`: it is the unique scheme morphism agreeing on
every trivializing affine open `(U, e)` with `projTwistSectionsIso A L e he`. -/
theorem relativeProjTwistIso_hom_unique (A : GradedQuasicoherentAlgebra X)
    (L : InvertibleSheaf X) {g : (A.twist L).obj.relativeProj ⟶ A.obj.relativeProj}
    (hg : ∀ (U : X.AffineZariskiSite) (e : Γ(L.obj, U.toOpens))
      (he : L.obj.nonvanishingLocus e = U.toOpens),
      (A.twist L).obj.relativeProjCover.f U ≫ g =
        (projTwistSectionsIso A L e he).hom ≫ A.obj.relativeProjCover.f U) :
    g = (relativeProjTwistIso A L).hom :=
  (trivializingRelativeProjCover (A.twist L).obj L).hom_ext _ _ fun p ↦
    (hg p.1.1 p.1.2 p.2).trans
      (relativeProjCover_f_relativeProjTwistIso_hom A L p.1.1 p.1.2 p.2).symm

/-- The forward morphism of `relativeProjTwistIso` commutes with `relativeProjToBase`. -/
@[reassoc (attr := simp)]
theorem relativeProjTwistIso_hom_relativeProjToBase (A : GradedQuasicoherentAlgebra X)
    (L : InvertibleSheaf X) :
    (relativeProjTwistIso A L).hom ≫ A.obj.relativeProjToBase =
      (A.twist L).obj.relativeProjToBase :=
  (trivializingRelativeProjCover (A.twist L).obj L).hom_ext _ _ fun p ↦ by
    let p' : TrivializingAffineChart L := p
    exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ A.obj.relativeProjToBase)
        (relativeProjCover_f_relativeProjTwistIso_hom A L p'.1.1 p'.1.2 p'.2)).trans <|
        (Category.assoc _ _ _).trans <|
          (congrArg ((projTwistSectionsIso A L p'.1.2 p'.2).hom ≫ ·)
            (A.obj.relativeProjCover_f_relativeProjToBase p'.1.1)).trans <|
            (projTwistSectionsIso_hom_toSpecCoeff_assoc A L p'.1.2 p'.2 p'.1.1.2.fromSpec).trans
              ((A.twist L).obj.relativeProjCover_f_relativeProjToBase p'.1.1).symm

/-- The inverse morphism of `relativeProjTwistIso` commutes with `relativeProjToBase`. -/
@[reassoc (attr := simp)]
theorem relativeProjTwistIso_inv_relativeProjToBase (A : GradedQuasicoherentAlgebra X)
    (L : InvertibleSheaf X) :
    (relativeProjTwistIso A L).inv ≫ (A.twist L).obj.relativeProjToBase =
      A.obj.relativeProjToBase := by
  rw [Iso.inv_comp_eq, relativeProjTwistIso_hom_relativeProjToBase]

end TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
