module

public import Mathlib.Algebra.Field.ULift
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import TauCeti.AlgebraicGeometry.Sites.Nisnevich.Basic

import Mathlib.RingTheory.Etale.StandardEtale

/-!
# Small-versus-Big Zariski Sheaf Criteria and Comparison with Nisnevich and Étale Sites

Open subschemes of $S$ embed into $\mathrm{Sch}/S$ via `Scheme.restrictFunctor`, factoring through
`SmallZariski S` and `Etale S`. We prove site equivalence with `SmallZariski S`, site properties of
`restrictFunctor`, big-versus-small Zariski sheaf criteria, small-site comparison functors across
$X_{\text{ét}} \to X_{\mathrm{Nis}} \to \mathrm{Opens}(X)$, and $\tau_{\mathrm{Zar}} <
\tau_{\mathrm{Nis}}$ on $\mathbb{A}^1_{\mathbb{Q}}$.

## Main declarations

- `SmallZariski`, `smallZariskiTopology`, `opensToSmallZariski`, `opensToEtale`,
  `opensEquivSmallZariski`, `sheafOpensEquivSmallZariski`.
- `coverPreserving_restrictFunctor`, `isSheaf_zariskiTopology_iff_forall_opens`,
  `isSheaf_over_zariskiTopology_iff_forall_opens`.
- `smallEtaleToNisnevichPushforward`, `smallNisnevichToOpensPushforward`,
  `smallEtaleToOpensPushforward`, `smallNisnevichToEtalePullback`,
  `opensToSmallNisnevichPullback`, `opensToSmallEtalePullback`.
- `affineLineOpenImmersion`, `affineLineDoubleCover`,
  `isNisnevichCovering_affineLineNisnevichFamily`,
  `sieve_affineLineNisnevichFamily_notMem_zariskiTopology_rat`,
  `sieve_affineLineNisnevichFamily_mem_nisnevichTopology_rat`,
  `zariskiTopology_lt_nisnevichTopology`.
-/

@[expose] public noncomputable section
universe v u u₁
open CategoryTheory Limits Opposite Polynomial TopologicalSpace TauCeti.AlgebraicGeometry.Scheme
namespace AlgebraicGeometry.Scheme

/-- Post-cancellation for open immersions of schemes. -/
instance instHasOfPostcompPropertyIsOpenImmersion :
    MorphismProperty.HasOfPostcompProperty @IsOpenImmersion @IsOpenImmersion where
  of_postcomp f g hg hfg := @IsOpenImmersion.of_comp _ _ _ f g hg hfg

/-- The small Zariski category $(\mathrm{Sch}/S)_{\mathrm{open}}$ of open immersions into $S$. -/
def SmallZariski (S : Scheme.{u}) : Type (u + 1) := MorphismProperty.Over @IsOpenImmersion ⊤ S
deriving Category, HasPullbacks, HasFiniteLimits

/-- Definitional expansion of `SmallZariski`. -/
lemma SmallZariski_def (S : Scheme.{u}) :
    S.SmallZariski = MorphismProperty.Over @IsOpenImmersion ⊤ S := rfl

/-- Constructor for objects of `S.SmallZariski` from an open immersion $f : Y \to S$. -/
abbrev SmallZariski.mk {S Y : Scheme.{u}} (f : Y ⟶ S) [IsOpenImmersion f] : S.SmallZariski :=
  MorphismProperty.Over.mk ⊤ f inferInstance

/-- The forgetful functor from `S.SmallZariski` to `Over S`. -/
def SmallZariski.forget (S : Scheme.{u}) : S.SmallZariski ⥤ Over S :=
  MorphismProperty.Over.forget @IsOpenImmersion ⊤ S

/-- Definitional expansion of `SmallZariski.forget`. -/
lemma SmallZariski.forget_def (S : Scheme.{u}) :
    SmallZariski.forget S = MorphismProperty.Over.forget @IsOpenImmersion ⊤ S := rfl

/-- `SmallZariski.forget S` is fully faithful. -/
def SmallZariski.forgetFullyFaithful (S : Scheme.{u}) : (SmallZariski.forget S).FullyFaithful :=
  MorphismProperty.Comma.forgetFullyFaithful _ _ _

/-- `SmallZariski.forget S` is full. -/
instance instFullSmallZariskiForget (S : Scheme.{u}) : (SmallZariski.forget S).Full :=
  (SmallZariski.forgetFullyFaithful S).full

/-- `SmallZariski.forget S` is faithful. -/
instance instFaithfulSmallZariskiForget (S : Scheme.{u}) : (SmallZariski.forget S).Faithful :=
  (SmallZariski.forgetFullyFaithful S).faithful

/-- Every object of `S.SmallZariski` has an open immersion as its structure morphism to $S$. -/
instance instIsOpenImmersionSmallZariskiHom (S : Scheme.{u}) (Y : S.SmallZariski) :
    dsimp% IsOpenImmersion Y.hom := Y.prop

/-- The structure morphism of `(SmallZariski.forget S).obj Y` is an open immersion. -/
instance instIsOpenImmersionSmallZariskiForgetHom (S : Scheme.{u}) (Y : S.SmallZariski) :
    IsOpenImmersion ((SmallZariski.forget S).obj Y).hom := Y.prop

/-- Every morphism in `S.SmallZariski` has an open immersion as its underlying scheme morphism. -/
instance instIsOpenImmersionSmallZariskiLeft {S : Scheme.{u}} {Z Y : S.SmallZariski}
    (f : Z ⟶ Y) : IsOpenImmersion f.left :=
  @IsOpenImmersion.of_comp _ _ _ f.left ((SmallZariski.forget S).obj Y).hom Y.prop <| by
    change IsOpenImmersion (((SmallZariski.forget S).map f).left ≫ _)
    rw [CategoryTheory.Over.w ((SmallZariski.forget S).map f)]; exact Z.prop

/-- `SmallZariski.forget S` preserves all finite limits. -/
instance instPreservesFiniteLimitsSmallZariskiForget (S : Scheme.{u}) :
    PreservesFiniteLimits (SmallZariski.forget S) :=
  inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.forget @IsOpenImmersion ⊤ S))

/-- `SmallZariski.forget S` creates all finite limits. -/
instance instCreatesFiniteLimitsSmallZariskiForget (S : Scheme.{u}) :
    CreatesFiniteLimits (SmallZariski.forget S) :=
  inferInstanceAs (CreatesFiniteLimits (MorphismProperty.Over.forget @IsOpenImmersion ⊤ S))

/-- Forgetting the open immersion property on `SmallZariski.mk f` yields `Over.mk f`. -/
@[simp, grind =] lemma SmallZariski.forget_mk {S Y : Scheme.{u}} (f : Y ⟶ S) [IsOpenImmersion f] :
    (SmallZariski.forget S).obj (SmallZariski.mk f) = Over.mk f := rfl

/-- The underlying scheme of `(SmallZariski.forget S).obj Y` is `Y.left`. -/
@[simp, grind =] lemma SmallZariski.forget_obj_left (S : Scheme.{u}) (Y : S.SmallZariski) :
    ((SmallZariski.forget S).obj Y).left = Y.left := rfl

/-- The structure morphism of `(SmallZariski.forget S).obj Y` is `Y.hom`. -/
@[simp, grind =] lemma SmallZariski.forget_obj_hom (S : Scheme.{u}) (Y : S.SmallZariski) :
    ((SmallZariski.forget S).obj Y).hom = Y.hom := rfl

/-- The underlying scheme morphism of `(SmallZariski.forget S).map f` is `f.left`. -/
@[simp, grind =] lemma SmallZariski.forget_map_left {S : Scheme.{u}} {Y Z : S.SmallZariski}
    (f : Y ⟶ Z) : ((SmallZariski.forget S).map f).left = f.left := rfl

/-- The small Zariski Grothendieck topology on `S.SmallZariski`. -/
def smallZariskiTopology (S : Scheme.{u}) : GrothendieckTopology S.SmallZariski :=
  S.smallGrothendieckTopology (P := @IsOpenImmersion)

/-- Definitional expansion of `smallZariskiTopology`. -/
lemma smallZariskiTopology_def (S : Scheme.{u}) :
    S.smallZariskiTopology = S.smallGrothendieckTopology (P := @IsOpenImmersion) := rfl

/-- Small Zariski open-subscheme functor $\zeta_S$ into `S.SmallZariski`. -/
def opensToSmallZariski (S : Scheme.{u}) : S.Opens ⥤ S.SmallZariski :=
  MorphismProperty.Comma.lift S.restrictFunctor
    (fun U ↦ inferInstanceAs (IsOpenImmersion U.ι)) (fun _ ↦ trivial) (fun _ ↦ trivial)

/-- Definitional expansion of `opensToSmallZariski`. -/
lemma opensToSmallZariski_def (S : Scheme.{u}) : S.opensToSmallZariski =
    MorphismProperty.Comma.lift S.restrictFunctor (fun U ↦ inferInstanceAs (IsOpenImmersion U.ι))
      (fun _ ↦ trivial) (fun _ ↦ trivial) := rfl

/-- The underlying scheme of `S.opensToSmallZariski.obj U` is `U.toScheme`. -/
@[simp, grind =] lemma opensToSmallZariski_obj_left (S : Scheme.{u}) (U : S.Opens) :
    (S.opensToSmallZariski.obj U).left = U.toScheme := rfl

/-- Applying `SmallZariski.forget S` to `S.opensToSmallZariski.obj U` yields `Over.mk U.ι`. -/
@[simp, grind =] lemma opensToSmallZariski_forget_obj (S : Scheme.{u}) (U : S.Opens) :
    (SmallZariski.forget S).obj (S.opensToSmallZariski.obj U) = Over.mk U.ι := rfl

/-- The underlying scheme morphism of `S.opensToSmallZariski.map i` is `S.homOfLE i.le`. -/
@[simp, grind =] lemma opensToSmallZariski_map_left (S : Scheme.{u}) {U V : S.Opens} (i : U ⟶ V) :
    (S.opensToSmallZariski.map i).left = S.homOfLE i.le := rfl

/-- Composing `S.opensToSmallZariski` with `SmallZariski.forget S` recovers `S.restrictFunctor`. -/
@[simp, grind =] theorem opensToSmallZariski_comp_forget (S : Scheme.{u}) :
    S.opensToSmallZariski ⋙ SmallZariski.forget S = S.restrictFunctor := rfl

/-- Small étale open-subscheme functor $\varepsilon_S : \mathrm{Opens}(S) \to S_{\text{ét}}$. -/
def opensToEtale (S : Scheme.{u}) : S.Opens ⥤ S.Etale :=
  MorphismProperty.Comma.lift S.restrictFunctor
    (fun U ↦ inferInstanceAs (Etale U.ι)) (fun _ ↦ trivial) (fun _ ↦ trivial)

/-- Definitional expansion of `opensToEtale`. -/
lemma opensToEtale_def (S : Scheme.{u}) : S.opensToEtale =
    MorphismProperty.Comma.lift S.restrictFunctor (fun U ↦ inferInstanceAs (Etale U.ι))
      (fun _ ↦ trivial) (fun _ ↦ trivial) := rfl

/-- The underlying scheme of `S.opensToEtale.obj U` is `U.toScheme`. -/
@[simp, grind =] lemma opensToEtale_obj_left (S : Scheme.{u}) (U : S.Opens) :
    (S.opensToEtale.obj U).left = U.toScheme := rfl

/-- Applying `Etale.forget S` to `S.opensToEtale.obj U` yields `Over.mk U.ι`. -/
@[simp, grind =] lemma opensToEtale_forget_obj (S : Scheme.{u}) (U : S.Opens) :
    (Etale.forget S).obj (S.opensToEtale.obj U) = Over.mk U.ι := rfl

/-- The underlying scheme morphism of `S.opensToEtale.map i` is `S.homOfLE i.le`. -/
@[simp, grind =] lemma opensToEtale_map_left (S : Scheme.{u}) {U V : S.Opens} (i : U ⟶ V) :
    (S.opensToEtale.map i).left = S.homOfLE i.le := rfl

/-- Composing `S.opensToEtale` with `Etale.forget S` recovers `S.restrictFunctor`. -/
@[simp, grind =] theorem opensToEtale_comp_forget (S : Scheme.{u}) :
    S.opensToEtale ⋙ Etale.forget S = S.restrictFunctor := rfl

/-- Quasi-inverse $(\mathrm{Sch}/S)_{\mathrm{open}} \to \mathrm{Opens}(S)$ via open range. -/
def smallZariskiToOpens (S : Scheme.{u}) : S.SmallZariski ⥤ S.Opens where
  obj Y := ((SmallZariski.forget S).obj Y).hom.opensRange
  map f := homOfLE fun _ ⟨y, hy⟩ ↦ ⟨((SmallZariski.forget S).map f).left y,
    (congrArg (fun h ↦ h y) (CategoryTheory.Over.w ((SmallZariski.forget S).map f))).trans hy⟩

/-- `S.smallZariskiToOpens` sends `Y` to the open range of its structure morphism. -/
@[simp, grind =] lemma smallZariskiToOpens_obj (S : Scheme.{u}) (Y : S.SmallZariski) :
    S.smallZariskiToOpens.obj Y = ((SmallZariski.forget S).obj Y).hom.opensRange := rfl

/-- Equivalence $\mathrm{Opens}(S) \xrightarrow{\sim} (\mathrm{Sch}/S)_{\mathrm{open}}$. -/
def opensEquivSmallZariski (S : Scheme.{u}) : S.Opens ≌ S.SmallZariski :=
  CategoryTheory.Equivalence.mk S.opensToSmallZariski S.smallZariskiToOpens
    (NatIso.ofComponents fun U ↦ eqToIso
      (show U = (S.opensToSmallZariski ⋙ S.smallZariskiToOpens).obj U from U.opensRange_ι.symm))
    (NatIso.ofComponents
      (fun Y ↦ (SmallZariski.forgetFullyFaithful S).preimageIso <| Over.isoMk
        ((SmallZariski.forget S).obj Y).hom.isoOpensRange.symm
        ((SmallZariski.forget S).obj Y).hom.isoOpensRange_inv_comp)
      (fun {Y Z} f ↦ (SmallZariski.forget S).map_injective <| by
        rw [Functor.map_comp, Functor.map_comp]
        change (SmallZariski.forget S).map ((S.smallZariskiToOpens ⋙ S.opensToSmallZariski).map f) ≫
            (SmallZariski.forget S).map ((SmallZariski.forgetFullyFaithful S).preimage _) =
          (SmallZariski.forget S).map ((SmallZariski.forgetFullyFaithful S).preimage _) ≫
            (SmallZariski.forget S).map f
        rw [(SmallZariski.forgetFullyFaithful S).map_preimage,
          (SmallZariski.forgetFullyFaithful S).map_preimage]
        ext1
        have hYZ : ((SmallZariski.forget S).obj Y).hom.opensRange ≤
            ((SmallZariski.forget S).obj Z).hom.opensRange := (S.smallZariskiToOpens.map f).le
        change S.homOfLE hYZ ≫ ((SmallZariski.forget S).obj Z).hom.isoOpensRange.inv =
          ((SmallZariski.forget S).obj Y).hom.isoOpensRange.inv ≫
            ((SmallZariski.forget S).map f).left
        rw [← cancel_mono ((SmallZariski.forget S).obj Z).hom, Category.assoc, Category.assoc,
          Scheme.Hom.isoOpensRange_inv_comp, Scheme.homOfLE_ι,
          CategoryTheory.Over.w ((SmallZariski.forget S).map f),
          Scheme.Hom.isoOpensRange_inv_comp]))

/-- The forward functor of `S.opensEquivSmallZariski` is `S.opensToSmallZariski`. -/
@[simp, grind =] lemma opensEquivSmallZariski_functor (S : Scheme.{u}) :
    S.opensEquivSmallZariski.functor = S.opensToSmallZariski := rfl

/-- The inverse functor of `S.opensEquivSmallZariski` is `S.smallZariskiToOpens`. -/
@[simp, grind =] lemma opensEquivSmallZariski_inverse (S : Scheme.{u}) :
    S.opensEquivSmallZariski.inverse = S.smallZariskiToOpens := rfl

/-- `S.opensToSmallZariski` is an equivalence of categories. -/
instance instIsEquivalenceOpensToSmallZariski (S : Scheme.{u}) :
    S.opensToSmallZariski.IsEquivalence := S.opensEquivSmallZariski.isEquivalence_functor

/-- `S.smallZariskiToOpens` is an equivalence of categories. -/
instance instIsEquivalenceSmallZariskiToOpens (S : Scheme.{u}) :
    S.smallZariskiToOpens.IsEquivalence := S.opensEquivSmallZariski.isEquivalence_inverse

/-- `S.restrictFunctor : S.Opens ⥤ Over S` is full. -/
instance instFullRestrictFunctor (S : Scheme.{u}) : S.restrictFunctor.Full :=
  opensToSmallZariski_comp_forget S ▸ inferInstance

/-- `S.restrictFunctor : S.Opens ⥤ Over S` is faithful. -/
instance instFaithfulRestrictFunctor (S : Scheme.{u}) : S.restrictFunctor.Faithful :=
  opensToSmallZariski_comp_forget S ▸ inferInstance

/-- `S.restrictFunctor : S.Opens ⥤ Over S` preserves all finite limits. -/
instance instPreservesFiniteLimitsRestrictFunctor (S : Scheme.{u}) :
    PreservesFiniteLimits S.restrictFunctor :=
  opensToSmallZariski_comp_forget S ▸ comp_preservesFiniteLimits _ _

/-- `S.restrictFunctor : S.Opens ⥤ Over S` is representably flat. -/
instance instRepresentablyFlatRestrictFunctor (S : Scheme.{u}) :
    RepresentablyFlat S.restrictFunctor := flat_of_preservesFiniteLimits _

/-- `S.restrictFunctor` is cover-preserving into `zariskiTopology.over S`. -/
theorem coverPreserving_restrictFunctor (S : Scheme.{u}) :
    CoverPreserving (Opens.grothendieckTopology S) (zariskiTopology.over S) S.restrictFunctor where
  cover_preserve {U R} hR := by
    rw [GrothendieckTopology.mem_over_iff, mem_grothendieckTopology_iff]
    let 𝒰 : (S.restrictFunctor.obj U).left.OpenCover :=
      { I₀ := Σ V : S.Opens, { f : V ⟶ U // R f }, X i := i.1.toScheme, f i := S.homOfLE i.2.1.le
        mem₀ := (presieve₀_mem_precoverage_iff _).mpr ⟨fun x ↦
          let ⟨V, f, hf, hxV⟩ := hR x.1 x.2
          ⟨⟨V, f, hf⟩, ⟨x.1, hxV⟩, Subtype.ext (by change (S.homOfLE f.le _).1 = x.1; simp)⟩,
          fun i ↦ inferInstanceAs (IsOpenImmersion (S.homOfLE i.2.1.le))⟩ }
    refine ⟨𝒰, fun _ _ ⟨i⟩ ↦ (Sieve.overEquiv_iff _ _).mpr ?_⟩
    have hw : (𝟙 i.1.toScheme) ≫ i.1.ι = 𝒰.f i ≫ (S.restrictFunctor.obj U).hom :=
      (Category.id_comp _).trans (S.homOfLE_ι i.2.1.le).symm
    have heq : (Over.homMk (𝒰.f i) rfl :
        Over.mk (𝒰.f i ≫ (S.restrictFunctor.obj U).hom) ⟶ S.restrictFunctor.obj U) =
        Over.homMk (𝟙 i.1.toScheme) hw ≫ S.restrictFunctor.map i.2.1 := by
      ext1; dsimp [𝒰]; exact (Category.id_comp _).symm
    rw [heq]; exact Sieve.downward_closed _ (Sieve.image_mem_functorPushforward _ R i.2.2) _

/-- `S.restrictFunctor` is continuous into `zariskiTopology.over S`. -/
instance instIsContinuousRestrictFunctor (S : Scheme.{u}) :
    S.restrictFunctor.IsContinuous (Opens.grothendieckTopology S) (zariskiTopology.over S) :=
  Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
    (coverPreserving_restrictFunctor S)

/-- `S.restrictFunctor` is cocontinuous into `zariskiTopology.over S`. -/
instance instIsCocontinuousRestrictFunctor (S : Scheme.{u}) :
    S.restrictFunctor.IsCocontinuous (Opens.grothendieckTopology S) (zariskiTopology.over S) where
  cover_lift {U R} hR x hxU := by
    let U' : S.Opens := U
    rw [GrothendieckTopology.mem_over_iff, mem_grothendieckTopology_iff] at hR
    obtain ⟨𝒰, hle⟩ := hR; obtain ⟨i, y, hy⟩ := 𝒰.exists_eq ⟨x, hxU⟩
    let fiU : 𝒰.X i ⟶ U'.toScheme := 𝒰.f i; have : IsOpenImmersion fiU := 𝒰.map_prop i
    let V : S.Opens := (fiU ≫ U'.ι).opensRange; have hVU : V ≤ U := fun _ ⟨w, hw⟩ ↦ hw ▸ (fiU w).2
    refine ⟨V, homOfLE hVU, ?_, ⟨y, by
      rw [Scheme.Hom.comp_apply]; have hy' : fiU y = ⟨x, hxU⟩ := hy; rw [hy']; rfl⟩⟩
    have hfac : S.restrictFunctor.map (homOfLE hVU) =
        Over.homMk (fiU ≫ U'.ι).isoOpensRange.inv
            (Scheme.Hom.isoOpensRange_inv_comp (fiU ≫ U'.ι)) ≫
          (Over.homMk fiU rfl : Over.mk (fiU ≫ U'.ι) ⟶ S.restrictFunctor.obj U) := by
      ext1; change S.homOfLE hVU = (fiU ≫ U'.ι).isoOpensRange.inv ≫ fiU
      rw [← cancel_mono U'.ι, Scheme.homOfLE_ι, Category.assoc]
      exact (Scheme.Hom.isoOpensRange_inv_comp (fiU ≫ U'.ι)).symm
    change R (S.restrictFunctor.map (homOfLE hVU))
    rw [hfac]; exact R.downward_closed ((Sieve.overEquiv_iff R (𝒰.f i)).mp (hle _ _ ⟨i⟩)) _

/-- `SmallZariski.forget S` is continuous into `zariskiTopology.over S`. -/
instance instIsContinuousSmallZariskiForget (S : Scheme.{u}) :
    (SmallZariski.forget S).IsContinuous S.smallZariskiTopology (zariskiTopology.over S) :=
  have : RepresentablyFlat (SmallZariski.forget S) := flat_of_preservesFiniteLimits _
  Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
    (@Functor.coverPreserving_restrictedTopology _ _ _ _ (SmallZariski.forget S) _
      (locallyCoverDense_of_le (P := @IsOpenImmersion) (Q := @IsOpenImmersion) S le_rfl) _ _)

/-- `SmallZariski.forget S` is cocontinuous into `zariskiTopology.over S`. -/
instance instIsCocontinuousSmallZariskiForget (S : Scheme.{u}) :
    (SmallZariski.forget S).IsCocontinuous S.smallZariskiTopology (zariskiTopology.over S) :=
  inferInstanceAs <| (MorphismProperty.Over.forget @IsOpenImmersion ⊤ S).IsCocontinuous
    ((MorphismProperty.Over.forget @IsOpenImmersion ⊤ S).restrictedTopology
      (zariskiTopology.over S)) (zariskiTopology.over S)

/-- `S.opensToSmallZariski` is cover-preserving into `S.smallZariskiTopology`. -/
theorem coverPreserving_opensToSmallZariski (S : Scheme.{u}) :
    CoverPreserving (Opens.grothendieckTopology S) S.smallZariskiTopology S.opensToSmallZariski :=
  CoverPreserving.of_comp_of_isCocontinuous (J := Opens.grothendieckTopology S)
    (K := S.smallZariskiTopology) (L := zariskiTopology.over S) (SmallZariski.forget S)
    (coverPreserving_restrictFunctor S)

/-- `S.opensToSmallZariski` is cocontinuous into `S.smallZariskiTopology`. -/
instance instIsCocontinuousOpensToSmallZariski (S : Scheme.{u}) :
    S.opensToSmallZariski.IsCocontinuous (Opens.grothendieckTopology S)
      S.smallZariskiTopology where
  cover_lift {U R} hR := (Opens.grothendieckTopology S).superset_covering
    (fun _ f hf ↦ by
      have hf' : (Sieve.functorPullback (SmallZariski.forget S)
        (R.functorPushforward (SmallZariski.forget S))).arrows (S.opensToSmallZariski.map f) := hf
      rwa [Sieve.functorPullback_functorPushforward_eq (SmallZariski.forget S)] at hf')
    (S.restrictFunctor.cover_lift (Opens.grothendieckTopology S) (zariskiTopology.over S)
      ((CoverPreserving.of_isContinuous (SmallZariski.forget S) S.smallZariskiTopology
        (zariskiTopology.over S)).cover_preserve hR))

/-- `S.smallZariskiToOpens` is cocontinuous into `Opens.grothendieckTopology S`. -/
instance instIsCocontinuousSmallZariskiToOpens (S : Scheme.{u}) :
    S.smallZariskiToOpens.IsCocontinuous S.smallZariskiTopology (Opens.grothendieckTopology S) :=
  (S.opensEquivSmallZariski.symm.toAdjunction.isCocontinuous_iff_coverPreserving
    S.smallZariskiTopology (Opens.grothendieckTopology S)).mpr
    (coverPreserving_opensToSmallZariski S)

/-- `S.opensEquivSmallZariski.inverse` exhibits `S.SmallZariski` as a dense subsite of `S.Opens`. -/
instance instIsDenseSubsiteSmallZariskiToOpens (S : Scheme.{u}) :
    S.opensEquivSmallZariski.inverse.IsDenseSubsite S.smallZariskiTopology
      (Opens.grothendieckTopology S) :=
  @Equivalence.isDenseSubsite_inverse_of_isCocontinuous _ _ (Opens.grothendieckTopology S) _ _
    S.smallZariskiTopology S.opensEquivSmallZariski
    (instIsCocontinuousOpensToSmallZariski S) (instIsCocontinuousSmallZariskiToOpens S)

/-- `S.opensToSmallZariski` exhibits `S.Opens` as a dense subsite of `S.SmallZariski`. -/
instance instIsDenseSubsiteOpensToSmallZariski (S : Scheme.{u}) :
    S.opensToSmallZariski.IsDenseSubsite (Opens.grothendieckTopology S) S.smallZariskiTopology :=
  inferInstanceAs <| S.opensEquivSmallZariski.functor.IsDenseSubsite
    (Opens.grothendieckTopology S) S.smallZariskiTopology

/-- `S.opensToSmallZariski` is continuous into `S.smallZariskiTopology`. -/
instance instIsContinuousOpensToSmallZariski (S : Scheme.{u}) :
    S.opensToSmallZariski.IsContinuous (Opens.grothendieckTopology S) S.smallZariskiTopology :=
  inferInstance

/-- `S.smallZariskiToOpens` is continuous into `Opens.grothendieckTopology S`. -/
instance instIsContinuousSmallZariskiToOpens (S : Scheme.{u}) :
    S.smallZariskiToOpens.IsContinuous S.smallZariskiTopology (Opens.grothendieckTopology S) :=
  have : S.smallZariskiToOpens.IsDenseSubsite S.smallZariskiTopology
    (Opens.grothendieckTopology S) := instIsDenseSubsiteSmallZariskiToOpens S; inferInstance

/-- Sheaf equivalence $\mathrm{Sh}(\mathrm{Opens}(S), \mathcal{A}) \simeq
\mathrm{Sh}(S.\mathrm{SmallZariski}, \mathcal{A})$. -/
def sheafOpensEquivSmallZariski (S : Scheme.{u}) (A : Type*) [Category* A] :
    Sheaf (Opens.grothendieckTopology S) A ≌ Sheaf S.smallZariskiTopology A :=
  S.opensEquivSmallZariski.sheafCongr (Opens.grothendieckTopology S) S.smallZariskiTopology A

/-- Definitional expansion of `sheafOpensEquivSmallZariski`. -/
lemma sheafOpensEquivSmallZariski_def (S : Scheme.{u}) (A : Type*) [Category* A] :
    S.sheafOpensEquivSmallZariski A = S.opensEquivSmallZariski.sheafCongr
      (Opens.grothendieckTopology S) S.smallZariskiTopology A := rfl

/-- The inverse functor of `S.sheafOpensEquivSmallZariski A` is continuous pushforward along
`S.opensToSmallZariski`. -/
@[simp, grind =] lemma sheafOpensEquivSmallZariski_inverse (S : Scheme.{u}) (A : Type*)
    [Category* A] : (S.sheafOpensEquivSmallZariski A).inverse = (S.opensToSmallZariski
      |>.sheafPushforwardContinuous A (Opens.grothendieckTopology S) S.smallZariskiTopology) := rfl

/-- The forward functor of `S.sheafOpensEquivSmallZariski A` is continuous pushforward along
`S.smallZariskiToOpens`. -/
@[simp, grind =] lemma sheafOpensEquivSmallZariski_functor (S : Scheme.{u}) (A : Type*)
    [Category* A] : (S.sheafOpensEquivSmallZariski A).functor = (S.smallZariskiToOpens
      |>.sheafPushforwardContinuous A S.smallZariskiTopology (Opens.grothendieckTopology S)) := rfl

private lemma isSheafFor_opens_of_isSheaf_top {C : Type*} [Category* C] {P : Cᵒᵖ ⥤ Type v}
    {X : Scheme.{u}} (Φ : X.Opens ⥤ C) {T : C} (eTop : Φ.obj ⊤ ≅ T)
    (hP : Presieve.IsSheaf (Opens.grothendieckTopology X) (Φ.op ⋙ P))
    {ι : Type*} (U : ι → X.Opens) (hU : iSup U = ⊤) (f : ∀ i, Φ.obj (U i) ⟶ T)
    (hf : ∀ i, Φ.map (homOfLE (le_top : U i ≤ ⊤)) ≫ eTop.hom = f i) :
    Presieve.IsSheafFor P (Presieve.ofArrows (fun i ↦ Φ.obj (U i)) f) := by
  rw [Presieve.isSheafFor_arrows_iff]; intro x hx
  let R₀ : Presieve (⊤ : X.Opens) := Presieve.ofArrows U (fun _ ↦ homOfLE le_top)
  have hS : Sieve.generate R₀ ∈ Opens.grothendieckTopology X ⊤ := fun y _ ↦
    let ⟨i, hyi⟩ := Opens.mem_iSup.mp (hU.symm ▸ trivial : y ∈ iSup U)
    ⟨U i, homOfLE le_top, ⟨U i, 𝟙 _, homOfLE le_top, ⟨i⟩, Category.id_comp _⟩, hyi⟩
  have hR₀ : R₀.IsSheafFor (Φ.op ⋙ P) := (Presieve.isSheafFor_iff_generate R₀).mpr (hP _ hS)
  rw [Presieve.isSheafFor_arrows_iff] at hR₀
  obtain ⟨s₀, hs₀, huniq⟩ := hR₀ x fun i j V f₁ f₂ _ ↦ hx i j (Φ.obj V) (Φ.map f₁) (Φ.map f₂) (by
    rw [← hf i, ← hf j, ← Category.assoc, ← Category.assoc, ← Φ.map_comp, ← Φ.map_comp]; congr 2)
  let s₀' : P.obj (op (Φ.obj ⊤)) := s₀
  refine ⟨P.map eTop.inv.op s₀', fun i ↦ ?_, fun s' hs' ↦ ?_⟩
  · rw [← Functor.map_comp_apply, ← op_comp, show f i ≫ eTop.inv = Φ.map (homOfLE le_top) by
      rw [← hf i, Category.assoc, eTop.hom_inv_id, Category.comp_id]]
    exact hs₀ i
  · have hs'₀ : P.map eTop.hom.op s' = s₀' := huniq _ fun i ↦ by
      change P.map (Φ.map (homOfLE (le_top : U i ≤ ⊤))).op (P.map eTop.hom.op s') = x i
      rw [← Functor.map_comp_apply, ← op_comp, hf i]; exact hs' i
    calc s' = P.map (eTop.inv ≫ eTop.hom).op s' := by rw [eTop.inv_hom_id, op_id, P.map_id]; rfl
      _ = P.map eTop.inv.op s₀' := by rw [op_comp, Functor.map_comp_apply, hs'₀]

/-- Big-versus-small Zariski sheaf criterion on `Scheme.{u}`. -/
theorem isSheaf_zariskiTopology_iff_forall_opens (F : Scheme.{u}ᵒᵖ ⥤ Type v) :
    Presieve.IsSheaf zariskiTopology F ↔ ∀ X : Scheme.{u},
      Presieve.IsSheaf (Opens.grothendieckTopology X)
        ((X.restrictFunctor ⋙ Over.forget X).op ⋙ F) := by
  refine ⟨fun hF X ↦ ?_, fun hF ↦ ?_⟩
  · have := Functor.isContinuous_comp X.restrictFunctor (Over.forget X)
      (Opens.grothendieckTopology X) (zariskiTopology.over X) zariskiTopology
    exact Functor.op_comp_isSheaf_of_isSheaf_type (X.restrictFunctor ⋙ Over.forget X)
      (Opens.grothendieckTopology X) hF
  · rw [zariskiTopology_eq, Presieve.isSheaf_pretopology]; intro X R hR
    obtain ⟨𝒰, rfl⟩ := exists_cover_of_mem_pretopology hR
    have (i : 𝒰.I₀) : IsOpenImmersion (𝒰.f i) := 𝒰.map_prop i
    let U (i : 𝒰.I₀) : X.Opens := (𝒰.f i).opensRange
    have hU : iSup U = ⊤ := top_le_iff.mp fun x _ ↦
      let ⟨i, y, hy⟩ := 𝒰.exists_eq x; Opens.mem_iSup.mpr ⟨i, y, hy⟩
    let e (i : 𝒰.I₀) : 𝒰.X i ≅ (U i).toScheme := (𝒰.f i).isoOpensRange
    rw [show 𝒰.f = fun i ↦ (e i).hom ≫ (U i).ι from
      funext fun i ↦ (Scheme.Hom.isoOpensRange_hom_ι (𝒰.f i)).symm]
    exact (Presieve.isSheafFor_ofArrows_comp_iff (fun i ↦ (U i).ι) e).mpr <|
      isSheafFor_opens_of_isSheaf_top (X.restrictFunctor ⋙ Over.forget X) X.topIso (hF X) U hU _
        fun i ↦ by change X.homOfLE (le_top : U i ≤ ⊤) ≫ X.topIso.hom = (U i).ι; simp

/-- Big-versus-small Zariski sheaf criterion on `Over S`. -/
theorem isSheaf_over_zariskiTopology_iff_forall_opens {S : Scheme.{u}}
    (G : (Over S)ᵒᵖ ⥤ Type v) :
    Presieve.IsSheaf (zariskiTopology.over S) G ↔ ∀ T : Over S,
      Presieve.IsSheaf (Opens.grothendieckTopology T.left)
        ((T.left.restrictFunctor ⋙ Over.map T.hom).op ⋙ G) := by
  refine ⟨fun hG T ↦ ?_, fun hG ↦ ?_⟩
  · have := Functor.isContinuous_comp T.left.restrictFunctor (Over.map T.hom)
      (Opens.grothendieckTopology T.left) (zariskiTopology.over T.left) (zariskiTopology.over S)
    exact Functor.op_comp_isSheaf_of_isSheaf_type (T.left.restrictFunctor ⋙ Over.map T.hom)
      (Opens.grothendieckTopology T.left) hG
  · rw [zariskiTopology, grothendieckTopology, over_toGrothendieck_eq_toGrothendieck_comap_forget,
      ← Precoverage.toGrothendieck_toPretopology_eq_toGrothendieck, Presieve.isSheaf_pretopology]
    intro T R hR; obtain ⟨ι, Z, g, rfl⟩ := R.exists_eq_ofArrows
    simp only [Precoverage.toPretopology_toPrecoverage, Precoverage.mem_comap_iff,
      Presieve.map_ofArrows, ofArrows_mem_precoverage_iff, Over.forget_map] at hR
    obtain ⟨hsurj, hopen⟩ := hR; let U (i : ι) : T.left.Opens := (g i).left.opensRange
    have hU : iSup U = ⊤ := top_le_iff.mp fun x _ ↦
      let ⟨i, y, hy⟩ := hsurj x; Opens.mem_iSup.mpr ⟨i, y, hy⟩
    let e (i : ι) : Z i ≅ Over.mk ((U i).ι ≫ T.hom) :=
      Over.isoMk (g i).left.isoOpensRange (by simp [U])
    rw [show g = fun i ↦ (e i).hom ≫ Over.homMk (U i).ι by ext i : 2; simp [e, U]]
    exact (Presieve.isSheafFor_ofArrows_comp_iff _ e).mpr <|
      isSheafFor_opens_of_isSheaf_top (T.left.restrictFunctor ⋙ Over.map T.hom)
        (Over.isoMk T.left.topIso (by simp)) (hG T) U hU _ fun i ↦ by
          ext1; change T.left.homOfLE (le_top : U i ≤ ⊤) ≫ T.left.topIso.hom = (U i).ι; simp

/-- `X.opensToEtale : X.Opens ⥤ X.Etale` is full. -/
instance instFullOpensToEtale (X : Scheme.{u}) : X.opensToEtale.Full :=
  (Functor.FullyFaithful.ofCompFaithful (G := Etale.forget X)
    (by rw [opensToEtale_comp_forget]; exact Functor.FullyFaithful.ofFullyFaithful _)).full

/-- `X.opensToEtale : X.Opens ⥤ X.Etale` is faithful. -/
instance instFaithfulOpensToEtale (X : Scheme.{u}) : X.opensToEtale.Faithful :=
  Functor.Faithful.of_comp X.opensToEtale (Etale.forget X)

/-- `X.opensToEtale : X.Opens ⥤ X.Etale` preserves all finite limits. -/
instance instPreservesFiniteLimitsOpensToEtale (X : Scheme.{u}) :
    PreservesFiniteLimits X.opensToEtale := ⟨fun J _ _ ↦ by
  have : PreservesLimitsOfShape J (X.opensToEtale ⋙ Etale.forget X) := by
    rw [opensToEtale_comp_forget]; infer_instance
  exact preservesLimitsOfShape_of_reflects_of_preserves X.opensToEtale (Etale.forget X)⟩

/-- `X.opensToEtale : X.Opens ⥤ X.Etale` is representably flat. -/
instance instRepresentablyFlatOpensToEtale (X : Scheme.{u}) :
    RepresentablyFlat X.opensToEtale := flat_of_preservesFiniteLimits _

/-- `X.opensToEtale` is cover-preserving into `X.smallNisnevichTopology`. -/
theorem coverPreserving_opensToEtale_smallNisnevich (X : Scheme.{u}) :
    CoverPreserving (Opens.grothendieckTopology X) X.smallNisnevichTopology X.opensToEtale where
  cover_preserve {U R} hR := by
    let I := Σ V : X.Opens, { f : V ⟶ U // R f }
    let g (i : I) : X.opensToEtale.obj i.1 ⟶ X.opensToEtale.obj U := X.opensToEtale.map i.2.1
    have hzar : Presieve.ofArrows (fun i : I ↦ (X.opensToEtale.obj i.1).left)
        (fun i : I ↦ (g i).left) ∈ zariskiPrecoverage (X.opensToEtale.obj U).left := by
      rw [ofArrows_mem_precoverage_iff]
      exact ⟨fun x ↦ let ⟨V, f, hf, hxV⟩ := hR x.1 x.2
        ⟨⟨V, f, hf⟩, ⟨x.1, hxV⟩, Subtype.ext (by change (X.homOfLE f.le _).1 = x.1; simp)⟩,
        fun i ↦ inferInstanceAs (IsOpenImmersion (X.homOfLE i.2.1.le))⟩
    refine X.smallNisnevichTopology.superset_covering ?_
      ((ofArrows_mem_smallNisnevichTopology_iff g).mpr (isNisnevichCovering_of_zariski hzar))
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro W h ⟨i⟩; exact Sieve.image_mem_functorPushforward X.opensToEtale R i.2.2

/-- `X.opensToEtale` is continuous into `X.smallNisnevichTopology`. -/
instance instIsContinuousOpensToEtaleSmallNisnevich (X : Scheme.{u}) :
    X.opensToEtale.IsContinuous (Opens.grothendieckTopology X) X.smallNisnevichTopology :=
  Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
    (coverPreserving_opensToEtale_smallNisnevich X)

/-- `𝟭 X.Etale` is cover-preserving from `X.smallNisnevichTopology` to `X.smallEtaleTopology`. -/
theorem coverPreserving_id_smallNisnevich_smallEtale (X : Scheme.{u}) :
    CoverPreserving X.smallNisnevichTopology X.smallEtaleTopology (𝟭 X.Etale) :=
  ⟨fun {U R} hR ↦ by simpa using (smallNisnevichTopology_le_smallEtaleTopology X U hR : R ∈ _)⟩

/-- `𝟭 X.Etale` is continuous from `X.smallNisnevichTopology` to `X.smallEtaleTopology`. -/
instance instIsContinuousIdSmallNisnevichSmallEtale (X : Scheme.{u}) :
    (𝟭 X.Etale).IsContinuous X.smallNisnevichTopology X.smallEtaleTopology :=
  Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
    (coverPreserving_id_smallNisnevich_smallEtale X)

/-- `X.opensToEtale` is cover-preserving into `X.smallEtaleTopology`. -/
theorem coverPreserving_opensToEtale_smallEtale (X : Scheme.{u}) :
    CoverPreserving (Opens.grothendieckTopology X) X.smallEtaleTopology X.opensToEtale :=
  CoverPreserving.comp (Opens.grothendieckTopology X) X.smallNisnevichTopology
    (coverPreserving_opensToEtale_smallNisnevich X)
    (coverPreserving_id_smallNisnevich_smallEtale X)

/-- `X.opensToEtale` is continuous into `X.smallEtaleTopology`. -/
instance instIsContinuousOpensToEtaleSmallEtale (X : Scheme.{u}) :
    X.opensToEtale.IsContinuous (Opens.grothendieckTopology X) X.smallEtaleTopology :=
  Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
    (coverPreserving_opensToEtale_smallEtale X)

/-- Direct-image functor $\pi_*$ from small étale to small Nisnevich sheaves. -/
def smallEtaleToNisnevichPushforward (X : Scheme.{u}) (A : Type u₁) [Category* A] :
    Sheaf X.smallEtaleTopology A ⥤ Sheaf X.smallNisnevichTopology A :=
  (𝟭 X.Etale).sheafPushforwardContinuous A X.smallNisnevichTopology X.smallEtaleTopology

/-- Definitional expansion of `smallEtaleToNisnevichPushforward`. -/
lemma smallEtaleToNisnevichPushforward_def (X : Scheme.{u}) (A : Type u₁) [Category* A] :
    X.smallEtaleToNisnevichPushforward A =
      (𝟭 X.Etale).sheafPushforwardContinuous A X.smallNisnevichTopology X.smallEtaleTopology := rfl

/-- Direct-image functor $\varepsilon_{X,*}^{\mathrm{Nis}}$ from small Nisnevich to opens. -/
def smallNisnevichToOpensPushforward (X : Scheme.{u}) (A : Type u₁) [Category* A] :
    Sheaf X.smallNisnevichTopology A ⥤ Sheaf (Opens.grothendieckTopology X) A :=
  X.opensToEtale.sheafPushforwardContinuous A (Opens.grothendieckTopology X)
    X.smallNisnevichTopology

/-- Definitional expansion of `smallNisnevichToOpensPushforward`. -/
lemma smallNisnevichToOpensPushforward_def (X : Scheme.{u}) (A : Type u₁) [Category* A] :
    X.smallNisnevichToOpensPushforward A = X.opensToEtale.sheafPushforwardContinuous A
      (Opens.grothendieckTopology X) X.smallNisnevichTopology := rfl

/-- Direct-image functor $\varepsilon_{X,*}$ from small étale to Zariski sheaves. -/
def smallEtaleToOpensPushforward (X : Scheme.{u}) (A : Type u₁) [Category* A] :
    Sheaf X.smallEtaleTopology A ⥤ Sheaf (Opens.grothendieckTopology X) A :=
  X.opensToEtale.sheafPushforwardContinuous A (Opens.grothendieckTopology X) X.smallEtaleTopology

/-- Definitional expansion of `smallEtaleToOpensPushforward`. -/
lemma smallEtaleToOpensPushforward_def (X : Scheme.{u}) (A : Type u₁) [Category* A] :
    X.smallEtaleToOpensPushforward A = X.opensToEtale.sheafPushforwardContinuous A
      (Opens.grothendieckTopology X) X.smallEtaleTopology := rfl

/-- Natural isomorphism $\varepsilon_{X,*}^{\mathrm{Nis}} \circ \pi_* \cong \varepsilon_{X,*}$. -/
def smallEtaleToOpensPushforwardCompIso (X : Scheme.{u}) (A : Type u₁) [Category* A] :
    X.smallEtaleToNisnevichPushforward A ⋙ X.smallNisnevichToOpensPushforward A ≅
      X.smallEtaleToOpensPushforward A :=
  Functor.sheafPushforwardContinuousComp' X.opensToEtale.rightUnitor A
    (Opens.grothendieckTopology X) X.smallNisnevichTopology X.smallEtaleTopology

private def idSheafPullbackAux {C : Type*} [Category* C] {A : Type*} [Category* A]
    (J K : GrothendieckTopology C) [HasWeakSheafify K A] :
    Sheaf J A ⥤ Sheaf K A := sheafToPresheaf J A ⋙ presheafToSheaf K A

private def idSheafAdjunctionAux {C : Type*} [Category* C] {A : Type*} [Category* A]
    (J K : GrothendieckTopology C) [(𝟭 C).IsContinuous J K] [HasWeakSheafify K A] :
    idSheafPullbackAux J K ⊣ (𝟭 C).sheafPushforwardContinuous A J K :=
  (sheafificationAdjunction K A).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf J A) (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)

/-- Pushforward along `𝟭 C` is a right adjoint when `K` admits weak sheafification. -/
scoped instance instIsRightAdjointIdSheafPushforwardContinuous {C : Type*} [Category* C]
    (A : Type*) [Category* A] (J K : GrothendieckTopology C) [(𝟭 C).IsContinuous J K]
    [HasWeakSheafify K A] : ((𝟭 C).sheafPushforwardContinuous A J K).IsRightAdjoint :=
  (idSheafAdjunctionAux J K).isRightAdjoint

/-- `X.smallEtaleToNisnevichPushforward A` is a right adjoint under weak sheafification. -/
instance instIsRightAdjointSmallEtaleToNisnevichPushforward (X : Scheme.{u}) (A : Type u₁)
    [Category* A] [HasWeakSheafify X.smallEtaleTopology A] :
    (X.smallEtaleToNisnevichPushforward A).IsRightAdjoint :=
  instIsRightAdjointIdSheafPushforwardContinuous A X.smallNisnevichTopology X.smallEtaleTopology

/-- Inverse-image left adjoint $\pi^*$ from small Nisnevich to small étale sheaves. -/
def smallNisnevichToEtalePullback (X : Scheme.{u}) (A : Type u₁) [Category* A]
    [HasWeakSheafify X.smallEtaleTopology A] :
    Sheaf X.smallNisnevichTopology A ⥤ Sheaf X.smallEtaleTopology A :=
  (𝟭 X.Etale).sheafPullback A X.smallNisnevichTopology X.smallEtaleTopology

/-- Definitional expansion of `smallNisnevichToEtalePullback`. -/
lemma smallNisnevichToEtalePullback_def (X : Scheme.{u}) (A : Type u₁) [Category* A]
    [HasWeakSheafify X.smallEtaleTopology A] : X.smallNisnevichToEtalePullback A =
      (𝟭 X.Etale).sheafPullback A X.smallNisnevichTopology X.smallEtaleTopology := rfl

/-- Adjunction $\pi^* \dashv \pi_*$ between small Nisnevich and small étale sheaves. -/
def smallNisnevichToEtaleAdjunction (X : Scheme.{u}) (A : Type u₁) [Category* A]
    [HasWeakSheafify X.smallEtaleTopology A] :
    X.smallNisnevichToEtalePullback A ⊣ X.smallEtaleToNisnevichPushforward A :=
  (𝟭 X.Etale).sheafAdjunctionContinuous A X.smallNisnevichTopology X.smallEtaleTopology

/-- $\pi^*$ preserves finite limits when `A` has finite limits and sheafification. -/
instance instPreservesFiniteLimitsSmallNisnevichToEtalePullback (X : Scheme.{u}) (A : Type u₁)
    [Category* A] [HasFiniteLimits A] [HasSheafify X.smallEtaleTopology A] :
    PreservesFiniteLimits (X.smallNisnevichToEtalePullback A) :=
  have : PreservesFiniteLimits (idSheafPullbackAux (A := A) X.smallNisnevichTopology
    X.smallEtaleTopology) := comp_preservesFiniteLimits _ _
  preservesFiniteLimits_of_natIso (Adjunction.leftAdjointUniq
    (X.smallNisnevichToEtaleAdjunction A)
    (idSheafAdjunctionAux X.smallNisnevichTopology X.smallEtaleTopology)).symm

/-- Pointwise left Kan extensions along `X.opensToEtale.op` exist for `[Category.{u} A]` with
`u`-small colimits. -/
instance instHasPointwiseLeftKanExtensionOpensToEtaleOp (X : Scheme.{u}) {A : Type u₁}
    [Category.{u} A] [HasColimitsOfSize.{u, u} A] (F : X.Opensᵒᵖ ⥤ A) :
    X.opensToEtale.op.HasPointwiseLeftKanExtension F := fun Z ↦
  have : EssentiallySmall.{u} (CostructuredArrow X.opensToEtale.op Z) :=
    essentiallySmall_of_small_of_locallySmall _
  have := hasColimitsOfShape_of_essentiallySmall (CostructuredArrow X.opensToEtale.op Z) A
  inferInstance

/-- Left Kan extensions along `X.opensToEtale.op` exist for `[Category.{u} A]` with `u`-small
colimits. -/
instance instHasLeftKanExtensionOpensToEtaleOp (X : Scheme.{u}) {A : Type u₁}
    [Category.{u} A] [HasColimitsOfSize.{u, u} A] (F : X.Opensᵒᵖ ⥤ A) :
    X.opensToEtale.op.HasLeftKanExtension F := inferInstance

/-- `X.opensToEtale.op.lan` preserves finite limits for a concrete `[Category.{u} A]` with finite
limits and `u`-small colimits whose forgetful functor preserves finite limits and filtered colimits
and reflects isomorphisms. -/
instance instPreservesFiniteLimitsLanOpensToEtaleOp (X : Scheme.{u}) (A : Type u₁)
    [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
    [∀ Y Z, FunLike (FA Y Z) (CA Y) (CA Z)] [ConcreteCategory.{u} A FA]
    [PreservesFiniteLimits (CategoryTheory.forget A)] [HasFiniteLimits A]
    [HasColimitsOfSize.{u, u} A] [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]
    [(CategoryTheory.forget A).ReflectsIsomorphisms] :
    PreservesFiniteLimits (X.opensToEtale.op.lan : (X.Opensᵒᵖ ⥤ A) ⥤ X.Etaleᵒᵖ ⥤ A) := by
  let G := X.opensToEtale
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{u}; intro J _ _
  apply preservesLimitsOfShape_of_evaluation (G.op.lan : (X.Opensᵒᵖ ⥤ A) ⥤ X.Etaleᵒᵖ ⥤ A) J; intro Y
  have : EssentiallySmall.{u} (CostructuredArrow G.op Y) :=
    essentiallySmall_of_small_of_locallySmall _
  have := hasColimitsOfShape_of_essentiallySmall (CostructuredArrow G.op Y) A
  have := IsFiltered.of_equivalence (structuredArrowOpEquivalence G (unop Y))
  let e := equivSmallModel.{u} (CostructuredArrow G.op Y)
  have := IsFiltered.of_equivalence e
  have := preservesColimitsOfShape_of_equiv e.symm (CategoryTheory.forget A)
  have : ReflectsLimitsOfShape J (CategoryTheory.forget A) :=
    reflectsLimitsOfShape_of_reflectsIsomorphisms
  refine preservesLimitsOfShape_of_natIso (NatIso.ofComponents
    (fun F ↦ G.op.leftKanExtensionObjIsoColimit F Y) (fun {F₁ F₂} φ ↦ ?_) :
      (G.op.lan : (X.Opensᵒᵖ ⥤ A) ⥤ X.Etaleᵒᵖ ⥤ A) ⋙
        (CategoryTheory.evaluation X.Etaleᵒᵖ A).obj Y ≅
        (Functor.whiskeringLeft _ _ A).obj (CostructuredArrow.proj G.op Y) ⋙ colim).symm
  apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit G.op F₁ Y).hom_ext; intro T
  let ψ : G.op.leftKanExtension F₁ ⟶ G.op.leftKanExtension F₂ :=
    Functor.descOfIsLeftKanExtension _ (G.op.leftKanExtensionUnit F₁)
      (G.op.leftKanExtension F₂) (φ ≫ G.op.leftKanExtensionUnit F₂)
  have hnat := ψ.naturality T.hom
  have hunit : (G.op.leftKanExtensionUnit F₁).app T.left ≫ ψ.app (G.op.obj T.left) =
      φ.app T.left ≫ (G.op.leftKanExtensionUnit F₂).app T.left :=
    Functor.descOfIsLeftKanExtension_fac_app _ (G.op.leftKanExtensionUnit F₁)
      (G.op.leftKanExtension F₂) (φ ≫ G.op.leftKanExtensionUnit F₂) T.left
  change ((G.op.leftKanExtensionUnit F₁).app T.left ≫ (G.op.leftKanExtension F₁).map T.hom) ≫
      ψ.app Y ≫ (G.op.leftKanExtensionObjIsoColimit F₂ Y).hom =
    ((G.op.leftKanExtensionUnit F₁).app T.left ≫ (G.op.leftKanExtension F₁).map T.hom) ≫
      (G.op.leftKanExtensionObjIsoColimit F₁ Y).hom ≫
        colimMap ((CostructuredArrow.proj G.op Y).whiskerLeft φ)
  rw [Category.assoc, reassoc_of% hnat, ← Category.assoc, hunit, Category.assoc, Category.assoc,
    G.op.ι_leftKanExtensionObjIsoColimit_hom F₂ Y T,
    reassoc_of% (G.op.ι_leftKanExtensionObjIsoColimit_hom F₁ Y T), ι_colimMap,
    Functor.whiskerLeft_app]
  rfl
section OpensPullback
variable (X : Scheme.{u}) (A : Type u₁) [Category* A]
  [∀ F : X.Opensᵒᵖ ⥤ A, X.opensToEtale.op.HasLeftKanExtension F]
/-- `X.smallNisnevichToOpensPushforward A` is a right adjoint when weak sheafification holds. -/
instance instIsRightAdjointSmallNisnevichToOpensPushforward
    [HasWeakSheafify X.smallNisnevichTopology A] :
    (X.smallNisnevichToOpensPushforward A).IsRightAdjoint :=
  inferInstanceAs <| (X.opensToEtale.sheafPushforwardContinuous A (Opens.grothendieckTopology X)
    X.smallNisnevichTopology).IsRightAdjoint

/-- `X.smallEtaleToOpensPushforward A` is a right adjoint when weak sheafification holds. -/
instance instIsRightAdjointSmallEtaleToOpensPushforward [HasWeakSheafify X.smallEtaleTopology A] :
    (X.smallEtaleToOpensPushforward A).IsRightAdjoint :=
  inferInstanceAs <| (X.opensToEtale.sheafPushforwardContinuous A (Opens.grothendieckTopology X)
    X.smallEtaleTopology).IsRightAdjoint

/-- Inverse-image left adjoint $\varepsilon_X^{\mathrm{Nis},*}$ into small Nisnevich sheaves. -/
def opensToSmallNisnevichPullback [HasWeakSheafify X.smallNisnevichTopology A] :
    Sheaf (Opens.grothendieckTopology X) A ⥤ Sheaf X.smallNisnevichTopology A :=
  X.opensToEtale.sheafPullback A (Opens.grothendieckTopology X) X.smallNisnevichTopology

/-- Definitional expansion of `opensToSmallNisnevichPullback`. -/
lemma opensToSmallNisnevichPullback_def [HasWeakSheafify X.smallNisnevichTopology A] :
    X.opensToSmallNisnevichPullback A =
      X.opensToEtale.sheafPullback A (Opens.grothendieckTopology X) X.smallNisnevichTopology := rfl

/-- Adjunction $\varepsilon_X^{\mathrm{Nis},*} \dashv \varepsilon_{X,*}^{\mathrm{Nis}}$. -/
def opensToSmallNisnevichAdjunction [HasWeakSheafify X.smallNisnevichTopology A] :
    X.opensToSmallNisnevichPullback A ⊣ X.smallNisnevichToOpensPushforward A :=
  X.opensToEtale.sheafAdjunctionContinuous A (Opens.grothendieckTopology X)
    X.smallNisnevichTopology

/-- Inverse-image left adjoint $\varepsilon_X^*$ into small étale sheaves. -/
def opensToSmallEtalePullback [HasWeakSheafify X.smallEtaleTopology A] :
    Sheaf (Opens.grothendieckTopology X) A ⥤ Sheaf X.smallEtaleTopology A :=
  X.opensToEtale.sheafPullback A (Opens.grothendieckTopology X) X.smallEtaleTopology

/-- Definitional expansion of `opensToSmallEtalePullback`. -/
lemma opensToSmallEtalePullback_def [HasWeakSheafify X.smallEtaleTopology A] :
    X.opensToSmallEtalePullback A =
      X.opensToEtale.sheafPullback A (Opens.grothendieckTopology X) X.smallEtaleTopology := rfl

/-- Adjunction $\varepsilon_X^* \dashv \varepsilon_{X,*}$. -/
def opensToSmallEtaleAdjunction [HasWeakSheafify X.smallEtaleTopology A] :
    X.opensToSmallEtalePullback A ⊣ X.smallEtaleToOpensPushforward A :=
  X.opensToEtale.sheafAdjunctionContinuous A (Opens.grothendieckTopology X) X.smallEtaleTopology

/-- Natural isomorphism $\pi^* \circ \varepsilon_X^{\mathrm{Nis},*} \cong \varepsilon_X^*$. -/
def opensToSmallEtalePullbackCompIso [HasWeakSheafify X.smallNisnevichTopology A]
    [HasWeakSheafify X.smallEtaleTopology A] :
    X.opensToSmallNisnevichPullback A ⋙ X.smallNisnevichToEtalePullback A ≅
      X.opensToSmallEtalePullback A :=
  Adjunction.leftAdjointUniq
    ((X.opensToSmallNisnevichAdjunction A).comp (X.smallNisnevichToEtaleAdjunction A))
    ((X.opensToSmallEtaleAdjunction A).ofNatIsoRight (X.smallEtaleToOpensPushforwardCompIso A).symm)

private lemma preservesFiniteLimits_opensToEtale_sheafPullback
    [PreservesFiniteLimits (X.opensToEtale.op.lan : (X.Opensᵒᵖ ⥤ A) ⥤ X.Etaleᵒᵖ ⥤ A)]
    [HasFiniteLimits A] (K : GrothendieckTopology X.Etale)
    [X.opensToEtale.IsContinuous (Opens.grothendieckTopology X) K]
    [HasWeakSheafify K A] [PreservesFiniteLimits (presheafToSheaf K A)] :
    PreservesFiniteLimits (X.opensToEtale.sheafPullback A (Opens.grothendieckTopology X) K) :=
  have : PreservesFiniteLimits (X.opensToEtale.op.lan ⋙ presheafToSheaf K A) :=
    comp_preservesFiniteLimits _ _
  have : PreservesFiniteLimits (Functor.sheafPullbackConstruction.sheafPullback X.opensToEtale A
    (Opens.grothendieckTopology X) K) := comp_preservesFiniteLimits _ _
  preservesFiniteLimits_of_natIso (Functor.sheafPullbackConstruction.sheafPullbackIso
    X.opensToEtale A (Opens.grothendieckTopology X) K).symm

/-- $\varepsilon_X^{\mathrm{Nis},*}$ preserves finite limits when `lan` and sheafification do. -/
instance instPreservesFiniteLimitsOpensToSmallNisnevichPullback
    [PreservesFiniteLimits (X.opensToEtale.op.lan : (X.Opensᵒᵖ ⥤ A) ⥤ X.Etaleᵒᵖ ⥤ A)]
    [HasFiniteLimits A] [HasWeakSheafify X.smallNisnevichTopology A]
    [PreservesFiniteLimits (presheafToSheaf X.smallNisnevichTopology A)] :
    PreservesFiniteLimits (X.opensToSmallNisnevichPullback A) :=
  preservesFiniteLimits_opensToEtale_sheafPullback X A X.smallNisnevichTopology

/-- $\varepsilon_X^*$ preserves finite limits when `lan` and sheafification do. -/
instance instPreservesFiniteLimitsOpensToSmallEtalePullback
    [PreservesFiniteLimits (X.opensToEtale.op.lan : (X.Opensᵒᵖ ⥤ A) ⥤ X.Etaleᵒᵖ ⥤ A)]
    [HasFiniteLimits A] [HasWeakSheafify X.smallEtaleTopology A]
    [PreservesFiniteLimits (presheafToSheaf X.smallEtaleTopology A)] :
    PreservesFiniteLimits (X.opensToSmallEtalePullback A) :=
  preservesFiniteLimits_opensToEtale_sheafPullback X A X.smallEtaleTopology
end OpensPullback
section AffineLineSeparation
/-- The coordinate element $u = \mathrm{algebraMap}(X) \in K[u, u^{-1}]$. -/
def affineLinePuncturedCoord (K : Type u) [CommRing K] : Localization.Away (Polynomial.X : K[X]) :=
  algebraMap K[X] (Localization.Away (Polynomial.X : K[X])) Polynomial.X

/-- Definitional expansion of `affineLinePuncturedCoord`. -/
lemma affineLinePuncturedCoord_def (K : Type u) [CommRing K] : affineLinePuncturedCoord K =
    algebraMap K[X] (Localization.Away (Polynomial.X : K[X])) Polynomial.X := rfl

/-- The $K$-algebra ring homomorphism $K[t] \to K[u, u^{-1}]$ sending $t \mapsto u^2 - 1$. -/
def affineLineDoubleCoverRingHom (K : Type u) [CommRing K] :
    K[X] →+* Localization.Away (Polynomial.X : K[X]) :=
  (Polynomial.aeval (affineLinePuncturedCoord K ^ 2 - 1) :
    K[X] →ₐ[K] Localization.Away (Polynomial.X : K[X])).toRingHom

/-- Definitional expansion of `affineLineDoubleCoverRingHom`. -/
lemma affineLineDoubleCoverRingHom_def (K : Type u) [CommRing K] : affineLineDoubleCoverRingHom K =
    (Polynomial.aeval (affineLinePuncturedCoord K ^ 2 - 1) :
      K[X] →ₐ[K] Localization.Away (Polynomial.X : K[X])).toRingHom := rfl

/-- `affineLineDoubleCoverRingHom K` sends the polynomial indeterminate `X` to $u^2 - 1$. -/
@[simp, grind =] lemma affineLineDoubleCoverRingHom_X (K : Type u) [CommRing K] :
    affineLineDoubleCoverRingHom K Polynomial.X = affineLinePuncturedCoord K ^ 2 - 1 := by
  simp [affineLineDoubleCoverRingHom]

/-- `affineLineDoubleCoverRingHom K` sends constants `C c` to their image in the localization. -/
@[simp, grind =] lemma affineLineDoubleCoverRingHom_C (K : Type u) [CommRing K] (c : K) :
    affineLineDoubleCoverRingHom K (Polynomial.C c) =
      algebraMap K[X] (Localization.Away (Polynomial.X : K[X])) (Polynomial.C c) := by
  simp [affineLineDoubleCoverRingHom,
    IsScalarTower.algebraMap_apply K K[X] (Localization.Away (Polynomial.X : K[X]))]

/-- Principal open immersion $j : \mathrm{Spec}(K[t, t^{-1}]) \hookrightarrow \mathbb{A}^1_K$. -/
def affineLineOpenImmersion (K : Type u) [CommRing K] :
    Spec (.of (Localization.Away (Polynomial.X : K[X]))) ⟶ Spec (.of K[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap K[X] (Localization.Away (Polynomial.X : K[X]))))

/-- Definitional expansion of `affineLineOpenImmersion`. -/
lemma affineLineOpenImmersion_def (K : Type u) [CommRing K] : affineLineOpenImmersion K =
    Spec.map (CommRingCat.ofHom (algebraMap K[X] (Localization.Away (Polynomial.X : K[X])))) := rfl

/-- `affineLineOpenImmersion K` is an open immersion of schemes. -/
scoped instance instIsOpenImmersionAffineLineOpenImmersion (K : Type u) [CommRing K] :
    IsOpenImmersion (affineLineOpenImmersion K) :=
  IsOpenImmersion.of_isLocalization (Polynomial.X : K[X])

/-- Morphism $g : \mathrm{Spec}(K[u, u^{-1}]) \to \mathbb{A}^1_K$ given by $t \mapsto u^2 - 1$. -/
def affineLineDoubleCover (K : Type u) [CommRing K] :
    Spec (.of (Localization.Away (Polynomial.X : K[X]))) ⟶ Spec (.of K[X]) :=
  Spec.map (CommRingCat.ofHom (affineLineDoubleCoverRingHom K))

/-- Definitional expansion of `affineLineDoubleCover`. -/
lemma affineLineDoubleCover_def (K : Type u) [CommRing K] :
    affineLineDoubleCover K = Spec.map (CommRingCat.ofHom (affineLineDoubleCoverRingHom K)) := rfl

/-- The two-element covering family $\{j, g\}$ of $\mathbb{A}^1_K = \mathrm{Spec}(K[t])$. -/
def affineLineNisnevichFamily (K : Type u) [CommRing K] :
    Bool → (Spec (.of (Localization.Away (Polynomial.X : K[X]))) ⟶ Spec (.of K[X])) :=
  Bool.rec (affineLineOpenImmersion K) (affineLineDoubleCover K)

/-- Definitional expansion of `affineLineNisnevichFamily`. -/
lemma affineLineNisnevichFamily_def (K : Type u) [CommRing K] (b : Bool) :
    affineLineNisnevichFamily K b =
      Bool.rec (affineLineOpenImmersion K) (affineLineDoubleCover K) b := rfl

/-- The `false` branch of `affineLineNisnevichFamily K` is `affineLineOpenImmersion K`. -/
@[simp, grind =] lemma affineLineNisnevichFamily_false (K : Type u) [CommRing K] :
    affineLineNisnevichFamily K false = affineLineOpenImmersion K := rfl

/-- The `true` branch of `affineLineNisnevichFamily K` is `affineLineDoubleCover K`. -/
@[simp, grind =] lemma affineLineNisnevichFamily_true (K : Type u) [CommRing K] :
    affineLineNisnevichFamily K true = affineLineDoubleCover K := rfl

private lemma affineLineDoubleCoverRingHom_etale (K : Type u) [Field K] [CharZero K] :
    (affineLineDoubleCoverRingHom K).Etale := by
  have hc2 : (2 : K[X]) * Polynomial.C (2 : K)⁻¹ = 1 := by
    change Polynomial.C (2 : K) * Polynomial.C (2 : K)⁻¹ = 1
    rw [← Polynomial.C_mul, mul_inv_cancel₀ (two_ne_zero : (2 : K) ≠ 0), map_one]
  let P : StandardEtalePair K[X] :=
    { f := Polynomial.X ^ 2 - Polynomial.C (Polynomial.X + 1)
      monic_f := Polynomial.monic_X_pow_sub <| by
        rw [Polynomial.degree_C (fun h ↦ by simpa using congrArg (Polynomial.eval 0) h)]; decide
      g := Polynomial.X
      cond := ⟨Polynomial.C (Polynomial.C (2 : K)⁻¹), 0, 1, by
        simp only [map_sub, derivative_X_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
          derivative_C, sub_zero, mul_zero, add_zero]
        calc (2 : K[X][X]) * Polynomial.X * Polynomial.C (Polynomial.C (2 : K)⁻¹)
            = Polynomial.C ((2 : K[X]) * Polynomial.C (2 : K)⁻¹) * Polynomial.X := by
                rw [map_mul, map_ofNat]; ring
          _ = Polynomial.X := by rw [hc2, map_one, one_mul]⟩ }
  have hPX_sq : P.X ^ 2 - 1 = algebraMap K[X] P.Ring Polynomial.X := by
    have h0 := P.hasMap_X.1
    simp only [P, map_sub, map_pow, aeval_X, aeval_C, map_add, map_one] at h0; linear_combination h0
  let ψ₀ : K[X] →+* P.Ring := eval₂RingHom ((algebraMap K[X] P.Ring).comp Polynomial.C) P.X
  have hψ₀ : IsUnit (ψ₀ Polynomial.X) := by simpa [ψ₀, P] using P.hasMap_X.2
  let ψ : Localization.Away (Polynomial.X : K[X]) →+* P.Ring := IsLocalization.Away.lift _ hψ₀
  have hψ_alg (q : K[X]) : ψ (algebraMap K[X] _ q) = ψ₀ q := IsLocalization.Away.lift_eq _ hψ₀ q
  have hψ_u : ψ (affineLinePuncturedCoord K) = P.X := by
    rw [affineLinePuncturedCoord, hψ_alg]; simp [ψ₀]
  have hcomm_hom : ψ.comp (affineLineDoubleCoverRingHom K) = algebraMap K[X] P.Ring :=
    Polynomial.ringHom_ext' (by ext a; change ψ (affineLineDoubleCoverRingHom K _) = _
                                rw [affineLineDoubleCoverRingHom_C, hψ_alg]; simp [ψ₀])
      (by change ψ (affineLineDoubleCoverRingHom K _) = _
          rw [affineLineDoubleCoverRingHom_X, map_sub, map_pow, map_one, hψ_u, hPX_sq])
  have huUnit : IsUnit (affineLinePuncturedCoord K) :=
    IsLocalization.Away.algebraMap_isUnit (Polynomial.X : K[X])
  let locAlgMap := algebraMap K[X] (Localization.Away (Polynomial.X : K[X]))
  let alg : Algebra K[X] (Localization.Away (Polynomial.X : K[X])) :=
    (affineLineDoubleCoverRingHom K).toAlgebra
  change Algebra.Etale K[X] (Localization.Away (Polynomial.X : K[X]))
  have hP : P.HasMap (affineLinePuncturedCoord K) := by
    refine ⟨?_, by simpa [P] using huUnit⟩
    simp only [P, map_sub, map_pow, aeval_X, aeval_C]
    change affineLinePuncturedCoord K ^ 2 - affineLineDoubleCoverRingHom K (Polynomial.X + 1) = 0
    rw [map_add, affineLineDoubleCoverRingHom_X, map_one]; ring
  let φ : P.Ring →ₐ[K[X]] Localization.Away (Polynomial.X : K[X]) :=
    P.lift (affineLinePuncturedCoord K) hP
  have hφ_X : φ P.X = affineLinePuncturedCoord K := P.lift_X (affineLinePuncturedCoord K) hP
  have hφψ (z : Localization.Away (Polynomial.X : K[X])) : φ (ψ z) = z := by
    have hcomp : (φ.toRingHom.comp ψ).comp locAlgMap = (RingHom.id _).comp locAlgMap := by
      apply Polynomial.ringHom_ext'
      · ext a; change φ (ψ (locAlgMap (Polynomial.C a))) = locAlgMap (Polynomial.C a)
        rw [hψ_alg]; simpa [ψ₀] using (φ.commutes (Polynomial.C a)).trans
          (affineLineDoubleCoverRingHom_C K a)
      · change φ (ψ (affineLinePuncturedCoord K)) = affineLinePuncturedCoord K; rw [hψ_u, hφ_X]
    exact DFunLike.congr_fun (@IsLocalization.ringHom_ext K[X] _
      (Submonoid.powers (Polynomial.X : K[X])) (Localization.Away (Polynomial.X : K[X])) _
      (OreLocalization.instAlgebra (R := K[X]) (S := Submonoid.powers (Polynomial.X : K[X])))
      Localization.isLocalization _ _ (φ.toRingHom.comp ψ) (RingHom.id _) hcomp) z
  let ψₐ : Localization.Away (Polynomial.X : K[X]) →ₐ[K[X]] P.Ring :=
    { ψ with commutes' := fun q ↦ DFunLike.congr_fun hcomm_hom q }
  have hψφ : ψₐ.comp φ = AlgHom.id K[X] P.Ring :=
    P.hom_ext (by change ψ (φ P.X) = P.X; rw [hφ_X, hψ_u])
  have hleft : Function.LeftInverse ψ φ := fun y ↦ DFunLike.congr_fun hψφ y
  have hbij : Function.Bijective φ := ⟨hleft.injective, Function.RightInverse.surjective hφψ⟩
  have : Algebra.IsStandardEtale K[X] (Localization.Away (Polynomial.X : K[X])) :=
    ⟨⟨{ P := P, x := affineLinePuncturedCoord K, hasMap := hP, lift_bijective := hbij }⟩⟩
  infer_instance

/-- Over any field $K$ of characteristic zero, `affineLineDoubleCover K` is étale. -/
scoped instance instEtaleAffineLineDoubleCover (K : Type u) [Field K] [CharZero K] :
    Etale (affineLineDoubleCover K) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (affineLineDoubleCoverRingHom_etale K)

/-- Over any characteristic-zero field $K$, `{j, g}` is a Nisnevich covering of $\mathbb{A}^1_K$. -/
theorem isNisnevichCovering_affineLineNisnevichFamily (K : Type u) [Field K] [CharZero K] :
    IsNisnevichCovering (affineLineNisnevichFamily K) where
  etale b := by cases b <;> dsimp [affineLineNisnevichFamily] <;> infer_instance
  exists_isIso p := by
    by_cases hXp : (Polynomial.X : K[X]) ∈ p.asIdeal
    · refine ⟨true, ?_⟩
      let evalOne : Localization.Away (Polynomial.X : K[X]) →+* K :=
        IsLocalization.Away.lift (Polynomial.X : K[X]) (g := Polynomial.evalRingHom (1 : K))
          (by simp)
      have hq_max := RingHom.ker_isMaximal_of_surjective evalOne
        fun c ↦ ⟨algebraMap K[X] _ (Polynomial.C c), by simp [evalOne]⟩
      let q : Spec (.of (Localization.Away (Polynomial.X : K[X]))) := ⟨_, hq_max.isPrime⟩
      have hcomp_eval : evalOne.comp (affineLineDoubleCoverRingHom K) =
          Polynomial.evalRingHom (0 : K) := Polynomial.ringHom_ext'
        (by ext c; rw [RingHom.comp_apply, RingHom.comp_apply, affineLineDoubleCoverRingHom_C]
            simp [evalOne])
        (by rw [RingHom.comp_apply, affineLineDoubleCoverRingHom_X]
            simp [evalOne, affineLinePuncturedCoord])
      have hcomap : q.asIdeal.comap (affineLineDoubleCoverRingHom K) =
          RingHom.ker (Polynomial.evalRingHom (0 : K)) := Ideal.ext fun f ↦
        ⟨fun hf ↦ (DFunLike.congr_fun hcomp_eval f).symm.trans hf,
          fun hf ↦ (DFunLike.congr_fun hcomp_eval f).trans hf⟩
      have hspan : Ideal.span ({Polynomial.X} : Set K[X]) =
          RingHom.ker (Polynomial.evalRingHom (0 : K)) := Ideal.ext fun f ↦ by
        rw [Ideal.mem_span_singleton, RingHom.mem_ker, Polynomial.coe_evalRingHom]
        simpa [sub_zero] using (Polynomial.dvd_iff_isRoot (p := f) (a := (0 : K)))
      have hker_max : (RingHom.ker (Polynomial.evalRingHom (0 : K))).IsMaximal :=
        RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨Polynomial.C c, by simp⟩
      have hle : Ideal.span ({Polynomial.X} : Set K[X]) ≤ p.asIdeal := by
        rwa [Ideal.span_singleton_le_iff_mem]
      have hp_eq : p.asIdeal = RingHom.ker (Polynomial.evalRingHom (0 : K)) :=
        (hker_max.eq_of_le p.isPrime.ne_top (hspan ▸ hle)).symm
      refine ⟨q, PrimeSpectrum.ext (hcomap.trans hp_eq.symm), ?_⟩
      dsimp [affineLineNisnevichFamily, affineLineDoubleCover]
      have := p.isPrime; have := q.isPrime; have : q.asIdeal.IsMaximal := hq_max
      rw [(affineLineDoubleCoverRingHom K).isIso_SpecMap_residueFieldMap_iff q p.asIdeal
        (hp_eq.trans hcomap.symm)]
      refine ⟨RingHom.injective _, fun y ↦ ?_⟩
      obtain ⟨s, rfl⟩ := q.asIdeal.algebraMap_residueField_surjective y
      refine ⟨algebraMap K[X] p.asIdeal.ResidueField (Polynomial.C (evalOne s)),
        (Ideal.ResidueField.map_algebraMap _ _ _ _ _).trans ?_⟩
      symm; rw [← sub_eq_zero, ← map_sub, Ideal.algebraMap_residueField_eq_zero,
        affineLineDoubleCoverRingHom_C]
      change evalOne (s - _) = 0; simp [evalOne]
    · have hp : p ∈ (PrimeSpectrum.basicOpen (Polynomial.X : K[X]) : Set (PrimeSpectrum K[X])) :=
        hXp
      rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away (Polynomial.X : K[X]))
        (Polynomial.X : K[X])] at hp
      obtain ⟨q, hq⟩ := hp; let q' : Spec (.of (Localization.Away (Polynomial.X : K[X]))) := q
      exact ⟨false, q', hq,
        inferInstanceAs (IsIso ((affineLineOpenImmersion K).residueFieldMap q'))⟩

private lemma notMem_zariskiTopology_of_no_sq_four_mul_add_three (K : Type u) [Field K]
    [CharZero K] (hno : ∀ (m : ℕ) (r : K), r ^ 2 ≠ 4 * (m : K) + 3) :
    Sieve.ofArrows (fun _ : Bool ↦ Spec (.of (Localization.Away (Polynomial.X : K[X]))))
      (affineLineNisnevichFamily K) ∉ zariskiTopology (Spec (.of K[X])) := by
  classical
  intro hmem; rw [mem_grothendieckTopology_iff] at hmem; obtain ⟨𝒰, hle⟩ := hmem
  have hp0_max : (RingHom.ker (Polynomial.evalRingHom (0 : K))).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨Polynomial.C c, by simp⟩
  let p0 : Spec (.of K[X]) := ⟨RingHom.ker (Polynomial.evalRingHom (0 : K)), hp0_max.isPrime⟩
  obtain ⟨k, w0, hw0⟩ := 𝒰.exists_eq p0; have : IsOpenImmersion (𝒰.f k) := 𝒰.map_prop k
  let O : (Spec (.of K[X])).Opens := (𝒰.f k).opensRange; have hp0_O : p0 ∈ O := ⟨w0, hw0⟩
  have hO_mem : Sieve.ofArrows (fun _ : Bool ↦ Spec (.of (Localization.Away (Polynomial.X : K[X]))))
      (affineLineNisnevichFamily K) O.ι :=
    (𝒰.f k).isoOpensRange_inv_comp ▸ Sieve.downward_closed _ (hle _ _ ⟨k⟩) _
  rw [Sieve.ofArrows, Sieve.generate_apply] at hO_mem; obtain ⟨W, hWO, _, ⟨b⟩, hfac⟩ := hO_mem
  cases b with
  | false =>
    dsimp [affineLineNisnevichFamily] at hfac
    let xO : O.toScheme := ⟨p0, hp0_O⟩
    have hp0_range : p0 ∈ Set.range (affineLineOpenImmersion K) := by
      rw [show p0 = O.ι xO from rfl, ← hfac, Scheme.Hom.comp_apply]; exact ⟨hWO xO, rfl⟩
    have hp0_b : p0 ∈ (PrimeSpectrum.basicOpen (Polynomial.X : K[X]) : Set (PrimeSpectrum K[X])) :=
      (PrimeSpectrum.localization_away_comap_range (Localization.Away (Polynomial.X : K[X]))
        (Polynomial.X : K[X])).symm ▸ hp0_range
    exact hp0_b (by change Polynomial.evalRingHom (0 : K) Polynomial.X = 0; simp)
  | true =>
    dsimp [affineLineNisnevichFamily] at hfac; let Oset : Set (PrimeSpectrum K[X]) := O.1
    obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Osetᶜ).mp O.isOpen.isClosed_compl
    obtain ⟨P, rfl⟩ := Submodule.IsPrincipal.principal I
    have hP_ne : P ≠ 0 := fun hP0 ↦ by
      have hcompl : Osetᶜ = Set.univ := by
        rw [hI, hP0, Submodule.span_zero_singleton]; exact PrimeSpectrum.zeroLocus_bot
      exact (hcompl ▸ Set.mem_univ p0 : p0 ∈ Osetᶜ) hp0_O
    let seq : ℕ → K := fun m ↦ 4 * (m : K) + 2
    have hseq_inj : Function.Injective seq := fun _ _ hm ↦
      Nat.cast_injective (mul_left_cancel₀ (by norm_num : (4 : K) ≠ 0) (add_right_cancel hm))
    have hroots_fin : {x : K | Polynomial.IsRoot P x}.Finite :=
      P.roots.toFinset.finite_toSet.subset fun _ hx ↦
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hx)
    obtain ⟨m, hm⟩ := (hroots_fin.preimage hseq_inj.injOn).infinite_compl.nonempty
    let ptMap : Spec (.of K) ⟶ Spec (.of K[X]) :=
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (seq m)))
    have hpt_range : Set.range ptMap ⊆ Set.range O.ι := by
      rw [Scheme.Opens.range_ι]; rintro _ ⟨q, rfl⟩; have := q.isPrime; by_contra hnotO
      have hnotO' : PrimeSpectrum.comap (Polynomial.evalRingHom (seq m)) q ∈ Osetᶜ := hnotO
      rw [hI, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe,
        Ideal.span_singleton_le_iff_mem] at hnotO'
      have hmem_comap : P ∈ q.asIdeal.comap (Polynomial.evalRingHom (seq m)) := hnotO'
      rw [Ideal.mem_comap, q.asIdeal.eq_bot_of_prime, Ideal.mem_bot] at hmem_comap
      exact hm (by simpa using hmem_comap)
    let φ_cat := Spec.preimage (IsOpenImmersion.lift O.ι ptMap hpt_range ≫ hWO)
    have hhom_eq : CommRingCat.ofHom (affineLineDoubleCoverRingHom K) ≫ φ_cat =
        CommRingCat.ofHom (Polynomial.evalRingHom (seq m)) := Spec.map_injective <| by
      rw [Spec.map_comp, Spec.map_preimage, ← affineLineDoubleCover_def, Category.assoc, hfac,
        IsOpenImmersion.lift_fac]
    have hX := congrArg (fun f : CommRingCat.of K[X] ⟶ CommRingCat.of K ↦ f.hom Polynomial.X)
      hhom_eq
    dsimp [seq] at hX
    have hr_sq : φ_cat.hom (affineLinePuncturedCoord K) ^ 2 - 1 = 4 * (m : K) + 2 := by
      simpa using hX
    exact hno m (φ_cat.hom (affineLinePuncturedCoord K)) (by linear_combination hr_sq)

private lemma rat_sq_ne_four_mul_add_three (m : ℕ) (r : ℚ) : r ^ 2 ≠ 4 * (m : ℚ) + 3 := fun hr ↦ by
  have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
  rw [r.num_div_den.symm, div_pow, div_eq_iff (pow_ne_zero 2 hden)] at hr
  have hint : r.num ^ 2 = (4 * (m : ℤ) + 3) * (r.den : ℤ) ^ 2 := by exact_mod_cast hr
  rcases Int.emod_two_eq_zero_or_one (r.den : ℤ) with hbeven | hbodd
  · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hbeven
    have h4a : (4 : ℤ) ∣ r.num ^ 2 := ⟨(4 * (m : ℤ) + 3) * k ^ 2, by rw [hint, hk]; ring⟩
    have h2a : (2 : ℤ) ∣ r.num := (Int.emod_two_eq_zero_or_one r.num).elim Int.dvd_of_emod_eq_zero
      fun ha1 ↦ by
        obtain ⟨t, ht⟩ : ∃ t, r.num = 2 * t + 1 := ⟨r.num / 2, by omega⟩
        have : (r.num ^ 2) % 4 = 1 := by
          rw [ht, show (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 by ring]; omega
        obtain ⟨q, hq⟩ := h4a; omega
    have : (2 : ℕ) ∣ 1 := r.reduced ▸
      Nat.dvd_gcd (Int.natCast_dvd.mp h2a) (Int.natCast_dvd_natCast.mp ⟨k, hk⟩)
    omega
  · have hb4 : (r.den : ℤ) % 4 = 1 ∨ (r.den : ℤ) % 4 = 3 := by omega
    have ha4 : r.num % 4 = 0 ∨ r.num % 4 = 1 ∨ r.num % 4 = 2 ∨ r.num % 4 = 3 := by omega
    have : (r.num ^ 2) % 4 = 0 ∨ (r.num ^ 2) % 4 = 1 := by
      rw [sq, Int.mul_emod]; rcases ha4 with h | h | h | h <;> rw [h] <;> decide
    have : ((4 * (m : ℤ) + 3) * (r.den : ℤ) ^ 2) % 4 = 3 := by
      rw [Int.mul_emod, sq, Int.mul_emod (r.den : ℤ)]; rcases hb4 with h | h <;> rw [h] <;> omega
    omega

/-- On $\mathbb{A}^1_{\mathbb{Q}}$, the sieve of $\{j, g\}$ is not in `zariskiTopology`. -/
theorem sieve_affineLineNisnevichFamily_notMem_zariskiTopology_rat :
    Sieve.ofArrows (fun _ : Bool ↦ Spec (.of (Localization.Away (Polynomial.X : ℚ[X]))))
      (affineLineNisnevichFamily ℚ) ∉ zariskiTopology (Spec (.of ℚ[X])) :=
  notMem_zariskiTopology_of_no_sq_four_mul_add_three ℚ rat_sq_ne_four_mul_add_three

/-- On $\mathbb{A}^1_{\mathbb{Q}}$, the sieve of $\{j, g\}$ belongs to `nisnevichTopology`. -/
theorem sieve_affineLineNisnevichFamily_mem_nisnevichTopology_rat :
    Sieve.ofArrows (fun _ : Bool ↦ Spec (.of (Localization.Away (Polynomial.X : ℚ[X]))))
      (affineLineNisnevichFamily ℚ) ∈ nisnevichTopology (Spec (.of ℚ[X])) :=
  Precoverage.generate_mem_toGrothendieck
    (ofArrows_mem_nisnevichPrecoverage_iff.mpr (isNisnevichCovering_affineLineNisnevichFamily ℚ))

/-- On `Scheme.{u}` in any universe `u`, $\tau_{\mathrm{Zar}} < \tau_{\mathrm{Nis}}$. -/
theorem zariskiTopology_lt_nisnevichTopology :
    zariskiTopology.{u} < nisnevichTopology.{u} := by
  refine lt_of_le_of_ne zariskiTopology_le_nisnevichTopology fun heq ↦ ?_
  let K := ULift.{u} ℚ
  have : CharZero K := ⟨fun a b hab ↦ Nat.cast_injective (R := ℚ) (congrArg ULift.down hab)⟩
  have hno : ∀ (m : ℕ) (r : K), r ^ 2 ≠ 4 * (m : K) + 3 := fun m r hr ↦
    rat_sq_ne_four_mul_add_three m r.down (congrArg ULift.down hr)
  exact notMem_zariskiTopology_of_no_sq_four_mul_add_three K hno <| heq ▸
    Precoverage.generate_mem_toGrothendieck
      (ofArrows_mem_nisnevichPrecoverage_iff.mpr (isNisnevichCovering_affineLineNisnevichFamily K))
end AffineLineSeparation
end AlgebraicGeometry.Scheme
