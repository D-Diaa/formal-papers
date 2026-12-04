module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.Blowup.BaseChange
public import TauCeti.AlgebraicGeometry.Blowup.Pullback

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.BlowupAffine
import TauCeti.AlgebraicGeometry.Blowup.Extension
import TauCeti.AlgebraicGeometry.Blowup.Product
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.Blowup.StrictTransform
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Restrict

/-!
# Admissible Blowups Turning Birational Morphisms into Open Immersions

Let `f : X ⟶ Y` be a morphism of finite type between integral, separated, quasi-compact schemes
with `Y` locally Noetherian, and let `W : Y.Opens` be a nonempty open subscheme with nonempty
preimage such that `f ∣_ W : (f ⁻¹ᵁ W).toScheme ⟶ W.toScheme` is an open immersion. We construct
an ideal sheaf `I : Y.IdealSheafData` whose support is disjoint from `W` such that the
strict-transform morphism `I.blowupMap f : (I.comap f).blowup ⟶ I.blowup` is an open immersion.

Building on the affine ring-theoretic theorem in `BlowupAffine`, we:
1. Establish integrality of blowups and the dominant closed-immersion criterion;
2. Prove stability of the open-immersion property for strict transforms under ideal products;
3. Bridge affine blowup charts with `I.blowupMap f` over affine opens;
4. Prove the theorem for affine source `X` by extending local affine blowups and multiplying;
5. Deduce the global theorem by covering `X` with affine opens and gluing local sections.

## Main declarations

- `AlgebraicGeometry.NonarchimedeanMongeAmpere.isIntegral_of_isSchemeTheoreticallyDominant`,
  `isIntegral_opens_of_nonempty`, `isAffineHom_support_compl_ι`, `isIntegral_blowup`,
  `isIso_of_isClosedImmersion_of_nonempty_open_subset_range`, `blowupIsoOfEq`,
  `blowupIsoOfEq_hom_blowupToBase`, `blowupIsoOfEq_inv_blowupToBase`: integrality and blowup
  comparison utilities.
- `AlgebraicGeometry.NonarchimedeanMongeAmpere.isOpenImmersion_blowupMap_mul_restrict`,
  `disjoint_support_prod`, `isOpenImmersion_blowupMap_prod_restrict`: product stability of
  open-immersion strict transforms.
- `AlgebraicGeometry.NonarchimedeanMongeAmpere.isOpenImmersion_blowupMap_restrict_of_affine`,
  `exists_blowup_isOpenImmersion_of_isAffine`,
  `exists_blowup_isOpenImmersion_of_isOpenImmersion_restrict`: affine-to-global admissible blowup
  open-immersion theorems.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.NonarchimedeanMongeAmpere

/-! ### Integrality and dominant closed immersions -/

section Integrality

/-- A nonempty open set in a preirreducible space is dense. -/
private theorem dense_of_isOpen_nonempty {α : Type*} [TopologicalSpace α] [PreirreducibleSpace α]
    {s : Set α} (hs : IsOpen s) (hne : s.Nonempty) : Dense s :=
  dense_iff_inter_open.mpr fun U hU hUne ↦ by
    obtain ⟨x, -, hxU, hxs⟩ :=
      PreirreducibleSpace.isPreirreducible_univ U s hU hs (by simpa using hUne) (by simpa using hne)
    exact ⟨x, hxU, hxs⟩

/-- If `ι : W ⟶ X` is quasi-compact and scheme-theoretically dominant and `W` is integral, then
`X` is integral. -/
theorem isIntegral_of_isSchemeTheoreticallyDominant {W X : Scheme.{u}} (ι : W ⟶ X)
    [IsSchemeTheoreticallyDominant ι] [QuasiCompact ι] [IsIntegral W] : IsIntegral X := by
  have hirr : IrreducibleSpace X :=
    { toPreirreducibleSpace := ⟨by
        have hd : DenseRange ι := IsDominant.denseRange (f := ι)
        rw [← hd.closure_range, ← Set.image_univ]
        exact (PreirreducibleSpace.isPreirreducible_univ.image _ ι.continuous.continuousOn).closure⟩
      toNonempty := Nonempty.map ι inferInstance }
  have hred : IsReduced X := IsSchemeTheoreticallyDominant.isReduced ι
  exact isIntegral_of_irreducibleSpace_of_isReduced X

/-- A nonempty open subscheme of an integral scheme is integral. -/
theorem isIntegral_opens_of_nonempty {X : Scheme.{u}} [IsIntegral X] (U : X.Opens)
    (hU : (U : Set X).Nonempty) : IsIntegral U.toScheme := by
  have hirr : IrreducibleSpace U.toScheme := by
    have hUirr : IsIrreducible (U : Set X) :=
      ⟨hU, IsPreirreducible.open_subset PreirreducibleSpace.isPreirreducible_univ U.isOpen
        (Set.subset_univ _)⟩
    exact (isIrreducible_iff_irreducibleSpace (s := (U : Set X))).mp hUirr
  exact isIntegral_of_irreducibleSpace_of_isReduced U.toScheme

/-- The open complement of an effective Cartier divisor includes by an affine morphism. -/
theorem isAffineHom_support_compl_ι {X : Scheme.{u}} {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) :
    IsAffineHom (Scheme.Opens.ι I.support.compl) := by
  choose U hxU a _ hUa using (Scheme.IdealSheafData.isEffectiveCartier_iff I).mp hI
  refine isAffineHom_of_forall_exists_isAffineOpen _ fun x ↦ ⟨(U x).1, hxU x, (U x).2, ?_⟩
  have himg : (Scheme.Opens.ι I.support.compl) ''ᵁ
      ((Scheme.Opens.ι I.support.compl) ⁻¹ᵁ (U x).1) = X.basicOpen (a x) := by
    ext y
    simp only [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    constructor
    · rintro ⟨hyCompl, hyU⟩
      change y ∉ I.support at hyCompl
      rw [Scheme.IdealSheafData.mem_support_iff_of_mem hyU, hUa x,
        Scheme.mem_zeroLocus_iff] at hyCompl
      push Not at hyCompl
      obtain ⟨b, hb, hyb⟩ := hyCompl
      rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hb
      obtain ⟨r, rfl⟩ := hb
      exact (X.basicOpen_mul (a x) r ▸ hyb).1
    · intro hy
      have hyU : y ∈ (U x).1 := X.basicOpen_le (a x) hy
      refine ⟨?_, hyU⟩
      intro hyI
      rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem hyU, hUa x,
        Scheme.mem_zeroLocus_iff] at hyI
      exact hyI (a x) (Ideal.mem_span_singleton_self _) hy
  rw [← (Scheme.Opens.ι I.support.compl).isAffineOpen_iff_of_isOpenImmersion, himg]
  exact (U x).2.basicOpen (a x)

/-- A blowup of an integral scheme along an ideal sheaf whose support is not the whole space is
integral. -/
theorem isIntegral_blowup {X : Scheme.{u}} [IsIntegral X] (I : X.IdealSheafData)
    (hne : (I.support.compl : Set X).Nonempty) : IsIntegral I.blowup := by
  let U : X.Opens := I.support.compl
  have _ : IsIntegral U.toScheme := isIntegral_opens_of_nonempty U hne
  have _ : IsIso (I.blowupToBase ∣_ U) := I.isIso_blowupToBase_restrict_compl_support
  have _ : IsIntegral (I.blowupToBase ⁻¹ᵁ U).toScheme :=
    isIntegral_of_isSchemeTheoreticallyDominant (inv (I.blowupToBase ∣_ U))
  have heq : I.blowupToBase ⁻¹ᵁ U = (I.comap I.blowupToBase).support.compl := by
    rw [Scheme.IdealSheafData.compl_support_comap]
  have _ : IsSchemeTheoreticallyDominant (I.blowupToBase ⁻¹ᵁ U).ι := by
    rw [heq]
    exact I.isEffectiveCartier_comap_blowupToBase.isSchemeTheoreticallyDominant_support_compl_ι
  have _ : IsAffineHom (I.blowupToBase ⁻¹ᵁ U).ι := by
    rw [heq]
    exact isAffineHom_support_compl_ι I.isEffectiveCartier_comap_blowupToBase
  exact isIntegral_of_isSchemeTheoreticallyDominant (I.blowupToBase ⁻¹ᵁ U).ι

/-- A closed immersion into an integral scheme whose range contains a nonempty open set is an
isomorphism. -/
theorem isIso_of_isClosedImmersion_of_nonempty_open_subset_range {X Y : Scheme.{u}}
    [IsIntegral Y] (f : X ⟶ Y) [IsClosedImmersion f]
    {U : Y.Opens} (hUne : (U : Set Y).Nonempty) (hU : (U : Set Y) ⊆ Set.range f) :
    IsIso f := by
  have hdense : DenseRange f := (dense_of_isOpen_nonempty U.isOpen hUne).mono hU
  have _ : IsDominant f := ⟨hdense⟩
  have _ : IsSchemeTheoreticallyDominant f := IsSchemeTheoreticallyDominant.of_isDominant f
  exact IsClosedImmersion.isIso_iff_ker_eq_bot.mpr f.ker_eq_bot

/-- Canonical isomorphism between blowups of equal ideal sheaves, commuting with `blowupToBase`. -/
def blowupIsoOfEq {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I = J) :
    I.blowup ≅ J.blowup where
  hom := J.blowupLift I.blowupToBase (h ▸ I.isEffectiveCartier_comap_blowupToBase)
  inv := I.blowupLift J.blowupToBase (h.symm ▸ J.isEffectiveCartier_comap_blowupToBase)
  hom_inv_id := I.blowup_hom_ext (by simp) (by
    simp only [Category.assoc, Scheme.IdealSheafData.blowupLift_blowupToBase]
    exact I.isEffectiveCartier_comap_blowupToBase)
  inv_hom_id := J.blowup_hom_ext (by simp) (by
    simp only [Category.assoc, Scheme.IdealSheafData.blowupLift_blowupToBase]
    exact J.isEffectiveCartier_comap_blowupToBase)

/-- Composing `(blowupIsoOfEq h).hom` with `J.blowupToBase` recovers `I.blowupToBase`. -/
@[reassoc (attr := simp)]
theorem blowupIsoOfEq_hom_blowupToBase {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I = J) :
    (blowupIsoOfEq h).hom ≫ J.blowupToBase = I.blowupToBase :=
  J.blowupLift_blowupToBase _ _

/-- Composing `(blowupIsoOfEq h).inv` with `I.blowupToBase` recovers `J.blowupToBase`. -/
@[reassoc (attr := simp)]
theorem blowupIsoOfEq_inv_blowupToBase {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I = J) :
    (blowupIsoOfEq h).inv ≫ I.blowupToBase = J.blowupToBase :=
  I.blowupLift_blowupToBase _ _

end Integrality

/-! ### Stability of open-immersion blowup maps under ideal products -/

section ProductStability

/-- Over an open `V : Y.Opens`, if `I.blowupMap f` is an open immersion over `I.blowupToBase ⁻¹ᵁ V`,
then `(I * J).blowupMap f` is also an open immersion over `(I * J).blowupToBase ⁻¹ᵁ V`, provided
`Y` is integral, `f` is separated, and `I, J` avoid a nonempty open `W`. -/
theorem isOpenImmersion_blowupMap_mul_restrict {X Y : Scheme.{u}} [IsIntegral Y]
    (f : X ⟶ Y) [IsSeparated f] (I J : Y.IdealSheafData)
    (W : Y.Opens) (hWne : (W : Set Y).Nonempty)
    (hI : Disjoint (W : Set Y) (I.support : Set Y))
    (hJ : Disjoint (W : Set Y) (J.support : Set Y))
    (V : Y.Opens)
    (hopen : IsOpenImmersion (I.blowupMap f ∣_ (I.blowupToBase ⁻¹ᵁ V))) :
    IsOpenImmersion ((I * J).blowupMap f ∣_ ((I * J).blowupToBase ⁻¹ᵁ V)) := by
  have hIJ : Disjoint (W : Set Y) ((I * J).support : Set Y) := by
    simpa only [Scheme.IdealSheafData.support_mul, Closeds.coe_sup, Set.disjoint_union_right] using
      And.intro hI hJ
  have hIJ_compl_ne : ((I * J).support.compl : Set Y).Nonempty :=
    hWne.mono (Set.disjoint_left.mp hIJ)
  have _ : IsIntegral (I * J).blowup := isIntegral_blowup (I * J) hIJ_compl_ne
  let U : I.blowup.Opens := I.blowupToBase ⁻¹ᵁ V
  let U' : (I * J).blowup.Opens := (I * J).blowupToBase ⁻¹ᵁ V
  let hY : (I * J).blowup ⟶ I.blowup := I.blowupMulFst J
  have hU' : hY ⁻¹ᵁ U = U' := by
    rw [← Scheme.Hom.comp_preimage]
    simp [hY, U']
  have hcomap_mul : (I * J).comap f = I.comap f * J.comap f :=
    Scheme.IdealSheafData.comap_mul I J f
  let hX : ((I * J).comap f).blowup ⟶ (I.comap f).blowup :=
    (I.comap f).blowupLift ((I * J).comap f).blowupToBase (by
      rw [hcomap_mul]
      exact (I.comap f).isEffectiveCartier_comap_blowupToBase_mul_left (J.comap f))
  have hhX_base : hX ≫ (I.comap f).blowupToBase = ((I * J).comap f).blowupToBase :=
    (I.comap f).blowupLift_blowupToBase _ _
  have hhX_map : hX ≫ I.blowupMap f = (I * J).blowupMap f ≫ hY := by
    refine I.blowup_hom_ext ?_ ?_
    · rw [Category.assoc, Scheme.IdealSheafData.blowupMap_blowupToBase, reassoc_of% hhX_base,
        Category.assoc, Scheme.IdealSheafData.blowupMulFst_blowupToBase,
        Scheme.IdealSheafData.blowupMap_blowupToBase]
    · rw [Category.assoc, Scheme.IdealSheafData.blowupMap_blowupToBase, reassoc_of% hhX_base,
        Scheme.IdealSheafData.comap_comp, hcomap_mul]
      exact (I.comap f).isEffectiveCartier_comap_blowupToBase_mul_left (J.comap f)
  let q : ((I * J).comap f).blowup ⟶ pullback (I.blowupMap f) hY :=
    pullback.lift hX ((I * J).blowupMap f) hhX_map
  let ψ : pullback (I.blowupMap f) hY ⟶ pullback f (I * J).blowupToBase :=
    pullback.lift (pullback.fst _ _ ≫ (I.comap f).blowupToBase) (pullback.snd _ _) (by
      rw [Category.assoc, ← Scheme.IdealSheafData.blowupMap_blowupToBase, pullback.condition_assoc,
        Scheme.IdealSheafData.blowupMulFst_blowupToBase])
  have hqψ : q ≫ ψ = (I * J).blowupBaseChangeHom f := by
    apply pullback.hom_ext <;> simp [q, ψ, hhX_base]
  have _ : IsSeparated (I.blowupMap f) := by
    rw [← Scheme.IdealSheafData.blowupBaseChangeHom_snd]
    infer_instance
  have _ : IsSeparated ψ := by
    have _ : IsSeparated (ψ ≫ pullback.snd f (I * J).blowupToBase) := by
      have h : ψ ≫ pullback.snd f (I * J).blowupToBase = pullback.snd (I.blowupMap f) hY :=
        pullback.lift_snd _ _ _
      rw [h]
      infer_instance
    exact IsSeparated.of_comp ψ (pullback.snd _ _)
  have _ : IsClosedImmersion q := by
    have _ : IsClosedImmersion (q ≫ ψ) := hqψ ▸ inferInstance
    exact IsClosedImmersion.of_comp q ψ
  let P : Scheme.{u} := pullback (I.blowupMap f) hY
  have hsnd_open : IsOpenImmersion (pullback.snd (I.blowupMap f) hY ∣_ U') := by
    have hpre_eq : pullback.fst (I.blowupMap f) hY ⁻¹ᵁ (I.blowupMap f ⁻¹ᵁ U) =
        pullback.snd (I.blowupMap f) hY ⁻¹ᵁ U' := by
      rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage, hU']
    have hUY : pullback.snd (I.blowupMap f) hY ⁻¹ᵁ U' =
        pullback.fst (I.blowupMap f) hY ⁻¹ᵁ (I.blowupMap f ⁻¹ᵁ U) ⊓
          pullback.snd (I.blowupMap f) hY ⁻¹ᵁ U' := by
      rw [hpre_eq, inf_idem]
    have hpbU := Scheme.Hom.isPullback_resLE (IsPullback.of_hasPullback (I.blowupMap f) hY)
      (US := U) (UT := U') (UX := I.blowupMap f ⁻¹ᵁ U) hU'.ge le_rfl hUY
    have hopen_res : IsOpenImmersion ((I.blowupMap f).resLE U (I.blowupMap f ⁻¹ᵁ U) le_rfl) := by
      simpa [Scheme.Hom.resLE] using hopen
    have h1 : IsOpenImmersion
        ((pullback.snd (I.blowupMap f) hY).resLE U'
          (pullback.snd (I.blowupMap f) hY ⁻¹ᵁ U') le_rfl) :=
      MorphismProperty.of_isPullback hpbU hopen_res
    simpa [Scheme.Hom.resLE] using h1
  by_cases hVne : (V : Set Y).Nonempty
  · have hWVne : ((W ⊓ V : Y.Opens) : Set Y).Nonempty := by
      obtain ⟨y, -, hyW, hyV⟩ := PreirreducibleSpace.isPreirreducible_univ (X := Y) W V W.isOpen
        V.isOpen (by simpa using hWne) (by simpa using hVne)
      exact ⟨y, hyW, hyV⟩
    by_cases hPne : ((pullback.snd (I.blowupMap f) hY ⁻¹ᵁ U' : P.Opens) : Set P).Nonempty
    · have _ : IsIntegral U'.toScheme := by
        obtain ⟨p, hp⟩ := hPne
        exact isIntegral_opens_of_nonempty U' ⟨(pullback.snd (I.blowupMap f) hY) p, hp⟩
      have _ : IsIntegral (pullback.snd (I.blowupMap f) hY ⁻¹ᵁ U').toScheme := by
        have hrange_ne : ((pullback.snd (I.blowupMap f) hY ∣_ U').opensRange :
            Set U'.toScheme).Nonempty := by
          obtain ⟨p, hp⟩ := hPne
          exact ⟨(pullback.snd (I.blowupMap f) hY ∣_ U') ⟨p, hp⟩, ⟨⟨p, hp⟩, rfl⟩⟩
        have _ := isIntegral_opens_of_nonempty _ hrange_ne
        let eP := IsOpenImmersion.isoOfRangeEq (pullback.snd (I.blowupMap f) hY ∣_ U')
          (pullback.snd (I.blowupMap f) hY ∣_ U').opensRange.ι (by simp)
        exact isIntegral_of_isSchemeTheoreticallyDominant eP.inv
      have hq_pre : q ⁻¹ᵁ (pullback.snd (I.blowupMap f) hY ⁻¹ᵁ U') =
          (I * J).blowupMap f ⁻¹ᵁ U' := by
        rw [← Scheme.Hom.comp_preimage]
        simp [q]
      let qU' : ((I * J).blowupMap f ⁻¹ᵁ U').toScheme ⟶
          (pullback.snd (I.blowupMap f) hY ⁻¹ᵁ U').toScheme :=
        (((I * J).comap f).blowup.isoOfEq hq_pre).inv ≫
          (q ∣_ (pullback.snd (I.blowupMap f) hY ⁻¹ᵁ U'))
      have hqU'_comp : qU' ≫ (pullback.snd (I.blowupMap f) hY ∣_ U') =
          (I * J).blowupMap f ∣_ U' := by
        rw [← cancel_mono U'.ι]
        simp [qU', q]
      let O : (pullback.snd (I.blowupMap f) hY ⁻¹ᵁ U').toScheme.Opens :=
        (pullback.snd (I.blowupMap f) hY ∣_ U') ⁻¹ᵁ (U'.ι ⁻¹ᵁ ((I * J).blowupToBase ⁻¹ᵁ W))
      have hOne : (O : Set (pullback.snd (I.blowupMap f) hY ⁻¹ᵁ U').toScheme).Nonempty := by
        have h1ne : ((pullback.snd (I.blowupMap f) hY ∣_ U').opensRange :
            Set U'.toScheme).Nonempty := by
          obtain ⟨p, hp⟩ := hPne
          exact ⟨(pullback.snd (I.blowupMap f) hY ∣_ U') ⟨p, hp⟩, ⟨⟨p, hp⟩, rfl⟩⟩
        have h2ne : ((U'.ι ⁻¹ᵁ ((I * J).blowupToBase ⁻¹ᵁ W) : U'.toScheme.Opens) :
            Set U'.toScheme).Nonempty := by
          obtain ⟨y, hyW, hyV⟩ := hWVne
          have hy_compl : y ∈ (I * J).support.compl := Set.disjoint_left.mp hIJ hyW
          have _ : IsIso ((I * J).blowupToBase ∣_ (I * J).support.compl) :=
            (I * J).isIso_blowupToBase_restrict_compl_support
          obtain ⟨z, hz⟩ := ((I * J).blowupToBase ∣_ (I * J).support.compl).surjective ⟨y, hy_compl⟩
          let z0 : (I * J).blowup := ((I * J).blowupToBase ⁻¹ᵁ (I * J).support.compl).ι z
          have hz_base : (I * J).blowupToBase z0 = y := by
            have h := congrArg (Scheme.Opens.ι (I * J).support.compl) hz
            rwa [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply] at h
          exact ⟨⟨z0, by change (I * J).blowupToBase z0 ∈ V; rwa [hz_base]⟩,
            by change (I * J).blowupToBase z0 ∈ W; rwa [hz_base]⟩
        obtain ⟨u, -, hu1, hu2⟩ := PreirreducibleSpace.isPreirreducible_univ (X := U'.toScheme)
          (pullback.snd (I.blowupMap f) hY ∣_ U').opensRange
          (U'.ι ⁻¹ᵁ ((I * J).blowupToBase ⁻¹ᵁ W))
          (pullback.snd (I.blowupMap f) hY ∣_ U').opensRange.isOpen
          (U'.ι ⁻¹ᵁ ((I * J).blowupToBase ⁻¹ᵁ W)).isOpen
          (by simpa using h1ne) (by simpa using h2ne)
        obtain ⟨p, rfl⟩ := hu1
        exact ⟨p, hu2⟩
      have hOsub : (O : Set _) ⊆ Set.range qU' := by
        intro p hpO
        let pP : P := (pullback.snd (I.blowupMap f) hY ⁻¹ᵁ U').ι p
        have hpW : (I * J).blowupToBase (pullback.snd (I.blowupMap f) hY pP) ∈ W := by
          have hpO' : (I * J).blowupToBase (U'.ι ((pullback.snd (I.blowupMap f) hY ∣_ U') p)) ∈ W :=
            hpO
          have h := congrFun (congrArg (fun g : _ ⟶ (I * J).blowup ↦ (g : _ → _))
            (morphismRestrict_ι (pullback.snd (I.blowupMap f) hY) U')) p
          exact h ▸ hpO'
        let x0 : (I.comap f).blowup := pullback.fst (I.blowupMap f) hY pP
        let x : X := (I.comap f).blowupToBase x0
        have hfx : f x = (I * J).blowupToBase (pullback.snd (I.blowupMap f) hY pP) := by
          have hcomp : pullback.fst (I.blowupMap f) hY ≫ (I.comap f).blowupToBase ≫ f =
              pullback.snd (I.blowupMap f) hY ≫ (I * J).blowupToBase := by
            rw [← Scheme.IdealSheafData.blowupMap_blowupToBase, pullback.condition_assoc,
              Scheme.IdealSheafData.blowupMulFst_blowupToBase]
          exact congrFun (congrArg (fun g : P ⟶ Y ↦ (g : P → Y)) hcomp) pP
        have hxW : x ∈ f ⁻¹ᵁ W := by change f x ∈ W; rwa [hfx]
        have hdisjX : Disjoint ((f ⁻¹ᵁ W : X.Opens) : Set X)
            (((I * J).comap f).support : Set X) := by
          rw [Scheme.IdealSheafData.support_comap]
          exact Set.disjoint_left.mpr fun a ha1 ha2 ↦ Set.disjoint_left.mp hIJ ha1 ha2
        have _ : IsIso (((I * J).comap f).blowupToBase ∣_ (f ⁻¹ᵁ W)) :=
          ((I * J).comap f).isIso_blowupToBase_restrict_of_disjoint_support hdisjX
        obtain ⟨z, hz⟩ := (((I * J).comap f).blowupToBase ∣_ (f ⁻¹ᵁ W)).surjective ⟨x, hxW⟩
        let zX : ((I * J).comap f).blowup := (((I * J).comap f).blowupToBase ⁻¹ᵁ (f ⁻¹ᵁ W)).ι z
        have hz_base : ((I * J).comap f).blowupToBase zX = x := by
          have h := congrArg (Scheme.Opens.ι (f ⁻¹ᵁ W)) hz
          rwa [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply] at h
        have hzU' : zX ∈ (I * J).blowupMap f ⁻¹ᵁ U' := by
          change (I * J).blowupToBase ((I * J).blowupMap f zX) ∈ V
          rw [← Scheme.Hom.comp_apply, Scheme.IdealSheafData.blowupMap_blowupToBase,
            Scheme.Hom.comp_apply, hz_base, hfx]
          exact p.2
        have _ : IsIso ((I * J).blowupToBase ∣_ W) :=
          (I * J).isIso_blowupToBase_restrict_of_disjoint_support hIJ
        have hqz_snd : (I * J).blowupMap f zX = pullback.snd (I.blowupMap f) hY pP := by
          have hinjY : Function.Injective ((I * J).blowupToBase ∣_ W) :=
            (Scheme.Hom.isOpenEmbedding ((I * J).blowupToBase ∣_ W)).injective
          have h1 : (I * J).blowupMap f zX ∈ (I * J).blowupToBase ⁻¹ᵁ W := by
            change (I * J).blowupToBase ((I * J).blowupMap f zX) ∈ W
            rw [← Scheme.Hom.comp_apply, Scheme.IdealSheafData.blowupMap_blowupToBase,
              Scheme.Hom.comp_apply, hz_base]
            exact hxW
          have h2 : pullback.snd (I.blowupMap f) hY pP ∈ (I * J).blowupToBase ⁻¹ᵁ W := hpW
          let a1 : ((I * J).blowupToBase ⁻¹ᵁ W).toScheme := ⟨(I * J).blowupMap f zX, h1⟩
          let a2 : ((I * J).blowupToBase ⁻¹ᵁ W).toScheme :=
            ⟨pullback.snd (I.blowupMap f) hY pP, h2⟩
          have heqW : ((I * J).blowupToBase ∣_ W) a1 = ((I * J).blowupToBase ∣_ W) a2 := by
            apply (Scheme.Hom.isOpenEmbedding W.ι).injective
            have hL : W.ι (((I * J).blowupToBase ∣_ W) a1) =
                (I * J).blowupToBase ((I * J).blowupMap f zX) :=
              congrFun (congrArg (fun g : _ ⟶ Y ↦ (g : _ → _))
                (morphismRestrict_ι (I * J).blowupToBase W)) a1
            have hR : W.ι (((I * J).blowupToBase ∣_ W) a2) =
                (I * J).blowupToBase (pullback.snd (I.blowupMap f) hY pP) :=
              congrFun (congrArg (fun g : _ ⟶ Y ↦ (g : _ → _))
                (morphismRestrict_ι (I * J).blowupToBase W)) a2
            have heq : (I * J).blowupToBase ((I * J).blowupMap f zX) =
                (I * J).blowupToBase (pullback.snd (I.blowupMap f) hY pP) := by
              rw [← Scheme.Hom.comp_apply, Scheme.IdealSheafData.blowupMap_blowupToBase,
                Scheme.Hom.comp_apply, hz_base, hfx]
            exact hL.trans (heq.trans hR.symm)
          exact congrArg Subtype.val (hinjY heqW)
        refine ⟨⟨zX, hzU'⟩, ?_⟩
        have _ := hsnd_open
        apply (Scheme.Hom.isOpenEmbedding (pullback.snd (I.blowupMap f) hY ∣_ U')).injective
        apply (Scheme.Hom.isOpenEmbedding U'.ι).injective
        have h1 : U'.ι ((pullback.snd (I.blowupMap f) hY ∣_ U') (qU' ⟨zX, hzU'⟩)) =
            (I * J).blowupMap f zX := by
          have hcomp : qU' ≫ (pullback.snd (I.blowupMap f) hY ∣_ U') ≫ U'.ι =
              ((I * J).blowupMap f ⁻¹ᵁ U').ι ≫ (I * J).blowupMap f := by
            rw [← Category.assoc, hqU'_comp, morphismRestrict_ι]
          exact congrFun (congrArg (fun g : _ ⟶ (I * J).blowup ↦ (g : _ → _)) hcomp) ⟨zX, hzU'⟩
        have h2 : U'.ι ((pullback.snd (I.blowupMap f) hY ∣_ U') p) =
            pullback.snd (I.blowupMap f) hY pP :=
          congrFun (congrArg (fun g : _ ⟶ (I * J).blowup ↦ (g : _ → _))
            (morphismRestrict_ι (pullback.snd (I.blowupMap f) hY) U')) p
        exact h1.trans (hqz_snd.trans h2.symm)
      have _ : IsIso qU' :=
        isIso_of_isClosedImmersion_of_nonempty_open_subset_range qU' hOne hOsub
      rw [← hqU'_comp]
      exact @IsOpenImmersion.comp _ _ _ _ _ inferInstance hsnd_open
    · rw [Set.not_nonempty_iff_eq_empty] at hPne
      have _ : IsEmpty (((I * J).blowupMap f ⁻¹ᵁ U').toScheme) :=
        ⟨fun x ↦ Set.notMem_empty (q x.1) (hPne ▸ by
          change pullback.snd (I.blowupMap f) hY (q x.1) ∈ U'
          rw [← Scheme.Hom.comp_apply]
          simpa [q] using x.2)⟩
      infer_instance
  · rw [Set.not_nonempty_iff_eq_empty] at hVne
    have _ : IsEmpty (((I * J).blowupMap f ⁻¹ᵁ U').toScheme) :=
      ⟨fun x ↦ Set.notMem_empty ((I * J).blowupToBase ((I * J).blowupMap f x.1)) (hVne ▸ x.2)⟩
    infer_instance

/-- The support of a finite product of ideal sheaves avoids `W` whenever each factor does. -/
theorem disjoint_support_prod {Y : Scheme.{u}} {ι : Type*} (s : Finset ι)
    (I : ι → Y.IdealSheafData) (W : Y.Opens)
    (hI : ∀ i ∈ s, Disjoint (W : Set Y) ((I i).support : Set Y)) :
    Disjoint (W : Set Y) (((∏ i ∈ s, I i : Y.IdealSheafData).support : Set Y)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Scheme.IdealSheafData.support_mul, Closeds.coe_sup,
      Set.disjoint_union_right]
    exact ⟨hI a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hI i (Finset.mem_insert_of_mem hi)⟩

/-- If `I i` turns `f` into an open immersion over `V`, then the product `∏ j, I j` turns `f`
into an open immersion over `V`. -/
theorem isOpenImmersion_blowupMap_prod_restrict {X Y : Scheme.{u}} [IsIntegral Y]
    (f : X ⟶ Y) [IsSeparated f] {m : ℕ} (I : Fin m → Y.IdealSheafData)
    (W : Y.Opens) (hWne : (W : Set Y).Nonempty)
    (hI : ∀ i, Disjoint (W : Set Y) ((I i).support : Set Y))
    (i : Fin m) (V : Y.Opens)
    (hopen : IsOpenImmersion ((I i).blowupMap f ∣_ ((I i).blowupToBase ⁻¹ᵁ V))) :
    IsOpenImmersion ((∏ j : Fin m, I j).blowupMap f ∣_
      ((∏ j : Fin m, I j).blowupToBase ⁻¹ᵁ V)) := by
  classical
  have hprod : (∏ j : Fin m, I j) = I i * ∏ j ∈ Finset.univ.erase i, I j :=
    (Finset.mul_prod_erase Finset.univ I (Finset.mem_univ i)).symm
  rw [hprod]
  exact isOpenImmersion_blowupMap_mul_restrict f (I i) (∏ j ∈ Finset.univ.erase i, I j) W hWne
    (hI i) (disjoint_support_prod _ I W fun j _ ↦ hI j) V hopen

end ProductStability

/-! ### Bridging affine blowup charts with `I.blowupMap f` -/

section AffineChartBridge

/-- If `affineBlowupBaseChangeHom J S ≫ pullback.fst` is an open immersion and `J.map φ.hom = J'`,
then there is an open immersion `Proj (grade J') ⟶ Proj (grade J)` over `Spec.map φ`. -/
private theorem exists_affine_blowup_chart_comp {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (J : Ideal R) (J' : Ideal S) (hJ : J.map φ.hom = J')
    (hopen : let _ : Algebra R S := φ.hom.toAlgebra
      IsOpenImmersion (affineBlowupBaseChangeHom J S ≫ pullback.fst _ _)) :
    ∃ m : Proj (reesAlgebra.grade J') ⟶ Proj (reesAlgebra.grade J),
      IsOpenImmersion m ∧
        m ≫ Proj.toSpecCoeff (reesAlgebra.grade J) =
          Proj.toSpecCoeff (reesAlgebra.grade J') ≫ Spec.map φ := by
  subst hJ
  let _ : Algebra R S := φ.hom.toAlgebra
  refine ⟨affineBlowupBaseChangeHom J S ≫ pullback.fst _ _, hopen, ?_⟩
  rw [Category.assoc, pullback.condition, affineBlowupBaseChangeHom_snd_assoc]
  rfl

/-- Over an affine open `U` of `Y` whose preimage `f ⁻¹ᵁ U` is affine, if the affine blowup map
for `I(U)` along `f.appLE U (f ⁻¹ᵁ U) le_rfl` is an open immersion, then `I.blowupMap f` is an
open immersion over `I.blowupToBase ⁻¹ᵁ U`. -/
theorem isOpenImmersion_blowupMap_restrict_of_affine {X Y : Scheme.{u}} (f : X ⟶ Y)
    (I : Y.IdealSheafData) {U : Y.Opens} (hU : IsAffineOpen U) (hU' : IsAffineOpen (f ⁻¹ᵁ U))
    (hopen : let _ : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom.toAlgebra
      IsOpenImmersion (affineBlowupBaseChangeHom (I.ideal ⟨U, hU⟩) Γ(X, f ⁻¹ᵁ U) ≫
        pullback.fst _ _)) :
    IsOpenImmersion (I.blowupMap f ∣_ (I.blowupToBase ⁻¹ᵁ U)) := by
  obtain ⟨m, hm_open, hm_comm⟩ := exists_affine_blowup_chart_comp (f.appLE U (f ⁻¹ᵁ U) le_rfl)
    (I.ideal ⟨U, hU⟩) ((I.comap f).ideal ⟨f ⁻¹ᵁ U, hU'⟩)
    (I.ideal_comap_of_le f ⟨U, hU⟩ ⟨f ⁻¹ᵁ U, hU'⟩ le_rfl).symm hopen
  have hsq : Spec.map (f.appLE U (f ⁻¹ᵁ U) le_rfl) ≫ hU.fromSpec = hU'.fromSpec ≫ f :=
    IsAffineOpen.SpecMap_appLE_fromSpec f hU hU' le_rfl
  have hcomm : (I.comap f).blowupChart hU' ≫ I.blowupMap f = m ≫ I.blowupChart hU := by
    refine I.blowup_hom_ext ?_ ?_
    · rw [Category.assoc, Scheme.IdealSheafData.blowupMap_blowupToBase,
        Category.assoc, I.blowupChart_blowupToBase hU, reassoc_of% hm_comm, hsq,
        (I.comap f).blowupChart_blowupToBase_assoc hU']
    · rw [Category.assoc, Scheme.IdealSheafData.blowupMap_blowupToBase, ← Category.assoc,
        Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
      exact (I.comap f).isEffectiveCartier_comap_blowupToBase.comap _
  have hrange : ((I.comap f).blowupChart hU').opensRange =
      I.blowupMap f ⁻¹ᵁ (I.blowupChart hU).opensRange := by
    rw [(I.comap f).opensRange_blowupChart hU', I.opensRange_blowupChart hU,
      ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
      Scheme.IdealSheafData.blowupMap_blowupToBase]
  have hpb : IsPullback ((I.comap f).blowupChart hU') m (I.blowupMap f) (I.blowupChart hU) :=
    (IsOpenImmersion.isPullback m ((I.comap f).blowupChart hU') (I.blowupChart hU)
      (I.blowupMap f) hcomm hrange.symm).flip
  have hres_iso : Arrow.mk (I.blowupMap f ∣_ (I.blowupToBase ⁻¹ᵁ U)) ≅ Arrow.mk m := by
    rw [← I.opensRange_blowupChart hU]
    exact (morphismRestrictOpensRange (I.blowupMap f) (I.blowupChart hU)) ≪≫
      Arrow.isoMk hpb.isoPullback.symm (Iso.refl _) (by simp)
  exact (MorphismProperty.arrow_mk_iso_iff @IsOpenImmersion hres_iso).mpr hm_open

end AffineChartBridge

/-! ### Case 1: Affine source `X` -/

section AffineSource

/-- If `Y` is integral and `f : X ⟶ Y` is quasi-compact with `f ∣_ W` an open immersion and
`f ⁻¹ᵁ W` nonempty, then `f` is scheme-theoretically dominant. -/
private theorem isSchemeTheoreticallyDominant_of_open_restrict {X Y : Scheme.{u}}
    [IsIntegral Y] (f : X ⟶ Y) (W : Y.Opens)
    (hprene : ((f ⁻¹ᵁ W : X.Opens) : Set X).Nonempty)
    (hWopen : IsOpenImmersion (f ∣_ W)) :
    IsSchemeTheoreticallyDominant f := by
  have hUne : (W.ι ''ᵁ (f ∣_ W).opensRange : Set Y).Nonempty := by
    obtain ⟨x, hx⟩ := hprene
    let x' : (f ⁻¹ᵁ W).toScheme := ⟨x, hx⟩
    have hcomp : W.ι ((f ∣_ W) x') = f x :=
      congrFun (congrArg (fun g : (f ⁻¹ᵁ W).toScheme ⟶ Y ↦ (g : _ → _))
        (morphismRestrict_ι f W)) x'
    exact ⟨f x, (f ∣_ W) x', ⟨x', rfl⟩, hcomp⟩
  have hUsub : (W.ι ''ᵁ (f ∣_ W).opensRange : Set Y) ⊆ Set.range f := by
    rintro _ ⟨_, ⟨x', rfl⟩, rfl⟩
    refine ⟨(f ⁻¹ᵁ W).ι x', ?_⟩
    exact (congrFun (congrArg (fun g : (f ⁻¹ᵁ W).toScheme ⟶ Y ↦ (g : _ → _))
      (morphismRestrict_ι f W)) x').symm
  have hdense : DenseRange f :=
    (dense_of_isOpen_nonempty (W.ι ''ᵁ (f ∣_ W).opensRange).isOpen hUne).mono hUsub
  have _ : IsDominant f := ⟨hdense⟩
  exact IsSchemeTheoreticallyDominant.of_isDominant f

/-- **Affine-source `W`-admissible blowup open-immersion theorem**: if `X` is affine and integral,
`Y` is integral, compact, separated, and locally Noetherian, `f : X ⟶ Y` is locally of finite type,
and `f ∣_ W` is an open immersion with `f ⁻¹ᵁ W` nonempty, then there is an ideal sheaf `I` on `Y`
disjoint from `W` such that `I.blowupMap f` is an open immersion. -/
theorem exists_blowup_isOpenImmersion_of_isAffine {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsAffine X]
    [IsLocallyNoetherian Y] [CompactSpace Y] [Y.IsSeparated]
    (f : X ⟶ Y) [LocallyOfFiniteType f]
    (W : Y.Opens) (hWne : (W : Set Y).Nonempty)
    (hprene : ((f ⁻¹ᵁ W : X.Opens) : Set X).Nonempty)
    (hWopen : IsOpenImmersion (f ∣_ W)) :
    ∃ I : Y.IdealSheafData,
      Disjoint (W : Set Y) (I.support : Set Y) ∧
      IsOpenImmersion (I.blowupMap f) := by
  classical
  have _ : IsAffineHom f := IsAffineHom.of_comp f (terminal.from Y)
  have _ : IsSeparated f := inferInstance
  have _ : IsSchemeTheoreticallyDominant f :=
    isSchemeTheoreticallyDominant_of_open_restrict f W hprene hWopen
  -- Cover compact `Y` by finitely many affine opens.
  choose V hV hmem _ using fun y : Y ↦ exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y ↦ (V y : Set Y))
    (fun y ↦ (V y).isOpen) fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hmem y⟩
  let eFin := Fintype.equivFin t
  let U : Fin (Fintype.card t) → Y.Opens := fun i ↦ V (eFin.symm i).1
  have hU : ∀ i, IsAffineOpen (U i) := fun i ↦ hV (eFin.symm i).1
  have hUcov : ⨆ i, U i = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨y0, hy0, hyV⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
    exact Opens.mem_iSup.mpr ⟨eFin ⟨y0, hy0⟩, by simpa [U] using hyV⟩
  -- For each `i`, build an ideal sheaf `Ii` avoiding `W` making `blowupMap f` an open immersion
  -- over `U i`.
  have hex : ∀ i, ∃ Ii : Y.IdealSheafData,
      Disjoint (W : Set Y) (Ii.support : Set Y) ∧
      IsOpenImmersion (Ii.blowupMap f ∣_ (Ii.blowupToBase ⁻¹ᵁ U i)) := by
    intro i
    by_cases hprei : ((f ⁻¹ᵁ U i : X.Opens) : Set X).Nonempty
    · have hU' : IsAffineOpen (f ⁻¹ᵁ U i) := IsAffineHom.isAffine_preimage (U i) (hU i)
      have _ : Nonempty (f ⁻¹ᵁ U i) := Set.nonempty_coe_sort.mpr hprei
      have _ : Nonempty (U i) := by
        obtain ⟨x, hx⟩ := hprei
        exact ⟨⟨f x, hx⟩⟩
      let B := Γ(Y, U i)
      let A := Γ(X, f ⁻¹ᵁ U i)
      let φ : B ⟶ A := f.appLE (U i) (f ⁻¹ᵁ U i) le_rfl
      let _ : Algebra B A := φ.hom.toAlgebra
      have _ : IsDomain B := IsIntegral.component_integral (U i)
      have _ : IsDomain A := IsIntegral.component_integral (f ⁻¹ᵁ U i)
      have _ : Algebra.FiniteType B A :=
        HasRingHomProperty.appLE @LocallyOfFiniteType f ‹_› ⟨U i, hU i⟩ ⟨f ⁻¹ᵁ U i, hU'⟩ le_rfl
      have hinj : Function.Injective (algebraMap B A) := by
        change Function.Injective φ.hom
        have happ : f.app (U i) = φ := Scheme.Hom.app_eq_appLE f
        rw [← happ]
        exact f.app_injective (U i)
      -- Cover `(hU i).fromSpec ⁻¹ᵁ W` by finitely many nonempty basic opens `D(g l)` in `Spec B`.
      have _ : IsNoetherianRing B := IsLocallyNoetherian.component_noetherian ⟨U i, hU i⟩
      let OW : (Spec B).Opens := (hU i).fromSpec ⁻¹ᵁ W
      have hOW_compact : IsCompact (OW : Set (Spec B)) := NoetherianSpace.isCompact _
      have hex_basic : ∀ x ∈ (OW : Set (Spec B)),
          ∃ b : B, x ∈ PrimeSpectrum.basicOpen b ∧
            (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum B)) ⊆ (OW : Set (Spec B)) := by
        intro x hx
        obtain ⟨_, ⟨b, rfl⟩, hxb, hbsub⟩ :=
          PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx OW.isOpen
        exact ⟨b, hxb, hbsub⟩
      choose b hx_b hb_sub using fun x : OW ↦ hex_basic x.1 x.2
      obtain ⟨sFin, hsFin⟩ := hOW_compact.elim_finite_subcover
        (fun x : OW ↦ (PrimeSpectrum.basicOpen (b x) : Set (PrimeSpectrum B)))
        (fun x : OW ↦ (PrimeSpectrum.basicOpen (b x)).isOpen)
        fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hx_b ⟨x, hx⟩⟩
      let eS := Fintype.equivFin sFin
      let g : Fin (Fintype.card sFin) → B := fun l ↦ b (eS.symm l).1
      have hg_ne : ∀ l, g l ≠ 0 := by
        intro l h0
        have hx := hx_b (eS.symm l).1
        change g l ∉ ((eS.symm l).1.1).asIdeal at hx
        exact hx (h0 ▸ Ideal.zero_mem _)
      have hOW_cov : ∀ x ∈ (OW : Set (Spec B)), ∃ l, x ∈ PrimeSpectrum.basicOpen (g l) := by
        intro x hx
        obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hsFin hx)
        refine ⟨eS ⟨y, hy⟩, ?_⟩
        dsimp only [g]
        rw [Equiv.symm_apply_apply]
        exact hxy
      -- Over each `D(g l)`, `Spec.map φ ∣_ D(g l)` is an open immersion.
      have hpb_spec : IsPullback (Spec.map φ) hU'.fromSpec (hU i).fromSpec f :=
        IsOpenImmersion.isPullback (Spec.map φ) hU'.fromSpec (hU i).fromSpec f
          (IsAffineOpen.SpecMap_appLE_fromSpec f (hU i) hU' le_rfl).symm
          (by rw [hU'.opensRange_fromSpec, (hU i).opensRange_fromSpec])
      have hopen_g : ∀ l, IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B A)) ∣_
          PrimeSpectrum.basicOpen (g l)) := by
        intro l
        let Bl : (Spec B).Opens := PrimeSpectrum.basicOpen (g l)
        let Wl : Y.Opens := (hU i).fromSpec ''ᵁ Bl
        have hWl_le : Wl ≤ W := by
          rintro y ⟨x, hx, rfl⟩
          exact hb_sub (eS.symm l).1 hx
        have hopen_Wl : IsOpenImmersion (f ∣_ Wl) := by
          have hpb_Wl : IsPullback (f ∣_ Wl) (X.homOfLE (f.preimage_mono hWl_le))
              (Y.homOfLE hWl_le) (f ∣_ W) := by
            refine IsOpenImmersion.isPullback (f ∣_ Wl) (X.homOfLE (f.preimage_mono hWl_le))
              (Y.homOfLE hWl_le) (f ∣_ W) ?_ ?_
            · rw [← cancel_mono W.ι]; simp
            · rw [Scheme.opensRange_homOfLE, Scheme.opensRange_homOfLE,
                ← Scheme.Hom.comp_preimage, morphismRestrict_ι, Scheme.Hom.comp_preimage]
          exact MorphismProperty.of_isPullback hpb_Wl.flip hWopen
        have hBl_eq : (hU i).fromSpec ⁻¹ᵁ Wl = Bl :=
          Scheme.Hom.preimage_image_eq _ _
        have hpre_eq : hU'.fromSpec ⁻¹ᵁ (f ⁻¹ᵁ Wl) = Spec.map φ ⁻¹ᵁ Bl := by
          rw [← Scheme.Hom.comp_preimage, ← hpb_spec.w, Scheme.Hom.comp_preimage, hBl_eq]
        have hUY : Spec.map φ ⁻¹ᵁ Bl =
            hU'.fromSpec ⁻¹ᵁ (f ⁻¹ᵁ Wl) ⊓ Spec.map φ ⁻¹ᵁ Bl := by
          rw [hpre_eq, inf_idem]
        have hpb_l := Scheme.Hom.isPullback_resLE hpb_spec.flip (US := Wl) (UT := Bl)
          (UX := f ⁻¹ᵁ Wl) hBl_eq.ge le_rfl hUY
        have hopen_Wl_res : IsOpenImmersion (f.resLE Wl (f ⁻¹ᵁ Wl) le_rfl) := by
          simpa [Scheme.Hom.resLE] using hopen_Wl
        have hopen_res : IsOpenImmersion ((Spec.map φ).resLE Bl (Spec.map φ ⁻¹ᵁ Bl) le_rfl) :=
          MorphismProperty.of_isPullback hpb_l hopen_Wl_res
        have hopen_res' : IsOpenImmersion (Spec.map φ ∣_ Bl) := by
          simpa [Scheme.Hom.resLE] using hopen_res
        have hφ_eq : CommRingCat.ofHom (algebraMap B A) = φ := rfl
        rw [hφ_eq]
        exact hopen_res'
      -- Apply the affine blowup theorem!
      obtain ⟨J, -, hg_mem, hJopen⟩ :=
        exists_ideal_affineBlowup_isOpenImmersion (B := B) (A := A) g hg_ne hinj hopen_g
      let Jsheaf : (Spec B).IdealSheafData :=
        Scheme.IdealSheafData.ofIdealTop (J.map (Scheme.ΓSpecIso B).inv.hom)
      have hdisj_J : Disjoint ((hU i).fromSpec ⁻¹' (W : Set Y))
          (Jsheaf.support : Set (Spec B)) := by
        refine Set.disjoint_left.mpr fun x hxW hxJ ↦ ?_
        obtain ⟨l, hxl⟩ := hOW_cov x hxW
        obtain ⟨N, hN⟩ := hg_mem l
        dsimp only [Jsheaf] at hxJ
        rw [Scheme.IdealSheafData.coe_support_ofIdealTop, Spec_zeroLocus] at hxJ
        have hmem : g l ^ N ∈ x.asIdeal := hxJ (Ideal.mem_map_of_mem _ hN)
        exact hxl (x.isPrime.mem_of_pow_mem N hmem)
      obtain ⟨Ii, -, hIi_comap, hIi_disj, -, -, -⟩ :=
        Jsheaf.exists_blowup_extension (hU i).fromSpec W hdisj_J
      have hIi_ideal : Ii.ideal ⟨U i, hU i⟩ = J := by
        have h1 : Scheme.IdealSheafData.ofIdealTop
            ((Ii.ideal ⟨U i, hU i⟩).map (Scheme.ΓSpecIso B).inv.hom) = Jsheaf := by
          rw [← Ii.comap_fromSpec_eq_ofIdealTop (hU i), hIi_comap]
        have h2 := congrArg (fun K : (Spec B).IdealSheafData ↦
          K.ideal ⟨⊤, isAffineOpen_top (Spec B)⟩) h1
        simp only [Jsheaf, Scheme.IdealSheafData.ofIdealTop_ideal, homOfLE_refl, op_id,
          CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id] at h2
        have h3 := congrArg (Ideal.map (Scheme.ΓSpecIso B).hom.hom) h2
        rw [Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id,
          CommRingCat.hom_id, Ideal.map_id, Ideal.map_id] at h3
        exact h3
      refine ⟨Ii, hIi_disj, isOpenImmersion_blowupMap_restrict_of_affine f Ii (hU i) hU' ?_⟩
      rw [hIi_ideal]
      exact hJopen
    · -- `f ⁻¹ᵁ U i` is empty: take `Ii = ⊤`.
      refine ⟨⊤, by simp, ?_⟩
      rw [Set.not_nonempty_iff_eq_empty] at hprei
      have _ : IsEmpty ((((⊤ : Y.IdealSheafData).blowupMap f ⁻¹ᵁ
          ((⊤ : Y.IdealSheafData).blowupToBase ⁻¹ᵁ U i)) :
            ((⊤ : Y.IdealSheafData).comap f).blowup.Opens).toScheme) :=
        ⟨fun x ↦ Set.notMem_empty (((⊤ : Y.IdealSheafData).comap f).blowupToBase x.1) (hprei ▸ by
          have hx : (⊤ : Y.IdealSheafData).blowupToBase ((⊤ : Y.IdealSheafData).blowupMap f x.1) ∈
              U i := x.2
          rwa [← Scheme.Hom.comp_apply, Scheme.IdealSheafData.blowupMap_blowupToBase,
            Scheme.Hom.comp_apply] at hx)⟩
      infer_instance
  choose Ii hIi_disj hIi_open using hex
  refine ⟨∏ i : Fin (Fintype.card t), Ii i,
    disjoint_support_prod Finset.univ Ii W fun i _ ↦ hIi_disj i, ?_⟩
  refine IsZariskiLocalAtTarget.of_iSup_eq_top
    (fun i ↦ (∏ j : Fin (Fintype.card t), Ii j).blowupToBase ⁻¹ᵁ U i)
    (by rw [← Scheme.Hom.preimage_iSup, hUcov, Scheme.Hom.preimage_top]) fun i ↦ ?_
  exact isOpenImmersion_blowupMap_prod_restrict f Ii W hWne hIi_disj i (U i) (hIi_open i)

end AffineSource

/-! ### Case 2: General quasi-compact separated source `X` -/

section GlobalMain

/-- **Global `W`-admissible blowup open-immersion theorem**: if `X, Y` are integral, compact, and
separated with `Y` locally Noetherian, `f : X ⟶ Y` is locally of finite type, and `f ∣_ W` is an
open immersion over a nonempty open `W` with `f ⁻¹ᵁ W` nonempty, then there is an ideal sheaf `I`
on `Y` disjoint from `W` such that `I.blowupMap f : (I.comap f).blowup ⟶ I.blowup` is an open
immersion. -/
theorem exists_blowup_isOpenImmersion_of_isOpenImmersion_restrict {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y]
    [CompactSpace X] [X.IsSeparated]
    [IsLocallyNoetherian Y] [CompactSpace Y] [Y.IsSeparated]
    (f : X ⟶ Y) [LocallyOfFiniteType f]
    (W : Y.Opens) (hWne : (W : Set Y).Nonempty)
    (hprene : ((f ⁻¹ᵁ W : X.Opens) : Set X).Nonempty)
    (hWopen : IsOpenImmersion (f ∣_ W)) :
    ∃ I : Y.IdealSheafData,
      Disjoint (W : Set Y) (I.support : Set Y) ∧
      IsOpenImmersion (I.blowupMap f) := by
  classical
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have _ : IsSeparated f := IsSeparated.of_comp f (terminal.from Y)
  -- Cover compact `X` by finitely many nonempty affine opens `U i`.
  choose Vx hVx hmemx _ using fun x : X ↦ exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (Vx x : Set X))
    (fun x ↦ (Vx x).isOpen) fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hmemx x⟩
  let eFin := Fintype.equivFin t
  let m := Fintype.card t
  let U : Fin m → X.Opens := fun i ↦ Vx (eFin.symm i).1
  have hU : ∀ i, IsAffineOpen (U i) := fun i ↦ hVx (eFin.symm i).1
  have hUne : ∀ i, (U i : Set X).Nonempty := fun i ↦ ⟨(eFin.symm i).1, hmemx (eFin.symm i).1⟩
  have hUcov : ⨆ i, U i = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨x0, hx0, hxV⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨eFin ⟨x0, hx0⟩, by simpa [U] using hxV⟩
  -- Apply Case 1 to each `f_i := (U i).ι ≫ f : (U i).toScheme ⟶ Y`.
  have hex : ∀ i : Fin m, ∃ Ii : Y.IdealSheafData,
      Disjoint (W : Set Y) (Ii.support : Set Y) ∧
      IsOpenImmersion (Ii.blowupMap ((U i).ι ≫ f)) := by
    intro i
    have _ : IsIntegral (U i).toScheme := isIntegral_opens_of_nonempty (U i) (hUne i)
    have _ : IsAffine (U i).toScheme := hU i
    have hprei : ((((U i).ι ≫ f) ⁻¹ᵁ W : (U i).toScheme.Opens) : Set (U i).toScheme).Nonempty := by
      obtain ⟨x, -, hxU, hxW⟩ := PreirreducibleSpace.isPreirreducible_univ (X := X) (U i) (f ⁻¹ᵁ W)
        (U i).isOpen (f ⁻¹ᵁ W).isOpen (by simpa using hUne i) (by simpa using hprene)
      exact ⟨⟨x, hxU⟩, hxW⟩
    have hWopeni : IsOpenImmersion (((U i).ι ≫ f) ∣_ W) := by
      rw [morphismRestrict_comp]
      have h1 : IsOpenImmersion ((U i).ι ∣_ (f ⁻¹ᵁ W)) :=
        IsZariskiLocalAtTarget.restrict (P := @IsOpenImmersion)
          (inferInstance : IsOpenImmersion (U i).ι) (f ⁻¹ᵁ W)
      exact @IsOpenImmersion.comp _ _ _ _ _ h1 hWopen
    exact exists_blowup_isOpenImmersion_of_isAffine ((U i).ι ≫ f) W hWne hprei hWopeni
  choose Ii hIi_disj hIi_open using hex
  let I : Y.IdealSheafData := ∏ i : Fin m, Ii i
  have hI_disj : Disjoint (W : Set Y) (I.support : Set Y) :=
    disjoint_support_prod Finset.univ Ii W fun i _ ↦ hIi_disj i
  refine ⟨I, hI_disj, ?_⟩
  let X' := (I.comap f).blowup
  let Y' := I.blowup
  let φ : X' ⟶ Y' := I.blowupMap f
  have _ : IsIntegral Y' := isIntegral_blowup I (hWne.mono (Set.disjoint_left.mp hI_disj))
  have _ : IsProper (I.comap f).blowupToBase := inferInstance
  have _ : X'.IsSeparated :=
    ⟨by
      rw [show terminal.from X' = (I.comap f).blowupToBase ≫ terminal.from X from
        terminal.hom_ext _ _]
      infer_instance⟩
  -- Define the open cover `V i := (I.comap f).blowupToBase ⁻¹ᵁ U i` of `X'` and show `V i.ι ≫ φ`
  -- is an open immersion for every `i`.
  let V : Fin m → X'.Opens := fun i ↦ (I.comap f).blowupToBase ⁻¹ᵁ U i
  have hVcov : ⨆ i, V i = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hUcov, Scheme.Hom.preimage_top]
  have hVopen : ∀ i, IsOpenImmersion ((V i).ι ≫ φ) := by
    intro i
    have hI_open_i : IsOpenImmersion (I.blowupMap ((U i).ι ≫ f)) := by
      have _ : IsAffine (U i).toScheme := hU i
      have _ : IsAffineHom ((U i).ι ≫ f) := IsAffineHom.of_comp ((U i).ι ≫ f) (terminal.from Y)
      have hres : IsOpenImmersion (I.blowupMap ((U i).ι ≫ f) ∣_ (I.blowupToBase ⁻¹ᵁ ⊤)) :=
        isOpenImmersion_blowupMap_prod_restrict ((U i).ι ≫ f) Ii W hWne hIi_disj i ⊤
          (by
            have htop : (Ii i).blowupToBase ⁻¹ᵁ ⊤ = ⊤ := Scheme.Hom.preimage_top _
            rw [htop]
            exact IsZariskiLocalAtTarget.restrict (hIi_open i) ⊤)
      refine IsZariskiLocalAtTarget.of_iSup_eq_top (fun _ : Unit ↦ I.blowupToBase ⁻¹ᵁ ⊤)
        (by simp) (fun _ ↦ hres)
    let ιi : (I.comap ((U i).ι ≫ f)).blowup ⟶ X' :=
      (blowupIsoOfEq (I.comap_comp (U i).ι f)).hom ≫ (I.comap f).blowupMap (U i).ι
    have hιi_range : ιi.opensRange = V i := by
      rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.IdealSheafData.opensRange_blowupMap,
        Scheme.Opens.opensRange_ι]
    have hιi_comp : ιi ≫ φ = I.blowupMap ((U i).ι ≫ f) := by
      apply I.eq_blowupMap
      simp [ιi, φ]
    let ei : (I.comap ((U i).ι ≫ f)).blowup ≅ (V i).toScheme :=
      IsOpenImmersion.isoOfRangeEq ιi (V i).ι
        (by rw [← Scheme.Hom.coe_opensRange, hιi_range, Scheme.Opens.range_ι])
    have heq : (V i).ι ≫ φ = ei.inv ≫ I.blowupMap ((U i).ι ≫ f) := by
      have hfac : ei.hom ≫ (V i).ι = ιi := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
      rw [← hιi_comp, ← hfac, Category.assoc, Iso.inv_hom_id_assoc]
    rw [heq]
    infer_instance
  -- Over `W' := I.blowupToBase ⁻¹ᵁ W`, `φ ∣_ W'` is an open immersion (hence a monomorphism).
  let W' : Y'.Opens := I.blowupToBase ⁻¹ᵁ W
  have hW'_ne : (W' : Set Y').Nonempty := by
    obtain ⟨y, hyW⟩ := hWne
    have _ : IsIso (I.blowupToBase ∣_ W) :=
      I.isIso_blowupToBase_restrict_of_disjoint_support hI_disj
    obtain ⟨z, _⟩ := (I.blowupToBase ∣_ W).surjective ⟨y, hyW⟩
    exact ⟨z.1, z.2⟩
  have hφW'_open : IsOpenImmersion (φ ∣_ W') := by
    have hdisjX : Disjoint ((f ⁻¹ᵁ W : X.Opens) : Set X) ((I.comap f).support : Set X) := by
      rw [Scheme.IdealSheafData.support_comap]
      exact Set.disjoint_left.mpr fun a ha1 ha2 ↦ Set.disjoint_left.mp hI_disj ha1 ha2
    have _ : IsIso (I.blowupToBase ∣_ W) :=
      I.isIso_blowupToBase_restrict_of_disjoint_support hI_disj
    have _ : IsIso ((I.comap f).blowupToBase ∣_ (f ⁻¹ᵁ W)) :=
      (I.comap f).isIso_blowupToBase_restrict_of_disjoint_support hdisjX
    have hpreW : φ ⁻¹ᵁ W' = (I.comap f).blowupToBase ⁻¹ᵁ (f ⁻¹ᵁ W) := by
      rw [← Scheme.Hom.comp_preimage, Scheme.IdealSheafData.blowupMap_blowupToBase,
        Scheme.Hom.comp_preimage]
    have hcomm : (φ ∣_ W') ≫ (I.blowupToBase ∣_ W) =
        (X'.isoOfEq hpreW).hom ≫
          ((I.comap f).blowupToBase ∣_ (f ⁻¹ᵁ W)) ≫ (f ∣_ W) := by
      rw [← cancel_mono W.ι]
      calc (φ ∣_ W' ≫ I.blowupToBase ∣_ W) ≫ W.ι
          = (φ ∣_ W') ≫ W'.ι ≫ I.blowupToBase := by
            rw [Category.assoc, morphismRestrict_ι]
        _ = (φ ⁻¹ᵁ W').ι ≫ φ ≫ I.blowupToBase := by
            rw [morphismRestrict_ι_assoc]
        _ = (φ ⁻¹ᵁ W').ι ≫ (I.comap f).blowupToBase ≫ f := by
            rw [Scheme.IdealSheafData.blowupMap_blowupToBase]
        _ = ((X'.isoOfEq hpreW).hom ≫ ((I.comap f).blowupToBase ∣_ (f ⁻¹ᵁ W)) ≫
              (f ∣_ W)) ≫ W.ι := by
            simp only [Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc,
              Scheme.isoOfEq_hom_ι_assoc]
    have heq : φ ∣_ W' = (X'.isoOfEq hpreW).hom ≫
        (((I.comap f).blowupToBase ∣_ (f ⁻¹ᵁ W)) ≫ (f ∣_ W)) ≫ inv (I.blowupToBase ∣_ W) := by
      rw [← Category.assoc, ← hcomm, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [heq]
    exact @IsOpenImmersion.comp _ _ _ _ _ inferInstance
      (@IsOpenImmersion.comp _ _ _ _ _
        (@IsOpenImmersion.comp _ _ _ _ _ inferInstance hWopen) inferInstance)
  -- Build local sections `si : 𝒰O.X i ⟶ X'` on `O i := ((V i).ι ≫ φ).opensRange` and glue them!
  let O : Fin m → Y'.Opens := fun i ↦ ((V i).ι ≫ φ).opensRange
  let 𝒰O := Scheme.Opens.iSupOpenCover O
  let ιO : ∀ i : 𝒰O.I₀, 𝒰O.X i ⟶ Y' := fun i ↦ 𝒰O.f i ≫ (⨆ k, O k).ι
  have hιO_open : ∀ i : 𝒰O.I₀, IsOpenImmersion (ιO i) := fun i ↦
    @IsOpenImmersion.comp _ _ _ _ _ (𝒰O.map_prop i) inferInstance
  have hιO_range : ∀ i : 𝒰O.I₀, Set.range ((V i).ι ≫ φ) = Set.range (ιO i) := fun i ↦ by
    let i0 : Fin m := i
    have h1 : ιO i = (O i0).ι := by simp [ιO, 𝒰O, Scheme.Opens.iSupOpenCover, i0]
    rw [h1]
    exact (Scheme.Opens.range_ι (O i0)).symm
  let ei : ∀ i : 𝒰O.I₀, (V i).toScheme ≅ 𝒰O.X i := fun i ↦
    @IsOpenImmersion.isoOfRangeEq _ _ _ ((V i).ι ≫ φ) (ιO i) (hVopen i) (hιO_open i)
      (hιO_range i)
  have hei_fac : ∀ i : 𝒰O.I₀, (ei i).hom ≫ ιO i = (V i).ι ≫ φ := fun i ↦
    @IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _ ((V i).ι ≫ φ) (ιO i) (hVopen i) (hιO_open i)
      (hιO_range i)
  let si : ∀ i : 𝒰O.I₀, 𝒰O.X i ⟶ X' := fun i ↦ (ei i).inv ≫ (V i).ι
  have hsi_comp : ∀ i : 𝒰O.I₀, si i ≫ φ = ιO i := fun i ↦ by
    dsimp only [si]
    rw [Category.assoc, ← hei_fac i, Iso.inv_hom_id_assoc]
  have hglue : ∀ i j : 𝒰O.I₀,
      pullback.fst (𝒰O.f i) (𝒰O.f j) ≫ si i =
        pullback.snd (𝒰O.f i) (𝒰O.f j) ≫ si j := by
    intro i j
    let fi := 𝒰O.f i
    let fj := 𝒰O.f j
    have hfi : IsOpenImmersion fi := 𝒰O.map_prop i
    have hfj : IsOpenImmersion fj := 𝒰O.map_prop j
    let P := pullback fi fj
    let pY : P ⟶ Y' := pullback.fst fi fj ≫ ιO i
    have hpY_eq : pY = pullback.snd fi fj ≫ ιO j := by
      dsimp only [pY, ιO]
      exact pullback.condition_assoc _
    by_cases hPne : Nonempty P
    · have _ : IsOpenImmersion (pullback.fst fi fj) :=
        MorphismProperty.pullback_fst fi fj hfj
      have _ : IsOpenImmersion (ιO i) := hιO_open i
      have _ : IsOpenImmersion pY := IsOpenImmersion.comp (pullback.fst fi fj) (ιO i)
      have hP_int : IsIntegral P := by
        have hrange_ne : (pY.opensRange : Set Y').Nonempty := by
          obtain ⟨p⟩ := hPne
          exact ⟨pY p, ⟨p, rfl⟩⟩
        have _ := isIntegral_opens_of_nonempty _ hrange_ne
        let eP := IsOpenImmersion.isoOfRangeEq pY pY.opensRange.ι (by simp)
        exact isIntegral_of_isSchemeTheoreticallyDominant eP.inv
      let PW : P.Opens := pY ⁻¹ᵁ W'
      have hPW_ne : (PW : Set P).Nonempty := by
        have hrange_ne : (pY.opensRange : Set Y').Nonempty := by
          obtain ⟨p⟩ := hPne
          exact ⟨pY p, ⟨p, rfl⟩⟩
        obtain ⟨y, -, ⟨p, rfl⟩, hyW'⟩ := PreirreducibleSpace.isPreirreducible_univ (X := Y')
          pY.opensRange W' pY.opensRange.isOpen W'.isOpen (by simpa using hrange_ne)
          (by simpa using hW'_ne)
        exact ⟨p, hyW'⟩
      have _ : IsSchemeTheoreticallyDominant PW.ι := by
        have hdense : DenseRange PW.ι := by
          change Dense (Set.range PW.ι)
          rw [Scheme.Opens.range_ι]
          exact dense_of_isOpen_nonempty PW.isOpen hPW_ne
        have _ : IsDominant PW.ι := ⟨hdense⟩
        exact IsSchemeTheoreticallyDominant.of_isDominant PW.ι
      refine TauCeti.ext_of_isSchemeTheoreticallyDominant PW.ι (terminal.from X') (by simp) ?_
      have hrange_i : Set.range (PW.ι ≫ pullback.fst fi fj ≫ si i) ⊆
          Set.range (φ ⁻¹ᵁ W').ι := by
        rintro _ ⟨x, rfl⟩
        rw [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.Hom.mem_preimage,
          ← Scheme.Hom.comp_apply, Category.assoc, Category.assoc, hsi_comp i]
        exact x.2
      have hrange_j : Set.range (PW.ι ≫ pullback.snd fi fj ≫ si j) ⊆
          Set.range (φ ⁻¹ᵁ W').ι := by
        rintro _ ⟨x, rfl⟩
        rw [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.Hom.mem_preimage,
          ← Scheme.Hom.comp_apply, Category.assoc, Category.assoc, hsi_comp j, ← hpY_eq]
        exact x.2
      rw [← IsOpenImmersion.lift_fac (φ ⁻¹ᵁ W').ι _ hrange_i,
        ← IsOpenImmersion.lift_fac (φ ⁻¹ᵁ W').ι _ hrange_j]
      congr 1
      have _ := hφW'_open
      rw [← cancel_mono (φ ∣_ W'), ← cancel_mono W'.ι]
      simp only [Category.assoc, morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc]
      rw [hsi_comp i, hsi_comp j, ← hpY_eq]
    · rw [not_nonempty_iff] at hPne
      exact Scheme.hom_ext_of_forall _ _ fun p ↦ (IsEmpty.false p).elim
  let s : (⨆ k, O k).toScheme ⟶ X' := 𝒰O.glueMorphisms si hglue
  have hs_comp : s ≫ φ = (⨆ k, O k).ι := by
    refine 𝒰O.hom_ext _ _ fun i ↦ ?_
    rw [← Category.assoc, 𝒰O.ι_glueMorphisms, hsi_comp i]
  have hφ_range : Set.range φ ⊆ Set.range (⨆ k, O k).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hx : x ∈ ⨆ i, V i := hVcov ▸ Opens.mem_top x
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hx
    exact Opens.mem_iSup.mpr ⟨i, ⟨⟨x, hxi⟩, rfl⟩⟩
  let φ' : X' ⟶ (⨆ k, O k).toScheme := IsOpenImmersion.lift (⨆ k, O k).ι φ hφ_range
  have hφ'_comp : φ' ≫ (⨆ k, O k).ι = φ := IsOpenImmersion.lift_fac (⨆ k, O k).ι φ hφ_range
  have hsφ' : s ≫ φ' = 𝟙 (⨆ k, O k).toScheme := by
    rw [← cancel_mono (⨆ k, O k).ι, Category.assoc, hφ'_comp, hs_comp, Category.id_comp]
  have hφ's : φ' ≫ s = 𝟙 X' := by
    refine Scheme.hom_ext_of_forall _ _ fun x ↦ ?_
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (hVcov ▸ Opens.mem_top x)
    let i' : 𝒰O.I₀ := i
    refine ⟨V i, hxi, ?_⟩
    have hVφ' : (V i).ι ≫ φ' = (ei i').hom ≫ 𝒰O.f i' := by
      rw [← cancel_mono (⨆ k, O k).ι, Category.assoc, hφ'_comp, Category.assoc]
      exact (hei_fac i').symm
    rw [Category.comp_id, ← Category.assoc, hVφ', Category.assoc, 𝒰O.ι_glueMorphisms]
    simp [si, i']
  have _ : IsIso φ' := ⟨s, hφ's, hsφ'⟩
  change IsOpenImmersion φ
  rw [← hφ'_comp]
  infer_instance

end GlobalMain

end AlgebraicGeometry.NonarchimedeanMongeAmpere
