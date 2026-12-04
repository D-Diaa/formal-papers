module

public import PaperLib.AlgebraicGeometry.HilbertScheme.AffineScheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Over

import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.EquationalCriterion
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank

/-!
# Representability of the Hilbert Functor of `n` Points: General API, Gluing, and Affine Case

Foundational representability framework for the Hilbert functor of `n` points `Hilb^n_{X/S}`,
general gluing of compatible ideal sheaf data across arbitrary open covers, and representability
in the affine case `Spec S ⟶ Spec R`.

## Main declarations

- General API: `IsFiniteFlatLengthN`, `isPullback_overPullback_hilb`, `overPullback_map_left_fst`,
  `IsFiniteFlatLengthN.comap`, `isFiniteFlatLengthN_ker_iff`, `HilbPointsRep`,
  `HilbPointsRep.classify`, `HilbPointsRep.comap_classify`, `HilbPointsRep.classify_unique`,
  `HilbPointsRep.hom_ext`, `HilbPointsRep.isoOfRep`, `HilbPointsRep.ofIsoOver`,
  `HilbPointsRep.ofIsoOverIso`, `HilbPointsRep.baseChange`, `HilbPointsRep.baseChangeIso`.
- Rank-`0` representability: `hilbPointsRepZero`, `hilbPointsRepZero_scheme`,
  `hilbPointsRepZeroIso`.
- Ideal sheaf gluing: `glueIdealSheaf`, `comap_glueIdealSheaf`,
  `ideal_eq_of_openCover_pullback_over`.
- Affine representability: `hilbPointsRepAffine`, `hilbPointsRepAffine_scheme`,
  `hilbPointsRepAffineIso`, `comap_hilbPointsRepAffine_univIdeal_iso`.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct Scheme.IdealSheafData

namespace TauCeti.AlgebraicGeometry

/-! ### 1. Finite flat length-`n` subschemes and representability structure -/

section Core

/-- A closed subscheme cut out by `I` on `T ×_S X` is finite, flat, locally of finite presentation,
and of constant fiber rank `n` over `T`. -/
@[expose]
def IsFiniteFlatLengthN {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ)
    {T : Over S} (I : (pullback T.hom f).IdealSheafData) : Prop :=
  let p := I.subschemeι ≫ pullback.fst T.hom f
  IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ ∀ t : T.left, p.finrank t = n

/-- The canonical pullback square for `(Over.pullback f).map φ`. -/
theorem isPullback_overPullback_hilb {X S : Scheme.{u}} (f : X ⟶ S) {T' T : Over S} (φ : T' ⟶ T) :
    IsPullback ((Over.pullback f).map φ).left (pullback.fst T'.hom f)
      (pullback.fst T.hom f) φ.left := by
  have h1 : IsPullback (pullback.fst T'.hom f) (pullback.snd T'.hom f) T'.hom f :=
    IsPullback.of_hasPullback T'.hom f
  have h2 : IsPullback (pullback.fst T.hom f) (pullback.snd T.hom f) T.hom f :=
    IsPullback.of_hasPullback T.hom f
  refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) h2.flip
  simpa only [Over.pullback_map_left, pullback.lift_snd, Category.comp_id, Over.w φ] using h1.flip

/-- The base-change map `((Over.pullback f).map φ).left` commutes with the first pullback
projection `pullback.fst`. -/
@[reassoc]
theorem overPullback_map_left_fst {X S : Scheme.{u}} (f : X ⟶ S) {T' T : Over S} (φ : T' ⟶ T) :
    ((Over.pullback f).map φ).left ≫ pullback.fst T.hom f = pullback.fst T'.hom f ≫ φ.left :=
  pullback.lift_fst _ _ _

private lemma overPullback_map_left_snd {X S : Scheme.{u}} (f : X ⟶ S) {T' T : Over S}
    (φ : T' ⟶ T) :
    ((Over.pullback f).map φ).left ≫ pullback.snd T.hom f = pullback.snd T'.hom f := by
  simp only [Over.pullback_map_left, pullback.lift_snd]

/-- Pulling back a finite flat length-`n` subscheme along `φ : T' ⟶ T`. -/
theorem IsFiniteFlatLengthN.comap {X S : Scheme.{u}} {f : X ⟶ S} {n : ℕ}
    {T' T : Over S} (φ : T' ⟶ T) {I : (pullback T.hom f).IdealSheafData}
    (hI : IsFiniteFlatLengthN f n I) :
    IsFiniteFlatLengthN f n (I.comap ((Over.pullback f).map φ).left) := by
  let g := ((Over.pullback f).map φ).left
  have hpb_comap : IsPullback ((I.comapIso g).hom ≫ pullback.snd g I.subschemeι)
      (I.comap g).subschemeι I.subschemeι g := by
    have h0 : IsPullback (I.comapIso g).hom (I.comap g).subschemeι
        (pullback.fst g I.subschemeι) (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp⟩
    simpa only [Category.id_comp] using
      h0.paste_horiz (IsPullback.of_hasPullback g I.subschemeι).flip
  have hpb := hpb_comap.paste_vert (isPullback_overPullback_hilb f φ)
  have : IsFinite (I.subschemeι ≫ pullback.fst T.hom f) := hI.1
  have : Flat (I.subschemeι ≫ pullback.fst T.hom f) := hI.2.1
  have : LocallyOfFinitePresentation (I.subschemeι ≫ pullback.fst T.hom f) := hI.2.2.1
  refine ⟨MorphismProperty.of_isPullback hpb inferInstance,
    MorphismProperty.of_isPullback hpb inferInstance,
    MorphismProperty.of_isPullback hpb inferInstance, fun t' ↦ ?_⟩
  rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb t']
  exact hI.2.2.2 (φ.left t')

/-- `IsFiniteFlatLengthN` for the kernel of a closed immersion `i : Z ⟶ T ×_S X`. -/
theorem isFiniteFlatLengthN_ker_iff {X S Z : Scheme.{u}} {f : X ⟶ S} {n : ℕ}
    {T : Over S} (i : Z ⟶ pullback T.hom f) [IsClosedImmersion i] :
    IsFiniteFlatLengthN f n i.ker ↔
      IsFinite (i ≫ pullback.fst T.hom f) ∧
        Flat (i ≫ pullback.fst T.hom f) ∧
        LocallyOfFinitePresentation (i ≫ pullback.fst T.hom f) ∧
        ∀ t : T.left, (i ≫ pullback.fst T.hom f).finrank t = n := by
  let e : Z ≅ i.ker.subscheme := asIso i.toImage
  have he : e.hom ≫ i.ker.subschemeι = i := i.toImage_imageι
  have hpb : IsPullback e.hom (i ≫ pullback.fst T.hom f)
      (i.ker.subschemeι ≫ pullback.fst T.hom f) (𝟙 T.left) :=
    IsPullback.of_horiz_isIso ⟨by simp [reassoc_of% he]⟩
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨MorphismProperty.of_isPullback hpb h1, MorphismProperty.of_isPullback hpb h2,
      MorphismProperty.of_isPullback hpb h3, fun t ↦ ?_⟩
    rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb t]
    exact h4 t
  · rintro ⟨h1, h2, h3, h4⟩
    have hpb' : IsPullback e.inv (i.ker.subschemeι ≫ pullback.fst T.hom f)
        (i ≫ pullback.fst T.hom f) (𝟙 T.left) :=
      IsPullback.of_horiz_isIso ⟨by rw [← reassoc_of% he, Iso.inv_hom_id_assoc, Category.comp_id]⟩
    refine ⟨MorphismProperty.of_isPullback hpb' h1, MorphismProperty.of_isPullback hpb' h2,
      MorphismProperty.of_isPullback hpb' h3, fun t ↦ ?_⟩
    rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb' t]
    exact h4 t

/-- A representing scheme for the Hilbert functor of `n` points of `f : X ⟶ S`. -/
structure HilbPointsRep {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ) where
  /-- The representing scheme `Hilb^n_{X/S}`. -/
  scheme : Scheme.{u}
  /-- The structure morphism `Hilb^n_{X/S} ⟶ S`. -/
  toBase : scheme ⟶ S
  /-- The universal ideal sheaf on `Hilb^n_{X/S} ×_S X`. -/
  univIdeal : (pullback toBase f).IdealSheafData
  /-- The universal subscheme is finite, flat, locally of finite presentation, of length `n`. -/
  univ_valid : IsFiniteFlatLengthN (T := Over.mk toBase) f n univIdeal
  /-- Universal property: every finite flat length-`n` subscheme over `T` is pulled back along a
  unique `S`-morphism `T ⟶ Hilb^n_{X/S}`. -/
  existsUnique : ∀ (T : Over S) (I : (pullback T.hom f).IdealSheafData),
    IsFiniteFlatLengthN f n I →
    ∃! φ : T ⟶ Over.mk toBase, univIdeal.comap ((Over.pullback f).map φ).left = I

namespace HilbPointsRep

variable {X S : Scheme.{u}} {f : X ⟶ S} {n : ℕ}

/-- The classifying morphism `T ⟶ Over.mk R.toBase` associated to a family `I`. -/
noncomputable def classify (R : HilbPointsRep f n) {T : Over S}
    (I : (pullback T.hom f).IdealSheafData) (hI : IsFiniteFlatLengthN f n I) :
    T ⟶ Over.mk R.toBase :=
  (R.existsUnique T I hI).choose

/-- Pulling back `R.univIdeal` along the classifying morphism `R.classify I hI` recovers `I`. -/
theorem comap_classify (R : HilbPointsRep f n) {T : Over S}
    (I : (pullback T.hom f).IdealSheafData) (hI : IsFiniteFlatLengthN f n I) :
    R.univIdeal.comap ((Over.pullback f).map (R.classify I hI)).left = I :=
  (R.existsUnique T I hI).choose_spec.1

/-- Any `S`-morphism `φ : T ⟶ Over.mk R.toBase` pulling back `R.univIdeal` to `I` equals
`R.classify I hI`. -/
theorem classify_unique (R : HilbPointsRep f n) {T : Over S}
    {I : (pullback T.hom f).IdealSheafData} (hI : IsFiniteFlatLengthN f n I)
    {φ : T ⟶ Over.mk R.toBase}
    (hφ : R.univIdeal.comap ((Over.pullback f).map φ).left = I) :
    φ = R.classify I hI :=
  (R.existsUnique T I hI).choose_spec.2 φ hφ

/-- Two `S`-morphisms `φ, ψ : T ⟶ Over.mk R.toBase` coincide if they pull back `R.univIdeal` to
the same ideal sheaf. -/
theorem hom_ext (R : HilbPointsRep f n) {T : Over S} {φ ψ : T ⟶ Over.mk R.toBase}
    (h : R.univIdeal.comap ((Over.pullback f).map φ).left =
      R.univIdeal.comap ((Over.pullback f).map ψ).left) : φ = ψ := by
  have hI : IsFiniteFlatLengthN f n (R.univIdeal.comap ((Over.pullback f).map ψ).left) :=
    R.univ_valid.comap ψ
  exact (R.classify_unique hI h).trans (R.classify_unique hI rfl).symm

/-- Two representing schemes for the same Hilbert functor are canonically isomorphic over `S`. -/
noncomputable def isoOfRep (R₁ R₂ : HilbPointsRep f n) :
    Over.mk R₁.toBase ≅ Over.mk R₂.toBase where
  hom := R₂.classify (T := Over.mk R₁.toBase) R₁.univIdeal R₁.univ_valid
  inv := R₁.classify (T := Over.mk R₂.toBase) R₂.univIdeal R₂.univ_valid
  hom_inv_id := R₁.hom_ext <| by
    have hg : ((Over.pullback f).map
        (R₂.classify (T := Over.mk R₁.toBase) R₁.univIdeal R₁.univ_valid ≫
          R₁.classify (T := Over.mk R₂.toBase) R₂.univIdeal R₂.univ_valid)).left =
        ((Over.pullback f).map
          (R₂.classify (T := Over.mk R₁.toBase) R₁.univIdeal R₁.univ_valid)).left ≫
          ((Over.pullback f).map
            (R₁.classify (T := Over.mk R₂.toBase) R₂.univIdeal R₂.univ_valid)).left := by
      rw [CategoryTheory.Functor.map_comp]; rfl
    have hid : ((Over.pullback f).map (𝟙 (Over.mk R₁.toBase))).left = 𝟙 _ := by
      rw [CategoryTheory.Functor.map_id]; rfl
    rw [hg, comap_comp, R₁.comap_classify, R₂.comap_classify, hid, comap_id]
  inv_hom_id := R₂.hom_ext <| by
    have hg : ((Over.pullback f).map
        (R₁.classify (T := Over.mk R₂.toBase) R₂.univIdeal R₂.univ_valid ≫
          R₂.classify (T := Over.mk R₁.toBase) R₁.univIdeal R₁.univ_valid)).left =
        ((Over.pullback f).map
          (R₁.classify (T := Over.mk R₂.toBase) R₂.univIdeal R₂.univ_valid)).left ≫
          ((Over.pullback f).map
            (R₂.classify (T := Over.mk R₁.toBase) R₁.univIdeal R₁.univ_valid)).left := by
      rw [CategoryTheory.Functor.map_comp]; rfl
    have hid : ((Over.pullback f).map (𝟙 (Over.mk R₂.toBase))).left = 𝟙 _ := by
      rw [CategoryTheory.Functor.map_id]; rfl
    rw [hg, comap_comp, R₂.comap_classify, R₁.comap_classify, hid, comap_id]

/-- Transport a `HilbPointsRep` across an `S`-isomorphism `e : X ≅ Y`. -/
noncomputable def ofIsoOver {Y : Scheme.{u}} {g : Y ⟶ S} (e : X ≅ Y) (he : e.hom ≫ g = f)
    (R : HilbPointsRep f n) : HilbPointsRep g n := by
  let pIso (T : Over S) : pullback T.hom f ≅ pullback T.hom g :=
    pullback.congrHom rfl he.symm ≪≫
      asIso (pullback.map T.hom (e.hom ≫ g) T.hom g (𝟙 T.left) e.hom (𝟙 S)
        (by simp) (by simp))
  have hpIso_fst : ∀ (T : Over S), (pIso T).hom ≫ pullback.fst T.hom g = pullback.fst T.hom f :=
    fun T ↦ by simp [pIso]
  have hpIso_inv_fst : ∀ (T : Over S),
      (pIso T).inv ≫ pullback.fst T.hom f = pullback.fst T.hom g := fun T ↦ by
    rw [← hpIso_fst T, Iso.inv_hom_id_assoc]
  have hpIso_nat : ∀ {T' T : Over S} (φ : T' ⟶ T),
      ((Over.pullback f).map φ).left ≫ (pIso T).hom =
        (pIso T').hom ≫ ((Over.pullback g).map φ).left := fun φ ↦ by
    refine pullback.hom_ext ?_ ?_ <;> simp [pIso]
  have hvalid_fwd : ∀ {T : Over S} (I : (pullback T.hom f).IdealSheafData),
      IsFiniteFlatLengthN f n I → IsFiniteFlatLengthN g n (I.comap (pIso T).inv) := by
    intro T I hI
    have hpb : IsPullback ((I.comapIso (pIso T).inv).hom ≫ pullback.snd _ _)
        ((I.comap (pIso T).inv).subschemeι ≫ pullback.fst T.hom g)
        (I.subschemeι ≫ pullback.fst T.hom f) (𝟙 T.left) := by
      have h0 : IsPullback (I.comapIso (pIso T).inv).hom (I.comap (pIso T).inv).subschemeι
          (pullback.fst (pIso T).inv I.subschemeι) (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp⟩
      have h1 : IsPullback ((I.comapIso (pIso T).inv).hom ≫ pullback.snd _ _)
          (I.comap (pIso T).inv).subschemeι I.subschemeι (pIso T).inv := by
        simpa only [Category.id_comp] using
          h0.paste_horiz (IsPullback.of_hasPullback (pIso T).inv I.subschemeι).flip
      have h2 : IsPullback (pIso T).inv (pullback.fst T.hom g) (pullback.fst T.hom f) (𝟙 T.left) :=
        IsPullback.of_horiz_isIso ⟨by simp [hpIso_inv_fst T]⟩
      exact h1.paste_vert h2
    have : IsFinite (I.subschemeι ≫ pullback.fst T.hom f) := hI.1
    have : Flat (I.subschemeι ≫ pullback.fst T.hom f) := hI.2.1
    have : LocallyOfFinitePresentation (I.subschemeι ≫ pullback.fst T.hom f) := hI.2.2.1
    refine ⟨MorphismProperty.of_isPullback hpb inferInstance,
      MorphismProperty.of_isPullback hpb inferInstance,
      MorphismProperty.of_isPullback hpb inferInstance, fun t ↦ ?_⟩
    rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb t]
    exact hI.2.2.2 t
  have hvalid_bwd : ∀ {T : Over S} (J : (pullback T.hom g).IdealSheafData),
      IsFiniteFlatLengthN g n J → IsFiniteFlatLengthN f n (J.comap (pIso T).hom) := by
    intro T J hJ
    have hpb : IsPullback ((J.comapIso (pIso T).hom).hom ≫ pullback.snd _ _)
        ((J.comap (pIso T).hom).subschemeι ≫ pullback.fst T.hom f)
        (J.subschemeι ≫ pullback.fst T.hom g) (𝟙 T.left) := by
      have h0 : IsPullback (J.comapIso (pIso T).hom).hom (J.comap (pIso T).hom).subschemeι
          (pullback.fst (pIso T).hom J.subschemeι) (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp⟩
      have h1 : IsPullback ((J.comapIso (pIso T).hom).hom ≫ pullback.snd _ _)
          (J.comap (pIso T).hom).subschemeι J.subschemeι (pIso T).hom := by
        simpa only [Category.id_comp] using
          h0.paste_horiz (IsPullback.of_hasPullback (pIso T).hom J.subschemeι).flip
      have h2 : IsPullback (pIso T).hom (pullback.fst T.hom f) (pullback.fst T.hom g) (𝟙 T.left) :=
        IsPullback.of_horiz_isIso ⟨by simp [hpIso_fst T]⟩
      exact h1.paste_vert h2
    have : IsFinite (J.subschemeι ≫ pullback.fst T.hom g) := hJ.1
    have : Flat (J.subschemeι ≫ pullback.fst T.hom g) := hJ.2.1
    have : LocallyOfFinitePresentation (J.subschemeι ≫ pullback.fst T.hom g) := hJ.2.2.1
    refine ⟨MorphismProperty.of_isPullback hpb inferInstance,
      MorphismProperty.of_isPullback hpb inferInstance,
      MorphismProperty.of_isPullback hpb inferInstance, fun t ↦ ?_⟩
    rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb t]
    exact hJ.2.2.2 t
  exact
    { scheme := R.scheme
      toBase := R.toBase
      univIdeal := R.univIdeal.comap (pIso (Over.mk R.toBase)).inv
      univ_valid := hvalid_fwd (T := Over.mk R.toBase) R.univIdeal R.univ_valid
      existsUnique := fun T J hJ ↦ by
        obtain ⟨φ, hφ, huniq⟩ := R.existsUnique T (J.comap (pIso T).hom) (hvalid_bwd J hJ)
        refine ⟨φ, ?_, fun ψ hψ ↦ huniq ψ ?_⟩
        · dsimp only
          have hnat : ((Over.pullback g).map φ).left ≫ (pIso (Over.mk R.toBase)).inv =
              (pIso T).inv ≫ ((Over.pullback f).map φ).left := by
            rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
            exact (hpIso_nat φ).symm
          rw [← comap_comp, hnat, comap_comp, hφ, ← comap_comp, Iso.inv_hom_id, comap_id]
        · dsimp only at hψ
          rw [← hψ, ← comap_comp, ← comap_comp, ← hpIso_nat ψ, Category.assoc, Iso.hom_inv_id,
            Category.comp_id] }

/-- Base change of a representing Hilbert scheme along `b : S' ⟶ S`. -/
noncomputable def baseChange {S' : Scheme.{u}} (R : HilbPointsRep f n) (b : S' ⟶ S) :
    HilbPointsRep (pullback.snd f b) n := by
  let H' : Scheme.{u} := pullback R.toBase b
  let π' : H' ⟶ S' := pullback.snd R.toBase b
  let pBase (T : Over S') :
      pullback T.hom (pullback.snd f b) ≅ pullback (T.hom ≫ b) f :=
    pullbackSymmetry T.hom (pullback.snd f b) ≪≫
      pullbackLeftPullbackSndIso f b T.hom ≪≫
      pullbackSymmetry f (T.hom ≫ b)
  have hpBase_fst : ∀ (T : Over S'),
      (pBase T).hom ≫ pullback.fst (T.hom ≫ b) f = pullback.fst T.hom (pullback.snd f b) :=
    fun T ↦ by simp [pBase]
  have hpBase_inv_fst : ∀ (T : Over S'),
      (pBase T).inv ≫ pullback.fst T.hom (pullback.snd f b) = pullback.fst (T.hom ≫ b) f :=
    fun T ↦ by rw [← hpBase_fst T, Iso.inv_hom_id_assoc]
  have hpBase_nat : ∀ {T₁ T₂ : Over S'} (φ : T₁ ⟶ T₂),
      ((Over.pullback (pullback.snd f b)).map φ).left ≫ (pBase T₂).hom =
        (pBase T₁).hom ≫ ((Over.pullback f).map (Over.homMk φ.left (by simp [Over.w_assoc φ]) :
          Over.mk (T₁.hom ≫ b) ⟶ Over.mk (T₂.hom ≫ b))).left := fun φ ↦ by
    refine pullback.hom_ext ?_ ?_ <;> simp [pBase]
  have hvalid_fwd : ∀ {T : Over S'} (I : (pullback (T.hom ≫ b) f).IdealSheafData),
      IsFiniteFlatLengthN (T := Over.mk (T.hom ≫ b)) f n I →
      IsFiniteFlatLengthN (pullback.snd f b) n (I.comap (pBase T).hom) :=
    fun {T} I hI ↦ by
      have hpb : IsPullback ((I.comapIso (pBase T).hom).hom ≫ pullback.snd _ _)
          ((I.comap (pBase T).hom).subschemeι ≫ pullback.fst T.hom (pullback.snd f b))
          (I.subschemeι ≫ pullback.fst (T.hom ≫ b) f) (𝟙 T.left) := by
        have h0 : IsPullback (I.comapIso (pBase T).hom).hom (I.comap (pBase T).hom).subschemeι
            (pullback.fst (pBase T).hom I.subschemeι) (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp⟩
        have h1 : IsPullback ((I.comapIso (pBase T).hom).hom ≫ pullback.snd _ _)
            (I.comap (pBase T).hom).subschemeι I.subschemeι (pBase T).hom := by
          simpa only [Category.id_comp] using
            h0.paste_horiz (IsPullback.of_hasPullback (pBase T).hom I.subschemeι).flip
        have h2 : IsPullback (pBase T).hom (pullback.fst T.hom (pullback.snd f b))
            (pullback.fst (T.hom ≫ b) f) (𝟙 T.left) :=
          IsPullback.of_horiz_isIso ⟨by simp [hpBase_fst T]⟩
        exact h1.paste_vert h2
      have : IsFinite (I.subschemeι ≫ pullback.fst (T.hom ≫ b) f) := hI.1
      have : Flat (I.subschemeι ≫ pullback.fst (T.hom ≫ b) f) := hI.2.1
      have : LocallyOfFinitePresentation (I.subschemeι ≫ pullback.fst (T.hom ≫ b) f) := hI.2.2.1
      refine ⟨MorphismProperty.of_isPullback hpb inferInstance,
        MorphismProperty.of_isPullback hpb inferInstance,
        MorphismProperty.of_isPullback hpb inferInstance, fun t ↦ ?_⟩
      rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb t]
      exact hI.2.2.2 t
  have hvalid_bwd : ∀ {T : Over S'} (J : (pullback T.hom (pullback.snd f b)).IdealSheafData),
      IsFiniteFlatLengthN (pullback.snd f b) n J →
      IsFiniteFlatLengthN (T := Over.mk (T.hom ≫ b)) f n (J.comap (pBase T).inv) :=
    fun {T} J hJ ↦ by
      have hpb : IsPullback ((J.comapIso (pBase T).inv).hom ≫ pullback.snd _ _)
          ((J.comap (pBase T).inv).subschemeι ≫ pullback.fst (T.hom ≫ b) f)
          (J.subschemeι ≫ pullback.fst T.hom (pullback.snd f b)) (𝟙 T.left) := by
        have h0 : IsPullback (J.comapIso (pBase T).inv).hom (J.comap (pBase T).inv).subschemeι
            (pullback.fst (pBase T).inv J.subschemeι) (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp⟩
        have h1 : IsPullback ((J.comapIso (pBase T).inv).hom ≫ pullback.snd _ _)
            (J.comap (pBase T).inv).subschemeι J.subschemeι (pBase T).inv := by
          simpa only [Category.id_comp] using
            h0.paste_horiz (IsPullback.of_hasPullback (pBase T).inv J.subschemeι).flip
        have h2 : IsPullback (pBase T).inv (pullback.fst (T.hom ≫ b) f)
            (pullback.fst T.hom (pullback.snd f b)) (𝟙 T.left) :=
          IsPullback.of_horiz_isIso ⟨by simp [hpBase_inv_fst T]⟩
        exact h1.paste_vert h2
      have : IsFinite (J.subschemeι ≫ pullback.fst T.hom (pullback.snd f b)) := hJ.1
      have : Flat (J.subschemeι ≫ pullback.fst T.hom (pullback.snd f b)) := hJ.2.1
      have : LocallyOfFinitePresentation (J.subschemeι ≫ pullback.fst T.hom (pullback.snd f b)) :=
        hJ.2.2.1
      refine ⟨MorphismProperty.of_isPullback hpb inferInstance,
        MorphismProperty.of_isPullback hpb inferInstance,
        MorphismProperty.of_isPullback hpb inferInstance, fun t ↦ ?_⟩
      dsimp only [Over.mk_hom]
      rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb t]
      exact hJ.2.2.2 t
  let qBase : Over.mk (π' ≫ b) ⟶ Over.mk R.toBase :=
    Over.homMk (pullback.fst R.toBase b) pullback.condition
  let I_univ' : (pullback π' (pullback.snd f b)).IdealSheafData :=
    (R.univIdeal.comap ((Over.pullback f).map qBase).left).comap (pBase (Over.mk π')).hom
  exact
    { scheme := H'
      toBase := π'
      univIdeal := I_univ'
      univ_valid := hvalid_fwd (T := Over.mk π') _ (R.univ_valid.comap qBase)
      existsUnique := fun T J hJ ↦ by
        obtain ⟨φ₀, hφ₀, huniq⟩ :=
          R.existsUnique (Over.mk (T.hom ≫ b)) (J.comap (pBase T).inv) (hvalid_bwd J hJ)
        let φ : T ⟶ Over.mk π' :=
          Over.homMk (pullback.lift φ₀.left T.hom (Over.w φ₀)) (pullback.lift_snd _ _ _)
        have hcomp_q : ∀ (ψ : T ⟶ Over.mk π'),
            ((Over.pullback f).map (Over.homMk ψ.left
                (by
                  have hψw : ψ.left ≫ π' = T.hom := Over.w ψ
                  dsimp only [Over.mk_hom]; rw [← Category.assoc, hψw]) :
                Over.mk (T.hom ≫ b) ⟶ Over.mk (π' ≫ b))).left ≫
              ((Over.pullback f).map qBase).left =
              ((Over.pullback f).map (Over.homMk (ψ.left ≫ pullback.fst R.toBase b)
                (by
                  have hψw : ψ.left ≫ pullback.snd R.toBase b = T.hom := Over.w ψ
                  dsimp only [Over.mk_hom]
                  rw [Category.assoc, pullback.condition, ← Category.assoc, hψw]) :
                Over.mk (T.hom ≫ b) ⟶ Over.mk R.toBase)).left := fun ψ ↦ by
          refine pullback.hom_ext ?_ ?_ <;> simp [qBase]
        refine ⟨φ, ?_, fun ψ hψ ↦ ?_⟩
        · dsimp only [I_univ']
          rw [← comap_comp, hpBase_nat φ, ← comap_comp, Category.assoc, hcomp_q φ]
          have hφ_eq : (Over.homMk (φ.left ≫ pullback.fst R.toBase b)
              (by
                have hφw : φ.left ≫ pullback.snd R.toBase b = T.hom := Over.w φ
                dsimp only [Over.mk_hom]
                rw [Category.assoc, pullback.condition, ← Category.assoc, hφw]) :
              Over.mk (T.hom ≫ b) ⟶ Over.mk R.toBase) = φ₀ := by
            ext1; exact pullback.lift_fst _ _ _
          rw [hφ_eq, comap_comp, hφ₀, ← comap_comp, Iso.hom_inv_id, comap_id]
        · let ψ₀ : Over.mk (T.hom ≫ b) ⟶ Over.mk R.toBase :=
            Over.homMk (ψ.left ≫ pullback.fst R.toBase b)
              (by
                have hψw : ψ.left ≫ pullback.snd R.toBase b = T.hom := Over.w ψ
                dsimp only [Over.mk_hom]
                rw [Category.assoc, pullback.condition, ← Category.assoc, hψw])
          have hψ₀ : R.univIdeal.comap ((Over.pullback f).map ψ₀).left = J.comap (pBase T).inv := by
            have h1 : I_univ'.comap ((Over.pullback (pullback.snd f b)).map ψ).left =
                (R.univIdeal.comap ((Over.pullback f).map ψ₀).left).comap (pBase T).hom := by
              dsimp only [I_univ']
              rw [← comap_comp, hpBase_nat ψ, ← comap_comp, Category.assoc, hcomp_q ψ, comap_comp]
            dsimp only at hψ
            rw [h1] at hψ
            have h2 := congrArg (fun K ↦ K.comap (pBase T).inv) hψ
            simpa only [← comap_comp, Iso.inv_hom_id_assoc] using h2
          have hψ_fst : ψ.left ≫ pullback.fst R.toBase b = φ₀.left :=
            congrArg CommaMorphism.left (huniq ψ₀ hψ₀)
          ext1
          refine pullback.hom_ext ?_ ?_
          · rw [hψ_fst]; exact (pullback.lift_fst _ _ _).symm
          · have hψw : ψ.left ≫ pullback.snd R.toBase b = T.hom := Over.w ψ
            have hφw : φ.left ≫ pullback.snd R.toBase b = T.hom := Over.w φ
            exact hψw.trans hφw.symm }

/-- Canonical `Over S` isomorphism identifying `(R.ofIsoOver e he).toBase` with `R.toBase`. -/
noncomputable def ofIsoOverIso {Y : Scheme.{u}} {g : Y ⟶ S} (e : X ≅ Y) (he : e.hom ≫ g = f)
    (R : HilbPointsRep f n) : Over.mk (R.ofIsoOver e he).toBase ≅ Over.mk R.toBase := by
  dsimp only [ofIsoOver]
  exact Iso.refl _

/-- Canonical `Over S'` isomorphism identifying `(R.baseChange b).toBase` with
`pullback.snd R.toBase b`. -/
noncomputable def baseChangeIso {S' : Scheme.{u}} (R : HilbPointsRep f n) (b : S' ⟶ S) :
    Over.mk (R.baseChange b).toBase ≅ Over.mk (pullback.snd R.toBase b) := by
  dsimp only [baseChange]
  exact Iso.refl _

end HilbPointsRep

/-! ### 2. Rank `n = 0` representability -/

/-- Any morphism from an empty scheme is finite, flat, locally of finite presentation, with rank
identically `0`. -/
private lemma isFinite_flat_lfp_finrank_zero_of_isEmpty {Z T : Scheme.{u}} (p : Z ⟶ T)
    [IsEmpty Z] :
    IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ ∀ t : T, p.finrank t = 0 := by
  have : IsClosedImmersion p :=
    IsClosedImmersion.of_isPreimmersion p (by rw [Set.range_eq_empty]; exact isClosed_empty)
  refine ⟨inferInstance, inferInstance, inferInstance, fun t ↦ ?_⟩
  rw [Scheme.Hom.finrank_eq_zero_iff_notMem_range]
  rintro ⟨z, _⟩
  exact isEmptyElim z

/-- For any morphism `f : X ⟶ S`, the Hilbert functor of `0` points is represented by `S` itself
with the unit ideal sheaf `⊤`. -/
noncomputable def hilbPointsRepZero {X S : Scheme.{u}} (f : X ⟶ S) : HilbPointsRep f 0 where
  scheme := S
  toBase := 𝟙 S
  univIdeal := ⊤
  univ_valid := by
    have : IsEmpty (⊤ : (pullback (𝟙 S) f).IdealSheafData).subscheme := by
      rw [← Scheme.Hom.ker_eq_top_iff_isEmpty, ker_subschemeι]
    exact isFinite_flat_lfp_finrank_zero_of_isEmpty _
  existsUnique T I hI := by
    refine ⟨Over.homMk T.hom (Category.comp_id T.hom), ?_, fun ψ _ ↦ ?_⟩
    · dsimp only
      rw [comap_top]
      have hEmpty : IsEmpty I.subscheme := ⟨fun z ↦ by
        have : IsFinite (I.subschemeι ≫ pullback.fst T.hom f) := hI.1
        have : Flat (I.subschemeι ≫ pullback.fst T.hom f) := hI.2.1
        have h1 := (I.subschemeι ≫ pullback.fst T.hom f).one_le_finrank_map z
        have h0 := hI.2.2.2 ((I.subschemeι ≫ pullback.fst T.hom f) z)
        omega⟩
      exact ((Scheme.Hom.ker_eq_top_iff_isEmpty I.subschemeι).2 hEmpty).symm.trans
        I.ker_subschemeι
    · ext1
      exact (Category.comp_id ψ.left).symm.trans (Over.w ψ)

/-- The underlying scheme of `hilbPointsRepZero f` is `S`. -/
@[simp]
theorem hilbPointsRepZero_scheme {X S : Scheme.{u}} (f : X ⟶ S) :
    (hilbPointsRepZero f).scheme = S := by
  rfl

/-- Canonical `Over S` isomorphism identifying `(hilbPointsRepZero f).toBase` with `𝟙 S`. -/
noncomputable def hilbPointsRepZeroIso {X S : Scheme.{u}} (f : X ⟶ S) :
    Over.mk (hilbPointsRepZero f).toBase ≅ Over.mk (𝟙 S) := by
  dsimp [hilbPointsRepZero]
  exact Iso.refl _

end Core

/-! ### 3. Gluing `IdealSheafData` across an arbitrary open cover -/

section GlueIdealSheaf

private lemma ideal_span_pow_eq_top {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (g : ι → R) (hg : Ideal.span (g '' (s : Set ι)) = ⊤) (k : ι → ℕ) :
    Ideal.span ((fun i ↦ g i ^ k i) '' (s : Set ι)) = ⊤ := by
  rw [← Ideal.radical_eq_top, eq_top_iff, ← hg, Ideal.span_le]
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨k i, Ideal.subset_span ⟨i, hi, rfl⟩⟩

private lemma affineBasicOpen_le {X : Scheme.{u}} {U : X.affineOpens} (g : Γ(X, U.1)) :
    (X.affineBasicOpen g).1 ≤ U.1 := X.basicOpen_le g

private lemma ideal_comap_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (I : Ideal S) : I.comap e.toRingHom = I.map e.symm.toRingHom := by
  ext x
  rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective e.symm.toRingHom e.symm.surjective]
  exact ⟨fun h ↦ ⟨e x, h, e.symm_apply_apply x⟩, fun ⟨y, hy, hyx⟩ ↦ by
    change e x ∈ I
    rw [← hyx]
    change e (e.symm y) ∈ I
    rw [e.apply_symm_apply]
    exact hy⟩

private lemma mem_ideal_of_isLocalization_away {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (g : ι → R) (hg : Ideal.span (g '' (s : Set ι)) = ⊤)
    (I : Ideal R) (x : R) (hx : ∀ i ∈ s, ∃ k : ℕ, g i ^ k * x ∈ I) : x ∈ I := by
  choose k hk using hx
  have hg' : Ideal.span ((fun q : { i // i ∈ s } ↦ g q.1) '' (s.attach : Set _)) = ⊤ := by
    convert hg using 2
    ext r
    simp
  have htop : Ideal.span
      ((fun q : { i // i ∈ s } ↦ g q.1 ^ k q.1 q.2) '' (s.attach : Set _)) = ⊤ :=
    ideal_span_pow_eq_top s.attach (fun q ↦ g q.1) hg' (fun q ↦ k q.1 q.2)
  have hle : Ideal.span ((fun q : { i // i ∈ s } ↦ g q.1 ^ k q.1 q.2) '' (s.attach : Set _)) ≤
      Submodule.colon I {x} := by
    rw [Ideal.span_le]
    rintro _ ⟨q, _, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul]
    exact hk q.1 q.2
  have h1 : (1 : R) ∈ Submodule.colon I {x} := hle (htop.symm ▸ Submodule.mem_top)
  simpa only [Submodule.mem_colon_singleton, smul_eq_mul, one_mul] using h1

private lemma ideal_comap_eq_of_eq {Z X : Scheme.{u}} {g₁ g₂ : Z ⟶ X} (hg : g₁ = g₂)
    [IsOpenImmersion g₁] [IsOpenImmersion g₂] (K : Z.IdealSheafData) (W : X.affineOpens)
    (h₁ : W.1 ≤ g₁.opensRange) (h₂ : W.1 ≤ g₂.opensRange) :
    (K.ideal ⟨g₁ ⁻¹ᵁ W.1, IsAffineOpen.preimage_of_isOpenImmersion W.2 g₁ h₁⟩).comap
        (g₁.app W.1).hom =
      (K.ideal ⟨g₂ ⁻¹ᵁ W.1, IsAffineOpen.preimage_of_isOpenImmersion W.2 g₂ h₂⟩).comap
        (g₂.app W.1).hom := by
  subst hg; rfl

private lemma ideal_comap_openImmersion_comp {Y Z X : Scheme.{u}} (p : Z ⟶ Y) (f : Y ⟶ X)
    [IsOpenImmersion p] [IsOpenImmersion f] (I : Y.IdealSheafData) (W : X.affineOpens)
    (hf : W.1 ≤ f.opensRange) (hpf : W.1 ≤ (p ≫ f).opensRange) :
    ((I.comap p).ideal ⟨(p ≫ f) ⁻¹ᵁ W.1,
        IsAffineOpen.preimage_of_isOpenImmersion W.2 (p ≫ f) hpf⟩).comap
        ((p ≫ f).app W.1).hom =
      (I.ideal ⟨f ⁻¹ᵁ W.1, IsAffineOpen.preimage_of_isOpenImmersion W.2 f hf⟩).comap
        (f.app W.1).hom := by
  let V : Z.affineOpens := ⟨(p ≫ f) ⁻¹ᵁ W.1,
    IsAffineOpen.preimage_of_isOpenImmersion W.2 (p ≫ f) hpf⟩
  have hVimg : p ''ᵁ V.1 = f ⁻¹ᵁ W.1 := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hy
      obtain ⟨z, hz⟩ := hpf hy
      exact ⟨z, by change (p ≫ f) z ∈ W.1; rwa [hz],
        f.isOpenEmbedding.injective ((Scheme.Hom.comp_apply p f z).symm.trans hz)⟩
  let Vimg : Y.affineOpens := ⟨p ''ᵁ V.1, IsAffineOpen.image_of_isOpenImmersion V.2 p⟩
  let Wpre : Y.affineOpens := ⟨f ⁻¹ᵁ W.1, IsAffineOpen.preimage_of_isOpenImmersion W.2 f hf⟩
  change ((I.comap p).ideal V).comap ((p ≫ f).app W.1).hom = (I.ideal Wpre).comap (f.app W.1).hom
  rw [ideal_comap_of_isOpenImmersion I p V, Ideal.comap_comap]
  have hmap := I.map_ideal (U := Vimg) (V := Wpre) (le_of_eq (Subtype.ext hVimg))
  let eR := (asIso (Y.presheaf.map (eqToHom hVimg).op)).commRingCatIsoToRingEquiv
  have hcom : I.ideal Vimg = (I.ideal Wpre).comap eR.symm.toRingHom := by
    rw [ideal_comap_ringEquiv, RingEquiv.symm_symm]
    exact hmap.symm
  change (I.ideal Vimg).comap (((p.appIso V.1).inv.hom).comp ((p ≫ f).app W.1).hom) = _
  rw [hcom, Ideal.comap_comap]
  congr 1
  ext a
  apply eR.injective
  change eR (eR.symm (((p.appIso V.1).inv.hom (((p ≫ f).app W.1).hom a)))) =
    eR ((f.app W.1).hom a)
  rw [eR.apply_symm_apply]
  change ((p.appIso V.1).inv.hom (((p ≫ f).app W.1).hom a)) =
    (Y.presheaf.map (eqToHom hVimg).op).hom ((f.app W.1).hom a)
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply]
  refine congrArg (fun g : Γ(X, W.1) ⟶ Γ(Y, p ''ᵁ V.1) ↦ g.hom a) ?_
  rw [Iso.comp_inv_eq, Scheme.Hom.appIso_hom]
  have hn := p.naturality (eqToHom hVimg).op
  rw [Category.assoc, reassoc_of% hn, Scheme.Hom.comp_app, ← CategoryTheory.Functor.map_comp]
  refine (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) ?_)
  exact (CategoryTheory.Functor.map_id Z.presheaf _).symm.trans
    (congrArg Z.presheaf.map (Subsingleton.elim _ _))

/-- Compatibility of local ideals on two open-cover charts over a common affine basic open. -/
private lemma gluePiece_compat {X : Scheme.{u}} (𝒰 : X.OpenCover)
    (I : ∀ i : 𝒰.I₀, (𝒰.X i).IdealSheafData)
    (hcomp : ∀ i j,
      (I i).comap (pullback.fst (𝒰.f i) (𝒰.f j)) =
      (I j).comap (pullback.snd (𝒰.f i) (𝒰.f j)))
    {W : X.affineOpens} {i j : 𝒰.I₀}
    (hi : W.1 ≤ (𝒰.f i).opensRange) (hj : W.1 ≤ (𝒰.f j).opensRange) :
    ((I i).ideal ⟨𝒰.f i ⁻¹ᵁ W.1,
        IsAffineOpen.preimage_of_isOpenImmersion W.2 (𝒰.f i) hi⟩).comap
        ((𝒰.f i).app W.1).hom =
      ((I j).ideal ⟨𝒰.f j ⁻¹ᵁ W.1,
          IsAffineOpen.preimage_of_isOpenImmersion W.2 (𝒰.f j) hj⟩).comap
        ((𝒰.f j).app W.1).hom := by
  let p1 := pullback.fst (𝒰.f i) (𝒰.f j)
  let p2 := pullback.snd (𝒰.f i) (𝒰.f j)
  have hf12 : p1 ≫ 𝒰.f i = p2 ≫ 𝒰.f j := pullback.condition
  have hW12 : W.1 ≤ (p1 ≫ 𝒰.f i).opensRange := by
    intro x hx
    obtain ⟨xi, hxi⟩ := hi hx
    obtain ⟨xj, hxj⟩ := hj hx
    obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback xi xj (hxi.trans hxj.symm)
    refine ⟨z, ?_⟩
    rw [Scheme.Hom.comp_apply, hz1, hxi]
  have hW12' : W.1 ≤ (p2 ≫ 𝒰.f j).opensRange := by
    intro x hx
    obtain ⟨z, hz⟩ := hW12 hx
    exact ⟨z, by rw [← hf12]; exact hz⟩
  rw [← ideal_comap_openImmersion_comp p1 (𝒰.f i) (I i) W hi hW12,
    ← ideal_comap_openImmersion_comp p2 (𝒰.f j) (I j) W hj hW12', hcomp i j]
  exact ideal_comap_eq_of_eq hf12 ((I j).comap p2) W hW12 hW12'

/-- Pulling back a local ideal along an open-cover map commutes with restriction to smaller affine
opens. -/
private lemma gluePiece_map {X : Scheme.{u}} (𝒰 : X.OpenCover)
    (I : ∀ i : 𝒰.I₀, (𝒰.X i).IdealSheafData) {W' W : X.affineOpens} (hW'W : W' ≤ W)
    {i : 𝒰.I₀} (hW : W.1 ≤ (𝒰.f i).opensRange) :
    (((I i).ideal ⟨𝒰.f i ⁻¹ᵁ W.1,
        IsAffineOpen.preimage_of_isOpenImmersion W.2 (𝒰.f i) hW⟩).comap
        ((𝒰.f i).app W.1).hom).map (X.presheaf.map (homOfLE hW'W).op).hom =
      ((I i).ideal ⟨𝒰.f i ⁻¹ᵁ W'.1,
          IsAffineOpen.preimage_of_isOpenImmersion W'.2 (𝒰.f i) (le_trans hW'W hW)⟩).comap
        ((𝒰.f i).app W'.1).hom := by
  have hW' : W'.1 ≤ (𝒰.f i).opensRange := le_trans hW'W hW
  have : IsIso ((𝒰.f i).app W.1) := Scheme.Hom.isIso_app (𝒰.f i) W.1 hW
  have : IsIso ((𝒰.f i).app W'.1) := Scheme.Hom.isIso_app (𝒰.f i) W'.1 hW'
  let eW := (asIso ((𝒰.f i).app W.1)).commRingCatIsoToRingEquiv
  let eW' := (asIso ((𝒰.f i).app W'.1)).commRingCatIsoToRingEquiv
  have hnat : ((𝒰.f i).app W'.1).hom.comp (X.presheaf.map (homOfLE hW'W).op).hom =
      ((𝒰.X i).presheaf.map (homOfLE ((𝒰.f i).preimage_mono hW'W)).op).hom.comp
        ((𝒰.f i).app W.1).hom := by
    rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
    exact congrArg CommRingCat.Hom.hom ((𝒰.f i).naturality (homOfLE hW'W).op)
  let Upre : (𝒰.X i).affineOpens :=
    ⟨𝒰.f i ⁻¹ᵁ W'.1, IsAffineOpen.preimage_of_isOpenImmersion W'.2 (𝒰.f i) hW'⟩
  let Vpre : (𝒰.X i).affineOpens :=
    ⟨𝒰.f i ⁻¹ᵁ W.1, IsAffineOpen.preimage_of_isOpenImmersion W.2 (𝒰.f i) hW⟩
  have hmap := (I i).map_ideal (U := Upre) (V := Vpre) ((𝒰.f i).preimage_mono hW'W)
  change (((I i).ideal Vpre).comap eW.toRingHom).map (X.presheaf.map (homOfLE hW'W).op).hom =
    ((I i).ideal Upre).comap eW'.toRingHom
  rw [ideal_comap_ringEquiv eW, ideal_comap_ringEquiv eW', ← hmap, Ideal.map_map, Ideal.map_map]
  congr 1
  ext y
  apply eW'.injective
  change ((𝒰.f i).app W'.1).hom ((X.presheaf.map (homOfLE hW'W).op).hom (eW.symm y)) =
    eW' (eW'.symm (((𝒰.X i).presheaf.map (homOfLE ((𝒰.f i).preimage_mono hW'W)).op).hom y))
  have h1 := DFunLike.congr_fun hnat (eW.symm y)
  simp only [RingHom.comp_apply] at h1
  rw [h1, eW'.apply_symm_apply]
  change ((𝒰.X i).presheaf.map (homOfLE ((𝒰.f i).preimage_mono hW'W)).op).hom (eW (eW.symm y)) = _
  rw [eW.apply_symm_apply]

/-- Local raw ideal for gluing `I` over an open cover `𝒰`. -/
private noncomputable def glueRawIdeal {X : Scheme.{u}} (𝒰 : X.OpenCover)
    (I : ∀ i : 𝒰.I₀, (𝒰.X i).IdealSheafData) (U : X.affineOpens) : Ideal Γ(X, U.1) :=
  ⨅ (i : 𝒰.I₀) (g : Γ(X, U.1)) (h : (X.affineBasicOpen g).1 ≤ (𝒰.f i).opensRange),
    (((I i).ideal ⟨𝒰.f i ⁻¹ᵁ (X.affineBasicOpen g).1,
      IsAffineOpen.preimage_of_isOpenImmersion (X.affineBasicOpen g).2 (𝒰.f i) h⟩).comap
        ((𝒰.f i).app (X.affineBasicOpen g).1).hom).comap
          (X.presheaf.map (homOfLE (affineBasicOpen_le g)).op).hom

/-- Glue compatible `IdealSheafData` across an arbitrary open cover (without assuming the cover maps
are quasi-compact). -/
noncomputable def glueIdealSheaf {X : Scheme.{u}} (𝒰 : X.OpenCover)
    (I : ∀ i : 𝒰.I₀, (𝒰.X i).IdealSheafData)
    (hcomp : ∀ i j,
      (I i).comap (pullback.fst (𝒰.f i) (𝒰.f j)) =
      (I j).comap (pullback.snd (𝒰.f i) (𝒰.f j))) : X.IdealSheafData where
  ideal := glueRawIdeal 𝒰 I
  map_ideal_basicOpen U f := by
    let Uf : X.affineOpens := X.affineBasicOpen f
    let r_f : Γ(X, U.1) →+* Γ(X, Uf.1) :=
      (X.presheaf.map (homOfLE (affineBasicOpen_le f)).op).hom
    change Ideal.map r_f (glueRawIdeal 𝒰 I U) = glueRawIdeal 𝒰 I Uf
    let piece (V : X.affineOpens) (i : 𝒰.I₀) (g : Γ(X, V.1))
        (h : (X.affineBasicOpen g).1 ≤ (𝒰.f i).opensRange) : Ideal Γ(X, (X.affineBasicOpen g).1) :=
      ((I i).ideal ⟨𝒰.f i ⁻¹ᵁ (X.affineBasicOpen g).1,
        IsAffineOpen.preimage_of_isOpenImmersion (X.affineBasicOpen g).2 (𝒰.f i) h⟩).comap
          ((𝒰.f i).app (X.affineBasicOpen g).1).hom
    have hex_fin : ∀ (V : X.affineOpens),
        ∃ (t : Finset Γ(X, V.1)) (idx : ∀ g ∈ t, 𝒰.I₀)
          (_ : ∀ g (hg : g ∈ t), (X.affineBasicOpen g).1 ≤ (𝒰.f (idx g hg)).opensRange),
          Ideal.span (t : Set Γ(X, V.1)) = ⊤ := fun V ↦ by
      let S_all : Set Γ(X, V.1) := { g | ∃ i : 𝒰.I₀, X.basicOpen g ≤ (𝒰.f i).opensRange }
      have htop_all : Ideal.span S_all = ⊤ := by
        rw [← V.2.self_le_iSup_basicOpen_iff]
        intro x hxV
        obtain ⟨i, y, hy⟩ := 𝒰.exists_eq x
        obtain ⟨g, hg_le, hxg⟩ :=
          V.2.exists_basicOpen_le (V := (𝒰.f i).opensRange) ⟨x, ⟨y, hy⟩⟩ hxV
        exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨g, ⟨i, hg_le⟩⟩, hxg⟩
      have h1 : (1 : Γ(X, V.1)) ∈ Ideal.span S_all := htop_all.symm ▸ Submodule.mem_top
      obtain ⟨t, ht_sub, h1t⟩ := Submodule.mem_span_finite_of_mem_span h1
      choose idx hidx using fun (g : Γ(X, V.1)) (hg : g ∈ t) ↦ ht_sub hg
      exact ⟨t, idx, hidx, (Ideal.eq_top_iff_one _).2 h1t⟩
    have hraw_eq_fin : ∀ (V : X.affineOpens) (t : Finset Γ(X, V.1)) (idx : ∀ g ∈ t, 𝒰.I₀)
        (hidx : ∀ g (hg : g ∈ t), (X.affineBasicOpen g).1 ≤ (𝒰.f (idx g hg)).opensRange)
        (_ : Ideal.span (t : Set Γ(X, V.1)) = ⊤),
        glueRawIdeal 𝒰 I V =
          ⨅ (g : Γ(X, V.1)) (hg : g ∈ t),
            (piece V (idx g hg) g (hidx g hg)).comap
              (X.presheaf.map (homOfLE (affineBasicOpen_le g)).op).hom := by
      intro V t idx hidx ht
      refine le_antisymm
        (le_iInf₂ fun g hg ↦ iInf_le_of_le (idx g hg) (iInf_le_of_le g (iInf_le _ (hidx g hg))))
        (le_iInf fun i ↦ le_iInf fun g ↦ le_iInf fun h ↦ ?_)
      intro x hx
      rw [Ideal.mem_comap]
      let Ug : X.affineOpens := X.affineBasicOpen g
      let r_g : Γ(X, V.1) →+* Γ(X, Ug.1) :=
        (X.presheaf.map (homOfLE (affineBasicOpen_le g)).op).hom
      have ht_g : Ideal.span (r_g '' (t : Set Γ(X, V.1))) = ⊤ := by
        rw [← Ideal.map_span, ht, Ideal.map_top]
      refine mem_ideal_of_isLocalization_away t r_g ht_g (piece V i g h) (r_g x) ?_
      intro g' hg'
      have hxp : (X.presheaf.map (homOfLE (affineBasicOpen_le g')).op).hom x ∈
          piece V (idx g' hg') g' (hidx g' hg') :=
        (Ideal.mem_iInf.1 (Ideal.mem_iInf.1 hx g')) hg'
      let W' : X.affineOpens := X.affineBasicOpen (U := Ug) (r_g g')
      have hW'_le_g : W' ≤ Ug := affineBasicOpen_le (r_g g')
      have hW'_eq : W'.1 = Ug.1 ⊓ (X.affineBasicOpen g').1 :=
        Scheme.basicOpen_res X g' (homOfLE (affineBasicOpen_le g)).op
      have hW'_le_p : W' ≤ X.affineBasicOpen g' := hW'_eq.trans_le inf_le_right
      have hcompat := gluePiece_compat 𝒰 I hcomp (W := W') (i := i) (j := idx g' hg')
        (le_trans hW'_le_g h) (le_trans hW'_le_p (hidx g' hg'))
      have hmap_i := gluePiece_map 𝒰 I hW'_le_g h
      have hmap_p := gluePiece_map 𝒰 I hW'_le_p (hidx g' hg')
      let I_Ug : Ideal Γ(X, Ug.1) :=
        ((I i).ideal ⟨𝒰.f i ⁻¹ᵁ Ug.1,
          IsAffineOpen.preimage_of_isOpenImmersion Ug.2 _ h⟩).comap ((𝒰.f i).app Ug.1).hom
      have hmemW' : (X.presheaf.map (homOfLE hW'_le_g).op).hom (r_g x) ∈
          I_Ug.map (X.presheaf.map (homOfLE hW'_le_g).op).hom := by
        have heq := (hmap_i.trans hcompat).trans hmap_p.symm
        have hres_eq : (X.presheaf.map (homOfLE hW'_le_g).op).hom (r_g x) =
            (X.presheaf.map (homOfLE hW'_le_p).op).hom
              ((X.presheaf.map (homOfLE (affineBasicOpen_le g')).op).hom x) := by
          have hmaps :
              (X.presheaf.map (homOfLE (affineBasicOpen_le g)).op : Γ(X, V.1) ⟶ Γ(X, Ug.1)) ≫
                X.presheaf.map (homOfLE (show W'.1 ≤ Ug.1 from hW'_le_g)).op =
              (X.presheaf.map (homOfLE (affineBasicOpen_le g')).op :
                  Γ(X, V.1) ⟶ Γ(X, (X.affineBasicOpen g').1)) ≫
                X.presheaf.map
                  (homOfLE (show W'.1 ≤ (X.affineBasicOpen g').1 from hW'_le_p)).op := by
            rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
            rfl
          exact (CommRingCat.comp_apply _ _ x).symm.trans
            ((congrArg (fun φ : Γ(X, V.1) ⟶ Γ(X, W'.1) ↦ φ.hom x) hmaps).trans
              (CommRingCat.comp_apply _ _ x))
        exact heq.symm ▸ (hres_eq.symm ▸ Ideal.mem_map_of_mem _ hxp)
      let _ : Algebra Γ(X, Ug.1) Γ(X, W'.1) :=
        (X.presheaf.map (homOfLE hW'_le_g).op).hom.toAlgebra
      have : IsLocalization.Away (r_g g') Γ(X, W'.1) :=
        Ug.2.isLocalization_basicOpen (r_g g')
      obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, ha⟩ :=
        (IsLocalization.mem_map_algebraMap_iff (.powers (r_g g')) Γ(X, W'.1)).1 hmemW'
      have ha' : algebraMap Γ(X, Ug.1) Γ(X, W'.1) (r_g x * (r_g g') ^ k) =
          algebraMap Γ(X, Ug.1) Γ(X, W'.1) a.1 := by
        rw [map_mul]; exact ha
      obtain ⟨⟨_, m', rfl⟩, hm⟩ :=
        (IsLocalization.eq_iff_exists (.powers (r_g g')) Γ(X, W'.1)).1 ha'
      refine ⟨k + m', ?_⟩
      change (r_g g') ^ (k + m') * r_g x ∈ I_Ug
      rw [pow_add, mul_comm ((r_g g') ^ k), mul_assoc, mul_comm ((r_g g') ^ k) (r_g x), hm]
      exact Ideal.mul_mem_left _ _ a.2
    obtain ⟨t, idx, hidx, ht⟩ := hex_fin U
    have hrawU := hraw_eq_fin U t idx hidx ht
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, glueRawIdeal, Ideal.mem_iInf]
      intro i
      rw [Ideal.mem_iInf]
      intro g'
      rw [Ideal.mem_iInf]
      intro hg'
      rw [Ideal.mem_comap]
      rw [hrawU] at hx
      let Ug' : X.affineOpens := X.affineBasicOpen (U := Uf) g'
      let r_g' : Γ(X, Uf.1) →+* Γ(X, Ug'.1) :=
        (X.presheaf.map (homOfLE (affineBasicOpen_le g')).op).hom
      have ht_g' : Ideal.span ((fun g ↦ r_g' (r_f g)) '' (t : Set Γ(X, U.1))) = ⊤ := by
        have hcomp_set : (fun g ↦ r_g' (r_f g)) '' (t : Set Γ(X, U.1)) =
            (r_g'.comp r_f) '' (t : Set Γ(X, U.1)) := rfl
        rw [hcomp_set, ← Ideal.map_span, ht, Ideal.map_top]
      refine mem_ideal_of_isLocalization_away t (fun g ↦ r_g' (r_f g)) ht_g'
        (piece Uf i g' hg') (r_g' (r_f x)) ?_
      intro g hg
      have hxg : (X.presheaf.map (homOfLE (affineBasicOpen_le g)).op).hom x ∈
          piece U (idx g hg) g (hidx g hg) := (Ideal.mem_iInf.1 (Ideal.mem_iInf.1 hx g)) hg
      let W' : X.affineOpens := X.affineBasicOpen (U := Ug') (r_g' (r_f g))
      have hW'_le_g' : W' ≤ Ug' := affineBasicOpen_le (r_g' (r_f g))
      have hW'_eq : W'.1 = Ug'.1 ⊓ (Uf.1 ⊓ (X.affineBasicOpen g).1) := by
        change X.basicOpen (r_g' (r_f g)) = Ug'.1 ⊓ (Uf.1 ⊓ X.basicOpen g)
        rw [Scheme.basicOpen_res, Scheme.basicOpen_res]
      have hW'_le_g : W' ≤ X.affineBasicOpen g :=
        hW'_eq.trans_le (inf_le_right.trans inf_le_right)
      have hcompat := gluePiece_compat 𝒰 I hcomp (W := W') (i := i) (j := idx g hg)
        (le_trans hW'_le_g' hg') (le_trans hW'_le_g (hidx g hg))
      have hmap_i := gluePiece_map 𝒰 I hW'_le_g' hg'
      have hmap_g := gluePiece_map 𝒰 I hW'_le_g (hidx g hg)
      let I_Ug' : Ideal Γ(X, Ug'.1) :=
        ((I i).ideal ⟨𝒰.f i ⁻¹ᵁ Ug'.1,
          IsAffineOpen.preimage_of_isOpenImmersion Ug'.2 _ hg'⟩).comap ((𝒰.f i).app Ug'.1).hom
      have hmemW' : (X.presheaf.map (homOfLE hW'_le_g').op).hom (r_g' (r_f x)) ∈
          I_Ug'.map (X.presheaf.map (homOfLE hW'_le_g').op).hom := by
        have heq := (hmap_i.trans hcompat).trans hmap_g.symm
        have hres_eq : (X.presheaf.map (homOfLE hW'_le_g').op).hom (r_g' (r_f x)) =
            (X.presheaf.map (homOfLE hW'_le_g).op).hom
              ((X.presheaf.map (homOfLE (affineBasicOpen_le g)).op).hom x) := by
          have hmaps :
              ((X.presheaf.map (homOfLE (affineBasicOpen_le f)).op : Γ(X, U.1) ⟶ Γ(X, Uf.1)) ≫
                (X.presheaf.map (homOfLE (affineBasicOpen_le (U := Uf) g')).op :
                  Γ(X, Uf.1) ⟶ Γ(X, Ug'.1))) ≫
                X.presheaf.map (homOfLE (show W'.1 ≤ Ug'.1 from hW'_le_g')).op =
              (X.presheaf.map (homOfLE (affineBasicOpen_le g)).op :
                  Γ(X, U.1) ⟶ Γ(X, (X.affineBasicOpen g).1)) ≫
                X.presheaf.map
                  (homOfLE (show W'.1 ≤ (X.affineBasicOpen g).1 from hW'_le_g)).op := by
            rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
              ← CategoryTheory.Functor.map_comp]
            rfl
          exact (CommRingCat.comp_apply _ _ (r_f x)).symm.trans <|
            (CommRingCat.comp_apply _ _ x).symm.trans <|
              (congrArg (fun φ : Γ(X, U.1) ⟶ Γ(X, W'.1) ↦ φ.hom x) hmaps).trans
                (CommRingCat.comp_apply _ _ x)
        exact heq.symm ▸ (hres_eq.symm ▸ Ideal.mem_map_of_mem _ hxg)
      let _ : Algebra Γ(X, Ug'.1) Γ(X, W'.1) :=
        (X.presheaf.map (homOfLE hW'_le_g').op).hom.toAlgebra
      have : IsLocalization.Away (r_g' (r_f g)) Γ(X, W'.1) :=
        Ug'.2.isLocalization_basicOpen (r_g' (r_f g))
      obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, ha⟩ :=
        (IsLocalization.mem_map_algebraMap_iff (.powers (r_g' (r_f g))) Γ(X, W'.1)).1 hmemW'
      have ha' : algebraMap Γ(X, Ug'.1) Γ(X, W'.1) (r_g' (r_f x) * (r_g' (r_f g)) ^ k) =
          algebraMap Γ(X, Ug'.1) Γ(X, W'.1) a.1 := by
        rw [map_mul]; exact ha
      obtain ⟨⟨_, m', rfl⟩, hm⟩ :=
        (IsLocalization.eq_iff_exists (.powers (r_g' (r_f g))) Γ(X, W'.1)).1 ha'
      refine ⟨k + m', ?_⟩
      change (r_g' (r_f g)) ^ (k + m') * r_g' (r_f x) ∈ I_Ug'
      rw [pow_add, mul_comm ((r_g' (r_f g)) ^ k), mul_assoc,
        mul_comm ((r_g' (r_f g)) ^ k) (r_g' (r_f x)), hm]
      exact Ideal.mul_mem_left _ _ a.2
    · intro y hy
      let _ : Algebra Γ(X, U.1) Γ(X, Uf.1) := r_f.toAlgebra
      have : IsLocalization.Away f Γ(X, Uf.1) := U.2.isLocalization_basicOpen f
      obtain ⟨x, ⟨_, k, rfl⟩, hy_eq⟩ := IsLocalization.exists_mk'_eq (.powers f) y
      have hy_mul : r_f (f ^ k) * y = r_f x := by
        rw [← hy_eq]
        exact IsLocalization.mk'_spec' Γ(X, Uf.1) x (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)
      have hstep : ∀ g (hg : g ∈ t), ∃ n : ℕ,
          (X.presheaf.map (homOfLE (affineBasicOpen_le g)).op).hom (f ^ n * x) ∈
            piece U (idx g hg) g (hidx g hg) := fun g hg ↦ by
        let Wrfg : X.affineOpens := X.affineBasicOpen (U := Uf) (r_f g)
        have hrfg_le : Wrfg.1 ≤ (𝒰.f (idx g hg)).opensRange := by
          have hres : Wrfg.1 = Uf.1 ⊓ (X.affineBasicOpen g).1 :=
            Scheme.basicOpen_res X g (homOfLE (affineBasicOpen_le f)).op
          exact hres.trans_le (inf_le_right.trans (hidx g hg))
        have hyq : (X.presheaf.map (homOfLE (affineBasicOpen_le (U := Uf) (r_f g))).op).hom y ∈
            piece Uf (idx g hg) (r_f g) hrfg_le :=
          (Ideal.mem_iInf.1 (Ideal.mem_iInf.1 (Ideal.mem_iInf.1 hy (idx g hg)) (r_f g))) hrfg_le
        let Ug : X.affineOpens := X.affineBasicOpen g
        let r_g : Γ(X, U.1) →+* Γ(X, Ug.1) :=
          (X.presheaf.map (homOfLE (affineBasicOpen_le g)).op).hom
        have hW_eq : Wrfg.1 = X.basicOpen (r_g f) := by
          change X.basicOpen (r_f g) = X.basicOpen (r_g f)
          rw [Scheme.basicOpen_res, Scheme.basicOpen_res, inf_comm]
          rfl
        have hW_le_g : Wrfg ≤ Ug := hW_eq.trans_le (X.basicOpen_le (r_g f))
        have hmap := gluePiece_map 𝒰 I hW_le_g (hidx g hg)
        change _ ∈ ((I (idx g hg)).ideal ⟨𝒰.f (idx g hg) ⁻¹ᵁ Wrfg.1,
            IsAffineOpen.preimage_of_isOpenImmersion Wrfg.2 _ hrfg_le⟩).comap
            ((𝒰.f (idx g hg)).app Wrfg.1).hom at hyq
        rw [← hmap] at hyq
        let I_Ug : Ideal Γ(X, Ug.1) :=
          ((I (idx g hg)).ideal ⟨𝒰.f (idx g hg) ⁻¹ᵁ Ug.1,
            IsAffineOpen.preimage_of_isOpenImmersion Ug.2 _ (hidx g hg)⟩).comap
            ((𝒰.f (idx g hg)).app Ug.1).hom
        have hx_in : (X.presheaf.map (homOfLE hW_le_g).op).hom (r_g x) ∈
            I_Ug.map (X.presheaf.map (homOfLE hW_le_g).op).hom := by
          have h1 : (X.presheaf.map (homOfLE hW_le_g).op).hom (r_g x) =
              (X.presheaf.map (homOfLE (affineBasicOpen_le (U := Uf) (r_f g))).op).hom
                (r_f (f ^ k) * y) := by
            rw [hy_mul]
            have hmaps :
                (X.presheaf.map (homOfLE (affineBasicOpen_le g)).op : Γ(X, U.1) ⟶ Γ(X, Ug.1)) ≫
                  X.presheaf.map (homOfLE (show Wrfg.1 ≤ Ug.1 from hW_le_g)).op =
                (X.presheaf.map (homOfLE (affineBasicOpen_le f)).op : Γ(X, U.1) ⟶ Γ(X, Uf.1)) ≫
                  X.presheaf.map (homOfLE (affineBasicOpen_le (U := Uf) (r_f g))).op := by
              rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
              rfl
            exact (CommRingCat.comp_apply _ _ x).symm.trans
              ((congrArg (fun φ : Γ(X, U.1) ⟶ Γ(X, Wrfg.1) ↦ φ.hom x) hmaps).trans
                (CommRingCat.comp_apply _ _ x))
          rw [h1, map_mul]
          exact Ideal.mul_mem_left _ _ hyq
        let _ : Algebra Γ(X, Ug.1) Γ(X, Wrfg.1) :=
          (X.presheaf.map (homOfLE hW_le_g).op).hom.toAlgebra
        have : IsLocalization.Away (r_g f) Γ(X, Wrfg.1) :=
          Ug.2.isLocalization_of_eq_basicOpen (r_g f) (homOfLE hW_le_g) hW_eq
        obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, ha⟩ :=
          (IsLocalization.mem_map_algebraMap_iff (.powers (r_g f)) Γ(X, Wrfg.1)).1 hx_in
        have ha' : algebraMap Γ(X, Ug.1) Γ(X, Wrfg.1) (r_g x * (r_g f) ^ m) =
            algebraMap Γ(X, Ug.1) Γ(X, Wrfg.1) a.1 := by
          rw [map_mul]; exact ha
        obtain ⟨⟨_, m', rfl⟩, hm⟩ :=
          (IsLocalization.eq_iff_exists (.powers (r_g f)) Γ(X, Wrfg.1)).1 ha'
        refine ⟨m + m', ?_⟩
        change r_g (f ^ (m + m') * x) ∈ I_Ug
        rw [map_mul, map_pow, pow_add, mul_comm ((r_g f) ^ m), mul_assoc,
          mul_comm ((r_g f) ^ m) (r_g x), hm]
        exact Ideal.mul_mem_left _ _ a.2
      choose n_fn hn_fn using hstep
      let N : ℕ := t.attach.sup fun g ↦ n_fn g.1 g.2
      have hfx_mem : f ^ N * x ∈ glueRawIdeal 𝒰 I U := by
        rw [hrawU, Ideal.mem_iInf]
        intro g
        rw [Ideal.mem_iInf]
        intro hg
        rw [Ideal.mem_comap]
        have hle : n_fn g hg ≤ N :=
          Finset.le_sup (f := fun q : { g // g ∈ t } ↦ n_fn q.1 q.2)
            (Finset.mem_attach t ⟨g, hg⟩)
        have hpow : f ^ N * x = f ^ (N - n_fn g hg) * (f ^ (n_fn g hg) * x) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
        rw [hpow, map_mul]
        exact Ideal.mul_mem_left _ _ (hn_fn g hg)
      have hunit : IsUnit (r_f (f ^ (N + k))) := by
        rw [map_pow]
        exact (IsLocalization.map_units Γ(X, Uf.1) ⟨f, Submonoid.mem_powers f⟩).pow (N + k)
      have hy_eq2 : y = ((hunit.unit⁻¹ : (Γ(X, Uf.1))ˣ) : Γ(X, Uf.1)) * r_f (f ^ N * x) := by
        apply hunit.mul_left_cancel
        rw [← mul_assoc, IsUnit.mul_val_inv, one_mul, map_mul, pow_add, map_mul, mul_assoc, hy_mul]
      rw [hy_eq2]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hfx_mem)

/-- Restricting `glueIdealSheaf 𝒰 I hcomp` to any member `𝒰.f i` recovers `I i`. -/
theorem comap_glueIdealSheaf {X : Scheme.{u}} (𝒰 : X.OpenCover)
    (I : ∀ i : 𝒰.I₀, (𝒰.X i).IdealSheafData)
    (hcomp : ∀ i j,
      (I i).comap (pullback.fst (𝒰.f i) (𝒰.f j)) =
      (I j).comap (pullback.snd (𝒰.f i) (𝒰.f j))) (i : 𝒰.I₀) :
    (glueIdealSheaf 𝒰 I hcomp).comap (𝒰.f i) = I i := by
  ext U : 2
  rw [ideal_comap_of_isOpenImmersion]
  let W : X.affineOpens := ⟨𝒰.f i ''ᵁ U.1, IsAffineOpen.image_of_isOpenImmersion U.2 (𝒰.f i)⟩
  have hW : W.1 ≤ (𝒰.f i).opensRange := Set.image_subset_range _ _
  have hrawW : glueRawIdeal 𝒰 I W =
      ((I i).ideal ⟨𝒰.f i ⁻¹ᵁ W.1,
        IsAffineOpen.preimage_of_isOpenImmersion W.2 (𝒰.f i) hW⟩).comap
        ((𝒰.f i).app W.1).hom := by
    apply le_antisymm
    · let W1 : X.affineOpens := X.affineBasicOpen (U := W) (1 : Γ(X, W.1))
      have h1 : W1.1 ≤ (𝒰.f i).opensRange := by
        change X.basicOpen (1 : Γ(X, W.1)) ≤ (𝒰.f i).opensRange
        rwa [Scheme.basicOpen_of_isUnit _ isUnit_one]
      refine (iInf_le_of_le i (iInf_le_of_le (1 : Γ(X, W.1)) (iInf_le _ h1))).trans ?_
      have hmap := gluePiece_map 𝒰 I (W' := W1) (W := W) (affineBasicOpen_le (1 : Γ(X, W.1))) hW
      have hiso : IsIso (X.presheaf.map (homOfLE (affineBasicOpen_le (1 : Γ(X, W.1)))).op) := by
        have htop : W1.1 = W.1 := Scheme.basicOpen_of_isUnit _ isUnit_one
        have : homOfLE (affineBasicOpen_le (1 : Γ(X, W.1))) = eqToHom htop := rfl
        rw [this]
        exact CategoryTheory.Functor.map_isIso X.presheaf (eqToHom htop).op
      let eR := (asIso (X.presheaf.map
        (homOfLE (affineBasicOpen_le (1 : Γ(X, W.1)))).op)).commRingCatIsoToRingEquiv
      intro x hx
      rw [Ideal.mem_comap] at hx
      change eR x ∈ ((I i).ideal ⟨𝒰.f i ⁻¹ᵁ W1.1,
          IsAffineOpen.preimage_of_isOpenImmersion W1.2 _ h1⟩).comap
          ((𝒰.f i).app W1.1).hom at hx
      rw [← hmap] at hx
      obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective eR.toRingHom eR.surjective).1 hx
      rwa [← eR.injective hyx]
    · refine le_iInf fun j ↦ le_iInf fun g ↦ le_iInf fun hg ↦ ?_
      have hcompat := gluePiece_compat 𝒰 I hcomp (W := X.affineBasicOpen (U := W) g) (i := i)
        (j := j) (le_trans (affineBasicOpen_le g) hW) hg
      have hmap := gluePiece_map 𝒰 I (W' := X.affineBasicOpen (U := W) g) (W := W)
        (affineBasicOpen_le g) hW
      rw [← hcompat, ← hmap]
      exact Ideal.le_comap_map
  change (glueRawIdeal 𝒰 I W).comap ((𝒰.f i).appIso U.1).inv.hom = (I i).ideal U
  rw [hrawW, Ideal.comap_comap]
  have hpre : 𝒰.f i ⁻¹ᵁ W.1 = U.1 := (𝒰.f i).preimage_image_eq U.1
  have happ : ((𝒰.f i).app W.1).hom.comp ((𝒰.f i).appIso U.1).inv.hom =
      ((𝒰.X i).presheaf.map (eqToHom hpre).op).hom := by
    rw [← CommRingCat.hom_comp]
    congr 1
    rw [Iso.inv_comp_eq, Scheme.Hom.appIso_hom]
    simp [W, Category.assoc, ← CategoryTheory.Functor.map_comp]
  rw [happ]
  let Wpre : (𝒰.X i).affineOpens :=
    ⟨𝒰.f i ⁻¹ᵁ W.1, IsAffineOpen.preimage_of_isOpenImmersion W.2 (𝒰.f i) hW⟩
  have hmap := (I i).map_ideal (U := Wpre) (V := U) (le_of_eq (Subtype.ext hpre))
  let eR := (asIso ((𝒰.X i).presheaf.map (eqToHom hpre).op)).commRingCatIsoToRingEquiv
  change ((I i).ideal Wpre).comap eR.toRingHom = (I i).ideal U
  rw [← hmap]
  ext x
  rw [Ideal.mem_comap]
  change eR x ∈ Ideal.map eR.toRingHom ((I i).ideal U) ↔ x ∈ (I i).ideal U
  rw [Ideal.mem_map_iff_of_surjective eR.toRingHom eR.surjective]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← eR.injective hyx], fun hx ↦ ⟨x, hx, rfl⟩⟩

end GlueIdealSheaf

/-! ### 4. Affine representability: `hilbScheme R S n` represents `Hilb^n_{Spec S / Spec R}` -/

section AffineRep

open Module.Grassmannian

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (n : ℕ)

private lemma isPullback_hilbFamilyToAmbient_over_spec {A : Type u} [CommRing A] [Algebra R A]
    (N : G(n, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) :
    let fS := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let fA := Spec.map (CommRingCat.ofHom (algebraMap R A))
    let h := Module.Grassmannian.schemeHilbIdealLocusHomEquiv R S n A ⟨N, hN⟩
    let φ : Over.mk fA ⟶ Over.mk (Module.Grassmannian.hilbToSpec R S n) :=
      Over.homMk h.1 h.2
    IsPullback
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (N.hilbIdeal hN))))
      (Module.Grassmannian.toHilbFamily N hN)
      ((pullbackSpecIso R A S).inv ≫ ((Over.pullback fS).map φ).left)
      (Module.Grassmannian.hilbFamilyToAmbient R S n) := by
  intro fS fA h φ
  have hfst : ((Over.pullback fS).map φ).left ≫
      pullback.fst (Module.Grassmannian.hilbToSpec R S n) fS = pullback.fst fA fS ≫ h.1 :=
    overPullback_map_left_fst fS φ
  have hsnd : ((Over.pullback fS).map φ).left ≫
      pullback.snd (Module.Grassmannian.hilbToSpec R S n) fS = pullback.snd fA fS :=
    overPullback_map_left_snd fS φ
  have hcomm : Module.Grassmannian.toHilbFamily N hN ≫
      Module.Grassmannian.hilbFamilyToAmbient R S n =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (N.hilbIdeal hN))) ≫
        (pullbackSpecIso R A S).inv ≫ ((Over.pullback fS).map φ).left := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, Category.assoc, hfst,
        pullbackSpecIso_inv_fst'_assoc, Module.Grassmannian.hilbFamilyToAmbient_fst,
        Module.Grassmannian.toHilbFamily_hilbFamilyHom, ← Spec.map_comp_assoc,
        ← CommRingCat.ofHom_comp]
    · rw [Category.assoc, Category.assoc, Category.assoc, hsnd,
        pullbackSpecIso_inv_snd, Module.Grassmannian.hilbFamilyToAmbient_snd,
        Module.Grassmannian.toHilbFamily_ι_subschemeι_assoc]
      congr 1
      exact Module.Grassmannian.toPullbackHom_snd _ _
  have hpb_bottom : IsPullback ((pullbackSpecIso R A S).inv ≫ ((Over.pullback fS).map φ).left)
      (Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] S))))
      (pullback.fst (Module.Grassmannian.hilbToSpec R S n) fS) h.1 := by
    have h1 : IsPullback (pullbackSpecIso R A S).inv
        (Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] S))))
        (pullback.fst fA fS) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, pullbackSpecIso_inv_fst']⟩
    have h2 : IsPullback ((Over.pullback fS).map φ).left
        (pullback.fst fA fS)
        (pullback.fst (Module.Grassmannian.hilbToSpec R S n) fS) h.1 :=
      isPullback_overPullback_hilb fS φ
    simpa only [Category.id_comp] using h1.paste_horiz h2
  have hpb_total : IsPullback
      (Module.Grassmannian.toHilbFamily N hN)
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (N.hilbIdeal hN))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] S))))
      (Module.Grassmannian.hilbFamilyToAmbient R S n ≫
        pullback.fst (Module.Grassmannian.hilbToSpec R S n) fS) h.1 := by
    rw [Module.Grassmannian.hilbFamilyToAmbient_fst]
    have hcomp : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (N.hilbIdeal hN))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] S))) =
        Spec.map (CommRingCat.ofHom (algebraMap A ((A ⊗[R] S) ⧸ N.hilbIdeal hN))) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [hcomp]
    exact Module.Grassmannian.isPullback_hilbFamilyHom N hN
  exact (IsPullback.of_bot hpb_total hcomm hpb_bottom).flip

/-- Over an affine base `Spec A`, the universal family of `hilbScheme R S n` corresponds to the
ideal given by `hilbSchemeIdealEquiv`. -/
private lemma comap_hilbFamily_over_spec {A : Type u} [CommRing A] [Algebra R A]
    (h : Spec (.of A) ⟶ Module.Grassmannian.hilbScheme R S n)
    (hh : h ≫ Module.Grassmannian.hilbToSpec R S n =
      Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    ((Module.Grassmannian.hilbFamilyToAmbient R S n).ker.comap
        ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map
          (Over.homMk h hh : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
            Over.mk (Module.Grassmannian.hilbToSpec R S n))).left).comap
        (pullbackSpecIso R A S).inv =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        ((Module.Grassmannian.hilbSchemeIdealEquiv R S n A).symm ⟨h, hh⟩).1))).ker := by
  let fS := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let fA := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let φ : Over.mk fA ⟶ Over.mk (Module.Grassmannian.hilbToSpec R S n) := Over.homMk h hh
  let J := ((Module.Grassmannian.hilbSchemeIdealEquiv R S n A).symm ⟨h, hh⟩).1
  let N := (Module.Grassmannian.schemeHilbIdealLocusHomEquiv R S n A).symm ⟨h, hh⟩
  have hJ : J = N.1.hilbIdeal N.2 :=
    Module.Grassmannian.hilbSchemeIdealEquiv_symm_apply_coe ⟨h, hh⟩
  have hh_eq : (Module.Grassmannian.schemeHilbIdealLocusHomEquiv R S n A ⟨N.1, N.2⟩).1 = h := by
    rw [Subtype.coe_eta, Equiv.apply_symm_apply]
  have hpb := isPullback_hilbFamilyToAmbient_over_spec R S n N.1 N.2
  rw [← comap_comp]
  have hφ_eq : (Over.homMk
      (Module.Grassmannian.schemeHilbIdealLocusHomEquiv R S n A ⟨N.1, N.2⟩).1
      (Module.Grassmannian.schemeHilbIdealLocusHomEquiv R S n A ⟨N.1, N.2⟩).2 :
      Over.mk fA ⟶ Over.mk (Module.Grassmannian.hilbToSpec R S n)) = φ := by
    ext1; exact hh_eq
  change ((Module.Grassmannian.hilbFamilyToAmbient R S n).ker.comap
      ((pullbackSpecIso R A S).inv ≫ ((Over.pullback fS).map φ).left)) =
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker
  rw [hJ, ← hφ_eq]
  exact (ker_eq_comap_of_isPullback (Module.Grassmannian.hilbFamilyToAmbient R S n) hpb).symm

/-- Affine `existsUnique` for `hilbScheme R S n` over `Spec A`. -/
private lemma existsUnique_hilbScheme_spec {A : Type u} [CommRing A] [Algebra R A]
    (I : (pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))).IdealSheafData)
    (hI : IsFiniteFlatLengthN
      (T := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) n I) :
    ∃! φ : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
        Over.mk (Module.Grassmannian.hilbToSpec R S n),
      (Module.Grassmannian.hilbFamilyToAmbient R S n).ker.comap
        ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map φ).left = I := by
  let fS := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let fA := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let I' : (Spec (.of (A ⊗[R] S))).IdealSheafData := I.comap (pullbackSpecIso R A S).inv
  let J : Ideal (A ⊗[R] S) :=
    (I'.ideal ⟨⊤, isAffineOpen_top _⟩).comap (Scheme.ΓSpecIso (.of (A ⊗[R] S))).inv.hom
  have hI'_eq : I' = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker := by
    rw [Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, Ideal.mk_ker]
    apply Scheme.IdealSheafData.ext_of_isAffine
    simp only [ofIdealTop_ideal, homOfLE_refl, op_id, CategoryTheory.Functor.map_id,
      CommRingCat.hom_id, Ideal.map_id]
    have hsurj : Function.Surjective (Scheme.ΓSpecIso (.of (A ⊗[R] S))).inv.hom :=
      (Scheme.ΓSpecIso (.of (A ⊗[R] S))).symm.commRingCatIsoToRingEquiv.surjective
    exact (Ideal.map_comap_of_surjective _ hsurj _).symm
  let qm : Spec (.of ((A ⊗[R] S) ⧸ J)) ⟶ pullback fA fS :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ (pullbackSpecIso R A S).inv
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) :=
    .spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : IsClosedImmersion qm := inferInstance
  have hqm_ker : qm.ker = I := by
    have hpb : IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) (𝟙 _)
        (pullbackSpecIso R A S).inv qm :=
      (IsPullback.of_horiz_isIso (fst := 𝟙 _) (snd := Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk J))) (f := qm) (g := (pullbackSpecIso R A S).inv) ⟨by simp [qm]⟩).flip
    have h1 := ker_eq_comap_of_isPullback qm hpb
    have h2 : qm.ker.comap (pullbackSpecIso R A S).inv = I' := by
      rw [← h1, hI'_eq]
    have h3 := congrArg (fun K ↦ K.comap (pullbackSpecIso R A S).hom) h2
    simpa only [I', ← comap_comp, Iso.hom_inv_id, comap_id] using h3
  have hqm_valid : IsFinite (qm ≫ pullback.fst fA fS) ∧
      Flat (qm ≫ pullback.fst fA fS) ∧
      LocallyOfFinitePresentation (qm ≫ pullback.fst fA fS) ∧
      ∀ t, (qm ≫ pullback.fst fA fS).finrank t = n := by
    have hiff := (isFiniteFlatLengthN_ker_iff (T := Over.mk fA) (f := fS) (n := n) qm).1
    rw [hqm_ker] at hiff
    exact hiff hI
  have hqm_fst : qm ≫ pullback.fst fA fS =
      Spec.map (CommRingCat.ofHom (algebraMap A ((A ⊗[R] S) ⧸ J))) := by
    rw [Category.assoc, pullbackSpecIso_inv_fst', ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [hqm_fst] at hqm_valid
  have hfin : Module.Finite A ((A ⊗[R] S) ⧸ J) := by
    have h1 := hqm_valid.1
    rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap] at h1
    exact h1
  have hflat : Module.Flat A ((A ⊗[R] S) ⧸ J) := by
    have h2 := hqm_valid.2.1
    rw [AlgebraicGeometry.Flat.SpecMap_iff, CommRingCat.hom_ofHom,
      RingHom.flat_algebraMap_iff] at h2
    exact h2
  have hfp : Algebra.FinitePresentation A ((A ⊗[R] S) ⧸ J) := by
    have h3 := hqm_valid.2.2.1
    rw [LocallyOfFinitePresentation.SpecMap_iff, CommRingCat.hom_ofHom,
      RingHom.finitePresentation_algebraMap] at h3
    exact h3
  have hproj : Module.Projective A ((A ⊗[R] S) ⧸ J) := by
    have : Module.FinitePresentation A ((A ⊗[R] S) ⧸ J) :=
      Module.FinitePresentation.of_finite_of_finitePresentation A ((A ⊗[R] S) ⧸ J)
    exact Module.Flat.projective_of_finitePresentation
  have hrank : ∀ p : PrimeSpectrum A, Module.rankAtStalk ((A ⊗[R] S) ⧸ J) p = n := fun p ↦ by
    have h4 := hqm_valid.2.2.2 p
    have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap A ((A ⊗[R] S) ⧸ J)))) := hqm_valid.1
    have : Flat (Spec.map (CommRingCat.ofHom (algebraMap A ((A ⊗[R] S) ⧸ J)))) := hqm_valid.2.1
    rw [Scheme.Hom.finrank_SpecMap_algebraMap] at h4
    exact h4
  let Jdata : {J : Ideal (A ⊗[R] S) //
      Module.Finite A ((A ⊗[R] S) ⧸ J) ∧ Module.Projective A ((A ⊗[R] S) ⧸ J) ∧
        ∀ p : PrimeSpectrum A, Module.rankAtStalk ((A ⊗[R] S) ⧸ J) p = n} :=
    ⟨J, hfin, hproj, hrank⟩
  let h_sol := Module.Grassmannian.hilbSchemeIdealEquiv R S n A Jdata
  refine ⟨Over.homMk h_sol.1 h_sol.2, ?_, fun ψ hψ ↦ ?_⟩
  · have hcom := comap_hilbFamily_over_spec R S n h_sol.1 h_sol.2
    have hsym : ((Module.Grassmannian.hilbSchemeIdealEquiv R S n A).symm h_sol).1 = J := by
      rw [Equiv.symm_apply_apply]
    rw [hsym, ← hI'_eq] at hcom
    have h2 := congrArg (fun K ↦ K.comap (pullbackSpecIso R A S).hom) hcom
    simpa only [I', ← comap_comp, Iso.hom_inv_id, Iso.hom_inv_id_assoc, comap_id] using h2
  · have hcom := comap_hilbFamily_over_spec R S n ψ.left (Over.w ψ)
    have hψ' : (Over.homMk ψ.left (Over.w ψ) :
        Over.mk fA ⟶ Over.mk (Module.Grassmannian.hilbToSpec R S n)) = ψ := by
      ext1; rfl
    rw [hψ', hψ] at hcom
    have hker_eq : (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        ((Module.Grassmannian.hilbSchemeIdealEquiv R S n A).symm ⟨ψ.left, Over.w ψ⟩).1))).ker =
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker := hcom.symm.trans hI'_eq
    have hJ_eq : ((Module.Grassmannian.hilbSchemeIdealEquiv R S n A).symm
        ⟨ψ.left, Over.w ψ⟩).1 = J := by
      rw [Scheme.Hom.ker_Spec_map, Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom,
        CommRingCat.hom_ofHom, Ideal.mk_ker, Ideal.mk_ker] at hker_eq
      have ht := congrArg (fun K : (Spec (.of (A ⊗[R] S))).IdealSheafData ↦
        K.ideal ⟨⊤, isAffineOpen_top _⟩) hker_eq
      simp only [ofIdealTop_ideal, homOfLE_refl, op_id, CategoryTheory.Functor.map_id,
        CommRingCat.hom_id, Ideal.map_id] at ht
      let e := (Scheme.ΓSpecIso (.of (A ⊗[R] S))).symm.commRingCatIsoToRingEquiv
      ext x
      have hx : e x ∈ Ideal.map e.toRingHom
          ((Module.Grassmannian.hilbSchemeIdealEquiv R S n A).symm ⟨ψ.left, Over.w ψ⟩).1 ↔
          e x ∈ Ideal.map e.toRingHom J := iff_of_eq (congrArg (fun K ↦ e x ∈ K) ht)
      rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective,
        Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hx
      exact ⟨fun hmem ↦ by
        obtain ⟨y, hy, hyx⟩ := hx.1 ⟨x, hmem, rfl⟩
        rwa [← e.injective hyx],
        fun hmem ↦ by
        obtain ⟨y, hy, hyx⟩ := hx.2 ⟨x, hmem, rfl⟩
        rwa [← e.injective hyx]⟩
    have heq_sub : (Module.Grassmannian.hilbSchemeIdealEquiv R S n A).symm ⟨ψ.left, Over.w ψ⟩ =
        Jdata := Subtype.ext hJ_eq
    have hψ_sol : (⟨ψ.left, Over.w ψ⟩ : {h : Spec (.of A) ⟶ Module.Grassmannian.hilbScheme R S n //
        h ≫ Module.Grassmannian.hilbToSpec R S n = fA}) = h_sol :=
      (Module.Grassmannian.hilbSchemeIdealEquiv R S n A).symm.injective
        (heq_sub.trans
          ((Module.Grassmannian.hilbSchemeIdealEquiv R S n A).symm_apply_apply Jdata).symm)
    ext1
    exact congrArg Subtype.val hψ_sol

/-- Variant of `existsUnique_hilbScheme_spec` for an arbitrary morphism `g : Spec C ⟶ Spec R`. -/
private lemma existsUnique_hilbScheme_spec_hom (C : CommRingCat.{u}) (g : Spec C ⟶ Spec (.of R))
    (I : (pullback g (Spec.map (CommRingCat.ofHom (algebraMap R S)))).IdealSheafData)
    (hI : IsFiniteFlatLengthN (T := Over.mk g)
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) n I) :
    ∃! φ : Over.mk g ⟶ Over.mk (Module.Grassmannian.hilbToSpec R S n),
      (Module.Grassmannian.hilbFamilyToAmbient R S n).ker.comap
        ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map φ).left = I := by
  let _ : Algebra R C := (Spec.preimage g).hom.toAlgebra
  have hg : Spec.map (CommRingCat.ofHom (algebraMap R C)) = g := by
    change Spec.map (Spec.preimage g) = g
    exact Spec.map_preimage g
  let e : Over.mk g ≅ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R C))) :=
    Over.isoMk (Iso.refl _) (by simp [hg])
  let fS := Spec.map (CommRingCat.ofHom (algebraMap R S))
  have hI' : IsFiniteFlatLengthN (T := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R C))))
      fS n (I.comap ((Over.pullback fS).map e.inv).left) :=
    hI.comap e.inv
  obtain ⟨φ₀, hφ₀, huniq⟩ := existsUnique_hilbScheme_spec R S n _ hI'
  refine ⟨e.hom ≫ φ₀, ?_, fun ψ hψ ↦ ?_⟩
  · have hcomp : ((Over.pullback fS).map (e.hom ≫ φ₀)).left =
        ((Over.pullback fS).map e.hom).left ≫ ((Over.pullback fS).map φ₀).left := by
      rw [CategoryTheory.Functor.map_comp]; rfl
    have hid : ((Over.pullback fS).map e.hom).left ≫ ((Over.pullback fS).map e.inv).left =
        𝟙 _ := by
      have : e.hom ≫ e.inv = 𝟙 _ := e.hom_inv_id
      have := congrArg (fun u ↦ ((Over.pullback fS).map u).left) this
      simpa only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
        Over.comp_left, Over.id_left] using this
    change (Module.Grassmannian.hilbFamilyToAmbient R S n).ker.comap
        ((Over.pullback fS).map (e.hom ≫ φ₀)).left = I
    rw [hcomp, comap_comp, hφ₀, ← comap_comp, hid, comap_id]
  · have hcomp : ((Over.pullback fS).map (e.inv ≫ ψ)).left =
        ((Over.pullback fS).map e.inv).left ≫ ((Over.pullback fS).map ψ).left := by
      rw [CategoryTheory.Functor.map_comp]; rfl
    have hψ' : (Module.Grassmannian.hilbFamilyToAmbient R S n).ker.comap
        ((Over.pullback fS).map (e.inv ≫ ψ)).left =
        I.comap ((Over.pullback fS).map e.inv).left := by
      rw [hcomp, comap_comp, hψ]
    have heq := huniq (e.inv ≫ ψ) hψ'
    rw [← heq, Iso.hom_inv_id_assoc]

/-- Uniqueness of classifying morphisms into `hilbScheme R S n` over an arbitrary base `T`. -/
private lemma unique_hilbScheme_over {T : Over (Spec (.of R))}
    {I : (pullback T.hom (Spec.map (CommRingCat.ofHom (algebraMap R S)))).IdealSheafData}
    (hI : IsFiniteFlatLengthN (Spec.map (CommRingCat.ofHom (algebraMap R S))) n I)
    {φ₁ φ₂ : T ⟶ Over.mk (Module.Grassmannian.hilbToSpec R S n)}
    (h1 : (Module.Grassmannian.hilbFamilyToAmbient R S n).ker.comap
      ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map φ₁).left = I)
    (h2 : (Module.Grassmannian.hilbFamilyToAmbient R S n).ker.comap
      ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map φ₂).left = I) :
    φ₁ = φ₂ := by
  let fS := Spec.map (CommRingCat.ofHom (algebraMap R S))
  ext1
  refine T.left.affineCover.hom_ext _ _ fun i ↦ ?_
  let u_i : Over.mk (T.left.affineCover.f i ≫ T.hom) ⟶ T :=
    Over.homMk (T.left.affineCover.f i) rfl
  have hcomp1 : (Module.Grassmannian.hilbFamilyToAmbient R S n).ker.comap
      ((Over.pullback fS).map (u_i ≫ φ₁)).left =
      I.comap ((Over.pullback fS).map u_i).left := by
    have : ((Over.pullback fS).map (u_i ≫ φ₁)).left =
        ((Over.pullback fS).map u_i).left ≫ ((Over.pullback fS).map φ₁).left := by
      rw [CategoryTheory.Functor.map_comp]; rfl
    rw [this, comap_comp, h1]
  have hcomp2 : (Module.Grassmannian.hilbFamilyToAmbient R S n).ker.comap
      ((Over.pullback fS).map (u_i ≫ φ₂)).left =
      I.comap ((Over.pullback fS).map u_i).left := by
    have : ((Over.pullback fS).map (u_i ≫ φ₂)).left =
        ((Over.pullback fS).map u_i).left ≫ ((Over.pullback fS).map φ₂).left := by
      rw [CategoryTheory.Functor.map_comp]; rfl
    rw [this, comap_comp, h2]
  obtain ⟨_, _, hu⟩ := existsUnique_hilbScheme_spec_hom R S n _
    (T.left.affineCover.f i ≫ T.hom) _ (hI.comap u_i)
  exact congrArg CommaMorphism.left
    ((hu (u_i ≫ φ₁) hcomp1).trans (hu (u_i ≫ φ₂) hcomp2).symm)

/-- Two ideal sheaves on `T ×_S X` coincide if their pullbacks along an open cover of `T` agree. -/
theorem ideal_eq_of_openCover_pullback_over {X S : Scheme.{u}} (f : X ⟶ S) (T : Over S)
    (𝒰 : T.left.OpenCover) (I₁ I₂ : (pullback T.hom f).IdealSheafData)
    (h : ∀ i : 𝒰.I₀,
      I₁.comap ((Over.pullback f).map
        (Over.homMk (𝒰.f i) rfl : Over.mk (𝒰.f i ≫ T.hom) ⟶ T)).left =
      I₂.comap ((Over.pullback f).map
        (Over.homMk (𝒰.f i) rfl : Over.mk (𝒰.f i ≫ T.hom) ⟶ T)).left) :
    I₁ = I₂ := by
  refine ext_of_comap_openCover (𝒰.pullback₁ (pullback.fst T.hom f)) fun i ↦ ?_
  let j : 𝒰.I₀ := i
  let u : Over.mk (𝒰.f j ≫ T.hom) ⟶ T := Over.homMk (𝒰.f j) rfl
  let e : pullback (pullback.fst T.hom f) (𝒰.f j) ≅ pullback (𝒰.f j ≫ T.hom) f :=
    pullbackSymmetry _ _ ≪≫ pullbackRightPullbackFstIso T.hom f (𝒰.f j)
  have hfst : ((Over.pullback f).map u).left ≫ pullback.fst T.hom f =
      pullback.fst (𝒰.f j ≫ T.hom) f ≫ 𝒰.f j := overPullback_map_left_fst f u
  have hsnd : ((Over.pullback f).map u).left ≫ pullback.snd T.hom f =
      pullback.snd (𝒰.f j ≫ T.hom) f := overPullback_map_left_snd f u
  have he : e.hom ≫ ((Over.pullback f).map u).left =
      pullback.fst (pullback.fst T.hom f) (𝒰.f j) := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hfst]
      simp only [e, Iso.trans_hom, Category.assoc,
        pullbackRightPullbackFstIso_hom_fst_assoc, pullbackSymmetry_hom_comp_fst_assoc]
      exact pullback.condition.symm
    · rw [Category.assoc, hsnd]
      simp only [e, Iso.trans_hom, Category.assoc,
        pullbackRightPullbackFstIso_hom_snd, pullbackSymmetry_hom_comp_snd_assoc]
  change I₁.comap (pullback.fst (pullback.fst T.hom f) (𝒰.f j)) =
    I₂.comap (pullback.fst (pullback.fst T.hom f) (𝒰.f j))
  rw [← he, comap_comp, comap_comp, h j]

/-- **Affine representability**: `hilbScheme R S n` with universal ideal sheaf
`(hilbFamilyToAmbient R S n).ker` represents `Hilb^n_{Spec S / Spec R}`. -/
noncomputable def hilbPointsRepAffine :
    HilbPointsRep (Spec.map (CommRingCat.ofHom (algebraMap R S))) n where
  scheme := Module.Grassmannian.hilbScheme R S n
  toBase := Module.Grassmannian.hilbToSpec R S n
  univIdeal := (Module.Grassmannian.hilbFamilyToAmbient R S n).ker
  univ_valid := by
    rw [isFiniteFlatLengthN_ker_iff (T := Over.mk (Module.Grassmannian.hilbToSpec R S n))]
    dsimp only [Over.mk_hom, Over.mk_left]
    rw [Module.Grassmannian.hilbFamilyToAmbient_fst]
    exact ⟨inferInstance, inferInstance, inferInstance,
      Module.Grassmannian.finrank_hilbFamilyHom⟩
  existsUnique T I hI := by
    let fS := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let 𝒰 := T.left.affineCover
    let u (i : 𝒰.I₀) : Over.mk (𝒰.f i ≫ T.hom) ⟶ T := Over.homMk (𝒰.f i) rfl
    let φ_i (i : 𝒰.I₀) : Over.mk (𝒰.f i ≫ T.hom) ⟶
        Over.mk (Module.Grassmannian.hilbToSpec R S n) :=
      (existsUnique_hilbScheme_spec_hom R S n _ (𝒰.f i ≫ T.hom) _ (hI.comap (u i))).choose
    have hφ_i (i : 𝒰.I₀) : (Module.Grassmannian.hilbFamilyToAmbient R S n).ker.comap
        ((Over.pullback fS).map (φ_i i)).left = I.comap ((Over.pullback fS).map (u i)).left :=
      (existsUnique_hilbScheme_spec_hom R S n _ (𝒰.f i ≫ T.hom) _ (hI.comap (u i))).choose_spec.1
    have hglue_compat : ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ (φ_i i).left =
        pullback.snd (𝒰.f i) (𝒰.f j) ≫ (φ_i j).left := fun i j ↦ by
      let P_ij : Over (Spec (.of R)) := Over.mk (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i ≫ T.hom)
      let p1 : P_ij ⟶ Over.mk (𝒰.f i ≫ T.hom) := Over.homMk (pullback.fst (𝒰.f i) (𝒰.f j)) rfl
      let p2 : P_ij ⟶ Over.mk (𝒰.f j ≫ T.hom) :=
        Over.homMk (pullback.snd (𝒰.f i) (𝒰.f j))
          (by dsimp only [P_ij, Over.mk_hom]
              rw [← Category.assoc, ← Category.assoc, pullback.condition])
      have hp_eq : p1 ≫ u i = p2 ≫ u j := by
        ext1; exact pullback.condition
      have h1 : (Module.Grassmannian.hilbFamilyToAmbient R S n).ker.comap
          ((Over.pullback fS).map (p1 ≫ φ_i i)).left =
          I.comap ((Over.pullback fS).map (p1 ≫ u i)).left := by
        have ha : ((Over.pullback fS).map (p1 ≫ φ_i i)).left =
            ((Over.pullback fS).map p1).left ≫ ((Over.pullback fS).map (φ_i i)).left := by
          rw [CategoryTheory.Functor.map_comp]; rfl
        have hb : ((Over.pullback fS).map (p1 ≫ u i)).left =
            ((Over.pullback fS).map p1).left ≫ ((Over.pullback fS).map (u i)).left := by
          rw [CategoryTheory.Functor.map_comp]; rfl
        rw [ha, hb, comap_comp, comap_comp, hφ_i i]
      have h2 : (Module.Grassmannian.hilbFamilyToAmbient R S n).ker.comap
          ((Over.pullback fS).map (p2 ≫ φ_i j)).left =
          I.comap ((Over.pullback fS).map (p1 ≫ u i)).left := by
        have ha : ((Over.pullback fS).map (p2 ≫ φ_i j)).left =
            ((Over.pullback fS).map p2).left ≫ ((Over.pullback fS).map (φ_i j)).left := by
          rw [CategoryTheory.Functor.map_comp]; rfl
        have hb : ((Over.pullback fS).map (p2 ≫ u j)).left =
            ((Over.pullback fS).map p2).left ≫ ((Over.pullback fS).map (u j)).left := by
          rw [CategoryTheory.Functor.map_comp]; rfl
        rw [ha, hp_eq, hb, comap_comp, comap_comp, hφ_i j]
      exact congrArg CommaMorphism.left (unique_hilbScheme_over R S n (hI.comap (p1 ≫ u i)) h1 h2)
    let φ_left : T.left ⟶ Module.Grassmannian.hilbScheme R S n :=
      𝒰.glueMorphisms (fun i ↦ (φ_i i).left) hglue_compat
    have hφ_w : φ_left ≫ Module.Grassmannian.hilbToSpec R S n = T.hom :=
      𝒰.hom_ext _ _ fun i ↦ by
        rw [𝒰.ι_glueMorphisms_assoc]
        exact Over.w (φ_i i)
    let φ : T ⟶ Over.mk (Module.Grassmannian.hilbToSpec R S n) := Over.homMk φ_left hφ_w
    have hφ_eq : (Module.Grassmannian.hilbFamilyToAmbient R S n).ker.comap
        ((Over.pullback fS).map φ).left = I := by
      refine ideal_eq_of_openCover_pullback_over fS T 𝒰 _ _ fun i ↦ ?_
      have hφu : u i ≫ φ = φ_i i :=
        Over.OverMorphism.ext (𝒰.ι_glueMorphisms (fun k ↦ (φ_i k).left) hglue_compat i)
      have hcomp : ((Over.pullback fS).map (u i)).left ≫ ((Over.pullback fS).map φ).left =
          ((Over.pullback fS).map (φ_i i)).left := by
        rw [← hφu, CategoryTheory.Functor.map_comp]; rfl
      rw [← comap_comp, hcomp, hφ_i i]
    exact ⟨φ, hφ_eq, fun ψ hψ ↦ unique_hilbScheme_over R S n hI hψ hφ_eq⟩

/-- The underlying scheme of `hilbPointsRepAffine R S n` is
`Module.Grassmannian.hilbScheme R S n`. -/
@[simp]
theorem hilbPointsRepAffine_scheme :
    (hilbPointsRepAffine R S n).scheme = Module.Grassmannian.hilbScheme R S n := by
  rfl

/-- Canonical `Over (Spec R)` isomorphism identifying `(hilbPointsRepAffine R S n).toBase` with
`Module.Grassmannian.hilbToSpec R S n`. -/
noncomputable def hilbPointsRepAffineIso :
    Over.mk (hilbPointsRepAffine R S n).toBase ≅
      Over.mk (Module.Grassmannian.hilbToSpec R S n) := by
  dsimp [hilbPointsRepAffine]
  exact Iso.refl _

/-- Pulling back `(hilbPointsRepAffine R S n).univIdeal` along `(hilbPointsRepAffineIso R S n).inv`
recovers `(Module.Grassmannian.hilbFamilyToAmbient R S n).ker`. -/
theorem comap_hilbPointsRepAffine_univIdeal_iso :
    (hilbPointsRepAffine R S n).univIdeal.comap
        ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map
          (hilbPointsRepAffineIso R S n).inv).left =
      (Module.Grassmannian.hilbFamilyToAmbient R S n).ker := by
  change (Module.Grassmannian.hilbFamilyToAmbient R S n).ker.comap
    ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map
      (𝟙 (Over.mk (Module.Grassmannian.hilbToSpec R S n)))).left = _
  rw [CategoryTheory.Functor.map_id, Over.id_left, Scheme.IdealSheafData.comap_id]

end AffineRep

end TauCeti.AlgebraicGeometry
