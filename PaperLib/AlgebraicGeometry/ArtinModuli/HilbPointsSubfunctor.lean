module

public import PaperLib.AlgebraicGeometry.ArtinModuli.HilbPointsAffine
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.OpenImmersion

import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.IncidenceLocus

/-!
# Open and Closed Subfunctors of the Hilbert Functor of `n` Points

Given a representing scheme `R : HilbPointsRep f n` for `Hilb^n_{X/S}`:

1. **Open subfunctor** (`hilbPointsRepOpen`): if `f : X ⟶ S` is separated and `j : U ⟶ X` is an
   open immersion, then `Hilb^n_{U/S}` is represented by an open subscheme of `R.scheme` whose
   canonical open immersion `openSubfunctorι R j` cuts out the locus where the universal length-`n`
   subscheme lies inside `U`.
2. **Closed subfunctor** (`hilbPointsRepClosed`): if `i : Y ⟶ X` is a closed immersion, then
   `Hilb^n_{Y/S}` is represented by the closed subscheme of `R.scheme` cut out by the incidence
   locus `IdealSheafData.incidenceLocus` of `Y ×_S H` and the universal length-`n` subscheme.

## Main declarations

- Base-change morphism: `pullbackMap`, `pullbackMap_fst`, `pullbackMap_snd`,
  `isPullback_pullbackMap`, `isOpenImmersion_pullbackMap`, `isClosedImmersion_pullbackMap`,
  `overPullback_map_left_pullbackMap`, `range_pullbackMap`.
- Open subfunctor: `openSubfunctorOpen`, `mem_openSubfunctorOpen_iff`,
  `range_subset_openSubfunctorOpen_iff`, `isClosedImmersion_subschemeι_comp_pullbackMap`,
  `hilbOpen_restrict`, `openSubfunctorUnivIdeal`, `openSubfunctorUnivIdeal_valid`,
  `hilbPointsRepOpen_existsUnique`, `hilbPointsRepOpen`, `openSubfunctorι`,
  `isOpenImmersion_openSubfunctorι`, `openSubfunctorι_toBase`, `range_openSubfunctorι`,
  `openSubfunctorOver`, `comap_openSubfunctorOver_univIdeal`,
  `exists_comp_openSubfunctorOver_iff`.
- Closed subfunctor: `closedSubfunctorIdeal`, `closedSubfunctorIdeal_le_ker_iff`,
  `closedSubfunctorUnivIdeal`, `closedSubfunctorUnivIdeal_valid`,
  `hilbPointsRepClosed_existsUnique`, `hilbPointsRepClosed`, `closedSubfunctorι`,
  `isClosedImmersion_closedSubfunctorι`, `closedSubfunctorι_toBase`, `closedSubfunctorOver`.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry Scheme.IdealSheafData

namespace TauCeti.AlgebraicGeometry

/-! ### 1. Base-change morphism along a morphism `g : Y ⟶ X` over `S` -/

section PullbackMap

/-- The canonical morphism `T ×_S Y ⟶ T ×_S X` induced by `g : Y ⟶ X` over `S`. -/
noncomputable def pullbackMap {X S Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ X) (T : Over S) :
    pullback T.hom (g ≫ f) ⟶ pullback T.hom f :=
  pullback.lift (pullback.fst T.hom (g ≫ f)) (pullback.snd T.hom (g ≫ f) ≫ g)
    (by rw [Category.assoc, pullback.condition])

/-- The base-change morphism `pullbackMap f g T` commutes with the first projections to `T`. -/
@[reassoc (attr := simp)]
theorem pullbackMap_fst {X S Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ X) (T : Over S) :
    pullbackMap f g T ≫ pullback.fst T.hom f = pullback.fst T.hom (g ≫ f) :=
  pullback.lift_fst _ _ _

/-- Postcomposing `pullbackMap f g T` with the second projection to `X` factors through `g`. -/
@[reassoc (attr := simp)]
theorem pullbackMap_snd {X S Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ X) (T : Over S) :
    pullbackMap f g T ≫ pullback.snd T.hom f = pullback.snd T.hom (g ≫ f) ≫ g :=
  pullback.lift_snd _ _ _

/-- `pullbackMap f g T` is the base change of `g : Y ⟶ X` along `T ×_S X ⟶ X`. -/
theorem isPullback_pullbackMap {X S Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ X) (T : Over S) :
    IsPullback (pullbackMap f g T) (pullback.snd T.hom (g ≫ f)) (pullback.snd T.hom f) g := by
  have h1 : IsPullback (pullback.fst T.hom (g ≫ f)) (pullback.snd T.hom (g ≫ f)) T.hom (g ≫ f) :=
    IsPullback.of_hasPullback T.hom (g ≫ f)
  have h2 : IsPullback (pullback.fst T.hom f) (pullback.snd T.hom f) T.hom f :=
    IsPullback.of_hasPullback T.hom f
  refine IsPullback.of_right ?_ (pullbackMap_snd f g T) h2
  simpa only [pullbackMap_fst] using h1

/-- The base change `pullbackMap f j T` of an open immersion `j : U ⟶ X` is an open immersion. -/
instance isOpenImmersion_pullbackMap {X S U : Scheme.{u}} (f : X ⟶ S) (j : U ⟶ X)
    [IsOpenImmersion j] (T : Over S) : IsOpenImmersion (pullbackMap f j T) :=
  MorphismProperty.of_isPullback (isPullback_pullbackMap f j T).flip inferInstance

/-- The base change `pullbackMap f i T` of a closed immersion `i : Y ⟶ X` is a closed immersion. -/
instance isClosedImmersion_pullbackMap {X S Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsClosedImmersion i] (T : Over S) : IsClosedImmersion (pullbackMap f i T) :=
  MorphismProperty.of_isPullback (isPullback_pullbackMap f i T).flip inferInstance

/-- Naturality of `pullbackMap f g` with respect to a morphism `φ : T' ⟶ T` in `Over S`. -/
@[reassoc]
theorem overPullback_map_left_pullbackMap {X S Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ X)
    {T' T : Over S} (φ : T' ⟶ T) :
    ((Over.pullback (g ≫ f)).map φ).left ≫ pullbackMap f g T =
      pullbackMap f g T' ≫ ((Over.pullback f).map φ).left := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullbackMap_fst, overPullback_map_left_fst, Category.assoc,
      overPullback_map_left_fst, ← Category.assoc, pullbackMap_fst]
  · simp only [Category.assoc, pullbackMap_snd, Over.pullback_map_left, pullback.lift_snd,
      pullback.lift_snd_assoc]

/-- The set-theoretic range of `pullbackMap f g T` is the preimage of `Set.range g` under the
second projection `T ×_S X ⟶ X`. -/
theorem range_pullbackMap {X S Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ X) (T : Over S) :
    Set.range (pullbackMap f g T) = pullback.snd T.hom f ⁻¹' Set.range g := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨pullback.snd T.hom (g ≫ f) z, by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullbackMap_snd]⟩
  · rintro ⟨y, hy⟩
    let hpb := isPullback_pullbackMap f g T
    obtain ⟨z, hz1, _⟩ :=
      Scheme.Pullback.exists_preimage_pullback (f := pullback.snd T.hom f) (g := g) x y hy.symm
    refine ⟨hpb.isoPullback.inv z, ?_⟩
    have hinv : hpb.isoPullback.inv ≫ pullbackMap f g T = pullback.fst (pullback.snd T.hom f) g :=
      hpb.isoPullback.inv_comp_eq.mpr hpb.isoPullback_hom_fst.symm
    rw [← Scheme.Hom.comp_apply, hinv, hz1]

end PullbackMap

/-! ### 2. Open Subfunctor Representability -/

section OpenSubfunctor

variable {X S U : Scheme.{u}} {f : X ⟶ S} {n : ℕ}

/-- The open locus in `R.scheme` over which the universal finite flat length-`n` subscheme lands
inside `Set.range j`. -/
noncomputable def openSubfunctorOpen (R : HilbPointsRep f n) (j : U ⟶ X) [IsOpenImmersion j] :
    R.scheme.Opens where
  carrier :=
    ((R.univIdeal.subschemeι ≫ pullback.fst R.toBase f) ''
      ((R.univIdeal.subschemeι ≫ pullback.snd R.toBase f) ⁻¹' (Set.range j)ᶜ))ᶜ
  is_open' := by
    have : IsFinite (R.univIdeal.subschemeι ≫ pullback.fst R.toBase f) := R.univ_valid.1
    exact ((R.univIdeal.subschemeι ≫ pullback.fst R.toBase f).isClosedMap _
      (j.isOpenEmbedding.isOpen_range.isClosed_compl.preimage
        (R.univIdeal.subschemeι ≫ pullback.snd R.toBase f).continuous)).isOpen_compl

/-- A point `h : R.scheme` lies in `openSubfunctorOpen R j` if and only if every point of the
universal subscheme over `h` maps into `Set.range j`. -/
theorem mem_openSubfunctorOpen_iff (R : HilbPointsRep f n) (j : U ⟶ X) [IsOpenImmersion j]
    (h : R.scheme) :
    h ∈ (openSubfunctorOpen R j : Set R.scheme) ↔
      ∀ z : R.univIdeal.subscheme,
        (R.univIdeal.subschemeι ≫ pullback.fst R.toBase f) z = h →
          (R.univIdeal.subschemeι ≫ pullback.snd R.toBase f) z ∈ Set.range j := by
  simp only [openSubfunctorOpen, TopologicalSpace.Opens.coe_mk, Set.mem_compl_iff, Set.mem_image,
    Set.mem_preimage, not_exists, not_and]
  exact ⟨fun H z hz ↦ by_contra fun hnj ↦ H z hnj hz, fun H z hnj hz ↦ hnj (H z hz)⟩

/-- A morphism `ψ : T ⟶ Over.mk R.toBase` lands inside `openSubfunctorOpen R j` if and only if
the corresponding pulled-back subscheme over `T` has image in `X` contained in `Set.range j`. -/
theorem range_subset_openSubfunctorOpen_iff (R : HilbPointsRep f n) (j : U ⟶ X)
    [IsOpenImmersion j] {T : Over S} (ψ : T ⟶ Over.mk R.toBase) :
    Set.range ψ.left ⊆ (openSubfunctorOpen R j : Set R.scheme) ↔
      ∀ z : (R.univIdeal.comap ((Over.pullback f).map ψ).left).subscheme,
        pullback.snd T.hom f
          ((R.univIdeal.comap ((Over.pullback f).map ψ).left).subschemeι z) ∈ Set.range j := by
  let g := ((Over.pullback f).map ψ).left
  let hpb : IsPullback
      (subschemeMap (R.univIdeal.comap g) R.univIdeal g (R.univIdeal.le_map_comap g))
      ((R.univIdeal.comap g).subschemeι ≫ pullback.fst T.hom f)
      (R.univIdeal.subschemeι ≫ pullback.fst R.toBase f) ψ.left :=
    R.univIdeal.isPullback_subschemeMap_comap (pullback.fst R.toBase f)
      (isPullback_overPullback_hilb f ψ)
  have hsnd : g ≫ pullback.snd R.toBase f = pullback.snd T.hom f :=
    pullback.lift_snd _ _ _
  have hsub_snd : ∀ z : (R.univIdeal.comap g).subscheme,
      (R.univIdeal.subschemeι ≫ pullback.snd R.toBase f)
          (subschemeMap (R.univIdeal.comap g) R.univIdeal g (R.univIdeal.le_map_comap g) z) =
        pullback.snd T.hom f ((R.univIdeal.comap g).subschemeι z) := fun z ↦ by
    rw [← Scheme.Hom.comp_apply, ← Category.assoc, subschemeMap_subschemeι, Category.assoc,
      hsnd, Scheme.Hom.comp_apply]
  constructor
  · intro hrange z
    have hmem : ψ.left (((R.univIdeal.comap g).subschemeι ≫ pullback.fst T.hom f) z) ∈
        (openSubfunctorOpen R j : Set R.scheme) := hrange ⟨_, rfl⟩
    rw [mem_openSubfunctorOpen_iff] at hmem
    rw [← hsub_snd z]
    refine hmem _ ?_
    rw [← Scheme.Hom.comp_apply, hpb.w, Scheme.Hom.comp_apply]
  · intro hsupp y hy
    rcases hy with ⟨t, rfl⟩
    rw [mem_openSubfunctorOpen_iff]
    intro z hz
    obtain ⟨w, hw1, _⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := R.univIdeal.subschemeι ≫ pullback.fst R.toBase f) (g := ψ.left) z t hz
    let z' : (R.univIdeal.comap g).subscheme := hpb.isoPullback.inv w
    have hz' : subschemeMap (R.univIdeal.comap g) R.univIdeal g
        (R.univIdeal.le_map_comap g) z' = z := by
      have hinv : hpb.isoPullback.inv ≫
            subschemeMap (R.univIdeal.comap g) R.univIdeal g (R.univIdeal.le_map_comap g) =
          pullback.fst (R.univIdeal.subschemeι ≫ pullback.fst R.toBase f) ψ.left :=
        hpb.isoPullback.inv_comp_eq.mpr hpb.isoPullback_hom_fst.symm
      rw [← Scheme.Hom.comp_apply, hinv, hw1]
    rw [← hz', hsub_snd z']
    exact hsupp z'

/-- When `f : X ⟶ S` is separated and `j : U ⟶ X` is an open immersion, composing the closed
immersion of a finite flat length-`n` subscheme over `T ×_S U` with `pullbackMap f j T` yields a
closed immersion into `T ×_S X`. -/
theorem isClosedImmersion_subschemeι_comp_pullbackMap [IsSeparated f]
    (j : U ⟶ X) [IsOpenImmersion j] {T : Over S}
    (J : (pullback T.hom (j ≫ f)).IdealSheafData) (hJ : IsFiniteFlatLengthN (j ≫ f) n J) :
    IsClosedImmersion (J.subschemeι ≫ pullbackMap f j T) := by
  have : IsFinite (J.subschemeι ≫ pullback.fst T.hom (j ≫ f)) := hJ.1
  have hfin : IsFinite ((J.subschemeι ≫ pullbackMap f j T) ≫ pullback.fst T.hom f) := by
    simpa only [Category.assoc, pullbackMap_fst] using this
  have : UniversallyClosed ((J.subschemeι ≫ pullbackMap f j T) ≫ pullback.fst T.hom f) :=
    inferInstance
  have : IsSeparated (pullback.fst T.hom f) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback T.hom f).flip inferInstance
  have : UniversallyClosed (J.subschemeι ≫ pullbackMap f j T) :=
    UniversallyClosed.of_comp_of_isSeparated (J.subschemeι ≫ pullbackMap f j T)
      (pullback.fst T.hom f)
  exact IsClosedImmersion.of_isPreimmersion _
    (J.subschemeι ≫ pullbackMap f j T).isClosedMap.isClosed_range

/-- Restricting a finite flat length-`n` ideal sheaf `I` on `T ×_S X` whose subscheme maps into
`Set.range j` along `pullbackMap f j T` preserves `IsFiniteFlatLengthN` and recovers `I` as the
kernel of the pushed-forward subscheme inclusion. -/
theorem hilbOpen_restrict (j : U ⟶ X) [IsOpenImmersion j] {T : Over S}
    (I : (pullback T.hom f).IdealSheafData) (hI : IsFiniteFlatLengthN f n I)
    (hsupp : ∀ z : I.subscheme, pullback.snd T.hom f (I.subschemeι z) ∈ Set.range j) :
    IsFiniteFlatLengthN (j ≫ f) n (I.comap (pullbackMap f j T)) ∧
      ((I.comap (pullbackMap f j T)).subschemeι ≫ pullbackMap f j T).ker = I := by
  have hrange : Set.range I.subschemeι ⊆ Set.range (pullbackMap f j T) := by
    rw [range_pullbackMap]
    rintro _ ⟨z, rfl⟩
    exact hsupp z
  let u : I.subscheme ⟶ pullback T.hom (j ≫ f) :=
    IsOpenImmersion.lift (pullbackMap f j T) I.subschemeι hrange
  have hu : u ≫ pullbackMap f j T = I.subschemeι :=
    IsOpenImmersion.lift_fac (pullbackMap f j T) I.subschemeι hrange
  have hpb : IsPullback u (𝟙 I.subscheme) (pullbackMap f j T) I.subschemeι :=
    IsOpenImmersion.isPullback_lift_id I.subschemeι (pullbackMap f j T) hrange
  have : IsClosedImmersion u := MorphismProperty.of_isPullback hpb.flip inferInstance
  have huker : u.ker = I.comap (pullbackMap f j T) := by
    rw [ker_eq_comap_of_isPullback I.subschemeι hpb, ker_subschemeι]
  have hvalid : IsFiniteFlatLengthN (j ≫ f) n (I.comap (pullbackMap f j T)) := by
    rw [← huker, isFiniteFlatLengthN_ker_iff]
    have hfst : u ≫ pullback.fst T.hom (j ≫ f) = I.subschemeι ≫ pullback.fst T.hom f := by
      rw [← pullbackMap_fst f j T, ← Category.assoc, hu]
    rw [hfst]
    exact hI
  refine ⟨hvalid, ?_⟩
  have hker_eq : (I.comap (pullbackMap f j T)).subschemeι.ker = u.ker := by
    rw [ker_subschemeι, huker]
  have : IsIso (IsClosedImmersion.lift (I.comap (pullbackMap f j T)).subschemeι u hker_eq.le) :=
    IsClosedImmersion.isIso_lift _ _ hker_eq
  let e : I.subscheme ≅ (I.comap (pullbackMap f j T)).subscheme :=
    asIso (IsClosedImmersion.lift (I.comap (pullbackMap f j T)).subschemeι u hker_eq.le)
  have he : e.hom ≫ (I.comap (pullbackMap f j T)).subschemeι = u :=
    IsClosedImmersion.lift_fac _ _ hker_eq.le
  have hcomp : e.hom ≫ ((I.comap (pullbackMap f j T)).subschemeι ≫ pullbackMap f j T) =
      I.subschemeι := by
    rw [← Category.assoc, he, hu]
  calc ((I.comap (pullbackMap f j T)).subschemeι ≫ pullbackMap f j T).ker
      = (e.hom ≫ ((I.comap (pullbackMap f j T)).subschemeι ≫ pullbackMap f j T)).ker :=
        (Scheme.Hom.ker_comp_of_isIso e.hom _).symm
    _ = I.subschemeι.ker := congrArg Scheme.Hom.ker hcomp
    _ = I := ker_subschemeι I

/-- Helper `Over S`-morphism from `(openSubfunctorOpen R j).toScheme` to `R.scheme`. -/
@[expose]
noncomputable def openSubfunctorOverAux (R : HilbPointsRep f n) (j : U ⟶ X)
    [IsOpenImmersion j] :
    Over.mk ((openSubfunctorOpen R j).ι ≫ R.toBase) ⟶ Over.mk R.toBase :=
  Over.homMk (openSubfunctorOpen R j).ι rfl

/-- The universal ideal sheaf of the open subfunctor `hilbPointsRepOpen R j`. -/
@[expose]
noncomputable def openSubfunctorUnivIdeal (R : HilbPointsRep f n) (j : U ⟶ X)
    [IsOpenImmersion j] :
    (pullback ((openSubfunctorOpen R j).ι ≫ R.toBase) (j ≫ f)).IdealSheafData :=
  (R.univIdeal.comap ((Over.pullback f).map (openSubfunctorOverAux R j)).left).comap
    (pullbackMap f j (Over.mk ((openSubfunctorOpen R j).ι ≫ R.toBase)))

/-- The universal ideal sheaf `openSubfunctorUnivIdeal R j` defines a finite flat length-`n`
subscheme over `openSubfunctorOpen R j`. -/
theorem openSubfunctorUnivIdeal_valid (R : HilbPointsRep f n) (j : U ⟶ X)
    [IsOpenImmersion j] :
    IsFiniteFlatLengthN (T := Over.mk ((openSubfunctorOpen R j).ι ≫ R.toBase)) (j ≫ f) n
      (openSubfunctorUnivIdeal R j) := by
  have hsupp : ∀ z :
      (R.univIdeal.comap ((Over.pullback f).map (openSubfunctorOverAux R j)).left).subscheme,
      pullback.snd ((openSubfunctorOpen R j).ι ≫ R.toBase) f
        ((R.univIdeal.comap ((Over.pullback f).map (openSubfunctorOverAux R j)).left).subschemeι
          z) ∈ Set.range j :=
    (range_subset_openSubfunctorOpen_iff R j (openSubfunctorOverAux R j)).mp (by
      change Set.range (openSubfunctorOpen R j).ι ⊆ _
      rw [Scheme.Opens.range_ι])
  exact (hilbOpen_restrict j _ (R.univ_valid.comap (openSubfunctorOverAux R j)) hsupp).1

/-- Universal property of the open subfunctor: when `f` is separated and `j` is an open immersion,
every finite flat length-`n` ideal sheaf `J` on `T ×_S U` is pulled back from
`openSubfunctorUnivIdeal R j` along a unique `Over S`-morphism into `openSubfunctorOpen R j`. -/
theorem hilbPointsRepOpen_existsUnique [IsSeparated f] (R : HilbPointsRep f n) (j : U ⟶ X)
    [IsOpenImmersion j] (T : Over S) (J : (pullback T.hom (j ≫ f)).IdealSheafData)
    (hJ : IsFiniteFlatLengthN (j ≫ f) n J) :
    ∃! φ : T ⟶ Over.mk ((openSubfunctorOpen R j).ι ≫ R.toBase),
      (openSubfunctorUnivIdeal R j).comap ((Over.pullback (j ≫ f)).map φ).left = J := by
  let ι_H : (openSubfunctorOpen R j).toScheme ⟶ R.scheme := (openSubfunctorOpen R j).ι
  let ι_H_over : Over.mk (ι_H ≫ R.toBase) ⟶ Over.mk R.toBase := openSubfunctorOverAux R j
  let k_T : J.subscheme ⟶ pullback T.hom f := J.subschemeι ≫ pullbackMap f j T
  have : IsClosedImmersion k_T := isClosedImmersion_subschemeι_comp_pullbackMap j J hJ
  let I : (pullback T.hom f).IdealSheafData := k_T.ker
  have hI : IsFiniteFlatLengthN f n I := by
    rw [isFiniteFlatLengthN_ker_iff k_T]
    have hfst : k_T ≫ pullback.fst T.hom f = J.subschemeι ≫ pullback.fst T.hom (j ≫ f) := by
      simp only [k_T, Category.assoc, pullbackMap_fst]
    rw [hfst]
    exact hJ
  have hI_comap : I.comap (pullbackMap f j T) = J := by
    have hsq : IsPullback J.subschemeι (𝟙 J.subscheme) (pullbackMap f j T) k_T :=
      IsPullback.of_vert_isIso_mono ⟨by simp [k_T]⟩
    rw [← ker_subschemeι J, ker_eq_comap_of_isPullback k_T hsq]
  let ψ : T ⟶ Over.mk R.toBase := R.classify I hI
  have hψ_comap : R.univIdeal.comap ((Over.pullback f).map ψ).left = I :=
    R.comap_classify I hI
  have hψ_range : Set.range ψ.left ⊆ (openSubfunctorOpen R j : Set R.scheme) := by
    rw [range_subset_openSubfunctorOpen_iff]
    have hsuppI : ∀ w : I.subscheme,
        pullback.snd T.hom f (I.subschemeι w) ∈ Set.range j := fun w ↦ by
      let e : J.subscheme ≅ I.subscheme := asIso k_T.toImage
      have he : e.hom ≫ I.subschemeι = k_T := k_T.toImage_imageι
      have hw : I.subschemeι w = k_T (e.inv w) := by
        calc I.subschemeι w = I.subschemeι ((e.inv ≫ e.hom) w) := by
              rw [Iso.inv_hom_id]; rfl
          _ = (e.hom ≫ I.subschemeι) (e.inv w) := by
              rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
          _ = k_T (e.inv w) := by rw [he]
      rw [hw, ← Scheme.Hom.comp_apply]
      change (J.subschemeι ≫ pullbackMap f j T ≫ pullback.snd T.hom f) (e.inv w) ∈ Set.range j
      rw [pullbackMap_snd, ← Category.assoc, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    rw [hψ_comap]
    exact hsuppI
  have hψ_range' : Set.range ψ.left ⊆ Set.range ι_H := by
    simpa only [ι_H, Scheme.Opens.range_ι] using hψ_range
  let φ_left : T.left ⟶ (openSubfunctorOpen R j).toScheme :=
    IsOpenImmersion.lift ι_H ψ.left hψ_range'
  have hφ_fac : φ_left ≫ ι_H = ψ.left := IsOpenImmersion.lift_fac ι_H ψ.left hψ_range'
  let φ : T ⟶ Over.mk (ι_H ≫ R.toBase) := Over.homMk φ_left (by
    change φ_left ≫ ι_H ≫ R.toBase = T.hom
    rw [← Category.assoc, hφ_fac]
    exact Over.w ψ)
  have hφ_over : φ ≫ ι_H_over = ψ := Over.OverMorphism.ext hφ_fac
  refine ⟨φ, ?_, fun φ' hφ' ↦ ?_⟩
  · have hcomp : ((Over.pullback f).map φ).left ≫ ((Over.pullback f).map ι_H_over).left =
        ((Over.pullback f).map ψ).left := by
      rw [← hφ_over, CategoryTheory.Functor.map_comp]; rfl
    calc (openSubfunctorUnivIdeal R j).comap ((Over.pullback (j ≫ f)).map φ).left
        = (R.univIdeal.comap ((Over.pullback f).map ι_H_over).left).comap
            (((Over.pullback (j ≫ f)).map φ).left ≫
              pullbackMap f j (Over.mk (ι_H ≫ R.toBase))) := (comap_comp _ _ _).symm
      _ = (R.univIdeal.comap ((Over.pullback f).map ι_H_over).left).comap
            (pullbackMap f j T ≫ ((Over.pullback f).map φ).left) := by
          rw [overPullback_map_left_pullbackMap]
      _ = R.univIdeal.comap
            ((pullbackMap f j T ≫ ((Over.pullback f).map φ).left) ≫
              ((Over.pullback f).map ι_H_over).left) := (comap_comp _ _ _).symm
      _ = R.univIdeal.comap (pullbackMap f j T ≫ ((Over.pullback f).map ψ).left) := by
          rw [Category.assoc, hcomp]
      _ = (R.univIdeal.comap ((Over.pullback f).map ψ).left).comap (pullbackMap f j T) :=
          comap_comp _ _ _
      _ = J := by rw [hψ_comap, hI_comap]
  · let ψ' : T ⟶ Over.mk R.toBase := φ' ≫ ι_H_over
    let I' : (pullback T.hom f).IdealSheafData :=
      R.univIdeal.comap ((Over.pullback f).map ψ').left
    have hcomp' : ((Over.pullback f).map φ').left ≫ ((Over.pullback f).map ι_H_over).left =
        ((Over.pullback f).map ψ').left := by
      rw [CategoryTheory.Functor.map_comp]; rfl
    have hI'_comap : I'.comap (pullbackMap f j T) = J := by
      calc I'.comap (pullbackMap f j T)
          = R.univIdeal.comap (pullbackMap f j T ≫ ((Over.pullback f).map ψ').left) :=
            (comap_comp _ _ _).symm
        _ = R.univIdeal.comap
              ((pullbackMap f j T ≫ ((Over.pullback f).map φ').left) ≫
                ((Over.pullback f).map ι_H_over).left) := by
            rw [Category.assoc, hcomp']
        _ = (R.univIdeal.comap ((Over.pullback f).map ι_H_over).left).comap
              (pullbackMap f j T ≫ ((Over.pullback f).map φ').left) := comap_comp _ _ _
        _ = (R.univIdeal.comap ((Over.pullback f).map ι_H_over).left).comap
              (((Over.pullback (j ≫ f)).map φ').left ≫
                pullbackMap f j (Over.mk (ι_H ≫ R.toBase))) := by
            rw [overPullback_map_left_pullbackMap]
        _ = (openSubfunctorUnivIdeal R j).comap ((Over.pullback (j ≫ f)).map φ').left :=
            comap_comp _ _ _
        _ = J := hφ'
    have hI'_supp : ∀ z : I'.subscheme,
        pullback.snd T.hom f (I'.subschemeι z) ∈ Set.range j :=
      (range_subset_openSubfunctorOpen_iff R j ψ').mp (by
        intro y hy
        rcases hy with ⟨t, rfl⟩
        change ι_H (φ'.left t) ∈ (openSubfunctorOpen R j : Set R.scheme)
        rw [← Scheme.Opens.range_ι]
        exact ⟨φ'.left t, rfl⟩)
    have hI'_eq : I' = I := by
      have hker := (hilbOpen_restrict j I' (R.univ_valid.comap ψ') hI'_supp).2
      rw [← hker, hI'_comap]
    have hψ'_eq : ψ' = ψ := R.classify_unique hI hI'_eq
    refine Over.OverMorphism.ext (IsOpenImmersion.lift_uniq ι_H ψ.left hψ_range' φ'.left ?_)
    exact congrArg CommaMorphism.left hψ'_eq

/-- **Open subfunctor representability**: if `f : X ⟶ S` is separated and `j : U ⟶ X` is an open
immersion, then `Hilb^n_{U/S}` is represented by the open subscheme `openSubfunctorOpen R j` of
`R.scheme`. -/
@[expose]
noncomputable def hilbPointsRepOpen [IsSeparated f] (R : HilbPointsRep f n) (j : U ⟶ X)
    [IsOpenImmersion j] : HilbPointsRep (j ≫ f) n where
  scheme := (openSubfunctorOpen R j).toScheme
  toBase := (openSubfunctorOpen R j).ι ≫ R.toBase
  univIdeal := openSubfunctorUnivIdeal R j
  univ_valid := openSubfunctorUnivIdeal_valid R j
  existsUnique := hilbPointsRepOpen_existsUnique R j

/-- The canonical open immersion `(hilbPointsRepOpen R j).scheme ⟶ R.scheme`. -/
@[expose]
noncomputable def openSubfunctorι [IsSeparated f] (R : HilbPointsRep f n) (j : U ⟶ X)
    [IsOpenImmersion j] : (hilbPointsRepOpen R j).scheme ⟶ R.scheme :=
  (openSubfunctorOpen R j).ι

/-- The canonical morphism `openSubfunctorι R j` is an open immersion. -/
instance isOpenImmersion_openSubfunctorι [IsSeparated f] (R : HilbPointsRep f n) (j : U ⟶ X)
    [IsOpenImmersion j] : IsOpenImmersion (openSubfunctorι R j) :=
  inferInstanceAs (IsOpenImmersion (openSubfunctorOpen R j).ι)

/-- The open immersion `openSubfunctorι R j` commutes with the structure morphisms to `S`. -/
@[reassoc (attr := simp)]
theorem openSubfunctorι_toBase [IsSeparated f] (R : HilbPointsRep f n) (j : U ⟶ X)
    [IsOpenImmersion j] :
    openSubfunctorι R j ≫ R.toBase = (hilbPointsRepOpen R j).toBase :=
  rfl

/-- The set-theoretic range of `openSubfunctorι R j` is `openSubfunctorOpen R j`. -/
theorem range_openSubfunctorι [IsSeparated f] (R : HilbPointsRep f n) (j : U ⟶ X)
    [IsOpenImmersion j] :
    Set.range (openSubfunctorι R j) = (openSubfunctorOpen R j : Set R.scheme) :=
  Scheme.Opens.range_ι _

/-- The canonical `Over S` morphism `(hilbPointsRepOpen R j) ⟶ R`. -/
@[expose]
noncomputable def openSubfunctorOver [IsSeparated f] (R : HilbPointsRep f n) (j : U ⟶ X)
    [IsOpenImmersion j] :
    Over.mk (hilbPointsRepOpen R j).toBase ⟶ Over.mk R.toBase :=
  openSubfunctorOverAux R j

/-- Pulling back the universal family of `R` along `openSubfunctorOver R j` and restricting to `U`
recovers the universal family of `hilbPointsRepOpen R j`. -/
theorem comap_openSubfunctorOver_univIdeal [IsSeparated f] (R : HilbPointsRep f n) (j : U ⟶ X)
    [IsOpenImmersion j] :
    (R.univIdeal.comap ((Over.pullback f).map (openSubfunctorOver R j)).left).comap
        (pullbackMap f j (Over.mk (hilbPointsRepOpen R j).toBase)) =
      (hilbPointsRepOpen R j).univIdeal :=
  rfl

/-- Characterization of the open immersion `openSubfunctorOver R j` on `T`-valued points: a
morphism `ψ : T ⟶ Over.mk R.toBase` factors through `openSubfunctorOver R j` if and only if the
corresponding length-`n` subscheme over `T` lies inside `U`. -/
theorem exists_comp_openSubfunctorOver_iff [IsSeparated f] (R : HilbPointsRep f n) (j : U ⟶ X)
    [IsOpenImmersion j] {T : Over S} (ψ : T ⟶ Over.mk R.toBase) :
    (∃ φ : T ⟶ Over.mk (hilbPointsRepOpen R j).toBase, φ ≫ openSubfunctorOver R j = ψ) ↔
      ∀ z : (R.univIdeal.comap ((Over.pullback f).map ψ).left).subscheme,
        pullback.snd T.hom f
          ((R.univIdeal.comap ((Over.pullback f).map ψ).left).subschemeι z) ∈ Set.range j := by
  rw [← range_subset_openSubfunctorOpen_iff R j ψ, ← range_openSubfunctorι R j]
  constructor
  · rintro ⟨φ, rfl⟩ _ ⟨t, rfl⟩
    exact ⟨φ.left t, rfl⟩
  · intro hsub
    refine ⟨Over.homMk (IsOpenImmersion.lift (openSubfunctorι R j) ψ.left hsub) ?_,
      Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩
    change IsOpenImmersion.lift (openSubfunctorι R j) ψ.left hsub ≫
        (openSubfunctorι R j ≫ R.toBase) = T.hom
    rw [← Category.assoc, IsOpenImmersion.lift_fac]
    exact Over.w ψ

end OpenSubfunctor

/-! ### 3. Closed Subfunctor Representability -/

section ClosedSubfunctor

variable {X S Y : Scheme.{u}} {f : X ⟶ S} {n : ℕ}

/-- The ideal sheaf on `R.scheme` cutting out the locus where the universal finite flat
length-`n` subscheme is contained in the closed subscheme `i : Y ⟶ X`. -/
noncomputable def closedSubfunctorIdeal (R : HilbPointsRep f n) (i : Y ⟶ X) :
    R.scheme.IdealSheafData :=
  have : IsFinite (R.univIdeal.subschemeι ≫ pullback.fst R.toBase f) := R.univ_valid.1
  have : Flat (R.univIdeal.subschemeι ≫ pullback.fst R.toBase f) := R.univ_valid.2.1
  have : LocallyOfFinitePresentation (R.univIdeal.subschemeι ≫ pullback.fst R.toBase f) :=
    R.univ_valid.2.2.1
  incidenceLocus (pullback.fst R.toBase f) (i.ker.comap (pullback.snd R.toBase f)) R.univIdeal

/-- A morphism `ψ : T ⟶ Over.mk R.toBase` factors through `closedSubfunctorIdeal R i`
(i.e., `closedSubfunctorIdeal R i ≤ ψ.left.ker`) if and only if the pulled-back universal
subscheme over `T` is contained in `T ×_S Y`. -/
theorem closedSubfunctorIdeal_le_ker_iff (R : HilbPointsRep f n) (i : Y ⟶ X)
    [IsClosedImmersion i] {T : Over S} (ψ : T ⟶ Over.mk R.toBase) :
    closedSubfunctorIdeal R i ≤ ψ.left.ker ↔
      (pullbackMap f i T).ker ≤ R.univIdeal.comap ((Over.pullback f).map ψ).left := by
  have : IsFinite (R.univIdeal.subschemeι ≫ pullback.fst R.toBase f) := R.univ_valid.1
  have : Flat (R.univIdeal.subschemeι ≫ pullback.fst R.toBase f) := R.univ_valid.2.1
  have : LocallyOfFinitePresentation (R.univIdeal.subschemeι ≫ pullback.fst R.toBase f) :=
    R.univ_valid.2.2.1
  have hinc :
      incidenceLocus (pullback.fst R.toBase f) (i.ker.comap (pullback.snd R.toBase f)) R.univIdeal ≤
          ψ.left.ker ↔
        (i.ker.comap (pullback.snd R.toBase f)).comap ((Over.pullback f).map ψ).left ≤
          R.univIdeal.comap ((Over.pullback f).map ψ).left :=
    incidenceLocus_le_ker_iff_of_isPullback
      (f := pullback.fst R.toBase f) (i.ker.comap (pullback.snd R.toBase f)) R.univIdeal
      (isPullback_overPullback_hilb f ψ)
  have hsnd : ((Over.pullback f).map ψ).left ≫ pullback.snd R.toBase f = pullback.snd T.hom f :=
    pullback.lift_snd _ _ _
  rw [closedSubfunctorIdeal, hinc, ← comap_comp, hsnd,
    ker_eq_comap_of_isPullback i (isPullback_pullbackMap f i T)]

private lemma isFiniteFlatLengthN_map_pullbackMap_iff (i : Y ⟶ X) [IsClosedImmersion i]
    {T : Over S} (J : (pullback T.hom (i ≫ f)).IdealSheafData) :
    IsFiniteFlatLengthN f n (J.map (pullbackMap f i T)) ↔ IsFiniteFlatLengthN (i ≫ f) n J := by
  rw [Scheme.IdealSheafData.map, isFiniteFlatLengthN_ker_iff (J.subschemeι ≫ pullbackMap f i T)]
  have hfst : (J.subschemeι ≫ pullbackMap f i T) ≫ pullback.fst T.hom f =
      J.subschemeι ≫ pullback.fst T.hom (i ≫ f) := by
    rw [Category.assoc, pullbackMap_fst]
  rw [hfst]
  rfl

/-- Helper `Over S`-morphism from `(closedSubfunctorIdeal R i).subscheme` to `R.scheme`. -/
@[expose]
noncomputable def closedSubfunctorOverAux (R : HilbPointsRep f n) (i : Y ⟶ X) :
    Over.mk ((closedSubfunctorIdeal R i).subschemeι ≫ R.toBase) ⟶ Over.mk R.toBase :=
  Over.homMk (closedSubfunctorIdeal R i).subschemeι rfl

/-- The universal ideal sheaf of the closed subfunctor `hilbPointsRepClosed R i`. -/
@[expose]
noncomputable def closedSubfunctorUnivIdeal (R : HilbPointsRep f n) (i : Y ⟶ X) :
    (pullback ((closedSubfunctorIdeal R i).subschemeι ≫ R.toBase) (i ≫ f)).IdealSheafData :=
  (R.univIdeal.comap ((Over.pullback f).map (closedSubfunctorOverAux R i)).left).comap
    (pullbackMap f i (Over.mk ((closedSubfunctorIdeal R i).subschemeι ≫ R.toBase)))

/-- The universal ideal sheaf `closedSubfunctorUnivIdeal R i` defines a finite flat length-`n`
subscheme over `(closedSubfunctorIdeal R i).subscheme`. -/
theorem closedSubfunctorUnivIdeal_valid (R : HilbPointsRep f n) (i : Y ⟶ X)
    [IsClosedImmersion i] :
    IsFiniteFlatLengthN (T := Over.mk ((closedSubfunctorIdeal R i).subschemeι ≫ R.toBase))
      (i ≫ f) n (closedSubfunctorUnivIdeal R i) := by
  have hker_le :
      (pullbackMap f i (Over.mk ((closedSubfunctorIdeal R i).subschemeι ≫ R.toBase))).ker ≤
        R.univIdeal.comap ((Over.pullback f).map (closedSubfunctorOverAux R i)).left :=
    (closedSubfunctorIdeal_le_ker_iff R i (closedSubfunctorOverAux R i)).mp
      (ker_subschemeι (closedSubfunctorIdeal R i)).ge
  refine (isFiniteFlatLengthN_map_pullbackMap_iff
    (T := Over.mk ((closedSubfunctorIdeal R i).subschemeι ≫ R.toBase)) i
    (closedSubfunctorUnivIdeal R i)).mp ?_
  dsimp only [closedSubfunctorUnivIdeal]
  rw [map_comap_of_isClosedImmersion, sup_eq_left.mpr hker_le]
  exact R.univ_valid.comap (closedSubfunctorOverAux R i)

/-- Universal property of the closed subfunctor: for a closed immersion `i : Y ⟶ X`, every finite
flat length-`n` ideal sheaf `J` on `T ×_S Y` is pulled back from `closedSubfunctorUnivIdeal R i`
along a unique `Over S`-morphism into `(closedSubfunctorIdeal R i).subscheme`. -/
theorem hilbPointsRepClosed_existsUnique (R : HilbPointsRep f n) (i : Y ⟶ X)
    [IsClosedImmersion i] (T : Over S) (J : (pullback T.hom (i ≫ f)).IdealSheafData)
    (hJ : IsFiniteFlatLengthN (i ≫ f) n J) :
    ∃! φ : T ⟶ Over.mk ((closedSubfunctorIdeal R i).subschemeι ≫ R.toBase),
      (closedSubfunctorUnivIdeal R i).comap ((Over.pullback (i ≫ f)).map φ).left = J := by
  let I_cl : R.scheme.IdealSheafData := closedSubfunctorIdeal R i
  let ι_Y : I_cl.subscheme ⟶ R.scheme := I_cl.subschemeι
  let ι_Y_over : Over.mk (ι_Y ≫ R.toBase) ⟶ Over.mk R.toBase := closedSubfunctorOverAux R i
  let I : (pullback T.hom f).IdealSheafData := J.map (pullbackMap f i T)
  have hI : IsFiniteFlatLengthN f n I :=
    (isFiniteFlatLengthN_map_pullbackMap_iff i J).mpr hJ
  have hker_le_I : (pullbackMap f i T).ker ≤ I := by
    have : (I.comap (pullbackMap f i T)).map (pullbackMap f i T) = I := by
      rw [comap_map_of_isClosedImmersion]
    rw [← this, map_comap_of_isClosedImmersion]
    exact le_sup_right
  let ψ : T ⟶ Over.mk R.toBase := R.classify I hI
  have hψ_comap : R.univIdeal.comap ((Over.pullback f).map ψ).left = I :=
    R.comap_classify I hI
  have hIcl_le : I_cl ≤ ψ.left.ker :=
    (closedSubfunctorIdeal_le_ker_iff R i ψ).mpr (hψ_comap.symm ▸ hker_le_I)
  let φ_left : T.left ⟶ I_cl.subscheme :=
    IsClosedImmersion.lift ι_Y ψ.left ((ker_subschemeι I_cl).le.trans hIcl_le)
  have hφ_fac : φ_left ≫ ι_Y = ψ.left := IsClosedImmersion.lift_fac _ _ _
  let φ : T ⟶ Over.mk (ι_Y ≫ R.toBase) := Over.homMk φ_left (by
    change φ_left ≫ ι_Y ≫ R.toBase = T.hom
    rw [← Category.assoc, hφ_fac]
    exact Over.w ψ)
  have hφ_over : φ ≫ ι_Y_over = ψ := Over.OverMorphism.ext hφ_fac
  refine ⟨φ, ?_, fun φ' hφ' ↦ ?_⟩
  · have hcomp : ((Over.pullback f).map φ).left ≫ ((Over.pullback f).map ι_Y_over).left =
        ((Over.pullback f).map ψ).left := by
      rw [← hφ_over, CategoryTheory.Functor.map_comp]; rfl
    calc (closedSubfunctorUnivIdeal R i).comap ((Over.pullback (i ≫ f)).map φ).left
        = (R.univIdeal.comap ((Over.pullback f).map ι_Y_over).left).comap
            (((Over.pullback (i ≫ f)).map φ).left ≫
              pullbackMap f i (Over.mk (ι_Y ≫ R.toBase))) := (comap_comp _ _ _).symm
      _ = (R.univIdeal.comap ((Over.pullback f).map ι_Y_over).left).comap
            (pullbackMap f i T ≫ ((Over.pullback f).map φ).left) := by
          rw [overPullback_map_left_pullbackMap]
      _ = R.univIdeal.comap
            ((pullbackMap f i T ≫ ((Over.pullback f).map φ).left) ≫
              ((Over.pullback f).map ι_Y_over).left) := (comap_comp _ _ _).symm
      _ = R.univIdeal.comap (pullbackMap f i T ≫ ((Over.pullback f).map ψ).left) := by
          rw [Category.assoc, hcomp]
      _ = (R.univIdeal.comap ((Over.pullback f).map ψ).left).comap (pullbackMap f i T) :=
          comap_comp _ _ _
      _ = J := by rw [hψ_comap, comap_map_of_isClosedImmersion]
  · let ψ' : T ⟶ Over.mk R.toBase := φ' ≫ ι_Y_over
    have hcomp' : ((Over.pullback f).map φ').left ≫ ((Over.pullback f).map ι_Y_over).left =
        ((Over.pullback f).map ψ').left := by
      rw [CategoryTheory.Functor.map_comp]; rfl
    have hker_le' : (pullbackMap f i T).ker ≤
        R.univIdeal.comap ((Over.pullback f).map ψ').left := by
      rw [← closedSubfunctorIdeal_le_ker_iff R i ψ']
      change I_cl ≤ (φ'.left ≫ ι_Y).ker
      rw [Scheme.Hom.ker_comp, le_map_iff_comap_le, ← ker_subschemeι I_cl]
      change ι_Y.ker.comap ι_Y ≤ φ'.left.ker
      rw [Scheme.Hom.comap_ker_self]
      exact bot_le
    have hI'_eq : R.univIdeal.comap ((Over.pullback f).map ψ').left = I := by
      have h1 : (R.univIdeal.comap ((Over.pullback f).map ψ').left).comap
          (pullbackMap f i T) = J := by
        calc (R.univIdeal.comap ((Over.pullback f).map ψ').left).comap (pullbackMap f i T)
            = R.univIdeal.comap (pullbackMap f i T ≫ ((Over.pullback f).map ψ').left) :=
              (comap_comp _ _ _).symm
          _ = R.univIdeal.comap
                ((pullbackMap f i T ≫ ((Over.pullback f).map φ').left) ≫
                  ((Over.pullback f).map ι_Y_over).left) := by
              rw [Category.assoc, hcomp']
          _ = (R.univIdeal.comap ((Over.pullback f).map ι_Y_over).left).comap
                (pullbackMap f i T ≫ ((Over.pullback f).map φ').left) := comap_comp _ _ _
          _ = (R.univIdeal.comap ((Over.pullback f).map ι_Y_over).left).comap
                (((Over.pullback (i ≫ f)).map φ').left ≫
                  pullbackMap f i (Over.mk (ι_Y ≫ R.toBase))) := by
              rw [overPullback_map_left_pullbackMap]
          _ = (closedSubfunctorUnivIdeal R i).comap ((Over.pullback (i ≫ f)).map φ').left :=
              comap_comp _ _ _
          _ = J := hφ'
      have h2 := congrArg (Scheme.IdealSheafData.map · (pullbackMap f i T)) h1
      rw [map_comap_of_isClosedImmersion, sup_eq_left.mpr hker_le'] at h2
      exact h2
    have hψ'_eq : ψ' = ψ := R.classify_unique hI hI'_eq
    refine Over.OverMorphism.ext ?_
    rw [← cancel_mono ι_Y]
    change φ'.left ≫ ι_Y = φ_left ≫ ι_Y
    rw [hφ_fac]
    exact congrArg CommaMorphism.left hψ'_eq

/-- **Closed subfunctor representability**: if `i : Y ⟶ X` is a closed immersion, then
`Hilb^n_{Y/S}` is represented by the closed subscheme `(closedSubfunctorIdeal R i).subscheme` of
`R.scheme`. -/
@[expose]
noncomputable def hilbPointsRepClosed (R : HilbPointsRep f n) (i : Y ⟶ X)
    [IsClosedImmersion i] : HilbPointsRep (i ≫ f) n where
  scheme := (closedSubfunctorIdeal R i).subscheme
  toBase := (closedSubfunctorIdeal R i).subschemeι ≫ R.toBase
  univIdeal := closedSubfunctorUnivIdeal R i
  univ_valid := closedSubfunctorUnivIdeal_valid R i
  existsUnique := hilbPointsRepClosed_existsUnique R i

/-- The canonical closed immersion `(hilbPointsRepClosed R i).scheme ⟶ R.scheme`. -/
@[expose]
noncomputable def closedSubfunctorι (R : HilbPointsRep f n) (i : Y ⟶ X)
    [IsClosedImmersion i] : (hilbPointsRepClosed R i).scheme ⟶ R.scheme :=
  (closedSubfunctorIdeal R i).subschemeι

/-- The canonical morphism `closedSubfunctorι R i` is a closed immersion. -/
instance isClosedImmersion_closedSubfunctorι (R : HilbPointsRep f n) (i : Y ⟶ X)
    [IsClosedImmersion i] : IsClosedImmersion (closedSubfunctorι R i) :=
  inferInstanceAs (IsClosedImmersion (closedSubfunctorIdeal R i).subschemeι)

/-- The closed immersion `closedSubfunctorι R i` commutes with the structure morphisms to `S`. -/
@[reassoc (attr := simp)]
theorem closedSubfunctorι_toBase (R : HilbPointsRep f n) (i : Y ⟶ X)
    [IsClosedImmersion i] :
    closedSubfunctorι R i ≫ R.toBase = (hilbPointsRepClosed R i).toBase :=
  rfl

/-- The canonical `Over S` morphism `(hilbPointsRepClosed R i) ⟶ R`. -/
@[expose]
noncomputable def closedSubfunctorOver (R : HilbPointsRep f n) (i : Y ⟶ X)
    [IsClosedImmersion i] :
    Over.mk (hilbPointsRepClosed R i).toBase ⟶ Over.mk R.toBase :=
  closedSubfunctorOverAux R i

end ClosedSubfunctor

end TauCeti.AlgebraicGeometry
