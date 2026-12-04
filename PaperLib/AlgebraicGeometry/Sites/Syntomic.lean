module

public import PaperLib.RingTheory.RingHom.Syntomic
public import PaperLib.RingTheory.Syntomic.CompleteIntersection.Basic
public import PaperLib.RingTheory.Syntomic.CompleteIntersection.MiracleFlatness
public import PaperLib.RingTheory.Syntomic.CompleteIntersection.Quotient
public import PaperLib.RingTheory.Syntomic.CompleteIntersection.Witnesses
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Basic
public import TauCeti.AlgebraicGeometry.Sites.Nisnevich.Basic

import Mathlib.Algebra.Field.ULift
import Mathlib.FieldTheory.RatFunc.Degree
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SeparablePoint
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Smooth
import TauCeti.RingTheory.Etale.AdjoinRoot

/-!
# Unindexed Syntomic Morphisms, Big Scheme Topologies, and Smooth-Étale Coincidence

Building on `RingHom.IsStandardSyntomic`, `RingHom.IsSyntomic`
(`PaperLib.RingTheory.Syntomic.Basic` and `PaperLib.RingTheory.RingHom.Syntomic`), and
`Polynomial.Monic.isStandardSyntomicOfRelativeDimension_adjoinRoot`
(`PaperLib.RingTheory.Syntomic.CompleteIntersection`), this module develops unindexed syntomic
scheme morphisms, constructs the big smooth, syntomic, and fppf pretopologies and Grothendieck
topologies on `Scheme.{u}`, proves the complete big-topology comparison hierarchy and
subcanonicality, establishes étale-local sections of smooth morphisms to deduce
`smoothTopology = etaleTopology`, and exhibits explicit affine coverings strictly separating
`nisnevichTopology < etaleTopology < syntomicTopology`.

## Main declarations

- `Polynomial.Monic.faithfullyFlat_adjoinRoot`, `Polynomial.Monic.surjective_specMap_adjoinRoot`:
  monic quotients `AdjoinRoot f` are faithfully flat and surjective on `Spec` for `0 < natDegree`.
- `AlgebraicGeometry.Syntomic`, `AlgebraicGeometry.syntomic_SpecMap_iff`,
  `AlgebraicGeometry.Syntomic.of_syntomicOfRelativeDimension`,
  `AlgebraicGeometry.syntomic_iff_forall_exists_opens_syntomicOfRelativeDimension`,
  `AlgebraicGeometry.syntomic_and_not_smooth_specMap_dualNumber_rat`,
  `AlgebraicGeometry.not_flat_and_not_syntomic_specMap_reduction_dualNumber_rat`: unindexed
  syntomic morphisms of schemes, `HasRingHomProperty @Syntomic RingHom.IsSyntomic`, permanence
  instances, and `[Nontrivial]` witnesses over `ℚ`.
- `AlgebraicGeometry.Scheme.smoothPrecoverage`, `AlgebraicGeometry.Scheme.smoothPretopology`,
  `AlgebraicGeometry.Scheme.smoothTopology`, `AlgebraicGeometry.Scheme.syntomicPrecoverage`,
  `AlgebraicGeometry.Scheme.syntomicPretopology`, `AlgebraicGeometry.Scheme.syntomicTopology`,
  `AlgebraicGeometry.Scheme.fppfPretopology`,
  `AlgebraicGeometry.Scheme.zariski_le_nisnevich_le_etale_le_smooth_le_syntomic_le_fppf_le_fpqc`:
  big smooth, syntomic, and fppf pretopologies/topologies, comparison chain, and subcanonicality.
- `AlgebraicGeometry.Scheme.exists_etale_comp_mem_range_of_smooth`,
  `AlgebraicGeometry.Scheme.smoothTopology_eq_etaleTopology`,
  `AlgebraicGeometry.Scheme.generate_specMap_X_sq_add_one_mem_etale_and_notMem_nisnevich`,
  `AlgebraicGeometry.Scheme.nisnevichTopology_lt_etaleTopology`, `RatFunc.not_isSquare_X`,
  `RatFunc.not_isSquare_algebraMap_X_of_isSeparable`, `RatFunc.sq_ne_algebraMap_X_of_isSeparable`,
  `AlgebraicGeometry.Scheme.Hom.not_isSquare_appTop_ratFunc_X_of_etale`,
  `AlgebraicGeometry.Scheme.generate_specMap_X_sq_sub_X_mem_syntomic_and_notMem_etale`,
  `AlgebraicGeometry.Scheme.etaleTopology_lt_syntomicTopology`,
  `AlgebraicGeometry.Scheme.smoothTopology_lt_syntomicTopology`: étale-local sections of smooth
  morphisms, `smoothTopology = etaleTopology`, and strict separation witnesses.
-/

@[expose] public section

open Polynomial CategoryTheory Limits AlgebraicGeometry TensorProduct

universe u v

/-! ### 1. Monic Polynomial Quotients -/

namespace Polynomial

variable {R : Type u} [CommRing R] {f : R[X]}

/-- For any monic `f : R[X]` with `0 < f.natDegree`, `AdjoinRoot f` is faithfully flat over `R`. -/
theorem Monic.faithfullyFlat_adjoinRoot (hf : f.Monic) (hd : 0 < f.natDegree) :
    Module.FaithfullyFlat R (AdjoinRoot f) := by
  let pb := AdjoinRoot.powerBasis' hf
  have : Module.Free R (AdjoinRoot f) := Module.Free.of_basis pb.basis
  rw [Module.FaithfullyFlat.iff_flat_and_proper_ideal]
  refine ⟨inferInstance, fun I hI htop ↦ hI ?_⟩
  let i₀ : Fin pb.dim := ⟨0, by rwa [AdjoinRoot.powerBasis'_dim]⟩
  let π : AdjoinRoot f →ₗ[R] R := pb.basis.coord i₀
  have hπ1 : π 1 = 1 := by
    have hb₀ : pb.basis i₀ = 1 := by rw [PowerBasis.basis_eq_pow, Fin.val_mk, pow_zero]
    rw [← hb₀, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  have hle : I • (⊤ : Submodule R (AdjoinRoot f)) ≤ Submodule.comap π (I.restrictScalars R) :=
    Submodule.smul_le.mpr fun r hr m _ ↦ by
      change π (r • m) ∈ I; rw [map_smul, smul_eq_mul]; exact I.mul_mem_right _ hr
  exact (Ideal.eq_top_iff_one I).mpr (hπ1 ▸ hle (htop.symm ▸ trivial))

/-- For any monic `f : R[X]` with `0 < f.natDegree`, `Spec (AdjoinRoot f) ⟶ Spec R` is
surjective. -/
theorem Monic.surjective_specMap_adjoinRoot (hf : f.Monic) (hd : 0 < f.natDegree) :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot f)))) := by
  have : Module.FaithfullyFlat R (AdjoinRoot f) := hf.faithfullyFlat_adjoinRoot hd
  exact ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap R (AdjoinRoot f)))).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)).2

end Polynomial

/-! ### 2. Unindexed Syntomic Morphisms of Schemes and Dual-Number Witnesses -/

namespace AlgebraicGeometry

/-- A morphism of schemes `f : X ⟶ Y` is **syntomic** if every `x : X` admits affine open charts
`U` of `f x` and `V ≤ f ⁻¹ᵁ U` of `x` on which `f` is standard syntomic of some dimension `n`. -/
@[mk_iff]
class Syntomic {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop where
  /-- Local existence of a standard syntomic affine chart around each point of the source. -/
  exists_isStandardSyntomicOfRelativeDimension (x : X) :
    ∃ (U : Y.affineOpens) (V : X.affineOpens) (_ : x ∈ V.1) (e : V.1 ≤ f ⁻¹ᵁ U.1) (n : ℕ),
      TauCeti.IsStandardSyntomicOfRelativeDimension n (f.appLE U V e).hom

/-- `Syntomic` corresponds on affine charts to `RingHom.IsSyntomic`. -/
instance : HasRingHomProperty @Syntomic.{u} (@RingHom.IsSyntomic.{u, u}) :=
  @HasRingHomProperty.copy.{u} @Syntomic.{u}
    (fun {R S : Type u} [CommRing R] [CommRing S] f ↦
      RingHom.Locally (@RingHom.IsStandardSyntomic.{u, u}) f)
    (HasRingHomProperty.locally_of_iff RingHom.isStandardSyntomic_localizationPreserves.away
      RingHom.isStandardSyntomic_stableUnderCompositionWithLocalizationAway fun f ↦
      (syntomic_iff f).trans <| forall_congr' fun _ ↦ exists_congr fun _ ↦
        exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
          ⟨fun ⟨_, hn⟩ ↦ .of_isStandardSyntomicOfRelativeDimension hn,
            (RingHom.isStandardSyntomic_iff_exists _).mp⟩)
    @Syntomic.{u} (@RingHom.IsSyntomic.{u, u}) rfl fun _ ↦
      (RingHom.isSyntomic_iff_locally _).symm

/-- On affine schemes, `Spec.map φ` is syntomic iff the ring homomorphism `φ.hom` is syntomic. -/
@[simp, grind =]
theorem syntomic_SpecMap_iff {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    Syntomic (Spec.map φ) ↔ φ.hom.IsSyntomic :=
  HasRingHomProperty.Spec_iff

/-- Every scheme morphism syntomic of fixed relative dimension `n` is syntomic. -/
theorem Syntomic.of_syntomicOfRelativeDimension {X Y : Scheme.{u}} {f : X ⟶ Y} (n : ℕ)
    [hf : TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension n f] : Syntomic f where
  exists_isStandardSyntomicOfRelativeDimension x :=
    let ⟨U, V, hx, e, h⟩ := hf.exists_isStandardSyntomicOfRelativeDimension x; ⟨U, V, hx, e, n, h⟩

/-- Every smooth morphism of schemes (hence every étale morphism and open immersion) is syntomic. -/
instance (priority := 900) {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] : Syntomic f where
  exists_isStandardSyntomicOfRelativeDimension x :=
    let ⟨U, hU, V, hV, hx, e, hf⟩ := Smooth.exists_isStandardSmooth f x
    let ⟨n, hn⟩ := (RingHom.isStandardSyntomic_iff_exists _).mp
      (RingHom.IsStandardSmooth.isStandardSyntomic hf)
    ⟨⟨U, hU⟩, ⟨V, hV⟩, hx, e, n, hn⟩

/-- `Syntomic` respects scheme isomorphisms. -/
instance : MorphismProperty.RespectsIso @Syntomic.{u} :=
  HasRingHomProperty.eq_affineLocally (P := @Syntomic) ▸
    affineLocally_respectsIso _ RingHom.isSyntomic_propertyIsLocal.respectsIso

/-- `Syntomic` is Zariski-local on the source. -/
instance : IsZariskiLocalAtSource @Syntomic.{u} :=
  HasRingHomProperty.instIsZariskiLocalAtSource (P := @Syntomic) (Q := RingHom.IsSyntomic)

/-- `Syntomic` is Zariski-local on the target. -/
instance : IsZariskiLocalAtTarget @Syntomic.{u} :=
  HasRingHomProperty.instIsZariskiLocalAtTarget (@Syntomic) (Q := RingHom.IsSyntomic)

/-- `Syntomic` is stable under arbitrary base change in `Scheme`. -/
instance : MorphismProperty.IsStableUnderBaseChange @Syntomic.{u} :=
  HasRingHomProperty.isStableUnderBaseChange RingHom.isSyntomic_isStableUnderBaseChange

/-- `Syntomic` is stable under composition of scheme morphisms. -/
instance : MorphismProperty.IsStableUnderComposition @Syntomic.{u} :=
  HasRingHomProperty.stableUnderComposition RingHom.isSyntomic_stableUnderComposition

/-- `Syntomic` is a multiplicative morphism property on `Scheme`. -/
instance : MorphismProperty.IsMultiplicative @Syntomic.{u} where
  id_mem _ := inferInstance

/-- The composite of two syntomic morphisms is syntomic. -/
instance syntomic_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Syntomic f] [Syntomic g] :
    Syntomic (f ≫ g) := MorphismProperty.comp_mem _ f g ‹Syntomic f› ‹Syntomic g›

/-- Base change of a syntomic morphism along `pullback.fst` is syntomic. -/
instance {X Y S : Scheme.{u}} (g : X ⟶ S) (h : Y ⟶ S) [Syntomic h] : Syntomic (pullback.fst g h) :=
  let := MorphismProperty.instIsStableUnderBaseChangeAlongOfIsStableUnderBaseChange @Syntomic g
  MorphismProperty.pullback_fst (P := @Syntomic) g h inferInstance

/-- Base change of a syntomic morphism along `pullback.snd` is syntomic. -/
instance {X Y S : Scheme.{u}} (g : X ⟶ S) (h : Y ⟶ S) [Syntomic g] : Syntomic (pullback.snd g h) :=
  let := MorphismProperty.instIsStableUnderBaseChangeAlongOfIsStableUnderBaseChange @Syntomic h
  MorphismProperty.pullback_snd (P := @Syntomic) g h inferInstance

/-- Every syntomic morphism of schemes is flat. -/
instance (priority := low) {X Y : Scheme.{u}} (f : X ⟶ Y) [Syntomic f] : Flat f :=
  (HasRingHomProperty.iff_appLE (P := @Flat)).mpr fun U V e ↦
    RingHom.IsSyntomic.flat ((HasRingHomProperty.iff_appLE (P := @Syntomic)).mp ‹Syntomic f› U V e)

/-- Every syntomic morphism of schemes is locally of finite presentation. -/
instance (priority := low) {X Y : Scheme.{u}} (f : X ⟶ Y) [Syntomic f] :
    LocallyOfFinitePresentation f :=
  (HasRingHomProperty.iff_appLE (P := @LocallyOfFinitePresentation)).mpr fun U V e ↦
    RingHom.IsSyntomic.finitePresentation
      ((HasRingHomProperty.iff_appLE (P := @Syntomic)).mp ‹Syntomic f› U V e)

/-- A morphism `f : X ⟶ Y` is syntomic iff every `x : X` has an open neighborhood `W` on which
`W.ι ≫ f` is syntomic of fixed relative dimension `n`. -/
theorem syntomic_iff_forall_exists_opens_syntomicOfRelativeDimension {X Y : Scheme.{u}}
    (f : X ⟶ Y) : Syntomic f ↔ ∀ x : X, ∃ (W : X.Opens) (_ : x ∈ W) (n : ℕ),
      TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension n (W.ι ≫ f) := by
  refine ⟨fun hf x ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨U, V, hx, e, n, hstd⟩ := hf.exists_isStandardSyntomicOfRelativeDimension x
    refine ⟨V.1, hx, n, ?_⟩; rw [← f.resLE_comp_ι e]
    have : IsAffine U.1.toScheme := U.2; have : IsAffine V.1.toScheme := V.2
    have : TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension n (f.resLE U.1 V.1 e) :=
      (HasRingHomProperty.iff_of_isAffine
        (P := @TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension n)).mpr <|
        RingHom.locally_of (TauCeti.isStandardSyntomicOfRelativeDimension_respectsIso n) _
          (((TauCeti.isStandardSyntomicOfRelativeDimension_respectsIso n).arrow_mk_iso_iff
            (arrowResLEAppIso f U.1 V.1 e)).mpr hstd)
    simpa using (inferInstance : TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension (n + 0)
      (f.resLE U.1 V.1 e ≫ U.1.ι))
  · choose W hxW n hn using h
    exact IsZariskiLocalAtSource.of_iSup_eq_top W
      (eq_top_iff.mpr fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxW x⟩)
      fun x ↦ have := hn x; Syntomic.of_syntomicOfRelativeDimension (n x)

private lemma root_X_sq_rat_ne_zero : AdjoinRoot.root (X ^ 2 : ℚ[X]) ≠ 0 := fun h ↦ by
  have hdeg := Polynomial.natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp h) X_ne_zero; simp at hdeg

/-- The dual-number algebra `ℚ[X] / (X^2)` is a nontrivial commutative ring. -/
scoped instance nontrivial_adjoinRoot_X_sq_rat : Nontrivial (AdjoinRoot (X ^ 2 : ℚ[X])) :=
  ⟨⟨AdjoinRoot.root (X ^ 2 : ℚ[X]), 0, root_X_sq_rat_ne_zero⟩⟩

/-- Over `ℚ`, `Spec (ℚ[X] / (X^2)) ⟶ Spec ℚ` is syntomic of relative dimension `0` and surjective,
yet neither smooth nor étale. -/
theorem syntomic_and_not_smooth_specMap_dualNumber_rat :
    let π := Spec.map (CommRingCat.ofHom (algebraMap ℚ (AdjoinRoot (X ^ 2 : ℚ[X]))))
    TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 0 π ∧ Syntomic π ∧ Surjective π ∧
      ¬ Smooth π ∧ ¬ Etale π := by
  intro π; have hmonic : (X ^ 2 : ℚ[X]).Monic := monic_X_pow 2
  have : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 0 ℚ (AdjoinRoot (X ^ 2 : ℚ[X])) :=
    hmonic.isStandardSyntomicOfRelativeDimension_adjoinRoot
  have hnsmooth : ¬ Smooth π := fun hsm ↦ by
    have : Algebra.Smooth ℚ (AdjoinRoot (X ^ 2 : ℚ[X])) :=
      RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hsm)
    have : _root_.IsReduced (AdjoinRoot (X ^ 2 : ℚ[X])) := TauCeti.isReduced_of_smooth ℚ _
    exact root_X_sq_rat_ne_zero (IsReduced.eq_zero _
      ⟨2, by rw [AdjoinRoot.root, ← map_pow, AdjoinRoot.mk_self]⟩)
  exact ⟨inferInstance, Syntomic.of_syntomicOfRelativeDimension 0,
    hmonic.surjective_specMap_adjoinRoot (by simp), hnsmooth,
    fun het ↦ hnsmooth (have := het; inferInstance)⟩

/-- Over `ℚ`, the reduction closed immersion `Spec ℚ ⟶ Spec (ℚ[X] / (X^2))` (`X ↦ 0`) is a closed
immersion, locally of finite presentation, and surjective, yet neither flat nor syntomic. -/
theorem not_flat_and_not_syntomic_specMap_reduction_dualNumber_rat :
    let aug : AdjoinRoot (X ^ 2 : ℚ[X]) →+* ℚ := AdjoinRoot.lift (RingHom.id ℚ) 0 (by simp)
    let ι := Spec.map (CommRingCat.ofHom aug)
    IsClosedImmersion ι ∧ LocallyOfFinitePresentation ι ∧ Surjective ι ∧
      ¬ Flat ι ∧ ¬ Syntomic ι := by
  intro aug ι
  have haug_surj : Function.Surjective aug := fun q ↦ ⟨algebraMap ℚ _ q, AdjoinRoot.lift_of _⟩
  have : Module.Finite ℚ (AdjoinRoot (X ^ 2 : ℚ[X])) :=
    (AdjoinRoot.powerBasis' (monic_X_pow 2)).finite
  have : IsNoetherianRing (AdjoinRoot (X ^ 2 : ℚ[X])) := Algebra.FiniteType.isNoetherianRing ℚ _
  have hsurj : Surjective ι := ⟨fun P ↦ ⟨⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext <| by
    change Ideal.comap aug ⊥ = P.asIdeal; rw [← RingHom.ker_eq_comap_bot]
    refine (RingHom.ker_isMaximal_of_surjective aug haug_surj).eq_of_le P.isPrime.ne_top
      fun z hz ↦ ?_
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    dsimp only [aug] at hz; rw [RingHom.mem_ker, AdjoinRoot.lift_mk, eval₂_id] at hz
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hz; rw [C_0, sub_zero]
    have hsq : (AdjoinRoot.mk (X ^ 2 : ℚ[X]) (X * q)) ^ 2 = 0 := by
      rw [← map_pow, mul_pow, AdjoinRoot.mk_eq_zero]; exact dvd_mul_right (X ^ 2 : ℚ[X]) (q ^ 2)
    exact P.isPrime.mem_of_pow_mem 2 (hsq ▸ P.asIdeal.zero_mem)⟩⟩
  have hnflat : ¬ Flat ι := fun hfl ↦ by
    let : Algebra (AdjoinRoot (X ^ 2 : ℚ[X])) ℚ := aug.toAlgebra
    have : Module.FaithfullyFlat (AdjoinRoot (X ^ 2 : ℚ[X])) ℚ :=
      (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom aug)).mp ⟨hfl, hsurj⟩
    refine root_X_sq_rat_ne_zero (FaithfulSMul.algebraMap_injective _ ℚ ?_)
    change aug (AdjoinRoot.root (X ^ 2 : ℚ[X])) = aug 0; simp [aug]
  exact ⟨IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom aug) haug_surj,
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
      (RingHom.FinitePresentation.of_surjective aug haug_surj (IsNoetherian.noetherian _)),
    hsurj, hnflat, fun hsyn ↦ hnflat (have := hsyn; inferInstance)⟩

/-! ### 3. Smooth, Syntomic, and fppf Pretopologies, Topologies, and Hierarchy -/

/-- `Smooth` is a multiplicative morphism property on `Scheme`. -/
instance : MorphismProperty.IsMultiplicative @Smooth.{u} where
  id_mem _ := inferInstance

/-- `LocallyOfFinitePresentation` is a multiplicative morphism property on `Scheme`. -/
instance : MorphismProperty.IsMultiplicative @LocallyOfFinitePresentation.{u} where
  id_mem _ := inferInstance

namespace Scheme

/-- The smooth precoverage on `Scheme.{u}` of jointly surjective smooth families. -/
def smoothPrecoverage : Precoverage Scheme.{u} := precoverage @Smooth

/-- Definitional equality expressing `Scheme.smoothPrecoverage` as `precoverage @Smooth`. -/
theorem smoothPrecoverage_def : smoothPrecoverage.{u} = precoverage @Smooth := rfl

/-- A family `Presieve.ofArrows X f` lies in `smoothPrecoverage S` iff it is jointly surjective
and each `f i` is smooth. -/
@[grind =]
theorem ofArrows_mem_smoothPrecoverage_iff {S : Scheme.{u}} {ι : Type*} {X : ι → Scheme.{u}}
    {f : ∀ i, X i ⟶ S} : Presieve.ofArrows X f ∈ smoothPrecoverage S ↔
      (∀ x, ∃ i, x ∈ Set.range (f i)) ∧ ∀ i, Smooth (f i) := ofArrows_mem_precoverage_iff @Smooth

/-- A singleton presieve `Presieve.singleton f` lies in `smoothPrecoverage S` iff `f` is surjective
on underlying spaces and smooth. -/
@[simp, grind =]
theorem singleton_mem_smoothPrecoverage_iff {X S : Scheme.{u}} (f : X ⟶ S) :
    Presieve.singleton f ∈ smoothPrecoverage S ↔ Function.Surjective f.base ∧ Smooth f :=
  singleton_mem_precoverage_iff @Smooth f

/-- The smooth pretopology on `Scheme.{u}` of jointly surjective smooth families. -/
def smoothPretopology : Pretopology Scheme.{u} := pretopology @Smooth

/-- Definitional equality expressing `Scheme.smoothPretopology` as `pretopology @Smooth`. -/
theorem smoothPretopology_def : smoothPretopology.{u} = pretopology @Smooth := rfl

/-- The big smooth Grothendieck topology on `Scheme.{u}`. -/
abbrev smoothTopology : GrothendieckTopology Scheme.{u} := grothendieckTopology @Smooth

/-- Definitional equality expressing `Scheme.smoothTopology` as `grothendieckTopology @Smooth`. -/
theorem smoothTopology_def : smoothTopology.{u} = grothendieckTopology @Smooth := rfl

/-- `Scheme.smoothTopology` coincides with the topology generated by `Scheme.smoothPretopology`. -/
theorem smoothTopology_eq_toGrothendieck :
    smoothTopology.{u} = smoothPretopology.{u}.toGrothendieck :=
  (grothendieckTopology_eq_inf (@Smooth : MorphismProperty Scheme.{u})).trans <|
    congrArg Pretopology.toGrothendieck (pretopology_eq_inf (@Smooth : MorphismProperty _)).symm

/-- The syntomic precoverage on `Scheme.{u}` of jointly surjective syntomic families. -/
def syntomicPrecoverage : Precoverage Scheme.{u} := precoverage @Syntomic

/-- Definitional equality expressing `Scheme.syntomicPrecoverage` as `precoverage @Syntomic`. -/
theorem syntomicPrecoverage_def : syntomicPrecoverage.{u} = precoverage @Syntomic := rfl

/-- A family `Presieve.ofArrows X f` lies in `syntomicPrecoverage S` iff it is jointly surjective
and each `f i` is syntomic. -/
@[grind =]
theorem ofArrows_mem_syntomicPrecoverage_iff {S : Scheme.{u}} {ι : Type*} {X : ι → Scheme.{u}}
    {f : ∀ i, X i ⟶ S} : Presieve.ofArrows X f ∈ syntomicPrecoverage S ↔
      (∀ x, ∃ i, x ∈ Set.range (f i)) ∧ ∀ i, Syntomic (f i) :=
  ofArrows_mem_precoverage_iff @Syntomic

/-- A singleton presieve `Presieve.singleton f` lies in `syntomicPrecoverage S` iff `f` is
surjective on underlying spaces and syntomic. -/
@[simp, grind =]
theorem singleton_mem_syntomicPrecoverage_iff {X S : Scheme.{u}} (f : X ⟶ S) :
    Presieve.singleton f ∈ syntomicPrecoverage S ↔ Function.Surjective f.base ∧ Syntomic f :=
  singleton_mem_precoverage_iff @Syntomic f

/-- The syntomic pretopology on `Scheme.{u}` of jointly surjective syntomic families. -/
def syntomicPretopology : Pretopology Scheme.{u} := pretopology @Syntomic

/-- Definitional equality expressing `Scheme.syntomicPretopology` as `pretopology @Syntomic`. -/
theorem syntomicPretopology_def : syntomicPretopology.{u} = pretopology @Syntomic := rfl

/-- The big syntomic Grothendieck topology on `Scheme.{u}`. -/
abbrev syntomicTopology : GrothendieckTopology Scheme.{u} := grothendieckTopology @Syntomic

/-- Definitional equality expressing `Scheme.syntomicTopology` as
`grothendieckTopology @Syntomic`. -/
theorem syntomicTopology_def : syntomicTopology.{u} = grothendieckTopology @Syntomic := rfl

/-- `Scheme.syntomicTopology` coincides with the topology generated by `syntomicPretopology`. -/
theorem syntomicTopology_eq_toGrothendieck :
    syntomicTopology.{u} = syntomicPretopology.{u}.toGrothendieck :=
  (grothendieckTopology_eq_inf (@Syntomic : MorphismProperty Scheme.{u})).trans <|
    congrArg Pretopology.toGrothendieck (pretopology_eq_inf (@Syntomic : MorphismProperty _)).symm

/-- The fppf pretopology on `Scheme.{u}` of jointly surjective flat finitely presented families. -/
def fppfPretopology : Pretopology Scheme.{u} :=
  @pretopology ((@Flat : MorphismProperty Scheme.{u}) ⊓
    (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}))
    MorphismProperty.IsStableUnderBaseChange.inf MorphismProperty.IsMultiplicative.inf

/-- Definitional equality expressing `Scheme.fppfPretopology` as the `pretopology` of
`@Flat ⊓ @LocallyOfFinitePresentation`. -/
theorem fppfPretopology_def : fppfPretopology.{u} = @pretopology
    ((@Flat : MorphismProperty Scheme.{u}) ⊓ (@LocallyOfFinitePresentation : MorphismProperty _))
    MorphismProperty.IsStableUnderBaseChange.inf MorphismProperty.IsMultiplicative.inf := rfl

/-- `Scheme.fppfTopology` equals `grothendieckTopology (@Flat ⊓ @LocallyOfFinitePresentation)`. -/
theorem fppfTopology_eq_grothendieckTopology :
    fppfTopology.{u} = grothendieckTopology (@Flat ⊓ @LocallyOfFinitePresentation) := rfl

/-- `Scheme.fppfTopology` coincides with the topology generated by `Scheme.fppfPretopology`. -/
theorem fppfTopology_eq_toGrothendieck_fppfPretopology :
    fppfTopology.{u} = fppfPretopology.{u}.toGrothendieck :=
  (@grothendieckTopology_eq_inf ((@Flat : MorphismProperty Scheme.{u}) ⊓
    (@LocallyOfFinitePresentation : MorphismProperty _))
    MorphismProperty.IsStableUnderBaseChange.inf MorphismProperty.IsMultiplicative.inf).trans
    (congrArg Pretopology.toGrothendieck (@pretopology_eq_inf
      ((@Flat : MorphismProperty Scheme.{u}) ⊓ (@LocallyOfFinitePresentation : MorphismProperty _))
      MorphismProperty.IsStableUnderBaseChange.inf MorphismProperty.IsMultiplicative.inf).symm)

/-- Every étale covering family is a smooth covering family. -/
theorem etalePrecoverage_le_smoothPrecoverage : etalePrecoverage.{u} ≤ smoothPrecoverage.{u} :=
  precoverage_mono fun _ _ _ _ ↦ inferInstance

/-- Every smooth covering family is a syntomic covering family. -/
theorem smoothPrecoverage_le_syntomicPrecoverage :
    smoothPrecoverage.{u} ≤ syntomicPrecoverage.{u} := precoverage_mono fun _ _ _ _ ↦ inferInstance

/-- Every syntomic covering family is an fppf covering family. -/
theorem syntomicPrecoverage_le_fppfPrecoverage : syntomicPrecoverage.{u} ≤ fppfPrecoverage.{u} :=
  precoverage_mono fun _ _ f hf ↦ by have : Syntomic f := hf; exact ⟨inferInstance, inferInstance⟩

/-- Every étale covering family is an fppf covering family. -/
theorem etalePrecoverage_le_fppfPrecoverage : etalePrecoverage.{u} ≤ fppfPrecoverage.{u} :=
  etalePrecoverage_le_smoothPrecoverage.trans
    (smoothPrecoverage_le_syntomicPrecoverage.trans syntomicPrecoverage_le_fppfPrecoverage)

/-- The big étale topology is coarser than or equal to the big smooth topology. -/
theorem etaleTopology_le_smoothTopology : etaleTopology.{u} ≤ smoothTopology.{u} :=
  Precoverage.toGrothendieck_mono etalePrecoverage_le_smoothPrecoverage

/-- The big smooth topology is coarser than or equal to the big syntomic topology. -/
theorem smoothTopology_le_syntomicTopology : smoothTopology.{u} ≤ syntomicTopology.{u} :=
  Precoverage.toGrothendieck_mono smoothPrecoverage_le_syntomicPrecoverage

/-- The big syntomic topology is coarser than or equal to the big fppf topology. -/
theorem syntomicTopology_le_fppfTopology : syntomicTopology.{u} ≤ fppfTopology.{u} :=
  Precoverage.toGrothendieck_mono syntomicPrecoverage_le_fppfPrecoverage

/-- The big étale topology is coarser than or equal to the big fppf topology. -/
theorem etaleTopology_le_fppfTopology : etaleTopology.{u} ≤ fppfTopology.{u} :=
  Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage

/-- Complete ascending comparison chain of big Grothendieck topologies on `Scheme.{u}`. -/
theorem zariski_le_nisnevich_le_etale_le_smooth_le_syntomic_le_fppf_le_fpqc :
    zariskiTopology.{u} ≤ TauCeti.AlgebraicGeometry.Scheme.nisnevichTopology.{u} ∧
      TauCeti.AlgebraicGeometry.Scheme.nisnevichTopology.{u} ≤ etaleTopology.{u} ∧
      etaleTopology.{u} ≤ smoothTopology.{u} ∧ smoothTopology.{u} ≤ syntomicTopology.{u} ∧
      syntomicTopology.{u} ≤ fppfTopology.{u} ∧ fppfTopology.{u} ≤ fpqcTopology.{u} :=
  ⟨TauCeti.AlgebraicGeometry.Scheme.zariskiTopology_le_nisnevichTopology,
    TauCeti.AlgebraicGeometry.Scheme.nisnevichTopology_le_etaleTopology,
    etaleTopology_le_smoothTopology, smoothTopology_le_syntomicTopology,
    syntomicTopology_le_fppfTopology, fppfTopology_le_fpqcTopology⟩

/-- The big syntomic topology on `Scheme.{u}` is subcanonical. -/
instance : syntomicTopology.{u}.Subcanonical := .of_le syntomicTopology_le_fppfTopology

/-- The big smooth topology on `Scheme.{u}` is subcanonical. -/
instance : smoothTopology.{u}.Subcanonical := .of_le smoothTopology_le_syntomicTopology

/-! ### 4. Étale-Local Sections of Smooth Morphisms and `smoothTopology = etaleTopology` -/

private lemma exists_num_den_residueField {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime]
    (z : p.ResidueField) :
    ∃ (a s : R), s ∉ p ∧ z * algebraMap R p.ResidueField s = algebraMap R p.ResidueField a := by
  obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨⟨a, s⟩, hws⟩ := IsLocalization.surj p.primeCompl w
  have hws' := congrArg (algebraMap (Localization.AtPrime p) p.ResidueField) hws
  rw [map_mul, ← IsScalarTower.algebraMap_apply R (Localization.AtPrime p) p.ResidueField,
    ← IsScalarTower.algebraMap_apply R (Localization.AtPrime p) p.ResidueField,
    IsLocalRing.ResidueField.algebraMap_eq] at hws'
  exact ⟨a, s.1, s.2, hws'⟩

private lemma exists_away_lifts_finset {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime]
    (S : Finset p.ResidueField) : ∃ (d : R) (φ : Localization.Away d →+* p.ResidueField),
      d ∉ p ∧ φ.comp (algebraMap R _) = algebraMap R _ ∧ ∀ z ∈ S, z ∈ Set.range φ := by
  classical
  choose num den hden hnum using exists_num_den_residueField p
  let d : R := ∏ z ∈ S, den z
  have hu : ∀ y : Submonoid.powers d, IsUnit (algebraMap R p.ResidueField y.1) := by
    rintro ⟨_, n, rfl⟩; change IsUnit (algebraMap R p.ResidueField (d ^ n)); rw [map_pow]
    exact (IsUnit.mk0 _ ((Ideal.algebraMap_residueField_eq_zero).not.mpr
      (p.primeCompl.prod_mem fun z _ ↦ hden z))).pow n
  let φ : Localization.Away d →+* p.ResidueField :=
    IsLocalization.lift (M := Submonoid.powers d) (S := Localization.Away d) hu
  have hφR : ∀ r : R, φ (algebraMap R _ r) = algebraMap R p.ResidueField r :=
    IsLocalization.lift_eq hu
  refine ⟨d, φ, p.primeCompl.prod_mem fun z _ ↦ hden z, RingHom.ext hφR, fun z hz ↦ ?_⟩
  let rest : R := ∏ w ∈ S.erase z, den w
  refine ⟨algebraMap R _ (num z * rest) * IsLocalization.Away.invSelf d, ?_⟩
  have hinv : φ (algebraMap R _ d) * φ (IsLocalization.Away.invSelf d) = 1 := by
    rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  rw [map_mul, hφR, map_mul, ← hnum z, mul_assoc z, ← map_mul, Finset.mul_prod_erase S den hz,
    ← hφR d, mul_assoc, hinv, mul_one]

private lemma exists_etale_ring_lift_coords {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime]
    (K : Type u) [Field K] [Algebra p.ResidueField K] [Module.Finite p.ResidueField K]
    [Algebra.IsSeparable p.ResidueField K] {n : ℕ} (cbar : Fin n → K) :
    ∃ (A : Type u) (_ : CommRing A) (φ_A : R →+* A) (π_K : A →+* K) (c : Fin n → A), φ_A.Etale ∧
      π_K.comp φ_A = (algebraMap p.ResidueField K).comp (algebraMap R _) ∧
      ∀ i, π_K (c i) = cbar i := by
  classical
  let k := p.ResidueField; obtain ⟨α, hα⟩ := Field.exists_primitive_element k K
  have hint : _root_.IsIntegral k α := .of_finite k α
  choose q hq using fun i : Fin n ↦ by
    have hi : cbar i ∈ (⊤ : Subalgebra k K) := Algebra.mem_top
    rwa [← IntermediateField.top_toSubalgebra, ← hα,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hi
  obtain ⟨d, φ_d, -, hφ_d, hS⟩ := exists_away_lifts_finset p
    ((minpoly k α).coeffs ∪ Finset.biUnion Finset.univ fun i ↦ (q i).coeffs)
  let R₀ := Localization.Away d
  obtain ⟨f_d, hf_d_map, -, hf_d_monic⟩ := Polynomial.lifts_and_degree_eq_and_monic
    ((Polynomial.lifts_iff_coeffs_subset_range _).mpr fun z hz ↦ hS z (Finset.mem_union_left _ hz))
    (minpoly.monic hint)
  choose Q hQ_map using fun i : Fin n ↦ (Polynomial.lifts_iff_coeffs_subset_range (q i)).mpr
    fun z hz ↦ hS z (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩))
  let pair : StandardEtalePair R₀ := ⟨f_d, hf_d_monic, derivative f_d, ⟨1, 0, 1, by simp⟩⟩
  let φ_A : R →+* pair.Ring := (algebraMap R₀ pair.Ring).comp (algebraMap R R₀)
  let : Algebra R₀ K := ((algebraMap k K).comp φ_d).toAlgebra
  have halg_eq : algebraMap R₀ K = (algebraMap k K).comp φ_d := rfl
  have hhasMap : pair.HasMap α := ⟨by
      change aeval α f_d = 0
      rw [aeval_def, halg_eq, ← eval₂_map, hf_d_map, ← aeval_def]; exact minpoly.aeval k α, by
      obtain ⟨u, v, huv⟩ := (separable_def' (minpoly k α)).mp (Algebra.IsSeparable.isSeparable k α)
      have hunit_k : IsUnit (aeval α (derivative (minpoly k α))) := IsUnit.of_mul_eq_one
        (aeval α v) (by simpa [minpoly.aeval k α, mul_comm] using congrArg (aeval α) huv)
      convert hunit_k using 1; change aeval α (derivative f_d) = aeval α (derivative (minpoly k α))
      rw [aeval_def, halg_eq, ← eval₂_map, ← derivative_map, hf_d_map, ← aeval_def]⟩
  let π_alg : pair.Ring →ₐ[R₀] K := pair.lift α hhasMap
  refine ⟨pair.Ring, inferInstance, φ_A, π_alg.toRingHom, fun i ↦ aeval pair.X (Q i),
    RingHom.Etale.stableUnderComposition _ _
      (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway d))
      (RingHom.etale_algebraMap.mpr inferInstance), RingHom.ext fun r ↦ ?_, fun i ↦ ?_⟩
  · simp only [RingHom.comp_apply, φ_A, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.commutes, halg_eq]; exact congrArg (algebraMap k K) (congr($hφ_d r))
  · change π_alg (aeval pair.X (Q i)) = cbar i
    rw [← aeval_algHom_apply, pair.lift_X, aeval_def, halg_eq, ← eval₂_map]
    change eval₂ (algebraMap k K) α (Polynomial.map φ_d (Q i)) = cbar i
    rw [show Polynomial.map φ_d (Q i) = q i from hQ_map i, ← aeval_def]; exact hq i

private lemma exists_ringHom_tensorProduct {P A B K : Type u} [CommRing P] [CommRing A]
    [CommRing B] [CommRing K] [Algebra P A] [Algebra P B]
    (f : A →+* K) (g : B →+* K) (h : f.comp (algebraMap P A) = g.comp (algebraMap P B)) :
    ∃ ε : (A ⊗[P] B) →+* K, ∀ a : A, ε (algebraMap A (A ⊗[P] B) a) = f a := by
  let : Algebra P K := (f.comp (algebraMap P A)).toAlgebra
  let f_alg : A →ₐ[P] K := { f with commutes' _ := rfl }
  let g_alg : B →ₐ[P] K := { g with commutes' p := congr($h p).symm }
  refine ⟨(Algebra.TensorProduct.lift f_alg g_alg fun _ _ ↦ Commute.all _ _).toRingHom, fun a ↦ ?_⟩
  change (Algebra.TensorProduct.lift f_alg g_alg _) (a ⊗ₜ[P] 1) = f a
  rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl

private lemma one_tmul_algebraMap_eq {P A B : Type u} [CommRing P] [CommRing A] [CommRing B]
    [Algebra P A] [Algebra P B] (p : P) :
    (1 : A) ⊗ₜ[P] algebraMap P B p = algebraMap P A p ⊗ₜ[P] (1 : B) := by
  rw [← mul_one (algebraMap P B p), ← Algebra.smul_def, ← TensorProduct.smul_tmul,
    Algebra.smul_def, mul_one]

/-- **Étale-local sections of smooth morphisms**: if `f : X ⟶ S` is smooth and `s ∈ Set.range f`,
then there exist `W`, an étale `h : W ⟶ S` with `s ∈ Set.range h`, and `g : W ⟶ X` with
`g ≫ f = h`. -/
theorem exists_etale_comp_mem_range_of_smooth {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f]
    {s : S} (hs : s ∈ Set.range f) :
    ∃ (W : Scheme.{u}) (h : W ⟶ S) (g : W ⟶ X), Etale h ∧ s ∈ Set.range h ∧ g ≫ f = h := by
  obtain ⟨x, rfl⟩ := hs
  obtain ⟨U, hU, V, hV, hxV, eUV, hf_std⟩ := Smooth.exists_isStandardSmooth f x
  let φ : Γ(S, U) →+* Γ(X, V) := (f.appLE U V eUV).hom
  obtain ⟨n, ψ, hψC, hψ_etale⟩ := hf_std.exists_etale_mvPolynomial
  let p_pt := hU.primeIdealOf ⟨f x, eUV hxV⟩; let q_pt := hV.primeIdealOf ⟨x, hxV⟩
  have : p_pt.asIdeal.IsPrime := p_pt.isPrime; have : q_pt.asIdeal.IsPrime := q_pt.isPrime
  have hcomap : p_pt.asIdeal = q_pt.asIdeal.comap φ :=
    congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV eUV hxV).1).symm
  let : Algebra Γ(S, U) Γ(X, V) := φ.toAlgebra
  have : Algebra.Smooth Γ(S, U) Γ(X, V) := (f.smooth_appLE hU hV eUV).toAlgebra
  let k := p_pt.asIdeal.ResidueField
  obtain ⟨evQ, -⟩ := exists_ringHom_tensorProduct (P := Γ(S, U)) (A := k) (B := Γ(X, V))
    (Ideal.ResidueField.map p_pt.asIdeal q_pt.asIdeal φ hcomap)
    (algebraMap Γ(X, V) q_pt.asIdeal.ResidueField)
    (RingHom.ext fun r ↦ Ideal.ResidueField.map_algebraMap p_pt.asIdeal q_pt.asIdeal φ hcomap r)
  have : Nontrivial (k ⊗[Γ(S, U)] Γ(X, V)) := evQ.domain_nontrivial
  obtain ⟨𝔪, h𝔪, hK_fin, hK_sep⟩ :=
    TauCeti.Algebra.Smooth.exists_isMaximal_isSeparable k (k ⊗[Γ(S, U)] Γ(X, V))
  let K := (k ⊗[Γ(S, U)] Γ(X, V)) ⧸ 𝔪; let : Field K := Ideal.Quotient.field 𝔪
  let evB : Γ(X, V) →+* K := (Ideal.Quotient.mk 𝔪).comp
    (Algebra.TensorProduct.includeRight (R := Γ(S, U)) (A := k) (B := Γ(X, V))).toRingHom
  have hevB_comp : evB.comp φ = (algebraMap k K).comp (algebraMap Γ(S, U) k) := RingHom.ext
    fun r ↦ by
      change Ideal.Quotient.mk 𝔪 ((1 : k) ⊗ₜ[Γ(S, U)] algebraMap Γ(S, U) Γ(X, V) r) = _
      rw [one_tmul_algebraMap_eq]; rfl
  obtain ⟨A, hCommA, φ_A, π_K, c, hφ_A_etale, hπ_comp, hc⟩ :=
    exists_etale_ring_lift_coords p_pt.asIdeal K fun i ↦ evB (ψ (MvPolynomial.X i))
  let P_poly := MvPolynomial (Fin n) Γ(S, U); let σ : P_poly →+* A := MvPolynomial.eval₂Hom φ_A c
  have hσC : σ.comp MvPolynomial.C = φ_A := MvPolynomial.eval₂Hom_comp_C φ_A c
  have hπ_σ : π_K.comp σ = evB.comp ψ := MvPolynomial.ringHom_ext'
    (by rw [RingHom.comp_assoc, hσC, hπ_comp, RingHom.comp_assoc, hψC, hevB_comp])
    fun i ↦ by simp [σ, hc i]
  let : Algebra P_poly A := σ.toAlgebra; let : Algebra P_poly Γ(X, V) := ψ.toAlgebra
  have : Algebra.Etale P_poly Γ(X, V) := hψ_etale.toAlgebra
  let C_ring : Type u := A ⊗[P_poly] Γ(X, V)
  let inr : Γ(X, V) →+* C_ring :=
    (Algebra.TensorProduct.includeRight (R := P_poly) (A := A) (B := Γ(X, V))).toRingHom
  let φ_W : Γ(S, U) →+* C_ring := (algebraMap A C_ring).comp φ_A
  have hhom : (f.appLE U V eUV) ≫ CommRingCat.ofHom inr = CommRingCat.ofHom φ_W :=
    CommRingCat.hom_ext <| RingHom.ext fun r ↦ by
      change (1 : A) ⊗ₜ[P_poly] φ r = φ_A r ⊗ₜ[P_poly] (1 : Γ(X, V))
      rw [show φ r = algebraMap P_poly Γ(X, V) (MvPolynomial.C r) from congr($hψC r).symm,
        one_tmul_algebraMap_eq,
        show algebraMap P_poly A (MvPolynomial.C r) = φ_A r from congr($hσC r)]
  obtain ⟨ε_K, hε_inl⟩ := exists_ringHom_tensorProduct π_K evB hπ_σ
  have hε_φW : ε_K.comp φ_W = (algebraMap k K).comp (algebraMap Γ(S, U) k) := by
    rw [← hπ_comp]; ext r; exact hε_inl (φ_A r)
  have : Etale (Spec.map (CommRingCat.ofHom φ_W)) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.Etale.stableUnderComposition _ _ hφ_A_etale
      (RingHom.etale_algebraMap.mpr inferInstance))
  refine ⟨Spec (.of C_ring), Spec.map (CommRingCat.ofHom φ_W) ≫ hU.fromSpec,
    Spec.map (CommRingCat.ofHom inr) ≫ hV.fromSpec, inferInstance,
    ⟨⟨RingHom.ker ε_K, RingHom.ker_isPrime ε_K⟩, ?_⟩,
    by rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec f hU hV eUV,
      ← Spec.map_comp_assoc, hhom]⟩
  have hmap_w : Spec.map (CommRingCat.ofHom φ_W) ⟨RingHom.ker ε_K, RingHom.ker_isPrime ε_K⟩ =
      p_pt := PrimeSpectrum.ext <| Ideal.ext fun r ↦ by
    change r ∈ (RingHom.ker ε_K).comap φ_W ↔ r ∈ p_pt.asIdeal
    rw [Ideal.mem_comap, RingHom.mem_ker, ← RingHom.comp_apply, hε_φW, RingHom.comp_apply,
      map_eq_zero, Ideal.algebraMap_residueField_eq_zero]
  change hU.fromSpec (Spec.map (CommRingCat.ofHom φ_W) _) = f x
  rw [hmap_w]; exact hU.fromSpec_primeIdealOf ⟨f x, eUV hxV⟩

/-- On `Scheme.{u}`, the big smooth Grothendieck topology equals the big étale topology. -/
theorem smoothTopology_eq_etaleTopology : smoothTopology.{u} = etaleTopology.{u} := by
  refine le_antisymm (fun S R hR ↦ ?_) etaleTopology_le_smoothTopology
  obtain ⟨𝒰, hle⟩ :=
    (mem_grothendieckTopology_iff (P := (@Smooth : MorphismProperty Scheme.{u}))).mp hR
  obtain ⟨hsurj, hsm⟩ := (ofArrows_mem_precoverage_iff @Smooth).mp 𝒰.mem₀
  have hcov (s : S) : ∃ (W : Scheme.{u}) (h : W ⟶ S), Etale h ∧ s ∈ Set.range h ∧ R h :=
    let ⟨i, hs_i⟩ := hsurj s; have : Smooth (𝒰.f i) := hsm i
    let ⟨W, h, g, het, hs, hfac⟩ := exists_etale_comp_mem_range_of_smooth (𝒰.f i) hs_i
    ⟨W, h, het, hs, hfac ▸ R.downward_closed (hle _ _ (.mk i)) g⟩
  choose W h het hs hmem using hcov
  refine GrothendieckTopology.superset_covering etaleTopology ?_
    (Precoverage.generate_mem_toGrothendieck
      ((ofArrows_mem_precoverage_iff @Etale).mpr ⟨fun s ↦ ⟨s, hs s⟩, het⟩))
  rw [Sieve.generate_le_iff]; rintro _ _ ⟨s⟩; exact hmem s

end Scheme

end AlgebraicGeometry

/-! ### 5. Strict Separation of Big Nisnevich, Étale, and Syntomic Topologies -/

/-- Over a characteristic-`2` field `F`, a non-square `t : F` stays non-square in any separable
field extension `E / F`. -/
theorem Algebra.IsSeparable.not_isSquare_algebraMap_of_charTwo {F : Type*} [Field F] [CharP F 2]
    {t : F} (ht : ¬ IsSquare t) (E : Type*) [Field E] [Algebra F E] [Algebra.IsSeparable F E] :
    ¬ IsSquare (algebraMap F E t) := by
  rintro ⟨α, hα⟩; have hα_sq : α ^ 2 = algebraMap F E t := by rw [sq, ← hα]
  have hint : _root_.IsIntegral F α :=
    ⟨X ^ 2 - C t, monic_X_pow_sub_C t two_ne_zero, by simp [hα_sq]⟩
  have hdvd : minpoly F α ∣ X ^ 2 - C t := minpoly.dvd F α (by simp [hα_sq])
  have hdeg_pos : 0 < (minpoly F α).natDegree := minpoly.natDegree_pos hint
  have hdeg_le : (minpoly F α).natDegree ≤ 2 :=
    (natDegree_le_of_dvd hdvd (monic_X_pow_sub_C t two_ne_zero).ne_zero).trans_eq
      (natDegree_X_pow_sub_C (n := 2) (a := t))
  have hsep : (minpoly F α).Separable := Algebra.IsSeparable.isSeparable F α
  interval_cases hdeg : (minpoly F α).natDegree
  · obtain ⟨r, hr⟩ := exists_root_of_natDegree_eq_one hdeg
    have hr_t := eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hr
    rw [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero, sq] at hr_t; exact ht ⟨r, hr_t.symm⟩
  · rw [(eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (monic_X_pow_sub_C t two_ne_zero)
      hdvd (by rw [hdeg, natDegree_X_pow_sub_C])).symm, Polynomial.Separable,
      show derivative (X ^ 2 - C t : F[X]) = 0 by simp [CharTwo.add_self_eq_zero],
      isCoprime_zero_right] at hsep
    exact not_isUnit_of_natDegree_pos _ (by rw [natDegree_X_pow_sub_C]; omega) hsep

namespace RatFunc

/-- Over any field `K`, `RatFunc.X : RatFunc K` is not a square in `RatFunc K`. -/
theorem not_isSquare_X (K : Type*) [Field K] : ¬ IsSquare (RatFunc.X : RatFunc K) := by
  rintro ⟨y, hy⟩; have hy0 : y ≠ 0 := by rintro rfl; simp [RatFunc.X_ne_zero] at hy
  have hdeg := congrArg RatFunc.intDegree hy
  rw [RatFunc.intDegree_X, RatFunc.intDegree_mul hy0 hy0] at hdeg; omega

/-- `RatFunc.X : RatFunc (ZMod 2)` has no square root in any separable extension `E / 𝔽₂(t)`. -/
theorem not_isSquare_algebraMap_X_of_isSeparable (E : Type*) [Field E]
    [Algebra (RatFunc (ZMod 2)) E] [Algebra.IsSeparable (RatFunc (ZMod 2)) E] :
    ¬ IsSquare (algebraMap (RatFunc (ZMod 2)) E RatFunc.X) :=
  Algebra.IsSeparable.not_isSquare_algebraMap_of_charTwo (not_isSquare_X (ZMod 2)) E

/-- No `α : E` in a separable extension of `𝔽₂(t)` satisfies `α ^ 2 = algebraMap _ E RatFunc.X`. -/
theorem sq_ne_algebraMap_X_of_isSeparable {E : Type*} [Field E]
    [Algebra (RatFunc (ZMod 2)) E] [Algebra.IsSeparable (RatFunc (ZMod 2)) E] (α : E) :
    α ^ 2 ≠ algebraMap (RatFunc (ZMod 2)) E RatFunc.X := fun h ↦
  not_isSquare_algebraMap_X_of_isSeparable E ⟨α, by rw [← sq, h]⟩

end RatFunc

namespace AlgebraicGeometry.Scheme

/-- Over a characteristic-`2` field `F`, a non-square `t : F` pulls back to a non-square in
`Γ(W, ⊤)` on any nonempty étale `Spec F`-scheme `W`. -/
theorem Hom.not_isSquare_appTop_of_charTwo_of_etale {F : Type u} [Field F] [CharP F 2]
    {t : F} (ht : ¬ IsSquare t) {W : Scheme.{u}} (h : W ⟶ Spec (.of F)) [Etale h] [Nonempty W] :
    ¬ IsSquare (h.appTop ((Scheme.ΓSpecIso (.of F)).inv t)) := by
  rintro ⟨u, hu⟩; obtain ⟨E, _, _, _, _, ξ, hξ⟩ := h.exists_finite_isSeparable_comp_eq
  refine Algebra.IsSeparable.not_isSquare_algebraMap_of_charTwo ht E
    ⟨(Scheme.ΓSpecIso (.of E)).hom (ξ.appTop u), ?_⟩
  have hnat := congr($((Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap F E))) =≫
    (Scheme.ΓSpecIso (.of E)).hom) t)
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ConcreteCategory.comp_apply,
    CommRingCat.hom_ofHom, ← hξ, Scheme.Hom.comp_appTop, hu, map_mul] at hnat; exact hnat

/-- On any nonempty étale `h : W ⟶ Spec 𝔽₂(t)`, the pullback of `RatFunc.X` to `Γ(W, ⊤)` is not a
square. -/
theorem Hom.not_isSquare_appTop_ratFunc_X_of_etale {W : Scheme}
    (h : W ⟶ Spec (.of (RatFunc (ZMod 2)))) [Etale h] [Nonempty W] :
    ¬ IsSquare (h.appTop ((Scheme.ΓSpecIso (.of (RatFunc (ZMod 2)))).inv RatFunc.X)) :=
  h.not_isSquare_appTop_of_charTwo_of_etale (RatFunc.not_isSquare_X (ZMod 2))

private lemma bijective_ΓSpecIso_inv_Γevaluation_of_field {F : Type u} [Field F]
    (p : Spec (.of F)) :
    Function.Bijective (((Scheme.ΓSpecIso (.of F)).inv ≫ (Spec (.of F)).Γevaluation p).hom) := by
  refine ⟨RingHom.injective _, fun z ↦ ?_⟩
  have : p.asIdeal.IsPrime := p.isPrime
  let w := (Scheme.Spec.residueFieldIso (.of F) p).hom z
  obtain ⟨a, s, hs, hws⟩ := exists_num_den_residueField p.asIdeal w
  have hs0 : s ≠ 0 := by
    rwa [(Ring.KrullDimLE.eq_maximalIdeal_of_isPrime p.asIdeal).trans
      IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at hs
  have hw_eq : w = algebraMap F p.asIdeal.ResidueField (a * s⁻¹) :=
    mul_right_cancel₀ ((_root_.map_ne_zero (algebraMap F p.asIdeal.ResidueField)).mpr hs0)
      (by rw [hws, ← map_mul, inv_mul_cancel_right₀ hs0])
  have hz_eq : z = (Scheme.Spec.residueFieldIso (.of F) p).inv
      (algebraMap F p.asIdeal.ResidueField (a * s⁻¹)) := by
    rw [← hw_eq]; exact ((Scheme.Spec.residueFieldIso (.of F) p).hom_inv_id_apply z).symm
  exact ⟨a * s⁻¹, (congr($(Scheme.Spec.algebraMap_residueFieldIso_inv (.of F) p).hom
    (a * s⁻¹))).symm.trans hz_eq.symm⟩

private lemma generate_specMap_adjoinRoot_mem_etale_and_notMem_nisnevich {F : Type u} [Field F]
    {f : F[X]} (hf_monic : f.Monic) (hf_sep : f.Separable) (hf_deg : 0 < f.natDegree)
    (hf_noroot : ∀ a : F, eval a f ≠ 0) :
    let q := Spec.map (CommRingCat.ofHom (algebraMap F (AdjoinRoot f)))
    Sieve.generate (Presieve.singleton q) ∈ etaleTopology (Spec (.of F)) ∧
      Sieve.generate (Presieve.singleton q) ∉
        TauCeti.AlgebraicGeometry.Scheme.nisnevichTopology (Spec (.of F)) := by
  intro q; have : Algebra.Etale F (AdjoinRoot f) := hf_monic.etale_adjoinRoot_iff.mpr hf_sep
  have : Etale q :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have : Surjective q := hf_monic.surjective_specMap_adjoinRoot hf_deg
  refine ⟨Precoverage.generate_mem_toGrothendieck
    ((singleton_mem_precoverage_iff @Etale q).mpr ⟨q.surjective, inferInstance⟩), fun hnis ↦ ?_⟩
  obtain ⟨T, hT, hle⟩ := TauCeti.AlgebraicGeometry.Scheme.mem_nisnevichTopology_iff.mp hnis
  obtain ⟨Y₀, g, hgT, y, -, _⟩ := (TauCeti.AlgebraicGeometry.Scheme.mem_nisnevichPrecoverage_iff.mp
    hT).2 (IsLocalRing.closedPoint F); obtain ⟨_, u, _, ⟨⟩, hfac⟩ := hle Y₀ g hgT
  let ρ_F := (Scheme.ΓSpecIso (.of F)).inv ≫ (Spec (.of F)).Γevaluation (g y)
  let e_F := RingEquiv.ofBijective ρ_F.hom (bijective_ΓSpecIso_inv_Γevaluation_of_field (g y))
  let ψ := (Scheme.ΓSpecIso (.of (AdjoinRoot f))).inv ≫
    (Spec (.of (AdjoinRoot f))).Γevaluation (u y) ≫ u.residueFieldMap y ≫ inv (g.residueFieldMap y)
  have hcomp_ψ : CommRingCat.ofHom (algebraMap F (AdjoinRoot f)) ≫ ψ = ρ_F := by
    dsimp only [ψ, ρ_F]
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, Scheme.Γevaluation_naturality_assoc]
    have hq_u : q.appTop ≫ u.appTop = g.appTop := by rw [← Scheme.Hom.comp_appTop, hfac]
    rw [reassoc_of% hq_u, ← Scheme.Γevaluation_naturality_assoc, IsIso.hom_inv_id, Category.comp_id]
  let θ : AdjoinRoot f →+* F := e_F.symm.toRingHom.comp ψ.hom
  have hθ_alg : θ.comp (AdjoinRoot.of f) = RingHom.id F := RingHom.ext fun c ↦ by
    change e_F.symm (ψ.hom (algebraMap F (AdjoinRoot f) c)) = c
    rw [show ψ.hom (algebraMap F (AdjoinRoot f) c) = e_F c from congr($hcomp_ψ c),
      RingEquiv.symm_apply_apply]
  have hroot := congrArg θ (AdjoinRoot.eval₂_root f)
  rw [hom_eval₂, hθ_alg, eval₂_id, map_zero] at hroot; exact hf_noroot (θ (AdjoinRoot.root f)) hroot

private lemma separable_X_sq_add_one {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) :
    (X ^ 2 + 1 : F[X]).Separable := by
  refine ⟨1, -C (2⁻¹ : F) * X, ?_⟩
  have hmul : -C (2⁻¹ : F) * X * derivative (X ^ 2 + 1 : F[X]) = -X ^ 2 := by
    rw [derivative_add, derivative_X_pow, derivative_one, add_zero, Nat.cast_two]
    calc -C (2⁻¹ : F) * X * (C 2 * X ^ (2 - 1))
      _ = -(C (2⁻¹ : F) * C 2) * (X * X) := by norm_num; ring
      _ = -X ^ 2 := by rw [← map_mul, inv_mul_cancel₀ h2, map_one, neg_one_mul, sq]
  rw [hmul]; ring

/-- Over `Spec ℚ`, `Spec (ℚ[X] / (X^2 + 1)) ⟶ Spec ℚ` generates an étale covering sieve that is not
a Nisnevich covering sieve. -/
theorem generate_specMap_X_sq_add_one_mem_etale_and_notMem_nisnevich :
    let q := Spec.map (CommRingCat.ofHom (algebraMap ℚ (AdjoinRoot (X ^ 2 + 1 : ℚ[X]))))
    Sieve.generate (Presieve.singleton q) ∈ etaleTopology (Spec (.of ℚ)) ∧
      Sieve.generate (Presieve.singleton q) ∉
        TauCeti.AlgebraicGeometry.Scheme.nisnevichTopology (Spec (.of ℚ)) :=
  generate_specMap_adjoinRoot_mem_etale_and_notMem_nisnevich
    (C_1 (R := ℚ) ▸ monic_X_pow_add_C 1 two_ne_zero) (separable_X_sq_add_one two_ne_zero)
    (by rw [← C_1, natDegree_X_pow_add_C]; omega)
    fun a ha ↦ by simp only [eval_add, eval_pow, eval_X, eval_one] at ha; linarith [sq_nonneg a]

/-- On `Scheme.{u}`, `nisnevichTopology` is strictly coarser than `etaleTopology`. -/
theorem nisnevichTopology_lt_etaleTopology :
    TauCeti.AlgebraicGeometry.Scheme.nisnevichTopology.{u} < etaleTopology.{u} :=
  lt_of_le_of_ne TauCeti.AlgebraicGeometry.Scheme.nisnevichTopology_le_etaleTopology fun heq ↦ by
    let F := ULift.{u} ℚ
    obtain ⟨het, hnnis⟩ := generate_specMap_adjoinRoot_mem_etale_and_notMem_nisnevich
      (f := (X ^ 2 + 1 : F[X])) (C_1 (R := F) ▸ monic_X_pow_add_C 1 two_ne_zero)
      (separable_X_sq_add_one fun h ↦ two_ne_zero (α := ℚ) (congrArg ULift.down h))
      (by rw [← C_1, natDegree_X_pow_add_C]; omega) fun a ha ↦ by
        simp only [eval_add, eval_pow, eval_X, eval_one] at ha
        have ha' : a.down ^ 2 + 1 = 0 := congrArg ULift.down ha; linarith [sq_nonneg a.down]
    exact hnnis (heq ▸ het)

private lemma generate_specMap_X_sq_sub_C_mem_syntomic_and_notMem_etale {F : Type u} [Field F]
    [CharP F 2] {t : F} (ht : ¬ IsSquare t) :
    let p := Spec.map (CommRingCat.ofHom (algebraMap F (AdjoinRoot (X ^ 2 - C t))))
    Sieve.generate (Presieve.singleton p) ∈ syntomicTopology (Spec (.of F)) ∧
      Sieve.generate (Presieve.singleton p) ∉ etaleTopology (Spec (.of F)) := by
  intro p; have hmonic : (X ^ 2 - C t).Monic := monic_X_pow_sub_C t two_ne_zero
  have := hmonic.isStandardSyntomicOfRelativeDimension_adjoinRoot
  have : Syntomic p := Syntomic.of_syntomicOfRelativeDimension 0
  have : Surjective p := hmonic.surjective_specMap_adjoinRoot (by rw [natDegree_X_pow_sub_C]; omega)
  refine ⟨Precoverage.generate_mem_toGrothendieck
    ((singleton_mem_syntomicPrecoverage_iff p).mpr ⟨p.surjective, inferInstance⟩), fun het ↦ ?_⟩
  obtain ⟨𝒰, hle⟩ :=
    (mem_grothendieckTopology_iff (P := (@Etale : MorphismProperty Scheme.{u}))).mp het
  obtain ⟨hsurj_U, het_U⟩ := (ofArrows_mem_precoverage_iff @Etale).mp 𝒰.mem₀
  obtain ⟨i, w, -⟩ := hsurj_U (IsLocalRing.closedPoint F)
  have : Nonempty (𝒰.X i) := ⟨w⟩; have : Etale (𝒰.f i) := het_U i
  obtain ⟨_, g, _, ⟨⟩, hfac⟩ := hle (𝒰.X i) (𝒰.f i) (.mk i)
  refine (𝒰.f i).not_isSquare_appTop_of_charTwo_of_etale ht
    ⟨g.appTop ((Scheme.ΓSpecIso (.of (AdjoinRoot (X ^ 2 - C t)))).inv
      (AdjoinRoot.root (X ^ 2 - C t))), ?_⟩
  have hroot_sq : AdjoinRoot.root (X ^ 2 - C t) * AdjoinRoot.root (X ^ 2 - C t) =
      algebraMap F (AdjoinRoot (X ^ 2 - C t)) t := by
    have h0 : AdjoinRoot.mk (X ^ 2 - C t) (X * X - C t) = 0 := by
      rw [← sq]; exact AdjoinRoot.mk_self
    rwa [map_sub, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h0
  have hnat := congr($((Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (algebraMap F (AdjoinRoot (X ^ 2 - C t))))) =≫ g.appTop) t)
  simp only [Category.assoc, ConcreteCategory.comp_apply, CommRingCat.hom_ofHom,
    ← Scheme.Hom.comp_appTop, ← hroot_sq, map_mul] at hnat
  have hnat' := hnat.symm
  change (g ≫ p).appTop ((Scheme.ΓSpecIso (.of F)).inv t) = _ at hnat'; rwa [hfac] at hnat'

/-- Over `𝔽₂(t)`, `Spec (𝔽₂(t)[X] / (X^2 - t)) ⟶ Spec 𝔽₂(t)` generates a syntomic covering sieve
that does not belong to `Scheme.etaleTopology`. -/
theorem generate_specMap_X_sq_sub_X_mem_syntomic_and_notMem_etale :
    let p := Spec.map (CommRingCat.ofHom
      (algebraMap (RatFunc (ZMod 2)) (AdjoinRoot (X ^ 2 - C (RatFunc.X : RatFunc (ZMod 2))))))
    Sieve.generate (Presieve.singleton p) ∈ syntomicTopology (Spec (.of (RatFunc (ZMod 2)))) ∧
      Sieve.generate (Presieve.singleton p) ∉ etaleTopology (Spec (.of (RatFunc (ZMod 2)))) :=
  generate_specMap_X_sq_sub_C_mem_syntomic_and_notMem_etale (RatFunc.not_isSquare_X (ZMod 2))

/-- On `Scheme.{u}`, `etaleTopology` is strictly coarser than `syntomicTopology`. -/
theorem etaleTopology_lt_syntomicTopology : etaleTopology.{u} < syntomicTopology.{u} :=
  lt_of_le_of_ne (smoothTopology_eq_etaleTopology ▸ smoothTopology_le_syntomicTopology) fun heq ↦
    let ⟨hsyn, hnet⟩ := generate_specMap_X_sq_sub_C_mem_syntomic_and_notMem_etale
      (t := ULift.up.{u} (RatFunc.X : RatFunc (ZMod 2))) fun ⟨y, hy⟩ ↦
        RatFunc.not_isSquare_X (ZMod 2) ⟨y.down, congrArg ULift.down hy⟩
    hnet (heq ▸ hsyn)

/-- On `Scheme.{u}`, `smoothTopology` is strictly coarser than `syntomicTopology`. -/
theorem smoothTopology_lt_syntomicTopology : smoothTopology.{u} < syntomicTopology.{u} :=
  smoothTopology_eq_etaleTopology ▸ etaleTopology_lt_syntomicTopology

end AlgebraicGeometry.Scheme
