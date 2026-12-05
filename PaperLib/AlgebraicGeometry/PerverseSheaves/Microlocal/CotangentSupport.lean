module

public import PaperLib.AlgebraicGeometry.Scheme.Group.Differential.DualNumber
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Perfect
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Basic

import Mathlib.RingTheory.DualNumber

/-!
# Microlocal Cotangent Support on Schemes over a Field

Over a field `K`, we develop the fiberwise Zariski cotangent support calculus on schemes
`X : Over (Spec (.of K))` using `PointedCotangentSpace x` and `PointedTangentSpace x` at
`K`-rational points `x : 𝟙_ (Over (Spec (.of K))) ⟶ X`: conical cotangent subsets, smooth
codifferential injectivity via dual-number lifting, source/target transversality, functorial
pullback `h^\circ` and pushforward `r_\circ`, singular support, conormal subsets and stratified
tangent submersions, group-action cotangent orbits with equivariant quotient bounds, and
power-map/Frobenius witnesses on `𝔸¹_K`.

## Main definitions

* `PaperLib.AlgebraicGeometry.Microlocal.CotangentSubset`, `cotangentZeroSection`,
  `IsConicalCotangent`: fiberwise subsets of the Zariski cotangent bundle, the zero section, and
  conicality.
* `PaperLib.AlgebraicGeometry.Microlocal.IsCodiffInjectiveAt`, `IsCodiffInjective`: fiberwise
  codifferential injectivity on `K`-rational points.
* `PaperLib.AlgebraicGeometry.Microlocal.IsSourceTransversalAt`, `IsSourceTransversal`,
  `cotangentPullback`, `IsTargetTransversalAt`, `IsTargetTransversal`, `IsTransversalPair`,
  `cotangentPushforward`: microlocal transversality and functorial pullback/pushforward.
* `PaperLib.AlgebraicGeometry.Microlocal.IsMicrosupportedOn`, `IsSingularSupport`: order-theoretic
  microsupport and singular support interface.
* `PaperLib.AlgebraicGeometry.Microlocal.conormalSubset`, `IsConormalTo`, `cotangentOrbit`:
  conormal subsets, stratified conormality, and group-action cotangent orbits.
* `PaperLib.AlgebraicGeometry.Microlocal.affineLineOver`, `affineLineOrigin`, `affineLinePow`:
  affine-line power morphisms over `Spec K`.

## Main results

* `PaperLib.AlgebraicGeometry.Microlocal.isCodiffInjectiveAt_iff_surjective_pointedTangentMap`,
  `surjective_pointedTangentMap_of_formallySmooth_stalkMap`,
  `surjective_pointedTangentMap_of_smooth`, `isCodiffInjective_of_smooth`: duality and smooth
  codifferential injectivity via dual-number lifting.
* `PaperLib.AlgebraicGeometry.Microlocal.cotangentPushforward_iSup_conormalSubset_le`,
  `equivariant_orbit_tangent_lift`, `section_comp_translation_hom`,
  `cotangentPushforward_le_cotangentOrbit_of_equivariant_quotient`: conormal and equivariant
  quotient pushforward bounds.
* `PaperLib.AlgebraicGeometry.Microlocal.nontrivial_pointedCotangentSpace_affineLineOrigin`,
  `pointedCotangentMap_affineLinePow_eq_zero`,
  `cotangentZeroSection_ssubset_cotangentPushforward_affineLinePow_origin`,
  `cotangentZeroSection_lt_cotangentPushforward_affineLinePow`: ramified power-map and Frobenius
  cotangent pushforward bounds on `𝔸¹_K`.

## References

* M. Kashiwara, P. Schapira, *Sheaves on Manifolds*, Springer (1990),
  DOI `10.1007/978-3-662-02661-8`.
* M. Kashiwara, *D-Modules and Microlocal Calculus*, AMS (2002).
* T. Saito, *The characteristic cycle and the singular support of a constructible sheaf*,
  Invent. Math. 207 (2017), 597–695, DOI `10.1007/s00222-016-0675-3`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj ModObj Polynomial

namespace PaperLib.AlgebraicGeometry.Microlocal

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory

universe u

/-! ### Part 1: Cotangent subsets and conicality -/

section Conicality

variable {K : Type u} [Field K] {X : Over (Spec (.of K))}

/-- A fiberwise subset of the Zariski cotangent bundle of `X` at all `K`-rational points. -/
abbrev CotangentSubset (X : Over (Spec (.of K))) : Type u :=
  ∀ x : 𝟙_ (Over (Spec (.of K))) ⟶ X, Set (PointedCotangentSpace x)

/-- The zero section `T^*_X X` of `X`, containing `{0}` in every cotangent fiber. -/
noncomputable def cotangentZeroSection (X : Over (Spec (.of K))) : CotangentSubset X :=
  fun _ ↦ {0}

/-- Unfolding equation for `cotangentZeroSection`. -/
theorem cotangentZeroSection_def (X : Over (Spec (.of K))) :
    cotangentZeroSection X = fun _ ↦ {0} := by unfold cotangentZeroSection; rfl

@[simp, grind =]
theorem mem_cotangentZeroSection {x : 𝟙_ (Over (Spec (.of K))) ⟶ X}
    {ω : PointedCotangentSpace x} : ω ∈ cotangentZeroSection X x ↔ ω = 0 := Iff.rfl

/-- A cotangent subset `C` of `X` is **conical** if every fiber is stable under `K`-scaling. -/
def IsConicalCotangent (C : CotangentSubset X) : Prop :=
  ∀ (x : 𝟙_ (Over (Spec (.of K))) ⟶ X) (ω : PointedCotangentSpace x) (c : K),
    ω ∈ C x → c • ω ∈ C x

/-- Unfolding characterization of `IsConicalCotangent`. -/
theorem isConicalCotangent_iff (C : CotangentSubset X) :
    IsConicalCotangent C ↔ ∀ (x : 𝟙_ (Over (Spec (.of K))) ⟶ X)
      (ω : PointedCotangentSpace x) (c : K), ω ∈ C x → c • ω ∈ C x := Iff.rfl

/-- The zero section `cotangentZeroSection X` is conical. -/
theorem isConicalCotangent_zeroSection (X : Over (Spec (.of K))) :
    IsConicalCotangent (cotangentZeroSection X) := fun _ _ _ hω ↦ by
  rw [mem_cotangentZeroSection] at hω ⊢; rw [hω, smul_zero]

/-- The empty cotangent subset `⊥` is conical. -/
theorem isConicalCotangent_bot : IsConicalCotangent (⊥ : CotangentSubset X) :=
  fun _ _ _ h ↦ h.elim

/-- The full cotangent bundle `⊤` is conical. -/
theorem isConicalCotangent_top : IsConicalCotangent (⊤ : CotangentSubset X) :=
  fun _ _ _ _ ↦ trivial

/-- The intersection of two conical cotangent subsets is conical. -/
theorem isConicalCotangent_inf {C₁ C₂ : CotangentSubset X} (h₁ : IsConicalCotangent C₁)
    (h₂ : IsConicalCotangent C₂) : IsConicalCotangent (C₁ ⊓ C₂) :=
  fun x ω c ⟨hω₁, hω₂⟩ ↦ ⟨h₁ x ω c hω₁, h₂ x ω c hω₂⟩

/-- The union of two conical cotangent subsets is conical. -/
theorem isConicalCotangent_sup {C₁ C₂ : CotangentSubset X} (h₁ : IsConicalCotangent C₁)
    (h₂ : IsConicalCotangent C₂) : IsConicalCotangent (C₁ ⊔ C₂) :=
  fun x ω c hω ↦ hω.elim (fun h ↦ Or.inl (h₁ x ω c h)) (fun h ↦ Or.inr (h₂ x ω c h))

/-- An arbitrary intersection of conical cotangent subsets is conical. -/
theorem isConicalCotangent_sInf {S : Set (CotangentSubset X)}
    (hS : ∀ C ∈ S, IsConicalCotangent C) : IsConicalCotangent (sInf S) := fun x ω c hω ↦ by
  rw [sInf_apply, Set.iInf_eq_iInter, Set.mem_iInter] at hω ⊢
  rintro ⟨C, hCS⟩; exact hS C hCS x ω c (hω ⟨C, hCS⟩)

/-- An arbitrary union of conical cotangent subsets is conical. -/
theorem isConicalCotangent_sSup {S : Set (CotangentSubset X)}
    (hS : ∀ C ∈ S, IsConicalCotangent C) : IsConicalCotangent (sSup S) := fun x ω c hω ↦ by
  rw [sSup_apply, Set.iSup_eq_iUnion, Set.mem_iUnion] at hω ⊢
  rcases hω with ⟨⟨C, hCS⟩, hωC⟩; exact ⟨⟨C, hCS⟩, hS C hCS x ω c hωC⟩

/-- An indexed intersection of conical cotangent subsets is conical. -/
theorem isConicalCotangent_iInf {I : Sort*} {C : I → CotangentSubset X}
    (hC : ∀ i, IsConicalCotangent (C i)) : IsConicalCotangent (⨅ i, C i) :=
  isConicalCotangent_sInf (by rintro _ ⟨i, rfl⟩; exact hC i)

/-- An indexed union of conical cotangent subsets is conical. -/
theorem isConicalCotangent_iSup {I : Sort*} {C : I → CotangentSubset X}
    (hC : ∀ i, IsConicalCotangent (C i)) : IsConicalCotangent (⨆ i, C i) :=
  isConicalCotangent_sSup (by rintro _ ⟨i, rfl⟩; exact hC i)

end Conicality

/-! ### Part 2: Codifferential injectivity and smooth morphism surjectivity -/

section CodiffInjective

variable {K : Type u} [Field K] {X Y Z : Over (Spec (.of K))}

/-- `f : X ⟶ Y` has **injective codifferential** at `x` if `df^*_x` is injective. -/
def IsCodiffInjectiveAt (f : X ⟶ Y) (x : 𝟙_ (Over (Spec (.of K))) ⟶ X) : Prop :=
  Function.Injective (pointedCotangentMap (x₀ := x) (y₀ := x ≫ f) f rfl)

/-- Unfolding characterization of `IsCodiffInjectiveAt`. -/
theorem isCodiffInjectiveAt_iff (f : X ⟶ Y) (x : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    IsCodiffInjectiveAt f x ↔
      Function.Injective (pointedCotangentMap (x₀ := x) (y₀ := x ≫ f) f rfl) := Iff.rfl

/-- `f : X ⟶ Y` has **injective codifferential** if `df^*_x` is injective at all `K`-points. -/
def IsCodiffInjective (f : X ⟶ Y) : Prop :=
  ∀ x : 𝟙_ (Over (Spec (.of K))) ⟶ X, IsCodiffInjectiveAt f x

/-- Unfolding characterization of `IsCodiffInjective`. -/
theorem isCodiffInjective_iff (f : X ⟶ Y) :
    IsCodiffInjective f ↔
      ∀ x : 𝟙_ (Over (Spec (.of K))) ⟶ X, IsCodiffInjectiveAt f x := Iff.rfl

/-- Injectivity of `pointedCotangentMap f hf` is invariant under rewriting the target point. -/
theorem isCodiffInjectiveAt_iff_of_eq {x : 𝟙_ (Over (Spec (.of K))) ⟶ X}
    {y : 𝟙_ (Over (Spec (.of K))) ⟶ Y} (f : X ⟶ Y) (hf : x ≫ f = y) :
    IsCodiffInjectiveAt f x ↔ Function.Injective (pointedCotangentMap f hf) := by
  subst hf; exact isCodiffInjectiveAt_iff f x

/-- Over a field `K`, `df^*_x` is injective if and only if `df_x` is surjective. -/
theorem isCodiffInjectiveAt_iff_surjective_pointedTangentMap
    {x : 𝟙_ (Over (Spec (.of K))) ⟶ X} {y : 𝟙_ (Over (Spec (.of K))) ⟶ Y}
    (f : X ⟶ Y) (hf : x ≫ f = y) :
    Function.Injective (pointedCotangentMap f hf) ↔
      Function.Surjective (pointedTangentMap f hf) := by
  rw [pointedTangentMap_def, LinearMap.coe_comp, LinearMap.coe_comp, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, Function.Surjective.of_comp_iff' (pointedTangentEval y).symm.bijective,
    Function.Surjective.of_comp_iff _ (pointedTangentEval x).surjective]
  exact LinearMap.dualMap_surjective_iff.symm

private theorem isNilpotent_ker_fstHom_dualNumber :
    IsNilpotent (RingHom.ker (TrivSqZeroExt.fstHom K K K).toRingHom) := by
  refine ⟨2, eq_bot_iff.mpr ?_⟩
  rw [pow_two (RingHom.ker (TrivSqZeroExt.fstHom K K K).toRingHom)]
  refine Submodule.mul_le.mpr fun a ha b hb ↦ ?_
  change a.fst = 0 at ha; change b.fst = 0 at hb; ext <;> simp [ha, hb]

/-- If `pointedStalkMap f hf : 𝒪_{Y, y} ⟶ 𝒪_{X, x}` is formally smooth, then the Zariski
tangent differential `df_x : T_x X →ₗ[K] T_y Y` is surjective. -/
theorem surjective_pointedTangentMap_of_formallySmooth_stalkMap
    {x : 𝟙_ (Over (Spec (.of K))) ⟶ X} {y : 𝟙_ (Over (Spec (.of K))) ⟶ Y}
    (f : X ⟶ Y) (hf : x ≫ f = y) (hsm : (pointedStalkMap f hf).hom.FormallySmooth) :
    Function.Surjective (pointedTangentMap f hf) := by
  intro w
  let s : PointedDualNumberHom y := pointedTangentDualNumberEquiv y w
  let sLeft : Spec (.of (DualNumber K)) ⟶ Y.left := s.1.left
  let φ0 : CommRingCat.of (DualNumber K) ⟶ CommRingCat.of K :=
    CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom
  have _ : IsLocalHom φ0.hom := ⟨fun _ hz ↦ TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr hz⟩
  have hzeroLeft : Spec.map φ0 ≫ sLeft = y.left :=
    (congrArg (· ≫ sLeft) (dualNumberZeroSection_left K).symm).trans (congrArg Over.Hom.left s.2)
  have hsClosed : sLeft (IsLocalRing.closedPoint (CommRingCat.of (DualNumber K))) =
      pointedBasePoint y :=
    (congrArg sLeft (Spec_closedPoint (f := φ0)).symm).trans
      (congrArg (fun g : Spec (.of K) ⟶ Y.left ↦ g (IsLocalRing.closedPoint K)) hzeroLeft)
  let ψY : Y.left.presheaf.stalk (pointedBasePoint y) ⟶ CommRingCat.of (DualNumber K) :=
    (Y.left.presheaf.stalkCongr (Inseparable.of_eq hsClosed.symm)).hom ≫
      Scheme.stalkClosedPointTo sLeft
  have hψY_spec : Spec.map ψY ≫ Y.left.fromSpecStalk (pointedBasePoint y) = sLeft := by
    dsimp only [ψY, TopCat.Presheaf.stalkCongr_hom]
    exact (congrArg (· ≫ _) (Spec.map_comp _ _)).trans ((Category.assoc _ _ _).trans <|
      (congrArg (Spec.map (Scheme.stalkClosedPointTo sLeft) ≫ ·)
        (Scheme.SpecMap_stalkSpecializes_fromSpecStalk (specializes_of_eq hsClosed))).trans
        (Scheme.Spec_stalkClosedPointTo_fromSpecStalk sLeft))
  have hψY_fst : ψY ≫ φ0 = Scheme.stalkClosedPointTo y.left := by
    let φ1 := ψY ≫ φ0
    have _ : IsLocalHom φ1.hom := by dsimp only [φ1, ψY, CommRingCat.hom_comp]; infer_instance
    have hSpecEq : Spec.map φ1 ≫ Y.left.fromSpecStalk (pointedBasePoint y) = y.left := by
      dsimp only [φ1]; rw [Spec.map_comp, Category.assoc, hψY_spec, hzeroLeft]
    have hpt1 : (Spec.map φ1 ≫ Y.left.fromSpecStalk (pointedBasePoint y))
        (IsLocalRing.closedPoint (CommRingCat.of K)) = pointedBasePoint y := by rw [hSpecEq]; rfl
    have hstalk1 : (Y.left.presheaf.stalkCongr (Inseparable.of_eq hpt1.symm)).hom ≫
        Scheme.stalkClosedPointTo (Spec.map φ1 ≫ Y.left.fromSpecStalk (pointedBasePoint y)) =
        φ1 := TopCat.Presheaf.stalk_hom_ext _ fun U hxU ↦
      (TopCat.Presheaf.germ_stalkSpecializes_assoc Y.left.presheaf hxU
        (specializes_of_eq hpt1) _).trans
        (Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk φ1 U (hpt1.symm ▸ hxU))
    have hkey : ∀ (g : Spec (.of K) ⟶ Y.left) (_ : g = y.left)
        (hp : g (IsLocalRing.closedPoint (CommRingCat.of K)) = pointedBasePoint y),
        (Y.left.presheaf.stalkCongr (Inseparable.of_eq hp.symm)).hom ≫
          Scheme.stalkClosedPointTo g = Scheme.stalkClosedPointTo y.left := by
      rintro _ rfl _
      have hid : (Y.left.presheaf.stalkCongr
          (Inseparable.refl (pointedBasePoint y))).hom = 𝟙 _ :=
        TopCat.Presheaf.stalk_hom_ext _ fun U hxU ↦
          (TopCat.Presheaf.germ_stalkSpecializes Y.left.presheaf hxU (specializes_refl _)).trans
            (Category.comp_id _).symm
      exact (congrArg (· ≫ _) hid).trans (Category.id_comp _)
    exact hstalk1.symm.trans (hkey _ hSpecEq hpt1)
  let RY := Y.left.presheaf.stalk (pointedBasePoint y)
  let RX := X.left.presheaf.stalk (pointedBasePoint x)
  let _ : Algebra RY RX := (pointedStalkMap f hf).hom.toAlgebra
  let _ : Algebra RY (DualNumber K) := ψY.hom.toAlgebra
  let _ : Algebra RY K := (pointedStalkEval y).toAlgebra
  have _ : Algebra.FormallySmooth RY RX := hsm
  let fstAlg : DualNumber K →ₐ[RY] K :=
    { toRingHom := (TrivSqZeroExt.fstHom K K K).toRingHom
      commutes' r :=
        (ConcreteCategory.congr_hom hψY_fst r).trans (pointedStalkEval_apply y r).symm }
  let evXAlg : RX →ₐ[RY] K :=
    { toRingHom := pointedStalkEval x, commutes' r := stalkClosedPointTo_pointedStalkMap f hf r }
  let ψXAlg : RX →ₐ[RY] DualNumber K := Algebra.FormallySmooth.liftOfSurjective evXAlg fstAlg
    (fun c ↦ ⟨TrivSqZeroExt.inl c, TrivSqZeroExt.fst_inl K c⟩)
    isNilpotent_ker_fstHom_dualNumber
  let ψX : RX ⟶ CommRingCat.of (DualNumber K) := CommRingCat.ofHom ψXAlg.toRingHom
  have hψX_comp : pointedStalkMap f hf ≫ ψX = ψY :=
    CommRingCat.hom_ext (RingHom.ext fun r ↦ ψXAlg.commutes r)
  have hψX_fst : ψX ≫ φ0 = Scheme.stalkClosedPointTo x.left :=
    CommRingCat.hom_ext (RingHom.ext fun r ↦
      (Algebra.FormallySmooth.liftOfSurjective_apply evXAlg fstAlg _ _ r).trans
        (pointedStalkEval_apply x r))
  have hψX_base : CommRingCat.ofHom (pointedStalkBaseRingHom x) ≫ ψX =
      CommRingCat.ofHom (algebraMap K (DualNumber K)) := by
    have hψY_base : CommRingCat.ofHom (pointedStalkBaseRingHom y) ≫ ψY =
        CommRingCat.ofHom (algebraMap K (DualNumber K)) := by
      apply Spec.map_injective
      rw [Spec.map_comp, ← fromSpecStalk_pointedBasePoint_comp_hom y,
        ← Category.assoc, hψY_spec]
      exact Over.w s.1
    refine CommRingCat.hom_ext (RingHom.ext fun c ↦ ?_)
    change ψX (pointedStalkBaseRingHom x c) = algebraMap K (DualNumber K) c
    rw [← pointedStalkMap_comp_baseRingHom f hf c]
    exact (ConcreteCategory.congr_hom hψX_comp (pointedStalkBaseRingHom y c)).trans
      (ConcreteCategory.congr_hom hψY_base c)
  let gLeft : Spec (.of (DualNumber K)) ⟶ X.left :=
    Spec.map ψX ≫ X.left.fromSpecStalk (pointedBasePoint x)
  have hover : gLeft ≫ X.hom = (dualNumberOver K).hom := by
    dsimp only [gLeft, dualNumberOver_hom]
    rw [Category.assoc, fromSpecStalk_pointedBasePoint_comp_hom x, ← Spec.map_comp]
    exact congrArg Spec.map hψX_base
  let gHom : dualNumberOver K ⟶ X := Over.homMk gLeft hover
  have hsec : dualNumberZeroSection K ≫ gHom = x := by
    apply Over.OverMorphism.ext
    refine (congrArg (· ≫ gLeft) (dualNumberZeroSection_left K)).trans ?_
    dsimp only [gLeft]; rw [← Category.assoc, ← Spec.map_comp, hψX_fst]
    exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk x.left
  refine ⟨(pointedTangentDualNumberEquiv x).symm ⟨gHom, hsec⟩, ?_⟩
  apply (pointedTangentDualNumberEquiv y).injective; apply PointedDualNumberHom.ext
  rw [pointedTangentDualNumberEquiv_naturality]
  have heq : pointedTangentDualNumberEquiv x
      ((pointedTangentDualNumberEquiv x).symm ⟨gHom, hsec⟩) = ⟨gHom, hsec⟩ :=
    (pointedTangentDualNumberEquiv x).apply_symm_apply ⟨gHom, hsec⟩
  rw [heq]; apply Over.OverMorphism.ext; change gLeft ≫ f.left = sLeft; dsimp only [gLeft]
  rw [Category.assoc, ← SpecMap_pointedStalkMap_fromSpecStalk f hf, ← Spec.map_comp_assoc,
    hψX_comp, hψY_spec]

/-- Any smooth `K`-morphism `f : X ⟶ Y` induces a surjective Zariski tangent differential at
every `K`-rational point. -/
theorem surjective_pointedTangentMap_of_smooth
    {x : 𝟙_ (Over (Spec (.of K))) ⟶ X} {y : 𝟙_ (Over (Spec (.of K))) ⟶ Y}
    (f : X ⟶ Y) (hf : x ≫ f = y) [Smooth f.left] :
    Function.Surjective (pointedTangentMap f hf) := by
  have hfs : (f.left.stalkMap (pointedBasePoint x)).hom.FormallySmooth := by
    rw [← Scheme.Hom.mem_smoothLocus, Scheme.Hom.smoothLocus_eq_top]; trivial
  have hpm : (pointedStalkMap f hf).hom.FormallySmooth := by
    rw [pointedStalkMap_def, CommRingCat.hom_comp]
    exact RingHom.FormallySmooth.comp
      (RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso _)) hfs
  exact surjective_pointedTangentMap_of_formallySmooth_stalkMap f hf hpm

/-- Any smooth `K`-morphism `f : X ⟶ Y` has injective codifferential at every `K`-point. -/
theorem isCodiffInjective_of_smooth (f : X ⟶ Y) [Smooth f.left] : IsCodiffInjective f := fun x ↦
  (isCodiffInjectiveAt_iff f x).mpr <|
    (isCodiffInjectiveAt_iff_surjective_pointedTangentMap f rfl).mpr
      (surjective_pointedTangentMap_of_smooth f rfl)

/-- The identity morphism has injective codifferential. -/
theorem isCodiffInjective_id (X : Over (Spec (.of K))) : IsCodiffInjective (𝟙 X) := fun x ↦ by
  rw [isCodiffInjectiveAt_iff_of_eq (𝟙 X) (Category.comp_id x), pointedCotangentMap_id]
  exact Function.injective_id

/-- Codifferential injectivity is closed under composition. -/
theorem isCodiffInjective_comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsCodiffInjective f) (hg : IsCodiffInjective g) :
    IsCodiffInjective (f ≫ g) := fun x ↦ by
  rw [isCodiffInjectiveAt_iff_of_eq (f ≫ g) (Category.assoc x f g).symm,
    pointedCotangentMap_comp f g rfl rfl]
  exact ((isCodiffInjectiveAt_iff f x).mp (hf x)).comp
    ((isCodiffInjectiveAt_iff g (x ≫ f)).mp (hg (x ≫ f)))

/-- Every isomorphism in `Over (Spec (.of K))` has injective codifferential. -/
theorem isCodiffInjective_of_isIso (f : X ⟶ Y) [IsIso f] : IsCodiffInjective f := fun x ↦ by
  rw [isCodiffInjectiveAt_iff]; intro ω₁ ω₂ h
  have hinv : (x ≫ f) ≫ inv f = x := by rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hact (ω : PointedCotangentSpace (x ≫ f)) :
      pointedCotangentMap (inv f) hinv (pointedCotangentMap f rfl ω) = ω := by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun
      ((pointedCotangentMap_comp (inv f) f hinv rfl).symm.trans
        ((pointedCotangentMap_congr _ _ (IsIso.inv_hom_id f)).trans
          (pointedCotangentMap_id (x ≫ f)))) ω
  rw [← hact ω₁, ← hact ω₂, h]

end CodiffInjective

/-! ### Part 3: Source/target transversality, pullback `h^\circ`, and pushforward `r_\circ` -/

section Transversality

variable {K : Type u} [Field K] {U V X Y Z : Over (Spec (.of K))}

/-- `h : U ⟶ X` is **source-transversal** to `C` at `u` if `ker(dh^*_u) ∩ C(h(u)) ⊆ {0}`. -/
def IsSourceTransversalAt (h : U ⟶ X) (C : CotangentSubset X)
    (u : 𝟙_ (Over (Spec (.of K))) ⟶ U) : Prop :=
  ∀ ω ∈ C (u ≫ h), pointedCotangentMap h rfl ω = 0 → ω = 0

/-- Unfolding characterization of `IsSourceTransversalAt`. -/
theorem isSourceTransversalAt_iff (h : U ⟶ X) (C : CotangentSubset X)
    (u : 𝟙_ (Over (Spec (.of K))) ⟶ U) :
    IsSourceTransversalAt h C u ↔
      ∀ ω ∈ C (u ≫ h), pointedCotangentMap h rfl ω = 0 → ω = 0 := Iff.rfl

/-- `h : U ⟶ X` is **source-transversal** to `C` if it is so at every `K`-rational point. -/
def IsSourceTransversal (h : U ⟶ X) (C : CotangentSubset X) : Prop :=
  ∀ u : 𝟙_ (Over (Spec (.of K))) ⟶ U, IsSourceTransversalAt h C u

/-- Unfolding characterization of `IsSourceTransversal`. -/
theorem isSourceTransversal_iff (h : U ⟶ X) (C : CotangentSubset X) :
    IsSourceTransversal h C ↔
      ∀ u : 𝟙_ (Over (Spec (.of K))) ⟶ U, IsSourceTransversalAt h C u := Iff.rfl

/-- The **microlocal pullback** `h^\circ(C)` along `h : U ⟶ X`. -/
noncomputable def cotangentPullback (h : U ⟶ X) (C : CotangentSubset X) : CotangentSubset U :=
  fun u ↦ pointedCotangentMap h rfl '' C (u ≫ h)

/-- `f : U ⟶ Y` is **target-transversal** to `C` at `u` if `df^*_u(ω) ∈ C u → ω = 0`. -/
def IsTargetTransversalAt (f : U ⟶ Y) (C : CotangentSubset U)
    (u : 𝟙_ (Over (Spec (.of K))) ⟶ U) : Prop :=
  ∀ ω : PointedCotangentSpace (u ≫ f), pointedCotangentMap f rfl ω ∈ C u → ω = 0

/-- Unfolding characterization of `IsTargetTransversalAt`. -/
theorem isTargetTransversalAt_iff (f : U ⟶ Y) (C : CotangentSubset U)
    (u : 𝟙_ (Over (Spec (.of K))) ⟶ U) :
    IsTargetTransversalAt f C u ↔
      ∀ ω : PointedCotangentSpace (u ≫ f), pointedCotangentMap f rfl ω ∈ C u → ω = 0 := Iff.rfl

/-- `f : U ⟶ Y` is **target-transversal** to `C` if it is so at every `K`-rational point. -/
def IsTargetTransversal (f : U ⟶ Y) (C : CotangentSubset U) : Prop :=
  ∀ u : 𝟙_ (Over (Spec (.of K))) ⟶ U, IsTargetTransversalAt f C u

/-- Unfolding characterization of `IsTargetTransversal`. -/
theorem isTargetTransversal_iff (f : U ⟶ Y) (C : CotangentSubset U) :
    IsTargetTransversal f C ↔
      ∀ u : 𝟙_ (Over (Spec (.of K))) ⟶ U, IsTargetTransversalAt f C u := Iff.rfl

/-- `(h, f)` is **`C`-transversal** if `h` is source-transversal to `C` and `f` is
target-transversal to `h^\circ(C)`. -/
def IsTransversalPair (h : U ⟶ X) (f : U ⟶ Y) (C : CotangentSubset X) : Prop :=
  IsSourceTransversal h C ∧ IsTargetTransversal f (cotangentPullback h C)

/-- Unfolding characterization of `IsTransversalPair`. -/
theorem isTransversalPair_iff (h : U ⟶ X) (f : U ⟶ Y) (C : CotangentSubset X) :
    IsTransversalPair h f C ↔
      IsSourceTransversal h C ∧ IsTargetTransversal f (cotangentPullback h C) := Iff.rfl

/-- The **microlocal pushforward** `r_\circ(C)` along `r : Y ⟶ X`. -/
def cotangentPushforward (r : Y ⟶ X) (C : CotangentSubset Y) : CotangentSubset X :=
  fun x ↦ { ω | ∃ (y : 𝟙_ (Over (Spec (.of K))) ⟶ Y) (hy : y ≫ r = x),
    pointedCotangentMap r hy ω ∈ C y }

@[simp, grind =]
theorem mem_cotangentPullback {h : U ⟶ X} {C : CotangentSubset X}
    {u : 𝟙_ (Over (Spec (.of K))) ⟶ U} {ξ : PointedCotangentSpace u} :
    ξ ∈ cotangentPullback h C u ↔
      ∃ ω ∈ C (u ≫ h), pointedCotangentMap h rfl ω = ξ := Iff.rfl

@[simp, grind =]
theorem mem_cotangentPushforward {r : Y ⟶ X} {C : CotangentSubset Y}
    {x : 𝟙_ (Over (Spec (.of K))) ⟶ X} {ω : PointedCotangentSpace x} :
    ω ∈ cotangentPushforward r C x ↔
      ∃ (y : 𝟙_ (Over (Spec (.of K))) ⟶ Y) (hy : y ≫ r = x),
        pointedCotangentMap r hy ω ∈ C y := Iff.rfl

/-- Any morphism with injective codifferential is source-transversal to every `C`. -/
theorem isSourceTransversal_of_isCodiffInjective {h : U ⟶ X} (hh : IsCodiffInjective h)
    (C : CotangentSubset X) : IsSourceTransversal h C :=
  fun u _ _ h0 ↦ (isCodiffInjectiveAt_iff h u).mp (hh u) (h0.trans (map_zero _).symm)

/-- Any smooth morphism is source-transversal to every cotangent subset. -/
theorem isSourceTransversal_of_smooth (h : U ⟶ X) [Smooth h.left] (C : CotangentSubset X) :
    IsSourceTransversal h C :=
  isSourceTransversal_of_isCodiffInjective (isCodiffInjective_of_smooth h) C

/-- Every morphism is source-transversal to the zero section. -/
theorem isSourceTransversal_zeroSection (h : U ⟶ X) :
    IsSourceTransversal h (cotangentZeroSection X) := fun _ _ hω _ ↦ hω

/-- `f` is target-transversal to the zero section iff `f` has injective codifferential. -/
theorem isTargetTransversal_zeroSection_iff (f : U ⟶ Y) :
    IsTargetTransversal f (cotangentZeroSection U) ↔ IsCodiffInjective f :=
  ⟨fun hf u ↦ (isCodiffInjectiveAt_iff f u).mpr fun ω₁ ω₂ h ↦
    sub_eq_zero.mp (hf u (ω₁ - ω₂) (by rw [mem_cotangentZeroSection, map_sub, h, sub_self])),
   fun hf u ω hω ↦ (isCodiffInjectiveAt_iff f u).mp (hf u)
    ((mem_cotangentZeroSection.mp hω).trans (map_zero _).symm)⟩

/-- `h` is source-transversal to `⊤` iff `h` has injective codifferential. -/
theorem isSourceTransversal_top_iff (h : U ⟶ X) :
    IsSourceTransversal h ⊤ ↔ IsCodiffInjective h :=
  ⟨fun hh u ↦ (isCodiffInjectiveAt_iff h u).mpr fun ω₁ ω₂ heq ↦
    sub_eq_zero.mp (hh u (ω₁ - ω₂) trivial (by rw [map_sub, heq, sub_self])),
   fun hh ↦ isSourceTransversal_of_isCodiffInjective hh ⊤⟩

/-- Source transversality is antitone in `C`. -/
theorem IsSourceTransversal.mono {h : U ⟶ X} {C₁ C₂ : CotangentSubset X}
    (hC : C₁ ≤ C₂) (ht : IsSourceTransversal h C₂) : IsSourceTransversal h C₁ :=
  fun u ω hω h0 ↦ ht u ω (hC (u ≫ h) hω) h0

/-- Target transversality is antitone in `C`. -/
theorem IsTargetTransversal.mono {f : U ⟶ Y} {C₁ C₂ : CotangentSubset U}
    (hC : C₁ ≤ C₂) (ht : IsTargetTransversal f C₂) : IsTargetTransversal f C₁ :=
  fun u ω hω ↦ ht u ω (hC u hω)

/-- Microlocal pullback `cotangentPullback h` is monotone. -/
theorem cotangentPullback_mono {h : U ⟶ X} {C₁ C₂ : CotangentSubset X} (hC : C₁ ≤ C₂) :
    cotangentPullback h C₁ ≤ cotangentPullback h C₂ :=
  fun u _ ⟨ω, hω, hEq⟩ ↦ ⟨ω, hC (u ≫ h) hω, hEq⟩

/-- Transversal pairs are antitone in `C`. -/
theorem IsTransversalPair.mono {h : U ⟶ X} {f : U ⟶ Y} {C₁ C₂ : CotangentSubset X}
    (hC : C₁ ≤ C₂) (ht : IsTransversalPair h f C₂) : IsTransversalPair h f C₁ :=
  ⟨ht.1.mono hC, ht.2.mono (cotangentPullback_mono hC)⟩

/-- Microlocal pullback preserves conicality. -/
theorem cotangentPullback_conical {h : U ⟶ X} {C : CotangentSubset X}
    (hC : IsConicalCotangent C) : IsConicalCotangent (cotangentPullback h C) := by
  rintro u ξ c ⟨ω, hω, rfl⟩; exact ⟨c • ω, hC (u ≫ h) ω c hω, map_smul _ c ω⟩

/-- Pulling back along the identity leaves a cotangent subset unchanged. -/
@[simp, grind =]
theorem cotangentPullback_id (C : CotangentSubset X) : cotangentPullback (𝟙 X) C = C := by
  funext x; ext ω
  have key : ∀ (y : 𝟙_ (Over (Spec (.of K))) ⟶ X) (_ : x = y) (hxy : x ≫ 𝟙 X = y),
      (∃ ω' ∈ C y, pointedCotangentMap (𝟙 X) hxy ω' = ω) ↔ ω ∈ C x := by
    rintro _ rfl hxy; simp only [pointedCotangentMap_id, LinearMap.id_apply, exists_eq_right]
  exact key (x ≫ 𝟙 X) (Category.comp_id x).symm rfl

private theorem cotangentPullback_comp_aux {h : U ⟶ V} {g : V ⟶ X} (C : CotangentSubset X)
    (u : 𝟙_ (Over (Spec (.of K))) ⟶ U) (y : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (hy : u ≫ (h ≫ g) = y) (hy' : (u ≫ h) ≫ g = y) :
    pointedCotangentMap (h ≫ g) hy '' C y =
      pointedCotangentMap h rfl '' (pointedCotangentMap g hy' '' C y) := by
  rw [← Set.image_comp, pointedCotangentMap_comp h g rfl hy']; rfl

/-- Contravariant composition law `(h ≫ g)^\circ(C) = h^\circ(g^\circ(C))`. -/
theorem cotangentPullback_comp (h : U ⟶ V) (g : V ⟶ X) (C : CotangentSubset X) :
    cotangentPullback (h ≫ g) C = cotangentPullback h (cotangentPullback g C) := by
  funext u; exact cotangentPullback_comp_aux C u ((u ≫ h) ≫ g) (Category.assoc u h g).symm rfl

/-- Pulling back the zero section yields the zero section. -/
@[simp, grind =]
theorem cotangentPullback_zeroSection (h : U ⟶ X) :
    cotangentPullback h (cotangentZeroSection X) = cotangentZeroSection U := by
  funext u; ext ξ; simp only [mem_cotangentPullback, mem_cotangentZeroSection]
  exact ⟨fun ⟨_, h0, hEq⟩ ↦ hEq.symm.trans (by rw [h0, map_zero]),
    fun hξ ↦ ⟨0, rfl, (map_zero _).trans hξ.symm⟩⟩

/-- Microlocal pullback preserves binary joins. -/
theorem cotangentPullback_sup (h : U ⟶ X) (C₁ C₂ : CotangentSubset X) :
    cotangentPullback h (C₁ ⊔ C₂) = cotangentPullback h C₁ ⊔ cotangentPullback h C₂ :=
  funext fun _ ↦ Set.image_union _ _ _

/-- Microlocal pullback preserves arbitrary indexed joins. -/
theorem cotangentPullback_iSup {I : Sort*} (h : U ⟶ X) (C : I → CotangentSubset X) :
    cotangentPullback h (⨆ i, C i) = ⨆ i, cotangentPullback h (C i) := by
  funext u; ext ξ
  simp only [mem_cotangentPullback, iSup_apply, Set.iSup_eq_iUnion, Set.mem_iUnion]
  exact ⟨fun ⟨ω, ⟨i, hω⟩, hEq⟩ ↦ ⟨i, ω, hω, hEq⟩,
    fun ⟨i, ω, hω, hEq⟩ ↦ ⟨ω, ⟨i, hω⟩, hEq⟩⟩

/-- Microlocal pushforward `cotangentPushforward r` is monotone. -/
theorem cotangentPushforward_mono {r : Y ⟶ X} {C₁ C₂ : CotangentSubset Y}
    (hC : C₁ ≤ C₂) : cotangentPushforward r C₁ ≤ cotangentPushforward r C₂ :=
  fun _ _ ⟨y, hy, hω⟩ ↦ ⟨y, hy, hC y hω⟩

/-- Microlocal pushforward preserves conicality. -/
theorem cotangentPushforward_conical {r : Y ⟶ X} {C : CotangentSubset Y}
    (hC : IsConicalCotangent C) : IsConicalCotangent (cotangentPushforward r C) := by
  rintro x ω c ⟨y, hy, hω⟩; exact ⟨y, hy, by rw [map_smul]; exact hC y _ c hω⟩

/-- Pushing forward along the identity leaves a cotangent subset unchanged. -/
@[simp, grind =]
theorem cotangentPushforward_id (C : CotangentSubset X) :
    cotangentPushforward (𝟙 X) C = C := by
  funext x; ext ω; simp only [mem_cotangentPushforward]
  refine ⟨fun ⟨y, hy, hω⟩ ↦ ?_, fun hω ↦ ⟨x, Category.comp_id x, by simpa⟩⟩
  have hyx : y = x := (Category.comp_id y).symm.trans hy
  subst hyx; simpa only [pointedCotangentMap_id, LinearMap.id_apply] using hω

/-- Covariant composition law `(r ≫ s)_\circ(C) = s_\circ(r_\circ(C))`. -/
theorem cotangentPushforward_comp (r : Z ⟶ Y) (s : Y ⟶ X) (C : CotangentSubset Z) :
    cotangentPushforward (r ≫ s) C = cotangentPushforward s (cotangentPushforward r C) := by
  funext x; ext ω; simp only [mem_cotangentPushforward]
  refine ⟨fun ⟨z, hz, hω⟩ ↦
      ⟨z ≫ r, (Category.assoc z r s).symm.trans hz, z, rfl, ?_⟩,
    fun ⟨y, hy, z, hz, hω⟩ ↦ ⟨z, by rw [← Category.assoc, hz, hy], ?_⟩⟩
  · simpa only [LinearMap.comp_apply] using (LinearMap.congr_fun
      (pointedCotangentMap_comp r s rfl ((Category.assoc z r s).symm.trans hz)) ω) ▸ hω
  · simpa only [LinearMap.comp_apply] using
      (LinearMap.congr_fun (pointedCotangentMap_comp r s hz hy) ω).symm ▸ hω

/-- Microlocal pushforward preserves binary joins. -/
theorem cotangentPushforward_sup (r : Y ⟶ X) (C₁ C₂ : CotangentSubset Y) :
    cotangentPushforward r (C₁ ⊔ C₂) =
      cotangentPushforward r C₁ ⊔ cotangentPushforward r C₂ := by
  funext x; ext ω; simp only [mem_cotangentPushforward, Pi.sup_apply, Set.mem_union]
  exact ⟨fun ⟨y, hy, h⟩ ↦
      h.elim (fun h₁ ↦ Or.inl ⟨y, hy, h₁⟩) (fun h₂ ↦ Or.inr ⟨y, hy, h₂⟩),
    fun h ↦ h.elim (fun ⟨y, hy, h₁⟩ ↦ ⟨y, hy, Or.inl h₁⟩)
      (fun ⟨y, hy, h₂⟩ ↦ ⟨y, hy, Or.inr h₂⟩)⟩

/-- Microlocal pushforward preserves arbitrary indexed joins. -/
theorem cotangentPushforward_iSup {I : Sort*} (r : Y ⟶ X) (C : I → CotangentSubset Y) :
    cotangentPushforward r (⨆ i, C i) = ⨆ i, cotangentPushforward r (C i) := by
  funext x; ext ω
  simp only [mem_cotangentPushforward, iSup_apply, Set.iSup_eq_iUnion, Set.mem_iUnion]
  exact ⟨fun ⟨y, hy, i, h⟩ ↦ ⟨i, y, hy, h⟩,
    fun ⟨i, y, hy, h⟩ ↦ ⟨y, hy, i, h⟩⟩

/-- When `r : Y ⟶ X` has injective codifferential, `r_\circ(r^\circ(C)) ≤ C`. -/
theorem cotangentPushforward_pullback_le_of_isCodiffInjective {r : Y ⟶ X}
    (hr : IsCodiffInjective r) (C : CotangentSubset X) :
    cotangentPushforward r (cotangentPullback r C) ≤ C := by
  rintro x ω ⟨y, hy, ω', hω', hEq⟩; subst hy
  exact ((isCodiffInjectiveAt_iff r y).mp (hr y) hEq.symm).symm ▸ hω'

end Transversality

/-! ### Part 4: Microsupport and singular support order-theoretic API -/

section SingularSupport

variable {K : Type u} [Field K] {X : Over (Spec (.of K))}
  {LA : ∀ {U Y : Over (Spec (.of K))}, (U ⟶ X) → (U ⟶ Y) → Prop}

/-- `C` is a **microsupport bound** for `LA` if `C` is conical and `LA h f` holds on every
`C`-transversal pair `(h, f)`. -/
def IsMicrosupportedOn (LA : ∀ {U Y : Over (Spec (.of K))}, (U ⟶ X) → (U ⟶ Y) → Prop)
    (C : CotangentSubset X) : Prop :=
  IsConicalCotangent C ∧
    ∀ {U Y : Over (Spec (.of K))} (h : U ⟶ X) (f : U ⟶ Y), IsTransversalPair h f C → LA h f

/-- Unfolding characterization of `IsMicrosupportedOn`. -/
theorem isMicrosupportedOn_iff (LA : ∀ {U Y : Over (Spec (.of K))}, (U ⟶ X) → (U ⟶ Y) → Prop)
    (C : CotangentSubset X) :
    IsMicrosupportedOn LA C ↔
      IsConicalCotangent C ∧
        ∀ {U Y : Over (Spec (.of K))} (h : U ⟶ X) (f : U ⟶ Y),
          IsTransversalPair h f C → LA h f := Iff.rfl

/-- `S` is the **singular support** of `LA` if it is the least microsupport bound for `LA`. -/
def IsSingularSupport (LA : ∀ {U Y : Over (Spec (.of K))}, (U ⟶ X) → (U ⟶ Y) → Prop)
    (S : CotangentSubset X) : Prop :=
  IsMicrosupportedOn LA S ∧ ∀ C : CotangentSubset X, IsMicrosupportedOn LA C → S ≤ C

/-- Unfolding characterization of `IsSingularSupport`. -/
theorem isSingularSupport_iff (LA : ∀ {U Y : Over (Spec (.of K))}, (U ⟶ X) → (U ⟶ Y) → Prop)
    (S : CotangentSubset X) :
    IsSingularSupport LA S ↔
      IsMicrosupportedOn LA S ∧ ∀ C : CotangentSubset X, IsMicrosupportedOn LA C → S ≤ C := Iff.rfl

/-- Enlarging a conical microsupport bound preserves `IsMicrosupportedOn`. -/
theorem IsMicrosupportedOn.mono {C₁ C₂ : CotangentSubset X} (hC : C₁ ≤ C₂)
    (hcon : IsConicalCotangent C₂) (hm : IsMicrosupportedOn LA C₁) :
    IsMicrosupportedOn LA C₂ := ⟨hcon, fun h f ht ↦ hm.2 h f (ht.mono hC)⟩

/-- Singular support is unique when it exists. -/
theorem IsSingularSupport.unique {S₁ S₂ : CotangentSubset X}
    (h₁ : IsSingularSupport LA S₁) (h₂ : IsSingularSupport LA S₂) : S₁ = S₂ :=
  le_antisymm (h₁.2 S₂ h₂.1) (h₂.2 S₁ h₁.1)

/-- For conical `C`, `S ≤ C` iff `C` is a microsupport bound for `LA`. -/
theorem IsSingularSupport.le_iff {S C : CotangentSubset X} (hS : IsSingularSupport LA S)
    (hcon : IsConicalCotangent C) : S ≤ C ↔ IsMicrosupportedOn LA C :=
  ⟨fun hle ↦ hS.1.mono hle hcon, fun hC ↦ hS.2 C hC⟩

/-- The singular support is conical. -/
theorem IsSingularSupport.isConical {S : CotangentSubset X} (hS : IsSingularSupport LA S) :
    IsConicalCotangent S := hS.1.1

/-- Whenever singular support exists, it equals the infimum of all microsupport bounds. -/
theorem IsSingularSupport.eq_sInf {S : CotangentSubset X} (hS : IsSingularSupport LA S) :
    S = sInf { C : CotangentSubset X | IsMicrosupportedOn LA C } :=
  le_antisymm (le_sInf fun C hC ↦ hS.2 C hC) (sInf_le hS.1)

end SingularSupport

/-! ### Part 5: Conormal subsets, stratified tangent submersions, and equivariant orbit lifts -/

section Conormal

variable {K : Type u} [Field K] {X Y Z : Over (Spec (.of K))}

/-- The **conormal subset** `T^*_Z X` associated to a `K`-morphism `i : Z ⟶ X`. -/
def conormalSubset (i : Z ⟶ X) : CotangentSubset X :=
  fun x ↦ { ω | ∃ (z : 𝟙_ (Over (Spec (.of K))) ⟶ Z) (hz : z ≫ i = x),
    pointedCotangentMap i hz ω = 0 }

@[simp, grind =]
theorem mem_conormalSubset {i : Z ⟶ X} {x : 𝟙_ (Over (Spec (.of K))) ⟶ X}
    {ω : PointedCotangentSpace x} :
    ω ∈ conormalSubset i x ↔
      ∃ (z : 𝟙_ (Over (Spec (.of K))) ⟶ Z) (hz : z ≫ i = x),
        pointedCotangentMap i hz ω = 0 := Iff.rfl

/-- `conormalSubset i` equals `cotangentPushforward i (cotangentZeroSection Z)`. -/
theorem conormalSubset_eq_cotangentPushforward_zeroSection (i : Z ⟶ X) :
    conormalSubset i = cotangentPushforward i (cotangentZeroSection Z) := by funext x; ext ω; rfl

/-- Every conormal subset is conical. -/
theorem isConicalCotangent_conormalSubset (i : Z ⟶ X) :
    IsConicalCotangent (conormalSubset i) := by
  rw [conormalSubset_eq_cotangentPushforward_zeroSection]
  exact cotangentPushforward_conical (isConicalCotangent_zeroSection Z)

/-- `ω ∈ conormalSubset i x` iff `ω` annihilates `di_z(T_z Z)` for some `z` over `x`. -/
theorem mem_conormalSubset_iff_annihilates_tangent {i : Z ⟶ X}
    {x : 𝟙_ (Over (Spec (.of K))) ⟶ X} {ω : PointedCotangentSpace x} :
    ω ∈ conormalSubset i x ↔
      ∃ (z : 𝟙_ (Over (Spec (.of K))) ⟶ Z) (hz : z ≫ i = x),
        ∀ v : PointedTangentSpace z, pointedTangentEval x (pointedTangentMap i hz v) ω = 0 := by
  simp only [mem_conormalSubset, pointedTangentEval_pointedTangentMap]
  refine exists_congr fun z ↦ exists_congr fun hz ↦
    ⟨fun h0 v ↦ by rw [h0, map_zero], fun hv ↦ ?_⟩
  rw [← Module.forall_dual_apply_eq_zero_iff K]
  intro φ; have h := hv ((pointedTangentEval z).symm φ); rwa [LinearEquiv.apply_symm_apply] at h

/-- `C` is **conormal** to a family of strata `stratum : ∀ a, S a ⟶ X` if
`C ≤ ⨆ a, conormalSubset (stratum a)`. -/
def IsConormalTo (C : CotangentSubset X) {I : Type*} {S : I → Over (Spec (.of K))}
    (stratum : ∀ a, S a ⟶ X) : Prop := C ≤ ⨆ a, conormalSubset (stratum a)

/-- Unfolding characterization of `IsConormalTo`. -/
theorem isConormalTo_iff (C : CotangentSubset X) {I : Type*} {S : I → Over (Spec (.of K))}
    (stratum : ∀ a, S a ⟶ X) :
    IsConormalTo C stratum ↔ C ≤ ⨆ a, conormalSubset (stratum a) := Iff.rfl

/-- **Stratified tangent-submersion pushforward bound.** -/
theorem cotangentPushforward_iSup_conormalSubset_le
    {I J : Type*} {SY : I → Over (Spec (.of K))} {SX : J → Over (Spec (.of K))}
    (π : Y ⟶ X) (stratumY : ∀ a, SY a ⟶ Y) (stratumX : ∀ b, SX b ⟶ X)
    (hsubm : ∀ (a : I) (y : 𝟙_ (Over (Spec (.of K))) ⟶ SY a),
      ∃ (b : J) (x : 𝟙_ (Over (Spec (.of K))) ⟶ SX b)
        (hxy : y ≫ (stratumY a ≫ π) = x ≫ stratumX b),
        ∀ v : PointedTangentSpace x, ∃ w : PointedTangentSpace y,
          pointedTangentMap (stratumY a ≫ π) hxy w = pointedTangentMap (stratumX b) rfl v) :
    cotangentPushforward π (⨆ a, conormalSubset (stratumY a)) ≤
      ⨆ b, conormalSubset (stratumX b) := by
  intro x₀ ω hω
  rw [cotangentPushforward_iSup, iSup_apply, Set.iSup_eq_iUnion, Set.mem_iUnion] at hω
  rw [iSup_apply, Set.iSup_eq_iUnion, Set.mem_iUnion]
  rcases hω with ⟨a, y₀, hy₀, z, hz, hker⟩
  obtain ⟨b, x, hxy, hlift⟩ := hsubm a z
  have hx₀ : x ≫ stratumX b = x₀ := by rw [← hxy, ← Category.assoc, hz, hy₀]
  refine ⟨b, (mem_conormalSubset_iff_annihilates_tangent (i := stratumX b)
    (x := x₀) (ω := ω)).mpr ⟨x, hx₀, fun v ↦ ?_⟩⟩
  subst hx₀; obtain ⟨w, hw⟩ := hlift v
  rw [← hw, pointedTangentEval_pointedTangentMap,
    pointedCotangentMap_comp (stratumY a) π hz hy₀, LinearMap.comp_apply, hker, map_zero]

/-- For a `G`-equivariant `π : Y ⟶ X`, `orbitMap G y ≫ π = orbitMap G (y ≫ π)`, so every
tangent vector in the image of `d(orbitMap G (y ≫ π))` lifts along `d(orbitMap G y ≫ π)`. -/
theorem equivariant_orbit_tangent_lift
    {G : Over (Spec (.of K))} [GrpObj G] [ModObj G Y] [ModObj G X]
    (π : Y ⟶ X) [IsModHom G π] (y : 𝟙_ (Over (Spec (.of K))) ⟶ Y)
    (g : 𝟙_ (Over (Spec (.of K))) ⟶ G) :
    ∃ hgy : g ≫ (TauCeti.orbitMap G y ≫ π) = g ≫ TauCeti.orbitMap G (y ≫ π),
      ∀ v : PointedTangentSpace g,
        pointedTangentMap (TauCeti.orbitMap G y ≫ π) hgy v =
          pointedTangentMap (TauCeti.orbitMap G (y ≫ π)) rfl v :=
  ⟨congrArg (g ≫ ·) (TauCeti.orbitMap_comp G y π), fun v ↦
    LinearMap.congr_fun (pointedTangentMap_congr _ rfl (TauCeti.orbitMap_comp G y π)) v⟩

end Conormal

/-! ### Part 6: Group-action cotangent orbits and induction cotangent bound -/

section CotangentOrbit

variable {K : Type u} [Field K] {G X Q : Over (Spec (.of K))}

/-- Translating a `K`-point `x` by `g : Spec K ⟶ G` yields `g • x`. -/
theorem section_comp_translation_hom [GrpObj G] [ModObj G X]
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ X) (g : 𝟙_ (Over (Spec (.of K))) ⟶ G) :
    x ≫ (TauCeti.translation X g).hom = g • x := by
  rw [TauCeti.comp_translation_hom, toUnit_unit, Category.id_comp]

/-- The **`G(K)`-cotangent orbit** of `C`, collecting pullbacks `(t_g)^*(ω)` along translations
`t_g : X ≅ X` for `g : Spec K ⟶ G` and `ω ∈ C(g • x)`. -/
def cotangentOrbit (G : Over (Spec (.of K))) [GrpObj G] [ModObj G X]
    (C : CotangentSubset X) : CotangentSubset X :=
  fun x ↦ { ω | ∃ g : 𝟙_ (Over (Spec (.of K))) ⟶ G,
    ω ∈ pointedCotangentMap (TauCeti.translation X g).hom (section_comp_translation_hom x g) ''
      C (g • x) }

@[simp, grind =]
theorem mem_cotangentOrbit [GrpObj G] [ModObj G X] {C : CotangentSubset X}
    {x : 𝟙_ (Over (Spec (.of K))) ⟶ X} {ω : PointedCotangentSpace x} :
    ω ∈ cotangentOrbit G C x ↔
      ∃ (g : 𝟙_ (Over (Spec (.of K))) ⟶ G), ∃ ξ ∈ C (g • x),
        pointedCotangentMap (TauCeti.translation X g).hom
          (section_comp_translation_hom x g) ξ = ω := Iff.rfl

/-- Every cotangent subset is contained in its `G(K)`-cotangent orbit. -/
theorem le_cotangentOrbit [GrpObj G] [ModObj G X] (C : CotangentSubset X) :
    C ≤ cotangentOrbit G C := by
  intro x ω hω; rw [mem_cotangentOrbit]; refine ⟨1, ?_⟩
  have key : ∀ (y : 𝟙_ (Over (Spec (.of K))) ⟶ X) (_ : y = x)
      (f : X ⟶ X) (_ : f = 𝟙 X) (hxf : x ≫ f = y),
      ∃ ξ ∈ C y, pointedCotangentMap f hxf ξ = ω := by
    rintro _ rfl _ rfl hxf; exact ⟨ω, hω, by rw [pointedCotangentMap_id, LinearMap.id_apply]⟩
  exact key _ (one_smul _ x) _ (by rw [TauCeti.translation_one]; rfl)
    (section_comp_translation_hom x 1)

/-- The `G(K)`-cotangent orbit of a conical cotangent subset is conical. -/
theorem isConicalCotangent_cotangentOrbit [GrpObj G] [ModObj G X] {C : CotangentSubset X}
    (hC : IsConicalCotangent C) : IsConicalCotangent (cotangentOrbit G C) := by
  rintro x ω c ⟨g, ξ, hξ, rfl⟩
  exact ⟨g, c • ξ, hC (g • x) ξ c hξ, map_smul _ c ξ⟩

/-- `cotangentOrbit G` is monotone. -/
theorem cotangentOrbit_mono [GrpObj G] [ModObj G X] {C₁ C₂ : CotangentSubset X}
    (hC : C₁ ≤ C₂) : cotangentOrbit G C₁ ≤ cotangentOrbit G C₂ := by
  rintro x ω ⟨g, ξ, hξ, rfl⟩; exact ⟨g, ξ, hC (g • x) hξ, rfl⟩

/-- `cotangentOrbit G` is idempotent. -/
@[simp, grind =]
theorem cotangentOrbit_idempotent [GrpObj G] [ModObj G X] (C : CotangentSubset X) :
    cotangentOrbit G (cotangentOrbit G C) = cotangentOrbit G C := by
  refine le_antisymm ?_ (le_cotangentOrbit (cotangentOrbit G C))
  rintro x ω ⟨g, ζ, ⟨h, ξ, hξ, rfl⟩, rfl⟩; rw [mem_cotangentOrbit]
  have key : ∀ (y : 𝟙_ (Over (Spec (.of K))) ⟶ X) (_ : h • (g • x) = y)
      (f : X ⟶ X) (_ : (TauCeti.translation X g).hom ≫ (TauCeti.translation X h).hom = f)
      (hxf : x ≫ f = y) (ξ : PointedCotangentSpace (h • (g • x))),
      ξ ∈ C (h • (g • x)) →
      ∃ ξ' ∈ C y, pointedCotangentMap f hxf ξ' =
        pointedCotangentMap (TauCeti.translation X g).hom (section_comp_translation_hom x g)
          (pointedCotangentMap (TauCeti.translation X h).hom
            (section_comp_translation_hom (g • x) h) ξ) := by
    rintro _ rfl _ rfl hxf ξ hξ
    exact ⟨ξ, hξ, LinearMap.congr_fun (pointedCotangentMap_comp (TauCeti.translation X g).hom
      (TauCeti.translation X h).hom (section_comp_translation_hom x g)
      (section_comp_translation_hom (g • x) h)) ξ⟩
  exact ⟨h * g, key ((h * g) • x) (mul_smul h g x).symm (TauCeti.translation X (h * g)).hom
    (by rw [TauCeti.translation_mul]; rfl) (section_comp_translation_hom x (h * g)) ξ hξ⟩

/-- **Induction cotangent pushforward bound.** If `ν : G ⊗ X ⟶ Q` is `K`-point-surjective with
`ν ≫ p = snd G X` and `ν^\circ(D) ≤ γ[G, X]^\circ(C)`, then
`p_\circ(D) ≤ cotangentOrbit G C`. -/
theorem cotangentPushforward_le_cotangentOrbit_of_equivariant_quotient
    [GrpObj G] [ModObj G X] (ν : G ⊗ X ⟶ Q) (p : Q ⟶ X) (hνp : ν ≫ p = snd G X)
    (hsurj : ∀ q : 𝟙_ (Over (Spec (.of K))) ⟶ Q,
      ∃ gx : 𝟙_ (Over (Spec (.of K))) ⟶ G ⊗ X, gx ≫ ν = q)
    {D : CotangentSubset Q} {C : CotangentSubset X}
    (hD : cotangentPullback ν D ≤ cotangentPullback γ[G, X] C) :
    cotangentPushforward p D ≤ cotangentOrbit G C := by
  rintro x ω ⟨q, hq, hωD⟩; obtain ⟨gx, hgx⟩ := hsurj q
  let g : 𝟙_ (Over (Spec (.of K))) ⟶ G := gx ≫ fst G X
  have hx' : gx ≫ snd G X = x := by rw [← hνp, ← Category.assoc, hgx, hq]
  have hgx_eq : gx = lift g x := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
    · rw [lift_snd]; exact hx'
  have hmem_pb : pointedCotangentMap ν hgx (pointedCotangentMap p hq ω) ∈
      cotangentPullback ν D gx := by
    rw [mem_cotangentPullback]
    have key : ∀ (q' : 𝟙_ (Over (Spec (.of K))) ⟶ Q) (hq' : gx ≫ ν = q')
        (ξ : PointedCotangentSpace q'), ξ ∈ D q' →
        ∃ ξ' ∈ D (gx ≫ ν),
          pointedCotangentMap ν rfl ξ' = pointedCotangentMap ν hq' ξ := by
      rintro _ rfl ξ hξ; exact ⟨ξ, hξ, rfl⟩
    exact key q hgx (pointedCotangentMap p hq ω) hωD
  rcases hD gx hmem_pb with ⟨ξ, hξC, hξEq⟩
  let s : X ⟶ G ⊗ X := lift (toUnit X ≫ g) (𝟙 X)
  have hxs : x ≫ s = gx := by
    rw [hgx_eq]; apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, comp_toUnit_comp_section, lift_fst]
    · rw [Category.assoc, lift_snd, Category.comp_id, lift_snd]
  have hs_act : s ≫ γ[G, X] = (TauCeti.translation X g).hom := by
    have htr : (TauCeti.translation X g).hom = (toUnit X ≫ g) • 𝟙 X := by
      simpa only [Category.id_comp] using (TauCeti.comp_translation_hom (𝟙 X) g)
    rw [htr, Hom.smul_def]
  have hgx_act : gx ≫ γ[G, X] = g • x := by rw [hgx_eq, Hom.smul_def]
  have hLHS : pointedCotangentMap s hxs
      (pointedCotangentMap ν hgx (pointedCotangentMap p hq ω)) = ω := by
    have hω1 : pointedCotangentMap ν hgx (pointedCotangentMap p hq ω) =
        pointedCotangentMap (snd G X) hx' ω := by
      simpa only [LinearMap.comp_apply] using LinearMap.congr_fun
        ((pointedCotangentMap_comp ν p hgx hq).symm.trans (pointedCotangentMap_congr _ _ hνp)) ω
    rw [hω1]
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun
      ((pointedCotangentMap_comp s (snd G X) hxs hx').symm.trans
        ((pointedCotangentMap_congr _ _ (lift_snd (toUnit X ≫ g) (𝟙 X))).trans
          (pointedCotangentMap_id x))) ω
  have hEq : pointedCotangentMap (s ≫ γ[G, X]) (by rw [← Category.assoc, hxs]) ξ = ω := by
    have hRHS : pointedCotangentMap s hxs (pointedCotangentMap γ[G, X] rfl ξ) =
        pointedCotangentMap (s ≫ γ[G, X]) (by rw [← Category.assoc, hxs]) ξ :=
      (LinearMap.congr_fun (pointedCotangentMap_comp s γ[G, X] hxs rfl) ξ).symm
    rw [← hRHS, hξEq, hLHS]
  rw [mem_cotangentOrbit]
  have key : ∀ (y : 𝟙_ (Over (Spec (.of K))) ⟶ X) (hy : y = g • x)
      (ξ : PointedCotangentSpace y), ξ ∈ C y →
      pointedCotangentMap (s ≫ γ[G, X])
        (by rw [← Category.assoc, hxs, hy, hgx_act]) ξ = ω →
      ∃ ξ' ∈ C (g • x), pointedCotangentMap (TauCeti.translation X g).hom
        (section_comp_translation_hom x g) ξ' = ω := by
    rintro _ rfl ξ hξ hEq'
    exact ⟨ξ, hξ,
      (LinearMap.congr_fun (pointedCotangentMap_congr _ _ hs_act.symm) ξ).trans hEq'⟩
  exact ⟨g, key (gx ≫ γ[G, X]) hgx_act ξ hξC hEq⟩

end CotangentOrbit

/-! ### Part 7: Concrete power-map / Frobenius witness on `𝔸¹_K` -/

section AffineLineWitness

variable (K : Type u) [Field K]

/-- The affine line `𝔸¹_K = Spec K[X]` as an object of `Over (Spec (.of K))`. -/
@[expose] noncomputable def affineLineOver : Over (Spec (.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X])))

/-- Unfolding equation for `affineLineOver`. -/
theorem affineLineOver_def :
    affineLineOver K = Over.mk (Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X]))) := rfl

@[simp, grind =]
theorem affineLineOver_left : (affineLineOver K).left = Spec (.of K[X]) := rfl

@[simp, grind =]
theorem affineLineOver_hom :
    (affineLineOver K).hom = Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X])) := rfl

/-- The `K`-rational point `a : Spec K ⟶ 𝔸¹_K` induced by evaluation at `a : K`. -/
@[expose] noncomputable def affineLinePoint (a : K) :
    𝟙_ (Over (Spec (.of K))) ⟶ affineLineOver K :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))) <| by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X])) = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]; exact congrArg Spec.map (by ext c; simp)

/-- The origin `0 : Spec K ⟶ 𝔸¹_K` induced by evaluation at `0`. -/
@[expose] noncomputable def affineLineOrigin : 𝟙_ (Over (Spec (.of K))) ⟶ affineLineOver K :=
  affineLinePoint K 0

/-- Unfolding equation for `affineLineOrigin`. -/
theorem affineLineOrigin_def :
    (affineLineOrigin K).left =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))) := rfl

/-- The `n`-th power endomorphism `x ↦ x^n` on `𝔸¹_K`, induced by `X ↦ X^n`. -/
@[expose] noncomputable def affineLinePow (n : ℕ) : affineLineOver K ⟶ affineLineOver K :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (Polynomial.aeval ((Polynomial.X : K[X]) ^ n)).toRingHom)) <| by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X])) = Spec.map _
    rw [← Spec.map_comp]; exact congrArg Spec.map (by ext c; simp)

/-- Unfolding equation for `affineLinePow`. -/
theorem affineLinePow_def (n : ℕ) :
    (affineLinePow K n).left =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval ((Polynomial.X : K[X]) ^ n)).toRingHom) := rfl

/-- For `n ≥ 1`, `affineLinePow K n` fixes `affineLineOrigin K`. -/
theorem affineLineOrigin_comp_affineLinePow {n : ℕ} (hn : 1 ≤ n) :
    affineLineOrigin K ≫ affineLinePow K n = affineLineOrigin K := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.aeval ((Polynomial.X : K[X]) ^ n)).toRingHom) =
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)))
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (Polynomial.ringHom_ext (fun c ↦ by simp)
    (by simp [zero_pow (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))])))

/-- The Zariski cotangent space of `𝔸¹_K` at the origin `0` is nontrivial over any field `K`. -/
theorem nontrivial_pointedCotangentSpace_affineLineOrigin :
    Nontrivial (PointedCotangentSpace (affineLineOrigin K)) := by
  rw [← Module.nontrivial_dual_iff K]
  refine (pointedTangentEval (affineLineOrigin K)).toEquiv.nontrivial_congr.mp ?_
  refine (pointedTangentDualNumberEquiv (affineLineOrigin K)).symm.nontrivial_congr.mp ?_
  let φε : K[X] →ₐ[K] DualNumber K := Polynomial.aeval (DualNumber.eps : DualNumber K)
  let γεLeft : Spec (.of (DualNumber K)) ⟶ (affineLineOver K).left :=
    Spec.map (CommRingCat.ofHom φε.toRingHom)
  have hover : γεLeft ≫ (affineLineOver K).hom = (dualNumberOver K).hom := by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X])) =
      Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K)))
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c ↦ φε.commutes c))
  have hsec : dualNumberZeroSection K ≫ Over.homMk γεLeft hover = affineLineOrigin K := by
    apply Over.OverMorphism.ext
    change (dualNumberZeroSection K).left ≫ γεLeft = (affineLineOrigin K).left
    rw [dualNumberZeroSection_left K, affineLineOrigin_def]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (Polynomial.ringHom_ext
      (fun c ↦ by simp [φε, TrivSqZeroExt.algebraMap_eq_inl]) (by simp [φε])))
  refine ⟨⟨⟨Over.homMk γεLeft hover, hsec⟩,
    pointedTangentDualNumberEquiv (affineLineOrigin K) 0, fun h ↦ ?_⟩⟩
  have h0left : (pointedTangentDualNumberEquiv (affineLineOrigin K) 0).1.left =
      Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K))) ≫ (affineLineOrigin K).left :=
    congrArg Over.Hom.left (pointedTangentDualNumberEquiv_zero (affineLineOrigin K))
  have hspec : Spec.map (CommRingCat.ofHom φε.toRingHom) =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)) ≫
        CommRingCat.ofHom (algebraMap K (DualNumber K))) :=
    (congrArg (fun pt ↦ pt.1.left) h).trans (h0left.trans (Spec.map_comp _ _).symm)
  have hX := ConcreteCategory.congr_hom (Spec.map_injective hspec) (Polynomial.X : K[X])
  simp only [CommRingCat.hom_ofHom, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φε, Polynomial.aeval_X, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, map_zero] at hX
  have hsnd := congrArg TrivSqZeroExt.snd hX; simp at hsnd

/-- For every `n ≥ 2` (in particular for prime `p`, giving Frobenius `X ↦ X^p`), the
codifferential of `affineLinePow K n` at the origin vanishes identically. -/
theorem pointedCotangentMap_affineLinePow_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    pointedCotangentMap (affineLinePow K n)
      (affineLineOrigin_comp_affineLinePow K (le_trans (by decide) hn)) = 0 := by
  have htan : pointedTangentMap (affineLinePow K n)
      (affineLineOrigin_comp_affineLinePow K (le_trans (by decide) hn)) = 0 := by
    ext1 v; apply (pointedTangentDualNumberEquiv (affineLineOrigin K)).injective
    apply PointedDualNumberHom.ext
    rw [LinearMap.zero_apply, pointedTangentDualNumberEquiv_naturality,
      pointedTangentDualNumberEquiv_zero]; apply Over.OverMorphism.ext
    let pt := pointedTangentDualNumberEquiv (affineLineOrigin K) v
    let ψ : CommRingCat.of K[X] ⟶ CommRingCat.of (DualNumber K) :=
      (Spec.fullyFaithful.preimage pt.1.left).unop
    have hψ : Spec.map ψ = pt.1.left := Spec.fullyFaithful.map_preimage pt.1.left
    have hψ_base : CommRingCat.ofHom (Polynomial.C : K →+* K[X]) ≫ ψ =
        CommRingCat.ofHom (algebraMap K (DualNumber K)) := by
      apply Spec.map_injective; rw [Spec.map_comp, hψ]; exact Over.w pt.1
    have hψ_fst : ψ ≫ CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom =
        CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)) := by
      apply Spec.map_injective; rw [Spec.map_comp, hψ, ← dualNumberZeroSection_left K]
      exact congrArg Over.Hom.left pt.2
    have hXpow : (ψ Polynomial.X) ^ n = 0 := by
      have hXfst : (ψ Polynomial.X).fst = 0 := by
        simpa using ConcreteCategory.congr_hom hψ_fst Polynomial.X
      have h2 : (ψ Polynomial.X) ^ 2 = 0 := by rw [pow_two]; ext <;> simp [hXfst]
      rw [← Nat.add_sub_of_le hn, pow_add, h2, zero_mul]
    change pt.1.left ≫ (affineLinePow K n).left =
      (toUnit (dualNumberOver K) ≫ affineLineOrigin K).left
    rw [← hψ, affineLinePow_def]
    change Spec.map ψ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (Polynomial.ringHom_ext
      (fun c ↦ by simpa using ConcreteCategory.congr_hom hψ_base c) ?_))
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X, map_pow, hXpow,
      Polynomial.coe_evalRingHom, Polynomial.eval_X, map_zero]
  ext ω; rw [LinearMap.zero_apply, ← Module.forall_dual_apply_eq_zero_iff K]; intro φ
  have hv := pointedTangentEval_pointedTangentMap (affineLinePow K n)
    (affineLineOrigin_comp_affineLinePow K (le_trans (by decide) hn))
    ((pointedTangentEval (affineLineOrigin K)).symm φ) ω
  rw [htan, LinearMap.zero_apply, map_zero, LinearMap.zero_apply,
    LinearEquiv.apply_symm_apply] at hv
  exact hv.symm

/-- Over any field `K` and any `n ≥ 2`, the microlocal pushforward of the zero section along
`affineLinePow K n` strictly contains the zero section at the origin `affineLineOrigin K`. -/
theorem cotangentZeroSection_ssubset_cotangentPushforward_affineLinePow_origin {n : ℕ}
    (hn : 2 ≤ n) :
    cotangentZeroSection (affineLineOver K) (affineLineOrigin K) ⊂
      cotangentPushforward (affineLinePow K n) (cotangentZeroSection (affineLineOver K))
        (affineLineOrigin K) := by
  have htop : cotangentPushforward (affineLinePow K n) (cotangentZeroSection (affineLineOver K))
      (affineLineOrigin K) = Set.univ := by
    ext ω; simp only [mem_cotangentPushforward, mem_cotangentZeroSection, Set.mem_univ, iff_true]
    exact ⟨affineLineOrigin K, affineLineOrigin_comp_affineLinePow K (le_trans (by decide) hn),
      by rw [pointedCotangentMap_affineLinePow_eq_zero K hn, LinearMap.zero_apply]⟩
  rw [htop]; refine Set.ssubset_univ_iff.mpr fun hEq ↦ ?_
  have _ : Nontrivial (PointedCotangentSpace (affineLineOrigin K)) :=
    nontrivial_pointedCotangentSpace_affineLineOrigin K
  obtain ⟨ω, hω⟩ := exists_ne (0 : PointedCotangentSpace (affineLineOrigin K))
  exact hω (mem_cotangentZeroSection.mp (hEq.symm ▸ trivial))

/-- Over any field `K` where every element has an `n`-th root (`n ≥ 2`) — in particular over an
algebraically closed field, or for Frobenius `n = p` over a perfect field of characteristic `p` —
`cotangentZeroSection (affineLineOver K) < cotangentPushforward (affineLinePow K n) _`. -/
theorem cotangentZeroSection_lt_cotangentPushforward_affineLinePow {n : ℕ} (hn : 2 ≤ n)
    (hsurj : Function.Surjective (fun c : K ↦ c ^ n)) :
    cotangentZeroSection (affineLineOver K) <
      cotangentPushforward (affineLinePow K n) (cotangentZeroSection (affineLineOver K)) := by
  refine lt_of_le_of_ne ?_ fun hEq ↦ ?_
  · intro x ω hω; rw [mem_cotangentZeroSection] at hω; subst hω; rw [mem_cotangentPushforward]
    let φ : CommRingCat.of K[X] ⟶ CommRingCat.of K := (Spec.fullyFaithful.preimage x.left).unop
    have hφ : Spec.map φ = x.left := Spec.fullyFaithful.map_preimage x.left
    have hφC : CommRingCat.ofHom (Polynomial.C : K →+* K[X]) ≫ φ = 𝟙 _ := by
      apply Spec.map_injective; rw [Spec.map_comp, hφ, Spec.map_id]; exact Over.w x
    obtain ⟨b, hb⟩ := hsurj (φ Polynomial.X)
    have hy : affineLinePoint K b ≫ affineLinePow K n = x := by
      apply Over.OverMorphism.ext
      change Spec.map _ ≫ Spec.map _ = x.left
      rw [← hφ, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (Polynomial.ringHom_ext
        (fun c ↦ by simpa using (ConcreteCategory.congr_hom hφC c).symm) (by simp [hb])))
    exact ⟨affineLinePoint K b, hy, by rw [mem_cotangentZeroSection, map_zero]⟩
  · have hss := cotangentZeroSection_ssubset_cotangentPushforward_affineLinePow_origin K hn
    rw [← hEq] at hss; exact hss.ne rfl

/-- Algebraically closed specialization of the power-map pushforward bound for all `n ≥ 2`. -/
theorem cotangentZeroSection_lt_cotangentPushforward_affineLinePow_of_isAlgClosed
    [IsAlgClosed K] {n : ℕ} (hn : 2 ≤ n) :
    cotangentZeroSection (affineLineOver K) <
      cotangentPushforward (affineLinePow K n) (cotangentZeroSection (affineLineOver K)) :=
  cotangentZeroSection_lt_cotangentPushforward_affineLinePow K hn
    (fun a ↦ IsAlgClosed.exists_pow_nat_eq a (lt_of_lt_of_le (by decide) hn))

/-- Perfect-field Frobenius specialization of the power-map pushforward bound (`n = p`). -/
theorem cotangentZeroSection_lt_cotangentPushforward_affineLinePow_frobenius
    (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] :
    cotangentZeroSection (affineLineOver K) <
      cotangentPushforward (affineLinePow K p) (cotangentZeroSection (affineLineOver K)) :=
  cotangentZeroSection_lt_cotangentPushforward_affineLinePow K (Fact.out : p.Prime).two_le
    (surjective_frobenius K p)

end AffineLineWitness

end PaperLib.AlgebraicGeometry.Microlocal
