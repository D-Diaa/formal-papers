module

public import Mathlib.AlgebraicGeometry.Geometrically.Basic
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal

/-!
# Zariski-Local Object Properties of Schemes and Zariski Local Closure

This module develops the general theory of Zariski-local object properties of schemes
(`ObjectProperty Scheme.{u}`), open-immersion descent, Zariski local closure, and source
Zariski-locality of geometrically-`P` morphisms:

- Open-immersion descent (`AlgebraicGeometry.RespectsOpenImmersion`), its isomorphism-invariance
  consequence (`AlgebraicGeometry.RespectsOpenImmersion.isClosedUnderIsomorphisms`), restriction to
  open subschemes and open covers, and the open-subscheme characterization under isomorphism
  closure (`AlgebraicGeometry.respectsOpenImmersion_iff_opens`).
- Zariski-local scheme properties (`AlgebraicGeometry.IsZariskiLocal`), defined as site locality
  with respect to `Scheme.zariskiPrecoverage`, together with constructors from open covers and
  open-subscheme suprema (`AlgebraicGeometry.IsZariskiLocal.mk'`,
  `AlgebraicGeometry.IsZariskiLocal.mk_of_openCover`), characterizations via arbitrary open covers,
  open-subscheme suprema, stalk-neighborhood opens, and affine covers, automatic satisfaction on
  empty schemes (`AlgebraicGeometry.IsZariskiLocal.of_isEmpty`), and source Zariski-locality of
  `AlgebraicGeometry.geometrically P` (`AlgebraicGeometry.geometrically_isZariskiLocalAtSource`).
- The Zariski local closure (`AlgebraicGeometry.zariskiLocalClosure`), its inflation, monotonicity,
  isomorphism invariance, idempotence, pointwise open-neighborhood characterization, Zariski
  locality under open-immersion descent (`AlgebraicGeometry.zariskiLocalClosure_isZariskiLocal`),
  and coreflective universal property (`AlgebraicGeometry.zariskiLocalClosure_le_iff`).
- Explicit nontrivial separation witnesses via preirreducible reduced schemes
  (`AlgebraicGeometry.isPreirreducibleReducedProp`), separating `isPreirreducibleReducedProp` from
  its Zariski local closure on the nontrivial affine schemes `Spec (.of ℤ)` and
  `Spec (.of (ℚ × ℚ))`.

## Main declarations

- `AlgebraicGeometry.RespectsOpenImmersion`: stability of an object property of schemes under
  pullback along open immersions.
- `AlgebraicGeometry.IsZariskiLocal`: site locality of an object property of schemes with respect
  to `Scheme.zariskiPrecoverage`.
- `AlgebraicGeometry.geometrically_isZariskiLocalAtSource`: if `P` is Zariski-local, then
  `geometrically P` is Zariski-local at the source.
- `AlgebraicGeometry.zariskiLocalClosure`: the Zariski local closure of an object property of
  schemes, satisfied when an open cover has all pieces in `P`.
- `AlgebraicGeometry.zariskiLocalClosure_isZariskiLocal`: if `P` respects open immersions, then
  `zariskiLocalClosure P` is Zariski-local.
- `AlgebraicGeometry.zariskiLocalClosure_le_iff`: `zariskiLocalClosure P ≤ Q ↔ P ≤ Q` for any
  Zariski-local property `Q`.
- `AlgebraicGeometry.isPreirreducibleReducedProp`: the property of schemes being preirreducible and
  reduced (equivalently, empty or integral), which respects open immersions and holds on the
  nontrivial scheme `Spec (.of ℤ)` yet fails to be Zariski-local on `Spec (.of (ℚ × ℚ))`.
-/

@[expose] public section

universe u v

open CategoryTheory Limits

namespace AlgebraicGeometry

/-! ### Open-immersion descent and Zariski-local scheme properties -/

/-- An object property `P` of schemes respects open immersions if whenever `f : X ⟶ Y` is an open
immersion and `P Y` holds, `P X` holds as well. -/
def RespectsOpenImmersion (P : ObjectProperty Scheme.{u}) : Prop :=
  ∀ ⦃X Y : Scheme.{u}⦄ (f : X ⟶ Y) [IsOpenImmersion f], P Y → P X

/-- Definitional equality for `RespectsOpenImmersion`. -/
lemma respectsOpenImmersion_def (P : ObjectProperty Scheme.{u}) :
    RespectsOpenImmersion P =
      ∀ ⦃X Y : Scheme.{u}⦄ (f : X ⟶ Y) [IsOpenImmersion f], P Y → P X :=
  rfl

/-- Unfolding equivalence for `RespectsOpenImmersion`. -/
@[grind =]
lemma respectsOpenImmersion_iff {P : ObjectProperty Scheme.{u}} :
    RespectsOpenImmersion P ↔
      ∀ ⦃X Y : Scheme.{u}⦄ (f : X ⟶ Y) [IsOpenImmersion f], P Y → P X :=
  Iff.rfl

/-- Every object property of schemes that respects open immersions is closed under isomorphisms. -/
lemma RespectsOpenImmersion.isClosedUnderIsomorphisms {P : ObjectProperty Scheme.{u}}
    (hP : RespectsOpenImmersion P) : P.IsClosedUnderIsomorphisms :=
  ⟨fun e hX ↦ hP e.inv hX⟩

/-- If `P` respects open immersions, then `P` restricts from any scheme `X` to every open subscheme
`U : X.Opens`. -/
lemma RespectsOpenImmersion.opens {P : ObjectProperty Scheme.{u}}
    (hP : RespectsOpenImmersion P) {X : Scheme.{u}} (U : X.Opens) (hX : P X) : P U :=
  hP U.ι hX

/-- If `P` respects open immersions, then `P` restricts from `X` to every piece `𝒰.X i` of an open
cover `𝒰` of `X`. -/
lemma RespectsOpenImmersion.openCover {P : ObjectProperty Scheme.{u}}
    (hP : RespectsOpenImmersion P) {X : Scheme.{u}} (𝒰 : Scheme.OpenCover.{v} X)
    (i : 𝒰.I₀) (hX : P X) : P (𝒰.X i) :=
  hP (𝒰.f i) hX

/-- An isomorphism-invariant object property `P` of schemes respects open immersions if and only if
it restricts from every scheme `X` to all open subschemes `U : X.Opens`. -/
theorem respectsOpenImmersion_iff_opens {P : ObjectProperty Scheme.{u}}
    [P.IsClosedUnderIsomorphisms] :
    RespectsOpenImmersion P ↔ ∀ (X : Scheme.{u}) (U : X.Opens), P X → P U :=
  ⟨fun hP _ U hX ↦ hP.opens U hX,
    fun H _ Y f _ hY ↦ P.prop_of_iso f.isoOpensRange.symm (H Y f.opensRange hY)⟩

/-- An object property of schemes is Zariski-local if it is local with respect to the Zariski
precoverage `Scheme.zariskiPrecoverage`. -/
abbrev IsZariskiLocal (P : ObjectProperty Scheme.{u}) : Prop :=
  P.IsLocal Scheme.zariskiPrecoverage

/-- An isomorphism-invariant object property `P` of schemes is Zariski-local provided it restricts
to open subschemes and ascends along open-subscheme families covering the top open. -/
protected theorem IsZariskiLocal.mk' {P : ObjectProperty Scheme.{u}}
    [P.IsClosedUnderIsomorphisms]
    (opens : ∀ {X : Scheme.{u}} (U : X.Opens), P X → P U)
    (of_iSup_eq_top : ∀ {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens),
      iSup U = ⊤ → (∀ i, P (U i)) → P X) :
    IsZariskiLocal P where
  component {_ _} hR _ f hf hX := by
    have : IsOpenImmersion f := hR.2 hf
    exact P.prop_of_iso f.isoOpensRange.symm (opens f.opensRange hX)
  of_presieve {X R} hR H := by
    choose Y g hg hx using fun x : X ↦ Scheme.JointlySurjective.exists_eq R hR x
    have hOpen (x : X) : IsOpenImmersion (g x) := hR.2 (hg x)
    refine of_iSup_eq_top (fun x : X ↦ (g x).opensRange) ?_ fun x ↦
      P.prop_of_iso (g x).isoOpensRange (H (hg x))
    rw [eq_top_iff]
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩

/-- An object property `P` of schemes is Zariski-local if it respects open immersions and ascends
along `u`-indexed open covers. -/
theorem IsZariskiLocal.mk_of_openCover {P : ObjectProperty Scheme.{u}}
    (hP : RespectsOpenImmersion P)
    (of_openCover : ∀ {X : Scheme.{u}} (𝒰 : Scheme.OpenCover.{u} X),
      (∀ i, P (𝒰.X i)) → P X) :
    IsZariskiLocal P := by
  have : P.IsClosedUnderIsomorphisms := hP.isClosedUnderIsomorphisms
  exact IsZariskiLocal.mk' (fun U hX ↦ hP.opens U hX) fun U hU H ↦
    of_openCover (Scheme.openCoverOfIsOpenCover _ U (.mk hU)) H

/-- Every Zariski-local object property of schemes descends along open immersions. -/
theorem IsZariskiLocal.of_isOpenImmersion {P : ObjectProperty Scheme.{u}} [IsZariskiLocal P]
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (hY : P Y) : P X :=
  ObjectProperty.IsLocal.component (Y.affineCover.add f).mem₀ f ⟨Option.none⟩ hY

/-- Every Zariski-local object property of schemes respects open immersions. -/
theorem IsZariskiLocal.respectsOpenImmersion {P : ObjectProperty Scheme.{u}}
    [IsZariskiLocal P] : RespectsOpenImmersion P :=
  fun _ _ f _ hY ↦ IsZariskiLocal.of_isOpenImmersion f hY

/-- If `P` is Zariski-local and holds for `X`, then `P` holds for every open subscheme
`U : X.Opens`. -/
theorem IsZariskiLocal.opens {P : ObjectProperty Scheme.{u}} [IsZariskiLocal P]
    {X : Scheme.{u}} (hX : P X) (U : X.Opens) : P U :=
  IsZariskiLocal.of_isOpenImmersion U.ι hX

/-- A Zariski-local object property `P` holds for `X` whenever it holds on every piece of an
arbitrary open cover `𝒰 : Scheme.OpenCover.{v} X`. -/
theorem IsZariskiLocal.of_openCover {P : ObjectProperty Scheme.{u}} [IsZariskiLocal P]
    {X : Scheme.{u}} (𝒰 : Scheme.OpenCover.{v} X) (h : ∀ i, P (𝒰.X i)) : P X :=
  P.of_presieve 𝒰.mem₀ fun _ _ ⟨i⟩ ↦ h i

/-- For a Zariski-local object property `P` and any open cover `𝒰 : Scheme.OpenCover.{v} X`,
`P X` holds if and only if `P (𝒰.X i)` holds for all `i`. -/
theorem IsZariskiLocal.iff_of_openCover {P : ObjectProperty Scheme.{u}} [IsZariskiLocal P]
    {X : Scheme.{u}} (𝒰 : Scheme.OpenCover.{v} X) :
    P X ↔ ∀ i, P (𝒰.X i) :=
  ⟨fun hX i ↦ IsZariskiLocal.of_isOpenImmersion (𝒰.f i) hX, IsZariskiLocal.of_openCover 𝒰⟩

/-- A Zariski-local object property `P` ascends from any family `U : ι → X.Opens` with
`iSup U = ⊤`. -/
theorem IsZariskiLocal.of_iSup_eq_top {P : ObjectProperty Scheme.{u}} [IsZariskiLocal P]
    {X : Scheme.{u}} {ι : Sort*} {U : ι → X.Opens} (hU : iSup U = ⊤)
    (H : ∀ i, P (U i)) : P X := by
  choose idx hidx using fun x : X ↦
    TopologicalSpace.Opens.mem_iSup.mp (hU ▸ TopologicalSpace.Opens.mem_top x)
  have hcov : ⨆ x : X, U (idx x) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hidx x⟩
  exact IsZariskiLocal.of_openCover
    (X.openCoverOfIsOpenCover (fun x : X ↦ U (idx x)) (.mk hcov)) fun x ↦ H (idx x)

/-- For a Zariski-local object property `P` and any family `U : ι → X.Opens` with `iSup U = ⊤`,
`P X` holds if and only if `P (U i)` holds for every `i`. -/
theorem IsZariskiLocal.iff_of_iSup_eq_top {P : ObjectProperty Scheme.{u}} [IsZariskiLocal P]
    {X : Scheme.{u}} {ι : Sort*} {U : ι → X.Opens} (hU : iSup U = ⊤) :
    P X ↔ ∀ i, P (U i) :=
  ⟨fun hX i ↦ IsZariskiLocal.opens hX (U i), IsZariskiLocal.of_iSup_eq_top hU⟩

/-- Pointwise open-neighborhood characterization of a Zariski-local object property: `P X` holds
if and only if every `x : X` admits an open neighborhood `U : X.Opens` satisfying `P U`. -/
theorem IsZariskiLocal.iff_forall_exists_opens {P : ObjectProperty Scheme.{u}} [IsZariskiLocal P]
    {X : Scheme.{u}} :
    P X ↔ ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ P U := by
  refine ⟨fun hX x ↦ ⟨⊤, TopologicalSpace.Opens.mem_top x, IsZariskiLocal.opens hX ⊤⟩, fun H ↦ ?_⟩
  choose U hx hU using H
  refine IsZariskiLocal.of_iSup_eq_top ?_ hU
  exact eq_top_iff.mpr fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩

/-- A Zariski-local object property `P` holds for `X` if and only if it holds on every piece of
the canonical affine cover `X.affineCover`. -/
theorem IsZariskiLocal.iff_affineCover {P : ObjectProperty Scheme.{u}} [IsZariskiLocal P]
    {X : Scheme.{u}} :
    P X ↔ ∀ i, P (X.affineCover.X i) :=
  IsZariskiLocal.iff_of_openCover X.affineCover

/-- Every Zariski-local object property of schemes holds for any empty scheme. -/
theorem IsZariskiLocal.of_isEmpty {P : ObjectProperty Scheme.{u}} [IsZariskiLocal P]
    (X : Scheme.{u}) [IsEmpty X] : P X :=
  IsZariskiLocal.iff_forall_exists_opens.mpr fun x ↦ IsEmpty.elim ‹IsEmpty X› x

/-- If an object property `P` of schemes is Zariski-local, then the morphism property
`geometrically P` is Zariski-local at the source. -/
instance geometrically_isZariskiLocalAtSource (P : ObjectProperty Scheme.{u}) [IsZariskiLocal P] :
    IsZariskiLocalAtSource (geometrically P) := by
  refine .mk_of_iff_of_zeroHypercover fun {X Y} f 𝒰 ↦ ?_
  simp only [geometrically_iff_of_isClosedUnderIsomorphisms]
  refine ⟨fun hf i K _ y ↦ ?_, fun hf K _ y ↦ ?_⟩
  · have hcov := (IsZariskiLocal.iff_of_openCover (P := P)
      (𝒰.pullback₂ (Limits.pullback.fst f y))).mp (hf K y) i
    exact P.prop_of_iso (Limits.pullbackRightPullbackFstIso f y (𝒰.f i)) hcov
  · refine (IsZariskiLocal.iff_of_openCover (P := P)
      (𝒰.pullback₂ (Limits.pullback.fst f y))).mpr fun i ↦ ?_
    exact P.prop_of_iso (Limits.pullbackRightPullbackFstIso f y (𝒰.f i)).symm (hf i K y)

/-! ### Zariski local closure -/

/-- The Zariski local closure of an object property `P` of schemes: a scheme `X` satisfies
`zariskiLocalClosure P` if there exists a `u`-indexed open cover of `X` all of whose pieces
satisfy `P`. -/
def zariskiLocalClosure (P : ObjectProperty Scheme.{u}) : ObjectProperty Scheme.{u} :=
  fun X ↦ ∃ (𝒰 : Scheme.OpenCover.{u} X), ∀ i, P (𝒰.X i)

/-- Definitional equality for `zariskiLocalClosure`. -/
lemma zariskiLocalClosure_def (P : ObjectProperty Scheme.{u}) :
    zariskiLocalClosure P = fun X ↦ ∃ (𝒰 : Scheme.OpenCover.{u} X), ∀ i, P (𝒰.X i) :=
  rfl

/-- Evaluation equivalence for `zariskiLocalClosure P X`. -/
lemma zariskiLocalClosure_apply (P : ObjectProperty Scheme.{u}) (X : Scheme.{u}) :
    zariskiLocalClosure P X ↔ ∃ (𝒰 : Scheme.OpenCover.{u} X), ∀ i, P (𝒰.X i) :=
  Iff.rfl

/-- Every object property `P` of schemes is contained in its Zariski local closure. -/
theorem le_zariskiLocalClosure {P : ObjectProperty Scheme.{u}} :
    P ≤ zariskiLocalClosure P :=
  fun X hX ↦ ⟨X.coverOfIsIso.{u, u} (𝟙 X), fun _ ↦ hX⟩

/-- `zariskiLocalClosure` is monotone with respect to implication of object properties. -/
theorem zariskiLocalClosure_mono {P Q : ObjectProperty Scheme.{u}} (h : P ≤ Q) :
    zariskiLocalClosure P ≤ zariskiLocalClosure Q :=
  fun _ ⟨𝒰, h𝒰⟩ ↦ ⟨𝒰, fun i ↦ h _ (h𝒰 i)⟩

/-- When `P` is closed under isomorphisms, `zariskiLocalClosure P X` holds if and only if every
point `x : X` has an open neighborhood `U : X.Opens` satisfying `P U`. -/
theorem zariskiLocalClosure_iff_forall_exists_opens {P : ObjectProperty Scheme.{u}}
    [P.IsClosedUnderIsomorphisms] {X : Scheme.{u}} :
    zariskiLocalClosure P X ↔ ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ P U := by
  refine ⟨fun ⟨𝒰, h𝒰⟩ x ↦ ?_, fun H ↦ ?_⟩
  · refine ⟨(𝒰.f (𝒰.idx x)).opensRange, 𝒰.covers x, ?_⟩
    exact P.prop_of_iso (𝒰.f (𝒰.idx x)).isoOpensRange (h𝒰 (𝒰.idx x))
  · choose U hx hU using H
    have hcov : ⨆ x : X, U x = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
    exact ⟨X.openCoverOfIsOpenCover U (.mk hcov), hU⟩

/-- The Zariski local closure of any object property of schemes is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsZariskiLocalClosure (P : ObjectProperty Scheme.{u}) :
    (zariskiLocalClosure P).IsClosedUnderIsomorphisms where
  of_iso {_ _} e := fun ⟨𝒰, h𝒰⟩ ↦
    ⟨Scheme.Cover.mkOfCovers 𝒰.I₀ 𝒰.X (fun i ↦ 𝒰.f i ≫ e.hom)
      (fun y ↦ by
        obtain ⟨i, x, hx⟩ := 𝒰.exists_eq (e.inv y)
        exact ⟨i, x, by simp [hx]⟩)
      (fun _ ↦ inferInstance), h𝒰⟩

/-- Forming the Zariski local closure of an object property of schemes is idempotent. -/
@[simp]
theorem zariskiLocalClosure_idem (P : ObjectProperty Scheme.{u}) :
    zariskiLocalClosure (zariskiLocalClosure P) = zariskiLocalClosure P := by
  refine le_antisymm ?_ le_zariskiLocalClosure
  rintro X ⟨𝒰, h𝒰⟩
  choose 𝒱 h𝒱 using h𝒰
  exact ⟨𝒰.bind 𝒱, fun ij ↦ h𝒱 ij.1 ij.2⟩

/-- If `P` respects open immersions, then `zariskiLocalClosure P` also respects open immersions. -/
theorem zariskiLocalClosure_respectsOpenImmersion {P : ObjectProperty Scheme.{u}}
    (hP : RespectsOpenImmersion P) : RespectsOpenImmersion (zariskiLocalClosure P) :=
  fun _ _ f hf ⟨𝒰, h𝒰⟩ ↦
    ⟨𝒰.pullback₁ f, fun i ↦
      @hP _ _ (Limits.pullback.snd f (𝒰.f i)) ((@IsOpenImmersion).pullback_snd f (𝒰.f i) hf)
        (h𝒰 i)⟩

/-- If `P` respects open immersions, then `zariskiLocalClosure P` is Zariski-local. -/
theorem zariskiLocalClosure_isZariskiLocal {P : ObjectProperty Scheme.{u}}
    (hP : RespectsOpenImmersion P) : IsZariskiLocal (zariskiLocalClosure P) :=
  IsZariskiLocal.mk_of_openCover (zariskiLocalClosure_respectsOpenImmersion hP) fun 𝒰 H ↦ by
    rw [← zariskiLocalClosure_idem]
    exact ⟨𝒰, H⟩

/-- A Zariski-local object property of schemes equals its Zariski local closure. -/
@[simp]
theorem zariskiLocalClosure_eq_self (P : ObjectProperty Scheme.{u}) [IsZariskiLocal P] :
    zariskiLocalClosure P = P :=
  le_antisymm (fun _ ⟨𝒰, h𝒰⟩ ↦ IsZariskiLocal.of_openCover 𝒰 h𝒰) le_zariskiLocalClosure

/-- Coreflective universal property of `zariskiLocalClosure`: for any Zariski-local property `Q`,
`zariskiLocalClosure P ≤ Q` holds if and only if `P ≤ Q` holds. -/
theorem zariskiLocalClosure_le_iff {P Q : ObjectProperty Scheme.{u}} [IsZariskiLocal Q] :
    zariskiLocalClosure P ≤ Q ↔ P ≤ Q :=
  ⟨le_zariskiLocalClosure.trans,
    fun h ↦ (zariskiLocalClosure_mono h).trans (zariskiLocalClosure_eq_self Q).le⟩

/-- An object property `P` of schemes that respects open immersions is Zariski-local if and only if
it coincides with its Zariski local closure. -/
theorem isZariskiLocal_iff_zariskiLocalClosure_eq_self {P : ObjectProperty Scheme.{u}}
    (hP : RespectsOpenImmersion P) :
    IsZariskiLocal P ↔ zariskiLocalClosure P = P :=
  ⟨fun _ ↦ zariskiLocalClosure_eq_self P, fun h ↦ h ▸ zariskiLocalClosure_isZariskiLocal hP⟩

/-! ### Nontrivial separation witness: preirreducible reduced schemes -/

/-- The object property of schemes asserting that `X` is topologically preirreducible and
scheme-theoretically reduced. -/
def isPreirreducibleReducedProp : ObjectProperty Scheme.{u} :=
  fun X ↦ PreirreducibleSpace X ∧ IsReduced X

/-- Definitional equality for `isPreirreducibleReducedProp`. -/
lemma isPreirreducibleReducedProp_def :
    isPreirreducibleReducedProp.{u} = fun X : Scheme.{u} ↦ PreirreducibleSpace X ∧ IsReduced X :=
  rfl

/-- Pointwise evaluation equivalence for `isPreirreducibleReducedProp`. -/
@[grind =]
lemma isPreirreducibleReducedProp_apply (X : Scheme.{u}) :
    isPreirreducibleReducedProp X ↔ PreirreducibleSpace X ∧ IsReduced X :=
  Iff.rfl

/-- A scheme satisfies `isPreirreducibleReducedProp` if and only if it is either empty or
integral. -/
theorem isPreirreducibleReducedProp_iff_isEmpty_or_isIntegral {X : Scheme.{u}} :
    isPreirreducibleReducedProp X ↔ IsEmpty X ∨ IsIntegral X := by
  rw [isPreirreducibleReducedProp_apply, isIntegral_iff_irreducibleSpace_and_isReduced]
  refine ⟨fun ⟨hPre, hRed⟩ ↦ ?_, ?_⟩
  · rcases isEmpty_or_nonempty X with hE | hN
    · exact Or.inl hE
    · exact Or.inr ⟨{ toPreirreducibleSpace := hPre, toNonempty := hN }, hRed⟩
  · rintro (hE | ⟨hIrr, hRed⟩)
    · refine ⟨inferInstance, ⟨fun U ↦ ?_⟩⟩
      have hU : U = ⊥ := TopologicalSpace.Opens.ext (Set.eq_empty_of_isEmpty _)
      have : Subsingleton Γ(X, U) :=
        CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty hU)
      infer_instance
    · exact ⟨hIrr.toPreirreducibleSpace, hRed⟩

/-- The property `isPreirreducibleReducedProp` is closed under isomorphisms of schemes. -/
instance instIsClosedUnderIsomorphismsIsPreirreducibleReducedProp :
    isPreirreducibleReducedProp.{u}.IsClosedUnderIsomorphisms where
  of_iso {_ _} e hX := by
    rw [isPreirreducibleReducedProp_iff_isEmpty_or_isIntegral] at hX ⊢
    rcases hX with hE | hI
    · exact Or.inl (Function.isEmpty e.inv)
    · exact Or.inr (IsIntegral.of_isIso e.hom)

/-- The property `isPreirreducibleReducedProp` respects open immersions of schemes. -/
theorem isPreirreducibleReducedProp_respectsOpenImmersion :
    RespectsOpenImmersion isPreirreducibleReducedProp.{u} := by
  intro X _ f _ hY
  rw [isPreirreducibleReducedProp_iff_isEmpty_or_isIntegral] at hY ⊢
  rcases hY with hE | hI
  · exact Or.inl (Function.isEmpty f)
  · rcases isEmpty_or_nonempty X with hEX | hNX
    · exact Or.inl hEX
    · exact Or.inr (isIntegral_of_isOpenImmersion f)

/-- The Zariski local closure of `isPreirreducibleReducedProp` (locally integral schemes) is
Zariski-local. -/
scoped instance instIsZariskiLocalZariskiLocalClosureIsPreirreducibleReducedProp :
    IsZariskiLocal (zariskiLocalClosure isPreirreducibleReducedProp.{u}) :=
  zariskiLocalClosure_isZariskiLocal isPreirreducibleReducedProp_respectsOpenImmersion

/-- The underlying topological space of `Spec (.of ℤ)` is nontrivial (it contains both the generic
point `(0)` and nonzero maximal prime ideals). -/
theorem nontrivial_spec_int : Nontrivial ↥(Spec (.of ℤ)) := by
  have hnotField : ¬ IsField ℤ := by
    intro hF
    obtain ⟨y, hy⟩ := hF.mul_inv_cancel (show (2 : ℤ) ≠ 0 by decide)
    omega
  obtain ⟨I, hI_ne_bot, hI_prime⟩ := Ring.not_isField_iff_exists_prime.mp hnotField
  refine ⟨(⊥ : PrimeSpectrum ℤ), ⟨I, hI_prime⟩, fun h ↦ ?_⟩
  exact hI_ne_bot (congrArg PrimeSpectrum.asIdeal h).symm

/-- The nontrivial scheme `Spec (.of ℤ)` is preirreducible and reduced. -/
theorem isPreirreducibleReducedProp_spec_int :
    isPreirreducibleReducedProp (Spec (.of ℤ)) :=
  isPreirreducibleReducedProp_iff_isEmpty_or_isIntegral.mpr (Or.inr inferInstance)

/-- The affine scheme `Spec (.of ℚ)` is preirreducible and reduced. -/
theorem isPreirreducibleReducedProp_spec_rat :
    isPreirreducibleReducedProp (Spec (.of ℚ)) :=
  isPreirreducibleReducedProp_iff_isEmpty_or_isIntegral.mpr (Or.inr inferInstance)

/-- The underlying topological space of `Spec (.of (ℚ × ℚ))` is nontrivial (it has two distinct
points corresponding to the two factors of `ℚ × ℚ`). -/
theorem nontrivial_spec_rat_prod : Nontrivial ↥(Spec (.of (ℚ × ℚ))) := by
  let pt : Spec (.of ℚ) := Classical.arbitrary _
  let q := coprodMk (Spec (.of ℚ)) (Spec (.of ℚ))
  refine ⟨coprodSpec ℚ ℚ (q (.inl pt)), coprodSpec ℚ ℚ (q (.inr pt)), fun h ↦ ?_⟩
  exact Sum.inl_ne_inr (q.injective ((asIso (coprodSpec ℚ ℚ)).hom.homeomorph.injective h))

/-- The nontrivial scheme `Spec (.of (ℚ × ℚ))` does not satisfy `isPreirreducibleReducedProp`. -/
theorem not_isPreirreducibleReducedProp_spec_rat_prod :
    ¬ isPreirreducibleReducedProp (Spec (.of (ℚ × ℚ))) := by
  rw [isPreirreducibleReducedProp_iff_isEmpty_or_isIntegral]
  rintro (hE | hI)
  · have := nontrivial_spec_rat_prod
    exact not_isEmpty_of_nonempty _ hE
  · rw [affine_isIntegral_iff] at hI
    exact false_of_nontrivial_of_product_domain ℚ ℚ

/-- The nontrivial disconnected scheme `Spec (.of (ℚ × ℚ))` belongs to the Zariski local closure of
`isPreirreducibleReducedProp`, since it is covered by two open copies of `Spec (.of ℚ)`. -/
theorem zariskiLocalClosure_isPreirreducibleReducedProp_spec_rat_prod :
    zariskiLocalClosure isPreirreducibleReducedProp (Spec (.of (ℚ × ℚ))) := by
  have hcoprod : zariskiLocalClosure isPreirreducibleReducedProp
      (Spec (.of ℚ) ⨿ Spec (.of ℚ)) := by
    refine ⟨coprodOpenCover.{0} (Spec (.of ℚ)) (Spec (.of ℚ)), ?_⟩
    rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> exact isPreirreducibleReducedProp_spec_rat
  exact (zariskiLocalClosure isPreirreducibleReducedProp).prop_of_isIso (coprodSpec ℚ ℚ) hcoprod

/-- Although `isPreirreducibleReducedProp` is closed under isomorphisms and respects open
immersions, it is not Zariski-local. -/
theorem not_isZariskiLocal_isPreirreducibleReducedProp :
    ¬ IsZariskiLocal isPreirreducibleReducedProp.{0} := by
  intro h
  have heq := zariskiLocalClosure_eq_self isPreirreducibleReducedProp.{0}
  have hmem := zariskiLocalClosure_isPreirreducibleReducedProp_spec_rat_prod
  rw [heq] at hmem
  exact not_isPreirreducibleReducedProp_spec_rat_prod hmem

/-- Strict inclusion between `isPreirreducibleReducedProp` and its Zariski local closure. -/
theorem isPreirreducibleReducedProp_lt_zariskiLocalClosure :
    isPreirreducibleReducedProp.{0} < zariskiLocalClosure isPreirreducibleReducedProp.{0} :=
  lt_of_le_not_ge le_zariskiLocalClosure fun h ↦
    not_isPreirreducibleReducedProp_spec_rat_prod
      (h _ zariskiLocalClosure_isPreirreducibleReducedProp_spec_rat_prod)

end AlgebraicGeometry
