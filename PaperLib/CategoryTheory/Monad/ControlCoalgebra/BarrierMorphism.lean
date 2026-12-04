module

public import PaperLib.CategoryTheory.Monad.ControlCoalgebra.Basic
public import PaperLib.CategoryTheory.Monad.ControlCoalgebra.PreorderedObject

import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Barrier Morphisms, Control Barrier Morphisms, and Certificate Composition

This module develops the categorical safety and composition theory of barrier morphisms, control
barrier morphisms, and control Lyapunov morphisms over `(F, π)`-control coalgebras.

Given a category `C` with terminal object `⊤_ C` and an endofunctor `F : C ⥤ C` with natural
projection `π : F ⟶ 𝟭 C`:
- `PaperLib.CategoryTheory.UnitClockInterval` models pointed time intervals `ι : I ↪ T` with
  initial point `zeroPt : ⊤_ C ⟶ I` and unit clock `unitClock : I ⟶ F.obj I`, defining autonomous
  solutions `PaperLib.CategoryTheory.UnitClockInterval.IsSolution` and forward-invariant subobjects
  `PaperLib.CategoryTheory.IsForwardInvariantSubobject`.
- `PaperLib.CategoryTheory.BarrierTarget` bundles a comparison target
  `(R, ≤_R, ≤_{F R}, 0_R, σ)` and its comparison property
  `PaperLib.CategoryTheory.BarrierTarget.SatisfiesComparison`, yielding the Categorical Nagumo
  Theorem
  (`PaperLib.CategoryTheory.BarrierTarget.isForwardInvariantSubobject_of_isBarrierMorphism`),
  strict postcomposition (`PaperLib.CategoryTheory.BarrierTarget.IsBarrierMorphism.comp_strict`),
  and the safe-subobject pullback theorem
  (`PaperLib.CategoryTheory.BarrierTarget.isSafeSubobject_iff_isPullback`).
- `PaperLib.CategoryTheory.IsPointSurjective`,
  `PaperLib.CategoryTheory.BarrierTarget.IsAdmissibleLocus`,
  `PaperLib.CategoryTheory.BarrierTarget.IsControlBarrierMorphismWith`,
  `PaperLib.CategoryTheory.BarrierTarget.IsControlBarrierMorphism`,
  `PaperLib.CategoryTheory.BarrierTarget.isForwardInvariantSubobject_closedLoop_of_section`, and
  `PaperLib.CategoryTheory.BarrierTarget.IsLyapunovAdmissibleLocus` formalize admissible loci,
  control barrier morphisms, safe feedback synthesis, and dual control Lyapunov decay.
- `PaperLib.CategoryTheory.BarrierTarget.pullbackTarget`,
  `PaperLib.CategoryTheory.BarrierTarget.composedCert`,
  `PaperLib.CategoryTheory.BarrierTarget.existsUnique_composed_cbm`, and
  `PaperLib.CategoryTheory.BarrierTarget.isForwardInvariantSubobject_composedCert` establish
  composition of control barrier morphisms and forward invariance of the composed safe subobject
  over a target pullback.

## Main declarations
- `PaperLib.CategoryTheory.zeroMorphism`, `PaperLib.CategoryTheory.UnitClockInterval`,
  `PaperLib.CategoryTheory.UnitClockInterval.IsSolution`,
  `PaperLib.CategoryTheory.IsForwardInvariantSubobject`: terminal-factored zero morphisms, pointed
  unit-clock intervals, solutions, and forward invariance.
- `PaperLib.CategoryTheory.BarrierTarget`,
  `PaperLib.CategoryTheory.BarrierTarget.SatisfiesComparison`,
  `PaperLib.CategoryTheory.BarrierTarget.IsBarrierMorphism`,
  `PaperLib.CategoryTheory.BarrierTarget.IsSafeSubobject`,
  `PaperLib.CategoryTheory.BarrierTarget.isForwardInvariantSubobject_of_isBarrierMorphism`,
  `PaperLib.CategoryTheory.BarrierTarget.IsBarrierMorphism.comp_strict`,
  `PaperLib.CategoryTheory.BarrierTarget.isSafeSubobject_iff_isPullback`: comparison targets,
  barrier morphisms, safe subobjects, Categorical Nagumo Theorem, and safe pullback
  characterization.
- `PaperLib.CategoryTheory.IsPointSurjective`,
  `PaperLib.CategoryTheory.BarrierTarget.IsAdmissibleLocus`,
  `PaperLib.CategoryTheory.BarrierTarget.IsControlBarrierMorphismWith`,
  `PaperLib.CategoryTheory.BarrierTarget.IsControlBarrierMorphism`,
  `PaperLib.CategoryTheory.BarrierTarget.isForwardInvariantSubobject_closedLoop_of_section`,
  `PaperLib.CategoryTheory.BarrierTarget.dualDyn`,
  `PaperLib.CategoryTheory.BarrierTarget.IsLyapunovAdmissibleLocus`,
  `PaperLib.CategoryTheory.BarrierTarget.IsLyapunovAdmissibleLocus.isLyapunovDecay_closedLoopDyn`:
  point-surjectivity, admissible loci, control barrier morphisms, and dual Lyapunov decay.
- `PaperLib.CategoryTheory.BarrierTarget.pullbackTarget`,
  `PaperLib.CategoryTheory.BarrierTarget.composedCert`,
  `PaperLib.CategoryTheory.BarrierTarget.isAdmissibleLocus_composedCert`,
  `PaperLib.CategoryTheory.BarrierTarget.isControlBarrierMorphismWith_composedCert`,
  `PaperLib.CategoryTheory.BarrierTarget.existsUnique_composed_cbm`,
  `PaperLib.CategoryTheory.BarrierTarget.isForwardInvariantSubobject_composedCert`: pullback
  targets, certificate composition, and forward invariance of composed safe subobjects.

## References

- Francis Borceux, *Handbook of Categorical Algebra*, Vol. 1, Basic Category Theory, Encyclopedia
  of Mathematics and its Applications 50, Cambridge University Press, 1994,
  doi:10.1017/cbo9780511525858, ISBN 0-521-44178-1.
- Mitio Nagumo, "Über die Lage der Integralkurven gewöhnlicher Differentialgleichungen",
  *Proceedings of the Physico-Mathematical Society of Japan*, 1942, doi:10.11429/ppmsj1919.24.0_551.
- Aaron D. Ames, Xiangru Xu, Jessy W. Grizzle, and Paulo Tabuada, "Control Barrier Function Based
  Quadratic Programs for Safety Critical Systems", *IEEE Transactions on Automatic Control*, 2017,
  doi:10.1109/tac.2016.2638961.
- Aaron D. Ames, Samuel Coogan, Magnus Egerstedt, Gennaro Notomista, Koushil Sreenath, and Paulo
  Tabuada, "Control Barrier Functions: Theory and Applications", *2019 18th European Control
  Conference (ECC)*, 2019, doi:10.23919/ecc.2019.8796030.
-/

public section

universe v u

namespace PaperLib

open _root_.CategoryTheory
open _root_.CategoryTheory.Category _root_.CategoryTheory.Limits

namespace CategoryTheory

section ZeroAndPointSurjective

variable {C : Type u} [Category.{v} C] [HasTerminal C]

/-- The constant zero morphism `X ⟶ R` factoring a distinguished point `zeroR : ⊤_ C ⟶ R` through
the terminal object `⊤_ C`. -/
@[expose]
noncomputable def zeroMorphism {R : C} (zeroR : ⊤_ C ⟶ R) (X : C) : X ⟶ R :=
  terminal.from X ≫ zeroR

lemma zeroMorphism_def {R : C} (zeroR : ⊤_ C ⟶ R) (X : C) :
    zeroMorphism zeroR X = terminal.from X ≫ zeroR := rfl

@[reassoc (attr := simp)]
lemma comp_zeroMorphism {R X Y : C} (f : X ⟶ Y) (zeroR : ⊤_ C ⟶ R) :
    f ≫ zeroMorphism zeroR Y = zeroMorphism zeroR X := by
  rw [zeroMorphism_def, zeroMorphism_def, terminal.comp_from_assoc]

@[simp]
lemma terminal_zeroMorphism {R : C} (zeroR : ⊤_ C ⟶ R) :
    zeroMorphism zeroR (⊤_ C) = zeroR := by
  have hterm : terminal.from (⊤_ C) = 𝟙 (⊤_ C) := Subsingleton.elim _ _
  rw [zeroMorphism_def, hterm, id_comp]

@[reassoc]
lemma pt_comp_zeroMorphism {R X : C} (pt : ⊤_ C ⟶ X) (zeroR : ⊤_ C ⟶ R) :
    pt ≫ zeroMorphism zeroR X = zeroR := by
  rw [comp_zeroMorphism, terminal_zeroMorphism]

/-- A morphism `f : X ⟶ Y` in a category with terminal object `⊤_ C` is *point-surjective* if
postcomposition `(· ≫ f) : (⊤_ C ⟶ X) → (⊤_ C ⟶ Y)` is surjective on global points. -/
@[expose]
def IsPointSurjective {X Y : C} (f : X ⟶ Y) : Prop :=
  Function.Surjective (fun (x : ⊤_ C ⟶ X) ↦ x ≫ f)

lemma isPointSurjective_def {X Y : C} (f : X ⟶ Y) :
    IsPointSurjective f = Function.Surjective (fun (x : ⊤_ C ⟶ X) ↦ x ≫ f) := rfl

@[grind =]
lemma isPointSurjective_iff {X Y : C} (f : X ⟶ Y) :
    IsPointSurjective f ↔ ∀ y : ⊤_ C ⟶ Y, ∃ x : ⊤_ C ⟶ X, x ≫ f = y := Iff.rfl

/-- The identity morphism is point-surjective. -/
lemma isPointSurjective_id (X : C) : IsPointSurjective (𝟙 X) :=
  fun y ↦ ⟨y, comp_id y⟩

/-- Point-surjective morphisms are closed under composition. -/
lemma IsPointSurjective.comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsPointSurjective f) (hg : IsPointSurjective g) : IsPointSurjective (f ≫ g) := by
  rw [isPointSurjective_iff] at hf hg ⊢
  intro z
  obtain ⟨y, rfl⟩ := hg z
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨x, (assoc x f g).symm⟩

/-- Any morphism `f : X ⟶ Y` admitting a section `u : Y ⟶ X` (`u ≫ f = 𝟙 Y`) is both an
epimorphism and point-surjective. -/
lemma epi_and_isPointSurjective_of_section {X Y : C} {f : X ⟶ Y} {u : Y ⟶ X} (hu : u ≫ f = 𝟙 Y) :
    Epi f ∧ IsPointSurjective f := by
  refine ⟨⟨fun g₁ g₂ hg ↦ ?_⟩, (isPointSurjective_iff f).mpr fun y ↦ ⟨y ≫ u, ?_⟩⟩
  · rw [← id_comp g₁, ← hu, assoc, hg, ← assoc, hu, id_comp]
  · rw [assoc, hu, comp_id]

/-- Every split epimorphism is point-surjective. -/
lemma isPointSurjective_of_isSplitEpi {X Y : C} (f : X ⟶ Y) [IsSplitEpi f] :
    IsPointSurjective f :=
  (epi_and_isPointSurjective_of_section (IsSplitEpi.id f)).2

end ZeroAndPointSurjective

section IntervalsAndSolutions

variable {C : Type u} [Category.{v} C] [HasTerminal C]

/-- A *pointed unit-clock interval* inside a pointed time object `(T, zeroT)` for `(F, π)` consists
of an interval object `carrier`, a monomorphism `incl : carrier ⟶ T`, an initial point
`zeroPt : ⊤_ C ⟶ carrier` compatible with `zeroT`, and a unit clock
`unitClock : carrier ⟶ F.obj carrier` projecting to `𝟙 carrier`. -/
structure UnitClockInterval (F : C ⥤ C) (π : F ⟶ 𝟭 C) (T : C) (zeroT : ⊤_ C ⟶ T) where
  /-- The underlying interval object `I`. -/
  carrier : C
  /-- Inclusion morphism `ι : I ⟶ T` into the ambient time object. -/
  incl : carrier ⟶ T
  /-- Monomorphicity of `incl : I ⟶ T`. -/
  mono_incl : Mono incl
  /-- Initial time point `0_I : ⊤_ C ⟶ I`. -/
  zeroPt : ⊤_ C ⟶ carrier
  /-- Compatibility of the initial time point with `zeroT`. -/
  zeroPt_incl : zeroPt ≫ incl = zeroT := by cat_disch
  /-- Unit-clock dynamics `1_I : I ⟶ F.obj I`. -/
  unitClock : carrier ⟶ F.obj carrier
  /-- Bundle projection compatibility `1_I ≫ π_I = 𝟙 I`. -/
  unitClock_proj : unitClock ≫ π.app carrier = 𝟙 carrier := by cat_disch

attribute [instance] UnitClockInterval.mono_incl
attribute [reassoc (attr := simp)] UnitClockInterval.zeroPt_incl UnitClockInterval.unitClock_proj

namespace UnitClockInterval

variable {F : C ⥤ C} {π : F ⟶ 𝟭 C} {T : C} {zeroT : ⊤_ C ⟶ T}

/-- View a `UnitClockInterval` as an autonomous `ControlCoalgebra F π`. -/
@[expose, simps!]
def toAutonomous (I : UnitClockInterval F π T zeroT) : ControlCoalgebra F π :=
  ControlCoalgebra.ofAutonomous I.carrier I.unitClock I.unitClock_proj

lemma toAutonomous_def (I : UnitClockInterval F π T zeroT) :
    I.toAutonomous = ControlCoalgebra.ofAutonomous I.carrier I.unitClock I.unitClock_proj := rfl

/-- A morphism `c : I.carrier ⟶ B` is a *solution* of an autonomous dynamics `fcl : B ⟶ F.obj B` on
`I` if `I.unitClock ≫ F.map c = c ≫ fcl`. -/
@[expose]
def IsSolution (I : UnitClockInterval F π T zeroT) {B : C} (fcl : B ⟶ F.obj B)
    (c : I.carrier ⟶ B) : Prop :=
  I.unitClock ≫ F.map c = c ≫ fcl

lemma isSolution_def (I : UnitClockInterval F π T zeroT) {B : C} (fcl : B ⟶ F.obj B)
    (c : I.carrier ⟶ B) : I.IsSolution fcl c = (I.unitClock ≫ F.map c = c ≫ fcl) := rfl

@[simp, grind =]
lemma isSolution_iff (I : UnitClockInterval F π T zeroT) {B : C} (fcl : B ⟶ F.obj B)
    (c : I.carrier ⟶ B) : I.IsSolution fcl c ↔ I.unitClock ≫ F.map c = c ≫ fcl := Iff.rfl

end UnitClockInterval

/-- A morphism `s : S ⟶ B` is a *forward-invariant subobject* for autonomous dynamics
`fcl : B ⟶ F.obj B` over a family `ℐ` of pointed unit-clock intervals if every solution `c` on
`I ∈ ℐ` starting in `S` (`I.zeroPt ≫ c = x₀ ≫ s`) factors uniquely through `s`. -/
@[expose]
def IsForwardInvariantSubobject {F : C ⥤ C} {π : F ⟶ 𝟭 C} {T : C} {zeroT : ⊤_ C ⟶ T}
    (ℐ : Set (UnitClockInterval F π T zeroT)) {B S : C} (fcl : B ⟶ F.obj B) (s : S ⟶ B) : Prop :=
  ∀ ⦃I : UnitClockInterval F π T zeroT⦄, I ∈ ℐ →
    ∀ (c : I.carrier ⟶ B), I.IsSolution fcl c →
      ∀ (x₀ : ⊤_ C ⟶ S), I.zeroPt ≫ c = x₀ ≫ s →
        ∃! cTilde : I.carrier ⟶ S, cTilde ≫ s = c

lemma isForwardInvariantSubobject_def {F : C ⥤ C} {π : F ⟶ 𝟭 C} {T : C} {zeroT : ⊤_ C ⟶ T}
    (ℐ : Set (UnitClockInterval F π T zeroT)) {B S : C} (fcl : B ⟶ F.obj B) (s : S ⟶ B) :
    IsForwardInvariantSubobject ℐ fcl s =
      (∀ ⦃I : UnitClockInterval F π T zeroT⦄, I ∈ ℐ → ∀ (c : I.carrier ⟶ B), I.IsSolution fcl c →
        ∀ (x₀ : ⊤_ C ⟶ S), I.zeroPt ≫ c = x₀ ≫ s → ∃! cTilde : I.carrier ⟶ S, cTilde ≫ s = c) :=
  rfl

@[grind =]
lemma isForwardInvariantSubobject_iff {F : C ⥤ C} {π : F ⟶ 𝟭 C} {T : C} {zeroT : ⊤_ C ⟶ T}
    (ℐ : Set (UnitClockInterval F π T zeroT)) {B S : C} (fcl : B ⟶ F.obj B) (s : S ⟶ B) :
    IsForwardInvariantSubobject ℐ fcl s ↔
      ∀ ⦃I : UnitClockInterval F π T zeroT⦄, I ∈ ℐ → ∀ (c : I.carrier ⟶ B), I.IsSolution fcl c →
        ∀ (x₀ : ⊤_ C ⟶ S), I.zeroPt ≫ c = x₀ ≫ s → ∃! cTilde : I.carrier ⟶ S, cTilde ≫ s = c :=
  Iff.rfl

end IntervalsAndSolutions

section BarrierTargetAndNagumo

variable {C : Type u} [Category.{v} C] [HasTerminal C]

/-- A *comparison target* `𝓡` for `(F, π)` bundles a measurement object `carrier`, a posetal order
`posetal` on `carrier`, a preorder `dynOrder` on `F.obj carrier`, a distinguished zero point
`zeroPt : ⊤_ C ⟶ carrier`, and an autonomous comparison dynamics `dyn : carrier ⟶ F.obj carrier`
satisfying `dyn ≫ π.app carrier = 𝟙 carrier`. -/
structure BarrierTarget (F : C ⥤ C) (π : F ⟶ 𝟭 C) where
  /-- The underlying measurement object `R`. -/
  carrier : C
  /-- Posetal order structure on incoming morphisms into `R`. -/
  posetal : PosetalObject carrier
  /-- Preordered object structure on incoming morphisms into `F.obj R`. -/
  dynOrder : PreorderedObject (F.obj carrier)
  /-- Distinguished zero point `0_R : ⊤_ C ⟶ R`. -/
  zeroPt : ⊤_ C ⟶ carrier
  /-- Autonomous comparison dynamics `σ : R ⟶ F.obj R`. -/
  dyn : carrier ⟶ F.obj carrier
  /-- Section compatibility `σ ≫ π_R = 𝟙 R`. -/
  dyn_proj : dyn ≫ π.app carrier = 𝟙 carrier := by cat_disch

attribute [reassoc (attr := simp)] BarrierTarget.dyn_proj

namespace BarrierTarget

variable {F : C ⥤ C} {π : F ⟶ 𝟭 C}

/-- View a `BarrierTarget` as an autonomous `ControlCoalgebra F π`. -/
@[expose, simps!]
def toAutonomous (𝓡 : BarrierTarget F π) : ControlCoalgebra F π :=
  ControlCoalgebra.ofAutonomous 𝓡.carrier 𝓡.dyn 𝓡.dyn_proj

lemma toAutonomous_def (𝓡 : BarrierTarget F π) :
    𝓡.toAutonomous = ControlCoalgebra.ofAutonomous 𝓡.carrier 𝓡.dyn 𝓡.dyn_proj := rfl

/-- Constant zero morphism `X ⟶ 𝓡.carrier` factoring `𝓡.zeroPt` through `⊤_ C`. -/
@[expose]
noncomputable def zero (𝓡 : BarrierTarget F π) (X : C) : X ⟶ 𝓡.carrier :=
  zeroMorphism 𝓡.zeroPt X

lemma zero_def (𝓡 : BarrierTarget F π) (X : C) : 𝓡.zero X = zeroMorphism 𝓡.zeroPt X := rfl

@[reassoc (attr := simp)]
lemma comp_zero (𝓡 : BarrierTarget F π) {X Y : C} (f : X ⟶ Y) : f ≫ 𝓡.zero Y = 𝓡.zero X :=
  comp_zeroMorphism f 𝓡.zeroPt

@[simp]
lemma zero_terminal (𝓡 : BarrierTarget F π) : 𝓡.zero (⊤_ C) = 𝓡.zeroPt :=
  terminal_zeroMorphism 𝓡.zeroPt

@[reassoc]
lemma pt_comp_zero (𝓡 : BarrierTarget F π) {X : C} (pt : ⊤_ C ⟶ X) : pt ≫ 𝓡.zero X = 𝓡.zeroPt :=
  pt_comp_zeroMorphism pt 𝓡.zeroPt

/-- The *barrier comparison property* for a comparison target `𝓡` over a family `ℐ` of pointed
unit-clock intervals: any curve `u : I.carrier ⟶ 𝓡.carrier` starting nonnegative (`0_R ≤ u(0_I)`)
and satisfying the differential/comparison inequality `u ≫ σ ≤ 1_I ≫ F(u)` remains nonnegative
(`0_I ≤ u`) throughout `I`. -/
@[expose]
def SatisfiesComparison (𝓡 : BarrierTarget F π) {T : C} {zeroT : ⊤_ C ⟶ T}
    (ℐ : Set (UnitClockInterval F π T zeroT)) : Prop :=
  ∀ ⦃I : UnitClockInterval F π T zeroT⦄, I ∈ ℐ →
    ∀ (u : I.carrier ⟶ 𝓡.carrier),
      𝓡.posetal.Le 𝓡.zeroPt (I.zeroPt ≫ u) →
      𝓡.dynOrder.Le (u ≫ 𝓡.dyn) (I.unitClock ≫ F.map u) →
      𝓡.posetal.Le (𝓡.zero I.carrier) u

lemma satisfiesComparison_def (𝓡 : BarrierTarget F π) {T : C} {zeroT : ⊤_ C ⟶ T}
    (ℐ : Set (UnitClockInterval F π T zeroT)) :
    𝓡.SatisfiesComparison ℐ =
      (∀ ⦃I : UnitClockInterval F π T zeroT⦄, I ∈ ℐ → ∀ (u : I.carrier ⟶ 𝓡.carrier),
        𝓡.posetal.Le 𝓡.zeroPt (I.zeroPt ≫ u) →
        𝓡.dynOrder.Le (u ≫ 𝓡.dyn) (I.unitClock ≫ F.map u) →
        𝓡.posetal.Le (𝓡.zero I.carrier) u) := rfl

@[grind =]
lemma satisfiesComparison_iff (𝓡 : BarrierTarget F π) {T : C} {zeroT : ⊤_ C ⟶ T}
    (ℐ : Set (UnitClockInterval F π T zeroT)) :
    𝓡.SatisfiesComparison ℐ ↔
      ∀ ⦃I : UnitClockInterval F π T zeroT⦄, I ∈ ℐ → ∀ (u : I.carrier ⟶ 𝓡.carrier),
        𝓡.posetal.Le 𝓡.zeroPt (I.zeroPt ≫ u) →
        𝓡.dynOrder.Le (u ≫ 𝓡.dyn) (I.unitClock ≫ F.map u) →
        𝓡.posetal.Le (𝓡.zero I.carrier) u := Iff.rfl

/-- A morphism `h : B ⟶ 𝓡.carrier` is a *barrier morphism* for autonomous dynamics
`fcl : B ⟶ F.obj B` if `h ≫ 𝓡.dyn ≤ fcl ≫ F.map h` in `𝓡.dynOrder`. -/
@[expose]
def IsBarrierMorphism (𝓡 : BarrierTarget F π) {B : C} (fcl : B ⟶ F.obj B)
    (h : B ⟶ 𝓡.carrier) : Prop :=
  𝓡.dynOrder.Le (h ≫ 𝓡.dyn) (fcl ≫ F.map h)

lemma isBarrierMorphism_def (𝓡 : BarrierTarget F π) {B : C} (fcl : B ⟶ F.obj B)
    (h : B ⟶ 𝓡.carrier) :
    𝓡.IsBarrierMorphism fcl h = 𝓡.dynOrder.Le (h ≫ 𝓡.dyn) (fcl ≫ F.map h) := rfl

@[simp, grind =]
lemma isBarrierMorphism_iff (𝓡 : BarrierTarget F π) {B : C} (fcl : B ⟶ F.obj B)
    (h : B ⟶ 𝓡.carrier) :
    𝓡.IsBarrierMorphism fcl h ↔ 𝓡.dynOrder.Le (h ≫ 𝓡.dyn) (fcl ≫ F.map h) := Iff.rfl

/-- A morphism `s : S ⟶ B` is a *safe subobject* for `h : B ⟶ 𝓡.carrier` if `s` is a lax equalizer
of `(𝓡.zero B, h)` with respect to `𝓡.posetal`. -/
@[expose]
def IsSafeSubobject (𝓡 : BarrierTarget F π) {B S : C} (h : B ⟶ 𝓡.carrier) (s : S ⟶ B) : Prop :=
  𝓡.posetal.toPreorderedObject.IsLaxEqualizer (𝓡.zero B) h s

lemma isSafeSubobject_def (𝓡 : BarrierTarget F π) {B S : C} (h : B ⟶ 𝓡.carrier) (s : S ⟶ B) :
    𝓡.IsSafeSubobject h s = 𝓡.posetal.toPreorderedObject.IsLaxEqualizer (𝓡.zero B) h s := rfl

@[simp, grind =]
lemma isSafeSubobject_iff (𝓡 : BarrierTarget F π) {B S : C} (h : B ⟶ 𝓡.carrier) (s : S ⟶ B) :
    𝓡.IsSafeSubobject h s ↔ 𝓡.posetal.toPreorderedObject.IsLaxEqualizer (𝓡.zero B) h s := Iff.rfl

/-- **Categorical Nagumo Theorem**: if `𝓡` satisfies the barrier comparison property over `ℐ`,
`h : B ⟶ 𝓡.carrier` is a barrier morphism for `fcl : B ⟶ F.obj B`, and `s : S ⟶ B` is a safe
subobject of `h`, then `s` is forward invariant for `fcl` over `ℐ`. -/
theorem isForwardInvariantSubobject_of_isBarrierMorphism {T : C} {zeroT : ⊤_ C ⟶ T}
    {ℐ : Set (UnitClockInterval F π T zeroT)} {𝓡 : BarrierTarget F π}
    (hcomp : 𝓡.SatisfiesComparison ℐ) {B S : C} {fcl : B ⟶ F.obj B} {h : B ⟶ 𝓡.carrier}
    (hbar : 𝓡.IsBarrierMorphism fcl h) {s : S ⟶ B} (hsafe : 𝓡.IsSafeSubobject h s) :
    IsForwardInvariantSubobject ℐ fcl s := by
  intro I hI c hc x₀ hx₀
  have hsafe' := (isSafeSubobject_iff 𝓡 h s).mp hsafe
  have hbar' := (isBarrierMorphism_iff 𝓡 fcl h).mp hbar
  have hc' := (I.isSolution_iff fcl c).mp hc
  have hinit : 𝓡.posetal.Le 𝓡.zeroPt (I.zeroPt ≫ (c ≫ h)) := by
    have hs_le := 𝓡.posetal.toPreorderedObject.le_comp_left x₀ hsafe'.le
    simpa only [assoc, comp_zero, zero_terminal, reassoc_of% hx₀] using hs_le
  have hdyn : 𝓡.dynOrder.Le ((c ≫ h) ≫ 𝓡.dyn) (I.unitClock ≫ F.map (c ≫ h)) := by
    have hc_le := 𝓡.dynOrder.le_comp_left c hbar'
    simpa only [assoc, F.map_comp, reassoc_of% hc'] using hc_le
  have hpos : 𝓡.posetal.Le (c ≫ 𝓡.zero B) (c ≫ h) := by
    simpa only [comp_zero] using hcomp hI (c ≫ h) hinit hdyn
  exact hsafe'.existsUnique_lift c hpos

/-- Strict postcomposition of barrier morphisms: if `h : B ⟶ 𝓡.carrier` is a barrier morphism and
`m : 𝓡.carrier ⟶ 𝓡'.carrier` intertwines the target dynamics (`𝓡.dyn ≫ F.map m = m ≫ 𝓡'.dyn`) with
`F.map m` monotone between `𝓡.dynOrder` and `𝓡'.dynOrder`, then `h ≫ m` is a barrier morphism. -/
theorem IsBarrierMorphism.comp_strict {𝓡 𝓡' : BarrierTarget F π} {B : C} {fcl : B ⟶ F.obj B}
    {h : B ⟶ 𝓡.carrier} (hbar : 𝓡.IsBarrierMorphism fcl h) (m : 𝓡.carrier ⟶ 𝓡'.carrier)
    (hm_dyn : 𝓡.dyn ≫ F.map m = m ≫ 𝓡'.dyn)
    (hm_mono : PreorderedObject.IsMonotone 𝓡.dynOrder 𝓡'.dynOrder (F.map m)) :
    𝓡'.IsBarrierMorphism fcl (h ≫ m) := by
  rw [isBarrierMorphism_iff] at hbar ⊢
  have hstep := (PreorderedObject.isMonotone_iff 𝓡.dynOrder 𝓡'.dynOrder (F.map m)).mp hm_mono hbar
  simpa only [assoc, hm_dyn, F.map_comp] using hstep

/-- Inverse-image pullback characterization of the safe subobject: when `rpos : Rpos ⟶ 𝓡.carrier`
is the target positivity subobject `𝓡.IsSafeSubobject (𝟙 𝓡.carrier) rpos`, a morphism `s : S ⟶ B`
is a safe subobject of `h : B ⟶ 𝓡.carrier` iff `s` is a pullback of `rpos` along `h`. -/
theorem isSafeSubobject_iff_isPullback (𝓡 : BarrierTarget F π) {Rpos : C} {rpos : Rpos ⟶ 𝓡.carrier}
    (hrpos : 𝓡.IsSafeSubobject (𝟙 𝓡.carrier) rpos) {B S : C} (h : B ⟶ 𝓡.carrier) (s : S ⟶ B) :
    𝓡.IsSafeSubobject h s ↔ ∃ g : S ⟶ Rpos, IsPullback s g h rpos := by
  rw [isSafeSubobject_iff, zero_def, zeroMorphism_def] at hrpos ⊢
  exact PreorderedObject.IsLaxEqualizer.pullback_iff hrpos h s

end BarrierTarget

end BarrierTargetAndNagumo

section FeedbackFromSection

variable {C : Type u} [Category.{v} C] {F : C ⥤ C} {π : F ⟶ 𝟭 C}

/-- Any section `u : P.base ⟶ A` of the composite projection `a ≫ P.proj` induces a feedback
controller `u ≫ a : P.base ⟶ P.bundle` for `P`. -/
theorem BarrierTarget.IsAdmissibleLocus.isFeedback_of_section {P : ControlCoalgebra F π} {A : C}
    {a : A ⟶ P.bundle} {u : P.base ⟶ A} (hu : u ≫ (a ≫ P.proj) = 𝟙 P.base) :
    P.IsFeedback (u ≫ a) := by
  rw [ControlCoalgebra.isFeedback_iff, assoc, hu]

end FeedbackFromSection

section ControlBarrierAndLyapunov

variable {C : Type u} [Category.{v} C] [HasTerminal C] {F : C ⥤ C} {π : F ⟶ 𝟭 C}

namespace BarrierTarget

/-- A morphism `a : A ⟶ P.bundle` is an *admissible locus* of `h : P.base ⟶ 𝓡.carrier` for a
control coalgebra `P` if `a` is a lax equalizer of `(P.proj ≫ h ≫ 𝓡.dyn, P.dyn ≫ F.map h)` with
respect to `𝓡.dynOrder`. -/
@[expose]
def IsAdmissibleLocus (𝓡 : BarrierTarget F π) (P : ControlCoalgebra F π)
    (h : P.base ⟶ 𝓡.carrier) {A : C} (a : A ⟶ P.bundle) : Prop :=
  𝓡.dynOrder.IsLaxEqualizer (P.proj ≫ h ≫ 𝓡.dyn) (P.dyn ≫ F.map h) a

lemma isAdmissibleLocus_def (𝓡 : BarrierTarget F π) (P : ControlCoalgebra F π)
    (h : P.base ⟶ 𝓡.carrier) {A : C} (a : A ⟶ P.bundle) :
    𝓡.IsAdmissibleLocus P h a =
      𝓡.dynOrder.IsLaxEqualizer (P.proj ≫ h ≫ 𝓡.dyn) (P.dyn ≫ F.map h) a := rfl

@[simp, grind =]
lemma isAdmissibleLocus_iff (𝓡 : BarrierTarget F π) (P : ControlCoalgebra F π)
    (h : P.base ⟶ 𝓡.carrier) {A : C} (a : A ⟶ P.bundle) :
    𝓡.IsAdmissibleLocus P h a ↔
      𝓡.dynOrder.IsLaxEqualizer (P.proj ≫ h ≫ 𝓡.dyn) (P.dyn ≫ F.map h) a := Iff.rfl

/-- Uniqueness of the admissible locus up to canonical isomorphism over `P.bundle`. -/
noncomputable def IsAdmissibleLocus.isoUnique {𝓡 : BarrierTarget F π} {P : ControlCoalgebra F π}
    {h : P.base ⟶ 𝓡.carrier} {A₁ A₂ : C} {a₁ : A₁ ⟶ P.bundle} {a₂ : A₂ ⟶ P.bundle}
    (ha₁ : 𝓡.IsAdmissibleLocus P h a₁) (ha₂ : 𝓡.IsAdmissibleLocus P h a₂) : A₁ ≅ A₂ :=
  PreorderedObject.IsLaxEqualizer.isoUnique ha₁ ha₂

@[reassoc (attr := simp)]
lemma IsAdmissibleLocus.isoUnique_hom_comp {𝓡 : BarrierTarget F π} {P : ControlCoalgebra F π}
    {h : P.base ⟶ 𝓡.carrier} {A₁ A₂ : C} {a₁ : A₁ ⟶ P.bundle} {a₂ : A₂ ⟶ P.bundle}
    (ha₁ : 𝓡.IsAdmissibleLocus P h a₁) (ha₂ : 𝓡.IsAdmissibleLocus P h a₂) :
    (ha₁.isoUnique ha₂).hom ≫ a₂ = a₁ :=
  PreorderedObject.IsLaxEqualizer.isoUnique_hom_comp ha₁ ha₂

@[reassoc (attr := simp)]
lemma IsAdmissibleLocus.isoUnique_inv_comp {𝓡 : BarrierTarget F π} {P : ControlCoalgebra F π}
    {h : P.base ⟶ 𝓡.carrier} {A₁ A₂ : C} {a₁ : A₁ ⟶ P.bundle} {a₂ : A₂ ⟶ P.bundle}
    (ha₁ : 𝓡.IsAdmissibleLocus P h a₁) (ha₂ : 𝓡.IsAdmissibleLocus P h a₂) :
    (ha₁.isoUnique ha₂).inv ≫ a₁ = a₂ :=
  PreorderedObject.IsLaxEqualizer.isoUnique_inv_comp ha₁ ha₂

/-- A morphism `h : P.base ⟶ 𝓡.carrier` is a *control barrier morphism with admissible locus*
`a : A ⟶ P.bundle` if `a` is an admissible locus of `h` and the state projection `a ≫ P.proj` is
both an epimorphism and point-surjective. -/
@[expose]
def IsControlBarrierMorphismWith (𝓡 : BarrierTarget F π) (P : ControlCoalgebra F π)
    (h : P.base ⟶ 𝓡.carrier) {A : C} (a : A ⟶ P.bundle) : Prop :=
  𝓡.IsAdmissibleLocus P h a ∧ Epi (a ≫ P.proj) ∧ IsPointSurjective (a ≫ P.proj)

lemma isControlBarrierMorphismWith_def (𝓡 : BarrierTarget F π) (P : ControlCoalgebra F π)
    (h : P.base ⟶ 𝓡.carrier) {A : C} (a : A ⟶ P.bundle) :
    𝓡.IsControlBarrierMorphismWith P h a =
      (𝓡.IsAdmissibleLocus P h a ∧ Epi (a ≫ P.proj) ∧ IsPointSurjective (a ≫ P.proj)) := rfl

@[grind =]
lemma isControlBarrierMorphismWith_iff (𝓡 : BarrierTarget F π) (P : ControlCoalgebra F π)
    (h : P.base ⟶ 𝓡.carrier) {A : C} (a : A ⟶ P.bundle) :
    𝓡.IsControlBarrierMorphismWith P h a ↔
      𝓡.IsAdmissibleLocus P h a ∧ Epi (a ≫ P.proj) ∧ IsPointSurjective (a ≫ P.proj) := Iff.rfl

/-- A morphism `h : P.base ⟶ 𝓡.carrier` is a *control barrier morphism* for `P` if it admits an
admissible locus whose composite projection to `P.base` is an epimorphism and point-surjective. -/
@[expose]
def IsControlBarrierMorphism (𝓡 : BarrierTarget F π) (P : ControlCoalgebra F π)
    (h : P.base ⟶ 𝓡.carrier) : Prop :=
  ∃ (A : C) (a : A ⟶ P.bundle), 𝓡.IsControlBarrierMorphismWith P h a

lemma isControlBarrierMorphism_def (𝓡 : BarrierTarget F π) (P : ControlCoalgebra F π)
    (h : P.base ⟶ 𝓡.carrier) :
    𝓡.IsControlBarrierMorphism P h =
      ∃ (A : C) (a : A ⟶ P.bundle), 𝓡.IsControlBarrierMorphismWith P h a := rfl

@[grind =]
lemma isControlBarrierMorphism_iff (𝓡 : BarrierTarget F π) (P : ControlCoalgebra F π)
    (h : P.base ⟶ 𝓡.carrier) :
    𝓡.IsControlBarrierMorphism P h ↔
      ∃ (A : C) (a : A ⟶ P.bundle), 𝓡.IsControlBarrierMorphismWith P h a := Iff.rfl

/-- Transfer `IsControlBarrierMorphismWith` along any isomorphism `i : A' ≅ A` over `P.bundle`. -/
lemma IsControlBarrierMorphismWith.ofIso {𝓡 : BarrierTarget F π} {P : ControlCoalgebra F π}
    {h : P.base ⟶ 𝓡.carrier} {A A' : C} {a : A ⟶ P.bundle} {a' : A' ⟶ P.bundle}
    (hcbm : 𝓡.IsControlBarrierMorphismWith P h a) (i : A' ≅ A) (hi : i.hom ≫ a = a') :
    𝓡.IsControlBarrierMorphismWith P h a' := by
  rcases hcbm with ⟨ha, hepi, hps⟩
  have hproj : i.hom ≫ (a ≫ P.proj) = a' ≫ P.proj := by rw [← assoc, hi]
  refine ⟨ha.ofIso i hi, ?_, ?_⟩
  · rw [← hproj]; exact epi_comp i.hom (a ≫ P.proj)
  · rw [← hproj]; exact (isPointSurjective_of_isSplitEpi i.hom).comp hps

/-- If `h` is a control barrier morphism with admissible locus `a₁`, then `h` is also a control
barrier morphism with any other admissible locus `a₂`. -/
lemma IsControlBarrierMorphismWith.of_isAdmissibleLocus {𝓡 : BarrierTarget F π}
    {P : ControlCoalgebra F π} {h : P.base ⟶ 𝓡.carrier} {A₁ A₂ : C}
    {a₁ : A₁ ⟶ P.bundle} {a₂ : A₂ ⟶ P.bundle}
    (hcbm : 𝓡.IsControlBarrierMorphismWith P h a₁) (ha₂ : 𝓡.IsAdmissibleLocus P h a₂) :
    𝓡.IsControlBarrierMorphismWith P h a₂ :=
  hcbm.ofIso (ha₂.isoUnique hcbm.1) (ha₂.isoUnique_hom_comp hcbm.1)

/-- For an autonomous control coalgebra `ControlCoalgebra.ofAutonomous B fcl hfcl`, any barrier
morphism `h : B ⟶ 𝓡.carrier` is a control barrier morphism with trivial admissible locus `𝟙 B`. -/
theorem IsBarrierMorphism.isControlBarrierMorphismWith_ofAutonomous {𝓡 : BarrierTarget F π}
    {B : C} {fcl : B ⟶ F.obj B} (hfcl : fcl ≫ π.app B = 𝟙 B) {h : B ⟶ 𝓡.carrier}
    (hbar : 𝓡.IsBarrierMorphism fcl h) :
    let P := ControlCoalgebra.ofAutonomous B fcl hfcl
    𝓡.IsControlBarrierMorphismWith P h (𝟙 P.bundle) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [isAdmissibleLocus_iff]
    refine PreorderedObject.IsLaxEqualizer.id_of_le ?_
    change 𝓡.dynOrder.Le ((𝟙 B : B ⟶ B) ≫ h ≫ 𝓡.dyn) (fcl ≫ F.map h)
    rw [id_comp]
    exact (isBarrierMorphism_iff 𝓡 fcl h).mp hbar
  · change Epi (𝟙 B ≫ 𝟙 B); rw [id_comp]; infer_instance
  · change IsPointSurjective (𝟙 B ≫ 𝟙 B); rw [id_comp]; exact isPointSurjective_id B

/-- If `a : A ⟶ P.bundle` is an admissible locus of `h` and `u : P.base ⟶ A` is a section of
`a ≫ P.proj`, then `h` is a barrier morphism for `P.closedLoopDyn (u ≫ a)`. -/
theorem IsAdmissibleLocus.isBarrierMorphism_closedLoopDyn {𝓡 : BarrierTarget F π}
    {P : ControlCoalgebra F π} {h : P.base ⟶ 𝓡.carrier} {A : C} {a : A ⟶ P.bundle}
    (ha : 𝓡.IsAdmissibleLocus P h a) {u : P.base ⟶ A} (hu : u ≫ (a ≫ P.proj) = 𝟙 P.base) :
    𝓡.IsBarrierMorphism (P.closedLoopDyn (u ≫ a)) h := by
  rw [isBarrierMorphism_iff, ControlCoalgebra.closedLoopDyn_def]
  have hle := 𝓡.dynOrder.le_comp_left u (((isAdmissibleLocus_iff 𝓡 P h a).mp ha).le)
  have hlhs : u ≫ (a ≫ (P.proj ≫ h ≫ 𝓡.dyn)) = h ≫ 𝓡.dyn := by
    rw [← assoc, ← assoc, assoc u a P.proj, hu, id_comp]
  simpa only [hlhs, assoc] using hle

/-- **Safe Control Theorem**: under the barrier comparison property `𝓡.SatisfiesComparison ℐ`,
given an admissible locus `a : A ⟶ P.bundle` of `h` and any section `u : P.base ⟶ A` of
`a ≫ P.proj`, the induced controller `k = u ≫ a` is a feedback controller making `h` a closed-loop
barrier morphism and rendering every safe subobject `s : S ⟶ P.base` forward invariant. -/
theorem isForwardInvariantSubobject_closedLoop_of_section {T : C} {zeroT : ⊤_ C ⟶ T}
    {ℐ : Set (UnitClockInterval F π T zeroT)} {𝓡 : BarrierTarget F π}
    (hcomp : 𝓡.SatisfiesComparison ℐ) {P : ControlCoalgebra F π} {h : P.base ⟶ 𝓡.carrier}
    {A : C} {a : A ⟶ P.bundle} (ha : 𝓡.IsAdmissibleLocus P h a)
    {u : P.base ⟶ A} (hu : u ≫ (a ≫ P.proj) = 𝟙 P.base)
    {S : C} {s : S ⟶ P.base} (hsafe : 𝓡.IsSafeSubobject h s) :
    P.IsFeedback (u ≫ a) ∧
      𝓡.IsBarrierMorphism (P.closedLoopDyn (u ≫ a)) h ∧
      IsForwardInvariantSubobject ℐ (P.closedLoopDyn (u ≫ a)) s :=
  ⟨IsAdmissibleLocus.isFeedback_of_section hu, ha.isBarrierMorphism_closedLoopDyn hu,
   isForwardInvariantSubobject_of_isBarrierMorphism hcomp (ha.isBarrierMorphism_closedLoopDyn hu)
     hsafe⟩

/-- Specialization of the Safe Control Theorem to an `IsControlBarrierMorphismWith` witness. -/
theorem IsControlBarrierMorphismWith.isForwardInvariantSubobject_closedLoop
    {T : C} {zeroT : ⊤_ C ⟶ T} {ℐ : Set (UnitClockInterval F π T zeroT)} {𝓡 : BarrierTarget F π}
    (hcomp : 𝓡.SatisfiesComparison ℐ) {P : ControlCoalgebra F π} {h : P.base ⟶ 𝓡.carrier}
    {A : C} {a : A ⟶ P.bundle} (hcbm : 𝓡.IsControlBarrierMorphismWith P h a)
    {u : P.base ⟶ A} (hu : u ≫ (a ≫ P.proj) = 𝟙 P.base)
    {S : C} {s : S ⟶ P.base} (hsafe : 𝓡.IsSafeSubobject h s) :
    P.IsFeedback (u ≫ a) ∧
      𝓡.IsBarrierMorphism (P.closedLoopDyn (u ≫ a)) h ∧
      IsForwardInvariantSubobject ℐ (P.closedLoopDyn (u ≫ a)) s :=
  isForwardInvariantSubobject_closedLoop_of_section hcomp hcbm.1 hu hsafe

/-- Order-dual dynamics target `𝓡.dualDyn`, reversing `𝓡.dynOrder` on `F.obj 𝓡.carrier` to encode
Lyapunov decay inequalities `F(V) ∘ f ≤ σ_V ∘ V ∘ p` via barrier admissibility. -/
@[expose, implicit_reducible, simps]
def dualDyn (𝓡 : BarrierTarget F π) : BarrierTarget F π where
  carrier := 𝓡.carrier
  posetal := 𝓡.posetal
  dynOrder := 𝓡.dynOrder.dual
  zeroPt := 𝓡.zeroPt
  dyn := 𝓡.dyn
  dyn_proj := 𝓡.dyn_proj

lemma dualDyn_def (𝓡 : BarrierTarget F π) :
    𝓡.dualDyn = ⟨𝓡.carrier, 𝓡.posetal, 𝓡.dynOrder.dual, 𝓡.zeroPt, 𝓡.dyn, 𝓡.dyn_proj⟩ := rfl

/-- A morphism `aV : A ⟶ P.bundle` is a *Lyapunov admissible locus* of `V : P.base ⟶ 𝓡.carrier` if
`aV` is a lax equalizer of `(P.dyn ≫ F.map V, P.proj ≫ V ≫ 𝓡.dyn)` with respect to `𝓡.dynOrder`. -/
@[expose]
def IsLyapunovAdmissibleLocus (𝓡 : BarrierTarget F π) (P : ControlCoalgebra F π)
    (V : P.base ⟶ 𝓡.carrier) {A : C} (aV : A ⟶ P.bundle) : Prop :=
  𝓡.dynOrder.IsLaxEqualizer (P.dyn ≫ F.map V) (P.proj ≫ V ≫ 𝓡.dyn) aV

lemma isLyapunovAdmissibleLocus_def (𝓡 : BarrierTarget F π) (P : ControlCoalgebra F π)
    (V : P.base ⟶ 𝓡.carrier) {A : C} (aV : A ⟶ P.bundle) :
    𝓡.IsLyapunovAdmissibleLocus P V aV =
      𝓡.dynOrder.IsLaxEqualizer (P.dyn ≫ F.map V) (P.proj ≫ V ≫ 𝓡.dyn) aV := rfl

@[simp, grind =]
lemma isLyapunovAdmissibleLocus_iff (𝓡 : BarrierTarget F π) (P : ControlCoalgebra F π)
    (V : P.base ⟶ 𝓡.carrier) {A : C} (aV : A ⟶ P.bundle) :
    𝓡.IsLyapunovAdmissibleLocus P V aV ↔
      𝓡.dynOrder.IsLaxEqualizer (P.dyn ≫ F.map V) (P.proj ≫ V ≫ 𝓡.dyn) aV := Iff.rfl

/-- A Lyapunov admissible locus for `𝓡` is equivalently a barrier admissible locus for
`𝓡.dualDyn`. -/
lemma isLyapunovAdmissibleLocus_iff_dualDyn (𝓡 : BarrierTarget F π) (P : ControlCoalgebra F π)
    (V : P.base ⟶ 𝓡.carrier) {A : C} (aV : A ⟶ P.bundle) :
    𝓡.IsLyapunovAdmissibleLocus P V aV ↔ 𝓡.dualDyn.IsAdmissibleLocus P V aV := by
  simp only [isLyapunovAdmissibleLocus_iff, isAdmissibleLocus_iff, dualDyn_dynOrder, dualDyn_dyn,
    PreorderedObject.isLaxEqualizer_iff, PreorderedObject.dual_le_iff]

/-- Any section `uV : P.base ⟶ A` of `aV ≫ P.proj` for a Lyapunov admissible locus `aV` yields a
closed-loop feedback `uV ≫ aV` satisfying the Lyapunov decay inequality
`P.closedLoopDyn (uV ≫ aV) ≫ F.map V ≤ V ≫ 𝓡.dyn`. -/
theorem IsLyapunovAdmissibleLocus.isLyapunovDecay_closedLoopDyn {𝓡 : BarrierTarget F π}
    {P : ControlCoalgebra F π} {V : P.base ⟶ 𝓡.carrier} {A : C} {aV : A ⟶ P.bundle}
    (haV : 𝓡.IsLyapunovAdmissibleLocus P V aV) {uV : P.base ⟶ A}
    (huV : uV ≫ (aV ≫ P.proj) = 𝟙 P.base) :
    𝓡.dynOrder.Le (P.closedLoopDyn (uV ≫ aV) ≫ F.map V) (V ≫ 𝓡.dyn) := by
  have hdual := (isLyapunovAdmissibleLocus_iff_dualDyn 𝓡 P V aV).mp haV
  have hbar := (isBarrierMorphism_iff 𝓡.dualDyn (P.closedLoopDyn (uV ≫ aV)) V).mp
    (hdual.isBarrierMorphism_closedLoopDyn huV)
  exact (PreorderedObject.dual_le_iff 𝓡.dynOrder _ _).mp hbar

end BarrierTarget

end ControlBarrierAndLyapunov

section PullbackHelpers

variable {C : Type u} [Category.{v} C] {F : C ⥤ C} {π : F ⟶ 𝟭 C}

/-- Subsystem certificate pullback helper: for a morphism `φ : P ⟶ P'` of control coalgebras and
any certificate `χBar : P'.base ⟶ R`, the pulled-back state map `φ.baseMap ≫ χBar` intertwines
`P.dyn` with `φ.bundleMap ≫ P'.dyn ≫ F.map χBar`. -/
@[reassoc]
lemma ControlCoalgebra.Hom.dyn_map_comp {P P' : ControlCoalgebra F π} (φ : P ⟶ P') {R : C}
    (χBar : P'.base ⟶ R) :
    P.dyn ≫ F.map (φ.baseMap ≫ χBar) = φ.bundleMap ≫ P'.dyn ≫ F.map χBar := by
  rw [F.map_comp, ← assoc, ← φ.comm_dyn, assoc]

/-- The unique composed certificate `χ : B ⟶ R` induced into a target pullback `hR` by compatible
component certificates `χ₁ : B ⟶ R₁` and `χ₂ : B ⟶ R₂` (`χ₁ ≫ n₁ = χ₂ ≫ n₂`). -/
@[expose]
noncomputable def BarrierTarget.composedCert {R₁ R₂ R₀ R B : C} {n₁ : R₁ ⟶ R₀} {n₂ : R₂ ⟶ R₀}
    {p₁R : R ⟶ R₁} {p₂R : R ⟶ R₂} (hR : IsPullback p₁R p₂R n₁ n₂)
    {χ₁ : B ⟶ R₁} {χ₂ : B ⟶ R₂} (hcompat : χ₁ ≫ n₁ = χ₂ ≫ n₂) : B ⟶ R :=
  hR.lift χ₁ χ₂ hcompat

lemma BarrierTarget.composedCert_def {R₁ R₂ R₀ R B : C} {n₁ : R₁ ⟶ R₀} {n₂ : R₂ ⟶ R₀}
    {p₁R : R ⟶ R₁} {p₂R : R ⟶ R₂} (hR : IsPullback p₁R p₂R n₁ n₂)
    {χ₁ : B ⟶ R₁} {χ₂ : B ⟶ R₂} (hcompat : χ₁ ≫ n₁ = χ₂ ≫ n₂) :
    BarrierTarget.composedCert hR hcompat = hR.lift χ₁ χ₂ hcompat := rfl

@[reassoc (attr := simp)]
lemma BarrierTarget.composedCert_fst {R₁ R₂ R₀ R B : C} {n₁ : R₁ ⟶ R₀} {n₂ : R₂ ⟶ R₀}
    {p₁R : R ⟶ R₁} {p₂R : R ⟶ R₂} (hR : IsPullback p₁R p₂R n₁ n₂)
    {χ₁ : B ⟶ R₁} {χ₂ : B ⟶ R₂} (hcompat : χ₁ ≫ n₁ = χ₂ ≫ n₂) :
    BarrierTarget.composedCert hR hcompat ≫ p₁R = χ₁ := hR.lift_fst χ₁ χ₂ hcompat

@[reassoc (attr := simp)]
lemma BarrierTarget.composedCert_snd {R₁ R₂ R₀ R B : C} {n₁ : R₁ ⟶ R₀} {n₂ : R₂ ⟶ R₀}
    {p₁R : R ⟶ R₁} {p₂R : R ⟶ R₂} (hR : IsPullback p₁R p₂R n₁ n₂)
    {χ₁ : B ⟶ R₁} {χ₂ : B ⟶ R₂} (hcompat : χ₁ ≫ n₁ = χ₂ ≫ n₂) :
    BarrierTarget.composedCert hR hcompat ≫ p₂R = χ₂ := hR.lift_snd χ₁ χ₂ hcompat

/-- Uniqueness of `composedCert` among morphisms projecting to `χ₁` and `χ₂`. -/
lemma BarrierTarget.composedCert_unique {R₁ R₂ R₀ R B : C} {n₁ : R₁ ⟶ R₀} {n₂ : R₂ ⟶ R₀}
    {p₁R : R ⟶ R₁} {p₂R : R ⟶ R₂} (hR : IsPullback p₁R p₂R n₁ n₂)
    {χ₁ : B ⟶ R₁} {χ₂ : B ⟶ R₂} (hcompat : χ₁ ≫ n₁ = χ₂ ≫ n₂)
    {χ : B ⟶ R} (h₁ : χ ≫ p₁R = χ₁) (h₂ : χ ≫ p₂R = χ₂) :
    χ = BarrierTarget.composedCert hR hcompat :=
  hR.hom_ext (h₁.trans (BarrierTarget.composedCert_fst hR hcompat).symm)
    (h₂.trans (BarrierTarget.composedCert_snd hR hcompat).symm)

end PullbackHelpers

section CertificateComposition

variable {C : Type u} [Category.{v} C] [HasTerminal C] {F : C ⥤ C} {π : F ⟶ 𝟭 C}

namespace BarrierTarget

/-- Composed comparison target `R = R₁ ×_{R₀} R₂` built from two comparison targets `𝓡₁`, `𝓡₂`
connected to `(R₀, σ₀)` via strict autonomous morphisms `n₁`, `n₂`, equipped with a posetal order
`posR` on `R`, a distinguished zero point `zeroR`, the projection-induced preorder on `F.obj R`, and
`ControlCoalgebra.autonomousPullbackDyn`. -/
@[expose, implicit_reducible, simps]
noncomputable def pullbackTarget {𝓡₁ 𝓡₂ : BarrierTarget F π} {R₀ R : C} {σ₀ : R₀ ⟶ F.obj R₀}
    {n₁ : 𝓡₁.carrier ⟶ R₀} {n₂ : 𝓡₂.carrier ⟶ R₀}
    {p₁R : R ⟶ 𝓡₁.carrier} {p₂R : R ⟶ 𝓡₂.carrier}
    (posR : PosetalObject R) (zeroR : ⊤_ C ⟶ R)
    (hn₁ : 𝓡₁.dyn ≫ F.map n₁ = n₁ ≫ σ₀) (hn₂ : 𝓡₂.dyn ≫ F.map n₂ = n₂ ≫ σ₀)
    (hR : IsPullback p₁R p₂R n₁ n₂)
    (hFR : IsPullback (F.map p₁R) (F.map p₂R) (F.map n₁) (F.map n₂)) : BarrierTarget F π where
  carrier := R
  posetal := posR
  dynOrder := 𝓡₁.dynOrder.induced 𝓡₂.dynOrder (F.map p₁R) (F.map p₂R)
  zeroPt := zeroR
  dyn := ControlCoalgebra.autonomousPullbackDyn hn₁ hn₂ hR hFR
  dyn_proj := ControlCoalgebra.autonomousPullbackDyn_proj 𝓡₁.dyn_proj 𝓡₂.dyn_proj hn₁ hn₂ hR hFR

lemma pullbackTarget_def {𝓡₁ 𝓡₂ : BarrierTarget F π} {R₀ R : C} {σ₀ : R₀ ⟶ F.obj R₀}
    {n₁ : 𝓡₁.carrier ⟶ R₀} {n₂ : 𝓡₂.carrier ⟶ R₀}
    {p₁R : R ⟶ 𝓡₁.carrier} {p₂R : R ⟶ 𝓡₂.carrier}
    (posR : PosetalObject R) (zeroR : ⊤_ C ⟶ R)
    (hn₁ : 𝓡₁.dyn ≫ F.map n₁ = n₁ ≫ σ₀) (hn₂ : 𝓡₂.dyn ≫ F.map n₂ = n₂ ≫ σ₀)
    (hR : IsPullback p₁R p₂R n₁ n₂)
    (hFR : IsPullback (F.map p₁R) (F.map p₂R) (F.map n₁) (F.map n₂)) :
    pullbackTarget posR zeroR hn₁ hn₂ hR hFR =
      ⟨R, posR, 𝓡₁.dynOrder.induced 𝓡₂.dynOrder (F.map p₁R) (F.map p₂R), zeroR,
        ControlCoalgebra.autonomousPullbackDyn hn₁ hn₂ hR hFR,
        ControlCoalgebra.autonomousPullbackDyn_proj 𝓡₁.dyn_proj 𝓡₂.dyn_proj hn₁ hn₂ hR hFR⟩ := rfl

/-- The pullback `q₁ ≫ a₁` of component admissible loci `a₁ : A₁ ⟶ P.bundle` and
`a₂ : A₂ ⟶ P.bundle` is an admissible locus of `composedCert hR hcompat` for `pullbackTarget`. -/
theorem isAdmissibleLocus_composedCert {𝓡₁ 𝓡₂ : BarrierTarget F π} {R₀ R : C}
    {σ₀ : R₀ ⟶ F.obj R₀} {n₁ : 𝓡₁.carrier ⟶ R₀} {n₂ : 𝓡₂.carrier ⟶ R₀}
    {p₁R : R ⟶ 𝓡₁.carrier} {p₂R : R ⟶ 𝓡₂.carrier}
    (posR : PosetalObject R) (zeroR : ⊤_ C ⟶ R)
    (hn₁ : 𝓡₁.dyn ≫ F.map n₁ = n₁ ≫ σ₀) (hn₂ : 𝓡₂.dyn ≫ F.map n₂ = n₂ ≫ σ₀)
    (hR : IsPullback p₁R p₂R n₁ n₂)
    (hFR : IsPullback (F.map p₁R) (F.map p₂R) (F.map n₁) (F.map n₂))
    {P : ControlCoalgebra F π} {χ₁ : P.base ⟶ 𝓡₁.carrier} {χ₂ : P.base ⟶ 𝓡₂.carrier}
    (hcompat : χ₁ ≫ n₁ = χ₂ ≫ n₂) {A A₁ A₂ : C} {a₁ : A₁ ⟶ P.bundle} {a₂ : A₂ ⟶ P.bundle}
    {q₁ : A ⟶ A₁} {q₂ : A ⟶ A₂}
    (hA₁ : 𝓡₁.IsAdmissibleLocus P χ₁ a₁) (hA₂ : 𝓡₂.IsAdmissibleLocus P χ₂ a₂)
    (hA : IsPullback q₁ q₂ a₁ a₂) :
    (pullbackTarget posR zeroR hn₁ hn₂ hR hFR).IsAdmissibleLocus P
      (composedCert hR hcompat) (q₁ ≫ a₁) := by
  rw [isAdmissibleLocus_iff, pullbackTarget_dynOrder, pullbackTarget_dyn]
  rw [isAdmissibleLocus_iff] at hA₁ hA₂
  have hlhs₁ : (P.proj ≫ composedCert hR hcompat ≫
      ControlCoalgebra.autonomousPullbackDyn hn₁ hn₂ hR hFR) ≫ F.map p₁R =
      P.proj ≫ χ₁ ≫ 𝓡₁.dyn := by
    rw [assoc, assoc, ControlCoalgebra.autonomousPullbackDyn_fst, ← assoc (composedCert hR hcompat),
      composedCert_fst]
  have hrhs₁ : (P.dyn ≫ F.map (composedCert hR hcompat)) ≫ F.map p₁R = P.dyn ≫ F.map χ₁ := by
    rw [assoc, ← F.map_comp, composedCert_fst]
  have hlhs₂ : (P.proj ≫ composedCert hR hcompat ≫
      ControlCoalgebra.autonomousPullbackDyn hn₁ hn₂ hR hFR) ≫ F.map p₂R =
      P.proj ≫ χ₂ ≫ 𝓡₂.dyn := by
    rw [assoc, assoc, ControlCoalgebra.autonomousPullbackDyn_snd, ← assoc (composedCert hR hcompat),
      composedCert_snd]
  have hrhs₂ : (P.dyn ≫ F.map (composedCert hR hcompat)) ≫ F.map p₂R = P.dyn ≫ F.map χ₂ := by
    rw [assoc, ← F.map_comp, composedCert_snd]
  rw [← hlhs₁, ← hrhs₁] at hA₁
  rw [← hlhs₂, ← hrhs₂] at hA₂
  exact PreorderedObject.IsLaxEqualizer.of_induced_pullback hA₁ hA₂ hA

/-- When `(q₁ ≫ a₁) ≫ P.proj` is an epimorphism and point-surjective, `composedCert hR hcompat` is
a control barrier morphism for `P` with admissible locus `q₁ ≫ a₁`. -/
theorem isControlBarrierMorphismWith_composedCert {𝓡₁ 𝓡₂ : BarrierTarget F π} {R₀ R : C}
    {σ₀ : R₀ ⟶ F.obj R₀} {n₁ : 𝓡₁.carrier ⟶ R₀} {n₂ : 𝓡₂.carrier ⟶ R₀}
    {p₁R : R ⟶ 𝓡₁.carrier} {p₂R : R ⟶ 𝓡₂.carrier}
    (posR : PosetalObject R) (zeroR : ⊤_ C ⟶ R)
    (hn₁ : 𝓡₁.dyn ≫ F.map n₁ = n₁ ≫ σ₀) (hn₂ : 𝓡₂.dyn ≫ F.map n₂ = n₂ ≫ σ₀)
    (hR : IsPullback p₁R p₂R n₁ n₂)
    (hFR : IsPullback (F.map p₁R) (F.map p₂R) (F.map n₁) (F.map n₂))
    {P : ControlCoalgebra F π} {χ₁ : P.base ⟶ 𝓡₁.carrier} {χ₂ : P.base ⟶ 𝓡₂.carrier}
    (hcompat : χ₁ ≫ n₁ = χ₂ ≫ n₂) {A A₁ A₂ : C} {a₁ : A₁ ⟶ P.bundle} {a₂ : A₂ ⟶ P.bundle}
    {q₁ : A ⟶ A₁} {q₂ : A ⟶ A₂}
    (hA₁ : 𝓡₁.IsAdmissibleLocus P χ₁ a₁) (hA₂ : 𝓡₂.IsAdmissibleLocus P χ₂ a₂)
    (hA : IsPullback q₁ q₂ a₁ a₂)
    (hepi : Epi ((q₁ ≫ a₁) ≫ P.proj)) (hpsurj : IsPointSurjective ((q₁ ≫ a₁) ≫ P.proj)) :
    (pullbackTarget posR zeroR hn₁ hn₂ hR hFR).IsControlBarrierMorphismWith P
      (composedCert hR hcompat) (q₁ ≫ a₁) :=
  ⟨isAdmissibleLocus_composedCert posR zeroR hn₁ hn₂ hR hFR hcompat hA₁ hA₂ hA, hepi, hpsurj⟩

/-- **Composition of Control Barrier Morphisms**: compatible component certificates `χ₁` and `χ₂`
with admissible loci `a₁`, `a₂` whose pullback `a = q₁ ≫ a₁` projects onto `P.base` via a
point-surjective epimorphism induce a unique control barrier morphism `χ : P.base ⟶ R` projecting to
`χ₁` and `χ₂` and satisfying the composed admissibility inequality on `A`. -/
theorem existsUnique_composed_cbm {𝓡₁ 𝓡₂ : BarrierTarget F π} {R₀ R : C}
    {σ₀ : R₀ ⟶ F.obj R₀} {n₁ : 𝓡₁.carrier ⟶ R₀} {n₂ : 𝓡₂.carrier ⟶ R₀}
    {p₁R : R ⟶ 𝓡₁.carrier} {p₂R : R ⟶ 𝓡₂.carrier}
    (posR : PosetalObject R) (zeroR : ⊤_ C ⟶ R)
    (hn₁ : 𝓡₁.dyn ≫ F.map n₁ = n₁ ≫ σ₀) (hn₂ : 𝓡₂.dyn ≫ F.map n₂ = n₂ ≫ σ₀)
    (hR : IsPullback p₁R p₂R n₁ n₂)
    (hFR : IsPullback (F.map p₁R) (F.map p₂R) (F.map n₁) (F.map n₂))
    {P : ControlCoalgebra F π} {χ₁ : P.base ⟶ 𝓡₁.carrier} {χ₂ : P.base ⟶ 𝓡₂.carrier}
    (hcompat : χ₁ ≫ n₁ = χ₂ ≫ n₂) {A A₁ A₂ : C} {a₁ : A₁ ⟶ P.bundle} {a₂ : A₂ ⟶ P.bundle}
    {q₁ : A ⟶ A₁} {q₂ : A ⟶ A₂}
    (hA₁ : 𝓡₁.IsAdmissibleLocus P χ₁ a₁) (hA₂ : 𝓡₂.IsAdmissibleLocus P χ₂ a₂)
    (hA : IsPullback q₁ q₂ a₁ a₂)
    (hepi : Epi ((q₁ ≫ a₁) ≫ P.proj)) (hpsurj : IsPointSurjective ((q₁ ≫ a₁) ≫ P.proj)) :
    let QT := pullbackTarget posR zeroR hn₁ hn₂ hR hFR
    let a := q₁ ≫ a₁
    ∃! χ : P.base ⟶ R,
      χ ≫ p₁R = χ₁ ∧ χ ≫ p₂R = χ₂ ∧
      QT.IsControlBarrierMorphismWith P χ a ∧
      QT.dynOrder.Le ((a ≫ P.proj) ≫ χ ≫ QT.dyn) (a ≫ P.dyn ≫ F.map χ) := by
  let QT := pullbackTarget posR zeroR hn₁ hn₂ hR hFR
  let a := q₁ ≫ a₁
  have hadm := isAdmissibleLocus_composedCert posR zeroR hn₁ hn₂ hR hFR hcompat hA₁ hA₂ hA
  have hineq : QT.dynOrder.Le ((a ≫ P.proj) ≫ composedCert hR hcompat ≫ QT.dyn)
      (a ≫ P.dyn ≫ F.map (composedCert hR hcompat)) := by
    rw [assoc]
    exact ((isAdmissibleLocus_iff QT P (composedCert hR hcompat) a).mp hadm).le
  refine ⟨composedCert hR hcompat,
    ⟨composedCert_fst hR hcompat, composedCert_snd hR hcompat, ⟨hadm, hepi, hpsurj⟩, hineq⟩, ?_⟩
  rintro χ ⟨h₁, h₂, _, _⟩
  exact composedCert_unique hR hcompat h₁ h₂

/-- **Safety by Certificate Composition**: when `pullbackTarget` satisfies the barrier comparison
property over `ℐ`, any section `u : P.base ⟶ A` of `(q₁ ≫ a₁) ≫ P.proj` renders every safe
subobject `s : Sχ ⟶ P.base` of `composedCert hR hcompat` forward invariant for
`P.closedLoopDyn (u ≫ q₁ ≫ a₁)`. -/
theorem isForwardInvariantSubobject_composedCert {T : C} {zeroT : ⊤_ C ⟶ T}
    {ℐ : Set (UnitClockInterval F π T zeroT)} {𝓡₁ 𝓡₂ : BarrierTarget F π} {R₀ R : C}
    {σ₀ : R₀ ⟶ F.obj R₀} {n₁ : 𝓡₁.carrier ⟶ R₀} {n₂ : 𝓡₂.carrier ⟶ R₀}
    {p₁R : R ⟶ 𝓡₁.carrier} {p₂R : R ⟶ 𝓡₂.carrier}
    (posR : PosetalObject R) (zeroR : ⊤_ C ⟶ R)
    (hn₁ : 𝓡₁.dyn ≫ F.map n₁ = n₁ ≫ σ₀) (hn₂ : 𝓡₂.dyn ≫ F.map n₂ = n₂ ≫ σ₀)
    (hR : IsPullback p₁R p₂R n₁ n₂)
    (hFR : IsPullback (F.map p₁R) (F.map p₂R) (F.map n₁) (F.map n₂))
    (hcomp : (pullbackTarget posR zeroR hn₁ hn₂ hR hFR).SatisfiesComparison ℐ)
    {P : ControlCoalgebra F π} {χ₁ : P.base ⟶ 𝓡₁.carrier} {χ₂ : P.base ⟶ 𝓡₂.carrier}
    (hcompat : χ₁ ≫ n₁ = χ₂ ≫ n₂) {A A₁ A₂ : C} {a₁ : A₁ ⟶ P.bundle} {a₂ : A₂ ⟶ P.bundle}
    {q₁ : A ⟶ A₁} {q₂ : A ⟶ A₂}
    (hA₁ : 𝓡₁.IsAdmissibleLocus P χ₁ a₁) (hA₂ : 𝓡₂.IsAdmissibleLocus P χ₂ a₂)
    (hA : IsPullback q₁ q₂ a₁ a₂)
    {u : P.base ⟶ A} (hu : u ≫ ((q₁ ≫ a₁) ≫ P.proj) = 𝟙 P.base)
    {Sχ : C} {s : Sχ ⟶ P.base}
    (hsafe :
      (pullbackTarget posR zeroR hn₁ hn₂ hR hFR).IsSafeSubobject (composedCert hR hcompat) s) :
    P.IsFeedback (u ≫ (q₁ ≫ a₁)) ∧
      (pullbackTarget posR zeroR hn₁ hn₂ hR hFR).IsBarrierMorphism
        (P.closedLoopDyn (u ≫ (q₁ ≫ a₁))) (composedCert hR hcompat) ∧
      IsForwardInvariantSubobject ℐ (P.closedLoopDyn (u ≫ (q₁ ≫ a₁))) s :=
  isForwardInvariantSubobject_closedLoop_of_section hcomp
    (isAdmissibleLocus_composedCert posR zeroR hn₁ hn₂ hR hFR hcompat hA₁ hA₂ hA) hu hsafe

end BarrierTarget

end CertificateComposition

section Witnesses

private theorem exists_nontrivial_cbm_and_forwardInvariant_and_not :
    ∃ (F : Type 0 ⥤ Type 0) (π : F ⟶ 𝟭 (Type 0)) (I₀ : UnitClockInterval F π ℕ
        (↾Function.const (⊤_ Type 0) (0 : ℕ)))
      (𝓡 : BarrierTarget F π) (P : ControlCoalgebra F π)
      (A : Type 0) (a : A ⟶ P.bundle) (u : P.base ⟶ A)
      (fdec : P.base ⟶ F.obj P.base)
      (hb_eq : P.base = ℤ) (hr_eq : 𝓡.carrier = ℤ),
      Nontrivial P.base ∧
      Nontrivial {n : ℤ // 0 ≤ n} ∧
      𝓡.SatisfiesComparison {I₀} ∧
      𝓡.IsControlBarrierMorphismWith P (eqToHom hb_eq ≫ eqToHom hr_eq.symm) a ∧
      u ≫ (a ≫ P.proj) = 𝟙 P.base ∧
      IsForwardInvariantSubobject {I₀} (P.closedLoopDyn (u ≫ a))
        (↾(Subtype.val : {n : ℤ // 0 ≤ n} → ℤ) ≫ eqToHom hb_eq.symm) ∧
      ¬ 𝓡.IsBarrierMorphism fdec (eqToHom hb_eq ≫ eqToHom hr_eq.symm) ∧
      ¬ IsForwardInvariantSubobject {I₀} fdec
        (↾(Subtype.val : {n : ℤ // 0 ≤ n} → ℤ) ≫ eqToHom hb_eq.symm) := by
  let F : Type 0 ⥤ Type 0 :=
    { obj := fun X ↦ X × X
      map := fun f ↦ ↾fun p ↦ (f p.1, f p.2) }
  let π : F ⟶ 𝟭 (Type 0) :=
    { app := fun _ ↦ ↾_root_.Prod.fst }
  let I₀ : UnitClockInterval F π ℕ (↾Function.const (⊤_ Type 0) (0 : ℕ)) :=
    { carrier := ℕ
      incl := 𝟙 ℕ
      mono_incl := inferInstance
      zeroPt := ↾Function.const (⊤_ Type 0) 0
      zeroPt_incl := rfl
      unitClock := ↾fun n ↦ (n, n + 1)
      unitClock_proj := rfl }
  let dynOrd : PreorderedObject (C := Type 0) (ℤ × ℤ) :=
    (PreorderedObject.ofTypes ℤ).comap (↾_root_.Prod.snd)
  have hd_iff : ∀ {X : Type 0} (g₁ g₂ : X ⟶ ℤ × ℤ),
      dynOrd.Le g₁ g₂ ↔ ∀ x : X, (g₁ x).2 ≤ (g₂ x).2 := fun _ _ ↦ Iff.rfl
  let 𝓡 : BarrierTarget F π :=
    { carrier := ℤ
      posetal := PosetalObject.ofTypes ℤ
      dynOrder := dynOrd
      zeroPt := ↾fun _ ↦ 0
      dyn := ↾fun r ↦ (r, r)
      dyn_proj := rfl }
  have hcomp : 𝓡.SatisfiesComparison {I₀} := by
    rintro I rfl u h0 hstep
    change (ℕ : Type 0) ⟶ ℤ at u
    have h0' : (0 : ℤ) ≤ u (0 : ℕ) := (PreorderedObject.ofTypes_le_iff ℤ _ _).mp h0 default
    have hstep' : ∀ k : ℕ, u k ≤ u (k + 1) := (hd_iff _ _).mp hstep
    refine (PreorderedObject.ofTypes_le_iff ℤ _ _).mpr fun n : ℕ ↦ ?_
    change (0 : ℤ) ≤ u n
    induction n with
    | zero => exact h0'
    | succ k ih => exact _root_.le_trans ih (hstep' k)
  let P : ControlCoalgebra F π :=
    { base := ℤ
      bundle := ℤ × ℤ
      proj := ↾_root_.Prod.fst
      dyn := ↾fun p ↦ (p.1, p.1 + p.2)
      proj_eq := rfl }
  let A := {p : ℤ × ℤ // p.1 ≤ p.1 + p.2}
  let a : A ⟶ P.bundle := ↾Subtype.val
  let u : P.base ⟶ A := ↾fun x : ℤ ↦ ⟨(x, 0), by simp only [Int.add_zero, le_rfl]⟩
  have hu : u ≫ (a ≫ P.proj) = 𝟙 P.base := by ext x; rfl
  have hadm : 𝓡.IsAdmissibleLocus P (𝟙 ℤ) a := by
    rw [BarrierTarget.isAdmissibleLocus_iff]
    refine ⟨fun p ↦ p.2, fun {Q} q ↦ ?_⟩
    change dynOrd.Le _ _ ↔ _
    rw [hd_iff]
    constructor
    · intro hq
      exact ⟨↾fun y ↦ ⟨q y, hq y⟩, rfl,
        fun w hw ↦ ConcreteCategory.hom_ext _ _ fun y ↦ Subtype.ext (types_congr_hom hw y)⟩
    · rintro ⟨w, rfl, _⟩ y
      exact (w y).2
  have hepi_ps := epi_and_isPointSurjective_of_section hu
  have hcbm : 𝓡.IsControlBarrierMorphismWith P (𝟙 ℤ) a := ⟨hadm, hepi_ps.1, hepi_ps.2⟩
  have hsafe : 𝓡.IsSafeSubobject (𝟙 ℤ) (↾(Subtype.val : {n : ℤ // 0 ≤ n} → ℤ)) := by
    rw [BarrierTarget.isSafeSubobject_iff]
    change (PosetalObject.ofTypes ℤ).toPreorderedObject.IsLaxEqualizer
      (𝓡.zero ℤ) (𝟙 ℤ) (↾(Subtype.val : {n : ℤ // 0 ≤ n} → ℤ))
    rw [PosetalObject.toPreorderedObject_ofTypes]
    have hzero_eq : 𝓡.zero ℤ = (↾fun _ : ℤ ↦ (0 : ℤ)) := by
      ext x; rw [BarrierTarget.zero_def, zeroMorphism_def]; rfl
    rw [hzero_eq]
    exact PreorderedObject.IsLaxEqualizer.typesSubtype (↾fun _ : ℤ ↦ (0 : ℤ)) (𝟙 ℤ)
  have hinv := (hcbm.isForwardInvariantSubobject_closedLoop hcomp hu hsafe).2.2
  let fdec : P.base ⟶ F.obj P.base := ↾fun x : ℤ ↦ (x, x - 1)
  have hnot_bar : ¬ 𝓡.IsBarrierMorphism fdec (𝟙 ℤ) := by
    rw [BarrierTarget.isBarrierMorphism_iff]
    change ¬ dynOrd.Le _ _
    rw [hd_iff]
    intro h
    have h0 : (0 : ℤ) ≤ 0 - 1 := h 0
    exact absurd h0 (by decide)
  have hnot_inv : ¬ IsForwardInvariantSubobject {I₀} fdec
      (↾(Subtype.val : {n : ℤ // 0 ≤ n} → ℤ)) := by
    rw [isForwardInvariantSubobject_iff]
    intro hinv_f
    let c : (ℕ : Type 0) ⟶ ℤ := ↾fun n ↦ -(n : ℤ)
    have hsol : I₀.IsSolution fdec c := by
      rw [UnitClockInterval.isSolution_iff]
      refine ConcreteCategory.hom_ext _ _ fun n : ℕ ↦ ?_
      change (-(n : ℤ), -((n + 1 : ℕ) : ℤ)) = (-(n : ℤ), -(n : ℤ) - 1)
      simp only [Int.natCast_add, Int.natCast_one, Int.neg_add, Int.sub_eq_add_neg]
    let x₀ : ⊤_ Type 0 ⟶ {n : ℤ // 0 ≤ n} := ↾fun _ ↦ ⟨0, le_rfl⟩
    have hx₀ : I₀.zeroPt ≫ c =
        x₀ ≫ (↾(Subtype.val : {n : ℤ // 0 ≤ n} → ℤ)) := by ext _; rfl
    obtain ⟨cTilde, hcTilde, _⟩ := hinv_f (Set.mem_singleton I₀) c hsol x₀ hx₀
    have h1 : (cTilde (1 : ℕ)).1 = -1 := types_congr_hom hcTilde (1 : ℕ)
    have hnonneg : (0 : ℤ) ≤ (cTilde (1 : ℕ)).1 := (cTilde (1 : ℕ)).2
    rw [h1] at hnonneg
    exact absurd hnonneg (by decide)
  refine ⟨F, π, I₀, 𝓡, P, A, a, u, fdec, rfl, rfl,
    ⟨⟨(0 : ℤ), (1 : ℤ), Int.zero_ne_one⟩⟩,
    ⟨⟨0, le_rfl⟩, ⟨1, by decide⟩, by decide⟩,
    hcomp, ?_, hu, ?_, ?_, ?_⟩
  · simpa only [eqToHom_refl, comp_id] using hcbm
  · simpa only [eqToHom_refl, comp_id] using hinv
  · simpa only [eqToHom_refl, comp_id] using hnot_bar
  · simpa only [eqToHom_refl, comp_id] using hnot_inv

end Witnesses

end CategoryTheory

end PaperLib
