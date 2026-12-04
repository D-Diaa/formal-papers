module

public import PaperLib.CategoryTheory.ProtoExact.Extensions
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Kernels

import TauCeti.CategoryTheory.Exact.Abelian

/-!
# Binormal and Proto-Abelian Categories

This module develops binormal categories, strict (normal) monomorphisms and epimorphisms, and the
comparison between André proto-abelian categories and Dyckerhoff–Kapranov proto-abelian
categories.

## Main declarations

* `CategoryTheory.IsBinormal`: predicate expressing that a category with zero morphisms is both a
  normal mono category (`IsNormalMonoCategory`) and a normal epi category (`IsNormalEpiCategory`).
* `CategoryTheory.StrictMono`, `CategoryTheory.StrictEpi`: the morphism properties of normal
  monomorphisms and normal epimorphisms.
* `CategoryTheory.IsProtoAbelianAndre`: André's definition of a proto-abelian category via zero
  kernel/cokernel detection `(PA1)` and stability of strict epimorphisms under pullback along
  strict monomorphisms and of strict monomorphisms under pushout along strict epimorphisms `(PA2)`.
* `CategoryTheory.IsProtoAbelianPullback`: the pullback/pushout formulation of proto-abelianness
  requiring pullbacks of strict monomorphisms and pushouts of strict epimorphisms along arbitrary
  morphisms together with `(PA2)`.
* `CategoryTheory.IsProtoAbelianDK`, `CategoryTheory.IsProtoAbelianDK.protoExactStructure`:
  Dyckerhoff–Kapranov's definition of a proto-abelian category as a pointed category in which all
  monomorphisms and epimorphisms form a proto-exact structure.
* `CategoryTheory.IsProtoAbelianDK.isNormalMonoCategory`,
  `CategoryTheory.IsProtoAbelianDK.isNormalEpiCategory`,
  `CategoryTheory.IsProtoAbelianDK.isBinormal`: every Dyckerhoff–Kapranov proto-abelian category
  is binormal.
* `CategoryTheory.IsProtoAbelianAndre.protoExactStructure`,
  `CategoryTheory.IsProtoAbelianPullback.protoExactStructure`: every André proto-abelian category
  carries a canonical proto-exact structure whose admissible monomorphisms and epimorphisms are
  `StrictMono C` and `StrictEpi C`.
* `CategoryTheory.isProtoAbelianDK_iff_isProtoAbelianPullback`,
  `CategoryTheory.isProtoAbelianAndre_iff_isProtoAbelianDK_of_pa1`,
  `CategoryTheory.IsProtoAbelianAndre.protoExactStructure_eq_dk`: sharp equivalences between the
  proto-abelian notions in the presence of binormality, kernels, cokernels, and `(PA1)`, together
  with coincidence of the induced proto-exact structures.
* `CategoryTheory.isProtoAbelianDK_of_abelian`, `CategoryTheory.isProtoAbelianPullback_of_abelian`,
  `CategoryTheory.isProtoAbelianAndre_of_abelian`: canonical realization on every abelian category.

## References

* Yves André, *Slope filtrations*, Confluentes Math. **1** (2009), no. 1, 1–85.
* Tobias Dyckerhoff and Mikhail Kapranov, *Higher Segal Spaces*, Lecture Notes in Mathematics
  **2244**, Springer, 2019.
-/

@[expose] public section

namespace CategoryTheory

noncomputable section

open CategoryTheory.Limits ZeroObject Opposite

universe v u

/-! ### Binormal categories and strict morphisms -/

section Binormal

/-- A category with zero morphisms is binormal if every monomorphism is normal and every
epimorphism is normal (conormal). -/
def IsBinormal (C : Type u) [Category.{v} C] [HasZeroMorphisms C] : Prop :=
  IsNormalMonoCategory C ∧ IsNormalEpiCategory C

/-- Unfolding lemma for `IsBinormal`. -/
@[grind =]
theorem isBinormal_iff (C : Type u) [Category.{v} C] [HasZeroMorphisms C] :
    IsBinormal C ↔ IsNormalMonoCategory C ∧ IsNormalEpiCategory C :=
  Iff.rfl

/-- The class of strict (normal) monomorphisms in a category with zero morphisms: morphisms that
are the kernel of some morphism. -/
def StrictMono (C : Type u) [Category.{v} C] [HasZeroMorphisms C] : MorphismProperty C :=
  fun {_ _} f => Nonempty (NormalMono f)

/-- The class of strict (normal) epimorphisms in a category with zero morphisms: morphisms that
are the cokernel of some morphism. -/
def StrictEpi (C : Type u) [Category.{v} C] [HasZeroMorphisms C] : MorphismProperty C :=
  fun {_ _} f => Nonempty (NormalEpi f)

/-- Unfolding lemma for `StrictMono`. -/
@[simp]
theorem strictMono_iff {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {X Y : C} (f : X ⟶ Y) : StrictMono C f ↔ Nonempty (NormalMono f) :=
  Iff.rfl

/-- Unfolding lemma for `StrictEpi`. -/
@[simp]
theorem strictEpi_iff {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {X Y : C} (f : X ⟶ Y) : StrictEpi C f ↔ Nonempty (NormalEpi f) :=
  Iff.rfl

/-- Every strict monomorphism is a monomorphism. -/
theorem StrictMono.mono {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {X Y : C} {f : X ⟶ Y} (hf : StrictMono C f) : Mono f :=
  mono_of_isLimit_fork hf.some.isLimit

/-- Every strict epimorphism is an epimorphism. -/
theorem StrictEpi.epi {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {X Y : C} {f : X ⟶ Y} (hf : StrictEpi C f) : Epi f :=
  epi_of_isColimit_cofork hf.some.isColimit

/-- Every strict monomorphism belongs to `MorphismProperty.monomorphisms C`. -/
theorem strictMono_le_monomorphisms (C : Type u) [Category.{v} C] [HasZeroMorphisms C] :
    StrictMono C ≤ MorphismProperty.monomorphisms C :=
  fun _ _ _ hf => hf.mono

/-- Every strict epimorphism belongs to `MorphismProperty.epimorphisms C`. -/
theorem strictEpi_le_epimorphisms (C : Type u) [Category.{v} C] [HasZeroMorphisms C] :
    StrictEpi C ≤ MorphismProperty.epimorphisms C :=
  fun _ _ _ hf => hf.epi

/-- In a normal mono category, strict monomorphisms coincide with all monomorphisms. -/
theorem strictMono_eq_monomorphisms (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
    [IsNormalMonoCategory C] : StrictMono C = MorphismProperty.monomorphisms C := by
  ext X Y f
  exact ⟨fun hf => hf.mono, fun hf => IsNormalMonoCategory.normalMonoOfMono f⟩

/-- In a normal epi category, strict epimorphisms coincide with all epimorphisms. -/
theorem strictEpi_eq_epimorphisms (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
    [IsNormalEpiCategory C] : StrictEpi C = MorphismProperty.epimorphisms C := by
  ext X Y f
  exact ⟨fun hf => hf.epi, fun hf => IsNormalEpiCategory.normalEpiOfEpi f⟩

instance instRespectsIsoStrictMono (C : Type u) [Category.{v} C] [HasZeroMorphisms C] :
    (StrictMono C).RespectsIso :=
  MorphismProperty.RespectsIso.of_respects_arrow_iso _ fun _ _ e ⟨hf⟩ => ⟨hf.ofArrowIso e⟩

instance instRespectsIsoStrictEpi (C : Type u) [Category.{v} C] [HasZeroMorphisms C] :
    (StrictEpi C).RespectsIso :=
  MorphismProperty.RespectsIso.of_respects_arrow_iso _ fun _ _ e ⟨hf⟩ => ⟨hf.ofArrowIso e⟩

/-- A normal monomorphism in `Cᵒᵖ` gives a normal epimorphism in `C` upon unopping. -/
@[instance_reducible]
def normalEpiUnopOfNormalMono {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (m : NormalMono f) : NormalEpi f.unop where
  W := m.Z.unop
  g := m.g.unop
  w := by rw [← unop_comp, m.w, unop_zero]
  isColimit := KernelFork.IsLimit.ofιUnop f m.w m.isLimit

/-- A normal epimorphism in `Cᵒᵖ` gives a normal monomorphism in `C` upon unopping. -/
@[instance_reducible]
def normalMonoUnopOfNormalEpi {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (m : NormalEpi f) : NormalMono f.unop where
  Z := m.W.unop
  g := m.g.unop
  w := by rw [← unop_comp, m.w, unop_zero]
  isLimit := CokernelCofork.IsColimit.ofπUnop f m.w m.isColimit

/-- Strict monomorphisms in `Cᵒᵖ` are opposites of strict epimorphisms in `C`. -/
@[simp]
theorem strictMono_op (C : Type u) [Category.{v} C] [HasZeroMorphisms C] :
    (StrictMono C).op = StrictEpi Cᵒᵖ := by
  ext X Y f
  exact ⟨fun ⟨m⟩ => ⟨normalEpiOfNormalMonoUnop f m⟩,
    fun ⟨m⟩ => ⟨normalMonoUnopOfNormalEpi f m⟩⟩

/-- Strict epimorphisms in `Cᵒᵖ` are opposites of strict monomorphisms in `C`. -/
@[simp]
theorem strictEpi_op (C : Type u) [Category.{v} C] [HasZeroMorphisms C] :
    (StrictEpi C).op = StrictMono Cᵒᵖ := by
  ext X Y f
  exact ⟨fun ⟨m⟩ => ⟨normalMonoOfNormalEpiUnop f m⟩,
    fun ⟨m⟩ => ⟨normalEpiUnopOfNormalMono f m⟩⟩

/-- Binormality is self-dual: `Cᵒᵖ` is binormal if and only if `C` is binormal. -/
theorem isBinormal_op_iff (C : Type u) [Category.{v} C] [HasZeroMorphisms C] :
    IsBinormal Cᵒᵖ ↔ IsBinormal C := by
  refine ⟨fun ⟨hmOp, heOp⟩ => ⟨⟨fun f _ => ?_⟩, ⟨fun f _ => ?_⟩⟩,
    fun ⟨hm, he⟩ => ⟨⟨fun f _ => ?_⟩, ⟨fun f _ => ?_⟩⟩⟩
  · obtain ⟨m⟩ := heOp.normalEpiOfEpi f.op
    exact ⟨normalMonoUnopOfNormalEpi f.op m⟩
  · obtain ⟨m⟩ := hmOp.normalMonoOfMono f.op
    exact ⟨normalEpiUnopOfNormalMono f.op m⟩
  · obtain ⟨m⟩ := he.normalEpiOfEpi f.unop
    exact ⟨normalMonoOfNormalEpiUnop f m⟩
  · obtain ⟨m⟩ := hm.normalMonoOfMono f.unop
    exact ⟨normalEpiOfNormalMonoUnop f m⟩

end Binormal

/-! ### Normal morphism calculus for kernels, cokernels, pullbacks, and pushouts -/

section NormalCalculus

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- Any zero morphism out of a zero object is a normal monomorphism. -/
@[instance_reducible]
def normalMonoZeroOfIsZero {Z A : C} (hZ : IsZero Z) : NormalMono (0 : Z ⟶ A) where
  Z := A
  g := 𝟙 A
  w := zero_comp
  isLimit := KernelFork.IsLimit.ofMonoOfIsZero (KernelFork.ofι (0 : Z ⟶ A) zero_comp)
    inferInstance hZ

/-- Any zero morphism into a zero object is a normal epimorphism. -/
@[instance_reducible]
def normalEpiZeroOfIsZero {A Z : C} (hZ : IsZero Z) : NormalEpi (0 : A ⟶ Z) where
  W := A
  g := 𝟙 A
  w := comp_zero
  isColimit := CokernelCofork.IsColimit.ofEpiOfIsZero (CokernelCofork.ofπ (0 : A ⟶ Z) comp_zero)
    inferInstance hZ

/-- Every isomorphism in a pointed category is a normal monomorphism. -/
@[instance_reducible]
def normalMonoOfIsIso [HasZeroObject C] {X Y : C} (f : X ⟶ Y) [IsIso f] :
    NormalMono f where
  Z := (0 : C)
  g := 0
  w := comp_zero
  isLimit := KernelFork.IsLimit.ofι f comp_zero (fun x _ => x ≫ inv f)
    (fun _ _ => by simp) (fun _ _ _ hb => by simp [← hb])

/-- Every isomorphism in a pointed category is a normal epimorphism. -/
@[instance_reducible]
def normalEpiOfIsIso [HasZeroObject C] {X Y : C} (f : X ⟶ Y) [IsIso f] :
    NormalEpi f where
  W := (0 : C)
  g := 0
  w := zero_comp
  isColimit := CokernelCofork.IsColimit.ofπ f zero_comp (fun x _ => inv f ≫ x)
    (fun _ _ => by simp) (fun _ _ _ hb => by simp [← hb])

/-- Every kernel inclusion `kernel.ι f` is a normal monomorphism. -/
@[instance_reducible]
def normalMonoKernelIota [HasKernels C] {X Y : C} (f : X ⟶ Y) :
    NormalMono (kernel.ι f) where
  Z := Y
  g := f
  w := kernel.condition f
  isLimit := kernelIsKernel f

/-- Every cokernel projection `cokernel.π f` is a normal epimorphism. -/
@[instance_reducible]
def normalEpiCokernelPi [HasCokernels C] {X Y : C} (f : X ⟶ Y) :
    NormalEpi (cokernel.π f) where
  W := X
  g := f
  w := cokernel.condition f
  isColimit := cokernelIsCokernel f

/-- Every normal monomorphism is a kernel of its cokernel projection. -/
def isLimitCokernelOfNormalMono [HasCokernels C] {X Y : C} {f : X ⟶ Y}
    (hf : NormalMono f) : IsLimit (KernelFork.ofι f (cokernel.condition f)) := by
  have : Mono f := mono_of_isLimit_fork hf.isLimit
  refine KernelFork.IsLimit.ofι' f (cokernel.condition f) fun {W} k hk => ?_
  have hk' : k ≫ hf.g = 0 := by
    rw [← cokernel.π_desc f hf.g hf.w, ← Category.assoc, hk, zero_comp]
  exact KernelFork.IsLimit.lift' hf.isLimit k hk'

/-- Every normal epimorphism is a cokernel of its kernel inclusion. -/
def isColimitKernelOfNormalEpi [HasKernels C] {X Y : C} {p : X ⟶ Y}
    (hp : NormalEpi p) : IsColimit (CokernelCofork.ofπ p (kernel.condition p)) := by
  have : Epi p := epi_of_isColimit_cofork hp.isColimit
  refine CokernelCofork.IsColimit.ofπ' p (kernel.condition p) fun {W} k hk => ?_
  have hk' : hp.g ≫ k = 0 := by
    rw [← kernel.lift_ι p hp.g hp.w, Category.assoc, hk, comp_zero]
  exact CokernelCofork.IsColimit.desc' hp.isColimit k hk'

/-- In a category with kernels, any normal monomorphism has a pullback along an arbitrary
morphism. -/
theorem exists_isPullback_of_normalMono [HasKernels C] {C' D B : C} {i₂ : C' ⟶ D}
    (p₂ : B ⟶ D) (hi₂ : NormalMono i₂) :
    ∃ (A : C) (i₁ : A ⟶ B) (p₁ : A ⟶ C'), IsPullback i₁ p₁ p₂ i₂ := by
  have : Mono i₂ := mono_of_isLimit_fork hi₂.isLimit
  let A := kernel (p₂ ≫ hi₂.g)
  let i₁ : A ⟶ B := kernel.ι (p₂ ≫ hi₂.g)
  have hw : (i₁ ≫ p₂) ≫ hi₂.g = 0 := by rw [Category.assoc, kernel.condition]
  obtain ⟨p₁, hp₁⟩ := KernelFork.IsLimit.lift' hi₂.isLimit (i₁ ≫ p₂) hw
  have comm : i₁ ≫ p₂ = p₁ ≫ i₂ := hp₁.symm
  refine ⟨A, i₁, p₁, IsPullback.of_isLimit' ⟨comm⟩ ?_⟩
  refine PullbackCone.IsLimit.mk _
    (fun s => kernel.lift (p₂ ≫ hi₂.g) s.fst (by
      rw [← Category.assoc, s.condition, Category.assoc, hi₂.w, comp_zero]))
    (fun s => kernel.lift_ι _ _ _)
    (fun s => (cancel_mono i₂).1 (by
      rw [Category.assoc, ← comm, kernel.lift_ι_assoc, s.condition]))
    (fun s m hm₁ _ => (cancel_mono i₁).1 (by rw [hm₁, kernel.lift_ι]))

/-- In a category with cokernels, any normal epimorphism has a pushout along an arbitrary
morphism. -/
theorem exists_isPushout_of_normalEpi [HasCokernels C] {C' A B : C} {p₁ : A ⟶ C'}
    (i₁ : A ⟶ B) (hp₁ : NormalEpi p₁) :
    ∃ (D : C) (i₂ : C' ⟶ D) (p₂ : B ⟶ D), IsPushout i₁ p₁ p₂ i₂ := by
  have : Epi p₁ := epi_of_isColimit_cofork hp₁.isColimit
  let D := cokernel (hp₁.g ≫ i₁)
  let p₂ : B ⟶ D := cokernel.π (hp₁.g ≫ i₁)
  have hw : hp₁.g ≫ (i₁ ≫ p₂) = 0 := by rw [← Category.assoc, cokernel.condition]
  obtain ⟨i₂, hi₂⟩ := CokernelCofork.IsColimit.desc' hp₁.isColimit (i₁ ≫ p₂) hw
  have comm : i₁ ≫ p₂ = p₁ ≫ i₂ := hi₂.symm
  refine ⟨D, i₂, p₂, IsPushout.of_isColimit' ⟨comm⟩ ?_⟩
  refine PushoutCocone.IsColimit.mk _
    (fun s => cokernel.desc (hp₁.g ≫ i₁) s.inl (by
      rw [Category.assoc, s.condition, ← Category.assoc, hp₁.w, zero_comp]))
    (fun s => cokernel.π_desc _ _ _)
    (fun s => (cancel_epi p₁).1 (by
      rw [← Category.assoc, ← comm, Category.assoc, cokernel.π_desc, s.condition]))
    (fun s m hm₁ _ => (cancel_epi p₂).1 (by rw [hm₁, cokernel.π_desc]))

end NormalCalculus

/-! ### Proto-abelian categories: André, pullback/pushout, and Dyckerhoff–Kapranov -/

section Definitions

/-- A pointed category with kernels and cokernels is proto-abelian in the sense of André if:
- every morphism with zero kernel is a monomorphism and every morphism with zero cokernel is an
  epimorphism;
- the pullback of a strict epimorphism along a strict monomorphism is a strict epimorphism, and
  the pushout of a strict monomorphism along a strict epimorphism is a strict monomorphism. -/
structure IsProtoAbelianAndre (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
    [HasZeroObject C] [HasKernels C] [HasCokernels C] : Prop where
  /-- Every morphism with zero kernel is a monomorphism. -/
  mono_of_isZero_kernel : ∀ {X Y : C} (f : X ⟶ Y), IsZero (kernel f) → Mono f
  /-- Every morphism with zero cokernel is an epimorphism. -/
  epi_of_isZero_cokernel : ∀ {X Y : C} (f : X ⟶ Y), IsZero (cokernel f) → Epi f
  /-- The pullback of a strict epimorphism along a strict monomorphism is a strict
  epimorphism. -/
  strictEpi_of_isPullback :
    ∀ {A B C' D : C} {i₁ : A ⟶ B} {p₁ : A ⟶ C'} {p₂ : B ⟶ D} {i₂ : C' ⟶ D},
      NormalMono i₂ → NormalEpi p₂ → IsPullback i₁ p₁ p₂ i₂ → Nonempty (NormalEpi p₁)
  /-- The pushout of a strict monomorphism along a strict epimorphism is a strict
  monomorphism. -/
  strictMono_of_isPushout :
    ∀ {A B C' D : C} {i₁ : A ⟶ B} {p₁ : A ⟶ C'} {p₂ : B ⟶ D} {i₂ : C' ⟶ D},
      NormalMono i₁ → NormalEpi p₁ → IsPushout i₁ p₁ p₂ i₂ → Nonempty (NormalMono i₂)

/-- Unfolding lemma for `IsProtoAbelianAndre`. -/
theorem isProtoAbelianAndre_iff (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
    [HasZeroObject C] [HasKernels C] [HasCokernels C] :
    IsProtoAbelianAndre C ↔
      (∀ {X Y : C} (f : X ⟶ Y), IsZero (kernel f) → Mono f) ∧
      (∀ {X Y : C} (f : X ⟶ Y), IsZero (cokernel f) → Epi f) ∧
      (∀ {A B C' D : C} {i₁ : A ⟶ B} {p₁ : A ⟶ C'} {p₂ : B ⟶ D} {i₂ : C' ⟶ D},
        NormalMono i₂ → NormalEpi p₂ → IsPullback i₁ p₁ p₂ i₂ → Nonempty (NormalEpi p₁)) ∧
      (∀ {A B C' D : C} {i₁ : A ⟶ B} {p₁ : A ⟶ C'} {p₂ : B ⟶ D} {i₂ : C' ⟶ D},
        NormalMono i₁ → NormalEpi p₁ → IsPushout i₁ p₁ p₂ i₂ → Nonempty (NormalMono i₂)) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

/-- Pullback/pushout formulation of proto-abelianness: pullbacks of strict monomorphisms along
arbitrary morphisms exist, pushouts of strict epimorphisms along arbitrary morphisms exist,
pullbacks of strict epimorphisms along strict monomorphisms are strict epimorphisms, and pushouts
of strict monomorphisms along strict epimorphisms are strict monomorphisms. -/
structure IsProtoAbelianPullback (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
    [HasZeroObject C] : Prop where
  /-- Pullbacks of strict monomorphisms along arbitrary morphisms exist. -/
  exists_pullback :
    ∀ {C' D B : C} {i₂ : C' ⟶ D} (p₂ : B ⟶ D),
      NormalMono i₂ → ∃ (A : C) (i₁ : A ⟶ B) (p₁ : A ⟶ C'), IsPullback i₁ p₁ p₂ i₂
  /-- Pushouts of strict epimorphisms along arbitrary morphisms exist. -/
  exists_pushout :
    ∀ {C' A B : C} {p₁ : A ⟶ C'} (i₁ : A ⟶ B),
      NormalEpi p₁ → ∃ (D : C) (i₂ : C' ⟶ D) (p₂ : B ⟶ D), IsPushout i₁ p₁ p₂ i₂
  /-- The pullback of a strict epimorphism along a strict monomorphism is a strict
  epimorphism. -/
  strictEpi_of_isPullback :
    ∀ {A B C' D : C} {i₁ : A ⟶ B} {p₁ : A ⟶ C'} {p₂ : B ⟶ D} {i₂ : C' ⟶ D},
      NormalMono i₂ → NormalEpi p₂ → IsPullback i₁ p₁ p₂ i₂ → Nonempty (NormalEpi p₁)
  /-- The pushout of a strict monomorphism along a strict epimorphism is a strict
  monomorphism. -/
  strictMono_of_isPushout :
    ∀ {A B C' D : C} {i₁ : A ⟶ B} {p₁ : A ⟶ C'} {p₂ : B ⟶ D} {i₂ : C' ⟶ D},
      NormalMono i₁ → NormalEpi p₁ → IsPushout i₁ p₁ p₂ i₂ → Nonempty (NormalMono i₂)

/-- Unfolding lemma for `IsProtoAbelianPullback`. -/
theorem isProtoAbelianPullback_iff (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
    [HasZeroObject C] :
    IsProtoAbelianPullback C ↔
      (∀ {C' D B : C} {i₂ : C' ⟶ D} (p₂ : B ⟶ D),
        NormalMono i₂ → ∃ (A : C) (i₁ : A ⟶ B) (p₁ : A ⟶ C'), IsPullback i₁ p₁ p₂ i₂) ∧
      (∀ {C' A B : C} {p₁ : A ⟶ C'} (i₁ : A ⟶ B),
        NormalEpi p₁ → ∃ (D : C) (i₂ : C' ⟶ D) (p₂ : B ⟶ D), IsPushout i₁ p₁ p₂ i₂) ∧
      (∀ {A B C' D : C} {i₁ : A ⟶ B} {p₁ : A ⟶ C'} {p₂ : B ⟶ D} {i₂ : C' ⟶ D},
        NormalMono i₂ → NormalEpi p₂ → IsPullback i₁ p₁ p₂ i₂ → Nonempty (NormalEpi p₁)) ∧
      (∀ {A B C' D : C} {i₁ : A ⟶ B} {p₁ : A ⟶ C'} {p₂ : B ⟶ D} {i₂ : C' ⟶ D},
        NormalMono i₁ → NormalEpi p₁ → IsPushout i₁ p₁ p₂ i₂ → Nonempty (NormalMono i₂)) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

/-- A pointed category `C` is proto-abelian in the sense of Dyckerhoff–Kapranov if all
monomorphisms and all epimorphisms form a proto-exact structure on `C`. -/
def IsProtoAbelianDK (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
    [HasZeroObject C] : Prop :=
  ∃ P : ProtoExactStructure C,
    P.admissibleMonos = MorphismProperty.monomorphisms C ∧
    P.admissibleEpis = MorphismProperty.epimorphisms C

/-- Unfolding lemma for `IsProtoAbelianDK`. -/
theorem isProtoAbelianDK_iff (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
    [HasZeroObject C] :
    IsProtoAbelianDK C ↔
      ∃ P : ProtoExactStructure C,
        P.admissibleMonos = MorphismProperty.monomorphisms C ∧
        P.admissibleEpis = MorphismProperty.epimorphisms C :=
  Iff.rfl

/-- Construct `IsProtoAbelianDK C` from a proto-exact structure whose admissible monomorphisms and
epimorphisms coincide with all monomorphisms and epimorphisms. -/
theorem IsProtoAbelianDK.of_protoExactStructure {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C] (P : ProtoExactStructure C)
    (hm : P.admissibleMonos = MorphismProperty.monomorphisms C)
    (he : P.admissibleEpis = MorphismProperty.epimorphisms C) :
    IsProtoAbelianDK C :=
  ⟨P, hm, he⟩

/-- Construct `IsProtoAbelianDK C` from a proto-exact structure containing all monomorphisms and
epimorphisms. -/
theorem IsProtoAbelianDK.of_le {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C] (P : ProtoExactStructure C)
    (hm : MorphismProperty.monomorphisms C ≤ P.admissibleMonos)
    (he : MorphismProperty.epimorphisms C ≤ P.admissibleEpis) :
    IsProtoAbelianDK C := by
  refine ⟨P, le_antisymm ?_ hm, le_antisymm ?_ he⟩
  · exact fun _ _ _ hf => P.mono_of_admissible hf
  · exact fun _ _ _ hf => P.epi_of_admissible hf

/-- The canonical proto-exact structure on a Dyckerhoff–Kapranov proto-abelian category, with
`admissibleMonos = MorphismProperty.monomorphisms C` and
`admissibleEpis = MorphismProperty.epimorphisms C`. -/
noncomputable def IsProtoAbelianDK.protoExactStructure {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C] (h : IsProtoAbelianDK C) :
    ProtoExactStructure C where
  inflations := MorphismProperty.monomorphisms C
  deflations := MorphismProperty.epimorphisms C
  zero_to_mem_inflations {Z M} f hZ := by
    obtain rfl : f = 0 := hZ.eq_of_src f 0
    rw [← h.choose_spec.1]; exact h.choose.zero_to_mem hZ
  to_zero_mem_deflations {M Z} f hZ := by
    obtain rfl : f = 0 := hZ.eq_of_tgt f 0
    rw [← h.choose_spec.2]; exact h.choose.to_zero_mem hZ
  inflations_comp := inferInstance
  deflations_comp := inferInstance
  of_isIso_mem_inflations f _ := (MorphismProperty.monomorphisms.iff f).mpr inferInstance
  of_isIso_mem_deflations f _ := (MorphismProperty.epimorphisms.iff f).mpr inferInstance
  isPullback_iff_isPushout hi₁ hi₂ hp₁ hp₂ :=
    h.choose.isPullback_iff_isPushout
      (by change h.choose.admissibleMonos _; rw [h.choose_spec.1]; exact hi₁)
      (by change h.choose.admissibleMonos _; rw [h.choose_spec.1]; exact hi₂)
      (by change h.choose.admissibleEpis _; rw [h.choose_spec.2]; exact hp₁)
      (by change h.choose.admissibleEpis _; rw [h.choose_spec.2]; exact hp₂)
  exists_isPullback i₂ p₂ hi₂ hp₂ := by
    obtain ⟨A, i₁, p₁, hi₁, hp₁, hpb⟩ := h.choose.exists_pullback
      (by rw [h.choose_spec.1]; exact hi₂)
      (by rw [h.choose_spec.2]; exact hp₂)
    exact ⟨A, i₁, p₁,
      by change h.choose.admissibleMonos _ at hi₁; rw [h.choose_spec.1] at hi₁; exact hi₁,
      by change h.choose.admissibleEpis _ at hp₁; rw [h.choose_spec.2] at hp₁; exact hp₁,
      hpb⟩
  exists_isPushout i₁ p₁ hi₁ hp₁ := by
    obtain ⟨D, i₂, p₂, hi₂, hp₂, hpo⟩ := h.choose.exists_pushout
      (by rw [h.choose_spec.1]; exact hi₁)
      (by rw [h.choose_spec.2]; exact hp₁)
    exact ⟨D, p₂, i₂,
      by change h.choose.admissibleMonos _ at hi₂; rw [h.choose_spec.1] at hi₂; exact hi₂,
      by change h.choose.admissibleEpis _ at hp₂; rw [h.choose_spec.2] at hp₂; exact hp₂,
      hpo⟩

/-- The admissible monomorphisms of `IsProtoAbelianDK.protoExactStructure` are all monomorphisms
in `C`. -/
@[simp]
theorem IsProtoAbelianDK.protoExactStructure_admissibleMonos {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C] (h : IsProtoAbelianDK C) :
    h.protoExactStructure.admissibleMonos = MorphismProperty.monomorphisms C :=
  rfl

/-- The admissible epimorphisms of `IsProtoAbelianDK.protoExactStructure` are all epimorphisms
in `C`. -/
@[simp]
theorem IsProtoAbelianDK.protoExactStructure_admissibleEpis {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C] (h : IsProtoAbelianDK C) :
    h.protoExactStructure.admissibleEpis = MorphismProperty.epimorphisms C :=
  rfl

end Definitions

/-! ### Binormality of DK proto-abelian categories and proto-exact structure on André categories -/

section Constructions

/-- Every Dyckerhoff–Kapranov proto-abelian category is a normal mono category. -/
theorem IsProtoAbelianDK.isNormalMonoCategory {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C] (h : IsProtoAbelianDK C) :
    IsNormalMonoCategory C where
  normalMonoOfMono {A B} i hi := by
    have hadm : h.protoExactStructure.admissibleMonos i :=
      (MorphismProperty.monomorphisms.iff i).mpr hi
    obtain ⟨Q, ext, rfl⟩ := AdmissibleExtension.exists_of_admissibleMono hadm
    exact ⟨⟨Q, ext.epi, ext.w, ext.isKernel⟩⟩

/-- Every Dyckerhoff–Kapranov proto-abelian category is a normal epi category. -/
theorem IsProtoAbelianDK.isNormalEpiCategory {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C] (h : IsProtoAbelianDK C) :
    IsNormalEpiCategory C where
  normalEpiOfEpi {B D} p hp := by
    have hadm : h.protoExactStructure.admissibleEpis p :=
      (MorphismProperty.epimorphisms.iff p).mpr hp
    obtain ⟨K, ext, rfl⟩ := AdmissibleExtension.exists_of_admissibleEpi hadm
    exact ⟨⟨K, ext.hom, ext.w, ext.isCokernel⟩⟩

/-- Every Dyckerhoff–Kapranov proto-abelian category is binormal. -/
theorem IsProtoAbelianDK.isBinormal {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C] (h : IsProtoAbelianDK C) :
    IsBinormal C :=
  ⟨h.isNormalMonoCategory, h.isNormalEpiCategory⟩

/-- In a Dyckerhoff–Kapranov proto-abelian category, the pullback of a strict epimorphism along
a strict monomorphism is a strict epimorphism. -/
theorem IsProtoAbelianDK.strictEpi_of_isPullback {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C] (h : IsProtoAbelianDK C)
    {A B C' D : C} {i₁ : A ⟶ B} {p₁ : A ⟶ C'} {p₂ : B ⟶ D} {i₂ : C' ⟶ D}
    (hi₂ : NormalMono i₂) (hp₂ : NormalEpi p₂) (hpb : IsPullback i₁ p₁ p₂ i₂) :
    Nonempty (NormalEpi p₁) := by
  have := h.isNormalEpiCategory
  have hi₂' : h.protoExactStructure.admissibleMonos i₂ := mono_of_isLimit_fork hi₂.isLimit
  have hp₂' : h.protoExactStructure.admissibleEpis p₂ := epi_of_isColimit_cofork hp₂.isColimit
  obtain ⟨A', i'₁, p'₁, _, hp'₁, hpb'⟩ := h.protoExactStructure.exists_pullback hi₂' hp₂'
  have : Epi p'₁ := hp'₁
  let e : A ≅ A' := hpb.isoIsPullback B C' hpb'
  have he : e.hom ≫ p'₁ = p₁ := hpb.isoIsPullback_hom_snd B C' hpb'
  have : Epi p₁ := by rw [← he]; exact epi_comp e.hom p'₁
  exact IsNormalEpiCategory.normalEpiOfEpi p₁

/-- In a Dyckerhoff–Kapranov proto-abelian category, the pushout of a strict monomorphism along
a strict epimorphism is a strict monomorphism. -/
theorem IsProtoAbelianDK.strictMono_of_isPushout {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C] (h : IsProtoAbelianDK C)
    {A B C' D : C} {i₁ : A ⟶ B} {p₁ : A ⟶ C'} {p₂ : B ⟶ D} {i₂ : C' ⟶ D}
    (hi₁ : NormalMono i₁) (hp₁ : NormalEpi p₁) (hpo : IsPushout i₁ p₁ p₂ i₂) :
    Nonempty (NormalMono i₂) := by
  have := h.isNormalMonoCategory
  have hi₁' : h.protoExactStructure.admissibleMonos i₁ := mono_of_isLimit_fork hi₁.isLimit
  have hp₁' : h.protoExactStructure.admissibleEpis p₁ := epi_of_isColimit_cofork hp₁.isColimit
  obtain ⟨D', i'₂, p'₂, hi'₂, _, hpo'⟩ := h.protoExactStructure.exists_pushout hi₁' hp₁'
  have : Mono i'₂ := hi'₂
  let e : D' ≅ D := hpo'.isoIsPushout B C' hpo
  have he : i'₂ ≫ e.hom = i₂ := hpo'.inr_isoIsPushout_hom B C' hpo
  have : Mono i₂ := by rw [← he]; exact mono_comp i'₂ e.hom
  exact IsNormalMonoCategory.normalMonoOfMono i₂

/-- Duality for `IsProtoAbelianPullback`. -/
theorem IsProtoAbelianPullback.op {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C] (h : IsProtoAbelianPullback C) :
    IsProtoAbelianPullback Cᵒᵖ where
  exists_pullback {C' D B i₂} p₂ hi₂ := by
    obtain ⟨A₀, i'₂, p'₂, hpo⟩ := h.exists_pushout p₂.unop (normalEpiUnopOfNormalMono i₂ hi₂)
    exact ⟨Opposite.op A₀, p'₂.op, i'₂.op, (IsPullback.op_iff.mpr hpo).flip⟩
  exists_pushout {C' A B p₁} i₁ hp₁ := by
    obtain ⟨D₀, i'₁, p'₁, hpb⟩ := h.exists_pullback i₁.unop (normalMonoUnopOfNormalEpi p₁ hp₁)
    exact ⟨Opposite.op D₀, p'₁.op, i'₁.op, (IsPushout.op_iff.mpr hpb).flip⟩
  strictEpi_of_isPullback {A B C' D i₁ p₁ p₂ i₂} hi₂ hp₂ hpb := by
    obtain ⟨m⟩ := h.strictMono_of_isPushout (normalMonoUnopOfNormalEpi p₂ hp₂)
      (normalEpiUnopOfNormalMono i₂ hi₂) (IsPullback.op_iff.mp hpb.flip)
    exact ⟨normalEpiOfNormalMonoUnop p₁ m⟩
  strictMono_of_isPushout {A B C' D i₁ p₁ p₂ i₂} hi₁ hp₁ hpo := by
    obtain ⟨m⟩ := h.strictEpi_of_isPullback (normalMonoUnopOfNormalEpi p₁ hp₁)
      (normalEpiUnopOfNormalMono i₁ hi₁) (IsPushout.op_iff.mp hpo.flip)
    exact ⟨normalMonoOfNormalEpiUnop i₂ m⟩

/-- Composition of strict monomorphisms in a category with cokernels where pushouts of strict
monomorphisms along strict epimorphisms are strict monomorphisms. -/
theorem strictMono_comp_of_isPushout {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasCokernels C]
    (hpo : ∀ {A B C' D : C} {i₁ : A ⟶ B} {p₁ : A ⟶ C'} {p₂ : B ⟶ D} {i₂ : C' ⟶ D},
      NormalMono i₁ → NormalEpi p₁ → IsPushout i₁ p₁ p₂ i₂ → Nonempty (NormalMono i₂))
    {A B C' : C} (f : A ⟶ B) (g : B ⟶ C')
    (hf : StrictMono C f) (hg : StrictMono C g) : StrictMono C (f ≫ g) := by
  obtain ⟨nf⟩ := hf
  obtain ⟨ng⟩ := hg
  have : Mono f := mono_of_isLimit_fork nf.isLimit
  have : Mono g := mono_of_isLimit_fork ng.isLimit
  have : Mono (f ≫ g) := mono_comp f g
  let p := cokernel.π (f ≫ g)
  let cf := cokernel.π f
  let u : cokernel f ⟶ cokernel (f ≫ g) :=
    cokernel.desc f (g ≫ p) (by rw [← Category.assoc, cokernel.condition])
  have hu : cf ≫ u = g ≫ p := cokernel.π_desc _ _ _
  have hpush : IsPushout g cf p u := by
    refine IsPushout.of_isColimit' ⟨hu.symm⟩ ?_
    refine PushoutCocone.IsColimit.mk _
      (fun s => cokernel.desc (f ≫ g) s.inl (by
        rw [Category.assoc, s.condition, ← Category.assoc, cokernel.condition, zero_comp]))
      (fun s => cokernel.π_desc _ _ _)
      (fun s => (cancel_epi cf).1 (by
        rw [← Category.assoc, hu, Category.assoc, cokernel.π_desc, s.condition]))
      (fun s m hm₁ _ => (cancel_epi p).1 (by rw [hm₁, cokernel.π_desc]))
  obtain ⟨nu⟩ := hpo ng (normalEpiCokernelPi f) hpush
  have : Mono u := mono_of_isLimit_fork nu.isLimit
  let cg := cokernel.π g
  let v : cokernel (f ≫ g) ⟶ cokernel g :=
    cokernel.desc (f ≫ g) cg (by rw [Category.assoc, cokernel.condition, comp_zero])
  have hv : p ≫ v = cg := cokernel.π_desc _ _ _
  refine ⟨⟨cokernel (f ≫ g), p, cokernel.condition (f ≫ g), ?_⟩⟩
  refine KernelFork.IsLimit.ofι' (f ≫ g) (cokernel.condition (f ≫ g)) fun {X} x hx => ?_
  have hxcg : x ≫ cg = 0 := by rw [← hv, ← Category.assoc, hx, zero_comp]
  obtain ⟨y, hy⟩ := KernelFork.IsLimit.lift' (isLimitCokernelOfNormalMono ng) x hxcg
  dsimp at hy
  have hycf : y ≫ cf = 0 := (cancel_mono u).1 (by
    rw [zero_comp, Category.assoc, hu, ← Category.assoc, hy, hx])
  obtain ⟨z, hz⟩ := KernelFork.IsLimit.lift' (isLimitCokernelOfNormalMono nf) y hycf
  dsimp at hz
  exact ⟨z, by rw [← Category.assoc, hz, hy]⟩

private theorem hasKernelsOp {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [HasCokernels C] : HasKernels Cᵒᵖ :=
  ⟨fun f => HasLimit.mk ⟨_, CokernelCofork.IsColimit.ofπOp
    (cokernel.π f.unop) (cokernel.condition f.unop) (cokernelIsCokernel f.unop)⟩⟩

private theorem hasCokernelsOp {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [HasKernels C] : HasCokernels Cᵒᵖ :=
  ⟨fun f => HasColimit.mk ⟨_, KernelFork.IsLimit.ofιOp
    (kernel.ι f.unop) (kernel.condition f.unop) (kernelIsKernel f.unop)⟩⟩

/-- Composition of strict epimorphisms in a category with kernels where pullbacks of strict
epimorphisms along strict monomorphisms are strict epimorphisms. -/
theorem strictEpi_comp_of_isPullback {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasKernels C]
    (hpb : ∀ {A B C' D : C} {i₁ : A ⟶ B} {p₁ : A ⟶ C'} {p₂ : B ⟶ D} {i₂ : C' ⟶ D},
      NormalMono i₂ → NormalEpi p₂ → IsPullback i₁ p₁ p₂ i₂ → Nonempty (NormalEpi p₁))
    {A B C' : C} (f : A ⟶ B) (g : B ⟶ C')
    (hf : StrictEpi C f) (hg : StrictEpi C g) : StrictEpi C (f ≫ g) := by
  have : HasCokernels Cᵒᵖ := hasCokernelsOp
  have hpoOp : ∀ {W X Y Z : Cᵒᵖ} {i₁ : W ⟶ X} {p₁ : W ⟶ Y} {p₂ : X ⟶ Z} {i₂ : Y ⟶ Z},
      NormalMono i₁ → NormalEpi p₁ → IsPushout i₁ p₁ p₂ i₂ → Nonempty (NormalMono i₂) := by
    intro W X Y Z i₁ p₁ p₂ i₂ hi₁ hp₁ hpo
    obtain ⟨m⟩ := hpb (normalMonoUnopOfNormalEpi p₁ hp₁)
      (normalEpiUnopOfNormalMono i₁ hi₁) (IsPushout.op_iff.mp hpo.flip)
    exact ⟨normalMonoOfNormalEpiUnop i₂ m⟩
  have hfOp : StrictMono Cᵒᵖ f.op := by rw [← strictEpi_op]; exact hf
  have hgOp : StrictMono Cᵒᵖ g.op := by rw [← strictEpi_op]; exact hg
  have hcompOp : StrictMono Cᵒᵖ (f ≫ g).op :=
    strictMono_comp_of_isPushout hpoOp g.op f.op hgOp hfOp
  rwa [← strictEpi_op] at hcompOp

/-- In an `IsProtoAbelianPullback` category with kernels, every pullback square of
strict monomorphisms and strict epimorphisms is a pushout square. -/
theorem isPushout_of_isPullback_of_strict {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C] [HasKernels C]
    (h : IsProtoAbelianPullback C)
    {A B C' D : C} {i₁ : A ⟶ B} {p₁ : A ⟶ C'} {p₂ : B ⟶ D} {i₂ : C' ⟶ D}
    (hp₁ : StrictEpi C p₁) (hp₂ : StrictEpi C p₂)
    (hpb : IsPullback i₁ p₁ p₂ i₂) : IsPushout i₁ p₁ p₂ i₂ := by
  obtain ⟨np₁⟩ := hp₁
  obtain ⟨np₂⟩ := hp₂
  obtain ⟨D', i'₂, p'₂, hpo⟩ := h.exists_pushout i₁ np₁
  let np'₂ := normalOfIsPushoutSndOfNormal hpo.w hpo.isColimit
  have : Epi p'₂ := epi_of_isColimit_cofork np'₂.isColimit
  let u : D' ⟶ D := hpo.desc p₂ i₂ hpb.w
  have hu₁ : p'₂ ≫ u = p₂ := hpo.inl_desc p₂ i₂ hpb.w
  have hu₂ : i'₂ ≫ u = i₂ := hpo.inr_desc p₂ i₂ hpb.w
  let k₁ : kernel p₁ ⟶ A := kernel.ι p₁
  have hw' : (k₁ ≫ i₁) ≫ p'₂ = 0 := by
    rw [Category.assoc, hpo.w, ← Category.assoc, kernel.condition, zero_comp]
  have hcolim' : IsColimit (CokernelCofork.ofπ p'₂ hw') := by
    refine CokernelCofork.IsColimit.ofπ' p'₂ hw' fun {W} f hf => ?_
    have hfk₁ : k₁ ≫ (i₁ ≫ f) = 0 := by rw [← Category.assoc]; exact hf
    obtain ⟨g, hg⟩ := CokernelCofork.IsColimit.desc'
      (isColimitKernelOfNormalEpi np₁) (i₁ ≫ f) hfk₁
    exact ⟨hpo.desc f g hg.symm, hpo.inl_desc _ _ _⟩
  have hw : (k₁ ≫ i₁) ≫ p₂ = 0 := by
    rw [Category.assoc, hpb.w, ← Category.assoc, kernel.condition, zero_comp]
  have hcolim : IsColimit (CokernelCofork.ofπ p₂ hw) := by
    refine CokernelCofork.IsColimit.ofπ' p₂ hw fun {W} f hf => ?_
    let k₂ : kernel p₂ ⟶ B := kernel.ι p₂
    have hk₂ : k₂ ≫ p₂ = (0 : kernel p₂ ⟶ C') ≫ i₂ := by
      rw [kernel.condition, zero_comp]
    let m : kernel p₂ ⟶ A := hpb.lift k₂ 0 hk₂
    have hm₁ : m ≫ i₁ = k₂ := hpb.lift_fst k₂ 0 hk₂
    have hm₂ : m ≫ p₁ = 0 := hpb.lift_snd k₂ 0 hk₂
    let n : kernel p₂ ⟶ kernel p₁ := kernel.lift p₁ m hm₂
    have hn : n ≫ k₁ = m := kernel.lift_ι p₁ m hm₂
    have hfk₂ : k₂ ≫ f = 0 := by
      rw [← hm₁, Category.assoc, ← hn, Category.assoc n k₁ (i₁ ≫ f),
        ← Category.assoc k₁ i₁ f, hf, comp_zero]
    exact CokernelCofork.IsColimit.desc' (isColimitKernelOfNormalEpi np₂) f hfk₂
  let e : D' ≅ D := IsColimit.coconePointUniqueUpToIso hcolim' hcolim
  have he : p'₂ ≫ e.hom = p₂ :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hcolim' hcolim WalkingParallelPair.one
  have hu_eq : u = e.hom := (cancel_epi p'₂).1 (hu₁.trans he.symm)
  have : IsIso u := by rw [hu_eq]; exact inferInstance
  exact hpo.of_iso (Iso.refl A) (Iso.refl B) (Iso.refl C') (asIso u)
    (by simp) (by simp) (by simp [hu₁]) (by simp [hu₂])

/-- Every category satisfying `IsProtoAbelianPullback` with kernels and cokernels carries a
canonical proto-exact structure with `admissibleMonos = StrictMono C` and
`admissibleEpis = StrictEpi C`. -/
noncomputable def IsProtoAbelianPullback.protoExactStructure {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C] [HasKernels C] [HasCokernels C]
    (h : IsProtoAbelianPullback C) : ProtoExactStructure C where
  inflations := StrictMono C
  deflations := StrictEpi C
  zero_to_mem_inflations {Z M} f hZ := by
    obtain rfl : f = 0 := hZ.eq_of_src f 0
    exact ⟨normalMonoZeroOfIsZero hZ⟩
  to_zero_mem_deflations {M Z} f hZ := by
    obtain rfl : f = 0 := hZ.eq_of_tgt f 0
    exact ⟨normalEpiZeroOfIsZero hZ⟩
  inflations_comp := ⟨strictMono_comp_of_isPushout h.strictMono_of_isPushout⟩
  deflations_comp := ⟨strictEpi_comp_of_isPullback h.strictEpi_of_isPullback⟩
  of_isIso_mem_inflations f _ := ⟨normalMonoOfIsIso f⟩
  of_isIso_mem_deflations f _ := ⟨normalEpiOfIsIso f⟩
  isPullback_iff_isPushout {A B C' D i₁ p₁ p₂ i₂} hi₁ hi₂ hp₁ hp₂ := by
    refine ⟨fun hpb => isPushout_of_isPullback_of_strict h hp₁ hp₂ hpb, fun hpo => ?_⟩
    have : HasKernels Cᵒᵖ := hasKernelsOp
    have : HasCokernels Cᵒᵖ := hasCokernelsOp
    have hi₂Op : StrictEpi Cᵒᵖ i₂.op := by rw [← strictMono_op]; exact hi₂
    have hi₁Op : StrictEpi Cᵒᵖ i₁.op := by rw [← strictMono_op]; exact hi₁
    have hpoOp := isPushout_of_isPullback_of_strict h.op hi₂Op hi₁Op hpo.op.flip
    exact hpoOp.unop.flip
  exists_isPullback {C' D B} i₂ p₂ hi₂ hp₂ := by
    obtain ⟨ni₂⟩ := hi₂
    obtain ⟨np₂⟩ := hp₂
    obtain ⟨A, i₁, p₁, hpb⟩ := h.exists_pullback p₂ ni₂
    exact ⟨A, i₁, p₁, ⟨normalOfIsPullbackFstOfNormal hpb.w hpb.isLimit⟩,
      h.strictEpi_of_isPullback ni₂ np₂ hpb, hpb⟩
  exists_isPushout {C' A B} i₁ p₁ hi₁ hp₁ := by
    obtain ⟨ni₁⟩ := hi₁
    obtain ⟨np₁⟩ := hp₁
    obtain ⟨D, i₂, p₂, hpo⟩ := h.exists_pushout i₁ np₁
    exact ⟨D, p₂, i₂, h.strictMono_of_isPushout ni₁ np₁ hpo,
      ⟨normalOfIsPushoutSndOfNormal hpo.w hpo.isColimit⟩, hpo⟩

/-- The admissible monomorphisms of `IsProtoAbelianPullback.protoExactStructure` are the strict
monomorphisms in `C`. -/
@[simp]
theorem IsProtoAbelianPullback.protoExactStructure_admissibleMonos {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C] [HasKernels C] [HasCokernels C]
    (h : IsProtoAbelianPullback C) :
    h.protoExactStructure.admissibleMonos = StrictMono C :=
  rfl

/-- The admissible epimorphisms of `IsProtoAbelianPullback.protoExactStructure` are the strict
epimorphisms in `C`. -/
@[simp]
theorem IsProtoAbelianPullback.protoExactStructure_admissibleEpis {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C] [HasKernels C] [HasCokernels C]
    (h : IsProtoAbelianPullback C) :
    h.protoExactStructure.admissibleEpis = StrictEpi C :=
  rfl

/-- Every André proto-abelian category satisfies `IsProtoAbelianPullback`. -/
theorem IsProtoAbelianAndre.toIsProtoAbelianPullback {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C] [HasKernels C] [HasCokernels C]
    (h : IsProtoAbelianAndre C) : IsProtoAbelianPullback C where
  exists_pullback p₂ hi₂ := exists_isPullback_of_normalMono p₂ hi₂
  exists_pushout i₁ hp₁ := exists_isPushout_of_normalEpi i₁ hp₁
  strictEpi_of_isPullback := h.strictEpi_of_isPullback
  strictMono_of_isPushout := h.strictMono_of_isPushout

/-- Every André proto-abelian category carries a canonical proto-exact structure whose admissible
monomorphisms are `StrictMono C` and whose admissible epimorphisms are `StrictEpi C`. -/
noncomputable def IsProtoAbelianAndre.protoExactStructure {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C] [HasKernels C] [HasCokernels C]
    (h : IsProtoAbelianAndre C) : ProtoExactStructure C :=
  h.toIsProtoAbelianPullback.protoExactStructure

/-- The admissible monomorphisms of `IsProtoAbelianAndre.protoExactStructure` are the strict
monomorphisms in `C`. -/
@[simp]
theorem IsProtoAbelianAndre.protoExactStructure_admissibleMonos {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C] [HasKernels C] [HasCokernels C]
    (h : IsProtoAbelianAndre C) :
    h.protoExactStructure.admissibleMonos = StrictMono C :=
  rfl

/-- The admissible epimorphisms of `IsProtoAbelianAndre.protoExactStructure` are the strict
epimorphisms in `C`. -/
@[simp]
theorem IsProtoAbelianAndre.protoExactStructure_admissibleEpis {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C] [HasKernels C] [HasCokernels C]
    (h : IsProtoAbelianAndre C) :
    h.protoExactStructure.admissibleEpis = StrictEpi C :=
  rfl

end Constructions

/-! ### Equivalence of proto-abelian structures -/

section Equivalences

/-- Every Dyckerhoff–Kapranov proto-abelian category with kernels and cokernels satisfies
`IsProtoAbelianPullback`. -/
theorem IsProtoAbelianDK.toIsProtoAbelianPullback {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C] [HasKernels C] [HasCokernels C]
    (h : IsProtoAbelianDK C) : IsProtoAbelianPullback C where
  exists_pullback p₂ hi₂ := exists_isPullback_of_normalMono p₂ hi₂
  exists_pushout i₁ hp₁ := exists_isPushout_of_normalEpi i₁ hp₁
  strictEpi_of_isPullback := h.strictEpi_of_isPullback
  strictMono_of_isPushout := h.strictMono_of_isPushout

/-- In a binormal category with kernels and cokernels, `IsProtoAbelianPullback` implies
`IsProtoAbelianDK`. -/
theorem IsProtoAbelianPullback.toIsProtoAbelianDK {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C]
    [IsNormalMonoCategory C] [IsNormalEpiCategory C] [HasKernels C] [HasCokernels C]
    (h : IsProtoAbelianPullback C) : IsProtoAbelianDK C :=
  IsProtoAbelianDK.of_protoExactStructure h.protoExactStructure
    (strictMono_eq_monomorphisms C) (strictEpi_eq_epimorphisms C)

/-- In a binormal category with kernels and cokernels, Dyckerhoff–Kapranov proto-abelianness is
equivalent to the pullback/pushout formulation of proto-abelianness. -/
theorem isProtoAbelianDK_iff_isProtoAbelianPullback (C : Type u) [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C]
    [IsNormalMonoCategory C] [IsNormalEpiCategory C] [HasKernels C] [HasCokernels C] :
    IsProtoAbelianDK C ↔ IsProtoAbelianPullback C :=
  ⟨IsProtoAbelianDK.toIsProtoAbelianPullback, IsProtoAbelianPullback.toIsProtoAbelianDK⟩

/-- Under `(PA1)` in a pointed category with kernels and cokernels, André proto-abelianness is
equivalent to the pullback/pushout formulation of proto-abelianness. -/
theorem isProtoAbelianAndre_iff_isProtoAbelianPullback_of_pa1 (C : Type u) [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C] [HasKernels C] [HasCokernels C]
    (hker : ∀ {X Y : C} (f : X ⟶ Y), IsZero (kernel f) → Mono f)
    (hcoker : ∀ {X Y : C} (f : X ⟶ Y), IsZero (cokernel f) → Epi f) :
    IsProtoAbelianAndre C ↔ IsProtoAbelianPullback C :=
  ⟨IsProtoAbelianAndre.toIsProtoAbelianPullback,
    fun h => ⟨hker, hcoker, h.strictEpi_of_isPullback, h.strictMono_of_isPushout⟩⟩

/-- In a binormal category with kernels and cokernels satisfying `(PA1)`, André proto-abelianness
is equivalent to Dyckerhoff–Kapranov proto-abelianness. -/
theorem isProtoAbelianAndre_iff_isProtoAbelianDK_of_pa1 (C : Type u) [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C]
    [IsNormalMonoCategory C] [IsNormalEpiCategory C] [HasKernels C] [HasCokernels C]
    (hker : ∀ {X Y : C} (f : X ⟶ Y), IsZero (kernel f) → Mono f)
    (hcoker : ∀ {X Y : C} (f : X ⟶ Y), IsZero (cokernel f) → Epi f) :
    IsProtoAbelianAndre C ↔ IsProtoAbelianDK C :=
  (isProtoAbelianAndre_iff_isProtoAbelianPullback_of_pa1 C hker hcoker).trans
    (isProtoAbelianDK_iff_isProtoAbelianPullback C).symm

/-- When a binormal category with kernels and cokernels is both André and Dyckerhoff–Kapranov
proto-abelian, their induced proto-exact structures coincide. -/
theorem IsProtoAbelianAndre.protoExactStructure_eq_dk {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C]
    [IsNormalMonoCategory C] [IsNormalEpiCategory C] [HasKernels C] [HasCokernels C]
    (hA : IsProtoAbelianAndre C) (hDK : IsProtoAbelianDK C) :
    hA.protoExactStructure = hDK.protoExactStructure := by
  ext X Y f
  · change hA.protoExactStructure.admissibleMonos f ↔ hDK.protoExactStructure.admissibleMonos f
    rw [IsProtoAbelianAndre.protoExactStructure_admissibleMonos,
      IsProtoAbelianDK.protoExactStructure_admissibleMonos, strictMono_eq_monomorphisms C]
  · change hA.protoExactStructure.admissibleEpis f ↔ hDK.protoExactStructure.admissibleEpis f
    rw [IsProtoAbelianAndre.protoExactStructure_admissibleEpis,
      IsProtoAbelianDK.protoExactStructure_admissibleEpis, strictEpi_eq_epimorphisms C]

end Equivalences

/-! ### Abelian category witnesses -/

section AbelianWitness

/-- Every abelian category satisfies `IsProtoAbelianPullback`. -/
theorem isProtoAbelianPullback_of_abelian (C : Type u) [Category.{v} C] [Abelian C] :
    IsProtoAbelianPullback C where
  exists_pullback p₂ hi₂ := exists_isPullback_of_normalMono p₂ hi₂
  exists_pushout i₁ hp₁ := exists_isPushout_of_normalEpi i₁ hp₁
  strictEpi_of_isPullback {_ _ _ _ _ _ _ _} _ hp₂ hpb := by
    have hp₂' : (TauCeti.ExactStructure.abelian C).IsDeflation _ :=
      (TauCeti.ExactStructure.abelian_isDeflation_iff _).mpr
        (epi_of_isColimit_cofork hp₂.isColimit)
    have hp₁' : Epi _ := (TauCeti.ExactStructure.abelian_isDeflation_iff _).mp
      (MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb hp₂')
    exact ⟨normalEpiOfEpi _⟩
  strictMono_of_isPushout {_ _ _ _ _ _ _ _} hi₁ _ hpo := by
    have hi₁' : (TauCeti.ExactStructure.abelian C).IsInflation _ :=
      (TauCeti.ExactStructure.abelian_isInflation_iff _).mpr
        (mono_of_isLimit_fork hi₁.isLimit)
    have hi₂' : Mono _ := (TauCeti.ExactStructure.abelian_isInflation_iff _).mp
      (MorphismProperty.IsStableUnderCobaseChange.of_isPushout hpo.flip hi₁')
    exact ⟨normalMonoOfMono _⟩

/-- Every abelian category is proto-abelian in the sense of Dyckerhoff–Kapranov. -/
theorem isProtoAbelianDK_of_abelian (C : Type u) [Category.{v} C] [Abelian C] :
    IsProtoAbelianDK C :=
  (isProtoAbelianPullback_of_abelian C).toIsProtoAbelianDK

/-- Every abelian category is proto-abelian in the sense of André. -/
theorem isProtoAbelianAndre_of_abelian (C : Type u) [Category.{v} C] [Abelian C] :
    IsProtoAbelianAndre C :=
  (isProtoAbelianAndre_iff_isProtoAbelianPullback_of_pa1 C
    (fun f hk => Abelian.mono_of_kernel_ι_eq_zero f (hk.eq_of_src _ _))
    (fun f hc => Abelian.epi_of_cokernel_π_eq_zero f (hc.eq_of_tgt _ _))).mpr
    (isProtoAbelianPullback_of_abelian C)

/-- On an abelian category, the admissible monomorphisms of the Dyckerhoff–Kapranov
proto-exact structure are all monomorphisms. -/
theorem isProtoAbelianDK_of_abelian_admissibleMonos (C : Type u) [Category.{v} C] [Abelian C] :
    (isProtoAbelianDK_of_abelian C).protoExactStructure.admissibleMonos =
      MorphismProperty.monomorphisms C :=
  (isProtoAbelianDK_of_abelian C).protoExactStructure_admissibleMonos

/-- On an abelian category, the admissible epimorphisms of the Dyckerhoff–Kapranov
proto-exact structure are all epimorphisms. -/
theorem isProtoAbelianDK_of_abelian_admissibleEpis (C : Type u) [Category.{v} C] [Abelian C] :
    (isProtoAbelianDK_of_abelian C).protoExactStructure.admissibleEpis =
      MorphismProperty.epimorphisms C :=
  (isProtoAbelianDK_of_abelian C).protoExactStructure_admissibleEpis

/-- On an abelian category, the André and Dyckerhoff–Kapranov proto-exact structures coincide. -/
theorem isProtoAbelianAndre_of_abelian_protoExactStructure_eq_dk
    (C : Type u) [Category.{v} C] [Abelian C] :
    (isProtoAbelianAndre_of_abelian C).protoExactStructure =
      (isProtoAbelianDK_of_abelian C).protoExactStructure :=
  (isProtoAbelianAndre_of_abelian C).protoExactStructure_eq_dk
    (isProtoAbelianDK_of_abelian C)

end AbelianWitness

end

end CategoryTheory
