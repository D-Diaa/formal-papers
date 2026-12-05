module

public import PaperLib.CategoryTheory.Monad.Endofunctor.Iterate
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import TauCeti.CategoryTheory.Adjunction.Additive

import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.Additive
import TauCeti.CategoryTheory.Abelian.Exact

/-!
# Cleft Extensions of Abelian Categories: Core Theory and Intertwining

A cleft extension of an abelian category `B` by an abelian category `A` (Beligiannis; Green,
Psaroudakis, and Solberg) equips a faithful right-exact right adjoint `e : A ⥤ B` and its left
adjoint `l : B ⥤ A` with a section `i : B ⥤ A` (`i ⋙ e ≅ 𝟭 B`). This module develops the core
theory of cleft extensions: epimorphic counits, nilpotent endofunctors, exactness of `e` and `i`,
the kernel endofunctor `G : A ⥤ A`, the induced base endofunctor `F := i ⋙ G ⋙ e : B ⥤ B`,
the biproduct splitting `l ⋙ e ≅ 𝟭 B ⊞ F`, intertwining of all iterates
(`e ⋙ iter F n ≅ iter G n ⋙ e`), nilpotency equivalence, and right exactness of `F` and `G`.
Morphism cleft extensions and non-faithful projection counterexamples are formalized in
`PaperLib.CategoryTheory.Abelian.CleftExtension.Arrow`.

## Main declarations

- `CategoryTheory.Adjunction.mapCounitSplitEpi`,
  `CategoryTheory.Adjunction.epi_counit_of_faithful_right`: split epimorphism
  `e.map (adj.counit.app X)` and epimorphism `adj.counit` when `e` is faithful.
- `CategoryTheory.Functor.IsNilpotent`: nilpotency
  `∃ n ≥ 1, ∀ X, IsZero ((PaperLib.CategoryTheory.Functor.iter H n).obj X)`.
- `CategoryTheory.Abelian.CleftExtension`, `CategoryTheory.Abelian.CleftExtension.refl`,
  `CategoryTheory.Abelian.preservesFiniteColimits_right_tfae`: cleft extensions, identity cleft
  extension, and exactness characterization for `e`.
- `CategoryTheory.Abelian.CleftExtension.G`, `CategoryTheory.Abelian.CleftExtension.F`,
  `CategoryTheory.Abelian.CleftExtension.compObjBiprodIso`,
  `CategoryTheory.Abelian.CleftExtension.compBiprodIso`,
  `CategoryTheory.Abelian.CleftExtension.intertwineIterIso`,
  `CategoryTheory.Abelian.CleftExtension.isNilpotent_F_iff_isNilpotent_G`: induced endofunctors,
  biproduct decomposition, iterate intertwining, and nilpotency equivalence.
-/

@[expose] public section

namespace CategoryTheory

open Category Limits ZeroObject

/-! ### 1. Epimorphic counits and nilpotent endofunctors -/

section EpimorphicCounit
variable {B A : Type*} [Category* B] [Category* A] {l : B ⥤ A} {e : A ⥤ B}

namespace Adjunction

/-- `e.map (adj.counit.app X)` as a `SplitEpi` with section `adj.unit.app (e.obj X)`. -/
@[simps] def mapCounitSplitEpi (adj : l ⊣ e) (X : A) :
    SplitEpi (e.map (adj.counit.app X)) :=
  ⟨adj.unit.app (e.obj X), adj.right_triangle_components X⟩

/-- For any `adj : l ⊣ e`, `e.map (adj.counit.app X)` is a split epimorphism for every `X : A`. -/
instance isSplitEpi_map_counit_app (adj : l ⊣ e) (X : A) :
    IsSplitEpi (e.map (adj.counit.app X)) := ⟨⟨adj.mapCounitSplitEpi X⟩⟩

/-- When `e` in `adj : l ⊣ e` is faithful, `adj.counit` is an epimorphism in `A ⥤ A`. -/
instance epi_counit_of_faithful_right (adj : l ⊣ e) [e.Faithful] : Epi adj.counit :=
  NatTrans.epi_of_epi_app adj.counit

end Adjunction
end EpimorphicCounit

section NilpotentEndofunctors
open PaperLib.CategoryTheory.Functor (iter iterOneIso iterMapIso id_iter_obj)

/-- An endofunctor `H : C ⥤ C` is *nilpotent* if some iterate `iter H n` (`n ≥ 1`) vanishes. -/
def Functor.IsNilpotent {C : Type*} [Category* C] (H : C ⥤ C) : Prop :=
  ∃ n ≥ 1, ∀ X : C, IsZero ((iter H n).obj X)

/-- Definitional expansion of `H.IsNilpotent`. -/
lemma Functor.isNilpotent_def {C : Type*} [Category* C] (H : C ⥤ C) :
    H.IsNilpotent = (∃ n ≥ 1, ∀ X : C, IsZero ((iter H n).obj X)) := rfl

/-- An endofunctor `H` is nilpotent iff some iterate `iter H n` (`n ≥ 1`) vanishes objectwise. -/
@[grind =] lemma Functor.isNilpotent_iff {C : Type*} [Category* C] (H : C ⥤ C) :
    H.IsNilpotent ↔ ∃ n ≥ 1, ∀ X : C, IsZero ((iter H n).obj X) := Iff.rfl

/-- `(iter H 1).obj X` is a zero object iff `H.obj X` is a zero object. -/
@[simp, grind =] lemma Functor.isZero_iter_one_obj_iff {C : Type*} [Category* C] (H : C ⥤ C)
    (X : C) : IsZero ((iter H 1).obj X) ↔ IsZero (H.obj X) :=
  Iso.isZero_iff ((iterOneIso H).app X)

/-- Nilpotency of endofunctors transfers forward along a natural isomorphism `H₁ ≅ H₂`. -/
theorem Functor.IsNilpotent.of_iso {C : Type*} [Category* C] {H₁ H₂ : C ⥤ C}
    (e : H₁ ≅ H₂) (h : H₁.IsNilpotent) : H₂.IsNilpotent :=
  let ⟨n, hn, h0⟩ := h
  ⟨n, hn, fun X ↦ (h0 X).of_iso ((iterMapIso e n).symm.app X)⟩

/-- Naturally isomorphic endofunctors satisfy `H₁.IsNilpotent ↔ H₂.IsNilpotent`. -/
theorem Functor.isNilpotent_iff_of_iso {C : Type*} [Category* C] {H₁ H₂ : C ⥤ C}
    (e : H₁ ≅ H₂) : H₁.IsNilpotent ↔ H₂.IsNilpotent :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- In a category `C` with a zero object, `(Functor.const C).obj 0` is nilpotent at `n = 1`. -/
theorem Functor.isNilpotent_const_zero (C : Type*) [Category* C] [HasZeroObject C] :
    ((Functor.const C).obj (0 : C)).IsNilpotent :=
  ⟨1, le_rfl, fun X ↦ (Functor.isZero_iter_one_obj_iff _ X).mpr (isZero_zero C)⟩

/-- On `ModuleCat.{0} ℤ`, the constant zero endofunctor is nilpotent. -/
theorem Functor.isNilpotent_const_zero_moduleCat_int :
    ((Functor.const (ModuleCat.{0} ℤ)).obj (0 : ModuleCat.{0} ℤ)).IsNilpotent :=
  Functor.isNilpotent_const_zero (ModuleCat.{0} ℤ)

/-- On `ModuleCat.{0} ℤ`, the identity endofunctor `𝟭 (ModuleCat.{0} ℤ)` is not nilpotent. -/
theorem Functor.not_isNilpotent_id_moduleCat_int : ¬ (𝟭 (ModuleCat.{0} ℤ)).IsNilpotent := by
  rintro ⟨n, _, h0⟩; have hZ := h0 (ModuleCat.of ℤ ℤ)
  rw [id_iter_obj] at hZ
  exact not_subsingleton ℤ (ModuleCat.isZero_of_iff_subsingleton.mp hZ)
end NilpotentEndofunctors

namespace Abelian

/-! ### 2. Cleft extensions and exactness of the section functor -/

section CleftExtensionBasic
universe v₁ v₂ u₁ u₂

/-- For `adj : l ⊣ e` between abelian categories, preserving finite colimits for `e` is equivalent
to preserving finite limits and colimits, homology, exactness, and short exact sequences. -/
theorem preservesFiniteColimits_right_tfae {B : Type u₁} [Category.{v₁} B] [Abelian B]
    {A : Type u₂} [Category.{v₂} A] [Abelian A] {l : B ⥤ A} {e : A ⥤ B} (adj : l ⊣ e) :
    have : e.IsRightAdjoint := adj.isRightAdjoint
    have : e.Additive := Functor.additive_of_isRightAdjoint e
    List.TFAE [PreservesFiniteColimits e, PreservesFiniteLimits e ∧ PreservesFiniteColimits e,
      e.PreservesHomology, ∀ S : ShortComplex A, S.Exact → (S.map e).Exact,
      ∀ S : ShortComplex A, S.ShortExact → (S.map e).ShortExact] := by
  let _ : e.IsRightAdjoint := adj.isRightAdjoint
  let _ : e.Additive := Functor.additive_of_isRightAdjoint e; have hExact := Functor.exact_tfae e
  tfae_have 1 ↔ 2 := ⟨fun hColim ↦ ⟨inferInstance, hColim⟩, And.right⟩
  tfae_have 2 ↔ 3 := hExact.out 4 3; tfae_have 3 ↔ 4 := hExact.out 3 2
  tfae_have 4 ↔ 5 := hExact.out 2 1; tfae_finish

/-- For `adj : l ⊣ e` between abelian categories, `e` preserves finite colimits iff homology. -/
theorem preservesFiniteColimits_iff_preservesHomology_of_adjunction
    {B : Type u₁} [Category.{v₁} B] [Abelian B] {A : Type u₂} [Category.{v₂} A] [Abelian A]
    {l : B ⥤ A} {e : A ⥤ B} (adj : l ⊣ e) :
    have : e.IsRightAdjoint := adj.isRightAdjoint
    have : e.Additive := Functor.additive_of_isRightAdjoint e
    PreservesFiniteColimits e ↔ e.PreservesHomology :=
  (preservesFiniteColimits_right_tfae adj).out 1 3

/-- A *cleft extension* `(B, A, i, e, l)` bundles `i : B ⥤ A`, `e : A ⥤ B`, `l : B ⥤ A`,
`adj : l ⊣ e`, and `iso : i ⋙ e ≅ 𝟭 B` with `e` faithful and preserving finite colimits. -/
structure CleftExtension (B : Type u₁) [Category.{v₁} B] [Abelian B]
    (A : Type u₂) [Category.{v₂} A] [Abelian A] where
  /-- The section functor `i : B ⥤ A`. -/ i : B ⥤ A
  /-- The faithful right-exact retraction functor `e : A ⥤ B`. -/ e : A ⥤ B
  /-- The left adjoint `l : B ⥤ A` to `e`. -/ l : B ⥤ A
  /-- The adjunction `l ⊣ e`. -/ adj : l ⊣ e
  /-- The section isomorphism `i ⋙ e ≅ 𝟭 B`. -/ iso : i ⋙ e ≅ 𝟭 B
  /-- Faithfulness of `e`. -/ [faithful_e : e.Faithful]
  /-- Finite-colimit preservation of `e`. -/ [preservesFiniteColimits_e : PreservesFiniteColimits e]

attribute [instance] CleftExtension.faithful_e CleftExtension.preservesFiniteColimits_e

namespace CleftExtension

section Refl
variable (B : Type u₁) [Category.{v₁} B] [Abelian B]
/-- The identity cleft extension `(B, B, 𝟭 B, 𝟭 B, 𝟭 B)` of an abelian category `B`. -/
@[simps] def refl : CleftExtension B B :=
  ⟨𝟭 B, 𝟭 B, 𝟭 B, Adjunction.id, Functor.leftUnitor (𝟭 B)⟩

/-- `CleftExtension B B` is inhabited by `CleftExtension.refl B`. -/
instance instInhabited : Inhabited (CleftExtension B B) := ⟨refl B⟩
end Refl

variable {B : Type u₁} [Category.{v₁} B] [Abelian B]
  {A : Type u₂} [Category.{v₂} A] [Abelian A]

/-- In a cleft extension `E`, `E.e` is a right adjoint. -/
instance instIsRightAdjointE (E : CleftExtension B A) : E.e.IsRightAdjoint := E.adj.isRightAdjoint

/-- In a cleft extension `E`, `E.l` is a left adjoint. -/
instance instIsLeftAdjointL (E : CleftExtension B A) : E.l.IsLeftAdjoint := E.adj.isLeftAdjoint

/-- In a cleft extension `E`, `E.e` is additive. -/
instance instAdditiveE (E : CleftExtension B A) : E.e.Additive :=
  Functor.additive_of_isRightAdjoint E.e

/-- In a cleft extension `E`, `E.e` preserves limits of every size. -/
noncomputable instance instPreservesLimitsOfSizeE.{w, w'} (E : CleftExtension B A) :
    PreservesLimitsOfSize.{w, w'} E.e := E.adj.rightAdjoint_preservesLimits

/-- In a cleft extension `E`, `E.e` preserves finite limits. -/
instance instPreservesFiniteLimitsE (E : CleftExtension B A) : PreservesFiniteLimits E.e :=
  E.e.preservesFiniteLimits_of_preservesMonomorphisms

/-- In a cleft extension `E`, `E.e` preserves homology. -/
noncomputable instance instPreservesHomologyE (E : CleftExtension B A) : E.e.PreservesHomology :=
  (preservesFiniteColimits_iff_preservesHomology_of_adjunction E.adj).mp inferInstance

/-- In a cleft extension `E`, `E.l` is additive. -/
instance instAdditiveL (E : CleftExtension B A) : E.l.Additive := E.adj.left_adjoint_additive

/-- In a cleft extension `E`, `E.l` preserves colimits of every size. -/
noncomputable instance instPreservesColimitsOfSizeL.{w, w'} (E : CleftExtension B A) :
    PreservesColimitsOfSize.{w, w'} E.l := E.adj.leftAdjoint_preservesColimits

/-- In a cleft extension `E`, every `E.adj.counit.app X` is an epimorphism. -/
instance instEpiCounitApp (E : CleftExtension B A) (X : A) : Epi (E.adj.counit.app X) :=
  E.adj.counit_epi_of_R_faithful X

/-- In a cleft extension `E`, `E.adj.counit` is an epimorphism in `A ⥤ A`. -/
instance instEpiCounit (E : CleftExtension B A) : Epi E.adj.counit :=
  E.adj.epi_counit_of_faithful_right

private lemma map_i_eq_conj (E : CleftExtension B A) {X Y : B} (g : X ⟶ Y) :
    E.e.map (E.i.map g) = E.iso.hom.app X ≫ g ≫ E.iso.inv.app Y := by
  rw [← cancel_mono (E.iso.hom.app Y), assoc, assoc, Iso.inv_hom_id_app]
  change (E.i ⋙ E.e).map g ≫ E.iso.hom.app Y = E.iso.hom.app X ≫ g ≫ 𝟙 Y
  rw [comp_id]; exact E.iso.hom.naturality g

/-- Full-faithfulness data for `E.i` via `E.iso.inv.app X ≫ E.e.map f ≫ E.iso.hom.app Y`. -/
@[simps] def fullyFaithfulI (E : CleftExtension B A) : E.i.FullyFaithful where
  preimage f := E.iso.inv.app _ ≫ E.e.map f ≫ E.iso.hom.app _
  map_preimage f := by apply E.e.map_injective; rw [E.map_i_eq_conj]; simp
  preimage_map _ := by rw [E.map_i_eq_conj]; simp

/-- In a cleft extension `E`, `E.i : B ⥤ A` is faithful. -/
instance instFaithfulI (E : CleftExtension B A) : E.i.Faithful := E.fullyFaithfulI.faithful

/-- In a cleft extension `E`, `E.i : B ⥤ A` is full. -/
instance instFullI (E : CleftExtension B A) : E.i.Full := E.fullyFaithfulI.full

/-- In a cleft extension `E`, `E.i : B ⥤ A` is additive. -/
instance instAdditiveI (E : CleftExtension B A) : E.i.Additive where
  map_add {_ _ _ _} := by
    apply E.e.map_injective; rw [E.e.map_add, E.map_i_eq_conj, E.map_i_eq_conj, E.map_i_eq_conj]
    simp only [Preadditive.add_comp, Preadditive.comp_add]

/-- In a cleft extension `E`, `E.i : B ⥤ A` preserves exactness of short complexes. -/
theorem map_exact_i (E : CleftExtension B A) {S : ShortComplex B} (hS : S.Exact) :
    (S.map E.i).Exact :=
  E.e.reflects_exact_of_faithful _ (ShortComplex.exact_of_iso
    (ShortComplex.isoMk (E.iso.symm.app S.X₁) (E.iso.symm.app S.X₂) (E.iso.symm.app S.X₃)
      (E.iso.inv.naturality S.f).symm (E.iso.inv.naturality S.g).symm) hS)

/-- In a cleft extension `E`, `E.i : B ⥤ A` preserves homology. -/
noncomputable instance instPreservesHomologyI (E : CleftExtension B A) : E.i.PreservesHomology :=
  E.i.preservesHomology_of_map_exact fun _ hS ↦ E.map_exact_i hS

/-- In a cleft extension `E`, `E.i : B ⥤ A` preserves finite colimits. -/
noncomputable instance instPreservesFiniteColimitsI (E : CleftExtension B A) :
    PreservesFiniteColimits E.i := E.i.preservesFiniteColimits_of_preservesHomology

/-- In a cleft extension `E`, `E.i : B ⥤ A` preserves finite limits. -/
noncomputable instance instPreservesFiniteLimitsI (E : CleftExtension B A) :
    PreservesFiniteLimits E.i := E.i.preservesFiniteLimits_of_preservesMonomorphisms

/-- In a cleft extension `E`, `E.i : B ⥤ A` preserves short exact sequences. -/
theorem map_shortExact_i (E : CleftExtension B A) {S : ShortComplex B} (hS : S.ShortExact) :
    (S.map E.i).ShortExact := hS.map_of_exact E.i

/-- Applying `E.i : B ⥤ A` preserves and reflects short exactness of short complexes. -/
@[simp, grind =] theorem shortExact_map_i_iff (E : CleftExtension B A) (S : ShortComplex B) :
    (S.map E.i).ShortExact ↔ S.ShortExact := ShortExact.shortExact_map_iff E.i

/-! ### 3. The kernel endofunctor `G` and relative splitting -/

/-- Kernel endofunctor `E.G : A ⥤ A` sending `X ↦ kernel (E.adj.counit.app X)`. -/
noncomputable def G (E : CleftExtension B A) : A ⥤ A where
  obj X := kernel (E.adj.counit.app X)
  map {X Y} f := kernel.lift (E.adj.counit.app Y)
    (kernel.ι (E.adj.counit.app X) ≫ E.l.map (E.e.map f)) <| by
      have h : E.l.map (E.e.map f) ≫ E.adj.counit.app Y = E.adj.counit.app X ≫ f :=
        E.adj.counit.naturality f
      rw [assoc, h, kernel.condition_assoc, zero_comp]
  map_id X := (cancel_mono (kernel.ι (E.adj.counit.app X))).mp (by simp)
  map_comp _ _ := (cancel_mono (kernel.ι (E.adj.counit.app _))).mp (by simp)

/-- Definitional formula `E.G.obj X = kernel (E.adj.counit.app X)`. -/
lemma G_obj_def (E : CleftExtension B A) (X : A) : E.G.obj X = kernel (E.adj.counit.app X) := rfl

/-- Natural monomorphism `E.w : E.G ⟶ E.e ⋙ E.l` given by `kernel.ι (E.adj.counit.app X)`. -/
noncomputable def w (E : CleftExtension B A) : E.G ⟶ E.e ⋙ E.l :=
  { app X := kernel.ι (E.adj.counit.app X), naturality _ _ _ := kernel.lift_ι _ _ _ }

/-- Definitional formula `E.w.app X = kernel.ι (E.adj.counit.app X)`. -/
lemma w_app_def (E : CleftExtension B A) (X : A) : E.w.app X = kernel.ι (E.adj.counit.app X) := rfl

/-- Every component `E.w.app X` is a monomorphism in `A`. -/
instance instMonoWApp (E : CleftExtension B A) (X : A) : Mono (E.w.app X) :=
  inferInstanceAs (Mono (kernel.ι (E.adj.counit.app X)))

/-- `E.w : E.G ⟶ E.e ⋙ E.l` is a monomorphism in `A ⥤ A`. -/
instance instMonoW (E : CleftExtension B A) : Mono E.w := NatTrans.mono_of_mono_app E.w

/-- Kernel condition `E.w.app X ≫ E.adj.counit.app X = 0` at `X : A`. -/
@[reassoc (attr := simp), grind =] lemma w_comp_counit_app (E : CleftExtension B A) (X : A) :
    E.w.app X ≫ E.adj.counit.app X = 0 := kernel.condition (E.adj.counit.app X)

/-- Naturality `E.G.map f ≫ E.w.app Y = E.w.app X ≫ E.l.map (E.e.map f)` of `E.w`. -/
@[reassoc, grind =]
lemma G_map_comp_w_app (E : CleftExtension B A) {X Y : A} (f : X ⟶ Y) :
    E.G.map f ≫ E.w.app Y = E.w.app X ≫ E.l.map (E.e.map f) := E.w.naturality f

/-- `(E.G.obj X, E.w.app X)` is a limit kernel fork of `E.adj.counit.app X`. -/
noncomputable def isLimitGKernelFork (E : CleftExtension B A) (X : A) :
    IsLimit (KernelFork.ofι (E.w.app X) (E.w_comp_counit_app X)) :=
  kernelIsKernel (E.adj.counit.app X)

/-- Uniqueness characterization of `E.G.map f` via postcomposition with `E.w.app Y`. -/
theorem G_map_eq (E : CleftExtension B A) {X Y : A} (f : X ⟶ Y) (g : E.G.obj X ⟶ E.G.obj Y)
    (hg : g ≫ E.w.app Y = E.w.app X ≫ E.l.map (E.e.map f)) : g = E.G.map f := by
  rw [← cancel_mono (E.w.app Y), hg, E.G_map_comp_w_app]

/-- The counit short complex `E.G.obj X ⟶ E.l.obj (E.e.obj X) ⟶ X` at `X : A`. -/
@[simps! X₁ X₂ X₃ f g] noncomputable def counitShortComplex (E : CleftExtension B A) (X : A) :
    ShortComplex A := ShortComplex.mk (E.w.app X) (E.adj.counit.app X) (E.w_comp_counit_app X)

/-- Every `E.counitShortComplex X` is short exact in `A`. -/
theorem shortExact_counitShortComplex (E : CleftExtension B A) (X : A) :
    (E.counitShortComplex X).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (E.isLimitGKernelFork X)
  mono_f := E.instMonoWApp X
  epi_g := E.instEpiCounitApp X

/-- Applying `E.e` to `E.counitShortComplex X` yields a split short exact sequence in `B`. -/
noncomputable def mapCounitSplitting (E : CleftExtension B A) (X : A) :
    ((E.counitShortComplex X).map E.e).Splitting :=
  have hSE := (E.shortExact_counitShortComplex X).map_of_exact E.e
  ShortComplex.Splitting.ofExactOfSection _ hSE.exact
    (E.adj.unit.app (E.e.obj X)) (E.adj.right_triangle_components X) hSE.mono_f

/-- The section of `E.mapCounitSplitting X` is `E.adj.unit.app (E.e.obj X)`. -/
@[simp, grind =] lemma mapCounitSplitting_s (E : CleftExtension B A) (X : A) :
    (E.mapCounitSplitting X).s = E.adj.unit.app (E.e.obj X) := rfl

/-- Natural retraction `E.rG : E.e ⋙ E.l ⋙ E.e ⟶ E.G ⋙ E.e` from `E.mapCounitSplitting`. -/
noncomputable def rG (E : CleftExtension B A) : E.e ⋙ E.l ⋙ E.e ⟶ E.G ⋙ E.e where
  app X := (E.mapCounitSplitting X).r
  naturality {X Y} f := by
    let rX : E.e.obj (E.l.obj (E.e.obj X)) ⟶ E.e.obj (E.G.obj X) := (E.mapCounitSplitting X).r
    let rY : E.e.obj (E.l.obj (E.e.obj Y)) ⟶ E.e.obj (E.G.obj Y) := (E.mapCounitSplitting Y).r
    let wX : E.e.obj (E.G.obj X) ⟶ E.e.obj (E.l.obj (E.e.obj X)) := E.e.map (E.w.app X)
    let wY : E.e.obj (E.G.obj Y) ⟶ E.e.obj (E.l.obj (E.e.obj Y)) := E.e.map (E.w.app Y)
    let _ : Mono wY := ((E.shortExact_counitShortComplex Y).map_of_exact E.e).mono_f
    have hY : rY ≫ wY = 𝟙 _ - (E.e.map (E.adj.counit.app Y) ≫ E.adj.unit.app (E.e.obj Y) :
        E.e.obj (E.l.obj (E.e.obj Y)) ⟶ _) := (E.mapCounitSplitting Y).r_f
    have hX : rX ≫ wX = 𝟙 _ - (E.e.map (E.adj.counit.app X) ≫ E.adj.unit.app (E.e.obj X) :
        E.e.obj (E.l.obj (E.e.obj X)) ⟶ _) := (E.mapCounitSplitting X).r_f
    have hGW : E.e.map (E.G.map f) ≫ wY = wX ≫ E.e.map (E.l.map (E.e.map f)) := by
      change E.e.map (E.G.map f) ≫ E.e.map (E.w.app Y) = _
      rw [← E.e.map_comp, E.G_map_comp_w_app, E.e.map_comp]
    apply (cancel_mono wY).mp
    change (E.e.map (E.l.map (E.e.map f)) ≫ rY) ≫ wY = (rX ≫ E.e.map (E.G.map f)) ≫ wY
    rw [assoc, assoc, hY, Preadditive.comp_sub, comp_id, hGW, ← assoc rX, hX,
      Preadditive.sub_comp, id_comp]; congr 1
    have hC : E.l.map (E.e.map f) ≫ E.adj.counit.app Y = E.adj.counit.app X ≫ f :=
      E.adj.counit.naturality f
    have hU : E.e.map f ≫ E.adj.unit.app (E.e.obj Y) =
        E.adj.unit.app (E.e.obj X) ≫ E.e.map (E.l.map (E.e.map f)) :=
      E.adj.unit.naturality (E.e.map f)
    rw [← assoc, ← E.e.map_comp, hC, E.e.map_comp, assoc, hU, assoc]

/-- The retraction of `E.mapCounitSplitting X` is `E.rG.app X`. -/
@[simp, grind =] lemma mapCounitSplitting_r (E : CleftExtension B A) (X : A) :
    (E.mapCounitSplitting X).r = E.rG.app X := rfl

/-- Retraction identity `E.e.map (E.w.app X) ≫ E.rG.app X = 𝟙 (E.e.obj (E.G.obj X))`. -/
@[reassoc (attr := simp), grind =] lemma map_w_comp_rG_app (E : CleftExtension B A) (X : A) :
    E.e.map (E.w.app X) ≫ E.rG.app X = 𝟙 (E.e.obj (E.G.obj X)) := (E.mapCounitSplitting X).f_r

/-- Orthogonality identity `E.adj.unit.app (E.e.obj X) ≫ E.rG.app X = 0` at `X : A`. -/
@[reassoc (attr := simp), grind =] lemma unit_comp_rG_app (E : CleftExtension B A) (X : A) :
    E.adj.unit.app (E.e.obj X) ≫ E.rG.app X = 0 := (E.mapCounitSplitting X).s_r

/-- Projection identity `rG ≫ e(w) = 𝟙 - e(ε) ≫ η` at `X : A`. -/
@[reassoc] theorem rG_comp_map_w_app (E : CleftExtension B A) (X : A) :
    E.rG.app X ≫ E.e.map (E.w.app X) = 𝟙 (E.e.obj (E.l.obj (E.e.obj X))) -
      (E.e.map (E.adj.counit.app X) ≫ E.adj.unit.app (E.e.obj X) :
        E.e.obj (E.l.obj (E.e.obj X)) ⟶ E.e.obj (E.l.obj (E.e.obj X))) :=
  (E.mapCounitSplitting X).r_f

/-! ### 4. The induced base endofunctor `F` and biproduct decomposition -/

/-- Comparison transformation `E.γ : E.l ⟶ E.i` with `l(φ⁻¹) ≫ ε_{i X}`. -/
def γ (E : CleftExtension B A) : E.l ⟶ E.i where
  app X := E.l.map (E.iso.inv.app X) ≫ E.adj.counit.app (E.i.obj X)
  naturality {X Y} f := by
    have hI : f ≫ E.iso.inv.app Y = E.iso.inv.app X ≫ E.e.map (E.i.map f) :=
      E.iso.inv.naturality f
    have hC : E.l.map (E.e.map (E.i.map f)) ≫ E.adj.counit.app (E.i.obj Y) =
        E.adj.counit.app (E.i.obj X) ≫ E.i.map f := E.adj.counit.naturality (E.i.map f)
    rw [← assoc, ← E.l.map_comp, hI, E.l.map_comp, assoc, hC, assoc]

/-- Definitional formula for the component `E.γ.app X`. -/
lemma γ_app_def (E : CleftExtension B A) (X : B) :
    E.γ.app X = E.l.map (E.iso.inv.app X) ≫ E.adj.counit.app (E.i.obj X) := rfl

/-- Induced base endofunctor `E.F := E.i ⋙ E.G ⋙ E.e : B ⥤ B`. -/
noncomputable def F (E : CleftExtension B A) : B ⥤ B := E.i ⋙ E.G ⋙ E.e

/-- Definitional formula `E.F = E.i ⋙ E.G ⋙ E.e`. -/
lemma F_def (E : CleftExtension B A) : E.F = E.i ⋙ E.G ⋙ E.e := rfl

/-- Natural monomorphism `E.v : E.F ⟶ E.l ⋙ E.e`. -/
noncomputable def v (E : CleftExtension B A) : E.F ⟶ E.l ⋙ E.e where
  app X := E.e.map (E.w.app (E.i.obj X)) ≫ E.e.map (E.l.map (E.iso.hom.app X))
  naturality {X Y} f := by
    change E.e.map (E.G.map (E.i.map f)) ≫
        (E.e.map (E.w.app (E.i.obj Y)) ≫ E.e.map (E.l.map (E.iso.hom.app Y))) =
      (E.e.map (E.w.app (E.i.obj X)) ≫ E.e.map (E.l.map (E.iso.hom.app X))) ≫
        E.e.map (E.l.map f)
    have hI : E.e.map (E.i.map f) ≫ E.iso.hom.app Y = E.iso.hom.app X ≫ f :=
      E.iso.hom.naturality f
    rw [← assoc, ← E.e.map_comp, E.G_map_comp_w_app, E.e.map_comp, assoc, ← E.e.map_comp,
      ← E.l.map_comp, hI, E.l.map_comp, E.e.map_comp, assoc]

/-- Definitional formula for the component `E.v.app X`. -/
lemma v_app_def (E : CleftExtension B A) (X : B) :
    E.v.app X = E.e.map (E.w.app (E.i.obj X)) ≫ E.e.map (E.l.map (E.iso.hom.app X)) := rfl

/-- Natural projection `E.π : E.l ⋙ E.e ⟶ 𝟭 B` via `whiskerRight E.γ E.e ≫ E.iso.hom`. -/
def π (E : CleftExtension B A) : E.l ⋙ E.e ⟶ 𝟭 B :=
  Functor.whiskerRight E.γ E.e ≫ E.iso.hom

/-- Definitional formula `E.π = Functor.whiskerRight E.γ E.e ≫ E.iso.hom`. -/
lemma π_def (E : CleftExtension B A) : E.π = Functor.whiskerRight E.γ E.e ≫ E.iso.hom := rfl

/-- Expanded component formula for `E.π.app X`. -/
@[reassoc] theorem π_app_eq (E : CleftExtension B A) (X : B) :
    E.π.app X = E.e.map (E.l.map (E.iso.inv.app X)) ≫
      E.e.map (E.adj.counit.app (E.i.obj X)) ≫ E.iso.hom.app X := by
  change E.e.map (E.γ.app X) ≫ E.iso.hom.app X = _; rw [γ_app_def, E.e.map_comp, assoc]

private lemma map_l_e_iso_hom_inv (E : CleftExtension B A) (X : B) :
    (E.e.map (E.l.map (E.iso.hom.app X)) : E.e.obj (E.l.obj (E.e.obj (E.i.obj X))) ⟶ _) ≫
      E.e.map (E.l.map (E.iso.inv.app X)) = 𝟙 (E.e.obj (E.l.obj (E.e.obj (E.i.obj X)))) := by
  rw [← E.e.map_comp, ← E.l.map_comp, E.iso.hom_inv_id_app X]
  change E.e.map (E.l.map (𝟙 (E.e.obj (E.i.obj X)))) = _; rw [E.l.map_id, E.e.map_id]

private lemma map_l_e_iso_inv_hom (E : CleftExtension B A) (X : B) :
    (E.e.map (E.l.map (E.iso.inv.app X)) : E.e.obj (E.l.obj X) ⟶ _) ≫
      E.e.map (E.l.map (E.iso.hom.app X)) = 𝟙 (E.e.obj (E.l.obj X)) := by
  rw [← E.e.map_comp, ← E.l.map_comp, E.iso.inv_hom_id_app X]
  change E.e.map (E.l.map (𝟙 X)) = _; rw [E.l.map_id, E.e.map_id]

/-- Natural retraction `E.rF : E.l ⋙ E.e ⟶ E.F`. -/
noncomputable def rF (E : CleftExtension B A) : E.l ⋙ E.e ⟶ E.F where
  app X := E.e.map (E.l.map (E.iso.inv.app X)) ≫ E.rG.app (E.i.obj X)
  naturality {X Y} f := by
    change E.e.map (E.l.map f) ≫ (E.e.map (E.l.map (E.iso.inv.app Y)) ≫ E.rG.app (E.i.obj Y)) =
      (E.e.map (E.l.map (E.iso.inv.app X)) ≫ E.rG.app (E.i.obj X)) ≫
        E.e.map (E.G.map (E.i.map f))
    have hI : f ≫ E.iso.inv.app Y = E.iso.inv.app X ≫ E.e.map (E.i.map f) :=
      E.iso.inv.naturality f
    have hR : E.e.map (E.l.map (E.e.map (E.i.map f))) ≫ E.rG.app (E.i.obj Y) =
        E.rG.app (E.i.obj X) ≫ E.e.map (E.G.map (E.i.map f)) := E.rG.naturality (E.i.map f)
    rw [← assoc, ← E.e.map_comp, ← E.l.map_comp, hI, E.l.map_comp, E.e.map_comp,
      assoc, hR, assoc]

/-- Definitional formula for the component `E.rF.app X`. -/
lemma rF_app_def (E : CleftExtension B A) (X : B) :
    E.rF.app X = E.e.map (E.l.map (E.iso.inv.app X)) ≫ E.rG.app (E.i.obj X) := rfl

/-- Retraction identity `E.v.app X ≫ E.rF.app X = 𝟙 (E.F.obj X)` at `X : B`. -/
@[reassoc (attr := simp), grind =] lemma v_comp_rF_app (E : CleftExtension B A) (X : B) :
    E.v.app X ≫ E.rF.app X = 𝟙 (E.F.obj X) := by
  let rGX : E.e.obj (E.l.obj (E.e.obj (E.i.obj X))) ⟶ E.e.obj (E.G.obj (E.i.obj X)) :=
    E.rG.app (E.i.obj X)
  let wX : E.e.obj (E.G.obj (E.i.obj X)) ⟶ E.e.obj (E.l.obj (E.e.obj (E.i.obj X))) :=
    E.e.map (E.w.app (E.i.obj X))
  let homX : E.e.obj (E.l.obj (E.e.obj (E.i.obj X))) ⟶ E.e.obj (E.l.obj X) :=
    E.e.map (E.l.map (E.iso.hom.app X))
  let invX : E.e.obj (E.l.obj X) ⟶ E.e.obj (E.l.obj (E.e.obj (E.i.obj X))) :=
    E.e.map (E.l.map (E.iso.inv.app X))
  have hAssoc : (wX ≫ homX) ≫ (invX ≫ rGX) = wX ≫ (homX ≫ invX) ≫ rGX := by
    simp only [assoc]
  exact hAssoc.trans ((congrArg (wX ≫ ·)
    ((congrArg (· ≫ rGX) (map_l_e_iso_hom_inv E X)).trans (id_comp rGX))).trans
    (E.map_w_comp_rG_app (E.i.obj X)))

/-- Every component `E.v.app X` is a monomorphism in `B` (split by `E.rF.app X`). -/
instance instMonoVApp (E : CleftExtension B A) (X : B) : Mono (E.v.app X) :=
  ⟨fun {_} _ _ hfg ↦ by
    simpa only [assoc, E.v_comp_rF_app X, comp_id] using congrArg (· ≫ E.rF.app X) hfg⟩

/-- `E.v : E.F ⟶ E.l ⋙ E.e` is a monomorphism in `B ⥤ B`. -/
instance instMonoV (E : CleftExtension B A) : Mono E.v := NatTrans.mono_of_mono_app E.v

/-- Section identity `E.adj.unit.app X ≫ E.π.app X = 𝟙 X` at `X : B`. -/
@[reassoc (attr := simp), grind =] lemma unit_comp_π_app (E : CleftExtension B A) (X : B) :
    E.adj.unit.app X ≫ E.π.app X = 𝟙 X := by
  rw [π_app_eq]
  have hNat : E.adj.unit.app X ≫ E.e.map (E.l.map (E.iso.inv.app X)) =
      E.iso.inv.app X ≫ E.adj.unit.app (E.e.obj (E.i.obj X)) :=
    (E.adj.unit.naturality (E.iso.inv.app X)).symm
  rw [reassoc_of% hNat, Adjunction.right_triangle_components_assoc]; exact E.iso.inv_hom_id_app X

/-- Complex condition `E.v.app X ≫ E.π.app X = 0` at `X : B`. -/
@[reassoc (attr := simp), grind =]
lemma v_comp_π_app (E : CleftExtension B A) (X : B) : E.v.app X ≫ E.π.app X = 0 := by
  let wX : E.e.obj (E.G.obj (E.i.obj X)) ⟶ E.e.obj (E.l.obj (E.e.obj (E.i.obj X))) :=
    E.e.map (E.w.app (E.i.obj X))
  let cX : E.e.obj (E.l.obj (E.e.obj (E.i.obj X))) ⟶ E.e.obj (E.i.obj X) :=
    E.e.map (E.adj.counit.app (E.i.obj X))
  let homX : E.e.obj (E.l.obj (E.e.obj (E.i.obj X))) ⟶ E.e.obj (E.l.obj X) :=
    E.e.map (E.l.map (E.iso.hom.app X))
  let invX : E.e.obj (E.l.obj X) ⟶ E.e.obj (E.l.obj (E.e.obj (E.i.obj X))) :=
    E.e.map (E.l.map (E.iso.inv.app X))
  have hInvW : wX ≫ homX ≫ invX = wX :=
    (congrArg (wX ≫ ·) (map_l_e_iso_hom_inv E X)).trans (comp_id wX)
  have hwc : wX ≫ cX = 0 := by
    change E.e.map (E.w.app (E.i.obj X)) ≫ E.e.map (E.adj.counit.app (E.i.obj X)) = 0
    rw [← E.e.map_comp, E.w_comp_counit_app, E.e.map_zero]
  have hπ : (E.π.app X : E.e.obj (E.l.obj X) ⟶ X) = invX ≫ cX ≫ E.iso.hom.app X :=
    E.π_app_eq X
  change (wX ≫ homX) ≫ (E.π.app X : E.e.obj (E.l.obj X) ⟶ X) = 0
  have hAssoc : (wX ≫ homX) ≫ (invX ≫ cX ≫ E.iso.hom.app X) =
      ((wX ≫ homX ≫ invX) ≫ cX) ≫ E.iso.hom.app X := by simp only [assoc]
  rw [hπ, hAssoc, hInvW, hwc, zero_comp]

/-- Induced base short complex `E.F.obj X ⟶ E.e.obj (E.l.obj X) ⟶ X` at `X : B`. -/
@[simps! X₁ X₂ X₃ f g] noncomputable def baseShortComplex (E : CleftExtension B A) (X : B) :
    ShortComplex B := ShortComplex.mk (E.v.app X) (E.π.app X) (E.v_comp_π_app X)

/-- Explicit isomorphism `((E.counitShortComplex (E.i.obj X)).map E.e) ≅ E.baseShortComplex X`. -/
@[simps! hom_τ₁ hom_τ₂ hom_τ₃ inv_τ₁ inv_τ₂ inv_τ₃]
noncomputable def mapCounitShortComplexIsoBase (E : CleftExtension B A) (X : B) :
    (E.counitShortComplex (E.i.obj X)).map E.e ≅ E.baseShortComplex X :=
  ShortComplex.isoMk (Iso.refl (E.F.obj X)) ((E.l ⋙ E.e).mapIso (E.iso.app X)) (E.iso.app X)
    ((id_comp (E.v.app X)).trans (E.v_app_def X))
    (by
      let cX : E.e.obj (E.l.obj (E.e.obj (E.i.obj X))) ⟶ E.e.obj (E.i.obj X) :=
        E.e.map (E.adj.counit.app (E.i.obj X))
      let homX : E.e.obj (E.l.obj (E.e.obj (E.i.obj X))) ⟶ E.e.obj (E.l.obj X) :=
        E.e.map (E.l.map (E.iso.hom.app X))
      let invX : E.e.obj (E.l.obj X) ⟶ E.e.obj (E.l.obj (E.e.obj (E.i.obj X))) :=
        E.e.map (E.l.map (E.iso.inv.app X))
      have hπ : (E.π.app X : E.e.obj (E.l.obj X) ⟶ X) = invX ≫ cX ≫ E.iso.hom.app X :=
        E.π_app_eq X
      change homX ≫ (E.π.app X : E.e.obj (E.l.obj X) ⟶ X) = cX ≫ E.iso.hom.app X
      rw [hπ, ← assoc homX invX]
      exact (congrArg (· ≫ (cX ≫ E.iso.hom.app X)) (map_l_e_iso_hom_inv E X)).trans
        (id_comp (cX ≫ E.iso.hom.app X)))

/-- Orthogonality identity `E.adj.unit.app X ≫ E.rF.app X = 0` at `X : B`. -/
@[reassoc (attr := simp), grind =]
lemma unit_comp_rF_app (E : CleftExtension B A) (X : B) : E.adj.unit.app X ≫ E.rF.app X = 0 := by
  change E.adj.unit.app X ≫ (E.e.map (E.l.map (E.iso.inv.app X)) ≫ E.rG.app (E.i.obj X)) = 0
  have hNat : E.adj.unit.app X ≫ E.e.map (E.l.map (E.iso.inv.app X)) =
      E.iso.inv.app X ≫ E.adj.unit.app (E.e.obj (E.i.obj X)) :=
    (E.adj.unit.naturality (E.iso.inv.app X)).symm
  rw [← assoc, hNat, assoc, E.unit_comp_rG_app, comp_zero]

/-- Partition-of-unity identity `(rF ≫ v) + (π ≫ η) = 𝟙` at `X : B`. -/
theorem rF_comp_v_add_π_comp_unit_app (E : CleftExtension B A) (X : B) :
    (E.rF.app X ≫ E.v.app X : E.e.obj (E.l.obj X) ⟶ E.e.obj (E.l.obj X)) +
      (E.π.app X ≫ E.adj.unit.app X : E.e.obj (E.l.obj X) ⟶ E.e.obj (E.l.obj X)) =
      𝟙 (E.e.obj (E.l.obj X)) := by
  let invX : E.e.obj (E.l.obj X) ⟶ E.e.obj (E.l.obj (E.e.obj (E.i.obj X))) :=
    E.e.map (E.l.map (E.iso.inv.app X))
  let homX : E.e.obj (E.l.obj (E.e.obj (E.i.obj X))) ⟶ E.e.obj (E.l.obj X) :=
    E.e.map (E.l.map (E.iso.hom.app X))
  let rwX : E.e.obj (E.l.obj (E.e.obj (E.i.obj X))) ⟶ E.e.obj (E.l.obj (E.e.obj (E.i.obj X))) :=
    E.rG.app (E.i.obj X) ≫ E.e.map (E.w.app (E.i.obj X))
  let cuX : E.e.obj (E.l.obj (E.e.obj (E.i.obj X))) ⟶ E.e.obj (E.l.obj (E.e.obj (E.i.obj X))) :=
    E.e.map (E.adj.counit.app (E.i.obj X)) ≫ E.adj.unit.app (E.e.obj (E.i.obj X))
  have h1 : (E.rF.app X ≫ E.v.app X : E.e.obj (E.l.obj X) ⟶ E.e.obj (E.l.obj X)) =
      invX ≫ rwX ≫ homX := by
    change (invX ≫ E.rG.app (E.i.obj X)) ≫ (E.e.map (E.w.app (E.i.obj X)) ≫ homX) = _
    simp only [rwX, assoc]
  have hCU : invX ≫ cuX ≫ homX =
      (E.π.app X ≫ E.adj.unit.app X : E.e.obj (E.l.obj X) ⟶ E.e.obj (E.l.obj X)) := by
    have hUnit :
        E.adj.unit.app (E.e.obj (E.i.obj X)) ≫ homX = E.iso.hom.app X ≫ E.adj.unit.app X :=
      (E.adj.unit.naturality (E.iso.hom.app X)).symm
    have hπ : (E.π.app X : E.e.obj (E.l.obj X) ⟶ X) =
        invX ≫ E.e.map (E.adj.counit.app (E.i.obj X)) ≫ E.iso.hom.app X := E.π_app_eq X
    change invX ≫
        (E.e.map (E.adj.counit.app (E.i.obj X)) ≫ E.adj.unit.app (E.e.obj (E.i.obj X))) ≫ homX =
      (E.π.app X : E.e.obj (E.l.obj X) ⟶ X) ≫ E.adj.unit.app X
    rw [hπ]; simp only [← hUnit, assoc]
  rw [h1, show rwX = _ - cuX from E.rG_comp_map_w_app (E.i.obj X), Preadditive.sub_comp, id_comp,
    Preadditive.comp_sub, map_l_e_iso_inv_hom E X, hCU, sub_add_cancel]

/-- Projection identity `E.rF.app X ≫ E.v.app X = 𝟙 _ - E.π.app X ≫ E.adj.unit.app X`. -/
@[reassoc] theorem rF_comp_v_app (E : CleftExtension B A) (X : B) :
    E.rF.app X ≫ E.v.app X = 𝟙 (E.e.obj (E.l.obj X)) -
      (E.π.app X ≫ E.adj.unit.app X : E.e.obj (E.l.obj X) ⟶ E.e.obj (E.l.obj X)) :=
  eq_sub_of_add_eq (E.rF_comp_v_add_π_comp_unit_app X)

/-- Canonical splitting of `E.baseShortComplex X` with `(E.rF.app X, E.adj.unit.app X)`. -/
@[simps] noncomputable def baseSplitting (E : CleftExtension B A) (X : B) :
    (E.baseShortComplex X).Splitting :=
  ⟨E.rF.app X, E.adj.unit.app X, E.v_comp_rF_app X, E.unit_comp_π_app X,
    E.rF_comp_v_add_π_comp_unit_app X⟩

/-- Every `E.baseShortComplex X` is short exact in `B`. -/
theorem shortExact_baseShortComplex (E : CleftExtension B A) (X : B) :
    (E.baseShortComplex X).ShortExact := (E.baseSplitting X).shortExact

/-- Natural objectwise biproduct decomposition `(E.l ⋙ E.e).obj X ≅ X ⊞ E.F.obj X`. -/
@[simps] noncomputable def compObjBiprodIso (E : CleftExtension B A) (X : B) :
    (E.l ⋙ E.e).obj X ≅ X ⊞ E.F.obj X where
  hom := biprod.lift (E.π.app X) (E.rF.app X)
  inv := biprod.desc (E.adj.unit.app X) (E.v.app X)
  hom_inv_id := by rw [biprod.lift_desc, add_comm]; exact E.rF_comp_v_add_π_comp_unit_app X
  inv_hom_id := by ext <;> simp

/-- Naturality of `(E.compObjBiprodIso ·).hom` with respect to `f : X ⟶ Y`. -/
@[reassoc] theorem compObjBiprodIso_hom_naturality (E : CleftExtension B A)
    {X Y : B} (f : X ⟶ Y) :
    (E.l ⋙ E.e).map f ≫ (E.compObjBiprodIso Y).hom =
      (E.compObjBiprodIso X).hom ≫ biprod.map f (E.F.map f) := by
  ext; · simpa using E.π.naturality f
  · simpa using E.rF.naturality f

/-- Naturality of `(E.compObjBiprodIso ·).inv` with respect to `f : X ⟶ Y`. -/
@[reassoc] theorem compObjBiprodIso_inv_naturality (E : CleftExtension B A)
    {X Y : B} (f : X ⟶ Y) :
    biprod.map f (E.F.map f) ≫ (E.compObjBiprodIso Y).inv =
      (E.compObjBiprodIso X).inv ≫ (E.l ⋙ E.e).map f := by ext <;> simp

/-- Functor-level biproduct isomorphism `E.l ⋙ E.e ≅ 𝟭 B ⊞ E.F` in `B ⥤ B`. -/
@[simps] noncomputable def compBiprodIso (E : CleftExtension B A) :
    E.l ⋙ E.e ≅ 𝟭 B ⊞ E.F where
  hom := biprod.lift E.π E.rF
  inv := biprod.desc E.adj.unit E.v
  hom_inv_id := by
    rw [biprod.lift_desc]; ext X; simpa [add_comm] using E.rF_comp_v_add_π_comp_unit_app X
  inv_hom_id := by
    have hup : E.adj.unit ≫ E.π = 𝟙 (𝟭 B) := by ext X; exact E.unit_comp_π_app X
    have hvp : E.v ≫ E.π = 0 := by ext X; exact E.v_comp_π_app X
    have hur : E.adj.unit ≫ E.rF = 0 := by ext X; exact E.unit_comp_rF_app X
    have hvr : E.v ≫ E.rF = 𝟙 E.F := by ext X; exact E.v_comp_rF_app X
    apply biprod.hom_ext <;> apply biprod.hom_ext'
    · rw [assoc, biprod.lift_fst, biprod.inl_desc_assoc, hup, id_comp, biprod.inl_fst]
    · rw [assoc, biprod.lift_fst, biprod.inr_desc_assoc, hvp, id_comp, biprod.inr_fst]
    · rw [assoc, biprod.lift_snd, biprod.inl_desc_assoc, hur, id_comp, biprod.inl_snd]
    · rw [assoc, biprod.lift_snd, biprod.inr_desc_assoc, hvr, id_comp, biprod.inr_snd]

/-! ### 5. Intertwining of iterates, nilpotency equivalence, and right exactness -/

/-- Natural isomorphism `E.intertwineIso : E.e ⋙ E.F ≅ E.G ⋙ E.e`. -/
@[simps] noncomputable def intertwineIso (E : CleftExtension B A) :
    E.e ⋙ E.F ≅ E.G ⋙ E.e where
  hom :=
    { app X := E.v.app (E.e.obj X) ≫ E.rG.app X
      naturality {X Y} f := by
        change E.F.map (E.e.map f) ≫ (E.v.app (E.e.obj Y) ≫ E.rG.app Y) =
          (E.v.app (E.e.obj X) ≫ E.rG.app X) ≫ E.e.map (E.G.map f)
        have hV : E.F.map (E.e.map f) ≫ E.v.app (E.e.obj Y) =
            E.v.app (E.e.obj X) ≫ E.e.map (E.l.map (E.e.map f)) := E.v.naturality (E.e.map f)
        have hR : E.e.map (E.l.map (E.e.map f)) ≫ E.rG.app Y =
            E.rG.app X ≫ E.e.map (E.G.map f) := E.rG.naturality f
        rw [← assoc, hV, assoc, hR, assoc] }
  inv :=
    { app X := E.e.map (E.w.app X) ≫ E.rF.app (E.e.obj X)
      naturality {X Y} f := by
        change E.e.map (E.G.map f) ≫ (E.e.map (E.w.app Y) ≫ E.rF.app (E.e.obj Y)) =
          (E.e.map (E.w.app X) ≫ E.rF.app (E.e.obj X)) ≫ E.F.map (E.e.map f)
        have hR : E.e.map (E.l.map (E.e.map f)) ≫ E.rF.app (E.e.obj Y) =
            E.rF.app (E.e.obj X) ≫ E.F.map (E.e.map f) := E.rF.naturality (E.e.map f)
        rw [← assoc, ← E.e.map_comp, E.G_map_comp_w_app, E.e.map_comp, assoc, hR, assoc] }
  hom_inv_id := by
    ext X
    let rwX : E.e.obj (E.l.obj (E.e.obj X)) ⟶ E.e.obj (E.l.obj (E.e.obj X)) :=
      E.rG.app X ≫ E.e.map (E.w.app X)
    let cuX : E.e.obj (E.l.obj (E.e.obj X)) ⟶ E.e.obj (E.l.obj (E.e.obj X)) :=
      E.e.map (E.adj.counit.app X) ≫ E.adj.unit.app (E.e.obj X)
    let rFX : E.e.obj (E.l.obj (E.e.obj X)) ⟶ E.F.obj (E.e.obj X) := E.rF.app (E.e.obj X)
    have hCU : cuX ≫ rFX = 0 := by
      change (E.e.map (E.adj.counit.app X) ≫ E.adj.unit.app (E.e.obj X)) ≫ rFX = 0
      rw [assoc]; exact (congrArg (E.e.map (E.adj.counit.app X) ≫ ·)
        (E.unit_comp_rF_app (E.e.obj X))).trans comp_zero
    have hSub : rwX ≫ rFX = rFX := by
      rw [show rwX = 𝟙 _ - cuX from E.rG_comp_map_w_app X, Preadditive.sub_comp, id_comp, hCU,
        sub_zero]
    change (E.v.app (E.e.obj X) ≫ E.rG.app X) ≫ (E.e.map (E.w.app X) ≫ rFX) =
      𝟙 (E.F.obj (E.e.obj X))
    have hAssoc : (E.v.app (E.e.obj X) ≫ E.rG.app X) ≫ (E.e.map (E.w.app X) ≫ rFX) =
        E.v.app (E.e.obj X) ≫ rwX ≫ rFX := by simp only [rwX, assoc]
    rw [hAssoc, hSub]; exact E.v_comp_rF_app (E.e.obj X)
  inv_hom_id := by
    ext X
    let rvX : E.e.obj (E.l.obj (E.e.obj X)) ⟶ E.e.obj (E.l.obj (E.e.obj X)) :=
      E.rF.app (E.e.obj X) ≫ E.v.app (E.e.obj X)
    let puX : E.e.obj (E.l.obj (E.e.obj X)) ⟶ E.e.obj (E.l.obj (E.e.obj X)) :=
      E.π.app (E.e.obj X) ≫ E.adj.unit.app (E.e.obj X)
    let rGX : E.e.obj (E.l.obj (E.e.obj X)) ⟶ E.e.obj (E.G.obj X) := E.rG.app X
    have hPU : puX ≫ rGX = 0 := by
      change (E.π.app (E.e.obj X) ≫ E.adj.unit.app (E.e.obj X)) ≫ rGX = 0; rw [assoc]
      exact (congrArg (E.π.app (E.e.obj X) ≫ ·) (E.unit_comp_rG_app X)).trans comp_zero
    have hSub : rvX ≫ rGX = rGX := by
      rw [show rvX = 𝟙 _ - puX from E.rF_comp_v_app (E.e.obj X), Preadditive.sub_comp, id_comp,
        hPU, sub_zero]
    change (E.e.map (E.w.app X) ≫ E.rF.app (E.e.obj X)) ≫ (E.v.app (E.e.obj X) ≫ rGX) =
      𝟙 (E.e.obj (E.G.obj X))
    have hAssoc : (E.e.map (E.w.app X) ≫ E.rF.app (E.e.obj X)) ≫ (E.v.app (E.e.obj X) ≫ rGX) =
        E.e.map (E.w.app X) ≫ rvX ≫ rGX := by simp only [rvX, assoc]
    rw [hAssoc, hSub]; exact E.map_w_comp_rG_app X

/-- Iterated intertwining isomorphism `E.e ⋙ iter E.F n ≅ iter E.G n ⋙ E.e` for `n : ℕ`. -/
noncomputable def intertwineIterIso (E : CleftExtension B A) :
    ∀ n : ℕ,
      E.e ⋙ PaperLib.CategoryTheory.Functor.iter E.F n ≅
        PaperLib.CategoryTheory.Functor.iter E.G n ⋙ E.e
  | 0 => Functor.rightUnitor E.e ≪≫ (Functor.leftUnitor E.e).symm
  | n + 1 =>
      (Functor.associator E.e (PaperLib.CategoryTheory.Functor.iter E.F n) E.F).symm ≪≫
      Functor.isoWhiskerRight (E.intertwineIterIso n) E.F ≪≫
      Functor.associator (PaperLib.CategoryTheory.Functor.iter E.G n) E.e E.F ≪≫
      Functor.isoWhiskerLeft (PaperLib.CategoryTheory.Functor.iter E.G n) E.intertwineIso ≪≫
      (Functor.associator (PaperLib.CategoryTheory.Functor.iter E.G n) E.G E.e).symm

/-- Base case `n = 0` forward component of `E.intertwineIterIso` at `X : A`. -/
@[simp, grind =] lemma intertwineIterIso_zero_hom_app (E : CleftExtension B A) (X : A) :
    (E.intertwineIterIso 0).hom.app X = 𝟙 (E.e.obj X) := comp_id (𝟙 (E.e.obj X))

/-- Base case `n = 0` inverse component of `E.intertwineIterIso` at `X : A`. -/
@[simp, grind =] lemma intertwineIterIso_zero_inv_app (E : CleftExtension B A) (X : A) :
    (E.intertwineIterIso 0).inv.app X = 𝟙 (E.e.obj X) := comp_id (𝟙 (E.e.obj X))

/-- Inductive step `n + 1` forward component of `E.intertwineIterIso` at `X : A`. -/
@[simp, grind =] lemma intertwineIterIso_succ_hom_app (E : CleftExtension B A) (n : ℕ) (X : A) :
    (E.intertwineIterIso (n + 1)).hom.app X = E.F.map ((E.intertwineIterIso n).hom.app X) ≫
      E.v.app (E.e.obj ((PaperLib.CategoryTheory.Functor.iter E.G n).obj X)) ≫
        E.rG.app ((PaperLib.CategoryTheory.Functor.iter E.G n).obj X) := by
  simp [intertwineIterIso]

/-- Inductive step `n + 1` inverse component of `E.intertwineIterIso` at `X : A`. -/
@[simp, grind =] lemma intertwineIterIso_succ_inv_app (E : CleftExtension B A) (n : ℕ) (X : A) :
    (E.intertwineIterIso (n + 1)).inv.app X =
      (E.e.map (E.w.app ((PaperLib.CategoryTheory.Functor.iter E.G n).obj X)) ≫
          E.rF.app (E.e.obj ((PaperLib.CategoryTheory.Functor.iter E.G n).obj X))) ≫
        E.F.map ((E.intertwineIterIso n).inv.app X) := by
  simp [intertwineIterIso]

/-- `iter E.F n` vanishes on all objects of `B` iff `iter E.G n` vanishes on all objects of `A`. -/
theorem isZero_F_iter_iff_isZero_G_iter (E : CleftExtension B A) (n : ℕ) :
    (∀ X : B, IsZero ((PaperLib.CategoryTheory.Functor.iter E.F n).obj X)) ↔
      (∀ Y : A, IsZero ((PaperLib.CategoryTheory.Functor.iter E.G n).obj Y)) := by
  refine ⟨fun hF Y ↦ ?_, fun hG X ↦
    ((E.e.map_isZero (hG (E.i.obj X))).of_iso ((E.intertwineIterIso n).app (E.i.obj X))).of_iso
      ((PaperLib.CategoryTheory.Functor.iter E.F n).mapIso (E.iso.app X).symm)⟩
  have heZ : IsZero (E.e.obj ((PaperLib.CategoryTheory.Functor.iter E.G n).obj Y)) :=
    (hF (E.e.obj Y)).of_iso ((E.intertwineIterIso n).symm.app Y)
  rw [IsZero.iff_id_eq_zero] at heZ ⊢
  apply E.e.map_injective; rw [E.e.map_id, E.e.map_zero, heZ]

/-- For any cleft extension `E`, `E.F.IsNilpotent ↔ E.G.IsNilpotent`. -/
@[grind =] theorem isNilpotent_F_iff_isNilpotent_G (E : CleftExtension B A) :
    E.F.IsNilpotent ↔ E.G.IsNilpotent := by
  simp only [Functor.isNilpotent_iff, E.isZero_F_iter_iff_isZero_G_iter]

/-- In a cleft extension `E`, `E.G : A ⥤ A` is additive. -/
instance instAdditiveG (E : CleftExtension B A) : E.G.Additive where
  map_add {_ Y _ _} := by
    rw [← cancel_mono (E.w.app Y), Preadditive.add_comp, E.G_map_comp_w_app, E.G_map_comp_w_app,
      E.G_map_comp_w_app, E.e.map_add, E.l.map_add, Preadditive.comp_add]

/-- In a cleft extension `E`, `E.F : B ⥤ B` is additive. -/
instance instAdditiveF (E : CleftExtension B A) : E.F.Additive := by rw [F_def]; infer_instance

/-- In a cleft extension `E`, `E.F : B ⥤ B` preserves finite colimits (is right exact). -/
noncomputable instance instPreservesFiniteColimitsF (E : CleftExtension B A) :
    PreservesFiniteColimits E.F :=
  ObjectProperty.preservesFiniteColimits.prop_of_retract
    (Retract.mk E.v E.rF (by ext X; exact E.v_comp_rF_app X)) inferInstance

/-- In a cleft extension `E`, `E.G : A ⥤ A` preserves finite colimits (is right exact). -/
noncomputable instance instPreservesFiniteColimitsG (E : CleftExtension B A) :
    PreservesFiniteColimits E.G := by
  have hComp : PreservesFiniteColimits (E.G ⋙ E.e) :=
    preservesFiniteColimits_of_natIso E.intertwineIso
  rw [E.G.preservesFiniteColimits_iff_forall_exact_map_and_epi]; intro S hS
  have hMap := ((E.G ⋙ E.e).preservesFiniteColimits_iff_forall_exact_map_and_epi.mp hComp) S hS
  exact ⟨E.e.reflects_exact_of_faithful (S.map E.G) hMap.1, E.e.epi_of_epi_map hMap.2⟩

end CleftExtension
end CleftExtensionBasic
end Abelian
end CategoryTheory
