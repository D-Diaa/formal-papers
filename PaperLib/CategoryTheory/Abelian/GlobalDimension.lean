module

public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import TauCeti.RingTheory.GlobalDimension

import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.RingTheory.ZMod.LocalRing
import TauCeti.Algebra.Homology.Ext.Equivalence
import TauCeti.Algebra.Homology.ShortComplex.Splitting
import TauCeti.CategoryTheory.Abelian.Injective.Basic
import TauCeti.CategoryTheory.Abelian.RightDerived
import TauCeti.CategoryTheory.Exact.Injective
import TauCeti.CategoryTheory.Exact.Resolution.HasFiniteResolution
import TauCeti.CategoryTheory.Exact.Resolution.ProjectiveResolution
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Global Homological Dimension of Abelian Categories

This module develops the global homological dimension of an arbitrary abelian category `C`,
unifying its projective and injective supremum descriptions, `Ext`-vanishing characterizations,
derived-functor vanishing and top-degree epimorphism theorems, categorical equivalence invariance,
semisimple and hereditary criteria, and the concrete bridge to `TauCeti.globalDimension` on module
categories `ModuleCat R`.

## Main definitions

- `PaperLib.CategoryTheory.HasGlobalHomologicalDimLT`: strict upper bound `< m` on the global
  homological dimension of an abelian category `C`.
- `PaperLib.CategoryTheory.HasGlobalHomologicalDimLE`: non-strict upper bound `≤ n` on the global
  homological dimension of an abelian category `C`.
- `PaperLib.CategoryTheory.globalHomologicalDim`: `WithBot ℕ∞`-valued global homological dimension
  of an abelian category `C`.
- `PaperLib.CategoryTheory.IsHomologicallyHereditary`: predicate asserting that an abelian category
  has global homological dimension at most `1`.

## Main results

- `PaperLib.CategoryTheory.hasGlobalHomologicalDimLT_iff_forall_hasInjectiveDimensionLT`,
  `PaperLib.CategoryTheory.hasGlobalHomologicalDimLE_iff_forall_hasInjectiveDimensionLE`,
  `PaperLib.CategoryTheory.hasGlobalHomologicalDimLT_iff_subsingleton_ext`,
  `PaperLib.CategoryTheory.globalHomologicalDim_eq_iSup_injectiveDimension`:
  unconditional projective–injective balance via derived-category `Ext`.
- `PaperLib.CategoryTheory.globalHomologicalDim_eq_bot_iff`,
  `PaperLib.CategoryTheory.globalHomologicalDim_le_natCast_iff`,
  `PaperLib.CategoryTheory.globalHomologicalDim_lt_natCast_iff`,
  `PaperLib.CategoryTheory.globalHomologicalDim_eq_natCast_iff`,
  `PaperLib.CategoryTheory.globalHomologicalDim_eq_top_iff`:
  Galois characterizations of `globalHomologicalDim` in `WithBot ℕ∞`.
- Single-degree `Ext` detection under enough injectives or enough projectives
  (`hasGlobalHomologicalDimLT_iff_subsingleton_ext_single_of_enoughInjectives`,
  `hasGlobalHomologicalDimLT_iff_subsingleton_ext_single_of_enoughProjectives` in
  `PaperLib.CategoryTheory`).
- `PaperLib.CategoryTheory.Functor.isZero_rightDerived_obj_of_hasInjectiveDimensionLE`,
  `PaperLib.CategoryTheory.Functor.isZero_rightDerived_obj_of_hasGlobalHomologicalDimLE`,
  `PaperLib.CategoryTheory.Functor.isZero_leftDerived_obj_of_hasProjectiveDimensionLE`,
  `PaperLib.CategoryTheory.Functor.isZero_leftDerived_obj_of_hasGlobalHomologicalDimLE`,
  `PaperLib.CategoryTheory.Functor.epi_rightDerived_map_g_of_hasInjectiveDimensionLE`,
  `PaperLib.CategoryTheory.Functor.epi_rightDerived_map_g_of_hasGlobalHomologicalDimLE`,
  `PaperLib.CategoryTheory.Functor.epi_map_g_of_hasGlobalHomologicalDimLE_zero`:
  derived-functor vanishing above the homological bound and top-degree right-exactness of `RⁿF`.
- `PaperLib.CategoryTheory.Equivalence.hasGlobalHomologicalDimLT_iff`,
  `PaperLib.CategoryTheory.Equivalence.hasGlobalHomologicalDimLE_iff`,
  `PaperLib.CategoryTheory.Equivalence.isHomologicallyHereditary_iff`,
  `PaperLib.CategoryTheory.Equivalence.globalHomologicalDim_eq`:
  invariance of global homological dimension under equivalences of abelian categories.
- `PaperLib.CategoryTheory.hasGlobalHomologicalDimLE_zero_tfae`,
  `PaperLib.CategoryTheory.isHomologicallyHereditary_iff_projective_of_mono`,
  `PaperLib.CategoryTheory.injective_of_epi_of_hasInjectiveDimensionLE_one`,
  `PaperLib.CategoryTheory.isHomologicallyHereditary_iff_injective_of_epi`:
  semisimple (`≤ 0`) splitting characterization and dual hereditary (`≤ 1`) criteria.
- `PaperLib.ModuleCat.globalHomologicalDim_eq_globalDimension`,
  `PaperLib.ModuleCat.globalHomologicalDim_rat`, `PaperLib.ModuleCat.globalHomologicalDim_int`,
  `PaperLib.ModuleCat.globalHomologicalDim_zmod_four`:
  agreement with `TauCeti.globalDimension` and concrete witnesses on `ℚ`, `ℤ`, and `ZMod 4`.

## References

- [M. Auslander, *On the Dimension of Modules and Algebras (III): Global Dimension*,
  Nagoya Math. J. 9 (1955), 67–77, doi:10.1017/s0027763000023291]
- [A. Grothendieck, *Sur quelques points d'algèbre homologique, I*,
  Tôhoku Math. J. 9 (1957), 119–221]
- [N. Popescu, *Abelian Categories with Applications to Rings and Modules*,
  Academic Press, 1973]
- [C. A. Weibel, *An Introduction to Homological Algebra*,
  Cambridge University Press, 1994, doi:10.1017/cbo9781139644136]
-/

public section

universe w v v' u u'

namespace PaperLib

namespace CategoryTheory

open _root_.CategoryTheory
open _root_.CategoryTheory.Abelian _root_.CategoryTheory.Limits

section CoreDefs

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- An abelian category `C` has global homological dimension strictly less than `m` if every
object `X : C` satisfies `HasProjectiveDimensionLT X m`. -/
@[expose] def HasGlobalHomologicalDimLT (m : ℕ) : Prop :=
  ∀ X : C, HasProjectiveDimensionLT X m

/-- Unfolding equation for `HasGlobalHomologicalDimLT`. -/
theorem hasGlobalHomologicalDimLT_def (m : ℕ) :
    HasGlobalHomologicalDimLT C m = ∀ X : C, HasProjectiveDimensionLT X m :=
  rfl

variable {C} in
@[grind =]
theorem hasGlobalHomologicalDimLT_iff {m : ℕ} :
    HasGlobalHomologicalDimLT C m ↔ ∀ X : C, HasProjectiveDimensionLT X m :=
  Iff.rfl

/-- An abelian category `C` has global homological dimension at most `n` if every object has
projective dimension strictly less than `n + 1`. -/
abbrev HasGlobalHomologicalDimLE (n : ℕ) : Prop :=
  HasGlobalHomologicalDimLT C (n + 1)

/-- The global homological dimension of an abelian category `C`, valued in `WithBot ℕ∞`, defined
as the supremum of `projectiveDimension X` over all objects `X : C`. It takes the value `⊥` if and
only if every object of `C` is zero. -/
@[expose] noncomputable def globalHomologicalDim : WithBot ℕ∞ :=
  ⨆ X : C, projectiveDimension X

/-- Unfolding equation for `globalHomologicalDim`. -/
theorem globalHomologicalDim_def :
    globalHomologicalDim C = ⨆ X : C, projectiveDimension X :=
  rfl

/-- An abelian category `C` is homologically hereditary if its global homological dimension is at
most `1`, i.e., every object has projective (and equivalently injective) dimension at most `1`. -/
@[expose] def IsHomologicallyHereditary : Prop :=
  HasGlobalHomologicalDimLE C 1

/-- Unfolding equation for `IsHomologicallyHereditary`. -/
theorem isHomologicallyHereditary_def :
    IsHomologicallyHereditary C = HasGlobalHomologicalDimLE C 1 :=
  rfl

variable {C} in
@[simp, grind =]
theorem isHomologicallyHereditary_iff :
    IsHomologicallyHereditary C ↔ HasGlobalHomologicalDimLE C 1 :=
  Iff.rfl

end CoreDefs

section BalanceAndGalois

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- `HasGlobalHomologicalDimLT C m` holds if and only if `Abelian.Ext.{w} X Y i` is a subsingleton
for all `i ≥ m` and all objects `X, Y : C`. -/
theorem hasGlobalHomologicalDimLT_iff_subsingleton_ext [HasExt.{w} C] {m : ℕ} :
    HasGlobalHomologicalDimLT C m ↔
      ∀ (i : ℕ), m ≤ i → ∀ (X Y : C), Subsingleton (Abelian.Ext.{w} X Y i) := by
  rw [hasGlobalHomologicalDimLT_iff]
  refine ⟨fun h i hi X Y ↦ @HasProjectiveDimensionLT.subsingleton _ _ _ _ X m (h X) i hi Y,
    fun h X ↦ HasProjectiveDimensionLT.mk fun i hi Y e ↦ (h i hi X Y).elim e 0⟩

/-- Unconditional projective–injective balance for strict global dimension bounds: every object of
`C` has projective dimension `< m` if and only if every object of `C` has injective dimension
`< m`. -/
theorem hasGlobalHomologicalDimLT_iff_forall_hasInjectiveDimensionLT {m : ℕ} :
    HasGlobalHomologicalDimLT C m ↔ ∀ Y : C, HasInjectiveDimensionLT Y m := by
  let := HasExt.standard C
  rw [hasGlobalHomologicalDimLT_iff_subsingleton_ext]
  refine ⟨fun h Y ↦ HasInjectiveDimensionLT.mk fun i hi X e ↦ (h i hi X Y).elim e 0,
    fun h i hi X Y ↦ @HasInjectiveDimensionLT.subsingleton _ _ _ _ Y m (h Y) i hi X⟩

/-- Unconditional projective–injective balance for non-strict global dimension bounds: every object
of `C` has projective dimension `≤ n` if and only if every object of `C` has injective dimension
`≤ n`. -/
theorem hasGlobalHomologicalDimLE_iff_forall_hasInjectiveDimensionLE {n : ℕ} :
    HasGlobalHomologicalDimLE C n ↔ ∀ Y : C, HasInjectiveDimensionLE Y n :=
  hasGlobalHomologicalDimLT_iff_forall_hasInjectiveDimensionLT

/-- Monotonicity of `HasGlobalHomologicalDimLT` in the degree bound. -/
theorem HasGlobalHomologicalDimLT.mono {m₁ m₂ : ℕ} (h : HasGlobalHomologicalDimLT C m₁)
    (hm : m₁ ≤ m₂) : HasGlobalHomologicalDimLT C m₂ :=
  fun X ↦ @hasProjectiveDimensionLT_of_ge _ _ _ X m₁ m₂ hm (h X)

/-- Monotonicity of `HasGlobalHomologicalDimLE` in the degree bound. -/
theorem HasGlobalHomologicalDimLE.mono {n₁ n₂ : ℕ} (h : HasGlobalHomologicalDimLE C n₁)
    (hn : n₁ ≤ n₂) : HasGlobalHomologicalDimLE C n₂ :=
  HasGlobalHomologicalDimLT.mono h (Nat.add_le_add_right hn 1)

/-- `HasGlobalHomologicalDimLT C 0` holds if and only if every object of `C` is a zero object. -/
theorem hasGlobalHomologicalDimLT_zero_iff_forall_isZero :
    HasGlobalHomologicalDimLT C 0 ↔ ∀ X : C, IsZero X :=
  forall_congr' fun X ↦ hasProjectiveDimensionLT_zero_iff_isZero X

/-- The projective dimension of any object `X : C` is bounded above by `globalHomologicalDim C`. -/
theorem projectiveDimension_le_globalHomologicalDim (X : C) :
    projectiveDimension X ≤ globalHomologicalDim C :=
  le_iSup (fun X : C ↦ projectiveDimension X) X

/-- `globalHomologicalDim C ≤ d` if and only if every object `X : C` has projective dimension at
most `d`. -/
theorem globalHomologicalDim_le_iff_forall_projectiveDimension_le {d : WithBot ℕ∞} :
    globalHomologicalDim C ≤ d ↔ ∀ X : C, projectiveDimension X ≤ d :=
  iSup_le_iff

/-- `globalHomologicalDim C = ⊥` if and only if every object of `C` is a zero object. -/
theorem globalHomologicalDim_eq_bot_iff :
    globalHomologicalDim C = ⊥ ↔ ∀ X : C, IsZero X := by
  simp only [globalHomologicalDim_def, iSup_eq_bot, projectiveDimension_eq_bot_iff]

/-- Galois connection between `globalHomologicalDim C ≤ n` and `HasGlobalHomologicalDimLE C n`. -/
theorem globalHomologicalDim_le_natCast_iff {n : ℕ} :
    globalHomologicalDim C ≤ n ↔ HasGlobalHomologicalDimLE C n := by
  simp only [globalHomologicalDim_le_iff_forall_projectiveDimension_le,
    projectiveDimension_le_iff, hasGlobalHomologicalDimLT_iff]

/-- Strict Galois characterization: `globalHomologicalDim C < n` if and only if
`HasGlobalHomologicalDimLT C n`. -/
theorem globalHomologicalDim_lt_natCast_iff {n : ℕ} :
    globalHomologicalDim C < n ↔ HasGlobalHomologicalDimLT C n := by
  rcases n with _ | n
  · rw [Nat.cast_zero, WithBot.lt_zero_iff_eq_bot, globalHomologicalDim_eq_bot_iff,
      hasGlobalHomologicalDimLT_zero_iff_forall_isZero]
  · rw [Nat.cast_add_one, ENat.WithBot.lt_add_one_iff, globalHomologicalDim_le_natCast_iff]

/-- Unconditional balance of `WithBot ℕ∞`-valued global homological dimension: the supremum of
projective dimensions over `C` equals the supremum of injective dimensions over `C`. -/
theorem globalHomologicalDim_eq_iSup_injectiveDimension :
    globalHomologicalDim C = ⨆ Y : C, injectiveDimension Y := by
  refine le_antisymm ?_ ?_
  · induction h : (⨆ Y : C, injectiveDimension Y) using WithBot.recBotCoe with
    | bot =>
      rw [iSup_eq_bot] at h
      exact (globalHomologicalDim_eq_bot_iff.mpr fun X ↦
        (injectiveDimension_eq_bot_iff X).mp (h X)).le
    | coe d =>
      induction d with
      | top => exact le_top
      | coe n =>
        change globalHomologicalDim C ≤ (n : WithBot ℕ∞)
        rw [globalHomologicalDim_le_natCast_iff,
          hasGlobalHomologicalDimLE_iff_forall_hasInjectiveDimensionLE]
        intro Y
        have hY : injectiveDimension Y ≤ (n : WithBot ℕ∞) :=
          (le_iSup injectiveDimension Y).trans h.le
        exact (injectiveDimension_le_iff Y n).mp hY
  · refine iSup_le fun Y ↦ ?_
    induction h : globalHomologicalDim C using WithBot.recBotCoe with
    | bot =>
      exact ((injectiveDimension_eq_bot_iff Y).mpr (globalHomologicalDim_eq_bot_iff.mp h Y)).le
    | coe d =>
      induction d with
      | top => exact le_top
      | coe n =>
        have hle : globalHomologicalDim C ≤ (n : WithBot ℕ∞) := h.le
        exact (injectiveDimension_le_iff Y n).mpr
          ((hasGlobalHomologicalDimLE_iff_forall_hasInjectiveDimensionLE.mp
            (globalHomologicalDim_le_natCast_iff.mp hle)) Y)

/-- The injective dimension of any object `Y : C` is bounded above by `globalHomologicalDim C`. -/
theorem injectiveDimension_le_globalHomologicalDim (Y : C) :
    injectiveDimension Y ≤ globalHomologicalDim C := by
  rw [globalHomologicalDim_eq_iSup_injectiveDimension]
  exact le_iSup (fun Y : C ↦ injectiveDimension Y) Y

/-- `globalHomologicalDim C ≤ d` if and only if every object `Y : C` has injective dimension at
most `d`. -/
theorem globalHomologicalDim_le_iff_forall_injectiveDimension_le {d : WithBot ℕ∞} :
    globalHomologicalDim C ≤ d ↔ ∀ Y : C, injectiveDimension Y ≤ d := by
  rw [globalHomologicalDim_eq_iSup_injectiveDimension, iSup_le_iff]

/-- Exact finite value characterization: `globalHomologicalDim C = n` if and only if
`HasGlobalHomologicalDimLE C n` holds and `HasGlobalHomologicalDimLT C n` fails. -/
theorem globalHomologicalDim_eq_natCast_iff {n : ℕ} :
    globalHomologicalDim C = n ↔
      HasGlobalHomologicalDimLE C n ∧ ¬ HasGlobalHomologicalDimLT C n := by
  rw [le_antisymm_iff, globalHomologicalDim_le_natCast_iff, ← not_lt,
    globalHomologicalDim_lt_natCast_iff]

/-- Infinite global homological dimension characterization: `globalHomologicalDim C = ⊤` if and
only if `HasGlobalHomologicalDimLE C n` fails for every `n : ℕ`. -/
theorem globalHomologicalDim_eq_top_iff :
    globalHomologicalDim C = ⊤ ↔ ∀ n : ℕ, ¬ HasGlobalHomologicalDimLE C n := by
  refine ⟨fun h n hn ↦ ?_, fun h ↦ ?_⟩
  · rw [← globalHomologicalDim_le_natCast_iff, h, top_le_iff] at hn
    exact ENat.natCast_ne_top n (WithBot.coe_eq_coe.mp hn)
  · induction hd : globalHomologicalDim C using WithBot.recBotCoe with
    | bot => exact absurd (globalHomologicalDim_le_natCast_iff.mp (hd ▸ bot_le)) (h 0)
    | coe d =>
      induction d with
      | top => rfl
      | coe n => exact absurd (globalHomologicalDim_le_natCast_iff.mp hd.le) (h n)

/-- Single-degree `Ext` detection under enough injectives: `HasGlobalHomologicalDimLT C m` holds if
and only if `Abelian.Ext.{w} X Y m` is a subsingleton for all `X, Y : C`. -/
theorem hasGlobalHomologicalDimLT_iff_subsingleton_ext_single_of_enoughInjectives
    [HasExt.{w} C] [EnoughInjectives C] (m : ℕ) :
    HasGlobalHomologicalDimLT C m ↔ ∀ X Y : C, Subsingleton (Abelian.Ext.{w} X Y m) := by
  rw [hasGlobalHomologicalDimLT_iff]
  exact ⟨fun h X Y ↦ @HasProjectiveDimensionLT.subsingleton _ _ _ _ X m (h X) m le_rfl Y,
    fun h X ↦ hasProjectiveDimensionLT_of_enoughInjectives X m (h X)⟩

/-- Single-degree `Ext` detection under enough projectives: `HasGlobalHomologicalDimLT C m` holds if
and only if `Abelian.Ext.{w} X Y m` is a subsingleton for all `X, Y : C`. -/
theorem hasGlobalHomologicalDimLT_iff_subsingleton_ext_single_of_enoughProjectives
    [HasExt.{w} C] [EnoughProjectives C] (m : ℕ) :
    HasGlobalHomologicalDimLT C m ↔ ∀ X Y : C, Subsingleton (Abelian.Ext.{w} X Y m) := by
  rw [hasGlobalHomologicalDimLT_iff_forall_hasInjectiveDimensionLT]
  exact ⟨fun h X Y ↦ @HasInjectiveDimensionLT.subsingleton _ _ _ _ Y m (h Y) m le_rfl X,
    fun h Y ↦ hasInjectiveDimensionLT_of_enoughProjectives Y m fun X ↦ h X Y⟩

end BalanceAndGalois

section DerivedFunctors

namespace Functor

private lemma cancel_mid_iso {D : Type*} [Category* D] {A B C' D' E : D}
    (a : A ⟶ B) (b : B ⟶ D') (i : C' ≅ D') (c : D' ⟶ E) :
    (a ≫ b ≫ i.inv) ≫ (i.hom ≫ c) = a ≫ (b ≫ c) := by
  rw [Category.assoc, Category.assoc, ← Category.assoc i.inv, i.inv_hom_id, Category.id_comp]

private lemma ι₀_eq_ι_f_zero {C : Type*} [Category* C] [Abelian C]
    {Z : C} (I : InjectiveResolution Z) :
    I.ι₀ = (I.ι.f 0 : Z ⟶ I.cocomplex.X 0) :=
  ((CochainComplex.fromSingle₀Equiv_apply_coe I.cocomplex Z I.ι).symm ▸
    congrArg Subtype.val I.fromSingle₀Equiv_ι).symm

private lemma ι₀_desc_commutes {C : Type*} [Category* C] [Abelian C]
    {X Y : C} (f : X ⟶ Y) (I : InjectiveResolution X) (J : InjectiveResolution Y) :
    I.ι₀ ≫ (InjectiveResolution.desc f J I).f 0 = f ≫ J.ι₀ := by
  rw [ι₀_eq_ι_f_zero, ι₀_eq_ι_f_zero]
  exact InjectiveResolution.desc_commutes_zero f J I

section RightDerived

variable {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
  {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive]

/-- If `X : C` has injective dimension at most `n` in an abelian category with enough injectives,
then `(F.rightDerived k).obj X` is zero for every additive functor `F : C ⥤ D` and every `k > n`. -/
theorem isZero_rightDerived_obj_of_hasInjectiveDimensionLE (X : C) (n k : ℕ)
    [hX : HasInjectiveDimensionLE X n] (hnk : n < k) :
    IsZero ((F.rightDerived k).obj X) := by
  induction n generalizing X k with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnk)
    have : Injective X := (injective_iff_hasInjectiveDimensionLE_zero X).mpr hX
    exact F.isZero_rightDerived_obj_injective_succ m X
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ k)
    let S := TauCeti.injectiveCokernelSequence X
    have hS : S.ShortExact := TauCeti.injectiveCokernelSequence_shortExact X
    have hI : Injective S.X₂ := Injective.injective_under X
    have hQ : HasInjectiveDimensionLE S.X₃ n :=
      (hS.hasInjectiveDimensionLT_X₃_iff n hI).mpr hX
    have hZ : IsZero ((F.rightDerived (m + 1)).obj S.X₃) :=
      @ih S.X₃ (m + 1) hQ (by omega)
    rw [show 2 + m = m + 2 by omega]
    exact hZ.of_iso (F.rightDerivedObjX₁IsoOfShortExact hS m)

/-- In an abelian category `C` with enough injectives and `HasGlobalHomologicalDimLE C n`, every
right derived functor `F.rightDerived k` of an additive functor `F : C ⥤ D` vanishes in degrees
`k > n`. -/
theorem isZero_rightDerived_obj_of_hasGlobalHomologicalDimLE {n : ℕ}
    (hC : HasGlobalHomologicalDimLE C n) {k : ℕ} (hnk : n < k) (X : C) :
    IsZero ((F.rightDerived k).obj X) := by
  have : HasInjectiveDimensionLE X n :=
    hasGlobalHomologicalDimLE_iff_forall_hasInjectiveDimensionLE.mp hC X
  exact isZero_rightDerived_obj_of_hasInjectiveDimensionLE F X n k hnk

private noncomputable def shortExactShiftIso {S : ShortComplex C} (hS : S.ShortExact)
    [Injective S.X₂] (n : ℕ) :
    (F.rightDerived (n + 2)).obj S.X₁ ≅ (F.rightDerived (n + 1)).obj S.X₃ :=
  let R := injectiveResolution S.X₃
  (R.ofShortExact hS).isoRightDerivedObj F (n + 2) ≪≫
    HomologicalComplex.homologyIsoSc' _ (n + 1) (n + 2) (n + 3) (by simp) (by simp) ≪≫
    (HomologicalComplex.homologyIsoSc' ((F.mapHomologicalComplex _).obj R.cocomplex) n (n + 1)
      (n + 2) (by simp) (by simp)).symm ≪≫
    (R.isoRightDerivedObj F (n + 1)).symm

private lemma shortExactShiftIso_naturality
    {S₁ S₂ : ShortComplex C} (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
    [Injective S₁.X₂] [Injective S₂.X₂] (φ : S₁ ⟶ S₂) (n : ℕ) :
    (F.rightDerived (n + 2)).map φ.τ₁ ≫ (shortExactShiftIso F hS₂ n).hom =
      (shortExactShiftIso F hS₁ n).hom ≫ (F.rightDerived (n + 1)).map φ.τ₃ := by
  let R₁ := injectiveResolution S₁.X₃
  let R₂ := injectiveResolution S₂.X₃
  let ψ := InjectiveResolution.desc φ.τ₃ R₂ R₁
  let A₁ := R₁.ofShortExact hS₁
  let A₂ := R₂.ofShortExact hS₂
  let Ψ : A₁.cocomplex ⟶ A₂.cocomplex :=
    { f | 0 => φ.τ₂
        | k + 1 => ψ.f k
      comm' := by
        rintro (_ | i) (_ | _ | j) hij
        · simp at hij
        · change φ.τ₂ ≫ S₂.g ≫ R₂.ι₀ = (S₁.g ≫ R₁.ι₀) ≫ ψ.f 0
          rw [Category.assoc, ι₀_desc_commutes φ.τ₃ R₁ R₂, ← Category.assoc, φ.comm₂₃,
            Category.assoc]
        · simp at hij
        · simp at hij
        · simp at hij
        · obtain rfl : i = j := by simpa using hij
          exact ψ.comm i (i + 1) }
  have hΨ : A₁.ι ≫ Ψ = (CochainComplex.single₀ C).map φ.τ₁ ≫ A₂.ι := by
    refine HomologicalComplex.hom_ext _ _ fun k ↦ ?_
    rcases k with _ | k
    · simp only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero]
      have h1 : (A₁.ι.f 0 : S₁.X₁ ⟶ S₁.X₂) = S₁.f := by
        rw [← ι₀_eq_ι_f_zero, R₁.ofShortExact_ι₀ hS₁]
      have h2 : (A₂.ι.f 0 : S₂.X₁ ⟶ S₂.X₂) = S₂.f := by
        rw [← ι₀_eq_ι_f_zero, R₂.ofShortExact_ι₀ hS₂]
      exact ((h1 =≫ φ.τ₂).trans φ.comm₁₂.symm).trans (φ.τ₁ ≫= h2.symm)
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp)).eq_of_src _ _
  let K₁ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj A₁.cocomplex
  let K₂ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj A₂.cocomplex
  let L₁ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj R₁.cocomplex
  let L₂ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj R₂.cocomplex
  let iA₁ : (F.rightDerived (n + 2)).obj S₁.X₁ ≅ K₁.homology (n + 2) :=
    A₁.isoRightDerivedObj F (n + 2)
  let iA₂ : (F.rightDerived (n + 2)).obj S₂.X₁ ≅ K₂.homology (n + 2) :=
    A₂.isoRightDerivedObj F (n + 2)
  let iR₁ : (F.rightDerived (n + 1)).obj S₁.X₃ ≅ L₁.homology (n + 1) :=
    R₁.isoRightDerivedObj F (n + 1)
  let iR₂ : (F.rightDerived (n + 1)).obj S₂.X₃ ≅ L₂.homology (n + 1) :=
    R₂.isoRightDerivedObj F (n + 1)
  let sA₁ : K₁.homology (n + 2) ≅ (L₁.sc' n (n + 1) (n + 2)).homology :=
    K₁.homologyIsoSc' (n + 1) (n + 2) (n + 3) (by simp) (by simp)
  let sA₂ : K₂.homology (n + 2) ≅ (L₂.sc' n (n + 1) (n + 2)).homology :=
    K₂.homologyIsoSc' (n + 1) (n + 2) (n + 3) (by simp) (by simp)
  let sR₁ := L₁.homologyIsoSc' n (n + 1) (n + 2) (by simp) (by simp)
  let sR₂ := L₂.homologyIsoSc' n (n + 1) (n + 2) (by simp) (by simp)
  let mΨ : K₁.homology (n + 2) ⟶ K₂.homology (n + 2) :=
    HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map Ψ) (n + 2)
  let mψ : L₁.homology (n + 1) ⟶ L₂.homology (n + 1) :=
    HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) (n + 1)
  let msc : (L₁.sc' n (n + 1) (n + 2)).homology ⟶ (L₂.sc' n (n + 1) (n + 2)).homology :=
    ShortComplex.homologyMap
      ((HomologicalComplex.shortComplexFunctor' D (ComplexShape.up ℕ) n (n + 1) (n + 2)).map
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ))
  have hm₁ : (F.rightDerived (n + 2)).map φ.τ₁ = iA₁.hom ≫ mΨ ≫ iA₂.inv :=
    F.rightDerived_map_eq (n + 2) φ.τ₁ Ψ hΨ
  have hm₃ : (F.rightDerived (n + 1)).map φ.τ₃ = iR₁.hom ≫ (mψ ≫ iR₂.inv) :=
    F.rightDerived_map_eq (n + 1) φ.τ₃ ψ (InjectiveResolution.desc_commutes φ.τ₃ R₂ R₁)
  have hd₁ : (shortExactShiftIso F hS₁ n).hom =
      iA₁.hom ≫ (sA₁.hom ≫ sR₁.inv) ≫ iR₁.inv := by
    change (iA₁ ≪≫ sA₁ ≪≫ sR₁.symm ≪≫ iR₁.symm).hom = _
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  have hd₂ : (shortExactShiftIso F hS₂ n).hom =
      iA₂.hom ≫ (sA₂.hom ≫ sR₂.inv ≫ iR₂.inv) := rfl
  have hsc : mΨ ≫ sA₂.hom = sA₁.hom ≫ msc :=
    HomologicalComplex.homologyMap_comp_homologyIsoSc'_hom
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map Ψ) (n + 1) (n + 2) (n + 3)
        (by simp) (by simp)
  have hsc' : mψ ≫ sR₂.hom = sR₁.hom ≫ msc :=
    HomologicalComplex.homologyMap_comp_homologyIsoSc'_hom
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) n (n + 1) (n + 2) (by simp) (by simp)
  have hsc'_inv : msc ≫ sR₂.inv = sR₁.inv ≫ mψ := by
    rw [Iso.comp_inv_eq, Category.assoc, hsc', ← Category.assoc, sR₁.inv_hom_id, Category.id_comp]
  calc
    (F.rightDerived (n + 2)).map φ.τ₁ ≫ (shortExactShiftIso F hS₂ n).hom
      = (iA₁.hom ≫ mΨ ≫ iA₂.inv) ≫ (iA₂.hom ≫ (sA₂.hom ≫ sR₂.inv ≫ iR₂.inv)) := by
      rw [hm₁, hd₂]
    _ = iA₁.hom ≫ (mΨ ≫ (sA₂.hom ≫ sR₂.inv ≫ iR₂.inv)) :=
      cancel_mid_iso iA₁.hom mΨ iA₂ _
    _ = iA₁.hom ≫ ((sA₁.hom ≫ sR₁.inv) ≫ (mψ ≫ iR₂.inv)) := by
      congr 1
      rw [← Category.assoc mΨ, hsc, Category.assoc sA₁.hom, ← Category.assoc msc,
        hsc'_inv, Category.assoc, Category.assoc]
    _ = (iA₁.hom ≫ (sA₁.hom ≫ sR₁.inv) ≫ iR₁.inv) ≫ (iR₁.hom ≫ (mψ ≫ iR₂.inv)) :=
      (cancel_mid_iso iA₁.hom (sA₁.hom ≫ sR₁.inv) iR₁ (mψ ≫ iR₂.inv)).symm
    _ = (shortExactShiftIso F hS₁ n).hom ≫ (F.rightDerived (n + 1)).map φ.τ₃ := by
      rw [← hd₁, ← hm₃]

omit [EnoughInjectives C] F [F.Additive] in
private noncomputable abbrev addInjectiveSummandZero (J : C) [Injective J] {K Z : C}
    {v : J ⟶ K} {w : K ⟶ Z} {hvw : v ≫ w = 0}
    (σK : (ShortComplex.mk v w hvw).Splitting) (RZ : InjectiveResolution Z) :
    InjectiveResolution K :=
  let RKc : CochainComplex C ℕ :=
    { X | 0 => J ⊞ RZ.cocomplex.X 0
        | k + 1 => RZ.cocomplex.X (k + 1)
      d | 0, 1 => biprod.snd ≫ RZ.cocomplex.d 0 1
        | i + 1, j + 1 => RZ.cocomplex.d (i + 1) (j + 1)
        | _, _ => 0
      shape i j hij := by
        rcases j with (_ | _ | j) <;> rcases i with (_ | i) <;> simp_all
      d_comp_d' i j k hij hjk := by
        obtain rfl : i + 1 = j := hij
        obtain rfl : i + 1 + 1 = k := hjk
        cases i
        · change (biprod.snd ≫ RZ.cocomplex.d 0 1) ≫ RZ.cocomplex.d 1 2 = 0
          rw [Category.assoc, RZ.cocomplex.d_comp_d, comp_zero]
        · exact RZ.cocomplex.d_comp_d _ _ _ }
  have hRK_ι : (biprod.lift σK.r (w ≫ RZ.ι₀) : K ⟶ J ⊞ RZ.cocomplex.X 0) ≫
      (biprod.snd ≫ RZ.cocomplex.d 0 1) = 0 := by
    rw [biprod.lift_snd_assoc, Category.assoc, RZ.ι₀_comp_d, comp_zero]
  { cocomplex := RKc
    injective n := by
      cases n
      · exact inferInstanceAs (Injective (J ⊞ RZ.cocomplex.X 0))
      · exact RZ.injective _
    ι := (CochainComplex.fromSingle₀Equiv RKc K).symm ⟨biprod.lift σK.r (w ≫ RZ.ι₀), hRK_ι⟩
    quasiIso := ⟨fun n ↦ by
      rcases n with _ | _ | n
      · rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
        · have hmono_ι : Mono (biprod.lift σK.r (w ≫ RZ.ι₀)) := by
            refine Preadditive.mono_of_cancel_zero _ fun {W} g hg ↦ ?_
            have hg1 : g ≫ σK.r = 0 := by simpa using hg =≫ biprod.fst
            have hg2 : (g ≫ w) ≫ RZ.ι₀ = 0 := by
              simpa [Category.assoc] using hg =≫ biprod.snd
            have hg2' : g ≫ w = 0 := (cancel_mono RZ.ι₀).mp (hg2.trans zero_comp.symm)
            have hid := g ≫= σK.id
            dsimp at hid
            rw [Preadditive.comp_add, Category.comp_id, reassoc_of% hg1, zero_comp,
              reassoc_of% hg2', zero_comp, add_zero] at hid
            exact hid.symm
          have hexact_ι : (ShortComplex.mk (biprod.lift σK.r (w ≫ RZ.ι₀))
              (biprod.snd ≫ RZ.cocomplex.d 0 1) hRK_ι).Exact := by
            rw [ShortComplex.exact_iff_exact_up_to_refinements]
            intro W x hx
            have hx2 : (x ≫ biprod.snd) ≫ RZ.cocomplex.d 0 1 = 0 := by
              simpa [Category.assoc] using hx
            let z : W ⟶ Z := RZ.exact_ι₀.lift (x ≫ biprod.snd) hx2
            have hz : z ≫ RZ.ι₀ = x ≫ biprod.snd := RZ.exact_ι₀.lift_f _ hx2
            refine ⟨W, 𝟙 W, inferInstance, x ≫ biprod.fst ≫ v + z ≫ σK.s, ?_⟩
            rw [Category.id_comp]
            apply biprod.hom_ext
            · simp [Category.assoc, dsimp% σK.f_r, dsimp% σK.s_r]
            · have hsg : σK.s ≫ w = 𝟙 Z := σK.s_g
              simp [Preadditive.add_comp, Category.assoc, reassoc_of% hvw,
                reassoc_of% hsg, hz]
          refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2 ⟨hexact_ι, hmono_ι⟩
          exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by
              dsimp
              simp only [Category.id_comp]
              exact ((Category.comp_id _).trans
                (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero
                  (C := RKc) (biprod.lift σK.r (w ≫ RZ.ι₀)) hRK_ι)).symm)
            (by
              change 𝟙 (J ⊞ RZ.cocomplex.X 0) ≫ biprod.snd ≫ RZ.cocomplex.d 0 1 =
                (biprod.snd ≫ RZ.cocomplex.d 0 1) ≫ 𝟙 (RZ.cocomplex.X 1)
              rw [Category.id_comp, Category.comp_id])
        all_goals rfl
      · rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _),
          HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp)]
        exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
          ({ τ₁ := biprod.snd, τ₂ := 𝟙 _, τ₃ := 𝟙 _ } :
            ShortComplex.mk (biprod.snd ≫ RZ.cocomplex.d 0 1) (RZ.cocomplex.d 1 2)
              (by simp) ⟶
              ShortComplex.mk (RZ.cocomplex.d 0 1) (RZ.cocomplex.d 1 2) (by simp))).2
          (RZ.exact_succ 0)
      · rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _),
          HomologicalComplex.exactAt_iff' _ (n + 1) (n + 2) (n + 3) (by simp) (by simp)]
        exact RZ.exact_succ (n + 1)⟩ }

private theorem epi_rightDerived_one_map_g_of_hasInjectiveDimensionLE_one
    {S : ShortComplex C} (hS : S.ShortExact) [hX₁ : HasInjectiveDimensionLE S.X₁ 1] :
    Epi ((F.rightDerived 1).map S.g) := by
  let cX := TauCeti.injectiveCokernelSequence S.X₁
  have hcX : cX.ShortExact := TauCeti.injectiveCokernelSequence_shortExact S.X₁
  let cZ := TauCeti.injectiveCokernelSequence S.X₃
  have hcZ : cZ.ShortExact := TauCeti.injectiveCokernelSequence_shortExact S.X₃
  have hIcX : Injective cX.X₂ := Injective.injective_under S.X₁
  obtain ⟨M, j, q, hjq, ⟨σM⟩, K, b, c, hbc, v, w, hvw, hcM, hcK, _, hbq, _, hcw⟩ :=
    (TauCeti.ExactStructure.abelian C).exists_conflation_of_conflation_of_injective
      ((TauCeti.ExactStructure.abelian_conflation S).mpr hS)
      ((TauCeti.ExactStructure.abelian_conflation cX).mpr hcX)
      ((TauCeti.ExactStructure.abelian_conflation cZ).mpr hcZ)
      ((TauCeti.ExactStructure.abelian_isInjective_iff cX.X₂).mpr hIcX)
  rw [TauCeti.ExactStructure.abelian_conflation] at hcM hcK
  have hCX0 : HasInjectiveDimensionLE cX.X₃ 0 :=
    (hcX.hasInjectiveDimensionLT_X₃_iff 0 hIcX).mpr hX₁
  have : Injective cX.X₃ := (injective_iff_hasInjectiveDimensionLE_zero cX.X₃).mpr hCX0
  have : Injective cX.X₂ := hIcX
  have : Injective cZ.X₂ := Injective.injective_under S.X₃
  have : Injective M := Injective.of_iso σM.isoBinaryBiproduct.symm inferInstance
  let σK : (ShortComplex.mk v w hvw).Splitting :=
    ((TauCeti.ExactStructure.abelian C).splittingOfInjective
      ((TauCeti.ExactStructure.abelian_conflation _).mpr hcK)
      ((TauCeti.ExactStructure.abelian_isInjective_iff _).mpr inferInstance))
  let RZ := injectiveResolution cZ.X₃
  let RK := addInjectiveSummandZero cX.X₃ σK RZ
  let AK := RK.ofShortExact hcM
  let AZ := RZ.ofShortExact hcZ
  let Φ : AK.cocomplex ⟶ AZ.cocomplex :=
    { f | 0 => q
        | 1 => biprod.snd
        | k + 2 => 𝟙 (RZ.cocomplex.X (k + 1))
      comm' := by
        rintro (_ | _ | i) (_ | _ | _ | j) hij
        · simp at hij
        · have hRK0 : (RK.ι₀ : K ⟶ cX.X₃ ⊞ RZ.cocomplex.X 0) =
              biprod.lift (σK.r : K ⟶ cX.X₃) (w ≫ RZ.ι₀) := by
            rw [ι₀_eq_ι_f_zero]
            exact CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
          change q ≫ cZ.g ≫ RZ.ι₀ = (c ≫ (RK.ι₀ : K ⟶ cX.X₃ ⊞ RZ.cocomplex.X 0)) ≫ biprod.snd
          rw [hRK0, Category.assoc, biprod.lift_snd, reassoc_of% hcw]
        · simp at hij
        · simp at hij
        · simp at hij
        · simp at hij
        · change biprod.snd ≫ RZ.cocomplex.d 0 1 =
            (biprod.snd ≫ RZ.cocomplex.d 0 1) ≫ 𝟙 _
          rw [Category.comp_id]
        · simp at hij
        · simp at hij
        · simp at hij
        · simp at hij
        · obtain rfl : i = j := by simpa using hij
          change 𝟙 _ ≫ RZ.cocomplex.d (i + 1) (i + 2) =
            RZ.cocomplex.d (i + 1) (i + 2) ≫ 𝟙 _
          rw [Category.id_comp, Category.comp_id] }
  have hΦ : AK.ι ≫ Φ = (CochainComplex.single₀ C).map S.g ≫ AZ.ι := by
    refine HomologicalComplex.hom_ext _ _ fun k ↦ ?_
    rcases k with _ | k
    · simp only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero]
      have h1 : (AK.ι.f 0 : S.X₂ ⟶ M) = b := by
        rw [← ι₀_eq_ι_f_zero, RK.ofShortExact_ι₀ hcM]
      have h2 : (AZ.ι.f 0 : S.X₃ ⟶ cZ.X₂) = cZ.f := by
        rw [← ι₀_eq_ι_f_zero, RZ.ofShortExact_ι₀ hcZ]
      exact ((h1 =≫ q).trans hbq).trans (S.g ≫= h2.symm)
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp)).eq_of_src _ _
  rw [F.rightDerived_map_eq 1 S.g Φ hΦ]
  have hepi_hom : Epi (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map Φ) 1) := by
    let KA := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj AK.cocomplex
    let KZ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj AZ.cocomplex
    let φF : KA ⟶ KZ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).map Φ
    let inr1 : KZ.X 1 ⟶ KA.X 1 :=
      F.map (biprod.inr : RZ.cocomplex.X 0 ⟶ cX.X₃ ⊞ RZ.cocomplex.X 0)
    have hinr_z : KZ.iCycles 1 ≫ inr1 ≫ KA.d 1 2 = 0 := by
      have hd : inr1 ≫ KA.d 1 2 = KZ.d 1 2 := by
        change F.map (biprod.inr : RZ.cocomplex.X 0 ⟶ cX.X₃ ⊞ RZ.cocomplex.X 0) ≫
            F.map ((biprod.snd : cX.X₃ ⊞ RZ.cocomplex.X 0 ⟶ RZ.cocomplex.X 0) ≫
              RZ.cocomplex.d 0 1) =
          F.map (RZ.cocomplex.d 0 1)
        rw [← F.map_comp, biprod.inr_snd_assoc]
      exact (KZ.iCycles 1 ≫= hd).trans (KZ.iCycles_d 1 2)
    let s_cyc : KZ.cycles 1 ⟶ KA.cycles 1 :=
      KA.liftCycles (KZ.iCycles 1 ≫ inr1) 2 (by simp)
        (by rw [Category.assoc]; exact hinr_z)
    have hs_cyc : s_cyc ≫ HomologicalComplex.cyclesMap φF 1 = 𝟙 (KZ.cycles 1) := by
      rw [← cancel_mono (KZ.iCycles 1), Category.id_comp, Category.assoc,
        HomologicalComplex.cyclesMap_i, HomologicalComplex.liftCycles_i_assoc]
      have h1 : inr1 ≫ φF.f 1 = 𝟙 (KZ.X 1) := by
        change F.map (biprod.inr : RZ.cocomplex.X 0 ⟶ cX.X₃ ⊞ RZ.cocomplex.X 0) ≫
            F.map (biprod.snd : cX.X₃ ⊞ RZ.cocomplex.X 0 ⟶ RZ.cocomplex.X 0) =
          𝟙 (F.obj (RZ.cocomplex.X 0))
        rw [← F.map_comp, biprod.inr_snd, F.map_id]
      rw [Category.assoc, h1, Category.comp_id]
    have : IsSplitEpi (HomologicalComplex.cyclesMap φF 1) := IsSplitEpi.mk' ⟨s_cyc, hs_cyc⟩
    have hepi_comp : Epi (HomologicalComplex.cyclesMap φF 1 ≫ KZ.homologyπ 1) :=
      epi_comp _ _
    rw [← HomologicalComplex.homologyπ_naturality φF 1] at hepi_comp
    exact epi_of_epi (KA.homologyπ 1) _
  have : Epi ((F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
      HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 1).map Φ) := hepi_hom
  infer_instance

/-- Top-degree right-exactness of right derived functors: for any short exact sequence
`S : 0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` in an abelian category with enough injectives such that `S.X₁` has
injective dimension at most `n`, the induced morphism `(F.rightDerived n).map S.g` is an
epimorphism for every additive functor `F : C ⥤ D`. -/
theorem epi_rightDerived_map_g_of_hasInjectiveDimensionLE
    {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) [hX₁ : HasInjectiveDimensionLE S.X₁ n] :
    Epi ((F.rightDerived n).map S.g) := by
  induction n generalizing S with
  | zero =>
    have : Injective S.X₁ := (injective_iff_hasInjectiveDimensionLE_zero S.X₁).mpr hX₁
    let σ : S.Splitting :=
      (TauCeti.ExactStructure.abelian C).splittingOfInjective
        ((TauCeti.ExactStructure.abelian_conflation S).mpr hS)
        ((TauCeti.ExactStructure.abelian_isInjective_iff S.X₁).mpr inferInstance)
    have : IsSplitEpi ((F.rightDerived 0).map S.g) :=
      IsSplitEpi.mk' ⟨(F.rightDerived 0).map σ.s,
        by rw [← (F.rightDerived 0).map_comp, σ.s_g, (F.rightDerived 0).map_id]⟩
    infer_instance
  | succ n ih =>
    rcases n with _ | m
    · exact epi_rightDerived_one_map_g_of_hasInjectiveDimensionLE_one F hS
    · let cX := TauCeti.injectiveCokernelSequence S.X₁
      have hcX : cX.ShortExact := TauCeti.injectiveCokernelSequence_shortExact S.X₁
      let cZ := TauCeti.injectiveCokernelSequence S.X₃
      have hcZ : cZ.ShortExact := TauCeti.injectiveCokernelSequence_shortExact S.X₃
      have hIcX : Injective cX.X₂ := Injective.injective_under S.X₁
      have : Injective cX.X₂ := hIcX
      have : Injective cZ.X₂ := Injective.injective_under S.X₃
      obtain ⟨M, j, q, hjq, ⟨σM⟩, K, b, c, hbc, v, w, hvw, hcM, hcK, _, hbq, _, hcw⟩ :=
        (TauCeti.ExactStructure.abelian C).exists_conflation_of_conflation_of_injective
          ((TauCeti.ExactStructure.abelian_conflation S).mpr hS)
          ((TauCeti.ExactStructure.abelian_conflation cX).mpr hcX)
          ((TauCeti.ExactStructure.abelian_conflation cZ).mpr hcZ)
          ((TauCeti.ExactStructure.abelian_isInjective_iff cX.X₂).mpr hIcX)
      rw [TauCeti.ExactStructure.abelian_conflation] at hcM hcK
      have : Injective M := Injective.of_iso σM.isoBinaryBiproduct.symm inferInstance
      have hCX : HasInjectiveDimensionLE cX.X₃ (m + 1) :=
        (hcX.hasInjectiveDimensionLT_X₃_iff (m + 1) hIcX).mpr hX₁
      have hepi_w : Epi ((F.rightDerived (m + 1)).map w) :=
        @ih (ShortComplex.mk v w hvw) hcK hCX
      let φMZ : ShortComplex.mk b c hbc ⟶ cZ :=
        { τ₁ := S.g, τ₂ := q, τ₃ := w, comm₁₂ := hbq.symm, comm₂₃ := hcw.symm }
      have hnat := shortExactShiftIso_naturality F hcM hcZ φMZ m
      have hepi_comp : Epi ((shortExactShiftIso F hcM m).hom ≫
          (F.rightDerived (m + 1)).map φMZ.τ₃) := epi_comp _ _
      rw [← hnat] at hepi_comp
      exact (epi_comp_iff_of_isIso ((F.rightDerived (m + 2)).map S.g)
        (shortExactShiftIso F hcZ m).hom).mp hepi_comp

/-- In an abelian category `C` with enough injectives and `HasGlobalHomologicalDimLE C n`, the
top-degree right derived functor `F.rightDerived n` of any additive functor `F : C ⥤ D` sends the
epimorphism `S.g` of every short exact sequence `S` to an epimorphism. -/
theorem epi_rightDerived_map_g_of_hasGlobalHomologicalDimLE {n : ℕ}
    (hC : HasGlobalHomologicalDimLE C n) {S : ShortComplex C} (hS : S.ShortExact) :
    Epi ((F.rightDerived n).map S.g) := by
  have : HasInjectiveDimensionLE S.X₁ n :=
    hasGlobalHomologicalDimLE_iff_forall_hasInjectiveDimensionLE.mp hC S.X₁
  exact epi_rightDerived_map_g_of_hasInjectiveDimensionLE F hS n

end RightDerived

section LeftDerived

variable {C : Type*} [Category* C] [Abelian C] [EnoughProjectives C]
  {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive]

/-- If `X : C` has projective dimension at most `n` in an abelian category with enough projectives,
then `(F.leftDerived k).obj X` is zero for every additive functor `F : C ⥤ D` and every `k > n`. -/
theorem isZero_leftDerived_obj_of_hasProjectiveDimensionLE (X : C) (n k : ℕ)
    [hX : HasProjectiveDimensionLE X n] (hnk : n < k) :
    IsZero ((F.leftDerived k).obj X) := by
  obtain ⟨r, rfl⟩ :=
    (TauCeti.ExactStructure.exists_finiteResolution_isProjective_length_eq_iff
      (X := X) (n := n)).mpr hX
  let P := r.toProjectiveResolution (le_refl _)
  refine IsZero.of_iso ?_ (P.isoLeftDerivedObj F k)
  rw [HomologicalComplex.homologyFunctor_obj, ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff]
  exact ShortComplex.exact_of_isZero_X₂ _
    (F.map_isZero (r.isZero_toProjectiveResolution_X_of_length_lt (le_refl _) hnk))

/-- In an abelian category `C` with enough projectives and `HasGlobalHomologicalDimLE C n`, every
left derived functor `F.leftDerived k` of an additive functor `F : C ⥤ D` vanishes in degrees
`k > n`. -/
theorem isZero_leftDerived_obj_of_hasGlobalHomologicalDimLE {n : ℕ}
    (hC : HasGlobalHomologicalDimLE C n) {k : ℕ} (hnk : n < k) (X : C) :
    IsZero ((F.leftDerived k).obj X) := by
  have : HasProjectiveDimensionLE X n := hC X
  exact isZero_leftDerived_obj_of_hasProjectiveDimensionLE F X n k hnk

end LeftDerived

end Functor

end DerivedFunctors

section EquivalenceInvariance

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]

/-- An equivalence of abelian categories preserves and reflects `HasGlobalHomologicalDimLT`. -/
theorem Equivalence.hasGlobalHomologicalDimLT_iff (e : C ≌ D) (m : ℕ) :
    HasGlobalHomologicalDimLT C m ↔ HasGlobalHomologicalDimLT D m := by
  simp only [PaperLib.CategoryTheory.hasGlobalHomologicalDimLT_iff]
  refine ⟨fun h Y ↦ ?_, fun h X ↦ (e.hasProjectiveDimensionLT_functor_obj_iff X m).mp (h _)⟩
  have hY : HasProjectiveDimensionLT (e.functor.obj (e.inverse.obj Y)) m :=
    (e.hasProjectiveDimensionLT_functor_obj_iff (e.inverse.obj Y) m).mpr (h _)
  exact @hasProjectiveDimensionLT_of_iso _ _ _ _ _ (e.counitIso.app Y) m hY

/-- An equivalence of abelian categories preserves and reflects `HasGlobalHomologicalDimLE`. -/
theorem Equivalence.hasGlobalHomologicalDimLE_iff (e : C ≌ D) (n : ℕ) :
    HasGlobalHomologicalDimLE C n ↔ HasGlobalHomologicalDimLE D n :=
  Equivalence.hasGlobalHomologicalDimLT_iff e (n + 1)

/-- An equivalence of abelian categories preserves and reflects `IsHomologicallyHereditary`. -/
theorem Equivalence.isHomologicallyHereditary_iff (e : C ≌ D) :
    IsHomologicallyHereditary C ↔ IsHomologicallyHereditary D :=
  Equivalence.hasGlobalHomologicalDimLE_iff e 1

/-- An equivalence of abelian categories preserves `globalHomologicalDim`. -/
theorem Equivalence.globalHomologicalDim_eq (e : C ≌ D) :
    globalHomologicalDim C = globalHomologicalDim D := by
  refine le_antisymm (iSup_le fun X ↦ ?_) (iSup_le fun Y ↦ ?_)
  · rw [← e.projectiveDimension_functor_obj X]
    exact projectiveDimension_le_globalHomologicalDim (e.functor.obj X)
  · have hiso : projectiveDimension (e.functor.obj (e.inverse.obj Y)) = projectiveDimension Y :=
      projectiveDimension_eq_of_iso (e.counitIso.app Y)
    rw [← hiso, e.projectiveDimension_functor_obj (e.inverse.obj Y)]
    exact projectiveDimension_le_globalHomologicalDim (e.inverse.obj Y)

end EquivalenceInvariance

section SemisimpleAndHereditary

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Semisimple characterization of global homological dimension at most `0`: the following are
equivalent for an abelian category `C`:
1. `HasGlobalHomologicalDimLE C 0`;
2. every object of `C` is projective;
3. every object of `C` is injective;
4. every short exact sequence in `C` splits. -/
theorem hasGlobalHomologicalDimLE_zero_tfae :
    [HasGlobalHomologicalDimLE C 0,
     ∀ X : C, Projective X,
     ∀ Y : C, Injective Y,
     ∀ S : ShortComplex C, S.ShortExact → Nonempty S.Splitting].TFAE := by
  tfae_have 1 ↔ 2 :=
    hasGlobalHomologicalDimLT_iff.trans
      (forall_congr' fun X ↦ (projective_iff_hasProjectiveDimensionLE_zero X).symm)
  tfae_have 1 ↔ 3 :=
    hasGlobalHomologicalDimLE_iff_forall_hasInjectiveDimensionLE.trans
      (forall_congr' fun Y ↦ (injective_iff_hasInjectiveDimensionLE_zero Y).symm)
  tfae_have 3 → 4 := fun h S hS ↦ by
    have : Injective S.X₁ := h S.X₁
    have : Mono S.f := hS.mono_f
    exact ⟨ShortComplex.Splitting.ofExactOfRetraction S hS.exact
      (Injective.factorThru (𝟙 S.X₁) S.f) (Injective.comp_factorThru _ _) hS.epi_g⟩
  tfae_have 4 → 3 := fun h Y ↦ by
    rw [TauCeti.injective_iff_forall_isSplitMono]
    intro Z f _
    have hS : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f) }
    obtain ⟨σ⟩ := h _ hS
    exact σ.isSplitMono_f
  tfae_finish

/-- When `C` has global homological dimension at most `0`, every functor `F : C ⥤ D` (in
particular every additive or left-exact functor) sends the epimorphism `S.g` of any short exact
sequence `S` in `C` to an epimorphism, since `S` splits and functors preserve split epimorphisms. -/
theorem Functor.epi_map_g_of_hasGlobalHomologicalDimLE_zero {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) (hC : HasGlobalHomologicalDimLE C 0) {S : ShortComplex C} (hS : S.ShortExact) :
    Epi (F.map S.g) := by
  have hsplit : ∀ S : ShortComplex C, S.ShortExact → Nonempty S.Splitting :=
    ((hasGlobalHomologicalDimLE_zero_tfae (C := C)).out 1 4).mp hC
  obtain ⟨σ⟩ := hsplit S hS
  have : IsSplitEpi S.g := σ.isSplitEpi_g
  infer_instance

/-- In an abelian category `C` with enough projectives, `C` is homologically hereditary if and only
if every monomorphism into a projective object has projective source. -/
theorem isHomologicallyHereditary_iff_projective_of_mono [EnoughProjectives C] :
    IsHomologicallyHereditary C ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y) [Mono f] [Projective Y], Projective X := by
  rw [isHomologicallyHereditary_iff, HasGlobalHomologicalDimLE, hasGlobalHomologicalDimLT_iff]
  exact forall_hasProjectiveDimensionLE_one_iff_projective_of_mono C

/-- A quotient of an injective object along an epimorphism `f : X ⟶ Y` is injective whenever
`kernel f` has injective dimension at most `1`. -/
theorem injective_of_epi_of_hasInjectiveDimensionLE_one {X Y : C} (f : X ⟶ Y)
    [Epi f] [Injective X] [HasInjectiveDimensionLE (kernel f) 1] : Injective Y := by
  have hS : (ShortComplex.mk (kernel.ι f) f (kernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel f) }
  exact injective_iff_hasInjectiveDimensionLT_one.mpr
    (hS.hasInjectiveDimensionLT_X₃ 1 inferInstance inferInstance)

/-- Dual hereditary criterion: in an abelian category `C` with enough injectives, `C` is
homologically hereditary if and only if every epimorphism out of an injective object has injective
target. -/
theorem isHomologicallyHereditary_iff_injective_of_epi [EnoughInjectives C] :
    IsHomologicallyHereditary C ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y) [Epi f] [Injective X], Injective Y := by
  rw [isHomologicallyHereditary_iff, hasGlobalHomologicalDimLE_iff_forall_hasInjectiveDimensionLE]
  constructor
  · intro h X Y f _ _
    have : HasInjectiveDimensionLE (kernel f) 1 := h (kernel f)
    exact injective_of_epi_of_hasInjectiveDimensionLE_one f
  · intro h Y
    let S := TauCeti.injectiveCokernelSequence Y
    have hS : S.ShortExact := TauCeti.injectiveCokernelSequence_shortExact Y
    have hI₂ : Injective S.X₂ := Injective.injective_under Y
    have : Epi S.g := hS.epi_g
    have hI₃ : Injective S.X₃ := @h S.X₂ S.X₃ S.g this hI₂
    have h₂ : HasInjectiveDimensionLT S.X₂ 2 :=
      @hasInjectiveDimensionLT_of_ge _ _ _ S.X₂ 1 2 (by omega)
        (injective_iff_hasInjectiveDimensionLT_one.mp hI₂)
    exact hS.hasInjectiveDimensionLT_X₁ 1
      (injective_iff_hasInjectiveDimensionLT_one.mp hI₃) h₂

end SemisimpleAndHereditary

end CategoryTheory

namespace ModuleCat

open _root_.CategoryTheory PaperLib.CategoryTheory

section ModuleCatBridgeAndWitnesses

/-- For any ring `R`, the categorical global homological dimension of `ModuleCat.{v} R` coincides
with the ring-theoretic global dimension `TauCeti.globalDimension.{v} R`. -/
theorem globalHomologicalDim_eq_globalDimension (R : Type u) [Ring R] :
    globalHomologicalDim (_root_.ModuleCat.{v} R) = TauCeti.globalDimension.{v} R := by
  rw [globalHomologicalDim_def, TauCeti.globalDimension_def]

/-- Over the rational field `ℚ`, the category `ModuleCat.{0} ℚ` has global homological dimension
`0`. -/
theorem globalHomologicalDim_rat :
    globalHomologicalDim (_root_.ModuleCat.{0} ℚ) = 0 := by
  rw [globalHomologicalDim_eq_globalDimension]
  exact TauCeti.globalDimension_eq_zero_of_isSemisimpleRing ℚ

/-- `ModuleCat.{0} ℚ` has global homological dimension at most `0`. -/
theorem hasGlobalHomologicalDimLE_zero_rat :
    HasGlobalHomologicalDimLE (_root_.ModuleCat.{0} ℚ) 0 := by
  rw [← globalHomologicalDim_le_natCast_iff, globalHomologicalDim_rat, Nat.cast_zero]

/-- `ModuleCat.{0} ℚ` does not have global homological dimension strictly less than `0`, because
`ℚ` is nontrivial and not every `ℚ`-vector space is zero. -/
theorem not_hasGlobalHomologicalDimLT_zero_rat :
    ¬ HasGlobalHomologicalDimLT (_root_.ModuleCat.{0} ℚ) 0 := by
  rw [← globalHomologicalDim_lt_natCast_iff, globalHomologicalDim_rat, Nat.cast_zero]
  exact lt_irrefl 0

/-- Over the ring of integers `ℤ`, the category `ModuleCat.{0} ℤ` has global homological dimension
`1`. -/
theorem globalHomologicalDim_int :
    globalHomologicalDim (_root_.ModuleCat.{0} ℤ) = 1 := by
  rw [globalHomologicalDim_eq_globalDimension]
  exact TauCeti.globalDimension_eq_one_of_isPrincipalIdealRing Int.not_isField

/-- The category `ModuleCat.{0} ℤ` of abelian groups is homologically hereditary. -/
theorem isHomologicallyHereditary_int :
    IsHomologicallyHereditary (_root_.ModuleCat.{0} ℤ) := by
  rw [isHomologicallyHereditary_iff, ← globalHomologicalDim_le_natCast_iff,
    globalHomologicalDim_int, Nat.cast_one]

/-- The category `ModuleCat.{0} ℤ` of abelian groups does not have global homological dimension at
most `0`. -/
theorem not_hasGlobalHomologicalDimLE_zero_int :
    ¬ HasGlobalHomologicalDimLE (_root_.ModuleCat.{0} ℤ) 0 := by
  rw [← globalHomologicalDim_le_natCast_iff, globalHomologicalDim_int, Nat.cast_zero]
  decide

/-- Over the local Artinian ring `ZMod 4`, the category `ModuleCat.{0} (ZMod 4)` has infinite
global homological dimension (`⊤`). -/
theorem globalHomologicalDim_zmod_four :
    globalHomologicalDim (_root_.ModuleCat.{0} (ZMod 4)) = ⊤ := by
  rw [globalHomologicalDim_eq_globalDimension]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsLocalRing (ZMod 4) := inferInstanceAs (IsLocalRing (ZMod (2 ^ 2)))
  have hnotreg : ¬ IsRegularLocalRing (ZMod 4) := fun hreg ↦ by
    have : IsDomain (ZMod 4) := @TauCeti.IsRegularLocalRing.isDomain (ZMod 4) _ hreg
    exact absurd (show (2 : ZMod 4) * 2 = 0 by decide)
      (mul_ne_zero (by decide : (2 : ZMod 4) ≠ 0) (by decide : (2 : ZMod 4) ≠ 0))
  rwa [TauCeti.isRegularLocalRing_iff_globalDimension_lt_top (R := ZMod 4), lt_top_iff_ne_top,
    not_not] at hnotreg

/-- The category `ModuleCat.{0} (ZMod 4)` is not homologically hereditary. -/
theorem not_isHomologicallyHereditary_zmod_four :
    ¬ IsHomologicallyHereditary (_root_.ModuleCat.{0} (ZMod 4)) := by
  rw [isHomologicallyHereditary_iff]
  exact (globalHomologicalDim_eq_top_iff.mp globalHomologicalDim_zmod_four) 1

end ModuleCatBridgeAndWitnesses

end ModuleCat

end PaperLib
