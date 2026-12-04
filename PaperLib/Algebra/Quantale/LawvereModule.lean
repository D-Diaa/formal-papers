module

public import PaperLib.Algebra.Quantale.Basic
public import PaperLib.CategoryTheory.Enriched.Poset.Specializations
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Lawvere Quantale Modules and Lawvere-Enriched Categories

This module develops foundational theory for modules over the Lawvere quantale
`([0, ∞], ≥, +, 0)` and for Lawvere-enriched categories (generalized metric spaces), bridging
directly with `PaperLib.Algebra.Quantale.Basic` and
`PaperLib.CategoryTheory.Enriched.Poset.Specializations`.

## Main declarations

- **Lawvere quantale**: `Quantale.LawvereQuantale` (`OrderDual ℝ≥0∞`) and order/lattice conversion
  lemmas (`Quantale.LawvereQuantale.le_iff`, `Quantale.LawvereQuantale.ofDual_bot`,
  `Quantale.LawvereQuantale.ofDual_top`, `Quantale.LawvereQuantale.ofDual_sSup`,
  `Quantale.LawvereQuantale.ofDual_iSup`, `Quantale.LawvereQuantale.add_sInf`,
  `Quantale.LawvereQuantale.sInf_add`).
- **Lawvere modules**: `Quantale.LawvereModule`, derived continuity and monotonicity lemmas
  (`Quantale.LawvereModule.lAct_iInf`, `Quantale.LawvereModule.lAct_iSup`,
  `Quantale.LawvereModule.lAct_bot`, `Quantale.LawvereModule.lAct_top_scalar`,
  `Quantale.LawvereModule.lAct_mono_right`, `Quantale.LawvereModule.lAct_anti_left`), canonical
  instances on `Quantale.LawvereQuantale` and dependent products `∀ i, M i` (including free
  modules `X → LawvereQuantale`), homomorphisms `Quantale.LawvereModuleHom` with their pointwise
  `Quantale.LawvereModule` structure, and the bundled category `Quantale.LawvereModuleCat`.
- **Lawvere-enriched categories**: `Quantale.LawvereCat`, equivalence with poset-enriched
  categories over `CategoryTheory.PosetEnriched.ennrealLawvereSMC`
  (`Quantale.LawvereCat.toPCat`, `Quantale.LawvereCat.ofPCat`, `Quantale.LawvereCat.equivPCat`),
  `Quantale.LawvereCat.IsSkeletal`, `Quantale.LawvereCat.IsSymmetric`,
  `Quantale.LawvereCat.punit`, `Quantale.LawvereCat.op`, `Quantale.LawvereCat.self`,
  `Quantale.LawvereFunctor` and the `Category` instance on `Quantale.LawvereCat`,
  `Quantale.LawvereDistributor` with composition `Quantale.LawvereDistributor.comp`, weighted
  colimits `Quantale.IsWeightedColimit`, `Quantale.IsCocontinuous`, `Quantale.IsCocomplete`, and
  tensors `Quantale.IsTensor` (including `Quantale.isTensor_iff_isWeightedColimit`).
- **Module-to-category bridge**: `Quantale.LawvereModule.edist`,
  `Quantale.LawvereModule.toLawvereCat`, `Quantale.LawvereModule.toLawvereCat_isSkeletal`,
  `Quantale.LawvereModule.edist_lAct`, `Quantale.LawvereModule.isTensor_lAct`,
  `Quantale.LawvereModule.toLawvereCat_isCocomplete`,
  `Quantale.LawvereModuleHom.toLawvereFunctor`, and
  `Quantale.LawvereModuleHom.toLawvereFunctor_isCocontinuous`.
-/

@[expose] public section

universe u v w

namespace Quantale

open CategoryTheory OrderDual
open scoped ENNReal

/-! ### 1. The Lawvere quantale -/

/-- The **Lawvere quantale** `([0, ∞], ≥, +, 0)`, represented as `OrderDual ℝ≥0∞` so that `≤` is
reverse numerical order `≥`, `sSup` is numerical `sInf`, `⊥ = toDual ⊤`, and `⊤ = toDual 0`,
matching `CategoryTheory.PosetEnriched.ennrealLawvereSMC`. -/
abbrev LawvereQuantale : Type := OrderDual ℝ≥0∞

namespace LawvereQuantale

/-- Order comparison in `LawvereQuantale` reverses the usual order on `ℝ≥0∞`. -/
theorem le_iff {x y : LawvereQuantale} : x ≤ y ↔ ofDual y ≤ ofDual x := Iff.rfl

/-- The bottom element of `LawvereQuantale` corresponds to `∞ : ℝ≥0∞`. -/
theorem ofDual_bot : ofDual (⊥ : LawvereQuantale) = ⊤ := rfl

/-- The top element of `LawvereQuantale` corresponds to `0 : ℝ≥0∞`. -/
theorem ofDual_top : ofDual (⊤ : LawvereQuantale) = 0 := rfl

/-- `toDual ⊤` is the bottom element of `LawvereQuantale`. -/
theorem toDual_top : toDual (⊤ : ℝ≥0∞) = (⊥ : LawvereQuantale) := rfl

/-- `toDual 0` is the top element of `LawvereQuantale`. -/
theorem toDual_zero : toDual (0 : ℝ≥0∞) = (⊤ : LawvereQuantale) := rfl

/-- Suprema in `LawvereQuantale` correspond to infima in `ℝ≥0∞`. -/
theorem ofDual_sSup (s : Set LawvereQuantale) : ofDual (sSup s) = sInf (ofDual '' s) := by
  change sInf (toDual ⁻¹' s) = sInf (ofDual '' s); congr 1; ext x; simp

/-- Infima in `LawvereQuantale` correspond to suprema in `ℝ≥0∞`. -/
theorem ofDual_sInf (s : Set LawvereQuantale) : ofDual (sInf s) = sSup (ofDual '' s) := by
  change sSup (toDual ⁻¹' s) = sSup (ofDual '' s); congr 1; ext x; simp

/-- Indexed suprema in `LawvereQuantale` correspond to indexed infima in `ℝ≥0∞`. -/
theorem ofDual_iSup {ι : Sort*} (f : ι → LawvereQuantale) :
    ofDual (⨆ i, f i) = ⨅ i, ofDual (f i) := _root_.ofDual_iSup f

/-- Indexed infima in `LawvereQuantale` correspond to indexed suprema in `ℝ≥0∞`. -/
theorem ofDual_iInf {ι : Sort*} (f : ι → LawvereQuantale) :
    ofDual (⨅ i, f i) = ⨆ i, ofDual (f i) := _root_.ofDual_iInf f

/-- Addition in `ℝ≥0∞` distributes over arbitrary set infima on the right. -/
theorem add_sInf (a : ℝ≥0∞) (s : Set ℝ≥0∞) : a + sInf s = ⨅ b ∈ s, (a + b) := by
  rw [sInf_eq_iInf, ENNReal.add_iInf]; congr 1; ext b; rw [ENNReal.add_iInf]

/-- Addition in `ℝ≥0∞` distributes over arbitrary set infima on the left. -/
theorem sInf_add (s : Set ℝ≥0∞) (a : ℝ≥0∞) : sInf s + a = ⨅ b ∈ s, (b + a) := by
  simpa [add_comm] using add_sInf a s

/-- Tensor multiplication in `ennrealLawvereSMC` is given by addition in `ℝ≥0∞`. -/
theorem ofDual_tensor (x y : LawvereQuantale) :
    ofDual (CategoryTheory.PosetEnriched.ennrealLawvereSMC.tensor x y) = ofDual x + ofDual y := rfl

end LawvereQuantale

/-! ### 2. Lawvere modules and their category -/

/-- A **Lawvere quantale module** is a complete lattice `M` equipped with a left action
`lAct : ℝ≥0∞ → M → M` of `(ℝ≥0∞, +, 0)` preserving arbitrary suprema in both arguments
(sending `sInf` in `ℝ≥0∞` and `sSup` in `M` to `iSup` in `M`). -/
class LawvereModule (M : Type u) extends CompleteLattice M where
  /-- Left scalar action of the Lawvere quantale on `M`. -/
  lAct : ℝ≥0∞ → M → M
  /-- The monoidal unit `0` acts as the identity. -/
  lAct_zero : ∀ x : M, lAct 0 x = x
  /-- Associativity of the left action with respect to addition in `ℝ≥0∞`. -/
  lAct_add : ∀ (a b : ℝ≥0∞) (x : M), lAct (a + b) x = lAct a (lAct b x)
  /-- Continuity in the scalar argument: `sInf` in `ℝ≥0∞` maps to `iSup` in `M`. -/
  lAct_sInf : ∀ (s : Set ℝ≥0∞) (x : M), lAct (InfSet.sInf s) x = ⨆ a ∈ s, lAct a x
  /-- Continuity in the module argument: `sSup` in `M` is preserved by `lAct a`. -/
  lAct_sSup : ∀ (a : ℝ≥0∞) (S : Set M), lAct a (sSup S) = ⨆ x ∈ S, lAct a x

attribute [simp] LawvereModule.lAct_zero

namespace LawvereModule

variable {M : Type u} [LawvereModule M]

/-- Continuity in the scalar argument for arbitrary indexed infima `⨅ i, a i`. -/
theorem lAct_iInf {ι : Sort*} (a : ι → ℝ≥0∞) (x : M) :
    lAct (⨅ i, a i) x = ⨆ i, lAct (a i) x := by
  rw [← sInf_range, lAct_sInf, iSup_range]

/-- Continuity in the module argument for arbitrary indexed suprema `⨆ i, x i`. -/
theorem lAct_iSup {ι : Sort*} (a : ℝ≥0∞) (x : ι → M) :
    lAct a (⨆ i, x i) = ⨆ i, lAct a (x i) := by
  rw [← sSup_range, lAct_sSup, iSup_range]

/-- The action of any scalar fixes the bottom element `⊥`. -/
@[simp]
theorem lAct_bot (a : ℝ≥0∞) : lAct a (⊥ : M) = ⊥ := by
  rw [← sSup_empty, lAct_sSup]; simp

/-- Acting by the infinite scalar `⊤ : ℝ≥0∞` annihilates every element. -/
@[simp]
theorem lAct_top_scalar (x : M) : lAct (⊤ : ℝ≥0∞) x = ⊥ := by
  rw [← sInf_empty, lAct_sInf]; simp

/-- The action preserves binary joins in the module argument. -/
theorem lAct_sup (a : ℝ≥0∞) (x y : M) : lAct a (x ⊔ y) = lAct a x ⊔ lAct a y := by
  rw [← sSup_pair, lAct_sSup, iSup_pair]

/-- The action sends binary meets in `ℝ≥0∞` to binary joins in `M`. -/
theorem lAct_inf_scalar (a b : ℝ≥0∞) (x : M) : lAct (a ⊓ b) x = lAct a x ⊔ lAct b x := by
  rw [← sInf_pair, lAct_sInf, iSup_pair]

/-- The action is monotone in the module argument. -/
theorem lAct_mono_right (a : ℝ≥0∞) {x y : M} (h : x ≤ y) : lAct a x ≤ lAct a y :=
  sup_eq_right.mp (by rw [← lAct_sup, sup_eq_right.mpr h])

/-- The action is antitone in the scalar argument (`a ≤ b` in `ℝ≥0∞` implies `b ⋆ x ≤ a ⋆ x`). -/
theorem lAct_anti_left {a b : ℝ≥0∞} (h : a ≤ b) (x : M) : lAct b x ≤ lAct a x :=
  sup_eq_left.mp (by rw [← lAct_inf_scalar, inf_eq_left.mpr h])

/-- Acting by any nonnegative scalar lowers an element in the complete lattice order. -/
theorem lAct_le_self (a : ℝ≥0∞) (x : M) : lAct a x ≤ x :=
  (lAct_anti_left zero_le x).trans_eq (lAct_zero x)

/-- Commutativity of scalar actions, inherited from commutativity of addition in `ℝ≥0∞`. -/
theorem lAct_comm (a b : ℝ≥0∞) (x : M) : lAct a (lAct b x) = lAct b (lAct a x) := by
  rw [← lAct_add, add_comm, lAct_add]

end LawvereModule

/-- Canonical self-module structure on `LawvereQuantale`: `a ⋆ x = toDual (a + ofDual x)`. -/
noncomputable instance instLawvereModuleLawvereQuantale : LawvereModule LawvereQuantale where
  lAct a x := toDual (a + ofDual x)
  lAct_zero x := by simp
  lAct_add a b x := by
    change toDual (a + b + ofDual x) = toDual (a + (b + ofDual x)); rw [add_assoc]
  lAct_sInf s x := by
    apply OrderDual.ofDual.injective
    change sInf s + ofDual x = ofDual (⨆ a ∈ s, toDual (a + ofDual x))
    rw [LawvereQuantale.sInf_add, LawvereQuantale.ofDual_iSup]
    refine iInf_congr fun a ↦ ?_
    rw [LawvereQuantale.ofDual_iSup]; rfl
  lAct_sSup a S := by
    apply OrderDual.ofDual.injective
    change a + ofDual (sSup S) = ofDual (⨆ x ∈ S, toDual (a + ofDual x))
    rw [LawvereQuantale.ofDual_sSup, LawvereQuantale.add_sInf, LawvereQuantale.ofDual_iSup,
      iInf_image]
    refine iInf_congr fun x ↦ ?_
    rw [LawvereQuantale.ofDual_iSup]; rfl

/-- Evaluation of the left action on `LawvereQuantale`. -/
@[simp, grind =]
theorem LawvereQuantale.lAct_apply (a : ℝ≥0∞) (x : LawvereQuantale) :
    LawvereModule.lAct a x = toDual (a + ofDual x) := rfl

/-- Pointwise `LawvereModule` structure on dependent products `∀ i : ι, M i` (yielding biproducts
and free modules `X → LawvereQuantale`). -/
instance instLawvereModulePi {ι : Type v} {M : ι → Type u} [∀ i, LawvereModule (M i)] :
    LawvereModule (∀ i : ι, M i) where
  lAct a f i := LawvereModule.lAct a (f i)
  lAct_zero f := funext fun i ↦ LawvereModule.lAct_zero (f i)
  lAct_add a b f := funext fun i ↦ LawvereModule.lAct_add a b (f i)
  lAct_sInf s f := funext fun i ↦ by
    change LawvereModule.lAct (sInf s) (f i) = (⨆ a ∈ s, fun j ↦ LawvereModule.lAct a (f j)) i
    rw [LawvereModule.lAct_sInf, iSup_apply]
    refine iSup_congr fun a ↦ ?_; rw [iSup_apply]
  lAct_sSup a S := funext fun i ↦ by
    change LawvereModule.lAct a ((sSup S) i) =
      (⨆ f ∈ S, fun j ↦ LawvereModule.lAct a (f j)) i
    rw [sSup_eq_iSup, iSup_apply, LawvereModule.lAct_iSup, iSup_apply]
    refine iSup_congr fun f ↦ ?_
    rw [iSup_apply, LawvereModule.lAct_iSup, iSup_apply]

/-- Pointwise evaluation of the left action on dependent products `∀ i, M i`. -/
@[simp, grind =]
theorem LawvereModule.lAct_pi_apply {ι : Type v} {M : ι → Type u} [∀ i, LawvereModule (M i)]
    (a : ℝ≥0∞) (f : ∀ i : ι, M i) (i : ι) :
    LawvereModule.lAct a f i = LawvereModule.lAct a (f i) := rfl

/-- A homomorphism of Lawvere quantale modules is a `sSup`-preserving map that commutes with the
left scalar action of `ℝ≥0∞`. -/
structure LawvereModuleHom (M : Type u) (N : Type v) [LawvereModule M] [LawvereModule N]
    extends sSupHom M N where
  /-- Commutation with the left action of the Lawvere quantale. -/
  map_lAct' : ∀ (a : ℝ≥0∞) (x : M),
    toFun (LawvereModule.lAct a x) = LawvereModule.lAct a (toFun x)

/-- Underlying `sSupHom` of a `LawvereModuleHom`. -/
add_decl_doc LawvereModuleHom.tosSupHom

namespace LawvereModuleHom

section Basic

variable {M : Type u} {N : Type v} {P : Type w}
variable [LawvereModule M] [LawvereModule N] [LawvereModule P]

instance instFunLike : FunLike (LawvereModuleHom M N) M N where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

instance instsSupHomClass : sSupHomClass (LawvereModuleHom M N) M N where
  map_sSup f := f.map_sSup'

/-- Coercion to function agrees with `toFun`. -/
@[simp] theorem coe_toFun (f : LawvereModuleHom M N) : (f : M → N) = f.toFun := rfl

/-- Extensionality for `LawvereModuleHom`. -/
@[ext] theorem ext {f g : LawvereModuleHom M N} (h : ∀ x : M, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- A `LawvereModuleHom` preserves the left action of `ℝ≥0∞`. -/
@[simp] theorem map_lAct (f : LawvereModuleHom M N) (a : ℝ≥0∞) (x : M) :
    f (LawvereModule.lAct a x) = LawvereModule.lAct a (f x) := f.map_lAct' a x

/-- A `LawvereModuleHom` preserves indexed suprema. -/
theorem map_iSup {ι : Sort*} (f : LawvereModuleHom M N) (g : ι → M) :
    f (⨆ i, g i) = ⨆ i, f (g i) := by
  rw [← sSup_range, map_sSup, ← Set.range_comp, sSup_range]; rfl

/-- A `LawvereModuleHom` is monotone. -/
theorem monotone (f : LawvereModuleHom M N) : Monotone f := OrderHomClass.monotone f

end Basic

/-- The identity homomorphism on a Lawvere module `M`. -/
def id (M : Type u) [LawvereModule M] : LawvereModuleHom M M where
  toFun x := x
  map_sSup' _ := by simp
  map_lAct' _ _ := rfl

section Comp

variable {M : Type u} {N : Type v} {P : Type w}
variable [LawvereModule M] [LawvereModule N] [LawvereModule P]

/-- Evaluation of `LawvereModuleHom.id`. -/
@[simp, grind =] theorem id_apply (x : M) : LawvereModuleHom.id M x = x := rfl

/-- Composition of Lawvere module homomorphisms. -/
def comp (g : LawvereModuleHom N P) (f : LawvereModuleHom M N) : LawvereModuleHom M P where
  toFun x := g (f x)
  map_sSup' _ := by rw [map_sSup, map_sSup, Set.image_image]
  map_lAct' a x := by rw [map_lAct, map_lAct]

/-- Evaluation of `LawvereModuleHom.comp`. -/
@[simp, grind =] theorem comp_apply (g : LawvereModuleHom N P) (f : LawvereModuleHom M N)
    (x : M) : (g.comp f) x = g (f x) := rfl

/-- Left identity for `LawvereModuleHom.comp`. -/
@[simp] theorem id_comp (f : LawvereModuleHom M N) : (LawvereModuleHom.id N).comp f = f := by
  ext; rfl

/-- Right identity for `LawvereModuleHom.comp`. -/
@[simp] theorem comp_id (f : LawvereModuleHom M N) : f.comp (LawvereModuleHom.id M) = f := by
  ext; rfl

/-- Associativity of `LawvereModuleHom.comp`. -/
theorem comp_assoc {Q : Type*} [LawvereModule Q] (h : LawvereModuleHom P Q)
    (g : LawvereModuleHom N P) (f : LawvereModuleHom M N) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl

end Comp

section HomModule

variable {M : Type u} {N : Type v} [LawvereModule M] [LawvereModule N]

instance instPartialOrder : PartialOrder (LawvereModuleHom M N) :=
  PartialOrder.lift (fun f : LawvereModuleHom M N ↦ (f : M → N)) DFunLike.coe_injective

/-- Pointwise characterization of the order on `LawvereModuleHom M N`. -/
@[simp, grind =] theorem le_iff {f g : LawvereModuleHom M N} : f ≤ g ↔ ∀ x : M, f x ≤ g x :=
  Iff.rfl

instance instSupSet : SupSet (LawvereModuleHom M N) where
  sSup S :=
    { toFun := fun x ↦ ⨆ f ∈ S, f x
      map_sSup' := fun T ↦ by
        simp only [map_sSup, sSup_image]
        exact le_antisymm
          (iSup₂_le fun f hf ↦ iSup₂_le fun a ha ↦ le_iSup₂_of_le a ha (le_iSup₂_of_le f hf le_rfl))
          (iSup₂_le fun a ha ↦ iSup₂_le fun f hf ↦ le_iSup₂_of_le f hf (le_iSup₂_of_le a ha le_rfl))
      map_lAct' := fun a x ↦ by
        simp only [map_lAct]
        rw [LawvereModule.lAct_iSup]; congr 1; ext f; rw [LawvereModule.lAct_iSup] }

/-- Pointwise evaluation of `sSup` on `LawvereModuleHom M N`. -/
@[simp] theorem sSup_apply (S : Set (LawvereModuleHom M N)) (x : M) :
    (sSup S) x = ⨆ f ∈ S, f x := rfl

/-- Pointwise evaluation of `iSup` on `LawvereModuleHom M N`. -/
@[simp] theorem iSup_apply {ι : Sort*} (f : ι → LawvereModuleHom M N) (x : M) :
    (⨆ i, f i) x = ⨆ i, f i x := by rw [← sSup_range, sSup_apply, iSup_range]

instance instCompleteSemilatticeSup : CompleteSemilatticeSup (LawvereModuleHom M N) where
  isLUB_sSup _ := ⟨fun _ hf _ ↦ le_iSup₂_of_le _ hf le_rfl,
    fun _ hg _ ↦ iSup₂_le fun _ hf ↦ hg hf _⟩

/-- Complete lattice structure on `LawvereModuleHom M N`, with pointwise suprema. -/
noncomputable instance instCompleteLattice : CompleteLattice (LawvereModuleHom M N) :=
  completeLatticeOfCompleteSemilatticeSup (LawvereModuleHom M N)

/-- Pointwise `LawvereModule` structure on `LawvereModuleHom M N` (internal hom in the category of
Lawvere quantale modules). -/
noncomputable instance instLawvereModule : LawvereModule (LawvereModuleHom M N) where
  lAct a f :=
    { toFun := fun x ↦ LawvereModule.lAct a (f x)
      map_sSup' := fun _ ↦ by rw [map_sSup, LawvereModule.lAct_sSup, iSup_image, sSup_image]
      map_lAct' := fun _ _ ↦ by rw [map_lAct, LawvereModule.lAct_comm] }
  lAct_zero f := by ext x; exact LawvereModule.lAct_zero (f x)
  lAct_add a b f := by ext x; exact LawvereModule.lAct_add a b (f x)
  lAct_sInf s f := by
    ext x
    change LawvereModule.lAct (sInf s) (f x) = _
    rw [LawvereModule.lAct_sInf, iSup_apply]
    refine iSup_congr fun a ↦ ?_; rw [iSup_apply]; rfl
  lAct_sSup a S := by
    ext x
    change LawvereModule.lAct a ((sSup S) x) = _
    rw [sSup_apply, LawvereModule.lAct_iSup, iSup_apply]
    refine iSup_congr fun f ↦ ?_; rw [LawvereModule.lAct_iSup, iSup_apply]; rfl

/-- Pointwise evaluation of the scalar action on `LawvereModuleHom M N`. -/
@[simp, grind =] theorem lAct_apply (a : ℝ≥0∞) (f : LawvereModuleHom M N) (x : M) :
    (LawvereModule.lAct a f) x = LawvereModule.lAct a (f x) := rfl

end HomModule

end LawvereModuleHom

/-- Bundled category of `u`-small Lawvere quantale modules and module homomorphisms. -/
structure LawvereModuleCat : Type (u + 1) where
  /-- Underlying carrier type of the Lawvere module. -/
  carrier : Type u
  /-- Lawvere module structure on `carrier`. -/
  [inst : LawvereModule carrier]

attribute [instance] LawvereModuleCat.inst

namespace LawvereModuleCat

/-- Construct a bundled object of `LawvereModuleCat` from a `LawvereModule` type. -/
def of (M : Type u) [LawvereModule M] : LawvereModuleCat.{u} := ⟨M⟩

/-- Carrier of `LawvereModuleCat.of M`. -/
@[simp] theorem of_carrier (M : Type u) [LawvereModule M] : (of M).carrier = M := rfl

instance instCategory : Category.{u, u + 1} LawvereModuleCat.{u} where
  Hom M N := LawvereModuleHom M.carrier N.carrier
  id M := LawvereModuleHom.id M.carrier
  comp f g := g.comp f
  id_comp f := LawvereModuleHom.comp_id f
  comp_id f := LawvereModuleHom.id_comp f
  assoc f g h := (LawvereModuleHom.comp_assoc h g f).symm

/-- Identity morphisms in `LawvereModuleCat` are `LawvereModuleHom.id`. -/
@[simp] theorem id_eq (M : LawvereModuleCat.{u}) :
    (𝟙 M : M ⟶ M) = LawvereModuleHom.id M.carrier := rfl

/-- Morphism composition in `LawvereModuleCat` is `LawvereModuleHom.comp`. -/
@[simp] theorem comp_eq {M N P : LawvereModuleCat.{u}} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g : M ⟶ P) = LawvereModuleHom.comp g f := rfl

end LawvereModuleCat

/-! ### 3. Lawvere-enriched categories (generalized metric spaces) -/

/-- A **Lawvere-enriched category** (generalized metric space) is a type `Carrier` equipped with
an extended distance `edist : Carrier → Carrier → ℝ≥0∞` satisfying zero self-distance and the
triangle inequality. -/
structure LawvereCat : Type (u + 1) where
  /-- Underlying type of objects (points). -/
  Carrier : Type u
  /-- Extended asymmetric distance taking values in `[0, ∞]`. -/
  edist : Carrier → Carrier → ℝ≥0∞
  /-- Zero self-distance. -/
  edist_self : ∀ x : Carrier, edist x x = 0
  /-- Triangle inequality. -/
  edist_triangle : ∀ x y z : Carrier, edist x z ≤ edist x y + edist y z

namespace LawvereCat

/-- Convert a `LawvereCat` into a poset-enriched category over `ennrealLawvereSMC`. -/
def toPCat (X : LawvereCat.{u}) :
    CategoryTheory.PosetEnriched.PCat.{0, u}
      CategoryTheory.PosetEnriched.ennrealLawvereSMC.toSymMonPoset where
  Ob := X.Carrier
  hom x y := toDual (X.edist x y)
  comp_le x y z := toDual_le_toDual.mpr (X.edist_triangle x y z)
  id_le x := toDual_le_toDual.mpr (X.edist_self x).le

/-- Convert a poset-enriched category over `ennrealLawvereSMC` into a `LawvereCat`. -/
def ofPCat
    (A : CategoryTheory.PosetEnriched.PCat.{0, u}
      CategoryTheory.PosetEnriched.ennrealLawvereSMC.toSymMonPoset) : LawvereCat.{u} where
  Carrier := A.Ob
  edist x y := ofDual (A.hom x y)
  edist_self x := CategoryTheory.PosetEnriched.lawvereCat_id_eq_zero A x
  edist_triangle x y z := CategoryTheory.PosetEnriched.lawvereCat_triangle A x y z

/-- Left inverse between `LawvereCat.toPCat` and `LawvereCat.ofPCat`. -/
@[simp] theorem ofPCat_toPCat (X : LawvereCat.{u}) : ofPCat X.toPCat = X := by cases X; rfl

/-- Right inverse between `LawvereCat.toPCat` and `LawvereCat.ofPCat`. -/
@[simp] theorem toPCat_ofPCat
    (A : CategoryTheory.PosetEnriched.PCat.{0, u}
      CategoryTheory.PosetEnriched.ennrealLawvereSMC.toSymMonPoset) :
    (ofPCat A).toPCat = A := by cases A; rfl

/-- Exact equivalence between `LawvereCat.{u}` and poset-enriched categories over
`ennrealLawvereSMC`. -/
def equivPCat :
    LawvereCat.{u} ≃
      CategoryTheory.PosetEnriched.PCat.{0, u}
        CategoryTheory.PosetEnriched.ennrealLawvereSMC.toSymMonPoset where
  toFun := toPCat
  invFun := ofPCat
  left_inv := ofPCat_toPCat
  right_inv := toPCat_ofPCat

/-- A Lawvere category is **skeletal** if points at mutual zero distance are equal. -/
def IsSkeletal (X : LawvereCat.{u}) : Prop :=
  ∀ x y : X.Carrier, X.edist x y = 0 → X.edist y x = 0 → x = y

/-- Definitional formula for `LawvereCat.IsSkeletal`. -/
theorem isSkeletal_def (X : LawvereCat.{u}) :
    X.IsSkeletal = (∀ x y : X.Carrier, X.edist x y = 0 → X.edist y x = 0 → x = y) := rfl

/-- Characterization of `LawvereCat.IsSkeletal`. -/
@[simp, grind =] theorem isSkeletal_iff {X : LawvereCat.{u}} :
    X.IsSkeletal ↔ ∀ x y : X.Carrier, X.edist x y = 0 → X.edist y x = 0 → x = y := Iff.rfl

/-- A Lawvere category is **symmetric** if `edist x y = edist y x` for all points. -/
def IsSymmetric (X : LawvereCat.{u}) : Prop :=
  ∀ x y : X.Carrier, X.edist x y = X.edist y x

/-- Definitional formula for `LawvereCat.IsSymmetric`. -/
theorem isSymmetric_def (X : LawvereCat.{u}) :
    X.IsSymmetric = (∀ x y : X.Carrier, X.edist x y = X.edist y x) := rfl

/-- Characterization of `LawvereCat.IsSymmetric`. -/
@[simp, grind =] theorem isSymmetric_iff {X : LawvereCat.{u}} :
    X.IsSymmetric ↔ ∀ x y : X.Carrier, X.edist x y = X.edist y x := Iff.rfl

/-- The one-object unit Lawvere category. -/
def punit : LawvereCat.{u} where
  Carrier := PUnit.{u + 1}
  edist _ _ := 0
  edist_self _ := rfl
  edist_triangle _ _ _ := by simp

/-- Distance in `LawvereCat.punit` is identically `0`. -/
@[simp, grind =] theorem punit_edist (x y : punit.{u}.Carrier) : punit.{u}.edist x y = 0 := rfl

/-- The opposite Lawvere category obtained by reversing the direction of distance. -/
def op (X : LawvereCat.{u}) : LawvereCat.{u} where
  Carrier := X.Carrier
  edist x y := X.edist y x
  edist_self x := X.edist_self x
  edist_triangle x y z := by simpa [add_comm] using X.edist_triangle z y x

/-- Distance in `X.op` reverses the arguments of `X.edist`. -/
@[simp, grind =] theorem op_edist (X : LawvereCat.{u}) (x y : X.Carrier) :
    X.op.edist x y = X.edist y x := rfl

/-- Double opposite is the identity on `LawvereCat`. -/
@[simp] theorem op_op (X : LawvereCat.{u}) : X.op.op = X := by cases X; rfl

/-- The self-enriched Lawvere category on `ℝ≥0∞` with `edist x y = y - x`. -/
noncomputable def self : LawvereCat.{0} where
  Carrier := ℝ≥0∞
  edist x y := y - x
  edist_self x := tsub_self x
  edist_triangle x y z := by
    rw [tsub_le_iff_right]
    by_cases hy : y = ⊤
    · subst hy
      by_cases hx : x = ⊤
      · subst hx; simp
      · simp [ENNReal.top_sub hx]
    · calc
        z ≤ z - y + y := le_tsub_add
        _ ≤ z - y + (y - x + x) := add_le_add le_rfl le_tsub_add
        _ = (y - x) + (z - y) + x := by ac_rfl

/-- Evaluation of distance in `LawvereCat.self`. -/
@[simp, grind =] theorem self_edist (x y : ℝ≥0∞) : self.edist x y = y - x := rfl

/-- `LawvereCat.self` is skeletal. -/
theorem self_isSkeletal : self.IsSkeletal := by
  intro x y hxy hyx
  let x' : ℝ≥0∞ := x; let y' : ℝ≥0∞ := y
  change y' - x' = 0 at hxy; change x' - y' = 0 at hyx; change x' = y'
  exact le_antisymm (tsub_eq_zero_iff_le.mp hyx) (tsub_eq_zero_iff_le.mp hxy)

/-- `LawvereCat.self` is not symmetric. -/
theorem self_not_isSymmetric : ¬ self.IsSymmetric := by
  intro h
  have h01 := h (0 : ℝ≥0∞) (1 : ℝ≥0∞)
  simp [self_edist] at h01

end LawvereCat

/-- A **Lawvere functor** (non-expansive map) between Lawvere-enriched categories. -/
structure LawvereFunctor (X : LawvereCat.{u}) (Y : LawvereCat.{v}) where
  /-- Underlying map on objects. -/
  toFun : X.Carrier → Y.Carrier
  /-- Non-expansiveness: distances do not increase. -/
  map_edist_le : ∀ x y : X.Carrier, Y.edist (toFun x) (toFun y) ≤ X.edist x y

namespace LawvereFunctor

instance instFunLike {X : LawvereCat.{u}} {Y : LawvereCat.{v}} :
    FunLike (LawvereFunctor X Y) X.Carrier Y.Carrier where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Coercion of a `LawvereFunctor` agrees with `toFun`. -/
@[simp] theorem coe_toFun {X : LawvereCat.{u}} {Y : LawvereCat.{v}} (f : LawvereFunctor X Y) :
    (f : X.Carrier → Y.Carrier) = f.toFun := rfl

/-- Extensionality for `LawvereFunctor`. -/
@[ext] theorem ext {X : LawvereCat.{u}} {Y : LawvereCat.{v}} {f g : LawvereFunctor X Y}
    (h : ∀ x : X.Carrier, f.toFun x = g.toFun x) : f = g := DFunLike.ext f g h

/-- Identity Lawvere functor. -/
def id (X : LawvereCat.{u}) : LawvereFunctor X X where
  toFun x := x
  map_edist_le _ _ := le_rfl

/-- Evaluation of `LawvereFunctor.id`. -/
@[simp, grind =] theorem id_toFun (X : LawvereCat.{u}) (x : X.Carrier) :
    (LawvereFunctor.id X).toFun x = x := rfl

/-- Composition of Lawvere functors in diagram order (`f.comp g` applies `f` then `g`). -/
def comp {X : LawvereCat.{u}} {Y : LawvereCat.{v}} {Z : LawvereCat.{w}}
    (f : LawvereFunctor X Y) (g : LawvereFunctor Y Z) : LawvereFunctor X Z where
  toFun x := g.toFun (f.toFun x)
  map_edist_le x y := (g.map_edist_le (f.toFun x) (f.toFun y)).trans (f.map_edist_le x y)

/-- Evaluation of `LawvereFunctor.comp`. -/
@[simp, grind =] theorem comp_toFun {X : LawvereCat.{u}} {Y : LawvereCat.{v}} {Z : LawvereCat.{w}}
    (f : LawvereFunctor X Y) (g : LawvereFunctor Y Z) (x : X.Carrier) :
    (f.comp g).toFun x = g.toFun (f.toFun x) := rfl

/-- Left identity for `LawvereFunctor.comp`. -/
@[simp] theorem id_comp {X : LawvereCat.{u}} {Y : LawvereCat.{v}} (f : LawvereFunctor X Y) :
    (LawvereFunctor.id X).comp f = f := by ext; rfl

/-- Right identity for `LawvereFunctor.comp`. -/
@[simp] theorem comp_id {X : LawvereCat.{u}} {Y : LawvereCat.{v}} (f : LawvereFunctor X Y) :
    f.comp (LawvereFunctor.id Y) = f := by ext; rfl

/-- Associativity of `LawvereFunctor.comp`. -/
theorem comp_assoc {W : LawvereCat.{u}} {X : LawvereCat.{v}} {Y : LawvereCat.{w}}
    {Z : LawvereCat.{u}} (f : LawvereFunctor W X) (g : LawvereFunctor X Y)
    (h : LawvereFunctor Y Z) : (f.comp g).comp h = f.comp (g.comp h) := by ext; rfl

/-- Convert a `LawvereFunctor` into a `CategoryTheory.PosetEnriched.PFunctor`. -/
def toPFunctor {X : LawvereCat.{u}} {Y : LawvereCat.{v}} (f : LawvereFunctor X Y) :
    CategoryTheory.PosetEnriched.PFunctor X.toPCat Y.toPCat where
  obj := f.toFun
  map_le x y := toDual_le_toDual.mpr (f.map_edist_le x y)

/-- Convert a `CategoryTheory.PosetEnriched.PFunctor` into a `LawvereFunctor`. -/
def ofPFunctor {X : LawvereCat.{u}} {Y : LawvereCat.{v}}
    (F : CategoryTheory.PosetEnriched.PFunctor X.toPCat Y.toPCat) : LawvereFunctor X Y where
  toFun := F.obj
  map_edist_le x y := toDual_le_toDual.mp (F.map_le x y)

/-- Exact equivalence between `LawvereFunctor X Y` and `PFunctor X.toPCat Y.toPCat`. -/
def equivPFunctor (X : LawvereCat.{u}) (Y : LawvereCat.{v}) :
    LawvereFunctor X Y ≃ CategoryTheory.PosetEnriched.PFunctor X.toPCat Y.toPCat where
  toFun := toPFunctor
  invFun := ofPFunctor
  left_inv f := by cases f; rfl
  right_inv F := by cases F; rfl

end LawvereFunctor

instance LawvereCat.instCategory : Category.{u, u + 1} LawvereCat.{u} where
  Hom X Y := LawvereFunctor X Y
  id X := LawvereFunctor.id X
  comp f g := f.comp g
  id_comp f := LawvereFunctor.id_comp f
  comp_id f := LawvereFunctor.comp_id f
  assoc f g h := LawvereFunctor.comp_assoc f g h

/-- A **Lawvere distributor** (profunctor / bimodule) `Φ : Z ↛ Y`, given by a distance function
`val : Y.Carrier → Z.Carrier → ℝ≥0∞` contravariant in `Y` and covariant in `Z`. -/
structure LawvereDistributor (Z : LawvereCat.{u}) (Y : LawvereCat.{v}) where
  /-- Bimodule distance `Φ(y, z)`. -/
  val : Y.Carrier → Z.Carrier → ℝ≥0∞
  /-- Left functoriality (contravariance in `Y`). -/
  val_le_left : ∀ (y' y : Y.Carrier) (z : Z.Carrier), val y' z ≤ Y.edist y' y + val y z
  /-- Right functoriality (covariance in `Z`). -/
  val_le_right : ∀ (y : Y.Carrier) (z z' : Z.Carrier), val y z' ≤ val y z + Z.edist z z'

namespace LawvereDistributor

/-- Extensionality for `LawvereDistributor`. -/
@[ext] theorem ext {Z : LawvereCat.{u}} {Y : LawvereCat.{v}} {Φ Ψ : LawvereDistributor Z Y}
    (h : ∀ y z, Φ.val y z = Ψ.val y z) : Φ = Ψ := by
  cases Φ; cases Ψ; congr; funext y z; exact h y z

/-- The identity distributor `X ↛ X` given by `X.edist`. -/
def id (X : LawvereCat.{u}) : LawvereDistributor X X where
  val := X.edist
  val_le_left y' y z := X.edist_triangle y' y z
  val_le_right y z z' := X.edist_triangle y z z'

/-- Evaluation of the identity distributor. -/
@[simp, grind =] theorem id_val (X : LawvereCat.{u}) (y z : X.Carrier) :
    (id X).val y z = X.edist y z := rfl

/-- Composition of Lawvere distributors: `(Φ.comp Ψ).val z x = ⨅ y, Ψ.val z y + Φ.val y x`. -/
noncomputable def comp {X : LawvereCat.{u}} {Y : LawvereCat.{v}} {Z : LawvereCat.{w}}
    (Φ : LawvereDistributor X Y) (Ψ : LawvereDistributor Y Z) : LawvereDistributor X Z where
  val z x := ⨅ y : Y.Carrier, (Ψ.val z y + Φ.val y x)
  val_le_left z' z x := by
    rw [ENNReal.add_iInf]
    refine le_iInf fun y ↦ iInf_le_of_le y ?_
    calc
      Ψ.val z' y + Φ.val y x ≤ (Z.edist z' z + Ψ.val z y) + Φ.val y x :=
        add_le_add (Ψ.val_le_left z' z y) le_rfl
      _ = Z.edist z' z + (Ψ.val z y + Φ.val y x) := add_assoc _ _ _
  val_le_right z x x' := by
    rw [ENNReal.iInf_add]
    refine le_iInf fun y ↦ iInf_le_of_le y ?_
    calc
      Ψ.val z y + Φ.val y x' ≤ Ψ.val z y + (Φ.val y x + X.edist x x') :=
        add_le_add le_rfl (Φ.val_le_right y x x')
      _ = (Ψ.val z y + Φ.val y x) + X.edist x x' := (add_assoc _ _ _).symm

/-- Evaluation of `LawvereDistributor.comp`. -/
@[simp, grind =] theorem comp_val {X : LawvereCat.{u}} {Y : LawvereCat.{v}} {Z : LawvereCat.{w}}
    (Φ : LawvereDistributor X Y) (Ψ : LawvereDistributor Y Z) (z : Z.Carrier) (x : X.Carrier) :
    (Φ.comp Ψ).val z x = ⨅ y : Y.Carrier, (Ψ.val z y + Φ.val y x) := rfl

/-- Left unit law for distributor composition. -/
@[simp] theorem id_comp {X : LawvereCat.{u}} {Y : LawvereCat.{v}} (Ψ : LawvereDistributor X Y) :
    (id X).comp Ψ = Ψ := by
  ext y x
  exact le_antisymm (iInf_le_of_le x (by simp [X.edist_self]))
    (le_iInf fun x' ↦ Ψ.val_le_right y x' x)

/-- Right unit law for distributor composition. -/
@[simp] theorem comp_id {X : LawvereCat.{u}} {Y : LawvereCat.{v}} (Φ : LawvereDistributor X Y) :
    Φ.comp (id Y) = Φ := by
  ext y x
  exact le_antisymm (iInf_le_of_le y (by simp [Y.edist_self]))
    (le_iInf fun y' ↦ Φ.val_le_left y y' x)

/-- Associativity of distributor composition. -/
theorem comp_assoc {W : LawvereCat.{u}} {X : LawvereCat.{v}} {Y : LawvereCat.{w}}
    {Z : LawvereCat.{u}} (Φ : LawvereDistributor W X) (Ψ : LawvereDistributor X Y)
    (Χ : LawvereDistributor Y Z) : (Φ.comp Ψ).comp Χ = Φ.comp (Ψ.comp Χ) := by
  ext z w; simp only [comp_val]
  calc
    ⨅ y : Y.Carrier, (Χ.val z y + ⨅ x : X.Carrier, (Ψ.val y x + Φ.val x w))
        = ⨅ y : Y.Carrier, ⨅ x : X.Carrier, (Χ.val z y + (Ψ.val y x + Φ.val x w)) := by
          congr 1; ext y; rw [ENNReal.add_iInf]
    _ = ⨅ x : X.Carrier, ⨅ y : Y.Carrier, ((Χ.val z y + Ψ.val y x) + Φ.val x w) := by
          rw [iInf_comm]; congr 1; ext x; congr 1; ext y; exact (add_assoc _ _ _).symm
    _ = ⨅ x : X.Carrier, ((⨅ y : Y.Carrier, (Χ.val z y + Ψ.val y x)) + Φ.val x w) := by
          congr 1; ext x; rw [ENNReal.iInf_add]

end LawvereDistributor

/-- Constant distributor on the unit Lawvere category with weight `ε : ℝ≥0∞`. -/
def constDistributor (ε : ℝ≥0∞) :
    LawvereDistributor LawvereCat.punit.{u} LawvereCat.punit.{u} where
  val _ _ := ε
  val_le_left _ _ _ := by simp
  val_le_right _ _ _ := by simp

/-- Evaluation of `constDistributor`. -/
@[simp, grind =] theorem constDistributor_val (ε : ℝ≥0∞) (y z : LawvereCat.punit.{u}.Carrier) :
    (constDistributor.{u} ε).val y z = ε := rfl

/-- Constant Lawvere functor from the unit Lawvere category picking out `x : X.Carrier`. -/
def constFunctor {X : LawvereCat.{u}} (x : X.Carrier) :
    LawvereFunctor LawvereCat.punit.{u} X where
  toFun _ := x
  map_edist_le _ _ := by simp [X.edist_self]

/-- Evaluation of `constFunctor`. -/
@[simp, grind =] theorem constFunctor_toFun {X : LawvereCat.{u}} (x : X.Carrier)
    (u : LawvereCat.punit.{u}.Carrier) : (constFunctor x).toFun u = x := rfl

/-- A Lawvere functor `g : Z → X` is the **weighted colimit** of `f : Y → X` weighted by
`Φ : Z ↛ Y` if `X.edist (g z) x = ⨆ y, (X.edist (f y) x - Φ.val y z)` for all `z` and `x`. -/
def IsWeightedColimit {X Y Z : LawvereCat.{u}} (Φ : LawvereDistributor Z Y)
    (f : LawvereFunctor Y X) (g : LawvereFunctor Z X) : Prop :=
  ∀ (z : Z.Carrier) (x : X.Carrier),
    X.edist (g.toFun z) x = ⨆ y : Y.Carrier, (X.edist (f.toFun y) x - Φ.val y z)

/-- Definitional formula for `IsWeightedColimit`. -/
theorem isWeightedColimit_def {X Y Z : LawvereCat.{u}} (Φ : LawvereDistributor Z Y)
    (f : LawvereFunctor Y X) (g : LawvereFunctor Z X) :
    IsWeightedColimit Φ f g =
      (∀ (z : Z.Carrier) (x : X.Carrier),
        X.edist (g.toFun z) x = ⨆ y : Y.Carrier, (X.edist (f.toFun y) x - Φ.val y z)) := rfl

/-- Characterization of `IsWeightedColimit`. -/
@[simp, grind =] theorem isWeightedColimit_iff {X Y Z : LawvereCat.{u}}
    {Φ : LawvereDistributor Z Y} {f : LawvereFunctor Y X} {g : LawvereFunctor Z X} :
    IsWeightedColimit Φ f g ↔
      ∀ (z : Z.Carrier) (x : X.Carrier),
        X.edist (g.toFun z) x = ⨆ y : Y.Carrier, (X.edist (f.toFun y) x - Φ.val y z) := Iff.rfl

/-- Weighted colimits in a skeletal Lawvere category are unique. -/
theorem IsWeightedColimit.eq_of_isSkeletal {X Y Z : LawvereCat.{u}} {Φ : LawvereDistributor Z Y}
    {f : LawvereFunctor Y X} {g₁ g₂ : LawvereFunctor Z X} (hX : X.IsSkeletal)
    (h₁ : IsWeightedColimit Φ f g₁) (h₂ : IsWeightedColimit Φ f g₂) : g₁ = g₂ := by
  ext z; apply hX
  · rw [h₁ z (g₂.toFun z), ← h₂ z (g₂.toFun z), X.edist_self]
  · rw [h₂ z (g₁.toFun z), ← h₁ z (g₁.toFun z), X.edist_self]

/-- A Lawvere functor `h : X → Y` is **cocontinuous** if it preserves all `u`-small weighted
colimits. -/
def IsCocontinuous {X Y : LawvereCat.{u}} (h : LawvereFunctor X Y) : Prop :=
  ∀ {W Z : LawvereCat.{u}} (Φ : LawvereDistributor Z W) (f : LawvereFunctor W X)
    (g : LawvereFunctor Z X),
    IsWeightedColimit Φ f g → IsWeightedColimit Φ (f.comp h) (g.comp h)

/-- Definitional formula for `IsCocontinuous`. -/
theorem isCocontinuous_def {X Y : LawvereCat.{u}} (h : LawvereFunctor X Y) :
    IsCocontinuous h =
      (∀ {W Z : LawvereCat.{u}} (Φ : LawvereDistributor Z W) (f : LawvereFunctor W X)
        (g : LawvereFunctor Z X),
        IsWeightedColimit Φ f g → IsWeightedColimit Φ (f.comp h) (g.comp h)) := rfl

/-- Characterization of `IsCocontinuous`. -/
@[simp, grind =] theorem isCocontinuous_iff {X Y : LawvereCat.{u}} {h : LawvereFunctor X Y} :
    IsCocontinuous h ↔
      ∀ {W Z : LawvereCat.{u}} (Φ : LawvereDistributor Z W) (f : LawvereFunctor W X)
        (g : LawvereFunctor Z X),
        IsWeightedColimit Φ f g → IsWeightedColimit Φ (f.comp h) (g.comp h) := Iff.rfl

/-- The identity Lawvere functor is cocontinuous. -/
theorem IsCocontinuous.id (X : LawvereCat.{u}) : IsCocontinuous (LawvereFunctor.id X) := by
  intro W Z Φ f g hg; simpa using hg

/-- Composition of cocontinuous Lawvere functors is cocontinuous. -/
theorem IsCocontinuous.comp {X Y Z : LawvereCat.{u}} {h₁ : LawvereFunctor X Y}
    {h₂ : LawvereFunctor Y Z} (hh₁ : IsCocontinuous h₁) (hh₂ : IsCocontinuous h₂) :
    IsCocontinuous (h₁.comp h₂) := by
  intro W V Φ f g hg
  rw [← LawvereFunctor.comp_assoc, ← LawvereFunctor.comp_assoc]
  exact hh₂ Φ (f.comp h₁) (g.comp h₁) (hh₁ Φ f g hg)

/-- A Lawvere category `X` is **cocomplete** if every `u`-small weighted diagram `(Φ, f)` in `X`
admits a weighted colimit. -/
def IsCocomplete (X : LawvereCat.{u}) : Prop :=
  ∀ {Y Z : LawvereCat.{u}} (Φ : LawvereDistributor Z Y) (f : LawvereFunctor Y X),
    ∃ g : LawvereFunctor Z X, IsWeightedColimit Φ f g

/-- Definitional formula for `IsCocomplete`. -/
theorem isCocomplete_def (X : LawvereCat.{u}) :
    IsCocomplete X =
      (∀ {Y Z : LawvereCat.{u}} (Φ : LawvereDistributor Z Y) (f : LawvereFunctor Y X),
        ∃ g : LawvereFunctor Z X, IsWeightedColimit Φ f g) := rfl

/-- Characterization of `IsCocomplete`. -/
@[simp, grind =] theorem isCocomplete_iff {X : LawvereCat.{u}} :
    IsCocomplete X ↔
      ∀ {Y Z : LawvereCat.{u}} (Φ : LawvereDistributor Z Y) (f : LawvereFunctor Y X),
        ∃ g : LawvereFunctor Z X, IsWeightedColimit Φ f g := Iff.rfl

/-- An object `t : X.Carrier` is the **tensor** (copower) of `x : X.Carrier` by `ε : ℝ≥0∞` if
`X.edist t y = X.edist x y - ε` for all `y : X.Carrier`. -/
def IsTensor (X : LawvereCat.{u}) (ε : ℝ≥0∞) (x t : X.Carrier) : Prop :=
  ∀ y : X.Carrier, X.edist t y = X.edist x y - ε

/-- Definitional formula for `IsTensor`. -/
theorem isTensor_def (X : LawvereCat.{u}) (ε : ℝ≥0∞) (x t : X.Carrier) :
    IsTensor X ε x t = (∀ y : X.Carrier, X.edist t y = X.edist x y - ε) := rfl

/-- Characterization of `IsTensor`. -/
@[simp, grind =] theorem isTensor_iff {X : LawvereCat.{u}} {ε : ℝ≥0∞} {x t : X.Carrier} :
    IsTensor X ε x t ↔ ∀ y : X.Carrier, X.edist t y = X.edist x y - ε := Iff.rfl

/-- Tensors in `X` are precisely weighted colimits indexed by `constDistributor ε` and
`constFunctor x`. -/
theorem isTensor_iff_isWeightedColimit (X : LawvereCat.{u}) (ε : ℝ≥0∞) (x t : X.Carrier) :
    IsTensor X ε x t ↔
      IsWeightedColimit (constDistributor.{u} ε) (constFunctor x) (constFunctor t) := by
  let _ : Nonempty LawvereCat.punit.{u}.Carrier := ⟨PUnit.unit⟩
  constructor
  · intro ht _ y
    change X.edist t y = ⨆ _ : LawvereCat.punit.{u}.Carrier, (X.edist x y - ε)
    rw [iSup_const]; exact ht y
  · intro hw y
    have h := hw PUnit.unit y
    change X.edist t y = ⨆ _ : LawvereCat.punit.{u}.Carrier, (X.edist x y - ε) at h
    rwa [iSup_const] at h

/-- Tensors in a skeletal Lawvere category are unique. -/
theorem IsTensor.eq_of_isSkeletal {X : LawvereCat.{u}} {ε : ℝ≥0∞} {x t₁ t₂ : X.Carrier}
    (hX : X.IsSkeletal) (h₁ : IsTensor X ε x t₁) (h₂ : IsTensor X ε x t₂) : t₁ = t₂ :=
  congrArg (fun F : LawvereFunctor LawvereCat.punit.{u} X ↦ F.toFun PUnit.unit)
    (IsWeightedColimit.eq_of_isSkeletal hX
      ((isTensor_iff_isWeightedColimit X ε x t₁).mp h₁)
      ((isTensor_iff_isWeightedColimit X ε x t₂).mp h₂))

/-! ### 4. Canonical bridge from `LawvereModule` to `LawvereCat` -/

namespace LawvereModule

/-- Canonical enriched extended distance on a Lawvere quantale module `M`, defined by
`edist M x y = sInf {ε : ℝ≥0∞ | lAct ε x ≤ y}`. -/
noncomputable def edist (M : Type u) [LawvereModule M] (x y : M) : ℝ≥0∞ :=
  sInf {ε : ℝ≥0∞ | (lAct ε x : M) ≤ y}

/-- Definitional formula for `LawvereModule.edist`. -/
theorem edist_def (M : Type u) [LawvereModule M] (x y : M) :
    edist M x y = sInf {ε : ℝ≥0∞ | lAct ε x ≤ y} := rfl

section Edist

variable {M : Type u} [LawvereModule M]

/-- The infimum defining `LawvereModule.edist` is attained: `lAct (edist M x y) x ≤ y`. -/
theorem lAct_edist_le (x y : M) : lAct (edist M x y) x ≤ y := by
  rw [edist_def, lAct_sInf]; exact iSup₂_le fun _ hε ↦ hε

/-- Fundamental Galois characterization: `edist M x y ≤ ε ↔ lAct ε x ≤ y`. -/
theorem edist_le_iff (x y : M) (ε : ℝ≥0∞) : edist M x y ≤ ε ↔ lAct ε x ≤ y :=
  ⟨fun h ↦ (lAct_anti_left h x).trans (lAct_edist_le x y), fun h ↦ sInf_le h⟩

/-- Self-distance in a Lawvere module is `0`. -/
@[simp] theorem edist_self (x : M) : edist M x x = 0 :=
  le_antisymm ((edist_le_iff x x 0).mpr (by simp)) zero_le

/-- Triangle inequality for `LawvereModule.edist`. -/
theorem edist_triangle (x y z : M) : edist M x z ≤ edist M x y + edist M y z := by
  rw [edist_le_iff, add_comm, lAct_add]
  exact (lAct_mono_right (edist M y z) (lAct_edist_le x y)).trans (lAct_edist_le y z)

/-- Zero distance characterizes the complete lattice order: `edist M x y = 0 ↔ x ≤ y`. -/
theorem edist_eq_zero_iff (x y : M) : edist M x y = 0 ↔ x ≤ y := by
  rw [← nonpos_iff_eq_zero, edist_le_iff, lAct_zero]

/-- Tensor identity: `edist M (lAct ε x) y = edist M x y - ε`. -/
theorem edist_lAct (ε : ℝ≥0∞) (x y : M) : edist M (lAct ε x) y = edist M x y - ε := by
  refine le_antisymm ?_ ?_
  · rw [edist_le_iff, ← lAct_add]; exact (edist_le_iff x y _).mp le_tsub_add
  · rw [tsub_le_iff_right, edist_le_iff, lAct_add]; exact lAct_edist_le (lAct ε x) y

/-- Conical colimit identity for set suprema: `edist M (sSup S) y = ⨆ x ∈ S, edist M x y`. -/
theorem edist_sSup (S : Set M) (y : M) : edist M (sSup S) y = ⨆ x ∈ S, edist M x y := by
  refine eq_of_forall_ge_iff fun δ ↦ ?_
  rw [edist_le_iff, lAct_sSup, iSup₂_le_iff, iSup₂_le_iff]
  exact forall₂_congr fun x _ ↦ (edist_le_iff x y δ).symm

/-- Conical colimit identity for indexed suprema: `edist M (⨆ i, f i) y = ⨆ i, edist M (f i) y`. -/
theorem edist_iSup {ι : Sort*} (f : ι → M) (y : M) :
    edist M (⨆ i, f i) y = ⨆ i, edist M (f i) y := by
  rw [← sSup_range, edist_sSup, iSup_range]

end Edist

/-- On `LawvereQuantale`, the canonical module distance agrees with truncated subtraction. -/
@[simp] theorem edist_lawvereQuantale (x y : LawvereQuantale) :
    edist LawvereQuantale x y = ofDual y - ofDual x := by
  refine eq_of_forall_ge_iff fun δ ↦ ?_
  rw [edist_le_iff]
  change ofDual y ≤ δ + ofDual x ↔ ofDual y - ofDual x ≤ δ
  exact tsub_le_iff_right.symm

/-- View a Lawvere quantale module `M` as a Lawvere-enriched category via `LawvereModule.edist`. -/
noncomputable def toLawvereCat (M : Type u) [LawvereModule M] : LawvereCat.{u} where
  Carrier := M
  edist := edist M
  edist_self := edist_self
  edist_triangle := edist_triangle

/-- The distance in `toLawvereCat M` is `LawvereModule.edist M`. -/
@[simp, grind =] theorem toLawvereCat_edist (M : Type u) [LawvereModule M] (x y : M) :
    (toLawvereCat M).edist x y = edist M x y := rfl

/-- Every Lawvere quantale module yields a skeletal Lawvere-enriched category. -/
theorem toLawvereCat_isSkeletal (M : Type u) [LawvereModule M] :
    (toLawvereCat M).IsSkeletal := by
  intro x y hxy hyx
  let xm : M := x; let ym : M := y
  change xm = ym
  exact le_antisymm ((edist_eq_zero_iff xm ym).mp hxy) ((edist_eq_zero_iff ym xm).mp hyx)

/-- The scalar action `lAct ε x` is the tensor of `x` by `ε` in `toLawvereCat M`. -/
theorem isTensor_lAct (M : Type u) [LawvereModule M] (ε : ℝ≥0∞) (x : M) :
    IsTensor (toLawvereCat M) ε x (lAct ε x : M) := by
  intro y
  let ym : M := y
  exact edist_lAct ε x ym

/-- Explicit weighted colimit functor in `toLawvereCat M` for a weight `Φ : Z ↛ Y` and diagram
`f : Y → toLawvereCat M`, given by `z ↦ ⨆ y, lAct (Φ.val y z) (f y)`. -/
noncomputable def weightedColimitFunctor {M : Type u} [LawvereModule M] {Y Z : LawvereCat.{u}}
    (Φ : LawvereDistributor Z Y) (f : LawvereFunctor Y (toLawvereCat M)) :
    LawvereFunctor Z (toLawvereCat M) where
  toFun z := (⨆ y : Y.Carrier, lAct (Φ.val y z) (f.toFun y : M) : M)
  map_edist_le z₁ z₂ := by
    let g : Y.Carrier → M := fun y ↦ f.toFun y
    change edist M (⨆ y : Y.Carrier, lAct (Φ.val y z₁) (g y))
      (⨆ y : Y.Carrier, lAct (Φ.val y z₂) (g y)) ≤ Z.edist z₁ z₂
    rw [edist_le_iff, lAct_iSup]
    refine iSup_le fun y ↦ le_iSup_of_le y ?_
    rw [← lAct_add, add_comm]
    exact lAct_anti_left (Φ.val_le_right y z₁ z₂) (g y)

/-- `weightedColimitFunctor Φ f` is indeed the weighted colimit of `f` weighted by `Φ`. -/
theorem isWeightedColimit_weightedColimitFunctor {M : Type u} [LawvereModule M]
    {Y Z : LawvereCat.{u}} (Φ : LawvereDistributor Z Y) (f : LawvereFunctor Y (toLawvereCat M)) :
    IsWeightedColimit Φ f (weightedColimitFunctor Φ f) := by
  intro z x
  let xm : M := x
  let g : Y.Carrier → M := fun y ↦ f.toFun y
  change edist M (⨆ y : Y.Carrier, lAct (Φ.val y z) (g y)) xm =
    ⨆ y : Y.Carrier, (edist M (g y) xm - Φ.val y z)
  rw [edist_iSup]; congr 1; ext y; exact edist_lAct (Φ.val y z) (g y) xm

/-- Every Lawvere quantale module yields a cocomplete Lawvere-enriched category. -/
theorem toLawvereCat_isCocomplete (M : Type u) [LawvereModule M] :
    IsCocomplete (toLawvereCat M) :=
  fun Φ f ↦ ⟨weightedColimitFunctor Φ f, isWeightedColimit_weightedColimitFunctor Φ f⟩

end LawvereModule

namespace LawvereModuleHom

/-- Every Lawvere module homomorphism induces a non-expansive Lawvere functor between the
associated Lawvere-enriched categories. -/
noncomputable def toLawvereFunctor {M : Type u} {N : Type v} [LawvereModule M] [LawvereModule N]
    (f : LawvereModuleHom M N) :
    LawvereFunctor (LawvereModule.toLawvereCat M) (LawvereModule.toLawvereCat N) where
  toFun x := f (x : M)
  map_edist_le x y := by
    let xm : M := x; let ym : M := y
    change LawvereModule.edist N (f xm) (f ym) ≤ LawvereModule.edist M xm ym
    rw [LawvereModule.edist_le_iff, ← f.map_lAct]
    exact f.monotone (LawvereModule.lAct_edist_le xm ym)

/-- Underlying map of `LawvereModuleHom.toLawvereFunctor`. -/
@[simp, grind =] theorem toLawvereFunctor_toFun {M : Type u} {N : Type v} [LawvereModule M]
    [LawvereModule N] (f : LawvereModuleHom M N) (x : M) : f.toLawvereFunctor.toFun x = f x := rfl

/-- `toLawvereFunctor` preserves identity morphisms. -/
@[simp] theorem toLawvereFunctor_id (M : Type u) [LawvereModule M] :
    (LawvereModuleHom.id M).toLawvereFunctor =
      LawvereFunctor.id (LawvereModule.toLawvereCat M) := by ext; rfl

/-- `toLawvereFunctor` preserves composition. -/
@[simp] theorem toLawvereFunctor_comp {M : Type u} {N : Type v} {P : Type w}
    [LawvereModule M] [LawvereModule N] [LawvereModule P]
    (g : LawvereModuleHom N P) (f : LawvereModuleHom M N) :
    (g.comp f).toLawvereFunctor = f.toLawvereFunctor.comp g.toLawvereFunctor := by ext; rfl

/-- Every Lawvere module homomorphism induces a cocontinuous Lawvere functor. -/
theorem toLawvereFunctor_isCocontinuous {M N : Type u} [LawvereModule M] [LawvereModule N]
    (h : LawvereModuleHom M N) : IsCocontinuous h.toLawvereFunctor := by
  intro W Z Φ f g hg
  have hgeq : g = LawvereModule.weightedColimitFunctor Φ f :=
    IsWeightedColimit.eq_of_isSkeletal (LawvereModule.toLawvereCat_isSkeletal M) hg
      (LawvereModule.isWeightedColimit_weightedColimitFunctor Φ f)
  have hcomp : g.comp h.toLawvereFunctor =
      LawvereModule.weightedColimitFunctor Φ (f.comp h.toLawvereFunctor) := by
    ext z
    rw [hgeq]
    let fm : W.Carrier → M := fun y ↦ f.toFun y
    change h (⨆ y : W.Carrier, LawvereModule.lAct (Φ.val y z) (fm y)) =
      ⨆ y : W.Carrier, LawvereModule.lAct (Φ.val y z) (h (fm y))
    rw [h.map_iSup]; congr 1; ext y; exact h.map_lAct (Φ.val y z) (fm y)
  rw [hcomp]
  exact LawvereModule.isWeightedColimit_weightedColimitFunctor Φ (f.comp h.toLawvereFunctor)

end LawvereModuleHom

end Quantale
