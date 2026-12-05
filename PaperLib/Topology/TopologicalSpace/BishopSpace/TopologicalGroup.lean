module

public import PaperLib.Topology.TopologicalSpace.BishopSpace.Neighborhood

import Mathlib.Algebra.Module.Rat
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Bishop Topological Groups, Translations, Morphism Groups, and Real Homomorphisms

This module develops the theory of multiplicative and additive Bishop topological groups and
bundled Bishop group homomorphisms, following Bishop (1967) and Bridges and Petrakis.

A group `G` equipped with `F : BishopTopology G` is a *Bishop topological group* (`IsBishopGroup F`)
if multiplication `(x, y) ↦ x * y` belongs to `Mor(F × F, F)` and inversion `x ↦ x⁻¹` belongs to
`Mor(F, F)` (with additive counterpart `IsAddBishopGroup F`). Transport along `Multiplicative` and
`Additive` (`BishopTopology.toMultiplicative`, `BishopTopology.toAdditive`) preserves Bishop
morphisms, open sets, closures, closed sets, `F`-complements, apartness, point separation, and the
topological group axioms.

We prove the single-operation division/subtraction criterion (`isBishopGroup_iff_isMor_div`,
`isAddBishopGroup_iff_isMor_sub`), establish that inversion and left/right translations are Bishop
isomorphisms (`invEquiv`, `prodInvRightEquiv`, `mulLeftEquiv`, `mulRightEquiv`), deduce coset and
inversion invariance of positive closure, open sets, and closed sets, characterize point separation
via closedness of `{1}` (`isSeparating_iff_isClosed_one`), and prove that every `F`-open subgroup is
`F`-closed (`isClosed_of_isOpen_subgroup`). Finally, we equip `BishopHom M F` with its pointwise
group structure (`homSubgroup` when `G` is commutative), establish binary products, trivial
(`const`), finite discrete (`top`), and Euclidean (`bicReal`) Bishop topological groups, and
classify additive Bishop group endomorphisms of `(ℝ, bicReal)` as scalar multiplications
`x ↦ a * x`.

## Main declarations

- `PaperLib.IsBishopGroup`, `PaperLib.IsAddBishopGroup`
- `PaperLib.BishopTopology.toMultiplicative`, `PaperLib.BishopTopology.toAdditive`,
  `PaperLib.BishopTopology.ofAddEquiv`, `PaperLib.BishopTopology.ofMulEquiv`,
  `PaperLib.BishopTopology.isAddBishopGroup_iff_isBishopGroup_toMultiplicative`,
  `PaperLib.BishopTopology.isBishopGroup_iff_isAddBishopGroup_toAdditive`
- `PaperLib.BishopGroupHom`, `PaperLib.BishopAddGroupHom`
- `PaperLib.BishopTopology.isBishopGroup_iff_isMor_div`,
  `PaperLib.BishopTopology.isAddBishopGroup_iff_isMor_sub`
- `PaperLib.BishopTopology.invEquiv`, `PaperLib.BishopTopology.prodInvRightEquiv`,
  `PaperLib.BishopTopology.mulLeftEquiv`, `PaperLib.BishopTopology.mulRightEquiv`,
  `PaperLib.BishopTopology.negEquiv`, `PaperLib.BishopTopology.prodNegRightEquiv`,
  `PaperLib.BishopTopology.addLeftEquiv`, `PaperLib.BishopTopology.addRightEquiv`
- `PaperLib.BishopTopology.closure_inv`, `PaperLib.BishopTopology.closure_image_mulLeft`,
  `PaperLib.BishopTopology.closure_image_mulRight`,
  `PaperLib.BishopTopology.isSeparating_iff_isClosed_one`,
  `PaperLib.BishopTopology.isClosed_of_isOpen_subgroup`
- `PaperLib.BishopHom.instGroup`, `PaperLib.BishopHom.instCommGroup`,
  `PaperLib.BishopHom.homSubgroup`, `PaperLib.BishopHom.instAddGroup`,
  `PaperLib.BishopHom.instAddCommGroup`, `PaperLib.BishopHom.addHomSubgroup`
- `PaperLib.BishopTopology.instIsBishopGroupProd`,
  `PaperLib.BishopTopology.instIsAddBishopGroupProd`,
  `PaperLib.BishopGroupHom.fst`, `PaperLib.BishopGroupHom.snd`,
  `PaperLib.BishopGroupHom.prodMk`, `PaperLib.BishopAddGroupHom.fst`,
  `PaperLib.BishopAddGroupHom.snd`, `PaperLib.BishopAddGroupHom.prodMk`
- `PaperLib.BishopTopology.instIsBishopGroupConst`,
  `PaperLib.BishopTopology.instIsAddBishopGroupConst`,
  `PaperLib.BishopTopology.top_prod_top_of_finite`,
  `PaperLib.BishopTopology.instIsBishopGroupTop`,
  `PaperLib.BishopTopology.instIsAddBishopGroupTop`
- `PaperLib.BishopTopology.instIsAddBishopGroupBicReal`, `PaperLib.BishopAddGroupHom.smulReal`,
  `PaperLib.BishopAddGroupHom.eq_smulReal_apply_one`,
  `PaperLib.BishopTopology.isAddBishopGroupHom_bicReal_iff`
-/

public section

open Function Set
open scoped Pointwise

universe u v w u'

namespace PaperLib

/-! ### Multiplicative and additive Bishop topological group classes -/

/-- A *Bishop topological group* is a group `G` equipped with a Bishop topology `F` whose
multiplication `(x, y) ↦ x * y` is a Bishop morphism `(F.prod F) → F` and whose inversion
`x ↦ x⁻¹` is a Bishop morphism `F → F`. -/
class IsBishopGroup {G : Type u} [Group G] (F : BishopTopology G) : Prop where
  /-- Group multiplication `(x, y) ↦ x * y` is a Bishop morphism from `F.prod F` to `F`. -/
  isMor_mul : (F.prod F).IsMor F (fun p : G × G ↦ p.1 * p.2)
  /-- Group inversion `x ↦ x⁻¹` is a Bishop morphism from `F` to `F`. -/
  isMor_inv : F.IsMor F Inv.inv

/-- An *additive Bishop topological group* is an additive group `X` equipped with a Bishop topology
`F` whose addition `(x, y) ↦ x + y` is a Bishop morphism `(F.prod F) → F` and whose negation
`x ↦ -x` is a Bishop morphism `F → F`. -/
class IsAddBishopGroup {X : Type u} [AddGroup X] (F : BishopTopology X) : Prop where
  /-- Group addition `(x, y) ↦ x + y` is a Bishop morphism from `F.prod F` to `F`. -/
  isMor_add : (F.prod F).IsMor F (fun p : X × X ↦ p.1 + p.2)
  /-- Group negation `x ↦ -x` is a Bishop morphism from `F` to `F`. -/
  isMor_neg : F.IsMor F Neg.neg

/-! ### Product congruence for `BishopEquiv` and transport along `Multiplicative` / `Additive` -/

namespace BishopEquiv
variable {X₁ : Type u} {X₂ : Type v} {Y₁ : Type w} {Y₂ : Type u'}
variable {F₁ : BishopTopology X₁} {F₂ : BishopTopology X₂}
  {G₁ : BishopTopology Y₁} {G₂ : BishopTopology Y₂}

/-- Binary product of Bishop isomorphisms `(X₁, F₁) ≃ (Y₁, G₁)` and `(X₂, F₂) ≃ (Y₂, G₂)`. -/
@[expose]
def prodCongr (e₁ : BishopEquiv F₁ G₁) (e₂ : BishopEquiv F₂ G₂) :
    BishopEquiv (F₁.prod F₂) (G₁.prod G₂) :=
  ⟨e₁.toEquiv.prodCongr e₂.toEquiv, e₁.isMor.prodMap e₂.isMor, e₁.symm.isMor.prodMap e₂.symm.isMor⟩

theorem prodCongr_def (e₁ : BishopEquiv F₁ G₁) (e₂ : BishopEquiv F₂ G₂) :
    e₁.prodCongr e₂ =
      ⟨e₁.toEquiv.prodCongr e₂.toEquiv, e₁.isMor.prodMap e₂.isMor,
        e₁.symm.isMor.prodMap e₂.symm.isMor⟩ := rfl

@[simp, grind =] theorem prodCongr_apply (e₁ : BishopEquiv F₁ G₁) (e₂ : BishopEquiv F₂ G₂)
    (p : X₁ × X₂) : e₁.prodCongr e₂ p = (e₁ p.1, e₂ p.2) := rfl

@[simp] theorem prodCongr_symm (e₁ : BishopEquiv F₁ G₁) (e₂ : BishopEquiv F₂ G₂) :
    (e₁.prodCongr e₂).symm = e₁.symm.prodCongr e₂.symm := rfl

end BishopEquiv

namespace BishopTopology

section TypeTagTransport
variable {X : Type u} {G : Type u} {Z : Type v}
variable {F : BishopTopology X} {K : BishopTopology G} {M : BishopTopology Z}

/-- Transport of a Bishop topology `F` on `X` to `Multiplicative X` along `Multiplicative.ofAdd`. -/
@[expose]
def toMultiplicative {X : Type u} (F : BishopTopology X) : BishopTopology (Multiplicative X) :=
  coinduced Multiplicative.ofAdd F

theorem toMultiplicative_def {X : Type u} (F : BishopTopology X) :
    F.toMultiplicative = coinduced Multiplicative.ofAdd F := rfl

@[simp, grind =] theorem mem_toMultiplicative_iff {f : Multiplicative X → ℝ} :
    f ∈ F.toMultiplicative ↔ (f ∘ Multiplicative.ofAdd) ∈ F := mem_coinduced_iff

/-- Transport of a Bishop topology `K` on `G` to `Additive G` along `Additive.ofMul`. -/
@[expose]
def toAdditive {G : Type u} (K : BishopTopology G) : BishopTopology (Additive G) :=
  coinduced Additive.ofMul K

theorem toAdditive_def {G : Type u} (K : BishopTopology G) :
    K.toAdditive = coinduced Additive.ofMul K := rfl

@[simp, grind =] theorem mem_toAdditive_iff {f : Additive G → ℝ} :
    f ∈ K.toAdditive ↔ (f ∘ Additive.ofMul) ∈ K := mem_coinduced_iff

/-- Canonical `BishopEquiv` from `(X, F)` to `(Multiplicative X, F.toMultiplicative)`. -/
@[expose]
def ofAddEquiv (F : BishopTopology X) : BishopEquiv F F.toMultiplicative where
  toEquiv := Multiplicative.ofAdd
  isMor_toFun := isMor_iff.mpr fun _ hg ↦ mem_toMultiplicative_iff.mp hg
  isMor_invFun := isMor_iff.mpr fun _ hf ↦ mem_toMultiplicative_iff.mpr hf

@[simp, grind =] theorem ofAddEquiv_apply (F : BishopTopology X) (x : X) :
    F.ofAddEquiv x = Multiplicative.ofAdd x := rfl

@[simp, grind =] theorem ofAddEquiv_symm_apply (F : BishopTopology X) (x : Multiplicative X) :
    F.ofAddEquiv.symm x = Multiplicative.toAdd x := rfl

/-- Canonical `BishopEquiv` from `(G, K)` to `(Additive G, K.toAdditive)`. -/
@[expose]
def ofMulEquiv (K : BishopTopology G) : BishopEquiv K K.toAdditive where
  toEquiv := Additive.ofMul
  isMor_toFun := isMor_iff.mpr fun _ hg ↦ mem_toAdditive_iff.mp hg
  isMor_invFun := isMor_iff.mpr fun _ hf ↦ mem_toAdditive_iff.mpr hf

@[simp, grind =] theorem ofMulEquiv_apply (K : BishopTopology G) (g : G) :
    K.ofMulEquiv g = Additive.ofMul g := rfl

@[simp, grind =] theorem ofMulEquiv_symm_apply (K : BishopTopology G) (g : Additive G) :
    K.ofMulEquiv.symm g = Additive.toMul g := rfl

@[simp] theorem toMultiplicative_isMor_iff {h : Multiplicative X → Z} :
    F.toMultiplicative.IsMor M h ↔ F.IsMor M (fun x ↦ h (Multiplicative.ofAdd x)) := by
  simp only [isMor_iff]
  exact ⟨fun hh g hg ↦ mem_toMultiplicative_iff.mp (hh g hg),
    fun hh g hg ↦ mem_toMultiplicative_iff.mpr (hh g hg)⟩

@[simp] theorem isMor_toMultiplicative_iff {h : Z → Multiplicative X} :
    M.IsMor F.toMultiplicative h ↔ M.IsMor F (fun z ↦ Multiplicative.toAdd (h z)) := by
  simp only [isMor_iff, mem_toMultiplicative_iff]; rfl

@[simp] theorem toMultiplicative_isOpenMor_iff {h : Multiplicative X → Z} :
    F.toMultiplicative.IsOpenMor M h ↔ F.IsOpenMor M (fun x ↦ h (Multiplicative.ofAdd x)) := by
  simp only [isOpenMor_iff, toMultiplicative_isMor_iff, mem_toMultiplicative_iff]
  refine and_congr_right' (forall₂_congr fun f _ ↦ exists_congr fun g ↦ and_congr_right' ?_)
  exact ⟨fun heq ↦ funext fun x ↦ congrFun heq (Multiplicative.ofAdd x),
    fun heq ↦ funext fun x ↦ congrFun heq (Multiplicative.toAdd x)⟩

@[simp] theorem isOpenMor_toMultiplicative_iff {h : Z → Multiplicative X} :
    M.IsOpenMor F.toMultiplicative h ↔ M.IsOpenMor F (fun z ↦ Multiplicative.toAdd (h z)) := by
  simp only [isOpenMor_iff, isMor_toMultiplicative_iff, mem_toMultiplicative_iff]; rfl

@[simp] theorem toMultiplicative_isOpen_iff {O : Set (Multiplicative X)} :
    F.toMultiplicative.IsOpen O ↔ F.IsOpen (Multiplicative.ofAdd ⁻¹' O) :=
  (F.ofAddEquiv.isOpen_preimage_iff (V := O)).symm

@[simp] theorem toMultiplicative_closure (F : BishopTopology X) (C : Set (Multiplicative X)) :
    F.toMultiplicative.closure C =
      Multiplicative.toAdd ⁻¹' F.closure (Multiplicative.ofAdd ⁻¹' C) :=
  (F.ofAddEquiv.symm.preimage_closure_eq (Multiplicative.ofAdd ⁻¹' C)).symm

@[simp] theorem toMultiplicative_isClosed_iff {C : Set (Multiplicative X)} :
    F.toMultiplicative.IsClosed C ↔ F.IsClosed (Multiplicative.ofAdd ⁻¹' C) :=
  (F.ofAddEquiv.isClosed_preimage_iff (D := C)).symm

@[simp] theorem toMultiplicative_fCompl (F : BishopTopology X) (C : Set (Multiplicative X)) :
    F.toMultiplicative.fCompl C =
      Multiplicative.toAdd ⁻¹' F.fCompl (Multiplicative.ofAdd ⁻¹' C) := by
  ext x; simp only [mem_fCompl_iff, mem_preimage, mem_toMultiplicative_iff, Multiplicative.forall]
  rfl

@[simp] theorem toMultiplicative_apart_iff {x y : Multiplicative X} :
    F.toMultiplicative.Apart x y ↔ F.Apart (Multiplicative.toAdd x) (Multiplicative.toAdd y) :=
  (F.ofAddEquiv.symm.apart_iff (x₁ := x) (x₂ := y)).symm

@[simp] theorem toMultiplicative_isSeparating_iff :
    F.toMultiplicative.IsSeparating ↔ F.IsSeparating :=
  F.ofAddEquiv.isSeparating_iff.symm

@[simp] theorem toAdditive_isMor_iff {h : Additive G → Z} :
    K.toAdditive.IsMor M h ↔ K.IsMor M (fun g ↦ h (Additive.ofMul g)) := by
  simp only [isMor_iff]
  exact ⟨fun hh f hf ↦ mem_toAdditive_iff.mp (hh f hf),
    fun hh f hf ↦ mem_toAdditive_iff.mpr (hh f hf)⟩

@[simp] theorem isMor_toAdditive_iff {h : Z → Additive G} :
    M.IsMor K.toAdditive h ↔ M.IsMor K (fun z ↦ Additive.toMul (h z)) := by
  simp only [isMor_iff, mem_toAdditive_iff]; rfl

@[simp] theorem toAdditive_isOpenMor_iff {h : Additive G → Z} :
    K.toAdditive.IsOpenMor M h ↔ K.IsOpenMor M (fun g ↦ h (Additive.ofMul g)) := by
  simp only [isOpenMor_iff, toAdditive_isMor_iff, mem_toAdditive_iff]
  refine and_congr_right' (forall₂_congr fun f _ ↦ exists_congr fun g ↦ and_congr_right' ?_)
  exact ⟨fun heq ↦ funext fun x ↦ congrFun heq (Additive.ofMul x),
    fun heq ↦ funext fun x ↦ congrFun heq (Additive.toMul x)⟩

@[simp] theorem isOpenMor_toAdditive_iff {h : Z → Additive G} :
    M.IsOpenMor K.toAdditive h ↔ M.IsOpenMor K (fun z ↦ Additive.toMul (h z)) := by
  simp only [isOpenMor_iff, isMor_toAdditive_iff, mem_toAdditive_iff]; rfl

@[simp] theorem toAdditive_isOpen_iff {O : Set (Additive G)} :
    K.toAdditive.IsOpen O ↔ K.IsOpen (Additive.ofMul ⁻¹' O) :=
  (K.ofMulEquiv.isOpen_preimage_iff (V := O)).symm

@[simp] theorem toAdditive_closure (K : BishopTopology G) (C : Set (Additive G)) :
    K.toAdditive.closure C = Additive.toMul ⁻¹' K.closure (Additive.ofMul ⁻¹' C) :=
  (K.ofMulEquiv.symm.preimage_closure_eq (Additive.ofMul ⁻¹' C)).symm

@[simp] theorem toAdditive_isClosed_iff {C : Set (Additive G)} :
    K.toAdditive.IsClosed C ↔ K.IsClosed (Additive.ofMul ⁻¹' C) :=
  (K.ofMulEquiv.isClosed_preimage_iff (D := C)).symm

@[simp] theorem toAdditive_fCompl (K : BishopTopology G) (C : Set (Additive G)) :
    K.toAdditive.fCompl C = Additive.toMul ⁻¹' K.fCompl (Additive.ofMul ⁻¹' C) := by
  ext g; simp only [mem_fCompl_iff, mem_preimage, mem_toAdditive_iff, Additive.forall]; rfl

@[simp] theorem toAdditive_apart_iff {x y : Additive G} :
    K.toAdditive.Apart x y ↔ K.Apart (Additive.toMul x) (Additive.toMul y) :=
  (K.ofMulEquiv.symm.apart_iff (x₁ := x) (x₂ := y)).symm

@[simp] theorem toAdditive_isSeparating_iff :
    K.toAdditive.IsSeparating ↔ K.IsSeparating :=
  K.ofMulEquiv.isSeparating_iff.symm

end TypeTagTransport

section TypeTagGroup
variable {X : Type u} {G : Type u}

/-- `F` makes an additive group `X` into an additive Bishop topological group if and only if
`F.toMultiplicative` makes `Multiplicative X` into a multiplicative Bishop topological group. -/
theorem isAddBishopGroup_iff_isBishopGroup_toMultiplicative [AddGroup X]
    {F : BishopTopology X} : IsAddBishopGroup F ↔ IsBishopGroup F.toMultiplicative := by
  let e := F.ofAddEquiv.prodCongr F.ofAddEquiv
  refine ⟨fun ⟨hadd, hneg⟩ ↦ ⟨?_, ?_⟩, fun ⟨hmul, hinv⟩ ↦ ⟨?_, ?_⟩⟩
  · exact isMor_toMultiplicative_iff.mpr (hadd.comp e.symm.isMor)
  · exact isMor_toMultiplicative_iff.mpr (toMultiplicative_isMor_iff.mpr hneg)
  · exact (isMor_toMultiplicative_iff.mp hmul).comp e.isMor
  · exact toMultiplicative_isMor_iff.mp (isMor_toMultiplicative_iff.mp hinv)

/-- `F.toMultiplicative` is a multiplicative Bishop topological group whenever `F` is an additive
Bishop topological group. -/
instance instIsBishopGroupToMultiplicative [AddGroup X] {F : BishopTopology X}
    [IsAddBishopGroup F] : IsBishopGroup F.toMultiplicative :=
  isAddBishopGroup_iff_isBishopGroup_toMultiplicative.mp ‹_›

/-- `F` makes a group `G` into a multiplicative Bishop topological group if and only if
`F.toAdditive` makes `Additive G` into an additive Bishop topological group. -/
theorem isBishopGroup_iff_isAddBishopGroup_toAdditive [Group G] {F : BishopTopology G} :
    IsBishopGroup F ↔ IsAddBishopGroup F.toAdditive := by
  let e := F.ofMulEquiv.prodCongr F.ofMulEquiv
  refine ⟨fun ⟨hmul, hinv⟩ ↦ ⟨?_, ?_⟩, fun ⟨hadd, hneg⟩ ↦ ⟨?_, ?_⟩⟩
  · exact isMor_toAdditive_iff.mpr (hmul.comp e.symm.isMor)
  · exact isMor_toAdditive_iff.mpr (toAdditive_isMor_iff.mpr hinv)
  · exact (isMor_toAdditive_iff.mp hadd).comp e.isMor
  · exact toAdditive_isMor_iff.mp (isMor_toAdditive_iff.mp hneg)

/-- `F.toAdditive` is an additive Bishop topological group whenever `F` is a multiplicative Bishop
topological group. -/
instance instIsAddBishopGroupToAdditive [Group G] {F : BishopTopology G} [IsBishopGroup F] :
    IsAddBishopGroup F.toAdditive :=
  isBishopGroup_iff_isAddBishopGroup_toAdditive.mp ‹_›

end TypeTagGroup

end BishopTopology

/-! ### Bundled Bishop group homomorphisms -/

/-- Bundled multiplicative *Bishop group homomorphism* `(G, F) → (H, K)`: a group homomorphism
`G →* H` whose underlying map is a Bishop morphism from `F` to `K`. -/
structure BishopGroupHom {G : Type u} {H : Type v} [Group G] [Group H]
    (F : BishopTopology G) (K : BishopTopology H) extends G →* H where
  /-- The underlying group homomorphism is a Bishop morphism from `F` to `K`. -/
  isMor' : F.IsMor K toFun

namespace BishopGroupHom
section Basic
variable {G : Type u} {H : Type v} {M : Type w} {N : Type u'}
variable [Group G] [Group H] [Group M] [Group N]
variable {F : BishopTopology G} {K : BishopTopology H} {L : BishopTopology M}
  {P : BishopTopology N}

/-- `FunLike` instance for bundled multiplicative Bishop group homomorphisms. -/
instance instFunLike : FunLike (BishopGroupHom F K) G H where
  coe φ := φ.toMonoidHom
  coe_injective φ ψ h := by cases φ; cases ψ; congr; exact DFunLike.coe_injective h

/-- `MonoidHomClass` instance for `BishopGroupHom F K`. -/
instance instMonoidHomClass : MonoidHomClass (BishopGroupHom F K) G H where
  map_mul φ := φ.map_mul'
  map_one φ := φ.map_one'

@[ext] theorem ext {φ ψ : BishopGroupHom F K} (h : ∀ x : G, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

@[simp] theorem coe_toMonoidHom (φ : BishopGroupHom F K) : ⇑φ.toMonoidHom = ⇑φ := rfl

@[simp] theorem toMonoidHom_apply (φ : BishopGroupHom F K) (x : G) : φ.toMonoidHom x = φ x := rfl

@[simp] theorem coe_mk (f : G →* H) (hf : F.IsMor K f) :
    ⇑(⟨f, hf⟩ : BishopGroupHom F K) = ⇑f := rfl

/-- Every `BishopGroupHom F K` is a Bishop morphism from `F` to `K`. -/
theorem isMor (φ : BishopGroupHom F K) : F.IsMor K φ := φ.isMor'

/-- Forgetful map from `BishopGroupHom F K` to `BishopHom F K`. -/
@[expose]
def toBishopHom (φ : BishopGroupHom F K) : BishopHom F K := ⟨φ, φ.isMor⟩

theorem toBishopHom_def (φ : BishopGroupHom F K) : φ.toBishopHom = ⟨φ, φ.isMor⟩ := rfl

@[simp, grind =] theorem toBishopHom_apply (φ : BishopGroupHom F K) (x : G) :
    φ.toBishopHom x = φ x := rfl

/-- Identity `BishopGroupHom` on `(G, F)`. -/
@[expose]
protected def id (F : BishopTopology G) : BishopGroupHom F F :=
  ⟨MonoidHom.id G, BishopTopology.IsMor.id F⟩

theorem id_def (F : BishopTopology G) :
    BishopGroupHom.id F = ⟨MonoidHom.id G, BishopTopology.IsMor.id F⟩ := rfl

@[simp, grind =] theorem id_apply (F : BishopTopology G) (x : G) :
    BishopGroupHom.id F x = x := rfl

/-- Composition of bundled multiplicative Bishop group homomorphisms. -/
@[expose]
def comp (ψ : BishopGroupHom K L) (φ : BishopGroupHom F K) : BishopGroupHom F L :=
  ⟨ψ.toMonoidHom.comp φ.toMonoidHom, ψ.isMor.comp φ.isMor⟩

theorem comp_def (ψ : BishopGroupHom K L) (φ : BishopGroupHom F K) :
    ψ.comp φ = ⟨ψ.toMonoidHom.comp φ.toMonoidHom, ψ.isMor.comp φ.isMor⟩ := rfl

@[simp, grind =] theorem comp_apply (ψ : BishopGroupHom K L) (φ : BishopGroupHom F K) (x : G) :
    ψ.comp φ x = ψ (φ x) := rfl

@[simp] theorem comp_assoc (ξ : BishopGroupHom L P) (ψ : BishopGroupHom K L)
    (φ : BishopGroupHom F K) : (ξ.comp ψ).comp φ = ξ.comp (ψ.comp φ) := rfl

@[simp] theorem comp_id (φ : BishopGroupHom F K) : φ.comp (BishopGroupHom.id F) = φ :=
  ext fun _ ↦ rfl

@[simp] theorem id_comp (φ : BishopGroupHom F K) : (BishopGroupHom.id K).comp φ = φ :=
  ext fun _ ↦ rfl

/-- Kernel subgroup `{x : G | φ x = 1}` of `φ : BishopGroupHom F K`. -/
@[expose]
def ker (φ : BishopGroupHom F K) : Subgroup G := φ.toMonoidHom.ker

theorem ker_def (φ : BishopGroupHom F K) : φ.ker = φ.toMonoidHom.ker := rfl

@[simp, grind =] theorem mem_ker {φ : BishopGroupHom F K} {x : G} : x ∈ φ.ker ↔ φ x = 1 :=
  Iff.rfl

/-- The kernel subgroup of a `BishopGroupHom` is normal. -/
instance instNormalKer (φ : BishopGroupHom F K) : φ.ker.Normal := φ.toMonoidHom.normal_ker

end Basic
end BishopGroupHom

/-- Bundled additive *Bishop group homomorphism* `(X, F) → (Y, K)`: an additive group homomorphism
`X →+ Y` whose underlying map is a Bishop morphism from `F` to `K`. -/
structure BishopAddGroupHom {X : Type u} {Y : Type v} [AddGroup X] [AddGroup Y]
    (F : BishopTopology X) (K : BishopTopology Y) extends X →+ Y where
  /-- The underlying additive group homomorphism is a Bishop morphism from `F` to `K`. -/
  isMor' : F.IsMor K toFun

namespace BishopAddGroupHom
section Basic
variable {X : Type u} {Y : Type v} {Z : Type w} {W : Type u'}
variable [AddGroup X] [AddGroup Y] [AddGroup Z] [AddGroup W]
variable {F : BishopTopology X} {K : BishopTopology Y} {L : BishopTopology Z}
  {P : BishopTopology W}

/-- `FunLike` instance for bundled additive Bishop group homomorphisms. -/
instance instFunLike : FunLike (BishopAddGroupHom F K) X Y where
  coe φ := φ.toAddMonoidHom
  coe_injective φ ψ h := by cases φ; cases ψ; congr; exact DFunLike.coe_injective h

/-- `AddMonoidHomClass` instance for `BishopAddGroupHom F K`. -/
instance instAddMonoidHomClass : AddMonoidHomClass (BishopAddGroupHom F K) X Y where
  map_add φ := φ.map_add'
  map_zero φ := φ.map_zero'

@[ext] theorem ext {φ ψ : BishopAddGroupHom F K} (h : ∀ x : X, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

@[simp] theorem coe_toAddMonoidHom (φ : BishopAddGroupHom F K) : ⇑φ.toAddMonoidHom = ⇑φ := rfl

@[simp] theorem toAddMonoidHom_apply (φ : BishopAddGroupHom F K) (x : X) :
    φ.toAddMonoidHom x = φ x := rfl

@[simp] theorem coe_mk (f : X →+ Y) (hf : F.IsMor K f) :
    ⇑(⟨f, hf⟩ : BishopAddGroupHom F K) = ⇑f := rfl

/-- Every `BishopAddGroupHom F K` is a Bishop morphism from `F` to `K`. -/
theorem isMor (φ : BishopAddGroupHom F K) : F.IsMor K φ := φ.isMor'

/-- Forgetful map from `BishopAddGroupHom F K` to `BishopHom F K`. -/
@[expose]
def toBishopHom (φ : BishopAddGroupHom F K) : BishopHom F K := ⟨φ, φ.isMor⟩

theorem toBishopHom_def (φ : BishopAddGroupHom F K) : φ.toBishopHom = ⟨φ, φ.isMor⟩ := rfl

@[simp, grind =] theorem toBishopHom_apply (φ : BishopAddGroupHom F K) (x : X) :
    φ.toBishopHom x = φ x := rfl

/-- Identity `BishopAddGroupHom` on `(X, F)`. -/
@[expose]
protected def id (F : BishopTopology X) : BishopAddGroupHom F F :=
  ⟨AddMonoidHom.id X, BishopTopology.IsMor.id F⟩

theorem id_def (F : BishopTopology X) :
    BishopAddGroupHom.id F = ⟨AddMonoidHom.id X, BishopTopology.IsMor.id F⟩ := rfl

@[simp, grind =] theorem id_apply (F : BishopTopology X) (x : X) :
    BishopAddGroupHom.id F x = x := rfl

/-- Composition of bundled additive Bishop group homomorphisms. -/
@[expose]
def comp (ψ : BishopAddGroupHom K L) (φ : BishopAddGroupHom F K) : BishopAddGroupHom F L :=
  ⟨ψ.toAddMonoidHom.comp φ.toAddMonoidHom, ψ.isMor.comp φ.isMor⟩

theorem comp_def (ψ : BishopAddGroupHom K L) (φ : BishopAddGroupHom F K) :
    ψ.comp φ = ⟨ψ.toAddMonoidHom.comp φ.toAddMonoidHom, ψ.isMor.comp φ.isMor⟩ := rfl

@[simp, grind =] theorem comp_apply (ψ : BishopAddGroupHom K L) (φ : BishopAddGroupHom F K)
    (x : X) : ψ.comp φ x = ψ (φ x) := rfl

@[simp] theorem comp_assoc (ξ : BishopAddGroupHom L P) (ψ : BishopAddGroupHom K L)
    (φ : BishopAddGroupHom F K) : (ξ.comp ψ).comp φ = ξ.comp (ψ.comp φ) := rfl

@[simp] theorem comp_id (φ : BishopAddGroupHom F K) : φ.comp (BishopAddGroupHom.id F) = φ :=
  ext fun _ ↦ rfl

@[simp] theorem id_comp (φ : BishopAddGroupHom F K) : (BishopAddGroupHom.id K).comp φ = φ :=
  ext fun _ ↦ rfl

/-- Kernel additive subgroup `{x : X | φ x = 0}` of `φ : BishopAddGroupHom F K`. -/
@[expose]
def ker (φ : BishopAddGroupHom F K) : AddSubgroup X := φ.toAddMonoidHom.ker

theorem ker_def (φ : BishopAddGroupHom F K) : φ.ker = φ.toAddMonoidHom.ker := rfl

@[simp, grind =] theorem mem_ker {φ : BishopAddGroupHom F K} {x : X} : x ∈ φ.ker ↔ φ x = 0 :=
  Iff.rfl

/-- The kernel additive subgroup of a `BishopAddGroupHom` is normal. -/
instance instNormalKer (φ : BishopAddGroupHom F K) : φ.ker.Normal := φ.toAddMonoidHom.normal_ker

/-- Transport `φ : BishopAddGroupHom F K` to
`BishopGroupHom F.toMultiplicative K.toMultiplicative`. -/
@[expose]
def toMultiplicative (φ : BishopAddGroupHom F K) :
    BishopGroupHom F.toMultiplicative K.toMultiplicative where
  toMonoidHom := AddMonoidHom.toMultiplicative φ.toAddMonoidHom
  isMor' := BishopTopology.isMor_toMultiplicative_iff.mpr
    (BishopTopology.toMultiplicative_isMor_iff.mpr φ.isMor)

@[simp, grind =] theorem toMultiplicative_apply (φ : BishopAddGroupHom F K)
    (x : Multiplicative X) :
    φ.toMultiplicative x = Multiplicative.ofAdd (φ (Multiplicative.toAdd x)) := rfl

end Basic
end BishopAddGroupHom

/-! ### Division/subtraction criterion, translations, and cosets -/

namespace BishopTopology

section DivisionCriterion
variable {G : Type u} {X : Type u}

/-- Division criterion: `(G, F)` is a Bishop topological group if and only if `(x, y) ↦ x * y⁻¹`
is a Bishop morphism from `F.prod F` to `F`. -/
theorem isBishopGroup_iff_isMor_div [Group G] {F : BishopTopology G} :
    IsBishopGroup F ↔ (F.prod F).IsMor F (fun p : G × G ↦ p.1 * p.2⁻¹) := by
  refine ⟨fun ⟨hmul, hinv⟩ ↦ hmul.comp ((IsMor.id F).prodMap hinv), fun hdiv ↦ ?_⟩
  have hinv : F.IsMor F Inv.inv := by
    have h1 : (fun y : G ↦ (1 : G) * y⁻¹) = Inv.inv := funext fun y ↦ one_mul y⁻¹
    exact h1 ▸ hdiv.sliceRight 1
  have hmul : (F.prod F).IsMor F (fun p : G × G ↦ p.1 * p.2) := by
    have h2 : (fun p : G × G ↦ p.1 * (p.2⁻¹)⁻¹) = fun p : G × G ↦ p.1 * p.2 :=
      funext fun p ↦ by simp
    exact h2 ▸ hdiv.comp ((IsMor.id F).prodMap hinv)
  exact ⟨hmul, hinv⟩

/-- Subtraction criterion: `(X, F)` is an additive Bishop topological group if and only if
`(x, y) ↦ x - y` is a Bishop morphism from `F.prod F` to `F`. -/
theorem isAddBishopGroup_iff_isMor_sub [AddGroup X] {F : BishopTopology X} :
    IsAddBishopGroup F ↔ (F.prod F).IsMor F (fun p : X × X ↦ p.1 - p.2) := by
  let e := F.ofAddEquiv.prodCongr F.ofAddEquiv
  rw [isAddBishopGroup_iff_isBishopGroup_toMultiplicative, isBishopGroup_iff_isMor_div,
    isMor_toMultiplicative_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcomp := h.comp e.isMor
    simpa only [Function.comp_def, e, BishopEquiv.prodCongr_apply, ofAddEquiv_apply, toAdd_mul,
      toAdd_inv, toAdd_ofAdd, ← sub_eq_add_neg] using hcomp
  · have hcomp := h.comp e.symm.isMor
    simpa only [Function.comp_def, e, BishopEquiv.prodCongr_symm, BishopEquiv.prodCongr_apply,
      ofAddEquiv_symm_apply, toAdd_mul, toAdd_inv, ← sub_eq_add_neg] using hcomp

end DivisionCriterion

section MulTranslationsAndCosets
variable {G : Type u} [Group G]

/-- Group multiplication `(x, y) ↦ x * y` is a Bishop morphism `(F.prod F) → F`. -/
theorem isMor_mul (F : BishopTopology G) [IsBishopGroup F] :
    (F.prod F).IsMor F (fun p : G × G ↦ p.1 * p.2) := IsBishopGroup.isMor_mul

/-- Group inversion `x ↦ x⁻¹` is a Bishop morphism `F → F`. -/
theorem isMor_inv (F : BishopTopology G) [IsBishopGroup F] : F.IsMor F Inv.inv :=
  IsBishopGroup.isMor_inv

/-- Group division `(x, y) ↦ x / y` is a Bishop morphism `(F.prod F) → F`. -/
theorem isMor_div (F : BishopTopology G) [IsBishopGroup F] :
    (F.prod F).IsMor F (fun p : G × G ↦ p.1 / p.2) := by
  have heq : (fun p : G × G ↦ p.1 / p.2) = fun p : G × G ↦ p.1 * p.2⁻¹ :=
    funext fun p ↦ div_eq_mul_inv p.1 p.2
  exact heq ▸ isBishopGroup_iff_isMor_div.mp ‹_›

/-- Left translation `x ↦ g₀ * x` is a Bishop morphism `F → F`. -/
theorem isMor_mulLeft (F : BishopTopology G) [IsBishopGroup F] (g₀ : G) : F.IsMor F (g₀ * ·) :=
  F.isMor_mul.sliceRight g₀

/-- Right translation `x ↦ x * g₀` is a Bishop morphism `F → F`. -/
theorem isMor_mulRight (F : BishopTopology G) [IsBishopGroup F] (g₀ : G) : F.IsMor F (· * g₀) :=
  F.isMor_mul.sliceLeft g₀

/-- Group inversion `x ↦ x⁻¹` as a `BishopEquiv F F`. -/
@[expose]
def invEquiv (F : BishopTopology G) [IsBishopGroup F] : BishopEquiv F F :=
  ⟨Equiv.inv G, F.isMor_inv, F.isMor_inv⟩

theorem invEquiv_def (F : BishopTopology G) [IsBishopGroup F] :
    F.invEquiv = ⟨Equiv.inv G, F.isMor_inv, F.isMor_inv⟩ := rfl

@[simp, grind =] theorem invEquiv_apply (F : BishopTopology G) [IsBishopGroup F] (x : G) :
    F.invEquiv x = x⁻¹ := rfl

@[simp] theorem invEquiv_symm (F : BishopTopology G) [IsBishopGroup F] :
    F.invEquiv.symm = F.invEquiv := rfl

/-- Right-coordinate inversion `(x, y) ↦ (x, y⁻¹)` as a `BishopEquiv (F.prod F) (F.prod F)`. -/
@[expose]
def prodInvRightEquiv (F : BishopTopology G) [IsBishopGroup F] :
    BishopEquiv (F.prod F) (F.prod F) := (BishopEquiv.refl F).prodCongr F.invEquiv

theorem prodInvRightEquiv_def (F : BishopTopology G) [IsBishopGroup F] :
    F.prodInvRightEquiv = (BishopEquiv.refl F).prodCongr F.invEquiv := rfl

@[simp, grind =] theorem prodInvRightEquiv_apply (F : BishopTopology G) [IsBishopGroup F]
    (p : G × G) : F.prodInvRightEquiv p = (p.1, p.2⁻¹) := rfl

@[simp] theorem prodInvRightEquiv_symm (F : BishopTopology G) [IsBishopGroup F] :
    F.prodInvRightEquiv.symm = F.prodInvRightEquiv := rfl

/-- Left translation `x ↦ g₀ * x` as a `BishopEquiv F F`, with inverse `mulLeftEquiv F g₀⁻¹`. -/
@[expose]
def mulLeftEquiv (F : BishopTopology G) [IsBishopGroup F] (g₀ : G) : BishopEquiv F F :=
  ⟨Equiv.mulLeft g₀, F.isMor_mulLeft g₀, F.isMor_mulLeft g₀⁻¹⟩

theorem mulLeftEquiv_def (F : BishopTopology G) [IsBishopGroup F] (g₀ : G) :
    F.mulLeftEquiv g₀ = ⟨Equiv.mulLeft g₀, F.isMor_mulLeft g₀, F.isMor_mulLeft g₀⁻¹⟩ := rfl

@[simp, grind =] theorem mulLeftEquiv_apply (F : BishopTopology G) [IsBishopGroup F] (g₀ x : G) :
    F.mulLeftEquiv g₀ x = g₀ * x := rfl

@[simp] theorem mulLeftEquiv_symm (F : BishopTopology G) [IsBishopGroup F] (g₀ : G) :
    (F.mulLeftEquiv g₀).symm = F.mulLeftEquiv g₀⁻¹ := BishopEquiv.ext fun _ ↦ rfl

/-- Right translation `x ↦ x * g₀` as a `BishopEquiv F F`, with inverse `mulRightEquiv F g₀⁻¹`. -/
@[expose]
def mulRightEquiv (F : BishopTopology G) [IsBishopGroup F] (g₀ : G) : BishopEquiv F F :=
  ⟨Equiv.mulRight g₀, F.isMor_mulRight g₀, F.isMor_mulRight g₀⁻¹⟩

theorem mulRightEquiv_def (F : BishopTopology G) [IsBishopGroup F] (g₀ : G) :
    F.mulRightEquiv g₀ = ⟨Equiv.mulRight g₀, F.isMor_mulRight g₀, F.isMor_mulRight g₀⁻¹⟩ := rfl

@[simp, grind =] theorem mulRightEquiv_apply (F : BishopTopology G) [IsBishopGroup F] (g₀ x : G) :
    F.mulRightEquiv g₀ x = x * g₀ := rfl

@[simp] theorem mulRightEquiv_symm (F : BishopTopology G) [IsBishopGroup F] (g₀ : G) :
    (F.mulRightEquiv g₀).symm = F.mulRightEquiv g₀⁻¹ := BishopEquiv.ext fun _ ↦ rfl

/-- Positive closure commutes with pointwise set inversion: `F.closure C⁻¹ = (F.closure C)⁻¹`. -/
@[simp] theorem closure_inv (F : BishopTopology G) [IsBishopGroup F] (C : Set G) :
    F.closure C⁻¹ = (F.closure C)⁻¹ := (F.invEquiv.preimage_closure_eq C).symm

/-- Positive closure commutes with left coset translation `C ↦ (g₀ * ·) '' C`. -/
theorem closure_image_mulLeft (F : BishopTopology G) [IsBishopGroup F] (g₀ : G) (C : Set G) :
    F.closure ((g₀ * ·) '' C) = (g₀ * ·) '' F.closure C :=
  ((F.mulLeftEquiv g₀).image_closure_eq C).symm

/-- Positive closure commutes with right coset translation `C ↦ (· * g₀) '' C`. -/
theorem closure_image_mulRight (F : BishopTopology G) [IsBishopGroup F] (g₀ : G) (C : Set G) :
    F.closure ((· * g₀) '' C) = (· * g₀) '' F.closure C :=
  ((F.mulRightEquiv g₀).image_closure_eq C).symm

section ImplicitMulGroup
variable {F : BishopTopology G} [IsBishopGroup F]

/-- Pre-composing `f ∈ F` with group inversion preserves membership in `F`. -/
theorem inv_comp_mem {f : G → ℝ} (hf : f ∈ F) : (fun x ↦ f x⁻¹) ∈ F :=
  isMor_iff.mp F.isMor_inv f hf

/-- Pre-composing `f ∈ F` with left translation `x ↦ g₀ * x` preserves membership in `F`. -/
theorem mulLeft_comp_mem {f : G → ℝ} (hf : f ∈ F) (g₀ : G) : (fun x ↦ f (g₀ * x)) ∈ F :=
  isMor_iff.mp (F.isMor_mulLeft g₀) f hf

/-- Pre-composing `f ∈ F` with right translation `x ↦ x * g₀` preserves membership in `F`. -/
theorem mulRight_comp_mem {f : G → ℝ} (hf : f ∈ F) (g₀ : G) : (fun x ↦ f (x * g₀)) ∈ F :=
  isMor_iff.mp (F.isMor_mulRight g₀) f hf

/-- Pointwise inverse of an `F`-closed subset of `G` is `F`-closed. -/
theorem IsClosed.inv {C : Set G} (hC : F.IsClosed C) : F.IsClosed C⁻¹ :=
  F.isMor_inv.isClosed_preimage hC

@[simp] theorem isClosed_inv_iff {C : Set G} : F.IsClosed C⁻¹ ↔ F.IsClosed C :=
  F.invEquiv.isClosed_preimage_iff

/-- Pointwise inverse of an `F`-open subset of `G` is `F`-open. -/
theorem IsOpen.inv {O : Set G} (hO : F.IsOpen O) : F.IsOpen O⁻¹ := F.isMor_inv.isOpen_preimage hO

@[simp] theorem isOpen_inv_iff {O : Set G} : F.IsOpen O⁻¹ ↔ F.IsOpen O :=
  F.invEquiv.isOpen_preimage_iff

/-- Left translates of `F`-closed subsets of `G` are `F`-closed. -/
theorem IsClosed.image_mulLeft {C : Set G} (hC : F.IsClosed C) (g₀ : G) :
    F.IsClosed ((g₀ * ·) '' C) := (F.mulLeftEquiv g₀).isClosed_image_iff.mpr hC

/-- Right translates of `F`-closed subsets of `G` are `F`-closed. -/
theorem IsClosed.image_mulRight {C : Set G} (hC : F.IsClosed C) (g₀ : G) :
    F.IsClosed ((· * g₀) '' C) := (F.mulRightEquiv g₀).isClosed_image_iff.mpr hC

/-- Left translates of `F`-open subsets of `G` are `F`-open. -/
theorem IsOpen.image_mulLeft {O : Set G} (hO : F.IsOpen O) (g₀ : G) :
    F.IsOpen ((g₀ * ·) '' O) := (F.mulLeftEquiv g₀).isOpen_image_iff.mpr hO

/-- Right translates of `F`-open subsets of `G` are `F`-open. -/
theorem IsOpen.image_mulRight {O : Set G} (hO : F.IsOpen O) (g₀ : G) :
    F.IsOpen ((· * g₀) '' O) := (F.mulRightEquiv g₀).isOpen_image_iff.mpr hO

/-- A Bishop topological group `(G, F)` is separating if and only if `{1}` is `F`-closed in `G`. -/
theorem isSeparating_iff_isClosed_one : F.IsSeparating ↔ F.IsClosed ({1} : Set G) := by
  refine ⟨fun hsep ↦ hsep.isClosed_singleton 1, fun h1 ↦ ?_⟩
  refine isSeparating_iff_forall_isClosed_singleton.mpr fun g ↦ ?_
  simpa only [image_singleton, mul_one] using h1.image_mulLeft g

/-- Every `F`-open subgroup of a Bishop topological group `(G, F)` is `F`-closed. -/
theorem isClosed_of_isOpen_subgroup (C : Subgroup G) (hC : F.IsOpen (C : Set G)) :
    F.IsClosed (C : Set G) := by
  rw [isClosed_iff]; intro x hx
  obtain ⟨f, hf, hf1, hfC⟩ := isOpen_iff.mp hC 1 C.one_mem
  have hg : (fun y ↦ f (x⁻¹ * y)) ∈ F := F.mulLeft_comp_mem hf x⁻¹
  have hgx : 0 < (fun y ↦ f (x⁻¹ * y)) x := by simpa only [inv_mul_cancel] using hf1
  obtain ⟨c, hcC, hfc⟩ := mem_closure_iff.mp hx (fun y ↦ f (x⁻¹ * y)) hg hgx
  have hxc : x⁻¹ * c ∈ C := hfC (mem_posSet_iff.mpr hfc)
  have heq : c * (x⁻¹ * c)⁻¹ = x := by simp
  exact heq ▸ C.mul_mem hcC (C.inv_mem hxc)

end ImplicitMulGroup
end MulTranslationsAndCosets

section AddTranslationsAndCosets
variable {X : Type u} [AddGroup X]

/-- Group addition `(x, y) ↦ x + y` is a Bishop morphism `(F.prod F) → F`. -/
theorem isMor_add (F : BishopTopology X) [IsAddBishopGroup F] :
    (F.prod F).IsMor F (fun p : X × X ↦ p.1 + p.2) := IsAddBishopGroup.isMor_add

/-- Group negation `x ↦ -x` is a Bishop morphism `F → F`. -/
theorem isMor_neg (F : BishopTopology X) [IsAddBishopGroup F] : F.IsMor F Neg.neg :=
  IsAddBishopGroup.isMor_neg

/-- Group subtraction `(x, y) ↦ x - y` is a Bishop morphism `(F.prod F) → F`. -/
theorem isMor_sub (F : BishopTopology X) [IsAddBishopGroup F] :
    (F.prod F).IsMor F (fun p : X × X ↦ p.1 - p.2) := isAddBishopGroup_iff_isMor_sub.mp ‹_›

/-- Left translation `x ↦ x₀ + x` is a Bishop morphism `F → F`. -/
theorem isMor_addLeft (F : BishopTopology X) [IsAddBishopGroup F] (x₀ : X) : F.IsMor F (x₀ + ·) :=
  F.isMor_add.sliceRight x₀

/-- Right translation `x ↦ x + x₀` is a Bishop morphism `F → F`. -/
theorem isMor_addRight (F : BishopTopology X) [IsAddBishopGroup F] (x₀ : X) : F.IsMor F (· + x₀) :=
  F.isMor_add.sliceLeft x₀

/-- Group negation `x ↦ -x` as a `BishopEquiv F F`. -/
@[expose]
def negEquiv (F : BishopTopology X) [IsAddBishopGroup F] : BishopEquiv F F :=
  ⟨Equiv.neg X, F.isMor_neg, F.isMor_neg⟩

theorem negEquiv_def (F : BishopTopology X) [IsAddBishopGroup F] :
    F.negEquiv = ⟨Equiv.neg X, F.isMor_neg, F.isMor_neg⟩ := rfl

@[simp, grind =] theorem negEquiv_apply (F : BishopTopology X) [IsAddBishopGroup F] (x : X) :
    F.negEquiv x = -x := rfl

@[simp] theorem negEquiv_symm (F : BishopTopology X) [IsAddBishopGroup F] :
    F.negEquiv.symm = F.negEquiv := rfl

/-- Right-coordinate negation `(x, y) ↦ (x, -y)` as a `BishopEquiv (F.prod F) (F.prod F)`. -/
@[expose]
def prodNegRightEquiv (F : BishopTopology X) [IsAddBishopGroup F] :
    BishopEquiv (F.prod F) (F.prod F) := (BishopEquiv.refl F).prodCongr F.negEquiv

theorem prodNegRightEquiv_def (F : BishopTopology X) [IsAddBishopGroup F] :
    F.prodNegRightEquiv = (BishopEquiv.refl F).prodCongr F.negEquiv := rfl

@[simp, grind =] theorem prodNegRightEquiv_apply (F : BishopTopology X) [IsAddBishopGroup F]
    (p : X × X) : F.prodNegRightEquiv p = (p.1, -p.2) := rfl

@[simp] theorem prodNegRightEquiv_symm (F : BishopTopology X) [IsAddBishopGroup F] :
    F.prodNegRightEquiv.symm = F.prodNegRightEquiv := rfl

/-- Left translation `x ↦ x₀ + x` as a `BishopEquiv F F`, with inverse `addLeftEquiv F (-x₀)`. -/
@[expose]
def addLeftEquiv (F : BishopTopology X) [IsAddBishopGroup F] (x₀ : X) : BishopEquiv F F :=
  ⟨Equiv.addLeft x₀, F.isMor_addLeft x₀, F.isMor_addLeft (-x₀)⟩

theorem addLeftEquiv_def (F : BishopTopology X) [IsAddBishopGroup F] (x₀ : X) :
    F.addLeftEquiv x₀ = ⟨Equiv.addLeft x₀, F.isMor_addLeft x₀, F.isMor_addLeft (-x₀)⟩ := rfl

@[simp, grind =] theorem addLeftEquiv_apply (F : BishopTopology X) [IsAddBishopGroup F]
    (x₀ x : X) : F.addLeftEquiv x₀ x = x₀ + x := rfl

@[simp] theorem addLeftEquiv_symm (F : BishopTopology X) [IsAddBishopGroup F] (x₀ : X) :
    (F.addLeftEquiv x₀).symm = F.addLeftEquiv (-x₀) := BishopEquiv.ext fun _ ↦ rfl

/-- Right translation `x ↦ x + x₀` as a `BishopEquiv F F`, with inverse `addRightEquiv F (-x₀)`. -/
@[expose]
def addRightEquiv (F : BishopTopology X) [IsAddBishopGroup F] (x₀ : X) : BishopEquiv F F :=
  ⟨Equiv.addRight x₀, F.isMor_addRight x₀, F.isMor_addRight (-x₀)⟩

theorem addRightEquiv_def (F : BishopTopology X) [IsAddBishopGroup F] (x₀ : X) :
    F.addRightEquiv x₀ = ⟨Equiv.addRight x₀, F.isMor_addRight x₀, F.isMor_addRight (-x₀)⟩ := rfl

@[simp, grind =] theorem addRightEquiv_apply (F : BishopTopology X) [IsAddBishopGroup F]
    (x₀ x : X) : F.addRightEquiv x₀ x = x + x₀ := rfl

@[simp] theorem addRightEquiv_symm (F : BishopTopology X) [IsAddBishopGroup F] (x₀ : X) :
    (F.addRightEquiv x₀).symm = F.addRightEquiv (-x₀) := BishopEquiv.ext fun _ ↦ rfl

/-- Positive closure commutes with pointwise set negation: `F.closure (-C) = -F.closure C`. -/
@[simp] theorem closure_neg (F : BishopTopology X) [IsAddBishopGroup F] (C : Set X) :
    F.closure (-C) = -F.closure C := (F.negEquiv.preimage_closure_eq C).symm

/-- Positive closure commutes with left additive translation `C ↦ (x₀ + ·) '' C`. -/
theorem closure_image_addLeft (F : BishopTopology X) [IsAddBishopGroup F] (x₀ : X) (C : Set X) :
    F.closure ((x₀ + ·) '' C) = (x₀ + ·) '' F.closure C :=
  ((F.addLeftEquiv x₀).image_closure_eq C).symm

/-- Positive closure commutes with right additive translation `C ↦ (· + x₀) '' C`. -/
theorem closure_image_addRight (F : BishopTopology X) [IsAddBishopGroup F] (x₀ : X) (C : Set X) :
    F.closure ((· + x₀) '' C) = (· + x₀) '' F.closure C :=
  ((F.addRightEquiv x₀).image_closure_eq C).symm

section ImplicitAddGroup
variable {F : BishopTopology X} [IsAddBishopGroup F]

/-- Pre-composing `f ∈ F` with negation preserves membership in `F`. -/
theorem neg_comp_mem {f : X → ℝ} (hf : f ∈ F) : (fun x ↦ f (-x)) ∈ F :=
  isMor_iff.mp F.isMor_neg f hf

/-- Pre-composing `f ∈ F` with left translation `x ↦ x₀ + x` preserves membership in `F`. -/
theorem addLeft_comp_mem {f : X → ℝ} (hf : f ∈ F) (x₀ : X) : (fun x ↦ f (x₀ + x)) ∈ F :=
  isMor_iff.mp (F.isMor_addLeft x₀) f hf

/-- Pre-composing `f ∈ F` with right translation `x ↦ x + x₀` preserves membership in `F`. -/
theorem addRight_comp_mem {f : X → ℝ} (hf : f ∈ F) (x₀ : X) : (fun x ↦ f (x + x₀)) ∈ F :=
  isMor_iff.mp (F.isMor_addRight x₀) f hf

/-- Pointwise negation of an `F`-closed subset of `X` is `F`-closed. -/
theorem IsClosed.neg {C : Set X} (hC : F.IsClosed C) : F.IsClosed (-C) :=
  F.isMor_neg.isClosed_preimage hC

@[simp] theorem isClosed_neg_iff {C : Set X} : F.IsClosed (-C) ↔ F.IsClosed C :=
  F.negEquiv.isClosed_preimage_iff

/-- Pointwise negation of an `F`-open subset of `X` is `F`-open. -/
theorem IsOpen.neg {O : Set X} (hO : F.IsOpen O) : F.IsOpen (-O) := F.isMor_neg.isOpen_preimage hO

@[simp] theorem isOpen_neg_iff {O : Set X} : F.IsOpen (-O) ↔ F.IsOpen O :=
  F.negEquiv.isOpen_preimage_iff

/-- Left translates of `F`-closed subsets of `X` are `F`-closed. -/
theorem IsClosed.image_addLeft {C : Set X} (hC : F.IsClosed C) (x₀ : X) :
    F.IsClosed ((x₀ + ·) '' C) := (F.addLeftEquiv x₀).isClosed_image_iff.mpr hC

/-- Right translates of `F`-closed subsets of `X` are `F`-closed. -/
theorem IsClosed.image_addRight {C : Set X} (hC : F.IsClosed C) (x₀ : X) :
    F.IsClosed ((· + x₀) '' C) := (F.addRightEquiv x₀).isClosed_image_iff.mpr hC

/-- Left translates of `F`-open subsets of `X` are `F`-open. -/
theorem IsOpen.image_addLeft {O : Set X} (hO : F.IsOpen O) (x₀ : X) :
    F.IsOpen ((x₀ + ·) '' O) := (F.addLeftEquiv x₀).isOpen_image_iff.mpr hO

/-- Right translates of `F`-open subsets of `X` are `F`-open. -/
theorem IsOpen.image_addRight {O : Set X} (hO : F.IsOpen O) (x₀ : X) :
    F.IsOpen ((· + x₀) '' O) := (F.addRightEquiv x₀).isOpen_image_iff.mpr hO

/-- An additive Bishop topological group `(X, F)` is separating iff `{0}` is `F`-closed in `X`. -/
theorem isSeparating_iff_isClosed_zero : F.IsSeparating ↔ F.IsClosed ({0} : Set X) := by
  rw [← F.toMultiplicative_isSeparating_iff, F.toMultiplicative.isSeparating_iff_isClosed_one,
    toMultiplicative_isClosed_iff]
  rfl

/-- Every `F`-open additive subgroup of `(X, F)` is `F`-closed. -/
theorem isClosed_of_isOpen_addSubgroup (C : AddSubgroup X) (hC : F.IsOpen (C : Set X)) :
    F.IsClosed (C : Set X) := by
  let Cm : Subgroup (Multiplicative X) :=
    { carrier := Multiplicative.toAdd ⁻¹' (C : Set X)
      one_mem' := C.zero_mem
      mul_mem' := C.add_mem
      inv_mem' := C.neg_mem }
  have hOpen : F.toMultiplicative.IsOpen (Cm : Set (Multiplicative X)) :=
    toMultiplicative_isOpen_iff.mpr hC
  exact toMultiplicative_isClosed_iff.mp (F.toMultiplicative.isClosed_of_isOpen_subgroup Cm hOpen)

end ImplicitAddGroup
end AddTranslationsAndCosets

end BishopTopology

/-! ### Pointwise group structure on `BishopHom` and homomorphism subgroups -/

namespace BishopHom

section MulGroup
variable {Y : Type u} {G : Type v} {M : BishopTopology Y} {F : BishopTopology G}

/-- Constant identity morphism `1 : BishopHom M F`. -/
instance instOne [Group G] : One (BishopHom M F) := ⟨const M F 1⟩

@[simp, grind =] theorem one_apply [Group G] (y : Y) : (1 : BishopHom M F) y = 1 := rfl

/-- Pointwise multiplication of Bishop morphisms into a Bishop topological group. -/
instance instMul [Group G] [IsBishopGroup F] : Mul (BishopHom M F) where
  mul h₁ h₂ := ⟨fun y ↦ h₁ y * h₂ y,
    F.isMor_mul.comp (BishopTopology.isMor_prodMk_iff.mpr ⟨h₁.isMor, h₂.isMor⟩)⟩

@[simp, grind =] theorem mul_apply [Group G] [IsBishopGroup F] (h₁ h₂ : BishopHom M F) (y : Y) :
    (h₁ * h₂) y = h₁ y * h₂ y := rfl

/-- Pointwise inversion of Bishop morphisms into a Bishop topological group. -/
instance instInv [Group G] [IsBishopGroup F] : Inv (BishopHom M F) where
  inv h := ⟨fun y ↦ (h y)⁻¹, F.isMor_inv.comp h.isMor⟩

@[simp, grind =] theorem inv_apply [Group G] [IsBishopGroup F] (h : BishopHom M F) (y : Y) :
    h⁻¹ y = (h y)⁻¹ := rfl

/-- Pointwise division of Bishop morphisms into a Bishop topological group. -/
instance instDiv [Group G] [IsBishopGroup F] : Div (BishopHom M F) where
  div h₁ h₂ := ⟨fun y ↦ h₁ y / h₂ y,
    F.isMor_div.comp (BishopTopology.isMor_prodMk_iff.mpr ⟨h₁.isMor, h₂.isMor⟩)⟩

@[simp, grind =] theorem div_apply [Group G] [IsBishopGroup F] (h₁ h₂ : BishopHom M F) (y : Y) :
    (h₁ / h₂) y = h₁ y / h₂ y := rfl

/-- Pointwise group structure on `BishopHom M F` when `(G, F)` is a Bishop topological group. -/
instance instGroup [Group G] [IsBishopGroup F] : Group (BishopHom M F) where
  mul_assoc _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  one_mul _ := ext fun _ ↦ one_mul _
  mul_one _ := ext fun _ ↦ mul_one _
  inv_mul_cancel _ := ext fun _ ↦ inv_mul_cancel _
  div_eq_mul_inv _ _ := ext fun _ ↦ div_eq_mul_inv _ _

/-- Pointwise commutative group structure on `BishopHom M F` when `G` is commutative. -/
instance instCommGroup [CommGroup G] [IsBishopGroup F] : CommGroup (BishopHom M F) where
  mul_comm _ _ := ext fun _ ↦ mul_comm _ _

/-- When `Y` is a group and `(G, F)` is a commutative Bishop topological group, the multiplicative
homomorphisms in `BishopHom M F` form a subgroup. -/
@[expose]
def homSubgroup (M : BishopTopology Y) (F : BishopTopology G) [Group Y] [CommGroup G]
    [IsBishopGroup F] : Subgroup (BishopHom M F) where
  carrier := {h : BishopHom M F | ∀ y₁ y₂ : Y, h (y₁ * y₂) = h y₁ * h y₂}
  one_mem' _ _ := (mul_one 1).symm
  mul_mem' {h₁ h₂} hh₁ hh₂ y₁ y₂ := by
    simp only [mul_apply, hh₁ y₁ y₂, hh₂ y₁ y₂, mul_mul_mul_comm]
  inv_mem' {h} hh y₁ y₂ := by
    simp only [inv_apply, hh y₁ y₂, mul_inv_rev, mul_comm]

@[grind =] theorem mem_homSubgroup_iff [Group Y] [CommGroup G] [IsBishopGroup F]
    {h : BishopHom M F} :
    h ∈ homSubgroup M F ↔ ∀ y₁ y₂ : Y, h (y₁ * y₂) = h y₁ * h y₂ := Iff.rfl

theorem mem_homSubgroup_iff_exists_bishopGroupHom [Group Y] [CommGroup G] [IsBishopGroup F]
    {h : BishopHom M F} :
    h ∈ homSubgroup M F ↔ ∃ φ : BishopGroupHom M F, φ.toBishopHom = h := by
  refine ⟨fun hh ↦ ⟨⟨MonoidHom.mk' h hh, h.isMor⟩, ext fun _ ↦ rfl⟩, ?_⟩
  rintro ⟨φ, rfl⟩ y₁ y₂; exact map_mul φ y₁ y₂

end MulGroup

section AddGroup
variable {Y : Type u} {X : Type v} {M : BishopTopology Y} {F : BishopTopology X}

/-- Constant zero morphism `0 : BishopHom M F`. -/
instance instZero [AddGroup X] : Zero (BishopHom M F) := ⟨const M F 0⟩

@[simp, grind =] theorem zero_apply [AddGroup X] (y : Y) : (0 : BishopHom M F) y = 0 := rfl

/-- Pointwise addition of Bishop morphisms into an additive Bishop topological group. -/
instance instAdd [AddGroup X] [IsAddBishopGroup F] : Add (BishopHom M F) where
  add h₁ h₂ := ⟨fun y ↦ h₁ y + h₂ y,
    F.isMor_add.comp (BishopTopology.isMor_prodMk_iff.mpr ⟨h₁.isMor, h₂.isMor⟩)⟩

@[simp, grind =] theorem add_apply [AddGroup X] [IsAddBishopGroup F] (h₁ h₂ : BishopHom M F)
    (y : Y) : (h₁ + h₂) y = h₁ y + h₂ y := rfl

/-- Pointwise negation of Bishop morphisms into an additive Bishop topological group. -/
instance instNeg [AddGroup X] [IsAddBishopGroup F] : Neg (BishopHom M F) where
  neg h := ⟨fun y ↦ -h y, F.isMor_neg.comp h.isMor⟩

@[simp, grind =] theorem neg_apply [AddGroup X] [IsAddBishopGroup F] (h : BishopHom M F) (y : Y) :
    (-h) y = -h y := rfl

/-- Pointwise subtraction of Bishop morphisms into an additive Bishop topological group. -/
instance instSub [AddGroup X] [IsAddBishopGroup F] : Sub (BishopHom M F) where
  sub h₁ h₂ := ⟨fun y ↦ h₁ y - h₂ y,
    F.isMor_sub.comp (BishopTopology.isMor_prodMk_iff.mpr ⟨h₁.isMor, h₂.isMor⟩)⟩

@[simp, grind =] theorem sub_apply [AddGroup X] [IsAddBishopGroup F] (h₁ h₂ : BishopHom M F)
    (y : Y) : (h₁ - h₂) y = h₁ y - h₂ y := rfl

/-- Pointwise additive group structure on `BishopHom M F` when `(X, F)` is an additive Bishop
topological group. -/
instance instAddGroup [AddGroup X] [IsAddBishopGroup F] : AddGroup (BishopHom M F) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Pointwise commutative additive group structure on `BishopHom M F` when `X` is commutative. -/
instance instAddCommGroup [AddCommGroup X] [IsAddBishopGroup F] : AddCommGroup (BishopHom M F) where
  add_comm _ _ := ext fun _ ↦ add_comm _ _

/-- When `Y` is an additive group and `(X, F)` is a commutative additive Bishop topological group,
the additive homomorphisms in `BishopHom M F` form an additive subgroup. -/
@[expose]
def addHomSubgroup (M : BishopTopology Y) (F : BishopTopology X) [AddGroup Y] [AddCommGroup X]
    [IsAddBishopGroup F] : AddSubgroup (BishopHom M F) where
  carrier := {h : BishopHom M F | ∀ y₁ y₂ : Y, h (y₁ + y₂) = h y₁ + h y₂}
  zero_mem' _ _ := (add_zero 0).symm
  add_mem' {h₁ h₂} hh₁ hh₂ y₁ y₂ := by
    simp only [add_apply, hh₁ y₁ y₂, hh₂ y₁ y₂, add_add_add_comm]
  neg_mem' {h} hh y₁ y₂ := by
    simp only [neg_apply, hh y₁ y₂, neg_add_rev, add_comm]

@[grind =] theorem mem_addHomSubgroup_iff [AddGroup Y] [AddCommGroup X] [IsAddBishopGroup F]
    {h : BishopHom M F} :
    h ∈ addHomSubgroup M F ↔ ∀ y₁ y₂ : Y, h (y₁ + y₂) = h y₁ + h y₂ := Iff.rfl

theorem mem_addHomSubgroup_iff_exists_bishopAddGroupHom [AddGroup Y] [AddCommGroup X]
    [IsAddBishopGroup F] {h : BishopHom M F} :
    h ∈ addHomSubgroup M F ↔ ∃ φ : BishopAddGroupHom M F, φ.toBishopHom = h := by
  refine ⟨fun hh ↦ ⟨⟨AddMonoidHom.mk' h hh, h.isMor⟩, ext fun _ ↦ rfl⟩, ?_⟩
  rintro ⟨φ, rfl⟩ y₁ y₂; exact map_add φ y₁ y₂

end AddGroup

end BishopHom

/-! ### Products, trivial, finite-discrete, and Euclidean Bishop topological groups -/

namespace BishopTopology

section Products
variable {G : Type u} {H : Type v} {X : Type u} {Y : Type v}

/-- Binary product of multiplicative Bishop topological groups is a Bishop topological group. -/
instance instIsBishopGroupProd [Group G] [Group H] {F : BishopTopology G} {K : BishopTopology H}
    [IsBishopGroup F] [IsBishopGroup K] : IsBishopGroup (F.prod K) where
  isMor_mul := isMor_prodMk_iff.mpr
    ⟨F.isMor_mul.comp (isMor_prodMk_iff.mpr
      ⟨(isMor_fst F K).comp (isMor_fst _ _), (isMor_fst F K).comp (isMor_snd _ _)⟩),
     K.isMor_mul.comp (isMor_prodMk_iff.mpr
      ⟨(isMor_snd F K).comp (isMor_fst _ _), (isMor_snd F K).comp (isMor_snd _ _)⟩)⟩
  isMor_inv := F.isMor_inv.prodMap K.isMor_inv

/-- Binary product of additive Bishop topological groups is an additive Bishop topological group. -/
instance instIsAddBishopGroupProd [AddGroup X] [AddGroup Y] {F : BishopTopology X}
    {K : BishopTopology Y} [IsAddBishopGroup F] [IsAddBishopGroup K] :
    IsAddBishopGroup (F.prod K) where
  isMor_add := isMor_prodMk_iff.mpr
    ⟨F.isMor_add.comp (isMor_prodMk_iff.mpr
      ⟨(isMor_fst F K).comp (isMor_fst _ _), (isMor_fst F K).comp (isMor_snd _ _)⟩),
     K.isMor_add.comp (isMor_prodMk_iff.mpr
      ⟨(isMor_snd F K).comp (isMor_fst _ _), (isMor_snd F K).comp (isMor_snd _ _)⟩)⟩
  isMor_neg := F.isMor_neg.prodMap K.isMor_neg

end Products

end BishopTopology

namespace BishopGroupHom
section Products
variable {G : Type u} {H : Type v} {Z : Type w} [Group G] [Group H] [Group Z]
variable {F : BishopTopology G} {K : BishopTopology H} {L : BishopTopology Z}

/-- First projection `G × H → G` as a bundled `BishopGroupHom`. -/
@[expose]
def fst (F : BishopTopology G) (K : BishopTopology H) : BishopGroupHom (F.prod K) F :=
  ⟨MonoidHom.fst G H, BishopTopology.isMor_fst F K⟩

theorem fst_def (F : BishopTopology G) (K : BishopTopology H) :
    fst F K = ⟨MonoidHom.fst G H, BishopTopology.isMor_fst F K⟩ := rfl

@[simp, grind =] theorem fst_apply (F : BishopTopology G) (K : BishopTopology H) (p : G × H) :
    fst F K p = p.1 := rfl

/-- Second projection `G × H → H` as a bundled `BishopGroupHom`. -/
@[expose]
def snd (F : BishopTopology G) (K : BishopTopology H) : BishopGroupHom (F.prod K) K :=
  ⟨MonoidHom.snd G H, BishopTopology.isMor_snd F K⟩

theorem snd_def (F : BishopTopology G) (K : BishopTopology H) :
    snd F K = ⟨MonoidHom.snd G H, BishopTopology.isMor_snd F K⟩ := rfl

@[simp, grind =] theorem snd_apply (F : BishopTopology G) (K : BishopTopology H) (p : G × H) :
    snd F K p = p.2 := rfl

/-- Universal pairing of `φ : BishopGroupHom L F` and `ψ : BishopGroupHom L K`. -/
@[expose]
def prodMk (φ : BishopGroupHom L F) (ψ : BishopGroupHom L K) : BishopGroupHom L (F.prod K) :=
  ⟨φ.toMonoidHom.prod ψ.toMonoidHom, BishopTopology.isMor_prodMk_iff.mpr ⟨φ.isMor, ψ.isMor⟩⟩

theorem prodMk_def (φ : BishopGroupHom L F) (ψ : BishopGroupHom L K) :
    prodMk φ ψ = ⟨φ.toMonoidHom.prod ψ.toMonoidHom,
      BishopTopology.isMor_prodMk_iff.mpr ⟨φ.isMor, ψ.isMor⟩⟩ := rfl

@[simp, grind =] theorem prodMk_apply (φ : BishopGroupHom L F) (ψ : BishopGroupHom L K) (z : Z) :
    prodMk φ ψ z = (φ z, ψ z) := rfl

@[simp] theorem fst_comp_prodMk (φ : BishopGroupHom L F) (ψ : BishopGroupHom L K) :
    (fst F K).comp (prodMk φ ψ) = φ := ext fun _ ↦ rfl

@[simp] theorem snd_comp_prodMk (φ : BishopGroupHom L F) (ψ : BishopGroupHom L K) :
    (snd F K).comp (prodMk φ ψ) = ψ := ext fun _ ↦ rfl

@[simp] theorem prodMk_fst_snd (Φ : BishopGroupHom L (F.prod K)) :
    prodMk ((fst F K).comp Φ) ((snd F K).comp Φ) = Φ := ext fun _ ↦ Prod.ext rfl rfl

end Products
end BishopGroupHom

namespace BishopAddGroupHom
section Products
variable {X : Type u} {Y : Type v} {Z : Type w} [AddGroup X] [AddGroup Y] [AddGroup Z]
variable {F : BishopTopology X} {K : BishopTopology Y} {L : BishopTopology Z}

/-- First projection `X × Y → X` as a bundled `BishopAddGroupHom`. -/
@[expose]
def fst (F : BishopTopology X) (K : BishopTopology Y) : BishopAddGroupHom (F.prod K) F :=
  ⟨AddMonoidHom.fst X Y, BishopTopology.isMor_fst F K⟩

theorem fst_def (F : BishopTopology X) (K : BishopTopology Y) :
    fst F K = ⟨AddMonoidHom.fst X Y, BishopTopology.isMor_fst F K⟩ := rfl

@[simp, grind =] theorem fst_apply (F : BishopTopology X) (K : BishopTopology Y) (p : X × Y) :
    fst F K p = p.1 := rfl

/-- Second projection `X × Y → Y` as a bundled `BishopAddGroupHom`. -/
@[expose]
def snd (F : BishopTopology X) (K : BishopTopology Y) : BishopAddGroupHom (F.prod K) K :=
  ⟨AddMonoidHom.snd X Y, BishopTopology.isMor_snd F K⟩

theorem snd_def (F : BishopTopology X) (K : BishopTopology Y) :
    snd F K = ⟨AddMonoidHom.snd X Y, BishopTopology.isMor_snd F K⟩ := rfl

@[simp, grind =] theorem snd_apply (F : BishopTopology X) (K : BishopTopology Y) (p : X × Y) :
    snd F K p = p.2 := rfl

/-- Universal pairing of `φ : BishopAddGroupHom L F` and `ψ : BishopAddGroupHom L K`. -/
@[expose]
def prodMk (φ : BishopAddGroupHom L F) (ψ : BishopAddGroupHom L K) :
    BishopAddGroupHom L (F.prod K) :=
  ⟨φ.toAddMonoidHom.prod ψ.toAddMonoidHom,
    BishopTopology.isMor_prodMk_iff.mpr ⟨φ.isMor, ψ.isMor⟩⟩

theorem prodMk_def (φ : BishopAddGroupHom L F) (ψ : BishopAddGroupHom L K) :
    prodMk φ ψ = ⟨φ.toAddMonoidHom.prod ψ.toAddMonoidHom,
      BishopTopology.isMor_prodMk_iff.mpr ⟨φ.isMor, ψ.isMor⟩⟩ := rfl

@[simp, grind =] theorem prodMk_apply (φ : BishopAddGroupHom L F) (ψ : BishopAddGroupHom L K)
    (z : Z) : prodMk φ ψ z = (φ z, ψ z) := rfl

@[simp] theorem fst_comp_prodMk (φ : BishopAddGroupHom L F) (ψ : BishopAddGroupHom L K) :
    (fst F K).comp (prodMk φ ψ) = φ := ext fun _ ↦ rfl

@[simp] theorem snd_comp_prodMk (φ : BishopAddGroupHom L F) (ψ : BishopAddGroupHom L K) :
    (snd F K).comp (prodMk φ ψ) = ψ := ext fun _ ↦ rfl

@[simp] theorem prodMk_fst_snd (Φ : BishopAddGroupHom L (F.prod K)) :
    prodMk ((fst F K).comp Φ) ((snd F K).comp Φ) = Φ := ext fun _ ↦ Prod.ext rfl rfl

end Products
end BishopAddGroupHom

namespace BishopTopology

section ProductUniversalAndExamples
variable {G : Type u} {H : Type v} {Z : Type w} {X : Type u} {Y : Type v}

/-- Universal property of products for multiplicative Bishop group homomorphisms: a map
`ψ : Z → G × H` lifts to `BishopGroupHom L (F.prod K)` if and only if its two coordinate
compositions lift to `BishopGroupHom L F` and `BishopGroupHom L K`. -/
theorem isBishopGroupHom_prod_iff [Group G] [Group H] [Group Z] {F : BishopTopology G}
    {K : BishopTopology H} {L : BishopTopology Z} {ψ : Z → G × H} :
    (∃ Φ : BishopGroupHom L (F.prod K), ⇑Φ = ψ) ↔
      (∃ φ₁ : BishopGroupHom L F, ⇑φ₁ = Prod.fst ∘ ψ) ∧
        (∃ φ₂ : BishopGroupHom L K, ⇑φ₂ = Prod.snd ∘ ψ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Φ, rfl⟩
    exact ⟨⟨(BishopGroupHom.fst F K).comp Φ, rfl⟩, ⟨(BishopGroupHom.snd F K).comp Φ, rfl⟩⟩
  · rintro ⟨⟨φ₁, h₁⟩, ⟨φ₂, h₂⟩⟩
    exact ⟨BishopGroupHom.prodMk φ₁ φ₂, funext fun z ↦ Prod.ext (congrFun h₁ z) (congrFun h₂ z)⟩

/-- Universal property of products for additive Bishop group homomorphisms. -/
theorem isAddBishopGroupHom_prod_iff [AddGroup X] [AddGroup Y] [AddGroup Z]
    {F : BishopTopology X} {K : BishopTopology Y} {L : BishopTopology Z} {ψ : Z → X × Y} :
    (∃ Φ : BishopAddGroupHom L (F.prod K), ⇑Φ = ψ) ↔
      (∃ φ₁ : BishopAddGroupHom L F, ⇑φ₁ = Prod.fst ∘ ψ) ∧
        (∃ φ₂ : BishopAddGroupHom L K, ⇑φ₂ = Prod.snd ∘ ψ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Φ, rfl⟩
    exact ⟨⟨(BishopAddGroupHom.fst F K).comp Φ, rfl⟩, ⟨(BishopAddGroupHom.snd F K).comp Φ, rfl⟩⟩
  · rintro ⟨⟨φ₁, h₁⟩, ⟨φ₂, h₂⟩⟩
    exact ⟨BishopAddGroupHom.prodMk φ₁ φ₂, funext fun z ↦ Prod.ext (congrFun h₁ z) (congrFun h₂ z)⟩

@[simp] theorem isMor_const_right (F : BishopTopology X) (h : X → Y) : F.IsMor (const Y) h := by
  rw [← generate_empty, isMor_generate_iff]; rintro _ ⟨⟩

@[simp] theorem isMor_top_left (F : BishopTopology Y) (h : X → Y) : (top X).IsMor F h :=
  isMor_iff.mpr fun _ _ ↦ mem_top _

/-- Every group equipped with the trivial Bishop topology `const G` is a Bishop topological
group. -/
instance instIsBishopGroupConst [Group G] : IsBishopGroup (const G) where
  isMor_mul := isMor_const_right _ _
  isMor_inv := isMor_const_right _ _

/-- Every additive group equipped with the trivial Bishop topology `const X` is an additive Bishop
topological group. -/
instance instIsAddBishopGroupConst [AddGroup X] : IsAddBishopGroup (const X) where
  isMor_add := isMor_const_right _ _
  isMor_neg := isMor_const_right _ _

/-- On finite types `X` and `Y`, the product of the discrete Bishop topologies `top X` and `top Y`
is the discrete Bishop topology `top (X × Y)`. -/
theorem top_prod_top_of_finite (X : Type u) (Y : Type v) [Finite X] [Finite Y] :
    (top X).prod (top Y) = top (X × Y) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  refine le_antisymm le_top fun h _ ↦ ?_
  let δ : X × Y → X × Y → ℝ := fun p ↦
    ((fun x : X ↦ if x = p.1 then (1 : ℝ) else 0) ∘ Prod.fst) *
      ((fun y : Y ↦ if y = p.2 then (1 : ℝ) else 0) ∘ Prod.snd)
  have hδ : ∀ p : X × Y, h p • δ p ∈ ((top X).prod (top Y)).toSubalgebra := fun p ↦
    mem_toSubalgebra.mpr (((top X).prod (top Y)).smul_mem (h p)
      (((top X).prod (top Y)).mul_mem (comp_fst_mem_prod (mem_top _))
        (comp_snd_mem_prod (mem_top _))))
  have hsum : (∑ p : X × Y, h p • δ p) ∈ (top X).prod (top Y) :=
    mem_toSubalgebra.mp (((top X).prod (top Y)).toSubalgebra.sum_mem fun p _ ↦ hδ p)
  have heq : (∑ p : X × Y, h p • δ p) = h := by
    ext q
    rw [Finset.sum_apply]
    refine (Finset.sum_eq_single q (fun p _ hpq ↦ ?_)
      (fun hq ↦ absurd (Finset.mem_univ q) hq)).trans ?_
    · simp only [Pi.smul_apply, Pi.mul_apply, Function.comp_apply, δ, smul_eq_mul]
      rcases not_and_or.mp (mt (fun hp : q.1 = p.1 ∧ q.2 = p.2 ↦
        Prod.ext hp.1.symm hp.2.symm) hpq) with h1 | h2
      · simp [h1]
      · simp [h2]
    · simp [δ]
  exact heq ▸ hsum

/-- Every finite group equipped with the discrete Bishop topology `top G` is a Bishop topological
group. -/
instance instIsBishopGroupTop [Group G] [Finite G] : IsBishopGroup (top G) where
  isMor_mul := by rw [top_prod_top_of_finite G G]; exact isMor_top_left _ _
  isMor_inv := isMor_top_left _ _

/-- Every finite additive group equipped with the discrete Bishop topology `top X` is an additive
Bishop topological group. -/
instance instIsAddBishopGroupTop [AddGroup X] [Finite X] : IsAddBishopGroup (top X) where
  isMor_add := by rw [top_prod_top_of_finite X X]; exact isMor_top_left _ _
  isMor_neg := isMor_top_left _ _

/-- The Euclidean real line `(ℝ, +, bicReal)` is an additive Bishop topological group. -/
instance instIsAddBishopGroupBicReal : IsAddBishopGroup bicReal where
  isMor_add := by
    rw [isMor_bicReal_iff]
    exact (bicReal.prod bicReal).add_mem
      (comp_fst_mem_prod (mem_bicReal_iff_continuous.mpr continuous_id))
      (comp_snd_mem_prod (mem_bicReal_iff_continuous.mpr continuous_id))
  isMor_neg := isMor_bicReal_iff.mpr (mem_bicReal_iff_continuous.mpr continuous_neg)

end ProductUniversalAndExamples

end BishopTopology

namespace BishopAddGroupHom

/-- Scalar multiplication `x ↦ a * x` on `ℝ` as an additive Bishop group endomorphism of
`(ℝ, bicReal)`. -/
@[expose]
def smulReal (a : ℝ) : BishopAddGroupHom BishopTopology.bicReal BishopTopology.bicReal where
  toAddMonoidHom := AddMonoidHom.mk' (fun x : ℝ ↦ a * x) (mul_add a)
  isMor' := BishopTopology.isMor_bicReal_iff.mpr
    (BishopTopology.mem_bicReal_iff_continuous.mpr (continuous_const.mul continuous_id))

theorem smulReal_def (a : ℝ) :
    smulReal a =
      ⟨AddMonoidHom.mk' (fun x : ℝ ↦ a * x) (mul_add a),
        BishopTopology.isMor_bicReal_iff.mpr
          (BishopTopology.mem_bicReal_iff_continuous.mpr (continuous_const.mul continuous_id))⟩ :=
  rfl

@[simp, grind =] theorem smulReal_apply (a x : ℝ) : smulReal a x = a * x := rfl

/-- Every additive Bishop group endomorphism `φ` of `(ℝ, bicReal)` equals `smulReal (φ 1)`. -/
theorem eq_smulReal_apply_one
    (φ : BishopAddGroupHom BishopTopology.bicReal BishopTopology.bicReal) :
    φ = smulReal (φ 1) := by
  have hcont₁ : Continuous φ :=
    BishopTopology.mem_bicReal_iff_continuous.mp
      (BishopTopology.isMor_bicReal_iff.mp φ.isMor)
  have hcont₂ : Continuous (fun x : ℝ ↦ φ 1 * x) := continuous_const.mul continuous_id
  have hrat : (⇑φ ∘ ((↑) : ℚ → ℝ)) = ((fun x : ℝ ↦ φ 1 * x) ∘ ((↑) : ℚ → ℝ)) := by
    ext q
    simp only [Function.comp_apply]
    have hq : φ (q : ℝ) = (q : ℝ) • φ 1 := by
      simpa only [smul_eq_mul, mul_one] using map_ratCast_smul φ ℝ ℝ q (1 : ℝ)
    rw [hq, smul_eq_mul, mul_comm]
  have hfun := DenseRange.equalizer (Rat.denseRange_cast (𝕜 := ℝ)) hcont₁ hcont₂ hrat
  exact ext (congrFun hfun)

end BishopAddGroupHom

namespace BishopTopology

/-- Classification of additive Bishop group endomorphisms of `(ℝ, bicReal)`: a map `h : ℝ → ℝ`
lifts to `BishopAddGroupHom bicReal bicReal` if and only if `h` is of the form `x ↦ a * x`. -/
theorem isAddBishopGroupHom_bicReal_iff {h : ℝ → ℝ} :
    (∃ φ : BishopAddGroupHom bicReal bicReal, ⇑φ = h) ↔ ∃ a : ℝ, ∀ x : ℝ, h x = a * x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, rfl⟩
    refine ⟨φ 1, fun x ↦ ?_⟩
    conv_lhs => rw [φ.eq_smulReal_apply_one]
    rfl
  · rintro ⟨a, ha⟩
    exact ⟨BishopAddGroupHom.smulReal a, funext fun x ↦ (ha x).symm⟩

end BishopTopology

end PaperLib
