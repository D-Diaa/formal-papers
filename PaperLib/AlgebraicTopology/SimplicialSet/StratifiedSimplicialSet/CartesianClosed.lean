module

public import PaperLib.AlgebraicTopology.SimplicialSet.StratifiedSimplicialSet.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Monoidal.PushoutProduct

import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.CategoryTheory.Monoidal.Braided.PushoutObjObj
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Cartesian Closure and Pushout-Product Adjunction on Stratified Simplicial Sets

This module equips `StratSSet` with its chosen finite-product symmetric monoidal structure,
constructs the stratified internal hom `stratInternalHom`, proves Cartesian closure
(`MonoidalClosed StratSSet`), and establishes the two-variable pushout-product / pullback-hom
lifting equivalences:
- Chosen terminal object `chosenTerminal` and binary product `chosenProd`, yielding
  `CartesianMonoidalCategory StratSSet`, `BraidedCategory StratSSet`, and
  `SymmetricCategory StratSSet`;
- Stratified internal hom `stratInternalHom X Y` as the subcomplex of `(ihom X.obj).obj Y.obj` of
  simplices `X ⊗ Δ[m]^♭ ⟶ Y` with positive-dimensional simplices marked iff extending to
  `X ⊗ Δ[m]_t ⟶ Y`, together with currying `stratCurry`, uncurrying `stratUncurry`, natural
  hom-equivalence `stratHomEquiv`, `Closed X`, and `MonoidalClosed StratSSet`;
- Two-variable lifting equivalences `pushoutProduct_hasLiftingProperty_iff`,
  `pushoutProduct_terminal_hasLiftingProperty_iff_pre`,
  `pushoutProduct_terminal_hasLiftingProperty_iff_pre_left`, and
  `whiskerLeft_hasLiftingProperty_iff_ihom_map`.

## Main declarations

- `PaperLib.StratSSet.chosenTerminal`, `PaperLib.StratSSet.chosenProd`,
  `PaperLib.StratSSet.instCartesianMonoidalCategory`, `PaperLib.StratSSet.instBraidedCategory`,
  `PaperLib.StratSSet.instSymmetricCategory`: chosen finite products and symmetric monoidal
  structure on `StratSSet`.
- `PaperLib.StratSSet.stratInternalHomSubcomplex`, `PaperLib.StratSSet.stratInternalHomStrat`,
  `PaperLib.StratSSet.stratInternalHom`, `PaperLib.StratSSet.stratIhom`,
  `PaperLib.StratSSet.stratHomEquiv`, `PaperLib.StratSSet.instClosed`,
  `PaperLib.StratSSet.instMonoidalClosed`: internal hom and Cartesian closed structure on
  `StratSSet`.
- `PaperLib.StratSSet.pushoutProduct_hasLiftingProperty_iff`,
  `PaperLib.StratSSet.pushoutProduct_terminal_hasLiftingProperty_iff_pre`,
  `PaperLib.StratSSet.pushoutProduct_terminal_hasLiftingProperty_iff_pre_left`,
  `PaperLib.StratSSet.whiskerLeft_hasLiftingProperty_iff_ihom_map`: pushout-product / pullback-hom
  lifting equivalences in `StratSSet`.

## References

* [D. R. B. Verity, *Weak complicial sets I. Basic homotopy theory*][verity_2008_weak] (2008),
  Adv. Math. 219(4), 1081--1149, doi:10.1016/j.aim.2008.06.003.
* [E. Riehl and D. Verity, *Elements of ∞-Category Theory*][RiehlVerity2022] (2022), Cambridge
  Studies in Advanced Mathematics, Cambridge University Press, doi:10.1017/9781108936880.
-/

public section

universe u

section ChosenFiniteProducts

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Simplicial

namespace PaperLib.StratSSet

/-- Terminal stratified simplicial set `𝟙_ StratSSet = (𝟙_ SSet)^♯`, whose underlying simplicial set
is the chosen terminal simplicial set `𝟙_ SSet` with maximal stratification. -/
@[expose, simps]
def chosenTerminal : StratSSet.{u} where
  obj := 𝟙_ SSet.{u}
  strat := ⊤

/-- Definitional unfolding of `chosenTerminal`. -/
lemma chosenTerminal_def : chosenTerminal.{u} = ⟨𝟙_ SSet.{u}, ⊤⟩ := rfl

/-- `chosenTerminal` is terminal in `StratSSet`. -/
@[expose]
def isTerminalChosenTerminal : IsTerminal chosenTerminal.{u} :=
  IsTerminal.ofUniqueHom
    (fun X ↦ Hom.mk (CartesianMonoidalCategory.toUnit X.obj) fun _ _ hx ↦
      (SSet.Stratification.mem_maximal_iff _).mpr (X.strat.pos_of_mem hx))
    (fun _ _ ↦ hom_ext (CartesianMonoidalCategory.toUnit_unique _ _))

/-- The underlying simplicial map of the unique morphism `X ⟶ chosenTerminal` is `toUnit X.obj`. -/
@[simp, grind =]
lemma isTerminalChosenTerminal_from_map (X : StratSSet.{u}) :
    (isTerminalChosenTerminal.{u}.from X).map = CartesianMonoidalCategory.toUnit X.obj := rfl

/-- Chosen binary product of stratified simplicial sets `X` and `Y`, with underlying simplicial set
`X.obj ⊗ Y.obj` and marking `X.strat.comap fst ⊓ Y.strat.comap snd`. -/
@[expose, simps]
def chosenProd (X Y : StratSSet.{u}) : StratSSet.{u} where
  obj := X.obj ⊗ Y.obj
  strat := X.strat.comap (CartesianMonoidalCategory.fst X.obj Y.obj) ⊓
    Y.strat.comap (CartesianMonoidalCategory.snd X.obj Y.obj)

/-- Definitional unfolding of `chosenProd X Y`. -/
lemma chosenProd_def (X Y : StratSSet.{u}) :
    chosenProd X Y =
      ⟨X.obj ⊗ Y.obj,
        X.strat.comap (CartesianMonoidalCategory.fst X.obj Y.obj) ⊓
          Y.strat.comap (CartesianMonoidalCategory.snd X.obj Y.obj)⟩ := rfl

/-- A simplex of `chosenProd X Y` is marked if and only if both of its projections are marked. -/
@[grind =]
lemma isMarked_chosenProd_iff (X Y : StratSSet.{u}) {n : ℕ} (z : (X.obj ⊗ Y.obj) _⦋n⦌) :
    (chosenProd X Y).IsMarked z ↔ X.IsMarked z.1 ∧ Y.IsMarked z.2 := Iff.rfl

/-- First projection `chosenProd X Y ⟶ X` in `StratSSet`. -/
@[expose]
def chosenFst (X Y : StratSSet.{u}) : chosenProd X Y ⟶ X :=
  ⟨CartesianMonoidalCategory.fst X.obj Y.obj, inf_le_left⟩

/-- Definitional unfolding of `chosenFst X Y`. -/
lemma chosenFst_def (X Y : StratSSet.{u}) :
    chosenFst X Y = ⟨CartesianMonoidalCategory.fst X.obj Y.obj, inf_le_left⟩ := rfl

/-- The underlying simplicial map of `chosenFst X Y` is the Cartesian projection `fst X.obj Y.obj`.
-/
@[simp, grind =]
lemma chosenFst_map (X Y : StratSSet.{u}) :
    (chosenFst X Y).map = CartesianMonoidalCategory.fst X.obj Y.obj := rfl

/-- Second projection `chosenProd X Y ⟶ Y` in `StratSSet`. -/
@[expose]
def chosenSnd (X Y : StratSSet.{u}) : chosenProd X Y ⟶ Y :=
  ⟨CartesianMonoidalCategory.snd X.obj Y.obj, inf_le_right⟩

/-- Definitional unfolding of `chosenSnd X Y`. -/
lemma chosenSnd_def (X Y : StratSSet.{u}) :
    chosenSnd X Y = ⟨CartesianMonoidalCategory.snd X.obj Y.obj, inf_le_right⟩ := rfl

/-- The underlying simplicial map of `chosenSnd X Y` is the Cartesian projection `snd X.obj Y.obj`.
-/
@[simp, grind =]
lemma chosenSnd_map (X Y : StratSSet.{u}) :
    (chosenSnd X Y).map = CartesianMonoidalCategory.snd X.obj Y.obj := rfl

/-- `chosenProd X Y` with `chosenFst X Y` and `chosenSnd X Y` is a binary product in `StratSSet`. -/
@[expose]
def isLimitChosenProd (X Y : StratSSet.{u}) :
    IsLimit (BinaryFan.mk (chosenFst X Y) (chosenSnd X Y)) :=
  BinaryFan.IsLimit.mk _
    (fun f g ↦ Hom.mk (CartesianMonoidalCategory.lift f.map g.map) fun _ _ hx ↦
      ⟨f.map_marked hx, g.map_marked hx⟩)
    (fun _ _ ↦ hom_ext (CartesianMonoidalCategory.lift_fst _ _))
    (fun _ _ ↦ hom_ext (CartesianMonoidalCategory.lift_snd _ _))
    (fun f g m h1 h2 ↦ hom_ext <| CartesianMonoidalCategory.hom_ext
      m.map (CartesianMonoidalCategory.lift f.map g.map)
      ((congr_arg Hom.map h1).trans (CartesianMonoidalCategory.lift_fst f.map g.map).symm)
      ((congr_arg Hom.map h2).trans (CartesianMonoidalCategory.lift_snd f.map g.map).symm))

/-- The underlying simplicial map of the product lift `(f, g)` into `chosenProd X Y` is
`CartesianMonoidalCategory.lift f.map g.map`. -/
@[simp, grind =]
lemma isLimitChosenProd_lift_map (X Y : StratSSet.{u}) {T : StratSSet.{u}}
    (f : T ⟶ X) (g : T ⟶ Y) :
    ((isLimitChosenProd X Y).lift (BinaryFan.mk f g)).map =
      CartesianMonoidalCategory.lift f.map g.map := rfl

/-- Chosen finite-product monoidal structure (`CartesianMonoidalCategory`) on `StratSSet`. -/
noncomputable instance instCartesianMonoidalCategory : CartesianMonoidalCategory StratSSet.{u} :=
  CartesianMonoidalCategory.ofChosenFiniteProducts
    { cone := asEmptyCone chosenTerminal.{u}
      isLimit := isTerminalChosenTerminal.{u} }
    (fun X Y ↦
      { cone := BinaryFan.mk (chosenFst X Y) (chosenSnd X Y)
        isLimit := isLimitChosenProd X Y })

/-- Braided monoidal category structure on `StratSSet` induced by its Cartesian product. -/
noncomputable instance instBraidedCategory : BraidedCategory StratSSet.{u} :=
  BraidedCategory.ofCartesianMonoidalCategory

/-- Symmetric monoidal category structure on `StratSSet` induced by its Cartesian product. -/
noncomputable instance instSymmetricCategory : SymmetricCategory StratSSet.{u} where
  symmetry _ _ := by apply CartesianMonoidalCategory.hom_ext <;> simp

/-- The underlying simplicial set of the monoidal unit `𝟙_ StratSSet` is `𝟙_ SSet`. -/
@[simp, grind =]
lemma tensorUnit_obj : (𝟙_ StratSSet.{u}).obj = 𝟙_ SSet.{u} := rfl

/-- The stratification of the monoidal unit `𝟙_ StratSSet` is `⊤`. -/
@[simp, grind =]
lemma tensorUnit_strat : (𝟙_ StratSSet.{u}).strat = ⊤ := rfl

/-- The underlying simplicial set of `X ⊗ Y` is `X.obj ⊗ Y.obj`. -/
@[simp, grind =]
lemma tensorObj_obj (X Y : StratSSet.{u}) : (X ⊗ Y).obj = X.obj ⊗ Y.obj := rfl

/-- A simplex of `X ⊗ Y` is marked if and only if both of its components are marked. -/
@[grind =]
lemma isMarked_tensorObj_iff (X Y : StratSSet.{u}) {n : ℕ} (z : (X.obj ⊗ Y.obj) _⦋n⦌) :
    (X ⊗ Y).IsMarked z ↔ X.IsMarked z.1 ∧ Y.IsMarked z.2 := Iff.rfl

/-- The underlying simplicial map of `CartesianMonoidalCategory.fst X Y` is `fst X.obj Y.obj`. -/
@[simp, grind =]
lemma fst_map (X Y : StratSSet.{u}) :
    (CartesianMonoidalCategory.fst X Y).map = CartesianMonoidalCategory.fst X.obj Y.obj := rfl

/-- The underlying simplicial map of `CartesianMonoidalCategory.snd X Y` is `snd X.obj Y.obj`. -/
@[simp, grind =]
lemma snd_map (X Y : StratSSet.{u}) :
    (CartesianMonoidalCategory.snd X Y).map = CartesianMonoidalCategory.snd X.obj Y.obj := rfl

/-- The underlying simplicial map of `f ⊗ₘ g` is `f.map ⊗ₘ g.map`. -/
@[simp, grind =]
lemma tensorHom_map {X₁ Y₁ X₂ Y₂ : StratSSet.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).map = f.map ⊗ₘ g.map := by
  let fg : X₁.obj ⊗ X₂.obj ⟶ Y₁.obj ⊗ Y₂.obj := (f ⊗ₘ g).map
  exact CartesianMonoidalCategory.hom_ext fg (f.map ⊗ₘ g.map)
    ((congr_arg Hom.map (CartesianMonoidalCategory.tensorHom_fst f g)).trans
      (CartesianMonoidalCategory.tensorHom_fst f.map g.map).symm)
    ((congr_arg Hom.map (CartesianMonoidalCategory.tensorHom_snd f g)).trans
      (CartesianMonoidalCategory.tensorHom_snd f.map g.map).symm)

/-- The underlying simplicial map of `X ◁ g` is `X.obj ◁ g.map`. -/
@[simp, grind =]
lemma whiskerLeft_map (X : StratSSet.{u}) {Y₁ Y₂ : StratSSet.{u}} (g : Y₁ ⟶ Y₂) :
    (X ◁ g).map = X.obj ◁ g.map := by
  change (𝟙 X ⊗ₘ g).map = _
  rw [tensorHom_map, id_map, MonoidalCategory.id_tensorHom]

/-- The underlying simplicial map of `f ▷ Y` is `f.map ▷ Y.obj`. -/
@[simp, grind =]
lemma whiskerRight_map {X₁ X₂ : StratSSet.{u}} (f : X₁ ⟶ X₂) (Y : StratSSet.{u}) :
    (f ▷ Y).map = f.map ▷ Y.obj := by
  change (f ⊗ₘ 𝟙 Y).map = _
  rw [tensorHom_map, id_map, MonoidalCategory.tensorHom_id]

end PaperLib.StratSSet

end ChosenFiniteProducts

section StratifiedInternalHomObject

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Simplicial

namespace PaperLib.StratSSet

/-- Underlying subcomplex of `(ihom X.obj).obj Y.obj` consisting of simplices `α` whose uncurried
map `X.obj ⊗ Δ[n] ⟶ Y.obj` is a stratified map `X ⊗ Δ[n]^♭ ⟶ Y`. -/
@[expose, simps]
def stratInternalHomSubcomplex (X Y : StratSSet.{u}) :
    ((ihom X.obj).obj Y.obj).Subcomplex where
  obj Δ := {α : ((ihom X.obj).obj Y.obj).obj Δ |
    IsStratifiedMap (X ⊗ flat.{u}.obj (SSet.stdSimplex.obj Δ.unop)) Y
      (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm α))}
  map {Δ₁ Δ₂} φ α hα := by
    induction Δ₁ using Opposite.rec with | op d₁ =>
    induction Δ₂ using Opposite.rec with | op d₂ =>
    rcases φ with ⟨f⟩
    have hα' : IsStratifiedMap (X ⊗ flat.{u}.obj (SSet.stdSimplex.obj d₁)) Y
        (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm α)) := hα
    have heq : MonoidalClosed.uncurry
        (SSet.yonedaEquiv.symm (((ihom X.obj).obj Y.obj).map f.op α)) =
        (X.obj ◁ SSet.stdSimplex.map f) ≫
          MonoidalClosed.uncurry (SSet.yonedaEquiv.symm α) := by
      rw [← SSet.yonedaEquiv_symm_naturality_left, MonoidalClosed.uncurry_natural_left]
    have hleft := (X ◁ flat.map (SSet.stdSimplex.map f)).isStratifiedMap
    rw [whiskerLeft_map] at hleft
    change IsStratifiedMap (X ⊗ flat.{u}.obj (SSet.stdSimplex.obj d₂)) Y
      (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (((ihom X.obj).obj Y.obj).map f.op α)))
    exact heq.symm ▸ hleft.comp hα'

/-- Definitional unfolding of `(stratInternalHomSubcomplex X Y).obj Δ`. -/
lemma stratInternalHomSubcomplex_def (X Y : StratSSet.{u}) (Δ : SimplexCategoryᵒᵖ) :
    (stratInternalHomSubcomplex X Y).obj Δ =
      {α : ((ihom X.obj).obj Y.obj).obj Δ |
        IsStratifiedMap (X ⊗ flat.{u}.obj (SSet.stdSimplex.obj Δ.unop)) Y
          (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm α))} := rfl

/-- Stratification on `stratInternalHomSubcomplex X Y`: a positive-dimensional `m`-simplex `α` is
marked iff its uncurried map `X.obj ⊗ Δ[m] ⟶ Y.obj` is a stratified map `X ⊗ Δ[m]_t ⟶ Y` out of
`topMarkedSimplex m` (which automatically includes all degenerate simplices since `Δ[m]_t ⟶ Δ[k]^♭`
is stratified along any codegeneracy `⦋m⦌ ⟶ ⦋k⦌` with `k < m`). -/
@[expose]
def stratInternalHomStrat (X Y : StratSSet.{u}) :
    SSet.Stratification (stratInternalHomSubcomplex X Y : SSet.{u}) where
  val m := if m = 0 then ∅ else
    {α : (stratInternalHomSubcomplex X Y).obj (op ⦋m⦌) |
      IsStratifiedMap (X ⊗ topMarkedSimplex.{u} m) Y
        (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm α.val))}
  property := by
    refine ⟨by simp, fun m hm α hdeg ↦ ?_⟩
    have hne : m ≠ 0 := by lia
    change α ∈ if m = 0 then ∅ else _
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne)]
    have hvaldeg : α.val ∈ ((ihom X.obj).obj Y.obj).degenerate m :=
      ((stratInternalHomSubcomplex X Y).mem_degenerate_iff α).mp hdeg
    rcases (SSet.mem_degenerate_iff _ _).mp hvaldeg with ⟨k, hk, g, _, β, hβ⟩
    have hβmem : IsStratifiedMap (X ⊗ flat.{u}.obj Δ[k]) Y
        (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm β)) := by
      have := isSplitEpi_of_epi g
      have hsec : ((ihom X.obj).obj Y.obj).map (section_ g).op α.val = β := by
        rw [← hβ, ← Functor.map_comp_apply, ← op_comp, IsSplitEpi.id, op_id,
          Functor.map_id_apply]
      have hmem : ((ihom X.obj).obj Y.obj).map (section_ g).op α.val ∈
          (stratInternalHomSubcomplex X Y).obj (op ⦋k⦌) :=
        (stratInternalHomSubcomplex X Y).map (section_ g).op α.property
      rwa [hsec] at hmem
    have heq : MonoidalClosed.uncurry (SSet.yonedaEquiv.symm α.val) =
        (X.obj ◁ SSet.stdSimplex.map g) ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm β) := by
      rw [← hβ, ← SSet.yonedaEquiv_symm_naturality_left, MonoidalClosed.uncurry_natural_left]
    have hgflat : IsStratifiedMap (topMarkedSimplex.{u} m) (flat.{u}.obj Δ[k])
        (SSet.stdSimplex.map g) :=
      (isStratifiedMap_iff (topMarkedSimplex.{u} m) (flat.{u}.obj Δ[k])
        (SSet.stdSimplex.map g)).mpr fun d (z : Δ[m] _⦋d⦌) hz ↦ by
          change (SSet.stdSimplex.map g).app (op ⦋d⦌) z ∈ Δ[k].degenerate d
          rcases (mem_topSimplexStratification_iff z).mp hz with ⟨_, hzdeg | hbij⟩
          · exact SSet.degenerate_app_apply hzdeg (SSet.stdSimplex.map g)
          · have hdm : d = m := by
              have hcard := Fintype.card_of_bijective hbij
              simp only [Fintype.card_fin] at hcard
              lia
            subst hdm
            have hnotmono : ¬ Mono (SSet.stdSimplex.objEquiv
                ((SSet.stdSimplex.map g).app (op ⦋d⦌) z)) := by
              rw [SimplexCategory.mono_iff_injective]
              intro hinj
              have hle := Fintype.card_le_of_injective _ hinj
              simp only [Fintype.card_fin] at hle
              lia
            by_contra hnotdeg
            have hnd := (SSet.stdSimplex.mem_nonDegenerate_iff_mono _).mp
              ((Δ[k].mem_nonDegenerate_iff_notMem_degenerate _).mpr hnotdeg)
            exact hnotmono hnd
    let hg_hom : topMarkedSimplex.{u} m ⟶ flat.{u}.obj Δ[k] := ⟨SSet.stdSimplex.map g, hgflat⟩
    have hprod := (X ◁ hg_hom).isStratifiedMap
    rw [whiskerLeft_map] at hprod
    change IsStratifiedMap (X ⊗ topMarkedSimplex.{u} m) Y
      (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm α.val))
    exact heq.symm ▸ hprod.comp hβmem

/-- Definitional unfolding of `(stratInternalHomStrat X Y).val m`. -/
lemma stratInternalHomStrat_def (X Y : StratSSet.{u}) (m : ℕ) :
    (stratInternalHomStrat X Y).val m =
      if m = 0 then ∅ else
        {α : (stratInternalHomSubcomplex X Y).obj (op ⦋m⦌) |
          IsStratifiedMap (X ⊗ topMarkedSimplex.{u} m) Y
            (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm α.val))} := rfl

/-- An `m`-simplex `α` belongs to `stratInternalHomStrat X Y` iff `1 ≤ m` and its uncurried map
extends to a stratified map `X ⊗ Δ[m]_t ⟶ Y`. -/
@[grind =]
lemma mem_stratInternalHomStrat_iff (X Y : StratSSet.{u}) {m : ℕ}
    (α : (stratInternalHomSubcomplex X Y).toSSet _⦋m⦌) :
    (stratInternalHomStrat X Y).Mem α ↔
      1 ≤ m ∧ IsStratifiedMap (X ⊗ topMarkedSimplex.{u} m) Y
        (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm α.val)) := by
  rw [SSet.Stratification.mem_iff, stratInternalHomStrat_def]
  split_ifs with h0
  · subst h0; simp
  · simp [Nat.one_le_iff_ne_zero, h0]

/-- Internal hom object `stratInternalHom X Y` in `StratSSet`: its `m`-simplices correspond to
stratified maps `X ⊗ Δ[m]^♭ ⟶ Y`, and a positive-dimensional `m`-simplex is marked iff it extends to
a stratified map `X ⊗ Δ[m]_t ⟶ Y`. -/
@[expose, simps]
def stratInternalHom (X Y : StratSSet.{u}) : StratSSet.{u} where
  obj := stratInternalHomSubcomplex X Y
  strat := stratInternalHomStrat X Y

/-- Definitional unfolding of `stratInternalHom X Y`. -/
lemma stratInternalHom_def (X Y : StratSSet.{u}) :
    stratInternalHom X Y = ⟨stratInternalHomSubcomplex X Y, stratInternalHomStrat X Y⟩ := rfl

/-- An `m`-simplex of `stratInternalHom X Y` is marked if and only if `1 ≤ m` and its uncurried map
extends to a stratified map `X ⊗ Δ[m]_t ⟶ Y`. -/
@[grind =]
lemma isMarked_stratInternalHom_iff (X Y : StratSSet.{u}) {m : ℕ}
    (α : (stratInternalHomSubcomplex X Y).toSSet _⦋m⦌) :
    (stratInternalHom X Y).IsMarked α ↔
      1 ≤ m ∧ IsStratifiedMap (X ⊗ topMarkedSimplex.{u} m) Y
        (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm α.val)) :=
  mem_stratInternalHomStrat_iff X Y α

/-- Underlying inclusion `(stratInternalHom X Y).obj ⟶ (ihom X.obj).obj Y.obj` in `SSet`. -/
@[expose]
def stratInternalHomι (X Y : StratSSet.{u}) :
    (stratInternalHom X Y).obj ⟶ (ihom X.obj).obj Y.obj :=
  (stratInternalHomSubcomplex X Y).ι

/-- Definitional unfolding of `stratInternalHomι X Y`. -/
lemma stratInternalHomι_def (X Y : StratSSet.{u}) :
    stratInternalHomι X Y = (stratInternalHomSubcomplex X Y).ι := rfl

/-- The inclusion `stratInternalHomι X Y` sends each simplex `α` to its underlying simplex `α.val`.
-/
@[simp, grind =]
lemma stratInternalHomι_app_apply (X Y : StratSSet.{u}) (Δ : SimplexCategoryᵒᵖ)
    (α : (stratInternalHom X Y).obj.obj Δ) :
    dsimp% (stratInternalHomι X Y).app Δ α = α.val := rfl

/-- The underlying inclusion `stratInternalHomι X Y` into the simplicial internal hom is a
monomorphism. -/
instance mono_stratInternalHomι (X Y : StratSSet.{u}) : Mono (stratInternalHomι X Y) :=
  inferInstanceAs (Mono (stratInternalHomSubcomplex X Y).ι)

end PaperLib.StratSSet

end StratifiedInternalHomObject

section StratifiedCurryAndUncurryMaps

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Simplicial

namespace PaperLib.StratSSet

private lemma range_curry_le_stratInternalHomSubcomplex {X Y Z : StratSSet.{u}} (f : X ⊗ Z ⟶ Y) :
    SSet.Subcomplex.range (MonoidalClosed.curry (A := X.obj) (Y := Z.obj) (X := Y.obj) f.map) ≤
      stratInternalHomSubcomplex X Y := by
  rintro ⟨d⟩ _ ⟨z, rfl⟩
  let f' : X.obj ⊗ Z.obj ⟶ Y.obj := f.map
  let cf : Z.obj ⟶ (ihom X.obj).obj Y.obj := MonoidalClosed.curry f'
  have heq : MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (cf.app (op d) z)) =
      (X.obj ◁ SSet.yonedaEquiv.symm z) ≫ f' := by
    rw [← SSet.yonedaEquiv_symm_comp, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry]
  let hz : flat.{u}.obj (SSet.stdSimplex.obj d) ⟶ Z := ⟨SSet.yonedaEquiv.symm z, bot_le⟩
  have hleft := (X ◁ hz).isStratifiedMap
  rw [whiskerLeft_map] at hleft
  change IsStratifiedMap (X ⊗ flat.{u}.obj (SSet.stdSimplex.obj d)) Y
    (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (cf.app (op d) z)))
  exact heq.symm ▸ hleft.comp f.isStratifiedMap

/-- Underlying simplicial map `Z.obj ⟶ (stratInternalHom X Y).obj` obtained by currying a
stratified morphism `f : X ⊗ Z ⟶ Y`. -/
@[expose]
noncomputable def stratCurryMap {X Y Z : StratSSet.{u}} (f : X ⊗ Z ⟶ Y) :
    Z.obj ⟶ (stratInternalHom X Y).obj :=
  SSet.Subcomplex.lift (MonoidalClosed.curry (A := X.obj) (Y := Z.obj) (X := Y.obj) f.map)
    (by exact range_curry_le_stratInternalHomSubcomplex f)

/-- Composing `stratCurryMap f` with `stratInternalHomι X Y` yields the simplicial curry of
`f.map`. -/
@[simp, grind =, reassoc]
lemma stratCurryMap_ι {X Y Z : StratSSet.{u}} (f : X ⊗ Z ⟶ Y) :
    stratCurryMap f ≫ stratInternalHomι X Y =
      MonoidalClosed.curry (A := X.obj) (Y := Z.obj) (X := Y.obj) f.map :=
  SSet.Subcomplex.lift_ι _ _

/-- Universal property of `stratCurryMap f` relative to `stratInternalHomι` (alias of
`stratCurryMap_ι`). -/
lemma stratCurryMap_def {X Y Z : StratSSet.{u}} (f : X ⊗ Z ⟶ Y) :
    stratCurryMap f ≫ stratInternalHomι X Y =
      MonoidalClosed.curry (A := X.obj) (Y := Z.obj) (X := Y.obj) f.map :=
  stratCurryMap_ι f

/-- For any stratified morphism `f : X ⊗ Z ⟶ Y`, the curried map `stratCurryMap f` is a stratified
map `Z ⟶ stratInternalHom X Y`. -/
lemma isStratifiedMap_stratCurryMap {X Y Z : StratSSet.{u}} (f : X ⊗ Z ⟶ Y) :
    IsStratifiedMap Z (stratInternalHom X Y) (stratCurryMap f) := by
  rw [isStratifiedMap_iff]
  intro m z hz
  refine (isMarked_stratInternalHom_iff X Y _).mpr ?_
  refine ⟨Z.strat.pos_of_mem hz, ?_⟩
  let f' : X.obj ⊗ Z.obj ⟶ Y.obj := f.map
  let cf : Z.obj ⟶ (ihom X.obj).obj Y.obj := MonoidalClosed.curry f'
  have hval : ((stratCurryMap f).app (op ⦋m⦌) z).val = cf.app (op ⦋m⦌) z := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (stratCurryMap_ι f) (op ⦋m⦌)) z
    exact h1
  have heq : MonoidalClosed.uncurry
      (SSet.yonedaEquiv.symm ((stratCurryMap f).app (op ⦋m⦌) z).val) =
      (X.obj ◁ SSet.yonedaEquiv.symm z) ≫ f' := by
    rw [hval, ← SSet.yonedaEquiv_symm_comp, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry]
  have hz_top : IsStratifiedMap (topMarkedSimplex.{u} m) Z (SSet.yonedaEquiv.symm z) :=
    (isStratifiedMap_iff (topMarkedSimplex.{u} m) Z (SSet.yonedaEquiv.symm z)).mpr
      fun d (w : Δ[m] _⦋d⦌) hw ↦ by
        rcases (mem_topSimplexStratification_iff w).mp hw with ⟨_, hwdeg | hbij⟩
        · exact Z.isMarked_of_mem_degenerate (SSet.degenerate_app_apply hwdeg _)
        · have hdm : d = m := by
            have hcard := Fintype.card_of_bijective hbij
            simp only [Fintype.card_fin] at hcard
            lia
          subst hdm
          have hwid : w = SSet.yonedaEquiv (𝟙 Δ[d]) := by
            have hmono : Mono (SSet.stdSimplex.objEquiv w) :=
              SimplexCategory.mono_iff_injective.mpr hbij.1
            exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.eq_id_of_mono _)
          change Z.IsMarked ((SSet.yonedaEquiv.symm z).app (op ⦋d⦌) w)
          rw [hwid, SSet.yonedaEquiv_symm_app_id]
          exact hz
  let gz : topMarkedSimplex.{u} m ⟶ Z := ⟨SSet.yonedaEquiv.symm z, hz_top⟩
  have hleft := (X ◁ gz).isStratifiedMap
  rw [whiskerLeft_map] at hleft
  exact heq.symm ▸ hleft.comp f.isStratifiedMap

/-- Underlying simplicial map `(X ⊗ Z).obj ⟶ Y.obj` obtained by uncurrying a stratified morphism
`g : Z ⟶ stratInternalHom X Y`. -/
@[expose]
noncomputable def stratUncurryMap {X Y Z : StratSSet.{u}} (g : Z ⟶ stratInternalHom X Y) :
    (X ⊗ Z).obj ⟶ Y.obj :=
  MonoidalClosed.uncurry (A := X.obj) (Y := Z.obj) (X := Y.obj)
    (g.map ≫ stratInternalHomι X Y)

/-- Definitional unfolding of `stratUncurryMap g`. -/
lemma stratUncurryMap_def {X Y Z : StratSSet.{u}} (g : Z ⟶ stratInternalHom X Y) :
    stratUncurryMap g =
      MonoidalClosed.uncurry (A := X.obj) (Y := Z.obj) (X := Y.obj)
        (g.map ≫ stratInternalHomι X Y) := rfl

/-- Currying `stratUncurryMap g` recovers `g.map ≫ stratInternalHomι X Y`. -/
@[simp, grind =]
lemma curry_stratUncurryMap {X Y Z : StratSSet.{u}} (g : Z ⟶ stratInternalHom X Y) :
    MonoidalClosed.curry (A := X.obj) (Y := Z.obj) (X := Y.obj) (stratUncurryMap g) =
      g.map ≫ stratInternalHomι X Y :=
  MonoidalClosed.curry_uncurry _

/-- For any stratified morphism `g : Z ⟶ stratInternalHom X Y`, the uncurried map
`stratUncurryMap g` is a stratified map `X ⊗ Z ⟶ Y`. -/
lemma isStratifiedMap_stratUncurryMap {X Y Z : StratSSet.{u}} (g : Z ⟶ stratInternalHom X Y) :
    IsStratifiedMap (X ⊗ Z) Y (stratUncurryMap g) := by
  rw [isStratifiedMap_iff]
  intro m (xz : X.obj _⦋m⦌ × Z.obj _⦋m⦌) hxz
  rcases (isMarked_tensorObj_iff X Z xz).mp hxz with ⟨hx, hz⟩
  let id_m : Δ[m] _⦋m⦌ := SSet.yonedaEquiv (𝟙 Δ[m])
  have hid_top : (topMarkedSimplex.{u} m).IsMarked id_m :=
    (isMarked_topMarkedSimplex_iff m id_m).mpr ⟨Z.strat.pos_of_mem hz, Or.inr Function.bijective_id⟩
  have hg_mark := (isMarked_stratInternalHom_iff X Y _).mp (g.map_marked hz)
  let p_m : (X.obj ⊗ Δ[m]) _⦋m⦌ := (xz.1, id_m)
  have hpair_mark : (X ⊗ topMarkedSimplex.{u} m).IsMarked p_m := ⟨hx, hid_top⟩
  have himg := (isStratifiedMap_iff _ _ _).mp hg_mark.2 m hpair_mark
  let u : X.obj ⊗ Z.obj ⟶ Y.obj := stratUncurryMap g
  have heq : (MonoidalClosed.uncurry
      (SSet.yonedaEquiv.symm (g.map.app (op ⦋m⦌) xz.2).val)).app (op ⦋m⦌) p_m =
      u.app (op ⦋m⦌) xz := by
    let gι : Z.obj ⟶ (ihom X.obj).obj Y.obj := g.map ≫ stratInternalHomι X Y
    have hval : (g.map.app (op ⦋m⦌) xz.2).val = gι.app (op ⦋m⦌) xz.2 := rfl
    have hun : MonoidalClosed.uncurry
        (SSet.yonedaEquiv.symm (g.map.app (op ⦋m⦌) xz.2).val) =
        (X.obj ◁ SSet.yonedaEquiv.symm xz.2) ≫ u := by
      rw [hval, ← SSet.yonedaEquiv_symm_comp, MonoidalClosed.uncurry_natural_left]
      rfl
    have happ := ConcreteCategory.congr_hom (NatTrans.congr_app hun (op ⦋m⦌)) p_m
    refine happ.trans ?_
    change u.app (op ⦋m⦌) ((X.obj ◁ SSet.yonedaEquiv.symm xz.2).app (op ⦋m⦌) p_m) =
      u.app (op ⦋m⦌) xz
    congr 1
    exact Prod.ext rfl (SSet.yonedaEquiv_symm_app_id xz.2)
  change Y.IsMarked (u.app (op ⦋m⦌) xz)
  rwa [← heq]

private lemma range_comp_ihom_le_stratInternalHomSubcomplex {X Y₁ Y₂ : StratSSet.{u}}
    (h : Y₁ ⟶ Y₂) :
    SSet.Subcomplex.range (stratInternalHomι X Y₁ ≫ (ihom X.obj).map h.map) ≤
      stratInternalHomSubcomplex X Y₂ := by
  rintro ⟨d⟩ _ ⟨α : (stratInternalHomSubcomplex X Y₁).obj (op d), rfl⟩
  have heq : MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
      (((ihom X.obj).map h.map).app (op d) α.val)) =
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm α.val) ≫ h.map := by
    rw [← SSet.yonedaEquiv_symm_comp, MonoidalClosed.uncurry_natural_right]
  change IsStratifiedMap (X ⊗ flat.{u}.obj (SSet.stdSimplex.obj d)) Y₂
    (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
      (((ihom X.obj).map h.map).app (op d) α.val)))
  exact heq.symm ▸ α.property.comp h.isStratifiedMap

/-- Underlying simplicial map `(stratInternalHom X Y₁).obj ⟶ (stratInternalHom X Y₂).obj` induced
by postcomposition with `h : Y₁ ⟶ Y₂`. -/
@[expose]
noncomputable def stratIhomMap (X : StratSSet.{u}) {Y₁ Y₂ : StratSSet.{u}} (h : Y₁ ⟶ Y₂) :
    (stratInternalHom X Y₁).obj ⟶ (stratInternalHom X Y₂).obj :=
  SSet.Subcomplex.lift (stratInternalHomι X Y₁ ≫ (ihom X.obj).map h.map)
    (by exact range_comp_ihom_le_stratInternalHomSubcomplex h)

/-- Composing `stratIhomMap X h` with `stratInternalHomι X Y₂` recovers
`stratInternalHomι X Y₁ ≫ (ihom X.obj).map h.map`. -/
@[simp, grind =, reassoc]
lemma stratIhomMap_ι (X : StratSSet.{u}) {Y₁ Y₂ : StratSSet.{u}} (h : Y₁ ⟶ Y₂) :
    stratIhomMap X h ≫ stratInternalHomι X Y₂ =
      stratInternalHomι X Y₁ ≫ (ihom X.obj).map h.map :=
  SSet.Subcomplex.lift_ι _ _

/-- Universal property of `stratIhomMap X h` relative to `stratInternalHomι` (alias of
`stratIhomMap_ι`). -/
lemma stratIhomMap_def (X : StratSSet.{u}) {Y₁ Y₂ : StratSSet.{u}} (h : Y₁ ⟶ Y₂) :
    stratIhomMap X h ≫ stratInternalHomι X Y₂ =
      stratInternalHomι X Y₁ ≫ (ihom X.obj).map h.map :=
  stratIhomMap_ι X h

/-- Postcomposition `stratIhomMap X h` along a stratified morphism `h : Y₁ ⟶ Y₂` is a stratified
map `stratInternalHom X Y₁ ⟶ stratInternalHom X Y₂`. -/
lemma isStratifiedMap_stratIhomMap (X : StratSSet.{u}) {Y₁ Y₂ : StratSSet.{u}} (h : Y₁ ⟶ Y₂) :
    IsStratifiedMap (stratInternalHom X Y₁) (stratInternalHom X Y₂) (stratIhomMap X h) := by
  rw [isStratifiedMap_iff]
  intro m α hα
  have hα' := (isMarked_stratInternalHom_iff X Y₁ α).mp hα
  refine (isMarked_stratInternalHom_iff X Y₂ _).mpr ⟨hα'.1, ?_⟩
  have hval : ((stratIhomMap X h).app (op ⦋m⦌) α).val =
      ((ihom X.obj).map h.map).app (op ⦋m⦌) α.val := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (stratIhomMap_ι X h) (op ⦋m⦌)) α
    exact h1
  have heq : MonoidalClosed.uncurry
      (SSet.yonedaEquiv.symm ((stratIhomMap X h).app (op ⦋m⦌) α).val) =
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm α.val) ≫ h.map := by
    rw [hval, ← SSet.yonedaEquiv_symm_comp, MonoidalClosed.uncurry_natural_right]
  exact heq.symm ▸ hα'.2.comp h.isStratifiedMap

end PaperLib.StratSSet

end StratifiedCurryAndUncurryMaps

section MonoidalClosedAndPushoutProduct

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Simplicial

namespace PaperLib.StratSSet

/-- Stratified internal hom functor `stratIhom X : StratSSet ⥤ StratSSet` sending `Y` to
`stratInternalHom X Y`. -/
@[expose, simps]
noncomputable def stratIhom (X : StratSSet.{u}) : StratSSet.{u} ⥤ StratSSet.{u} where
  obj Y := stratInternalHom X Y
  map h := ⟨stratIhomMap X h, isStratifiedMap_stratIhomMap X h⟩
  map_id Y := by
    apply hom_ext
    rw [← cancel_mono (stratInternalHomι X Y)]
    change stratIhomMap X (𝟙 Y) ≫ stratInternalHomι X Y =
      𝟙 (stratInternalHom X Y).obj ≫ stratInternalHomι X Y
    rw [stratIhomMap_ι, id_map, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  map_comp f g := by
    apply hom_ext
    rw [← cancel_mono (stratInternalHomι X _)]
    change stratIhomMap X (f ≫ g) ≫ stratInternalHomι X _ =
      (stratIhomMap X f ≫ stratIhomMap X g) ≫ stratInternalHomι X _
    rw [stratIhomMap_ι, comp_map, Functor.map_comp, Category.assoc, stratIhomMap_ι,
      stratIhomMap_ι_assoc]

/-- Object action of `stratIhom X` on `Y` is `stratInternalHom X Y`. -/
lemma stratIhom_def (X Y : StratSSet.{u}) : (stratIhom X).obj Y = stratInternalHom X Y := rfl

/-- Currying morphism `(X ⊗ Z ⟶ Y) → (Z ⟶ stratInternalHom X Y)` in `StratSSet`. -/
@[expose]
noncomputable def stratCurry {X Y Z : StratSSet.{u}} (f : X ⊗ Z ⟶ Y) :
    Z ⟶ stratInternalHom X Y :=
  ⟨stratCurryMap f, isStratifiedMap_stratCurryMap f⟩

/-- Definitional unfolding of `stratCurry f`. -/
lemma stratCurry_def {X Y Z : StratSSet.{u}} (f : X ⊗ Z ⟶ Y) :
    stratCurry f = ⟨stratCurryMap f, isStratifiedMap_stratCurryMap f⟩ := rfl

/-- The underlying simplicial map of `stratCurry f` is `stratCurryMap f`. -/
@[simp, grind =]
lemma stratCurry_map {X Y Z : StratSSet.{u}} (f : X ⊗ Z ⟶ Y) :
    (stratCurry f).map = stratCurryMap f := rfl

/-- Uncurrying morphism `(Z ⟶ stratInternalHom X Y) → (X ⊗ Z ⟶ Y)` in `StratSSet`. -/
@[expose]
noncomputable def stratUncurry {X Y Z : StratSSet.{u}} (g : Z ⟶ stratInternalHom X Y) :
    X ⊗ Z ⟶ Y :=
  ⟨stratUncurryMap g, isStratifiedMap_stratUncurryMap g⟩

/-- Definitional unfolding of `stratUncurry g`. -/
lemma stratUncurry_def {X Y Z : StratSSet.{u}} (g : Z ⟶ stratInternalHom X Y) :
    stratUncurry g = ⟨stratUncurryMap g, isStratifiedMap_stratUncurryMap g⟩ := rfl

/-- The underlying simplicial map of `stratUncurry g` is `stratUncurryMap g`. -/
@[simp, grind =]
lemma stratUncurry_map {X Y Z : StratSSet.{u}} (g : Z ⟶ stratInternalHom X Y) :
    (stratUncurry g).map = stratUncurryMap g := rfl

/-- Tensor-hom equivalence `(X ⊗ Z ⟶ Y) ≃ (Z ⟶ (stratIhom X).obj Y)` in `StratSSet`. -/
@[expose, simps]
noncomputable def stratHomEquiv (X Z Y : StratSSet.{u}) :
    (X ⊗ Z ⟶ Y) ≃ (Z ⟶ (stratIhom X).obj Y) where
  toFun f := stratCurry f
  invFun g := stratUncurry g
  left_inv f := by
    apply hom_ext
    let f' : X.obj ⊗ Z.obj ⟶ Y.obj := f.map
    change MonoidalClosed.uncurry (A := X.obj) (Y := Z.obj) (X := Y.obj)
      (stratCurryMap f ≫ stratInternalHomι X Y) = f'
    rw [stratCurryMap_ι]
    exact MonoidalClosed.uncurry_curry f'
  right_inv g := by
    let g' : Z ⟶ stratInternalHom X Y := g
    apply hom_ext
    rw [← cancel_mono (stratInternalHomι X Y)]
    change stratCurryMap (stratUncurry g') ≫ stratInternalHomι X Y =
      g'.map ≫ stratInternalHomι X Y
    rw [stratCurryMap_ι]
    exact curry_stratUncurryMap g'

/-- Definitional unfolding of `stratHomEquiv X Z Y`. -/
lemma stratHomEquiv_def (X Z Y : StratSSet.{u}) :
    stratHomEquiv X Z Y =
      { toFun := fun f ↦ stratCurry f
        invFun := fun g ↦ stratUncurry g
        left_inv := (stratHomEquiv X Z Y).left_inv
        right_inv := (stratHomEquiv X Z Y).right_inv } := rfl

/-- Every object `X : StratSSet` is closed with respect to the Cartesian product. -/
noncomputable instance instClosed (X : StratSSet.{u}) : Closed X where
  rightAdj := stratIhom X
  adj := Adjunction.mkOfHomEquiv
    { homEquiv := fun Z Y ↦ stratHomEquiv X Z Y
      homEquiv_naturality_left_symm := fun {Z' Z Y} h g ↦ by
        let g' : Z ⟶ stratInternalHom X Y := g
        apply hom_ext
        change MonoidalClosed.uncurry (A := X.obj) (Y := Z'.obj) (X := Y.obj)
            (h.map ≫ g'.map ≫ stratInternalHomι X Y) =
          (X ◁ h ≫ stratUncurry g').map
        rw [MonoidalClosed.uncurry_natural_left]
        rfl
      homEquiv_naturality_right := fun {Z Y Y'} f h ↦ by
        let f' : X ⊗ Z ⟶ Y := f
        let f_map : X.obj ⊗ Z.obj ⟶ Y.obj := f'.map
        apply hom_ext
        apply (cancel_mono (stratInternalHomι X Y')).mp
        change stratCurryMap (f' ≫ h) ≫ stratInternalHomι X Y' =
          (stratCurryMap f' ≫ stratIhomMap X h) ≫ stratInternalHomι X Y'
        rw [stratCurryMap_ι, Category.assoc, stratIhomMap_ι, ← Category.assoc,
          stratCurryMap_ι]
        exact MonoidalClosed.curry_natural_right f_map h.map }

/-- `StratSSet` is Cartesian closed (`MonoidalClosed`). -/
noncomputable instance instMonoidalClosed : MonoidalClosed StratSSet.{u} where
  closed := instClosed

/-- Two-variable adjunction lifting equivalence in `StratSSet`: a pushout-product `i □ j` has the
left lifting property against `p` if and only if `j` has the left lifting property against the
pullback-hom `i ⋔ p`. -/
lemma pushoutProduct_hasLiftingProperty_iff {A₁ B₁ A₂ B₂ X Y : StratSSet.{u}}
    (i : A₁ ⟶ B₁) (j : A₂ ⟶ B₂) (p : X ⟶ Y) :
    HasLiftingProperty ((Arrow.pushoutProduct.obj (Arrow.mk i)).obj (Arrow.mk j)).hom p ↔
      HasLiftingProperty j
        ((Arrow.pullbackHom.obj (Opposite.op (Arrow.mk i))).obj (Arrow.mk p)).hom :=
  MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor StratSSet.{u}) i j)
    (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p)

/-- Specializing `pushoutProduct_hasLiftingProperty_iff` to `terminal.from X` identifies lifting of
`i □ j` into `X` with lifting of `j` against `(MonoidalClosed.pre i).app X`. -/
lemma pushoutProduct_terminal_hasLiftingProperty_iff_pre {A₁ B₁ A₂ B₂ X : StratSSet.{u}}
    (i : A₁ ⟶ B₁) (j : A₂ ⟶ B₂) :
    HasLiftingProperty ((Arrow.pushoutProduct.obj (Arrow.mk i)).obj (Arrow.mk j)).hom
        (terminal.from X) ↔
      HasLiftingProperty j ((MonoidalClosed.pre i).app X) :=
  MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor StratSSet.{u}) i j)
    (Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom i
      (terminal.from X) terminalIsTerminal)

/-- Symmetric specialization of `pushoutProduct_hasLiftingProperty_iff` to `terminal.from X`:
lifting of `i □ j` into `X` is equivalent to lifting of `i` against
`(MonoidalClosed.pre j).app X`. -/
lemma pushoutProduct_terminal_hasLiftingProperty_iff_pre_left {A₁ B₁ A₂ B₂ X : StratSSet.{u}}
    (i : A₁ ⟶ B₁) (j : A₂ ⟶ B₂) :
    HasLiftingProperty ((Arrow.pushoutProduct.obj (Arrow.mk i)).obj (Arrow.mk j)).hom
        (terminal.from X) ↔
      HasLiftingProperty i ((MonoidalClosed.pre j).app X) := by
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor StratSSet.{u}) i j
  have hflip := HasLiftingProperty.iff_of_arrow_iso_left
    (show Arrow.mk sq₁₂.ι ≅ Arrow.mk sq₁₂.flipTensor.ι from
      Arrow.isoMk (Iso.refl _) (β_ _ _)) (terminal.from X)
  exact hflip.trans (MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂.flipTensor
    (Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom j
      (terminal.from X) terminalIsTerminal))

/-- Whiskered specialization of the two-variable adjunction in `StratSSet`: `B₂ ◁ i` has the left
lifting property against `p` if and only if `i` has the left lifting property against
`(ihom B₂).map p`. -/
lemma whiskerLeft_hasLiftingProperty_iff_ihom_map {B₂ A₁ B₁ X Y : StratSSet.{u}}
    (i : A₁ ⟶ B₁) (p : X ⟶ Y) :
    HasLiftingProperty (B₂ ◁ i) p ↔
      HasLiftingProperty i ((ihom B₂).map p) :=
  MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff
    (Functor.PushoutObjObj.ofIsInitialLeft (curriedTensor StratSSet.{u})
      (initial.to B₂) i initialIsInitial)
    (Functor.PullbackObjObj.ofIsInitial MonoidalClosed.internalHom
      (initial.to B₂) p initialIsInitial)

end PaperLib.StratSSet

end MonoidalClosedAndPushoutProduct
