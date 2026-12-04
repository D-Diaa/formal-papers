/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.NominalSet
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Symmetric Semi-Cartesian Monoidal Structure on Nominal Sets

This module constructs the separated (freshness) product `Nominal.SeparatedProd A X Y` of nominal
sets over an atom type `A`, establishes that its least finite support over an infinite atom type is
the union of the component supports (`Nominal.supp_separatedProd`), and equips `Nominal.NomCat A`
with a symmetric semi-Cartesian monoidal structure whose monoidal unit is the terminal object.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `Nominal.SeparatedProd`: separated product carrier `X ∗ Y` of pairs with disjoint supports,
  equipped with `MulAction` and `NominalSet` instances.
- `Nominal.NomCat.sepProd`, `Nominal.NomCat.sepWhiskerLeft`, `Nominal.NomCat.sepWhiskerRight`,
  `Nominal.NomCat.terminalPt`, `Nominal.NomCat.sepLeftUnitor`, `Nominal.NomCat.sepRightUnitor`,
  `Nominal.NomCat.sepAssociator`, `Nominal.NomCat.sepBraiding`: separated monoidal data on
  `Nominal.NomCat A`.
- `Nominal.NomCat.instMonoidalCategory`, `Nominal.NomCat.instSemiCartesianMonoidalCategory`,
  `Nominal.NomCat.instSymmetricCategory`: symmetric semi-Cartesian monoidal structure on
  `Nominal.NomCat A`.
- `Nominal.NomCat.sepToProd`: canonical equivariant inclusion `X ⊗ Y ⟶ prodObj X Y` into the
  Cartesian product.

## Main results

- `Nominal.supp_separatedProd`: least finite support formula
  `supp A p = supp A p.fst ∪ supp A p.snd` over an infinite atom type `A`.
- `Nominal.NomCat.supp_map_subset`, `Nominal.NomCat.supp_terminalObj`: support monotonicity under
  equivariant maps and empty support of `terminalObj A`.
- `Nominal.NomCat.instMonoSepToProd`, `Nominal.NomCat.sepToProd_naturality`: `sepToProd` is a
  natural monomorphism from the separated product into the Cartesian product.
- `Nominal.exists_mem_separatedProd_atom`, `Nominal.not_disjoint_supp_diag`,
  `Nominal.not_surjective_sepToProd_atom`: non-vacuity and strict separation from Cartesian
  products over infinite atom types.

## References

- M. J. Gabbay and A. M. Pitts, *A new approach to abstract syntax involving binders*,
  Proc. 14th IEEE Symposium on Logic in Computer Science (1999), 214–224,
  doi:10.1109/LICS.1999.782617.
- A. M. Pitts, *Nominal Sets: Names and Symmetry in Computer Science*, Cambridge Tracts in
  Theoretical Computer Science **57**, Cambridge University Press (2013), Ch. 3,
  doi:10.1017/CBO9781139084673.
- M. Bojańczyk, B. Klin, and S. Lasota, *Automata theory in nominal sets*, Logical Methods in
  Computer Science **10** (2014), no. 3:4, doi:10.2168/LMCS-10(3:4)2014, arXiv:1402.0897.
- S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics **5**,
  Springer (1971), doi:10.1007/978-1-4612-9839-7.
- P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Oxford University Press
  (2002), doi:10.1093/oso/9780198515982.001.0001.

## Tags

nominal sets, separated product, freshness product, symmetric monoidal category,
semi-Cartesian monoidal category
-/

public section

namespace Nominal

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory PaperLib.Nominal
open scoped PaperLib.Nominal

universe u v

/-! ### Separated product of nominal sets -/

/-- The separated (freshness) product `X ∗ Y` of two `Perm.finitary A`-sets, consisting of pairs
`(x, y)` whose least finite supports are disjoint. -/
@[ext]
structure SeparatedProd (A : Type u) (X : Type v) (Y : Type v)
    [MulAction ↥(Equiv.Perm.finitary A) X] [MulAction ↥(Equiv.Perm.finitary A) Y] : Type v where
  /-- The first component of a separated pair. -/
  fst : X
  /-- The second component of a separated pair. -/
  snd : Y
  /-- Disjointness of least finite supports of the two components. -/
  disjoint_supp : Disjoint (supp A fst) (supp A snd)

section SeparatedProd

variable {A : Type u} {X : Type v} {Y : Type v}
  [MulAction ↥(Equiv.Perm.finitary A) X] [MulAction ↥(Equiv.Perm.finitary A) Y]

private lemma supp_smul_general (π : ↥(Equiv.Perm.finitary A)) (x : X) :
    supp A (π • x) = (π : Equiv.Perm A) '' supp A x := by
  have hsub : ∀ (σ : ↥(Equiv.Perm.finitary A)) (y : X),
      supp A (σ • y) ⊆ (σ : Equiv.Perm A) '' supp A y := by
    intro σ y a ha
    refine ⟨(σ⁻¹ : Equiv.Perm A) a, ?_, by simp [Equiv.Perm.inv_def]⟩
    rw [supp_def] at ha ⊢
    intro B ⟨hBfin, hBsupp⟩
    obtain ⟨b, hb, rfl⟩ := ha ((σ : Equiv.Perm A) '' B) ⟨hBfin.image _, hBsupp.smul σ⟩
    simpa [Equiv.Perm.inv_def] using hb
  refine Set.Subset.antisymm (hsub π x) ?_
  calc
    (π : Equiv.Perm A) '' supp A x = (π : Equiv.Perm A) '' supp A (π⁻¹ • (π • x)) := by
      rw [inv_smul_smul]
    _ ⊆ (π : Equiv.Perm A) '' ((π⁻¹ : Equiv.Perm A) '' supp A (π • x)) :=
      Set.image_mono (hsub π⁻¹ (π • x))
    _ = supp A (π • x) := by ext a; simp [Equiv.Perm.inv_def]

/-- Coordinatewise scalar action of finitary atom permutations on `SeparatedProd A X Y`. -/
instance SeparatedProd.instSMul :
    SMul ↥(Equiv.Perm.finitary A) (SeparatedProd A X Y) where
  smul π p :=
    ⟨π • p.fst, π • p.snd, by
      rw [supp_smul_general, supp_smul_general]
      exact Set.disjoint_image_of_injective (π : Equiv.Perm A).injective p.disjoint_supp⟩

@[simp]
lemma SeparatedProd.smul_fst (π : ↥(Equiv.Perm.finitary A)) (p : SeparatedProd A X Y) :
    (π • p).fst = π • p.fst := rfl

@[simp]
lemma SeparatedProd.smul_snd (π : ↥(Equiv.Perm.finitary A)) (p : SeparatedProd A X Y) :
    (π • p).snd = π • p.snd := rfl

/-- Coordinatewise group action of finitary atom permutations on `SeparatedProd A X Y`. -/
instance SeparatedProd.instMulAction :
    MulAction ↥(Equiv.Perm.finitary A) (SeparatedProd A X Y) where
  one_smul p := by ext <;> exact one_smul _ _
  mul_smul π σ p := by ext <;> exact mul_smul π σ _

/-- The separated product of two nominal sets is a nominal set under coordinatewise action. -/
instance SeparatedProd.instNominalSet [NominalSet A X] [NominalSet A Y] :
    NominalSet A (SeparatedProd A X Y) where
  exists_finite_supports p := by
    obtain ⟨B₁, hB₁, hs₁⟩ := NominalSet.exists_finite_supports (A := A) p.fst
    obtain ⟨B₂, hB₂, hs₂⟩ := NominalSet.exists_finite_supports (A := A) p.snd
    exact ⟨B₁ ∪ B₂, hB₁.union hB₂, fun π hπ ↦ SeparatedProd.ext
      (hs₁.mono Set.subset_union_left π hπ) (hs₂.mono Set.subset_union_right π hπ)⟩

/-- Over an infinite atom type `A`, the least finite support of a separated pair is the union of
the supports of its components. -/
@[simp]
theorem supp_separatedProd [Infinite A] [NominalSet A X] [NominalSet A Y]
    (p : SeparatedProd A X Y) :
    supp A p = supp A p.fst ∪ supp A p.snd := by
  have hfst : IsEquivariant A (SeparatedProd.fst : SeparatedProd A X Y → X) := fun _ _ ↦ rfl
  have hsnd : IsEquivariant A (SeparatedProd.snd : SeparatedProd A X Y → Y) := fun _ _ ↦ rfl
  refine Set.Subset.antisymm ?_ (Set.union_subset (hfst.supp_subset p) (hsnd.supp_subset p))
  refine supp_subset_of_supports ((supp_finite p.fst).union (supp_finite p.snd)) (fun π hπ ↦ ?_)
  exact SeparatedProd.ext ((supp_supports p.fst).mono Set.subset_union_left π hπ)
    ((supp_supports p.snd).mono Set.subset_union_right π hπ)

end SeparatedProd

/-! ### Symmetric semi-Cartesian monoidal structure on `NomCat A` -/

namespace NomCat

/-- The separated product of two objects in `NomCat A`. -/
@[expose] def sepProd {A : Type u} (X Y : NomCat.{u, v} A) : NomCat.{u, v} A :=
  of (SeparatedProd A X Y)

lemma sepProd_def {A : Type u} (X Y : NomCat.{u, v} A) :
    sepProd X Y = of (SeparatedProd A X Y) := rfl

@[simp]
lemma coe_sepProd {A : Type u} (X Y : NomCat.{u, v} A) :
    (sepProd X Y : Type v) = SeparatedProd A X Y := rfl

section Operations

variable {A : Type u}

/-- Morphisms in `NomCat A` do not enlarge least finite supports (without requiring
`Infinite A`). -/
theorem supp_map_subset {X Y : NomCat.{u, v} A} (f : X ⟶ Y) (x : X) :
    supp A (f x) ⊆ supp A x := by
  intro a ha
  rw [supp_def] at ha ⊢
  intro B ⟨hBfin, hBsupp⟩
  exact ha B ⟨hBfin, f.equivariant.supports hBsupp⟩

/-- Left whiskering for the separated product in `NomCat A`. -/
@[expose] def sepWhiskerLeft (X : NomCat.{u, v} A) {Y₁ Y₂ : NomCat.{u, v} A} (f : Y₁ ⟶ Y₂) :
    sepProd X Y₁ ⟶ sepProd X Y₂ :=
  Hom.mk
    (fun p : sepProd X Y₁ ↦
      ⟨p.fst, f p.snd, p.disjoint_supp.mono_right (supp_map_subset f p.snd)⟩)
    (fun π p ↦ SeparatedProd.ext rfl (f.equivariant π p.snd))

lemma sepWhiskerLeft_def (X : NomCat.{u, v} A) {Y₁ Y₂ : NomCat.{u, v} A} (f : Y₁ ⟶ Y₂) :
    sepWhiskerLeft X f =
      Hom.mk (X := sepProd X Y₁) (Y := sepProd X Y₂)
        (fun p : sepProd X Y₁ ↦
          ⟨p.fst, f p.snd, p.disjoint_supp.mono_right (supp_map_subset f p.snd)⟩)
        (fun π p ↦ SeparatedProd.ext rfl (f.equivariant π p.snd)) := rfl

@[simp]
lemma sepWhiskerLeft_fst (X : NomCat.{u, v} A) {Y₁ Y₂ : NomCat.{u, v} A} (f : Y₁ ⟶ Y₂)
    (p : sepProd X Y₁) : (sepWhiskerLeft X f p).fst = p.fst := rfl

@[simp]
lemma sepWhiskerLeft_snd (X : NomCat.{u, v} A) {Y₁ Y₂ : NomCat.{u, v} A} (f : Y₁ ⟶ Y₂)
    (p : sepProd X Y₁) : (sepWhiskerLeft X f p).snd = f p.snd := rfl

/-- Right whiskering for the separated product in `NomCat A`. -/
@[expose] def sepWhiskerRight {X₁ X₂ : NomCat.{u, v} A} (f : X₁ ⟶ X₂) (Y : NomCat.{u, v} A) :
    sepProd X₁ Y ⟶ sepProd X₂ Y :=
  Hom.mk
    (fun p : sepProd X₁ Y ↦
      ⟨f p.fst, p.snd, p.disjoint_supp.mono_left (supp_map_subset f p.fst)⟩)
    (fun π p ↦ SeparatedProd.ext (f.equivariant π p.fst) rfl)

lemma sepWhiskerRight_def {X₁ X₂ : NomCat.{u, v} A} (f : X₁ ⟶ X₂) (Y : NomCat.{u, v} A) :
    sepWhiskerRight f Y =
      Hom.mk (X := sepProd X₁ Y) (Y := sepProd X₂ Y)
        (fun p : sepProd X₁ Y ↦
          ⟨f p.fst, p.snd, p.disjoint_supp.mono_left (supp_map_subset f p.fst)⟩)
        (fun π p ↦ SeparatedProd.ext (f.equivariant π p.fst) rfl) := rfl

@[simp]
lemma sepWhiskerRight_fst {X₁ X₂ : NomCat.{u, v} A} (f : X₁ ⟶ X₂) (Y : NomCat.{u, v} A)
    (p : sepProd X₁ Y) : (sepWhiskerRight f Y p).fst = f p.fst := rfl

@[simp]
lemma sepWhiskerRight_snd {X₁ X₂ : NomCat.{u, v} A} (f : X₁ ⟶ X₂) (Y : NomCat.{u, v} A)
    (p : sepProd X₁ Y) : (sepWhiskerRight f Y p).snd = p.snd := rfl

/-- The unique element of the terminal nominal set `terminalObj A`. -/
@[expose] def terminalPt (A : Type u) : terminalObj.{u, v} A := PUnit.unit

/-- Every element of `terminalObj A` has empty least finite support. -/
@[simp]
theorem supp_terminalObj (u : terminalObj.{u, v} A) : supp A u = ∅ :=
  supp_punit (A := A) u

/-- Left unitor isomorphism `terminalObj A ∗ X ≅ X`. -/
@[expose] def sepLeftUnitor (X : NomCat.{u, v} A) : sepProd (terminalObj.{u, v} A) X ≅ X where
  hom := Hom.mk SeparatedProd.snd (fun _ _ ↦ rfl)
  inv :=
    Hom.mk
      (fun x : X ↦ ⟨terminalPt A, x, by
        rw [supp_terminalObj]
        exact Set.empty_disjoint _⟩)
      (fun _ _ ↦ rfl)
  hom_inv_id := by
    apply hom_ext
    intro p
    exact SeparatedProd.ext rfl rfl
  inv_hom_id := by apply hom_ext; intro x; rfl

lemma sepLeftUnitor_def (X : NomCat.{u, v} A) :
    sepLeftUnitor X =
      { hom := Hom.mk SeparatedProd.snd (fun _ _ ↦ rfl)
        inv :=
          Hom.mk (X := X) (Y := sepProd (terminalObj.{u, v} A) X)
            (fun x : X ↦ ⟨terminalPt A, x, by
              rw [supp_terminalObj]
              exact Set.empty_disjoint _⟩)
            (fun _ _ ↦ rfl)
        hom_inv_id := by
          apply hom_ext
          intro p
          exact SeparatedProd.ext rfl rfl
        inv_hom_id := by apply hom_ext; intro x; rfl } := rfl

@[simp]
lemma sepLeftUnitor_hom_apply (X : NomCat.{u, v} A) (p : sepProd (terminalObj.{u, v} A) X) :
    (sepLeftUnitor X).hom p = p.snd := rfl

@[simp]
lemma sepLeftUnitor_inv_snd (X : NomCat.{u, v} A) (x : X) :
    ((sepLeftUnitor X).inv x).snd = x := rfl

/-- Right unitor isomorphism `X ∗ terminalObj A ≅ X`. -/
@[expose] def sepRightUnitor (X : NomCat.{u, v} A) : sepProd X (terminalObj.{u, v} A) ≅ X where
  hom := Hom.mk SeparatedProd.fst (fun _ _ ↦ rfl)
  inv :=
    Hom.mk
      (fun x : X ↦ ⟨x, terminalPt A, by
        rw [supp_terminalObj]
        exact Set.disjoint_empty _⟩)
      (fun _ _ ↦ rfl)
  hom_inv_id := by
    apply hom_ext
    intro p
    exact SeparatedProd.ext rfl rfl
  inv_hom_id := by apply hom_ext; intro x; rfl

lemma sepRightUnitor_def (X : NomCat.{u, v} A) :
    sepRightUnitor X =
      { hom := Hom.mk SeparatedProd.fst (fun _ _ ↦ rfl)
        inv :=
          Hom.mk (X := X) (Y := sepProd X (terminalObj.{u, v} A))
            (fun x : X ↦ ⟨x, terminalPt A, by
              rw [supp_terminalObj]
              exact Set.disjoint_empty _⟩)
            (fun _ _ ↦ rfl)
        hom_inv_id := by
          apply hom_ext
          intro p
          exact SeparatedProd.ext rfl rfl
        inv_hom_id := by apply hom_ext; intro x; rfl } := rfl

@[simp]
lemma sepRightUnitor_hom_apply (X : NomCat.{u, v} A) (p : sepProd X (terminalObj.{u, v} A)) :
    (sepRightUnitor X).hom p = p.fst := rfl

@[simp]
lemma sepRightUnitor_inv_fst (X : NomCat.{u, v} A) (x : X) :
    ((sepRightUnitor X).inv x).fst = x := rfl

end Operations

section Monoidal

variable {A : Type u} [Infinite A]

/-- Associator isomorphism for the separated product in `NomCat A`. -/
@[expose] def sepAssociator (X Y Z : NomCat.{u, v} A) :
    sepProd (sepProd X Y) Z ≅ sepProd X (sepProd Y Z) where
  hom :=
    Hom.mk
      (fun p : sepProd (sepProd X Y) Z ↦
        have hpfst : supp A p.fst = supp A p.fst.fst ∪ supp A p.fst.snd :=
          supp_separatedProd p.fst
        have hxyz : Disjoint (supp A p.fst.fst ∪ supp A p.fst.snd) (supp A p.snd) :=
          hpfst ▸ p.disjoint_supp
        have hxz : Disjoint (supp A p.fst.fst) (supp A p.snd) :=
          hxyz.mono_left Set.subset_union_left
        have hyz : Disjoint (supp A p.fst.snd) (supp A p.snd) :=
          hxyz.mono_left Set.subset_union_right
        have hys : supp A (⟨p.fst.snd, p.snd, hyz⟩ : SeparatedProd A Y Z) =
            supp A p.fst.snd ∪ supp A p.snd := supp_separatedProd _
        ⟨p.fst.fst, ⟨p.fst.snd, p.snd, hyz⟩,
          hys.symm ▸ Disjoint.union_right p.fst.disjoint_supp hxz⟩)
      (fun _ _ ↦ rfl)
  inv :=
    Hom.mk
      (fun p : sepProd X (sepProd Y Z) ↦
        have hpsnd : supp A p.snd = supp A p.snd.fst ∪ supp A p.snd.snd :=
          supp_separatedProd p.snd
        have hxyz : Disjoint (supp A p.fst) (supp A p.snd.fst ∪ supp A p.snd.snd) :=
          hpsnd ▸ p.disjoint_supp
        have hxy : Disjoint (supp A p.fst) (supp A p.snd.fst) :=
          hxyz.mono_right Set.subset_union_left
        have hxz : Disjoint (supp A p.fst) (supp A p.snd.snd) :=
          hxyz.mono_right Set.subset_union_right
        have hxs : supp A (⟨p.fst, p.snd.fst, hxy⟩ : SeparatedProd A X Y) =
            supp A p.fst ∪ supp A p.snd.fst := supp_separatedProd _
        ⟨⟨p.fst, p.snd.fst, hxy⟩, p.snd.snd,
          hxs.symm ▸ Disjoint.union_left hxz p.snd.disjoint_supp⟩)
      (fun _ _ ↦ rfl)
  hom_inv_id := by
    apply hom_ext
    intro p
    exact SeparatedProd.ext (SeparatedProd.ext rfl rfl) rfl
  inv_hom_id := by
    apply hom_ext
    intro p
    exact SeparatedProd.ext rfl (SeparatedProd.ext rfl rfl)

@[simp]
lemma sepAssociator_hom_fst (X Y Z : NomCat.{u, v} A) (p : sepProd (sepProd X Y) Z) :
    ((sepAssociator X Y Z).hom p).fst = p.fst.fst := rfl

@[simp]
lemma sepAssociator_hom_snd_fst (X Y Z : NomCat.{u, v} A) (p : sepProd (sepProd X Y) Z) :
    ((sepAssociator X Y Z).hom p).snd.fst = p.fst.snd := rfl

@[simp]
lemma sepAssociator_hom_snd_snd (X Y Z : NomCat.{u, v} A) (p : sepProd (sepProd X Y) Z) :
    ((sepAssociator X Y Z).hom p).snd.snd = p.snd := rfl

@[simp]
lemma sepAssociator_inv_fst_fst (X Y Z : NomCat.{u, v} A) (p : sepProd X (sepProd Y Z)) :
    ((sepAssociator X Y Z).inv p).fst.fst = p.fst := rfl

@[simp]
lemma sepAssociator_inv_fst_snd (X Y Z : NomCat.{u, v} A) (p : sepProd X (sepProd Y Z)) :
    ((sepAssociator X Y Z).inv p).fst.snd = p.snd.fst := rfl

@[simp]
lemma sepAssociator_inv_snd (X Y Z : NomCat.{u, v} A) (p : sepProd X (sepProd Y Z)) :
    ((sepAssociator X Y Z).inv p).snd = p.snd.snd := rfl

/-- Monoidal category structure on `NomCat A` given by `sepProd` and `terminalObj A`. -/
instance instMonoidalCategory : MonoidalCategory (NomCat.{u, v} A) where
  tensorObj := sepProd
  whiskerLeft := sepWhiskerLeft
  whiskerRight := sepWhiskerRight
  tensorUnit := terminalObj.{u, v} A
  associator := sepAssociator
  leftUnitor := sepLeftUnitor
  rightUnitor := sepRightUnitor
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := by
    apply hom_ext
    intro p
    exact SeparatedProd.ext rfl rfl
  tensorHom_comp_tensorHom _ _ _ _ := by
    apply hom_ext
    intro p
    exact SeparatedProd.ext rfl rfl
  whiskerLeft_id _ _ := by
    apply hom_ext
    intro p
    exact SeparatedProd.ext rfl rfl
  id_whiskerRight _ _ := by
    apply hom_ext
    intro p
    exact SeparatedProd.ext rfl rfl
  associator_naturality _ _ _ := by
    apply hom_ext
    intro p
    exact SeparatedProd.ext rfl (SeparatedProd.ext rfl rfl)
  leftUnitor_naturality _ := by apply hom_ext; intro p; rfl
  rightUnitor_naturality _ := by apply hom_ext; intro p; rfl
  pentagon _ _ _ _ := by
    apply hom_ext
    intro p
    exact SeparatedProd.ext rfl (SeparatedProd.ext rfl (SeparatedProd.ext rfl rfl))
  triangle _ _ := by
    apply hom_ext
    intro p
    exact SeparatedProd.ext rfl rfl

@[simp]
lemma tensorObj_eq_sepProd (X Y : NomCat.{u, v} A) : X ⊗ Y = sepProd X Y := rfl

@[simp]
lemma tensorUnit_eq_terminalObj : (𝟙_ (NomCat.{u, v} A)) = terminalObj.{u, v} A := rfl

@[simp]
lemma tensorHom_fst {X₁ Y₁ X₂ Y₂ : NomCat.{u, v} A} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (p : (X₁ ⊗ X₂ : NomCat.{u, v} A)) : ((f ⊗ₘ g) p).fst = f p.fst := rfl

@[simp]
lemma tensorHom_snd {X₁ Y₁ X₂ Y₂ : NomCat.{u, v} A} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (p : (X₁ ⊗ X₂ : NomCat.{u, v} A)) : ((f ⊗ₘ g) p).snd = g p.snd := rfl

/-- Semi-Cartesian monoidal structure on `NomCat A`: the tensor unit is terminal and the projections
forget one coordinate of a separated pair. -/
instance instSemiCartesianMonoidalCategory :
    SemiCartesianMonoidalCategory (NomCat.{u, v} A) where
  isTerminalTensorUnit := isTerminalTerminalObj.{u, v} A
  fst X Y := Hom.mk (fun p : sepProd X Y ↦ p.fst) (fun _ _ ↦ rfl)
  snd X Y := Hom.mk (fun p : sepProd X Y ↦ p.snd) (fun _ _ ↦ rfl)
  fst_def _ _ := by
    apply hom_ext
    intro p
    rw [isTerminalTerminalObj_from]
    rfl
  snd_def _ _ := by
    apply hom_ext
    intro p
    rw [isTerminalTerminalObj_from]
    rfl

/-- Braiding isomorphism `X ⊗ Y ≅ Y ⊗ X` swapping the two components of a separated pair. -/
@[expose] def sepBraiding (X Y : NomCat.{u, v} A) : X ⊗ Y ≅ Y ⊗ X where
  hom := Hom.mk (fun p : sepProd X Y ↦ ⟨p.snd, p.fst, p.disjoint_supp.symm⟩) (fun _ _ ↦ rfl)
  inv := Hom.mk (fun p : sepProd Y X ↦ ⟨p.snd, p.fst, p.disjoint_supp.symm⟩) (fun _ _ ↦ rfl)
  hom_inv_id := by
    apply hom_ext
    intro p
    exact SeparatedProd.ext rfl rfl
  inv_hom_id := by
    apply hom_ext
    intro p
    exact SeparatedProd.ext rfl rfl

lemma sepBraiding_def (X Y : NomCat.{u, v} A) :
    sepBraiding X Y =
      { hom := Hom.mk (fun p : sepProd X Y ↦ ⟨p.snd, p.fst, p.disjoint_supp.symm⟩) (fun _ _ ↦ rfl)
        inv := Hom.mk (fun p : sepProd Y X ↦ ⟨p.snd, p.fst, p.disjoint_supp.symm⟩) (fun _ _ ↦ rfl)
        hom_inv_id := by
          apply hom_ext
          intro p
          exact SeparatedProd.ext rfl rfl
        inv_hom_id := by
          apply hom_ext
          intro p
          exact SeparatedProd.ext rfl rfl } := rfl

@[simp]
lemma sepBraiding_hom_fst (X Y : NomCat.{u, v} A) (p : (X ⊗ Y : NomCat.{u, v} A)) :
    ((sepBraiding X Y).hom p).fst = p.snd := rfl

@[simp]
lemma sepBraiding_hom_snd (X Y : NomCat.{u, v} A) (p : (X ⊗ Y : NomCat.{u, v} A)) :
    ((sepBraiding X Y).hom p).snd = p.fst := rfl

@[simp]
lemma sepBraiding_inv_fst (X Y : NomCat.{u, v} A) (p : (Y ⊗ X : NomCat.{u, v} A)) :
    ((sepBraiding X Y).inv p).fst = p.snd := rfl

@[simp]
lemma sepBraiding_inv_snd (X Y : NomCat.{u, v} A) (p : (Y ⊗ X : NomCat.{u, v} A)) :
    ((sepBraiding X Y).inv p).snd = p.fst := rfl

/-- Symmetric monoidal structure on `NomCat A` for the separated product. -/
instance instSymmetricCategory : SymmetricCategory (NomCat.{u, v} A) where
  braiding := sepBraiding
  braiding_naturality_right _ _ _ _ := by
    apply hom_ext
    intro p
    exact SeparatedProd.ext rfl rfl
  braiding_naturality_left _ _ := by
    apply hom_ext
    intro p
    exact SeparatedProd.ext rfl rfl
  hexagon_forward _ _ _ := by
    apply hom_ext
    intro p
    exact SeparatedProd.ext rfl (SeparatedProd.ext rfl rfl)
  hexagon_reverse _ _ _ := by
    apply hom_ext
    intro p
    exact SeparatedProd.ext (SeparatedProd.ext rfl rfl) rfl
  symmetry _ _ := by
    apply hom_ext
    intro p
    exact SeparatedProd.ext rfl rfl

/-- Canonical equivariant inclusion `X ⊗ Y ⟶ prodObj X Y` from the separated product into the
Cartesian product. -/
@[expose] def sepToProd (X Y : NomCat.{u, v} A) : X ⊗ Y ⟶ prodObj X Y :=
  Hom.mk (fun p : sepProd X Y ↦ (p.fst, p.snd)) (fun _ _ ↦ rfl)

lemma sepToProd_def (X Y : NomCat.{u, v} A) :
    sepToProd X Y = Hom.mk (fun p : sepProd X Y ↦ (p.fst, p.snd)) (fun _ _ ↦ rfl) := rfl

@[simp]
lemma sepToProd_apply (X Y : NomCat.{u, v} A) (p : (X ⊗ Y : NomCat.{u, v} A)) :
    sepToProd X Y p = (p.fst, p.snd) := rfl

/-- The canonical map `sepToProd X Y : X ⊗ Y ⟶ prodObj X Y` is a monomorphism. -/
instance instMonoSepToProd (X Y : NomCat.{u, v} A) : Mono (sepToProd X Y) :=
  mono_of_injective (sepToProd X Y) fun _ _ h ↦
    SeparatedProd.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Naturality of the canonical inclusion `sepToProd` from separated products to Cartesian
products. -/
theorem sepToProd_naturality {X₁ X₂ Y₁ Y₂ : NomCat.{u, v} A}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g) ≫ sepToProd Y₁ Y₂ = sepToProd X₁ X₂ ≫ prodMap f g := by
  apply hom_ext
  intro p
  rfl

end Monoidal

end NomCat

/-! ### Non-vacuity and strict separation from Cartesian products -/

/-- Over an infinite atom type `A`, the separated product `A ∗ A` is nonempty (witnessed by any
pair of distinct atoms). -/
theorem exists_mem_separatedProd_atom {A : Type u} [Infinite A] :
    Nonempty (SeparatedProd A A A) := by
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  obtain ⟨b, hba⟩ := exists_ne a
  refine ⟨⟨a, b, ?_⟩⟩
  rw [supp_atom, supp_atom]
  exact Set.disjoint_singleton.mpr hba.symm

/-- Over an infinite atom type `A`, no diagonal pair `(a, a)` has disjoint supports: the support of
an atom is `{a}`, which is never disjoint from itself. -/
theorem not_disjoint_supp_diag {A : Type u} [Infinite A] (a : A) :
    ¬ Disjoint (supp A a) (supp A a) := by
  rw [supp_atom, disjoint_self, Set.bot_eq_empty]
  exact Set.singleton_ne_empty a

/-- Over an infinite atom type `A`, the canonical monomorphism `sepToProd (of A) (of A)` is not
surjective, witnessing that the separated product `A ∗ A` is strictly smaller than `A × A`. -/
theorem not_surjective_sepToProd_atom {A : Type u} [Infinite A] :
    ¬ Function.Surjective
        (NomCat.sepToProd (NomCat.of (A := A) A) (NomCat.of (A := A) A)).toFun := by
  intro hsurj
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  obtain ⟨p, hp⟩ := hsurj (a, a)
  have hfst : p.fst = a := congrArg Prod.fst hp
  have hsnd : p.snd = a := congrArg Prod.snd hp
  have hdisj := p.disjoint_supp
  rw [hfst, hsnd] at hdisj
  exact not_disjoint_supp_diag a hdisj

end Nominal
