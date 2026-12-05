module

public import PaperLib.CategoryTheory.Monoidal.ReverseDerivative.CartesianRevDeriv
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.Data.Matrix.Basic

/-!
# Differential-Linear Morphisms, Reverse Dagger Calculus, and the Linear Subcategory

This module develops the theory of differential-linear morphisms (`IsRevDiffLinear`) and the
reverse dagger combinator (`revDagger`) in an arbitrary Cartesian reverse derivative category,
constructs the wide subcategory `LinCat C` of differential-linear morphisms together with its
symmetric monoidal, Cartesian left-additive, bilinear, and dagger structures, and instantiates
the theory on the concrete matrix benchmark category `MatrixCRDCat R`. All results are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Every theorem on `IsRevDiffLinear`, `revDagger`, and `LinCat C` is derived purely from axioms
**RD.1**--**RD.7** of `PaperLib.CategoryTheory.CartesianRevDerivCategory`:
- A morphism `f : X ⟶ Y` satisfies `IsRevDiffLinear f` (`fwdDeriv f = snd X X ≫ f`) if and
  only if `revDeriv f = snd X Y ≫ revDagger f` and `revDagger (revDagger f) = f`.
- Differential-linear morphisms preserve addition and zero under postcomposition (`zero_comp`,
  `add_comp`) as well as precomposition, and are closed under identities, composition, addition,
  zero, projections, injections, terminal maps, pairing, monoidal products, associators, unitors,
  and braidings.
- `revDagger` defines an additive contravariant involution on differential-linear morphisms
  turning binary products in `LinCat C` into dagger biproducts (`revDagger_fst`,
  `revDagger_snd`, `revDagger_inl`, `revDagger_inr`, `revDagger_tensorHom`).
- `MatrixCRDCat R` (with objects `ℕ` and morphisms `m ⟶ n` given by `n × m` matrices over a
  commutative semiring `R` under `A ≫ B = B * A`) forms a nontrivial
  `CartesianRevDerivCategory` in which every morphism is differential-linear with
  `revDagger A = Aᵀ`, witnessed over `ℤ` by a concrete `2 × 2` shear matrix satisfying
  `revDagger A ≠ A`.

## Main definitions

- `PaperLib.CategoryTheory.IsRevDiffLinear`: differential-linear morphisms
  (`fwdDeriv f = snd X X ≫ f`).
- `PaperLib.CategoryTheory.revDagger`: reverse dagger combinator
  `CartesianLeftAdditive.inr X Y ≫ revDeriv f : Y ⟶ X`.
- `PaperLib.CategoryTheory.revDiffLinearProperty`, `PaperLib.CategoryTheory.LinCat`,
  `PaperLib.CategoryTheory.LinCat.of`, `PaperLib.CategoryTheory.LinCat.inclusion`,
  `PaperLib.CategoryTheory.LinCat.homMk`,
  `PaperLib.CategoryTheory.LinCat.instCartesianMonoidalCategory`,
  `PaperLib.CategoryTheory.LinCat.instBraidedCategory`,
  `PaperLib.CategoryTheory.LinCat.instSymmetricCategory`,
  `PaperLib.CategoryTheory.LinCat.instCartesianLeftAdditive`,
  `PaperLib.CategoryTheory.LinCat.dagger`: the wide subcategory of differential-linear morphisms,
  its symmetric Cartesian monoidal and bilinear additive structures, and its dagger combinator.
- `PaperLib.CategoryTheory.MatrixCRDCat`, `PaperLib.CategoryTheory.MatrixCRDCat.of`,
  `PaperLib.CategoryTheory.MatrixCRDCat.instCategory`,
  `PaperLib.CategoryTheory.MatrixCRDCat.projLeft`,
  `PaperLib.CategoryTheory.MatrixCRDCat.projRight`,
  `PaperLib.CategoryTheory.MatrixCRDCat.pairLift`,
  `PaperLib.CategoryTheory.MatrixCRDCat.terminalLimitCone`,
  `PaperLib.CategoryTheory.MatrixCRDCat.binaryProductLimitCone`,
  `PaperLib.CategoryTheory.MatrixCRDCat.instCartesianMonoidalCategory`,
  `PaperLib.CategoryTheory.MatrixCRDCat.instCartesianLeftAdditive`,
  `PaperLib.CategoryTheory.MatrixCRDCat.tr`,
  `PaperLib.CategoryTheory.MatrixCRDCat.instCartesianRevDerivCategory`,
  `PaperLib.CategoryTheory.MatrixCRDCat.intShearMatrix`: concrete matrix CRDC benchmark and
  non-self-adjoint `2 × 2` integer shear matrix.

## Main results

- `PaperLib.CategoryTheory.isRevDiffLinear_def`,
  `PaperLib.CategoryTheory.isRevDiffLinear_iff`, `PaperLib.CategoryTheory.revDagger_def`:
  characterization and unfolding equations for `IsRevDiffLinear` and `revDagger`.
- `PaperLib.CategoryTheory.revDeriv_eq_snd_comp_revDagger`,
  `PaperLib.CategoryTheory.revDagger_revDagger`,
  `PaperLib.CategoryTheory.isRevDiffLinear_iff_revDeriv_and_revDagger`,
  `PaperLib.CategoryTheory.IsRevDiffLinear.isRevDiffLinear_revDagger`: dagger characterization
  and involution for differential-linear morphisms.
- `PaperLib.CategoryTheory.IsRevDiffLinear.zero_comp`,
  `PaperLib.CategoryTheory.IsRevDiffLinear.add_comp`: preservation of zero and addition on the
  left of diagrammatic composition by differential-linear morphisms.
- `PaperLib.CategoryTheory.revDagger_id`, `PaperLib.CategoryTheory.revDagger_comp`,
  `PaperLib.CategoryTheory.revDagger_zero`, `PaperLib.CategoryTheory.revDagger_add`,
  `PaperLib.CategoryTheory.revDagger_fst`, `PaperLib.CategoryTheory.revDagger_snd`,
  `PaperLib.CategoryTheory.revDagger_inl`, `PaperLib.CategoryTheory.revDagger_inr`,
  `PaperLib.CategoryTheory.revDagger_lift`, `PaperLib.CategoryTheory.revDagger_tensorHom`:
  dagger calculus rules.
- `PaperLib.CategoryTheory.LinCat.comp_add`, `PaperLib.CategoryTheory.LinCat.add_comp`,
  `PaperLib.CategoryTheory.LinCat.dagger_comp`,
  `PaperLib.CategoryTheory.LinCat.dagger_dagger`: bilinear composition and dagger functoriality
  API for `LinCat C`.
- `PaperLib.CategoryTheory.MatrixCRDCat.instIsRevDiffLinear`,
  `PaperLib.CategoryTheory.MatrixCRDCat.revDagger_eq_transpose`,
  `PaperLib.CategoryTheory.MatrixCRDCat.intShearMatrix_revDagger_ne_self`: differential-linearity
  in `MatrixCRDCat R`, identification of `revDagger` with matrix transpose, and non-self-adjoint
  `2 × 2` integer witness.

## References

- R. F. Blute, J. R. B. Cockett, and R. A. G. Seely, *Cartesian Differential Categories*,
  Theory and Applications of Categories **22** (2009), no. 23, 622--672.
  DOI: `10.70930/tac/y9rglypb`.
- J. R. B. Cockett, G. S. H. Cruttwell, J. Gallagher, J.-S. P. Lemay, B. MacAdam, G. D. Plotkin,
  and D. Pronk, *Reverse Derivative Categories*, 28th EACSL Annual Conference on Computer Science
  Logic (CSL 2020), LIPIcs **152** (2020), 18:1--18:16. DOI: `10.4230/lipics.csl.2020.18`.
-/

public section

open CategoryTheory
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory CategoryTheory.Limits

namespace PaperLib.CategoryTheory

open scoped PaperLib.CategoryTheory.CartesianLeftAdditive

universe v u

section RevDiffLinearAndDagger

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianRevDerivCategory C]

/-- A morphism `f : X ⟶ Y` in a Cartesian reverse derivative category is *differential-linear*
if its induced forward Cartesian derivative depends only on the direction component via
`fwdDeriv f = snd X X ≫ f`. -/
class IsRevDiffLinear {X Y : C} (f : X ⟶ Y) : Prop where
  /-- Forward derivative linearity identity `D[f] = snd X X ≫ f`. -/
  fwdDeriv_eq : fwdDeriv f = snd X X ≫ f

/-- Unfolding characterization of `PaperLib.CategoryTheory.IsRevDiffLinear`. -/
theorem isRevDiffLinear_def {X Y : C} (f : X ⟶ Y) : IsRevDiffLinear f ↔ fwdDeriv f = snd X X ≫ f :=
  ⟨fun h ↦ h.fwdDeriv_eq, fun h ↦ ⟨h⟩⟩

@[grind =]
theorem isRevDiffLinear_iff {X Y : C} (f : X ⟶ Y) : IsRevDiffLinear f ↔ fwdDeriv f = snd X X ≫ f :=
  isRevDiffLinear_def f

/-- The *reverse dagger* `f† : Y ⟶ X` of a morphism `f : X ⟶ Y` in a Cartesian reverse derivative
category, defined by evaluating `revDeriv f` at zero basepoint: `inr X Y ≫ revDeriv f`. -/
@[expose]
def revDagger {X Y : C} (f : X ⟶ Y) : Y ⟶ X := CartesianLeftAdditive.inr X Y ≫ revDeriv f

/-- Unfolding equation for `PaperLib.CategoryTheory.revDagger`. -/
theorem revDagger_def {X Y : C} (f : X ⟶ Y) :
    revDagger f = CartesianLeftAdditive.inr X Y ≫ revDeriv f := rfl

private lemma revDeriv_snd_comp (X : C) {Y Z : C} (g : Y ⟶ Z) :
    revDeriv (snd X Y ≫ g) = (snd X Y ⊗ₘ 𝟙 Z) ≫ revDeriv g ≫ CartesianLeftAdditive.inr X Y := by
  rw [revDeriv_comp, revDeriv_snd, lift_whiskerLeft_assoc, lift_snd_assoc,
    ← Category.assoc _ (revDeriv g), ← Category.comp_id (snd (X ⊗ Y) Z), lift_fst_comp_snd_comp]

private lemma revDeriv_snd_comp_snd (X : C) {Y Z : C} (g : Y ⟶ Z) :
    revDeriv (snd X Y ≫ g) ≫ snd X Y = (snd X Y ⊗ₘ 𝟙 Z) ≫ revDeriv g := by
  rw [revDeriv_snd_comp, Category.assoc, Category.assoc, CartesianLeftAdditive.inr_snd,
    Category.comp_id]

private lemma rd6_snd_component {X Y : C} (f : X ⟶ Y) :
    (fst X Y ⊗ₘ 𝟙 Y) ≫ revDeriv f =
      (CartesianLeftAdditive.inl (X ⊗ Y) X ⊗ₘ 𝟙 Y) ≫
        revDeriv (revDeriv (revDeriv f) ≫ snd X Y) ≫ snd (X ⊗ Y) X := by
  have hF :
      revDeriv (revDeriv f) =
        lift (revDeriv (revDeriv f) ≫ fst X Y) (revDeriv (revDeriv f) ≫ snd X Y) :=
    (lift_comp_fst_snd _).symm
  have hrd6 := (revDeriv_revDeriv_revDeriv_snd f).symm
  conv_rhs at hrd6 =>
    rw [hF, revDeriv_lift, CartesianLeftAdditive.add_snd, CartesianLeftAdditive.comp_add]
  have hzero_term :
      (CartesianLeftAdditive.inl (X ⊗ Y) X ⊗ₘ CartesianLeftAdditive.inr X Y) ≫
          (lift (fst ((X ⊗ Y) ⊗ X) (X ⊗ Y)) (snd ((X ⊗ Y) ⊗ X) (X ⊗ Y) ≫ fst X Y) ≫
            revDeriv (revDeriv (revDeriv f) ≫ fst X Y)) ≫ snd (X ⊗ Y) X = 0 := by
    have hpre0 :
        (CartesianLeftAdditive.inl (X ⊗ Y) X ⊗ₘ CartesianLeftAdditive.inr X Y) ≫
            lift (fst ((X ⊗ Y) ⊗ X) (X ⊗ Y)) (snd ((X ⊗ Y) ⊗ X) (X ⊗ Y) ≫ fst X Y) =
          lift (fst (X ⊗ Y) Y ≫ CartesianLeftAdditive.inl (X ⊗ Y) X) 0 := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [Category.assoc, ← Category.assoc _ (lift _ _), hpre0, ← Category.assoc (lift _ 0),
      lift_zero_revDeriv, CartesianLeftAdditive.zero_snd]
  have hsnd_term :
      (CartesianLeftAdditive.inl (X ⊗ Y) X ⊗ₘ CartesianLeftAdditive.inr X Y) ≫
          lift (fst ((X ⊗ Y) ⊗ X) (X ⊗ Y)) (snd ((X ⊗ Y) ⊗ X) (X ⊗ Y) ≫ snd X Y) =
        CartesianLeftAdditive.inl (X ⊗ Y) X ⊗ₘ 𝟙 Y := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hzero_term, zero_add, Category.assoc, ← Category.assoc _ (lift _ _), hsnd_term] at hrd6
  exact hrd6

/-- Proposition 24 / Lemma 21(i) of Cockett et al.: if `f : X ⟶ Y` is differential-linear, then
`revDeriv f = snd X Y ≫ revDagger f`. -/
theorem revDeriv_eq_snd_comp_revDagger {X Y : C} (f : X ⟶ Y) [hf : IsRevDiffLinear f] :
    revDeriv f = snd X Y ≫ revDagger f := by
  have hsnd : revDeriv (revDeriv f) ≫ snd X Y = snd (X ⊗ Y) X ≫ f := by
    rw [revDeriv_revDeriv_snd, hf.fwdDeriv_eq, tensorHom_snd_assoc, Category.id_comp]
  have h1 := rd6_snd_component f
  rw [hsnd, revDeriv_snd_comp_snd, tensorHom_comp_tensorHom_assoc,
    CartesianLeftAdditive.inl_snd, Category.comp_id] at h1
  have h0id : (0 : X ⊗ Y ⟶ X) ⊗ₘ 𝟙 Y = snd (X ⊗ Y) Y ≫ CartesianLeftAdditive.inr X Y := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h0id, Category.assoc, ← revDagger_def] at h1
  have heval := congrArg (fun m ↦ lift (fst X Y ≫ CartesianLeftAdditive.inl X Y) (snd X Y) ≫ m) h1
  have hleft :
      lift (fst X Y ≫ CartesianLeftAdditive.inl X Y) (snd X Y) ≫ (fst X Y ⊗ₘ 𝟙 Y) = 𝟙 (X ⊗ Y) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← Category.assoc, hleft, Category.id_comp, lift_snd_assoc] at heval
  exact heval

private lemma fwdDeriv_of_revDeriv_eq_snd_comp {X Y : C} {f : X ⟶ Y} {g : Y ⟶ X}
    (h : revDeriv f = snd X Y ≫ g) :
    fwdDeriv f = snd X X ≫ revDagger g := by
  rw [fwdDeriv_def, h, revDeriv_snd_comp_snd, tensorHom_comp_tensorHom_assoc,
    CartesianLeftAdditive.inl_snd, Category.comp_id]
  have h0id : (0 : X ⟶ Y) ⊗ₘ 𝟙 X = snd X X ≫ CartesianLeftAdditive.inr Y X := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h0id, Category.assoc, ← revDagger_def]

/-- The reverse dagger is involutive on differential-linear morphisms: `(f†)† = f`. -/
@[simp]
theorem revDagger_revDagger {X Y : C} (f : X ⟶ Y) [hf : IsRevDiffLinear f] :
    revDagger (revDagger f) = f := by
  have hfwd := fwdDeriv_of_revDeriv_eq_snd_comp (revDeriv_eq_snd_comp_revDagger f)
  rw [hf.fwdDeriv_eq] at hfwd
  have heval := congrArg (fun m ↦ CartesianLeftAdditive.inr X X ≫ m) hfwd
  simpa using heval.symm

/-- Characterization of differential-linearity via the reverse derivative and reverse dagger:
`IsRevDiffLinear f` holds if and only if `revDeriv f = snd X Y ≫ revDagger f` and
`revDagger (revDagger f) = f`. -/
theorem isRevDiffLinear_iff_revDeriv_and_revDagger {X Y : C} (f : X ⟶ Y) :
    IsRevDiffLinear f ↔ revDeriv f = snd X Y ≫ revDagger f ∧ revDagger (revDagger f) = f := by
  constructor
  · intro hf
    exact ⟨revDeriv_eq_snd_comp_revDagger f, revDagger_revDagger f⟩
  · rintro ⟨hrev, hdag⟩
    rw [isRevDiffLinear_iff, fwdDeriv_of_revDeriv_eq_snd_comp hrev, hdag]

/-- If `f : X ⟶ Y` is differential-linear, then `revDagger f : Y ⟶ X` is also
differential-linear. -/
instance IsRevDiffLinear.isRevDiffLinear_revDagger {X Y : C} (f : X ⟶ Y) [hf : IsRevDiffLinear f] :
    IsRevDiffLinear (revDagger f) := by
  have hsnd : revDeriv (revDeriv f) ≫ snd X Y = snd (X ⊗ Y) X ≫ f := by
    rw [revDeriv_revDeriv_snd, hf.fwdDeriv_eq, tensorHom_snd_assoc, Category.id_comp]
  have hrev_dag : revDeriv (revDagger f) = snd Y X ≫ revDagger (revDagger f) := by
    conv_lhs => rw [revDagger_def]
    rw [revDeriv_comp, revDeriv_inr, lift_whiskerLeft_assoc, lift_snd_assoc,
      Category.assoc, hsnd, lift_snd_assoc, revDagger_revDagger]
  rw [isRevDiffLinear_iff_revDeriv_and_revDagger]
  exact ⟨hrev_dag, congrArg revDagger (revDagger_revDagger f)⟩

/-- Differential-linear morphisms preserve zero morphisms on the left (`0 ≫ f = 0`). -/
@[reassoc]
theorem IsRevDiffLinear.zero_comp {W X Y : C} (f : X ⟶ Y) [IsRevDiffLinear f] :
    (0 : W ⟶ X) ≫ f = 0 := by
  have hf : f = CartesianLeftAdditive.inr Y X ≫ revDeriv (revDagger f) := by
    rw [← revDagger_def, revDagger_revDagger]
  rw [hf, ← Category.assoc, CartesianLeftAdditive.comp_inr, lift_zero_revDeriv]

/-- Differential-linear morphisms distribute over addition on the left
(`(a + b) ≫ f = a ≫ f + b ≫ f`). -/
@[reassoc]
theorem IsRevDiffLinear.add_comp {W X Y : C} (f : X ⟶ Y) [IsRevDiffLinear f] (a b : W ⟶ X) :
    (a + b) ≫ f = a ≫ f + b ≫ f := by
  have hf : f = CartesianLeftAdditive.inr Y X ≫ revDeriv (revDagger f) := by
    rw [← revDagger_def, revDagger_revDagger]
  have h0 := lift_add_revDeriv (revDagger f) (0 : W ⟶ Y) a b
  rw [← CartesianLeftAdditive.comp_inr, ← CartesianLeftAdditive.comp_inr,
    ← CartesianLeftAdditive.comp_inr, Category.assoc, Category.assoc, Category.assoc, ← hf] at h0
  exact h0

private lemma revDeriv_comp_of_eq_snd_comp {X Y Z : C} {u : X ⟶ Y} {v : Y ⟶ Z}
    (hu : revDeriv u = snd X Y ≫ revDagger u) (hv : revDeriv v = snd Y Z ≫ revDagger v) :
    revDeriv (u ≫ v) = snd X Z ≫ revDagger v ≫ revDagger u := by
  rw [revDeriv_comp, hv, hu]
  simp

private lemma revDagger_comp_of_eq_snd_comp {X Y Z : C} {u : X ⟶ Y} {v : Y ⟶ Z}
    (hu : revDeriv u = snd X Y ≫ revDagger u) (hv : revDeriv v = snd Y Z ≫ revDagger v) :
    revDagger (u ≫ v) = revDagger v ≫ revDagger u := by
  rw [revDagger_def, revDeriv_comp_of_eq_snd_comp hu hv, CartesianLeftAdditive.inr_snd_assoc]

/-- Identity morphisms are differential-linear. -/
instance instIsRevDiffLinearId (X : C) : IsRevDiffLinear (𝟙 X) where
  fwdDeriv_eq := by simp

/-- Composites of differential-linear morphisms are differential-linear. -/
instance instIsRevDiffLinearComp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsRevDiffLinear f] [IsRevDiffLinear g] : IsRevDiffLinear (f ≫ g) := by
  have hdag : revDagger (f ≫ g) = revDagger g ≫ revDagger f :=
    revDagger_comp_of_eq_snd_comp
      (revDeriv_eq_snd_comp_revDagger f) (revDeriv_eq_snd_comp_revDagger g)
  have hrev : revDeriv (f ≫ g) = snd X Z ≫ revDagger (f ≫ g) := by
    rw [hdag]
    exact revDeriv_comp_of_eq_snd_comp
      (revDeriv_eq_snd_comp_revDagger f) (revDeriv_eq_snd_comp_revDagger g)
  have hdag_dag : revDagger (revDagger (f ≫ g)) = f ≫ g := by
    rw [hdag,
      revDagger_comp_of_eq_snd_comp
        (revDeriv_eq_snd_comp_revDagger (revDagger g))
        (revDeriv_eq_snd_comp_revDagger (revDagger f)),
      revDagger_revDagger, revDagger_revDagger]
  exact (isRevDiffLinear_iff_revDeriv_and_revDagger (f ≫ g)).2 ⟨hrev, hdag_dag⟩

/-- Zero morphisms are differential-linear. -/
instance instIsRevDiffLinearZero (X Y : C) : IsRevDiffLinear (0 : X ⟶ Y) where
  fwdDeriv_eq := by simp

/-- Sums of differential-linear morphisms are differential-linear. -/
instance instIsRevDiffLinearAdd {X Y : C} (f g : X ⟶ Y) [hf : IsRevDiffLinear f]
    [hg : IsRevDiffLinear g] : IsRevDiffLinear (f + g) where
  fwdDeriv_eq := by
    rw [fwdDeriv_add, hf.fwdDeriv_eq, hg.fwdDeriv_eq, CartesianLeftAdditive.comp_add]

/-- Natural scalar multiples of differential-linear morphisms are differential-linear. -/
instance instIsRevDiffLinearNsmul {X Y : C} (n : ℕ) (f : X ⟶ Y) [IsRevDiffLinear f] :
    IsRevDiffLinear (n • f) := by
  induction n with
  | zero => rw [zero_smul]; infer_instance
  | succ k _ => rw [succ_nsmul]; infer_instance

/-- First projections `fst X Y` are differential-linear. -/
instance instIsRevDiffLinearFst (X Y : C) : IsRevDiffLinear (fst X Y) where
  fwdDeriv_eq := fwdDeriv_fst X Y

/-- Second projections `snd X Y` are differential-linear. -/
instance instIsRevDiffLinearSnd (X Y : C) : IsRevDiffLinear (snd X Y) where
  fwdDeriv_eq := fwdDeriv_snd X Y

/-- Terminal morphisms `toUnit X` are differential-linear. -/
instance instIsRevDiffLinearToUnit (X : C) : IsRevDiffLinear (toUnit X) where
  fwdDeriv_eq := toUnit_unique _ _

/-- Binary product pairings of differential-linear morphisms are differential-linear. -/
instance instIsRevDiffLinearLift {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z)
    [hf : IsRevDiffLinear f] [hg : IsRevDiffLinear g] : IsRevDiffLinear (lift f g) where
  fwdDeriv_eq := by rw [fwdDeriv_lift, hf.fwdDeriv_eq, hg.fwdDeriv_eq, comp_lift]

/-- Canonical first injections `inl X Y` are differential-linear. -/
instance instIsRevDiffLinearInl (X Y : C) : IsRevDiffLinear (CartesianLeftAdditive.inl X Y) := by
  rw [CartesianLeftAdditive.inl_def]; infer_instance

/-- Canonical second injections `inr X Y` are differential-linear. -/
instance instIsRevDiffLinearInr (X Y : C) : IsRevDiffLinear (CartesianLeftAdditive.inr X Y) := by
  rw [CartesianLeftAdditive.inr_def]; infer_instance

/-- Cartesian monoidal products `f ⊗ₘ g` of differential-linear morphisms are
differential-linear. -/
instance instIsRevDiffLinearTensorHom {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    [IsRevDiffLinear f] [IsRevDiffLinear g] : IsRevDiffLinear (f ⊗ₘ g) := by
  rw [← lift_fst_comp_snd_comp]; infer_instance

/-- Left whiskerings `X ◁ g` of differential-linear morphisms are differential-linear. -/
instance instIsRevDiffLinearWhiskerLeft (X : C) {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂) [IsRevDiffLinear g] :
    IsRevDiffLinear (X ◁ g) := by
  have h : X ◁ g = lift (fst X Y₁) (snd X Y₁ ≫ g) := by ext <;> simp
  rw [h]; infer_instance

/-- Right whiskerings `f ▷ Y` of differential-linear morphisms are differential-linear. -/
instance instIsRevDiffLinearWhiskerRight {X₁ X₂ : C} (f : X₁ ⟶ X₂) [IsRevDiffLinear f] (Y : C) :
    IsRevDiffLinear (f ▷ Y) := by
  have h : f ▷ Y = lift (fst X₁ Y ≫ f) (snd X₁ Y) := by ext <;> simp
  rw [h]; infer_instance

/-- Forward associators `(α_ X Y Z).hom` are differential-linear. -/
instance instIsRevDiffLinearAssociatorHom (X Y Z : C) : IsRevDiffLinear (α_ X Y Z).hom := by
  have h : (α_ X Y Z).hom =
      lift (fst (X ⊗ Y) Z ≫ fst X Y) (lift (fst (X ⊗ Y) Z ≫ snd X Y) (snd (X ⊗ Y) Z)) := by
    ext <;> simp
  rw [h]; infer_instance

/-- Inverse associators `(α_ X Y Z).inv` are differential-linear. -/
instance instIsRevDiffLinearAssociatorInv (X Y Z : C) : IsRevDiffLinear (α_ X Y Z).inv := by
  have h : (α_ X Y Z).inv =
      lift (lift (fst X (Y ⊗ Z)) (snd X (Y ⊗ Z) ≫ fst Y Z)) (snd X (Y ⊗ Z) ≫ snd Y Z) := by
    ext <;> simp
  rw [h]; infer_instance

/-- Forward left unitors `(λ_ X).hom` are differential-linear. -/
instance instIsRevDiffLinearLeftUnitorHom (X : C) : IsRevDiffLinear (λ_ X).hom := by
  rw [CartesianMonoidalCategory.leftUnitor_hom]; infer_instance

/-- Inverse left unitors `(λ_ X).inv` are differential-linear. -/
instance instIsRevDiffLinearLeftUnitorInv (X : C) : IsRevDiffLinear (λ_ X).inv := by
  have h : (λ_ X).inv = lift (toUnit X) (𝟙 X) := by ext; simp
  rw [h]; infer_instance

/-- Forward right unitors `(ρ_ X).hom` are differential-linear. -/
instance instIsRevDiffLinearRightUnitorHom (X : C) : IsRevDiffLinear (ρ_ X).hom := by
  rw [CartesianMonoidalCategory.rightUnitor_hom]; infer_instance

/-- Inverse right unitors `(ρ_ X).inv` are differential-linear. -/
instance instIsRevDiffLinearRightUnitorInv (X : C) : IsRevDiffLinear (ρ_ X).inv := by
  have h : (ρ_ X).inv = lift (𝟙 X) (toUnit X) := by ext; simp
  rw [h]; infer_instance

/-- Forward braidings `(β_ X Y).hom` in a braided CRDC are differential-linear. -/
instance instIsRevDiffLinearBraidingHom [BraidedCategory C] (X Y : C) :
    IsRevDiffLinear (β_ X Y).hom := by
  rw [← CartesianMonoidalCategory.lift_snd_fst]; infer_instance

/-- Inverse braidings `(β_ X Y).inv` in a braided CRDC are differential-linear. -/
instance instIsRevDiffLinearBraidingInv [BraidedCategory C] (X Y : C) :
    IsRevDiffLinear (β_ X Y).inv := by
  have h : (β_ X Y).inv = lift (snd Y X) (fst Y X) := by ext <;> simp
  rw [h]; infer_instance

/-- The reverse dagger of the identity morphism is the identity. -/
@[simp] theorem revDagger_id (X : C) : revDagger (𝟙 X) = 𝟙 X := by simp [revDagger_def]

/-- Contravariant functoriality of `revDagger` on composable differential-linear morphisms. -/
@[simp]
theorem revDagger_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsRevDiffLinear f] [IsRevDiffLinear g] :
    revDagger (f ≫ g) = revDagger g ≫ revDagger f :=
  revDagger_comp_of_eq_snd_comp
    (revDeriv_eq_snd_comp_revDagger f) (revDeriv_eq_snd_comp_revDagger g)

/-- The reverse dagger of a zero morphism is zero. -/
@[simp] theorem revDagger_zero (X Y : C) : revDagger (0 : X ⟶ Y) = 0 := by simp [revDagger_def]

/-- The reverse dagger is additive on arbitrary parallel morphisms. -/
@[simp]
theorem revDagger_add {X Y : C} (f g : X ⟶ Y) : revDagger (f + g) = revDagger f + revDagger g := by
  simp [revDagger_def, revDeriv_add]

/-- The reverse dagger of the first projection `fst X Y` is the first injection `inl X Y`. -/
@[simp]
theorem revDagger_fst (X Y : C) : revDagger (fst X Y) = CartesianLeftAdditive.inl X Y := by
  simp [revDagger_def]

/-- The reverse dagger of the second projection `snd X Y` is the second injection `inr X Y`. -/
@[simp]
theorem revDagger_snd (X Y : C) : revDagger (snd X Y) = CartesianLeftAdditive.inr X Y := by
  simp [revDagger_def]

/-- The reverse dagger of the first injection `inl X Y` is the first projection `fst X Y`. -/
@[simp]
theorem revDagger_inl (X Y : C) : revDagger (CartesianLeftAdditive.inl X Y) = fst X Y := by
  rw [← revDagger_fst X Y, revDagger_revDagger]

/-- The reverse dagger of the second injection `inr X Y` is the second projection `snd X Y`. -/
@[simp]
theorem revDagger_inr (X Y : C) : revDagger (CartesianLeftAdditive.inr X Y) = snd X Y := by
  rw [← revDagger_snd X Y, revDagger_revDagger]

/-- The reverse dagger of `toUnit X` is zero. -/
@[simp] theorem revDagger_toUnit (X : C) : revDagger (toUnit X) = 0 := by simp [revDagger_def]

/-- Reverse dagger of a binary product pairing `lift f g` of differential-linear morphisms. -/
theorem revDagger_lift {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z)
    [IsRevDiffLinear f] [IsRevDiffLinear g] :
    revDagger (lift f g) = fst Y Z ≫ revDagger f + snd Y Z ≫ revDagger g := by
  rw [lift_eq_comp_inl_add_comp_inr, revDagger_add, revDagger_comp, revDagger_comp,
    revDagger_inl, revDagger_inr]

/-- Lemma A.8(1): the reverse dagger commutes with Cartesian monoidal products of
differential-linear morphisms. -/
@[simp]
theorem revDagger_tensorHom {X₁ Y₁ X₂ Y₂ : C} (φ : X₁ ⟶ Y₁) (ψ : X₂ ⟶ Y₂)
    [IsRevDiffLinear φ] [IsRevDiffLinear ψ] :
    revDagger (φ ⊗ₘ ψ) = revDagger φ ⊗ₘ revDagger ψ := by
  rw [← lift_fst_comp_snd_comp, revDagger_lift, revDagger_comp, revDagger_comp,
    revDagger_fst, revDagger_snd, ← Category.assoc, ← Category.assoc,
    ← lift_eq_comp_inl_add_comp_inr, lift_fst_comp_snd_comp]

/-- Unitarity of the left unitor: `revDagger (λ_ X).hom = (λ_ X).inv`. -/
@[simp]
theorem revDagger_leftUnitor_hom (X : C) : revDagger (λ_ X).hom = (λ_ X).inv := by
  rw [CartesianMonoidalCategory.leftUnitor_hom, revDagger_snd, CartesianLeftAdditive.inr_def,
    ← CartesianLeftAdditive.toUnit_eq_zero]
  ext; simp

/-- Unitarity of the right unitor: `revDagger (ρ_ X).hom = (ρ_ X).inv`. -/
@[simp]
theorem revDagger_rightUnitor_hom (X : C) : revDagger (ρ_ X).hom = (ρ_ X).inv := by
  rw [CartesianMonoidalCategory.rightUnitor_hom, revDagger_fst, CartesianLeftAdditive.inl_def,
    ← CartesianLeftAdditive.toUnit_eq_zero]
  ext; simp

/-- Unitarity of the Cartesian braiding: `revDagger (β_ X Y).hom = (β_ X Y).inv`. -/
@[simp]
theorem revDagger_braiding_hom [BraidedCategory C] (X Y : C) :
    revDagger (β_ X Y).hom = (β_ X Y).inv := by
  rw [← CartesianMonoidalCategory.lift_snd_fst, revDagger_lift, revDagger_snd, revDagger_fst]
  ext <;> simp

/-- Unitarity of the Cartesian associator: `revDagger (α_ X Y Z).hom = (α_ X Y Z).inv`. -/
@[simp]
theorem revDagger_associator_hom (X Y Z : C) : revDagger (α_ X Y Z).hom = (α_ X Y Z).inv := by
  have h : (α_ X Y Z).hom =
      lift (fst (X ⊗ Y) Z ≫ fst X Y) (lift (fst (X ⊗ Y) Z ≫ snd X Y) (snd (X ⊗ Y) Z)) := by
    ext <;> simp
  rw [h, revDagger_lift, revDagger_comp, revDagger_lift, revDagger_comp]
  ext <;> simp

/-- The reverse dagger of the diagonal morphism `lift (𝟙 X) (𝟙 X)` is `fst X X + snd X X`. -/
theorem revDagger_diag (X : C) : revDagger (lift (𝟙 X) (𝟙 X)) = fst X X + snd X X := by
  rw [revDagger_lift, revDagger_id, Category.comp_id, Category.comp_id]

end RevDiffLinearAndDagger

section LinSubcategory

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianRevDerivCategory C]

/-- The multiplicative `MorphismProperty` selecting differential-linear morphisms in `C`. -/
@[expose]
def revDiffLinearProperty : MorphismProperty C :=
  fun _ _ f ↦ IsRevDiffLinear f

variable {C} in
@[simp, grind =]
theorem revDiffLinearProperty_iff {X Y : C} (f : X ⟶ Y) :
    revDiffLinearProperty C f ↔ IsRevDiffLinear f :=
  Iff.rfl

/-- Identity morphisms belong to `revDiffLinearProperty C`. -/
instance instContainsIdentitiesRevDiffLinearProperty :
    (revDiffLinearProperty C).ContainsIdentities where
  id_mem _ := (inferInstance : IsRevDiffLinear _)

/-- `revDiffLinearProperty C` is closed under morphism composition. -/
instance instIsStableUnderCompositionRevDiffLinearProperty :
    (revDiffLinearProperty C).IsStableUnderComposition where
  comp_mem f g hf hg := @instIsRevDiffLinearComp _ _ _ _ _ _ _ f g hf hg

/-- `revDiffLinearProperty C` is a multiplicative morphism property, defining a wide
subcategory. -/
instance instIsMultiplicativeRevDiffLinearProperty :
    (revDiffLinearProperty C).IsMultiplicative where

/-- The wide subcategory `Lin(C)` of differential-linear morphisms in a Cartesian reverse
derivative category `C`. -/
abbrev LinCat := WideSubcategory (revDiffLinearProperty C)

namespace LinCat

variable {C}

/-- Interpret an object `X : C` as an object of the wide subcategory `LinCat C`. -/
@[expose]
def of (X : C) : LinCat C := ⟨X⟩

@[simp] theorem of_obj (X : C) : (of X).obj = X := rfl

/-- Morphisms in `LinCat C` are equal if their underlying morphisms in `C` are equal. -/
@[ext 1100]
theorem hom_ext {X Y : LinCat C} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  InducedWideCategory.Hom.ext h

/-- The faithful forgetful functor from `LinCat C` to `C`. -/
@[expose]
def inclusion : LinCat C ⥤ C := wideSubcategoryInclusion (revDiffLinearProperty C)

@[simp] theorem inclusion_obj (X : LinCat C) : (inclusion (C := C)).obj X = X.obj := rfl

@[simp]
theorem inclusion_map {X Y : LinCat C} (f : X ⟶ Y) : (inclusion (C := C)).map f = f.hom := rfl

/-- Every morphism `f : X ⟶ Y` in `LinCat C` has an underlying differential-linear morphism
`f.hom` in `C`. -/
instance instIsRevDiffLinearHom {X Y : LinCat C} (f : X ⟶ Y) : IsRevDiffLinear f.hom := f.property

/-- Bundle a differential-linear morphism in `C` as a morphism in `LinCat C`. -/
@[expose]
def homMk {X Y : LinCat C} (f : X.obj ⟶ Y.obj) [hf : IsRevDiffLinear f] : X ⟶ Y := ⟨f, hf⟩

@[simp]
theorem homMk_hom {X Y : LinCat C} (f : X.obj ⟶ Y.obj) [IsRevDiffLinear f] :
    (homMk f).hom = f := rfl

/-- `LinCat C` inherits chosen finite products (`CartesianMonoidalCategory`) from `C`. -/
instance instCartesianMonoidalCategory : CartesianMonoidalCategory (LinCat C) where
  tensorObj X Y := ⟨X.obj ⊗ Y.obj⟩
  whiskerLeft X {_ _} g := ⟨X.obj ◁ g.hom, (inferInstance : IsRevDiffLinear _)⟩
  whiskerRight {_ _} f Y := ⟨f.hom ▷ Y.obj, (inferInstance : IsRevDiffLinear _)⟩
  tensorHom f g := ⟨f.hom ⊗ₘ g.hom, (inferInstance : IsRevDiffLinear _)⟩
  tensorUnit := ⟨𝟙_ C⟩
  associator X Y Z :=
    WideSubcategory.isoMk (α_ X.obj Y.obj Z.obj)
      (inferInstance : IsRevDiffLinear _) (inferInstance : IsRevDiffLinear _)
  leftUnitor X :=
    WideSubcategory.isoMk (λ_ X.obj)
      (inferInstance : IsRevDiffLinear _) (inferInstance : IsRevDiffLinear _)
  rightUnitor X :=
    WideSubcategory.isoMk (ρ_ X.obj)
      (inferInstance : IsRevDiffLinear _) (inferInstance : IsRevDiffLinear _)
  tensorHom_def f g := hom_ext (MonoidalCategory.tensorHom_def f.hom g.hom)
  id_tensorHom_id X Y := hom_ext (MonoidalCategory.id_tensorHom_id X.obj Y.obj)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    hom_ext (MonoidalCategory.tensorHom_comp_tensorHom f₁.hom f₂.hom g₁.hom g₂.hom)
  whiskerLeft_id X Y := hom_ext (MonoidalCategory.whiskerLeft_id X.obj Y.obj)
  id_whiskerRight X Y := hom_ext (MonoidalCategory.id_whiskerRight X.obj Y.obj)
  associator_naturality f₁ f₂ f₃ :=
    hom_ext (MonoidalCategory.associator_naturality f₁.hom f₂.hom f₃.hom)
  leftUnitor_naturality f := hom_ext (MonoidalCategory.leftUnitor_naturality f.hom)
  rightUnitor_naturality f := hom_ext (MonoidalCategory.rightUnitor_naturality f.hom)
  pentagon W X Y Z := hom_ext (MonoidalCategory.pentagon W.obj X.obj Y.obj Z.obj)
  triangle X Y := hom_ext (MonoidalCategory.triangle X.obj Y.obj)
  isTerminalTensorUnit :=
    IsTerminal.ofUniqueHom (fun X ↦ ⟨toUnit X.obj, (inferInstance : IsRevDiffLinear _)⟩)
      (fun _ _ ↦ hom_ext (toUnit_unique _ _))
  fst X Y := ⟨fst X.obj Y.obj, (inferInstance : IsRevDiffLinear _)⟩
  snd X Y := ⟨snd X.obj Y.obj, (inferInstance : IsRevDiffLinear _)⟩
  fst_def X Y := hom_ext (CartesianMonoidalCategory.fst_def X.obj Y.obj)
  snd_def X Y := hom_ext (CartesianMonoidalCategory.snd_def X.obj Y.obj)
  tensorProductIsBinaryProduct X Y :=
    BinaryFan.IsLimit.mk _ (fun f g ↦ ⟨lift f.hom g.hom, (inferInstance : IsRevDiffLinear _)⟩)
      (fun f g ↦ hom_ext (lift_fst f.hom g.hom)) (fun f g ↦ hom_ext (lift_snd f.hom g.hom))
      fun f g m hf hg ↦ hom_ext <|
        CartesianMonoidalCategory.hom_ext m.hom (lift f.hom g.hom)
          (by simpa using congrArg InducedWideCategory.Hom.hom hf)
          (by simpa using congrArg InducedWideCategory.Hom.hom hg)

@[simp] theorem tensorUnit_obj : (𝟙_ (LinCat C)).obj = 𝟙_ C := rfl

@[simp] theorem tensorObj_obj (X Y : LinCat C) : (X ⊗ Y).obj = X.obj ⊗ Y.obj := rfl

@[simp]
theorem tensorHom_hom {X₁ Y₁ X₂ Y₂ : LinCat C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom := rfl

@[simp]
theorem whiskerLeft_hom (X : LinCat C) {Y₁ Y₂ : LinCat C} (g : Y₁ ⟶ Y₂) :
    (X ◁ g).hom = X.obj ◁ g.hom := rfl

@[simp]
theorem whiskerRight_hom {X₁ X₂ : LinCat C} (f : X₁ ⟶ X₂) (Y : LinCat C) :
    (f ▷ Y).hom = f.hom ▷ Y.obj := rfl

@[simp] theorem fst_hom (X Y : LinCat C) : (fst X Y).hom = fst X.obj Y.obj := rfl

@[simp] theorem snd_hom (X Y : LinCat C) : (snd X Y).hom = snd X.obj Y.obj := rfl

@[simp] theorem toUnit_hom (X : LinCat C) : (toUnit X).hom = toUnit X.obj := rfl

@[simp]
theorem lift_hom {T X Y : LinCat C} (f : T ⟶ X) (g : T ⟶ Y) :
    (lift f g).hom = lift f.hom g.hom := rfl

/-- Canonical braided monoidal structure on `LinCat C` induced by its Cartesian product. -/
instance instBraidedCategory : BraidedCategory (LinCat C) := .ofCartesianMonoidalCategory

@[simp]
theorem braiding_hom_hom [BraidedCategory C] (X Y : LinCat C) :
    (β_ X Y).hom.hom = (β_ X.obj Y.obj).hom := by
  change lift (snd X.obj Y.obj) (fst X.obj Y.obj) = (β_ X.obj Y.obj).hom
  exact CartesianMonoidalCategory.lift_snd_fst

/-- Canonical symmetric monoidal structure on `LinCat C`. -/
instance instSymmetricCategory : SymmetricCategory (LinCat C) := inferInstance

/-- `LinCat C` inherits the `CartesianLeftAdditive` structure (including `AddCommMonoid (X ⟶ Y)`
and canonical injections `inl`, `inr`) from `C`. -/
instance instCartesianLeftAdditive : CartesianLeftAdditive (LinCat C) where
  homAddCommMonoid _ _ :=
    { zero := ⟨0, (inferInstance : IsRevDiffLinear _)⟩
      add f g := ⟨f.hom + g.hom, (inferInstance : IsRevDiffLinear _)⟩
      nsmul n f := ⟨n • f.hom, (inferInstance : IsRevDiffLinear _)⟩
      add_assoc f g h := hom_ext (add_assoc f.hom g.hom h.hom)
      zero_add f := hom_ext (zero_add f.hom)
      add_zero f := hom_ext (add_zero f.hom)
      nsmul_zero f := hom_ext (zero_smul ℕ f.hom)
      nsmul_succ n f := hom_ext (succ_nsmul f.hom n)
      add_comm f g := hom_ext (add_comm f.hom g.hom) }
  comp_add h f g := hom_ext (CartesianLeftAdditive.comp_add h.hom f.hom g.hom)
  comp_zero h := hom_ext (CartesianLeftAdditive.comp_zero h.hom)
  add_fst f g := hom_ext (CartesianLeftAdditive.add_fst f.hom g.hom)
  zero_fst := hom_ext CartesianLeftAdditive.zero_fst
  add_snd f g := hom_ext (CartesianLeftAdditive.add_snd f.hom g.hom)
  zero_snd := hom_ext CartesianLeftAdditive.zero_snd

@[simp] theorem zero_hom (X Y : LinCat C) : (0 : X ⟶ Y).hom = 0 := rfl

@[simp] theorem add_hom {X Y : LinCat C} (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom := rfl

@[simp]
theorem inl_hom (X Y : LinCat C) :
    (CartesianLeftAdditive.inl X Y).hom = CartesianLeftAdditive.inl X.obj Y.obj := rfl

@[simp]
theorem inr_hom (X Y : LinCat C) :
    (CartesianLeftAdditive.inr X Y).hom = CartesianLeftAdditive.inr X.obj Y.obj := rfl

/-- Composition in `LinCat C` distributes over addition on the right. -/
@[reassoc]
theorem comp_add {X Y Z : LinCat C} (h : X ⟶ Y) (f g : Y ⟶ Z) :
    h ≫ (f + g) = h ≫ f + h ≫ g := CartesianLeftAdditive.comp_add h f g

/-- Composition in `LinCat C` distributes over addition on the left. -/
@[reassoc, simp]
theorem add_comp {X Y Z : LinCat C} (f g : X ⟶ Y) (h : Y ⟶ Z) :
    (f + g) ≫ h = f ≫ h + g ≫ h := hom_ext (IsRevDiffLinear.add_comp h.hom f.hom g.hom)

/-- Composition with zero on the right in `LinCat C` vanishes. -/
@[reassoc]
theorem comp_zero {X Y Z : LinCat C} (h : X ⟶ Y) : h ≫ (0 : Y ⟶ Z) = 0 :=
  CartesianLeftAdditive.comp_zero h

/-- Composition with zero on the left in `LinCat C` vanishes. -/
@[reassoc, simp]
theorem zero_comp {X Y Z : LinCat C} (h : Y ⟶ Z) : (0 : X ⟶ Y) ≫ h = 0 :=
  hom_ext (IsRevDiffLinear.zero_comp h.hom)

/-- The canonical dagger involution `f ↦ f†` on morphisms in `LinCat C`. -/
@[expose]
def dagger {X Y : LinCat C} (f : X ⟶ Y) : Y ⟶ X :=
  ⟨revDagger f.hom, (inferInstance : IsRevDiffLinear _)⟩

/-- Unfolding equation for `PaperLib.CategoryTheory.LinCat.dagger`. -/
theorem dagger_def {X Y : LinCat C} (f : X ⟶ Y) :
    dagger f = ⟨revDagger f.hom, (inferInstance : IsRevDiffLinear _)⟩ := rfl

@[simp] theorem dagger_hom {X Y : LinCat C} (f : X ⟶ Y) : (dagger f).hom = revDagger f.hom := rfl

@[simp] theorem dagger_id (X : LinCat C) : dagger (𝟙 X) = 𝟙 X := by ext; simp

@[simp]
theorem dagger_comp {X Y Z : LinCat C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    dagger (f ≫ g) = dagger g ≫ dagger f := by ext; simp

@[simp] theorem dagger_dagger {X Y : LinCat C} (f : X ⟶ Y) : dagger (dagger f) = f := by ext; simp

@[simp] theorem dagger_zero (X Y : LinCat C) : dagger (0 : X ⟶ Y) = 0 := by ext; simp

@[simp]
theorem dagger_add {X Y : LinCat C} (f g : X ⟶ Y) :
    dagger (f + g) = dagger f + dagger g := by ext; simp

@[simp]
theorem dagger_fst (X Y : LinCat C) :
    dagger (fst X Y) = CartesianLeftAdditive.inl X Y := by ext; simp

@[simp]
theorem dagger_snd (X Y : LinCat C) :
    dagger (snd X Y) = CartesianLeftAdditive.inr X Y := by ext; simp

@[simp]
theorem dagger_inl (X Y : LinCat C) :
    dagger (CartesianLeftAdditive.inl X Y) = fst X Y := by ext; simp

@[simp]
theorem dagger_inr (X Y : LinCat C) :
    dagger (CartesianLeftAdditive.inr X Y) = snd X Y := by ext; simp

@[simp]
theorem dagger_tensorHom {X₁ Y₁ X₂ Y₂ : LinCat C} (φ : X₁ ⟶ Y₁) (ψ : X₂ ⟶ Y₂) :
    dagger (φ ⊗ₘ ψ) = dagger φ ⊗ₘ dagger ψ := by ext; simp

/-- Lemma A.8(2) in `LinCat C`: first projection intertwines `φ ⊗ₘ ψ` with `φ`. -/
@[reassoc]
theorem tensorHom_fst {X₁ Y₁ X₂ Y₂ : LinCat C} (φ : X₁ ⟶ Y₁) (ψ : X₂ ⟶ Y₂) :
    (φ ⊗ₘ ψ) ≫ fst Y₁ Y₂ = fst X₁ X₂ ≫ φ := CartesianMonoidalCategory.tensorHom_fst φ ψ

/-- Lemma A.8(3) in `LinCat C`: second projection intertwines `φ ⊗ₘ ψ` with `ψ`. -/
@[reassoc]
theorem tensorHom_snd {X₁ Y₁ X₂ Y₂ : LinCat C} (φ : X₁ ⟶ Y₁) (ψ : X₂ ⟶ Y₂) :
    (φ ⊗ₘ ψ) ≫ snd Y₁ Y₂ = snd X₁ X₂ ≫ ψ := CartesianMonoidalCategory.tensorHom_snd φ ψ

end LinCat

end LinSubcategory

section MatrixCRDBenchmark

open Matrix

/-- Concrete benchmark category of finite-rank free modules over `R`, with natural numbers as
objects and `n × m` matrices `Matrix (Fin n) (Fin m) R` as morphisms `m ⟶ n` under diagrammatic
matrix multiplication `A ≫ B = B * A`. -/
@[ext]
structure MatrixCRDCat (_R : Type u) : Type where
  /-- Rank (number of basis coordinates) of the object. -/
  dim : ℕ

namespace MatrixCRDCat

section Objects

variable (R : Type u)

/-- Construct an object of `MatrixCRDCat R` from a natural number dimension `n`. -/
@[expose]
def of (n : ℕ) : MatrixCRDCat R := ⟨n⟩

@[simp] theorem of_dim (n : ℕ) : (of R n).dim = n := rfl

end Objects

section Semiring

variable (R : Type u) [CommSemiring R]

/-- Category structure on `MatrixCRDCat R` with `Hom X Y = Matrix (Fin Y.dim) (Fin X.dim) R` and
diagrammatic composition `A ≫ B = B * A`. -/
instance instCategory : Category.{u} (MatrixCRDCat R) where
  Hom X Y := Matrix (Fin Y.dim) (Fin X.dim) R
  id X := (1 : Matrix (Fin X.dim) (Fin X.dim) R)
  comp A B := B * A
  id_comp A := Matrix.mul_one A
  comp_id A := Matrix.one_mul A
  assoc A B D := (Matrix.mul_assoc D B A).symm

variable {R}

/-- Block-row first projection matrix `[I_m  0]` for binary products in `MatrixCRDCat R`. -/
@[expose]
def projLeft (X Y : MatrixCRDCat R) : Matrix (Fin X.dim) (Fin (X.dim + Y.dim)) R :=
  Matrix.submatrix (1 : Matrix (Fin (X.dim + Y.dim)) (Fin (X.dim + Y.dim)) R)
    (Fin.castAdd Y.dim) id

/-- Block-row second projection matrix `[0  I_n]` for binary products in `MatrixCRDCat R`. -/
@[expose]
def projRight (X Y : MatrixCRDCat R) : Matrix (Fin Y.dim) (Fin (X.dim + Y.dim)) R :=
  Matrix.submatrix (1 : Matrix (Fin (X.dim + Y.dim)) (Fin (X.dim + Y.dim)) R)
    (Fin.natAdd X.dim) id

/-- Vertical block-stacking matrix `⟨A, B⟩` for binary product pairing in `MatrixCRDCat R`. -/
@[expose]
def pairLift {W X Y : MatrixCRDCat R}
    (A : Matrix (Fin X.dim) (Fin W.dim) R) (B : Matrix (Fin Y.dim) (Fin W.dim) R) :
    Matrix (Fin (X.dim + Y.dim)) (Fin W.dim) R :=
  (projLeft X Y)ᵀ * A + (projRight X Y)ᵀ * B

private lemma submatrix_id_one_mul {m n p : ℕ} (f : Fin m → Fin n)
    (M : Matrix (Fin n) (Fin p) R) (i : Fin m) (l : Fin p) :
    (Matrix.submatrix (1 : Matrix (Fin n) (Fin n) R) f id * M) i l = M (f i) l := by
  change ∑ k : Fin n, (1 : Matrix (Fin n) (Fin n) R) (f i) k * M k l = M (f i) l
  rw [Finset.sum_eq_single (f i)]
  · simp
  · intro k _ hk; rw [Matrix.one_apply_ne hk.symm, zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma submatrix_id_one_mul_transpose_eq_one {m n : ℕ} {f : Fin m → Fin n}
    (hf : Function.Injective f) :
    Matrix.submatrix (1 : Matrix (Fin n) (Fin n) R) f id *
        (Matrix.submatrix (1 : Matrix (Fin n) (Fin n) R) f id)ᵀ =
      (1 : Matrix (Fin m) (Fin m) R) := by
  ext i i'
  rw [submatrix_id_one_mul]
  change (1 : Matrix (Fin n) (Fin n) R) (f i') (f i) = _
  by_cases h : i = i'
  · subst h; simp
  · rw [Matrix.one_apply_ne (fun heq ↦ h (hf heq).symm), Matrix.one_apply_ne h]

private lemma submatrix_id_one_mul_transpose_eq_zero {m₁ m₂ n : ℕ} {f : Fin m₁ → Fin n}
    {g : Fin m₂ → Fin n} (hdisj : ∀ i j, f i ≠ g j) :
    Matrix.submatrix (1 : Matrix (Fin n) (Fin n) R) f id *
        (Matrix.submatrix (1 : Matrix (Fin n) (Fin n) R) g id)ᵀ =
      (0 : Matrix (Fin m₁) (Fin m₂) R) := by
  ext i j
  rw [submatrix_id_one_mul]
  exact Matrix.one_apply_ne (hdisj i j).symm

/-- First block-projection identity `projLeft X Y * pairLift A B = A`. -/
theorem pairLift_projLeft {W X Y : MatrixCRDCat R}
    (A : Matrix (Fin X.dim) (Fin W.dim) R) (B : Matrix (Fin Y.dim) (Fin W.dim) R) :
    projLeft X Y * pairLift A B = A := by
  have h1 : projLeft X Y * (projLeft X Y)ᵀ = 1 :=
    submatrix_id_one_mul_transpose_eq_one (Fin.castAdd_injective X.dim Y.dim)
  have h0 : projLeft X Y * (projRight X Y)ᵀ = 0 :=
    submatrix_id_one_mul_transpose_eq_zero fun i j heq ↦ by
      have hv := congrArg Fin.val heq; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
  dsimp [pairLift]
  rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, h0, Matrix.one_mul,
    Matrix.zero_mul, add_zero]

/-- Second block-projection identity `projRight X Y * pairLift A B = B`. -/
theorem pairLift_projRight {W X Y : MatrixCRDCat R}
    (A : Matrix (Fin X.dim) (Fin W.dim) R) (B : Matrix (Fin Y.dim) (Fin W.dim) R) :
    projRight X Y * pairLift A B = B := by
  have h1 : projRight X Y * (projRight X Y)ᵀ = 1 :=
    submatrix_id_one_mul_transpose_eq_one (Fin.natAdd_injective Y.dim X.dim)
  have h0 : projRight X Y * (projLeft X Y)ᵀ = 0 :=
    submatrix_id_one_mul_transpose_eq_zero fun j i heq ↦ by
      have hv := congrArg Fin.val heq; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
  dsimp [pairLift]
  rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h0, h1, Matrix.zero_mul,
    Matrix.one_mul, zero_add]

/-- Joint injectivity of `(projLeft X Y, projRight X Y)` on `(X.dim + Y.dim) × W.dim`
matrices. -/
theorem eq_of_projLeft_eq_of_projRight_eq {W X Y : MatrixCRDCat R}
    {M N : Matrix (Fin (X.dim + Y.dim)) (Fin W.dim) R}
    (hL : projLeft X Y * M = projLeft X Y * N)
    (hR : projRight X Y * M = projRight X Y * N) : M = N := by
  ext k l
  by_cases hk : k.val < X.dim
  · let i : Fin X.dim := ⟨k.val, hk⟩
    have hLi := congrFun (congrFun hL i) l
    rw [projLeft, submatrix_id_one_mul, submatrix_id_one_mul] at hLi
    exact hLi
  · let j : Fin Y.dim := ⟨k.val - X.dim, by omega⟩
    have hkj : Fin.natAdd X.dim j = k := by ext; simp only [Fin.val_natAdd, j]; omega
    have hRj := congrFun (congrFun hR j) l
    rw [projRight, submatrix_id_one_mul, submatrix_id_one_mul, hkj] at hRj
    exact hRj

/-- Chosen terminal cone `(of R 0)` in `MatrixCRDCat R`. -/
@[expose]
def terminalLimitCone : LimitCone (Functor.empty.{0} (MatrixCRDCat R)) where
  cone := asEmptyCone ⟨0⟩
  isLimit :=
    IsTerminal.ofUniqueHom (fun X ↦ (0 : Matrix (Fin 0) (Fin X.dim) R))
      (fun _ _ ↦ Matrix.ext fun i ↦ Fin.elim0 i)

/-- Chosen binary product limit cone `(⟨X.dim + Y.dim⟩, projLeft X Y, projRight X Y)` in
`MatrixCRDCat R`. -/
@[expose]
def binaryProductLimitCone (X Y : MatrixCRDCat R) : LimitCone (pair X Y) where
  cone := BinaryFan.mk (projLeft X Y : (⟨X.dim + Y.dim⟩ : MatrixCRDCat R) ⟶ X)
    (projRight X Y : (⟨X.dim + Y.dim⟩ : MatrixCRDCat R) ⟶ Y)
  isLimit :=
    BinaryFan.IsLimit.mk _ (fun A B ↦ pairLift A B) (fun A B ↦ pairLift_projLeft A B)
      (fun A B ↦ pairLift_projRight A B) fun A B _ hL hR ↦
        eq_of_projLeft_eq_of_projRight_eq
          (hL.trans (pairLift_projLeft A B).symm) (hR.trans (pairLift_projRight A B).symm)

/-- Cartesian monoidal structure on `MatrixCRDCat R` with terminal object `⟨0⟩` and binary
product `⟨X.dim + Y.dim⟩`. -/
instance instCartesianMonoidalCategory : CartesianMonoidalCategory (MatrixCRDCat R) :=
  CartesianMonoidalCategory.ofChosenFiniteProducts terminalLimitCone binaryProductLimitCone

@[simp] theorem tensorUnit_dim : (𝟙_ (MatrixCRDCat R)).dim = 0 := rfl

@[simp] theorem tensorObj_dim (X Y : MatrixCRDCat R) : (X ⊗ Y).dim = X.dim + Y.dim := rfl

/-- `CartesianLeftAdditive` structure on `MatrixCRDCat R` via matrix addition and bilinearity of
matrix multiplication. -/
instance instCartesianLeftAdditive : CartesianLeftAdditive (MatrixCRDCat R) where
  homAddCommMonoid X Y := (inferInstance : AddCommMonoid (Matrix (Fin Y.dim) (Fin X.dim) R))
  comp_add h f g := Matrix.add_mul f g h
  comp_zero h := Matrix.zero_mul h
  add_fst f g := Matrix.mul_add (projLeft _ _) f g
  zero_fst := Matrix.mul_zero (projLeft _ _)
  add_snd f g := Matrix.mul_add (projRight _ _) f g
  zero_snd := Matrix.mul_zero (projRight _ _)

/-- Matrix transpose viewed as a contravariant morphism operation `(X ⟶ Y) → (Y ⟶ X)` in
`MatrixCRDCat R`. -/
@[expose]
def tr {X Y : MatrixCRDCat R} (A : X ⟶ Y) : Y ⟶ X := Matrix.transpose A

/-- Unfolding equation for `PaperLib.CategoryTheory.MatrixCRDCat.tr`. -/
theorem tr_def {X Y : MatrixCRDCat R} (A : X ⟶ Y) : tr A = Matrix.transpose A := rfl

private lemma tr_id (X : MatrixCRDCat R) : tr (𝟙 X) = 𝟙 X := Matrix.transpose_one

private lemma tr_comp {X Y Z : MatrixCRDCat R} (A : X ⟶ Y) (B : Y ⟶ Z) :
    tr (A ≫ B) = tr B ≫ tr A := Matrix.transpose_mul B A

private lemma tr_zero (X Y : MatrixCRDCat R) : tr (0 : X ⟶ Y) = 0 := Matrix.transpose_zero

private lemma tr_add {X Y : MatrixCRDCat R} (A B : X ⟶ Y) : tr (A + B) = tr A + tr B :=
  Matrix.transpose_add A B

private lemma tr_tr {X Y : MatrixCRDCat R} (A : X ⟶ Y) : tr (tr A) = A :=
  Matrix.transpose_transpose A

private lemma tr_fst (X Y : MatrixCRDCat R) :
    tr (fst X Y) = CartesianLeftAdditive.inl X Y := by
  change (projLeft X Y)ᵀ = pairLift (1 : Matrix (Fin X.dim) (Fin X.dim) R) 0; simp [pairLift]

private lemma tr_snd (X Y : MatrixCRDCat R) :
    tr (snd X Y) = CartesianLeftAdditive.inr X Y := by
  change (projRight X Y)ᵀ = pairLift 0 (1 : Matrix (Fin Y.dim) (Fin Y.dim) R); simp [pairLift]

private lemma add_comp_matrix {X Y Z : MatrixCRDCat R} (A B : X ⟶ Y) (D : Y ⟶ Z) :
    (A + B) ≫ D = A ≫ D + B ≫ D := Matrix.mul_add D A B

private lemma zero_comp_matrix {X Y Z : MatrixCRDCat R} (D : Y ⟶ Z) :
    (0 : X ⟶ Y) ≫ D = 0 := Matrix.mul_zero D

private lemma tr_lift {W X Y : MatrixCRDCat R} (A : W ⟶ X) (B : W ⟶ Y) :
    tr (lift A B) = fst X Y ≫ tr A + snd X Y ≫ tr B := by
  rw [lift_eq_comp_inl_add_comp_inr, tr_add, tr_comp, tr_comp, ← tr_fst, ← tr_snd, tr_tr, tr_tr]

private lemma tr_snd_comp_tr {X Y : MatrixCRDCat R} (A : X ⟶ Y) :
    tr (snd X Y ≫ tr A) = A ≫ CartesianLeftAdditive.inr X Y := by
  rw [tr_comp, tr_tr, tr_snd]

/-- `MatrixCRDCat R` is a `CartesianRevDerivCategory` with reverse derivative
`revDeriv A = snd X Y ≫ tr A` (`Aᵀ` acting on the second component). -/
instance instCartesianRevDerivCategory : CartesianRevDerivCategory (MatrixCRDCat R) where
  revDeriv {X Y} A := snd X Y ≫ tr A
  revDeriv_zero X Y := by rw [tr_zero, CartesianLeftAdditive.comp_zero]
  revDeriv_add A B := by rw [tr_add, CartesianLeftAdditive.comp_add]
  lift_add_revDeriv A a b c := by
    rw [lift_snd_assoc, lift_snd_assoc, lift_snd_assoc, add_comp_matrix]
  lift_zero_revDeriv A a := by rw [lift_snd_assoc, zero_comp_matrix]
  revDeriv_id X := by rw [tr_id, Category.comp_id]
  revDeriv_fst X Y := by rw [tr_fst]
  revDeriv_snd X Y := by rw [tr_snd]
  revDeriv_lift A B := by
    rw [tr_lift, CartesianLeftAdditive.comp_add, lift_snd_assoc, lift_snd_assoc,
      Category.assoc, Category.assoc]
  revDeriv_toUnit X := by
    rw [CartesianLeftAdditive.toUnit_eq_zero X, tr_zero, CartesianLeftAdditive.comp_zero]
  revDeriv_comp A B := by
    rw [tr_comp, lift_whiskerLeft_assoc, lift_snd_assoc, lift_snd_assoc, Category.assoc]
  revDeriv_revDeriv_revDeriv_snd {X Y} A := by
    have h3 : tr (snd (X ⊗ Y) X ≫ (A ≫ CartesianLeftAdditive.inr X Y)) =
        snd X Y ≫ tr A ≫ CartesianLeftAdditive.inr (X ⊗ Y) X := by
      rw [tr_comp, tr_comp, ← tr_snd X Y, tr_tr, tr_snd, Category.assoc]
    simp only [tr_snd_comp_tr A, h3, Category.assoc, CartesianLeftAdditive.inr_snd,
      CartesianLeftAdditive.inr_snd_assoc, Category.id_comp, Category.comp_id, tensorHom_snd_assoc]
  revDeriv_revDeriv_fst_symm {X Y} A := by
    have hfst0 : (snd (X ⊗ Y) X ≫ tr (snd X Y ≫ tr A)) ≫ fst X Y = 0 := by
      rw [tr_snd_comp_tr, Category.assoc, Category.assoc, CartesianLeftAdditive.inr_fst,
        CartesianLeftAdditive.comp_zero, CartesianLeftAdditive.comp_zero]
    change lift _ _ ≫ (snd _ _ ≫ tr ((snd (X ⊗ Y) X ≫ tr (snd X Y ≫ tr A)) ≫ fst X Y)) ≫
        snd (X ⊗ Y) X = (snd (X ⊗ Y) X ≫ tr (snd X Y ≫ tr A)) ≫ fst X Y
    rw [hfst0, tr_zero, CartesianLeftAdditive.comp_zero, zero_comp_matrix,
      CartesianLeftAdditive.comp_zero]

@[simp]
theorem revDeriv_eq {X Y : MatrixCRDCat R} (A : X ⟶ Y) : revDeriv A = snd X Y ≫ tr A := rfl

/-- Every morphism in `MatrixCRDCat R` is differential-linear. -/
instance instIsRevDiffLinear {X Y : MatrixCRDCat R} (A : X ⟶ Y) : IsRevDiffLinear A where
  fwdDeriv_eq := by rw [fwdDeriv_def, revDeriv_eq, revDeriv_eq, tr_snd_comp_tr]; simp

/-- In `MatrixCRDCat R`, the reverse dagger `revDagger A` coincides with matrix transpose `Aᵀ`. -/
@[simp]
theorem revDagger_eq_transpose {X Y : MatrixCRDCat R} (A : X ⟶ Y) :
    revDagger A = Matrix.transpose A := by
  rw [revDagger_def, revDeriv_eq, CartesianLeftAdditive.inr_snd_assoc, tr_def]

end Semiring

section IntWitness

/-- Concrete `2 × 2` elementary shear matrix over `ℤ` with `1` in entry `(0, 1)` and `0`
elsewhere. -/
@[expose]
def intShearMatrix : of ℤ 2 ⟶ of ℤ 2 :=
  Matrix.of fun i j : Fin 2 ↦ if i.val = 0 ∧ j.val = 1 then (1 : ℤ) else 0

/-- The hom-type `of ℤ 2 ⟶ of ℤ 2` in `MatrixCRDCat ℤ` is nontrivial. -/
instance instNontrivialHomIntTwo : Nontrivial (of ℤ 2 ⟶ of ℤ 2) :=
  ⟨intShearMatrix, 0, fun h ↦ by
    have h01 := congrFun (congrFun h ⟨0, by decide⟩) ⟨1, by decide⟩
    change (1 : ℤ) = 0 at h01
    omega⟩

/-- The `2 × 2` integer shear matrix is not self-adjoint under `revDagger`:
`revDagger intShearMatrix ≠ intShearMatrix`. -/
theorem intShearMatrix_revDagger_ne_self :
    revDagger intShearMatrix ≠ intShearMatrix := by
  rw [revDagger_eq_transpose]
  intro h
  have h01 := congrFun (congrFun h ⟨0, by decide⟩) ⟨1, by decide⟩
  change (0 : ℤ) = 1 at h01
  omega

end IntWitness

end MatrixCRDCat

end MatrixCRDBenchmark

end PaperLib.CategoryTheory
