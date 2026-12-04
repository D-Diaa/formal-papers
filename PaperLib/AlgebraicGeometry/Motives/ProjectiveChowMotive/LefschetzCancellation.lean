module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.GradedObject.Monoidal

/-!
# Lefschetz Tensor Cancellation and Iterated Right Lefschetz Powers

Formalizes Lefschetz tensor cancellation (`PaperLib.CategoryTheory.HasLefschetzCancellation`),
iterated right tensor powers (`PaperLib.CategoryTheory.rightTensorIter`), and level-shift
bijections (`PaperLib.CategoryTheory.rightTensorIterHomEquiv`,
`PaperLib.CategoryTheory.rightTensorIterHomAddEquiv`,
`PaperLib.CategoryTheory.rightTensorIterHomLinearEquiv`), together with domain-authentic positive
and negative witnesses on $\mathbb{N}$-graded $\mathbb{Q}$-vector spaces and
$\mathrm{Mod}_\mathbb{Q}$. All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.HasLefschetzCancellation`: typeclass expressing bijectivity of right
  whiskering `(- ▷ L)` on every hom-set of a monoidal category `C`.
- `PaperLib.CategoryTheory.HasLefschetzCancellation.fullyFaithful`,
  `PaperLib.CategoryTheory.tensorRightEquivalenceOfTensorInverse`: full-faithfulness structure on
  `tensorRight L` and autoequivalence induced by a two-sided tensor inverse.
- `PaperLib.CategoryTheory.rightTensorIter`, `PaperLib.CategoryTheory.rightTensorIterFunctor`,
  `PaperLib.CategoryTheory.HasLefschetzCancellation.fullyFaithfulRightTensorIterFunctor`:
  iterated right tensor powers `X ⊗ L^{[k]}`, endofunctors, and full faithfulness.
- `PaperLib.CategoryTheory.rightTensorIterHomEquiv`,
  `PaperLib.CategoryTheory.rightTensorIterHomAddEquiv`,
  `PaperLib.CategoryTheory.rightTensorIterHomLinearEquiv`: canonical level-shift bijections and
  their additive and `R`-linear upgrades.
- `PaperLib.CategoryTheory.gradedDegOneQ`: degree-`1` concentrated rational vector space
  $\mathbb{Q}[1]$ in `GradedObject ℕ (ModuleCat ℚ)`.

## Main results

- `PaperLib.CategoryTheory.hasLefschetzCancellation_iff`,
  `PaperLib.CategoryTheory.hasLefschetzCancellation_iff_fullyFaithful`: characterizations of
  Lefschetz tensor cancellation via bijectivity of right whiskering and full faithfulness of
  `tensorRight L`.
- `PaperLib.CategoryTheory.HasLefschetzCancellation.of_isEquivalence_tensorRight`,
  `PaperLib.CategoryTheory.HasLefschetzCancellation.of_tensorInverse`,
  `PaperLib.CategoryTheory.HasLefschetzCancellation.of_rightTensorInverse_braided`: sufficient
  conditions from tensor equivalences, two-sided inverses, and braided right inverses.
- `PaperLib.CategoryTheory.rightTensorIter_add`,
  `PaperLib.CategoryTheory.rightTensorIterHomEquiv_comp`,
  `PaperLib.CategoryTheory.rightTensorIterHomEquiv_add`: associativity and functoriality of
  iterated right tensor powers and level-shift bijections.
- `PaperLib.CategoryTheory.isZero_tensorGradedDegOneQ_zero`,
  `PaperLib.CategoryTheory.hasLefschetzCancellation_gradedDegOneQ`,
  `PaperLib.CategoryTheory.not_hasLefschetzCancellation_zero_moduleCatQ`: positive and negative
  domain-authentic witnesses on `GradedObject ℕ (ModuleCat ℚ)` and `ModuleCat ℚ`.

## References

- Yu. I. Manin, *Correspondences, motifs and monoidal transformations*, Mathematics of the
  USSR-Sbornik **6** (1968), no. 4, 439–470, DOI: `10.1070/sm1968v006n04abeh001070`.
- A. J. Scholl, *Classical motives*, in *Motives (Seattle, WA, 1991), Part 1*, Proceedings of
  Symposia in Pure Mathematics, American Mathematical Society, 1994,
  DOI: `10.1090/pspum/055.1/1265529`.
- J. P. Murre, J. Nagel, and C. A. M. Peters, *Lectures on the Theory of Pure Motives*, University
  Lecture Series, American Mathematical Society, 2013, DOI: `10.1090/ulect/061`.
- W. Fulton, *Intersection Theory*, Ergebnisse der Mathematik und ihrer Grenzgebiete, Springer,
  1998, DOI: `10.1007/978-1-4612-1700-8`.

## Tags

Lefschetz cancellation, Chow motives, monoidal category, graded vector space, fully faithful
functor
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace PaperLib.CategoryTheory

universe v u

/-! ### 1. Lefschetz Tensor Cancellation and Iterated Right Tensor Powers -/

section LefschetzCancellation
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- `L` satisfies *Lefschetz tensor cancellation* if `(- ▷ L)` is bijective on every hom-set. -/
class HasLefschetzCancellation (L : C) : Prop where
  /-- Right whiskering by `L` is bijective on every hom-set. -/
  bijective_whiskerRight : ∀ (X Y : C), Function.Bijective (fun f : X ⟶ Y ↦ f ▷ L)

/-- Characterization of `HasLefschetzCancellation L` as bijectivity of right whiskering by `L`. -/
@[grind =] theorem hasLefschetzCancellation_iff (L : C) :
    HasLefschetzCancellation L ↔ ∀ (X Y : C), Function.Bijective (fun f : X ⟶ Y ↦ f ▷ L) :=
  ⟨fun h ↦ h.bijective_whiskerRight, fun h ↦ ⟨h⟩⟩

/-- Right tensoring with a Lefschetz-cancellative object is faithful. -/
scoped instance instFaithfulTensorRightOfHasLefschetzCancellation (L : C)
    [HasLefschetzCancellation L] : (tensorRight L).Faithful where
  map_injective {X Y} := (HasLefschetzCancellation.bijective_whiskerRight X Y).1

/-- Right tensoring with a Lefschetz-cancellative object is full. -/
scoped instance instFullTensorRightOfHasLefschetzCancellation (L : C)
    [HasLefschetzCancellation L] : (tensorRight L).Full where
  map_surjective {X Y} := (HasLefschetzCancellation.bijective_whiskerRight X Y).2

/-- Canonical full-faithfulness structure on `tensorRight L` under `HasLefschetzCancellation L`. -/
@[expose] noncomputable def HasLefschetzCancellation.fullyFaithful (L : C)
    [HasLefschetzCancellation L] : (tensorRight L).FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful (tensorRight L)

/-- Equivalence between `HasLefschetzCancellation L` and full faithfulness of `tensorRight L`. -/
theorem hasLefschetzCancellation_iff_fullyFaithful (L : C) :
    HasLefschetzCancellation L ↔ Nonempty (tensorRight L).FullyFaithful :=
  ⟨fun _ ↦ ⟨HasLefschetzCancellation.fullyFaithful L⟩, fun ⟨h⟩ ↦ ⟨fun _ _ ↦ h.homEquiv.bijective⟩⟩

/-- If $(-) \otimes L$ is an equivalence, then $L$ satisfies Lefschetz tensor cancellation. -/
theorem HasLefschetzCancellation.of_isEquivalence_tensorRight (L : C)
    [(tensorRight L).IsEquivalence] : HasLefschetzCancellation L :=
  ⟨fun _ _ ↦ (Functor.FullyFaithful.ofFullyFaithful (tensorRight L)).homEquiv.bijective⟩

/-- Autoequivalence $\mathcal{C} \simeq \mathcal{C}$ given by $(-) \otimes L$ from a two-sided
tensor inverse $L'$. -/
@[expose, simps! functor inverse] def tensorRightEquivalenceOfTensorInverse {L L' : C}
    (eR : L ⊗ L' ≅ 𝟙_ C) (eL : L' ⊗ L ≅ 𝟙_ C) : C ≌ C :=
  _root_.CategoryTheory.Equivalence.mk (tensorRight L) (tensorRight L')
    (NatIso.ofComponents (fun X ↦ (ρ_ X).symm ≪≫ whiskerLeftIso X eR.symm ≪≫ (α_ X L L').symm)
      fun _ ↦ by dsimp [whiskerLeftIso]; rw [rightUnitor_inv_naturality_assoc,
        ← whisker_exchange_assoc, associator_inv_naturality_left, assoc, assoc])
    (NatIso.ofComponents (fun X ↦ α_ X L' L ≪≫ whiskerLeftIso X eL ≪≫ ρ_ X)
      fun _ ↦ by dsimp [whiskerLeftIso]; rw [associator_naturality_left_assoc,
        ← whisker_exchange_assoc, rightUnitor_naturality, assoc, assoc])

/-- Any object admitting a two-sided tensor inverse satisfies Lefschetz tensor cancellation. -/
theorem HasLefschetzCancellation.of_tensorInverse {L L' : C} (eR : L ⊗ L' ≅ 𝟙_ C)
    (eL : L' ⊗ L ≅ 𝟙_ C) : HasLefschetzCancellation L :=
  have : (tensorRight L).IsEquivalence :=
    (tensorRightEquivalenceOfTensorInverse eR eL).isEquivalence_functor
  of_isEquivalence_tensorRight L

/-- In a braided monoidal category, a right tensor inverse suffices for Lefschetz cancellation. -/
theorem HasLefschetzCancellation.of_rightTensorInverse_braided [BraidedCategory C] {L L' : C}
    (eR : L ⊗ L' ≅ 𝟙_ C) : HasLefschetzCancellation L := of_tensorInverse eR (β_ L' L ≪≫ eR)

/-- Iterated right tensor power $X \otimes L^{[k]}$ ($X \otimes L^{[0]} = X$). -/
@[expose] def rightTensorIter (L : C) (X : C) : ℕ → C
  | 0 => X
  | k + 1 => rightTensorIter L X k ⊗ L

/-- Base case `rightTensorIter L X 0 = X`. -/
@[simp, grind =] theorem rightTensorIter_zero (L X : C) : rightTensorIter L X 0 = X := rfl

/-- Step formula `rightTensorIter L X (k + 1) = rightTensorIter L X k ⊗ L`. -/
@[simp, grind =] theorem rightTensorIter_succ (L X : C) (k : ℕ) :
    rightTensorIter L X (k + 1) = rightTensorIter L X k ⊗ L := rfl

/-- Iterating right tensoring by `a` then `d` steps equals `a + d` steps. -/
theorem rightTensorIter_add (L X : C) (a d : ℕ) :
    rightTensorIter L (rightTensorIter L X a) d = rightTensorIter L X (a + d) := by
  induction d with
  | zero => rfl
  | succ _ ih => rw [rightTensorIter_succ, ih, ← rightTensorIter_succ, Nat.add_assoc]

/-- The $k$-fold right-tensoring endofunctor $(-) \otimes L^{[k]}$ on $\mathcal{C}$. -/
@[expose] def rightTensorIterFunctor (L : C) : ℕ → C ⥤ C
  | 0 => 𝟭 C | k + 1 => rightTensorIterFunctor L k ⋙ tensorRight L

/-- Base case `rightTensorIterFunctor L 0 = 𝟭 C`. -/
@[simp, grind =] theorem rightTensorIterFunctor_zero (L : C) :
    rightTensorIterFunctor L 0 = 𝟭 C := rfl

/-- Step formula `rightTensorIterFunctor L (k + 1) = rightTensorIterFunctor L k ⋙ tensorRight L`. -/
@[simp, grind =] theorem rightTensorIterFunctor_succ (L : C) (k : ℕ) :
    rightTensorIterFunctor L (k + 1) = rightTensorIterFunctor L k ⋙ tensorRight L := rfl

/-- Object action of `rightTensorIterFunctor L k` agrees with `rightTensorIter L X k`. -/
@[simp, grind =] theorem rightTensorIterFunctor_obj (L : C) (k : ℕ) (X : C) :
    (rightTensorIterFunctor L k).obj X = rightTensorIter L X k := by
  induction k with | zero => rfl | succ _ ih => exact congrArg (· ⊗ L) ih

/-- Under Lefschetz cancellation, every iterated right-tensoring functor is fully faithful. -/
noncomputable def HasLefschetzCancellation.fullyFaithfulRightTensorIterFunctor (L : C)
    [HasLefschetzCancellation L] : (k : ℕ) → (rightTensorIterFunctor L k).FullyFaithful
  | 0 => Functor.FullyFaithful.ofFullyFaithful (𝟭 C)
  | k + 1 => (fullyFaithfulRightTensorIterFunctor L k).comp (fullyFaithful L)

/-- Every iterated right-tensoring functor is faithful under `HasLefschetzCancellation L`. -/
instance instFaithfulRightTensorIterFunctor (L : C) [HasLefschetzCancellation L] (k : ℕ) :
    (rightTensorIterFunctor L k).Faithful :=
  (HasLefschetzCancellation.fullyFaithfulRightTensorIterFunctor L k).faithful

/-- Every iterated right-tensoring functor is full under `HasLefschetzCancellation L`. -/
instance instFullRightTensorIterFunctor (L : C) [HasLefschetzCancellation L] (k : ℕ) :
    (rightTensorIterFunctor L k).Full :=
  (HasLefschetzCancellation.fullyFaithfulRightTensorIterFunctor L k).full

/-- Canonical level-shift bijection $\sigma_{a, b, d}$ on iterated right tensor powers. -/
@[expose] noncomputable def rightTensorIterHomEquiv (L : C) [HasLefschetzCancellation L]
    (X Y : C) (a b : ℕ) : (d : ℕ) → (rightTensorIter L X a ⟶ rightTensorIter L Y b) ≃
      (rightTensorIter L X (a + d) ⟶ rightTensorIter L Y (b + d))
  | 0 => Equiv.refl _
  | d + 1 => (rightTensorIterHomEquiv L X Y a b d).trans
      ((HasLefschetzCancellation.fullyFaithful L).homEquiv
        (X := rightTensorIter L X (a + d)) (Y := rightTensorIter L Y (b + d)))

/-- Zero-step level shift `rightTensorIterHomEquiv L X Y a b 0` is the identity map. -/
@[simp, grind =] theorem rightTensorIterHomEquiv_zero (L : C) [HasLefschetzCancellation L]
    (X Y : C) (a b : ℕ) (f : rightTensorIter L X a ⟶ rightTensorIter L Y b) :
    rightTensorIterHomEquiv L X Y a b 0 f = f := rfl

/-- Step formula for `rightTensorIterHomEquiv` at `d + 1` via right whiskering by `L`. -/
@[simp, grind =] theorem rightTensorIterHomEquiv_succ (L : C) [HasLefschetzCancellation L]
    (X Y : C) (a b d : ℕ) (f : rightTensorIter L X a ⟶ rightTensorIter L Y b) :
    rightTensorIterHomEquiv L X Y a b (d + 1) f = rightTensorIterHomEquiv L X Y a b d f ▷ L := rfl

/-- Zero-step inverse level shift `(rightTensorIterHomEquiv L X Y a b 0).symm` is the identity. -/
@[simp] theorem rightTensorIterHomEquiv_symm_zero (L : C) [HasLefschetzCancellation L]
    (X Y : C) (a b : ℕ) (f : rightTensorIter L X a ⟶ rightTensorIter L Y b) :
    (rightTensorIterHomEquiv L X Y a b 0).symm f = f := rfl

/-- `rightTensorIterHomEquiv` preserves identity morphisms. -/
@[simp] theorem rightTensorIterHomEquiv_id (L : C) [HasLefschetzCancellation L] (X : C) (a d : ℕ) :
    rightTensorIterHomEquiv L X X a a d (𝟙 (rightTensorIter L X a)) =
      𝟙 (rightTensorIter L X (a + d)) := by
  induction d with
  | zero => rfl
  | succ _ ih => rw [rightTensorIterHomEquiv_succ, ih, id_whiskerRight]; rfl

/-- `(rightTensorIterHomEquiv L X X a a d).symm` preserves identity morphisms. -/
@[simp] theorem rightTensorIterHomEquiv_symm_id (L : C) [HasLefschetzCancellation L]
    (X : C) (a d : ℕ) : (rightTensorIterHomEquiv L X X a a d).symm
      (𝟙 (rightTensorIter L X (a + d))) = 𝟙 (rightTensorIter L X a) :=
  (rightTensorIterHomEquiv L X X a a d).injective (by simp)

/-- Level-shift bijections commute with categorical composition. -/
theorem rightTensorIterHomEquiv_comp (L : C) [HasLefschetzCancellation L]
    {X Y Z : C} (a b c d : ℕ) (f : rightTensorIter L X a ⟶ rightTensorIter L Y b)
    (g : rightTensorIter L Y b ⟶ rightTensorIter L Z c) :
    rightTensorIterHomEquiv L X Z a c d (f ≫ g) =
      rightTensorIterHomEquiv L X Y a b d f ≫ rightTensorIterHomEquiv L Y Z b c d g := by
  induction d with
  | zero => rfl
  | succ _ ih => rw [rightTensorIterHomEquiv_succ, ih, comp_whiskerRight]; rfl

/-- Transitivity of `rightTensorIterHomEquiv` across `d₁ + d₂` up to `eqToHom` casts. -/
theorem rightTensorIterHomEquiv_add (L : C) [HasLefschetzCancellation L]
    (X Y : C) (a b d₁ d₂ : ℕ) (f : rightTensorIter L X a ⟶ rightTensorIter L Y b) :
    rightTensorIterHomEquiv L X Y a b (d₁ + d₂) f =
      eqToHom (congrArg (rightTensorIter L X) (Nat.add_assoc a d₁ d₂).symm) ≫
        rightTensorIterHomEquiv L X Y (a + d₁) (b + d₁) d₂
          (rightTensorIterHomEquiv L X Y a b d₁ f) ≫
        eqToHom (congrArg (rightTensorIter L Y) (Nat.add_assoc b d₁ d₂)) := by
  induction d₂ with
  | zero => simp
  | succ _ ih =>
    have ih' := congrArg (fun h ↦ h ▷ L) ih; rw [comp_whiskerRight, comp_whiskerRight] at ih'
    exact ih'.trans (by rw [eqToHom_whiskerRight, eqToHom_whiskerRight]; rfl)

/-- Conjugation of `rightTensorIterHomEquiv` along `eqToHom` degree transports. -/
theorem rightTensorIterHomEquiv_eqToHom_conj (L : C) [HasLefschetzCancellation L]
    {X Y : C} {a a' b b' : ℕ} (ha : a = a') (hb : b = b') (d : ℕ)
    (f : rightTensorIter L X a ⟶ rightTensorIter L Y b) :
    rightTensorIterHomEquiv L X Y a' b' d (eqToHom (congrArg (rightTensorIter L X) ha.symm) ≫ f ≫
      eqToHom (congrArg (rightTensorIter L Y) hb)) =
      eqToHom (congrArg (fun n ↦ rightTensorIter L X (n + d)) ha.symm) ≫
        rightTensorIterHomEquiv L X Y a b d f ≫
        eqToHom (congrArg (fun n ↦ rightTensorIter L Y (n + d)) hb) := by subst ha; subst hb; simp
end LefschetzCancellation

section LefschetzCancellationAdditiveLinear
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
section Preadditive
variable [Preadditive C] [MonoidalPreadditive C]

/-- Iterated right tensoring is additive in a monoidal preadditive category. -/
instance instAdditiveRightTensorIterFunctor (L : C) :
    (k : ℕ) → (rightTensorIterFunctor L k).Additive
  | 0 => inferInstanceAs (𝟭 C).Additive
  | k + 1 => have := instAdditiveRightTensorIterFunctor L k
    inferInstanceAs (rightTensorIterFunctor L k ⋙ tensorRight L).Additive

/-- `rightTensorIterHomEquiv` preserves addition of morphisms. -/
@[simp] theorem rightTensorIterHomEquiv_add_hom (L : C) [HasLefschetzCancellation L]
    {X Y : C} (a b d : ℕ) (f g : rightTensorIter L X a ⟶ rightTensorIter L Y b) :
    rightTensorIterHomEquiv L X Y a b d (f + g) =
      rightTensorIterHomEquiv L X Y a b d f + rightTensorIterHomEquiv L X Y a b d g := by
  induction d with
  | zero => rfl
  | succ _ ih => rw [rightTensorIterHomEquiv_succ, ih, MonoidalPreadditive.add_whiskerRight]; rfl

/-- Additive-group isomorphism upgrade of `PaperLib.CategoryTheory.rightTensorIterHomEquiv`. -/
noncomputable def rightTensorIterHomAddEquiv (L : C) [HasLefschetzCancellation L]
    (X Y : C) (a b d : ℕ) : (rightTensorIter L X a ⟶ rightTensorIter L Y b) ≃+
      (rightTensorIter L X (a + d) ⟶ rightTensorIter L Y (b + d)) :=
  { rightTensorIterHomEquiv L X Y a b d with map_add' := rightTensorIterHomEquiv_add_hom L a b d }

/-- Forward evaluation of `rightTensorIterHomAddEquiv` agrees with `rightTensorIterHomEquiv`. -/
@[simp] theorem rightTensorIterHomAddEquiv_apply (L : C) [HasLefschetzCancellation L]
    (X Y : C) (a b d : ℕ) (f : rightTensorIter L X a ⟶ rightTensorIter L Y b) :
    rightTensorIterHomAddEquiv L X Y a b d f = rightTensorIterHomEquiv L X Y a b d f := by rfl

/-- Inverse evaluation of `rightTensorIterHomAddEquiv` agrees with `rightTensorIterHomEquiv`. -/
@[simp] theorem rightTensorIterHomAddEquiv_symm_apply (L : C) [HasLefschetzCancellation L]
    (X Y : C) (a b d : ℕ) (g : rightTensorIter L X (a + d) ⟶ rightTensorIter L Y (b + d)) :
    (rightTensorIterHomAddEquiv L X Y a b d).symm g =
      (rightTensorIterHomEquiv L X Y a b d).symm g := by rfl
end Preadditive

section Linear
variable {R : Type*} [Semiring R] [Preadditive C] [Linear R C] [MonoidalPreadditive C]
  [MonoidalLinear R C]

/-- Iterated right tensoring is $R$-linear in an $R$-linear monoidal category. -/
instance instLinearRightTensorIterFunctor (L : C) : (k : ℕ) → (rightTensorIterFunctor L k).Linear R
  | 0 => inferInstanceAs ((𝟭 C).Linear R)
  | k + 1 => have := instLinearRightTensorIterFunctor L k
    inferInstanceAs ((rightTensorIterFunctor L k ⋙ tensorRight L).Linear R)

/-- `rightTensorIterHomEquiv` preserves $R$-scalar multiplication of morphisms. -/
@[simp] theorem rightTensorIterHomEquiv_smul (L : C) [HasLefschetzCancellation L]
    {X Y : C} (a b d : ℕ) (r : R) (f : rightTensorIter L X a ⟶ rightTensorIter L Y b) :
    rightTensorIterHomEquiv L X Y a b d (r • f) = r • rightTensorIterHomEquiv L X Y a b d f := by
  induction d with
  | zero => rfl
  | succ _ ih => rw [rightTensorIterHomEquiv_succ, ih, MonoidalLinear.smul_whiskerRight]; rfl

variable (R) in
/-- $R$-linear isomorphism upgrade of `PaperLib.CategoryTheory.rightTensorIterHomEquiv`. -/
noncomputable def rightTensorIterHomLinearEquiv (L : C) [HasLefschetzCancellation L]
    (X Y : C) (a b d : ℕ) : (rightTensorIter L X a ⟶ rightTensorIter L Y b) ≃ₗ[R]
      (rightTensorIter L X (a + d) ⟶ rightTensorIter L Y (b + d)) :=
  { rightTensorIterHomAddEquiv L X Y a b d with map_smul' := rightTensorIterHomEquiv_smul L a b d }

/-- Forward evaluation of `rightTensorIterHomLinearEquiv` agrees with `rightTensorIterHomEquiv`. -/
@[simp] theorem rightTensorIterHomLinearEquiv_apply (L : C) [HasLefschetzCancellation L]
    (X Y : C) (a b d : ℕ) (f : rightTensorIter L X a ⟶ rightTensorIter L Y b) :
    rightTensorIterHomLinearEquiv R L X Y a b d f = rightTensorIterHomEquiv L X Y a b d f := by rfl
end Linear
end LefschetzCancellationAdditiveLinear

/-! ### 2. Domain-Authentic Non-Vacuity Witnesses -/

section Witnesses

/-- Degree-$1$ rational vector space $\mathbb{Q}[1]$ in `GradedObject ℕ (ModuleCat ℚ)`. -/
noncomputable abbrev gradedDegOneQ : GradedObject ℕ (ModuleCat ℚ) :=
  (GradedObject.single 1).obj (𝟙_ (ModuleCat ℚ))

private noncomputable def tensorGradedDegOneQIso (X : GradedObject ℕ (ModuleCat ℚ)) (m : ℕ) :
    (X ⊗ gradedDegOneQ) (m + 1) ≅ X m where
  hom := GradedObject.Monoidal.tensorObjDesc fun p q _ ↦
    if hq : q = 1 then eqToHom (congrArg X (by omega : p = m)) ▷ gradedDegOneQ q ≫
      X m ◁ (GradedObject.singleObjApplyIsoOfEq 1 (𝟙_ (ModuleCat ℚ)) q hq).hom ≫ (ρ_ (X m)).hom
    else 0
  inv := (ρ_ (X m)).inv ≫ X m ◁ (GradedObject.singleObjApplyIso 1 (𝟙_ (ModuleCat ℚ))).inv ≫
    GradedObject.Monoidal.ιTensorObj X gradedDegOneQ m 1 (m + 1) rfl
  hom_inv_id := by
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q h ↦ ?_
    by_cases hq : q = 1
    · subst hq; have hp : p = m := by omega
      subst hp; rw [GradedObject.Monoidal.ι_tensorObjDesc_assoc, dite_eq_left rfl]
      change _ = GradedObject.Monoidal.ιTensorObj X gradedDegOneQ p 1 (p + 1) h ≫ 𝟙 _; simp
    · exact ((tensorLeft (X p)).map_isZero
        (GradedObject.isInitialSingleObjApply 1 (𝟙_ (ModuleCat ℚ)) q hq).isZero).eq_of_src _ _
  inv_hom_id := by rw [assoc, assoc, GradedObject.Monoidal.ι_tensorObjDesc, dite_eq_left rfl]; simp

/-- Tensoring on the right with `gradedDegOneQ` has zero object in degree `0`. -/
theorem isZero_tensorGradedDegOneQ_zero (X : GradedObject ℕ (ModuleCat ℚ)) :
    IsZero ((X ⊗ gradedDegOneQ) 0) := by
  have hInit : IsInitial ((X ⊗ gradedDegOneQ) 0) :=
    IsInitial.ofUniqueHom (fun _ ↦ 0) fun _ _ ↦ GradedObject.Monoidal.tensorObj_ext _ _ fun p q _ ↦
      ((tensorLeft (X p)).map_isZero (GradedObject.isInitialSingleObjApply 1 (𝟙_ (ModuleCat ℚ)) q
        (by omega)).isZero).eq_of_src _ _
  exact (IsZero.iff_id_eq_zero _).mpr (hInit.hom_ext _ _)

private theorem tensorGradedDegOneQIso_conj {X Y : GradedObject ℕ (ModuleCat ℚ)}
    (φ : X ⟶ Y) (m : ℕ) : (tensorGradedDegOneQIso X m).inv ≫ (φ ▷ gradedDegOneQ) (m + 1) ≫
      (tensorGradedDegOneQIso Y m).hom = φ m := by
  dsimp [tensorGradedDegOneQIso]
  change (ρ_ (X m)).inv ≫ X m ◁ (GradedObject.singleObjApplyIso 1 (𝟙_ (ModuleCat ℚ))).inv ≫
    GradedObject.Monoidal.ιTensorObj X gradedDegOneQ m 1 (m + 1) rfl ≫
    GradedObject.Monoidal.tensorHom φ (𝟙 gradedDegOneQ) (m + 1) ≫ _ = φ m
  rw [GradedObject.Monoidal.ι_tensorHom_assoc, GradedObject.Monoidal.ι_tensorObjDesc,
    dite_eq_left rfl]
  simp only [GradedObject.categoryOfGradedObjects_id, MonoidalCategory.tensorHom_id, eqToHom_refl,
    id_whiskerRight, id_comp, whisker_exchange_assoc, ← whiskerLeft_comp_assoc,
    Iso.inv_hom_id, whiskerLeft_id, rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- `GradedObject ℕ (ModuleCat ℚ)` is nontrivial. -/
scoped instance instNontrivialGradedObjectNatModuleCatQ :
    Nontrivial (GradedObject ℕ (ModuleCat.{0} ℚ)) := by
  refine ⟨⟨𝟙_ (GradedObject ℕ (ModuleCat ℚ)), gradedDegOneQ, fun h ↦ ?_⟩⟩
  have h0 : IsZero ((𝟙_ (GradedObject ℕ (ModuleCat ℚ))) 0) := by
    rw [h]; exact (GradedObject.isInitialSingleObjApply 1 (𝟙_ (ModuleCat ℚ)) 0 (by decide)).isZero
  have hid : (𝟙 (𝟙_ (ModuleCat ℚ)) : 𝟙_ (ModuleCat ℚ) ⟶ 𝟙_ (ModuleCat ℚ)) = 0 :=
    (h0.of_iso GradedObject.Monoidal.tensorUnit₀.symm).eq_of_src _ _
  exact one_ne_zero (congrArg (fun f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ ↦
    ModuleCat.Hom.hom f 1) hid)

/-- Positive Lefschetz cancellation witness: `gradedDegOneQ` in `GradedObject ℕ (ModuleCat ℚ)`
satisfies `HasLefschetzCancellation`. -/
instance hasLefschetzCancellation_gradedDegOneQ : HasLefschetzCancellation gradedDegOneQ where
  bijective_whiskerRight X Y := by
    refine ⟨fun f g hfg ↦ GradedObject.hom_ext _ _ fun m ↦ ?_, fun ψ ↦ ?_⟩
    · have hm : (f ▷ gradedDegOneQ) (m + 1) = (g ▷ gradedDegOneQ) (m + 1) := congr_fun hfg (m + 1)
      rw [← tensorGradedDegOneQIso_conj f m, ← tensorGradedDegOneQIso_conj g m, hm]
    · refine ⟨fun m ↦
        (tensorGradedDegOneQIso X m).inv ≫ ψ (m + 1) ≫ (tensorGradedDegOneQIso Y m).hom, ?_⟩
      refine GradedObject.hom_ext _ _ fun k ↦ ?_
      cases k with
      | zero => exact (isZero_tensorGradedDegOneQ_zero X).eq_of_src _ _
      | succ m =>
        rw [← cancel_epi (tensorGradedDegOneQIso X m).inv,
          ← cancel_mono (tensorGradedDegOneQIso Y m).hom]
        simpa [assoc] using tensorGradedDegOneQIso_conj
          (fun n ↦ (tensorGradedDegOneQIso X n).inv ≫ ψ (n + 1) ≫
            (tensorGradedDegOneQIso Y n).hom) m

/-- Negative Lefschetz cancellation witness: `ModuleCat.of ℚ PUnit` does not satisfy
`HasLefschetzCancellation`. -/
theorem not_hasLefschetzCancellation_zero_moduleCatQ :
    ¬ HasLefschetzCancellation (ModuleCat.of ℚ PUnit) := by
  intro h
  let U : ModuleCat ℚ := 𝟙_ (ModuleCat ℚ); let Z : ModuleCat ℚ := ModuleCat.of ℚ PUnit
  have hZ : IsZero Z :=
    (IsZero.iff_id_eq_zero Z).mpr (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _))
  have hid0 : (𝟙 U : U ⟶ U) = 0 :=
    ((hasLefschetzCancellation_iff Z).mp h U U).1
      (((tensorLeft U).map_isZero hZ).eq_of_src (𝟙 U ▷ Z) (0 ▷ Z))
  exact one_ne_zero (congrArg (fun φ : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ ↦
    ModuleCat.Hom.hom φ 1) hid0)
end Witnesses
end PaperLib.CategoryTheory
