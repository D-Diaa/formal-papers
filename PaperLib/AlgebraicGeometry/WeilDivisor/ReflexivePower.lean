module

public import PaperLib.AlgebraicGeometry.WeilDivisor.ReflexiveSheaf
public import TauCeti.AlgebraicGeometry.LineBundle.Basic

import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Reflexive Powers of $\mathcal{O}_X$-Modules and Invertibility Index

For a scheme $X$ and an $\mathcal{O}_X$-module $\mathcal{M}$, the $m$-th reflexive power is the
bidual hull $\mathcal{M}^{[m]} := (\mathcal{M}^{\otimes m})^{\vee\vee}$ of the $m$-fold tensor
power $\mathcal{M}^{\otimes m}$. This module develops the monoidal power functor, reflexive powers,
preservation of invertibility, and the Cartier / Gorenstein invertibility index predicates:

1. **Tensor powers and invertibility preservation** (`tensorPower`, `tensorPowerMap`,
   `tensorPowerIso`, `tensorPowerOneIso`, `tensorPowerAddIso`, `isInvertible_tensorObj`,
   `isInvertible_tensorPower`): iterated monoidal tensor powers in `X.Modules` preserve
   invertibility (`TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X`).
2. **Reflexive powers** (`reflexivePower`, `reflexivePowerMap`, `reflexivePowerIso`,
   `reflexivePowerZeroIso`, `reflexivePowerOneIso`,
   `reflexivePowerOneIsoOfIsReflexive`, `reflexivePowerIsoTensorPowerOfIsLocallyFree`,
   `isInvertible_reflexivePower_of_isInvertible`): functorial bidual hulls of tensor powers agree
   with ordinary tensor powers for finite locally free sheaves and preserve invertibility.
3. **Cartier / Gorenstein invertibility index predicates** (`IsInvertiblePower`,
   `invertiblePowerSet`, `gorensteinIndex`, `pos_gorensteinIndex`,
   `isInvertiblePower_gorensteinIndex`, `gorensteinIndex_le_of_isInvertiblePower`,
   `gorensteinIndex_eq_one_iff`): `IsInvertiblePower M m` requires $m > 0$ so that the trivial
   zeroth power does not collapse `gorensteinIndex M := sInf (invertiblePowerSet M)` to `0`, and
   the minimum-index lemmas guard `sInf ∅ = 0` with `(invertiblePowerSet M).Nonempty`.
4. **Concrete `[Nontrivial]` witnesses on $\mathrm{Spec}\,\mathbb{Z}$**
   (`isInvertiblePower_tilde_int_one`, `gorensteinIndex_tilde_int`,
   `not_isInvertiblePower_tilde_zmod_two`,
   `exists_nontrivial_isInvertiblePower_and_not_isInvertiblePower`): $\widetilde{\mathbb{Z}}$ has
   invertible first power and Gorenstein index $1$, whereas the $2$-torsion sheaf
   $\widetilde{\mathbb{Z}/2\mathbb{Z}}$ has no positive invertible reflexive power.

## Main declarations

- `AlgebraicGeometry.Scheme.Modules.tensorPower`,
  `AlgebraicGeometry.Scheme.Modules.tensorPower_zero`,
  `AlgebraicGeometry.Scheme.Modules.tensorPower_succ`,
  `AlgebraicGeometry.Scheme.Modules.tensorPowerMap`,
  `AlgebraicGeometry.Scheme.Modules.tensorPowerIso`,
  `AlgebraicGeometry.Scheme.Modules.tensorPowerOneIso`,
  `AlgebraicGeometry.Scheme.Modules.tensorPowerAddIso`,
  `AlgebraicGeometry.Scheme.Modules.isInvertible_tensorPower`
- `AlgebraicGeometry.Scheme.Modules.reflexivePower`,
  `AlgebraicGeometry.Scheme.Modules.reflexivePowerMap`,
  `AlgebraicGeometry.Scheme.Modules.reflexivePowerIso`,
  `AlgebraicGeometry.Scheme.Modules.reflexivePowerZeroIso`,
  `AlgebraicGeometry.Scheme.Modules.reflexivePowerOneIso`,
  `AlgebraicGeometry.Scheme.Modules.reflexivePowerOneIsoOfIsReflexive`,
  `AlgebraicGeometry.Scheme.Modules.reflexivePowerIsoTensorPowerOfIsLocallyFree`,
  `AlgebraicGeometry.Scheme.Modules.isInvertible_reflexivePower_of_isInvertible`
- `AlgebraicGeometry.Scheme.Modules.IsInvertiblePower`,
  `AlgebraicGeometry.Scheme.Modules.isInvertiblePower_iff`,
  `AlgebraicGeometry.Scheme.Modules.IsInvertiblePower.of_iso`,
  `AlgebraicGeometry.Scheme.Modules.isInvertiblePower_congr`,
  `AlgebraicGeometry.Scheme.Modules.IsInvertiblePower.one`,
  `AlgebraicGeometry.Scheme.Modules.invertiblePowerSet`,
  `AlgebraicGeometry.Scheme.Modules.gorensteinIndex`,
  `AlgebraicGeometry.Scheme.Modules.pos_gorensteinIndex`,
  `AlgebraicGeometry.Scheme.Modules.isInvertiblePower_gorensteinIndex`,
  `AlgebraicGeometry.Scheme.Modules.gorensteinIndex_le_of_isInvertiblePower`,
  `AlgebraicGeometry.Scheme.Modules.gorensteinIndex_eq_one_iff`
- `AlgebraicGeometry.Scheme.Modules.isInvertiblePower_tilde_int_one`,
  `AlgebraicGeometry.Scheme.Modules.gorensteinIndex_tilde_int`,
  `AlgebraicGeometry.Scheme.Modules.not_isInvertiblePower_tilde_zmod_two`,
  `AlgebraicGeometry.Scheme.Modules.exists_nontrivial_isInvertiblePower_and_not_isInvertiblePower`
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

/-! ### Tensor Powers and Invertibility Preservation -/

/-- The $m$-th monoidal tensor power $\mathcal{M}^{\otimes m}$ of an $\mathcal{O}_X$-module
$\mathcal{M}$, defined recursively by $\mathcal{M}^{\otimes 0} = \mathcal{O}_X$ and
$\mathcal{M}^{\otimes (n+1)} = \mathcal{M}^{\otimes n} \otimes_{\mathcal{O}_X} \mathcal{M}$. -/
def tensorPower {X : Scheme.{u}} (M : X.Modules) : ℕ → X.Modules
  | 0 => 𝟙_ X.Modules
  | n + 1 => tensorPower M n ⊗ M

/-- The zeroth tensor power is the structure sheaf $\mathcal{O}_X = \mathbb{1}$. -/
@[simp, grind =]
theorem tensorPower_zero {X : Scheme.{u}} (M : X.Modules) :
    tensorPower M 0 = 𝟙_ X.Modules := rfl

/-- The $(n + 1)$-st tensor power is `tensorPower M n ⊗ M`. -/
@[simp, grind =]
theorem tensorPower_succ {X : Scheme.{u}} (M : X.Modules) (n : ℕ) :
    tensorPower M (n + 1) = tensorPower M n ⊗ M := rfl

/-- Functoriality of `tensorPower` on morphisms of $\mathcal{O}_X$-modules. -/
def tensorPowerMap {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N) :
    ∀ m : ℕ, tensorPower M m ⟶ tensorPower N m
  | 0 => 𝟙 (𝟙_ X.Modules)
  | n + 1 => tensorPowerMap f n ⊗ₘ f

@[simp, grind =]
lemma tensorPowerMap_zero {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N) :
    tensorPowerMap f 0 = 𝟙 (𝟙_ X.Modules) := rfl

@[simp, grind =]
lemma tensorPowerMap_succ {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N) (n : ℕ) :
    tensorPowerMap f (n + 1) = tensorPowerMap f n ⊗ₘ f := rfl

@[simp, grind =]
lemma tensorPowerMap_id {X : Scheme.{u}} (M : X.Modules) :
    ∀ m : ℕ, tensorPowerMap (𝟙 M) m = 𝟙 (tensorPower M m)
  | 0 => rfl
  | n + 1 => by
    rw [tensorPowerMap_succ, tensorPowerMap_id M n, id_tensorHom_id]
    rfl

@[simp, reassoc, grind =]
lemma tensorPowerMap_comp {X : Scheme.{u}} {M N P : X.Modules} (f : M ⟶ N) (g : N ⟶ P) :
    ∀ m : ℕ, tensorPowerMap (f ≫ g) m = tensorPowerMap f m ≫ tensorPowerMap g m
  | 0 => (Category.id_comp _).symm
  | n + 1 => by
    rw [tensorPowerMap_succ, tensorPowerMap_succ, tensorPowerMap_succ,
      tensorPowerMap_comp f g n, ← tensorHom_comp_tensorHom]
    rfl

/-- Isomorphism on tensor powers induced by an isomorphism of $\mathcal{O}_X$-modules. -/
def tensorPowerIso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (m : ℕ) :
    tensorPower M m ≅ tensorPower N m where
  hom := tensorPowerMap e.hom m
  inv := tensorPowerMap e.inv m
  hom_inv_id := by rw [← tensorPowerMap_comp, e.hom_inv_id, tensorPowerMap_id]
  inv_hom_id := by rw [← tensorPowerMap_comp, e.inv_hom_id, tensorPowerMap_id]

@[simp, grind =]
lemma tensorPowerIso_hom {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (m : ℕ) :
    (tensorPowerIso e m).hom = tensorPowerMap e.hom m := rfl

@[simp, grind =]
lemma tensorPowerIso_inv {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (m : ℕ) :
    (tensorPowerIso e m).inv = tensorPowerMap e.inv m := rfl

@[simp, grind =]
lemma tensorPowerIso_id {X : Scheme.{u}} (M : X.Modules) (m : ℕ) :
    tensorPowerIso (Iso.refl M) m = Iso.refl (tensorPower M m) := by
  apply Iso.ext
  exact tensorPowerMap_id M m

@[simp, grind =]
lemma tensorPowerIso_comp {X : Scheme.{u}} {M N P : X.Modules}
    (e : M ≅ N) (f : N ≅ P) (m : ℕ) :
    tensorPowerIso (e ≪≫ f) m = tensorPowerIso e m ≪≫ tensorPowerIso f m := by
  apply Iso.ext
  exact tensorPowerMap_comp e.hom f.hom m

/-- Canonical identification $\mathcal{M}^{\otimes 1} \cong \mathcal{M}$. -/
def tensorPowerOneIso {X : Scheme.{u}} (M : X.Modules) :
    tensorPower M 1 ≅ M :=
  λ_ M

@[simp, grind =]
lemma tensorPowerOneIso_hom {X : Scheme.{u}} (M : X.Modules) :
    (tensorPowerOneIso M).hom = (λ_ M).hom := rfl

@[simp, grind =]
lemma tensorPowerOneIso_inv {X : Scheme.{u}} (M : X.Modules) :
    (tensorPowerOneIso M).inv = (λ_ M).inv := rfl

/-- Canonical additivity isomorphism
$\mathcal{M}^{\otimes (m + n)} \cong
\mathcal{M}^{\otimes m} \otimes_{\mathcal{O}_X} \mathcal{M}^{\otimes n}$. -/
def tensorPowerAddIso {X : Scheme.{u}} (M : X.Modules) (m : ℕ) :
    ∀ n : ℕ, tensorPower M (m + n) ≅ tensorPower M m ⊗ tensorPower M n
  | 0 => (ρ_ (tensorPower M m)).symm
  | n + 1 =>
    (tensorPowerAddIso M m n ⊗ᵢ Iso.refl M) ≪≫
      α_ (tensorPower M m) (tensorPower M n) M

@[simp, grind =]
lemma tensorPowerAddIso_zero_hom {X : Scheme.{u}} (M : X.Modules) (m : ℕ) :
    (tensorPowerAddIso M m 0).hom = (ρ_ (tensorPower M m)).inv := rfl

@[simp, grind =]
lemma tensorPowerAddIso_zero_inv {X : Scheme.{u}} (M : X.Modules) (m : ℕ) :
    (tensorPowerAddIso M m 0).inv = (ρ_ (tensorPower M m)).hom := rfl

@[simp, grind =]
lemma tensorPowerAddIso_succ_hom {X : Scheme.{u}} (M : X.Modules) (m n : ℕ) :
    (tensorPowerAddIso M m (n + 1)).hom =
      (tensorPowerAddIso M m n).hom ▷ M ≫ (α_ (tensorPower M m) (tensorPower M n) M).hom := by
  change ((tensorPowerAddIso M m n).hom ⊗ₘ 𝟙 M) ≫
      (α_ (tensorPower M m) (tensorPower M n) M).hom = _
  rw [tensorHom_id]

@[simp, grind =]
lemma tensorPowerAddIso_succ_inv {X : Scheme.{u}} (M : X.Modules) (m n : ℕ) :
    (tensorPowerAddIso M m (n + 1)).inv =
      (α_ (tensorPower M m) (tensorPower M n) M).inv ≫ (tensorPowerAddIso M m n).inv ▷ M := by
  change (α_ (tensorPower M m) (tensorPower M n) M).inv ≫
      ((tensorPowerAddIso M m n).inv ⊗ₘ 𝟙 M) = _
  rw [tensorHom_id]

/-- The monoidal tensor product of two invertible $\mathcal{O}_X$-modules is invertible. -/
theorem isInvertible_tensorObj {X : Scheme.{u}} (M N : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N] :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (M ⊗ N) := by
  have hprod : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
      (TauCeti.SheafOfModules.tensorProduct X.sheaf M N) :=
    TauCeti.SheafOfModules.IsInvertible.tensorProduct (R := X.sheaf) (M := M) (N := N)
  let e : TauCeti.SheafOfModules.tensorProduct X.sheaf M N ≅ M ⊗ N :=
    isoOfSheafIso X
      (TauCeti.SheafOfModules.tensorProductIso X.sheaf M N ≪≫ (M.tensorUnderlyingIso N).symm)
  exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_of_iso e hprod

/-- Every tensor power $\mathcal{M}^{\otimes m}$ of an invertible $\mathcal{O}_X$-module
$\mathcal{M}$ is invertible. -/
instance isInvertible_tensorPower {X : Scheme.{u}} (M : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] :
    ∀ m : ℕ, TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (tensorPower M m)
  | 0 => TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_tensorUnit X
  | n + 1 =>
    have _ := isInvertible_tensorPower M n
    isInvertible_tensorObj (tensorPower M n) M

/-! ### Reflexive Powers -/

/-- The $m$-th reflexive power $\mathcal{M}^{[m]} := (\mathcal{M}^{\otimes m})^{\vee\vee}$ of an
$\mathcal{O}_X$-module $\mathcal{M}$. -/
def reflexivePower {X : Scheme.{u}} (M : X.Modules) (m : ℕ) : X.Modules :=
  reflexiveHull (tensorPower M m)

/-- Definitional unfolding of `reflexivePower`. -/
theorem reflexivePower_def {X : Scheme.{u}} (M : X.Modules) (m : ℕ) :
    reflexivePower M m = reflexiveHull (tensorPower M m) := rfl

/-- Functoriality of `reflexivePower` on morphisms of $\mathcal{O}_X$-modules. -/
def reflexivePowerMap {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N) (m : ℕ) :
    reflexivePower M m ⟶ reflexivePower N m :=
  reflexiveHullMap (tensorPowerMap f m)

/-- Definitional unfolding of `reflexivePowerMap`. -/
theorem reflexivePowerMap_def {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N) (m : ℕ) :
    reflexivePowerMap f m = reflexiveHullMap (tensorPowerMap f m) := rfl

@[simp, grind =]
lemma reflexivePowerMap_id {X : Scheme.{u}} (M : X.Modules) (m : ℕ) :
    reflexivePowerMap (𝟙 M) m = 𝟙 (reflexivePower M m) := by
  rw [reflexivePowerMap_def, tensorPowerMap_id, reflexiveHullMap_id]
  rfl

@[simp, reassoc, grind =]
lemma reflexivePowerMap_comp {X : Scheme.{u}} {M N P : X.Modules}
    (f : M ⟶ N) (g : N ⟶ P) (m : ℕ) :
    reflexivePowerMap (f ≫ g) m = reflexivePowerMap f m ≫ reflexivePowerMap g m := by
  rw [reflexivePowerMap_def, reflexivePowerMap_def, reflexivePowerMap_def,
    tensorPowerMap_comp, reflexiveHullMap_comp]
  rfl

/-- Isomorphism on reflexive powers induced by an isomorphism of $\mathcal{O}_X$-modules. -/
def reflexivePowerIso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (m : ℕ) :
    reflexivePower M m ≅ reflexivePower N m :=
  reflexiveHullIso (tensorPowerIso e m)

@[simp, grind =]
lemma reflexivePowerIso_hom {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (m : ℕ) :
    (reflexivePowerIso e m).hom = reflexivePowerMap e.hom m := rfl

@[simp, grind =]
lemma reflexivePowerIso_inv {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (m : ℕ) :
    (reflexivePowerIso e m).inv = reflexivePowerMap e.inv m := rfl

@[simp, grind =]
lemma reflexivePowerIso_id {X : Scheme.{u}} (M : X.Modules) (m : ℕ) :
    reflexivePowerIso (Iso.refl M) m = Iso.refl (reflexivePower M m) := by
  apply Iso.ext
  exact reflexivePowerMap_id M m

@[simp, grind =]
lemma reflexivePowerIso_comp {X : Scheme.{u}} {M N P : X.Modules}
    (e : M ≅ N) (f : N ≅ P) (m : ℕ) :
    reflexivePowerIso (e ≪≫ f) m = reflexivePowerIso e m ≪≫ reflexivePowerIso f m := by
  apply Iso.ext
  exact reflexivePowerMap_comp e.hom f.hom m

private theorem isFiniteLocallyFree_of_isLocallyFree_isFiniteType {X : Scheme.{u}}
    (M : X.Modules) [M.IsLocallyFree] [M.IsFiniteType] :
    isFiniteLocallyFree X M := by
  obtain ⟨q, hq, hq'⟩ :=
    _root_.SheafOfModules.IsLocallyFree.exists_isLocallyFreeData_isFiniteType (M := M)
  have _ := hq
  have _ := hq'
  exact ⟨‹M.IsLocallyFree›, q.isFinitePresentation⟩

private theorem isFiniteLocallyFree_tensorPower {X : Scheme.{u}} (M : X.Modules)
    [M.IsLocallyFree] [M.IsFiniteType] :
    ∀ m : ℕ, isFiniteLocallyFree X (tensorPower M m)
  | 0 => (isFiniteLocallyFree X).prop_unit
  | n + 1 =>
    (isFiniteLocallyFree X).prop_tensor
      (isFiniteLocallyFree_tensorPower M n)
      (isFiniteLocallyFree_of_isLocallyFree_isFiniteType M)

/-- Every tensor power $\mathcal{M}^{\otimes m}$ of a finite locally free
$\mathcal{O}_X$-module $\mathcal{M}$ is reflexive. -/
theorem isReflexive_tensorPower_of_isLocallyFree {X : Scheme.{u}} (M : X.Modules)
    [M.IsLocallyFree] [M.IsFiniteType] (m : ℕ) :
    IsReflexive (tensorPower M m) := by
  have hflf : isFiniteLocallyFree X (tensorPower M m) := isFiniteLocallyFree_tensorPower M m
  have _ : (tensorPower M m).IsLocallyFree := hflf.1
  have _ : (tensorPower M m).IsFiniteType :=
    let F : _root_.SheafOfModules X.ringCatSheaf := tensorPower M m
    have _ : F.IsFinitePresentation := hflf.2
    inferInstanceAs F.IsFiniteType
  exact inferInstance

attribute [instance] isReflexive_tensorPower_of_isLocallyFree

/-- The structure sheaf $\mathcal{O}_X = \mathbb{1}$ is reflexive. -/
theorem isReflexive_tensorUnit {X : Scheme.{u}} :
    IsReflexive (𝟙_ X.Modules) := by
  have hunit : isFiniteLocallyFree X (𝟙_ X.Modules) := (isFiniteLocallyFree X).prop_unit
  have _ : (𝟙_ X.Modules).IsLocallyFree := hunit.1
  have _ : (𝟙_ X.Modules).IsFiniteType :=
    let F : _root_.SheafOfModules X.ringCatSheaf := 𝟙_ X.Modules
    have _ : F.IsFinitePresentation := hunit.2
    inferInstanceAs F.IsFiniteType
  exact inferInstance

attribute [instance] isReflexive_tensorUnit

/-- For any finite locally free $\mathcal{O}_X$-module $\mathcal{M}$, every reflexive power
agrees canonically with the ordinary tensor power:
$\mathcal{M}^{[m]} \cong \mathcal{M}^{\otimes m}$. -/
def reflexivePowerIsoTensorPowerOfIsLocallyFree {X : Scheme.{u}} (M : X.Modules)
    [M.IsLocallyFree] [M.IsFiniteType] (m : ℕ) :
    reflexivePower M m ≅ tensorPower M m :=
  (asIso (TauCeti.doubleDualMap (tensorPower M m))).symm

@[simp, grind =]
lemma reflexivePowerIsoTensorPowerOfIsLocallyFree_hom {X : Scheme.{u}} (M : X.Modules)
    [M.IsLocallyFree] [M.IsFiniteType] (m : ℕ) :
    (reflexivePowerIsoTensorPowerOfIsLocallyFree M m).hom =
      CategoryTheory.inv (TauCeti.doubleDualMap (tensorPower M m)) := rfl

@[simp, grind =]
lemma reflexivePowerIsoTensorPowerOfIsLocallyFree_inv {X : Scheme.{u}} (M : X.Modules)
    [M.IsLocallyFree] [M.IsFiniteType] (m : ℕ) :
    (reflexivePowerIsoTensorPowerOfIsLocallyFree M m).inv =
      TauCeti.doubleDualMap (tensorPower M m) := rfl

/-- Canonical identification $\mathcal{M}^{[0]} \cong \mathcal{O}_X$ for every
$\mathcal{O}_X$-module $\mathcal{M}$. -/
def reflexivePowerZeroIso {X : Scheme.{u}} (M : X.Modules) :
    reflexivePower M 0 ≅ 𝟙_ X.Modules :=
  (asIso (TauCeti.doubleDualMap (𝟙_ X.Modules))).symm

@[simp, grind =]
lemma reflexivePowerZeroIso_hom {X : Scheme.{u}} (M : X.Modules) :
    (reflexivePowerZeroIso M).hom =
      CategoryTheory.inv (TauCeti.doubleDualMap (𝟙_ X.Modules)) := rfl

@[simp, grind =]
lemma reflexivePowerZeroIso_inv {X : Scheme.{u}} (M : X.Modules) :
    (reflexivePowerZeroIso M).inv = TauCeti.doubleDualMap (𝟙_ X.Modules) := rfl

/-- Canonical identification $\mathcal{M}^{[1]} \cong \mathcal{M}^{\vee\vee}$ with the reflexive
hull of $\mathcal{M}$. -/
def reflexivePowerOneIso {X : Scheme.{u}} (M : X.Modules) :
    reflexivePower M 1 ≅ reflexiveHull M :=
  reflexiveHullIso (tensorPowerOneIso M)

@[simp, grind =]
lemma reflexivePowerOneIso_hom {X : Scheme.{u}} (M : X.Modules) :
    (reflexivePowerOneIso M).hom = reflexiveHullMap (λ_ M).hom := rfl

@[simp, grind =]
lemma reflexivePowerOneIso_inv {X : Scheme.{u}} (M : X.Modules) :
    (reflexivePowerOneIso M).inv = reflexiveHullMap (λ_ M).inv := rfl

/-- For a reflexive $\mathcal{O}_X$-module $\mathcal{M}$, the first reflexive power recovers
$\mathcal{M}$ itself: $\mathcal{M}^{[1]} \cong \mathcal{M}$. -/
def reflexivePowerOneIsoOfIsReflexive {X : Scheme.{u}} (M : X.Modules) [IsReflexive M] :
    reflexivePower M 1 ≅ M :=
  reflexivePowerOneIso M ≪≫ (asIso (TauCeti.doubleDualMap M)).symm

@[simp, grind =]
lemma reflexivePowerOneIsoOfIsReflexive_hom {X : Scheme.{u}} (M : X.Modules) [IsReflexive M] :
    (reflexivePowerOneIsoOfIsReflexive M).hom =
      reflexiveHullMap (λ_ M).hom ≫
        @CategoryTheory.inv _ _ _ _ (TauCeti.doubleDualMap M) IsReflexive.isIso_doubleDualMap := rfl

@[simp, grind =]
lemma reflexivePowerOneIsoOfIsReflexive_inv {X : Scheme.{u}} (M : X.Modules) [IsReflexive M] :
    (reflexivePowerOneIsoOfIsReflexive M).inv =
      TauCeti.doubleDualMap M ≫ reflexiveHullMap (λ_ M).inv := rfl

/-- Every reflexive power $\mathcal{M}^{[m]}$ of an invertible $\mathcal{O}_X$-module
$\mathcal{M}$ is invertible. -/
instance isInvertible_reflexivePower_of_isInvertible {X : Scheme.{u}} (M : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] (m : ℕ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (reflexivePower M m) := by
  have _ : M.IsLocallyFree := TauCeti.SheafOfModules.IsInvertible.isLocallyFree M
  have _ : M.IsFiniteType :=
    let F : _root_.SheafOfModules X.ringCatSheaf := M
    have _ : F.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := M)
    inferInstanceAs F.IsFiniteType
  exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_of_iso
    (reflexivePowerIsoTensorPowerOfIsLocallyFree M m).symm
    (isInvertible_tensorPower M m)

/-! ### Cartier / Gorenstein Invertibility Index Predicates -/

/-- Predicate asserting that $m > 0$ and the $m$-th reflexive power $\mathcal{M}^{[m]}$ is an
invertible $\mathcal{O}_X$-module. Requiring $0 < m$ excludes the trivial zeroth power
$\mathcal{M}^{[0]} \cong \mathcal{O}_X$. -/
def IsInvertiblePower {X : Scheme.{u}} (M : X.Modules) (m : ℕ) : Prop :=
  0 < m ∧ TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (reflexivePower M m)

/-- Definitional characterization of `IsInvertiblePower`. -/
@[simp, grind =]
theorem isInvertiblePower_iff {X : Scheme.{u}} (M : X.Modules) (m : ℕ) :
    IsInvertiblePower M m ↔
      0 < m ∧ TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (reflexivePower M m) :=
  Iff.rfl

/-- `IsInvertiblePower` is preserved under isomorphism of $\mathcal{O}_X$-modules. -/
theorem IsInvertiblePower.of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) {m : ℕ}
    (hM : IsInvertiblePower M m) : IsInvertiblePower N m :=
  ⟨hM.1, (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_of_iso
    (reflexivePowerIso e m) hM.2⟩

/-- Equivalence invariance of `IsInvertiblePower`. -/
theorem isInvertiblePower_congr {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (m : ℕ) :
    IsInvertiblePower M m ↔ IsInvertiblePower N m :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- An invertible $\mathcal{O}_X$-module has `IsInvertiblePower M 1`. -/
theorem IsInvertiblePower.one {X : Scheme.{u}} (M : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] :
    IsInvertiblePower M 1 :=
  ⟨Nat.one_pos, isInvertible_reflexivePower_of_isInvertible M 1⟩

/-- The set of positive integers $m \ge 1$ for which the reflexive power $\mathcal{M}^{[m]}$
is invertible. -/
def invertiblePowerSet {X : Scheme.{u}} (M : X.Modules) : Set ℕ :=
  {m | IsInvertiblePower M m}

@[simp, grind =]
theorem mem_invertiblePowerSet {X : Scheme.{u}} (M : X.Modules) (m : ℕ) :
    m ∈ invertiblePowerSet M ↔ IsInvertiblePower M m := Iff.rfl

/-- The Cartier / Gorenstein invertibility index of an $\mathcal{O}_X$-module $\mathcal{M}$:
the least positive integer $m \ge 1$ such that $\mathcal{M}^{[m]}$ is invertible (totalized to
`0` via `Nat.sInf ∅ = 0` when no positive reflexive power is invertible). -/
def gorensteinIndex {X : Scheme.{u}} (M : X.Modules) : ℕ :=
  sInf (invertiblePowerSet M)

/-- Definitional unfolding of `gorensteinIndex`. -/
theorem gorensteinIndex_def {X : Scheme.{u}} (M : X.Modules) :
    gorensteinIndex M = sInf (invertiblePowerSet M) := rfl

/-- Isomorphic $\mathcal{O}_X$-modules have the same Gorenstein index. -/
theorem gorensteinIndex_congr {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) :
    gorensteinIndex M = gorensteinIndex N := by
  simp only [gorensteinIndex_def]
  congr 1
  ext m
  exact isInvertiblePower_congr e m

/-- When $\mathcal{M}$ admits at least one positive invertible reflexive power, its Gorenstein
index is positive. -/
theorem pos_gorensteinIndex {X : Scheme.{u}} {M : X.Modules}
    (h : (invertiblePowerSet M).Nonempty) :
    0 < gorensteinIndex M :=
  (Nat.sInf_mem h).1

/-- When $\mathcal{M}$ admits at least one positive invertible reflexive power, its Gorenstein
index itself satisfies `IsInvertiblePower`. -/
theorem isInvertiblePower_gorensteinIndex {X : Scheme.{u}} {M : X.Modules}
    (h : (invertiblePowerSet M).Nonempty) :
    IsInvertiblePower M (gorensteinIndex M) :=
  Nat.sInf_mem h

/-- Every $m$ with `IsInvertiblePower M m` bounds `gorensteinIndex M` from above. -/
theorem gorensteinIndex_le_of_isInvertiblePower {X : Scheme.{u}} {M : X.Modules} {m : ℕ}
    (hm : IsInvertiblePower M m) :
    gorensteinIndex M ≤ m :=
  Nat.sInf_le hm

/-- `gorensteinIndex M = 1` holds if and only if the first reflexive power $\mathcal{M}^{[1]}$
is invertible. -/
theorem gorensteinIndex_eq_one_iff {X : Scheme.{u}} (M : X.Modules) :
    gorensteinIndex M = 1 ↔ IsInvertiblePower M 1 := by
  constructor
  · intro h
    have hne : (invertiblePowerSet M).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hzero : gorensteinIndex M = 0 := by
        rw [gorensteinIndex_def, hempty, Nat.sInf_empty]
      omega
    exact h ▸ isInvertiblePower_gorensteinIndex hne
  · intro h1
    have hne : (invertiblePowerSet M).Nonempty := ⟨1, h1⟩
    have hpos : 0 < gorensteinIndex M := pos_gorensteinIndex hne
    have hle : gorensteinIndex M ≤ 1 := gorensteinIndex_le_of_isInvertiblePower h1
    omega

/-! ### Concrete `[Nontrivial]` Witnesses on $\mathrm{Spec}\,\mathbb{Z}$ -/

section Witnesses

private lemma add_self_eq_zero_of_pre_add_self {X : Scheme.{u}} {M : X.Modules}
    (hM : 𝟙 M + 𝟙 M = 0) :
    𝟙 (M ⟶[X.Modules] 𝟙_ X.Modules) + 𝟙 (M ⟶[X.Modules] 𝟙_ X.Modules) = 0 := by
  let _ : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  apply uncurry_injective
  have hun : uncurry ((pre (𝟙 M + 𝟙 M)).app (𝟙_ X.Modules)) = 0 := by
    rw [hM, uncurry_pre, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]
  have hadd : uncurry ((pre (𝟙 M + 𝟙 M)).app (𝟙_ X.Modules)) =
      uncurry (𝟙 (M ⟶[X.Modules] 𝟙_ X.Modules)) +
        uncurry (𝟙 (M ⟶[X.Modules] 𝟙_ X.Modules)) := by
    rw [uncurry_pre, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
      ← uncurry_pre, pre_id, NatTrans.id_app]
  have hunadd : uncurry (𝟙 (M ⟶[X.Modules] 𝟙_ X.Modules) +
      𝟙 (M ⟶[X.Modules] 𝟙_ X.Modules)) =
      uncurry (𝟙 (M ⟶[X.Modules] 𝟙_ X.Modules)) +
        uncurry (𝟙 (M ⟶[X.Modules] 𝟙_ X.Modules)) := by
    simp only [uncurry_eq, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]
  rw [hunadd, ← hadd, hun, uncurry_eq, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp]

private lemma add_self_eq_zero_reflexivePower_zmod_two (n : ℕ) :
    let N := (tilde.functor (.of ℤ)).obj (ModuleCat.of ℤ (ZMod 2))
    𝟙 (reflexivePower N (n + 1)) + 𝟙 (reflexivePower N (n + 1)) = 0 := by
  intro N
  let _ : MonoidalPreadditive (Spec (.of ℤ)).Modules :=
    TauCeti.SheafOfModules.monoidalPreadditive (Spec (.of ℤ)).sheaf
  have hN : 𝟙 N + 𝟙 N = 0 := by
    refine TauCeti.AlgebraicGeometry.tilde_hom_ext fun z ↦ ?_
    have hz : (z : ZMod 2) + z = 0 := by fin_cases z <;> decide
    have hsum :
        (tilde.toOpen (R := .of ℤ) (ModuleCat.of ℤ (ZMod 2)) ⊤ z : N.val.obj (.op ⊤)) +
          tilde.toOpen (R := .of ℤ) (ModuleCat.of ℤ (ZMod 2)) ⊤ z = 0 := by
      rw [← map_add, hz, map_zero]
    exact hsum
  have hpow : 𝟙 (tensorPower N (n + 1)) + 𝟙 (tensorPower N (n + 1)) = 0 := by
    rw [tensorPower_succ]
    calc
      𝟙 (tensorPower N n ⊗ N) + 𝟙 (tensorPower N n ⊗ N)
          = tensorPower N n ◁ 𝟙 N + tensorPower N n ◁ 𝟙 N := by rw [whiskerLeft_id]
      _ = tensorPower N n ◁ (𝟙 N + 𝟙 N) := (MonoidalPreadditive.whiskerLeft_add _ _).symm
      _ = 0 := by rw [hN, MonoidalPreadditive.whiskerLeft_zero]
  rw [reflexivePower_def, reflexiveHull_def]
  exact add_self_eq_zero_of_pre_add_self (add_self_eq_zero_of_pre_add_self hpow)

private lemma nontrivial_spec_int : Nontrivial (Spec (.of ℤ)) := by
  have _ : NoZeroDivisors (ZMod 2) := ⟨by decide⟩
  refine ⟨⟨⊥, Ideal.isPrime_bot⟩,
    ⟨RingHom.ker (Int.castRingHom (ZMod 2)), RingHom.ker_isPrime _⟩, ?_⟩
  intro h
  have hmem : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := by
    have hid : (⊥ : Ideal ℤ) = RingHom.ker (Int.castRingHom (ZMod 2)) :=
      congrArg PrimeSpectrum.asIdeal h
    rw [hid, RingHom.mem_ker]
    decide
  exact (by decide : (2 : ℤ) ≠ 0) (Ideal.mem_bot.mp hmem)

/-- The structure sheaf $\widetilde{\mathbb{Z}}$ on $\mathrm{Spec}\,\mathbb{Z}$ satisfies
`IsInvertiblePower _ 1`. -/
theorem isInvertiblePower_tilde_int_one :
    IsInvertiblePower ((tilde.functor (.of ℤ)).obj (ModuleCat.of ℤ ℤ)) 1 := by
  let M : (Spec (.of ℤ)).Modules := (tilde.functor (.of ℤ)).obj (ModuleCat.of ℤ ℤ)
  have _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Spec (.of ℤ)) M :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Spec (.of ℤ))).prop_of_iso
      (tildeSelf (R := .of ℤ)).symm
      (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_tensorUnit (Spec (.of ℤ)))
  exact IsInvertiblePower.one M

/-- The structure sheaf $\widetilde{\mathbb{Z}}$ on $\mathrm{Spec}\,\mathbb{Z}$ has Gorenstein
index `1`. -/
theorem gorensteinIndex_tilde_int :
    gorensteinIndex ((tilde.functor (.of ℤ)).obj (ModuleCat.of ℤ ℤ)) = 1 :=
  (gorensteinIndex_eq_one_iff _).mpr isInvertiblePower_tilde_int_one

/-- The $2$-torsion skyscraper sheaf $\widetilde{\mathbb{Z}/2\mathbb{Z}}$ on
$\mathrm{Spec}\,\mathbb{Z}$ fails `IsInvertiblePower _ m` for every $m : \mathbb{N}$. -/
theorem not_isInvertiblePower_tilde_zmod_two (m : ℕ) :
    ¬ IsInvertiblePower ((tilde.functor (.of ℤ)).obj (ModuleCat.of ℤ (ZMod 2))) m := by
  intro ⟨hm, hinv⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let P := reflexivePower ((tilde.functor (.of ℤ)).obj (ModuleCat.of ℤ (ZMod 2))) (n + 1)
  have hadd : 𝟙 P + 𝟙 P = 0 := add_self_eq_zero_reflexivePower_zmod_two n
  let x : Spec (.of ℤ) := ⟨⊥, Ideal.isPrime_bot⟩
  have hstalk : ∀ g : P.presheaf.stalk x, g + g = 0 := by
    intro g
    obtain ⟨U, hxU, s, rfl⟩ := P.presheaf.exists_germ_eq g
    have hs : s + s = 0 := congrArg (fun φ : P ⟶ P ↦ φ.app U s) hadd
    rw [← map_add, hs, map_zero]
  have _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Spec (.of ℤ)) P := hinv
  obtain ⟨e⟩ := nonempty_linearEquiv_stalk_of_isInvertible P x
  have h11 : (1 : (Spec (.of ℤ)).presheaf.stalk x) + 1 = 0 := by
    apply e.injective
    rw [map_add, map_zero]
    exact hstalk (e 1)
  have htwo : ((Spec.stalkIso (.of ℤ) x).hom.hom (1 + 1)) = 0 := by
    rw [h11, map_zero]
  have h2_loc : (2 : Localization.AtPrime (⊥ : Ideal ℤ)) = 0 := by
    rw [map_add, map_one, one_add_one_eq_two] at htwo
    exact htwo
  have hinj : Function.Injective (algebraMap ℤ (Localization.AtPrime (⊥ : Ideal ℤ))) :=
    IsLocalization.injective _ (Ideal.primeCompl_le_nonZeroDivisors (⊥ : Ideal ℤ))
  have h2_int : (2 : ℤ) = 0 := hinj (by simpa [map_ofNat] using h2_loc)
  exact (by decide : (2 : ℤ) ≠ 0) h2_int

/-- Concrete `[Nontrivial]` non-vacuity and non-tautology witness on $\mathrm{Spec}\,\mathbb{Z}$:
$\mathrm{Spec}\,\mathbb{Z}$ is a nontrivial scheme admitting a coherent sheaf with
`IsInvertiblePower _ 1` and `gorensteinIndex = 1` as well as a coherent sheaf failing
`IsInvertiblePower _ m` for every $m : \mathbb{N}$. -/
theorem exists_nontrivial_isInvertiblePower_and_not_isInvertiblePower :
    Nontrivial (Spec (.of ℤ)) ∧
      (∃ M : (Spec (.of ℤ)).Modules, M.IsQuasicoherent ∧ M.IsFiniteType ∧
        IsInvertiblePower M 1 ∧ gorensteinIndex M = 1) ∧
      (∃ N : (Spec (.of ℤ)).Modules, N.IsQuasicoherent ∧ N.IsFiniteType ∧
        ∀ m : ℕ, ¬ IsInvertiblePower N m) :=
  ⟨nontrivial_spec_int,
    ⟨(tilde.functor (.of ℤ)).obj (ModuleCat.of ℤ ℤ),
      inferInstance,
      inferInstanceAs (tilde (R := .of ℤ) (ModuleCat.of ℤ ℤ)).IsFiniteType,
      isInvertiblePower_tilde_int_one,
      gorensteinIndex_tilde_int⟩,
    ⟨(tilde.functor (.of ℤ)).obj (ModuleCat.of ℤ (ZMod 2)),
      inferInstance,
      inferInstanceAs (tilde (R := .of ℤ) (ModuleCat.of ℤ (ZMod 2))).IsFiniteType,
      not_isInvertiblePower_tilde_zmod_two⟩⟩

end Witnesses

end

end AlgebraicGeometry.Scheme.Modules
