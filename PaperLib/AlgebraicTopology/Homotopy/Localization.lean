module

public import PaperLib.AlgebraicTopology.Homotopy.PointedHomotopySet
public import PaperLib.Topology.Homotopy.HomotopyLimit
public import Mathlib.Analysis.Complex.Circle

import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

/-!
# Topological `p`-Localization, Rationalization, Mislin Genus, and Homotopy-Pullback Patching
Foundations (under standard Lean axioms) for topological `p`-localization and rationalization
directly on canonical
pointed topological spaces `(X, x₀)` and based continuous maps `e : C(X, Y)`, together with the
Mislin genus relation, $H_0$-spaces, and homotopy-pullback patching and retraction/section
detection:
1. **`p`-local and rational groups & spaces**: `Group.IsPLocalGroup p G` (bijective `q`-th power
   for every prime `q ≠ p`) and `Group.IsRationalGroup G` (bijective `n`-th power for every
   `n > 0`), lifted to `TopologicalSpace.IsPLocalSpace p X x₀` and
   `TopologicalSpace.IsRationalSpace X x₀` on `FundamentalGroup X x₀` and every `π_ (n + 1) X x₀`,
   invariant under paths, weak homotopy equivalences, and pointed homotopy equivalences.
2. **Universal `p`-localization and rationalization maps**: `ContinuousMap.IsLocalizationAt` and
   `ContinuousMap.IsRationalization` via bijectivity of `PointedHomotopySet.mapLeft` into all
   `p`-local (respectively rational) target spaces, with uniqueness up to `PointedHomotopyEquiv`,
   functorial induced maps, identity/composition laws, and self-localization of local/rational
   spaces.
3. **Mislin genus and $H_0$-spaces**: `TopologicalSpace.InMislinGenus x₀ y₀` (reflexivity on spaces
   admitting `p`-localizations, symmetry, transitivity, pointed-homotopy invariance) and
   `TopologicalSpace.IsHZeroSpace X x₀` (rationalization admitting an `HSpace` structure, invariant
   under pointed homotopy equivalences).
4. **Homotopy-pullback patching and retraction/section detection**: constructive free and pointed
   map patching into `HomotopyPullback f g` (`HomotopyPullback.liftOfHomotopic`,
   `HomotopyPullback.liftOfHomotopicRel`) and promotion of pointed homotopy retractions/sections up
   to a pointed self-homotopy equivalence to genuine pointed homotopy retractions/sections.
5. **`[Nontrivial]` non-vacuity and separation witnesses**: `ℝ` at `0` satisfies `IsRationalSpace`,
   `IsPLocalSpace`, `IsLocalizationAt`, `IsRationalization`, `IsHZeroSpace`, and `InMislinGenus`,
   while `Circle` at `1` satisfies neither `IsRationalSpace` nor `IsPLocalSpace 2`.

## Main declarations
- `Group.IsPLocalGroup`, `Group.IsRationalGroup`, `Group.IsRationalGroup.isPLocalGroup`,
  `Group.isPLocalGroup_congr`, `Group.isRationalGroup_congr`,
  `Group.isRationalGroup_of_subsingleton`.
- `TopologicalSpace.IsPLocalSpace`, `TopologicalSpace.IsRationalSpace`,
  `TopologicalSpace.IsRationalSpace.isPLocalSpace`,
  `TopologicalSpace.isRationalSpace_of_contractibleSpace`,
  `ContinuousMap.IsWeakHomotopyEquivalence.isPLocalSpace_iff`,
  `ContinuousMap.IsWeakHomotopyEquivalence.isRationalSpace_iff`,
  `TauCeti.PointedHomotopyEquiv.isPLocalSpace_iff`,
  `TauCeti.PointedHomotopyEquiv.isRationalSpace_iff`.
- `ContinuousMap.IsLocalizationAt`, `ContinuousMap.IsRationalization`,
  `ContinuousMap.IsLocalizationAt.pointedHomotopyEquiv`,
  `ContinuousMap.IsRationalization.pointedHomotopyEquiv`,
  `ContinuousMap.IsLocalizationAt.exists_inducedMap`,
  `ContinuousMap.IsLocalizationAt.inducedMap_unique`,
  `ContinuousMap.IsLocalizationAt.inducedMap_id`,
  `ContinuousMap.IsLocalizationAt.inducedMap_comp`,
  `ContinuousMap.IsRationalization.exists_inducedMap`,
  `ContinuousMap.IsRationalization.inducedMap_unique`,
  `ContinuousMap.IsRationalization.inducedMap_id`,
  `ContinuousMap.IsRationalization.inducedMap_comp`,
  `TopologicalSpace.IsPLocalSpace.isLocalizationAt_id`,
  `TopologicalSpace.IsRationalSpace.isRationalization_id`.
- `TopologicalSpace.InMislinGenus`, `TopologicalSpace.InMislinGenus.refl`,
  `TopologicalSpace.InMislinGenus.symm`, `TopologicalSpace.InMislinGenus.trans`,
  `TopologicalSpace.IsHZeroSpace`, `TauCeti.PointedHomotopyEquiv.isHZeroSpace_iff`.
- `HomotopyPullback.basepoint`, `HomotopyPullback.liftOfHomotopic`,
  `HomotopyPullback.liftOfHomotopicRel`,
  `ContinuousMap.HomotopicRel.retraction_of_pointedHomotopyEquiv`,
  `ContinuousMap.HomotopicRel.section_of_pointedHomotopyEquiv`.
- `TopologicalSpace.isRationalSpace_real`, `TopologicalSpace.isPLocalSpace_real`,
  `ContinuousMap.isLocalizationAt_id_real`, `ContinuousMap.isRationalization_id_real`,
  `TopologicalSpace.isHZeroSpace_real`, `TopologicalSpace.inMislinGenus_real`,
  `TopologicalSpace.not_isRationalSpace_circle`, `TopologicalSpace.not_isPLocalSpace_two_circle`.
-/

public section

open Function Set Topology Topology.Homotopy unitInterval
open scoped ContinuousMap

universe u v w

/-! ### 1. `p`-Local and Rational Groups -/

namespace Group

/-- A group `G` is `p`-local if for every prime `q ≠ p`, `g ↦ g ^ q` is bijective on `G`. -/
def IsPLocalGroup (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ q : ℕ, Nat.Prime q → q ≠ p → Bijective (fun g : G ↦ g ^ q)

/-- Definitional unfolding of `Group.IsPLocalGroup`. -/
theorem isPLocalGroup_def (p : ℕ) (G : Type*) [Group G] :
    IsPLocalGroup p G = ∀ q : ℕ, Nat.Prime q → q ≠ p → Bijective (fun g : G ↦ g ^ q) := by rfl

/-- Characterization of `Group.IsPLocalGroup` via bijectivity of `q`-th powers for primes `q ≠ p`.
-/
@[grind =] theorem isPLocalGroup_iff (p : ℕ) (G : Type*) [Group G] :
    IsPLocalGroup p G ↔ ∀ q : ℕ, Nat.Prime q → q ≠ p → Bijective (fun g : G ↦ g ^ q) := by rfl

/-- A group `G` is rational (uniquely divisible) if for every `n > 0`, `g ↦ g ^ n` is bijective. -/
def IsRationalGroup (G : Type*) [Group G] : Prop :=
  ∀ n : ℕ, 0 < n → Bijective (fun g : G ↦ g ^ n)

/-- Definitional unfolding of `Group.IsRationalGroup`. -/
theorem isRationalGroup_def (G : Type*) [Group G] :
    IsRationalGroup G = ∀ n : ℕ, 0 < n → Bijective (fun g : G ↦ g ^ n) := by rfl

/-- Characterization of `Group.IsRationalGroup` via bijectivity of positive power maps. -/
@[grind =] theorem isRationalGroup_iff (G : Type*) [Group G] :
    IsRationalGroup G ↔ ∀ n : ℕ, 0 < n → Bijective (fun g : G ↦ g ^ n) := by rfl

section LocalGroups
variable {G H : Type*} [Group G] [Group H]
/-- Every rational group is `p`-local for every `p : ℕ`. -/
theorem IsRationalGroup.isPLocalGroup {p : ℕ} (h : IsRationalGroup G) : IsPLocalGroup p G :=
  fun _ hq _ ↦ h _ hq.pos

/-- Every subsingleton group is rational. -/
theorem isRationalGroup_of_subsingleton [Subsingleton G] : IsRationalGroup G :=
  fun _ _ ↦ ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨y, Subsingleton.elim _ _⟩⟩

/-- Every subsingleton group is `p`-local for every `p : ℕ`. -/
theorem isPLocalGroup_of_subsingleton (p : ℕ) [Subsingleton G] : IsPLocalGroup p G :=
  isRationalGroup_of_subsingleton.isPLocalGroup

private theorem bijective_pow_iff_of_mulEquiv (e : G ≃* H) (n : ℕ) :
    Bijective (fun g : G ↦ g ^ n) ↔ Bijective (fun h : H ↦ h ^ n) := by
  have hcomm : (fun h : H ↦ h ^ n) ∘ e = e ∘ (fun g : G ↦ g ^ n) := funext fun _ ↦ by simp
  refine ⟨fun hg ↦ ?_, fun hh ↦ ?_⟩
  · have hright : (fun h : H ↦ h ^ n) = ((fun h : H ↦ h ^ n) ∘ e) ∘ e.symm :=
      funext fun _ ↦ by simp
    rw [hright, hcomm]; exact (e.bijective.comp hg).comp e.symm.bijective
  · have hleft : (fun g : G ↦ g ^ n) = e.symm ∘ (e ∘ (fun g : G ↦ g ^ n)) :=
      funext fun _ ↦ by simp
    rw [hleft, ← hcomm]; exact e.symm.bijective.comp (hh.comp e.bijective)

/-- `Group.IsPLocalGroup` is invariant under group isomorphisms. -/
theorem isPLocalGroup_congr {p : ℕ} (e : G ≃* H) : IsPLocalGroup p G ↔ IsPLocalGroup p H := by
  rw [isPLocalGroup_iff, isPLocalGroup_iff]
  exact forall_congr' fun q ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    bijective_pow_iff_of_mulEquiv e q

/-- `Group.IsRationalGroup` is invariant under group isomorphisms. -/
theorem isRationalGroup_congr (e : G ≃* H) : IsRationalGroup G ↔ IsRationalGroup H := by
  rw [isRationalGroup_iff, isRationalGroup_iff]
  exact forall_congr' fun n ↦ imp_congr_right fun _ ↦ bijective_pow_iff_of_mulEquiv e n

end LocalGroups
end Group

/-! ### 2. `p`-Local and Rational Topological Spaces -/

namespace TopologicalSpace

/-- A pointed topological space `(X, x₀)` is `p`-local if `π₁(X, x₀)` and every positive homotopy
group `π_{n + 1}(X, x₀)` is a `p`-local group. -/
def IsPLocalSpace (p : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) : Prop :=
  Group.IsPLocalGroup p (FundamentalGroup X x₀) ∧
    ∀ n : ℕ, Group.IsPLocalGroup p (π_ (n + 1) X x₀)

/-- A pointed topological space `(X, x₀)` is rational if `π₁(X, x₀)` and every positive homotopy
group `π_{n + 1}(X, x₀)` is a rational group. -/
def IsRationalSpace (X : Type*) [TopologicalSpace X] (x₀ : X) : Prop :=
  Group.IsRationalGroup (FundamentalGroup X x₀) ∧
    ∀ n : ℕ, Group.IsRationalGroup (π_ (n + 1) X x₀)

section LocalSpaces
variable {X : Type*} [TopologicalSpace X]
/-- Definitional unfolding of `TopologicalSpace.IsPLocalSpace`. -/
theorem isPLocalSpace_def (p : ℕ) (x₀ : X) :
    IsPLocalSpace p X x₀ =
      (Group.IsPLocalGroup p (FundamentalGroup X x₀) ∧
        ∀ n : ℕ, Group.IsPLocalGroup p (π_ (n + 1) X x₀)) := by rfl

/-- Componentwise characterization of `TopologicalSpace.IsPLocalSpace`. -/
@[grind =] theorem isPLocalSpace_iff (p : ℕ) {x₀ : X} :
    IsPLocalSpace p X x₀ ↔
      Group.IsPLocalGroup p (FundamentalGroup X x₀) ∧
        ∀ n : ℕ, Group.IsPLocalGroup p (π_ (n + 1) X x₀) := by rfl

/-- Definitional unfolding of `TopologicalSpace.IsRationalSpace`. -/
theorem isRationalSpace_def (x₀ : X) :
    IsRationalSpace X x₀ =
      (Group.IsRationalGroup (FundamentalGroup X x₀) ∧
        ∀ n : ℕ, Group.IsRationalGroup (π_ (n + 1) X x₀)) := by rfl

/-- Componentwise characterization of `TopologicalSpace.IsRationalSpace`. -/
@[grind =] theorem isRationalSpace_iff {x₀ : X} :
    IsRationalSpace X x₀ ↔
      Group.IsRationalGroup (FundamentalGroup X x₀) ∧
        ∀ n : ℕ, Group.IsRationalGroup (π_ (n + 1) X x₀) := by rfl

/-- Every rational topological space is `p`-local for every `p : ℕ`. -/
theorem IsRationalSpace.isPLocalSpace {p : ℕ} {x₀ : X} (h : IsRationalSpace X x₀) :
    IsPLocalSpace p X x₀ :=
  ⟨h.1.isPLocalGroup, fun n ↦ (h.2 n).isPLocalGroup⟩

/-- Every contractible space is rational at every basepoint. -/
theorem isRationalSpace_of_contractibleSpace [ContractibleSpace X] (x₀ : X) :
    IsRationalSpace X x₀ := by
  have : Subsingleton (FundamentalGroup X x₀) :=
    (HomotopyGroup.pi1MulEquivFundamentalGroup (X := X) (x := x₀)).surjective.subsingleton
  exact ⟨Group.isRationalGroup_of_subsingleton, fun _ ↦ Group.isRationalGroup_of_subsingleton⟩

/-- Every contractible space is `p`-local at every basepoint for every `p : ℕ`. -/
theorem isPLocalSpace_of_contractibleSpace (p : ℕ) [ContractibleSpace X] (x₀ : X) :
    IsPLocalSpace p X x₀ :=
  (isRationalSpace_of_contractibleSpace x₀).isPLocalSpace

end LocalSpaces
end TopologicalSpace

section SpaceInvariance
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
/-- Weak homotopy equivalences preserve and reflect `TopologicalSpace.IsPLocalSpace`. -/
theorem ContinuousMap.IsWeakHomotopyEquivalence.isPLocalSpace_iff {p : ℕ} {f : C(X, Y)}
    (hf : f.IsWeakHomotopyEquivalence) (x₀ : X) :
    TopologicalSpace.IsPLocalSpace p X x₀ ↔ TopologicalSpace.IsPLocalSpace p Y (f x₀) := by
  have hbij1 : Bijective (FundamentalGroup.map f x₀) := by
    simpa using hf.mapOfEq_bijective (x := x₀) (y := f x₀) rfl
  rw [TopologicalSpace.isPLocalSpace_iff, TopologicalSpace.isPLocalSpace_iff]
  exact and_congr (Group.isPLocalGroup_congr (MulEquiv.ofBijective _ hbij1))
    (forall_congr' fun n ↦ Group.isPLocalGroup_congr
      (MulEquiv.ofBijective (HomotopyGroup.mapHom f rfl) (hf.map_bijective (Fin (n + 1)) x₀)))

/-- Weak homotopy equivalences preserve and reflect `TopologicalSpace.IsRationalSpace`. -/
theorem ContinuousMap.IsWeakHomotopyEquivalence.isRationalSpace_iff {f : C(X, Y)}
    (hf : f.IsWeakHomotopyEquivalence) (x₀ : X) :
    TopologicalSpace.IsRationalSpace X x₀ ↔ TopologicalSpace.IsRationalSpace Y (f x₀) := by
  have hbij1 : Bijective (FundamentalGroup.map f x₀) := by
    simpa using hf.mapOfEq_bijective (x := x₀) (y := f x₀) rfl
  rw [TopologicalSpace.isRationalSpace_iff, TopologicalSpace.isRationalSpace_iff]
  exact and_congr (Group.isRationalGroup_congr (MulEquiv.ofBijective _ hbij1))
    (forall_congr' fun n ↦ Group.isRationalGroup_congr
      (MulEquiv.ofBijective (HomotopyGroup.mapHom f rfl) (hf.map_bijective (Fin (n + 1)) x₀)))

/-- Basepoint change along a path preserves and reflects `TopologicalSpace.IsPLocalSpace`. -/
theorem Joined.isPLocalSpace_iff {p : ℕ} {x₀ x₁ : X} (h : Joined x₀ x₁) :
    TopologicalSpace.IsPLocalSpace p X x₀ ↔ TopologicalSpace.IsPLocalSpace p X x₁ := by
  obtain ⟨γ⟩ := h
  rw [TopologicalSpace.isPLocalSpace_iff, TopologicalSpace.isPLocalSpace_iff]
  exact and_congr (Group.isPLocalGroup_congr (FundamentalGroup.fundamentalGroupMulEquivOfPath γ))
    (forall_congr' fun _ ↦ Group.isPLocalGroup_congr (TauCeti.homotopyGroupMulEquivOfPath γ))

/-- Basepoint change along a path preserves and reflects `TopologicalSpace.IsRationalSpace`. -/
theorem Joined.isRationalSpace_iff {x₀ x₁ : X} (h : Joined x₀ x₁) :
    TopologicalSpace.IsRationalSpace X x₀ ↔ TopologicalSpace.IsRationalSpace X x₁ := by
  obtain ⟨γ⟩ := h
  rw [TopologicalSpace.isRationalSpace_iff, TopologicalSpace.isRationalSpace_iff]
  exact and_congr (Group.isRationalGroup_congr (FundamentalGroup.fundamentalGroupMulEquivOfPath γ))
    (forall_congr' fun _ ↦ Group.isRationalGroup_congr (TauCeti.homotopyGroupMulEquivOfPath γ))

/-- Underlying free homotopy equivalence `X ≃ₕ Y` of a pointed homotopy equivalence. -/
def TauCeti.PointedHomotopyEquiv.toHomotopyEquiv {x₀ : X} {y₀ : Y}
    (e : TauCeti.PointedHomotopyEquiv X x₀ Y y₀) : X ≃ₕ Y where
  toFun := e.toFun
  invFun := e.invFun
  left_inv := e.left_inv.map fun H ↦ H.toHomotopy
  right_inv := e.right_inv.map fun H ↦ H.toHomotopy

/-- Forward map of `TauCeti.PointedHomotopyEquiv.toHomotopyEquiv`. -/
@[simp, grind =] theorem TauCeti.PointedHomotopyEquiv.toHomotopyEquiv_toFun {x₀ : X} {y₀ : Y}
    (e : TauCeti.PointedHomotopyEquiv X x₀ Y y₀) : e.toHomotopyEquiv.toFun = e.toFun := by rfl

/-- Inverse map of `TauCeti.PointedHomotopyEquiv.toHomotopyEquiv`. -/
@[simp, grind =] theorem TauCeti.PointedHomotopyEquiv.toHomotopyEquiv_invFun {x₀ : X} {y₀ : Y}
    (e : TauCeti.PointedHomotopyEquiv X x₀ Y y₀) : e.toHomotopyEquiv.invFun = e.invFun := by rfl

/-- Pointed homotopy equivalences preserve and reflect `TopologicalSpace.IsPLocalSpace`. -/
theorem TauCeti.PointedHomotopyEquiv.isPLocalSpace_iff {p : ℕ} {x₀ : X} {y₀ : Y}
    (e : TauCeti.PointedHomotopyEquiv X x₀ Y y₀) :
    TopologicalSpace.IsPLocalSpace p X x₀ ↔ TopologicalSpace.IsPLocalSpace p Y y₀ := by
  have h := e.toHomotopyEquiv.isWeakHomotopyEquivalence.isPLocalSpace_iff (p := p) x₀
  simpa only [toHomotopyEquiv_toFun, e.map_basepoint_toFun] using h

/-- Pointed homotopy equivalences preserve and reflect `TopologicalSpace.IsRationalSpace`. -/
theorem TauCeti.PointedHomotopyEquiv.isRationalSpace_iff {x₀ : X} {y₀ : Y}
    (e : TauCeti.PointedHomotopyEquiv X x₀ Y y₀) :
    TopologicalSpace.IsRationalSpace X x₀ ↔ TopologicalSpace.IsRationalSpace Y y₀ := by
  have h := e.toHomotopyEquiv.isWeakHomotopyEquivalence.isRationalSpace_iff x₀
  simpa only [toHomotopyEquiv_toFun, e.map_basepoint_toFun] using h

end SpaceInvariance

/-! ### 3. Universal `p`-Localization and Rationalization Maps -/

namespace ContinuousMap
section UniversalLocalization
variable {X Y X' Y' Z W : Type u}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
  [TopologicalSpace Z] [TopologicalSpace W]
/-- A based continuous map `e : C(X, Y)` with `e x₀ = y₀` is a `p`-localization of `(X, x₀)` if
`(Y, y₀)` is `p`-local and `e^* : [Y, Z]_* → [X, Z]_*` is bijective for every `p`-local `(Z, z₀)`.
-/
def IsLocalizationAt (p : ℕ) (x₀ : X) (y₀ : Y) (e : C(X, Y)) : Prop :=
  ∃ he : e x₀ = y₀,
    TopologicalSpace.IsPLocalSpace p Y y₀ ∧
    ∀ (Z : Type u) [TopologicalSpace Z] (z₀ : Z),
      TopologicalSpace.IsPLocalSpace p Z z₀ →
      Bijective (TauCeti.PointedHomotopySet.mapLeft (X := Z) (x₀ := z₀) e he)

/-- Definitional unfolding of `ContinuousMap.IsLocalizationAt`. -/
theorem isLocalizationAt_def (p : ℕ) (x₀ : X) (y₀ : Y) (e : C(X, Y)) :
    IsLocalizationAt p x₀ y₀ e =
      (∃ he : e x₀ = y₀, TopologicalSpace.IsPLocalSpace p Y y₀ ∧
        ∀ (Z : Type u) [TopologicalSpace Z] (z₀ : Z), TopologicalSpace.IsPLocalSpace p Z z₀ →
          Bijective (TauCeti.PointedHomotopySet.mapLeft (X := Z) (x₀ := z₀) e he)) := by rfl

/-- Characterization of `ContinuousMap.IsLocalizationAt` via bijectivity of `mapLeft`. -/
@[grind =] theorem isLocalizationAt_iff (p : ℕ) {x₀ : X} {y₀ : Y} {e : C(X, Y)} :
    IsLocalizationAt p x₀ y₀ e ↔
      ∃ he : e x₀ = y₀, TopologicalSpace.IsPLocalSpace p Y y₀ ∧
        ∀ (Z : Type u) [TopologicalSpace Z] (z₀ : Z), TopologicalSpace.IsPLocalSpace p Z z₀ →
          Bijective (TauCeti.PointedHomotopySet.mapLeft (X := Z) (x₀ := z₀) e he) := by rfl

/-- A based continuous map `e : C(X, Y)` with `e x₀ = y₀` is a rationalization of `(X, x₀)` if
`(Y, y₀)` is rational and `e^* : [Y, Z]_* → [X, Z]_*` is bijective for every rational `(Z, z₀)`. -/
def IsRationalization (x₀ : X) (y₀ : Y) (e : C(X, Y)) : Prop :=
  ∃ he : e x₀ = y₀,
    TopologicalSpace.IsRationalSpace Y y₀ ∧
    ∀ (Z : Type u) [TopologicalSpace Z] (z₀ : Z),
      TopologicalSpace.IsRationalSpace Z z₀ →
      Bijective (TauCeti.PointedHomotopySet.mapLeft (X := Z) (x₀ := z₀) e he)

/-- Definitional unfolding of `ContinuousMap.IsRationalization`. -/
theorem isRationalization_def (x₀ : X) (y₀ : Y) (e : C(X, Y)) :
    IsRationalization x₀ y₀ e =
      (∃ he : e x₀ = y₀, TopologicalSpace.IsRationalSpace Y y₀ ∧
        ∀ (Z : Type u) [TopologicalSpace Z] (z₀ : Z), TopologicalSpace.IsRationalSpace Z z₀ →
          Bijective (TauCeti.PointedHomotopySet.mapLeft (X := Z) (x₀ := z₀) e he)) := by rfl

/-- Characterization of `ContinuousMap.IsRationalization` via bijectivity of `mapLeft`. -/
@[grind =] theorem isRationalization_iff {x₀ : X} {y₀ : Y} {e : C(X, Y)} :
    IsRationalization x₀ y₀ e ↔
      ∃ he : e x₀ = y₀, TopologicalSpace.IsRationalSpace Y y₀ ∧
        ∀ (Z : Type u) [TopologicalSpace Z] (z₀ : Z), TopologicalSpace.IsRationalSpace Z z₀ →
          Bijective (TauCeti.PointedHomotopySet.mapLeft (X := Z) (x₀ := z₀) e he) := by rfl

private theorem exists_factor_of_bijective_mapLeft {x₀ : X} {y₀ : Y} {z₀ : Z} {e : C(X, Y)}
    (he : e x₀ = y₀)
    (hbij : Bijective (TauCeti.PointedHomotopySet.mapLeft (X := Z) (x₀ := z₀) e he))
    (f : C(X, Z)) (hf : f x₀ = z₀) :
    ∃ g : C(Y, Z), g y₀ = z₀ ∧ (g.comp e).HomotopicRel f {x₀} := by
  obtain ⟨c, hc⟩ := hbij.surjective (TauCeti.PointedHomotopySet.mk ⟨f, hf⟩)
  obtain ⟨u, rfl⟩ := TauCeti.PointedHomotopySet.mk_surjective c
  rw [TauCeti.PointedHomotopySet.mapLeft_mk, TauCeti.PointedHomotopySet.mk_eq_mk_iff] at hc
  exact ⟨u.1, u.2, hc⟩

private theorem factor_unique_of_bijective_mapLeft {x₀ : X} {y₀ : Y} {z₀ : Z} {e : C(X, Y)}
    (he : e x₀ = y₀)
    (hbij : Bijective (TauCeti.PointedHomotopySet.mapLeft (X := Z) (x₀ := z₀) e he))
    {g₁ g₂ : C(Y, Z)} (hg₁ : g₁ y₀ = z₀) (hg₂ : g₂ y₀ = z₀)
    (hcomm : (g₁.comp e).HomotopicRel (g₂.comp e) {x₀}) : g₁.HomotopicRel g₂ {y₀} := by
  have heq : TauCeti.PointedHomotopySet.mapLeft e he
      (TauCeti.PointedHomotopySet.mk ⟨g₁, hg₁⟩) =
      TauCeti.PointedHomotopySet.mapLeft e he (TauCeti.PointedHomotopySet.mk ⟨g₂, hg₂⟩) := by
    rw [TauCeti.PointedHomotopySet.mapLeft_mk, TauCeti.PointedHomotopySet.mapLeft_mk,
      TauCeti.PointedHomotopySet.mk_eq_mk_iff]; exact hcomm
  exact TauCeti.PointedHomotopySet.mk_eq_mk_iff.1 (hbij.injective heq)

private theorem induced_comp_homotopicRel {x₀ : X} {x₀' : X'}
    {eX : C(X, Y)} {eX' : C(X', Y')} {eZ : C(Z, W)} {f : C(X, X')} {g : C(X', Z)}
    (hf : f x₀ = x₀') {fp : C(Y, Y')} {gp : C(Y', W)}
    (hcomm_f : (fp.comp eX).HomotopicRel (eX'.comp f) {x₀})
    (hcomm_g : (gp.comp eX').HomotopicRel (eZ.comp g) {x₀'}) :
    ((gp.comp fp).comp eX).HomotopicRel (eZ.comp (g.comp f)) {x₀} :=
  (hcomm_f.comp_continuousMap gp).trans
    ((hcomm_g.precomp f).mono fun _ hx ↦ by rw [mem_singleton_iff.mp hx]; exact hf)

private noncomputable def pointedHomotopyEquivOfBijectiveMapLeft {x₀ : X} {y₁ : Y} {y₂ : Y'}
    {e₁ : C(X, Y)} {e₂ : C(X, Y')} (he₁ : e₁ x₀ = y₁) (he₂ : e₂ x₀ = y₂)
    (hbij12 : Bijective (TauCeti.PointedHomotopySet.mapLeft (X := Y') (x₀ := y₂) e₁ he₁))
    (hbij21 : Bijective (TauCeti.PointedHomotopySet.mapLeft (X := Y) (x₀ := y₁) e₂ he₂))
    (hbij11 : Bijective (TauCeti.PointedHomotopySet.mapLeft (X := Y) (x₀ := y₁) e₁ he₁))
    (hbij22 : Bijective (TauCeti.PointedHomotopySet.mapLeft (X := Y') (x₀ := y₂) e₂ he₂)) :
    TauCeti.PointedHomotopyEquiv Y y₁ Y' y₂ :=
  let hf := exists_factor_of_bijective_mapLeft he₁ hbij12 e₂ he₂
  let hg := exists_factor_of_bijective_mapLeft he₂ hbij21 e₁ he₁
  { toFun := hf.choose
    map_basepoint_toFun := hf.choose_spec.1
    invFun := hg.choose
    map_basepoint_invFun := hg.choose_spec.1
    left_inv := factor_unique_of_bijective_mapLeft he₁ hbij11
      (by simp [hf.choose_spec.1, hg.choose_spec.1]) rfl
      ((hf.choose_spec.2.comp_continuousMap hg.choose).trans hg.choose_spec.2)
    right_inv := factor_unique_of_bijective_mapLeft he₂ hbij22
      (by simp [hf.choose_spec.1, hg.choose_spec.1]) rfl
      ((hg.choose_spec.2.comp_continuousMap hf.choose).trans hf.choose_spec.2) }

private theorem pointedHomotopyEquivOfBijectiveMapLeft_comm {x₀ : X} {y₁ : Y} {y₂ : Y'}
    {e₁ : C(X, Y)} {e₂ : C(X, Y')} (he₁ : e₁ x₀ = y₁) (he₂ : e₂ x₀ = y₂)
    (hbij12 : Bijective (TauCeti.PointedHomotopySet.mapLeft (X := Y') (x₀ := y₂) e₁ he₁))
    (hbij21 : Bijective (TauCeti.PointedHomotopySet.mapLeft (X := Y) (x₀ := y₁) e₂ he₂))
    (hbij11 : Bijective (TauCeti.PointedHomotopySet.mapLeft (X := Y) (x₀ := y₁) e₁ he₁))
    (hbij22 : Bijective (TauCeti.PointedHomotopySet.mapLeft (X := Y') (x₀ := y₂) e₂ he₂)) :
    ((pointedHomotopyEquivOfBijectiveMapLeft he₁ he₂ hbij12 hbij21 hbij11 hbij22).toFun.comp
      e₁).HomotopicRel e₂ {x₀} :=
  (exists_factor_of_bijective_mapLeft he₁ hbij12 e₂ he₂).choose_spec.2

private theorem mapLeft_bijective_comp_equiv_right {x₀' : X'} {x₀ : X} {y₀ : Y} {z₀ : Z}
    {e : C(X, Y)} (he : e x₀ = y₀) (φ : TauCeti.PointedHomotopyEquiv X' x₀' X x₀)
    (hbij : Bijective (TauCeti.PointedHomotopySet.mapLeft (X := Z) (x₀ := z₀) e he)) :
    Bijective (TauCeti.PointedHomotopySet.mapLeft (X := Z) (x₀ := z₀) (e.comp φ.toFun)
      (by rw [ContinuousMap.comp_apply, φ.map_basepoint_toFun, he])) := by
  have hfun : TauCeti.PointedHomotopySet.mapLeft (X := Z) (x₀ := z₀) (e.comp φ.toFun)
      (by rw [ContinuousMap.comp_apply, φ.map_basepoint_toFun, he]) =
      (φ.pointedHomotopySetCongrLeft Z z₀) ∘
        TauCeti.PointedHomotopySet.mapLeft (X := Z) (x₀ := z₀) e he :=
    funext fun _ ↦ by simp [TauCeti.PointedHomotopySet.mapLeft_comp]
  rw [hfun]; exact (φ.pointedHomotopySetCongrLeft Z z₀).bijective.comp hbij

private theorem mapLeft_bijective_comp_equiv_left {x₀ : X} {y₀ : Y} {y₀' : Y'} {z₀ : Z}
    {e : C(X, Y)} (he : e x₀ = y₀) (ψ : TauCeti.PointedHomotopyEquiv Y y₀ Y' y₀')
    (hbij : Bijective (TauCeti.PointedHomotopySet.mapLeft (X := Z) (x₀ := z₀) e he)) :
    Bijective (TauCeti.PointedHomotopySet.mapLeft (X := Z) (x₀ := z₀) (ψ.toFun.comp e)
      (by rw [ContinuousMap.comp_apply, he, ψ.map_basepoint_toFun])) := by
  have hfun : TauCeti.PointedHomotopySet.mapLeft (X := Z) (x₀ := z₀) (ψ.toFun.comp e)
      (by rw [ContinuousMap.comp_apply, he, ψ.map_basepoint_toFun]) =
      TauCeti.PointedHomotopySet.mapLeft (X := Z) (x₀ := z₀) e he ∘
        (ψ.pointedHomotopySetCongrLeft Z z₀) :=
    funext fun _ ↦ by simp [TauCeti.PointedHomotopySet.mapLeft_comp]
  rw [hfun]; exact hbij.comp (ψ.pointedHomotopySetCongrLeft Z z₀).bijective

namespace IsLocalizationAt

/-- A `p`-localization preserves the basepoint. -/
theorem map_basepoint {p : ℕ} {x₀ : X} {y₀ : Y} {e : C(X, Y)}
    (he : IsLocalizationAt p x₀ y₀ e) : e x₀ = y₀ := he.1

/-- The target of a `p`-localization is a `p`-local space. -/
theorem isPLocalSpace_target {p : ℕ} {x₀ : X} {y₀ : Y} {e : C(X, Y)}
    (he : IsLocalizationAt p x₀ y₀ e) : TopologicalSpace.IsPLocalSpace p Y y₀ := he.2.1

/-- Precomposition along a `p`-localization is bijective into every `p`-local target space. -/
theorem mapLeft_bijective {p : ℕ} {x₀ : X} {y₀ : Y} {e : C(X, Y)}
    (he : IsLocalizationAt p x₀ y₀ e) (z₀ : Z) (hZ : TopologicalSpace.IsPLocalSpace p Z z₀) :
    Bijective (TauCeti.PointedHomotopySet.mapLeft (X := Z) (x₀ := z₀) e he.map_basepoint) :=
  he.2.2 Z z₀ hZ

/-- **Universal extension property of `p`-localization:** every based map into a `p`-local space
factors through `e` up to pointed homotopy. -/
theorem exists_factor {p : ℕ} {x₀ : X} {y₀ : Y} {z₀ : Z} {e : C(X, Y)}
    (he : IsLocalizationAt p x₀ y₀ e) (hZ : TopologicalSpace.IsPLocalSpace p Z z₀)
    (f : C(X, Z)) (hf : f x₀ = z₀) :
    ∃ g : C(Y, Z), g y₀ = z₀ ∧ (g.comp e).HomotopicRel f {x₀} :=
  exists_factor_of_bijective_mapLeft he.map_basepoint (he.mapLeft_bijective z₀ hZ) f hf

/-- **Universal uniqueness of `p`-localization factorizations:** based maps out of a
`p`-localization agreeing after precomposing with `e` up to pointed homotopy are pointed
homotopic. -/
theorem factor_unique {p : ℕ} {x₀ : X} {y₀ : Y} {z₀ : Z} {e : C(X, Y)}
    (he : IsLocalizationAt p x₀ y₀ e) (hZ : TopologicalSpace.IsPLocalSpace p Z z₀)
    {g₁ g₂ : C(Y, Z)} (hg₁ : g₁ y₀ = z₀) (hg₂ : g₂ y₀ = z₀)
    (hcomm : (g₁.comp e).HomotopicRel (g₂.comp e) {x₀}) : g₁.HomotopicRel g₂ {y₀} :=
  factor_unique_of_bijective_mapLeft he.map_basepoint (he.mapLeft_bijective z₀ hZ) hg₁ hg₂ hcomm

/-- **Uniqueness of `p`-localization up to pointed homotopy equivalence:** any two `p`-localizations
of `(X, x₀)` are pointed homotopy equivalent. -/
noncomputable def pointedHomotopyEquiv {p : ℕ} {x₀ : X} {y₁ : Y} {y₂ : Y'}
    {e₁ : C(X, Y)} {e₂ : C(X, Y')}
    (h₁ : IsLocalizationAt p x₀ y₁ e₁) (h₂ : IsLocalizationAt p x₀ y₂ e₂) :
    TauCeti.PointedHomotopyEquiv Y y₁ Y' y₂ :=
  pointedHomotopyEquivOfBijectiveMapLeft h₁.map_basepoint h₂.map_basepoint
    (h₁.mapLeft_bijective y₂ h₂.isPLocalSpace_target)
    (h₂.mapLeft_bijective y₁ h₁.isPLocalSpace_target)
    (h₁.mapLeft_bijective y₁ h₁.isPLocalSpace_target)
    (h₂.mapLeft_bijective y₂ h₂.isPLocalSpace_target)

/-- The canonical comparison equivalence between two `p`-localizations commutes with the
localization maps up to pointed homotopy. -/
theorem pointedHomotopyEquiv_comm {p : ℕ} {x₀ : X} {y₁ : Y} {y₂ : Y'}
    {e₁ : C(X, Y)} {e₂ : C(X, Y')}
    (h₁ : IsLocalizationAt p x₀ y₁ e₁) (h₂ : IsLocalizationAt p x₀ y₂ e₂) :
    ((h₁.pointedHomotopyEquiv h₂).toFun.comp e₁).HomotopicRel e₂ {x₀} :=
  pointedHomotopyEquivOfBijectiveMapLeft_comm h₁.map_basepoint h₂.map_basepoint
    (h₁.mapLeft_bijective y₂ h₂.isPLocalSpace_target)
    (h₂.mapLeft_bijective y₁ h₁.isPLocalSpace_target)
    (h₁.mapLeft_bijective y₁ h₁.isPLocalSpace_target)
    (h₂.mapLeft_bijective y₂ h₂.isPLocalSpace_target)

/-- **Functoriality of `p`-localization (existence):** any based map induces a based map between
`p`-localizations commuting with the localization maps up to pointed homotopy. -/
theorem exists_inducedMap {p : ℕ} {x₀ : X} {y₀ : Y} {x₀' : X'} {y₀' : Y'}
    {e : C(X, Y)} {e' : C(X', Y')}
    (he : IsLocalizationAt p x₀ y₀ e) (he' : IsLocalizationAt p x₀' y₀' e')
    (f : C(X, X')) (hf : f x₀ = x₀') :
    ∃ fp : C(Y, Y'), fp y₀ = y₀' ∧ (fp.comp e).HomotopicRel (e'.comp f) {x₀} :=
  he.exists_factor he'.isPLocalSpace_target (e'.comp f)
    (by rw [ContinuousMap.comp_apply, hf, he'.map_basepoint])

/-- **Functoriality of `p`-localization (uniqueness):** the induced map `f_(p)` is unique up to
pointed homotopy relative to `{y₀}`. -/
theorem inducedMap_unique {p : ℕ} {x₀ : X} {y₀ : Y} {x₀' : X'} {y₀' : Y'}
    {e : C(X, Y)} {e' : C(X', Y')}
    (he : IsLocalizationAt p x₀ y₀ e) (he' : IsLocalizationAt p x₀' y₀' e')
    {f : C(X, X')} {fp₁ fp₂ : C(Y, Y')} (hfp₁ : fp₁ y₀ = y₀') (hfp₂ : fp₂ y₀ = y₀')
    (h₁ : (fp₁.comp e).HomotopicRel (e'.comp f) {x₀})
    (h₂ : (fp₂.comp e).HomotopicRel (e'.comp f) {x₀}) : fp₁.HomotopicRel fp₂ {y₀} :=
  he.factor_unique he'.isPLocalSpace_target hfp₁ hfp₂ (h₁.trans h₂.symm)

/-- **Functoriality of `p`-localization (identity):** any map induced by `ContinuousMap.id X` is
pointed homotopic to `ContinuousMap.id Y`. -/
theorem inducedMap_id {p : ℕ} {x₀ : X} {y₀ : Y} {e : C(X, Y)}
    (he : IsLocalizationAt p x₀ y₀ e) {fp : C(Y, Y)} (hfp : fp y₀ = y₀)
    (hcomm : (fp.comp e).HomotopicRel (e.comp (ContinuousMap.id X)) {x₀}) :
    fp.HomotopicRel (ContinuousMap.id Y) {y₀} :=
  he.inducedMap_unique he hfp rfl hcomm (.refl _)

/-- **Functoriality of `p`-localization (composition):** the composite of induced maps on
`p`-localizations is pointed homotopic to any induced map of the composite. -/
theorem inducedMap_comp {p : ℕ} {x₀ : X} {y₀ : Y} {x₀' : X'} {y₀' : Y'} {z₀ : Z} {w₀ : W}
    {eX : C(X, Y)} {eX' : C(X', Y')} {eZ : C(Z, W)}
    (heX : IsLocalizationAt p x₀ y₀ eX) (heZ : IsLocalizationAt p z₀ w₀ eZ)
    {f : C(X, X')} {g : C(X', Z)} (hf : f x₀ = x₀')
    {fp : C(Y, Y')} {gp : C(Y', W)} {gfp : C(Y, W)}
    (hfp : fp y₀ = y₀') (hgp : gp y₀' = w₀) (hgfp : gfp y₀ = w₀)
    (hcomm_f : (fp.comp eX).HomotopicRel (eX'.comp f) {x₀})
    (hcomm_g : (gp.comp eX').HomotopicRel (eZ.comp g) {x₀'})
    (hcomm_gf : (gfp.comp eX).HomotopicRel (eZ.comp (g.comp f)) {x₀}) :
    (gp.comp fp).HomotopicRel gfp {y₀} :=
  heX.inducedMap_unique heZ (by simp [hfp, hgp]) hgfp
    (induced_comp_homotopicRel hf hcomm_f hcomm_g) hcomm_gf

/-- Precomposing a `p`-localization with a pointed homotopy equivalence yields a
`p`-localization. -/
theorem comp_pointedHomotopyEquiv {p : ℕ} {x₀' : X'} {x₀ : X} {y₀ : Y} {e : C(X, Y)}
    (he : IsLocalizationAt p x₀ y₀ e) (φ : TauCeti.PointedHomotopyEquiv X' x₀' X x₀) :
    IsLocalizationAt p x₀' y₀ (e.comp φ.toFun) :=
  ⟨by rw [ContinuousMap.comp_apply, φ.map_basepoint_toFun, he.map_basepoint],
    he.isPLocalSpace_target,
    fun _ _ z₀ hZ ↦
      mapLeft_bijective_comp_equiv_right he.map_basepoint φ (he.mapLeft_bijective z₀ hZ)⟩

/-- Postcomposing a `p`-localization with a pointed homotopy equivalence yields a
`p`-localization. -/
theorem pointedHomotopyEquiv_comp {p : ℕ} {x₀ : X} {y₀ : Y} {y₀' : Y'} {e : C(X, Y)}
    (he : IsLocalizationAt p x₀ y₀ e) (ψ : TauCeti.PointedHomotopyEquiv Y y₀ Y' y₀') :
    IsLocalizationAt p x₀ y₀' (ψ.toFun.comp e) :=
  ⟨by rw [ContinuousMap.comp_apply, he.map_basepoint, ψ.map_basepoint_toFun],
    ψ.isPLocalSpace_iff.1 he.isPLocalSpace_target,
    fun _ _ z₀ hZ ↦
      mapLeft_bijective_comp_equiv_left he.map_basepoint ψ (he.mapLeft_bijective z₀ hZ)⟩

end IsLocalizationAt

namespace IsRationalization

/-- A rationalization preserves the basepoint. -/
theorem map_basepoint {x₀ : X} {y₀ : Y} {e : C(X, Y)} (he : IsRationalization x₀ y₀ e) :
    e x₀ = y₀ := he.1

/-- The target of a rationalization is a rational space. -/
theorem isRationalSpace_target {x₀ : X} {y₀ : Y} {e : C(X, Y)} (he : IsRationalization x₀ y₀ e) :
    TopologicalSpace.IsRationalSpace Y y₀ := he.2.1

/-- Precomposition along a rationalization is bijective into every rational target space. -/
theorem mapLeft_bijective {x₀ : X} {y₀ : Y} {e : C(X, Y)} (he : IsRationalization x₀ y₀ e)
    (z₀ : Z) (hZ : TopologicalSpace.IsRationalSpace Z z₀) :
    Bijective (TauCeti.PointedHomotopySet.mapLeft (X := Z) (x₀ := z₀) e he.map_basepoint) :=
  he.2.2 Z z₀ hZ

/-- **Universal extension property of rationalization:** every based map into a rational space
factors through `e` up to pointed homotopy. -/
theorem exists_factor {x₀ : X} {y₀ : Y} {z₀ : Z} {e : C(X, Y)}
    (he : IsRationalization x₀ y₀ e) (hZ : TopologicalSpace.IsRationalSpace Z z₀)
    (f : C(X, Z)) (hf : f x₀ = z₀) :
    ∃ g : C(Y, Z), g y₀ = z₀ ∧ (g.comp e).HomotopicRel f {x₀} :=
  exists_factor_of_bijective_mapLeft he.map_basepoint (he.mapLeft_bijective z₀ hZ) f hf

/-- **Universal uniqueness of rationalization factorizations:** based maps out of a
rationalization agreeing after precomposing with `e` up to pointed homotopy are pointed
homotopic. -/
theorem factor_unique {x₀ : X} {y₀ : Y} {z₀ : Z} {e : C(X, Y)}
    (he : IsRationalization x₀ y₀ e) (hZ : TopologicalSpace.IsRationalSpace Z z₀)
    {g₁ g₂ : C(Y, Z)} (hg₁ : g₁ y₀ = z₀) (hg₂ : g₂ y₀ = z₀)
    (hcomm : (g₁.comp e).HomotopicRel (g₂.comp e) {x₀}) : g₁.HomotopicRel g₂ {y₀} :=
  factor_unique_of_bijective_mapLeft he.map_basepoint (he.mapLeft_bijective z₀ hZ) hg₁ hg₂ hcomm

/-- **Uniqueness of rationalization up to pointed homotopy equivalence:** any two rationalizations
of `(X, x₀)` are pointed homotopy equivalent. -/
noncomputable def pointedHomotopyEquiv {x₀ : X} {y₁ : Y} {y₂ : Y'}
    {e₁ : C(X, Y)} {e₂ : C(X, Y')}
    (h₁ : IsRationalization x₀ y₁ e₁) (h₂ : IsRationalization x₀ y₂ e₂) :
    TauCeti.PointedHomotopyEquiv Y y₁ Y' y₂ :=
  pointedHomotopyEquivOfBijectiveMapLeft h₁.map_basepoint h₂.map_basepoint
    (h₁.mapLeft_bijective y₂ h₂.isRationalSpace_target)
    (h₂.mapLeft_bijective y₁ h₁.isRationalSpace_target)
    (h₁.mapLeft_bijective y₁ h₁.isRationalSpace_target)
    (h₂.mapLeft_bijective y₂ h₂.isRationalSpace_target)

/-- The canonical comparison equivalence between two rationalizations commutes with the
rationalization maps up to pointed homotopy. -/
theorem pointedHomotopyEquiv_comm {x₀ : X} {y₁ : Y} {y₂ : Y'}
    {e₁ : C(X, Y)} {e₂ : C(X, Y')}
    (h₁ : IsRationalization x₀ y₁ e₁) (h₂ : IsRationalization x₀ y₂ e₂) :
    ((h₁.pointedHomotopyEquiv h₂).toFun.comp e₁).HomotopicRel e₂ {x₀} :=
  pointedHomotopyEquivOfBijectiveMapLeft_comm h₁.map_basepoint h₂.map_basepoint
    (h₁.mapLeft_bijective y₂ h₂.isRationalSpace_target)
    (h₂.mapLeft_bijective y₁ h₁.isRationalSpace_target)
    (h₁.mapLeft_bijective y₁ h₁.isRationalSpace_target)
    (h₂.mapLeft_bijective y₂ h₂.isRationalSpace_target)

/-- **Functoriality of rationalization (existence):** any based map induces a based map between
rationalizations commuting with the rationalization maps up to pointed homotopy. -/
theorem exists_inducedMap {x₀ : X} {y₀ : Y} {x₀' : X'} {y₀' : Y'}
    {e : C(X, Y)} {e' : C(X', Y')}
    (he : IsRationalization x₀ y₀ e) (he' : IsRationalization x₀' y₀' e')
    (f : C(X, X')) (hf : f x₀ = x₀') :
    ∃ f0 : C(Y, Y'), f0 y₀ = y₀' ∧ (f0.comp e).HomotopicRel (e'.comp f) {x₀} :=
  he.exists_factor he'.isRationalSpace_target (e'.comp f)
    (by rw [ContinuousMap.comp_apply, hf, he'.map_basepoint])

/-- **Functoriality of rationalization (uniqueness):** the induced map `f_(0)` is unique up to
pointed homotopy relative to `{y₀}`. -/
theorem inducedMap_unique {x₀ : X} {y₀ : Y} {x₀' : X'} {y₀' : Y'}
    {e : C(X, Y)} {e' : C(X', Y')}
    (he : IsRationalization x₀ y₀ e) (he' : IsRationalization x₀' y₀' e')
    {f : C(X, X')} {f0₁ f0₂ : C(Y, Y')} (hf0₁ : f0₁ y₀ = y₀') (hf0₂ : f0₂ y₀ = y₀')
    (h₁ : (f0₁.comp e).HomotopicRel (e'.comp f) {x₀})
    (h₂ : (f0₂.comp e).HomotopicRel (e'.comp f) {x₀}) : f0₁.HomotopicRel f0₂ {y₀} :=
  he.factor_unique he'.isRationalSpace_target hf0₁ hf0₂ (h₁.trans h₂.symm)

/-- **Functoriality of rationalization (identity):** any map induced by `ContinuousMap.id X` is
pointed homotopic to `ContinuousMap.id Y`. -/
theorem inducedMap_id {x₀ : X} {y₀ : Y} {e : C(X, Y)}
    (he : IsRationalization x₀ y₀ e) {f0 : C(Y, Y)} (hf0 : f0 y₀ = y₀)
    (hcomm : (f0.comp e).HomotopicRel (e.comp (ContinuousMap.id X)) {x₀}) :
    f0.HomotopicRel (ContinuousMap.id Y) {y₀} :=
  he.inducedMap_unique he hf0 rfl hcomm (.refl _)

/-- **Functoriality of rationalization (composition):** the composite of induced maps on
rationalizations is pointed homotopic to any induced map of the composite. -/
theorem inducedMap_comp {x₀ : X} {y₀ : Y} {x₀' : X'} {y₀' : Y'} {z₀ : Z} {w₀ : W}
    {eX : C(X, Y)} {eX' : C(X', Y')} {eZ : C(Z, W)}
    (heX : IsRationalization x₀ y₀ eX) (heZ : IsRationalization z₀ w₀ eZ)
    {f : C(X, X')} {g : C(X', Z)} (hf : f x₀ = x₀')
    {f0 : C(Y, Y')} {g0 : C(Y', W)} {gf0 : C(Y, W)}
    (hf0 : f0 y₀ = y₀') (hg0 : g0 y₀' = w₀) (hgf0 : gf0 y₀ = w₀)
    (hcomm_f : (f0.comp eX).HomotopicRel (eX'.comp f) {x₀})
    (hcomm_g : (g0.comp eX').HomotopicRel (eZ.comp g) {x₀'})
    (hcomm_gf : (gf0.comp eX).HomotopicRel (eZ.comp (g.comp f)) {x₀}) :
    (g0.comp f0).HomotopicRel gf0 {y₀} :=
  heX.inducedMap_unique heZ (by simp [hf0, hg0]) hgf0
    (induced_comp_homotopicRel hf hcomm_f hcomm_g) hcomm_gf

/-- Precomposing a rationalization with a pointed homotopy equivalence yields a rationalization. -/
theorem comp_pointedHomotopyEquiv {x₀' : X'} {x₀ : X} {y₀ : Y} {e : C(X, Y)}
    (he : IsRationalization x₀ y₀ e) (φ : TauCeti.PointedHomotopyEquiv X' x₀' X x₀) :
    IsRationalization x₀' y₀ (e.comp φ.toFun) :=
  ⟨by rw [ContinuousMap.comp_apply, φ.map_basepoint_toFun, he.map_basepoint],
    he.isRationalSpace_target,
    fun _ _ z₀ hZ ↦
      mapLeft_bijective_comp_equiv_right he.map_basepoint φ (he.mapLeft_bijective z₀ hZ)⟩

/-- Postcomposing a rationalization with a pointed homotopy equivalence yields a rationalization. -/
theorem pointedHomotopyEquiv_comp {x₀ : X} {y₀ : Y} {y₀' : Y'} {e : C(X, Y)}
    (he : IsRationalization x₀ y₀ e) (ψ : TauCeti.PointedHomotopyEquiv Y y₀ Y' y₀') :
    IsRationalization x₀ y₀' (ψ.toFun.comp e) :=
  ⟨by rw [ContinuousMap.comp_apply, he.map_basepoint, ψ.map_basepoint_toFun],
    ψ.isRationalSpace_iff.1 he.isRationalSpace_target,
    fun _ _ z₀ hZ ↦
      mapLeft_bijective_comp_equiv_left he.map_basepoint ψ (he.mapLeft_bijective z₀ hZ)⟩

end IsRationalization
end UniversalLocalization
end ContinuousMap

namespace TopologicalSpace

/-- The identity map on a `p`-local space `(X, x₀)` is a `p`-localization of `(X, x₀)`. -/
theorem IsPLocalSpace.isLocalizationAt_id {p : ℕ} {X : Type u} [TopologicalSpace X] {x₀ : X}
    (hX : IsPLocalSpace p X x₀) : ContinuousMap.IsLocalizationAt p x₀ x₀ (ContinuousMap.id X) := by
  refine ⟨rfl, hX, fun Z _ z₀ _ ↦ ?_⟩
  have hfun : TauCeti.PointedHomotopySet.mapLeft (W := X) (w₀ := x₀) (X := Z) (x₀ := z₀)
      (ContinuousMap.id X) rfl = id := funext fun c ↦ TauCeti.PointedHomotopySet.mapLeft_id c
  rw [hfun]; exact bijective_id

/-- The identity map on a rational space `(X, x₀)` is a rationalization of `(X, x₀)`. -/
theorem IsRationalSpace.isRationalization_id {X : Type u} [TopologicalSpace X] {x₀ : X}
    (hX : IsRationalSpace X x₀) : ContinuousMap.IsRationalization x₀ x₀ (ContinuousMap.id X) := by
  refine ⟨rfl, hX, fun Z _ z₀ _ ↦ ?_⟩
  have hfun : TauCeti.PointedHomotopySet.mapLeft (W := X) (w₀ := x₀) (X := Z) (x₀ := z₀)
      (ContinuousMap.id X) rfl = id := funext fun c ↦ TauCeti.PointedHomotopySet.mapLeft_id c
  rw [hfun]; exact bijective_id

/-! ### 4. Mislin Genus and $H_0$-Spaces -/

/-- A pointed topological space `(X, x₀)` is an **$H_0$-space** if it admits a rationalization
`e : (X, x₀) → (X₀, x')` whose target `X₀` carries an `HSpace` structure. -/
def IsHZeroSpace (X : Type u) [TopologicalSpace X] (x₀ : X) : Prop :=
  ∃ (X₀ : Type u) (_ : TopologicalSpace X₀) (x' : X₀) (e : C(X, X₀)),
    ContinuousMap.IsRationalization x₀ x' e ∧ Nonempty (HSpace X₀)

/-- Definitional unfolding of `TopologicalSpace.IsHZeroSpace`. -/
theorem isHZeroSpace_def (X : Type u) [TopologicalSpace X] (x₀ : X) :
    IsHZeroSpace X x₀ =
      ∃ (X₀ : Type u) (_ : TopologicalSpace X₀) (x' : X₀) (e : C(X, X₀)),
        ContinuousMap.IsRationalization x₀ x' e ∧ Nonempty (HSpace X₀) := by rfl

section MislinAndHZero
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
/-- Characterization of `TopologicalSpace.IsHZeroSpace`. -/
@[grind =] theorem isHZeroSpace_iff {x₀ : X} :
    IsHZeroSpace X x₀ ↔
      ∃ (X₀ : Type u) (_ : TopologicalSpace X₀) (x' : X₀) (e : C(X, X₀)),
        ContinuousMap.IsRationalization x₀ x' e ∧ Nonempty (HSpace X₀) := by rfl

/-- Two pointed spaces `(X, x₀)` and `(Y, y₀)` lie in the same **Mislin genus** if for every prime
`p`, both admit `p`-localizations whose targets are pointed homotopy equivalent. -/
def InMislinGenus (x₀ : X) (y₀ : Y) : Prop :=
  ∀ p : ℕ, Nat.Prime p →
    ∃ (Xp Yp : Type u) (_ : TopologicalSpace Xp) (_ : TopologicalSpace Yp)
      (xp : Xp) (yp : Yp) (ex : C(X, Xp)) (ey : C(Y, Yp)),
      ContinuousMap.IsLocalizationAt p x₀ xp ex ∧ ContinuousMap.IsLocalizationAt p y₀ yp ey ∧
      Nonempty (TauCeti.PointedHomotopyEquiv Xp xp Yp yp)

/-- Definitional unfolding of `TopologicalSpace.InMislinGenus`. -/
theorem inMislinGenus_def (x₀ : X) (y₀ : Y) :
    InMislinGenus x₀ y₀ =
      ∀ p : ℕ, Nat.Prime p →
        ∃ (Xp Yp : Type u) (_ : TopologicalSpace Xp) (_ : TopologicalSpace Yp)
          (xp : Xp) (yp : Yp) (ex : C(X, Xp)) (ey : C(Y, Yp)),
          ContinuousMap.IsLocalizationAt p x₀ xp ex ∧ ContinuousMap.IsLocalizationAt p y₀ yp ey ∧
          Nonempty (TauCeti.PointedHomotopyEquiv Xp xp Yp yp) := by rfl

/-- Characterization of `TopologicalSpace.InMislinGenus` via primewise `p`-localizations. -/
@[grind =] theorem inMislinGenus_iff {x₀ : X} {y₀ : Y} :
    InMislinGenus x₀ y₀ ↔
      ∀ p : ℕ, Nat.Prime p →
        ∃ (Xp Yp : Type u) (_ : TopologicalSpace Xp) (_ : TopologicalSpace Yp)
          (xp : Xp) (yp : Yp) (ex : C(X, Xp)) (ey : C(Y, Yp)),
          ContinuousMap.IsLocalizationAt p x₀ xp ex ∧ ContinuousMap.IsLocalizationAt p y₀ yp ey ∧
          Nonempty (TauCeti.PointedHomotopyEquiv Xp xp Yp yp) := by rfl

/-- Reflexivity of `InMislinGenus` on spaces admitting a `p`-localization at every prime `p`. -/
theorem InMislinGenus.refl {x₀ : X}
    (hloc : ∀ p : ℕ, Nat.Prime p →
      ∃ (Xp : Type u) (_ : TopologicalSpace Xp) (xp : Xp) (ex : C(X, Xp)),
        ContinuousMap.IsLocalizationAt p x₀ xp ex) : InMislinGenus x₀ x₀ := by
  intro p hp; obtain ⟨Xp, _, xp, ex, hex⟩ := hloc p hp
  exact ⟨Xp, Xp, inferInstance, inferInstance, xp, xp, ex, ex, hex, hex,
    ⟨TauCeti.PointedHomotopyEquiv.refl Xp xp⟩⟩

/-- Symmetry of `InMislinGenus`. -/
theorem InMislinGenus.symm {x₀ : X} {y₀ : Y} (h : InMislinGenus x₀ y₀) : InMislinGenus y₀ x₀ := by
  intro p hp; obtain ⟨Xp, Yp, _, _, xp, yp, ex, ey, hex, hey, ⟨e⟩⟩ := h p hp
  exact ⟨Yp, Xp, inferInstance, inferInstance, yp, xp, ey, ex, hey, hex, ⟨e.symm⟩⟩

/-- Transitivity of `InMislinGenus`, using uniqueness of `p`-localizations up to pointed homotopy
equivalence. -/
theorem InMislinGenus.trans {x₀ : X} {y₀ : Y} {z₀ : Z}
    (hxy : InMislinGenus x₀ y₀) (hyz : InMislinGenus y₀ z₀) : InMislinGenus x₀ z₀ := by
  intro p hp
  obtain ⟨Xp, Yp₁, _, _, xp, yp₁, ex, ey₁, hex, hey₁, ⟨e₁⟩⟩ := hxy p hp
  obtain ⟨Yp₂, Zp, _, _, yp₂, zp, ey₂, ez, hey₂, hez, ⟨e₂⟩⟩ := hyz p hp
  exact ⟨Xp, Zp, inferInstance, inferInstance, xp, zp, ex, ez, hex, hez,
    ⟨(e₁.trans (hey₁.pointedHomotopyEquiv hey₂)).trans e₂⟩⟩

/-- Pointed homotopy equivalent spaces lie in the same Mislin genus whenever the source admits
`p`-localizations at all primes. -/
theorem InMislinGenus.of_pointedHomotopyEquiv {x₀ : X} {y₀ : Y}
    (φ : TauCeti.PointedHomotopyEquiv X x₀ Y y₀)
    (hloc : ∀ p : ℕ, Nat.Prime p →
      ∃ (Xp : Type u) (_ : TopologicalSpace Xp) (xp : Xp) (ex : C(X, Xp)),
        ContinuousMap.IsLocalizationAt p x₀ xp ex) : InMislinGenus x₀ y₀ := by
  intro p hp; obtain ⟨Xp, _, xp, ex, hex⟩ := hloc p hp
  exact ⟨Xp, Xp, inferInstance, inferInstance, xp, xp, ex, ex.comp φ.symm.toFun, hex,
    hex.comp_pointedHomotopyEquiv φ.symm, ⟨TauCeti.PointedHomotopyEquiv.refl Xp xp⟩⟩

end MislinAndHZero
end TopologicalSpace

/-- `TopologicalSpace.IsHZeroSpace` is invariant under pointed homotopy equivalences. -/
theorem TauCeti.PointedHomotopyEquiv.isHZeroSpace_iff {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (φ : TauCeti.PointedHomotopyEquiv X x₀ Y y₀) :
    TopologicalSpace.IsHZeroSpace X x₀ ↔ TopologicalSpace.IsHZeroSpace Y y₀ := by
  constructor
  · rintro ⟨X₀, _, x', e, he, hH⟩
    exact ⟨X₀, inferInstance, x', e.comp φ.symm.toFun, he.comp_pointedHomotopyEquiv φ.symm, hH⟩
  · rintro ⟨Y₀, _, y', e, he, hH⟩
    exact ⟨Y₀, inferInstance, y', e.comp φ.toFun, he.comp_pointedHomotopyEquiv φ, hH⟩

/-! ### 5. Homotopy-Pullback Patching and Retraction/Section Detection -/

namespace HomotopyPullback
section Patching
variable {W : Type*} {A : Type u} {B : Type v} {C : Type w}
  [TopologicalSpace W] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
/-- Canonical basepoint `(a₀, b₀, const c₀)` of `HomotopyPullback f g` when `f a₀ = c₀` and
`g b₀ = c₀`. -/
def basepoint {f : C(A, C)} {g : C(B, C)} {a₀ : A} {b₀ : B} {c₀ : C}
    (hf : f a₀ = c₀) (hg : g b₀ = c₀) : HomotopyPullback f g :=
  ⟨(a₀, b₀, ContinuousMap.const I c₀), hf.symm, hg.symm⟩

/-- Definitional unfolding of `HomotopyPullback.basepoint`. -/
theorem basepoint_def {f : C(A, C)} {g : C(B, C)} {a₀ : A} {b₀ : B} {c₀ : C}
    (hf : f a₀ = c₀) (hg : g b₀ = c₀) :
    basepoint hf hg = ⟨(a₀, b₀, ContinuousMap.const I c₀), hf.symm, hg.symm⟩ := by rfl

/-- First projection of `HomotopyPullback.basepoint`. -/
@[grind =] theorem fst_basepoint {f : C(A, C)} {g : C(B, C)} {a₀ : A} {b₀ : B} {c₀ : C}
    (hf : f a₀ = c₀) (hg : g b₀ = c₀) : fst f g (basepoint hf hg) = a₀ := by rfl

/-- Second projection of `HomotopyPullback.basepoint`. -/
@[grind =] theorem snd_basepoint {f : C(A, C)} {g : C(B, C)} {a₀ : A} {b₀ : B} {c₀ : C}
    (hf : f a₀ = c₀) (hg : g b₀ = c₀) : snd f g (basepoint hf hg) = b₀ := by rfl

/-- Path component of `HomotopyPullback.basepoint`. -/
@[grind =] theorem path_basepoint {f : C(A, C)} {g : C(B, C)} {a₀ : A} {b₀ : B} {c₀ : C}
    (hf : f a₀ = c₀) (hg : g b₀ = c₀) :
    path f g (basepoint hf hg) = ContinuousMap.const I c₀ := by rfl

/-- **Map patching into a homotopy pullback (free version):** given `u : C(W, A)`, `v : C(W, B)`,
and `f ∘ u ≃ g ∘ v`, there exists `w : C(W, HomotopyPullback f g)` projecting to `u` and `v`. -/
theorem liftOfHomotopic {f : C(A, C)} {g : C(B, C)} (u : C(W, A)) (v : C(W, B))
    (h : (f.comp u).Homotopic (g.comp v)) :
    ∃ w : C(W, HomotopyPullback f g), (fst f g).comp w = u ∧ (snd f g).comp w = v := by
  obtain ⟨H⟩ := h; exact ⟨lift u v H, fst_comp_lift u v H, snd_comp_lift u v H⟩

/-- **Pointed map patching into a homotopy pullback:** given based maps `u : (W, w₀) → (A, a₀)`
and `v : (W, w₀) → (B, b₀)` with `(f ∘ u) ≃_* (g ∘ v)` relative to `{w₀}`, there exists a based map
`w : (W, w₀) → (HomotopyPullback f g, basepoint hf hg)` strictly projecting to `u` and `v`. -/
theorem liftOfHomotopicRel {f : C(A, C)} {g : C(B, C)}
    {w₀ : W} {a₀ : A} {b₀ : B} {c₀ : C} (hf : f a₀ = c₀) (hg : g b₀ = c₀)
    (u : C(W, A)) (hu : u w₀ = a₀) (v : C(W, B)) (hv : v w₀ = b₀)
    (h : (f.comp u).HomotopicRel (g.comp v) {w₀}) :
    ∃ w : C(W, HomotopyPullback f g),
      w w₀ = basepoint hf hg ∧ (fst f g).comp w = u ∧ (snd f g).comp w = v := by
  obtain ⟨H⟩ := h
  refine ⟨lift u v H.toHomotopy, ?_, fst_comp_lift u v H.toHomotopy,
    snd_comp_lift u v H.toHomotopy⟩
  refine ext hu hv (ContinuousMap.ext fun t ↦ ?_)
  change H (t, w₀) = c₀
  rw [H.eq_fst t (mem_singleton w₀), ContinuousMap.comp_apply, hu, hf]

end Patching
end HomotopyPullback

section RetractionSectionPatching
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
/-- **Pointed retraction promotion from a self-homotopy equivalence:** if `h ∘ q` is pointed
homotopic to a pointed self-homotopy equivalence `e` of `(X, x₀)`, then `e.invFun ∘ h` is a pointed
homotopy retraction of `q`. -/
theorem ContinuousMap.HomotopicRel.retraction_of_pointedHomotopyEquiv
    {x₀ : X} {q : C(X, Y)} {h : C(Y, X)} (e : TauCeti.PointedHomotopyEquiv X x₀ X x₀)
    (hhq : (h.comp q).HomotopicRel e.toFun {x₀}) :
    ((e.invFun.comp h).comp q).HomotopicRel (ContinuousMap.id X) {x₀} :=
  (hhq.comp_continuousMap e.invFun).trans e.left_inv

/-- Existence form of pointed retraction promotion from a self-homotopy equivalence. -/
theorem ContinuousMap.HomotopicRel.exists_retraction_of_pointedHomotopyEquiv
    {x₀ : X} {y₀ : Y} {q : C(X, Y)} {h : C(Y, X)} (hh : h y₀ = x₀)
    (e : TauCeti.PointedHomotopyEquiv X x₀ X x₀) (hhq : (h.comp q).HomotopicRel e.toFun {x₀}) :
    ∃ r : C(Y, X), r y₀ = x₀ ∧ (r.comp q).HomotopicRel (ContinuousMap.id X) {x₀} :=
  ⟨e.invFun.comp h, by rw [ContinuousMap.comp_apply, hh, e.map_basepoint_invFun],
    hhq.retraction_of_pointedHomotopyEquiv e⟩

/-- **Pointed section promotion from a self-homotopy equivalence:** if `p ∘ s` is pointed homotopic
to a pointed self-homotopy equivalence `e` of `(X, x₀)`, then `s ∘ e.invFun` is a pointed homotopy
section of `p`. -/
theorem ContinuousMap.HomotopicRel.section_of_pointedHomotopyEquiv
    {x₀ : X} {p : C(Y, X)} {s : C(X, Y)} (e : TauCeti.PointedHomotopyEquiv X x₀ X x₀)
    (hps : (p.comp s).HomotopicRel e.toFun {x₀}) :
    (p.comp (s.comp e.invFun)).HomotopicRel (ContinuousMap.id X) {x₀} :=
  ((hps.precomp e.invFun).mono fun _ hx ↦ by
    rw [mem_singleton_iff.mp hx]; exact e.map_basepoint_invFun).trans e.right_inv

/-- Existence form of pointed section promotion from a self-homotopy equivalence. -/
theorem ContinuousMap.HomotopicRel.exists_section_of_pointedHomotopyEquiv
    {x₀ : X} {y₀ : Y} {p : C(Y, X)} {s : C(X, Y)} (hs : s x₀ = y₀)
    (e : TauCeti.PointedHomotopyEquiv X x₀ X x₀) (hps : (p.comp s).HomotopicRel e.toFun {x₀}) :
    ∃ s' : C(X, Y), s' x₀ = y₀ ∧ (p.comp s').HomotopicRel (ContinuousMap.id X) {x₀} :=
  ⟨s.comp e.invFun, by rw [ContinuousMap.comp_apply, e.map_basepoint_invFun, hs],
    hps.section_of_pointedHomotopyEquiv e⟩

end RetractionSectionPatching

/-! ### 6. `[Nontrivial]` Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- `[Nontrivial]` positive witness: `ℝ` at `0` is a rational space. -/
theorem TopologicalSpace.isRationalSpace_real : TopologicalSpace.IsRationalSpace ℝ 0 :=
  TopologicalSpace.isRationalSpace_of_contractibleSpace (0 : ℝ)

/-- `[Nontrivial]` positive witness: `ℝ` at `0` is `p`-local for every `p : ℕ`. -/
theorem TopologicalSpace.isPLocalSpace_real (p : ℕ) : TopologicalSpace.IsPLocalSpace p ℝ 0 :=
  TopologicalSpace.isRationalSpace_real.isPLocalSpace

/-- `[Nontrivial]` positive witness: `ContinuousMap.id ℝ` is a `p`-localization of `(ℝ, 0)`. -/
theorem ContinuousMap.isLocalizationAt_id_real (p : ℕ) :
    ContinuousMap.IsLocalizationAt p (0 : ℝ) (0 : ℝ) (ContinuousMap.id ℝ) :=
  (TopologicalSpace.isPLocalSpace_real p).isLocalizationAt_id

/-- `[Nontrivial]` positive witness: `ContinuousMap.id ℝ` is a rationalization of `(ℝ, 0)`. -/
theorem ContinuousMap.isRationalization_id_real :
    ContinuousMap.IsRationalization (0 : ℝ) (0 : ℝ) (ContinuousMap.id ℝ) :=
  TopologicalSpace.isRationalSpace_real.isRationalization_id

/-- `[Nontrivial]` positive witness: `(ℝ, 0)` is an $H_0$-space. -/
theorem TopologicalSpace.isHZeroSpace_real : TopologicalSpace.IsHZeroSpace ℝ 0 :=
  ⟨ℝ, inferInstance, 0, ContinuousMap.id ℝ, ContinuousMap.isRationalization_id_real,
    ⟨IsTopologicalAddGroup.hSpace ℝ⟩⟩

/-- `[Nontrivial]` positive witness: `(ℝ, 0)` lies in its own Mislin genus. -/
theorem TopologicalSpace.inMislinGenus_real :
    TopologicalSpace.InMislinGenus (X := ℝ) (Y := ℝ) 0 0 :=
  TopologicalSpace.InMislinGenus.refl fun p _ ↦
    ⟨ℝ, inferInstance, 0, ContinuousMap.id ℝ, ContinuousMap.isLocalizationAt_id_real p⟩

private theorem not_surjective_pow_multiplicative_int {n : ℕ} (hn : 2 ≤ n) :
    ¬ Surjective (fun g : Multiplicative ℤ ↦ g ^ n) := by
  intro hsurj
  obtain ⟨g, hg⟩ := hsurj (Multiplicative.ofAdd (1 : ℤ))
  have h1 : (n : ℤ) * Multiplicative.toAdd g = 1 := by
    simpa [toAdd_pow, nsmul_eq_mul] using congrArg Multiplicative.toAdd hg
  have h2 : ((n : ℤ)).natAbs ∣ (1 : ℤ).natAbs :=
    ⟨(Multiplicative.toAdd g).natAbs, by rw [← Int.natAbs_mul, h1]⟩
  rw [Int.natAbs_natCast, Int.natAbs_one, Nat.dvd_one] at h2
  omega

/-- `[Nontrivial]` separation witness: `Circle` at `1` is not a rational space, since
`π₁(Circle, 1) ≃* Multiplicative ℤ` does not admit square roots. -/
theorem TopologicalSpace.not_isRationalSpace_circle :
    ¬ TopologicalSpace.IsRationalSpace Circle 1 := by
  intro hrat
  have hZ : Group.IsRationalGroup (Multiplicative ℤ) :=
    (Group.isRationalGroup_congr (Circle.fundamentalGroupMulEquiv (1 : Circle))).1 hrat.1
  exact not_surjective_pow_multiplicative_int (n := 2) le_rfl (hZ 2 (by omega)).surjective

/-- `[Nontrivial]` separation witness: `Circle` at `1` is not `2`-local, since
`π₁(Circle, 1) ≃* Multiplicative ℤ` does not admit cube roots (`3 ≠ 2` is prime). -/
theorem TopologicalSpace.not_isPLocalSpace_two_circle :
    ¬ TopologicalSpace.IsPLocalSpace 2 Circle 1 := by
  intro hloc
  have hZ : Group.IsPLocalGroup 2 (Multiplicative ℤ) :=
    (Group.isPLocalGroup_congr (Circle.fundamentalGroupMulEquiv (1 : Circle))).1 hloc.1
  exact not_surjective_pow_multiplicative_int (n := 3) (by omega)
    (hZ 3 Nat.prime_three (by decide)).surjective

end Witnesses
