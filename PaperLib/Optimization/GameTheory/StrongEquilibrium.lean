module

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.ConcaveGame
public import PaperLib.Optimization.GameTheory.SymmetricGame
public import PaperLib.Optimization.Multiobjective.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-!
# Strong Equilibria, Price of Anarchy, Constrained ESS, and Goodman's Criterion

This module extends `PaperLib.Optimization.GameTheory` with coalitional equilibrium
refinements, efficiency ratios, constrained evolutionary stability, and Goodman's second-order
diagonal strict concavity criterion:

- **Coalition, $k$-strong, and strong equilibria**: `PaperLib.GameTheory.coalitionProfile`,
  `PaperLib.GameTheory.IsCoalitionStrongEquilibriumOn`,
  `PaperLib.GameTheory.IsKStrongEquilibriumOn`, and `PaperLib.GameTheory.IsStrongEquilibriumOn`
  on general coupled or product strategy sets `F`, together with equivalence with
  `IsNashEquilibriumOn` for singleton coalitions on product sets and Pareto efficiency
  (`Multiobjective.IsEfficient`) for grand-coalition deviations.
- **Social welfare, Price of Anarchy, and Price of Stability**: `PaperLib.GameTheory.socialWelfare`,
  `PaperLib.GameTheory.optimalSocialWelfare`, `PaperLib.GameTheory.priceOfAnarchy`, and
  `PaperLib.GameTheory.priceOfStability`, establishing $100\%$ efficiency criteria and the ordering
  $\mathrm{PoA} \le \mathrm{CSPoA} \le \mathrm{PoS}$.
- **Constrained Evolutionary Stable Strategies (ESS)**: `PaperLib.GameTheory.IsConstrainedESS` for
  symmetric multi-player continuous-action games (`2 ≤ m`) with coupled or product feasibility
  constraints, proving convexity sufficiency and Nash equilibrium compatibility under continuity.
- **Goodman's second-derivative diagonal strict concavity theorem**:
  `PaperLib.GameTheory.goodmanQuadraticForm`, `PaperLib.GameTheory.goodmanQuadraticForm_neg`, and
  `PaperLib.GameTheory.isDiagonallyStrictlyConcaveOn_of_goodman` for smooth concave games with
  convex cross-player dependence and concave weighted welfare.

## Main declarations

- `PaperLib.GameTheory.coalitionProfile`, `PaperLib.GameTheory.IsCoalitionStrongEquilibriumOn`,
  `PaperLib.GameTheory.IsKStrongEquilibriumOn`, `PaperLib.GameTheory.IsStrongEquilibriumOn`,
  `PaperLib.GameTheory.isStrongEquilibriumOn_iff_forall_isKStrongEquilibriumOn`,
  `PaperLib.GameTheory.isOneStrongEquilibriumOn_pi_iff_isNashEquilibriumOn`,
  `PaperLib.GameTheory.IsStrongEquilibriumOn.isEfficient`: coalitional and strong equilibria and
  Pareto efficiency.
- `PaperLib.GameTheory.socialWelfare`, `PaperLib.GameTheory.optimalSocialWelfare`,
  `PaperLib.GameTheory.priceOfAnarchy`, `PaperLib.GameTheory.priceOfStability`,
  `PaperLib.GameTheory.priceOfAnarchy_eq_one_of_forall_eq`,
  `PaperLib.GameTheory.priceOfStability_eq_one_of_exists_max_eq`: efficiency metrics for
  decentralized equilibria.
- `PaperLib.GameTheory.IsConstrainedESS`, `PaperLib.GameTheory.isConstrainedESS_of_forall_Ioo_one`,
  `PaperLib.GameTheory.isConstrainedESS_pi_of_forall_Ioo_one`,
  `PaperLib.GameTheory.IsConstrainedESS.payoff_le_of_continuousOn`,
  `PaperLib.GameTheory.IsConstrainedESS.isNashEquilibriumOn_pi`: constrained evolutionary stable
  strategies and Nash compatibility.
- `PaperLib.GameTheory.goodmanQuadraticForm`, `PaperLib.GameTheory.goodmanQuadraticForm_neg`,
  `PaperLib.GameTheory.isDiagonallyStrictlyConcaveOn_of_goodman`: Goodman's negative-definiteness
  and diagonal strict concavity theorem.
-/

public section

open scoped BigOperators

namespace PaperLib

open GameTheory Multiobjective

namespace GameTheory

section StrongEquilibrium

variable {ι : Type*} {X : ι → Type*} {β : Type*}

/-- Coalition profile `coalitionProfile x K y` replacing coordinates `i ∈ K` of `x` with `y i`
while keeping coordinates `i ∉ K` fixed at `x i`. -/
@[expose] def coalitionProfile [DecidableEq ι] (x : ∀ i, X i) (K : Finset ι) (y : ∀ i, X i) :
    ∀ i, X i :=
  fun i ↦ if i ∈ K then y i else x i

/-- Definitional equality for `PaperLib.GameTheory.coalitionProfile`. -/
theorem coalitionProfile_def [DecidableEq ι] (x : ∀ i, X i) (K : Finset ι) (y : ∀ i, X i) :
    coalitionProfile x K y = fun i ↦ if i ∈ K then y i else x i :=
  rfl

/-- Coordinatewise evaluation of `PaperLib.GameTheory.coalitionProfile`. -/
@[simp, grind =]
theorem coalitionProfile_apply [DecidableEq ι] (x : ∀ i, X i) (K : Finset ι) (y : ∀ i, X i)
    (i : ι) :
    coalitionProfile x K y i = if i ∈ K then y i else x i :=
  rfl

/-- Empty-coalition profile update leaves `x` unchanged. -/
@[simp]
theorem coalitionProfile_empty [DecidableEq ι] (x y : ∀ i, X i) :
    coalitionProfile x ∅ y = x := by
  ext i
  simp only [coalitionProfile_apply, Finset.notMem_empty, ↓reduceIte]

/-- Singleton-coalition profile update coincides with `Function.update`. -/
@[simp]
theorem coalitionProfile_singleton [DecidableEq ι] (x : ∀ i, X i) (i₀ : ι) (y : ∀ i, X i) :
    coalitionProfile x {i₀} y = Function.update x i₀ (y i₀) := by
  ext i
  rcases eq_or_ne i i₀ with rfl | hii₀
  · simp only [coalitionProfile_apply, Finset.mem_singleton_self, ↓reduceIte,
      Function.update_self]
  · simp only [coalitionProfile_apply, Finset.mem_singleton, hii₀, ↓reduceIte,
      Function.update_of_ne hii₀]

/-- Full-coalition profile update over `[Fintype ι]` coincides with `y`. -/
@[simp]
theorem coalitionProfile_univ [Fintype ι] [DecidableEq ι] (x y : ∀ i, X i) :
    coalitionProfile x Finset.univ y = y := by
  ext i
  simp only [coalitionProfile_apply, Finset.mem_univ, ↓reduceIte]

/-- Profile `x` is resilient against deviations by coalition `K` on feasible set `F` if `x ∈ F`
and no feasible coalition deviation `coalitionProfile x K y ∈ F` makes every member of `K` at least
as well off and at least one member strictly better off. -/
@[expose] def IsCoalitionStrongEquilibriumOn [DecidableEq ι] [Preorder β] (F : Set (∀ i, X i))
    (u : ι → (∀ j, X j) → β) (K : Finset ι) (x : ∀ i, X i) : Prop :=
  x ∈ F ∧ ∀ y : ∀ i, X i, coalitionProfile x K y ∈ F →
    ¬ ((∀ i ∈ K, u i x ≤ u i (coalitionProfile x K y)) ∧
        ∃ i₀ ∈ K, u i₀ x < u i₀ (coalitionProfile x K y))

/-- Definitional equality for `PaperLib.GameTheory.IsCoalitionStrongEquilibriumOn`. -/
theorem isCoalitionStrongEquilibriumOn_def [DecidableEq ι] [Preorder β] (F : Set (∀ i, X i))
    (u : ι → (∀ j, X j) → β) (K : Finset ι) (x : ∀ i, X i) :
    IsCoalitionStrongEquilibriumOn F u K x =
      (x ∈ F ∧ ∀ y : ∀ i, X i, coalitionProfile x K y ∈ F →
        ¬ ((∀ i ∈ K, u i x ≤ u i (coalitionProfile x K y)) ∧
            ∃ i₀ ∈ K, u i₀ x < u i₀ (coalitionProfile x K y))) :=
  rfl

/-- Logical characterization of `PaperLib.GameTheory.IsCoalitionStrongEquilibriumOn`. -/
@[grind =]
theorem isCoalitionStrongEquilibriumOn_iff [DecidableEq ι] [Preorder β] {F : Set (∀ i, X i)}
    {u : ι → (∀ j, X j) → β} {K : Finset ι} {x : ∀ i, X i} :
    IsCoalitionStrongEquilibriumOn F u K x ↔
      x ∈ F ∧ ∀ y : ∀ i, X i, coalitionProfile x K y ∈ F →
        ¬ ((∀ i ∈ K, u i x ≤ u i (coalitionProfile x K y)) ∧
            ∃ i₀ ∈ K, u i₀ x < u i₀ (coalitionProfile x K y)) :=
  Iff.rfl

/-- Profile `x` is a constrained $k$-strong equilibrium on `F` if it is resilient against every
coalition `K` of cardinality `k`. -/
@[expose] def IsKStrongEquilibriumOn [DecidableEq ι] [Preorder β] (F : Set (∀ i, X i))
    (u : ι → (∀ j, X j) → β) (k : ℕ) (x : ∀ i, X i) : Prop :=
  x ∈ F ∧ ∀ K : Finset ι, K.card = k → IsCoalitionStrongEquilibriumOn F u K x

/-- Definitional equality for `PaperLib.GameTheory.IsKStrongEquilibriumOn`. -/
theorem isKStrongEquilibriumOn_def [DecidableEq ι] [Preorder β] (F : Set (∀ i, X i))
    (u : ι → (∀ j, X j) → β) (k : ℕ) (x : ∀ i, X i) :
    IsKStrongEquilibriumOn F u k x =
      (x ∈ F ∧ ∀ K : Finset ι, K.card = k → IsCoalitionStrongEquilibriumOn F u K x) :=
  rfl

/-- Logical characterization of `PaperLib.GameTheory.IsKStrongEquilibriumOn`. -/
@[grind =]
theorem isKStrongEquilibriumOn_iff [DecidableEq ι] [Preorder β] {F : Set (∀ i, X i)}
    {u : ι → (∀ j, X j) → β} {k : ℕ} {x : ∀ i, X i} :
    IsKStrongEquilibriumOn F u k x ↔
      x ∈ F ∧ ∀ K : Finset ι, K.card = k → IsCoalitionStrongEquilibriumOn F u K x :=
  Iff.rfl

/-- Profile `x` is a constrained strong equilibrium on `F` if it is resilient against every finite
coalition `K : Finset ι`. -/
@[expose] def IsStrongEquilibriumOn [DecidableEq ι] [Preorder β] (F : Set (∀ i, X i))
    (u : ι → (∀ j, X j) → β) (x : ∀ i, X i) : Prop :=
  x ∈ F ∧ ∀ K : Finset ι, IsCoalitionStrongEquilibriumOn F u K x

/-- Definitional equality for `PaperLib.GameTheory.IsStrongEquilibriumOn`. -/
theorem isStrongEquilibriumOn_def [DecidableEq ι] [Preorder β] (F : Set (∀ i, X i))
    (u : ι → (∀ j, X j) → β) (x : ∀ i, X i) :
    IsStrongEquilibriumOn F u x =
      (x ∈ F ∧ ∀ K : Finset ι, IsCoalitionStrongEquilibriumOn F u K x) :=
  rfl

/-- Logical characterization of `PaperLib.GameTheory.IsStrongEquilibriumOn`. -/
@[grind =]
theorem isStrongEquilibriumOn_iff [DecidableEq ι] [Preorder β] {F : Set (∀ i, X i)}
    {u : ι → (∀ j, X j) → β} {x : ∀ i, X i} :
    IsStrongEquilibriumOn F u x ↔
      x ∈ F ∧ ∀ K : Finset ι, IsCoalitionStrongEquilibriumOn F u K x :=
  Iff.rfl

/-- A profile is a constrained strong equilibrium on `F` if and only if it is a constrained
$k$-strong equilibrium on `F` for every size `k : ℕ`. -/
theorem isStrongEquilibriumOn_iff_forall_isKStrongEquilibriumOn [DecidableEq ι] [Preorder β]
    {F : Set (∀ i, X i)} {u : ι → (∀ j, X j) → β} {x : ∀ i, X i} :
    IsStrongEquilibriumOn F u x ↔ ∀ k : ℕ, IsKStrongEquilibriumOn F u k x := by
  rw [isStrongEquilibriumOn_iff]
  constructor
  · rintro ⟨hx, hstrong⟩ k
    exact ⟨hx, fun K _ ↦ hstrong K⟩
  · intro hk
    have hx : x ∈ F := (hk 0).1
    exact ⟨hx, fun K ↦ (hk K.card).2 K rfl⟩

/-- On a product feasible set `Set.pi Set.univ S` with linearly ordered utilities, constrained
$1$-strong equilibria coincide with constrained pure Nash equilibria (`IsNashEquilibriumOn`). -/
theorem isOneStrongEquilibriumOn_pi_iff_isNashEquilibriumOn [DecidableEq ι] [LinearOrder β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {x : ∀ i, X i} :
    IsKStrongEquilibriumOn (Set.pi Set.univ S) u 1 x ↔ IsNashEquilibriumOn S u x := by
  rw [isKStrongEquilibriumOn_iff, isNashEquilibriumOn_iff]
  simp only [Set.mem_pi, Set.mem_univ, forall_const]
  refine and_congr_right fun hx ↦ ⟨fun h1 i z hz ↦ ?_, fun hnash K hK ↦ ?_⟩
  · have hcoal := (h1 {i} (Finset.card_singleton i)).2 (Function.update x i z)
    rw [coalitionProfile_singleton, Function.update_self] at hcoal
    have hmem : Function.update x i z ∈ Set.pi Set.univ S := by
      intro j _
      rcases eq_or_ne j i with rfl | hji
      · simpa only [Function.update_self] using hz
      · simpa only [Function.update_of_ne hji] using hx j
    by_contra hnot
    refine hcoal hmem ⟨fun j hj ↦ ?_, i, Finset.mem_singleton_self i, lt_of_not_ge hnot⟩
    obtain rfl := Finset.mem_singleton.mp hj
    exact le_of_not_ge hnot
  · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hK
    refine ⟨fun j _ ↦ hx j, fun y hy ⟨_, j₀, hj₀, hlt⟩ ↦ ?_⟩
    obtain rfl : j₀ = i₀ := Finset.mem_singleton.mp hj₀
    rw [coalitionProfile_singleton] at hy hlt
    have hyi : y j₀ ∈ S j₀ := by
      simpa only [Function.update_self] using hy j₀ trivial
    exact not_lt_of_ge (hnash j₀ (y j₀) hyi) hlt

/-- Every constrained strong equilibrium on `Set.pi Set.univ S` is a constrained pure Nash
equilibrium. -/
theorem IsStrongEquilibriumOn.isNashEquilibriumOn [DecidableEq ι] [LinearOrder β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {x : ∀ i, X i}
    (hx : IsStrongEquilibriumOn (Set.pi Set.univ S) u x) :
    IsNashEquilibriumOn S u x :=
  isOneStrongEquilibriumOn_pi_iff_isNashEquilibriumOn.mp
    (isStrongEquilibriumOn_iff_forall_isKStrongEquilibriumOn.mp hx 1)

/-- Every constrained strong equilibrium `x` on `F` over `[Finite ι]` is Pareto efficient for
utility maximization (`Multiobjective.IsEfficient F (fun z i ↦ OrderDual.toDual (u i z)) x`). -/
theorem IsStrongEquilibriumOn.isEfficient [Finite ι] [DecidableEq ι] [Preorder β]
    {F : Set (∀ i, X i)} {u : ι → (∀ j, X j) → β} {x : ∀ i, X i}
    (hx : IsStrongEquilibriumOn F u x) :
    Multiobjective.IsEfficient F (fun z i ↦ OrderDual.toDual (u i z)) x := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [Multiobjective.isEfficient_iff_forall_lt]
  refine ⟨hx.1, fun y hy hle i hlt ↦ ?_⟩
  have hcoal := (hx.2 Finset.univ).2 y
  rw [coalitionProfile_univ] at hcoal
  exact hcoal hy ⟨fun j _ ↦ hle j, i, Finset.mem_univ i, hlt⟩

end StrongEquilibrium

section EfficiencyMeasures

variable {ι : Type*} {X : ι → Type*} {β : Type*}

/-- Aggregate social welfare $\mathrm{SW}(x) = \sum_{i \in \iota} u_i(x)$ over a finite player
set. -/
@[expose] def socialWelfare [Fintype ι] [AddCommMonoid β] (u : ι → (∀ j, X j) → β)
    (x : ∀ j, X j) : β :=
  ∑ i, u i x

/-- Evaluation lemma for `PaperLib.GameTheory.socialWelfare`. -/
@[simp, grind =]
theorem socialWelfare_apply [Fintype ι] [AddCommMonoid β] (u : ι → (∀ j, X j) → β)
    (x : ∀ j, X j) :
    socialWelfare u x = ∑ i, u i x :=
  rfl

/-- Optimal feasible social welfare $\sup_{x \in F} \sum_i u_i(x)$ over `ℝ`. -/
@[expose] noncomputable def optimalSocialWelfare [Fintype ι] (F : Set (∀ j, X j))
    (u : ι → (∀ j, X j) → ℝ) : ℝ :=
  sSup (socialWelfare u '' F)

/-- Definitional equality for `PaperLib.GameTheory.optimalSocialWelfare`. -/
theorem optimalSocialWelfare_def [Fintype ι] (F : Set (∀ j, X j)) (u : ι → (∀ j, X j) → ℝ) :
    optimalSocialWelfare F u = sSup (socialWelfare u '' F) :=
  rfl

/-- Price of Anarchy (and Constrained Strong Price of Anarchy when `EqSet` is the set of
constrained strong equilibria) for welfare maximization: ratio of worst equilibrium welfare
$\inf_{x \in \mathrm{EqSet}} \mathrm{SW}(x)$ to optimal feasible social welfare. -/
@[expose] noncomputable def priceOfAnarchy [Fintype ι] (EqSet F : Set (∀ j, X j))
    (u : ι → (∀ j, X j) → ℝ) : ℝ :=
  sInf (socialWelfare u '' EqSet) / optimalSocialWelfare F u

/-- Definitional equality for `PaperLib.GameTheory.priceOfAnarchy`. -/
theorem priceOfAnarchy_def [Fintype ι] (EqSet F : Set (∀ j, X j)) (u : ι → (∀ j, X j) → ℝ) :
    priceOfAnarchy EqSet F u = sInf (socialWelfare u '' EqSet) / optimalSocialWelfare F u :=
  rfl

/-- Price of Stability for welfare maximization: ratio of best equilibrium welfare
$\sup_{x \in \mathrm{EqSet}} \mathrm{SW}(x)$ to optimal feasible social welfare. -/
@[expose] noncomputable def priceOfStability [Fintype ι] (EqSet F : Set (∀ j, X j))
    (u : ι → (∀ j, X j) → ℝ) : ℝ :=
  sSup (socialWelfare u '' EqSet) / optimalSocialWelfare F u

/-- Definitional equality for `PaperLib.GameTheory.priceOfStability`. -/
theorem priceOfStability_def [Fintype ι] (EqSet F : Set (∀ j, X j)) (u : ι → (∀ j, X j) → ℝ) :
    priceOfStability EqSet F u = sSup (socialWelfare u '' EqSet) / optimalSocialWelfare F u :=
  rfl

/-- When `EqSet` is nonempty, `0 < optimalSocialWelfare F u`, and every `x ∈ EqSet` achieves
`socialWelfare u x = optimalSocialWelfare F u`, the Price of Anarchy equals `1`. -/
theorem priceOfAnarchy_eq_one_of_forall_eq [Fintype ι] {EqSet F : Set (∀ j, X j)}
    {u : ι → (∀ j, X j) → ℝ} (hne : EqSet.Nonempty)
    (hopt_pos : 0 < optimalSocialWelfare F u)
    (hconst : ∀ x ∈ EqSet, socialWelfare u x = optimalSocialWelfare F u) :
    priceOfAnarchy EqSet F u = 1 := by
  have himg : socialWelfare u '' EqSet = {optimalSocialWelfare F u} := by
    ext r
    simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨x, hx, hxr⟩ ↦ hxr ▸ hconst x hx,
      fun hr ↦ ⟨hne.some, hne.some_mem, (hconst hne.some hne.some_mem).trans hr.symm⟩⟩
  rw [priceOfAnarchy_def, himg, csInf_singleton, div_self hopt_pos.ne']

/-- When `sSup (socialWelfare u '' EqSet) = optimalSocialWelfare F u` and
`optimalSocialWelfare F u ≠ 0`, the Price of Stability equals `1`. -/
theorem priceOfStability_eq_one_of_sSup_eq [Fintype ι] {EqSet F : Set (∀ j, X j)}
    {u : ι → (∀ j, X j) → ℝ} (hsup : sSup (socialWelfare u '' EqSet) = optimalSocialWelfare F u)
    (hopt_ne : optimalSocialWelfare F u ≠ 0) :
    priceOfStability EqSet F u = 1 := by
  rw [priceOfStability_def, hsup, div_self hopt_ne]

/-- When `EqSet ⊆ F`, `BddAbove (socialWelfare u '' F)`, `optimalSocialWelfare F u ≠ 0`, and some
equilibrium `x ∈ EqSet` attains `optimalSocialWelfare F u`, the Price of Stability equals `1`. -/
theorem priceOfStability_eq_one_of_exists_max_eq [Fintype ι] {EqSet F : Set (∀ j, X j)}
    {u : ι → (∀ j, X j) → ℝ} (hsub : EqSet ⊆ F) (hbdd : BddAbove (socialWelfare u '' F))
    (hopt_ne : optimalSocialWelfare F u ≠ 0)
    (hex : ∃ x ∈ EqSet, socialWelfare u x = optimalSocialWelfare F u) :
    priceOfStability EqSet F u = 1 := by
  obtain ⟨x, hx, hx_eq⟩ := hex
  have hle : sSup (socialWelfare u '' EqSet) ≤ optimalSocialWelfare F u :=
    csSup_le ⟨socialWelfare u x, x, hx, rfl⟩
      (fun _ ⟨y, hy, hyr⟩ ↦ hyr ▸ le_csSup hbdd (Set.mem_image_of_mem _ (hsub hy)))
  have hge : optimalSocialWelfare F u ≤ sSup (socialWelfare u '' EqSet) :=
    hx_eq ▸ le_csSup (hbdd.mono (Set.image_mono hsub)) (Set.mem_image_of_mem _ hx)
  exact priceOfStability_eq_one_of_sSup_eq (le_antisymm hle hge) hopt_ne

/-- Ordering `priceOfAnarchy EqSet F u ≤ priceOfStability EqSet F u` on nonempty bounded equilibrium
sets with nonnegative optimal welfare. -/
theorem priceOfAnarchy_le_priceOfStability [Fintype ι] {EqSet F : Set (∀ j, X j)}
    {u : ι → (∀ j, X j) → ℝ} (hne : EqSet.Nonempty)
    (hbdd_lo : BddBelow (socialWelfare u '' EqSet))
    (hbdd_hi : BddAbove (socialWelfare u '' EqSet))
    (hopt_nn : 0 ≤ optimalSocialWelfare F u) :
    priceOfAnarchy EqSet F u ≤ priceOfStability EqSet F u :=
  div_le_div_of_nonneg_right (csInf_le_csSup (hne.image _) hbdd_lo hbdd_hi) hopt_nn

/-- Monotonicity of worst-case efficiency under equilibrium refinement (`SE ⊆ NE`):
`priceOfAnarchy NE F u ≤ priceOfAnarchy SE F u`. -/
theorem priceOfAnarchy_le_strongPriceOfAnarchy [Fintype ι] {SE NE F : Set (∀ j, X j)}
    {u : ι → (∀ j, X j) → ℝ} (hsub : SE ⊆ NE) (hne : SE.Nonempty)
    (hbdd_lo : BddBelow (socialWelfare u '' NE))
    (hopt_nn : 0 ≤ optimalSocialWelfare F u) :
    priceOfAnarchy NE F u ≤ priceOfAnarchy SE F u :=
  div_le_div_of_nonneg_right (csInf_le_csInf hbdd_lo (hne.image _) (Set.image_mono hsub)) hopt_nn

end EfficiencyMeasures

section ConstrainedESS

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A symmetric strategy `x : E` is a **constrained evolutionary stable strategy (ESS)** on
`F : Set (Fin m → E)` (`2 ≤ m`) for symmetric payoff `u : (Fin m → E) → ℝ` if `(fun _ ↦ x) ∈ F`
and for every feasible mutant strategy `y ≠ x` (`(fun _ ↦ y) ∈ F`), there exists an invasion
threshold `ε₀ > 0` such that for all `ε ∈ Set.Ioo (0 : ℝ) ε₀`, the post-entry mixture
`z = ε • y + (1 - ε) • x`, both unilateral profiles `Function.update (fun _ ↦ z) 0 y` and
`Function.update (fun _ ↦ z) 0 x` lie in `F`, and
`u (Function.update (fun _ ↦ z) 0 y) < u (Function.update (fun _ ↦ z) 0 x)`. -/
@[expose] def IsConstrainedESS {m : ℕ} (hm : 2 ≤ m) (F : Set (Fin m → E))
    (u : (Fin m → E) → ℝ) (x : E) : Prop :=
  (fun _ ↦ x) ∈ F ∧
    ∀ y : E, (fun _ ↦ y) ∈ F → y ≠ x →
      ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        (fun _ ↦ ε • y + (1 - ε) • x) ∈ F ∧
          Function.update (fun _ ↦ ε • y + (1 - ε) • x) ⟨0, by omega⟩ y ∈ F ∧
          Function.update (fun _ ↦ ε • y + (1 - ε) • x) ⟨0, by omega⟩ x ∈ F ∧
          u (Function.update (fun _ ↦ ε • y + (1 - ε) • x) ⟨0, by omega⟩ y) <
            u (Function.update (fun _ ↦ ε • y + (1 - ε) • x) ⟨0, by omega⟩ x)

/-- Definitional equality for `PaperLib.GameTheory.IsConstrainedESS`. -/
theorem isConstrainedESS_def {m : ℕ} (hm : 2 ≤ m) (F : Set (Fin m → E))
    (u : (Fin m → E) → ℝ) (x : E) :
    IsConstrainedESS hm F u x =
      ((fun _ ↦ x) ∈ F ∧
        ∀ y : E, (fun _ ↦ y) ∈ F → y ≠ x →
          ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
            (fun _ ↦ ε • y + (1 - ε) • x) ∈ F ∧
              Function.update (fun _ ↦ ε • y + (1 - ε) • x) ⟨0, by omega⟩ y ∈ F ∧
              Function.update (fun _ ↦ ε • y + (1 - ε) • x) ⟨0, by omega⟩ x ∈ F ∧
              u (Function.update (fun _ ↦ ε • y + (1 - ε) • x) ⟨0, by omega⟩ y) <
                u (Function.update (fun _ ↦ ε • y + (1 - ε) • x) ⟨0, by omega⟩ x)) :=
  rfl

/-- Logical characterization of `PaperLib.GameTheory.IsConstrainedESS`. -/
@[grind =]
theorem isConstrainedESS_iff {m : ℕ} {hm : 2 ≤ m} {F : Set (Fin m → E)}
    {u : (Fin m → E) → ℝ} {x : E} :
    IsConstrainedESS hm F u x ↔
      (fun _ ↦ x) ∈ F ∧
        ∀ y : E, (fun _ ↦ y) ∈ F → y ≠ x →
          ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
            (fun _ ↦ ε • y + (1 - ε) • x) ∈ F ∧
              Function.update (fun _ ↦ ε • y + (1 - ε) • x) ⟨0, by omega⟩ y ∈ F ∧
              Function.update (fun _ ↦ ε • y + (1 - ε) • x) ⟨0, by omega⟩ x ∈ F ∧
              u (Function.update (fun _ ↦ ε • y + (1 - ε) • x) ⟨0, by omega⟩ y) <
                u (Function.update (fun _ ↦ ε • y + (1 - ε) • x) ⟨0, by omega⟩ x) :=
  Iff.rfl

/-- Every constrained ESS `x` on `F` has feasible symmetric profile `(fun _ ↦ x) ∈ F`. -/
theorem IsConstrainedESS.mem {m : ℕ} {hm : 2 ≤ m} {F : Set (Fin m → E)}
    {u : (Fin m → E) → ℝ} {x : E} (hx : IsConstrainedESS hm F u x) :
    (fun _ ↦ x) ∈ F :=
  hx.1

/-- Sufficient global invasion criterion for `IsConstrainedESS` on convex constraint sets `F`:
if `Convex ℝ F`, `(fun _ ↦ x) ∈ F`, the unilateral post-entry profiles lie in `F` on `(0, 1)`,
and `u (update (fun _ ↦ z) 0 y) < u (update (fun _ ↦ z) 0 x)` for all feasible mutants `y ≠ x`
and `ε ∈ (0, 1)`, then `IsConstrainedESS hm F u x`. -/
theorem isConstrainedESS_of_forall_Ioo_one {m : ℕ} (hm : 2 ≤ m) {F : Set (Fin m → E)}
    (hF : Convex ℝ F) {u : (Fin m → E) → ℝ} {x : E} (hx : (fun _ ↦ x) ∈ F)
    (hmem : ∀ y : E, (fun _ ↦ y) ∈ F → y ≠ x →
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        Function.update (fun _ ↦ ε • y + (1 - ε) • x) ⟨0, by omega⟩ y ∈ F ∧
          Function.update (fun _ ↦ ε • y + (1 - ε) • x) ⟨0, by omega⟩ x ∈ F)
    (hinv : ∀ y : E, (fun _ ↦ y) ∈ F → y ≠ x →
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        u (Function.update (fun _ ↦ ε • y + (1 - ε) • x) ⟨0, by omega⟩ y) <
          u (Function.update (fun _ ↦ ε • y + (1 - ε) • x) ⟨0, by omega⟩ x)) :
    IsConstrainedESS hm F u x := by
  refine ⟨hx, fun y hy hne ↦ ⟨1, one_pos, fun ε hε ↦ ?_⟩⟩
  have hcomb : (fun _ : Fin m ↦ ε • y + (1 - ε) • x) =
      ε • (fun _ : Fin m ↦ y) + (1 - ε) • (fun _ : Fin m ↦ x) := by
    ext k
    simp only [Pi.add_apply, Pi.smul_apply]
  refine ⟨?_, (hmem y hy hne ε hε).1, (hmem y hy hne ε hε).2, hinv y hy hne ε hε⟩
  rw [hcomb]
  exact hF hy hx hε.1.le (sub_nonneg.mpr hε.2.le) (add_sub_cancel ε 1)

/-- Sufficient global invasion criterion for `IsConstrainedESS` on a symmetric product strategy
set `Set.pi Set.univ (fun _ ↦ S)` with convex action set `S : Set E`. -/
theorem isConstrainedESS_pi_of_forall_Ioo_one {m : ℕ} (hm : 2 ≤ m) {S : Set E}
    (hS : Convex ℝ S) {u : (Fin m → E) → ℝ} {x : E} (hx : x ∈ S)
    (hinv : ∀ y ∈ S, y ≠ x → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      u (Function.update (fun _ ↦ ε • y + (1 - ε) • x) ⟨0, by omega⟩ y) <
        u (Function.update (fun _ ↦ ε • y + (1 - ε) • x) ⟨0, by omega⟩ x)) :
    IsConstrainedESS hm (Set.pi Set.univ (fun _ ↦ S)) u x := by
  refine isConstrainedESS_of_forall_Ioo_one hm (convex_pi fun _ _ ↦ hS)
    (fun _ _ ↦ hx) (fun y hy _ ε hε ↦ ?_)
    (fun y hy hne ε hε ↦ hinv y (hy ⟨0, by omega⟩ trivial) hne ε hε)
  have hz : ε • y + (1 - ε) • x ∈ S :=
    hS (hy ⟨0, by omega⟩ trivial) hx hε.1.le (sub_nonneg.mpr hε.2.le) (add_sub_cancel ε 1)
  refine ⟨fun k _ ↦ ?_, fun k _ ↦ ?_⟩
  · rcases eq_or_ne k ⟨0, by omega⟩ with rfl | hk
    · simpa using hy ⟨0, by omega⟩ trivial
    · simpa [hk] using hz
  · rcases eq_or_ne k ⟨0, by omega⟩ with rfl | hk
    · simpa using hx
    · simpa [hk] using hz

/-- **Nash best-response compatibility of constrained ESS**: if `x` is a constrained ESS on `F`
for `u` and `u` is continuous on `F`, then for every strategy `y` with `(fun _ ↦ y) ∈ F` and
`Function.update (fun _ ↦ x) 0 y ∈ F`, no unilateral deviation to `y` improves upon
`(fun _ ↦ x)`. -/
theorem IsConstrainedESS.payoff_le_of_continuousOn [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {m : ℕ} {hm : 2 ≤ m} {F : Set (Fin m → E)} {u : (Fin m → E) → ℝ}
    {x y : E} (hx : IsConstrainedESS hm F u x) (hu : ContinuousOn u F)
    (hy : (fun _ ↦ y) ∈ F)
    (hupd : Function.update (fun _ ↦ x) ⟨0, by omega⟩ y ∈ F) :
    u (Function.update (fun _ ↦ x) ⟨0, by omega⟩ y) ≤ u (fun _ ↦ x) := by
  by_cases hyx : y = x
  · subst hyx
    have hconst : Function.update (fun _ : Fin m ↦ y) ⟨0, by omega⟩ y = fun _ ↦ y := by
      ext k
      by_cases hk : k = ⟨0, by omega⟩ <;> simp [hk]
    rw [hconst]
  obtain ⟨ε₀, hε₀, hstab⟩ := hx.2 y hy hyx
  have hz_tend : Filter.Tendsto (fun ε : ℝ ↦ ε • y + (1 - ε) • x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
    have hcont : Continuous (fun ε : ℝ ↦ ε • y + (1 - ε) • x) :=
      (continuous_id.smul continuous_const).add
        ((continuous_const.sub continuous_id).smul continuous_const)
    have h0 : (0 : ℝ) • y + (1 - (0 : ℝ)) • x = x := by simp
    simpa [h0] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hlhs_prof : Filter.Tendsto
      (fun ε : ℝ ↦ Function.update (fun _ : Fin m ↦ ε • y + (1 - ε) • x) ⟨0, by omega⟩ y)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin (Function.update (fun _ ↦ x) ⟨0, by omega⟩ y) F) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mpr fun k ↦ ?_, ?_⟩
    · rcases eq_or_ne k ⟨0, by omega⟩ with rfl | hk
      · simpa using tendsto_const_nhds
      · simpa [hk] using hz_tend
    · filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      exact (hstab ε hε).2.1
  have hrhs_prof : Filter.Tendsto
      (fun ε : ℝ ↦ Function.update (fun _ : Fin m ↦ ε • y + (1 - ε) • x) ⟨0, by omega⟩ x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin (fun _ ↦ x) F) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mpr fun k ↦ ?_, ?_⟩
    · rcases eq_or_ne k ⟨0, by omega⟩ with rfl | hk
      · simpa using tendsto_const_nhds
      · simpa [hk] using hz_tend
    · filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      exact (hstab ε hε).2.2.1
  have hlhs : Filter.Tendsto
      (fun ε : ℝ ↦ u (Function.update (fun _ : Fin m ↦ ε • y + (1 - ε) • x) ⟨0, by omega⟩ y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (u (Function.update (fun _ ↦ x) ⟨0, by omega⟩ y))) :=
    (hu _ hupd).tendsto.comp hlhs_prof
  have hrhs : Filter.Tendsto
      (fun ε : ℝ ↦ u (Function.update (fun _ : Fin m ↦ ε • y + (1 - ε) • x) ⟨0, by omega⟩ x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (u (fun _ ↦ x))) :=
    (hu _ hx.1).tendsto.comp hrhs_prof
  refine le_of_tendsto_of_tendsto hlhs hrhs ?_
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  exact (hstab ε hε).2.2.2.le

/-- On a closed feasible set `F` with `u` continuous on `F`, every constrained ESS `x` induces a
feasible unilateral profile `Function.update (fun _ ↦ x) 0 y ∈ F` with
`u (Function.update (fun _ ↦ x) 0 y) ≤ u (fun _ ↦ x)` whenever `(fun _ ↦ y) ∈ F`. -/
theorem IsConstrainedESS.payoff_le_of_isClosed [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {m : ℕ} {hm : 2 ≤ m} {F : Set (Fin m → E)} {u : (Fin m → E) → ℝ}
    {x y : E} (hx : IsConstrainedESS hm F u x) (hF : IsClosed F) (hu : ContinuousOn u F)
    (hy : (fun _ ↦ y) ∈ F) :
    Function.update (fun _ ↦ x) ⟨0, by omega⟩ y ∈ F ∧
      u (Function.update (fun _ ↦ x) ⟨0, by omega⟩ y) ≤ u (fun _ ↦ x) := by
  have hupd : Function.update (fun _ ↦ x) ⟨0, by omega⟩ y ∈ F := by
    by_cases hyx : y = x
    · subst hyx
      have hconst : Function.update (fun _ : Fin m ↦ y) ⟨0, by omega⟩ y = fun _ ↦ y := by
        ext k
        by_cases hk : k = ⟨0, by omega⟩ <;> simp [hk]
      rw [hconst]
      exact hx.1
    obtain ⟨ε₀, hε₀, hstab⟩ := hx.2 y hy hyx
    have hz_tend : Filter.Tendsto (fun ε : ℝ ↦ ε • y + (1 - ε) • x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
      have hcont : Continuous (fun ε : ℝ ↦ ε • y + (1 - ε) • x) :=
        (continuous_id.smul continuous_const).add
          ((continuous_const.sub continuous_id).smul continuous_const)
      have h0 : (0 : ℝ) • y + (1 - (0 : ℝ)) • x = x := by simp
      simpa [h0] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have htend : Filter.Tendsto
        (fun ε : ℝ ↦ Function.update (fun _ : Fin m ↦ ε • y + (1 - ε) • x) ⟨0, by omega⟩ y)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Function.update (fun _ ↦ x) ⟨0, by omega⟩ y)) := by
      refine tendsto_pi_nhds.mpr fun k ↦ ?_
      rcases eq_or_ne k ⟨0, by omega⟩ with rfl | hk
      · simpa using tendsto_const_nhds
      · simpa [hk] using hz_tend
    refine hF.mem_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    exact (hstab ε hε).2.1
  exact ⟨hupd, hx.payoff_le_of_continuousOn hu hy hupd⟩

/-- **Symmetric Nash Equilibrium Compatibility**: if `x` is a constrained ESS on a symmetric
product strategy set `Set.pi Set.univ (fun _ ↦ S)` for a continuous payoff `u`, and
`U : Fin m → (Fin m → E) → ℝ` is a permutation-invariant game whose player-`0` payoff equals `u`,
then the symmetric profile `fun _ ↦ x` is a constrained pure Nash equilibrium on `S`
(`IsNashEquilibriumOn (fun _ ↦ S) U (fun _ ↦ x)`). -/
theorem IsConstrainedESS.isNashEquilibriumOn_pi [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {m : ℕ} {hm : 2 ≤ m} {S : Set E} {u : (Fin m → E) → ℝ} {x : E}
    (hx : IsConstrainedESS hm (Set.pi Set.univ (fun _ ↦ S)) u x)
    (hu : ContinuousOn u (Set.pi Set.univ (fun _ ↦ S)))
    {U : Fin m → (Fin m → E) → ℝ} (hU : IsPermInvariant U)
    (hU0 : ∀ z, U ⟨0, by omega⟩ z = u z) :
    IsNashEquilibriumOn (fun _ ↦ S) U (fun _ ↦ x) := by
  refine (isNashEquilibriumOn_const_iff_of_isPermInvariant hU ⟨0, by omega⟩ x).mpr
    ⟨hx.1 ⟨0, by omega⟩ trivial, fun y hy ↦ ?_⟩
  rw [hU0, hU0]
  have hupd : Function.update (fun _ : Fin m ↦ x) ⟨0, by omega⟩ y ∈
      Set.pi Set.univ (fun _ ↦ S) := by
    intro k _
    rcases eq_or_ne k ⟨0, by omega⟩ with rfl | hk
    · simpa using hy
    · simpa [hk] using hx.1 ⟨0, by omega⟩ trivial
  exact hx.payoff_le_of_continuousOn hu (fun _ _ ↦ hy) hupd

end ConstrainedESS

section GoodmanCriterion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isSymmetric_of_hasFDerivAt_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {H : E →L[ℝ] E} {z : E}
    (hf : ∀ᶠ y in nhds z, DifferentiableAt ℝ f y) (hH : HasFDerivAt (gradient f) H z) :
    (H : E →ₗ[ℝ] E).IsSymmetric := by
  let L : E →L[ℝ] (E →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ E).toLinearIsometry.toContinuousLinearMap
  have hf_fderiv : ∀ᶠ y in nhds z, HasFDerivAt f (fderiv ℝ f y) y :=
    hf.mono fun _ hy ↦ hy.hasFDerivAt
  have hgrad_eq : (fun y ↦ fderiv ℝ f y) =ᶠ[nhds z] (fun y ↦ L (gradient f y)) := by
    filter_upwards [hf] with y hy
    exact hy.hasGradientAt.hasFDerivAt.fderiv
  have hH_fderiv : HasFDerivAt (fderiv ℝ f) (L.comp H) z :=
    (L.hasFDerivAt.comp z hH).congr_of_eventuallyEq hgrad_eq
  intro u v
  have hsymm := second_derivative_symmetric_of_eventually hf_fderiv hH_fderiv u v
  exact hsymm.trans (real_inner_comm _ _)

private lemma inner_nonneg_of_convexOn_hasFDerivAt_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {U : Set E} {f : E → ℝ} {H : E →L[ℝ] E} {z : E}
    (hconv : ConvexOn ℝ U f) (hU : U ∈ nhds z)
    (hf : ∀ᶠ y in nhds z, DifferentiableAt ℝ f y) (hH : HasFDerivAt (gradient f) H z) (v : E) :
    0 ≤ inner ℝ (H v) v := by
  have hline_cont : Continuous fun t : ℝ ↦ z + t • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht_nhds :
      (fun t : ℝ ↦ z + t • v) ⁻¹' (U ∩ {y | DifferentiableAt ℝ f y}) ∈ nhds (0 : ℝ) := by
    have h0 : z + (0 : ℝ) • v = z := by simp
    have hinter : U ∩ {y | DifferentiableAt ℝ f y} ∈ nhds z := Filter.inter_mem hU hf
    exact (hline_cont.continuousAt (x := (0 : ℝ))).preimage_mem_nhds (by simpa [h0] using hinter)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht_nhds
  have hIoo : ∀ t ∈ Set.Ioo (-ε) ε,
      z + t • v ∈ U ∧ DifferentiableAt ℝ f (z + t • v) := fun t ht ↦
    hball (by simpa [Real.dist_eq, sub_zero, abs_lt] using ht)
  let g : ℝ → ℝ := fun t ↦ f (z + t • v)
  have hg_conv : ConvexOn ℝ (Set.Ioo (-ε) ε) g := by
    refine ⟨convex_Ioo (-ε) ε, fun s hs t ht a b ha hb hab ↦ ?_⟩
    have hpt : z + (a * s + b * t) • v = a • (z + s • v) + b • (z + t • v) := by
      have ha' : a = 1 - b := by linarith
      rw [ha']
      module
    simpa only [g, smul_eq_mul, hpt] using
      hconv.2 (hIoo s hs).1 (hIoo t ht).1 ha hb hab
  have hg_deriv : ∀ t ∈ Set.Ioo (-ε) ε,
      HasDerivAt g (inner ℝ (gradient f (z + t • v)) v) t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ ↦ z + s • v) v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add z
    have hcomp := ((hIoo t ht).2.hasGradientAt.hasFDerivAt).comp_hasDerivAt t hlin
    simpa only [g, Function.comp_def, InnerProductSpace.toDual_apply_apply, real_inner_comm]
      using hcomp
  have hg'_mono : MonotoneOn (fun t ↦ inner ℝ (gradient f (z + t • v)) v) (Set.Ioo (-ε) ε) := by
    have hmono := hg_conv.monotoneOn_deriv fun t ht ↦ (hg_deriv t ht).differentiableAt
    intro s hs t ht hst
    simpa only [(hg_deriv s hs).deriv, (hg_deriv t ht).deriv] using hmono hs ht hst
  have hg'' : HasDerivAt (fun t : ℝ ↦ inner ℝ (gradient f (z + t • v)) v)
      (inner ℝ (H v) v) 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ z + s • v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
    have hz0 : z + (0 : ℝ) • v = z := by simp
    have hcomp := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt 0
      ((hz0 ▸ hH).comp_hasDerivAt 0 hlin)
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm v] using hcomp
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp
    hg''.hasDerivWithinAt) ?_
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_lt_nhds hε] with t ht ht0
  have ht_pos : (0 : ℝ) < t := Set.mem_Ioi.mp ht0
  have hle : inner ℝ (gradient f (z + (0 : ℝ) • v)) v ≤
      inner ℝ (gradient f (z + t • v)) v :=
    hg'_mono ⟨neg_lt_zero.mpr hε, hε⟩ ⟨by linarith, ht⟩ ht_pos.le
  rw [slope_def_field, sub_zero]
  exact div_nonneg (sub_nonneg.mpr hle) ht_pos.le

/-- Goodman's second-order quadratic form
$\sum_{i \in \iota} \zeta_i v_i \langle H_i(z) e_i, v \rangle$ for Hessian operators `H i z` on
`EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def goodmanQuadraticForm
    (H : ι → EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι))
    (ζ : ι → ℝ) (z v : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, ζ i * v i * inner ℝ (H i z (EuclideanSpace.single i (1 : ℝ))) v

/-- Evaluation lemma for `PaperLib.GameTheory.goodmanQuadraticForm`. -/
@[simp, grind =]
theorem goodmanQuadraticForm_apply
    (H : ι → EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι))
    (ζ : ι → ℝ) (z v : EuclideanSpace ℝ ι) :
    goodmanQuadraticForm H ζ z v =
      ∑ i, ζ i * v i * inner ℝ (H i z (EuclideanSpace.single i (1 : ℝ))) v :=
  rfl

/-- **Goodman's Negative-Definiteness Lemma**: at `z ∈ U` (`IsOpen U`), if `ζ i > 0`, each `u i`
is differentiable near `z` with gradient derivative `H i z`, the pure diagonal second derivative
`inner ℝ (H i z e_i) e_i < 0`, each off-diagonal slice `w ↦ u i (z + w)` (`w i = 0`) is convex on
`{w | w i = 0}` (or satisfies `0 ≤ inner ℝ (H i z w) w`), and the weighted sum `∑ i, ζ i • u i` is
concave on `U`, then `goodmanQuadraticForm H ζ z v < 0` for every `v ≠ 0`. -/
theorem goodmanQuadraticForm_neg {U : Set (EuclideanSpace ℝ ι)} (hUo : IsOpen U)
    {u : ι → EuclideanSpace ℝ ι → ℝ}
    {H : ι → EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)}
    {ζ : ι → ℝ} {z : EuclideanSpace ℝ ι} (hz : z ∈ U) (hζ : ∀ i, 0 < ζ i)
    (hdiff : ∀ i, ∀ᶠ y in nhds z, DifferentiableAt ℝ (u i) y)
    (hH : ∀ i, HasFDerivAt (gradient (u i)) (H i z) z)
    (hdiag : ∀ i, inner ℝ (H i z (EuclideanSpace.single i (1 : ℝ)))
      (EuclideanSpace.single i (1 : ℝ)) < 0)
    (hoff : ∀ i (w : EuclideanSpace ℝ ι), w i = 0 → 0 ≤ inner ℝ (H i z w) w)
    (hconc : ConcaveOn ℝ U (fun y ↦ ∑ i, ζ i * u i y))
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    goodmanQuadraticForm H ζ z v < 0 := by
  let Φ : EuclideanSpace ℝ ι → ℝ := fun y ↦ -(∑ i, ζ i * u i y)
  have hΦ_conv : ConvexOn ℝ U Φ := hconc.neg
  have hΦ_diff : ∀ᶠ y in nhds z, DifferentiableAt ℝ Φ y := by
    have hall : ∀ᶠ y in nhds z, ∀ i, DifferentiableAt ℝ (u i) y :=
      Filter.eventually_all.mpr hdiff
    filter_upwards [hall] with y hy
    exact (DifferentiableAt.fun_sum fun i _ ↦ (hy i).const_mul (ζ i)).neg
  let HΦ : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    -(∑ i, ζ i • H i z)
  have hΦ_grad : (fun y ↦ gradient Φ y) =ᶠ[nhds z]
      (fun y ↦ -(∑ i, ζ i • gradient (u i) y)) := by
    have hall : ∀ᶠ y in nhds z, ∀ i, DifferentiableAt ℝ (u i) y :=
      Filter.eventually_all.mpr hdiff
    filter_upwards [hall] with y hy
    have hhas : HasGradientAt Φ (-(∑ i, ζ i • gradient (u i) y)) y := by
      have hsum : HasFDerivAt (fun y' ↦ ∑ i, ζ i * u i y')
          (∑ i, ζ i • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (gradient (u i) y)) y :=
        HasFDerivAt.fun_sum fun i _ ↦ (hy i).hasGradientAt.hasFDerivAt.const_mul (ζ i)
      have hneg0 : HasFDerivAt (fun y' ↦ -(∑ i, ζ i * u i y'))
          (-(∑ i, ζ i • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (gradient (u i) y))) y :=
        hsum.neg
      have hneg : HasFDerivAt Φ
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
            (-(∑ i, ζ i • gradient (u i) y))) y := by
        have hmap :
            -(∑ i, ζ i • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (gradient (u i) y)) =
              InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
                (-(∑ i, ζ i • gradient (u i) y)) := by
          simp only [map_neg, map_sum, map_smul]
        rw [← hmap]
        exact hneg0
      exact hasGradientAt_iff_hasFDerivAt.mpr hneg
    exact hhas.gradient
  have hHΦ : HasFDerivAt (gradient Φ) HΦ z := by
    have hsum : HasFDerivAt (fun y ↦ -(∑ i, ζ i • gradient (u i) y)) HΦ z :=
      (HasFDerivAt.fun_sum fun i _ ↦ (hH i).const_smul (ζ i)).neg
    exact hsum.congr_of_eventuallyEq hΦ_grad
  have hposΦ : 0 ≤ inner ℝ (HΦ v) v :=
    inner_nonneg_of_convexOn_hasFDerivAt_gradient hΦ_conv (hUo.mem_nhds hz) hΦ_diff hHΦ v
  have hsum_le : ∑ i, ζ i * inner ℝ (H i z v) v ≤ 0 := by
    have hHΦ_eval : inner ℝ (HΦ v) v = -(∑ i, ζ i * inner ℝ (H i z v) v) := by
      simp only [HΦ, neg_apply, sum_apply, FunLike.coe_smul, Pi.smul_apply,
        inner_neg_left, sum_inner, real_inner_smul_left]
    linarith
  have hid : 2 * goodmanQuadraticForm H ζ z v =
      (∑ i, ζ i * inner ℝ (H i z v) v) +
      (∑ i, ζ i * (v i) ^ 2 *
        inner ℝ (H i z (EuclideanSpace.single i (1 : ℝ)))
          (EuclideanSpace.single i (1 : ℝ))) -
      (∑ i, ζ i * inner ℝ
        (H i z (v - v i • EuclideanSpace.single i (1 : ℝ)))
        (v - v i • EuclideanSpace.single i (1 : ℝ))) := by
    rw [goodmanQuadraticForm_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set e : EuclideanSpace ℝ ι := EuclideanSpace.single i (1 : ℝ)
    set w : EuclideanSpace ℝ ι := v - v i • e
    have hv_eq : v = v i • e + w := by simp [w]
    have hsymm : (H i z : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).IsSymmetric :=
      isSymmetric_of_hasFDerivAt_gradient (hdiff i) (hH i)
    have hsymm_ew : inner ℝ (H i z e) w = inner ℝ e (H i z w) := hsymm e w
    have hH_vv : inner ℝ (H i z v) v =
        (v i) ^ 2 * inner ℝ (H i z e) e + 2 * v i * inner ℝ (H i z e) w + inner ℝ (H i z w) w := by
      conv_lhs => rw [hv_eq]
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real]
      rw [hsymm_ew, real_inner_comm e (H i z w)]
      ring
    have hH_ev : inner ℝ (H i z e) v = v i * inner ℝ (H i z e) e + inner ℝ (H i z e) w := by
      conv_lhs => rw [hv_eq]
      simp only [inner_add_right, inner_smul_right]
    rw [hH_vv, hH_ev]
    ring
  have hoff_sum : 0 ≤ ∑ i, ζ i * inner ℝ
      (H i z (v - v i • EuclideanSpace.single i (1 : ℝ)))
      (v - v i • EuclideanSpace.single i (1 : ℝ)) := by
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hζ i).le (hoff i _ ?_)
    simp
  have hex_v : ∃ i₀, v i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv
    ext i
    exact hall i
  obtain ⟨i₀, hi₀⟩ := hex_v
  have hdiag_sum : ∑ i, ζ i * (v i) ^ 2 *
      inner ℝ (H i z (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single i (1 : ℝ)) < 0 := by
    refine Finset.sum_neg' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hζ i).le (sq_nonneg (v i))) (hdiag i).le
    · exact mul_neg_of_pos_of_neg (mul_pos (hζ i₀) (sq_pos_of_ne_zero hi₀)) (hdiag i₀)
  linarith

/-- **Goodman's Diagonal Strict Concavity Theorem**: on a convex product strategy set
`S : ι → Set ℝ` contained in an open set `U ⊆ EuclideanSpace ℝ ι`, if `ζ i > 0` and on
`U` each `u i` has gradient derivative `H i z` satisfying Goodman's negative-definiteness
conditions (`hdiag`, `hoff`, `hconc`), then `fun i x ↦ u i (WithLp.toLp 2 x)` is diagonally
strictly concave on `S` with weights `ζ`. -/
theorem isDiagonallyStrictlyConcaveOn_of_goodman {S : ι → Set ℝ} (hS : ∀ i, Convex ℝ (S i))
    {U : Set (EuclideanSpace ℝ ι)} (hUo : IsOpen U)
    (hSU : piLpStrategySet S ⊆ U) {u : ι → EuclideanSpace ℝ ι → ℝ}
    {H : ι → EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)}
    {ζ : ι → ℝ} (hζ : ∀ i, 0 < ζ i)
    (hdiff : ∀ i, ∀ z ∈ U, DifferentiableAt ℝ (u i) z)
    (hH : ∀ i, ∀ z ∈ U, HasFDerivAt (gradient (u i)) (H i z) z)
    (hdiag : ∀ i, ∀ z ∈ U, inner ℝ (H i z (EuclideanSpace.single i (1 : ℝ)))
      (EuclideanSpace.single i (1 : ℝ)) < 0)
    (hoff : ∀ i, ∀ z ∈ U, ∀ w : EuclideanSpace ℝ ι, w i = 0 → 0 ≤ inner ℝ (H i z w) w)
    (hconc : ConcaveOn ℝ U (fun z ↦ ∑ i, ζ i * u i z)) :
    IsDiagonallyStrictlyConcaveOn S ζ (fun i x ↦ u i (WithLp.toLp 2 x)) := by
  rw [isDiagonallyStrictlyConcaveOn_iff, isStrictlyMonotoneOperatorOn_iff]
  intro x hx y hy hxy
  have hpi_conv : Convex ℝ (piLpStrategySet S) := convex_piLpStrategySet hS
  let v : EuclideanSpace ℝ ι := y - x
  have hv : v ≠ 0 := sub_ne_zero.mpr hxy.symm
  let z : ℝ → EuclideanSpace ℝ ι := fun t ↦ x + t • v
  have hz_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, z t ∈ U := by
    intro t ⟨ht0, ht1⟩
    have hline : (1 - t) • x + t • y = z t := by
      simp only [z, v, sub_smul, one_smul, smul_sub]
      abel
    rw [← hline]
    exact hSU (hpi_conv hx hy (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t))
  let ψ : ℝ → ℝ := fun t ↦
    ∑ i, ζ i * v i * inner ℝ (EuclideanSpace.single i (1 : ℝ)) (gradient (u i) (z t))
  have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt ψ (goodmanQuadraticForm H ζ (z t) v) t := by
    intro t ht
    rw [goodmanQuadraticForm_apply]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hz_line : HasDerivAt z v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
    have hgrad_t : HasDerivAt (fun s ↦ inner ℝ (EuclideanSpace.single i (1 : ℝ))
        (gradient (u i) (z s)))
        (inner ℝ (EuclideanSpace.single i (1 : ℝ)) (H i (z t) v)) t := by
      have hcomp := HasFDerivAt.comp_hasDerivAt t
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt
        ((hH i (z t) (hz_mem t ht)).comp_hasDerivAt t hz_line)
      simpa only [Function.comp_def, innerSL_apply_apply] using hcomp
    have hsymm : (H i (z t) : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).IsSymmetric :=
      isSymmetric_of_hasFDerivAt_gradient
        (Filter.Eventually.mono (hUo.mem_nhds (hz_mem t ht)) fun w hw ↦ hdiff i w hw)
        (hH i (z t) (hz_mem t ht))
    have hsymm_apply :
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) (H i (z t) v) =
          inner ℝ (H i (z t) (EuclideanSpace.single i (1 : ℝ))) v :=
      (hsymm (EuclideanSpace.single i (1 : ℝ)) v).symm
    rw [hsymm_apply] at hgrad_t
    simpa only [mul_assoc] using hgrad_t.const_mul (ζ i * v i)
  have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ
    (fun t ↦ goodmanQuadraticForm H ζ (z t) v) zero_lt_one hψ_cont
    (fun t ht ↦ hψ_deriv t (Set.Ioo_subset_Icc_self ht))
  have hc_neg : goodmanQuadraticForm H ζ (z c) v < 0 :=
    goodmanQuadraticForm_neg hUo (hz_mem c (Set.Ioo_subset_Icc_self hc)) hζ
      (fun i ↦ Filter.Eventually.mono (hUo.mem_nhds (hz_mem c (Set.Ioo_subset_Icc_self hc)))
        fun w hw ↦ hdiff i w hw)
      (fun i ↦ hH i (z c) (hz_mem c (Set.Ioo_subset_Icc_self hc)))
      (fun i ↦ hdiag i (z c) (hz_mem c (Set.Ioo_subset_Icc_self hc)))
      (fun i w hw ↦ hoff i (z c) (hz_mem c (Set.Ioo_subset_Icc_self hc)) w hw)
      hconc hv
  have hψ_lt : ψ 1 < ψ 0 := by
    rw [sub_zero, div_one] at hslope
    linarith
  have hcoord_grad : ∀ p ∈ U, ∀ i,
      gradient (fun w : ℝ ↦ u i (WithLp.toLp 2 (Function.update (WithLp.ofLp p) i w))) (p i) =
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) (gradient (u i) p) := by
    intro p hp i
    have hslice_eq : (fun w : ℝ ↦ WithLp.toLp 2 (Function.update (WithLp.ofLp p) i w)) =
        fun w : ℝ ↦ p + (w - p i) • EuclideanSpace.single i (1 : ℝ) := by
      ext w j
      rcases eq_or_ne j i with rfl | hji
      · simp
      · simp [hji]
    have hline : HasDerivAt (fun w : ℝ ↦ p + (w - p i) • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) (p i) := by
      simpa only [one_smul] using
        (((hasDerivAt_id' (p i)).sub_const (p i)).smul_const
          (EuclideanSpace.single i (1 : ℝ))).const_add p
    have hp_eq : p + (p i - p i) • EuclideanSpace.single i (1 : ℝ) = p := by simp
    have hcomp := HasFDerivAt.comp_hasDerivAt (p i)
      (hp_eq ▸ (hdiff i p hp).hasGradientAt.hasFDerivAt) hline
    have hderiv1 : HasDerivAt
        (fun w : ℝ ↦ u i (WithLp.toLp 2 (Function.update (WithLp.ofLp p) i w)))
        (inner ℝ (EuclideanSpace.single i (1 : ℝ)) (gradient (u i) p)) (p i) := by
      change HasDerivAt (u i ∘ fun w : ℝ ↦ WithLp.toLp 2 (Function.update (WithLp.ofLp p) i w))
        _ (p i)
      rw [hslice_eq, real_inner_comm]
      simpa only [Function.comp_def, sub_self, zero_smul, add_zero,
        InnerProductSpace.toDual_apply_apply] using hcomp
    simpa only [RCLike.conj_to_real] using hderiv1.hasGradientAt.gradient
  have hxU : x ∈ U := hSU hx
  have hyU : y ∈ U := hSU hy
  have hz0 : z 0 = x := by simp [z]
  have hz1 : z 1 = y := by simp [z, v]
  rw [PiLp.inner_apply]
  have hinner_eq : (∑ i, inner ℝ
      ((weightedNegPseudogradient ζ (fun j a ↦ u j (WithLp.toLp 2 a)) x -
        weightedNegPseudogradient ζ (fun j a ↦ u j (WithLp.toLp 2 a)) y) i)
      ((x - y) i)) = ψ 0 - ψ 1 := by
    simp only [ψ, hz0, hz1, PiLp.sub_apply, weightedNegPseudogradient_apply, hcoord_grad x hxU,
      hcoord_grad y hyU, smul_eq_mul, RCLike.inner_apply, conj_trivial, v]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hinner_eq]
  linarith

end GoodmanCriterion

end GameTheory

end PaperLib
