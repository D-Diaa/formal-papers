module

public import PaperLib.SetTheory.IteratedProperForcing.ProperStage
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsMaximum

import PaperLib.SetTheory.IteratedProperForcing.Semiproper
import TauCeti.SetTheory.Cardinal.AlephOne

/-!
# Proper Forcing Posets, Generic Conditions, CCC and $\sigma$-Closed Properness, and Preservation

This module develops Shelah's theory of proper forcing preorders $(P, \le)$ (with the forcing
convention that $q \le p$ means $q$ extends $p$) over generalized clubs and stationary sets in
$[X]^{\le \aleph_0}$ (`Set.CountableSubset X`), proved unconditionally under standard Lean axioms:

1. **Generalized clubs, normality, Jech's Fodor lemma, and Kueker's Skolem characterization**:
   `IsCountableClub`, `countableClubFilter`, `IsCountableStationary`, `countableDiagInter`,
   `IsCountableRegressiveOn`, countable intersection closure, diagonal-intersection normality,
   Jech's pressing-down lemma, and Kueker's Skolem-hull characterization.
2. **Generic master conditions and proper forcing posets**:
   `IsDenseSet`, `IsDenseBelowCond`, `IsPredenseBelowCond`, `IsGenericCondition`, filter-level
   generic meeting characterizations, `IsProperForcingPoset`, and Shelah's four-way equivalence
   with `Forcing.IsProper`, winning strategies in the properness game, and Boolean-club stationary
   preservation.
3. **CCC and $\sigma$-closed posets are proper**:
   direct maximal-antichain and $\omega$-closed fusion master-condition lemmas, ccc and
   $\sigma$-closed properness, and invariance under complete embeddings, dense embeddings,
   separative quotients, and regular-open completions.
4. **Two-step composition stability**:
   two-step properness, base descent, maximal-antichain-name properness, and $\omega_1$-stationary
   preservation.
5. **Preservation of $\omega_1$ and stationary sets**:
   countable ground covering, $\omega_1$-preservation (no new cofinal $\omega$-sequences and no
   collapse of $\omega_1$), and preservation of stationary subsets of $\omega_1$ and
   $[X]^{\le \aleph_0}$.
6. **Concrete separating and negative examples**:
   Cohen binary-tree forcing (`ccc`, non-$\sigma$-closed, proper), countably closed Cohen forcing
   `Add(ℵ₁, Set ℕ, Bool)` ($\sigma$-closed, non-`ccc`, proper), Shelah's separating two-step poset
   (proper, neither `ccc` nor $\sigma$-closed), and non-proper collapses `LevyCollapse` and
   `FinPartialFun ℕ ω₁`.

## Main definitions

- `PaperLib.SetTheory.ProperForcing.IsCountableClub`,
  `PaperLib.SetTheory.ProperForcing.countableClubFilter`,
  `PaperLib.SetTheory.ProperForcing.IsCountableStationary`,
  `PaperLib.SetTheory.ProperForcing.countableDiagInter`,
  `PaperLib.SetTheory.ProperForcing.IsCountableRegressiveOn`: generalized clubs, club filter,
  stationary sets, diagonal intersections, and choice-regressive maps on $[X]^{\le \aleph_0}$.
- `PaperLib.SetTheory.ProperForcing.IsDenseSet`,
  `PaperLib.SetTheory.ProperForcing.IsDenseBelowCond`,
  `PaperLib.SetTheory.ProperForcing.IsPredenseBelowCond`,
  `PaperLib.SetTheory.ProperForcing.IsGenericCondition`,
  `PaperLib.SetTheory.ProperForcing.IsProperForcingPoset`: density, predensity below a condition,
  generic master conditions, and Shelah's proper forcing posets.

## Main results

- `PaperLib.SetTheory.ProperForcing.countableInter_isCountableClub`,
  `PaperLib.SetTheory.ProperForcing.isCountableClub_countableDiagInter`,
  `PaperLib.SetTheory.ProperForcing.jech_fodor_countableSubset`,
  `PaperLib.SetTheory.ProperForcing.mem_countableClubFilter_iff_skolem`: countable completeness,
  normality, Jech's Fodor lemma, and Kueker's Skolem characterization.
- `PaperLib.SetTheory.ProperForcing.isProperForcingPoset_iff_forcingIsProper`,
  `PaperLib.SetTheory.ProperForcing.isProperForcingPoset_iff_winningStrategy`,
  `PaperLib.SetTheory.ProperForcing.isProperForcingPoset_tfae`: Shelah's four-way equivalence.
- `PaperLib.SetTheory.ProperForcing.hasCCC_isProperForcingPoset`,
  `PaperLib.SetTheory.ProperForcing.isCountablyClosed_isProperForcingPoset`,
  `PaperLib.SetTheory.ProperForcing.ccc_and_countablyClosed_isProper`,
  `PaperLib.SetTheory.ProperForcing.isProperForcingPoset_of_completeEmbedding`,
  `PaperLib.SetTheory.ProperForcing.isProperForcingPoset_iff_of_denseEmbedding`,
  `PaperLib.SetTheory.ProperForcing.isProperForcingPoset_separativeQuotient_iff`: ccc and
  $\sigma$-closed properness and embedding invariance.
- `PaperLib.SetTheory.ProperForcing.twoStep_isProperForcingPoset`,
  `PaperLib.SetTheory.ProperForcing.isProperForcingPoset_base_of_twoStep`,
  `PaperLib.SetTheory.ProperForcing.twoStep_maxAntichainName_isProperForcingPoset`: two-step
  composition stability.
- `PaperLib.SetTheory.ProperForcing.properPoset_preserves_omegaOne`,
  `PaperLib.SetTheory.ProperForcing.properPoset_omegaOne_bounded_of_seq`,
  `PaperLib.SetTheory.ProperForcing.properPoset_not_collapses_omegaOne`,
  `PaperLib.SetTheory.ProperForcing.properPoset_preserves_omegaOne_stationary`,
  `PaperLib.SetTheory.ProperForcing.properPoset_preserves_countableStationary`: preservation of
  $\omega_1$ and stationary subsets of $\omega_1$ and $[X]^{\le \aleph_0}$.
- `PaperLib.SetTheory.ProperForcing.nontrivial_isProper_cohenBinaryTree`,
  `PaperLib.SetTheory.ProperForcing.nontrivial_isProper_addPoset_alephOne`,
  `PaperLib.SetTheory.ProperForcing.nontrivial_isProper_separating_twoStep`,
  `PaperLib.SetTheory.ProperForcing.not_isProper_levyCollapse`,
  `PaperLib.SetTheory.ProperForcing.not_preserves_omegaOne_stationary_finPartialFun`: concrete
  separating and non-proper examples.

## References

* S. Shelah, *Proper and Improper Forcing* (1998), Springer-Verlag, Berlin, Ch. III (Proper Forcing)
  & Ch. V (Properness and Iterations), ISBN 978-3-540-51700-9.
* K. Kunen, *Set Theory: An Introduction to Independence Proofs* (1980), North-Holland, Amsterdam,
  Ch. VII (Forcing, ccc, Countably Closed Posets, and Collapse Forcing), ISBN 978-0-444-85401-8.
* T. Jech, *Set Theory* (2003), Springer-Verlag, Berlin, Ch. 8 (Closed Unbounded Sets, Jech Fodor &
  Kueker Skolem Theorem), Ch. 14 (Forcing) & Ch. 31 (Proper Forcing), ISBN 978-3-540-44085-7.

## Tags

proper forcing, generic condition, countable club, stationary set, Fodor lemma, Kueker theorem,
ccc, countably closed
-/

public section

open scoped Cardinal

universe u v w

namespace PaperLib.SetTheory.ProperForcing

/-! ## Section 1: Generalized Club and Stationary Sets in `[X]^{≤ ℵ₀}` -/

section CountableClubTheory

variable {X : Type u} {Y : Type v}

/-- A family `𝒞` of countable subsets of `X` is a **countable club** in $[X]^{\le \aleph_0}$ if it
is closed under countable increasing unions ($\omega$-chains) and cofinal under inclusion. -/
def IsCountableClub (𝒞 : Set (Set.CountableSubset X)) : Prop :=
  Set.CountableSubset.IsClub 𝒞

/-- Bridge equivalence between `IsCountableClub` and `Set.CountableSubset.IsClub`. -/
theorem isCountableClub_iff_countableSubset_isClub {𝒞 : Set (Set.CountableSubset X)} :
    IsCountableClub 𝒞 ↔ Set.CountableSubset.IsClub 𝒞 := Iff.rfl

/-- Explicit order-theoretic characterization of `IsCountableClub`. -/
theorem isCountableClub_iff {𝒞 : Set (Set.CountableSubset X)} :
    IsCountableClub 𝒞 ↔
      (∀ f : ℕ → Set.CountableSubset X, Monotone f → (∀ n, f n ∈ 𝒞) →
        Set.CountableSubset.omegaSup f ∈ 𝒞) ∧
      ∀ a : Set.CountableSubset X, ∃ b ∈ 𝒞, a ≤ b := Iff.rfl

/-- The whole collection `Set.univ` is a countable club in $[X]^{\le \aleph_0}$. -/
theorem IsCountableClub.univ : IsCountableClub (Set.univ : Set (Set.CountableSubset X)) :=
  Set.CountableSubset.IsClub.univ

/-- Every countable club in $[X]^{\le \aleph_0}$ is nonempty. -/
theorem IsCountableClub.nonempty {𝒞 : Set (Set.CountableSubset X)} (h𝒞 : IsCountableClub 𝒞) :
    𝒞.Nonempty :=
  Set.CountableSubset.IsClub.nonempty h𝒞

/-- Every countable club in $[X]^{\le \aleph_0}$ is cofinal. -/
theorem IsCountableClub.cofinal {𝒞 : Set (Set.CountableSubset X)} (h𝒞 : IsCountableClub 𝒞) :
    ∀ a : Set.CountableSubset X, ∃ b ∈ 𝒞, a ≤ b :=
  h𝒞.isCofinal

/-- Every countable club in $[X]^{\le \aleph_0}$ is closed under $\omega$-chain suprema. -/
theorem IsCountableClub.omegaSup_mem {𝒞 : Set (Set.CountableSubset X)} (h𝒞 : IsCountableClub 𝒞)
    {f : ℕ → Set.CountableSubset X} (hf : Monotone f) (hmem : ∀ n, f n ∈ 𝒞) :
    Set.CountableSubset.omegaSup f ∈ 𝒞 :=
  h𝒞.isOmegaChainClosed f hf hmem

/-- Every principal upper cone `Set.Ici a` is a countable club in $[X]^{\le \aleph_0}$. -/
theorem isCountableClub_Ici (a : Set.CountableSubset X) : IsCountableClub (Set.Ici a) :=
  Set.CountableSubset.isClub_Ici a

/-- Binary intersection of two countable clubs in $[X]^{\le \aleph_0}$ is a countable club. -/
theorem IsCountableClub.inter {𝒞₁ 𝒞₂ : Set (Set.CountableSubset X)}
    (h₁ : IsCountableClub 𝒞₁) (h₂ : IsCountableClub 𝒞₂) : IsCountableClub (𝒞₁ ∩ 𝒞₂) :=
  Set.CountableSubset.IsClub.inter h₁ h₂

/-- Countable ($< \omega_1$) indexed intersections of countable clubs in $[X]^{\le \aleph_0}$
are countable clubs. -/
theorem countableInter_isCountableClub {ι : Sort*} [Countable ι]
    {C : ι → Set (Set.CountableSubset X)} (hC : ∀ i, IsCountableClub (C i)) :
    IsCountableClub (⋂ i, C i) :=
  Set.CountableSubset.IsClub.iInter_countable hC

/-- Set intersections of countable collections of countable clubs are countable clubs. -/
theorem sInter_countable_isCountableClub {S : Set (Set (Set.CountableSubset X))}
    (hS : S.Countable) (hC : ∀ 𝒞 ∈ S, IsCountableClub 𝒞) : IsCountableClub (⋂₀ S) :=
  Set.CountableSubset.IsClub.sInter_countable hS hC

/-- The **countable club filter** on $[X]^{\le \aleph_0}$, generated by all countable clubs. -/
def countableClubFilter (X : Type u) : Filter (Set.CountableSubset X) :=
  Set.CountableSubset.clubFilter X

/-- Bridge identity between `countableClubFilter` and `Set.CountableSubset.clubFilter`. -/
theorem countableClubFilter_eq_clubFilter (X : Type u) :
    countableClubFilter X = Set.CountableSubset.clubFilter X := by
  rfl

/-- Membership characterization of `countableClubFilter`. -/
theorem mem_countableClubFilter_iff {ℱ : Set (Set.CountableSubset X)} :
    ℱ ∈ countableClubFilter X ↔ ∃ 𝒞, IsCountableClub 𝒞 ∧ 𝒞 ⊆ ℱ := Iff.rfl

/-- Every countable club belongs to the countable club filter. -/
theorem IsCountableClub.mem_countableClubFilter {𝒞 : Set (Set.CountableSubset X)}
    (h𝒞 : IsCountableClub 𝒞) : 𝒞 ∈ countableClubFilter X :=
  ⟨𝒞, h𝒞, Set.Subset.rfl⟩

/-- The countable club filter on $[X]^{\le \aleph_0}$ is a proper filter. -/
theorem countableClubFilter_neBot (X : Type u) : (countableClubFilter X).NeBot :=
  Set.CountableSubset.instNeBotClubFilter X

/-- Countable intersections of sets in `countableClubFilter X` remain in `countableClubFilter X`. -/
theorem sInter_mem_countableClubFilter {S : Set (Set (Set.CountableSubset X))} (hS : S.Countable)
    (hmem : ∀ ℱ ∈ S, ℱ ∈ countableClubFilter X) : ⋂₀ S ∈ countableClubFilter X := by
  rw [countableClubFilter_eq_clubFilter] at hmem ⊢
  exact (countable_sInter_mem hS).mpr hmem

/-- A family `𝒮` in $[X]^{\le \aleph_0}$ is **countable-stationary** if it intersects every
countable club in $[X]^{\le \aleph_0}$. -/
def IsCountableStationary (𝒮 : Set (Set.CountableSubset X)) : Prop :=
  Set.CountableSubset.IsStationary 𝒮

/-- Bridge equivalence between `IsCountableStationary` and `Set.CountableSubset.IsStationary`. -/
theorem isCountableStationary_iff_countableSubset_isStationary
    {𝒮 : Set (Set.CountableSubset X)} :
    IsCountableStationary 𝒮 ↔ Set.CountableSubset.IsStationary 𝒮 := Iff.rfl

/-- Club-intersection characterization of `IsCountableStationary`. -/
theorem isCountableStationary_iff {𝒮 : Set (Set.CountableSubset X)} :
    IsCountableStationary 𝒮 ↔ ∀ 𝒞, IsCountableClub 𝒞 → (𝒮 ∩ 𝒞).Nonempty := Iff.rfl

/-- Duality between `IsCountableStationary` and `countableClubFilter`. -/
theorem isCountableStationary_iff_compl_notMem_countableClubFilter
    {𝒮 : Set (Set.CountableSubset X)} :
    IsCountableStationary 𝒮 ↔ 𝒮ᶜ ∉ countableClubFilter X :=
  Set.CountableSubset.isStationary_iff_compl_notMem_clubFilter

/-- Every countable club is countable-stationary. -/
theorem IsCountableClub.isCountableStationary {𝒞 : Set (Set.CountableSubset X)}
    (h𝒞 : IsCountableClub 𝒞) : IsCountableStationary 𝒞 :=
  Set.CountableSubset.IsClub.isStationary h𝒞

/-- Upward monotonicity of `IsCountableStationary`. -/
theorem IsCountableStationary.mono {𝒮 𝒯 : Set (Set.CountableSubset X)}
    (h𝒮 : IsCountableStationary 𝒮) (h : 𝒮 ⊆ 𝒯) : IsCountableStationary 𝒯 :=
  Set.CountableSubset.IsStationary.mono h𝒮 h

/-- Intersecting a countable-stationary set with a countable club preserves stationarity. -/
theorem IsCountableStationary.inter_isCountableClub {𝒮 𝒞 : Set (Set.CountableSubset X)}
    (h𝒮 : IsCountableStationary 𝒮) (h𝒞 : IsCountableClub 𝒞) :
    IsCountableStationary (𝒮 ∩ 𝒞) :=
  Set.CountableSubset.IsStationary.inter_isClub h𝒮 h𝒞

/-- Countable completeness of the nonstationary ideal on $[X]^{\le \aleph_0}$: a countable union
is stationary iff at least one piece is stationary. -/
theorem isCountableStationary_iUnion_nat_iff {S : ℕ → Set (Set.CountableSubset X)} :
    IsCountableStationary (⋃ n : ℕ, S n) ↔ ∃ n : ℕ, IsCountableStationary (S n) :=
  Set.CountableSubset.isStationary_iUnion_nat_iff

/-- The **diagonal intersection** $\triangle_{x \in X} C_x = \{a \in [X]^{\le \aleph_0} \mid
\forall x \in a,\, a \in C_x\}$ in $[X]^{\le \aleph_0}$. -/
def countableDiagInter (C : X → Set (Set.CountableSubset X)) : Set (Set.CountableSubset X) :=
  Set.CountableSubset.diagInter C

/-- Membership characterization of `countableDiagInter`. -/
theorem mem_countableDiagInter_iff {C : X → Set (Set.CountableSubset X)}
    {a : Set.CountableSubset X} :
    a ∈ countableDiagInter C ↔ ∀ x ∈ a, a ∈ C x := Iff.rfl

/-- **Diagonal-intersection normality for countable clubs**: the diagonal intersection of any
$X$-indexed family of countable clubs in $[X]^{\le \aleph_0}$ is a countable club. -/
theorem isCountableClub_countableDiagInter {C : X → Set (Set.CountableSubset X)}
    (hC : ∀ x, IsCountableClub (C x)) : IsCountableClub (countableDiagInter C) :=
  Set.CountableSubset.IsClub.diagInter hC

/-- **Normality of `countableClubFilter X`**: the diagonal intersection of any $X$-indexed family
of members of `countableClubFilter X` belongs to `countableClubFilter X`. -/
theorem countableDiagInter_mem_countableClubFilter {C : X → Set (Set.CountableSubset X)}
    (hC : ∀ x, C x ∈ countableClubFilter X) :
    countableDiagInter C ∈ countableClubFilter X :=
  Set.CountableSubset.diagInter_mem_clubFilter hC

/-- A function $f : [X]^{\le \aleph_0} \to X$ is **regressive** (choice-regressive) on `𝒮` if
$f(a) \in a$ for every $a \in \mathcal{S}$. -/
def IsCountableRegressiveOn (f : Set.CountableSubset X → X)
    (𝒮 : Set (Set.CountableSubset X)) : Prop :=
  Set.CountableSubset.IsChoiceRegressiveOn f 𝒮

/-- Elementwise characterization of `IsCountableRegressiveOn`. -/
theorem isCountableRegressiveOn_iff {f : Set.CountableSubset X → X}
    {𝒮 : Set (Set.CountableSubset X)} :
    IsCountableRegressiveOn f 𝒮 ↔ ∀ a ∈ 𝒮, f a ∈ a := Iff.rfl

/-- **Jech's Fodor Pressing-Down Lemma on $[X]^{\le \aleph_0}$**: every choice-regressive function
on a stationary family $\mathcal{S} \subseteq [X]^{\le \aleph_0}$ is constant on a stationary
subfamily. -/
theorem jech_fodor_countableSubset {𝒮 : Set (Set.CountableSubset X)}
    {f : Set.CountableSubset X → X} (h𝒮 : IsCountableStationary 𝒮)
    (hf : IsCountableRegressiveOn f 𝒮) :
    ∃ x₀ : X, IsCountableStationary {a ∈ 𝒮 | f a = x₀} :=
  Set.CountableSubset.exists_isStationary_fiber_of_isChoiceRegressiveOn h𝒮 hf

/-- Countable-partition pressing-down corollary: any map from a countable-stationary family into a
countable type is constant on a countable-stationary subfamily. -/
theorem exists_isCountableStationary_fiber_of_countable {ι : Type v} [Countable ι]
    {𝒮 : Set (Set.CountableSubset X)} (h𝒮 : IsCountableStationary 𝒮)
    (g : Set.CountableSubset X → ι) :
    ∃ i₀ : ι, IsCountableStationary {a ∈ 𝒮 | g a = i₀} := by
  by_contra hno
  push Not at hno
  have hcompl : ∀ i : ι, ({a ∈ 𝒮 | g a = i} : Set (Set.CountableSubset X))ᶜ ∈
      countableClubFilter X := fun i ↦ by
    by_contra hnot
    exact hno i (isCountableStationary_iff_compl_notMem_countableClubFilter.mpr hnot)
  have hInter : (⋂ i : ι, ({a ∈ 𝒮 | g a = i} : Set (Set.CountableSubset X))ᶜ) ∈
      countableClubFilter X := by
    rw [← Set.sInter_range]
    exact sInter_mem_countableClubFilter (Set.countable_range _)
      (by rintro _ ⟨i, rfl⟩; exact hcompl i)
  have hsub : (⋂ i : ι, ({a ∈ 𝒮 | g a = i} : Set (Set.CountableSubset X))ᶜ) ⊆ 𝒮ᶜ := by
    intro a ha haS
    have hmem := Set.mem_iInter.mp ha (g a)
    exact hmem ⟨haS, rfl⟩
  have hSc : 𝒮ᶜ ∈ countableClubFilter X := Filter.mem_of_superset hInter hsub
  exact isCountableStationary_iff_compl_notMem_countableClubFilter.mp h𝒮 hSc

/-- **Kueker's Skolem-hull club theorem**: the collection of countable subsets closed under a
finitary countable-valued Skolem operation $h : \mathrm{List}\,X \to [X]^{\le \aleph_0}$ is a
countable club in $[X]^{\le \aleph_0}$. -/
theorem isCountableClub_skolemClosedSet (h : List X → Set.CountableSubset X) :
    IsCountableClub (Set.CountableSubset.skolemClosedSet h) :=
  Set.CountableSubset.isClub_skolemClosedSet h

/-- **Kueker's Skolem-hull characterization of `countableClubFilter X`**: a family belongs to the
countable club filter iff it contains the Skolem-closed club of some finitary countable-valued
Skolem operation $h : \mathrm{List}\,X \to [X]^{\le \aleph_0}$. -/
theorem mem_countableClubFilter_iff_skolem {ℱ : Set (Set.CountableSubset X)} :
    ℱ ∈ countableClubFilter X ↔
      ∃ h : List X → Set.CountableSubset X, Set.CountableSubset.skolemClosedSet h ⊆ ℱ := by
  constructor
  · rintro ⟨𝒞, h𝒞, hsub⟩
    obtain ⟨h, hh⟩ := Set.CountableSubset.exists_skolemClosedSet_subset_of_isClub h𝒞
    exact ⟨h, hh.trans hsub⟩
  · rintro ⟨h, hsub⟩
    exact ⟨Set.CountableSubset.skolemClosedSet h, isCountableClub_skolemClosedSet h, hsub⟩

/-- Pulling back a countable club along an injective map via `Set.CountableSubset.comap` yields a
countable club. -/
theorem isCountableClub_preimage_comap {π : Y → X} (hπ : Function.Injective π)
    {𝒟 : Set (Set.CountableSubset Y)} (h𝒟 : IsCountableClub 𝒟) :
    IsCountableClub (Set.CountableSubset.comap π hπ ⁻¹' 𝒟) :=
  Set.CountableSubset.IsClub.preimage_comap hπ h𝒟

/-- Pushing forward a countable-stationary family along `Set.CountableSubset.comap` preserves
stationarity. -/
theorem isCountableStationary_image_comap {π : Y → X} (hπ : Function.Injective π)
    {𝒮 : Set (Set.CountableSubset X)} (h𝒮 : IsCountableStationary 𝒮) :
    IsCountableStationary (Set.CountableSubset.comap π hπ '' 𝒮) :=
  Set.CountableSubset.IsStationary.image_comap hπ h𝒮

/-- Preimage along `Set.CountableSubset.comap` preserves and reflects countable stationarity. -/
theorem isCountableStationary_preimage_comap_iff {π : Y → X} (hπ : Function.Injective π)
    {𝒯 : Set (Set.CountableSubset Y)} :
    IsCountableStationary (Set.CountableSubset.comap π hπ ⁻¹' 𝒯) ↔
      IsCountableStationary 𝒯 :=
  Set.CountableSubset.isStationary_preimage_comap_iff hπ

end CountableClubTheory

/-! ## Section 2: Forcing Posets, Generic Master Conditions, and Properness -/

section GenericConditionsAndProperness

variable {P : Type u} [Preorder P]

/-- A subset `D ⊆ P` is **dense** in the forcing preorder `P` if every condition has a stronger
extension in `D`. -/
def IsDenseSet (D : Set P) : Prop :=
  Forcing.IsDense D

/-- Elementwise characterization of `IsDenseSet`. -/
theorem isDenseSet_iff {D : Set P} : IsDenseSet D ↔ ∀ p : P, ∃ q ≤ p, q ∈ D := Iff.rfl

/-- A subset `D ⊆ P` is **dense below** `q : P` if every `r ≤ q` has an extension in `D`. -/
def IsDenseBelowCond (q : P) (D : Set P) : Prop :=
  Forcing.IsDenseBelow q D

/-- Elementwise characterization of `IsDenseBelowCond`. -/
theorem isDenseBelowCond_iff {q : P} {D : Set P} :
    IsDenseBelowCond q D ↔ ∀ r ≤ q, ∃ s ≤ r, s ∈ D := Iff.rfl

/-- A subset `S ⊆ P` is **predense below** `q : P` if every `r ≤ q` is compatible with some
element of `S`. -/
def IsPredenseBelowCond (q : P) (S : Set P) : Prop :=
  Forcing.IsPredenseBelow q S

/-- Elementwise characterization of `IsPredenseBelowCond`. -/
theorem isPredenseBelowCond_iff {q : P} {S : Set P} :
    IsPredenseBelowCond q S ↔ ∀ r ≤ q, ∃ s ∈ S, Forcing.Compat r s := Iff.rfl

/-- Regular-open Boolean characterization of predensity below a condition. -/
theorem isPredenseBelowCond_iff_toRegularOpen_le_biSup {q : P} {S : Set P} :
    IsPredenseBelowCond q S ↔
      Forcing.toRegularOpen q ≤ ⨆ s ∈ S, Forcing.toRegularOpen s :=
  Forcing.isPredenseBelow_iff_toRegularOpen_le_biSup

/-- Every set dense below `q` is predense below `q`. -/
theorem IsDenseBelowCond.isPredenseBelowCond {q : P} {D : Set P} (hD : IsDenseBelowCond q D) :
    IsPredenseBelowCond q D :=
  Forcing.IsDenseBelow.isPredenseBelow hD

/-- Strengthening `q' ≤ q` preserves predensity below a condition. -/
theorem IsPredenseBelowCond.mono_cond {q q' : P} {S : Set P} (hle : q' ≤ q)
    (hS : IsPredenseBelowCond q S) : IsPredenseBelowCond q' S :=
  Forcing.IsPredenseBelow.mono_cond hle hS

/-- Enlarging `S ⊆ T` preserves predensity below a condition. -/
theorem IsPredenseBelowCond.mono {q : P} {S T : Set P} (hS : IsPredenseBelowCond q S)
    (hST : S ⊆ T) : IsPredenseBelowCond q T :=
  Forcing.IsPredenseBelow.mono hS hST

/-- A condition `q : P` is an **`(M, 𝒟)`-generic (master) condition** if `D ∩ M` is predense
below `q` for every `D ∈ 𝒟`. -/
def IsGenericCondition (M : Set P) (𝒟 : Set (Set P)) (q : P) : Prop :=
  Forcing.IsMasterCondition M 𝒟 q

/-- Elementwise characterization of `IsGenericCondition`. -/
theorem isGenericCondition_iff {M : Set P} {𝒟 : Set (Set P)} {q : P} :
    IsGenericCondition M 𝒟 q ↔
      ∀ D ∈ 𝒟, ∀ r ≤ q, ∃ s, s ∈ D ∧ s ∈ M ∧ Forcing.Compat r s := by
  constructor
  · intro h D hD r hrq
    obtain ⟨s, ⟨hsD, hsM⟩, hcompat⟩ := h D hD r hrq
    exact ⟨s, hsD, hsM, hcompat⟩
  · intro h D hD r hrq
    obtain ⟨s, hsD, hsM, hcompat⟩ := h D hD r hrq
    exact ⟨s, ⟨hsD, hsM⟩, hcompat⟩

/-- Bridge equivalence between `IsGenericCondition` and `Forcing.IsMasterCondition`. -/
theorem isGenericCondition_iff_isMasterCondition {M : Set P} {𝒟 : Set (Set P)} {q : P} :
    IsGenericCondition M 𝒟 q ↔ Forcing.IsMasterCondition M 𝒟 q := Iff.rfl

/-- Boolean regular-open characterization of an `(M, 𝒟)`-generic condition. -/
theorem isGenericCondition_iff_toRegularOpen_le {M : Set P} {𝒟 : Set (Set P)} {q : P} :
    IsGenericCondition M 𝒟 q ↔
      ∀ D ∈ 𝒟, Forcing.toRegularOpen q ≤ ⨆ s ∈ D ∩ M, Forcing.toRegularOpen s := by
  refine forall₂_congr fun D _ ↦ ?_
  exact isPredenseBelowCond_iff_toRegularOpen_le_biSup

/-- Strengthening `q' ≤ q` preserves `(M, 𝒟)`-genericity. -/
theorem IsGenericCondition.mono_cond {M : Set P} {𝒟 : Set (Set P)} {q q' : P} (hle : q' ≤ q)
    (h : IsGenericCondition M 𝒟 q) : IsGenericCondition M 𝒟 q' :=
  Forcing.IsMasterCondition.mono_cond hle h

/-- Enlarging the model trace `M ⊆ M'` preserves `(M, 𝒟)`-genericity. -/
theorem IsGenericCondition.mono_env {M M' : Set P} {𝒟 : Set (Set P)} {q : P} (hMM' : M ⊆ M')
    (h : IsGenericCondition M 𝒟 q) : IsGenericCondition M' 𝒟 q :=
  fun D hD ↦ Forcing.IsMasterFor.mono_env hMM' (h D hD)

/-- Shrinking the family `𝒟' ⊆ 𝒟` preserves `(M, 𝒟)`-genericity. -/
theorem IsGenericCondition.mono_family {M : Set P} {𝒟 𝒟' : Set (Set P)} {q : P} (hsub : 𝒟' ⊆ 𝒟)
    (h : IsGenericCondition M 𝒟 q) : IsGenericCondition M 𝒟' q :=
  fun D hD ↦ h D (hsub hD)

/-- **Filter-level generic meeting**: if `q` is `(M, 𝒟)`-generic and `G` is a filter meeting
every subset dense below `q`, then `G` meets `D ∩ M` for every `D ∈ 𝒟`. -/
theorem IsGenericCondition.generic_filter_meets_inter {M : Set P} {𝒟 : Set (Set P)} {q : P}
    (hq : IsGenericCondition M 𝒟 q) {G : Order.PFilter P}
    (hG : G.IsGeneric {E : Set P | IsDenseBelowCond q E}) :
    ∀ D ∈ 𝒟, ((D ∩ M) ∩ (G : Set P)).Nonempty := by
  intro D hD
  have hdense : IsDenseBelowCond q (lowerClosure (D ∩ M) : Set P) := by
    intro r hrq
    obtain ⟨s, hs, hcompat⟩ := hq D hD r hrq
    obtain ⟨w, hwr, hws⟩ := Forcing.compat_iff.mp hcompat
    exact ⟨w, hwr, s, hs, hws⟩
  exact Order.PFilter.nonempty_inter_lowerClosure_iff.mp (hG _ hdense)

/-- **Filter-level equivalence for generic conditions**: `q` is `(M, 𝒟)`-generic iff for every
`D ∈ 𝒟` and every `r ≤ q`, some filter `G` containing `r` meets `D ∩ M`. -/
theorem isGenericCondition_iff_exists_filter_meeting {M : Set P} {𝒟 : Set (Set P)} {q : P} :
    IsGenericCondition M 𝒟 q ↔
      ∀ D ∈ 𝒟, ∀ r ≤ q, ∃ G : Order.PFilter P, r ∈ G ∧ ((D ∩ M) ∩ (G : Set P)).Nonempty := by
  constructor
  · intro hq D hD r hrq
    obtain ⟨s, hs, hcompat⟩ := hq D hD r hrq
    obtain ⟨w, hwr, hws⟩ := Forcing.compat_iff.mp hcompat
    refine ⟨Order.PFilter.principal w, hwr, s, hs, hws⟩
  · intro h D hD r hrq
    obtain ⟨G, hrG, s, hs, hsG⟩ := h D hD r hrq
    exact ⟨s, hs, G.compat hrG hsG⟩

/-- **Countable simultaneous generic-filter realization**: if `q` is `(M, 𝒟)`-generic for a
countable family `𝒟`, then below every `r ≤ q` there is a single filter `G` containing `r` that
meets `D ∩ M` simultaneously for all `D ∈ 𝒟`. -/
theorem IsGenericCondition.exists_pfilter_meets_all {M : Set P} {𝒟 : Set (Set P)} {q : P}
    (hq : IsGenericCondition M 𝒟 q) (h𝒟 : 𝒟.Countable) {r : P} (hrq : r ≤ q) :
    ∃ G : Order.PFilter P, r ∈ G ∧ ∀ D ∈ 𝒟, ((D ∩ M) ∩ (G : Set P)).Nonempty := by
  let ℰ : Set (Set P) := (fun D : Set P ↦ (lowerClosure (D ∩ M) : Set P)) '' 𝒟
  have hℰ_count : ℰ.Countable := h𝒟.image _
  have hℰ_dense : ∀ E ∈ ℰ, Forcing.IsDenseBelow r E := by
    rintro _ ⟨D, hD, rfl⟩ u hur
    obtain ⟨s, hs, hcompat⟩ := hq D hD u (hur.trans hrq)
    obtain ⟨w, hwu, hws⟩ := Forcing.compat_iff.mp hcompat
    exact ⟨w, hwu, s, hs, hws⟩
  obtain ⟨G, hrG, hG⟩ := Forcing.exists_generic_pfilter_of_isDenseBelow ℰ hℰ_count r hℰ_dense
  refine ⟨G, hrG, fun D hD ↦ ?_⟩
  exact Order.PFilter.nonempty_inter_lowerClosure_iff.mp (hG _ ⟨D, hD, rfl⟩)

end GenericConditionsAndProperness

section ProperForcingPosets

/-- A forcing preorder `P : Type u` is a **proper forcing poset** if for every `I : Type u` and
every `I`-indexed family `D : I → Set P` of dense open (lower) subsets of `P`, there is a
countable club `𝒞` in $[I \oplus P]^{\le \aleph_0}$ such that for every $Z \in \mathcal{C}$ and
every $p \in Z_P$, there exists an extension $q \le p$ which is $(Z_P, \{D_i \mid i \in Z_I\})$-
generic. -/
def IsProperForcingPoset (P : Type u) [Preorder P] : Prop :=
  ∀ (I : Type u) (D : I → Set P), (∀ i, IsDenseSet (D i)) → (∀ i, IsLowerSet (D i)) →
    ∃ 𝒞 : Set (Set.CountableSubset (I ⊕ P)), IsCountableClub 𝒞 ∧
      ∀ Z ∈ 𝒞, ∀ p : P, Sum.inr p ∈ Z →
        ∃ q ≤ p, IsGenericCondition (Sum.inr ⁻¹' (Z : Set (I ⊕ P)))
          {D i | i ∈ Sum.inl ⁻¹' (Z : Set (I ⊕ P))} q

/-- Characterization of `IsProperForcingPoset` via predensity below generic extensions. -/
theorem isProperForcingPoset_iff {P : Type u} [Preorder P] :
    IsProperForcingPoset P ↔
      ∀ (I : Type u) (D : I → Set P), (∀ i, IsDenseSet (D i)) → (∀ i, IsLowerSet (D i)) →
        ∃ 𝒞 : Set (Set.CountableSubset (I ⊕ P)), IsCountableClub 𝒞 ∧
          ∀ Z ∈ 𝒞, ∀ p : P, Sum.inr p ∈ Z →
            ∃ q ≤ p, ∀ i : I, Sum.inl i ∈ Z →
              IsPredenseBelowCond q (D i ∩ (Sum.inr ⁻¹' (Z : Set (I ⊕ P)))) := by
  constructor
  · intro hP I D hd hlow
    obtain ⟨𝒞, h𝒞, hgen⟩ := hP I D hd hlow
    refine ⟨𝒞, h𝒞, fun Z hZ p hp ↦ ?_⟩
    obtain ⟨q, hqp, hq⟩ := hgen Z hZ p hp
    exact ⟨q, hqp, fun i hi ↦ hq (D i) ⟨i, hi, rfl⟩⟩
  · intro hP I D hd hlow
    obtain ⟨𝒞, h𝒞, hgen⟩ := hP I D hd hlow
    refine ⟨𝒞, h𝒞, fun Z hZ p hp ↦ ?_⟩
    obtain ⟨q, hqp, hq⟩ := hgen Z hZ p hp
    refine ⟨q, hqp, ?_⟩
    rintro _ ⟨i, hi, rfl⟩
    exact hq i hi

/-- Exact equivalence between `IsProperForcingPoset P` and `Forcing.IsProper P`. -/
theorem isProperForcingPoset_iff_forcingIsProper (P : Type u) [Preorder P] :
    IsProperForcingPoset P ↔ Forcing.IsProper P := by
  rw [Forcing.isProper_iff]
  rfl

/-- Convert `IsProperForcingPoset P` into the typeclass `Forcing.IsProper P`. -/
theorem IsProperForcingPoset.toForcingIsProper {P : Type u} [Preorder P]
    (hP : IsProperForcingPoset P) : Forcing.IsProper P :=
  (isProperForcingPoset_iff_forcingIsProper P).mp hP

/-- Convert `Forcing.IsProper P` into `IsProperForcingPoset P`. -/
theorem isProperForcingPoset_of_forcingIsProper {P : Type u} [Preorder P]
    [hP : Forcing.IsProper P] : IsProperForcingPoset P :=
  (isProperForcingPoset_iff_forcingIsProper P).mpr hP

/-- **Shelah's properness-game equivalence**: `P` is a proper forcing poset iff Player II has a
winning strategy in Shelah's properness game starting from every condition `p₀ : P`. -/
theorem isProperForcingPoset_iff_winningStrategy (P : Type u) [Preorder P] :
    IsProperForcingPoset P ↔ ∀ p₀ : P, Forcing.HasWinningProperStrategy P p₀ :=
  (isProperForcingPoset_iff_forcingIsProper P).trans
    Forcing.isProper_iff_forall_hasWinningProperStrategy

/-- **Boolean-club stationary-preservation characterization of properness**: `P` is a proper
forcing poset iff it preserves every stationary family in $[X]^{\le \aleph_0}$ against every
Boolean-valued club on $[X]^{\le \aleph_0}$ (for all `X : Type u`). -/
theorem isProperForcingPoset_iff_preserves_booleanClub_stationary (P : Type u) [Preorder P] :
    IsProperForcingPoset P ↔
      ∀ (X : Type u) (𝒮 : Set (Set.CountableSubset X)), IsCountableStationary 𝒮 →
        ∀ (Φ : (X → Forcing.RegularOpenAlgebra P) → Forcing.RegularOpenAlgebra P),
          Forcing.IsBooleanClub Φ →
          ∀ p : P, ∃ q ≤ p, ∃ a ∈ 𝒮,
            Forcing.toRegularOpen q ≤
              Φ (Forcing.bvCheckSet (Forcing.RegularOpenAlgebra P) (a : Set X)) :=
  (isProperForcingPoset_iff_forcingIsProper P).trans Forcing.isProper_iff_preserves_stationary

/-- **Four-way `List.TFAE` equivalence** uniting `IsProperForcingPoset`, `Forcing.IsProper`,
Shelah's properness game, and Boolean-club stationary preservation on $[X]^{\le \aleph_0}$. -/
theorem isProperForcingPoset_tfae (P : Type u) [Preorder P] :
    List.TFAE
      [IsProperForcingPoset P,
       Forcing.IsProper P,
       ∀ p₀ : P, Forcing.HasWinningProperStrategy P p₀,
       ∀ (X : Type u) (𝒮 : Set (Set.CountableSubset X)), IsCountableStationary 𝒮 →
         ∀ (Φ : (X → Forcing.RegularOpenAlgebra P) → Forcing.RegularOpenAlgebra P),
           Forcing.IsBooleanClub Φ →
           ∀ p : P, ∃ q ≤ p, ∃ a ∈ 𝒮,
             Forcing.toRegularOpen q ≤
               Φ (Forcing.bvCheckSet (Forcing.RegularOpenAlgebra P) (a : Set X))] := by
  have h12 : IsProperForcingPoset P ↔ Forcing.IsProper P :=
    isProperForcingPoset_iff_forcingIsProper P
  have h23 : Forcing.IsProper P ↔ ∀ p₀ : P, Forcing.HasWinningProperStrategy P p₀ :=
    Forcing.isProper_iff_forall_hasWinningProperStrategy
  have h24 : Forcing.IsProper P ↔
      ∀ (X : Type u) (𝒮 : Set (Set.CountableSubset X)), IsCountableStationary 𝒮 →
        ∀ (Φ : (X → Forcing.RegularOpenAlgebra P) → Forcing.RegularOpenAlgebra P),
          Forcing.IsBooleanClub Φ →
          ∀ p : P, ∃ q ≤ p, ∃ a ∈ 𝒮,
            Forcing.toRegularOpen q ≤
              Φ (Forcing.bvCheckSet (Forcing.RegularOpenAlgebra P) (a : Set X)) :=
    Forcing.isProper_iff_preserves_stationary (P := P)
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 2 ↔ 4 := h24
  tfae_finish

/-- Universe-polymorphic upgrade of properness: any `I : Type v`-indexed family of dense open
subsets of a proper forcing poset `P : Type u` admits a countable club of generic models in
$[I \oplus P]^{\le \aleph_0}$. -/
theorem IsProperForcingPoset.exists_club_generic_univ {P : Type u} [Preorder P]
    (hP : IsProperForcingPoset P) (I : Type v) (D : I → Set P)
    (hd : ∀ i, IsDenseSet (D i)) (hlow : ∀ i, IsLowerSet (D i)) :
    ∃ 𝒞 : Set (Set.CountableSubset (I ⊕ P)), IsCountableClub 𝒞 ∧
      ∀ Z ∈ 𝒞, ∀ p : P, Sum.inr p ∈ Z →
        ∃ q ≤ p, IsGenericCondition (Sum.inr ⁻¹' (Z : Set (I ⊕ P)))
          {D i | i ∈ Sum.inl ⁻¹' (Z : Set (I ⊕ P))} q := by
  have : Forcing.IsProper P := hP.toForcingIsProper
  exact Forcing.IsProper.exists_club_master_univ I D hd hlow

end ProperForcingPosets

/-! ## Section 3: CCC and $\sigma$-Closed Posets are Proper -/

section CCCAndCountablyClosed

/-- **Maximal-antichain criterion for generic conditions**: if `M ⊆ P` contains a maximal
antichain inside every `D ∈ 𝒟`, then *every* condition `p : P` is already an `(M, 𝒟)`-generic
condition. -/
theorem isGenericCondition_of_maxAntichain_subset {P : Type u} [Preorder P]
    {M : Set P} {𝒟 : Set (Set P)}
    (hA : ∀ D ∈ 𝒟, ∃ A ⊆ D ∩ M, IsMaxAntichain Forcing.Compat A) (p : P) :
    IsGenericCondition M 𝒟 p := by
  intro D hD r _
  obtain ⟨A, hAsub, hAmax⟩ := hA D hD
  obtain ⟨a, haA, hcompat⟩ := (Forcing.isMaxAntichain_compat_iff.mp hAmax).2 r
  exact ⟨a, hAsub haA, hcompat⟩

/-- **Every `ccc` forcing preorder is a proper forcing poset**: for any `ccc` poset `P`, every
dense open set `D i` contains a countable maximal antichain `A i ⊆ D i`, and any countable set
`Z` containing `A i` for all `i ∈ Z_I` makes every `p ∈ Z_P` itself generic. -/
theorem hasCCC_isProperForcingPoset {P : Type u} [Preorder P] [Forcing.HasCCC P] :
    IsProperForcingPoset P :=
  isProperForcingPoset_of_forcingIsProper (hP := inferInstance)

/-- **$\omega$-closed diagonal fusion for generic conditions**: in a $\sigma$-closed forcing
preorder `P`, if `𝒟` is countable and `M ⊆ P` is closed under stepping into each `D ∈ 𝒟`, then
every `p ∈ M` admits a single strengthening `q ≤ p` lying below an element of `D ∩ M` for every
`D ∈ 𝒟`, which is therefore `(M, 𝒟)`-generic. -/
theorem exists_genericCondition_of_isOmegaClosed {P : Type u} [Preorder P] [Forcing.IsOmegaClosed P]
    {M : Set P} {𝒟 : Set (Set P)} (h𝒟 : 𝒟.Countable)
    (hstep : ∀ D ∈ 𝒟, ∀ r ∈ M, ∃ s ≤ r, s ∈ D ∩ M) {p : P} (hp : p ∈ M) :
    ∃ q ≤ p, IsGenericCondition M 𝒟 q := by
  rcases 𝒟.eq_empty_or_nonempty with rfl | hne
  · exact ⟨p, le_rfl, fun _ hD ↦ hD.elim⟩
  · have : Nonempty 𝒟 := hne.to_subtype
    have : Countable 𝒟 := h𝒟.to_subtype
    obtain ⟨e, he⟩ := exists_surjective_nat 𝒟
    choose step hstep_le hstep_mem using fun (D : 𝒟) (r : M) ↦ hstep D.1 D.2 r.1 r.2
    let seq : ℕ → M := Nat.rec ⟨p, hp⟩ fun n rn ↦
      ⟨step (e n) rn, (hstep_mem (e n) rn).2⟩
    have hanti : Antitone (fun n ↦ (seq n).1) :=
      antitone_nat_of_succ_le fun n ↦ hstep_le (e n) (seq n)
    obtain ⟨q, hq⟩ := (Forcing.isOmegaClosed_iff P).mp inferInstance (fun n ↦ (seq n).1) hanti
    refine ⟨q, hq 0, fun D hD r hrq ↦ ?_⟩
    obtain ⟨n, hn⟩ := he ⟨D, hD⟩
    refine ⟨(seq (n + 1)).1, ?_, Forcing.compat_of_le_right (hrq.trans (hq (n + 1)))⟩
    have hmem := hstep_mem (e n) (seq n)
    have hval : (seq (n + 1)).1 = step (e n) (seq n) := rfl
    rw [hval]
    have hset : (e n).1 = D := congrArg Subtype.val hn
    rw [← hset]
    exact hmem

/-- **Every $\sigma$-closed (`Forcing.IsOmegaClosed`) forcing preorder is a proper forcing
poset**. -/
theorem isCountablyClosed_isProperForcingPoset {P : Type u} [Preorder P] [Forcing.IsOmegaClosed P] :
    IsProperForcingPoset P :=
  isProperForcingPoset_of_forcingIsProper (hP := inferInstance)

/-- **Both `ccc` and $\sigma$-closed forcing preorders are proper**: unified theorem establishing
that both `Forcing.HasCCC P` and `Forcing.IsOmegaClosed P` imply `IsProperForcingPoset P`. -/
theorem ccc_and_countablyClosed_isProper (P : Type u) [Preorder P] :
    (Forcing.HasCCC P → IsProperForcingPoset P) ∧
      (Forcing.IsOmegaClosed P → IsProperForcingPoset P) :=
  ⟨fun h ↦ @hasCCC_isProperForcingPoset P _ h,
   fun h ↦ @isCountablyClosed_isProperForcingPoset P _ h⟩

/-- **Complete-embedding descent of properness**: if `i : P → Q` is a complete embedding and `Q` is
a proper forcing poset, then `P` is a proper forcing poset. -/
theorem isProperForcingPoset_of_completeEmbedding {P : Type u} {Q : Type v}
    [Preorder P] [Preorder Q] {i : P → Q} (hi : Forcing.IsCompleteEmbedding i)
    (hQ : IsProperForcingPoset Q) : IsProperForcingPoset P := by
  have : Forcing.IsProper Q := hQ.toForcingIsProper
  exact isProperForcingPoset_of_forcingIsProper (hP := hi.isProper)

/-- **Dense-embedding invariance of properness**: if `i : P → Q` is a dense embedding, then `P` is
a proper forcing poset iff `Q` is. -/
theorem isProperForcingPoset_iff_of_denseEmbedding {P : Type u} {Q : Type v}
    [Preorder P] [Preorder Q] {i : P → Q} (hd : Forcing.IsDenseEmbedding i) :
    IsProperForcingPoset P ↔ IsProperForcingPoset Q := by
  rw [isProperForcingPoset_iff_forcingIsProper, isProperForcingPoset_iff_forcingIsProper]
  exact hd.isProper_iff

/-- **Separative-quotient invariance of properness**: `SeparativeQuotient P` is proper iff `P`
is. -/
theorem isProperForcingPoset_separativeQuotient_iff (P : Type u) [Preorder P] :
    IsProperForcingPoset (Forcing.SeparativeQuotient P) ↔ IsProperForcingPoset P := by
  rw [isProperForcingPoset_iff_forcingIsProper, isProperForcingPoset_iff_forcingIsProper]
  exact Forcing.isProper_separativeQuotient_iff

/-- **Regular-open invariance of properness**: `NonzeroRegularOpen P` is proper iff `P` is. -/
theorem isProperForcingPoset_nonzeroRegularOpen_iff (P : Type u) [Preorder P] :
    IsProperForcingPoset (Forcing.NonzeroRegularOpen P) ↔ IsProperForcingPoset P := by
  rw [isProperForcingPoset_iff_forcingIsProper, isProperForcingPoset_iff_forcingIsProper]
  exact Forcing.isProper_nonzeroRegularOpen_iff

end CCCAndCountablyClosed

/-! ## Section 4: Two-Step Composition Stability -/

section TwoStepComposition

/-- **Two-Step Properness Theorem**: if `P` is a proper forcing poset with a top element and
`F : Forcing.FiberedForcing P Q` satisfies antichain mixing and has proper fibers, then the
two-step iteration `Forcing.TwoStep F` ($P * \dot{Q}$) is a proper forcing poset. -/
theorem twoStep_isProperForcingPoset {P : Type u} [Preorder P] [OrderTop P]
    (hP : IsProperForcingPoset P) {Q : P → Type v} [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)]
    (F : Forcing.FiberedForcing P Q) (hmix : F.HasAntichainMixing)
    (hfiber : F.HasProperFiber) : IsProperForcingPoset (Forcing.TwoStep F) := by
  have : Forcing.IsProper P := hP.toForcingIsProper
  exact isProperForcingPoset_of_forcingIsProper (hP := Forcing.TwoStep.isProper hmix hfiber)

/-- **Base descent for two-step iterations**: if `Forcing.TwoStep F` is a proper forcing poset,
then the base forcing poset `P` is also proper (via the complete embedding `TwoStep.inl F`). -/
theorem isProperForcingPoset_base_of_twoStep {P : Type u} [Preorder P]
    {Q : P → Type v} [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)]
    (F : Forcing.FiberedForcing P Q) (hTwo : IsProperForcingPoset (Forcing.TwoStep F)) :
    IsProperForcingPoset P := by
  have : Forcing.IsProper (Forcing.TwoStep F) := hTwo.toForcingIsProper
  exact isProperForcingPoset_of_forcingIsProper
    (hP := (Forcing.TwoStep.isCompleteEmbedding_inl F).isProper)

/-- **Two-step properness for maximal-antichain names in countable posets**: if `P` is proper with
top and `R` is a countable forcing poset with top, then `TwoStep (MaxAntichainName.fiberedForcing
P R)` is proper. -/
theorem twoStep_maxAntichainName_isProperForcingPoset {P : Type u} [Preorder P] [OrderTop P]
    (hP : IsProperForcingPoset P) (R : Type v) [Preorder R] [OrderTop R] [Countable R] :
    IsProperForcingPoset (Forcing.TwoStep (Forcing.MaxAntichainName.fiberedForcing P R)) := by
  have : Forcing.IsProper P := hP.toForcingIsProper
  exact isProperForcingPoset_of_forcingIsProper
    (hP := Forcing.TwoStep.isProper (Forcing.MaxAntichainName.hasAntichainMixing P R)
      (Forcing.MaxAntichainName.hasProperFiber P R))

/-- Two-step proper iterations preserve stationary subsets of $\omega_1$. -/
theorem twoStep_preserves_omegaOne_stationary {P : Type u} [Preorder P] [OrderTop P]
    (hP : IsProperForcingPoset P) {Q : P → Type v} [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)]
    (F : Forcing.FiberedForcing P Q) (hmix : F.HasAntichainMixing)
    (hfiber : F.HasProperFiber) :
    Forcing.PreservesStationaryOmegaOne (Forcing.TwoStep F) := by
  have : Forcing.IsProper P := hP.toForcingIsProper
  have : Forcing.IsProper (Forcing.TwoStep F) := Forcing.TwoStep.isProper hmix hfiber
  exact Forcing.IsProper.preservesStationaryOmegaOne

end TwoStepComposition

/-! ## Section 5: Preservation of $\omega_1$ and Stationary Subsets -/

section Preservation

/-- **Countable ground covering theorem**: in a proper forcing poset `P`, any forcing name of a
function from a countable index type `K` to an arbitrary set `X` is covered below any `p : P` by a
single countable ground subset $a \in [X]^{\le \aleph_0}$. -/
theorem properPoset_exists_countable_covering {P : Type u} [Preorder P]
    (hP : IsProperForcingPoset P) {K : Type v} [Countable K] {X : Type w}
    (R : K → P → X → Prop)
    (hpersist : ∀ k {p q : P} {x : X}, q ≤ p → R k p x → R k q x)
    (hdense : ∀ k (p : P), ∃ q ≤ p, ∃ x : X, R k q x) (p : P) :
    ∃ q ≤ p, ∃ a : Set.CountableSubset X, ∀ k : K,
      IsDenseBelowCond q {r : P | ∃ x ∈ a, R k r x} := by
  have : Forcing.IsProper P := hP.toForcingIsProper
  exact Forcing.IsProper.exists_countableSubset_covering R hpersist hdense p

/-- **Countable ground covering of forced $\omega$-sequences of ordinals (`ω₁` preservation)**:
for every proper forcing poset `P`, every persistent dense forcing relation
`R : P → ℕ → Ordinal.{v} → Prop`, and every `p : P`, there exist `q ≤ p` and a countable ground
set `A : Set Ordinal.{v}` covering the forced sequence densely below `q`. -/
theorem properPoset_preserves_omegaOne {P : Type u} [Preorder P]
    (hP : IsProperForcingPoset P) (R : P → ℕ → Ordinal.{v} → Prop)
    (hpersist : ∀ ⦃p q : P⦄ ⦃n : ℕ⦄ ⦃ξ : Ordinal.{v}⦄, q ≤ p → R p n ξ → R q n ξ)
    (hdense : ∀ (n : ℕ) (p : P), ∃ q ≤ p, ∃ ξ : Ordinal.{v}, R q n ξ) (p : P) :
    ∃ q ≤ p, ∃ A : Set Ordinal.{v}, A.Countable ∧
      ∀ n : ℕ, IsDenseBelowCond q {r : P | ∃ ξ ∈ A, R r n ξ} := by
  obtain ⟨q, hqp, A, hcov⟩ := properPoset_exists_countable_covering hP
    (fun n r ξ ↦ R r n ξ) (fun _ _ _ _ hle hR ↦ hpersist hle hR) hdense p
  exact ⟨q, hqp, (A : Set Ordinal.{v}), A.countable_coe, hcov⟩

/-- **No new cofinal $\omega$-sequences in $\omega_1$**: every forced $\omega$-sequence of
ordinals strictly below $\omega_1$ in a proper forcing poset is strictly bounded below some ground
ordinal $\beta < \omega_1$ densely below an extension $q \le p$. -/
theorem properPoset_omegaOne_bounded_of_seq {P : Type u} [Preorder P]
    (hP : IsProperForcingPoset P)
    (R : P → ℕ → Set.Iio (Ordinal.omega 1 : Ordinal.{v}) → Prop)
    (hpersist : ∀ ⦃p q : P⦄ ⦃n : ℕ⦄ ⦃α : Set.Iio (Ordinal.omega 1 : Ordinal.{v})⦄,
      q ≤ p → R p n α → R q n α)
    (hdense : ∀ (n : ℕ) (p : P), ∃ q ≤ p, ∃ α, R q n α) (p : P) :
    ∃ q ≤ p, ∃ β : Set.Iio (Ordinal.omega 1 : Ordinal.{v}),
      ∀ n : ℕ, IsDenseBelowCond q {r : P | ∃ α, α.1 < β.1 ∧ R r n α} := by
  obtain ⟨q, hqp, a, hcov⟩ := properPoset_exists_countable_covering hP
    (fun n r α ↦ R r n α) (fun _ _ _ _ hle hR ↦ hpersist hle hR) hdense p
  obtain ⟨β, hβlt, hβ⟩ := (Set.CountableSubset.countable_coe a).exists_lt_omega_one_forall_lt
    (r := Subtype.val) fun α _ ↦ α.2
  refine ⟨q, hqp, ⟨β, hβlt⟩, fun n r hrq ↦ ?_⟩
  obtain ⟨s, hsr, α, hαa, hR⟩ := hcov n r hrq
  exact ⟨s, hsr, α, hβ α hαa, hR⟩

/-- **Non-collapse of $\omega_1$**: a proper forcing poset cannot force a surjection
$\mathbb{N} \twoheadrightarrow \omega_1$: for any functional dense relation
`R : P → ℕ → Set.Iio (Ordinal.omega 1) → Prop` and any `p : P`, there exist `q ≤ p` and
`α < ω₁` such that no extension `r ≤ q` forces `α` to be in the range of `R`. -/
theorem properPoset_not_collapses_omegaOne {P : Type u} [Preorder P]
    (hP : IsProperForcingPoset P)
    (R : P → ℕ → Set.Iio (Ordinal.omega 1 : Ordinal.{v}) → Prop)
    (hsingle : ∀ ⦃p₁ p₂ : P⦄ ⦃n : ℕ⦄ ⦃α₁ α₂ : Set.Iio (Ordinal.omega 1 : Ordinal.{v})⦄,
      R p₁ n α₁ → R p₂ n α₂ → α₁ ≠ α₂ → ¬ Forcing.Compat p₁ p₂)
    (hdense : ∀ (n : ℕ) (p : P), ∃ q ≤ p, ∃ α, R q n α) (p : P) :
    ∃ q ≤ p, ∃ α : Set.Iio (Ordinal.omega 1 : Ordinal.{v}),
      ∀ (n : ℕ) (r : P), r ≤ q → ¬ R r n α := by
  have : Forcing.IsProper P := hP.toForcingIsProper
  have hunc : Uncountable (Set.Iio (Ordinal.omega 1 : Ordinal.{v})) := by
    rw [← Cardinal.aleph0_lt_mk_iff, Ordinal.cardinalMk_Iio]
    have hcard : (Ordinal.omega 1 : Ordinal.{v}).card = Cardinal.aleph 1 := by
      rw [← Cardinal.ord_aleph, Cardinal.card_ord]
    rw [hcard, ← Cardinal.lift_aleph0.{v + 1, v}]
    exact Cardinal.lift_lt.mpr Cardinal.aleph0_lt_aleph_one
  obtain ⟨q, hqp, α, hα⟩ := Forcing.IsProper.exists_not_rel_of_uncountable R hsingle hdense p
  exact ⟨q, hqp, α, fun n r hrq ↦ hα r hrq n⟩

/-- **Boolean-valued countable ordinal covering**: in a proper forcing poset `P`, any partition
of unity `(u n ξ)` over `Ordinal.{v}` for `n : ℕ` is covered below any `p : P` by a countable
ground set of ordinals. -/
theorem properPoset_exists_countable_ordinal_cover_boolean {P : Type u} [Preorder P]
    (hP : IsProperForcingPoset P) (u : ℕ → Ordinal.{v} → Forcing.RegularOpenAlgebra P)
    (hcov : ∀ n : ℕ, (⨆ ξ : Ordinal.{v}, u n ξ) = ⊤) (p : P) :
    ∃ q ≤ p, ∃ A : Set Ordinal.{v}, A.Countable ∧
      ∀ n : ℕ, Forcing.toRegularOpen q ≤ ⨆ ξ ∈ A, u n ξ := by
  -- Step 1: Turn the Boolean partition of unity into a persistent dense forcing relation.
  have : Forcing.IsProper P := hP.toForcingIsProper
  let R : ℕ → P → Ordinal.{v} → Prop := fun n r ξ ↦ Forcing.toRegularOpen r ≤ u n ξ
  have hdense : ∀ (n : ℕ) (r : P), ∃ q ≤ r, ∃ ξ : Ordinal.{v}, R n q ξ := fun n r ↦ by
    have hne : (⨆ ξ : Ordinal.{v}, Forcing.toRegularOpen r ⊓ u n ξ) ≠ ⊥ := by
      rw [← inf_iSup_eq, hcov n, inf_top_eq]
      exact Forcing.toRegularOpen_ne_bot r
    obtain ⟨ξ, hξ⟩ : ∃ ξ, Forcing.toRegularOpen r ⊓ u n ξ ≠ ⊥ := by
      by_contra! hall
      exact hne (iSup_eq_bot.mpr hall)
    obtain ⟨s, hs⟩ := Forcing.exists_toRegularOpen_le hξ
    obtain ⟨q, hqs, hqr⟩ := Forcing.compat_iff.mp
      (Forcing.toRegularOpen_le_iff.mp (hs.trans inf_le_left) s le_rfl)
    exact ⟨q, hqr, ξ, (Forcing.toRegularOpen.monotone hqs).trans (hs.trans inf_le_right)⟩
  -- Step 2: Cover `R` by a countable ground set `A` and lift density to the regular-open supremum.
  obtain ⟨q, hqp, A, hA⟩ := Forcing.IsProper.exists_countableSubset_covering R
    (fun _ _ _ _ hle hR ↦ (Forcing.toRegularOpen.monotone hle).trans hR) hdense p
  refine ⟨q, hqp, (A : Set Ordinal.{v}), A.countable_coe, fun n ↦ ?_⟩
  let b : Forcing.RegularOpenAlgebra P := ⨆ ξ ∈ (A : Set Ordinal.{v}), u n ξ
  by_contra hnot
  have hne : Forcing.toRegularOpen q ⊓ bᶜ ≠ ⊥ := fun hbot ↦ hnot <| by
    calc Forcing.toRegularOpen q = Forcing.toRegularOpen q ⊓ (b ⊔ bᶜ) := by
          rw [sup_compl_eq_top, inf_top_eq]
      _ = (Forcing.toRegularOpen q ⊓ b) ⊔ (Forcing.toRegularOpen q ⊓ bᶜ) := inf_sup_left _ _ _
      _ = Forcing.toRegularOpen q ⊓ b := by rw [hbot, sup_bot_eq]
      _ ≤ b := inf_le_right
  obtain ⟨t, ht⟩ := Forcing.exists_toRegularOpen_le hne
  obtain ⟨r, hrt, hrq⟩ := Forcing.compat_iff.mp
    (Forcing.toRegularOpen_le_iff.mp (ht.trans inf_le_left) t le_rfl)
  obtain ⟨s, hsr, ξ, hξA, hs_le⟩ := hA n r hrq
  have hs_b : Forcing.toRegularOpen s ≤ b := hs_le.trans (le_biSup (u n) hξA)
  have hs_bc : Forcing.toRegularOpen s ≤ bᶜ :=
    (Forcing.toRegularOpen.monotone (hsr.trans hrt)).trans (ht.trans inf_le_right)
  exact Forcing.toRegularOpen_ne_bot s
    (le_bot_iff.mp ((le_inf hs_b hs_bc).trans_eq inf_compl_eq_bot))

/-- Every proper forcing poset satisfies `Forcing.PreservesStationaryOmegaOne`. -/
theorem properPoset_preservesStationaryOmegaOne {P : Type u} [Preorder P]
    (hP : IsProperForcingPoset P) : Forcing.PreservesStationaryOmegaOne P := by
  have : Forcing.IsProper P := hP.toForcingIsProper
  exact Forcing.IsProper.preservesStationaryOmegaOne

/-- **Proper forcing posets preserve stationary subsets of $\omega_1$**: for every proper forcing
poset `P`, every stationary subset `S ⊆ ω₁`, every forcing $\omega_1$-club name `C`, and every
condition `p : P`, there exist `q ≤ p` and `α ∈ S` such that `q ∈ C α` (forcing `α ∈ C`). -/
theorem properPoset_preserves_omegaOne_stationary {P : Type u} [Preorder P]
    (hP : IsProperForcingPoset P)
    (S : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))) (hS : IsStationary S)
    (C : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Set P) (hC : Forcing.IsForcingClubName C)
    (p : P) : ∃ q ≤ p, ∃ α ∈ S, q ∈ C α :=
  (properPoset_preservesStationaryOmegaOne hP).preserves_stationary S hS C hC p

/-- **Density and regular-open formulation of $\omega_1$-stationary preservation**: for every
proper forcing poset `P`, stationary `S ⊆ ω₁`, forcing $\omega_1$-club name `C`, and `p : P`,
there exist `q ≤ p` and `α ∈ S` such that `C α` is dense below `q` and
`toRegularOpen q ≤ ⨆ r ∈ C α, toRegularOpen r`. -/
theorem properPoset_preserves_omegaOne_stationary_dense_and_regularOpen {P : Type u} [Preorder P]
    (hP : IsProperForcingPoset P)
    (S : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))) (hS : IsStationary S)
    (C : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Set P) (hC : Forcing.IsForcingClubName C)
    (p : P) :
    ∃ q ≤ p, ∃ α ∈ S, IsDenseBelowCond q (C α) ∧
      Forcing.toRegularOpen q ≤ ⨆ r ∈ C α, Forcing.toRegularOpen r := by
  obtain ⟨q, hqp, α, hαS, hqC⟩ := properPoset_preserves_omegaOne_stationary hP S hS C hC p
  have hlow : IsLowerSet (C α) := (Forcing.isForcingClubName_iff.mp hC).1 α
  have hdense : IsDenseBelowCond q (C α) := fun r hrq ↦ ⟨r, le_rfl, hlow hrq hqC⟩
  exact ⟨q, hqp, α, hαS, hdense,
    isPredenseBelowCond_iff_toRegularOpen_le_biSup.mp hdense.isPredenseBelowCond⟩

/-- **Stationary preservation on $[X]^{\le \aleph_0}$**: for every proper forcing poset `P`,
every stationary family `𝒮 ⊆ [X]^{≤ ℵ₀}`, every Boolean-valued club `Φ` on $[X]^{\le \aleph_0}$,
and every `p : P`, there exist `q ≤ p` and `a ∈ 𝒮` forcing `a ∈ Φ`. -/
theorem properPoset_preserves_countableStationary {P : Type u} [Preorder P]
    (hP : IsProperForcingPoset P) (X : Type v) (𝒮 : Set (Set.CountableSubset X))
    (h𝒮 : IsCountableStationary 𝒮)
    (Φ : (X → Forcing.RegularOpenAlgebra P) → Forcing.RegularOpenAlgebra P)
    (hΦ : Forcing.IsBooleanClub Φ) (p : P) :
    ∃ q ≤ p, ∃ a ∈ 𝒮,
      Forcing.toRegularOpen q ≤
        Φ (Forcing.bvCheckSet (Forcing.RegularOpenAlgebra P) (a : Set X)) := by
  have : Forcing.IsProper P := hP.toForcingIsProper
  exact Forcing.IsProper.preserves_stationary_univ X 𝒮 h𝒮 Φ hΦ p

/-- Compatibility form of stationary preservation on $[X]^{\le \aleph_0}$: below any condition
`p : P`, some `a ∈ 𝒮` satisfies `toRegularOpen p ⊓ Φ (check a) ≠ ⊥`. -/
theorem properPoset_preserves_countableStationary_compat {P : Type u} [Preorder P]
    (hP : IsProperForcingPoset P) (X : Type v) (𝒮 : Set (Set.CountableSubset X))
    (h𝒮 : IsCountableStationary 𝒮)
    (Φ : (X → Forcing.RegularOpenAlgebra P) → Forcing.RegularOpenAlgebra P)
    (hΦ : Forcing.IsBooleanClub Φ) (p : P) :
    ∃ a ∈ 𝒮,
      Forcing.toRegularOpen p ⊓
        Φ (Forcing.bvCheckSet (Forcing.RegularOpenAlgebra P) (a : Set X)) ≠ ⊥ := by
  obtain ⟨q, hqp, a, ha𝒮, hqle⟩ :=
    properPoset_preserves_countableStationary hP X 𝒮 h𝒮 Φ hΦ p
  refine ⟨a, ha𝒮, fun hbot ↦ ?_⟩
  have hle : Forcing.toRegularOpen q ≤ ⊥ := by
    calc
      Forcing.toRegularOpen q ≤
          Forcing.toRegularOpen p ⊓
            Φ (Forcing.bvCheckSet (Forcing.RegularOpenAlgebra P) (a : Set X)) :=
        le_inf (Forcing.toRegularOpen.monotone hqp) hqle
      _ = ⊥ := hbot
  exact Forcing.toRegularOpen_ne_bot q (le_bot_iff.mp hle)

end Preservation

/-! ## Section 6: Concrete Separating and Non-Proper Examples -/

section Witnesses

/-- Cohen binary-tree forcing `Forcing.BinaryTreeCond` is not $\sigma$-closed. -/
theorem not_isOmegaClosed_binaryTreeCond : ¬ Forcing.IsOmegaClosed Forcing.BinaryTreeCond := by
  intro hclosed
  let f : ℕ → Forcing.BinaryTreeCond := fun n ↦ ⟨List.replicate n false⟩
  have hanti : Antitone f := antitone_nat_of_succ_le fun n ↦ by
    rw [Forcing.binaryTreeCond_le_iff]
    exact ⟨[false], by simp [f, List.replicate_succ']⟩
  obtain ⟨q, hq⟩ := (Forcing.isOmegaClosed_iff Forcing.BinaryTreeCond).mp hclosed f hanti
  have hlen := (Forcing.binaryTreeCond_le_iff.mp (hq (q.val.length + 1))).length_le
  simp [f] at hlen

/-- **Separating example (ccc, non-$\sigma$-closed, proper)**: Cohen binary-tree forcing
`Forcing.BinaryTreeCond` is nontrivial, satisfies `ccc`, fails $\sigma$-closure, is proper, and
preserves stationary subsets of $\omega_1$. -/
theorem nontrivial_isProper_cohenBinaryTree :
    Nontrivial Forcing.BinaryTreeCond ∧
      Forcing.HasCCC Forcing.BinaryTreeCond ∧
      ¬ Forcing.IsOmegaClosed Forcing.BinaryTreeCond ∧
      IsProperForcingPoset Forcing.BinaryTreeCond ∧
      Forcing.PreservesStationaryOmegaOne Forcing.BinaryTreeCond := by
  have hprop : IsProperForcingPoset Forcing.BinaryTreeCond :=
    (ccc_and_countablyClosed_isProper Forcing.BinaryTreeCond).1 inferInstance
  exact ⟨inferInstance, inferInstance, not_isOmegaClosed_binaryTreeCond, hprop,
    properPoset_preservesStationaryOmegaOne hprop⟩

private noncomputable def addAlephOneAntichainPFun (s : Set ℕ) : Set ℕ →. Bool :=
  fun x ↦ ⟨∃ n : ℕ, x = {n}, fun h ↦ @decide (Classical.choose h ∈ s) (Classical.propDecidable _)⟩

private noncomputable def addAlephOneAntichainElem (s : Set ℕ) :
    Forcing.AddPoset (Cardinal.aleph 1) (Set ℕ) Bool where
  toPFun := addAlephOneAntichainPFun s
  card_dom_lt := by
    have hdom : (addAlephOneAntichainPFun s).Dom = Set.range (fun n : ℕ ↦ ({n} : Set ℕ)) := by
      ext x
      change (∃ n : ℕ, x = {n}) ↔ x ∈ Set.range (fun n : ℕ ↦ ({n} : Set ℕ))
      simp [Set.mem_range, eq_comm]
    rw [hdom]
    exact lt_of_le_of_lt (Cardinal.mk_le_aleph0_iff.mpr (Set.countable_range _).to_subtype)
      Cardinal.aleph0_lt_aleph_one

private lemma not_compat_addAlephOneAntichainElem {s t : Set ℕ} (hst : s ≠ t) :
    ¬ Forcing.Compat (addAlephOneAntichainElem s) (addAlephOneAntichainElem t) := by
  classical
  intro hcompat
  obtain ⟨w, hws, hwt⟩ := Forcing.compat_iff.mp hcompat
  have hex : ∃ n : ℕ, (n ∈ s) ≠ (n ∈ t) := by
    by_contra hall
    push Not at hall
    exact hst (Set.ext fun n ↦ eq_iff_iff.mp (hall n))
  obtain ⟨n, hn⟩ := hex
  have hxs : ({n} : Set ℕ) ∈ (addAlephOneAntichainElem s).toPFun.Dom := ⟨n, rfl⟩
  have hxt : ({n} : Set ℕ) ∈ (addAlephOneAntichainElem t).toPFun.Dom := ⟨n, rfl⟩
  have hxw : ({n} : Set ℕ) ∈ w.toPFun.Dom :=
    (Forcing.AddPoset.le_iff_dom_subset_and_fn_eq.mp hws).1 hxs
  have hws' := (Forcing.AddPoset.le_iff_dom_subset_and_fn_eq.mp hws).2 {n} hxs hxw
  have hwt' := (Forcing.AddPoset.le_iff_dom_subset_and_fn_eq.mp hwt).2 {n} hxt hxw
  have hEq : (addAlephOneAntichainElem s).toPFun.fn {n} hxs =
      (addAlephOneAntichainElem t).toPFun.fn {n} hxt := hws'.symm.trans hwt'
  have hcs : Classical.choose hxs = n := Set.singleton_injective (Classical.choose_spec hxs).symm
  have hEq' : decide (Classical.choose hxs ∈ s) = decide (Classical.choose hxs ∈ t) := by
    simpa [addAlephOneAntichainElem, addAlephOneAntichainPFun, PFun.fn] using hEq
  rw [hcs, decide_eq_decide] at hEq'
  exact hn (propext hEq')

/-- `Forcing.AddPoset (Cardinal.aleph 1) (Set ℕ) Bool` does not satisfy the countable chain
condition, as witnessed by a continuum-sized antichain of conditions on the countable domain
`{{n} | n : ℕ}`. -/
theorem not_hasCCC_addPoset_alephOne_setNat :
    ¬ Forcing.HasCCC (Forcing.AddPoset (Cardinal.aleph 1) (Set ℕ) Bool) := by
  intro hccc
  let A : Set (Forcing.AddPoset (Cardinal.aleph 1) (Set ℕ) Bool) :=
    Set.range addAlephOneAntichainElem
  have hA_anti : IsAntichain Forcing.Compat A := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hne
    exact not_compat_addAlephOneAntichainElem fun hst ↦ hne (congrArg _ hst)
  have hA_count : A.Countable := hccc.countable hA_anti
  have hinj : Function.Injective addAlephOneAntichainElem := by
    intro s t hst
    by_contra hne
    exact not_compat_addAlephOneAntichainElem hne (hst ▸ Forcing.Compat.refl _)
  have hCount : Countable (Set ℕ) :=
    (Equiv.ofInjective addAlephOneAntichainElem hinj).countable_iff.mpr hA_count.to_subtype
  have hlt : ℵ₀ < Cardinal.mk (Set ℕ) := by
    rw [Cardinal.mk_set, Cardinal.mk_nat]
    exact Cardinal.cantor ℵ₀
  exact not_lt.mpr (Cardinal.mk_le_aleph0_iff.mpr hCount) hlt

/-- **Positive witness ($\sigma$-closed, non-`ccc`, proper)**: countably closed Cohen forcing
`Add(ℵ₁, Set ℕ, Bool)` is nontrivial, $\sigma$-closed, fails `ccc`, is proper, and preserves
stationary subsets of $\omega_1$. -/
theorem nontrivial_isProper_addPoset_alephOne :
    Nontrivial (Forcing.AddPoset (Cardinal.aleph 1) (Set ℕ) Bool) ∧
      Forcing.IsOmegaClosed (Forcing.AddPoset (Cardinal.aleph 1) (Set ℕ) Bool) ∧
      ¬ Forcing.HasCCC (Forcing.AddPoset (Cardinal.aleph 1) (Set ℕ) Bool) ∧
      IsProperForcingPoset (Forcing.AddPoset (Cardinal.aleph 1) (Set ℕ) Bool) ∧
      Forcing.PreservesStationaryOmegaOne (Forcing.AddPoset (Cardinal.aleph 1) (Set ℕ) Bool) := by
  have hnt : Nontrivial (Forcing.AddPoset (Cardinal.aleph 1) (Set ℕ) Bool) :=
    Forcing.AddPoset.nontrivial_of_one_lt
      (lt_trans Cardinal.one_lt_aleph0 Cardinal.aleph0_lt_aleph_one)
  have hprop : IsProperForcingPoset (Forcing.AddPoset (Cardinal.aleph 1) (Set ℕ) Bool) :=
    (ccc_and_countablyClosed_isProper _).2 inferInstance
  exact ⟨hnt, inferInstance, not_hasCCC_addPoset_alephOne_setNat, hprop,
    properPoset_preservesStationaryOmegaOne hprop⟩

/-- **Separating two-step witness (proper, neither `ccc` nor $\sigma$-closed)**: Shelah's
two-stage separating poset `Forcing.SeparationPoset` is nontrivial, proper, preserves stationary
subsets of $\omega_1$, and satisfies neither `ccc` nor $\sigma$-closure. -/
theorem nontrivial_isProper_separating_twoStep :
    Nontrivial Forcing.SeparationPoset ∧
      IsProperForcingPoset Forcing.SeparationPoset ∧
      ¬ Forcing.HasCCC Forcing.SeparationPoset ∧
      ¬ Forcing.IsOmegaClosed Forcing.SeparationPoset ∧
      Forcing.PreservesStationaryOmegaOne Forcing.SeparationPoset := by
  obtain ⟨hnt, hpropF, hnccc, hnclosed⟩ :=
    Forcing.nontrivial_isProper_not_hasCCC_not_isOmegaClosed_separationPoset
  have hprop : IsProperForcingPoset Forcing.SeparationPoset :=
    isProperForcingPoset_of_forcingIsProper (hP := hpropF)
  exact ⟨hnt, hprop, hnccc, hnclosed, properPoset_preservesStationaryOmegaOne hprop⟩

/-- **General negative witness**: the countable Lévy collapse `Forcing.LevyCollapse X` of any
uncountable type `X` is not a proper forcing poset. -/
theorem not_isProperForcingPoset_levyCollapse {X : Type u} [Uncountable X] :
    ¬ IsProperForcingPoset (Forcing.LevyCollapse X) := by
  rw [isProperForcingPoset_iff_forcingIsProper]
  exact Forcing.not_isProper_levyCollapse

/-- **Concrete negative witness**: `Forcing.LevyCollapse (Set ℕ)` is nontrivial and not proper. -/
theorem not_isProper_levyCollapse :
    Nontrivial (Forcing.LevyCollapse (Set ℕ)) ∧
      ¬ IsProperForcingPoset (Forcing.LevyCollapse (Set ℕ)) := by
  obtain ⟨hnt, hnp⟩ := Forcing.nontrivial_not_isProper_levyCollapse_set_nat
  exact ⟨hnt, fun h ↦ hnp h.toForcingIsProper⟩

/-- **Negative $\omega_1$-stationary preservation witness**: the finite-partial-function collapse
`Order.FinPartialFun ℕ (Set.Iio (Ordinal.omega 1))` fails to preserve stationary subsets of
$\omega_1$, and consequently is not a proper forcing poset. -/
theorem not_preserves_omegaOne_stationary_finPartialFun :
    ¬ Forcing.PreservesStationaryOmegaOne
        (Order.FinPartialFun ℕ (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))) ∧
      ¬ IsProperForcingPoset
        (Order.FinPartialFun ℕ (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))) := by
  have hnp : ¬ Forcing.PreservesStationaryOmegaOne
      (Order.FinPartialFun ℕ (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))) :=
    Forcing.not_preservesStationaryOmegaOne_finPartialFun_nat_omega_one
  exact ⟨hnp, fun hprop ↦ hnp (properPoset_preservesStationaryOmegaOne hprop)⟩

end Witnesses

end PaperLib.SetTheory.ProperForcing
