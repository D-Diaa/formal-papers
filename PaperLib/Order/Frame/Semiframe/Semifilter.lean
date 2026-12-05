module

public import PaperLib.Order.Frame.Semiframe.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.Preorder.Chain

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic.TFAE

/-!
# Semifilters, Abstract Points, Compatibility Systems, Regularity, and Straddling

This module develops the point-free duality, compatibility-system, abstract-community, regularity,
and straddling theory of **semiframes** (`PaperLib.Semiframe`) under standard Lean axioms:

1. **Semifilters, maximal semifilters, and abstract points**: prime and completely prime subsets
   (`PaperLib.Semiframe.IsPrimeSet`, `PaperLib.Semiframe.IsCompletelyPrimeSet`),
   pairwise-compatible subsets (`PaperLib.Semiframe.IsCompatSet`), semifilters
   (`PaperLib.Semiframe.IsSemifilter`), maximal semifilters
   (`PaperLib.Semiframe.IsMaximalSemifilter`), abstract points
   (`PaperLib.Semiframe.IsAbstractPoint`, `PaperLib.Semiframe.AbstractPoint`), equivalence of
   primality and complete primality on finite semiframes, directed/chain unions, and Zorn extension
   (`PaperLib.Semiframe.IsSemifilter.exists_maximal`).
2. **Open-point representation, spatiality, and contravariant point pullback**: open-point sets
   (`PaperLib.Semiframe.openSet`), supremum/monotonicity/compatibility preservation, $T_0$
   separation, spatial semiframes (`PaperLib.Semiframe.IsSpatial`), and contravariant pullback of
   abstract points along semiframe homomorphisms (`PaperLib.SemiframeHom.comapPoint`).
3. **Transitive elements and compatibility systems**: element-set and set-set compatibility
   (`PaperLib.Semiframe.CompatElemSet`, `PaperLib.Semiframe.CompatSets`), transitive elements
   (`PaperLib.Semiframe.IsTransitiveElem`), element compatibility systems
   (`PaperLib.Semiframe.compatSys`) with the five-way `List.TFAE` characterization
   (`PaperLib.Semiframe.isTransitiveElem_tfae`), and set compatibility systems
   (`PaperLib.Semiframe.setCompatSys`) with maximal-semifilter characterizations
   (`PaperLib.Semiframe.isMaximalSemifilter_iff_forall_compatElemSet`,
   `PaperLib.Semiframe.isMaximalSemifilter_tfae`).
4. **Strong compatibility, abstract communities, and regularity**: strongly compatible sets and
   semiframes (`PaperLib.Semiframe.IsStronglyCompatSet`, `PaperLib.Semiframe.IsStronglyCompat`),
   complement suprema and abstract communities (`PaperLib.Semiframe.complSup`,
   `PaperLib.Semiframe.compatComplSup`, `PaperLib.Semiframe.elemCompatComplSup`,
   `PaperLib.Semiframe.abstractCommunity`) with universal supremum characterizations, and
   quasiregular, weakly regular, and regular semifilters
   (`PaperLib.Semiframe.IsQuasiregularSet`, `PaperLib.Semiframe.IsWeaklyRegularSet`,
   `PaperLib.Semiframe.IsRegularSet`,
   `PaperLib.Semiframe.IsSemifilter.isRegularSet_iff_weaklyRegular_and_stronglyCompat`).
5. **Straddling relation and powerset benchmarks**: the straddling relation
   (`PaperLib.Semiframe.Straddles`) recovering compatibility and order on non-bottom elements,
   together with concrete positive principal-point regular witnesses and negative maximal-nonprime
   separation on powerset semiframes.

## Main definitions

- `PaperLib.Semiframe.IsPrimeSet`, `PaperLib.Semiframe.IsCompletelyPrimeSet`,
  `PaperLib.Semiframe.IsCompatSet`, `PaperLib.Semiframe.IsSemifilter`,
  `PaperLib.Semiframe.IsMaximalSemifilter`, `PaperLib.Semiframe.IsAbstractPoint`,
  `PaperLib.Semiframe.AbstractPoint`
- `PaperLib.Semiframe.openSet`, `PaperLib.Semiframe.IsSpatial`,
  `PaperLib.SemiframeHom.comapPoint`
- `PaperLib.Semiframe.CompatElemSet`, `PaperLib.Semiframe.CompatSets`,
  `PaperLib.Semiframe.IsTransitiveElem`, `PaperLib.Semiframe.compatSys`,
  `PaperLib.Semiframe.setCompatSys`
- `PaperLib.Semiframe.IsStronglyCompatSet`, `PaperLib.Semiframe.IsStronglyCompat`,
  `PaperLib.Semiframe.complSup`, `PaperLib.Semiframe.compatComplSup`,
  `PaperLib.Semiframe.elemCompatComplSup`, `PaperLib.Semiframe.abstractCommunity`,
  `PaperLib.Semiframe.IsQuasiregularSet`, `PaperLib.Semiframe.IsWeaklyRegularSet`,
  `PaperLib.Semiframe.IsRegularSet`, `PaperLib.Semiframe.Straddles`

## Main results

- `PaperLib.Semiframe.isPrimeSet_iff_isCompletelyPrimeSet_of_finite`,
  `PaperLib.Semiframe.isSemifilter_sUnion_chain`,
  `PaperLib.Semiframe.IsSemifilter.exists_maximal`
- `PaperLib.Semiframe.openSet_sSup`, `PaperLib.Semiframe.forall_mem_openSet_iff_eq`,
  `PaperLib.Semiframe.IsSpatial.le_iff_openSet_subset`,
  `PaperLib.Semiframe.IsSpatial.compat_iff_openSet_inter_nonempty`,
  `PaperLib.Semiframe.IsSpatial.openSet_injective`
- `PaperLib.Semiframe.isTransitiveElem_tfae`,
  `PaperLib.Semiframe.isMaximalSemifilter_iff_forall_compatElemSet`,
  `PaperLib.Semiframe.isMaximalSemifilter_tfae`
- `PaperLib.Semiframe.isStronglyCompatSet_tfae_of_bot_not_mem`,
  `PaperLib.Semiframe.IsSemifilter.isStronglyCompatSet_tfae`,
  `PaperLib.Semiframe.abstractCommunity_eq_sSup`,
  `PaperLib.Semiframe.le_abstractCommunity_iff`,
  `PaperLib.Semiframe.IsSemifilter.isRegularSet_iff_weaklyRegular_and_stronglyCompat`
- `PaperLib.Semiframe.compat_iff_eq_or_straddles`,
  `PaperLib.Semiframe.le_iff_eq_or_straddles_and_not_straddles`,
  `PaperLib.Semiframe.isRegularSet_compatSys_singleton_powerset`,
  `PaperLib.Semiframe.exists_maximalSemifilter_sInf_eq_bot_not_isPrimeSet`

## References

- M. J. Gabbay, *Semiframes: the algebra of semitopologies and actionable coalitions*, Mathematical
  Structures in Computer Science **36** (2026), DOI `10.1017/s096012952510042x`.
- J. Picado and A. Pultr, *Frames and Locales: Topology without points*, Frontiers in Mathematics,
  Birkhäuser, 2012, DOI `10.1007/978-3-0348-0154-6`.
- P. T. Johnstone, *Stone Spaces*, Cambridge Studies in Advanced Mathematics **3**, Cambridge
  University Press, 1982, ISBN `0-521-23893-5`.
-/

public section

namespace PaperLib

namespace Semiframe

/-! ### Semifilters, maximal semifilters, and abstract points -/

section Semifilters

variable {α : Type*} [Semiframe α]

/-- A subset `F` of a semiframe is **prime** if `x ⊔ y ∈ F` implies `x ∈ F ∨ y ∈ F` for all
`x, y : α`. -/
@[expose] def IsPrimeSet (F : Set α) : Prop := ∀ x y : α, x ⊔ y ∈ F → x ∈ F ∨ y ∈ F

/-- Unfolding characterization of `PaperLib.Semiframe.IsPrimeSet`. -/
theorem isPrimeSet_def {F : Set α} :
    IsPrimeSet F ↔ ∀ x y : α, x ⊔ y ∈ F → x ∈ F ∨ y ∈ F := Iff.rfl

/-- Elimination rule for `PaperLib.Semiframe.IsPrimeSet`. -/
theorem IsPrimeSet.mem_or_mem {F : Set α} (hF : IsPrimeSet F) {x y : α} (h : x ⊔ y ∈ F) :
    x ∈ F ∨ y ∈ F := hF x y h

/-- A subset `F` of a semiframe is **completely prime** if `sSup S ∈ F` implies `∃ s ∈ S, s ∈ F`
for every (possibly empty) subset `S : Set α`. -/
@[expose] def IsCompletelyPrimeSet (F : Set α) : Prop := ∀ S : Set α, sSup S ∈ F → ∃ s ∈ S, s ∈ F

/-- Unfolding characterization of `PaperLib.Semiframe.IsCompletelyPrimeSet`. -/
theorem isCompletelyPrimeSet_def {F : Set α} :
    IsCompletelyPrimeSet F ↔ ∀ S : Set α, sSup S ∈ F → ∃ s ∈ S, s ∈ F := Iff.rfl

/-- Elimination rule for `PaperLib.Semiframe.IsCompletelyPrimeSet`. -/
theorem IsCompletelyPrimeSet.exists_mem {F : Set α} (hF : IsCompletelyPrimeSet F) {S : Set α}
    (h : sSup S ∈ F) : ∃ s ∈ S, s ∈ F := hF S h

/-- Every completely prime subset omits `⊥`. -/
theorem IsCompletelyPrimeSet.bot_not_mem {F : Set α} (hF : IsCompletelyPrimeSet F) : ⊥ ∉ F := by
  intro hbot; rw [← sSup_empty] at hbot; obtain ⟨_, hs, _⟩ := hF ∅ hbot; exact hs

/-- Every completely prime subset is prime. -/
theorem IsCompletelyPrimeSet.isPrimeSet {F : Set α} (hF : IsCompletelyPrimeSet F) :
    IsPrimeSet F := by
  intro x y hxy; rw [← sSup_pair] at hxy; obtain ⟨s, hs, hsF⟩ := hF {x, y} hxy
  rcases hs with rfl | rfl
  · exact Or.inl hsF
  · exact Or.inr hsF

/-- A subset `F` of a semiframe is **compatible** (pairwise compatible) if any two elements of `F`
are compatible. -/
@[expose] def IsCompatSet (F : Set α) : Prop := ∀ x ∈ F, ∀ y ∈ F, Semiframe.compat x y

/-- Unfolding characterization of `PaperLib.Semiframe.IsCompatSet`. -/
theorem isCompatSet_def {F : Set α} :
    IsCompatSet F ↔ ∀ x ∈ F, ∀ y ∈ F, Semiframe.compat x y := Iff.rfl

/-- Pairwise compatibility of two elements in a compatible set. -/
theorem IsCompatSet.compat {F : Set α} (hF : IsCompatSet F) {x y : α} (hx : x ∈ F) (hy : y ∈ F) :
    Semiframe.compat x y := hF x hx y hy

/-- Subsets of compatible sets are compatible. -/
theorem IsCompatSet.mono {F₁ F₂ : Set α} (h : F₁ ⊆ F₂) (hF₂ : IsCompatSet F₂) : IsCompatSet F₁ :=
  fun x hx y hy ↦ hF₂ x (h hx) y (h hy)

/-- No compatible subset of a semiframe contains `⊥`. -/
theorem IsCompatSet.bot_not_mem {F : Set α} (hF : IsCompatSet F) : ⊥ ∉ F :=
  fun hbot ↦ not_compat_bot_bot (hF ⊥ hbot ⊥ hbot)

/-- A **semifilter** in a semiframe is a nonempty, upward-closed, pairwise-compatible subset. -/
@[expose] def IsSemifilter (F : Set α) : Prop := F.Nonempty ∧ IsUpperSet F ∧ IsCompatSet F

/-- Unfolding characterization of `PaperLib.Semiframe.IsSemifilter`. -/
theorem isSemifilter_def {F : Set α} :
    IsSemifilter F ↔ F.Nonempty ∧ IsUpperSet F ∧ IsCompatSet F := Iff.rfl

/-- Every semifilter is nonempty. -/
theorem IsSemifilter.nonempty {F : Set α} (hF : IsSemifilter F) : F.Nonempty := hF.1

/-- Every semifilter is an upper set. -/
theorem IsSemifilter.isUpperSet {F : Set α} (hF : IsSemifilter F) : IsUpperSet F := hF.2.1

/-- Every semifilter is pairwise compatible. -/
theorem IsSemifilter.isCompatSet {F : Set α} (hF : IsSemifilter F) : IsCompatSet F := hF.2.2

/-- Upward closure of a semifilter. -/
theorem IsSemifilter.mem_of_le {F : Set α} (hF : IsSemifilter F) {x y : α}
    (hx : x ∈ F) (hxy : x ≤ y) : y ∈ F := hF.isUpperSet hxy hx

/-- Any two elements of a semifilter are compatible. -/
theorem IsSemifilter.compat {F : Set α} (hF : IsSemifilter F) {x y : α}
    (hx : x ∈ F) (hy : y ∈ F) : Semiframe.compat x y := hF.isCompatSet x hx y hy

/-- Every semifilter contains `⊤`. -/
theorem IsSemifilter.top_mem {F : Set α} (hF : IsSemifilter F) : ⊤ ∈ F := by
  obtain ⟨x, hx⟩ := hF.nonempty
  exact hF.mem_of_le hx le_top

/-- Every semifilter omits `⊥`. -/
theorem IsSemifilter.bot_not_mem {F : Set α} (hF : IsSemifilter F) : ⊥ ∉ F :=
  hF.isCompatSet.bot_not_mem

/-- Every element of a semifilter is distinct from `⊥`. -/
theorem IsSemifilter.ne_bot_of_mem {F : Set α} (hF : IsSemifilter F) {x : α} (hx : x ∈ F) :
    x ≠ ⊥ := fun h ↦ hF.bot_not_mem (h ▸ hx)

/-- A subset `F` is a semifilter if and only if `⊤ ∈ F`, `F` is an upper set, and `F` is pairwise
compatible. -/
theorem isSemifilter_iff_top_mem {F : Set α} :
    IsSemifilter F ↔ ⊤ ∈ F ∧ IsUpperSet F ∧ IsCompatSet F :=
  ⟨fun hF ↦ ⟨hF.top_mem, hF.isUpperSet, hF.isCompatSet⟩,
    fun ⟨htop, hup, hcompat⟩ ↦ ⟨⟨⊤, htop⟩, hup, hcompat⟩⟩

/-- The principal upper set `Set.Ici x` is a semifilter if and only if `x ≠ ⊥`. -/
theorem isSemifilter_Ici_iff {x : α} : IsSemifilter (Set.Ici x) ↔ x ≠ ⊥ :=
  ⟨fun hF hx ↦ hF.bot_not_mem (hx ▸ Set.self_mem_Ici),
    fun hx ↦ ⟨⟨x, Set.self_mem_Ici⟩, IsUpperSet.Ici x,
      fun _ hy _ hz ↦ compat_of_ne_bot_le hx hy hz⟩⟩

/-- A semifilter `F` is **maximal** if no strictly larger semifilter contains `F`. -/
@[expose] def IsMaximalSemifilter (F : Set α) : Prop :=
  IsSemifilter F ∧ ∀ F', IsSemifilter F' → F ⊆ F' → F' = F

/-- Unfolding characterization of `PaperLib.Semiframe.IsMaximalSemifilter`. -/
theorem isMaximalSemifilter_def {F : Set α} :
    IsMaximalSemifilter F ↔ IsSemifilter F ∧ ∀ F', IsSemifilter F' → F ⊆ F' → F' = F := Iff.rfl

/-- Every maximal semifilter is a semifilter. -/
theorem IsMaximalSemifilter.isSemifilter {F : Set α} (hF : IsMaximalSemifilter F) :
    IsSemifilter F := hF.1

/-- Maximality elimination for `PaperLib.Semiframe.IsMaximalSemifilter`. -/
theorem IsMaximalSemifilter.eq_of_subset {F F' : Set α} (hF : IsMaximalSemifilter F)
    (hF' : IsSemifilter F') (hsub : F ⊆ F') : F' = F := hF.2 F' hF' hsub

/-- An **abstract point** of a semiframe is a completely prime semifilter. -/
@[expose] def IsAbstractPoint (P : Set α) : Prop := IsSemifilter P ∧ IsCompletelyPrimeSet P

/-- Unfolding characterization of `PaperLib.Semiframe.IsAbstractPoint`. -/
theorem isAbstractPoint_def {P : Set α} :
    IsAbstractPoint P ↔ IsSemifilter P ∧ IsCompletelyPrimeSet P := Iff.rfl

/-- Underlying semifilter property of an abstract point. -/
theorem IsAbstractPoint.isSemifilter {P : Set α} (hP : IsAbstractPoint P) : IsSemifilter P := hP.1

/-- Complete primality of an abstract point. -/
theorem IsAbstractPoint.isCompletelyPrimeSet {P : Set α} (hP : IsAbstractPoint P) :
    IsCompletelyPrimeSet P := hP.2

/-- Membership of an arbitrary supremum in an abstract point distributes as an existential. -/
theorem IsAbstractPoint.sSup_mem_iff {P : Set α} (hP : IsAbstractPoint P) {S : Set α} :
    sSup S ∈ P ↔ ∃ s ∈ S, s ∈ P :=
  ⟨fun h ↦ hP.isCompletelyPrimeSet S h,
    fun ⟨_, hsS, hsP⟩ ↦ hP.isSemifilter.mem_of_le hsP (le_sSup hsS)⟩

variable (α) in
/-- Bundled **abstract point** (completely prime semifilter) of a semiframe `α`. -/
structure AbstractPoint where
  /-- Underlying completely prime semifilter of `α`. -/
  carrier : Set α
  /-- Proof that `carrier` is an abstract point of `α`. -/
  isAbstractPoint : IsAbstractPoint carrier

namespace AbstractPoint

/-- `SetLike` instance viewing an `AbstractPoint α` as a subset of `α`. -/
instance instSetLike : SetLike (AbstractPoint α) α where
  coe P := P.carrier
  coe_injective P₁ P₂ h := by cases P₁; cases P₂; congr

/-- Underlying `carrier` field normalizes to the `SetLike` coercion. -/
@[simp] theorem coe_carrier (P : AbstractPoint α) : P.carrier = (P : Set α) := rfl

/-- Coercing `AbstractPoint.mk s hs` to `Set α` returns `s`. -/
@[simp] theorem coe_mk (s : Set α) (hs : IsAbstractPoint s) :
    ((⟨s, hs⟩ : AbstractPoint α) : Set α) = s := rfl

/-- Membership in `AbstractPoint.mk s hs` reduces to membership in `s`. -/
@[simp] theorem mem_mk {s : Set α} {hs : IsAbstractPoint s} {x : α} :
    x ∈ (⟨s, hs⟩ : AbstractPoint α) ↔ x ∈ s := Iff.rfl

/-- Extensionality for abstract points: equality holds iff membership agrees on all elements. -/
@[ext] theorem ext {P₁ P₂ : AbstractPoint α} (h : ∀ x : α, x ∈ P₁ ↔ x ∈ P₂) : P₁ = P₂ :=
  SetLike.ext h

/-- The underlying set of `P : AbstractPoint α` satisfies `IsAbstractPoint`. -/
theorem coe_isAbstractPoint (P : AbstractPoint α) : IsAbstractPoint (P : Set α) :=
  P.isAbstractPoint

/-- The underlying set of `P : AbstractPoint α` is a semifilter. -/
theorem isSemifilter (P : AbstractPoint α) : IsSemifilter (P : Set α) :=
  P.isAbstractPoint.isSemifilter

/-- The underlying set of `P : AbstractPoint α` is completely prime. -/
theorem isCompletelyPrimeSet (P : AbstractPoint α) : IsCompletelyPrimeSet (P : Set α) :=
  P.isAbstractPoint.isCompletelyPrimeSet

/-- The underlying set of `P : AbstractPoint α` is upward closed. -/
theorem isUpperSet (P : AbstractPoint α) : IsUpperSet (P : Set α) := P.isSemifilter.isUpperSet

/-- The underlying set of `P : AbstractPoint α` is pairwise compatible. -/
theorem isCompatSet (P : AbstractPoint α) : IsCompatSet (P : Set α) := P.isSemifilter.isCompatSet

/-- Every abstract point contains `⊤`. -/
@[simp] theorem top_mem (P : AbstractPoint α) : (⊤ : α) ∈ P := P.isSemifilter.top_mem

/-- No abstract point contains `⊥`. -/
@[simp] theorem bot_not_mem (P : AbstractPoint α) : (⊥ : α) ∉ P := P.isSemifilter.bot_not_mem

/-- Upward closure of membership in an abstract point. -/
theorem mem_of_le (P : AbstractPoint α) {x y : α} (hx : x ∈ P) (hxy : x ≤ y) : y ∈ P :=
  P.isSemifilter.mem_of_le hx hxy

/-- Any two elements belonging to a common abstract point are compatible. -/
theorem compat (P : AbstractPoint α) {x y : α} (hx : x ∈ P) (hy : y ∈ P) :
    Semiframe.compat x y := P.isSemifilter.compat hx hy

/-- An arbitrary supremum belongs to an abstract point iff at least one member does. -/
theorem sSup_mem_iff (P : AbstractPoint α) {S : Set α} :
    sSup S ∈ P ↔ ∃ s ∈ S, s ∈ P := P.isAbstractPoint.sSup_mem_iff

/-- A binary join belongs to an abstract point iff one of the summands does. -/
@[simp] theorem sup_mem_iff (P : AbstractPoint α) {x y : α} :
    x ⊔ y ∈ P ↔ x ∈ P ∨ y ∈ P := by rw [← sSup_pair, P.sSup_mem_iff]; simp

/-- An indexed supremum belongs to an abstract point iff some indexed term does. -/
theorem iSup_mem_iff {ι : Sort*} (P : AbstractPoint α) {f : ι → α} :
    ⨆ i, f i ∈ P ↔ ∃ i, f i ∈ P := by rw [← sSup_range, P.sSup_mem_iff]; simp

/-- A subsingleton semiframe has `⊤ = ⊥` and therefore admits no abstract points. -/
instance instIsEmptyOfSubsingleton [Subsingleton α] : IsEmpty (AbstractPoint α) :=
  ⟨fun P ↦ P.bot_not_mem (Subsingleton.elim (⊤ : α) ⊥ ▸ P.top_mem)⟩

end AbstractPoint

/-- On a finite semiframe, a semifilter is prime if and only if it is completely prime. -/
theorem isPrimeSet_iff_isCompletelyPrimeSet_of_finite [Finite α] {F : Set α}
    (hF : IsSemifilter F) : IsPrimeSet F ↔ IsCompletelyPrimeSet F := by
  refine ⟨fun hprime S hsSup ↦ ?_, IsCompletelyPrimeSet.isPrimeSet⟩
  induction S, S.toFinite using Set.Finite.induction_on with
  | empty =>
    rw [sSup_empty] at hsSup
    exact (hF.bot_not_mem hsSup).elim
  | @insert a t _ _ ih =>
    rw [sSup_insert] at hsSup
    rcases hprime a (sSup t) hsSup with ha | ht
    · exact ⟨a, Set.mem_insert a t, ha⟩
    · obtain ⟨s, hst, hsF⟩ := ih ht
      exact ⟨s, Set.mem_insert_of_mem a hst, hsF⟩

/-- The union of any nonempty directed family of semifilters is a semifilter. -/
theorem isSemifilter_sUnion_directedOn {C : Set (Set α)} (hdir : DirectedOn (· ⊆ ·) C)
    (hne : C.Nonempty) (hSF : ∀ F ∈ C, IsSemifilter F) : IsSemifilter (⋃₀ C) := by
  obtain ⟨F₀, hF₀⟩ := hne
  obtain ⟨x₀, hx₀⟩ := (hSF F₀ hF₀).nonempty
  refine ⟨⟨x₀, F₀, hF₀, hx₀⟩, fun _ _ hxy ⟨F, hFC, hxF⟩ ↦ ⟨F, hFC, (hSF F hFC).mem_of_le hxF hxy⟩,
    fun _ ⟨F₁, hF₁C, hxF₁⟩ _ ⟨F₂, hF₂C, hyF₂⟩ ↦ ?_⟩
  obtain ⟨F₃, hF₃C, h₁₃, h₂₃⟩ := hdir F₁ hF₁C F₂ hF₂C
  exact (hSF F₃ hF₃C).compat (h₁₃ hxF₁) (h₂₃ hyF₂)

/-- The union of any nonempty chain of semifilters is a semifilter. -/
theorem isSemifilter_sUnion_chain {C : Set (Set α)} (hC : IsChain (· ⊆ ·) C)
    (hne : C.Nonempty) (hSF : ∀ F ∈ C, IsSemifilter F) : IsSemifilter (⋃₀ C) :=
  isSemifilter_sUnion_directedOn hC.directedOn hne hSF

/-- Zorn extension for semifilters: every semifilter is contained in a maximal semifilter. -/
theorem IsSemifilter.exists_maximal {F : Set α} (hF : IsSemifilter F) :
    ∃ M : Set α, IsMaximalSemifilter M ∧ F ⊆ M := by
  obtain ⟨M, hFM, hM⟩ := zorn_subset_nonempty {G : Set α | IsSemifilter G}
    (fun c hc hchain hne ↦ ⟨⋃₀ c, isSemifilter_sUnion_chain hchain hne hc,
      fun _ ↦ Set.subset_sUnion_of_mem⟩) F hF
  exact ⟨M, ⟨hM.prop, fun F' hF' hMF' ↦ (hM.eq_of_subset hF' hMF').symm⟩, hFM⟩

end Semifilters

/-! ### Open-point sets, spatiality, and contravariant pullback -/

section Spatial

variable {α : Type*} [Semiframe α]

/-- The **open-point set** `Op(x)` of an element `x : α`, consisting of all abstract points of `α`
containing `x`. -/
@[expose] def openSet (x : α) : Set (AbstractPoint α) := {P | x ∈ P}

/-- Unfolding characterization of `PaperLib.Semiframe.openSet`. -/
theorem openSet_def (x : α) : openSet x = {P | x ∈ P} := rfl

/-- An abstract point `P` belongs to `openSet x` iff `x ∈ P`. -/
@[simp, grind =] theorem mem_openSet {x : α} {P : AbstractPoint α} :
    P ∈ openSet x ↔ x ∈ P := Iff.rfl

/-- `openSet` commutes with arbitrary suprema. -/
theorem openSet_sSup (S : Set α) : openSet (sSup S) = ⋃ s ∈ S, openSet s := by
  ext P; simp [P.sSup_mem_iff]

/-- `openSet` commutes with indexed suprema. -/
theorem openSet_iSup {ι : Sort*} (f : ι → α) : openSet (⨆ i, f i) = ⋃ i, openSet (f i) := by
  ext P; simp [P.iSup_mem_iff]

/-- `openSet` commutes with binary joins. -/
theorem openSet_sup (x y : α) : openSet (x ⊔ y) = openSet x ∪ openSet y := by ext P; simp

/-- `openSet` is monotone with respect to `≤` and `⊆`. -/
theorem openSet_mono : Monotone (openSet : α → Set (AbstractPoint α)) :=
  fun _ _ hxy P hP ↦ P.mem_of_le hP hxy

/-- Nonempty intersection of open-point sets witnesses compatibility in `α`. -/
theorem compat_of_openSet_inter_nonempty {x y : α} (h : (openSet x ∩ openSet y).Nonempty) :
    compat x y := by obtain ⟨P, hxP, hyP⟩ := h; exact P.compat hxP hyP

/-- The open-point set of `⊤` is the entire space of abstract points. -/
@[simp] theorem openSet_top : openSet (⊤ : α) = Set.univ := by ext P; simp

/-- The open-point set of `⊥` is empty. -/
@[simp] theorem openSet_bot : openSet (⊥ : α) = ∅ := by ext P; simp

/-- $T_0$ separation of abstract points: two abstract points belong to the same open-point sets if
and only if they are equal. -/
theorem forall_mem_openSet_iff_eq {P₁ P₂ : AbstractPoint α} :
    (∀ x : α, P₁ ∈ openSet x ↔ P₂ ∈ openSet x) ↔ P₁ = P₂ :=
  ⟨fun h ↦ AbstractPoint.ext h, fun h _ ↦ by rw [h]⟩

variable (α) in
/-- A semiframe `α` is **spatial** if inclusion of open-point sets reflects the order and
compatibility of elements is witnessed by a common abstract point. -/
@[expose] def IsSpatial : Prop :=
  (∀ x y : α, openSet x ⊆ openSet y → x ≤ y) ∧
    (∀ x y : α, Semiframe.compat x y → (openSet x ∩ openSet y).Nonempty)

/-- Unfolding characterization of `PaperLib.Semiframe.IsSpatial`. -/
theorem isSpatial_def :
    IsSpatial α ↔ (∀ x y : α, openSet x ⊆ openSet y → x ≤ y) ∧
      (∀ x y : α, Semiframe.compat x y → (openSet x ∩ openSet y).Nonempty) := Iff.rfl

/-- Order reflection of `openSet` in a spatial semiframe. -/
theorem IsSpatial.le_of_openSet_subset (h : IsSpatial α) {x y : α}
    (hsub : openSet x ⊆ openSet y) : x ≤ y := h.1 x y hsub

/-- Common-point witness for compatible elements in a spatial semiframe. -/
theorem IsSpatial.openSet_inter_nonempty_of_compat (h : IsSpatial α) {x y : α}
    (hxy : compat x y) : (openSet x ∩ openSet y).Nonempty := h.2 x y hxy

/-- In a spatial semiframe, `x ≤ y` holds iff `openSet x ⊆ openSet y`. -/
theorem IsSpatial.le_iff_openSet_subset (h : IsSpatial α) {x y : α} :
    x ≤ y ↔ openSet x ⊆ openSet y := ⟨fun hxy ↦ openSet_mono hxy, h.le_of_openSet_subset⟩

/-- In a spatial semiframe, `compat x y` holds iff `openSet x ∩ openSet y` is nonempty. -/
theorem IsSpatial.compat_iff_openSet_inter_nonempty (h : IsSpatial α) {x y : α} :
    compat x y ↔ (openSet x ∩ openSet y).Nonempty :=
  ⟨h.openSet_inter_nonempty_of_compat, compat_of_openSet_inter_nonempty⟩

/-- In a spatial semiframe, `x = y` holds iff `openSet x = openSet y`. -/
theorem IsSpatial.eq_iff_openSet_eq (h : IsSpatial α) {x y : α} :
    x = y ↔ openSet x = openSet y :=
  ⟨fun hxy ↦ hxy ▸ rfl, fun heq ↦ le_antisymm (h.le_of_openSet_subset heq.subset)
    (h.le_of_openSet_subset heq.symm.subset)⟩

/-- In a spatial semiframe, `openSet` is injective. -/
theorem IsSpatial.openSet_injective (h : IsSpatial α) :
    Function.Injective (openSet : α → Set (AbstractPoint α)) :=
  fun _ _ heq ↦ h.eq_iff_openSet_eq.mpr heq

end Spatial

section Preimage

variable {α β : Type*} [Semiframe α] [Semiframe β]

/-- Preimage of a semifilter along a semiframe homomorphism is a semifilter. -/
theorem IsSemifilter.preimage (g : SemiframeHom α β) {F : Set β} (hF : IsSemifilter F) :
    IsSemifilter (g ⁻¹' F) := by
  refine ⟨⟨⊤, ?_⟩, hF.isUpperSet.preimage g.monotone,
    fun _ hx _ hy ↦ g.compat_of_map (hF.compat hx hy)⟩
  change g ⊤ ∈ F; rw [g.map_top]; exact hF.top_mem

/-- Preimage of a completely prime set along a semiframe homomorphism is completely prime. -/
theorem IsCompletelyPrimeSet.preimage (g : SemiframeHom α β) {F : Set β}
    (hF : IsCompletelyPrimeSet F) : IsCompletelyPrimeSet (g ⁻¹' F) := by
  intro S hsSup; change g (sSup S) ∈ F at hsSup; rw [g.map_sSup] at hsSup
  obtain ⟨_, ⟨s, hsS, rfl⟩, hgsF⟩ := hF (g '' S) hsSup
  exact ⟨s, hsS, hgsF⟩

/-- Preimage of an abstract point along a semiframe homomorphism is an abstract point. -/
theorem IsAbstractPoint.preimage (g : SemiframeHom α β) {P : Set β} (hP : IsAbstractPoint P) :
    IsAbstractPoint (g ⁻¹' P) := ⟨hP.isSemifilter.preimage g, hP.isCompletelyPrimeSet.preimage g⟩

end Preimage

end Semiframe

namespace SemiframeHom

section ComapPoint

variable {α β γ : Type*} [Semiframe α] [Semiframe β] [Semiframe γ]

/-- Contravariant action `g° : AbstractPoint β → AbstractPoint α` pulling back an abstract point
along a semiframe homomorphism `g : PaperLib.SemiframeHom α β`. -/
@[expose] def comapPoint (g : SemiframeHom α β) (P : Semiframe.AbstractPoint β) :
    Semiframe.AbstractPoint α := ⟨g ⁻¹' (P : Set β), P.coe_isAbstractPoint.preimage g⟩

/-- Unfolding characterization of `PaperLib.SemiframeHom.comapPoint`. -/
theorem comapPoint_def (g : SemiframeHom α β) (P : Semiframe.AbstractPoint β) :
    g.comapPoint P = ⟨g ⁻¹' (P : Set β), P.coe_isAbstractPoint.preimage g⟩ := rfl

/-- Underlying carrier set of `g.comapPoint P` is `g ⁻¹' P`. -/
@[simp, grind =] theorem coe_comapPoint (g : SemiframeHom α β) (P : Semiframe.AbstractPoint β) :
    (g.comapPoint P : Set α) = g ⁻¹' (P : Set β) := rfl

/-- Membership criterion for `g.comapPoint P`. -/
@[simp, grind =] theorem mem_comapPoint (g : SemiframeHom α β) (P : Semiframe.AbstractPoint β)
    (x : α) : x ∈ g.comapPoint P ↔ g x ∈ P := Iff.rfl

/-- Preimage of `openSet x` under `g.comapPoint` equals `openSet (g x)`. -/
theorem comapPoint_preimage_openSet (g : SemiframeHom α β) (x : α) :
    g.comapPoint ⁻¹' Semiframe.openSet x = Semiframe.openSet (g x) := rfl

/-- Functorial identity law `(PaperLib.SemiframeHom.id α).comapPoint = id`. -/
@[simp] theorem comapPoint_id : (SemiframeHom.id α).comapPoint = id := by ext P x; rfl

/-- Contravariant composition law `(h.comp g).comapPoint = g.comapPoint ∘ h.comapPoint`. -/
theorem comapPoint_comp (h : SemiframeHom β γ) (g : SemiframeHom α β) :
    (h.comp g).comapPoint = g.comapPoint ∘ h.comapPoint := by ext P x; rfl

/-- Pointwise contravariant composition law for `PaperLib.SemiframeHom.comapPoint`. -/
@[simp] theorem comapPoint_comp_apply (h : SemiframeHom β γ) (g : SemiframeHom α β)
    (P : Semiframe.AbstractPoint γ) :
    (h.comp g).comapPoint P = g.comapPoint (h.comapPoint P) := by ext x; rfl

end ComapPoint

end SemiframeHom

namespace Semiframe

/-! ### Transitive elements and compatibility systems -/

section CompatibilitySystems

variable {α : Type*} [Semiframe α]

/-- An element `x : α` is compatible with a subset `Y : Set α` (`x * Y`) if `compat x y` holds for
every `y ∈ Y`. -/
@[expose] def CompatElemSet (x : α) (Y : Set α) : Prop := ∀ y ∈ Y, Semiframe.compat x y

/-- Unfolding characterization of `PaperLib.Semiframe.CompatElemSet`. -/
theorem compatElemSet_def (x : α) (Y : Set α) :
    CompatElemSet x Y ↔ ∀ y ∈ Y, Semiframe.compat x y := Iff.rfl

/-- Every element is vacuously compatible with the empty set. -/
@[simp] theorem compatElemSet_empty (x : α) : CompatElemSet x ∅ := fun _ hy ↦ hy.elim

/-- Compatibility with a singleton `{y}` reduces to `compat x y`. -/
@[simp] theorem compatElemSet_singleton {x y : α} :
    CompatElemSet x {y} ↔ compat x y := by simp [CompatElemSet]

/-- Upward monotonicity of `CompatElemSet` in its first argument. -/
theorem CompatElemSet.mono_left {x x' : α} {Y : Set α} (h : CompatElemSet x Y) (hxx' : x ≤ x') :
    CompatElemSet x' Y := fun y hy ↦ compat_mono_left (h y hy) hxx'

/-- Antitonicity of `CompatElemSet` in its second argument. -/
theorem CompatElemSet.anti_right {x : α} {Y₁ Y₂ : Set α} (hsub : Y₁ ⊆ Y₂)
    (h : CompatElemSet x Y₂) : CompatElemSet x Y₁ := fun y hy ↦ h y (hsub hy)

/-- Two subsets `X, Y : Set α` are mutually compatible (`X * Y`) if `compat x y` holds for all
`x ∈ X` and `y ∈ Y`. -/
@[expose] def CompatSets (X Y : Set α) : Prop := ∀ x ∈ X, ∀ y ∈ Y, Semiframe.compat x y

/-- Unfolding characterization of `PaperLib.Semiframe.CompatSets`. -/
theorem compatSets_def (X Y : Set α) :
    CompatSets X Y ↔ ∀ x ∈ X, ∀ y ∈ Y, Semiframe.compat x y := Iff.rfl

/-- Symmetry of `PaperLib.Semiframe.CompatSets`. -/
theorem compatSets_comm {X Y : Set α} : CompatSets X Y ↔ CompatSets Y X :=
  ⟨fun h y hy x hx ↦ compat_symm (h x hx y hy), fun h x hx y hy ↦ compat_symm (h y hy x hx)⟩

/-- Self-compatibility `CompatSets F F` coincides with `IsCompatSet F`. -/
theorem compatSets_self_iff {F : Set α} : CompatSets F F ↔ IsCompatSet F := Iff.rfl

/-- `CompatSets X Y` holds iff every `x ∈ X` satisfies `CompatElemSet x Y`. -/
theorem compatSets_iff_forall_compatElemSet {X Y : Set α} :
    CompatSets X Y ↔ ∀ x ∈ X, CompatElemSet x Y := Iff.rfl

/-- An element `x : α` of a semiframe is **transitive** if `x ≠ ⊥` and compatibility through `x`
is transitive (`compat y x → compat x z → compat y z`). -/
@[expose] def IsTransitiveElem (x : α) : Prop :=
  x ≠ ⊥ ∧ ∀ y z : α, Semiframe.compat y x → Semiframe.compat x z → Semiframe.compat y z

/-- Unfolding characterization of `PaperLib.Semiframe.IsTransitiveElem`. -/
theorem isTransitiveElem_def {x : α} :
    IsTransitiveElem x ↔
      x ≠ ⊥ ∧ ∀ y z : α, Semiframe.compat y x → Semiframe.compat x z → Semiframe.compat y z :=
  Iff.rfl

/-- Every transitive element is non-bottom. -/
theorem IsTransitiveElem.ne_bot {x : α} (hx : IsTransitiveElem x) : x ≠ ⊥ := hx.1

/-- Transitivity of compatibility across a transitive element. -/
theorem IsTransitiveElem.compat_trans {x y z : α} (hx : IsTransitiveElem x)
    (hyx : compat y x) (hxz : compat x z) : compat y z := hx.2 y z hyx hxz

/-- `⊥` is never a transitive element. -/
@[simp] theorem not_isTransitiveElem_bot : ¬ IsTransitiveElem (⊥ : α) := fun h ↦ h.ne_bot rfl

/-- The **compatibility system** `x^*` of an element `x : α`, consisting of all elements `y : α`
compatible with `x`. -/
@[expose] def compatSys (x : α) : Set α := {y | Semiframe.compat y x}

/-- Unfolding characterization of `PaperLib.Semiframe.compatSys`. -/
theorem compatSys_def (x : α) : compatSys x = {y | Semiframe.compat y x} := rfl

/-- Membership in `compatSys x` holds iff `compat y x`. -/
@[simp, grind =] theorem mem_compatSys {x y : α} : y ∈ compatSys x ↔ compat y x := Iff.rfl

/-- The compatibility system of `⊥` is empty. -/
@[simp] theorem compatSys_bot : compatSys (⊥ : α) = ∅ := by ext y; simp

/-- For every `x : α`, `compatSys x` is an upper set. -/
theorem isUpperSet_compatSys (x : α) : IsUpperSet (compatSys x) :=
  fun _ _ hyz hy ↦ compat_mono_left hy hyz

/-- An element belongs to its own compatibility system iff it is non-bottom. -/
theorem self_mem_compatSys_iff {x : α} : x ∈ compatSys x ↔ x ≠ ⊥ := compat_self_iff

/-- Monotonicity of `compatSys` with respect to `≤` and `⊆`. -/
theorem compatSys_mono : Monotone (compatSys : α → Set α) :=
  fun _ _ hxy _ hy ↦ compat_mono_right hy hxy

/-- Compatibility systems distribute over arbitrary suprema as set unions. -/
theorem compatSys_sSup (S : Set α) : compatSys (sSup S) = ⋃ s ∈ S, compatSys s := by
  ext y; simp [compat_sSup_iff]

/-- Compatibility systems distribute over indexed suprema. -/
theorem compatSys_iSup {ι : Sort*} (f : ι → α) : compatSys (⨆ i, f i) = ⋃ i, compatSys (f i) := by
  ext y; simp [compat_iSup_iff]

/-- Compatibility systems distribute over binary joins. -/
theorem compatSys_sup (x y : α) : compatSys (x ⊔ y) = compatSys x ∪ compatSys y := by
  ext z; simp [compat_sup_iff]

/-- For a transitive element `x`, compatibility `compat y x` is equivalent to compatibility with
the entire compatibility system `compatSys x`. -/
theorem IsTransitiveElem.compat_iff_compatElemSet_compatSys {x y : α} (hx : IsTransitiveElem x) :
    compat y x ↔ CompatElemSet y (compatSys x) :=
  ⟨fun hyx _ hzx ↦ hx.compat_trans hyx (compat_symm hzx),
    fun h ↦ h x (compat_self_of_ne_bot hx.ne_bot)⟩

/-- A non-bottom element `x` is transitive iff `compatSys x` is pairwise compatible. -/
theorem isTransitiveElem_iff_isCompatSet_compatSys {x : α} (hx : x ≠ ⊥) :
    IsTransitiveElem x ↔ IsCompatSet (compatSys x) :=
  ⟨fun ht _ hy _ hz ↦ ht.compat_trans hy (compat_symm hz),
    fun hc ↦ ⟨hx, fun y z hyx hxz ↦ hc y hyx z (compat_symm hxz)⟩⟩

/-- If `x` is transitive, `compatSys x` is an abstract point. -/
theorem IsTransitiveElem.isAbstractPoint_compatSys {x : α} (hx : IsTransitiveElem x) :
    IsAbstractPoint (compatSys x) :=
  ⟨⟨⟨x, compat_self_of_ne_bot hx.ne_bot⟩, isUpperSet_compatSys x,
    fun _ hy _ hz ↦ hx.compat_trans hy (compat_symm hz)⟩,
    fun _ hsSup ↦ sSup_compat_iff.mp hsSup⟩

/-- If `x` is transitive, `compatSys x` is a maximal semifilter. -/
theorem IsTransitiveElem.isMaximalSemifilter_compatSys {x : α} (hx : IsTransitiveElem x) :
    IsMaximalSemifilter (compatSys x) :=
  ⟨hx.isAbstractPoint_compatSys.isSemifilter, fun _ hF' hsub ↦ Set.Subset.antisymm
    (fun _ hy ↦ hF'.compat hy (hsub (compat_self_of_ne_bot hx.ne_bot))) hsub⟩

/-- Five-way `List.TFAE` characterization of a non-bottom transitive element `x ≠ ⊥` in terms of
its compatibility system `compatSys x`. -/
theorem isTransitiveElem_tfae {x : α} (hx : x ≠ ⊥) :
    List.TFAE [IsTransitiveElem x, IsAbstractPoint (compatSys x), IsSemifilter (compatSys x),
      IsCompatSet (compatSys x), IsMaximalSemifilter (compatSys x)] := by
  tfae_have 1 → 2 := IsTransitiveElem.isAbstractPoint_compatSys
  tfae_have 2 → 3 := IsAbstractPoint.isSemifilter
  tfae_have 3 → 4 := IsSemifilter.isCompatSet
  tfae_have 4 → 1 := (isTransitiveElem_iff_isCompatSet_compatSys hx).mpr
  tfae_have 1 → 5 := IsTransitiveElem.isMaximalSemifilter_compatSys
  tfae_have 5 → 3 := IsMaximalSemifilter.isSemifilter
  tfae_finish

/-- The **compatibility system** `F^*` of a subset `F : Set α`, consisting of all elements
compatible with every member of `F`. -/
@[expose] def setCompatSys (F : Set α) : Set α := {y | CompatElemSet y F}

/-- Unfolding characterization of `PaperLib.Semiframe.setCompatSys`. -/
theorem setCompatSys_def (F : Set α) : setCompatSys F = {y | CompatElemSet y F} := rfl

/-- Membership in `setCompatSys F` holds iff `CompatElemSet y F`. -/
@[simp, grind =] theorem mem_setCompatSys {F : Set α} {y : α} :
    y ∈ setCompatSys F ↔ CompatElemSet y F := Iff.rfl

/-- `setCompatSys F` is the intersection of `compatSys x` over `x ∈ F`. -/
theorem setCompatSys_eq_biInter (F : Set α) :
    setCompatSys F = ⋂ x ∈ F, compatSys x := by ext y; simp [CompatElemSet]

/-- Antitonicity of `setCompatSys` under subset inclusion. -/
theorem setCompatSys_anti : Antitone (setCompatSys : Set α → Set α) :=
  fun _ _ hsub _ hy ↦ hy.anti_right hsub

/-- For every subset `F : Set α`, `setCompatSys F` is an upper set. -/
theorem isUpperSet_setCompatSys (F : Set α) : IsUpperSet (setCompatSys F) :=
  fun _ _ hxy hx ↦ hx.mono_left hxy

/-- `⊤` belongs to `setCompatSys F` if and only if `⊥ ∉ F`. -/
theorem top_mem_setCompatSys_iff {F : Set α} : ⊤ ∈ setCompatSys F ↔ ⊥ ∉ F := by
  simp only [mem_setCompatSys, CompatElemSet, top_compat_iff]
  exact ⟨fun h hbot ↦ h ⊥ hbot rfl, fun hbot y hy hyeq ↦ hbot (hyeq ▸ hy)⟩

/-- Every semifilter `F` is contained in `compatSys x` for each `x ∈ F`. -/
theorem IsSemifilter.subset_compatSys_of_mem {F : Set α} (hF : IsSemifilter F) {x : α}
    (hx : x ∈ F) : F ⊆ compatSys x := fun _ hy ↦ hF.compat hy hx

/-- Every semifilter `F` is contained in its compatibility system `setCompatSys F`. -/
theorem IsSemifilter.subset_setCompatSys {F : Set α} (hF : IsSemifilter F) :
    F ⊆ setCompatSys F := fun _ hx _ hy ↦ hF.compat hx hy

/-- A subset `F : Set α` is a maximal semifilter if and only if `CompatElemSet x F ↔ x ∈ F` holds
for all `x : α`. -/
theorem isMaximalSemifilter_iff_forall_compatElemSet {F : Set α} :
    IsMaximalSemifilter F ↔ ∀ x : α, CompatElemSet x F ↔ x ∈ F := by
  constructor
  · intro hmax x
    have hF := hmax.isSemifilter
    refine ⟨fun hx ↦ ?_, fun hx ↦ hF.subset_setCompatSys hx⟩
    have hF' : IsSemifilter (F ∪ Set.Ici x) := by
      obtain ⟨y₀, hy₀⟩ := hF.nonempty
      have hx_ne : x ≠ ⊥ := ne_bot_of_compat_left (hx y₀ hy₀)
      refine ⟨⟨y₀, Or.inl hy₀⟩, hF.isUpperSet.union (IsUpperSet.Ici x), ?_⟩
      rintro z₁ (hz₁ | hz₁) z₂ (hz₂ | hz₂)
      · exact hF.compat hz₁ hz₂
      · exact compat_mono_right (compat_symm (hx z₁ hz₁)) hz₂
      · exact compat_mono_left (hx z₂ hz₂) hz₁
      · exact compat_of_ne_bot_le hx_ne hz₁ hz₂
    have heq := hmax.eq_of_subset hF' Set.subset_union_left
    exact heq ▸ Or.inr Set.self_mem_Ici
  · intro h
    have hcompat : IsCompatSet F := fun x hx y hy ↦ (h x).mpr hx y hy
    have htop : ⊤ ∈ F := (h ⊤).mp (top_mem_setCompatSys_iff.mpr hcompat.bot_not_mem)
    have hup : IsUpperSet F := fun x y hxy hx ↦ (h y).mp (((h x).mpr hx).mono_left hxy)
    refine ⟨⟨⟨⊤, htop⟩, hup, hcompat⟩, fun F' hF' hsub ↦ Set.Subset.antisymm ?_ hsub⟩
    exact fun x hx ↦ (h x).mp fun y hy ↦ hF'.compat hx (hsub hy)

/-- A semifilter `F` is maximal iff every element compatible with `F` already belongs to `F`. -/
theorem IsSemifilter.isMaximalSemifilter_iff {F : Set α} (hF : IsSemifilter F) :
    IsMaximalSemifilter F ↔ ∀ x : α, CompatElemSet x F → x ∈ F :=
  isMaximalSemifilter_iff_forall_compatElemSet.trans
    ⟨fun h x hx ↦ (h x).mp hx, fun h x ↦ ⟨h x, fun hx ↦ hF.subset_setCompatSys hx⟩⟩

/-- Equivalence (`List.TFAE`) of maximal-semifilter characterizations for a semifilter `F` via
`CompatElemSet` and `setCompatSys`. -/
theorem isMaximalSemifilter_tfae {F : Set α} (hF : IsSemifilter F) :
    List.TFAE [
      IsMaximalSemifilter F,
      ∀ x : α, CompatElemSet x F ↔ x ∈ F,
      setCompatSys F = F,
      setCompatSys F ⊆ F] := by
  tfae_have 1 ↔ 2 := isMaximalSemifilter_iff_forall_compatElemSet
  tfae_have 2 ↔ 3 := by simp [Set.ext_iff]
  tfae_have 3 → 4 := fun h ↦ h.subset
  tfae_have 4 → 3 := fun h ↦ Set.Subset.antisymm h hF.subset_setCompatSys
  tfae_finish

end CompatibilitySystems

/-! ### Strong compatibility, abstract communities, and regularity -/

section CommunitiesAndRegularity

variable {α : Type*} [Semiframe α]

/-- A subset `F : Set α` is **strongly compatible** if its compatibility system `setCompatSys F`
is nonempty and pairwise compatible. -/
@[expose] def IsStronglyCompatSet (F : Set α) : Prop :=
  (setCompatSys F).Nonempty ∧ IsCompatSet (setCompatSys F)

/-- Unfolding characterization of `PaperLib.Semiframe.IsStronglyCompatSet`. -/
theorem isStronglyCompatSet_def {F : Set α} :
    IsStronglyCompatSet F ↔ (setCompatSys F).Nonempty ∧ IsCompatSet (setCompatSys F) := Iff.rfl

variable (α) in
/-- A semiframe `α` is **strongly compatible** if every abstract point of `α` is strongly
compatible. -/
@[expose] def IsStronglyCompat : Prop :=
  ∀ P : AbstractPoint α, IsStronglyCompatSet (P : Set α)

/-- Unfolding characterization of `PaperLib.Semiframe.IsStronglyCompat`. -/
theorem isStronglyCompat_def :
    IsStronglyCompat α ↔ ∀ P : AbstractPoint α, IsStronglyCompatSet (P : Set α) := Iff.rfl

/-- `setCompatSys F` is a semifilter if and only if `F` is strongly compatible. -/
theorem isSemifilter_setCompatSys_iff {F : Set α} :
    IsSemifilter (setCompatSys F) ↔ IsStronglyCompatSet F :=
  ⟨fun h ↦ ⟨h.nonempty, h.isCompatSet⟩,
    fun ⟨hne, hcompat⟩ ↦ ⟨hne, isUpperSet_setCompatSys F, hcompat⟩⟩

/-- When `⊥ ∉ F`, `F` is strongly compatible iff `setCompatSys F` is pairwise compatible. -/
theorem isStronglyCompatSet_iff_of_bot_not_mem {F : Set α} (hbot : ⊥ ∉ F) :
    IsStronglyCompatSet F ↔ IsCompatSet (setCompatSys F) :=
  ⟨fun h ↦ h.2, fun hcompat ↦ ⟨⟨⊤, top_mem_setCompatSys_iff.mpr hbot⟩, hcompat⟩⟩

/-- When `⊥ ∉ F`, strong compatibility of `F`, the semifilter property of `setCompatSys F`, and
pairwise compatibility of `setCompatSys F` are equivalent (`List.TFAE`). -/
theorem isStronglyCompatSet_tfae_of_bot_not_mem {F : Set α} (hbot : ⊥ ∉ F) :
    List.TFAE [IsStronglyCompatSet F, IsSemifilter (setCompatSys F),
      IsCompatSet (setCompatSys F)] := by
  tfae_have 2 ↔ 1 := isSemifilter_setCompatSys_iff
  tfae_have 1 ↔ 3 := isStronglyCompatSet_iff_of_bot_not_mem hbot
  tfae_finish

/-- Three-way `List.TFAE` characterization of strong compatibility for a semifilter `F`. -/
theorem IsSemifilter.isStronglyCompatSet_tfae {F : Set α} (hF : IsSemifilter F) :
    List.TFAE [IsStronglyCompatSet F, IsSemifilter (setCompatSys F),
      IsCompatSet (setCompatSys F)] :=
  isStronglyCompatSet_tfae_of_bot_not_mem hF.bot_not_mem

/-- A semifilter `F` is strongly compatible iff `setCompatSys F` is pairwise compatible. -/
theorem IsSemifilter.isStronglyCompatSet_iff {F : Set α} (hF : IsSemifilter F) :
    IsStronglyCompatSet F ↔ IsCompatSet (setCompatSys F) :=
  isStronglyCompatSet_iff_of_bot_not_mem hF.bot_not_mem

/-- Every semifilter containing a transitive element is strongly compatible. -/
theorem IsSemifilter.isStronglyCompatSet_of_exists_isTransitiveElem {F : Set α}
    (hF : IsSemifilter F) (h : ∃ x ∈ F, IsTransitiveElem x) : IsStronglyCompatSet F := by
  obtain ⟨x, hxF, hxt⟩ := h
  rw [hF.isStronglyCompatSet_iff]
  exact fun _ hy _ hz ↦ hxt.compat_trans (hy x hxF) (compat_symm (hz x hxF))

/-- Supremum of the set-theoretic complement `{y : α | y ∉ F}` of `F : Set α`. -/
@[expose] def complSup (F : Set α) : α := sSup {y | y ∉ F}

/-- Unfolding characterization of `PaperLib.Semiframe.complSup`. -/
theorem complSup_def (F : Set α) : complSup F = sSup {y | y ∉ F} := rfl

/-- Compatibility with `complSup F` distributes as `∃ y ∉ F, compat x y`. -/
theorem compat_complSup_iff {x : α} {F : Set α} :
    compat x (complSup F) ↔ ∃ y ∉ F, compat x y := by simp [complSup, compat_sSup_iff]

/-- Complement supremum `complSup (setCompatSys F)` of the compatibility system of `F`. -/
@[expose] def compatComplSup (F : Set α) : α := complSup (setCompatSys F)

/-- Unfolding characterization of `PaperLib.Semiframe.compatComplSup`. -/
theorem compatComplSup_def (F : Set α) : compatComplSup F = complSup (setCompatSys F) := rfl

/-- Supremum formula `compatComplSup F = sSup {y | ¬ CompatElemSet y F}`. -/
theorem compatComplSup_eq_sSup (F : Set α) :
    compatComplSup F = sSup {y | ¬ CompatElemSet y F} := rfl

/-- Compatibility with `compatComplSup F` holds iff some `y` fails `CompatElemSet y F` while
`compat x y`. -/
theorem compat_compatComplSup_iff {x : α} {F : Set α} :
    compat x (compatComplSup F) ↔ ∃ y, ¬ CompatElemSet y F ∧ compat x y := by
  simp [compatComplSup, compat_complSup_iff]

/-- Complement supremum `complSup (compatSys x)` of the compatibility system of `x : α`. -/
@[expose] def elemCompatComplSup (x : α) : α := complSup (compatSys x)

/-- Unfolding characterization of `PaperLib.Semiframe.elemCompatComplSup`. -/
theorem elemCompatComplSup_def (x : α) : elemCompatComplSup x = complSup (compatSys x) := rfl

/-- Supremum formula `elemCompatComplSup x = sSup {y | ¬ compat y x}`. -/
theorem elemCompatComplSup_eq_sSup (x : α) : elemCompatComplSup x = sSup {y | ¬ compat y x} := rfl

/-- The **abstract community** of a subset `F : Set α`, defined as
`elemCompatComplSup (compatComplSup F)`. -/
@[expose] def abstractCommunity (F : Set α) : α := elemCompatComplSup (compatComplSup F)

/-- Unfolding characterization of `PaperLib.Semiframe.abstractCommunity`. -/
theorem abstractCommunity_def (F : Set α) :
    abstractCommunity F = elemCompatComplSup (compatComplSup F) := rfl

/-- Direct supremum formula for `abstractCommunity F` as the join of all `x : α` satisfying
`compatSys x ⊆ setCompatSys F`. -/
theorem abstractCommunity_eq_sSup (F : Set α) :
    abstractCommunity F = sSup {x : α | compatSys x ⊆ setCompatSys F} := by
  rw [abstractCommunity, elemCompatComplSup_eq_sSup]
  congr 1; ext x
  simp only [Set.mem_ofPred_eq, compat_compatComplSup_iff, Set.subset_def, mem_compatSys,
    mem_setCompatSys]
  refine ⟨fun h y hyx ↦ ?_, fun h ⟨y, hny, hxy⟩ ↦ hny (h y (compat_symm hxy))⟩
  by_contra hny
  exact h ⟨y, hny, compat_symm hyx⟩

/-- The compatibility system of `abstractCommunity F` is contained in `setCompatSys F`. -/
theorem compatSys_abstractCommunity_subset (F : Set α) :
    compatSys (abstractCommunity F) ⊆ setCompatSys F := by
  rw [abstractCommunity_eq_sSup, compatSys_sSup]
  exact Set.iUnion₂_subset fun _ hx ↦ hx

/-- Universal property of `abstractCommunity F`: `x ≤ abstractCommunity F` holds if and only if
`compatSys x ⊆ setCompatSys F`. -/
theorem le_abstractCommunity_iff {x : α} {F : Set α} :
    x ≤ abstractCommunity F ↔ compatSys x ⊆ setCompatSys F := by
  refine ⟨fun h ↦ (compatSys_mono h).trans (compatSys_abstractCommunity_subset F), fun h ↦ ?_⟩
  rw [abstractCommunity_eq_sSup]
  exact le_sSup h

/-- A subset `F : Set α` is **quasiregular** if its abstract community is non-bottom. -/
@[expose] def IsQuasiregularSet (F : Set α) : Prop := abstractCommunity F ≠ ⊥

/-- Unfolding characterization of `PaperLib.Semiframe.IsQuasiregularSet`. -/
theorem isQuasiregularSet_def {F : Set α} :
    IsQuasiregularSet F ↔ abstractCommunity F ≠ ⊥ := Iff.rfl

/-- A subset `F : Set α` is **weakly regular** if it contains its own abstract community. -/
@[expose] def IsWeaklyRegularSet (F : Set α) : Prop := abstractCommunity F ∈ F

/-- Unfolding characterization of `PaperLib.Semiframe.IsWeaklyRegularSet`. -/
theorem isWeaklyRegularSet_def {F : Set α} :
    IsWeaklyRegularSet F ↔ abstractCommunity F ∈ F := Iff.rfl

/-- A subset `F : Set α` is **regular** if its abstract community belongs to `F` and is a
transitive element. -/
@[expose] def IsRegularSet (F : Set α) : Prop :=
  abstractCommunity F ∈ F ∧ IsTransitiveElem (abstractCommunity F)

/-- Unfolding characterization of `PaperLib.Semiframe.IsRegularSet`. -/
theorem isRegularSet_def {F : Set α} :
    IsRegularSet F ↔ abstractCommunity F ∈ F ∧ IsTransitiveElem (abstractCommunity F) := Iff.rfl

/-- Every regular subset is weakly regular. -/
theorem IsRegularSet.isWeaklyRegular {F : Set α} (h : IsRegularSet F) : IsWeaklyRegularSet F := h.1

/-- Every weakly regular semifilter is quasiregular. -/
theorem IsWeaklyRegularSet.isQuasiregular {F : Set α} (h : IsWeaklyRegularSet F)
    (hF : IsSemifilter F) : IsQuasiregularSet F := hF.ne_bot_of_mem h

/-- If a semifilter `F` is quasiregular and strongly compatible, then `abstractCommunity F` is
transitive. -/
theorem IsSemifilter.isTransitiveElem_abstractCommunity_of_quasiregular_stronglyCompat
    {F : Set α} (hF : IsSemifilter F) (hq : IsQuasiregularSet F)
    (hsc : IsStronglyCompatSet F) : IsTransitiveElem (abstractCommunity F) :=
  (isTransitiveElem_iff_isCompatSet_compatSys hq).mpr
    ((hF.isStronglyCompatSet_iff.mp hsc).mono (compatSys_abstractCommunity_subset F))

/-- If a semifilter `F` is weakly regular and `abstractCommunity F` is transitive, then `F` is
strongly compatible. -/
theorem IsSemifilter.isStronglyCompatSet_of_weaklyRegular_transitive {F : Set α}
    (hF : IsSemifilter F) (hw : IsWeaklyRegularSet F)
    (ht : IsTransitiveElem (abstractCommunity F)) : IsStronglyCompatSet F :=
  hF.isStronglyCompatSet_of_exists_isTransitiveElem ⟨abstractCommunity F, hw, ht⟩

/-- For a weakly regular semifilter `F`, `abstractCommunity F` is transitive if and only if `F` is
strongly compatible. -/
theorem IsSemifilter.isTransitiveElem_abstractCommunity_iff_isStronglyCompatSet {F : Set α}
    (hF : IsSemifilter F) (hw : IsWeaklyRegularSet F) :
    IsTransitiveElem (abstractCommunity F) ↔ IsStronglyCompatSet F :=
  ⟨hF.isStronglyCompatSet_of_weaklyRegular_transitive hw,
    hF.isTransitiveElem_abstractCommunity_of_quasiregular_stronglyCompat (hw.isQuasiregular hF)⟩

/-- Characterization of regular semifilters: a semifilter `F` is regular if and only if `F` is
weakly regular and strongly compatible. -/
theorem IsSemifilter.isRegularSet_iff_weaklyRegular_and_stronglyCompat {F : Set α}
    (hF : IsSemifilter F) : IsRegularSet F ↔ IsWeaklyRegularSet F ∧ IsStronglyCompatSet F :=
  ⟨fun ⟨hw, ht⟩ ↦ ⟨hw, hF.isStronglyCompatSet_of_weaklyRegular_transitive hw ht⟩,
    fun ⟨hw, hsc⟩ ↦
      ⟨hw, (hF.isTransitiveElem_abstractCommunity_iff_isStronglyCompatSet hw).mpr hsc⟩⟩

end CommunitiesAndRegularity

/-! ### Straddling relation -/

section Straddling

variable {α : Type*} [Semiframe α]

/-- An element `x` **straddles** `y` (`x ⋉ y`) if `compat x y` and `¬ y ≤ x`. -/
@[expose] def Straddles (x y : α) : Prop := Semiframe.compat x y ∧ ¬ y ≤ x

/-- Unfolding characterization of `PaperLib.Semiframe.Straddles`. -/
theorem straddles_def (x y : α) : Straddles x y ↔ Semiframe.compat x y ∧ ¬ y ≤ x := Iff.rfl

/-- Compatibility projection of `PaperLib.Semiframe.Straddles`. -/
theorem Straddles.compat {x y : α} (h : Straddles x y) : Semiframe.compat x y := h.1

/-- Non-inclusion projection of `PaperLib.Semiframe.Straddles`. -/
theorem Straddles.not_le {x y : α} (h : Straddles x y) : ¬ y ≤ x := h.2

/-- Irreflexivity of `PaperLib.Semiframe.Straddles`. -/
@[simp] theorem not_straddles_self (x : α) : ¬ Straddles x x := fun h ↦ h.2 le_rfl

/-- `⊥` never straddles any element. -/
@[simp] theorem not_straddles_bot_left (y : α) : ¬ Straddles ⊥ y :=
  fun h ↦ not_compat_bot_left y h.1

/-- No element straddles `⊥`. -/
@[simp] theorem not_straddles_bot_right (x : α) : ¬ Straddles x ⊥ :=
  fun h ↦ not_compat_bot_right x h.1

/-- `⊤` never straddles any element. -/
@[simp] theorem not_top_straddles (y : α) : ¬ Straddles ⊤ y := fun h ↦ h.2 le_top

/-- Right upward monotonicity of `PaperLib.Semiframe.Straddles`. -/
theorem Straddles.mono_right {x y y' : α} (h : Straddles x y) (hy : y ≤ y') : Straddles x y' :=
  ⟨compat_mono_right h.1 hy, fun hy'x ↦ h.2 (hy.trans hy'x)⟩

/-- In the powerset semiframe `PaperLib.Semiframe.powerset X`, `A` straddles `B` iff `B` meets both
`A` and its complement `Aᶜ`. -/
theorem powerset_straddles_iff {X : Type*} {A B : Set X} :
    @Straddles (Set X) (powerset X) A B ↔ (A ∩ B).Nonempty ∧ (Aᶜ ∩ B).Nonempty := by
  change (powerset X).compat A B ∧ ¬ B ⊆ A ↔ _
  rw [powerset_compat, Set.not_subset]
  exact and_congr_right' ⟨fun ⟨b, hbB, hbA⟩ ↦ ⟨b, hbA, hbB⟩, fun ⟨b, hbA, hbB⟩ ↦ ⟨b, hbB, hbA⟩⟩

/-- In a spatial semiframe, `x` straddles `y` iff `openSet x` straddles `openSet y` in the powerset
semiframe of abstract points. -/
theorem IsSpatial.straddles_iff_openSet {x y : α} (h : IsSpatial α) :
    Straddles x y ↔
      @Straddles (Set (AbstractPoint α)) (powerset (AbstractPoint α)) (openSet x) (openSet y) :=
  and_congr h.compat_iff_openSet_inter_nonempty (not_congr h.le_iff_openSet_subset)

/-- Recovering compatibility from equality and straddling when `x ≠ ⊥` (hence in particular for
all non-bottom pairs `x ≠ ⊥`, `y ≠ ⊥`). -/
theorem compat_iff_eq_or_straddles {x y : α} (hx : x ≠ ⊥) :
    compat x y ↔ x = y ∨ Straddles x y ∨ Straddles y x := by
  constructor
  · intro hxy
    by_cases hyx_le : y ≤ x
    · by_cases hxy_le : x ≤ y
      · exact Or.inl (le_antisymm hxy_le hyx_le)
      · exact Or.inr (Or.inr ⟨compat_symm hxy, hxy_le⟩)
    · exact Or.inr (Or.inl ⟨hxy, hyx_le⟩)
  · rintro (rfl | h | h)
    · exact compat_self_of_ne_bot hx
    · exact h.1
    · exact compat_symm h.1

/-- Recovering the partial order from equality and straddling when `x ≠ ⊥` (hence in particular
for all non-bottom pairs `x ≠ ⊥`, `y ≠ ⊥`). -/
theorem le_iff_eq_or_straddles_and_not_straddles {x y : α} (hx : x ≠ ⊥) :
    x ≤ y ↔ x = y ∨ (Straddles x y ∧ ¬ Straddles y x) := by
  constructor
  · intro hxy
    by_cases hyx : y ≤ x
    · exact Or.inl (le_antisymm hxy hyx)
    · exact Or.inr ⟨⟨compat_of_ne_bot_le hx le_rfl hxy, hyx⟩, fun h ↦ h.2 hxy⟩
  · rintro (rfl | ⟨h₁, h₂⟩)
    · exact le_rfl
    · by_contra hnle
      exact h₂ ⟨compat_symm h₁.1, hnle⟩

end Straddling

/-! ### Powerset regularity and finite separation benchmarks -/

section Benchmarks

/-- In `PaperLib.Semiframe.powerset X`, every singleton `{x}` is a transitive element whose
compatibility system `{A : Set X | x ∈ A}` is an abstract point, maximal semifilter, and regular
set with abstract community `{x}`. -/
theorem isRegularSet_compatSys_singleton_powerset {X : Type*} (x : X) :
    let _ : Semiframe (Set X) := powerset X
    IsTransitiveElem ({x} : Set X) ∧ IsAbstractPoint ({A : Set X | x ∈ A}) ∧
      IsMaximalSemifilter ({A : Set X | x ∈ A}) ∧
      abstractCommunity ({A : Set X | x ∈ A}) = {x} ∧ IsRegularSet ({A : Set X | x ∈ A}) := by
  let _ : Semiframe (Set X) := powerset X
  let P : Set (Set X) := {A : Set X | x ∈ A}
  have htrans : IsTransitiveElem ({x} : Set X) := by
    refine ⟨Set.singleton_ne_empty x, fun A B hAx hxB ↦ ?_⟩
    rw [powerset_compat] at hAx hxB ⊢
    obtain ⟨y, hA, hy⟩ := hAx
    obtain ⟨z, hz, hB⟩ := hxB
    rw [Set.mem_singleton_iff] at hy hz
    exact ⟨x, hy ▸ hA, hz ▸ hB⟩
  have hsys : compatSys ({x} : Set X) = P := by ext A; simp [P, compatSys, powerset_compat]
  have hpt : IsAbstractPoint P := hsys ▸ htrans.isAbstractPoint_compatSys
  have hmax : IsMaximalSemifilter P := hsys ▸ htrans.isMaximalSemifilter_compatSys
  have hsc_eq : setCompatSys P = P :=
    isMaximalSemifilter_iff_forall_compatElemSet.mp hmax |> Set.ext
  have hcomm : abstractCommunity P = {x} := by
    refine le_antisymm (fun y hy ↦ ?_) (by rw [le_abstractCommunity_iff, hsys, hsc_eq])
    have hyc : ({y} : Set X) ∈ setCompatSys P := compatSys_abstractCommunity_subset P <| by
      rw [mem_compatSys, powerset_compat]; exact ⟨y, rfl, hy⟩
    rw [hsc_eq] at hyc
    exact (Set.mem_singleton_iff.mp hyc).symm
  have hreg : IsRegularSet P := by
    rw [isRegularSet_def, hcomm]
    exact ⟨Set.mem_singleton x, htrans⟩
  exact ⟨htrans, hpt, hmax, hcomm, hreg⟩

/-- On the finite powerset semiframe `PaperLib.Semiframe.powerset (Fin 3)`, the subsets containing
at least two distinct elements form a maximal semifilter `F` with `sInf F = ⊥` that is not prime
and is contained in no abstract point. -/
theorem exists_maximalSemifilter_sInf_eq_bot_not_isPrimeSet :
    let _ : Semiframe (Set (Fin 3)) := powerset (Fin 3)
    ∃ F : Set (Set (Fin 3)), IsMaximalSemifilter F ∧ sInf F = ⊥ ∧ ¬ IsPrimeSet F ∧
      ∀ P : AbstractPoint (Set (Fin 3)), ¬ F ⊆ (P : Set (Set (Fin 3))) := by
  let _ : Semiframe (Set (Fin 3)) := powerset (Fin 3)
  let F : Set (Set (Fin 3)) := {A | ∃ i j : Fin 3, i ≠ j ∧ i ∈ A ∧ j ∈ A}
  have hmax : IsMaximalSemifilter F := by
    rw [isMaximalSemifilter_iff_forall_compatElemSet]
    intro B
    refine ⟨fun hB ↦ ?_, fun ⟨i₁, j₁, hij₁, hi₁, hj₁⟩ C ⟨i₂, j₂, hij₂, hi₂, hj₂⟩ ↦ ?_⟩
    · by_contra hnot
      have hsub : B.Subsingleton := fun u hu v hv ↦ by_contra fun huv ↦ hnot ⟨u, v, huv, hu, hv⟩
      by_cases h0 : (0 : Fin 3) ∈ B
      · obtain ⟨w, hwB, hw12⟩ := hB {1, 2} ⟨1, 2, by decide, Or.inl rfl, Or.inr rfl⟩
        have hw0 : w = 0 := hsub hwB h0
        rcases hw12 with rfl | rfl <;> exact absurd hw0 (by decide)
      · by_cases h1 : (1 : Fin 3) ∈ B
        · obtain ⟨w, hwB, hw02⟩ := hB {0, 2} ⟨0, 2, by decide, Or.inl rfl, Or.inr rfl⟩
          have hw1 : w = 1 := hsub hwB h1
          rcases hw02 with rfl | rfl <;> exact absurd hw1 (by decide)
        · obtain ⟨w, hwB, hw01⟩ := hB {0, 1} ⟨0, 1, by decide, Or.inl rfl, Or.inr rfl⟩
          rcases hw01 with rfl | rfl <;> contradiction
    · rw [powerset_compat]
      have heq : i₁ = i₂ ∨ i₁ = j₂ ∨ j₁ = i₂ ∨ j₁ = j₂ := by omega
      rcases heq with rfl | rfl | rfl | rfl
      · exact ⟨i₁, hi₁, hi₂⟩
      · exact ⟨i₁, hi₁, hj₂⟩
      · exact ⟨j₁, hj₁, hi₂⟩
      · exact ⟨j₁, hj₁, hj₂⟩
  have hsInf : sInf F = ⊥ := by
    change ⋂₀ F = (∅ : Set (Fin 3))
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    match x with
    | ⟨0, _⟩ => exact absurd (hx {1, 2} ⟨1, 2, by decide, Or.inl rfl, Or.inr rfl⟩) (by simp)
    | ⟨1, _⟩ => exact absurd (hx {0, 2} ⟨0, 2, by decide, Or.inl rfl, Or.inr rfl⟩) (by simp)
    | ⟨2, _⟩ => exact absurd (hx {0, 1} ⟨0, 1, by decide, Or.inl rfl, Or.inr rfl⟩) (by simp)
  have hnprime : ¬ IsPrimeSet F := by
    intro hp
    rcases hp {0} {1} ⟨0, 1, by decide, Or.inl rfl, Or.inr rfl⟩ with
      ⟨i, j, hij, hi, hj⟩ | ⟨i, j, hij, hi, hj⟩
    · exact hij (hi.trans hj.symm)
    · exact hij (hi.trans hj.symm)
  exact ⟨F, hmax, hsInf, hnprime, fun P hsub ↦
    hnprime ((hmax.eq_of_subset P.isSemifilter hsub) ▸ P.isCompletelyPrimeSet.isPrimeSet)⟩

end Benchmarks

end Semiframe

end PaperLib
