module

public import PaperLib.Probability.Decision.CoherentPrevision.Basic

import Mathlib.Tactic.Linarith

/-!
# Imprecise Decision Theory for Coherent Upper Previsions: Maximality, Γ-Maximinity, and Maximaxity

This module develops Walley's and Troffaes's imprecise decision criteria relative to a coherent
upper prevision `P_up : E → ℝ` (`IsSublinearExpectation u P_up`) and conjugate lower prevision
`lowerExpectation P_up` on an abstract ordered real vector space `E` with gain map `G : X → E`
and decision set `S : Set X`.

We prove that the induced strict preference relation `ImpreciseStrictPref` is an irreflexive,
asymmetric, transitive strict partial order characterized by unanimous strict expected-utility
dominance across the algebraic credal dual `dominatingExpectations u P_up`; establish the
upper-prevision and credal-dual characterizations of `IsMaximalOn`, `IsMaximinOn`, and
`IsMaximaxOn`; prove that every `Γ`-maximin act and every maximax act is maximal
(`IsMaximinOn.isMaximalOn`, `IsMaximaxOn.isMaximalOn`), that maximality, `Γ`-maximinity, and
maximaxity coincide for linear previsions, and that all three satisfy subset monotonicity; establish
vacuous decision-criteria characterizations on `ℓ^∞(Ω, ℝ)`; and give two-act and three-act
separating witnesses on `Fin 2 → ℝ` and `ℓ^∞(Bool, ℝ)` (including `Γ`-maximinity without
`E`-admissibility).

## Main declarations

* `PaperLib.ProbabilityTheory.ImpreciseStrictPref`,
  `PaperLib.ProbabilityTheory.impreciseStrictPref_def`,
  `PaperLib.ProbabilityTheory.impreciseStrictPref_iff`,
  `PaperLib.ProbabilityTheory.impreciseStrictPref_irrefl`,
  `PaperLib.ProbabilityTheory.impreciseStrictPref_asymm`,
  `PaperLib.ProbabilityTheory.impreciseStrictPref_trans`,
  `PaperLib.ProbabilityTheory.impreciseStrictPref_iff_forall_dominatingExpectations`: strict
  preference order and its credal expected-utility dominance characterization.
* `PaperLib.ProbabilityTheory.IsMaximalOn`, `PaperLib.ProbabilityTheory.IsMaximinOn`,
  `PaperLib.ProbabilityTheory.IsMaximaxOn` (with `_def`, `_iff`, `.mem`, `.not_strictPref`, `.le`):
  maximality, `Γ`-maximinity, and maximaxity decision criteria.
* `PaperLib.ProbabilityTheory.isMaximalOn_iff_forall_nonneg`,
  `PaperLib.ProbabilityTheory.isMaximalOn_iff_nonneg_sInf`,
  `PaperLib.ProbabilityTheory.isMaximalOn_iff_forall_exists_dominatingExpectation`,
  `PaperLib.ProbabilityTheory.isMaximinOn_iff_eq_sSup`,
  `PaperLib.ProbabilityTheory.isMaximaxOn_iff_eq_sSup`: equivalent characterizations of maximality,
  `Γ`-maximinity, and maximaxity.
* `PaperLib.ProbabilityTheory.IsMaximinOn.isMaximalOn`,
  `PaperLib.ProbabilityTheory.IsMaximaxOn.isMaximalOn`,
  `PaperLib.ProbabilityTheory.isMaximalOn_iff_isMaximinOn_of_map_neg`,
  `PaperLib.ProbabilityTheory.isMaximinOn_iff_isMaximaxOn_of_map_neg`,
  `PaperLib.ProbabilityTheory.IsMaximalOn.mono`, `PaperLib.ProbabilityTheory.IsMaximinOn.mono`,
  `PaperLib.ProbabilityTheory.IsMaximaxOn.mono`: `Γ`-maximin and maximax imply maximal, coincidence
  under linear previsions, and subset monotonicity.
* `PaperLib.ProbabilityTheory.impreciseStrictPref_vacuous_iff`,
  `PaperLib.ProbabilityTheory.isMaximinOn_vacuous_iff`,
  `PaperLib.ProbabilityTheory.isMaximalOn_vacuous_iff`: vacuous decision-criteria characterizations
  on `ℓ^∞(Ω, ℝ)`.
* `PaperLib.ProbabilityTheory.exists_isMaximalOn_and_not_isMaximinOn_fin2`,
  `PaperLib.ProbabilityTheory.exists_not_isMaximalOn_of_impreciseStrictPref_fin2`,
  `PaperLib.ProbabilityTheory.exists_isMaximinOn_and_isMaximaxOn_fin2`,
  `PaperLib.ProbabilityTheory.exists_isMaximalOn_not_isMaximinOn_not_isMaximaxOn_bool`,
  `PaperLib.ProbabilityTheory.exists_isMaximinOn_not_eAdmissible_bool`: two-act and three-act
  hierarchy separation witnesses.

## References

* Peter Walley, *Statistical Reasoning with Imprecise Probabilities*, Springer, 1991.
  DOI: `10.1007/978-1-4899-3472-7`.
* Teddy Seidenfeld, Mark J. Schervish, and Joseph B. Kadane, *A representation of partially
  ordered preferences*, The Annals of Statistics, 1995. DOI: `10.1214/aos/1034713653`.
* Bruno de Finetti, *Theory of Probability*, John Wiley & Sons, 2017.
  DOI: `10.1002/9781119286387`.
* Olav Kallenberg, *Foundations of Modern Probability*, Springer, 2021.
  DOI: `10.1007/978-3-030-61871-1`.
-/

public section

open Set ProbabilityTheory
open scoped PaperLib.ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Imprecise strict preference order and credal dominance -/

section StrictPrefDefs
variable {E X : Type*} [Sub E]

/-- Strict preference `x₁ ≻ x₂` under lower prevision `P_low` and gain map `G`:
`0 < P_low (G x₁ - G x₂)`. -/
def ImpreciseStrictPref (P_low : E → ℝ) (G : X → E) (x₁ x₂ : X) : Prop :=
  0 < P_low (G x₁ - G x₂)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ImpreciseStrictPref`. -/
theorem impreciseStrictPref_def (P_low : E → ℝ) (G : X → E) (x₁ x₂ : X) :
    ImpreciseStrictPref P_low G x₁ x₂ = (0 < P_low (G x₁ - G x₂)) := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.ImpreciseStrictPref` as
`0 < P_low (G x₁ - G x₂)`. -/
@[simp, grind =] theorem impreciseStrictPref_iff {P_low : E → ℝ} {G : X → E} {x₁ x₂ : X} :
    ImpreciseStrictPref P_low G x₁ x₂ ↔ 0 < P_low (G x₁ - G x₂) := by rfl

end StrictPrefDefs

section StrictPrefOrder
variable {E X : Type*} [AddCommGroup E] [Module ℝ E] [Preorder E]

/-- Strict preference induced by `lowerExpectation P_up` is irreflexive when `P_up` is a
sublinear expectation. -/
theorem impreciseStrictPref_irrefl {u : E} {P_up : E → ℝ} (hP : IsSublinearExpectation u P_up)
    (G : X → E) (x : X) : ¬ ImpreciseStrictPref (lowerExpectation P_up) G x x := by
  rw [impreciseStrictPref_iff, sub_self, hP.lowerExpectation_zero]
  exact lt_irrefl 0

/-- Strict preference induced by `lowerExpectation P_up` is asymmetric when `P_up` is a
sublinear expectation. -/
theorem impreciseStrictPref_asymm {u : E} {P_up : E → ℝ} (hP : IsSublinearExpectation u P_up)
    {G : X → E} {x₁ x₂ : X} (h : ImpreciseStrictPref (lowerExpectation P_up) G x₁ x₂) :
    ¬ ImpreciseStrictPref (lowerExpectation P_up) G x₂ x₁ := by
  intro h'
  rw [impreciseStrictPref_iff] at h h'
  have hsum := hP.add_lowerExpectation_le (G x₁ - G x₂) (G x₂ - G x₁)
  rw [sub_add_sub_cancel, sub_self, hP.lowerExpectation_zero] at hsum
  linarith

/-- Strict preference induced by `lowerExpectation P_up` is transitive when `P_up` is a
sublinear expectation. -/
theorem impreciseStrictPref_trans {u : E} {P_up : E → ℝ} (hP : IsSublinearExpectation u P_up)
    {G : X → E} {x₁ x₂ x₃ : X} (h₁₂ : ImpreciseStrictPref (lowerExpectation P_up) G x₁ x₂)
    (h₂₃ : ImpreciseStrictPref (lowerExpectation P_up) G x₂ x₃) :
    ImpreciseStrictPref (lowerExpectation P_up) G x₁ x₃ := by
  rw [impreciseStrictPref_iff] at h₁₂ h₂₃ ⊢
  have hsum := hP.add_lowerExpectation_le (G x₁ - G x₂) (G x₂ - G x₃)
  rw [sub_add_sub_cancel] at hsum
  linarith

end StrictPrefOrder

section StrictPrefDuality
variable {E X : Type*} [AddCommGroup E] [Module ℝ E] [PartialOrder E] [IsOrderedAddMonoid E]

/-- **Credal expected-utility dominance characterization**: `x₁ ≻ x₂` under `lowerExpectation P_up`
if and only if every `φ ∈ dominatingExpectations u P_up` assigns strictly greater expected gain to
`x₁` than to `x₂`. -/
theorem impreciseStrictPref_iff_forall_dominatingExpectations {u : E} {P_up : E → ℝ}
    (hP : IsSublinearExpectation u P_up) {G : X → E} {x₁ x₂ : X} :
    ImpreciseStrictPref (lowerExpectation P_up) G x₁ x₂ ↔
      ∀ φ ∈ dominatingExpectations u P_up, φ (G x₂) < φ (G x₁) := by
  rw [impreciseStrictPref_iff]
  refine ⟨fun h φ hφ ↦ ?_, fun h ↦ ?_⟩
  · have hle := lowerExpectation_le_of_le (ℓ := φ.toLinearMap)
      (mem_dominatingExpectations_iff.mp hφ).2 (G x₁ - G x₂)
    change lowerExpectation P_up (G x₁ - G x₂) ≤ φ (G x₁ - G x₂) at hle
    rw [map_sub] at hle
    linarith
  · obtain ⟨φ, hφ, hφeq⟩ :=
      hP.exists_mem_dominatingExpectations_apply_eq_lowerExpectation (G x₁ - G x₂)
    rw [← hφeq, map_sub]
    linarith [h φ hφ]

end StrictPrefDuality

/-! ### 2. Maximality, Γ-maximinity, maximaxity, and characterizations -/

section MaximalDefs
variable {E X : Type*} [Neg E] [Sub E]

/-- An act `x ∈ S` is **maximal** on `S` relative to `P_up` and `G` if no `z ∈ S` is strictly
preferred to `x` under `lowerExpectation P_up`. -/
def IsMaximalOn (S : Set X) (P_up : E → ℝ) (G : X → E) (x : X) : Prop :=
  x ∈ S ∧ ∀ z ∈ S, ¬ ImpreciseStrictPref (lowerExpectation P_up) G z x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsMaximalOn`. -/
theorem isMaximalOn_def (S : Set X) (P_up : E → ℝ) (G : X → E) (x : X) :
    IsMaximalOn S P_up G x =
      (x ∈ S ∧ ∀ z ∈ S, ¬ ImpreciseStrictPref (lowerExpectation P_up) G z x) := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsMaximalOn` by membership and absence of
strictly dominating acts in `S`. -/
@[grind =] theorem isMaximalOn_iff {S : Set X} {P_up : E → ℝ} {G : X → E} {x : X} :
    IsMaximalOn S P_up G x ↔
      x ∈ S ∧ ∀ z ∈ S, ¬ ImpreciseStrictPref (lowerExpectation P_up) G z x := by rfl

/-- A maximal act on `S` belongs to `S`. -/
theorem IsMaximalOn.mem {S : Set X} {P_up : E → ℝ} {G : X → E} {x : X}
    (h : IsMaximalOn S P_up G x) : x ∈ S := h.1

/-- No act `z ∈ S` strictly dominates a maximal act `x` on `S`. -/
theorem IsMaximalOn.not_strictPref {S : Set X} {P_up : E → ℝ} {G : X → E} {x : X}
    (h : IsMaximalOn S P_up G x) {z : X} (hz : z ∈ S) :
    ¬ ImpreciseStrictPref (lowerExpectation P_up) G z x := h.2 z hz

end MaximalDefs

section MaximinDefs
variable {E X : Type*} [Neg E]

/-- An act `x ∈ S` is **`Γ`-maximin** on `S` relative to `P_up` and `G` if it maximizes the lower
prevision `lowerExpectation P_up (G z)` over `z ∈ S`. -/
def IsMaximinOn (S : Set X) (P_up : E → ℝ) (G : X → E) (x : X) : Prop :=
  x ∈ S ∧ ∀ z ∈ S, lowerExpectation P_up (G z) ≤ lowerExpectation P_up (G x)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsMaximinOn`. -/
theorem isMaximinOn_def (S : Set X) (P_up : E → ℝ) (G : X → E) (x : X) :
    IsMaximinOn S P_up G x =
      (x ∈ S ∧ ∀ z ∈ S, lowerExpectation P_up (G z) ≤ lowerExpectation P_up (G x)) := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsMaximinOn` by membership and lower-prevision
optimality on `S`. -/
@[grind =] theorem isMaximinOn_iff {S : Set X} {P_up : E → ℝ} {G : X → E} {x : X} :
    IsMaximinOn S P_up G x ↔
      x ∈ S ∧ ∀ z ∈ S, lowerExpectation P_up (G z) ≤ lowerExpectation P_up (G x) := by rfl

/-- A `Γ`-maximin act on `S` belongs to `S`. -/
theorem IsMaximinOn.mem {S : Set X} {P_up : E → ℝ} {G : X → E} {x : X}
    (h : IsMaximinOn S P_up G x) : x ∈ S := h.1

/-- Every `z ∈ S` has lower prevision at most that of a `Γ`-maximin act `x` on `S`. -/
theorem IsMaximinOn.le {S : Set X} {P_up : E → ℝ} {G : X → E} {x : X}
    (h : IsMaximinOn S P_up G x) {z : X} (hz : z ∈ S) :
    lowerExpectation P_up (G z) ≤ lowerExpectation P_up (G x) := h.2 z hz

end MaximinDefs

section MaximaxDefs
variable {E X : Type*}

/-- An act `x ∈ S` is **maximax** on `S` relative to `P_up` and `G` if it maximizes the upper
prevision `P_up (G z)` over `z ∈ S`. -/
def IsMaximaxOn (S : Set X) (P_up : E → ℝ) (G : X → E) (x : X) : Prop :=
  x ∈ S ∧ ∀ z ∈ S, P_up (G z) ≤ P_up (G x)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsMaximaxOn`. -/
theorem isMaximaxOn_def (S : Set X) (P_up : E → ℝ) (G : X → E) (x : X) :
    IsMaximaxOn S P_up G x = (x ∈ S ∧ ∀ z ∈ S, P_up (G z) ≤ P_up (G x)) := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsMaximaxOn` by membership and upper-prevision
optimality on `S`. -/
@[grind =] theorem isMaximaxOn_iff {S : Set X} {P_up : E → ℝ} {G : X → E} {x : X} :
    IsMaximaxOn S P_up G x ↔ x ∈ S ∧ ∀ z ∈ S, P_up (G z) ≤ P_up (G x) := by rfl

/-- A maximax act on `S` belongs to `S`. -/
theorem IsMaximaxOn.mem {S : Set X} {P_up : E → ℝ} {G : X → E} {x : X}
    (h : IsMaximaxOn S P_up G x) : x ∈ S := h.1

/-- Every `z ∈ S` has upper prevision at most that of a maximax act `x` on `S`. -/
theorem IsMaximaxOn.le {S : Set X} {P_up : E → ℝ} {G : X → E} {x : X}
    (h : IsMaximaxOn S P_up G x) {z : X} (hz : z ∈ S) : P_up (G z) ≤ P_up (G x) := h.2 z hz

end MaximaxDefs

section DecisionCharacterizations

/-- Upper-prevision characterization of maximality: `x` is maximal on `S` iff `x ∈ S` and
`0 ≤ P_up (G x - G z)` for all `z ∈ S`. -/
theorem isMaximalOn_iff_forall_nonneg {E X : Type*} [AddCommGroup E]
    {S : Set X} {P_up : E → ℝ} {G : X → E} {x : X} :
    IsMaximalOn S P_up G x ↔ x ∈ S ∧ ∀ z ∈ S, 0 ≤ P_up (G x - G z) := by
  rw [isMaximalOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  rw [impreciseStrictPref_iff, lowerExpectation_apply, neg_sub, not_lt, neg_nonpos]

/-- Infimum characterization of maximality on `S` under a lower-boundedness guard on
`{P_up (G x - G z) | z ∈ S}`. -/
theorem isMaximalOn_iff_nonneg_sInf {E X : Type*} [AddCommGroup E]
    {S : Set X} {P_up : E → ℝ} {G : X → E} {x : X}
    (hbdd : BddBelow ((fun z ↦ P_up (G x - G z)) '' S)) :
    IsMaximalOn S P_up G x ↔ x ∈ S ∧ 0 ≤ sInf ((fun z ↦ P_up (G x - G z)) '' S) := by
  rw [isMaximalOn_iff_forall_nonneg]
  refine ⟨fun ⟨hx, h⟩ ↦ ⟨hx, le_csInf ⟨_, x, hx, rfl⟩ ?_⟩, fun ⟨hx, hs⟩ ↦ ⟨hx, fun z hz ↦ ?_⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact h z hz
  · exact hs.trans (csInf_le hbdd ⟨z, hz, rfl⟩)

/-- **Credal-dual characterization of maximality**: `x` is maximal on `S` iff `x ∈ S` and for
every competitor `z ∈ S`, some `φ ∈ dominatingExpectations u P_up` ranks `x` weakly above `z`. -/
theorem isMaximalOn_iff_forall_exists_dominatingExpectation {E X : Type*} [AddCommGroup E]
    [Module ℝ E] [PartialOrder E] [IsOrderedAddMonoid E] {u : E} {P_up : E → ℝ}
    (hP : IsSublinearExpectation u P_up) {S : Set X} {G : X → E} {x : X} :
    IsMaximalOn S P_up G x ↔
      x ∈ S ∧ ∀ z ∈ S, ∃ φ ∈ dominatingExpectations u P_up, φ (G z) ≤ φ (G x) := by
  rw [isMaximalOn_iff_forall_nonneg]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨φ, hφ, hφeq⟩ := hP.exists_mem_dominatingExpectations_apply_eq (G x - G z)
    rw [map_sub] at hφeq
    exact ⟨φ, hφ, by linarith⟩
  · rintro ⟨φ, hφ, hle⟩
    have hdom := (mem_dominatingExpectations_iff.mp hφ).2 (G x - G z)
    rw [map_sub] at hdom
    linarith

/-- Supremum characterization of `Γ`-maximinity on `S` under an upper-boundedness guard on
`{lowerExpectation P_up (G z) | z ∈ S}`. -/
theorem isMaximinOn_iff_eq_sSup {E X : Type*} [Neg E]
    {S : Set X} {P_up : E → ℝ} {G : X → E} {x : X}
    (hbdd : BddAbove ((fun z ↦ lowerExpectation P_up (G z)) '' S)) :
    IsMaximinOn S P_up G x ↔
      x ∈ S ∧ lowerExpectation P_up (G x) = sSup ((fun z ↦ lowerExpectation P_up (G z)) '' S) := by
  rw [isMaximinOn_iff]
  refine ⟨fun ⟨hx, h⟩ ↦ ⟨hx, le_antisymm (le_csSup hbdd ⟨x, hx, rfl⟩) ?_⟩,
    fun ⟨hx, heq⟩ ↦ ⟨hx, fun z hz ↦ (le_csSup hbdd ⟨z, hz, rfl⟩).trans_eq heq.symm⟩⟩
  refine csSup_le ⟨_, x, hx, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact h z hz

/-- Supremum characterization of maximaxity on `S` under an upper-boundedness guard on
`{P_up (G z) | z ∈ S}`. -/
theorem isMaximaxOn_iff_eq_sSup {E X : Type*}
    {S : Set X} {P_up : E → ℝ} {G : X → E} {x : X}
    (hbdd : BddAbove ((fun z ↦ P_up (G z)) '' S)) :
    IsMaximaxOn S P_up G x ↔ x ∈ S ∧ P_up (G x) = sSup ((fun z ↦ P_up (G z)) '' S) := by
  rw [isMaximaxOn_iff]
  refine ⟨fun ⟨hx, h⟩ ↦ ⟨hx, le_antisymm (le_csSup hbdd ⟨x, hx, rfl⟩) ?_⟩,
    fun ⟨hx, heq⟩ ↦ ⟨hx, fun z hz ↦ (le_csSup hbdd ⟨z, hz, rfl⟩).trans_eq heq.symm⟩⟩
  refine csSup_le ⟨_, x, hx, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact h z hz

end DecisionCharacterizations

/-! ### 3. Main theorems: maximin implies maximal, linear coincidence, and subset monotonicity -/

section MainTheorems
variable {E X : Type*}

/-- **Maximin implies Maximal**: every `Γ`-maximin act on `S` for a coherent upper prevision
`P_up` (`IsSublinearExpectation u P_up`) is maximal on `S`. -/
theorem IsMaximinOn.isMaximalOn [AddCommGroup E] [Module ℝ E] [Preorder E] {u : E}
    {S : Set X} {P_up : E → ℝ} {G : X → E} {x : X}
    (h : IsMaximinOn S P_up G x) (hP : IsSublinearExpectation u P_up) :
    IsMaximalOn S P_up G x :=
  isMaximalOn_iff_forall_nonneg.mpr ⟨h.mem, fun z hz ↦
    (sub_nonneg.mpr (h.le hz)).trans (hP.sub_le_lowerExpectation_sub (G x) (G z))⟩

/-- **Maximax implies Maximal**: every maximax act on `S` for a coherent upper prevision `P_up`
(`IsSublinearExpectation u P_up`) is maximal on `S`. -/
theorem IsMaximaxOn.isMaximalOn [AddCommGroup E] [Module ℝ E] [Preorder E] {u : E}
    {S : Set X} {P_up : E → ℝ} {G : X → E} {x : X}
    (h : IsMaximaxOn S P_up G x) (hP : IsSublinearExpectation u P_up) :
    IsMaximalOn S P_up G x := by
  rw [isMaximalOn_iff_forall_nonneg]
  refine ⟨h.mem, fun z hz ↦ ?_⟩
  have hle := hP.subadditive (G x - G z) (G z)
  rw [sub_add_cancel] at hle
  linarith [h.le hz]

/-- **Coincidence under linear previsions**: when `P_up` is symmetric under negation
(`∀ e, P_up (-e) = -P_up e`), maximality on `S` is equivalent to `Γ`-maximinity on `S`. -/
theorem isMaximalOn_iff_isMaximinOn_of_map_neg [AddCommGroup E] [Module ℝ E] [Preorder E]
    {u : E} {P_up : E → ℝ} (hP : IsSublinearExpectation u P_up)
    (hlin : ∀ e : E, P_up (-e) = -P_up e) {S : Set X} {G : X → E} {x : X} :
    IsMaximalOn S P_up G x ↔ IsMaximinOn S P_up G x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isMaximalOn hP⟩
  rw [isMaximalOn_iff_forall_nonneg] at h
  rw [isMaximinOn_iff]
  refine ⟨h.1, fun z hz ↦ ?_⟩
  have hxz := h.2 z hz
  have hadd := hP.map_add_of_map_neg (hlin (-G z)) (G x)
  rw [← sub_eq_add_neg] at hadd
  rw [lowerExpectation_apply, lowerExpectation_apply, hlin (G z), hlin (G x)]
  linarith [hlin (G z)]

/-- When `∀ e, P_up (-e) = -P_up e`, `Γ`-maximinity and maximaxity on `S` coincide. -/
theorem isMaximinOn_iff_isMaximaxOn_of_map_neg [Neg E] {P_up : E → ℝ}
    (hlin : ∀ e : E, P_up (-e) = -P_up e) {S : Set X} {G : X → E} {x : X} :
    IsMaximinOn S P_up G x ↔ IsMaximaxOn S P_up G x := by
  simp only [isMaximinOn_iff, isMaximaxOn_iff, lowerExpectation_apply, hlin, neg_neg]

/-- **Subset monotonicity of maximality**: an act maximal on `S₂` remains maximal on any subset
`S₁ ⊆ S₂` containing it. -/
theorem IsMaximalOn.mono [Neg E] [Sub E] {S₁ S₂ : Set X} {P_up : E → ℝ} {G : X → E} {x : X}
    (h : IsMaximalOn S₂ P_up G x) (hS : S₁ ⊆ S₂) (hx : x ∈ S₁) : IsMaximalOn S₁ P_up G x :=
  ⟨hx, fun _ hz ↦ h.not_strictPref (hS hz)⟩

/-- **Subset monotonicity of `Γ`-maximinity**: a `Γ`-maximin act on `S₂` remains `Γ`-maximin on
any subset `S₁ ⊆ S₂` containing it. -/
theorem IsMaximinOn.mono [Neg E] {S₁ S₂ : Set X} {P_up : E → ℝ} {G : X → E} {x : X}
    (h : IsMaximinOn S₂ P_up G x) (hS : S₁ ⊆ S₂) (hx : x ∈ S₁) : IsMaximinOn S₁ P_up G x :=
  ⟨hx, fun _ hz ↦ h.le (hS hz)⟩

/-- **Subset monotonicity of maximaxity**: a maximax act on `S₂` remains maximax on any subset
`S₁ ⊆ S₂` containing it. -/
theorem IsMaximaxOn.mono {S₁ S₂ : Set X} {P_up : E → ℝ} {G : X → E} {x : X}
    (h : IsMaximaxOn S₂ P_up G x) (hS : S₁ ⊆ S₂) (hx : x ∈ S₁) : IsMaximaxOn S₁ P_up G x :=
  ⟨hx, fun _ hz ↦ h.le (hS hz)⟩

end MainTheorems

/-! ### 4. Vacuous decision-criteria characterizations -/

section VacuousDecisionCriteria

open scoped lp ENNReal

/-- Under `vacuousUpperPrevision A`, strict preference `x₁ ≻ x₂` holds if and only if
`0 < sInf ((G x₁ - G x₂) '' A)`. -/
theorem impreciseStrictPref_vacuous_iff {Ω X : Type*} (A : Set Ω) (G : X → ℓ^∞(Ω, ℝ))
    (x₁ x₂ : X) :
    ImpreciseStrictPref (lowerExpectation (vacuousUpperPrevision A)) G x₁ x₂ ↔
      0 < sInf ((G x₁ - G x₂ : ℓ^∞(Ω, ℝ)) '' A) := by
  rw [← conjugateUpper_vacuousLowerPrevision, lowerExpectation_conjugateUpper,
    impreciseStrictPref_iff, vacuousLowerPrevision_apply]

/-- Under `vacuousUpperPrevision A`, `x` is `Γ`-maximin on `S` if and only if `x ∈ S` and
`sInf (G z '' A) ≤ sInf (G x '' A)` for all `z ∈ S`. -/
theorem isMaximinOn_vacuous_iff {Ω X : Type*} (A : Set Ω) (S : Set X) (G : X → ℓ^∞(Ω, ℝ))
    (x : X) :
    IsMaximinOn S (vacuousUpperPrevision A) G x ↔
      x ∈ S ∧ ∀ z ∈ S, sInf (G z '' A) ≤ sInf (G x '' A) := by
  rw [← conjugateUpper_vacuousLowerPrevision, isMaximinOn_iff, lowerExpectation_conjugateUpper]
  simp only [vacuousLowerPrevision_apply]

/-- Under `vacuousUpperPrevision A`, `x` is maximal on `S` if and only if `x ∈ S` and
`0 ≤ sSup ((G x - G z) '' A)` for all `z ∈ S`. -/
theorem isMaximalOn_vacuous_iff {Ω X : Type*} (A : Set Ω) (S : Set X) (G : X → ℓ^∞(Ω, ℝ))
    (x : X) :
    IsMaximalOn S (vacuousUpperPrevision A) G x ↔
      x ∈ S ∧ ∀ z ∈ S, 0 ≤ sSup ((G x - G z : ℓ^∞(Ω, ℝ)) '' A) := by
  rw [isMaximalOn_iff_forall_nonneg]
  simp only [vacuousUpperPrevision_apply]

end VacuousDecisionCriteria

/-! ### 5. Concrete separation witnesses on `Fin 2 → ℝ` and `ℓ^∞(Bool, ℝ)` -/

section SeparationWitnesses

open scoped lp ENNReal

/-- **Strict separation of maximality and `Γ`-maximinity on `Fin 2 → ℝ`**: under
`P_up v = max (v 0) (v 1)` with `G 0 = ![1, 1]` and `G 1 = ![0, 2]`, act `1` is maximal on
`Set.univ` yet not `Γ`-maximin. -/
theorem exists_isMaximalOn_and_not_isMaximinOn_fin2 :
    ∃ (P_up : (Fin 2 → ℝ) → ℝ) (G : Fin 2 → Fin 2 → ℝ) (x : Fin 2),
      IsSublinearExpectation (1 : Fin 2 → ℝ) P_up ∧
        IsMaximalOn Set.univ P_up G x ∧ ¬ IsMaximinOn Set.univ P_up G x := by
  let P_up : (Fin 2 → ℝ) → ℝ := fun v ↦ max (v 0) (v 1)
  let G : Fin 2 → Fin 2 → ℝ := fun i ↦ if i = 0 then ![1, 1] else ![0, 2]
  refine ⟨P_up, G, 1, isSublinearExpectation_max_fin2, ?_, ?_⟩
  · rw [isMaximalOn_iff_forall_nonneg]
    refine ⟨mem_univ 1, fun z _ ↦ ?_⟩
    fin_cases z <;> simp [P_up, G]
  · intro hmin
    have hle := hmin.le (mem_univ (0 : Fin 2))
    simp only [P_up, G, lowerExpectation_max_fin2] at hle
    norm_num at hle

/-- **Negative maximality witness on `Fin 2 → ℝ`**: under `P_up v = max (v 0) (v 1)`, the act
`![0, 0]` is strictly preferred against by `![1, 1]` and hence fails `IsMaximalOn`. -/
theorem exists_not_isMaximalOn_of_impreciseStrictPref_fin2 :
    ∃ (P_up : (Fin 2 → ℝ) → ℝ) (G : Fin 2 → Fin 2 → ℝ) (x₁ x₂ : Fin 2),
      IsSublinearExpectation (1 : Fin 2 → ℝ) P_up ∧
        ImpreciseStrictPref (lowerExpectation P_up) G x₁ x₂ ∧
          ¬ IsMaximalOn Set.univ P_up G x₂ := by
  let P_up : (Fin 2 → ℝ) → ℝ := fun v ↦ max (v 0) (v 1)
  let G : Fin 2 → Fin 2 → ℝ := fun i ↦ if i = 0 then ![0, 0] else ![1, 1]
  have hpref : ImpreciseStrictPref (lowerExpectation P_up) G 1 0 := by
    rw [impreciseStrictPref_iff, lowerExpectation_max_fin2]
    simp [G]
  exact ⟨P_up, G, 1, 0, isSublinearExpectation_max_fin2, hpref,
    fun hmax ↦ hmax.not_strictPref (mem_univ 1) hpref⟩

/-- **Positive `Γ`-maximin and maximax separation witness on `Fin 2 → ℝ`**: under
`P_up v = max (v 0) (v 1)` with `G 0 = ![1, 1]` and `G 1 = ![0, 2]`, act `0` is `Γ`-maximin and
act `1` is maximax on `Set.univ` with `0 ≠ 1`. -/
theorem exists_isMaximinOn_and_isMaximaxOn_fin2 :
    ∃ (P_up : (Fin 2 → ℝ) → ℝ) (G : Fin 2 → Fin 2 → ℝ) (x₀ x₁ : Fin 2),
      IsSublinearExpectation (1 : Fin 2 → ℝ) P_up ∧
        IsMaximinOn Set.univ P_up G x₀ ∧ IsMaximaxOn Set.univ P_up G x₁ ∧ x₀ ≠ x₁ := by
  let P_up : (Fin 2 → ℝ) → ℝ := fun v ↦ max (v 0) (v 1)
  let G : Fin 2 → Fin 2 → ℝ := fun i ↦ if i = 0 then ![1, 1] else ![0, 2]
  refine ⟨P_up, G, 0, 1, isSublinearExpectation_max_fin2, ⟨mem_univ 0, fun z _ ↦ ?_⟩,
    ⟨mem_univ 1, fun z _ ↦ ?_⟩, by decide⟩
  · fin_cases z <;> simp [P_up, G]
  · fin_cases z <;> simp [P_up, G]

private lemma vacuousLowerPrevision_univ_bool_eq (g : ℓ^∞(Bool, ℝ)) :
    vacuousLowerPrevision (Set.univ : Set Bool) g = min (g false) (g true) := by
  have himg : g '' (Set.univ : Set Bool) = {g false, g true} := by
    ext y; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_insert_iff,
      Set.mem_singleton_iff, Bool.exists_bool]; tauto
  rw [vacuousLowerPrevision_apply, himg, csInf_pair]

private lemma vacuousUpperPrevision_univ_bool_eq (g : ℓ^∞(Bool, ℝ)) :
    vacuousUpperPrevision (Set.univ : Set Bool) g = max (g false) (g true) := by
  have himg : g '' (Set.univ : Set Bool) = {g false, g true} := by
    ext y; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_insert_iff,
      Set.mem_singleton_iff, Bool.exists_bool]; tauto
  rw [vacuousUpperPrevision_apply, himg, csSup_pair]

/-- **Three-act hierarchy witness on `ℓ^∞(Bool, ℝ)`**: under `vacuousUpperPrevision Set.univ`,
the gain map `G 0 = (1, 1)`, `G 1 = (0, 3)`, `G 2 = (1/2, 2)` makes act `0` `Γ`-maximin, act `1`
maximax, and all three acts maximal, so act `2` is maximal yet neither `Γ`-maximin nor maximax. -/
theorem exists_isMaximalOn_not_isMaximinOn_not_isMaximaxOn_bool :
    ∃ (G : Fin 3 → ℓ^∞(Bool, ℝ)),
      IsMaximinOn Set.univ (vacuousUpperPrevision (Set.univ : Set Bool)) G 0 ∧
      IsMaximaxOn Set.univ (vacuousUpperPrevision (Set.univ : Set Bool)) G 1 ∧
      (∀ i : Fin 3, IsMaximalOn Set.univ (vacuousUpperPrevision (Set.univ : Set Bool)) G i) ∧
      ¬ IsMaximinOn Set.univ (vacuousUpperPrevision (Set.univ : Set Bool)) G 2 ∧
      ¬ IsMaximaxOn Set.univ (vacuousUpperPrevision (Set.univ : Set Bool)) G 2 := by
  let G : Fin 3 → ℓ^∞(Bool, ℝ)
    | 0 => twoValGamble {true} 1 1
    | 1 => twoValGamble {true} 3 0
    | 2 => twoValGamble {true} 2 (2⁻¹)
  have hU := isSublinearExpectation_vacuousUpperPrevision
    (Set.univ_nonempty : (Set.univ : Set Bool).Nonempty)
  have hmin0 : IsMaximinOn Set.univ (vacuousUpperPrevision (Set.univ : Set Bool)) G 0 := by
    rw [isMaximinOn_vacuous_iff]
    refine ⟨mem_univ 0, fun z _ ↦ ?_⟩
    rw [← vacuousLowerPrevision_apply, ← vacuousLowerPrevision_apply,
      vacuousLowerPrevision_univ_bool_eq, vacuousLowerPrevision_univ_bool_eq]
    fin_cases z <;> simp [G]; norm_num
  have hmax1 : IsMaximaxOn Set.univ (vacuousUpperPrevision (Set.univ : Set Bool)) G 1 := by
    rw [isMaximaxOn_iff]
    refine ⟨mem_univ 1, fun z _ ↦ ?_⟩
    rw [vacuousUpperPrevision_univ_bool_eq, vacuousUpperPrevision_univ_bool_eq]
    fin_cases z <;> simp [G]; norm_num
  have hmax2 : IsMaximalOn Set.univ (vacuousUpperPrevision (Set.univ : Set Bool)) G 2 := by
    rw [isMaximalOn_vacuous_iff]
    refine ⟨mem_univ 2, fun z _ ↦ ?_⟩
    rw [← vacuousUpperPrevision_apply, vacuousUpperPrevision_univ_bool_eq]
    fin_cases z <;> simp [G]
  refine ⟨G, hmin0, hmax1, fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i
    · exact hmin0.isMaximalOn hU
    · exact hmax1.isMaximalOn hU
    · exact hmax2
  · intro h2
    have hle := (isMaximinOn_vacuous_iff _ _ _ _).mp h2 |>.2 0 (mem_univ 0)
    rw [← vacuousLowerPrevision_apply, ← vacuousLowerPrevision_apply,
      vacuousLowerPrevision_univ_bool_eq, vacuousLowerPrevision_univ_bool_eq] at hle
    simp [G] at hle; norm_num at hle
  · intro h2
    have hle := h2.le (mem_univ 1)
    rw [vacuousUpperPrevision_univ_bool_eq, vacuousUpperPrevision_univ_bool_eq] at hle
    simp [G] at hle; norm_num at hle

/-- **Three-act `Γ`-maximin without `E`-admissibility on `ℓ^∞(Bool, ℝ)`**: for `G 0 = (2, 0)`,
`G 1 = (0, 2)`, and `G 2 = (3/4, 3/4)` under `vacuousUpperPrevision Set.univ`, act `2` is uniquely
`Γ`-maximin (and maximal), yet no `φ ∈ credalSet (vacuousLowerPrevision Set.univ)` satisfies
`∀ z, φ (G z) ≤ φ (G 2)`. -/
theorem exists_isMaximinOn_not_eAdmissible_bool :
    ∃ (G : Fin 3 → ℓ^∞(Bool, ℝ)),
      IsMaximinOn Set.univ (vacuousUpperPrevision (Set.univ : Set Bool)) G 2 ∧
      (∀ z : Fin 3, IsMaximinOn Set.univ (vacuousUpperPrevision (Set.univ : Set Bool)) G z →
        z = 2) ∧
      ¬ ∃ φ ∈ credalSet (vacuousLowerPrevision (Set.univ : Set Bool)),
          ∀ z : Fin 3, φ (G z) ≤ φ (G 2) := by
  let G : Fin 3 → ℓ^∞(Bool, ℝ)
    | 0 => twoValGamble {true} 0 2
    | 1 => twoValGamble {true} 2 0
    | 2 => twoValGamble {true} (3 / 4) (3 / 4)
  have hmin2 : IsMaximinOn Set.univ (vacuousUpperPrevision (Set.univ : Set Bool)) G 2 := by
    rw [isMaximinOn_vacuous_iff]
    refine ⟨mem_univ 2, fun z _ ↦ ?_⟩
    rw [← vacuousLowerPrevision_apply, ← vacuousLowerPrevision_apply,
      vacuousLowerPrevision_univ_bool_eq, vacuousLowerPrevision_univ_bool_eq]
    fin_cases z <;> simp [G] <;> norm_num
  refine ⟨G, hmin2, fun z hz ↦ ?_, ?_⟩
  · have hle := (isMaximinOn_vacuous_iff _ _ _ _).mp hz |>.2 2 (mem_univ 2)
    rw [← vacuousLowerPrevision_apply, ← vacuousLowerPrevision_apply,
      vacuousLowerPrevision_univ_bool_eq, vacuousLowerPrevision_univ_bool_eq] at hle
    fin_cases z <;> simp [G] at hle <;> try norm_num at hle
    rfl
  · rintro ⟨φ, hφ, hadm⟩
    obtain ⟨p, -, hp⟩ := (mem_credalSet_vacuousLowerPrevision_univ_bool_iff φ).mp hφ
    have h0 := hadm 0; have h1 := hadm 1
    rw [hp (G 0), hp (G 2)] at h0; rw [hp (G 1), hp (G 2)] at h1
    simp only [G, twoValGamble_apply, Set.mem_singleton_iff, Bool.false_eq_true,
      ↓reduceIte] at h0 h1
    linarith

end SeparationWitnesses

end PaperLib.ProbabilityTheory
