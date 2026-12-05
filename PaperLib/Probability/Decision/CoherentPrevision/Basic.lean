module

public import PaperLib.Analysis.Normed.BanachLattice.LpOrder
public import PaperLib.Probability.SublinearExpectation.Duality
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import TauCeti.Topology.ContinuousMap.Bounded.AddContent

import PaperLib.GroupTheory.Amenable.Coamenable
import Mathlib.Tactic.Linarith

/-!
# Walley Coherent Lower and Upper Previsions, Linear Previsions, and Credal Duality

This module formalizes Walley's theory of coherent lower and upper previsions on bounded real-valued
gambles `ℓ^∞(Ω, ℝ)` over an arbitrary nonempty sample space `Ω`:

1. **Ordered vector space and gamble calculus on `ℓ^∞(Ω, ℝ)`**: `IsOrderedAddMonoid` on
   `ℓ^∞(Ω, ℝ)`, range infimum/supremum bounds, indicator gambles `indicatorGamble`, and two-valued
   gambles `twoValGamble`.
2. **Walley linear previsions and finitely additive probability contents**:
   `IsWalleyLinearPrevision`, equivalence with normalized positive linear functionals
   `ℓ^∞(Ω, ℝ) →ₚ[ℝ] ℝ`, embedding into `IsSublinearExpectation 1`, and the bijection
   `walleyLinearPrevisionEquivProbContent` onto normalized nonnegative
   `AddContent ℝ (Set.univ : Set (Set Ω))` via `PositiveLinearMap.addContentEquiv`.
3. **Coherent lower previsions and Hahn–Banach credal duality**: `IsWalleyCoherentLowerPrevision`,
   conjugate upper prevision `conjugateUpper`, the Walley–Peng equivalence
   `IsWalleyCoherentLowerPrevision P_low ↔ IsSublinearExpectation 1 (conjugateUpper P_low)`,
   credal dual identification `credalSet_eq_dominatingExpectations`, lower-envelope attainment and
   representation, and the linear-coherence characterization.
4. **Vacuous previsions and `Bool` separation witnesses**: `vacuousLowerPrevision` and
   `vacuousUpperPrevision` on nonempty `A : Set Ω`, indicator and two-valued gamble evaluations, and
   a `Bool` separation witness distinguishing vacuous coherent lower previsions from linear ones.

## Main declarations

* `PaperLib.ProbabilityTheory.instIsOrderedAddMonoidLpReal`,
  `PaperLib.ProbabilityTheory.bddBelow_range_lp`, `PaperLib.ProbabilityTheory.bddAbove_range_lp`,
  `PaperLib.ProbabilityTheory.sInf_range_le_apply`,
  `PaperLib.ProbabilityTheory.apply_le_sSup_range`,
  `PaperLib.ProbabilityTheory.sInf_range_smul_one`,
  `PaperLib.ProbabilityTheory.sSup_range_smul_one`,
  `PaperLib.ProbabilityTheory.indicatorGamble`, `PaperLib.ProbabilityTheory.twoValGamble`:
  ordered gamble calculus on `ℓ^∞(Ω, ℝ)`.
* `PaperLib.ProbabilityTheory.IsWalleyLinearPrevision`,
  `PaperLib.ProbabilityTheory.isWalleyLinearPrevision_iff_exists_positiveLinearMap`,
  `PaperLib.ProbabilityTheory.probOf`, `PaperLib.ProbabilityTheory.toProbContent`,
  `PaperLib.ProbabilityTheory.walleyLinearPrevisionEquivProbContent`: Walley linear previsions and
  finitely additive probability content bijection.
* `PaperLib.ProbabilityTheory.IsWalleyCoherentLowerPrevision`,
  `PaperLib.ProbabilityTheory.conjugateUpper`,
  `PaperLib.ProbabilityTheory.isWalleyCoherentLowerPrevision_iff_isSublinearExpectation`,
  `PaperLib.ProbabilityTheory.IsWalleyCoherentLowerPrevision.abs_sub_le`,
  `PaperLib.ProbabilityTheory.IsWalleyCoherentLowerPrevision.abs_conjugateUpper_sub_le`,
  `PaperLib.ProbabilityTheory.credalSet`,
  `PaperLib.ProbabilityTheory.credalSet_eq_dominatingExpectations`,
  `PaperLib.ProbabilityTheory.IsWalleyCoherentLowerPrevision.exists_mem_credalSet_eq`,
  `PaperLib.ProbabilityTheory.IsWalleyCoherentLowerPrevision.eq_sInf_credalSet`,
  `PaperLib.ProbabilityTheory.lowerEnvelope_isWalleyCoherentLowerPrevision`,
  `PaperLib.ProbabilityTheory.conjugateUpper_lowerEnvelope`,
  `PaperLib.ProbabilityTheory.isWalleyLinearPrevision_iff_forall_eq_conjugateUpper`: Walley–Peng
  coherence equivalence and Hahn–Banach credal lower-envelope duality.
* `PaperLib.ProbabilityTheory.vacuousLowerPrevision`,
  `PaperLib.ProbabilityTheory.vacuousUpperPrevision`,
  `PaperLib.ProbabilityTheory.isWalleyCoherentLowerPrevision_vacuousLowerPrevision`,
  `PaperLib.ProbabilityTheory.isSublinearExpectation_vacuousUpperPrevision`,
  `PaperLib.ProbabilityTheory.evalPositiveLinearMap`,
  `PaperLib.ProbabilityTheory.credalSet_vacuousLowerPrevision_eq`,
  `PaperLib.ProbabilityTheory.mem_credalSet_vacuousLowerPrevision_eval`,
  `PaperLib.ProbabilityTheory.isWalleyLinearPrevision_vacuousLowerPrevision_iff`,
  `PaperLib.ProbabilityTheory.mem_credalSet_vacuousLowerPrevision_univ_bool_iff`,
  `PaperLib.ProbabilityTheory.not_isWalleyLinearPrevision_vacuousLowerPrevision_bool`,
  `PaperLib.ProbabilityTheory.prodGamble`, `PaperLib.ProbabilityTheory.fstGamble`,
  `PaperLib.ProbabilityTheory.sndGamble`,
  `PaperLib.ProbabilityTheory.vacuousLowerPrevision_prodGamble`,
  `PaperLib.ProbabilityTheory.vacuousLowerPrevision_prodGamble_eq_lifted`,
  `PaperLib.ProbabilityTheory.exists_vacuousLowerPrevision_prodGamble_ne_mul_bool`: vacuous
  previsions, `Bool` separation witnesses, and vacuous product-box factorisation.

## References

* Peter Walley, *Statistical Reasoning with Imprecise Probabilities*, Springer, 1991.
  DOI: `10.1007/978-1-4899-3472-7`.
* Bruno de Finetti, *Theory of Probability*, John Wiley & Sons, 2017.
  DOI: `10.1002/9781119286387`.
* Peter M. Williams, *Notes on conditional previsions*, International Journal of Approximate
  Reasoning, 2007. DOI: `10.1016/j.ijar.2006.07.019`.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped lp ENNReal BoundedContinuousFunction Pointwise

namespace PaperLib.ProbabilityTheory

/-! ### 1. Ordered vector space and gamble calculus on `ℓ^∞(Ω, ℝ)` -/

section OrderedLpGambles

/-- Coordinatewise order compatibility with addition on `ℓ^∞(Ω, ℝ)`. -/
scoped instance instIsOrderedAddMonoidLpReal {Ω : Type*} : IsOrderedAddMonoid (ℓ^∞(Ω, ℝ)) where
  add_le_add_left _ _ hab c ω := add_le_add (hab ω) (le_refl (c ω))

/-- Every bounded gamble `f : ℓ^∞(Ω, ℝ)` has range bounded below in `ℝ`. -/
theorem bddBelow_range_lp {Ω : Type*} (f : ℓ^∞(Ω, ℝ)) : BddBelow (Set.range f) :=
  ⟨-‖f‖, by
    rintro _ ⟨ω, rfl⟩
    exact neg_le_of_abs_le (lp.norm_apply_le_norm ENNReal.top_ne_zero f ω)⟩

/-- Every bounded gamble `f : ℓ^∞(Ω, ℝ)` has range bounded above in `ℝ`. -/
theorem bddAbove_range_lp {Ω : Type*} (f : ℓ^∞(Ω, ℝ)) : BddAbove (Set.range f) :=
  ⟨‖f‖, by
    rintro _ ⟨ω, rfl⟩
    exact (le_abs_self _).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero f ω)⟩

/-- The range infimum of `f : ℓ^∞(Ω, ℝ)` bounds every coordinate `f ω` from below. -/
theorem sInf_range_le_apply {Ω : Type*} (f : ℓ^∞(Ω, ℝ)) (ω : Ω) : sInf (Set.range f) ≤ f ω :=
  csInf_le (bddBelow_range_lp f) ⟨ω, rfl⟩

/-- Every coordinate `f ω` of `f : ℓ^∞(Ω, ℝ)` bounds the range supremum from below. -/
theorem apply_le_sSup_range {Ω : Type*} (f : ℓ^∞(Ω, ℝ)) (ω : Ω) : f ω ≤ sSup (Set.range f) :=
  le_csSup (bddAbove_range_lp f) ⟨ω, rfl⟩

section NonemptyRange
variable {Ω : Type*} [Nonempty Ω]

private theorem le_sInf_range {f : ℓ^∞(Ω, ℝ)} {c : ℝ} (h : ∀ ω, c ≤ f ω) :
    c ≤ sInf (Set.range f) :=
  le_csInf (Set.range_nonempty f) (Set.forall_mem_range.mpr h)

private theorem range_smul_one_eq (c : ℝ) : Set.range (c • (1 : ℓ^∞(Ω, ℝ))) = {c} := by
  ext y
  simp only [Set.mem_range, lp.coeFn_smul, lp.infty_coeFn_one, Pi.smul_apply, Pi.one_apply,
    smul_eq_mul, mul_one, Set.mem_singleton_iff, exists_const]
  exact eq_comm

/-- The range infimum of the constant gamble `c • 1` on a nonempty space `Ω` equals `c`. -/
theorem sInf_range_smul_one (c : ℝ) : sInf (Set.range (c • (1 : ℓ^∞(Ω, ℝ)))) = c := by
  rw [range_smul_one_eq, csInf_singleton]

/-- The range supremum of the constant gamble `c • 1` on a nonempty space `Ω` equals `c`. -/
theorem sSup_range_smul_one (c : ℝ) : sSup (Set.range (c • (1 : ℓ^∞(Ω, ℝ)))) = c := by
  rw [range_smul_one_eq, csSup_singleton]

end NonemptyRange

private theorem sInf_range_neg {Ω : Type*} (f : ℓ^∞(Ω, ℝ)) :
    sInf (Set.range (-f)) = -sSup (Set.range f) := by
  have hneg : Set.range (-f) = -(Set.range f) := by
    ext y
    simp only [Set.mem_range, lp.coeFn_neg, Pi.neg_apply, Set.mem_neg]
    exact ⟨fun ⟨ω, hω⟩ ↦ ⟨ω, by linarith⟩, fun ⟨ω, hω⟩ ↦ ⟨ω, by linarith⟩⟩
  rw [hneg, Real.sInf_neg]

/-- The indicator gamble `I_A ∈ ℓ^∞(Ω, ℝ)` taking `1` on `A : Set Ω` and `0` outside `A`. -/
noncomputable def indicatorGamble {Ω : Type*} (A : Set Ω) : ℓ^∞(Ω, ℝ) :=
  lp.ofForallNormLe (A.indicator (1 : Ω → ℝ)) 1 fun ω ↦ by
    classical by_cases hω : ω ∈ A <;> simp [hω]

/-- Function-level unfolding of `indicatorGamble A`. -/
theorem indicatorGamble_def {Ω : Type*} (A : Set Ω) :
    (indicatorGamble A : Ω → ℝ) = A.indicator (1 : Ω → ℝ) := lp.ofForallNormLe_def _ _ _

/-- Pointwise evaluation of `indicatorGamble A` at `ω : Ω`. -/
@[simp, grind =] theorem indicatorGamble_apply {Ω : Type*} (A : Set Ω) (ω : Ω) :
    indicatorGamble A ω = A.indicator (1 : Ω → ℝ) ω := lp.ofForallNormLe_apply _ _ _ ω

/-- The indicator gamble of the empty event is `0`. -/
@[simp] theorem indicatorGamble_empty {Ω : Type*} : indicatorGamble (∅ : Set Ω) = 0 :=
  lp.ext <| by ext ω; simp [indicatorGamble_apply]

/-- The indicator gamble of `Set.univ` is the constant unit gamble `1`. -/
@[simp] theorem indicatorGamble_univ {Ω : Type*} : indicatorGamble (Set.univ : Set Ω) = 1 :=
  lp.ext <| by ext ω; simp [indicatorGamble_apply]

/-- Indicator gambles add on disjoint events `A` and `B`. -/
theorem indicatorGamble_union_of_disjoint {Ω : Type*} {A B : Set Ω} (hAB : Disjoint A B) :
    indicatorGamble (A ∪ B) = indicatorGamble A + indicatorGamble B :=
  lp.ext <| by ext ω; simp [indicatorGamble_apply, Set.indicator_union_of_disjoint hAB]

/-- Indicator gamble of the complement equals `1 - indicatorGamble A`. -/
theorem indicatorGamble_compl {Ω : Type*} (A : Set Ω) :
    indicatorGamble Aᶜ = 1 - indicatorGamble A :=
  lp.ext <| by
    ext ω
    rw [lp.coeFn_sub, lp.infty_coeFn_one, Pi.sub_apply, Pi.one_apply, indicatorGamble_apply,
      indicatorGamble_apply]
    by_cases hω : ω ∈ A <;> simp [hω]

/-- Every indicator gamble is pointwise nonnegative. -/
theorem indicatorGamble_nonneg {Ω : Type*} (A : Set Ω) : 0 ≤ indicatorGamble A := fun ω ↦ by
  change (0 : ℝ) ≤ indicatorGamble A ω
  rw [indicatorGamble_apply]
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω

/-- Every indicator gamble is bounded pointwise above by `1`. -/
theorem indicatorGamble_le_one {Ω : Type*} (A : Set Ω) : indicatorGamble A ≤ 1 := fun ω ↦ by
  change indicatorGamble A ω ≤ (1 : ℝ)
  rw [indicatorGamble_apply]
  by_cases hω : ω ∈ A <;> simp [hω, zero_le_one]

/-- Two-valued gamble `(a - b) • indicatorGamble A + b • 1` equal to `a` on `A` and `b` off `A`. -/
noncomputable def twoValGamble {Ω : Type*} (A : Set Ω) (a b : ℝ) : ℓ^∞(Ω, ℝ) :=
  (a - b) • indicatorGamble A + b • 1

/-- Algebraic unfolding of `twoValGamble A a b`. -/
theorem twoValGamble_def {Ω : Type*} (A : Set Ω) (a b : ℝ) :
    twoValGamble A a b = (a - b) • indicatorGamble A + b • 1 := by rfl

/-- Pointwise evaluation of `twoValGamble A a b` at `ω : Ω`. -/
@[simp, grind =] theorem twoValGamble_apply {Ω : Type*} (A : Set Ω) (a b : ℝ) (ω : Ω)
    [Decidable (ω ∈ A)] :
    twoValGamble A a b ω = if ω ∈ A then a else b := by
  classical
  rw [twoValGamble_def, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, lp.infty_coeFn_one]
  by_cases hω : ω ∈ A <;> simp [indicatorGamble_apply, hω]

end OrderedLpGambles

/-! ### 2. Walley linear previsions and finitely additive probability contents -/

section LinearPrevisions

/-- A functional `P : ℓ^∞(Ω, ℝ) → ℝ` is a **Walley linear prevision** if it satisfies positivity
(`sInf (Set.range g) ≤ P g`), real scalar homogeneity (`P (c • g) = c * P g`), and additivity
(`P (g + h) = P g + P h`). -/
def IsWalleyLinearPrevision {Ω : Type*} (P : ℓ^∞(Ω, ℝ) → ℝ) : Prop :=
  (∀ g : ℓ^∞(Ω, ℝ), sInf (Set.range g) ≤ P g) ∧
    (∀ (c : ℝ) (g : ℓ^∞(Ω, ℝ)), P (c • g) = c * P g) ∧
    (∀ g h : ℓ^∞(Ω, ℝ), P (g + h) = P g + P h)

section
variable {Ω : Type*}

/-- Definitional equality unfolding `IsWalleyLinearPrevision P`. -/
theorem isWalleyLinearPrevision_def (P : ℓ^∞(Ω, ℝ) → ℝ) :
    IsWalleyLinearPrevision P =
      ((∀ g : ℓ^∞(Ω, ℝ), sInf (Set.range g) ≤ P g) ∧
        (∀ (c : ℝ) (g : ℓ^∞(Ω, ℝ)), P (c • g) = c * P g) ∧
        (∀ g h : ℓ^∞(Ω, ℝ), P (g + h) = P g + P h)) := by rfl

/-- Characterization of `IsWalleyLinearPrevision P` by positivity, homogeneity, and additivity. -/
@[grind =] theorem isWalleyLinearPrevision_iff {P : ℓ^∞(Ω, ℝ) → ℝ} :
    IsWalleyLinearPrevision P ↔
      (∀ g : ℓ^∞(Ω, ℝ), sInf (Set.range g) ≤ P g) ∧
        (∀ (c : ℝ) (g : ℓ^∞(Ω, ℝ)), P (c • g) = c * P g) ∧
        (∀ g h : ℓ^∞(Ω, ℝ), P (g + h) = P g + P h) := Iff.rfl

/-- Positivity projection `sInf (Set.range g) ≤ P g` for a Walley linear prevision. -/
theorem IsWalleyLinearPrevision.positivity {P : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyLinearPrevision P) (g : ℓ^∞(Ω, ℝ)) : sInf (Set.range g) ≤ P g := hP.1 g

/-- Real scalar homogeneity `P (c • g) = c * P g` for a Walley linear prevision. -/
theorem IsWalleyLinearPrevision.map_smul {P : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyLinearPrevision P) (c : ℝ) (g : ℓ^∞(Ω, ℝ)) : P (c • g) = c * P g := hP.2.1 c g

/-- Additivity `P (g + h) = P g + P h` for a Walley linear prevision. -/
theorem IsWalleyLinearPrevision.map_add {P : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyLinearPrevision P) (g h : ℓ^∞(Ω, ℝ)) : P (g + h) = P g + P h := hP.2.2 g h

/-- Every Walley linear prevision maps `0` to `0`. -/
theorem IsWalleyLinearPrevision.map_zero {P : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyLinearPrevision P) : P 0 = 0 := by simpa using hP.map_smul 0 0

/-- Every Walley linear prevision satisfies `P (-g) = -P g`. -/
theorem IsWalleyLinearPrevision.map_neg {P : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyLinearPrevision P) (g : ℓ^∞(Ω, ℝ)) : P (-g) = -P g := by
  simpa using hP.map_smul (-1) g

/-- Every Walley linear prevision maps `g - h` to `P g - P h`. -/
theorem IsWalleyLinearPrevision.map_sub {P : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyLinearPrevision P) (g h : ℓ^∞(Ω, ℝ)) : P (g - h) = P g - P h := by
  rw [sub_eq_add_neg, hP.map_add, hP.map_neg, sub_eq_add_neg]

/-- Upper range bound `P g ≤ sSup (Set.range g)` for a Walley linear prevision. -/
theorem IsWalleyLinearPrevision.apply_le_sSup {P : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyLinearPrevision P) (g : ℓ^∞(Ω, ℝ)) : P g ≤ sSup (Set.range g) := by
  have h := hP.positivity (-g); rw [sInf_range_neg, hP.map_neg] at h; linarith

/-- Every Walley linear prevision is self-conjugate: `lowerExpectation P = P`. -/
theorem IsWalleyLinearPrevision.lowerExpectation_eq {P : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyLinearPrevision P) : lowerExpectation P = P := by
  ext g; rw [lowerExpectation_apply, hP.map_neg, neg_neg]

end

section
variable {Ω : Type*} [Nonempty Ω]

/-- Every Walley linear prevision maps nonnegative gambles to nonnegative reals. -/
theorem IsWalleyLinearPrevision.map_nonneg {P : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyLinearPrevision P) {g : ℓ^∞(Ω, ℝ)} (hg : 0 ≤ g) : 0 ≤ P g :=
  (le_sInf_range fun ω ↦ hg ω).trans (hP.positivity g)

/-- Constant-preservation `P (c • 1) = c` for a Walley linear prevision. -/
theorem IsWalleyLinearPrevision.apply_smul_one {P : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyLinearPrevision P) (c : ℝ) : P (c • 1) = c := by
  have hlow := hP.positivity (c • (1 : ℓ^∞(Ω, ℝ)))
  have hup := hP.apply_le_sSup (c • (1 : ℓ^∞(Ω, ℝ)))
  rw [sInf_range_smul_one] at hlow; rw [sSup_range_smul_one] at hup; linarith

/-- Unit normalization `P 1 = 1` for a Walley linear prevision. -/
theorem IsWalleyLinearPrevision.apply_one {P : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyLinearPrevision P) : P 1 = 1 := by simpa using hP.apply_smul_one 1

/-- Every Walley linear prevision is order-monotone on `ℓ^∞(Ω, ℝ)`. -/
theorem IsWalleyLinearPrevision.monotone {P : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyLinearPrevision P) : Monotone P := fun g h hgh ↦ by
  have hnonneg : 0 ≤ P (h - g) := hP.map_nonneg fun ω ↦ sub_nonneg.mpr (hgh ω)
  rw [hP.map_sub] at hnonneg; linarith

/-- Every Walley linear prevision is a sublinear expectation on `ℓ^∞(Ω, ℝ)` relative to `1`. -/
theorem IsWalleyLinearPrevision.isSublinearExpectation {P : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyLinearPrevision P) : IsSublinearExpectation (1 : ℓ^∞(Ω, ℝ)) P :=
  isSublinearExpectation_iff.mpr
    ⟨isNonlinearExpectation_iff.mpr ⟨hP.monotone, hP.apply_smul_one⟩,
      Subadditive.isSublinear_iff.mpr
        ⟨fun g h ↦ (hP.map_add g h).le, fun c g _ ↦ hP.map_smul c g⟩⟩

/-- Equivalence between Walley linear previsions and normalized positive linear functionals on
`ℓ^∞(Ω, ℝ)`. -/
theorem isWalleyLinearPrevision_iff_exists_positiveLinearMap (P : ℓ^∞(Ω, ℝ) → ℝ) :
    IsWalleyLinearPrevision P ↔
      ∃ φ : ℓ^∞(Ω, ℝ) →ₚ[ℝ] ℝ, φ 1 = 1 ∧ ∀ g : ℓ^∞(Ω, ℝ), P g = φ g := by
  refine ⟨fun hP ↦ ?_, ?_⟩
  · let φ : ℓ^∞(Ω, ℝ) →ₚ[ℝ] ℝ :=
      PositiveLinearMap.mk₀ { toFun := P, map_add' := hP.map_add, map_smul' := hP.map_smul }
        fun _ hg ↦ hP.map_nonneg hg
    exact ⟨φ, hP.apply_one, fun _ ↦ rfl⟩
  · rintro ⟨φ, hφ1, hP⟩
    refine isWalleyLinearPrevision_iff.mpr ⟨fun g ↦ ?_, fun c g ↦ ?_, fun g h ↦ ?_⟩
    · have hle : sInf (Set.range g) • (1 : ℓ^∞(Ω, ℝ)) ≤ g := fun ω ↦ by
        simpa [smul_eq_mul] using sInf_range_le_apply g ω
      have hmono := OrderHomClass.mono φ hle
      rwa [map_smul, hφ1, smul_eq_mul, mul_one, ← hP g] at hmono
    · rw [hP, hP, map_smul, smul_eq_mul]
    · rw [hP, hP, hP, map_add]

end

/-- Induced event probability `probOf P A := P (indicatorGamble A)` for `P : ℓ^∞(Ω, ℝ) → ℝ`. -/
noncomputable def probOf {Ω : Type*} (P : ℓ^∞(Ω, ℝ) → ℝ) (A : Set Ω) : ℝ := P (indicatorGamble A)

/-- Function-level unfolding of `probOf P`. -/
theorem probOf_def {Ω : Type*} (P : ℓ^∞(Ω, ℝ) → ℝ) :
    probOf P = fun A ↦ P (indicatorGamble A) := by rfl

/-- Pointwise evaluation `probOf P A = P (indicatorGamble A)`. -/
@[simp, grind =] theorem probOf_apply {Ω : Type*} (P : ℓ^∞(Ω, ℝ) → ℝ) (A : Set Ω) :
    probOf P A = P (indicatorGamble A) := by rfl

/-- Empty-set vanishing `probOf P ∅ = 0` for a Walley linear prevision `P`. -/
theorem probOf_empty {Ω : Type*} {P : ℓ^∞(Ω, ℝ) → ℝ} (hP : IsWalleyLinearPrevision P) :
    probOf P ∅ = 0 := by rw [probOf_apply, indicatorGamble_empty, hP.map_zero]

/-- Finite additivity of `probOf P` on disjoint events. -/
theorem probOf_union_of_disjoint {Ω : Type*} {P : ℓ^∞(Ω, ℝ) → ℝ} (hP : IsWalleyLinearPrevision P)
    {A B : Set Ω} (hAB : Disjoint A B) :
    probOf P (A ∪ B) = probOf P A + probOf P B := by
  rw [probOf_apply, indicatorGamble_union_of_disjoint hAB, hP.map_add, probOf_apply, probOf_apply]

/-- Bundle `probOf P` as a finitely additive content `AddContent ℝ (Set.univ : Set (Set Ω))`. -/
noncomputable def toProbContent {Ω : Type*} {P : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyLinearPrevision P) : AddContent ℝ (Set.univ : Set (Set Ω)) :=
  isSetRing_univ.addContent_of_union (probOf P) (probOf_empty hP)
    fun _ _ hAB ↦ probOf_union_of_disjoint hP hAB

/-- Evaluation of `toProbContent hP` on any event `A : Set Ω`. -/
@[simp, grind =] theorem toProbContent_apply {Ω : Type*} {P : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyLinearPrevision P) (A : Set Ω) : toProbContent hP A = probOf P A := by rfl

variable {Ω : Type*} [Nonempty Ω]

/-- Nonnegativity of `probOf P A` for a Walley linear prevision `P`. -/
theorem probOf_nonneg {P : ℓ^∞(Ω, ℝ) → ℝ} (hP : IsWalleyLinearPrevision P) (A : Set Ω) :
    0 ≤ probOf P A := by rw [probOf_apply]; exact hP.map_nonneg (indicatorGamble_nonneg A)

/-- Unit mass `probOf P Set.univ = 1` for a Walley linear prevision `P`. -/
theorem probOf_univ {P : ℓ^∞(Ω, ℝ) → ℝ} (hP : IsWalleyLinearPrevision P) :
    probOf P Set.univ = 1 := by rw [probOf_apply, indicatorGamble_univ, hP.apply_one]

/-- Upper unit bound `probOf P A ≤ 1` for a Walley linear prevision `P`. -/
theorem probOf_le_one {P : ℓ^∞(Ω, ℝ) → ℝ} (hP : IsWalleyLinearPrevision P) (A : Set Ω) :
    probOf P A ≤ 1 := by
  rw [probOf_apply, ← hP.apply_one]; exact hP.monotone (indicatorGamble_le_one A)

/-- Complement identity `probOf P Aᶜ = 1 - probOf P A` for a Walley linear prevision `P`. -/
theorem probOf_compl {P : ℓ^∞(Ω, ℝ) → ℝ} (hP : IsWalleyLinearPrevision P) (A : Set Ω) :
    probOf P Aᶜ = 1 - probOf P A := by
  rw [probOf_apply, indicatorGamble_compl, hP.map_sub, hP.apply_one, probOf_apply]

/-- Nonnegativity of `toProbContent hP` on all events. -/
theorem toProbContent_nonneg {P : ℓ^∞(Ω, ℝ) → ℝ} (hP : IsWalleyLinearPrevision P)
    (A : Set Ω) : 0 ≤ toProbContent hP A := probOf_nonneg hP A

/-- Normalization `toProbContent hP Set.univ = 1`. -/
theorem toProbContent_univ {P : ℓ^∞(Ω, ℝ) → ℝ} (hP : IsWalleyLinearPrevision P) :
    toProbContent hP Set.univ = 1 := probOf_univ hP

/-- **Bijection between Walley linear previsions and normalized nonnegative contents**:
Walley linear previsions on `ℓ^∞(Ω, ℝ)` are in canonical bijection with normalized nonnegative
finitely additive real contents on `Set.univ : Set (Set Ω)`. -/
noncomputable def walleyLinearPrevisionEquivProbContent :
    {P : ℓ^∞(Ω, ℝ) → ℝ // IsWalleyLinearPrevision P} ≃
      {ν : AddContent ℝ (Set.univ : Set (Set Ω)) // (∀ A, 0 ≤ ν A) ∧ ν Set.univ = 1} where
  toFun P := ⟨toProbContent P.2, toProbContent_nonneg P.2, toProbContent_univ P.2⟩
  invFun ν :=
    let _ : TopologicalSpace Ω := ⊥
    have : DiscreteTopology Ω := ⟨rfl⟩
    let eL : ℓ^∞(Ω, ℝ) ≃ₗ[ℝ] (Ω →ᵇ ℝ) := (lpBCFₗᵢ ℝ ℝ).toLinearEquiv
    let mBCF := (PositiveLinearMap.addContentEquiv Ω).symm ⟨ν.1, ν.2.1⟩
    ⟨fun g ↦ mBCF (eL g), by
      let φ : ℓ^∞(Ω, ℝ) →ₚ[ℝ] ℝ :=
        { toLinearMap := mBCF.toLinearMap.comp eL.toLinearMap
          monotone' := fun _ _ h ↦ mBCF.monotone' fun ω ↦ h ω }
      refine (isWalleyLinearPrevision_iff_exists_positiveLinearMap _).mpr ⟨φ, ?_, fun _ ↦ rfl⟩
      change mBCF (eL 1) = 1
      have he1 : eL 1 = 1 := BoundedContinuousFunction.ext fun _ ↦ rfl
      rw [he1, PositiveLinearMap.addContentEquiv_symm_apply_one, ν.2.2]⟩
  left_inv P := by
    ext g
    let _ : TopologicalSpace Ω := ⊥
    have : DiscreteTopology Ω := ⟨rfl⟩
    let eL : ℓ^∞(Ω, ℝ) ≃ₗ[ℝ] (Ω →ᵇ ℝ) := (lpBCFₗᵢ ℝ ℝ).toLinearEquiv
    obtain ⟨m, -, hm⟩ := (isWalleyLinearPrevision_iff_exists_positiveLinearMap P.1).mp P.2
    let mBCF : (Ω →ᵇ ℝ) →ₚ[ℝ] ℝ :=
      { toLinearMap := m.toLinearMap.comp eL.symm.toLinearMap
        monotone' := fun _ _ h ↦ m.monotone' fun ω ↦ h ω }
    have hm_eq :
        (PositiveLinearMap.addContentEquiv Ω) mBCF =
          ⟨toProbContent P.2, toProbContent_nonneg P.2⟩ := by
      ext A
      simp only [PositiveLinearMap.coe_addContentEquiv_apply, LinearMap.toAddContent_apply,
        toProbContent_apply, probOf_apply]
      change m (eL.symm (BoundedContinuousFunction.indicator A (isClopen_discrete A))) =
        P.1 (indicatorGamble A)
      have hind : eL.symm (BoundedContinuousFunction.indicator A (isClopen_discrete A)) =
          indicatorGamble A := lp.ext <| funext fun ω ↦ by
        change BoundedContinuousFunction.indicator A (isClopen_discrete A) ω =
          indicatorGamble A ω
        simp [BoundedContinuousFunction.indicator_apply, indicatorGamble_apply]
      rw [hind, hm]
    have hsymm := congrArg (PositiveLinearMap.addContentEquiv Ω).symm hm_eq
    rw [(PositiveLinearMap.addContentEquiv Ω).symm_apply_apply] at hsymm
    change (PositiveLinearMap.addContentEquiv Ω).symm
      ⟨toProbContent P.2, toProbContent_nonneg P.2⟩ (eL g) = P.1 g
    rw [← hsymm]
    change m (eL.symm (eL g)) = P.1 g
    rw [eL.symm_apply_apply, hm]
  right_inv ν := by
    ext A
    let _ : TopologicalSpace Ω := ⊥
    have : DiscreteTopology Ω := ⟨rfl⟩
    let eL : ℓ^∞(Ω, ℝ) ≃ₗ[ℝ] (Ω →ᵇ ℝ) := (lpBCFₗᵢ ℝ ℝ).toLinearEquiv
    simp only [toProbContent_apply, probOf_apply]
    change (PositiveLinearMap.addContentEquiv Ω).symm ⟨ν.1, ν.2.1⟩
      (eL (indicatorGamble A)) = ν.1 A
    have hind : eL (indicatorGamble A) =
        BoundedContinuousFunction.indicator A (isClopen_discrete A) := by
      ext ω
      change indicatorGamble A ω = BoundedContinuousFunction.indicator A (isClopen_discrete A) ω
      simp [BoundedContinuousFunction.indicator_apply, indicatorGamble_apply]
    rw [hind, PositiveLinearMap.addContentEquiv_symm_apply_indicator]

/-- Evaluation of the underlying `AddContent` under `walleyLinearPrevisionEquivProbContent`. -/
@[simp] theorem coe_walleyLinearPrevisionEquivProbContent_apply
    (P : {P : ℓ^∞(Ω, ℝ) → ℝ // IsWalleyLinearPrevision P}) :
    (walleyLinearPrevisionEquivProbContent P).1 = toProbContent P.2 := by rfl

/-- Evaluating `walleyLinearPrevisionEquivProbContent.symm ν` on `indicatorGamble A` recovers
the content value `ν.1 A`. -/
@[simp] theorem walleyLinearPrevisionEquivProbContent_symm_apply_indicatorGamble
    (ν : {ν : AddContent ℝ (Set.univ : Set (Set Ω)) // (∀ A, 0 ≤ ν A) ∧ ν Set.univ = 1})
    (A : Set Ω) :
    (walleyLinearPrevisionEquivProbContent.symm ν).1 (indicatorGamble A) = ν.1 A := by
  have h := congrArg (fun x ↦ x.1 A) (walleyLinearPrevisionEquivProbContent.apply_symm_apply ν)
  simpa only [coe_walleyLinearPrevisionEquivProbContent_apply, toProbContent_apply,
    probOf_apply] using h

/-- Two Walley linear previsions agreeing on all event indicators `indicatorGamble A` coincide
everywhere on `ℓ^∞(Ω, ℝ)`. -/
theorem eq_of_probOf_eq {P Q : ℓ^∞(Ω, ℝ) → ℝ} (hP : IsWalleyLinearPrevision P)
    (hQ : IsWalleyLinearPrevision Q) (hPQ : ∀ A : Set Ω, probOf P A = probOf Q A) : P = Q := by
  have hcont : walleyLinearPrevisionEquivProbContent ⟨P, hP⟩ =
      walleyLinearPrevisionEquivProbContent ⟨Q, hQ⟩ := by ext A; exact hPQ A
  exact congrArg Subtype.val (walleyLinearPrevisionEquivProbContent.injective hcont)

end LinearPrevisions

/-! ### 3. Coherent lower and upper previsions and Hahn–Banach credal duality -/

section CoherentLowerPrevisions

/-- A functional `P_low : ℓ^∞(Ω, ℝ) → ℝ` is a **Walley coherent lower prevision** if it satisfies
positivity (`sInf (Set.range g) ≤ P_low g`), strict positive homogeneity (`0 < c → P_low (c • g) =
c * P_low g`), and superadditivity (`P_low g + P_low h ≤ P_low (g + h)`). -/
def IsWalleyCoherentLowerPrevision {Ω : Type*} (P_low : ℓ^∞(Ω, ℝ) → ℝ) : Prop :=
  (∀ g : ℓ^∞(Ω, ℝ), sInf (Set.range g) ≤ P_low g) ∧
    (∀ (c : ℝ), 0 < c → ∀ g : ℓ^∞(Ω, ℝ), P_low (c • g) = c * P_low g) ∧
    (∀ g h : ℓ^∞(Ω, ℝ), P_low g + P_low h ≤ P_low (g + h))

section
variable {Ω : Type*}

/-- Definitional equality unfolding `IsWalleyCoherentLowerPrevision P_low`. -/
theorem isWalleyCoherentLowerPrevision_def (P_low : ℓ^∞(Ω, ℝ) → ℝ) :
    IsWalleyCoherentLowerPrevision P_low =
      ((∀ g : ℓ^∞(Ω, ℝ), sInf (Set.range g) ≤ P_low g) ∧
        (∀ (c : ℝ), 0 < c → ∀ g : ℓ^∞(Ω, ℝ), P_low (c • g) = c * P_low g) ∧
        (∀ g h : ℓ^∞(Ω, ℝ), P_low g + P_low h ≤ P_low (g + h))) := by rfl

/-- Equivalence characterization of `IsWalleyCoherentLowerPrevision P_low`. -/
@[grind =] theorem isWalleyCoherentLowerPrevision_iff {P_low : ℓ^∞(Ω, ℝ) → ℝ} :
    IsWalleyCoherentLowerPrevision P_low ↔
      (∀ g : ℓ^∞(Ω, ℝ), sInf (Set.range g) ≤ P_low g) ∧
        (∀ (c : ℝ), 0 < c → ∀ g : ℓ^∞(Ω, ℝ), P_low (c • g) = c * P_low g) ∧
        (∀ g h : ℓ^∞(Ω, ℝ), P_low g + P_low h ≤ P_low (g + h)) := Iff.rfl

/-- Positivity projection `sInf (Set.range g) ≤ P_low g` for a coherent lower prevision. -/
theorem IsWalleyCoherentLowerPrevision.positivity {P_low : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyCoherentLowerPrevision P_low) (g : ℓ^∞(Ω, ℝ)) :
    sInf (Set.range g) ≤ P_low g := hP.1 g

/-- Positive homogeneity `P_low (c • g) = c * P_low g` for `0 < c`. -/
theorem IsWalleyCoherentLowerPrevision.map_smul_pos {P_low : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyCoherentLowerPrevision P_low) {c : ℝ} (hc : 0 < c) (g : ℓ^∞(Ω, ℝ)) :
    P_low (c • g) = c * P_low g := hP.2.1 c hc g

/-- Superadditivity `P_low g + P_low h ≤ P_low (g + h)` for a coherent lower prevision. -/
theorem IsWalleyCoherentLowerPrevision.superadditive {P_low : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyCoherentLowerPrevision P_low) (g h : ℓ^∞(Ω, ℝ)) :
    P_low g + P_low h ≤ P_low (g + h) := hP.2.2 g h

/-- Every Walley linear prevision is in particular a coherent lower prevision. -/
theorem IsWalleyLinearPrevision.isWalleyCoherentLowerPrevision {P : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyLinearPrevision P) : IsWalleyCoherentLowerPrevision P :=
  ⟨hP.positivity, fun c _ g ↦ hP.map_smul c g, fun g h ↦ (hP.map_add g h).ge⟩

end

end CoherentLowerPrevisions

section ConjugateUpperDefs

/-- **Conjugate upper prevision** `P_up g := -P_low (-g)` associated to `P_low : ℓ^∞(Ω, ℝ) → ℝ`. -/
noncomputable def conjugateUpper {Ω : Type*} (P_low : ℓ^∞(Ω, ℝ) → ℝ) (g : ℓ^∞(Ω, ℝ)) : ℝ :=
  -P_low (-g)

/-- Function-level unfolding of `conjugateUpper P_low`. -/
theorem conjugateUpper_def {Ω : Type*} (P_low : ℓ^∞(Ω, ℝ) → ℝ) :
    conjugateUpper P_low = fun g ↦ -P_low (-g) := by rfl

/-- Pointwise evaluation `conjugateUpper P_low g = -P_low (-g)`. -/
@[simp, grind =] theorem conjugateUpper_apply {Ω : Type*} (P_low : ℓ^∞(Ω, ℝ) → ℝ)
    (g : ℓ^∞(Ω, ℝ)) : conjugateUpper P_low g = -P_low (-g) := by rfl

/-- Peng's conjugate lower expectation of `conjugateUpper P_low` recovers `P_low`. -/
theorem lowerExpectation_conjugateUpper {Ω : Type*} (P_low : ℓ^∞(Ω, ℝ) → ℝ) :
    lowerExpectation (conjugateUpper P_low) = P_low := by
  ext g; rw [lowerExpectation_apply, conjugateUpper_apply, neg_neg, neg_neg]

/-- Range supremum bound `conjugateUpper P_low g ≤ sSup (Set.range g)`. -/
theorem IsWalleyCoherentLowerPrevision.conjugateUpper_le_sSup {Ω : Type*} {P_low : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyCoherentLowerPrevision P_low) (g : ℓ^∞(Ω, ℝ)) :
    conjugateUpper P_low g ≤ sSup (Set.range g) := by
  have h := hP.positivity (-g); rw [sInf_range_neg] at h; rw [conjugateUpper_apply]; linarith

end ConjugateUpperDefs

section WalleyPengEquivalence

variable {Ω : Type*} [Nonempty Ω]

private theorem monotone_of_walleyCoherent {P_low : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyCoherentLowerPrevision P_low) : Monotone P_low := by
  intro g h hgh
  have h0 : 0 ≤ P_low (h - g) :=
    (le_sInf_range fun ω ↦ sub_nonneg.mpr (hgh ω)).trans (hP.positivity (h - g))
  have hsup := hP.superadditive g (h - g)
  rw [add_sub_cancel] at hsup; linarith

/-- **Walley–Peng Equivalence Theorem**: `P_low` is a Walley coherent lower prevision on `ℓ^∞(Ω, ℝ)`
if and only if its conjugate upper prevision `conjugateUpper P_low` is a sublinear expectation
relative to the constant unit gamble `1`. -/
theorem isWalleyCoherentLowerPrevision_iff_isSublinearExpectation (P_low : ℓ^∞(Ω, ℝ) → ℝ) :
    IsWalleyCoherentLowerPrevision P_low ↔
      IsSublinearExpectation (1 : ℓ^∞(Ω, ℝ)) (conjugateUpper P_low) := by
  refine ⟨fun hP ↦ ?_, fun hU ↦ ?_⟩
  · have hmono : Monotone P_low := monotone_of_walleyCoherent hP
    have hzero : P_low 0 = 0 := by
      have h2 := hP.map_smul_pos zero_lt_two 0; rw [smul_zero] at h2; linarith
    have hone_ge : 1 ≤ P_low 1 := by
      have hs : sInf (Set.range (1 : ℓ^∞(Ω, ℝ))) = 1 := by
        have h := sInf_range_smul_one (Ω := Ω) 1
        rwa [one_smul] at h
      exact hs.symm.le.trans (hP.positivity 1)
    have hneg_one_ge : -1 ≤ P_low (-1) := by
      have hs : sInf (Set.range (-1 : ℓ^∞(Ω, ℝ))) = -1 := by
        simpa using sInf_range_smul_one (Ω := Ω) (-1)
      exact hs.symm.le.trans (hP.positivity (-1))
    have hsum_one : P_low 1 + P_low (-1) ≤ 0 := by
      have h := hP.superadditive 1 (-1); rwa [add_neg_cancel, hzero] at h
    have hP1 : P_low 1 = 1 := by linarith
    have hPm1 : P_low (-1) = -1 := by linarith
    refine isSublinearExpectation_iff_unit_neg_unit.mpr ⟨?_, ?_, ?_, ?_⟩
    · intro g h hgh; rw [conjugateUpper_apply, conjugateUpper_apply]
      exact neg_le_neg (hmono (neg_le_neg hgh))
    · refine Subadditive.isSublinear_iff.mpr ⟨fun g h ↦ ?_, fun c g hc ↦ ?_⟩
      · rw [conjugateUpper_apply, conjugateUpper_apply, conjugateUpper_apply, neg_add]
        linarith [hP.superadditive (-g) (-h)]
      · rcases hc.eq_or_lt with rfl | hc_pos
        · simp [conjugateUpper_apply, hzero]
        · rw [conjugateUpper_apply, conjugateUpper_apply, ← smul_neg,
            hP.map_smul_pos hc_pos (-g)]
          ring
    · rw [conjugateUpper_apply, hPm1, neg_neg]
    · rw [conjugateUpper_apply, neg_neg, hP1]
  · refine isWalleyCoherentLowerPrevision_iff.mpr ⟨fun g ↦ ?_, fun c hc g ↦ ?_, fun g h ↦ ?_⟩
    · have hle : sInf (Set.range g) • (1 : ℓ^∞(Ω, ℝ)) ≤ g := fun ω ↦ by
        simpa [smul_eq_mul] using sInf_range_le_apply g ω
      have hmono := hU.lowerExpectation_mono hle
      rwa [hU.lowerExpectation_smul_unit, lowerExpectation_conjugateUpper] at hmono
    · have hsmul := hU.lowerExpectation_smul_of_nonneg hc.le g
      rwa [lowerExpectation_conjugateUpper] at hsmul
    · have hadd := hU.add_lowerExpectation_le g h
      rwa [lowerExpectation_conjugateUpper] at hadd

/-- Monotonicity of a Walley coherent lower prevision on `ℓ^∞(Ω, ℝ)`. -/
theorem IsWalleyCoherentLowerPrevision.monotone {P_low : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyCoherentLowerPrevision P_low) : Monotone P_low := monotone_of_walleyCoherent hP

/-- Positive homogeneity for all nonnegative scalars `0 ≤ c` (`c = 0` included). -/
theorem IsWalleyCoherentLowerPrevision.apply_smul_of_nonneg {P_low : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyCoherentLowerPrevision P_low) {c : ℝ} (hc : 0 ≤ c) (g : ℓ^∞(Ω, ℝ)) :
    P_low (c • g) = c * P_low g := by
  have h := ((isWalleyCoherentLowerPrevision_iff_isSublinearExpectation P_low).mp
    hP).lowerExpectation_smul_of_nonneg hc g
  rwa [lowerExpectation_conjugateUpper] at h

/-- Constant additivity `P_low (g + μ • 1) = P_low g + μ` for a coherent lower prevision. -/
theorem IsWalleyCoherentLowerPrevision.apply_add_smul_one {P_low : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyCoherentLowerPrevision P_low) (g : ℓ^∞(Ω, ℝ)) (μ : ℝ) :
    P_low (g + μ • 1) = P_low g + μ := by
  have h := ((isWalleyCoherentLowerPrevision_iff_isSublinearExpectation P_low).mp
    hP).lowerExpectation_add_smul g μ
  rwa [lowerExpectation_conjugateUpper] at h

/-- Mixed superadditivity `P_low g + conjugateUpper P_low h ≤ conjugateUpper P_low (g + h)`. -/
theorem IsWalleyCoherentLowerPrevision.add_conjugateUpper_le {P_low : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyCoherentLowerPrevision P_low) (g h : ℓ^∞(Ω, ℝ)) :
    P_low g + conjugateUpper P_low h ≤ conjugateUpper P_low (g + h) := by
  have hle := ((isWalleyCoherentLowerPrevision_iff_isSublinearExpectation P_low).mp
    hP).lowerExpectation_add_le g h
  rwa [lowerExpectation_conjugateUpper] at hle

/-- Fundamental lower-upper ordering `P_low g ≤ conjugateUpper P_low g`. -/
theorem IsWalleyCoherentLowerPrevision.apply_le_conjugateUpper {P_low : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyCoherentLowerPrevision P_low) (g : ℓ^∞(Ω, ℝ)) :
    P_low g ≤ conjugateUpper P_low g := by
  have hle := ((isWalleyCoherentLowerPrevision_iff_isSublinearExpectation P_low).mp
    hP).lowerExpectation_le g
  rwa [lowerExpectation_conjugateUpper] at hle

/-- Every coherent lower prevision maps `0` to `0`. -/
theorem IsWalleyCoherentLowerPrevision.apply_zero {P_low : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyCoherentLowerPrevision P_low) : P_low 0 = 0 := by
  have h := hP.apply_smul_of_nonneg le_rfl (0 : ℓ^∞(Ω, ℝ))
  rwa [zero_smul, zero_mul] at h

/-- Every coherent lower prevision maps `c • 1` to `c`. -/
theorem IsWalleyCoherentLowerPrevision.apply_smul_one {P_low : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyCoherentLowerPrevision P_low) (c : ℝ) : P_low (c • 1) = c := by
  simpa [hP.apply_zero] using hP.apply_add_smul_one 0 c

/-- Every coherent lower prevision maps `1` to `1`. -/
theorem IsWalleyCoherentLowerPrevision.apply_one {P_low : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyCoherentLowerPrevision P_low) : P_low 1 = 1 := by
  simpa using hP.apply_smul_one 1

/-- Every coherent lower prevision is `1`-Lipschitz in the supremum norm on `ℓ^∞(Ω, ℝ)`. -/
theorem IsWalleyCoherentLowerPrevision.abs_sub_le {P_low : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyCoherentLowerPrevision P_low) (g h : ℓ^∞(Ω, ℝ)) :
    |P_low g - P_low h| ≤ ‖g - h‖ := by
  have hle : ∀ a b : ℓ^∞(Ω, ℝ), P_low a ≤ P_low b + ‖a - b‖ := fun a b ↦ by
    have hpt : a ≤ b + ‖a - b‖ • (1 : ℓ^∞(Ω, ℝ)) := fun ω ↦ by
      have hn : a ω - b ω ≤ ‖a - b‖ := (le_abs_self _).trans <| by
        simpa [Real.norm_eq_abs, lp.coeFn_sub, Pi.sub_apply] using
          lp.norm_apply_le_norm ENNReal.top_ne_zero (a - b) ω
      change a ω ≤ b ω + ‖a - b‖ * 1; linarith
    simpa [hP.apply_add_smul_one] using hP.monotone hpt
  exact abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add'.mpr (hle g h),
      sub_le_iff_le_add'.mpr (by simpa [norm_sub_rev] using hle h g)⟩

/-- Every conjugate upper prevision of a coherent lower prevision is `1`-Lipschitz on
`ℓ^∞(Ω, ℝ)`. -/
theorem IsWalleyCoherentLowerPrevision.abs_conjugateUpper_sub_le {P_low : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyCoherentLowerPrevision P_low) (g h : ℓ^∞(Ω, ℝ)) :
    |conjugateUpper P_low g - conjugateUpper P_low h| ≤ ‖g - h‖ := by
  have heq : |conjugateUpper P_low g - conjugateUpper P_low h| = |P_low (-h) - P_low (-g)| := by
    rw [conjugateUpper_apply, conjugateUpper_apply]; ring_nf
  have hnorm : ‖(-h) - (-g)‖ = ‖g - h‖ := by
    rw [sub_neg_eq_add, neg_add_eq_sub]
  rw [heq, ← hnorm]
  exact hP.abs_sub_le (-h) (-g)

end WalleyPengEquivalence

section CredalDuality

/-- The **credal set** `ℳ(P_low)` of normalized positive linear functionals dominating `P_low`
on `ℓ^∞(Ω, ℝ)`. -/
def credalSet {Ω : Type*} (P_low : ℓ^∞(Ω, ℝ) → ℝ) : Set (ℓ^∞(Ω, ℝ) →ₚ[ℝ] ℝ) :=
  {φ : ℓ^∞(Ω, ℝ) →ₚ[ℝ] ℝ | φ 1 = 1 ∧ ∀ g : ℓ^∞(Ω, ℝ), P_low g ≤ φ g}

/-- Definitional unfolding of `credalSet P_low`. -/
theorem credalSet_def {Ω : Type*} (P_low : ℓ^∞(Ω, ℝ) → ℝ) :
    credalSet P_low =
      {φ : ℓ^∞(Ω, ℝ) →ₚ[ℝ] ℝ | φ 1 = 1 ∧ ∀ g : ℓ^∞(Ω, ℝ), P_low g ≤ φ g} := by rfl

/-- Membership characterization for `credalSet P_low`. -/
@[grind =] theorem mem_credalSet_iff {Ω : Type*} {P_low : ℓ^∞(Ω, ℝ) → ℝ}
    {φ : ℓ^∞(Ω, ℝ) →ₚ[ℝ] ℝ} :
    φ ∈ credalSet P_low ↔ φ 1 = 1 ∧ ∀ g : ℓ^∞(Ω, ℝ), P_low g ≤ φ g := Iff.rfl

/-- Exact identification of `credalSet P_low` with Peng's algebraic credal dual
`dominatingExpectations 1 (conjugateUpper P_low)`. -/
theorem credalSet_eq_dominatingExpectations {Ω : Type*} (P_low : ℓ^∞(Ω, ℝ) → ℝ) :
    credalSet P_low = dominatingExpectations (1 : ℓ^∞(Ω, ℝ)) (conjugateUpper P_low) := by
  ext φ
  rw [mem_credalSet_iff, mem_dominatingExpectations_iff]
  refine and_congr_right fun _ ↦ ⟨fun h g ↦ ?_, fun h g ↦ ?_⟩
  · have hneg := h (-g); rw [map_neg] at hneg; rw [conjugateUpper_apply]; linarith
  · have hneg := h (-g); rw [map_neg, conjugateUpper_apply, neg_neg] at hneg; linarith

/-- **Converse lower-envelope coherence**: the pointwise infimum of any nonempty family of Walley
linear previsions is a coherent lower prevision on `ℓ^∞(Ω, ℝ)`. -/
theorem lowerEnvelope_isWalleyCoherentLowerPrevision {Ω : Type*} {M₀ : Set (ℓ^∞(Ω, ℝ) → ℝ)}
    (hne : M₀.Nonempty) (hlin : ∀ P ∈ M₀, IsWalleyLinearPrevision P) :
    IsWalleyCoherentLowerPrevision (fun g ↦ sInf ((fun P ↦ P g) '' M₀)) := by
  refine isWalleyCoherentLowerPrevision_iff.mpr ⟨fun g ↦ ?_, fun c hc g ↦ ?_, fun g h ↦ ?_⟩
  · exact le_csInf (hne.image _) (by rintro _ ⟨P, hP, rfl⟩; exact (hlin P hP).positivity g)
  · have himg : (fun P ↦ P (c • g)) '' M₀ = c • ((fun P ↦ P g) '' M₀) := by
      ext y; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
      exact ⟨fun ⟨P, hP, hPg⟩ ↦
        ⟨P g, ⟨P, hP, rfl⟩, by rw [(hlin P hP).map_smul c g] at hPg; exact hPg⟩,
        fun ⟨_, ⟨P, hP, rfl⟩, hPg⟩ ↦ ⟨P, hP, by rw [(hlin P hP).map_smul c g, hPg]⟩⟩
    rw [himg, Real.sInf_smul_of_nonneg hc.le, smul_eq_mul]
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    have hbd : ∀ a : ℓ^∞(Ω, ℝ), BddBelow ((fun Q : ℓ^∞(Ω, ℝ) → ℝ ↦ Q a) '' M₀) := fun a ↦
      ⟨sInf (Set.range a), by rintro _ ⟨Q, hQ, rfl⟩; exact (hlin Q hQ).positivity a⟩
    change _ ≤ P (g + h)
    rw [(hlin P hP).map_add]
    exact add_le_add (csInf_le (hbd g) ⟨P, hP, rfl⟩) (csInf_le (hbd h) ⟨P, hP, rfl⟩)

/-- The conjugate upper prevision of the lower envelope of a family of Walley linear previsions
is the corresponding pointwise supremum. -/
theorem conjugateUpper_lowerEnvelope {Ω : Type*} {M₀ : Set (ℓ^∞(Ω, ℝ) → ℝ)}
    (hlin : ∀ P ∈ M₀, IsWalleyLinearPrevision P) (g : ℓ^∞(Ω, ℝ)) :
    conjugateUpper (fun f ↦ sInf ((fun P ↦ P f) '' M₀)) g =
      sSup ((fun P ↦ P g) '' M₀) := by
  have himg : (fun P : ℓ^∞(Ω, ℝ) → ℝ ↦ P (-g)) '' M₀ = -((fun P ↦ P g) '' M₀) := by
    ext y; simp only [Set.mem_image, Set.mem_neg]
    exact ⟨fun ⟨P, hP, hPg⟩ ↦ ⟨P, hP, by rw [(hlin P hP).map_neg g] at hPg; linarith⟩,
      fun ⟨P, hP, hPg⟩ ↦ ⟨P, hP, by rw [(hlin P hP).map_neg g]; linarith⟩⟩
  rw [conjugateUpper_apply, himg, Real.sInf_neg, neg_neg]

variable {Ω : Type*} [Nonempty Ω]

/-- **Lower-envelope attainment**: for any coherent lower prevision `P_low` and gamble `g`, there
exists `φ ∈ credalSet P_low` with `φ g = P_low g`. -/
theorem IsWalleyCoherentLowerPrevision.exists_mem_credalSet_eq {P_low : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyCoherentLowerPrevision P_low) (g : ℓ^∞(Ω, ℝ)) :
    ∃ φ ∈ credalSet P_low, φ g = P_low g := by
  have hU := (isWalleyCoherentLowerPrevision_iff_isSublinearExpectation P_low).mp hP
  obtain ⟨φ, hφ, hφg⟩ := hU.exists_mem_dominatingExpectations_apply_eq_lowerExpectation g
  rw [← credalSet_eq_dominatingExpectations] at hφ
  rw [lowerExpectation_conjugateUpper] at hφg
  exact ⟨φ, hφ, hφg⟩

/-- **Lower-envelope representation**: every coherent lower prevision equals
`sInf ((fun φ ↦ φ g) '' credalSet P_low)`. -/
theorem IsWalleyCoherentLowerPrevision.eq_sInf_credalSet {P_low : ℓ^∞(Ω, ℝ) → ℝ}
    (hP : IsWalleyCoherentLowerPrevision P_low) (g : ℓ^∞(Ω, ℝ)) :
    P_low g = sInf ((fun φ : ℓ^∞(Ω, ℝ) →ₚ[ℝ] ℝ ↦ φ g) '' credalSet P_low) := by
  have hU := (isWalleyCoherentLowerPrevision_iff_isSublinearExpectation P_low).mp hP
  have hpt := congrFun hU.lowerExpectation_eq_lowerLinearEnvelope_dominatingExpectations g
  rwa [lowerExpectation_conjugateUpper, lowerLinearEnvelope_apply,
    ← credalSet_eq_dominatingExpectations] at hpt

/-- **Linearity vs self-conjugate coherence**: `P` is a Walley linear prevision if and only if
`P` is a coherent lower prevision coinciding everywhere with its conjugate upper prevision. -/
theorem isWalleyLinearPrevision_iff_forall_eq_conjugateUpper (P : ℓ^∞(Ω, ℝ) → ℝ) :
    IsWalleyLinearPrevision P ↔
      IsWalleyCoherentLowerPrevision P ∧ ∀ g : ℓ^∞(Ω, ℝ), P g = conjugateUpper P g := by
  refine ⟨fun hP ↦ ⟨hP.isWalleyCoherentLowerPrevision, fun g ↦ ?_⟩, ?_⟩
  · rw [conjugateUpper_apply, hP.map_neg, neg_neg]
  · rintro ⟨hP, heq⟩
    have hU := (isWalleyCoherentLowerPrevision_iff_isSublinearExpectation P).mp hP
    have hPeq : conjugateUpper P = P := funext fun g ↦ (heq g).symm
    rw [hPeq] at hU
    have hneg : ∀ g : ℓ^∞(Ω, ℝ), P (-g) = -P g := fun g ↦ by
      have hg := heq (-g); rw [conjugateUpper_apply, neg_neg] at hg; linarith
    obtain ⟨φ, hφ1, hφ⟩ := hU.exists_positiveLinearMap_eq_iff_forall_map_neg.mpr hneg
    exact (isWalleyLinearPrevision_iff_exists_positiveLinearMap P).mpr ⟨φ, hφ1, hφ⟩

end CredalDuality

/-! ### 4. Vacuous previsions and `Bool` separation witnesses -/

section VacuousPrevisions

/-- **Vacuous lower prevision** on `A : Set Ω`: `vacuousLowerPrevision A g := sInf (g '' A)`. -/
noncomputable def vacuousLowerPrevision {Ω : Type*} (A : Set Ω) (g : ℓ^∞(Ω, ℝ)) : ℝ :=
  sInf (g '' A)

/-- Function-level unfolding of `vacuousLowerPrevision A`. -/
theorem vacuousLowerPrevision_def {Ω : Type*} (A : Set Ω) :
    vacuousLowerPrevision A = fun g : ℓ^∞(Ω, ℝ) ↦ sInf (g '' A) := by rfl

/-- Pointwise evaluation `vacuousLowerPrevision A g = sInf (g '' A)`. -/
@[simp, grind =] theorem vacuousLowerPrevision_apply {Ω : Type*} (A : Set Ω)
    (g : ℓ^∞(Ω, ℝ)) : vacuousLowerPrevision A g = sInf (g '' A) := by rfl

/-- **Vacuous upper prevision** on `A : Set Ω`: `vacuousUpperPrevision A g := sSup (g '' A)`. -/
noncomputable def vacuousUpperPrevision {Ω : Type*} (A : Set Ω) (g : ℓ^∞(Ω, ℝ)) : ℝ :=
  sSup (g '' A)

/-- Function-level unfolding of `vacuousUpperPrevision A`. -/
theorem vacuousUpperPrevision_def {Ω : Type*} (A : Set Ω) :
    vacuousUpperPrevision A = fun g : ℓ^∞(Ω, ℝ) ↦ sSup (g '' A) := by rfl

/-- Pointwise evaluation `vacuousUpperPrevision A g = sSup (g '' A)`. -/
@[simp, grind =] theorem vacuousUpperPrevision_apply {Ω : Type*} (A : Set Ω)
    (g : ℓ^∞(Ω, ℝ)) : vacuousUpperPrevision A g = sSup (g '' A) := by rfl

/-- The conjugate upper prevision of `vacuousLowerPrevision A` is `vacuousUpperPrevision A`. -/
theorem conjugateUpper_vacuousLowerPrevision {Ω : Type*} (A : Set Ω) :
    conjugateUpper (vacuousLowerPrevision A) = vacuousUpperPrevision A := by
  ext g
  rw [conjugateUpper_apply, vacuousLowerPrevision_apply, vacuousUpperPrevision_apply]
  have himg : (-g) '' A = -(g '' A) := by
    ext y
    simp only [Set.mem_image, lp.coeFn_neg, Pi.neg_apply, Set.mem_neg]
    exact ⟨fun ⟨ω, hω, h⟩ ↦ ⟨ω, hω, by linarith⟩, fun ⟨ω, hω, h⟩ ↦ ⟨ω, hω, by linarith⟩⟩
  rw [himg, Real.sInf_neg, neg_neg]

/-- For every nonempty `A : Set Ω`, `vacuousLowerPrevision A` is a coherent lower prevision. -/
theorem isWalleyCoherentLowerPrevision_vacuousLowerPrevision {Ω : Type*}
    {A : Set Ω} (hA : A.Nonempty) :
    IsWalleyCoherentLowerPrevision (vacuousLowerPrevision A) := by
  refine isWalleyCoherentLowerPrevision_iff.mpr ⟨fun g ↦ ?_, fun c hc g ↦ ?_, fun g h ↦ ?_⟩
  · exact csInf_le_csInf (bddBelow_range_lp g) (hA.image g) (Set.image_subset_range g A)
  · have himg : (c • g) '' A = c • (g '' A) := by
      ext y
      simp only [Set.mem_image, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Set.mem_smul_set]
      exact ⟨fun ⟨ω, hω, hy⟩ ↦ ⟨g ω, ⟨ω, hω, rfl⟩, hy⟩,
        fun ⟨_, ⟨ω, hω, rfl⟩, hy⟩ ↦ ⟨ω, hω, hy⟩⟩
    rw [vacuousLowerPrevision_apply, vacuousLowerPrevision_apply, himg,
      Real.sInf_smul_of_nonneg hc.le, smul_eq_mul]
  · refine le_csInf (hA.image (g + h)) ?_
    rintro _ ⟨ω, hω, rfl⟩
    have hbd_g : BddBelow (g '' A) := (bddBelow_range_lp g).mono (Set.image_subset_range g A)
    have hbd_h : BddBelow (h '' A) := (bddBelow_range_lp h).mono (Set.image_subset_range h A)
    exact add_le_add (csInf_le hbd_g ⟨ω, hω, rfl⟩) (csInf_le hbd_h ⟨ω, hω, rfl⟩)

/-- For every nonempty `A : Set Ω`, `vacuousUpperPrevision A` is a sublinear expectation on
`ℓ^∞(Ω, ℝ)` relative to `1`. -/
theorem isSublinearExpectation_vacuousUpperPrevision {Ω : Type*}
    {A : Set Ω} (hA : A.Nonempty) :
    IsSublinearExpectation (1 : ℓ^∞(Ω, ℝ)) (vacuousUpperPrevision A) := by
  have : Nonempty Ω := ⟨hA.some⟩
  rw [← conjugateUpper_vacuousLowerPrevision A]
  exact (isWalleyCoherentLowerPrevision_iff_isSublinearExpectation _).mp
    (isWalleyCoherentLowerPrevision_vacuousLowerPrevision hA)

/-- On nonempty `A`, `vacuousLowerPrevision A (indicatorGamble B) = 1` iff `A ⊆ B`. -/
theorem vacuousLowerPrevision_indicatorGamble_eq_one_iff {Ω : Type*} {A : Set Ω}
    (hA : A.Nonempty) (B : Set Ω) :
    vacuousLowerPrevision A (indicatorGamble B) = 1 ↔ A ⊆ B := by
  have hbd : BddBelow ((indicatorGamble B) '' A) :=
    (bddBelow_range_lp (indicatorGamble B)).mono (Set.image_subset_range _ A)
  refine ⟨fun h ω hω ↦ ?_, fun hAB ↦ ?_⟩
  · have hle : 1 ≤ indicatorGamble B ω := h ▸ csInf_le hbd ⟨ω, hω, rfl⟩
    by_contra hnot
    simp only [indicatorGamble_apply, Set.indicator_of_notMem hnot] at hle; linarith
  · have himg : (indicatorGamble B) '' A = {1} := by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
      refine ⟨fun ⟨ω, hω, hy⟩ ↦ ?_, fun hy ↦ ?_⟩
      · simpa [indicatorGamble_apply, Set.indicator_of_mem (hAB hω)] using hy.symm
      · obtain ⟨ω, hω⟩ := hA
        exact ⟨ω, hω, by simp [indicatorGamble_apply, Set.indicator_of_mem (hAB hω), hy]⟩
    rw [vacuousLowerPrevision_apply, himg, csInf_singleton]

/-- On nonempty `A`, `vacuousLowerPrevision A (indicatorGamble B) = 0` iff `¬ A ⊆ B`. -/
theorem vacuousLowerPrevision_indicatorGamble_eq_zero_iff {Ω : Type*} {A : Set Ω}
    (hA : A.Nonempty) (B : Set Ω) :
    vacuousLowerPrevision A (indicatorGamble B) = 0 ↔ ¬ A ⊆ B := by
  have hbd : BddBelow ((indicatorGamble B) '' A) :=
    (bddBelow_range_lp (indicatorGamble B)).mono (Set.image_subset_range _ A)
  refine ⟨fun h hAB ↦ ?_, fun hnot ↦ ?_⟩
  · have h1 := (vacuousLowerPrevision_indicatorGamble_eq_one_iff hA B).mpr hAB; linarith
  · rw [Set.not_subset] at hnot
    obtain ⟨ω, hωA, hωB⟩ := hnot
    refine le_antisymm ?_ ?_
    · calc vacuousLowerPrevision A (indicatorGamble B) ≤ indicatorGamble B ω :=
            csInf_le hbd ⟨ω, hωA, rfl⟩
        _ = 0 := by simp [indicatorGamble_apply, Set.indicator_of_notMem hωB]
    · refine le_csInf (hA.image _) ?_
      rintro _ ⟨x, -, rfl⟩; exact indicatorGamble_nonneg B x

/-- `vacuousUpperPrevision A (indicatorGamble B) = 1` iff `(A ∩ B).Nonempty`. -/
theorem vacuousUpperPrevision_indicatorGamble_eq_one_iff {Ω : Type*} (A B : Set Ω) :
    vacuousUpperPrevision A (indicatorGamble B) = 1 ↔ (A ∩ B).Nonempty := by
  have hbd : BddAbove ((indicatorGamble B) '' A) :=
    (bddAbove_range_lp (indicatorGamble B)).mono (Set.image_subset_range _ A)
  refine ⟨fun h ↦ ?_, fun ⟨ω, hωA, hωB⟩ ↦ ?_⟩
  · by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hle : vacuousUpperPrevision A (indicatorGamble B) ≤ 0 := by
      rw [vacuousUpperPrevision_apply]; refine Real.sSup_le ?_ le_rfl
      rintro _ ⟨ω, hωA, rfl⟩
      have hωB : ω ∉ B := fun hωB ↦ by
        have hmem : ω ∈ (∅ : Set Ω) := hdisj ▸ ⟨hωA, hωB⟩; exact hmem
      simp [indicatorGamble_apply, Set.indicator_of_notMem hωB]
    linarith
  · refine le_antisymm ?_ ?_
    · rw [vacuousUpperPrevision_apply]; refine Real.sSup_le ?_ zero_le_one
      rintro _ ⟨x, -, rfl⟩; exact indicatorGamble_le_one B x
    · calc (1 : ℝ) = indicatorGamble B ω := by
            simp [indicatorGamble_apply, Set.indicator_of_mem hωB]
        _ ≤ vacuousUpperPrevision A (indicatorGamble B) := le_csSup hbd ⟨ω, hωA, rfl⟩

/-- On nonempty `A` with `b ≤ a`, `vacuousLowerPrevision A (twoValGamble B a b)` equals `a` when
`A ⊆ B` and `b` when `¬ A ⊆ B`. -/
theorem vacuousLowerPrevision_twoValGamble {Ω : Type*} {A : Set Ω} (hA : A.Nonempty)
    (B : Set Ω) {a b : ℝ} (hba : b ≤ a) [Decidable (A ⊆ B)] :
    vacuousLowerPrevision A (twoValGamble B a b) = if A ⊆ B then a else b := by
  classical
  have : Nonempty Ω := ⟨hA.some⟩
  have hP := isWalleyCoherentLowerPrevision_vacuousLowerPrevision hA
  rw [twoValGamble_def, hP.apply_add_smul_one, hP.apply_smul_of_nonneg (sub_nonneg.mpr hba)]
  by_cases hAB : A ⊆ B
  · rw [(vacuousLowerPrevision_indicatorGamble_eq_one_iff hA B).mpr hAB]
    simp [hAB]
  · rw [(vacuousLowerPrevision_indicatorGamble_eq_zero_iff hA B).mpr hAB]
    simp [hAB]

/-- On nonempty `A` with `b ≤ a`, `vacuousUpperPrevision A (twoValGamble B a b)` equals `a` when
`(A ∩ B).Nonempty` and `b` otherwise. -/
theorem vacuousUpperPrevision_twoValGamble {Ω : Type*} {A : Set Ω} (hA : A.Nonempty)
    (B : Set Ω) {a b : ℝ} (hba : b ≤ a) [Decidable (A ∩ B).Nonempty] :
    vacuousUpperPrevision A (twoValGamble B a b) = if (A ∩ B).Nonempty then a else b := by
  classical
  have : Nonempty Ω := ⟨hA.some⟩
  have hU := isSublinearExpectation_vacuousUpperPrevision hA
  rw [twoValGamble_def, hU.map_add_smul, hU.map_smul_of_nonneg (sub_nonneg.mpr hba)]
  by_cases hAB : (A ∩ B).Nonempty
  · rw [(vacuousUpperPrevision_indicatorGamble_eq_one_iff A B).mpr hAB]
    simp [hAB]
  · have hzero : vacuousUpperPrevision A (indicatorGamble B) = 0 := by
      rw [vacuousUpperPrevision_apply]
      refine le_antisymm (Real.sSup_le ?_ le_rfl) (Real.sSup_nonneg ?_)
      · rintro _ ⟨ω, hωA, rfl⟩
        have hωB : ω ∉ B := fun hωB ↦ hAB ⟨ω, hωA, hωB⟩
        simp [indicatorGamble_apply, Set.indicator_of_notMem hωB]
      · rintro _ ⟨ω, -, rfl⟩; exact indicatorGamble_nonneg B ω
    rw [hzero]
    simp [hAB]

/-- Positive witness: evaluation at `true` on `Bool` is a Walley linear prevision. -/
theorem isWalleyLinearPrevision_eval_bool :
    IsWalleyLinearPrevision (fun g : ℓ^∞(Bool, ℝ) ↦ g true) :=
  isWalleyLinearPrevision_iff.mpr
    ⟨fun g ↦ sInf_range_le_apply g true, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Vacuous lower prevision on `Bool` assigns `0` to `indicatorGamble {true}`. -/
theorem vacuousLowerPrevision_univ_bool_indicator_true :
    vacuousLowerPrevision (Set.univ : Set Bool) (indicatorGamble {true}) = 0 := by
  refine (vacuousLowerPrevision_indicatorGamble_eq_zero_iff Set.univ_nonempty {true}).mpr ?_
  intro hsub; have hfalse : (false : Bool) ∈ ({true} : Set Bool) := hsub (Set.mem_univ false)
  simp at hfalse

/-- Vacuous upper prevision on `Bool` assigns `1` to `indicatorGamble {true}`. -/
theorem vacuousUpperPrevision_univ_bool_indicator_true :
    vacuousUpperPrevision (Set.univ : Set Bool) (indicatorGamble {true}) = 1 :=
  (vacuousUpperPrevision_indicatorGamble_eq_one_iff Set.univ {true}).mpr
    ⟨true, Set.mem_univ true, Set.mem_singleton true⟩

/-- Strict gap `0 = P_low (I_{true}) < P_up (I_{true}) = 1` for the vacuous model on `Bool`. -/
theorem vacuousLowerPrevision_lt_vacuousUpperPrevision_bool :
    vacuousLowerPrevision (Set.univ : Set Bool) (indicatorGamble {true}) <
      vacuousUpperPrevision (Set.univ : Set Bool) (indicatorGamble {true}) := by
  rw [vacuousLowerPrevision_univ_bool_indicator_true,
    vacuousUpperPrevision_univ_bool_indicator_true]
  exact zero_lt_one

/-- Separation witness: the vacuous coherent lower prevision on `Bool` is not a Walley linear
prevision. -/
theorem not_isWalleyLinearPrevision_vacuousLowerPrevision_bool :
    ¬ IsWalleyLinearPrevision (vacuousLowerPrevision (Set.univ : Set Bool)) := by
  intro hlin
  have heq := ((isWalleyLinearPrevision_iff_forall_eq_conjugateUpper _).mp hlin).2
    (indicatorGamble {true})
  rw [conjugateUpper_vacuousLowerPrevision] at heq
  have hlt := vacuousLowerPrevision_lt_vacuousUpperPrevision_bool; linarith

/-- Evaluation at a state `ω : Ω` as a normalized positive linear functional on `ℓ^∞(Ω, ℝ)`. -/
def evalPositiveLinearMap {Ω : Type*} (ω : Ω) : ℓ^∞(Ω, ℝ) →ₚ[ℝ] ℝ where
  toFun g := g ω
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  monotone' _ _ h := h ω

/-- Pointwise evaluation of `evalPositiveLinearMap ω` at gamble `g`. -/
@[simp, grind =] theorem evalPositiveLinearMap_apply {Ω : Type*} (ω : Ω) (g : ℓ^∞(Ω, ℝ)) :
    evalPositiveLinearMap ω g = g ω := by rfl

/-- Characterization of the credal set of a vacuous lower prevision on a nonempty `A : Set Ω`:
it consists precisely of normalized positive linear functionals assigning probability `1` to `A`. -/
theorem credalSet_vacuousLowerPrevision_eq {Ω : Type*} {A : Set Ω} (hA : A.Nonempty) :
    credalSet (vacuousLowerPrevision A) =
      {φ : ℓ^∞(Ω, ℝ) →ₚ[ℝ] ℝ | φ 1 = 1 ∧ φ (indicatorGamble A) = 1} := by
  have : Nonempty Ω := ⟨hA.some⟩
  ext φ
  rw [mem_credalSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hφ1, hdom⟩ ↦ ⟨hφ1, le_antisymm ?_ ?_⟩, fun ⟨hφ1, hφA⟩ ↦ ⟨hφ1, fun g ↦ ?_⟩⟩
  · simpa [hφ1] using OrderHomClass.mono φ (indicatorGamble_le_one A)
  · have h1 := (vacuousLowerPrevision_indicatorGamble_eq_one_iff hA A).mpr Subset.rfl
    have hdomA := hdom (indicatorGamble A)
    rwa [h1] at hdomA
  · let m : ℝ := vacuousLowerPrevision A g
    let m0 : ℝ := sInf (Set.range g)
    have hbdA : BddBelow (g '' A) := (bddBelow_range_lp g).mono (Set.image_subset_range g A)
    have hle : m • indicatorGamble A + m0 • indicatorGamble Aᶜ ≤ g := fun ω ↦ by
      change m * indicatorGamble A ω + m0 * indicatorGamble Aᶜ ω ≤ g ω
      by_cases hω : ω ∈ A
      · simp only [indicatorGamble_apply, Set.indicator_of_mem hω, Pi.one_apply, mul_one,
          Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω), mul_zero, add_zero]
        exact csInf_le hbdA ⟨ω, hω, rfl⟩
      · simp only [indicatorGamble_apply, Set.indicator_of_notMem hω, mul_zero,
          Set.indicator_of_mem (Set.mem_compl hω), Pi.one_apply, mul_one, zero_add]
        exact sInf_range_le_apply g ω
    have hmono := OrderHomClass.mono φ hle
    have hcompl : φ (indicatorGamble Aᶜ) = 0 := by
      rw [indicatorGamble_compl, map_sub, hφ1, hφA, sub_self]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hφA, hcompl] at hmono
    linarith

/-- Every state `ω ∈ A` defines a Dirac evaluation functional in `credalSet (vacuousLowerPrevision
A)`. -/
theorem mem_credalSet_vacuousLowerPrevision_eval {Ω : Type*} {A : Set Ω} {ω : Ω} (hω : ω ∈ A) :
    evalPositiveLinearMap ω ∈ credalSet (vacuousLowerPrevision A) := by
  rw [credalSet_vacuousLowerPrevision_eq ⟨ω, hω⟩, Set.mem_ofPred_eq]
  exact ⟨rfl, by simp [indicatorGamble_apply, Set.indicator_of_mem hω]⟩

/-- For nonempty `A : Set Ω`, the vacuous lower prevision `vacuousLowerPrevision A` is a Walley
linear prevision if and only if `A` is a singleton (`A.Subsingleton`). -/
theorem isWalleyLinearPrevision_vacuousLowerPrevision_iff {Ω : Type*} {A : Set Ω}
    (hA : A.Nonempty) :
    IsWalleyLinearPrevision (vacuousLowerPrevision A) ↔ A.Subsingleton := by
  have : Nonempty Ω := ⟨hA.some⟩
  refine ⟨fun hlin ↦ ?_, fun hsub ↦ ?_⟩
  · intro ω₀ hω₀ ω₁ hω₁
    by_contra hne
    have h0 : vacuousLowerPrevision A (indicatorGamble {ω₁}) = 0 :=
      (vacuousLowerPrevision_indicatorGamble_eq_zero_iff hA {ω₁}).mpr fun hsub ↦
        hne (hsub hω₀)
    have h1 : vacuousUpperPrevision A (indicatorGamble {ω₁}) = 1 :=
      (vacuousUpperPrevision_indicatorGamble_eq_one_iff A {ω₁}).mpr ⟨ω₁, hω₁, rfl⟩
    have heq := ((isWalleyLinearPrevision_iff_forall_eq_conjugateUpper _).mp hlin).2
      (indicatorGamble {ω₁})
    rw [conjugateUpper_vacuousLowerPrevision, h0, h1] at heq
    linarith
  · obtain ⟨ω₀, hω₀⟩ := hA
    have hconst : ∀ g : ℓ^∞(Ω, ℝ), vacuousLowerPrevision A g = g ω₀ := fun g ↦ by
      have himg : g '' A = {g ω₀} := by
        ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
        exact ⟨fun ⟨ω, hω, hy⟩ ↦ by rw [hsub hω hω₀] at hy; exact hy.symm,
          fun hy ↦ ⟨ω₀, hω₀, hy.symm⟩⟩
      rw [vacuousLowerPrevision_apply, himg, csInf_singleton]
    refine isWalleyLinearPrevision_iff.mpr ⟨fun g ↦ ?_, fun c g ↦ ?_, fun g h ↦ ?_⟩
    · rw [hconst]; exact sInf_range_le_apply g ω₀
    · rw [hconst, hconst]; rfl
    · rw [hconst, hconst, hconst]; rfl

/-- Parametric characterization of `credalSet (vacuousLowerPrevision Set.univ)` on `Bool`:
every dominating linear functional is a convex combination `(1 - p) * g false + p * g true`
with `p ∈ Set.Icc 0 1`. -/
theorem mem_credalSet_vacuousLowerPrevision_univ_bool_iff
    (φ : ℓ^∞(Bool, ℝ) →ₚ[ℝ] ℝ) :
    φ ∈ credalSet (vacuousLowerPrevision (Set.univ : Set Bool)) ↔
      ∃ p ∈ Set.Icc (0 : ℝ) 1, ∀ g : ℓ^∞(Bool, ℝ), φ g = (1 - p) * g false + p * g true := by
  refine ⟨fun hφ ↦ ?_, ?_⟩
  · rw [mem_credalSet_iff] at hφ
    refine ⟨φ (indicatorGamble {true}), ⟨?_, ?_⟩, fun g ↦ ?_⟩
    · simpa [map_zero] using OrderHomClass.mono φ (indicatorGamble_nonneg ({true} : Set Bool))
    · simpa [hφ.1] using OrderHomClass.mono φ (indicatorGamble_le_one ({true} : Set Bool))
    · have hg : g = g false • indicatorGamble {false} + g true • indicatorGamble {true} :=
        lp.ext <| funext fun b ↦ by
          rw [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul]
          cases b <;> simp [indicatorGamble_apply]
      have hfalse : indicatorGamble ({false} : Set Bool) = 1 - indicatorGamble {true} :=
        lp.ext <| funext fun b ↦ by
          rw [lp.coeFn_sub, lp.infty_coeFn_one]
          cases b <;> simp [indicatorGamble_apply]
      conv_lhs => rw [hg, map_add, map_smul, map_smul, hfalse, map_sub, hφ.1]
      simp only [smul_eq_mul]; ring
  · rintro ⟨p, ⟨hp0, hp1⟩, hφ⟩
    rw [mem_credalSet_iff]
    refine ⟨by simp [hφ], fun g ↦ ?_⟩
    rw [hφ g]
    have hbd : BddBelow (g '' Set.univ) := (bddBelow_range_lp g).mono (Set.image_subset_range _ _)
    have hF : vacuousLowerPrevision Set.univ g ≤ g false :=
      csInf_le hbd ⟨false, Set.mem_univ _, rfl⟩
    have hT : vacuousLowerPrevision Set.univ g ≤ g true := csInf_le hbd ⟨true, Set.mem_univ _, rfl⟩
    nlinarith

end VacuousPrevisions

section ProductFactorisation

/-- Bounded product gamble `(ω₁, ω₂) ↦ f₁ ω₁ * f₂ ω₂` in `ℓ^∞(Ω₁ × Ω₂, ℝ)`. -/
noncomputable def prodGamble {Ω₁ Ω₂ : Type*} (f₁ : ℓ^∞(Ω₁, ℝ)) (f₂ : ℓ^∞(Ω₂, ℝ)) :
    ℓ^∞(Ω₁ × Ω₂, ℝ) :=
  lp.ofForallNormLe (fun ω : Ω₁ × Ω₂ ↦ f₁ ω.1 * f₂ ω.2) (‖f₁‖ * ‖f₂‖) fun ω ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (lp.norm_apply_le_norm ENNReal.top_ne_zero f₁ ω.1)
      (lp.norm_apply_le_norm ENNReal.top_ne_zero f₂ ω.2) (abs_nonneg _) (norm_nonneg _)

/-- Function-level unfolding of `prodGamble`. -/
theorem prodGamble_def {Ω₁ Ω₂ : Type*} (f₁ : ℓ^∞(Ω₁, ℝ)) (f₂ : ℓ^∞(Ω₂, ℝ)) :
    (prodGamble f₁ f₂ : Ω₁ × Ω₂ → ℝ) = fun ω ↦ f₁ ω.1 * f₂ ω.2 :=
  lp.ofForallNormLe_def _ _ _

/-- Pointwise evaluation of `prodGamble f₁ f₂` at `(ω₁, ω₂)`. -/
@[simp, grind =] theorem prodGamble_apply {Ω₁ Ω₂ : Type*} (f₁ : ℓ^∞(Ω₁, ℝ)) (f₂ : ℓ^∞(Ω₂, ℝ))
    (ω : Ω₁ × Ω₂) : prodGamble f₁ f₂ ω = f₁ ω.1 * f₂ ω.2 :=
  lp.ofForallNormLe_apply _ _ _ ω

/-- First-coordinate lift `ω ↦ f₁ ω.1` in `ℓ^∞(Ω₁ × Ω₂, ℝ)`. -/
noncomputable def fstGamble {Ω₁ Ω₂ : Type*} (f₁ : ℓ^∞(Ω₁, ℝ)) : ℓ^∞(Ω₁ × Ω₂, ℝ) :=
  prodGamble f₁ 1

/-- Definitional unfolding of `fstGamble`. -/
theorem fstGamble_def {Ω₁ Ω₂ : Type*} (f₁ : ℓ^∞(Ω₁, ℝ)) :
    (fstGamble f₁ : ℓ^∞(Ω₁ × Ω₂, ℝ)) = prodGamble f₁ 1 := by rfl

/-- Pointwise evaluation of `fstGamble f₁` at `(ω₁, ω₂)`. -/
@[simp, grind =] theorem fstGamble_apply {Ω₁ Ω₂ : Type*} (f₁ : ℓ^∞(Ω₁, ℝ)) (ω : Ω₁ × Ω₂) :
    fstGamble f₁ ω = f₁ ω.1 := by
  rw [fstGamble_def, prodGamble_apply, lp.infty_coeFn_one, Pi.one_apply, mul_one]

/-- Second-coordinate lift `ω ↦ f₂ ω.2` in `ℓ^∞(Ω₁ × Ω₂, ℝ)`. -/
noncomputable def sndGamble {Ω₁ Ω₂ : Type*} (f₂ : ℓ^∞(Ω₂, ℝ)) : ℓ^∞(Ω₁ × Ω₂, ℝ) :=
  prodGamble 1 f₂

/-- Definitional unfolding of `sndGamble`. -/
theorem sndGamble_def {Ω₁ Ω₂ : Type*} (f₂ : ℓ^∞(Ω₂, ℝ)) :
    (sndGamble f₂ : ℓ^∞(Ω₁ × Ω₂, ℝ)) = prodGamble 1 f₂ := by rfl

/-- Pointwise evaluation of `sndGamble f₂` at `(ω₁, ω₂)`. -/
@[simp, grind =] theorem sndGamble_apply {Ω₁ Ω₂ : Type*} (f₂ : ℓ^∞(Ω₂, ℝ)) (ω : Ω₁ × Ω₂) :
    sndGamble f₂ ω = f₂ ω.2 := by
  rw [sndGamble_def, prodGamble_apply, lp.infty_coeFn_one, Pi.one_apply, one_mul]

/-- **Vacuous product-box factorisation**: for nonempty `A₁ : Set Ω₁`, `A₂ : Set Ω₂` and
bounded gambles with `0 ≤ f₁` on `A₁`, the vacuous lower prevision of `prodGamble f₁ f₂` on
`A₁ ×ˢ A₂` equals `vacuousLowerPrevision A₁ (vacuousLowerPrevision A₂ f₂ • f₁)`. -/
theorem vacuousLowerPrevision_prodGamble {Ω₁ Ω₂ : Type*} {A₁ : Set Ω₁} {A₂ : Set Ω₂}
    (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty) {f₁ : ℓ^∞(Ω₁, ℝ)}
    (hf₁ : ∀ ω₁ ∈ A₁, 0 ≤ f₁ ω₁) (f₂ : ℓ^∞(Ω₂, ℝ)) :
    vacuousLowerPrevision (A₁ ×ˢ A₂) (prodGamble f₁ f₂) =
      vacuousLowerPrevision A₁ (vacuousLowerPrevision A₂ f₂ • f₁) := by
  have hbd12 : BddBelow ((prodGamble f₁ f₂) '' (A₁ ×ˢ A₂)) :=
    (bddBelow_range_lp _).mono (Set.image_subset_range _ _)
  have hbd1 : BddBelow ((vacuousLowerPrevision A₂ f₂ • f₁) '' A₁) :=
    (bddBelow_range_lp _).mono (Set.image_subset_range _ _)
  have hbd2 : BddBelow (f₂ '' A₂) := (bddBelow_range_lp f₂).mono (Set.image_subset_range f₂ A₂)
  refine le_antisymm ?_ ?_
  · rw [vacuousLowerPrevision_apply]
    refine le_csInf (hA₁.image _) ?_
    rintro _ ⟨ω₁, hω₁, rfl⟩
    change vacuousLowerPrevision (A₁ ×ˢ A₂) (prodGamble f₁ f₂) ≤
      vacuousLowerPrevision A₂ f₂ * f₁ ω₁
    rcases (hf₁ ω₁ hω₁).eq_or_lt with h0 | hpos
    · obtain ⟨ω₂, hω₂⟩ := hA₂
      calc vacuousLowerPrevision (A₁ ×ˢ A₂) (prodGamble f₁ f₂)
          ≤ prodGamble f₁ f₂ (ω₁, ω₂) := csInf_le hbd12 ⟨(ω₁, ω₂), ⟨hω₁, hω₂⟩, rfl⟩
        _ = 0 := by simp [← h0]
        _ = vacuousLowerPrevision A₂ f₂ * f₁ ω₁ := by simp [← h0]
    · have hdiv : vacuousLowerPrevision (A₁ ×ˢ A₂) (prodGamble f₁ f₂) / f₁ ω₁ ≤
          vacuousLowerPrevision A₂ f₂ := by
        rw [vacuousLowerPrevision_apply]
        refine le_csInf (hA₂.image _) ?_
        rintro _ ⟨ω₂, hω₂, rfl⟩
        rw [div_le_iff₀ hpos]
        calc vacuousLowerPrevision (A₁ ×ˢ A₂) (prodGamble f₁ f₂)
            ≤ prodGamble f₁ f₂ (ω₁, ω₂) := csInf_le hbd12 ⟨(ω₁, ω₂), ⟨hω₁, hω₂⟩, rfl⟩
          _ = f₂ ω₂ * f₁ ω₁ := by rw [prodGamble_apply, mul_comm]
      rwa [div_le_iff₀ hpos] at hdiv
  · rw [vacuousLowerPrevision_apply]
    refine le_csInf ((hA₁.prod hA₂).image _) ?_
    rintro _ ⟨⟨ω₁, ω₂⟩, ⟨hω₁, hω₂⟩, rfl⟩
    have hle1 : vacuousLowerPrevision A₁ (vacuousLowerPrevision A₂ f₂ • f₁) ≤
        vacuousLowerPrevision A₂ f₂ * f₁ ω₁ := csInf_le hbd1 ⟨ω₁, hω₁, rfl⟩
    have hle2 : vacuousLowerPrevision A₂ f₂ ≤ f₂ ω₂ := csInf_le hbd2 ⟨ω₂, hω₂, rfl⟩
    calc vacuousLowerPrevision A₁ (vacuousLowerPrevision A₂ f₂ • f₁)
        ≤ vacuousLowerPrevision A₂ f₂ * f₁ ω₁ := hle1
      _ ≤ f₂ ω₂ * f₁ ω₁ := mul_le_mul_of_nonneg_right hle2 (hf₁ ω₁ hω₁)
      _ = prodGamble f₁ f₂ (ω₁, ω₂) := by rw [prodGamble_apply, mul_comm]

/-- Lifted product-box factorisation on `A₁ ×ˢ A₂`:
`vacuousLowerPrevision (A₁ ×ˢ A₂) (prodGamble f₁ f₂) = vacuousLowerPrevision (A₁ ×ˢ A₂)
(vacuousLowerPrevision (A₁ ×ˢ A₂) (sndGamble f₂) • fstGamble f₁)`. -/
theorem vacuousLowerPrevision_prodGamble_eq_lifted {Ω₁ Ω₂ : Type*} {A₁ : Set Ω₁} {A₂ : Set Ω₂}
    (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty) {f₁ : ℓ^∞(Ω₁, ℝ)}
    (hf₁ : ∀ ω₁ ∈ A₁, 0 ≤ f₁ ω₁) (f₂ : ℓ^∞(Ω₂, ℝ)) :
    vacuousLowerPrevision (A₁ ×ˢ A₂) (prodGamble f₁ f₂) =
      vacuousLowerPrevision (A₁ ×ˢ A₂)
        (vacuousLowerPrevision (A₁ ×ˢ A₂) (sndGamble f₂) • fstGamble f₁) := by
  have hsnd : vacuousLowerPrevision (A₁ ×ˢ A₂) (sndGamble (Ω₁ := Ω₁) f₂) =
      vacuousLowerPrevision A₂ f₂ := by
    have himg : sndGamble (Ω₁ := Ω₁) f₂ '' (A₁ ×ˢ A₂) = f₂ '' A₂ := by
      ext y; simp only [Set.mem_image, Set.mem_prod, Prod.exists, sndGamble_apply]
      exact ⟨fun ⟨_, ω₂, ⟨_, hω₂⟩, hy⟩ ↦ ⟨ω₂, hω₂, hy⟩,
        fun ⟨ω₂, hω₂, hy⟩ ↦ ⟨hA₁.some, ω₂, ⟨hA₁.some_mem, hω₂⟩, hy⟩⟩
    rw [vacuousLowerPrevision_apply, vacuousLowerPrevision_apply, himg]
  have hfst : ∀ c : ℝ, vacuousLowerPrevision (A₁ ×ˢ A₂) (c • fstGamble (Ω₂ := Ω₂) f₁) =
      vacuousLowerPrevision A₁ (c • f₁) := fun c ↦ by
    have himg : (c • fstGamble (Ω₂ := Ω₂) f₁) '' (A₁ ×ˢ A₂) = (c • f₁) '' A₁ := by
      ext y
      simp only [Set.mem_image, Set.mem_prod, Prod.exists, lp.coeFn_smul, Pi.smul_apply,
        fstGamble_apply, smul_eq_mul]
      exact ⟨fun ⟨ω₁, _, ⟨hω₁, _⟩, hy⟩ ↦ ⟨ω₁, hω₁, hy⟩,
        fun ⟨ω₁, hω₁, hy⟩ ↦ ⟨ω₁, hA₂.some, ⟨hω₁, hA₂.some_mem⟩, hy⟩⟩
    rw [vacuousLowerPrevision_apply, vacuousLowerPrevision_apply, himg]
  rw [hsnd, hfst, vacuousLowerPrevision_prodGamble hA₁ hA₂ hf₁ f₂]

/-- Separation witness for product factorisation: when `f₂` takes negative values on `Bool`,
`vacuousLowerPrevision Set.univ (prodGamble f₁ f₂)` equals
`vacuousLowerPrevision Set.univ f₂ * vacuousUpperPrevision Set.univ f₁ = -4`, which differs from
`vacuousLowerPrevision Set.univ f₁ * vacuousLowerPrevision Set.univ f₂ = -2`. -/
theorem exists_vacuousLowerPrevision_prodGamble_ne_mul_bool :
    ∃ (f₁ f₂ : ℓ^∞(Bool, ℝ)), (∀ b, 0 < f₁ b) ∧
      vacuousLowerPrevision (Set.univ : Set (Bool × Bool)) (prodGamble f₁ f₂) =
        vacuousLowerPrevision Set.univ
          (vacuousLowerPrevision Set.univ f₂ • f₁) ∧
      vacuousLowerPrevision (Set.univ : Set (Bool × Bool)) (prodGamble f₁ f₂) ≠
        vacuousLowerPrevision Set.univ f₁ * vacuousLowerPrevision Set.univ f₂ := by
  let f₁ : ℓ^∞(Bool, ℝ) := twoValGamble {true} 2 1
  let f₂ : ℓ^∞(Bool, ℝ) := twoValGamble {true} (-1) (-2)
  have hf₁_pos : ∀ b, 0 < f₁ b := fun b ↦ by cases b <;> simp [f₁]
  have hfac : vacuousLowerPrevision (Set.univ : Set (Bool × Bool)) (prodGamble f₁ f₂) =
      vacuousLowerPrevision Set.univ (vacuousLowerPrevision Set.univ f₂ • f₁) := by
    rw [← Set.univ_prod_univ]
    exact vacuousLowerPrevision_prodGamble Set.univ_nonempty Set.univ_nonempty
      (fun b _ ↦ (hf₁_pos b).le) f₂
  have hf₁_low : vacuousLowerPrevision Set.univ f₁ = 1 := by
    have himg : f₁ '' Set.univ = {1, 2} := by
      ext y; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_insert_iff,
        Set.mem_singleton_iff, Bool.exists_bool]
      simp [f₁]; tauto
    rw [vacuousLowerPrevision_apply, himg, csInf_pair]; norm_num
  have hf₂_low : vacuousLowerPrevision Set.univ f₂ = -2 := by
    have himg : f₂ '' Set.univ = {-2, -1} := by
      ext y; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_insert_iff,
        Set.mem_singleton_iff, Bool.exists_bool]
      simp [f₂]; tauto
    rw [vacuousLowerPrevision_apply, himg, csInf_pair]; norm_num
  have hprod_val :
      vacuousLowerPrevision Set.univ (vacuousLowerPrevision Set.univ f₂ • f₁) = -4 := by
    have himg : (vacuousLowerPrevision Set.univ f₂ • f₁) '' Set.univ = {-2, -4} := by
      ext y; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_insert_iff,
        Set.mem_singleton_iff, Bool.exists_bool, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hf₂_low]
      simp only [f₁, twoValGamble_apply, Set.mem_singleton_iff, Bool.false_eq_true, ↓reduceIte,
        mul_one]
      norm_num; tauto
    rw [vacuousLowerPrevision_apply, himg, csInf_pair]; norm_num
  refine ⟨f₁, f₂, hf₁_pos, hfac, ?_⟩
  rw [hfac, hprod_val, hf₁_low, hf₂_low]; norm_num

end ProductFactorisation

end PaperLib.ProbabilityTheory
