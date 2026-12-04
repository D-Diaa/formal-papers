module

public import PaperLib.Combinatorics.Additive.ConvexFinset
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Convex Sumset and Difference-Set Conjecture

This module formalizes the Erdős–Hegyvári convex sumset and difference-set problem for additively
convex finite subsets `A ⊆ ℝ` (`Finset.IsAddConvex`), together with exponent monotonicity,
small-cardinality normalization equivalences, unconditional linear lower bounds, the
Cauchy–Schwarz implication from additive energy bounds (`Finset.HasConvexAddEnergyBound`), and
quadratic exponent sharpness via geometric progressions.

## Main declarations

* `Finset.HasConvexDiffSetLowerBound`, `Finset.hasConvexDiffSetLowerBound_def`,
  `Finset.hasConvexDiffSetLowerBound_iff`: asymptotic lower bound `|A - A| ≫_ε |A|^{α - ε}` for
  additively convex `A ⊆ ℝ` with `|A| ≥ 2`.
* `Finset.HasConvexSumSetLowerBound`, `Finset.hasConvexSumSetLowerBound_def`,
  `Finset.hasConvexSumSetLowerBound_iff`: asymptotic lower bound `|A + A| ≫_ε |A|^{α - ε}` for
  additively convex `A ⊆ ℝ` with `|A| ≥ 2`.
* `Finset.HasConvexSumDiffLowerBound`, `Finset.hasConvexSumDiffLowerBound_def`,
  `Finset.hasConvexSumDiffLowerBound_iff`: joint asymptotic lower bound
  `min(|A + A|, |A - A|) ≫_ε |A|^{α - ε}` for additively convex `A ⊆ ℝ` with `|A| ≥ 2`.
* `Finset.ConvexSumsetConjecture`, `Finset.convexSumsetConjecture_def`,
  `Finset.convexSumsetConjecture_iff`: the Erdős–Hegyvári convex sumset and difference-set
  conjecture `HasConvexSumDiffLowerBound 2`.
* `Finset.hasConvexSumDiffLowerBound_iff_and`,
  `Finset.HasConvexSumDiffLowerBound.hasConvexSumSetLowerBound`,
  `Finset.HasConvexSumDiffLowerBound.hasConvexDiffSetLowerBound`,
  `Finset.ConvexSumsetConjecture.hasConvexSumSetLowerBound`,
  `Finset.ConvexSumsetConjecture.hasConvexDiffSetLowerBound`: equivalence of the joint bound with
  the conjunction of the sumset and difference-set bounds.
* `Finset.hasConvexDiffSetLowerBound_iff_nonempty`,
  `Finset.hasConvexSumSetLowerBound_iff_nonempty`,
  `Finset.hasConvexSumDiffLowerBound_iff_nonempty`: equivalence replacing `2 ≤ #A` by
  `A.Nonempty`.
* `Finset.HasConvexDiffSetLowerBound.mono`, `Finset.HasConvexSumSetLowerBound.mono`,
  `Finset.HasConvexSumDiffLowerBound.mono`: monotonicity in the lower-bound exponent `α`.
* `Finset.two_mul_card_sub_one_le_card_add_and_sub`, `Finset.hasConvexSumSetLowerBound_one`,
  `Finset.hasConvexDiffSetLowerBound_one`, `Finset.hasConvexSumDiffLowerBound_one`:
  unconditional elementary lower bounds (`2 * #A - 1 ≤ #(A + A)` and `2 * #A - 1 ≤ #(A - A)` for
  nonempty `A ⊆ ℝ`, yielding `α = 1`).
* `Finset.HasConvexAddEnergyBound.hasConvexSumDiffLowerBound`,
  `Finset.ConvexEnergyConjecture.convexSumsetConjecture`,
  `Finset.BloomConvexEnergyBound.hasConvexSumDiffLowerBound`: Cauchy–Schwarz deduction of sumset
  and difference-set lower bounds from additive energy upper bounds.
* `Finset.not_hasConvexSumSetLowerBound_of_two_lt`,
  `Finset.not_hasConvexDiffSetLowerBound_of_two_lt`,
  `Finset.not_hasConvexSumDiffLowerBound_of_two_lt`: sharpness of the conjectured exponent `2`.
-/

public section

open scoped Pointwise Combinatorics.Additive

namespace Finset

/-! ### Core Predicates and Conjecture Statement -/

/-- `Finset.HasConvexDiffSetLowerBound α` asserts that for every `ε > 0` there exists `c > 0`
such that every additively convex finite set `A ⊆ ℝ` with `2 ≤ #A` satisfies
`c * (#A : ℝ) ^ (α - ε) ≤ (#(A - A) : ℝ)`. -/
def HasConvexDiffSetLowerBound (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ A : Finset ℝ, 2 ≤ #A → A.IsAddConvex → c * (#A : ℝ) ^ (α - ε) ≤ (#(A - A) : ℝ)

/-- Definitional equality unfolding `Finset.HasConvexDiffSetLowerBound`. -/
theorem hasConvexDiffSetLowerBound_def (α : ℝ) :
    HasConvexDiffSetLowerBound α =
      (∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
        ∀ A : Finset ℝ, 2 ≤ #A → A.IsAddConvex →
          c * (#A : ℝ) ^ (α - ε) ≤ (#(A - A) : ℝ)) := by
  rfl

/-- Logical characterization of `Finset.HasConvexDiffSetLowerBound`. -/
theorem hasConvexDiffSetLowerBound_iff {α : ℝ} :
    HasConvexDiffSetLowerBound α ↔
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
        ∀ A : Finset ℝ, 2 ≤ #A → A.IsAddConvex →
          c * (#A : ℝ) ^ (α - ε) ≤ (#(A - A) : ℝ) :=
  Iff.rfl

/-- `Finset.HasConvexSumSetLowerBound α` asserts that for every `ε > 0` there exists `c > 0`
such that every additively convex finite set `A ⊆ ℝ` with `2 ≤ #A` satisfies
`c * (#A : ℝ) ^ (α - ε) ≤ (#(A + A) : ℝ)`. -/
def HasConvexSumSetLowerBound (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ A : Finset ℝ, 2 ≤ #A → A.IsAddConvex → c * (#A : ℝ) ^ (α - ε) ≤ (#(A + A) : ℝ)

/-- Definitional equality unfolding `Finset.HasConvexSumSetLowerBound`. -/
theorem hasConvexSumSetLowerBound_def (α : ℝ) :
    HasConvexSumSetLowerBound α =
      (∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
        ∀ A : Finset ℝ, 2 ≤ #A → A.IsAddConvex →
          c * (#A : ℝ) ^ (α - ε) ≤ (#(A + A) : ℝ)) := by
  rfl

/-- Logical characterization of `Finset.HasConvexSumSetLowerBound`. -/
theorem hasConvexSumSetLowerBound_iff {α : ℝ} :
    HasConvexSumSetLowerBound α ↔
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
        ∀ A : Finset ℝ, 2 ≤ #A → A.IsAddConvex →
          c * (#A : ℝ) ^ (α - ε) ≤ (#(A + A) : ℝ) :=
  Iff.rfl

/-- `Finset.HasConvexSumDiffLowerBound α` asserts that for every `ε > 0` there exists `c > 0`
such that every additively convex finite set `A ⊆ ℝ` with `2 ≤ #A` satisfies
`c * (#A : ℝ) ^ (α - ε) ≤ (min #(A + A) #(A - A) : ℝ)`. -/
def HasConvexSumDiffLowerBound (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ A : Finset ℝ, 2 ≤ #A → A.IsAddConvex →
      c * (#A : ℝ) ^ (α - ε) ≤ (min #(A + A) #(A - A) : ℝ)

/-- Definitional equality unfolding `Finset.HasConvexSumDiffLowerBound`. -/
theorem hasConvexSumDiffLowerBound_def (α : ℝ) :
    HasConvexSumDiffLowerBound α =
      (∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
        ∀ A : Finset ℝ, 2 ≤ #A → A.IsAddConvex →
          c * (#A : ℝ) ^ (α - ε) ≤ (min #(A + A) #(A - A) : ℝ)) := by
  rfl

/-- Logical characterization of `Finset.HasConvexSumDiffLowerBound`. -/
theorem hasConvexSumDiffLowerBound_iff {α : ℝ} :
    HasConvexSumDiffLowerBound α ↔
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
        ∀ A : Finset ℝ, 2 ≤ #A → A.IsAddConvex →
          c * (#A : ℝ) ^ (α - ε) ≤ (min #(A + A) #(A - A) : ℝ) :=
  Iff.rfl

/-- The Erdős–Hegyvári convex sumset and difference-set conjecture (Erdős and Hegyvári,
*Acta Math. Hungar.* 48 (1986), 193–200): for every `ε > 0`, every additively convex finite set
`A ⊆ ℝ` with `2 ≤ #A` satisfies `|A + A| ≫_ε |A|^{2 - ε}` and `|A - A| ≫_ε |A|^{2 - ε}`. -/
def ConvexSumsetConjecture : Prop :=
  HasConvexSumDiffLowerBound 2

/-- Definitional equality unfolding `Finset.ConvexSumsetConjecture`. -/
theorem convexSumsetConjecture_def :
    ConvexSumsetConjecture = HasConvexSumDiffLowerBound 2 := by
  rfl

/-- Logical characterization of `Finset.ConvexSumsetConjecture`. -/
theorem convexSumsetConjecture_iff :
    ConvexSumsetConjecture ↔ HasConvexSumDiffLowerBound 2 :=
  Iff.rfl

/-! ### Conjunction Equivalence, Nonempty Normalization, and Monotonicity -/

/-- The joint lower bound `Finset.HasConvexSumDiffLowerBound α` holds if and only if both
`Finset.HasConvexSumSetLowerBound α` and `Finset.HasConvexDiffSetLowerBound α` hold. -/
theorem hasConvexSumDiffLowerBound_iff_and {α : ℝ} :
    HasConvexSumDiffLowerBound α ↔
      HasConvexSumSetLowerBound α ∧ HasConvexDiffSetLowerBound α := by
  rw [hasConvexSumDiffLowerBound_iff, hasConvexSumSetLowerBound_iff,
    hasConvexDiffSetLowerBound_iff]
  refine ⟨fun h ↦ ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩, fun ⟨hS, hD⟩ ε hε ↦ ?_⟩
  · obtain ⟨c, hc, hbound⟩ := h ε hε
    refine ⟨c, hc, fun A hcard hconv ↦ (hbound A hcard hconv).trans ?_⟩
    exact_mod_cast Nat.min_le_left #(A + A) #(A - A)
  · obtain ⟨c, hc, hbound⟩ := h ε hε
    refine ⟨c, hc, fun A hcard hconv ↦ (hbound A hcard hconv).trans ?_⟩
    exact_mod_cast Nat.min_le_right #(A + A) #(A - A)
  · obtain ⟨c₁, hc₁, hb₁⟩ := hS ε hε
    obtain ⟨c₂, hc₂, hb₂⟩ := hD ε hε
    refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun A hcard hconv ↦ ?_⟩
    have hrpow : 0 ≤ (#A : ℝ) ^ (α - ε) := by positivity
    have h1 : min c₁ c₂ * (#A : ℝ) ^ (α - ε) ≤ (#(A + A) : ℝ) :=
      (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hrpow).trans (hb₁ A hcard hconv)
    have h2 : min c₁ c₂ * (#A : ℝ) ^ (α - ε) ≤ (#(A - A) : ℝ) :=
      (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hrpow).trans (hb₂ A hcard hconv)
    exact le_min h1 h2

/-- Projection from `Finset.HasConvexSumDiffLowerBound` to `Finset.HasConvexSumSetLowerBound`. -/
theorem HasConvexSumDiffLowerBound.hasConvexSumSetLowerBound {α : ℝ}
    (h : HasConvexSumDiffLowerBound α) : HasConvexSumSetLowerBound α :=
  (hasConvexSumDiffLowerBound_iff_and.mp h).1

/-- Projection from `Finset.HasConvexSumDiffLowerBound` to `Finset.HasConvexDiffSetLowerBound`. -/
theorem HasConvexSumDiffLowerBound.hasConvexDiffSetLowerBound {α : ℝ}
    (h : HasConvexSumDiffLowerBound α) : HasConvexDiffSetLowerBound α :=
  (hasConvexSumDiffLowerBound_iff_and.mp h).2

/-- Projection from `Finset.ConvexSumsetConjecture` to the quadratic sumset bound. -/
theorem ConvexSumsetConjecture.hasConvexSumSetLowerBound
    (h : ConvexSumsetConjecture) : HasConvexSumSetLowerBound 2 :=
  (convexSumsetConjecture_iff.mp h).hasConvexSumSetLowerBound

/-- Projection from `Finset.ConvexSumsetConjecture` to the quadratic difference-set bound. -/
theorem ConvexSumsetConjecture.hasConvexDiffSetLowerBound
    (h : ConvexSumsetConjecture) : HasConvexDiffSetLowerBound 2 :=
  (convexSumsetConjecture_iff.mp h).hasConvexDiffSetLowerBound

/-- Helper normalizing `2 ≤ #A` to `A.Nonempty` for any quantity `f A ≥ 1` on nonempty sets. -/
private lemma convexLowerBound_iff_nonempty_aux {α : ℝ} {f : Finset ℝ → ℝ}
    (hf : ∀ A : Finset ℝ, A.Nonempty → 1 ≤ f A) :
    (∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ A : Finset ℝ, 2 ≤ #A → A.IsAddConvex → c * (#A : ℝ) ^ (α - ε) ≤ f A) ↔
    (∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ A : Finset ℝ, A.Nonempty → A.IsAddConvex → c * (#A : ℝ) ^ (α - ε) ≤ f A) := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨c₀, hc₀, hbound⟩ := h ε hε
    refine ⟨min c₀ 1, lt_min hc₀ zero_lt_one, fun A hne hconv ↦ ?_⟩
    by_cases hcard : 2 ≤ #A
    · have hrpow : 0 ≤ (#A : ℝ) ^ (α - ε) := by positivity
      exact (mul_le_mul_of_nonneg_right (min_le_left c₀ 1) hrpow).trans (hbound A hcard hconv)
    · have h1 : #A = 1 := by
        have hpos : 0 < #A := card_pos.mpr hne
        omega
      rw [h1, Nat.cast_one, Real.one_rpow, mul_one]
      exact (min_le_right c₀ 1).trans (hf A hne)
  · obtain ⟨c, hc, hbound⟩ := h ε hε
    exact ⟨c, hc, fun A hcard hconv ↦ hbound A (card_pos.mp (by omega)) hconv⟩

/-- Replacing `2 ≤ #A` by `A.Nonempty` does not change `Finset.HasConvexDiffSetLowerBound α`. -/
theorem hasConvexDiffSetLowerBound_iff_nonempty {α : ℝ} :
    HasConvexDiffSetLowerBound α ↔
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
        ∀ A : Finset ℝ, A.Nonempty → A.IsAddConvex →
          c * (#A : ℝ) ^ (α - ε) ≤ (#(A - A) : ℝ) := by
  rw [hasConvexDiffSetLowerBound_iff]
  exact convexLowerBound_iff_nonempty_aux fun A hne ↦
    by exact_mod_cast card_pos.mpr (hne.sub hne)

/-- Replacing `2 ≤ #A` by `A.Nonempty` does not change `Finset.HasConvexSumSetLowerBound α`. -/
theorem hasConvexSumSetLowerBound_iff_nonempty {α : ℝ} :
    HasConvexSumSetLowerBound α ↔
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
        ∀ A : Finset ℝ, A.Nonempty → A.IsAddConvex →
          c * (#A : ℝ) ^ (α - ε) ≤ (#(A + A) : ℝ) := by
  rw [hasConvexSumSetLowerBound_iff]
  exact convexLowerBound_iff_nonempty_aux fun A hne ↦
    by exact_mod_cast card_pos.mpr (hne.add hne)

/-- Replacing `2 ≤ #A` by `A.Nonempty` does not change `Finset.HasConvexSumDiffLowerBound α`. -/
theorem hasConvexSumDiffLowerBound_iff_nonempty {α : ℝ} :
    HasConvexSumDiffLowerBound α ↔
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
        ∀ A : Finset ℝ, A.Nonempty → A.IsAddConvex →
          c * (#A : ℝ) ^ (α - ε) ≤ (min #(A + A) #(A - A) : ℝ) := by
  rw [hasConvexSumDiffLowerBound_iff]
  exact convexLowerBound_iff_nonempty_aux fun A hne ↦
    le_min (by exact_mod_cast card_pos.mpr (hne.add hne))
      (by exact_mod_cast card_pos.mpr (hne.sub hne))

/-- Monotonicity of `Finset.HasConvexDiffSetLowerBound` under decreasing the exponent `α`. -/
theorem HasConvexDiffSetLowerBound.mono {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    (h : HasConvexDiffSetLowerBound α₂) : HasConvexDiffSetLowerBound α₁ := by
  rw [hasConvexDiffSetLowerBound_iff] at h ⊢
  intro ε hε
  obtain ⟨c, hc, hbound⟩ := h ε hε
  refine ⟨c, hc, fun A hcard hconv ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast (by omega : 1 ≤ #A)
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) hc.le).trans (hbound A hcard hconv)

/-- Monotonicity of `Finset.HasConvexSumSetLowerBound` under decreasing the exponent `α`. -/
theorem HasConvexSumSetLowerBound.mono {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    (h : HasConvexSumSetLowerBound α₂) : HasConvexSumSetLowerBound α₁ := by
  rw [hasConvexSumSetLowerBound_iff] at h ⊢
  intro ε hε
  obtain ⟨c, hc, hbound⟩ := h ε hε
  refine ⟨c, hc, fun A hcard hconv ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast (by omega : 1 ≤ #A)
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) hc.le).trans (hbound A hcard hconv)

/-- Monotonicity of `Finset.HasConvexSumDiffLowerBound` under decreasing the exponent `α`. -/
theorem HasConvexSumDiffLowerBound.mono {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    (h : HasConvexSumDiffLowerBound α₂) : HasConvexSumDiffLowerBound α₁ := by
  rw [hasConvexSumDiffLowerBound_iff_and] at h ⊢
  exact ⟨h.1.mono hα, h.2.mono hα⟩

/-! ### Unconditional Elementary Lower Bounds -/

/-- Every nonempty finite set `A ⊆ ℝ` satisfies `2 * #A - 1 ≤ #(A + A)` and
`2 * #A - 1 ≤ #(A - A)`. -/
theorem two_mul_card_sub_one_le_card_add_and_sub {A : Finset ℝ} (hA : A.Nonempty) :
    2 * #A - 1 ≤ #(A + A) ∧ 2 * #A - 1 ≤ #(A - A) := by
  let a₀ : ℝ := A.min' hA
  let a₁ : ℝ := A.max' hA
  have ha₀ : a₀ ∈ A := min'_mem A hA
  have ha₁ : a₁ ∈ A := max'_mem A hA
  have hpos : 1 ≤ #A := card_pos.mpr hA
  constructor
  · let S₁ : Finset ℝ := A.image (fun x ↦ a₀ + x)
    let S₂ : Finset ℝ := (A.erase a₀).image (fun x ↦ x + a₁)
    have hS₁_sub : S₁ ⊆ A + A := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact add_mem_add ha₀ hx
    have hS₂_sub : S₂ ⊆ A + A := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact add_mem_add (mem_of_mem_erase hx) ha₁
    have hdisj : Disjoint S₁ S₂ := by
      rw [disjoint_left]
      intro z hz₁ hz₂
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz₁
      obtain ⟨y, hy, heq⟩ := mem_image.mp hz₂
      have hx_le : x ≤ a₁ := le_max' A x hx
      have hy_ne : y ≠ a₀ := ne_of_mem_erase hy
      have hy_ge : a₀ ≤ y := min'_le A y (mem_of_mem_erase hy)
      have hy_gt : a₀ < y := lt_of_le_of_ne hy_ge hy_ne.symm
      linarith
    have hcard₁ : #S₁ = #A := card_image_of_injective A (add_right_injective a₀)
    have hcard₂ : #S₂ = #A - 1 := by
      rw [card_image_of_injective _ (add_left_injective a₁), card_erase_of_mem ha₀]
    have hunion : #(S₁ ∪ S₂) ≤ #(A + A) := card_le_card (union_subset hS₁_sub hS₂_sub)
    rw [card_union_of_disjoint hdisj, hcard₁, hcard₂] at hunion
    omega
  · let D₁ : Finset ℝ := A.image (fun x ↦ x - a₁)
    let D₂ : Finset ℝ := (A.erase a₁).image (fun x ↦ a₁ - x)
    have hD₁_sub : D₁ ⊆ A - A := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact sub_mem_sub hx ha₁
    have hD₂_sub : D₂ ⊆ A - A := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact sub_mem_sub ha₁ (mem_of_mem_erase hx)
    have hdisj : Disjoint D₁ D₂ := by
      rw [disjoint_left]
      intro z hz₁ hz₂
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz₁
      obtain ⟨y, hy, heq⟩ := mem_image.mp hz₂
      have hx_le : x ≤ a₁ := le_max' A x hx
      have hy_ne : y ≠ a₁ := ne_of_mem_erase hy
      have hy_le : y ≤ a₁ := le_max' A y (mem_of_mem_erase hy)
      have hy_lt : y < a₁ := lt_of_le_of_ne hy_le hy_ne
      linarith
    have hcard₁ : #D₁ = #A := card_image_of_injective A (sub_left_injective)
    have hcard₂ : #D₂ = #A - 1 := by
      rw [card_image_of_injective _ (sub_right_injective), card_erase_of_mem ha₁]
    have hunion : #(D₁ ∪ D₂) ≤ #(A - A) := card_le_card (union_subset hD₁_sub hD₂_sub)
    rw [card_union_of_disjoint hdisj, hcard₁, hcard₂] at hunion
    omega

/-- Unconditional linear lower bound `α = 1` for both sumsets and difference sets of additively
convex finite subsets of `ℝ`. -/
theorem hasConvexSumDiffLowerBound_one : HasConvexSumDiffLowerBound 1 := by
  rw [hasConvexSumDiffLowerBound_iff]
  intro ε hε
  refine ⟨1, zero_lt_one, fun A hcard _ ↦ ?_⟩
  rw [one_mul]
  have hne : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨hadd, hsub⟩ := two_mul_card_sub_one_le_card_add_and_sub hne
  have hmin : #A ≤ min #(A + A) #(A - A) := le_min (by omega) (by omega)
  have h1 : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast (by omega : 1 ≤ #A)
  calc
    (#A : ℝ) ^ (1 - ε) ≤ (#A : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    _ = (#A : ℝ) := Real.rpow_one (#A : ℝ)
    _ ≤ (min #(A + A) #(A - A) : ℝ) := by exact_mod_cast hmin

/-- Unconditional linear lower bound `α = 1` for sumsets of additively convex finite subsets
of `ℝ`. -/
theorem hasConvexSumSetLowerBound_one : HasConvexSumSetLowerBound 1 :=
  hasConvexSumDiffLowerBound_one.hasConvexSumSetLowerBound

/-- Unconditional linear lower bound `α = 1` for difference sets of additively convex finite
subsets of `ℝ`. -/
theorem hasConvexDiffSetLowerBound_one : HasConvexDiffSetLowerBound 1 :=
  hasConvexSumDiffLowerBound_one.hasConvexDiffSetLowerBound

/-! ### Cauchy–Schwarz Bridge from Additive Energy Bounds -/

/-- Additive energy symmetry under negation of the second factor: `E[A, -A] = E[A]`. -/
private lemma addEnergy_neg_right_eq (A : Finset ℝ) : E[A, -A] = E[A] := by
  rw [addEnergy_eq_card_filter, addEnergy_eq_card_filter]
  refine card_nbij'
    (fun x ↦ ((x.1.1, -x.2.2), (x.2.1, -x.1.2)))
    (fun y ↦ ((y.1.1, -y.2.2), (y.2.1, -y.1.2)))
    ?_ ?_ ?_ ?_
  · rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hx
    simp only [mem_coe, mem_filter, mem_product, mem_neg] at hx ⊢
    obtain ⟨y₁, hy₁, rfl⟩ := hx.1.1.2
    obtain ⟨y₂, hy₂, rfl⟩ := hx.1.2.2
    simp only [neg_neg]
    exact ⟨⟨⟨hx.1.1.1, hy₂⟩, ⟨hx.1.2.1, hy₁⟩⟩, by linarith [hx.2]⟩
  · rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hy
    simp only [mem_coe, mem_filter, mem_product, mem_neg] at hy ⊢
    exact ⟨⟨⟨hy.1.1.1, ⟨b₂, hy.1.2.2, rfl⟩⟩, ⟨hy.1.2.1, ⟨b₁, hy.1.1.2, rfl⟩⟩⟩,
      by linarith [hy.2]⟩
  · rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ _
    simp
  · rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ _
    simp

/-- By Cauchy–Schwarz, an additive energy upper bound `E[A] ≪_ε |A|^{θ + ε}` implies the joint
sumset and difference-set lower bound `min(|A + A|, |A - A|) ≫_ε |A|^{(4 - θ) - ε}`. -/
theorem HasConvexAddEnergyBound.hasConvexSumDiffLowerBound {θ : ℝ}
    (h : HasConvexAddEnergyBound θ) : HasConvexSumDiffLowerBound (4 - θ) := by
  rw [hasConvexAddEnergyBound_iff] at h
  rw [hasConvexSumDiffLowerBound_iff]
  intro ε hε
  obtain ⟨C, hC, hE⟩ := h ε hε
  refine ⟨1 / C, one_div_pos.mpr hC, fun A hcard hconv ↦ ?_⟩
  have hApos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast (by omega : 0 < #A)
  have hEbound : (E[A] : ℝ) ≤ C * (#A : ℝ) ^ (θ + ε) := hE A hconv
  have hcs_add : #A ^ 4 ≤ #(A + A) * E[A] := by
    have h0 := le_card_add_mul_addEnergy A A
    calc
      #A ^ 4 = #A ^ 2 * #A ^ 2 := by ring
      _ ≤ #(A + A) * E[A] := h0
  have hcs_sub : #A ^ 4 ≤ #(A - A) * E[A] := by
    have h0 := le_card_add_mul_addEnergy A (-A)
    rw [card_neg, ← sub_eq_add_neg, addEnergy_neg_right_eq] at h0
    calc
      #A ^ 4 = #A ^ 2 * #A ^ 2 := by ring
      _ ≤ #(A - A) * E[A] := h0
  have hcs_min : (#A : ℝ) ^ (4 : ℝ) ≤ (min #(A + A) #(A - A) : ℝ) * (E[A] : ℝ) := by
    have hnat : #A ^ 4 ≤ min #(A + A) #(A - A) * E[A] := by
      rcases le_total #(A + A) #(A - A) with hle | hle
      · rw [min_eq_left hle]; exact hcs_add
      · rw [min_eq_right hle]; exact hcs_sub
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hnat
  have hprod :
      (#A : ℝ) ^ (4 - θ - ε) * (#A : ℝ) ^ (θ + ε) ≤
        (min #(A + A) #(A - A) : ℝ) * (C * (#A : ℝ) ^ (θ + ε)) := by
    have hexp : (#A : ℝ) ^ (4 - θ - ε) * (#A : ℝ) ^ (θ + ε) = (#A : ℝ) ^ (4 : ℝ) := by
      rw [← Real.rpow_add hApos]
      congr 1
      ring
    rw [hexp]
    exact hcs_min.trans (mul_le_mul_of_nonneg_left hEbound (by positivity))
  have hcancel : (#A : ℝ) ^ (4 - θ - ε) ≤ (min #(A + A) #(A - A) : ℝ) * C := by
    have hpos_rpow : 0 < (#A : ℝ) ^ (θ + ε) := Real.rpow_pos_of_pos hApos (θ + ε)
    nlinarith [mul_assoc ((min #(A + A) #(A - A) : ℝ)) C ((#A : ℝ) ^ (θ + ε))]
  rw [one_div_mul_eq_div, div_le_iff₀ hC]
  exact hcancel

/-- The convex additive energy conjecture (`Finset.ConvexEnergyConjecture`) implies the
Erdős–Hegyvári convex sumset and difference-set conjecture (`Finset.ConvexSumsetConjecture`). -/
theorem ConvexEnergyConjecture.convexSumsetConjecture
    (h : ConvexEnergyConjecture) : ConvexSumsetConjecture := by
  rw [convexEnergyConjecture_iff] at h
  rw [convexSumsetConjecture_iff, show (2 : ℝ) = 4 - 2 by norm_num]
  exact h.hasConvexSumDiffLowerBound

/-- Bloom's convex additive energy bound `E[A] ≪_ε |A|^{123/50 + ε}` implies the joint sumset
and difference-set lower bound exponent `77 / 50`. -/
theorem BloomConvexEnergyBound.hasConvexSumDiffLowerBound
    (h : BloomConvexEnergyBound) : HasConvexSumDiffLowerBound (77 / 50) := by
  rw [bloomConvexEnergyBound_iff] at h
  rw [show (77 / 50 : ℝ) = 4 - 123 / 50 by norm_num]
  exact h.hasConvexSumDiffLowerBound

/-! ### Quadratic Sharpness via Geometric Progressions -/

/-- Helper showing that any quantity `f A ≤ #A * #A` cannot grow faster than `(#A) ^ 2` on
additively convex sets, witnessed by `Finset.geomTwoFinset n`. -/
private lemma not_convexLowerBound_of_two_lt_aux {α : ℝ} (hα : 2 < α) (f : Finset ℝ → ℕ)
    (hf : ∀ A : Finset ℝ, f A ≤ #A * #A) :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ A : Finset ℝ, 2 ≤ #A → A.IsAddConvex → c * (#A : ℝ) ^ (α - ε) ≤ (f A : ℝ)) := by
  intro h
  let ε : ℝ := (α - 2) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨c, hc, hbound⟩ := h ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (max 2 ((1 / c) ^ (1 / ε)))
  have hn2_real : (2 : ℝ) < (n : ℝ) := (le_max_left 2 _).trans_lt hn
  have hn2 : 2 ≤ n := by
    have hlt : 2 < n := by exact_mod_cast hn2_real
    omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnc : (1 / c) ^ (1 / ε) < (n : ℝ) := (le_max_right 2 _).trans_lt hn
  have hA := hbound (geomTwoFinset n) (by simpa using hn2) (isAddConvex_geomTwoFinset n)
  rw [card_geomTwoFinset] at hA
  have hup_nat : f (geomTwoFinset n) ≤ n ^ 2 := by
    calc
      f (geomTwoFinset n) ≤ #(geomTwoFinset n) * #(geomTwoFinset n) := hf (geomTwoFinset n)
      _ = n ^ 2 := by rw [card_geomTwoFinset, sq]
  have hup : (f (geomTwoFinset n) : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hup_nat
  have hcomp : c * ((n : ℝ) ^ ε * (n : ℝ) ^ (2 : ℝ)) ≤ 1 * (n : ℝ) ^ (2 : ℝ) := by
    have hexp : (n : ℝ) ^ (α - ε) = (n : ℝ) ^ ε * (n : ℝ) ^ (2 : ℝ) := by
      rw [← Real.rpow_add hnpos]
      congr 1
      dsimp only [ε]
      ring
    rw [← hexp, one_mul]
    exact hA.trans hup
  have hpow_pos : 0 < (n : ℝ) ^ (2 : ℝ) := Real.rpow_pos_of_pos hnpos 2
  have hle : c * (n : ℝ) ^ ε ≤ 1 := by nlinarith
  have hle_inv : (n : ℝ) ^ ε ≤ 1 / c := (le_div_iff₀' hc).mpr hle
  have hlt_inv : 1 / c < (n : ℝ) ^ ε := by
    have hpow := Real.rpow_lt_rpow (by positivity) hnc hε
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one] at hpow
  exact hlt_inv.not_ge hle_inv

/-- Sharpness of the conjectured sumset exponent `2`: no `α > 2` satisfies
`Finset.HasConvexSumSetLowerBound α`, witnessed by `Finset.geomTwoFinset n`. -/
theorem not_hasConvexSumSetLowerBound_of_two_lt {α : ℝ} (hα : 2 < α) :
    ¬ HasConvexSumSetLowerBound α := by
  rw [hasConvexSumSetLowerBound_iff]
  exact not_convexLowerBound_of_two_lt_aux hα (fun A ↦ #(A + A)) fun _ ↦ card_add_le

/-- Sharpness of the conjectured difference-set exponent `2`: no `α > 2` satisfies
`Finset.HasConvexDiffSetLowerBound α`, witnessed by `Finset.geomTwoFinset n`. -/
theorem not_hasConvexDiffSetLowerBound_of_two_lt {α : ℝ} (hα : 2 < α) :
    ¬ HasConvexDiffSetLowerBound α := by
  rw [hasConvexDiffSetLowerBound_iff]
  exact not_convexLowerBound_of_two_lt_aux hα (fun A ↦ #(A - A)) fun _ ↦ card_sub_le

/-- Sharpness of the conjectured joint exponent `2`: no `α > 2` satisfies
`Finset.HasConvexSumDiffLowerBound α`. -/
theorem not_hasConvexSumDiffLowerBound_of_two_lt {α : ℝ} (hα : 2 < α) :
    ¬ HasConvexSumDiffLowerBound α := fun h ↦
  not_hasConvexSumSetLowerBound_of_two_lt hα h.hasConvexSumSetLowerBound

end Finset
