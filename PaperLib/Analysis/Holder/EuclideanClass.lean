module

public import PaperLib.Analysis.Holder.IntervalHolder
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Euclidean Hölder Spaces on General Normed Domains

This module defines classical $C^{s,\gamma}$ and $C^\alpha$ Hölder regularity classes and norms
for functions between arbitrary real normed spaces `E` and `F` over a domain `U : Set E`,
building on the integer Hölder order `Real.holderOrder` from
`PaperLib.Analysis.Holder.IntervalHolder`.

## Main declarations

* `Real.holderFrac`, `Real.holderFrac_def`, `Real.holderFrac_pos`, `Real.holderFrac_le_one`,
  `Real.holderOrder_add_holderFrac`, `Real.holderFrac_natCast`, `Real.holderFrac_of_le_one`,
  `Real.holderFrac_add_one`: fractional Hölder exponent $\alpha - (\lceil \alpha \rceil - 1) \in
  (0, 1]$ for $\alpha > 0$.
* `HolderClass.seminormOn`, `HolderClass.derivSupOn`, `HolderClass.IsCsGammaOn`,
  `HolderClass.csGammaNormOn`, `HolderClass.IsHolderOn`, `HolderClass.holderNormOn`,
  `HolderClass.IsHolderBallOn`: Hölder seminorm, $j$-th Fréchet derivative supremum, $C^{s,\gamma}$
  and $C^\alpha$ regularity predicates, norms, and Hölder balls on a domain `U : Set E`, together
  with full `_def` / `_iff` unfolding APIs.
* `HolderClass.seminormOn_nonneg`, `HolderClass.derivSupOn_nonneg`,
  `HolderClass.csGammaNormOn_nonneg`, `HolderClass.holderNormOn_nonneg`: unconditional
  nonnegativity of the seminorms and norms.
* `HolderClass.seminormOn_le_iff`, `HolderClass.norm_sub_le_seminormOn_mul`,
  `HolderClass.derivSupOn_le_iff`, `HolderClass.norm_iteratedFDerivWithin_le_derivSupOn`,
  `HolderClass.norm_iteratedFDerivWithin_le_csGammaNormOn`,
  `HolderClass.norm_apply_le_csGammaNormOn`, `HolderClass.norm_apply_le_holderNormOn`,
  `HolderClass.IsHolderBallOn.norm_apply_le`,
  `HolderClass.norm_iteratedFDerivWithin_sub_le_csGammaNormOn`: pointwise derivative and
  Hölder-difference bounds.
* `HolderClass.seminormOn_const`, `HolderClass.isCsGammaOn_const`,
  `HolderClass.csGammaNormOn_const`, `HolderClass.isHolderBallOn_const`,
  `HolderClass.isHolderBallOn_zero`: constant and zero functions.
* `HolderClass.IsHolderBallOn.mono_bound`, `HolderClass.IsHolderBallOn.congr`,
  `HolderClass.IsCsGammaOn.mono_set`, `HolderClass.IsHolderBallOn.mono_set`,
  `HolderClass.IsHolderBallOn.neg`, `HolderClass.IsHolderBallOn.smul`,
  `HolderClass.IsHolderBallOn.add`, `HolderClass.IsHolderBallOn.sub`: order, congruence,
  restriction to open subsets, and vector-space closure properties.
* `HolderClass.IsCsGammaOn.comp_linearIsometryEquiv`,
  `HolderClass.holderNormOn_comp_linearIsometryEquiv`,
  `HolderClass.IsHolderBallOn.comp_linearIsometryEquiv`: exact invariance of $C^{s,\gamma}$ and
  $C^\alpha$ regularity and norms under precomposition with linear isometry equivalences.
-/

public section

noncomputable section

open Set

/-! ### 1. Fractional Hölder Exponent -/

namespace Real

/-- The fractional Hölder exponent `α - holderOrder α`, lying in `(0, 1]` whenever `α > 0`. -/
def holderFrac (α : ℝ) : ℝ :=
  α - (Real.holderOrder α : ℝ)

/-- Definitional unfolding of `Real.holderFrac`. -/
theorem holderFrac_def (α : ℝ) : holderFrac α = α - (holderOrder α : ℝ) := by
  rfl

/-- For `α > 0`, the fractional Hölder exponent `holderFrac α` is strictly positive. -/
theorem holderFrac_pos {α : ℝ} (hα : 0 < α) : 0 < holderFrac α :=
  sub_holderOrder_pos hα

/-- For `α > 0`, the fractional Hölder exponent `holderFrac α` is at most `1`. -/
theorem holderFrac_le_one {α : ℝ} (hα : 0 < α) : holderFrac α ≤ 1 :=
  sub_holderOrder_le_one hα

/-- The integer and fractional Hölder exponents sum to `α`. -/
@[simp]
theorem holderOrder_add_holderFrac (α : ℝ) : (holderOrder α : ℝ) + holderFrac α = α := by
  rw [holderFrac_def]
  ring

/-- For a positive natural number `n`, `holderFrac (n : ℝ) = 1`. -/
theorem holderFrac_natCast {n : ℕ} (hn : 0 < n) : holderFrac (n : ℝ) = 1 := by
  rw [holderFrac_def, holderOrder_natCast, Nat.cast_sub hn, Nat.cast_one]
  ring

/-- For `α ≤ 1`, `holderFrac α = α`. -/
theorem holderFrac_of_le_one {α : ℝ} (hα : α ≤ 1) : holderFrac α = α := by
  rw [holderFrac_def, holderOrder_of_le_one hα, Nat.cast_zero, sub_zero]

/-- Adding `1` to a positive exponent `α > 0` leaves `holderFrac` unchanged. -/
theorem holderFrac_add_one {α : ℝ} (hα : 0 < α) : holderFrac (α + 1) = holderFrac α := by
  rw [holderFrac_def, holderFrac_def, holderOrder_add_one hα, Nat.cast_add, Nat.cast_one]
  ring

end Real

/-! ### 2. Hölder Classes on Normed Domains -/

namespace HolderClass

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! #### Definitions and Unfolding API -/

/-- The `γ`-Hölder seminorm of `g : E → F` on a domain `U : Set E`, defined as the supremum of
`‖g u - g v‖ / ‖u - v‖ ^ γ` over distinct points `u, v ∈ U` (and `0`). -/
def seminormOn (γ : ℝ) (U : Set E) (g : E → F) : ℝ :=
  sSup (insert (0 : ℝ)
    {r : ℝ | ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ r = ‖g u - g v‖ / ‖u - v‖ ^ γ})

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Definitional unfolding of `HolderClass.seminormOn`. -/
theorem seminormOn_def (γ : ℝ) (U : Set E) (g : E → F) :
    seminormOn γ U g =
      sSup (insert (0 : ℝ)
        {r : ℝ | ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ r = ‖g u - g v‖ / ‖u - v‖ ^ γ}) := by
  rfl

/-- The supremum of `‖iteratedFDerivWithin ℝ j g U u‖` over `u ∈ U` (and `0`). -/
def derivSupOn (j : ℕ) (U : Set E) (g : E → F) : ℝ :=
  sSup (insert (0 : ℝ) {r : ℝ | ∃ u ∈ U, r = ‖iteratedFDerivWithin ℝ j g U u‖})

/-- Definitional unfolding of `HolderClass.derivSupOn`. -/
theorem derivSupOn_def (j : ℕ) (U : Set E) (g : E → F) :
    derivSupOn j U g =
      sSup (insert (0 : ℝ) {r : ℝ | ∃ u ∈ U, r = ‖iteratedFDerivWithin ℝ j g U u‖}) := by
  rfl

/-- Membership of `g : E → F` in the bounded Hölder space `C^{s, γ}(U)`: `g` is `C^s` on `U`, all
iterated Fréchet derivatives of order `j ≤ s` are bounded on `U`, and the `s`-th derivative has
bounded `γ`-Hölder difference quotients on `U`. -/
def IsCsGammaOn (s : ℕ) (γ : ℝ) (U : Set E) (g : E → F) : Prop :=
  ContDiffOn ℝ s g U ∧
    (∀ j ≤ s, BddAbove {r : ℝ | ∃ u ∈ U, r = ‖iteratedFDerivWithin ℝ j g U u‖}) ∧
    BddAbove {r : ℝ | ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧
      r = ‖iteratedFDerivWithin ℝ s g U u - iteratedFDerivWithin ℝ s g U v‖ / ‖u - v‖ ^ γ}

/-- Definitional unfolding of `HolderClass.IsCsGammaOn`. -/
theorem isCsGammaOn_def (s : ℕ) (γ : ℝ) (U : Set E) (g : E → F) :
    IsCsGammaOn s γ U g =
      (ContDiffOn ℝ s g U ∧
        (∀ j ≤ s, BddAbove {r : ℝ | ∃ u ∈ U, r = ‖iteratedFDerivWithin ℝ j g U u‖}) ∧
        BddAbove {r : ℝ | ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧
          r = ‖iteratedFDerivWithin ℝ s g U u - iteratedFDerivWithin ℝ s g U v‖ /
            ‖u - v‖ ^ γ}) := by
  rfl

/-- Characterization of `HolderClass.IsCsGammaOn`. -/
theorem isCsGammaOn_iff {s : ℕ} {γ : ℝ} {U : Set E} {g : E → F} :
    IsCsGammaOn s γ U g ↔
      ContDiffOn ℝ s g U ∧
        (∀ j ≤ s, BddAbove {r : ℝ | ∃ u ∈ U, r = ‖iteratedFDerivWithin ℝ j g U u‖}) ∧
        BddAbove {r : ℝ | ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧
          r = ‖iteratedFDerivWithin ℝ s g U u - iteratedFDerivWithin ℝ s g U v‖ /
            ‖u - v‖ ^ γ} := by
  rfl

/-- The `C^{s, γ}(U)` norm of `g : E → F`, given by the maximum of the derivative suprema of order
`0 ≤ j ≤ s` plus the `γ`-Hölder seminorm of the `s`-th iterated Fréchet derivative. -/
def csGammaNormOn (s : ℕ) (γ : ℝ) (U : Set E) (g : E → F) : ℝ :=
  (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ derivSupOn j U g) +
    seminormOn γ U (iteratedFDerivWithin ℝ s g U)

/-- Definitional unfolding of `HolderClass.csGammaNormOn`. -/
theorem csGammaNormOn_def (s : ℕ) (γ : ℝ) (U : Set E) (g : E → F) :
    csGammaNormOn s γ U g =
      (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ derivSupOn j U g) +
        seminormOn γ U (iteratedFDerivWithin ℝ s g U) := by
  rfl

/-- Membership of `g : E → F` in the Hölder space `C^α(U)`, defined as
`C^{holderOrder α, holderFrac α}(U)`. -/
def IsHolderOn (α : ℝ) (U : Set E) (g : E → F) : Prop :=
  IsCsGammaOn (Real.holderOrder α) (Real.holderFrac α) U g

/-- Definitional unfolding of `HolderClass.IsHolderOn`. -/
theorem isHolderOn_def (α : ℝ) (U : Set E) (g : E → F) :
    IsHolderOn α U g = IsCsGammaOn (Real.holderOrder α) (Real.holderFrac α) U g := by
  rfl

/-- Characterization of `HolderClass.IsHolderOn`. -/
theorem isHolderOn_iff {α : ℝ} {U : Set E} {g : E → F} :
    IsHolderOn α U g ↔ IsCsGammaOn (Real.holderOrder α) (Real.holderFrac α) U g := by
  rfl

/-- The `C^α(U)` Hölder norm of `g : E → F`. -/
def holderNormOn (α : ℝ) (U : Set E) (g : E → F) : ℝ :=
  csGammaNormOn (Real.holderOrder α) (Real.holderFrac α) U g

/-- Definitional unfolding of `HolderClass.holderNormOn`. -/
theorem holderNormOn_def (α : ℝ) (U : Set E) (g : E → F) :
    holderNormOn α U g = csGammaNormOn (Real.holderOrder α) (Real.holderFrac α) U g := by
  rfl

/-- Membership of `g : E → F` in the closed `C^α(U)` Hölder ball of radius `L`. -/
def IsHolderBallOn (α L : ℝ) (U : Set E) (g : E → F) : Prop :=
  IsHolderOn α U g ∧ holderNormOn α U g ≤ L

/-- Definitional unfolding of `HolderClass.IsHolderBallOn`. -/
theorem isHolderBallOn_def (α L : ℝ) (U : Set E) (g : E → F) :
    IsHolderBallOn α L U g = (IsHolderOn α U g ∧ holderNormOn α U g ≤ L) := by
  rfl

/-- Characterization of `HolderClass.IsHolderBallOn`. -/
@[simp]
theorem isHolderBallOn_iff {α L : ℝ} {U : Set E} {g : E → F} :
    IsHolderBallOn α L U g ↔ IsHolderOn α U g ∧ holderNormOn α U g ≤ L := by
  rfl

/-! #### Private Supremum Helpers -/

private lemma sSup_insert_zero_nonneg {S : Set ℝ} (hS : ∀ r ∈ S, 0 ≤ r) :
    0 ≤ sSup (insert (0 : ℝ) S) :=
  Real.sSup_nonneg fun r hr ↦ by
    rcases mem_insert_iff.mp hr with rfl | hrS
    · exact le_rfl
    · exact hS r hrS

private lemma sSup_insert_zero_le_iff {S : Set ℝ} {L : ℝ} (hL : 0 ≤ L) (hBdd : BddAbove S) :
    sSup (insert (0 : ℝ) S) ≤ L ↔ ∀ r ∈ S, r ≤ L := by
  constructor
  · intro h r hr
    exact (le_csSup (hBdd.insert 0) (mem_insert_of_mem 0 hr)).trans h
  · intro h
    refine csSup_le (insert_nonempty 0 S) fun r hr ↦ ?_
    rcases mem_insert_iff.mp hr with rfl | hrS
    · exact hL
    · exact h r hrS

private lemma sSup_insert_zero_le {S : Set ℝ} {L : ℝ} (hL : 0 ≤ L) (h : ∀ r ∈ S, r ≤ L) :
    sSup (insert (0 : ℝ) S) ≤ L := by
  refine csSup_le (insert_nonempty 0 S) fun r hr ↦ ?_
  rcases mem_insert_iff.mp hr with rfl | hrS
  · exact hL
  · exact h r hrS

private lemma sSup_insert_zero_mul {c : ℝ} (hc : 0 ≤ c) {S : Set ℝ}
    (hBdd : BddAbove S) (hS : ∀ r ∈ S, 0 ≤ r) :
    sSup (insert (0 : ℝ) ((fun r ↦ c * r) '' S)) = c * sSup (insert (0 : ℝ) S) := by
  have hBdd' : BddAbove ((fun r ↦ c * r) '' S) := by
    obtain ⟨M, hM⟩ := hBdd
    exact ⟨c * M, by rintro _ ⟨r, hr, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hr) hc⟩
  apply le_antisymm
  · refine sSup_insert_zero_le (mul_nonneg hc (sSup_insert_zero_nonneg hS)) ?_
    rintro _ ⟨r, hr, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup (hBdd.insert 0) (mem_insert_of_mem 0 hr)) hc
  · rcases eq_or_lt_of_le hc with rfl | hcpos
    · rw [zero_mul]
      exact sSup_insert_zero_nonneg (by rintro _ ⟨r, hr, rfl⟩; simp)
    · rw [← le_div_iff₀' hcpos]
      refine (sSup_insert_zero_le_iff (div_nonneg (sSup_insert_zero_nonneg (by
        rintro _ ⟨r, hr, rfl⟩; exact mul_nonneg hc (hS r hr))) hc) hBdd).mpr fun r hr ↦ ?_
      rw [le_div_iff₀' hcpos]
      exact le_csSup (hBdd'.insert 0) (mem_insert_of_mem 0 ⟨r, hr, rfl⟩)

private lemma bddAbove_of_le_const {S : Set ℝ} {M : ℝ} (h : ∀ r ∈ S, r ≤ M) : BddAbove S :=
  ⟨M, h⟩

private lemma bddAbove_of_image_mul {c : ℝ} (hc : 0 ≤ c) {S : Set ℝ} (hBdd : BddAbove S) :
    BddAbove ((fun r ↦ c * r) '' S) := by
  obtain ⟨M, hM⟩ := hBdd
  exact ⟨c * M, by rintro _ ⟨r, hr, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hr) hc⟩

private lemma iteratedFDerivWithin_eq_of_isOpen_subset {V U : Set E} (hV : IsOpen V)
    (hVU : V ⊆ U) (j : ℕ) (g : E → F) {x : E} (hx : x ∈ V) :
    iteratedFDerivWithin ℝ j g V x = iteratedFDerivWithin ℝ j g U x := by
  have hEq : V =ᶠ[nhds x] U := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact ⟨fun _ ↦ hVU hy, fun _ ↦ hy⟩
  exact iteratedFDerivWithin_congr_set hEq j

/-! #### Nonnegativity and Pointwise Bounds -/

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- The Hölder seminorm `seminormOn γ U g` is always nonnegative. -/
theorem seminormOn_nonneg (γ : ℝ) (U : Set E) (g : E → F) : 0 ≤ seminormOn γ U g := by
  rw [seminormOn_def]
  refine sSup_insert_zero_nonneg ?_
  rintro _ ⟨u, _, v, _, _, rfl⟩
  exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- The derivative supremum `derivSupOn j U g` is always nonnegative. -/
theorem derivSupOn_nonneg (j : ℕ) (U : Set E) (g : E → F) : 0 ≤ derivSupOn j U g := by
  rw [derivSupOn_def]
  refine sSup_insert_zero_nonneg ?_
  rintro _ ⟨u, _, rfl⟩
  exact norm_nonneg _

/-- The `C^{s, γ}` norm `csGammaNormOn s γ U g` is always nonnegative. -/
theorem csGammaNormOn_nonneg (s : ℕ) (γ : ℝ) (U : Set E) (g : E → F) :
    0 ≤ csGammaNormOn s γ U g := by
  rw [csGammaNormOn_def]
  have h0 : 0 ≤ (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one
      (fun j ↦ derivSupOn j U g) :=
    (derivSupOn_nonneg 0 U g).trans
      (Finset.le_sup' (f := fun j ↦ derivSupOn j U g) (Finset.mem_range.mpr (Nat.zero_lt_succ s)))
  exact add_nonneg h0 (seminormOn_nonneg _ _ _)

/-- The `C^α` Hölder norm `holderNormOn α U g` is always nonnegative. -/
theorem holderNormOn_nonneg (α : ℝ) (U : Set E) (g : E → F) : 0 ≤ holderNormOn α U g :=
  csGammaNormOn_nonneg _ _ _ _

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Upper bound criterion for `seminormOn γ U g` without a prior `BddAbove` hypothesis. -/
theorem seminormOn_le {γ L : ℝ} {U : Set E} {g : E → F} (hL : 0 ≤ L)
    (h : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ‖g u - g v‖ / ‖u - v‖ ^ γ ≤ L) :
    seminormOn γ U g ≤ L := by
  rw [seminormOn_def]
  refine sSup_insert_zero_le hL ?_
  rintro _ ⟨u, hu, v, hv, huv, rfl⟩
  exact h u hu v hv huv

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Upper bound criterion for `seminormOn γ U g` from a multiplicative Hölder bound. -/
theorem seminormOn_le_of_mul {γ L : ℝ} {U : Set E} {g : E → F} (hL : 0 ≤ L)
    (h : ∀ u ∈ U, ∀ v ∈ U, ‖g u - g v‖ ≤ L * ‖u - v‖ ^ γ) :
    seminormOn γ U g ≤ L := by
  refine seminormOn_le hL fun u hu v hv huv ↦ ?_
  have hpos : 0 < ‖u - v‖ ^ γ :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv)) γ
  exact (div_le_iff₀ hpos).mpr (h u hu v hv)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Equivalence characterizing `seminormOn γ U g ≤ L` when the difference quotients are bounded
above. -/
theorem seminormOn_le_iff {γ L : ℝ} {U : Set E} {g : E → F} (hL : 0 ≤ L)
    (hBdd : BddAbove {r : ℝ | ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ r = ‖g u - g v‖ / ‖u - v‖ ^ γ}) :
    seminormOn γ U g ≤ L ↔
      ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ‖g u - g v‖ / ‖u - v‖ ^ γ ≤ L := by
  rw [seminormOn_def, sSup_insert_zero_le_iff hL hBdd]
  constructor
  · intro h u hu v hv huv
    exact h _ ⟨u, hu, v, hv, huv, rfl⟩
  · rintro h _ ⟨u, hu, v, hv, huv, rfl⟩
    exact h u hu v hv huv

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Pointwise Hölder difference bound controlled by `seminormOn γ U g`. -/
theorem norm_sub_le_seminormOn_mul {γ : ℝ} {U : Set E} {g : E → F}
    (hBdd : BddAbove {r : ℝ | ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ r = ‖g u - g v‖ / ‖u - v‖ ^ γ})
    {u v : E} (hu : u ∈ U) (hv : v ∈ U) :
    ‖g u - g v‖ ≤ seminormOn γ U g * ‖u - v‖ ^ γ := by
  by_cases huv : u = v
  · subst huv
    rw [sub_self, norm_zero]
    exact mul_nonneg (seminormOn_nonneg γ U g) (Real.rpow_nonneg (norm_nonneg _) γ)
  · have hpos : 0 < ‖u - v‖ ^ γ :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv)) γ
    have hq : ‖g u - g v‖ / ‖u - v‖ ^ γ ≤ seminormOn γ U g := by
      rw [seminormOn_def]
      exact le_csSup (hBdd.insert 0) (mem_insert_of_mem 0 ⟨u, hu, v, hv, huv, rfl⟩)
    exact (div_le_iff₀ hpos).mp hq

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Multiplicative equivalence characterizing `seminormOn γ U g ≤ L` when the difference quotients
are bounded above. -/
theorem seminormOn_le_iff_mul {γ L : ℝ} {U : Set E} {g : E → F} (hL : 0 ≤ L)
    (hBdd : BddAbove {r : ℝ | ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ r = ‖g u - g v‖ / ‖u - v‖ ^ γ}) :
    seminormOn γ U g ≤ L ↔ ∀ u ∈ U, ∀ v ∈ U, ‖g u - g v‖ ≤ L * ‖u - v‖ ^ γ := by
  constructor
  · intro h u hu v hv
    exact (norm_sub_le_seminormOn_mul hBdd hu hv).trans
      (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (norm_nonneg _) γ))
  · exact seminormOn_le_of_mul hL

/-- Upper bound criterion for `derivSupOn j U g` without a prior `BddAbove` hypothesis. -/
theorem derivSupOn_le {j : ℕ} {L : ℝ} {U : Set E} {g : E → F} (hL : 0 ≤ L)
    (h : ∀ u ∈ U, ‖iteratedFDerivWithin ℝ j g U u‖ ≤ L) :
    derivSupOn j U g ≤ L := by
  rw [derivSupOn_def]
  refine sSup_insert_zero_le hL ?_
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu

/-- Equivalence characterizing `derivSupOn j U g ≤ L` when the `j`-th derivative norms are bounded
above. -/
theorem derivSupOn_le_iff {j : ℕ} {L : ℝ} {U : Set E} {g : E → F} (hL : 0 ≤ L)
    (hBdd : BddAbove {r : ℝ | ∃ u ∈ U, r = ‖iteratedFDerivWithin ℝ j g U u‖}) :
    derivSupOn j U g ≤ L ↔ ∀ u ∈ U, ‖iteratedFDerivWithin ℝ j g U u‖ ≤ L := by
  rw [derivSupOn_def, sSup_insert_zero_le_iff hL hBdd]
  constructor
  · intro h u hu
    exact h _ ⟨u, hu, rfl⟩
  · rintro h _ ⟨u, hu, rfl⟩
    exact h u hu

/-- Pointwise bound on `‖iteratedFDerivWithin ℝ j g U u‖` by `derivSupOn j U g`. -/
theorem norm_iteratedFDerivWithin_le_derivSupOn {j : ℕ} {U : Set E} {g : E → F}
    (hBdd : BddAbove {r : ℝ | ∃ u ∈ U, r = ‖iteratedFDerivWithin ℝ j g U u‖})
    {u : E} (hu : u ∈ U) :
    ‖iteratedFDerivWithin ℝ j g U u‖ ≤ derivSupOn j U g := by
  rw [derivSupOn_def]
  exact le_csSup (hBdd.insert 0) (mem_insert_of_mem 0 ⟨u, hu, rfl⟩)

/-- For `j ≤ s`, `derivSupOn j U g` is bounded above by `csGammaNormOn s γ U g`. -/
theorem derivSupOn_le_csGammaNormOn {j s : ℕ} (hj : j ≤ s) (γ : ℝ) (U : Set E) (g : E → F) :
    derivSupOn j U g ≤ csGammaNormOn s γ U g := by
  rw [csGammaNormOn_def]
  have h1 : derivSupOn j U g ≤
      (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ derivSupOn k U g) :=
    Finset.le_sup' (f := fun k ↦ derivSupOn k U g) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  linarith [seminormOn_nonneg γ U (iteratedFDerivWithin ℝ s g U)]

/-- The top-derivative seminorm is bounded above by `csGammaNormOn s γ U g`. -/
theorem seminormOn_iteratedFDerivWithin_le_csGammaNormOn (s : ℕ) (γ : ℝ) (U : Set E) (g : E → F) :
    seminormOn γ U (iteratedFDerivWithin ℝ s g U) ≤ csGammaNormOn s γ U g := by
  rw [csGammaNormOn_def]
  have h0 : 0 ≤ (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one
      (fun k ↦ derivSupOn k U g) :=
    (derivSupOn_nonneg 0 U g).trans
      (Finset.le_sup' (f := fun k ↦ derivSupOn k U g) (Finset.mem_range.mpr (Nat.zero_lt_succ s)))
  linarith

/-- Pointwise bound on `‖iteratedFDerivWithin ℝ j g U u‖` by `csGammaNormOn s γ U g` for `j ≤ s`. -/
theorem norm_iteratedFDerivWithin_le_csGammaNormOn {s j : ℕ} {γ : ℝ} {U : Set E} {g : E → F}
    (hg : IsCsGammaOn s γ U g) (hj : j ≤ s) {u : E} (hu : u ∈ U) :
    ‖iteratedFDerivWithin ℝ j g U u‖ ≤ csGammaNormOn s γ U g :=
  (norm_iteratedFDerivWithin_le_derivSupOn (hg.2.1 j hj) hu).trans
    (derivSupOn_le_csGammaNormOn hj γ U g)

/-- Pointwise value bound `‖g u‖ ≤ csGammaNormOn s γ U g` on `U`. -/
theorem norm_apply_le_csGammaNormOn {s : ℕ} {γ : ℝ} {U : Set E} {g : E → F}
    (hg : IsCsGammaOn s γ U g) {u : E} (hu : u ∈ U) :
    ‖g u‖ ≤ csGammaNormOn s γ U g := by
  rw [← norm_iteratedFDerivWithin_zero (𝕜 := ℝ) (s := U)]
  exact norm_iteratedFDerivWithin_le_csGammaNormOn hg (Nat.zero_le s) hu

/-- Pointwise value bound `‖g u‖ ≤ holderNormOn α U g` on `U`. -/
theorem norm_apply_le_holderNormOn {α : ℝ} {U : Set E} {g : E → F}
    (hg : IsHolderOn α U g) {u : E} (hu : u ∈ U) :
    ‖g u‖ ≤ holderNormOn α U g :=
  norm_apply_le_csGammaNormOn hg hu

/-- Pointwise value bound `‖g u‖ ≤ L` for `g` in the `C^α(U)` Hölder ball of radius `L`. -/
theorem IsHolderBallOn.norm_apply_le {α L : ℝ} {U : Set E} {g : E → F}
    (hg : IsHolderBallOn α L U g) {u : E} (hu : u ∈ U) :
    ‖g u‖ ≤ L :=
  (norm_apply_le_holderNormOn hg.1 hu).trans hg.2

/-- Pointwise Hölder difference bound on the `s`-th iterated Fréchet derivative controlled by
`csGammaNormOn s γ U g`. -/
theorem norm_iteratedFDerivWithin_sub_le_csGammaNormOn {s : ℕ} {γ : ℝ} {U : Set E} {g : E → F}
    (hg : IsCsGammaOn s γ U g) {u v : E} (hu : u ∈ U) (hv : v ∈ U) :
    ‖iteratedFDerivWithin ℝ s g U u - iteratedFDerivWithin ℝ s g U v‖ ≤
      csGammaNormOn s γ U g * ‖u - v‖ ^ γ :=
  (norm_sub_le_seminormOn_mul hg.2.2 hu hv).trans
    (mul_le_mul_of_nonneg_right (seminormOn_iteratedFDerivWithin_le_csGammaNormOn s γ U g)
      (Real.rpow_nonneg (norm_nonneg _) γ))

/-- Pointwise Hölder difference bound on the top iterated Fréchet derivative controlled by
`holderNormOn α U g`. -/
theorem norm_iteratedFDerivWithin_sub_le_holderNormOn {α : ℝ} {U : Set E} {g : E → F}
    (hg : IsHolderOn α U g) {u v : E} (hu : u ∈ U) (hv : v ∈ U) :
    ‖iteratedFDerivWithin ℝ (Real.holderOrder α) g U u -
        iteratedFDerivWithin ℝ (Real.holderOrder α) g U v‖ ≤
      holderNormOn α U g * ‖u - v‖ ^ Real.holderFrac α :=
  norm_iteratedFDerivWithin_sub_le_csGammaNormOn hg hu hv

/-! #### Constant and Zero Functions -/

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- The Hölder seminorm of a constant function is `0`. -/
@[simp]
theorem seminormOn_const (γ : ℝ) (U : Set E) (c : F) :
    seminormOn γ U (fun _ : E ↦ c) = 0 := by
  refine le_antisymm ?_ (seminormOn_nonneg γ U _)
  refine seminormOn_le le_rfl fun u _ v _ _ ↦ ?_
  simp

/-- For `j ≠ 0`, the `j`-th derivative supremum of a constant function is `0`. -/
@[simp]
theorem derivSupOn_const_of_ne {j : ℕ} (hj : j ≠ 0) (U : Set E) (c : F) :
    derivSupOn j U (fun _ : E ↦ c) = 0 := by
  refine le_antisymm ?_ (derivSupOn_nonneg j U _)
  refine derivSupOn_le le_rfl fun u _ ↦ ?_
  rw [iteratedFDerivWithin_const_of_ne hj c U]
  simp

/-- The `0`-th derivative supremum of a constant function is at most `‖c‖`. -/
theorem derivSupOn_zero_const_le (U : Set E) (c : F) :
    derivSupOn 0 U (fun _ : E ↦ c) ≤ ‖c‖ := by
  refine derivSupOn_le (norm_nonneg c) fun u _ ↦ ?_
  rw [norm_iteratedFDerivWithin_zero]

/-- On a nonempty domain `U`, the `0`-th derivative supremum of a constant function equals `‖c‖`. -/
theorem derivSupOn_zero_const {U : Set E} (hU : U.Nonempty) (c : F) :
    derivSupOn 0 U (fun _ : E ↦ c) = ‖c‖ := by
  refine le_antisymm (derivSupOn_zero_const_le U c) ?_
  obtain ⟨u, hu⟩ := hU
  have hBdd : BddAbove {r : ℝ | ∃ x ∈ U, r = ‖iteratedFDerivWithin ℝ 0 (fun _ : E ↦ c) U x‖} :=
    bddAbove_of_le_const (by rintro _ ⟨x, _, rfl⟩; rw [norm_iteratedFDerivWithin_zero])
  simpa [norm_iteratedFDerivWithin_zero] using norm_iteratedFDerivWithin_le_derivSupOn hBdd hu

/-- Every constant function belongs to `C^{s, γ}(U)`. -/
theorem isCsGammaOn_const (s : ℕ) (γ : ℝ) (U : Set E) (c : F) :
    IsCsGammaOn s γ U (fun _ : E ↦ c) := by
  refine ⟨contDiffOn_const, fun j _ ↦ ?_, ?_⟩
  · refine bddAbove_of_le_const (M := ‖c‖) ?_
    rintro _ ⟨u, _, rfl⟩
    by_cases hj : j = 0
    · subst hj; rw [norm_iteratedFDerivWithin_zero]
    · rw [iteratedFDerivWithin_const_of_ne hj c U]; simp
  · refine bddAbove_of_le_const (M := 0) ?_
    rintro _ ⟨u, _, v, _, _, rfl⟩
    by_cases hs : s = 0
    · subst hs
      have h0 : iteratedFDerivWithin ℝ 0 (fun _ : E ↦ c) U u =
          iteratedFDerivWithin ℝ 0 (fun _ : E ↦ c) U v := by
        ext m; simp [iteratedFDerivWithin_zero_apply]
      simp [h0]
    · rw [iteratedFDerivWithin_const_of_ne hs c U]; simp

/-- The `C^{s, γ}(U)` norm of a constant function is at most `‖c‖`. -/
theorem csGammaNormOn_const_le (s : ℕ) (γ : ℝ) (U : Set E) (c : F) :
    csGammaNormOn s γ U (fun _ : E ↦ c) ≤ ‖c‖ := by
  rw [csGammaNormOn_def]
  have hsup : (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one
      (fun j ↦ derivSupOn j U (fun _ : E ↦ c)) ≤ ‖c‖ := by
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    by_cases hj : j = 0
    · subst hj; exact derivSupOn_zero_const_le U c
    · rw [derivSupOn_const_of_ne hj U c]; exact norm_nonneg c
  have hsem : seminormOn γ U (iteratedFDerivWithin ℝ s (fun _ : E ↦ c) U) = 0 := by
    refine le_antisymm ?_ (seminormOn_nonneg _ _ _)
    refine seminormOn_le le_rfl fun u _ v _ _ ↦ ?_
    by_cases hs : s = 0
    · subst hs
      have h0 : iteratedFDerivWithin ℝ 0 (fun _ : E ↦ c) U u =
          iteratedFDerivWithin ℝ 0 (fun _ : E ↦ c) U v := by
        ext m; simp [iteratedFDerivWithin_zero_apply]
      simp [h0]
    · rw [iteratedFDerivWithin_const_of_ne hs c U]; simp
  linarith

/-- On a nonempty domain `U`, the `C^{s, γ}(U)` norm of a constant function equals `‖c‖`. -/
theorem csGammaNormOn_const (s : ℕ) (γ : ℝ) {U : Set E} (hU : U.Nonempty) (c : F) :
    csGammaNormOn s γ U (fun _ : E ↦ c) = ‖c‖ := by
  refine le_antisymm (csGammaNormOn_const_le s γ U c) ?_
  obtain ⟨u, hu⟩ := hU
  exact norm_apply_le_csGammaNormOn (isCsGammaOn_const s γ U c) hu

/-- Every constant function belongs to `C^α(U)`. -/
theorem isHolderOn_const (α : ℝ) (U : Set E) (c : F) :
    IsHolderOn α U (fun _ : E ↦ c) :=
  isCsGammaOn_const _ _ _ _

/-- On a nonempty domain `U`, the `C^α(U)` norm of a constant function equals `‖c‖`. -/
theorem holderNormOn_const (α : ℝ) {U : Set E} (hU : U.Nonempty) (c : F) :
    holderNormOn α U (fun _ : E ↦ c) = ‖c‖ :=
  csGammaNormOn_const _ _ hU c

/-- A constant function with `‖c‖ ≤ L` lies in the `C^α(U)` Hölder ball of radius `L`. -/
theorem isHolderBallOn_const (α : ℝ) {L : ℝ} (U : Set E) {c : F} (hc : ‖c‖ ≤ L) :
    IsHolderBallOn α L U (fun _ : E ↦ c) :=
  ⟨isHolderOn_const α U c, (csGammaNormOn_const_le _ _ U c).trans hc⟩

/-- The zero function lies in the `C^α(U)` Hölder ball of every nonnegative radius `L`. -/
theorem isHolderBallOn_zero (α : ℝ) {L : ℝ} (hL : 0 ≤ L) (U : Set E) :
    IsHolderBallOn α L U (0 : E → F) :=
  isHolderBallOn_const α U (c := (0 : F)) (by rw [norm_zero]; exact hL)

/-! #### Monotonicity, Congruence, and Open-Subset Restriction -/

/-- Any radius of a nonempty Hölder ball is nonnegative. -/
theorem IsHolderBallOn.nonneg_bound {α L : ℝ} {U : Set E} {g : E → F}
    (hg : IsHolderBallOn α L U g) : 0 ≤ L :=
  (holderNormOn_nonneg α U g).trans hg.2

/-- Monotonicity of `IsHolderBallOn` in the radius bound `L`. -/
theorem IsHolderBallOn.mono_bound {α L L' : ℝ} {U : Set E} {g : E → F}
    (hg : IsHolderBallOn α L U g) (hL : L ≤ L') :
    IsHolderBallOn α L' U g :=
  ⟨hg.1, hg.2.trans hL⟩

/-- Congruence of `derivSupOn` for functions agreeing on `U`. -/
theorem derivSupOn_congr {j : ℕ} {U : Set E} {f g : E → F} (hfg : EqOn f g U) :
    derivSupOn j U f = derivSupOn j U g := by
  simp only [derivSupOn_def]
  congr 2
  ext r
  constructor <;> rintro ⟨u, hu, rfl⟩ <;> exact ⟨u, hu, by rw [iteratedFDerivWithin_congr hfg hu j]⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Congruence of `seminormOn` for functions agreeing on `U`. -/
theorem seminormOn_congr {γ : ℝ} {U : Set E} {f g : E → F} (hfg : EqOn f g U) :
    seminormOn γ U f = seminormOn γ U g := by
  simp only [seminormOn_def]
  congr 2
  ext r
  constructor <;> rintro ⟨u, hu, v, hv, huv, rfl⟩ <;>
    exact ⟨u, hu, v, hv, huv, by rw [hfg hu, hfg hv]⟩

/-- Congruence of `IsCsGammaOn` for functions agreeing on `U`. -/
theorem IsCsGammaOn.congr {s : ℕ} {γ : ℝ} {U : Set E} {f g : E → F}
    (hf : IsCsGammaOn s γ U f) (hfg : EqOn g f U) :
    IsCsGammaOn s γ U g := by
  refine ⟨hf.1.congr hfg, fun j hj ↦ ?_, ?_⟩
  · have hEq : {r : ℝ | ∃ u ∈ U, r = ‖iteratedFDerivWithin ℝ j g U u‖} =
        {r : ℝ | ∃ u ∈ U, r = ‖iteratedFDerivWithin ℝ j f U u‖} := by
      ext r
      constructor <;> rintro ⟨u, hu, rfl⟩ <;>
        exact ⟨u, hu, by rw [iteratedFDerivWithin_congr hfg hu j]⟩
    rw [hEq]
    exact hf.2.1 j hj
  · have hEq : {r : ℝ | ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧
        r = ‖iteratedFDerivWithin ℝ s g U u - iteratedFDerivWithin ℝ s g U v‖ / ‖u - v‖ ^ γ} =
        {r : ℝ | ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧
          r = ‖iteratedFDerivWithin ℝ s f U u - iteratedFDerivWithin ℝ s f U v‖ /
            ‖u - v‖ ^ γ} := by
      ext r
      constructor <;> rintro ⟨u, hu, v, hv, huv, rfl⟩ <;>
        exact ⟨u, hu, v, hv, huv, by
          rw [iteratedFDerivWithin_congr hfg hu s, iteratedFDerivWithin_congr hfg hv s]⟩
    rw [hEq]
    exact hf.2.2

/-- Congruence of `csGammaNormOn` for functions agreeing on `U`. -/
theorem csGammaNormOn_congr {s : ℕ} {γ : ℝ} {U : Set E} {f g : E → F} (hfg : EqOn f g U) :
    csGammaNormOn s γ U f = csGammaNormOn s γ U g := by
  rw [csGammaNormOn_def, csGammaNormOn_def]
  congr 1
  · refine Finset.sup'_congr _ rfl fun j _ ↦ derivSupOn_congr hfg
  · exact seminormOn_congr fun u hu ↦ iteratedFDerivWithin_congr hfg hu s

/-- Congruence of `IsHolderOn` for functions agreeing on `U`. -/
theorem IsHolderOn.congr {α : ℝ} {U : Set E} {f g : E → F}
    (hf : IsHolderOn α U f) (hfg : EqOn g f U) :
    IsHolderOn α U g :=
  IsCsGammaOn.congr hf hfg

/-- Congruence of `holderNormOn` for functions agreeing on `U`. -/
theorem holderNormOn_congr {α : ℝ} {U : Set E} {f g : E → F} (hfg : EqOn f g U) :
    holderNormOn α U f = holderNormOn α U g :=
  csGammaNormOn_congr hfg

/-- Congruence of `IsHolderBallOn` for functions agreeing on `U`. -/
theorem IsHolderBallOn.congr {α L : ℝ} {U : Set E} {f g : E → F}
    (hf : IsHolderBallOn α L U f) (hfg : EqOn g f U) :
    IsHolderBallOn α L U g :=
  ⟨hf.1.congr hfg, by rw [holderNormOn_congr hfg]; exact hf.2⟩

/-- Restriction of `IsCsGammaOn` to an open subset `V ⊆ U`. -/
theorem IsCsGammaOn.mono_set {s : ℕ} {γ : ℝ} {U V : Set E} {g : E → F}
    (hg : IsCsGammaOn s γ U g) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsCsGammaOn s γ V g := by
  refine ⟨hg.1.mono hVU, fun j hj ↦ ?_, ?_⟩
  · refine (hg.2.1 j hj).mono ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, hVU hu, iteratedFDerivWithin_eq_of_isOpen_subset hV hVU j g hu ▸ rfl⟩
  · refine hg.2.2.mono ?_
    rintro _ ⟨u, hu, v, hv, huv, rfl⟩
    refine ⟨u, hVU hu, v, hVU hv, huv, ?_⟩
    rw [iteratedFDerivWithin_eq_of_isOpen_subset hV hVU s g hu,
      iteratedFDerivWithin_eq_of_isOpen_subset hV hVU s g hv]

/-- Monotonicity of `csGammaNormOn` under restriction to an open subset `V ⊆ U`. -/
theorem csGammaNormOn_mono_set {s : ℕ} {γ : ℝ} {U V : Set E} {g : E → F}
    (hg : IsCsGammaOn s γ U g) (hV : IsOpen V) (hVU : V ⊆ U) :
    csGammaNormOn s γ V g ≤ csGammaNormOn s γ U g := by
  rw [csGammaNormOn_def, csGammaNormOn_def]
  have hsup : (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ derivSupOn j V g) ≤
      (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ derivSupOn j U g) := by
    refine Finset.sup'_le _ _ fun j hj ↦ ?_
    have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hd : derivSupOn j V g ≤ derivSupOn j U g := by
      refine derivSupOn_le (derivSupOn_nonneg j U g) fun u hu ↦ ?_
      rw [iteratedFDerivWithin_eq_of_isOpen_subset hV hVU j g hu]
      exact norm_iteratedFDerivWithin_le_derivSupOn (hg.2.1 j hjs) (hVU hu)
    exact hd.trans (Finset.le_sup' (f := fun k ↦ derivSupOn k U g) hj)
  have hsem : seminormOn γ V (iteratedFDerivWithin ℝ s g V) ≤
      seminormOn γ U (iteratedFDerivWithin ℝ s g U) := by
    refine seminormOn_le (seminormOn_nonneg γ U _) fun u hu v hv huv ↦ ?_
    rw [iteratedFDerivWithin_eq_of_isOpen_subset hV hVU s g hu,
      iteratedFDerivWithin_eq_of_isOpen_subset hV hVU s g hv]
    rw [seminormOn_def]
    exact le_csSup (hg.2.2.insert 0) (mem_insert_of_mem 0 ⟨u, hVU hu, v, hVU hv, huv, rfl⟩)
  exact add_le_add hsup hsem

/-- Restriction of `IsHolderOn` to an open subset `V ⊆ U`. -/
theorem IsHolderOn.mono_set {α : ℝ} {U V : Set E} {g : E → F}
    (hg : IsHolderOn α U g) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsHolderOn α V g :=
  IsCsGammaOn.mono_set hg hV hVU

/-- Monotonicity of `holderNormOn` under restriction to an open subset `V ⊆ U`. -/
theorem holderNormOn_mono_set {α : ℝ} {U V : Set E} {g : E → F}
    (hg : IsHolderOn α U g) (hV : IsOpen V) (hVU : V ⊆ U) :
    holderNormOn α V g ≤ holderNormOn α U g :=
  csGammaNormOn_mono_set hg hV hVU

/-- Restriction of `IsHolderBallOn` to an open subset `V ⊆ U`. -/
theorem IsHolderBallOn.mono_set {α L : ℝ} {U V : Set E} {g : E → F}
    (hg : IsHolderBallOn α L U g) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsHolderBallOn α L V g :=
  ⟨hg.1.mono_set hV hVU, (holderNormOn_mono_set hg.1 hV hVU).trans hg.2⟩

/-! #### Vector-Space Operations -/

/-- Negation preserves `IsCsGammaOn` on a `UniqueDiffOn` domain. -/
theorem IsCsGammaOn.neg {s : ℕ} {γ : ℝ} {U : Set E} {g : E → F}
    (hU : UniqueDiffOn ℝ U) (hg : IsCsGammaOn s γ U g) :
    IsCsGammaOn s γ U (-g) := by
  refine ⟨hg.1.neg, fun j hj ↦ ?_, ?_⟩
  · have hEq : {r : ℝ | ∃ u ∈ U, r = ‖iteratedFDerivWithin ℝ j (-g) U u‖} =
        {r : ℝ | ∃ u ∈ U, r = ‖iteratedFDerivWithin ℝ j g U u‖} := by
      ext r
      constructor <;> rintro ⟨u, hu, rfl⟩ <;>
        exact ⟨u, hu, by rw [iteratedFDerivWithin_neg_apply hU hu, norm_neg]⟩
    rw [hEq]
    exact hg.2.1 j hj
  · have hEq : {r : ℝ | ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧
        r = ‖iteratedFDerivWithin ℝ s (-g) U u - iteratedFDerivWithin ℝ s (-g) U v‖ /
          ‖u - v‖ ^ γ} =
        {r : ℝ | ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧
          r = ‖iteratedFDerivWithin ℝ s g U u - iteratedFDerivWithin ℝ s g U v‖ /
            ‖u - v‖ ^ γ} := by
      ext r
      constructor <;> rintro ⟨u, hu, v, hv, huv, rfl⟩ <;>
        exact ⟨u, hu, v, hv, huv, by
          rw [iteratedFDerivWithin_neg_apply hU hu, iteratedFDerivWithin_neg_apply hU hv,
            neg_sub_neg, norm_sub_rev]⟩
    rw [hEq]
    exact hg.2.2

/-- Negation preserves `csGammaNormOn` on a `UniqueDiffOn` domain. -/
theorem csGammaNormOn_neg {s : ℕ} {γ : ℝ} {U : Set E} (hU : UniqueDiffOn ℝ U) (g : E → F) :
    csGammaNormOn s γ U (-g) = csGammaNormOn s γ U g := by
  rw [csGammaNormOn_def, csGammaNormOn_def]
  congr 1
  · refine Finset.sup'_congr _ rfl fun j _ ↦ ?_
    simp only [derivSupOn_def]
    congr 2
    ext r
    constructor <;> rintro ⟨u, hu, rfl⟩ <;>
      exact ⟨u, hu, by rw [iteratedFDerivWithin_neg_apply hU hu, norm_neg]⟩
  · simp only [seminormOn_def]
    congr 2
    ext r
    constructor <;> rintro ⟨u, hu, v, hv, huv, rfl⟩ <;>
      exact ⟨u, hu, v, hv, huv, by
        rw [iteratedFDerivWithin_neg_apply hU hu, iteratedFDerivWithin_neg_apply hU hv,
          neg_sub_neg, norm_sub_rev]⟩

/-- Negation preserves `IsHolderOn` on a `UniqueDiffOn` domain. -/
theorem IsHolderOn.neg {α : ℝ} {U : Set E} {g : E → F}
    (hU : UniqueDiffOn ℝ U) (hg : IsHolderOn α U g) :
    IsHolderOn α U (-g) :=
  IsCsGammaOn.neg hU hg

/-- Negation preserves `holderNormOn` on a `UniqueDiffOn` domain. -/
theorem holderNormOn_neg {α : ℝ} {U : Set E} (hU : UniqueDiffOn ℝ U) (g : E → F) :
    holderNormOn α U (-g) = holderNormOn α U g :=
  csGammaNormOn_neg hU g

/-- Negation preserves `IsHolderBallOn` on a `UniqueDiffOn` domain. -/
theorem IsHolderBallOn.neg {α L : ℝ} {U : Set E} {g : E → F}
    (hU : UniqueDiffOn ℝ U) (hg : IsHolderBallOn α L U g) :
    IsHolderBallOn α L U (-g) :=
  ⟨hg.1.neg hU, by rw [holderNormOn_neg hU]; exact hg.2⟩

/-- Scalar multiplication preserves `IsCsGammaOn` on a `UniqueDiffOn` domain. -/
theorem IsCsGammaOn.smul {s : ℕ} {γ : ℝ} {U : Set E} {g : E → F}
    (hU : UniqueDiffOn ℝ U) (c : ℝ) (hg : IsCsGammaOn s γ U g) :
    IsCsGammaOn s γ U (c • g) := by
  refine ⟨hg.1.const_smul c, fun j hj ↦ ?_, ?_⟩
  · have hEq : {r : ℝ | ∃ u ∈ U, r = ‖iteratedFDerivWithin ℝ j (c • g) U u‖} =
        (fun r ↦ |c| * r) '' {r : ℝ | ∃ u ∈ U, r = ‖iteratedFDerivWithin ℝ j g U u‖} := by
      ext r
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨‖iteratedFDerivWithin ℝ j g U u‖, ⟨u, hu, rfl⟩, ?_⟩
        rw [iteratedFDerivWithin_const_smul_apply ((hg.1 u hu).of_le (by exact_mod_cast hj)) hU hu,
          norm_smul, Real.norm_eq_abs]
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨u, hu, ?_⟩
        rw [iteratedFDerivWithin_const_smul_apply ((hg.1 u hu).of_le (by exact_mod_cast hj)) hU hu,
          norm_smul, Real.norm_eq_abs]
    rw [hEq]
    exact bddAbove_of_image_mul (abs_nonneg c) (hg.2.1 j hj)
  · have hEq : {r : ℝ | ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧
        r = ‖iteratedFDerivWithin ℝ s (c • g) U u - iteratedFDerivWithin ℝ s (c • g) U v‖ /
          ‖u - v‖ ^ γ} =
        (fun r ↦ |c| * r) '' {r : ℝ | ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧
          r = ‖iteratedFDerivWithin ℝ s g U u - iteratedFDerivWithin ℝ s g U v‖ /
            ‖u - v‖ ^ γ} := by
      ext r
      constructor
      · rintro ⟨u, hu, v, hv, huv, rfl⟩
        refine ⟨‖iteratedFDerivWithin ℝ s g U u - iteratedFDerivWithin ℝ s g U v‖ / ‖u - v‖ ^ γ,
          ⟨u, hu, v, hv, huv, rfl⟩, ?_⟩
        rw [iteratedFDerivWithin_const_smul_apply (hg.1 u hu) hU hu,
          iteratedFDerivWithin_const_smul_apply (hg.1 v hv) hU hv,
          ← smul_sub, norm_smul, Real.norm_eq_abs, mul_div_assoc]
      · rintro ⟨_, ⟨u, hu, v, hv, huv, rfl⟩, rfl⟩
        refine ⟨u, hu, v, hv, huv, ?_⟩
        rw [iteratedFDerivWithin_const_smul_apply (hg.1 u hu) hU hu,
          iteratedFDerivWithin_const_smul_apply (hg.1 v hv) hU hv,
          ← smul_sub, norm_smul, Real.norm_eq_abs, mul_div_assoc]
    rw [hEq]
    exact bddAbove_of_image_mul (abs_nonneg c) hg.2.2

/-- Homogeneity of `csGammaNormOn` under scalar multiplication on a `UniqueDiffOn` domain. -/
theorem csGammaNormOn_smul {s : ℕ} {γ : ℝ} {U : Set E} {g : E → F}
    (hU : UniqueDiffOn ℝ U) (c : ℝ) (hg : IsCsGammaOn s γ U g) :
    csGammaNormOn s γ U (c • g) = |c| * csGammaNormOn s γ U g := by
  have hderiv : ∀ j ≤ s, derivSupOn j U (c • g) = |c| * derivSupOn j U g := by
    intro j hj
    rw [derivSupOn_def, derivSupOn_def]
    have hEq : {r : ℝ | ∃ u ∈ U, r = ‖iteratedFDerivWithin ℝ j (c • g) U u‖} =
        (fun r ↦ |c| * r) '' {r : ℝ | ∃ u ∈ U, r = ‖iteratedFDerivWithin ℝ j g U u‖} := by
      ext r
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨‖iteratedFDerivWithin ℝ j g U u‖, ⟨u, hu, rfl⟩, ?_⟩
        rw [iteratedFDerivWithin_const_smul_apply ((hg.1 u hu).of_le (by exact_mod_cast hj)) hU hu,
          norm_smul, Real.norm_eq_abs]
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨u, hu, ?_⟩
        rw [iteratedFDerivWithin_const_smul_apply ((hg.1 u hu).of_le (by exact_mod_cast hj)) hU hu,
          norm_smul, Real.norm_eq_abs]
    rw [hEq]
    exact sSup_insert_zero_mul (abs_nonneg c) (hg.2.1 j hj)
      (by rintro _ ⟨u, _, rfl⟩; exact norm_nonneg _)
  have hsem : seminormOn γ U (iteratedFDerivWithin ℝ s (c • g) U) =
      |c| * seminormOn γ U (iteratedFDerivWithin ℝ s g U) := by
    rw [seminormOn_def, seminormOn_def]
    have hEq : {r : ℝ | ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧
        r = ‖iteratedFDerivWithin ℝ s (c • g) U u - iteratedFDerivWithin ℝ s (c • g) U v‖ /
          ‖u - v‖ ^ γ} =
        (fun r ↦ |c| * r) '' {r : ℝ | ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧
          r = ‖iteratedFDerivWithin ℝ s g U u - iteratedFDerivWithin ℝ s g U v‖ /
            ‖u - v‖ ^ γ} := by
      ext r
      constructor
      · rintro ⟨u, hu, v, hv, huv, rfl⟩
        refine ⟨‖iteratedFDerivWithin ℝ s g U u - iteratedFDerivWithin ℝ s g U v‖ / ‖u - v‖ ^ γ,
          ⟨u, hu, v, hv, huv, rfl⟩, ?_⟩
        rw [iteratedFDerivWithin_const_smul_apply (hg.1 u hu) hU hu,
          iteratedFDerivWithin_const_smul_apply (hg.1 v hv) hU hv,
          ← smul_sub, norm_smul, Real.norm_eq_abs, mul_div_assoc]
      · rintro ⟨_, ⟨u, hu, v, hv, huv, rfl⟩, rfl⟩
        refine ⟨u, hu, v, hv, huv, ?_⟩
        rw [iteratedFDerivWithin_const_smul_apply (hg.1 u hu) hU hu,
          iteratedFDerivWithin_const_smul_apply (hg.1 v hv) hU hv,
          ← smul_sub, norm_smul, Real.norm_eq_abs, mul_div_assoc]
    rw [hEq]
    exact sSup_insert_zero_mul (abs_nonneg c) hg.2.2
      (by
        rintro _ ⟨u, _, v, _, _, rfl⟩
        exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
  have hsup : (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one
      (fun j ↦ derivSupOn j U (c • g)) =
      |c| * (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one
        (fun j ↦ derivSupOn j U g) := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun j hj ↦ ?_
      rw [hderiv j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun k ↦ derivSupOn k U g) hj)
        (abs_nonneg c)
    · rcases eq_or_lt_of_le (abs_nonneg c) with hc0 | hcpos
      · rw [← hc0, zero_mul]
        exact (derivSupOn_nonneg 0 U (c • g)).trans
          (Finset.le_sup' (f := fun k ↦ derivSupOn k U (c • g))
            (Finset.mem_range.mpr (Nat.zero_lt_succ s)))
      · rw [← le_div_iff₀' hcpos]
        refine Finset.sup'_le _ _ fun j hj ↦ ?_
        rw [le_div_iff₀' hcpos, ← hderiv j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
        exact Finset.le_sup' (f := fun k ↦ derivSupOn k U (c • g)) hj
  rw [csGammaNormOn_def, csGammaNormOn_def, hsup, hsem, mul_add]

/-- Scalar multiplication preserves `IsHolderOn` on a `UniqueDiffOn` domain. -/
theorem IsHolderOn.smul {α : ℝ} {U : Set E} {g : E → F}
    (hU : UniqueDiffOn ℝ U) (c : ℝ) (hg : IsHolderOn α U g) :
    IsHolderOn α U (c • g) :=
  IsCsGammaOn.smul hU c hg

/-- Homogeneity of `holderNormOn` under scalar multiplication on a `UniqueDiffOn` domain. -/
theorem holderNormOn_smul {α : ℝ} {U : Set E} {g : E → F}
    (hU : UniqueDiffOn ℝ U) (c : ℝ) (hg : IsHolderOn α U g) :
    holderNormOn α U (c • g) = |c| * holderNormOn α U g :=
  csGammaNormOn_smul hU c hg

/-- Scaling a function in the `C^α(U)` Hölder ball of radius `L` by `c` lands in the ball of
radius `|c| * L`. -/
theorem IsHolderBallOn.smul {α L : ℝ} {U : Set E} {g : E → F}
    (hU : UniqueDiffOn ℝ U) (c : ℝ) (hg : IsHolderBallOn α L U g) :
    IsHolderBallOn α (|c| * L) U (c • g) :=
  ⟨hg.1.smul hU c, by
    rw [holderNormOn_smul hU c hg.1]
    exact mul_le_mul_of_nonneg_left hg.2 (abs_nonneg c)⟩

/-- Addition preserves `IsCsGammaOn` on a `UniqueDiffOn` domain. -/
theorem IsCsGammaOn.add {s : ℕ} {γ : ℝ} {U : Set E} {f g : E → F}
    (hU : UniqueDiffOn ℝ U) (hf : IsCsGammaOn s γ U f) (hg : IsCsGammaOn s γ U g) :
    IsCsGammaOn s γ U (f + g) := by
  refine ⟨hf.1.add hg.1, fun j hj ↦ ?_, ?_⟩
  · refine bddAbove_of_le_const (M := derivSupOn j U f + derivSupOn j U g) ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [iteratedFDerivWithin_add_apply ((hf.1 u hu).of_le (by exact_mod_cast hj))
      ((hg.1 u hu).of_le (by exact_mod_cast hj)) hU hu]
    exact (norm_add_le _ _).trans (add_le_add
      (norm_iteratedFDerivWithin_le_derivSupOn (hf.2.1 j hj) hu)
      (norm_iteratedFDerivWithin_le_derivSupOn (hg.2.1 j hj) hu))
  · refine bddAbove_of_le_const
      (M := seminormOn γ U (iteratedFDerivWithin ℝ s f U) +
        seminormOn γ U (iteratedFDerivWithin ℝ s g U)) ?_
    rintro _ ⟨u, hu, v, hv, huv, rfl⟩
    have hpos : 0 < ‖u - v‖ ^ γ :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv)) γ
    rw [iteratedFDerivWithin_add_apply (hf.1 u hu) (hg.1 u hu) hU hu,
      iteratedFDerivWithin_add_apply (hf.1 v hv) (hg.1 v hv) hU hv]
    have hsub : (iteratedFDerivWithin ℝ s f U u + iteratedFDerivWithin ℝ s g U u) -
        (iteratedFDerivWithin ℝ s f U v + iteratedFDerivWithin ℝ s g U v) =
        (iteratedFDerivWithin ℝ s f U u - iteratedFDerivWithin ℝ s f U v) +
          (iteratedFDerivWithin ℝ s g U u - iteratedFDerivWithin ℝ s g U v) := by abel
    rw [hsub]
    calc
      ‖(iteratedFDerivWithin ℝ s f U u - iteratedFDerivWithin ℝ s f U v) +
          (iteratedFDerivWithin ℝ s g U u - iteratedFDerivWithin ℝ s g U v)‖ / ‖u - v‖ ^ γ
        ≤ (‖iteratedFDerivWithin ℝ s f U u - iteratedFDerivWithin ℝ s f U v‖ +
            ‖iteratedFDerivWithin ℝ s g U u - iteratedFDerivWithin ℝ s g U v‖) / ‖u - v‖ ^ γ :=
          div_le_div_of_nonneg_right (norm_add_le _ _) hpos.le
      _ = ‖iteratedFDerivWithin ℝ s f U u - iteratedFDerivWithin ℝ s f U v‖ / ‖u - v‖ ^ γ +
            ‖iteratedFDerivWithin ℝ s g U u - iteratedFDerivWithin ℝ s g U v‖ / ‖u - v‖ ^ γ :=
          add_div _ _ _
      _ ≤ seminormOn γ U (iteratedFDerivWithin ℝ s f U) +
            seminormOn γ U (iteratedFDerivWithin ℝ s g U) := by
          refine add_le_add ?_ ?_
          · rw [seminormOn_def]
            exact le_csSup (hf.2.2.insert 0) (mem_insert_of_mem 0 ⟨u, hu, v, hv, huv, rfl⟩)
          · rw [seminormOn_def]
            exact le_csSup (hg.2.2.insert 0) (mem_insert_of_mem 0 ⟨u, hu, v, hv, huv, rfl⟩)

/-- Subadditivity of `csGammaNormOn` on a `UniqueDiffOn` domain. -/
theorem csGammaNormOn_add_le {s : ℕ} {γ : ℝ} {U : Set E} {f g : E → F}
    (hU : UniqueDiffOn ℝ U) (hf : IsCsGammaOn s γ U f) (hg : IsCsGammaOn s γ U g) :
    csGammaNormOn s γ U (f + g) ≤ csGammaNormOn s γ U f + csGammaNormOn s γ U g := by
  have hsup : (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one
      (fun j ↦ derivSupOn j U (f + g)) ≤
      (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ derivSupOn j U f) +
        (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ derivSupOn j U g) := by
    refine Finset.sup'_le _ _ fun j hj ↦ ?_
    have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hd : derivSupOn j U (f + g) ≤ derivSupOn j U f + derivSupOn j U g := by
      refine derivSupOn_le (add_nonneg (derivSupOn_nonneg j U f) (derivSupOn_nonneg j U g))
        fun u hu ↦ ?_
      rw [iteratedFDerivWithin_add_apply ((hf.1 u hu).of_le (by exact_mod_cast hjs))
        ((hg.1 u hu).of_le (by exact_mod_cast hjs)) hU hu]
      exact (norm_add_le _ _).trans (add_le_add
        (norm_iteratedFDerivWithin_le_derivSupOn (hf.2.1 j hjs) hu)
        (norm_iteratedFDerivWithin_le_derivSupOn (hg.2.1 j hjs) hu))
    exact hd.trans (add_le_add
      (Finset.le_sup' (f := fun k ↦ derivSupOn k U f) hj)
      (Finset.le_sup' (f := fun k ↦ derivSupOn k U g) hj))
  have hsem : seminormOn γ U (iteratedFDerivWithin ℝ s (f + g) U) ≤
      seminormOn γ U (iteratedFDerivWithin ℝ s f U) +
        seminormOn γ U (iteratedFDerivWithin ℝ s g U) := by
    refine seminormOn_le (add_nonneg (seminormOn_nonneg _ _ _) (seminormOn_nonneg _ _ _))
      fun u hu v hv huv ↦ ?_
    have hpos : 0 < ‖u - v‖ ^ γ :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv)) γ
    rw [iteratedFDerivWithin_add_apply (hf.1 u hu) (hg.1 u hu) hU hu,
      iteratedFDerivWithin_add_apply (hf.1 v hv) (hg.1 v hv) hU hv]
    have hsub : (iteratedFDerivWithin ℝ s f U u + iteratedFDerivWithin ℝ s g U u) -
        (iteratedFDerivWithin ℝ s f U v + iteratedFDerivWithin ℝ s g U v) =
        (iteratedFDerivWithin ℝ s f U u - iteratedFDerivWithin ℝ s f U v) +
          (iteratedFDerivWithin ℝ s g U u - iteratedFDerivWithin ℝ s g U v) := by abel
    rw [hsub]
    calc
      ‖(iteratedFDerivWithin ℝ s f U u - iteratedFDerivWithin ℝ s f U v) +
          (iteratedFDerivWithin ℝ s g U u - iteratedFDerivWithin ℝ s g U v)‖ / ‖u - v‖ ^ γ
        ≤ (‖iteratedFDerivWithin ℝ s f U u - iteratedFDerivWithin ℝ s f U v‖ +
            ‖iteratedFDerivWithin ℝ s g U u - iteratedFDerivWithin ℝ s g U v‖) / ‖u - v‖ ^ γ :=
          div_le_div_of_nonneg_right (norm_add_le _ _) hpos.le
      _ = ‖iteratedFDerivWithin ℝ s f U u - iteratedFDerivWithin ℝ s f U v‖ / ‖u - v‖ ^ γ +
            ‖iteratedFDerivWithin ℝ s g U u - iteratedFDerivWithin ℝ s g U v‖ / ‖u - v‖ ^ γ :=
          add_div _ _ _
      _ ≤ seminormOn γ U (iteratedFDerivWithin ℝ s f U) +
            seminormOn γ U (iteratedFDerivWithin ℝ s g U) := by
          refine add_le_add ?_ ?_
          · rw [seminormOn_def]
            exact le_csSup (hf.2.2.insert 0) (mem_insert_of_mem 0 ⟨u, hu, v, hv, huv, rfl⟩)
          · rw [seminormOn_def]
            exact le_csSup (hg.2.2.insert 0) (mem_insert_of_mem 0 ⟨u, hu, v, hv, huv, rfl⟩)
  rw [csGammaNormOn_def, csGammaNormOn_def, csGammaNormOn_def]
  linarith

/-- Addition preserves `IsHolderOn` on a `UniqueDiffOn` domain. -/
theorem IsHolderOn.add {α : ℝ} {U : Set E} {f g : E → F}
    (hU : UniqueDiffOn ℝ U) (hf : IsHolderOn α U f) (hg : IsHolderOn α U g) :
    IsHolderOn α U (f + g) :=
  IsCsGammaOn.add hU hf hg

/-- Subadditivity of `holderNormOn` on a `UniqueDiffOn` domain. -/
theorem holderNormOn_add_le {α : ℝ} {U : Set E} {f g : E → F}
    (hU : UniqueDiffOn ℝ U) (hf : IsHolderOn α U f) (hg : IsHolderOn α U g) :
    holderNormOn α U (f + g) ≤ holderNormOn α U f + holderNormOn α U g :=
  csGammaNormOn_add_le hU hf hg

/-- Adding two functions in `C^α(U)` Hölder balls of radii `L₁` and `L₂` lands in the ball of
radius `L₁ + L₂`. -/
theorem IsHolderBallOn.add {α L₁ L₂ : ℝ} {U : Set E} {f g : E → F}
    (hU : UniqueDiffOn ℝ U) (hf : IsHolderBallOn α L₁ U f) (hg : IsHolderBallOn α L₂ U g) :
    IsHolderBallOn α (L₁ + L₂) U (f + g) :=
  ⟨hf.1.add hU hg.1, (holderNormOn_add_le hU hf.1 hg.1).trans (add_le_add hf.2 hg.2)⟩

/-- Subtracting two functions in `C^α(U)` Hölder balls of radii `L₁` and `L₂` lands in the ball
of radius `L₁ + L₂`. -/
theorem IsHolderBallOn.sub {α L₁ L₂ : ℝ} {U : Set E} {f g : E → F}
    (hU : UniqueDiffOn ℝ U) (hf : IsHolderBallOn α L₁ U f) (hg : IsHolderBallOn α L₂ U g) :
    IsHolderBallOn α (L₁ + L₂) U (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hU (hg.neg hU)

/-! #### Invariance under Linear Isometry Equivalences -/

section LinearIsometryEquiv

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

private lemma norm_iteratedFDerivWithin_comp_linearIsometryEquiv_sub
    (e : E' ≃ₗᵢ[ℝ] E) {U : Set E} (hU : UniqueDiffOn ℝ U) (g : E → F) (s : ℕ)
    {u v : E'} (hu : e u ∈ U) (hv : e v ∈ U) :
    ‖iteratedFDerivWithin ℝ s (g ∘ e) (e ⁻¹' U) u -
        iteratedFDerivWithin ℝ s (g ∘ e) (e ⁻¹' U) v‖ =
      ‖iteratedFDerivWithin ℝ s g U (e u) - iteratedFDerivWithin ℝ s g U (e v)‖ := by
  have hcoe : (e : E' → E) = (e.toContinuousLinearEquiv : E' → E) := rfl
  have h1 : iteratedFDerivWithin ℝ s (g ∘ e) (e ⁻¹' U) u =
      (iteratedFDerivWithin ℝ s g U (e u)).compContinuousLinearMap
        (fun _ ↦ (e.toContinuousLinearEquiv : E' →L[ℝ] E)) := by
    rw [hcoe]
    exact e.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right g hU hu s
  have h2 : iteratedFDerivWithin ℝ s (g ∘ e) (e ⁻¹' U) v =
      (iteratedFDerivWithin ℝ s g U (e v)).compContinuousLinearMap
        (fun _ ↦ (e.toContinuousLinearEquiv : E' →L[ℝ] E)) := by
    rw [hcoe]
    exact e.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right g hU hv s
  rw [h1, h2]
  have hsub :
      (iteratedFDerivWithin ℝ s g U (e u)).compContinuousLinearMap
          (fun _ ↦ (e.toContinuousLinearEquiv : E' →L[ℝ] E)) -
        (iteratedFDerivWithin ℝ s g U (e v)).compContinuousLinearMap
          (fun _ ↦ (e.toContinuousLinearEquiv : E' →L[ℝ] E)) =
        (iteratedFDerivWithin ℝ s g U (e u) -
          iteratedFDerivWithin ℝ s g U (e v)).compContinuousLinearMap
            (fun _ ↦ (e.toContinuousLinearEquiv : E' →L[ℝ] E)) := by
    ext m
    simp [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [hsub]
  exact ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv _ _

private lemma deriv_set_comp_linearIsometryEquiv
    (e : E' ≃ₗᵢ[ℝ] E) {U : Set E} (hU : UniqueDiffOn ℝ U) (g : E → F) (j : ℕ) :
    {r : ℝ | ∃ u ∈ e ⁻¹' U, r = ‖iteratedFDerivWithin ℝ j (g ∘ e) (e ⁻¹' U) u‖} =
      {r : ℝ | ∃ u ∈ U, r = ‖iteratedFDerivWithin ℝ j g U u‖} := by
  ext r
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨e u, hu, e.norm_iteratedFDerivWithin_comp_right g hU hu j⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨e.symm x, by simpa using hx, ?_⟩
    rw [e.norm_iteratedFDerivWithin_comp_right g hU (by simpa using hx) j, e.apply_symm_apply]

private lemma seminorm_set_comp_linearIsometryEquiv
    (e : E' ≃ₗᵢ[ℝ] E) {U : Set E} (hU : UniqueDiffOn ℝ U) (g : E → F) (s : ℕ) (γ : ℝ) :
    {r : ℝ | ∃ u ∈ e ⁻¹' U, ∃ v ∈ e ⁻¹' U, u ≠ v ∧
        r = ‖iteratedFDerivWithin ℝ s (g ∘ e) (e ⁻¹' U) u -
          iteratedFDerivWithin ℝ s (g ∘ e) (e ⁻¹' U) v‖ / ‖u - v‖ ^ γ} =
      {r : ℝ | ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧
        r = ‖iteratedFDerivWithin ℝ s g U u - iteratedFDerivWithin ℝ s g U v‖ / ‖u - v‖ ^ γ} := by
  ext r
  constructor
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    refine ⟨e u, hu, e v, hv, fun h ↦ huv (e.injective h), ?_⟩
    rw [norm_iteratedFDerivWithin_comp_linearIsometryEquiv_sub e hU g s hu hv,
      ← map_sub, e.norm_map]
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    refine ⟨e.symm x, by simpa using hx, e.symm y, by simpa using hy,
      fun h ↦ hxy (e.symm.injective h), ?_⟩
    rw [norm_iteratedFDerivWithin_comp_linearIsometryEquiv_sub e hU g s
      (by simpa using hx) (by simpa using hy),
      e.apply_symm_apply, e.apply_symm_apply, ← map_sub, e.symm.norm_map]

/-- Exact invariance of `derivSupOn` under precomposition with a linear isometry equivalence. -/
theorem derivSupOn_comp_linearIsometryEquiv (e : E' ≃ₗᵢ[ℝ] E) {U : Set E}
    (hU : UniqueDiffOn ℝ U) (j : ℕ) (g : E → F) :
    derivSupOn j (e ⁻¹' U) (g ∘ e) = derivSupOn j U g := by
  rw [derivSupOn_def, derivSupOn_def, deriv_set_comp_linearIsometryEquiv e hU g j]

/-- Exact invariance of `IsCsGammaOn` under precomposition with a linear isometry equivalence. -/
theorem isCsGammaOn_comp_linearIsometryEquiv_iff (e : E' ≃ₗᵢ[ℝ] E) {s : ℕ} {γ : ℝ} {U : Set E}
    (hU : UniqueDiffOn ℝ U) {g : E → F} :
    IsCsGammaOn s γ (e ⁻¹' U) (g ∘ e) ↔ IsCsGammaOn s γ U g := by
  simp only [isCsGammaOn_iff]
  have hcd : ContDiffOn ℝ (s : WithTop ℕ∞) (g ∘ e) (e ⁻¹' U) ↔
      ContDiffOn ℝ (s : WithTop ℕ∞) g U := by
    change ContDiffOn ℝ (s : WithTop ℕ∞) (g ∘ e.toContinuousLinearEquiv)
        (e.toContinuousLinearEquiv ⁻¹' U) ↔ ContDiffOn ℝ (s : WithTop ℕ∞) g U
    exact e.toContinuousLinearEquiv.contDiffOn_comp_iff
  rw [hcd]
  simp_rw [deriv_set_comp_linearIsometryEquiv e hU g,
    seminorm_set_comp_linearIsometryEquiv e hU g s γ]

/-- Forward direction of linear-isometry invariance for `IsCsGammaOn`. -/
theorem IsCsGammaOn.comp_linearIsometryEquiv {s : ℕ} {γ : ℝ} {U : Set E} {g : E → F}
    (hg : IsCsGammaOn s γ U g) (e : E' ≃ₗᵢ[ℝ] E) (hU : UniqueDiffOn ℝ U) :
    IsCsGammaOn s γ (e ⁻¹' U) (g ∘ e) :=
  (isCsGammaOn_comp_linearIsometryEquiv_iff e hU).mpr hg

/-- Exact invariance of `csGammaNormOn` under precomposition with a linear isometry equivalence. -/
theorem csGammaNormOn_comp_linearIsometryEquiv (e : E' ≃ₗᵢ[ℝ] E) {s : ℕ} {γ : ℝ} {U : Set E}
    (hU : UniqueDiffOn ℝ U) (g : E → F) :
    csGammaNormOn s γ (e ⁻¹' U) (g ∘ e) = csGammaNormOn s γ U g := by
  rw [csGammaNormOn_def, csGammaNormOn_def]
  congr 1
  · refine Finset.sup'_congr _ rfl fun j _ ↦ derivSupOn_comp_linearIsometryEquiv e hU j g
  · rw [seminormOn_def, seminormOn_def, seminorm_set_comp_linearIsometryEquiv e hU g s γ]

/-- Exact invariance of `IsHolderOn` under precomposition with a linear isometry equivalence. -/
theorem isHolderOn_comp_linearIsometryEquiv_iff (e : E' ≃ₗᵢ[ℝ] E) {α : ℝ} {U : Set E}
    (hU : UniqueDiffOn ℝ U) {g : E → F} :
    IsHolderOn α (e ⁻¹' U) (g ∘ e) ↔ IsHolderOn α U g :=
  isCsGammaOn_comp_linearIsometryEquiv_iff e hU

/-- Forward direction of linear-isometry invariance for `IsHolderOn`. -/
theorem IsHolderOn.comp_linearIsometryEquiv {α : ℝ} {U : Set E} {g : E → F}
    (hg : IsHolderOn α U g) (e : E' ≃ₗᵢ[ℝ] E) (hU : UniqueDiffOn ℝ U) :
    IsHolderOn α (e ⁻¹' U) (g ∘ e) :=
  (isHolderOn_comp_linearIsometryEquiv_iff e hU).mpr hg

/-- Exact invariance of `holderNormOn` under precomposition with a linear isometry equivalence. -/
theorem holderNormOn_comp_linearIsometryEquiv (e : E' ≃ₗᵢ[ℝ] E) {α : ℝ} {U : Set E}
    (hU : UniqueDiffOn ℝ U) (g : E → F) :
    holderNormOn α (e ⁻¹' U) (g ∘ e) = holderNormOn α U g :=
  csGammaNormOn_comp_linearIsometryEquiv e hU g

/-- Exact invariance of `IsHolderBallOn` under precomposition with a linear isometry equivalence. -/
theorem IsHolderBallOn.comp_linearIsometryEquiv {α L : ℝ} {U : Set E} {g : E → F}
    (hg : IsHolderBallOn α L U g) (e : E' ≃ₗᵢ[ℝ] E) (hU : UniqueDiffOn ℝ U) :
    IsHolderBallOn α L (e ⁻¹' U) (g ∘ e) :=
  ⟨hg.1.comp_linearIsometryEquiv e hU, by
    rw [holderNormOn_comp_linearIsometryEquiv e hU]; exact hg.2⟩

end LinearIsometryEquiv

end HolderClass

end
