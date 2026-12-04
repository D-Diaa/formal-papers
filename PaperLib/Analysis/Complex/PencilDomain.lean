/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pencil Domains, Slit Pencil Domains, and Exponentially Weighted Supremum Norms

This module defines symmetric pencil domains and vertically slit pencil domains in $\mathbb{C}$,
together with the exponentially weighted supremum predicate and norm on arbitrary subsets
$S \subseteq \mathbb{C}$ with values in a normed additive commutative group $E$, proved under
standard Lean axioms.

## Main declarations

* `Complex.pencilDomain`: symmetric pencil domain
  $\{z \in \mathbb{C} \mid 0 \le \mathrm{Re}(z) \text{ and } |\mathrm{Im}(z)| \le \min(\beta_0
  \mathrm{Re}(z), \beta_1)\}$.
* `Complex.slitPencilDomain`: pencil domain with a downward vertical slit below
  $y_c \in \mathbb{C}$.
* `Complex.MemExpWeightedSupOn`: boundedness predicate for $\|f(z)\| e^{\sigma \mathrm{Re}(z)}$
  on $S \subseteq \mathbb{C}$.
* `Complex.expWeightedSupNormOn`: exponentially weighted supremum norm
  $\sup_{z \in S} \|f(z)\| e^{\sigma \mathrm{Re}(z)}$ (defaulting to $0$ when $S = \emptyset$).
* `Complex.memExpWeightedSupOn_cexp_neg_pencilDomain`,
  `Complex.expWeightedSupNormOn_cexp_neg_pencilDomain`, and
  `Complex.not_memExpWeightedSupOn_cexp_pencilDomain`: non-degenerate membership and
  non-membership witnesses on `Complex.pencilDomain 1 1`.
-/

public section
noncomputable section

open Set

namespace Complex

/-! ### Pencil domains -/

/-- The symmetric pencil domain in `ℂ` with opening slope `β₀` and half-width cap `β₁`:
`{z : ℂ | 0 ≤ z.re ∧ |z.im| ≤ min (β₀ * z.re) β₁}`. -/
def pencilDomain (β₀ β₁ : ℝ) : Set ℂ :=
  {z : ℂ | 0 ≤ z.re ∧ |z.im| ≤ min (β₀ * z.re) β₁}

/-- Unapplied definitional equality for `Complex.pencilDomain`. -/
theorem pencilDomain_def (β₀ β₁ : ℝ) :
    pencilDomain β₀ β₁ = {z : ℂ | 0 ≤ z.re ∧ |z.im| ≤ min (β₀ * z.re) β₁} := by
  rfl

/-- Membership characterization for `Complex.pencilDomain`. -/
@[simp]
theorem mem_pencilDomain_iff {β₀ β₁ : ℝ} {z : ℂ} :
    z ∈ pencilDomain β₀ β₁ ↔ 0 ≤ z.re ∧ |z.im| ≤ min (β₀ * z.re) β₁ := by
  rfl

/-- Every point of `Complex.pencilDomain β₀ β₁` has nonnegative real part. -/
theorem re_nonneg_of_mem_pencilDomain {β₀ β₁ : ℝ} {z : ℂ} (hz : z ∈ pencilDomain β₀ β₁) :
    0 ≤ z.re :=
  hz.1

/-- Every point `z ∈ Complex.pencilDomain β₀ β₁` satisfies `|z.im| ≤ β₀ * z.re`. -/
theorem abs_im_le_mul_re_of_mem_pencilDomain {β₀ β₁ : ℝ} {z : ℂ}
    (hz : z ∈ pencilDomain β₀ β₁) : |z.im| ≤ β₀ * z.re :=
  le_trans hz.2 (min_le_left _ _)

/-- Every point `z ∈ Complex.pencilDomain β₀ β₁` satisfies `|z.im| ≤ β₁`. -/
theorem abs_im_le_of_mem_pencilDomain {β₀ β₁ : ℝ} {z : ℂ} (hz : z ∈ pencilDomain β₀ β₁) :
    |z.im| ≤ β₁ :=
  le_trans hz.2 (min_le_right _ _)

/-- A nonnegative real number lies in `Complex.pencilDomain β₀ β₁` whenever `0 ≤ β₀` and
`0 ≤ β₁`. -/
theorem ofReal_mem_pencilDomain {β₀ β₁ x : ℝ} (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 ≤ β₁) (hx : 0 ≤ x) :
    (x : ℂ) ∈ pencilDomain β₀ β₁ := by
  simp only [mem_pencilDomain_iff, ofReal_re, ofReal_im, abs_zero, le_min_iff]
  exact ⟨hx, mul_nonneg hβ₀ hx, hβ₁⟩

/-- Zero belongs to `Complex.pencilDomain β₀ β₁` whenever `0 ≤ β₁`. -/
theorem zero_mem_pencilDomain {β₀ β₁ : ℝ} (hβ₁ : 0 ≤ β₁) : (0 : ℂ) ∈ pencilDomain β₀ β₁ := by
  simp only [mem_pencilDomain_iff, zero_re, le_refl, zero_im, abs_zero, mul_zero, le_min_iff,
    true_and]
  exact hβ₁

/-- `Complex.pencilDomain β₀ β₁` is nonempty whenever `0 ≤ β₁`. -/
theorem nonempty_pencilDomain {β₀ β₁ : ℝ} (hβ₁ : 0 ≤ β₁) : (pencilDomain β₀ β₁).Nonempty :=
  ⟨0, zero_mem_pencilDomain hβ₁⟩

/-- Complex conjugation preserves `Complex.pencilDomain β₀ β₁`. -/
theorem conj_mem_pencilDomain {β₀ β₁ : ℝ} {z : ℂ} (hz : z ∈ pencilDomain β₀ β₁) :
    starRingEnd ℂ z ∈ pencilDomain β₀ β₁ := by
  simpa [mem_pencilDomain_iff] using hz

/-- `Complex.pencilDomain β₀ β₁` is a closed subset of `ℂ`. -/
theorem isClosed_pencilDomain (β₀ β₁ : ℝ) : IsClosed (pencilDomain β₀ β₁) := by
  have h1 : IsClosed {z : ℂ | 0 ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
  have h2 : IsClosed {z : ℂ | |z.im| ≤ min (β₀ * z.re) β₁} :=
    isClosed_le (continuous_abs.comp Complex.continuous_im)
      ((continuous_const.mul Complex.continuous_re).min continuous_const)
  rw [pencilDomain_def]
  exact h1.inter h2

/-- `Complex.pencilDomain β₀ β₁` is convex over `ℝ`. -/
theorem convex_pencilDomain (β₀ β₁ : ℝ) :
    Convex ℝ (pencilDomain β₀ β₁) := by
  intro z hz w hw a b ha hb hab
  simp only [mem_pencilDomain_iff, real_smul, add_re, mul_re, ofReal_re, ofReal_im,
    zero_mul, sub_zero, add_im, mul_im, add_zero, le_min_iff] at hz hw ⊢
  refine ⟨add_nonneg (mul_nonneg ha hz.1) (mul_nonneg hb hw.1), ?_, ?_⟩
  · calc
      |a * z.im + b * w.im| ≤ |a * z.im| + |b * w.im| := abs_add_le _ _
      _ = a * |z.im| + b * |w.im| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (β₀ * z.re) + b * (β₀ * w.re) :=
        add_le_add (mul_le_mul_of_nonneg_left hz.2.1 ha)
          (mul_le_mul_of_nonneg_left hw.2.1 hb)
      _ = β₀ * (a * z.re + b * w.re) := by ring
  · calc
      |a * z.im + b * w.im| ≤ |a * z.im| + |b * w.im| := abs_add_le _ _
      _ = a * |z.im| + b * |w.im| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * β₁ + b * β₁ :=
        add_le_add (mul_le_mul_of_nonneg_left hz.2.2 ha)
          (mul_le_mul_of_nonneg_left hw.2.2 hb)
      _ = β₁ := by rw [← add_mul, hab, one_mul]

/-- Monotonicity of `Complex.pencilDomain` in both parameters `β₀` and `β₁`. -/
theorem pencilDomain_mono {β₀ β₀' β₁ β₁' : ℝ} (h₀ : β₀ ≤ β₀') (h₁ : β₁ ≤ β₁') :
    pencilDomain β₀ β₁ ⊆ pencilDomain β₀' β₁' := by
  intro z hz
  refine ⟨hz.1, le_trans hz.2 (min_le_min ?_ h₁)⟩
  exact mul_le_mul_of_nonneg_right h₀ hz.1

/-! ### Slit pencil domains -/

/-- A pencil domain with a downward vertical slit removed below `y_c : ℂ`:
`pencilDomain β₀ β₁ \ {z : ℂ | z.re = y_c.re ∧ z.im ≤ y_c.im}`. -/
def slitPencilDomain (β₀ β₁ : ℝ) (y_c : ℂ) : Set ℂ :=
  pencilDomain β₀ β₁ \ {z : ℂ | z.re = y_c.re ∧ z.im ≤ y_c.im}

/-- Unapplied definitional equality for `Complex.slitPencilDomain`. -/
theorem slitPencilDomain_def (β₀ β₁ : ℝ) (y_c : ℂ) :
    slitPencilDomain β₀ β₁ y_c =
      pencilDomain β₀ β₁ \ {z : ℂ | z.re = y_c.re ∧ z.im ≤ y_c.im} := by
  rfl

/-- Membership characterization for `Complex.slitPencilDomain`. -/
@[simp]
theorem mem_slitPencilDomain_iff {β₀ β₁ : ℝ} {y_c z : ℂ} :
    z ∈ slitPencilDomain β₀ β₁ y_c ↔
      z ∈ pencilDomain β₀ β₁ ∧ ¬(z.re = y_c.re ∧ z.im ≤ y_c.im) := by
  rfl

/-- `Complex.slitPencilDomain β₀ β₁ y_c` is a subset of `Complex.pencilDomain β₀ β₁`. -/
theorem slitPencilDomain_subset_pencilDomain (β₀ β₁ : ℝ) (y_c : ℂ) :
    slitPencilDomain β₀ β₁ y_c ⊆ pencilDomain β₀ β₁ :=
  Set.sdiff_subset

/-- A nonnegative real number lies in `Complex.slitPencilDomain β₀ β₁ y_c` when `y_c.im < 0`,
`0 ≤ β₀`, and `0 ≤ β₁`. -/
theorem ofReal_mem_slitPencilDomain_of_im_neg {β₀ β₁ x : ℝ} {y_c : ℂ}
    (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 ≤ β₁) (hx : 0 ≤ x) (hy : y_c.im < 0) :
    (x : ℂ) ∈ slitPencilDomain β₀ β₁ y_c := by
  refine ⟨ofReal_mem_pencilDomain hβ₀ hβ₁ hx, ?_⟩
  rintro ⟨_, him⟩
  simp only [ofReal_im] at him
  linarith

/-- A nonnegative real number `x` with `x ≠ y_c.re` lies in `Complex.slitPencilDomain β₀ β₁ y_c`
whenever `0 ≤ β₀` and `0 ≤ β₁`. -/
theorem ofReal_mem_slitPencilDomain_of_re_ne {β₀ β₁ x : ℝ} {y_c : ℂ}
    (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 ≤ β₁) (hx : 0 ≤ x) (hre : x ≠ y_c.re) :
    (x : ℂ) ∈ slitPencilDomain β₀ β₁ y_c := by
  refine ⟨ofReal_mem_pencilDomain hβ₀ hβ₁ hx, ?_⟩
  rintro ⟨h, _⟩
  simp only [ofReal_re] at h
  exact hre h

/-- `Complex.slitPencilDomain β₀ β₁ y_c` is nonempty for every `y_c : ℂ` whenever `0 ≤ β₀` and
`0 ≤ β₁`. -/
theorem nonempty_slitPencilDomain {β₀ β₁ : ℝ} (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 ≤ β₁) (y_c : ℂ) :
    (slitPencilDomain β₀ β₁ y_c).Nonempty := by
  refine ⟨((max 0 (y_c.re + 1) : ℝ) : ℂ), ?_⟩
  apply ofReal_mem_slitPencilDomain_of_re_ne hβ₀ hβ₁ (le_max_left 0 (y_c.re + 1))
  intro h
  have hle : y_c.re + 1 ≤ max 0 (y_c.re + 1) := le_max_right 0 (y_c.re + 1)
  linarith

/-- Monotonicity of `Complex.slitPencilDomain` in `β₀` and `β₁`. -/
theorem slitPencilDomain_mono {β₀ β₀' β₁ β₁' : ℝ} (h₀ : β₀ ≤ β₀') (h₁ : β₁ ≤ β₁') (y_c : ℂ) :
    slitPencilDomain β₀ β₁ y_c ⊆ slitPencilDomain β₀' β₁' y_c :=
  Set.sdiff_subset_sdiff_left (pencilDomain_mono h₀ h₁)

/-! ### Exponentially weighted supremum spaces -/

section ExpWeightedSup

/-- Exponentially weighted boundedness predicate for `f : ℂ → E` on `S : Set ℂ` with
weight exponent `σ : ℝ`: there exists `C : ℝ` such that `‖f z‖ * Real.exp (σ * z.re) ≤ C`
for all `z ∈ S`. -/
def MemExpWeightedSupOn {E : Type*} [NormedAddCommGroup E] (S : Set ℂ) (σ : ℝ)
    (f : ℂ → E) : Prop :=
  ∃ C : ℝ, ∀ z ∈ S, ‖f z‖ * Real.exp (σ * z.re) ≤ C

/-- Exponentially weighted supremum norm of `f : ℂ → E` on `S : Set ℂ` with exponent `σ : ℝ`,
defined as `sSup ((fun z : ℂ ↦ ‖f z‖ * Real.exp (σ * z.re)) '' S)` when `S.Nonempty` and `0`
when `S = ∅`. -/
def expWeightedSupNormOn {E : Type*} [NormedAddCommGroup E] (S : Set ℂ) (σ : ℝ)
    (f : ℂ → E) : ℝ :=
  @ite ℝ S.Nonempty (Classical.propDecidable S.Nonempty)
    (sSup ((fun z : ℂ ↦ ‖f z‖ * Real.exp (σ * z.re)) '' S)) 0

variable {E : Type*} [NormedAddCommGroup E]

/-- Definitional equality for `Complex.MemExpWeightedSupOn`. -/
theorem memExpWeightedSupOn_def (S : Set ℂ) (σ : ℝ) (f : ℂ → E) :
    MemExpWeightedSupOn S σ f =
      (∃ C : ℝ, ∀ z ∈ S, ‖f z‖ * Real.exp (σ * z.re) ≤ C) := by
  rfl

/-- Characterization of `Complex.MemExpWeightedSupOn`. -/
@[simp]
theorem memExpWeightedSupOn_iff {S : Set ℂ} {σ : ℝ} {f : ℂ → E} :
    MemExpWeightedSupOn S σ f ↔ ∃ C : ℝ, ∀ z ∈ S, ‖f z‖ * Real.exp (σ * z.re) ≤ C := by
  rfl

/-- Unapplied definitional equality for `Complex.expWeightedSupNormOn`. -/
theorem expWeightedSupNormOn_def (S : Set ℂ) (σ : ℝ) (f : ℂ → E) :
    expWeightedSupNormOn S σ f =
      @ite ℝ S.Nonempty (Classical.propDecidable S.Nonempty)
        (sSup ((fun z : ℂ ↦ ‖f z‖ * Real.exp (σ * z.re)) '' S)) 0 := by
  rfl

/-- Unfolding `Complex.expWeightedSupNormOn` when `S.Nonempty`. -/
@[simp]
theorem expWeightedSupNormOn_apply_of_nonempty {S : Set ℂ} (hS : S.Nonempty) (σ : ℝ)
    (f : ℂ → E) :
    expWeightedSupNormOn S σ f =
      sSup ((fun z : ℂ ↦ ‖f z‖ * Real.exp (σ * z.re)) '' S) := by
  classical
  rw [expWeightedSupNormOn_def]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hS)

/-- Unfolding `Complex.expWeightedSupNormOn` when `S` is not nonempty. -/
@[simp]
theorem expWeightedSupNormOn_eq_zero_of_not_nonempty {S : Set ℂ} (hS : ¬ S.Nonempty) (σ : ℝ)
    (f : ℂ → E) :
    expWeightedSupNormOn S σ f = 0 := by
  classical
  rw [expWeightedSupNormOn_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hS h)

/-- `Complex.expWeightedSupNormOn` vanishes on the empty set. -/
theorem expWeightedSupNormOn_empty (σ : ℝ) (f : ℂ → E) :
    expWeightedSupNormOn (∅ : Set ℂ) σ f = 0 :=
  expWeightedSupNormOn_eq_zero_of_not_nonempty Set.not_nonempty_empty σ f

/-- `Complex.expWeightedSupNormOn` is always nonnegative. -/
theorem expWeightedSupNormOn_nonneg (S : Set ℂ) (σ : ℝ) (f : ℂ → E) :
    0 ≤ expWeightedSupNormOn S σ f := by
  by_cases hS : S.Nonempty
  · rw [expWeightedSupNormOn_apply_of_nonempty hS]
    apply Real.sSup_nonneg
    rintro _ ⟨z, _, rfl⟩
    exact mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  · rw [expWeightedSupNormOn_eq_zero_of_not_nonempty hS]

/-- Membership in `Complex.MemExpWeightedSupOn` implies `BddAbove` for the weighted norm image. -/
theorem bddAbove_expWeight_image_of_mem {S : Set ℂ} {σ : ℝ} {f : ℂ → E}
    (hf : MemExpWeightedSupOn S σ f) :
    BddAbove ((fun z : ℂ ↦ ‖f z‖ * Real.exp (σ * z.re)) '' S) := by
  rcases hf with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hC z hz

/-- Pointwise weighted bound in terms of `Complex.expWeightedSupNormOn`. -/
theorem mul_exp_le_expWeightedSupNormOn {S : Set ℂ} {σ : ℝ} {f : ℂ → E}
    (hf : MemExpWeightedSupOn S σ f) {z : ℂ} (hz : z ∈ S) :
    ‖f z‖ * Real.exp (σ * z.re) ≤ expWeightedSupNormOn S σ f := by
  rw [expWeightedSupNormOn_apply_of_nonempty ⟨z, hz⟩]
  exact le_csSup (bddAbove_expWeight_image_of_mem hf) ⟨z, hz, rfl⟩

/-- Pointwise norm bound `‖f z‖ ≤ expWeightedSupNormOn S σ f * Real.exp (-σ * z.re)`. -/
theorem norm_le_exp_neg_mul_expWeightedSupNormOn {S : Set ℂ} {σ : ℝ} {f : ℂ → E}
    (hf : MemExpWeightedSupOn S σ f) {z : ℂ} (hz : z ∈ S) :
    ‖f z‖ ≤ expWeightedSupNormOn S σ f * Real.exp (-σ * z.re) := by
  have hmul := mul_le_mul_of_nonneg_right (mul_exp_le_expWeightedSupNormOn hf hz)
    (Real.exp_pos (-σ * z.re)).le
  rw [mul_assoc, ← Real.exp_add] at hmul
  have hzero : σ * z.re + -σ * z.re = 0 := by ring
  rw [hzero, Real.exp_zero, mul_one] at hmul
  exact hmul

/-- Upper bound criterion for `Complex.expWeightedSupNormOn`. -/
theorem expWeightedSupNormOn_le {S : Set ℂ} {σ : ℝ} {f : ℂ → E} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ z ∈ S, ‖f z‖ * Real.exp (σ * z.re) ≤ C) :
    expWeightedSupNormOn S σ f ≤ C := by
  by_cases hS : S.Nonempty
  · rw [expWeightedSupNormOn_apply_of_nonempty hS]
    refine csSup_le (hS.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact h z hz
  · rw [expWeightedSupNormOn_eq_zero_of_not_nonempty hS]
    exact hC

/-- Upper bound criterion for `Complex.expWeightedSupNormOn` on a nonempty set `S`. -/
theorem expWeightedSupNormOn_le_of_nonempty {S : Set ℂ} (hS : S.Nonempty) {σ : ℝ}
    {f : ℂ → E} {C : ℝ} (h : ∀ z ∈ S, ‖f z‖ * Real.exp (σ * z.re) ≤ C) :
    expWeightedSupNormOn S σ f ≤ C := by
  rw [expWeightedSupNormOn_apply_of_nonempty hS]
  refine csSup_le (hS.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact h z hz

/-- Every function satisfies `Complex.MemExpWeightedSupOn` on the empty set. -/
theorem memExpWeightedSupOn_empty (σ : ℝ) (f : ℂ → E) :
    MemExpWeightedSupOn (∅ : Set ℂ) σ f :=
  ⟨0, fun _ hz ↦ False.elim hz⟩

/-- The zero function satisfies `Complex.MemExpWeightedSupOn` on any set. -/
theorem memExpWeightedSupOn_zero (S : Set ℂ) (σ : ℝ) :
    MemExpWeightedSupOn S σ (0 : ℂ → E) := by
  refine ⟨0, fun z _ ↦ ?_⟩
  simp

/-- The exponentially weighted supremum norm of the zero function is `0`. -/
@[simp]
theorem expWeightedSupNormOn_zero (S : Set ℂ) (σ : ℝ) :
    expWeightedSupNormOn S σ (0 : ℂ → E) = 0 := by
  refine le_antisymm ?_ (expWeightedSupNormOn_nonneg S σ _)
  exact expWeightedSupNormOn_le le_rfl (fun z _ ↦ by simp)

/-- Negation preserves `Complex.MemExpWeightedSupOn`. -/
theorem memExpWeightedSupOn_neg {S : Set ℂ} {σ : ℝ} {f : ℂ → E}
    (hf : MemExpWeightedSupOn S σ f) : MemExpWeightedSupOn S σ (-f) := by
  rcases hf with ⟨C, hC⟩
  refine ⟨C, fun z hz ↦ ?_⟩
  simpa using hC z hz

/-- Characterization of `Complex.MemExpWeightedSupOn` under negation. -/
theorem memExpWeightedSupOn_neg_iff {S : Set ℂ} {σ : ℝ} {f : ℂ → E} :
    MemExpWeightedSupOn S σ (-f) ↔ MemExpWeightedSupOn S σ f :=
  ⟨fun h ↦ by simpa using memExpWeightedSupOn_neg h, memExpWeightedSupOn_neg⟩

/-- Negation leaves `Complex.expWeightedSupNormOn` invariant. -/
@[simp]
theorem expWeightedSupNormOn_neg (S : Set ℂ) (σ : ℝ) (f : ℂ → E) :
    expWeightedSupNormOn S σ (-f) = expWeightedSupNormOn S σ f := by
  classical
  simp [expWeightedSupNormOn_def]

/-- Addition preserves `Complex.MemExpWeightedSupOn`. -/
theorem memExpWeightedSupOn_add {S : Set ℂ} {σ : ℝ} {f g : ℂ → E}
    (hf : MemExpWeightedSupOn S σ f) (hg : MemExpWeightedSupOn S σ g) :
    MemExpWeightedSupOn S σ (f + g) := by
  rcases hf with ⟨Cf, hCf⟩
  rcases hg with ⟨Cg, hCg⟩
  refine ⟨Cf + Cg, fun z hz ↦ ?_⟩
  calc
    ‖(f + g) z‖ * Real.exp (σ * z.re)
        ≤ (‖f z‖ + ‖g z‖) * Real.exp (σ * z.re) :=
      mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_pos _).le
    _ = ‖f z‖ * Real.exp (σ * z.re) + ‖g z‖ * Real.exp (σ * z.re) := add_mul _ _ _
    _ ≤ Cf + Cg := add_le_add (hCf z hz) (hCg z hz)

/-- Triangle inequality for `Complex.expWeightedSupNormOn`. -/
theorem expWeightedSupNormOn_add_le {S : Set ℂ} {σ : ℝ} {f g : ℂ → E}
    (hf : MemExpWeightedSupOn S σ f) (hg : MemExpWeightedSupOn S σ g) :
    expWeightedSupNormOn S σ (f + g) ≤
      expWeightedSupNormOn S σ f + expWeightedSupNormOn S σ g := by
  refine expWeightedSupNormOn_le
    (add_nonneg (expWeightedSupNormOn_nonneg S σ f) (expWeightedSupNormOn_nonneg S σ g)) ?_
  intro z hz
  calc
    ‖(f + g) z‖ * Real.exp (σ * z.re)
        ≤ (‖f z‖ + ‖g z‖) * Real.exp (σ * z.re) :=
      mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_pos _).le
    _ = ‖f z‖ * Real.exp (σ * z.re) + ‖g z‖ * Real.exp (σ * z.re) := add_mul _ _ _
    _ ≤ expWeightedSupNormOn S σ f + expWeightedSupNormOn S σ g :=
      add_le_add (mul_exp_le_expWeightedSupNormOn hf hz)
        (mul_exp_le_expWeightedSupNormOn hg hz)

/-- Subtraction preserves `Complex.MemExpWeightedSupOn`. -/
theorem memExpWeightedSupOn_sub {S : Set ℂ} {σ : ℝ} {f g : ℂ → E}
    (hf : MemExpWeightedSupOn S σ f) (hg : MemExpWeightedSupOn S σ g) :
    MemExpWeightedSupOn S σ (f - g) := by
  simpa [sub_eq_add_neg] using memExpWeightedSupOn_add hf (memExpWeightedSupOn_neg hg)

/-- Triangle inequality for subtraction in `Complex.expWeightedSupNormOn`. -/
theorem expWeightedSupNormOn_sub_le {S : Set ℂ} {σ : ℝ} {f g : ℂ → E}
    (hf : MemExpWeightedSupOn S σ f) (hg : MemExpWeightedSupOn S σ g) :
    expWeightedSupNormOn S σ (f - g) ≤
      expWeightedSupNormOn S σ f + expWeightedSupNormOn S σ g := by
  simpa [sub_eq_add_neg] using expWeightedSupNormOn_add_le hf (memExpWeightedSupOn_neg hg)

/-- Scalar multiplication preserves `Complex.MemExpWeightedSupOn`. -/
theorem memExpWeightedSupOn_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (c : 𝕜) {S : Set ℂ} {σ : ℝ} {f : ℂ → E} (hf : MemExpWeightedSupOn S σ f) :
    MemExpWeightedSupOn S σ (c • f) := by
  rcases hf with ⟨C, hC⟩
  refine ⟨‖c‖ * C, fun z hz ↦ ?_⟩
  calc
    ‖(c • f) z‖ * Real.exp (σ * z.re)
        = ‖c‖ * (‖f z‖ * Real.exp (σ * z.re)) := by
          rw [Pi.smul_apply, norm_smul, mul_assoc]
    _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg c)

/-- Homogeneity of `Complex.expWeightedSupNormOn` under scalar multiplication. -/
theorem expWeightedSupNormOn_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (c : 𝕜) (S : Set ℂ) (σ : ℝ) (f : ℂ → E) :
    expWeightedSupNormOn S σ (c • f) = ‖c‖ * expWeightedSupNormOn S σ f := by
  by_cases hc : c = 0
  · subst hc
    simp
  by_cases hS : S.Nonempty
  · rw [expWeightedSupNormOn_apply_of_nonempty hS, expWeightedSupNormOn_apply_of_nonempty hS]
    have himg :
        (fun z : ℂ ↦ ‖(c • f) z‖ * Real.exp (σ * z.re)) '' S =
          (fun x : ℝ ↦ ‖c‖ * x) '' ((fun z : ℂ ↦ ‖f z‖ * Real.exp (σ * z.re)) '' S) := by
      ext y
      simp only [mem_image, Pi.smul_apply, norm_smul, mul_assoc]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨‖f z‖ * Real.exp (σ * z.re), ⟨z, hz, rfl⟩, rfl⟩
      · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, rfl⟩
    rw [himg]
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    by_cases hbdd : BddAbove ((fun z : ℂ ↦ ‖f z‖ * Real.exp (σ * z.re)) '' S)
    · refine le_antisymm ?_ ?_
      · refine csSup_le ((hS.image _).image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup hbdd hx) hc_pos.le
      · rw [← le_div_iff₀' hc_pos]
        refine csSup_le (hS.image _) ?_
        intro x hx
        rw [le_div_iff₀' hc_pos]
        have hbdd' :
            BddAbove ((fun x : ℝ ↦ ‖c‖ * x) ''
              ((fun z : ℂ ↦ ‖f z‖ * Real.exp (σ * z.re)) '' S)) := by
          rcases hbdd with ⟨M, hM⟩
          refine ⟨‖c‖ * M, ?_⟩
          rintro _ ⟨t, ht, rfl⟩
          exact mul_le_mul_of_nonneg_left (hM ht) hc_pos.le
        exact le_csSup hbdd' ⟨x, hx, rfl⟩
    · have hnbdd :
          ¬ BddAbove ((fun x : ℝ ↦ ‖c‖ * x) ''
            ((fun z : ℂ ↦ ‖f z‖ * Real.exp (σ * z.re)) '' S)) := by
        intro hbdd'
        apply hbdd
        rcases hbdd' with ⟨M, hM⟩
        refine ⟨M / ‖c‖, fun x hx ↦ ?_⟩
        rw [le_div_iff₀' hc_pos]
        exact hM ⟨x, hx, rfl⟩
      rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hnbdd, mul_zero]
  · rw [expWeightedSupNormOn_eq_zero_of_not_nonempty hS,
      expWeightedSupNormOn_eq_zero_of_not_nonempty hS, mul_zero]

/-- Antitonicity of `Complex.MemExpWeightedSupOn` with respect to set inclusion. -/
theorem memExpWeightedSupOn_mono_set {S₁ S₂ : Set ℂ} {σ : ℝ} {f : ℂ → E}
    (hS : S₁ ⊆ S₂) (hf : MemExpWeightedSupOn S₂ σ f) : MemExpWeightedSupOn S₁ σ f := by
  rcases hf with ⟨C, hC⟩
  exact ⟨C, fun z hz ↦ hC z (hS hz)⟩

/-- Monotonicity of `Complex.expWeightedSupNormOn` with respect to set inclusion. -/
theorem expWeightedSupNormOn_mono_set {S₁ S₂ : Set ℂ} {σ : ℝ} {f : ℂ → E}
    (hS : S₁ ⊆ S₂) (hf : MemExpWeightedSupOn S₂ σ f) :
    expWeightedSupNormOn S₁ σ f ≤ expWeightedSupNormOn S₂ σ f :=
  expWeightedSupNormOn_le (expWeightedSupNormOn_nonneg S₂ σ f)
    (fun _ hz ↦ mul_exp_le_expWeightedSupNormOn hf (hS hz))

/-- Antitonicity of `Complex.MemExpWeightedSupOn` in the exponential weight `σ` when all points
in `S` have nonnegative real part. -/
theorem memExpWeightedSupOn_mono_weight {S : Set ℂ} {σ₁ σ₂ : ℝ} {f : ℂ → E}
    (hre : ∀ z ∈ S, 0 ≤ z.re) (hσ : σ₁ ≤ σ₂) (hf : MemExpWeightedSupOn S σ₂ f) :
    MemExpWeightedSupOn S σ₁ f := by
  rcases hf with ⟨C, hC⟩
  refine ⟨C, fun z hz ↦ ?_⟩
  have hexp : Real.exp (σ₁ * z.re) ≤ Real.exp (σ₂ * z.re) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hσ (hre z hz))
  exact le_trans (mul_le_mul_of_nonneg_left hexp (norm_nonneg _)) (hC z hz)

/-- Monotonicity of `Complex.expWeightedSupNormOn` in the exponential weight `σ` when all
points in `S` have nonnegative real part. -/
theorem expWeightedSupNormOn_mono_weight {S : Set ℂ} {σ₁ σ₂ : ℝ} {f : ℂ → E}
    (hre : ∀ z ∈ S, 0 ≤ z.re) (hσ : σ₁ ≤ σ₂) (hf : MemExpWeightedSupOn S σ₂ f) :
    expWeightedSupNormOn S σ₁ f ≤ expWeightedSupNormOn S σ₂ f := by
  refine expWeightedSupNormOn_le (expWeightedSupNormOn_nonneg S σ₂ f) fun z hz ↦ ?_
  have hexp : Real.exp (σ₁ * z.re) ≤ Real.exp (σ₂ * z.re) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hσ (hre z hz))
  exact le_trans (mul_le_mul_of_nonneg_left hexp (norm_nonneg _))
    (mul_exp_le_expWeightedSupNormOn hf hz)

end ExpWeightedSup

/-! ### Non-degenerate witnesses -/

/-- The decaying exponential `z ↦ Complex.exp (-(σ : ℂ) * z)` belongs to the exponentially
weighted space on `Complex.pencilDomain 1 1` with weight `σ`. -/
theorem memExpWeightedSupOn_cexp_neg_pencilDomain (σ : ℝ) :
    MemExpWeightedSupOn (pencilDomain 1 1) σ (fun z : ℂ ↦ Complex.exp (-(σ : ℂ) * z)) := by
  refine ⟨1, fun z _ ↦ ?_⟩
  rw [Complex.norm_exp]
  have hre : (-(σ : ℂ) * z).re = -(σ * z.re) := by
    simp [mul_re]
  rw [hre, ← Real.exp_add]
  simp

/-- The exponentially weighted supremum norm of `z ↦ Complex.exp (-(σ : ℂ) * z)` on
`Complex.pencilDomain 1 1` with weight `σ` equals `1`. -/
theorem expWeightedSupNormOn_cexp_neg_pencilDomain (σ : ℝ) :
    expWeightedSupNormOn (pencilDomain 1 1) σ (fun z : ℂ ↦ Complex.exp (-(σ : ℂ) * z)) = 1 := by
  refine le_antisymm ?_ ?_
  · refine expWeightedSupNormOn_le zero_le_one fun z _ ↦ ?_
    rw [Complex.norm_exp]
    have hre : (-(σ : ℂ) * z).re = -(σ * z.re) := by simp [mul_re]
    rw [hre, ← Real.exp_add]
    simp
  · have h0 := mul_exp_le_expWeightedSupNormOn
      (memExpWeightedSupOn_cexp_neg_pencilDomain σ)
      (zero_mem_pencilDomain (β₀ := 1) zero_le_one)
    simpa using h0

/-- The growing exponential `z ↦ Complex.exp z` does not satisfy `Complex.MemExpWeightedSupOn`
on `Complex.pencilDomain 1 1` with weight `0`. -/
theorem not_memExpWeightedSupOn_cexp_pencilDomain :
    ¬ MemExpWeightedSupOn (pencilDomain 1 1) 0 (fun z : ℂ ↦ Complex.exp z) := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hmem : ((n : ℝ) : ℂ) ∈ pencilDomain 1 1 :=
    ofReal_mem_pencilDomain zero_le_one zero_le_one (Nat.cast_nonneg n)
  have hbound := hC ((n : ℝ) : ℂ) hmem
  simp only [Complex.norm_exp, ofReal_re] at hbound
  have hexp : (n : ℝ) + 1 ≤ Real.exp n := Real.add_one_le_exp (n : ℝ)
  have hzero : Real.exp (0 * (n : ℝ)) = 1 := by simp
  rw [hzero, mul_one] at hbound
  linarith

end Complex
