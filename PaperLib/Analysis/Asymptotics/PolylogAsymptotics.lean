module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Polylogarithmic Asymptotic Notation (`Õ`, `Ω̃`, `Θ̃`, `õ`, `ω̃`)

This module develops asymptotic comparison modulo polynomial powers of an auxiliary scale function
`L : α → ℝ` along an arbitrary filter `l : Filter α`, together with canonical logarithmic
specializations on `ℕ` at `Filter.atTop`.

## Main declarations

- `Asymptotics.polylogScale` and its positivity, monotonicity, and additivity API
  (`polylogScale_def`, `polylogScale_apply`, `polylogScale_zero`, `one_le_polylogScale`,
  `polylogScale_pos`, `polylogScale_mono`, `polylogScale_add`).
- Polylogarithmic asymptotic relations `Asymptotics.IsBigOTilde`, `Asymptotics.IsOmegaTilde`,
  `Asymptotics.IsThetaTilde`, `Asymptotics.IsLittleOTilde`, `Asymptotics.IsLittleOmegaTilde`,
  and their `_def` / `_iff` characterizations.
- Canonical `ℕ` logarithmic specializations (`abbrev`):
  `Asymptotics.natPolylogBigO`, `Asymptotics.natPolylogOmega`, `Asymptotics.natPolylogTheta`,
  `Asymptotics.natPolylogLittleO`, `Asymptotics.natPolylogLittleOmega`.
- Algebraic and preorder closure theorems for `IsBigOTilde`, `IsThetaTilde`, and
  `IsLittleOTilde`.
- Concrete `ℕ` logarithmic growth theorems and separation witnesses (`natPolylogBigO_log_one`,
  `natPolylogBigO_log_pow_one`, `natPolylogLittleO_rpow_neg_one`,
  `not_natPolylogBigO_id_one`, `exists_natPolylogBigO_and_not_isBigO`).
-/

public section

open Filter
open scoped Asymptotics

namespace Asymptotics

section Scale

variable {α : Type*}

/-! ### 1. Polylogarithmic Scaling Factor -/

/-- Clamped polynomial scaling factor `(max 1 |L x|) ^ k` used to absorb powers of `L` in
polylogarithmic asymptotic bounds without degeneracy near `|L x| < 1`. -/
def polylogScale (L : α → ℝ) (k : ℕ) (x : α) : ℝ :=
  (max 1 |L x|) ^ k

/-- Unapplied definitional equality for `polylogScale`. -/
theorem polylogScale_def (L : α → ℝ) (k : ℕ) :
    polylogScale L k = fun x ↦ (max 1 |L x|) ^ k := by
  rfl

/-- Pointwise evaluation formula for `polylogScale`. -/
@[simp]
theorem polylogScale_apply (L : α → ℝ) (k : ℕ) (x : α) :
    polylogScale L k x = (max 1 |L x|) ^ k := by
  rfl

/-- At exponent `0`, `polylogScale L 0 x` evaluates to `1`. -/
theorem polylogScale_zero (L : α → ℝ) (x : α) :
    polylogScale L 0 x = 1 := by
  simp only [polylogScale_apply, pow_zero]

/-- `polylogScale L k x` is everywhere at least `1`. -/
theorem one_le_polylogScale (L : α → ℝ) (k : ℕ) (x : α) :
    1 ≤ polylogScale L k x :=
  one_le_pow₀ (le_max_left 1 |L x|)

/-- `polylogScale L k x` is everywhere strictly positive. -/
theorem polylogScale_pos (L : α → ℝ) (k : ℕ) (x : α) :
    0 < polylogScale L k x :=
  zero_lt_one.trans_le (one_le_polylogScale L k x)

/-- `polylogScale` is monotone in the exponent `k`. -/
theorem polylogScale_mono (L : α → ℝ) {j k : ℕ} (hjk : j ≤ k) (x : α) :
    polylogScale L j x ≤ polylogScale L k x :=
  pow_le_pow_right₀ (le_max_left 1 |L x|) hjk

/-- `polylogScale` converts exponent addition into pointwise multiplication. -/
theorem polylogScale_add (L : α → ℝ) (j k : ℕ) (x : α) :
    polylogScale L (j + k) x = polylogScale L j x * polylogScale L k x := by
  simp only [polylogScale_apply, pow_add]

end Scale

section Relations

variable {α : Type*}

/-! ### 2. Polylogarithmic Asymptotic Relations -/

/-- Big-O modulo powers of `L` along `l`: `f` is bounded by `g` times `(max 1 |L|) ^ k` for
some `k : ℕ`. -/
def IsBigOTilde (l : Filter α) (L : α → ℝ) (f g : α → ℝ) : Prop :=
  ∃ k : ℕ, f =O[l] fun x ↦ g x * polylogScale L k x

/-- Definitional equality for `IsBigOTilde`. -/
theorem isBigOTilde_def (l : Filter α) (L : α → ℝ) :
    IsBigOTilde l L = fun f g ↦ ∃ k : ℕ, f =O[l] fun x ↦ g x * polylogScale L k x := by
  rfl

/-- Characterization of `IsBigOTilde` as an existential `=O[l]` bound with `polylogScale`. -/
theorem isBigOTilde_iff {l : Filter α} {L f g : α → ℝ} :
    IsBigOTilde l L f g ↔ ∃ k : ℕ, f =O[l] fun x ↦ g x * polylogScale L k x := by
  exact Iff.rfl

/-- Big-Omega modulo powers of `L` along `l`: `f = Ω̃_L(g)` holds iff `g = Õ_L(f)`. -/
def IsOmegaTilde (l : Filter α) (L : α → ℝ) (f g : α → ℝ) : Prop :=
  IsBigOTilde l L g f

/-- Definitional equality for `IsOmegaTilde`. -/
theorem isOmegaTilde_def (l : Filter α) (L : α → ℝ) :
    IsOmegaTilde l L = fun f g ↦ IsBigOTilde l L g f := by
  rfl

/-- Characterization of `IsOmegaTilde` in terms of `IsBigOTilde`. -/
theorem isOmegaTilde_iff {l : Filter α} {L f g : α → ℝ} :
    IsOmegaTilde l L f g ↔ IsBigOTilde l L g f := by
  exact Iff.rfl

/-- Big-Theta modulo powers of `L` along `l`: `f = Θ̃_L(g)` iff `f = Õ_L(g)` and `f = Ω̃_L(g)`. -/
def IsThetaTilde (l : Filter α) (L : α → ℝ) (f g : α → ℝ) : Prop :=
  IsBigOTilde l L f g ∧ IsOmegaTilde l L f g

/-- Definitional equality for `IsThetaTilde`. -/
theorem isThetaTilde_def (l : Filter α) (L : α → ℝ) :
    IsThetaTilde l L = fun f g ↦ IsBigOTilde l L f g ∧ IsOmegaTilde l L f g := by
  rfl

/-- Characterization of `IsThetaTilde` as mutual `IsBigOTilde` bounds. -/
theorem isThetaTilde_iff {l : Filter α} {L f g : α → ℝ} :
    IsThetaTilde l L f g ↔ IsBigOTilde l L f g ∧ IsBigOTilde l L g f := by
  exact Iff.rfl

/-- Little-o modulo powers of `L` along `l`: `f(x) * (max 1 |L x|) ^ k = o(g(x))` for every
`k : ℕ`. -/
def IsLittleOTilde (l : Filter α) (L : α → ℝ) (f g : α → ℝ) : Prop :=
  ∀ k : ℕ, (fun x ↦ f x * polylogScale L k x) =o[l] g

/-- Definitional equality for `IsLittleOTilde`. -/
theorem isLittleOTilde_def (l : Filter α) (L : α → ℝ) :
    IsLittleOTilde l L = fun f g ↦ ∀ k : ℕ, (fun x ↦ f x * polylogScale L k x) =o[l] g := by
  rfl

/-- Characterization of `IsLittleOTilde` via universal `=o[l]` bounds against `polylogScale`. -/
theorem isLittleOTilde_iff {l : Filter α} {L f g : α → ℝ} :
    IsLittleOTilde l L f g ↔ ∀ k : ℕ, (fun x ↦ f x * polylogScale L k x) =o[l] g := by
  exact Iff.rfl

/-- Little-omega modulo powers of `L` along `l`: `f = ω̃_L(g)` holds iff `g = õ_L(f)`. -/
def IsLittleOmegaTilde (l : Filter α) (L : α → ℝ) (f g : α → ℝ) : Prop :=
  IsLittleOTilde l L g f

/-- Definitional equality for `IsLittleOmegaTilde`. -/
theorem isLittleOmegaTilde_def (l : Filter α) (L : α → ℝ) :
    IsLittleOmegaTilde l L = fun f g ↦ IsLittleOTilde l L g f := by
  rfl

/-- Characterization of `IsLittleOmegaTilde` in terms of `IsLittleOTilde`. -/
theorem isLittleOmegaTilde_iff {l : Filter α} {L f g : α → ℝ} :
    IsLittleOmegaTilde l L f g ↔ IsLittleOTilde l L g f := by
  exact Iff.rfl

end Relations

section NatSpecializations

/-! ### 3. Canonical `ℕ` Logarithmic Specializations -/

/-- Polylogarithmic big-O on `ℕ` at `Filter.atTop`, ignoring powers of `log n`. -/
abbrev natPolylogBigO (f g : ℕ → ℝ) : Prop :=
  IsBigOTilde Filter.atTop (fun n : ℕ ↦ Real.log (n : ℝ)) f g

/-- Polylogarithmic big-Omega on `ℕ` at `Filter.atTop`, ignoring powers of `log n`. -/
abbrev natPolylogOmega (f g : ℕ → ℝ) : Prop :=
  IsOmegaTilde Filter.atTop (fun n : ℕ ↦ Real.log (n : ℝ)) f g

/-- Polylogarithmic big-Theta on `ℕ` at `Filter.atTop`, ignoring powers of `log n`. -/
abbrev natPolylogTheta (f g : ℕ → ℝ) : Prop :=
  IsThetaTilde Filter.atTop (fun n : ℕ ↦ Real.log (n : ℝ)) f g

/-- Polylogarithmic little-o on `ℕ` at `Filter.atTop`, ignoring powers of `log n`. -/
abbrev natPolylogLittleO (f g : ℕ → ℝ) : Prop :=
  IsLittleOTilde Filter.atTop (fun n : ℕ ↦ Real.log (n : ℝ)) f g

/-- Polylogarithmic little-omega on `ℕ` at `Filter.atTop`, ignoring powers of `log n`. -/
abbrev natPolylogLittleOmega (f g : ℕ → ℝ) : Prop :=
  IsLittleOmegaTilde Filter.atTop (fun n : ℕ ↦ Real.log (n : ℝ)) f g

end NatSpecializations

section Closure

variable {α : Type*}

private lemma isBigO_mul_polylogScale_mono {l : Filter α} (L g : α → ℝ) {j k : ℕ} (hjk : j ≤ k) :
    (fun x ↦ g x * polylogScale L j x) =O[l] fun x ↦ g x * polylogScale L k x := by
  refine isBigO_of_le l fun x ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (polylogScale_pos L j x), abs_of_pos (polylogScale_pos L k x)]
  exact mul_le_mul_of_nonneg_left (polylogScale_mono L hjk x) (abs_nonneg _)

private lemma isLittleO_cancel_polylogScale_right {l : Filter α} {L f g : α → ℝ} {k m : ℕ}
    (h : (fun x ↦ f x * polylogScale L (k + m) x) =o[l] fun x ↦ g x * polylogScale L m x) :
    (fun x ↦ f x * polylogScale L k x) =o[l] g := by
  have hmul := h.mul_isBigO (isBigO_refl (fun x ↦ (polylogScale L m x)⁻¹) l)
  refine hmul.congr (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [polylogScale_add, ← mul_assoc, mul_assoc (f x * polylogScale L k x),
      mul_inv_cancel₀ (polylogScale_pos L m x).ne', mul_one]
  · rw [mul_assoc, mul_inv_cancel₀ (polylogScale_pos L m x).ne', mul_one]

/-! ### 4. Preorder and Algebraic Closure -/

/-- `IsBigOTilde l L` is reflexive. -/
theorem IsBigOTilde.refl {l : Filter α} {L f : α → ℝ} :
    IsBigOTilde l L f f :=
  ⟨0, (isBigO_refl f l).congr_right fun x ↦ by rw [polylogScale_zero, mul_one]⟩

/-- `IsBigOTilde l L` is transitive. -/
theorem IsBigOTilde.trans {l : Filter α} {L f g h : α → ℝ}
    (hfg : IsBigOTilde l L f g) (hgh : IsBigOTilde l L g h) :
    IsBigOTilde l L f h := by
  obtain ⟨k₁, hk₁⟩ := hfg
  obtain ⟨k₂, hk₂⟩ := hgh
  refine ⟨k₂ + k₁, hk₁.trans ((hk₂.mul (isBigO_refl (polylogScale L k₁) l)).congr_right ?_)⟩
  intro x
  rw [mul_assoc, ← polylogScale_add]

/-- Classical `=O[l]` implies `IsBigOTilde l L`. -/
theorem IsBigOTilde.of_isBigO {l : Filter α} {L f g : α → ℝ} (h : f =O[l] g) :
    IsBigOTilde l L f g :=
  ⟨0, h.congr_right fun x ↦ by rw [polylogScale_zero, mul_one]⟩

/-- `IsBigOTilde l L` is closed under pointwise addition on the left. -/
theorem IsBigOTilde.add {l : Filter α} {L f₁ f₂ g : α → ℝ}
    (h₁ : IsBigOTilde l L f₁ g) (h₂ : IsBigOTilde l L f₂ g) :
    IsBigOTilde l L (fun x ↦ f₁ x + f₂ x) g := by
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  refine ⟨max k₁ k₂, ?_⟩
  exact (hk₁.trans (isBigO_mul_polylogScale_mono L g (le_max_left k₁ k₂))).add
    (hk₂.trans (isBigO_mul_polylogScale_mono L g (le_max_right k₁ k₂)))

/-- `IsBigOTilde l L` is compatible with pointwise multiplication. -/
theorem IsBigOTilde.mul {l : Filter α} {L f₁ f₂ g₁ g₂ : α → ℝ}
    (h₁ : IsBigOTilde l L f₁ g₁) (h₂ : IsBigOTilde l L f₂ g₂) :
    IsBigOTilde l L (fun x ↦ f₁ x * f₂ x) (fun x ↦ g₁ x * g₂ x) := by
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  refine ⟨k₁ + k₂, (hk₁.mul hk₂).congr_right fun x ↦ ?_⟩
  rw [polylogScale_add]
  ring

/-- Multiplying the left-hand function by a constant preserves `IsBigOTilde`. -/
theorem IsBigOTilde.const_mul_left {l : Filter α} {L f g : α → ℝ}
    (h : IsBigOTilde l L f g) (c : ℝ) :
    IsBigOTilde l L (fun x ↦ c * f x) g := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hk.const_mul_left c⟩

/-- Taking absolute values on the left preserves `IsBigOTilde`. -/
theorem IsBigOTilde.abs_left {l : Filter α} {L f g : α → ℝ}
    (h : IsBigOTilde l L f g) :
    IsBigOTilde l L (fun x ↦ |f x|) g := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, isBigO_abs_left.mpr hk⟩

/-- Taking absolute values on the right preserves `IsBigOTilde`. -/
theorem IsBigOTilde.abs_right {l : Filter α} {L f g : α → ℝ}
    (h : IsBigOTilde l L f g) :
    IsBigOTilde l L f (fun x ↦ |g x|) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, hk.trans (isBigO_of_le l fun x ↦ ?_)⟩
  simp only [Real.norm_eq_abs, abs_mul, abs_abs, le_rfl]

/-- Multiplying the left-hand function by `polylogScale L m` preserves `IsBigOTilde`. -/
theorem IsBigOTilde.polylogScale_mul {l : Filter α} {L f g : α → ℝ}
    (h : IsBigOTilde l L f g) (m : ℕ) :
    IsBigOTilde l L (fun x ↦ polylogScale L m x * f x) g := by
  obtain ⟨k, hk⟩ := h
  refine ⟨m + k, ((isBigO_refl (polylogScale L m) l).mul hk).congr_right fun x ↦ ?_⟩
  rw [polylogScale_add]
  ring

/-- Multiplying the right-hand function by `polylogScale L m` preserves `IsBigOTilde`. -/
theorem IsBigOTilde.mul_polylogScale_right {l : Filter α} {L f g : α → ℝ}
    (h : IsBigOTilde l L f g) (m : ℕ) :
    IsBigOTilde l L f (fun x ↦ g x * polylogScale L m x) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, hk.trans (isBigO_of_le l fun x ↦ ?_)⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_pos (polylogScale_pos L k x), abs_of_pos (polylogScale_pos L m x)]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_polylogScale L m x))
    (polylogScale_pos L k x).le

/-- `IsThetaTilde l L` is reflexive. -/
theorem IsThetaTilde.refl {l : Filter α} {L f : α → ℝ} :
    IsThetaTilde l L f f :=
  ⟨IsBigOTilde.refl, IsBigOTilde.refl⟩

/-- `IsThetaTilde l L` is symmetric. -/
theorem IsThetaTilde.symm {l : Filter α} {L f g : α → ℝ}
    (h : IsThetaTilde l L f g) :
    IsThetaTilde l L g f :=
  ⟨h.2, h.1⟩

/-- `IsThetaTilde l L` is transitive. -/
theorem IsThetaTilde.trans {l : Filter α} {L f g h : α → ℝ}
    (h₁ : IsThetaTilde l L f g) (h₂ : IsThetaTilde l L g h) :
    IsThetaTilde l L f h :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Classical `=Θ[l]` implies `IsThetaTilde l L`. -/
theorem IsThetaTilde.of_isTheta {l : Filter α} {L f g : α → ℝ} (h : f =Θ[l] g) :
    IsThetaTilde l L f g :=
  ⟨IsBigOTilde.of_isBigO h.isBigO, IsBigOTilde.of_isBigO h.isBigO_symm⟩

/-- `IsThetaTilde l L` is compatible with pointwise multiplication. -/
theorem IsThetaTilde.mul {l : Filter α} {L f₁ f₂ g₁ g₂ : α → ℝ}
    (h₁ : IsThetaTilde l L f₁ g₁) (h₂ : IsThetaTilde l L f₂ g₂) :
    IsThetaTilde l L (fun x ↦ f₁ x * f₂ x) (fun x ↦ g₁ x * g₂ x) :=
  ⟨h₁.1.mul h₂.1, h₁.2.mul h₂.2⟩

/-- `IsLittleOTilde l L` implies classical `=o[l]`. -/
theorem IsLittleOTilde.isLittleO {l : Filter α} {L f g : α → ℝ}
    (h : IsLittleOTilde l L f g) :
    f =o[l] g :=
  (h 0).congr_left fun x ↦ by rw [polylogScale_zero, mul_one]

/-- `IsLittleOTilde l L` implies `IsBigOTilde l L`. -/
theorem IsLittleOTilde.isBigOTilde {l : Filter α} {L f g : α → ℝ}
    (h : IsLittleOTilde l L f g) :
    IsBigOTilde l L f g :=
  IsBigOTilde.of_isBigO h.isLittleO.isBigO

/-- Mixed transitivity: `f = õ_L(g)` and `g = Õ_L(h)` imply `f = õ_L(h)`. -/
theorem IsLittleOTilde.trans_isBigOTilde {l : Filter α} {L f g h : α → ℝ}
    (hfg : IsLittleOTilde l L f g) (hgh : IsBigOTilde l L g h) :
    IsLittleOTilde l L f h := by
  intro k
  obtain ⟨m, hm⟩ := hgh
  exact isLittleO_cancel_polylogScale_right ((hfg (k + m)).trans_isBigO hm)

/-- Mixed transitivity: `f = Õ_L(g)` and `g = õ_L(h)` imply `f = õ_L(h)`. -/
theorem IsBigOTilde.trans_isLittleOTilde {l : Filter α} {L f g h : α → ℝ}
    (hfg : IsBigOTilde l L f g) (hgh : IsLittleOTilde l L g h) :
    IsLittleOTilde l L f h := by
  intro k
  obtain ⟨m, hm⟩ := hfg
  have hmul : (fun x ↦ f x * polylogScale L k x) =O[l] fun x ↦ g x * polylogScale L (m + k) x :=
    (hm.mul (isBigO_refl (polylogScale L k) l)).congr_right fun x ↦ by
      rw [mul_assoc, ← polylogScale_add]
  exact hmul.trans_isLittleO (hgh (m + k))

/-- `IsLittleOTilde l L` is closed under pointwise addition on the left. -/
theorem IsLittleOTilde.add {l : Filter α} {L f₁ f₂ g : α → ℝ}
    (h₁ : IsLittleOTilde l L f₁ g) (h₂ : IsLittleOTilde l L f₂ g) :
    IsLittleOTilde l L (fun x ↦ f₁ x + f₂ x) g := by
  intro k
  exact ((h₁ k).add (h₂ k)).congr_left fun x ↦ (add_mul (f₁ x) (f₂ x) (polylogScale L k x)).symm

/-- Multiplying an `IsLittleOTilde` bound by an `IsBigOTilde` bound yields `IsLittleOTilde`. -/
theorem IsLittleOTilde.mul_isBigOTilde {l : Filter α} {L f₁ f₂ g₁ g₂ : α → ℝ}
    (h₁ : IsLittleOTilde l L f₁ g₁) (h₂ : IsBigOTilde l L f₂ g₂) :
    IsLittleOTilde l L (fun x ↦ f₁ x * f₂ x) (fun x ↦ g₁ x * g₂ x) := by
  intro k
  obtain ⟨m, hm⟩ := h₂
  have hmul := ((h₁ (k + m)).mul_isBigO hm).congr
    (fun x ↦ mul_right_comm (f₁ x) (polylogScale L (k + m) x) (f₂ x))
    (fun x ↦ (mul_assoc (g₁ x) (g₂ x) (polylogScale L m x)).symm)
  exact isLittleO_cancel_polylogScale_right hmul

end Closure

section ConcreteLog

/-! ### 5. Concrete `ℕ` Logarithmic Asymptotic Theorems and Witnesses -/

private lemma tendsto_log_natCast_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma eventually_polylogScale_log_eq_rpow (k : ℕ) :
    (fun n : ℕ ↦ polylogScale (fun m : ℕ ↦ Real.log (m : ℝ)) k n) =ᶠ[atTop]
      fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (k : ℝ) := by
  filter_upwards [tendsto_log_natCast_atTop.eventually_ge_atTop 1] with n hn
  have hnonneg : 0 ≤ Real.log (n : ℝ) := zero_le_one.trans hn
  rw [polylogScale_apply, abs_of_nonneg hnonneg, max_eq_right hn, Real.rpow_natCast]

/-- `log n = Õ(1)` as `n → ∞`. -/
theorem natPolylogBigO_log_one :
    natPolylogBigO (fun n : ℕ ↦ Real.log (n : ℝ)) (fun _ ↦ 1) := by
  refine ⟨1, isBigO_of_le atTop fun n ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
    abs_of_pos (polylogScale_pos (fun m : ℕ ↦ Real.log (m : ℝ)) 1 n), polylogScale_apply, pow_one]
  exact le_max_right 1 |Real.log (n : ℝ)|

/-- Every natural power `(log n) ^ k` satisfies `(log n) ^ k = Õ(1)` as `n → ∞`. -/
theorem natPolylogBigO_log_pow_one (k : ℕ) :
    natPolylogBigO (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ k) (fun _ ↦ 1) := by
  refine ⟨k, isBigO_of_le atTop fun n ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
    abs_of_pos (polylogScale_pos (fun m : ℕ ↦ Real.log (m : ℝ)) k n), polylogScale_apply,
    abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right 1 |Real.log (n : ℝ)|) k

/-- For every `ε > 0`, `n ^ (-ε) = õ(1)` as `n → ∞`. -/
theorem natPolylogLittleO_rpow_neg_one {ε : ℝ} (hε : 0 < ε) :
    natPolylogLittleO (fun n ↦ (n : ℝ) ^ (-ε)) (fun _ ↦ 1) := by
  intro k
  have hlog : (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (k : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ ε :=
    (_root_.isLittleO_log_rpow_rpow_atTop (k : ℝ) hε).comp_tendsto tendsto_natCast_atTop_atTop
  have hmul := (isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ (-ε)) atTop).mul_isLittleO hlog
  refine hmul.congr' ?_ ?_
  · filter_upwards [eventually_polylogScale_log_eq_rpow k] with n hn
    simp only [hn]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]

/-- Negative witness: `n` is not `Õ(1)` as `n → ∞`. -/
theorem not_natPolylogBigO_id_one :
    ¬ natPolylogBigO (fun n : ℕ ↦ (n : ℝ)) (fun _ ↦ 1) := by
  rintro ⟨k, hk⟩
  have hlog : (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (k : ℝ)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) :=
    (_root_.isLittleO_log_rpow_rpow_atTop (k : ℝ) zero_lt_one).comp_tendsto
      tendsto_natCast_atTop_atTop
  have hpoly : (fun n : ℕ ↦ (1 : ℝ) * polylogScale (fun m : ℕ ↦ Real.log (m : ℝ)) k n) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) := by
    refine hlog.congr' ?_ (Eventually.of_forall fun n ↦ by simp only [Real.rpow_one])
    filter_upwards [eventually_polylogScale_log_eq_rpow k] with n hn
    simp only [one_mul, hn]
  have hirr := hk.trans_isLittleO hpoly
  refine isLittleO_irrefl ?_ hirr
  exact ((eventually_ge_atTop 1).mono fun n hn ↦ Nat.cast_ne_zero.mpr (by omega)).frequently

/-- Separation witness: `natPolylogBigO` is strictly coarser than `=O[atTop]`. -/
theorem exists_natPolylogBigO_and_not_isBigO :
    ∃ f g : ℕ → ℝ, natPolylogBigO f g ∧ ¬ (f =O[atTop] g) := by
  refine ⟨fun n : ℕ ↦ Real.log (n : ℝ), fun _ ↦ 1, natPolylogBigO_log_one, fun h ↦ ?_⟩
  obtain ⟨C, hC⟩ := isBigO_one_nat_atTop_iff.mp h
  obtain ⟨n, hn⟩ := (tendsto_log_natCast_atTop.eventually_ge_atTop (max (C + 1) 1)).exists
  have hle : Real.log (n : ℝ) ≤ C := by
    calc Real.log (n : ℝ)
        ≤ |Real.log (n : ℝ)| := le_abs_self _
      _ = ‖Real.log (n : ℝ)‖ := (Real.norm_eq_abs _).symm
      _ ≤ C := hC n
  linarith [le_max_left (C + 1) 1]

end ConcreteLog

end Asymptotics
