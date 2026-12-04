/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.StrongQuasiconvexProjection
public import Mathlib.Analysis.Convex.Strong

/-!
# Strongly Quasiconvex and Strongly Star Quasiconvex Functions

This module establishes the core definitions, basic calculus API, hierarchy bridges, sublevel and
half-line characterizations, and separating witnesses for strongly quasiconvex, strongly
quasiconcave, strongly star quasiconvex, and strongly star quasiconcave functions on real normed
spaces:

1. **Core predicates and basic API**: `PaperLib.Convex.StrongQuasiconvexOn`,
   `PaperLib.Convex.StrongQuasiconcaveOn`, `PaperLib.Convex.StrongStarQuasiconvexOn`, and
   `PaperLib.Convex.StrongStarQuasiconcaveOn`, together with `_def` and `@[grind =] _iff`
   characterizations, `[0, 1]`-interval forms, modulus monotonicity, nonnegative left scalar
   multiplication, additive constant shifts, negation duality, convex set restriction, pointwise
   `⊔`/`⊓` closure, and uniqueness of minimizers/maximizers for `γ > 0`.
2. **Convexity and monotonicity hierarchy**: exact equivalence of modulus `0` with `QuasiconvexOn`
   and `QuasiconcaveOn`, implications from `StrongConvexOn` and `StrongConcaveOn` for arbitrary
   moduli `γ : ℝ`, descent from `StrongQuasiconvexOn`/`StrongQuasiconcaveOn` to star
   quasiconvexity/quasiconcavity at any minimizer/maximizer, connection to
   `Convex.IsStronglyQuasiconvex` on `Set.univ` for `γ > 0`, and 1D endpoint star-quasiconvexity
   from `MonotoneOn`/`AntitoneOn`.
3. **Sublevel star-convexity equivalence**: characterization of `StrongStarQuasiconvexOn s 0 x₀ f`
   via `StarConvex ℝ x₀` of all sublevel sets `{x ∈ s | f x ≤ δ}`, including automatic deduction
   of `x₀ ∈ s` and `IsMinOn f s x₀` when `s.Nonempty`, and the superlevel dual.
4. **Half-line characterization**: for every modulus `γ ≥ 0`, `StrongStarQuasiconvexOn s γ x₀ f`
   holds if and only if the restriction of `f` to every ray from `x₀` in `s` is
   `StrongQuasiconvexOn` with modulus `γ`, and likewise for `StrongStarQuasiconcaveOn`.
5. **Nontrivial witnesses**: `x ↦ Real.sqrt |x|` (star quasiconvex and quasiconvex on `ℝ`, yet not
   convex), `(x₁, x₂) ↦ (if x₁ = 0 then 0 else 1) + x₂ ^ 2` on `EuclideanSpace ℝ (Fin 2)` (star
   quasiconvex at `0`, yet not quasiconvex), `x ↦ x` on `ℝ` (quasiconvex, yet not star
   quasiconvex at any point), and `x ↦ ‖x‖ ^ 2` (`2`-strongly quasiconvex and `2`-strongly star
   quasiconvex at `0` on any real inner product space).

## Main definitions

* `PaperLib.Convex.StrongQuasiconvexOn`, `PaperLib.Convex.StrongQuasiconcaveOn`,
  `PaperLib.Convex.StrongStarQuasiconvexOn`, `PaperLib.Convex.StrongStarQuasiconcaveOn`.

## Main results

* `PaperLib.Convex.strongQuasiconvexOn_zero`, `PaperLib.Convex.strongQuasiconcaveOn_zero`,
  `PaperLib.Convex.strongQuasiconvexOn_of_strongConvexOn`,
  `PaperLib.Convex.strongQuasiconcaveOn_of_strongConcaveOn`,
  `PaperLib.Convex.StrongQuasiconvexOn.strongStarQuasiconvexOn`,
  `PaperLib.Convex.StrongQuasiconvexOn.isStronglyQuasiconvex`,
  `PaperLib.Convex.StrongStarQuasiconvexOn.unique_isMinOn`.
* `PaperLib.Convex.strongStarQuasiconvexOn_zero_iff_starConvex_sublevel`,
  `PaperLib.Convex.strongStarQuasiconvexOn_zero_of_forall_starConvex_sublevel`,
  `PaperLib.Convex.strongStarQuasiconvexOn_iff_halfLine`,
  `PaperLib.Convex.strongStarQuasiconcaveOn_iff_halfLine`.
* `PaperLib.Convex.strongStarQuasiconvexOn_sqrt_abs`,
  `PaperLib.Convex.strongStarQuasiconvexOn_jumpQuad_univ`,
  `PaperLib.Convex.not_quasiconvexOn_jumpQuad_univ`,
  `PaperLib.Convex.not_strongStarQuasiconvexOn_id`,
  `PaperLib.Convex.strongStarQuasiconvexOn_univ_norm_sq`.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  DOI: `10.1515/9781400873173`.
* J. P. Crouzeix, *Conditions for Convexity of Quasiconvex Functions*,
  Mathematics of Operations Research 5(1) (1980), 120–125, DOI: `10.1287/moor.5.1.120`.
* J.-P. Crouzeix, *On second order conditions for quasiconvexity*,
  Mathematical Programming 18(1) (1980), 349–352, DOI: `10.1007/bf01588330`.
* J. E. Martínez-Legaz, *Exact quasiconvex conjugation*,
  Zeitschrift für Operations Research 27(1) (1983), 257–266, DOI: `10.1007/bf01916921`.
* M. V. Jovanovič, *A note on strongly convex and quasiconvex functions*,
  Mathematical Notes 60(5) (1996), 584–585, DOI: `10.1007/bf02309176`.
* C. Zalinescu, *Convex Analysis in General Vector Spaces*, World Scientific, 2002,
  DOI: `10.1142/5021`.
-/

public section

open Set

namespace PaperLib.Convex

/-! ### Core predicates and basic API -/

section CoreDefs
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real-valued function `f` on a subset `s` of a real normed space is *strongly quasiconvex*
with modulus `γ` if `s` is convex and for all `x, y ∈ s` and `a, b ≥ 0` with `a + b = 1`,
`f (a • x + b • y) ≤ max (f x) (f y) - a * b * (γ / 2) * ‖x - y‖ ^ 2`. -/
@[expose] def StrongQuasiconvexOn (s : Set E) (γ : ℝ) (f : E → ℝ) : Prop :=
  Convex ℝ s ∧
    ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) ≤ max (f x) (f y) - a * b * (γ / 2) * ‖x - y‖ ^ 2

/-- Definitional equality for `PaperLib.Convex.StrongQuasiconvexOn`. -/
lemma strongQuasiconvexOn_def (s : Set E) (γ : ℝ) (f : E → ℝ) :
    StrongQuasiconvexOn s γ f =
      (Convex ℝ s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        f (a • x + b • y) ≤ max (f x) (f y) - a * b * (γ / 2) * ‖x - y‖ ^ 2) := rfl

/-- Logical characterization of `PaperLib.Convex.StrongQuasiconvexOn`. -/
@[grind =] lemma strongQuasiconvexOn_iff {s : Set E} {γ : ℝ} {f : E → ℝ} :
    StrongQuasiconvexOn s γ f ↔
      Convex ℝ s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        f (a • x + b • y) ≤ max (f x) (f y) - a * b * (γ / 2) * ‖x - y‖ ^ 2 := .rfl

/-- Single-parameter `[0, 1]` characterization of `PaperLib.Convex.StrongQuasiconvexOn`. -/
theorem strongQuasiconvexOn_iff_Icc {s : Set E} {γ : ℝ} {f : E → ℝ} :
    StrongQuasiconvexOn s γ f ↔
      Convex ℝ s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
        f (t • x + (1 - t) • y) ≤ max (f x) (f y) - t * (1 - t) * (γ / 2) * ‖x - y‖ ^ 2 := by
  refine and_congr_right fun _ ↦ ⟨fun h x hx y hy t ht0 ht1 ↦
    h hx hy ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1), fun h x hx y hy a b ha hb hab ↦ ?_⟩
  have ha1 : a ≤ 1 := by linarith
  obtain rfl := eq_sub_of_add_eq' hab; exact h hx hy ha ha1

theorem StrongQuasiconvexOn.convex {s : Set E} {γ : ℝ} {f : E → ℝ}
    (hf : StrongQuasiconvexOn s γ f) : Convex ℝ s := hf.1

theorem StrongQuasiconvexOn.le_max_sub {s : Set E} {γ : ℝ} {f : E → ℝ}
    (hf : StrongQuasiconvexOn s γ f) {x y : E} (hx : x ∈ s) (hy : y ∈ s) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    f (a • x + b • y) ≤ max (f x) (f y) - a * b * (γ / 2) * ‖x - y‖ ^ 2 :=
  hf.2 hx hy ha hb hab

theorem StrongQuasiconvexOn.le_max_sub_Icc {s : Set E} {γ : ℝ} {f : E → ℝ}
    (hf : StrongQuasiconvexOn s γ f) {x y : E} (hx : x ∈ s) (hy : y ∈ s) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    f (t • x + (1 - t) • y) ≤ max (f x) (f y) - t * (1 - t) * (γ / 2) * ‖x - y‖ ^ 2 :=
  hf.le_max_sub hx hy ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)

/-- Strong quasiconvexity is antitone in the modulus `γ`. -/
theorem StrongQuasiconvexOn.mono_modulus {s : Set E} {γ₁ γ₂ : ℝ} {f : E → ℝ}
    (hf : StrongQuasiconvexOn s γ₂ f) (hγ : γ₁ ≤ γ₂) : StrongQuasiconvexOn s γ₁ f := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ (hf.2 hx hy ha hb hab).trans ?_⟩
  gcongr

/-- Multiplying a `γ`-strongly quasiconvex function by `c ≥ 0` yields a `(c * γ)`-strongly
quasiconvex function. -/
theorem StrongQuasiconvexOn.smul_left {s : Set E} {γ : ℝ} {f : E → ℝ}
    (hf : StrongQuasiconvexOn s γ f) {c : ℝ} (hc : 0 ≤ c) :
    StrongQuasiconvexOn s (c * γ) (fun x ↦ c * f x) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hmul := mul_le_mul_of_nonneg_left (hf.2 hx hy ha hb hab) hc
  have hmax : c * max (f x) (f y) = max (c * f x) (c * f y) := mul_max_of_nonneg (f x) (f y) hc
  linarith [show c * (max (f x) (f y) - a * b * (γ / 2) * ‖x - y‖ ^ 2) =
      c * max (f x) (f y) - a * b * (c * γ / 2) * ‖x - y‖ ^ 2 by ring]

/-- Adding a constant to a `γ`-strongly quasiconvex function preserves `γ`-strong quasiconvexity. -/
theorem StrongQuasiconvexOn.add_const {s : Set E} {γ : ℝ} {f : E → ℝ}
    (hf : StrongQuasiconvexOn s γ f) (c : ℝ) : StrongQuasiconvexOn s γ (fun x ↦ f x + c) :=
  ⟨hf.1, fun x hx y hy a b ha hb hab ↦ by
    linarith [hf.2 hx hy ha hb hab, max_add_add_right (f x) (f y) c]⟩

/-- Restricting a strongly quasiconvex function to a convex subset preserves the modulus. -/
theorem StrongQuasiconvexOn.restrict {s t : Set E} {γ : ℝ} {f : E → ℝ}
    (hf : StrongQuasiconvexOn s γ f) (hst : t ⊆ s) (ht : Convex ℝ t) :
    StrongQuasiconvexOn t γ f :=
  ⟨ht, fun _ hx _ hy _ _ ha hb hab ↦ hf.2 (hst hx) (hst hy) ha hb hab⟩

/-- Pointwise supremum of two strongly quasiconvex functions is strongly quasiconvex with modulus
`min γ₁ γ₂`. -/
theorem StrongQuasiconvexOn.sup {s : Set E} {γ₁ γ₂ : ℝ} {f g : E → ℝ}
    (hf : StrongQuasiconvexOn s γ₁ f) (hg : StrongQuasiconvexOn s γ₂ g) :
    StrongQuasiconvexOn s (min γ₁ γ₂) (f ⊔ g) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hf_le := (hf.mono_modulus (min_le_left γ₁ γ₂)).2 hx hy ha hb hab
  have hg_le := (hg.mono_modulus (min_le_right γ₁ γ₂)).2 hx hy ha hb hab
  exact max_le (hf_le.trans (by gcongr <;> simp)) (hg_le.trans (by gcongr <;> simp))

theorem strongQuasiconvexOn_empty (γ : ℝ) (f : E → ℝ) : StrongQuasiconvexOn (∅ : Set E) γ f :=
  ⟨convex_empty, fun _ hx ↦ False.elim hx⟩

theorem strongQuasiconvexOn_singleton (x₀ : E) (γ : ℝ) (f : E → ℝ) :
    StrongQuasiconvexOn ({x₀} : Set E) γ f := by
  refine ⟨convex_singleton x₀, fun x hx y hy a b _ _ hab ↦ ?_⟩
  rcases hx with rfl; rcases hy with rfl
  rw [_root_.Convex.combo_self hab, sub_self, norm_zero, sq, mul_zero, mul_zero, sub_zero, max_self]

/-- A real-valued function `f` on `s` is *strongly quasiconcave* with modulus `γ` if `-f` is
strongly quasiconvex on `s` with modulus `γ`. -/
@[expose] def StrongQuasiconcaveOn (s : Set E) (γ : ℝ) (f : E → ℝ) : Prop :=
  StrongQuasiconvexOn s γ (-f)

/-- Definitional equality for `PaperLib.Convex.StrongQuasiconcaveOn`. -/
lemma strongQuasiconcaveOn_def (s : Set E) (γ : ℝ) (f : E → ℝ) :
    StrongQuasiconcaveOn s γ f = StrongQuasiconvexOn s γ (-f) := rfl

/-- Logical characterization of `PaperLib.Convex.StrongQuasiconcaveOn`. -/
@[grind =] lemma strongQuasiconcaveOn_iff {s : Set E} {γ : ℝ} {f : E → ℝ} :
    StrongQuasiconcaveOn s γ f ↔
      Convex ℝ s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        min (f x) (f y) + a * b * (γ / 2) * ‖x - y‖ ^ 2 ≤ f (a • x + b • y) := by
  rw [strongQuasiconcaveOn_def, strongQuasiconvexOn_iff]
  refine and_congr_right fun _ ↦ forall₄_congr fun x _ y _ ↦ forall₅_congr fun a b _ _ _ ↦ ?_
  simp only [Pi.neg_apply, max_neg_neg]; constructor <;> intro h <;> linarith

/-- Single-parameter `[0, 1]` characterization of `PaperLib.Convex.StrongQuasiconcaveOn`. -/
theorem strongQuasiconcaveOn_iff_Icc {s : Set E} {γ : ℝ} {f : E → ℝ} :
    StrongQuasiconcaveOn s γ f ↔
      Convex ℝ s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
        min (f x) (f y) + t * (1 - t) * (γ / 2) * ‖x - y‖ ^ 2 ≤ f (t • x + (1 - t) • y) := by
  rw [strongQuasiconcaveOn_def, strongQuasiconvexOn_iff_Icc]
  refine and_congr_right fun _ ↦ forall₄_congr fun x _ y _ ↦ forall₃_congr fun t _ _ ↦ ?_
  simp only [Pi.neg_apply, max_neg_neg]; constructor <;> intro h <;> linarith

theorem StrongQuasiconcaveOn.convex {s : Set E} {γ : ℝ} {f : E → ℝ}
    (hf : StrongQuasiconcaveOn s γ f) : Convex ℝ s := hf.1

theorem StrongQuasiconcaveOn.min_add_le {s : Set E} {γ : ℝ} {f : E → ℝ}
    (hf : StrongQuasiconcaveOn s γ f) {x y : E} (hx : x ∈ s) (hy : y ∈ s) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    min (f x) (f y) + a * b * (γ / 2) * ‖x - y‖ ^ 2 ≤ f (a • x + b • y) :=
  (strongQuasiconcaveOn_iff.mp hf).2 hx hy ha hb hab

theorem StrongQuasiconcaveOn.min_add_le_Icc {s : Set E} {γ : ℝ} {f : E → ℝ}
    (hf : StrongQuasiconcaveOn s γ f) {x y : E} (hx : x ∈ s) (hy : y ∈ s) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min (f x) (f y) + t * (1 - t) * (γ / 2) * ‖x - y‖ ^ 2 ≤ f (t • x + (1 - t) • y) :=
  hf.min_add_le hx hy ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)

theorem StrongQuasiconvexOn.neg {s : Set E} {γ : ℝ} {f : E → ℝ}
    (hf : StrongQuasiconvexOn s γ f) : StrongQuasiconcaveOn s γ (-f) := by
  rwa [strongQuasiconcaveOn_def, neg_neg]

theorem StrongQuasiconcaveOn.neg {s : Set E} {γ : ℝ} {f : E → ℝ}
    (hf : StrongQuasiconcaveOn s γ f) : StrongQuasiconvexOn s γ (-f) := hf

theorem strongQuasiconvexOn_neg_iff {s : Set E} {γ : ℝ} {f : E → ℝ} :
    StrongQuasiconvexOn s γ (-f) ↔ StrongQuasiconcaveOn s γ f := .rfl

theorem strongQuasiconcaveOn_neg_iff {s : Set E} {γ : ℝ} {f : E → ℝ} :
    StrongQuasiconcaveOn s γ (-f) ↔ StrongQuasiconvexOn s γ f := by
  rw [strongQuasiconcaveOn_def, neg_neg]

/-- Strong quasiconcavity is antitone in the modulus `γ`. -/
theorem StrongQuasiconcaveOn.mono_modulus {s : Set E} {γ₁ γ₂ : ℝ} {f : E → ℝ}
    (hf : StrongQuasiconcaveOn s γ₂ f) (hγ : γ₁ ≤ γ₂) : StrongQuasiconcaveOn s γ₁ f :=
  StrongQuasiconvexOn.mono_modulus hf hγ

/-- Multiplying a `γ`-strongly quasiconcave function by `c ≥ 0` yields a `(c * γ)`-strongly
quasiconcave function. -/
theorem StrongQuasiconcaveOn.smul_left {s : Set E} {γ : ℝ} {f : E → ℝ}
    (hf : StrongQuasiconcaveOn s γ f) {c : ℝ} (hc : 0 ≤ c) :
    StrongQuasiconcaveOn s (c * γ) (fun x ↦ c * f x) := by
  have heq : -(fun x ↦ c * f x) = fun x ↦ c * (-f) x := by ext x; simp
  rw [strongQuasiconcaveOn_def, heq]; exact StrongQuasiconvexOn.smul_left hf hc

/-- Adding a constant to a `γ`-strongly quasiconcave function preserves `γ`-strong
quasiconcavity. -/
theorem StrongQuasiconcaveOn.add_const {s : Set E} {γ : ℝ} {f : E → ℝ}
    (hf : StrongQuasiconcaveOn s γ f) (c : ℝ) : StrongQuasiconcaveOn s γ (fun x ↦ f x + c) := by
  have heq : -(fun x ↦ f x + c) = fun x ↦ (-f) x + (-c) := by ext x; dsimp; ring
  rw [strongQuasiconcaveOn_def, heq]; exact StrongQuasiconvexOn.add_const hf (-c)

/-- Restricting a strongly quasiconcave function to a convex subset preserves the modulus. -/
theorem StrongQuasiconcaveOn.restrict {s t : Set E} {γ : ℝ} {f : E → ℝ}
    (hf : StrongQuasiconcaveOn s γ f) (hst : t ⊆ s) (ht : Convex ℝ t) :
    StrongQuasiconcaveOn t γ f :=
  StrongQuasiconvexOn.restrict hf hst ht

/-- Pointwise infimum of two strongly quasiconcave functions is strongly quasiconcave with modulus
`min γ₁ γ₂`. -/
theorem StrongQuasiconcaveOn.inf {s : Set E} {γ₁ γ₂ : ℝ} {f g : E → ℝ}
    (hf : StrongQuasiconcaveOn s γ₁ f) (hg : StrongQuasiconcaveOn s γ₂ g) :
    StrongQuasiconcaveOn s (min γ₁ γ₂) (f ⊓ g) := by
  have heq : (-(f ⊓ g)) = ((-f) ⊔ (-g)) := by
    ext x; simp only [Pi.neg_apply, Pi.inf_apply, Pi.sup_apply, max_neg_neg]
  rw [strongQuasiconcaveOn_def, heq]; exact StrongQuasiconvexOn.sup hf hg

theorem strongQuasiconcaveOn_empty (γ : ℝ) (f : E → ℝ) : StrongQuasiconcaveOn (∅ : Set E) γ f :=
  strongQuasiconvexOn_empty γ (-f)

theorem strongQuasiconcaveOn_singleton (x₀ : E) (γ : ℝ) (f : E → ℝ) :
    StrongQuasiconcaveOn ({x₀} : Set E) γ f :=
  strongQuasiconvexOn_singleton x₀ γ (-f)

end CoreDefs

section StarCoreDefs
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real-valued function `f` on `s` is *strongly star quasiconvex* with modulus `γ` with respect
to `x₀` if `s` is convex, `x₀ ∈ s` minimizes `f` on `s`, and for all `y ∈ s` and `a, b ≥ 0` with
`a + b = 1`, `f (a • x₀ + b • y) ≤ f y - a * b * (γ / 2) * ‖y - x₀‖ ^ 2`. -/
@[expose] def StrongStarQuasiconvexOn (s : Set E) (γ : ℝ) (x₀ : E) (f : E → ℝ) : Prop :=
  Convex ℝ s ∧ x₀ ∈ s ∧ IsMinOn f s x₀ ∧
    ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x₀ + b • y) ≤ f y - a * b * (γ / 2) * ‖y - x₀‖ ^ 2

/-- Definitional equality for `PaperLib.Convex.StrongStarQuasiconvexOn`. -/
lemma strongStarQuasiconvexOn_def (s : Set E) (γ : ℝ) (x₀ : E) (f : E → ℝ) :
    StrongStarQuasiconvexOn s γ x₀ f =
      (Convex ℝ s ∧ x₀ ∈ s ∧ IsMinOn f s x₀ ∧
        ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          f (a • x₀ + b • y) ≤ f y - a * b * (γ / 2) * ‖y - x₀‖ ^ 2) := rfl

/-- Logical characterization of `PaperLib.Convex.StrongStarQuasiconvexOn`. -/
@[grind =] lemma strongStarQuasiconvexOn_iff {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ} :
    StrongStarQuasiconvexOn s γ x₀ f ↔
      Convex ℝ s ∧ x₀ ∈ s ∧ IsMinOn f s x₀ ∧
        ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          f (a • x₀ + b • y) ≤ f y - a * b * (γ / 2) * ‖y - x₀‖ ^ 2 := .rfl

/-- Single-parameter `[0, 1]` characterization of `PaperLib.Convex.StrongStarQuasiconvexOn`. -/
theorem strongStarQuasiconvexOn_iff_Icc {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ} :
    StrongStarQuasiconvexOn s γ x₀ f ↔
      Convex ℝ s ∧ x₀ ∈ s ∧ IsMinOn f s x₀ ∧
        ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
          f (t • x₀ + (1 - t) • y) ≤ f y - t * (1 - t) * (γ / 2) * ‖y - x₀‖ ^ 2 := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h y hy t ht0 ht1 ↦ h hy ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1),
      fun h y hy a b ha hb hab ↦ ?_⟩
  have ha1 : a ≤ 1 := by linarith
  obtain rfl := eq_sub_of_add_eq' hab; exact h hy ha ha1

theorem StrongStarQuasiconvexOn.convex {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconvexOn s γ x₀ f) : Convex ℝ s := hf.1

theorem StrongStarQuasiconvexOn.mem {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconvexOn s γ x₀ f) : x₀ ∈ s := hf.2.1

theorem StrongStarQuasiconvexOn.nonempty {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconvexOn s γ x₀ f) : s.Nonempty := ⟨x₀, hf.mem⟩

theorem StrongStarQuasiconvexOn.isMinOn {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconvexOn s γ x₀ f) : IsMinOn f s x₀ := hf.2.2.1

theorem StrongStarQuasiconvexOn.le_sub {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconvexOn s γ x₀ f) {y : E} (hy : y ∈ s) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    f (a • x₀ + b • y) ≤ f y - a * b * (γ / 2) * ‖y - x₀‖ ^ 2 :=
  hf.2.2.2 hy ha hb hab

theorem StrongStarQuasiconvexOn.le_sub_Icc {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconvexOn s γ x₀ f) {y : E} (hy : y ∈ s) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    f (t • x₀ + (1 - t) • y) ≤ f y - t * (1 - t) * (γ / 2) * ‖y - x₀‖ ^ 2 :=
  hf.le_sub hy ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)

/-- Strong star quasiconvexity is antitone in the modulus `γ`. -/
theorem StrongStarQuasiconvexOn.mono_modulus {s : Set E} {γ₁ γ₂ : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconvexOn s γ₂ x₀ f) (hγ : γ₁ ≤ γ₂) :
    StrongStarQuasiconvexOn s γ₁ x₀ f := by
  refine ⟨hf.1, hf.mem, hf.isMinOn, fun y hy a b ha hb hab ↦ (hf.le_sub hy ha hb hab).trans ?_⟩
  gcongr

/-- Multiplying a `γ`-strongly star quasiconvex function by `c ≥ 0` yields a `(c * γ)`-strongly
star quasiconvex function with the same center. -/
theorem StrongStarQuasiconvexOn.smul_left {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconvexOn s γ x₀ f) {c : ℝ} (hc : 0 ≤ c) :
    StrongStarQuasiconvexOn s (c * γ) x₀ (fun x ↦ c * f x) := by
  refine ⟨hf.1, hf.mem, fun y hy ↦ mul_le_mul_of_nonneg_left (hf.isMinOn hy) hc,
    fun y hy a b ha hb hab ↦ ?_⟩
  have hmul := mul_le_mul_of_nonneg_left (hf.le_sub hy ha hb hab) hc
  linarith [show c * (f y - a * b * (γ / 2) * ‖y - x₀‖ ^ 2) =
      c * f y - a * b * (c * γ / 2) * ‖y - x₀‖ ^ 2 by ring]

/-- Adding a constant preserves strong star quasiconvexity and its modulus and center. -/
theorem StrongStarQuasiconvexOn.add_const {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconvexOn s γ x₀ f) (c : ℝ) :
    StrongStarQuasiconvexOn s γ x₀ (fun x ↦ f x + c) :=
  ⟨hf.1, hf.mem, fun y hy ↦ by
      have hle : f x₀ ≤ f y := hf.isMinOn hy
      change f x₀ + c ≤ f y + c; linarith,
    fun _ hy _ _ ha hb hab ↦ by linarith [hf.le_sub hy ha hb hab]⟩

/-- Restricting a strongly star quasiconvex function to a convex subset containing `x₀` preserves
the modulus and center. -/
theorem StrongStarQuasiconvexOn.restrict {s t : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconvexOn s γ x₀ f) (hst : t ⊆ s) (ht : Convex ℝ t) (hx₀ : x₀ ∈ t) :
    StrongStarQuasiconvexOn t γ x₀ f :=
  ⟨ht, hx₀, fun _ hy ↦ hf.isMinOn (hst hy), fun _ hy _ _ ha hb hab ↦ hf.le_sub (hst hy) ha hb hab⟩

/-- Pointwise supremum of two strongly star quasiconvex functions with a shared minimizer `x₀` is
strongly star quasiconvex at `x₀` with modulus `min γ₁ γ₂`. -/
theorem StrongStarQuasiconvexOn.sup {s : Set E} {γ₁ γ₂ : ℝ} {x₀ : E} {f g : E → ℝ}
    (hf : StrongStarQuasiconvexOn s γ₁ x₀ f) (hg : StrongStarQuasiconvexOn s γ₂ x₀ g) :
    StrongStarQuasiconvexOn s (min γ₁ γ₂) x₀ (f ⊔ g) := by
  refine ⟨hf.1, hf.mem, fun y hy ↦ max_le_max (hf.isMinOn hy) (hg.isMinOn hy),
    fun y hy a b ha hb hab ↦ ?_⟩
  have hf_le := (hf.mono_modulus (min_le_left γ₁ γ₂)).le_sub hy ha hb hab
  have hg_le := (hg.mono_modulus (min_le_right γ₁ γ₂)).le_sub hy ha hb hab
  exact max_le (hf_le.trans (sub_le_sub_right (le_max_left _ _) _))
    (hg_le.trans (sub_le_sub_right (le_max_right _ _) _))

/-- Pointwise infimum of two strongly star quasiconvex functions with a shared minimizer `x₀` is
strongly star quasiconvex at `x₀` with modulus `min γ₁ γ₂`. -/
theorem StrongStarQuasiconvexOn.inf {s : Set E} {γ₁ γ₂ : ℝ} {x₀ : E} {f g : E → ℝ}
    (hf : StrongStarQuasiconvexOn s γ₁ x₀ f) (hg : StrongStarQuasiconvexOn s γ₂ x₀ g) :
    StrongStarQuasiconvexOn s (min γ₁ γ₂) x₀ (f ⊓ g) := by
  refine ⟨hf.1, hf.mem, fun y hy ↦ min_le_min (hf.isMinOn hy) (hg.isMinOn hy),
    fun y hy a b ha hb hab ↦ ?_⟩
  have hf_le := (hf.mono_modulus (min_le_left γ₁ γ₂)).le_sub hy ha hb hab
  have hg_le := (hg.mono_modulus (min_le_right γ₁ γ₂)).le_sub hy ha hb hab
  simp only [Pi.inf_apply]
  rcases le_total (f y) (g y) with hfg | hgf
  · rw [min_eq_left hfg]; exact (min_le_left _ _).trans hf_le
  · rw [min_eq_right hgf]; exact (min_le_right _ _).trans hg_le

theorem strongStarQuasiconvexOn_singleton (x₀ : E) (γ : ℝ) (f : E → ℝ) :
    StrongStarQuasiconvexOn ({x₀} : Set E) γ x₀ f := by
  refine ⟨convex_singleton x₀, Set.mem_singleton x₀, fun _ h ↦ h ▸ le_rfl,
    fun y hy a b _ _ hab ↦ ?_⟩
  rcases hy with rfl
  rw [_root_.Convex.combo_self hab, sub_self, norm_zero, sq, mul_zero, mul_zero, sub_zero]

/-- A real-valued function `f` on `s` is *strongly star quasiconcave* with modulus `γ` with respect
to `x₀` if `-f` is strongly star quasiconvex on `s` with modulus `γ` with respect to `x₀`. -/
@[expose] def StrongStarQuasiconcaveOn (s : Set E) (γ : ℝ) (x₀ : E) (f : E → ℝ) : Prop :=
  StrongStarQuasiconvexOn s γ x₀ (-f)

/-- Definitional equality for `PaperLib.Convex.StrongStarQuasiconcaveOn`. -/
lemma strongStarQuasiconcaveOn_def (s : Set E) (γ : ℝ) (x₀ : E) (f : E → ℝ) :
    StrongStarQuasiconcaveOn s γ x₀ f = StrongStarQuasiconvexOn s γ x₀ (-f) := rfl

/-- Logical characterization of `PaperLib.Convex.StrongStarQuasiconcaveOn`. -/
@[grind =] lemma strongStarQuasiconcaveOn_iff {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ} :
    StrongStarQuasiconcaveOn s γ x₀ f ↔
      Convex ℝ s ∧ x₀ ∈ s ∧ IsMaxOn f s x₀ ∧
        ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          f y + a * b * (γ / 2) * ‖y - x₀‖ ^ 2 ≤ f (a • x₀ + b • y) := by
  rw [strongStarQuasiconcaveOn_def, strongStarQuasiconvexOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr
    (by simp [IsMinOn, IsMaxOn, IsMinFilter, IsMaxFilter])
    (forall₂_congr fun y _ ↦ forall₅_congr fun a b _ _ _ ↦ ?_)
  simp only [Pi.neg_apply]; constructor <;> intro h <;> linarith

/-- Single-parameter `[0, 1]` characterization of `PaperLib.Convex.StrongStarQuasiconcaveOn`. -/
theorem strongStarQuasiconcaveOn_iff_Icc {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ} :
    StrongStarQuasiconcaveOn s γ x₀ f ↔
      Convex ℝ s ∧ x₀ ∈ s ∧ IsMaxOn f s x₀ ∧
        ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
          f y + t * (1 - t) * (γ / 2) * ‖y - x₀‖ ^ 2 ≤ f (t • x₀ + (1 - t) • y) := by
  rw [strongStarQuasiconcaveOn_def, strongStarQuasiconvexOn_iff_Icc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr
    (by simp [IsMinOn, IsMaxOn, IsMinFilter, IsMaxFilter])
    (forall₂_congr fun y _ ↦ forall₃_congr fun t _ _ ↦ ?_)
  simp only [Pi.neg_apply]; constructor <;> intro h <;> linarith

theorem StrongStarQuasiconcaveOn.convex {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconcaveOn s γ x₀ f) : Convex ℝ s := hf.1

theorem StrongStarQuasiconcaveOn.mem {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconcaveOn s γ x₀ f) : x₀ ∈ s := hf.2.1

theorem StrongStarQuasiconcaveOn.nonempty {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconcaveOn s γ x₀ f) : s.Nonempty := ⟨x₀, hf.mem⟩

theorem StrongStarQuasiconcaveOn.isMaxOn {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconcaveOn s γ x₀ f) : IsMaxOn f s x₀ :=
  (strongStarQuasiconcaveOn_iff.mp hf).2.2.1

theorem StrongStarQuasiconcaveOn.add_le {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconcaveOn s γ x₀ f) {y : E} (hy : y ∈ s) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    f y + a * b * (γ / 2) * ‖y - x₀‖ ^ 2 ≤ f (a • x₀ + b • y) :=
  (strongStarQuasiconcaveOn_iff.mp hf).2.2.2 hy ha hb hab

theorem StrongStarQuasiconcaveOn.add_le_Icc {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconcaveOn s γ x₀ f) {y : E} (hy : y ∈ s) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    f y + t * (1 - t) * (γ / 2) * ‖y - x₀‖ ^ 2 ≤ f (t • x₀ + (1 - t) • y) :=
  hf.add_le hy ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)

theorem StrongStarQuasiconvexOn.neg {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconvexOn s γ x₀ f) : StrongStarQuasiconcaveOn s γ x₀ (-f) := by
  rwa [strongStarQuasiconcaveOn_def, neg_neg]

theorem StrongStarQuasiconcaveOn.neg {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconcaveOn s γ x₀ f) : StrongStarQuasiconvexOn s γ x₀ (-f) := hf

theorem strongStarQuasiconvexOn_neg_iff {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ} :
    StrongStarQuasiconvexOn s γ x₀ (-f) ↔ StrongStarQuasiconcaveOn s γ x₀ f := .rfl

theorem strongStarQuasiconcaveOn_neg_iff {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ} :
    StrongStarQuasiconcaveOn s γ x₀ (-f) ↔ StrongStarQuasiconvexOn s γ x₀ f := by
  rw [strongStarQuasiconcaveOn_def, neg_neg]

/-- Strong star quasiconcavity is antitone in the modulus `γ`. -/
theorem StrongStarQuasiconcaveOn.mono_modulus {s : Set E} {γ₁ γ₂ : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconcaveOn s γ₂ x₀ f) (hγ : γ₁ ≤ γ₂) :
    StrongStarQuasiconcaveOn s γ₁ x₀ f :=
  StrongStarQuasiconvexOn.mono_modulus hf hγ

/-- Multiplying a `γ`-strongly star quasiconcave function by `c ≥ 0` yields a `(c * γ)`-strongly
star quasiconcave function with the same center. -/
theorem StrongStarQuasiconcaveOn.smul_left {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconcaveOn s γ x₀ f) {c : ℝ} (hc : 0 ≤ c) :
    StrongStarQuasiconcaveOn s (c * γ) x₀ (fun x ↦ c * f x) := by
  have heq : -(fun x ↦ c * f x) = fun x ↦ c * (-f) x := by ext x; simp
  rw [strongStarQuasiconcaveOn_def, heq]; exact StrongStarQuasiconvexOn.smul_left hf hc

/-- Adding a constant preserves strong star quasiconcavity and its modulus and center. -/
theorem StrongStarQuasiconcaveOn.add_const {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconcaveOn s γ x₀ f) (c : ℝ) :
    StrongStarQuasiconcaveOn s γ x₀ (fun x ↦ f x + c) := by
  have heq : -(fun x ↦ f x + c) = fun x ↦ (-f) x + (-c) := by ext x; dsimp; ring
  rw [strongStarQuasiconcaveOn_def, heq]; exact StrongStarQuasiconvexOn.add_const hf (-c)

/-- Restricting a strongly star quasiconcave function to a convex subset containing `x₀` preserves
the modulus and center. -/
theorem StrongStarQuasiconcaveOn.restrict {s t : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconcaveOn s γ x₀ f) (hst : t ⊆ s) (ht : Convex ℝ t) (hx₀ : x₀ ∈ t) :
    StrongStarQuasiconcaveOn t γ x₀ f :=
  StrongStarQuasiconvexOn.restrict hf hst ht hx₀

/-- Pointwise supremum of two strongly star quasiconcave functions with a shared maximizer `x₀` is
strongly star quasiconcave at `x₀` with modulus `min γ₁ γ₂`. -/
theorem StrongStarQuasiconcaveOn.sup {s : Set E} {γ₁ γ₂ : ℝ} {x₀ : E} {f g : E → ℝ}
    (hf : StrongStarQuasiconcaveOn s γ₁ x₀ f) (hg : StrongStarQuasiconcaveOn s γ₂ x₀ g) :
    StrongStarQuasiconcaveOn s (min γ₁ γ₂) x₀ (f ⊔ g) := by
  have heq : (-(f ⊔ g)) = ((-f) ⊓ (-g)) := by
    ext x; simp only [Pi.neg_apply, Pi.sup_apply, Pi.inf_apply, min_neg_neg]
  rw [strongStarQuasiconcaveOn_def, heq]; exact StrongStarQuasiconvexOn.inf hf hg

/-- Pointwise infimum of two strongly star quasiconcave functions with a shared maximizer `x₀` is
strongly star quasiconcave at `x₀` with modulus `min γ₁ γ₂`. -/
theorem StrongStarQuasiconcaveOn.inf {s : Set E} {γ₁ γ₂ : ℝ} {x₀ : E} {f g : E → ℝ}
    (hf : StrongStarQuasiconcaveOn s γ₁ x₀ f) (hg : StrongStarQuasiconcaveOn s γ₂ x₀ g) :
    StrongStarQuasiconcaveOn s (min γ₁ γ₂) x₀ (f ⊓ g) := by
  have heq : (-(f ⊓ g)) = ((-f) ⊔ (-g)) := by
    ext x; simp only [Pi.neg_apply, Pi.inf_apply, Pi.sup_apply, max_neg_neg]
  rw [strongStarQuasiconcaveOn_def, heq]; exact StrongStarQuasiconvexOn.sup hf hg

theorem strongStarQuasiconcaveOn_singleton (x₀ : E) (γ : ℝ) (f : E → ℝ) :
    StrongStarQuasiconcaveOn ({x₀} : Set E) γ x₀ f :=
  strongStarQuasiconvexOn_singleton x₀ γ (-f)

end StarCoreDefs

section Uniqueness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- When `0 < γ`, any point `x₁ ∈ s` with `f x₁ ≤ f x₀` equals `x₀` under
`StrongStarQuasiconvexOn s γ x₀ f`. -/
theorem StrongStarQuasiconvexOn.eq_of_le {s : Set E} {γ : ℝ} {x₀ x₁ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconvexOn s γ x₀ f) (hγ : 0 < γ) (hx₁ : x₁ ∈ s) (hle : f x₁ ≤ f x₀) :
    x₁ = x₀ := by
  have hm_mem : (2⁻¹ : ℝ) • x₀ + (2⁻¹ : ℝ) • x₁ ∈ s :=
    hf.convex hf.mem hx₁ (by norm_num) (by norm_num) (by norm_num)
  have hmin_m : f x₀ ≤ f ((2⁻¹ : ℝ) • x₀ + (2⁻¹ : ℝ) • x₁) := hf.isMinOn hm_mem
  have hstar := hf.le_sub hx₁ (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have hnorm_sq : (2⁻¹ : ℝ) * 2⁻¹ * (γ / 2) * ‖x₁ - x₀‖ ^ 2 ≤ 0 := by linarith
  have hpos : (0 : ℝ) < 2⁻¹ * 2⁻¹ * (γ / 2) := by positivity
  have hsq_le : ‖x₁ - x₀‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hnorm_sq hpos
  have hnorm0 : ‖x₁ - x₀‖ = 0 := by nlinarith [norm_nonneg (x₁ - x₀)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- When `0 < γ`, `x₀` is a strict global minimizer of `f` on `s`. -/
theorem StrongStarQuasiconvexOn.lt_of_ne {s : Set E} {γ : ℝ} {x₀ y : E} {f : E → ℝ}
    (hf : StrongStarQuasiconvexOn s γ x₀ f) (hγ : 0 < γ) (hy : y ∈ s) (hne : y ≠ x₀) :
    f x₀ < f y :=
  lt_of_le_of_ne (hf.isMinOn hy) fun heq ↦ hne (hf.eq_of_le hγ hy heq.symm.le)

/-- When `0 < γ`, a strongly star quasiconvex function has a unique minimizer on `s`. -/
theorem StrongStarQuasiconvexOn.unique_isMinOn {s : Set E} {γ : ℝ} {x₀ x₁ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconvexOn s γ x₀ f) (hγ : 0 < γ) (hx₁ : x₁ ∈ s)
    (hmin₁ : IsMinOn f s x₁) : x₁ = x₀ :=
  hf.eq_of_le hγ hx₁ (hmin₁ hf.mem)

theorem StrongStarQuasiconvexOn.isMinOn_iff_eq {s : Set E} {γ : ℝ} {x₀ x₁ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconvexOn s γ x₀ f) (hγ : 0 < γ) (hx₁ : x₁ ∈ s) :
    IsMinOn f s x₁ ↔ x₁ = x₀ :=
  ⟨hf.unique_isMinOn hγ hx₁, fun h ↦ h ▸ hf.isMinOn⟩

theorem StrongStarQuasiconcaveOn.eq_of_le {s : Set E} {γ : ℝ} {x₀ x₁ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconcaveOn s γ x₀ f) (hγ : 0 < γ) (hx₁ : x₁ ∈ s) (hle : f x₀ ≤ f x₁) :
    x₁ = x₀ :=
  StrongStarQuasiconvexOn.eq_of_le hf hγ hx₁ (neg_le_neg hle)

theorem StrongStarQuasiconcaveOn.lt_of_ne {s : Set E} {γ : ℝ} {x₀ y : E} {f : E → ℝ}
    (hf : StrongStarQuasiconcaveOn s γ x₀ f) (hγ : 0 < γ) (hy : y ∈ s) (hne : y ≠ x₀) :
    f y < f x₀ :=
  neg_lt_neg_iff.mp (StrongStarQuasiconvexOn.lt_of_ne (f := -f) hf hγ hy hne)

/-- When `0 < γ`, a strongly star quasiconcave function has a unique maximizer on `s`. -/
theorem StrongStarQuasiconcaveOn.unique_isMaxOn {s : Set E} {γ : ℝ} {x₀ x₁ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconcaveOn s γ x₀ f) (hγ : 0 < γ) (hx₁ : x₁ ∈ s)
    (hmax₁ : IsMaxOn f s x₁) : x₁ = x₀ :=
  hf.eq_of_le hγ hx₁ (hmax₁ hf.mem)

theorem StrongStarQuasiconcaveOn.isMaxOn_iff_eq {s : Set E} {γ : ℝ} {x₀ x₁ : E} {f : E → ℝ}
    (hf : StrongStarQuasiconcaveOn s γ x₀ f) (hγ : 0 < γ) (hx₁ : x₁ ∈ s) :
    IsMaxOn f s x₁ ↔ x₁ = x₀ :=
  ⟨hf.unique_isMaxOn hγ hx₁, fun h ↦ h ▸ hf.isMaxOn⟩

end Uniqueness

/-! ### Convexity and monotonicity hierarchy -/

section Hierarchy
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Strong quasiconvexity with modulus `0` coincides with `QuasiconvexOn ℝ s f`. -/
@[simp] theorem strongQuasiconvexOn_zero {s : Set E} {f : E → ℝ} :
    StrongQuasiconvexOn s 0 f ↔ QuasiconvexOn ℝ s f := by
  rw [strongQuasiconvexOn_iff, quasiconvexOn_iff_le_max]
  simp only [zero_div, mul_zero, zero_mul, sub_zero]

/-- Any quasiconvex function is `0`-strongly quasiconvex. -/
theorem strongQuasiconvexOn_zero_of_quasiconvexOn {s : Set E} {f : E → ℝ}
    (hf : QuasiconvexOn ℝ s f) : StrongQuasiconvexOn s 0 f :=
  strongQuasiconvexOn_zero.mpr hf

/-- Any `γ`-strongly quasiconvex function with `0 ≤ γ` is quasiconvex. -/
theorem StrongQuasiconvexOn.quasiconvexOn {s : Set E} {γ : ℝ} {f : E → ℝ}
    (hf : StrongQuasiconvexOn s γ f) (hγ : 0 ≤ γ) : QuasiconvexOn ℝ s f :=
  strongQuasiconvexOn_zero.mp (hf.mono_modulus hγ)

/-- Strong quasiconcavity with modulus `0` coincides with `QuasiconcaveOn ℝ s f`. -/
@[simp] theorem strongQuasiconcaveOn_zero {s : Set E} {f : E → ℝ} :
    StrongQuasiconcaveOn s 0 f ↔ QuasiconcaveOn ℝ s f := by
  rw [strongQuasiconcaveOn_iff, quasiconcaveOn_iff_min_le]
  simp only [zero_div, mul_zero, zero_mul, add_zero]

/-- Any quasiconcave function is `0`-strongly quasiconcave. -/
theorem strongQuasiconcaveOn_zero_of_quasiconcaveOn {s : Set E} {f : E → ℝ}
    (hf : QuasiconcaveOn ℝ s f) : StrongQuasiconcaveOn s 0 f :=
  strongQuasiconcaveOn_zero.mpr hf

/-- Any `γ`-strongly quasiconcave function with `0 ≤ γ` is quasiconcave. -/
theorem StrongQuasiconcaveOn.quasiconcaveOn {s : Set E} {γ : ℝ} {f : E → ℝ}
    (hf : StrongQuasiconcaveOn s γ f) (hγ : 0 ≤ γ) : QuasiconcaveOn ℝ s f :=
  strongQuasiconcaveOn_zero.mp (hf.mono_modulus hγ)

/-- Any `γ`-strongly quasiconvex function is `γ`-strongly star quasiconvex at any minimizer in
`s`. -/
theorem StrongQuasiconvexOn.strongStarQuasiconvexOn {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : StrongQuasiconvexOn s γ f) (hx₀ : x₀ ∈ s) (hmin : IsMinOn f s x₀) :
    StrongStarQuasiconvexOn s γ x₀ f := by
  refine ⟨hf.convex, hx₀, hmin, fun y hy a b ha hb hab ↦ ?_⟩
  have hle := hf.le_max_sub hx₀ hy ha hb hab
  rwa [max_eq_right (hmin hy), norm_sub_rev] at hle

/-- Any `γ`-strongly quasiconcave function is `γ`-strongly star quasiconcave at any maximizer in
`s`. -/
theorem StrongQuasiconcaveOn.strongStarQuasiconcaveOn {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : StrongQuasiconcaveOn s γ f) (hx₀ : x₀ ∈ s) (hmax : IsMaxOn f s x₀) :
    StrongStarQuasiconcaveOn s γ x₀ f :=
  StrongQuasiconvexOn.strongStarQuasiconvexOn hf hx₀ fun _ hy ↦ neg_le_neg (hmax hy)

/-- Any quasiconvex function is `0`-strongly star quasiconvex at any minimizer in `s`. -/
theorem strongStarQuasiconvexOn_zero_of_quasiconvexOn {s : Set E} {x₀ : E} {f : E → ℝ}
    (hf : QuasiconvexOn ℝ s f) (hx₀ : x₀ ∈ s) (hmin : IsMinOn f s x₀) :
    StrongStarQuasiconvexOn s 0 x₀ f :=
  (strongQuasiconvexOn_zero_of_quasiconvexOn hf).strongStarQuasiconvexOn hx₀ hmin

/-- Any quasiconcave function is `0`-strongly star quasiconcave at any maximizer in `s`. -/
theorem strongStarQuasiconcaveOn_zero_of_quasiconcaveOn {s : Set E} {x₀ : E} {f : E → ℝ}
    (hf : QuasiconcaveOn ℝ s f) (hx₀ : x₀ ∈ s) (hmax : IsMaxOn f s x₀) :
    StrongStarQuasiconcaveOn s 0 x₀ f :=
  (strongQuasiconcaveOn_zero_of_quasiconcaveOn hf).strongStarQuasiconcaveOn hx₀ hmax

end Hierarchy

section HierarchyNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every `γ`-strongly convex function is `γ`-strongly quasiconvex for any modulus `γ : ℝ`. -/
theorem strongQuasiconvexOn_of_strongConvexOn {s : Set E} {γ : ℝ} {f : E → ℝ}
    (hf : StrongConvexOn s γ f) : StrongQuasiconvexOn s γ f := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hsc := hf.2 hx hy ha hb hab; dsimp only at hsc; simp only [smul_eq_mul] at hsc
  have hconv : a * f x + b * f y ≤ max (f x) (f y) := by
    calc a * f x + b * f y ≤ a * max (f x) (f y) + b * max (f x) (f y) := by
          gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ = max (f x) (f y) := by rw [← add_mul, hab, one_mul]
  linarith

/-- Every `γ`-strongly concave function is `γ`-strongly quasiconcave for any modulus `γ : ℝ`. -/
theorem strongQuasiconcaveOn_of_strongConcaveOn {s : Set E} {γ : ℝ} {f : E → ℝ}
    (hf : StrongConcaveOn s γ f) : StrongQuasiconcaveOn s γ f := by
  rw [strongQuasiconcaveOn_iff]
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hsc := hf.2 hx hy ha hb hab; dsimp only at hsc; simp only [smul_eq_mul] at hsc
  have hconc : min (f x) (f y) ≤ a * f x + b * f y := by
    calc min (f x) (f y) = a * min (f x) (f y) + b * min (f x) (f y) := by
          rw [← add_mul, hab, one_mul]
      _ ≤ a * f x + b * f y := by gcongr <;> [exact min_le_left _ _; exact min_le_right _ _]
  linarith

/-- Any `γ`-strongly quasiconvex function on `Set.univ` with `0 < γ` satisfies
`Convex.IsStronglyQuasiconvex`. -/
theorem StrongQuasiconvexOn.isStronglyQuasiconvex {γ : ℝ} {f : E → ℝ}
    (hf : StrongQuasiconvexOn Set.univ γ f) (hγ : 0 < γ) :
    _root_.Convex.IsStronglyQuasiconvex f := by
  rw [_root_.Convex.isStronglyQuasiconvex_iff]; intro x y hxy t ht0 ht1
  have hle := hf.le_max_sub_Icc (Set.mem_univ x) (Set.mem_univ y) ht0.le ht1.le
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  linarith [mul_pos (mul_pos (mul_pos ht0 (sub_pos.mpr ht1)) (half_pos hγ)) (sq_pos_of_pos hnorm)]

end HierarchyNormed

section Monotone1D

/-- On a convex subset `s ⊆ ℝ`, a function `MonotoneOn f s` is `0`-strongly star quasiconvex
at a left endpoint `x₀ ∈ s`. -/
theorem strongStarQuasiconvexOn_zero_left_of_monotoneOn {s : Set ℝ} {x₀ : ℝ} {f : ℝ → ℝ}
    (hs : Convex ℝ s) (hx₀ : x₀ ∈ s) (hle : ∀ y ∈ s, x₀ ≤ y) (hf : MonotoneOn f s) :
    StrongStarQuasiconvexOn s 0 x₀ f :=
  strongStarQuasiconvexOn_zero_of_quasiconvexOn (hf.quasiconvexOn hs) hx₀ fun _ hy ↦
    hf hx₀ hy (hle _ hy)

/-- On a convex subset `s ⊆ ℝ`, a function `AntitoneOn f s` is `0`-strongly star quasiconvex
at a right endpoint `x₀ ∈ s`. -/
theorem strongStarQuasiconvexOn_zero_right_of_antitoneOn {s : Set ℝ} {x₀ : ℝ} {f : ℝ → ℝ}
    (hs : Convex ℝ s) (hx₀ : x₀ ∈ s) (hge : ∀ y ∈ s, y ≤ x₀) (hf : AntitoneOn f s) :
    StrongStarQuasiconvexOn s 0 x₀ f :=
  strongStarQuasiconvexOn_zero_of_quasiconvexOn (hf.quasiconvexOn hs) hx₀ fun _ hy ↦
    hf hy hx₀ (hge _ hy)

/-- On a convex subset `s ⊆ ℝ`, a function `AntitoneOn f s` is `0`-strongly star quasiconcave
at a left endpoint `x₀ ∈ s`. -/
theorem strongStarQuasiconcaveOn_zero_left_of_antitoneOn {s : Set ℝ} {x₀ : ℝ} {f : ℝ → ℝ}
    (hs : Convex ℝ s) (hx₀ : x₀ ∈ s) (hle : ∀ y ∈ s, x₀ ≤ y) (hf : AntitoneOn f s) :
    StrongStarQuasiconcaveOn s 0 x₀ f :=
  strongStarQuasiconcaveOn_zero_of_quasiconcaveOn (hf.quasiconcaveOn hs) hx₀ fun _ hy ↦
    hf hx₀ hy (hle _ hy)

/-- On a convex subset `s ⊆ ℝ`, a function `MonotoneOn f s` is `0`-strongly star quasiconcave
at a right endpoint `x₀ ∈ s`. -/
theorem strongStarQuasiconcaveOn_zero_right_of_monotoneOn {s : Set ℝ} {x₀ : ℝ} {f : ℝ → ℝ}
    (hs : Convex ℝ s) (hx₀ : x₀ ∈ s) (hge : ∀ y ∈ s, y ≤ x₀) (hf : MonotoneOn f s) :
    StrongStarQuasiconcaveOn s 0 x₀ f :=
  strongStarQuasiconcaveOn_zero_of_quasiconcaveOn (hf.quasiconcaveOn hs) hx₀ fun _ hy ↦
    hf hy hx₀ (hge _ hy)

end Monotone1D

/-! ### Sublevel star-convexity equivalence -/

section SublevelStarConvex
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `s` is convex and nonempty and every sublevel set `{x ∈ s | f x ≤ δ}` is star-convex at
`x₀`, then automatically `x₀ ∈ s`, `IsMinOn f s x₀`, and `StrongStarQuasiconvexOn s 0 x₀ f`. -/
theorem strongStarQuasiconvexOn_zero_of_forall_starConvex_sublevel {s : Set E} {x₀ : E}
    {f : E → ℝ} (hs : Convex ℝ s) (hne : s.Nonempty)
    (hsub : ∀ δ : ℝ, StarConvex ℝ x₀ {x ∈ s | f x ≤ δ}) :
    x₀ ∈ s ∧ IsMinOn f s x₀ ∧ StrongStarQuasiconvexOn s 0 x₀ f := by
  obtain ⟨y₀, hy₀⟩ := hne
  have hx₀ : x₀ ∈ s := ((hsub (f y₀)).mem ⟨y₀, hy₀, le_rfl⟩).1
  have hmin : IsMinOn f s x₀ := fun y hy ↦ ((hsub (f y)).mem ⟨y, hy, le_rfl⟩).2
  refine ⟨hx₀, hmin, hs, hx₀, hmin, fun y hy a b ha hb hab ↦ ?_⟩
  simpa using (hsub (f y) ⟨hy, le_rfl⟩ ha hb hab).2

/-- When `s` is convex and `x₀ ∈ s`, `StrongStarQuasiconvexOn s 0 x₀ f` holds if and only if
every sublevel set `{x ∈ s | f x ≤ δ}` is star-convex at `x₀`. -/
theorem strongStarQuasiconvexOn_zero_iff_starConvex_sublevel {s : Set E} {x₀ : E} {f : E → ℝ}
    (hs : Convex ℝ s) (hx₀ : x₀ ∈ s) :
    StrongStarQuasiconvexOn s 0 x₀ f ↔ ∀ δ : ℝ, StarConvex ℝ x₀ {x ∈ s | f x ≤ δ} := by
  refine ⟨fun hf δ y hy a b ha hb hab ↦ ⟨hf.convex hf.mem hy.1 ha hb hab, ?_⟩,
    fun hsub ↦ (strongStarQuasiconvexOn_zero_of_forall_starConvex_sublevel hs ⟨x₀, hx₀⟩ hsub).2.2⟩
  have hle := hf.le_sub hy.1 ha hb hab
  simp only [zero_div, mul_zero, zero_mul, sub_zero] at hle; exact hle.trans hy.2

/-- If `s` is convex and nonempty and every superlevel set `{x ∈ s | δ ≤ f x}` is star-convex at
`x₀`, then automatically `x₀ ∈ s`, `IsMaxOn f s x₀`, and `StrongStarQuasiconcaveOn s 0 x₀ f`. -/
theorem strongStarQuasiconcaveOn_zero_of_forall_starConvex_superlevel {s : Set E} {x₀ : E}
    {f : E → ℝ} (hs : Convex ℝ s) (hne : s.Nonempty)
    (hsup : ∀ δ : ℝ, StarConvex ℝ x₀ {x ∈ s | δ ≤ f x}) :
    x₀ ∈ s ∧ IsMaxOn f s x₀ ∧ StrongStarQuasiconcaveOn s 0 x₀ f := by
  have hsub : ∀ δ : ℝ, StarConvex ℝ x₀ {x ∈ s | (-f) x ≤ δ} := fun δ ↦ by
    have heq : {x ∈ s | (-f) x ≤ δ} = {x ∈ s | -δ ≤ f x} := by ext x; simp [neg_le]
    rw [heq]; exact hsup (-δ)
  obtain ⟨hx₀, hmin, hstar⟩ :=
    strongStarQuasiconvexOn_zero_of_forall_starConvex_sublevel hs hne hsub
  exact ⟨hx₀, fun y hy ↦ neg_le_neg_iff.mp (hmin hy), hstar⟩

/-- When `s` is convex and `x₀ ∈ s`, `StrongStarQuasiconcaveOn s 0 x₀ f` holds if and only if
every superlevel set `{x ∈ s | δ ≤ f x}` is star-convex at `x₀`. -/
theorem strongStarQuasiconcaveOn_zero_iff_starConvex_superlevel {s : Set E} {x₀ : E} {f : E → ℝ}
    (hs : Convex ℝ s) (hx₀ : x₀ ∈ s) :
    StrongStarQuasiconcaveOn s 0 x₀ f ↔ ∀ δ : ℝ, StarConvex ℝ x₀ {x ∈ s | δ ≤ f x} := by
  rw [strongStarQuasiconcaveOn_def]
  refine (strongStarQuasiconvexOn_zero_iff_starConvex_sublevel (f := -f) hs hx₀).trans
    ⟨fun hs' δ ↦ ?_, fun hs' δ ↦ ?_⟩
  · have heq : {x ∈ s | δ ≤ f x} = {x ∈ s | (-f) x ≤ -δ} := by ext x; simp
    rw [heq]; exact hs' (-δ)
  · have heq : {x ∈ s | (-f) x ≤ δ} = {x ∈ s | -δ ≤ f x} := by ext x; simp [neg_le]
    rw [heq]; exact hs' (-δ)

end SublevelStarConvex

/-! ### Half-line characterization -/

section HalfLine
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma convex_halfLine_inter {s : Set E} (hs : Convex ℝ s) (x₀ d : E) :
    Convex ℝ {x ∈ s | ∃ t : ℝ, 0 ≤ t ∧ x = x₀ + t • d} := by
  rintro x ⟨hx, t₁, ht₁, rfl⟩ y ⟨hy, t₂, ht₂, rfl⟩ a b ha hb hab
  refine ⟨hs hx hy ha hb hab, a * t₁ + b * t₂, by positivity, ?_⟩
  calc a • (x₀ + t₁ • d) + b • (x₀ + t₂ • d)
      = (a + b) • x₀ + (a * t₁ + b * t₂) • d := by module
    _ = x₀ + (a * t₁ + b * t₂) • d := by rw [hab, one_smul]

/-- Half-line characterization of strong star quasiconvexity for any modulus `γ ≥ 0`: `f` is
`γ`-strongly star quasiconvex at `x₀` on `s` if and only if its restriction to every half-line
from `x₀` intersected with `s` is `γ`-strongly quasiconvex. -/
theorem strongStarQuasiconvexOn_iff_halfLine {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ}
    (hs : Convex ℝ s) (hx₀ : x₀ ∈ s) (hmin : IsMinOn f s x₀) (hγ : 0 ≤ γ) :
    StrongStarQuasiconvexOn s γ x₀ f ↔
      ∀ d : E, StrongQuasiconvexOn {x ∈ s | ∃ t : ℝ, 0 ≤ t ∧ x = x₀ + t • d} γ f := by
  refine ⟨fun hf d ↦ ⟨convex_halfLine_inter hs x₀ d, ?_⟩, fun hline ↦ ?_⟩
  · rintro x ⟨hx, t₁, ht₁, hxeq⟩ y ⟨hy, t₂, ht₂, hyeq⟩ a b ha hb hab
    wlog ht : t₁ ≤ t₂ generalizing x y a b t₁ t₂
    · have hswap := this (x := y) (y := x) hy t₂ ht₂ hyeq hx t₁ ht₁ hxeq hb ha
        (by linarith) (le_of_not_ge ht)
      rwa [add_comm (b • _), max_comm, mul_comm b a, norm_sub_rev] at hswap
    subst hxeq hyeq
    rcases eq_or_lt_of_le ht₂ with rfl | ht₂_pos
    · obtain rfl : t₁ = 0 := le_antisymm ht ht₁
      simp only [zero_smul, add_zero, sub_self, norm_zero, sq, mul_zero, sub_zero, max_self]
      rw [_root_.Convex.combo_self hab]
    · set r : ℝ := t₁ / t₂
      have h1r0 : 0 ≤ 1 - r := sub_nonneg.mpr ((div_le_one ht₂_pos).mpr ht)
      have hrt₂ : r * t₂ = t₁ := div_mul_cancel₀ t₁ ht₂_pos.ne'
      have hx_comb : x₀ + t₁ • d = (1 - r) • x₀ + r • (x₀ + t₂ • d) := by
        rw [← hrt₂]; module
      have hz_comb : a • (x₀ + t₁ • d) + b • (x₀ + t₂ • d) =
          (a * (1 - r)) • x₀ + (a * r + b) • (x₀ + t₂ • d) := by rw [hx_comb]; module
      have hstar := hf.le_sub hy (a := a * (1 - r)) (b := a * r + b)
        (mul_nonneg ha h1r0) (by positivity) (by linear_combination hab)
      rw [← hz_comb] at hstar
      have hdiff : (x₀ + t₁ • d) - (x₀ + t₂ • d) = (-(1 - r)) • (t₂ • d) := by
        have hsub : (1 - r) * t₂ = t₂ - t₁ := by rw [sub_mul, one_mul, hrt₂]
        calc (x₀ + t₁ • d) - (x₀ + t₂ • d) = -(t₂ - t₁) • d := by module
          _ = -((1 - r) * t₂) • d := by rw [hsub]
          _ = (-(1 - r)) • (t₂ • d) := by module
      have hnorm : ‖(x₀ + t₁ • d) - (x₀ + t₂ • d)‖ ^ 2 =
          (1 - r) ^ 2 * ‖(x₀ + t₂ • d) - x₀‖ ^ 2 := by
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg h1r0, mul_pow,
          show (x₀ + t₂ • d) - x₀ = t₂ • d by abel]
      have hcoeff : a * b * (1 - r) ^ 2 ≤ a * (1 - r) * (a * r + b) := by
        rw [← sub_nonneg, show a * (1 - r) * (a * r + b) - a * b * (1 - r) ^ 2 =
          a * (1 - r) * r * (a + b) by ring, hab, mul_one]; positivity
      have hmod : a * b * (γ / 2) * ‖(x₀ + t₁ • d) - (x₀ + t₂ • d)‖ ^ 2 ≤
          a * (1 - r) * (a * r + b) * (γ / 2) * ‖(x₀ + t₂ • d) - x₀‖ ^ 2 := by
        rw [hnorm]
        linarith [mul_le_mul_of_nonneg_right hcoeff
          (show 0 ≤ (γ / 2) * ‖(x₀ + t₂ • d) - x₀‖ ^ 2 by positivity)]
      exact hstar.trans (sub_le_sub (le_max_right _ _) hmod)
  · refine ⟨hs, hx₀, hmin, fun y hy a b ha hb hab ↦ ?_⟩
    have hle := (hline (y - x₀)).le_max_sub ⟨hx₀, 0, le_rfl, by simp⟩
      ⟨hy, 1, zero_le_one, by simp⟩ ha hb hab
    rwa [max_eq_right (hmin hy), norm_sub_rev] at hle

/-- Half-line characterization of strong star quasiconcavity for any modulus `γ ≥ 0`. -/
theorem strongStarQuasiconcaveOn_iff_halfLine {s : Set E} {γ : ℝ} {x₀ : E} {f : E → ℝ}
    (hs : Convex ℝ s) (hx₀ : x₀ ∈ s) (hmax : IsMaxOn f s x₀) (hγ : 0 ≤ γ) :
    StrongStarQuasiconcaveOn s γ x₀ f ↔
      ∀ d : E, StrongQuasiconcaveOn {x ∈ s | ∃ t : ℝ, 0 ≤ t ∧ x = x₀ + t • d} γ f :=
  strongStarQuasiconvexOn_iff_halfLine hs hx₀ (fun _ hy ↦ neg_le_neg (hmax hy)) hγ

end HalfLine

/-! ### Nontrivial witnesses -/

section Witnesses

private lemma norm_sq_convex_comb_eq {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : H) {a b : ℝ} (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  obtain rfl := eq_sub_of_add_eq' hab; ring

/-- The function `x ↦ Real.sqrt |x|` is `0`-strongly quasiconvex on `ℝ`. -/
theorem strongQuasiconvexOn_sqrt_abs :
    StrongQuasiconvexOn Set.univ 0 (fun x : ℝ ↦ Real.sqrt |x|) := by
  have habs_conv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x|) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simpa only [smul_eq_mul, Real.norm_eq_abs] using (abs_add_le (a * x) (b * y)).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  rw [strongQuasiconvexOn_zero, show (fun x : ℝ ↦ Real.sqrt |x|) = Real.sqrt ∘ (fun x ↦ |x|)
    from rfl]
  exact habs_conv.quasiconvexOn.monotone_comp fun _ _ h ↦ Real.sqrt_le_sqrt h

/-- The function `x ↦ Real.sqrt |x|` is `0`-strongly star quasiconvex at `0` on `ℝ`. -/
theorem strongStarQuasiconvexOn_sqrt_abs :
    StrongStarQuasiconvexOn Set.univ 0 0 (fun x : ℝ ↦ Real.sqrt |x|) :=
  strongQuasiconvexOn_sqrt_abs.strongStarQuasiconvexOn (Set.mem_univ 0) fun _ _ ↦ by
    simp [Real.sqrt_nonneg]

/-- The function `x ↦ Real.sqrt |x|` is `0`-strongly star quasiconvex at `0` on `ℝ`, yet fails to
be convex on `ℝ`. -/
theorem strongStarQuasiconvexOn_sqrt_abs_and_not_convexOn :
    StrongStarQuasiconvexOn Set.univ 0 0 (fun x : ℝ ↦ Real.sqrt |x|) ∧
      ¬ ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.sqrt |x|) := by
  refine ⟨strongStarQuasiconvexOn_sqrt_abs, fun hconv ↦ ?_⟩
  have h := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (4 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  have hsqrt4 : Real.sqrt |(4 : ℝ)| = 2 := by
    rw [abs_of_nonneg (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  dsimp only at h; rw [show (2⁻¹ : ℝ) • (0 : ℝ) + (2⁻¹ : ℝ) • (4 : ℝ) = 2 by norm_num] at h
  simp only [smul_eq_mul, abs_zero, Real.sqrt_zero, mul_zero, zero_add] at h
  rw [hsqrt4, abs_of_nonneg (by norm_num)] at h
  linarith [Real.lt_sqrt_of_sq_lt (show (1 : ℝ) ^ 2 < 2 by norm_num)]

/-- On `EuclideanSpace ℝ (Fin 2)`, the discontinuous separable function
`(x₁, x₂) ↦ (if x₁ = 0 then 0 else 1) + x₂ ^ 2` is `0`-strongly star quasiconvex at `0`. -/
theorem strongStarQuasiconvexOn_jumpQuad_univ :
    StrongStarQuasiconvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 0 0
      (fun x ↦ (if x.ofLp 0 = 0 then 0 else 1) + x.ofLp 1 ^ 2) := by
  refine ⟨convex_univ, Set.mem_univ 0, fun y _ ↦ ?_, fun y _ a b ha hb hab ↦ ?_⟩
  · dsimp only [Set.mem_ofPred_eq]
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 = 0 := rfl
    have h1 : (0 : EuclideanSpace ℝ (Fin 2)).ofLp 1 = 0 := rfl
    simp only [h0, ↓reduceIte, h1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    split_ifs <;> positivity
  · simp only [zero_div, mul_zero, sub_zero, smul_zero, zero_add]
    have hfirst : (if (b • y).ofLp 0 = 0 then (0 : ℝ) else 1) ≤
        if y.ofLp 0 = 0 then 0 else 1 := by
      rw [show (b • y).ofLp 0 = b * y.ofLp 0 from rfl]
      by_cases hy0 : y.ofLp 0 = 0
      · simp [hy0]
      · simp only [hy0, ↓reduceIte]; split_ifs <;> norm_num
    have hsecond : ((b • y).ofLp 1) ^ 2 ≤ (y.ofLp 1) ^ 2 := by
      rw [show (b • y).ofLp 1 = b * y.ofLp 1 from rfl, mul_pow]
      nlinarith [show b ^ 2 ≤ 1 by nlinarith, sq_nonneg (y.ofLp 1)]
    linarith [hfirst, hsecond]

/-- On `EuclideanSpace ℝ (Fin 2)`, `(x₁, x₂) ↦ (if x₁ = 0 then 0 else 1) + x₂ ^ 2` is not
quasiconvex on `Set.univ`, separating star quasiconvexity from quasiconvexity. -/
theorem not_quasiconvexOn_jumpQuad_univ :
    ¬ QuasiconvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (if x.ofLp 0 = 0 then 0 else 1) + x.ofLp 1 ^ 2) := by
  rw [quasiconvexOn_iff_le_max]; intro ⟨_, hq⟩
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hle := hq (Set.mem_univ x) (Set.mem_univ y) (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have hx0 : x.ofLp 0 = 0 := rfl; have hx1 : x.ofLp 1 = 1 := rfl
  have hy0 : y.ofLp 0 = 1 := rfl; have hy1 : y.ofLp 1 = 0 := rfl
  have hm0 : ((2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y).ofLp 0 = 2⁻¹ := by
    change 2⁻¹ * x.ofLp 0 + 2⁻¹ * y.ofLp 0 = 2⁻¹; rw [hx0, hy0]; norm_num
  have hm1 : ((2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y).ofLp 1 = 2⁻¹ := by
    change 2⁻¹ * x.ofLp 1 + 2⁻¹ * y.ofLp 1 = 2⁻¹; rw [hx1, hy1]; norm_num
  rw [hx0, hx1, hy0, hy1, hm0, hm1] at hle; norm_num at hle

/-- The identity `x ↦ x` on `ℝ` is quasiconvex on `Set.univ`, yet fails to be `0`-strongly star
quasiconvex at any point `x₀ : ℝ`. -/
theorem quasiconvexOn_id_and_not_strongStarQuasiconvexOn :
    QuasiconvexOn ℝ Set.univ (fun x : ℝ ↦ x) ∧
      ∀ x₀ : ℝ, ¬ StrongStarQuasiconvexOn Set.univ 0 x₀ (fun x : ℝ ↦ x) :=
  ⟨monotone_id.quasiconvexOn, fun x₀ hstar ↦ by
    linarith [show x₀ ≤ x₀ - 1 from hstar.isMinOn (Set.mem_univ (x₀ - 1))]⟩

/-- The identity `x ↦ x` on `ℝ` is not `0`-strongly star quasiconvex at any `x₀ : ℝ`. -/
theorem not_strongStarQuasiconvexOn_id (x₀ : ℝ) :
    ¬ StrongStarQuasiconvexOn Set.univ 0 x₀ (fun x : ℝ ↦ x) :=
  quasiconvexOn_id_and_not_strongStarQuasiconvexOn.2 x₀

/-- On any real inner product space, `x ↦ ‖x‖ ^ 2` is `2`-strongly quasiconvex on `Set.univ`. -/
theorem strongQuasiconvexOn_univ_norm_sq {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] : StrongQuasiconvexOn Set.univ 2 (fun x : H ↦ ‖x‖ ^ 2) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    dsimp only; rw [norm_sq_convex_comb_eq x y hab]
    nlinarith [le_max_left (‖x‖ ^ 2) (‖y‖ ^ 2), le_max_right (‖x‖ ^ 2) (‖y‖ ^ 2)]⟩

/-- On any real inner product space, `x ↦ ‖x‖ ^ 2` is `2`-strongly star quasiconvex at `0` on
`Set.univ`. -/
theorem strongStarQuasiconvexOn_univ_norm_sq {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] : StrongStarQuasiconvexOn Set.univ 2 0 (fun x : H ↦ ‖x‖ ^ 2) :=
  strongQuasiconvexOn_univ_norm_sq.strongStarQuasiconvexOn (Set.mem_univ 0) fun y _ ↦ by simp

end Witnesses

end PaperLib.Convex
